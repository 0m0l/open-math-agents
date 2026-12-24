import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H3.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 110, the pairs inside p are folded, and the colouring extends one of 2 cube of fixed cells(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1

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
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 114)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 134))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 118)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 114))) :=
⟨(br 131
(br 146
(br 112
(br 92
(br 108
(k 7 23 0xa32321e45483f8538fa10e518a908b27c3694514d0da3c8b6936a08938ea0870a3215410c21c43a86d1161a44489b1525e85489f4bc14e5e895152328a696a1275349790225e12620c9f14e56855cbd15a2cc9ca4628414e9798913eae83e8730fe1b49189f8ad28c4d85d17a9d83283a9462544d89f15a284b1)
(k 8 27 0x2d842a8213b314518732ba27c3a82911e1e47d15124c08f55c1e53b304a590f25e8e83c855cc55f58109f10a4581e49f1364849f8b11324bc5044d88b5b45388547c2aca093f25e1c48f9a51362644f88910a0f549055a921f5190629464fc478a08a3214214b109e52c28c9b24e1445997a141214be89905a1544a86d2b223c3989f0fe2cc418515340ce5182164394629ca289b0de48c5997a1cc8f8511061fc5d016d412143691d25e634418b30e61d44c87f12a27c24c8b2722c46517d09f28a2643988b24cad0931592f43287f31a4c49c849a822b4a89521660be4997921626cc095718a58ca488b29a1823e92314621c4c85d15a29c5496a0fa2a45a9511322144786d28421e8e93128a534498aba564fc9394b13e2fa2c4a69412d624c63d2b2964fd4914158c4756d2161429788e8da1261934fca30da2be4196b0c64bd3b091956544ad1832f4d7))
(br 155
(k 7 28 0x26c14118c6c8a326ca894b2ba878ab15a5348585e9664d441923073166514cd0bd182af85e8be08758d7f15f2d415c1bcab15f364c50b329c2f42c4d90733045488319a29d2f0285792b663c5594d2a2a082f54128d3f06292f0ee4fc3c96610e518852c62a49a91d27c282af89f131162b198324e52d3b)
(br 162
(k 8 26 0x2e69f966136ae91f2762964f85992a12a9c823cb324c4085a94e1663d82253b2424c4a89192ae3642f50b2b40e658cb30ce24c8311617a2b24c4b0aba4e4d98ab28c1b44d93211607a518b32843649d95f25e9185e92f23e9382cc4797a26c4589523e2d4569272dc2f43388c8a22649d848c810e6504958992feac85e96627a2b4d909f52c4e51f07312e9398a0afa465e8c127a534c484c8ad15f47c9d8951425252f126132a08598a114e524ab8652464f424cbd42c2cc5fc3998a47c91a3ac08224bd0bd142254349392325982848716e5689794e246b18b1a7616343d7929a0ca2b437a166684b8ad30222c5189195649ca587329224cd7)
(k 8 29 0x93021a7e57c8797a17a2acb10850ceb992f13e0972724fc4fcbd25e1848f07e5fcaf8a90a91fc4f9661260bd12652c3f9665cc3b85f24e4ecc114c2c41f48c92662c4f9ae1662c45388b1c429c4bcb32d42ac979061661b44693b1260fe4d9211cc23ca105053f1565e9210e65444c93916635c5888928c4a8c19391774d4ad00feab93f1422f48e97f12a6648789da5e5192124e55831ac62ccc515708b23c9d92f0a14e52309b0ab2f42ac5e92124e52cc52465b89a92f14242c5ec6910a4ec57d832c61061cc8108f16c2ad0f2466682c4b32aa2969797d29a59caf9352b62841524797a11e5b93b16a3151f))))
(br 107
(br 113
(k 6 25 0x2a413e9196b24e276a598129e23c9798a484ab13652425cc10ab4442c51f25a25a45822cb93542e49313f28c8c847d4b2ae4f49c92728e27ca796b25a2ac908a313a59963)
(br 96
(br 145
(k 8 28 0x7d5044091911931419b46423c9908f234628bd4445f4812f20b4af688962111194a897928e1ccab97f2e2575590aca222f51d0bd52c5c8b6a8212f2f52b5142fa5155923e9c84bc679590651621dd5f2e26054514551cb38a2a9647c9d90f2561629c93169c464408b92f228c3984f27a5544b94723a2148f90f2964bcb893b1594e4b392b12b2c58b0791021d4a926a2ae1834c45b54127c4799734e2febb87d27a6fc58cbb9a73064f4a5b5e1bc61c4d4b6aae58ccf0b32828780f55728c58c8792e14155d8f0a498f10a5743e93d1d44cace16d505470cf2829d89a8679469c8878a3a8255c9d8cf2f51b08e93e0a26683c91a26c57c88a7626247831a824f44c89e8fa0ca26c5097a2e4d5)
(k 8 26 0x4c850899242574569724c49c95f10b0994bca0a3233c2d57103b25c25c8c97a13d2f231467a829a823a4d4a12b218c3c96d1321f45ea826a85a45aa821fc9089726c354b108d9424d45a9460b5355550b51462324b90206d2848d9571192e4588d5146478544afa8242d1111111150451c8d97f19e49c9f8b313e8c85ea3a23a444909311d4588a09aaa28a3858d1952caf971162544ad92b2ae4c41422f4b33061bc9588f2be56c2856315224c46d195042a48127e554564d511d47c978a0a7627688858d4514624c97234296554b311e28c9e89b1264fcad8812a21066a95f14b4bcb58a0ac64ac5454911b46417a97a42152888c091b5150f))
(br 92
(k 8 21 0x8c95623c4fa3a11e5e8478ea2b425e559320490a142d392766342d94524c4749d07f22c15148d1d0348994e5410ba4bc3a84bd19524a310b07148c4f87525e14259a5a09d2a42468e98a2463a96328a49caf92d4c417d17aafa4618a55893a3a2469783f89f42c62c558752925a456945544b101b84f8f24fd1d13258c9697d2d40c50ab5253111932d1d1620a5a6248c2a9631e4a88991194fcb308b2f49595b43c4bc4bd2d3062ac95846cb327e57c458a325a56c958ab50456d0f484474558a913128c6588b12621459951292264968bd216a6821ea593b23e46cb19152a46587f1512d43c88b24e42cd5)
(br 88
(k 8 28 0x4184749d94d28a23487941524ac8b313b584474794c442c991462143544785999a5044288d24e2649790b4b42ac9a85e4794c4c501e54515b25cbc94914555c4c89508519e3f88d13e59c55a465f4aa94106a8cf48ca68992ae4ecb094f24e4fcbe955282b186a96a0ab132918530ce2d4c503498a514a30ab2822143c8692cd1105990f18c4086f27614c5582645ed5925cbc98b29255c2acd548c42859ac22745a94b2f416a12d1c4a6a4658cd51321365e8ab10a33cbe8951613144698b1462cc4e952066ab22c89195247c428274a91a425c6296a10f29e47ca49412e2988f22f4858548c558c3143985196a4ac418b323e2f56913249d1b08ea4623aa598b2fa42c5e9411324d53910b14544493)
(br 152
(k 4 10 0x48c06e91952314a28b3272274a591b)
(br 156
(k 5 24 0xad06789b2be53d191265849a8ab1165e8a299a49c8e93f25656c5049a8a952c8f95725a4ec4e959)
(k 8 36 0x10b07f0bd2cc458c516a2145192d36623c8799330658ca1152234515510e248493a32232b893f041a1648c47a5e29648ca4a822c2ad94d26a0d0885464a89451165096b181584c792d119524b88a5a8255c51897ab65f4a695626a6a8a0a564ec2d41426585089f0de1ac4b83f0a314c2e8672c221427c919326289190655891a922ba48c9396310233d452d60e6858548f213604b96a5ac3190b47425c918fa134ca9272842a4652da2342c8952b21cc459aa13f314cd0a9246478314314a948cbc8992c222c8a97a12e5144096321e4983552317a2d4678a911625a498a316315222cc18bd18a4c95a05499e9192726a47cb094f27e1426696609f2be574b894911e2145496725e91a32888a09352742465744653551c6054b0bd59c95927141232a78b1aae47c2969a96332c42c8313533416633496a321665e93521e63c418cb24e4aca79575646a94d23a4ed1b)))))))
(br 102
(br 136
(br 145
(k 7 23 0xa5832eab855b322ae5898a18ab685688d0ca1ec5889b2dc5e82c4692cc265850b31e4614afa32162c4a8a156988a897108f26438835a4749889713662ae22b4b49192845e8b109961410e2495231a3ca6e2a2ae85149bab2534c78711022f65489b8c52649d16959c514468b13125a44c8630f247d3b0a93541a42ccb12b265c8c8991aa2a549)
(br 157
(k 6 13 0x12426e5389920c608c195a1062d853aae19eb18ab94b57c58c18c9d292a28468419aa58c56b2613716d4b43f9351ccc5)
(k 8 25 0x1710834dcac8a7a9a156a48b731649cbb91f1371560c662a5e4d45ccafa8a1514dca29351aa6085b97a0c558ca70468464a9098952b4a6e58583312524968b093756432c8113e232b18b0b2618b27cac95d2924b4d38730f6af81964195713623c8f8a760c5e94935458c990b35145142a57b27e5245396926e25ad985997a2044c839b263552f1b32c6132bd93f2ce5357311918a5ec5493130664c9a98b16629c9392d5dd4b04dc558f21a4b38a12922654b0ac935292a59061fc2c641a8a16eb98564731666282ad4b18a5482acad3542b44b90f28a3552d2c429e5653716921e67cabae63322cd450c526eb181592854b5e4a88b998a2f44ca322e6c98a593f26a16ca487f2aec198b0ad3556b0368732ae5348a8aca5a1664b8991029b89d17b49c3f83143ca6e16e14259a3229c5e8ac962274c486789d26455c8124ea288c8c60514dcd532658d0b)))
(br 140
(k 7 22 0x5e9611232160b35648592314b2ac478c50d0a7a2144f97218a2e4a9059912b0a3a25e3e8ad284159284a2b16664b094914e2a55115911d0cb4dc8d0bd4bc568b93041c4a88a911a2e8b8a364b428a284538539722f41cd0f564558acb061729684112328a29cb18caa5e2f4558a21c4990a9053d372d642c5391b2ccb0b021845ec992929a85a40f650a3a9b8658ad14e525350fe14e5b5450e22ceb085d1454b483)
(br 168
(k 6 18 0x1aa25a2625887d1521eca484f9aa474a115a919612d62e61726a89929a4b4c68a952c5652b0abac285816d3125c30545)
(br 177
(k 6 15 0x9d86aa4623a2e22628ea4615a6a87d25e49ca11592144c45c9962622be508a72c249c4ca9211d4c46595217285852d0f53442cbd)
(br 150
(k 5 23 0x2d2918bd8972da2a4918cb16e514d08b32961149385994546c62a6205d2c5491452344c90b32a276a692f)
(br 201
(k 7 21 0x3544d460d3b0a12d23041892b2da9195b2c42c46910a26a658992c242c28455832a4632cad92b47428e43c588c524e4d5311322629198f302215591232f42be4d54b1233164fc5394f2e232c48d3b4c485aae14762c1426a89711a4d45387727e53caa9611962cd311fc2466a97123658549)
(k 8 27 0x8e9422350b2be2645e94727e4ac2c45e9ad15a23414cb30bd23c5b589037a168e8cf23e9189591d312a58659792369a816eb9a9613e3549c94531a33cac89d15a918b324e26c53937183083474770b92a42049707764448cb88ad25e26c8e88913a314938b32844dc8d046ae22a42e9490a13548d8ac8d54ec5ed1d29a1364748f9490c63548d87f24e3b96214b1425c87932c0ee3162b248c318713021fca12c55710f5242e93b0c516c6a8a910f47c2accb4d5310b1236604539570b989d27e55cb14ec8f8cb18307d1aa29c5994251c3f91f4d42ac5d0a12044d539050a625483ba9a1122c46aa1e42c5eaaa2761aa1fd7307f2be51d5729a1669a8a911d1424d4cb23e4e42f45ca1652561)))))))
(br 92
(br 135
(br 159
(k 6 28 0x6549e99b31e5e4b4855a5e204c188323e24cab8bd11d354b894f1375042328eafa232a48b113257c3554d2c2484a292b)
(k 8 32 0x2054d13a5b43497334e62c3a9372f646c1c4364b70a12a448d4119624cd532645531131574be8870a6a62b8961292264ad8bd2321b22dcc08919524f4b8949182584a29371231665243c8b152c8c88715d2644c51b13624659c4c84c919525415642dc16ea69b20a12a22c4d91aa2ac9e9452c206c8d21d53110a608a8a8210ab88504d95345046ca921415257d23c18a2846a88b14618a55854982478a21b23289196a16e12631460cc123c5a8ab4644c431a608b0a3210e5b967162a59712b65245b42a4c55049785b4c10c224cae844a462c49787316e55860a8a1b26a8f20a9364588852f51d0296a08a5ac65149326e8e98b04bd1952d7311d232adad6292364a68bd4ac20c19518247aee504ac8609565ac6a8cb1192f54b0c528c5cd7129a1412dc3153146d4f12b2c645521))
(br 90
(br 106
(k 7 20 0x4c42045091f0d2224504cb2a43784c4a921c2a41ba4630457477131131364a093609b48c4992b25ea8810c4486d26c48c7f25e22c27d410ee264b58e22c62a214b625312e2262a093725638d3f0a10842856b29c46c4d88713b29a47ca706e126af8c99960ee9b871956938af850923116574238ad0e26c8f242c42d21)
(k 8 25 0x4f89325a57c770fe25e4acb494f27613c3787f2642046912d5245087124612660849952364a8862a3242c2ac1f42c69390b27a5448c9266589390622c3154b24613259871146102548549b20b3296629231464f824e40afa27a4c982a0827e1466ca7626c59a8242c8c9512924844840b14f0dc3a90e18a196308c11e427e1e43ba6224c9b84acc550426d49067174858a095126e938a09512623f85094946454842d4b0c126c3051934e4dc1661d58329265c4e88b0f238898a9a14b27c5d09b13e918813642968c90b33e27e464a586749cc783654b47c1d4a907d4dc52d3125e1dc719960792a42769fa822828c9468e81466ca824644d85b13e0ba5995f2e242c498ad1561d4a7))
(br 85
(k 8 21 0x23a2141dc5ea5e1cc9f8a905499618a918fe272276af91d15153d57054996c68718b75140c557c9ba7218ca883fa4653c46c97a32518428cb5340774e4c51791fcb10ad97a48c4998125a524b59772364ac12d2f132534c791e23648c4b48f24e4bc50425e628f20ee4582114e9d838cc54fc56a6208b0a918c7f09653c4c4490da21c22cb72a223c2625486e1523996b27e26c3c9aa18a28c719271661e49f17f27e2ae9c88128e0dc5251908112627c958b6262b8871a5e57c4bd2328a0fa5244e53d2644c4509aa23a314b485711e2da598379c648c464629274bd4106910227e4c8978ea27c4991902b1b43148c8e651846d1d1320fa9182da5e0fa49d2b0b683698a4f45ba8216c9795d24e9d8fe2b4c10a4a5e53456d4126224c8d8bd0c54b521)
(br 83
(k 7 25 0x2f44591f0c528c8d92b27627c4dcd510a2741fc5484dc8c8518833428e89310a5095d2044745d17a6c824e544418c647cbb8531162144ec8c946508930ba27c9895f4e41425e8a913e544629712625988c9321261d45e8852be5886a89d4844546289091918a4dc5995910a5085193217a588830a11bc6aa160365732724192f11e484a891924e214a121621617a9d92618a4c827d3b29653c8f95f2d6c18b34b4a68e3)
(br 80
(br 144
(k 5 16 0x18a1f44c8d542c8f93f29e968a0a7a49c9c85197a2749b931)
(br 140
(k 7 23 0x2f40b7514b8a161462cd3711d5654f0bd46c474a285ea365447f16b2962b65ba7e2ee146af88515f26c9b94b2a263c59a4614648c278731061544a8851b218428c7505a24c8f02a4498950f43786d0f25645447d28222d1d0d25c48d93d28a57c9f0bd1233049914b27e5645ea5e0ac8ea85a5a23a1493658325a624af9711262f4a088b28a46d27)
(br 108
(k 8 29 0x5245889b95224ca8a3a2829e84753b12613b6252326e22c48c9895265448d5111e6a8a592727e2ccaea5e2465050b08da822465747d0eaaf81a5504a892f0f4919aa0a93545893928aca8a31669684f9231364b4938851b423ac1862460d2729648c4a8c1116196498a32b6214a7840952275414eca38a5a5e08f60d0b14155c141276c295b28e48c96b069b843af60e66287051d1d4dc8548d569cafafa13e09307a6a8408faaf83e88a3144286d0a22765881e8ea0fe4e89b9a74744ec57c7953c13a4e4438b327aaf86e1521264d8512161b44e89696e30453ccb12d2cd6b03aa160b760c8723c4b49ba5e0c11526a8b165559)
(k 8 36 0x18a2764c8564bd10a1d4c49271062dc5986d23618456d6713205a2be5ea46152959791712469e85e9232741a51f12324eae8a09894fc2a4aba9610b4745e84ea8248d8507f27e4f44a94b26e1164787324e20c3b88718218459899145390a905a54f4e50b24e5144a83931a1544092627a3e8518438a31d4315890ca2043e86d24e57c504b74c4474474aca82614988810f22a44987d27c09fa7653cc526249c498cb4e4c693d1662b24ad0b08b27c3ea5a2824f4c488b2f66342a55d0754b4858bd1966a8a091d4bc12d23a28c43a624ac9e94548c9b89ca825ac9f8b8a5ea889c8858988190a2474c528c9387316e4bc6a89d1062465989f2c427c1d4be9593049e88513a2640e66a87915222c5189d1962f54125a2c549))))
(k 8 29 0xa92161bca595110a2ae5ec589672fa4f4a58a8a628f8bfac615227d8f0b11315355f0830bd28c4a8a493e17a14b20c1e50b17a22c6655115128d1d23625447523364b88a48bd56428cad464102474a29271e4549b934e544ca97112a274a68b113e47c20cc126297824c7d2643641f49f1529d84f88f09f2a4d5085152224a595d0ea1846088112a6283c85e98a2b48e93f32c0c148c57c548549aa1629b95909d58c569270fe3029d84f12327c9590b364429065aca793f1262cc478c51962f44c9360989aa21ca69410fa5e42a51f11e2cc8325e24c4c92727e53c428c51592f52d))))))
(br 77
(br 142
(br 113
(k 5 10 0x10a10e658d907d3048c88f0fe2229185a8cb1828f8a7)
(br 98
(k 8 26 0x2ac1565483fab22d511123124514790ab5e42ac91912069505511454e4204a295d2a21e4ac94d1112d4d90a59663042ad2346424615688afa464b1b060e62748c8b523e4ac9d8851521426c94627698828c28cc12844658f14e26258850a2219e558d914525c5a8bf8ab9524f8ad94b4fc5050f1a7087b02a595711a0d2509992fe5ec5a8b313e1423a8cf2e22b68892b19548c589312b24ed634dc17a8795b30632c9f99323e27456cd90d94ac9d8ce0a946458d0f1825449c859a6216a9391f2764ad61)
(k 8 32 0x4e48d16a1660988d92cc9c85352c518792b64ac87860a4643860a32254304a91069b8490e62dcb089d29a4ec47c4794b13a4ac9f8a70e261c8782248f10f364304a1246232679970be9b8328de26e5497a2220bd04f89715260a1e194b312a2dca689d0de2854b0ea4ac398cf10656c9d95617436481020cb5364d50879822a40ae5e8b510e20c5592e26e278a70be1024c4958fe12b4dd8f0a91472c64accb95d4dccf23e22247c4e4651564dd4509319e2a49d08714e1cc9b89735443c2d48729a4649b8a30c633c3988114e6c8398bd0d9354b732c16a9887313a48c9c89b9b21e44789521e51c0e23098233c33c55942204b1)))
(br 140
(k 4 8 0x6d1164845a8d90e3282608cb0cf19650537)
(br 144
(k 5 15 0x1631c642c31541163564599452ae4ac5196923e51c8792d)
(br 135
(k 6 19 0x2ac2f659ca8b169193f23e53ca38a2ae224cc98a495d58ca68afac22c6658d926e11112e1ccac91f19628d8b26e57535)
(br 152
(k 8 29 0xc116663cc094d25a0dc4eca919e1663f91f116274ab860926c586096a20c51833c4ecc51465748aaae1420b34d45a89d444a693b0b333ca3a962f696a6e26ea088893b13a1ad4dd712b25244995d29ab189d96e12365c6057129e5749f92711147ca88b8af24e45c54729a24d450b513b29a589b216a16a4ec478a1364d509323e0a90a92c4d54ec4e9451462aca7052ca125a5344a8630fe6a8ab3160b50b5364d524ca388d18228ca2833d3529a51c9d95f2829b9961b20972acc513b11f14f2ad4b29a282b89451631fcb50e22042acb70c527247c314d948c25c5586296a1c49d1112c4e3)
(br 71
(k 1 0 0x0)
(br 157
(k 8 23 0x6282acaf89f5f45084b825d41514b8849126468be9b26095d25a26e2acb50d91965686293a18a2042b4c11565e82d4bd29c3145aa9a2465c4a69612821a43a88d1392ad4926a28204f13e47c52d631826c8ad22a419370a118c398aba46234559aa0be13758d5f19e4fc8f85313a64c5589f06796227c5a84f0b111a6084fb3216a6c8a28fe1025e85aa3e16abba4614658d410a328a538b199330647ca589f19e2ad6112323e284d509916311c364c10fe5841a85906f19e5b8c1a3e41820c199aa19e5592616a22c548d91825140ab1fd5f29620c2791f2da1dc5385f0de2baa28671822349314f2c64b8a08a925a51867a6e65a220be296558d515213c0b45185d2c21d44c94d0ce0be6a8932d49c85a8d91122a43a8991262053f032cab5047f0d922296860a462723551f1231c43144996207d10a629112be2044492310e2343288309e1cc3c8a72721c4968ad27ce3)
(k 7 22 0xa1444b0859850b1a0859665344c8bd116889412d4b1a6e5244dd390b30c5444a499328224d2d0b35ec2d47f09bac6ad8a593927a2dc4993f0fe56c8f8a5a82524969c6052ccb24c4b873282888e31826a810b2844fb465992d0fe56ca68932aa22c4187196aa2827c498a599e38d111831fc9c95626e3052b))))))))
(br 88
(k 1 0 0x0)
(br 142
(br 67
(br 113
(k 4 7 0x26e3148f86c8fe27c658a7)
(br 108
(k 7 24 0x1964b84188c9313069f96a166429a30a710a3788b13b2b63f86aa3e1cc4dc9f91f19656c9d881126608a0b262325184ba460fe8d85088510246c9f0b50cb284cf0b523e5cc458590fe2f45995213f24e6593a0711e4418cf16e4789c95929a2f45195b11664cb98a11371cc378530c65045387f0b527427d230b547c2848f13146cc50598b73150f)
(br 106
(k 5 17 0x2922a4ac86952c8588f26e27c4a85096e142558970e61e4878c1)
(br 78
(k 5 14 0x2c61cc548a723e1e4298b510627c5189aa1e33c51523)
(br 83
(k 4 10 0x4988c94616a598852842a4c51564c48d883)
(br 68
(k 7 23 0xe226e0432cc6293f0e64ec4192b2ac4785992619c4a8559526083c9110922544187d27c514cf13727227e13723c9598a1e48c961304498cb28c0c11563e90f2621c4bca6e1fc6586f0ce24c4a8629525242491f19e5a82cccb19432c52d3f09a47c9190f11e27c5490226224c4786787d12e27ca798a43ca48812d62d51b)
(br 96
(k 8 26 0x5441d83483b91a222918592721112cc8513146c2a4a309718c214732c26282ac7d52455d3d05592306e1243c9454449587714623c751491c428c5f04f48f12e1e47d20c5151f06324615654a761192ac46cb523e4981fc8d87528a5841c8612729e8712f40fa2623f9564644fd3719e46c8f99611e27c4b8a30b21e44297110624ca48b89662723a89ca8a5842ccbd0c52d423d1922213f28c4b89f0d61cc958790c61c45987d07332c314b50572f5370920c51964ac478c20c548c452a22f49e8751065594211a27e9b85b12e27c378b51962dc2489ea364ac9509718a1c44f88f0c525481)
(k 7 25 0x4dccb2d4284a2a322dc8f8852b21342c88c8a586132c1d8772f419e508e21424a95113e2ac3988f2620a35641cc4dca323e52ca926227e9d81632ee49d1123ebe952564cc93b262a0851a1623225cb32561569188ca8a6285a8a3124284b092728a17aa590b0e263c9188322224c4f9311e41962ac428512822a43988f26250a9218a2f44094b0b61b4a28931969c91b))))))))
(br 113
(k 6 22 0x2cd8323e6548887f1162744184495623c4ed230f21c49391912627a4ec9b8d292e5143f92330446ca31112dc4a8a7)
(br 108
(k 6 26 0x27423d3716648c18a4b9233321ec458893165243891b13f24c8f8811521bcbd2a2246ca827d3743c28c8c8b32a2274a709321e318274cb32a4182cc9d33c2b29b94924629ca8919282304a115116a60cd5)
(k 8 27 0x2844b8931162144497a14e2c22764dc67942464b51a10b34dc3f8851466d4a0865a1e5ea2228a9188c92a1423c84b9231461e4c508797a4783aaa211e32ca8895524314918cb102988464c50a216c3687f246514678e605182350f2cca94442d9790f21524092b14e5591b09ba8208d2ac3a84f12e1cc4aad22844c460c8910a24c55d3516e49cc090b32e56d591354f4236acb4227a11aac8a218abe89391b06930243c6108a2548f9315241274f4b48a4a16134b393f0f25984924628c5491f2f45649b8b51461fc5b87312642c43d2312e2544dca129249d110ac98a2a48115927a0e6a48a098aa282968889334a2d58b09e4ac56541292a884f4bd152b0823c2f49716e664428a912a24cb308883a97a598a5b665dc418a31265d4938a1102296a095b2ac67a3260816665893956224ab93b2a42889321628c9188f0b33144ed450f24e829c5586311e27c398b72821643c923444d5))))
(k 8 30 0x4454124c2a8b718216a858858a618c3647325a6594504f829ea5b465ecc5a8a6bd0b2aa4fc959632cc2842cd112b225ca884c8e62b4a698f10b4b44093b116274cda6e22211f304b34d416317a22c37a229b91b19e2748d11119324cab1371453053911132646d3104d4c152ca68bd0861ec2d8530c6504ad92b2c64ec3989316e1665587f236275830b1966548a286c9665388585150b50521025cb692b4ecb50de534859352b2282909830b52a42185312a2345587325a2625b93713e304d50d925a2a43f9c622232c3f89f16e33cb19412368c82c638d3709f1cd1107332c6791f10b4b44584b8b629c3788d9562f438d3b111284c5))))))))
(br 140
(br 90
(br 112
(k 7 17 0xc113d314568d726250c85a8a2ac878a2a7e262b08598d74142dc538432862ac419272462cd2f04315624c8584093e51c918a329224e5999223e2968e859a5e1b4c0897a4e25ea18a31322b485893a464842846cade5c85094b19252535)
(br 107
(br 92
(k 7 30 0x751429e8692e25b4a491d0a8a3a484a194128a52427d5f09a1a42e8c531a4f4378771f46596f0ce041a3a8f90f28e524b5859a7a58c8d92121648c2d90e0fa4f4890194a091b2861fa3e1f4a483109a284378388d2204a91221522948b0912ac0fea082d31a2ac27a558ba25e658c2a1620a5043f8ab13eb69322465689f83884d19654963242584a19450ab4bcb290510546c569460285892c24388b18a1fd1d236194568912862652d)
(k 8 25 0xc2558cf0b35149189197a28a888c51233044bd6b09728c51563033c8311132c810cb4d4205911991b410660851ade2a51d0cb2cc4442c8890fa1068e8912ac20432d5d2342045595a0832ac4d089524196a28ab089524bd060a3e11d2accb5b553032d5d23a19660aa62f4710445912045ea861064b4548cb0e2858a28aea3e4b44d4a117f2944d4c5141262624c98872d2584194a091f574b89652e64b4a2859a9658ca79960561821e8992f41bd270bd25c47c6285199648c48c5997a1d85e88319640849cb31322044888307a1421f49f1461845ac974145d44c88128a53c969052ad1b))
(br 142
(br 113
(k 5 17 0x4fc93865a92196168c194213c1f865ac626eb892d18717432c5f16e47c4f85586514213c3d98a1964c505)
(br 92
(k 8 24 0xb31fc3386f116124389231460be25a5c424cc12c251c98b066bc458499221e45480927c1c46916126c27c810cb10232898a7a13e3045198a29c304364489660c12cc418772964f8810714b40ee5999209f324690338720ce4d8a50fa5c43f90b24c26c5995216c2042ccc128454c8b06c96662858c50a96050a7e51c4a8811122942f8c22441585749b24e8f92616c53c8b0fe106ad90b32c47ca994e0b6aea5498913f304b082b21e48cb294928a4b48587928c870cb0498c23f89f2ce1163b94925a5bc6295b0cb2a4519232ac09eb7847c2cc6732cb784981c966608c91562161d49f52c22ca70fe13e91854c65967126524a3923282b69c92caae88f8fa28c364a089129248c989272a505)
(br 85
(k 6 16 0x11110e3143a8bd13f29649cc1033a1e9b9662941f4a70a98b207f244379122222988309621c2449518a658548438a652c4b9490ee2f452ab60ce314488970fe4d820ccb2dc324419490b31523ca4610e254a3)
(k 8 32 0x3a1c4d906a2de22cbd12a12628433851ade104284b70b214230843a6227c604cf137074a081e8e2584368b08499964f4a08692f426c7912a3285ea0a234194518ba04d946628830e2234828bd1965484fc6721e1bc6785f17a32cc10952b632c9199229624c518832623142e953152324a70cb0ce0870ce58c4f9663144b865a1e26c6485f11648d3708720c32c9311a414444bd182488364438ca2f4499491062545386c8ba1466786786a624ba87101e4cf14e28cb328419cc90309b2284b70a13041d5051f40ca438659460a94fc3c93619633cb19260f29189204556c3e9672e22540a6658950a329ccd8628fa5dd531611112c217435aa63044a85b21627c2c87d24c32c5193f26e65c5b89f12a3156309690e1264a9671421649787d20c14e51a0a10628c17cbd0dc29c792464084f4cb0cb1221ec3385d15225c4f88b2463042f84914e9b8c913624ca5))))
(br 147
(br 113
(k 4 8 0x5055d47c558a725e11aa492d)
(br 130
(k 8 21 0x21c27e4394114e27c6485099e1968daa64f432c49ac60cc1c48d93f049996a095f0922045b89f29454c5e8fa0ab2b45e95d28246cb189360c2454304dd6154ca893127a236a182bac631e4f8a1aee0a78b66784f11119c1787712e29d4b141286cf855ade15321c488bd27a29d3f08347c1255f2cc1b22f41988911617c8f87f1522dc5719624c9b0ca8ab33c468bd2ba1fcb6a4602cd412c629c3a98317444aba2449093103f8ba27c529370d946cb88c919332c24c4d0fa4fcafa7a56c514a093154c2ac6595a22c304a10d948cb9)
(k 8 22 0x192285532860c95742952d1d42accf0a148c4b5a10c96542ac5095f5043644090e24606e4fcb926e46ca994510e4c84dc5089716e6b4aa8a548ca18d912d314498a08de29c6591f4f42829e936123324a091a26e4bc4d8a72f45684d85e8ab2c253cb79965ec969372460cc628196508ca09e2f4af9410ca54d372ce6ac2d96631a4b456b2610e08715ca49752de584a29412be54d3710264c1fcab14e22c8318d27e2a6aaac61451564392d14e2f55b056a6ea182ccc50b332cb185ba460cb2055311a224234c118316629ca99411162a44d87f13e234ab062a5a64855aea25a504bd24511)))
(br 86
(k 6 22 0x12d4441296d09a988972a24f415627d4b11a1a49a95114e2dca487d12e444548cf414ae8172609492424fc4b9114143d9230ca244538b726c244a11b222262899)
(k 8 29 0xd90a112647c4d4ab32c538810cb38c918a083aa462ac4d9772c6614499712a232c1328289b89e51cc49712c69e8a2ada0b4284388c11f426e9ea164845749ea5e19629e598a294626ca390b10b4845052307d29c97ade27a42cc911f1b4b901326492f4f54f08f92f1563253d304168cf26a2f49110b26a33cb08712ba5c46c92f192968a286493229c3396f3143048d0d926e4bc9695244438c6081026487157482864a7a28a415411651844f4690c91b4b912e102548b70c91226286291a33c29419d29e52a96634a0a6e2e440853cb94f44bd7315d15d2e4e30a594a19ea98a726e21ccf98d29e58d1b09aa7a174a293705a5b4408e310e0e24b92265825e65a7a204629372c21526794213d2942947d136172438c53061ec5386511a6c89f8ab2ba88888843af233ca795d11126c5291b4b531))))))
(br 83
(br 102
(br 113
(k 1 0 0x0)
(br 89
(k 8 23 0x3151151446d370ea20a5e88299229421d350910ea0e25e91e0850fe1b8f629e11e1bb3e2964f8a985151112e478430b68e846cc92225142307f4bc4dc5151b42c0712f48f0f627c8d88890eb188884149123ca295d12c16e0c2508969114746503f996448a511b3244dca925e938438a9885474969430754bc16c7912727c2155909f1dcb18a9a3642c5084490527a454a297a5c849d1d2162842492f38453c5090512e25e888670fe27a3143a8950b625ca292729623a4d48711119c9b88f1c2a984392723449ca593e0872444b19267c4b57715f46cab)
(k 8 28 0x2dc478cb13d11e2ac4f537284474671274bc4d453c8f2642850b0e226a8d8a293722446ca90ab0e24c4488a92228284887f3242f4988c52e411b16c4796b12ecf8ad0460dc11e8893554c548c936629e358a28f62364b50b0c912c46d7714f2b24c4b90bd222938e105b0bd23c989110ca2942588d2de25c709770f697857c3792f1949a846871236564828910b64782852f2e45b8c62a617a2e4479871594449a92f67d3750c42c5c93605e94b2a21c448911172478e109791e8e9451454c42848894523a2345b0b942c2e47708f3241e4b729249c6310a32c8d95326eb188283399211e4c88eac623452823cb747c23ca904d46c4485b89916c3b82dc91214474e108f156264a111109e1fc97963142858be9050ba1d48e88e94b2be1dca191b47c114850752ba4155912f4b461d0b2e483)))
(br 101
(k 7 19 0x2221668e8810a29660c92cc408629451244ba3a4888e8b310c2453109126e60cb986f2c68d88d88124c53c8e87f2362843c88d28a56c5e8c5132558e311b0ab2cc7194a0a289154c568a9192938a51351268d86f14b1028e96b25e56d1f1630bd24c559362a603f8ca2a55323e8e89915a204a30a328a2b43c8c92be2643f92f11d2050b)
(br 100
(k 8 23 0x3a9272448d87191b4f42824887523c2b64bc859352452d2fa57450452848a6a4143687b1461fc87096922314810872f42441f4870ca0fa628930da0910fa6c8930f659843afa16c1ec7f0a918a18c859460a32343f91f24e204a587d0ce2cc448972f425ca51c68e842ca092715922a5193920acf8170862724bc9f92747449cc091527a2f49cbaa1421b4519061bca58938872a224e8294f14f54c858a8a2a4c4b197d14b24e8e8489270922043f99d11e5f44c9422f429e54d2f0c621cad91b20a4755d5ec30e9c92612d49c56d1d262504a991b11542c4753930a5d44e57d11d574828bd6c42d653ca18872c65049127a4c40871b4910fa8e848a0a22a3f91b11523a1fc2ea165758d08f20a4c450885a5a29e51a425c828cd91727085984913e46c418e30a154c29820c5987f18a9395d236338e127221cab)
(br 98
(k 8 30 0x142146146508870a216ca0845a8a5e8969324c4b90862349a83a95344421c11aa981442a25143faa6bf90e2dcbb92f2222542487b2844449128cb589a83318c4dd0b047aa65149ba9608d18c814742be2045c8a64dd270474b910a3c94508742ca884912a4d48885ca4e11a4c8a92cc0ca888bd2c22a45c90b0a34749b04c86d4446c8551521364087b11d2f45092e21617a25d1d0810f24685c9323e82cd270a14bcaa93511a2b42151d0ee16318c810b347ce111d1160bd2e4b32ac142a79591021ec468972622ad1b)
(br 85
(k 4 11 0x10524c3687f14f2cc9a86313644450897)
(br 113
(k 1 0 0x0)
(br 86
(k 5 18 0x4525e5144d97a42c4f8611325c85c9c24d4529312a22dc48883)
(br 152
(k 4 7 0x8312f1e47089115228c4bc71)
(br 72
(k 5 18 0x9385988b0b70fa24c5488506622c834744f87926e50c9792d085284b6961)
(br 94
(k 8 23 0x811261240de5184f24e07d28c3f95223ca110a08124c1e4a32c66ca3a46c10a46c1f48f0ea4d48587f21cb32862b647c49d4308e9b207950ca288722d4b1732969c850abe161474a094554c5945d11d2a64284791d142598365431460a3285390a1946a285194323e478938a30891fcb308f943166388812150508508528d5912f27225eb293f25a28c4bc96a9e4f4a28978a32722289c92f2a6a0a4211d4fcaf8458d194654ca18b3242a7a165c824ea18ca4d82844791f1524bc3e9272960fa49a3a50c8d8b32344849785b17228c990084b91e4284332164d43d88111e15f12650a8a1428e85d0a11443889929426447829481364a99111522243289b1462cc9714323e54c4b849a422a62e52f08f4d424d1d08725e598cc94528ce1)
(k 8 28 0x20a08a504674a58b89412cd1d2a24854f0be67c664b08675372a25243f94f54c8fa4e0ce528458c626e28cb992157c4d88eaee08a8d852ada0712856311d0a347d5b090aa626ea591b2c6a2849d5d38424c528431362042988b1c24f84e4a0aba2841f53d50c50428c852864f41f455105174b68938de14248470aa627a8daca06f474a19650a12949e8519c25b442a5e1465952d05308b4746d0a50ad8ba1fd1d1462a44f48e9020ca20431a7208a428be93d14aaf91b0712a22a44088558c7081c47914a23cca9710c62827096307d1262dcb88a52c638437aa60c6328a788f27a63caf96d26eb292d0cc83)))))))))))
(br 76
(br 112
(k 5 19 0x950ee59893304514d72b617c2aca510a1c422c3047d2e49a86908d2842e44298a1724f4b715a1362accd)
(br 107
(br 188
(k 7 25 0x28c1f46685490a4188fb1e24c529733041ccad10217f25cbd09aa964fc1429a93f29e5ac4d51f2a220493aa658457d850652a49683fa8e12e51d0b01954530449961102294204bd504cb04fa6a49c9697328611a5198a16654ca389f19e5588793f24e4b4a1a220e62045491f17a2b4628ab48c07932cad20a1fc9189b13e2a4b09411462945e8e227e0fa5286f0da27c558b338c182b68ad12626c508ab18a20c8f)
(br 181
(k 7 19 0x1562444784892627c45935136156668cf11a0ab41433cb32b41c4790fe25c2f4a89521722345086d21e33c4d982156628558565690ab5ec126a3a8aa990523e2965c84bc73222b190f15364cc189fae628a2e52d0c642ccb)
(br 174
(k 8 24 0xcb0b90bd22c490ce112888ab085a8a4083d8c218aa0822cad17238ca19230ce2944d8ab2c62cc251522144d49707b097504832a20ca18a38c6792f35ebf943246102142a089f2e4888ab14120c5294925a1eca31410a321cc694333e58c48d5111e42cc794b27e53c93b061110ca2e48d87928c6786119a22c558850ab2a4968bd15ab683e83b83e9426086597a1463c8a52161166786f0a123448c8f13611e2e4830a125a1e45193e222524659523f83a81e8fa33c5e8cd12e234568a91c42844d45594154cb18812e6524718b925a4450f)
(k 8 26 0x2049ea5e61c2cc97a165cc2e497a9625e4191111143c5453f0871668f8a28b2a0a4f5270b950c20a5e92708124eb294746c1465f44b96f1522ccaf8bd0a932c49ccf1561564988faa252c46d0f1c69e8b6a8a1722946785c8a50c112e398b311e1ac678fa1725e85c9960723c8918b32ad6507d2341743048d14a30a8224e4bc42cb791f22252c8da9e1944481954111251d052863345153f1692ca9c8b6b0a1612e2564a0a9e1d49092f5f45252308914a18c9194311e38c8d85f4d5951531c646c595232865148893f0a59969a85ca1623cc51511724452d10519a2a46781c97a2045051b11e38c71))))
(br 102
(k 8 35 0x13544496896a6e48c8f88f8185350da58ca59392924f48f18a0a4a392f0f233c9b87715127c91854d1128aae8458732843881848326c5241ac9f25cad0575512b48a891142558a792a1061534dcd18773265cc3f9391734b454d1f11f22c4d89a9563989a8c622a2ad2f2c66580b265aa642cb392f0fa18c4488f1111454d49686315647cc515328432c7107b2541c4659472162859324e60c4d8a991524e51563286b58575350da2a4428a5122304b691f15332c939630cb16e859491355ac4a94f46c14f1ac5087f24e47ccb07326c4787b0a127c91a0a3245e84f9591434b44f50b28a0d282893a3e25e6584d97a5c8e3)
(br 147
(k 8 20 0xcf13612a62891196156b58b0a9e17a4dc97891a921b44991f196a0827c438813244d89789f67c56891aba25e558919161224555307f514b916b0a1b5a66d37282574b29632461fc58c810bd1823c81e54526e6581cd651650dcaeaa62a62b4ab065a8a31a222f24dcb093d27e50cad8cf123324a489323e32cb58a98bd4542054f48423e5983096e1663b87d1452e42e48b0cb2b41d49115208a64821c1cc5f32c9715616e5046f03d17a2dc3e8c91523f86089b1724fa0a28a314548851662428f8b2af227e36891a7a524e3)
(br 70
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 86
(k 4 8 0x2e4398970529164d4cb13e4bc888c5)
(br 113
(k 3 6 0x5045b4cb13e1ec598c5)
(k 8 26 0x950b259ca187d0cb20c32ca1246504478a5848c4786f31a4f4ae97aa28750c21cc2242725ea7a454398610ba27d0505d3040f52f0bd0b40fe3988511e27c628891f44550f14513e1463e88b2164183e82290a24c4782d22a22c9c8611364146595622a224314bd216282598830bd24c308cb10e23c4f99208514622ca296724623d5921e27a508da08f1f45e83fa1e27a418750bd414308cb0ba47c910c0a7a5b44f4a5a5e574215390a110c1029e89e92252c6093727e8288292f17a448574a318a324458851223a86495d16518242c90a7a2a29c8ba2b210a28cae8fa24c4d88b1962441fc5d10b3147312f05d42c610a9937414a89652babe8b68278892f42f541122a28978b2a424e4a28daa782d621c912cc508a52b62b25b8ab13628cae9430214ada9e42c8a96b1669797a216348ac90b15626c419161424f8a79732e260c4f96b286a391b28a9697206d27a1e4c299628579)))))))))
(br 69
(br 174
(br 113
(k 5 12 0x12d0a33143889710a2948885d11a0fe14a4748732c4787b)
(br 112
(k 5 15 0x4bcc512e1725594132624c1365e96e4f49c88793936423c5ca4610f365310a133448d27)
(br 108
(k 6 18 0x1962f454851142524418952da1c4b095f20a4c411e5088316e1e4af8a0a0a20aa189b1054f41f56512323a5e8829433022943e96d2625141f4830f25184e51d4b4b91652b4888cf)
(br 136
(k 5 23 0x9743c8f95125a18cd721633c4a95b26252c938a999a20c4d92313e17a518a28e6112478b7)
(k 8 27 0x5e92d2962e62a6829ae2a69790b0c546c47867a862b64d88524e25426e5e99a20c335232a211e9887d0e619652848ca18a30e25dc8796d1ae26ca297a27c30aa29732ce20c3098129250c4995110a32cb693d31a35c87a824c421e529415642143154105584a4b539262146284c69512961cd6108524c694c79ae2caba8b28e20e2b682d9060bd18a594a110665a3a2c21c4cd0a18a314f4e57128a604b095914b4743e827d5349c5057308948c184cd414b90a526a4c41469a89b326658528c264438832cbd204a88b7216334ad15301cca9a1e0fe5eac220c349394749a887a8246c4d59d07f50c2f43fa16172ba8a4ab207f32c558cd4141363fa4617a4289195b1730d708f3153928e5241c5810c55444aa3a2b2989430bd12a968ada2a26a8d85e9152a233d050a142c3d94617a32c32d0f1465b85190f2b4a9)))))
(br 181
(k 8 29 0x18a23a102594c554cab0811446553511a0cd444ad14a24c35c474ab1d4af866a3609791e4d55310e4848d8ad0ee49c2146f0fe3149b95b2f42a45688611a2b50b28617a2e4569360fe35c39a0a1ae27c2a4c525c0ea2345695f27c498bd36416c62873156364cf0870872a43886b12a42c4d90524e2344b8a51432b49a96e1523142dc509360b9524d715624c8d8c62822968e88d31e334ad88fa7a2a68a96f26a4848785ca5a29693854d4b5141724747324e33d370861723189b32c172498ada5e49cb786b9690b94848f8cb33652c4b97b11d365530ab33c23c678d742c4db261ae32ce3)
(br 113
(k 2 3 0x2e49e8ab)
(br 112
(k 6 22 0xa085e8ad4bca59791122da9890f2aa49c9a93d35c9185e94326c17c970a115a6685c86f2b627ca98971565cc1c4ad0c21fc518832dc20d1f0ad25452c4d85e95a2849e9b22462842e49f1ae17c4d89c93d28cc5)
(br 160
(k 8 27 0x23c548cb126474398ab10623a918970da1ae4f82f4a49ae8780d72a53911a50c9795923e5d49a96527a152878291964848a91b314a3057ccb126634ba88eae65843e9424dc398a313620cb689f51443ca296d4c43145496e0cf16e2ad1d24e4549e8711265b42890525418a8e90f0bd25c4f87711e284418932c250c8d90519e254d9053cd932c4d9432464dc4794a14626e21490aa626c28d5b11d5cc695431434bc4749ea1623a9184748522a2ac48c2d2ca408828850f225455a7204db0a6551d3140655c45290f24e5251d5f42be4f4a31362dcb887a0d23889e8c51472624dc62aa6296b988fa3657c3c99627a10e10e65a3a1c46d1052964744753909c98a6254522a2a650d2712727a978a294b13659ca49810e249c9e92f2da564b2a462a646c8594311e314d72f4b9)
(k 8 24 0x15a509260570de6b91d32d5311e18c4185e9462542a65eaf61ae988156ad8cb10e8e8d70445532344088f17a568558c662833d7352c196a98a346c25c6ba161562f43a85d21610c3887f0c620c568890ab244314cf33456c9b0c550c2443b87f23a42cb694314633c6b84997a5284446591b1364890b17a50c2b4c51465b832ca92aa20caf8cf12650c828951420e65286295a6c89782f4c5a3a594ac86319a63c21cc50a348465ab614a56c7311d24c1b251cb487d1225b4bd96f2ea8e91f242594ac8b2a4e5155313914226e23cb98d71268ea161a35ec9b17346c4f44d85ea5ea182848faa6244b394306323c2f4ab13d2dc4dc7d08f16d3645b89c8fe1f44e4d723e5941c89128c32d3113128654ccd414b9))))))
(br 62
(br 174
(br 112
(k 6 19 0x127127364ad86ca5e4f4bd9692b24144098b2a651c858398850fe50455a3a0bd4bd0f12f2c2518478ab4d425d23)
(br 107
(k 7 30 0x8f2f44084d89e91e23e25e889462041d4830bd1c420c4b94a0fe42871865106509821c65b4b48ad19e43c3288124c4f86683f953304828a50a133c448e32cc28c4195615614a1fc2996131a5a4a28730d21d4668c10e328ca12da454328608f21bc14a5493e0ee27c8111223c28c978a09824983aa9224e58428d4141446d2d17a5c8468bd25a2acc5)
(br 113
(k 6 16 0x4448f92d0b32147f0a128c52c8f0ab51428ca29261461fc9b13e0a15942051123e5b8305592a46345b51d5a423cbda6214625cc5)
(br 92
(k 8 27 0x31a5e454a511215c478650de2b447d8307f0c94bc8a98d2d251444956192364450a09b23c85b8d925e22451023cc916e308510e2284568d22a4304810c128c49c9316d1923a85196527c324c5081085504bd17d0c9564cd15130601e94624c48c7f1752a48310a18c18228d831e4d915158428c650609b228c4086510a2dc3494212f5ccab07922496813cc15941463c8ab0d2204c50ba965112308b291e24c5447132428c4297a8e8127504b747cc094726e2544983091e19c284851025a4504a90ea1c48a9650a14f4624ab2b214264838a4633505)
(k 8 23 0x14a4445e9691121cca890f13e2dc4b8cd15214a51810e888a113e939b21423352f13517aa3825cbd42c54ca091d10e1ec56854a1e2148d8a5054a3a2345849517b49c214a51435f4cf96f17b21e8d99210f3348e96e15646c890cd20a2b41d51d5a42a4a30c904b88515a254859055b48f3645b466a8a1560ab474832be1944445084f334388a31b24544d849d11282a284792a19a8d98229648c49d4528654c8d8a109715642c3495321e0a43d8792f2284cd14a5e88e90514510a2b4b087124e5e8d90bd0e43489f19e504a88a921e11a25a8ea6217a5282ea8ea96584428ab08529421c430c16ac8d8878e61822486c99e26a6699213e23ca34dcb306ca3a5848d9451022dc46854a3e5649a8474a917c678ab1374b45689b97a23e28cb28a097a11a608b70bd2c2304d914151456ab6334c5)))))
(br 160
(br 94
(k 8 29 0x7089711a68c8a8a514610c358a11565982c23f9522445992110224c28cd91152c23647090a25eb297224e678268b30e24d851a8a23a21493842a1e384c502ac8f9a314249d3d4748d8a59433325f49192f2c210c4286b14643c938d93849f8a92f224e8a97f14a204a284d3045843f8e114a324678a124e1ac2e4d90ae2044b8c117c172285614dc4dcad9592fa414aa84b8a32fa2ac59a8a1c4a496d1428884d8429565e4b28a524224c599891c2204508a98e25142cc214932e424c5f222314d7)
(br 142
(k 8 25 0x21e1b224ea88390fe10e858912464f4b313e0ab3049710f1224f4b097909a1726c95209f2e49e92a0fe4d85991f0be4dc2a4d917216c488a896326a3198a13e172172a996f0d94dcb08652cc2386b0be1bc43c939511dc2e49312e1ec4089b2840d2364c512a47ca489b14a1565c89ba162049e85c9423329189328c314142ca90e1565c8a5514314364988632ce4d4b089523e1824d891142445952c6294b713f0b75d505054511324a48d914251452862946304cf15119e4448f855a7a2962ad3f24e414d717313d49ce1)
(k 8 30 0x214c11ae10a38ca50419ae548910b33645fcc917f4c4388598c50b1a2293a6e1c6af8166b2afa365492b60a5304184c9312584408a92e435c5957d10b2e51520a15652464893972414a595338424425c28d5f1221bc5b89395623c4a84d0a294a5c982182548690b93644dc549792a2254888854142e53109333c10a2e4b30f6304548d916126a33c8f26e262719920872224c4268cf10a608d92b64149b09b066414be8d72ce4d45b9233856d0a99c2294364b918a5446790f1c60e1594d7090aa68f83845b8cf1aea493123ec6835ca51c2d88518c4927365054f42cc11b4f485306584548910a21bc3488112627cb92626e4519952222349a89b0b9384594b72aa172a28468d71c66345189b8e21945fc5f0e3254a48be99256cdc8ab0a293d294b90b34c4c10b94143646493114a304ad88133ca1)))
(br 167
(br 133
(k 7 30 0x51535316584669832a61cb31e5249ea7e364829a310217c3786c8bd2e4568772be166678a508f17a57c4b8cd5153713524c54d470b316b52d7309127ea885eac63844d4d72862a24d52f09e9c2514b28afa8e4bd210a527a58ca989316e3146b9430cd2f51b)
(br 130
(k 7 19 0x49cb31a12f2668b71492966c893aca19ead8adb3e23eb486c9460b912733cad13d36452a8a12733d510cd50c16e938d719a8d8365652ee4d4c489b12e23450a422ca2a66c93d0d2204bb88d13615a508970b335c2451d1274449a8cd0b92a4585432f4364166488d9236204398e210e4285997a544908bd8b92362f49094a1724984fd7b24e1229089729611ecf9512acc9)
(br 141
(k 1 0 0x0)
(br 136
(k 7 23 0x2ccbda3a59c9f8c4b1657c5e8812aa364b788f9355142cc4dd831372846c85e98a26eaf92f54c23ca2881142968439511b235c5b88f2b44dcb08c528a5649392d2e64bca88c92c6668b98530ab3355b097a6e20cb694912a2845988115a57ca30474c517b60c8f8a115a514bba9657c2cccd0de1fc418a31ae4d89b88ea5e3644094506e24c3f8d71466789b8a9a6a554969634c420d43)
(k 8 25 0x2421ae4c43352f2c29a83162e4b99772be584b321e5a54b146ac84182925e93552ccf8812d24852f6242c2c694521e3649305cd2f52c989271025bca28a333c35c4dccd25a28c9096160c2b57d2c626a32a43d6b2e64c4268d924e2e42421352f5944389aa6e2424089bb0633d530a9a8a4b4c195f21e54454d732c626c524d751c26aa98b92965f4b796327e49ce10d90b917a1b29b85995218c3065c942306398a53042da2f5a10ca558549460a989e609ae254296558bd11a254648a32443048110f1822dca99952c667c2cd450d625a4097914651c9aac205e9666087112a204418a126c47cb08d931454c9a93d31e4b4ac9cb2c65953114b1b23046299e3422dc628950ab142488650c120cbc85c99217a4b89b19e5b55b04b91e43ce118312d2621569796152c678d710231460ca32c65f4a2aa28e82f49094b2a233cba88d1c25549aa5e59543)))))
(k 7 23 0x59a5e17a6b8b794b25e51cac8952b628451a7a242a18a1ac21263982f52f26a2b43291f12a1cc508814fc4bcd90398772cc2f88110e214c90d91422b53103095626c9199a2b617a55895314122599a32fe48cad8a118a2dc408629568e8b793f262284b094b21eb185252320a938a494b2ca484be9052464fcb9))))
(br 55
(br 160
(br 112
(k 5 11 0x284856346b89a10a23a4a98a1842c25eaca1722f4d91214f43148d)
(br 107
(k 6 14 0x32c2e44b95633c468524a126c1e8558ba21e54ca88611534f42f49111a21e8d9520cb2ac4792328617c4698a0513049f05e98223c4d90b24e48cb692f28620c388269392e521)
(k 8 21 0x25c730c528c284cf08e98a52438923146254b706c99648c498951923284dc0b47309a6285d16e234a90b749c4f843c4da3a0a30f2204c52926cc909454fc979270a348cab14505098aa997a1222a62448a9512425148789f1232ad370da52c468b717a4785ea8646c16e4693d38c26c32c4844a92328c60c9b0831b43ca3e23a1226c8cb0d91b43ca620919468f86d1224288e8429825584e455a3a23a879212ea514af9152ca2446053d31423e9ea861460a342c979310da6c8369362ac8f0ab0ab474319433244141b5ad30a244b294532a081364514c50950d42296121e1c4488c10134d91564090a156368879928e83651d10a594ae8c9286be893a420ca214b097528a32452cb793d26e8e9650c15f58d284272624a30a92842dc7119626c3649328624e52d8d0911744756125e1b2b288f8ab454bd08f0d927a2a4a4898a3e8288e98a26c648ab27cb9)))
(br 167
(br 141
(k 5 20 0x27a42c479725e4aa97d2da33c468d724e9c95910b4dc24ca1aca1468f8828bd48496931)
(br 133
(k 7 23 0x21ccd1726589b8cd2224d86b91e12f334b70b733c5185c9af12e54c285370f2234a58470b223cbc96708d17252c40865ac66289b99e1726685495334633cb716b5cc6ba3a11d32c6c92118a25c4695d0b960ca58c132415a5c9c20b926c5693d2ce4d4888cd196554a29a31ae54d6d)
(br 169
(k 8 27 0x3151d28a4e49885d2de3041b2314b094927a17a9c92f474a30ac92721e47c4a87129236412a3a1ac4196e2342451107618a569350b915a6685b860969112204648d910a106518989722629b96115a9f9210888e62141991d1464849115f47ccb0b919aa181725e8c116e52428cd90a33241cccd0d611e41a3a2342ac9a8792925549e95911a2f4649372be27e8899617256855a4e1469795219a1962ea488951b25f428d5d2aa4f4b683999a9f95f13f5149090f07349c5e92f0d64b8468bd25e4c49c92723e50cd70d726a4e4a186ba2223a938330d22344a8879924846c84fc1587330e58d1d36620c908d72be6586b9272724f52f24c47435d2733c21c28447c324624d92c29f946594b3847a8617a9085ea4e5c88d13133c6b8a492e156668a28b932d05)
(k 8 24 0x2b24e49f91d0bd2acb699902f52d2a25ac6b8ab2e4b691d4bc0e14bcaca86418979395243648e93927e5656f0e12344fc57d435142ac3896d2925ad3506519135c62a2232c39937020d8318358c5e8b99562e2c5848a5e23e1962ac5e972b4a3a12f5cd7708eab24f496aca25e15223a489722b46792623a4684dc5689312e5545e8c51ae62c2dc8f60d35022b0635c9788d32633cac8c115abd80e64d8a911a25c23cc51928e8ad17a33cd909738420cb19393264b424d672aa4fcae9692f63656116b5144bd5f1351c2a184988eb062acb78b199a26eb98989b249c11ec1af65142b5434446344f42e5832b28e96511d5eca186b91a2e6a28b79315a42e5774154b))))
(k 6 19 0xcd09314547c859231b250c9a8bd2b42b46096e1c4b085e8a328423c418a135c20c810409b224c95051a92648c509f25e23c6c89fa161e4918a115d2f44e51d11d11d2f54911d1fcb9)))
(br 150
(k 1 0 0x0)
(br 48
(br 102
(k 4 13 0x514952461dc8790527e8f9351362b4428ab)
(br 182
(k 8 27 0x85384294cb0428912c28e8e1324294d70d2122718ac8cf9513024e49088daca2364153d28aa08510e11824185509b1c23046513e5c819441905087144c11221a45592a1661226599e16614a6489f28a2dc829b21414755d05b92a474750950c114aa08f2166095504b924235c67821cc12c246c7187b11e4f46594a324a287a0e11c6608609361824787910a46c304ab0ea194294d725c30443d3d091444bc82d1051949c8d92c254854465a8244421c708d72f65983f952164488e30889825b8cf2421966c89b87519e134418e31826481c5415748d1120c127c478b71ae5649090f26a244ad)
(br 103
(k 6 19 0xc5304474d70f61c43c9421a4244a90a92dc244b311d43c0da608629228888124223a6c8254c111b3644894a18a11e364b333e46cbe8c1242204314ab3241fc6c91b28a24531)
(br 92
(k 8 24 0x23a0509661951d20a4842a89528a1e4474b70a9174408659432425143b8d72fa2a43c8b3077152484a284d27a23c5d29470a8220a28a0ca6c93f14a13c3850f4741949eafa0f25491508720a4f4318a921e53cbdaba1c2418910ea4d824c508d916e484a29710872548a9650c94f41755f1c2a08709ae1d41d08e8d88a91829e9392365cc48c8d89167c829152ca196a2842a42a095604f4d933e4d9450e2485411ae16c314708890e2284b315d1d43646085d28a4843a96e0a1504651924543d1412a21422acb2ade2441561d8871b29e89eab250c47d450a54546d15d6742dcad01343695133e6093d0c143c70921504548ab15a194474368ad35c8a89118a3249f)
(k 8 34 0x6094518a12a5588514a1825b84382dc2f8492fa3048710210b21ccb2c246cd911b2ac5849b88f0fe5282ac192439662dc419712d62924d8cb47454c4193d56caf91b43c9081662dc4b8432fa0b49a9792361243298226e6583f9560ba2352708d17c3644d0c54c41fc690f257c4086d21c11d32c871564da8a1530b709721cc51062a6558509634dd1d0da46c4745d15327a42c8d94a2a64f43188d18a21e4f48f99646cb899257c8a96508751491060a3a4dc909271524f5051312ba718398254d90f61746287f0f20cc5b87114a59848956136429c2a08194c118a2959d06085748e91a4187114a17428a6089b14a2a65492f32c9e8549563854101342e9824f470a822943889311e38c408cb1562245b0da484bd89135c3148f88f1ae2acad)))))
(br 92
(k 7 22 0xa48bd14117a4c48e95312648d5d23e52c9383f91d05e23cb309e1942f49b0c5284594ad09b11e10a5b8a30ca608ae94118a2b4d70931232f45093128a4742b4c11654e4ab02d926324939450d21e413cad282314328a127c4c4a29391b22b4a195918a1ad2829c9592fa50c9393128a2f456aca2846d)
(br 85
(k 6 15 0x4d9823244296514656c23c5989f147594ad07343c2f4b71ae17a43cc5042992574468ad0853145e8b32842726489b0ca5a43c94514a2b44892a2624bc2853924e1dc8789197a314cd)
(k 8 32 0x790468690e6b699121e1ac28ade16c2f84d2a624c6b885044a921c41d9651ae3043686b0fe43c3d88525c4d4429464788109b5fc1365290612323e25c448b323cad08f14654ca10a156c14925c4294323cad8830bd2b4518489425b8468ad04bcbd15a4796648c509b20b793d2fa43d1f0d21343b8851424788112626c5192a0e6272858952824742989116647c8793508f5842dc9b1424f85b89711a18c3b8d70ad27c598a331415a5b83484aa3e2f4334ad0f2124bc96619a194a105b94262866889294474469490f631487959142399650bd0ca6c85090520417c9f0b324c294d706b9263644d846a921663a8524b31ae3290f19a2f42245f2b61666282f4b32dcc104797a27c988d72722723649092326243cc11662dca35143641665186ca9613c2cc9f0b35740ea224b32f4ad91e484a185992643c9388518a204c9)))))))))))
(br 136
(br 152
(br 160
(br 107
(k 5 12 0xab2a627628cc511e11aa18732465147182aca93545986a8b791e514c1)
(br 72
(k 8 29 0x2a623a9d8872be1c46a88f03f96a2ac9391535a5649d0a75b42d49529a0fa1cc2da4742995621c4d11e1bc6a8388ca09429d1529a25a4a8b512709e4e992514b2832da12a62a6b688f26a514a69792ca0fa4e9491841666489d0a929c6a8b736419655855926414a28d91464d8558479664dc4e859ac6678234a6992274408d550c19e5996226e325230b31591b229c284c9274518b691e08f2968e837ada5484792e09a324aa8d90cf23c49d370954fc73064a3a6cd1514b24622c87a5a1b2324479153322d48792d2863f84b4cb11d1a4810919b2a2867a5e62855c5b96f11e1b47d18d2841b2565373144086ca8a354c114329654cab9632ea5346a8250ca1a44586125e554a289d1632dce3)
(k 8 31 0x969632ea5a53b2ba5643cac25b44693f18248c2884799e3644fc55ade1974ed371aa3069a8296539652d4ab90f12e1fc478649562966286aa7618ab98630ab1cc3144152758c324204cb28c54cd913721eb6814ca737668c65abe0629423655308e94257cc199658cb719e0658ab2b2a9a3a354ae98211e182559372cc534518c921e2deab95d2764b44dccf48c871615143145b9c62c4a184e862a6e2ac50c8129226a314690b535432cb70d529c2d423cc52c431427d372cc49c2fe3498a9185b4d951418a6c8d538c9b)))
(br 145
(k 7 23 0xb316a0568caa29820e24089da6e2baa982a595112274910c16b4588c913753426ecb8953143047311e18a4585254535c2842749106e18c4a88f35a2c4648c135416f33c9c95910e23da336a32462a5a1523056d15316a4dc4dcc51aa8e83e8a90b3274d099919260c6a96f0de35c16d39334474e3)
(br 167
(br 157
(k 7 28 0xa594e24c3188b2f657cb99aa0d55dcc48ad2b25a4c298f2f64b45b8c09a52ea2745393f09352c9c8811822b452d9911a2dd8314b5cc24d8b32ca48c50bd8a360c3196918a9b82eaab95d0c54b4a4959272c19932be5cda309bb06584cd0c50aaa6a2dc629961aab99491834dc2c2c0abe398518aa8d560cd70b9b06a18ae91d23ea98558c92f235ce3)
(k 8 27 0x5bd3f0cd55cae93928a0c9152b08539aa514b986a9ae11e6697b4b44b55f25e0ab29cc1830449ccb2be274ad1622cc3887f11e3649116e3145146b52729257ccd07313f334c90d919228c5b97b2de23cc1949534554a2a722f62d55d08b16a2ba559ae2f6cc89ba3aa989c94d27e414ae95716568c4dac643c0ad554ac96314ec182459d23a8788eac22f6ae86588b5dcaf89aa864b42c25bcbab0633caf8c516221e8e9391924b4b488b33414ec1a4e51406694eab8c52725e4b09632aa332524bc95ac19590e649ca297325a9b88e95f2de314668b1312554335052e68f92f52c52c9c85389b1569389116e55ca18a1a5a35ce3))
(br 113
(k 4 14 0x5749694b2ae5cc8f93b25e4dcaa8ae9962c46b8c5)
(br 174
(k 8 25 0x55c6caaa5a85aa1e9d826d5558c318a305ba5a1ae8796d584b788f28a1965585aa5e2a66092708b0b08538499b23043a9aa4d9452e626a49d532d49784da1e18d4b09d96a6782ac2852729cc990f18264833d4b25e59c878b711e156649661aea1855d4b24e57c52cd52de16c5589b1ae32cbd85396e1425694510258c6090f33443c7304eccb13f57cc919e304cc8d91465ecb18b72b25144d9490cd19e4bc878c1ac21965a86694e58c3049b2ee21eaf85a8c11566a8a9a8a09b32cd952c1aa2753b1462cd5513b2a65145595a0cf2aca28364a492f0f25e42fa962a65b9af336554b39631165aa4e146584569651b25bd2d08f1162dc6089b50c7d)
(k 8 21 0x47866a6e298b8a7618a5888e8872246a8970509aa3f8810c532c2249b0fa2b41122a8939963063f97314b18c4d8c52ac54c668d92dc0f266a0a0d909110e4195a106b984193a1526494d0b747425aa595527610eb989511d324a687f24c2accf11f25a2aa24c2244ea6a1225ba96514cb0a1a9621cd596f18157c459551435ed270a599d354b786aac25248eb2615a086a698a04f92f52d3715626a8e97728a26e4d89baaa09610e9bae65986289ba7651820cd52aa6b833c910712744b8d91422c43e8d509d59427c49ca5a6e13a6496321e55cde8cf1a426d050cb1aa32433d4b4b426c828fe30216ea9a3a07924421d2720426e594ad2ae5d46a98225a43cd70c12ae5949694d2a632427ca98c92e60f29688b2ae5345353b24425d1d14635cab5e4b5))))))
(br 98
(br 107
(k 8 24 0xada8228215696851a6a4e54f0a158c4d5872aa4545048b055a82978a78de49c32d1f10f25e32c530a699665c268ad2aa2829791524e16d3b12d42c2544b8a350c43c27e1cd7313954c2d88b17aa089791e25a248b9a1658caa943112a284c85f4a68e62fab185b116244608ad97a1a54121650c810a995b08f6149797f0a9134bc8a68ab5548f943504c5a461431324b9452c614c6783999625a4f834973234568ab0ab23a0e697aa6b585348e8ad15b4b4a911d13cb1851a8a0a630840a4e0e2918690cb156bc96a1025344485f0e24745896b15a284e3)
(br 102
(k 7 23 0x27c13212e9689f1cc318cf1452dc1cc8d0974557314f4d49389b8fa64c4b42849914d53ca993509226e468548fa2754311d58c0994b44895325ea1963152538e304894e1a44dca91825991f1792da474c28a7aa64bcb18b326a38d0f09786327e5849a88f53c8a9270cca8a54c3687f26a49cc1ad655c52cb315329c54d0f1c655923)
(br 142
(br 145
(k 7 25 0x1621f4508c115219254c8f1a913a318388b7af22345086f38248817ca90de25c908c9326184969270a94e4e18110ab2c44dcd912d2458508f38626e2fb3216730aad86ca6ebe88588f312a285085091e3251f06cb0a304b39272a6136d68c9296c88c289b89518256c4089d2443245b1531fc27464a1e192908acb2251456cd916f3325149b99113634b2e2d541)
(br 113
(k 4 7 0x5154b27626e5ac8f89f1464ec7d)
(br 188
(k 7 26 0x15711e4fcb888b0d259c4fd5b2de5ecb295115b53c53d350532d425cb9957162534b315317a9082ad371b2ac8a796f1376042d4a32242de649374e46444eca30a34dc538b34b429ea994d22a544b797715343c96855a76b582cd372a22a6b39612f656c96a4e26e2ccd188f1565ac9b0a09512c29092719e0fa9d97107f2cc5aac609725a64c9397356c349630c92cc4b5710a62d50b)
(br 194
(k 7 24 0xa9865c2f5592844789f162378372b613eb585489122c564a70920e66c8488a12342849d93615226cd78a60e63e8364752cc2cc28ac394f28c2cd6105892e2856b4b416d4b47316d26e4b4a3136594c48c4ac22cc4694543c2da9b9393125ec4ed3f16647c47d6f0a3584979211374b454d0b32414c0b2a088b1530a128c939521f46590e18c1523e9660591f4c113629c589561395a44ec25d4f4dd63)
(k 8 24 0x4e8a78a09632a25a50f54c908a7a4e29e9795927229e9685e94f29a52c9d92d0630fa5382fab214ec89390a721e4d8a78ea0de44823ca71822c4599c311246a6e2ae29c4e95107343cc493b2c6b58398a312e2c4969160851892e64dd41146644979921465e8750a790e548c0a7222c4689b07d0a45444a88b2245cd8714e2c4ab0a988792e53c8595b2763023585992f1cc2cc630be5bc2a659ac614e5199206592e67cb306e2142cc8f15958c2cd890b51bc53c630b528c25aa0ae61560ea39916137324a72a40ab1464b91f2a49b14129e2e6a987517a28c1524392e0640e6548b22dc1948b0720fa5a89d1c40de6486494e26eac8b528a2acb1054c732a4c88b525a4082448b14f2e658c9d8a79363782a55329c96826c5394525ca316a5083788b1562d422d5925a0c6538a31245ac9b9b928a564b986311e22c1bc7322561)))))
(br 71
(k 1 0 0x0)
(br 147
(k 8 31 0x6ca6e5a82792e2143f85b0866a4a885f3264ec5b8304b32ac1b25995227414b25ca98ad23e598650ee17c9d8b713ac18812b622c5085094b16f505230548a10a122d532463982545314148cb68d91bc1cc2dc5985f16a14d3f13e4c8a78a596e08953cb338c10c13cb30e6346a795b2c21667184ba2ab18a08b513716247c67966246448850ad22c4dc4dcb315a6085a95225a2d4990b514c1cc9193a0c215a4594f16a1cca112313e2a43f89196a55821ca5a6e29e5587527648c8f87f132719361662a6558332c64dc2d54312e5381cd372be654c394f07615ca086c8990d94dca99662a6548891162862b4a10650e6378468920bd1364b902282264a68810a150d630a62de264b38d1aa656d2315916d48c9d1232c254c2684095a234a296a2a6155364b306527c378b10922845a8bd13a33c2a8a732491)
(k 6 19 0x27c605792ee5849c843cb3a46604a58a32c65154113a1455051f11f4fc4b4db88d32611cab93f0de52c8789d15614c31ad626e8a8b58a116a554c196123e18c558734d44dcac96153c48ce3))))))
(br 86
(br 182
(k 8 29 0x13705f0e312752cb98a313242ccf96f32d2d0e62c424e4d8e32a65b8afa2a1c69086596626e484c10d527c53d1f13a0bd182575271462cc6588d2b6264ab1431c654d2f05589949ccf11e14349c49d3723e24e82a8a25a878828878549224181baba2ac24443cb995353c7327213e54c4ec9a96e25a6793907d4bc5382192e1152dcab13642c23d430ab49c9912f20ab18a28ab2ae23c8f96220a5984187d2861848298238ccd1351664bc9c92d14542c6a8e32761aa2aca992650c5e46a97a28c264b110521e678458bd162aa8659121c654cb190b22a4e4a19270b62145195557450cb193b2a6548978731c6609ae05889d25e4c99e1325e94509a08a668d50cd30523)
(br 164
(k 8 30 0x27c279aa32c538b105096723e24c3c96a2c44f89196e25ca986795638c3985a93619eae84d8aa92248c559aa26e1bc398ab366534c19452869f84d8e31624586593f25e2c456ccf2bea782d58729e594a695d2f21e44c89d1c62c45b94e9381f46510e24e2d4912ae38c9798227e4bc4ed1f26e5e8264ab0ab29c6090545424c8794526eb588f09128623cb589ba5e16e20c5b1272865095d2ae25e878a2a3e29e4fc9ba0a25e598e310f11e0952333448c47cd18d529a4fcb529e908a28668a9a1e4c93520a26aa796f15328a4556b16f55432c8b0cb2d40aa9229196a5aca789322a4d4589aa38cd7)
(k 8 27 0xbe6a9150ab04891226c932ba1229194327245421a4e2c42a6939153065cca198217f24c9197a24e485590b128c23e3e9c604d96a2791f15659853cbd08732c8b0a9a9e07d29e6592f2e654c91a7639816a9f94b2862a4a6a4e2f4ae9052b64e49790f22a5656312727c478a994313b2864e44a92d24c4f8a314f12a558b311e2c423cc11c66b89386595616a5ad5b143644bf85594f4dc4799e1b25aca783e91220a2466c89ba861cc458a7a7293849ab21ae5ad695143644b8cb0d51525a93720a2745188f04338ca7)))
(br 80
(br 164
(br 107
(k 6 26 0xa08a19162348f28a4145187d16a16a12e5e85e8f616cb586312a2442f4a929e2144395311e22c1f49f1411624984591a07a559aa0bd23c9908320a43ca08a332c1aaa08e615d304559661534bc2ad23334504e3)
(br 145
(k 5 21 0x5595d26e38cba9430c959482833cb5514c389baf217a2d44eaaa4e4b30de1664c8cd1aa23c9d88b)
(br 130
(k 3 3 0x27e18326d3b)
(br 170
(k 6 18 0xae8538b709a324548c11661542d4bd12e5e40692b62d46b0aac699f33a25ca290e1262f2a9afa0fa398a194126c1aa65aba938e3)
(br 144
(k 5 15 0xc98a996f1aa326ad92f504b991f27229e9b97528a57c87943)
(br 142
(k 8 29 0x49c5b89d2a24e4548299370209aa5044a89d2d42a4c907516a488648c62c42f4b329c086498be1a451427c85a6e6085a99e26e1922ad4b19ebd814c3d93f26e6495908649c5999a0d64dc9b0cd2a62f4a2ab60912ad9317328a4ecc49511362ac4794624e13e9d95328a28cb497b21654425c9b11eb183249b8fa3986692f43c49c15924439b1a2c6b4a9653cb58a313f43c53cc493534a49ca91272c68589faa22d6a98858a32a658c3994f51429d390ab0fe6699624e58c6a97b2e61cc3f8a30548792d66c54134e5ec51a7632eb483ea8a2c624c518cd166234d295143cb788f2164e55d085a6e09329d4b21e49c3989b22c324e3)
(k 7 24 0xcd13f324a0816a5753f2f2a586330e1ccb781cd5d166a08c69562829a826aa607d27450416d7b2ac5a8731e52714129647dc305a8cf49ca7848a7e67c54ca193b30657cb79515ec50d592d24e4ab8a309758ce189397a14f49d752e69b853d2f0c492f52c5596723e63cbf96f2be4ecad885a9e54d2727ea2856ca99633356b0c923c2c666a1e136244e3)))))))
(br 145
(k 5 21 0x26e6087113a3544dcbd06e52c5892d2d2254ad823a761bc9c8ae9c617ac888b1272dc21cc9)
(br 176
(br 107
(k 6 18 0xb5112474498e30e6214478a3216164474a92b22cc2a4599560b11bccd0668b54b46593228a2829d92116a56c1c54314123c0f26a88f152968ab1452ccbd)
(br 113
(k 3 4 0x14b03ea3a504c9)
(br 57
(k 6 20 0x7d4749687513a26cac94516e33a07d2dca081bca90e24dc5987b21664a3a23a2c8a30f22b24389b1322b2a28cd32c5888b)
(k 8 25 0xae2745a8790b51523d93b0a0a3a1226494325a484d508722c21c59ab223a1f48102426a87b16653a3a43c418951921fc9308317a478122599432e65ea8a1aa564a288f27c2a49395609a9925395928a43c1ed050bd4b4b29510ae0fe4b4bc85b2b2594a290535411e6493e2042ccab33407f3247d2142cc4289d0c223c559731162044f9621590b1a824394e5a45a8429062542f87d2dc2446494613a2d45585aa6e19a2dc9aa8628c9099e17a4d8334ab26424c0c22d5412ca4d4ae8b70d51123e937106938991521aa60cad9734b4518c91532cc3552f1635141aa648810bd5641465488116e3e864af20912a42f8b71aa204a8ad210e1665e91222c2246791f21e22c9b0a906e5aa3a27e4d4b495d28a4843552d25e1bc5184c95914643a1631a5149d96312a43cb48971062044d951116264cd15314f24e2fe53c678b72d63ea3a26ca2897ae627e1fc8715333420ca0ab62642a4a32accb))))
(k 8 31 0x2ba608bd05e8ab12a56c9b8fa1b44f94b2f653c324a728a14e3d86599e21432ca098250d272d224e9c8234be95d32c29c871ae60ca1a6a04895628c9b94532d2d0bd13617a4392d1465a46096e1521224488116e5f4515691924e44789393a8f865887939286214478712e6282549652a2254d719e4b441873146458b105ead25e42a2449691272442254517a658b4a6e07d624a71512a424e488a310226ca2a5a5a82f55913a54458995127224b586ba9e21421ca70a723435d450d74e411abca16112b48469924b5210d707d0e643ca59392ba29ca28bd8caa981fc5baa65585e93a2c44dc9b2cc35ce3))))
(br 113
(k 5 14 0x1ae19214e9388f23e504ab95528a48c5b8c111635d49)
(br 74
(k 8 28 0x24e2d4a788d12e2744d8a30de4ec4b41fd271272a65a91f09b274cb11e2045b84e9aa2c44dca88cb3042c45aa8a0fa06932cab8652d4518c125e2344888f1aa2c4d90d74e416a33ca08c108e8fa9b893a8a2644dd431ae47cb30ab2741dc52ca0a3a21c3243a96d4dc8788e90f2de54d4f0f21264484ea3e28c54cd70a326c43cc109b182a286b932659390679412cc574c126e918938cf21628cb19432725144d89918248cb703eb3a35ca191f2463788e89190f35cb10979ae1f460d2723e16a4e9451321964d85498223a9b89f0992dc32d1528648c58a760b71f4d55242cc488d529a122264cb0de47c8e86515d3248a99a1962a46c8b119a2ac8b09108e848a4e23a5985490e2d44985b5240c65493a28cc913210e2ccd91021925589b0c91665882cd492722a43196e1aa26d0509b4b4a7)
(k 8 23 0x6483e9821361fc2cd270de5585393256c3253b2862465488b0a72c419210e2ccb39565e51d2421e4aa91f1631569399623a2ad6f0a935c14e648bd0a90cb474b50ab4dc49d4320a20a6b84ba462342aa21cb5304d514f14b13e6c43389315242cb19431ae5986b97a3248784d88590e1e46b9961960fa5e4b52aa4ec5190f16217ca189f0de9b8659162b82ccab0a74dc29c2692335453c4594520a2d49d9965542c45a8bda9e93847449cd71e4535550bd194b5b0e265530a70fa2acb98539662345489913e25c4d8a320a48c9d01f4cb4744d8d510e1826b86a93a22c588e60a714b2ce59a3a25c4d91f14f43ca189915d48c4595520a47824cb315227432cab1622aa9d85a9ae1bc4796b132414cf)))))))
(br 130
(br 92
(br 188
(br 135
(k 8 28 0x4841961352d15a524a291527ac097b13a2f4668d71562cc32cd902ac872a46586e1523345eb120508fe65ad60a96245195f2f622c7192316627c669362424548e93d28a6244094909f4c45583f9b20feb58fa2621061c4458a32422754123c1fc22c504830d45682708327c4d85993a15c3649589b2e2204b095927a28298945073275630b183c906a088628c9196e13b65c47aba1362b2514cb96f2ba534a593732c8a93d27635c6693214f32e31223c57d152daa0a7a5f4908990f25ac669820e24c4c9)
(br 143
(k 8 29 0x9698d2ea5eca992313a4f48e8fe042a9a5b46a89e8d22f44e8c4a5aa08310e22a68e8938452924744e942574d90a1a926484b54956c2da48c959811026c8c92beab8cd16d35c8a8509532e61fcc08d52ba28c9197b286a282dc815a436a2749e98f2ce664b98a32a65d4b49572b62369d8b9a8a52c5e86522a475411aeb080872d4b319220432c3f9261064fa4e2b4b49570e326c6a97324623c32ca09272a448ca30cb2dc49d1512b1aa538648e316e668a58d54ed310c92824c854c6596f5146c95f14f5045944d1450388faa09495b432cad1411ae6a8a985a5530d93543ca8224eb297a2868a893a6215353cafad69083985690616a50c428a29962649313d28c0caa09522ae8a8a2a421425982696e15a918cd2ba6084ac9da8a4849188513624c5b8a923a304e1)
(br 167
(br 141
(k 8 20 0x1431212dc669892164ec5492727a14e5cca994328e4eca694b28a5a4b09b21463021a4d91ae64ca18cd2a69c824c6515628c9e8b52b2354ab8a7242e2829d212761c828d3927a55cc906518142c42c9697b5ac5755f10b55d490a314d1394b55f28a5c41968ea160cb1fc458992e2274b71211b2598458d91dc634968930a6538968931966a8365d950c5583e9ae4f414d54cd92c650cb298f1162645c5451561bd270830c22645386f15647a8213d2e2a08b8885996908ab1ae49c66ada28632c598a32f65a4b296d16a514b09212ba2b4c1)
(br 142
(k 7 21 0x3f90663d9b0279064389095655c96885ae628a364a387319617c4da6e07f42c5194710b58cb98cd1163b8518b535c49c42c4194e35cc98ab2e6378a09931564b44e5732dc514ada921367189ca7607d0c229cb496327a4850b1561665b98923c49cc90b70cb2a53108f28e49ce1)
(k 8 29 0x16f50cb094928a42c9c85054325a13950c2196b3366acc996554c50d632b62acbd096a8656c5586f26cbd9311654dc6056d1433842747316110a1cc9e92d2963344587d2c650c59cae9532e25945f0cd4c4c68c91c227aac841af617a17a3e89d07e4c4a1a420be166334a28930c62428581f21c2d84391656cc783f32c142598a92da4b4bd9932b654c22caf94e60c1f85e13918d2cc98abe1432cc5710e5f49e8c6a8a2a6458af88326c968fe14b2ccd70cb141214ad93d1364b4ab10b2fa282a58a09312c61cd653165ec52d450832acb70c115a35c4585695620c428731632dc594631532f4a18a1a5a37a4e25aab93b)))
(br 175
(br 47
(k 7 14 0x27249c50449d2d36428cc918224e5a8a0a86236668519ae1467085c54129254c3353921656c7093d29c49c6592d146334b1a620a73546b851992304ae8e145435ca08a090b2ca1e4a997a29c5a93122a38454d270ad4e521)
(k 8 27 0xa1a421345e84f0ca1cc565472c21e4b593929a4f45395d1574ec8a8a0a622626489696a242708a999a29a5b436449ac22a69895b2b25f42cce1141484084b749c564615412e230459d2724229aa4a3624e17748c4d0c945422d0b16e3849b896a4214224e269215843246ab461923858d0d546c2d42d44d11220c9687d1aa6c8a91272422746b845a72324708969214c448498a461ae568f21313548a8328f24d8568a0a7a608455311422646099a09e5046097b14b55c5051b181484518a92724544e55d0d929c49c5b9165293e29a1266c93d2165749c8b71065cc7186c8c650ca498d2d20feab8418632e6354a18e32169b85bad628c1fd2d1c326e4ec9c89ba4e292668c12d68d85044596117a635152ba6a4b889b21638496b2e1321aa9895d1c2918ac870a6e06a968c1272594a98a0a4e4c52104ed2d1fc5b90b2d626c9e93132c24e5089d2ba2b45a8e32462f44c83710618cb588735c6f))
(br 183
(k 7 19 0x61d5312764c29cab2e60ec718319061563988b2c648c3b8a0a1610e658558d9152334608a313a5b8e1085a6e1b24752b1564542565ba4250c668508cd4c455d4b182324918ab8d9182708364a31322ac538b728633464a364784b48d9431bca38b314649cd7)
(k 8 23 0x24228c6c8c119a3245a8ab0d50a1334ae8670a628c3e9af04242c608a90a32ac5a88616a42d230a1264478e108b07115a308a731a1fc5a80716e0ce6488f15d354518708a745423ca90ad30429c1e47f3342d06a89a3046685591e25a909361271c4174c11273849c9150c1194648990e128c6a87093a2166686c95216a49c4589d192364518a92941365a45e8b3504ae9150bd4e47088599248c42d4509b4c4668959ae19a6091e27228246c9e93b2ba51cd926238460d2722a0e69097b1c628cb763c1b2385271362dc5683e9462a4608d519a24e6b93107d1b226e85aae23a2a43246a8fa334a10a1264262504a2ace5249095712b28c42d470b338651c8593d10e2d8b3b0e166bd893ab61774ac9c8b313e5744993130661c6b8ac8c1a82938871aa55ca296b58c718ab8959c21392a51b1aea98c08e124e16a989ab0a9262ab854a722f5231fd7f))))))
(br 152
(br 138
(k 6 28 0x25ac289513d584b991f3421461829eb4a27ae689eb7a25ac681eb5a0caca8a704d1f45651d3021464e9650d55d49c84ea921526599d1925b4668ad)
(k 8 26 0x624af8a523e23a07f47c2ee8faae15287a7a1523e8c089a136b28b6b1a275410d523abd8d706a95f1669e8b516323ab69650ea224a297b15a60815a4fa3e55c9588e91e35ce108e9c22b4a696314e908a38c14e42d54309d3021cc3e88b29a4f4b793948c04d354508b9a3a52465a822b42452d06122cc687513a21e598a314e38ca19232424e4b70d723e1892d4bda965144584eaa6342539430b1943306dc97b2be54d6513d13a35d591821825693924693852c539c249c508d51665b4a692d11d1c4558cb1466049e89114d1ccc919a19b594b984994d286a98939962b2a58a5a7a286a388f2ae5249d89d8d529a3349b9452de2cc71a1e18b52c1fd4527613a719731922beb289ea5a19b57d4d1452a6a48a591e3851f0b2a4e524ab8cb2965044790f58c1f460c9d92628c598b896e58cb28b791f5cc5247f13b384a389caa61c29b8e34754f))
(br 182
(br 102
(k 2 2 0x53915)
(br 112
(k 5 17 0x2d4aba3a296859590a492b1f4365371161b2a098129a2dcc6a422a46089daba24235d231592b42b545)
(br 86
(k 5 18 0x27e8588f1564dca189f14e24e4d8b706ba9ed0a420e447d3d1525a48a995)
(br 144
(k 7 24 0x46cd914114f1735048504210a6588b2aeac8752ca1c4b48b513f13f364c58cb23ea685a9810faa2854d4f2e229e649950e268cc388b23ab092311d28255cb1864b5e54c8f8859ae51491a922c22cc538712829b85285048513f49cbd1062d46b8388ea112a688f93e24e64a86051885192095650623e93736a6344d9431162d6308518a71ae48c4f88f2245a94d2642d4a08d914f5249b84ca8a2166b92308550d2d06f28260915)
(k 8 32 0x47412a28c23e5a860a1e1e88505a5a45493706f474208911aa22d3d10f11f4f46b99f286244610b55ccb28548faa095714152423a9ea9a29c50545048a364746ba5a28a448bd05296e28ca993f0932a4a189b0532ccb185151f4ac2a537059a821966aa1e0c22cc4f93f42c28658c9b887504ce98b23e2cd2714f0548faa090608350420c9f14423ea086916628c878a51220b5a3e4ad3b1665bcb396321623ea288da6e53cae90f1f41882109aba8145410214d55046f5342f427c5394312726cd50d2294354834f410aa794911f26e2ea3e85b0ca46c59d530692cd4105114a29c5999525a574b88692926743a9060655043ead28e81f452a82144518890d21d4b511d27a4dc4796f0fa574d092b28626ec08e214a1d43288f96a164a189514128c5996128a609b248c2c2a490b30264915)))))
(br 176
(br 112
(k 6 14 0x35d27146141134499592fa6c86c8c942c4759d04d1b2428a08a291d16e4ea3e29a515370a29272828e98221628a8e8352ba23a54cc09a528a4ac4d09d5943259d093aba60a722ca55c9594333a4dc214c923e5647d)
(br 133
(k 8 26 0x50c9d4844c9411872f42be145274a1a9e17cbd27e23c3a86f0a7324505650a13646ba7213a4fc4d899236668648a331251c9f8d9286be8459215342825ea2a1929e84fd272424752d13f2de58cc59812fa51cbb93d23a0faac89919a32490a5635e4dca397327e5f4b38d738664ca199727a4549592d302a483a8c9096a42514a724e24ea794108d8c24b44792136466890916b588e8a12de6b4ce98d14648428c284b70ca1746b89b1bca18b32be4fc6697d1b260835cb38aba7aa087714627446cd91662724c94d32a1f4a48c919a4849f)
(br 91
(k 8 33 0x8a96528e504b18a0a364ac2cca1a4e4ec46ca307f1465090f0d547c2f47d0bd2444f8a796b10615c24ea194b2e663ca295915959c2994711b4eca493f12d23c49d2b0b1a4e3795b32ea08938e23544b4ad94317a5349594912d5ac5053d0a71c4282a19831851f16514d3544fa4206f4eca7883146458514c3a82292a188fa765cccd97b28eae84197b166879b217a49d1d0d08a529a4e43089d13629eb19b2484459962d617aa09320509a516622c43963072142ae9ad07d1141098d06132a514c69ad08a084ae89aa081f52d282ac97d0a1274d90a10c29e8a197a1443647122a475891153344f427a9389ea3a60c4f58d2be454b289e95950c364a35045992113b334c1)
(k 8 23 0x3644b5451592865944b56f04196f56d5f2a651d2112d10a10a4f4dba3e5bc388d72c65149fa8225a50c6b96352c47cc119a24214ea189f3122d48794b28e4ec9e99218d4851509d94f4b4ab9632b2114a28afa422cace8af93e30ebe8cd27a9c84d88aabe9b8ac91f28a4ed2b09ca362564e54127e4dcb58b5858cbd53ca296516a9083e9656946350f145624668a0a2a1594857d65414547d4329e4555d23a2722cc9d94b1061874854316553cae8cb121304c4832660a3a52c268b32866b45e8c4a7a514b294d25a454c6a820b193614a5984517a50cc6a820ce37852ca1a826a8ada422829c84983329c29c1fcd5196318498b30b61cc4193e13a1f45a8e228230658ca793611c658b596669cc78c3aee1c55d3642724dc5a8d51b2a796b0bd5044e51d1413046686caba29e4ed4d1214545751f54c0c69087f23a3545a94d27632c4f92d3124f43895d32527))))
(br 164
(br 112
(k 6 17 0xb484e864a869095f28e1566b89f30229a9f8a92761ae4dc9d9231233642752b09d54c4f93f0c952c4756519526d3911d50435c328b71324fc95a8a08e90a58c8f28a57cac89b2765dc6c9412d66055d19d1213251f)
(br 174
(k 6 21 0x654474b7859a1ea097d29e514bd9b251caf86ca5a2e616e95b220e25058111d4dc1fd1b2862be9c8a28993824e4668bd23a5943c9a12869183894330264915)
(br 160
(k 7 27 0x2360fe9e94729e56cb89812ce6c8b389f1368f89ea9a6549f9652ea4dc5d49f98110a4dcbd2d225646cb391f3025d4b2b2e236af82368e90b27a47cc397725623a3f95f624b497105bca58926cab26044c88529a9682b28eb2e62485ac60b353442d1d23e56496a4245429e6c93f21e454364a14eca1842d4d2ca2de8e8ab31252c9f93b25a4f4d7)
(k 8 22 0x5ba425645996711e4ec484cb08b1950b52a4a12b225a909b233446d3913f19a564991ae1534e44f423a54a72509591814ec4f5370b7514a395f1534846041d5214b54f15312b46c4d89d93723a4b4afa9e2f62f66aa422d44c9151ae3349109c96f29ca396522a23cac93b50c29e1a44f8b526e48d5f23a23cc909b8c0a721e49f86aa9a5f421c908b99832a62cd3919613f2849b9928e89c9ae272afa9e59ca189fa561529191525a8588593f16654c8d94b2ce47c6053d11657c2853711d5c4668d71814ec5484fcb195331224c9ea3a57c9092b0b347cd90d90a726c64853c75604bb9151ae4852d17723e4ec8aa862b642ca99630d94f44752b15632442d372be50c668d76456b))))
(br 156
(k 7 23 0x1c42e2ce90b17163db125a35c4f8c910b24e659650a711ed084594a1021422f5912d214853c4d9a52be24ca112349cb192b5742ba3188a04f14e5288118428493b86264ab853d57196594c111d2a64ad3f0549271363049695b0a76bca595753c9f92b22a48d81)
(br 100
(k 1 1 0x143)
(br 83
(k 6 19 0x6a8c78b8966575412a66c804532e2ea826cad256c5593728a1533645489b23e8e82a6a08b536459a9a23e9589915a1c48a90b)
(k 8 28 0x1160a31423549396929a0612dc9d8a350c4748f11d24cd917a24e0c2c488f14655c9683090a4549b0b19b22f48e9962ac1a4b31aea08534d90d9354a28ab23a6045e84916a2cc91053c499433645288523a20c5e88e91e26c254b31ae2ad4117423e5fc5996f26e4acab96914646c4786c91b53c2dd0f0852a48a85ba3a2ac5e8d75047d048ae2d082864587d095ac654c1424e94334a21c598a531a26c488212b6c4a820308fade8870a12044583094a428938a19aab886aa46534d901966a9422464d9531462ccd906c8873542c8d71662489f29a328ab342ac8ad1692764746c8e224e0a15642a89395723658c9590f10a3782b86120c46cb52de326658ab15954c5643791e2c654c5a9ae276284a996f0e657c1b85314a35c4795928c26c9396631265cac9532ae8e937504918ad30446c55d1d2562150b08788f93646c5b91521607a9388f26e1f5412462844e92d15a2f499)))))))))
(br 112
(k 8 31 0xc10a70a12ac598558fe30452c9f4745856d0955549d82856149c49d5908e88e8952f65b49b88f2ac598c13245195511aa889e9b21825246c92727655c4688113a554711555342968e8851822a4892825141949b0a535c27a939532da5684dca32ae4f4a68a71824ec4d87115135c3e94514a2b53119b4d407f3055f2de15250864966918648a911217cad8478e2152a088509b62c1929e88d364a487d2fa13640898ac21524385694a22c0fe4794e2844ea3e15919228c5598215a44823c369825b4329261822b58d18d1e43f89113215a5286ba3a25ca68a70fa22c6c89d4842624091d2464849a897092514599490fe14e5589d15a35c5096a12a5b81fd5328a63cc097311a5949387b1324e4ab93b10a2462cca10b308549c5694e1564582b51f26c1fd0b03d966234269852c21bc338811568e89384ea3e1a44293b2ae4e4409231c41665692e0f623e515312dc5848e8ab304cd)
(br 108
(br 142
(k 8 28 0x9e83e93d112644ce94d11e5c4909664e41425a85909215c3684d544c283e8ba1d44085f0d21cc468a50b52a60c60e608ab19375244598312647c858a8aa629c518a79212e22949c94114e544b32845ec8111a2825d4ae94d0a25641086914a5c4b49392a2204a907d0212d48932c2243e823d51524398a530a14253ca693924e1a4b48b52a2294a93243546486d13d1f4524cf11a27a9b85491e1cc529812821945bada0a329c354a128a294b889b28228a6788b24429c3e9412f426e5a982142324e3)
(k 8 30 0x2943c8971412d42892d2720e2304399392852711e29cb30cf2dc9093b05a9366a82cc6794f23e5cc518d54b44e98103d96d2ae4ad6315f50446cb325a47c505371161bc28293a9e23626ca727228ca9a7a1421428d9532da2ba4f44089b2da93a8a27a8785a8a54840d254d3d13d5044686f242514c10a516e5482ba1fcb494b29eb1853306164a695123e4e4458712dc294ae9662a4908950a513653aaa6580992853d14e1bc6aa4e1c44e881099304354b524228c4799214b14e4ecad853a86938a323e43c9188f0e25e88789ea3ea4833c4c89d16e9380b65ba4e254d50c92f487923116304a48a5244294e3))
(br 100
(k 8 32 0x54a96093354448812c6938a5a6e32e9189d2f228c2d4a521e4553110a30454c9590f246478612d62c22f29888513e274558489312d4c888102545587f4c456d7929c4282cc7d152478695444dca518249d1d00aa488a32a43287d09a58442d1b0da204a713a2ac428610be14e5e86914a304a108e94f4c48589394214e328988a723d211270a3525870918d554453d0b0c217c349915740a12cd31276aa88e9511cc49c24e1fc2cc711464ec4a96a14a5585a8ab474294a94c41512a4b321620c3183e90b24c1f45f146a485989894a49c32955146304278871cc12ea4b0e12d42ca8aba658a89270a129439a720b349c9913104796650c9390b13a2ae9c84e952354a70a1294524cf0a72ac23e4744f95b26e4786f15658c91873089355511023042846109d264cd047c90aa250c54a9e4d4ae8a78b52945189f94e46ce3)
(br 102
(k 5 22 0x4c44c52721643c5e91d25a5b43ea9e2946789d13e23a46c919562dc5996b2ba22c53949)
(br 84
(k 4 13 0x378992aa22c6a8bd292244678ad14e15a5a87d)
(br 72
(k 6 24 0x48c5696a7188918228c4a969116294679414c4c396b22a1424f4cc8d50c21f45aa4e2f48e8609491564c41026096a2542f47d13e5ac519ae0cf1ae909271825a4528b70a659838cb729c2b499)
(br 158
(k 6 19 0x112282264ad8bd0be28ca10950aba9e132a08a5284cb1531aeb58508e21ae27e4496a48c4c44a84ca4e59853d272b4c129229c3e88b)
(br 94
(k 7 23 0x1ae14116a1c46083cade182b08608924d4559ae29c1c46094a2924d88522a90832c4b937166614328ad11e29ca12641353b0555450469964dca48b711d29c9188e9661664d8c1132908a495a28c9d9424553905283d8711aa4dcad91658c3e8bca8209322c490812ca4c853a860fa5a86095a5084754161450459060a863492349cb48aa84588e94e2c2304b504b8b52849922a18256885484ae93b0e24496d)
(k 8 28 0x16e718ab0fe22cb59412ba214539691232244a88f91d0a4a425b85a85a9424ac1c69095a4553112a0b0a425295d12a2428ea8a12ab4822cb74e44749d09b14a44843d1d2accb1411aa2ac4749327260c9194349c2745a99e11d14a9089b2cc24e9093203089712b32c3193f26a49c2b4892b21cc3555511e28c428a54844c865956234a12720b5485412d6574b689535c24e24e5a95a5642991d1555042b423e4d96a112939150e629e8e893ab21362841e5370e6474ac9960872acb31590e2a0a6219d2826644f8918d72d45ba62254b597d1840ad216a79272fa27c5b8de9c8ab941574564bc94a264c1))))))))))
(br 138
(br 112
(k 1 0 0x0)
(br 100
(br 83
(k 8 31 0x954744ec518752ca5c49b95f4c4418651565644c53511264c598474950a0a6a474b18332e25441bca326e1dc4c88131432cd50d520c474930c52c413e8d96614146d5913a0ea4ec890891662643588311e559220a918a61cb298b2d62ac65922aa8468bd1621648e89512e52848a5e2da294a09432be4f49b8952aa5649798712e9c82552742c46c8f8d511e274559532d6654b18b10b10d52623b91216c5e99a11d24498a421795442f4a32f624c13e17a54d5f1fca59372b630a9c98f2560fe9f8934ec50c1e89323e2f4550af93f2b69dada27623a9cb3a1854ed6b15618a4c49c96523e4aca997b29a474b6a5e07116658d410c64758704fd7913118d3b17a474cd048a829388f84891d13aa08d527e3342a99115f4c44ecb113b17c3a8a1ad626250c96aa22cc47a9223a2f5211271274b48e89d19a85857c9789d4ecc58b333a5eca699123a544bc96d24e27a4b45599d2d2988d5574b9)
(br 102
(k 1 1 0x179)
(br 55
(k 8 35 0x1392425c44b8c11524d49788f87725a264489490e609694650cae9850a34bc8e8b126e1469889d2e41226293e0fea486b1069d82ac7710e354b786b1064fc6305190a23a4389d3225243597a234aa80fe9d9465244695532c608a90a1972938438d5196a585195f0d64c4d497d0be2c45e87331e304b788711a2a4aaa364d42e42e4a342c28c28d1d33c32c9702763892128c8e8952e4858c116225c6789f0472ac4693515213a4c5270d65549350454458c2e4a312e1ccb692b2166298b23c2e489)
(k 8 27 0x8f244908c515625c51939152242529472e23049a82653b13e50c8580fe5c93e17a58cb304c966658ad92e2ac3489a8ada764391f3145dc428d606a4749390611d2e44511d29aa488e8cb8a6a4e56ca195f216bc8b126a304548a691a0c2a489d9462fad698d1945e48d93529212285b220be52821d1d0d25d4a39891022ac5194304c91b4ec42d1d1491668f92109949c51d2f2e467a7a039a3a5e48d9433146087f1062345488eb2233c9b9490cf42c4b8a326a47a8212f1025c91204f442972194678ab0d620c46828cc532d3b23a18a4e862b2225c5490b26a49c60a822255d0a088127221c4796d30e5acb9254aa931))))
(br 96
(k 8 26 0x2ae354528ac99646aba3e8d70652e44a94730e4bc9e8513225f4aa90f2d62421662961e45195b14a4ec6b8fa8784dd1d2ba46c4888d314938a9ab20de27e26e5486f24257c4ed0f2aa12e564c513b5e42cc8f0b32424dc9b13b136ad92f1f4ab06115143c950cb12a314990b5a7627abe9212a24bc4ed5f1660a61325188307211c2a8632a21325b92f1262444749b13111e2647f24e4844c579093aa626c329665589e96f46ca1972a085854114a1946696d2924f4988892aa4dd391352b25245c9552b45050b)
(k 8 30 0xb10c5162624b8965316878cf062a8209fa8254c6aa622c21a8a986a952314aea1e61cce85bc4c50f5049b96d24eba8cfad61564289b94e09d8de5e4a8a624dca996b30e56c71131296319728e8a097a2a62b49b88787913a5949baba21e628cf19a5c55f12116b18a5849591b312172a59565b4a195f51c5054d2aa31e2ba9b89d19a244aa92b2420d7504659712422ba598c89123344892b10a56cb28bd30e5aca9a1e9785043553b1022c43550f0791c4b919a0d52ac3e89514633c658c52445684994e19a5985ca5650ca3a5a0b115b4fcac9472364bcb09212e49594926e5b49e95515a22498a7242c28290a6a242282c39791965743e92d19a4b88e887a624b43e95d23412f4ec669432ba524b190b2e49388d26a25c99))))
(br 142
(br 98
(br 152
(br 167
(k 7 24 0x2a51b029cab12e5051b11a60cb18c95345a49ba7211e2caa99837142acb4a7e0de4fc878b13044d8459535845dc0bb1247c10e1a46c8b727221e8f8cf2cc9786f0ab18d4dc3051b25a504ac96f5cc45a960c155c90a6a25aa882accb0b1022ca92bad68b114e5c9466d49c93705f08743cbc89d26eb08c92a64bd3b13738c2a6bf8e326e55cb5)
(br 156
(k 5 16 0x8f14e284649672c6302a994715d4ece184da7e146c49c1366246a894b)
(br 160
(k 8 26 0x2a4518539421a428cb524608746cb30711cc21cab0299a304d26c6f16651c174ab27e2763485996a30ad892b0ab15d43d1b1ad32c4eca10ab142a981cc71324b908f13a05352d532366c8b89232769b95901c58926e6491b1b25656d0cb166196558a111e2e62cc43d1f0e632cd88b53241925494609a31a9d95d5b40794ecab997324b8a5ab082ad530e66ccd29370ba5b43b9672c62cc3189f99658440839a3e48c364919632ce8788f8a9a7e43cb0839b2eb88468a30a12ba919672c654c11e438a32ce58c9f10f2055715326e2ae518630e646c55c7d27e9d8cb8ab2c21cc65d3b33cc107110e2d2196549610f26084b8ba19b54c95a3e9a8534b915251cb492b16a2345591b26e0f23b83b98254c9f8b68d25642d4c92c6284b1)
(k 8 26 0x4dc3f81e52326e1725853b23638c2763c93f54cb50a893f2d4a3a5a09196a47d9735a18c4795330212f2d5371c658d4d04b8678ab2a431af21848b0b1334398cb8e327e17c6b93b1421249195352c08154c488ab0c259cb29573129f90f2c246c9198201d4b94b42751f2cc4d881276192399630a718c13a25c4d9591f4cb1631a41f48910f22c4dc399420691425c88b16a25ca307f14d2e41e44b8c9174d9052d531b247c979373242f88107d18c458a12e226e348cd1ae26c0ba3e8b7146644508e60fa96b0226e9f89793f38c564535b114d6b4c88951574d4b6a461664fc4fc8fa964ac1c88109f14c3189b86348c5098218f58455cc125e146bb8389b22a667d3f0a7192a68e3236296b183ea6a1166685c9ae182364a685f17243c9b23d5d))))
(br 176
(br 113
(k 5 12 0x2d609b53ccb1372145b47f13e5bc4785189b47c2d4a10a122c2d47b)
(br 112
(k 7 20 0x19214f2de244c917a5185e85088b11227ca32e61429784f24e5c8518519726a45889b16e29c4f8a11570c627c3b0ce4285f4a0a764f428d570ce2ae449275e40e6508b9ade55c0f4c90922762848915d2f4278b199a29ea5ad217a4bcb3049c771e4408519572145a8a15945cd1f0a311f5cc4096326a1469d95d4e40e62ad0f1822d4b484329e2446b85c96e58c4489716655c9c8a70912f553)
(k 8 26 0x19129c29cb19272843787d32643c5a8ac8b11961f45caa60910c24b4408a11622d5412b64dc388971960ab0cc1f496a1e2fa6592f11f254255672cc2a4504ab1622d4ac8cb26e25c6f0ac92218c968b329c32c5043193525e4b4a717c25c428ab95246ca398116a5185392d54425aa08bd1024f44492f23e49c9d8951421c45a85993e0e25389d2a2166b18cb05a885504a994f26e4bca693d21651cac95128cb90b30970b325a5cc4d0c64f4c683e9560a647896ad228c43c87061285412ca544733242da3c850a824d4a88aba5a096a9e5c8d70ba5cc44873136574a330216628c56c8596310b484b39272e423c9395154c545810908de1fc7332452c974e408713e599632722a6658cf276276318971591cc1e45c95921e2a46589111e51a8221e90890942544c1)))
(br 158
(k 8 29 0x558b505c85f2143793b33a166b183b96a2f225ca388116a6047d14d5a4c90c9284324a30923323484b88154446c429521962e48f93b1022845486f62406343cb787313e23c8f8559662a65a8a119ea09820fa2d4891531cb2acdc865a9a4ec8f8534b32f54b18924247cb89b113b3045099d2ca9184085e921166648a329c46c33cc156443c43cb308510f12e2d54d1824ec25ca350443c27ea590f54c2d86328a25d5114f14eac8534c4a823045c8a31cc1c43189748c28253c81136509b22a65ac479932965f4398ab10a624b48971425643645a8a148c8b13f043992538858c928cc98ab16654491a721814e49094f28255c9d840a3e27ce108b1561f4e3)
(br 188
(br 112
(k 5 16 0x13516f157214514aba9a2e4399272d2a089d8d2594ae8a111224255c55d6f29e9c92b08521e19d51)
(br 108
(k 7 18 0x6125c2d5210e69b8691414b425c5a8e254450430896ab64dcc91370c91cc5b92d1c64089c83eab62d5230a2a82b38a89232425c89d89689d93f3244dd2353448d510e229a459222e20a922c56ca719243814c871bc5a84f8c925a1e53b093a72b394227648c318c495123638c8b2d22829096515b4b44b5671372cc504a6a9e2465e856d3b5750f13f14d23cc187f2362e4508a0a764dd2b)
(k 8 33 0x1632a62de9196919a2244f95b0ab29d3936214eb684931a5eca28a32d614eae92b091869162184a2a72335370b711e2149d2e44888d12e039a9a4acc489d2da33e9b83fab60c2658938b625c1cd8d0b324e53853ad2312214a3504ae99d3620fe2cca885094622428cad93721c16d8126a0de58a726485449da824b44486915228c3899d3625c4588d714226cb509fa82ac853c5e96b2a21fc53c47ab659c588a723627c14f4b437a725fc4f95649cb92762344b89116a45821461437a7614c969512ce16a2149da462829a992282b59651415a4a2971362674ae88b43c284a0855c2ea6e504b91662825e8a794111a25c508d7136589690a333a969231850a0ab658cce8b32e6b796519622425c674e421c9689712d2e45994e27e58ca28892d248c29d374ac2e4b50a786f26a51d6f21e5b49692b6252114117d55cbd8a321e5b4458a716a2f49a9652ba514a88aba4226e44890892282969691696c47d)))
(br 182
(br 112
(k 6 16 0x48d4114625ca395d2961929a96505190a9c8a096616f5049592f13e5c4a98b91a426ca792f26a5c487a3e14128c91a7610a0c921448d6f2ba5c860ad24e5510b90b95443c9372de48473)
(br 156
(k 6 18 0xc650447d2325a3249d91b1c613a28cb906f13b28cab95626e26e6c91b60448cd704ecb12e2544b294b2ae558892ba1c44d9811b225c7191609d3244b8a5ac62aca7)
(br 172
(k 5 14 0x7524255c5c8b10d9504a886595733a29c9b8a98be64851916624244a68c152c364e32460c97152d)
(k 8 26 0x10f36455822d0f484938e3a76182535371716242d5230a5aa24282a65bd733248785892e48cae890827cc91564dcb316e2c41a4649723086489116e6e44b8b126e388b488a13a4dc5c93b0d21726c96a13ada8a68b96243651b1850a22c57d0469b221e5c9821b22f48b5042a6388b913e26c4b9270425345589d2364dcbe93b14d3643648516222ca91210c907124267cdca9a4dc8d9891361726c97d10aa094e2ba3620a31722346930428dc9082144dca8222438c5189d0a229c4f8970e61ec38c8d1926c85585b9511568792318c23c1a4c133c182a88ea0c1504910e3674ab8bd0422a243c978752462f5210e35940b90e253cae91b23e14490982a09571124bcb28c96247d0a08c16ac55d2137219638d810b56749188b14e5bc214bd16221e54d1f0608e2549652765c53503256f2146c8908b9624be838a366752d))))
(br 112
(k 6 15 0x2aca991f0a28ee2c9371457045c8bd15714e28c850519572e43b9a925e53cc0aba26e47d650ab90a48c59a42172b88a5b2210b1c31246690f1162444b8855bca1)
(br 145
(k 7 19 0x156648b316e35cec8a3504d687d06448b242214509712b21855b2724dc599b216f504978cf1bc65cb49211c43245986f17a5c43e91e14235cb115d25428a22c0852ad390a22cc64aae1929b8b79971bc958858c95cc324bd2762566ca824bcb9)
(k 8 26 0x4e44dc1b2858a98b122ca5864ac649d3935aa78a2ad614f4b52108b192718b302ba51a6e2b696a72192598b18c925662442ab21723654b05c96656c6695647ca708d25a1c47d055c284d92f60fa9093b4dd4f23e608c08e328a65cb391f2c64bca595327e4ecaea1e1225cc29e5dcad93b2e55731a192b483792e5142e4599b22ae6b89b0398b324e5a5c5136192d88ab25a3e82e4a11561f4b70b316e1bd2108d99254c6c93b43c2e4510731924689c864966364bd0599732e42cd212c40fa26cab0a66448f84d9b21c426cb91372a62b69da1e2a6678559626083e8b913929a6495b0be26c908ab29c54c9f89f95311a5153b26e1928f95b28e46c2350b0959924287d07d3041f50f053a6e43c8d8ab0e2304508379924b84b90b2c4a30a12e626e4084b94b11e5bc93aa61b2b38cf05886f29626d3912e5e85d1211021cc5895647c5350f22d41))))))))
(br 92
(br 112
(br 107
(k 8 36 0x9c946ab95d12b2ae479272961161265193e04324c95b2e0a34ec5b0ab14220428d471061941f90a1611526cccd98734e5f4a888f3166acce98f2ce8797f2f642cb792b2722724f99f28a4bc93837296d6828d491cc1463c94713b53cab92125e5bc4bcab1491cc23c97a56126cb897a96b98126b99461fc4594f07f4e485851ab61469d85b2f66cc9388318c6642ad4924e5141f85f0de59c9da4610a22cbd0c9926b584ec9f3065fcb68b506e4ac9094f17a55cb7839a1e1fd53)
(k 8 24 0x59828c8f05252c9d92626c28c5b0278f206d1e53b09320c13c8f0724f85b5692424e4d09b528a2dea885d1a4a48408ae96d2924f9391441525143896116e31a3e93913434861504524499561562dc8510f08f28ca289311652c5253b0a747c978b1a4e12b24c93a4225e10a478b123e918b39665e824c8f16e1fc27c2927650442afa24e13152c9393e5a83c8498a9146b09420f21261c34ec7928c215970979465083c8e21465e91f09d10653827c671460f28f96a5242962987308eb58b38952721cc5087f112598574e196f28c630a314e2cc8f8ba0a0a9255c3888109d2842a29594129e4c49baf21264e41d8672ba4dd6504a1744489c8da5184f0c21f4538bd23e52c4f8b323cc9))
(br 90
(br 147
(k 7 17 0x1668da82362ae823a6e14aa892314952c8599215632c548a5116408a12e235c5b4ae97514a52c1ae59d41624b88cfaa2126408a093d0f2524a89375841e5232ca1d44498210233ea0a422462762769ea820793046589d524328a59532f65e4c494925ab699d03394aa68284930934eca99aa126408918c14dc1424da4214253c409710fe5349198714a1dcb59211d4d9)
(br 100
(k 5 15 0x1a4712ba21c2947f0420dc16d6b12632c518471412ac90879)
(k 8 21 0x29c9692305994d43c609792c20fe959311311b29683f94148c4c49557485aa20841c42d8a315643d3f26e14e13c0e241963282083354c11961b21b8529122de4b4658a72444aaa214e338b591624c55a9609e29ea58f22c25044c43043d16d36445a9629c5847f1221b25047913101c32c166b69b224c0389153443c1e9562da2cd471311962daa083c94a0fe3a8609b21b238852ccb5346101666c8a8a62a58a10ba4395b1c62785049304e9262454b26e4b44597b24628c3543392d1463c9454ec1c460a160d913c6aa424d84b47103094a23eb58590fa204508a8a7e6c53d0ea0ea10e2887d11632c224a315124c30ada27a5ac4997925a504b694e2f6328205516741566a8ba83549f1ae2054b25a5053f2c2166a680e93d2944f4ae8558a51a55102e83a1aa9eb1210e4a84dca3142224458a51f420c3f88b12a1bc499631361f49b85287d4eccb0d50d927a9f92d0fa2cc5194e988408421e4a9)))
(br 83
(k 8 22 0x6528212d1fd3905b8fe938853643a8ab13a2823c85592d2f40489b25096e4e4ab89313aa589c841a62668988d50b72f49e8e21271166a8439b224e559312d24e48d92f4844c46c95306ca5a6a9631464f45eaf60e23346a93b4dc16628c498830de27c5295910a9ca1625a4dca593110624d6d12707109f49ccd1022b64385915128449d6d0811f4244ab14a071106489372ba122969aa2964983e87f23c5e8a30cd06328c3e92713e24d0b090a4e4e99226e49c28c4987126e524a89b220c9887d13a1d4668b32a44c49b)
(br 69
(k 8 28 0x969b22da1bcab9690ca1c414638c4d5ec5348f12318d3131213ea4891a722e627c5091b2a6cb83e89d8ca146b68852ac284548f216d20c04eb989d15654d0f0ab2945196e2725e820c4ec9b0fa0feb996d11e08651c9893754cd91422ac2ac9307928c16e96a7212a21eb695113a6b8285512da2dc529960ab4e4bd5042442725598f2ba5c43897d0bd0fa274489425458910f5ec2ac79292152ad937011e9886a9565495b17ac49495045456d0a51aa4e4b72a618543c8d94926255ca292f27250420d530fe0ccc98bd26e10c2989308128cd90a89424d8e353c28a9ca4e1421425489b1ae2dc3c927156b582f4b716d48c4e8a114627c9b9390bd49c4dccb12326c988a89ae90829e509461bca59671265cc6689f2d63546b87516e5350b)
(br 168
(br 100
(k 6 18 0x146282508284851f4b58b114a3f818c851463b83e8a20c647859b4e1532ccb78a353453c10aa089f90f246575791462ce9c92f0915242423eac22569e8fe4c4a595615b3543f93e282858cd)
(br 102
(k 2 2 0x23d2d)
(br 135
(k 7 19 0x284a52825c4a69910cb2825844f94d1bca481aa5047d1fc308989525c4429490d723ca6aba296504719972a6262ae9562824d8b3953142294438b316f296b88ab0e353d3d14f18b60cae9a7136514a994d25e4847193d4fc4eca989b33a6443094d15658454cc11c6b586a9210cb2146b8378438fe6c86cad226ca6af2146123284128fa2d6c8851ad24844ed7114750434e40a7a53471)
(k 8 21 0x2721b22a62f24e57128428595322142c186aa9a2e6b68ab842af25583ea8aa080fa2acc7a562aead9231714f496a822e6a687548406a9b23e92b0ab5b49e83792125a56cbaae22dac88a912a2e655cc1504ceafa16f2765ac9f89312a054af2508ab1f4588b6a5aa087533a645692c25249885086ca8253c3a9490c225450539015250a4654c518fa98896b22256be8a7ac26355d04b4852722a611cd907f6644a8a3139304a2a82584a49310969b25ac609491c658c4aca092f48cc6aba5a45b05cca153cae8d929a0a7ae2a097f2565349f97b0c24c53d0ab246c88acb3a5945eca7a9229eb086c9411411f4b08852165352d14f4e54b))))
(br 62
(br 167
(k 7 24 0x4f435d3b0ea244bd8cb25a0a9166274b1b1228cbe83d09d982a09590c1524624790ca5b8851531826a8524a10a94c4d90b721e3656d14115632d270caa1e15696a42098af654a6e0fe49cad8631465849b93b2d2574a58a92f4484a0949149244c90a514127a509370ea3650b)
(k 8 32 0x13f27a5b47f0de1b472d8d1462442dc4d0a13644ec810d927a32cd513b1c44e9455045250b34e2823659506a88350455881123244549b15e419627e4ec2ad4b2dc52d235045043d0a15ec2886c8892ca5e4ce8511e4182a0aae98828a46c4f96e0c29388f50485ac216e2acb288913a5ecb685ba4613a548ae982b484c5232923a85582ad41146439312764bc3649f4dc5d436440a4e1565b93d4842766082769f9235044e8b328a28c9e9532925b82a6574d92dc448f201b1825bb0e06f2dc7503ca62bd9210a2878244b70f249c5749d9b29685b85b9272ac6c9370a95e45056d2f669cca92d21e48485ad62460c1a4e274bc8fe1c44f84fd2713b27c9127aa088132a4c44799201269f95648c50a4e1bc8781845b90b1b2429890a22045094a23d411462a4bd))
(br 100
(k 6 23 0xa7921126938b12da2248f842c2cc0fcae89127a6d4b6a4e3f83393e1e54121e334bd8c210b1fc49c1a93b29a56c9791f244b293d31a43cb48890f224e4f97b19a3886593a23c988a3)
(br 55
(k 8 23 0xab0912761cc4d88327a2dcb1a6216e4e8499825ac25a58d0f36430626d4b5ec3123053128c23ea5ada1363649ca6e1b293887a4216e7185b89fa4249cb39311ae24c5193954c4e465a160954c44288f14209115248c32cab0f2988852dc388b6a7228c1426c96729a24c4aa160d529a28cd92da5883298927c32c6c8a121628c9b06ab1226e2685b94204d1b5310a13642850b3042840d4b72da4e84f8b6956304d70354428c10a26c942534558d728a9385b539196624bd1270d942c9686ca561b29b96d1af29227c9694d2ae9188596d246274498a313e4dd73055af2878d748541)
(k 7 20 0xb39592e655c9f85082a43b4f4685752ba9892d0509aabc94513d2da9084085d1426b85e4a142c15627cb689b16642cb719430a6089b12a5b43292129a3c85597a1422143692125a102bca4e1522f25586d2da26c624da8a155c90a721ae2acb10cb27223c8793a31214a509a5076166428438ca49c9e95909d936b684294d11e858509522f4d9)))))))))
(br 152
(br 112
(k 8 31 0x136292ab83b0be5a441ade25c1cc93192608a10fe27c2e95323c0c15bc9c96626cab0ea20416646889142684bc9ad32e1d5370ca1921dc3c8972762849508f8733042f8750ca1249d8a994243c3248126e5480f6328492a4a71160f62246b4a327404a4d8ab91f11e22429c3b2cc0f65095209d21c3d88d19c2343b98243c21e5092e1829d8810a12accd0548f25a866866a7243c908b52c616c518ab0d25b8498478e620c5a93b0b64844f92309554cd7)
(br 113
(k 5 16 0x8d29a29a18c9c87323e21ccb14b26c3f8438e225a5b92313a22c588d7)
(br 107
(k 7 26 0x246041b2aa594111a21cb514a5649c8588f22042d4890d543c658630e624cae8a305a90612e1524fa4632c48c9b1262460de4797343c4f437aa2282ac8812720972d4891411cc4fca33043545488f0e624cae8cb11a96828cb12ac33c5a96625a6688b)
(br 88
(k 6 25 0xab11a4487113526e4bcb889f29a14e5490f15648ccd059152308a8b2a14e498a992a5b4a08b506694e2549b0a136429cb70d21cc608cf)
(br 101
(k 8 27 0xab4fc2ad5115d53c3040fe182a98fa558633325842ad2b0cf182e1a6a4e41492d26099925a3eb0210f044992524249652ea63d5d1f44a94f46c12e6494a21e4dca08c20972aca70ab204244d5073122224298a326e52c1a93a27e224499b319e11c9e83729a0ac4fc4091b2826089511b0973547107132a1123e86aad25045e45913a2558113f52452461137284b519a2821411f4972d24dc1f4cf2a224c27a4bc4895614c244cf14b5444088d14624c254a70a735426e1b96a27425ca53240e23f89d07d33c5a8a757443c8919a548558a49634dc878a32824d88b16e1632dc4389b12628c4485282a69f889142294649066a841a562a64e8a88a124c4dca32d44dcb305b9aa2444d8e629e2951b0d55044dc5049b12224cca8b30fe136399826c89f854ca792e4e4bcad20b34d4b6a6e43d21)
(br 69
(k 2 2 0x6c8b7)
(br 91
(k 6 19 0x4d364a725a43c5192311a1a43989b19e50821c559825e4655410ca1cc4b89113a35443cd92762d4968fa3344a881)
(br 100
(k 8 25 0x52c18d5106659ca984ec4a99a1521fc870b31f4135410d94dc4094e0a9574a087f11ab681c4b34d42a26c89113e504cf0354930a2254599221a44387319e3286687d2244e80e2194a71aa27420c59b060e22a8248be48c4b89308727c679521a44786d020c5995224c9794e2344e87b19e4887328423c97895166518548712721244489129a334508971aa2745193b29414a4b49a9aa1a44688112648c4a8a319e13b4d46ca360fe4e96a12623c318b30e61492a45d12a28cab0389372ba29e54826a8211e468fa1568d84792228223c6c8e6334c1)
(k 7 31 0x64c23d0f0fe2544994f2ce28446ca09526084985b55d06e5c4a79412355316d1cc538a52cc249612f21369082a63e8b52cd510ca2043649d04d853c5a8732824f4b283f93607e21ca11262a653d51304b084992e3e8509225349c89d14a29cb325a4ec328a312a5586f09326e5043e8a516d20cd5054c918912e24f4ce92b304a583eb0223ca4805a53c692ba5c41c9825849591b6548f86514f1cc4f450a8229cb314a5e44e93b1aa9a8cd)))))))))
(br 158
(br 113
(k 4 12 0x3243f95629e49ca113e28c598b71ae48ca688b)
(br 112
(k 7 19 0x5483e95611e54c3789dac609d23cb312347c5197a14909a4d96e1565a8558fe11e2d24d99a27c2f4609274bc5f4609b91462ac3b94113e2d44992a18f2de24c5992f29e1c41ed892465e8a32a25085a8409522f42e859b1210e55851cb319c47d231473045199205599228c4f9b128a0d63d9422ae60891a3e9c8584c112f54cd7)
(br 156
(k 5 15 0x598a32da584a99212d21923350b13630449cab1ae5445b923)
(br 74
(k 7 28 0xcf05588f90e29ca912e28cc5833c499529d85990a166258548be19e398438b314e3f8558b55ec2828d9512764fd4f0b3a8219e59a4e12224c5185194e48d8709309329c2915115252853cb342cc90a935c2a4cd0b31842d49b093224458b7)
(br 69
(k 5 20 0x16ea09370de1844289729a18c489b223c28cbd0e626c558d719a2a687923)
(br 108
(k 7 21 0xc92a4518a536214ea889b2e22f4608cf06a94930ea58a31362f460853a6e5a8418a310a11b2dc9394926e214ad8a32844ec9731226e6083e93623c0d4cf29aa081aaa891f4ec3189dac630453d1b1660b329d71021cb5276a59125149b9590c95341822a541136544cf32c29c6794d0e2324bd9274841920b72ccb38faa09212f6166a78890b35450f15114950523)
(br 83
(k 6 17 0x2cca099224c4291f2b2090ac66497a52cb893b179242544ac94b54c5b89b19a0b30a8ac6b08d50ce97a69d5311b4ec1c58929a6489b524324a3)
(br 55
(k 7 27 0xc1141053c9fb2633c308650e611ca58a925e62cab2166487114647c14f21e4ac8f8d51890e65446a8c110231a8258c9f9924845056b1212d49b864af627e859422966b9961529189f0a9142478cd12126e1829194b19a4d8b7)
(br 90
(k 7 27 0xa494f161294c913e535272b654cab94521e5c4b493f14142c2d2504cb14a5146789f54416b32ca7992504939370e25e5211415bc5b85993612612e658cf2762829385914a1964494227613e29541142a58c08a128c284a891f1415252305298228ca996b2f26b86785313e48c418812ea1c4a9)
(k 8 29 0x52d0b242649930bb8d98c10fe25c43992598d5102a089d13e1cc518a0ac616654867a461d441854d3526e52c318a327e21c9798b033d7717721e4845ea6a4dc2a54f13ea0889316598b494b5ec5dc47141154ab0c086d1825dcb398f10e47d4114f484524891065152701a4bd28a52c3988f304b737269c2a664a760a14849194b1aa1949b04b8d52762044e8ab504d70bd1525d4b08850ca1cc8f8d50bd10e1dcc913e23c0c12f4ac8915045050f09226ca284ba6e194398810b32dc4789d13e196548fa1d4b881f54120cdc9a729a19232c5b89b2b64ec1820833253519648cdc93b1f4488650a12dc93864a4227d411ae558c227635c32ca991f05994f10a3e95721e47c4b96f14623ca11aa35c909b92e2535411cb19e448a096e33551))))))))))
(br 69
(k 5 18 0x8785e849c6a96110a2c52154c3985494650850a720652d43e8cf1626c8a999a2542d5230895b4718b7)
(br 164
(br 80
(br 96
(k 7 28 0x2ad271525ac9a8912a21b2a98a9a9e10e9f84b89526a9b87501126493515c9194116e1372f44d25e47c878fa16531a2249094b0ee2dc7d2aca88d39b25c4364752cc2821344fa6e1665e8b0a422149b07f0d95044913751403542cb313e4d4a88b7136254b511e282236468bd35c504d52722b2718cd)
(br 112
(k 6 21 0xcd0669661665e8530bd28c1ccab08f5444f9650eab089505996f2ca5842d89f15664a720a92de5590a1463243a9531c4584b70b30e628c5b9622d41566489731228c5b89d0923e8d70a90b12f493)
(br 107
(k 5 22 0xc48971aa2d44289f1561cc5989514632c4690f2a24d49c94b19a5acae8a9)
(k 8 39 0x7105a8911261c4d912a1d44b88921604996a4ecd90a21d43646312e2548588932c9b9353541244897a28c29d612460bd584a29660e22f46c8a32765444e88f324141324b307d4dc2895d12e27cb893b14e1d4478a32141961272144f96506a674378772f65ac298fa254c48d52a2166ae82994e11c3549d324478bd16e2a2248790ea2345195617a06327ea09530ea224cb0f223ca590f19e48c648be0d8996388d51a41b26a8950ee24c4789713e28c9a96111a0a88770c22744985308e624378d52ac7d324388e611e2accd04e8cd0ae46c47851246c18730d909e46c3e89d1661ecae9410fe1cc9189721c878a313e2ac13a108649aa6585990a5c410e3e99e224308388d22343a8b88a72dc248bd0f22d4a906c8a325e54cb887526a4eca290b16e5a4a72429c8398a783fac647c399aa4ec679232de214b08ab19a2a49c88f26c0fe539620a7324e3))))
(br 113
(k 4 8 0x2442d4b33243992316e2ce608d7)
(br 107
(k 5 17 0x548e10a35bc3054b0c143ca6844ac2242a28ab09b12e5e84493a3546584a96a4e46692d)
(k 8 25 0x870b314e488a30be484484324912d434853d3543c156244c90b343c2ad530e21246a86a96a5155104d4599923e8871ccb88599210b329c2f4913642d45749a8b512227e8799228ca2824e598fa9b91f0bd0932d48f9b21bc6a89f1526081c49096a1f4478cf15643c9b0bd1826685391f2c42a2ae8911622a490a460fa2ac6483049d88518c9197a08d23cc792f1922c44e86499a1941364792115659ca297a14417a3247d53c19c9f04f89d6251f152598478c10e628c9338424c0fe538a33253915119a0e44889f2c21ec3791b1560ab16a11e709661941c86f26e46c85823c2b953544a9146648b3a82070aa2599371124ecb18930ee32c19cab28228c30885092538348c11d428c4988f1662449d09c94113a5996e0a7aa21344e8c10b329e48887146334c927267829d1f3543245a8930e6588708912822c4678a726c95))))
(br 96
(k 6 30 0x5d49ba825142285f0a21ccbd8a3122334368a50725a4ce89509a192c681f5374846b88f1aa16e8796516a1d42dc6492738c32551)
(br 74
(k 5 17 0xa72a42f90f14618d134910e2648d719a2c43a97b0c22dc5a951)
(br 106
(k 5 16 0x65a6a52c9d97317a558b119a5443889b16e1e4548d7)
(br 107
(k 2 2 0x2f521)
(br 103
(k 5 18 0x488a516620c2722a4cb2acada825ec9090b2a23344d87511e2dc588b5)
(k 8 27 0x3e864818d4f4853731226e858909361624989bae6272a585e8a710654c0fa3d8892cc4f855c598bd1443e95611e4982ad3928ce10334428b3384ab0e232cc49690fa1d45292154409325e4dc9d9350be5e9c24843e8851e44842729b84ba42244a72f6625590438cd29c3287d1361e52d0e111e21cb785f10652c4b89b19a1843892d2b2294718b343c0a329c3988509d12729c7f216122598d88e224e47c2748592223c878c24ec2444e9c223e1c99209d1c264ad22de3c86496226d4102155d384ba9352b24b44b8612d268438439166674282558a717a28c7d0a20650a64ec5994e214658710cb26e2f4ab2744d8cd04385f3246687124e28c3c89b1969c817ce13121c2399272f61946690f13e26c8108f224334a590f1121c43092d14ea88752a41949091b2962949694112132cb50a296906a709650ea564a88b121e4b4b7))))))))))))
(br 144
(br 112
(br 133
(k 7 19 0x4e44d16504d514c51021b241862a7a2744485f09329c29cc902cc4291229c588a32f44f93913216f514c12ca2d5490b308f5bc4087309f35c7101b54117d5343c9a515a1945a9b23246b8a7085314514525391a40f2324852f428ab2a4e10a2b57917316d364408ad0ca2d4629795bcb9)
(br 145
(k 7 19 0xd91372929783f97263c21cad16e1562dc5c83795a2ccbd05c8c55349b96f28a1664b8bd2ee2b45bafe17a12e6c8c913c1fc5b8be13718a6c8b7156534388b92da0dea499f2fe2141dc5f26c5144bc9e97a6b811cbd28a1ec9785e9ae1849c93113d3248f14d0ad4e4ac9772824c4629452fe2fa249530ea544c984786109eb78be966ab8568c516e274399392b61ac4b93133a4bd35)
(br 152
(k 6 18 0x4e46c82b4b33044f9272c61432e55f06c8b94bd590b90b3304bb96310e2d5530b95343649709d2ac5b89b1ae4f449957)
(br 151
(k 7 20 0x16617a2cc9b8ab1ae2742f5452b46fc35ea094932620ca99435b4408ad2d25c827cd91022c43b8832aa25c568b32a2a685e8a324e54ca70b91825a85e89d10a5b8274a6a92554c904295ac285ea6a10f2742f95b059ada5bc4593914ea988514520425cd71452dc554a31a310a9b81d9532ac23e3994310a28cb911f1464dca28b3614c5)
(k 8 25 0x9d17a10a5d454c609b2b6842af22da1fcd289f156c283986c90ac98328ba2645941f9ae29a2a83ca8a5c8174429852ae24cad89d2a622ca19a92e5390b949c5bca48e225c2f25e93913a5b95511a2d4364156365412b61b25c8b31412f56537a17ace9a70ab0bd4d55315a16e264d598f2a24e4b28ada1e49cce8732aa4acac9a75345e49aaae27225d8b03989b33e64cda96518255442a8262c9393930a8f88117321e5dcc092b34647c2f55315116e598a0a4e50d453142dc5044796627c5389d14126e2ac5e98a16e528b51024e455cad4f42cc9e9271ae24c4f87328a47c890c50bd17d13a558b317318a518a4b3217a4f5370c54d44f4a6aaa30541112204c9)))))
(br 107
(br 90
(k 7 23 0x9a8a393609694f2d20d46927e4d4a296115a5084d55511232c2244d3045254108928c32c590a327a524859231824c89e94a065304b325c26c790d513a14a9e96d1564c462889102244611432de22ca994f15648c3f88706129e22d0b1465c82052315a5349789e95b30ea4840a861064e88b099112534531722ac284b309b32cb08aaa6a47d27)
(br 170
(k 5 20 0x678971823544289108f27433c93139236214a489732c598ab2f4a893d2da13a5894d50496889)
(br 160
(k 8 24 0x5253d30427a5e9430e6544c28a310a4d4244a48e332a564c11352946286083f97a1e4ac9851c633c4e8c514ac68609064e4a128a0bd3056d02453d28454cab28628ca293f19957c3c84193a2f42ac6598a47c2158d0ab14297891a1e5c85bc2e5792a227c518a512eb296d1c654c354c11c42642844d8c52f4b109395123e32c9c84d17a5bc3c8c52e4314589492be87897534284524bd1222145985d1065342e257c85891284348bd0ba10a418ab29a5c827a5094511e624ad8c25286289133c2e4d50bc9424d4cb0559226c44b8c50ab2147d4b432c314ab0a9a7a5e90b0b92948b)
(k 7 20 0x19e50ca38e330618aa98cb29258cb991b18213213221e6294913a1342047114629448c588ad26a294a39824b8a49362464f8938b114a4186096612d21e5095f102294cf135132558969960b10de4c96518a2946a92712622c4f8ab17a1e4b95e40a564c23c9688112d21452961284d48a4aa20bd1124b8a124448cb90931724597d5e50b))))
(br 92
(br 133
(k 7 25 0xac860ca299d5e52d15a4e44e8acada57cb894324e5245256112d4f4284a70a7132214b18b70fa49cd50c50d529c7509914e4e45696324e25aa09752da588a497d28e2fa25ab6a82282c39430914f45a992286604b289d2e6142b793928a674588d515a5654f0a316526ca297309b48c146509452cc5b86494e58429d2d2f44e43e8c2b262c45e8b52deb489685a96653d4d)
(k 8 27 0x56c4bca191f50428262a562e6a9893a923644091b17b51cb083254f30a584c597b13e61cca97d2c650cac8b72d65155f0ab5e45681415956d2ae364c534a57c4187124e524a1a6e16f26e3152f149272a289b15f49c5ecafa8e5a4275792842c22cac08d52924dc5a94d27e60cca9412dea796b0b896161cca9652da564a0a8a26c5657907351c5e5a52364ad2d0c929a4b48d92b27216ab6a621412ac989274f412b3142ccb711655c5691b23e56d4526e51cbd95f26221cbc871136694c988529e4f438d2d43c56c2ac958a8a5a156b2af227c5bd2f13a136378a39531aa55c7915b2f29c85089b4dcaf8a2a862ca505490a158c043ab26b4c89712c6cba825b4830a4a824b58509f15128aa0a4e18a2f49699214a568ad8a1a92a68b294d16658c6096d1923145196a14158c9b8a32a61423649f17957c534a290e1b549ca994323651c7f0bd2145bc5aa1e2de478c92729e8938c54c523))
(br 147
(k 8 25 0x3982998a2cc57ca12da6486487321cbe97909118aa094954c505a31312fa5ad830aa8c5324a097d58c554a497d50c9e92b0c90c92c662864852961554629420c9284d50a11c4244a29128584095a15a2846097105a8b127439899182355412c256ca193629a47ce30a71660c554cb528212e2cd6b0a12c454c56932166d18a997a2a656ce314126ca492b2869b82846093928a57cd68991625b44994925e0fe5b4a4992192a6864afa0b34dcaa8813144dcbd54c60c9b18118a27ca698f292a092b2ac50417a50a6e1bcaa84396a5344896d0c53242d4a095613a4185e89b2da534488e209d284b11371634f45046c98a6082f49a8b11325a89f2243653101366c9323c93d182134aa94d2b41412f43e98a458d513d1b27185a8bd29523)
(k 8 31 0x564c489a99651ca696d14f2b42857905543252f3465a4142a789d4dc459491b24b82452f58cbbaa60c92924ba8612e8d8ce8c2122878a7a5a2a657cb993d2ee4b48d8a52c6bc844a56988324973461849e97114f57c9697313546cbc90f25658d930e31372aaa19361551790c238d351370a12d4970b55a4878a7a5a302b9a624ac870a11b225e658ad5ac1429a9322aa5bcb693d42c0a54c4b50973145e8988c2524c988f11661c568e32b29181224dd5327e5a4b996f2c65445b92d1c69890b13648c7310b5042825284ca469c885)))))
(br 141
(k 8 34 0x5286042857932e5ac398a90be47c3c8952da24c4b9aa04aa925384d324458a48a79725a8a306f16a658b694a192c289f058a92a280a129c51af22d4b931e254d09414ec3247d0cb5552d1595842948911e09b8be534b515a1dc2d46f14d22c4ed3531e47c399270d50fe22c870a528c1f46493e15a284349352dc2761cca49aa5c49387111221cb788b48c2d42ba5a9aa53c2d4a2a5a2c2634c90a95354107124e26e3e9661425883a94d16a12d244d514a274574a315a5b42848b09f2a42a4cb1232dcb90a923d310538a53253913914a6088f9572762844f96b2aa32c5188f1162d4c5)
(br 181
(k 3 7 0xcb52d2d2ee264a98b5)
(br 143
(k 7 24 0x6a89691a35c598c11462c49c8c50b926a097a5a2944d9712dcab9aa2cc0a5184b915a6b8918ea4e45889198250852ca111a2c49392d22c4d44c52d32c27e98a76059a624d45492f08e20c5b5230ee3e94d13a1bc21c9f18206f4c53b0a54e4588a33244ec1222e462a7632c5688b16653c4d8a58ea2dcb293524e13b4bcce8cb2aa1fca795f306a695717724ea992d4c414627d2d50c4ec2e54b25a55d232d42ba9186b87d50499)
(br 147
(k 8 22 0x6345754111a5f49e89e8b31223145349b1623542b4c10a72dcd913752c4dd450d5053922274a593d3254915d31a67c9784ea8a5f44e46911a5b4a693d2ac3055b13107d10635c608b9574ad96d0be5244ca4614928a2ba354a088b59453857c87324a102b4a13545b14935d350990fa584a683f9564dca586d1722445390a282163594b91662b4588c130e5f44c93524c0a69724d53132417252d3124c5086c8ab0fa13c9b0b91744c8b712a29a568c10d9314b50c9272354a594d27a3045c98f25e5053b0428ce31a514459370559725a85054b53c4dcc90b556c4bca71431234c56d13f4ecd516228259833af20a713d2dc9c98528450d311412ccbc86d16222c710a128262c918710d6614b68b329a5e42d5432762c42d531364262c48b928227a428fa2962d45c88b2b4244bd94327656cae8b135d2d)
(k 8 31 0xfa1925a81342f64d98f0b652c832d40fe6a9721ec1f4712de13e97a62214184448950e61c442a920972d46f085156458316559929e84f95a16a5989691e2c41f4a096e0b94b4870b304c49b1126a96a6c85098a3042446286d0f22944689b0fe67cbf95f15a2c44e8c110a6b8608afaa22844797f25e5bc588b313b32427c6baae5145b8ab94b14b5e49e88f2deb284d90a22c4ed491494b5350ad1ae9c84d54913927a9d8b70e22544885a95a2e499))))))))))))
(br 110
(br 130
(br 96
(k 8 28 0x22e9999f312604a29791465c4b0aca4d4ab95f22a0de2640d6958b29462cc8a85347c50d172d216947ca998928a5b49a9271351dc46ca1b0a59c2655b2aa53c8baf20615351d14323a45d6102e48f4cc5493529e2acb089b23a4fc9d91b55c25645d654e5411171d445c5e91230a2f28d9450c65542b82a51f1ec4f88d8611fcd48a1ac24fc9b851a2a26c57caba1e0de8e89aa6649d2909c8ee25649c9b16635cae97925253ca188f29a55c4ac37a3aac827c2695529e1fc948a347cb58590b9a828a89b11249c9a91d2b25849caa214347c9995529a5741669ca364548b95932429e8f9350998c24ecb790f146ab92b24e0deb0849a2a126a184b850c5490f5948a93656c152a19574cc594a1a5629e3a91f45c50c2d9572be52c5589f2a256ca98a326e4553908fa9a24c24d4325643cb09391ac504d71392cd31)
(k 7 30 0xb94e44089122a4740a94f4a396926655c348a4a866493b1434a459d7114b142514ae93347c324811335ec5682869ea7223a2cc998994a44897b24e5e8d713928a2acb88910e266840abe5b49a88d46c4e55913d5442d6a18a2a3e4d49588d23a9b89c8912865454d1431272726693727a2844d8af19ea08504b913932531))
(br 138
(br 100
(k 8 25 0x990aca5e4fc1dd652a625e9d92d5044dc5055b4e44e5490a4ace8d89b9161410e25b44889514c9e81069d97b166a0a5e6449391b2722e64bcc150c1329c91b32a304ae91203fb2a2be8d94b2b608728c588af1829d8a90a4a86329275040a34ec4f86b2b655d410b3304a588f2a65f4caad65948e88d91227ab8817328c53505510a32829c8518ee1462e4ae8510ea2f4505512da272598892a697a3e0c14e517143016c1f8a62acb897f6243d9492ea2bca72b615e9789baae574208518e22864587722e14e9c8b991730531)
(br 158
(k 3 7 0x2a2be91715a35c8d931)
(br 72
(k 6 23 0xac8b909b83291f5245982491a26a47cb99326a48b982166ac84c8b95845396913a13e28cb889a8a4a3e1bca593225c5f4590c245c5398a09da62bd93f26a5848f96913f264b88cd4bd4115a22c50ccf112172548bd)
(br 98
(k 7 27 0x305591255c4b091b12a274549172f22e42c43489d93247ca994325a2a408da924bca18d2608b90b32364c93b0b135c96851a3e29c28c3f952172b48304b920426e6092d58436ae6a084112d0a5aae608a71321b45188326c0a347c991725648bb0a09b504494990ba614be8a70925a4b88a925a584a49355444dc8d95114e4bc54d2d474448bd)
(br 96
(k 8 29 0x1251fc0348fea483f9265ac5e95923a4bc579660fe8fae614147cd7055ae69b88f83f91f276b98bd12410a2f47f15eb088f8d71bc4a4410558b606516c8f26454456d1f24e4a43793b13258c6b9372963b84c5614e41fc8915a1734948593617524e4d49f9390ee09750d7b1fcada2e14723c14d292764d44ec5e96d2724d457936292ae8264531022f47d0a391ea987715d276286859532962724489915a46c9309358c5582f69ba16474b19530b9a86474b59632b60fe8596116224d41098a6e9c8475376144c4a185e27ea389aa5e0851943d95523a4bc9a8d730a25449a361622f2b9a3e0fa2089291f26e27c499392c63b82f5290925696609b1124e49d87724ca5a2eab82729296212647c328af1622363b892936a08a9a3a2f424a49892a7626c50caf1662f5290bd42ca315b0994dd0f)
(k 8 28 0x54a36348ad11d19a27207f50d250bd24cb113b1525452f09916224c6685b58417a588e21852c47b10b0fe8d818446c2d9470fe5893f2769290f2a2145490c097a564a30b11364ec8791d14616cb08814c42f4854a42369295927251c4dd3b13a0fe6693524e4c48b94b1dc11ea188307f2a46b89d146214890b10a62864d8770e628c2c53116654caf2b60a1afa92817aa187113617a858418a94ed250ad61c4c5790d75740a72a25e9792aea196313e61c5592f2ba2625453b13a1dc59a6e1662b4690a308129c5992f2644dc3f8a924e2b4b28b32bd29034a528b85480d46531254496a52594a49390692754104c8af27619c8d88595a4b5252925f4b287524e1c4cd0a1a162bca596d24e46c9698130e5dc9d894aca54cca95d22e1a4a495b322504ac90a25e8e9720ad4c51f))))))
(br 86
(k 8 33 0x6b88da165c87b0d2644d4873106655290732c44b8ab1392bc605350aa28459931059a3e1445585cc978871bc5cd0b0b157c47d3715e2ac4ba520d25e982139304309573522a45098136a684c6899162468c08588bd2e62ac3b97b3044094d1325a49d92d15e5845091f262a284b84995d17a514c086d1462144b9824d8409371661b4448a71162745889714661c419610ee265590204690ee2165e9353122bc9893f27224c9da526785e8b913e22c4c89710a4b4578598b92a413e236514b193742c578bd1464bc5883492e26a279b74a4c114256c1a48d43c2e64a44b99b304678a92be56c8f8a721e20d1749411216210b2c45393b10625d3513a2ba4d4a94a442c2e93b23e4088515e162a489aac20af14e224cc9172725a44586d24c3487723e4c813e549021549a88515ea685797292860a8a1823892d14a284cd1221334c48ba4e1ae23e534ac98251424d0b2c2594488a122e4b4b5)
(br 142
(br 96
(br 152
(k 7 19 0x15643c9b93f13546c1666299515eb986f11b24c958a9a960b35449f8e618ab69391512724dc9493f0792a2a597b4cc10e142282308fe35cb30de1664786b23e27c57952256376998690af56c4b8408e632a4ccb3a9a1934cc6f1575244dca10a94fc9c936302292564b091b252204589512a49c91f1812bc56d350a924c4ba4a23623e5493f1ae2cc2d93721e2a24b98113626a25d252722d4a309312b4cd17)
(br 143
(k 5 19 0x1269594b26a69cc193316a272c285cae22f43a8411332249489aa2e5241cc99a9e14f50553)
(k 8 30 0x26e28e0cd6745497d4cc27c37a6e29a53d7b07d5245ed574a4a997512946c93935149129129584b398f1ae544ba8bf9495352b058a565788f09b55c46caba9ea082c295a52256a0899af62348d93512b314478598b11425d48d86f2da4d4d72ae3b859863d512f64cd294bc14624c6b93323654cab8a126a315612da674b50b98d09af53d712b211b5257d30a2926154d1575845256b14f58c1dd4108599aa28af0bda66a38a111b62c46d671514fc35d2f10b2340b315e2d25e94f09362d2916235ca4aa212e5197d1422352b11b256564a29712a2166ab98a2662165489728a4fc9596318a2bc50a6e2b229eaba6a29293a4a0509572d62d4b69354fc859870b34dc4b8b395e54cb094d296a093356c56ca39572e25044b96727e3029291b2d26945853529e524c49512a652d39141141136959652ae4e517)))
(br 141
(k 8 28 0x2161974acc508523c458a094629cb29922c4469272f65c49a96d11216629c214a31625ec8586708523c9487d116a489e92625653d670bd9520533143d8548fa14237853a2e22c5d48d11718a2346932429a64a925b49a929126988988ee2561524ac388a32c45586293512653531494314b505894925e4b43b96153c9592711a314b69352f42d29e9452824cc4696d26a494625294e42521a49692b2da42c9c88917a5888d35c4e42c24797a314a08911424b4a485099202e94d314ba87125222d4f27a1d4588650ee5bc9c8a519224d3118910a9596d16749cb9)
(k 8 34 0x9b854951292314c497b26a12556c3b89330235c678972724b4a98af4c44c47d13522c8b91e1724e414ea49671166489f93929259d513124d4a30b6a5e1466292515e2d4e30a88cd4942d25ecbe9a930a644a28cd4cc0b9674599523357325a594c59792d6a794d302266b08d72ce4c4a493d23e324c49272729482f4a930217a589592a25246b86bb261ec2cccd28a2d50b08fa5254cad88d2724c49a8e352c27ea88544a92e62c4508539925185252f2345449b0bd2e6858928f624a9b864ada4d49892725a52d2b12915b2e4498b512252ca98c92664ad41)))
(br 148
(br 100
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 146
(br 157
(k 5 13 0x6b8a917a1ae608af28a15e3486b9562724f88d90a33c9789b)
(br 96
(k 8 23 0x1268f87712e2ac878a48772ce1d45891f15643c8f1614d450cbd16117a6b847a6e4fc4d4a18852722a4a4a662e6a8846c389625452b0aba8259c398a32725744b96128e58c3592b2bc2cc95a5e185272a18a926a5acb39631ae4f8aa89f10a1ec9b03e8d221ea494509903a8fe21c8528a10aae87319a09b1a4a926e5989b93e1bc5ccb50a91264b83a89a16c132599ad0da1d4b08428fa1c4398411122f65497a17a27cbd87516a13e6b90212e27c4d82909b55c209610da12e5e85e8e21ae2d99519a5885989b28d0b025c9b50c398771634ad17)
(k 8 33 0x5e88112620c999521dca489d15627c518550c229c2f4b505a17ab09510822bc4ad170f217aac8859126a42cd9528a16666847a6219a2045aa3e19e46c50c8d93319a2ac4f8a709b2cc13a26c691ec3c8755249c84b8458b32b24c8ab2f408f5241b84326e22c4b9432163495925619c2089f14e38c408890f620ca910b0cd46c5048f13e26c9315e13620c2f48f11b335170b98fe46d1f1434c429247c8790b0f225c8f14e2bc368751362a82f48f15e38c4f89712647c418b31c426c498af23e5a8064bd236236104448711062748fb026542a9311ae5196201fc610865a4318a92f43345798d2fa20c9b89d2d24c9412ba4fc9c94e12f5051f16a43c31e5e89916a274548b12cc2f4479ae0fe4f88d90f19c4ccab08799d3025cc9f8832824089f1c62bc9c86ba3e2c42c51b28c4bc4197b0bd47cb094115e4e42cc51a1610a8d8e221e28c2a53327e51c9c95d26c62450cb12368b8ae95f4c4b9)))
(k 1 0 0x0))))
(br 135
(k 5 24 0x1251dc5496218a9689b15e24c3d88d0c621c6791b22e4d49594b27659452a6224aa68c9)
(br 143
(k 8 35 0x9b851a862d207f1825a49395b3153110a46cc49452f218a23cbd93d2d656cc4995292604a1945236215711420b1073264c10f66145a8812b64eca289d0b927c50d2727a38d410a9131305350b926250c9e889292a8a4a0a34948309d94f304cb8cda6650c4193d35c6494b05c9462a448a5a0b9192b89b934e60c9d8c291a6a4b693125e534b29354e48b81664e4399325c427c692622043a8893048b9650c14d49692b29654c6490e2942e48b0b98b31522c4af94f1ae22cc488126a54c9994b2ba46c9591727aa092d0ea5f4b28a51926682e6608e32da545410c14c48b8caa6659428d3514a2d495953296498988c529c2ccbd05441954322e18cc48b5262928732de132a289324e4ecaea822249e9391464cc3053525a54c9594b1512f4af)
(k 8 39 0x8d8282aba8615e4b99b23618a558732be136284579794d46346b0a135c9b84c9390f218d504bc9691a4635310ea534b311b163236c197a60823d8328e2be8d95510a5f4b988129a30455c599272762bc4e8b11434e54126e18298841a7e5c81ccc12e6ad85e9314cc4f9510958c093227cb0935162194b31022ae5145087326c9396312e85a4a5942625dc5c9731c69295b10a5aca69652b254c9d93f25652ca882860991521ccc110a2744b8d72cc5cccf10629c5ca3659c71a4a59446d470a79472b224cb3943305632b654c5352b2765bc1828da4e574a593f266a089126ea48172314b13065aca3a364cc9f94b27654ca6927136564959651222949a90b1325449ba5a055cc110e1f4c488111a1629d92b46cb994d2a211b314c99572a22c441850a721049893f5044e89896a142aca4a2165c8cf0c54b44293714a2f45794617a46d3d12512555c5596515e4ec5e92d272978c9))))))))
(br 113
(br 130
(br 101
(br 143
(k 8 29 0xb48d914d234ab97130e48455d510ca50c584b594d2861944393606f2bc7f046abe194569b32a65dc3898f29a1985b0951366187907d32457c4d96a1574aca994b11a554909510b526c9ab0230625ad788d2ae5c4c3aba17226ca90549362d44680bca115a1843e889172242db8b510a13c959150a12a4af2362f6a18674ec2ba5a8b707f2a43382fa9621c8c8ad2564185b89995a4b4618a913b4f4a185b972464a51ad075584ab84d972172a681fc8d2a43d8c90a930c2bca50730a916aa596e16f2bca5a569884853b2a246ca999b192136464c31521b4468a50662b4a59262765449695715a4542d88304ed5f06e55c418fe45496972324458b50932a4a313d1370af584c7a961728a94d14d54426c5090e1371c4d90873251d064caf12aa585b23220c2951d0ca1bc3c8a31163248f)
(k 8 33 0x1af14b53c9b14e0ad26c9711d694cf98f0c64b4ad9530b916d48451d4b1325052b11a1372bc5854b4645848caba2562e4a99192ba52c968a511ab78b09aa2a446551057a56ab82da15a4d8954dcadac22e4a487f1aa624ab9412a255454a761192bca7a7a23a2a24845ad3d1325795b2ce554a494515a3549d93129e9982b49988528e544b71524d4a595d2925845b4b08a92a256caea32ba84c51d11d4ad4d12b23a4f4949351523548c8be23a4f4999191922a48f12b27a9c890890a6e53d4309095114a26cce98b2865dcb3a762ae6191d454204a89791424c4b696115eaf8524569865141595045053b252a18ad10e5c98114f4845bc5a87730651c549454ac2e48cb1e186186a1a6e16e2e51d14523d1b))
(br 140
(k 5 15 0x15916a8d91f12623c988a3142634b68329ae2bc4691d)
(br 106
(br 97
(k 7 24 0x955049c92916d45454824d512b4455811414cc50cb1ae22aa908af86f12327c18d2d27e9889f8d92dc454af096a862b45b96d15e4fca89332625244da9e262b08135231229e85b82b54f2d61ac9b87b24617c998890fe194a916b26c15a8da761523c8549320992e4b50b7126a182d4b915a093266989522144d81f96e4f84f8ee15a5784d89f35d1f)
(k 8 34 0x17152c9d9212a656c4dca70e65fca68a08e25acae88f89596e5c43f953152579630b50b54c5330b55642dcab272136a28674b725a22cc3898ada09696a98a8a1772d5571325fc3895d27291854898a3eaa81f456c53a569896d21c4ec98921156214ac9390e65244392b58426248a521223288f99205596a9891216e4ac9523614f302174ce99127e6343a84d116968892aa29e9483d2fa16e2a4ad14b29a2b4a1a6223e4ed371332764a4428891524d8908a1a5a91896890a62504d098d112ac890ac60fe16a91a8a29e4ec4dd451234c4428bea423e85551b25250cc883d2c2524a6959574b909b1572829894d2c25ac9c8a1aba28c47d2b26e23e9d88f93225c2e4c91162acb19590b951453a7a1724f43e9632b65b4c88ab26e2bc5b9a1256484b896111a23c4495145448ca194f11629c1c5371564acd7))
(br 108
(k 5 17 0x2548e9612524ac4786194a2d45589b1322bc5b85b92314e2ac9b92b10223c9d8af2e2584a69391429e921)
(k 8 37 0x8b13228623e5b898a6a4e427c5b93a1a48a8388a496327656490922428472b42b40ca8f9232dd3d11b25c2243899261864a8a2ac25c8f95e23c518a183789d09f2b42384284389f1bc32e46c9094347c9d06f1145296e11f2dd6d1433241fc830854dcc308f96e4c8a1916286574a315e2acb9052c9f96d5349e96112e48c9c8771264ec9b9862bc4587d11223d1d05694b252454a49552ba4f43094126215a408b31222543d89950ca891d2462629c92b0931fc2b4a50c620c4b8ab15e23cd705688511611c3a9861a43d9610414e4418ab12e2944488113224c3f87715e23c51936050c8529e6497226456942234034a625a4ad0ce4542dd1b2722645355130c30cb315625c538348fe1862e48513126c2dc569852da4c44b9411322ac4692218627e5692623c4eca31422bca909893712e61856a861a44994d1314ec4c88124229a8e8619122942b4b903d1dc5792b146284b5)))))
(br 136
(br 100
(k 8 30 0x14f14113302690e3fa6219cbf8c11494dcb7a4e0fa29c29c911122f819c538710f6938de4bc3044687f3022143ba3e0fa12a29c911e42a49791b29e6596b0a923c2a45393e29a234a305b4a92453b17f2de49c9789796f27223ca114b3068f893a6e10aa78244a75244cc8d13a0fa23c8b0611cc5188c8ab2da28cc1982122a681f4ab4ed1d0890a595298a860c614e4a9620ab0a58ab4753321c1fccb1166042cd412d628ca18b131453cb688955422c0c64b94b2821cc4889311648c0dade0b42895d2fe4b452498a9e1f41c462b0629eb885393a2625482e8d514e19c42898ac25244490e13147c4288925a3f8438a693753c50d7f31e1524c51f246aa853429a388830ca4b44d0421e4c0a621b4a291d2aa5244e8951122149f04a8fa29d1904dc8531449862a622623e8388fe18a4c54308519caa88ea3210aae85394d1ec969660951fc2a51f1625bcae86d304c3)
(br 97
(k 8 24 0x4f8fa2de0da15e166aa90e2a5370f615e5b84f0fe10e8d8c796f49ca192e0972a4598af26413a4381b9322e23691d20c20c2bc9718c10e548af26650c9396f4b41822a46a93118a9b8b59321fc8d94353c12d0fa26c3194f25cb72323782748315e584ad93309f1312bc939512ae50c628650b61bc3ca6e47ca491d4ec2bca786f2de47450c9d29227c9994e1313141c4af0de5246088da9e2dc9387f53426450c2de1f9430f62745bd3116e379832fe4944dcaf246264972c42dc4d9510ce564bf927116484ad)
(br 101
(k 8 29 0x9295654ca096b13157cbb9392fe15e2844aa5e24aaa846a8a264a48c50af3044cd430ab20c3151d0bb9824bc4c96f4644b825d252624cc1b46a89c9812aa608630e61c44588d131096a625b4b294d2a6494b188b25c44933272314ad53c4ec6713216326254c9c93328a18c8e8de22c4c94e04d21c3f0a75fc9782c8a12ce12d12a4b94b24a5bc9c9155543a8990ad0dcb0863092982454a894d25a584448359aa558468e21aaa491d0a111a9895e11a2b4a891525e13112e57a5a3144b4a106e12426ca71310fc53d3314619ca911d1121353046a95e4c47708d23a8ca6e1422ca4655d29e5f4a688c95d474a1a3e0a112d2b4a08752ba225312323151b)
(br 98
(k 8 31 0x5594f23e2749982be1fcab262938a7a6e22c3887b2361b25988911e2829186323e438439060532ac9195a232548b104490e4f820c4ba3a53c731272842ad6b0874ec4c8929465542dc4c4568329823785f15227c3d87f0b748c51848c8d23c1344b9812d63e9430a31d425c91ad22624cc478c62465055505144f8de9296f2722745488524e194998612965042ac670fe9d8919062de67ca79370ce1ec519430dc4751f0919411524cc9394f3043488a246458be83fa3a28c458a946423c4385689996e4e83d8fe2824b88e90a0ea518a9116508534569234ec48c372324c93605691524e9287d28a9b9491061c4448ab9272425884b932132b78a291e0abad69b94210a1369ba661332851f0ab0faa089989b9322b45091f28c4cc5185590a49d191411fc13555c4284d4dc389530be23ca89232324e49387f28647c2e931137534248a12a43029796b23e49cc98870a62a4ab9330fe4c4a188f53cd7)
(br 88
(k 5 16 0x13312704793691a4a1aea789d95615a4cc9114f47448caf304b08711124c45092d)
(br 96
(br 140
(k 7 26 0xad93316d48cc186d1226d424e92a9628abe8afaca5bc8f92f11d4d4474b2ab234ea9848c9991a6b8494af24e4c91b2865545144caa224ebc8938b292e564409b531a28ca192f2f24cc35c4d16546c23c9b9332b652ca191f2aa4bd515041e4468c6a82474418390ea1344a8ba24e4bc545331516344cd1d12f286b483a9461562be9389316e28cb78af2365044da8a1bb1f44d89a0e55d)
(k 8 28 0x28a35c8d92f0ad49c9995d1562641ae918c192e5ccb596312752ca495d0ab4ec9a94d09a28c568919362b6a185f29e05192e4d94d1662149a9a53225e457d1515228a939732ae16619ca693515255d4b2b650c2ae57a4624e1b29a9451ae5643a83909a08325d7b07d18ca18b29b85586f4cc28a578ad12e50ca693529e47835caf4bd250ad0ea1b4bc88f35a504c682bd4f28a63497aaa246ae942282132284549950de4e4368ad15e9198b12628c41819d234ec5252716e53ca6a3e04ba4a9b85b93348ca884954b5b51d))
(k 7 20 0x24e09d36491899923284518569522be2ad2f12729d3107d1e448c9510625a8d94912750c031ada50a621424385f1066043685595a2924b91511a1e425d55183156918968a225491020498a825095514b53c23491aba4941f86d2e22b51f)))))))
(br 167
(k 1 0 0x0)
(br 140
(br 101
(k 8 26 0xb18a12ea21c5796124a6048d8b51344dc1e5331742d65745a8992525c93f62c2669eaee27a46c3d13d5b45552b0da096ad6b69412fa5d4928c32361fc999812ba2ba2aa9486b1744cd3d5142945904cca12aa5791a05a98627ec096f58c1462e9211421b5452564bc4698a2822dc295330de22cb092518a4791f0528528e22ac2c29b9331565649b1420ba57aba0e25e56d1754f421c9e98d14146c57947312244b698628651d2d4c447c9584291f151142304b099323e6bcc39714cd6b17118c5c47311f22c2bcb88b72564fc3b8ab52c5acc311f256948b092e256c1847d71182674bc857a522aca29313060d69f8c50ee9b84ccc111e2bd2502895ea38528244a14cc418539922d42d58b15d6542d53105096a6085b98a17292a5e0932eea5857a8e58c619451221fca897518724a9592d21d1d)
(br 96
(br 141
(k 6 16 0x618b907f2be3e85c942172b692f23e2f657c959372da1722454933e51ca582dd5f5149792549c478a294616f2dc6d)
(br 146
(k 7 20 0x12732a56c428a292724623c8d13228a94893a5e2da959330da136558278b22428a89993d30caf27e18d234428c31aea48c082647d32a184a48711522144a83e8da5789b2e423ca589b14624c5152b17f2ac5252f1af3164f4cf97f2b6314a388533ab9847b0611e35c3ea7e4cd1d)
(k 8 26 0xb793f2be16549c6b9730935741dd83172be8b28da2828f86ba7a27a4dca49334a44784fc628528951465b4509272de2ac6296a23d1d2fa4549e88e91f4cc2d4992aa2666049393f1224848a9512aa4f44781c8c220cd70a48a327a6b8af5041421f4524850c220cd713347c5587f57d2f17f27a07f5744293327a18f27a62c7d2e41f4b52929785aa3a306b28c35644d4af8469424f43e84796f32ab29295144385a95d2564cc3f9432e623c9f8a123e2665b52108f60c5655526a23e4cc1f4c30792cc1f4b911f1845786f1426b94915d51426e4a4b510e0dc21c9498316c4a46d11e1fc519470f614b2d49794733e938b287b4cc9a89b93351426e999834ac1f4429330b924c4184f0af524ab4742d45b527266af830c7d0de4fc58d732660da8f8aea5e252c682bc5f14220c999ae524991732ca60c455b91564a4a195f27e4bc8f8579432ca4cc3b8a125e57ca2a4e252a495950561)))
(k 8 34 0x2baa190a1ae508b50c347c49847cb74b4142ae822c5194315652cd70e29e9152ca2d4969452e4514c912d27a6343b98f30247cc48c31ae98826435ca32e4c38b52b2b68b281f5411265249694b2de51c97a4e0faac861a8a1322445a9721729082e48528416e2e55d1929882e94607d47c908a12926286488514e28c5b91a0a91f56d0c51b51b0a49ae14a6491b23c49c26e59cb898b30266cbb9b52d627c3695f26a5551b2fe28c5056d2a68f89b2e6564b194515d2846b86ba5e52411b17449aba35c175312da5648a8ab07d2841f5651861865b84d2e561040a5a49c4684698a15d3149e92d18435c7107923d2503a97225424d251332ca6287b13618a4389716a2945b89125230d1d04c83e98128254ca49332ba5592d2ca5c91d0b21c42685d12a2944688f16e2d4af)))
(br 100
(k 6 17 0xab0b594646c29a518c514a22d4114e276286969aa214b911a0a529cb315214e46d271821574f4a68670de21c4f9490c1159182a196624e47cd509113a5385c88e28665891927236549350a9314c3)
(br 142
(k 4 11 0x16b0c15749191b11a4b4478b714e2468f92b)
(k 8 26 0x528af16e23612117b494c10a315eae89288a1124c93f0c222c53836a4e18226cc30af274244a90c327a32ca5057982598214c527d3712b5644786a8fe24e5b92e2e44dc6092705b89d5244f94131e5cc5492e1364692f11e24e2e4b30c11dc2e44f94a2762cc619ae27e1862e44893e50c5b92b166ab84b95711e26c598b7272504459590ad50d651251aa2e495a5a17f30c9d89b0f61bc568992864bc304c516623c458b747c0479ae9294126a4f4908993049388b1862245c9392bd23093a8209ea424c9512524bc4bc93a820c51f5552c24e49fa6e25eac92d097a7a4e523055c55d414ed370fe5244e88d11227c4a84c95abc88f08518a6b8938b94ac49c6b96614109da826292d2c220456972234478296428a0a76629492da3544992d15e6b89694149c5a49b0c12cc1369da429282043f8c54bc3152112724449d2313223c8b12709b4dc3188d26a4ac478b329c27a4b4b92563144a88f2dcab)))))))
(br 107
(br 136
(br 140
(br 96
(br 141
(br 101
(k 7 14 0x2192e15a2980f4b51225184ba6a17a2343196521e4c8519520b3234830731bc25c53cbd23c1cc4e4a31b4184184652ba11a268b532a33c634c517a1654106118a1d44ccb3334252548b52ca1842c8871222b4224a30a315cc3)
(k 8 23 0xb389a43c5752f10e47c2f46794153c21e4b8c212e9a83d8bd0a44f8ae98d17a5a80ec9749c27c4398610b1d4c698f11212e2ba3e92727259433d4f0c212e6189a14f1d5a10a321cbc82693e2f282ada0c523c9907517a22425d2931a05c5ad1f2cc6342b299aca4149a87d12e2ca4c92f0b52caa18acaf21652844388f34a4e45489f16633541145604514b2a9e17a224c189910e61a6e15d4ccbf8850f61fc4b92705693e308469325e4a085491e0972a6518fa2ba0ee2b84c912618518c341427c6d08d334564252878ad524bb9660fa10a4699507d1b42c8a089a33c379051052ba56ada19a23c2cc8d0fa1321f4549460faaa8971332b45a9422f81f4b30ae1dc3285747d2d44283e90f0434a4a908d31430c890a32440fe598972842a4cd08723c378aa94109a184548b508f2846293e1b483))
(br 169
(br 101
(k 7 21 0x2be24c408a90ca23e9b84994213c3d87f1375ec2348295e26642c5791e3725dd7317b29e4189f92728a4b82e9791055454108711a47c3685315a6281cc8f932262af857252474bb88f28c15a5746510226a519332d45145a8972a2244b284d25228c2442d41d2b4c3)
(k 8 23 0xc39790878be2bc41afe554b58be83995f326414b59433354114910e378c1a9e30c5a84190216625c4888d0732844289316a18a24ca309323c524af1f42bc6d054aba2ba508a31345fc17c4789f16a2843e8c521d1d1a72be5ac5a88129e60cad1550b526623c5f1332922b4489862844ccb32f430c8287916a292a78b5a3e10664d5d4a4204245492d25142dea298f12e53d7f2c65ac2d52f1274e420c6d0c323a50464d1f43c4e48795d28c76c2bd7f4cc50cbfa16d184cc3c8e62a2a084caf25244bc8f08353c264c32d6085a8aaf89a2ca60cc99310a443c5713514949cbc93169c30c5e54129e4d505145266076918291415e4b990f0974d41cd2f0ae5eada20a53c2cc4f98614f2a5692664e44d4cd16921e5946192e27e415410af16625c4fa3a2be30c3e8c50ca20c4b92920a2da4c9460bd49c4b8ad2d537))
(br 148
(k 7 23 0x4941949b0579362788f31a246b985e89b32c5745b07961c2865a9271bc1f44105e936268938da1221e44383791e28c5249b17a24cad13317d49d371334d42f43296f2aa5145a93f3024d50f05d09b0b532cbd12f43cd085f26e448a288114542c9187d09b4fc5fd750ad59453c871275749a92e1274dc91a0a01f9524d4a284d24e4bc7d02ea465a89311e2444489f14650c830a8a1629e87893a8628a5753312527c2648320a668a28c0a8653d1f)
(br 155
(k 8 26 0xcd24a2be28a49d591462b2478851524e42beb2aa2998b295111e25cd28cd2de5ccb19810f628a9cb3217a634b50a896a8284cd652daa48c088293e618a299b16a49c514b798358c828c32f247d3f05487d4cc6693f2be0cd5f4c516533c544bd24a415410ac93f60d1d31e282978a2867945544564b49672f22153f20a2d42f42449f30c50c5457b1bc504a195928a5785655168c4e4929436644cd1d23e4bc23c9f9ab2f25fc97b1e1654cc9c8c316a4fd4906525e266b2abe9182b93f4d4564a4a9e059ad66ec6588f18630aac9bd15f48d451852be302918e1ab22d55118550c15aa2a662fe59d1d0bdb02428595852a49a8a296b2d2a7887a9229e5a4ba97b0f25aca191d6942f6878b51731cd6f16d17a53caf91d4e50b)
(k 8 26 0x9942c282ae83982eaba9f9852d653c53d0b2ce4d415d330c6a662f857c9faba6584953f28658cae93130a5ac9a96729e4b84ba1e26623d491771254fc8f85cd2350413e288bd13223c5448d4cc1cc8e9412d61954f09895e3a811a862661448596b21e47ca794312e15c2e8750fa6299a0cd2ce614ae9c32be2f4b6a6628691a720c2a162d5635bc53c8fa4e09fafe13f494cd30e919813462928f93127243c1ed2734e32cb69852ca564b796b2ce0e64fd5f29ec7a8a2e65052f)))))
(br 84
(br 103
(k 8 26 0x912d42849f15a1963796d1332f465caf12f25c4dc56b0610225a1953718c1c49306510224c490ad1cc5b50f09f21c26438a8213e50d770c509f4cc5188712e1fc8f31e0e65049f8932ee2529796616a244ae8bd2da16aa0a461661254dd231261969690f1465584ccad0fa27c505431292b21f43f8972f427ccd0bd12d4dc9a98a17a2aa5190e19a558a7b1e48c2d44e53726650ca09668d85e8ad0bd4cc949991655a4c08b28f21665a9751332464a55d1772662e834a7226e668bb8a0a668788da6a2725652d42c53c2ac53cb49852ce9b844a7e4e5332ca156a895d2925bd1d)
(br 89
(k 7 24 0x1a49107d2646691b0611943f82e94e1440fa618b525c1cc8d15e15a5084192611a4487507911a0dc5a93707513f2649715e12d25cae94306e4c4998490c62d4418cd4a429ca108d224338a98fe0ca4bc9992610624c5708d13354d1d32c23415d1b2525182d44b88d14f43c5099655885)
(br 145
(k 7 26 0x314518830314ab4cc438a329249c3fa3a26c264cd2da1e4468a99120fe4b89123623ab287111b2b44cc51aba1462452905ea6e5a85685688f8e2948b6a6e46c8e88d08d23a288244712f44183c8832142f52f04baba2b4329322da5dcbe93f494c309708f2acaf)
(br 75
(k 8 19 0x3142f8a182e91d2044686597a5a8d28e62a65081cd530a9a5a9b83eaca544911531fc53c5953743c2b449ca98585535c4cb13e1f4668b18fe2c287a520e615a50b1e1374fc9a9292d60ec87135102bb86285e92d244418a30fe4781f47314621c479562ca5642f5770b4acaa7843c0565c2de5e94225ea085dd7f31e64cac94360c5dc9bb0a15a0b53924e11a10e61a6212d30c32da108f2f45689f5c40ba988b4a869489884f98a66a3608930c09a618ca2f4628a1125048a9e50d2f21e4dc8e99612f46cad09b92f5c4349431422443e8ad23d0b)
(k 8 24 0x20c4398b14e5cc2e6999492aa494dd9673165bd7708f25254d4319b47c4953713749c18c5fcbd47432ca308b08617a17329d3f0cb22c438555fc3e88e936122518830de27c2d457446aa624441841a3650c379862a61c46104f8812845a98a2e643ca9aaa0ad30c30ca32da214472242b29b98f10653cae89f10e1469f95626623a9b8710fa57847937151234878659066685189f08d8a70ad2d4870c616ab08538de6189b10613715ab898f0be2d4cb0204892821125a98d1066192d0c2388ae93357c1cc658ea16508932c499990ca24443d5526a569370ea20cc6a5218a6684695e12d11263caa8b1aba2d4cb2ac2240de4b49ca665dcba89b31a4d4aa92f23658c6698a5748f0cb0cb2bc204c525230661856912a1a622b21065449ca3a4d41a95518a16a488ae91e1f50b)))))
(br 80
(br 102
(k 8 28 0x46842a3622c6592312e2bc4c81e43ba6633c57931246558998af1165841294910648d8d27211a488a992619eb485698d05115e414488791954504290e1bc4188b15e166389451451ec194972725a43c89929c2cc7f0ad08daf25988319609f1a47906118c2b44888b10a5589f863166124418cb1225a49c95326e564388a22b84c4af0612b44b91e047a661f44b8a727e48c3f84b92654c559391344c9a12f41342363d8c24c4418184b30f220c348e227c3788b0792ac4288f0692b42ac9913f24c22c9706148c2463095e398a28ad27e2345597d23a4b48295d2e65e4b094f2d624c13f27c4795a1c5331060f623d632de25a2bc5e96b54c2accb14e10a0c21fc3d92f20a47cb08e61149b83694e58c319432cc18d0b10b25d5105111e42c8d8288da2b4264730d226c264cf14548c2b89f89a91e614298870ee10a3983099622c23ccf2de4b448c992acc5)
(br 98
(k 7 19 0xad0ad09f33c448569325a8a98fe4e4be87323a23c4c4399462b22a68e90a0518ea20d2d0a22b41e84c8e625a3688125c2645a88f2729182a86d1590644891f27214c448a29370e64bc8f8a2a36112489161fc4b5930734745652526649c49447a4624a21e4c8370a64cd3f2f41549889915a46c928cb25a33c2b4969312de33ca314e2f4ab)
(br 66
(k 1 0 0x0)
(br 85
(k 4 14 0x2de48cbd244a088f1064945395d272264578a3)
(br 71
(k 6 28 0x18ccb0761c40d83708a5042686f24614c50d392f44192513e2bc498a727e1d421623650ca719e4949f91d2a61124c8aaa465e88315e4b965262234308a3)
(k 8 27 0xa28ad25c2b9332d24c4be91d12705aade15e98898a669b85a87525c418932e628c19497a466788d07557432c4932615a1124c8378594ad25a1669b9730b310e308939374144dd230694ccb533c22c8d12d1251b08d13222c5189126206f2248720a3988d94e24e24619e4c49f9965684d0ad28c498448e61fc4b8750922345391d2040f29884999e15e1b9230a32cc22d552a24fca9a72065a164b88585a87f24a42c4d86f2043e91f0920f645a8612e12e31a362869b84b8a194532c4389b33c24e45a660f64cc9115116a91821c1b9371943d9662a62d2116b790f0de1169999624c570cb08b16650c3793724633c4d89e2983a8a191626c26c81126388999532365153915307d1c425c9305f0e24dc8b1cc33c0cc3d84506342c3c92e0c68d93212e26c3e8b306e1349393f14f33c9183c9324cc928812b4bd))))))
(br 72
(br 102
(k 7 26 0xb30c232a2369a8712fa5685591a50ca481cb1a26a269852ea2a6b6854d6927e5dc309850fe2342cca751432c3686f2522b447aa206332c389351d4545410ab22c2b4991411ec2cc2b4ab1361fc3388f0f61c44194111667846897097264678570d21ec4d8288e662850c3916623c46ca74140fa558a19365e8998b348c29c9f)
(br 153
(k 6 23 0x568bd9492ce54c61861a4618cb588f594469bd2ea6144c4c50b32f448c8925a5dcb493f024e22c79594449432a24fc288c50c25688110a15a2648d16a2acba83997ac9935)
(k 8 27 0x4c8ca30ca99650ae544538174714a45585999e968678fa48c408890b515e544a789314e2244c88b0a246c46c264b315130c0e86191624d2713143c1026190523409ea9963246558a191f24e0869b90f11246c85857146b782642f99613250c1da3628c3e92e5688f15327e28613750c9196624c3c8cf11619e4bc968931bcb6a4e09e8d8408ad25c48c8f08b24e32cab2f425c04a21c6b0da1ec2f91a19430c610de1d42349319e1321c8ab0c61fc4188f0bd26c112569165045189f1cc1665e86f11e2bc4f8a31061945589928229c850a708d17c4189910a5a43988b0870ee1ac3d8750c642c5a832a861324185691e1f44092e2864d8be9121272d52304b8b529e5699e18611b2343e92e15c459462fa28c9f13f1061464b89b0c615c3987b116224679231b405f1cc9195525c459352f4c5)))
(br 102
(k 6 16 0x7921611c4a50f0722c605c979562664d45054525a1ecc512320c1b4a70a0a7e29ccb0a099e43c2290b13e20c3c85f0f6208628921fc23cbd13711e0fe25ca18731254a485a4632c5395e15123c71)
(br 81
(k 5 15 0x12d24608e1ec9191a25a53925083594c50e2204598af065574b686d)
(br 66
(k 3 6 0x538b312e20c5590f)
(br 182
(k 6 20 0x4495a29c8f25c23c650732cc8d88b2f44186100ca5e8725144792e3c85692333c2bc370975944f83198612e55875)
(k 8 29 0x6d21e25223c24c399270461ac2f8a195310b29c6d12514e28a859664b8358545252822254548c0a51b1394ccbd08922c25c03925c9b84aa291b0ea26c538978da0a60585691615e998a2a0a2043188f32c1946589191a4b4928cf27e43c4903d95e24c6786e07324618c973143149f04999612e48cc515e558399060a70652ccbd0de166559230ad33c32c6123e26c4f8370924cc3a8f208129c4186b1365ec2f87d2464bc1b89f21e4cc5698609195e49c399290de21c6789b11646c388792f47f09b8550620943c9512b2414b294924a568102ae8af11625c22dbd2b42d0e20aa544939bd2b2c085d0cf1a42087f0ea2241a44b98a25e194628751162249a9452de54c419561612ca5652708364c929512166046555d13e28ab782081a0c5714a89693020a4188410742e8ad11b6bc998714b44b449097234a081e42a8ca4941ac2d0820741b4104650aa249490890d43887f2f4b5)))))))))
(br 146
(br 96
(br 155
(k 8 26 0x1462bc544a167c4cda913e5485496649c9a8b491a0a6418578d624ebc9430998a10e627c4395249c8a9790d2988669354a42a48590229e618c18a288786b53cb59795ec544a32c60de2bd430e60ca2d8c293548442c9514f30c970bca4e4a42faa7b02544635432d44bc468ccac61ac988811622a44198a1592f2328552d22a49491526a3153b24608d55ca88cd28a1648e8790a31f425cc50da4cc33d4f24231e2d685a1e13217a549420ca5e43e8c52ceac8bca4e1296a487a2a12e2b64cc5ea1e2358507d3022f29396a4d80e6548792342c8235590f218428ca925c146629550c5564d093f0f25e4a110f1524088787930c14c1e4b31861ccbd0a321e2a5290972d4ad)
(k 8 28 0x53c5252914647c9795b2464fc25287979292694b48931465697b1695b44a55103d50c4cd350ad1cc5ed4124e26642c4294f1520878fa9484089a1dc5e85913f2b5231232864d4be8bd6945a4acb221291fc8794f24e4844292e246a081fc975ec9b025d452f65b4c586d0fa43c428948f291aaa21e14f2664545e95d25e5a50b2a25549d94310f2c52916628c4f8850e6504570d596326628d452da544bc8851525258507913256421e3090b35224643c9725e4cc9f82ba925452926a5049391d2d443c399272a25245a91a0e6504ac90f2d221e3a94224617b11a1dc979293348595d514c294f12328c53c8310f2a458d3512628aa18669294cc4a55523c0d607a63c9fb2e2a457a4627c179334b69311943e88d5045643a869342a7828cb89311a42cb5217a43cb10a12f24a865d231621d42847722aa48a49552461424d84d2d453c2683e8b52f52935448ca18cd2926042495524e2d4c5))
(br 88
(br 86
(k 7 21 0x3884b99a1b45a4952660de408878f224643c938952661bc3c93212e204ab1372465e84b94e2461e4338a72162988787919a5985991a13e23c9a88d352624a486d19e428252378ab2624fc2993524e584a28b333ca48795544cc9306692e21e8593316950c25c7109515c48c8f0970f24684b9aa9682146911a0e648c972aa6289184528c28cc3)
(br 77
(k 8 26 0x5aa920f62f44b85e96a1b4be85aac233ca12aa4a423c38a1e07919e50a6e0fe1ec9496321e20c3c8930ce1848a8590da1cc4088f1a42d4154cd26423cab0992543342b96612a618878b51661e4498c317a2ac4c88f2a4284a302d52305a1422c85a8f21b4909aa43c1ecb099e19e3988d1212ac33c33d232863548f16606125cbd079262a28a29462ba4c89b90f28a61811e5e92e24c998af1322cc518d523e11e668ae8cd20c4c4b50bd2ba6184193e19a55a523289898910243c479490972a4348b50532acc5)
(br 167
(k 7 18 0xc31a32b625e6a93b2fe50c9712926e14c2b87f2cc1c45088119a4683690a16625c4c9561264bca193315651446a6212d1864b8710e6214a30a126e43c8f0b310a4a8ad836a5a50cc513718a1423887728a2669687f26a2c64198924e4a485896aaa0fe598b0a9250ccf)
(br 176
(k 7 30 0x28a4dc1069b8c52be2cc5793313b284558d513e24d2714d5b449d4115928223c4191f1fc5655515943c2642d4c55a419a4cb5211e1e58913709309924e50a7623c531792543346196d11e11e4c8e207756c99a920a12645a92d54426487a6a2be9484c81952f26e4b9330bd2142844b99a314514770cd20443d5d2aa0e261989133524524d510f4a42045342c1660be146678b30fc474c31262bc5648517a55465032314a9)
(k 8 24 0x17b2522ad2324e15d4a5550a60ce4bc938e61569683190f25a579330c528c49c8512628a1c4498b51e443c9999a246514988af14624ca1855b1235466a8219e12925d2f2c62acad866a6628c4bc4a5432d45151f5a448cc304ec971945091d3122044281c4948831948e99e12a878190952a4535490bd3541cc2588f2661bc49837312074a48530e22d4791450ee4683b8cf15220c9087f0f24cc8788d06e24c538531462546a8711642f44c4a91064a4518d52ac0f2574851521ec5196611e43ca095d2465345983290624c4dc9710f4b4a888d0ac8ca55891855a5a1fc8795162c14e3ca8a142c4841292264cd028c9993f4dc4dd2d11f68c3f885a1e28a5a887a5249c6530d85)))))
(br 84
(br 77
(k 7 24 0x2d53709743c9384295647c9983086186aa521cc3386115e2f4668ab1322148a8830a13144307f25c1aa5a8c528c25c8f09743c30cad48c43c9484ba6e49c5591f266658878970e62ac4c96626e1324744f95621c4588e8e60ab31443d511bc3324cd37292142beb1a0e622c438562aea18428ab23c2ac6508f216c588784595121e1bd3728250c1d50b2461956910f45427c42c32a1e948948fe17a43c970a128ccf)
(br 86
(k 7 24 0xd60a32c25a8c521c4a8bd1962145786f14e10f4a48b0b54b4498458931463983c8a34542044c49f14e21449849a2a3289b88b13e24ca105e94233c8f11506b30c5e91a1864a4518af19a55c678930872d4b30858871168788d2c227c23cc516a4b887842ccb16a2f88aab248c2665099a2f42f4668a325cd5)
(k 8 24 0x598c54cc4dccf053d3725299896a5e50417c8318625e8788d1611565989791e298bb8b3262ad84cc9b8a6b58a09292fa5349f95518ab184dd5125c12e30c47894966a7a162c24dc61885a5226e9993f13323a234ada625dc8f92a50c2d44ecc29332ba94842d292d629eb193f1462345595b43c968a1059a6e23e1028592f28626e9d88ea7e17ccb25219e5e89bada1c4349311d44289491e27ea08ca0419869b8a1a522f44786119a918c281064b93f1425244696a50caa9410b223a5e90b6d457832a5248c4a85589495e6689498612e58ca188d2924cc0e923544d50c28b0a624a4478408fa534668cf08f13732caf0852c2598ca0653347117a31515)))
(br 76
(br 155
(k 8 23 0x2cc398bca7e0ca3185ea464b85691627c24848cc52ac2d49b056ac622ca78b313667816a2b5436042487324658cc687d2a22ac5095e4cc12e4fc3997a1bc4f85a93f33c578a70ea06e62a4e0cf55c2d55127e4cd290b312925cc30cf0c3314a316121e25c4188d352614a786515e1e4618538cf0520d4248592cc8514521e32c8598128614c4d88b26620c8f0569424a43487124e4d4c18cb0f62465793b1234bc8590f29e2340f2ad96b25242c9d92e15a315430479425e89994e20ccd)
(k 8 28 0x33c9987109992333441847a1e15642aa2242be855cab0ab4b43181ccab12e50450a1e14548c8f0ce50c4587f31425c56856a4618c3c8559961c84b94618a4b4a70972cc25c9a84d91a1b45094d15928aae84924e1c4b50970822d465059cab504658ad35a5acd197f16666cad855a664d448c8d0f65dc5b446a1e42ca891f12362ca1af209198aa298600dc25c79664619a9684319430fe24e4093f13f1f44fd69514102a291e28649cab84934a4cc8799330230c4d98a0731021144686d2765087121e1e4cd10a28a5a9792f43025a95923e33442d2f26a53c53c9792e086a193b12320c55a520938ca5a8552ba254538b30e216a4087909723c2aca10da4a475))
(k 8 22 0x8e98517a2462bc3a8a70ab314a08bd2faa48428aca4656839aaa10a3352d15119a6349d86518a4849f94f25a4b8246d7863615370cd292156629512d25049f897286d28a28ab5745a8879371021ecd09793165f4a086d15948c9f82a2474988ad2d42b85799a6a83a8e624d690af23c334ab09733c5989f8ad0f650c5a89b3146903089b98a484479492a22cac22165249b8a7a862869993f49c1166a8ad0e623c9b8970d53344ec9b9332862cca285e543166515b509226e299230ee0ea4787115a5e84d95621479)))))
(br 143
(br 130
(k 8 22 0x524668a715e0b33341cc8b2622145186f1451aa5a83e8cd46c17aa493129c2d4af07d48ca10735a41362349395a15a448a30fe27c5383b09220c524b530c17a334a11942d4224c307945466839ad628a3098b0bc986cc84dc3991ab7861a362626a95d282608449550d23041231e5794c4ae8712041264484c57927e55cc4a9e504428a32fa5746a9611692445388b0fa24e5a85a8d5524950bd061292488cb142124ae8750fe224518850a1334204b51824c82622d47110246c328a19825692308133415e28c4f8c11cc6693257529)
(br 135
(br 98
(k 6 21 0x5689b2822448d86d19a19c4a87510a186348bd11a1122d4990a9284608a983f236284b10ee23626e5a8c30da234a281f4991622a47322a518224a917a11a5086d1462142254914945419640ab6112a2850aa62648b)
(br 152
(k 7 18 0x21c9b94d1820c25985195e044a36b69860cd5ecb105cd335b4cb95d15e4fc588812b63995f16911630c8da8a15228c6184f29a514b50cd8b7a76504c31661cc4989b28a3349f95f29e52535056986594b98aab129485b4c148c3342a4cb186312b68afaf223628d352b627656c919331225ec579292d4d5)
(k 8 24 0xa89452f612a4fc5997924660415d5d4a4ad9330955b42f47700fa6191254a365cc13530c8e9152b6a4ac22364c83c9610952c43e858932398468993346a8a6902252454b48ca08d11b2f4a90bd5bc4c8812f22925a84dac2182578851621966a82cc8da922c4b59532762bc60923334a111b2aa32cb995724253c8a93f2b665c9182ba76254bd8469aa26c5548109513b524ab94d2365fd290c316a334588990ca354b995b1829b84d935292a28aa861ac25145558113b4dc234d50a69865245795d1322ccb55441bc9b93332e2644dd6b0c306932c308329668d84486917a1c49187b2be484469451e4454d55b4ad)))
(br 148
(k 7 20 0x14d05884f982aa829a48a6e60cc397d2ba4ec9fa4e276308a8a4615d2b4d514524e5e815a535272ae515552fa2f44c87d2a21866089b2e65a49fade2d653cb099b2d25cc9f95f0c2604116938d518210c909572465a49a8bd1469ba865a8cd)
(br 90
(k 8 23 0x2a4246a6aa65f4349510fa2f4998bba422aaaf99923a131246548a10721dc248951822f4bc9652a21e54113226215a48c24e61a622843e95266401c4ecc35e42851d0c30b3284bd07b15117a47456902278224570ac2a4509621224c8544618ad49cc115b09f9a34c4a9242264555273153708713131415ccb0652b43144f08e98a5086197a24e6083a854a6227cb28c112a408990f4284608990ca6045ed3113b2b4b989b98a1652a52313757c61054a82ae81249b889524488a314e1d4244b117a2fa2f4a13320ad4d569132314534535552fa664ae8448fa262a087518a54854ae61315046146c112ae8a90aaa7649ce89370569129894f5244cd1d19b2b64c5610bd2f213432a821822625488d0d22bcae8c207248c8eb326a8938aa9aa534db981146204989732a61324bc9d9492a64c56929e102ae91b266132a089894948d45)
(br 145
(k 8 23 0x16619a9b85498a554a48a69691664e43e8cd2b4282608f21ec1d55d0ee11a57466a8a18a13e6090613b2343096226ebc8608912f40ee508ad1bc2822c4c5204266608bd139504d50bd19a17a6a899a72224314a92f22b45180de5e93f0d24dca118a254a68a09062a44484690e1aa3c982137524548691121e4bc8c24d899941142578468a496d1ccc487d28611a408a09371466282b9622a25754513665428a519934ec2a44886f0f255c408c521c1ccbd0a3354c3073149186575450a92b4bc98127620499)
(k 8 26 0x6694e4c462854d7b087336b28990c6182a2831a4e2925e85eabe2bd33185292b58334a71529a86a8bd5546b404d27e26cad90e4849c9572a2514cd8b1286999272be1ec6aaca2bc9a93b2aa5685189f0e6262658b5aa620c4c5330ad2bc2f51b2e63348b11b13113b46c9b88eac22f4530820d22f5790c11664c8208f62a65948ea9218250c408bd26c1e4598ee0a90cb2045e87b18262866962264bc8ca10e2f45884ecaf4c4a89aa1322d266a8a30a515390378609aa46c409452625744d342236b295116211a6288b55541))))))
(br 152
(br 96
(br 90
(k 7 23 0x574a193546c5751d1975345744927e5d42b58114d21e279890aaabab48568c53125354508901691a5691d0ea31481044962204b998928621cb4935095244b793721e41426c690ea0ea3683a8c228d2916f0434dd8d02e9622348e8ad0d220462941292284970a106d26cd5)
(k 8 27 0x11a26c2c89ba4623a6a88117346c2845b276246ae8a28ca54c5881522ca34942354a9a8210414d5d1625149c84d8691529185909b25c23a508ee22a328508f210e368c20d548c6294324e57ca297721e2c4489124a42354d09ba3a54c234631961aaa794d1626049487914526e4a4b791b43c21e9b9061421cca99260a148ca093e0a91422bd4113e24c504c525c29e5092310627c43cb11b45cc1944aa82ae8de14519a49cae94d19e11a879294cc4b91526a5686346294f10f5354113e1b456aaa14226e49c6f2b62cc5193f2468284484691b2ca5e4ac83508d5b4c4935266878732a612a918a6a8a1152f226c4f955246b69412ca6a84aaba19629a4a8a30f2574a090e21e36810e4cd3729a878930e650c4f9272a65684b88d0e61fc224d516d49cb4844a8a5342b53941420a5695d24e25c6a9894a4c3))
(br 88
(br 97
(k 7 24 0x25c2d4a34bca687f0ae5fc1c409720c4d8e224d3b2e64cd0f27e0712a43495924e1bc3c88911a408878e621e3d84bd370ee2d41c50f10f2861849392a26c2487f26607c2b8a92ae14c4881129da6e2043f9410d21dc9687121e5184b51b1cc0e6448448a343c5987b0ee26c6718c4ed2314d51429eaa92314643d2912908d17cad)
(k 8 23 0x6045494124e16c4481749984911238832a3a4d89f14e0b4558a30891b426a349422441c41dc518d2124a288921e0e61ecbc88d25c28c5aa661125583d89723c10616a1f952538519334e428c46d1d35a1bc9793308923c14623c9729c23c6953c48c2aca32b4c50f226e27607e4e53729c4b53313948c1e4488730ce24c9a88d1061846a9152ac3a8538ab29ea485094f2461485595226646c9188343c2841ec26c711e4548c50548d51bca287f1224b8ab5041c46a9151562665692308d17c3d8b266809f48c710ea244aa8a91126a98d12a53419ca18f29483c8a087323c5482d87f25c20c4da1e0a123c578a62c62c2a18f65541844b87321e2ac918672729681e4ab15e1ec418971744dc509461850f62e8c529e19c1a497152244574a311d224224ab1421529696a0790e628c9485f12a1c5332aa43c939352b4cf08799e1d4448a706319e4cca12364a4aa8ab12228cb3))
(br 84
(br 97
(k 8 23 0x18a1843f8ca3544588925c2fe8d838a5e26d2315a0ba18a4088b0f224434862a5a1ac3081c54f106658b32ba11620427d232b4468328b2a9e4a8569aa26c204892d414d49cb52da474534b8a5a25a8d82fa464cc2d52f1714fc1b8298891e453421c8923425c4bd374ec3543545113f2244690616f2b4a7acaa989382d54d134c49351aa25d2908911a196134968a22b49982544584746f11a4484595a5842b4612c6288288ba26d3704a8e222446cad27e5cc4d90e24c10662856b1a26cae8d20a22364b89b0f265c9f93336a1064488d1695745190211d2da449aa13317d6508d07626c498492cc224204aa95a8a8276d1a36594c69731369184ecad4a50f)
(br 90
(k 7 18 0x2985183891d14c4b99e0ba0c55841a9231061bc5320433c9508108b14656448883314598612a64a4650951062ccab0cb18a4489b1652aa5748792d0d248c518b305710266c1988925e1bccf08725c3289b2b46048d8790a32aa408a10678e2a088306b28248c41a5a236ae8298de2ac9489b27c09b25c2f83289a4a4c29631d45848706b2b42be5690209a2884d9122acd5055aba48c5982d1221d49996512a5048d)
(k 8 23 0x5787f2b621c8d88b1aa0cb43c579550cf4dc4a94225a2ca5091d0c24d830a8214211e578ca07a0c6878ea45433c9b87510e27c3291210f2b44594125c12a1bc2484a8d50d24bc8ea1e2442844d897334cb116194439560be22ca314120c4cc4744748f10e0ea669561c4a18558458ab33c1449f08f26c9a83a912554a109986f2ad4d08f08b2ac9789f27226c22c6928c50c458a9a3a2245192e14123c43c288ca0a2658a30ea2248308712e4ec5188113354c8d88b2aa194ad3141a44fc0ae5090e54c19cab1269988312e5981332049ca3a5d4b68952ca1d4af84f94f4b4658932aa574449422cc6a94e0478ad32c4a96f29a5549bb4213414259b6a0c69662b44795d32d6526a29c378d509515a5791510f2243291a0ca0ba3145311217b0e68e862aa61e44187f12e46c878952ba4784f89b2b443d290ce23426cd513728d23)))
(br 80
(k 7 21 0x4b44cc9b13363431856a4e0d225c438810694b4b508712626c829660f23f830a6a24e4482892a16a0de938ea0af4cc6aada1aa0652d53547426cab093a66468c692d504102268892da1fc3a91d11a4e46d0d529c53c998b287b0ab2cc678ad1652041284d0a214e828b20591848e94526a5a4490bc892ae8165336342cc568f20552bc59a82668a783491d2d4969331462aa205390ab504224970ab334c5)
(k 8 30 0x24e1cc04f1e43795a26cc30ad33c2b5891022bc32cab11e156368618ca5a430c82a2a1332cccd06916a4a88a89208d2b41a4b510223c668a73142926284599a3a81fc388f24b8828c22aa2d2348b68f223c558af0a446c314c31261844594114e1365596113e15a3d83c9461cc30c348922bc3904686125a25c828cf15623c1e4cd0aa5681b95e50459049c8a8970fe618d227c558af19a0ad22a2d46932c3a8613541d46685a8c329e57c2ac38a4e5549785aa360e2918cd1434ccad09518c3547f4a41a45bc2d52712708d5bcc30a725caf887a522666788299a2f28a8c52b4a087f5640e6618a70921944789314627c578751562cc318918732da4cccf0fe26c18c6d0b514620c3294d31489)))))
(br 98
(br 86
(k 8 18 0x12e0974e4548ca0ca3481a4c32d4146329420ca2d4c107b26444816c4f9864083289725a43c4c8518408d24fc909331125a8328a14e4431391460ccab02ca66162619451124545e4992729185397329e5ac2ad335242ac3d83d8911644688b08b554244690a121451899982116548a983795b21628c8d92f53caa88b0fa48c971cc2242a4a30a9087224c30871cc9c85a91a1869185a9562b84582440c55b2646787d2463984c91a13e33c428d209925d0f16b50c5183e95629c8f)
(br 77
(k 8 24 0x668f61425e94f1122a436957092152458990ce24eb58b1a1e10a27cc30630a11bc33a6626625d2d0cf28c538154c114648cb50339331065489f16248c428a316a1b43d84b90f16a608368518fa10a8e8bd13e4484ba721324744888713e4fc9187b146214608cd2846506f12e18225c489590ae1345087b2c434839a9228c4f8b523425a4c91512e1332a44b91532c919561521161bcbd0992ac8a87b18219c5cc730c10fa2f43d9152340de558d61524b899a1e28c8f)
(br 50
(br 96
(k 4 9 0x2da146468cd15224e2d54d26a48491915)
(br 194
(k 8 24 0x1624c8cb09929c29c4f19e0ec3681d42d9210da10e4892e48c59059132408518b10995349f0490cf28c6b5230c22045388b19a1b4ab0630b28e90f0490a71628e9232ea24414e4b8cf27ea284c91e508939455541868e9550f61844587d01911a508912242e61b4a18c314e1d44292e10a2d87d11a5ecab88b1124cc2484295643cbd08925a5a89185d17a55c5087d123116204878710be1846189714e8e89c8a74fc19e559c32d628c8d89127e1f44c97514e30cafa660be9389ca5e2ae244aa93f27217c5a50f19a21e3e8a14b4534b52a4186c193310a2a45a98d58c2049396330229c48ccc93f4743e8ab11a164448912aa5e515)
(br 156
(k 5 14 0x2c5212e22e29695337650ca2861aaa2aa5487b16d48c8a967)
(br 138
(k 5 15 0x24e55cb688514d224a193b27e484968a7246234aa979)
(br 145
(k 2 2 0x8e94d)
(br 52
(k 4 12 0x12d112264878b51594fc468c32ea5543d935)
(br 80
(k 6 16 0xc64c82108b2a4998ac9121b4938cd1020732a4b78998c660cb18cd11a2b2368a753c2d4164cf0b5224468cd0425e453ae619e2e65486e2b62688e89994f564a2a7e25a5b555)
(k 8 29 0x4592e4c96917a1123a84d0974743e81f8b12ac2652705f162428264971845b4710992045644919a5542d4b088f2b62ac32c1f4a319a11d584cf09a214392e2146b183724e124ab8b0a6623a1562d569106449521b400b2649711e3d89694323a4cd3f1410fa4b42f84916f474aa88e94d56466af213246824e968a925cce9553821c40e8590be14e6686d0922242684c91a488bc9352422fa19eb18892664749092f584214448cf1862f854aaa3664753f0da878558b513b00112d23c5e995302b088d10227cd194f12d0725892e55cb1854a665d412e2d5614740972452d23a4284914d22425d410894841624b96f31aa285acabad25bc5a53316953c4b5792c6112a28492b2484308de19e084484418cb18c53837164368a69454fd73))))))))
(br 64
(k 7 23 0xcb2ae4ed1d11e1868d943155544564b48990895549f93915623c46c63534418a88da2b22247b0939124fd3305f2aa908aa9433044fd631554bc2244c93f2421849393319a4e54512f08950c18d1b266484cf11d48c17a2454f1322145a8c114f334998678bead221453d6519a8d8488cd2a45152305a8bd29e4c8449625cc87847a4611254a9a4841cc418c3266534918c10c34bc2fa3ac2915)
(k 8 31 0x26418ca1122144618285391b4aa85588f13e2d41bc3a88513e4e44684d0fa21c5a8951864b85890f1242642c942302218588e208d26491063142369551044e42422b6ac92e124a294d19a2a69c882474998b509cab6564cf096882b49552869f823cb114e30c8785b0da2d4aa8509414fc5f04f8e623c25c591ec5ac1cc8f24ea4843c730c64cc5a87d3161ac25d3f2a48a923013ca11cc3585707312e28c2d88523c419820cb146478710fa1ac438a90ab2d4458c31063482a41851d11e5585492e1165097922a1ec468b588328c132399861b44882e88d1326081bc3d11a11a4c8452c2284b10ab0a923ac189103e5a8418b51621bc3d89f11e22d550ab1332465087d14526425cb1186234bd01ed1d30c458a12da58ca186d1222f43e8618de2342352315c89)))))
(br 86
(br 182
(k 8 26 0x12f24216325a1e4269452e655454c4b58128ab5ab61bc53d1b0cb19aa68e608d25cc101daa60f6ad8860422d65e815d4f1e4264af162134aa85f19a27cb31210b118246c65af22c6b5b060de0f226a4b8399564c8a120a678bca7611e33c8d8571aaa184c8a917a2344495b11e2aca708915633ca30a721e8a8d4a4625a2645589186b0ce15c4386926c658af14622c19655922246b485256b1c42acd51452f432c8d06930448c59952224334234b12a2a689688d43c146b288511690a6625e1823783786aa2a1a42f84694642c6088a91b2421bc8706526c5a49943c3049f08d48cc3)
(br 164
(k 8 25 0x42c42c8f14549ca19532be54490823d0b24e57c1c94359442c8b023d1b33c90847a462bca98b52642665e4a893917a515234fc4ccaf93b70c2d50514e2be50c9d826ccf42ccb0b7a16182b2ad612342ca8a5e2c6515350304570599526796f13628cb50ab25c478bd10a4e45885194e1cd5516f2a248c245272ae2de4cd0f12748454cab20a9489f82f5695bcac92104325c285231294cc08948c5349c244b135417b2a253c93a66b289f25e25c122559325a43d95726a2f68789f9aa13349d4511629c8299a14e8a82f44887b10a564858ae454978548e626c828c791a1226a93913f48ca29270a927c1e49914e2c4c3)
(br 80
(k 7 20 0x27e1bc438a30ae658731610c2b784bb3221432ca917312e2a44d9430972cc2697a2c454c5999a0b333444a662aa26a5482ba5a5e466899266b48598a2a662d4488d291228cb48690aa1c42f44089f2a453c49cb55445642a88f09926d2133c1a4a78a31522144787330456426d7948c22d39)
(br 85
(k 5 12 0x4cc4689a9220ac2c4550668cb17a4d4b18d510ab091516a4d923)
(k 8 22 0x1ec2864d8a890f42c9914e28c9983798612215ca696a186b482f88b21e2b633d3b13b5a4a883d8ae0f66a84597a132b18851c4242488852fa1f44790b2245bc2650518628c398852164084b4829361c4cd09091b1164c85aa4e29a29e48890a4e9484bab60e6b48488c34ec0e64c99a9a830c5987e29c2b21e43e8cf32c970b33342d4388810f2194b48621861e45a91212e578a890a29e5e9522a20f2b293326a204264b5372224d096951430d1509092e4ec2994311e27c5193310a2f40e83914e5884882a4c30732cc3d8cf11e2bc8aa1e06f1cc970c328c14630c8d29c14e618b319e3054303d99e13621cc114e1525183d9120ae4688d92720430553044a866a82f8439121ecc32d425d3902b93530ca98471121c453a0a1692b654d0f2f229c3d85496a4e44b916aa829849c9d8ae6188f0e61526a89717a276679453221864493910a2c523)))))
(br 80
(br 176
(k 8 21 0x3c89f8971052cc5795125e668390c61d41e426c9910e23c458308b30b11cc970971d422d512f46644894523ad088e9275240975bc6697a4cc6589b23a6956904fd45264d297912d334aa91d2769a85e9450bd49c264cd23a5650b09b25e42c8e8832a62cc9985e8b315e27d271462148906105e9121c49092e0a69383c99a214579aa19616a23d1d1351334743783991e1c4bd09759414caf19a2cca90990cb2aa4b4b69455a4a192713e8d83d8bd136162478cb08b414558a315e17a24e9696a196214578b526a49c458cd28227c2895111e4fcaa9522ca2865e90219a1b45e87d1062bc97049c8b11b2ccbd07d28c419332241d45e8cd0631629989991e4ec93883474cf)
(k 8 24 0x7911d2725b45992126648c2ac792a22a44a9755a4b285a56f2824cc9c9273042accf20a0c62341e4d516a16a4bd6b16225e38693979282694548532f45e45a50b1625bc938c119e48d1d6144bc4d91b0f625cd78afa4649ca899a19a19e25c9b17a1d4b592f09b4745ac9991223a5390512a47809e8da1623a2ac6aae65ec42d2f19a28ca995f2a248493844ac623a6793b1214cc54c54d0b23c12e8e933236d790553c2b25052329e41450d2723a5ad3f0a9a9e9a8408328ac8732a648cbd236246b695217a9c86347925abc86783c97a5884d43692d53c4d5411a42f458a9217a2466096929e2ac9693f1662725391a1212d425c3797a097242695794d42045515214e4689388b26c2f52322555))
(br 74
(k 8 28 0xb15041f41128da9a1662a43591a4fc9189f30c26ca3129414234af037952658ab02f8b1252618a315e2ad2d0c312e234579161395042a54f1666783684928a1e4518cb29c1a4589631022f2be8a998223426c7908204d2c48928a5a84eca69152c61e4369221044548920a515610c115249c94834a722c4d502365487b5aca895516a8792927e48caf87d25e27c578ab04754126c998b533c478619aa1aa6688795728a57c3e8751624a45b4cf0cf23c23ccd07d3549fa9e0b788f07a19c53939534b11aa3344114d0af334990b10b12243d87d11e514668991364683982da9e26c2a4250830dc30c4906f24448c7d05734a58c518b32a22168d92f43c48d3312921e4c89488d1a52c4378790a2264b996a1666698241549)
(k 8 25 0x24624623425c3e9572661bc9198216a3d8469966a89915e10e2347308d2cc2a460a2a0e625d4d0a90b11cd0f1230e64cd3f061a7e4bc5983da1e32c2345a98216a4888a96d584378af13e2b85bc4d26a455290c10b12648f11d16a264b793913629c9f9150b13549195623a23a3e85a96216a60842a66264cf1430b10d529c42c910fa2de6189925c998278a70b55345792319e4fc32cab49c2d491aa616a53ca996d30a1849498d15e2aaa88cf182252a6847ab24fc54c61aae0d6999522fa244aa923186428a284ba1658caf95129e5b5390a911623c5788512e0a6a99731665649994543c21e61a2a5e8b78af0bd26505)))))))))
(br 130
(br 112
(k 8 29 0x4e9652f2514ae848d552f24b54d30a0bc39972519310f642c17244826d231bca986d0f624e9f95b0b919427cab13b4d450d6d0af2964d4b6ad21862465794b28a1dd3106d5944ed511214b4468972b42e45196a272a485cad6172b0856a7a18d0892465696d2e51923a1230852da48c4486712e9d95a1324e49195512652c93a9a2764a96b0579724c42bd6f146254a5aae5042425c85ca560fe938752a21b50b0b9574514ae96d0f22149c8992825944989ba764685150b296504b793112354d3d0b958427c4a85ca6230c5186112e26ca88989692244c5391374f51d052cb94ac9389393957417c6d17f2344ad6d0ee4f44193f2468c98213a474a1)
(br 96
(br 97
(br 140
(k 8 24 0x11f1274a449d45146a184fc93a8654d4b1291962868fa6e23eb68a191a23e398b4a3a2864dc9aa1614619649c9b824aa29496d28a1cc4b8830ad19454cb9050d1f17ac98ba23e49d6b1435f427e9bace2a259cbe98b2e627d631351d4504a8a3a1962f49085ea9685ac22ba5ac949352964dc27a5295d14f28c59a3e12e5e83fafa1bc2c25dd430a25f4b69af2c667cc795927c2a68f97d2b44dd6746c5145e93711f27d2307f1372945689fb8e27ec289f2a228d39)
(k 8 27 0x28a9e88a95d50c4f56d0ea8f91d0c65ec2145e457c41972194aa9370e62da4894547c4757b49c2546d15343c2e50b09b5a42e5592720992d4bd11a1292555126a044a1e1a409e3892747c3983897209526d3d2720d285a52234ad0ad2722f49ea4615d2c24dcab88527c4c89386151f504be85caba5ecb68791124a93514328c1756923a1b45e89395a252438632165644b88d2728d8498568f226e4d87514a2643f8a30ad46c23e5696a0de1d43f89913c61ca0a9a35447c730ad4e48e88312e9083543551516f4a53b2825fc5e53d097534b294f08d4749c887ac20a897b2da1fcadac24e4a18ae659531235149083c9261cc48c4f5432e44ed3f0cb49c0f2398ab8ad4a4ad846a6e0cb4a53b0d211528c939aa19629a4ec7f2e43552347d31))
(br 90
(br 140
(k 8 24 0x598ac8813261d4ae93f27a47c224594ad4a44a4a550c50c7f1432ba52c358a554c2049902b9364188708d2ba4f84d8b205b27c4f4b327e1e43f82d94a224268408a55acb688723a5c8a19461125ac970b919d17a9b97f0b3474418cb14625c0755d02e94a634ce95913e1043693117259426c596142e56d5842e44f88eafe1ec4d93d0bd19e1345686f0c21fccb0da0ea224af13228c4b9420f628a294448ae8ea28651a3e0ae3786b0a333c4887f0591425ac3186b13e63c5688925c17c1b4a1196308134972f51b)
(k 8 24 0x2cc48c5e494a6e2541e4a11c42a95d093a869e830a93a3e43c91a96172b489490e564474578c627a85814c6109f13c7f11d1422549e95d13d42c3f88726a48cc094b4ac468244296a192b2c69ea525346a9232da4d8908a12daa88a313d216234a69352a20b4b685925c142b088591d07f24e2cc3189114a28443a7a28cb90972f49a8b093611b0fe55c948774f4a68952421e41665c8a31368f89a0ba4747111aa0840847cad4a426cd52422a2354b6a3a16126c5999628c5844692e10235494a4e0f25b46a98d27a4fca7a8609b22452a9a2be0aeb692726a50d41057a4e4848e96f2e531))
(br 76
(br 74
(k 5 16 0x584214939432729e8a323e0de3f8a29365445286d1425b43c88d)
(br 140
(k 8 24 0x17cae93d4dcb682fa821dc5049b16628c1d4a529e2c24189106d01423c668851222941e93d0ba1b45ea3617a2cca78cd09228c590834a41b4810551790aa2f9a93025b41e9752c253ca087710a10405c750d610a41891194b582cc6508646c2bc8f0a22144b8234890891b48f92727217473057a8a1b8368b316426e6697a0972bc6b089484284a512b2424a49314511e4a4a191b1fc1948109eaa6234a0946658578479370be28c3991215e4f87f16d334488512ca164528930a42bc4ad45048a7aa987f2ca24c3356d2420ca5197d02e8661dcb28850feae89f08a284b9)
(k 7 26 0x9e818c831852568596d0fe5c866ad227a2089b01a99a4f44b912045284591410b942c508552da3288591b5640ca2e88353428466a6a26e3682b24dc6a941172574129420dc9488306d3350b0b95a49a93f27657c26ea2a4e28d390a1a7a2f48f9b52da918ab90f27225c4189b10f4dc2c8b32da29426ca326a2f43687a246a88508bc97a9088d)))
(br 81
(k 1 0 0x0)
(br 89
(k 1 0 0x0)
(br 55
(br 145
(k 1 0 0x0)
(br 65
(k 5 23 0x13e2e43496129a21ca78410721643689b1aa1743a8910ca20413c8925233c33895)
(br 174
(k 7 19 0xa1464284b913e26c7f0af1aa1d44087911e1c44f89514150c5b2a22242565ca52172465690b28894649ea72256ab8b197b13e42ca18532a2224949531369b88c8a0a7a454479a12e25e43a881112544a6969119584ab8a1a6e4a449)
(k 8 21 0x163286534ab8958a992650ccb0ae354948810cb2344882b5431c407332d4f1aa4d8498be1212849c94d26a17c2996b22a474a8856a164a42c2484cb0931b4a196912259cc88714648f131254464092a78654ac3a9721612728c91d1aa214a689527c17210c3d88d17aa08a98ad1721d43d88d0ca46c409962822b45309b21d1f09093625cab86b14112e3185092a1ec1cc9f17210c2f45ca869b8498a696b2e41182e44291f24c5312918c47d3d27210b2e5190a1926b684990b1aa39839a6e2324dc8e8909731cc4754b1724ec8f90f32c1cc2046312614c4b89b0ba5649c8490d22444f51919a1365e83889523451464c7317218ca15042c63990f0d61dc498912ae3549b93d0a11a4b49291ecaf))))
(k 7 20 0xee4988311e4ac6590f0c621cb90988479722868c99a2322895d1571a49c95136a194a10cd12643cab9312724a45c8668f25283c87a07f2e48101e49f2e45d0959724c49504d9421311351923a2324ac1e929102498284b92543985c90612a2ea7a13612b32ccf8832720fea18d50525087921e55c4a869234564a295723e4e4bd)))))))
(br 92
(br 140
(k 8 31 0x1270ac9654dc5394512953cbb851a7a116938ae9062ca9ca862721a4b291d4ac4542948a9714e50b0518e259830ca348c1f44594213e264598a5142574b51395041932645589f0b35dc9b86f0ee4e445a7a61440848a2a102b08612420ea1f4710651342448a9852d259c3b9712c22244595d5b45a84897a06f2244f8a729e1a45a8850c25685051f13227c568ab0c2484a507d13228ca119a18629228c9f48d1b02151b28c668990cd4e4b490b23a2365e85094a24c578ad246478b293933a4fc3388f19a5b48e93724615a5a94123e98842d6915e2ac5084748b0c224c2f5432942847f055a3a598bd9690794c43f9862964289c898a3e4ac9b9462ca2ca98a4214a23e618af454cb)
(br 133
(k 6 18 0x5993715e57c3f85f22a23c3788b1861392528a94e196a689f0cb0662529b89f2861fc4786f1422449905aa5650c5292906f454ad13909c9329599327a14c5997f11e9191b)
(br 147
(k 8 25 0x11506aa861fca796316a22aada6225251c9f97f282908a194a2c24a4b315b26252d4d015cc332c47cbc8555349695d121504ac87f1314a46a93f30aa98485611aa4fcbf8ad8b32da52c3794730aa19321614c4a1a7a14a454c49a11424b4aa93f29a4f4a0a761961434c5151422649d8a62422bc485930de6244c9a729647c484ad4ac1455852129a27ca593d0fe47d1d0598a527e13a9894d4844c45b0631e42a8d519a1fc9ea723261aabfa460cb4848e8b3090a6e61890ab24fc9183fa2a4b4ae84ad39504584d5141244bf93d21450c2cd1f5ac2d51b)
(k 8 29 0xb32760a5a9e388470aa6c4459672e2644c59852924dc5196328a33428230cbf8af11e1bc458d526e4285046351f4ec9596d454294991771865985296a15b22a64ca68e2b194514d1aa514aa9290de5a4958429666154f14d1aa9fa42a1850d2148c4fd5914143c8e8504cd14614e30d4306f14c50c9f8aa23e9483551f53c27630a1e52c9588f08a9165691d0a348c52cc08a32d53102152116f20cb2894aaa0feb09452922ee2386f1295a51f26e1846691529648d1b13115f47c91a7a14625629c4c5372fa334b595d0a1264a7a864f41c51b23a9c86a8a094f16a4a4349572769896b2c651c9f9390484a69aa538951324fc508a50fe1e42de529961165a844a7233432d3113911513f1f53714227e2c85d29e1fcbb91b11e47c5a94d28c33447c992cc53c1dcc31221848d8951321fc478af1151bc9e8a127e42842a46282aea8647463))))
(br 74
(k 1 0 0x0)
(br 166
(k 1 0 0x0)
(br 72
(k 6 22 0x2aa2bcd51165a49191514a55c4f8a71562cc9e8cf2824a41325e88910a1665686790e23c458ab13e16666850a4620c554d522a5a45392946c294539861aa988a3)
(br 97
(k 3 6 0x5443292112e1c425c73)
(br 140
(br 85
(k 5 20 0x4c86597b0de4e4a48cf0fa6691512e224b488b08d2d4408a98599325685997a28c9f923)
(br 76
(k 7 30 0x25c19614a5089f515612921444d4710896445146127a604a09510cb2369485e8a50ca27c29ca128290857890a725744f9492824f49491b6141bc6688d0f28f8370cb1121bc4906d49c50d3710a1392f53f09b95e29c4283c892504528932521d4b31210cb284578410a72943887d13e3f88302943197a408ad1362cc9f96a27a51850caf89c8fe5e9652da4fc8f9490bd574ba89f10628d23)
(k 8 36 0xc2812722ca299e5dcbd2964f49c8650ea1fd4323a2a69888d0a52b43088732c1ec9f0ad33413932c9397f27aa19750e21b446cad2624dc970ad06592e5a89f58c32c9311d20c29e4dc3091f0a6484cb13627c7314312b0a515a4dd431311cc2355332c33c5a8a657856a464fc2a2485431062942b4bd1f432c4385f0ee27c468751265044187f19a25c112938971063351b0e64e4b30a511633c2ee6146306e8d93f15a14c4992323c4e42f48119a11a1d44f881194498af26223c4193f29c29446c3296642827a4e4a192e474468490ae23c598af33ca3)))
(k 8 31 0x1aa60429e6a83db2a61409d35a1f48d8d2604b55e4459411025b4b087925c27d1f11229c2495514a1cc5588f1324e42ca5543c8ab0e648c309aa5b4ab895a3626c6d5352a21c48f848d5527429c7f14f2b42869b9165e84c44b9aa584b68a72821cc8f95514a23c598892bc4283544c8892d4a3025d4361423e23ebc94f28e6249d9392b24746788f21e68d612aa5255b18546c5249c8cf504858a98b312e1fc5185ea8623c2acaf07f6342d49d16d33c50c6f13b2b6538ada8229e56c679851aaaaa560ad3549a9950f6224598a50ad0574b4b51814745596d4c4cb)))))))))
(br 138
(br 112
(k 1 0 0x0)
(br 96
(br 135
(k 8 28 0x17f26e09b4ed410fa2344c52f0ab9862f4bcaa22626296d1654645658b0bd2764657317f23c2a4d50a0a769e82e5191265c44a8c523a28cb6ad61574a567094a62a489e94925ead88c9492c21bc94a42186a6865cc316b4646294d2c223d3516329a584b589303730d871292b22543288d23a5c4af95729a5244dd4127a4846aa163162621969790b2ce4f4bb96d52c42cb90833549b858d2f56c32d3f1412622b4a689b1264fcac94923451a4a1715842e5372f6224a48a6a422cc9a9252328f84d84d8529724d5412b22b4b68c51125cc4692148c5b4ac8554bd4652b)
(br 140
(k 7 24 0x6797a9185e83e92e5ec2948f13e27a5c8af23e3f8528834bc27a3f8ad0fa0fa20ca52044dc5e88127a2b49585ea4a9082947d12627c378b30ea2366192915e2b4328494d44a40e65992e27c528b91065b43a92224a12e528650ae27c47cc3196504579460e60a915a574bd2625b44188523e8d86510224c5783e94a167525591410c346ccb27223617a194c315e8586791b2ee564a30a0a6e9283e9251262bc8f0a35bc8d)
(k 8 24 0x2f29882da4a2bc428bd242112a484298a0b35053d1494e45686a84f44a8b99521369282c85ea096d4dcc484288d564544771411aa15e4aa72242448929554a44ec948bd12920d970c32b42769e972918146929361dcb99211122e4568a602f53d0578a517aaba6ea08ad2522242b4c30852e5232d63084b8315412f22b448d290cb4944a55710a2bc4a4610971bc16cb917a9b89482e5411a44916d27a1dc370fe5655d08308316c9b861a625ac9ca960ae95520d9914108d30c8e8a0a929b9a712562c48a3e05ea4a2bcb791b262244a596b25d2b)))
(br 70
(k 7 30 0x30cad04d56908f1fc52a321345588c97315e4ec8e94d15a48c6509ba32878a8a5655ca90cf1c430c10a294a68b25491d1e423c518fa0a71863353521648c09b8ca8c95f23e5442c8a52a43e93b1021e4ac8cf19a4ad2f17a624ab8214568a52921644387d30c9d8ab11933cc28772562826684b97a6243da36534389222545049a98a23232c5e93b246474a687118a43c669120e24e8d5)
(br 92
(br 85
(k 7 21 0x66a622f54116127a928a08e60bd1bc92996224a916611e91854a5625a3e8b10691121d49192b2525e4ae8b11025189290a2b44c49192f15a4acae9252f69385e53748426e9494e1292bc4888b26232c5689194a4841b4b488521e2948d891881574214a70852b498921123236488b99169789f840a4a504a31234e519)
(k 8 28 0x25e14a2444184bcbd214569832be0ea5182f561146544ba8a515d4c42f4418e29489788515a2445ea4604394e24c5189f0ea3c92d15e92829cbd15228c214a52821c45793d0fa4084085497a1fc57894996378418cb195191252c44b4d5129534354668196548834a4438810c32166a894a7631432c7f1bc2a4951192944c48f9372b64ac8587314a388528bd23c2b48510b484071294cb274588949252cc21c6a94624a55c4892b2b657c4952110221c9b8b10c33545193b23e12532d3108c90b4a44391e13130c408a51624ecad1e41aa42c9323e4dc408b111921452d4127632caf0c315e296a0895b02524bb8a318a56c4597325a5b49e93b26e2a28fa9a2924ac9793d28247d2343c13b1965d4a8a621f43543f8de2f49194d43c545292d649c858a725646d1d08f05194a205190a3354505790832245048b08329c30cad0a35ac9e897a564c539))
(br 68
(k 6 19 0x23a47cb130c4893d0fa2bc4e88f15a0794648d94323a4ec9e91f0b61622168c8b327a475372725e83c8b10ca4f4d504a4cb2362cc9e8912a4428810e21ec519061662c4cd028a326286188321e9188c95612330d21)
(br 145
(k 6 24 0xbd464428af13a2829c95729a4bc6a8cd12a4ac08f1862b4b121e1e4599950693343a8569022ac2b4af09b2f44ec7d163465292ee5b5250bd31411e2ad192449091f)
(k 8 26 0x18606186532d0f0612ac8d87f14624432c8f06195a6a8710569864081a4ad1221e4a194111623c5199e13a3343e87115a59a523144dc3f9290c21864886295649c43c3f892a525a46a91f5042ad3b04355cbd10b012451ac28ca5243cb68d52824c49da5a0fa33440823226c694a461a822324787118a2146a90614158c5692d24e4dd4d07d11930c4f4ab23e4ac6a93b12a4c4a514125224a9d94d1aa564ab96d2629c8418a71462823783e9860cb1753d29a1064283e9565449c8464bd2b4186569aa18662a6a25a5051d11b077136558559aa156518928a6146568668ab29c494930c51212ad2b0ab2cc2429b97a256314948bd1492b40ca2b498951494c18592ba254909262cc314852e64ec51a1e0a30f29b8930ee20c8d98621e3149c85310a2b42b4ab25e49495a5a47cb1)))))))
(br 133
(br 140
(br 96
(br 101
(br 187
(k 7 18 0x2841993225c3785716a16a4bc99a3617a4d4c30a917a50cac95f3722e45641c84d234651352362e45108d9394d4c9847aba335891592a6524958b927a4e46185131214220d351cc25c4186d11a314ac86f2a66249e8ad2042941325e88d19a2b4628b54d4af9530a22e5950a295f30c2f4a511e024ca8cf0a256421c615f40cd1b55932a2869aa4a11e19e928caad64e45288117a2d51d)
(br 194
(k 8 32 0x5a85091a23c368108c257c28499242b68410bd0d4235450ca2246289b91b2a617aa29432c6268510bd2042059d1452c2151234b0b222255d0b0acac4875145174ba8169654f454ca19410878ba6bd6b2c2948b695f4942943a95d0c22a44088d18a22494afa2825c84c8bd27a5f43a9631522e45299a0c6a36604a8a822243689b8823061d54514a4f45fd5309932a5c84cac211abe84c94523614c5993d0ae2e4cd252ac81bc33caf1360dc598a54dcb48531951fc5e8c325243d1d)
(k 8 28 0x48461c4855f15d5bc57d6d046a56878a89334759326a514418948ac85083d4d4488812524c8a50932e41bd1d09e9522e8368b921e1e46504994217a4c9660732861443592b2ba2244885d26440929129194af054a6a5942bc5489b5644d4bd1662948d0af0732ccb28c51362841e8710762048e8a525c5ac9485e8f20e25286f2ca23451c9b2b22e4c35a42cc308a3b26106a996f25e2ba46c9096f50c5bcb92d417928e1cd6f5b4224bd15a2a20ecb51864cc4e45692614aba85ea7a14a548c685514427a5e84994ac485e93d1044cc378c327a6557d0a8ada5f42aa4a16f294810a533411e9e9722a64cc9aa5216553cb59290973362d687a562de9b8499862d49289ca6646d450599514dc998ce16d11a2d4a499d3029283988d5942086691257c2bc379830ca1e44394918624c4498d2825c852a8a19a6288127a2b44f5295642942e9611025144b94721e186126299532f45c92910f20c604b5475a1)))
(br 94
(k 8 30 0x11b504970398751121fca98630523e8a915d50c508a196aa4853049264438a4986194186949532ba514438be25e498b783ea5e2641488925215aa2977126194a19662ee4089b0530a2a8e5dc978be30c4096f4e428694859a3623cbb8e11c452416d46d411f45b49c94329e2984c86e2944bc651391c4618a496a29294a6a1395944c8c31a151428847a823842baa7a5212e5253514126a3284890212e194709416456111b0439422a41cc970b52bc7d12f19e2bc5296b264a189a94325e91850d1b14c5153905791e9982856527a194a097d21e2d49b10f08925c4d84d0d6504a19862c294a6e14226c1f4971862345990f1612bc5aa3a1412d44bc428af25c5448d0b51341fd1b0972a41ac4d99e03984d63c971d41cc2c8c30a6524429391521ac4d9260b22a23e87923c24c4cd292a25684a4e111a23c6691b152388584498a20a252d453462d44d46515a57463c4c88746cce80847d08a5e57d28525)
(br 87
(k 8 28 0x11d2e43693d2da4d49319e27c9c94726e2044d85b1251cc46865d4b2ee54c2cd0f141234a3859a6e3d8a507b0de318c39392f6484b296329654d230ad4cc514b09372e654c2d8709234e49490f0461323183726632a3e91e21e494585335fc0ea2648d15a1594dc651c215a948408ba1b4668a7a7a2825bd7f05b2e54308d04219e5154114a0fc5c88f099a4a1f4c99733125fcb289595950c0f4b280502eb08a526433d1d2841ec50d3724224a1f41d96d2dea283d92e54cc98aea661321f8a99020560fcb92d40da948cd1634f424cb915a266b687307323c4a44c99e4e44dca516d27a11e5c9c232a2e45a86504a0e42184d112132a08ad122664d397d0ae33ca10879324689b88f1724a470ade08f2664c9234d52f)
(br 80
(k 8 24 0x14a23c832e65043292e3345686d0a62349980995cc388e6479810763343d84ca7a33c2187909a2949f026a8269c0ec9794a5ac27d430a5654b98468920ea39814c2899e4783eac22d821ccf152584b78732823349b87d11a318264730ca0991cc56a6e5cc3884d04333c418398a515c3f89726c1b49e97213e4989280b0c650c2652f32e09969d1b0f20ea5c96612533c9c85716624c14a4793e43ca796f14124a14ab0afe32ab58b58de12527c4d8b59660ea3784792e11eb9899afe12e5747b60c1cc7d08d12424a4f97226e5aa3a1660c6144598e6282b288912633c4b8398ea5f55f)
(k 7 24 0x27ca511a1444d9261cc378252379452ee499230f2294ad26e15a1365290e46c14a2154109e5a4c188d2a406f24c9b122314448b918c92827c4d9292a456a9204893e5c8cd2ba3065488d0fa3a8568619252562443d8593261b43e86f0812b4930fc2dab292526a1d44485c9263146695d11a27c990930910fa1b52907946c9a8ad11a15cb30ca33c24c5688f24a194a49452522423988d9664b8b5)))))
(br 112
(k 5 10 0x478af1724f4998b51232b421e48d454942bd390ad0bd23ca5)
(br 92
(k 8 30 0x2d20c5783084c90a6244f8932725284584288d89115252c5794356420c5a8a912224d2f2725989f07d5a4b89420fa3c848a521964f45d05299653cb485d31a5c4711295f42644288308a1449c97d0fe2a43c85d0e29285b41f4b32c2494990f253cbe9292c64e4a2a82334564be9390e23348913d20433432c948f22a41e4a515e5e85287f1222148789910632c928af2524785786d14a2d45389f2961e51d0a0875284594b52e21b4549ad0ba1c4ce9390a12948e8792525f4668bd48c23c196449492da1c423d1d5a4334a125a2146f04c96a2f4ad)
(br 84
(br 142
(k 6 13 0x205694dcbb84ba5615e2f433d331665085ea8e658c290a12e5289496a1515dca096727a52cb794928ec9923)
(br 187
(k 7 15 0x46c25c388cf0fa30c658b52f44d4398a10e23a88da4618648c85065031a3633c730cf23c5a8790972f423d5111b48c991610f25445788d16a644a517d1060b54bc9c92e11aac84c95a2149190213546ca48878af19a52cbd24654525)
(k 8 24 0x684335330aa88f0f20f23897a17a28ad223430ca510f2bc4cca198b2fa2bcb796124c46d750c3306928d0867ac2508d089493d24a2bca98e62d4ad0ad0cd27a23456996598a989150425d350c311b32c2444b44bcaf2864c96107f11a314268790b3504cb0ea678d78cb4d419a6584d61443c5a88d2824089e926175244629292a21f56908d2241264c94a18a4784b4cb2855909b296504c08b314a4d53909927a4a43a8a5102334a883f95e918ac83291a1f49688f15a2f46290a0911f41c4cb14920cbe8a70a516a4486591a27cb785eaa617a32cc509197a1e4ae88d0e21844393313e29c1188330a122448a523c2f4ad0bd1965084b84697a498b48bd2bc30c629612145a49491b33563)))
(br 76
(br 103
(k 7 25 0x712340cca108621c2788323619c3c8244928714a49e9212825941dca115d15a408388cb54c468508cb46c32c872d42d47f0508af2d48b0a131406510c6596a1e420ca50663149704496a28462a9227a9c88d90f2964cc9a9230be15e9789f1334945993906e1fc458832823988f0279290e60f42f96624a5787f1022844cc8b0af4e422c8f1252924dcb992311e4b97a15e0be0974bc3d95e398a514220ccd)
(br 145
(k 6 16 0x12529215a5086184095e5e85096a15e3285e98a16a3145dcbd15e978508af1221d43087f0af294ac9290f25fc4f87110626c8f)
(br 102
(k 5 21 0x32c1535c4bd0fa5646052f5a41b9250f21d4948612362444f883282314538a5)
(k 8 28 0x46c25e4094511b25e9e88da825644692d614928a09712c24e4c988519428a5eada0d6398564730bd46c9c94b12630cad29e3141961025e93925c32c9794a0f22f440951112568ac97514a20ca89212c2a98594bd14f2ca658408fe1bd1b04094e6282b5596241021fc52cb52ca8d8a7892b8825c1f47f25e1c4bd09e1bc2cc62ab230c4289b1252a6578b290220c735dc0ca5e86f2525644f8c51029b814e2569296d0e217a6595314a4b87929608d772b220c299331265049489b13e4784e4b089b2f42854b0e25bcc697524a28aae8652da4b446824a5e9023e99509b97ab883a8634d429c2b0144a192e5e89b0fa1bc3c88d13e4785e89226a4dcba96d14e20ca484928a0af4d43f89332c890cb5642d42e25e8b521e4b98a03d2f4389512ee514ac84894a4e4909652cc2721fcc99513125b4b09751354bc8d86b2424945987925c388910974a44d8c30de20cac89f1cd69))))
(k 8 32 0xad0308cf0b61b51b2e620ca79330de26ccd12622c1cc1251ec5997a8d8830c21bc3892e29c22c29c7b31429c7505e8ad22c8108d97a29c1775cc2f97aa187b24a17aa595313e43c398ad0a798a33c4490f1614bcb79370e61c45695325c498831430da9186f2b22443088d23c33c3e96107e1bc5395f2821d44095e04b97a29c979231064dc7b2b213c308c514a5a81664b89b2c624c1a8892f4978830ae54c9b96f09b12429d610598e25283892214a494af1252b449443a662340a72045992e9c81648d94e66840937236244ac85a8ea2344185b14c2bc8f0571123982d4a511e308388cd15a379960a50fe224cd2be23c398810a52b46290a125112514cd13e1e46788114a1f44588f18a0765a85ea465bd1d))))))
(br 146
(br 112
(k 7 15 0x4298a0ca589390fe1425a8ab95224c4785497a52412a919722462845a8b113217a999611265344b95e2464cc47a5209b58426cbd1372465789724252450c504a897a282a4a52136252579270f20ec9088d12e5a85e89495e20cc28792c22b89093317a398478990ad24c3697214124c9f0ad056c612bd5711a2f43c941514c1)
(br 144
(k 7 22 0x46c33c5995f2f4398c10fa18242a822b4b08d505154312630c8db022152d29a0bd01ec6927aa196d0e2514b52845689905b3269682865aa9e27d1b0d524c2365144297a1f4a69590ea1c44f8af2cc4b4c30c7a36608adac24b83f8990fa21c6089f12622c4e95511e2d4568d517a5349c97209d142c996d30653c29e6ab02126256c99726dc2b6c09492aea285c98320c2e4c30418972cc678c32c68da1e0cf5044c85e98235527)
(br 150
(k 2 3 0x2bc6a8b3)
(br 148
(br 135
(k 8 27 0x2646183b9362b445833c991362544985895a4b849ac215a6685885692e2cc3895e0bd2645790209712a588830af1ecd50b192e4785056119e266a8881039a5630c4191b29e17c9a93358ccb05ea460e62643c9665c864c918712f49989335a674a888312a2cca691d0bd07f2cc2f49b0b124c4309732659c9b8412666585e99a15f58d7903ea92ac856895136ab89594b07d4f48e8ad12a166a788f6bc2f4a90750a92646a8711622b42dac21362fa53cad12a2646a8a4962ca81ec9b12a2642c69192e2cc9b84da9612a9988f2bc24c418ad0da21c3c8b30ca2d430d4b0b613c1bc8f2e4c1)
(k 7 26 0x15e58c3b84b9372c4d7a465049596b0bd59cbf92f29e1b407f2564bac6474b597f2b253c97b1e2e42a55726632c13a5141684927a544a493209e0e24b93725e12ea78a70bd2a4309592e2514d5099254408ad0fa0a5932918d511629cb90a92cc204308cf32c1231f446c292ae218348c614c9994d23a0fa618a58972cc368219621e40a49910220c25c4c9350ea6589f03493e5681f4812542b42bd4b10e5c9825a893))
(br 170
(k 1 1 0x12b)
(br 94
(k 7 29 0x95a721842996927a24c3c8650d18ca1c57918621c25c0f632b46598354a121e4dc9993d0da21c399361ac1b84b90a12e4082a45092e2047d141065514af1232b42844b90f0521044784d0e21fc2b8930fa29e3c88115a26e1c97d15246c54569139524194d52341a4194991365a8b913a1d4628a18a192e6c421467047982c28479aa0d4354a90d5134208530e21dc6284695a272a49612a2274498a114e2d4b1)
(k 8 32 0xc289b91d0a6314a493d0de584a794b13a21c418a4abe1572c44395f5044589f14e5089307f32c56811a4754f30a4ad0f14548c4753d0564af48ca58b94e45149315a2a207f264334c68931961643ca8a314268194cd55c4dc2294b13634a821f41f4b91371b4ce95d27a0b353c9993d25654491945474569422362cc5498d05793d1a49189c9364ac2858d28a8e95f5f42a42a466932a680e630a8214d5053d5842e28e897136514a688d2d410a2bc9192b0af514b0a822d45696223a27cd398b29a0c55049e98324659cac8b126650d1b2be26c5696128aa4855c55cb4a6e2ae43c58a36a0891aa22365a8ad4d423426c6187f25c418790584cb15ea09370924cca90af27c5c84f8990f25a8469262b4810ea2661843f8b1354c1)))))))
(br 154
(k 6 31 0x8f0c630c5aa6e33c2b9450e62c4529810ca608b49812ae659712caa0891296534978d52aa264448ad2864b494939)
(br 144
(k 8 28 0xbc94d2f43c9572d24e4214c35544c82f65684294aaa9692b61e441856932194b90b92d42f4628b5272a4861a7a2de4e45b4b29725248e8a497a1f42b432a5e314c112f0abada5ccbb94718a53cb1b0247429d4d12930454c94b4a12e43d791412869e850aaa6ac4bca28086b2ada624bca8219628470aaa0c24bcad23ab78284a78a71963044992e4f4879aa16f304438c514a2cc4d8a09422c6a78971632745684e8b61326a8a7214695330658a115a5dd2f2a656cc39751aa29aa7979266398a0a4e17217c5389718a17a264998d528433d3d1129ca5616353d610991332862d4ad2f228456c5c94d32c43cd509597239842ac220c15a19e50a5630c971432ae9e856a529691b)
(k 8 24 0x4d85ca5656c4181cc91a5627ca594f16630c5f529524234bd145256564428c3152292948b314a3145ca7a246584a78c30fa4b84f8f22924f4b513343c2e4cb304304305612921944089d2de2c4879232849691b1aa0b943c998b51570b5246a494d0cf254529850e121426ccb0cb13d4e44292e0c34f5611491e42248d047a8225c4cc9b0632bc59a1e1332524484496a294bd3042d45c88511abc85ca5a18230c2e561246604579aa0e62e4538b518610648c538c32da2149c9122cc999620e12c44e4a919e2345a89d11625c618a725a2f4c5042865a1e2944f557304ae93311629c5a9650c12f496a3619613627a4e469062ada4787908a2e4b0833d41294c12f21826a881067a7226c5497a0bd0fa234b58893045994521e674b08851aa22c53a921d4588e128537)))))
(br 135
(br 140
(br 151
(br 112
(k 5 13 0x5e8b997254cd193512d30c5294110614220d4b0ab4cc2be908c12bc2bd31)
(br 96
(k 7 19 0xcb17a24ca48b330c24c5992512e1f45ca5225254c651532bc594990b194b4a4c496f14a5cca99654ac4dc5ca820ce25c4194111a51857099151494519732a6478b78a5a6e54ccb95f1869a93d16d2c6256ac85ea825cc4a55304b97aaa84191e2c69e8cf46c2b2b993d14246ca9849aca2e64785094652533)
(br 92
(k 7 22 0x5485d22452c2b45e91657cb18b1a661dc959964944c8a5a7e0930f4a30992142a49f885146478a993128432c4c8da16a4c4369332ac0bea9a5a0f22ac1e4bd23a23c474831514b462c41a7a1965094a0932562ad6913223c4291d24a284a08b51465784187d0ea4b49891d05b0aa508238e6554214790e24a416a529122524884c97a334214a915d10a5184c9262bcb3)
(br 80
(k 7 19 0x11e15a5592b102b08acaba0ab264468a94945e8928a362c1cc559664f44cd410b19962b56f0cf1025a84dcb788327ab18a3314505310bd1265bc518a59668e89e96534247433d331063145189b96a17ac2aa62e22f42cd41266294418d0aa62665685ead662c2e6658bb9412cd810cb14125cb4ac607b33c23ca5132668a08bd3145049e9654c51b)
(br 76
(k 8 24 0x4b84b8184358e654996214578bd054966678244ad1ec54cb18b30e2498b190212e4846f0ad22c5048309328c2bc5e8792942bc5e99a1964789593f19a1666788525a2bcab0ad12133c35eac99620c9b8712d44dc8d8b50ea334558388b099e4dc6112d26a52c579222b2245650ad48419e9996326ea08504a915a4845ab260e2224b18c3086504598630f224c9f97a2664fc5491e1962cc5a8c319e1c45e859a6e52ada27a62cb996f26e628ae8b2ac2524a88228810e22d49e95117a9f95f10652cc58a598615d4f4b095f2e2544a596f58c4ad211335cd77)
(k 7 25 0x12e5e9252c21d4af8712664a45185693f12e20cc30832d423ca509297a5585599a10a2b4b326223a2045e8af2360c29699e2d2544c79770c54c4468a50d626e4188515e23a2c24c4d895f2aa2b448a52388a309492e599352de26655899894ac24d56308550458c8f044aba2c694875122564a496d11a334568bb97a0bd22d731734cd1b05f18b25c5dd5919e5f49a97128292807d630a32d458cb32e6958569334f4cb))))))
(br 141
(k 8 29 0x1c4c78b289698612220d530ae12238ad22b253d4912d23e3343bac225a2c654b0a0b332c47a821863d830ca91531664b8328892d43884c9722b45288f09728c999822e65bcb595325a0d22f54924a3043899e18312b27a2e9965cc53d652661b46096719a1ed3114b08317130c5e9592de68d7727a6c4518bbaa6132a292d2922eeb58a582f4a11325c57758c5c4610b88995dd9114b32e2ca9597950429619d7710a184a992d292d0832d775842cc3346594a998284a998b0e6294569462de598771332f4a58cb33c28c1845298632d1f08323e908a48cf12158ccd8b34dc4ac9b850a8230d3105e88f986a99670fa28a9b85984c942cd8a4ad669cd78c199b282525250a124a5946584ba56bb861a6216607607ace94914a4b8770c247c5696a2d232d3305086325ccf30535)
(br 146
(k 8 24 0x312948cd963152644609612d6544498b90bd26a24c9e88d30d4b1892bc5754918b5dc514ac9835f4524252608812f450a660b5a96b18aeab2c78525295c40650c12f529116618850ad16a3d8a315e2a45596d2ee28446abe1930b9152c797918ab192128a28ca89850810bd0973344092615ccc98528a3154b2b233c2ad772da28446a821863141d4c994918a5048310a2e432c4da661ec4ccaf15626e53c609661722cd7705988f52c558b508f2e4509772fa5153f0c11564cccf1468e852529049a525e93523a7092d)
(br 112
(k 3 6 0xa595327e5249992b)
(br 101
(k 8 30 0x5752904a575262a597d30e664c088eaba5ccb49211a1544aab0614b31e8e8cf37e564a496d2aa5949ba824ac594ad165264a293514b5bc9693f0aca6604e4dc94b4272caa8b4a8a2924b94106712e9f96f1454b46785a54529e33d3509929e2d4e18b694626e99a561a5304999872de5049588ea7ec9852c8f9372821ec4b85594a8e92d1972f24fcc5ab228a958cf6156b0c304baca18d595352ba2cac28c32da684c9ad60aea52b585eb1ea0ac62824c414f24d1d15a2c2ae99727e5bc95a965b4a292d27a2d69a98b09332e23c9e9355ec6149fac65cd9b13527a5745596511a5b4b1941316296a2abe18353cb195d34a144c79852925ec53c752a2554cb97f18633cb98334998a0af2644b685b0e222d351495fcbe89ab4a554a8899a5a53cc9973186b58a2a7e2668f8b91332a2a585590223ab895f27a62d77)
(k 7 19 0x4914a252998651722044cca485ca82544988811065144b9812de30a94a3a2a64a44096f10628c3d92b1b44ccb51291724ccad0b314f4a4478932f24cc4758314f4c41ecc1a8a2666692b02e51f15e2cd1d5044749999e2b49f95f2aaa58b684d99a2a694973266594c68812962e499))))))
(br 144
(br 112
(k 7 21 0x2a65349d9371495946955714d5f43146194f4b42b44f12f18a8e94512d28a989791490a326e1126188317219455a5e25eab89d936276a784da56b78448969462b22e4ad2da1ec8e8a52f2c085c94918228a6297926414a25cc150458c95a4a1534bc92a6a2c62a6978c31844ac524398614bd29)
(k 8 20 0x18a5a8ad935494ac92912f2244957914f26a48c4e91d1665454112525657ca88fe0fe4c4d515b1414d421462898a362629a8934ecc982d51b2e664c6aa3e1aaaf89d8992b46552f16d1574d462a4a26ea984bcb7a8254c8d9872ae354a79791125652b0d5282544c9a46508214890792b49298613b4c44c4474cb314a9862a3e5644754125207f4c55f1814945bc6a8b32fa56494a562922b5232e44d4c989713b584b987323a2cc6194d25248c9b12b27654c8d811e9ba6a0f21d92b10211e5e5510b526c6a92e276c385449730c4d4d99832e63149593b47c11e25e9592ec98544710973144d835465264474b90c364c8513b1aa5148d8b92523f8a495949448c9e91f57cc1))
(br 146
(br 112
(k 7 18 0x518c1019493584c313612e628b5129256348ad13128424c7715128211ec28478930e62a445a52136ce9490b955c3051d0ee0be3052b25e56cbd04998215a9887326e17ab19a30da25cad93525e2d4af2661934fc2b461a5e4cd2d)
(br 148
(br 84
(k 8 31 0xe2196618af0cb2c2a0861aae126588a5a3e262dd857ccb14623c3e9496149e86086592e48c8f93d354524aba5e4dc196a59352c22ae478a362c2bc65ad619647cb5a3618916621caa99d23e282b48af9862c48da965f4609952e25344793f26a6fc5748f96733a2c4b894d1824d49f8872fecd8a304b93552d6b2aea7820589015d8960cafa9e2c5330d50cb1021726a8cf3224f458b12958588678e22b42b52318224c5c8c32f42c4ca8bd35e2e45693d10234ab09491614bcc7ab22d2644d686a96a6742b54d26648c4bc4b95e256ab8d7a3e20c554ab16201e5e8b1a82a88093624cb18f60caca961265794926e4bc9988dad61e403cbd2ae1951d)
(k 8 27 0xaf12630c9883f94925c8d8b32a212e4784792a12e568a30bd14b09a8d224c5794109e4b8fa1b4589310bd1c426c4d14d5445251d0aa9621fc950c312623c4b83689716628cb125e5698216a2c4aa85105e8ca2646a92ec986189194b30222c47883544b911b15a28c1fc990b91c4b09410510b92bd5119622c7303046f4d43e8951722643f99a16a2a25c8cf1965f49e91d0712f4668588972b416aa88fac4826c669622744c9561821365e95d312162a8851066a6a53caea922a25aa6614147cac866d4b55c6a8cb09b24cc189997a3c86689715113628c6184992e6085197217a478544b926426ccb2364cc81))
(k 8 28 0x4f4978518ee14c8d88d96627ab18bb8a30af52d350b32c64d82ee8d9614d44dd6927e25ea894b28a24c6a8b929a64c24d8f4ac134af87f2a24d4c317b14623a6a9372368f89a84085497a9e8b90b95442986aa562a2a289b23e2569f858d1b31426d5748c4740772e4cb897474668cf2c62cccc94556c5056d186306298588ca2c2af83b83b88f2e454a4625a27e5ca660a105197262a3a8d88d9492c29a86291a14623c3c95b2a23d823d1d2c2658524b126a5644696d10e0a25495a0f615aa293615215218634a9625ead9590cb2e426c931513541dcb10a32965783094b47cbc88da925142b24b91f15e2e24da4608d2a45895f19a534ac86515a5253330531)))
(br 80
(k 7 24 0x5c8c24cc6289b0418b31265042cd333041ccab11a2ae4d8cf0ab3142a45a94610ebc851951574354628791725a4a89622ba3552f0d518233c7b4c44cc7d0b91aa0fa5189b47c26cb0ad604d3548d8c522c2662ad31081152b088511a5d4c59451aa4bcb58578930a62cc4693547c2bab092d2b269c3e98b126514a48535444d865112658e1)
(br 112
(k 6 21 0x112618ab14b2ae5843b84dade25c279412da28c234a9141214c10a327425c9496a1462e4558b51f4328304af16223c28c7715626cb6865254304bd2f208528cc5)
(br 62
(k 5 15 0xc4826d371690c506f4f42944d90662494a8254889161544c10c52344f55926a2a26a92f)
(br 152
(k 8 35 0x12f0a91332b62ac9186d0ee204c88c8969224d509350409a45a361065984999a35a438b108328c116224a90e21844391f2922bc1096a2742766aa7e5c98107f1561946692f23c2244792e1723c8478aa23e544630b92a224cd49b92da27ab4865a361dc5a4650a0972478a30a95244085891225c2e52f3222d42a8630f24a8449330fe20c3c88b2de274438cf24625c348998cb16222c61a36628ab91f15e24c618a925e52459a6a2ea4686a8f626c1122044cca7a6e548408c24fc6a8a7a6a644ad8b508126c1625a57b312354b693d50446c54a920c33549f9495442bc5aab21624cc978a329a15225c6f23c2bc6194116a5c86585a92e28cc53042d2c184a96a1ecab823c4f4504ab1862d23c92f2a220cb96242089b19d0f24486596a16a4a95219529)
(k 6 18 0x1e454432d490834f43d8a30f22d5292f62522525492a2c46286511a2664a4314b683a14cb986505ec998972ea55cd28b3504c126c44a6e5649a92f))))))))
(k 8 24 0x4f434a979431025188d0da1ecc78ad12f0852e4a292b24e968a512609f28c4987f12e25e62aca2465785584995e1725944590a172b094512e5e862a3a1161ec4cd2f24e17a9f89718620ca49234a42045c8978972b4578bd2d42e429c1ecaf13e2ac5185194a20c4fd234bc2e545097aca9c89923c0b9215230da27ec78ad1236044988b15e52c3149792e5844bc7b13f4a4315270919726185ca5a92822c509654bc3a8832ba17c3c8890ad2caa187f14a2d44b93d11a1dc3d92d4c428c9c9532864a44192725e23a214b912125ea489996a1265688e85b0734bca095d0a623416c6d292272d282f2d62c69389792950c4a497b1e4f44a57913d484af051a3a4bc99a4a2525253f1752924e49793f48c25e47458c731294ccb6838a4612e4bd532bc9f87d0af1254a4a994705925cad09729424cc32f4c1))))))
(br 101
(br 140
(br 136
(br 102
(br 96
(br 85
(k 7 22 0x1322629785d18a0a12bc479532342858910f14c13d1d08d0724bc3c8652f24a5250979425e85085b134264910512b421c2353345c0da628932a64d4829172da0c2988490650fe5f49faf22a425d2506d1bc4887906a2f423c4d0c51322a49887915e25c4984d1222e8478912cd41)
(k 8 34 0x9708d2a44391728a03910e28215caf22e4685112e4a84a8b211e1dc438f21868d84388312a0e48d93224c14c910c51252f64d4a195f5e48788d92625c3f8910c518c0be308570a60ec2783508257cda8650420e4218591662bc24c451221e44b90551450d1704987225c4795d0fe5144886d6343145128428446c931345049b93324a45c4c8a92f42841cc2848f1ac8b8bd07f2a4a18630af30c2449308f1dc244514990ea418478c31060d69b8821422682848f0a618caf98322e1b42e8910a26281cca10a11846285d1261d4b3544342634338971221dc3c893234228bd0ba254a89371736f45493615e54c1324153726a47c3a91e2f423c930ee1424b89122e46c878a95bc25c4d8af0990a91945147b0722449526a9484146d14225c488c315d254ad))
(br 84
(k 7 19 0x15e2dc18a268628f645c8291e07f474ab0831563a823c7b5444cc4321615e4c4628ab4dc342998912b25d4a093511e3151b08311e22c5680c8a99634c48596e4dc5390515e2ad2913112f4a4859432a213262854c731fc314ab10f23c9703487b1fc30c9311a62c41846922284415370830a14dc9a8922668d83aa1e0490ca114a1a52928de91e2a2a08c503164a96e16e3a85d184628972acb3)
(br 152
(k 7 25 0x6d03092f2ac9691a18a9a8558de1562a8164ab13429c8d96e0a23889695a1662b4268ba07b2b52911628a8b9050b315c0ab2346123c1cc998ea1422ac5692f2824a846c8d0a26181a979051134498730d66142b52d12a15cd08a28ea184828f257423caf)
(br 141
(k 5 14 0xbd21e23c3a8b72f218528a314a72cc21c5e8ad30cd08314bc92223c6108712e828a2aba18a4c929)
(br 80
(k 7 25 0x1841e41cc558468c226e8f90f1372bd7908a58423e35a8a5989b92e13f06e4dc348e61842a83b12a2ac3189b83987f1845590512e2f4b306d29d510ab05e8d62bd5112e1148f1370b313f25c5788b5443095a0a621c478630530c664c2894e1bc51493007a4792650c3709e10c8795f0fe1264b853136092438950bd244318832729f84b8d226e5585e4ab1844d0198ab11e22ca710609925c730ab1a4c5)
(k 8 25 0x468971832b425cab03096ea0855821c8d184568388de0fe4d8628ad25c1856d0a2a7e50d170a192e2349388315696847935062ade4b8511261ac8f96d286124991160ad21c4b45126e4d43786322e2642489b30c9104c8c324a47ca186511e26c590e21d4bd04896e30c194ab15a15c308f20a88c21b43f8770de5e48b8948ea25c459221666289f9362342dd252ba2b4950a88a58ea50c9b83a92a1bc42d290da08c1951f0ab23c9a92216619497097134234c308f1c45e825c31839132488491564d4928953141c4ad20a22ca708b92f1664cca192723a26c9b8bd2442b86509729c7b04792e2acaf))))))
(br 97
(br 141
(k 7 18 0x538b711f21c29c5f2b43f8d91922fa318224ad5b453d2d12d15a8786ca0a0ca2625392916a1dc144b70a92cc82aba15221c829291664dc6292e12f2cc5b9851771468f90f0fe2044b93208d13215cb309a1944386f0489125491f15a28c5397a08925c1dc5f0652649888309a254d489a937286be8448831bc2245902f90e5683f9312a4c1)
(br 148
(k 8 22 0x1450b524416e9885a8b72cc448a30b52a4608418ae0c22242f8572fa28d1f0c119c264af08129cad0288672b44c88943c0aa22c5495a2243d96324e116a29850af4c453aba0911162a8a7082164988710870612443f8a7204244890911a46f0650ae828244b70a929c9a86910e1fcc28b520a268b48b325c2a4d907f15249c518a713525c25da90ca1224c9252ba136244c10b314e2084b8c130a49cb186b2ba4d42c8aa09a1a317c458891945697f21e4958110f2162cd4508926e29dbb0591522cda10c126e17d0514b21e8f97a0b3254c9)
(br 155
(k 7 21 0x25a578a31063042d4ad0f206e4681e4994bc1ccbd0af2042b856cb5981272c294315a52d1f0c116a2b46f0a319c5482bc8d0f24fc5e8a32a21bc9888929c4b828c4ba5e24a9f81f8e6164358929661663144906f21c4583bb16316b6825c8d2bc194c10ad4c42bc571a9292282a996110622c608bd47c510a78830c517aa596b1464cc6091f1444c460bae2b43586743c4c447d8511656d05)
(br 162
(k 8 21 0x9509393f20c4b893a6652c4592521c2b4a5b0622e4cca304b91a5b8a78aa93f45c530c3a4e2aabfad62feb98aa93f1665ccb58a5aba336a9b1658c4cc64a1e316272a7a1611756c3068baee56452d272d630a5fc9faa60be9686295329e5a5bb2e643cb190b09f90e998ae92d50c25c54cc14c48111f29653c878538af324174b506290e53c9f90f2cca188f91762c6144489a1122cc6b1175b42cc48a5a10f314b48a314e2bc8f8c911207b3142f91a5b4990d94141dc5788b2aa4144395a0f25e8be92508d3641ad0f122146268ad30465)
(k 7 18 0x4c49fa2e2b60b62885f2161c52d2c65d49281ac634742b48707b18a5e835825c914fc990b8a62ae85e8ad0834c48915d3642a44c97916a304a088e8972aa5e4bd25a364b293130617a574b293925a1bc518ad21c25aa5a6613249ca782a5612f45446f2ee4d42a44ca3e132c188f89f97a518979b224e8286ca962b653d33056ae241452d271924cc4c95e39aa612e2824e424c93a6210299aa650c2a46321643c4c51709532457)))))
(br 87
(br 142
(k 7 20 0x8904dd6b06e1ac6bc8f12ab88ab26254853d3118c18c870891b4282654a112a174d388124a2d4989811a723cc10d925c16a494a08a71223653709723cb30c10a12ac0ed9529e36496a8a0a14dc398973262accf05a873304a30610e22340a121c8793125e52446b0a4486313333c458cd96a2a4c9)
(br 147
(k 7 23 0x116a186513647cbb8318a72be45c9297725e5b55b2c25742985dc214cc5ada33260398c6bb941266594282b5a6e4bcb30c962416646aaa5bc57c8287318228a5a9411054cc245a7132a983054328a54c16d330a93644c8b51451414dc3999318c810c105d15a598cdaba2c639856a660ca648c9afa948a08bc88d4cc8b8990c64b4ab)
(br 152
(k 7 20 0x15a108e653c969370ea02c2b52914e45c598c0a862ba998a1840a525a837040ac64b4948c628209ea78b52862868b85aa663245092d16318c5b46d12d28263c9c8a935a0ad54d4f2669b8ae16e43c29ca1075324949170a725c235431161929691e2a611e9994f25a2d4ab)
(k 8 22 0x5744dd2f11250452c6d13328cb790b3462b6b194313325aa99770488ba23481094a9668cc994326654c4898212d2cc4b55332626eb191711a4b819444a5254c33d992da2c6264968813024cca9a6e20a54c999170894a4c11295545384b8b31124895a2b614b2d29b9612a6b69432ba1522e92d05d4a48b91e2aa54c0dd3311e18c5bcaa90f28c5a91725a266679560a11291942b8a72b4478ae96f2524e48115b244c285d0ae8ad6642ba3086e11a3181dada29eb79552825441b44f2523325545d1226084a4b51430754e4ae8530ba244929822ba679b216b234319390574a1234448c5ada244c106d33c23555252648a189bade9689c91f0734cc6150f1335645a9290ad4dc368c2ada4b44896623e5748798525a15a122b7a6e3168bb0214226e4b50b282574478a7a1e5548b95325d45))))
(br 142
(br 77
(k 6 17 0x22c2660dcbd1462969f87b12e509310c225426e9996312652c8585080611a928950bd204d198203792243cc511647c558832dc234a588b1262dcd909729c1ec558c0a6e25cb5023ca115642c418b518217c3714e204a9)
(br 72
(k 8 23 0x11a24c4094e2c224e438b75044dccf0d90a9504ab18314e0c2558a326225c398558de2ca679922a66088f97a15347d93025cb98de514b0a9e61cc985096649ca089394154c1312a4a290f10e33ca4927182a788d17a2a6a0956a583288714e28a54cb32ca5e45b82e8c220429cc50e205a5085993747c4dd0b06b25cb507316b0a8aa69f84d11e548c10810c10a65598f0e2c98b4a8a1821dc67a4e1712a4389b21522dc950a29422a4c50cf0e65185093f0752a4a70ab17a6943284b10e0e6c98a7a6e58c56d27093514c913f2d5330c92a24b40512a48f4cc2e8830ee1fc3a81aca918c4684796e21cc9927302152b58930a15145386796a2048b)
(k 8 23 0x951330bd28c9f95b07352c4587f18a508a709516632860a4e2dc24e609561664945092e03aa6e4cca1182234b504998225c3690211f24c999370d62543984992e1fc29ca32244b4598b70fe27e5a97f29e12e40a160a3304194b516e0d25588119c2826083988f1ac5b98916a29c304469560c2328938d218249c810c142c205610ab2a6d1ab209714ea28a99560ce9b85aa660c12248f31e112678aea3e15622449ca72ca57438b0a6c823c599420c23f8711121b4648284c1112518498b32543256114e22c51)))
(br 147
(br 72
(br 150
(k 7 24 0x29c8114b4a4558bca3620cbd853aa60f64fd3707153f264cc9a932a624d89452de66caa96d1b233ca89791365954f13f4c416629ea98a117c2cc7b0b333c21c4687f24c18a4092e16ead80eaa99663283293625e5596a2864dcad95322c5e517)
(k 8 33 0x64855a8a3040d22cc358b52625842e9512de305652ee25ea98a71161ec2f8450a256824cad47c3f8b68b331a2ac9b91a0764bc9b8ab13222cd19792a653d1b1774fc234be81cd7d3149f89516a17454aea2620d24c4ab27e1828d88b0a2948268c51245c4a492918233c55824cb52b4a28948ab54c46c491161cc8baaa19e125430314b322e265451332ac5b44ba361322d43f982236514cf02f95a2e84389907e4cc678931562d42684515a3084b8ea4dc54d2911232852c9f90e16c514770fe22e4b89499e5b44595b0734dc5597a04694e22e4189915614554d3f182568bd04392618c168a90ea1ac5588b0ba29cc287f0822f43d96a5d43043694519426c5e92e10645c4c9a3282144328590d65d445cad91b2fa505551524dc558971166785a8c125481))
(k 8 24 0x2ba04528ab295a5ac575410932f48b86788d8458d25ecd787357cd196f2d64fc8faee1663d8399370ce2bad18811165bc8bab60ad8caa29311821b239898a5233c57d4f05316c2f456a6e0fe304ab4cc26e5988d87f14e68d774b42f45088926e5f4298142a297a4c8d90d22545ecad2620a6cc94117b0c2b68a796e17a6285a9412ac2d45094e0c52645e8a70f65bcbb8c94b417c3d916a986c8a116a057595371431fc4a4cdaba266b68aa97a26ea082a4692824dcab04c9822d4328ab10666ca089727e555451435bc50ca2933296bb9360338ca1cc6c8972c653c1945911f15c46d7f136438a9ade24ca18634732f652cb19434fc2cc4da6e23e408ab1524bc8d))
(br 83
(k 6 19 0xb52c646cbc9370f61d4648a128215226d6d14345c2493311e2363249f9372f218c56d171561ed2d0b518a2ac4a8891921ec468ad21c9c95d)
(k 8 26 0x13ca911e21c6c9630e21e45193716a16e369291561a42849b90f2662d45585a9b20a62e95a2242ba2543c8a116a5688f15660843c8f96f11e608a3116468b2873022aa62ca4cd3721e55450c5554f46c4cda308f1ec2a4b532a96854977634b189794f2a6a5856d2d45c604548b52c64fca5a5225a4dc8794b0da63cc29172c6a2852d9525a184c98a314556c8d9632a6b7864c8793315222c4695a284608c90711d42b4b531a25a4a44795328aa5b3a15a4dc605652c646c559290d25bcc28c0aa6bc8b2aea15635aa59292a62cc5a84928623c8da6a26e25a5a8a5a1e29e9795b11e27e4b49489345c972444dc47d5308b514319812aa4bc5149993945c4ccc95b432446c9994b0c6942608c92be16417ca90c91c42855d12a4148d0871741b2b6ac254d41)))))))
(br 130
(br 141
(br 102
(k 7 18 0x55825cc30ae2ac498498a61b43088f0ab264c10b314a29c892e212e53c1bc5ec85932608479332ac53811d332cca10a508f3043045582691e2b2c28c9af622c3389b8de10e61af230a3b8b71790b328497252a081c4b72a4142609a11161d44490b03a982a99721411b515)
(br 97
(k 7 24 0x3f93d2662c6514cfaee6bca585953315a4d4a498107f282b88acac229e9c8a0a8aaf8af97f16a2241f94b28a2b4165a12ba294c2a4e19f2cd8f02f93557d8b0b509a9822c99f16908c2385130a29e4d57731e3786085d3164a45153d18414114ec9a9e5a52126e0b22644a8a3112234b686f2e229e388a905c892224bd0c12b43096137e5f44583f96e14153d210a924e2f4a71272951f18723e58d15)
(k 8 28 0x42c599215144291f13d15ca52ca05956449ca12165cca18b3146a08529926742858d0975f428445010e4dc3b9665a86749c408b710a0812649715628c4797a0892d4531431265cc418950fe23c5189716e454b49161320a5514c68bd166608a31164685a852932568234a50a3264a70468608a5382a0a4e23c5197d1166c8a086c4b50c23645589949c9096915a45469030545132484cf88523e5a4a50992b4228ab1462cc298e61bc304a0a6616a5484c92114a14c5b88f13d22c4f46117722437814a4096d53cb286716ab485dcbd5142cc5a9593268585a852a7a168458b51342ee4495a1371029e9453521d456862d3d42c3b8331426089e93317ac28ac91f454b9)))
(br 181
(br 147
(k 8 29 0x1410a98c23f93d28a2dc5395b2aa45c0ce2d5330d2234e58a5366bf95670c31e3fabe28a1985a8ceabe63ceb99b34654c4b88e16c55495b0e3364cd7709994229cac94134657c619291665e4a998f61456d8b0ab15a4f56f15b30aa18ada6e33a56d152961374ccc292929668cb08e09452822eebc95514e68ce5afe2966185152b2cc4854f15a256c98c29773364dca5aa616a6349e9452eeb78999771acc58a097726ea18a998f45452c9b98d2c2604569a331653cc9abe57860953060aa66646147329e10e599431292dc8aa961412d46c95d2421fc8a9812a25fd612565dcad8908b30b94ac9995b2a2c382cd2929cb785e8b3043a9654cc1153454a183c91529cada6e8f82cc39a6e15e2953308652cbb9a30b565caa89315362c24c4548b0ca1fd431931661cca188b2b6a78cba2e07326e53cc11b21fc266b68ad1021cc6112e22c5e88904722e549a326ccf)
(br 142
(k 8 25 0x4ac23d333266141fd392d227245d9b12b09991e2d5772d228e8b93d25253ca98a2b3a30d730f615b4cca9b0e0cd1794cca991e336a792963c4e4a392e0a391e524cb9a332618d7729e58c6755325230c6b0cb98245c4ad4f2521ec3f8de08b1cca781da8a9b83348f2cc08a9994f0b0ae6498c32c65254b17d0504c14cc59b0a68ca88c2ae664ca489baa667ca29690b98a733a1ecbd95928a2cccba66bb89ca9e1422ee9998535e2dcc996928e5f429c8f12e524a7a5628a28a959692968b95e2a626e51d0b62c1824f4c08655535b4a7a960b319a214c090e9b98b2fa5dc5755b13761c26e94ac209352cb4a924ad1f)
(br 143
(k 5 27 0x9595303496505e224b688d30630d4f3861b46c99535e69ccc9612a6a59872b657499937133614bb915)
(br 102
(k 7 22 0x2c65043095b22a554538c31665cd0b2861790535bc498b938250caa8b314ea2860ad22e68b8c6aba0992bd154ac50c6f14f52ca88454a09551665ccaea5694853d454dc4dd7b0a9956674d78a8a8e52ccb95f17f514a18bb9595cc5a4c9a522e658c6f1892fe1eca394335e42ca599f2be644b886f45c2b2c29634dd33)
(k 8 26 0x2da2565e9390a15749085ea522869e94b14b4dc284b311726eaf8679372be5ccac9430862cca7ab619e45cad073282684a19514cc17750d452de54c5594b15d4cc53da12825b49088bb5e4a4364574c08b516ec68cf2924a4a99610a1117266bb9431322cc9495a28a6857d1335b42dd2115d5a4d7a5614124242da12724f4be95d11650c999534dc4ad9330a454af0acaba57ca398532650c9c8c92c25f4428b68da4a48a8949334f47f15122e2b4a90124be9825695d0c1514528b497a2dcad85c4529592f43a91e2da2f4a106087a5989e88b0bd4cc7f095933304b094137e2dcc98c6a422e9152e42b25c4b694b1292cc9c921614a8945149266b499322a2162bd7714556c4cd5314353cc3)))))
(br 176
(br 133
(k 7 22 0x334b90b7a8e29e5dd1726a2baa08a70cd1bc6855f1355a54515b19aa98c9a4219a1ccc31454dc15a5799e17a478a39632d24d4599931861b4b895f2a66bcc59415b451d15045d2b6749b856a42324be88f56456c598ada7230c515472f658ca9a3a1863348e94554436529)
(br 149
(k 8 26 0xa28a514133e4749c85ccb194250c98a8a2ee20ccf0a124c264b314528cbeaf214a3a83347b6d4b48cd85ea824746697d2d2c68cda4214248456aa624e4c45a8554a12bc5985795623d650cd4549485285099a4a4c48a315e2ac0dea295a4c42e8668da0922d51d2245a4474475532d4bb95b0f22943f85295d49c5b88511e28c5097d2722f4504cd2421462cc4c9415948a97214e0a7474af121294594b913945c17cb52522523a9920b51464c44c45b48753d1d2f2554a18b30a12b447c5994315a0f65095e15ea9826cb52aa1cd272fa0824c85151d132528a988f0cc53c28cb515e514be8a12de50c3b88f0fe264b907b33423aa594519a5b449c4a955172b28c9a5217a9c95d146a09820af49cd9)
(br 139
(k 6 23 0xc32f41c4648d90bd295430de1729886d2a263449d5b1ad17a908a5956262578a191e47c675350b9272ae849d6531aa08529693024848f98326a30c5cafa1514c4a3927126b6890ae62964e51d)
(k 8 26 0x2bcb90fe5a4be95f15a5dcb28a31862965055317b514a48c922a2645e9872ba29e5bcbd9491025152111d186524c188e94926a3354f272574a888e8675144757b16f159474bf9512fa4d56322a30a2da368ad95d4744c828a9e22a66890ab2a985ed4523a574aca829b89c94529656c8f97d131334b196f28e33cc597729ea185c96530a2eaa996f362214519790a5504ae94319a1fc4c8c29312fa334a19414dcac9154a41869b9b228e50cb294f2ba4dcc7941061966514a186752c63d290a298647caa98b3625bd5f17b31633cb1a3a23e51c399391560da9896f28a5748a85a94133cb187f1b2498b28c34841329b8c315624c47d4b27251c262bd8b52bca184485f1372f43987f33c33caf91f2861d8194bd1565388a9795042cc084368ad33d590aa97d2f65d4b6b26764539371934e4a193153c30cd954d27))))
(br 161
(br 92
(k 7 26 0x5697d3043898b26254cb78999412a645d391af49c6c85b87713216f3053d5945fd5b08b1274f4a51276e4a48a58b518654ca487f2b616d1f10b306a28a491f4543353716331654cc993723e4cc9c9492d227ab895928a4555d13d3242be9e94f0c1282ae92b26e0fe8f84c946132528a096e23cb304519a2945b9652166bc4c8c9306194959372fa2cca10a11121fc5988fa2a514bd17d31a364988a0a2a2bd21)
(k 8 31 0x9390236451c539831834cc5e95f2569490b1274dc478988b508d53c099a532645c9084092e2149c91528215a93831856a8a5dc8b8b8a4e5243308115aaa84692921615aa29412ee182cba6625251c9386532e554509152ee0b42314523c26294853a2e42d3d0ad1775157d10b28a52caf88f5bc4f44dd3110a5189c93d10aa989e8ad08f29c2b9660a32b4a994513218c514a98ca4543048f192525592bc304a9857a8a4555d08fa8a28a4792b07b45c5bca2b3a2a4938939454a42bc6095a27a304908369426c84791a11e28267a6e133204469374c4a50a28bd95a14f66d274a42f53729228a8f89baba14a2e8949b223e5148d2420c20aa32932262174c930c23c33a57ca3982949412de26e9c95307f2668f85dc8b98215a989370d256d45032a8230c44a2a0a94dd511532de5154901a9372a647941264cd))
(br 155
(k 7 19 0x1270a230a9895f13253c48457b3619c28d6f08515e5484cd312e4242a7b160ab26c56cb909b1063088aa8229cb189915e4784d9b92a2214cd12b17956d4505cabe262a798611e2bcb31452a653cc2a9604288b60c32a3a5149e84d94e116504b916630cd9)
(br 133
(k 7 23 0x16f19d31670cd98cf292554b995b514cc97d106172c1845d732c656cc1a3a64c304c316629c514a7a660afa9e9986f11e2cce188312e62cad973147265530b90ad0ad28446a8a57425c5797f10cd7a562661772244ac652825554514e1dcd79852b65fcb88a91721d44ad9914562c5156f099112a38a9a2a544cd)
(k 8 28 0xa2aee14553cae9492a26142baa2a8e504514a787918661caf8b92825c4e8aee28ae184d2aa4ad3306f26ab793105c8a799a448d927a594a88cf28a0a28e9150b1a9e4ad3106f19c4cd850af156b78ca98614e2659b13151c5057354c334b2858d7954ca08a9a665446c93d2bea5822453ade364518672661843f8b927a2665498519e4744589b18660cb89652be51d5b0b926255451c98a8a484a8899a8228a5389895f28ead8af95b28e1bc9591d54cb78cd6644ccc788e8a3afa53c539455fca08cf2565bc2bc2bc4cd4f30abc9b51472e42f2a7956594a88ad9b22dedc8a799ea9a4e2425158b056a9e26c4b85290624c6687b282664b893d2a25942855f28e5cc5e4a79712a2664b2985326a584997362c1692e4ae9415ccd18c5a9e8e85554b30c5cc6b14f2e251ca88b9abe988bf94f49d17)))))))
(br 133
(br 142
(br 146
(k 7 16 0x14709b91ea79771731fc8ba722c2958a391a2d433c28c4b97353c1029b95e68c4dcc314f51d4519b1a728a578b510653d631454a42bc33423caf09a508b916a4a423c9499e9985e8af16a17a2053718628a5c8408f617a6082a2b4a9e9499314560c2bc599291722d42a4c14cc4a4575373645a4b995b45c514bb92933d0f)
(br 181
(k 8 24 0xcaa8a15e9c93527a172968bb91e2e616aa3a662fe256998a930a56c9a92d28a2663a98f69c18f2bcdfa666bca4945282564a78aeab64b53713308f5149695b32667d8312d12d2cd7115125a334c095d31664d29099993584c199726a574ad93d18a67c1cc812b262c518478b653c2e4999850f64ac9a92d2ba3792928a8b85c5531264a4598bd0b7294999171af2d4144c32ee16e4d85b86e182c48a094f16e12e669a12a2604a9a8a06f4cc8b85116e24c599932c62e2a991a07329e9494534e51cbb9173120dc3f8bd12930cc90478de70c9bb360a11bcc69931865dc6689b1662dcb94fc17128e0e6438a32bc498973065098b22ec38578b50b51524b8b198251458c9314245cd18a79374d4968578a2ad29989ba8e11225c5b92d16a45d730b9a2e60c518772d222e578c32944a4cbb260a14ccc599728e53d7719356d0f)
(k 8 31 0x2d2169284e18973269f8bd2fe68cc397714a2d28b95b1664d42b69b9635045a5792ca11e4dc5994626ecc8a0aba192538c295d4cc1848ba8e2e62fa9b94714f45ca095b5144cca795b2a245ccf0caa6e24ca4853ab653cd193519220c61c678de5cc9698b54c1865493932654cbb8bd14e51c53c9aa2e4ac9989b90f0de2bc4b98b28e14a51cad98b45c615290611521665799e6485489731651ccd14f27219a9b9291734cc2ccd798b2b633d0f30445c294578c22449b9530a52e4598b70fe1332945c95921c2ba8ba8215d1d59504795312e308870fe205930b7182182648de172205710a50c21523a8af16664ccf09c93345cbd06f19e43c5313722ec089b99a50ac211e081304b090e10a2f44097210e59859992172878428ee1665b8505391822cc9715b0bd504c7945244244a710f3344e49f986628b5)))
(br 102
(br 148
(k 7 25 0x4ccb330c3091724a58c2cc358af14e45c9992d24a549410875e4494ac8d23029a89b10a2b42385d53524a4b4590911822e82189b15aa285147924a454b90c10a725ca503f9414fc9990f2d21611ac1654324426cc12362863c9322825442c85a4992441acc109908c2644703522a5c8bc84b5431d4791bc1225495926a26c4296128a22555)
(br 92
(k 6 21 0x14f25a4f4b196d28a6243482f4929424b4358c522eca8b713f24a11c2d8650d21c4568851522846088a27e2e88910f25a45c2e9415c4be9550f20fe59875)
(k 8 35 0x99099504a282cc970975142824695e6744989b15a0d62bca5304132a0838a6ab8853a5e0991ac3097d0995044543f09960c2bd7107f2a4af8630a22822e84cb5e0dece84c88e1d42b8b32a2b08608a90ea62955053c9916154cb985100612649aab2b59a72bca8a6e64c2bd7f052932348caa7214a4e4ae9350d2555413064bc515250875f4b88448612345484b98a14a598e606c3283288a10e2986294e45ca12860a28fe0fe24c4d92e0342d83b0931244fd3307343c2186316606c328598a65092f286166928290ce0dc1423994a1452ccc30ee2dc634a71372a4bd0c32be4dc309332a65cca197f0ce142538770a521c26e4b8a50922cca904b9323784cae221eb789ba9e0da8aa362c21795858b22a64c2657f2ea1dc469172822e254ca28bd26a1328794f46cad853d4525a4ccbfad61944cc53c9926a45c5397f25e9580de9f8b325c568a51361dc539152369b89693550c91)))
(br 97
(br 162
(k 7 22 0x1b725a4a450d3f26e4b89692118411c531594f457490b1e15a264aa8a526a2dd3915f5842f4aea8217a488a7937122294359552825850f1392ba50cc89612a2112909291592b44892d2bc2f4b905ea2e574b09432d24f4b295914a2442dccfa424b450d3514f4a443ca38c11cc4a58531e28653d1b0bd8d653c4ba6e06116e4d44ba864dcbd8734fd81)
(k 8 22 0x4c8812824a4590bd0b2608350c12b49f8a18bfa368a80ee5e8b2398584afa86ae8949151292f4468d62aa50c8da7a30212e8d9153144a49f94106b2f4628c92e4544282419722349aab617a5444bd5518a2a2a195b15a2869f85ea4225230429ca927e998349691723785c53d13f4a4c915d2342048da720554a4348609729285c9432aa1729f88d5044fc5746b13f29459a6aa782825997a22aaa8591b23166485eac25e49aada4b41e42a4528af2b4238591322cc6285696a0b23a8548890ea5a49992d0de9a8569822524b82e52d324a088d18b0b351c99890a9e11a608929352ca5fd431474b51b5645ac968911465fc25e2155153c6150f1295a49a89b10f25ab08c510f46c9c89aa8606b2342e93d25a3146f0e1983286aca7e45537))
(br 92
(k 8 29 0x1825c44dc24459b369f8a5282272ada7a0bd6bd6d13d2b65dd650c12ca5485e95a16d4fc5492516a5944ccbd5544dcbb93f5bc4f45996124a304369752de59441851ada2d5691170a34e49f87f0a1122578b524a272a08a0a520664fc505370f24a428d0f13f20cba8b5a862d65aade2824f46f052ada608609652b54522a1662d65289597d10251ca2895852a2e969371b44fc9994731654ca2937134585290b625a4f4651291e44183056b0ae5a46f16b4bc51c9f9372d45bd7f2ea2de2151b286052a5ab58b1a5e624bf943236224379756044f4c092906d2deb2a9e10e10a5b95a0adb022b4990ad305250ad0af4b4a912527e50c9e94718221c268794546545f5172aa5bc1b487306314a29811524fc8a95f50559)
(br 87
(k 8 24 0x25a2869297b2562869b864afa0c6b1864899574386a1aca09910cbd9634d4a985294605a52b30a5b460932234679352aa5bd6b1cc234ba89bade58ca9a820b715aa1a5214328d170bbad69985cc7322e5ec519630959652657914e4cc9295d282b08cd91714654c0ca6488f2c24dd4331e22eb78b69172baa08b79174d5391450a954cb192f24a2e299846a860972345155f21e4945a96611e585590e0ab6a085148d2de28a8b8a2aba4942b56116a33cc10976bc2a6acad221e2a6ae93916f5142cd4112525e5ac529535cc9aa6e19e19e508a722e50c2cc8f282146ad84790a2de488b7ab22544cc9a8cf22e528bbb4a2724855316f2d41cc529552862844489110a5684e56d22e2b46548f13956c5a90f2be6089cad2368aea5226a4a49794527250c595774f44f42b5590cf2944688f0c95c45752907325c33d411630ad1cd5b2054f)
(k 8 31 0xe62860c247887164aa8b08330c657c3c843cbd1825097326e20c2f54309a364aa8a310f2aa5b4624a12d56f0c15f44684da7a27aae85a96611723c950614cc235750731224f489024c9943c2f97527a574448d92864a499881146304ad0ae8b525c489332c28d8608bd2f2a082f94e12d1cc8d92109921c408792aa2a65cc4f54330a5542688d282508509b21425a8a314e224264b32ea1532e64c9432aa29e59857146304ad604284af94119e4dc3c97d1063241a829082134998450990a122e3698223459817d172b4448d90c115a3246c88d1335f45f54f08d504598c229d39))))))
(br 135
(br 141
(k 8 26 0x6298617f346a09614c5632965244f55532e186186b6b161729582d5315cc30c57ca5a62488b18c55f430cad25a14a4b49e99a0de2f661875316172458b518a33cbd0c8ae6264d78c5142584a396532e57c679414cc2b42cc17d6311e4dcd399b09657c97873132654a530e5e45046f0993342f42964b9451d46086f26e0c14dc991311fc569862be5dc61a4a16630d33089182334428a2aee6cc95a3e067a6227a5a91f2bea085ab2a61c335791665244cade28a5dc3f88b28233c499332d2a3a6a53c4c417f58d5d037a62a7a82172ce8ad1331315741bd4f5945a44f4a556462d7d1450d25e82d4458532e26b4ce9654c45753d316524a389917a4cd2f056a8acf92d1411412e43499a0cd2ca63456852a7a9894515c1475553d14a264648a3af2262c195f0b212e5e8988a52cc2cd2d07f27a5fc52a3e091184ad30d29)
(br 151
(br 153
(k 7 21 0x2fa599730a917a284b92ca4d45857f1921722cc379862e62acc50678891664fcc78c124aa88cd34e674b995928e4d45e848a7a8e81c51d0af5b54b17311d584aa9416644fca588f1526140e597292544299411555c42659d34633d29)
(br 149
(k 6 21 0x28459b5e125334335412b6545630a167456cc50994d4b28acada33e2982245cb82674af12568c565551551bc15d185634c44d4989220bd2e4579460b9574b793711a2c6b696a19a54517)
(br 191
(k 6 18 0x16b1323668b98b2a25042b6b18b1a624dc678b719a1cc4d5411321714dc12e8e8b515a1b25b8c94a44c8bd0159526296d172618106b193247847aeea58ad8a596a4fcb58bd2ca4f48e9562c6564a3)
(k 8 26 0x2c23044996f15666823cae85f0ee5c45796b58c648c12e4d188e88f12e252579972de5dcb30cd24419ab594a0a14748a8cf22c3355509130a284b51290b326e4945688509a2dca91923462c8669820ea2f8578922526c88b0c124c378811726186187324a22c4c95f19e2e24797715a2ac6696f31423aca95d0d78cd11a294ae96d30c5b4c915d17c2d4b92ee5499b12924c24c77066abaac89499e5bc5593511e57d3105951d5a4c285cada324285b318233c628932ee544b79a31568b94113f05a9b115a5953118a554be9b35744882e51d0e65f4b7941654af8bd195564282284b949449415e29a3a294b30890c26683346119224aac80eed19668e83b9062bc5199711e558628cd26e554c58b51615656b0ad0b5ae6668b32ca4c8cc98b2821729e93f45d5b))))
(br 146
(k 8 25 0xae578cd0a08d24f42b9593169489a8ea14b334b89351ec58c205292f42969a91a166a3841895a6a9b85c92928ab98a2857ab25e466ab626a9982524b88d08d51433961082a586f129204358b718a5f46c8949722523f971282484c30cd0459422cc5c4af0ee33d37326544296a397722e545611632e668c2ccc119e53c33917514296bb90618f5149304d9422a4a307f28a1564dcc12c2c185593d0a33057d066a6e51449818d3758d6b0af18226c40a5226e1cc6299518245cc195108f4a4d90a10a113f2acb093713624c851521443b8af14610a52cc108f2042cd29054a965e85448f2242256b1162965a8449290b64dc578de5c81fc6748f2e45096126e2e6bc8ad8f62cc2345e99a172224770a12c2314478b30ee3985988f1441665ca52142304d90ca8ea2ac224b91b20755b4c12bc31426c2f94267a66129102a597930d1d)
(br 181
(br 142
(k 8 31 0x15eb4850ab25cce59454cc5ecb508f4a4969352825244cd470cb91f0c123d3326a5042bcb52922ddaf33e53c1269996925253ca0ac668c23cb18c129e1bc8f8b533ec182dd6931411e948b09734cd930af5e42f20de9b94923e0c25d46096353c8f1512c651c64afa14c5aa7e2b2694a58b9a7e5f4d994129251cc992d34658ca7aee1164fc9b86f28a2ac298b515e304a30c928a2e2a094929e51c53d3f18f4dc624bd0a360c5aab60a58de8f8b528a53c6498317a51c3396318a2e49f9860c94cc514bd0ea14c319a33061126189313f58c47c4798211e9a8bca5252456d4729e3f82eab98a3252398c110a24c6193525c4dd8b)
(k 8 21 0x13f4d453c4d52952caa9173349092d0669172ca2e4ae8c94cc2d29a98526eb1a8a1451725dd4b29e64c908a7a524b5590cd0cd58c4095127e4dc4d5832520d25c8a29355044fc5956953c0cd4d54f1295049fb269581492656329e6692d1022f46496531424c94a3e62c2e4594a2a52b985b4cd28aa3856452a664fd5b08f0a52bc909292924dc2953f19e58c549652822569a8c112e454a315d15529e64d352924849684ba7e22aa097d2ee51c4a5450bd47c5c8a598a62cc3))
(br 142
(k 8 26 0x9889e56c8fb36252a489bae628c0b52b63143796d33223d4b29eb8ac6564b497d0bda9e664b982ba4b8b323e5954f346b89b132a2bac29690fe33d8330e5e45741062dd2918347c47cb318d56ccba964dc678a52f2a086554b29ea89451714b428aa7aee32a56d4714b2f28b83066555d2d2a781bd4f2a4a08aeab65cc9b9450ac8c2a58a79634a447c9bb4e0de29860d7122c5c4c317733cc28ae993346594b9a8e0c9306192bb9475cc61a2e1561d45dd712e64dca594114a51c3d8c31426689896d28e33c8f95b2ee3146096a998618c119a47d35)
(k 7 30 0x8153d3131a5f4599494ac99899822ea79831529595d2fa63cd599b2e262c8f9892f622ca528e0609465293356c572e64dc5156305752c2b69898d2fa4dca58af2ba3d8cd857aca2652916526e0712955d2fa205410ae92b28a56d4125a2b4b90264b71265645c92d0ea324cda52514b6899899aba8b9410fe25cc318907f106524cd98f28e5b44b86528a6192b2ee0994a5411352ac264a117256ccd))))))
(br 138
(br 143
(k 5 16 0x23c8d898b0621cca8c19820e64c897953504c392b14152c5856b17a2e4a1927)
(br 151
(br 102
(k 7 24 0x24a27e61a522b650d4130a186505550bd4e45f56914e4f40fe1d4a915a29c2d8c11252e45783047f2f42f4b309924a5584c9251664685ecc51722f541089132528a8ad2ac85e8ab16633aa18a724a505270b18a52449392518a2823f8bd0b6b88b4943155141314ce88d286b1848986bb84dc9109123c59859a5a3023f88b09150438a6a1732645288333a68c619630c12cd6d17125254cb48b94c40e6185632da244ce85924e554418c51664c46d)
(k 8 28 0xae81224c95d2ea2b43c92112d49417a3cac24c428c54a82ac84196e5c93512e0992e42e541294264c114115a4685494e14a234aa856a5212e5e8548b31e42a4c51636044a4578a70fe18ca093d26a11a3a8c54c42b49e8c210a5052102c89b9662b4bd15e2e49e98207546cc594332abb83f9955b41744a5312da4b45c943182504909922362869b9292da4b4598ad2d2163236249510e61fc564b72da2bc4b9220733142453725a4a4c917f5dc20cb90b92c65f41e82d24a674a18590ba61521264c30c68b6a4a674be96515a1329684d17a5745051b2e49593714e5584b4910b92f49f8a715a0991fc14b2cc774a4b791b24a286458bf94e15c4a53108333d7b09925c5784894a0654b4cdb620992cc3369698f2ba4c52967c2648d2e21b46752108db1a6c4ae9211ccad8c389729629c94aa614e558569532da554b293d11a56c2424c95614cbd85c91620c8d94b62d27))
(k 8 32 0x33415a4c92220cc689baca5bcbfac2524aa89b92733e5a4aa98306349949d6b2cab1855aa2484468bf86bd4911a5489331e594518b32aa5ccc089b2b611ea1a8225a64855864a82988295630fe28c9896515a234c11270feae84f4b49522b46695b0fe4584c493a525784fc7f141244479691460bd504b48a358cb916f61c2a64c88da62b682bd65292574b48a325a62cb996f14b4d55919b0a183292e4c4911465745b8d78fe4d42a46f11a5b4ac9214fc4a4c914360c4dcbf97215c2f89495e46cad8d7b0e63cc304891e5bcc595d08f29461aee12130cb487f11a2e4cf85f0f22ac8d8ae99e19ec7857ade1164d4469892ca324bb9592ba478c5a7ea3858c3f98f24e668a52aa12249d590a633c9f99f2a232436965146574295310c21bca392117295866a722f646d25)))
(br 153
(br 162
(k 7 27 0x177684156c78cd2b256c6495d29649c63caf5ac48867aa2644a09311272725b4ae99d16a32496ac230add83babe16157cad94b19e2f80e6bf956cf84e57f33e5a4989293862acbd9772b652cc7b460cd5fcb0857b3e49d970c7a963782ba55ad69f82ca52c9eb42608cd11a324aa9793965b4be97b2a257457d6901cc874e5770585412f263d4b61452d5b27e8f8bb9ad1864fc3251f2ca57d43)
(k 8 26 0xab2d249c6295b0d293914a19e1525299d2e210e44941141304ab0a163cc3a3a0ab2d6bf87928251c67a4e17f2da2a44793f2725caaa1222bc938b6057956b5a56139060ae6b5a3a37afa11d5449f85d26a624aa95d15a2f4af9592b6bc8be9864c42f42fe4bcad8cf0ad284a531a5040beaf97ab28bf91e11eae8ae8d93245dd2d26a10233c5e82849caf2558b919719e6484d98a15e5a8559734bc0a12821cd7323c938a91925e57f4745cc5cd414fd6113114b2ba594b492f2fe67cbb8bbab616e619350f25545055f5849f864afa8f8b28aa8a5a4e2e45795d5844c46f15d5d4478989275dc49c90afa2b29e8c926aa18579272da5fc9f92f2b24686752f16927e5455925a4d4142558c10de5d4c39414742945786f26a9c91f28666826c2f8650de8e9791734bca087b24e0f2a18b98ad33c4bc6796a2e69f8b094711e324c793f34a1bc938cd4c529))
(br 149
(br 161
(k 5 12 0x812b4388b52949a8cd14b4a44c541050a8a2e44786f16a5e8669591552f48d0bb91f2345c9312824a4c9)
(k 8 26 0xb08b0ad25dccf97f2b21452c269ccb98f52c52d252fe15a6799f0c161c6cdc311d136398b71775cc831253342bc46ad618315d47c595290b52054b1455dc52da31295bc16f32e63c872eea58c914561c488d90912843b9725fc26a8e97714ab5823c5c90e474ab17928a4e4bf8ab19a5549711d326678584c689116a6acbe92d2f28eae630671d4724c2a223aa2a9e1729c8378319972ba284ab2bc15e4754f33c8f8528c123a64c830b9156544a0b5e61c2bc67867a8a4945ca8e2d6504a2ab226ae182e442a8eb994631e16152ca28a2b6ea79ab38661c5584754b5cc52c67b5e29eb797f2aa18353d6b0399466acc394b2bc14652d6147c5bccd56c097156c999f35616c1cd9b28aa79350aea3a11d585650754d4ac92928c2bd471475cc3487b28233446a6218933c33ca126293824c1f1425b4ac96b2fa5bca08c514667c9882e54f2b65bcac92526a334bb94b68d2f))
(br 161
(k 8 24 0x4f56526a11e3489510a174628a9092ab256833d9926a1bc8f8ae28a4d46515d5c5792821452724092519e4d4978a2a3e1023485b922234378aa91e2d4549732f430c47c8125e1b4a097317a648528bd12716cb48a30da4e4b99311b217aae91f1924d5a500be409824fc548528c128228c5499ebc83b34a23e5e8a70591521c4970c10b630c8f87715c4c48f0c304924e5486198233ca08ca1822b4d90de19b24e61849d3d5946c97326247cb512708f4fc5395128a64a520970c30b2649250ca49c49d5908d4d5451452b4a08a08e269404bad29ea96182a28a32a29495e1350490ca948a95e43899a1922b49a93d1222949784d8c325e53c5196910a3249a86f2be294bd2625c48f9732829082453d09e94a224378e24fcac8cca42252564378992b41124797a2425a8ae88f29e4c4c914f14f5449f9315dc182a095917d324af0c33124c4568b725259545071334b9)
(br 173
(br 183
(k 5 14 0x2c21731cd2f11a4fc6694b23e1ecbf98908d64cc5927)
(br 97
(k 7 23 0xd60c23046526215c4fcc90ad03d8a91164745b88e92eb08d9112628238d612e178548ad4c451421cb5146ae93d20425a2f48e8a5146484970c5514359871595cc5844707ebe80be4498a2dc2244b45694a6249e841a3a989870b752c6097228a2945eaaa0f64fc988a090661c4bd1d26a3351f09725e5cca593d0b2334569972aa5782ca4d4ad5843651d5d42648d)
(k 8 28 0x83242c99872be5049f9512961ed611450a0906224989af2fe484a894727e282afac22dcb90c382954b53d6135e51caf8cf2625549f88f2fe4d8514afa3e52dc30c394b5157714b1722dc17ca335661cd797914f51cc995523e70da30a324a4fda70a516128257c3485caca234a32965f5990a292eb5812d03c909992622d54f13269ccb95f28e19e2587364cab1930c128a33c9895623caf01469fa9e51cb69652f22a296afa69ca5961242564aa9315cc23a4f425a4859934a29c6789753d731a32bc8f9551514c49fa5e29e4744c88d2fa484c488f9312e49f9552fe4d58b17d12266927)))
(br 97
(k 6 18 0x1694bc4742aa1791d4bd290af51c9a93d17b49c9c96d05288947cd38372aa5d4cba8a2c29f97708725a4f4aa8bd192614b997708e22c3392f0ee23e529721790a22ca4a2be092902c591f27229c6ca7e15cc5)
(k 8 30 0x4942dc50a3a50462d612aa1366797911a5bcac8c189f8b090e2524d8ab4740be4d91227e4b87b1612d24d4a2ada2de584558c10e2044cb889294494a79295644fc9117324a314cf15d25a3c84d5832b48302491e14a0ab3651d19a2649a96d0da25c870b957ca08b52aa24414a6c8cd0f625caf8914a4244cf12947c5acc91295e4d38a094f2aa4b4948a7a4aa283168e8991924a4a0972388b694125a4a4bcade28a5a4b59712be4a42d51f14153cb2852a5a4fd610c129e504b996914a4b4b78cf27e23a648b7ad6ac9260970972948f2de4fc74cb799a10624ccc96f19a508d2846b1e1bc5e94112e29caaaee34a2f8c511d2c24a4c94bc23433ca0897284bb95f0ee29d2716528232423d1d2b24bcaf)))))))))))
(br 143
(br 130
(br 152
(br 136
(k 7 18 0x16f126104448830d228c4385193310e568548f22d453c9987919a23c8b9453040f223d3315264caa8832764d89da521294eca29372a62de9395b2962742246a9366184494b26a514d49753325b56109393a124c69830e25a4608b31462844796f0af2a48a8caada614c9)
(br 176
(k 7 23 0x284a895b15a5bc3052714a0fe5991519a0b91fc8b09d126c589daf61825788f15b29c30d4109b14f14a33413649941304598a79925442cca121c1c46195e1665398352c30ca8a2e09b9821c94116626a8a9462825b449cb915e296598a72524852b0bca4e184568931461025391513a1cc458cd1272e43245c94223c30493a8225a49c9a8c953d53061861a964588711e1f49e87f13a284408af16a4acb7)
(br 80
(k 5 16 0x9589995310e2665789b0b914b23cc10b933416e4193756d5724e1cc2e4609462da908a495a2429d8b3)
(k 8 25 0x8315229c2d9272520de568b52da5444e88d01bd290948ae4388129e23cc116e14f64c219492ce2bc30d530c36ecb90a78893764d49bb0621d5b14e2a6958204a927a274a295126a4dcaf85caa64a4a308f25624d171af066b121e49597253d3302798214ac0a420cd9529e8892f62bea595b0a94ac2a49492b4745c992ab8418b54ec1861e44d9b111e399af03f9865c84acc15045049d94915254457a6e0c2288d508917215f2e49b1aa6a43052b16f5449a85696e3784485122c1749d157276266a5a7a1521866088b20c4cc20caf9724ec8118b24e256a993b14557c9993553c53810e5ca4e5245493b0b95b4578a716e4d4a896a26628c2dcc345c1121e48793b372554408b514a6096513a354a4a4212a2de2666aa4e14e2bc8114f5148e88f14a15e9b8b69721275e52b09d4d42a5173254d))))
(br 92
(k 8 28 0x730379360ec389270c31947f09b1342a4850b61e4474830873342d4389661521945a97b2da50c3c9451b25bc2694610a2044a91e608b70c308f634498429460ec5e94a0991bc518b510e49c318a911623c3e89d16e5784aa92a08b091210e12b26ca183795260c1529d98623a5198222c46c5187d0661c48e85b21e4dca589934219cb308128213228c9387330449c873425785491e0fe43c2d96e16e50caba8a0712dca19270c10c222c4c95f186c98692a6528c084ca82a4a522921272cc7123a204c9028d1d21c9695b0c1286478a916e0fe2dcb31925085053d23a58493a2a1862da2a6a696f2ae62c54d712b6a789b15a4a45b52d0b30c3534c0ac24dc30c948af15b5043fa7610e2aaad8d2136112b7ad224e29eafaca1534dc9d9412ae2b48ba2a2821366198126e57ca9a9224e2cc5b54d286a2830c5a94126c5289911e284c114935521)
(br 86
(k 7 22 0x33422a578b519a35411c9d13624c9909a55422ca5182204304388f208d08d28a579851266096119a2944c912093136609450f21f455481112294a4a5209d2ca4cd1128a2ccb595109a15c6a9551022949487b2dc166889571061ec4989b22a13b444b68931bc1ccc10cd1245a8a325a5488b8a50c126c6714d1452b64b4a49511aa4a4991462942a51529c13628caf24e614458a72c21f44c8549662953d)
(br 102
(k 5 16 0x3c88f1410722a4b313a544408991122949691d22a534b4929)
(br 80
(k 8 23 0x282484a294318518223ca513a15349c598451aa52ca798314630420d4156c57daf0b714626d3b0a51212cca289d2bc28a49cd9276304b289317ad082baa090f35a5f4d90a34b41d93b0de3045eaee1534848916d28a4ed110908a51b149cd90d20fa3c8c4afa26c2423eac235449d11127127514c90b3274304bd145236354b094b2fa2749a8bd0c122e29c3e89d4453b057a22364a95542c22968d98513a6c8504d953c2286c9434ec549651aa132349a11369e8a98d54741fc514af0b347549)
(br 74
(k 8 22 0x1412cc3d9452529e81c44c88f2a22526ca7a252208593046a85b94a1e426e54c4793b13a16694a7a1a49695b13d294a90d52f224e54a2228a5043c8512b64a4528b7222b0826430c469525992b14f1e4a68d51364ed491274542aa578b513a1a43e95b16e4084f54515d24e1e4b09950d21345385d1aa534998b513a2a51122a4a4529121774f40fe61454aaa2aaa795f25a4f43555125207f14c7d07f104c308729422c6910223cc90aba5250421c9b11a2dc504a48b71665346a95b2664dc9396d2a51d)
(k 7 22 0x3243787f34226c09b4a44996a264478d513a32420c939021b23184ca9a1025285346f2a48915160428a948c225226c4795714e5342251d132274534a90895a45a4a525a6044a48eac2388b59691662dcc08d513a364548611942954122a1412ccb085b4c908f13a5792909d18c4854507f3541326c91a15e5a8648d516a8e84c95b26c22a2cca994d2b64ac8d1361749e87107a1ec4e838a3a24c949912a44ec8e86190e324bd22549)))))))
(br 135
(br 149
(k 5 16 0x9918a4c4b79a32a24545495d16a16e5988f26a33496933)
(br 91
(k 8 30 0x16611a0f208d274b315a6693b0711bc2cc4311e2045a88b1b22c22d47b1362962cc668da26426ca108f2bd110b32e4968354a294206d3646f2922d4418888c62f494a3a1b2528888b314a2bc9e89b2922749aa2a1664c42cc9491b22226c57a9e90896ad623623659898a521666c8a6ade594ab9512be24a53cbb93b2fe5bcaf9572e24cd4128a1d44a4d50399662188126a0d23646d0ad2649e92d1311329089b094a624b44d9332e42cd1d08e8792e4a512d14ab582628892952c9a9772be2965696f1255ac908f62421aa58511454c3)
(br 87
(k 8 27 0x2620b3324304534c954414c6f0752245454909d18c284654744748d0a926c4c5351370b94c44e9451aa18c4ca4a05caa21ec9897d3068e86a8c12aebb95b14a2644f4630fe234968b326a584d907f14d14d186324572ee3344ecc15aca79510c32045354514d604225551614c41bd1508122a5186193b1466a85c5331335455b08d0ae478a884dca95546c8549aa22a9a9450a323c4c8e62ee28a479661614ec234951421aa518b6ab665cbd95113631a221511121ec9b8632ae6cc4c8de2942d8b51362cc2d5350ca494bda520634945497d2d6166a5839a76324cd8a52523545c92d186af82a246888b46182afa762cc949572f626d21)
(br 144
(k 6 19 0x1721726486511a0d6418d90bd2845a861a623044582e56b68d3b1fc568b313b2be4a49a8b515a304ab93746cb78a5)
(br 136
(k 8 27 0x1524cc4ed5d2da2645e86530a30aa49251026194502696d4c4a49450ce2043a8bd24a2645a91a12a2cccd044a76b586684c53b30c5988111a2f4a2a3a13a19aa28d5236554a10cd066922b084991b2ba2cd4f11262d7b0a90b34c55b0d5252284a7849a66a885a8a92d2544b58a32ba2c299abe0c3116548a31423348a95b28a6283d84e96a224284bd1820d29493617a24c5c4b311618a20c4c92262c60c5ea3623a5188d8ae1524d85dc9f9494cd6b15b66c8f0a9166314a889b2d6a58ad)
(k 8 21 0x20d4b29aa7860abe5145687b2a24ec2a4b52d6284468a5131324ad92d16105491e224208652925c8599b214a2ccc90a31bc60c9317b4a46189d96125a1cc22d2911a3649b9255ac9e89b04a45ed3116b18a649754ec2f69496b1424d88f1b23f95711a2cd9301cc6f11a194318c90fa5498b34e22c6c8c514f252534832a2a5a3a0a91fcb58c14d40c9584ba8a127a0b91423144691e325314742ccd909b192364caad62625158f0c92f44c49f9a52f21a45e86511a5f46a89d1929d8992be52533))))))
(br 138
(k 7 28 0x292264aa86f27229c14e628bd182053a6e618a917a4e41949d4ed850a3484a88598e20ca2f84589d49c1bc6908d13a578489aa29423aa497223a1aac293518a2cc5ca6214917214eb498623aa98bd14a30420d3111d2cc8b8bd8b3544578b4a5e1375249895d25e46d5714b4e418aa9a4225a5185ec9f95329645c33972a1a7a18b14e8e85991220cbb91730e264a191e23a14e9d84988f23a52d174acc92c22b44d8cd)
(br 136
(br 100
(br 176
(k 8 22 0x122285270de23c4c8a32a24ec8e8a90af88f28423c6313211c378a32bc15349cafa625f4a89455542ccbd093a629f94d09914e23a1fcb31532bc998a32242842bcd515d46c5448f0de20c4c8931461314743e95223a5e8e2044aba49caf50c2a69389314650c8e8379524a81f843a6623c4c89994220cc48bd1522628d83291b17cb794314662810e1f8791261bc4886a8c51c41bc7d02b224a716a20c458459851aa2242f022cc521ca88a90de24c4f15b1164c4570c517c1b498859906152c6854b362247f0989525189a9272bcc3)
(k 8 22 0x224314ae8629120613144594b07aa184a93a2a21fc9b96a09d1465ab2e18a9a8a795214f4d462a62618a10c30caaaa54cd194e4ccb5979045abe21c9985990614ea589915f5254f02755521d970b3284132a69822a6a085388719c22d3704692252c459529384394f2f4284a786a4508c529c9d08b4dc518a90518ca2a5852623556d09d23c4dc18628c6555494849089534478989aa2622626193a1865346d0a118c4dca582393a2a46a9850534a4614332a250c5188f54c4c4a29350de504af9274cc284618630d666c54847a621b4225372ccaf0a926a624a696b2fa5949394b0a32626149c8af5b4ae9511aa5e413a5154b18256c9c8673622a4d793129a4dc4dd8528229e614d55251d))
(br 90
(br 165
(k 8 27 0x1275e4910ad0ad2dc4c8a92a261822c5f4ec2a467141186c18354c318c2a261a9e15229e98a66186a182f9260569223145087d25e9881d2b650c3d94e2c2127365311041869885f1bc2a630d3f122186a28ca16e5145155f2861f44313b24ecb814e54ac28e843827986264a781338664c339430c349c538932664ec158a911610c9b0438e226c5688d13218c5484329e03357c9332e2a64184db065ec6294318644862931151474365971311e4b294d28a1b24a82dc992b430c891262846d04dc628952be46c6188d1f4872cc136619252822446288d23a46c4098224e4ec49c7b14922c49d931274745b88b94125e4755b0a992914d31131182a789889b9451329396624a25450cb318c5149b11d4ccaf)
(k 8 29 0x13a29a9384ecc3494ae8a915e0b349c4c88d17a5349d8c1524083634af8a62c2208af3366046aa620d52a51d0d92be17c4c99b152304a193613f364b58b31825eca99292be08720ca28b32d62bca189e2922b627aa22be1bca69531665492103f95d30d1b06093127e5dd932b65ac3d97b29e68c5b84195a2be53c4482b17a30d530ad93b21c4f083126cd8619161062cc458a909110611c608fe1223e91b1b266c6704a4a920c508bd50c1fc949360498af952274bc8a117a1ec5bb2621c6c94307ca709311246c598a10cc2f2a99412766bc4099b0c650c6195e93857d430a154c2bd830d958410ea7af21225254d1435ac54c488872d645c9494d22430d6903d3045b55426ca281863543e8811321b46c8bd27e29d531822cc2790e26c144618c1166314988992929986315320d270de4ec8d861ade50c51854c3655b13693893a4a524b79690894ec49cc31274c4518a0a665784093b2a537))
(k 8 21 0xc5292051335610a914b1951d19b2bea78598c523620832a7605e98957ccb96b2ee49457d532cc239430b64eccda4e15352d3f19b1822bc6f043a9645c3355f3361a531099a9657c518a298227ecd94326c2c25251d18a18ca18ad94333e22d2727e33421c578cd2cc49d1b0aa95e9885e8a92864d8579b33162644cc8707333450c9b23c264578cd2625542bd251aa314548578de2f44d9432b414e448c14ec15e9c8a4a3a54c539469b86285496e3344e84c96623c304411122b483)))
(k 8 21 0xc109eabe1360e6a78851795bc5ecb797f2ae57d3d505212d64ac998534a796aa58285414c4262ad8489862de64933151574518851310f616c37893296398a92d64ad2d02852114aa08a2a5a3245491a0a32ca574619515049a8514a150c998a6a625ac2854b2569c85c99a2660b521cd912666c2d94b04d96a6085c9862665a44e94526a4c46ca7222413a988af2d64e4a58272a8ac262c4a9351aa38992186548929312343549292d14614ab089fa62296cd94508124ca70a116a5ba3a1350324a1585411615446a92547452c52862992304b90c13344e4790c916ecd86092523416160c831469889893310a9082954150c8f042a862b6a09352ee534988a91825ac6686496a1069d93325652d5504493f14e21c8ea4a282c185b91d15e6195524228c27ea18a9324958cd2624b529)))))
(br 146
(br 135
(br 92
(br 148
(k 8 25 0x2ba0021bc2c8c12a20b2d988522e2bca928a236054a663f88360ca08ad15e988ab8bd2825444704c54f2ce5c53308e304ab92f17a5055f12b12b4fc9b04f08917b46d3128e29a1c8ab88e2745693d25e1663293727e26c9589fa82166c08c12d4604574668891a4ac91d25e3547722a136144c98431664bc4c8b50e61523785488e0ce4557b04988323c998ad28e2d4978b32622f85589b2bc2f44dab217a6a83928a152af8c352c4bc6a8c48d523c9e87728a26c568c30a946c5511d035e41af64a88b11e26c59a6233ea0820c510c2a884108f204b58b9a662ae4544d8de2a25152b16365cb709503a986598733261363789915a11e448a89aa2f41e4811811dca286085e9666684c8512dc1acaf0a90af2ccb51554550b)
(k 8 27 0x8a8216499322ac24c34a5e14c4e8730cd22e9f83994619a8aa8218a448428ba173264b71174c42dc2b68b95242cd50791424bcbd0c517a598a096726e2164c94b30c14f504be84c92d56455a424fca59315246047502f02964189d28e1cc8f53cb08a323624c5aa62152448559360a356c6194b45c55d9705927e24c4d8428cd0b66092f1fc2144e8651062d47721618ab582b66089d1aa2dc599495054d17a8e851881131112b991d1663045a95e2e22ac9f84789e70c3b94d4cc5cc2dc1fc812922745f49314d5ad1d0d5224474c109996e24cc18a791b1fc304af11d1ccab0b5a3a5043f95b0f2a3849abe1aa2a224d1d12b2dc608c54bc2048e88542c1fc609860a923c2f8c30fa1cc858af0ee194508752ccd9))
(br 108
(k 8 25 0x2c24dc31257d1114f2529992f0c62848b8988630f69a8978fe15b25d0b0a622e4a5732bc4188586a84f4a787f33a3ea52284b70834dcc994d3060cf2b64c45a89b0cf2856329a14caf0cf2242846a82113a4fc9488f2d614c5a856c9b18cab18332a33ca68a12521425ac5a93f29ab693510a42ca88559aa9983e8a130420425cab3151d0548a14742d50b15a498508409528d80fa1d46511231460a3a4dc8d8791422acb30a912926a859772e63044d9890a63543f9322c653c969490952229494709d4d4ab94d03292e4483868892e9f84bc4ca22b68888a59028e859d4b28e5dcab89b2d65e4a695518a1ec9f8d525ea092108ea526082ccb71412a51b11b09711220c9d12926c608930a91fc2521d43191725a548c51364aa621835ec3991d0c64fc9896326a0de12e2893f2a4628852369b8458448de26d3330c16e858532b25dc4a53322e3052b)
(br 96
(br 102
(k 8 22 0xab08a22450854966584988a09294744a42d0ab1422ccb096d14446c8e91a2168b8478af0fe42c628469562b4599795342363489b2c24c41fd0b4d445ca590b2da56c508548a1504235350a227a8eab207735250428a522545093113623446c8f0fe584930caa5262c9a894a365854907f26a42c6188594b2bcb988926430c52d291662522251b2f425c42d411564d4a69a711a5dc2d262a5e46c5dd4922e9582386b16624c4a9310ee5b4629912362844688f4cc2ac4dd4b1662ee359931375cc2996b18624c5253311515e8583e8bcad2948508772b511)
(k 8 26 0x15601d2665491e2242f8a10d613c222b198b09ba622051d17a2aab98beb265840fa8e8ad4a4604371324d83b8b09771fcb304db46264a301ec6b2823e97329a2b42cc8d3062f4a2881146444aa9a31324ac9709318a20cb989716622499961102234508952141365489912e42c378330b3514615a308f524c98b6ae626e4092b081584948b894516a285330b325242855c6309a1428e86d29a19452c8910a4f49492b12e558408b6a961369988508d2cc4b8862624a4a08a628caf04d44ba525496d11a1022524ba16282a89110972f2988a4a5e4fc1948da6e19c1d49495e0654a57305995e12a5490a152444236548de99813d2a5292225349882d23a1444289497a4b81649b2d42523a92a152498b30c623646a962965682ce1f50b68c26d4b15a0dc35933514c3053d0b25c8894125e5cc1e89b27e2ac9b84bab64ac2788da62908252b188d2ee2a2ac9865b515))
(br 141
(k 6 19 0x29e59817cc314f2dc34a6229a3a97126a2142823085111217c498c35845e86187d15a4095223430c990ee33cbb945)
(br 136
(br 84
(br 133
(k 6 18 0x13a2cc274972aa544c584ba523546653711e0a7a66504b18ca578a4abe23a3d89b99e45426ca7ab64b45cd2f)
(k 8 27 0x5f53f1612ba29e58d3f3345789f9411a35252f09d131334a794d5cc3351711d25e06eb194f366564a8a6e2c633c579171634dc9b18911526ca308e83991e264b30af2aa318571020732dc47a621662345a89912a20c5b8f63140ea2acaf2244584f07b1124dc478de19c2b43d8668ca0ec5591d1120cc3e859aaa22c1448325c53c58cd55dc4a4418be0732fa22447ac62faa083326e26e3197714d26e62d1d0be14c9b0978690e44a97d09e2626a8c50952244a45f03492e3382b9371bc0f8ad09962ca68530970de13a4495e6185cca792e2b43989512f2244d92615e26e2bc4dc319368e85f25225e568399665dccf52c2d6ad86692908b2745984d9563f8618ab35465c94a6e23a338448de0fea684d8229632e656cac9a729ab086b0f25dc3388d0de15e30c5118a524b694b26e2b5310bd14d1562891e0598ca2f48f0f2d18349291d74dccf0951612cc3d97d142674cb8cf2dd33))
(k 7 20 0xa782dc970ee2bc408ab11a5cc4d8999261563f99a28c1acb50b52cc52c8f07d2f42bc890b52da2a21126a937166524b088f09b12455a3a242d28558b215a3559314915d224398398b5a664dcad12e11a5995e1563c89902cd891e42f549156144c68a78d2136568559326694209f92e4c8598a60ec2b84c91e624bc84ca6e1dc2b4ab16326c249310c322452c66a3a5f4c5))
(k 8 25 0x504186328b709b2551d097144359551412cc30c55040897474308b32aa4547d0b3b025c467915166545590812b430c1951d0fa224558cf22a2ccaf0b34ac137204d98950bea597304110285889083184998479355c41f4ab16616750515335292ee5b4a2825cd556c0254d52922d4c589333a1ec4d9864b82b96e33c25c448ad2bc20c4d956282106b499a1360de5686900614c5a902163254a499d0fa26c1892f5541aa5a8b715e2acd7a665495b18a23531053c9887552c274810811fc22a668b30fa3095245c468c50a099a1b48a97711e858989121152dd2b0c34d4b695b0ee51479))))))
(br 136
(br 90
(br 97
(k 8 24 0xa593f12e24c08d2bd4b27e1dc1dc971263149914307e42d730ce28a4a45f14513a4a45784d13c2744ba8212e49c2f84f2f22bd5506b2dc194408de2922169483197a17c5706511226e949521524a41946293313aa28fe14345c9992727e1fc579792a2296b089912f2755d09b9325145787d4b452c29626c9d2c22c2408ca15e3d885ae60e42749d8beac24d498862a9aa0897b1612e2d69390b09d4d44d84d4af4ec1c92f4dc4dc4d49d1368e8195370971374fca690226c98a5a0830be1bd7d07d25c17cb311613a5784b8ee29ea6832a5a2164bc9306926c2689e26e4fca90a2afa2744d899052535293644742dc4e8a31362bc3f8791121ec7d1520fa2386b08e9b21fc979411022bd3125a2b4d5)
(k 8 20 0x4c533132146296999452be274549632860fd3b0fe2046790b0930934fc418b329e514635412662c6b09430ad83ba3a4e94509d2cc608a904f2ac14524c4f26c58cd515f4cc17c678d559c13d4352c514ad88d15242ca18d54b5271314a42624385353f26a8e94111a26426d3b09b07d4749709d936af8b9a161664749f9314cc2cc9d93312e20ca912915251837a869b89b852d5b18c5589332e28c99a5e07f16e2344d8ab10c2823084d8b18eea589b966318a6b261415150b15d6140faa192d0da4744e8b71432844689925c50c544b30adac64d9853160f66aa4e15f29e6154311a25c1f49d0d52845586616628440831932b082aaa2a864d4b09172760aa9b89ba4e2746a88d14e5689b8b32522344e9611561663f91213a52c1fc4711a2969b8a626e26ea5a6628caf))
(br 85
(k 8 26 0x2344fc93a822666a8c128a2249498b0cd023ccf4cca9132534634998a949c2645b0cd51416c9712f18b474a697924e33c949822662662788f36414c2ceb18e657a962924cc9394d2425f49683554b29a504af30628c144b30a5a5ec589992f4ec4bcc599e25e5053f0d519a57cc18b30fe28c9093b1a429699a8a15d27e53c93967282a59a914e534ac97b2925143f979146364c193b4755b06dd4b2846c88f02f4749f8a5a4e08cb18a592620c5194121c23a14e508971f44c8a59832524ec4c95125e57ca093522a18c50452d2f304284d52bc24e4390627e5449991528c568a5ae61522746c8ad2cc1b2504b490e4ecc504c8da4c42bc5452f23a6087913349c25cb325211e4cca933425c67824952204478af2b25049082eb1e276af86c8a712e6a89f93215e469369b816d4bc7d2bc9695f27e24c939932820fa4dc3f94525e60c969a34ec53ca316624e539735543045192912620c548d924e51517)
(br 150
(k 8 19 0x27e49c4dcb30de15246866a8628c133296b0952988142a09363353b09d9270c61fcc993226654875146124af0a90a712e1344d8870d615cbc84927e6853730c2b45184c9022a48309d854a2a3144093f24e9b84dd2713f4eca111ebe8988669312a44189892e30c9793f0da0fe8a8953542849f92716628c8a88d25e30c564a90a123c4553129e24e3a8f208b8b2ac8af30a24e23c578b3264a6866a7e28c20cc30af33c56589262a285781949930c1d49b0c5152564810af23cd9)
(br 155
(k 8 22 0x53cdb8bd93119e50cc693552c26d3f10b28221d9914b18423d51276136368978cf262a2879159264296ac8990f219ea195527e938c696911e26657af207b23c544af27e2742f4a909b15a368a72c617aa18278af2cc2a5310871e4978b5abe1069d99a23a518cd941484364314aca9612f15eb1ab60ca224a70e19325e8d508d24e5686288d28c264cd0a317a16c219211662bc6a94227657cc794f2520e6a593619a2b44ec9b1664185784491a2aa9f8a311e1423651d05533453cc799f18a28d3b11d2824d4cf0af57d8303995e1b20d29d94d17a619711422b46689b2a423a678af1ac30c6c9bd2aa5645ad2728a8586c8a329e51443854a7e5443346b24226c314cf0cd57c30c8aa16b98a283e8bd234938c50892a42bc9b11e33c30c83045a7649cad13b242b98b695f19e51854a620da13a9d99a07b2bc6b50c97)
(k 5 13 0xb68bd09b18253d270d22c26695128a28a8588f262161634cb90b242544938a313f354a197d4bc52d1d)))))
(br 70
(k 7 23 0x45c49caf2965588111e26e6689ba621826186096a1822d49394d1864c5450bd27430535151474262564b69432f2484c10de29eaa96926a57c6187f26e8d828c4dc8d837ae66a45a8c68855e5411a326c2bd2130446c9b837102668ad0b21e44489b98615e5495513a8584b860942a488b9aa09945d2d)
(br 165
(k 8 27 0x2e497818a6cae61564d8a0a4e23a2e42acd92a42bd910b929e275430892522bc548578ae6181026192914150c499670de33c5797911e4e4399b226c9713f2be5845482f0de26c50caf17256c6795560c15e30c9c8cf29a6ca5a0831562bc938a0a862825c9b250a2e14d0c314d2e4629610ab21cd90b9184bc8cd45c9c92d0af19a49ca112962d510558a091e24c475290f65144a58319a2a23985591d4d45792f13530c5045092f19e938a08ad26a2f49c97911e25c6694f28aa188e8b92a51730414129e6085ca86182618559272245054d22a8b8b311d33c96a362aea4897897a5298898855a529b933)
(br 133
(br 102
(k 5 20 0x5642bc4d89b8e61342b84912a19454a820931a51d09920c3c9824a42e89b90235496955)
(br 90
(k 8 20 0x1270514c3504998aeaa24845f55f0ea12e0fa619aa46c13caaa9a6c8939212a22f43a96617a448948939025482a49391b0f62f4b30b35cc9994315d1525c46352730c4da6e28a49c9783d09e55cd794318a2842645e9350a892ec095726626a93a6e12eb49490a4a525751b2426088e8a090e1dcc09732d21d46a86f2522249b97230212649c4e8a117a3028e82196646d4112764c2bc971435742e4a90498de49c998b30fe439771842b26c97728a5b4b8875127284c08599722f52d)
(k 8 26 0x474971392a22046a94113223c1445996126a4b94315130c4d8370c3215371812ba949b21322f4b90b913224c9a93d17ab188d96114f132284272508950fa8e89c98a14242815e4c8fa32857a6a5342bc6d15a1425ea6e11e1469b83726624c378c326c02d565393024bc6c8a0a7a5c82da5c9452ce31426a822b43a95d1b2132619292fa5355f0af204c104b8d2a48408bd27a9080d54cd373465244dd812ee65cc99632842bd2f0b630d2705984088f2845b8b929218d1d1320dc9485cabe3543f92f14130c8304e46194d1664cca19b29b921172aa8a280849912728449ca90af65c2553930223c8d92e0ea5c8bd4b45649c8484a12664b5271524a426e5997223c79)))
(br 153
(k 1 0 0x0)
(br 141
(k 7 26 0x2aa09c8bd2aaa798249c5cd3111d25c49d970a167c3992b22aa085c96e60c2dd4345c1425c8a3126224a18a711e3044b99f1bc2e62845197922a8b9973064aca39572c62cd8f26a06d2ae5154126a58c598832924e4cd15d25a6182f51d33c3f937)
(k 8 29 0x4a45f4c503989093b2865088529a13a6289517a1e45349922a15e549610ab1394745787329a2f4af95126a28ca1982182958544c115e4e4558d916ea28a2a62a08a18a92629486c8a913a5746a92930c4a4cd15d0830a34745488a97a3543b8732be22c578485732dc2ac5189d26c4e54509b24c305432520615344e9212d54108730cb92d68b89d93158c1329d8d52564fc3a96d29a4e44ec95a529b89886188b86c9aa22e5c87f19e525435049a895a3a5ac20d5b2c657c598a795f2ad2702ac8a92f2e45a8970c313924e6a8ad8b915e51449a8228cd90c317226c668b52a407d504d91744e430d5b1d43542048318617251921126565310ab24230c5a97a8b93704b9b24552b16650d2d))))))))
(br 130
(br 92
(br 133
(k 7 22 0x3b8b306fd0f53c668a91923e84e88528264c4a8a90f24797710230a56c6109910ea682da66166508478479064e44094d0c22644389b2dc0a26c88114232419a2e21e21e9096a0fa5dc6493929a2649985b1fc1215a4892822c29b85aa9a57823d611bc0a3585410935e48796f0a12bc43d3d2860de948a09662de5a8a69392de50c949b2286908a195a608b793925a51c9e9672aa4dcc387919247445c6125249d15)
(br 147
(k 7 24 0x3e89b9a71560e28e88328e4f49694b31e5988103fa42a08558813645045114d17c3257716711d2cea08a096650c4c8ad2664f44745595e554c10999828b88e9930be51c8b9432a61a4a50a18a396b2ccbe8d515ea787f2dc50c355212a69884195315e45d6f09b94348515)
(br 161
(k 7 23 0x14d3049e88922a10c304631bc5299b16628253d4b0af13624c5289d0ce2cc2704c87d192478af5fc1328a8b6132366909171364186088ab92948a788aa624a82bc6091e53ca90d92425b8a5a8a2721328a8fe2b24f4949392425143896135e12c23c6092d0770ccc99af15224c8b8df9061bca688953c5056307d35407f2cd4f2dd1b)
(k 8 27 0x1292cc26c94a3a1562841f561087a6621e1e4b728a0ce2d83e8fe54c43c832de28d310b714a14c2a5291128d89998216e9c8c901fd0f112304c09452de989532d65849c91b1bc29a988892d44c8988b710a52ca08c91b2182449452c28b80be23ca94c4348d52fa284a29610b72944c8d926d8907f48415e988b7454534908bd0fa4b4b095731229a5853d1612ee2dc5f051354a98308c107d25a988af16a5751d09098259d6512116143c7f10f1d44743e93b0be2d4a79691aa54ca296f2c21c49686f1522bc3f9b221e1a42a51d2244c490a9223a2dc365212cc294499452822bc43c9b11253cb5a2e117364224a90b71fd1b09b0af5845ba2a3256d))))
(br 108
(k 8 22 0x4a443c4e48922e4b4525451434f45b9352bc8d89989549c27a2cc388fa8e89389530450c8e89ea3642c9d81f53d33c6090f29e1649094a0832dc2dc9b09b4744988e8a61363d9871461365489511d14624cab0a51cc33cc111d29c23a9e91e28a2dc6f1490de25c4096b28a2acba8c11324d447943272554b08fe1364753b0b714a878598a192733c4e4950ab2724b44794a45c6848b86324e6044783710b294e59bd11a55490a8a11a6084ba7a14a3053b0d519e1aaa2a3a1851cd0f2bca1)
(br 100
(k 8 32 0x9d050a8a5bcc089d09a9e85517a53450d3109395e3894b0471bc2c8578fa2664392d19d0692ae989374d4224378ab32a6049b9872d65745e88513a8a842ca28bd1569c8fe0a74f42141b44e94d1aa4c4af45c4c46f0ba2f43eaaa0ab45ca902bc6945d3b05150b4f48a93b19411e8b87d25451452a36262948b09290d224c4e8548e62144c9450fe1944a8611422050f07d47451453c5788322a4dc9d8c12722f46791d49c15e50a662949694d09d0de454948bd25a4cca6a862d52109ba1646c2cd61276354157474474428d513a23d0b284b494d0a94c44cd3d276216a1844a2a578870a925549)
(br 96
(k 7 22 0x998b08216b09425296d2aa14a6794d5148791516d24e9d85288f48445c998e20a2a3654c9b97f2de2a49a90b13b584c08894e4ad0a12d4514908de2aa2952904495a11a2b45152129a54cb2aaa0de408449662d44e49511e2643087522a14542c8b8cf21e9e8a19454a4af06f069504b49294742848b9432165b48e9150ea4a4cd143152204b78870e633464d272425b419a87927286a085aaa621e99855a2a21e9482ad3347531)
(k 8 29 0x9b2622ac468b314f1641e49d31a15a448598921cc4285ad274cc8e807d474b2a9e2d48aaae5d4be90b2365aca929a13128493844a3a584d507d1424b44694d2da2ac5687929c0a6354539421f4ad94b21e5dcb493528a5244cd312365349d9155541a44489095a50caa9852ee454b497a056a4e1aaa190b16650856ac2534968bd4e450c53a7a2626695d22e1421428e91b2c2534a293919a4c493a8223a0615e40e6ad92e15b2148919e50841a7a27a5a85aa1e45ca50295272864eca591b22ea787b1272cc56d0f0de23c584af342504a49772d25348a8cd27a4c8cb93b2ba604b587327242c8d819e8ea625245297d2ba4e4c091b53c95)))))
(br 138
(k 8 30 0x26217d2165a45995d26a1e4469323145b53143cc38970a88c5485370b93342649d96d2fa6446096b18a5349e98702a2bca88510ca2449b8cd11a524a91374e44a42765ca9227a90895296304c9087a76aa89d90f27e26cbb9a132251c9a8cd2625852d0859215249896b49c26e94a3a10f16e31438943122474b906aa1e1562a4628b93242a45c9262bac1897a861723c87b0af2344b4a1a3626a60896ac259443d5511b4745545b94725e50d294c45444a5b32ee2bd4b24e8b84c44a8b32c64e4a495910e0e24ec9495e19462826ab4aa64a49fa3a2fa938a49514dc4c462a4215d5a54b3246689b0fa2b4a7)
(br 141
(k 7 29 0x28253c62846a968e88eb2e54c53d470974a452853d1d2dcb192714f26651cc08a516a49cb292d2ae25ccb9690de4a4b690e334505352de1fc52c5bd214bc05a43995229c9a85f12e64aee52c438b74749487f25a58c93a7a2b453d5526e5249c943)
(br 142
(br 151
(k 1 1 0x14b)
(br 181
(k 7 22 0x18c1455a499927324bd14d26e14223c9f97326e5445b8cd1365ea821d45148704f47f5049b93f13714f514b3b061d45a862a9a609a722e8584dc8b9924a842c6bd49284368a528254c4aa5a0c94fc0cca529a45c608b31494dc548b519a574b90a799245cb39af3122cca08d908bae65c8b74a44b4ab)
(k 8 27 0x6089b80e4c50da294ab849d414f4a8ac2292948b0a42354c905b96aa684b46aa9a544d91571935842d5372e4484504ae92710e2245753708f524378a919a292c08a090254561141242968b51aa2ba6c875284514608a28a6a6e5fd492ea46862817cb6815eaba7a17c4498328e25c6294f14f15e5fcc0aa264959584a685c94d664c8a6269ca2853d314a4c397d1510b727a94a96296052a764d4a5929324ab9b5544cc98728a5f57514509999e25c5b98725a31aa794531e26693893a76b08a78cf4a419e53cc90cf49ca894529aba8b68308b9a664c5611314a429a99a7a234274972bc5e49e94518a284d950517)))
(k 8 22 0x12f2e44d8a28b92b4c48a092e2924693d0893142e69b97d2ae5849483e8892bca68b18af3045e4b91632c22e56f0b0b064f4b994a9d8674b6aca4b4469411aa224628c929a29a5c88f166555930528615145bcad94d0610c558caaa1e16a43c508876dcb90af4b43068792d6942a658caab020c2a78b625a132a7946286524598a325a4b85a843a5a51c51b2610a5385ca662deb484a5550ad859a9e4a54518a878aaa9a16f5ac8793f4b43253318225ac98e60a153d390af17d2f2306b68ba97a5c8a7a9229ea1862a9a14d2865ca5aa08949472aa9e8aa8a089918a4b8ad0d55345c85eac266d2742c5b426d4d0294b720c49a9e1bd31))))))))
(br 98
(br 140
(br 136
(br 102
(br 96
(k 8 34 0x28a3369b93525e49c5cd1712e29611ead8b70f625c830ea2444a89b95a16e85832855a6e99814c4792f2ac9989112a25c144ad53c11e2dc99a6aa98a28972de4dd431431854dc9aa3614127c21c9b22e5acd293747c2c69a88309a5483169b94f34a21c2c9561d43d8971221bc8f8a947421415616c9f28619c2f82307e1dc610ae11a8d89fa9e26e999830f60ae4a84511e0922546314326c2085908d1d414c651252b45489112e0ee0624d89710e08c3d83f12a16425cad10a2a47d02149f2ac1688707e18c3a89715a2e805d50492956148390b22a43a8971228e96609923c268830fe42c4c44d84ca3e23c47d6f2864f8cf1251141151d08b9252345709f46c46c08d23c834dc1c89b2d64cc3283b0a645c2695625ca1)
(br 84
(k 6 19 0x27c23c6192e11e598ac8ca49c9892319e1d411e8784a12eba84fa3a10624820c910d229c7b1534cc08723d3729e45c3193112e20c4d8a728423c7f14109e1943a93312e144ab)
(k 8 26 0x16446821cad46c4c87f09914e18c4287513f2362cc8d2461ecb71231665d49986d0fe3484c91616e6781864895a1665b87f0ee8788d92a0ba132469361450c61ec5686f22e264469221dc194a71364b89ba4a11724a1845689a8d221c8f93308324647c438611f4b70ba09e4690f26e1324d88512a122538b323c16e4b8429491324697109f9322cc9b8c30329a8214b30ee3487b106494678ad27c23c23d4310e45ca79311162621ec458318da53853a3e0e64d83292e5084885091b07b23ca70832cc2cc4c8e6142264690b30d29185099e1668784ca4a2621ec359251b44908f96e28a47cad0fa1d4459170ba2341d49f09126c928ae087234988670a725c2dccf0ba1446185c4b316e11e3a869194244328f68e84d88f0cf53c4582d8a611e328390ee28226c9908f4c423c9706313212c4d88729c96828a3a2ccab)))
(br 97
(br 94
(k 6 21 0x2164cc8d85310e11d36485204264a30925384c96612e8785709791b0fe554b309a0ec2987b0d62047314547c28c6f1160972cc9105391b1324b95210a1ec89039889234ad)
(br 141
(k 5 17 0x47c4cc1f44192d2444dd0f2644484396a0fa6c8879521fcb309925c47d8309b90e988be955262a7923)
(br 155
(k 7 20 0x8e90e23a3b83ea5a20c3589b09f2d64e46c85b28621e4b8571362a4b305185d21cb50c929c10e5189b12e214488b51432cc8d08790a4081ec338b32d64945185f13627c3e93910a2345386521cad12d050c8d07e1f4652a24948794f043a5ab592f2cc1223295a0ee47ca315b2d41069f89720423421d7d09728cd284915231828c489691523289715a53825d4548c99)
(k 8 31 0x5b827e56a8618c4381dcad29c8113617c4f90612e3d90f0ad2cc2047f09715a16e21e4b9025ac2487f26416e4b92a28a3485b91612e428a316123e13203d8c2154489065643e9312b42b8d909224e3497f2924944aa8a5a85686113e1e85684590f12e1f48f902268514ad1742c2408b54740991452b44f9225ac3b9664942e85f0fe2544284b8fa22c6c84d23a2043d8631461bc7303ea3e10a8e91212e43c23e408975843794912a4942e93523a12e5389691d2d425cb32a423a4b47332447c5649909a2d4518a705b94b11f48c2dcb32449c8b59163245a84b9461662dc5188310222c735141229388b1022d4518c910aa18264871022446308322410e29c3387f1122d44a93f10225c358770b520d4513e214d909715a524268951122646c8b514617c539435c48d))))
(br 142
(br 77
(k 8 25 0x5e8970bd12d2dc8f9390d22966c87b02f55b5045aa46a292714b4cc28c2d42448f2624e4349421844a88513e9b82f4459310c24e4a10fe33c4185330a19c3485d0fa27c5191212e1ac2e85a8f6214b30b706b2f4598938b525c4185d5841ec4392528224a5e8a11124085187b29c28c9987b12325c26e858730ba1fc9391f0a643c1b9331bc1ac40a4a14633851b460c65382b96a0ea43c9f09725428c831372c24295212e48c2e85308f2a43e8cf0ce0852a45e96629c5a95628228227c5092756ca5855a1e1414dca790f01b91a5989e1422050b0a0b06998224169565a8234871ec2349105d0e42dec18b71222844508326e8f80e52535e654998912ce47c5496f0ab175a713333cc1)
(br 67
(br 155
(k 8 26 0x28c11a3384493e28cc112a1a49c81f48305a94643c27966106479521465e85490a0fa23c2b9920a32d4a10b512e27c7b12216a28c6513f1cc0ee11e609562445a86312e12269c4293311a32419c5f16a598428ca1064947b18428c91820c8594652c999730c60ed830ee1ac4684f1222f45a88912a5ac328971bc2663794f0e60aa8594b34e1943b8a7afe1ac5a85192e49ccf09f0f64581eca92a617c2a44f2720ac1ec5b0ba2d44582f8b32149384329c20c6086f2d6224328608672465585b17a18c398b511625c81)
(k 8 25 0x4884f9821fc3487d1922f46c8d395222c5a8570a716e13e6090228a918a78c116e10cab11228a679932d625c54c558a0906494106a990b11a69c9894b4fc1f58b13f51427d272460a62c69f94f2a648d7312e1944cca708f1565b84786114e2dc4487d0a9304b5a3e2d4b30b508329c6096b2c62245588fa1e49c858cf11625d6f0a095b2cc9299319e2dc4b90b3162d44096f24e5fc458ce14e23c11e538a108f4c4c996b16e5845a85747c4b90b1ec5cc9185384fa6622c5a8670fa214a7a3e42cd78cf08f0852cc448c1262878378a711642c5aade0ca4b8398ae2aca3))
(k 8 26 0x25e28c2acc58a32cc6c8a093e2d41d4b702cc8f112558a7ade364358972a425c3914b24e5bccf033cc92cc1d4b70cf27c4b83991a0ea33c6f07519e458b52442ac4f902011e67952224a285111a1d58b122a787b28248c2cc3e8c624607248a6649428c49cb32d418c8107d364156c592f1461ec488a914120433c050b507c3183934a27cc108f05a234a14dc3164785307247c62c0fa22c8f28c28c7b0762462986710a23423cb72d6204910ab4943581f4910a3364559665e8548678b70de5bc8f9425ac3b8970d911625ca30b720c598b55c42842848f086174338a91162d45c4d907d25c648bd06316e2f4a31561eca7)))
(br 147
(br 67
(k 7 22 0x1b2a791a1bc4f95624416e4188a5040c24ccab1069b824a9f8c126217c4583b2b69b85b04614c488ce1ec4cca284597756ca085acb34dc20c8114f58c6509bad620cc995b2a617c53d7f0a61dc4588515c29e27c3f9665dcc195346c24a2448d96633c4cd5b2f42b49686c877494aa86b0fe2f41d84d0de22c7313109b95a5995b1411cc9f97110229ea989b97a26eb5898aea2ca65d3347c5549b91b17f13523)
(br 77
(k 7 21 0x26460d172ea53c365253262cab18a116a504468ab048a864b4af86f0fe2ac6c8b52eab582ac83282234b58a60fe33ca084891a194b30538b1b0a5dd6b16a2dc32a6624a4ccb097a1412c2c18b0ad663c5e9750e658d6f1371662863b9770f6504305331122d63489b89a1566c81b846a665e89b9422d69fa8a27e50d230bbac25943f8b50de1744f96716657c3488d2b62ac9185392363c22ea188a47d55)
(k 8 26 0xa98264651920fa53a8a2a65053709959430abea36166108598995ac48d750be8a2aa82889a13f5f4194b32ca3685f5375c425a329330922d47512d15c0ad25a594815843487b1165bc2ba2e2ee2cca796b0d648ccd94125e4cc8d89f33c25e48cbba364cc6c86f14222c35896a62262338b50f60ee214c10418be1ac3d88b2621bc9795a31a1d5650ae2d6b88a09020b620c99a2e46831aa28ad2a614c3d87f0ea524bc96525e254b326626eb589692e134679551421bc458e61661415158109a65cce93327e304b58baaca4c42357112a8f84c8599630f645c459332865fc8d96e33cbd)))
(k 8 24 0x5084dd3313e25c8b95f2ee20cb79525fc28c5a96e2245bcc113358c284518970c245c1612853310625c5a95211e6c95a1024a8a71ad28a25a9f95504f47c4bd371ad54c5988ba8658c6b52315f46c46d4b1551374b4b5171047aca4b96f1461a4b19232a6bc8045145ad23e2cc5a8598ca46cbf8252a4a2a6622e16a2f8a72542664789f15a48cb196f30a4bca988d13329e8d85b96a1374b47b12d2be4cc5a9232c661545041a5a8b8b291b6546111f2f2ba853cad18145d352444d4b38afaa65c49791f06f0c19656b44fd8d23e489852fe1664a9752365149ca6639826c9113e09e5385b90223c29ca1192a086082058d10629c968b5234508950ea246348890fe2a4ab)))))
(br 133
(br 112
(k 6 24 0x732b6364a492b266928afa46614b494316a29c1cc9f166a285097215a4e4850ad2ee5fc4492319428d4f1394fc28a4f85f1662d45e94f172a985c8a712e5bc5a92316628d2f0568b91cc978990ca204c1)
(br 142
(k 8 27 0x5048b8aca9e508468a136433ca797319a1d4339172662346c88910a3485b8ba3242a4bd09b94228813e6c96e408508ee0d9304b32ce1412a42887710a2d428aa09b208d2f4364b72042b659ca586f48cb097211e1523093326e28c5e8b52cc2846c8f60750a32848722e1f45b88119a10e4d98211e0a12a4338b72f4419490ee2d45999e928284a313e1ec4e4b729c22e2e43ea8a19c3d8cd10a2a42c24794f3045857f2a65bc9fa5626e5bc564a29392ba33ca48b50fa608c908ba7240aca2b628d2d0a113e4cc91)
(k 8 24 0x24446d591162d450ca11524e4b19692469e8891b20792144c828d4f4fc928b7a46224bd0979665dc9097d2e20bd46d6116e26c9595b24a284409432729683697d4542642c6a182656927cc797f14348c5197721e53d1b0b708529e8d95d1464e4b18975942657311b11b53c73136085244a084b55910a8d8892864549f93924a9b84692d20453c6493536446ca78b326e12e214810ce5e83249aa364ccae95b26e12e9c88124a28ca08b90b30be6c88909f48c5653f5142649b93f2fa5142f56110a2043795a6181cc9905b91b18653c7314e1425cab22cc5497d07b504cd0a109b3344887d16a25c518750da134598ad2fa5146c93509f234c1)))
(br 135
(br 100
(k 4 9 0x4cd2f05aa3a9b88708d966618519c24ac8b94f)
(br 151
(k 6 18 0x26627c619712422349a97d2a646c285311312829b8bd05ea6e09e1946190a4fd1d08333c384b701e4b94745595519a4b48d92b1354c4b309117a4d4508598911162f4b91022348a89999a45c959412422648f)
(k 8 31 0x11e2625c953122608632be8f93d2ba0954742369aa92574cd1356745058f14960427c8114926a4d898ae65d415b4745a982334335412ba4f44d881284618692e229214728269c50a922b6b0967306204a293704d8831462dcb3942182598a08fac08479af4cc2dd994748a92b18692811e2ac544b32928e9891365045b8bb96b56c2dd330338c1152a086d15b1f44d95d5f48da4a4ac489752a657cb888d262584d91250d94751701569291b19e1a44485f1862a4cd22a674328b30c123c5151f2429a8912e25cc5c9321251331f5491b25cc6196f10227e5c86096e54c8f9c2133474a5840ad658c474a316e54c8b97d2561a4ae94111a30c4c8e15940d22d43289b22a5f4458912644691f1862a4609731025946c9312b451c9aa5a14111d28ca297d05f3849591b4945046d22a33c598b702b65188b1868e8ab2d61dc8d92b2be2dc368b322a9297215b2e5170d92b44889293254cbd)))
(br 139
(br 92
(k 8 25 0xc09514949582f53f38428d390bd2dcb88668ad94b3324e4bd27a50d4109197a28c708a22eeb585e9233240692f49094f0ea5188b0ba23c488cd0fa5ac429322ba5645b96b26656d2d0bd2240a353c5a95128a144ac96b1224b499a7e8e891ade02f9414949c9592669f86d0de2ac5092b11e47456ca08ae2dd611392ba296a796b1c21f4968cd2b64751f141286b2817ca71522544898b15923c27ea1ac622c5587710653c95851a3e978515332565945849ca5e50c668d94c45f44ac9caca11420c918a147c05f2851d10e2d4548572463a818d1d3641154308e93925e494919432b22ac9eaba2a4a3242384c1)
(k 8 26 0x474558559b208b26c6c8851c2244830810b73856b0d91063284d9394cc16e4098624a24a7088d2d65bc559351924c52d06c885242b088919e304b78619412fa4e49e8cf1825bca7ae62349a91d266324988a11633352f04b8e10fe21c368a11124745bac226c9c89119e4acb7892a8a5e83053901dcc11428e8ad13232470897986408adafa5ad1f03047b0fe4d89298633cb592f15c24a2ac830c64c44d858c9994216e488d908729c304511521b43e85d5844cccd15a264648bd0204b7244c987711a1a44c8ad15625653c5688d1321a455ae61566692d17a47c33d8b0a64852f23c182b08ab11d4e49789115b0e13049292e2b62ac60875132548c328c47c9885e9c29187089c864ab60b7604b88c92721a43f85b12a20d3f204385230ad49414559481124514d913f5cc2051f12f15c2f46499e1c2608a2a6228c5048f11f33543))
(br 152
(k 2 3 0x3249c88d)
(br 156
(k 7 22 0x25ea9ab616e608b3051ab63054527e23e57c979252924fd2312516e4ad2d11d26635e97891a560ce9a85696653c4bd2d14e55840a862fa11a4bcd927e584598aeaa62468e832a3e50d413840be2468e84da3e4b426c8103b2841753f13e29ce10e1324384991522249e86d19a5c9371212f48d88f)
(br 96
(k 6 22 0x41923146c597d122664b79610f619a5749e842a5ea08978854742d86caa624a5845691d204a184f9720b34bd1f05ca3e2acb70938b91226b4ce98d15a5f46688148c97a2a23e9a8a1)
(br 167
(k 4 11 0x1431664d4205530b71b4cc97d15a5bca293f)
(br 162
(k 5 19 0xcd14312b4fca0aba919530a1474c096525a52c9a96f07714e51c9596f2b65696b2c249c4f91f)
(br 177
(k 7 22 0xb9a5e4ac538e126e0812be8a8b92464cca991b30c2c23851524e2b4a389b2a64dc17297a4a9f97a1869a84b8e12565bca9897a4e46cacb3a2c24fc6349ea824dc50a9228229cae9511025d46489923c0c92f4468a726a14625e5c9432364d44f8ab11e4c89b1c28a8ad1423b8244a19531565dc5995b256235352464fc3687f2661d4978508b925e9299a14928250c4fa4a4d4a99b213e8e965)
(k 8 24 0x1b5414fc93afa62c9a8a91355644688111e1412e54325a0e1494cd1252665685caa62fa8e8385812ee1ec4c8cf2be564c596f15a23c999355ac5049392d1024745693319e23d6123e2a61024b86d0c34fc9984b8e62824284093f10a614c98832de93849cb724a918558418ee2dc3f9662a66951d18b2ee519152fa2ca0a3384b32ba4acbe93d23a1dcb907306d16e409491722642caa9923123674850bd28c1861664b4b956c9aa2a1a42e4408914ac5480dc450e65091d564384a486d122474428a72a6668b785ca2a28d4305e95650c5383b8bd11528cb90fa2048e9920731665e9352562348f081123474a097d14623d1f4bc5cc918cd26a2465cd4315f30c4091f46c46d37)))))))))))
(br 146
(br 136
(br 102
(br 155
(k 8 25 0x21e23c458970da5a4bc94d0fa19c4e83126c428510ba2b63b88d08f14e1831ccab0ab58c275430ab48c618478832c41dc33c6086ec08a92641c446846982a78b384329e30c59915246348608969232ac134a908b1a426cb4a9e25c1ecc30972cd7b0ab18628408a509525342a5910522d2918c10672c45984f92f22a48c9d96b3022cc3899110b6642d2b8ab230c878d229c23c970559322a4ac8732462c83484b8855352d2b460c4bd691625e4a090b0b31dc56d610834ec2a49b15750c1a4c34d4264c894103f51434981262474938a6a9e29e968429432353f)
(k 8 21 0x5cc938b48aca925996b22e2e6525230b31322c8ada76132538468a125a29aa18292cc9430fa2dc9b12d6a4b39412aeac89189b14943d1f14e0fa254b31732865642c4b31a456ca48811864bc56d6926642c5998916250d4f06556921ec199902d0e4565572da29cc492d2922862cc369310f629c5d2b5451231424742489b1662ac9d0679561b44e8810b625aa78510e219e4ccb19312844c449c4095615647851302ac8c309925c4551f166b082ac8f0514cc5691f04d95a2b620c8f18610e59a1e1425384da4650ca9))
(br 97
(k 8 20 0x7f0ad4dc5992f22e1161fc1b84d22e2b5230672464c84ca8a418bd1462dc5886c8ee106968a70389662a4274732824b44fca729e13a1664c8a705b1044284e97a1bc2a49f4dc214570f62dc5184fcd910a28c9b03652f29c1d9592861b49187f13620ca484c966224770590730a43692d1525892e15a1120be5484195a49c368a792e408549660fe0e24b93a05490e9b8d62c22084189209e06e4c8ee102474b114b0571629b9171324d96a14514f2cc3e8490ee25c968ad2641d88114e26c8d)
(br 76
(k 6 22 0x4fc15a13e6c84496a938d3ae642c8b80b23e1569994314626e9186309b94b2ac224b5246a289d85d17a1f56104286e49c9f86323e50c568b52849b11e27487897)
(br 77
(br 147
(k 6 18 0x17d14b3262dccf9a7286ac98d3322b2bd87f0ab26ea28508b510ab084193a13a548558b30ce4ec19c9d9634dc9687b09f42c4dd4336418f5641b91f11206e54b2e26eb58adabe9984ccab0ab50549)
(br 142
(k 8 23 0xd908a0ba1423045321611e8f87b08327456c971462c21745988a5488b03b1bc1bd450a901e956608a30e625c5e81eac2182378891f45143e8be9524ec8591f0de148c487d2340de3645588d1668793b19c48c59d7f564364349811521ecb514e0852ac4b8a717a2341a4b10b49522e8ac96e28c5a8879825154f05591e2144b84b85495621e429b20fa918830f61b25a8a096916a2a44a9820521a4da88114e1844b9621821ac2c88512e4682d4a92842a40b4942b88ab30262cbc8d92c6d292355c4b94b56537)
(k 8 20 0x1565b45689d25a296514364afa6e5dc9997116748c8b8d264c8a8a5ab209d15a554319b51a42be27537204969172a411e9683d092274559412aa2d49a8449b2b085a8ba0c12ee5048111a1566ca9a1522dc1a4a12ee5a40975f5412ee0fab698213725cbd06919c2e89b96a0ac8c12ee2189d0e6349150b52a42e89717a56827cc10ba2f4890185371592acc109f1cc538b731222c4e88512e1648d14108d23e1d45392d11233d3728d3b2160a28d2968a13726a4c489709a53429e9b8a5a8aac89b91e059564559315842a42554d28a248548ba0e6448a791a2b25e96213a2aca190b21e51549)))
(k 8 28 0x2a4ab052cb327caf9834dc2ac46a665dc16a59a160b59560ae518850f62fa39837a462044e8cf1160c24f8224b325ca908221649db105595248ca28675040ce5984795247c4e859ac223e2d8b5091952418a61462547711f2345cc4dd0b29648d5905993a1dc4084b91e29e419512920ea1121d425ca93042e85116a2f4ab0bd16a17a4089191243d4508785152c4a8970d61248d08117a2ad611f51d0918b093720d1d15612e3b95925a9d84184f84199e8e89b95626e23ca314b5141355844c537137564a292716e5e51d15a57c5aa6626e9188fa7645c969422c426228229942454598474ab1462b45488f0be6c88d0b24b4248b112e53943)))))
(br 112
(k 8 24 0x58d492661125e97323e514a69b11c75e45085e88e912304abb3629a6c82251d124264474519825c8608a0b26224a294b19a3684dd4d4b42c25c8851561b4449770c321c4d9370b958c28cc115a9f83653f0ab2c6a68b71321f4a4a6a1122b430c448ad5849589b1824085a8b7030d611364383496a146378830c32865385107f2dc8e9721163d8208b711a20c9192e0fa2b65ba7a09f946438ae1323b92b0992b426c5191216e204918ad12e60a2e2cc27c28a0fab08e64f49589b07343ca30762045a8878a31662c24f843a465c4349392b42b59308108143c278495dc2c44083c9664c826d2309f2ccb90398752e62148e93d11a2049f3042044b95f29d0b)
(br 135
(br 149
(k 4 12 0x584cd11a2f4a2a8248c6c866a2e624a897d)
(br 94
(k 5 14 0x59a3a0de61847a92484d90d91c43649911a28c508b1051972a28ad)
(br 108
(k 7 24 0x26c4d4c309f96729a22ca7a8225cc589f14212e174c08a123e57569292166288a90c112e5fcb48731869b859a3613a1f48da6245d1d02ac9b0ea204459330ab2821cc5488127c4e897474b98c32d646c8b90b2c23384b9212c22dc710a796645c919322b41120f25c83493a26e548cd9425f420c644b35044f4a3a928e8a090242c152156439310ab3043787f1028e8571161cc8589513a2b44b89b09b2dc96a9e07d4752f22e2648f)
(br 150
(k 5 13 0xb911f2425ac9991b131534b10b953cb68ad9324dcbe90b)
(br 97
(k 3 5 0x8e8b147c42897)
(br 66
(k 6 31 0xab23658d1d5f42686d2da534dc86f0ee6d4c12c2a08cd1021828f93712e234bc8ad112182508752a25cc58989)
(k 8 28 0x5084f4c0972336b4933146132598a08ce2963e8308cd6a4ce858c598eec78ad03b9690b352d415843357922a25cc11122a4026ca79632ad1d19e57cbb94d0ce6089903794b23657cc094d304664cd2e43989d0775854122a4cca2a9223aa8858ae604d93730448ccd2c24f4bea824d4c495d15a5acb991b2668f88e92309b0479628b8c12d250821c4f8752e4a291b2be224589661365cc1f54f13a69ca29472be5c54907716156d2f01025cab652c999473325e4770672c5370810918a114f56cda9a723660c4fa3a57c8b83f2e4b68892c21d497860a6e334589521822824fca588ea4669c21c9b0c1204274b72e45053709f3343188d28a46cafa3e2b40a21d4b93022b45885a8b68f22b45b9452aa07748d4111a5248da3e51c2e51725ea685e4a5a6e53c46d4923e2753511548531)))))))
(br 133
(k 8 30 0x16211202d89b8ea9c8b50a2509822742e8810fa2cc4e4850b92c4958a74743052711d1dc1234e4b92921e4548b115a1f49912e2829082e291ab25152d12d5341029098609b2d4959431411665849c9a731e5fcaf8ad04b9864ca6e0ea28cb92aa12e9685b8b31326a4bb9632862e4448ad2561d460a461232cc95a5e172479b20ea16a9392f2aa46c9c8ab94b236584618a78ba5249c92f19ea08b12429a813625ca1304cd09389ba5e58ca797110e2848d8cf25cbd0256a08cd2845a98216456889026c9f16e55442943116508ad16628ca4a722643e8a712e1dc5e89d25a30c8d)
(br 142
(k 7 29 0xb1826cad93b23e508b924e3343e88512a2a46c84d91b1b25c4c093b0de1b295956534b08559022b6988bd5042e4a708f939262585411ec9784ed412c6352ad95116a2344e97934e4f4c59314fc364890348cd504cf0d925c2724fc4ba8229c9588da62588c3)
(br 94
(k 5 20 0x13b4e48b91b2662cc9b94529e5592f23e26414650d3f2b2144ad87b11233ca112e1f425cc30c3364b8935)
(br 166
(k 7 24 0x12323e4b40b726c8110a2748f8891b22b648c8f8c314610a4197216a48c559320ab29d1b08da824845ca8613208f204d921c53c96a4e4ac246a098218231622a8d9625e44492755411e2646c8429729697d18221c751234d42644ecc123e50c5189d18646c8d14525a5ccab95911a2c44393b03ba768fa9618223e9199a8b937)
(k 8 30 0x46d5908aada3693d13a1432569d82ac5f52b0b923c8d85c8cd53c234958a317207a9e94257c1425ca86a087509d9365885053b585171666082e4a2aae9780a127222c5b8a71522c517335415444ec5592e22a27ca793f236968ad82acb18418a3284b11821629182e54150c3e89690e8b8b34c428648c9d99a5f49c9614d41f4609b21325a89c86093109d50c50d2f083364398b35049a93349c0b52045688d1122a4be93525e2751710a26409950c832624b4d930c02f50c3046696d28a2869ca8230c4ea2e272ac85094e13250cb513111756d2d0c12cd71123272a485652d0ac9552e28b8ab1412e44b531312ad8732862829393314146c9a8b32569089886089799a2429ea825845055113b5f49c94725a9b81864ed313325a4d294f16654490ae22d4a487d10e1cc4e97d1b2334a588b9212722faa2891a5a25a9885a93a246514cd0e64d44c48d5042c53724e46d1f))))))))
(br 138
(br 85
(k 1 0 0x0)
(br 75
(k 1 0 0x0)
(br 144
(k 6 31 0x1852924acbc91716250411f4f4959752e251c9f91730a1ccb69925195725e33d3b24e146889632b24749889b16e2b460828c708619369d87916e55c6485e9724f49596323a2cc97a1e23cb0923)
(br 172
(k 1 0 0x0)
(br 143
(br 112
(k 1 0 0x0)
(br 147
(k 4 13 0x554a499711a32e2cd1130a4aca89611362b45b8c1)
(br 100
(k 8 24 0x4c414e14eb58bd1128e9174444454d2562044f51b27248ca1851829a4a95b4eca98830ca4b44ea82276589231495b42829ca3a5c847b0e04929a518b123aae84e8bd22e4bc99017c7f0b92222628d90e244a31022364282645ca764c42e9060b928c5396213b29c4686929265cc293710a3789b97d2a2124298851221bc5888113a0ca538991ec02b9465451125e4b53713250c7730c27606511a8884dc650ba254428ee6194609128d770891722455313a20c338810c214c28c4888711d20ca914e1ec4748f08d0ba2749911125a5893e2824bc30c23c871464ad1d2ba264b3)
(k 7 24 0x2a645821c40923286608879312e6bb8632be1432e448d372fa274b588d4ec4596917a05328c4d8a49610b2554833022769883d93a2345e8469662dd1125e23a9c89e91130a4ca82182b681a42dda30fe5c4df888b2a61d3b0b7054a9242a3a1665e8a9a6a07f444b10f25ac27e8e89927628c879691516b4a9935137292a093d1115543ca4623a9798627a4c55d0b945c47498a5a2725391b))))
(k 1 0 0x0))))))
(br 149
(k 6 36 0x3047f26e514bb96916d5bc5e98115a28c29a8797917a26c8927e4e4918b323e4f4e10e121cac91d09b5852114e33c504b0a2e2dea188ba6223a47885a5a2169388ba6a3344b91b)
(br 133
(k 7 23 0x6c84e4ad16a4e82cc4b97f2754d2ce25ea7856a8615a5e890aae05f13690949194484c110e284194a70ad204304534851422f4b91394f40a72652f15a59caa93d2722152d11d13f286a68a754c3049195b25a2157d06f27a1945e8a111265ca78854dc30c598bd14e53561)
(br 161
(br 152
(k 1 0 0x0)
(br 150
(k 1 0 0x0)
(k 8 38 0xc68c084dd4d2445e9922845358549c34826c9f9711b216246c6493f29661953534b695722eaa8938fa62412730c998a31669b9572ee1a43eb324d416a4dd27484b995f2d224e192484c353d1109d96aa882dcb524e284608912051f2ba4f4b18972b20534ad9861ec45a6e26c998791823095509e5a4b595f2a61fca78cf27e12215a618aa93653c4dd9b0fe2dc5c4b3195594a596b2a633d2716f4bcac86191b4d44b84fce12ae4ec5094d0b5444678a32368b864a7a575451552e447827e2ccaf8770f6204c926e594ad8b72c22b45e93d30c4d8b92ba33cac95312e9c86099a51c02ccc949c5b8a32e65a4a78691321a92448d2b6888c1136276324c296915253c9d17a2845348d8a10f63056d09113640a3e2aa9c88fa6a334478b92ba23e9e8cf12ea081429daa2644ab94b22e5249f97708fa2e17a52caf9512ca4dcb794d132296cb8cd2f64fc3c98623c4ba8a54c9a979172564ae93d24e46d23)))
(br 89
(br 75
(k 1 0 0x0)
(br 85
(k 1 0 0x0)
(br 158
(k 5 20 0x11d12a1ec348a90ea48caf8bd14e26c4c8a315a49cb593925e4b51f)
(br 92
(k 6 27 0x182988d90520cc329514746192d13e0b41f95f0618f23a8510b61822248311d2c50f2aa5ac4c8c92724bd1f)
(k 8 26 0x56c53d4b2be48ca99452ea584248b53044c89d15a1868d84f84fc2f53c5183293a4dc3b8ad14b2243a98714b0ca061514d90ad2a43f83099f46c46d7706553c248a593a5a83b8878a913e6187d0ea3982888da9e4284f89d4cc4c4c08618488faa58a790a468618a92be1d45254f0ee292468c2a665ac21c548772d653c593344cc20cc34e4538418a296a1ccb692326421c26cad0ad14e505491371d446c8d11b2a427ea48d92645251d0a727527098955194be832a8a64c9c8492960c314547465236225730988c32442485330e258448a92962b88ea4e1221fc5150f2622145193908f2a4c99510ea49c8716b266262a999313113730d4b08f5dc4c51b1311b4194a08a0a3654cb593307d4752701247d49c3f8a591e30c51985105610328854dc4c88f1464e47706924e11ea28b991d4c44c84911b30d4f0a32f4c944470a3e11e54d2d)))))
(br 83
(k 8 30 0x27e20c7b08618c48823ca927208321c6147b3253111d26624449c832d4106649271f46dc21cc916a1f49c9461065684e93604090e938631363685499a888324409394443188514223c978911464c521014b2742d9371ec4693b29e152388912e60da518518ee88851a42204c91364f4428b715a1e4c31724b51f051a2226c4289915a23e5a93d14b2b62d47b0c94b44446691e13947c1b23d963242564b7474504a69212d623c4c5332ae20c146a68da2d4b194b2e48da2e2ac19497)
(br 143
(br 136
(br 97
(k 8 26 0xd90b7a8a4891d12a0ad4fc5147b26215c348491121b43e91d2d426420c711124cc1cd3707f55cb58850f6548bd14d1492d4548bd1325889d94629626a5a92110a2a42963da6e28c9b06447314653d6f0da18c9898124e4e4a488916f554a59210650e64ec3788905f28c4f96b4dc2c46c88954c2251723416e3d8a4a621a4548a331a112568939328d817c13f54c5327c9b93308346c2046f2a446945014c5f4fc9909915a4882f9362f42a4b12d60992362f9452461cca304c8be2184c96e09120c3e85f0fe28c428cd1b50f0474a30a24c4a993b08e4cc9394b0488ca5aa6e1468d88d8a60ca4c84c90645c29a9b95216a1dc7d04e4870fe1dc65234c9024656889144979170b6174648471222649389b0c64187b16a22c20c6d11a2f45184696e038a1e4186310e45c228691022446488d17a2dc5187b1fc9d)
(br 77
(k 8 28 0x9a11e4394908ba6222e11a23d392961f445c8315b2646683ea9210e20db114117a335955145489888a918c2859d3319aa2a1e14521c548891065251d24e08f5bd4f13926a64cc88731464c4a494b62c1122464391d514246b687b152224a4a9a266a795524ebe9a52d621e1652048b94f26a5b4aa8951461bca9292364c187b5841b4a691d1465a8b795521e9085688f1394cc5188e9520ee2b44589f20c28c670a34ec28c990a916a4d44796f12a604aaad613b284cd0a12d619d270549694cc668832762d50f4dc3642621d96156c9b94903b2242845a9462b41465a8ce2828b88307b2a49d)
(k 8 25 0xad23c0de3284789d26e5349d99a62c3d88727c2848908e10e4181844c9422b424523316274338ee066942264589822b48d0b13242663046f15a2748d95b53c21c9d8830ce2640f4a310253c4e821c649330fe5ac448a093e8e8cd2362649d88e93a5484195a0914743f8990a91620d22a45890f504b589d8de19c244a305f2b4aa93e398a619a28c4c96b0cd23c569160a927c3d854a461dcc09871162243195528a5aca788d11e3044c8fa1822b4398408cd11a3046c8ad2d62655349c2722f8b991e53c28823c5f244b08432d65e850a2e08e9024f91b13a1a4aa86d0810c22a48d8b0a4e09a999174c412298a4618c53420d1d11a1dc4c89d0da4584f8fe2965688929e5a830458a922c253cb998115a2929392207a20d6914613a4285cc1a54f0833654114b4cc5cc5f24e104b089995a3982c53329e668235411464cd39141083334b091b13a142a793245cb7)))
(k 8 25 0x20c5094530a28c468b52a653cb989d2d65845885c84d83e9722d46c8a12be4dc93a76908a90284b720c4cc378a6a465243e8a126c2dd451414dc2625c96b2a6519170a32345ac8b8b72d214c3d8a32d44dd210834d454c652361ccc104c96e21c9f93515a45c9993d25a48ce1053d172dc09b15240a821a45888ea6a23a2896b29e1f43a83494623a8b8993048d91e11b10a2365c85b96249d2129616e3d86ca6e172918771c22a4c313b324051a3a4ccaa96128461a822249894d0909464c4af8e12962a4c925a5a4ad93713e48d3909693156ca09452aa4cca58e119a4dc3995324627d2f))
(k 7 28 0x3b8ad1364b94f10262c3683697215aa2917097a9aab91d11d5e4b38b497958445c39aaa2429b845d2f2ae9a82ac348d92925cc4086517a4dc399534bc4bc9913e26c89020c339562e45b917504b98a310227ca596128e1a414658cab1614dc1a4b713e5e4ac851a92146b98a6aa657caaa7621e12e51a5e22e9f8733044bc7b04ca9a4fc4fca993723a5843d94f4bc364ac8b92aeaaa5a18299897a4e2429e88ea721554e523))))))))))
(br 136
(k 1 0 0x0)
(br 138
(br 157
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 171
(k 1 0 0x0)
(br 92
(br 140
(br 112
(k 1 0 0x0)
(br 102
(k 7 20 0x11e24415650c20d9f1845249112b286969320af4aca18a71665b8309371a42451f0a891f3122ad2f24641494949042654c88353249c82ac912f458cb692f1c42f42dc910ee1c446cc917b4141665e90b20aac84792619257897a1e2869c841a4e47d4112b12b2bc6554910f1064dd2523e20a4898210547d31)
(br 97
(k 8 26 0x59850c7f2424e44bc9312f4f4ad90626c9f91b0b34b401dd2f4b5292825741fd7f27a4854349c15a41a4624646c9384fd2950d4909090a28cbd02f88358c438438a1ac69fa6e1322b42a52d1464f81f45994ab68264654ad24c2682645ba52968ca12214e5e8c1159137214812da3780feb195d08b27c9e92313f49d4311b2cc50cb7093305050a19374b4c90c12d62b4518b72fe5050f17319243c8d95b26e4a5310a18fe24ea995125a236b688114a524b49211464e48797d19248d1f)
(br 156
(k 1 0 0x0)
(br 146
(k 6 18 0x5a4a395642c599410b320ca4859a7aac89490b13e1b49f9411663c83eada08b0831665195d13249d5933a26caf93f13e2bc9ea864b41463c8b30e2084b390b25653937)
(k 8 29 0x992861328d8ac817aacbb2122a09321343682f4996c4c9064932ce84c87921e1025596e13d2641b541047a8222c8f89b14e42cbd11f17ad082e65e8af2966544d969316574b392716e4acb292d102acb2212206d565410c2b1b122362ca1328d9921e47114314e2648288723e26c9b8713421a48584dd2f544ad04bd431325a4a88b31366740f29796e2acbd2ca4dc8f949216132918a18e24f52106d5d42d6564995b457494a6213225e48ca092711b2cc57aba132a189b1434f450d0504ca368f98216f1e4ca96b0ea22caa95324217aa59471414fc9694915e26c959670568a71561b414e829371262cc574851e4bd25a9385382dcbd25e46cc597f49c9b9952565752905e98d08a829322fa3290f15d20c294569a730657cbb947312564b29054c42656d13e42d61))))))
(k 1 0 0x0))
(k 1 0 0x0))))))
(br 140
(br 103
(k 1 0 0x0)
(br 92
(br 130
(br 141
(br 96
(k 7 19 0x8f945059a9e23e0ee23e2ea9e61821cb35bc30d4509a11f30cb74f4504ab11e10a2284495a132ac816649d1f19321cac94f30c518aea56146478a78f20665586189a49828d3d18685824d6913d614b99af2465dc2ccd915d59c2b56d13313447854a6e5649f14516d47c5999a13e334a790b10e1dc4189909f1145196516a2cca1)
(br 102
(k 5 17 0xbaa825dc9c9232ba6842cd85091514bd86f1162b44c86105b966388a1)
(k 8 31 0xc34f44f9632c22844785054f1865849c97536417abba56286908750d94a459c4796d256c285eab211f4f4c90bd4dc17a1c4a194e1dc2985e9261445587312a27c1c48f1322a4518b505a8d95047d0d961417a3c8a95a42eac986316a2a4b48a307d0c31061444f8994f4b707f23c1929e89226e2f8afb0a4884f45e9223241eab21b2193364a08992f52105aaca504c29932b2ae82423e85d26e4e4c311e28c428d92b22dab08ea16e16e6c98526e14c9989b90a5744f9391322a45a9425985dd3d2421244a42493d2f42966c86a3622e830d812c24859d1212cade86042f53923e17a939695dda1121282c6859abaa28648b88c34f4184d91611344c8810c34841329085591e21c488a924e10ab88558de30cbd2241bc27a4a56928a5649b89130c939650c22144095a1862be4dc91116264ae96f11e1841f45e94216e4089988f484484b509f36523)))
(br 161
(br 96
(k 8 26 0x3294504996a5f424c6f18327c9b88f0ca48c3c84f9065684d90a16a112ae9462cc15a49865112144319861832565683a1455949914a15e5b83f89309f1995042a4a5a164fc9b12720c174389862dc5948514a23d3d173145574c196103a6bc4888f05a27ac69b9256194750b4926614988752a64fc9197726e21648c9b93e2cc5b99a2ca1029e8ad1321862d84f45f0ea2dd290b511449c9f1995dc54c94b4a33454d4115f4dc6352147c4fcb08939632a6594918cca669e83a85a23e4f5171c21c12464a49f98d2fa5dc488ba5854519d1e4479b229e4e4e092132a614a29312ea42cb089eab227ace8529b25f4dc965132114a1)
(k 8 28 0x2cc54c1e4b32f442ccd1262ba4084895a16e3085e9320d242c4f8d92242f5650ae97a528b297148c2f45194224e52cba9492ba614ac9532b64dd41123384364a08a50fa5644c8610da95a44a4217b242568770fa5a45a89f0fe244b18d91210de5188f9552a42452328a17a47d271615741f4e12821b2598a594f24e514919210ad3845d091594c3133102484224bd2b617a528a11c217a9186ca4e186309410b3595390a917113927e6195330a388a0aee18413e9f830d412a642c2287513e2bc5e9912cc5a92216e408c294216e47893ab614149c8b8712161066194a2e6ac85b941594504991712b2919454f458412953c711222cc9196f28a284a31c24846687d32413f2b44587f272618cd0af2dd31))
(br 62
(k 1 0 0x0)
(br 102
(k 6 24 0xaf0265412ee54c85829ae62b4439822565588b58423c4d9121264f8579334dc264a709c8ea4a4d092b6045055b0c123e5b895a460c2508bd0895242dcb3)
(br 108
(k 7 21 0x2664ac2154111d60c5382e8ca1664746330237e4dcc992b584186a0a3e0539669c93324222ca305983a29ca12aa26645c6bd231821429ba7a0ca23a3044d2562ccaa91f6b41368e8959392ea6548f96536a2445089b35a60860a7a5542d14563405a1665389e9825842dc4f14a0a1475832aa9c95b23e66448afa1462cc538310a224c9b88906a5e842c304a0a6e53c13d1712a16e2e84194e4ac22e519370e21442f97a2cc70a724796d)
(br 174
(k 6 16 0x6197a14f28d7128a474709410a591d24e514a388fa6e4e5611392f6428a08b32b66b44784f59428eb09292cace83a9422a6c093d3045ec17529142524919332d632575)
(br 100
(k 5 12 0x2461424fcb8a7a22422e9ea620b4149474a358448d4b08917a4f4850854842152b)
(br 76
(k 5 14 0x15e22448ca31660de9089510a23c308ad1c25043a8c1)
(br 89
(k 6 25 0x14b2d65141d45d2522543993916130c4f8b096e6094115228c328a527e4f44e48511e282998a729213d284bd)
(br 181
(k 6 24 0x1a90af474b99592aa674ad8a106f4dc585212824a452cb18a163442c959271fc60d331396042ca569450ca4a57d3043053d0c323a9f81bcad16e5e94914147c5f56d)
(k 8 29 0x1370af53c509412aa29c4492b05789f12910abf96f0af18cb18b71464e4c11316143044a51f22452c8f11f5dc4ad4509889528e1fcd89533325045183ca8a4e4c12ee12a4285111e2e847d2914b4ac5cd395a56102d4a111d2144f5bd1736b4cb83d2aa194c108563452d6d3022243497d56c5d53f24613329e27c579821e49f88b11229c06f10e1149312b1dc4f844986155594308722a63c849c6f15e2d52930464c8505f5b44dd7d11f4fc2bd77054d1f22e5f4b6982b48518499865b4988a229c45ac22c247d5b0c148c5b95a2aa48d4909589392b11d17b4c54b12754c858a312b2829c88ba42b088ea6e4ccc11410754e5850a11124dcba88b2824cc5a96d56c584949332826045b98d1862853f2464f45394913453c538892b622c959612ca16e998c3242504bd08e9821292a6214ac87f2c628ca393922e42c9581da4e6088f15a5f4269815849e88b11229c284908a32f4a5)))))))))))
(br 133
(br 96
(br 102
(k 4 13 0x14227d7327a5f43c93709b21c8e87d166136578b7)
(br 80
(k 7 21 0xa51d495967076364af8a085849c8ea8ba3a0e44dd3d1a750c4984e51d28c0f424c4c93d16a27ca51464d8ac821c9cb06654dc95f1d4b306d63421caf88e9391d57d13316a18c3794122e24c5195f1320ea2649f13619445117095a3a27c7515e26827e5989993e4ad1d09a5044f4a505a05a379430ca288358144b31d452943122132a089308328c7d)
(k 8 33 0x85059543166565a529643c4793727e4bcaf8811520f423c874f4831c209309323cc993f062598a496e165204709368e8428126a18fe2cc7d09923c20cb7604166428439864dc708810fc50c5b8b621e5142887514a4f46189a1263783c87d28c2cc709631462a43985d1221363c95f27c3283e89b13f50c8e96a0d61464789f2b413e7082725686f384979262a448897b160e65195f22e18c4393711d2cc52d3d14326c5b89e89b2642f88f2bc27c8789927a2d43e9670b52cc2bc8f10e2dc528529061e46d0752da14a1b4448518fa1443f8851867083e8e1286634228f21941fcb509a0b51062143c96f14a244752828e85691d17420cb098d13e4aca593910a26c2685d204d9)))
(br 89
(k 8 28 0x11d4a43193f2aa604b892d2c230c3b9212ca29c21452c5b9932d24cc968951466c9651521d420839a423c8af12229e2f5430495390d624ca58a72f4a10a78a32dc8e94a07f2f4528a712930c508a910a8d83c8a33842f44989f27a1b2528a908528c3652d21e2bc24ca14bc4a48eab207d20c8789f11e1b45793207d2642364889f14e2bca597527e50c3896d2a2484afa7a2965e842a72142a28a7afa29e27a4285ea865bca30b991b26e4ac4f93f5643f8c9a665bc389394b425a429861327091d32427c9788910e2843684995e4945191d2d42662dc5e8f227c57842906324cd)
(br 145
(k 6 15 0x2722f4978b70a95644e4acaca1069e8b514527a6489c89b5b426c95ac61465051d12f334514a19712b23345e91d0992bc364b503fa6670852d1d15e3848f49421430d431b23351b)
(k 8 25 0x1922f44f4968a90e12f4a29462a2949412b25944fd1d1591c29285188ea7e6c82f429d392662a44591728226c6c88321e5185e87d23a20c288612961cc459c2564928af23c1c29f8d92522bc969652b417c448bd1c236429c70ada4a427c618c92fa24c41a5a5949b94f4bc2248e89115e56450c9c85e94e518990c320c5a8a5939384b2ad21425cc368870ee25e5e8af2aa474a085ea4a6686185e94250ca28991454a4979590bd3348796e17a8d84f4a190a30ca28708c34e42786103b9464c97313746c35842906116a58870c309e09e4196928a23c368c929c30c9f07926c26c4187311e4aca28a32dc25e538b71365083c85690625e708a78ad46c286a2a5a0a14b49b0792f428cc33641165ba3a0b720ca911b2d4a5))))
(br 135
(br 151
(k 8 28 0x192999615cc3c8ab0c94c4c584c55d129334b58a54dc5b8ad17336422c9989314a324284b74741b25984c95e24c51a4a1252ccc09592820752cd8b2be2c24dd291325dd4902d5950ca604b58ea2a416d5ccbf86552cad8ad1529295f16e4c48b9410de26e558cd146204529820b9a3a6086093266494917122504832aa0565292a645ccd14a2d4aa8a357460830459932928a09b2958b98cd26e4a4c58831512e28e86f2aa1b46ca5a11e282574928b70e22acb31216742cd550ab0712cca50b32842cc5792b3340b32ad2b0b356c9b89291228c5283ea3a14a508a5a2eb186f2f418216a8e8b72ccaf9171021664c9410de2f4bf8c930c2143f86c8c327c559330852bc5b8999820c12bc618d952c292399415bce1)
(br 86
(k 6 30 0xa9b0657d1b31e564b188515e2444c96b1364cca491727e5b49e94725a5f4928d908f2f415ea993f4ac3064cc9596d2a6609c224a9b82bab614a4c4b7)
(br 152
(k 5 24 0x504c79512b68e9a7142b09772b26046c93d15627e709712be51c5b955183256ae8519921528b92d)
(br 100
(k 3 7 0x504a78c323e2644389f)
(br 141
(k 6 18 0x1664b45286f15627cd09850da28c194a79822a65e8770b31824781829e94b2fe5acb09452e2a7a8217a5152b14f16623ea292d3341d353d410815a469)
(br 169
(k 5 19 0x66a52504bb894ac6544c49591c2264ad8a8a66284be92b2424fcc08d9)
(br 102
(k 6 16 0x9b8a11362f44f92d30226412629e948af174af95911d1d49f8a125ab085ba2e4ac1849992b3022648f81a4b32ea2dca39332fa4dc9e95d23e514aa8bd4a541)
(br 76
(k 4 9 0x5244f8a59863845091f06f2f4968a5)
(k 8 25 0x26e4cc28a63c6ca963a977282204be95f27e484aa8c78c18bd27e5f573282524504d90b711d1862d4b31121365e8af14f26e364b08c35a42e660d4b3052914f0a5982479592fa11e2e94510258c2ccbd14f504b89615dc4fca29212e2204ac8b502cc5a8af5cc4d94f474c09493045e94151c2f4578c125a5041821cc5b9411428e86d2aaa7ad692864c9f8a128a60cb09412b230d2545c528504bb97a5b4608a525a958619952da2945b9732ee544a292127e57c9595547c09e94824d4b16a22c4785d106605252d25bc5087d2ba2ba6c84d97a1cc529c223a0a09068b82cd8b1772fa574d92c25145cd374752556c3040a13651d26e22c5a945047ad65549e89b2ee174a0981292624c117b26e634a493f2ba505592be2528f97152c528b0892a825f4b795d384584ac9712eead92b5d43042f4ad88533a24d1d2de504c08832561868b86096e4b45291f0bd384a3)))))))))
(br 141
(k 1 0 0x0)
(br 155
(k 1 0 0x0)
(br 139
(br 151
(k 8 32 0x2849c81c258cbd1425198b2d656c318ad2661ccce98f1522d53f0c93343243795e1469696508117a22c399333641b4ab063156a58c593130c0da9892d20c56d1f16523a9584ccab155286649271863844191f1394c4494a88a315147cbe93310a4f493a5214e9f85e9b21515a4998a327a49c9c93f4741224799a4483653113220c908bd23e16329c98ab62b64b4c32dc15d28c96992146908d92722843252b12b52c3588fa661464182587f29c93840861116568648d91cc13d23a4299218c548e21b24cc23d630d620cb714312d12d62d1f2f661c9c853a961065682dc831b22f48eac616e99986528173584772ee50c4e46f296958b704acab2725746cac628ca093d08e942389331332648f1610b49331b24796e24c5a8be0912843fb76262106c793347c20c24cb50c617c3388f98f1fc998651b228cc305a88f142b18992bc28ce117d484c1)
(br 146
(k 8 25 0x4fcd921c4996923a53cb39430c311d1611c2449711e45688b16a264a711d0692f48f0bd2dc2f4ab0b71462ac538de145364a596316aa08474a32422644189b2865085e85b4e1316254398b70de4a4419434fc4d89911d284bb8932823f86ca562422d4af0a13340708d2bb870a5651cbd27a19a949890ae15e2dcd927e16a61838a86918668949451c21d4ac99d16e918349120732f58916a2466c8630e120c538428a115e56d1d13910a518da06c8a13061fc518930af4ad733726ac2bc5488916a24d8f1368e89e93248caa8bea861022b828d1d384668ad0d91431dcc33042ba56cb59713852d)
(br 156
(k 8 22 0x3184b475324bb852a7a266d09691b213214630ca50ae5e85e95a2dc1e49888511e4ac418989b2484294a124e2424c8e115e1bd6509f9430e1614a30c22bc4fcb297315e47ca79632dd4119a136282674c59812aa2b4a198f242a297119217a324cd31230c47cc4a621b27088f8c30da2bc378a1156334478c915d230a310619228c5494a5a45853115a1bc6c8cd0f2448a7852ad2584c29512ee13330d3115e3341e4891333251d0a08e115eae8ab266114618791421b428ca094f14f1b247c3f93118627a3a484384ad052aba4c8a099a194c1)
(br 143
(k 7 24 0x2ca60827a94a963889905e11e4398f28a4749682bcb49512aab08ad2ee5f4968994ac9083c93f2f45dcc91435fc5945e8c95ac694e12da23a98810e5745954128657d612ee554a29822b44c9a52425c4be96d17a325330b9810e284c1575412ca26456ac25acaf9211c25c4be9552da4b45e8c956c66923)
(k 8 29 0x2ca2ca1b552c6356f2f667cbf87f5cc51894a6210e9999d24e8e9811b2256256498a12be2bc908661562b82bd652c64849393f2b251411d8f165284329550ae15e594a0ab62ca7099d3024d85f52b2b63849f95a2ca53cc30a3029e6490a38444851262514a30de2a43c8d909e184a591e1ac504830afaca2b4c487105f48c378af08f4fcb70a30c9214378a10da1f43249f97a2b85b85e8d927e2294e11248c9b0b73341b25b87f0ee22c9193d07926c0ba528811c2418b519261820c930569225045b86d58cac93f0c33643644515e2c6708a113d48466982a18584618a1aba6093d0d20ee5696b19a324284bd2da4c92d)))))
(br 151
(k 8 20 0x1332862bc85282604b784f8c318f2bc4c8a511629d4b0851a42159d0c149c1cc918a708f14e448aab1a2ccbd0bd4fc15a2ca8e9233049095514e22d390a50892bc51929186594988b31061fc5a857982ae84593f08b29c278650722644189f0fe2d42686115e968a104f8f222c448b512a18c3f85d09f2945582544493e6084794e11e40923090a721cca308915629c85096946619b223a2ca368aa8a51125192108527e4849397a23a9987d06126417a479310fe49c99a522d4c9)
(k 8 29 0xa48b305e89b15e14659a4a284a19332b612a988a510ea08479291b450c3eaca0855052705eaca568a18494ad3049f09f2642ca1f45ea821a44f96e16a2826c9860854cc4ccaf0ce5bc585272b631e59894a9228a478495275ac5b86914215e5ea3a0aea52475610d22646192114149449cad11e15ab596d142ba88e899a9629ca288f14230c5e8992d64fc90aa61824cc182ae9b2604509492862b5390a29433642bcc10d9504305390ad54c2bd1d07f17a6184941f4bd1324396d2a650d3f0bd23d230c789c83f09f24c5a8c30b32dc5796b0fa2551d24660849cc125248cb89495d49093f1165f46c95517a24656a3e15a4fd2d036a724a4c688923a1f4c9))))))))
(br 96
(br 89
(br 146
(k 6 20 0x4795d4ac17a94a5e5dcaf8b715e12eb389911a5f467c9fa8a08f5152312b1dc3645e89495e0f45b8cd4cc59d392422662345dd2f13e474ab14128a4bd27)
(k 8 28 0x9c95e3649e9470c213911e2c92133a5749e8aea965dd531393020dcb589968c16447afa0c61d48f88d16e16c3c89951419a1844882f1324fc6c91e09c95e3648f1d4b38b713f1fc52c9fad65f423e21a8ab68c69a34a4252a593f23a574a785b54b54c998a316e49cbd0a31292425786704b8fa6c93928a25e6696716e30a514918a98fa8f97d05a95e03e5e87d28e4fcae88d0aa91e4e4ad95f33a334b594727e5748eb161944fd3d28a53cb38b724e14b4bd1f5bd4905b09f23e9c9291321f4ac90611e49c1c44ca723b82f43ba921b21d9561495142b5390b61dc5e9272622da8f8df8cd4bc5585e95d504aa8524a293115e1f48916a8e832819c5a9670be144398835244487f0ee4cc8f8fa28cda85592227c5781d2aa1b456a52b08524478fa12e2c893b4616ac893315a25423d0514542c93))
(br 77
(br 176
(k 7 20 0x5f1357f1065b43b92508f524858970ad2862043888f2bc475a12721062f4a2aca09a42823d2b15e4ccd295621623c930378890f22d41ca4a5f4ce88314147c20d052ba106b28ab5e42f41643e9255045686d2ca20c389053642f43985a87d0bd2254b14a2144ccab28625c2f53f14b20c1f45290f5f4694ba90f27e3284b90b23e594a793f15d68ca18912b4474378b50f22948f9552ca5f44190f17d29)
(k 8 22 0x14950c1b44696512350c5e8a391247850c654cc524a09561564191d0a509320c811552c6112a4a5210642cad0fa15e2dc4f45ba521fc2528598134a2166c8be16e6692a1474fc578cd16e216909672be252a591d266388514af0e623cbfa2e1b21c44793f1451cc17a85a92644b68ab5ac87845ca097a2fe28aaf92b23a43c565332bc2dc390bd2829e98f0328ab2f4d90ad07342c9312321451c9994b0b730c515431451b42bd2327a4fc2bc5ea8223a4f84787713e24c618832b5294941cc3354524657d1f))
(k 8 18 0x27225c4484689792e23c829292ac48c4f0971ec364830d91c44a49512f43c4a442c9793329620ca184909e6c9051124f842c8f0f60e64f84f92e4988292910527d2709e9451cc1cd5328625e25523091866408a195907748d2514314c5b50509c84fa5ea98531c4254ad84aa4a8b8224b08e623c5a9461454949c9692624144b81b11a1bc5a84950b254299262ca4bca196912e4c4b795d27a286a292709e48d292bc266979212ca4e4a28671064a43e8930af4151f0a197d2042149287725454c830ba15e3d84a94330645c3daca15e4687d04695e1f4a1925224332495290f624445c7727e5b48292606f24cb688319c2c24997a1025149f88d28cc3)))
(br 102
(k 8 27 0xfe0ca16e4953d33a20ca4832a3e4b42646118129249543092942c685b8ea0912b44cac215a53a8a2f442856a5e13d12d1d46497b27e14a5e84695e52c4289e94e9783f89a5144985393225e4f54309e96629c30afa25e4e4a109796650c3eac22c250cbe9451421fc49b1a17a2b49b05689a20c5393f0c2584648911662f57907b31a1fc5b99d2926842f53d1664b4c789725e9284d8af43c8f050a7a4e4968929361845389e8ee27e4284884bc614b4ad0b324e1357912524c09a9797a24ab095601d8490de264a11250de2f856ade2545984794e49c998538e2578479261664b88512310a29c8793628a29c4987127e6345296921e5bca9927266244584b79665e84c9865f489)
(br 100
(k 7 25 0x2c25bca588d28627c5394229e24623ab094906d2acaf1061ec4494627a9f85094a25e4a84087a1746181b4af11a28cb0932048a964e43f88912a3649393327e5542482fa7a574518a14bcbe8930d915e11e32a8a5985bca5ada2244691d21e4cc1e8952ba1cc34927186284428811f45a82f65796628c1cd612fa24c558479420f4a292710a5e8166a59610ea5944588526643c9393d4bd29)
(br 156
(k 5 16 0x4c4ad91f24656856ac22fa5386327e1d44d8851061fc3c897)
(br 76
(k 3 3 0x30216a40873)
(br 108
(k 8 32 0x8111e5385989e2523796f13f50c1c48d116102578350a22449384bcb30861ec4982318621cb194f10b4a48792715e4b83a8da0af29e30c9393328647d612242cc488a307ab4859aa624aa28519562949189f92f286594a996914a2c65392311a2c2bb95b0a312e24cb288b11a244a984b29e558a589a2524bd6f07b49c23c23d25514ad01643b25c4388b09a234408910912ac528328be214498c31cc0654fc368734945785992e5a48f89114a12e2ac8fa46292b788d26cbd0971362b4b51065d44a8a1)
(br 151
(k 7 26 0x4b44f8af09f224b69250ad28c9a91d2ca1d43f82491a5244b80be2bc64c892ba478a507a5985314249c5a88b071242a185995648c5dd330a108f1c4488ab2046181d4a10fa2c23894611e1ac948c3116224528ab15e3984490a24610c5093f0ca2ee558530af1123981c56924e9483998611e2bcb31872da5185092e5685b8559464b493943186252999212469297a2a643c95)
(br 169
(k 5 15 0x12312e2d45b9651065694f0af4ac4794914227c4a97b)
(k 8 34 0x3d8892462148791f019c5b8731164d84095e1d4af8930ab2243ba4a12ead96907610a2f822d2516e2aca71232d23887909495a4897a08b18624c8294729e4fcad12e5d4b58910fa29c3f85f23e524b287513e4c43891a24643c3f91f13e2b4468568e2204499310da2acb508520c24a48c9f87321e47cad25427e4b85e95e4b43c87f2cc0ea2b618c894941d4850e20c62b8a71261e44fcb31224783293f11e26d6f02d95a528878b716a29c2f96f29e47c1a87103a837494498ab23ca105044cd770e65144595f494bd21e1fc4f8b516e15a27c8291d2665049a94923e2ad5b08924425c4497321627ca4ad214e2b4a526215a418b30a724a5089f8b321647ac2025c9f9029284b82a94224c8f09a0f63897a2423684fc284972f4730a123425c910a75bc4189f8970da27c5a95a2bc0f4428ad48c2f4ad8a12dc2b53107310a448a28972cc2b49514a2aca3)))))))))))
(br 130
(br 96
(br 92
(k 8 31 0x14d2ae2542e86351f2d255c8bac20f4e484986645a8c32fea688f14a1751f0d223e578c9a2e15ea18b724698890afa2ae5488f9576d46743297d30248cc8839242d0898890a9a55cb08a9296c2859cad5b41651fd4d16e6544c8af2143a8514578a293e224558a35845489b242534428954741023789d92a1d4559a110615a4748514a2643285d2fa9c89889f0fe0342a86508ea9a23a9c89a2943a89885a1124e4338b70f4c09450ba214d08c211e2d44a9452c26c855d1f12b09a4cc5494b302554ba89dad6584a692708364c4ed1f35223eb38392b40664089926223d231452763f8a28be29a2fa859211742964ac42a3e5b81fc56a624856d05195e30cb3a2ebc82daab969322514998b5474918952b2554a6aba09511f0ba4d94324e5847352b3526142989392b42d4d0d90f4b691713b47541)
(k 8 30 0xa6898a6e13b4c54317b28a5944c52327659d790ad5f44c42a4ad5b42b5592ba2765342b5372ba56d3d056a629582149e95a9c89c89c9363896b09b8730924ac1da62164ac8a929e4fcba96b2864e44293b0ce20c4faa613948ca189313e4c5270919392ae15a95a7a858449372ac12a8fa8211213b13456ca19572241289ca6e042aaeac94d5b4ad0ad1952101dc4e4952b4478b72ba335450be56c38a2e26e8e84c464a3e2bc468990ee2623882b49e89124e59c9f97147c958991b25a4890575942bd1d21615a9086cab22564c42c9551361dd3908924c24cab2cc2d2324a196d2bc3f8591461944b91d0ea2dc5a8a505449f95b4c4938970ca20c8927a244858933022d4b296607311e598f21364c856ab24e46c88517f11230c578b516e5751715650561))
(br 142
(k 5 20 0xa11725196b0ea214bb89ca9a194468910b72a42e5230c92cc4d89719a1f4448b5)
(br 91
(k 6 27 0x59972334518911522b4ac93527a58c2e5172ba25ca195130c16f2e51f51430d2d0a2a3e47861a7213a5785ca420ad0fe6192b13e29c3d8a52145842b483204558a1)
(br 90
(k 4 14 0xb093a56931172618a90fe25c5388115d324508ab)
(k 8 33 0x10a64891a721cc4d94624696896a622343e851a7a1b43d91f0850492bc36951122172ac84f06e604b58a30e60989592f650d272ca55c4292d534518393022d85c857a62348988b22342e465021917106b689d2645449891726e28c4295726a4b56109fade64c9a92d30228c91ad213a0f645c690c227c969210e61242c8992d62e5392b44c44490225c2465189195a49c4b8892d654c9587310247ca914a2ac07f10e1bc4e52d2da27c449722349e89728c254a71921723e92723e6c84840b62b89d13e19c1246525a2a4ad30c5292b1562426496604fa720d4b9112484b28a9089095294a989f14e2bcae93522e6c87b0da4f44687d12e47c5584d92d246598ad23c2722e428cb30fa49c5589f324548ad2da2348f92d2841450514d49c92d534a1898ada26e11e988611372244dd911322a2ac8a8ada91859ab61261532251f29c29caaa2e2acad282524cd)))))
(br 142
(br 133
(k 8 28 0x8b85a95729e5f4c29472ee5a448926112b7860ac21f4918a90609524286513a0a313e51c3e8c32e60161522994b0e61c44089393e1465a81e91226c9314920c5044d90a0a316a27c930934ac9b8f260861ab648c439721dc968a70224a289b5349188d16a305252de53cb497a16231e304ad87f24e928b510648c4989f29e1365193912a54c4e92e12515e27c2e44794d272a492908f4f4c113d11e3d8499220f2b08730af13d24ca91492c43b8494304895243c9691725e89d0ca4b4b30498b095e1f428c6913e608b93241669c88f11221e4b92328400b2bd3d28a194b789d14e284cd)
(br 89
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 100
(k 6 18 0xb922e58c4a857a9a1ec4385093e55cc184327a4cc418c3098839ada1b460a5e29c4a96513155cc097903d5242bc7b27a2a4a31260479ad0f22353128c9a96b29621539)
(br 139
(k 7 26 0xc32e428cb71260b91c4af24216c469821523d97905c98258c478771620c12523c87728c458b495e4bc24c510b92542d85c94e19446a62136585450c125c186948932d42149d0a31825a4bd05b972b683492915e2744786097a13a4995b0bd4bcc9a7a093304ad97d1862149789d1632dccd051af21469798b0e25f4b78b513a2149893915e2e4a1)
(k 8 28 0x19428c1b5252e4c488d2921444f8955340bd4a441a4a2665589984981e8a64cca093e1125787f06f2141fc8309090a524ab0a593e1fc512e4156a48951f4519822441124d86d06d2dcb10830652ad5b023d492249292d4bc17a9987314620430d371ec254214b9112bc816e6196311e1a49987709b24c5784dad21f4c10b909eab85c9561fcae8a30e611e97a620da2f4428890c328c9d05785c9630e24dc9b16e6084d8931a45192f0ee56cae8650c12f4b50ab11e24c438448b095e2dc22449ad20f2478448525c8609460753045125a2345a89d25e2f4329522842bc6185191e1945589d0e60ca284b48512b64849693513a5b4b78a6a6e4eca797a1469798312654c971611612de244418a1524558c316e1123049513a16e2c47903b56c3484a8a113a548559375a4a98988974bccd))))))
(br 146
(br 133
(br 96
(br 92
(k 6 21 0x10211e2049481ea9a28c5484a44f8a31365688f2da578b35f4318428fe2641fd410b59b2618750891e42bc3f8a32d42d49329214630c5488508a2b47d)
(k 8 22 0x2bc2b91e14c549331861f4514951462c44488308512a1943893717a1f4449a5364076246479212bd570a91121cc5189f0a620c358b12422148d04f937364b501d06e32a4f87d0d959c3644cc735149188507d15e3f82bd4525c246ca91e0ae1cc4294b26628a5e90f2ce27d37021a6eab89b88f51c28665c519670be364430a65ccab8832fe1bc4f8328fe23c8104c89995e3289f12e10a618ab90628c11e4b97a1e56126c12aa08bd0ea2d43c88d1061f444894b3a25c4c9260da1d42bc990e21f43f84d0d25242ee514bfafa57cd297a17ac883693e0fe2543e8992d40d22d4af146ab85048f28a224978631594a4ab90615e1c4194951522d43e86e2661cc5e8570f41790dac299b094ac89f2722a42a4690fa4684792928a27c1fc6d19a2349c8f22be908b397f24cb3))
(br 102
(k 6 19 0xa14dc16657869246124af94d0c22c42bc4b8a12245149c89ca6e37844a5e568ac94e14e3c8918812a43f82342118655c588a70c64c8bd)
(k 8 26 0x15e16cad1421fc4085494625a3a8598fa49c2cc9310a0b09362cc650b928c26e4792e12ea28525452342cc7911715e9489187916655cae86112928a4dc919431021ec9715249c4288d4bc16658c9789795e2e4a291e2781365695e2a4b88b30fa21c978893225042e4a311a1e433abe0be23cab94b24e13c4488b15726ca10b910210a4786b33e63c12c9715a11e0ca428a311a578a929c28c5c9511522bc3d8712be2149e82aa4b9b25688d15f28428c4b94e0b313d4924214623d4556c58ca289797218c9b8a30f22845495b43cbd0ad1420a63693e1022465c8570ca2ccb51320be087146368afa465c8ad0568b524e52d5f0a32254512363cbb8448918d2132b6939252578468990a920d2f0549123649f0a325c172a697709e514939392da5749688d1022649e89f12a2a45694e25e12e1d4588a916a2f4ab89b14e9b84f07327c5c9930ae1fc2a5292ccc3)))
(br 89
(k 1 0 0x0)
(br 139
(br 92
(k 7 22 0x3a97a5182c4a34fc1846508f1443e89195228a538428af146448951321fc2f44c88b25623cb706508530cad0428ca1e4930ad11241810e9f946508878969469885696a0ba141284378b110609c1a84314c178af0b12b430c579122d4112618ad28a254508ca1469586d3640ae5689325e1f41f4c316e504c1)
(k 8 25 0xaca8a28c2f4112bb982504235391425785e8f2214284234c112e4c83e85197a5485792a4bc6c832986126182409450c21772bc30c8d1062a44289725e28430c3989628c8911f1a49089692f3344bc6193216130d3908f1826c95a1862a45e89e9365a82786f0be1e43f8af12f23c5685b04097a23c36499272a289513f2842053108f3345a94e2b63049c86326220cb10bd12e26c9193928221430d7912a2c25089907f2a4504c11625b85a8a0a1e28c4a87f25e0a948c6195e11e8f9af04d88f2f44987927a544b585696a57c448952c24bc23c499821fd3f10f272c985ccbd29c2f4568c13642a4184c12dc1822d4ad28298a5217a0d24fc4c52916125224cbb9826449695a1864189c91a1f41262f24d86525e6087f0af30c8909511f2b4b50518ad2f44696228425c791290512f4619b215e246609411794e49787933457))
(br 92
(k 7 19 0x890d9144504a312f55c17d1f1161462189b1562824c95b16e15a4782654125e28c1e89493e5344d9823124bc519412bc50894828ca690aa08af0d92d43c861a3e2846d03693130d2d039a562bc2c49b0ca28428cab1261366185895a2dcbd)
(k 8 37 0x4f8af09311f10a4d4a384fb026186ca665685a8fe13e604399311dc2f5414a44588d08514b13e58cad0c64acc187711a13699a6e15a3642b29488512916c2883f28a55c3295e22c3c8630e644826c61a525048305491f3045a92b09f26c9f9490fa1dc4388b0fe624a09572da4b4ae9352e21cca2ac21825044f88323c504990630a930c4c88d30627c4992e0ad1121d44c93311e2a44288d304578b526a1fc2bcc32c42d45e8948c112930cad28a5182c2608c35057706d08f12924cc109b25cc18579630c614d350e62525185696a20c989560319820ca9993625cc197315212952cc3146204b70568c11522643eac22249b8c32e64cc409453342bc5689728a1414fcbd2842249f8a316a1e44b87d1b22aa08126cab9712fa4c54d2da2aac59490570c2a28970fa1d4469823344c8a909f1462c4732ee15e5588f1424a8578bd56c1b25783598615a448632b617a305331452ac2bc8f13728d2f)))))
(br 143
(k 6 23 0x2dd6f1824a4969912aa186a0a9a18247842a6a1f42b58122e1729c845cb28bd2e4a99352922257902e57345d310b729c30428a56a629789ca7a49c998b3)
(br 133
(k 8 22 0x578bd2da4b4ac8792d22fe54cd90835e42b48f2ae15a3e88513227a214939293045f5390a1ada4f4b487916a49c9c8990ad30c9789d56c2f82b53d1624bc598b52721f4a70a68478ca5a49992725e29ca993d0fa554892866044e88507328c5a9395244f4c912f0ad1234bc20d43364ad99d3221bc4f8518da2da578a714f15a6186c84295a448918a688713e2745e8978e610ca30ca2d54904f8e64e4b317514a2244994333a214c913f25a534a296f11e0da5793215a4e5271412d22d45b5452fa0f44f9270fa174c10d91122f42b4c15e4b9)
(k 8 26 0x15a16525227c8525e608630e62744c8a30449352b49b95713a17ca0856ada304bd0ad04495a4ec9489930a26d812bc30428cb92c426cb516f3022e4439860ad30c5e8c20c12e41ecc30fa5b89d8568d91cc9f94f26e5149a8b74c4252568ad97a4b8b696f3245bd790c12622de4a44ed2712912d5bd2f13213b20c9888f2fe9c8619312dcad145272b68988ad95a194a292910a2246c89911e4e8c9028cbd15eaa9451261844d839986286b58a1a4e5e427436a721924c89896e0a795e378b730413297a5a5ca2e2ae042a9a268a3192714589750ea2d44c97d03f9822e84497a274b916e1844bd452ca4b42887b12ea48b3))))))))))))))),
(br 135
(br 95
(br 131
(br 132
(k 7 27 0x16a1271f4b10b12ccba8612ba2845b89e98286886ae656d3b1720b516e9d8b32e62e43d86512a3985cb16276a585ca5a5bc4ed132222cea093f13d4ac4b4204a12325bcb595110a444ac94b27a2965c94d21a51d6103ea824fc5e8b72da0e69e8b913e43529)
(br 137
(k 8 28 0x2f44a48e8a8919584475411295641c58118223258aaa02c8a2aa8d5162ce82b529194688549121292a493a4a1aa5c88c85d51d12a494c0a52256218c133262c4596313b5042f89d9aa2522742f9711322c4468d52f2594a096351c26c51d1d3025956f1692ba1aa9d97f2c62348712b2b24ed6111d48c4a5270d52de9686a92d4fc4ec9f92725630432961129354464464d54b4b92845542c54723a8a89d8c99232c654d4701b08719c508e624c136a988610e504d509b1544a587094a8e4e85853b4b49f9660e6494409b73262a69f94927a2a46949d2de2e44945c94948c3552b1254544ec5bd1d4b448c21cd534e204b795b13a938b79572d614754c6a98b1025056d2fe142525733a656c9392b1491415b53b25a48c1cd3d1592daaa82847313a4d82f5532b61ec54d3d2466b4284d53364b57b4a47d)
(br 92
(k 7 25 0x4dc792a25844d85513a164218ad24c3d93f13b58c2a47d05356c1fc6703090e459470591272852b12752cc58508509aa454448939990c24f8959522741269d96a16a3556105926c2c693a961aa3442a92727a4e4889155644a45087510e5842c89b15a1428c92a102274524a112a0ce30915434730a094b2c64f44faa651d6709b222354ba8a492b0fe9d93d12a5844ed81147292868d107b4a523)
(br 142
(k 8 26 0x10d1021fc10210c852841448d05319c5489f0f616a4992515d21a2745098b25a4e4b59670d510d58d272de2a4928ad8a14dc8a87b21c56c4dca12aa27c5489d2ce5bc2cd472b2495830ccaa62749e99b36659c968ad3065ac1423a886382ad85b1169481c51924a4a46a87b282204c189f1662b4549062760f65090d24ab98468b31633542592527a9f89d9a22222ea8693d24a4e4a987b2823552310d142454929230ca588a495109b434b292d26e0854ec4fae24f427d41149224409111512924e83d9a220c468be93d1022929b8d513e588a4ade4948a83989b16227c3d88727e2248a8b32a41e49397515b3542e8a48863669b8c1aca4944ed3d27e2c44fc58d3d24a565930d145424c508b11271fc4287b27e288a0ade0474a54754c2929d8a9a8e5c48894148c7d)
(k 8 26 0x60c359572d624cad95916f4b49b858d0d0caa1a254ab95b27a2349c9371634645e96d1655649b13729a4343fb060bd4644352716e55cb14ec1429d9aa08729693a8212d26e4d9672d660c568adade3446a93f444b9849ca08fe2cc3989311156cb183fade584ac92328e4f5531530a9936ad89303f87354c4992328e9d8a0b06073142a99835646a85b1165cd29056d2925a9d89335610ca59631115bc44a5611154c2a5293662a6d18c121a3445694b25a4ac24d833268a8a994d30664d25)))))
(br 91
(br 132
(k 7 28 0x18526aab8552ea135252ab93323a86894aaa10d25cb527e282438998434854a49d9650b113b4849d10d2d4b18a4a16554bc92d534252aa87b0821842584527e1544393d2c2388a690d2c24a4aa93d1824fcb5877132234438831164acc19132ac08d5943c9a12da574a89852d2564589172aa86963216474999352824b49593f0e2348868a1464266284468a693a9a9612e42e511)
(br 137
(k 7 22 0xa38868ada52242b29ab2a6ab8ab98523a5545715b2d4a08908d12c68a8ada5a4644a5351414ac9f84a45055b55d831152524384389e8ada4254c8a92b232448592aa4d4b593f05e5589490d4cc4a4214b31622a46949d07325c2b8a3aee116559152564fc51c22aa38e62644baa6928c095d15221c999191574548697215b21c1ecb90d21f45a8b119327436842982454d5)
(k 8 25 0x1212b62aecb89085e21aa386b2822acaa91911954c1a48c8372cc4645307d1422ac4ea5a4cc50488a5214d112445590da14c25a9993b22c4aca0a2a232455630534fc1cc4d84da6a554438372a258c9f8330b6a785588aa664ac509633041cca9860a5a4fc8b911274b924a15326c26c4e9665542cd11039936284ab86322e14221cb325c25cd50434944dd0b1531ec2d88b1734fc26d6b0d524a2cd3318124a54c2cc9d0874dcb58928a09aab48c0a7e096b795d152b185548694955c3b93d0d58d6a987b0970bc6888d2222c4298a39292a44ec570b342c18d6b106216928598892b6564a0975162998fa16356c6a9391368a827ea98a62844cc8a8e65a49c89d2e51d)))
(br 106
(br 92
(k 8 27 0x10d01f559102999a711655c4cc5b11547416d5327c4544588724c27d4f2761fc24c8695e1261372b4534fc434584ad44c4344ac9f48c1ec9f8ad1164448e8670da44c9185122e58849846a261628a849ace0a6918468d655856c7b2fe58ca6815a6665c9d97729659c8b893043a52435271172a2918948a215e22c219631824ec5f12d4acc9891a3a4dc0ed190a590e9f88992b21a1443993755ca10918ce2d45590d2240845589f0da21c8c85b12622c3e8b11420e61fc5888b1ec038159234fc142918c21591ed0d04722495)
(br 87
(k 8 25 0x21a21c568b50fa54419c81242274499662c219d231934fc22c510ab30455d7f13f11755c97015a1a508998675ac25d4108c92619ca59474dc4ec464670a9a1a3d850ad62744b4ad92a22a4848695a44454d571a327256d3d18d2ca58cbf96722e5ac58839a965dc60863494494a6852d4d2644a92113a2998b13948d270499660a62463b9872dabf85f0560a66088d1374fc5084c8ad2462cc3f8810ee54c588931ec56c59aae12148c0ac730138f6498b325c24c60c6d03e95a4bad62fe52c3e84b92658c598bbaaea0a9e15718364d8734e2ae2a63d89991a1dc234b88812ba5d4abb262ac4e83d9422c24544751c4cd7f0672ae12ac393313a22c5083765c4984d52549c304c99255ac45451d813263045744c1ec4088b0da4cc25cb10b21fc25cb312924c2cc3f15b21c25c49a4e07e9181f9390b264c3693f2464e84e8a615a1942c84b90e33818ca115a604299392ba44d6b1564551d)
(k 8 34 0xb589709d0c63385325a45413e608f6232c98a88c12324b5391634f48884e8b594b0aa2187d0c614c3f89334e2ad25051d752849293727a27c9c9352160fa2764b926175285330509264cd6b0592041ec7f119214968448aa2b625c5f021c972853f07d20c1ecb10da4541ec9993d2822c49da462ae25c968ad2cc284b50870e62985690d2ae164588ce22a5584947d2220fa5092126a4e49f8892751d01f45992e4e42c85516a4384393a214308890b3204224991162344ccc112a21a589611a422c2546713a2ac8c8532fe0dc9285a85a5192522749693b21a10d1ecc123a508869a7242504508ab15a24cae96625253cbbafe21a1cc4093d1322b44e97907f2cd2521c5fc5986713c21c609231571647709908d2b42ca2a0672cc928570ee3049193f2d6aa8918c10c12852709098250436890a464cc2c93d27e2d658822cad4544f485030aea274b31f513)))
(br 96
(br 171
(k 7 29 0x6551c51cb329e4b4959291722049b15a284079370d62acbb83846715c54c7b2e652c238ad96345c3847712727c15c9b97b0864ac8b94f24e52ca992e040ac6a38558ae2749d92d10d0c6384968864ac9483f88e28e3b8b192e8984a45591544c7089d1721ac9b93912e52c8b0a3a265d4aa9412524e4b293522a2cc3b92726e4ad6f)
(br 181
(k 7 17 0x8d2565544352708345c708b90531c294829a7215349c158af49449c5c8e112e4ad110af1c215e43b061062e4709090c63d8418e1212b9821d0d2ce42cb889a9732b64944d92b4a4a494128e24e84868a2e2c64342152958445c93a76998558a4a524ec3e92b1474ccad9932de49c24a3d927156504469531622bd350aca425a8b910d4242c84352555513)
(br 191
(k 8 30 0x3490e226183434a592b2b644d271062cc708f64ec3858f07b2e42ce44ca127620c572162462cd7712912725d390848f65884e4b92344a51109726c2141f90254c2e49d16724613948c3f92b10660c4a53b2c69398722254c4ecb30e149450492a2627644c928e10af4a4858432a621c5c8ae2cec78ce2ac21a5094d2de4a44c9531064cccb8810ae2745598712e1fc338ee03fa4e4ed232668b8598b510b2e418cad1771dc21c8b13363ca9857843a4e078568af09c3844d95610a1f8568ab2662b82bb2e1728b820d2722e2cc4d82713c53)
(br 201
(k 8 23 0x4249c85cab2384909630ad4ec1ad8314948c26693a5613c10c3a925102264438ca21a28e2c56144c48c45c33a6621c5b5131230c696889a420b914d435334244cce10a115aac8f60b50d22043e92526c19d090ee45c2748713e4189289e9020af51c9d94b22e5dc4fa1a53cac9392a65985c94f15a275111561560fe5790b0d21e4a687b0b21d426465102444388338772e41ac870ab4945985c9271c226c3693e15e8b84c8b31f427c5c95a0ad19c424b90b644c8892527453)
(k 8 26 0x21cb785ca721328a84fa4e25c2e469093a1a9283a8b11f41629286d13e26a5c93624e708535291c20e14349c92b1a24fc90ac22c48514f44449c2984ba264084f90622619cb312926a1950913d1535249f97525661cc196d26e59cb084d89b8c6b19592223842d895a122125992513f06921c58a261664f865c10d4f48c858e12124ac60d13058af64089f17b2cc3188997b1662d8f608d2c42649d04e21a8489f109204425290975dc5596726e2762344f90b21ca7849c670b642c3e91314c8b90602647b44c9fac228eb196510614c19c7f10a10c3584e88e226c39672164e49291113e5dc9b91722da7)))))
(br 136
(k 8 25 0x59a7621d3d13a584ce98b2525644a95502f8894ecaf3761124ec8eb261628c8c98893061649d91908725c91a4e1267089e82c956848aa885232232339530a6b585784ca4e12e48c9b3445c85c89b8b919c3b91709b25c14d2722a26e95859a1212a2ce25d1d27645c4a51924e07e959155fc45c4e495afedd812a59a7a2245c85ca2a0e6688c1a4eab89f8532a6b588e94d2c24a4b993d27e2cc91a4a126708e211d29e49d7f2564fc4b93714b3764ac25d5b55c2b6a98ce27e22431ad610e41825d5715945491ae6129554555232ae2253b15713710e5797f27e2523384ea162acb3093384ad0a995b30622c339152e449c9b15762cb98a6a2e2727089692b4a429ea6ac21c2256a9a9629e56d3d09715754d3f10e07f254579272c24944f49f9511161cd5548c12ead9734245cc630870ae4188b9661155c44fc754747b)
(br 132
(k 1 0 0x0)
(br 146
(br 86
(k 7 23 0x3d9422644f86931a29e4dd4106321453c613021c460cb12420f6b085052729e2144e9230e258458afa1664cd4b12726e4749f8b30124f49199334e584be941242438104af28255ca58610e25d454c8522a9492b0b310e28e10e9aa1a2c451c5a4872842252710d07b21a499332422c44392e8985344d5274344cd5327e45c549473842cc2fe5450d2d64fc59a26384ab0b111d4dd0b)
(k 8 20 0x4fd4704d91351ca9a4e1a44b84846895e2853510d2a691826c3ba2625d610b12ac51d3716712327e535474a48b8328d11131ec4090e04ba4e45caf2464ac418870ce358558508b1534e109d27c1267094b0ce5644d9370c620c29a162522a626c9384d8a890e2d29488b434a10a125449850932484688bd16210e55c9495658424ea992909d19c4a49904ca523e83e906132be8930752f4588438b32ac25c3e94724e4cc558890c24544a8bd1624850d44c0430f23d831ad655c399422f4a09391525d45888b13f1d4339c213665ca58a7a1651c475334dc85))
(k 8 26 0x15e21c969812562aa9484b9a22242bc2bd7348453d3f0551664ad2322a2520ea2144691d0ca55c544b51754a451127454b18474948a2ac8a88a0a3a188188ad95629e9494b25658c938414844f446541139484949574ec4541454d1728688a92116d544c08b308453c5c90d1562ce2e52714d69c2bd6b1841352bd2923245cb183dada5e49588714d11a908a98b95648a9552a2b08458790fa5885048712956c1183dae62ccab92b284ad0ab15a4acc09190d22c42bc8113610e9085090a4544851d0fa2e59303e891ac24ec5889ca2a2249095a0ec9596b31625c16a8e89ca9e2c8832c60654e45ca4e272428b306a1ac5089b1c414d4645fc578a68ce10d2907b69c15e498975ac9d8a9a7e51c2e4869124ac8b894a422acad10d55c2f86d25a70913))))))))
(br 102
(br 91
(br 104
(k 8 27 0x2c90b2de1acc39472b64fcb093910712525c3e8a54b425c3303e26c1584b88655c4e4438ce2e4278af1532164e48384711523c455990590fa4d44791910aba9471531ac328a512d0d6214505552a64649c91a25a94841d2d22a4183593910c4e425c7d306338218aaa8e4dd251532c65e446835a2a48447ac20754dc9c86514a2e44795e39823c9718c29408f664858611cc9490614a52d530529063284f13b1f43d86f0f24d4338af27e18d1b12517241c11a528911328d8528b251c1f52924289858c9b92e46c1f47922a998898485131cca593b0861949983ca4a18c8d93f25216d1f)
(br 92
(k 7 21 0x598968f61249c96927e2c24744693f0f64ec8b83790e4e4968710a26a81e44e88d2242c8772aa2c4154448b32c245c8e9291ec5793f0b60f22c44e86d252478874d48389693f26a1f45892207b26c6514d11423c948b317a45c2a48709f41c9c91d2da144328711332c25543696d0ca44c438b306f1c49493615247c4d86516210c599228a81e49f8b30ee234268650fa4884e8e22bc75)
(br 89
(k 7 23 0x388de2c4179350861d4288670398de448850ca10a22a4490b05e1948b824a3293327223cd525a1cc44a322323a87d25c12e3890e096a924248e8852e24ec3a8512749b25205116204431a4a5242c5192c24a442a821624f84388511e0365249e885224a508c9aa2c4229350ea1944289d13e2944103545d25a0d42a8de16c288690fa1149a8750ca2144d8a518426c1cc9713a5e85284fc970976643d82d22e185192ae27491)
(k 8 25 0x1210164892b64b41cd1947cbc894ae24cc1c55508d1f455c949222c55312116b0f2294535292968c8589214945e53d08923249452ac623e9983eaaa9b8418c60e62a6838a9ac223e448b12428982c490a4a4a49d08e91213a9a8652520de8a92d24a0b094a4693522a11a8994d0c64944546f38211a4b43d91328e1d59d2f21f42da420e6208a08f211f2645e8a520c28e4c87d13e1d42c88d14a5c55506309720cb107312e0d68d90907527c46cbd03091220ca5018473234af09b1623ca321250fa4e4ad9695544287513e12e5345911918425cae8ca0794951523e11a528928da06f12eb091214a1126a8655041e4414cc2328383c92e2242789d2448f))))
(br 87
(br 77
(k 5 20 0x19a261ecc294d2ee27c3986308624c298b32461452512a49c5a8b9)
(br 106
(k 8 28 0x1150f20f20c24a8a911a8ca8210223c8aa7227a4b8504c186125a194b48a90d24e48b96110e47c9513a26459a4a0f62044b89913411e1e571164232a0a3a2c2ac8c688ca3e21cb88690ea2744c8a926a1649e8b34a41847d08d88f08f164a587b29e49c3b8a94652103c85d2ca4e43e91e5882f8b50f24943e89713a2643b8a20861ac478b10f6204b192326610e234408512ae4d408a17c998f6204b314758c1323992e49c1ec4307b54c25d2313ea783289d10e12cc388d24e27c479794841cd1f0871662d8218918e62cc4788208d21c9394d26a4ec8b8c60ca53c1f4972465b41d14712554c9394f0be10c3d8ee2464fc2095b2422cd1305b4dc45c1ecb32ee11c8f85724e51c3e9370be1fc46877018ca522e4d42085d0421e47323c23d3f2a60f64b84796213346ca59530fe49cb182311a25c9f13310c4cd6b05987b51d13464a1)
(k 8 32 0x216a7868a6e1a2199130ba5849f8508c619c48c7b126073284949171521a218c28425d53152384908e61649691723c2648b8821331cd1b09b91e4d4a392d0ba104318ac8894cd630730992854f08d9421e47d1411c20e6508892542a61dc8f0f63388d8a11122a4c2a2610c13250a460f249a4a292236a08a62aa26e508a68632461f42986746c3a89314412e39856c8f4cc2885324646d39091a364684a8929a24d4288530409122551b4f42245096a22611d4cc3a87d0ce384a484cd4154c9d899a1248455d1322a25c56439a5245c4cd4712524c8f08f4e4ad8a7a463283b8898928e651c9d97727e1c22982852518c46c9b92626e4695b11b2a6a6870a721d48b91e8c8509332264e45a8a692648cb90494358f65048f89308e4dc33a36204b3)))
(br 89
(br 106
(br 71
(k 5 16 0x3783aa2647c3993b2ee0cea384f05c8c24381b03aa8e3f83f8b141c8b889a6625c2249d)
(br 75
(k 6 15 0x10c22e588ce8c88b94d494a092906755c13e50a5a093464ab88122e5dca58b1272232909292a410c7d0aca0e4e89e95712d20495)
(k 8 29 0x112a388c85284f5772964cc258a661cb51155fc2e54110b494870b517c2d5370932c43e821c612824a88c93e28413e4182192d2843884653b2e21543393d137224cc8952da27c9291521c40a0e14f06244ca99352840f94b0ea24c368850ce1547b051ca11fd5707b13e2d82964cd4123a4ecd380d04629a9b93f0a113c2847b21c21c41a721429499715941cb39570b68d85c91945c0f6509210ce4e842c8d95308a44c672c607c19c7f32e0faab83714245c2a8b088109521d2d043a36bb8509192c21ac999590e25047b05516c4f4398871028388b846d410ca39840a0e16c8a8861421ec428a088a278ac93a10e275210a12c455c31896a361f43887529a42cad91d2b216227830a5210cbb93929e11c908a126616c2f9260ce27e504d390e16c16c5108365c4e83725245caba6e0ce47c3989326620e3f84727c6f)))
(br 131
(k 8 37 0x4f1bc178a127e44c9d89129619439812a8989d22a154449391360f4a393f2963d93b10a2c21ec6701f2a61983d8c61743487514a2444184a4a11064f8254815f40aa929623f8948849294ec8707110e9b84746f0712844dc8713d4248a91909517a948949362524f8860831fc4a52d1392741fc2f26e19d6f05896558444c2c5610e248d8306b4dc4a4358963062e81622846f1c44284b0661ad530451024b49d9230662c55f32e0ce4f82f1135bc9703d92a26c8e89693e2744b4a1162174b79471225c85948e9024549b88ea2652c1952312327cb504f2de27d1b07f07f2c42749107f65c54d6f03e0dc158308e613e1fc5b23625c8f)
(k 8 28 0x12513e12e2744a8a5122224ad88129a338730671fc4d84f89764c19d3905614c27c54c899260dc9c81b2765dc1589c8e62c64fcafb2e13cb79330b125c25c7f2b64788981cc49aa64848da4a53ccb84f27252c9d81b2160bc3595b0fe13e24c9701b8deaaaae0ce47cb908506746c528b92922448587f45c55ca1089a36284b787f2b64cc478f612627c528a122e5a84284f48529e1144489f1520834f47346c3d8a5935122214a10855a42144b0fe25c5c90e0834a49b95915227409d5313e26ca792d22e1ed47)))
(br 141
(k 5 17 0x1330e610e918949230d62249c8a90ae8392116224c1cc8502c96a528439064944cc4187323c2c4d1)
(k 8 29 0x5889707105893d25237a2609e408bd8f651c494430d61dc4388991e162468630b11025d4b296113a12b26e5888130221c94a4a254830919624ba0e08d23c731535cc2c5330730fe4c8a693b23a48ca092121221c5bc632524b4398a92844948508ca6e1cc288a11c22c4a092106b1328496a07b09114c5a95726e21c1cd632e22c6474812e44696b1362844189d03543a8fa16c4697214d26e399422242449b13911c26c6b2aa1424c884906839250b90d520cb107b2322243b87d1a24942189b16a0fd330849324b85087b0e61644e89521413323e3988d2125c8399361ec448a124a2644191e2461cc4388d0f62746889b0fa2244a46895510e11c9187b454b28971060e6234998359554544b8832d4928992a49f04097a14432826c8f13a1cc428bd2523450708f12410c399291126a84d9522544c94a016c7b49cba96329e234b90fe2145295f0fa29a448418b126c4b85a9324993f)))))
(br 104
(br 91
(br 137
(k 8 31 0x16325a22cab22a10e8f80452ad2547c4b95d2da4748c96510a41ca793f2c61252ac4394224a74a8229e178928e21569e88a8fa20e9589693d2ca21443a761564ed79056afa4ec8ea4209749535054d151f44394f28e2ac9092515d3a42951f07b0af474a14a499847c5597117a2448ea822844950725a64c4848fa7614a99852a7e5e42a47525227e9a8c09828d811247d1555c225631153044d88720e20e2a48d0bd0ea234a392b2764f5790734d4b9)
(br 142
(k 8 24 0x13925d5b09106754d3f0aa2ca4e52d13b272a889d8b92a24849687d091194438f20a554caa9522a62a69f95527654454ad611e1dc4f89b15a2943e8a112e5784b53b27e4589b90718c15a9ca4a06720d1b21614f56c3191728e26e1d2b7a7611ec986b09e94aa0826e4789b1cca385b2ae1ac55aee096419252160e642c41aa62ae41cb913d2de2b283a362aa2ae52a5a12e54d3f58c47c1d5291ec2de9d95716f15e22cc599d294aa89db2e15b1cc2d87b2aaa79530468e64e5471472a6bb8529552d64f4bb85b2a68f82988b4fc28e3284d8ea2948303c8e6294b91294944a4bba3627226e3aa16b981cd534d44dc969412e2484949390c645d150464973a43a479159224a8894a4a1628d8529721ec47d3926a45533)
(k 8 29 0x1792ae2a6888ab23611b1cca11592222b2b0852aba14aa881aca51a4574b108f4f4a089088f214aa8b9a721829a9532d224411a4b8b095329e1323994a9688895745c5cd1f2660854e474a321062a655a7e2c22350709b8ad92ea985b266136e8825d536b49f9210e221c9aa522960d62845783b08a62cb98572f214a3e89ea3e54cb7889122398b10a518c6093f2664d51b4ec3049f8651625acab84d8731d48d88920e464a79630ab11621ca50c14d42949c9594ccb90a50a54ccbb8c127e21c26d2915692915)))
(br 87
(k 8 24 0xab91b0bd2c646c888b113e4744a9565cc0ad3709719c0fa5893a097132899110ad18d61097182222b091f0a646c7b1112ae2acb913b23c2ac919373065c43a9570ab14c9493b08606b1148597926e16cc993b30252c2243c8a644452c9b11e27a3e982276156898990b65e844cb92b448c5494b46d5308b9253044791d1621fca791512e18d3903b8ad494479392360f29391f23a1f45ca6608ba52609370c15ac969272ae2424b44493f2464944a9650ba274408ab44c8c88f11b4742c4992ba2a4a11231110974dc47c5693244c5c97a1ac1e48f0674a4565392362ac25ca52c228473)
(br 85
(k 7 20 0x29821cb944449c9198253cb588302da2a25c5ac8744c59c21c5329428249cc1106246a98938e692855d132844e421c5052716f48c969821c4889370a98deab82986e1133042751126e2b6ab8ee18254cc98661f845491a228e83b91326e15c8ea3617a494529d211a4c820cc123c0a65c8970ad1cc9f0b90c648cb1)
(k 8 23 0x2da4aa0e2728e83991d14c44891a6a3064a515182182999722c4428a112e20c2e4a51290c11ac258298b60e69193324a2144b8a110615920c48c97294544b149c1820b28394f12358c3d93316121cb912e2849113215a1cc3e92d10215a1ec8988714a4e825ca52140ce4b86f0972c4e91320f6488748552824948a8992264587482c4e92947f09d1d24689b9255844f84e8e92a413925d3b0e647821c1cc9195a3789191613c48d3514f58c3f843266294899720b90ee21c33a223a44c8f21d25084ccbb88315c9d9652821a43a49d9020a15bca08a549c4c8274972f42044e87b142265531272a637814aa990b0d21ec57282264670812340ceb1a6e1e42cab191e1024f83789ea46234b93049b))))
(br 96
(br 89
(br 132
(k 8 25 0x26aab883ade46c2bc4386720e27cb68971841845503292d20e2453d2f447d49027aaaa6830aea13a46c309291d48881ecc09425241a50d58421c19ca994127e4b93325a46cb515312e504448810c245c2a827a424fcc09d226a26a3095507f2d44e89f07a19c378812e443427c5c96a4a4aa8751d229e0ca94ac227a8888b86d13a09e5ba3616aa488da160b55853316716e8f90752c4f4c284f89b13a2ac4794122e4fd2111b4a45b4a113d51c2368694d4d42da90a921854f51314942c23653c6f12e26c89a6610e19d1f12123e88846d8522251ca491341cca85583e89b434a091120e205751071071363496a3a485)
(br 137
(k 8 31 0x19450813c7d14925c4793324692850b265bc0d651c3f8812c2524c9a4a2245089d1621ec831412ac2084bab212e494a492308e51c3d83490e5bcaca4208721455043a524cc75034845142194ac8554a4911491595049f91b23e4cc25d3d1252c42387b28eaa813c8735454c2a64fcba949242284b725c585411621423d8928fe266b783f96f46c13cd54d441c5bc7d16c24a4b89d3261ec6a96f27a2668689da4241ca383f8b70c2c382386e3386a8544a386129243a1a5a809c1992e12e439472bc2823e83e90624425c6926a2c43d8429d22d44d50d097282998558b53551506516a1ec4c88f26a282508d51414952d0a114113c2393d2a655c2e85b0ce2444489d11e2dc348810872acb9)
(k 8 28 0x4345792d0a23a49087b0ca2249d8b12521394345c9291021ec9b14f2b41fc5c87b2744e48f10d5bc2d87d05d5291845a9411074b427c6d16e2642645b1124844e94209d90713652c1f50d16a5c86d2844ec892722641f4b10b60ce1f49d0b148421cad11e2785783d96e488aa87d4544345b90a129354a988f15a0dc448969221728686aa3e48c13d112422928a896aca1aab183316227c2d9172ac16a27a1a4439292aa4d93313345c6a894a9e22ea490710748c9683e94215a58a764549708708e54c9989b2ae25c9b94727292883)))
(br 77
(br 137
(br 138
(k 6 19 0x51c8f8b91bb49c709712de2a67490d242242948af8e224a50494a6628e9184cc5aa921471ed291634b4b6b2628e28eaa96130a2fa5550d1620f2998822c22142e48d1d24343eaf24ac1125a85a95a43535)
(br 147
(k 7 19 0x30a92a8e47cad93d2a230a5c8a0a5a2fe5a9232de484494b193d30a2d44396b12e868b693d2d6434bf95b20e55d2912d2ae5fc8386317a264349091624945590d2d615e1ec5a894a1a2743b921086a388220e958869814d42c533)
(k 8 22 0x7726655c15caa93511a2c413cab112b78529022dc494af13a25a4a45096f0e20e29989d0b72ee9d8919d22245550907d4f40f6a790925a24ab39234d42757912b1c24792e2ae284584971123a4928b128290830266c4f0feb797209124a2c2a4a6a0ae65c21c614a44a53b08d2dc4a55713551c90a1a1554a4578432c6484449332824349a9251541a45dca996e18c4c9470b71844a4ab92b0a1584748f614f1ed330c4a529e809e3b8f64ec998bd0d21534a49189d25c4ece11165689e9352341044949d29451c9a9611124785b8a5504294810504ad96f115ab2ae2340c22893558cab21455c1ac3f8868d24b88690a4cc5bd4702b302a08a4a0e11a5c82e52d1840975850d2a647c959412c4b5)))
(br 145
(k 8 32 0x85296544ba9692421a4b099b1215bc5a49d26624495832a5a504a98869724e4245352fe20e8892514a4a4c39150ee59c5a44a55513e54c19315549534a89350d2294968b912210a749412721d290894afe32627c589411d256d15046972578a689f1221947489a93a544a58292c9a1ab288a95e2529c88225a88a4e0fe51c4b55b2de4f45288313353c64c970412de484e915352c3a5772ea26a9c96107d49453d112563d8285270c659cc49772a62c44689f06e2e45789712714cab)
(br 153
(k 8 28 0x5c96a294859671322b29aa925a4a894127a2144ed390534af0de5ad0d2b2544438578431725949c9671045548d067194bf8439d2505271023325949d14213e0de4d450a1a2149c95f282295290b50ca42c21a938ce5d4378a49472b2224409413a42dc8b4240a4a4e1f4849732ca5d50d11ec995f2ce29a9e8e92c24545b92e06749c74ac615e25c29ab493964d2505346749d3710d13710b64d2538412e42cbf95e21c9b8b714d14cb7a9e15e5244088f23e4dc928e1155115534b94b4494848b91c223d2b)
(br 169
(k 8 35 0x8351c838aba764948a93703023b8f64182d2ca01c0998b34659c10632847d7b2746707b52c0b85ec21915376534408ad20c5acc78ee5dc0de418f62b830aae0fe1068fade13a95852c7f41c9ba4e16b1fcac93e21a4dc9592522a52cb711e049c572224f4b392d256b792526e4192e23e2ac2b08113a35827c4e89111a564558a52124197f2ae1bca08b72c24f42752b22a1ac4091111e4b49bac62760f6949721390a541c20c612ca44527276106968a393925a535252564dc5c86b53c4dc338973844a49695e03651c8fab60fe858cd9812524549285728e47c7090907b49c4345788120e1f44310a52c8596f10613a2bc5a8831323f8578b91222b44088f26e2dc5588d27c13e5a89911a2f4478431092dc49caf11f11f2349b86f06f2b693a7624e0de9d8f232610ce119c53)
(k 8 40 0x3a53d51c4192d26a25c26e9081424b84b13221c9a94715610d2134e4dca594134a5dcaa87f10d20cc0ac641c2982b09e1853b13b53c13b484a5ac6888419c212d3a53914f2bc20d250242869812a25a4ac8aba122944ea765bc3d8c64d41597b29613c3f93928244410d594589892eeb19372725041f51108627c2787b20c4dd2d0a3a1a4dca0a4a20e3a44492528e27c3f9412de4448113b15e5585349c49c56d370a64e4b088f26a5cd1513b2e415ea792722223caf9411c218c848431164dca593b4a42e451c9493715e19c93941173294aaa7652c9292d21256c7084347c15f1ac4091515a12e284c791556ca69251721fd634ac2c2b192515e2c6509371022e50b)))))
(br 91
(br 51
(k 5 16 0x4cd151d2112899112424a49e8610c625c8685ca1221492883)
(br 116
(k 5 14 0x15911225c8b9632824849d90927a53c25d2d0b94dc42483)
(k 8 32 0x8e929092f241c9593d326274178910b24849695544c8a88990653cb793b08543421a2b2454aa93d14a8989111632813106534889090592824444591527a1a5070a526e5349a9214ac20e4193303b1ac7d10d0cc25289a4a42c04c2f25c2124a46352c1428480bc97162454318fa494712720fa434530318af21a4845092523c2b24b87d097504424610f651c5048b10a355131064481292a651c5700e1643b8fa14c458550362448a8ab08a83643825ca1036274a544c1790b13c06b53cb183b0564844695e42419424477112898ab1062128388613318c21a488870ea0821dc7d15e2564d4450aa848332720c22992522a2d829455a260c4379530479490d64acab224b79391132440f289a1a11e4343709153c14c5b086aa64cc432222964cd0908b2744f85593b1152bc8b88704f27453c7b11621a8982794a46808f4d5134549589d22252d6314b284b9)))
(br 87
(br 116
(k 5 15 0x4a4aa88d0c2454454b916a16c4b88115622a44890aca12e9c92d)
(br 92
(k 7 20 0x12d4e4ac82b086aaa1e84cd4908d49d150d624e8892911b2460b62988f1e423c91ac60f23089196a07b48ca108d42448c9b87710e2d448c8d23e10e218a11021fcb195615611c4887925a48c938d516a4eca88a127a43455cb0a52424302508c246d130455612f246c9d86911a8995102ad13454998a12962354922e4f444d0d1c2424889370e14e48b)
(k 8 22 0x44c44c22533075424bc92126e42c971131e421c319592f60264495621244c531472ae4843ab6e3845fc9385b15622c01788a3da9e5644307b18c9b93b0928c6b591b0b08c60fd090d523c4dc892ae0438ea085290fa48492847a8222c21cab11a16a8689290d25a484aa9aa0823549114f08f25c5903d8264489aa36899420e10914a46f5271ec458868c65ac4cd3716124690894aae26647823c9719b2c286a2618f4a44693708d18c939a516a308a992344444c8b9232668d95a24e53cb695925210c9092d24a11e709234e44a4b181e4559124a46a856a1a49c96886846a924b53508f64451c3110d175131272d424e94a4638515)))
(br 62
(k 1 0 0x0)
(br 79
(k 8 27 0xa128e848509d214c26a614c99772ae4f488ab24a48d92b24654ca782287f1592224b48691a2d49593d0890b44392929e9386f029a9e58c2b29ba6641cc59770998a64248390e11a918b62121aca105b2ae258164670891fc9e8508ee08c299091ec2ee58c5b05b48cab05a88d1429994723e62cbb9112ae0644490d20e48c5654b22cb902d88d14a49c4447916a29e9489a9165c9212b40fe50906106252224e915648c3d894a5621a2b4770ce55c1992e0a65ac478969062ac3d88b0fe25ce1)
(br 112
(k 5 14 0x9d83fa8e4dc5725664c968b924e14c226478ee09e9c8ab856a264b843)
(k 8 35 0x57424309064948a85b2ce55c04491e46c2282f0ac2985657716b51c409552a257ca78b6112b3847ac60c23595b21c4188b04290e3f89290925a5249e88a84f224aa90d162c984253525a4a4589532564f56f09e84348aaee2792921cad0279421fc4792522a5282945755d131534dc295170de4e407f2949c90621c2f9090d52ae89841ac608d2708f2121985693710921c9681705645cab88624e4ac529490b61c49e98326e24e3783792720c244ad12745c44c5524a3183552721a494bb9470a6142899170b64b5230478a524a22443a2648c9713d22a4a4969d216f2ae8984b48496f0a64a4a68c212c22447953664a78479022349c8bfa463b8272c627a05b4549e9511169a88aa5258c8691108d4b445523272438948be0ee48d4b177212218459231bc44c37a4e0ea2268a91b29e4b4b78ab8660c23b92b2964e4245271fc23c9393b2c652d3711545cb9))))))))
(br 94
(br 89
(br 133
(k 4 11 0x12e444ba89913a55d0926e2b4928b9)
(br 92
(k 6 20 0x9b9352741587320e2041286110e1f44483f8730c252c258e904217c158870d24a84509d1d4114910838dea08ac92d454528af)
(br 61
(k 4 10 0x7f12620e4d89996e16e8f89114a2bca3887)
(br 132
(k 7 27 0x478852a24653d2ae534559772da6545a8a9a3e1a4b289d22e4cc9a84780ca839060d23790a2ac8ba365e446c085244892a21847311e16c269290fa4b49989492e1d44e96e0d241ca38970912dc948614340c09290ca41d3d54c331222049904891f1171fd1b2c453483a9214a45ce9)
(k 8 36 0x25a74816ea098134e6543492d3261c4aa9071072444ba325fcab95913208a505111115d4464b50534a5464a09235941145291121c59539088a3212e968990d223c950a53a4a482749b26e2dca38871574e48d8834a44a4969191573a4af0912a29a8579292ae41c41c8123686a761d2cd874b122a246cb885b11e20c408b2a0e1944b44a5251a546c408930b61fc23c4b8b741c74a820661144708f17c3a4b508f1d257822873102378228b708e1cc7109112e1848a84b21a5249290e25a21aa893f08e254388551322945794715341c748b52361810fe8d90e102b789d08692e488d289825c9b06722a5649f96f41ca39370b646c25cab08e45cb1)))))
(br 87
(br 141
(k 5 19 0x5687b0da2043191f2762243f85c9262742e4e91354243a45692a1d25588f0950532ad3913b2a429513)
(k 8 27 0x25d2528e4fc4c83d2e62dc12e88a764f43185ba661c2548aea262268a93923c15b504ab91725c9d88f3022a69484108926653cb491f2b64643493f38423d39073454488495532ba45c9c92923e4fc8aa220792948a93314c25c4391f44c2445288907617c8a87d11e44c930999c249ca391f0e12222444c88f23e44d2911129e23c791ec384448499228695a2221121628a88892a244498f213a3288888644c9c97212521624aa9839a524b48a8b1a4e2821c256a662744089b91e2ae53c3b8811111ec939154e49713344c298931324d889889925222384bd93b2120b6ae99315b4e44b91e03c44c4505b8b905e0dc4a88124e25c2187f54d771411cc0f4b12ac5048882e5112a25254f0534941e5131274e455a4623e2644e88492a434b509722245c2944e889222939390a693d4948f93f2ac47856d334242664b84b956968a895a2e4e9))
(br 92
(k 8 28 0x1ec1222887b4545888127e4d43c87d0ab2241a83a48393554c8d8da1d2898534674cc0aa3d87527413c4308e03d8de8989b1131561843e907152b891106f0f22748583d8ea1843387d14cb182444e83d1548a86716cb70b719449c9505691149c8b90723e10d2304787955426d150e16142a47d2e2544408379261569a84492a1360f64e8610d2384a090b10224c3e8a208926c4a88f19c2745b0ca0ea2ac156548750e2184a789b2dc8586512aad899a461114544e8952d21742728a95a42c4991b246488e611e4cc339071d22f83c94a10d0455272b2aa93b2c622483833156888838ea0de3293616c3c87d08e4d45285d28e23c8b91b1fc12a3c8a516217c4d89d07d1221ec74a9e41c2ad2307b20e295270a51363a5090791941cc7f06f1562949185b1d2898671dc4cc184488712164448389b1525b85592648c87)
(br 45
(k 4 9 0x444ab23241c435131d249c858e1)
(br 51
(k 8 29 0x23206554cb284325c9690b1621b42f87b06324c25d07083a222c49d0b4a329988ca6a12e1222c5271122d45ba1a0b141c2449d48c5042a84b8ca4788c94a112708a6821d274cc959471334dc54d0724692839814a39aa6b190d30e57c8593528e48cba93916e23d151151511334ecad13a1c425ce10ad2642b4a516e4952926c10d49c2c4499472ea4449692b41c4488f8b19474ed3711127425c731c22940eea987f10e4a44b9234945bc8f94736621c918f60d24c8a991f2dc54d0b26c294e910223c830749361d25894113d4442c48f1412942dd2927e205091291e44651b)
(br 91
(k 7 23 0x3983984794a488970ea4b42aa5348585d0f641c9ca32288aba2a28226c4b88749444c6513f22a11e488e21374b43c93f11e564a487b22a4957913a15a2aa1e42391b1228c88624a2b51f0b897744c9c90723686823d1910d0ab4948da2614aa793922412e568c223214a929d209e25621a8d92d23e28855c8f244245070c23a50911f10912925a244734f44a44f1414642244310e42c3d8ad22a49511)
(k 8 29 0x10a04f214549c22752527611b4945442f91511b29a1049d85f5044794a1c24384a8e214a4895a2aa10e9392324a4f5110e12c42a6479114242947f0912469c81cd133a40aa2da4e8ad5343a89926a2541dc9121256c465150ca15a4284294a0e65a8890570771264ea0e0ee1cc4e9251c244c8496322a8684347317c53454c2886d27420e2890943441c5f09d1329484e8731523d84e91220e89854a2a0a2528fe054d550fe2a92506a2244a89d0ea378969190a2504e91c21942f90d065424428a52042743f88516a43849c9987313c569512e658c41d3b4dc1948f12514a23c2a90912a434919130912b47495609d0fe4189189d22a44cb50fa0fe5284295a0b110a938ad2ac41d090229222741b9330fe3d886246091828a4e8695a2d4548a51274a4408ab226a893720e0f64e8898e14b42749493321a8484e91314a4f4849d213a4b441d3b25221258937222212a68e123c2b50b25c9b)))))))
(br 92
(br 87
(br 138
(k 7 24 0x968b088d0a2604b69733548b9550b74d455cb111f3a430274a4e0d5504ad0e9322554912462c2525290d54dc26a6aa1a2262d45990b26e5b4a589aad68c8569591d22c45487495623c5ba9a030a3eac8911565349495522e48c9b9494e42cc49873246654af94d2964e48b92d25215a505272c2888e1)
(br 89
(k 6 19 0x3a90e0a125251d4f2262369b86708124c55d0d11d142bf840a223022a49c91d22e1392049328e8c81fa7a08753cac94d2261d44f87d28e55c7b354184530b61427488f)
(br 145
(k 6 21 0x1832b642ca3846cad1aa9e86aa6a2eed388da1a28eb3888ac2534c3852d5145c43445cd54a446d6309fa7a3385051149c1ed1f08d15616a56a7252443513)
(k 8 29 0x1d224e6a8a10a7a521b44091930a4448681929214c9681b5334d49e95511a2aa2b645c0ca22d29354a110244456496a8206128436a6a1029e8e63840faa68750a12b64f4d549c1c22047323a0ac309354e41d47093d0a129e6a95214d3548d917117234931ec204ab05bab62044894108d5a44e87d08d0f2568488ca4486a8b11423a4408651262b44692a1d21d48d8a10ba2344988f95a5a8948d52a26043691902a9aa2b54124e4cc9e93b1562545a9352368981ed530d622c8f829a664a4508bd94f07b10c5a8c206b156a990b1169c856c5f08e55c930ad2a61b4549c21532dc99a760932362f85b8d60384453916a15a2d46123e44830844926b188da1212a0f26a935029952368b51d289816c2f9aa0ea498890931fc3587a1132844483c9260f42b0b752d3f))))
(br 89
(br 90
(k 8 33 0x4743a90e0ce2a250449a260d49c91b0a64dcb890913f2820553b11b534504ba94a12a1a449087136bb94b41c23244cc091f2669d82334e61cb389d2ee12ca784d2aa0dc529471421264d86b26e1cd5313742c5585f08732e20e564672364f88889d0872544f8ba0ce1810712a53b04d0c2508838de3f83024990d22a838272aa5645313b1ac1fc3393e2764b4368510e2604b79150d61cc9c91f26a42ca593328e2781bd5757c2043face0fe1b8338be12610cad83714b2942589f0afa7e338c3a6630e899350750e69d8bf8710ce27859d1911b53cb09422824ec398a0a365bc4f94b41c1025291d26a5045092d51c87024cad90e2946710727c8a94f14213eab94b4dc21c2251b12627cb39472ae559aa0812948c8889125648489d12a24d17043a22454e9)
(br 85
(k 7 27 0x13c5b82b0a64f40f89f9121543548f1361120e69a83a88a554479150be22246c711d226c4986b0aa488398139221941592d2524fc4786b14226d5308f16c408236228a11b44086e048a3a5b8d503c1223a92d2821945089b10224c2f84891e10888a2e0329424392311226c489470aa54c7f03f11b0ea474189522047494a22e198b10871aa4f84b47306e23c95)
(br 55
(br 39
(k 5 18 0x4e86a8610ba1a4275752821ac3e9261aa3286d22a2221c43289d22a4484e8f61544549b1152c427535)
(k 8 30 0x7a41c6710722227c1896108a1947316220e45c7f1124e84d90223a20e3ea2a5046a8274652843544989b09a2c44f8c213a1d4444588810ce21c1eaaa3548a8da10714f22e6a889ab250435453d1b2a69483392620e2989b0334ec7f07f4244b5150399aa184b180905a0e48a90e08123621c730b24249d89d0ce8882824ec168875744ed391634448b94b1fc508ba4dc478e925413424c7508894109a1443888119c2986b09316c23c7b0875b41ed8b1135dc19c4b0671d411c370be0aa399aa0ce22846c75284504369232724cc9b8b70f61549e88953c1d49b0d51d21341b9410d21ec408731422dc2a8b09190e224c8f5542dc74a761f41aa338354672363081113b08453c7b22e0c4ca8751d225a2329da2222225acaaa21954b4b4ab20720d2309111b42a856511232aa83988d90e16ca103a8ce8a92a0ea12d44495274a9))
(k 7 18 0x7f1261b49a9550d61cc3285f10225406e3985f07521c3e8450c24cc21d3516e0e22dc369072447b13512a248185750d655c368810fa17ca683508a2545d021cb7554a902f0e652ca51d210e15525a4385f1d42688107a1244a89f93b08c9268394b28e65c4b56312d102b0883a4627e8f843a6a08141d5711b2b2868aea2e0be0ea38aa23f84ec899792964342784341c8f9352660dc9b8b716cd5))))
(br 91
(br 57
(br 69
(k 7 24 0x858ab3544d89d1071aa42cb989f0fa274a48838da276b0aea1043883d8892262749986d282ac86a8ca1569a8999352164b49b94b332445152122825546a915534534a50750753542c9070fa274528651d2282aa86d08f245631192aa26e8a91327a45c9a8ab2760f66a83694a4248d0891561d4b88910b22a43d89e9aa2941d46520e1c43e8e918410b29455907144208710a51561dc359aa4d551)
(k 8 30 0x10d03ba0e508284d51642843b0875541a88395207141c9f059152b1896a161224d89c8d51b441c550ad4dc26e4eca393327a4e4a49415d41e86d0d61848b88708e2b45488a0da82a4e4753364cc9d10707d11e21c7523e0a621955216378a388711a2d8ac81a8439aa50830a120f62a5110e2504444aa8aa1741e53b0871142aa378faa6841c509333543e88395a1aa1a847a9a15c4e86b1071144dad203a8790d4439423545693b2c69a8369071942664890b2725349b94b09a90b2449493729aa9848ada16ccc91d11d0ad44ca6a821545651113325a5248c94126a4dd630911951507921226c4541e5752128f8468fa1228686513a448224911364447488b8d608a1a91b0da4241e5630b20625494d2a2284ab02363ca3e185410b214c5348daaa0c43289b0f627c0ea4394223c4e8e9061584a5))
(br 78
(k 6 19 0x4fc3d8520aa8a68890921a4d49991a14954d2d07b25aa68a98b11e4b185493544c1e48387511a266848849624442d963144584890ca16252841d132842943d)
(br 69
(k 7 21 0x44c5490d1361521e4ad0fa16c329071621b45046a90d27e46c8c96352c2a4529190da27c5891a2765cd390872c644d3509123e4cc868b126a4e4a696d11f29a58c9a889a6614c4f9392b627e8390d564584ab22e4dc8594b4542269983a8a594a1544d4910ac0c87d079354424a58d52b2c0894ade0de5485b2c6a888aa220f22265585b08e2a43d89f16213d44cb1961232354ad1131641e4a51151aa14c9c8471943546b0711f461)
(k 8 23 0xea1112345488f8e90ab44c914540f629a7e2662e8338ca0532447d079156478998998a62d823c43844c8f2ac33a7e2263a43584709e4344788710d2ad150fa07b244b11b4136a991341c13f1e47b0fa086117454670fa4886107923c1e84688e0f23283d8de58c2ee8a8b607b1e43294f0d41c4a99564ec44d072b414c58d3327c22656c7b11341ca104793658c14c8713e3549d84320e10e338ab5341564889b0d615a1a83c8c25842389f9521f43283094d13e4e4b08a90de14c670d533a88889ac64483c88d0ea19411c6706227cb08469622665087d11223ca5))))
(br 85
(br 116
(k 5 12 0xc68a789129a9495914f4fc4e43ca2a0e622a9491b11e89852952246455111112d423509)
(br 71
(k 6 20 0x1128986d12214ca89392a61123b85f3545295b0a91c2a6849a2209e454a894927a4a4969611262a44a90922256c9c94d14a438b390d22c1fd17)
(k 8 26 0xbf8531361ac4a94708d8e645c3591245458d570da29446c5f0ab90d1cc5086b03e1162991b1dc2b44591b0ee17c4493e163236399390dc9f85691b16c08d1dcad13c1525a8751fc1ad6b02c845a2a568790fe2949310d44c1e449c4f13f0ee43450448961222cc8a624e918a902e0a6a889196114a1dd2d183246459630fe10e0ee21c4487f276c997522624eb19151164fc3f04314f21d8704393b24d3702bad6a384386e2762f8438912d64f8898898aa94abb8a9a3e52c4dd6708758c218898fe27c2f9230874fd1b07f12213cb58870de8b80ae498951e4b18a906d1fc48851079226154959612224493f04f1422343b16322c9b91705710c4faae6a832846c7f0ee51c46c5b29221c8fa464fc0ee6aad6112ab89a93f13c2546a88956c224930ad5345d)))
(br 159
(k 1 0 0x0)
(br 77
(br 116
(k 6 17 0x2a44e8870f214c1d44a92728e4cca493d19c3884f079139244459132c651d1511124e5a88389542425415d1511a41c3b89d22224e8486527a3d8548b12940f2a388707919c5291e14a23ca1)
(br 131
(k 7 20 0xf644c2ea0f6478fe244b68ad05719c7503991e1c47908a12623c51d13454294568a68ea23ca388b11a4f4a5ace2f20e60b4cc8a923c330468ea21828e4ac3faa621c8991e1c45303a9429184249323a4ec458a51121d4468ad272464888872d40628a92b2764f44489126e2743993930a1c42b4b5194222938ad2542544a55130a48c8e92715112655cb501c5751d4569222c416aa69424550d)
(k 8 35 0x3988a8568498f22748491d2e25ac3a8ce3847b07a0f63288a91a0cc1ec530512d41cc7111517c2223c90d1622448586b10214c9c88d10c27a3794922a4352317322c29a22a9991109495a9191f19c19c5f0660ce21ace0a68ce58d271c222d370791623854706723a49c888204511ccb89290de1ac770488a68f61e4ad1162042185f16a0de468650a6278a08a8a4611a3d9111264381d5230a69230aa47c3990b2e64a8871ec3b8b51fc19c1d4a688b4444691e03ca2a0cc218650ea27c7b11e0f6468b508f1dc22c871b448c9b9731261543288aac64f49390907f1162b89d16a4485892929450913)))
(br 112
(k 3 3 0x28224e3d939)
(br 90
(k 7 23 0xc197126a4cc8d8611d24349305052d49c8396d2ee46c5306b2041dc430930c28e810d3321c258a106e25a0be49c9ba2a20495874a0e2848691903ca0e8e88f9472e642c9594b236564998ee3984f51b24e64c8a96105a3a495a4610e0ce49abe08724654c9992b2d657c3a9aa17c1685d15a2467481c94126e4e48896715a3a4b5a0ea78888568e22368e9231424648391606724ca784354d0ea1acaf8e642ca391b23a4ac5291f26a4cd09)
(br 138
(k 7 21 0xb124657c568f22f24648f9552ee2b4479392be4745655b5040e63c9230a64383c8ea0ad1bd6114123214c969232724acb091d10e358838919aa1cc5491d0de0f243858aea1d49c92d2c22d8e914b26e4e48e84a53723aa994112b1ec49caa9632c2654a095f24c91a2206f0f23395507323c1d47b2320f4438838532aa2543d88f16c749223062248694b23e1aa9991925248c8b)
(br 51
(k 8 24 0x23c5688b06a12c34881041c5d354792120f2aa841d272124686a8fa0f64e80e62989341cb491f28e4cc59d230c21ac0de3d84b52725648d0756c2b63985f246c584b0ada0e2349e87f26624d6310e4a84e50706b2549196326e5243553d06b2668c820e2187b5750d0be2281bd2707e534999550f62a8a6a6a0ad1e42b5291231f44e88d0baa0e4dca487f0e222c3585b0ee4d4754741ac3d94725611a9987f26a22c31637a46368254464d549c5c4379a706a8e88b2be14c2a9121270c20dc2f84b10e51c2b4736348c93313322491874961246108551295641aa40a5a2749e8531162a4a5)
(br 60
(k 7 21 0x35495a4e554a395b2961aa41c3d92b48c1d23541146aaba26e3a8aea8e64c53d490a387e4ac848958eaa582190e14d17c5741c53d952aa0ea2b44e88f21617c7b0d63981d42b23621c0763d8e623d3310729a1ac7495732a1e822cad12648c355072121ec7489188e5288c92b26e1dc21c8911b48caba6a2960f43091d12621c7f)
(k 8 24 0xf641c369aa0cc2e9390a64440b61ed071d24e4888710a623c42c2550746c46d551a7216555092445244988e2461a85087b2b62284692911e1ec849161aa535350911541ec3a4869220d512aa6853c355274a4b19224241fc5511623d070915541ed3515903fa5222d0706e16c478da02741ca687b08ead8998ee3783a473075234238ad0750f4208710fe1ec9a8b12741cc2a223c732362842586b354238371190de3d80530f6938371bcd510746c46c8d16c20e28407c8f0d66a92326e6155b06d2741548b2a40eaa692307a0fc8907b0509161642a9372662243b86d3547493d24e4ac298ad13a2a4a5))))))))))))
(br 74
(k 1 0 0x0)
(br 91
(br 137
(br 51
(k 6 18 0xa091223e21c4550d15e22cb18590ea1f43081451521a468a09665683790a15a4e88f8891663888a90d2d4244b1)
(k 8 27 0x838b30412a4732421dc9a98110a508839061524480f2294428892c6c99352a6694a11662a4294302358b4953294730e22351b2c210e2cca3a7e1421cc7d0791a458a3214a4584788b11b1162792d13a152908908d24d45887d0f29281ac319424f4284a52bc4ccb49294344344d52d2f21a4c291d2da5540a51e4a11069495911222c9eaba0ca2324488b1621e49a90d16a2451501644188929e58d9315557490844a1a10e9a842a7e2da4748393b08a5749490d2cca10912741e52511a4f45891511621814c7911a41c2191b0a98f25048c8a52ba5549e95724a41cb083b08a3993f1290f22c4b087505e4847b2c62762844783d87621a9a8488a64fc2c95e0861ec6f1192425a8464af14213ca91211214a49d0a50a94548390606a1624788a9220f63e83e8c211a2c8a522c1cc274a12ccad))
(br 49
(k 8 24 0x2b661cb595f26e05e4748b0b64fccb95729613c579bf3560ae8d8284ae9352ea2fea0a3a534ab92d1355842251106bd192ba64caba762ba9e93533a9083087346c485591654fc65d4b1190ca9591524ab18528850fa1e4378910da274276b683994a1eca10a5272448868a649467492ab221aa691525699815e4393d0de52c428894cc276db86d32e3986729a55c8aa3e14214a41cb088921c9685d0ea1b4208550d223c9e8b12aa5645587d13a4945696607328423caf13f2d2704a6a6610a5990712d20c3693522243583)
(br 41
(k 6 19 0x22c7926616c3287d15227c468a88de4841ec8f9064540f222c9e91920e544369211528e85291a1524191e1532b525044a3a8685296602cc7326648454a3a5692d11a4e8b5)
(br 142
(k 8 29 0x25c284911621544f88b23e12e478350fa418508418d6528488da4545cc5293d2b60b4438f627642c12e9d92126a5bc3b92521650821a8e10e1f4a39252164791f19746c25d1709a8f220c8f8439422a44e9120f61125049e90e4348fa6620e5a8548da0438b250850a820c4a89212948a8e6171242434258a94a43316316320c1988b0b64fc3689711e55825c339512a42247d0a92b419c650a920c5588ca5a07c8d84a4a120e5044313316c46c6d0821542a4691291ec1c48f27a27c4fc8d85503e54cae9572721a48889f1124f4850a90da5285693a15a9082d9625982b41d8650d2164109110f23989117322c2842f0660751cc9a89d0972b4888b10fa2443c91e4f4284b50731b43b93f22a2acaf)
(k 7 26 0x2389a87612c15a3994a2823b83e8a90f627c3b8d62ac3693f0429660972946b11213c214438651065587d0b622c4848f0b30a50af2b48f08f224bc95516a274484478af25a5e44b83b166508550610f25c4839692a2554448909425e4ac89d1f4284a083b112614c69750fa0c56d08394a16c2cca113a948b18af0832b4368b3112438411cc10c5988b13a1b42d96215a9c835a6a1c42a5110a14353b13b1061ec91)))))
(br 87
(k 8 32 0x2a24848f9113261649ca3a12e3485529a5b48c822c4b8be9f8509211445053d19344c358e90da18122652c9191728e3296525a5349a9550e625c0a51d093444a889f2821025fc8689f16d46ca110d0fe1445311d08124ca894113e9e8499411422c8264873a42849d0692da4d41e8490b22842a89d28252c898732b4b313f024d614841848703090e509661424589d0d2234aa8791211b44754125a2a67491127a2c559074a424b456d5708c942c991149c55c368632260aa918ee2321dcbf92722624e46d1d13255c2c2ab88d08249d2d0a619c142909d24f4a513508d21625c8b95d24652ca69370ee49c86a424b435851282204b893916244515)
(k 8 30 0x5690e4448914a036119061126509571213a53b2942e8630ea2ac3784495a12c2f88face43488937014a9d9471074753d25a4d419d39464a697f2b2226b0830a2a544268990a393286852aaa20e17f44c528c2554a10b795b2ce5548a94744ce906527a46caaa221124444c9152b48707490e23a90939222275172cc2948b0892aa53424d151dc09b8ce5995b0be0672cc85ace1cc44555246276418838d654d1d2b211c1a84d0ee2847495724e4b84b5271264d4908528ee4e4ac86d22a4449196127a164868550a62ac598888e220c9f))))))))))
(br 131
(br 141
(br 90
(br 132
(k 7 24 0x5ca8229c3a8511324ec5b8939960e619d930cb5bc9f852c608b14ecc194311a49c3b8419262825b89514629c4faaa14b55427d312d257ca088933c27c850cf0a5284584b94ac08732d411728a89d92b232454b887529a21cbd0b888d55408d5553b464ab8a313e2042894308d12a20489889196938b892727a5453f1724549599a24e1ad544b294516e5a42e8852849e88947458d17)
(br 102
(k 8 23 0xb898d0d5332aa97510a1421552843c898a9a264bc93d5c4c28a917a34240a5a14219d450b917a3a89512d12a9c8890b1af25544f94522649c538b11314748ba2a2e2b68146969131c45486131227c348b91022849f88916254d6107908d2aa3888921632c4a8411612e29c80913b1a420d51043906548aa8cb2761dc5b8ea2940a75c43127c2dc518c22a21c811a9d8b187e1843c8a92ce27c8310a42c1696211627c519428c81146a881534898b12a6584509510834752b)
(br 92
(k 7 23 0x868a795f27a2468c9532da2b41e50d17115a54d4527c49d970b35ac4650b1235fc9f88c92d4e45151505296b52c9b850a821bc9192d38665c9f8514c44e51713f25a5443c8a51424c53b22614114d4c4352c24f4a286930e27429d172da4e4899534ac09f04733c65af2665411514f42858d0ad19627c6f2ca1791644f8a35a4544b312359c4f4610e243428c2c82d4c45459322a4e51d)
(k 8 25 0x2a433cad0cf5451d1414641ccb711d64c4748529645458850839a2698829ccf49c2a4a09462542b448d1d10686886856a826584a8a71422cc2547f1064f819e5195a2649888108c90e508b10cb22c4f8659aa2dc27c8312a2f8518a0a26608284b308329c4f98d05a14e588454a722c2768caea282684659452144c81cc4588509a16436899285510d523a2a429c8b2dc224a30b3142678989551d4554c12942aa5988c9062a4538c128a4f416e5289f2844a90d58428c1068c8a3294bd0cb16e16c538a34ac4642689517a45539))))
(br 80
(br 140
(k 7 23 0x31a254328930c229cb892d2ea494688b7a260c25286595a10644c850b72a444c549aa5fc1fc8493e49c22c658a32125882143294e1cc488a311e1aa4b44392919e5286a95266893854a461cc1b496922127535532524ec0da4fa1a4fcb9)
(br 145
(k 7 20 0x13e2522529897212227822af24ec2448307f29442898a4e28a6345c9b5065594cc95135a09f5c44e8b2214228d530414ea88a1aca1946a88519e584419554344a4aa9a200e3025c95211619a4fa4a08b294b10a319619aa2865a822943b8a094e1664f8a91252a2554cf0b935468a3a2aa494599290ee3042cca5125434ad)
(br 102
(k 5 21 0x56406f14627c8597223ad894d4c4ba85993b58428d554b45289910a3441ed2525223c58909)
(br 150
(k 7 24 0x469061fc9584f0ee5285b8b650c478cf14d25233c6589310e1f49f04ea96598678d11551cc49a3a0a532c8b060cb71cc958cf44c4c4aa94528c52c5ba4a1a24a52709111d2965b94e166354a900cab8a6223c269510ea5049106a9222c8a514619e4a821c7327c42c8129e44c27cbc851a9a938858d52a40e63289516623c938754ec282544d88651349b87d2ca5d450c549411025459d0c249d1d08112a5845494f27642c8eb0a4a4b9)
(k 8 24 0x1431525444f94d1162cca58a509523a39852a4a32c9d839a4e214565610b71250b332c28c4284314a5ba3a58429531098ade3449109296e344a91252622dcb988344c21410e92b0228c2c86f3042526089349c2946a93b1825d44a96529a584b91610b799e32d5523a2dc429454243068e8b336e2e4b79272c24c460a6e2c22629597f15214a568912e2a5a8202949f106a09132e21d4178ad08624c7310e1135048b146152aa8911812e429a4c5415bcc9859a9612286abe015c7f32d412262825c8d516e434b1)))))
(br 86
(k 7 27 0x2760ee688cf146528a91721a2b384683c972388528c216e27c5c96207d2e46f46454d1512715510e8ca521524783c85191524a24c8743459894a864ac304454b94e42e48688314e4544592b28614e9488f1662dc910469722469392b2aa22c478b3272454a1a6e24a4f4b39552ca5451d0aaa8234434525252a2819d3b0bd1525388b16689959)
(br 140
(br 92
(k 6 18 0x13127228c9392d2a24ec9192930a4f4b294d1aa294534535312ca48c1e498a824f44353911e29a9493e0f2328b3)
(br 60
(k 6 20 0xf627c5b8810fe18c2dccb12617a4385e92212239849c8321a244a309f1d42625b8b134427c8d0bd19a4488492a0b6234409510ce2c4398851a28984a89310e44c939aa2aa28ccf)
(br 79
(k 5 15 0x6690611a2c4528a711648c9b89319e5044887f61c33927)
(br 103
(k 1 1 0xa5)
(br 58
(k 6 18 0x15232c308711021fc4486f12a2cc6a97f27204328c4683294a254308d108d22c3388f3344ed130bd24c93891)
(br 132
(k 5 13 0x29a0b319c39a761122c66591322c0852f4d88712ea63439a763f8a69464183353b2debf8538cd1961cd27)
(k 8 31 0x5e8244bd2166687f28249c14e28cbd31649c3f8f624c4088b0be32c0859462be5c4a78bd0c64fc3d9a515223cbc94e1dd5522a53419d250419466582b9166687f2c414e589aa11a06a8b122c549533062f4344a305b116a6906116318418de1aa9484f334b70a314e05b9162f49394f1124184292225429ca30b742ccd28224c28c46996122948d20712f40912cc8594f11a14e2d9062dc214a3252262328490b14942c4d50b32544499a3e89e853ccd11a9d9410912dc24a5e92758c6897f44c14d276354832dc7308f0b204699a534a30da204a70a31cc428951aa0cd20ccb11624c13d33451927126418cb0b6214670fe16e8990e0969311a21dc36953252244db8b1a165b98712a1ec9f84f10e19c518810d129e5889d91e13128cbd0b744c28d7f24e0458bd4ed231125944394f29c32c930a59a22447f20ca5)))))))
(br 88
(k 6 24 0x539554e49b92729e4f4a197921a0a75547d0fe534b896908b58424a3ea82254474b90d129434419a4587f17a538c11662445c92712a11a2f45c94524a86a6212520c20cd11e4172539391463b89f)
(br 132
(k 1 0 0x0)
(br 134
(k 4 10 0x418a71661cc458cf17227c3c961)
(br 150
(k 8 27 0x1552f4244654c4a09290a3344ba88b13e3042f46094a0fa548308731163a8d502dcc113224c4e9131aa294910733342dc8f03fa822c8a08d52a42caac8e22c24c5391311a28585c9851d424444c4e4632e4688a54ec2165286d27644c244658430da5b8590d129c2053d0d12a4499060930ee29c6aa8220c518cd2721c45b88f13209a3a93e2b20cd29c478cb14a1fd3b13a33c939130d12a4a189314627d55019ccf27c2e4870f62644184394629c2e53948c8d0282ba9852725c8a31a2262aa91a544598d5474294294b32f25a465941494234aa98929a14a608ba8992aa8a8751aa194564712a2494334bd2523c8334309661dc4f8cb11623c498cf0752e43c91314e4ac95)
(k 7 22 0x4305197a9c963334398790ea1dc3f88b13e33c1c4cb0a749c49c911293043351d1721461252c64199a0b2b78668913446a82b0c21ccb88cb0913044a49f0bd49c2951d06d2e2255390a522c678b94c41554e49488b13e668cf1a22e4a9)))))))))
(br 147
(br 75
(br 95
(k 8 27 0x4744981583f96b073165632460b60d8c106b21458c4315b44c3d90e0372d4284853ae1a44a9a71522045e8c10f62aab59362825fcbd89b2c6c385687f2d6a5844c87246338a28b52c635421d112a62749291521a285a3043ab60bceb87f01e69c1cd3b12654d3913b2b65ec555532462a648c9b2de4dc54d4b11368cb884eb0610e9cb7e2725888e9632725381644a58d24a3e81b0b65ecb19572d652c5894d13268c9f12d23252c86a12098b0669ccd9a32462d4328810f6474a293b21a4389d8d62141cc4fa122c44d82f2de1fc5395320c4752b)
(br 96
(k 8 26 0x1065092525624a528990cb9a358ccb089296ad8454cb2143789186608532caa94b13256c9186f54c2b4918731022344c929256244ad8fa06c27c1ac7310c48d6f17a2c4246284a5ab645492946141294658fe25a24a9b86b2de3544487d60c4b46308686f28c4f96a21a21a2d40ec8714a454ac8bd3064bcad24a1d29683e96f30656c359150fe4bc9492d1aa2f4910ad11510ca30b10fe48c5a8e908743415d2916f2460d815d635045184330641818d374ac15c274ad2849b03996a4c4448bd2ba5643e93d1024b49490d424112d592b1622d513)
(br 94
(k 6 16 0x444a98a509d4945bccd1634544bd1912d44c2764452d4ac23240a1210656c9d8aaaa621497a522120faaa9231261e50d04d8d128c9109d09b58cc18932262449490e1624649f8519225684386f0665bcc19230d62b537)
(br 55
(k 5 23 0x7b0234449810d24d8b110e6a8810b65a93f12244c4c8631a224c334a313e4249487d)
(k 8 27 0x4d89d21a354498772265044a8910c793706a89b46454c15d8f4dd510932744dc1b19537e474ada4612b15c1f04394b0f6224498ae4644290610e5199644c32c2b88660cad30e10e28c3d8d50a524c50843132244c186b0fe1cc6693e06bca515c0ae65a4606c4e95a10c6a9830d61fc8e89b09f334898931e44dcc998322654c9489d4fc2322649495a24c4f9410d613a528730fe33489a5e1aa464a7068a6e354a92124b448c6341066581d91a4d88509a294a98b1102136108269122b80c44e9361ac2d8590ee4e49589511254c418fe23a51891ab61461cc748439422544481e14a2b4468b11022544493923a2829d8994bc2949f08960c19c2652d232354cd0a54fc1422945688121a22442996498544d525a2944e94b27e16c518830ca204a708e88e87524c15c83131434519961964442910d26c54c770cb52c96886a5e27c53a1244cb5)))))
(br 51
(br 95
(br 67
(k 7 18 0x2f49d0d5111274164c12b416c4292a4c44ed0d0419523587f16a3062989b0ad1135544d8ea14133cdf9b70f610cc593133e5fcb79131cc20c4d9320833169da720d608c9f032931274504a910a11a4c4b51120aacc85497a26411a3593618d1ac9f08515a2a4aa889282254431671ed23)
(k 8 27 0xcf155252434418d506f10253442875274388612623441d48d0a725433c7f1820de4c8bd11d0a71bcb112b23a9684fa6e3e8106bd83a8e668dab13708c1596f15129cb194104fb562183c89f13a1bcb187f09c968434544a70e611a460f26588695555c27d6b09d26e4a40d8530561191bd7b0ea3541395b0e60a635a7610627d2b09d18c1f45a84f9313544e8bd182264098b10de0860debd90609f1cd2b2d609d29c632de1f8378752c68993611d48c9694126e2045897b50c041a7627d5543420d292264ad0909c89f26c48c7b2825ac9d85b089282a189c8fe13eb184f87b0b6678a09232b418d2b1232764e4a28b51522b44f8532a66ac1587b07d5ec54c5b2563784d95b0fa5bca185b4dc29a5244087b28a4e4b69192464c4df9b733e5fc9599721209d1f48c88111a5a4ab8cf56c9f25e0bcb793b1cc46426d4144cb9))
(br 90
(br 83
(k 6 18 0x123232988b1a82126a8886a7620424ca313b50c749725544ecbd10d20c2b51309199e3a4a508d16227ccd14d276144668ad0d22048e89894a44cd5)
(k 8 31 0x26e1af24c24d2d0934dc1d8770e62724fccb06f4ecb905b48c254e903b926568918e921c61c890534472e44e93d2de5145688724610e8685ea32294958731090de988e90e921a264678bd2545894614614a678ad20c196498ad90e48c589371d22f4528d555425a5ca262da21a1af3045c98700691af610e1192d22a5044dd5717b5ac958418750feb183783621a2463fade21a09886b061dc1bca306f17221c9589f56c1fc9d86f13e2c82b89914a0ae4f8e644c1bc6a9d226e32c3089886f2e4749131060dec9837a1a26e589260de21a3a5553065bc428892321069182ba6e28ca08498ee56c4397a1bf48c3b8132266ac3989510d24c5e8d64d827d2317a2143a8990ee2244dc8322632c4382f10211ca1850cb928c2464d88119620c6b0b933ccd))
(k 8 25 0x1cc53972254688a919e50c4c88713e33621c5b19a4ecaa8a519620c504a30a991d0a5634cf0ad26c44815c872e40de6089914a63468ab61ac548c19621ec3b8328a31fc2949f03f9364284d8ea1064a82222b451a8a2948d1652f426d550bd21420cd112a5449494e172444d50aaa521c4449631723543a85ca3a27ca899a0872b44f87f13b2e458996918438cb2a64ec434ad92b2a61acaa87d26c4188505c93621cad09f16c27cd11322a448ccd15b2c45ea6e0ca2c43f8518b114e4943c8490912042444194a21cbd03c9026883f8cf1a24688e8a522632c4d846922434b91150cb2b4730a08989152b65249eb0a154529652e40b4b12d64f825585079454b288324a2f53711512d2f4a912914d2e4cd027c74a6e504978f24b49f93b10e0f2529130b6214538a90a88871e4cd35519)))
(br 63
(br 95
(br 142
(k 7 21 0x8c8969aa25a498ca89d8ca9aa4d83ea5212450c87212aa88d04e8a6b48aa95333c0d4298c632a958554a993f64c3584b0b65ac318149492d24e46791958c2185332c2c4830b11723d858d3b25a224468a70c620cac93d13a0e29596b2ae50d830d111243421ca717464c398a914e4bc4ed630a94f49c9452a61ecb794348c2744ed6728655cb596d24a4f49484daa62c4498b52124ac8507d0b62d43986590e4242d46a9362a42a48512920d41)
(k 8 25 0x29a2742e49894b10a454508aaa4a4f4a48555535344b4a59315152b1532265152f08121c25e96a4612d274bc9432924f4a2896972224689254e42245cad212d142959455041cc494208138fa1149d20c20caaa320ea4e4348b113229c3e89b12c1d49c8a11822141d4691725052909b27654c9791124a4a4349432da21cd508309b0b120c3eaaa48ca884311a1eca18bd14e0f6508b90521750d0434b10d25a44487158ca198b2de4c48892d23244c50881172182a088725e4a509))
(br 90
(k 8 30 0xe62243492b2261449d97221c2948e8a584fac61cc4e94105293e34eaa97123a969c714154cd595705087127c3a4868ea3787726ca18871312222e51308e14e2d88e9124fcd50aaa1a1429687714a16c4088910e4fc849112724ac4e8952641c47497a09b2f48310921413e4344349926c288d528644c438b90a11d47498209891d284529aa0ccb794510217c2e90d0ee254418b90b6214930951726784195527609d20c9b2de3549699b0d612c6685303e21c2d84b45348ccb08693607611ccb19e2545494311d21c54ccd14a23a5c83a89527c12a239263a4a3)
(k 8 28 0x1462647487b19e2944889d0ea6ac8ea464944a89f10216c6a86797221c49814cb924a214ca94d2525544c9090c61cc9d89b12665827ca689510e55441a5a28c305291221c453824a3a26474860a1a214246b188709e29cc298d2fe54c8e8cb0b62c65350d1d25544e9aa2264ad252842e4284a33442ca3552d2521142a87519e224658951a24248a88524a5544c8a51466682e44f9294b44c8710a74749c8892222148a8cf12a5b4748d124a554a90d50851063552314a27c8489d982182378bd13b334689620b929c1e4284b914a554429391964d8658499722462d84d8de1ac1d8a711a21c3992d0a64f8474b928c2a63c9a211d1222948a9725483690613628c528a91022e4bd0b914217a528a933d19)))
(br 81
(br 94
(k 6 18 0x1292b44892d2863444d8378b78ca13c3b94b163246c184389b29c54d3f16a21a4a50906f4b48305a2122492b0ad1a2664428e924a3344890d0924acad89327ea2854cd10e22c43492f2b624c53925274294b9)
(br 90
(k 7 26 0x21c56ccb02888e13e21cd395327e4e49799b0dead92b11d2847483aa622968697210e2b4cf15b10ea2821cb92942844c4a293932c748952a62e52309f1d243432c5699e1dc5b0a58cf2aa4b58b0870ec9795312a214468b11024ac1a931212538a28a123a1bc3b8951964fc958a92a669c2a6658a70be27c3b8952868490608721a0ee5c93148c418b15bc29c06c8e8952622649c8834349b1090b94b42a91908114aa8931153554cd)
(k 8 27 0x65142918282a2875123282aa96325615488837a1a6789486792948d5b14525a4f8a0a4a45425e50a12608a59720ad9724348e8d115a5094522a494aa8cb13e2647708e88d1d2494448952ae6794a06f2e4930c185c95a4a48e88d10a252aa8a51e44084a92528441a320870a110654ccb0f6474bba4611a178b1a321361985097255c56c77126b785c8a10922346089d21a1421bc4c99713e56d232c40ca5c85ca325384b4534a7106214929552846789f08e9728c856a962642325689314e6888d16c2544289b14a2b44f88d10e1cc6792d2a409d29c98a464a42052d0ea33ccd)))
(br 95
(k 8 28 0x7e37e37e5088e9192c66a868aaa2525682790a17c930071ac2e41b1820b909d354930591c4428c109b17c13a8e95a25e35b0e1635543c84d29654c569232265a83a8a607e5dc3703e8b509b0fca10a60dc810568b52761443085d1a22245c83a8471e49311a124918810a6214848c11bc13a568b511311c5549511a1c4308d12622046094b2466783885a9452e42985d282204378ad10a48d390962264242187d20c33ca900fd5b26265c9b0509aa1249303f1f41786b19e0b933cc10b6274274b18c18ea8e8b18ba2c60fa9195a21a8493e0ad152a889f0624243c8f62c613a5b5552f24c4218a10a11ac2849313b6fc48cc9b3213a2b58312d2326a915163142a087b0a914c2b65088ca1ad182b43aab660c948d55ec4f49b9312822845553b52c0a69186b27c1ac678ad2524189183d85eb7856d5544c87)
(k 8 29 0x8d15b21a1649494d1dc234ad98265c0ae378c129a5a8a90c12944c82e563152254a99551321f415c9686a9824a4aa89924a21c515370572944286a9525081b0d521a2549889110e4dd190c1232568958408a10e22b44385e14c15c950762a4db853443853076cb8955a44d94f13206cc39832d42565c8b64f81789b1ec4b4898650be2243b825a3787b2b61c42f93653c0768c92d61c5485684913a1442e96a16a2b81bc9f2261983c85e0e23b85b2765c8a508e21c931230a10792d49f1ac34e91ade09b1d25c85a8e22b49290d0b21ac4495908e21a5544d9262262e4951091f413656a322323d99e09f2b25bc969821d25292509f2844a42f092534448772321ac438951524184e846982284928952de264428a93440f6a98570991364b4a58871dccb))))))
(br 159
(br 75
(br 132
(k 6 20 0xaa89892b51410e4ec9794b4c45993a25ea48468ea294294910814548e85e91123a7485151d2844c48eaa62262d4cd12f464254204174912f46091105711c8e88923c47529)
(br 160
(k 6 20 0x928948a14c474852a76474448951492b4548489150b74ec949a21228c8a716216e2949697a0ba5f8a28a2a5a464a98c1112898a2a9e14a262968952d424539)
(br 165
(k 5 17 0x11909888d27a594ac92b334a6a5a4e414e9694a1664089d0b729e85859a222c2518bf)
(br 148
(k 4 8 0xe956c8ca3a0f29593104b54c4e54f)
(br 78
(k 6 19 0x923a2549888e86a262284751d219a9280dd6907c475394b425a888d22264452b08723458c4390b4dc494a52fe166a98ad)
(k 8 24 0x1524795b334b78932168c8cb16a59442c872223045f810b284651d2234538a9474244858ae57c4a88585e91e3448e89915225423ccd29e2d513047a224751905ba3a52858d130cb4445a93929eb094d08f4ec087474a294f132444b30cd2dc5f8c114a292c69aa96833489a5a5145084898232c5190b0e91f45151d1624c4a98b517e2b52f0899112f45f94d18228c6591d1aa4dc32c6f2a6334428b12042f42dc8f08f444568b110215c538a297e5aca692f11d4ec294d50592d442c8e99a9584e53b2d634e978669aa60c37885162474a993715a9285986330633442d2d1532c69b89b8d147456842c8f2a66083799619a5a856d1d11a438a99250cd4647491135433459902097a5a4794923a898538a917a17a4aab210b4dd450568b12a65551d10225e4c45896124a4dd452fd15))))))
(br 63
(br 150
(k 8 32 0x8728e5c85c8870f65548a92509c9721d4951394643487d28a22c6f14a244b785a8a124a4ac48a961021983788c8ea6a85a85097219c4894e23a2045b0a520c4c82320b64ecb913a5a85514a8e9390be5543e92b1221e49304092a2744897a0bd10e599820b34652903f10642c2b8d51263042a4b323c464d10632264bc9d8831a223c3a89921624c454c12342d4254b303e51ca587b0c62442748d0fa23a2442588d24a22c474b9284c385b10614260849a16264514468a2a3a51851a566581e84a8a109e4986124a4542d4b08992f6205130b92a442d4309d4bcaa8b084a89d6344c94d256b783392f2de8494707d2cc4182e51351451d2911d11d2e4d512b2aa3544194752cbf)
(k 8 25 0x8711a5a8792ce5c85ca2623c4188c8fa1474c4d528a2742628c94a1722a65a96128a354478791061f5111390bf44d250b917e2768e88510623c928c128627488ad216a9581025aa724aca288a91a2742d9250f220c4c87d32c94859c4ed1d30a594a395928a4c4b924a35424d130f223a3e8830b529447929256a082ccb928229c2c92b1062943e8989aa22a5f95929e4954b13911a488a114b0b311544c4ed192e4a9891153474aa8831310fa256a593a1412fcb78a151417a989452ca24c958c10b61665c91e4a509))
(br 81
(k 8 26 0x44428a50a3a4542124554513a29c5e8a094a5a82d53125e52c9c88154c2848f24a06691e56ca78912f45a91d2962b45ba3224a4652911903e8de4e4a88a522a8e94d2ca5644e54116254c23a5aa624f42852f25629e9485091e2325b8b185a90e28423c4f25e11c5b8ad30e58495a1610e4642853125e2449492b4244545a85b9424e45e8a505b096b164649c8de142948a50f65cca190e61c2844c49596aa585091e1189784388ea621bcb51424ac9483344a9422d442d4b2e623a8a802c8712ab78a5a8614247845a7223a5385a8ce14e95a5a258848a11192965a90b1d250c2845a8b292207c4a85aa564e423a5a19c2848f17cb9)
(k 8 31 0x16e07100faca4640b631a7251cb929c509250912943545d09d11c74a5a22a448a194706a87e418e914221c3a96a2c69b86f132254234338a59066585a9391524dc3787524c50ca39150a528a214b7132494948a13442e4498be0419aa8c93928a0be9b89d1425888a8aaa325685c913252494588ad1426084393904c55f28a5acd9843952a18a115a4bca094d28e21614ea386095a2a450ac615b51d7313914cb914b4642848109314b4b53b054a72b092509510e22a42d1d1422b5131320b94c4508851474bd0907d20c2e42e51d4a44b44c55f29a4a4455431131d4b089927652c428691065544a8a13541634e4b91422b4af94724a5542a5131061263e85ca962149d2fc3345b8898f205b29cb90be3048f))))
(br 81
(br 177
(br 132
(k 7 21 0x14512b22e5242f5312d48e854d152da585411d20a5a5e54d470de5044b88314d2f4659490b945c8ea3217251cab8a109f5044b52b28633c8f08a9453048d0988a125e3993a23a0b6a398528651495a7a1724744195d1314f43088528a25ca988f0fa3a51107f15351c2d54b11a33c8ea1a25654d55)
(br 138
(k 7 28 0xa990d04b8cd23c398b725a52c4b4cb464ca886aba2b446451d612e4748a3a9256cab896a861a240897a8a26295868d39292554a1a9a16a2e440a2212f52d17047a32928a29530b52e49287d2aa56ca18ad1024e5410975645044b9552a65151d)
(k 8 23 0x6091d4c4a28cd15a3a4b09171312e4514514cd1121348b8a92de2aa40867a3a2b4748b948c4c50d28209e9725d4b099524a5545bb022f48e89719a8c8445552344744090d19a2e4a292224a4744351916e2e46302c5453345c9a22a651c568b911610e4191e24a1ccae9391d21c43c85e89d3340e6508cd4744a89909d2344ac7489b2a44784c99609711aa28a124a264c111d14526c7496a09d1232223e8711112b2b088f0aa9893d0d12a45e8e90972549112f216182918791964f412f11ea289f2fa32c5b92e9295d15216e6685e93a0fa5991d12a2d4a512312f2f4af96528e2948b94910b2a224aa0911122a291d0bd2743c8a491a3a4538b52048c82a52b0792ea8e86711e5945e88e94a254514911a24f448c9f14344453d191612325046886713e4f42a86f0f413a27c27c312d44a8a5a323445e9574c46b43286333421d392e52d)))
(br 145
(k 6 18 0x1710b94c4514ad96f2ee69438a56161304910a8871222524b08e912a2d4831422349d12516f514cd0888e9514274d69772cab789725eaa80835549293a5c4a288d172988e94e454d191672dea790d)
(k 8 31 0x8e8b92d428416650a3a344ac8cb14342c6089f14a4c40de5c8a91323446589f19e2946684bb3e5cc53a562f40e63c866aaa1341cca51d25a83e88f08f4244a91a96823c9721a4a4a29414e44244ad0b30e16a8e9252fa2ccd997b306434949692824d898aa611d4b43a51721a4c492a9e1154bc2daa38094b521257c1cd410a21724892f0fa8a88ca72544aaa6223242497041a129e830486a622b48d097204454a916f5144e54f0b50b52e4848a915a5143e93d4440b94e52f45c4554314229222e524388bd424a893d2221154248889b204a69394acac89585097262ca78b313e444a08e911150c979550b951c2e51908ba8a8588c88c96a4549c95912e55495a62968958509554b4a39312162142e5390a121c45ccd0b94345693a25e4e4a392b15a54c869154954b)))
(br 75
(br 72
(k 7 36 0x8c96e5993d27645c408952564a4428bd0f616e6585ea8a21633896a461e47490d1262522dc9f226474848658b721a23c429422964c8a50bd2c42c4509aa1424249d88125e54c4493915745c948e921a05ba6217c4da6e8a859a266089692923a2944a8b111e3547495229c2dc3986b2a64a44985711e44c8e93915229cd11192b42945e93925244caa8a71522c46a8b71a22b48e9150ad46541)
(br 171
(k 8 32 0x444166334468d14b4a88b10fa56c86a76504b79293365ac569832e624c8a8989492aa1425a9871623a45688924a564cd93d2822529c90d2fa5acb99694744b49f086a7657c2d511252534a0a121394ec6697352c4e45391d142256848cd54c52c4995328230450a163660cd2cc848d521a63c929a375cc399b2d6514ad9932e658c5689f53c0d6668c10f2544b996b2b2514a592d17b42cb798f29e4acad88b1151a226c4084950b11a668991823988e8c60de304af8bd4ec284a79269b84ac2f4574b4608b12e662c599692fa504a79152de4a417e96a3a2b44ad5344c4eca692929e27c58d1326e52ca994112b32c4988996a17a5491d1622a65694a0b2a5642c5492914e4742d4a511d3446687497a23c6aa5a19aa585aa722b517)
(br 86
(k 1 1 0x145)
(br 134
(k 6 25 0x182614b28d529e564658425192d45b85f32e56c85898a8a1f45093d24a4dc2c6858a71325351510b1424391707327cb9923)
(k 8 22 0x2621fc3b8b89171252dc3f8d55141fd831230fe9585094e28a3d86315214e5e8951312aa59c14d3544a8a91824bd5509522241a5a2c620c5499925e49537151276a985148312a29ca51370aa9aa9d9233025b43ea3215228a969020afa5a98a564d85a81952d2cc5389693e14a20ca111942c8b896a8a24a9589d9a225a5e85396212542c2652329a4ac97a6211914e21aa613629c658f2668444c18b310e1cc3545e8731822cc4fa1625a95a6214aac8b182d45e89f25a1cd3142c598d122e524ac99a25a514814544e44bc16292a729d96d09b42c5549ca8a28a3e8891d234448c494bd33455537073106445170bf0a519a4da560ee2dc3d94215525e9696f06f48c8b95b2165fd4f0591425b4a496b14a5a89690e25a4f93a18b12f58c4d8e926250488a5655445cb31175f42222dc668bd316614ac87d13a95aa62aa9d8a992f4644acc187f27d09)))))
(br 132
(k 6 12 0x14712f25a5a85ba322229e8cb12d15546497a7613a2aa8897e14e27d0d0468a714a2552d2442d48694225a3a45f90d1964f517)
(br 102
(k 6 25 0xe65949c8b158d0b2b25245393d08a88aa62545632b2554ab99313e10c4b47f27a22a9ca8e2044e94512d50c58d2f0734ec1cd171432321723a8c6232508b189f2622d46a8810a7514418b148c35525)
(k 8 30 0x2c65e4b395512a28a9da4620448cd12ca50426c2045284da8a0c20c229c5495b154b90a513c65ca38e613e2e55f0538d54c45c85ca723a56f098b1a3e83a94521c27c154b914e48832cb910e6ac688cf13e2fc3995b2be3789e8a494ac3a4628a2d4aa8a550c344b70b91233041829885d2ce554a4a8a262284439aa13ea189896e3450b4b44b4a193b4dc5152f039a5ab982944ed630a5354548bf4b44b57b1734bca495d0b942cc085ca468c88cada1312e42e42e45a8b12be3442387d12a28e5f86f09b1fc4394314e16a464a50655049789f4c4c3ac611926e5153124440a2a22a28e5c88a9224e4238a515a50c748a1564244569672da524298cb2762764543a94d27259c5696d292b98b3a220e68c93d28620c454a196a28e28a9ca468b84f8a515229c294cb16206a5b8b1a320d526d1509f5cc438ad4942c60fea3a6230214558cbf2761944185f936464aaa72222ac839a4a2b24ed7314248d0d))))))))
(br 132
(br 140
(br 141
(br 103
(k 6 16 0x5b8b91961a44696525e504448a70a70a52dc29ca30fe49d2b07b2661cc518cb27c0c2508670e65c419ca32cc49c259651125048985916629c23c9f1465582ea9a9725042dca524429cbd)
(br 101
(k 8 25 0xc382853126a4ec9e91f25e4cc9f8af2dc29421ca119aaa98d0af49c49c9508712f27c2252712a5c8418ca16e0ea3c8de0b3284589550ea28c3289515e2ea5c91524e1c49112703994a228398ae0a114475066254244b913e2c4c695614a2e45083325e11c4f84196215c9307313b1d49386708720c998b125e54d7f04c55520c28d272661064889a8ea4bc770554a520c40852c33aaa518459121fc20c7712a63420d270339064989d90a24e5dd7f0930ecb513519d14a5d424d1513e67d7730e1fca892f24e4fd2b)
(br 72
(k 5 11 0x871464ac3b9272962cc4c4388468ea2aab086512a2c28a9723a42ac2acb7214164a5)
(k 8 24 0x1270aa98b1312824bd2727c9d83d0965c85ea5615c13d16a2556322a4d4248b92f4544a0a560f24f8b1a76554a707514e50827c509871621ec449463b811e3a89f0a62245388314a184a310a4389588f10a20c20c5193b2421c42795510e44ca71312d45896e13e2848b0b713e46828c10a9d9411262949992f29eb184f1721ccbd10b21c2d49f2cc27c9f8b10ca4545a8b30a15cc0eaaa96e294468a72bc29c5889a84693e5c8b88ca614908a688a26a5082854d21428c3c92a16e52814ab18b70ee21c2787313528c832f40b72945095529c590952bc23c184b917a3a8538a313e2944a8a110e4fc1e8650b119c2782dc831cc19c5e9551642dc7515e59851829c4c4909122848312a1424587358c5889e8ca166285550a316e38828ca74ac5c84f8b91d427caf2d4cd177098a6a11ca88871665c92127e4f42dd3b29a16e4185c9262c4534a724e27cab))))
(br 116
(k 7 32 0x5e84b4bd057a4e2dc5391326a4bc970820e6188610e25055310e24c4f85795611e5884b9272142ac9108f1bc52c7f05592a1d4ca84895529e5349794a51c9dac20b72f4830ab16e484b50972cc4689388116623ccf0cf22c0f25e4b18b70e2a989111a2d45591d29a2245991728c15332c2894d25ca088b2765743f8a328e4ac938a72264bc428b116a2aca1)
(br 101
(k 8 29 0x9f94b17113e205271264854d11f57cb9893ac613ebf8852ca4f42c693a8215327d331ad4ec1022aaa595f27a4ec66a9a2968f8bf16227c4788b20c58c8f9221312962c41a8af29e57c3588f27a5fc99aa63b89da561414cc85841a7e2c45a88b1565b820d1f25626642cb712b5dc55aea0ea9a84cd2b45c27c2669daaa4d448a1a4742e45a8770512dc474bf1634ac4752d0a32668ba5e2165345345799729224e3b93d13e4d44ad3b2965592f14b47c3489390e2cc4bc8591f5842ac8f18b45c45c9384a95e19c598771061c49108bac223cb192f16a4ac56d2761c6682ac519330ce939172c420c558af2fc0b32945586323c54caf2dc1469993f04fa9a256508bf0e24bc8e99d49c4751711711549c4a877244458b192f14a1748592b2a6284b72e4266aa8ad84ba4e2cc5c97b2ba8e8a693e524909310a34d427d2f03aa5e534b793511657d634356b)
(k 8 29 0x14a4b48b86710224c5348e9364ac4fca74bc4a9722f4328af82e97a45c17213ea58f213c8aa9a0f29982e92b13e5359d09a96e2849991d5d42f4a719a5185e92e04ad5325cbd14e42886a4e0970da2f43e88509f4352f2aa254334a10b92442e51d2c411f54c8693d27ea592122a5045885911e4ec5e8672bc26225c732422c49e9412764fcb18bd5bc0b719a435630ca1dc8b850a5629ca3a5eb08b186689f28e99927146468142535351025844a96522a1945289f4bcb314b20c2664d91d0ca1bc5e8a10bd4344197113e172538b32de49caa99e19a14719e5193f2be5cca58b0a5a25cbf849a564749d840a2e14624c8ba1a0a728c8697a21a42a5e5a8998b913e4acb793f2fc54cab))))
(br 150
(br 116
(k 8 34 0x1461273049f9412d4a49310f618c26860933146aa8508960f649d531851e4182398875d41821ec908ea21d3507517c159274a111624c9895e15410e65a2a1a41d4ba8530ee4c42a9151062bc4d92213a5e93d04b8b510650c2693b2b64fd5306d274a38a126a44c8b9210d24bc990509151cc7d15322e264b793528e53ca19130f64bca093b1164cc9f85a8da1c44883d9424549507b29c2bc3053f14652cb30ab04b92a5e8b31825f48a9021022745592122e1f42d49a92744c4194b09b18c2693f23415e9f9331164ec9789113e2743b8a710621ca388d16e2848f0971422dc898cb09d2f4408a716667825d5725e12e4bc6794f27622cbb8b74fcd294729612e958a323a4cd45)
(br 92
(br 95
(k 6 24 0x25611d0e62c86727a5f450d3b26a58c948c4a82939752c225699899a8e1425b90b11d22ca688ea5e06749c8892f27c4cc2eea19334ad4b0cb18245caf)
(br 90
(k 7 24 0x26209e1cc32eb8a4e6148a84f87315e454b98b30ca4098213eb085191628e9f88aa662829a93b0c142c4d51322e1022ac4a8932762ae4d8a719e1469f9754ac1274ac5713f42c1c51728222ccb13f22a28e9899a27a58d2f0a196f5c4a0a3a21625650c4991527a254678b32164f827d2b2825849e8b315e2546715522c49d3b07144c8b92f11525645c979960b3554b794547511)
(k 8 25 0x15d04206d55529116194289450512564a4592924c46254103128c5053505d24e17c8b87728e1ec9504f8ea4089994924e9783884fd4b1152bca793d15533a1f4a793d1423993508b33c5296e0ce4788893e2264cd2f0672aa668888fe49c444444712ea958aa91306a49cb29631022c64d8328ce4ac678a383110e45caa911454525351474bc2aa3a891256a189994a24e45465c958ea4f982468504b70af4449592714132c505851460889975548d12a174518cb4c4a68f227e22a8884695e4bc519414741222563a9650de2a64f8cf14d2942545d26a9385190e29c2054711e1965351f2761969f83fa2624e0a31d45785d28a4f49a93e50415d3f11e1611d495a3e2569d81d45744cc116545c4fc50caf11e52c3c8930e622629871234234ce85527a294b18872dc44c1951f1261544791514a2545196322c50c286bc953444c88a122e2cca08a5474ab)))
(br 142
(k 2 2 0x54c4a555)
(br 80
(k 8 29 0x45c8f8ab8ab93514542c54d47282a489114550c4c55515d62462c5189f0a354c8b96f14f44c2d84f8e61dc5cc8b13655898afa0fa9486144c92e52cae895a421468f9b5185594aa92909722c4a49f58447c45ca394d276a589722612e9485191eba895852953276b094d12b51c98889aaa122458a4a8a4a4a1a666085999a060aa652cad9792b24d420d4922e9393b11e5149488b2ea4845b96126616e8f90b13313345c6794f27e28c3f8b7aa6204ba890a7652c9a8ab1492aa939412869585b93e22e599962e64d42264c94d0aca9a8f9450aba4e47d8916714e51cad8b722649c9a895322948815545550b19a45caf04e96a1944a87f27e534a188724e1f42044b28e264578ab2525f854d4922647d2f)
(k 8 28 0x9d304e085ba2298841b4a27c6949131214aba8a71572424f4d899d332624ba859234a189099a2ae444bf007488a624b888a9a2bc939472865e8b48a508d19abc8992821048109d2a62cc1554d0ca5f4a293d24220450575286a4841a5204395532c228b32fa132b08690f61f41ec6512b27ca386592224e4685543293a16a6097e1472ad15089956a18a704c8e666845c9d86d3044e8b31572dc4885b99a29ca194d0aa4781b49d14e0da5a8650b223447845445311024a4710971022945397528217c554cd0bd27649c9f8692829e866a8616a3883991e26412e6586d1561843d88f05192e5e90627c32caf09f2c65988d11319645c9394d2864c4458af15617c8a8b317a1ec4c97e2aa2fd2912b1312222f4bc87111e21c8f91313115c599171165590b0d21ec468ea0a32ac910ab51c95052a8a274254a4aa65852f)))))
(br 95
(br 170
(k 8 27 0x15705c84e9824fcae93d44c26d2715629d472b22c69a895a522520ee938b312622c9f05c88b27e608af226a18a193110e52c5997d2c24f429c55a7e5149489715e88888a162c207d12e3893a41824e1ed112165ca3a13e4f40e293a625849491553425c5887b2542524a85b93a3048594915e2ac99095a4e254b090b252474a10aba6613a2ac959311822644a8bbade12ca683e9064a44f84e88729a16c4989914299a4e09493a958652c220c9e89592a4b89a84ba568588895e22ccb029a4f44198250c9f16229a9a8c48fa1e426c8d12a29a8a87b0650fa32c9949c4b88b1272bcba8898b932294894ac254455cb71424750d)
(k 8 41 0x2e48885c86750ca692f226938a716e584a288b095a8a4b89996155c444af0c113e286938a715e2554712b12a5152903d91232c830284c9a4e33cbb98259cb88ab13216c43455945172524b0ac65cc252b092f4ac20d3f12b50c25e948ab1720e64f9672d6534868432865b865a761962844acb73360f6b88ab10e2e499a2e24e298958a692f12a1f43c93ea389793322c2dc8b92f28e8581f4972622869390b28a22d1110b22e51c999662bd4b09f22651c0a3982484a8a1a1c4168490ca1f43b8031022f416555d47274588ce2843583b12a5ccad94f27a282958454c12624b8872ce9984353353425d0b15708622c859772ce4ec4393f0ce6584b89993e4981983ea562aca58930964c85ba86089a7e4b9060972524bcb1a5621c558b92868b82622dd2b2965f4429152ce514974442d45c94931656c9f8b12ba534439431024a49a9152bd5f))
(br 90
(br 165
(br 149
(k 8 22 0xa393525e5d45188122e0cb25ca984d8ea4d46683994649ca11271174bc4b07746c46ca093520c19649c4b91212d3d06591b22e5e4892ac1425188510653898a221464c4658ab266a182ae60c4da6a4cc4b8c11629891128aaa81d4a114e2366693e2de27cb095b27e26ca395714e19a2587f22e25c9785925430412ca326a4bc5bd5f27e1bc9986313326c305470ab32c6785089d45c284a72e4584b798b33e4fc2d92728a46ca79470fe1824d49e95522a514a313e2e4e9)
(br 79
(k 7 24 0x28c8685d0a61644a94f46cb788314e28427a4c44a8e2264a0921444428e912e286504b89152a64d4cb89a9312c628c8ab0a2864f49a9632a620d2713d29eb7893a2230a4f53311f58415ce912e608a7860a628589a92722a4448593314e255590a322a4d4539490b24cc909310b924e2485d1422364c99a0761fc4388b04a564858a726ca38b08e928633d2f045883304b7)
(k 8 25 0x7345c2ac45cc146c99953127524e9083284988608ee29a4d828d1b21c49d0d05647f28616c459065bc8b88b96624e4bac6156ad845a5e10d58c5794e0891168d8aaa2a4fc6089b25e2368b96e077304438b747c132aa96f1961125b89aa2a1fc4b846ca349ccd1172d65848f99e15e2945597210e2dc3b91f22e2cd0b1272622a68f90b2664bc57a8e12711f54c49d3b2ea29a9983bb5a23e8a95722226aa199b55450c8929e11f2e45e88910a304888b742c8b84c4c151c49c8885e9112668f8b92e653c9093626a2e5891d213624e9894f22e47c858d215554c6151f5841564448f97251c8693109a1c46793319a2144c8b712e28c41921136468ac8e916e25ca790d4bc75)))
(br 170
(br 116
(k 6 21 0x304304235272221e40de93a9a24c9f8a52e4b98971495145145ca26196418a69152545988d94e0a749d3b1272741966095622a32cb7)
(br 92
(k 8 20 0x11b11f27c458b31362741d48a8b3a224d423643a162cec084f8888ea988a50aba2aa188f94e22aa38a994d27a27c9893328e29423a4e518988438ab071454338bb8b61bc3a9451534c49f09e2622e2a193d4442869e93126654d4711128e9f84f51b4d449d3b0ab222204598a52822844da260ee1569384f946146a086313a2849d84f99e9598213f2628584f4cd4746090d22a5844ad1127613655d1f28212aa9826d1d22a604b795f27a1656706d262594a0855a564544a93d0ce294678c149ccb)
(k 8 31 0x832543888119e519110b2274578971362ac2542552b0711cc21c97095a4e33c439421414ac811410a14ac65012c4392a164598af14a5ccab93346d1504b883254ab12b153285490950ca1dc2794326a49c2552b2660842884a9621064c83d14a9e9960431664ac888a109949d1b13a29c4d85912e2ac9f11b12ea294704e8ab19625c7113e514b709f1321249d8cf09e18c3789b1462dc2b84529221c4b8710ca29a5844c86527e294a191b10e27c9d0a12cc284cb0b12aca291122a4f44098218254c3889f25628c8584f96e1426789393612b0ee658671662aca289f16e4b82944daa68985199a1a48a865a22234750cb0ea4eca194919e8e82eeb789ea4e6589f15e2c4284408b111a5141ccb330449c9b06d25454c8e8cf11a2c4a789f12a4f49714d50c5388d91d2dc14c4da2a24ea3820cc144d0d)))
(k 8 27 0x8322408928cb91262cc670a321c1e85915625c4ac9b1614bc4293b0cd1622944989b15e2cc4b94527625e609572842854d0a71421642b8872ae534558731062e4cf08aa868e828c9899a4a8528339822bc2e8a32f458c4ac6788731a624978a4a9a1565ca4e59c6745ac8da7a8e89592a2a64b842aae262a296132c4ac4ad1f0a746c2e5270f2256c48958ba55ca68b690a2624a8a4a3a2c490ae211212a9591d28a2e51108988b29c4d84da6613ca38418b6ac25085192e256a48ab11b4fcab8af0ab474b71670d621c2e8932861242688aa361e436895082172888cd06d2cc4d8a710625c4282044a8af12eb094928454c8888314e26c958cd12e2c41886908216450a622dc9f08d8b949c29d3d28656c49d110874fc2e4b312732cb089711351451d2b16e2365588991b484e9)))
(br 160
(br 80
(br 101
(k 7 19 0x8e821d4f1565352714d2864ed4911d42c5b842a424a49789f95547c4bd7509f12eb0893a6211f1f498a8a0f632e5b97724e2044c4ab098a4e2151b16228c66a5613e4ac4589724229e25266a3a092a8857a4e528a784f8b647c3988b1465cc9588312225c95)
(k 8 35 0x4ad1b0ba49c0e64688da4e26cb68250de17444935055a561a86511608927c5709f16c4844f09f0f45543290e13e4798213e3c88d84689f2943c88727e5b86086d31e42cad91f2424a4a693111e5145295e07918252860a6a1145912f24246c47946146514aa94d13e3e82565587d2161dc278b70632bc4d93323e24e8998213e978578f624c2ac730a523c194a32442e45289d8fa598ae889ac24a4a68e90ba484a496d26a4b81ec9f3343042568d9210fa26c448792944b8250b622c3d8a3102114588e920c24e748b311e28c6688d94a2244ba3a1822da5344095d5841dc8b26a07a7484ad49236245270c125ca28a716228c8e90a08d9d2429351555141f48b07f2944bc9592e234595270a32ac4cc5b89b11325c9089f10651c4591f0ab92f2b23f91b49c514a33046699e0732962bc998e927c9f83d96620c3a4ab11629c4aca308f16421c9112e21495))
(k 8 25 0x2aa2285927a4d4c114e2362bc9e8a32dc0749719611e58821c8d11625c5888f146328a505d2544283b87f11e27a2e45196e27ea88a894e1961cd3b13125c5446592a95847d570af1162dca8a862cc42a8e27a58c3794327e584438a30ee5c4a393514e5b44588d12a12a1fcbd2aa2c4830229725745891527e49c4b8a30822442a85190a1741965c8ca8e84ec5ba564fc578b12ae53489a9208b2fa174479721cc5992b12e28ca88851624f85e8b910a2369a82fa56256484b723a32ce9))
(br 139
(k 7 23 0x514b928e12b2844ba6a444a894d1434f44a84897a0a5594e91474ec9091f14529a5442e53d14958c9a8af276485771630a4ac65099e0912e4a70e9182588a193b28e5981fd2b10e4348f93b28e49c5890619e50c8f93b10e20c398b115e658868591664444c8b714620c748679961d24a91f242b8929)
(br 141
(k 8 30 0x2ca58583346196959732ae1dc179ab32e09f50d1f08d2dc3996311f54c54c298875bc5bc6582515c30698832c735bc1286520c2de5c92728a614428a54f42e460d434340cb1cd6f33c4a4a993f21a26a95915161224468cf5647485dc7717221c47d2730e17c32c4325421c15c58d5912a2ee438e619421d870b62ca5c96613d49c2e4772c4252434c105baa62ccb19272e44ac890a1322418b10448e61c48688529e4f4224b91622bc4888732c748a217250c2990d1425149a89514a20c7488516e5382565b912254748b10ee29cbd)
(k 8 31 0x24e5088d11215c41886931534889823a44a828c4d559256938951271dcc195b14959425c3b07517c0ed4f05157c49ca519721c579960a30ea2ae28c448a529a56c5dd2b14407a4e57cb905710e5849495304532d3f14e15749c428a712a5344b9622cc4542bc3b2b25e8b08b91d2a385348889912a93815e93b2e60ccb12b33c59851a8e3a45384a27e0ee65ade093b7e948a52ca564bb82e583534598bd2be4d4b78a727ea184a4a6a4e5f4d18b30aa996514bf8b921a524b097327a24e95aa61424385996251c28c8d14e8f828d5326a11a1154715e614a690d12b4a447d3f2865b8a184198245829a54cc116b32d2716e5cca796f2c255d3b))))))))
(br 133
(br 141
(br 90
(k 8 34 0xb910d12632c30849a2a14c2e87115221418530e3b94f2e4ab9461152cc57ae63a86716e3524489894a14253c4481a8a32da29e1463baaa1663789b912282989572e41aa9b851a4664d0d08919c8b8850a12dd1d0890822bc9b9632ce1c44587911a12c588a116e0bba622345b8ea3b86714a21454a3216e06f4748720c29e989821724a8a5832a46214a687706a2342184398222425486a2a137434b195127e47ca79554e421c454b95044c88696e22a4e56d0504c12bd2106a95e8c95a1230c14d49c92d2822828c96b23e4385715e0793045545316624c418950ee4653714a264988850ce2dc9f03a95e5e80ca0e28c88108e5185b0f21b43087711258c498af0a347425867282146c390e087474a10ae23aab89ca2e15e9b85194a23429eaa9390ca4641b87916224c24c7711a242529630b223aab898a2e0874646732c4dc8c8870e24a81a93915e53c3a9320b928c9f07716d4dc850992dccd)
(br 80
(br 139
(k 4 12 0x4c57111d565370f62245294d24a484bf963)
(br 91
(k 7 24 0x9b83091d1330a32cc7511e2dec9879302b88c096f69c5488e9062329f86d1372244b4aa9592424948e94558c428488855041d4d10689226085c9373025a4a89211a22244294128aa683994d166214418af27c5048c95a1821125789134e26e3084f23a4cc219932862cc4294a14b2bc99)
(k 8 30 0x9172399962349f8c121c0f8ad0be2c4b195716f1662a4a587308ea9e224a587b0734dc32c48a323444b4c12a6bb843a9a26421cad11e2aa1982349118cb1863c572ee57c66aae5789b89ba1a4648e8a91622e49f043966294448d12c6474588ad0b9304bb93f03e55d8718710a58c568d103e2343d8c11220e64f8991624fc6f0af0f618c439970af55cc385c89e1c44c8851062b427ccd1dc2cc5486a9721dc354cd0f655c5893f10c0ae6592611925a598c128258c4289f09f10a6589906618c2a49311e10e2b8b110634453c8eaae3f816c6585ca3a2244189d10a10c27cc115a438cd2aeb384748715a26e3546329a26450c5cd3727cb389311e1dc5888322c15e23a6692148c37883296354335190912a42bd9730e504b1865c918bba32255311522cc166b8a961aa9f89aa9a58c869872b2232a08c288e5c8969823445883b95a55ca3)))
(br 139
(k 1 1 0x131)
(br 162
(k 7 23 0x584919854c4ac9352724549091a172a7891a3a2c421d4117a49428cb30ce066a62469152725345e9251669b82c65c89f0e64699f0ce1728e95114a484cb833b0e53c21ca324a2cc5e95a15a32c608852c2484a898d17a28c5991d43447957)
(br 140
(k 8 26 0x1e49b97219cbf96316e1231735bcb9326224730b9354534ad13752c27d1510a0a24c4a696211e2544489313e2b4518d10c69c8a91412aac38bb8c38af23e214488f219c9b94a29614b2e428cb74c45487f0ae19c428d559c1aa5b8a320c1464b4c29250fe3c89515e19c9b8890da2c447841841a9619c9b94a24c2dc4f1614549c8851525e82c44f8469371d41e4ad2e4548de0ce1fc5b86112627cb30488bd0e65cca99670cb2ce4fc1d8d511a988b110a24c3390615c4596317227c3c83a95e1632624e44c49119621c1d49f20c45827cb32242945189f23413e469721124d44fae65b88a93514a3553702f4a311a59c2b85926a2c46a85b0ce0ce658a58ee41848912146458528f224c2f49517212a5785b85b91a15e4389327c5c4b9a6eb68518548a3266224194b305a5b83a9721064384a81d49f2e4791bccd)
(k 7 25 0x16251815e918918512744997221413aaa8910fe2464f8731266589193229e9f84a94a10e298830af27257cb896313a2643289523c1614c44ca5a53cb69821724dc5b9a206627c891310b92bd0d09899a2bca31521965891a0d11dc4397a03994a2644e84c9221bd31073254868d50fe304b314f10629e4544c95f29a4d4a89611669b9631824845450d24a2f4ad))))))
(br 153
(br 87
(br 142
(k 8 20 0x25a554a796924665c51d252821969b85b9412aa3442b51913532c4dd250cb48c32c970cb2725f90e05554748c5692d1d41d53726c4945b4b555c25c0fa598a554450d3f0a12dc4d597092936989570a1244284590430b29b8812426a8cb8b49965cc6896d13932658c8c9414c4898872fe4fc5cdb913915a4fd4f25a16a4e486aae26e4c54311917e22a5b98768c91ae212e16ab88bf1721dc4f92528e2dc6596235a6445456b2ea50c25d5925a55d17)
(br 86
(k 7 26 0xd230e2a52511a5c4a1891a42246a585fb2e2dcab89194d2d4688910b55b455451d3716a5c55927e1495c5150bf2469a89198124a58cac9af2d62dcce9432aa55ca88d12429c8a495929e5c825c22d472aa5fa26226515410b914f061454d52962f49ca321574944850d26e464918b927e708455452ae5cc9a88a88f4e4b188aab246517)
(br 72
(k 6 16 0x91889a5a384548b72b24e42e43045b97312658cac9132ae4b9231c28a896844a628b898a9e13122a4d4869961e4898e1464284d1)
(br 79
(k 7 27 0x26425d1516a4848684dcb51720ce21d230a14941e52d0b30dc53ca53042845c9251dc8c84549c95505e5fca384725a1ec9096612e19c359430b611c969024d43e8410ee0868685097204316c2311926a3049087d1020ecab88713253c8d0432c417ca30a126c28c7932c1962dc1ec81284518b913a68893)
(br 91
(k 7 19 0x1522865a88d044a720e65ccaa9424fc26c8d16a1172850d139484bf88a8219972fe2d5311375ac9a865a7e5cc92a322322322de8aaaa50c9fac63a84b8b50cc16a25c224754dccb97f28616ccd8d119c2844b91916a3c88c93916a0ea118d128c1723a92d44c4c541)
(br 150
(k 5 17 0xb528612551c6696f27e584cb937131454b8892a422aa8c8ea24a7095714945c61d13)
(br 58
(k 8 28 0x16d24a25c175335550bf4c4a489b14948c495371475741cd4d2c665828aa399686851d2512e4c8a39251c23443b96f52c35451c9f89721a3da26161465171254d41dc3da422f46085c8658d52fc3c86a96a5344b8d110245c708c145451c0f6304458cd17a2554748c899152c619c448d122e1312849a87d1a224c548bd22e5ad1909b17a2544c830abe27427865a6e52c549171825f87e2aa2aa8a82fd47494908c12c6a184b88c9424783346085994b2d5470b329a18c2f88f28a26c6092324a5087728c5255709b9820b94544e95930250ca285f97d4945a9492ba3028689ba2e9885c86123c4c492aa2262a686b53148c4c55515521a1829295712a4648111921a23d211573844948c9a253d39)
(k 7 28 0x9091709897e32c918334544c4730bf564ae892a262a447832c494c119c4684496a52c3d8a9137264a085993148c4c5810592aab184346745c48d21131334434928992544dd590bd344ab8609c216aa788a88f2e53902344a84396a9c8b932d1904dd0d0d650caa97e0b519d1914748c929450baa263e8a2ab22aa3c82354724a23cac8962c24b95708d334a78b935423410cb51664d44d9251c265cc38d12ae518a1))))))))
(br 57
(br 90
(k 7 19 0x1810d555465c9b89cb021e4535534c42f48e93a29489833a5e1314b48c9132844f8e113129aa281349c9174c44396d2266084aca155c48c9c8e12b42cc28c8e919086438930b21dc458499360873049f15a5c84a89b1422244f915182534908bfa622dc979131132f50d)
(br 94
(k 7 22 0x919712ae534494a295a2749c91926c26ccd0b715a3045451912525e7096616e9593525c2d8b90c144c48c9b94517251c95a821314647904e8ce4d43891928e53c98939172334898870aa2dc28c7910a2647713929a256a288526a51cab92f0b628c5c91e13115526e9292e1229789913152c2dd7126a2624a8711a22e41647913551d2d)
(br 96
(k 6 18 0x1254c45c9132421154c422eb7a5644c44d8712b55c5147d0b95d44c4959752ae6bd3725e1a2a38a2a4a22659a5a30e51c5696348c4c54f137142868488929452b44f8791572e48988514a51ce1)
(k 8 31 0x4c4a12dd2d24a434428474a14644953713222425c950b312b4c4244b192f2fe45c2a8de53c285190ac92e494a092165c2dc670cd28c2742cca14744c46691a6588e89d116c086a88118c1192824dc4386b32c4e8990fa22c598852dc2448d2be52c26ccd112254a512524213a9c9c208e94a29a70996274a588b2b44642dc449631161ec4c92b142668331c216ca48a511a2b4a90d525a4c492a2609732c32d191dc0a12444289b8b99424e8990ee2b4b712d44ca08a91162ccaf8a30ce4785b93e15a5344b937296504464cd1c21254dca097f2329890d0cd22c4989f1462547909891a1192dc5294244cd108718725d2306a8a50cb1b43d89d5841bc3b96319a22c4a8872de28d4d12b55c8988926a0bab490d13e4bc9188c95a2ae8e8868d12aa136919512ae28c4794d4e40ca5b896a32474ba8d50aa23cb308d1aa26211a669352268c8ad2464bc8b94d454b9))))
(br 75
(br 112
(k 5 19 0x544b1a4a2aaa69592de5c4b4892a624849f84fa9e50427d2d12226254d391254642751314521a44d2f)
(br 102
(k 7 30 0x234b7354a69390b71641589f9664d4429511521363d95725e0a2518a506a8e24a88ea82262908990b34941d4bd059a622545e8224b71643b93a1aa4c49108aa7247432a8a0ca274b10cb0852cc8101ec3d0b210e6594f22e8e82f01ea3aab96104b5344c89125e5086584496628c9f)
(k 8 24 0x25616e21a4d92123225426d250c616eb1a6224c244b313144c58855d3753c244b1a7213f2724ad313225cc2b250a8a5043e898b0a2629089cada2624d4b48b310ea48509122ae92892a9e27253d4b3042ce61ca4937232255612ea5349292f1525541d44097a9182f44e53729e112a693f2ce45c4ca6244cb513132e4dc9f96722e05b8a117a2d53129a4d9411624d48a9192d22629588121a2643baaa4bcbf1252262d42423e97e464ad0cb1192949f0cb09b09b936136568ea45c9f9412c6b585689321c48d3916d2aaab821c9b16e564408a984b0c2598932d255d250b315a5044088f28c8986a8c60a332ca50592a45ac9c851966136508a892329e86810c872dc21c9c9374c43544b04daaaab89ba2e44cb50b717e23c899252c51d)))
(br 81
(k 8 23 0x9512d2844d94d24a09b4b4cb2722c2588bd4c44645e8b32721dc4f99a21a0ce608cd0be7084892b0ce2a43b93913e23c588ad5641028c90d53c2c4509151668e87092b2424654111708e2dca589f2822b45151d29e27e2dc6a8b313e294ba8792d6474568a94649c9152e426a4382ccb919a38445a9611c5553f12614315a4391d59c5bc8bac60ad5bc9b25600c3386f06f07c51d572a60a2474b491519a34e1e95336627c338bd22e3b85096e5a83052d25e384a792130e1728c8708988ae9c2a386f4348e8465474e49286592554c306659390ce4bc8e92500607ca989d13e0dcb311535523)
(k 8 28 0x2c269c9684f84c49b24245c389825a8a2a5e19455c8e8de1ec26e379aa16a4c84f91d22e2a44c8be0de5883551d464898a29131dc92826d191551a2304234b91529b9130535cc3e8548b622637852cb929a4e492a8a23a568464ad23a1985c9190fa4c4b9ac65b88c91d2463042d4b9224354950cf83e1362b42f92523a2148a82196e26491a6e136a3827c8e83a8a909e18c3d89f26e5ac8697263c3b8a61af26c2314d5cc4dcc38b74e423a4393930e51c9089950c19ade11d48c8b85b89f2e42383193121c286a2a5eb18304584a18cea394125a474278a914355450db71430dccb84722e1dc9792516e8997e06751c5a8b913e21c3b9573843545a8b191314a2324d8989632861f43d93f152294d513a45c9294d2dc4c895334246568a910215ca68b514a4c4708cd17215a6a89912245ca108e86617c6089f09b44c3191e22a44cd394d1a24bc2b87b13245c708a50ce244ab8cd0bf58c93)))))
(br 138
(br 87
(br 183
(br 91
(k 5 18 0x3a8b5076344a09431222b54b28a232c391723a0b92349c8d116a16c8e8cb4b415aa592e4fc47937)
(br 102
(k 6 13 0x12d4c44c4b929a13951c9b87d1668c86a84c4b91d44489513e554b51411174c4708b1226204ab92e2622e81cd312648e8d1)
(k 8 25 0x6e5f423c57c354478990c144c331a2338988961825e94d1312e54732e1310cd170335dc2fc51c671c29b83045921c2345a93e0b92fc19a3a11a3048895a0cb1821ecb99191aa385392264749708995a58412e0dcad2fc1ec5fa8e17e5484b91245c1645c90d082464988e10c21b4348891623b8a507327c2fc9903f26c1dca30ad2544648f11d3448b11326225c5e93523a2b45c845a324884754311e24c399971472ccbb91714b25c6591906591a5182354348c17ea3897126ac8e113523248d1317c5cc52452d311ad2e29c96a1723552d0b95542d4bd2260b53544dccb2c28c8810b51570ca96a2222628e60a4213950c8691948c7089ba3a28e22647470a860eea597f15226cb18898ad19c0f6918d521c264c11872cc0fc931630f64b89895926e384cb2fc4e46591d34475)))
(br 159
(k 6 13 0x2a64495508951c6586692a17e6a84385f9aa0ea6583a94623c1d4c116e5c85e9222be18244cb912335448cdc96d2c29b9352822dc4794b2b428e98821d3108e5c86aa6e48c408b72262b470a3223a4c4d1)
(k 8 30 0x988a28a2a6e434c088122232e9896a26e5f89113755452c9cabe262928b99b721a524ad99719a26ca09870f6306ab9812b2296968a494b4d45149317e4b84e45fa9650451d3111e90855d35262296969250c1a869b8969222fc49aee13926e1acaf92117e5a88f12a5cc688931224c452cb925a8b84985fa96584d385f8ad21c5657f2d632c4788b8ae5a418c670b92bea082fd394b41aa5a99a0ad2d49f07354c2e4928ad2dc56490aae172488a592e555631c205ba6e5b55728e6545f91710e34498a3a1472625ac4796126a55d6316e48455d411225551303446758d2302cc528b71a22f5310b632d4711e1e4aa97330e574ba89c8cb4b4a494129a4d4355251312fc58d2312e1aa9b89115a38519)))
(br 112
(k 1 0 0x0)
(br 95
(k 7 25 0xa495a57c969192565c93717a13d3f1661114749702dcac90e4649595f17a534a391325e9f94122e5486a8ae1524089b8ce0faa989913e0c3a86524b18933024d4a38792e4409212824ac598970b744c26a5c94d22e204b89472562dc5987f30412651c959391025c9622864f92551425432c9713227d3102992351498a1a11648c9b)
(br 81
(k 7 19 0x2622be9c86726a5347324614948d4513128aa0868a3a2625253f059ccd48c5b96d2b2b08b193119621c9796727e8c8668870ce2dc9587d24a161162988b315a262b6a324744892d3542f48c92f2865643b9451a24785e8c12ce584929431964bc3e8b74341392b43789513654c1311d4459412ce43a964bc4f8b78ee5a886a46244958b72e44b49888f21a50d1711d21a55495860a8a2444b8cd1a249557)
(k 8 27 0x19a16e32c2dc464cb2d2204cd0cb55426e9fb0e2daba8630e61963c8770668f24d8a2a5613952cc113f5645692e08ca6257c8bac660ca19550ce21c4a8d11222b4499161632220b74c4d527ea59451024344494312a23c3f8cb2342625b8cb1262ccb9059a6e2dcb192b2aa26e668b928622cca8d14742925144a92e22c5154721a12e3987748c4c45c8a1a462544c9191a209b2dc588b9334cf8b327c4bc5a85b28648d130a09252da4b9753262cc2d4cd2b22e43f93f286172475772c644d5702625992e12a8992b0bd4dd3f116262a487313627c2dd251251aa5246097317a16e8c8a914a25eb189f102a588c9a214a1311cc2354324624c899164acb90974752d)))))
(br 144
(br 87
(k 8 31 0x4348b94728228a9294d10d5bcad09e4c44085dc8695a9c8a914312e23c9c93525a13952c9193128234a9292d03293925cbf2864fc12e3389ea28928a2a8e8b8b78b50fa45ca49311424b4a39130972fc918ea6080c21dca189314a204448b1195452fe5344c911056a464e50d10d5f419c7313e4b4284a32ae23d611390b312e5693a286668334b513e5b8a290d4748c831853c6148c7093113a246668a3a3a0ee968a3b2e2c2bd84f0e625c5b9170ad55c47c92a8227e8c84b4671194e48f32c4c41195353124a262b188f1d44e4cd1995144985fa264d423c5f8ce3329f89f82fc7b52cb19af2fa534a2889abe294ad14f28a44d7308993135661cb297b2965145fd3f13119c9ca8e25d2309f8cd1d4a2a5a25a4c51d08ea5a4955714326a4949f93160cd509d0752fcd1)
(k 8 27 0x13e2c25b9112725cc60d1f286a58ad24a55c495411c244c8b0ce10659893196056a4a1d45a8cd102524e11422469882d4b720c968284c127c19aa2a561573051325c10a438b092e2dc9c87094715aa589f0892042b44b9425f814d4c4528850f622454a96458b329e32a4b866a562fcb691313e38456a320bf22cd10708cb25c6894710624c4f88709744c8f08b12d25c888ad28a48d1d12f26251c3f86711e4e44994312321c6591343452425658ac65b4ac8284a399aa78b7058cb526cbd820d630fa668418b34fc2cc9d2721c448c8913e25665a6212d58c9ca4a05ba564e44f93f4c4c10589253343a89f27252460902136ab83995a26255c4497122e5b456a3a0e6295410b18ad30e2cca295726c60a1a13e4e44389289f21a21c9f95a2a4668b11022d48c8773842569888915a2c43b89f28e474509611aa2a48c91e12326a4fd3111923c66941344a3))
(br 156
(br 87
(br 95
(k 7 22 0x26e8c96606321d3109890e3544da3a23ab989ba4a182b1864cd52e632c368891161ec4b5431323054711d0f63b84daa626e19cc392e222344338c11665549297b29658c9b9c51962645e8e28bd09e1ed3128225c70a4611d4fc0fcad13f4dc931932ee4c4218c12f624c8e90d25a32d17)
(k 8 35 0x369822f52514650ca69772c648c6a8b191732ca389bade1c2a493f21a12e4fc8ba6224a32c9fa3e4d432d1d0d512a32c9f91d0973352d1452dc15a329722464b48ea821314748687b282494c09352c628ca1a9e04fc951122449713e5543b9962c43f86b13622cb188107e52c3d90d11e2a45e9470462dc48c9b94b17a27c478e62e4498631468c81dc8c94f26e10e449b90c22c453d5f12a658b1865a468885c95a13732ce112d55c4c51712d26448c970812923548b93511260847cad13a474589461734650d05551926228c7328a4fca196e22e55c931191aa12a96899282384cd2345bcd489ba9258caa88895a2545550d11152ca08a0a9e2625e8dd9a95b42468eae62829a8a5a2e23a5649894127e9684c4b18ca1344586b0b92242c89b162234a08950cb19c6689f17a07526c5e9372dc19c9316d2b470a325a8d1))
(br 81
(k 7 20 0xb18aa89596e12552c9d15f25cd3a6245c24611c8316e2b48f8b521cb6839a9e0b52324953112a6a8224cd4fc2cc4e8d12468e88c9232044c45e91e25a4755704391f224988b32ae4ac48c7715727c6097222248d450b916a45c959452ae16a6085ca22494669c202e563465312aa4750d)
(k 8 29 0x11926e669361cc4dc2dc66a321dc4c4890e22e63d8950b345c4c92e12e4f8c123e50c1fc166b68a929e18c5e899182274ac96316a23c974fca488c9a218212e4d8cb13e2d468a2224aa28b184ba629183053124a464e10a08e14946888d16212e608b5222ab88895a15922261c8b29e1262a44f89b16e2b4a7a3207f4fd570b54dc959172e42b296854c9f923444d3a624bc3b8ad29251cb193522e1c29292b0d527e2b45b8851528c85ca6e5f80d5464cd1c268cb192e50ca391f1571fc5f92328a45c4dd2519c514b19311064944c53708b464aa94f11e2450d04382d4cd25c444a911e1664884396e13a688b115a0b697ea194114148c8b4fc4f9171361cd1d)))
(br 87
(k 8 29 0x4c42cc6589ba325745489f22e58c928c119a5097513150c888508b1a32194888952865a84faae1852c63aa460d5554928c10c127c1d4cb16316e668bd1524448ba8a2222844a8b523257430898ab227c548ab99a504408a51824683b9190f6504918652c22aa888c1095564ab92519c2ae4dd553843345ba2615552cb79730cb48c4996309f464898c122e4b8123584c1aaa222989752261965b8a12ae534a188ca92196ac8c11d53f07b05d09f0ba32c91917584a11431f4548bd0a126e4b85c8a32542aa88a32384910889191723849294b14351c60870ab23a8932265f8244409421948b9752ae44c338b92222fcd114314614aab8b709b32c55d631414fc524971111aa5f8d109f85aaaa88a3222221c4b9374c41aa1dd5745d1d)
(br 81
(k 8 35 0x58452c9104aa6261440821d4b294478ab8872ce5645b9872be48cb95545545c9a22aad482c2b89c732657cd19252b22054b286cd852c6688f286524b7aee465470cd232cf84bb161662e51d0b717a1425ca562aa4c4388bd18214c528478fa16121c9d2921aa8c88e9233442868e9020ca4745a84715255ca3898a32344959729f83785292e60c4c4b88b3a462626699f197524222cb9475dc2e4d10b5464b2a9621c1aa44555232524b295718251c6592b5bc554670974749b05caae51ca5833a6220c4885c93e7085e83465e88734e5c4b795d29a584458991424d8afa564fc8ba6215526ccd1521534c4b50cd46419a5084daba4d4549aa14222e6092227c3551d06093a2565b9a228a3048112550c20c8e8cd11c5dc474669424644f9251a26588c89b2ba22c379351523448f0a49827080f292aa63544889d10232c9514d28e5d45494325e0be26ca98d113ea589899a2c29595708b2dc2d4472e563)
(br 79
(k 6 16 0x4c4384b912e1ecab84ba8aa582d48b23e2fc4192b564498b30ce1fc50c26c731062cc298991a23849598232c4791d)
(br 171
(k 6 29 0x11d22624a4d823a509132dc9f95f29a95899152145544bd07f2d42f4631261965985099a16a3b9412224b88b11a24a708ac92a2e46154711123e38492a96226334a18b32e251c25d551c24744687f19c4fcd1)
(k 8 31 0xa5a32474d525e28439891aa238432c9917a3455505b85f865a3a2f42ccd52c251497097254a5a7e16e4d8c98e63451109b0b725c444659664889b89f92e6088e82a51d2fcb98c114a0992dcd111e2844aa8612e54c5c89897e284478cb5344c470a4a163534979251423848e88f14948d470b315505b16125ccb1c214c9785a8ce2a4a08a528e1473544b8f612c355132c628e474548971964bc7087d2fc5e85f9320e123a51cb32442cc8f0a93453f0d526c26ca39821522844d8a511e24c8b15349450c7722e3f8658cd0153222c7a624b8a91a24fd4b03da32668a4ab22cc4449123e45cb72861aa89822d1923c196aa89e1963345b097226534a28aa99a3386693151c7083349747430450cb30e626c7f20c48c5b91317250c5f93712651d2b))))))))))
(br 134
(br 141
(br 140
(k 8 27 0x11a57c408a310a554a68750d227c4384397a0a14c4ab0e6156454ad0831ec2ac890a106d2bc438ad0ab2253b11526227c3696a126678b28af0ad2444fa9e09516254c9ca4e5342c450a62224a78830f66a81549893525e2c42897a2844f8cf29c4dc578ad0b5554c38cf2cc171455312dc2f427d3115e3547d07515333c33c9f0a9aaa91867a6e28c11a21ca59371165a891aea5a46a8b12b42764e493ae2604918792d22f48913d1ec27c9c96626e998b69690f25442d43ca9a4ed3114d14d5549991f15a9782625588b27619cd559448c204750c20d50e49f14626e5988913d1ec9889787b4e45e92a24614e988a11629a8a99352aa8a8aa93b1352ac9889502ea623c8aaa4e0f644915244b9)
(br 145
(br 144
(k 4 13 0xb790e4c45389916264c419771aa1f46094b)
(br 103
(k 5 17 0x2a227c979371722f6284b192f26a4dc9e99949c0e4ab0c213c9888e91a2f48a961)
(br 136
(k 7 24 0x4684c4d52442458309d474068232e44c8a30ca30a6596111d13d244610f623a49c8311216a5e85589e24e28a518b799665c60cb513e5688b9660751fccb8b30bd2d43553113e2762b56f09120d4b04496a4c44f89108916a1ec978991625bc1912a194418bd2c24f45994e23a30485)
(k 8 26 0x4a86093e2144c84f4c132c9d81435444ca4e4887722e3060fe6590e558658770b9284630cb146cb8658952c410e938631164ccad15129c32cc0824487304338ad2cc2344c8a11633045389995a4543295e1720f65d44d4c110a45571131306658b195a29d9b05586d0ea25453a6249c56b1a16528a57ca996727a58c589b9304418cb30a26ad889a93229c32c950ea4957f16904697220c9d9370ae19c8a8a894e1566597311218c3287958c568b335465c3f94326660cbd8a707d59c5995f1271ccb996f0b953c6a9255542e4569730ca1e49794f2de2ce428938e6224468831664dd1d11d09e89f2e4608831962deb985395aa886110a1948a96a2aa2b40f2a8922224978b89662e4bd0a10730c11322c4a14c44189897a19c4c4b530e29d61))))
(br 90
(k 8 23 0x4686d0632bc2b25c94f25e50c9f1570734442c89f09ca7a5b4998a5a5e4d49d8a88ea5caaa26632ccb9571572b4cf0c11632ae18c53aaa60c14d4311f19e2c45092f28c5b47511124d270b39722ae5452719c27c5c8ad184172354ad2240e62dcb795a1fcb688b14e2bc59a2628a555150a9ad618cab9c30f29882225ca4e19eac8a110264c5b8d51628e88514515931a5b4aa94b28a4e4b910a15a2aaaba4e0ad55d3b0b3126254508b125e4d4678ca30a908b6833a4e448678731112e4338b71964e458a3a27215765d1d4c45cd154dc32c4a99908657c539152962cc4551310a41828c951392ccbd)
(k 8 27 0x9e5545c4304af52c5884cd6f2e4569270e61666585688911e8e88ea422141aca189f3565348f80de5697205323ea190e1d42e4b713132c50c2dc8f9722f814c4312747ca30a745c2449895e1822dc3f91f1b42869a95923e4f81ccc15cc22454d112424c49e96116365d4d52c2f46093713e22c4783995a554a68b720c20c6590a2e658c5193713b45ca993524e2aaa686b4e44c51d11f04f8911fc60a96274428ad2cc2969c9850ca2244098131a2bc65d31059a965349c8ad2a6b89612aa8a84c52722a5343989d1422644285c95a32caa86d16620c932ac24c24cab1662144588ea72454cf053a6a2cc225370ab2bcb99510ee14b5658d0ad47c27d252661454dc98a72484b095305cd394dd1113753c60d7f25e0ad4dca99330ce29d3b0ab20c4455519eaf913))))
(br 147
(br 140
(br 136
(k 8 26 0x65936ad98329e54c5e87d139244588551720ce2f54d1532fc64ccf1511ec362a885eab64dca996930e59cbf94d13e1ec5194f48c32c535230f628d4b0ad29acc96516b2a6ae86a86aa7694825cbd1966346792329e214a58339aa5945f9992529785e8d52e21f45f8a897227c8e8bb99e4a4cc96d1465a4a78b1aba61c355371551ec4489ba9a3c8b28d52722725a88319e2f45fa622aa2aa6a8b506311a5696509f4a4a78a6aa657458c91a620c69c8930912725182d4792242d4bd1391ecaf)
(br 106
(k 8 21 0x24c45453497a8e594cc87b0bf5544b93609f26c4b8a10c64a4af0a39365185a95613e5385a95a09f136594a4ae24485ad5b0b5112525692468e84b8b1a625445887b4e445416ab18554c48d0af14e52c5595514227c568a6a461e421c852542d42c53107b25427d2f1331461cca12aa2b44e44b87b1512b45893b0ea3481c49715a4bd1d14d48ccb0751232c64f84f92a21c538631294cc1e4931474bcc68b891a15e9c8a6875087204a312328454491aaa1128e82248a8751e4ad15b12f4c42a236a9a284919152d4b9)
(k 8 22 0x25e5184bcad1124889c9560ea7093116a5e821cbd1e45088a8e12fc1464bc9c8b52f47105095a5780de33946664558bf1622344887b1420c0a2a978f2272385ab1635942aa568862625797216517e26c8e95a2ac9c8b521419e2fc3d8750da21448a72a89850b91512b4979390f2091154c495d14d1d42b52f0da25e9c8e15542549c9652bc1ec9196209e28ca98b10da2842494b0b11c43c8830cf51c5692325e12eb196a16b2d42d4716140ce2d4970972c6aa9850aa1fc368cf1562c4918af1942b4a88b516319c48c27a9a4e48514d26e1243a98124229a978911c228e98929454cb)))
(br 145
(br 136
(k 8 23 0x1370bf2f420c650751ed5525e1962d5310bd28a2fca708d2e41826a83f8ab1543a8850ab2540fe4d972156bf8b49312f225c3889910a35458963234304b18ca29c910b912a2742feb19062f4890ab1453046a8b797e2e2a193725e26420c1dcaf17e28ccb0489aa5881fcb929c5145399e2d49f0aa8af15525c518b38d563442aa25344684c89f1aa4dcb514d65426c8998d59444c6058d252ae87305f94e61cbc8cb18230ead98d35665c39a961aa5952116929a5957f15107b5c44b94f11a34eaa97f2b62c45a8ad95532c11a3a8ae3521ecc10bbab650cd48bd4ed4516506710ea193b33c09119d511465356325e568c08a704eaa2a18a331a214448a8ace19617ea1aba15e50d8515b65c5554f17154cb299915d4bcb48568c994f2fc194a315b32c76d55045244cc84e867215451452ca53c399634dd1d)
(br 151
(k 6 16 0xfa2fc28ec389f0a39366084fb325fc32d1d14e0811ecb90ad2c42c4bd524524e11452d2574c6856c9f6644b9674c4262a69132f25a45e99523a554474cf58c26491)
(br 161
(k 8 22 0xab112488488298fe122608cf22a1aa5391d112234a48ad0ce5c83fa2638470c52ca30c121428ca72522542e475132438708b907f10e5589d1122646785194e2d4bd0b104e8fe2c4508ab13e608751c252c6a97e13e29c708ab13a21c4289907094621cb28991122e421cab2ee2d4bd16c13e568cf15629c33ca31aa38521001c6790a5bc3387f2aa2d4244b11c22e4a31821c25f828c914f464c7b2962de61c5b13e10e4a51532c51c5a82d4b92261d5311aa1aa8e8890a14844a89911d2fc7085fa9217e30410c8713a2544f8890891ec5c8911513842e4a32b417ea584a9aa94852cbd9932fc988912aac68aa8ad2f42449e8bf28e4a4a585f870a7aaa8a3a2a2e2c089f0910ee52c518a391a21cad32caf)
(k 8 30 0x725149f06f2fc5a84aa2a2c4d388909f27427c5a84f982274678811621bc32ca115618c454608e651432d8126c2ac219472142ac5a8cb26426c4f8950aa1bc7d0ab16c2c44f09b0f62845594e2f41aa32d472522ac27c4484f1d43d8d39422feb18a717a604af0ab16a4382c46713e518971811465e4c487d2ca5145089e92932c2f47b09b7645397f20c10a3e82a87d1e41e44a9722a2b482290e0f210e5f8f608326c5085b15e1088aa5226a5948a8a717a1825c8b51aa2c57f0a12de59cb493d276594bc9470faca88a92e24253d452b45bc305692b65e4b285cae22c43a88aac6355551450ad2c4e1))))
(br 155
(br 51
(k 8 23 0x18c3049b0a650c2b4b512a0b55ecd50b52da454949351224e4b910609f50cbf1a70b54449285fa8627c218ad92e3849482fd532865944388d2c625d331111364899622224439933143534b1b061622aa5149098d2725f88d143444ad93527658c5ecb5143306418e109b2442765a8911322c49e8bd24d6b0d517132c5fa3a12e2d44cc3056b23e62cd595b2b25153907730a595550c160c469352f62b6b193b0658e647c9995b0c62aaa6959112514ad13350c4541dc9b24c2b4e11392c64446a9832862745c8b124413a4b8b947557)
(k 8 30 0xa62a2126224ad17a2345885f93e12e488a69826dc1a4489311725145a88d4e4b2a665dcac9250554532bd110c11332bc65b364d455d3b06589724a99a962ae33cb594b6340569965ac4f9262444d92e12c3785f07e1341bac612e5ac4398931e66c9c92929a13c244578cb0ac1f85318c3842189116a3043b93d2725349494b20c14d830bf094ad2998cf1562aa5a92515544425c6312212e3c84e9060fc299831622e51d0a98a9a3a8889db5e13c9a93122a24a09358c0c64d88e8f2679152b4aaaae2223045f87715e63d83015c278872ee24c8a99656b3a09b1bcce91d2443048893e0f2444830a9a224d492867a3a554531690cb474a284fa6a6ec4192522ac48aa9574a44a53909f2e254d3309f2721975c49caa64f4ac9bb0a160c41a9a39812e3585a5294cc5449ca9a659311332fc10c3f0c612e418b5ade47c4484199e2f49d9a31262d8104949632222ac9c9821c28a93111247543))
(br 165
(br 95
(k 7 32 0xea4940874c4750b6a8e54d4d182266545552bc45c971151fc0fe3993112eb183a8971965649493b18264cc18a38863844c84f2ae28e2b44b95e1dcd68a68de274558b12ee1fd7f15712c6fca39cf3061bc1f87b10e2348303f9062b56b07f4442aa4d9772d23041fcb94bc3164ccad0fea184b87f0da4bc8a94e07b12521c7331660c5585690626cb19571325ac6591128629c9f)
(br 90
(k 7 16 0x538daa38568a313e13e989690b25c9551212622e4b8a2a15e4b8a68ad0ad25c989960ea27c32d311324e89780bc771512b4a327654c45cab94f2862b8cda3e15aa383784c94625d330ad1644bca48c66083f94314732c4b90609b3045695726252465a7a106304bd)
(k 8 25 0x544ac95a27cc284f89495ea185455b63449563125182c18518fe29e41865a8e0af2f42e4a329c0ea2e4732ae2c6454af14e60c5895b0c65ac274832fe0a25184a8ca1725689297a15a4c54306d4f42c428cd553c15a658d510e194bf87729e4f4588a72d627c56ca325c50c58d312ca2045151129255c4e88d24a54c4289b12e14c1fc8315e264909122c651c03b9062899653c4489f1723f8d52ae14c15a5c8af28c55c4d9672a21bcd997710e4455b05791128d170af29ea1854d111124849e97f2e28f8614ad1362443984689135410653547222cdb066095618222ea18750cb534244890b61563184fb2e15e32c4d9461dc0e66095a29c0da5583b9825c87b16325c998569624bca1)))
(br 170
(br 95
(k 8 24 0xac8b125c3d9572f24a4409711c212ea884ba9a1369c853cb497b29ac9a2211325d5304744d92e5088113b54470ac60ce3683847513a51c3187323a20c368fe08114d4949722257867825e3399e88a8625e0fa56a2a12e09b10e4b9421423f84309724aa884bae22a23d8408ce14d204af14d3568885c94d10e545431622b28a84b9c2658524694a125c0dea6a6650ca89132226a8252534870fa1dc4088d19cbc84fb2613ea98ab14720c1724d88344c19c4f0a99512c6338fe10688821c6717227d4307f38426ca68591022acbb963142444af09f06521c5887b1322664d8830cf2b5390ad13e2669c8e10d2454a892925cc1)
(k 8 36 0x30450c28c6512e182978392d64e45795729a2844f95a2543687d0559af25e54c4e93b2d4678930ea1f44a8ab8da2922b43693930a4f4ac893234509721c52b4608950fa4c8b1122172cc8608f64945142d42d4bb8953321f49992928e244978d25943c8709562663d9432b48e87f13e16a2b65345a8792b4559771dc25d5315314c1dc6d0a89c24a53d13d2ee678b104395a1dcb903d95a46843942658658ad2a21e43b8b90a110e1944c897304899aa0a32d44687112e28425cb112220c928990f653828c4b95a1fc9d9332a644c3e873126182578a3aae15a2f8609564e49291113212a678b92f44442acaf11a0cb25c5c92a20c288932264d851ca9a9a5ac9294325e4a515))
(k 7 19 0x7b1dc9f0ca29c5e85c9120a71622bd252fc1464f92e01b99612a9a93b25c5e8a6a522342f52f28622425c0ea4baa219c97ab20f6588518892e4224af28e5683d94325e488a48a38514944696927a2a2a29710cb1e4524651254c42b4890ad2e45149109d4a4c1))))))
(br 153
(br 87
(k 8 25 0x276aa83028b85e54c5884b2fea596324a15aa88b19c20611c25695546445c910d6a2e544929192a69b89da4253c32ca69552324ec5b8d51824e5291191375154708ba7223ccb955122604b485aac2484949194541428b8971392fc51cb51474ecab94d2424a43d965119244bf95324a26ca5a622525349b8b712e234ab8d528e4f8598971422fcaa9430d55449492124a4c51d13519327a4c41cd250ae1dc468b10928ce21c3a8930ae515151315a42c9351121ec2ae224671aa204928b10c24a42c88b142608624ad3364b97e0568f65fae62628b91d122898102155950ad1f4d506132c4888730225c5848cace0bf15a5c458a8e28e608912966044ba9e29ac385a9462f451c284a7a9a5c8545172e2a28aa95d38452c2d49f1722fc5e8318e6264278c2a5213e4b8949ad5c43ca621969b82fd4f2c619ca293b0a597e988b113e4dc8aa4a13728e21cb4aea276a88911725c46053147523)
(br 57
(k 8 22 0x9c82dc489722d43b94517f45d2f2c236e4b92506a97209b354928cf13227c5192f19c3b98122e91848cb958c0bf13e4d91719e9188b97232c8c88f0b94e45ba62125242454bf55c464508bf13e5d4c395529e25c9284eac24389d9191422444f92310e8f89888d2ae53d3705ba3245c5549128a2b6a898529e4849894712f33c4e8a893112e33d230cf26292891a6e55d1d13525e2a225eaf82146727627440982242b286091a1666a890a2a2a24ec9aa920d5304b2a6211551d632fc17ea88d547459517122898ab8ab95332e52498879149555252324a41ed230aa95a27cab8c3b6671c55d9b0971dc2cd1328a2e52f1630a3304928cb12527c9894b276a38b78c128e55c911474dce1)
(br 75
(k 8 28 0x24611754445ccb0a14a44e9252ae4851d0a79350b523255d3b284b08b12a25bd5509b117464910a89964855f0b72f4a589189130410e9193e122cd84ed512522745f8b117a2dcb689f24254ca495f2965546096129e5357115125ea2894a6e1822fcb894b11e2f45a8b72ae5aca6a622460ad4655b19e274598b11611aa98925123554a594d2aebf84bc55c5711226c1d94922e07cb797e23c9889144c3260f69195a5bc5e93729a234989212322aa948790b327c2f4a309b2c48994f14d0c64a49d9712ae1e45c5133045148c92213615a3054f1961229d8c3a26514aba5e7081229d9362fc8b8a8a6e2f539)
(k 8 24 0x8c93b19e5541964d9a72e2554bf892a3a45c3b92f48c5846a90e2dea68568b952c3d85687d3044ecb594310a494b087b23aa289b8b922e09b5bd472ae9886584d942234609222864c51504846a9552d21ec948555bc3792522e474978b72fd1306091a1ec498cf19f27c13d551472c4489c2172304a6846a9629a4389f2d21ec33c5fa8a17e8a88ea6e172988989229c8918ae9474740c153cb186751ce1366246cf892b021aa32c678c121c17a42a8a11a2785c96a4544653912306159d310892b62f46786f2c24bc91848abe6cc2354545c24a988439c213c3793933e45d4b14f16aab8678b92625b854d1d13e55cb092147ca3))))
(br 142
(k 6 24 0x4a42fc67a464d492848c5743d875262579492e24e4aca4228e898873542bc978cf226b985791110a59551058c97a462c45097b27290a8a1365b89117247cb489da322e68b955)
(br 138
(k 7 32 0x47c15947cb90a5a725a9693025c4aaa8a58451d210b90ce64c3c87f2d64d4b793615ea992525e4a42c6a5a6225e52c9710608ba86134cb94d3025a4b8887102584c19161cc4c4af2424a4598932e60b952d592aa27c338832de54cbf024a5155f13150c9495312e5787f0f62144d4988cf25254caa9825dcbd8b71064bcbf44c242a188d26a25c5e8b124a29658c9297116233c5e87b29a2154525e292518832f62445ca460b92c6a58b32a68c8e1)
(br 137
(k 5 23 0xbf08716f1611321e4c68a113a26d2316256d4730229c4b88f1234445595e12e9283a8fe20c678b7)
(k 8 29 0x1661632765cca78bf4443a92529a50c2cca1a5e1fc538cf384a38a38a715a61ca787b02743cafea383ca966ec4eda712e2de8885694e222c397714d53c3d814eb794770d4309729a70d311a70c393ea1b021471d5292bc514e119e91893051d4b2c61969889f48cb68cf14e2dca3016632a762743a88530622c5f92f2521e4a395a24cb994f1aa2845a87f1464c4a189f55c23227c55818cb31465a8752bd1f03b298a8e4948f8672524d9a730e2dc9b9061432bc28e5793d12e0fe4d8a72de28a9b94313e20d4b2b628a5183054b0d51822debb92f1625a8588a22aa328578c123429a2ccd589d37e684b38bd14e4bc58a969d88347c15e1668f89b10628c97a964886b51712257c5b9551562e62cd4b11a56c978cf4640b2a585f9471565995b13e244498830af50c9ba9e28aa984b845a9646417e1468c93719e45ca38bd4bc4894558ca89432de21c928af4c539)))))))
(br 138
(k 8 34 0xac91f3a49592529249cab0a18af16254c4c8851124845b89b226748d5296204b503a52725646c3e91f25eaa88924223c6a9351962dc9c95928a4682dcc11c2418d119a4c424e5a86089b11654c4f91b15e9194b14e23c6a8cd17a3445c8fe27e4c4a38b711223c3e89b106384608d517a344438cd0e6af8256658b525e3551115744c3a4c116e46c528bd19a2e468a5a1311c24fc8f92f2864e51128c252898b10c126c3e8b31462265788996e24e4a4a524a52c47847a62354708cd25c4449392d4745b5192665049b8bf)
(br 153
(k 8 40 0x147020456ace9c93f09b4bc928570ee54c2045f8ad25c428519224ac898518cb5bc4e4b085ca4653c3e8772a613c2e53115264cc28cf13924a4f84596330a4d4a7931146b78a793b15444c792a219696897a7e33457a8e14693a322320c144d5527e12e1828995928e4fc66aea0f244ca50cb694c288ca6a21c0e6679190f2344518a3a7e32cc28c113e52cac96929e4c466a4a23228d2d2e24ac2a692a4616644caf11349ca193929a9484a52f27423215a32c9eb0e564428c12a67093124a49d1f13155c44d2116e3544794526e4748d917)
(br 156
(br 141
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 139
(k 7 20 0x14f22215e988ad08f4943049724615a495450ad24652492a425a42e5191191722cc6688ca4229e96842ac61195a54b0b52c56f08f2969b84e89694b2c64b9431666784954b2c24b529384444444b926a252a288924a33c55a4e354bb94d)
(k 8 35 0x95853567276aa95929e1ecca96d2960b2988b793f55c4f82faca2142e57512361c4fc4fd8b29e5b451a5e0af58c3a97f2764c42353f1796244f87b10a594b694f29655d7d04886d16624c4f87711621c5799659cd38670f65d49794b30e27e3469394b0b34ec5bd1113e5c83296d2d451d5312725c4bc8f2560ca2d49a88512a2445892511e2cc4b94e13f25c24c8b33c23c23d2f3351913107b48d450cb09b4c5370a325e544ad9432c65f4a996712e4dc5794d292584a09470b52aa5d53b0b949c4c52327a2649a9254b425e54c9595d555293842464bc9b97924e7089d2924d4449252b24c4a387099e2dcb09291aa34466a42222222aa8b0aea1c29089b2ee2329d82e5112a452d590e65142bd5726a27e9480af444b91964ec5887728220cab9c2b78cd1aa4949692728628d1f))))
(br 136
(br 72
(k 5 15 0xa289514e4642a4b724e2e456846a362145e9411823544f555)
(br 87
(k 7 27 0x5c91b29621c4f89b12d25c25d250fa0ba2d4a712d23c2d4b112d2cc30e9394113e57ca58971361dcb093b27a46ccb0e9484296969432428b82acbd11e46c3e9131662345893f1728c8a58b92dc132658ea13e9b8969823445f82fc4696509f4dc4e88f29e5845b8d122649c3c9414848c91b2b427eaaa461728e8d5)
(k 8 32 0x6702d85c8e68d8992261844285c93613d2312322cb487f12728cab82acb924e9f87b0ab4b4504832b60da5888909396268826c9888f1565bc959790b62a6584478ab16a5bd4d22e4f49b93f2f49709f09695110a2243f87916a1bd2726d190bd11325ccf11b2cc26c6889fa5650c9b8b527622cb712b22e47cb78852be46c3e93b24649c5aa4224e2c64d96523254c3d8770fa23c9891d07f2c44f8b72422cc5589732c17e9e95716f2c61169892f2a63a82fd552a64a4c09692a2534b696527a3e8988b9634bf85ca560b24288904b95a5fc5592b0ad1569f89f9966045e9534941463aa3225419c25a9f8ea21c468ab14e1644acbf123514448cb1162144a8fe22e4189f38408327622d3d31a4bcbf8569634944a8bd1727084b815d974bcd794d2b659c5b87714e5bc43aaa25e27c8b8fe0ad45d431574c42aa97a7e17295898a3614e9191f08d49d4b)))
(br 155
(k 2 2 0xa1963)
(br 137
(br 144
(k 6 26 0x968d111e24c4d8b71424ac5491d22e29c46ccf0b31d2594408d122e57c4d52d106474a292915e5843a4b525653c970af51c3a52713f3543a45280d274a7e679290e61f45389b15e3552311b15e8c8569622865f8cd)
(br 142
(k 5 19 0xd133cbb8892ce9f95715a22c399692aa5bc4d919246294578b9)
(br 158
(k 2 2 0xa3957)
(br 154
(k 6 30 0x9389311e29cd49d22643884797a17a4a874a7e234304949792365045392234428254d3f2dc4e8599a93541cd451274acb8a5a224568b928e2fc9288d96f464988cd)
(br 69
(k 5 17 0x4bc8d93f1552846889514e2a4b8a5a1d46a8b915a334a38bf)
(br 183
(k 6 22 0x12725257c5791f2b658c4b949286514ac8bf2ae4fc3a42eeb0a7e524af95917e4645c88f15e46c9d8a4aae1d22bd2914958c55d2b0e945c6a9714b44b531)
(k 8 35 0x2362bcb2a4e56cb4975464508cd2ba50c9d8509664fcb08589a22dc6094913a2e46a95728a15e2622543a92e29c5283a4c116e2843996620c24a4b94512a464b39692b650c4696514a2852723617a1d4a914511e4ec708772c221ca18a50ce46c598b733c25ca297930656c4a95f12623c8da5617a4ac9794528619c8d88d145304688b714512a46c57965256b18a9aba295412e23345c8d54b43a4608b91aa5549108d8af12e5245c93f4646a95a232545170bd15e2e54702bc438910be749931425c44192b2362944693b13249c678b74b45149f9173045c874a32354ab04189128a3446a95525654cb895d19a2bc5ca5a91813625c4887d11e265550ea294c11a23345e8b316e2b6a296d2ea4942e51b11b0ea559191aa4ad29149026cbd3a46a8710439aa9f919102182558770e929c5b88312a96947236224568cf19a2e49896a1824a4bf)))))))
(k 8 44 0x578cb29a020a9a2d5632562c62a8670f252cae97114d5bcaa9690f668c58c2bcad2e45544acb964c494811254f4535872b624aa4852ab215a4ac5498316a335212a29382b428ccb49c3d9731669f858ccb0e225ca795f2b61eca589f1164ac9f93b4c42ad750c6a4a4f49892b55c4c858d2125660859a3e4d424a608cd19620c4f91e10652cb99210ea5149f963182142ab94113224495a5a0ab49c3d96f1271e49f88b1325448f97525a305231632462443052b26a55ca093f5844c49589115a5ac4a96d26a4e892aa6326534a89ad28a5d4a989f24a5849092b4a417752c93aaa2b49189d2a25149595724a4848fa5e16311e908a319e4a543))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 110 ≤ p := hlo
  have h2 : p ≤ 110 := hhi
  have hp : p = 109 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 134) (hq (135, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2 (fact_or (fact_or (redAt hr) (redAt (p := 108) (hq (109, 0) (by decide)))) (redAt (p := 118) (hq (119, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1.result
