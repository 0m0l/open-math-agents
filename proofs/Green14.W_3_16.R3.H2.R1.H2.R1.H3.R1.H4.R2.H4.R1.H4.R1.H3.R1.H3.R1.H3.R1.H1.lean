import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H1`: the innermost unequal reflection pair
is p = 110, the pairs inside p are folded, and the colouring extends one of 3 cube of fixed cells(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1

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
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 104)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 116))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 101)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 104))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 98)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 101))) :=
⟨(br 131
(br 112
(br 147
(k 3 4 0x1962d45193f)
(br 162
(k 5 13 0x598a88b2a764dd1d1374148688ea6a2a29894321e56c45885)
(br 133
(k 6 18 0x27452c4faa622c42842a562842624e9465846689097a17a868478a92fc4e5570bd10a5ccaba4613e2c49899e262584cb14f15754d3f)
(k 8 32 0x2152303ea7660449a6a2426589092b5b44ad47544ba9991355643125655532a27c891235344d44f92b5045b495aca12b2061fc4f895282a893a2a4485090a8a6a554818932ca9c89c83b96f2a64ac5ea122f22c8a8b32584349371521521dcb505f13b4dc9c87132224c3b8f28e89a939242274b19a532a5d4b28a8a9a212aa90f56c4dc274274b320609d554ab12a196458871529183b96a196a38478d22144d49313e5241529b8cb2465844594741429eab88d2965249da12126b290f0aa93a0a8a764dcae9432424e43896f126559921ec4786d0b61a4828770cb234324a88912b42a4950a91d41ec24d3709d5249184ea061545244689313a558558ce16c549632d40aa6584d0ea2b43d87713e254b11032965049884d3265ec9096321e16c918690ee62c6590e15654c8b19f2ee4e4bd9630ee23cab96726253ca59411525e44196f26e59a3a678235090694c481043a4622d0d))))
(br 102
(br 108
(k 8 30 0x8c88ca461ac3f95b28e23c142919472b6a28b29192728784ba2e0ea4248a91d0fe51c47ade11e29a509465886511213e4649112a0b325ca909120c09b9225993e2325088b14651cad89b94e1a43d84dc815bd0510521c2c499053a724648d14d1422344189112a29c5486511e3144950f0538a122659a0a524849155842464091d2321c42f87707729c3f87322e22482883122254548970ca21ccb09d89c92729a2cc488754649292b2622c5450971452925549281cab2454249130ae828b11022929d8752560ae489691194c4235174dc29282ac203483d474a296f0b219c8aa0a44cb894d2124ac9c93154c2b640845a8629c988910f22c52303392e4250f0a32544c4992f4147564aa8752564248a9712625f4bb98927243cbd4342460f418d0f2625c48b9625245c4514b146422c5b14521c26e3a90610a494a11232643284fa1a568508b129a2050b)
(br 98
(k 7 23 0x2cc0aa3f9090972c44588712a232568a91392d24645496a13e359474ec3c89d88f264b78d302c53b4dc6989929c25c14e9d8eea280b22464f86d534b2909084a869d92513745cb10d211229d050692a4a109b8f2244408b51a614e8e90f40c4841d490a6e43c9393f25654c285652e249448d090518ae8b88c96642c328812144650d)
(br 133
(k 6 21 0xfe2464fca894b31e59441aa6162b0899122564a315a5ccab848d5329628c8e8892b232cb093e24248c9a95929c32c2148115a8284e4bd15a264b9957162698a9)
(br 134
(k 5 20 0x8a87714248c4480f6919771562849ba8e43caa92106615c489892a64e45947f22e5e881)
(br 138
(k 8 23 0xab21ea988f28a29d3b2322243487b13e2b42322d5390ee1a48188ca62544909625bc17a8b8b2881a2e55caa921196588c294e4c44185ea1e54d372c207927650d3711e5144c9210fe2f42f5492729a82c53513240cd305e8b108b32ca385894e5d4b1a6e1375252b0b51625c53b0792a6584659452ae276b18b3b0e49cbca1e2a62aaa192b3121d4bc8ad14e6983ca062722c4554894844dc2d4890f23484ecb55451d04c4b194532c13e9da324744895a594b09210b35245187f07f13b0b64741ad491535c4ab95614428c390b2124b50b51dc1a48f0cb1ec24e3f90212e1492d4b492724229c6594621c890ab16a1125388f07f244b18a32f428e9d97f21e554b191326249c4088908a28ca987b26505)
(br 88
(br 163
(k 8 25 0xa58429255141e56f17b32cb39032ea4249f84c53748410a919215844e48c9372421f4bc9672861cc519031425d49f9092344952b12543c20447809525262144a19552f4398478f240d1d10f0cb48c4c87913ea9890a6a2a258c9f8790fe40c145530ea1f43385399627ca186b2d44dcb187d2ce1acba88f0fe4fc848750ce1e45a9433168b83587329655cad91d20654cbb96314d29cd307528a544659531460aa1d45f0e62866ad0309f2d45089c8cb494474a2a6a1254ec5395318b52d3f10f23aba85dd0314269828cbd1422fa9a87305f1f4b6871424ab)
(k 8 20 0x26e9d88f0478ea2729d8b29025148c89cab2232b88958d211e3189948c9283a865a72265171190a11162b28c91e18c1d8b311732c4095a1025344c89b8ee69869a3a29a45c214b32764648e89b8670f66587711628a3588f0fe15a0b4b88992ae19c4587556c4c48e865a562cd5305692e12e509a639853937196818555251451d43f93124211a23c9da3a09940c65a2e1655548b9452325094d0919962c250945296276be8b31a69a8a293525c5149a88a2325a83c8a117cab))
(k 8 22 0xbd4c4429651031372f4570d2296bc832942232359431230818f2988352725e4418919a61a43325e93b206a18a12ac1a68e9314ac1a650cb48a1276559372c624850a121222a4b094d11a2d48188508b2f48494f4842ac4dd1d4d42f41d44490948c2e831a0a12a5e43d88b1225a448c8920a3483486620a4293509720c21c468912122144194634c22ca10971561c448ca112a4d4aa90527e464474a29192624d4aa9051d46989f0942ac3caa215640c611524782f48191e48499)))))))
(br 132
(br 142
(br 108
(k 7 31 0x17a0a71944e9470be4ac39a5a554a896f0e22243687912333c2749197e32c4f85552b2ce4fc479222cc4ac968fa28a629530692c4166a288f1764fc468ea18a14e5e89d24632c3794930a634c18794ec9382f55313e87854523276634c18792ca43d2513b24a52ca393f11a2ec5385f9621a57d)
(br 103
(k 7 23 0xfe22c518ab0772442e6558a89351551942888b1f4be9961665383b976162b788713b5243486597324c4ed2d1232a4274c50bb0bb274628a71531f44b4a909d2a25599224626aa29392c61a4b39171265257913b2462ac59c8d21e514bf8832a6525470b31232a46288324e276648b11968c848843d6727428c6918a4643584e9662c4bd)
(br 94
(k 7 27 0x5190e2442c24687528643c969192921541256f26a10e584950ab5e429cb11233541a45e4929a523cb094f51411632a47a4620c48d791462f8bc8b20d24488c92211e3248796f12e2fc6a88959c4985848f3141aa5396121e4eca492512d254b98b127424455aa6a38b3)
(k 8 24 0x32424d4513a60c8b87d0388950fa2ae3ba762c23488316129cb396d0774945bd390a72c2a18a5887a76a4843c498790551566494912e4653b2421569a85dade12643c9d12155c9f9220c524cbf54428c2753b13514b4ec9290f15148c939762a4870b10c524c6a9672425ac9a93f292bc848c11aa48d2a88b14ac274b7a5a11a1b41a8810f21941a4588a706a559550e634c4b44eca5923464b09490f2554951491aa4882a4a291a5f829cd5276594aa92510e1261cc55ac21264899228a2765889603491e5548d1a625c3c8832f2594a19492fa1b423cc90b2518176bc9554b4a596714e50c4893a2462564a8b11120fc28d6d0b11344b82697e584258d512212e4e8469923e83c86aa5a24c324a32de1924e98a1623157f51c3248c8aa92a6582c56513a204b6883122254469972f25bc548d30b313e3a94d28e2ac918cb10e52553))))
(br 139
(br 108
(k 6 20 0x4b42542ec4a85897a32cbc84a97e96a8a2841f4b30434959462cd2d1942848518a5442f495a760a111e24c41a8a5347513b244a48958aca9a58c4794950c51d3f)
(k 8 27 0x12a349564b4cc89d0753541cc5e9632262744487d19c14255a721dc284b30732fc2accb1461350d2585b51612044898b2261ccb489585ed231ac17948dcb674b595f17e63caa88113552d450852fab88595356244b49312356459c44d2d2aaa4850a9a1492041fca14ec66c86a863166d458d3b46425aa695b2866043493b0ad8a32f2969624ac1a64399f4d44eca2afe192b689aa921061024787f1424ec4a8438ce1ec24d8b1625e8438a925650c9a8bd1566aa8e17a584aa9492ca28e96a421a6226508515354ec21cbf16f3245f519095226434b0a7219249851d3552490aa25d821a5089d08f2ecbd12a0d2ac8648be484aa9710a1312324329712aa4884a8ea11ea88a90bf3543e8b11392ccc501069193a28c8d13b3246588907d2c4594468c909d2c4ab07d13a10a2b9520912347b12d1a42c4c5083122324bd0ab484cf))
(br 145
(br 108
(k 7 26 0x9d022c594971a4494672fa5393112a54c1165396f2ba54c8c92524e4ac9889520c24a4193a106a684ba1e13a4897a1f43a8a113e32c5984e85f88d514b10428650aa5385708e1ac4a85919e43caa94d0fa21c518831963145d8751422f812a25d7123249c9289d30628a2ed3b2c4348cf12231473)
(br 103
(k 8 24 0x4083b871166468892da54c4d5570aba1e324214a307d27cb10be11a55c9107e08d2445b232059a6a17c8d20c2ccb68c90761ac3287111217c2687d0b11dc1e4911d42c4c509f1a418a4894e135514b78c507e624a98b30b65489d8691622ccab04193a5bc20cb315217c378a324a29c4484890a21c34996041945296b28c92763490f2a6244238cb10d2ec274593163142f93115b26a6345149393b2c25349a93918ab28910a20ec21a3490227451c210b24c4a309d5bc4941a4469465f42886b2625bc451662c4bd)
(br 101
(k 4 14 0xf24e96f09262cb885f11213a409212fa4949c885)
(br 98
(k 7 29 0x8714e4e8710ea5c4c493b0be1a44b865324a28d32a613a00ea382f17629c2ec450694eca885728c4c4a292d35428c6f03ca5a5f8730fa146448518a725410a55c3e95312e648890a24f83a9660349aaad8972fa5143785b2a6548878a323234c6489f12e0e6354770d54ecb112d10a22c9394312e464908572aa08caca8690e624989392a227ca985396244c9d85d8a910a25c2b89f2a262439a8a08697ab28752441ec5393a254a1)
(br 94
(k 8 29 0x254448a115615648821420c449452ee1642246751ca71655bc51c950ea0ce4784a88f17e1bcb10a732422cbd90d2563243a8950c250820c42902368928751e42849108107b0ca23c2699562c488a108f1d4358329125a4a78c990611ecf8871a64b8144ac86525a4789109a1844a89694228ea19210794c40488b24e25a8694634810e072adaca5d851372204588648aa0f6be93a03497650cc594d05e11c4794625c558451591ec13a92b3e1763382ec8f1d4106349252148983488b1462f829cbb0a72756f0bb254488b123434c2a8a12f65141355d6145e44687512a2749c94d09d1ec325911222dea18b124a29a66d0d4d428c47aa60ce244989190a211c2787721e1942d86d08d1762acb19130ab2548791625a5f8a390a28e5886f0f206729c4199f1564b8538bb122614bd847232434989270bb53ca98be1569a94d13a6a8b3)
(br 93
(k 8 24 0x26a4ecafa8a254514ab11e16234959095a8a969711253244d49d9aa10a1569d92225a2843f01f4a129e57c6aa8a3a8968d550c29a6a8c92ca5c43a8a91462ac50aaa31225a9a99533a2ac2459b2865dc6a9592e243d6f0c915663c3b87b0a15346a971434382a296f29e494494b10ab354a18a1a1a4c42852110d4b42c52b1610855148683f5c428a969631614ec929395654713510d2c243c9d23234c559450a72762fcaa87d11e2a4cf886aee63c5347731224a2a48793b51c5596f2344a8890b64382c43a8a1ae65089a87e58450cd509118cac97108526aa689a8354ab5149c97123230ea68c914236a589594ec26a1a53b2325345883b1352fcb788cb0218c2aaa28ea26a5bcc90d5214b8b4e27610a6490e29a2569aa1aa889693b0a2534ac85153b0734d4698752425c44f8ab0a117cb114d1622ac3285b14e6a8589472a426a624aeab65849890d0b65c48c89f1562243494721d7d)
(k 7 24 0x5f92507d13509505f1f44795629ca12fa21e324d517b5642543ea9a1654ad2d0ab5c428c3e8ee0fa11e34cab12e29c9691a58809a4e97e34c5187510222c5590e16c1421f4388952b617c2857d11e11e5f8810d625ca996f0a306c3a8d30d529cb110e428284594851aa4c4339624e42a25891a21c5489d2241cc5096d24a28ccb8a72cc32491)))))))
(br 154
(k 8 27 0x24c49420cd52aca494f276a3839a562cca896f0d513a9f8a3a86192151324bb2862f45489f166898bb931276555530ab2a66982ac9286aaaaa394908f53c988a316628ea18952564ec4e8a8a26538afa8a0bf0fa23c5585f11a4946a955292306cf93b1672cd2b16f1aa4389daae5dc354898871132749d9774c44ad4b29e51c5ea1e14e041b6a5cc3988f15651cb893956ca58b32ce5d8a3aaa4fc9593b21e9682f84942f97624a3489713e2865597710a55c24a5d92604890e539572fd4712d5cc53c73262156a88d31962cc1cd0f2a6868bc95510657d27055a4e57c5ad2d2e625ab795111e24a4b4cf8a72924c4b7a8e22615693a1e03e93ab28bd1525248995b2e62cca893125a9d892a960c949c9110d514cf)
(k 8 27 0x51429e9696731a0d217a5887d12232ac694312d5551951c495310b14ac448cb12515667867a4e2cc4e4c522618a5c459a1e28e4ac9d06249d1895649cafa5d4b885f1221f4ae94d24e1a48c99225625a8c9b215d2ce6ccd1983494a59632aa50c8994921e6b4a292b1a14b46c8b3262b089c8398911121f43b99e32c4b9452925348992b54c49c4f855a62574a28b9a1e2442ed1310f4aca494b2a62ccd51311aa2ac4e5195440e69289ca4e15b2ce5d97127e25c52ca719633d2d16628e33c9f8c52f65c49390f2c429c5f0508e650c6a9560a108f15649cbd21e24a62ac22c46a963286574ce8d203288f33d252864ac6a8b31b243d53087a4e4883152b51456ca28fa5443245da9a24aa48ad8cf2fe32c25a629aa564929670d55f4a494546565)))))
(br 137
(br 57
(br 93
(br 106
(k 5 20 0x2924ec56d8b23a1f4b88b11161fc2d92113b27c4984ca6212634919089314274a092225427cb3)
(br 133
(k 4 11 0x21427ca109524e53c9194d1262644493a0fa2f87f)
(br 162
(k 8 28 0x13e2a21028284f85f2649294211a8c9392b22a2a089a99e2de8e9150a10ce21c4f87b0a21d4968931324e84f94116410e468469321326995a1a662859848ac2254569b2132144628a09124acb88331226fcd69252b2114a493522a33c3a8ad0d221c4983493e1420ca4c91a11a2249d0598bf5046286929e2444993b2e249c9595915a6c90a1172ca5e44e88529a14445c991a69688929e22e57d5b2f649c5ec9d88ba468c84a891ab69c89dace282988a8834a564e5351170a22fd1d0b324617d0f16927c3643d99e454b1)
(k 8 23 0x14232433c9f13b29a1920fa314811162245049507d16a468bda629b95954425454424c952de5e46787f2d445a3a0ab93b2d5374542a21a42c8b518a9b8509a6488a09492722444995956c2924099d2b21fc44966087276268cf13e2762b68b8ee5bc3a93722a4c44989523a4e81a52d0ad95159d251121d4629371650fa564969491668c8adaf20fa27515177232b79212141642b6bc8a127624cc920a1248e9312e21fc4a84a8d20fa26e988a12e21fc9f1669a8234a118a214b09b205f24c1a48d0ea4e48e9770b2364ce9712b64d44395a05b2cc4545f3325bcce97110e0d6ad87f264232919792b624c285171192cc2756707d5c4545211514c42051d050a6e6c824d3b4542b62c8c91422ccb89310a11a5350d31fcb1))))
(br 89
(k 8 25 0x9c88d10a588891fc8c9051324dc25a2848a8b28ea6149f9755444885b0ca2d445c8529a32ca488a93713a564a4a6a19682ade102264a08bf042aa219c4f8970fe274b10750bc2746b112c185449185707e45c8e8cb2c43f8589125259713b08124e48c1bc9d43c48c8305888d5152d13b1fc0f2a4a0a11a41487a6e05924519048a320e44488793a4b4b533c47416c5aa5a214264b111d27454d053145f45444e523282a991707d5841625049d1221949d87b1322154509710a9b848899414274bf097464274a296f2a648c2b8891061e4ba8b79021f43d905262244a136410a8a90517e524448570b6234508508fe2d4d5)
(br 176
(k 8 25 0xd2225512c45451d1b24141425894116a2448d11d13e4e49313722ac184f8d61b24548105249f2d4cf15719e4eca08a125a32c6c96f59c27c1625097e524ac85899eb284f9aa1264d4a691d12259c4f84699e2628a8d52741a45f89f9392462346784e93e4dc509032d4ac8589b23557910312e162358488a62fc238a12e26483549f20c0d24f89717e284468d5192564a28591b24388785097e364419051224582c83e9b2564878811aa4146493b0d62448aab61672625c4cc94d2822d44287d312224b12f2564a48c920a244439a611624d0b)
(k 8 35 0x349191922749332c25c87102314b289914226a3588d13e13e21e1ec9b9530c53244487954414d1511a05093e3590310253c8a93f27628a4995335660c9b92e26e239170968eeb789594517c54c2844a9266596228a2748c8951322348a8c50792c44899e20c0c92c49f10532d0b02c49a8754c4bc8691421c44699d03e1549684f09533ccb10b1623d84993a59c3f85310b19e19e3e85ec774dc498750551fc19e3b93712a1e49d27c2545f10b19e418262a993e32c4b90e11c12e2c8d610a4b4509370be5bc17c93314818d32d42d44186498a16a3b9aa09692e58883216354a9ab613b32c9b8508b124e5bc8b90b13a16c3c92621c958832464144c9b218a153364489191928296d0fa5144e9590254a125cb107f058aa2a988d10e364a4a3a0791f42c89524a9a89585aa3a3649ba6221e4dca489d2b60fa2c90510a5146ca2a08d1626c91d1065f45a8588fa8b8628a1354bf))))
(br 62
(br 106
(k 6 23 0x2922d48e90f115274649590bb56c274c50674844689112a1265085d90e2be4ec829161311dc9b88b2e220c6490f12a514b095923a2745892b2424d4468a12464f903)
(br 144
(k 4 11 0x1ed170a25accd9531164d45723a2d246515)
(br 78
(k 7 23 0x16511d5244f99d142648b31525a4ac81545455b19d27c9f9531512fcc90fe2b64c8b3053145350bb2b44b89698a1328a8ba94922a4088a92a19e4ed03087963142475490b2a28ac9b214256c818952da5143285124e2a48a8ea1351e4dc893093474ab8c5276514449490b1564408a89322a28184ca2a36531)
(br 133
(k 4 8 0x98858a5a3148a8d313232c27cb5)
(br 64
(k 7 21 0x1312d42cd1d1960b25d8489b2284346a28a15340dea29490da3645086788645cbb93232422c5a8d32c42068c88b97666c878a6a5a49c9585dd51256535491122ca22caf9532ee4ecb4a2a48c54c2cc939325653108a9764b51d0509766c891896a764742d5150a14c4ac96214216a5bc971bd370b156c2921763396a13c20c6791a23a2c85b26232c5988914934cac8a8ab6192488a111d25c3688b11536561)
(k 8 29 0x234bb1194142c8890b1364c1848ade474368850a220c234cf0cf16c3386f22a13e3c8214b134c2c44299622a2cc9708b2a42b41e4568850a21a515024cbb4544492b25a5bc8b9230d24c4990bb20a6c88c8d91224d48d0cf08b4dc5689711227ca90a9292144348d958423aa2aa622a2de5499611a54ca11941512cc1266c942124458a94dc24c992fc2a25d87b09f2c44489312e2a4c9087a3a4ec9a96a19e25a166498329760d2678a888e25a5f89d90a17e8188e9b29b98a05da6aa494f2463155b))))))
(br 88
(k 1 0 0x0)
(br 72
(br 106
(k 7 28 0x538b52a6514b29712561bc9a8852421e44ecc90a72fd1533256446853ab61762622fdab24e07246a922629190305a9765e8951312844d4a913114224e8292129e61cab8a1a462a655ca7ae61429a8a49928586489d2622fc508951525650f)
(br 78
(k 7 19 0xbf5cc408a12760a1504ac93b4c4648ad54c49d5b14d2829585f88e9921d4ab8cb14220426a5088142c9dac209d9762850f1124c443c995144d4afa2e26a2168e85ea5656cd304d4c912a264545412ec4e4c52a64c4678ab8c54ec514cb48c0ee8a91707e19c4f86f17e32c27ca299e2624986494228a62a6e2762865f8a722e81811a5e97e284d9)
(br 133
(k 1 1 0x9f)
(br 64
(k 7 19 0x4c4cf5dc3f86b0b329c24cbb28a0f250459ac214e6c8a292321410a314b31922b4658bd16a4c43f86f093166679670851ad1909918a29c5d9891191b2a28a2ae22822ed4d2a649c95854cc528a8e85da6228a5e8b204c966a98bb1030a761c4a86f1329b9451b20769588524e13b4dc939650f220c4b90f3122f4b88c90de534b7939465150c91322f45689712659ca992b10a45c48d052321bd5b)
(k 8 26 0x2fc0b519253a2a32cb387f1161ac508415412344a8ca34c29c6499e17e4c85faa20ec4f8ba806aa88cf1dc5680d55122a27c2489529c988348be1ec49a6e26428645d372564e49889929a4741ed77126255630a891a29cbc94513e1244a9162920ec988892b24eca08cf1b2b08b52ec2d450aa609920a1ac9883b0f621c499612b233cd91765485097a13e12615c9da6e1ec284bd06533c1265e87516a5645389f132364791761fca880ae9d99e25c3f93f234699661392346785f9324148cab61763243c88b14e0e24f87b1771b24c824cbf1bc12e6490a20a4a9031a3132a289b99e1262ccbd14156cc5)))))
(br 80
(k 6 22 0x20cd50d55043a90526a4848c9392de58445953069192414bf12b51448d0f0bf25c276514c524622cb190f10625c9a8792425249896127c28aa089917e4d4469055442fcd915a17a2048294519227ccb)
(br 106
(k 7 20 0xb193e5d40be1252d2760aaba93f081314a70f22342fc8b0b524c3144ca1e13b5042488908e14c3f89324e2fc9884d4c90a25851523a25a858792064e8274bf25408321e624a283b112ad9430b624c8291d08e4c4bb2a42746f)
(k 8 30 0x5b0308348d613c3a8bd2eca085a93e11c27c5b0fe1b43c85e895214505155842ed0b1161646c84298a32c3789912617e2342395f26a12410a3293243ca88831a632c49814e328511320ecd18472ec5f8c525437a8a13e4b86789a8811b21bc4f8970652ce65951262a290b18a568a911505d9a62042f48d3164ec878850de1025a8a884910229c328530de2647709191a5484ecbb22e48c8e89f3246b0c92b4818a986b42c498970c924665854c4088e678bc9b2141364bf07508e9b24b4bf19e57c5684eccf23a6483b8c927c57cd312d2764d413ebd93548cbb24ea18299270b79765e86f19e1fc3248513e28a5f8890650d31ac9708525427d5309724c2465395a09397a5f9b26285a85a9022fc4945f53923a22c879592f442c878ea2de54cc507f55c474d91320cb4d54527625a4743caa222a43d034c49d)))))))
(br 142
(br 67
(br 106
(k 7 23 0x58c1263084b498a8eca95952c2f57f2921dc938538b18932fc3787942c4b89f09f1563991502ad5112a1d44485b60c9584720a1e48a9930a62a44f87321e25d3b1470a92b22a28c8891842ec9d0ab27c224ac84b16c378772963142ed9112e2f28a85ea161125f9270b510625c548bb2322fca38ab5254304c4a08bd33223cab13a8a9912965543b8952b22a462aa60ab52503)
(br 85
(br 84
(k 4 8 0x499231069685a94622c3a889)
(br 101
(k 5 16 0x8195324e06219d551534145185508e03554c4e50308e4e9191034b44552b2961f4d1923)
(k 8 28 0x5a8430fe1b4118930a1a9252c918492425042588d1221d49c8890a328624caa939282414488235490fa43ca091228696875093564225230890fa23cc904d09212cad544bb04922c4e4988489925243a8892f49f81925252d32a12c928492725d8a59261925244697a1d4d30504492924fca890f0fa235470494b49d0a491a2745e87f24e28e4997e19b50cbf8f254c2825bc418d320a5f450d2132454c49cbd5e49a8950bb98d50c5553b1166449f8aaa8a18420dab2d64d469a9214950cbe98928eb085ea562a69c8a493b26287a2a09a12d051a8e9d8a487e3487324604d34cbd2ec93826aee17a3a87f0b611762c939261bd1903a89d0c28a98d16d11c2747d1165144a88a9532f44649311e2a65f839aa39924fcb396d232644378bf09654c41b2a0f222c5e94628e4b56509d9552fa20c3a9612422549893f4555108f68c2f48d29649503)))
(br 78
(k 8 24 0x4aa721e44b424c752fc419450bf2341e4a588f18a2b4c594564c0f2b79455542fca28b216a286248c51764ec2fc950a620c8909da2a4b8a9050cbf514d904997e33cc9029c7f4b44f8830ee2ec98875196254408ad0c992a5a89708d3657d0c906f2d4a316313b28d0f0b09454e43c88919236495a460a186b2ed3919229c12545093454298a318a18b17e249251061d4879312f44e459115192bc87934c24c25c9528a0fe2724a97911225c628c92f443c67a7616a3b824cbf1066c89f0d92a4254ad54c14ea289f1462b43b8cf12a2ec2f4c91962aa2aea2a4614e6992d1452aa50d650d342d5914914e48c184678921f44a88f0ea56423c878ad4c443c5aa2a192498cb11616a1d44688b0d6146418de262698971b20b528a52d4121e5944692325a5f89ca4a14f29d510bf2a503)
(br 95
(k 4 9 0x4694e1f45e8952a225c5a893)
(br 162
(k 7 29 0x9199e10c268be29c9d8491162049289c8c21ac20c930ea1fc448a48569b24e4448931220ca2344792527648c16979464bb0d919e24c195050fa1fc449961762b49506f5444b4a8a1e19e4f820c9195a3643f8890b224c3788f1cc8a88a9a60de29cc506c8572865bc359512b46292e106234a9)
(k 8 29 0xda8be4883288a85923252cb299e24cad06495a1285d9520de3583e9121d425a4a8c20690e224ca3152254c5016ca322a314ad1761465e89529c33c1e4690c22a48d14943c29c5d9a61463b85a82ecb528c678d31163143144587f0ea2d4910b5106044a564097a1fc4585a9a61dc34c7529c29c1a4a323411e5185d96a3149304e4a486311e409271060c4329761d44887f0da234858cf2b21125388b25428c9709697654ac21192b4538b51922a50302255128e1e44190b11e45467ac2244468ad23211ea490311624c698971cc2d4678679061843a94b2e231424c8f12248c146628490f61b41290321610c4984d0c22348a8751122d4bd0b518a3f84783396a16a6293e16a4a88b0a311e698c58c525c4eca954c05c52d2f448896a861d4a9ade11a9c9032fa2249d92523c4592312e12e4089f0fe2a4879b214e1025a8c912e33c8c92d296364cb))))))
(br 62
(br 108
(k 7 27 0x16f24613a53c959432a248c4b89f1962cc408c5162968a4aa60ca17e4ea4e12d544918cb62c87850d4524e8c8a4862a324b44e87115243d3b02a4832746284d27652417ca48e698850d050ea5aca59af2da49cab98314545c15d3f0f21163289d25a2f2aa8678920a94142fa920bb4145f98322eb18a4a1e17721e1cc51ab222c5984928e535532562920f25688c9662a458a762764653110545537)
(br 168
(k 8 24 0x4ecaa8d35fc4b93f24650c958bb13b28a2ecb79432468c88f13a16a274a29354b44b4a9ab222410b4b42d977316d194f5e42c42fcc540c2ac818628c932a2ac5aa5a10362d3f131286a989693a2e66a9610c94ac414256649764b45a86495a19e1d88f1463144e89722a2cd3b0679191432043a959684909152f254c4653f13a53c6a896a5638ada09a3244992d09f4ec9a91911e5147714b0ab0d54ed7f256c48464bb131354a293f2fe4ec24cb51192fc959352c2274da9892541265d83256133c9586aa161565689709a9923548f0b528c5c44553b54ca2824c39093224b88bb2cc27652cbb46424cbf20608296a5d85dc4997f2d42d48d15a25c459532ac2b48f0bb96a4ecb299e13b454790ab17687847a16176649190435142ed4f1aa2fc695240c911a679032ac958989622549f864aa64d41a467a9225648d452b20b13252d09d42c2acaa945204cb)
(br 140
(k 7 26 0x2960c529a6154b19f664bf97b12d564a7955286a39712922ea3464dcc993b4b462c8b33229ea199e1cc5942ca96a6e1a618a9ba8e5fd4509da9287852ca79770cf315652deae859d474c42c53f09b98a5252712d28658ca793f18a62c2454517e8184dd4327e2c579067852d7b51d3b48c28a9d903292314d5)
(br 144
(k 6 18 0xb11562ec2562f88b0bb1d4939b30b655c65a6e25ab687714740c40cd51062062f2448ad4541a62ed7727e2a6939031524b4a594f52452423ca31622fc4b49f0ea32d0b)
(k 8 31 0x15313a2acb08b513f25a55d371236a4564830935fc43d8109197325abc8c513a20458a0602fa8e1356d20620cbf8890ea5c44e881962548b789362412e5a9551264553b0b11474544092d0cf2a4cb041ab227c4484d12d32d0b0549561565a8d312e27c3f8bf126342828490b142c2d4c50bf274dc8858f225a4085fb121cc8a92a1262ac9d90b3544dc11e9b9161fc518a912e1e42860be32a6e60ca7927187594c996726a22aab8552d44dc5da1e34c2ad4b27e4b458c50d775bc4dc4dccf5e416a8a93b4ac4b49d88f40c4aca588b32c2d42765589d9263c8678ce2041e48911e25c548cb0aa22c69aa60ab454b792d17634c409660d22a49f88911532d4506592d32433d6f0aa254a288b22a1762493a2fe6ac4ed5325623c458952aa49c1c89709a40ca5882966324d509520a4ac4b8bb1122cc54869192234bf0c9163105584bb17e2d44e8d542d49)))))
(br 108
(k 7 23 0x2cc3a86f2324140a5aaa2a83511a114a311243c9182a93a21e4144597e26e464678ea5e89c9520932cc449392a21bc3986517e2a4a292e13a5389f023432a8624c5490f4dc4196f0e65445993111e5d85f9961668a826e2f94611e538a90f648c878bb17e1cc4f83aa8a21e4e98a06b22c3887916654c418658de314a8831a1e0de3985ea2a2a222ca9926274ad)
(br 133
(k 7 18 0x20c9d19e09d64ca98670be1d4d30de2a65a8a995a16a4f84994d29c54852ca713a1bc3c8953542745e94129216c5488f0d25f82ec5f93f5244c4d51521aa4996124e8283245697a27c518d507929c54a462922b45487316a324cb)
(br 138
(k 8 25 0xd087f12a5c4391aaa98ab206204792a2286544ce8c89672c254c9b82e8be45d790e61794dd3f28e17a93a8213f2d46905eaa68792b0b19212249c92726ec49050a2b121bc5992b26e6c4b882d26a54cc294321e9d8c1824d311311963395154c8b96f0b50b54c5030aaaeebc8a993768c4c5670b5354a284489b82d0cf5bc9f8832d45189750c0a8aa6bba6249c4b87b2e25fcbf0aa882a762f5771ac0ee498bd2ec17e2745052750ca890321eb083791e26e5982fd870e627c6588312e28cc98b50d62cc49d3f13b2a6b196763449c9d90f4d42c29ba56a4872461c61d432d6a495731643c6293f2729b979326484b39512060892ac314b52a20a6a185597e1fc4184f91e21e544a354c2f46b0a0a724dd6f105143524b3850d494dc54d0f1492ce3149fa065e4d51514ac59c23d0f4d4c9)
(br 103
(k 8 23 0x2760e635851a621969192729216a325431495e4419562925e45488b146234878c90cb5555310516432c24cab2cc2ac62c5f14e53c918831965645b15309d324771191195449a94b0dea284e9510ce61cb198b1512b45488b40c0eea998a2762a26490323c2c6499491969b84e90f0d61fc2488b19624c1e4ad16a5e82d4ba94f0ca43d4b06511643ca99434ec224a49632e25e4acaaa2a65544ecab29e918a19752b28c893a42414464478909172f654c5a87327627ca19630d26289d21e07552cc097b2ae48cb19435545d4b34dc2ac5e90f15a2d4598490d65c4a1a6a0aa2f44e8cb1664d462a8ab2840cb522e2744194f2c61cca987721e21e9b855a462545489b98a28ca284984993a5d88191e15126e468750ba2acb3028c792ea2244191e2743387f1672cc5a8478ea192248932f56f)
(k 8 26 0x544932062869d8308ea20c2596a1b44a8a91512b42682313724618c5194f26a58c9d85506b584cb1232fc2c8658bf26e4e8a08bf51420c499aa1561a48b03523c48ca18459264ac4e407735455324418bf2de5e4ac919082946a484d28a24c2048d04995620c8b08d2cc0c4ad07724645c5f8ab1062cca2846ab22244792b2755108b13b5d4b19452aa9b8a596f24651c524ab0964dc3985f2566982b22f91634c4e8a311a5e97654c10351d45147504909312f228a4656527e23c958649411525153b1611c424c2fd472064ec5489554c1945382d17e1bc3891727407f0be0d4c912e538bf35428eb68ad16628e4e8891aa2ec5f97a20614b354379534ec9c824c3c8bf29a41490aa248c1c971312514939412b2b0881ade2f5911471161d406552d651bf45ca78731aa274932764c44ed0f0c954c5754127e4ac909574dcc5)))))))
(br 139
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 147
(br 67
(br 134
(k 6 23 0x2a617ab194529625a3c88112d33c4495912d264564d912d08b2c698a462b636583098a466286ca1e2ac64891a4228ab28aca862c633d190a72866a915)
(br 133
(k 7 22 0x9c9265e95d1b23144c9710d216a4ac6288b2044f86c91a0e68287d2425642d424d4124622cad1520e617e4e42747f2e2414bd2b21a49587d0d92342049f152b0824d4916a1d4a99570e6484d50d520a22cbb02d563354918c513e594bc8d92722b52d)
(k 8 25 0x27450cc918a2545489317e27c4d4649761a43149908d4b4246ad89314265c9f92d5144d4a58bf176a6840891a8a524a7143246558272a2aca634c1a32332828584ab484988629672564fc9088d20a264b491929258c9a88c96727e4ad455042c29a8cf29a5d43494b2c626a214508a917e2acb689354c8295927e16548c55a3228aa4931145505790b192d5845049f9235142f49d0e627c658a90bca8a5f891b066c8a18a1853a322a49095f30643c3c92b28a6282d84894219c3c86f16a2ac9329254c4e9310c64d4d50d527e1a44f95d0ab286a089d1435242c855a8a21437863450d41525531531434659b149282878ba97e282418275491aa9a9610d51562aea1949484524aaa562a64ed6313b36454c658d514e264a297f1765544e8d92924649590f4c515)))
(br 133
(k 7 23 0x5e9551633065089ca466642e9a1312282bc9150bd4c42f4d910d52c4485e8d22a448c990b52c24084c5594142044e850a1a1f44294b20a454c90790b54e49f94b4845844c8569021ccac92110a52c2f44c8a34d5490388909494fc9324618c5d9570e64acd5)
(br 138
(k 7 21 0x2864ecb18a1a7e8c84083c97a214879850faa48505553724155306f62454ca295b1641962ed4927415d4ec5754950ccd93f2ce19cc488317e6492b049a7656cb39850ce2fc959195c426e29264a766a90d2f216b3656112b27643c64a6a26a55495943484554b89a92ea4d531)
(k 8 32 0xad0aa859935274cf4e44ed452420cf139296214b592b2c248c3b88129a5987d0794843646b1422fd650a31394d4365232964845fab62464ec9094928a2fc5094ec38c39452923651909b8ab4644dd2126a8285985393a2646c9790ce1374849da0a27c349453140572f4c51962aca4856cc54ec9a9790ab2748b11914d0c9484aaa6e4aca289da92274bcaea2b648cd50c909193a1cc4185f0fe69cc5891ac224c1dca3306ad8a1a0a2cc274cf0a2a0aba8d509197a525211b25d82f6b2a7233c3494331663ca794b29259c9597129a354a9849a0ab184dc5849097133c5c53b1235145f89b9b2524584671234d44d49d0a7276b192b594324d52a6a081466289f0d620cb1943166b297128a2d4658ab13a5e4a49352324e53f05e8ce66422cc52a618ad589313a4acba96327286931))))
(br 133
(k 6 14 0x20c9a8d52b21064c89588316a4856d05f97a8a85094b2542fc9195932c17a9190214e2049186a9428282f5150bf4ac5487314627c678ad1962eca7a921232f4d9)
(br 134
(k 5 17 0x29a28213a3c97a5442e87526a694ba8b5242354364a119620449915)
(br 108
(k 5 18 0x275410661743495d2e21ec4b9512761cc4f85711e2848c90f)
(br 138
(k 7 25 0xaa88715314926ec489d1375053b1492ecb785d9aa66c545431535c42a62a65ea9216aa189919f20c2c8972c2315470d9aa65f86aa1e1852da5ad533165bc6a94313b1fca28830d54fcb095d2e251c87ac626e6244ed6327e5c4c59452de5542c9616a4524cb13f5e42243ca561374ed1905ea8281939)
(k 8 25 0x2648c95920a524909770f659cba8828cca421ecb09450628d240c584819392ae264b7b1a58c448cf19691891b120cf1425e94954c4153f0bd27448c2690311259ca493f50405d7551c152a3a6a2762764844a84ed19314b0a0a1269a8314b354ca481f5052924e4ab196062a464650527232cad046523414498cb242524b515927551016c5e8a15ec3389d2de5749aa4618a4985a8ee54c284bf147524a09aa35226aa88a11aa1422f4484d3171504a99630bd33c2f5191265d54713532ca493f5e40c54145497931251417d7148c51d4113a28455d7f2066d4659352924dd0f12314228ca99711964845e8919324d52b)))))))))))))
(br 137
(br 106
(br 133
(br 130
(k 6 16 0xc5286b182ed2d42415e2be539764fc5e8b517326c4fcb715320d3113d27e49d1709eac69185db1a13d1ecc915929254cab94f2468e88e8afa925cc429652ae48d15)
(br 145
(k 8 28 0x648910a25344089913a2c450869c8b14d5e43296f0f60caa79531021928693f0b650c2729393f10a116b18af8f64aca12bc24450b2e12d4257713904290d0f6579533243194f0c924267d4323a53462aae17e15e588f20af2fc6f0910ee4684888e95e5e8488712d2444ac9310ea284428538f610c298bf1522345d8892d40bf49c4f4c90f65bca995e4fc670750772742fc9508b2844c8578de14c4246b1f427a5786f0f25349c93f11a14c4a8e614e4d49e939262534378670be2d44c8910fa2844e89520c112509310771229c88d23a2ecac88b08b29c4a85ea121425484e4959421445e8952bcb7)
(k 8 27 0x4d5894fc5349e84852b29259c2988129a9f8510fe22c9392f0af4c43248d0872625a8b189f99249abe0bd1523685f1422d43d9064e48e8b712b27219cac94d09b09b5cc28412cb52dc989870fe24c238af08357c2bc2b0772e661caf8af19c4fd9313f16c4589fa663d84d8da29a4fc16e22c3da72989332e62568b92f28616e29c4389d1164197e2925349895747420c24e50a624fc8e850883274629090da2885389f95e64a5a2620bda62234a797714329cbf1622d55f1524e4398c92ec4fc2bc4fc8e96e27e64a5a66c988508b624c05f49c5b91709d20c6490d286968512de4bc3e9892ba5f89897653c4309e9310ee1fc458931310fe2d284ac62224c43ab3617662864afe1064c88d1622a4524539672ae444b513143439abe1369c8b723a448649713225f44e95d16a1a44487923a594a689b26a584b38578c90f22f45a91d26a4ccb794327e20cd489b2ce55d492722dd15)))
(br 138
(br 130
(k 8 28 0x26c5d88b1372dc4293330e1265f84cc9127a1853f33213e6283b8b2276598664a18b30c25e462a3a538bc97320661d7f0852bc244bd09f49c06f4c4bb0ea4fc3f88b1225dc4d8176988de4f9321365248188517a6745994315e5e56109163426ebc824d1d524790aba922157113b1328783144b2ae1dc9e8850d657c4c99205d8c9594ad93222cba94931a1414dc3a95b28ab189b9455349e9030c94fc1769ba760af2ed3109314e2ec831273142bcbd2e28c8a285d84f95e26cb597327643d310f24f441971192b48c393f1922f523)
(br 145
(k 7 27 0x459763325e44d58727a6bc3895e09d2bd410be132398bcb3a0855e5771572c42bca1b1613a2386714349c2644f8794344ecc510f16a57c9b92f30e598449370e6204ae92133210c359272f4272a2ad22424fcad8734640e68c96e0f650c6284e94131a1d42f9773245e95d2d21925889f0af2d4b08891065384c895881464418fa24226469)
(br 142
(k 7 21 0x13b0a4a76d59952a61225e85f90e0ca43d3113917a9f8a2a9a0f22c57113728a61c3f8a731e5c44389c899afe4dd571572a68189fb3a2ba9d8ce8964c454d4913717e4ec9a99d2924c4770bd2762c50f5042dc538b31842c45b8b313e5bcb08575372bccc9750da1c43e87517e4fca68bd48421e29a5fa725752f)
(br 144
(k 5 17 0x9584f55f324a495d2ea9d9270c94fccd84897619237895a6220c5f89d9574e44d54d)
(br 151
(k 8 24 0x5f859c9132a3b8bcaa65949e8598aa5145944e4588bd0b186a2f4af86d244448990912fcba8ee29a122b1a7a16a16e2ab2a5743254519149d410324af514a0ad22b626c5aa562721392445797d0775a4bf13e4accc93b4c42247d0169795345f88302d2d45955f16d4fc27d410856041554306b2869e8b293b1264dca188b27e1544ec811762fc7d12b2b626441a623142ecbd46420c988d205d93e3b8b709a4d441969206214598b117a0fa4c85f0d24650f)
(k 8 33 0x17e135524c91495ccbc97f27a664308750f21815249397f0da488a490626ed49952da2cea288111226e2fea2a320bca6aa49455a413d4cd3b56c5b48c9454ac5044d55f43c5153f05a4994d43484ca826645791913b4fc44a6216a10226e9a9922f43a89a92220c5bcbf0ae2824393f26649d430bd276ae8938a485f9324ec3eabe13b265370d226a878b71121e4b892b54c1e4a4ac255c16e9d89314e26c579192c24f4b194328a5249b9574e41e4959332822ecc097126a16c3989110e66c3788317e4e4939612ae57d4d))))))
(br 153
(br 89
(k 7 17 0x2bc4bc992fc5a84484487f23a4dcbf0fa4e8af94e2dc9d8a90bf0ea26414e4287f2c49793b1265082a44c9762dcad9452e229c508bf4144ec8d09597e1fc9785fa3a22e5888d0bf2d48293b16e4d85893b18a0e64e92f1528789f83991115e9385aa6e4ec5b94509c9625083eaae2342b84713629c9f)
(br 135
(k 5 17 0x10a2c65b89693e0ec1794f0be19c4159713b2c4194470fa4dc9392f0bb26e5f935)
(br 152
(k 7 15 0x439260ca62819a7214e5782551d2fc1655f0af16a9584149316a29ca492207f23a5388e98a264bd11113719c2652d15e5d85a89589f0a72851158457c4f89315e26cb894d25a264ac9391524e86043fa222329c8b19122a4258992c427c5d89d2b2524d492d2724753b)
(k 8 23 0x10d1634140f28894529a5242925f91145c2fc7513e256a785b15b4840d394eadabe6489a88e1115056723a3d824458a2e4bc5f1590b11350c9444ab94e17ebb8b722e19c59c154bf2ec564470b63d91d13e968a688291117957ca69432fc8689f09d11c8e85b14d23a16c7915b614890af206434ac92d4dc13e828285052f26497f2564d41551d0bf14225a4690511d444a484b5042924d8a715e112888649171ec2f92b16d475370649594443496d1225e55f0b116a2749d92f29a1b49a91d1f4a188e8a718a284499434853f08b82383c89d2fc2d9375045794927a4d43d93b534b39434e4284648888654741ec790c92fc474444a708e0d4d595e28a57c3c88d2922897f0791b45b52b07b2ce2ec57d7724e2ce8b88b96d28a9593b25ead9390af50d19))))
(br 142
(k 1 0 0x0)
(br 158
(br 98
(k 7 18 0x6711921e122828c949c26c7b0ae48c2c47d0932ec214b308b18926c3f86b2e256c98a2206b49ca08599763984f83d9364ac87842a461f41168892a0a1414910852cc5d96e10507b3244fc9113a4d94e0bb55cb4898a4e324959452722be908a9a5a13f4151921e5748708714e2ec598b74ec2564487b27248c828919761f45889d9392cd17)
(br 93
(k 7 22 0x11215e17b49d6331a574a4a0a24e8c94f22e1ec9c92114d4dc4bcc913126e4ac9c9192a61cd0f1314b425a9589891617ca791930a4bc9ba2222256d3508b2624b53b13119250429d1908b4844c52708baf29684c4af4342142bd212444c4489170e69c8afa1e1929d897a8626228a889129184e92d276524248274b513216c7d12d17c2646716324c0ea49c399372fcaf15229cb3)
(br 130
(k 4 13 0x9f94d634a29692824c45b9432ba22459949)
(br 88
(k 7 24 0x8894213a2463da72464498851521fc2f2284592864585389b23240c6709d16aa08116262a68b748ca12822143f93514e26c4995715f44448d3b09b4ac4489b9664f85a92328a3488c87b29e4fc3e9812be27ca29032761a4549595c42bc8c8bf2b21421744aa7213245ca29592824ec4a88517c3485b8ce96839855d7314e5049c83f0e64585493606b1ec9d07b24ca188932456458c7d15216c4590307d1a4c392d1922ae264bf2724dd0f)
(k 8 31 0x246106428610ce50c4ac9c820d1915e57ca19272ee084b495328219ca690e5a834a761f40de88853a4616a9f8bf32410eb192f2765c44a8348be4e4b70c90d21f4359311062dc8b0bf1cc0d6508979692be5393b2464483249d9830d62544d91217c2643a88516e4ed232440ee91a1e0991123d88b25e4ec3e9230e615c55caf27c21c0a14447b0be4e4918992e22bc1ac8d09b10e2449f9925394321e5484484fa5e2dc7f05f91248c4587b10619c549370af5cc510a721e0e64487f10613a509391362dc9b9192ba6245496614e2a45785a8a93244dc9131a5fc17d3513e13a5993b24c122a48b8a721d45484d8af32517)))))
(br 98
(br 173
(k 8 26 0x6f0852dc3e8811321fc2a53927657d1924643c45c4c97623243c5b9050fe2a48896621e4148910540c2dc9105d9325e822c7916e58821d0f2740e659903222204438b717a3284d88724c4ac28a428752dc1ed3913b25e4895f10543c20c48a461365889d11624ca108ba7e49c9595729a1125d8510ae43c918b38f6648989052562743f885242534212534439063693b12217c2444a89913a918489422cca711108b48ca089c92d282b895f1762624e83d94e0a284848ca114157c910b70930ae3997a25e55c53932189324958bb1261f44e88921c2dc538bb16649c8794107f1450507d0f61843c9092461d4a194d3125143f89120a13a5d92145cbf)
(k 7 23 0x3c84e5172de9f81f4895a45b57113927c4bd5f12f22e9583e9760bb2fc6d1414ec169505274142be959452d23d8a6a1a0da5a43490d2b264488a5a1054fc3d84e97e848a0a1e09cb0e9f89f2569085083c9368c8978530fa4848c85b2764444f8b125a17c3484f8b728420a489529189793b1091b4af92d0fe25e4186490e27e8289f9424641221350948ca708b89f0fe4288c9361364e84fa224ec5e8930890fe8288c95229cb3))
(k 8 20 0x4c5050e6594578b113a2ba2be98899057a72369052fc4c482a860de1cc578b1272274b987729e3584c86d25e4ec2fc910e650c3e91a1065dca993b16249c828be0a92be5389d0b22c44984e9221f4b512b29e1f48c95725e4e49089692b44493839a2e50c9d9922863245052f1111f445d092ce23422e84a0a4ec890b525a5343987d22e24c5786f4345042625aa7687849c9902647549cbf2124ec3f85709924c3b83e962234878a914e59855c9103e9924b49d0a24ec828418a72d42ae579622768b84196e17e17e2bd312822f49d8b70ca29c8292a0672745386f0ca46417cb51122dc4a8d60ee2dc1a4a723414e468af0432fc5e90516a1224191750c45c324a716a8681cc43c770ce20c5393a1f4829190be5989387509a1a4358b106f2bc19c7b1064ec214a708b14e4893222e2441acaf276444448b32a523)))))))
(br 134
(br 136
(br 100
(br 103
(k 7 23 0x3284b96a29a2984b99607ea297311217c27c3e90615e279831231375cc4492d2fa17cbb05a8fa32c3b92616a16a978d626e4d84f8b28b9a8a4b49d5b42e6328695041f47113509f2d47903595e17c4493d0de5349093928220c4d9272e64c84c87911221cbb8a7a165e8a092d26a4f4c28992ca53401e4d496985126578670c24f434a8a5385a89d08729cc5)
(k 8 28 0x9f0ea42c3c8e10d217c4398907717e5089b14d27a0fa6e44d844a2e21cb38d617caf099a8a5e8438520ca5145514d03e8531ec3c88d2a640c9396927242c969412742089305a5f4d48499121a42f96a1761260aacf8cfb464e90b2e65dc658da16a1549184da8a4dc2d53d29a5383364e8fa54c5e85525e5c4a093930a27c508a715b1a4d2857ada6545f82fd3351415e4e88d2824b56509d48c5159d0dc86f274992d24b826c22c6509b29c4b4a294127a4185d11224c9d0555f42485f0ea1172d4690871c42ec25a3d8872165f93d2b627c5386928413a438da0e648c27c4d90e4c98a15b17a2bd3330e6144cd170b50752f4931162645096514d2fc515b10f226695899ac62829c9530be5a45d90b26e49d35))
(br 93
(k 7 25 0x2845954d5a42a8508ea2dccc8155176245345f2e233c564bd07d2fc1d57907d23417e449261124f8448830920a41387f2fa24c5a8b721c29e449272424cca70c53643644ea5a4d410a398b490b2844987f08519c2dd410b60fa5997513e3264e8364732349a84190e29c4c45997e0918e6b18bf13a22c338ea4c8a09451454f49a9330b61426993725a1146784c9023645e95e2ae6548b82f9a651455c5519e4c4c29270cf4d43a92f1334dd39)
(br 149
(k 7 19 0x538bf0b2af97529e4f45c52d2e6998a0a720eaca93709948c29a6993129e17eab85a93a16ab19271414e49b84c8693022045e84b93927abc9232ca54d2d137334c512f2721a56915b4d4326b28b52ea27a9795729a4cc9c89ca5a272988a6a4e4d50b0264c54b44b53713148cd9)
(k 8 32 0x2460971125049d246598530b621c4d86f0fe24c6588b18a1124183996e112b78628d23344681ccc528422c5792d42c534a717115e698989272ae4cc9e8b32d42ba4c85044c8891e40f25aa465c4a28599a64f83a92616a20c9b0b513e4688b1692841328599a10e0ea4f9650ce4dc4d93d28a2645794e1362624b4a68711022844f8cd2d44584f8e627459850932628cb053a165eac60b88a748c5fc66942142578cb13a4f8bd17e2c89e9311a62ccb395d24e4d43c8cf08912d4f4b490b1c233c9f2e2c68a08a293d2b2504979532ee9b8b9ab62f4438caa162fa9685354127a2825a98526249c53c7314d20622cc3a6e15b0e62cc20b8a5e45f9a513e4f45a9b54b4c515b12119a4dc8ba8234d691330f6624859272c62cc2d49f30e4bc5385f10e6784d98d28254c8593d17a164c295e0cd56cb798d2ce34c9991724e1d4a994d4d539096a6e21cc38cd0aa6549a8be92d58c578791692fcd9))))
(br 112
(k 5 22 0x16e9a943116484a683493e49c4b52f0ad48c469571224f44d4931122d2508cd10f2f48584d4cf3244d4bf)
(br 154
(br 100
(k 8 27 0x13a60410e20c9d0ea17c388a71392465fc929172c649c498712bc4d8ad26e584a189b9455045e4b50ac8f24258d0af19654c4d84f1f4286d49614cccf1450da97650c488d625ade8daa725a44b4b51262de2d49c92e19ecf92731219e53d730af2822d55f1091441ecd309d26c2443d9421222d4a192d29e9985cc7511a284b28690fa56ab626648c57d5b53457ca08a0aca5c4b095926e2b4658b509743c919274f42bc939771221f491a162e62445dcb3834a6e50ca98b3abe0ca5fa8209d2464cc5fa822f47310e1d42fca0a1e49d15)
(br 94
(br 103
(k 7 24 0x4b461c57d710d948cad22e25ac69752fe326b18530544bb2724193a1c46589196608348c5f15f24e2ea5698110e51421c3293217c5996343c49d3108712e48c428b70a26242fa120e64984194e12e13a9c8a72d4978248d94dc504968871262749388526e58c599090e22ecaf)
(k 8 24 0x13a34c4c95b12e15b2ec50515154498a729a4b53908259456c3229ca8259443d5126e57c96a8a2e64556109921eac83d8af4240ac9764c909544978ce94524e322a891506b4b55b05f932b98b514225c5685d95e5852304e9220e4309272a6234508ad0a26244c8a70a0a2a49c968a74e4ac9951e41328a8ada726685e4a71a46548a9171762b4998bf2a649ca194d12748d0b13715329a21614cad923544baaf22ec848a7286514509812b29885f45dc4693766c4dd8929e605511236e415abeaca42c978918bea1e56d530971446e46503ca464c5271814cca19450a7b265ac4990910e2bc48d5b06925c565614b42cc87a721714c515043a122563497719a43c598af109244568993124549b961694d9))
(br 58
(k 8 24 0x17e2d2939451372562be8a89110629c8788d1372cc5b8919155945f93315942c5d835ab49912fa684d4aca1f41e8bf2646ccaf8b892e49aa202dd515cc990f22a2859422e64cc9e8b5176674d31230a71a4878492ca4cc6689160433c5d85b07a5f4698a70ca1f4669732be2dc28869056d172ce49c45d3d2ec538692be508cb12684845d4d2fe334568352d229c8a8a8a1e50cac8991269c84e88d26e1a43884588d2e22623c89390e53cad1362462749115f24e4dc4d91520c25c2b4b70912fd5905b8e61449389319e1ec32933262454438912ec33c98afa1762cc3399525e57cac94311633c6597115e275090418af48c6596321226c28893334284284b719e1223c8651332c659c9bafa32c214b30a229e4e99304da12b493119a4550f1b922a5f4b48cd4e4d9)
(br 40
(k 7 27 0x13c48c2dc5f88b2b646b062cc3d8650826c9610bb28aa089313928413a5d8b74245645d826d59072134498a117e4c9612821942ec9d5cc2d29390b25a534b08b3272424bcb0215a6589c885af25a84e909302142424a194d05a24c2f97632c5d0fa28a49d310d933415a4c4d91a419aa0a6619a21515)
(br 76
(k 8 32 0xbf08709d1cc2089715e56c488552866156507a5f4dc90a1e4de82cc5787b72cb889b13e16c3f9370f233ca68a717e1224bab26542dc538d215e3e84299a2e65689986783997648d5132a1a45444d12742d2d00649d5a4dc9ab266244858a70f22b4de8ca145454b88ad0690afa4653d5922e2448aaa2ce8a08a089f48c334830fe23487b120cf4dc930c28aa9c89ba620ad0e25d88b12626cd78399661369586f50f4e448ca71511243d82aa620b748ccd0730a72b49715b25e4e85692b2bc21443c9d1664e4bf1531532b4be87929e2349688528632887a2a6c89889890f12e4cc652822164e4a08932cac48bf29a5a4538cd1731412d2a28cd214a1)
(k 7 21 0x10b16e2ec4f923212342594a10a124c43d3d03589b10c498b20f2568a88d22462f89c92e10b21c5d92726e24caf93916a2cc4b94d1964cca702b22185f21c3887714e1945f89105e18caf83548c29c9713612e4e8544972864e48789b32cd907915a13a2c8930cb16a38856936282b281544395a6c945173424cf))))))
(br 133
(br 100
(k 7 19 0x6d4842242bc53a466e44d86d55c26d771390935044c9a92da4ad1514325a4e4cf08aa72b788aace15e3384d849aae2728a92214157ca7a6628229cb38914bc2fc4895b0892bd1705a539564c49150d25944893d2464ccafa4e2564b4a995924650c7d)
(k 8 28 0xa79271261a4c095f1362d41e4504991360992ec892c21235049e9275649582d57f4855705444696927a56490932b297e08b92626c5fa821b4678754e425619e9c9235045d9a52e2614ba848cada822056517e1f52d19a0399322469689b29e24c8ba822469087531409b2d491a82658046a46428d359492ab24e48a9990ea56848c45cb5504b094f27a4cc928cf29a16a55ca196f34a614a99172b24b4929952fa1745f9714e43a927242578968991961d45f9274c40d222e57c42ada234289892ca65466855165264568915045953324e16e96862885664544968b4a4a5bcaf9273329197716558431456a4216a535311211d4a105055b29a9c95f2ca21434869af232c53457ca11065f88d1432565385f8a74544c49d15a139454991390af1a6ada5a2a616aa099e2ae4b4a99772de57c3a92725650c245312422b5232f415e988a19324e4d9))
(br 139
(br 100
(k 6 20 0x4bc9b84da662fc15a9793d31a9c8a08ca1425d84eaf2272b88438ae13a4682fac226e654750568cf505451950cf4e43ead212f515090bb5d433d2505a99e6145f9691a450428a5dc6b3129289918a2fd23)
(br 94
(k 7 24 0x15b18a25ca196f16a1d431444a6e1a45047909189750525266282495891334bc938c495b15e6545a97524a5acb79272ae958acac22660915dc3785519a56444995504b09254e42bc2d5415cc49c132a89633155f0bb424123565632ce57c2f98d12e4ac9392f0bb4cc3c86926e4e52d0c8895a5aa29390bf5dc2b4bb137624d9013a3986958c5b84695a9187b0fe24c998b524e4bca18a292e26e4b492a720694dc7512d424cf)
(k 8 21 0xb70bb2c62c65f8af18a1e4a6891ae210a958afa664c84294228a978a2a120f26981b246ac6968a6a7224eb092516a1324b410a4b48d26e3125089315e5d8565450f2408be8992b42c6678d22ca958aca7a3340852643c8ad2666656503e24c9e9570acb56968cf31426413210a46a8a5d8d334a2fc4b8791452b4348469363342653d5a429a50877196694578cd2d22353913913911ada8409695f4c698327a1e4ac9a52d418a28a5d9024e49eb2a2a233c448a117e624b98510ba32c578cd0d2314b287949541)))
(br 151
(br 160
(k 8 23 0x9926e2446acc93143155f15e1dc324126599312642bcb708531424cb50891323188796357c24d3d16950c2644297e0b524c628be8a8568324812bc5b84d9322cc918b533c2b44c8a222a09f214af1423142144986798a2845f87f14e2d49b0a23485b93d1325148d11513213226cc91a53024684c90a2be448408992bc26d450af33d33048a2a4c4ca8a731250c6792d15a514929592ca3242d4b6aee1223490f256314bd13d14517e5787709111217c4c92d14e2dcca97a1922585119e5d8498a127a0ce3f85b8d2112578b509b29c1dcbd09950ccd)
(k 8 29 0x5c4324c51454dc3250f24657cca92d0d2159244b49390af4b4509b209113d2bc991022724c4bd1545158513921e17a9192d0913255b09c95e5d44690f1b26783a945192684c2857ade4b4650a6ab217a6796a1b2234648fa494176a2aca27a4284b99a13e07d204b188d0a195e244bb3245b83498a18a699310bb4f44f4bf1453645c4c8987356234b99752d2494be95d1a64f52b27219e87a120488a695e6495b0bd43c534a99851e42882f50f1572bd7d1376542bd8904d8ea5682d2a695e61ca990f27a56cc485117e274989952d429ccd14509b534d34e49195f0d25746c9430fa214b2a2a0649a6628af16633d33))
(br 100
(k 7 20 0x19e1226297b51492899594245712a66245c52b15a2d425c2ed0f12d2d434ca70ce2fca19210c517e1a44f862a5a585570ad976a28cb1572bd4114153425cab8b8a8662495ade28643ca2a2a193654c2891116594508628ea454a28cb4f42ae5a5150ea2846296f29a1f5371211894f527)
(br 132
(k 5 17 0x1652de57cac93114f2ae12ea984e9762cd2d2a22bc488791425f4bb927286262a689f)
(br 94
(k 7 21 0x5949d15a25c2355128615a699370d95bc65825c489b24dc469412cc2344c4d92c22449384193707311a4c8910f6534264b35646997612e2644388d17e14c2f8690399765b9121225a8939421b24945a8a191257855c4b5512ec5052b1574c421d5f26e538504b712e2b4b18a72be2ca6c857ade53453d430af29a9b8a0a6229a9399e0a6282ad92d2864dcc386916a6552106750f2e6bc8bfa6e5bc5683ca56132a192745454ccd)
(k 8 26 0x9b85fc5a5272de5dcaf97d0f227ca794d5649098f2ae2fe9892d0a2965564c793729e19eb99571424b5631514549905a4995152b14543cc68364cd8a8a5a4f4bb915312594995c43145090f29e32c6c9312ee346968b524a45429869204545611510215572ec9916a22456cac8ee0992ecab9421762f8568f21321cc690439634b4cf05d91a5384c8bb0c633d3719615a2b22fcbb2bc4b421cc54ac2ae594992442645755925a9e84c89689921c5f8b507323431830e96ab6678629221329e8cb43c55c2c65fa6e0d2a1999099624288cb4542845391533541))))))))))
(br 78
(br 183
(br 67
(br 135
(k 6 18 0x1ec4689f0892a68e91519e59c16a4a8534d413eda9352141aca915b1925689194222a818509b206355c3587d15a2843d93b2ce4b89195b19e2fc4ad5320c18a918d922a33d87096a3a2ee9986ca762349b)
(br 129
(k 3 4 0x41a3a96933)
(br 145
(k 8 25 0x628a297611a9d8bbac236a5094315b4d433d1d14d42c3253d22a01ed353245e97d1324f4bb91d2e22554f2be08d510a28aeac842c9e95e4ecac91d11abf86291d36453c2a45725c254594a72ee56c53cbb21614cbf06b0ae364bfa7213f2b257cad8455148e85115214cc78d913256827d7712e988a885717916954515153364468469325345155922218a988409312225d86dd7756c36a6294228685aae0772a214cd78a132eda8ad1b215eb28c519625d17)
(k 8 22 0x4cd3d32e524849152a2af99b2a661c222514a69a698822a5fabe85864ace0d34cd1711515f2fc8b8a10c94cc858d919e59d3523a1020792d4578a29968889915a1065382648319642cbd1762be2ec8d0da94e27654d673362cac38678a6106c78570ee2043791d3241ec2653108d524a884192e26c9c8a734c2ae4b8490c94748597e2ae29ab395b27e8ba5a04b9922bc628a1095534b48bb16a0a154d5b0cb5dc4685091d5445d4d34b4b886989b19e2a4488a71fc1ac5a95b0ea2443b8a715a2ecb88c94ec25c5091d2b2234a894d0ea144bf2162254f))))
(br 112
(k 6 18 0x1320dcb109321e071124970cf474648d307f27c4bcb112f42c9196a2ca40ccb0970c919ca90a92141d45689515c324bd12d2725a49f99530a534ad9311332d45890909d8ea9e89986e12d4bc6726e48cb3)
(br 87
(br 155
(k 8 24 0x48cc92ae2a2162bc9c115222467a8a2f433d110a2942998a48a2af2ac8444cf2a2b39150ad36432458a7222e445030b14c44e4950c91a64e43c8b53664f85456731628a8a93d2723649884094212ec38cf2062c8b293550c2048887d0cf50c4553114d5ac9d86784952425cd90d945d1d0b48de262329172be6549e8cf14259826a6488a8f2316969395449d9492862928e88e88aa725a53109c9925d8bc9394f468498a2207948c25c650360ec968530de24cd912319b534889312844c44e51523a3649e8a12cd2f)
(br 145
(k 8 25 0x26a1795451d27a0ee12f29c8a8d60f63e869a8614259832976c384bc9a8bb346634b09652766dca194e9c8218d314c17ad39592222c4338752c614cd907b19225c3195321633c5887742469c6cb5e1bc4446cafe166178264632fc4f8731791732869c8a8a5653c214c929a2f28a8a293b29a5945458529eb88a8ac2272b489c8d95642c4a7ab61628485c54342c5146ca22ab864856cc927a4e42eccf1dc1dcd945c0d95155715756c66ccf0ce4f42ed5f16a42d31)
(br 150
(k 7 24 0x16a2b6959390f6474284bb06a2555114e4cc8489c856d79534b489530e1bd11099266598535515940ee4b97e15a368a6a160ad25c8e85517e1b44a87b364192b88952a64442ae5889556c2cca71451b53d05728a1645da6223a2b43d82c59523a6489e93e5a4859534fc0de4c47713e07c13e4b99626c164a709b50c1bd630974e445cbb166678b386799517e5449714e17e5a85a9620e62ed6921654c9e827c971dc67)
(k 8 24 0x17e6481ac1ac9b22a4c4598632729792e17e3b85e4c94cc0cb1622fc3280b03e18c29abe25ed38772ce454a79929a8678af8ee8b857cab858a7e5cc9d8ad286a891119e3649e8b531a58c565392fe2d24545e8b527e27c298bb0f619d2b1664c46f13515116915cb18449170f29ca5e25eca8bd05f92e454b116714e9887b11527ca78b493d1926349597d55c1364bafe13b4c47717317345cb892f4cc133324ac94957cad93f2c627cb39390ae889a61a645c9a93130e2ae3ba1629e6551d))))
(br 57
(br 139
(k 7 22 0x6b0fa4b8a12161b4328910ae24c1624b84d8cf3245a95a07c3f85a90612eaf85a8f62242564b97a27a1ec8585734c4dc3d97619e1dc29a46077102429350d62443283b87e2b43a85693925c4dcd908d33c3384e42c4d90ca2a269896a9211a84a8a22891837a8a234698ae11a34c7f1371ec5451d15b2d4b3)
(br 155
(k 7 19 0x5f467a8a2566c95926626a9889aaee1ec5145a8b34744c4a2a7228a192508c516a888a888ea72a68a286796610cbb88d0f69184c8c92222d45e88d20c26c531230ae1a69c8bca6a16408c9917e4ecbb8932ec0bb4d4998ad5149191d2724c40f6a2a222d46287927c2fd03)
(br 171
(k 8 23 0xbd02f3643f0b34ecad8a12ee1ac6584b88131e2f44745896632c0fcbb13d32425c524b357c25c919423b8a983a8bb48cbf03f03c25c930b3246454ad86b27a32d2b03f0811922849b17a2646f0b516726258a2215b2cc3586f27a4684d8f621e4e48e89317129259ca6a5a3143a91127c28a4549687510a2255129240c2cc8e9b2166628698b32f43651111d24c6584e45914d3243d9762225353d15c444af93d29a454b99032924e43aa660952ed0b)
(k 8 26 0x4b551212524ac846aa6204358992b657cb486d11227233a9a9612fa474c991512a9189eb1623a9882f4b335626cc98364b10570f65e8c913e24667887a66cb8cb83f13e4e42b8cf02e26ca297f01d53d5314526a332455510b12f4318bba663b82fcbd4fc14443cbd4745d4a285997a4749e93f1d44d43b92628a254cb1092922244089319e56ca9867a9e0e2bb88d12b32c4c8d31fc9708306f03f2c5352be1ec4694229e4fc99923262a684ac2f5772843393103a5a425ccf1b262c628bb44432632696a1e4543a98f1494cc4d4671514ac508a99924c49f95b29a256b485ea2234d6709aa664c4a69111315f4468989712ca40ca68cea6a96843d2d0fa70c6c8c51928e9670bd0cb24daf2e64ac4b4998cf4fc4b46f04b22a23a4b843c7727c4d85334c4c49c86f27e54523035a9e0bc918ae5fd3b0751a648d0b))))
(br 72
(k 8 25 0x4d45e8cf9391064fc5f8cb19e91850ae631429cd905aa723149e90355c4d50b0a74ac15c1ec4690b25e4ecb989b1dc3fa2e26aa49330ad1024ac9990311717eb986d34c17315a5fc95aa2ab8af94e8a8bb86597a1744f83b9325cc2f4afaae4fc2ba621264cc9593115a2cc2345f89f48c6705389d8bd18a3246caae4c467a461b2c387f2065249f86722e24d1d05099256441846a3a26c3385a99e32c6c9030772b46282ccbb1063648a8c52f4224234b32fd0f06ca6a0ea8e8bd2862b23788aaa62345088799256c9f94d0774ec8591759c4bc544bd04bc811dc8e8672cc2243d8a60cf2d45f92611554491a7622e6584494225e24cc5050a8a9988a8b525e2653d15a142514679b240c5146c96b13e57c6793b2b22642ec5251d1322ae8a8539b226a508d34bc999034c42841bcbd25537)
(br 77
(br 135
(k 7 24 0x1592a65a4b59873425144bd512c258c2d2a8ace204b68c92b626a8a89e9532625244695b1922a422a59a3a25e5f8cb1a6b88b8a9e2a62c45c450a5e958c516707b2cc8a931256998959354dc6745993128a2a4a48e9a3a364629af11d5fc10d370974ac4c5590b32343653531e69c2cd874ec22a5889d9960ee598c5106234cf)
(k 8 27 0x5aaa21352c4449092224f4710b116a648848712cc509311375d4444a8935262bb89b89b92e9981c5390955e4508a6a6a0b125d112122ea41a2e2562d29793113b4cc8b97706ead84bca12a44f49b91529c58c0eeb991514e9c8fe2d2c78539b242c0974dc849151bc538812622cc698ad0fe54c8589ba3a6280a69b99229a6290b1661b225c9896223467041926324a998f14e23abb8545312223652f04694eb99711a642cbf08308d2c45093b097164408cb0ad96a2149b8c52ea648588da12e5f85888ead65948595315b4d425d3b31e53c9ba5626a45c8e93318a5989a8c923a2fc1923b96a698ad93126a12e588930ce5684097531e1b49a88d1b232c568bf29d2d012e3d94e2b49d91707b1d4314833244986f1372625887f166234cf))
(br 75
(k 7 24 0x969351234549922e1694d49eaca1fc49966364408570409b28e85d499534314428d923a24c6b19e23a5a8cb21228424c65a220b312d4d4a69110fe4c8a10ae5f816a4982b9961c8c522228a548ada5627a509090832fc699920b5324628851b2264508114a913e45c4099634c7b)
(k 8 29 0x6f01e48e93543cb313e2643294d0ea444276378a48ca1e4d30b117650816a678630da2b50f32459c369152762643c98715ab985985616a3f8ee06f0991e4b30ea40ca690b2222ec648ce1922cccb1570771fcbf04f8ee23a5f91524c5dc2c4b30f20f22d44a86727c1ac990b30fc3188aafe0ee2985689961c0acd903f32c678bf48c2b4598930f6288408b39353249591d1520ee588990a219e3c82f07713e2d43b11d1490469788516215d0f0b31922d4919b30dc1751ec329761b49f8ad0370ae4988915248c1dca122a4cc3c82b0c619c5301ec531dcd3093176324bf0bf1263882b8bf1662464f99617e2d4428c52a21bc589591524a8499b240d3709b9321e4a79031421428889f15a1763a89307515a64888b0e26e6781e5372d43f8d309b8ea42c3f86d32643c5a8672fc8307b16648c2125d8ee176498889120ee678419321623387f19232d17))))))))
(br 190
(br 112
(k 6 27 0x5342226499e5a9790aa61c368c892e5c4658b30fe5a4ad8ba9322845889c8ea1322d53109948c324ada162145e891a120a644895)
(br 57
(br 139
(k 7 25 0x324c09591224e45d94d0471b533133179164cf1a6282514b2a4619e5684cccf2f28e84b97e62c12e15c5908e6c84d8f62221769687915a1944b9352724acbb8b526611aaf848d514dc48c7508d08956c570851ec5151d12d1fc0dc5d81d2fc224d32cc55ca28569b24e48e84749433c4489b15e8589c9651454d44688132a4242e83aaea112858b515b49442c5e8f22541d484883364a1)
(br 155
(k 7 24 0x1392462443c859192724c58b315a6349a84d5455e48792b099a22968515234541329a8592aea889681d50f33d3b05913e314598a2a760f2989954744d427d3124c4442cea2a662be6c93b0a2508455412920aa324a4a6a4e49986492d24654c9a92b3925e51123a5d82642ca2220cb298527e244878ad2a245503)
(br 171
(k 8 22 0x42c888a7ace594a995b20624a12e12e918aaa0891a7e5241b22829993925d3b15b1b22c48594929a848364ada46a28b6856d2d48cbf96129e5ec4493f26612e9c90b2065243daa22464883a86326625a4cc92a7642d1d06f0d625a998994ac095564bb0c625c25d3313b32c314930c52fc2fc579b22165087b21c3141d51d1454ec4394d17a2069292b19214459511111282ad8c5a16142314929261925d892a662b85f8ada46324408b12162ccb38992be5a515)
(br 179
(k 8 21 0x2b627e5952d0c94cc56c99a8223a594474c195f1322f4972d24acad90943c4b42397615918a254b49452764b9b253457d1512d17729a4e4ac8511665e44187512a66cb48b514156c971b288827c8a92e6984fccb2be27c27d0f06b314cd86f10656c474bb0968cf4fc6c95f15b43d650c534c57d1521c2ec4fd4f42c4b4a090911d564a489f8c90ee654c28cf5143788311131420667aa62665a969131222ad94d1114ac26aa0a2a19e8584d91a2ec67)
(k 8 25 0x9a896a624ac92896a12324ac87f2922e24ad1116d141514ac93121e998205411621ec951352f64cc3d88d2224c4d91231928a83a88719e29e3fa3a28a27ead9152fe364cf87f13f57c95aa61614fcbf9252be43d030afa6a54c2b8d309548cb189f27226656d0f09caa63f85993121ea4867a060fe21c21d034742be9891516654cbd98b2061453b12312353cc505988d57c4d90319c2229687f1b25a4a99511424e492888a824d43151d13b43c2fd8b21223a564af9354c456d2309694122215d5b2cc544a095318a5351525c57c4cc9f11626c530cb08ea664b92319e14c4f8d31362cd3f5dc2ed0b)))))
(br 87
(br 108
(k 6 15 0x28a32855122262b4898ada61420433a5a0b148c531454941d45892a12e0f23a859a3a28447451276545370bf56c2fd5f0990974d4ad)
(br 133
(k 6 16 0x14208945c318ee5fc6594f08e19250ca70508f64557106b21c2245092a157254284a72b69181dca106b21c5391d34c57d3104311d45cbf)
(br 138
(k 7 22 0x48c698190ca2cca98b54e44e54127e2442a82b6a6ada4c89c94112f494959921854e5351670a21ecb28b19932d650cad8244c94bc21cb508555c4dd3312aa089c9a60d3265230991d4192358f2192b68025455a5791431715e4b292b2a640ca29671575044a89d9126a4595854746142457957c5c4bc96929a4d4a093f075244b395f15b20561139176264a0834c994d465d7112f47531)
(br 153
(k 7 28 0x59434c9b96b0c96bc5a9173565841ac77342b393b30a5342ec8e8752cc5853509750c4888b93525e2249f92b35647551064a22674b895128635e164c999b27e67cc799e4eca684bc972cc474a29a6a08ab84aa6e59d7f03ba8227eb39371a65fd730959661dc4881d53f1128e97e25a444a124a13750c9a8b58ee5fc19e9b8d359cab92f24a9c8648a6ada4d44894330a494bcabe2764dcaf8b113747531)
(k 8 30 0x7b17904da5e6785321247425d3f1575a419c7b11d5ccaf8a19a62ae2b8ada4626a48d370cf0712725fcad8ad25624c9762c50c871124c4baaa20ce2468e9410f62144c94e04092f33d4324656c849a730e55d650790ee5f8595ab26258c8187b59c4749b9660ae1d4a10b312e4dc4e4bc8b2282b387b23a8b84bc509921446989927650c2c8a2912474282aca4614221cbf1950f65942886524a5a4a2a7219e36856cd30994b4848a1126474b315125a98976097af210250ab655c9892b27e25ca993913e2c49b91d03192e67cb193159d11)))))
(br 77
(br 88
(k 7 20 0x4fc4e4a789ca5e2845a92e12ead84ba562ce2e26c92b43c64d7713b4dc28a40d0f14249443d331d4544a2a9a06a1640f69892528a8787511a0f2b68879966783a8a8a7656c818aca3a1b4284511355a4d314d05333c498a11511d433cb391d27e14c4992b4ec289920ea43c234d942432434d332765342855b2ae4c495a221b52629b8b2ad228aa089ca1e192c992b10f54459a2a2ae33c59d2f2ee4fc06e3b93f1bd0b)
(k 8 29 0xee45c2ccd310a1d44b51126e166c183fad215a3788bab64083a99e20c0592d25dc3688525c2490233ca70ad21c498408c9829a76514c510a1d433d3908724c888511226480811c41f4cc3d8930de5142a9372343148910f42403f0fe4242a9022145689109e4d4339661ec678830ee21c5388d36432454c9732c11d1ec25c8791a599031b23244389312a32d7917729a21c8b97e1a621c5f8934544c41925398a8580da5f98a234429330fe1e43b8811664d43a87b1b25080ee308531264e4a6992454a08950289924445d0491d4b4818551272505590c942c3893101f86f14e1747b27623a1a68890e10e3b89b8c50ee45c9315a3c8648792565a46285210e50822a289262c81847b06b1e419c592341ec4455b22a5989993711a1bc62957106244a88a115b32487915224b5))
(br 88
(k 1 0 0x0)
(br 67
(br 95
(k 7 23 0x4cc8a8890c21e53917726450c8d0892443a8da91547448da310a14425cb51414c44e46cad20a0a725e88d0ea5089195722e18a4b915346144428b514295842d3112e5649a9110a2af8155413242b6629872664750f12310f4c4bb)
(k 8 24 0x3599248c192358cf1125a92b2b634c1acc509527c6c831467a8a2646c86f0f22d48195b0c642cad0b51dc2d46491514c15a504cb246314a99421961fcad90b22c20c6495f2ae2222149db164acbc81e52327625a5a8853142466288e99235823a662be48d31021099314d90888d63648591a0648f60f641a5a364a10918b2234419312164d43a8c934c5a4a095f454a705692e33cab91d216314298751064983244293e2664547743c13332c238c525d1704482246b204b50ca0a4468592e24b41ac990d32464e48e9062468488a93522e64835a1e23a238a0835a5a212a49332b2144a993923a11c1ad670da62c85828a2a50c2b6a190233c550a694322a59c9593310a0ca6993b03b43d5b1262d42391d31417a4a8934c4246cd9812ae57c314d30f643c248d1b16346a18b2ace26a999310da33c21515126a285a8832b4bb))
(k 8 26 0x10608303715c6f1669795b2664744bc7f2164d4449a307f4ec358cb0b319c0dccf09b9a6264658cf61c1b233ace1a64586593e42419e9795f34e65ca8864a3a13e1d8598ce20c458a09260bb4bc9a89caca9b89a97e15f2ed8709ba72285230b30ca284d91411a6858bb8338bf43d091232ca23a164b32ea56c8494555c2be1acc917e4c42c89915724659caf88326e4c48797a8a8504b50da568ee28a16a6587511532481840a6211a5f8599321969a8468b51663385fa1226e34d4908311a6c836942224a71411652cc9f95b2462844490909e07748ccf0ce2663f903041a466c90b18a23a4dc9312332c2ec3a82b926234b997e19e648595392b2474595452ea2546995b1b517)))))))
(br 155
(br 129
(k 7 21 0x16553442a66222628215331f44e4ba8a26144186295a4bc29a99a6225e4884b9b2262b190f1333844b53b12f15945d3d0591062bc5a8a8992594708a711a34c4289111643c9e9530a74bc9d91227625e4c997096584a49831c24cd15)
(br 151
(k 8 34 0x4d8b524c239170ce13545432969112264468c917e15c2188b2862cc770bb28426c8ea761261425db2e262a48599730b526c50aca10226c6495a35665cb10bb13615a1fa7a2765949e89b152314238670ae2fc5889625c2761d49c91d136488cf08b2f44c8ad17e3144b8b10862a85990a11526c5d99b27a4e4958c51422f4a70a719e9689ea222ee48c25c3b99e6c859d1511555ca292d0cf70c918b39921663645f9635ec5d8b39a625a9d859a7a2722f6599670bd1625a92d0a732429cd30c92eca189ca62a889e8a69923644b89b284af12d0a48bb43c9192b324288a89020bf544991261426c8679454446046cb3613d5454d0752228e8a69114c44d4a8a2a3e82c50f272324e1)
(br 162
(br 87
(k 7 20 0x924e48a85951d09f454164a1a6a34c3dace1923e82c29aaa29685057948c4e49197e26622a9a85123a3a815d494ec50c3e91d1624ecd9169151504968511514cca492719e5989c91562c65c99891976364a1059a6633c2669f8d929a4e4b48a159c9d98b4445048a8d917a4b5310992224ed3d)
(k 8 23 0x59887a2a2843a89c91a2243147b27633c23a8a826688b4ea688883733c4586490a34c46833d331442349a9151d4524a091145c4553b26c4556909a915324ac9331122455104c96624c3d8cf1425d89693930a33cd9059a821169c8c5142918588c94f417e4c949246224534919271514b44453d2b24cc8b992204324a493b4746c8b291d11d32465088a6633c6c8a24547d11122a4b491a6232a24c25c3687b2d657d3d26222e5994d22a2766288ba722244c8325512b226ab392727e13e285231654744742ba7223aa485897b2c68b84e56522e9e89f8c5445830c51964449d89d96634c9197a17e13e9c83aa3a6148791526299827c991620ee6483515a12e6c87b09732c298648c526c43c9d91218a4999e2760aa6792322e26aa083b90222a8e84689a4cc9c859a222844453d11d17e628931234c4264ad2ec73))
(k 8 25 0xaf454b385088d4f4454339365642454309136450ccf1350f622cac9150a22049691d1f45445f9410772c4d30cf2a24f4505150f6285330810a167c4d4678a72ceb98d90b2888192bc9614541f5492ae5b49f8579494742bd230c945c45481143102ac8a8a5a22e9c8a888a94e48848939051474d91492822e69aa7a27e15e9194227a12667a22c38508bf23a2f4488bca66364549394c42722a5b31c52b49193d0aa7087308e99e20c698b511216a2e82e97e0e65d8a9131364364c50b3a6625a5aa220ea20c5d87b2ee4ac538b3a3a002998c50aa5e8399332844cce102e98a9e83c8811c23e8a891d22a5b4ca9112b20e43993d29e2843e93b0524d47089c89aa1e6c96223a1e44094f0da2243287d0ea2fc708a124495))))
(br 176
(br 67
(br 108
(k 5 17 0xce11a3a84ba822143d86b2d2204af9671962729687d14243c56911)
(br 152
(k 6 15 0x216b4891a6a26a1765789f1a64b4b38108752d42d48123a8888ea1e16a7089190b27e49d3912d28224e919592162b2af97a09544509)
(br 133
(k 4 12 0x1962044d88b13e5a4ac8d315e2a45d8bf)
(br 93
(k 7 23 0x7d057d790faad8ada7a1bc5a8bc9122464a83d9232b24749da8223a8793307b1021f48e91115b4cc8794f292674d314d59c205151ac204ad09ca824f4bc94d2a2282a492d152424b486519211c9a88d50c0f655caf87516a4b4a9911292ad92527626aa890f23a59c544b3a9a4f46791515ada8bf)
(k 8 23 0x2ee0a29e92e2b2266b689c97a0da5483912b14448a8217aa8864aa627a3a8648910ea1f43c83595211c4196924643c7b0b395e22856c299433249e96d122192448bd2a624c228792d42f5150cb3844b4a08e121e1969191516a56813f4cc9399b2bc8799248c8a86496a10a5487f1a63849f06b13e0e43c951122164848a128a2a45f91a0653245683d96a2f48a8bf1125382f54124a4d49593b2a24b4b387d1c2444ac94d16745c5494914d2ae6484b95127255cc2a9e22a53a3a23a4949c9152be3844b54921e2b4b4870a464248109a9411029689aa4616a8885788e29c2b45931645492856a4e15a8e850d231d41f50f09f15ebc84f89323a25c3f9232067088d03510a4942388912a2345395228225c1188d2f4cf)))))
(br 112
(k 6 20 0x56cb385a93925cab90911214c56cc909c99e5684b97a15a5481dc5a8f22a43e96219ec385890a2a2918afa7a0b32629aa4e1962c50b06493f2d25686796a48c4b8b30fe338a78448b349c8783aaae4444285897a40c57)
(br 87
(br 100
(k 8 22 0x25a28227e5057117648ca689f917544a993d07714e29a6a26a9389eaae26a48c2b52709717e57c35a2e55d8309999e28aa09392ae3284fc849510cf48d452a62eca694153c45d0b12710b12e67b1628a4e49a845c7d122a886516a28a33ca098526a5ccd3997594b3885a4ece89a8a6a8a5048890b5a42664b94d2a642c1ad171124ac9298b02b87b1dd231970ee4ed5f03ba2e2989982baae4ed4f10b2fc4b48585e46b1ec2c94129e0ea6994e0ee93ab60c1a665452d24a4749d89107529c9c8d313f5cd03)
(k 8 21 0x1330afa2a22a5e8d92222ec9ea465344759721623a4e4244b54d41dc8e85443ba46ab99717658867a4e0ad27247492a8245485909144164288888b12044894213e4ac9984fa224d48584b95747413ec993d1424ec858a21022c4bb15a9682046f0811dc3a8bd12e4ac61d1d15b42c88a2e0f242c448bb1222724742b86f30e26c7512524c1622ca5a1624282c5311269386714e5f85a879256544508bd0b52242c4a921225a9c8ad133244514508673645d858a2a2a2b487559c2624cd3928253425d5b27e2468589883ba725356707729c535691692168883a859a3a05ab487d1225245689f14e3c84085da2244857d354541d4564b14f4d3))
(br 77
(k 8 24 0x2c42b52503c9352561ecb10ce8790b2221431bc2862cea092e5894d0972a4bc88932443c8506f24c49496969262144d690f0b124a9a87b11742c2c54d169444488a92842048314e1b23249892d34625c4d50f29a29c4297e22223aa0896aa24246c90b19632414ccf0b3244534a72340972a4654d92c4228812125344487912629c4888325443c95a2a0cb1422146c8ab97e0f66490943c56d111d425a9d97329a4d45651123a61c25d0f14d22ea889d8ea27ab4887a2a5a8444b2959262254b115b4d4468bca3a53c25442a822722c52d07b1925a8a702c9625f83aa1e454d3)
(br 57
(br 139
(k 7 20 0x4692b13d2d44b4b887512d33c9c92327e57cad92e24425cad0ad0ea1bc930ad96a2f4c90b11666983e83a9662341f8b52fc32c568751922d425cd317e40c4a8530971ec1f47f11a27a8489113d20c4994242c2765242b9090ce34c9c91d0da10a6790b1671ec999022d2cf84286b3244e4ad1262fcbb)
(br 147
(k 6 19 0x8893916533cb49792825245693d26a1e42c5150cf4cc284968ad0f21acad87f42c64898858abe6582c5312fc30a4d4b322242c468bd3642ec648cf0ae1dc93)
(br 171
(k 7 20 0x2a2444444568c92721535cd512924b859a122ec4cc5d912282b48ad9514fc3d887a2a22a2a66155148c06e91859a761ecd911542c25c21e1f8751762343d9662381f8bd1bc0ea8892312356c64864aa217e5e89da662a248d1d16917a24d150bb42c57)
(k 8 30 0x9a89329a33c4089a96a444658589920cf53d1d15f2fc5e8598b89623245d8bf2f21d44994f2222f424c3b8e223443ccb08d2142789891621e3787b10f10a4f8818b34fc2b4588752542cc2c41d08534c5d89f1ac1022f43287b212388851fc27c468a6bb83b93b2be21e918bd25a5a42e287b2e276c796329a11c48d3f21644495b160ad2460fc8786f0fa4249711a1eca109ca6615a64895256424989510891925a8288a620c458325352ec5454d1310c927d0b0b545426a589b20c622a1ec972161bcbd206139192998bcaa65349d92b1595048a90b47425c5a86493e1bc419692162cd110cb2a23645d87d28425cd359c14d1ac658b325c6c8630b14ec8a90b08d33c0f64b97a2ec57))))
(k 8 24 0x4e45cc5993b4cc368bf13948c4d50b13147448d5113311a42ca8abe17a6c82ec7b272a4832a1212a22e5a91226a9e84995f12a27cb38469021b23a99e0d92342b8650b51d49d9031422fc44a1e0ea53424d3519627c3393f05d8d627c5396a246678bf3244e423a3b88b2f45393f07949c24c650bf42c44a2a11d54416219267aa24fc3248e86317e2cd332629a864aae19e0ee5da46123324879712b226a98a7a2ca4d50b0b10cf24d1708919e246649022544746502049e92ea49170b22249199523a2885f8cb13e24c81829aca55cd08b32e2194288813325648e8ea2b24d49990b13543c44a4e26a8a8166698a14cc5884f99e4aca4819c8b8852b6648830cb1d4a91161929386497e0974cd1d13d12e2cc5a91d48c0c92c4288d619c939762b25cd0b08ea660eaaca6221645c2ed7519eb48a49232051107925a6c8a88324755946c9850c90a2408bf12743c988954247d))))))
(br 162
(br 67
(br 145
(k 7 25 0x31413e218bd11a4743daa224ec5862ab60b23788e91273c544cf0972a42fc204bb504504ad13d4e44f4a11412ae594a993923a56d7913d4c422e5f88519e6c82b296aa256c8891d27a36433d272be4c49c89588a10abd9cf29c2b6a088324e1dc538650a250c8e9391121f51505d8a08d62828a8d9262bc93b2864e41d4a14d430e4b56515e564af85121e45c58c7b1964ecab8bd0bb2342285e9b244509)
(k 8 26 0x888d315aa099b2a6564a892b13315f324324605792d62f44fd1729e1454107d33ca1a6a3644453d1154e49284554110a24c6c8a112e37811a9a925504368852fc4d43da6217e1ec989530bf4d44514d2ca222678ad1b24c5a31a31a608a87b2b254c44ace6485129a49458d1157c3a88d26220c9f135474282548ad0ea1146988d26c4448ba1217a33c19cbf0972bc538648da2a29e864a222a2b181965792e4f8106679924f48b8a70da314ad12b18a1144fa1219e25c810bd0a26c8bb01f9330bb1ac6988b4d45b511316192508b8a7a2222a45098a27a544adaae1768b8579b23d85da629688e84da2a0592765da6a1ac4248912e40c5085ea624f4a795b13b55d0f))
(br 87
(br 100
(k 8 22 0x4ba5e1f4b103b97654d2323a19c9aaa244414f2724ba5e56c9184ba222453d0a88ee4f42c49745c50c4253d29c29c1153d2242e24b91d11744451095a7a2469c8da0a194e4fd870a09395e4a1aae282cb95f24a2aea4835a7a8a88b84da5e286af9112fe14c9c8cb88e62c9194114e67845d792e61d49293b22a33c9c8bc94e444afa6625e26625e67aa20ee535412921443684ba562929d88924a4e42a6a0a2a12f4b4c193b29e5d49cad2276c785a53525a4ac9c94d56c13f0e6afa66888a09514742a296aae1335441f4cf23a4e51759c5049696924a48cad9432f226aa4892a2a4f527)
(k 8 20 0x538a09024f4204d90b297e4c8cf091a564ec889410ee424b11575642ec1d4d924e45c1653d1174cc67893123264a78adace9c82ec9c9112fc508ca0e64cc58cbf1272ec670919325681dcbf2444f48483d99e2a4658ad2464f8b38a7256694d48891765cc8a9392ae45c48d79179504679252928e8504a992748c429331264b43d8b119e57c5d8912f41325d8a497a2b2bf84bd6945407ca70810d46551d15f23a888a495b55c1442ed114f41641dc990da4744e45111d272a09152c4d3))
(br 57
(br 139
(k 7 21 0x123149162468469324f49c8590d60592ecd30cf1fc114d909c9664b8ad99232c324930c926c1625993f1122be4b85991a5f8324bf12d25d330b10b148c968990ca20c9a9492b4544928d912d5e45089139e2b658d351513246585989588a33c658831422fc970bf24c4cc679360ca3245095aa08a88d92924951d)
(k 8 28 0x9a8590572c48493f09e9664f85899233c4b5312221665084998a046378588d923a33c9b1112be698474bc84bab2a8849a4a4e41f51507d56ca48b8a620ee3649b0c912632d0911d29288895a7a0992cc5d8ad3155713f0c94b41622f53525c43da12a62b2c282642ca6a8a82cab65a444867a1236422a4cc8194f43d3912d5345452526217a25c4595b44417a9aa560c51b28e91525656d570c90972c4ab8bb11a508a89a60b125c1dcbd2922ccb48969b234c8aa76b3858825d1d24611caf87f1762a62baae21e9a86f11a14c48c8527e19cbf0bb12626c9f83e93e59c2c8890d62cc56d5915a4d4488b2ad2364c2896a924c456d2b1652d29c92519126a9989c94943c524498d95e44e53d12345527))
(br 77
(k 8 21 0x504a196714334c659171414cc3e850459d693244988322e568b4a6214e24cc51b2224524a088ea22244848d912619cb312f54c24c9995208b9624bd69282524449111414cc6c8c50c92a422cbf2844d45c4d926693884812e589922386495227e6c864ab608e418d38c914429c1b06249c594939572cc644ad03f0c6a78369964c52d0b122e2345a4ad26614493862a924e42051123a192a08d911212e548912622cccf115097ace678a10cf5a45c46b0c611293869cb1196988678b38c6a0823a7656d0f)
(k 8 30 0x324468930da33c338a70a12fc2344086b2cc568d90c94f4166468b2272225310c515a2cc2ccd91123282fd490bf07734c6c93d44424ea494d69448d09099a6a878a495a2c4a888b84911748c4b8ad1a60e4998891b22a4a10d912b4248123a11748c3b89f08143c34d3315a4746c89314232c093176ab97e34c939111092849889508b2a4b108333c4442650f23a4ba5a13323a4ec9186f3065a4bc95929222c358c52a24f859509266444339764f4ad8a110624c5f9171232662ce8891d2761448b8811320fc458932a21dc2a88518a34c3792e12e13e9e95b24626a2b8a4a3a1445884baae45c3695a1652ec99893152564408ad162939923e81355922e19c498bf15a2046496d1122541a8c50da21e67a8213226aa095f33252455cc908359c5249709934c4296916214515)))))
(br 147
(k 8 25 0x2ce5244d49ca1e5b418a1445787f27e4d44d4cf1052d08799ec184c9524ac2fc91a2221e4d456d233644d4b3a6217a594b6864a9a3a80ee1b4548c921e22c0b85515aad87d1124bcc19762bc4381bc989761dc5716d364a10849b248c589710cf4e4b68c51394445a8c9098a6a5b4ab9432b25d81ba9a5d57913125e325250c94541b232450af2a085c46c8b39715049899e1dca795b2565349f88911645421c5795b27e3244884ca2a224bf1151d445467531222918649234e449420c5d93915a244504bd0ea9896d2ca4d44287709117632d232850b)
(br 171
(br 43
(k 7 26 0x494ca962224598a6a2a3143994109f1921d4a49254742a8918a22341928e88d176424870af0e65e89192f3644558309f4444b53d0cb0bb48c64a160e625a5f8fe050b5e234c1a5a9d8578bf2441cc4f9592121762c87d12560d0f10f40c4f4e1)
(k 8 24 0x3848e96a23a28257cb311d1f4a18e110e3ae98896a56a883291522c47475058a82b38979314440f696a1605792e589154944f4494a0a7242c959421362a48a8bd21612e20cbf0972d45689131425e21c289264f442c7b0da40c2392b112648589150b10e61428192e5ccb48e143c1069689911a50cb994927e2a4bc92b0934bc9899713157c475410b128443d3d0bf444859b228622c57a4625a614928a8aee57cb484f52d44447496a164ec12e4ed1d216534af9735fc5e4c296529a544ce8992be5248587d27a5a51560c4c443843a1e25e9189291d2564b49882e0fa178979660a6238858b8992578878872be504ac8a90553248896508e2244c8512fc0811423b8830e64449ea7217e448910fa2a41dc85254bb))
(br 179
(k 7 23 0x4fa720cf4bc92aa21764d4b31ab5dc9584bd2d212ad845ac62da52487a2a4c44b466d1550412a4189b0fe4386453553433e969592ea5053b13525e70843d5132e0a943d2d22a534988cb15e8e8384cf28258c4893127626c57a062be8888e825d0f4d44889aa8250c628a12624449d89a91157c3e88791612e4389695e32cd905d8d94d45092b2c623a599152b62445794313632c7094910f40c8894d276c18879652ee5354f011d5f2ed0b)
(br 187
(k 8 20 0x1972be13632c26a9f99e61c9709b3568789296612e23a24c8895f1225cd830a62ccbf03983ea3a65c9891113e2cc971fc5d888997166ad84f8971962ec5987f15c21e5f9732221ec5982f1964fd2309727221e9190929a5c49f91115b4d44b5032f2474b48bb53c5c4b497509ca7687887aa22124f52310f1d419e879b226248898a2a2e22625455f5e42f55917b5344d49b1c226a5647094d2e257c3a9752f25a54f13d444544a493b2c64b4889432624951d1dc13f48c871761924249f8e11164455f0439266585719e26d0b)
(k 8 24 0x8153c3688913f57c8a847116364918ad9760cf1dc2b54f43c4749f8d92fc10ed781ecaf10e19e9a9090ea5e54f0c6a9e3e83252f5c420d1114125a5f864a2a25a958a7a462468e84f54f38433c5992b15eaf8978b88865ec4a88b26221cc68568e615a21c39a4619e56d5f1713844d5110889928183a870a5e4b51d0174ac3244bc888952064752d13e4f54f65c4e49791523a256af8fe43c9700ea2a68c911151c2444cf95f0b31251c24749319e10e218ada1e17e5d9630b890e58c58d2353d8714f1fc5449c90f4ac36488a6240d7f))))))))))
(br 155
(br 50
(br 138
(br 112
(k 1 0 0x0)
(br 130
(k 8 25 0x2fc13b4c4950fa264af30e1dc818a70d233c658350bb0f61c44b8491122645f8830c219e5b8cb06a12e0924987112a2649f86116e568a75242dc658458a72ec471451964c4b30ad1644744a9b21631665d80ccb32442ec59afe166418c4b1a122878350991645685d8fa428b189f0692b44499a1492b44f84894e2063e8b30b21cca698a0578d25d42c93b0ad5042449f0f65d8d912e1846582c99e09168c750ad3344ecbf98a3469883aaee19a27c56b1a2fe2154d023a864c49518d29d190a195e2b4628750b25e4c9)
(k 8 22 0x9115a25c4d4b183908c966918398552ec315391194ac9909917e448628851b42645f92a12e66897856a6a55d0f02bcbb2644493915a184818c534c4bc2bd3b2be5a8568b382aa862769095e5242d49127214e4ecc50448a72bc473240854bc56a821920d4910af8c6aba40d4129a8c9850ad5b42b442a92484b0850c106a0a465844990a2fc97a8a0a2a8211c878d32de24cc29892644b96115a4853519ab2826257850cb55e4244d92ca32ca69911929a8cd2723a843c5f85d0a640c8ca924bc525310991a4668c524658426521116364448b51f42fe5a8c512a2ec538648ee4ec3e829cd594d1dd49097a9ad389d84b8ee9089c941292a989d8c51845fca693b12a54c7509c89534ea997f28a624a08ad2ce1a43e8b714e2cc3b9495842bc5d8890ea5f4ba9534c414e9d881364122578c513e126398513025946585916e2ec3684b8fa2cc1f4488512424c4598592ea4bc4a95a15a6c87533d1d)))
(br 108
(br 183
(k 7 18 0x12f1ab4c433c46a6a4fc23a678855141323e8730b24ec9a8692ca9683782346f21e678a114920abb81686f4b42c89d90a4bc98a3228653cab9351d7515230cf2766245d9651962fc598992ae4d57f10525ab084fc6f0b24c4244c511a264508954e4235690a709897a57ca78951321f4af25631511)
(k 8 29 0x8c8176c4a9210c34885142b29572d62ca2668eaee1120b22153f19e2ec154770cf20c20cbd3421bc4588291d1cc5785b505635410bb2645153b1450b330e5d4a793f28a2141bd6331a55caf851276a4899614a98474cf4bc2868e9412f6282da88eb524bc314bd11949c4c95327e55cc2a4620a28ab2a5a2ca0cf514832824ad1112d282b48979454d42224fc4590326661496aca2caa4ac204598a4fc9196316120cd18bf11a4b4a185695e06e50aca1444aa721420a94744889525e22c4699a17a2345093f2dc5047307348c282508a92ec2a4691391222eca094e166678488cf25a1a44a9321121d44a8690ce4649593f1053344895e2460a21a51d1f430220c879a94d569141135515610b715e23425c9f99a1f5115e409926a5d8cd5e49c89121e1f45693b17947531))
(br 153
(k 8 23 0x648cf28a2bd191454fcc2875272584968be92a6cd171172241269c8bb5344f8a72620b24c4b094136650c60c2bd4160496850d195944e5a71195ac504e112145c12a9892d2ca31470a9a29aab88c9762ca4b5454741268ba062be0d2a79a3292292648750a9534465390af23a4a822464a824b4ab8b2895534a483d2c62cd6114116427257a060b229a9c8d1a3a2c2678c95140fa678c911234c4689718a2845f8b714e4284a86918a1cc3e8b323295a222622da574bb8a715d474a68ab92aa0898b4643c64864a920b25d8b29492ee3845253158c5dca68611674fc3e8a114e2cc8508ba92968598b399231453a222fe28253a0629a5243a90f1762cad091d13f504b593151505)
(br 103
(k 8 23 0x14c5353f17610a0af325112464d5450bd5741e50f07d5a42cd4104d07d2248e8750d24884447d03e504b48a0a46628c48a28fa2a823a1f4829773165a4a09752c6a48790ea48c2aaf649d431171111f43c8c51cc47439e37a8a31a938c90691544689392208e2682a8c228a6283c93b43c53569464444b190f4b40c25e4b2a5a0fa20d1711248c2923e85695e25c4aa3a292b48bc8ea1052bc524b515a5a42f46115214c1dcb309515c17c8909729d311450578faa490f324444968b212625c1f4b314e6284153118a18b0de2a45994515ea4a3a2ec25c9919243c468551964885749f0730fa2ccc09654744745f0aa2ba9893b054891474988c514e20c4ba8a15ab48348b52222044c8bd4b4474828bd1055145a9760732bc53992192474b396b15a57cb48bb1645250f4656f13514f474889652323145d8c94845bc3c85aa7e15a6496312a2cce1)
(k 7 20 0x222264499212fc9c9412320b624c204911321ecb309328424c4893e2f4244b70571922fc968bd28242824e48a9a474969392822f4909761425bc5984290615c5e8aa282614b48a0a7e3480d9052222248e88b04d25c12e4f85e5dc488a117e306818931cc49ca711123a1668b96911123a9795f11d4ec6447516e29a428b4a4240ccd)))))
(br 43
(br 112
(k 5 15 0x1e49712216461ccb1652245948319a272998659265245e8979662729e8c9)
(br 102
(k 8 26 0x13b2a4751424d4b31160509625356f27c4d45130a19c4889513524c4cd31106093122599192925e4348958d32f51507512b0ea4ccb12b4232224889632c44988d1524cc7d0d32a240c428cb0ee58c578a112612656a2e0a95140b792e5ea2a52454a62464b2a3a1314550f027c9310a22c57883152b1849834a2a5685ea1e2668ea0a1624d48893314d4e45151721e47429c8a97a1152f49a8911524f48bb0a2625688a8fa28422453a0a142428b226a4742724548e96630a2293d06a0ea38821a7622c6585e94e2145153112a4b8419311222144a95a26a5085091a2223e84988323a8284ba1e6c83d84b9523643987d1222241742b4b124c214d32062542c4a10a71a42cc510889664090f0b12224f8538ad2062842e8690a929217c4487b41424482966214830829b21b24290321e4ecb709704892e498d345cc5)
(br 87
(br 62
(k 7 23 0x1764984f99e8284992e4ac2a4488ea0f22a42e9212624f48893336640c97869102144959121125f8d302447b0c6a88731262b4c90bb22c2fc1bd1d3640694d4c925a1e42ed192924844d531166246888a6a6625c9f8892844848884fa32164ac8509173242853517e24c2846d0f2222998a8a862a29891d0d34546c85094d254324a908933cb1)
(k 8 28 0xb4a626782866592a0f2678490da2450514f4642058b10a15a5d8930952fc2ec4551d2624ec9a81125627c3c9620f22b565067a8627c5d88e0852ecd3033d8350c938d34cc34c3a96604a8c616c5988933c3d8b71162ec5f8852a429a5889f11625c289171661b4488890bb414a10bf98d24245c349422542a5352925649c91519e24d3d05490a474590a29230d24d4b1895a7e5093930a5a4498cf1354c48e8b34441422c4338cb0a61ece098b48c998791222044b93f0e2224c291512618c176224531621b48e92f27e61448d170c6a18a184f8ee678a73242624ec95102444828b723a164599b21611e44741268e9b21dc5397e2864b94f067a3a9a8850b799e26a8a96226ab286793954425d2b0b698550cc91312ca464ad0c92ec0ea2c88518350d33085276414c68bb1161dc4a8ad286c583651928a34a9a84b9870de4e44d52f4542324899e2ecb30b107b2ec3888934cbd))
(br 57
(br 140
(k 8 22 0x1053722a2a69310810b74ec8893d1312ec3491d07d3244445d8f6628284c522c2b44687527c594315110972f4a891765ca285689117e48d150919160f6a88c51065a4bb9851114fc5449f22a32c5e90a1429985d9832ea474b593b22e2f46585e9666149896922a444d903e8bb2b46c82b48322245c9d88d0de5dc3884725ccf0534bb2845e8ad2542ec3d91d22e5dc3c93f12e32ca288522a27c930a689d96e5084f47d27cc28bf0b20be6283b9262769893315d36427ccf0629a62f42fc9525c4ecb2a2a22a658468970e222a4f8c52ccb1)
(k 8 28 0x1062845d89f0a1055524ac87d1b220c5e93f18925c3785899633c24cad0a11e44489f2544d4590752625b841aca12a2fc5890a0bb254829231a627c5b8b48a22145f87d1928a85e85085920a324468851a44703e9621dc4189117a11c9e8c911a2143645d94234c2c89f16e1e82b45088920c3d89716224c454a88c912220c5b9052fcc51661761244491d2b2524284b307d27c475390a1266648968a11644c4585491925689897927a69848ca111a2f48a89312a2b46c90a16e12656b1613e19e8898a0a212e284b712645cb185b97633c188670a629a4586493e10a658364972cc43c9a91d4ec1429e834aa24744e515262698348459b2214988c94b4b15142fc2c4c520a43c3d8830b132c3143e93f2c65b93122a4ed03))
(br 72
(k 8 30 0xb71262048b93b19e1521e4458751263e82993e2b42dc4086791a27c4a8a90f65d8428970a72a4c90699312b4bd022d511ec498ad2622f42ecb712e17e9f86490529c4f88909897624d330f211a3244b88926669942056a0a4743088916e5dc4b8a122e04e9a97a5149e8bb91a0b24084fd611b44f8595051b227ccf13529c454bb08126a978514ad1121b44f87b1544d45092f15227c5d0a111a3a8418828f22347d10519c5149a9a6598338228f243c3d8bb11620a419212ca4ec3489f1a65242d8448690b417c6f07b2fc818a114d1a60da5389f3242ec5b8a713e4284299e0d215a3c86f1061c454c7b10a33c4a89f91d2762b41d96e126459272f425c5985390a05c3c88b1d4c5)
(k 8 32 0x15a17e5884296e2cc36827c41a9a2b42f86d2c643c3191717e1ecd323a2043a817d1d1a612c9a96921e4445448c85533c4484496e5344087b0cf2542dcbf0d92849705b9b24685887b11a1d450858a6633c3b8d332411526a588690f21d49f0ee2348891d1b225c418c520a17c8b14d08b126204299af3164ac9791754424622ea887528496a32232b48832864849882f8850da3488c96e5642c85347b5242dcd914d4cc1d42893327c414a28509b25984f8954546284590506f2348a95a15a3384f99e5d82ec59a7a4cc6589726208b32c2d8a110a18c5d9b233c4f83244301a3145b89f0b719c830f22ba0b64593f1664c46c9172c4a9))))))
(br 57
(br 140
(br 103
(k 7 25 0x1f49712607cb52722f46588e89f0f61bc4a8934c44c89109f2cc2224b98a0b25d4bb01dc971065a8bb11c3249b07d17626cb108e8862ccb7088a7e9382a9b205696a998c92725349d85988eae660c568b9a726ec62ade2de6c84bad649d2d0592ee26c378b11921885fca0a768783a8c494123a4b8b30912d48889305a9664c49f0972c4254ba9b23165050f0394b4254531e42545b8971512d41f54f20a2ec25d1d16624caf)
(br 93
(k 8 23 0x8e17c3784ad3b2224cccd95d0e22445694109daa29896611a288a69311b42b482a7a2628e89896e30a5445454d45c4c4a09b213d17e5791d19234c5a8810e22445e8c515a2344f83153929a2bc389112cc19cd911624e284468b52222cc6c85522e2445f87123a19c4a8ad20c2d44a8b70d920a234a8af22b47714113298a46048aca2b50517a2545f8c91262be2fea89a72724ac215452cec08499b2356a483e8251269d84ecd31922fcae9632c515)
(br 73
(k 6 15 0x4fc1d49713e5745690509f272534b5a625a49d8d906693e2b4649692722c51516b2ee4eca49653165351d08e96a1414fd0506d2fc4c8ad1514c40b23d93e5a45051509b4ec5e82f92e57cc5)
(br 152
(k 4 14 0x1115148196758cd59692ba5643651d2a24eca6923)
(k 8 23 0x5f8d316a1369d98a32c57888af21dc445670c54144682849198a132ae94913d53440c591234fc27662a82306b38a687d246a882d4c916e2b5050c1a760ee3e96312b48c9f8cb2ba504a4a2a2186593d24e256b790f2a25985f88886293e2191534e57c4888d0a12b45ad4111632c578b71652f45995165c28a53c4320a48cd90b10fa1650b15453915158c259492b22ce648860b34ad970b52dc10c831222b51709f1b21b25748b86f0ee32c4f85910c5b8af12a4fc59a3a0629661b41986927e22ccb92312a18a5091d11a218af22e1dc15a218a12222545bc59a9a2225f8a8a7e13ecb84f95e4749188b2c41b11d05f12d139445a5145614b5951314af88e9392ea2444752d15e368629452ea414a88af50416688b42292325150a792d694c295111a1b4d911115a20a6493921e4553d11514c20a6282fa7e2c4a109528a2644d8a8a7e2d45dca145d33)))))
(br 129
(k 6 15 0x9e8595390b713d2fd2d27662855d3b28245cad12d20c48858a621052b464a2a086878989b21624145a84b4b119a2545aa2232c2842c95e0c54fcad1b243c8a888a6238533)
(br 162
(br 103
(k 7 21 0x8795125a5989e9124fc2c51d1361324a90512627c569391920c92644a93d12648c4f8ad2bc2824a86a13615e4c90f10613e568b70c92c41bcb31831123641891a3e8419052c643c5da6207d0c40c4b317625c910b709b25c878189224e4c5)
(br 93
(k 7 17 0x262b488d17e9a898a22256698c90af22e5444595d2ae4b54d04d53157c5456f2ba5246ca0a2a24ad3b23a1b262896882ada444bc96123a5249a8ad5944ec5a4894f42ae38236535544b48bfa7a0b29c8a8a7634c8e911151504568458d32c66285357b4c5230d30ce17c3b99b14113e8289e906324498af97e24515)
(k 8 27 0x89059c9b0f49c96222ad488d10622e5e9751b232c5f83e8a897524e4fcb196b115595352ae56466c6c96b27e9683e9122766294906ca2a8e83651d2de9c8c493b4f43649393d0b748d110d92468284b5691391634acd91925348e93f45c430162a89112926149c88323a3244a8ad17e684a6b060b2578c191d34c2c46d18348c49c5f8af28219c5b8950ee8a85f916218598a125a6c8361354546ca6210a284c58469052b44549f1055e42b4bd09f26257896a7a3165e51724c2c4878af992264a083245051d27a5b49725a58cbc8912a2214c529215e9c90509936450426d0545469c9c95f4c533)))
(br 89
(k 1 0 0x0)
(br 74
(k 8 25 0x3149b13214c3b85897e3344accb11606c578889671c29c91d04ba3a4d49d8750ee276658af06f11c5f87d1c221e4c95f4544189101f51518a49cb515e48c3a88d12e20c9f13908e6c81150bd6f2c44285304e32c458b524e45c238992562444197a0ee43c4b83a9b222c418bd1225088791d22a2149c95f13f444188af11a08293ec186315e57d670753344e4a11c21128b85893222a6c827ccd1329883a8af0cb584bd4cc0d25894917a4148b96323a4d44984f90f2d41e47d06253c25cc513221e6c88503b93e41865922678414a4a624549e87d1b20ee5f88313133c8b83d88e13e33caf0af13e11c670670b511c8906713e6285082708e5643493b2be45c6988d0e22bc4f9325d8564969571b2b788d20a53ca0808a662ecc183c8d911a2c4a0aa217ca48a08d922a53c4096927260c469330d49e84989b20a2ec2f93245cad)
(k 8 20 0x9f98a5bd831794547092111a2189a92d18322e2342393b20a31443282a88544590673149304d98a264458cb17a2fcb789715e4fc5b9515240d95647090527e524af91123ab78b70e1455310bcafe27eb7a7a2de18ab28629265088a8891224b4338af13224c24cad09f21448c8d08d364234bf0a115e2b53d0918ad20c20ca13145a47b2ec26424d0517e364588af16e4441c28a93111c5dd170499925082c97622a4282fd3f22a62a661c212e908791b25949d88e94159c17a2ca0a444544bca5a2222ed490594f41e448875112414969110f62ec578931362d24fa621366286491d2762dc488791762345689b53ccf))))))
(br 138
(br 112
(k 1 0 0x0)
(br 130
(k 7 18 0x1312a61c4a08692ae574b294d23a644474b1847583254649870cf51459c855243142c87532243c419b223a598cda4610a938b284d95a2f4244b709f2bc6c86494e1ec20c579760ee2bc6c8471632644b88313622cdb8fa8c86c8af0f257d61)
(k 8 26 0x17b2721a4448b12d26646245049c9575f56727e4ac818a093b26c10a26c568bd1432bccaa5e60cae9696444bcd915d0c0ac643c9d9735049590327e5149c9694644649d95f5b4b08b3943524244b49731166349f957302544958bf9661669c83389b31427d4912f12c4bc5f26649cb0a9a192504a49392da49cb098329aa98988b7a5e6685384f99e2b49585f2c619c6988b16214e504af08615e5d8a08d218a64a4615a119504b09662246c8992922322d4bd08e08e514c90c95b416a58941334a6aca1751a640cc098d36a49cc888b1125845a9495347d09d84f95e218a18ee2442bc933160ea5253114d4cc25cbd1b20d32bcbb04996a3e8b706929c322a08b52cd1d)))
(br 153
(k 8 32 0x2829f8072629755dcaf8c916e2b45889f11a0725a83699e68433caf0af19e3e89fa8a19250a3223a0c55146d6142348e89f19e5dcbb11d534ab8df91d14e26cab8a12545344e51d3342ce9f8cf14c32c678a70fa2562c49709757c448a113e2bca78cd1a42149f8a2872254df88eaee1492724b87910a2d4578676143145a99e14d4746792d31a5242d5630da3e9570a68fa33cbb1194ac2145d8cd14c0fc319171422ec958d28882d45b8fa16a6795128243c488ad17a2bc3c9391893343149929223a4aa622722bd030b538433cc68a492a224c889713f5fc5fdb30d92cc4c85da9a0a68e8a48ab949564bf91d4c4818b68b2a922a2a68e1324544628892b236472531166c285da220cf27e1c89b13e1b46485394212227c57ac61422c8678a612e2bc4d9b212219e2c97628629c8546505)
(br 112
(k 4 10 0x1222a22444192f0ea4444443d2d459889)
(br 168
(br 130
(k 7 20 0x598ad0c526c5b8c914e2bca28568c92de514b395327e214246d5a2e2b29897313158c58d4925a1226c94f33c5642bca493b10a48c2fa320378b31f45e8a710a8c8915942552d0af3647255303b8fabb88c8af50429ca99325d8598aca62878cd)
(k 8 22 0xcf1312c412d67166284b4844a922ee2149913916251565131162348a691a1622242688d15a4ec918753242bc3a8a12622b49b08b2721924898a0822544bc5896aa085787510a5d45096536428a4acc296518a968b503d324388912ea45c6c9491f425e6785353b1f425ca10bb1a458d5f04ca9a57862858976598458bea5e2846297a08d2f4d90bd98a50c958c0b36a0862881a9ab485dd6729a5146297531a5fcb490309358d5909f25e9893f1430bb5742ed850fa3242d25796229aa28a6b4e4ac6c93f0b32ca9c833d411b262a4625e15e1a44184316e25c238710fa5a9451b22542bcb10599764285305d95e508a08bb1b262810ca116633c9b45d1905053932a4ec81869312364268ad2c43e823aca5144a89898a524cd))
(br 98
(k 7 24 0x10c8887b13e2845886723a0bc5d84641f4970f2224b30430de4188b0912dc2446904b8fa19c9f10a2c4508504b33222dc8299ab284187d16e4b46988b0b22145d9855142142158d0b253853a0616a9882845f11c33c498b114e25c649972da4ac8e95729a2b2c28baa5a0f29388b0598cf12e2244596d0d2dfb1a0cf464b694d13e25c6491d60c364c18cf24e45d3900faea1e4968d324e22cc1a9228222c4986f2849893613e2ec95)
(k 8 24 0x1f41f53125a5a84144d0ea3164995e1322389897a222298d933c4583e96e2321063a88ca0a2642354513925c6996605696a17c2d4af17a5bc459035942f0b50b62b44c8911b22dc338d30d92bc459761b24449c93122409e16a5788d28a1b43c8d933c568910cf164415311310a653c238cb0e2224bd1162dc691391b22d4238750914c4218bb29c19e598af2ae40c6988b14e1d49b1652821b25985d94e19e23888a5a4282cc9333451417a0c6c5a724b42986d1b22cc4690f13e678931762144b4a28fa2b4b107d03199e5792b0b52ec4891d29e334950cd0b11f4a1)))))))))
(br 64
(br 176
(br 133
(k 7 22 0x5350916544441888aea334488968bd3245946496919e384ac8bb4e40d63343e959594c28e12a2568649592c42551d12d4c417a49c3e96729e1fc8b94d5949997323a2c4af96910a254988ea0c933c324459124c43a8aba465444e54f266475250d30a72f470a2a0692ec254a1ab22b29f88313124415e29c954242eca10bb36466827d2d17629a9391735a494a796e1312ecbd15747448c9f8910ea5a4c909f8cf4b4a994d2862448e91552505)
(br 138
(k 7 24 0x16a3362a60d69fa720d687a463169589fade4144e56709f2860b649a4e13f19d5f2660774e4c09852ba40cb99932561a4929992ce43ca295f5443e85a5572be4cc9593f1225c4588bd4c448cd308e891262a0b122464fc9991d534a48e1)
(br 108
(k 7 16 0xa708b20c5987d079106424a493b2444d891891234878969452862cc3a9232c425429c96909282a18a0966214828598fa444970b312b25c4589b0b34b44a8458931362c46b21e9284b4972724949fa6610a212495052de2c49992d2721943a8a710e1764a8af1491f4a1)
(br 103
(k 7 24 0x27605e96a514448691ac3787929a9192d21216a2cc8309f94e6484fd2d24eb38ad94127e57ca49772ce26c5951729aa182ce9d93f4b48b89125c524848fa0b748d0f12321e4fc4ed414c43246845999b504af9312ea494939434cc2b2969c20bb4b45bd3113154cc189f99d594192b292325a5745d95349454517096aa2a190f0c949c4b4e116525aa083492d2a643cb7945342504a1a928285d8b104497614e4f9892925a9092e22f511)
(k 8 22 0x5a84a8a748c429251232f45989ca2e514ad95f29a62448c505310bd4242b298a0a0d6a488492615a8b8504912cc2b47d1310ca578988ea14324e539920d34e49292d0ea4141ccc903e2145948b12722e24e42939116848a70952bca11310c22ae43d392c4262829650fa4e44154523a664c48b1038a725a84754324a62cb399210545d4d0508a748d2d0b317747549043a464948e94d2ce4c45f544bb0d313948d3f00e624a0a508870d22bc4249516225a5a8d3145624ab9412928881f45092e117504b329a11a9f8aba6223a8789cb0a286af88eb1249c4e4969c21a6594b88c2ac6888a08e152434c5a89892b2caaf9852a243c4c52d1925d8afa4a9981ec91943192684598525111315048788b12650c892a24e4445090ae949272adade1512f6348b32ba45c849270a9aa2928af0ea16a8894113b524544c9414bb29a38569)))))
(br 162
(br 132
(k 8 28 0x12b24a4b49888b2b203993b5441a87f11643ca124a56425c952c45946907d4bc438176509592fea886d1165789b1670a155c9d92b29221c9f058cbb48c9d88729c9c8b497d25652492ae20754649111712e26c3285d8f61b4488bd0bb29cc9091ab65cca49532764b50505daa2498c583244725c5d89f06a15e4884f96626c48c5b8b310643c7d0bb1624483e8c906b2f45994d20a4699e14227c53a2225a246af828523312564a4a2e25c234244bd4ac56d2525e444d9)
(br 88
(k 8 28 0xb705722c1344a92e124568298fe2f456c599312e245ca695f28248c9696903f18434d5904bc972321ed032a64cc9194124e27cc90b62f44998a12e678658ce1361fc5d9391b41fc3690f1760f4568bd1a41f43f8972828a83e923364428999510a11762544f8851570a4468cf48c4551d1392de6c8cb9592ae53ca691130a47498a5a2462569d84ba3a4e42dd0f1b7505191570ee648b787719c4644ecd31962f4428951762b4504a10cf0ea648a78ee57c928a8a1e2563393159c4fc46891a5a9382343e8bd12a5343685f112508cb1362463a91d12623a4b8ad08d19c2153f03d34c9c84b9922b62ed8b0ad13325ccf45c7309b12e4ac3591d0c91f4938649251125081f59d2862f4b393329e49d1915b232888b49194c45a4a08ada9e49c8b8c94e425c9c8bd33c4e44d8931161548e87d364af08a82698a22abea7218424d69052214504692ca2d2a88429b2234cd)
(br 77
(k 7 33 0x111272504a70d30fe9785113e14e8a943262b8889126364324cf0de1f482859c0cca733a224c90de578415712664452708512e2bd1914119245482aae1a64146d10533455c698c945c468678ad24e364cb0c523215a244d311a24cb3083192144448d911a1bc6691719e32c530c919e3150f08521c4448e90519e2142c88d10f2243588294e0fa564d906292e9685cd052bcb7027c6693931469a821b4b788b15e1fc3a9052624446488d0ad24ca1)
(br 209
(br 44
(k 7 21 0x16620a8a84b52b2be53466d172ce176828959b21b24551d14d4cc454a6b0aa882dd2323a25a364c199d24e82aa60b9a5a495853064acb694d2ce45c8e90524e24a9996f322b888a8c929e5cc5092525a978ab9532b25a48788d0bd365391672e249c8a9572726240f52f4c43148c8cd11a36511)
(k 8 22 0x2ec25c9f16e2b46491d09f4acc28b292b524928669672c62bc599852d29c86294e4c42ec5fd5712625c6788bade21eb38c48921764594f1b212327d1d05699e97825cc929c3125c49596509e524b49766988299aa8827c9716e10f25cb314e364b18598fe34c669314cc9389791912e13e8291d0b343c3396319a21e69a2a3262a29198925e15e246234b313e2a232435196126398b48ea1e89588e1334658f10528425c59d3b3143145391522c4bc4bd9120a5644b58553434c6592331259462a2e20a93858d0536425a6287527649c6c85994d4cd1121425c2cd6f0be2ae5b87711a2144589108b1ac8b8a110e1426c8cb06ca0a34c6492d23245c5095e16627c508c522a2643388b10e17cbb0b70d61b24b8471963f84a8971326788292349c6f))
(k 8 32 0x4c8bd25c3b96614c419270d622c4a8828d32bc648cb0b318a4f85e94223413e8a89106722cad11724e1d46c88918a32c9c88d16620c6489733c1665e8531963f8c88504af0d61ec5996329a1432ed230be43d19057a3253829d1508e34971119564c28cf082a3248c6488aaae11c48d4f15343d5108ca0a508a89193142329f8a118a49c87a922ae49d2b046a4633c628a11268b84a8ad1424ac166a88251925d9194b419e649330972f52506306b2b41bc9509332c2383596e13e628b88d329c4b864942438454af0d21a6648a69423144690f4bc1842644a88d0d24cc629768885b8b30ea284238cb08622c958c51232564b9b219234c6286b12748c264b707744415e36855cbb48c3d8cb1665083b8919424fc9385dab6324929330d22543aa2e24c2dc599b209f1428c8d90933242391a3990a05ea2a22a579172a225c3e8ad06f1a66284f906e79331960af364444c52cc4686c94224ccd)))))
(br 133
(k 8 23 0x2625d96733e58cc391515f504958af99627c8e84a97748c2384391615c9c93f1362bc282a7898a5a234958772e661cbf97729259cb706454d0ae20caf94310e3245699d1769696d1154944b52b0b998a4fc3e84e41dd516cc709090a611c4585bc7706647445b86a185bb2e0ae65862a9a4aca0a46ab84253f11a4e492862a0a33c2c69694d59c315850fa16757cb297b1124e54914145420a378bb27216c498770829412ec4d891272418acb1211c6589f256988988988bd4e48287d27e53ca091548d27)
(br 138
(k 7 24 0x16550c5d9732da56c95a4613915e919254bc5449296712219c3a87d2da26495a1e23a6c8beaba1662ea9da9224a48d5f10f2e28292706492350c654c50caa4659867122475411c20dfac65accc94132a5f4c69433365fc5c4971992c69393f4148e8b71626249592f27238531)
(br 168
(k 8 25 0x12d10a4243a856a6225e9289ca7e25ac18398fe16a8e85e93b43c48cb394d2daa085642cc7d07d2247716e22c43d0903e8ee2845b8f607d2ddaf1320772cc910b716622c988be0774c57f15f1994148783ba8226445ace16625ab38ce0a110c598990ce2b44a8c3a0a17caf2ec57c338bb25e20c9305a91217c870c28bb12220c649650b64245a87524a9790512f2fe98858d315dcba82dcb32cea0898a7e67824c9697108e59c488852cc348c90ae2ae5e8ad03992e588a111614c5d833d052564742398712e2ec8708b17625c5a8b12ee0bc59a4613225e4893127e2d45687b1122544fc9319222c508339762f85892f27e264418c908e614a493119a2444f8cf0d224cba90510a2b49b14116657c17d5b21e22c624830855fcb39752dcc5062a1e2729182da8625a8288d1414ac6447512d57c2449c9414fc2bea08af1624bca112d30a4e4a185b17716e6149c92e2345092b4ecd9)
(br 173
(k 8 24 0x14912d384a08bba4a2ee9885a8c929250c87a4e2f62f69ca5e20a4ec8792f59c4144244e44e5110774ec730ea214a10b71231cc10c83254a085091616a3389c959292568ba92d2644c48492212d2dc4494106f15a3b95f11619c4989121257976097444428b10991622243388527e334b31922b416e5e92216e4a8690b740c4b48b0752844e4930730b76341d8930fe5dc2f9761762444589319e214530bb25643c928c929e5249ca4e12b2ce4bc9f8cf25c3a891192414939366289d8598e62544688b1261624d95915e1d4488670b312e918968950ea88896a0a0672ccbb14124621e978849225fc495390ea444818ee12212e918a1a12524833642463245f2ea1bcbd9030f24fc4b87309633c5048291103624c53cbb20c2ec77116122298a10971426c90910f26c2ec570732bc87)
(k 8 22 0x5252d0a12726c8598854243653f2ba25aa68e113f1c2988828ae0cf2623152d13220c2f889136284870b355c61c424d948c3145d8bd15e8e89889fa0a55cba8c923a3a92b05ea1e12d4e52311a2142cd092be2d43e8a115915e2d44f8a115a40cb8a0a624b485e9051424ad4912d2924c8629230d22bc3e9972ce474429052126486292d5344e4e15942563644488d142574ce8af1761362ed39292b2a2219e4bc848919b21b233cbd0cd6443e91112d222a6848c64aca5c51d0c95b43645bd392224755926258941)))))))
(br 57
(br 169
(br 171
(br 133
(k 7 25 0x9520a09548c1452d0d22d490828b3a584ba83ba2ab985090e5444b53f11d5b45e5270c54945e4a6a56141454928950b74fd3d1051414547f12516ea485b820cb715a918b10ee11c6c8bd0da2342dc4f8772ec25a9194213e3e83e95e24c1dc5b9362182b84d96e3d83d94159c2845789b24e1fc3e9672564e489)
(br 108
(k 6 21 0x44458893098a461f41d49507f50432cad12d24c455832d257c9709723a488a0936246878a0a921310ee4ad232645148d12d4f41321d495966494af88926215c2988722a24c5d88d1969d842891a8228ab294217628505)
(br 138
(k 7 24 0x12e272b7a464ec9e88e92616148c9293b6144750524e1122642645a9765c4cb8792de4ac5888288b2a28e9394c45a4a294159c2d44492b29a474918fa2c22de9187d24e4f4b390543c4ed750bf16f48d2102b4418bf4145a8b31365144c98d32e59c5ba625346493d2724949392b2eaa48e1)
(k 8 28 0x1251dcb4891ab24f49f997262a88a292e058a76968cb1062b892a3a12327aa88972d41fce1123139474ae8972125a4af858912a698311d1c2bf8a894d3242ec2ec771128889e8b113b5654112b2624ec4a8992424e43c96911d65448d2516a5d49e9110cb324750588e10bb48c9eaa23244688b3061f4b28b307083f1922f523284535111222dcbf04b8ee25a5f89b1c20892c51d24a4988e8a4a62264b4a0a12a2d44f96515a438224bb59c21c4c450856a92425050a21314147513f25a9e8b796219220cac92b2424e45d97a2642f4b30879665fc5da761664ec5a9030fe5b8bc8bfab2a089892607520a254bf19214c0bc9f12d2cc292a8a1e21ebf94147417e82884a5a52464971256474b49234441855952d2d24c4a090559c4ec3a89f14d144284c92061741ed050622143489903624c9b3144e527))))
(br 147
(br 133
(k 7 23 0x292968b3a8235e2be2eca116a4443a89113e3784d8a108e524888bd10e16c3b89313e3c85aa722be33c8296911527cc907d08e27c8d12b32c09909214c568850ba234a10ea564c28670ae33c439152ec5a8888753ae2444696e1366483b93e4182ca349764544685e92222a4a98b0512d42d4b11121423a8b28b54e42645e90516a2c4438473142ca9cab60be20cc90af0992dc588b532e2344394f33c3322889533e33c4593905e1d49f0b514d23)
(k 8 33 0x4d45e84b5352e22b49287916a524a297527e2242f4b899e142578931091114b44998a5a425a2a99226c2cc2d4bb2fd5b13e1b2284928c52c4284ad8c9244314648364629421e4489631922b66788513e9196924acc8176a293f56c56d315b4224164cf0c52cca684760c17c6c94f27e3144c95916a32cb18b309b33c578ad13e82826a5d4648ad12a2352d0da2255b4ac2cc67967163414a2a8226a2eca294943c1115152312d4e433c4b4b32c6166878934d44d54913922425a888d94ac51462a0a10531488a7eb284c54128a5d4ad96124a1d42bd491492fcb88cb2ca292648b129a484485230b34ad15))
(br 179
(k 8 29 0x5bd2d2ea514459710c92e2a89032123844d4a08bb49440dc30a6aa2454bc90932e60c708ce20a424bc8bb6dcd59110bb28a8e97f0c51422d4649694e45bd2b0d958c6144e4cf2c2564b197529e364d09772d24242de6793952411533c4fb365a4a4977342564bca8228425a3e9651b22cc66ca117a9a8a295f0fec585952d5ac5bcb29491127082d42889ab122f44c88333c42867966284471160563143a88308e01e5e8a10fe22c448d92de4384891516611c508991161ec284892ec19d2b43c54496a6219d2b296979192634d385accf176495492fe5349a98922a3849892b0a2b3e9d8afaea42467caf0c521c5d56f2226ac9cab626250465a1612d57ca88bb256474d590b2c6454b7)
(br 187
(br 135
(k 7 19 0x5883796623a5b87d0764ec2cd6f0b110e12e6c8b70ce2641795f1169685312516e8a85999e27c104379350ce40cc79252f2474b79362b65cd2305e8de284449150ae2f8bb0b31325c4828e139e4ec3655f23a1768a856cb75e42844c8fe2464f489058942928589360992c44d86c9664b88e9351663844b50517b4f49286c92562c2cc9d91d5044b50933c77)
(k 8 28 0x5fc092284c52622449726a12e8a96323a206a88a89660b1474d90a6126658598b12c622c499152b41664b8c527c1666c8ee0a784e4b86f0f6414b989113e06c498c51b24d85f8499964b49184ba223389f89f9150ee2f4572b6364b709ea722448e8fe05a97b18a2f45b92e9f9c303e1bc8289f0fe196d796f0ae14c2f8b30ee58c53c8733c2de3b97605f4fd0b0972f22c69887b0ad2f45085324619e5988b0ea60c448910896bc166569b22e26286497e13e3249092524656c629af1160ee568bf4541966790e2d20eeb19092b65c44c8cd162284449231b21bc3a8c51166bc5f8362c63f865a160850892348a8cf17a2544388a8cf27c7708a93e338468692b44c8439262e2b99af2ec2465d96e2f6a78a889a9113325d4598ee48c8498b2b64ec908975fd5f))
(br 133
(k 6 25 0x4691165cc198b142244ada7e1114fc489d71622f8a796a70c5789b2ba1dc4fd7f2923643f98f2e64c4cf941)
(br 91
(k 8 24 0xa288ea7e5fc3b88713233cc099f0cf2f4504d90a6919831653064d4cf9514b44b45fab613522227cc4925142b18a6b1a66cbf92b17e4fca0abe26a26aaf8fe23a8184459f2c62d4c490927215c6345aa8206928ab1af25642ed830d963c2bc88a7e40c05f56d2d4ec2c6968fe15f33c3f8770d9234508972b217c2b97f54448c4d55114f4b48184da762d2c7a1e2b65c49592321e26aaf89b2fc54491a3adb8579031412ca91a2a0cf43ca294d2622ca63c9fa3a5448a8bf2b65a413f56d2d4445348487b22a43c4489a99d15e1a4cf0b15c44b51127e2fd5f11121e8186784ba225358305f4eda7)
(k 7 26 0x5e83255b2a2264489092924944f98a19b324cf26225415a445235fc4d5411414543f85e9354ac18a4545fabe26a64911282cf84ad2d222504d915132a494a098b2625acbc9651b267c848968bf246ad95d22a19e364cf8d21fdab12d0ada46454a6ade2a2cf94f292505710489114fc5794926a4c4679151232b46caf60cf5048894f18a24c9593133e2a2b79490fe37e96a3a25a475030b2afe5c4e1)))))))
(br 139
(br 108
(k 7 25 0x25c418bd10a254438911262ec3d88d18f2fc9c9050974741669588358c4658512b166ab83ea7602f4add710516e2bc89058cb34cc5698b2d24944185692eaf850a4e1062764e49733c584544a117a59456d9124e1d4668ad9222c6ab8971414ac5058b1514ec4148889930ab88285614e458cb28972de4ed1918b4944b53d1390959352ca428bd0a1254254911052bd6315725d7917157d23)
(br 103
(k 7 19 0x4d5230d22468491927a5249c84fd793248e92507d2f24244d9192921fc9e89312e0bb2644989b12ead91d4b458c48cad1921f49c8931764758b0c949c2bcadace5ac5bcad91d2fe31656c4da7e5d41f55125a1bd3b0648fa24c254af2c64e4428bd1762cd33)
(k 8 22 0x850fe13d2cc5e8cd0d22bc9289b2845a4a68cb27e1fc3d91aa88890af4cc154bf0d308525a57c56aa2648224af2542b491a7215126d1d0b395e0b3544414890b334c6747b12a20a5782cc8d2c49907b14c3b8bf1921330b30fe2bcaf96756c9c89a07b166918530bf4cc48d4d19b59c9daa22a225aad86904d144b38571664184492309a5fc2b8b31ac2122148d12a3b896905276255490891661b43dad2508a888915126452499a325a4b2899abe62cb3b3e0fa5249c8610ee12457858a321644388512a569762821ec1dcb324441423a5f95e03f2fcbb24c57c5041a44b49587f2645f919544498aca3a2242a256992444325091574e4b111d1f497)))
(br 91
(br 103
(k 7 27 0x8d05e5630be1443797f18a9187d2ce4cc9d8912648487b0ad26c26d050ad4649c8a8a3a25a9385e5352224cc9d98b2ce4648287b2125d84696211a3f81f4ad316414988912322246286f08e2c484896a1e4cc244888d926c9c92e0bd0fa4b91d162214af)
(br 93
(k 7 21 0xb11f45e8c50862b44388b1a6474488288ee1a64f8698914542446f0939122644891a15a45488906232a78bc8bd26243c2c47d0699572124b4a89424688711618556ca08b12a219c9908924453c9f1512629e8988a095a938144a10b12644f96557c27c3ea2a0992822b483315231051ec132144a08c52226154f14f63c9986f2ce2ce4191d2764145f)
(k 8 25 0x9691912b26a4b448d5916d504b38bfa761fc4b53314f2be43cc293320659c96a322244b53124aa89392222665351d08ca7e2668289da8255c9a96123a15e9c89da9212365d692628a88288926a9385449d91926258891a222b23f8889154cc27d054f40674444d9062c44f44ecb1139444b58912842c48787f13414288a66136444ac94d1220ccaf88340c2442b97a1363d848c2224c8ad2144d90634843c9ca46564af9270fa20c3f86912226cbf0751331a45ea3a6289a8418c591a2245789b0f6b18568ae29e3a8bf122454b3891a3249455d311652ae15e9aa5622a24533222232284b3a721662ae91a3a25a60c4ad5b1fc4cc9c91d25660d3b0af49cd9)))
(br 179
(k 8 30 0x6997f15113b5c52d1b258ccd896a564945cd312d24e42cd271592d256c5a57933625a9388918a5b49c9252624554112d0974ed4d1492b20a25854147449433c3242393923a1643495e11a1bcb11b23340f6af9762453518a2cc4192b31e34c6709724a5245e9092725349f89399221c988d31121272761ed3509a5d89f98a5084eca6a3a2145788b13e1fc378672b2284418bb35a63cb58d92be56c8a8c98bfa76b28cda8234c93a321b24ed5716517a0fe2548492d11656cb111a11a59899912364418144c50fa5089f9a6888c99151662245d8d311658c339192124e4c5925342162c788733622a959311515a44b4c519b49cab95b43c2f41d4468592b44c87f08d224132879762c68c887ad619e8e82ed334c41368aa76364ab89f88caca266a092d11a5e4ad8579b25ad27057a4e56c5991d26268c6c90911526c9ab3615a4b45e8b30fe2254f07726249c4b8ad28505)
(br 147
(k 7 28 0x57d5b10e0ca5f88d24a504418b32ec2bcbf94910a5acd915f5c44f93d1414e42cd2b12355c2e267a7e2222ec5092d4644d47f1712444b45951131414257cac9492ec5f864a7a246b88b293e20c46891a5a122a09162b62569aaea1363245089a919136245754cc2b657d232565acaba2a0bd4fc22a3a95e29e6785d8be176508b891622a4fcb8a7a2fe468a7a5a2ca26c469b28289695b10a4aca495f1754d50f)
(br 171
(k 8 21 0x48c27c35222222588a8a561fc498b08b11b28e858ae6035222629a62224ed5f08743c27c5f9762fe445311734f42f291a0a19212a5889d93632c2f4d90872fc3248ea2224c5d9051841ac6c9051762fc3e8a12344ec2343646b1421f4b78a0a62282ad86caba13e84a4640ca493d1dc504ac94f19219210e959595448490518a4444984ba7e4f4a4a5a27e4ec1762355b111424ac8469b23248292d27e45453d5115129e1d4b29051425b4889310c5215711412724b49db3e918b2a7a1922a25893112656d252d62464b4a493913b10e144c792d4245e93d2d6958282449255446c91547457)
(k 8 30 0x2e659468c98973336b797f2b650433d3548c2c4af161564658a7a9a29e998c2a3a57433d4912b1fc4497b2062be494930b1192474b49091a656c91a22119544b282b4bd0fa4252314225a48d110ad20c9889992208b2c44986795e5241ad1d27c1d52b11d2242248e96626a4c459965256ada7e27e18a648b7a5a4ad3d1112a24249aad614148c989692d68a8629592e64cc4691d27a3248c96b26252444975058aa2848b899e56c8aa1e0cf48c5f8671714b4d9)))))))
(br 138
(k 7 27 0x5950f4d443d2306f4642fd310d39872ca9a9a617e9793204cc7d4657f2b662ca19913365a44495327e0bf8432ed192a61646c8bf16693857da34c415e98a6a2c6a48bfaae27650498a1e27e364918b35c50506ca0a34c2894329a4949992b29248d611052a68e8978918ea23a879194e4126214af0be5e44888311211234c419390d629c9f0832ec5f9921322144ed192725246498a0de4c49193929a2463a8d1a3234ccd)
(br 108
(k 8 22 0x48c2f4254ad0fa245a30d19111bc3b92d2dc19e8e85697a5044a9432341bcbc9963466285697612e17ad192d2cc3345a45929c08d21c628952228c8910fa2a45988890649485092846a5a4e4bd2222a43e8910ea62561021cbd12e5389115e8482ec4a88515a438910bd2bc58d311669a82f215e98a6a2552311a11a1693b31659c2394318a2142187d08515e8894926426a1d45996510a4c89c9412f48e82dcbd1262544c8a90be46848a121664c442a222223e97e10e1d44689a9223343e9421114fc5097926a524a1846a6616348c598cf2922dc999760af90a2bd3350448d53096ac6a7891841ac68c88ba76246ab8678b7a7e8e82457149d05)
(br 103
(k 8 23 0x4295b1f49194117a0c2538ad0392bc184579665a44cc9191210a5248788e2e63a88292f2764754313331456c44857a4668c9789f4c40866489517a1ac5b98b2622cc8486f24620d110c91674248789f23a8c84b46f29e3122ec578c517a8489dae26041d56905ea124384f84face22e6593b27e4245e97b13353d4904f92e9883149115e474a709918a2f48510916714e989122ce61c3b96317a2543791d14e3148b8834456f1350568d2234658b726a2f52327660c9294924e27687898af24cc152bca5a21e8e8918c90862b496a82b083584288959cb199d2465e43250907d20c9685491a1926282a4af25c2bcad23a13e25d0f06115a5983e8c515e45c4190f1662b45b9331121a48e8c893249c829221111f4628a915a2cd6913512f24e578bd1274fcb191727626a84887a3aa48afa8627623a48c6f2b64cc2ed4f21243ca092746565)
(k 8 21 0xd214e21d092a61421a4578f62649281ec7d29ea483da624e4414919121172bd410438af264348bca621325686113448c448af0c25e848d391124c44d4468330ce494989052e6848ea29226a9c90961427c27c43844a8229a4893222e444c91233468e8594910b29c84c81bc7d24e5bc5f93919229c208a1444348ea29a49d310c914e222548970bb27c59a12152324568a215b09a4743a8ad21c3797a628ad8b28ea668938a0a7e09124ebc86127e9a92523a0f6648325654644649f98a05998a29c852b688817a5d92b21464a9a0d31926292715e2c82bca9292b08b08ea20a1268891221e9c84b48d08d4646248c9492ce64cb98c910e88859a72d18af9614c533))))))))))
(br 129
(br 112
(br 103
(k 8 27 0x2b421a58d2325e12c48c5f2dca78931231565788d09150c15a5ba76274484b496a1321232d5694b4265490ab1212bcc91592821bd3f15728a2d4af87b2ca2bca193b27e4b4a796725e52d391570954c4498bb95659c9f92d29650d0511e056996a2855c952ac4389d1922d4a90752c425e968ada7662cb18731960e25890d10e8784c49d12f2764cc49a8a21e55887a5a4342bd2312332c1dcc924225e9c88f44429225e5793a20cc596f112192568b2a8a13a548998c90651925688332c32d510a922c1124b9620be4cc9d887aaa4c49189da5e15c20c65aae0fa568918de116588af2ac50420c449561dcb28328fa1b43a8b116a5b83c93923d1d)
(k 8 26 0x5583a93929a594b11332d51d0b54dc42857a0a5145dd1105a96296854aaa21ec29491475a44dd5b27e2729183a87f112554a3a7a0830af48d391562b42b4a92ee2729789c9225942d5472a2224a489693143c4cc96a8226448c578cb2ea24cc90b52729d8978752c429e59444951192658b50b51121e4951065251d051a662bc478712c65544884487111e8e88325a5e93a13943cb70af1532c45546490530a5a49d9234dc1d48f0ce21c978b7484156648792a22b44299530a5d4a187f25e59487856cc9484969692b22dd0d))
(br 152
(br 102
(br 101
(k 6 18 0x4dc5889115a5145e9111334749e8d907d1424fc9b9411191d48888e8a729a55c9b8571425048a9b22a44545127a22248cb12ac868569472041622d4810a12bc5490d17a29d0b)
(br 83
(k 7 22 0x15511d12f16a2f8b12764845ed4311d454495411434f4265232ac20c7b10556c5554f1052242ee1ec50a0a5049291510e4ec474ab2e2364978ca23a2b42c85d0b615c488a111234c5048715e232588918b12ac8f0950614743d859112414464a08ca1565a85a9065144c85586a2845197a42c4bc2d5232fe4844889e9562b42e9251a68689b8a11324ec578b112a41423ab395617d11)
(k 8 26 0x4d83398a2a44487b29e8293d2b25345e84da6615c6c8a09620ee2d499849a9e2c4504d94742bc55a3223a22a47a1e23a5049292121e55c3ba5e143455451452dc2f50d02b4578571062a428cc554c3d856a822825b862a4a828464c524a34c558af21a43c314995646c8365414bc156878ad28a4848a9621b22c42f97716e4bcbd0835353704718a2dc8e8871a62bc9e9330d62c5230b10bd0d943c2d4b114223cbf8364ab15c1d53327e28c45a6e1fc16a4d8c553c53d710bd24c21ead8ab34c8e8af4442b4588d917a264548b710554c26cb524634d0b)))
(br 87
(br 155
(k 7 23 0x2b2444b517a9c85e9112d2a296f0a695951d1914558c5349caa20bd51d9525a4ecba84e5234844cd2520a2661964152355417a14e58a8e97865a822761265e95a102488889950bf126a988f0bd4ecb085a87541414e2ca8e16a14e829360408ea19c9b2dc4145e95a2226589c9112c515)
(br 91
(k 1 1 0x13f)
(br 163
(k 8 26 0x88c96209d21a9195b1325044785a9625bc8592122a276b38b7a322b64f54511d0868284fd732b6cd85a93b0b52754329c21a9189188f22a5e454939242435610e65148595317c29ca104896a2c25e9a65245144096d2b629c9b06914d1025a840a0a10e8596f141514478828f20734151514216a4e42596933619c9696229a90847a32434cb0bf88f474a2955232484868d322a5a49d86513208e99ebfa0a2fe4892f08f65c1362c4699390f21f44a92d2d48c86521ab38678be2f4ab)
(k 7 20 0x21613a2fc8ca3a5a4a084cc8595a09d29d1d11e16a4845911d2fd2312128a5c5b708e99eb3853ac615a9e8658a8a46aa885a720bd29c6788f4ec5dcd313912548c5096928a464a084a9a658859d4129e4b4888659150a92545cc891152c42a4a715323c4cda70a7414a4a3a4e425d2506b4ec29c88ab62a69e85391d11d50ccf08e8bd274409050de1152744794e85a7e10b2fc5894314153c2c53d2a213a6785f8a7aee9181f4bf2ad2f))))
(br 142
(br 77
(k 7 22 0x13a51d4f04e94f4ec43d712c42f89691e097274cb2de19c5bca710f1bc2d48312627653c8a9a60970975845396207325a58aa65bcbf02e8bf22a32c9d8a72865a85909d2a4a89470752546c85a95a1a44090e4642a4568cb16a828be9251332d42545a94e2e64cd571492aa4fd152221522750f14b4bc5fc2c465a86a98658ac87aa889788a91910e5044bd7950c87b161961963f9b21671b253ade12f0fab38a190e54c29c6caae5f95615629cb7)
(br 62
(k 6 25 0xb08c5a2a164a889114622c2ac8932c244bf0ee53c2ac870658a223c5493a1ec2d49304e96a8585595a4646c85f8d334a1d48c8b509a588558ca10b1626590208353c5f8813142acb7)
(k 8 24 0xb50b51561a9530de2f419c5397e18a6985a8ab25c2ac4b0d918a24ca30f60ad25c539491521bc4981b95617ccf05a9023b815c9d156398a983f99d2ac3d83397a1b28c99617e19e51c6c91517a558d32dc16a5582d49d15606a4894e2c2a9829cb52544b8419a61562f8a90ca911274918a724a584ab9330ab45453c85aa614f54c92a865f8538d906a5683a84096a3b8998e614e24429ca322a1464e8ab9a6524444a923c29e5384148f23250cbb9670a72d4bd0de1ac3b8a912e67825c9d20a22c5f8ab2c62828a98b0a342c33c6916129c2f49c85120a1bc591232b450d490bf16a092859330cf5642c9155f48c8aa8ab8ea6c8418bf292364be93f2321225591e65824a5f8832746c96d0c21dc698972ae4ec409a328e2b4679151468784096e438b1)))
(br 77
(br 130
(k 7 24 0x1cc488569022a4c5049aa6a7856ac225454d3d15350c508a30d61fc4483494e514a0824d4f2d4454cb17e02397109e2444b96a8a88127e11550c6595515a5444516e2a44c8a8a322425f92d2224949b9561565045a95729653c1168aa6e4ec478a92b28784788a90243d0b)
(k 8 23 0x538a09562b21775841563652f25a4944793318a9ba1e54c1d50b11948442c672c41168ca9a25e2ac548b51964184549943415924a978ad9255c41d48aa76588892aa21c8694d27436434c274ab4e48c92d1155541b2aab2a12f4e43d86b2324b4a78c62a64388aa8215531653d5b1565fcb79415341a452d2f5c44bc5b9414f44545388f42c1d44541d453a164e8b70e625e5588aa6e2c4a696a27a4553b07923245433a660791624e89989725e1629b8b52ae558b09372de1dc4c9554ec3648a93b21c2d4b70a31561f46594f204276ad94f1522fc34c8131413a4395925e2645ba1626e59c9994f0f65045f99b23d0f44424a4e8bf22a2222765a89717e3e85aa9a514a992f1711964948893729a4bd390a95541448311529c19c930b51ec23c690b52dc1cc990b5434222454b494d2321ec449625045090b13229c8116417e4c92209b85053b23216a2a514b1069ae242d2f10e32c3a90d2422d4ad))
(k 8 27 0x6ca46314b384bc832822244ea6e1fc21c670ae12320d4712617e858518d94ecbd13f2a43148c897152254751372762549e9561dc2c6ac93f1a65144e8ab2821b4a70bd20415353cb393f15242c5591e6782ac9b87748c2aca727625429c8119e42c6996727e5b85f96a276a1828c5fa6e5fc8595b12f232a1885ae2132539610ea8a85596328e2845685597a1642fd2316a34c5dc454b529c20c5388f52c2a47b0455770b22b8ab2ce4f44196e14f23c50cc516e6785dd550d6284ac8a92e251c568a719e2d49e94329e66469a8228e858151554508ab224a594f19e4ec34b12484b894711e16e8585593f2a24ec5090b1465e8ad286b085a88f17e87a0a02297a918b50ea1243b8a914e0cc349191564dc3990d0f6484cb)))))
(br 134
(br 156
(k 6 21 0x11125a9782d56942ca695f0a745427a2fc5a95935625d2f2f654cc19512424cd371aa266ad88f286464928cb)
(br 67
(k 6 35 0x28e58c968cb266056a825143a9590a60ec6594e224d785f0ee42c4b8ab16e55c338a290657c3348f0c962ccb8a292228a8a8d90b74f446a46246324bf066912a184950b59c4d90f)
(k 8 23 0x3a8aaa660b5484c910b564225430b494e9b971029cb54855d0b4a46a2842cbd4942f52d15345414e5e8ce04c94ea2943196484ad099a5e29e919471421d43c90b24a5649d0569474bc2ee64a4650c969b114725a3c981123244ac87558c50488a7a28e42c8a93d26e5645b8cb24a534a1aa22224bc53d6303b504cd96f32e28a4bccd9972eec5899ace54c48d5b18715a8584ba8629ea897309d57c378ab33c17a9b8cb29e134908bf0ae284488b527a59caf89325a14716e32c85192204508cf2222d4568ea50d191230ee6a848842c6c90623c3a9191234ccb39430834bc29ccb2f413729c629630791d44786f0672bd231592ac990990991ec55a220a12648c95a1128799a12d274669230cd42c5589baa22b48c8b711133c5151511a3647d)))
(br 140
(br 102
(k 8 30 0x2462844888315a1fc498d918a1bc3b89b1234544384fd7f08f15959cbf999142538832c652c51cb3ade2aab48b729a558a09114f45fd5f09194e21c4197922a2b89eab643c21c4d8af0f656d1708a9560d43b8570a248d3b11d11756c7314114e32d250ad13624c628b121e59ca591d276c581b2a394d22e454cb0fe21c3b883316314ad8931454941b53b0e632828a9f9492e2564d785b2be52cada66504b485648f4f48789fa762764f54d09194ebb96731626c3b92553c56ca78c50f62de8aa42099a3a574418674fcc09632b2524b495133251ca098b27a4eca688aa42a182f5231471471ed050c545c624d90a3a0a2b8bc8478a71964f4919891ec4ca9a0ce4ec9196222e2cea391a3125a4a489320a88823947246444ba8b1a862c49994d504069415151b25f458d1714148c628658ea5a4ad04f51124a3155b43d37)
(br 142
(k 8 24 0x4cd4f28a478d31922bc3b8b50792c4bb8b708129a50c2bc245454fc2e6a284790e6794e0c916e28653d3f30a24d4516a4d899866caf1226788116265867867a8a5dc5a8b116e32d8b04ecc59430de3254520a45c438834fc3d825cb295a43c3c8830de4ec649b5342634a88b133c4fcb709d891514c55f426ca688f27621c8b9850cb15e678b516e3989988f1625f82bc3e96711e6789f87d22e588a584d94325c51c588da0bd59d4d0974446794e0da5f90f09c922c595610615628a1965590e4ecad0836143d94d0ab17a48812255a665f89296e1332fca91432c428caa97729a5f4398cb16e4084fc8f1064e4c51451f4d909f853aee21c2c94f32c648772de23c14e14ea2a9e5e8b71622d423cbf0bf1cc514c513329e3ea4617e51ca19230ee32e48c9f89191e5344985928e17aa187d2de11126cbf8b72461dc6d0f6314b110e20cd5)
(br 103
(k 5 16 0x32a8e5543d8571020d4558510b111c9c891097196648918de1f545)
(br 87
(k 8 27 0x4142d42b219d232f4165412ce1dca708f4f43986484b91e19c3e8770e65c49c96219f2ea3a87b0d612a9c95529253492858a7a162a09592ce4b563051d372c4d51151624e4509672825c4aa88f2b25f8564a726c59429ea294ea188a84897e4981aa22a588ea162a89234dc324a709228e3287307728434d3d14f4cc3247d0d530e48c6b1335c42b85392614e4884dc9714e4fc9996f28a28414351c7512c4d85920a1946994112647853aaa28e53c379231221dcaf81e4b123d3905ea2a0e664853a662dc4993d2b53b14f13326e9c84dcad96927e588850fa704c5a8a6dccd98d2e2534aa9632b288828a589234dc48cbf3165cc515430ad9aa2d43287d2aa244388952922b4b998b2fa07316a5887112a1f4c686519212c488ad4dc970be1923b8479968b848c9c8ea3242f807526d372665053b17e19282a2a0c95153f14155424c9106732cab)
(k 8 25 0x97454454594ad3162a43e8911425583eab64142c8492225541028a99212e5a8698450d21bc2e8512de28a8a98a2b6878628a38ad0fa13c379620fa6c837ade0b14dd0f0b51a451cab0d624c0d34543ca6e5542386b1422d456c971dc2b61184f0ee24c8d0fe18a554558a10422f9331cc1b2a19675042e22b4879392663145597d1224ba2e06490f2c49753c56459d452de9f82c4648a31024dca18850b11fc9e94111a1f49704baa24b42794b27a3b88716e17c3242c93d2e258ca49152861dcc513724caa8ab354286137156a3a2a58892a7228ea782729224a3884ba7e2442f8a90da21c8f)))))
(br 102
(k 7 23 0x91811e588cb25e29ccc85b912b195511a2a485a82282a7820491a82a986ca76102a48858d90ab2c55913716a4fca08ad0b742c5793b1494cc4fcab4142d2568ca902a2820c539b24bc9d8b12164ccbd1591413648596130a50c5494947445521)
(br 65
(k 5 18 0x16a438511a62249d09d5144b8b71522fc5585589b14f48cd90871cc87843a2e4bc54cc5)
(br 87
(k 8 26 0xc4806b45ca195f1962fcaaa82276b899209517e54ca1a8a56c5393f4e427258ada8a933023d1525e5fc9b9c114155456cbd5144e57d1454cd2305a5372fa6051515a45cb89612a6b28a295218b2cea2ab21925154914147429c999532724ecac9612a25a459d172b64b4555232be678316649370752842fd55286a88a927654c9c94953c14e9d88f266908679411232d22ad5141412a589492ca4bc9d94111e9e811c5052353cb4867a5e454ad8bf1421cc4786716e45d0b)
(k 8 31 0x2ce55413a258592ce1845b8bd1526c89309d1dc56429e3649754443c82a664d84ea920a292ea88d929c13a4b98a099936bb9175842c24fc378512745957d0be1643b8a916e43c3599e08798a4d9412aa5cc33c4da861b29192f54c5644d8bf2ee52ca49392862dc408c522e858b2832a8a8b5162574b89652fe22a2d5692da64875152282514109534e49e9612b24b4a588d20a4cca7899a3a10e6c9369d850c324594545a93d18a9b8a109b98a4bc998a711550ca7a4217e2c4658bd1515042b8a726e584ad9690c54849e855a2a33c8585fa4643c8f))))))))
(br 133
(br 134
(br 139
(k 4 11 0x5654117e09b126365272248a92d1a650c6788f)
(br 112
(k 6 22 0x12d2bc418510da5d4b389b24e264484cf28e6144989f057923264ad09928c28e658cf53432c2bccf5642424bc4895e24264947106448659652fc51d31)
(br 102
(k 7 25 0x15929c4990619c288892726294326a010a4491120ca70ce4ac938731b224523146144bd1512c6284498be2a2504ac8932725681ad4113e4e49893524a5786ca2a15a29c498bd32c20c770cb1bc0aa97a10e44475282538710fa0b2508a3122204b996704f8f229d2b1eca188a9230ea2184192315e296a18a0b2a17a499390ea624b986b146564509120ce2896a26a2f43b95912b444d304e54b4443685d1324549b)
(br 147
(k 8 29 0x2562bc4999717c05f2857f2462dc3b17f62ca9850abe142b397e17e4e8b515a27c518274bf20c9287103690e2d44f8af0be6582749a9552fd150870a25649aa5a17a444cf12315e1461dcb513222ca5ab617f123534b48ad27224c518be246af8919064d42bd3112352c5344196a494388cf2b6a785f89085f8b511222d4711a4d44f8ad17691857a720988bb25a1b4872fcb386924622c6313122a22aaa92612d21c9194611a2ec5fa960f215e4c8892722045a922176314678bd25a2149a9152562fc8329c1065a86d0be12d28ccb1cc22c5f9392964948a8830fa5c49a87322233c96851c9e99305a58c9292d26a4e44194b29d5b0894acb399215b29a21c52cd513259c6c93116e4499130e10c568cf1591aa594569351393252d1312224ac4e4a397115e444959915349697e1062fc5a94d32c0cb5349897e2bc1b25f93228c4095b22233c568da4549b)
(br 150
(k 4 13 0x2d44d8d919e2645d8ad18a18a5f8cb0ca17a9287d)
(k 8 32 0x285472444994b1a62645188734623c4f89d16a50c5686989989096d2a20be99a4628c498d30bf21caf12350ca58cf53c4bc6709197eaf828d3156c1a65f96e1162d47112b15e234648cf0e24549b1591b22fc52c9b1a641821d2b1b24456715512b3244daae644123324498672b24bc5a84484ea625f89b19e2dcaf1062352503d8a1a46504cb808c1321197e33c1ac6510e2c63c88b0b62b4204b51a322461c97b1616a21c479470d6aca460cf3242fc7b09b2d46353c3248891515a222a09932aa55c9308b2c62842d458cc908cc19431364e4aa99356c48c5fa5612b5448889914214753c3545858161c4d93522216d39122518448c934caf2ce136a594e1792f49a99617a2345a8c90ae2dc0be578d32ae1c46488b13e234c88cf126494418d61924ad632ee5641c4772ce28e4c49b1963981422fd4f19e21cab95f16a50c4789789a32c888712bc46883136222a58579a64547d))))))
(br 152
(br 106
(br 95
(k 8 23 0x7f1164ccb189389387f51c2bd110671ac225330930d63e8939362224383596e24e26c530af4557f1332aa48d2b0318fe4e43492316e14c879096041325e906246a184ea5a02f9424887d08647451c1ed232bc49d2d1054245fc6309d44415c9312f1235fc770b710f2849690e0eea18888bb20c51cb55b40be5445790931e5dc9307748c2c45792a2a6968c9ae61424b4b98772a22d56309115e21c4d8ce2465b92b0b543c16a5e91120c4554356c4b44b49d1322ec5a973142b3857955177414a58bd11215e49cb525a1ec0f44189115e3144a88b26c2d4b712725650a9208b49cd391132652c4d843a3a0dc1ac350be13224ea48bd0a64e4ac98f1495cc2852b11d20c848c9a22aa893a0a25659c9f8832662844ea5a2964249393f10e5244fc57a662f45892d0752d441a420b22441ecb12960ea4591d16a2ec8489d11214c41a4604595eaf8af9128a8484959232ce3688950ca7)
(k 8 29 0x12d16e534a185384c89b16e578489061f42dc872841224b43f87320c9f89924e24c5d851292194579552f448d7709b1bc4ad671491711112e25254b11d69c2796d26ca38a112232a9392f09b48432a44a5624252493a9a0a72455f07b28e4ac4309b12b56c510a72f42254305b9229189589b0a2524af05089d0ee2047b246969152d417a2648e91148c3387d0b624c588771364fc3796710e1460f4af23c19419c29e3493f12a0ce49a3a16a8a8bb2bea482a4b54b41dcb72460539365a89927e57829d0912a264578912f450cb892d0a315e8e8b70ee48c5b09125a5c4b193f2ce224a10910a753d270bb23a37a0a05196e9597716a28445851a8e6049392d0651dd0f))
(br 78
(br 190
(br 112
(k 2 2 0x2a42c449)
(br 163
(k 7 24 0x15e24a2bc2466c9393122d48a9222242885788e15e4a87314315e518479765e89f0a117e5885252b2124085884722a43c438bd112658578810ea2d44894e08eac81e4bd29617ab085e96253cac8a95042aa19343c1d43c87f2fc848d915ab894b09a2725096220c408a712622a4394d1124d84986590e624a483a9b25651d)
(k 8 26 0xa589f97e5dc164bd0a7534378b4a6a15e50849a5e1392fd090bf0cb2465b4968bd25e5ccad9495dc848cba5610e5d89f44453c4d90615f2fc5115b11d29cd311d043a3a5a8bd2122e29190222a57c9784094e1bc8488319c29e56c5d88125a43a1e27236444867ab257ca68a101090e5e92210e2f4a6a8225e58832ca990e0d921d0f02b287875196439365cc5f953444848658cf2e654d3502e28786f19e2a51126c5d8d92123d88793e53433d2f11d2442d4812be2562c68793319e2d45d8a314e5e819ccb25a5882fc8725a11c3a8ad1764bc4a8b51621dca11a6b385e8b52564fcaf8af21228423cd30ae48c73)))
(br 183
(k 8 19 0x12326a4cc8e88888892a3469195b53c56c6715b4b4a99150bf4bc48d4317b292b68a4a7e08748c9993f29a384cb0b510f1c24d8d31762685251d2b623a4191527e4bc2fc2fd111225a95311d50c32a54c9b0bf4752b06797a50d09099a229685a92b1123644f91d2862645e8bb2122685f90f1625cc6788a97a27ca98a1a1265826c449092825348728469ace2e222a21e8ea922123f9730873642f52d0991f467c4394213e24c59c87ae23985a8bb126268488b8a2ace8a590f0872fc9b0d30da8bd2544497e284b99432da26c2695e0bf0bf26d711222f43e8a10bf21cca94d0bd4d4cb09515e9782b94f38547)
(br 151
(k 1 0 0x0)
(br 112
(k 4 7 0x147152152938a99124e44c949)
(br 169
(k 8 32 0xbd1962664e4b492d2a258ca795b11650c5d89995e48c554911a617a498b8ab24d4bf0bd28426c810bf2654713d2b29f9112be1dc48ca7850abe2222468e95929a4d44d8b1132524196aaa5a5f97308752c2fcd30cb29e454a18ee25a494b394f2e65544dab6bb85a54725a48ca886f2e657c9c9634ac2f49a87d2b232a28e5e9714746794d1324b49f9110ee57c8314f2ce848d787519e57c1366593911620c3b94925a57c2d44d94125a59c458b144420cbd0752ec1b4911112244c97e0b54443b8bb16215f24ca48bb25a5f8bd2842fcc9a462468485a8bf246578b49bd52d27)
(k 7 19 0x4389392b48c3b843aee282b38548fa176878ad1622820b89963c92d28e204418a111121d0f29a4d887a3a122494658b389120cb9943167474378bb1150bd244930fa1122f4a11621624ac888a90de21c968c524a32a8a8831124d85e84dae28497e0bf2f421ca126a4544f84399e26ca70588f62b624e4d52511d1522843c8bd1224a88e94e2728a8892fc2c52d1271bc4095e15e22458881111474d3))))))
(br 151
(k 1 0 0x0)
(br 71
(br 176
(k 8 28 0xcb14e2962bed3896ace14e6996f11143ca1953095534658bf1228484f8e61f44d8b395a1964253f16214e43c96a3a38469c6995e3265ec21c5093d29a34d3321259cb185fa7e26c2b52d1c22be32d050fe24629e5f82c54f4cd0f13910f53c4dab629e32c8a95b33e58c9fa86bb85d8495231a653c66c999761225097a2126285794617a2458113e1229c8a91392b4ac8b9a9a13e9a85189c95e8e8a787b2b63982ec9115e254249350f22a4870bf2c43149b0aa97e6c8ad8d943c254144af32c2fc6c88109b2c48788312234c7d12b38547)
(br 83
(k 1 0 0x0)
(br 35
(k 5 17 0x5790920a12a629671b22c45f97319618a4d94b51c9f8659c257c53c77)
(br 169
(k 7 23 0x1762e610e91a9e26c3794b04394224c51c9995e26cbf069b262552b14b17eb38698cfa465cc379051c226cae9512dead85dc2bcbf1c250487256af80bb5254725a438731b21d44f91129a2645e8ad15157c7090614153c6285b1a65dc3793329626c5f08733c12a5782fc872f4cb09b2c421c2b8444a92fcad8b14fc4cc2eea1857a66af97b1515bc48c731261c2298d3151286ad890a9252c77)
(k 8 20 0x5dc1dd490b397e2bc70a224b48a8a4a86286af8a7a422be4449c963296918519364ac52ca7851a4621e2b91527e4ad5b08713f266a489b5fc2f44a89113e2a450996065a4656c8a94b5dc5c52b27e5cc2ce29a6624c27cd312333c6705e89121c6792b17632c2b8371622bc5f14f19643c5f87f14621ed18d32e6418288e10ea564a69050cea421d47097a52c8785e8a92a22ec518611b231444a3a17a2fd151052969181ed9d5b424c3d84b2e22444c8e122a1cc5e93f13e2fc830698a321c2b8da1423f86344892d0b25d8931c231420a5da1252c4d8be0a258828c9110512a578e132d47)))))
(br 95
(k 1 0 0x0)
(br 64
(k 8 26 0x1c2554ba98f30a474bb95924a52c658ac94b1969191115f5ec3852717150429cb8b2e2962d2a7aba1429687094114734d3f0ad99a3844888715a878568b49962f6564af1222845da0a1061625c4cd15a2ec538d3122b386585c49693f29a4197a28ea189f1a61f48892b13624487a120af12a2d4cb08928c4c8910fe22c1d49f0af65c28d6719e45453c918a320c2bc9b29628e9f89182c96a684a48990b55041852d0cb2b420c5f32e146b386f2964552709128662859cb514d2bc5ea560ee474a395921217c2852b2c4474959a60ce53c4595f24e5dc57976a98488a0a1e34ca98539422bc928a492d12229cb394f26c2444da0a2d4b7)
(k 7 22 0x12720ca10a32d45889f29e22c6789315e4cc9f9050938289065b8950831d4708cf20a16e3393649420a2c44da4e1ec4b4bd2de29e9f85f1265fc3794732c4b4b394717f16c9f8bb16e53d77082a4e24e454b51dc59c2ed4734c53caf8835cc2fe4194f16222c888af24a5dcaf95b24e1dd23)))))))
(br 112
(k 8 27 0x1412bc9589523a256a496717723a5a8a328e212588ad15227e474c904e48f2869192d2964cc979511230aba462d49d5c4a485789f2466785f10f11e13a918bf2961cc7b11d61c0ee679472b6b388e9124fc4cc9693913624ca593f2ce27c548bf4442ae3ba420ce95ade49c48c4d86492b2744b55715a51c9394127208f1ac6d14717c49c9f9264f44e49e88310a5a4ad8ea1fc4ac9e91225a2feaa96733c19e578bd0af1969183d0d21fc4d8a34742465797e27e49c2e24ea462fcad94d30a505951432664fd7513d272588468ad41561187139346a19912da5bc339a732e55432d3d1515dca494109d59c498958e62be4acb38bf4cca5891a5a1162aa4d89f27a2464799e25a87891a8e2f661c6989356c27c48d3928e9f88e8ad2724f4b28b529a4cc959b32aa246ad8671774fca798748553)
(br 149
(br 106
(k 8 22 0x474324a38bd29a57ca193323a9f8a785fa7e2a48705ea12489730518b113a5e8a7abe23a3985196e5349e853a7225e1f49ea222644d4ab88f0e61c49e9550fa1bc3c895064a12a38b72bd2308305794614c4c8871625389b091967424bf22e2dca6ab609b10e1d51d1495344688e9222a49c891ab65a8438a68da93856cb487d292244548a3424a6853a4e23a4d8a49924f4890a711e4f4448648af09a4d89197e20c9694217a524af88e95e8a8ad8b725e4cd0f)
(br 78
(k 8 21 0x5884387328e1548911508a85143c494c917aa48d9169504454b50894fc1f46d25a0895853949c4456f246272a88ab8f61125344c95728645c9e893ab65bc3d97d2a24d48a923244534534d489211216aa494d11a2c53f0a959c3a92512328245c3a8b12e21fca988d25aa885e9923125f41e464aa25c4b98b78a6aa2d18b126a1d51513f364324d347411e9f85308627cc98730a728c324af08750c4b55308f5cc8783d9622ec10cbf05e97e50c4f8731462045d8af22455c64a6a0bd29c20427c47992578879762345f8be892992a38a38ce0da4885e8e617d51cb148c584929912aa59c539490bb28e2bd7d0aaade5f8aaae649c8b87f47509)
(br 71
(k 8 25 0x47458891132918c917a2222ca849752ec2c4cb2b64545853f13f14748d6908757c4b56705491aa089f843a120dc4c97e26a15c5e87b06e47448c3991d07329e2fcafaa6204b78993244386485718c51db732e5788e9351230ae648bf13221248c2bc872f453d5f089292505971475349f8a4a2a244b385f34c2462de6989919656d4736e65c5bd150b66aca693327e6cc6715710e16155d1d22a5a4a09732be2fd630cf85f0a91ec4491d1768489face34ca086995e5348a94e147142b98871460cca78bf26c55d0f07b21222517)
(k 8 24 0x2650f2fe2842f95715e0de6494d2a2504b792d1274748494f28e21c2bd5f1a648c43c264cd26a2468e9511635046c4aba9a324224d30c94b413e9195b1468490619a20c3351113929e444a10cd244a489b02d49c48cc90fa1928e88ea2a0893349c8bb43c2c69fa5a0938ca62d3929215b2f52513e214da9551361f44a9752d26242dd1123a8484495b29a1f49994715a16e668b51623246594128624e8e83da5a0ad27c5d87b16e4e4378aba9a17c4c838abe9184384488e17c4a8d316a10caf0b724e33aa6408bf))))
(br 138
(k 3 3 0x2922a666943)
(br 169
(k 7 20 0x10e26c5b86785f49c51caf2da112668ad8ee21233d430a1a9e8e94b266057a3aa1832455cbd2da53d431a633c5d8a90be84843b0e1ccda93316e3352309399e2be57823c9c90e91857aae19eb38578f624c5c48e93d11a2b45a8a12c628258d4f24e348408be0b531670ccf0be292af8e608333c449360a123a409410f66693312708148c2f8470e659c2bc8f51ccb08911e1472bd1d0be2dcbf)
(k 8 22 0xb8949091a124b4872822be48d4302bd391b29190f28e8e89c8512fc272848d31b42b691af62b653c890bd282b3847891a1224c9686595e3983b9432664e4a086d0a219c4198311a2845a8bf10e4d858d4f2864d448d4b5a41924da2e0a488d18a67a4e2dc3c86f13308949caf12611ab986790623a47851859c9d11e53ccf14219e8788923a848539a61924244694b2be43ccb98728e212508aeb16314bd88316e91850465a4656c5b95f15e14e6990527a24696848d4f4cc879170cf26c4756704188d33d2721c424424a7a461554248e88914231442469126bb84494e61c2f89b24e2dc8b9672fc2821a49aa4eb4ac214115a659332e259ccd)))))))
(br 135
(br 112
(k 8 27 0xab2a44453909b1464e54925e264648ad8aa95725c3988f0b726e4cc8e9774ec17d7f09a2b63888e9961674bcbd88a4242629c9092544e44aa822124284b53305f5444bd3959454c9b9650fe4e4999612b24b5352c4274275312b22542a6bba3a654428da09d1ec1cc56c9d1961a45494925c5bb262b22b69c8a9212c284284aab6b484cd1d0b128a989852d24248691220c15629296a6657cab826d334ec111524b29672f6575634dc2c69b90628aa388d0cb5045cd2f13712d4ccad12f0b54ec4389b1372b4a385485f12e2444c96913a4e4bc87111226ca88952aa514ab21250553133276648398cb1374d4a09732c413aaa8bb9472ac2ad492964bc648648770ab2dc5494b26616c58aa61965685753318b60c505530b751c9d8b1a9229260d6f4dd1d14726e16e97a1a6786585853123a5888349c2c52b)
(br 152
(br 132
(k 8 30 0x48d2512316f07348cd929265c16255a8e276be86593e6b4cd8651754bc2f5255c46157906ca5e86817a5fa8ea283a8bd27620ccf0b79555c4a290d19a285891455446542ee919675bc698a315212e5997d12317c438b71232ac32d0d10616e5d8d1a5e1666784ea4e13a92893a921969d85fa8e9a82c56f19e544c493b21a2745c44ea5e17d4bd9513627cc52c22be09d16ebe8a33725441e91917d2cc4897a4b4157544b11762dca3a762fe2f454a6a6a84bc55d3b5bd3d0a913d17e59c5489f10621c59d635bc698a316618a4f44b87f0c52756115b5142f41e4b310e6784a8cb92e558b705593a40856d4f17e5d85d8bf1664ecab8ab13a6a86a85995693a2228e17e48ca8850966ad8ad9565acaf9351964f42cccf1364ed05)
(br 102
(br 105
(k 6 21 0x5c48285bd37112564379a74ec5588a96e2762b92f12f19c9a8224b12f416297a5648c3148708755c23d3d0b151c55d0d)
(br 186
(k 8 30 0x418568b10fa254ab0b7164828da94225c5a85541f571095444475590a61ec1bc570955049292f26a6c89b93b0b14445e8b520a4d49792b292be8998c6282418288b126a2d482af215b4dcaa94113552429299b0a26a418cc88f5cd151e441421c978b792b4ec7922452c9d819a66284b487351c2c48c9333021423094608a1d53d1111371566c8ca2b24549a91d20ab08589370d9444c5099a825243f935149454aa89aa8e26a9e94f2b616a978958b128c2ac6507f414448c513711551d3b10c5845984ca6e222ac8aca3a4bc2c42c55b52c10d2b28e2226582c533132559020d94d4508a31024cca38c54343148ca8a292514aa94111e256af8a093d196224b314152c454a094b2f456d3712f5648286ca8e47467)
(k 8 28 0x5c53b2ce6accb87f2ae18c26e9d91d2f2444c996649c4452b0b34bc1cd4716f48c4948a93723a5ac4553b1155e42b88328e558aca1a26e2b609a58a225141dc8f10622a9583ba9253ca385848ca2a4949a9452922a49187b15a2045a8911061628e95f20a6583f85999648c3baae22a19c3c88a99656489020cab28a2cc2c8a34544c88910e5e89d9352844541bc8f16e55c5e88310e162568a1051a8ebc93d0626c4c084912a1424c8589372242ad491542de5853b1372c253cc797d30a5acbda0a5c4a295f28e2e2589230814bc4cd1d1274acc5044a2a4cc50a1a24e11c3b87b10e1963794f29616e318a101f20c2ac7f05b8bd5055b0ce2c25bcb3a5613e97897a1a0b149c5b94713e21d2336563)))
(br 72
(br 108
(k 7 24 0x990d64ac9195b0f62845f88711d10e1bcc29150b32fa21c4b8a14d42b9561665483e8a11565d8b71272b44184bc9598b2761fca38b72649b856ab62ec368cb11e0d44a9155040ea9aa1a1371d45f8b715a5048a9230b2434c28954cc4d44dd1d232434690c292a156434b392728e4dc5052b4d49d8979232664eca395b24e2829587b554474aa87723c2ad1914108f4ec9aa2a5e85f85dd412cc508b71374bc4d89f123434c513b13727d61)
(br 103
(k 7 25 0x1323b8b887726e1fcad83307a2768c92316e49cb313515c3589792710e2c69b9061023281e52f16c48d45065a6e20c970cb1bc4d56115b1025150508e88ea6e6595b1321964f90525e5585983a9962dc9b00ed3b2824cc1dc654dca284da0a156458a90ce48c69)
(k 8 26 0x15717a4742f4951064dc51d3b0ac8ee15c4644ed2f4dc4d48712f49c23c519190ca4ecc984197713e59a9e2ae9e83b93b2569988c89d2844748c8871064ac9789da821f49a93d132414d311d29e4582248f246a38ab9052fcbb0a58b30ee28c2f55b2665d90512e26d4905e8b34bc4394f27a27c4bc24ead96653ca3aee5144793302fd410ee5cc3e8a95dd2314714b0975bcbd0b9ade59d5147420c5f9aa1371aa9dac217a9583b93d0be4742f5232923782dcd52321aa978a913e5085088126c4dc23d4927a2845f89b2c226493a0a628918810f25249a99617a26e51cad95f4142f49d1411bcc284dd6f2ba9d84d8fa1735bcc59712fa4e4b39570ce8e96103b097474cb07d22c2b69b89d28a5849c979232654ae90d31e66cb396b2be51c6592f05997a4757d5444cc4cd77232266a488b2a220c4d97e26e9a8106978bf0694d4939492325ea5612b23a51c9a9392f44d53b35515)))
(br 157
(k 8 26 0xd90b1a2aa492d2aa51c8c9712665445dc5cc2b55b08e5fc9d2ae11912a204793561b41626793a4b42dc8b13525c5488f069232a38629a622aada6e28e828888549413149a94228e0b11cc5ba6e5a93626626e55ca08d326c4b55127a222ad9475842745a90e1490b525434d3719621cab8bd474a08aeab64b4364a3a4626a9e83e976a788a8b70b11961b4b893d0d62a43f84dccf2cc9693634c918a306590523a27c9b4cc26c4b8b751c25c8f17f15c438bd176558559373542ad2b)
(br 77
(br 149
(k 6 18 0x2cc4192e4b44c89f15b19c4552f18f58c518d31735444546c96e0b712e889511a64b46592726a9e8b58b74cc1b2b79610ba5f4868812b65145a99511112e4d53d36e2dd4111111e6289e91526666c87)
(br 134
(k 4 9 0x9926a274628cb1a64b4998b5)
(br 71
(k 5 13 0x1fc998b8a8e55c6992d0de2844c88720a18aad826662a6e1022a5490d327c21c5f1962ad11)
(br 153
(k 8 23 0xb55042ad150c606d4dc5d1372dc59c9b8bf16e5cca894f1d44dcc509d21cd385c51d4b44747707f27c0fa65a8a11d1964e8f607b444a10cf15a474b98d325a0969b94f17e284628a91a421c4e89ba221ec509b22e22aaac85fa824c82546d0ee5cc32d71346364a880fa8e2049294f28a2645095b27a5888e84393a284474b5956024a224e8872fe314408cf1525ac4f8b71152ac4c8b12b25057116769c33d475bc47429e889152d651577171222a085f97129e56cae88766c5dd390ab3641d4a108151d61)
(k 8 22 0x5bc2c45c455a22166408504b333ca2ab61b28e8b7a6a21c2cc49c4c8b710e22c4b8bf364630ab14c5044bccf34e5e45a94f0e64d48307309b93ab18ab5ac2742755b28a5bc09d2cd5b4bc4091d64c53c1b22752f296ad92d24e4d53d02a51156c658ad16a2c49e93523a51833d1d25e2c6558a126e4b4399452aea8826a6596109e514ad85314255d4b067a3a4189918a52496873102a381e4aa9410a22644596b16e889770e628c438d929251d1509ea5e524a396128a1cc4494f10e6982ac2d5712f62b6a496b2b22a5630cf18ad99930815cc9a89f23a34d05)))))
(k 8 27 0x14b0cb1470be574a7a6e554a08d34cc6297d047a66b79391595444dc43a920fa6a833d331664dc698831cc21ca8aae26e53c8c8832725252d17a14b23ca488724a4d45e8ab36413751c7d4551d1231230c547421a93a8e4f48722a0690954743c9512c666c2850516e51c918a3a9e3649690e9984a96223aa48a88bd21a5148a95b4942c455996123475350b0ae2b984e9a6106598aea6e5f8ad8530be28c4d51531e66c3c8bd25a4f45fa5616f292204a88d552d2f))))))
(br 134
(k 8 38 0x25e489390b30bb24605ba469594f27a23c4f9b227ac885e92e17f545251251ecb38938fe27a3489e92332d092c22a29c853c5fa12584b38cb27ac285982f49d14252c4685f0e232c9e9b22ed694d448c8913925e629370969251651224649c92531245cc526a5e93d16549c9b8cb5143649e9530928554d94d50927a9188121c19623c3b92d10a17c5b8bf0ba1a5091f414556c97a125644485fa2e32c9b9352326484d48b8b515a2ac4b8e61f48c86b1921a4b392f0ab32ccf09c96658c3e96119233c659234cc0bd48c9eae624a2d29689727a4dcb09592b65448ca9e4cc678cb51c10e6c93212e10a424cf0598cf4d49b94710256cd91354cc5a88918a4d832c3d99122e5b4b39533644793725656ca395d1594f49c92509797a4089e9125149999a1572cc4b8a15041412f44488717eb197325654c918751b25849c8d32ea22c4e87d10a5b4a88c945451c9189126a4f49994126e454d5)
(br 140
(br 142
(k 8 30 0x18a2aa55858a8a19a929790c194b59ca797b24a5cc8498b2aa1ac659491334ec2aca58504792222f49d86b10e5c53313732c4592e25abc8b39335445c4594baa6e5744a9792aa5256f0d92e262c518572e62662cd836cc5744cd450cb2ada309998a23ca89a62de266a29552a25243f8cb0d64ec4dd7358c5cca798b2765bd6b13b13b22e598953165cc4cd6b32a21ca3afabb89989dade2341b2478c512a494b58bf2962eea288325e4b899a8e29ebf9850d932d930cb25a3644392f28e3d8255112aa544a58599b22f4a488b1452929d88b94564c2ac59996196358c2906122254b895d28254435993306194a58831242b8a2a1221ccf0b31a6424a8859a7653cbb05996221cd5)
(br 106
(k 5 15 0x18a10a314b31061669795913b2ec5447b09751c8894126e4f499915)
(br 132
(k 6 19 0x971362ed172b227c438d328e0970bd2cd1724a53d4512b17a2544189b0b132c5f9452fa5acac97f2be2eca39561422f52f056d3b2c4c902cd17514cf)
(k 8 28 0x5496645cb888d0fa5648896916226645445d4502cd2b2c426625628a58966ad949504a389599216624859af62eeb8851469962558589456141d42dca28772c44dd412aa2d41f4ab1968a83a895a2a4f46c88512a314a482c4ab5c4455472dab485995b5653b26c3d85085891e514248bd14517a07910c36485079554444c508f1c445c6724a589662b62c45709511a2f46513b51c22299888aea4946c8b1a8e1947b0574bc27a2aa6c939133564a48652225145a96628c419472ac2cc6cb0e07b56c328ab11e51ca49a615626e9d9730ca2724783ea92276959272da17aa2a2a6685992f0865a49697609b0fe1c43391113e22c4a89735e5fccb32e5bc9b89b98a59cc19730d61962645e8b12a24b48896611113b28c9995d25e9b85f2ce3e89b8911920cc368432825c4659931174cc770ae0d6328a090621ccf))))
(br 149
(br 132
(br 145
(k 7 28 0x5fa2e0aa96258caf97d2f28b94f2964bc2ac4f8bb68c45c65a7221c4198b1452aead9611535b55122222e9680e64baa232cb29632964bcc596d2224b5970cb19c5b85889717a4d5250b10d52cc5d8bf16e25a418218b11464941cca7ab62ecbd1510c9594870b2a728898a142494ad9171510d256cdc98a32c28aad89510e2dd3b0c54448908b8b72769a925222584d9)
(br 180
(k 8 23 0xb710628d352a609d36445c558b28a889b45ca78b75bca992f24a588812cc2cc4d4a28cea763992f10e5e84f42cd4524ab28da16f4ed5b01cc9d25cc92fa25e6289eac2017cb36443d9792ae53ca5aa220c2c52f0d2584b692d3545942de9a95b3651109d88324e52cb0a2e3542f96b2a657c5589511e27ca792f0ae1a45b8872ec14232cc88831765ac9794f2a6274a48790ca5456513b2224bc658cd2f44a888aaa16e2c4811113645952517d35489)
(k 8 25 0x2ce55c9396122e58c4454b1564946cc5da8a4bc525510bb1ec2c288a7a3640674448311e136b392527a544a2aa61aa18f4f47314614945cbd0be1635bcd917d2924f4af89b2de355870d549c49d5329e17643a76166222439a61b345c938a32a64bc6989d92f13b22e4bcd394f2a625eb394913e4b854c976ac45d9711749c2f56f12517ab883656f2fa5148ba6a1065b8a4902598558bf15c444d513b1b356cbb0d32766244d85f0da5c44b90ec98979572ce45cc9)))
(br 102
(k 8 26 0x16f2f21b2ad96d2924ec4c8364a993758d3d12e26a315750939564097d28aa089289aa925e859535246b08504d91663145d49706c9669a8b1a928886c88922e48ca293d29628c3993529e4ed390b31634f4888bd26a524d30cda8234caa94526a52454925272998445530c5264b892701fc995249f352674c88a497a6545246595b2ae4ec5e9375945888905ea926c92325e4f4928699572a69c9551795f42c65253558417a699490ca25d451395b515)
(k 8 33 0x13344406908a8a9690812cc1a5a91611ac1a4bb08315c4f859a8257d1111a2f4c0a92136ae8a09b2244524bc9670a4aa659a6a2929b8889aa22ea288aa4a22e5a53d1174b421ca989126a4cca0a7216645c8a85f97a3246a87d122368599411570b756ccf9bf31e13cd3837292504939af07e4bcc381622de178e62dc2585335631451ab68b8ad92722e34c1b86301c56c4313e22e12e5bcb11523645f05bac623c05cb11b21669389f08f25c6b09d11c4d43249d1022c41425544793545d5116627c2c42383711725c9789f4446cc4b98b2d66bcc995308e49d4115b12e6c8fe1665144455505ba225bca289f454c588aafa594a483998a4d53726c0c64549b0da1365684d96e17c4b89117a43859b061665da760ada7669c438d331a4d9392be0971666293a5e4cb9831764cc4886ca6a5449294553c3d923)))
(br 132
(k 7 21 0xa2842831a5a2dc2746297a284bf1472acbd8a3aa6918d908f4149e8514acab64145d87f151474a49671b24f4b317333c48ccb13d33433c4f4c5162274a293926c4142fd4749c1660ea588631a651c358a126c418bd1562fc62a5e24611e49c54d4f0d65985599e32d35)
(br 168
(k 5 13 0x5faa65857728a55c399af2462f410ea2a9e2ee65917)
(k 8 32 0x15b5044f8ad1621acb312e2a626e2c4a494b24e1ac4aab615a65ab253c4dd1d1534d432d47141584d906711225ca4a7a156165284810c620c4dccb16e2b42b86b10e2244a88d14625cb89471542ca4dd0529e2a45888723a45cc505e9b2474468ab0fe2b6589371525c5330674e456c45cb334ccd0b11965248e96927a3254513a23a13527a45cb36ac52dbf0d64dccb86c8829665253314b29e65d6909732c2c2a08ab2fa4dc504890f61a4469450ea4cc648828b15644e93956c9b1760cb504a486c8ac9665c4b4aa623a3485649b4ccc184da7a136a284dab60cb26e4e857156204a292d11645c5e9413064f4ada7267826eb18972e620cb69752fa274b08c945d150bd0b132ca595d2ae2b69c85ea2a3149988716165c9a9a71395ccbf83c8e6282a789988f54c53cd31631662b6698a11925cd451162749697d0ee9184b92305590e998a10f628259859a7a292ad86c95b12e5888e976454bf))))))))
(br 138
(br 152
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 139
(br 134
(k 6 22 0x9c824cab1662446984c95a1375447533428266a6628ea68504aa9652e255d4548c2aeb399217a29a325454ac505610d3214244a88a09325f8830cf19a658286335395156d0bf3646a927)
(br 149
(br 175
(k 5 16 0x7b08f2c4cd01e49296266ada1a41acd302d5f4c492f1922fc4189d02297eb08d5)
(br 147
(k 2 3 0xab52555)
(br 176
(k 5 16 0x63ca497129a224b289137255c3c8b50bfa92b997d11d5546c911)
(br 95
(k 5 21 0x9e9922f4be963544ce9352ae246ca8a8a6e21c2bc9b12332cb28b2a922726c8612fea2973)
(br 142
(k 6 18 0x9bb0254443a925146a8519562c426c3588f156c38a497a0a311eaa9373243257d2ae2fa65869ae217a6c995)
(k 8 29 0x32ca389d0d65c4b3aa2192589350b1302a68bc97a2d23d85e9aa24a288a68ca594ab8b2a921712c463d2f2ae4e5551493640d22746aa22192a284b98a52459d431691374f45b49ba465f4628bd32252462462947514aa8918bd2e68887f1460e65d85523c15e4b9661122d411ea89351a4a48ae11127a2cc9b8a3136578579921fc991b20b50af3256d2fe32c9287f292555390ad16d524918bb0ca364ca9812e22de9c857aaab285a85b46915a09b1465891216228c3c965264a495e3647d09b91e59cb194318a5545987f0ae5c448d391b2488318a19462b659a5e0b32bc1a54917a2de8885717669a7609d1a61aa4d9812aab4869aca48c4187b21c4ec2ccb2a8a29a9b8cb16a58c3284dc3497132a5893d3364cc518b50fe5f4ab1914d44e5791233642daa698b2fa1a49a9392ae8884da5e01a9364dc3f8a31665893509a1a42cc928991465e89ba225e44a9a626e34c348ad524cd))))))
(k 7 24 0x1412c65a40ab93634cba8a2ac6554c9302a08b328e0cb28e58a7216623cbb06928a5ea761562ecd90c95244dd5115b093324bf04d84497e254628d30f6a288121c06932419258d3713a5783490e524a2a7628a6c858ada26e9095150c4dc11ea08d313725c6583cada272b888916a5894912a2f45044b14115aa2859334136558a1ac62cc5f95f49c56d61)))
(k 1 0 0x0))))
(br 139
(br 134
(br 132
(k 8 32 0x28ea188f2f410210223448a86918d32ec4d5890bb5dc50d6d0f62329785da5a25e50c96ae64e43656704897a28c2681c8432d21d42f41c989134408af2861b228976176479552e20f61d93908351c368c592e2464486ca5e9584648310a4b45797725e10a468bb2fc20c1ec69a6a9e848d2b12e1f4368890ab2fc69046a4613456c973242fc1122cd2b2c61664997a17a2cca315e1f46693d25a29a5085991e2f8245350d9274710c926c48c6499604e8ab126ad96110249c448712da1ec8c92f15e5993927a51cb38c915b32ccf056d2d28a12328c6919249c6797a2ccca9892e225e49c968695646685f0cf4e43889b27a628398691362ac488c91122bcd5)
(br 102
(k 6 22 0x28a13915a52c97075224d28b2b222442cc790f66c9250ca554a085e9422725a8d314115a365190ac9329e8448d324e21c4d92b14251c6c91916e1743487514662858d2b12e51511)
(k 8 23 0xc919e59c17a9985daa225ca68cf0a132456899a8e2aa56ca88b2a46a092505da22968a094d4e53709c8cf15c9aa861252b6b497126a25c6494709a4e45189b4ac4cd2f0b2a221323d92f4f426c5f8be1334e49192b10a164489472a25948c826cc90b228442919256a09960b24b45683a9025c49a91115619448888a3213a509b21322243e8910ee5c44289b1462dc6594114733c2f4c927a444508d214307528a2dc50a9a2864c9b2142119364912cc32d351233248886c843a229982bc21cd94644445714717c928cb0d25858b059a321265f8b51921b44e92d22262888ace2fe244495431925548902b88c91aa694524a4b49e9354ac4cc3151926c444464af24a32c6c92333c2cc6788915550d390bf16648c4d91135527)))
(br 140
(br 106
(k 8 26 0x4b42d29593f0b62acb39650ee52c9b9632669d84d877192a687b24612e4fc28a9599d2b66249093f2824e4aaa4603551d4322228c4dd1d11d4ccaf13923a51cc19232fc1ec8e9230ee33823c23d234ac1ec1a9364b4b18959461dc51c9197e8483e89b1322a4519112cc424578712ce2564b55b0ee1369fa4e14629a8e87f17a49c3b91116605f27ea3a762c8378a2823caf15208655a122729b857a4e9187f0bf1ec48d8314612358c831234cc24e5f8832cc2fc3d90e059ac6a6a3a5d85149f95e26e919812925cc5994b14719248d3b10e24e3f8834f4142a1895875106ad84197e286318ad8be17e9989fa4e29a5d84182923a5984b55b2864ec938d214726d3715117e2cc4b89548cc5)
(br 155
(br 102
(k 8 21 0x9c89c98d11a2f43a9112c4276564b12224b849afe61425d470c52a25154d1050ad2c49e91129a5153f05992632c9c88d17a51ca693d2444eca28d317a60cb79632fa4942c5413025249c9bd2666bd2b0b32ee3149593b29232c5e54d4742b4a3ad218528a564504ad2225889148c16328c369672b651c3991e0ad0e64795e4acb489593b53416d245051452c43e8c510a2845193d0852b4b311d272978479050fa314958af2d24f4690b125625c8e9960fa2444296e27658c4fca30fa2dc8d03e962918a2963444d9)
(br 98
(k 6 18 0x4b4c396b17629a13696a760ca2c4d32be5d4a885044789b4745e8992a2b18968d22665e53f0b19221666c87d28e4b4a586927e284a88cf2ea4089da5627aad8958ad25a36923)
(br 80
(k 6 23 0x5f45045887915a368b492e162288958552722b45f039a76254690ad4ccc084a9b20ea0da5d8fa17eb192f10620a364a28b517a52c9993d1064e4b30bb244468bfaee24c3d93f)
(k 8 29 0xa384b8730ee1f46581dc732460ca1dd4333c2b45709b2453b0c94cc50d791434e432d2b0f60f6254bb0b10b12acbf10616219e6489d8c92bc2bd2b0b12ec9c85d8da52c419331221ec8f01f4479365e49699e25c3d9260971dc3e96d14624c5d8cf0da32c569b22869f85d85d8a28ae9d93d27e52c9c93316a1844eccf11a35652c9316259856c48d8b0d91761e45a96650c50c9c9332f2a8858a7e57ac61b22c63645b89517707d15a6ca8a524a692216e364b114512239824cb311e25c5b9361451cc488f61662453b0b1a662b4218a913624c5a95912a524a693b2bc0624da8e1472b25e4c19630f64cc7d1225d81f44889b11e2ccbf8b1306b28b512a494a08c294356450d47292286c38505331e441896ae625ab698b1334e423c60cac9255d4306a28b54b54b0baaca2443c8b51066cc9296d2725cccc896a8e534c59491cc4ccb9a7e678598d34ad1d))))
(br 85
(br 190
(k 7 23 0x23a09713665997093122598474cc244658598998aca7e659262dc648bd24a1686f0cd0ad996494969b21b25e8c909b51c8f1395a42869995e15ea68a2a461b22aa13917154491474cb2b64b45b82f9332bccb84711e3249199e17a28c6992d2c6324504b359c11a5989b24a21c648cf1fc4182f4d92fc5d891a561963346792b19241509)
(br 197
(k 8 23 0x1cc4d8be2043e83a96625c2cc2cc911432b649ca293f2964d84708d424cf1a658c2b633ccb48c51c2f9231021d44893b0b164c58d091421f4698b75fc4385984f4b32c4a38fe1664246788715e19e8e8568cf24cb191e13632c474b516e4448306796623c12d1d59c2aaa2a5625650c1d57514d51450d852922de8289194351c2cd6712d24ead8ada4a2462453d11d24a568a094520c424504b68a6a561943893925a2b49296715e5e8cf196b285094308f24cb18b717a439b224605a1d44a9452443c84a95e12a588598fa5f850c5f8861544893b14b23c9698d1a6424bb)
(br 142
(k 7 25 0x15e3645e8952aa5ac998b128234cb187f13b5bc5bd4d065966958679062864d8aa94361423c5dccf24c1549586599e20c929ab2721e4848d324e58d7f1332fc50c4cd514fc1c458d4b0913642c4cd1064ac5789b146254bfae628a28aa6a8e2564ccbb)
(k 8 24 0x6b10948c254a31a658c3e85b4752cc5a90517f55414d2bcb11a658d470414b33643e8a328e21c7f12b15125c659361053649313b27e56d5915b109554488b520a9e84d8b317a5044a9551554140ea669625942b665afe1969192b4cc2d4332614b1334a3ace256418a381d4cd1929587f1232444993f0cd21c4247d1062c64d8958d9296424b30c95543345650950c4b484a7a17f4fd270b10ad0912feb199a49ca39390ce3243352b4cc48c549332fc17e918911924cc9c81f44a99524e65cb14ac1b4930698be50c999051324446487d25caf0349111461bc969652c4408368af23c3e8870671fc5f89ea4e32448949106b3a8a0914ec26c5685992250c50d7f5142bd7128e212418569922d4cf0589332a234c84a8a0ada12a28588bd4ac50caf48cbb))))
(br 142
(k 7 26 0xea33cbc94d2b25544d9b518a166a497728e4fc4a97f065aaa56432d4b25a34ca487b1662a26c8831332fc9c8a895910649c6c92d2d6bc8bf94958c5d98b13b13950c6848325a58c5d8d314b4cc1f4bf0f6b2823d435345fc732de276a3832c929666fc5686b2de4cc4d8950da2125d851a8e958594a8a864cc96892a762ca9598aa28c29632b25444ec3152b2f66159328e4fc4e5b30972bc3145892d5341bc9b2fe25573)
(br 162
(br 98
(k 5 12 0x849410974ac9c84708492e598bf0c91f426c8492b1a41a4a19411629185899a2563347b)
(br 57
(k 7 22 0x15156ca698b19259c5f8550ce33c9682c5331262b4c59272bc59899ac62b69d8534c94244cd3909720c6981623aab633c84a460b11425f88d19e34c4197f2762442fd092ec17a508d9058aca4b85e92a336668ad0af5042f4990cd1324682cc5f9623347d0af29abe85790e282488c916326c5d5270bf4cd2b)
(k 8 21 0x4ac17c848419769185da4e246a397b0569626587f0cb24c2cd671474e41f44709197643848caf1969985889716e1ec5793612e50c12a4b87d2c44e4b32c6133272588ad2342349314b4141b4c909120c2c43e89510925c4986d1065f82cd091fc0fa599760c20972bc8485797e50c599622763e9812221962bd6514717e5453d2ee1769989110e9182349719a2bc3f9364786588f15a196578488af2cc2cc830b31f4cf051ccb33c4783e97620c958a69432ee24c6593928e84893893a4625c8705da1225ca38fe1a666866850a821632cd05165234414cb0cd444439b229a4443d8ad06d1665d8cd18465)))
(k 7 19 0x2c4cd136598aaab60b31964ba660cea385e92215b334d91734b4364af0b1136314a393910e2bc99a562664e4c2865a12af80f8958de0792cca6a7251c998af12ab18364b319a166588c512a5fc244cb16c5546289515e5fca393310e24451a461362cc4899e109284498a3266534bf9052ec28483))))))
(br 149
(br 145
(br 132
(k 8 22 0x594176545652c417d3b514c58831650f62c4aa99f2e64ecc50a295e6544489d122234418bd145314d50e215e1955143d8a31065d92a32c56ca39394b4234b68832fe644c596125a56c62ae225a204a88a12c2286468ceae26c8c486455b3566ccb49953025c58733e64c65c56d6f52c162306b99712c62746caa29d8578bb4e4544adabe2aa2fc2c89110e58c41aae1b2658adafe50d350108516444e96128e5b4aa92d0ada8a21cc51912249c97110217c65afa0fa2dead9692aa334cf87315e4ed11)
(k 8 29 0x28a2b60be6c96d13a224aa8bb29a50c56cb2a4ab48568966bc58c92a6e57c5a5571516ac4dc4dd654e423ca316528a2c6514d93265c4a197f33257cab94b3165f4cd1351b262d970555635442bc544bb1b29d8b693a08f05792e9a86f142a898b1374e4b689d0353244495517634c46a8a20ccb97f5bc0bf2bcab88311e224ed9c75145d96109652cc59430d94ed470b08bf1062b4509b25e44c88916a324aa8d511a5b4a39220b10b4939112b7b12a89792aa62cb694d0ceaa23549a94d2f262d8728657ca389d9b22b4b28bf1513340a14ecceaa25e4aa9972fe50ca3a8252d3d0d927a595111450b323cc508f07b2746290e0e20a111e594c78d9102588be0f2659110d92fc2ec534a2a7a57cb18d92f29b94714626a6698b18a52c7d))
(br 166
(k 8 23 0x545451454b449d391b228a296999732be4888e98a28ad383653962c4cd55133524515371335f42cea09572fa5a4b992d4ec474bc8a128657caa96d2fa59cb896916225aa293b296a385451d15151caa9650b9a3aa0ac21514ec5146c97516a5795556c4dc2c45251d24e968fa24e0d54b4b08912fe58ca19572960b15449b5153501ad4149c5055f29625cb98d911e34c6ad5126e4e53d0410b2a4e3e98b1b21ec9b93d44418aa28a58af444aa87f1121554dd3919727a50c4b91d62ca389ba922762acb51375f4cd)
(br 180
(k 8 28 0x26c5b5731922147329628a698a328616d1cca097f2864dcb0a8e1744b4b51096044247d1962249298b24e0a29aa5953b2120e625c578ad1aa5c4928950a11f4658b5152584b107d0675946a912196594871351aa938691275043426a89ba4a544d68b50fa21ca487528ab6a7a212515630bf2123d8a881488912a3244b48129684844b3e06b2242e8710ca264969350a2354a48950d2a085788207112a358c91f40dc424b316a3d8a29270d34249690e2ca5686998314649c9d9371924d4968b5282a389e8da5d89d89a94534c26d370352844f46d0ba1ec658b513d224cd0cd24e5cc59a7224e15e59a2219a02bc8f1cd3b2ae5149704128a2826695f2ae58c504b10790ce559112c25984b91a1422c5092862a216684a961562c259a4e1422bc7b13728255cd594b2da2ec2f911044a122643aac615e9397e08d4b4830bf1f4d9)
(br 156
(k 1 0 0x0)
(k 8 31 0xab4d4d90d95845093b27a0bf12e4ea5a2d43e8d311d2825d85793d3542ed7d1620a1364588d52865f4a8a12212888a09113145049a925152524be9112ae2844f5093343144b4d924a4f4245611ab62c888bb0bb424424d552c14633416226c5a9652aab98890864ba7655ca593307f19a4cd452f21625bd710c958c25a9da2215ea48504cd17e2d47b08909a962325512923e84492221c28c28c3394b28a5896311284825a5549ba7659cc18e62fc219572c652c5cc7b0a310e6584b86611228c532664e8a29330a628cbb13349c4cc4ec8f3144f42c432c9d27a84937084a5a9d8bd0bb0992bd11096a12628584bb18a938424bf28a488a4abe1623145f9932f2524a58bb50413a9e96a162424cd14126e2643e9112c22bc11457a5a1ec2f4bf2be1629389ba5e6c88893728a4b5332cc2ec3a86911e314558871024bca385d92d354224d913625ca889909112e24e628bb24a554bd16a3249b94120d5b)))))
(br 102
(k 7 26 0xab14b4dcb38cb1362dc439211022a4a484086141aaa2589711872864fc939672a255c5094b4f49aa7212e26c4a8b52964489c87a15a258a28fe66426e514359392826ca3a15aaa823d2329226e4499307a12c3f8932ce475471432462c4598771364f53b0b10b48b74dc659472420b162d5912a21c4089b2b45e95511a1b2548a3a920cecc8a387a1fc4484b2e2ad85446c88ea722b6a3a6e628a8858a8e554ad9990fe5c49a9051b247459)
(k 8 22 0x32432ca3956679362c45d8a0a7a16919ea18b31769385f53f364594558b32fc11e276a59692f649c9b17e58c6cac219e1664788717e2f819e558d9504a48b097e34832d49514314276b088917d13b31441992282a287b28e2c6c58670ea4d8bb1593655b02c49d5cc9e8d30cb2c61d4ab1064744ecb317e2ec49cd91cc918b08b395556c3a85953b4e4a4819e6593f4ecbe89da8e24c4d9670cf58c69b1606b2aa648592e2284478d91234e414665a8e34c5ea8a0892acbb0cf17a414b315b145524bf0a099e3651d2bc52c6c93f0e648cb493d2b64b419e9d93933e2765d8d327a2c66c92d27e52ca1a8a9b8348398b34dc5593d1061666984ecb12964fc6294950caa83248f1761ec678bf1664e4aa95e21d21058c5f9232865792d2d22cc25e57caf564325671234dc4697f28e5c54518a52d51)))))
(br 103
(br 136
(k 8 24 0x16f09d4749a96527a1311914dca295e2da649054cc2c657b265cc32cada5a48426e4a88b11e21c34a46071324850989352bc908ab0fa5949693228a2143242993a1f4b986326e9784bcc920c4bc475232664e44d83b09212a409610b39212ba4d4b294525a8e88713222cc69492b64f4248852725490d2dc26227c4dc8326659c338ad902102b292323a4e84c96e414b31350974dc999230b2a6e564a4ac229e564a4af21494dcb495932e1fc2f8b710e55c418794c44289b88316e55c918850d23256303c9060d25592a1565958d09f072aa820d6356c13a64a7a1692744b8ea034a924f9592045bc9b8ab4e4b5)
(br 142
(br 155
(k 7 17 0x19625aa48b32ae122578a4a76042a98a396236650c3b12f4842542cd452ba414a98cb162484890af27632c9a95325a2a89d89da8e484750c4a424e45ec9327615296849a9650c2b43995d0aa4b5451611a4274a2a92292b1aca0b32bc9d9452c260c4e95326a32d2312328a58cae9212a613aa493550414cba84f92a1968287916a15e9c8b395d5144e45854559455c57a4213a498909454b533)
(k 8 27 0x4c4b79a32a2abae22aca98abace0fa969912fe2661122aa3a8c955cbb8aa956156c3a7614f32caaa8a28aa5826d3351c13aa78b331654c470ce28a0a66590e12632c8f024ccb4eccd95328e644b790912a5dc32d7908e15a47857b4e65c64d6709a398a786717c4184a8459962ac968359522c6338a892e2d45445595e2aa51c549791923281a47725a3985790e1562bc598cb4cd2309515e6445985f2ca12d274830e228625cab28e9785cc9d11632411697aa650c828951572d45494b12f25cc18d5a8e29e4988f2c621c39a920891491a45695612aa78750b61dcb7))
(k 8 38 0x54c3288d414c693d2f225cb488f29a2646346486711e4fd4106592e19cb193f11a20d230fe22c3c82b9121f44a89115127448cab055a4223ca90990b252c3389f1224fcbb8a92cc13e58d371521249e9731025a8aa842a429784dd0d0af48c978b54b44dc97ace2b219286a8e153122274a088d48c2bc8913e2cc21a6494b28e5dcb393f13e2449b8f22a5610578cb10525d232ee534aa93d29615a998a992612aa382d5234b49f88293e1ec48d4125e988a38569374b43f8af11203a90a0b256cad0fe868a8a8a204448ab554458a9121244b18952dc4d44b52f2c24fc234872aa59c5b9652964f4a3a120b7192828a596a63497a9225a9d82a5232c455539)))
(br 145
(k 7 33 0x1668694326a19c544972622b43893a4fc4453710d224548b52d24b49593930e49c26547106254ac92114704a82bc272a41f93b25e51c438bd2a2166c48c955413abca6a0ca96a660588f2bc8a912e20cb50275374cd39474554274750e256ccc92734a54d0932a23ac284dcc9106264b484f26249c569af2da4ac489850aa5442c86906f4e4444890cb254a394126a56490a7a2665b905)
(br 88
(k 6 28 0x9c897956614a68b70ab4dc3488f1352aa2d42249351c4a86595229a84a3a5a453c2c95f2ce50ccc8892c22a4a992f16e5049b9330b728e9892b132624ac9694ec2d52d27e1664fd270954f45695b)
(k 8 29 0x26e5984bc971421394bcb52c64aca689c93b4c44ec6b112256648cb4444bc9da4e1325689aa822540bfa6e17c4a95b2d4ab8bf17a43455887444648ad2aa5042ac4146489b0be2f4598ab2ee9b864a1a1929d864a6a1329ca422c255c9b89b9922049ca3a0f25349a8492560ad25c5a89b96612438a3a256a4898a1a26e4fc3f97115a4ec9a88e8ee55ca89493241dd5b05995255c4385515e2145e8b521a4ad2d059a5e4dca89312b621c9689795a4c89895714556c958ad2c25553927427c2cc1d42f97a21cab86692a2fc24c7106732c1244e9528e8a0a1a58c53c8e87521a0a4388a13244452b13b59c97912066912a28752ba69ccd89510a2d4aa98f2be1669d8a926a4bc4c93927a414ac94926221a90a4e2dd3310d0a90bd224428591422446685a8ea23a3f85aa9a4d45693917e2646488ea4e4ec2250511d4acac94925e998b730a4fd47))))))))))),
(br 88
(br 98
(br 100
(br 131
(k 8 31 0x54c8124e19c8991926e4d86b0a989b9269d889244388850da08126d2115a2b6548a111d28c2829d94a0fe2b89ba2e29a1fc9e8fa0be54cc307f1ec0a2a991727a51c5294f14657c938c342c9180da9d8532421fc8191d3164089ba465f4518a114a5384ed372fa54c2192d1031fc204a90a228c5293e3262161fc276b892651d6309354c42826c932a4358ad09353c5088793e23a29839abe28c2241223b9265288e8ae27653887a061229184995f0ee0b44883327a45c9592728e2940f87321e28424ca30ae53c918918be61a5209324243c91a522563b9172964643f8a726eb782762a8248a330ccfa5215ca091723a2a4918a70da52d09)
(br 137
(k 8 26 0x55c488ad0b2284448852ce2326187d0a903a94e1225cd172821487122a1ec44826d170ce1f4a89412042a48b0a508c49848c9988b0f645444922358c308494545c8508894ebe91e10955c88840a2e2b8338e62aea98858732469388c89b13e65c2394f11929c968a10b21b445840a4e9083d8890372444d88aa6633c11419c9b07c26c430919224283e8571b40fa9086d2664ec4894a13e8182944288124c2286d19e0dc2389091e39a6e0e61124788105714c818f2136144a690310233c9195715211c2f91718629cb5)
(k 8 26 0x45a2e52a524fca094f26640c858891021ec11e6187b1711dc8585490a22440a46186a98858e629c48d370c349c57442a2a1122c2644a8937161225291292042954147426ea0a7609bb068b90b48448ca594330e5dca98a12424ec9f9af2da29c9387b4242524849c8812c25155723a28c1e51510f2243d8a70da04f08f18d172ce10c2a8890b64843d87914e1b4a511515743c7327e23a4eca7a8e2bea988591749c45c9491d24e9ba5608f09d91e62c33d3726c2049305d29ab78a1a528b83912735223ca794523a3989da2a22e52caf96312253ca186f0fe4cc938770e66188ba561b43d84888140c2b84782789125660c9da524546786d11258ca796f0f64dc8e87f13e9184d94e27e0ea918470ce1fc3b96b2c615ca5965286474a792b0da1ecbe92742519)))
(br 90
(br 99
(k 6 20 0x4ecb4926464938692a61268390306692124c204732228984a4931649183390a0fa4a88e8fe045d1919c930a254c8192312a1fd4725617c25875)
(k 8 35 0x24c6684081cd770e24b498a264949092706a2ee3d93325651c0d8512be41c3a88394e1da4ec7728640c4ed172469b8cf14605042890f0d21649344c1653b0ea4ac4853319e40c858e659c5184d88e45c3b8de06629c3184325a11c2d86f24a224918a10e643c3c8cd17c44c41c9092d2964cc9395f2222424882f93b44c930514ac1bca328e0be1dc7524633d530731021e45496311924e988cf0ea41c509432064ac28c772461ec9689514e444570b0867204c308121e3f807341d3b14754c56ccd24c29863024a0e54cc30734cca5943037a0e4cd0b11920e818614878851122a4508cf41d2703aa0e538214931223f89ba4245c24c54c6190f41c17ccd19e2243a90320424440a4626e20e8787f1862148c94322e48d2b08910730c8b8498fa50c3f9530ea48c8192b15c2426692d07e0a49295d0622148b9271860ea3c93108a26e4d8a928d29))
(br 80
(br 99
(k 8 27 0x41c898332be45ca582c94a2049b82b68782f24a49c56d074ec1654d10724661529286226aa91110925246423a2e4585290713c45c1791e02b91330645931102144b78710da5291105e87a1bd091131a4858be13d44c750288ea958850498e651804142c9d937062399392464781b05e15c1a84324e17c3687910a258958fe1261fc4594e2724c54701bd094ec295290a21d43584b0fe0dc8188527c51c5688ca82089a76a893e112b2812845a2e948838ad12c112899022de4a53121229e888898a742c20e4f94322e28c85a5613e4781fd3b24c534949170e642c899110f223d0309d9232ca44c6d05f23c5049192911e4f84f9024442243c88113e9585943ccd)
(k 8 25 0x4b507204379272261ec498238989024d91110b21e1389c86e0370fc5ea6e1863351702d8fe1e883817a61a761bc335170f61fc81056a2e24c3d8bd4dc5703f93625845d1922647883887a9a45ca51174241fc5189b99a4448584da8e2269384798611e8b8a54ac23c4094e14526221e8491e1b42c89521641c938812a64dc8991114e2947513b1192162249b08c88915ccd0761842248f0ea14415c852124f88185189b93624c96a0e26e51c20493286928a68a6a1eae848d072f4b689192d2864cc81a7219a909110ad11933487a2e2620c4751072428488389b296464a794318620e3791726e1ec4fa562be20e614a293d43cae96726e5b4a988910f424a594326648c20e87a5648488a7621e3350b0668d253845c9b9362426690949c2248789b0ba27c3495d08b2043992d09322e43d370b64f4479432621c43a92b29529))
(br 169
(k 1 0 0x0)
(br 144
(k 6 17 0x4891e0c32264897128e8b826c61a2ec584dd1353c5650709122641d271136a406230d172061d8aa88f3424b42b89b28e4e5312124ac63873)
(br 135
(br 60
(k 8 27 0x49a765ecb38cf15a40ca6947131294858850fe20e6189b266244b7826d314ac59915083a5648ca58b1a8e0ce6184088e206136376b1a5662d6710753c0ce3f8bd494968239522ce9383e9851524585287715c42884881a0e4aca305490928cc7001a9d9412f24950719a42c9994b5c484926948258a905126c4084997a0ee4881b9660ae2f83385730c2f5770b34ec8f08f2528b866895a765949689594a5cc59933206316a389d99e2f4a697714753c9393930e0e4369174dc08e0e6939074a41d8b199a5dc5954f29a0e4368c733a5cc9690925609320423c98ae220e2a84715211e669371710e4266bd8a349c4dd2b08f45c26c6d25a2ee8485e96524e60c8b92b29a41c518ad28e6383483693642496b0e9d85e4cd0b24ac3f88115a23c57057094a8e4088f22e0e49594d22a424c311726e15c678a326657c9296525a4e4a68390da31cbb94f40d1908f14a2a44889b14d4dc6795f24e4cd13)
(k 8 32 0xfe245292460c42a93912322c1cd5b0c340c48c7d2aa186bd94b25a838205314742057722661c25222d3b11d44c429454dc5dc8f05c5291165d4969574c45bd0759c24c5187d1dc30c30ca88a2136a09392aa4b43b9134944c44995b2965049598e13719c41c43129504998aba3a23a8993930e668a0861a56858252a2ae22566397b2ba23c5a56712333c96831d4142c41d650510734b5790c70c74ad550c705ea8a94a4a2625042f98720e33c3697712a31d3d14120e574b99652aa4f4bb93b09f55c598935bc54495847aae33cb3a2620e2763ba962aa4951d42442517061ace1cc4d8c726e88828c4ec98926454cd12a4743f88b122276425131372cc26e9d9072a24b44a9090865c4678b30fe28c73117212a2812ccd0e61b46792d0fe57c89a061522452b07307722e2cc2192d226bba6620e17c8103392245d1111307324c9990922e204458cf0fe4ac9b18330d19))
(k 8 34 0x9b844d3711628cc394b0ee56cb095f2e230ca7861a8e22e6694111326e9d88b92609144ca703ba06b184889c93328251d6f55426217c9129e4ecb889314e948a923c4dd2713741c13c3f86f0ae11c5397d1274dcb785f11e40c25833c9144c428a920420e4887f20629c899372de1d4548a31123345912708f44cbe94f2624a453a560d222c499131cc1225396122e2144a4a32b441c399170da22eb89552ee4e4a78c393702345d3b11749c9588ba264d85691320623c2592b1466386395f28262c4488b1361cc83863a2e49d09)))))))
(br 118
(k 8 28 0x2421228c860d1d2724c41683b14d27c2bc50a321424989b1229b850888902248668c311a49c9d84913695850841ca12055313a12615e2449514a4f40cd15c93224a392b0e21fc45ca31422224d96a12536488a8a1691b24444c51d0ad60c41d5f17a45c5093a4842597e27a36423426e3c8a123a668a39861a43788b93622a48848ab28c891a622324f91e2a623d0905e8b50de48943146274468850fe0d649ca2a7a1121a955166494268a195a1c4508a588489b41c8891523a3e883a6e24626cbf09123c0fa1ac9113e5782123f88f2b61ac3692226c37093a122bc5707d11cab)
(br 112
(br 146
(k 8 23 0x2722a5374749d885a4608d23d470af59c1dd5f27e0e683841c732fc1d47913709b87541c732844dd2109b95315c5792d2421ecaf96727e4f827260c49aa6ab93313e48c9fa261424750907708e15c4f89b92641c678b1a6644c85a1e14760c0f69a85918560d070fe20eb685697a21ea08af23a1125490b4a456c9489aa8e2469b8c3a3a2523f8bf2425c44a89495a5389e93349c0a315c4f90719e26e99a1e61ca193b10f49c22494a3a19e5792d27e20e43c93a1211a42447042a3a53828cad21291883a4208d3353917d254ab)
(br 152
(k 7 21 0x5d51d13751c2b52911d50422d2d054a3aaa85793f42c2062d94e2529389b92941c23c45a260ea2f4790cd12423a4a90f2ac5549d02f52943c20e4dcaeaea9195328242c899420fa9086c8d5aa2584a993b19e14f43c9da525cc81835a4655c538a8aaa2aea39210348ea15457859474ada6a25230a55d0312a54cb693908e5849e847a2621e3990b11315e53842d2949c27d210a112922c54a0e1465684f93a2fca5)
(k 8 22 0x13947448c39839a260aa8e88e95e15a96a6e23a5f88e8428e65b4529712122a49c89693e9082b8998e62bc3f87508508b474818af0fe2d89d96323a67c878af1bd2902d92a51c8182a47d484b088d06f1d49692923a1648791e2743c823447447555214968a31354f44e95a26a8488f0a92124fc478610da4f43488e9092441093915e2749512912743c8e87f11e424b6aca23a41c9090f40c11e598a326640c8e8ad21e5844293e5582943a839a6a4e4a994327ab093f166252838a708f5c44a50317a07f26a61445849156b08a548c21e48ca52162f44688f00a1a43f90309a2c885ada26e1fc4293511242c9192744c4e509109254a1)))
(br 108
(br 140
(br 86
(k 6 15 0xf25992210a1d4a29552265c4cd19e0b28a83985c52923a6694541c44c63927262474a28690ee918b891a0da44ca091528a5c49b08508b44c4893f1922ac8b92528a2353b0599711cc95)
(k 8 28 0x5040dc9385095e1ec8989326e58c8a92a53c23cc32fa4c44d85593710945c2b87f10a22e3792306f30c57850a2614453a761132464a96f2aa4c48a97d2fc26e508f222e648898c328a1a5650ab0a68a695e50c23cc945c2b9371564546797d1365954521e2443891a18618691a061171024a88b0fe28c2624a8e65149f846a2648c0ae4a8ab40c3c84a95e0c945cc32ca888554478cf0da2ca3a11544cc713b04f306244999390f64acb782ca2a1dd0f24640c2856126e29a3a823c7531651c9e89118e4e517282282928a6a8a1171d51114513445c4514129a0da8eaba0e25499a0e249c5b4ce83c8ea1343493d156494ae8853352906688522a63842a6e11a2054524a28a3a81cc8793728e27d3b0d230c4883b2542848b9235944dcbf0cc971335290851426484687147507))
(br 131
(br 80
(k 8 34 0x9184a8a52f253ca29615346487504ec5295b33a614be96f0f228d712ca4e4a69611862744d94b5449b94f24e51c9f9674b449cbe9232a63243aa1207e29541123282254bc94521e5bca3a6225a2041fc899452744f8cd14a2266394142c18e5287545c08b22e42c590be528c709a174208cd28a1ac378711461543f93d13d1f4294812ca27484a52185204851ad25229c4594526e27caa9392165f4498ad0b2504988c910a2545941ed2b21e2b485875192214a517e2fa2884ad1345c6685292921e3244287f0a526c5687d1233348189522e0b2a29272620b22890b61525)
(br 64
(k 5 16 0x254b096f2ca51c3c90b19aaa9090825b49484f89d3248e917)
(br 100
(k 7 29 0x9d36219c9b89f10a6a41da4a2288d14e244b69790670fe1ec8592322e17c3585d0de2444688513e29ca90a55346151d094a7a1684dc9e87b11a244b6b0a42ca691d1cc275511231b4615550451543a9711f45044e88988a5bc9c89cae224a28d292b41cc49)
(k 8 24 0x469091862944880cd24e1d5a91555e44985913d584c722a4683d2124c4948fa27213624c33c9528e878c328a28c732a60a708d0628e90b0ea3e86924e4a40f90915515a4881d4c7254234a909329651ca993708d474570592522484989530c4c4949365f89496605298e49c668851521fc8d03f98e2b4bf18622a518b30c727c2fc4ec9f2822cc518a54a4470bf136334a28a714a28c4889505748c3b07509b226969250d21443989113e0a22c94b26e17e87822a5225284838aca216a0838a2e2b449498831282054679291522143a9ad4745293b2742622fcad2c210322a8788786d24e4fca894b0621649693b4948591715a2147d17123479))))
(br 137
(br 80
(k 7 22 0x1d53728226e8789193b4e44ed2519265414d710f659c282b89354c49f85847528a9389b84e26249c478bf57c1929d94e0ea2caab85fa4ea985fa1612633424ca524622c5398e2c22c21bc929920de4988f0f60e63a83c9234ac5856509d2cc84a2e0be1bc31d2305f4fc1b9272be1d44d89d17e2ccad)
(br 64
(k 5 17 0x48d2519e2448886d1664dc389392822768787923a5b48b8a5)
(k 8 34 0x29445426237a6e878b308533caf81169d8399661ec5294f43c6791e12a12b4b48d2622d89889f91a8e8aa89e95aa2856a1611e8884a8ad45c0ac8fa5543a9112824e43b9352562a43698e0fa578850de1ac6691a0fa3f8c31661ec1d8912629184d82b89598e244348b32b4859172225e4790aaa5a2949e93f22a5e44f4c754c2b44693a5b44dc48d7126a444af99507e0ababe3a84d5270ee0c69188a98eb88a71554dd3108b12629caf8af4fc2348f03b91e3d83190f07d48d3d07d17c4d4171475551f4510b894e0fc378692a65049a895122144af93313a13a4984e8ae42cad22e5f88e85f8ee48c3c96707545c2c8a711731c6793b4940ee1ec4d93a244248730625c40f64e8da26e49833a7e24a2691526a1640ae24c7d26a454a09670de4e49286b2aa1a46785f27e2fc0fa399365683e94e24a43ca091d2aa1dc9b88d0b24d48a87523cc9)))
(br 149
(br 142
(k 4 13 0x989472e627c9386f2ae504a291709b2b4468ab)
(br 133
(k 7 24 0x98a4e1dca391528a14709d584a291516f25464d5318e335312a2b885149f9874b4585552da142a99691024554d0af0fe2fcb794519a9c85fa2217e5682fd3127250c9f93522a514cba520852849a8950c61dd410c313631c6f10f0f61bcc38af0ee53d230aa9615c49494d55c2b4b09472225049183f0c61f4c1915252648999452725549692717e4d457c9494251c36895095504c191549411e4a8af94251c8a8c72224684b4ad2122bd17)
(k 8 33 0x15a4c43393328610a9d8712aa15a9a87b1e443c5b09d5044094527a25422e528879664c4a106715a26c8b8de22e2cc518af4dca98989570cd45cab050a2e4dc569550e26484ec9ba1e0fab194f117254b695328aa693f09d9461dc4f87f2aa58ca793113109f5bc578a330e19ca2a1254c9ba4602b93e878a331c4ec3d941286334ad851a46a3845d3b2ca50ca994d24a3249b95512558ca393f15e5b4a2a2a22a4a4559370f245ca98c71928885844d929274c388f12345ca98c726e2b4bf14e15515a2849dac24f49c92514650c4954116b65c5054514e51c6393f21254d27)))
(br 138
(k 4 9 0x2fc4a4ad2765f4aa89505d10a1e5411593241f459)
(br 83
(k 1 1 0x11d)
(br 160
(k 6 17 0xaf89ca2e4eca10ad1bc3b84f8f25544a49192726e45d0f09519c4d82c95e02a8e83795215e5f8818cf06342c8b91d15e14252a6a11d2b4c9)
(k 8 32 0x1471591170fe4fd291172a222c818751461fc1dc8110aa282162398906624ca517e22e294a988f30c9d3244a5392fa206b29350a1254295370a14c430c6f0c922e4dc7915755451c4a9361572464f45489b27e54cc91424dc6394753c14aac9430b22cc919352ca9d84d824d172162ccaa92d12a1bc988bf514ad1632161cca289b11e5544093b2ca6680b23e9922d240c5faba4d4378751021ec9986d1664c49193b2aa2aa48d0b2fa8e864a1207b1426491728655c2b53927652c9889518e1594c4bf26e9384e51723a19a48cad2ac1f42c6ad987272668ab94f12951cbb9374c41ec66a1628e91856c59a52c183e9472aa61c52a3a1926786191d45c4dcc389328e56cc58bf22e938c1a1210abe89b8a12124a88485f2626bc4e8812fa23c60d6117e4744c49b2ac22e508ad2c6254378ab0ab48c48d1d31d0f))))))))
(br 102
(br 70
(br 149
(k 6 22 0x9186722e22e5585451310a4fca284291348c45d5b113454214a123c57ca3b421cd19119444a98b4a7a15545c40965266484ad93d2be43c9fa7250c4847d14727a43c529232aa54907090a7a4950b)
(k 8 37 0x28e475372aa624028153762b22a94d2e2664b79112fa5845a861ca694e45c43c5a85551ca28a331c51c4510a06d19c7102bc5e86a29c3891e3a81c48f24a1d5a10b4a8e50c8388f21e2ccba86115e22ea895613743c559432068a81544547151c599553422e2559450891d4888414f458ca14642487310200402b91d11e448711368b93d3425f49990729e49c0096151c858491021cc898ab14290845d2505152514d554ada321c45291e2d48383a90726e398490499150f658c3f92711648c5188e94e1c51911541c5295b0ea638811552ac2e25bca288ea2e8c87108a6242768aafa604ac94d2ca29444cb51331045f555156c29350a6a3250850a222428588c88c94d2ae8994f28a42cb09252b29ea720e25549e8a90f21d55312521e3e891))
(br 90
(k 8 26 0x2857b2ba8792525648c28439a2e1f44e48ea429b8812a2124be85189342c21e8c92b584214398491522443587b0811fc3786741c21e50a222425388b83c8a31424e50f0a11a42252724640c1dd070a31f42587518609220e45c8193324e448930891d4a185088e22ea58878fa1dc9b0154890fa2b8fe2144c49587f204164284409032424490b2bc0a30d46053122442a3a117464839221122560ac2f86b0c64cc9383308e16ca094b23a2b90b0fe24ca74a44c42628c93617c1f471131204888490812841423994a1fc548a744c0bda32878730672168994f28e21e9388c91d0e68b8938ab92727e4ac9e94126e4ec49a260f48392928e40ca72242247d0960b23a89594721449481039a325091131c1524d86727e48ca19170379222561528393629c1c8691f42a46b10224cab)
(br 85
(br 136
(k 4 10 0x2853d2324fc918812ca24c81945)
(br 131
(k 7 30 0x42424e3f8530d608d6914e2cc4886d27c399912fa0fa288551292121a84d0949514d449d250e61d4408f210451c5690a15a908aaa721552b55b09892103593e1b43c8965bc2fa461cc4e4ad15152c4a492a1e24a8b9420fe142428a8895a1219c318b315240c7d15548c2064f9532a24fc56a624e53d087a123885084f8911422f454aaa494a29752528c84883995a1c5150430fe4648493b2b629c9b)
(k 8 28 0x9112b0be26c8c91743ca28938614f4464310731263388783aa324c419c790e2122549532cc10a959431634f4aa95914e24cd59991521c421e508a70be51c98a3226c430930934641e4a12621c45e8a904a4d54111922e3683ca7261c19c0c4ad54457848d5718e1421f4398a310226c94a2e84823c5689f2cc1c5311522bc84a3a21e4a4408af2a219c488450ea2a48493312b4c48ea9a1220a10ba2f4a691d4645990a23c3a8a92724244087d4fc08f4ec9c9170fa8795930e2bc9f94d2a2504a994306248c9a92911949515040a4651c8e891035a46428750a11c44c53529a45447a0627211945cad2624a48491d13e4ad21)))
(br 80
(br 135
(k 7 20 0x8c8164b29612ba5a48388527a929454a4cc84d824d292764f88f29424abaa2e24a13e2b87318e24c1ec8f062514999132829a84789a93d126948bd0c7494899191028482ba949554253907316349c499172de53ca294742c4ec27d0961c15511)
(k 8 21 0x12320e1074a44c49292931c4793e24a5e841d2918e2c884883a5226c3988f4d426a919132864952711326a9b8a6848ca087f44c9f0b2494495711094d45e827d074a5210a094a4a4838918c712649caa86d242928d89410f42529294d2622f49a93d42453494a6e9c8a8892a62a5814548d3124a8394126a28293a8e26a8884e4a29772264ec9390b2aa9294d2228b86389f14e534ad93724e29a9e94709f41c4ad291170f488a3206f4a489810a4598e5bc9992b2c22cc4d9454644a56526a24a41c40892aae50431d132562cd2312924c51c8ca6211206f41d292625141bd19266294a392b4dc1bc63a162a24649e90b2520de2524589b2768392b27cad092a5203a8c94d26605d494368b8a0e4c49e8591294d441d2148c27c8ca8e25252894a1644c1bd1717a44503))
(k 8 25 0x638448a3a2a53d0330a24a4544554714e4c459a465049d8ad27218e2b29b93f1362448ba0e2529585691709ca2e478bd18e24ca08e615a42831c4292545d5510322e3889491749c888ba8ad93d29a5153114545cab9352462628386384fa0e22a214448a926692839966296b39172ae948398892ce45d0922227a9c858c5ea4a276122ba8a6a2a8c847a8e1992250726a0a7a5253445c8f13c7d08aa3248c528e226ad086927225226c598528e65688caaa15a51cb88690592768c9350fa1c4aa93909f664c71194440a9225254247913b1110b345d3720e5848e9352ae53c9392b15a48c3e90961d0f07907928240c3f9712aa45cba8bd27251cc3a4a40849426cad4a41e4931315542d87f1464443893d28a8580ea45c879370352246386910a13431cad1e51927a2129a91d2ca11e43c9aa662c6a28998fa4848890b10289953)))))
(br 94
(br 97
(k 8 26 0x4a5190928552224848491e07517c3da325091323a2442844995a1422d83f83d882484299450b6ab83992a21e3792708c8f20f2479450b622c670551dc44d530731611448986b11945c2447711762c23c4105124c0d68b8f60e6b789891913a2b88c847a46268455194a42f86d07549451ca108c9265683b86754cbf00c25083b256378568f216431a520ad2045f0f6584204710d62cc4284997e2442fd0b0a12744a87711945507012a1ec9d24654d2b20e1dc4091312224d31049a522141184722a50d190931042f84a8711ac4644d0812a64848890321648c8992b096274208750d25096a28a1421c4b087f12a1bc3b81aa0e42c3c902095164388670f24948f1522748d)
(br 131
(k 5 16 0x948a28951162245f8ad19914624c598499121fcc389d2ac2250921615a249220ea50822c44a5292871)
(k 8 35 0x22626a053a464ec938bea5a959414241cd2110b4445a9332842ac9522a0c715144c5a96728a17c9697929e52c9295b2465053124e454998639450ee2550b12b1231a5292225550f05312a9b82247516ab088789316a3888789d18e4546790b0f22d45905049543c2a87525a1e424c6f19c4d5030254878aca2a494b3a261129f8671314dc51927256234731564849490b4742fcad0554679250f2398b544c9088d24e48c559430ce43c8e92945c12622e15c888c711a2663ba263989d9462cc1163ba2a18e5588bab629c12d2319e21293929464a384a85911726255419d0329e07f2fd1321659cab887a8e0f62688486b0fe18c2a8ee4789f88b2b422c19c22477212478ad2a63c83c8672d41463788796a214368ad1661d42690911640851489a32468568921164e85988ca665cc9a9111464542325986f43cb3921286424465312ae26249ca186b4dc45d2311528e8187f2ac91)))
(br 140
(k 8 28 0x10711a28a4a4509021bcc326e1868a8cf08522422c771291ec3a8204c32d42d46912305916a94946102a18a713e06730c4591e0d63687f0812a42062425091a2a44f85087b21450c284a6a8a28ec58cf0e211350d37067a2612cad85f24e2390245422e11aa28470d21ec889424547303111754454a5209e94244c570a111c1b83522233c8a8670ee29c4f8d60591121441e91d29a10acb85d45c8a91e578458a288f234a69292061ec8391507615aaa8b50fe2a49b028d1727658c9f9121b48a92311e2a4878a720e24c3f95616a0b545d2108a1d4838a18da29c9388b24428a9e8772de41d09)
(br 146
(br 160
(k 7 28 0x4849487919e21420840d1722641ca986922a33c4e8792fa1892726e134ac8ab11522e48c4793d0ba594b08ab2524853b03a1143f8b515322428490a1609d88a22c898c31565c4ad0cf5142e8a291a2bc285230690641a87b1122d4811270a5284618b50b29a82c89a90a8e8a9)
(br 132
(k 7 20 0xa983222e2a29351dc508fa0fa53a162462b89e945342654c49872ee5649a9710be26a6791d1511350f0a12ac9f80e642a6a4ecd08a50b49572969a8cf2766a4968e0a7e25ad08d0a7a0fe508fa4842144fb228388592d27643ca1a4e12742d7d)
(k 8 26 0x9e9472964ac998a12949f8790fe23440856d0b54c8190719e4540a12949daa6142b093f2b208595a51d532da8384099e455390a148c2bc4e83fa462464096108a14667915152a281f55311323c8382d86f2c24094b20643c0f262495ac28b85714548c89057a2e1f4a796326648ca290f2069b8239350552251d1351353169094715a1644849aaa614a91890ab213a8e93728aa884853b20e274ab08192b13359d0f10f56ca996d2864fc56ca28148b487727a618fa10a5085a5452bd170a50ab91730c7d42c28a0fa3b94a2bd4f13f16a538af8bf1468383e92315626d3b06c4a95143d9072766789da2a1172063e87b05941c1897d2a264441c8790228642a3a15d2bc5751d03116483879276448ab91721e2bc55d3b4dd29)))
(br 131
(k 7 29 0x30c9487b051a7a8484d47f1262345487b0ee44c9d26e142348a713e15a4d82394a2440d69e95120644c9092714754c274c30852b44ed3714e3e81cc94a42448a38ad2424549c941322224424a12ac2849c947282244849021568e8136618814a4aa91323a454126568a30fe2d44d94f102675210894e445d095b415aaa87d1022c81523e89f15629ccf94f30a5c43b86b0b21c43c8814a4518891271fc468b5122484a086190a554142a9a2647561)
(br 85
(k 4 13 0x4a456a2e27a9d94d0fa48c9093f08e29c8491d)
(br 129
(k 3 4 0x36ac215a8b8cf)
(br 137
(k 8 27 0x2860fa6148f0b791e0a46194a2428a8428a61543a8b08851b423d550f207d4849116a33a548528920b490f25a2a4aa95929a30d3d2dab7a123220d25093a13722e9e9672a24d54509a942142428750aa33c8aae22e209e91627ab894a1730da0986b2a64294233c5a91508a112c28228820fa268551cc22a18c730498e65f8cf0851bc1cc3e8ee1e41acc30cf26c4f8a72b4135554554505354f4859422a45a84f5171f425a3eb0a2c25544d89113e22c3188f19e614549592a2a2829d3d26a154858a930a33cac9092aab891d5e4454b6847a422243687d30a5e4549332de42c3a8af16a33c5908508b246568cf0fa154a69850f62d4449020a15041cc8b08f1f4448428ad6142c8429021e4548b51c413b1371d4275551892669a8bc99161448db529a1515346b0451cc48cc34f4908251f42c81d47d224274550732d511)
(k 7 23 0x1864242b93710945c45ca687726e29c4889b27ea088ba7213d2143e95349c0ea8584e53d45c4891a24e9083996a2b445c1cc54415ca111247a7a2aeb187b16343c9b8a3a76484a7885a4e26c4f89d94605f28cad1172164e84894e528aa93d27645c9188918613a2a8b544422488a2a2824a51d)))))))))))))
(br 112
(br 133
(br 95
(k 8 26 0x4b89f92905799d515633561fc90a4629e2d8948c61b2bd85491e5cc1985317b24c4fc5052710e41c2997f3065ccb1921262474a19670ae43d9317b24620e948af06659d530a544c2ee494a39270fe5354514712e1ec9398f2ba48451d5348c98a660579330cc4396b3065cc838ca59ca185713351cd582b17716c259630fe2523191329c2544f4579411974cc1994328e918a3b0a10e368530c614a21864ad214e294298431423c86c8a55343796f11e14a498568a70de2944a9930c624c2984341c988498432a64cc898671fc2945384359c51c10d3325d0d)
(br 94
(br 83
(k 6 13 0x86af228eb488e92a1c44c425d250f24848904e89351d4914212e568544969632b44ba5224a2844e90d32417c1e5072c64fc4e94613a254918a312e19c50c891251d509)
(k 8 41 0x13a13a3382754713124a424909120731d4878552464fc8491114f4a4a11290dc489130894749709711c298224971dc3882864ba624cc92823226214950a48864b4a898d0ae43c2c85521223c3c92913359c199130975dc268928c218c3982b8d643443ccd12214c138370e211c4287b0ee2f8448419421c44a94f0ee18c11853122438584a79452124b89d0c9224948612425284c4928a921a4b47509a1843b84e92a518c287749c1543c9492ae4849496310e49ca993f41c10a2c2448a922628c9709720c4a457102146868c92b420ca48cd11a15a4b89486512a4e83a8955542b49493119a928868ad122274968a3ad24a4649420868384389121e4744b92514f1dc25cad12a518968a120e524ba94f26213c3c9130972b41b89d11e5485090f42493))
(br 71
(k 6 19 0xa909d0af0ae649461ec4f8670761ac2595322624c418630e625c2ee9197333e62ca793d2865ec4b8872c618c89947106ab90f)
(br 86
(br 134
(k 7 20 0xab89d14514a29c49907324348ac8da48448d4105192948cd907325c41c565432ca59c9eaa215750d53064818ab29293d0d949d470431261266c86d4cc4cc4e93d15707d325230d921c8392910659c4f99e2ea49ca28a094e988c18b08cf3061bc4f9270af24a594ac89d544989b228ca08a714a20494a5a04baae5bcbb9673425944992725a4f5591b24c513)
(br 148
(k 6 13 0x518a71262ce9989714f43c918428b094a93829d6d0ca408295414c4266b3a4a14624c05c730ca53c635271524950712d12d21521)
(k 8 26 0x272125097545472b61394952d30e58caf8830a627d5313949c4cd4f15350c9f8b88ae94e20c5c4432624b49fa460ce24e5792d2a2474a09310865c419c55d7715e4c4970a733c5ccb1818aa210c37a0e15e4b4a8a8624ea78a18810ce3642a52d09725ac29751064c4519592a2225230a72ca0ce53c119791224493d26250418855574204ab9554fd4504b931126a297b13127d0f0810734b49c93112208c3188314627c448935bc09f8a51cd53262474a193324c2997f12a61cb392713e244538b08a72a42049f90a2ae2a94f08689841498ac268ca893f08e14cad84ba8a2c29383b8972fa18c289311464fc43a462b625c28d231224184b8872845dc5504325423a152919275844a8ca016a729192720ec682463295b2aab08a95042468e9272142042a49310e24e4f8854b44c467a1e4e8a790716d55d21)))
(k 8 29 0x6483393a3290504e8a148c7507b53c1b53f09d252244890a14c449d250aaa4e274850a133422450893a62494950a692a4c448a3a11d1425793912255c328952861bc408508ab93f324ad9310de2542842f08650c3313353cb384ea0e54ca9055d391124c4432420a92621cc434749490d2e62aaa989125c038a7a28a5089548c868970951cc2629c89ca8a9989190d244af29448d1310718ca385309d24c24c928fe43c418409292a650ca394508e21c4b87711229c498570e24c44a90d27c324324508a5262a4893a7a142cb893a4a50c2858710624e4a87d1271928684a88e19253848ade43cb389728e41ca3)))))
(br 108
(br 86
(br 134
(k 8 27 0x4e948cf27a554a29432964cc1c5350a725c488948ca246218a29511421644294333654c3289eac21469b91a19210633d5320e24ca593d26e234b5aae13d13d324929692529185714225c27891a0e59c308949554dcab846ab227ca9b1216320e94a1e09748cae9572ce43c99a2606126628c4988325c28e4688659ca591326e43c9489f4b414e2149a89d1422541dd572629188712627c4892949c151494850cf0e21a493850a629a81d84c535274ae81dab2142398ea0c2146214710712843e8ab8ea24655c6915c55d89049a0e14228d2360c55d5512225a468348ca2884d57727a55c4889996127a44ca597154c5bd2d096a6a122ac93d51c1d4951b420c49849a5244c3e92720e244b312512933c5993d2b651424c678692261b44289715e9b842a0e2c2938b0a8e23565)
(br 131
(k 7 18 0x8724e68c37859065152948c6a7e0de28a94a7627a2949895b2cabc898a1e24e3994b10a2a6276a281953f093166a984295260c8792726e52d410571164f89494156412aa993748c51c4aaa20cac3a4a0c91a4a9858cd593f21e52ca898f2529295d262a089d5b451571)
(k 8 34 0x36613f10a55cac8b30de2544499150498a662949399b31a04cc6d5841a9a12d2294459850ae1a535594c5a26624ad89a93127649c679634a42ca94ade2ea6149aa8e19e224225312aca2889881935266262a3898b2249c9f881aaa2bca8a8261454457272625231232264684a4a930a5c41895512a1b45993f2ee1412e2bba6251c2849f1565156d0ab0ca2828787331227cb696511a2957909b92621c4fc8d0aa2949c95928e14255889a622c2a292913e9e844c9d2b64a49e9472465b4aa88728a2352d09326e15620ca29770b20cc1b85308e16c3b92914722c4fa0610e968a08e65b422d3b0a088b28a9190a52d5302147306e24cc99732268798706228c458af25a21e51d3313752c0dc9f15b49ca18b327e5149d92309554d25)))
(br 95
(k 7 24 0x1f50d28a0fa9285915310d2e24b44994d26a25c7b2824144a44293320a4b4652721925590f284284712620ea2ac244a70fa4c4890ab0ea42487887a1a53c8892a23c2a43252344c0531561e52321e5088792e50c4786312629e898868fa0cc324a70ce2b8939411564cc4491326212a4b92d2223980755849c91a2a4829592a22ad2326a5243993124a5044792d252424af)
(br 89
(k 8 28 0x4c44352949c9f93526609f4d4a09672da1f4a793f27626a48ca0a7a15c21a93a124c57120a0655c51125a49448c9894b25a4fc999130b79062663989d11e0f69892d29424ea096f2a25349f93b2664b489b124a4388539420cabb884841a46559110a107b2a21249d43424492883a464b4899112524343897718c54c4896d26644c9f93b0ce5248107b0ce3e89b8de2524448390959454c1ec912ca3a8295251411fc479350a54a4999111074343787727d6312321a27a13a868f64cc13a41a0e24c514810912828984aa760ea3e89e9520ea12a91a0a24e20d3113121a4d441a2213d21a4cc899771462049da4eb2851455a4e4cc9f0999452a686884a4e4f48994d2922a52d0a911292aaa14114266951151254578912de2deaa89393a07341d731375b4495491734d43895b0ee53c9988286f0869e92d09f4c49489e93144539)
(br 87
(k 7 26 0x2c206748d0d2760ca928591572349b9492a223cc92b24b42349f09f192388cd15215348c528a130a5b4a694927a4949505092548c4947529e27d390c913a254a488d2245dc49d095044e46485144aa46534b3a1a888aa88893e9883683b2b25249d9411464fc275090a233c4b84f9124e4548a52444349b9451315fc4b8a927244529)
(br 167
(k 2 2 0x9b927)
(br 59
(k 1 0 0x0)
(br 81
(k 5 23 0x1234242c8750e22345289511e4b4b792927e40cb384fa6e4449887d21a25c838a7)
(br 136
(k 5 17 0x4fc6493926e1ecb29352ce27c949772264b44c4cd0ea11e3e90f)
(br 68
(k 6 24 0x27a9187320622c478272761644f8952ce4dc294214c927e9284eaaa24ea4849c4f95621cb09414cc4b8670ea24e4ed0f06f4c483913)
(k 8 28 0x1f49d0a654c2f86d28e1a4488850ea2043f883126294ac824c8149441c9f08550444d350b226e479450a74a448d0306720e878a48254a094a9293329a5541950d037ac22129e85290e27c5388d28443454c9e941284a49390d227caaad22464249388d08f43c3f8a756c21e5285e1234941950d2b655ca68a10de59c2342f10d29c431230e64cca1967292554a682f21a2f8418670de1cca988690e27c358a60794348489114a254cf12924642497043c9d19ab095127221a948952765044d1531424ec8789511a66cb289f12933c7114127a9f887a6214713e86ae604a89aa1ab195f12e26eab8a0aaa2a638851d3d21ccf89aaee9189f19f4cc2850f29227a988338635cc2854340c13d1525282946520ca889f0a533c268a110a928494834242945094d0be554c915752448c71414ab))))))))))
(br 103
(br 100
(br 86
(k 8 33 0x27c4393747414c5589331e1a4ab96d2a256c449392f24144188eaaa504b887527409f0ce24c21a3ab087516343c51c4493b61c5296f2b65646d06706724ca91572a22349988710224ca70810c45453d0a88ce10ab18890e622653a4a24a2749496314e83854d3326e51ca0a1a06729c3686b2a62944394f11a91851d5125244c919570ca21a4e8aa06527c498770c24149186f0ea164388a29120c45289190e31aa88552b249446aea1371548394f2ea0c45286d27a43453a4204fa6e829352a24e448c38a822a4a79430a740c4cc918870ca514a8a3a11d21c0ec770ce4e8819374a45153b2bc2ce899252421bc3995b28a2ac5795728e4a53f)
(k 8 33 0x20a919112aa44ca285521e2048e8850429524cc9b93f2264f43984114e08b21ea393f0a929c898432ae20c428730ae41c9b8fa0c4a88528aa24c3b8874943c8918539124a49d08e842a4a4495e20e0f22ac8948444c6d0918fa54c7513d047a3a43c89857112204a8a4a1cc4e91a0ce2ac9f9090ea2bc3c89d1212244d0214a92de534398790da2943e8752aa328b210f2247107727a484b296f0f64d4889970e65dc4f9672064dc8390f0d620c4987d25251c478810fe44d0d))
(br 86
(br 84
(k 7 21 0x5b040c3eac24b88520e4844fc6f21e12c4f881a52328485030de4089b89712a22433a260ca4a4a7aa625a204838892525d43a83724c4cca991327e484359232ae16c4a89314c24c25d132be2bc8792309e29ca795726e224838812741ac378c6093194b3)
(k 8 30 0x52c6153b224a1a3a23ab688ea2640c9f8224954c4189554bca3ac084286228a544529052e2248a89130da99813a44a469e89b85f4892152104fc4ea62415692420e4224ab0ca234414850521246111326e26e82a4a04a8d2b48491692bc594bc90a112819331c42248290210a25c1cd1356448c274892428382548908a23a909130ca204468392449681f8912ae4fc8981cc975841240313a20644c2b87328255d8d0af4846350709752c44d6b4e426e4e4aa9251372251d2664ec58c912b21635051325a2050f141242514b29534345543aa6a0611cc388312c62b29f8671056644d5610731441e84b8da1bc9c8af0731a454c910af204328b21651a40c2869952eabe842a3a10a1a49c86f1145285294f0a69682150d13a3894511224a282b1aba2b227432839a1e53c989252045449da422420ceb69224fc1bc438970b624a8e93f2bc2d29e93124a13e8790d2fa164a392d4d529))
(k 8 26 0x4ba523284114e48c9293d20a41c8485f11e0664ecb30ea0e2578578b24e42bc95112484458849232724d43c83311a48848a2607b2344881e48d033a4a2540869d92e55c7d15e17c48c1951d23c19d3906312a488468af224ab1290af0fa9299113d28eb084faaa0fe2682f07d23a4848990927e1ac3c88d1022084747d4c419d072721ec8788e11a538918ea0ce4ec2785305e08c9b8af0f624c458a711e1d448c9527415e4b88f294244258538ea41c9487913720e558491022944e833a621569c84e88e5984791d21e4c4a383ea522c9521292c248c928a9242558a723a1a43d88d09a55423c468ca0a09563392a1643a82a4af27c2ac9129e1dc85)))
(br 83
(br 158
(k 8 22 0x528af2e219c349552722be12a3a849111224c79772b24ec9a87d28e504489312a44e52904a4912950d09506751c9d10d1124f89188b0a08ca2529b8972422ad072e610e518a2a864ccb089b96340c2468397127425c9ca2613e5945a4692465dcac95511a8695a12a1d4468a902d93e598af09f13a25c9189320610c4594d09223c869351ec27cb88ae14a1224aa821412fc4fa8e5081054452315e4e89187b43441d652121371ed1308d17c48c9b94a0a343428511292594a59095144352124a08a9489188b15e494b290924244ca691125217c2bc7b15c1ec4887f21a4f8468af0ce22c8495124aa088284e95a574890a922652ca193b0e24342a45f28e2248f0910545772829194310e4e89f2acc9)
(br 148
(k 8 29 0x5d43d93315e6149d95929a4b4a8943272262a291d2be59c9f8988ea28a938838a52664b481a9220e64883a4215f2c6448b32de59c9f93320656cd194b286b2883a6a2ca51c649670655b4a194913e508b193b27e57c57d931662944299726e6cc9a8b1a4650c9994b15e59d2512727650cb688912548c3485593e4750905993e2460d64e9925149c8bd4442944e9070fe2142145294b29a5649397551c524a5a6a0a55947518b25c13351d4124e6149aa460961fc9f1661922f47b1412450d)
(br 183
(k 7 22 0x44c52511282584aa8a0a1a66c839510a386e21a2595728656c578aca7226e88886b0a4849f85681b8c6584a88850f665cad95727e6ccc5a062ee2bd050af25a66ca893f2424449c95b0f658d550a32ee50cd995b15e2f91348c444a093e25a2be8892126e614a09514ec4b4908b330a5a49c9072a2b2909)
(br 163
(k 8 26 0xa2a76544204869592a22fd6315623c5053724e1925cd054944dd4334620a9989d17919220e1165f84e8bf3240fe648bf2ac198a30a11164885284288622c5193312e31a9395a868514ad0432ad050812a42fc558ad224282ae8ab3129c93f48c1922a4a288f13abb831ac65349f897276114d19732869a8a1907083a4a8689d28a68c99aca26617115d234b408a564b08690baa82988b1a72224235051636fc21d9b08515d232ca4d4cf94940c2948390d27c1264953b12a28c3f94529a4b42d93112e0dc535431562ee4c5330c923c81844840aa2504b49790ea5d48188f1511544592d2864c44ea4619220655855ac612c548750ad1124685b08c41ca493926625ca185693b48c96a6e09d3246688f17a5142756121c5045852349c4c419c498a326215466943494be92d17c0861fcab2fd1d)
(k 7 16 0xab8a6931272898275314742a49517e26224e919565144d49693144408944d61524021aae8e95f28ab0a4a222908a29971275dc27557292292d39674145749f9131130394749f923206bb882a922b69085650515658c9c96157c4b44a9212464c51103752d370910673521132746517e24c488a3324599310c95242cc9f0752b50d)))))
(br 148
(br 78
(k 8 28 0x13520664ca18af2b62dac28c92ce21c408bd22253443ca10a14fc5d4648f6262a288914521e1dc5349aa6e51d490bd13e21ca293f15e1125690a15a4d44c54915e142a69431664fd271634f44d42b939282514a788716151c93a462ca4d4a993d192206918811355145149a9660754c4b09272f48e85490a0ad2ac5991d246654408a2a7a4c48941c41c23d0f0bd3249c89f2da2cc5789ca7a528284a91666643893512e2f50914708b28215c3da0e24e498348a24c41cc970bd21e5089a8fe2962a69a9650ab58ca090e12e4784d56528c1ecaf0a115659893893a0e424428af12614c3f93329a2cc3d93e0452ac6347d20e04bb3e0e2a38ca4c49a97a27c27cb32950d)
(br 63
(k 5 12 0x1640fa448a12ac4b85d10211241c3e952142599310a11669a875)
(br 68
(k 8 23 0x5e88e90a10f1565e8ad16621d250ad1542a442b2a15b2b44088724e64858d0f5941568785529a49c9b8af166a483a92513e2445486710e54c579691663282151d2ea818b397b2a6594a193b24e524818855149f8a2a460852fc5143794f2c624a209520f25589113e0f2648549460652a46709715458cb30452b621410d832ca53c488279310725e4552b424cb195328e2cc81a7e838594ab1462bc598839529085947d2628888792513e5148ea1228e2c6568c91229e88796319221c4784397e20e55855a7e16341d090454f423cb30b327c578b28ab40c49cb39370aa4941650717e21c15c9390a4fc4893d15e56855909484a5)
(k 7 25 0xa315a4c44348b09f244348bf13b056cbd59453c9f2840f8a3a8a50c5585f3164b84c4ad54c25c870974849e84dc9397a54c9e8f615a22ca9099a1e9284d50f1524e492a121929f8b309297a54c32660c6910a0e6a999b2b41a4911930672b4a889090a435410cbaa668c8b0910ad214bf8c90fa2956b06f0be49ca90f615374cd59832d64f89397e2cd070c9444494a785f17e4cca187b1922442b531166514a487124e5351d))))
(br 153
(k 8 27 0x284488bd15621c3e9490ee2462a46711243c4f85dd0f2ca4d4b3939444246445612ca234a08338f628ca793913d5bc48c7720a2465493f17a27ca490f32448c4693b20a5044b9390e20f29894a2464149888135266410291b121f49f8b32ca2a44f90d2b427c2ccad13f2ee4b8b797a1fc43a260bb95a89a860ad0ca444a91922629c8b30f60974c49529a12a5e87111a8e8988ad2264dc8891d0ae1dc438a3a1a968bd898a2612e4c51d1922629c842a9223a534a997928e49d351771314744395164c19c4c455192524548792244d444d310a94b4a994a09d58498a7a21e0b35451d26e2a298a4a282ad89a9412b22fcc797d26e9f89ba421312f49c91d17e21c2a4c915688853d372be494ab89b8e617c9d88715f2fc4dd470bf0f293898a8a82844d4112e54c928b326227c9b92715151c4d52d0c9444348ad43493)
(k 7 21 0x28e634b88c910d2465ecc3893ac64c4ab2922625789393114141ca49525bca984dd2324e9f8919ad1526149f9672ca54c9d9492e2a2848c692e25244d4c95442a6918af15a255390a9a6e41ca39352ca27cd494921a818bb854886992578b32ca27c899492ce4d511093a625249ca9628e284a48ad2964352d17b27e2bc869352e625cb79452a644d09)))))))
(br 108
(br 137
(br 100
(br 86
(k 8 24 0x18a398870ca0b2a28b496527e4ec1d5450a5194399072845848bafa0aeb7814ca160412620a161440ea5941d50b2855313928242c9a8692b2b88b289d13b19e57c439812daa988d28a564a089aa7a206928448d2a88a2a321ad5451d039a928a89693726a4545dd1723a3883495922a19e2a9370fa5150d08b91612d54c9b9853560e68b8a9a1a1a42958725cb193f08d19426ea290a474194a914e3083e81c47d434a889d13521a438438ca0ca2769b9252aa2a54108d12e5144e9410631847706546523)
(br 87
(br 138
(k 3 6 0x2444ad7114a46428925)
(br 82
(k 6 18 0x28aa483287d0da1d4c6859212276a082b909342504b693b27e4f5532665086919e0a48a22c21e8795a4d693513b4fc4e9330aa33c0e845494548194919332f25b4a15c424585)
(k 8 22 0x869352222a21144ac508ac94e53c9d8872342849c8ca2b24d53d48c20432a7e144564849410e65a4408da2a24445509da7ea484d88133c4440faa29421c42295211e06d164408ca24421ca112e1cd1908f41461c8b93b081514298cf11e5648291d21a1a52508d0aa4dc3795505f07d284489412224f49b85d0de1ad450b0925514358a12464e4a08ca1450861e83111609c570a8a4a33c289371425045901ad51494691554645142b8a616914219488859514730691b424aa286926e4e48c9111d4891351611594948293515943418858d0d14291a8a0771ec910da20a1d48491d26a164a892533c5153d1452461b48291d272328565452664dc9c86d2fa4d43a9052e24749f93d112544690a11441ec368cf14c2244fca1292204b8a8210d3264cc85a8a26e45c9d91d0f6224cf12349ca794127e544225054449d)))
(br 134
(k 4 9 0x56413a56429c9148c8a97e1d4408cf)
(br 84
(k 7 20 0x22c4d8a298a09d5143493d2822349714523a3d84587d48c2889188d0a298a4ea2214e22e40a32232275070e22ca184408a126a4e48e8930d21c4a09194dc2843e84da0e4dc16c45a4609b20449a16a983893f09b3144691e0ac8fa40c3488549423d110b24e4468932824643399e0651263388b08a1d43d8970e24d4234a108111d23c18d651231d43d832a0e6284ecc554c9103e93b0a617c9c8930ea5c46107d1949a89b13a1b41ed4110a144a5)
(k 8 36 0x1512de0da508a288b0fa544828490ae25c3d84dc478a4aa21f42faee2de4dc2d2e66e495822b1a2824d8a0a12282208b7b0a082a294a2e214ca28432045142746944412e49847a0a42c9187d54c2765154104794a828c32162748b87510250840d4911e4484e82b8692e248c9d9332de5b43287b28a22c1890b22a504538505491842086d21252891b0a1364088ab02444618b21bcc5045942275610911c40a63a8690fa494c282850528242c8e9355248887111e1e424c3e922454bf017e45a8a1d44e9421ccc288f2221e44b8810a129c8d036a6e5bc228570f62fd1904d88f13a41ca130a24c0fa5087b0d24548e959144524890a51b41f5370e24642287310231485)))))
(br 130
(br 135
(k 7 22 0x1420f419c528970a14dc950a509c818530d25f42e24b8a10a51e4379650a5504c5050a6e6688d0ee141294890408c32747f0c324e474295390a5504a9048cb3585250931412464f4939152c21dca531c246474c72fa4543b87b11a23c3587f2c230c8b049a6e1ec4686f0e21fc4097d18e4d8618932461ecbf)
(br 142
(k 7 35 0x1fc9292d12633d532460c50fe33c8a92330a604668c32aa1dc3395154c30c7d0c569cc5861a0e1a44b46125c41cb30a0952428af0a9224144bf22e4cc2ae2a25298abe8204a911e3780e6528a710262a6e0a93149b87d1c450c999511028c88ca8a2324cc9684d10e62c6189b13a2fca987d2a22948d)
(k 8 25 0x49ca113b49454d3516f14499891a6e166b685fab22a42751113531c544c519a45419a599510a524c4790b1361665485148b30c6788714518a348598b61523785097d2a25848c95528a1bcc70a11122048d0a115130c2a8732fc8a8284a518a334494a9232142465451861424784b88b31c2bc48d632fc153514a1152494ac86914a4e84b99e454750a898e594d496f26a4dca49852c21025786f11a30c3887f1412a45f95927a2752d0c50a114f1b4a515223c3d8b30b3334a70a52de54488915092902444a88732cc294a726a5841664b9230aa4e89b93621c348224a50a51024a91926a26caf0a514e6384e89294a2881449d30c48caa8cf0f64f43986b0b226cbb9150a941c438a29862948d07310e254bf19d39)))
(br 136
(k 8 22 0x11e1173142889508f28a5e51926a0a2aa862a3a13a1f8bb8338911121f94e1023349a9792c21cc478951262747511912a14e4e98e27a5f88725c4ec584b28752aa5787d1194f44657707d2fc2bc910e621c19a9f9862aa1f44495335e674438c72f29188c9362748d09b8a717e24c619272ee144468912743789b2668684b93b0932a42a4c34c40814ac9d1861225f8c71123c84889d21a474b199e11723a5849a85d0fe5c49693b11e2a6a287313a4ac918950c52e24244dd1902b48c314a919a4092e1ecb3)
(br 142
(k 8 25 0x914dc9184c5372fa234428651a48195a2462769b8912a42bc8f04ba9223cb4979246185450aaa821d4988610d61fc4789b26e638489232b25e4a889d18e1043d96d1354c44794e26e5045d0af17e15248c328cf2b4539450de1852501395a1c44785514e514a488d0ca5052d0245432ca5c49895118e56a3222a2aec198b24653ca49652a215a6389b97e1fcb888f0f68782a49d30c15a5445392e28a618693141371d4a292e244568730f6598274a28a494e2a499853a4a4b8af11a13618e548730de2cc579514645c50b10e4082a4c51125d4d09632fa1c4c89252a248c599530e62326388c95e232b889ba6226e8784b95a668398988c507a2e28789b8d248c20e9893710a43c468651f44e821d41292a289190213a282a2a4a2628192e224a5)
(br 82
(br 135
(k 7 22 0x5689d98e9a89aad659c60d631315f44adab13524c2569da9e26aa4957056a6aac818d83256a0927061a6a2cc3b863ad659cb18b2aae27a4e9590fa4acd39275c45058f32e1074ed5f0ad0c74f44ad2526a13a98a46276998b393113a594cf)
(br 172
(k 6 15 0x9c89ba6227422e5694931c2597912d23c598408790734c4c50611f448c3108d24425c6394911e3143a853206204bc92514444963)
(k 8 27 0x3e9490ad0ad48c20e1449d867494308ad26615a9b97f2e24f44e52312d0574ac9989328a4e43d8968e623c4e891ae22a4c511726e5c481933272a192e22459a8208b8cf5043ea4a5c484847a922ca9b97f166224811372169882a5611d42542629b89888259c9695a4e459a6a09198a0f20ce399312b4549091861ec9713a2249112358c048cc32056512a08f585450e63a83aae24f42c9492664c422e95887276a08cb8c357c498a094e13b32e42c8b8894ac45879314514545392624f4b795f5fc2825793f26614945d394dc28a57d4126e5942589b126b183d8930a75042f96618a0b65a44a91727e4f42f87d10a4c44688f4ac4393531c2bc2154530e1f49b8b30a626c4c4750972829d89bade18e21c5054516691825d4519a49c4692640c48c545411414f44ec331355bc9382b91716c5055f262b8859a6656841d41266126a98752de4dc4eca7244a1)))
(br 154
(br 40
(k 7 24 0x5f88522a21a918650bf4e4478552f209148ca115504e97e1949b95a4549589b1225e4579091d41422b523126928488af1742745fa820552b52d06793b29e504ad1415542b4c730a5e49e9250fe5c49189d0de4244793143c24cb308d1ec2349895215a4c4cd)
(k 8 26 0x878ad0af056a1a468c713613c958c30f61865984507a1943c8e221e234cd1310792b4bf0cd29c2aa4b9370761cc25c930da43c544cf0f630c9f88f1663349882992a4885bd312f2071274638cd5542c83d0821949c88f27a524a91311523345d0ad4940ca4345687f48c9885708715e9396705fa628784995210e31c8696726649c8d13945c27e3a94f27a2e85784c47522e24c369272665f8a914eaf8329232cc085091514dca494212a2fc4245548d284564aa95a21e209b130a0e2234368a70ca6c42c951256b08a88ba1e4564a908a5252d0679225549e9952b215c618c719a254bc88f09121d41025d0d09195a544638919392d25c5151162fd610da23c8d2f224c618410f615a9889895215a9282b5371225383a99a50469))
(k 8 28 0x4a851152554c58c72a64dcb18892460a92840af464b2915194a186d0652fc2b445244448a292a246a98549866544785490210e6382c9794b44555923424a9592331424a5989b14e152638af15a668968af0c51424093142c5fc514972a22bc2848d081254465790af21c234450a72fc594ad26615a8a845c8d15e8589b8af102318515190da5b45f92518a2546908133c22a468a29c82f2958b35145f95322a49434931117314be8c705088d2664c453a56668ba1614ec5683998e19a59a1e0971cc6289319e18c3d90b2461146389b09590254887092955204318532bc4e46512d2fc4945109542415e9292318a4dc5f8872fe5c4848ba1a4284489592924945f8691368793d2622b49d)))))))
(br 131
(br 97
(br 82
(k 8 27 0x24e2c923504878948812164ac9f92d2c249c9d8fa0e65447749425d4508b18407313a1d4510c25c5b92161041e5a523a5153109f0ce59891039a521ec4692d0835140e9530fa10627c3e8f2106ad96f07d1d45989b0ca0f2498b08da24442454c92ac24ec4f9792622de2c84da0656c4ec1f1251714eca289b212a4825a1609654c6d05911627c9304e4391644f8c22529e92e508458751224f48a8b30ce0ae879272b21dcb790914626c9889323a3241168787b1666bccd89115224caf8208bd9421dc4b46527e16c4590325c3484d90f19d2915324656d050c920a2c6509312468581dc9727c24c22c2c92e244a88b30622049d09309722c3b8550622a43e92d14717c8e86713aa298a07508120d2d20a244599310650e64949394243c95)
(br 95
(k 6 20 0x508938a91d4a482784a4929552ee3e952648b1a321a4b6824ac0ac65554104e942505452125644951d0a14c42742a4c92440ea4ea1a13a2845d1632824fc938912a25248790d22a4649587119224c4b89b2b24748d)
(br 134
(k 5 18 0x12918a0aa649550d212e408ac8861b43388b1062124283499a28e4d821cc927425c4188d4b487895)
(br 89
(k 6 18 0x12925c2529d8a0a562b83aa461ac1ac5d11947425d4512213a13a9490510a5149f0ee1412b21f42294f27eb09152aa5243b85d27a25458ca2a0a13a98ade0e9abe9d90f22e0ac93)
(br 78
(k 5 16 0x25d41314388a10a120c27c750338ca5143a8710fa829522529884b92a5444881d4a121c3c88d)
(k 8 27 0x5916d1365142c88b30a0ae428690594949e93125a948cd0ba1928e8a283a1926148ba0a1223e82461d4c91165f4b492525a4152928a4c46688a122a485046489b11624c8b84290e5092724a11c6693923a4b43b902272564939232921ec5189325a12532406f24c2045085725cc91161169198a5f42852d4a425c6d19a24a4185d1291a4245550810e2524a992547406712ea394f24e48d29106564a492b2de5550f12707d19a50a0a0ea22c3ea621360ca4b840a1e4c4288570b21ac3d83d14228c2e840a8a415410a311651448845a1e1165096f2a626c15c83214a905494226cb291d12e1dca687d092324ac8512a21c45346490246842c142929191610321f48c86920a6445098a948a49192da554c89052e2102a0a8a5e428430a7a0fa988428ba1021023e99a5483e8da1e42a4879222349f0a11051cc504810e24c44390f13e24495))))))
(br 95
(k 7 28 0xb189b24a59ca9a521b4458970ae1bc3a8b48650ea4dca0971071324a29192928e94d0f60c713a5151d2a421c5d0712342524d8c215a1a41948d24425248a1a103474ad9710ea24e9892b1cc292489250ad3248ca2e2544fc4a491ac64c49594730619223452c931164ad5312a1ccb985720645ca11450fa24e509da136464929292ea22c87850a5a4f49b91728e5242a493a82545050a7050a464748c91732509)
(br 86
(br 118
(k 4 8 0x93092a764753714548c2852713b46427c9d)
(br 100
(k 7 24 0xa204eaa261c590e2146189371151a51d03a14ac28492b20714755d08a1b454852ae2216474be9550a24649ba4e0a08e61f49e92354c3586d30a4dc6107911a2944e8830d61f4650a313a2522b8a922e42ca12de0f22850d)
(k 8 23 0x24d2913e15c6389d09f1063a90d1190e24fca38875944a5592a625295866a4a2629394b21612e0514c44899a9191706f0a91414dc8d25627c5147507611a3e8878ae5c410b2349b2626389faa62324e4ac8712625444f86918e918362348a2668488468e64384990f2751d14110d4c4188610873340c2495311d44a50b22e11a9d8711e44c4a89414b41642f227e98a82564c496523a58c599274dc215a30a326c5041e449a624749182b90a0c44896f43cbb89889152c50427d310c61cc818a0ab642cc708b98e1445252926e5dcb282ca3a18e369854b425c4752d0f245493848a5252418ae225a4dc8d0948c698a9b89b2ee514638988fa49c46967166126a5aa65284a48702c8c72564dc9391713b43cb88e608d22c43a461264f8399372721d46d14b20c59894a065289d09b434a1)))
(br 89
(k 8 27 0xe6508968a1205091494149b8a908120a1142d84b0ca154b09310f649c3c98a1424c4a493d22a52caa883109314910a1122a083a848a3a2e8b792a098a464e9093b418a9393d12752c308912624ac4f41e4a29710ca45ccf18a1028299710960d2303320a9d887858c41a8254496a6e52c3093128a4984994209f1e4a72941cc508a946425c2c6a995d2929b99721214a9e8a70f6454b793109ca4627ab194924e1d48e88298a9496b09f23a2054b14f20a25c308a151452d3f22e0e22843713d2728787309493e29ca592712e45d2b0949421d4ac88907f54ca691d2622445498714a2529b89522a5149e8ed4ec1122b8730ca8c840949434cd)
(br 134
(k 5 18 0x4b49ea4640c499552a25244d9372724c4669450fa25446947)
(br 98
(br 82
(k 8 28 0x2b92e1634ec245930974744757113b4c49f92613d24c2313b14c23aa3a462b6b784b05f096244938731ec1263c8c6048afe1f4650f64b42586124620444b0613b24c8e98312e2042996f26c2764ba5617325c91a1602348c871411264ec474498530a24949e84ba8e828910f22469892b54c12e5144a9371021dd230a654c8297724e2243182f89722c958b608b0da9193f13a4c43c8912c64ac3394e0f21943353740c4ec49d0f10f48c8b887a5212c858871091d442c9b04988b4e44b9990f219824c8b1ec49ca709312e29c4a90f24425c918a74ac27294a065084a4a106d22c2888704626c25c7520629c1d8a91122443486713a1f43b93e04a8f22824245915207c972c620a9c89c8620ca4889f13a51815d4a491ac243c3a93922a474614368820c41942916117cd49791124884a53b4dc1b44ed251642742b9252da4f4b09375444a4248573525442c9795c44a4a10912a44dc6112940cc9)
(k 8 23 0x8114b04548c26d373242b87b0b640ca28cd23a2464b9310ba1224289f25a1025bca10cd41441495049850a5a51485887a521263789714640c9b12d4c41d49f99a1361f44144b9234a42d8669424c42b8230be24c8b09391d1469f93d2464c4a28a124449c4eca990b07a0cc1b88b24c2b83e98e16c24c5f0c6334a2897262338388632464c44993a23a27c389411314645d0652a61224143a917116498458de1c43e9031294c4519230b6514668d254873))
(k 8 22 0x11d14116437919142234538378a7a0617929d6309f14a5643b89d23a9184d82ca3a41852a621523498e19a4c4508e220a14e5292a1ac4a4564648a4a0a4b44a8828a54f4324710c94eca90a154425d03054a4a8e89190b0f213e509550a2988fa14a13e5089513a4584fa120528b24d95509c94a1dc3788312e0ea5098e1544485292a22c2847d0be1ac849261422620c72956112a0c28c85103e1c4a084194210633c989470de4d95219aa88551161e42049d2125181ad1924443873)))))))
(br 129
(br 134
(k 7 31 0x4c48c9690862143689709b8ca90f19b2acbea62554751225683a9462c68585697e62425c4e9252aa2157712525425255ab213e5385fada19a2e96528a027d312ad374441e54d1352846787b04893e6289a9862c6454c907b2044548d)
(br 146
(br 102
(k 7 24 0x52a0a27e57ca59372466149e9192665440f85513e558c309f1e45045295a2161522052322e524998a72325088291708b48cac8a314e30d5b0a912928433855a4630c3da1e14a8a8524810891052854155415a22c4794a2842b48712a1dcaa88929e9880d2204b3a52b195522a4c561)
(k 8 27 0x12321c3246319e1d4478989562468a8730fa2fc8c891a1e1922a448c878a72ae4fc438dda822ac5fa6221ea48cdabe4e5292aa59456c85a6a13118e528c953c32450a2e2b2409050a19732cebc85598518e19e50caaa7e48c510a95142ac81143464144c50ab9495048c9854a41442a54152cb2852a1627e998ab815a67a82a18a90b20ca8291918a8b843852a2e61499923604185295292464d463894a66878c08ad14331c7d0a095a2a46386394a1f4628622c643c5488b232324294ad0ea1523e8c5266308a985fa823984e862aa21d54f0ab95a5f42c87329e1568787d10b31c2822a45395a5f8c54c51d0a0a5242d610a9a0a48c949172ca142b195912922e1dc52959136408b0a6a2d24fcc294f1528e81dcc914242c82a821521428ba320a10fa474a911d4a48a95143c28c43891a52988214c90a92d25643e9530ee3a91d2fcc3))
(k 8 31 0x244c931657d450d6544a189f0921e4b696329e192408222a28852c223a48861ac629cc50da23a4684892910a2c9521c42a4890652b4244870852fc2b4730a928228e8ea620e6b7829cc518647834887a3a6389c92a14651c1bca91221445147b21e4c43994f08512a154812de31c538ad2842862aa5153f2c631c398a1a8e2ea988a3a1e8e88f15257c3c8a112a558505294dc2aa474ab13f10e9985106d4dca185711d4c43980bea29561e5291422aa8280da8890523a558a911e1649f29e14e628508f626212a548870f619c8e90f22e50c5698e15231c56ab62464748910517148c628952621d515087a6e6249e9410a24a4488410a9224244a10e62da505055342a48b92930ccd)))
(br 83
(k 1 0 0x0)
(br 133
(br 134
(k 7 28 0x33c8d10e07d25c5085d14618c348870a12343693a2fc2854d0af2448a84892a544429290a685f84e8951dd590ca5792b25221441a460972fc93864ab229a4d5230ac92e96929155454c312919228c4d85327c638578122ac9512bd2312e5682bc7515b4d5310832a24c4bb8c70f6514a38c333409395b514479292564d49c9925782bd270a217ca896f11e24c4a897266468a31863344d96718e88864850d2948c2e88129a444c5)
(br 149
(br 95
(k 6 13 0x2349d1451d458c8f12754c34848a3a122568508ad2461ec57a5244425509129282474a989111223c568a128e988c7)
(br 100
(k 8 25 0x28e49c8b8632bc9f9230918a30de1dc209290c645caf0a528256856ace28230856a4e2529fa8a4544a491a3a4444a4568e20971891d4625172bc8e9150c64448914105717151c8b91527e579672be58d6f0a124423c4f95515e194ed95b12370c519330da28a9f82b8e2246b187723a1429391530c49c11e3987d27e12e6184ba46244af0c6214b38509461dcb89170e2848529570ea2248a93f12d212122504a530e2049715f58c1dd270a52b421e3b92327e2a46328e3068e8c291545cc5)
(k 8 35 0x26a314b6939109584b89532c60fc9f93104ba8a4c425c2d28b94f294378a311209c5484b8ae14556d8715a4c4294c72c64cc2959313128aa388ba4e0a25b4a2a7e3729a88d2842046294912249c8493115b255711432d220c488a318e1fa821a43151d14918c2a2584b894247431d3111a3a82624ba3a11aa0aaa28a17ca888d09f0951612bcca9311511d43fa5a2749c83a95228c42942454285350c527e27442a5218a8e85093155444a9a13630d110578b0b56a786184a50925c5684b95e252a28632f2234aa8a2a9a2a28eaae15e25d5312913555c9fade14f25d5f14f27e5186711d51c284c716f4c52308495129a4c44a97125c3f9111671864d86f0f6186408528ae152c381869495129a2a43194a4784b8cd212ab826c9d49c27c3887324e5344a9492625e4aa86f05723d3506150930c8a95b29a334b6a2e0974c44e95a186468398ad31d0f)))
(br 80
(k 8 24 0x12905298650d572a62a64a4398a32c257887a7226a6695f14f52412a4ba660754d5630750a52464b96351453c91a8224614355caf2da424619772665548726218658caa81aa1eb382f9670fe23c498a31521cc4d90931c28c4c59524669c87a8e2b60f25293118e2be87a4e0af29487a2e2ca28e50d410c91d49190926296826a9896d28a224ae8c91d42bcad0da1ec42909282254bf05193948c504a8a8617b25d2915359c998c712351c8b85298549d05)
(k 8 21 0x2b4c294f1122fc6686494325a11d2724a5051920a24b5435a42aa5799e0c9294ad0a386f286208cd15a4b4311271574a46794743c274568569125f8649292862fca4a2a2ae53d230510734745695b1863353550414743ca8891a3aa094525a49c504bf0ea424c70c724e51495025ca53248285299a20ac09430c923c2a51d12d48c4390917e30851d2325a18c59c51c51d731294cd951b95dc4d463246879410c70af2fc87087a5212e9c9472aa2bc5fabe21e6782fc7549d3104b9412b6878b094113e23ca4a0a254a2862a4620a48c89093891ab652aa612325d51097324324a309d03b95325c66987246194548fa246a083289d2544a46f0951e450d812bc58419ca90de638449170b61bc548a533c81))))
(br 135
(br 134
(k 8 32 0x15a10a3c971116544628b484880c25599a9893e5549c8732ca4b44584d98a122b8894aa23a866b1209f4c49d1312a22447d0558ea2b81dc9125424e9499b3125451712933c26ca10cd1ec0b330631c678932e65f4b3a6a0f6508ea4b49e8c5292848488b327a5246389518a1ec255091744244d97e26212a554b324e3346289b27a524ac89f30c2844d5093240591d49d09d13130c42955212508598fa3154d05d45587d24aa48c919e59c4593712e27496861a12949392a2554555590cd51c4a89b20448cad8811865344e4a10fa5448d)
(br 140
(k 8 27 0x1661228e848aaa5c4a691104889724cc511d29e5d49d87331633c3d96d09a49434871112554810ab23c2b49f0c531c1364a4ab16625ca108ea2e4444b88f2fc4741b4c50ba6148aa6222e4a82c64993324e628a69562044b8c90c54b44a4ad09122e25c8b06723426d4b12d53ca90b31568482ac9507925c4d93113e1641d4b30e20ce8e889058d3b2a44a9332ea1a419c9f3142a858d292b4154a12126689484acb9854a9e4b85d30e59859a4e26c45ca1111254252548f63248a85497e234c3)
(br 149
(br 148
(k 7 29 0xc3084941294d99812ea4442956d31438830a2b87d22ece9812da524599750a64dca10c327455d6308b98634834a7624a24a6286f29e2ae3dab61660de6192218530cb18692464ed3d09731c06758cc526c56c1a49d2a4284bf0a109f12e5995616d20cb186912226cad05718e56d310a526214cad8ab26e1864c4cd4cc0f64b8c90ae2ac5493b1361521021a43a93a334649861dc7f)
(k 8 23 0x972ae13130c751364dd6f274af84d83f9864789b99a53425c9b94d246558338572aa25c989934ec4445f8ee0734ec12e5b48a8a90bcc30c317d170a094a16311a27c41b06668860ae9389a95f31e49c8ba66008a5994a9d8b798616ca589d85657d1735653cc38b68b9a769b89b05aca513e69d3b0f6654c794f21230c3b9712465356308126ab3866a6627656d3109893a19a5996d2122ac25d3b0ee3f84d55f2764f48a8a6ad656c2b657cab93b3465ac968e68b85597e0f62b93749d61055a76156668770c291729a508e614c3d88f11711a41839a6249c888179362fcc7))
(k 8 27 0x15631c9b95b0fa2d215956c5656349c9bac228e988618dfa6233cad83e8c5096524a793d51c30d1715d60c2a2a58b315658d7b03f95b4c4a14a4142938e62b62b6b188912a2925689bb326143393d13761c12652a8e5dc939392b224e0f2a0a2e0f29882ac4347445c9495230ccd15b07f0934dc0a53345fab6a38750ad33c6488eaca23aac8a3aae19a1dd4f58c614b49862c656c8ea4e2c64dcadaee4d89b91717d4c461ae62521674a5591312b25548a95b4dc9c88eaa22b6b084a4cd5245855d054ace678c927a20a93a6613d52c52d294245449887f10a2fc5498711631cb18c913a1ec8e89b2120ae3287315130ccc97d051504255614d42a22c24ba6a4745dd312fa61ca38ae98e1028b86113550523))))
(br 139
(br 134
(k 8 20 0xf21c425d3905fa8a28e9182aa5a4dc8c9492844d4510c31f44d46905791a408918b319e4543ea5224e0f28899a122254a29431064b4a6855885286938bf5b425a9c894a8eac830ca128a4b4a493d10e24c8c84a9562fc6697719e564a6a1228a12e2de564ab973286468939222b240925142091275092bc1dc4b99e0af48c8489728c5dcab071454c91492724b49589d28e2841444b992075284938be1b4349150489063d9372ee6283a85791549ca28185273243246d16633cad)
(br 140
(br 102
(k 7 27 0x1d40d6558c30f64e4a494729a5a51d2a21dc9288e98a28e44861089282468598f20a2578a88e23b44dc5596f4144e46289d95e1e45992b44408f2aca2a221ec6288896651c9514523a41494951222638315410b22a4c89492e22543895a12b23482893252244a1)
(br 99
(k 3 3 0x18a2a4314ad)
(br 132
(k 5 17 0x918952ca1ac4987b3165f4b891d30c1226495611e628731052cc578ed)
(br 97
(k 8 31 0x9d9390aa4b4812a2284c09770964f48887714621c3d89484b82ba466492b0974748887b0eea29050a913f25a1dc2a911204a89061669387912923a18b5146490210224c958910f62cca906520c5047920a4283248507915c12e31485204c59730ec10228482952544209270aa474438770f22484cc671421a43d90525a3244587923c2a4710811421743a87728e4a8142548675144a8870ee0be4791a12a3984784b8e65f850c5fa8a2544792520a5b42b87323a4a4af)
(k 8 25 0x1025149487b054849c8d276144ad1941d87b0f26145f9220ad10a0c4379510ea2bcc2922204244a92d2674ab0ed2e2584a095b2460ca2b4c90ab23425caf0f62048708eaf249cce88325628c3d8e613f2b447111254444408950f25982f8ed20a4a4b28b30e61543c82a81bc5f0e625c504ad0d65a49ea8a11a488a0ada5c4938a0aca494235051664a415ced2bc5147b284192578a10ab2447689708d1ec244bf0c920c398cf1262cc2cc9523c2cc574b08c94fc3253b2be56cb29510865d49688b11d28c2a89e8d24143c89509215c5083495a5bcc5)))))
(br 146
(br 80
(k 7 21 0xc5294598ab0daa089d0a552424ca93020a530c9385295614a599731122a4811391543245295e0ab295350c91f44ed0509c94a414cd1da02a47530c408b310e164628ed12b29466a8a28a9c8833165949e9614a41921862ac438af17ea08932f650c76a8a5dc8296526a52c9caa213b166514570a556c20c930661ac3e9890de274578752523b4ad)
(k 8 24 0x2a2059aca3256111e2bc4e9373361ec5dd4525220c668c32948e94306487956456432551252a28ab1514ac5459116749c25ccd0ab3b48e8668af4144ecad92b28a2729194909a2144e8a491252c294830891644a84998a49c594c36048114316128e14a5695621c4759328a15ac189fa9614a4a52306695612e9c93d0f25989b91d3142a2a1a0a28612e9d8790ad51459043873474830a2a762ac3b87b0de1e4a58830a29586691d0c42b4b097d33662cbb887156564c69394b42b48e85928a584969672763149c92b04495659a4e10228a5849720a4a4c311d20a5f8408c517e514cc8a91864dc9a8af0c5274c90671374742c85293723a2bd3b2560a95b5290a531cb08668e61352ac871472562b52312b20c2bc294a90d62ac8e87310e33440a8a055a765288f1064a84ec6494a12e5498a13b11e529474b423aa3a0a23a5f85594b28e4549d939256938b092b2b2474c310541))
(br 142
(k 6 22 0x1645991512253457a562564493b26e5cc534c30c56142cc7d141296408409372f2a18930d633c4ac62a6625638905)
(br 172
(k 2 2 0x4dcad)
(br 102
(k 5 15 0x505491a326a9e8751021ec214c31373144dcc713b18a918504a10b21d4aba1229230d4b24e95905)
(k 8 32 0x14211e64c2c2a89390735bca394222418a2bd2d11218a9d850a72115450d089129a144b89812da20ccf9432be2fca12822e22349d8ab32476a921865247d14931c52515222296525294acc589a94927231c4589d296624648224429492761d4c485791a3b52b1411a5450cf2443e84ac914544ad29193314c58932b45257712921c14d4b4a38912be50499a925b46297d31631ca192320a4e48892949c0a292d294b995f5c45588917e4ecc49152462ca9b87b0c95b4515950e2312a88544a524e6049b8c35040ce93a9a0ce2ca9da6a14263850a5214a76861a229588731624ebba7a0a08968c92949388f5844496f18e192578a309d0a51925095606194a648a1314a18294204ca98528a1d4648ed5849a8c72845146398a5bd8307b2fc5bc30cc505198a2b8ab15e5e49aa460c525c2f9271125b4508a315e2fc63b562822821d44094248d9712d1430a5285411da2fd494ad09)))))))
(k 7 24 0x19a4dc988408ab10e2148e89315a8c87d0e626c19451cab294b39572961121224c44f8951021424c4aaafa28c999870ce3351914a2465795349c4648f09894524e4dc32a464ac409392922349d06515a1f44987b28a5f8494aba562bc938914a4244918b0aaa1f4b88950e24c448d2b19a46447a2a15e48d2d0a30a08a52b64a45f97d49c49c712da15549d3b2c24f44a95616349d190ce1dc5989723a8484f8b31232bc5f91d2ca23511))))))))
(br 100
(br 131
(br 132
(br 98
(k 8 26 0x14a12e12e49ca5274a892535a394474a913b10e54523061561294a8a2e2b61429195129e4fc9e90f5bc56d5d23214ab892106703c9412943589b0ea2855b0aa1241ec4b93a09fab652aa214a5389f0ae94156c870711421e84395d1411e59d16914614a9f941136545710a92763e854a4214e14e9189b051abe49891b3e2463584847325c2caad9572f25b49e9672464ad0f09f274914a418c518651292444a55310f13a498548fa15c398fe09d5043d87f29e4fc9d8910fa26c11d4a42fa949526187d0d23285485213a438550920be399730d625cb794b21424c5381ed232842f88b8d244c27434aa63124a412321d61226a087515247442851232329712425e848c50a8227c3197709d30cab8a0aa614a3d87512924452c930e612e2c661a7a05f0f6a093d12e1a44d89314a538505231fc48d1916149417c438c309226c3993d24a24c3fa4216f18661496a5652d3913949d0d)
(k 8 29 0x13e14a32a1a4942b6a089c9412ca5ec3591735ab09850a14fc9d0ab4ec1425945393a518adace53c1f4509520fa2a57512d07d2ac7f14f21a2a648a6a13922e868e29482569493f2756d02ad2926a43ca118b1f44894b2825e4b6aa20ab17e17c5289f284488712141654a47d18644c9594b18b12554c25d2918628c728a52742aca7061a525f8948c32c64ec4715b12e574b19530d63950d09d12b2848993b2c21c452a2e1521fc31894ac25443990d14629438ace9e82fd3513e4ec3f82753d2ac9685194e5c4909132a616438951246474409255540811f4a8a7645ca693525a1649c86b13543490891a82244cf0948912844287f0a112e5cc2a94f25a4fc8794b22648c8b93b1224e852c8729c2824b48793f22e48c8993b0fe4e88e10d142275292e61444094b276624bb8b259c0508a327654cae89721d295849a83da4a10892ada1148e8690812826797a1ca21519))
(br 97
(br 98
(br 148
(k 8 29 0x2b626c9688708a6041383d36614c8e903232504329272c62065c4ad93d0de2daa092308a5690d0a796a434938492561bc9199113e4f5210ad1e41884105b48127c4d8a092e4f424eb689f00a1f43d90323a388378670f627d212a412eb089d8b212e8285b21e48c329412c612e9f81f0711541894a0b525c5689314a18c25c9b06209c3293a0aa25c2d92713e5d4a88713521cc4293f14a5084d88c92e2942d83ea1e1362a8790a92143589d142216154a889d13f1bc3593e2323b8872464881dc498a925c378650c627c15a3891d12e4384fc8e85530225c3c8e2484a890a059154a10328de434438972464889b073274a3)
(k 7 18 0x504ad1261f42196110f26c3781c54110e0f43992e0b554c770970d250825c9d0ee1c44887d29448c438f61530de4982c8364ac0384321613a2b96f25a5184e4859022948297127c28c498970f621ca695309748d0d08e94d2048683f14218c8b9054841369d90322a5444f87323a4f48990514648d19))
(br 140
(k 4 11 0x17921a94849d292d55b11a276c592644c91955)
(br 58
(k 7 23 0x27410c3289e9292742a9421422684e95a27aa883eab22042c82745f9750a64ec21d630a124cce9794a41e8afb5240c328858d2142528a9afa9289e842942164a98e224a08611c4e9870d240c1a86d2b41c5610d62456d13555449c8588d2b213a499352e21c421c912e6216aa83794643c21d2304ea524b9174344a515)
(k 8 29 0x15221448857d272de4b4a691730e4143c90f23a55ca793f27654ca880a920c50867122b19515c469c488a92bead9470f20ac4749708628e5184b86624a378ada2e1421bd3b03e90d1bc270a314c6750f4a48992603e90d25c5188697e1bc25ca123a17e9383784e1421ac93a76142878af90f2763492620c7312b26a48ca094d28e2a2ac82712b246ad94f1232169391d048a1a8a93b08aa82a988a850aa69285190214215a408872f2be89c89d90f0da2343d99529a5a44198b2f21ac8296726a494919552829e824cbf122214a110e142518869252464e44b848a6a5a854902b0892a062b608526aaf95a24c4d85690d20c14a4fa1e1265f83287d10228c5495114c21a56cd99355853d05aa1a294519221272fc878830f640c518a9284474408b527a434974a49d))))
(br 137
(k 8 29 0x731422b49d935292224679630c512e5bc389272564d4b09211224f45087d1a491aa661c8182c97e16a2fc9b13e2f4548a709f0a098a5e49a926294244a113b2a45f818a57d9d2f22847325c3a84ec9e936aa96109b13b4f4a70fa20a4554913d14c2b4214c52c25542987b2921f42949b13e2a4cf0c511225cb09492aa2843e85320481a6e0509511128295524661c5489113e57c908cf28206f19e398a92424daa62f45f8a7366858185410ca282408568c521e49c9d90522a4d4690ad1445f4544474e41a46b0628d226d3707355448c2f53724426aa4ade0a21aca4ac2282544a493524a9e8c38349054f47d0c540c15c4b83110a1f4468810f62a45e90310e5093a0a920a2449d92313ea98a70494ad20a48d532922a4850974f45e8bf5c415a2761cc5691d314bc8a12922f45f89e95215d372aa21d19)
(br 142
(br 98
(k 7 22 0x811224ac205530ae21c26c530910810c22449b14e21c8793a2ca9185289128c24c518a514ea882049321e28c7295925a6148597325621c528e608110e29451937585210731f44b851872a8226e908a90f429c274811472a4c2854a4248c4f84497a1f47f02f56115254490a72818a58b292648c8197d27e28d1912d03d2a2ce89d07358c25a4ba060de2989da1e27e5451912d4dd29)
(k 8 29 0xa39360c20a39361790e6448c2a092d2d42d4490a386126ca93622c8bf1561443588113b0ab93b13f40c95927504b2894a0a48ca5a4a4548702049b1944d06b6044949494d2964fc9b981136ac8a4aa21c42ac9b92221e1252ac43d2907292524e4fc890a24a45292d674205372f2a489b95226a6050b2462c2c585592224a5f8711f413b21c892461c48594b15254c5289b26e9c882a421221f44fd210cf544c58a92c2aa82cea88a88b267828243a062828b92727653c958934a4206949351f49b88183b887274349022522ac35b221514a4bc80fa92b28a99510b22a2819852568a8c5a4222a14e8185599eaa82a6a4a2a4e4908891021ac3eb0e0592924846942cad1292aa27620694b161a4938a3a464dc4d94b12916519))
(br 147
(br 82
(k 7 22 0x24c711225acd989d856946878bf10d20c57d211795044354b12d4ac28cab1051f49b8525412b261cbe94d26a52c8293926e58433d252420484591e4a327e1ec3e86713652cc51294345049d16d2924d485922a98a086292d4ec15cada522c2828bb92208e9c8879372965350d58c24ca593b20a4b42b8ad17a4dc5589f13629c24c532841f46288913a53cb19931614b43154127219e9b93b05528523)
(br 72
(k 7 28 0x31429c46853a162a8434a75744dc9b0a713f24cbf0274bd0be214a593b6d4248712c219c3e82919e224ac9392821944daa61cc0cf4dc4e98a4084a4af8ad93b4dc9321a42c2049ba4621c4648326a5a8a483a87326e50b120ce4f824d5d0b18ce0ec9e854d5d124c519e67cc48a31ca54820529135454554cf1414f459450aba27c17ca30a11a4ab)
(k 8 28 0xb0a524e49699e1ec9a8a12322b6d188d12909c8a854d77504454bf1a3292a58a704e97764d3d08695314e67ad6276c792b0c52821f8a087342c504518851522d48307f0a926e4142a52933c504b507719e3884e8ce1525084f5375dc5dc270b0a76a58c394e15d4a4bf58c33c9c92b2824fc1f94b26a68c33a420934a4859650aa1e48a88911a33c3146795a29c8693e19e4e49094123228454ca0921314315230734545f891a7a292868ad853a4618c299ab0e61fc5a97f2f655cb196b12d50448c7b0ce13a1fc4293e10a3e89b15b24c1ecbf4a427ca592b27656c5e8918d22328a88116d27a4a5412ac87)))
(k 7 26 0x282454b28852ee5348293d2e652c9c92d11a54c9a89d0498a3315252922ac4941ccad94618c3889159c18aa0a2e04fa526284ea8252c55a462524948b89f2842c216aa98de51c3e8a524a27415b24c9698729e33ca39193125dcbd951272629350d2274468399631f50f14927a54ca891922ea583992e2564944d48a951296c194725a18a8ca6e13a3064653712e5389e8910fa1a41f467aa6284bd89f2ac9b))))))
(br 137
(br 103
(br 86
(br 144
(k 5 14 0x2aa9b8890ce0ce9386f0a526e4b82353724e3984b92621a4dc9b07321c1cd351372fa8e84d8be9514dd17)
(k 8 25 0x2a220414c9f14e17c2bc8d10d294434a889d24c47487038971204b09361125c49a89762422e9288b95f2b22c214d0b2aa968a8a722b29984083093a0e420ae210245c528622c232820487a66b281022ba0a194c79436044953b0a8a8a8e91527a1174dc7111743442c3889310e454c3885902938b09514d40a69b89f2164344083d09baa26046923a28a9226e07325c6b28a2a46297146425c16a34a1a24c4484d902112434730352a41a49d08114a4348c93d0e61883984609f275450a528a1e426c812466288e8af13e5146b10d10d204870ce95127a27a18a6e2c24dc8109715e86843a3212e2bd450c52a42049d0b44eca991524a1529e84b9332c649ca98870dc314b3aca0796253513d216b0843444ace0e89d95350c15c8686510225a498d6079434a516126a50c3594e2084095128a4d48e87955541))
(br 98
(k 8 27 0x50453848a8a5445e8529121e40a6105090ca22421c2d27a1f41893a10c4d848c9161413aa08b20971772444d9172de528310bba9e244a724ea488e84f8750f621c48933246a88a214e2e625c8489b10e4e8750e62248ba2224e43d0d15310d17ab78431c42952108713642c479530e62448107d0ea1b40b8791121640962b94a1cc4f49b28a07a90a6e0912de1d4a7464378424445451f43c86f1024f44b825c9d0f21d49288120a61c2394126c29296aee28a4cd1714f15c0ea91925102c58848e207a9084794a0ae26d5314543c2052706911e2424d8914dc45c9b90924e474a083a9650f6a285725a8c9522f2164a994f1360a4288750e22f43d8571262043992710e154a888912e42825c539222244390321a07d1a49d12714cb5)
(br 79
(k 7 18 0x59c471f49185712e0bcb78911361120e2b395110d25c929211021ac4d95e2664ed0f05486b4f4268590e224c4d86d11a1524288694a9b82049d5dc4350305a56127a15ca78fa4dca705946464c20490a4a164178930d64648f)
(br 94
(k 6 21 0x4b9120d2224a28a70aa4e8438730a2528750a723426e3b8751122044347324c194a0a1214a2244091e12e28a40c8e909275110da12e1a45a85f29e0f45248494e40c790892141125a8d62442d5190e214a1c4a9)
(br 90
(k 7 21 0x49c9284b827206224aa85110a2c815ea08a74344d09714e90821c8114a3284b89bac23883087103f504358851412045316f26e434298fa0732861f52533aa88448538f624643a220ea50c8e9330de1ec25d792aa8c84b8a1955464911521120e68c82ca1a14e408a913a14a29861d491f493096a821f4349690a24fcc28912a254c1f496a9229244888a720e6909252322a53d)
(k 8 31 0xa908681148110d0d40d541494af0894149e9350ca0971144486509a164cf9734449d0970f44243e8f20ca8a8275112124545d0651540a24343c8650be1542686b0b28883122a21c408da01ed0d0d24ec7d3125795306549426959109544439430d61522c8890f20c49c8ea21a15e06e8688922aa0857aaa21a9e85510e5448e86b0fa4684b84d8ca308449090c242829d0d15221c4b86d26e908454970fa3880ea579272869e87b13a234cf85512e20443922040a4a3e9392225044888d26e4781c44b87d13d544a1839a4a57886a425143089b12523c4894a22e4981c4471370d42c8930d623d19))))))
(br 133
(br 162
(k 8 26 0x1172b45048b9572a6604ac93d29262862aaa27ea889e8ea2449a84b5092822ae5044d50945c999425cc2c2968a095a4f4a8abe28614aaf8b8a12928b09414345eca996324e9c850c9fa2e5cc3a86316957c89171092a92b08a4aa24cc8693d1254e49ab0a18a2aa4f47535a59c49ca913d18cb996d29254cc289697a24ea793926a4348ea2210913a17a868aa8864955f2a655c54c8107715c55d4f0af49c13a8495754425c8526a56416d4115723c5848893d112564a88aba821dc5685397a4d41ec8517e10cb7ac61532e2aba7227d2313d1428289c90512750515)
(br 134
(k 6 19 0x17714a0b892e2bc2956955d3909717a9085296a12eb3895a6a2929992712117a8a82f51526a4884ac4d9352f64b9392c6294ab8528c61ec169332a62445ea8231e6e4af92b0c54f4b78752ee4d493a4626648d11)
(br 78
(k 7 23 0x15a28292848c4f8852a2205610a25f42842892e349550552468889112516127a348b515a3e84b91714e1b4c516161448ca091122454c4f41f497085224939671864fc692220c66289e96a555690610b2504a50b094a48c295410e64d4998a62721dc0ae1f444ac25546292e17e888a55bc5442f541454204284629250ee15c5c5690572fc5e92e294294651816145f5730c514c8a82b8a8a2a49c4095a22549)
(k 8 23 0x7518a2f49e89095a504970ca2fc4fae209b204498bf49d5314a0a125c9387d14a26c3b8b093928227c468b51225bca4971126408928d617a204ca9873525687a06b0ea24d7118a4cc8b8bd6cc554a0a2a2da4484988114e0af54c892862663e82f4a10fa4cca1935292294bc8751948a8c527a348579250d614a4945e87d1d455c53985242184b38a91021225e87d20a24c2f54922e24a358d22be2f48298a2da57c388a921261445cab9511366146922227e14296a921361b88bace2fc338908fa1dcaaade1232bc2bca71262f4b48ab9173141d44fcc554c4fcb49530e6b3ae218a8a84b8bf0272bc8923c54c53))))
(br 98
(br 138
(k 7 22 0x27629cc29330a5484aa8bb8e62769b9672922565e843a3226e44852a1e2146185e8448c24844eca52b21443895a25654c9b9212d4282a49550a54843888f0aca824acb69552724e89101ea6e4ac9996a6141c4a72fa8e8878a54344dc4ea4e2e24749992716a52505)
(br 178
(k 8 27 0x2e24f52313d4fc4fd79514aa94912b614a689313b1cc28a9f9854cc51488b1628a40843aee2668292523248413f4f4ce9520a74f4428da11148d9111229427a8292e21c4142a523302b6855c48c8723c82b0a2725e8731394ecac895aa232e5a4bba9225a48c810871232f5210a4aee43d195bc5f430e51551524208910e248c53d192428e8a2a4e09325caf96f29a0aeab87510948c1bd052222224d8cba4e59d5301a53b1020d237ad22a2a68a10ea5dc444a91190e64b45683d24e47434a0a1524146d17748c1d48e9212be5348197729426c5292306c4f4a492b20a5048c8c6a42136294a912d1b429d230de3189183195a2844f8970ea4282857720a48434923152294938a72f537031a4629cb988f1261d44389129214abb90930a26d0d)
(br 153
(k 7 19 0x4b5492720d28c84b8734441364e8f643c1529f9172b22953715f1772229b8813264ecb88bbade82817a8ca7e2949d9715044dd1d09d89d1362e24dd1714125c3d8a714a9f93924ea2888a1a0a630c45d0308e49c4394531257c398bd11728aa0855cbbafa478a08bd25655c9e8a29529b921050a228688696a4754d)
(k 8 22 0x4fc9187328a14211e88855d534ec918a293a27ca092e21e8686189194a5345688c90d5dca092145c43491921282938a0923105282bb8bba22222398bbb0a4641d450a7e5345d42a53f14a61cb189d2453718908b276294a68754dc4390d0a151450509123414a70a114129417a888f626e828af89354c3e88907326c0f64d8f21364084b95a30c294539771362451d0539024f848cad21425c3594d2462b4539192d40d25e82f0861e44291d16a2b51706903dade5284894e204378ad13b19c29d1109727c61845a3a12e8b88516a248a98590c3a5a48c1f5172229b88ba1214d1654509f214246569022b8b883d8872fa4b83d94207325cbd1751455049ea461115d56f2a617a4984483da462b88b88914c1ecb511125626c9ea9a2ea2884748b93f21e4dca795f0872244983d85723c53824d1d4ed4913b5044883e83a48c25c2897a123514829172724f4a0891424a527551))))
(br 138
(k 8 27 0x24659c3a8bd2421cd37206053035a821cd3b2ce5453709d48c3a95a282879712662aa5c56f121464276448610d654c3a89d13e5c44984497a30c8f1375f4276879232822bcaaa8a1262bcb886d21e234a289f14a1d45dc9d1194cc1944e94e59c91024d375253505a8bd09a2b4c495315e27cb79554dcab8a70e2484b89330a2246a692b1774e4438754342865143a99f0e25389d11224d270569555444654928a194b39350824cc93a0a242514bb85053b21a30856ace464aa90f2921d4288a2aa249d25)
(br 153
(br 83
(k 7 19 0x2221112763ea7a17e4fc2bd352ee27c9d80b47d26e234a917a5091d03093a568448ad204584af91d11d40d2508f26e8c89f93b27a4e4a08a4aaa5e49393529a415450958f64d4b0971272484408ad2922fca19252ce4b457c972aa55d0d)
(k 8 31 0x5145f9421ec4287d1862920ca8695e28a5485e8548bf11a5082212e5a89aaaa27c568bc87b2aa5244f850ada9f8508114ec524bba0a16d28a2d4c094125d3d10347427eb094911127e9b8868850caa091d171414690ad2822055917707b15a15ca12825545c53d1615345aaa20fa13e4747b136298868b0ae24fd250a6a924349fb0a2222d4d399910a43c4456123a4f4928bd2fa4ec525452240692844092e534a08451111f44787b20a17e328568e20d28e92509095ac284e91a12e1cc670ad30c5144091217a274910f215a4289f90d292194b504693a4743388514c05725cbd10a2d5190bf26c25c9f0c30ae5344d952498a493714513aa084ea1e56424c7d24a282308bb91228a2750512540c43482b261251374357759c2753b14111e8e8a092d4fc2747510d484a5))
(br 140
(k 3 5 0xb52ee68c4d909)
(k 8 30 0x15217e12223c291265a46313e564a49511423e94d13629a8694107e21a528871234ec18c5349d867222b288710d6fc4ec48b1211e4dc86942142a0850ac65789a9454944944888d05a21c4f94111e35892891a228289a886a464ec8294d2d41c45545447d48cb8875276272829452b41ec414692b22d41f4a50621143693b177142535090a116a868a4a6a17714262cd09431a4358b506a2343a8a72721742484d0a5184a683154449c529222e20da50925504186508a551414c3494f28a4dd110549454448688895e244528c316a14aa08a0a4a564429351355452302b9422462a4610974d4a885307d1b4ad05dd353164b4248fa5a43d9a9382554c8943342604a684d08a2a42086d2464e43290d61459430c0860886194254935444ac891aa229445c52a921345a854d714944e4ad1555353f27450445c9295329a4fc93a9224e48ca09256b45a8a4b0a544256a484e8da8884792648489)))))))
(br 134
(br 132
(k 8 30 0x18a25d230e628c244bd25626c9e9552725348c92110e26a9396712624621eb38918c30fa4d44195725c4389e95b49c43c7b12624667a5224649cc49250d230c3d9452ee5f94316f0a52fc5544d49715b09350c458a12fe23c4d9672e648c9583084992222cc51412743994a1acc30958b898a528bf24e146918da18a295ad0e515b24e48cc50e6bb85cc9d2525588109e93a3e80d662ab65e813a9eab618662b122824e49a93d0e267a2e1463943594d2461d43e97724e28414a4e897232494969832561e43885f2de48d432ca27c3d9212bca98a7)
(br 97
(br 177
(k 7 28 0x48a1e534a5366674c386b2b2515670ee21c3f89327254cbf98b22a56c43d272862be2c23a9712521bcaaa1624e95856d61322594c099f31a504b798f2be5149990b11e6bc9a9870ee266bf8872e64acbba460ea234a192b4642d511)
(k 8 26 0x2b228442d411224544394b0c509627a2729994a50c50d0b1594944d5471591022856912d266c284d445925504a3a2a8b8a49473325749296f22a5b49a87f27a5acb388b9472cea1a5222a09d45d414ac565191474840af5045a93d3565cd1723251cbb9491594d490a9a54c56499a060a6a664e965292052a2ea2aee1442f9252324544552943c28eac8f62be25a14652c9498a5748a97345c4a47f0455474a5030a593d27487b0211745445cc52a669c3f95f21ebb8bfa6642c51d2148c146ada221af1424ac4184e8c52164894a1fc918244ad94a2b4218570c615b21652967584144a315e14a4f8872a6117295430750f43fa520912946289310e22c3f9550a23884b4a1a462d45790217f48d111552468a8959154848c8579111ed27))
(br 62
(k 8 36 0x48d0b4b49387911626cab9252864f4a393519e12319e66cab94721650d4545c5a8919224ac3895e15e9487f10e24c2349f09993d25626d112864a44988729c42c42c712941949592526a26c2bc7522e4a44189314a1fca108d534534514a524629c9288125627c94956038a524d4ae89729424c913065cc50a1e216524498a50da14e4b92b21e56842d2726a2449b92314945d5915b28e50c9b94b0d24d4a489b08595ea292b0b543c43894b66246c394d1292fc4587f1292ac42c6d58c2c28893529650c569791025643089b2ae43ca392540c48d21)
(br 147
(k 8 23 0x8a8cf02348aa6619ea1a2e0e22baee26650ca108b9222854d16920466d47040867a928b9692b25ac52b120ad26d1917f58c51c7b07b09b33d11067a329189a93e26e13627c9c9471061cc438af22e50c5fb369482468786e2524f894ace564ad92b28e2468c88715e50c8895559450d212a622a2425789b28a22aa48b19232fc4552b0911368888a8e615e4846d1634e4454af8a125a4cc36ace22a56818c9095a27220c9b27a4cc5e89f0fe6785a4a318a1d44987b17e2d4302169612442449d0b526c24d2d048ab6509452950b)
(k 8 25 0x8188a8ac94d266092b992d24a08221855936a08a090210b14240c918b24942492e35242d112742064e8a15945341548593a3a84090b1425683aa7a09d45ca195b28e4944550b2c24f4888970752853909d0568cba162088b5041c93d0ea444cf10b2665349e9154ac4cc5952d3944cc0ca12e3b93a1265184b87b14617cc507726c3141253322a33c4d88d2ba6248708aa2e4186285fa2e3989f116a086294e2825582fc592bc22c1b44b4731843a95a04e8ca22d171495dc3a92212216945d4129a1229b899a924ac5688b13e625390438ad296918bba8e6a4b48c52e26e4d189b2928189691711a2aca693721e40c9c887246394578728ea22ca109b8910912fc9d07222c568250ea15c968a10ad29cac842c42d150ae0e456a825e43988b15e40c3a8a716467a6a528569110b22849593d0cf39519)))))
(br 140
(br 129
(k 8 26 0x678a73061ec328a12f2214208612222f5450c32444d87f04093628e329110ae1dc4f82b9462b43998a07519e52c5ea8ab6848cc330eb18b294714d062892488a098b2243da5228e2b9230fe29a48c5153f20428624494a8e2f42fc8729c087122a3a8aaaa3a0cf0e662a1e15e2c224452c872045089b057a3a4b8730af444514c353c28628662cb99390da4453f25a59491933474bb87f21e1d44d8cf2ac1474a4c34542820d54510a45490ade22253d37)
(br 135
(k 6 22 0x1644a4c31222f5793164ec1365453b2c21d45094f0ad12e618810ae186889173143684b8672a244848956137314470c318a2248f094a9a8e84cca913611c4699e18a30c6b11719e47509)
(br 138
(k 1 0 0x0)
(br 132
(k 7 33 0x918cf06909193b2aaad9435043a9792c622ea88b795b5dc5451d050862517286ad9632565ccc50b2a2861abe26c3b84ac4b19e5bcb994b2461c4ce92e06b2a43695f24cb293d0fe478bf15e0e533c810e653c9389f1561eca68a7)
(br 149
(k 5 17 0x9daa230c56d2d2661b4af96f27e28ab194f13e48c56c4695e1ec5387f)
(br 85
(k 7 23 0x24e27e479a332e20cc5893ab619e19e93945142544a693b0be2f44b88e84899e484928bf14225c285270be4485704fd3324c8711d0d5a3a33c9115e284d18750e624e9995b4a517048a2e9b833d4148c2669491d26c474475291365687f11d29cb289f)
(br 71
(k 6 22 0x4eca904ed1d3143a9465bc1528ba521cc4389fa46152284618874ccb1823a514af88326e4cc398674fc5ea2e4986d0f653c3f88917e29c4f8af)
(k 8 36 0x15d15124612e4893305750c5187117aac8a10fe33c4493b1175044f8af2ca12949c0910728be6195266cc49774fc518570de1dca89812663062044d92e136678bf17a12d204ad11a1b44486793b2a24a4af0692821421a4c30b52445788d21d175844a56d14d09f8b550c3f89f1431ac3d8bf94313627c5699e2bc9da5248d1d0ada52554628e6252b181ad2953c41410e2462464089b25a6196b29a0ca9d8419262345f0a925c2a4cf0da2242b6a095e2fc1869187292e66c5f88919e2bd290a10c528cbd0678c52a49186b0ee224398970e52521acaf1862fc9145cb98ada9e29a0974cca1a7e1ec1949999e2763997329e44491a3aa2808d2bccf10a24c5e8bf28615262a8a53d6f133286414a711d14328a3148e92909111d2bd3345c5156313e28456d4f24e29d37))))))))
(br 146
(br 129
(k 8 35 0x2bd0b12950ca99710f652c9988708b91225cb88a91849f855d0b48c9b89490b29d450414a122e0c49495e4fc8795b0af252918a7ac61849d0a7902ac87f13731448d610285054cc91877144414a28772a24d45451709b2ae07b55c9d09761425d6730643c48c6b4a427291ad20c52047f14f0972040ee4baae8581d4a1294216ada822464cd3f30c28659c43a8a554ac84d1411640af5054554462853caf1f42899e292040a52c18bf152624c79772fa252a49852ba4156730e19eb982fd3f55caa8948a25ecac9352c242c2a29f94514a58d3918b2ee28aa899745c2faa4955282a58bcaa60bd544a790b1362bc3e8c50a22045057730a5154316927e2a49a90b08253d65087272918585511854a533474564a2967266554a18a08ad184b6a2a0a74cca591726e31521)
(br 133
(br 148
(k 8 31 0x2ce5c43c9232c60a9284cba122122bca7145564514671330af48c9c9022924cd610a7ace4aca1a3a28a48c87a8218321e6acbd93926ab493330a58c3f94914356c56d610975048a9862d218a1f450ae25e4b08530fe59c50d8b14356cbd84084358c398379360a6a98b4a7a5242bc7b0ca92e4f43ba8a26a574a496d0af424af94513e274ac8a918a528204af29c2925791218a998a290933c27a548ad8b52d2528c224650d410a099e43d1d1594555716732655c9c9352be28aa197b2e245450d5914333d17)
(br 162
(k 7 21 0xa08a18632e2234505232ee21405aaa93329e2a49e9792866785088f112234752bc29cc50205432bc6289345c2a440a3a22e8a8448a10ee214a88730ea52825c54a821d4bd05392b2ae6549e90f2850908b90249cac94717148cca91d14a3e8ac891a3a2a6565091095f4474959752ced888e95f2b2a882a43994aa085690225a5d4c394122a54d2710915a45ca18a117a545711843142724b8af2a223493963212508a494a454c3)
(k 8 23 0x59c484b68525535c4af2a22928e91524622e2a65691524656caf8bd5040ea504a891d11a5791e11e54c538ad3142bc54d411942a424c5e88918a56c2887554c49ca130e292a894a24624e4cc2987f27a59ca38cf2a23983fa3a3e8509861422462f4af89329e49c5485ea425c423cc554c54ccf42411e6782394e1fc5f8958612942147328e61428844a9224e5785c426d4949c8b9352f25055b09b30e2bc9706122e5c47d09b12e24e529171022f41f442ada5082f457971505230af292a88408af30a60ca889726633caa97325a908274a10a148ca091712d4848e87f24e618958508a32ee17c4d97b0e643cb88613162a6938ada9e9c83294a59c53ccf2421643e96942561)))
(br 83
(k 1 0 0x0)
(br 139
(k 8 25 0x4f44d862ae22b66795914a0bb98a14b184cf524958831775cc1acaf24666d61056c81314939866448a8ad856ca3169514499552860c41957d0e611e5786b17d167515154ec56d7905299e3154707318a2248109b27a50833c9d2b257cb38af27e584a293b0e64ad2709d12e5f42054522a61a820c323c2951512715e5b54329666c46a422420679694ed4156c9c99115b2ba57c919352b25053d2c21f53706122a50c524c334e4dcb9921296a885446297d26e30d4b30a644bc8be93750cb492b4742043a85293a1864d91d0c310257844b22454678509264dc2ce5e49e9495049f8a2b162854b14b2a24d4ad94950c30d590ab9862948a95b19eb88a88ab58529)
(k 8 22 0x8cbf0751948f15a5c40ca948b25287f14b33c358a284b98614a22449937504c511d2ae0c5a3aa59572e24ac6105148c9a9371f448c1445286f13e1ed291264d42947d0fe2ac9b8892845049590549c0a6628891561fc9994528e28c499770ee1a49b92719e408949572e658ca495928e0b28e8812ee4d4315411cc50449951054a3a999711022844b85296930c4e5272564d89494116149d5b0c51230a913a9492e12eb88328ee19c30c812b227a67850a6a1912c2a798724c58527161475090c312350515)))))
(br 133
(br 98
(k 8 26 0x25ab085e8a528e45d4109d4e42892111d124af8750e2284b88a7a2212358ca087d27a50cb481310a25c246a196916c2949f0a656cc982b88614a518918a508c29c9b14345c13a9182d92e1bd3f4244549f8511122944549f49c23a9f9232b64089187722a23ca38970260ae2124b9460ea99927047b0a455171ab2040ee4b8a314a4544308f2669f98611d04894a5549fa8a212ad8810de2d46183f0815c49714f21e3b86309714aaf91515f51c9384b85283f0de57caa93d10251ca11452b4b188513618cb89110ee2d4938920c325ca78512222045a9271d473)
(k 8 25 0xaf2be49c5e9430fe2b649c9f9331465c4b694325266456d5328e2d461843d5b2aa4e4c296907d544a3a8a9e84782949f93326ab092e13a2123982315f54ca394f24e58c50d3f0754cc5195e2522f4299332c624eaf93d2e643c41912045d095cca992729e08cc39632861125195e20c2987f55428ca714526649cbf09f96935628c970a64cca905709d0751cc4f86f10a4cc5198525ca39492c649c1398650809730ca12be282848d890a1e4228ab9872944d45397558d6136e2aeaa84e93d65c3b8a7a8e918b4945474524475452528a89484ea8a2e24a4378a2a2e57c9385f08129caf05194a3088a8a526c5549384a54525a528ea0af1d48a93f30cad))
(br 83
(k 3 4 0x14b2244b8ab)
(br 170
(k 5 17 0x1475f4a49112a223cb78ab12756c4e54513d5a422261a2a2828e84e8c515b48d0945c9087f)
(br 159
(k 3 3 0x12e07d2ac89)
(br 135
(k 7 30 0x5249385295a2929d826c9d28413a938fe14225c48c1f53b29a28a9488f2c69e87130c285090424c32924443b9a33261a429b2e61c8b9730c60a525d8311e2248a812e6192d2222759722a27cc38891221dca30a34ec5a4ab9360d255c4894f56c28a4243488965c8a93b1cc15d630430eeb38c189f2e69b828c9709b2d49d8431422245e8fe06f30d330a522a1522949f49cc5)
(k 8 35 0x2928b9652662ac3687b474ad85f1424d4918ad1694543953908a98a234a388926a2b4b289f2a664c3151d4ec23a628fa0c523a544b897f2de55d4b0c356c30d232d24dc569652a627c3d9152be4ed2914953c4a48e94d05152945d692761ec4dd152a630caf94f24657862a220c505453b5244b5112741369b9694542845713b235172f250c395392a64a53d061a461a45a49187115a57c9b9332b69c8a2a2a13a4559b2ca54c3d94f1d452563055ad23f8478c5484274031185164c999f14148c228c2a86529892d68b88517a4ec25d5708310c2f456ca51b4615670c357c30c9b0a5246549630e65a4c50fa474b289f2a653c3d87f4242748889ea824d4b19432d22be9c89f0fe22e8e8ada120c5224812a64dc2f9152421ed27)))))))))))
(br 84
(br 114
(k 8 39 0x3129893929a5ac8ba3a524c89590f24cc07d4954b30a0d42687f0ca5a849a9e5c457895a825943892725a444568bd14a54cad94327a30caf95511a28482907040a3a1162884d8ea12c4dd4711d1a4474af141414445772aa24e1569595f5f42b85854156c9e84cd5b166b284d8ab15e2b49e85956420c4749109b4154f1270b34748291a27e60c5f05995628cb196b0ae2bd8b28630c2b650d272d24acb688d0d247482a2e18617cbd0a58be2cc50c832ca1ec4489709b4dc2cc99a3a1224c52b0939223589995e16655a520c791707d2b26618a9891e2962bd6f464146928c31222948b9072829d90b)
(br 102
(br 98
(br 140
(k 7 26 0x20e16a116174a59431465343f94226c4b8890ea4c52907524c63977091444195331114ac47834883256144889234741634148890727c26e3d9471161a4830834f49994f1115dc8b841a3a14722e1d52930c26c6196a0c23ca060754445a8c729a4243c90544c22e8e89301f226bf8a312949c4a4c327a27a8889f93e07945d23106a085a8790de4f48389713e424c395b2661a50f)
(br 131
(k 7 22 0xa38a3a0a27e8593d0d21d43c90f09b93e4f451cb089192e20a9891707a1048b16a4ac1d4790691644c53f10547425ca508b24414c818ce13e30d0f14d27e9088787d2b256c3d95327e4e434a129480bc8123a2943a8670ca24545)
(br 129
(k 6 19 0x892465549993f11d1a4a79471234dc8789b9552fe5dc3197121e5bc9990b29e51c9fa624f4494a50ea5344cd11)
(k 8 32 0x1052226388109ca4a5e4ac93118e14153cae90907905729e848a110b31d2b0c728c48884a7287843d6353458d49087ace889754a4256a093154c31d3b14f10c424b0a7e20a24a40a86256538ca92351c42d330c331642ca1895a46604999772765648295545c0869488ba7e61d450508b191718e26c9d95728e94a5648c4ad3f2a64ccaa88f4f40f259c8bab64fc918b193f2469595912a514989772a627d37038a1610288a3a1412128592926e554829231251e52710526e4eca692926210220d3f23a4449187f4844589186919920a2b43e8890a130e9b86327622e48cae9572864ed8b2a626e3a9450c34f4aa9255942046396a1234450b1651552d4a29390d250492905474445091111424248f1375e431c22e21a7e4eca988f0510d23394511142c189092aab784fc972d2528a093723a41447a62082a22514434cc31c7910543d13))))
(br 133
(k 8 31 0x20a5c4be9590d61d48b91d29a4fca0865c5397912315c308ab8c317ab487d4944d5a70c359c52852a7a27233829d232b4a685d5674c448d3f22e49d2911a25288826c5184d94e948972fa61419d3d30e4fcb51251114c513087ac254cbb94722e26251d235bc2bd55109246414218af0d645c539791130fe29c98ac24f52112a0432848283ca1e24e48c898afa82246a1850a9a45c44c918de4f50912b4fc2825091a23a14e9496a22613e91a220ea494ad31c4942bca392727e53d2321e5844695520a14289a8a0f258c14e27ca28c315a948592ee6144a561145494a98b198e4d458daf03c8672de94a7255d2330e51c9f88292355507)
(br 132
(k 5 23 0x4950f1255949e9772a6534909412248891d26a45c3894912a5545590515b24c89919)
(br 83
(k 7 23 0x2d423283a8e4cc51d2312e12e12e5ea624e422ca12aa2529084b15a2449584753744c0b22443aa668889f13720e25c9591311a20e28c4a91d11a9187527e444c71391222b492883a422849892906727d3d13d28a5544593b2ca4149092611a23a8985ea564e49e89f93e56c2bd291264789892128a1c45095b12a494958911265dca088d2660ca8896523a51d27)
(br 144
(k 3 6 0x27e839190fe40c4dd13)
(br 156
(k 5 19 0x26e11241c48892ac24f4348498ea4ec41d1d1ab52c5593324e1fc828af21e44529)
(k 8 26 0x8787914310249c578175192cc50459a564fc4656127a448590b310283843d611f41024495a0654957108910643c828568af2049d9270fa164a7887ac2102839352e24f46b05d13e1364086650f2c254c9d94315a5d4931032bc9e840a5620e9f8692842245293d0d22b44087d1424d49102250f13659ca19172e24143c90319c578810892b42c8ea07931c4988792e124478ab0c313e8c94508913b41c8c903414224811192442251d0751f45a4a109ba0650c619712be56ca795d27648c4315b49c56ca9a5614541d3f15e4d53110f08e89f15a5c4ac90526215c9490f10f58c9324e2bc56d03464244ab10254c9e88ba5648d330811424eca792712e48c4889b27a1644f8c311d0b2295170fa08141cad26a15e3a91605d17a10c2245a9021125092b08a4d4348750fa9484649324640ca992b20e4c4aa87116a31c4087512a2349a8f24f4c38fe21e2549f86704347511)))))))
(br 87
(k 1 0 0x0)
(br 94
(br 97
(br 144
(k 4 11 0x2b420e5694250c95892a6612e898408c22fc8c87f)
(br 153
(k 6 21 0x45c8c9424c4315110434743145925c4295712223456c1d487a324744895724c2747f24e19c24cad1291c41bc6b08c8fe5f953)
(br 149
(k 7 30 0xf68493f2764c49689d1064b94b2c612e3391d22221493850a262345a90f08342c51833a8e0651072845185110250c4253129e5541e51125c9394710a2d45707524a20c3d97e2522fc7112910f3147f0751062f8ad040a2e24519)
(k 8 30 0x15a1d48e8190a22c24ba8e244419020d49386f1465e51913a54cb790515f031498a0e879af08e9d8b1b2e20ca5883ace06141c7b0a120e18a8ca2e21e4e9531170358de2d45290f0b21d43d96f106185071229184993f55c284bf0a10431bcab8458ae0d45287b1221843a8bf40c19441c590f65e4495530ce474276929972925848c87b14756c9f91d10662884a9606541d2312314556d170d226230850841ca1494a5891a1e5c49d13108794262a061425f89125c314498a149d2913b040a32104b195727e53c9388b95a4148e8bb9272468798a5bc5a49d2a62b6b3892a12554488610e2b281c52917e4ec328fe1024fc17c4ba525d44e97317e42543093a8a25a40a2617e030a0e418af92e17cbf8a304e45cab8571312ae879274a458d430bf44c3f9472aa8589489ca2e42d11))))
(br 86
(k 3 5 0x9314220c51897)
(br 82
(k 8 24 0x49c890b78ab29e42c2f8c74c44888109897e45c9688323c4584084119443d3b08949d290c224690840d294cc518a092e11e6784592144c20e2628290f216424b088f19e44c488ab2244ec8599d28656c8b92d0a233c3288f2c238889a6625c93095847a16a791324e106918590be24221644c87890a5249d2b19444c8ba6e0f22988910f2524982248b9132ee28c2f85918e21247a4a6a4c28654148189088e92e4ac899450ea4244893121e838959211c4c5)
(k 8 28 0x25c1226290f0b185f2168788527e19c8ba560c61ec989670ea44a1225613f2568b90b2451d067a1e4acb193b27e315251632ee24cac889276554989410e2ab89594304617ca7058424a919312843896927e3484893f59cbb91123a554448c542c9d8c719ea7847833a1e234a98a1156a3833a6618e4945f89d28e444388892662ac12455a529384948ba1249c9491d4844c44093f24649c55a6e0489421941248924a9495509123231cb787114e2249b8811264b49089720a6294711a18a4646395519e2ac239310ca4944e8a74744a50b41c12e61cb795b28e4dc33d4129e4ccbb88d4648588c90281823c972ee5849a8850ea5143143c92b14e4d429ca107b18a1d4a6885102224b8850a4a8592d10b41509033d2126a47aaa2168890f2662168e84891624d13))))
(br 140
(br 72
(k 7 22 0x14520e087ac24084090f514ad93d262282839332060de458ba8d222e5a88985112e41c99903262256ba8830f61a53719c474ac8512fa5bc959450de44c9e91106740c1943713729c91ac614720c9894d27a4ccb793b20e44c504b50834dc4587523a9f80f9420a68ce8b8a10de25c4f93727653c9891d06f28625c9894f26e4cc4f93b1174753f0c343c2cc83883222b18878762c64792b09f48c27e8e8c314e2d44ba0694909)
(br 132
(k 3 5 0x1312b61d4b089b)
(br 130
(k 5 14 0x8e4dc44c408ce51c2f92322e102136839232264cc790ae22e4783108322640c8b1332ba9496f)
(br 97
(k 8 23 0x4093f02fa7e3292d26650d4545c218790764aca783d8a2a22819630a3a1e9889491113e0ed59165222898458b327e48c584752624ac899330a2444b189547456c28428e4b9021945a90f05f1e52904d9028e83c87528c908a38c20692f256c3c9592620ec3da523783287b10a9e8408ba8384a50722e2cc3d93f0f244d270970324e4908052564c4a392710628e4ac4d9212828b89488209727640894a7e2cc9993124e4ac8984b86f41d1d0811a4204a08f21746708e8b50ad24640c4fa52252839021fc2d54712e08c44d2b0b201f1bc8512a10225c751110c2114208ca17449)
(k 7 19 0x49c22d1d1271122522886743c205651171b44b88eb060811a50709329c0a287a2211d45c7b1174ac23a3d8b526e29c908791421bd0310713f4445151d27a898318a306f44c478930f66789f88b12941c4a5032b24744b46f12919c6793e102594ad9330d24ec5a894a1e23a8b92b093106938b8a261e41ec4b87928475)))))
(br 131
(br 148
(br 130
(k 6 15 0x24c5997b09b54c3882d95f30cac87d15b48456ca3ae228e988afa161024c490a4621e2826191d25a5c46f09309b54c7f)
(k 8 29 0x9f0459020ea4b85916628c428930ad2d4c309194230c2846f24430c9d0b3922338194971e42b4411271429b84989d909194338530c640c9b0c312e4245f10312148c7d09f9031095c43e94f30cb192128e4dc424939361445aa5a13e22c918890fe25c3e9210be104408ba10930c4f8329222049597f2a640c989451365284dd6312730ca288b13a40c2e85f04ea5a1a47d2122951d08492615c3a8b193e30ccb9ab3364e4a689d8c3116a389db162aebf96f09ea76c1861a9e13128ca296f24e55c48889294929370572124c4af96f0365342e84094f1d4c182f8d64ec30d5d11212e0f24594a2e2938b30b533c27c7f0cf21248a462624e84b84d986bd867d4729e33c9b9832fe42493ad62c6b380aea089d1129d92724640c3e88104ba82224a556c2cc4f89b0b69584ed5728a5349394f28e2d49689d4750f))
(k 6 16 0x9089395b25a8289112144c4151727628e28e828912fa5843793b19e8e89c942246878c3087a824e8a0a8a1a456475))
(br 137
(k 8 27 0x11e12e4c4938930fa8898b0ce27c0a525c5393e494938a141427c6f1051e43a88289b30e25444897097294428528f219c3785f0fa6382891710a1bc27c8f0f230c4586748405a57d112b2144318a98ea40c3489f2760d28287919e2948105292e27c4092216d122aa9692065044097f24e4842248292729a4f92301e93eb18889421229c8918d24c4bc87908b29537033c32a6e42c61a221e4b515a2d24ec288650fe1d4488b52e2494bc9430974b49c8a99024c427c5298e414a0a3a28213612225a4f92e4e48e83e8ba1363488b9862caa0a225e54514f127071295652825150f04dc82ade26e95a222229f84449b2842f86910558ca28ad1225544451d12d2941d4b50f243d33)
(br 142
(k 6 16 0x212444b393926229ca582e9112424b8c728e40c8293721e0cf2d287841059a4a3786510f0a24b899a0616a9f85a8e22448492124e4b529)
(br 129
(k 4 12 0x2b49b8c32464f4b29492aa4fc8b8949374e428545)
(br 155
(k 5 21 0xb225c24c679770f6594c19365344890528654cc38952664e4ac94524622293921)
(k 8 30 0x4e5612aa5245094528219c678504a51571c42ae95897123296a38a31662124983c9091674acc70a324645a6214ab284b8351091994cd2b12b58c0d48b03e0ae51891a8e6192d4a42949112b2c62d43589319e56c8298718e4b49194f1365dca39334f430c8488493e1f4298570c71a44a95b30e8884e8c713e93820d0f0508ae12e4e95f15a18625c55d4f4acb39590c30c34ac790fa0de9888798e15a4e45f4a431d11084a1e20c9b12314a30d3f04249718e9595b19c0ce4daaa1425394712b10693825c61a56262408410c31f45394528e17caca5a21209b274639734c430d4115a2629988128e82898851a565a848c52a1258c939550972d4a38a72450b11114612e94a7614a0a34255b0de204c593926624c8882828492d21e9591130c4a543084986244478931124eca119e4fcbb927129534ac8b520a8b8a9909256444618912c24a453d2327622d21)))))))))))
(br 80
(br 132
(br 114
(k 1 0 0x0)
(br 78
(br 87
(k 1 0 0x0)
(br 158
(k 1 1 0xa7)
(br 170
(k 1 1 0x107)
(br 89
(k 3 3 0x22e0fe87913)
(br 135
(k 6 20 0x4a98a4b97a9589320e2143a92526a584a690505ea0e1262fc6192e12e8ba522ca898ab09497e44d2718e1070e622c4997a5343e891186224a3)
(k 8 32 0x2ca464c4a593921cc3292254449461b48992d1061ec13948d0b021ab628c3994f24e5a49f87f0a78830d24b8a30a220410e53c218552261a49192e14c5187b25430a3986d0a615c9398622e48a162163aa5608742ca7085a5630cb195b50ca684b9774d462442c28a464fc9da4a246272d597b1164d4b18552fe28289873292a88ab0348794ac488730da5f84b421c6552712e1d42b8a74ad0b14553c9d889a6a494aba6203498a1ed5b2d22454b0958628f62fcb487526a8b85114e53498a1a10d3146191710218a0fe518a710295891aca254a68911561d49888329225a4a5250592fc2568687524e9a84ba968382552d3b4bd01231a45928a4c46387324e859172ca444409410f64a53905e1d47689b0fa14644c4d82f25212c2e87b0ea3b4c315653505))))))
(br 102
(k 8 31 0x14644ca196d0fe32a4a8b0aca2ccada565d49d9212a24d4a489c96524a09489665c98a5631c25631d291649394d18685841d293144fd110c72be3151348c44d3d15f1cc3148f0c543450430c2c91131517031c39a4a29c94a725fc4794927645d0510b2522f49388118e43459906252a584346388910a2043da564149294d26a2cc8381e4c529a4ec9e8b31071315bc6393d2248b8614a45bd130fa1ad0f09ca964449393f27643421a4a4a510625c8898a21c42ca724245c932322924848c8af22e768959051da45c6390d27a29d5508ba52414ab)
(br 87
(k 1 0 0x0)
(br 89
(k 3 4 0x21e24c528c3)
(br 170
(k 3 4 0x2c28298614e54d11)
(br 65
(k 8 30 0x49d0f18612e14a2b83111e254278752ca1bc9387f18e44405125d0f0be1bc1ec871292622b898aa622e8689502951713f59c45d2d28622e2887f24262a820e69383991731cbd015c9718e13c3787f3142a94b0921ec51862a1e448594868a525c519024d52b20a0be93930e4d49492e858c749442c6b10d24c2464ac2b90f20a4c4b494f2c61ccbd46424d0710f2ac0912ad2720e45c619da2524944387b2d650ca093f0974ac4a9532624143f8c72324453d14527c3e885)
(br 85
(k 4 7 0x910ae1a42253908943cbb8a7)
(br 94
(br 118
(k 5 16 0xcb91711e3985726241c4396329630ca191906b2443f927)
(br 134
(k 6 26 0x938f61bcc32d21fcb1895a464c42988712d30a464929670ea52cc48572d625ab291727249c98a0e55c45c9312b1cca498a123504a5aa6256539350c550c4c513)
(br 133
(br 135
(k 5 21 0x53c3124b95729e58c51839a5a18e528910be1ec3f84ba4614411e61ade9585317e49c49917)
(k 8 26 0x4312331c538b791729227e969352628981d49723c31c9197e0b6a18c30595610fe8997318656ca6985125414a494f1232fc4153128224612316c2192e29c16c8f2b695825c928b624c218d587b184654d5a7e4c4a792711276ca54e427e55cb5a2654c9388f1232fd930a08b2bd8439530f24a44784318624d630898b228a4fc30aab9310754fd2d22e49d2b0c758c44c93113414731271230870fe9698f13f29e58ca9ace0a2a185713149c3151725229c515a32429594614321c9a94f14359c9397309198e5bd5f04b0971cca18530f63c8c304b8964d4b38870fe1e4408950b215c5391e2fc30c4785f29e49c5389681d56148ca7a262fc4a94d12d4c49aa7210e2fc47ac613548d291a72be4d4c396724e51898a0ac686386283994a1549a92312a1d52b5fc49c5f823c39887314c3847aae4d43f9274ac91))
(k 8 36 0x438c321e49c2b9850ea226bb98911718e50c5387f4a422634245d2b29e585231a444c48d8529445d3f025c7b05728c3588b2868bab6226252c291116556c1987b27e3998a20410f31c4a8532ee1ec9388b3145f96110e1ac9c8a723298894a4a54c097514a086d0d617c9093f24e53c8784b8f21fcc524a464b99312d6146b194929a2546386291625653845a9609ca8a4390f0d22944a8c711629c28a7618e22d13089282408629220c525c5185127652d531314d5070591652768791729221e8c87b05929ca195310f44c4649124c18e22e44c8f0c71228c8618ae23248d4512318430d691260c74aca3095986144499131cc30c3d94525288856c9f945465610b2a1ea4887a0a226a1891aa648462482a6225224d2531443c8110529d51))))
(k 8 24 0x20e24c21647885a4629c8394308630c43c8692622e0e6478934b445c538c311e16d4b0aea52614b290d12d48c8b94924250c8b0592822ca20ea9836a722c2a28a0a421869e89192a252bc8a0a92958969261264f843a8610e41d3115b0e650c50d172728692e5289490f29641c2893f24e4ed2510f18e1fc9d9274144e427c53a0a43cb792122e4ac14a45c4593b27a1bcc70e643c4287f4b45054516f28a618bc898a0a5052321a89844c6944402c842a1a3a91130ca994110f2443f85d2429489585122e85861a0a518528913b429d19))))))))))
(br 136
(br 114
(k 5 16 0xa585989349cb790522e5143988f0a28c88d1564ec9c8bd)
(br 87
(k 3 7 0x10d27d0b13a2243a891)
(br 118
(k 4 9 0x52d230ab0b52452708730c07cc508622c3e89f)
(br 77
(k 5 22 0x13a0489260be1bc9c8f621c224550ea4b44198a126ae862a425a88b26a164368bf13e204468ab)
(br 102
(k 7 22 0xc51a4468bd29c598b544c9a93105393e244bf8af8fe48d332b614e938b2ad24a418a4dd6343c2d4cd88d2ca5343e85107b45c9485aa1e4d52b09313e45825249a662d48283d88f0c227c4ba1e204258592464ac790c31562f4830430a25a48b88321e10e9486d40c12b585690433144ad790794c44f90f27a2462a89f95f4a50b)
(br 62
(k 1 0 0x0)
(br 83
(k 5 20 0x9111204e84ea1618aa097a2448716a2041984e8ae24d131392341d53d13e4dc10e898d24a49d903)
(br 79
(k 1 0 0x0)
(br 158
(k 5 14 0xa798645c245132aa4e4828958ba5142550f11631c3a86d)
(br 52
(k 4 13 0x9d30d23262126898811161b42747b26e31c3a843)
(br 182
(k 7 21 0x3141e45bd3942d131392828689caa218a9b88313303ca1a8592222c42d030a48a0a7248d132b62728689ca6e20c4893a08749d690514972469995b45c1cc1ccc524e20c0ca4e90e4144591246431485a1e18a465292f4504ab09d0c34a4b3)
(k 8 32 0x5c404aa56a088944c6287531253c9d2c62628294b09322e8c92d0aa234274ba94b25a4650d246256ad95312714125a5149c94f29215c9384b8890be4b4bf44c10e9ca1a5a50b085a4e4184e89140c4acaa9772461fc8593935210c0e6858aa2042b8c711612e4e49d12b0f2ca8a291213a59aa20aaa824dcb093111a8995b2569d842d274a4bd0872ac3150f04649109727228c39a8a54c3097a0e649842cbd262948ae894891314b29160bd43c650910aa554969631064c50d12b1b4654790bf29e1029586d0f617a4885ea5217e878988f228c9d1052265988b90f2564698622622e4eca88434c544c910ea18a1d5191955943c881a522ca4184348711210c5184e84b3142385709130c4184890d25227e9892e8586289110d1852250b22e20c41091091154858c743cb5))))))))))))
(br 114
(k 6 23 0x2aa4c4b996f1224fc5aa0e4dc8592d11e4cc579172865b42b4578a727e2cc9b8ab0ea24e4688f12210e5ea325a4465490a54ac8693b)
(br 78
(k 1 0 0x0)
(br 144
(br 118
(k 5 9 0xa38cd147127102525054dc49d2b11723c5b49393f25a4eca092b4a4234ab)
(br 102
(k 7 25 0x4a4234429251232062bd29224a58939b12524e49e96f26648c478ab2924dc86a824d421a8592513f41ca7040aa24a50505ea0e458538af1165249b88597a8989ea7614a4a5170a512320a8393b1162528194922e4340e65295516a29cb8a261414e4518b521a4144ad290e4294493140b510d511061549e883a5240c2d5331662ac204c51222869c8fe15a43423423c6394a4c44cd3517a89949252498558c520e24d19)
(k 8 29 0x48a2653ca692310228c9697911e5a48383c95120c44c8942c09341ca090528e48d2725a45c819432da9484c4898a342d2527622e8c82450b24a4ec93a5611609608995a8594b25c4d893116414790828f281825d0b262534829122164185c48394a4f822c8191e434910ad94715b42c81840986528511222c8a7856a62a482447b28241519089a164dc44c8595b28e4149694b2c220ca51868b8918a7a8251c9e94926652c9b94325a45c8196d0974ad2915302ca265bc3992b11e6145729a464989331864149e840a4e27c9495b28e9d83c90a098a464141d92d2821642890e24c3793b136224a3044c61a82409712aa4dc8692910625249c5512d0f6c093112226cb53142262449a89318a5e88308618a4592d0ca1b49d8850b227c3e89b20a3f88697525a22c4b52b09330c8d0bd03c827cc721a9c937314ad8ab252224a513140c4288996a1a49a88d0fa538af)))
(br 87
(k 5 20 0x5686922e1043d89499a29c988912aa23c5590d28a50c9c93d14740c95913)
(br 118
(k 6 20 0x4999b2b44591730a5d45993102f96a1ec498b30fe25c30cad11645d6111733446866a6e5541a49f042a6e27c469652aa22c9112b1864781a5292fc214ab)
(br 70
(k 5 15 0x11320e2064cc44d4310e1449f22e43c9584592230c43c730911d45689b)
(br 158
(k 5 22 0x15581092244c51a4a18618624152912945c1b5131291fc5253f1162fc598ab12919a53886a5a032a6933)
(br 98
(k 8 28 0x107226408398b794520e5c443cc70d25249f8bfa466ac99a265e894a062263d8a08438d2604369ab0692443da2e06926c2b92b2ee48c8b9650c744cb50bd22e518818bd5a44b4818a08bf88b4a44787312e20c25c911691ed450415c420eb1a1a28a29625cbd5942f52b10743c56c12683a8a50c999232562968ba760694ec9190353c4ec2b4512864cc2451725a20c958c0a1e17aa2ac212e41c968b508f2ee4ec288912e21e4a78aa5a54d0750f224c4384327e4cc969432b652c95847aee98845c4b44cc30c20fe126439230f651ca1933083a5230c9196a44c282948431861ec36a2e30a15a2f43aa2e4c44190f0bd2445951314b2464b4199310fe41c8798e1cc5f49c30c1448b90e23c4587b33426224c969021546686927c4b41ed2919a5382d4811261d43d853d0322653841c9f2aa15c4d8aa12e41840a2e1265188f13105544cbd12930d05)
(k 7 26 0x13f122838b30764ec95815a8b8d20b55bc9193324a40c8b88b2f4369432ee0d24f98522440cab105144cd2ca1172f4829070e614496a4e20a4344c416abfa524144397a25420a22ccd27e53439a4e59449d0713e29c93048a4e3a8a09022824ac2f53b21e27c56a2608baee56ca683511e1ec5989da7e0b528d0732a5e8514bd5842f50d14519a4c44f8512860ad690c20f69385e92a44c44d050d26189b)))))))))))
(br 86
(k 1 0 0x0)
(br 70
(k 5 12 0x10d13a59d3327a194539032161f4097464b50b2728ed)
(br 132
(br 114
(k 1 0 0x0)
(br 158
(k 6 29 0x18a2449390d13e14a4985298633d0f2761bc2e8750528752ae4fd2b19e1a49096913a4b9590c5494aa91329a4d42cd050518bf28a1fc599531065a52919e275070cd3b4638a715e4b48c8ab)
(br 85
(k 5 24 0x4483f89110e5e44086549c949da48c1986910743c9291d0ed45cbd10f5445389f2aa434388cf)
(br 87
(k 1 1 0x129)
(br 118
(k 3 5 0x14a939122fc28d19)
(br 83
(k 6 27 0x5f91142c4b941242634bf892a3a5bc9d95b2c62448913141ca592d23212e6789f1665543e87121a11325cc5)
(br 56
(k 6 29 0x2524ac89a1e25c9088f18e54c43d0d0d219e0914ad6f2924fca18c724244c83a2e09124695a16564a5129242288418ba12e4f80f486a52564288951d443c6f2aa2468e848a22414c517e4b48c881)
(br 140
(k 6 23 0x12e28c668e617c938870b304998a56c4350f25612eb78628ce21c9385192a224bd20e44c2e89f29a1944092231c4d8bf)
(br 150
(k 1 0 0x0)
(br 79
(k 6 21 0x14a44c8888f13a4144383b9464848e925059a52294309212b25a4aa89d282839270a342c2e86910f13a4198a1e463881)
(br 98
(k 8 30 0x252434a791d2861fcb188f04e88942c2b87f4ac599551163224344a4b386111e14a434bd2924ad4110715c618618a51d423d0b0a525292813142c1f93b294ad87f0d620e49922274bb8cf24a15c970914750f06394a5545d10b14a82887a2220e378528288912566144acc328a4742e86104a524b29250761f50f16633c43843d2b242184a18c720c24c6f10f2f45050d10f2a631c93a22414a309d94a1d49383592b2764e43187b1290919869585e33c4986f21648859a0e21aa1887a225549091d20a8b822c82852a4621c79052a4621c6789d25c4147b16530c4146f07d12288848a16222aaa262560934a49d9232164ac53c8f09330c3587f19e879590ea1464496923a414899250de104888d222641463d290ee09c9091d10e20a9287b19e4fc8383308e25caa90d2221bc9b)
(k 7 30 0x21e9280a29297e2cc3784492e13442c652da256a4892a0e1ac8b848a262560a5106989670e64144593b23a09ca6259c39a161312c249d0b4144093f2769294b0a517d144a58952b2534b291d10a5bc598910ca4444c54127644d0f22e448b08a0a6247461a0e4e812285889a1e1bc8912e2048b94b13a4983a9460f254c1ea1a0932264494b28245c8385b0911e42248109282cd0743c8910e24c8588f12e5286f1466797a5544d87d))))))))))))
(br 98
(br 79
(k 4 6 0x11319c8690321612b25d0f)
(br 55
(k 6 26 0x3b4c39710a656c8190b296334918952324343d87f05223c3b49498616454c691161260aa8b89720630c6788f26c26e5a8bd43c1868c8ed51412a4b9020c326c83)
(br 81
(k 4 9 0x15927220c5389311218c3489d)
(k 8 31 0x13124e4749f9131160c47286d10d2ccaa8868530ca584a089989991324c44c9c94e2269384b923272a585aa068c812e53a321485987d16c5848ca5240825ca896687821e599512724dc258732c64744384d2de48c14a3253ca990b20614c830898a72064a49390f0b6135191161543e9532161ec868b22241030b543c3fa3214c3b88f216408a7226224950229132d49d07b13b099966878870fe44c85844c9729c3290221e1488791716444a561174643a8531121cc94849a4e40c918cf21629625c679410b24647b12b0972cc818ee092278948fe102478630c325641820c672a230d0f11321c43c8591d2264e8a2166254ed10d10217c3d9530e620c4991303d96a9b90f11223c458591a425c8b89d09d49c2cd0d2a642c43d370b65dc8e9132f41448a9552da58ca783da4e2749891d28a54c274b187d2aa194b88530da17c8c9451161fd130e60f6818aaa1633c4dd0f11e2049b))))
(k 8 33 0x8f465230f24a425ca311226c4f89315e16a56cab22e262958593b4a49330b3937274a297723a116499511b95550f0734f41268e8ca2664ad0d0fa0b54642693f2ce23c2c87d12a4ac459231674c4cd10f2b648c9899e21a33d03043956454a794e21a12e434b307f274274bf0b21bc3e89b9364f45383c93e59457a260339060eca484497e24cbd22621a254b50ca0b5434970de2269e85a8fa16a4d8a713e2bd0b081136254be9672de224949892ca54ca788711623c579550b515e9b95126a4849f8a723a28c2248683317a1b4ab11945c6554501ed0d2d42d4b329a28c3689530c434972164ece5))))))))))),
(br 131
(br 108
(br 130
(br 137
(br 140
(k 6 19 0x204a08a90c91260ce2c8731420b25f8bb0a668c379222723d8bd2fa05a438cd1862822cc3244387b29c9b11d0bb504d5)
(br 172
(k 7 22 0x4549709b24a4b43a952166498610b60dea883394e2a23888e98611d1bcbd1392941bcc7176166244354a7099274474bd18e18422ca90ea5f88e8f2139474488a9a4e48c638a5176b8819ca913d176c089193729c5e8c8ae22241c52d22a494c913928649c6a93d127245a90a90bb50579)
(br 156
(k 7 25 0x186a8a4666cc494f0cd14e24c4b89b4dcd098127e5a42750b2ce17626c508810d256c5e99d27e6a49eaca3025dc548c345c8a93b0598a76051d040a3a4792d052aa69285090b23a59449d535e412523c1fc9d2b6455531251b49f8732a2284494951025949695d22ea089389eac6544918bb14e45c96ae22a245c5dd2524e10c3396513a50454866b024b425d1d0591a426cbf0a91bc334711412f4c7)
(k 8 32 0x1252a224ab6a82594aa8711021f466aa635449d2d30a5ecd093b14e45c9f82c90b3526745f95516629c5e9850c214a2f4abaf2594968d50e28e859c61d2722ea097b2d269cbb019d2717645c9da824943ab0217a4f45487114e5a45d91727eb884f4c723a918b89920a127a56ca888f22e4ec4ea824886e5532be604b996517655c40ade25a4ec308bb1aa6148b96327e4f493a862f24f51512311d4ed7d0528bd2aaa993f22a29c5d88eaba22e308a09021c4508952f65bc9198505da2e2aa91a7a4b537))))
(br 102
(k 7 20 0x1021529b8730a531c6189f06f2cc4fc9715b43c5c5174e448d512da14a2a525137132538205251e4102528a713927c4888f1394dca11594542a4618890e62cc508c746426eb086708631c56c8113e1429286f0fa122604a909132e104a196f2cc2cc9b95b3224944d0b289f08a4887b24a5384f8c31525a5191511022445108126529)
(br 97
(br 106
(k 6 19 0xf20e24895117e1225e90b1511440e254ab653449c610aea525088789a21ea091722a1225451d2321422f8bb)
(k 8 32 0x584ad8a10f2324bc96921e144a6891aa25044945085052527a1f464471274b89972a20e291aa624ea18bb0711228589c839ac6b785e9412de968a089c9228b85f2da125284b889d8c91c445d5121e2b6b7943122478a9838a4e45cb495509a604b68ca4542945449d2762a42f84eb0e6751d08a9228c83295711e6a43c9912ce29e4ec38942232a881953d17627cba9590d659c0f8571665443988f2ae4fc8e94f05a6748c89b24455c4da860ca056c6f1c53b27e4548594313648ada122232a8856d8523a67caf9572ba0c4bf9674e44d84d8824fc2687627a1b454a4a13643c5d87923a50cb689924e2945ea820e21a4b599509a6042186d17a4b4338970913245985e93a1923e89b2a250442c9f0bd17e32459ada1225290f1761425045f0a517a92ac217a1275845485ea8642c7128217c529511424941c4489510f24b4a1a46286ce9196e52912323a4b461))
(br 142
(k 8 36 0x24c599530a50a509b25c5e8791044dcbb0bd2fc4f8b31460b485eaf29285d2d65bca597f2ae5ccc094d54c8b85f2524ec4f99125a4fca195d1444fc2a58707942c9daaa24a17a9b8c2a084e8bc94a3985e89a01120571050d412943c9711525382f227d4126c2692324a1cd1912512929c9b8fa1661664a45f8790e6b88e214a14aa593b24650caa8bf1762f65e45f92310e1f4a7232102268712e2a881e4378810e652ca688b1775949188cb024ec594694dcb382ca32a72554712e20e2644d51652ce604a095d2e242ca98714a42464a4a75445049b85049b4a44a4591121aa25c37aa22a642ca5adeb68948aa8e20d24ed3727491)
(br 147
(k 8 27 0x9fa822b6c08284a5941286b890b2f6574a9853a7e14e598a329429659c3093f0e652889302b085996d10c1cc1949694a34814a2097127e27c34a821444087319c294648a313e2849d09494a254538f20ce32450a32152d48878bf14e2945185393e302648398c22525d82649b0de33b2a0c20de2c2649022825f8bb5642e24089d1f4388538409522823c92313e1cc5185f8c927442c2043994a5082885294217aa98a30c21c42746714ec090e13e0a1ae25389f17e2ed652164549e9391aa54c2f4b88bb17e3544f95d15219d631290a71e426c8114c1e47309b14e2949d0a90732fd6704089319c5189b1325dc398752960ca1c4398bd0ae59d651532743d89f2cc56442c4a54316cbd89d92914c17c6f136282a58498d52b6b1840a32142464a085f4dc16c9b89b2a652ca318d27259c9d4fc91)
(k 7 25 0x272528690614643c8409922829e8bb0a9aba2a4a10e2252489850a351c2848caee50c2044dd191f42952d15b252918a0a2e2462ec9c9552da4b49493f23254ca0aa207f294a889322e1143491915229c5d95b12254c8712914a17cb998328e5ec3889517612a9195543c52cd52ca0912cc2890f12929515))))))
(br 100
(br 142
(k 8 27 0x4e49b91919c1524f8a712e52c5449111926c8109b939605790d54fc29c4b94b1461ec2e8610e61c4448bf14b2ec3784090a2b59109495254c5188625230c5f96915a3c8528bb08a5a48c9372262fc548ad0c42daa98b24b44a4ac8811521a49d0a70a593721e554918812445f96915a29d912f4664a395524645ca59194941c49493b0c24b4a39810b2848528a713e2ec428910811a433a5e46908929427447881244bd0c204eaf218c8b93b1a44288128e554a92ba14e4dca695110205317cd524644c5bca893a43c45d7d048aa29d851aa60632944b99522e544bea4ac3823d5326e5f46a9990f43544fd372ce49519191151464398a5256164848a72ba14e3ca52a08122c890329ca98bd15228c2ba538a789db222cea59ad2a627c95adaa08a8b52146448488a925a388bfa322a6204359730c6144819170e24ecbe92b4947f)
(br 157
(br 106
(k 6 16 0x892a227c4daba1761f44495529a36813a3e9221a4a7109127212538e20a72825549e9221448bae214a2c8b8a5a0b242461185204294a123224e2c66189d13652ca69751714b49f89ea264aca3917069464a9)
(br 148
(k 8 21 0x29c25c25d4126c5184d8f21463a873125136438938992be68c504b094ab2825c9b1412a4a985d1461085084112e378338812fa4283c84286656852aa214a5e84097614a58429cbd09154c2689f24a8485481d93e2a6488a21224242f8ad12e1f4478e207356c61c9311e2943e891071284146c397110c24c9f05f0e20b85480e2b6544c285215f56ca889130a2842986f0e623c4f89a0932a42f10f2b6818338d614a1f4d08a349423c4f4a946428c4f8930a623c878a52ecc3)
(k 8 29 0xc0840aca2f4c293d0e666409e95292aa64fc368bd17629c49d65122574a1a8224a848146549654952b29a09b56d0f093282898b392b51c2f4618a5332644328a930243c39947125424a198529abe847881454584be915282b8830d2545c0c317a4e4410661144f87530a5c4248210fa29e59481584148590a217a389430e62c25091328e96813e568a710295aa20a89864089114a5949e884a8291825ca90913025445198649c84a3225614a928a0a2e40c4f4a0a322a68989293d5a4274a111907d4ad511654b537)))
(br 132
(k 8 27 0x2d24b42ba6149594b11e0e69689f2a65085755b246134ac99930a22e5e92228230ac214356c56cb292243c50d2d29e624c097112955cac9270a1184a9850a9686891af224e1652844fa861cc9581aa8e53cbf81a94e1223e8b08c092d56c4f0d230aa982c90a52c711752fe51ca097154450555059452a52322af94227443c9132a5dca995931228629cc895324ea09512aa52c45d2d4f413a13450d272d626cae92b13e165410ea2b68684fa1e24eac848aa25f4b9842ad22ba9e9551414b4a58615b450491a260bf1261dcd8942114be955312214969592960a2a88bd49448d19)
(br 137
(k 5 13 0x1391392a48a92509193a5684b8e62465e8a517622a6a8a72320bb45d37)
(br 147
(k 8 28 0x27a4e448c4994d2ae08a9c96313615c595371672e2a18a1b1e0bf57c9b90f2c6b58c19430c34e487b021372728686aabe48c9fb362ce4f43c8752fa2849f8f61422869b93e949792aa0e22da294c315b48cb597929e5542953f1365349ba5a21e8a92512914d4dcae89fa7a1a4aa9252724b430a3225aa5859c50d614a4aca824ac09d4dc4dd5b0fe154c99670f22c6a09710e2332a189b8a14fd291395e4aa91524aa98498a505f26c4e95f2a627c205251860c34e44e44d22a494ab94f56c3544fd2917653c7112d48c2447d14152d0b)
(k 7 20 0x17f55ca9851ca8a524e52311764445d6d15b272a18a8aee0315453d12519c494aca7e2ea868859232da434a88a12869689c92d282878a79176048a8489034649589591724a25aa893d15b22ea095304ad392865058710a4b492a5224a2868b8be40c4fd1917113a28c508a5122142388b089d4e52313627e23c4646b0be3784988f0be40d0f06d04e93615ca92fd63))))))
(br 95
(br 142
(k 8 26 0x26c21c2243d8c7252214329232a44985f21210e538549362464243c9664dc30c730a92ecb8a821663e87504e8328d234e948c32a41045984e8d229cbd0439525d8438420d53107d2a62624e92926e388104a99252522f4b8a824dd2703c9710b229c870220849b87113a13713a8987d24c504918bd2a41a81944e90e4dcc891949cad07904593a2b42746f2ce17c4b8872f43d8bb16626c3a84e893194275271650694e48ca5215a3984e8710e625c3c9aa29c91)
(br 106
(k 7 24 0x1372620de6185d0a251c4391725a216898619661664c898981122878691172263e9192b218655443d2342401d8d64893a124b88a086943c3886107a17cbd09192e244498871271869490b2b22f4458ea142216959192824d849c9592252c969192b244ca08bd0f6538644599861cc9397320629c898ce22610d29cb88950a2244a394111e24c39a1245cbb)
(br 94
(k 7 26 0x2622aa4e48a89323245c91087a26ca8479664a4b4824d0b0ce1bc3f95b0a20cc4a87b16648d2704aa4eb08488c213a246a091706615c9286112e1ed090911c40ce32848a1a2f8a088f2865a4a9899232424939450ca09d4a53112b44c4944996621e9185f0f60de4a84888f0ca2544c8430f617c3a87121c2a41c44889925623d295c42542549d1524b8a083da4628848a1a1523098625621ca7)
(k 8 26 0x9708c86751c2c8919224ac879520ea4d90d0e623cc307507b56d271452cc28451d311664ad25030d250e63a88524c272a093a2b65d893a6e262538244a093714e938b312e23c458a12a231cc495a12607d48d131224e44a43110b25261894aa212230c44c4545c10a948ea2b615261a9a25417c4a52714e45d0d08b12a5086190b2b25fcaa94b1394dc96915226254539364c80be5089914e14eb684c8751c43e834a8a9492528e0692ba93a8228a24517145544265591411842751359442c8a9292564dc92823cc313a4a53123254430d170c21c4398ba13a1761c44e93121e949170a2284398b3091966132879860695043797711e2244b89521e45c618a10e61ec5d09d11509))))
(br 80
(br 140
(k 6 23 0x15d13e5c49f90f18e5bca187309293f0de28c0298643c49c878aa31c4fa5222e4a937122176898549361022e8d50872529889c94e2b466909)
(br 106
(k 6 18 0x22c294a727e1e42949b8aa1224fc5f0a92e2164245290bea289490e24e254b98e6204274c39230b24dcb393f25296851453a7a4a4c093109a21c38aa21224d891a261228b8948ea25a8590d)
(br 148
(k 7 26 0x530ee27e2b94a4343d82110269c6690329c618752a642c3783a9460752722449ea4624ca98c713e174368731c48781164c88f30c49838a1e66c1545290214624c398660a330d6905557c186848a53025149f07142c42d31052a4648853881504bb071057294ad06149f29433452aa60de2b88110d56d370a1a1a1231d4c313426e3a8cd2a427ea082b4878c310214c93152a9854a5642c4ed031461524252310f334174250a5176584518c745d25)
(k 8 28 0x9688121250c9e96f2c24fd4113a54c9b90d05149453461a4e08e8b8478ea0f25681893633448831d3d096af29c87927e12d0f24fd7912656caf85f2d68b88113d54c1994ec2b4ada2e54d41081144d88a085f68454c8f1415e4af875117605251653028484883c94ea6845d2509ca5a1e44389113e2e6a188bb3214e95a4623c48d7f2a6b085353d2c25bd0f06d27e27c9392d24a48d370a6a72204a590f2765844f54124e12692aba11704ac3331c3b8c34f43c89f2de1ec409275044797d10e2643a8a0a8e4a84b53927e276a59732be2642897f0f651c8b94514d43ca9891a6ec284947918627c4387729a1ec3996f28e6044d82b8c30735053b16558448d4f096a822b4be9711221d4a6a8a2562b44d89f0e643c8f212a889b9790a6a464f5532a212aa289194e2825455d126186b788f4c44b41e52b1130c72553111761445cc2ab608145c3a95d0f292a16528434c328c104a9))))
(br 75
(br 145
(k 8 27 0x811860ee0ec2f8459861f43f819459132538bcaa21869587507a528891411021044489d1cc4c4cd11d1c44382c81d5612821bc3890b22c1e95214a22c9f07128c10c3b87b0e628c5107d15b0c644c204a706128c3993d089ae21cc8b294a784f95521e4ac8e94730c2544f9aa3564c44a96911653cac8ad23a30c3893a13e28c8721a9684c8a71ac30c1f49d13e4a42f51d0364645047f08129c669662441414944dd312a6204a38911aa254474591314a44ad61294294308910de3e88e90e0a7294cd11323a618409132625348687325251c6a94f2aa21c6191d4b417ca98ad1462447502c9864e854ca501b13a618711220ec3b8bd43c358668c312252c3e9663c86a8989511135044894a1bc3d88728e166144378870f62142f84c92228c4ac7730c56d550928c24f8bfa3a12a1fcad8e230e3589593a1aa4744c86a922538295611792de98891166224358872f509)
(br 135
(k 7 27 0x21224c8a9aa26c5482fa9d8229488484889b4ec8a8991fc30ca52d617c2944a94151c9b92515367407a6197a26e8c8a38bd2a2b9813a54a7617a52a060734ed5b0bd52c4b4505312328984ac948409412cd3b26e494a5947594294948bd2b44b49894f296454819195340f29489b9661c48999a14131c4f86b13610c4950909893b2e21441bc3ca263f9661842948b23217a568408e20c254c599132a45ed371134b51d)
(k 8 23 0x1042051d12a1f42a28ea8a282858a8b22226ac96116917a9288994a23a564a78a71dc29cb4a522da8488583fa3a26531012c8e986d589515221d170a0a76424439291865549c8528ca4742689f1311d44c8a712a518b08255314ac89840a3a2265383288f2c25184c545494610990b25849c8d52629e8ac9090b229c5694f2621028e925226388b090b26252c538ad1aa26d0d1452b613b494ad28e5549c92d14119a8b88b88ba828989d93e14a6a828c910cd1e44e87d1366044f8a19021cca693b09f9229485ead24b438a3a17f4a531095a8235486852a724aa6e17a2722f451c9122617aaa85d21a6190908126c2444dcb30fa2c2aaaca1523d85844da8e6a8a38d527c244a094e07b1d421c890a91f496879212226a88350499024284294e08130cbd06709f0d484889afe488898bd2065442e8d50a21bc8b90919a1d4244a328224c4f82f986c3a3a17a4a419c912b519)))
(br 133
(k 1 0 0x0)
(br 135
(br 93
(k 1 0 0x0)
(br 163
(k 4 13 0x3564d88705e15c918952943f96911e2625e893)
(br 79
(k 6 17 0x10222c9598624ca59370e62244a49b14b3344886689b2b48483993212612d4a4a90c224421849a82166408388fe9d895)
(k 8 28 0x26e03c929290751252948684d0e22545444890214a6a84d88f2644ec731291dc12d9712926eb784ed5309e11c0d95732e4ac3996f63cb307f12a1f85f09892524c9d98e24a2cc44c911254244a85f2f40674ec39926618b795a1322b44989b0ee40c3485f18e23c1f8d637e1612943f8932aa4653b2be354a58711222f55b0a50bd30c5707718e24c61916029a2618c2190d1864d94d11e2f43889121c10a3348111e1746189b95212a5e88a91d534474a0aca4f41fc990b33548696113b17a26c4c81d4932cc2cdbf0c30bc22c5f09b4941ad2b09b24a2f44c8fe9482449321a1843892b17a60cad13108b2a4570bd31c30c49895936cb8a093722617c4a88711310e57c988992829c94d206b78438438439412a4a6a763345e9131aa4255b0b319a26c5497927a56c4c92b24ea58de151116528851221c46195b0861ac4c83983fade2642b95b0d61a46689115a31c2f8de1165483f8ee21d23))))
(k 7 30 0x6f1261a4b08872465c4ad97f08f05f2fe4094e4880099a21286823d1d29a4a42c84f2d219c308750a256c4d9a106a49466a8e1cc3d84785e94e428b0aaa17a4487d0488d25f44987d0e626c5392a13123a4ec948610e656ca313610e5395a14e2e8308899226185689b31c4dcd5))))))))
(br 132
(br 157
(br 100
(br 106
(k 6 15 0xa956c2b630a322b658891a4e6444fc21c6d594274912a613a9482756508a5f4aa891614252b0a3a2e2a885392915254d5d1811755845856523a26c1492d06d2ba5386928e44ca5)
(br 148
(k 8 31 0x1b430c7130655ca09620a43295d10e1d4b0857c2b6228536147128219eae895a46302b8947052528b89854b4186ad8cf28221c3f89a1f409124c9598113ec29412642945b09f1910ca1fca32140ee4b9361860e84b89f13d2a612e16c6186b614a08da1f46649b5fc5fc1b4a30c41d525c7109a1d43e9870fe214328b205a4c327e4e5853822c2be8bda4650430d5d1b49681d13614a2c94208f5048e9231625381c58512629cb88a1093574a091d2ec30c4f8618a25049d0a711e1912e25f48f504a397f10f30e574919862c28e829d412745895208a122294a9ac225ca397a0b8abe389611620fa549a117a27525)
(k 8 26 0x5c472aca2e2478bd15250c95aa62448792d16129c3294115344c322b2b0a1228c91707d0c30e62756130e604c286512d43c898a9aaa24e488929622c2a0896a2e2a6c888b9254655b047a56574b8aa20a7274a097122e2a4ae84e847ac6ad87148c0d25fd612822baa8a3a15d2325544acae97127e1cd25584968b12a2a380b156d0f4acc895912617c538a9a4a49c8ca7a13d14e14e47853a3ab091924a5c4898710a524a49c3c8552aa2144b8c354c4f48e9252c449)))
(br 80
(br 140
(k 5 21 0x28a30c51c4c8c688bab61dc5391e224bb12621c2c89121e5e89f1624c49e95112a0ea9f873)
(k 8 26 0x5484ac9ca525144ad235044ad850a951c2a40a530c3422f97a94861a460be54b0a152a0a1e09311e4ac3494a4f89593f35a6252d06d1ad13928a574a94a45e8ea2522820c32a4369771c42f973584a9896aca544575475f41c41645eb0a4c8a08a0a461cc4a4931414ac5842f58514a1ccb392713a27c4998615b17c4e967624b2838a5a5d8b29512824a4a395f0974ac9f89327a28e2c694a5a282c094e07117aad8a72460a2bf97d062544a39622ca282514c30de644b194316225c939da2c20be5e94713a24c9e92d1da8b8c292d12328e539530be3b4b995117f43d3109d17f514a989b52c7282949ea8243c988bd28a274c48a930a4a831d3d2fe5cc9f96729e57ca895d2864e4548bd1da48cbe95313a89850d4126212d0be29ca29870a250c8b951262588bb0ea638ed1525844eaaa17a11e0c32f59f0e660c4f93d1366644a84d4b525))
(br 75
(k 8 26 0x2b224c3e96514e0994b4c714529454885112194614910b152c48cbd1da1caa088b96535402b9412448f48c244d511217a638ed584544a3a622465544498518e1529297f1da8e8a282555128e0d94b1470d4545871454e4544c706d5944c4bd1652b62ea9195113e1cc9892228a9ea321a12c214e4889f26264427d7f25a256928bf93151d2316111251ca79670bd495391854fc8ea520935849889512b224a88e5274a98a88614b116118e4f49313a5a44295713e0fe3b4b34a40de3bafe2c2b98c312a15b5844e87d48c2c55515b464898c29614b44a4438c32f44a5310730de1acd78873a630c4f9a733e63c23c969571aa274318731862ba560e61da4985f22656c4f52d09327424ca518e1534a463962464464bd60c56c254bd51d0f)
(k 8 29 0x2b62a45889e84d8c311624c48983145554a08c8a7a5ecb109115b1d56119127c4e8589123761a51d04a962598438b13b4244bd0639624a460ca312d4ac2c84128e11eb08589aa1aa308c2aa22741465297309a1ac9589b0fa5546a88f0d2274910b10932948905298e274950910a92c4b09662aa3b4bf8630865cc2f94712a618a78b32f4791450950911e4b111251c9ea328784e45e8a92fe644389552561d44d98e30cac8b30b154c6a89d16516c5046509b13e24c2d8651aa2cc54922122528ed12d4f45da26091474a70c7094a7a3b42c9472ca544b88d51861869193906f4b4448489414645d8a51712f50f30a4c92503c94112a2e22fa1e2745495d2aa634898a0a7a2ec928a725a2f4769531aa51d31))))
(br 118
(k 6 16 0x2820de23ca91662524b91d43c9f9310b32fc2a5430bf51c588878a992d282a393114117e4b52b2ca2a6939732c6282aa91328423c948a345c50d4b)
(br 139
(br 137
(k 7 24 0xbf2565f4ab9832f25bc498684548bb2ba59cb796b4aca12b2644c285892d55490895a7a27aa18354639772e650cb896f48d1917d1e427a90a7e034a46d09812b2504498b292e464b78489625c5390a29aa1c4ac921142554a193927a6984853f27a24c919433245144997d27a4e4604b98672e25643a98ea88cf)
(br 173
(k 8 25 0x4b9421bc438854349e9512da5bd2b2ae224498b097e57c5053f13f282908485572caaa8a0ae62e613d61c3254130c4596b17921a4acd998b2d6c996f18755c434930a31bc284c70c92fc51d550ce2824f4b794515266cbb0a14fc679914b428a96a3213a29413696977324a295d1221412852b12e2c45f8d552c32a32450a52a184a92d2562ca2c25d87725a4ac6a95516225cb7921134ba9590ea5ec50d571296142f42ea71cabb36294248b1284ac8548a346428495a5a1dc2f955075122584528b10be5bc975146a42f4a12ea5c4ac9552f655c2487532405d89a5e9611222942f942564b89550f2142968d516255c1ec5d97e25d4b1630a309230c63cdb95766c62494b565643e8a5a322c49089a1464b8b1b825fc4a4a2af6a38ab895a82a88a092d33d23)
(br 80
(k 6 23 0x30a48cb9a865e42553913a4645957f12351c5844aa8a48426464aaa59cb585fc438e255c6389d312594ce9790f62c44794330a554a2a564fc2a2a09212d6624bb9194f45044a8b11924ad4b09e8e25546492b28e9689b)
(k 8 27 0x12d0268919165e8bb25a12caaa824f412a5e8164954b49709517ed182a561144584652fa0bf594969c1176294518a919e4f4bfb222242fc2c48510e12cbf8e20b31344286185e92a1c41f92e5acb185b17f1a49f8338590ea1a46128633c790912464b4438a31365bc678de12a48c3f8ee25a8c8c78b297e6ac3c8cf2fe1292fc2f54321a23c4d8cf17328d472de1464a5670bf4fcb5858ac6136378770bd2fe8c8be0b993d0d4bf13d5942ed210bb4b43b8cf24c1662142f899092488691262fc3e88914a0a54a47112a5cc968b69aa14a5d8488489aa25c528a30ea5bc4d86aa5a282498952c4d3024c5f3265e4ab8752a259c9f89717e30c958a35b49e94313217a50c475571571624acc31369485e9235fc1c44912d1526a8b69734340e2969761265fca5151274c9))))
(br 142
(k 8 25 0x55d6d13a23c85063a42b28b68ee282294cf28a1cad382455714524c654c929c2ae478d512610aa28c716f6057116d08f0a735521272514548c7232614678e52c45fca08b6a1e94848494aca1dc6990f2465144fd7f3025049cb221552d29194b21e6045453927e49c8c9471524a85b49f967232584b895528a5bd432ca2e2d38b2a5628e9185c52333c59c9d1712942c495322968b884e4c924c5f8b890a4fc2a244a8a1124e84b95221e948a5b029286484e4771710aa30c3f89725a122504a91532c48f0c219232894ad2b6832a8a12417e488871760ca619aa152638b08b2ace4e8589290b21846a89d2cc192548bf0bf2c44b92129c21e948c713a32443a4a152494a50bf1aa14a638bb13a2cc890b117e21cc086127e5ec5393924a2242249d254bd)
(br 145
(br 94
(br 97
(k 8 27 0x59414110ca12869595912b12ab09911610ea0ec2f913322564611655c40d64796243c2de508b793228c4585e4841d421c3b87515216c289212b21e42489721e50c4d226354a985092a48931025d2b262184a093907b2443a9b9284bf8950b621c1d8254a11acb488509291e25423c6b2c42c45190d17c6a82f8ca2942fca90a0a1e4ac4892112a4ca8e03d91323c4a9420a122c5f2be2861dc4e8952e22485b1464943a82885f0765c46aa3243cac88510e2a4bb)
(br 52
(k 8 25 0x4e8c243c51cb109518e988590b14647281e5472520c928ccf28a164bf8d512a488890a50be4b4da9a32fe494988990ca44c248d50c21ac5888912a6984e93124a2541fca509a5848c84795214a648870c91522c4a7051164bf0a30a2354639452522544c925262224bb07912b28e24abd95d5f43948721a6548c8a5ac217d134dc97330aab92716153c52c968be1ca4646389d30a655ad1775fca18c90bb0b10bf31d392fa5bce89b521a272b094f12b4b43945890d46443c96a4a4a5650959734e46554525a7046494f44c5949494f2c24349296f54c4a8479750b091e8c887a1a5fc43d2935a1221685393a21e5f8bfb723726385d92a10e9595314344c588e550466c43c948bb25aa39134c4a1)
(k 8 32 0x6633e48461434ac95d1534e4a38892e215b5042112a44c2a694af219230a4b8951121d5611294941ed310c921e6785fd4119e2cc538591921923c8a312a1d443c8b0c425428d5b14425ca984599e4a4a90a387b252b69911422ec2fc4789712a49cb89590761462ec750dead8991472ca00e22436877176ad94a17e548878bb27412a2644d2cc4a4a98a92da25c4e8a31661081bca314a5fc248b30d66789c93112e042a28bb44c91061064864ade4aca7284d4835b265b4318328be09a698911ca0c68787511604d5049716f44c2be3d9464944a83d97d04c8423242c8ca4945487621a21e1fc9d11417e2548983b2b2cd8612e24c4c789169c324a28988f6254274911122a41f0a314e4786487b28a4c44a8890ea1144a44e8ca5d8244a31caa984592d0e5114cf21c6a8ad83191e0fe484d52622da5191319e464b1)))
(br 150
(k 8 29 0xa39850a950c29cb69272ae21e594649911765844c893a862a4beab66e450c4d4a44a85bd71372ac89caaa252a78528d5962564eb89f146a58b09472866a86a9211475c47313912a53c34887962638b293a0e097e25c51c6d09a254b130a56caf9295142e2b68b0a526e54117117e505310b88a923c5886f2fa1643c93116f43c2cca7a5231c4e99e14348430a47b12504be89d28a254a10ad92b14e6e5410ea0a76e4645712be17150d292f2b28730a129e294692c216114a50d5b2e62caa3853aea5e451d8915b5c451c4f8bb68c3c830ca1274c90b3171324538d317e1e4428692c2b6850a4a25451cb2979322584a0ab215b294598a72c26a8a090f33c28467959082a28b68953224943a9794c50d)
(br 80
(k 8 29 0x57c4c4a098d2f2554b09a10c3282282c1b2a31cbb894b1254c3789f286252a8844d8910d5044a95d11e54c66c9f1535bc294da8f21926190e0a74a4751caab8a3176090955144bf95d28a44c9c8adb22b98a715524e5f9291574c4505191ca1d499090a5258855d39286c284a464aa21394a561086ab64ac94a8228e92894afe0ae56c4b89f17e438369291d4282538c75bc286a09612e65fca89852c65e4a795524a54d910a093260cc285d29e54c3a807a5252c4fa42242575131212c472aca05d0e22529297e17c8989518e05a174a713e2ba31cbb0710f24a42c86d1162242f89505e2ec4c94a3944946496212858467d254a4af9191ca31ca909d18e1dc2884a4992ec458870da0735cc590a56141449f1292c43a8a92623957d)
(k 8 24 0x9919214e588d50da1224389d0e623c325250b12242c48b0d330c4a8e50cf1a621c458950b32650f0b314e29497097122134538891862545993e1a625c6f07331c1aac194732a23ca99450d25e4389612e211e588c908f1aa27486a562aa564649611d44855f19e28a33e189d91850ea388690f2264448618d30ea2ec5f8794345157914f484b0a5228a51cb8894aa233cc2894a1a256aa825c791925952129e15b2c2878c91caa08a094352d5708f121354265452be8c846565064aca5052949c2a212e254729625944e96129eab858a9628ab990d49485))))
(br 149
(k 8 22 0x2c44e8a90ea4fc7128e50ca2853ab628c57cd30cdb0216cc794727e5f45f8b18b7a824fc5055f56c614b79a651412c5194e21e56c5394555c5954328428c56cc317627c5394328e1d85850f6d44fc5949f8311c4a286994e134a393d16566457d852ba164548b2a42b6810e4297e2ec1441d9461464f858ada50c4d8b30a129c2f2b28a10b15b4d30a116d690b48c955c5097f0aba7a8786c48556c285450a14e455d7d16117f284878b32a64c453a823b81ecb197e5a49e9b10ce1f4b889e90a4fc594b1050a1e5494549429c6985a54756c9f9310c317e50864afe5141a4434c30a119358d6531628a439750a15f498a8228a04d50425d3956c618b1262878488a72944486990f28a3249f969494bd)
(br 161
(br 150
(k 7 20 0xea9c9933b616229c30c7124221c5c486853a423a83e8926488b15b58c25c5393e3065ac9eb220b65d8a38a30a3324ed8388de43451c58ad21465e9a61869386a84847710d49cc928e268324710c34fcbf09ca1a56cb086f1832d6c88c8ad20ea5185897a21aa3853a421865d9422ce594a79450d235456cb393f60c594b10d358c60cbf35a2b6909a118f5c460d272d231e5d864ad651c5f)
(k 8 21 0x2ed932a2b289d32427c27e58c24c75324a286497e2245d96127255d6509f48498abe09f5a4690a70c95a4a89211522a2ab82aa8e2ec5953928a508a98a31522fcb193128e2689c8c928a59c4594f26228458ca389a2fc9397a2ea2ea648939635949c826a4255c23c389162421c4bf0d3069ae24344f89714a4594e0d343551014a64aca2250d17a51c9c9212a614eba942a08ce8ba8518bb34c284bf12e2e290a821d4605530a151c1a6a09710bd2fc9f94e24e15b324548755bc9f861a8e1a65d858cbd61c5943a8d329c930bd4e45f))
(br 173
(br 135
(k 6 20 0x5d4a104b5472fa24438a1a25ab895d32a644b0a8228257cb0aca282594c29622de5a4a08c7b165d4d9aa65442fc6789b2a225d570ae94f2be9c99f0931ad2708717b21a59cb88712a25f5812ca55d251672a64b545)
(k 8 26 0xb18585a919b64c2f8a713661cae8cdb2a484ac9635945a57d152648b19212d659ccda8218760c909710ea192af86489766cb58348ce186b49b54b4192518912f42d263ca896b09a61cc98a73257f02da96ae2504c912d4e42c4bd14125a4943250d28425a3390d2ae9085f89630634c4b5691d40ea4f52d2fe12c448d19830e634caba72142274588a75a434c6725c34c269572ea48a8e32630e66cd186495d64ca311610cd997b2c617a698732aea78ac817e9fa5a5fcbd96132a434c28bd30cba9b518355c1626197f30a484539572c69e8daa9e5f4ae8b1ad29386196524251c699761865649e96d2a270cc997b2725fc3994724e142a0aa628e4e4b897b24a434a79852ba25a9e8d5161624504aeb3627a3799113d61c505530bd28214e6999125a4f48697130a4956914755c4e4b4aca54581))
(k 6 20 0xbf942514988514a3a9e4b96d05294153cb0921262244bd18663c5b439aae28a495690c90ca1d8929691e42da64a7e1bc4fcc09912de33cbf83b57c494b314149c24aa3987145644d3)))))))))
(br 100
(br 137
(br 140
(k 6 22 0xb8aca4f4a08a914e494be93927e6042450518626c48c8288b92259cb88432fa2a42a4d50d54fca11651f424d590bdaa29d84ed7128633c9093929e49ca896f4b43544ec8140c3549ba3a32a244bd)
(br 129
(k 5 16 0x43d532f25acac95b14250c969712be2f2a68a72de4dc35517)
(br 144
(k 6 18 0x28621621649aa653ca692325637ea081e842a3a9b8abb5264c34ca108f2ae9e8b99372826051702095927eb78b7a3a164a694108f2468ba5a15942c968a522a1264b4698854f442d1d3545052512314a45cbd)
(k 8 28 0x4b423c0de5093a3685095127660454c4dab6142378b105dab6448a98e2408284814dc4ec4dc6d09c1232849d0f24dc528b104993711e48dab1424889192e0665d8d31c10e227a50a5ad984986d1a6224968311421e82d5530931425449d09b0da9b83d86d2946145b04b9425443893f19e5e45893b4b5871172ee12742d5312547433d372462569d95213a23a4085488eb224890b08f294bd09d071034aa62ecd69022fcafa4a2ce8586524e24a50854c935b430d6511d5e49e92b0ad967704618a513233cd696514242d2d1532f42049291e2f22f53712d1b42aea98bd48c4e49193d23a4b4a904dafa2ec528570ca42c4988f19e62c5e8911524f51712d12d48cb291723a6aa820930b78bd48c8f22a49d392da2164f5251aa24a4e45a52d4ec27a9c89345d71))))
(br 97
(br 146
(k 8 29 0x56c17356cbc831322be93a674d689cae24549e87d14a13e1cc9c96d0fa4f5530548a09029d90b2842824e8548ea6b43e8a514253cbc93d28e968275412d2284a987d14a6b56505d9024795d09d41442c49d5348411551c93a16574a7953242868a3840ab65949e8451571645655d062674a790d48c5851d1392465055109715f5946997325a15c3d97921e48c8b95122a2babe87d10a435031032761f451d594642c427e498528b555c9e91515b4ecba96913b565710596b45d42c84e0822944d89d0a21f4dc84f902564ceb321622281c571574268a7851a762d84282f9265483c89b152214878d313a29858a3a0715c45487a2b62aeac91d5440fa9d95d2a28c8af856c9715f2da49a7615c4e8d323a26c2055123243c58d1740c1c425c5d89d10a2a94243529)
(br 173
(br 38
(k 8 29 0x91a5a204be8565214a4b39172f616d4b563121434252b2aa621a509952fe27eae8a0aa229ec08549232ba534b697730a4855705952d14155c4b95f2a25ed292464854322a0b2962485292c2286c095749c484b193f136818c092d2e65444b9852a6454a39214ac21cb08972fe5dcc7983316604c49912b240cb393f0de57c2e90522a5344a57d2e654c6a8b6a2e9d840c96a42aa8968a0a460b2162408a90824b44b47d2ba102b28c09414352915924e9085a95d4141a4378d32a24fc398850aa1f4ac8bf35519)
(br 56
(k 8 23 0x9c90d1aab19592fa4fc1d4aca1653c4992712354c4b505096a8657c23d672f6574a9897049a5aac94125653ca38938a50fa2444786712e10237a76165584938b52769f82a8b221649d5709192e1854e4932c5290b118128c162948da6145055d0fa5642c8499522c65052b12329eb786912754c24cd52aa428645410ce4ec6a93d27e66c348bf2e657c8289312d434aaa2e30a4b4a195520a5dc2c53908a1a4be89327e4f4a994f2b235551032a762765dc508912c624cb0a721bcab86b17e554a793f15945d03)
(br 171
(k 1 0 0x0)
(br 29
(k 8 23 0x93564b4a5225a9188a95d25a55451a0616548d4d04ba068b86a49fa5ab9896894a06b38b299d22e4b4259730c2be8948b52ba484b2b0212d6a4a08ee282bb89f92d54448553037ac6a18949174ac50c9192d27e2fd2712b24634849d3f12e4b5051652464b48589d21a0754b4b290d25649ca0ac259c8ca722be1029189b20a2464792b27a61c8a8498c993f2ce40d5f095abe48ca385f2ba2a42c92e1022c4a086f11e0c44728606f61c9b12349d291195cc232a09aa22a25cb989c8825855316145d3b)
(k 8 26 0xaa4b448c971a640c4987d3021bc25d3f2a21028a955081b0e2c69f94719948c9ca32306b984b4870de5dcb993b22aa088c8d216348d1708f2469085292111e2848c8810d221c4283b9765b4d509da2a2768c9472ee1a46a94f2e645d7d02e2b1a465f4b586f4b48b91530227eb99435bc48ca38792065f461d3b54c5cc42ca3a5a2c6499034344843b890aca454a1890a325cca0836a761644b50d1aa11e1624989920428d0308f2ec40c518932a450c9d8d21761d441494926246349412ce54414a72ac84a4b1152284bf)))))
(br 78
(k 4 10 0x12909114c4294718117e8190b22a5f430951)
(br 182
(br 47
(k 7 21 0x8f20a504ae97b2d658c8788ea7645ca3853d2148c1362983d4e4354478aca42414c095122ab889f8a7aca24653c9e99d27e59c4d8b886f504b08b14ec5bc7722a45c584c08b2a86858a79594852914712d50ca6837ae613240a1a27643cd990d32e5bca3915087926b292354c24c252b092e0c45f8ad2aa294a7894aa24344d8612428188589ca46414a99150a343469)
(k 8 27 0x15f21e61496a524742c84895225a165471615748a848a1a2e224621ab8a7249c8291d1aa10a434532a624642c65429829a162ba1e8aeb423a84896559c55c9c96964450c91a822ea4b58112728e13851d232caa88a895728e50553042aca24d0f09f93d28242a56948e230e4b43b88121a49c23c2d9832f62ec4b4813024345192750c95941484326858c88592fa2046a9052c2a89470934e44fc9c8ea21ab890f5cc18724c4b95f2460a460d710771ad2912b0ecaa94d31a08e1ad3d1535442445191e0a9282634712ca6a8949873165f41399d2ec5c5470bb126b48948a3ae225296ac225a23ca397122eac848a2a12924c3597731a51d394ec2a41c4a994713e4b4a693f14759d291613544e50d04d0a4aa94f1364848aa060a91c44893d12d434a98d520a45469))
(k 8 24 0x10550c9e85c56548c409852d257455d3f129129594c7ab255448c29aa206749c3c8812a21548293f4ec4a51715305513b615294e450d0d040b0e8e861d1d5cc27e8e90d1322944f9792aa53d03141094aca8592322e4acb195523a63c30e14d2927aab894a8e30aa888e93d27e58ca8b6616515324d2923a2a4c08328a60a640a722760ce9e89dac651c9f840aa26a8b293b2a63489c947102b989192924e868a889f92e434b989913e53c3b9552de45d0315121a28e544811514646a915139206544a393f17e45c2789ea463024645952350413d5922a948b289b42c5f5fc96921)))))
(br 142
(br 140
(k 7 18 0x27616ab08bd9511ca4fc0e5031296a42057d29c5847314b161545250b513b29c9f8bf13623c5e97d15a24a42892862276564a694314430b2224e6a8478d548c20434c91246394a697b29e58c4b53b2fa4fc5f85e93b504878734dc58c4a4931374b44fcd50e648c5f5032ca146b3826ca9494b1)
(br 144
(k 8 24 0x4a421612d14c499032056129c398b0aa62c22860aeb09392560b2a0a520bd2ca4b43f927584a085a8b22823982f8fa40c9c93f2056d0511231cdc11432a640c29017cbd5b49c98524652caa8810915cc81b222861032522f4a7272b089228615a5e881aaa44824c50c61d730f4358ae26c399232aa2053709b84fc3d0fe4a42992626e5e90317cab8ca1366a426d510fe2445e88714a2242043792d1622b44987f049a6e4d87d0a921c5f0bd0fa5385b55155c8f0499375fc968ab92d29cd5)
(br 148
(k 8 22 0x408a918726e50ca79262a6b09671375ec53854c5922e2447725a382b58bf96d16d286cc94d30e5f4a796b25a644539171fc50c9b91760462d5d07f2fe2c219ea998f2f62c69b8a9b3a4fc969430bb04350d6707f141104bd8b3a7e5442a4b10a950c4e946b684d961162928494b0aba50c1c45915208e4e92d14e29a761622a6b0840a9e5e4ac94d12d50caeb0a14e494c2881122858a98a307f26e6147327e50c69a56102122c2840ac22ba2043792b1a6298bc86210e26c2049310c59d2d04b902428e0962b284b967161494c28a8a7e534bc84da8e2c2c88b093b43c6449114745c26cd30b550c59ca540c12234c9d9372d24956115d5042a8a090a2242946502a86528cb493f6440de2a49167426e4893a2045684394e40cbd)
(br 62
(k 1 0 0x0)
(br 129
(k 4 10 0xa7584245532f21c4929150622da548bd)
(br 66
(k 6 12 0x15724429e9b97a1cc545232560d516d544914ec96887155162584b98bd2ae2747f09b3322f41522f90e5859d0b090e2c4b988f26e2a525)
(k 8 25 0x2048904e96751ca9853902102498d32ba39417c5382684394edf8892a64dc9297a04dc9129e58c5f2f439ade17a85ac21bf2de204a396313a26ebe869a1e17a8582fa2e395612ce13a92b420a42c248af20b39225e92729e5344e97d16f43c4393b2f21cc9289b6440be4ecb3ac254c2ba6794d12e27c518bb2f645c539154dc928ad1125e45844e92512e29c568892165e8e51dc0e517c4d8bf584b3840a4a274bcaa2069152408cf29a0c4bc885b22394b109b9250f22ec5a8a715a25cd31610ae97b5948a9571529b94f216c3892ac64fca887327621c298e5093204588e216216d246204bd2449388793a55cbe8b78c09152f4a695525655c87a6e2ae398489154ec4dc4dd5726c33c2a44e8770e65292b27e5449d9374942a40be4ed6d2f4675612ae0a9674a8a4a24a398a98e243a820532aa9d9372c25e45494735411e2954121e4ec6a95115129c399851392ce3956115108f59da32aa4dd2d)))))))
(br 147
(br 82
(k 7 22 0x2522c22f43b99367c4d95325650c12507e434bb926b294b6d450c5327e1a41aa9e843d5d33e50c2da524fc9294b4ec4342c52907e918bb94b07e2c4290909372f44e58129a4f4b8a0a10529c4f93d28217ecf8a5aba33c4d8a924a2525daae1291372ed630a65342ba94aea3549090d2c24f4a104fc71167126cf90d4a4929374b426ea092916217a9089b2b42c2488a5b3e2a64fc54a821449d)
(br 72
(k 8 29 0x13f09b93f09bac258d05216b294d137434d482a94216554d550bf64c9313f52c9591513f4f42c24f4bc89d21a454c098729a2ca9c926284aa8b1296a180ea8294324c690589024282850548c1429f8bb1cc26e908b2a4628cb397122a5aca590b256cf80cec094d352498b1a7a4aca195524614eb08a129627a9f9155744dc9c84984d90a55429d0521664d6529a4549e854c552964fd5d2ce2be34ab20aea520934a46721a52c91aca3949fa320ae9934a439aca57c9594b13a4dc67ca121e31650d235041ca398a123229ca18c38b0a1e204af94b0a9a529b94d2aa4545951924c5852303128c504bb091a7224ca993a12914e4fc3c89d5b44094d2aa6a85d58314264c6793724607328233ac6394588bb1469ea7617e0ae2aa8293f2321a4bb94122a42c9193b28c28c9d13217e5485199e204bd)
(k 8 26 0x246b289314633cbc91527a15cad87b2a61029090d1232ba27c8788792627ea9873055346518108de948b88a719b0f48c87d02b9462050d126274ad04e56d14e56d3b13b4649e8d521a3484e8ad16515454854aba5f856d612a69282a93b29e52caa94d24229c29cd51391e49289da2a142b093d0b54fc2a4671292c25e82b96112959d2d0a30c23544f87d0a629c9d4141ec2844a4ae88124d3b1633541cd830a928c8684993b2ba5dc8695929a1a4a0a6e14c285210b11025040a92043c8a316a94ac21268a8850d21f4ac90d2aa2ca9082b44d55d530c3a829289d94e0e6958ae97e13aa589688509d16a4983aa961cd0b15b12927e5ed3708114c908bf296a1827240b021fc3b87913f35414254a5229c9085094614eb08b54149b)))
(br 77
(k 8 27 0x25a9c85897119927450863206296b08731534dca395d49425a4e93943c24c22a3b881a6e1024483109a1f4959411265884b95a0a51149d0b6962454b50ad27c2da879030fa50c519812a40aa4090a13d28ec296d2ba414518cf082224549222c2614a105f16296a52094a4a5892b10328e4ad370b1244c497713e1a4d785313952c519510ca538a894120a554b08811422a4a592d3540910e61d43e8412c52910a1625086715928c3484dc592d4114490ca27c0c48f1375845c4a709735410ca918722a928195371aa59ca097152c126588612c662425cd52969f858d3f4e408c949991423542a4814b519)
(k 7 27 0x3097a5740a928d2556c4949f0a22a6589811222842757f322614a6892a7a54424a3fa562ec584a71aa19e2da6a8b093a91892a8e24a9b8504b8a4a4dd150ca05193d43c710a32a62748293f10f27c1dd375841483b0975045048189d49457c4ac5189127c4785f07333cb10591625388781717629c2987f3025f456d235745742c942165584bd02caa22f5154a44e49e9151aa51d17))))))
(br 140
(br 84
(br 72
(k 7 19 0x25d474e40294f13e0c4518cf09743c19cb514217a8292724611e9e89884ba7649c5a90f17e48c508c09472f424d1d06f33d370b0a7e40ca294f2462fc9b84dd3f28458d4d15b29a8795d13708f2fcbd13b2c68e84153b0ce2824744b97a2fc4ec630f648c818be948e5)
(br 102
(k 6 23 0x23a0a127e28cae91d27d290f219cac94d26214251c14e4792528a2551d2aa818ad07943c2d430c791d44b82852916c27840c9da5244cad87b19431c878972645bc56d3725282921)
(br 97
(k 8 25 0x10328a65c5d97917e5cc40d2309da7ea395d1612829c85084fcae95a5140d4bd1629486124e5548297312329ea08918753022842087d2b218493955164505390a1354908a28815842d422ca12ed5b14521e5645d8a688241417cd56442f49495913b51423a40a060815145e971069604174410f25085084128c9393d20a4852501a4ad56c3082f07a2c46a867286534989610b52ecaa8948bd1aa8b85fb2243c9c89f23a968605412421d4968bd0d54c4349832e21f4ac8b123a1e482a260a120a49c378412823d8c0a1e2ec95)
(k 8 25 0x11719e0ca9485b1291ec4b8588ea5140c48995b09a1847290229a4c863a0a08f4746390a25a90894a4e13c05391e8eac24f44a8992b62fc4b48ea5244c23d45129102378970dca526049e94b12a56c89a0a48487097354226cd840a4624c3790f14128c4b8bf11e508a39292464149388ea7e574819214dc24c4f44e4a5a8251c505452c29d8adab21d40934ed414a427c1953b35445c5c49fa761184998318c24c5a90f2c40c6a38934740c624d412141d40d0408d5504a392913c4dc4b94e2263d88792923a484588970f651819427e9ba3a3c94517143c2052913e0ca5a89713d31c134d511d2144c4a1242968898968cf4dc4b840a4a5981bd1d09729cc888f14216a4f8aca4a2ee4c92109491e588952b616227c909450f66a8a394b5bc4943d92928a195171314f44f51340c9b))))
(br 88
(br 142
(k 8 24 0xde2764b8d518611ea3893254bc8792ca09f8624943dae25045398512e6384987b2d49b892a5218340c918d508192ea38791232d4928c726e14e2a21e4910de9d9851135c40ae96ade09b1861a87d24c1bc9b8a70774b529113092a523553b2cea08d5a4e05f29c8988b11e27c24d0f08e1264d85392e0de9388194b28649c96b222263984bace1e429c478a1a2634c149295c410a5390f13e24c69b0a30c4dd25594810c712a3549392914e4dcc29472fc1cc276244351461cc93094a4a14e9d94717e2a29c98540c5448189328634c8792731a4e47709112540d4b1295e440d6f04ba8a4a52d14b2525853709da8a9185453b33c29c4f89512625c4098e2865145553b12648d131472066a8b20478f25049192728a4a44093f1669b89ca4a252494bf12924a87850c5ed654dcb496f25a68cc798527e0ecb88b7afe48c819a628e23c9516528a898a71aa31cbd)
(br 139
(k 7 19 0x569021610c24a85154756c908a2a4a28a19c3baaa12251496939664569864f49b825cad05f89b8c259caf94319eb292228a5653d2b6102618a0aaa5c5130b18a14dccd04d92219a24c4d88f0811f4a3a6e5056f16514727e33c9e94340c969374a42844594d17a4a4a087f0f624c5a8bf31c554d5)
(br 106
(k 4 11 0x14e4da7628eea9a109e1a48784da624842fd23)
(br 145
(k 7 18 0xac853a5217a28e818cc91e07a2064892a2b6c28a8a4a2a2b882f5430765c53930c40d6f1394dc2054b13e0b1a52819452964e44b8b78ad2842f92507614e4f57110315a4799a15b2b25349e9412aa4e44f8a128a9d8c399a2f52714d2e227249c9baca0c319ebd97a89861c7926e5d44dd6115937a56d652822726185fa4e90827c3993d24e2e6569420721f5650a340ca087b0ee2f4c7)
(br 144
(k 1 0 0x0)
(br 157
(k 8 28 0x24444d450595132457b2d252c289252ea58c9693104549712281885376144731315645946928203925d71039a724c5671470974c52909114727244cc34fc23c2398e13910a5c4973341414a4c324a584968cca6225a5e8cd26e252c28a194e5085092514e52c9b8b30e62449695949c5146389ba523e86148111503f1dc339470d64b86791e4fc4988989327e5092d06d29c9b09124e29a15c5ea6e1229882698611e4dccd171102398c38b22065a4a594f0c624ca68a1129334368bd0ae2cc5353125a49c61a1e2c21024d94726e1cc5f143143204ac87d17a694c691525a569550cd1bd595391372b249c4987d1475849ca4a08a1649c98e2e22045e91512211e4dd0f44c7913712235a5ec61a1e1222b8cf14e1369395513727c2069b92a282898c70912264c45189b29a9c831c592861f4cd1711d4b5)
(k 7 23 0x5a4cd2a20ecac88f33a63cb88811264b45e94f28a30c5c40eccd0cd244678771472f49e9511422c69b94114717ca19270c359459466a1e06f40dab29e076c7ab61225384dc9114710263c9b2ce57cb594f24e30d3110f28e27d25)))))))
(br 142
(k 1 0 0x0)
(br 80
(br 130
(k 7 30 0x1bd1314e1222ec4f8a715a15a8b85917a614b094d29e4849f8a3246122b994b13956c5cd3128e9b81d57b14e4e4be8732ce2649fa7609f2448702ba6e2b44d84793e668244951263345d951262618b88bb2a2122618348c32b44f94713b4c458cb899b28e4c44fb0209f244a724a3352909ba2653c9d94b2461bc518770f229c1a4cd15a2f42b98e13e13e4389b20449cd5)
(br 148
(k 8 23 0x48c93817ca094558c1a44fca195125a286c087930c6859b282244ad56c50c91a6e13d34215d5b2e2544a0a1e15a2ce12e5189b17c24ec08792a23a85105f50c2f5850c324428d3718e3553b017c5e9610f22455b21e61a8e026986ad97d0f650cc792729a17421d7f2766684ecad27e2866693e21e5ac9195129e57c30d3b13b504cd8d50b527c4fd4318e49cc789b99a27643a6206927c5bd3117e4b46a9410f656c4282187549ca704595b1a62fc9b8c724e2f8a72ec30248c6687b12e6194f18e19a4f8870c326cce98f2825943683797a29c5d8bf0f217a5145d8794ed25)
(k 8 24 0x29c29d231462b45d8bf27aa296f21a45c45d3718e354a38bf8146a08bd16528e9c93d514489710915852327e484968b2a4e17ac080be43c5d97a2144a8610eaa2951306244b893d4ec21e5e8853541812049185d0ea5043c9652f52530c0be2544589f145086504bb2a21843c8b530c538910c321a194c095125ab88379a344c9e8d52de24e9b8c71a444c2b49d927264968d53022445f8e61611aa2fca0a8e4f43782d09910c4794b31a28e869790d5544b78c726e17a3551324e29d3110d1aa1952654d1224944093621e30ccd)))
(br 130
(k 6 23 0x13629c2f853902bd88f11656c3551314b4fca0859ace0c53b0aa92228cbd0d525437e26ca8a6eae848a4217a346949392ba4844796530c2629bae609b14e9d95d17e2b45e8bb24e28c9087731c2a2989295bc31ccd)
(k 8 28 0x13612e4f893a9a2766694528e1844a84fa2624e44c66ab2276565310c0acacd97717a2ca27c3122fc699434a5311ca2548989897a5dc308d2053a621649694317a5649389f1a4c88952265f4b78810c25dca6ae22ca4c47b1310ad03b12e5a9731472fc5e8a30851cc2ec5f0d323c4b50d31a5dd5b2261844a98609f4ecd508aae24c4b782fa4e2cc2d49526e34ca38b8a864347295d2965cc89a820ad31c6686393630c4889692e9c8244850fe16630cd311612228ca38751e498861ae627ca887316a30e3e85c513151514a585aa4e9d89899a3945646686f19e194398c711625c9d8a316a534b281ac9130c4a8619024e456c4a88114e5e89f1aa81a4609ca6e5986791e15a4d8bf1462b68689d96a21ab889c98e1766a82f84096a2b52912921a66a2e047a264888524e31c8687310e534a389f12626c6692d18635521))))))
(br 144
(br 88
(br 105
(k 7 21 0x16453c732c21265287d122134aa92b0931694a496a3a12226ca71293341611e51d0be1f46684996a2f4585551294b426c968522948124a02907a2d49119a4b4a09230671dc3e8a5132204ad9034dc448c390344c2865d45394d25a4954f2c2554959371ca45c2b94211d20442d6d1422f4899250524dc4489925a9885e83c926554388732b65949689917f294818a127a4c4d5)
(br 95
(k 7 25 0xa71520e649a3a40c4753124e226af89885914e4e4a105491e8585090326c48c9915b4dc4744292d4a40fe5289b2523551708511d23c474569262468193109344c50885a4a2a4c30570949263989491e1266a889a0626e9892211e04d0ce3c94707652c9886d0e2a999514e5fc44c94a6e1840d4d504b0dc44c505372962f83549128293847a5a262b48a124a31cbd)
(br 106
(k 4 7 0x14a49c9184ba6e2443e931)
(k 8 24 0x18e9f831d2d4f4488284aca46a18509314e418e29496a4656454cad92527e4e4b28f2a7896a961f44d8448b294266898891a265fcb796d2d239427254d132da5fc5394b1a92449f87d13661d551312269ea9a21614e5a42b24ba72554bb94f2fe91ac20e69384b8958e513e284394910fa295231134fc48d4b2ca3341cc8907917a3953924e45c810cd0ac92d48cc308f29c3e8a892226c92a8e0794e45689f1362ca4b4a12fe29c95a5212959424c334a1a5250851ab24b4818bd2621f537026c5292554c9187913d4a4b2917146508a910a5649684a49730c5e96f113245410b0a0624c1fc77113214224bd0934e42da5e89120625a948c70ee294498b690a3ca3a0e60ee4b9311321ac6797f0fe2249b8a708194e4889b89127c1cc4b95f2964dc8592626c474a689b21610a24d2949c30ca109b20627d13081a2625c2f98e4944dc5188e8fa8b88e9231022ca605290a14e4818a9334b5))))
(br 102
(k 6 22 0x459371862b45a92b27e20aab92722650853ca694225c95b0e22629a2a5570ad544b48528ca20a378a696a1854e45492b27a5bc868b55c4ce84348c245650529428b8a69a629e5bc5492b2da949030ce1d4ac91d)
(br 80
(br 137
(k 7 18 0x15310e4789b0ca1cc1e43987f0b298e9189ea5a246b794d2be34ca50a5204244244a53542f4a905e49e9165350b15234c6ab0213d504ca8a91022f44b8a72562ec3989f2be54c2943d4dc22d69091053354408a52ea2d4699372a21fd31)
(k 8 25 0x1c4bf8828a694e4b448cd31121c4a504c94a224a68e60f45350315715729c4153109120a5e9692aa1cc9593f27a0e6b284896a17614648d292d21cc5f16952c59454d8113f294ab94b2865f8a5891a524e50d49c27c4fd0510b4c44fd2b0f25446992d28e6a856ca1b024d84884889cb02302244b590d2ba534ba89cabe948d52964ac14d3149c8189a14a1235947130215b48d4327e246b992b2d21aaaa84c9294b414ab09792ee544a69431aa554c08bb25a828b88d54c4c30594458c7415391122be968512d227e54882b0214a86a4a0e20a5252394958c354cb293d1220e2638a594329d2716b5fc478aa9053545dd6f063a4a4d84a547246ad89c9254354101cd290331765284c8a526c98a4e1324a45107b2044a5410bd07a176ad9772e64b429565152204571aa5a4c49472069b917))
(k 8 21 0x25a2450522e12e9482b65ea0aac86189a25a5f87d0c3494538a593d1264156d15b28e554bf84329629c929770ce50c8ba060b2a086194d2825a89892926c0fa9490a4dc28607a9b93154c959552962d42da94a5a48c51ca70a342c4b461043a7e14a459812562cc3e89b13f2d57f0a32a65bc499ab1fc4dc538c310a2fd7314740c1374b437a0a1c44884d10a40c4d99e8e8a98c712611696896a7a23a818cf26e3551309305712922c9296118e5e8810fa6042fc6709317a6046527a2d527))))
(br 148
(br 88
(br 102
(k 8 26 0x2052307e4fc3f83d2722864f48b85f30222e929651235bca112322e8185c52511e26e1d8584794ec6c4149020f2428b194213756d6f07925c5e44d0a117d0f04d8ee2644887514a19c284970a11cc618a30b32b62b8b194721e4750318117c07681ada1163481e44887f1243a94e1321e44d1bd0a71663690f146428ca83b20420451c8e8cf40c290a8b322beb887a6984ed371020815b4bc96123a81829d035c4224a104c87f12e29c590a49884f8a313622433a4a0e60ee5182a8d60c4538d318e30c6910f17c26813e9190f12eb88731464296a13d2d49384dd991bc8a9650da5f4d68878f210298840cd310348c6388f5b434c9b92e0f2205250be2061dc4d1141e44743395740c9f85f11625ca9)
(br 97
(br 146
(k 7 19 0x1b49705f8da508368a217e3487d1662fa22e4fd7124c56ca285995b4fc85981256b4843c43c935c49b0ad06d2845190a0de2fc8f1471141dc4996510f40c8113f28e2844b89b2465a84fca291728e604164c08bf21e9c88f216b89ad10f2ca3c849a3a4ac3384090aa083c91d1690a4878b310f2b4a788786710a1dc93095a1e48ca308506910236a825e85e84ba062fca90af9264745989b11e214ba92b28e1d43e86708b2a53b)
(br 175
(k 7 22 0x8b1c41a445cd328a1f45287509a214770a60ce4792b1225b41a6458522a41c47b0a111e5182c8269220e2134548ea5fc4e4a128228e149151154ac8792e21e598a390f049a764b96a08b1c427281a465acc094d28e544a994115b5148b847a1650c4f5632624acbf)
(k 8 28 0x45c40c79095a8a4b93b0214bf48cbf88b92e1bc2f50b1851445489a123134b504ba765bcc09592a64fcbc9452ce4f53901d54730e5bcb393f28a42c56ab653d2d0bea8e2b469ad22068a8b1a4e15a664a092b2848e90f025a368592760a41684522cad0a61a424c850fa264548b509343c15b48c24cd30a62b8b528e1f45489907651843c5e8b24b87b0bf21e3383b8731d40768792d1a68e8ad9362820de45cd30ad48c26d0f20451c8789d9472848f17c1264b869ad22463b8ad07712e23c1e94621e2587509329e4749384b1ec28c338495fc5987d03b9261bc3d8970d219c3a9470ad14625c4523a2462c9172824584b9320974b4a08530d24084b8409261b49e8a12141bc5f93f2865b4a993d0fa2cca78a51462ae21e9692e4ac428992a42fc4b8428ae24c3382ba1e1a61f869a1612e8e8e622e474878992d471)))
(br 82
(k 8 25 0x2f848c8787313617c968f20f248896a8a23c25a5388f0be248879230fe0fca785f0f49711225a26e4b4918710f614c7711e27c5994520424d2712d1a41881649711c12329c9f26e26e958750550e21fd0f0531264d88913713948c148810f2246a8849a1e24eb089b16445d2528424c2763c96725a40d0f47424c878b30d25482b52714e56c9593b21e49413b24ca119e2cc9383caf250c5183b0a128653887a5a24650d5b052b88494a14f41dca2891052b683c8a14c426287a3a12e54a820f249c25a36a8a1644788912724449c450ce25a40d1d1032a4bf14f028ac08da928a294e5089107a6946557d0694dc262b8a822063c8988a72041264dd534746788e9714b414c4509328cd3)
(br 56
(k 3 4 0xbf1032d44288f)
(br 77
(k 8 29 0x11525c569431462444f9632721a44990b22e2d493849952126b89450930592d4b884ba06494a28e612656c5185a8399222243a84b8da28c458a904523c08f614911e424cb089a0f23e8614548f2408519572853b10328e5bc498b52fa2a49e94129a49ca287f29e64c598a32ce5ac959714c492a1e26e6a83390f34c24c5090f256594bf0ada4e17eb69591a625c8b94728a968b08aba826445a8b48622a4479850be5944ec9f8a30e633c4f8ad1a651ca79170fa2d4188c2ace968a9a1e2a640d7f0b5034a762c93128e2fc4b92d4dd1d)
(k 8 23 0x1220c754c8b86305728c95a6e14c4dd5f1662a62cc378530fe14e43c9e8892a245d410a097a519590a257c859a61312d43d8b314622c5e8b19a69184c4879228189ba5a12628d5b0474932da4f481849a62504474499aa23a4288793115c4c4512442d52d16d20642caf9230a22b42c8b513229c969272b61b44b2fc4ec0f51d2725d49f89c92317c4dd4f1661fc4e4d32b64b89b8a0820440c794c5372b630a5a84ed37474b88a093b17c9116d4b4730bf2ae674959652064ec2451d28657c6996927a56c96a8a26e928a1))))))
(br 80
(k 8 22 0x928879264d85706660cc087b25628ca18d52462f48b90b0891360625195f1761462f45d8a750c57c5190e13e4153f16a2fc24451a1e09122c5ea4609a27c8788109113f27cba8bf07a4387517629887851a4657c8593118e27e5382997e2ec54d4351414c4387b07c0ad1348727527087a621c4538d517e4e4af91727e2750309f1462164d92322e40d2d03a9363c84588121e2ec1e8050b227c768d50e205922c21c5693a246408bb08b27c22c4e936348928f620a3a82d44087b272104c89275053f0f211632e4f87506f20655ca78932b424da321613643d471634ac4949d05f2ed3112714128ea28c0a1e9683789e8ea0144f9250e21943c89d1811764090a1161bc5f865244c31250594dc2049da4626e81834a8a13ea393108b24a514ad123244958989374fc9e87915d43ccd)
(br 129
(k 7 26 0x8e2c2534a396724a2ae98a1e6194504ba8e8e84996a122ad84b94a12e8b83c81bcc31c4bf0714fca18a706f2769b83388b0b548ccd09f02fab688b322224794c44886f14755c1a55b0671444f89d24a2d50f2b2262a293f2862fc8b8a726c27a59c9f91730c8e861923584a694309a29c9b89b19e5152d)
(br 94
(k 7 23 0x25ca310e4b49196109c89128248c958de122dc8a30ea584c3105294538bb18e21430c8e8a71120e24e85906623c2982994a1869184391d2b414c912fc31c8102b8f20f2354c31761464589d2622044786192e2942fcc743c0de24ca392b30c5187521e0de98822c8287914a619270ce1d4498be21e268890fe23c4088e92e0ea4744092312628d6119e2ec2c898a6e29c65)
(br 150
(k 7 23 0x879810b527ab68d55c43c8a1b0a534a3843c7159c56d3f26e1465285c456cc321e35527276286a093728e828569432fc584970715641595c44f87d30c414a512e858a1a9e13b2aeb89470beae24eca396331e354c889721ead852a8229ca684bab2144a784d48c4fc938a551425c5aa2e0518e2b696933a614c08a1ac229c58537136127414410a233c53d0f17e42d1d)
(k 8 28 0x9b89382188e8f25d44392715a2444e88b28aa997d28e4985a97e24eaf89baf61674756b15f45c29e8292542c30c30c9356c26ea985851d51ca6861b025143e83792253c528cd0c64c50f08725c2fd2b02d8bb24a56c9b8a092e29c21ca31661d416149d4118e2243a84924c1e4992d44589d06f14a0a1a3a3789727e4889c8821440d2644538975049b09b2045d824c8168c18cc728e0651a44ddb34c5050691274dc6a91d13458c4384789b0d2164318d50fa3c8328a98f28283483c8b64084987d0ad4c4a293a0ca16c9117620a574a785b26e2943f9472a633cad8790fa11c2988f0c62ec4d9160f20cf26c378590b63294613618cc70a313a4b8338ae9265aa1e2c24741048e86189f1bd0f14e22443c9b0fa23a9b81d44096a514ac8a32440645a85d2fa104ac8d564426d252153b0b50a293b1325bd0f2e22ec598a307916c2f87b0792d498856d3b1f4a690512e6189db1e20a5283499a24523))))))
(br 118
(k 4 7 0xc32d427d372462fc4c8bd)
(br 133
(k 6 15 0x50c22d4105134c3c9425d49f84f84e48b2042943e95f31c678a6932968b088a0d35cc2652d2d45c45091e08b1361e4368b54b4bf09b14212a4c8753543545f893122548488488a122647953152224244991aa31cbd)
(k 8 25 0xcf21e22624696863916246b094512e14a5f88789d9632965fca994d48d2b10324644896a724fc69a7a06948c8108f5f42944ad5328640c53939454455370898952da4dc4f8cd12230a3c89ca76346819631ca91aa20b792e29d231a62041f84d26e4fca089312344c72ab21225e89d9391ca2a45ea4a09717a0735fca124a1a64884894e0ad284bf0a32e69b8488c329e1a53b1412d41a47d03c86923d2d09294266a4612525ab884d2765eca68712de59c9ba1e26c8aa8e27644c5e889ab25e45489b22a6a86389919e2d44093709a54c5ea4e21e21e5c5031262a233d39067aa2968a68f226e4e44b4aa941664d088a8a892d4e49b8910a24a89bb0a0de67a761694e4bd1513544dca904ba065ecac94125654c25cbd27e29a698d50bd2fc2f52d26ea38498a397a4dd791593951d)))))))))
(br 137
(br 108
(br 136
(br 100
(k 7 24 0x49c49cd54fc9e847aae5dc8b93712e1f42b8d4a460b248c9d08726e4989b8e21aa5d9521b48683689d90e6344797d26e1144d8930be2ec3898508b1363544384c93a23c1a8bb8da0fa4b95243411916d7712e6344d89928a0da48c5f21a4894e07b27425c8f2f41bcb79670be45c16c3789317e4397d0a954c2746d12e23c8698613a4489b84592e59c2f86d30a5a473)
(br 95
(br 89
(k 8 28 0xb703193615d3f0630ea4b87322e0b71cd5113f24c1fd2d1174243545d8620ea478958952744c84289392a0a24e83a86224e514930930ea4b8398721742749915723c4b5175c42542e22441082f26212cb709220c9d2b617c3a92d0c2122848711511743d82dc732144dd3f09123c4c8932f413aa29522a228a488969362ed0d0631325444a84bc9e933272174968b75c44c93a13a8284289112e5e85bb162aa2dc5e89923aa983391e2728b85ba56434c3)
(k 8 24 0x8b25c31c4c92b05928a4742f98654c9b88f2a422c670875448484b8e623a1bc349361164889312711e19c1087122e21c958912a622c7b05490e0991155507b12e9591d097274474930429aa4349595f2320b4a889d0ae4881645f2f4a709713929c9b88f13610a8e83d05f24433825c9d2645547b1394357d0a291d0f621d9304baaa1cc4790923a17c3d97a5443e8a215221ca892b30a1242f90d0aa4243487d12626c338338f64483d8ad90e18e4c97608712e549371aa434478932a21cc26c7b1223a82753116927e504209912629193730a4742188b0f62245c4415850c62744591d25c3a8a709d0ea4ac2784d0ae1242993711615428891106256378448be1848497a099a3a6a9372561cc1649d0c21364490a08a274991a52a22d29592d43425c1cc9d27e19c2246f1865a4988488c25c41c89b0591a42f4751321ec4c50d4e4b7))
(br 130
(k 8 27 0xe2354a71271653524ec6688b18e4f53f22e1029187d2a42249504192331c448a72642a4bd05486a8b7595392a2254bc96d0ae3a89198613d48c19cd514e5d85481bd3949c7b0245394644d8c30a2264ab91e0b72726a8cd0e616ca8899176998a093d2a2282668d52e21fc2a43395119a9c841976424b309515112322e1d4cb88129e26c8caca505370f630ccc90925c21c4fc8312e30c5e875212224378bb5bc4dc2443e8cd2ea1d4dd90912e598c71765b4cb97327a5bc4793b2a2a981a4b69710e2548c317a2b65b8a707d0a631c4097612a4b8754b42cc6385ea4e1225b84a8ce24e5385108319449dad33245c4e4aa95227e4e52d09fa724244f5170d249c3292d5c49d)
(br 75
(k 8 22 0x2f24f44c8849392da1662da5ba565145151d0b71d443a5a2ca4ac30c2ca3a1bc9c8cd10e54828881504126338711324886153723a56d330114732cc5493f1060e68e88714e244bd15530e4ac4a88e97a4482cd3745c5544b46a51d26c5e8b312d326a79971692244ed2b12b5044e55b1374f44e4914bc4dc979532e21d4bf90912d2dc6690b28221d5f04c8a925626ca28750fa0ea4aa5a244bd88e9124bc20d5f12b504264a71391753111d2ca4dc3988e8b32749c89912a0ca3a82dc7310e4491727a0fa9580ac55c732cc9e97b1164fc9c937216a996f05b87320cc715f17a264a7035af628a849220b31943784314529c4888718e54a4616e53c4c4919395144797116645c978918c70ce5395f151272514af92f23a2a24993b17a4f53703194e19c3d8bd5bd1919b0cd2ee4bd3718648c438a892d3225f44990b2b251443abe31c458a712d26d0d)
(k 7 28 0x911aa204244952cc4385994e10e23c4892729e3d8c6ade6e42ce379374c44dc8913f31c18c4393707e4d8438a717a5b837859a564f48b91909d12c2a81fcb326e4884888529c298690993342f445c9d30c1aa5386f22e2f4848860fe2a42f91231c0e6638bd0731843185f23a3345553d0ea15c6a8811861f43298d0992143d8b30b214c8c86d2dc2b24b48c8d522e1f48496e274548c322c2441f49d0ea46431ca921d23)))))
(br 160
(br 106
(k 8 27 0x6483388e9229f88107b24c2f5310934bcb4854a7609e8b2524891224ac8c86d0ca20c4596e0872fc990b714291819ca90871ec9189517e324bb0850b65cc5f93724e4bc9593d23a4c46392329c16e29c912d218eada1209920a48c911024643c88917a8a8b30bf88ca6e8282cd330a2244408a91494551d09da725089daa62b69e9691054b459c50a4e122978c193b4ac1269d89b95b2a4c911d20c4bd3126c26c0672542aa1e26c2b8ada7259840ad222c4cc87097ab6508b18f61364ecbca6245466c3193d2325744aa4620c133274b74742cc3393210e478509261124c44c89322a638c91052ec730b323a2b659d7332e4f49592f0b355c87856d172fc4fcad97a232a784acb315c20a5991749c4749da6222e56c1fd2748c27e4891d102284879310be48c26c8b1065b85ba2a1521523d8c92ecc304fd392844ed0f31209b3253d22a424418bca3a3120a2bc88148ca5)
(br 99
(br 82
(k 7 17 0x29e1429587f27a0be21e4d92e29c4145b0730971e48b88914f4151d082a9e4ac9e84392e23c538478fe2568e87a0892564f49d9425d8958bb09743d2307919c43c4fd2b23a29e5d8893ae19d390c60a224a829172464ac4793d0c625d73123286246cd83c9124f44591707956452410d5b0ae42c29a5a0f29b88591e2ec4eca70ce1a4ad)
(k 8 31 0x4ec3f81e52310245c8c88b0ba14c2388627e19d05256152478415532fa5149b927256454988791424d8ad8e60cc9784c8ad27421c4b8ad1161cc87b2e1192046b02e95221e4e92b25a22c3c8cd0e65451d0a90bc26410e4189b0ce464430a11fc25d2f05e142358918660832646908b92e8e8cb94f22a43c8e919414b70870ba10e508952621a42dccd15c4b44c44c4b72848286942c25c9693119a4142b8a10d2454a710b04d932494449522462e8970c21365086d05090e8287322a29cbf04493120c4b50f0f214e4b91517e1cc93017c6d453d9b48c7311e19c9915205d21d1d0814641a46d20a29cbb0b727e114b889513a56c2ecbf0b224c3684c94e05d2dc498bf25d0901acb710a4b84395a10e3c89f91e0791cd5b0ad1124fc419161525d8828568be2a4990ad154464918d221e4989508f2a64e81ac4793727e569192562544989d0fe2ec418ebaf29884e8a88a28489f85b93f5d51513129cbd))
(br 155
(br 77
(k 7 16 0x8aaee1024753b17e4149392b09ea5e2fcbc8815a407e82a7e276102828a52dc23a4991e19224c568b31bc43c3249310623cdf98317e30e8293f2642744bc9965c0990f4204338934642550f1274e5050952940ca528d20d2204529791524f5b925651464a662f247531)
(k 8 24 0xb72924c40a25d97a4cc8c8bf0ae2328e86711d2663188f1454ec2b48e92628a4c4a105fa5eaf8b991517e12a1e86941445427e5b8958bf29e5992f07c16e8c953116274351051ac15a1ac40a7e3484b0b748c15c9193b20a2dcbb14e1025249f94f2ca48ca985eaf20da4548b1844e42b51526411682a7a2842321948115a2f45d85513a08515cbf0d21024585f8f206a2fc6f0990a21153d13d1192f49311d54c50aee12620a538831769385b91524623c9d93314e9892224645425ca70d22a445d3f0bf5a4c90a70a724c4185b8ce96622c348e62764a81f84196e1063384194e16e8784182e324570a90a74ec499330e64c40b83b0a24b85985a1164e8289025144794a14a0b35dd051522043489508c9232244889511e3793d1160f25388e90a2b4152829061265083986f264cd))
(br 162
(k 8 33 0x11508c97a59ca994f0a20b4498a715a1064892d13212a274bf0bd09d49c651231252da4646f1a42465eb4212b176408a71322fc5d123595b92fe14f48d690328764e43995356c58c264bf4fc0a217413aab8de4cdb9122454aa97f2ce4fc1cd191028e88b91e10e64839848c4b8b22a644a3a49c4bd2b17617a1cc8319a25412e5e922184648464b31262ec4e8a7152408992142a4af840a2e5c4568bf14e081164870814b410e96932334489420a14bc5550b4c4152649712ca4b4a98692565a45684b91e4e444864a2a23a5f85f8c92d24b4a98ca22a39842c9690ea7843a4e1423252f095054a7e968a7264474b308f4c49b13923a123171144b3b7212e9f95f22e2749d95b266454592fe142938b893b3244794a2b62165e99d306284bf84aaaa132a88b89925943251915b29509)
(br 169
(k 8 28 0x10659c9b21624c4787b21caf8bd1762b4ab93d2e62cc11e1ecbd93611e6192e13d294858b315c56cb715b65c6ec9293d45456c5b91d4ac42d3112529e9184e51d25a26c4b8c32565f823a9f93613b4946196353c958571592dc12ea79662f217843c974f4c0841abe10517348cbd8a24e49daae2a22e6bcace12d2564d9312be85821c4da3a264969391224f46495b0972b6245052be42c4597e2f248cad93d5549d04daaa2845d87f2be43c958bf1235e456a4e05121c4144c4bf23a4b887aaa12eaf88e8ce166848853366044b482ace15a4ac8a8c914224c43a7606f55c988991264d891856aaa9382ec438bd144498972b619d0b0cd90f13619cc09675e44085d88224e9585ea3a21e9d95f2dc73)
(k 6 19 0xbd21e262919332722052723a4b4538939365cc5685e91e25c22e5e9311712944093b10f4b49c84c4bf48c0a2b8a9e2164749793b22e216a7af62e256896092ab68790b24e59429579272b48488a73242fca1))))))
(br 152
(br 142
(k 8 24 0xd212e4ec55d7148c9985e84e9514ec8a97925a2f2919632668794315117aaa848c5faaebf88788798eb38878c216e2de25aa891555cbf9a32ce5549daa62460de879aa2765445d88b18e524b192b21666cc797d0c2564539432a659c54c998bd4b48f0dc88755c819691362ae54d7132a0ca1e54310f59cbe95520c54c40c354a985d112144a483514ec892f0d232ab49732fc30a7e2f22f44fc638bd5bc539331aa12c308914642f2ae8752b217eb791927e554549492665a537)
(br 106
(k 7 24 0x5089389b1762a4528c72ce2dc5388b051224aca5e21e5e8144bf1421d43294348c2748703794243c478a70a121c43da309926c91048c14285aaa4894310e2cc555392de65c244a718e5a4968979765f96721ebe8c28a912a2f443a320b7346b893d2ba4cc4d9494ec2448790b17e2d81225f93b2aa4652f2de26c91a6e26e31caf8a529250c5393f15f4244396722a4f48789b2e25ac83)
(k 8 27 0x8224612e8598e4c8570a51cc4795f12f4ec55c3d86711e4ec9690b14448d0d0aaa5e4ecafa6e26e2465f89d24457c9797603d10d43c1444350f2442f854d7d0f29b8848ca2952f0bf0be638a710e07512e9788730c2fcaf9392c65fcbb9572aa194438c313a4dc938ab95143c53a4612225c478f602097e5684e9222950b0b32ec1cd2b1712165449c856afa4ccb3861a764fc49d0f1764dd2d2f45f497a322a21321222644787b5f4968968ce2a28786510f4acbf0794ec5bd690bf4642a45e9761323a89b14a3485e85f4b89431511455328a1ec5390915157c55d6f27a91849d0930c48cac97d25cb3884a7e4dc8c90f136418a1)))
(br 168
(br 130
(k 8 27 0xa51774b45c42f26a4b29912ceb4a5a4fcc29552124e48b8710b32fc9d13b25a554411172e29e8b79424942f43893d13226c528a1ace21c55c811572ec30c5f8bb285530b323a5bca992217e122509871662a68795f22e53c9e9690b32945dc848bf29c4753b0872ec5ba461660de9ca3223214245c572460cd15ca71322744a86914f2945ddad1851230e6bbb1226c22e2ba5a0bf4b44daa627229459a669b829223a4092e5c54f11d4fc275652b66142991708b48c4c93709754c24687ae614e4188e8d213248c5b0de2fc29c712321392762b94f16e26c9b88314e508398710fa1bc228b72aa20d3d0bf2ecc7)
(br 158
(k 6 27 0x294624a987b13230c878312ea4bc4dd490c95c4ae925144208398e24642e8529421865642d2aa0144c948c97955275950b317e47830c4bd37324478bf32a464aa89551429cac85392e5548c9231862dc598574ec868c7)
(br 142
(k 8 23 0x5989120425cb714a2b431d7f09154c54c53a4656429ca984212e2445d85b1662b4528292a60f418a8a1452952d0b48a29532465992e14a1ec6709721c655171690d62464386f12624a8798e14a55c4791710e6188cafe10621ea99762885695318e0e612e1d4ad23c4d8a996e174108a72fc524498850972945e91718648c5d8a70a7204c90c714e2cc52853a462462dd4508f24414ab4a5a12d43d531232a65bc638692d24b45397e208498a712e3880a253c5a52b17e9686714a2b49710a2442e86932a2242f4c883caa65cc5392d3565a4439391574ec56a462ae524aa84ed694bc9188f0d225ebc9252724cd0f03992e2b45e8e20792042945115a2445e9032925649d8694fc5549992b3264fd7f0a70a75141097d2fe54c1888914a2fc25c5e86714448c4d88f1265699245c9d)
(k 8 25 0x2b29694a14a12b20d5326e435232be25a246a988343c4ad170912fc43d951531c42957f2aa4644642b8bf091afa4b4145192aa32aa789babe28ab8859b1208146428a762589d89da321a8495451ec25a644510f25fc47892abe59c9b94954c4b49185126e57cbf90d212524999191864950f12d15348c959372aa4652f2f413f26e24a8794a4090d5a431292887a925744e57128428a554c2989102b487112f70448852b562721a828452a5a9d8c49124fc4bc91aca25aac86191e25e99899b2a2462469ba3213a4dcb7a2e17e2ed7f1710e248c5ea1210215348cbd494c9))))
(br 184
(br 80
(k 7 21 0xb2a2e5a45250f13f2924ccafa0a2929d95d2944e90b13915b27e6a93d20a574a9ada6044e482922434aa84bc8695710e29cc912f2949c8550ea5b4bc93322e554af8915143246aa3227a414cd13d232574cc87927e2f2be9a919a5d4b492d29e17ea295510243523)
(br 56
(k 7 21 0x8298e9c8aaa5a4ac5e84797e1862a43d92b1022fa9693a18e23cbb0e618e2465e95a27a1ecd512317e13a538ad1aa4ad1d0c72aa2449991d13923ca9a2a09d2f42fd1d0e64ec3a88116f21e3292b1aa59843d2d4345bc4f41851d272bb92b24e54c25d7d11710e25d8d1160fa12e21c5ea3a8789e90a21e6390d1054542f4ad2760a7354978bf0e630cc90b305e4ac9e90d15a264cd524324a495321e1d4354b306541509)
(br 64
(k 8 25 0x12d1390ada929690b11d4549711d5146a85313322e5bcb28910a1859aa68e91532a56c998754e413935654c656143aa7e25ab69272be574aaa0a082a924dab20165052ca565854e443c85a9225c42d2b10545caf95510545432282a4e5148312b4340c721661c459432b2594ae96d47493a0a55486a9e022474614514595ccae90f2ca272ad85132e4acaaa4635641443cac90524e48c299654b486b5225e23ab48d38732165bc189432761a4b2a5a53c8695d2463c88a84e4a920a2743ea9214e5d84da5645c918850b22f4c90d50a791e5989b0a74ec9385397a10e6391511d4bc18e2451d25a2f49706a94e649230d52dd19)
(k 7 23 0x54c1cd231aa4343a836823d3d13d3541685213a868ad1915f44d8324528754146aa72ac848d051aa3292b1054740e6828539aa2c84f5055b423a434b39150ce4cc45ab21644b89b5e41234fd5338284879097ab24cc649270d54f48a8595542a6978b7a3a55c9d96512e5d4b195f2ba272919330f26a4aaa1e064a5e4542f88743c20d1d12f25c9f887abe3542750b22e08eade9c9092fa12e9ea0a2be4545291d51417e59a1aa484f53b23a45d19))))
(br 192
(k 8 23 0xad84484b92f22c412922d2a284599a05e912458c908b29c2244dc9728a43c3696f2665484d84da32598878c38b34742cd0510529c30cc90a64acac8ce0d52244b9424089d88b2565748b96b23a53c5cd5915f276bb96f16f1aa1ec9596b2be4754912b54c8593d2f20ce2668296329e4349e9792d642ca9959256adb32166132538950732f43685991220a5b8a115a4f45502cd1d43c5e93d05989711640a0a56425cc910529c25cbf15a3888e84749290282841ab657c348992562f43386514909b29c4987304092e6195f22e4345e8448da648ad0892fc4e4712742725984dd192b22661269b8a917682ac609ba72bb88125c58c8911d0e62644b88966420ab1ab65142b682aea434136b19452b2254cc9552ea43c548338f66a84a8ad28a5e8a105390d2a6bb89b1422244b99212620c5b86f1124ec328a11924e8878d522e19429cc9119192448a120a4592212a4bd09)
(br 80
(k 8 23 0x14a918d52ce5f4bb8c92da5ac2452f2764cc5b43358921e5bc99ab62da2a84093a2a657c859553525ac8b8bf1922449b86aa5e49d4913d27e274aa90b1aab289c8aea46a284b923434136a49750ea5e45d9a915a4ecaa92f246594a2a5a24a20a14a92a2e514a995f256122918a2a5e20a1495bc324a52b69c96d32a6a84fca9292246a296d19a2be5292d5943249ca1a1021aa6189b2ee2548292f0da52466a32d084b52f2165549590f27a0a73246a96d3365f5390b6b12b38529496c449d951a148c684cd07546569031ca516ea995d0bf4343a852a862921d49922e1924152715d24a9d8478c74fc5a5551252ba95824a82b2291848d652164ecbf97d24a4acbc9c12aa5254512a46509)
(br 132
(k 5 13 0x1532fe29c9d93d24e43c4b90b20a15f2a6979555248c88f)
(br 140
(k 5 14 0x5dd1d2d64ecad92f2922feb297505954927e9bb5620a30a5dcbca3a9c89ba7a1392a4d587332459527)
(k 8 25 0x8315c4d8858bd354ad92f2ce22e64a7e55cae8970c920a3393b26610217a2b8a95142fc4ec9b4544dc3557f2be42c9d9ab27a4785f8811cc4dc3e86322e574a996711711548caba0a4581aa205051325b86d17a2b4264b328a2949d12f2162fa91a1a09bafe8e837aa653c8b95f21a3c827699a7a23c2b98b336354a298d2fa16627e514a18c28e887a5e25e8690b052a5e43d5f2aa23aa98ac91549d4909b89d2fc9d9730b625c275231532464dc2f4d52069f8aa8c914a25c6692720c35459037a4649c5651d2662eead89b83316e4e88a96f1fc4fc40839165050bc83e25e2f4bba7e06f5143a90558c9389faba0b62fc590a9a6e4b90d5f4614bb92343c554878b3a2e2744755315526c4553b216189475052b636a5652715d19291b0e1172ec438b714e0ca5f95312f6d4246319494144d8528a48ca5745689b21e1ed1d22d39))))))))))
(br 100
(br 106
(br 83
(k 8 23 0x8883d82a49b44438ab60f63e89f24220426d4903f24c6994110e1020fa8481a5112b24bc9b12623a908712820fa1b48e88128227c4996213a69a7e13f1f417c872664f4a489b4ec26c9903185890548c95a222224991d26627e9394924426c9d88ca0a1348e92353421a096a492117e27a9f8d58da17e9392b13624e2f9225a4268d31322761849e93a4651508709d1eca10870fa0aa1f43890b24c2c46919f4b424443942274a511514a4dc9399129a48c9093914d14a9690912350416491891444bb)
(br 93
(k 7 20 0x2443d8752d21a4888850a208527c54a4621a4c83794d10a564b485920456c7d05120aa485249d0fa604ac99929a4344c85b12613a48881224224ad8ad8f68c8b885b0512145041a4af92b524914540fa91835a2a56c7119d0a62a45655b0821f52112342449c19c8492124cb9897ae21a4a5)
(br 105
(k 5 19 0x45c0f2528ce4d9230f613c2b95709123c2949f09f2042246f1171b4624870268ce21c730732644e885)
(br 95
(k 7 27 0x10a42c7b22e53486842999224a10c348c9b96f05e4cc2b88f2121f44184388524c2c42847b21a0aa2c4ac91248c4c9220f62242a8430c61cc5a487246264418a22423c893a2a136338498da062164969410c224c9d0830e21f4438790861643d89b25a424a5)
(k 8 30 0x28249c20610c1bd0b17cb982f2ee5bc8299b12613d2ca2f9054dc999574fc2162c4278432669f8a21024f828434867414a4893ab6484849410829372a41496907e1ac2aa2224e859151ec9b03aa4e3983d8fa081936458a10a25a4348930b61bc478791224482453724e3685351515c2ae8aa460ce136938790be6245345708e52810a1eca92ce2842783f13e4d86f2ae48c449150da24c4888f0fa1cc3585720c14a20c2694f0e25485283666c2d83f05357c878730aa23c369151222242b86b1264382f84f4438ce5bc1b89920c87847086464a78528ae4acab86f26614c4886b05f24c478b393e10a44434a4613f2724848596b2d24bca996521e53c5f2ce1549994211114d271110b620c499572b21e44594d2824749188f1ec8a986043a0a3d92b07e1543594d1260dc1885930a2042b86d22e2822225091710227c20c6d0fa23cc309f48c8a8890832449d)))))
(br 134
(br 136
(k 7 18 0x7b26e25a9397608f1cd232ce1768b8a798619c1bc970bb21c1222cabb8438751549c98713a1bc4dd6912d4f4a121619cbf08b1a430c224910911124c82f92e5a845ca792f2d44b8670b549c5353716d4b44b54511627c9b09903d93648c9d14205a5dc9117712e3684dad20c627c4c96911e1a59f0b5624a7025c731d429ccf8932744784e97a17ccf)
(br 129
(k 5 12 0x14914927c5a94f6045f8a7136294b2830949266514b184b244184a1)
(br 133
(k 7 23 0x5045a87113e5943a88f1165c4454455412b42b4890be644498ad8459264886989f0a2508a097e2d25d82d49730c9185689314e2745f8cf2f4043684418731766e49194219c3c95914924a4cce09b13225bc2f52f2ee1d4b39590ce49c289176344e845936244a513d13d4b4a48398aa142ca839a821e4b2825ca510cac84d16a14e498418de17c4d8aca4e22a5dc5e9222be33853ca130d21)
(br 139
(k 6 14 0x7514d4f4bf2845a85dab61365686909108b2845053906934ca50a52828484f5396142944b8bf2f426c5299e0bd50523)
(br 166
(k 6 25 0x1162845396724657cb7887aea2e6698bb8a72f455da915b5b4b288795f4cca289c99e2ca455690bf14334c4986750428253ac69782f5395644389e923266564b49372be594a2a4e16c50d21)
(k 8 23 0x90a5a12e0d2b28438a529cbf8c997a2caa18c3ae65ec56c4085f95a5cc5aaaea08a08a0a9e224dc97927a56443a8a17e29c679732565e49eabe2428a884ade49c484a2a6e1692849e8b884e88b2845b57513614a5d45127aa49250af94a5943a8bd4b42664c8822caa28528bd1a40971122b6508b56354937268c25c9b0ea2644e4604bd5dcb6afa17a2e240ab212612e294a198129e4e4594bd2fa509590f226d0913917ac28a194548c2f515069ae2224269090932d45e99e2d233c5e9810c314e19c268cf42417a458d22244084c8bd19e2ec730de13d57c5e97d28653c9195928a26450867aca9b853ccf59c10924c4f99e2ec298bf14e19e2643687111227c9b95f0ce1a41694a30d7706926d414bc1444b87530a4dcb29410a14e40c25289d11624c5d97a13e379450bd45424c1cc97264142a0a462824d8af8b8a724dd270a148491))))))
(br 155
(br 57
(br 140
(k 7 20 0x2825083593e5dc3d8670a124c4b84b91528a5649195a12e4e42f8690b25884b91e27a2049b0afa0a48cb595908b5949797e1ab62c1c91111126c5f88297628493945524544ac9410aca0a2c53f4cc1624f84891116243d3d09f48c5f84f8572ec27c6d6142828a96b0ea4fc4d8d325a2845fa422221ecc089930a1bc969590d2454b2850a0a49c9d8b29762149797a2464fc58a3a15a23c1344992e49c2384b9362f4cf)
(br 129
(k 6 24 0x5442f43189930a62c4095716a4b94529225aa696f0da2b4ac8a68309534bc419694e42842f8f60f6535050a68d626c2b92127c2be9793329426626c4ccbf4453f049a5e8a84849b2221bc4985693e4553b)
(k 8 27 0x8517a2fc1f59516d4e416820834c970ae488b6b2a062678bd444524c29391544fd7d16d45448d5911149c48ca51114b424c6792d2225045ea3a11d525050cf0bb23c5688b0ce2921889194a0cf5254124e142164588891b448c3397e1115245715f2042b45f8bb2f46917b0bf2c46793b2ce2644d91513a19e5a4a8967276b289f2f24ac8e85d93b524524ad2b22942aa8aa82222474214b6a824e45d8a52f5450bd9534f4a6813b2c445176c292b2ae534a28310b2a88ad14a5e4508a8867a7a2d29c8911512764aca29552f611d5f0914445d85aa9aa491d08323a444359771265e814ac28b12c6af8310ae0a2bb8bd0ea4e4bf04e8b51628891d48c106678da27a5255917b2925645355728aa081886788a27ca08a11621364086d06d20c524a095a126af8bd9492fc294bb16f4ec3a8a985d8de5eaca0da4ec408c2aa6294958488bb2a2514bd4552f)))
(br 82
(k 7 16 0xa885f85248f2457725a05717a168e20e22185e8b212d1642187d05927418c8f18408e1649185f1840b49168c1570f619c611264144b93d2742493605a05c4d8590c22b4548bd20a328be9331914148a8712b25343291d1440b21b4328494f4968bd09311620c3d8a48b20b42489b0eaa89332842843691727640c2296222e15c9e8a103e8ca0fc4b89f1769d81697a48d21)
(br 72
(br 43
(k 7 22 0x25e0a90971b4b106211690a222043d85f54d24c24c830a75241d4bf06d17e53c3e83111e2a4678832a22f69090a05a34ca10d305c204548de1424e822c6b0a129c9f13d0ea1ecbb12f19e8a830e9ea225444489324e454a6854a3a17629c4486d22a8c8cf4142ec508d319e214bd)
(br 140
(k 7 23 0x45c8f13f26c4fc650da1369984d9a608f1b49193e06e3d85489f17e4b85dc5f29c03e5386d0f627c5e8d302e2c45499e1024145a8652462ec428bf17a8a8a490549c2d41f43694e4544b8889a60ca258a12060f44486f10a2f419e539060de5d92706511e1bc418a91762648b91603e33c9388b22a2643394d00a4f49b08b2fc2d09f17e27e5485527616a678bd1632c48185d8b134c3b0a90ce102538b510a2fc9083094227e9390308f2f449)
(k 8 28 0x27a5d91725ea492714253417ca90549769184e8bf22a19c4f8da1062a4cf0a925c02d454ab95117e4f431927266535491520049186791e4ac4b8a10da538c085f93a25ca88bb29aac81ec42a22414549152f4194208aa942274bc94d12447424c9d9c12462f420a2a408478bf13d2ec474a70a126c2ed512664544994d08b2f4445450b522233c918a7274544810d58a95342fcbd19e97a7222e4bca981694e25d0306508b92619c4bb0e214508bd17e5446993317629c33c9f0b5224818814844e4818892425e4b1)))
(k 8 23 0x2c53b20a2d44b824d1511540c42aae4f45489d8ea28250850830831aae274d395325a8ea7e12e2743aa2210a2c49f0a12222c48a9212821948e8f622210a8a93227a2828aa5e11e1424b88145c27a2ce9f95228a4e9511632044649e8995d48b8479624b46982688525c9399e13a45c428931171945f867065126508cf0a123c4f9121455041554926649c8291111517e819950a14645255923aa6843d192ee0b54144291728aa88828614f4208679624ac45c4fa4249c5255306d1024852318119425c919495a417640a9a2ca1761a4369022c4329032c655ca2969246978a694919e12487867a76116ab86532224c5d9334742047113d27429c549bf0692a24e828a2e2a24c8274bb22446415d5153413aa8a7613a2a4971491521d81a43697629c49c991240b24e93b33c5bc2ba42152224751211492753304e9524ad6700893a1ec026348850d619ca90421042886d1a622465149276544b54447d))))
(br 162
(br 50
(k 8 21 0x4f4a68a4a2a184af833c91464938a50911494f50b13d23256c348a5424525690c890a918bd09ca4e25e8488494e45c48d4d13f4ccd6899afa22e48d1913d2d2b89420449025358147425e6788eafe19e9990b13927e48d1708754c5a52712745455426d2755d411090cf13a5386d30a45c19c479871262fcab84d94e1a48484d9271643528488548c4644703d8ce1b4c314d2845943389329a2143791d23230c938ae23226c5fa2e5484d853ae656c5f8aaaae25e69893a324f48b867a6623a6185f9424e54904393a5e8cd8bd22511)
(br 57
(k 8 28 0x2c425e5f91d246494ad9152162c4958b24fcac81fa8220c488810bf16217e9c9490b11125244b4bd44448d5b09742c2fc439392ec25a889412aa43c8599527a5fc9d88ea4a21cad8bb24c0bf48c529156e44093912241aae2922822ca320a613e418931325a4bf85f90e4ec2f8de2fe4f45253934e4ec2f84ba2229a5d91934c10e5f91e0d667814ab88a4aae534a119e4d809c892324f4294ad0a521c678139362c426c93099a222222a845a465f8a7a561369fa4e09792e2ae4bc590bd1ec5886d2fc8593b09710e4f83699e4644d8bb4241a4408488624444f97f11e2fc8e8872763389792532e53cb79552b219e938bb17a2828e90b2d2061495ad12f2ca2855114115f4ec939692a24ac508510fa16296b320cec289697935a10a5e9851b44cc9c8cf10a19e8e8bd2ae21c5d95b10b4545cc48a76a482949713621d0909da3a15a2c4cf46426c4f89d44567)
(br 78
(k 8 25 0x37822a4d9021bc204a90bb1ec1bcbd17e1b4918d2346c884d8bd164498569171024f42e8a201d2ec548ad06793627c2387b12e408bf11242853a0614e0ba5a4be96529a5442a48726c368931762465f94214149c49cada461768a854ab2144a48a087b29a59c97aa20a2524508ae2468b84d87b07e24c4288f10627c9730c474308593022a2b88fa1360fa33c448d26148189317e1b45d8bd104136164a714905e27e4d94d0872462985919e1364b9521861883e9551b41b44115b22449c8b8670de10e5d8a72fc474bd4445443e88324e29c458870f618468cbd2722a43694a1762fc2f51508756c4f8570ce33c33ca714a48c910a10bf21c34833d2f26c2849da562229e8aa9225e4a8848b0a2942f25394122e33c9d853a5e4b454d112f45445cd7149509)
(br 64
(k 7 20 0x8eaaa0c22a5252ca1545384ba722762b59113b1261798506f1040ba1d4a10a92149b1152668185ecb2a7e24a4e52322a33c6908b2824487d05688e93b4548514e25c27e2e95215a509170aaa489397f19e4acd4858a2a4889c8a8a3a4cccb82f9391126044da2e2b42e654a462768a826cb132e2b44999e22e5d86753f1842444f89930221c5492323ac284ec6929c24dad25a52493a321162444b82c94e34cbd)
(k 8 26 0x3e88c94f1512824e4b892b0bd53c5f92d61c9e9530bb6dc2450b12605361d11186848444a91bc4d88c89b15a2c4851875244cc4493b2fe13b5c5250a94445e88494e50ca68c2aa625a534a994124aa789da564e5670bb24687859c2fc5d8a921d4929a24cc28a4a222f4539810bd4e429d414741125fd232a62a6594a8a561628a858a220a14452d07d47454d491854f42145249726d5709194d2de4cc35b1216215a624a9106678890a925c2a4a506d162464498ad30c33c4b8a52f4c28af8cf14a42d491092ed17)))))
(br 169
(br 57
(k 8 29 0x2f2ce53414a2bafe2246785b00799e8787b29e56c2382ed252426149e92b23a48c8594f2ae2848f27e2121ed2f02b93a2ec21c69116246ad92f1625f821c4888117b1bc8586916a26450aae2b42949f21257c4488b11e11c3386d06733ca790617e4bc8893b04e27c6790524c2fd030be16a2b4a090b22a4d85452f20a4fc9193b1211bc2fd3913959c59c911022eea0852a124442fc4bd112c49584252d2924d8b789310e1b4489051365084d8cf43c07b1422c89096203ca08132fc2f4888b12764e4a082b0464f42d88a2de4186d2ce23c238871021bc13aae02297ea493f16248c5dd392821428884bc9c97e4843e88215a4492b0de4245719d1712b633c9b106858409112d419e8193e4b83469c97e1768589b13909b4b5491694ac5349c97929242c4893f44448c82a124540b542c9b29e224958bf50527)
(br 78
(k 8 30 0x56cb3906204214409362245244ad6723a4f4ac8510ae24c8792516a3e83388a976a884d99e0ce1ec5491e1325f8ab92311225c4d9412b41bc2b9512824ec9185492e50849ca12aa5b4ac97108a1422c94130a1b426ccf2a2848bd06112e0d22893b13659c59c6724e5289187b2824f49592721219c9d8cf2ce26c9109b24e4949696527a23c2828aaa24fc3697129a184504a9112244414a517e2f4509110204a125a219090fa9189193e0a63d86796922a61c9191d20c1a43d85722c4b88a92512e5042fd231252460d8830f609349d7b0c324e53c458ae23c958cf08f2825dc939110de66c91856186b3ab614f246222d585fa4ead96723a4ecab8812ec87)
(k 8 24 0xa926c2d49f87113e0821c44199733c508b78cf48c4484d92e15a5e90e2b69784d89190e9386195f20a49c978b12e625c6704b85319ec09593224bc918bd61425d0b0299865d806114c5da46438670da1ec30c5f1262f46786f1622244b8ae24e20c1349b2444b49d84d1f42d45d8bd1521f410ea79672e61bc5e99e0fa3d85488e2841328a9861124b819e5490e4da920a09524142123e92e12e5284b45b1621d4a18991529185e94927a4857b33c8784b97b12648c8897e1365ed5b07b25a20c8882f2c624c428408d2af88b09114d2c4178a530c4f8b295122a43c9588b2b6b3859c1e88b0de57c4d92e8582129188321cb98931425dcbb05489f18624c5729a484369111224ac9d9230188ae24c42ade0ae2844b4a92ec15c9703e17e3c822c571152ec5f81f0f22145309f1228582a45712e8489b55c8f)))
(br 183
(br 71
(br 139
(k 7 19 0x4f4a493f0be276678972fa22224c2c4a910e26442897464464ad05494d24224c56a321e44e8851864d83497a2324ed1d08ca46958a5050aee47448c9d186264568a5414414b89212b685855d21256af8c98a9176246b185b17a4cd2d)
(br 83
(k 7 20 0xb62228e8571620874ec4084f8b11f43d8bb464244a11262f4122388751061b4ab92d05321c6989d1761e43d8d22224542c51d246d185892d13a52818c18cd309125c13e6990ebb83e9622f4528931062ec171114ac12e0b85092224c418bb0f290853d2311114f4b42c6b2a561953f12b5cc18cb12b22229e8318a917a1e449a7624627eb197d27d09)
(k 8 22 0x55c5c5432924ac8c93311d4fc5c4cf1335645e8991734ec9e88e921534464a49772462849694f4140cc9d89b2b634cb194361caf81a49f95248c5089d1362945f8c308a89099e428418f248c4749d2b41332b2a4919246bb86f2be19e8e85dd5127628449a7e31e1bd674143d84fd232be4ec4f90f12355c48465136276958b8ace4f5091511422a4678630bb13a57cbd0a92644d867ace2464fa224384e4c313e2ec1b8bf13633c9995f27e858488a10811221e4389622325e97121e222ab92309d07b284d310b2ae5f8588ae16248c5f0bf2142c444521292274c30fa266142d089b1625449094a2765f4a8873142444a485f15a59c1f52d0672948795725648c5b03e8b11391ec4199e2745691525a4ac2c4bf0be30c2c45094a0aead8699151ac4db0e15a09a16ca90b161c618811a60b65289d47497)))
(br 136
(k 7 19 0xa684bd172464fd3d29e15528434a7214229c208972ae59c5e89fa56b882c8509524d8ab9392765cc99b222d25542a53925e6449e861a2e0b24f45daa2b681f45d93e2843788505321c5cc7b17a24c21cc322e25c1649b16abc83986923a26c9986327224c10e4b97a10e5486f0ce5f85f8870d21ec299170ce4f44d89f16a22e5d9120b4ada1f4970a733c9e89eabe2844bc4f86722429d3b16d23ab38ad90e53c4bd1729a4cc14c3e95b41549)
(k 8 24 0xa74bc4ec414555950a74bc4bd6d284678b6a1e9c8525814f43e8a516527a848968ab89b284bfa16109284510a4b028a821d7132a5a4bf9572da48d5913b4741124393d1421ec4193f21261c9589ca464bc538cf136488bb89719c142538cf40c19e4558f35253cba8b8a5659452896a162d284850a9a1228eace2e22848499725a1128ea2e1175dc0bf4b48e8bd4bc40d4f12f5943d84bccf22433d435244e48ea565d414a4e4aa96d25650ca79054b55b12f4fc5a55f0a51125cccaa7a5644bc9ea9a29229c9795f2569d88192b25e8a8bb8bf256918228bd42551)))
(br 194
(k 6 17 0x13325e33cd699512d294ac89991e276958b8ab657c84823d912928285c52d22a2885289115a5ec4489c8bd2f2d085116a704bfa2e0d28591d)
(br 164
(k 8 24 0x449a62fc478530d22ec12e5388f28624c568bf3024bc1ed111124d8bb8ae16a4ad170448bf1a48706048711717e2b49b1a44b4972a26f55b04bd5b1554d0ad93f15a9791714e27c2248749c17ec090524a4fc47473144282475c135649435696896a826455b56447440c971414fc5097311e2fc8896d21627c56986082ab619c4f9121449584fa3a29c9109f85389710e20c9d92b17ed5830ad20a2ad89354492856c612caa090b24e528168438d223c5389688f26c0c2a0ab20d2928a892f4742b5030349360ca56ae20a225c1a461294cf)
(k 8 29 0x16d1642724bd332b612b17ea08a724e57c9698144450d052f45050b09f14f16d2fcbd176282ac8a50bd4e49da1215b2f24ed412be544c8905594b4853d3914a544285051394245e450a5a122818111114ec4b50b2b2cc810e2a97a25c679d50299512f48193329a33c2d382564828c321215144571136aa817e245792be23c8593b2f42fd270ca4acb49b910a26ccc96d454544654969331512457914a42cac9151442442724b5795c482836a22214256888a114a2c8511122a211e888cf14e22a4392b2ca42c828b6a5a5e8621672b6194569752fe53cc995733a2f29392b2662454132240c53d0b112144504979171a640cab99124e1b49693f2ca888a8a2a25aa19056b4222978a7aa270441533256144b4884b5a40c9691511455461844a722564b4a12041651d0a108ba56276b885ea5e17a859913520e6bc8438f62f28a84491e0f661a8217a8491d14a14525)))))))))
(br 132
(br 80
(br 118
(k 5 15 0x2562ae1cc5dc4d54cdc96b2a22766989f9315145f896a1e2a6829170cba8a97921)
(br 130
(k 8 21 0x1552462256f1522ba5f828a321863a99311658c8b8449764792509726c5b9271491220f6988830bf14448d0f1492ec59cb713945c5bc5e9232a64b892893aaa4f44d9532822dd3f27424e9e8a8a9e4645b8971364f89189709b0b24c44c88596e27c5391912553c1e4bd1232fca0a7224e5d8b28bb0bb494919270a25048bab60572d6ad95124a292989271230d2b284b8ea27a4fa1e12610b1448710f2fc4c8ad97633453aaa16e49c13e299231514653f2d614e9e82a5534c448cbb20cc7)
(br 136
(k 8 22 0xc7054aaa2549794906d4ac5396f27a5446189117e9f8a991724ead856cbb2aaa28a99270bf31c2495716757cbc93b0a9ab6b793d4c40ea57c6d22e2fc22c8f2b60ea5e96212d0e64784b53d13f5945550b0755dcc71412629785e92211eaf86555551420c9f25c2925b4bd2a22fc2a5550d225a1a5391415dc20d3d12d4ec21d692ca25a504b2893122af84ac548962e89893d14156c9697617e2dc968552ee17e5e8a71762aa4889309730c225270d22c93a0adada5e98910e1554e52b15353caf93b14545c1d4be9ad12b45d2d1954fc27e5050b2762da9c91760c504a293b27eb484baea0e623c3288919b0ea548995946d4ad8ab953594aa94f372bc82f495895a8213ac18a2aa617a54cabb5a27d6d0bd53caf93f2ca3aa65555276a88ce92d332624b48aaba66e423c3f95b544ba96d4852312312b24647891a5e45cd3)
(br 160
(br 94
(k 8 26 0x5f86986b29e144ba9432ae6d52312318e448b9887ada59caf9432ae2b69792e21e0c29594a1062da87b2248431c5387b3121cc52891a5630caf95d15b4b4485730125d84bdab5242941f1210c748c350aea5e98887aa649c25698a7638223cca8d5a622c6639532ae2be53c63ad65fd0b0bf32a634d599924e34aa48c72a62253f1232165acab94f0a8aca50c9695725cc49a12766045295316228aada7208348c2596705dafe64cc49432d6ad90f2be4bc5957724e4c519)
(k 8 22 0x48c4c425d3d27c4ed5b2422762584fa162aa9c84989e9312b65950b21a48c56c4fcb9a4618e85b364ec49d4304128a538a490d4b41bc5d86a44b1843c8850b25f82fcc712e0f2538ca4c84195b1761ec588428b22ca9c85daee4fcd699545c28a2ed5b35a5b4a7895a1a55c9389da9212b56d5527227ca998d0aba1a4fc9d92f232a890b0dabe89104849912b45d0d2d621e9d9530b2a4660d5111759c43c4fa7a27654cb1087a765fc9199712249c9f96331a276b5a6225e1cc8b88311e2450b12f2b642d5f12f2a24ec54427d650da42c5893b48d452725289d))
(br 139
(k 6 23 0x1391654644642f4bf4ac58c910a52ec594d301ed3912e5e8c32be176a193f2e62a2309910ae272544458973226393b25a0b1a564ec6397a50d5b21a49c90a4627e56d8909b2c448555)
(k 8 28 0xb686186c5532ae859b91764bcb3af25acc489fa6228aaf98112353c57c9f92752449d19063ade56cc497531a58c5d94f11e57cb59773025ecae9312e6524a997f544256919a60a29394656f2924b53b0d089195d2326b4cd8931674bc5f9625dc938e652448c2112d15d27a4645d89b4ec5f94931c0ed0b09dad25b4c493923256ccc869a164fc9195525a4c8d090f1a64b48c91e12f265b1063a92a889692f1a657c3d88f17ec0857cb10ca26c9e91924e20c488d317e24ca4823c9942d210c4a464b48790e2a44e897849ab642c6992d28649cb1885aa64fc17955d392ba4bca7995162494c88c72a60d25493b2860968c819a5a342938a9a42918a790f24e604909492ce6244652f2ec56ca2863aee48ca52f56512f1690bd3124acb3852ab648cc094f4bc90aca4e50d))))))
(br 88
(br 106
(k 7 22 0x1bd0f0bf1a44d91916e29c25e5f9220fe57c979412ce144378730be26c3d88934c5953f0b886d30a2a45faca25e969210bf4fc3d8ce2820e659aa62b61ec4d8b71668b8254bf17a4ec9685b0ea0ea5993f44425a5f869a7224e919532ae1d4a1a1625a2f29c9412942f4348a71362b69c8a9122554245110bf24c12c5b0ea54c5ba6223210a2aa9d91134c9f)
(br 99
(k 7 20 0x19c4b8a517e2244a86312622c282458a914a0be29ea98cd2ce4b896a7a49c24639a5608615c9c97e0d6978b705f91253c4b9260de33a1e12e4f84fab22ae33c9397342c3345e8cf0be8891709521e2a43886911245c4c8a50fa1fc9185dc7319e17c8591713e1f45293d0d24789694e14c75)
(k 8 28 0xa297a5f8752ce2dc0671e4ab88b23d2d0ab9666992712f05e9125142869c9170f62dc97a32489252d203f966478a72d257d2b02de5e91e45cac8b725e8c8ae2fe6989b0912fc33c3f2aa4f412b0ae57c2f9172d22549e8610e22956f0b647a5a09192d014afa5eade1c45549515222cb494123d1111714e33c5f92d19330c850910e607323d2d19c4992e0912fcc397712629c8b88c8f249d6301a42dc851cd4530e34cbb87913b28a2d89300bc8f2cc5f84725e24c6797a16e3397b16559c7692743c49c4bcb72ce3b45e85701cc9b2aa4449593d05f0fc4c84b16e9697911208c528573861c46185a42f55b2a248c7305770c7694127a5984d9162144992e0bd19e919312be59ca093d0599572e69d9230ce969271da42c2987b11624c618b6a981ac972ba23c1f8850362243489b12643c2383796e5dc25d5314e49c9f)))
(br 84
(br 106
(k 6 19 0x5541bc49c9104da4ec295f0531531957309b45c26c8912727c16cb327653c2449894f48c3c82da3282843a5623220a4c49089f2561c49792330c4d84c51125e48c6913f42c59c9120c106ad95715b31c618a0966878a5)
(br 118
(k 2 2 0x4f505)
(br 99
(k 8 20 0x2b64ec3a96f12d42c20c27e2a6938be555312ae25a91a0a27c10e968750a61c46d0cd25c2624650521e2623a898a7a564931121394143890f29e45c979232324eccf12725a1d4918a08930d2764c29322256506905324c2b687a621fc1e47513b4ac272a09362e2ac84990f1364f85f8872eca50328b62945f8bb4840bb0fecf86b14e2244995930a25d5b10b21c105650ea21e67820d2b484bd0aaa422686788705f10e33c9d89719a5250507f10e5f8bb0bf42d11)
(k 8 24 0x2224b9550ba1a4bf9391224bc33c3d829c61a22419410972f48b90f48c594bf1314f41851906710e1e49585f866334b393b31a24656c59a1e15b4b5051731c454d0b0bf25c244cf12b28abc8439814f49284153d2ce9889e891a2253827691a222948788893109c90f10ec295748cb18890a75cc5d9171314f505096a6226c9588521e3355513d136ac85e84fa62594ac88525a13e41a322b233c79082a1e5fade4781064b986045ae26188928212688a0a17620833c8743c14c418498b343ca510526c3e88790a0e222c222b88de2225d88293220a5e9252da222ac89db162943c96525627aa09451a41163484598626c43c871452943892510f414bf2742948893b2a621c4d89f1762144984c8f22fd21))))
(br 76
(br 136
(k 8 24 0x17105b8bd0ca49cbe965614678e69185e873256968b293e3b41cd3d1535444d90503492f3261f4909312b64b49e92b0ce4197613e2f45d9055bc2f42f4918910e24193b29e564b48592aa544d68aa9455241649c955292a084b49754c525050bd16667850482a92b28a4a7a4e8598a70a722ea48bb34c13a4ac8b97a19caa8a708b96629d4927a14ec289524226c4f84aca734c8f01129185120a4196e42c4996f0b61944e83294e0ce29c2f97e26cc7)
(br 94
(k 8 30 0xad87905fa5e0822143585148d4112f5242b245c53939504cf27634c14e2dd414646448c8bf5bc3a65d8a4a1e4ac9ca5a246282ad92d54c1aaa088941450448d0d055d4129e2fc31c790a25bc9f99548c979851849d8bba9257c21a6149f93b48ccf0d59668c8309852329c8464bf5fc1414ac9f94327291aa611e69891a0aa88448a094f0e6194958c72a657496a92938a49da29225a54c63a822ec9c9851a6858a08a092e33c698b795b43c33d1930a49c9cb020c716618e2584d56c2942590e18e5d85d94e096c288797d2569384b55b54c41409d184479952febe9812ba59d0f10f48cab98921a10469aa218e29c87ae610621e448d312e678679274642fc8c8c721a4b44bd412dc244ed4c420c988af9760b748c912765248c8d522e34d21)
(br 73
(k 6 19 0x25d2f19e21c938c70e64c49d88f0511765cca98a7a76878a094e2828c85389ca4e6a82894142c76827aa094a14a49c22a6211e598d513929d051712a6908598972aa25e8788694e45c595052324ec398cf10554c91)
(br 89
(k 7 18 0x479272b62748c92d21a25a9e839a5e24248cd52620918e62441bd3b1ac25c8b87310ca988f0732ec529311174f453a8225a54505127276434b49452a634c8782ec9e8912146a8714bc5282da0a4c441551524282428d333c54ced)
(k 8 27 0xa7025eadafa31ca52c642c0c28b8870be49d931165f8b4aa24f4769391394148c88293e33c2fcb72a60e22faa090526287882814a6a9a61643c8c729c5449f0d34f4a28539362324c4cf0a74bc2ed5318317633c4da1e11e6186f12325c4c4a996e2926149d4ec29c41927282514378d321e54c6189d13b144ab87b17e2dc4b89a14a9082fa9797e86848c5d9530621054106555cc08910b71cc908244bf564216909aa1aa4d848cac96e4f84ba762828c85d9a64284f5410bf4144b991052a82a489d1315f466d850ada826250d2aa1ad29c48ca50ea54c2950f12eb88a093d5644ec2945153c8c825e52a8245c9393d0d660cb790b0f64d829c7b2a625d810b485112e54d5b27a43c8503aa7a4f853c5293d1c56505f89e90b2952b0c72eccd91748448c6990f33c2ca26898a7a5b827c8f3b52d)))))
(br 150
(k 1 0 0x0)
(br 140
(k 5 12 0x8798e23c4d89310a0b72f4910c216e6a84893e1a44eca7)
(br 72
(br 130
(k 7 22 0x2a65c44d859ab69c8a513a674ae99115524ca182fd2716e59cbd1712a6b996d2922922ae1129d8a9a92c29750bf5c42f4cf13b194938a4a1617ab695509d24c56c9d9aa2a64d85f8a717a2dc4fa2211276a621aa56d410ed246a78544499912dabe96f45c5b4a996516e164ae94922e25d3d)
(k 8 29 0x21a4ec20d651a429c970bf0be2cc9087b12320c3584199e49c48d5b2de59c2743c90e0832750b0b30ae524a192127e4c4b995b0834ac2d85b94a1654343d86d0f250c9f95f2b616cbf19e42c3592e1662753b0c31761762cd2319e478144358b1ab6918bb2165bc9d8cf2924bc9395f2428b97a17e12e9d8ca01ed2325e0f4458bb10e14a5156543425c8f2161e4bd0a733c4f86509192b294a28515852ca484b3afe5045d91714e1e425a761232765e9212ca3a93d09a26cd30144bf2a20bf4f5412e64eca519e54c9092628a33ca492f2de484c88bb21621c2b9272a6428224919451234c57d30a28ab6854cb729233c8587a1a44d8a713e2626984eade282b293d0bf19425c909311d5110c2a46176b784baa65949e94114e34d5505e85b8a217c3d8bb2fc9d8439a62b6528346939552fc538b72a6a4834a1e1312943a8bd18643c5b10a17e294930d327c4d9aa1a628a9891725e4fc498b724249ced))
(k 8 31 0x2f4638970d6514b6824625c5f8a22829c8d5a924946997aa88a09362829e8348790ca0d269aca1732f45b06b0a892e49d23061294b313e14a34c4f86b42c30a21e9797a48c92a7613b294932aa09fa4aa98b722e5f432a0a17e0450da3093b13e4392f21a2541889305f98e57c2f463ace0ce348832942fc9716717e4d84b96615327e4ecbd20a5b85254121e9385f85fa0aaba6220a16618e528a234cb28ea0b713a4ed410ce5549c9591761d42a85f0623343e85b0d226c41047a0a0c717e52a8218e4a88b0ea2465d86d1661268689713a3885294113a087504bd1362764f9aa0b743caf88f0aa17c458bb2d25546689d1261f43489b13e34d8104e8e624c26cd52142daa09533b40bf26cb708293a26c2fd2b0fa5987510522c10e4a97609d10648cb31942cc5d91e16c2ec9303e9664f84d9a60b312b2748297a16c2a8851261664f85f1a616e4d88f25c2fc25cb731d111532de25634c4b97a3b521))))))))
(br 136
(br 80
(br 72
(br 78
(k 6 25 0x1bcb71a6bc90b24e5e8871061942a86b2246193d136414b899912a1121763d8d31362d40a23d81455517a4142a9122ecb710e16e2f5395242246d05124c5045f8932be414254b52e22ec4e52321a348a7)
(br 166
(k 6 21 0x54c9892712a2aa9c95f0da0de5e99905150491859232232a28a29754dcb289088c98d2f5511490952f48187f27a56c4f51913909222495aa2092329655e454c2aa0a0de45828a28a7e1d4619312da034a9)
(k 8 28 0x2244786d10a1241c89508515c23d210b208c8ae4cd3715f0da25c9d88311e21c1d86b12642c7313327c618a71212d42488b8b1955514b887110e54c908a70ea0ea478ca04483aa48952ca17c3a90512e1b42c8aa0f8ed05491e5144cd391122c69b97a0730bf2f49c96507c1cc5e97120a254752462a4248ed03458c0de5b8bd1865bc4789f0f605eac65c5494cc362a4a4e1265488708ba6e2b90b14e40d3f08948cd50ad8572f43544d9120f69e845d4527a8c88714e1b4769161492422b8479123b422c2a97a09f4fc959a10fe4bca29333262ecad95324639823cbd12a1649c95b0e61a4b28ed125511391165942255b4341872f4bf27a484bf83526e58c959391160bf1ec4d0aa1942f4d527613f246224bf09a464870da0511ec5f97621a3a83d96a29c1449f11726cd3)))
(br 102
(k 7 21 0x1620864f89c89709b0be638575bc0864fa822c649810c4c4c72ae49c2f89b2648314d14466cd312709f25d5f05930c2560fc0d8710d22e899162071264c729c5bc4ad1928a4e43488111e1b49f94931a4c45155b2661453b09f0da82848c991261b42f87b0594157111601693617c538862324f41f18e5944649ca0a27e4781b4812164bcaf85712a4195204598e589652b64344789316a30d17)
(br 97
(k 7 21 0x9982a44d90642cb293d2f2485552a22565a82c88615423c991a60a4a664d8410be23ca292e0be5144ba3222c2fc41891854a8a22c48cbf2b617ab385a17e4357727e081164418418be5dc4d8aa0de2085493f092204478610da274418d211e588654832d44acb39332ee98826c830da4ad2709d2464648293125a0f44c8830da2d4b74e426c499050d2354434a290e20c478d311625c9f14507b49c478b72921a455d310be4f45ed1908f45cbb)
(br 57
(br 152
(k 7 21 0x5b896a1a4e427d0b27e25a2f96309f4dc27cd510b5bc4988f09716a5d49f97126c1a49d11628a2749789f0f62562185f12b4b44593711e24c4dd192ec15c589370966989f98e04ea925a55b176464248c71a62549f88b2fc1aa959da1321b44395f10d22431d190654fd3d)
(br 182
(k 8 26 0xbd16929a5b98907a2143a87b14d4dc8292d11617e698b498e0d22f59906a96e13a5f8439a64b482af203b534ad8d32de15c5b92d2ec0b25f87526e2ec4296319b34c4dc8f13931c2ec8b1392566a92d48c2243d8431a62dc4d9320bd66cb790529e16c4ad5f1a6b389684297e0f62f86d11624c4b49b1a65884e84f4a89670be1bc6390b0552dc4e8811262ca725d42dc991161322b65f96520a96844b121322723a99912a22d6902ba72274449332161b42246b11e31c4089616e0f62f4bf1161c89b8990e22049086d05931cb495311e0a41c80f49caa24488b1265892e1762f41e9771aa26c2f8908bb1414ac698b2414a2a920692722990510e2644b93e08166c5d94913a26c82891aea3b49095127a4dcb788b1a64b483)
(k 8 26 0x544a09672764ccad836a72274a48638b7126354890f623c29e91a1a27e48c86a7a1762645b8288418512d42d56f0ae24c428bd05f08e07c2087b21a5d85949734d371632a2b484490d10a2ecbf0691624fc2c49723c2fc8b06906d2f44d89327a20c289691022728693a17e4aca0816aa885711e2ea4b8b12ca8c89b11917c4986d24e2fc2ec89119624551233129088b0b28869c848c435a40aa91a166382f82a912272418958f627caa9aaca8aa93d09caaaad9652ea4fca8865c588d34644b88c95f29a5446989b5fc5f4950b75544389911e4f848c9f1a44e5911995a44e50d09f5244b49c8d32d2b8856c938ed2a24fc590a25f8246a08d54644f44da721a4b78d320c58c979370aaa329f94d1495a49e8b1a1a49c999123320c766c9cad249c9992d0d256c154ad88b46453d7115b5241123d97e0bf4dd3d2ed45)))
(br 93
(k 1 0 0x0)
(br 77
(k 8 25 0x9587506f08720cb79191192ca6388f2a44288c94125c4344111916e1748694927a5cd450ca91758cb494d4dc464322174a911e2755b13d5045050b083124b289ea6e485550354998ea42c4712b2c6b285d29e5244783493a43490ae22641021a49d24225c4fc5042c93a12e0f90b09d1a44dd910a6a62969212a4262968fe265390b690a10a4eaa213220c25d390ea18e368aa13f2c64f4a915525c3088f03d9064e8b2a6e4cca885541420c8b031d3d0755943f93b131534b49520342a88708318e859511164f84b53114d4dca88869375240ca989520ba20c9d2425a89b9a60fe264a888f18e4b4ad8d513a5248285502cab63482b6259334ad3104b8b29f84391613929a2ca8a11e2745152d26e5497e08b8698ea2a9691191b425d371264083d13e0fe6a8611322d4b1)
(k 8 24 0x8592d4ac3aada1fc8c8a90a923225c2c92d15c10b10654aaaa282255509d4acd509710a274548831555147b020ca929c5f89f9122dc20cd309a2564ca6222c27a6390b28a2623d89f93d48c9983548b27e2743a9332624acbf06a9162644084f26220c4e96711e2b612e8b88f2f4d304d0ea3541ac812dd3909ca82272638a0a1a0a49f9992ca5a4479490c7464a28a2b122daa98995440fe9193f0c216c3d88b26218e5484090634817cc723248c2ea868c74c404492324e434989063486b096638b765426263aaa29c1449d1a65a89f84652327a639672ee164998d511215c8695114e23c3285483e09a458514a91ec48c8504ad192924843296a15c478d51162a85492e34c9f)))))))
(br 84
(br 130
(br 106
(k 7 25 0x20c969311161d41894f34623cbb96312617c49c19c9d8a70ca34893aaa0ce8199b1334dc6144709d054459360ca136418860be2d83a8a231c262489590f64b49c89b29e4f44588727c5549c83da924656503386f26c4191210e30c2f9372ec58c8c8c3a4e0c42895f0b62245d89f5a420cab85d94f244538c748c26cb3)
(k 8 23 0x9f2a616c4b93b1f42f8a490e29254cbb13f55448c750388d29c84489719e8b89fa3216f16f19e27c5393b2ce9f899a0655cdc91e68c9113313954ccd05daae19c408aba6610ee79a317713a5384eb2e2a6b38bb99e9881f44398b2825553d2922c86148929e4c45fa4e0752049b0cf09e99e65c4189b17e8b8b98ce2ecab85546549ca689e92a2044f50326212227d3309b19d58c19a32a7e14e4e4572ea1631a4cf30e2545d8862621763ea5a08b40c3493a0ce58c9c94d08622c2049b18129a328489764c49d83699a13e67a329b8328a491910e9f8751194f43389d0cd13f1a49b137282b693b0678974f52d0cd09755d311312ecc7))
(br 95
(k 7 19 0x272554968891764742aa328f61454526e0d251475033a6e2244793f09a0c4289930661a45708591e5884484789b25c655371371a4289bf09730ca9ade08325c9591d1362cc5d9531124dc9d09598664c4797a0aa932328bd1862f85249d21c26c262438be16c4788507522428898ae62a63482f8666fc4e84917a2c4c7)
(br 90
(k 7 25 0x4ac33824d652ea11c3887b0be264419330cf1224642f9022244fcb30831022c4aa92b0b64cc3e92e37e4cc9b1760488ca29c979a5594aa8691364c45d8ce4ed371da0a68589388756c45c25c4309119d3d1270e24c4678a989910e29c4986923240993352968678498474892049d9231194c453d3d06730e20c9d93d6248714e10e258328668d624c4287114e4b49f05f26c56410ccd25cc7)
(br 77
(k 7 22 0x3d8c310e24c1888b26e27ca689920c13920c8ba324bc6a80fae6112638aba6e0c4288852044b5530971bc13eb287b2e231c6a85d0d2214a993b1323288f08f1226784b4979b90a265ca690612e9b86f1265049093b2ae4aca988f4f44e50b08f4cc23c9d)
(k 8 25 0x30c538329662044383d9376342c8438da2b69884f8ae22c44863487354535b913d31c22c4a88f1171661ec368fa29c9b84599a0a26384dc9f1321fc2f8bb12a144638bd22e13131c8710a354430c7225230a29860ce598bb2441246192b1164e89c84f84e4cd4fc8187d13122c2451d19e9b853a462d29589f98621c0ce16666a6e2044392b54c2cc53975132254998204a98b63e88c9862241f52b10e2184f5451771f48e82b9220caa986b1121fc4385553713f19ab288724c194151da42cad89ba060ce1accf61c1c48c8598b299a144aa82199e9b8419860ce958871340ba2c45b1021ec419230489022689b9160cea991e06b5948c85b11e42cc70890ea12c3285f1064ac5395318e10c4397a28a28a27a9b89b89baa620c2f1454647d10e0872042c9332329584c91e4e4588c74b46642564c52d0bc91843b5226ea093d126524b486527497)))))
(br 88
(br 105
(k 8 23 0x61407d1554f5852669b8cc8525045043535a5a45909b1a41f42c8a6272958aa8720ce2044f8972241a415c890ce1243a9692563681c5850da5044288916abc848d6513d22e16a615392465ac45c3393d2e629d6313b6b48eaa21b42c645d3723aac84e4544814dc5151727658ce09ad256a689c9174cc4ac9c91d4bc4fd552b68c8ad9370ae1365386322e0360fc8b8630ea0a4349226a83d889039a6e26e4cc9586f0d645c18c44ade0d43d92e14c911860ea458d50e25e8139550925a46689b1aa4ecad94d2be2aa354a894d45c40c2987f21656c7316a4b5211371361c43d86f1372cc3485993e11c99)
(br 95
(k 8 29 0x1262240f40894dd5112649c730721a4af8348c213115125d3724e33823c732149507507423d1701d4914dcafb0e0e61390c2214735443891702c855232a892211ec392714e5e82548f1fc534b50570fe23c052488c32ccb48b50c448c282a892e5343f96924e214af8b50d2a980ce1e96923c17a0f4499453229c95f1124c4a69992d22d2148e62145a8691240ea0eaad86910a23c730ce24c6187f22e42c5387d08f2448b1392562f4428891362623a84287317a8c84648b1548b9aa0ea2a60bd54d3916e27e53c939532aa2dd8309612a338e630c48c692be45c49c5b9372be45c538d50d230d2b0591f45a83990a9684a88912d1165a44296516a3a83d0964c43398e047a7e5449135249c544aaa561514dd191593544acc70b3664389691194b42246912b19c4508f0488ea4cc9e87a0a44d8af96a0e6a68a6a822aa9684498e26e8b8969aa9082f48f1361f4a28950be16499)
(br 106
(k 1 0 0x0)
(br 140
(k 8 30 0xcc84a93e2ca0478aac286d2ce53cb59692824ccb295b25c12e9f9022ca4589b97a4c4a28c34e41022680f8da2d44ac5702a1f41187f1162141896e1975343e893262504409552b217aa883113719cb28a29164bd1d24e03992e8e95b2be66caa92b28a30d2d09b06c5443d86b0819174fc2f87f4e42cd2b16e1024d8432d22d44581d4b59672be4ccad89b23a4b99a30c350678e634833c4488f1cc3386d0b24ac5e8a731c09128a9c8cd137186bf8aa95b19c972be4bcac823d512ca5a4aa92f1868e848a561864586918e49c9687d61c4f46391d2aa5343f9a731656cb78a713e1d563)
(br 162
(k 5 14 0x3a8a8a6e4749896907327c478c497a3346189b1026644f539)
(br 76
(k 6 19 0x12e2dc1d49b2622cc5395f0595045e839a56256478691861f423c910a711e224598538860c44587d48c1cc5a93e136b189e89f19e31c95)
(k 8 22 0x13696826d6f4dc3895113e30c15512a4b8911ccd484b8954c402f1cc970a612c8b8750de2f42c8c31c46144a95b35219c4dd2d0e233409296a622d4299029c829c811a416e9f82dc7323a27c49c9b26240d370fe126c38338b626e1d56309b22c40c8f0731a420654cac917624b79872c61fc4589313eaf88b84891e2cd230811f48905900ea248714e407e9f91212c4792e1a4338e607525c388472462249f09514c5398e03a92223c290590543688b25a25a4dc4790303a8bd4b490a7224404926223c38a5a9c83912227c14953141564951cc618cd04889b4dca995f0ea0c4b513718e34af223a48c6696f18e61c4289b1860492243483988a1f424c449020d20d23989729a26c9f2d44783108ea6e45860c67a7258caa92b11e57ca69214b45444492d0fa3a85fc9596d27c25c29a3a26ca688f66569)))))))
(br 76
(br 90
(br 99
(k 7 20 0x8a4493f09618c154730730cf4649e834b062ec9889692e10a44834ade1024c59920c5044c48355425c5d8870821d47113d1120d243aae09f25e504169832ca484409061022a8ca0692ecbf04b931062274338bf17645c1a48720d2b0450d2204328410a21cc932160aa42c5cd3d0ea4b44f45f09627e8284190e27c9b)
(br 134
(k 7 22 0x4fa824c4ab84711220c9789309d2a25d8aca2e10eb19271660871bcbf1412a249c908ce066886be8978ce4f49390a2464f47515726c48c9e89713126ca682aa064bc58ccf03d12a5d8958cd61c5349d4dc6643489bab224458d8530e2ee6689b97e684989694e42663a8ac9316a49e9ad19b2ed2d)
(k 8 24 0x670892ec26b0a2144f88309b27a908710c28e6328414735242dc6912b30c17c3f8691364383988509b5dc91083136668c289b0735241cd990671063484d8ca0e6988750178691023394d13b24c9892317e2dc4b86f17633c2a92208120c5d8650822aa9883986913e1bca08855fc1cd2b0ea2182eaacb3a214c3a421361ac9e8750de214bc846563524cc839a424ac4b87133537098b0a204ac8bb2560e63489598630a439ad3529685dc9b9ad332104488930911bc818d61125f859aa605f897524090de19c7103d9221cc832740915244193a2cc2f86919a2149089b0c42461a46693106e1c44082f8f60f64f8989661fc678e62dc8b8c305f21c95)))
(br 95
(k 8 30 0x9b93a0ac2585b0be19cb321a1669988908a68c5550b0f65bc20c7f0d20691944e9230c64c43d94e0ce0fa959a30f61a45b90d10c4dc4eaee0f6216488a70de9c844820cb7194a985b1261ec2745385a4385b89b9220f65393910e1fc9b0431124589c890aaa21a4d8851d41064e8470fe1062143890e4c437937116244bd07d0de20a4c4830ce4dc2485b1261fc4587504e17c5987b2ec114114489661ec4d8551a625c6190b0fe22c5e91e0d226cc7)
(br 105
(k 8 25 0x599312321ac2d93710208103325d3705b27c8592210a3d81e8812161ec4308ca6e5d87f0cf12e1443d825d3d2cc9d07f10625c4884b8ce1441390b0f645d6f09722403b13e42c238faa297d34e3788b05da5e0cc4589f19e4fcad9570fe42cb78e606533c6905d8512744587b12e20c8709d01729c1029b8972565985dae2484a291e13725e4cc8b87b0de5983590e22c274bb11e5e86799a13e45c6792f24256cb886f09129c478cd0fe22c9b0bb22e59c9f82713e25cc3)
(br 77
(k 5 17 0xb720cc72422043d8224b719e484409310f69b92b10e5c4b78c32a6434478b3)
(br 130
(k 7 24 0x9107310223c9986f13727c26e3397612e969661544a83997a1a44596f0fe21c0fa4b94e3346181fd3d12e1063290332e5cc9d04e8672325bc439172ec2cc651263356304b939116166488832aa306818a717614ec389513a9b8871865b8668652de1a4a888717a29cc7)
(br 79
(k 6 20 0x44288fa1c42a95311642c6684ac328378865b91926e2748308b31cb788f0f613a5381f4a733c2dc910b3224438bb)
(br 75
(k 8 23 0xb2139114752822f40aa2c8478de95839a160591cc9d139216438cf0f628a1371652b29c504cd04330c06723c451774343985996e5142cd532161bc3d8c317a4883d95510e30ca285f0652444590a0768b22f4b7b720e6958872ca1552dc9c86727e5bc45a163343d82148c9652163e94e0ca2049110b30c1788f20c106214b72623340586f3465dc2f8750821c4434be8d623c434cf0c32aa1f4b30f6246274a70b72448cae22a2154669312de24ca990b1394dcba82f4734b44588f256274c7)
(k 8 26 0x22c1cd5527e6444fd411534b453839834912244439992ec54d7d0b72f49382f0911943d82296605929c9d053a1a678978cd0e61a44485f2ca54c37ade0bb275170b70be6191948c2140b25b89c91222c214a71660ca618428860bc2f51948c48c8104a8bd48c8687b24e19459896902154498de15b2dd3151473c8f037966022a46a896506f204bb0f610a9f88f1260f65384887333c2dc4306b22c4f4cd0855bc1f49793a116969314dc044a464bd5127a27a2a8670ca4fc9688c92110a4b43293d33c4396e4c45e8932de29cc7))))))))
(br 140
(k 8 27 0x11d2dd3f0aa266538451312464ac9392f2ca166618390aa114c69062ee828408b610233c3d9331125949c86718645cd301f1bc27e598d32f42ccbb09362c1cc8b08f16e5f82dc9c93119e26c938515149f16a2a212e34c9f8852fe49c45902049204b50b54acb78690cf0d358ca716326c1a5a50971664c49f94510a164390b75e416624d5112e2885389f0f622449cb32622d4750752ca8e8b288296640c9f8971b41bc4a83694e5d8b28bb2fc16f1a5390a0a0a2d5631232ecd68a68cf3021b56528a14e2ec8b8b531a194752069e82cd3f0aa22c4286f17e5e841563026c5996e0f9792fa25c3a82d5591264c4af87519c9e94529e5fc26d1d4fc0c55119e20a478551a619e25c8294e0d32ccbd0bd2565f8bb4cd37)
(br 156
(br 44
(k 7 20 0x38aaa95b1512468294509742cbc83da7a1232056f1051a420cd518613e5d817d051261ac418de16e86829cd52fc27e26e4b853266a895b2de5146a90d0fe21c378bb2c624c698552f406f114c68834140699d2e21b4678bf362504b690d2f20d49d)
(k 8 24 0x9d19e1b42f8be92e2cc418a70ae0e62744181144f8de15c8929e2ee5f9710ea1b42fc4c49d2541bd8d4144144dd4f2040de262a993707a828290ea137262378972f242cada7e20a4183113734c4583a97e26eb78a726c56c4f8bb94e2544b94f1664ac5f89b23c34d450c196a2fc82a821371d4988812b65044394534a5c50d12709d4dc53853c812d44dd2112b16c1144088b13a2ec730810de25da30412b24f41022487114e52426b0a0e4be921634415410a98922744aa4624629c8f1371372749e92134c34d450892fd550d49122dc5f89f8b325c2cc9329e12e958010b74842cd411330a44a97a03791226c4f8414141982f4418d34156715b0a42f53729e2fc3485b87a5042f85b06d29cd513f26e51419d0d06220a4385511627c6983518626e414b30da17e34c9185f3544083f84929c65))
(br 164
(k 8 29 0x24e1170c6b281aaea26ec69c510e4ec58d5f0cf27c5d4512fa4c45951d17634898a1a25cb51632cc5448e8b213a30e125375544fc5344986f0732d41cc7b18621c4790d176256348aca824745114e5f84d8692c61249d95f02896350442d552be0a23f84d92a5b85b0b520c4fc9319e15c15cb313725c4dc2b8b72828e85fa8a2a28688f05b8b32d4bb13e4484c45b93a4342245990d25cbd05f451274af8950b630c428930d20f4329170f626cd507b22c26e288890b21ec27c670bb1a4a28598ca55445c5f11730c45cb8ace0ca4aca71aa0f65f84089f2be29c870b30a24b86a8a093730a66cb78d507abe91d28a434909552f4d305daee564538b52f65346196b2ce6a44f9412e22e25bd331173542a2b894114ead8adabe12ea78b887214e348988970b245d5701aa195332ea9b88b2a24d8d317627c5e88f0952ccc5ac60b74dcd48a712e62d3d27654d05)
(br 172
(k 8 28 0x2ec4345e86d05e8de828012c653c358831024e81bc9d474678c30852cc4149308529c05d8bf4149d2f42a94f0924f4cc98516a4848688110a29c58c670b41634149d88b6148e94d28a27416e449551864749892a4346783d8bf2cc3688f10229c9b0b50812ec5391d16669882ae22622244d8d32aa21ca793f29a30c6785a96e29c5985a90a4f89b8b70908ce1145e88f1cc868d325c27413a19c512fc2a8d31514744589309226c768691025bc504aaa6e1a6b18298bf2ec274d51231025383b4b327c4fcaa97d17a5ccd189ea2e5aca793b2ce40c4d8ed2b627a999712ea55cb688113754c4f415d77534a092741434c5f89743459)
(k 7 24 0x4a8255375345348307557c9d886a2e48c8285719e1550572143996e2aa8185b25c25c1690e02b92e9b84b97e48cb790d2f4458869a60b31034855512758c368bd20a22c930950b74749ea8a0bd4ac6983d20a20a4db521034dc698533521a4b7859a8a4f84f91e12a27cbb09f1332fc2d85710e49c4991d28a434918d317a2ecd504d96a1a44588f17a1642cc418bb17a5f8288d617a6989f0ca1b49d)))))))))
(br 78
(k 1 0 0x0)
(br 140
(br 88
(br 106
(k 7 20 0x3aa6211e8794f13132aa695513b24c2d8ad8de2f42dd2d0b30f22855f09b0f224250a8227ea284ec9f5645943c93d26e2cc5395907d34d2312b0b2b2a4fc9b943282484ce9156d4c487d2065f82cd390f28b82fc85474474a9)
(br 99
(k 8 36 0x5e8989590fa18c8f0a8a728e91509c95a22c9da8209b93f33cad82330a214308892e24f41c88b08a4548f1a45b88e86b4ac2f4b294527a40c968b7256298951cc5a88e8fe13925c5924e14217a4b8631522652f06313253829d1d0a2284a09391272f4bf11d07333c5a90319c0ce9d87d25a5f4818b70d21445f825c4a8e64c454a3a50412cbd19e8784c48a9414ec4b8bf0ce4745e85314e56493011e53c678e69d8b52822f4b18a9142878bf0a648c1085910a12e17cb70ce13d1cc2c92656422cb28bd28223c1747915224d1d14e0d54d04b53b1424bc6b08e1bc2d85110a22429833c7348c4c88f27c22c56a2e0b202c92eb8aa22a2a68b993e59c9b824d5b4bc2b69d9552c6b78a889614e8e8a8a0649c1ac8194133c4bca8af20ad4ed1508f22a8784b84502a48cc79452722d48189ca9a4fc3390f4f4cd)
(br 155
(br 43
(k 7 33 0x4b86b12a58c338ad0974e44584ec8e83c8f6678a713e0d4a28bb87b2461cc958a713e6983f0ce1849e84b92649c2f56311611e3790f13d2fc4753f09eaa2a69222dc2466986f0912fc5e88b1514fc5490f2d21e4a68b72144752d0752762dc4f94217a30e9da2a14d4ec96a6211e2765389313e3485f88b13e24c8794d0de2a212c498f249c244cf22a3e89d91d3341cc8b8a12ba1ec668b714e58d03)
(k 8 27 0x9582a26794522a4894d27a3065090f0915bd3b2c611e4cc850549369784f8461224981e92310a4f47d07d2b2968ae99a276142544908b730a1a4cdaca22c48829a9daa223c459262de6787d13b334988b18d35645353f14d4b4998e629a60c678a6a7608b1cd2d2460e623da115d6c418d4147404791d0dc0dd41244cf0da5fc07a3582303c9430c608ccf0261454e48e8e64cc4292b21e4786786a4b42f88125c1ac4715222c5089314e5e843d4d11723c538bd2b266cb193940c474142564732422cd6504b2f49891502f48c818a72fc1f527))
(br 151
(k 1 0 0x0)
(br 147
(k 1 1 0x73)
(br 83
(k 5 16 0x12202a4a69235bccf16c9682590a2f4498471425048f13f26c2453d)
(br 187
(k 5 21 0x1cc45c4e54f2be096878610ce5f4b48c3a7a1f43489b4ecb184ba5a214498a101792e9183394d1425f89f)
(k 8 31 0x3d12b12209d9032448e94d0fe4acb192d26651442ade478bf97e28a9e82448f185172fa2d44f94f05e96617a6789b25a53468445cd096b24a4b4b4848a4659c5454f4745fc61a5612b2849b5144fca797b2662842e9a10ce4b57100ac2db0e17c999670ceb787514240c4592d3425682fb2e27c970a68a8a3a9d9412fa27ccd00d49734e2aaa296723cb192b13e65c5c4cd57c1fc5f8910a1166698a913e334a78360b392b25d451cc26c5e93b10233c22e9d93110a15c5e92d2ca1ec3f93d28657c91ade116618931425f44f8b529e348a18b295529a5e49e8bf286b7847ac65acb489dae250408f4ec9594326658d6f1a626ca08c32d227c459ab59cad8a2a9e04792e48d6f5f422e4749592330e56cb19655bc5bc9b12622c5a8d3186505732064b53912d23a2541887d1863344896300c92e4286917e5b85b94d2ce57ca08d317a24c4596332e53c11e8e9714cd0f))))))))
(br 84
(br 72
(k 7 21 0x29c2244592640d370d24c491881a7e132a284d12f5e4136a2ab627e4286041953d4dc7513728413723d652f46051d10326e14519c9716a43ccf13912e2d45f94126e43c97a6613d2cc828bd3264cc4f45e91d24e9f89e93b4c411e5ea4611e19c82ab626e11d4dc6f33c31)
(br 106
(k 6 18 0x3485ea624ec6192d0afa624f4a792d2929f820d3f45c08956cb49424fd4509da0a5988289f89893650a9a0de105590c326219c539374bc21d0f0ac91756caa8c70a26c4a6889166644a08f22629085951748c26d1d)
(br 99
(k 7 19 0x3523c94d5045356317a2ca2c610c1e49b5043383493129e5dd05131136d38bbaeaad84393f19e4c89585ea764dc82ade29221458ca127625d3d069105594908fa14d4f4b290f27c29a4c89f4b42765643e8f2514989372e64f44f93f48c282408bd16f4c52f09315b2628299a1026043e9310d23351d)
(br 197
(k 5 19 0xacaca574a494d2e224c5e97927a05a438b7942262a284090a16419e47a4220a668a2ab611d21541)
(br 204
(k 6 21 0x11d0c32fe23c204a690a68c2c8cf16326c5051d1654dd4520a302b7840b2219e5bc508408a0a1e4143392d26c412d2246534509055c416cb88fa27643c8e8c332e49ca08afa6e9889f96f4f456ccd)
(br 211
(k 6 15 0x48c21c81898a3a2b69d92d1422148f13d2b24753715b15c6192f0aa94f604205712b65346194525e265650a719e30cbd0bd2464ed21)
(br 218
(k 6 19 0xd2173276a0853c4d90229caf90f11749d6512315c505375145356f0c34142f571181474908cd1374c420445c33d3750490879262334415710a299e8e898a5a49d33)
(br 225
(k 7 23 0x59c878999774fc474524819852628294d16533c9193b4dc2848b0b54b4604b89270b2504438ae56c13f26d410ae194288613025a4938cf0ce6442c8bf0ea4b498a8a1425053d24226220426c8f0d20caa092f2e24c896868d4521cbd)
(k 8 27 0x6719a9ea6e514818a0a7616f2769e93e2de3c84dd0515c4ed2313b27eb884098626e6044c9212e24588284f9455bd590991d44ed2d08f2f497834a3a0b1ab65dc654cf0daa096f1122c633c8708b24e4dd230bf5343a8b4a3a10e2b8b1a0a0c32f44d90526e4b49096928421ca6ae209db024092b25e58c6452d2b648ca494d2e21a43c8851f5650c0ac629227eb189b93f45d41047a0ab78828ea2823c882850a6e9889ba42102b88499034745c4b7a5a2de19e9697a4bd3318112e26e9692f0814741ed710bd4841364fd3727615d4109b84112c23ab799e5c45092129c142d587b24630c9697110e4848b17756c5649b8bd1425344157123a17a4fc45a828b84dd6527e9385e99508b23c2e87525a26e45c928bb2c657c9594f2d249c58d2312d30c3a8a28ae55490aca10eb784ca5e102828b28a15e4102414b1b023e9711812de8e8cd61dd1)))))))))
(br 142
(k 1 0 0x0)
(br 76
(br 106
(k 6 23 0x7f284968d32d24fc3e8672764bc6391513b4ac8782d9760f64bc9f0bb144604890bb48c3c87315b0a148cb793327e43c4491510a2ecbd1270f248c1e5172422429b93917a4c41bc4997629cb3)
(br 99
(k 8 31 0x95a76414ae90312311e29c29c8525a4f88a95915148c958d220ab3827c9722ac089b8a70ca56c4992d2aa4f495a6212148d270289271a4bd13b17f1a4cf0a1262878938bfa4226c678bd28a0cc958cd27e144a68a145c284879171232f57104dd232c6594338851ccae98f2ee61ca18a690e2a2bf8aca7e24cb39490a2a7ead90f034886224918cf45c5cc26e50a46bc89c88ba564dd810418a71269fa2a11529a58d374142bab194d28a5244993f115414538cf49c276ada6216321c58d3721e9e88b89ba7629c2d49320a514cd5045645084c4831732924f55b22a24d410f21424c4ad0fa2ca918a70a4a8221e4999e4b42dc6788b2f44ac1cd4117a4b84d9152fd2f)
(br 57
(k 7 19 0x17acb93b14559c4d8698ce43c4fd270f641422859aee4bc1065d8cf2c62ba568b719b5649f847a460a22ec48d9b2de4c4a10afa768a8498831422ec2dd2310a22cbd0bb17a19c7b13b24616e1acbd2cc34c2dca68862cc2a88b0ce4fc9683d8bb2144c5031034549f0b2a829393305689896e81828942292b7834a760f22d85d9262ca9385d8792f42f4b341537)
(br 55
(k 7 22 0x1a48706512e19c5f92729240c498850ea594a68b71364f49116629a3e85d8f609f23c2446509a40c23c6917e2f42724887b21e678a106516a4da6e0fa0f6598610fe2f42f44389312e2fc4087b2445a8a10b526c2852f5bc27ccd)
(br 190
(k 7 21 0x9184d98132a5cc4a89319e22a48d375042143d90e2462484d91e246b789d9372065a4b89592f24cc9388327c13ebb89b0915044dc8559462cbb8052462f49684890e228bb842a822f4b88d210a282ad8a1302684d189da2a22e48d5113b5a498986149504cd13717a58c3d90329224cc08052aa2ec218a119a30c43a0a22a33d2f)
(br 197
(k 7 24 0x2822145b87d2424c49b847822a7621c9394517e2dc23cbd2061d49113111e3485653b27c5bda11456542768a9652b64f45648f6242045ea5e0b55649c9a12622844f86968c45d7105b92228222c508bb10621c8111e1762d45093ea689d8a117a1543484910c2f41f5032b649c4982c8f626e348a14141849c90f2565a49888f27a618cd)
(br 218
(k 7 19 0x16f08528a48ccaa8233445cc309093ed387b0914bc0c46910540c9689b826c850b64084d91e5bc6689b8f64bc5bc6925a3085dd4125e4e4cf040a8a23d69047aa243c5b9312ee1a4329631161e49693f3564bc829372f45dd71)
(br 211
(k 6 20 0xb2a684bab2619311654dc5a83d9235dc3c96f19a26c2f44b92323c29a409810d35649b90a1221ec534c3246284989212eec48a688f2664f45093e1363482c85d8a110e5a430902555051594bc48d71)
(br 225
(k 8 24 0xa689da8243c9392f20a4dc4ec20d4d20a27a604b795d2425fc4392640c4dcbd13749c535312e24885e93b2be26e908b70ce4ccb39270f26048292d2624bcb88695640b35149b8cf17e488bb10e26e5b8691425c51704f8b31162dc5f8834dc968a110e0ea5344196f2142448f027c914dda30b714e3484ac810d24b52f145069244bd13728251435aa08a160498840a5e2b23484897a5c42d05c21c309210922184295b1a161c8a88b11e4fc969693024f4989862820b4cd09b94226e4ed3d2de2549689ba425645f90f2625c49b)
(k 8 24 0x915dc4585353b2824795925a13b11e488bb24e408328d222eb88a106921c1029b88604f9029d85bd3b23cb8a4628229ccd186091534b195919a4b52f07511e484458b72a24c43f8bf25a11e1e4a10835bcac8951020145392710e5c49b04b91e204a287925e10c6197a0ba0655154d0ea1245e92732a5c4ac90a2765145dc5d923142408bf11e13eb792d0814bc8181fc7d09baee514912821269784897629a50aca5c423c819271428282c9270ca11e9b97a16a10a6185916e4bc5f14113723c6909109f25c5f8b52ee1e48290e3342829e9052de4b4ac8bf0f22843f88110e5c49b01953712325d7708630c5b8a10a15140fa40b462ee195410b317e2d4d28951262f45b8bb28228440a0a29a654ac87d2de1a4b89051644fc96a4e28223c870814bc668b788117e33c0287f2b20fe478872e24bc9b7443b))))))))))
(br 106
(k 6 17 0x348a694156ca493d0a097aa285153925630cb48752de1ec5903aab6aa8b2a420594e482b020752f49693b4c434c4ac8520a99844844a7630d0f16327c17ca7)
(k 8 29 0x2dc1a43513e18e9190f11e16e9b81a8e616e618618962ec988a705f89f92331c498919372fe43caf8812ce24ca2a82398bf83e2dc56d890570935dd1714e0f21cc158d316e0d4259310553329189111e29c8701a98e1e4369312464dc2107311e3d868d171766197a0bb45c5e96f4cc4c40e6918a893716e22c9896721e1768b94924a4fc968d229c117116bb98d1064c5371411cc572665e83993e33461b561372041232620aa4b9b12b622c9f97a1a9810ea3344892d26639a5e09197a12328aa090e30c4d891594c08750a252496863931246ad93f49c3093d16f0914dcb194919a18e19a9ba722caa085bd3956c50457c9f2b663cce9491514ecc4a7e2a292816e9f949504539552e22ed3309ba821d44dc9f68419a2184f8c7155810c715f4dc14e4f8bd544504574c453434a4e09316e9b8c710e22c4fc27d2326226c694f42445f84197a3345a88b0b727c5384597613eb88399025547b18682969))))))
(br 144
(br 88
(br 106
(k 6 13 0x554bd14227c3392d11726c40d1d04284896e2644d86724e31cbf1e4454918a54dc5a4c386727e3e89589da2e29caa84ca5a2ca4884897a698a9)
(br 99
(k 8 21 0x1570bc92e164548a713e16c5a8a093f2852309728229c54a3a2824983e85e8b51423c93d09f9422d43e93217e548cf4b404ba7e96833d4f48c4f8e629e5a89e8fe0458791cc3589313e47aae29d3b049942938968398790fe2ae4592d2844b49c9262469394a2761645fa6e097075284284932944755516ac385f8a51262844b86745c26eb494d2e22fd0315108f15122440845b0e1fca10fa1d45a445ca12142844d1392d44984f93914a29c568594742646715240ccd)
(br 90
(k 6 17 0xa89124e45489919e27c2987920657c0e69189b2824ec3e8912b24744296e61c284819392462fd3715749c8b8a7)
(br 142
(k 6 19 0x11e24ca88a51535049689bad226c4dc3711611c5486716e29c30c23c1e87f3525e8590b64ec2821249d9a92f5390755a433a3987e0bf4dc93066a6e22c9686687f54c851da4b90303d34c5bc22498aa66a481)
(k 8 26 0x2da5049e87d5942b5592629b95f3525c45493905f0bd142478b32d20c42249595314230c2b85b1e42b45e94e0a25b8488b314e2644f8811524284b8c30fe56c5b9169182d90319c1231165089b2620fc4892e5642848515218626c488f224640853137142ab8c39311022842b8a72f44995b4fc2569d98714209cd324e0cf060489126c38b299a674b9a6e30c4d8a125c4585908192e6744c87d1366985345c0e6284ad30245c9e891a5615a0be5094a1f45548b8479664dc5389b2642b24ba822e226c4793e34d2d03d89745c2587525a5a4a98b725629c17aa98890fa21454cb724e14c3f88b1cc548990bdade0fe399ab29a504c388b26e16c81893266478672fc25ced01424d92e33c3385b2be49c498bd13ea98ce97e34d0b)))))
(br 106
(k 7 23 0x14f1232622723d899055654218ed2fc21d2b131144b484d848a7e504ca9692dc4f8a705f2a40ea98b025088b93b1664c48a93333a9b816e50a62262aa94122e48c368b31761e52d0990ab9421428b92729e21c1fcbf2829c895a92282af88193d29e29c9390d30a4c4639532d2b88524a09424f4c2a7613345c9da6e0e62fd2d0a124c3389c93b27c5d94a1f4ac91d)
(br 118
(k 2 2 0x4ad2d)
(br 80
(br 79
(k 6 20 0xba9312041fc992864ed2315342c4984792314e458a0aaa1d421a4c96a04caa2594b7a464c45a89b14142c48c8b24e638449a627ea48a995224614a85a5a2469b903)
(br 94
(k 7 18 0xc7176ad92b504b282ed534b43a81cc9708121c638cc95b504539571522252309c93f10630c47aa621c7b15349c998538ab8a6a7e0be4b84b96e29c12c8b12627e24cb992d2465f98e20c5d8c31a685815aaa852a7248c3a98e2ecd186f45c5042b55f24625aa48afa4e1bd0d04ed655dc9f91714e2ecc086f2664c53708f0f617e2dc572665bc6190b13943491)
(k 8 22 0x63b0e22c9f8a790d56c33431d4d122b8a821494355f0a229a3a8a6ade1414fc4e45bd6531c2b5272be262ab8a70224c70c74e4488c3176264a52fc176b2891165256aba1a21a45886a862a523031ca52ba604398992a218e9e92b2ca4cd411229d826420d230a98c70b64ba56136cd8bb26652852af26a44ed8129a55454d3115f52454a5a2ae17e8585125a26cd30830cd14a56852a5a14a3a8bb45c2ae568858bf29431d3b0ae244418a9986186af885a2e1651395c4a55bc0b4919a6132294a71762a65491e14e2ee1ec26422d3b1262ca8b94ac390326630eaa8bb26220537)))
(k 8 23 0x3a89317a1065294d07525a5f85fa1614ad484b423c975bc81282086669251031371bf48c7524a53466aa623a294ac89b20648c5e8c32824e44889f4ec25c4ec3a89f1329b94d21621c4088313745c4292719c21404ec387f4741369d93211d24a1f44baa626c3fa5a5348184d2d417c8e9930f25349d94111225c5041f48ea5a2145b09b24c2fca51651174b50308111e15a14c478930d656c9c82f9064ac5e4388ea17e16891a764390326e2ecbd04986b14a2f44790e1bc4d99e25a504a68852069e84b99a19a0a29d91719e23a528bb1063398e12d25c2f87f2b61bc5d87912221c5389b08f2fc8b)))))
(br 106
(k 7 16 0x9e8968d223c5986989a2ae5e92726e24c5b85e97309107a4c82916e4b49586709b34cbf13b06d2f43491217a4dc5b8bf2f2288474bf14a6383880744b1cc31d2b05a1d4308bd0c70fe2fc4993714e4c93f1391da42c5f916508a9)
(br 99
(k 7 23 0x5e44b53443c25ae250c3388b23a2d2272b895a24c5353d07929a1b4348a122427a528c615aac8535390f21a4bf0bf20605b2fca512d29a50835a1e2de4fd0b1d448c1a50f1711e47d09792e1fc3499e13e29c2769690319e28427c951cc258792d412e5288597e548254508e6206228bf25e2a49910f10f2a25082d96a59c9792726e26e8193f09a6684bca112e12e2587f22a47412d0f12349c4fccf12642cbd)
(br 155
(k 6 18 0x1594ec47813e67a5e568bf2c6282c0862d51534126b494329a2a4ac8bf47443c4996309a5449b27e2a2bc84bd4d2ce5a42824ba2a4fd571391a648d450a6a465092d0535395445ea0625a2f533)
(k 8 28 0x2fc2dd630fa22ca88791321424a89123a564b38b51a61140ea5099b1226143e9591a640850939134548a88ce2721a49194523a2ae2569c86723a2b46990226426ca94b42a4a70971024e45494d1324b4539260e62721125f9590c20a43c8990ae17cb993b25a0d49719e1a4548a715730cbd044a46246a995922a4749993d12615148cbf316554155451da276b389f14522c8585089750433c25ab894d1da42d6f06e11cb39331162fca29150d227c49abe17eb18858a713e4e43491d1265042bafa0bd15a9684d2fa4ac4ad6728a2ceb988b19a244c789f0d224caba7e14525c538ce4789188596a2445495917e55c7692f49c55c96a06246544276ad91523a5f4818431264bccb88b25c1a4b719e11e9e85b92d50425c6726628ab3856c8b49d0f)))))))))))
(br 134
(br 133
(br 108
(k 8 33 0x9c848a6249c252b197530e5ccbe8a125a13452d4922a4949c96912a19c638619161864b8a5850a624d86192527413a48a2229a12288a8a5f89193e03ca46959460912fcbb0568618954c49297e28cad8690ad48c4e8c70e65144f881222af82fa4886124a5249c9110f62541e49d2fc4988b18e25c4454509d694c895b0e62ec968a32f41e4568a30bf2849591522e55cad91e24624658d310b69869686910251412e6197a56451c5e87525a56a8609b2926184889d25c888791021ec4484e97a2b4c90ad1294accd)
(br 100
(k 8 35 0x1422464886784cca0ace34c8186911e0c44988329c448750921b420845a521e449caf96f1a64bd3912924414e4cd270f225c69923282a794a09b584510cf22a48d711491c4274488a120453c455295fc24c48c7730e2f52114f24e4b47314f5cc25ca09172e24542952d24213aaf9852464a52b048ca10a750429869149564c39031061e45dc91252484a50a526c1ec8b2fc22c1dc53c970a592e4186f1262049b0a51b42844e9410de2b44597e1032fc94a4614a24eada2a04192e528b19454b48a9234acc308918626c478a70f633d110a4834892a2a4a451d5b58c26c9716d5141424a49753c4a5652562c696894a46619572062f543)
(k 8 27 0x698ad4c4b48bb2f42fe5f8793544c8730a79a6528b507912234d2309c986ad8699060a349d870d350424ccd1870a7334a4a861aa5b49b097262334a097316e31c4c89b2de51cab9274ac72829697a6249cab9332d225c18613226c449394c445a96186b497e29e9582448729222c4b9630e656d5f0da33c49c5f12b05f4915c4459412d2514448bb2dc5189f2c656caba46246408918e217e4784c44b9222d46794e056c7b1394acb52644599a0a4ae221cbf12e6244c9691314e4b395b10617e5a87513e14eb187308629e4e49b25626222cb39572be225410a714b2d49c897334729421714cc25ccd112514a492f2e619ab19590be1cc4acc334d111470bc898a7293a2260459c5fab233ca19490f22952d)))
(br 139
(br 132
(br 103
(k 4 12 0x59a1e4643487917a5cc26ca316e34c4b8c9)
(br 173
(k 8 28 0x12e04892e918c90648990d24bc9387622c4a89597a20c359492c65098624c604a88958508a2a0891a8a594ab9490a09830ca55c4996524e4f44c94928e3544a89d26c458674b4a50c3012e41936528c90ea48c7286f2846a8d91b426c10cb38918ee23c3f86b24e11edb97a5646a97129224c48cb388f37a5285f1ca3d84b48712b48ca49b301dc972f4ae8e52e217c504c925a19c4992727a524ac89b1aa20cc30da8c85282fa4626cc708324e464890b0a5625c2c64d9892850f05bcc31b23252b06187528e5ac3394a12e6c852a5a2544e85f2ee1ec6a9591444490f10a524358e225a50c618c909e9925289311e09120c1ec5288f4acbb84b12b10c4989591231ca10832865dc6f12324e879760359222828788f0864c8a313a2541223a841a1e35628c9924e194bd10f1c443c891aa21e2449b19a0790ee8794a24e5d861a5a1bcb3)
(br 77
(k 3 7 0x1fc648d52b25c4b796d)
(br 164
(k 4 11 0x1772c65fd652de5444793d2722e696947)
(k 8 29 0xb2a32a08c88a11120952cc2ed23244614c914151c2ae2969190654428c7168c72a86286bb97902e6a8a8268cba9972ee62c6496f06358d231a643caf9572d652c5b8a1a5eb6848c835140e2948bd28e2245096d1aa324bb8952ba938ac9294f42ae5f8aba8246487850961192644c49772e2574bc95f2ae36452a8a1324a5631411c450d732de28693893b0a5ac9e9515fc52c5fd194e451cbb93d4b458ca8815c872842f4690bf62c284b71aa14748c58cc29764f406e9194634c6385292e38e5b43b96e24612d8b20c58c4b8a31c45fc2c65ea821d49c852aa24f41e4d92324b46a9661666682f4504cb96314a1dc5b57f48cc79732724f497942122428b32e23542da614ae9452862ecb9a46246418a51464e49e97126448d19192142c086a8c94b4246bf96d1466c9861aa0c1ac6574b0a46a092a2ca93a5614227a0a29496f2e651ca294125e4b4d189529567)))))
(br 102
(k 7 36 0x4dc09b8ce4a4b386332655cbf98527207c9127a5a93314610c2a8a111623c2c8cf444918b728616aa38296a89414445992527a5e49c91524e5152b0a12244e48c9b20a14644b8f212e4650f0bb8cf4646189b166594ad14b2465c48792b11621cb38c30b21743487912a50c448ad146698a5)
(br 155
(k 2 2 0x5e959)
(br 97
(br 108
(k 7 19 0x9517f166919491454b452c9c84ea664f4a392b5cc5254d09512e8c89588cac651c93ab613ab382441225997a1643285f0da584bf2464ac4b88b28ea184b96312b4a4a112332412b28a3b89911e508b18da5d81923b92d2222dc3187f4ac4b88b2b2274a3)
(k 8 31 0x22251c5196d11e194a285d13a3544b849c99056c910fe254832665451912e1d4969252da514b327243c698515112fc25c1ed5b2843681515c51125a2b4b348c2fc284889252b691afe0ad93222c7b13a23c518ad2721b45e8d204185aab6489270b65b44b8430aa4b4929665147296717651c9c97f21e284699021632445142845197a1428884c96629a9384c8ce4b519065497941444daac651c9e98b2d429ab194527a23cbfb4612a284bfb0234c58c94ada29a46539091a523681592e4952b1230912cc4b9811a64f4a49591c44cc91859a8a5cc524a292b25c9c94108358c6a98150c8a8a512b14348c92899a9a246ad8b093614293858c58d5b3566e4ce9252844da524642cea6a222b64445f9251021c44994316a25ab992e133505150a515b116488a325a14a4d8970968ee4c87122213650881176125454b5524c9))
(k 8 31 0x2841063d92f1aa5dcaca321224c8a18d21332dc56936136968535112865a84654d43c20c21c2fc835fcb68d52b658c96a461472c68c95f21e2f45d8ad3265fc6c894a86a4856a2a33c52a4e5444448ca725044785f8a48a18a117a294968bf15a4546c93919e93a5e136b088709694a6a84d9021c456d111435fc2fc5709723c4cd4112748c2b6a09114acc49920106296888d92be9787516e1e4b0a329399b246222bb84187733657c9e8bb1ec4789713d2c25f8ad93a34c91272122bf852a564b46a8444879392862946aa4e4d95128259973)))))
(br 132
(br 161
(k 1 0 0x0)
(br 83
(k 1 0 0x0)
(br 172
(k 1 0 0x0)
(br 135
(br 145
(k 8 28 0x1322622620ec6a9692c652c354792ccc286f0ca282449271414bc928244b32c61846392720c438c32f43882f456c39a82598cf30a49c9294525e334a388755c2f4690a79aa56ca59b2324504376624b298335aa0a9e5846ca5a0491a4a10b88951975fcc49572ba1ad5b55109a644b0a825e45fd3131e2629286a9b21b2312a88a12cab986aa4e28a978a79414b4bf0adabe2e2a59733061aabe89518349458d651572964398718e54c14a5085113e625450d54bc96856c9729e2dcb7852d6d36a56d6515b4b5410d394627c5d8bf3252b)
(br 163
(k 6 21 0x25253c388952da244a489f10a52c6c9651aa2625e8bb0d62fcc18c304c4bd176a59490e24f45186b19e59ca98835cc49577)
(br 147
(k 6 22 0x3460aba5e54c9694f2c294ab630c6c8488e25245e8524b34c42f46f07935456d6712f2fc52d7f129324af92b)
(k 8 27 0x4db2e53c2cc66d4f17eab84d9a659c61898ad6296b1869abe29e5a553197097364ab84c87929ec48529aa27cbe8b797f2d2545650a32b6a08284892960694c46a898a82418bf04d2cc594412f45ac56c624b797aa0ada2ce2dcb696317a21c2fd572142d250a4a9582f4504a556c5b8bf12255c59a720a168d2d04b4991dc49855c37ab64acd389d10a2246197326c122264b319a5aca592d12669c619671361865292e13127a14c4988911627d970e658ca489b2ce6c85e9920b34ad530c301dc92a524b4b99a729252936508289761b2186a593d2fc58ca295327a524c295b17628c570948bd4ac5a5412724f4a48951410d6524218d926cb70b32d2494a4b0e28a56c56d3d29263a5e11932e5cc5f8b72cc318b78ea494969390966acb482fd4b364af9452d63249e8a12cebb82cc2949956ccf))))
(k 1 0 0x0)))))
(br 149
(k 7 28 0xa8816e618654a44a82dc913545ea622d23c826d5b09530c6397f2663551912f4e456c8714f54c30d4112916e5cc438952824bc8524a2ce21cb694125eb2937019c910794c49b9412ae494448a316a34d293350f1922944e44d8c72c2214a888719aa292d28e48493911)
(br 67
(k 6 23 0x2297e48c98a1e262bb98913127c3d8989aa302a08cd03640d4b495324649cbf0e29489488f24e6486c8da8795b0f64543b986294ac852a8a09b4cd1112729c90943)
(br 129
(br 82
(k 5 14 0x2fc5254524a6493d24623c389292a2123535312863344e537)
(k 8 26 0x12309c97e48d1115a4943884889b14d17a4f427d113648c8ad0831862dc5189f21e918cf4c42221064da622b55b02849148c1169ba222b4751110b8a625b90213e48cd50bd1864789786a942a3848875069264678bd15a539430bf10f14b2fc29a878832ae564a9897a8e1ec51d190a7222c482d51110c4bcc712f2fa56ca88a330a204c499517a55cad4dc2fc8ca8612e48d7f0a38b513a34d372da494388a312e1225388cae228ebf92327c59c9798698a5214f48c5695713e4e427261a5e50c9b92948456c2624445094e54c2883c96e30d2324a07b13d48c66d5b2da1e45195328e9b9212e230d290a12040a729e41a4659c479251026c8444b54cc29c9895a1328783653124243d2f10f0989329ba2a232a189794333c3645690f594cd05d4b19510f22753726619c4b8889222042dcbd11134c9190f0910ee4f88c99a50d310a12b44a5212ca3548912f1111464b90f15a5fc9487124656cc9))
(br 83
(k 4 10 0x25c4fa325249c8791321ec968c9)
(br 162
(k 5 18 0x4ca324cca98bf28e2f45292305954f2e62050f2c25fcad937099a1e9c8832b24648899250c668d9)
(br 100
(k 6 21 0x5f8912c653c6796112e091176294c1a6e33c4546a97e48c48c2f89b1221421d86f30c26c8128249438a5214148c6b43c9094310624eac911)
(br 82
(k 1 0 0x0)
(br 161
(k 2 3 0x2ca50499)
(br 144
(k 4 11 0xee8c94126e5b44787928e534988a1)
(br 102
(k 5 17 0x912dc1264090a262568c32ce6c8a316a5044488c94214234a5266469923)
(br 155
(k 7 29 0x13609b2cc5f8a31422554d111224605152be1ec679770a584bc2da55d6316e2749b0ba1a441a526c97343c43c810b5936998b5a4e33c204573125dc3d9532be988b19aa1632b6978853425446a9532f443d4103aa62ac923)
(k 8 27 0x12a28e418ad2ca9187124a5b4a9949136266b393910213153cbf84c4b71425b4b38bb17a61820d4b09d48c9992f292a6898933312594a695324627c5692f25c26d15102098906a594d22a33d190e29486c84ccb1a4e28c6996d11554c678972ae4b4c4a52232bb9650ae2ec5e8d5246ad829e98a52a0a1e05352756c6789726d111395640915946185b8910619530de94a4e17ec08a98c326c49d573125dc4f92d12d2ea0f248a5e6c81865e9b227ca9ae625e48cd52828782889793225cc293925a888ab853d5349ca896b2fe52c6a821e988d52a653d2f5cc25c5fa6634c5a941246b680ea6193228c4e88f0e6584b494125a574ab9512a62244d88892e4c42685b24a5349c879564b3)))))))))))))))
(br 140
(br 129
(br 102
(br 155
(k 8 27 0x5385386924c132484b08f615c6988b1225dd4712122448cad06927e51810651c9094966c638f64ccd697f27a2b4a6952129444b70a120a050a7e889521dc2845529a184c6888a7a116a39210ce54410cad07b28e5443e8671321dc4a8850ae534510a928c664569120672a4910832226984d96e33229c142948f64ec908771225a8a896329a8a93e054a0a224288751461cc5b93e2b4bb8793641522d44186927c8aa1e1361875344d9594ecc195f0f616ea393f15a0ea0b48f1292ee565170a3a9a6384d93b29c4a51507b14e2dc5189927e26c638a916a5443a88f06d284cca2212227c698ad48cb1)
(k 8 34 0x186186a388f56c639362544197713e1a48e92315b5cc2649e831c9f11ca189296230cbba9e11e0f6186b389f26c5889f96e1623985ba1e5dc2c4c719c4fc4fc674444145706904154f23c475291ec59d3b08f4541ec5096213d1051b48f27c28e2c49e91d53c4989b2ce4543398e27e4a4a3a86058a9e69caa9670b151c53d9f2424c4dc82d31a5848f09224ccd82c53b0da254499550924758914f31c3d89f28a414888888ca2d44199e09da9e638ad94548c99aee0f2364948a128a2f94e0cf53c539430b131c7701e4b11422a48f57c2c41224c91121e34c56cb126d17))
(br 97
(k 8 24 0x28e9893f12d2764b828a23a2e2b49c8c90de4444a4b389c96e9f8648b51025948885d2aa4c49c86f11e4b823d2930e8a894a0a1624744c9731334449f90530ea78a787b4942c49509743c9b14730e2b8b09971cc56c6c54748c06325c25c6509e34c9b2be1641ed170de28e2b8378ce12e19cb70ee4549186b02a9425e90f13e6a80e69c8c92b258c5695d29212e8e89b152a28568ce2ee2b98715f2dc23d0f0971712c6ada2e142828288348be28a4b9150ce0ae4cc5685f24a5b823d3f59cc089fa3a12e98898a1e94858c358932be509210ce43c2dd5b07753c164bd0fa5648e915354bf)
(br 142
(k 8 27 0x548b520c50ca30c900291629eb88672a41c87929c398a386c8c2638549120d650cb116e0c72c4770c72521ccbf0a913153d0f0b108f10248ca731625c398b70ee43d730bf354204bb8cf45c51c5397706788112e53a9e1029c90f22e2dc1bc4ba8a29229d2914f62c324538cf11723c9c8b720c29c7713f07523cbf0b117e29e106b793b28e34cb194e62cd18b748c4fc27d4f1cc9104a43a89516a2fc4189129c649111620d56711262c28851c9da52a18648e628647898ac21526384ba1e2866a8a388298e6945f56516529a364a1b1612e6a9450895bc4e49888f4cc54499a7ea785c5290ee63c88852d3353c5b8c71aa3d8548a31aa59cc28b70f654450cb145c9b)
(br 152
(br 77
(k 8 31 0x2b61470a2225891421b42290f2a2564a694317e1dcae8971b22a45a4a394b27a544a68a92ba4cc3b8a717e11e8789f2c52936e254a784f8948b10d327d470d3444478912ba14d2442892d2ea664068431b71cd9b16306d574b9853ab25a4a792113c3162286d454312b48ca4e537051c449021fc879692c44f88315b14714e58a5216e5f829ca394d4ed4f058a760d351ca893f18958c4555d4a44ec53ab24e53758456cb394329a53c0da4094f11e5885b92e29e51c878bf286265b763c4a44f89b827e69ab64cc5fa525894329ea28a28204a397b29a5749995111e5c59b14727c9e8770e62dc624a31b225c698b10fe63c48a5226eb994f12a3d85845b902073534b495d2a258cac8ad4dc4dcd922a29aa3aee0d227c888c489f4ecc715b2c21dc4b8953122ce142b089fab62eeba83daa22b2c491514e9b8bf1372c65454f0a915a2049d89717e2dc4dc5493e6385c5474cd05)
(k 8 22 0x2b88f1370b795b4fc6c8b8a665143f897444a70a150c23d0f1051115dcbf047952a38564692f417a34817c694dc5a8bf12e4c8678539050de2dc9f0be27aad89717e13e87a5222a5f427eac95d53ca69450b526e888b70a71fc2229c9712fc2a21fcb8afa2245a93d28a534ae8bd1521e44554317e94823d3729e2fc990bf24643cb389929e51c53ac61230f29b87f2ee28c2229c92e0ce5b89ba8e2596211e2dc548a30a63d82469b8936245f8a72860b483))
(k 8 27 0x91414ad242564a68a30792dcb28b509ba2a6491729e0f23685a92e0d2508488692423245089912527ca904f96e5351109f0de45c3988f2961a6bb98b29e25d3f13709080206c9713745422a9b9474a49c84a8d24cc2b63684fa8e2e2565150fa4b45490222a25c565a137e61c64529222254549332725c56709728e2b5430970791b4a70b1a2a9282721f902a78ad8909922dc879390fe1a6409bf30e4cc92840a9e50c8908926e8b84b9151422d44a93929e24429d610ce14e6989f4fc45ca383589122a62d371174949f89313e2848f2c41922a29b87d12a1449e9690ee1fc5b9621e4368258324516148a99927e5c49e981242a383251528c4e51110a1a64c95511127c6c89b9425243285893935e24c209052422044f8c914261c3495217cd5)))))
(br 83
(k 4 11 0xc620c81292174244a10a1514474c917a2224c943)
(br 139
(br 132
(br 103
(k 4 8 0xb3059ab6414649472fe478c7)
(br 106
(k 7 24 0x2466c906484588588a914323d7f13b2ec4d8bf84492a2a44389b4ac5fc6cade1062c2bf9211232fc4392d2ce26d470969061fc4593b0d61dc6384b9361f4349510a91363a84b9621063390f0a92ec484a89610c25045483a9865985948517a448544a1ac21f4a08b13242c4bf08525a12a598bf0fa6cab613f2c659c95aa228a5c49692728e112a0ab6594059afad3a56484b191d24ec28a8aee4e549)
(k 8 32 0x106ad8c90ba1d49c9a31264b428c7286d152224299425248e9911222caa189b27a28210617d2eaad8c4a8265c64d672aa224c287d33a3644ecc9166a2a5617aa4891b1620a564aaae610ac88a49360772cd1d0b296296858a7a2a24f45192d126284af9472569c8595230034754309d8c31520bd144bb0bf6442ec4186d12e5dc2f4c318f5f4912e65c523272097514950bf0da4ec95b1617c8e93d136bf8b9a42186141284bb2e625662cb38752a25dcce9813224849c9731ec6c94911224c968194c325c3e85f03a922598bb864a4650ca304a9668e89b5848f09d92d16248c484919395bc8e8e523c5ba7e0bd2fc419391464749d8ad8adaca19c4d8a8ab212e8e84b962a18518f62462dd730d91652821ec548d925a51cb893b2ea2c49785356c9389197e1ac4d94323a95828d5b414c7)))
(br 102
(k 8 29 0x2b61110f222295ab60972561dd5b2cc8f08f3642c4691324741d50511d25492813b25cb12cc879632425744a8a115a5f423d59302124328444572d4a48508ad414414d90a347433c99059a765d43d83391d5cc4148e93958c24c792924cc508599b219e34858a460f6958992a42c48792b0f658c9989b28e5248e89934c1368896e9b8a28909454ecc79272e2162ac92f3021528e89b9b24ad430b310f444958aeaa2132574a88973025144488f166a49410d311e33c690889361d4a8947166ac8888ae11e928599621422466c91133e535370910d22c467a3a9485890f0ca2544b85f16a2dc4387b3025240f64993218c959231494a423cd908ea6e48d05067444c7)
(br 97
(br 106
(k 7 24 0x3d92305095248c2f43f8ee0c43094115b2929f9912221ad45095050a461ec6923c1ec9f88213326c9f8bd0f6bb823d2304b12b2f4970f6204418d91540a925c6488326cb1b020794ad270fa19227e54a3a0d20792852b23a5b89588f2ec1230f64e4592844c9712420ea9383a97a07b0ea508631364a8790a11921e4691061fc3e91d2fc1844b818939264a48908fa1065492707d1e42a51d0a926cb3)
(br 75
(k 8 23 0x3229d86528eb09450750c22049d8b308119c4cc5d1291662b89794717c20c651335dc17e99aaa3955b0a397119228e9dab643c2e9395244ec4b452cc092d5149d8671caada4a16628e9485d25e2b6918249920ec7290f2725fda314b04797e2c4489211664fc26c5d16a3955b27211e2cd2325e0bf04b2855b5f456c948cac58b9a3a1322b6649851452445450f1ca2ee9c8ad9062f6a3851d5b276a689dae629a8e8ada5eb38ac8c92425949797127251c19c589714a456d3b3ae28c564791652fe174999392eec18c19594fc5654112934c106a28ca12a9e8e50aea9a4fd1d50c5849d83b8b12864cce18bf21e52c1dc6727234c59a8a28a34c830d34952b)
(br 148
(k 8 26 0x17660caf93d146d18b12e25ec9985f32215c7b24a0771635952b2224f4d597b2e24bca38d926628a61d232be02baca51d63222364bf1474b55b12b1635157f1230b517e1e45e85715a2ecbf9471623255b102ac84183d9422b4498a323c1942842b87d2fc9e88f12228c5ec7b4fc5946c963292a185d8b50852846c89111e22d81058a864ad1d00f24897e1545e8750ce5fc9f8a31762b4648b156ca18570ca9382964fcae8d920c969510beb88244264188ee1f48316e1fc17c792be48c239670912a42f4bf0994ad6311e1324d89393d11e6544287d2b4111244329413023655b093205450b29322a4750b3a6687854a3a0bd205250792c4b3)
(k 8 22 0x852b227ea085f9622568e84190217e4ad4922208117cc91110be28659a9a2ca57cb18bf68c2cc22c811641620a264a464fca58a5b020c948d410b317a5f8968bf162284649274455b0bf06494d50c5f16643d770478fe2fc9d93359c2925988326c2045f8bb1422a4154339232c41753f24a16c7b06515f1ec4312334c1b223cb31522dc568a31623245084193623aa28b397e4aca38958b29665e54d059902514698b11922843497717eda82c4b34944fc508bd28e4ec3c8a2a820621e49108888e348548ea07b4ac189620f6bd8544b30ea21c5096a1ca505430912fc828db992ad84dafe102079222ad8bb23c5ccc908136422ca91461112a2a5a5627617d7f48d61))))
(br 142
(br 62
(k 7 19 0x4885990226c5dca90d916e2d45f8a926e9f86392915a28c4d8692665445f9251aab8834654a5a1a449ac215a2a2354b325a324b88470bb204728612c226c510b3614324489291262dc6385133c4a823ccf0fe2dc4885b2ce24c358d30f62d49392517e2663b86a9664acb1)
(k 8 29 0x15a6c88111e488b992e26e9f82cd652c434ccf0b125428c5a8bb282544568b13244dcb08d91a492859848af2614b89610b35246986131a60c5355106ca52324a8a7e12228c598b55dc5459d1792a2c089bae61712cc698414d93425642e88b10a34c835944a4b299e11e2ccb112a02f8832cc519225845a8c91a60be4b8cf1aa254770a905f244678952ca2c46909119ea3a8612e3645686912a2a52b25a1b22cc23d4915211e678d316a12264826e51922bf8489371ac33c598bb16e1946a8ee1224dd2b0771a49293f4ec1b2598364b19224ec8f0f6162449b509217707c650b34a43646932668c678a913708723c9393b5fc5dcc91aa4ad3303495228c4a8c72e221c6a9511022d44486a9414fc24cb10cf4b426e34ace27e998b71492fc2145488919e2449700d8932a4b30b292e2cc7714b2c65252b13b18b4dc498b330220ca48856149b))
(br 147
(k 8 37 0x286339232c64fc0ce214b515a16c878b70360b52043111248c6c87517a1062b82d444a5e9f8794a456d0505f5dc204b12cc5085994622c2cd450b51345152b0b325622cbb0bb28a24cbb8b10ae4fd7f08105d55b0a61e48924622d430be2dc9f9770f6438b1841923284829ad2ee4b490911116256a093f31c12f2cc3b88717648859a864a8ad9aa06a94d17c3f8953021dd432ce4ac3555b1230ec284930d51f4998490ad4bc2449f8c70aa4b47b1662c4bf0428519430a14cc595634bc5244cd6544458c8328e94856d636644a5830499672e22cc519392aa33cd7aca51c15241b3635e998f62b621e94ac228abb90512d27e152a2992143524444815045942652927e5057f14d14556d2b07919250cb10450f65f86493315b50c9f8a29666a8888b51062441d92a2c228640867a82132958a19aa2b68291131c9b0c72825dc648285051623245f8a326d25)
(k 8 22 0x1f44449695116e2845a8d2266b285049731c4cd051614fc23d2b09353412e5494b30a264a692b3540d2448aa15a69882843d412aac093932a2b42a9660c927e2cc9094d082ca87d28e0814dd0f25a4e4aa8ada560be2d4a0ac22b64adbd12a2562b634a4a58834859a8212e2c4ad065133504c9292254325252722b62cd2b0b150c2b4958b334c2a44b8d32661a6598b70da4fcd504ca82354c75140f2a084092e4146993f0c7224888449651d42cd850b3534bd8b55641dc5343112e162568050cf2dc95867a720f20c4b315b4fc23c979451624484c96a16e15a878d320a284548b52564fc6911125491))))))
(br 161
(k 2 2 0x5e8c3)
(br 132
(k 7 30 0x28cc707314634c6182544ad5b0c627cc71a630c8f24e5dc4c57b4ec9284497312e3548314917c49ca792b29213b0fa6a92e2dc9296615b545671920bba76478c725e20d1d15b1b227c5b92510652450891192b089793602f54934660d4f4eca5a8e12a2fa2444d8a156cb592d24a5243195527a5fc4394f2c252c4797e33d0f04ac378d356c9685f1925dc6791d24a4f4ae94743ca78bf26257d452b24fc82923)
(br 135
(br 157
(br 149
(k 7 26 0x4d92a15133e6ed632ea5ac9694f29a0eed18bb066966c1a6e13426ea89712725551512715b26c59a8a0f21664d92e07305b8e69bab62542b92f0a628c178a28fe69c545bf0b160c5dae612e2b63991e2c6988d516316326c938571462c621895176638518cd1522dc9886b1361fc18d8317625c4f90e13645456c939225143e8572a21664f92f12e0fe49ca78e6252444cd176a4834e27c9b29a2ed3734c61c98894a2a49cc3)
(br 89
(k 7 25 0x2a8a90f234c4b95f2aa544dd9310a904ca6e282548b168496894881162c382392a3423643f9331cc5ccd313725c4dc8f3764e49b0a6a6e2c4cd0a4aee26ec3a9e63c12a2a54f5c42be938939312524b4a6ac24dcc3ab6122334a79311624b44a96e30e1364c8d91522c45cc7337617cad88f1f4475451aa162354c29632f661c4994525249cc3)
(k 8 27 0xa302f9020ee4794714119433d2f14131c4a42c45f2d41dcb756c28e589a627d7126c6684489784486913333ca8a523245449794d444478d31414544f9362f54919326634c94a3a2926182f9aa18e2a423c2f66cc3c94b23d3134e2dca498718ea786d112454d1869b1e162c292a09993122a4bcc2ab65bcbd9362f48e8d5186b98508ad5141224d862d6f17a2f65d8d525a614a296129a61ca38b0b8628cd30c61362a29886d01625ce99261a61d8a39516ec358a483c8d347433d4b149334624c89615349892d09b2fa2ecdf8d517a445515cc2e6a893116e2ecc292917a35433569454136a38a0aa2524a59451494745a4431116fc51ca499a5bd630b589b24d2730656d37)))
(br 142
(k 8 20 0x1310d908f51c8896529e614a28519a6335370d55449682ccbf0d23543c88708f2a24b46a95519a1e4448874c4950bf1372cca904f17a9284c53712a4949b12d0954c5931712226785f9712e61661e45f9225243282fcad3642c6488de1512ccc312918e354889370619666c87d25c1225e8951631f44090611e12e5f89b9664cc349521062a48705991e21cb094518e2544494733426eb19413265dcde973222152b294d12e12e2455108611e588d5a8e4cc9b13733d4b15126658cc9)
(br 136
(k 8 28 0x1395dcd356c5ed630fa4a4b99a70adace25222c9b5acaf8b1b1e0aa2ec5f8a911610213eb18ce10258813c911f45ea9611e4384d89f1a6b88bbb0a2821a64da5635458d2f17717e2b815448ace5ec4c8511aa5c4438bf12610c5e8a917519c5987d2724b84ad5b4b45c4cb9372ee5b8a596f31c09b2aa51ab65044098314b112504b095f29e99894906183535652d222c4dc5c54f28255456d2b1aa31d6313708312644b0e13667820c408ce4a49c95b25e554a79451623543796625619e5ac9493696a4e0ce2c24888b28a1452246918e28cc9855524524c39773065e49399112b3645449527a1612cc5f94f11e998535494a44c4b596324ebf894899a9e2f82a591346296a4a8a6189789ba5614d12a29aadac623d4b0d34e4998599375044dd4f09931c264958aa5242c4cf0b326e2c4cc98724e53cc2a8a28a264218c711e28c9994f1b228419cb125ccd)
(br 153
(k 7 25 0x1491372cc6794b048a5e2146c9992c25ac9bab62965081b24d9b92c2a08a093e57c56cb14c45246c99a15b58d4f0d6acea28988bd34ca892d4a4bb89497f30c4a498a8e22a5dc58a4a25215b16294a2a33c369471a65449697330a1ac4792b12e53cbb9921866a895)
(k 8 30 0x9b1522043a8bd4bd8116619e58a5226e4f94d19a9880a10992f45b98f2e2ad9472c69892b535731732144dc7d03a96616609ba5e9492b4c463ac660cb988136417a9baee13e4386253129aa782f53151458c12b2f44788118e2c45f85e966122498d34c492a5205f44f94d58c408d34a4c88954c4598b126cc199d50425e58c995249696515b04d85944988aa8e28ccf936978bf3065855b29e15c52467a82136bf860d654dc26e33c9b27c56ccd042ab64384d8cf4b5290b2ae2584a28bf2fe4549289518e63ca09621222ce97947116514bb8c72824b4bd2569385f82c48926c968872824acc909335416624e25cd93224952931e5549c93d04ba964e4bfaca05120d45191326284929775048a92d059a52455490b3a522f97328e254c3)))))
(k 7 27 0x27c914dc285270652d42e8938d216a9989b90212247a224ac26c8709991e2225a4319632ca53cad9252724f4ae888ac251ca49410cf4c4afa6e25a9588ea5e214204a108f2f4a909b1664bc9913713f246489770d62462f89b8e64bca28a117656cc91231111cc458bb1462b44286f16a1e45494725e4ccc3)))))))
(br 146
(br 108
(br 129
(k 7 24 0x9195327a204a7a6e60ca591721623cb09550a12fc9d864936163624be8c70ee20c8b95f1024dd0f12326269c58c9b0c629cca98321645c3794f276554cd13118426ca89592c22a44a58119a27c41866a862525385298e1922a219a9189727c879394dd0506690254430cc917e20ac0aca17e3246389d26e4ec5193114e38827e8295518e43d5114553c5482897e17e988a8a461851d043c9d2fc5688110650c9d93713129c30889192584bd)
(br 133
(br 95
(k 6 18 0x16926223c5684793623a4484480a261a625e89894922e5dc38a3a324568a12742a47b0bd10e4a45689548c13a5149195d2ee1c42488f47553123136638388ad23a3e824cbd20a47499a4e45442461)
(k 8 24 0xc90a514f4c45650518e45c8f0c72624492719a47430c1864e89723c4495316947430d610c31cc6394525e45c669275042b2b0850a0abb82822a4448612948e8adac25148f604334618d61ec20a509bd18e574a38b08144a1a52a09771126b44a95d177524474938c32126f4505294146458353c60c505056045dd931816844e4a0866a9e23c4e8aeac61a4ac882986186a489499225e3a85054b514142b088718e2544489d2aa5b43da12ad89486cc978c712e24d2943c8ea6212f25c32456d412c2529314b49b052ac6286a795d2922dcab8750732c626c3aab612ed89550a08c3584c902950f58c4eb0222ed085291749c5146197a2523250923a958958c94544ac425610a38b4a9e95a82282438a1a72186b197712b474ac9310be5ed23))
(br 139
(k 8 26 0xa5504b30de1d48e86691e2a28284bafa28a9685dd3760452452a1e0821d4c908289d504958d213a5b8bb03b976508a2a4e11d23cc714111d2948711d1c42946489ba0a3e82825649da4e414cd97718e324a51774dc389513124a5610a0a8652cad9231425f8948949422f48e8a5276204246585632ae57cb398311e604b68508c969cb289199a6bc9d92722a4752b048d634acadb1619214448d2b316388a08a099248d430c94145844788109714a49c4194228c9dafa09d166b092b5ccc3)
(k 8 32 0xee424b082f52329ea985e99260c2748712b31c4785489597512623c9995d144978672920a26693d15a18620895a2a16ead85ba6231c14a988ee26284825cc30c32cc710c3324294499422b6438c0961262504ad8a09925248a97e94854c54d292fc668a510231d4717d0b494225e988bf10a274388810a52cd292721f4a88c94dc12f12e594a994a28e6185994f0793340f234a62a084cd311bc4c4ad8ea102a8849875102508508b72fd290a992f2569497d186214a48950c22245f8b3424424c92ee4d83255b49c29615152d6730ea097917751c5e52725e2a62cc9795d4dc5f5332e62525a463941604544a7a468e8ad82caa48b495b54cbaa82a795d25a64456c8eb024e4848ad8a096693973093a825f8ad94b1c430ca98a5aeea8819a4094156d471934cc56c618bf284584a890948c252166a099a254d08ada4e1c43e9514dd05))))
(br 100
(br 129
(k 8 30 0x5149b2ba5c42f86b0de1d44588515a2a49c871162284bf0298ad9365442c4ad12f17c13a5f8d69485909b524b988b9426186184a4c325c5704749b2fc8305123a13a528b513e2c47d09d1672c44d97323a3b8525510ee23a52a9e14a13a3b894a3a22c338ad94f26c56c5892e0624185c4a51641c4bd1cc0a14a5450e22c4b8a8613f26c8a95b1121869484d8d21363e8930e633c4f90212904b9022a43e9628e961142538b084d90528645c6792322a4087111728429d710a71f42c4a515b1cd3b029ca58cf14a9da9e2665f8672be50c858830ae45d2115b09b59426d052c21ac8b88317e1ec9f97913a4cca8858a464a537)
(br 133
(k 8 33 0x24c04acbd624412ae45c948479a627d410935649c8492ba20c3a8498e64b4a50b149cb282254123a594d695916249c478c211d294a39652fa57ca999120a1e449d9d25e2f54902954917a1d449ac22884eae217e4289484d8e61a4428a913a508288d32924b49795b14225c71067a4e2b4999732ee644a08a122a224589292864088a8a109b0e253cb088f15222c698699990b620c4f8a91264b88a93a28a50aae17c5648eaca10a5f8bb84ba8aa48478ab8a92929489d2945c4a4851246969862c230c5dd1d162145584a511d5cc56482a5a3e84491519e15c5e97f14a4ac969732862fc0f44b91e9081444d9b10ea214499912a4b4831183142528b88e6152294a799910a679a10a90beae2969910f62944b8a11265882fcb399119e5488a1522941a4a117124658847aee10ad085899eae848c8f07b29c2184794a0d2288591066449489309d25c1cc478ea1e46797110a5e8a38a594f19e4f48f48509)
(br 83
(k 1 0 0x0)
(br 144
(k 2 3 0x1374ed5b)
(br 139
(k 7 22 0x55cac8a325a2f444ab609b09b2945aab64554909333c52482a7648c2829d84b54122aa28504a291556d7d24e9582b6a0861a2a33cbc9b12ba4fc56d710e2be991162a18a394327e5f46793b14345495a7212312f525452ba5cc5e959286a888a8585452953709f94b5442f5374744bc28aa1891a5652c52cb697d1575144dab62e25445a9912faac8aface6182562fd4512659c4b8b50f21c42d4550fa4f43f8a330cc795921c5e867a3a4dd29)
(k 8 24 0x2852905094a24c5d8b8a5a15756ca908f2f423c94a8e14258453d51414545770631362ec9789710e59c5f4244bc891392528e854d1d5244ac94847a3a4bcb2949504162848932924cc6b0574a555c4ac972824749786728e618528b8a8a10e4284998622c5682893a1865485093625a0e88492e151425730772a28e884951114142504a52fa144275090e25e84ad231865c48291d5845045751d22410e6191d252a497e13930c26c972044cc2a45e95125a2849595b295370c32821024d8a2a924dd1509b961294a494b28a2c42b88123a25e4494125693827494941292292a293615c388810d648ccf))))))
(br 132
(br 157
(k 1 0 0x0)
(br 133
(br 88
(k 7 20 0x61a8a14a6389b1261bca185c52313e2a43e963136294ad94309753c8f09711624ca109729c9e86197d14a26cc18932fc12d514bd286a582f54534c25c25c5fab62a42894309714e285230bd474338ab93e24c528cf0bd4c5290bf2a612e9194f25234d59)
(br 142
(k 3 4 0xa928e52561)
(k 8 30 0xa914a5e80c5610bd54c28e27ca596923caa92d144a18a18b617e208a709a2a62249b04e97a3b8a992603d5f5450921cd3110a152ab882ab211e3a84794325a4ad2115b03094a0d25e8cf0825c43a8308e6b09432aa5a5651050c210e484828bb0be1268797a242ac86f31c23c54c23c894143c84d0ee1d43985f98e4ac538851c433c63d314a41ca348a529e43c2f4bf05d26225c4d0a312e4c475286176a989585d97e2ca50d2314b28a4e49e98f0ee878b714f25634c498a5ad243cc0aae9485f8948bf0a621ca524e11e2f8cd31c11e8792d12931c9b1231230b71459b12b5944a50f2aa21e4985ea5a39855c9b24611ea18b724e2c2a38d0b3a136638a394f28649cbf14329ec38a98c73064a84b8a31862f45d89524631c7341462423c5fa0a084a18a51052ca638e55dc0a715326c61ab6828bf12b48c164550c31cc1657707310eb4826d2b0b2414498d21124b4919762c24a8e5274a1)))
(k 8 26 0x2845b4ab8d33065949e8bb16ea792b0a5a5658858a5e2a2a2819b68461aba2744299135a2dd5705092f28e4f4be9055749c8590b11264b9ad6042c459497942644a90a154457457d4f4c42b654d575c42c4cf4a42844a53119e08f2c466c588cf11234a461425282852b59c48cc31514bcbd1232d28e84b495a465749397f2d259cab94930617abe851d7d246594b8863962ad93d14554407348cbd08a2ae389ad12325ccc8a7aca3426046d0a397a17a91a620732f5710b1256548b1986948575231264b454898a9e49ca39672925c4a2ac213a25e5fc55d2b4a42ae94a8a5dc938bda8e5cc51d67292a5857523126524b0929474bf15326249c5189b12a554be897894a962548e86782897aa285ea7223aaa93d2c41dd610771c42944791d24c475491314142a65e93a25e9684b95259a1e29c9f943)))
(br 88
(br 144
(k 6 20 0x4ec5e92d22a9b8c729e4cc3995312d14a8192b1da066a2e9b94219a85840c9b27251ca09171da4cc5392b216698595372563b48b8fa2169388590322e5f8479390e64ec599430bf45c768d325e504c3)
(br 152
(k 8 24 0xd304ba9e2522e28e97e4e4a38e51a62cca1a461529f8699362064a4a28a14bc48ccd09f8d32b68196a504af95525a1632849687316a1424a4499362528184092333424681a3a17e5e8539a68585291d4dc0a29b94326655c9f9732fa254ac82916a4e4af94117a51d150bf49c1a41025c49190355ca38b8879334618b504b8bf186368a3a6e1024988f2846b5514a45c4a0af25cc8e82aea7ae25442cca324e5a49baba2ba9c8b892a2aeaf89b89b33c40ca904797e5e8b88c34b50f)
(br 135
(k 7 28 0xd68d32ba47426c4788916e204458670be2d25f9af1461e44985fa3a2a4a516a2ba428b48fa11d14245c97b2e2d4d49612a24e49e9671372fc998b48a953d6509330c40cba92b0aa3345a55125c2b66688f12e45c5489318647481b2620633431c818d314627ca50cd1ac548770be9183c8bf26e30c58d2b45448ca38933264745083ca2a5e85289b12e6781fc428931e48e95117e30c5e8668bd25c26cd30bf294b3)
(k 8 24 0x5f8c090b2ca95ab627a9f8cf1575a45488597a186a3855cc31022a43987d17a2d4750490e62cc679692ca34c9b26612e45c5a5571522f4a894716659450d3f2669c8aba2a19a12c294508971572ca9588b96e618cba7e2161b8b28cd28a2f8ab8c353c2f47311714a8a85ea8e1f5230ad2ca3384b8a1a461266993e2d24fd1d27603485688f1e49796712e564549865f8590fa62c5a93b14e50c50cc88812e25e4b696132619eb3a3a2d2284918a93342849f40c049335032ae604be9412d21f42c9c125e2d45491515d2464f92b0ea2fca38bd29e47537))))
(br 97
(k 8 27 0x47a0a4bc2ae8794710f47448c832e64ec9789485fa6225d690aba4695855d232564c53914764c59d3f2ee0574a55b12950c4a4b325a5492704188797e262b184b94a2624d89492359420d5914347412e98a9214f4a53928e49ca90ee1cc51c8f2ee8581031c45e89312e334a282b94250d290cd6bc4a5932922525153f0ada524d95515b10a5992d20a5497723a23d171495440690bd2940ae5f9532c24f4c5a466bca196d12321e56c3d92f53c15d0509b64c55d1d2922b6598ab90b2b654c43d814c42b62d4b699d19a4e4a591d2928ba7e4ed292a41687311ea0915)
(br 138
(k 1 0 0x0)
(br 144
(k 7 24 0x9d90315b26219a42c40ca792e28e338528ee19a5a8bb0bb2fc59aa619a43898856d3142cc713909b2b53b27e1590a94ed3717e8ba0a2169792b063a1615a26e4e53b16620c5fa2ea08548a98ada765446796527e51c43851cc742d052563a89791714f42cbd14f1532fc50d171664ac9b95949c21c4d88909b23c26c5a90224e3987d2b210549c6993f2665c49d8a9294958b311714a9bac213745ced)
(k 8 24 0x17e29609b21c4b97142c26d3317a51c5d837849aae27c9b90b30228c5e826c67ac64cd4b13740c2948198e2cd0f09b15326e584978bf16a2e287a063e8c490b10e51c97aea2c69fa624ac4285fa2e05f8b1a9eb489b52cc994328e4cc2fc9f881a96206a49410bd15753d0f28e9884490a4bc959171660ad40cb094725e45c5990f33c0b343d4f21651c9993119e4fc8191710550c930498cf0a56050f25626c8ba6e8e8a58c729e5042c9612ca918b08878b315a27c448cf11611640d23204289810ce5242b53107929448c50aea3b42ae81898a6e5745994727226651c5189f296878cf131112b48690a720691a0a14a2069892b47440c2849ba0a9f8b892b2468b8a19490791da5083499e2929892313922c272b1a2e2968e8b1aea22e9f9450a211e20c9e9531665846393724643c98aaea099a23a2624f4a79414153b))))))))
(br 132
(k 8 28 0x14e5043d94f10607325d5316e2a4448794ac8e94728652cbb86994a2ccb480b75253b2a25acb1aee6dccb98710e59c16e96a8a45cab84ba7a27aa394b15b16e2a45d89f4ad0f1114fc256474a08e645d2f08ba5a1e4449412ee4fc599694845948787b2824fccb91d0ce22527093aa62249f9311525aca594324258449d3b14345d0512b17745c9791d2fc6149788897e5c4a88912da50451c619a61224453d0ad91214aa5a1e0a953cb312f28e49d3b052d692e2a78872765049c887ab62a45092e2e250d3f0b89412da9395d17e4f4a38a391217a6995f12e4ed3115d32629eb49af3425acb898558447850a2e0a3b0261c092c094a2dc5058f22e514a105b94244869a7614aab9930c32a655c51a1e12e1fcc291d0fa2dc5d98318620cbf10a2a24f5110c32a655cc38f62b6548888c34fd2b4a4484b1)
(br 136
(k 8 25 0x4b8b527241428a354914dc5f8a129a52c21d2909156c5549196d2b634ca595129a4a52b123584474958b711256494a760938d315c48d29163204910891f448c8b25a5a53113b04e4d32453113e23a958bf24e534509621120fa8e8409668793d05c5310be1444589b96e2cc114690b24749117a5a46511d25221cb495921e2a48f04c4bb0a12dc5992210c474850fa1662c969161256948e610e43d4912729e24e9585d93e0834b4339522625f89596e2d424694891952414698bf27e19c8e90f272218298a116e2f8948a921e9e85aab229a5b49495928a4e48e87d17e4144f93b21ea488796611e53cb130c24449d2b13153c4c53b2de1dc3497317e5249e83321e2c44488f26452517)
(k 7 22 0xa3a764a4828aba3a149285270cd1cc4148f0b130d21127504b188ea5e17e9c92b2aa4f4a994521e23a22c9193f25a1e4438969332965d49fac230c5f89394229e25a919212ea1f419c4090e4bc9589719a1668b859a3a2469f8a98459865f849d0514645c30d0f17e3c81e50f23d290599234a48b89713749cd50a5a1e48c43d612422fc27c972942d4b12a42762ae6695532a2fd1d1861946a8910e621ca295925a264a49272522f531))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 110 ≤ p := hlo
  have h2 : p ≤ 110 := hhi
  have hp : p = 109 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 111) (hq (112, 0) (by decide)))) (redAt (p := 104) (hq (105, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 111) (hq (112, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 111) (hq (112, 0) (by decide)))) (redAt (p := 98) (hq (99, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1.result
