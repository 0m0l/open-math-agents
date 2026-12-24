import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1`: the innermost unequal reflection pair
is p = 103, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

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
theorem closed102 : ClosedState 103 238 ((Nat.lor (Nat.shiftLeft 1 102) (Nat.shiftLeft 1 136)), (Nat.shiftLeft 1 135)) :=
(br 116
(br 108
(k 8 20 0x48c53d17095504cb0d629e32c9195f4dc2468b8c88c34dca09665589182e42e4314618a91acab14a658ad0770148fe13a3b8ad07f1acab2b624cb345c9593e26c1334dc4fa462cc2ac659432622cd4120c2ae2f8ad2d428a63a4e0659561569b8b313622e9393e1529892b23c2ac9395f2b648c49ccb32e2d4688504cb2969e8830cb26c56d3115f07f52d43256246246a089f11e49cc712b2660574c432c2f8d114567cac92b1069f8a08cb48cab041aca27ca98c32821dd3d11e1ab494459870b2a4a10e515412ac688c32cc4f48d1411451a2504a99564ec23c6891a27c15a55a7ea6827c8f04fd2527a478da2e2918d113f2c65689e923156658478929a25296a9b96e0b532c23d3f2ae156a59630a618a5291e2e456846858cab196628b915a3ba6e49c9d93314620c8d83b84fca093d2a23593e29a3e85f09913a27c9399620d2b13d21c23ceb11750cdd)
(br 138
(br 115
(k 9 19 0x45c9b0a4a364fd3128e29631d25246046a9254a661dc90815663863a362ac54ace628a4a7e4943f83d8bda7eada6613f2d49193e24a9084e89b18a9e839a928d8558fe5441fd3f12115224c4947f2bc1ec4094612653c9f93e2ae46c24aa7a9662cbf93331d172fc152a48bd94b22e63a4e099a7ead90618729e54c4e94518e56c9895227c29e5cc9892512a484a8b4a5ed3f05cc5da9e9f863a4a0c72a42a44c96a18e5da9214912a5a8a91492ed2149c0bf18e99856d3324c4e93f2425489f59c2fc2acc713326253cad952156628c304598a49c549332d51732c7182ad6d27a8b95b29e2fd331762be4ccb2a4248c4f5250bb16e152485514fc4f51b0b5a7e938a78c324e4f492892aa64cd4505da7ea3845d5324e98a3e0c72d461c38d4b14256caf07f18e619570c320c31ccb0af13a11ea884955116a30cc723e5b8a7856b029f89f91b26c9984a8a58b523c3b82ad4b2fa57883136106ab84eaa629631c4e92e4fc23ca9a660c75244cd3146c71abe15211e5a89b0a913a26ccb0ab1d46489495a13a13a1d44598e5b8c30c71794fc484af91f2b6cc95713615623c9708f13e2b29f89b4a40a263b16152998fe38d7b0b715116e20c928999162d49f84848f2bc2845a8d663845cc746c4944593a38d270991951521c44cb4a13e2889983f89f52422cc3038a925791a27ebe84fcc315e0fe548ad5fc0911ac4d8cb93ea48af2d44fc578e316ead8548c713a2665584596e27ccb3152b)
(br 139
(br 105
(k 5 7 0x4389717d2b062c6f5bccb0932865784d89f1fc61cb89430fe204bf)
(br 145
(k 9 19 0x13d04b8a4a4e29e5193e9484f44f95b256be925274c58312939632a252c9f89ea9e4fa3612716c3385592e22c3f91e09324e4b93f29e28e4f51b10e23c5197211e27e5591f15f296a792b27e9491f234228252a1aca4f57d16d66c2fe47cbe9361a44cd3d18b2b589099a3e09547c9b0ad94652c93a9e296b28b28974ad6f02346b23e4cc8b06928c4b8a788f116499722562744b83f9292cc2751f11e14649cb527cb72ee12e252a584a54b2f69f8494aca524e85f4970f652d6d0ab152204b926611f2ce999291662e4a7b1628e18aa492d13d13ea7899ab60f627d5946c7097e0a4a7e5dc9708d12e998e113f53c27c3384a84b89f916a4a52274b7a4e13e5f99624a3165952b2da6249e88d84ba56bb8c58872ee25cb6ae62ee08f4ad4b0cca96b6827d4f46c1ec53cb6aca2925b5ad05727cab2fc0f624c508fe6cc4f83d8a6a18c581eca5a4aa78a3a7a4aca1843b0e29e5bd3f16d4cccb1c228611a13e65a9e938ac8a1b16126468e1049ae62b52733607f0930dc8d53c67cc58a3a9eb28b993f14724a4f54f1bd4ac625271c22b966638e3)
(br 150
(k 9 23 0xe20c754c2de2c8c2b662963f96b17d4f1730b746c578be0fe618c096655c810b35440811662faa6362cd9771642f6c09511c55b1511852da2f82dca9a9e388adab2bf825c3d8712fc508b31c226a7a0638a6c295b252274559966b4729351522542c6a78a324e3162fc4cccb13326c598a3b3255c4cd3d2ac32caf832cb5b1670c196a3b4e55c316bd95f33261c9396b14755d592fa4f457d3f5cc2fd3331c156b28bf17f4f4b693346c56c12a63a9e28e38411a4a8a3156a788dab613e5796630c5cc2f61ad330a946c72ab613ada8ac8c2aca5b4ceafe0e11c5892fc152c497329e09d4cc9b1c249c23d6d0bf12753d6927a658468bf2fa1c156d3d13d32cc554d310810ab97e1d862986332135310812cc1fc2cd5b0bf16e2d25655b204ea8adb5a2ee498af95b16f49d350692b61c25dc9892726628c7f6145f1972d6166479312a40bf98731d6f23cad87704526c6b4bf0932cc2fc2fc4b9660fe3025f8604bf2ccc70ab09d1526391e35831c7f15e1f43b8752b6314510bf156302adb463884b8a993e24e27c54c8d05191a5596e0fe25c23cab30c0c8a9e5fc4d13527c6155f0b76046b15e2b24c4af89f29a52c2b2afa9e4798e4a8ac8a3a9e314a98bfa6611e53d6f0a791ea5854c8f2960b6a7a4e11a578b785494f52c9984c8a914263895274cb4ac58c2ac394c315e11e3fade25652c1fc314ba91e28c4589f1cab796e11e2d22ac62986408628af0b292a5b93a2cc5f853c4eae61ac6289529a28e07f08d2059952ca697e2ac938b7a7e57c53d6b14f14f52ca68afa7a29e628ab62c3944c8c513a1322c84989d2a4cb05f849a9ea593f2cc5bc2bea3a9e2b25352709912a08f564c89522054b1594f52b31c234409591b10658b22cc28cb7664535690a58b611e2fc234b331cad9523124893a18a4a851d596b4c2aa6928e3)
(k 10 23 0x26c2a65795609abe82a946146bd88f0931560e295949242639250ab2b6524909251c29f8518c72e4152b29212ee4f45aa6602a4af4c55316553c5c470a7e51cac898a9229238495a6a8d97e09f2a64d94f15e58c9398b1532d4348c72dcb78e357c2b632c63c2bcc50652dc5f5530c367cafa561861964fae616e66c2a2cd8d6a496b1514a49f94327a256929bf31c5788f17327a4d44f86b32c31c27cb315e23c65986a7829e9a96932c5691b24224a67ca38a7a925993316b50d6d08f14f50c5792504b9665bac655819729e4f88b2361e4528d618e22c4f8be9589715e17718624e30cb71c2959632ce4f42dc1165b986a791e0f215e1165588f31c708a514f27a4995304ac9488f5244a92632e53c958fe4f41fd2512b5f449cb92a64f8b985cca9a923a93d25c2e64f86195e1945693d11e6296609723c5cc23d4f31c194af27a6596a081152394a4a8618ec48c32fa62ca994718b4cc8d83d8adaca27c1fcc32a695823d2b24aaf850d491ca5c53f12926a13505b68462a521c41b0bd892946dd88f0e2cc89486a1465b82a5251964e831d492b256d8b129196be894894ab64fc65865a862529295614627424cc72e44acaf99727e8da9e19615e9a973286564ad94f2fa534a894724ab685989f2e230c274ba8af2ac5ccc7051a6a62c4fcc713aa78b892154c2e4a98772662da6392b5dc5b51b4f47097ea580e65f8948b90a31431ccc71161a495aee2da598ab16e0735b4708a1a4ec485f8e154c149256479432b62cc1229a94d04616c3b92a2ac4b8fe15a23c4b8770e14ac5f047a9e50cad8a11665783f8b324a5f986a593115108f08f15e28453cb317e6391a2da17e9295b12a11e4ac5f98e24e59aa603993a5b9430b326cab02f84798e49449426ade08b1ca6392a3f95330c71ad20ee2e45985c8ad17e0fe5989592629e4798e17231cb71561314fc4c54326624a90951034ae6938c5a7a17e2e5776242cc53c23d7b1722d453cab1c25b84e95e11e2cc358a79462fc5598ea98e357cc9))))
(br 143
(k 8 21 0x4c8a955c5dc4d93e26a13e9593b46c11ebb898aae26a26d67161485332fc2748d9caaf88b12a38c658c3013558c95143356a98a7aee11e7296e11e46ad21451561a44849293128a4a823d212a653c5da922a62ae15cb79533564aa6a12a468e52dd5f0ad0e52ec9f92b2bcb9816eb48e51fc5d91b2e6618e303791b3943b94527a2649293327e4ac9097e648658ba96330e5ad6115a2665589b13355c065156658ad0a316a4f96e306418b519268c3a89d09d494b71464785b97613b4cc2d4bb0fe16a2a48b102439470b715a13e3f8bb25d3f0a329e5245a8711491cc418b934627692a7e32e0cb4fd772ae13c4fc9723a9989f13328c5244ccab59ca91572ecbf022cb71469f85245c9a34fcbf4ac0c29962ad3f16122c5189996a68c1fd25023d3f2a54f1361572dea7a565b84d9764a8929ca38d23)
(br 147
(k 9 20 0x54c24c9face0b72b4584b317232d4304fa921ac5488f53cb9846c6195e1fd2b0b949427c5853f16a5cc729350af166166584618b516116e146b791e13a0f25b8c354c8d06191a8da5608f0ea2752b2e64b825c810830e527e408992dc4fd2b125274274ab87f27e6c4176b4aa6578b550c71a5a0bb85c8a7ade459534ac26c4aa86394b70bb2566186181fcc317254cb712e5ac5a9252cc14f24c3f96648448459a860fe9589d2bc719920bb1352ae9695e4ac5a8c32840932bc27c8f4ac2a4cb1ca69827ca1859c9f1369f8a484ea9e548e52dc50cd30b70de598e348c32c598ad28a5a465a421b45497b09359d4311e3064ccd594732e27e3a8930ad2bd2b2362e62d654c5684c8931863ba8623c24cb3015e65aa630d4353c71935057a4a0fe2bc5093203f91a2cd2511649823d252dc25423449922264508358e211a548478cb1d423c5dc4d27e3f96a24a11e4184d30d2b4b432c5794f08f4ac23d1b1794fc234b352453c5bc1942de4c8b50fe41ad611aa794950c32c8f14f4cc35aa48b52424fcb31c6918659250afaa6a7a6228620c4ac9f84ac6589352c312365a9252be1dc98829a92a562ec56840af222c14c45a864d43783f8951262e69a96a30d2d0958cb2d49892559c2d4928c32cc7192e24a2d6458c30b90b71fc1ec3f8c32b483096b5a30ca595323c5bc22c3d8a30b52dc57cb94ac998ea0fe256b78b90a266c23cc3286a78458af0c34b44b5532cc1354b4b32ec11a5982348f16695823d2b5bc2d4af05a491b5a46a9e498e3324c7)
(br 99
(k 10 27 0x2d611a9285b87094528613a4b53316746c24d3b2fc24a524c3a4630ea1933236af89988d96a3487087097e17e525590bf2be989455945949e9432565ac8db3e13b13325650cb2a465cc4c96916a5fb5a14b33e494bf54d47186133046a4a2765a8a4a66c492b07096d6cca49432be63c9199f28ab28c351c7f14726646c7194325612d13152c50d252e6167524b098b27a4aca194548c4b4b512b61d472be5e47097ebb81434cc9e9354b42a295a9619f5a461a76a398f147051495a8e5f8e333e50d4b3365f4c3ace2964ac9d8e357c5251b2bc4eca193e0b38c94c4a19611452c2b49732924f42d65a4a89534b4ac861a963852b14b2568d89d8a4a36afa8ebf811e2f630c70b16186bfa56615472ce474b694529a5849a94927a25aa1830a9696d24a52d470bf4cca48e327a9d895abe04ad5915959d251c25b5471214f4b0945072a4a61ccb8b550c50c9e8bb8e5494cb9325ac4593348d6f048cb99060b296f09530c4d2a2186a487732e5acaf8fe4a52b0524b557cb3095a5a57c8d94b2bc4f49593b11a2ac3849a9310c9524385532769997ea389f55c05fad2514a893d2524c49a9253245a8524c91864946588d2ac2863849a992d784e8e526ac891b13317e62c4ad1b57c2a69a8a1af646c4d4a684c865aa6b495f2b216a32c1356f15a1564a95f18526425531054b0e57c5aa4a2be8daca33261454895236bba5626a618e54b4b98a88c8aca11e1974accb1650b32d437b5a2ed870b514359462ace2cadf81ccb694361c2f8bf1462ed770cba9299811e46a928da46a3837a96a780c08d6e5a9e2b5652a65ac32d6111e5d49d95910602557f54ccb0e12fc585431652f6a7975091322aca622ca54d254cc9ea5a0b38e11569997e4b4cf8a185f93a1063f95e5255f1665f4a58132cd8e11592623843588b5dc5b89f0a14755f0e107f5dcc918653c53c5a82984fa9e3f8cb94f5bc3245b8d62de6acdf98712e4585a85b99220cbb98617e989471654947085254f4754b0494264951fc4faca584264255770b59064f8419862ca9295214f24ab295965c2b427ccb06b0fe2626492a0ea4096e0cb1862647f14d4942b8598d61cb12e5492a1435944cb2e2c212a0ca54aca5b85a8ea4f48d09924a2d42645a9250ea4a93b57c708bf96126223abc9751994f44f48d0cc92a2a465a9a29a9298a96a561314b47094529e262384a2abeb98314bf16a5244c4a493515a6493d29e2ec53cc388327629e3844f8cb93a358338a96fc29e988e12ec61d8312b51c61a968d82ce4ad8728660413e959432c23847f0525af276c3a8a292bb8bb2d49e81766592b08f1fc9904cb3e2cca48de10e1fc8b0e11960be95973006a86594b989f514b396a2de9dad62765dc5bd430a1aeeaf862ace28ac09651c29285b865a7a4953305715a5244ec659bf1fc1fd2513b1965b8b98b75bc9985f82b94227c17e2e551324598ab2ec0fe5cc9923a12a408ad50c26413e2697e13e5588d0d22e646cb309f11a6598a3854f48d3f)
(k 8 26 0xa59492fc6498638cb39732be26425a12a55a6252c508c9252a78468da17f2fc968bb93b56c458e348c495430af9231c20478cb30ca5956274af8b513b4947f4ac29aa7925142518b92a651423a2c2a48c513a32c5ca9e15ca383f88d2ce5945c89d4944b9a348c4b448c4b49d2ac1d5450ee3142762c265a5a196a289dabe0ae508af8ee3f84c48ea5a57c3849b1864b8b9096a62262ad839a4a66cafaa617710c3145528d332a4384bb0a929e4f53514f24a61c16abc92557c968cba4615753c4b9764f8a584d07318a2920ea9589a0e64b85252321ca90a927457c771762851b0292ab8de1465ba4651c4b92b03fa563848d89705da464f96a20c4a448d4549414f58494a5654ca2831236284c32cc59ce52fc69a7e05482beab95221d331669f8af992256be94f12b51c8d89087728e5144b95726612e8da961432be4d46289714615b584b7a562ed3f16a51c8da5a5f8d32d22dcaf))))))
(br 98
(br 114
(k 9 21 0x8d9664684d86389b11e27e23c4ea3e91827d23144504b32dc204c30b72b45d830c8d4dc5480ea61a829f91314549444d5b2364cc8b94f08d32c811c628a621641cc3a84dc9295b50432c9b137194811c626e898408cb081494585370ea96844c8108d32c718a2186494591ec31c71a460ad1ec7192529e348969230968d26188e8a9a5a504a593124645854a2626e4fca789b494b3047a6e4d448c32c898c34dc7b11324696891a4a53c992ac28a09d494a294d2d6408928d29194908d2829889193b0be2eca292d0c711b204a2873152a089dad662d3713728a3e8a085b47c0610fa4689d1363998b1252bcab07b1362ac3892523e8b84e89193f0e24ec8fa825e4a48431660a22ac46a4a45cb7026e558a29888d96617d4f02053127e0ee26e3496608146c5f27c2447d04085991b25a4895a18c830f60b346c8d07b1fc4ccb709f90a10a1eca294f04e4087f2ac578710288914c4388b32a42a49b30cbf)
(br 105
(k 5 13 0x4b4579354c44f89929245c968a90d11ed370d129427c7316923cbf13748c45d27)
(br 141
(k 10 26 0x25a13a12228d2d1262562b69e96a598ad8969290ad9c227c2345a93d24c54496a6a8b80b6498872d5470a0926419662944acab11728a9f95e15b4f523051a5a48c4f49a96a1dcb7a6e38c5d82b4598af13e4189309e97261c9a822c932cc8d145027c8f1c2a289ba7a9f85148f53c1b5132560af1134d49329e0fc9e85f27e5989a8952264dc5489f4b4b50564cf98517c2344e88b2cc9582f91d44d3f2c60be44c4fcb313f47496a9e0be32ea7a2e29e20c9f05f2624b48b95e5598e2822e65d95f05f4dc988e30c304dc688af4fc9f034557504345374d427d3d17c529568f8a88c326626660ca92be295374fcbd98513313713e30c61452a669f965524718a09332ae53c9194956c5453b1574a4186132a48afab69b8c71c609931d330c08c18a32a45d854a666153f50494a622b657d531a214b45c31d2325654c1769b83a45c31c5909327d230ee50448da12ae56d4926214a28a13718626e8bb322c9315f40e82c9660b7863a6e4cd4f1648d1452d53f04ec4edbd2d4a99655241a88b94a1440ea2da132a793b144595f4989410c46949d8d28b5276ba97d28233a29e9f95b16498856c8d6046388a11756c9193117d0515144c55b137302d2a7e0ab2b646a92262a09021595045648ba462fe2460c748d9727e5ecc0a2ea795761413e9b93b2f654ca089ba9e68a7a0a591a614a08d128a9e99151c1662042bd3105b15e0914c4a09572055b0af75456dad099a622da2a29185787b56c98a7ac2827c7b2a5170549852cc2ccbd88113757d5b4ad2d01a2a09912be2896d292988a28d12951f13702a55b27e9b89b09b31a2a55f2646893315f31a2eaa5afa38426e52468afa26e3453123ea28ad8ad863a7e3086196614623e5691714513216c8b8b31461c46111707128c688252a454cc74c456d3350447d510d10d126628a7629423e618a5a2e344af93309b8d11848b81cd375b4264c704fa6eaf93315f0a34dc99832ba89889f1665d5412a24689e8043a7ec88a25241ec73515371c25a856c2cc8b8c70d4de87d16a9b93b25696a6a0489869b96f09227e689410a088d1229bb021532469fa6627e26e6189e9613442a53359c16527c63a6e26ec08a955c5044dd3f2565255f05256b13e2a49913f1c66189ba66344a0a8a1c634499a9e26696a3a5f815e5f88f29219c318930da8b8958bf2a29a84e8a88aba7a5ecaf31a09d16d2d0c324415ca32cc30d1d08b97e4cc2cd2d23a4d44a8c3204dd05152904198e22c2d4bb0a930d370a497eb38bf93617eb986182995e9591f4fc13e0672d4bf09f2bc7b0718af45c688be0f66e46d0b52ed5b02bd652341322ac8d5d418632a8a11631c31c7b18626468afa9885a8bb48ce7)
(br 150
(k 10 21 0x4d4b331c5fa6e2bc0bf1665194314f44d352660a34d49e9472865bd991026e8638b728e3745344dcb31731ba5a826e94966a79474d52713d26651c54d276142cc949652a25bc5493526624e54d1327abd95b0a3813232d4f4dcab0992fc4f93b27a6384aa4e9892305793e2bcc32549e9472de204438cb0548659562b45186395e38452c9f534618f655c2d4468c716e93828e639271461c257a9a30c2896f2ae2dd69056aca55c2ee5ba9616ebc97b16b11e31d271272bc4dd3d1270b297728263af616cc994b2ae18e57870946a39660c74dc31c8f0e13164dcb30c755cb7857a66152218dd2fc2cd5b0a38ab31d311970b513247a46958618619564cc27ca306924e24e9a826d6544c9985189f4acb71374c491827c4acab1a47088d262204af0f624a10e5d97e13a1865b85b9461252041029b96e4f8409232a64a49b8bf88326e2c97e11a5785952b28e26c9504952b26e5f8ce17e5d85b8a2a52939660439272ccb722c0f62bc4f97e13e919520ac835a9e5cd2b1251649aaca2ec9d9271990ab16a658830b723c5f84783f2a45693d05859b1435ac5f88330e29ea0acac28de9029184945652b1ed4703f16a1963788f08118526a4397e48c2048d13d2dc70a662661332ac991331bc1326588f26e49c4f8f62fe4ad4727a2565fa6210624a4082654312332c5585e4ab0469961565fa621965fd3d2046b5254cc15a264ab17e9b820c578b71761ac5aa6623c950ad05592aa7a2614f12a156358ad44c2c22a93d48c40b3209f1ac4689914f26e568489694cd35092afea392717c1132564a88128e558bf05aaca0fe51d250de468e12cc2641248d1222b44ccb509ba663d84097e2cc25465a461969ea5263a7e081089a52275230359465589496a5b832d9111a2b412a2a4cb0cb19410cab15a09f2ac5348c264468a31024798e1566183b846996578638932521fcbf0b7081266558c71332b649ccb0e11860d64f89b09b2dc31ccb06396f53c9e95b16e23c4d8cb2ac2744dc89956116638cb13126e998910c72b4814fc30a6389313616c30c4d8932bc2bca58ee27c4dca326a5f85b828d131132acc70b532c23c9548c5f09b8fe19c4a4a30810cb0812a4af10e2662fc772ac5a92711617e4f8950ab09ea7e3842ad311374ac269252460c6b697e2542644e8af0af2565499613e1521c4b523cc70a3135102046af632c810d228c5a956578a912a618f60ad90225454cbf081226948a955c27c26cab0408e11fc9d2ae56ca39532529f84f8af2d42bc478ab19c23423491046a6e9a98512a26e5a871152384a308d07f1464e8a595624c5788f16a458a38a7a52938296bb9852fc2c895016599274328a30a090249849aa20822fc712344d44681c47f22c1a44093a0531bc952ac2541fcab15a2fca91c2639660b31864d4ab13f2d40ee348bf196384af0c32644892737517)
(k 9 21 0x23c5c923057a96a296a17615e599230254689234fcb52dd4102ec9f152344b51669b84f82b49f9472269194b2a62bc175251665a8a891a0cb2269fa6a09b92b29225453d251525aa7e16a599311c64cd4131cb68a78b3a8218e998a39511368b83681b41f98e1065686727c4d8a302a89131c4784889b2569f85d89113623c610e23444596e16e4fccb05d93e51c468f613e5985b9865a827c6d47c6d4a38a895a57a9a14132c5985285449115112252d352524f86d07f204c312b12b47c598532542cc16f27d2b2b22c895a9225636865b2e205250c31964cc94a2e6e88f8e34744fca794918e9f87195e15eb88b8ac62d22d5875349484c88d2c25a53128206d5a595065a624fc152af8e35358518d1c64a5993626946d4c68468750e208a488a9196a69a50cb2265e4b996129253c4783f9354dcc28e313ab4aa227e1ac3d81d41fc8d5454d2e6264408c6a62be84ccb59171a25054d1691ed6d09f48c11f4fc9f08b31cd898728652431cb51520c72745484593299827ca92a24fc1dcbb13f332544c753c68a8a02a9523444888d0d212235a9a5cc4c8810b586d4dc3d89bae62bc4d8a8a56196a781b4b747d3f0e326e32c504b709f2ed311471762dd235d4e7)))))
(br 103
(br 91
(k 9 20 0x2769691326e29e4952312e374254eb097041a665f92b22647c4cc9593f2264a4c913f19222c7285f86495a2652d12d1134ac971d6348459babb84952313a1250fa246458188512652d15b5148f95d04da9e56c8f92b2da998e53245287597e2566e8484728c71ac9985b15917e324af93309537453d234ac2fceb1a4092a5a898772669f88f05d89b2b691a26649321a43c8a915a27e478c74b4c5a9e116598dd17e2464cd3708b47c12d4943e94f3265453f266958aeb28729921f4318954cc548390c94942fc510bf2042fc26c7d1d41e48b090a460f2649063741e43acb91022bc288a312a0ea548de12b2fc8f93704097e91891845aca418af12a0bc862062b29322e406296a662ca1e421099104388e5324254649ba2769e88a11325c5f89fa662269d8b2a5655c5954f23e28a59537025d234844ecbf2663957f12113f25c7292a2566e84b95e13622cb795715b48c4852b27a2de9b845a3e0e29289ba664d4729922b84b92b2260a28f88308a05b264908bd1d6918bf1ba0921e4998710ca2669a84cc9d26aa293d1ca6486625a25a2754513f2264dc4fc9083eaf62bd2b5942a25953f4944ad331ca3ac695042f232aa0a6e1363947597e3751d)
(k 10 22 0x8753cc696546c6356329e58431c950daa396927a13731d4305091d46cb186d2cead88d91f29eab8958e330e28e5f85323e374ada6604ba26968a794110663889ad225a3753316956c3258d4fc4dc56d2d11b504c38dd1cea88998c35c4594254a510275839cbb27e1235055718e28225a5d8dd4cc18e2bc458e34cc5d8f61471ed130af242958508c93942fc4b88f84e97a4194f18e23e5d850a5648c4a84a89d2e4eb0abab644c3251f51ca192b5052d18e50cb99692ce514c324a53c418a392b2d250c7191f4cc2849696324a53c99a7e28a5f83d92b3747383125c93e46c4b85f94675a6a3184d49b923097274b91462945e8e3137254578b3021452a6e2569289bae64f429585099aca918e526aa881a5bb0d261cb6a4256c46d852664d5511ca2554128413a282509370eb48c6187594a1425189295e0ee1429b966a88e320c44c959ce0990ee5c8bd22621c499371410eb2e439537284284a514139c0a53aca11ce504c30e7226394af1c614148cb350c14c7293d3246e8e217e1252fca09231baa8891ae656c5dc1d6999572eea3875a7e48473a5614148c959660ad266ad85e9166ac9193b2d618631c9f9354ad3704d53323c648971ce12d4cd3713720c2cd7b15128248c9b97ec48918c316655c6e8971ce20c264a78b4a6a39cbf1332469bada38c2842853f1214dca78969ca1e426e4ba6a37473a261132b44fc1dd134fc9b8c74b4ab94f2844fc4ed412ca6482993714f282958e34cc256599ba39c4cc9f94914f2769b97e2ca53c998898b36244fa46266192a7899a6e44cc895d1cea289b8b30a126e899ca1332fceb57c30aa08c92662669b9230bb39c4cc418bf0ee266b2891aae25c4ac9d8a7a46a385d9334dc53c89a7e0f622c4fcb317e1325d8ea2da2ca9593b2264dd3505da461769985f8b32de958d0a7656d254b412e968e724653d4513724a5042953339414a4ac256a39424fcbf3ad431fc19429848c968625e8af08b12a27c7707730c0d6a086f09514cae83d86b03aa82899325684dc5124a204b91c627609d44d2b352584569850308b30f65f4950c39135944a8b493a3286187b17440a5a05544d3503089b8c32543881dd41095652a22f44e89b8ba065595231028d859941394a112d26a484a285b54526613c4b8991462366188db161fc1ac0e64ea36264594c3266b5a6e16d25a5148e88da42268b6a662d86851b11b39446c9994aa484cc3b1ec5449fa4a09e27492a562360754cc928e65c97e5485ccb914629421cbb0a791f0aeb999b284504226a0ae617a5144aa3e14128465028577504abb86116142a09135a4142a0b5e3b8242395412844728e11b50479066d5b28a255411bc1dc5d84ac8311b336ad9252e6132106bba2650a5a099a8e2ccbb92b12b1dc2bd1323a28e53c8999d13546d4103b88b15ebb8ae59c4b55723e50abe133256a093f1c62ca89856d2b28e5cc2c69995727ea18e314746c1eca08c32ca4a49a95128a89a5a23a18556cb289528aa0a3e4b88f87593311f50490a8a4ec0b95054546c46c20c9293b2e62a5454b42f62a45c9674ccb98a28a524a8f88d89757d9d15f2ce5cd7114314928e2a43ca7e3f84b8928fe5c52b2fc17b47c5ed3b27ea08a3a2613351c7b09fabe2b82f6a39a32b69993b36e69c25d972ae968a391f2ae4cd2b03ba6655d4f17706f0a15045f83e91325c4ca8e15c0aeaf92d29eab89a8bf21d1b32449451cb308992d2c617e8d93351c13abdaae25a4854350414f5b45495f55c570c90de2f4494572d647c9704ba4a53d1d08705156d55c7589553c21d1f08e4949f48c2eca18a0a5648c204bf39c9b))
(br 113
(k 0 0 0x0)
(br 93
(br 115
(k 7 16 0x57d1b47c15147d1f2d43a8971325ca7e9395b26248c2be1cc919362a24a49194949c69a362ac9f13f4cc13f49c8d8ee2361b44b859499a7e2749502892ab489f89513f26c1cd6915645a3e094a4e2ca4aa7e65832d3f15727d2309f9365fa422a212212a5a89d32c32c9f94f4cc30d1b11b2fcc7)
(br 99
(k 9 22 0xbf0b5045a6e9e89284dd455245cd3d5442be3fada064a7e75a9e04f4bf4fc4fc7f544630a09ca11d13e5c9490991569289530e9f89e8eb1454844a9961ca9ba86918598ab4d429e5a81220cb26e9e9325a8c913a0824ba460414fc9bac2478951372b4358530ee5b8292a892d2fc5b95f12d065a4a48461d3512a7585a8ad535430a697e3ac7724617e4793125a5dcac91d14332c9d8a1a624d4bf12a28692857ccb4f449463c65a8648ca88b753c32c2ad430bf4d4618b71dc32c3ac5b891a5aa79312be47a7e26227ea194f55c4fc9185ba7a0fe07750c17c618972dc50cbf4fcb681dc5f196a9a5a0bba5a5146194d25c9193f544a4a6e998485470e525a25a5053f4d416a5341fd253ac9d84fc7f077495211ca0fe395351354dc1fc38a5aa88759354a412e9f8a89961dcab8eb12a24a2864b8929d628aa7a8e4b4b744c26e9f889a824b4af98528e0a791e1494fcbf25aa889193f26a11e9e8954dc9885153f262af8498a78de22c5a96612148c559312beb68e22a231a363844dc9294329e29e07752537534515230a284f94153c2dcad0ee2f8508a224a24a574b096a246a28da0b791e9f8f629e2ba3b9924b43242b4b55342da6484991e28c4e89a9424fc2f824c6914f5044e8de54c43966246504b689aa6e2c2a6849985524292a289926630ca095d50c44caea5a05dd5f5ccb793f14d2525d510ad2de24c3b898a9e4b425c9894909344cb30ad0eea18494b532d470619615344d4baa9653c5255d14d51415a5aa460994dc5dd1314d4d52d4a527)
(k 10 30 0x46caf0948a08dd5249293115a5cca7a4e9a93707584382e6759634d4670bd9d6bb93625ca182644b9d61cc558dd1163f93708f0b914a3b94f1360b0a6e2944db1a1fcb489b26e6144a9295cca6817c89a82359692d44a4810b925d3f0b9a7e2055d137262af89d1ba9384d46d2924f40ea4ba6e16aaf84dd3528455a3609f89d254a286f2be18498a4e2ac9baa64f9330a1050a4e27e4a93328a27a55a6a324af47c23e2745295d23a4949484a49514c4944a9369387727a3ac698dd1371960fa0b549c2d51f2664a8a629a1a625a2d45592a298eb23c6e86e93709744cad12726c9e8938ee9a86986e935012e4a91e294a8a6a13e658dd14c48c9b0972b453c94a661dd2722cb702546589b0eb1cc5b8ab26e4f8af47c4794b13d4b41372ea2629294554cc297b2e25749a84793d1961dd3f2dc5089b28e998a08c926e8d8479370a79371922083689d26c1043a83e8f22549709b204b7010a4d91e584c92bc16e4d88f1963b84d9429397a011e20452a6611e91a7a09e96a6585f0fa23a5eac22263624795a11e4f844cad2540a54cc4f8cb2969f8ee374b74dc4d834c15a4b9610ee4cd37094a26648494d891e5a8dd2dd27027d2715a514a38bd54494965266192a18698dd32cad93d2bc0fea08a395615617a478b93244a81d49709b2f41141dd251253242f4b523c25c2f95a0ee0a62c25592e2e626c3b9293241569f96a11e3692a5b89e82995616e5689b142324a501fc7713a4b8b08b50ee294378cb14c9e85c93653426a0ce3fa6e236318ab92726c529422ac9f1773ac6ea3e9084943246e87224a4e8a8a8a184296648dd4a426cb09432529086ea7627e8d95e594ad93d26e5982d4b72622cc699a2038a6a50c998d34dc46c1a69b8991c2494811331dc0b546d3727d212f618ca995d0695331334945a96528a909292a211c3389e8c285249ead665ca093e9093348cc394709f1a68d8699334dc12e8e93b26e1c227ccb98728e4ed1b4d40732f632c4f86348469902384a88c91dc2d42949193126a4b4e12862364f84786f3245253b2822529288da6e59a7e2da15ebb83385155c27d3f28e37421c484810ada6aab9d612e9993709f1ba8d83489f1d63ba3e0b546ca788da8e4848f8499666897e0714dc9189f84fa6e29e5f85fa4617e96aae24646c50c4916e23cc90bf16e5589709bad212a23cc90ad13a26eb487352c3454109692e11e5bb021842545989226c4d446c9b8925f82944948ca885f8528c927437156a28478b30a891e26e409291272749709b95125c59942166ab84d88f94a5f823d3717e558a0a462d8a99612362cc0e42b45289a27d37151324192b68951d41cc6113528a948a48c968425c928c9282918da3ace5)))
(br 78
(br 143
(k 8 21 0x46c485331923448b826d5f22e324e52fc9394a0ab1452fca5192136988e52dc5083247289fa4e5ba8224a1f4b59ca0dc9589909b46c6897e27ea89571454cc5585585f95d14a34455a8a5a45a4508344bf16525450a822ca64a9a1362de514bf15692a422f626d2722e22c4c9ca2e44f96f2c657c578370925449985596d2be58c998a11454dc27ca297e9089b86897a4944d92b15e939964b824e5b92e7383945fa7e09717e72a8a544145394bf4cc958e71462ac65a46127494528a312a2b42f4ab22e474eb05297549cb293d24a3acdd)
(br 153
(k 9 25 0x5fd2514f27a638a885fa8a9b8d328e49c25a5fa2e1654dcada4216e4dc478af0bd0a917a9092b28e2428b8a18c923a48ca7839a6e7289b9a25f9271a6528409ce0331214dc728969171ca4696e20c50898a4e08d16e394a28b932c4a8ad11d32c7088d0ca1ac2347122e27e9b83b9375352d0e120c4fc4195a46cab0b916e2ac65865a9e918a191b0ab286969271c2394569426385b8ab2945445951708d9375d4514c724a59414f2342dd530d29292b0bd136ba8ba8c7204b28b2a2e9f85ea469684c49311a1369f8bd26e72845c8d91a0f43292b17a528b29174841468d9a25f8d30b913f2fc658ab39c5f0639522ac4d80ee5598e12b2dc4accb1364a8bf073092a565f84398e2544989f95616e12b504264c724a9f99626ca90a917e1965586396e2555d4b418e9f82fc54d2512a1165baee196b18ab0e60b713f2fd2532a514322caa3a9ba5a0a14b55705fa5aa38b39365e85e95e34c4ac5f83b9632c22565b8ad27a1c231c8eaca2945945dd250fa5f8d34dc58d4715e90823a5341326597a9b84ad252e4c714a26ea28a295a48c4d84781fd3732c4d96e34d271a20d22ba0d34f52159411a9eaea25656c5b4988a95d41d495996256196b2a6e9682dd2b13650c9545c32c5c91b1a62bce725c0e511e48c45a7e53c9092d32c1067395e1965c857a4e3245685c83ba7e2b4a187f15e1161165684a8e10fe5582f97217257a5648c2e49f85c8e72bc830bd12b07f49cc90b89920c25791a2ca494a893713153d2d0c917a24d6708d2c224ea7a4639c8f0468af1529683856107117c3f857a56558938ab1521524792e096abe9f896a6e9e84b53d48c49cb9095a5a1c29f94b13f48d4f1ce6598e18e1c24187712b49c4391715e1fc4d94634c7b0528bd2fc2dd273ac096a4a2e456a561752ca1e494a5656ca792a294b72363acdd)
(k 10 26 0x9086988b11b1d6598bd28a0b31c23325b94517a9684c52d15d5d4a297e24a2e652caf88f0ea5b9233ac5285e89b1d622c4f8d346d3f069a4a17e9f9230d3095a7e5baca06aa2a420bf2cc5e94f28a2dc4f95e2ca2149093729e5144840b3515215aca7a4617127e384485652351b04092b4b52531c14a4c43aa36484d115d03f89b14a31c53c9689752cb30b30b346ca895e2a62da1da5a4dab64dc56d5f09a374850bd2e2a897e2a212d26caf9371ba42a7e3845b8cb5d43742944fa36ca84c8968969ba25a9894b27e56c5c8cb57414ac097512326c6eae2b28ad82f85e8ad85e8b718ecc8be4dc70aea342388cb1ba9688d896a7e408a51d405b88515726c70b420824689194a53450adab286548412e9185196624616f48d4f31c6e88102ac284af16e2fc32ca552c32cc75b5210a797b4b53f081565251a68ba7a13615f4dc55d435044c9791a257415631d3145c2baa094512326c54a361375944c54529a0be8b93f14213146d1d2863ad4f1452365749f93144c2dc75a7626e0e21565b8d1106a296f15e13f4dc4dd4532c758b998e1452ad5d1231775ec59d4b063a4617d3f22e3ac9d95d2fd253940af4ac4ac5b8bf4fca289f8bf46c0865fa469e868ab6242a396939c2460fe509662444f8a50b32a48b8ad1724b4518b715e3246e8eb1ce34c6395149c2ba13f2a6574baa4e46cc722c22d2b0a192711a26c528b71ce45a4226e4c4a18b7394484938469ce22616b5152726e25ab298e4ac1d45296e2ba7293211b31c958eb0e728a9385b89f97e23663927127654374a28af2949596624e4dce553c2349f85ba8a1ca4d9532565b4a882cc22cb74fc4f93b22648ca595312a25ceb49446c39c90936374ae8eb2960574854f4899215b4408954b43ac26eeca5aa889183a86e9752344a95d26eb69312a2c482540d48989b27aba8af1752652d14a2ca7596e29a53c98a4e017d3f3acb309f9d614d3ad7325626c6e8254eb48c9b96e39c658b917e2bc6396d4944f49f95b166564988dd34a294b28b2a9a495430bf12752c2fccb395170e734529)))
(br 73
(br 143
(k 8 19 0x47a8212a6492926e1ccb709528c504688a0a4e345371925b9170b928c32c689561925792e26e384bf06892b2dc5f9ce17e7291b16312b39c2fc6889546c2bc5f0b7236344970bf2ac4ac5fa662c265864941395310bf04392e3451b24a4745054d2c60b915a4a52112a27caf05fa42998cb0d139c1292dc2dd41192909311b55b0d111b27c6488b2c64cc8b8af9ca0ca9385f9562bca50b7020c9b13e72a8a17e8b88b12e4ac738ab19628d231ba12a12a9385c936284a388716a0772e4508831362f44a95623ceb)
(br 153
(k 9 21 0x2be52c479562844b96f09592a458b51066e88f246047a6eafa422463741dc4d95b1962352d12b25d1711751c5fc9ba6212a4dc469472462f54f1231967296e46c1493744f49b93746c57969624a69020814b5590ab05056d4f51b4c4615770654c49772148126e50d2145c5b416a8da2e51ca685a88d8b6a6e8ba5a4949a9452f41ba968c610223c29491a522ac8d859d235244c5253946897e04599609732c5ca56196af891a9e116358a78ee16a48c8f2dc4d85a94693853445a6e5bc5484d4b912e2dcd383ba6e0feb7a2e1bc4dc8f04ac8f2dd270a92bcad9a619675824e2c6af99619612d32cb55dc264771fc06f4b4939961ad6f1721472a46584a8da17523c9089388f32c9e94f032a8e9696a2825082ea4794f25a959491429b8ab1370b54ac9e92ea685789492e17f494a192b51c2d54f0a891b25ca195f29e9b97e0992fe2889487b1564a8af0938f65c8548c923c2344a4af1225149b8a31320af3947f1725f8578da17e4ba622a215f46c45a6e49c2be9094912159ccb1491964f54f48c494959d66384b8ad11e1374acad84ac9894b49c6999628c568ab13758d5f15f24228c69b3e1a6378af88f2bc18ea68af2f25454f0cb16a284568a348c46c988d12fce7)
(k 10 28 0x15111e2fcaf983286a2a26a891b1832a23068ba962a29db0648c9d9432a22628baae0882f1831135442bea8a462a29d8c192328654450d1755dd312d24246c24aafa462a2ab891b062868b94926226852ca1aa25848d85dd511d615e638b744c54549262df8c192327650c2695122ed58a593512d11b22e246a496111b4c54b6844b54311b15131c908a31d634c598af2fe9d848c638bf184269432a2abb2e2a218e5453b30645c246a892d50cabb922925443ac9a8af29a5241d5452762dd1315d4c452d17057aa2515436d428a9293126a45c296269830c2544909412468985152322e2bc6991d242a1b1a0ab1922fce530622650c9d9174b49194553c0994b4a8967292505132362fc8b8a5a4a18ea189a93b53c90af218e3ac26d2323634c57850c9d8a52ba7296124255ca497e2268b872a9eb78a58771362fca08d12ae48c2fcc70e553c48d4913546c4b40c757ca2a9e8d8ab94548c69a6248492aca4ac1492628d892b1a6d4d389692366448d8b11b5f4b32a245c578918a09922d5450c95bc5185092322e27c5a9962e4758d318e9385146888f196928939452825dd1315153c48d432564c432c8b92d0b323c12e8d88117223d271612fc1ecc728a3744d17724a11ea88bf15e1a24691728a1612367294550413245d5131c3d8221691d648c989ca374a68544689ca31d770e51d64c46e99d2baa0889a8a1288d9510759ca938a8a2e06548c8991b132638dd1ad5344954504ae48928614cb1272cc4d8bf2c22655115150c1c92b262da87594d0cb2922cc48cbf2c2264a7aa2135a10378bf1345791718e374a688d0e528624ea48a4a3648495af228248cae91b2424ac988a8a6a374345450958d04c4ab07b1664c4c72c22468d8eb3942fd4531a30853c688b3394638d098d504bb8dd29a514750659132c272872a865248d92124a4ad6551c2d25fa6e24216626ce512529653c909452dc53c344254a2a46324b71ca4d52705712e0a5a9a28cbba265b8569ca4852d14d29e5940b325d1724e969254dc5dc49c45d2d262494b305dd4b2ccb29924acaf02b292945262919ca4849b92d2fc4b44b4a194f14629628d374d492949256166469ba24e14d2928ba264945dd2b1967586bd6119f4ac3b88d9172fc2fcb092b1d6b78648bf05fa96a39175fc46c72a9e0b549c4c92529e9b82bd130a7a2e918bf12e3ac4d44189929e9ba5a63a522de50c9a959282246a594f15e0ad6354d2ba252a2894a8e34c8d9852d225217ec694b30651cb28d34c429a93aa27384d453d2d14625a524929d615e738d14a42927392d17a5f9450598eb292344a292b28694a4209897e8d92d4dc24a9b9a6ad84b4c7048c4d97e5dc6ea522466396f46c51d6304b94d29e949312467385746e93529250c688c725622e90a52ab89688d9ce45c39d4f52c1664b5292c655c3c9750e746d372a2514294d30b73ad3d)))
(br 63
(k 10 35 0x1a609f4dd272421ca49c5f9ca5cc5597d2de50c8992b0ab49425d2724223c4f8d31132dd3f09a92728e52537266988e722e1922fcc71375dc2fc8e8b748c758dd134061a6e2b42fd23226344e52421ca4f8c5a2e4ac4d1cead89985fa6e0c2479271ce31c17c61c5b9172ac2ac513321564788998e0ad14227ce54dcb78928958f6a3a7e0e52fca5089ac20e4394269490cb1a21ca5fa7e4853725639c8b88f2de31c9992e37475af22e648ca795b06524631c5fa861868995d22e11e2bc2845595f137504cb0af28a3acbf0bf53c246c593692848d4314356c4b8658c344c535371d653d2d54426e69a7a0a68eb12e9292307593f31d130c75f4ad830ac24c4e506ea6623d790c712322e51ca192b26626c5fb1612324e7292b2864c4ad8855f45488f0e45a8a52de091a26226928eb29e0a2235313945a8a51ce55849465aa244c9892b2864758d05589293312e5848b97e1d6a783089a9562a291a264c4e514a12869a7a135a102dd2d1371920ab2a44599653d3109b9569189f09113223c4a8bd13e63855a267292b09b45c32c688dd15a23c4d87b49c908eb1ce28c9e85b8ad34c75064854832d3125a3991722626c569862bc4dc5691e19245c9196e18f07b14a9897e25c4742441443d91a9899626ea484dccb44c4fd231232dc44d172ac17c17ccb0ad1569185f8f6639ca4f4699211d6b2818656a6e23c9185593329231c569172a248c4d92d132484bf29637475818d4dd353942a2559472964cc9192e26c458c724249c4a99625a48cb709939c508a31272d45792b4a420c16a28a9f96e368812524dc5082dc8f2ac2dc5104dcb52dca50618ab4dc9f0af0bd4f43a8579461c29f9290674dc4ec8baa25f82dc505371562fca3a7e658959ce1414fc4a51713e2ac1451ac95a7e5b845c4fa6eb184dc4dcbf2d238489a7e27ebd92b13e658b18ab39c971ba0f212e6584184dc4fc8f2d4948da10c16a3446d1062889f97b39c22c73a622042c26593f0a1996a08c90c64ac970b5294b70a284799236881262284529292bc30c2bc9f12a2b4254409490ee5ec2585b0d632cb7375270af19612228a4b8ad09b2945048f2fc2fca108313e22c45c7348c32432cbf4a4e50a082654123a5e97e2b44f89511612e284cb3ad1f0938b983252726aa491656c25245a621164dd430be830a6ea0845a869184fc5ea6e14f4dd632ba0972454518513653cae93f1231852d14549d250a79252acaea260bd2ac44d2918e2fca081946b1290834948e94525a0831a454a7e5582fd5b11a3d8c589aad6458559515241944a8a28a4aa25585732d3730c689ca52c7591727a484b3)
(br 58
(k 8 26 0x4b933394ab11e21c4b49b1722d44586894525a08f10e7291625c5a86f2425987286896626c568b54a426c528a915a264998b549c15696a2e132638214688b522e598c727c8f8eb11713e5052d3949d8dd0e55145155126a47490923145246a48418b331c4c4504cb24e374a18eb12e1566387722e998988a5992166969231ba56d292264ac9b851541145544ab95f0993249992716a4dc908ab1ba8f96e0235170f62f45493e246478a09360734c49b956156a78b48a78de528639667281ec5b85f19221426ca50ee20c0e653cab23422e5291e7283998e375332423ac45c4c93328a4b97e26e9e85b88b39c51813e5b9a239c4d8b922e23cd3)
(br 53
(k 10 30 0x5b9ce11b2cc2accb13123c638a58b32463ad130aeb125b49a97e728618c714f2acc690a0ab13f31c15672a662646489997ad08a94942ac2dccb1d62465984698e4d47392a2365a9450298508ca0a932c6f13e0b75848f1952ba5682a8a91dc688689374cd8d25653c292729232564841869ba3a374394488b526628c6995328a3ac90a4a4b4bf1ce26809a4f88f25650c9b84944d26e5253f07209a46c9b9212624ac1c97ec6827d3125a4ec6392b2864dc8b8e524a2689725a4845a91b1d628c698c722e9f8391ce2462628b9370725fb2e60caf81273949091b22ec69772463ac6e89a2463444d8eb1ce8992b072b788d8928971374c49192b236c692106145c134d307228c738eb56c24a7294906117e5cc9b91718e9a85f92326ea28dd25a0e4a695f1cea3832c5ba624d4a482fca5854a6e49c8b8e718e3ac6eb1a25c4d2de57c1ca66da8998c70e525a308b524e28c2ac494bf07b4b42667296e4844591b0b749c8b8d30a239c2545b8ab31c2ac8b84f98e2e45a9211462fc5b85126634c73ade1131ed474fc394a591b15709a9692114618e938b722e5988b93707251c5b8e718e4cc971d63742d2474ac9ca4cca513729e23c4b8cb26645c3949996e4841851b1463ac69827d2d29246c4cd252424ac8b97e2864949b84f91a11a8b846a6623caf84dc3997e25c8b9211469a8e10a534c25cb70e52661c84a22e4b492a8e26a73ab6bc853461a6e1969394f1374fc4cd2329217a2345092709f1422fc48ade2a448cab09f32e15649d3f13f6042ac4f91e9b84f98e9284d8cb17e5f4a9a2e15623c9b89b24627c5e8ad19211a2acc31d625a63a26a8869873a369e83244b85e94532c569ca4848d8a313f0a287d39497262133246514e510e26cbc8a255c8d8a894a374519212fc738eb0a509a618ab27a8f82cc9f22e5bc4b8b726e2626384c4e52464dc328b524a5f95f12d1314dc8991b2a227c3d92353c4783944918e28a9b891aa222c6991b1d628c5a92124a9f89b92d236236a494b0bf45ca887584f98623c638e1059a5a4d5512462dd130bf2464c48b91d50caf8a891323645c3d8eb246a78969232364842b48ea6e286a488baa29f92509426e3ac8e8d12827294918e226918a1a2e0252da72845a5a34c8d88f14657d3111313145c8d8bf26e6144a8dd4d490889875a865249b8b50e51430149a8b50d12544284a544328dd4fc9282213112e3ac9185496626e4b43191b2fc5b83993122ea19ca4840fa969312922fc4c430d1d4dc5a91711628c698eb236484919514fc9289a12d2cc8d84f8a0a6e26ea79171a628cafa622a2bb96911748c45c39447a2628a9b872937474928aba46544519211a646d3f1d63746125616d1352829894f11e52c4dd432924748b91313748c2cc5589146ce524228c758d356c09a1329b9170c5a6e9695102515a919ca22e4b49091b1d634c394bf0c34dc638221ca1569692318e46c909252564dcaf88b8eb53c4787226e1669691b2462dc908a31a6374758c2a383ac4b49196d4c453c63ca897e31c9fa6e1d64c463a867292b0cb16d23d1712e998699ce15b13609b48cb73946487291632c5a8e709b8a53944588f1ba618b9236484758a31568f869a7ab282ac32c6e92321c8d89b1169f85589e26e2f9171d612a2b4c70c90852ac6f1461664b84d92313228c528a11ba2e45a8969863ac6593e23c2a23189b25a48c6393709b93b3948b8c923648c6e92d2ae2d4908a3234b697e1372fc508b916a26c518ab24632d1f1230919ca5f898a2e4b45a9211d628c48d2718b47c638dd26e5b86591b39d29)
(k 10 23 0xa915f05f91a9b95603a16646a6a14f2ac578a926414453c8d23e4c58908d08d2fc30ca927c53cc90d12465b853cb30b34949b91f0a132c25c7105bac23e8659062c25248f9371d61d6a791e152152598910b3284770c0a6e47c245451d61d6a797e13e2dcad09b1962bc5984b97a3244284697e0da17e918b32842644d8b72b417e9995208aa216e0991dc2ad4f32c5083245b98522c4f8c32cc18e2a8b72b4092b29231d651440936039ad60d29f8b3234318558b31e4234bd151214568971025f85784d9334fc31cb30b355c2fc971d6bc8d10e430c30c970bf27c428a10599426485695615a2ac59899a4e4a84084b8c72844f97a0ab2cc918972660a2408bd0925489a08d17e4dcab10a2046184693e2644a8ad0632bc2349baa22dc4dd2d13617e2cd230b31921666191f13212e5685b9962bd274a42cc2cca10b32661668995618ebb85689f966a68234b33241669b91f27e5f8604bf1132cc478494bf1929f8a2aee15aa68be13f2846d03d95b2fc5154928644c504b30ad1332ad370a197e2845698e918eb1311362920ab4c491a36246525272cc11a98861898a824cc4c47b46cbb898a9e122a6838a2e4fc758ad92d4ec5b5232fc0a90a2988144ab25a46a661a45e89914226293848a2e65845cab1d62461d6a798e27e49cb349446c478eb47c15155cab2f631cb986d2be136918eb44da10b708d2ac2a4791229894f132254254770bf50c48d1f12344c2fc9b996288618cb0ee26c478bf4b42aca10ab324196344578771441905b91a2642fcad1422bc5f05499627c508d115a31c2a42889b91a2da564a2869524a18b69925f8548ab48c7b089a5a15226e5048d2262dd3113708d4c489a6a50c4b452d3711e9f8989432be5245253f30e2b5231a2598eb5942b42fc7b1921569b89b8234c34b45788317e324b308d17ebb86d05f956988eb04697e33a5144a89926c568c909b2ac5ac4a8ad19259a4694832cbf19215b2ac568535252bc26cc322609b2b65599609b32c50cbf4fc7b2ae089a5a50c94aae1566485586509f2846492226e638234a693f2b29b97e598eb5e461))))))))))))
(br 114
(br 104
(k 9 23 0x53429aab82148d2749f18e27294986285230c349c999350429291525bc4c84c8b110a6391a2bc3d82cc8d2ec24663863284534cb4b418e598c30b3050d6f20c5781064bcc2ab22bc59aae9b820c9f1e4c309f31c20cb748c2ec31cb32852508318a14e14f27eae97f12326ab3906106574cb16350d291331e44cd6d09f2ba25297899a9e1b51b16d1362ccc70608a796655d290de1e456d6f494564a98a992927e4188d8de31c4fc794b45744d81f53711a48d3f17d0c70c713e1fd5d144548144851963c93a3157132a4dc3146390e0cb5d5292cc4bc5b08d11348c6f0a5aea1294d5370992528d9820c65284e8a509a5c48d8ae93511a2c65753f1350608b713569294296aca5a948be98a09d57499892a52918bd93704915d26aab93314b4b489a5215b2746318f29e8d82352921cb320cc31428c814226ca1a4609f26c7b0a1936499150851264195e0af24a4d96e24a4a48a91b27e5382dd150da29c4e9962a650c92937304e7)
(br 100
(br 113
(k 0 0 0x0)
(br 117
(k 0 0 0x0)
(br 95
(k 10 22 0x2844c445cc710a9189713e2741c41c4a516c4c45089f46c2583889aa629d822ca108ca664f897046916578f611a4643981244c48da8a465531ce12e8b8e208e9489898e538a287b14e15c2d95304a94e2bd290508a54cc27ca746cc111b0f628e46c8d07d18c8b84b23c4cca288315349c8e97301eca989f28231d5d1275ac5451d464262a2a3223d5b11b59cb98a9ada12a147465272e6c58938a0a32a4a660e628ac5a2e060a323e89512c9ba4602aaa633c5e9414654f02c8bd14a27450a321948b95e24624624ca9a929d82144c4a29492745e8609523e95109892d584304b48aa5144884f94926e22c4cca729e2448ba4e14919e4c47b2a4a103724e1522988b29e45c5383d8aa292a892a0a2ad648c988998a55e47b07b26ab689890a1354cc48917304294a28d22a64fc9891711e968288308f64f81bd5109a29c45a3a8ca2655824cb5a3e51c33c2dd7307651c558bd53c47c458a662c2f873094a9227c47d3114f2928d86b0f629e5588f9429985089495e9182a48f0712846109999e9b8948948cf13e0dd6b15b15118e28a3e898a52ae847c45a8aa0835a3a91824d275e40ec5ea9e0e21a1236a0b4e142458aea7e2a6a78c226e22c388b58cf0ab19e4787615e318a506b08411e388a12f42342c8354a49f8059515511cc2ac9b8cf53c24caf11b26e33d7918919e54433d5d49c5749b93f0d65148d9314a47d0cf03da7e3989f94f5dc1189a84219e938af1853346409f92654c1ecab19e50ac22344cc4992309314753c9992a33c4fa920fa31aa38cf4c44cc458308a2aa612a1f41cb12474ab09348c1849f465132cc1c4918491232349a9271311aa23c4c55747c2924c53b31c15eae91d46447c0fa8c92a1174645394a01d57f2528c97326e0928f88b48c6391a275450538e255c13aa284dccfa8aa083884286e458a994e2a6a7a321ce49c9da3e23247c4654f31d1b0a10d5147246a491a28a9383787b1c41bc2aca74645148b06091a21423d350751c45ec9684687103ab124789f5151945d132ec2bc2347b1310632523d88d07b5244b9522625989f117244558a513a13a24e4a9372140955245384a26e9888d82b9561c43909a29226e98a52262428468c22624ea260e20e6a195113a2145d01c4a722a1fc5289d4c4671491492364ec4e96d2c28f8949232662363289d4c44c432a861ccb70598fa2960fa2d83e91646cb705488d1f41f451091654268a51ec07b214a2a524dc15cb71162fa4749d12346c9501ec730ae22c9516e2528d89d26ab881f4348852544e8a509a5582ac7b174152558274a98c64284c42daba13a9aa520b6298948851563f855a2e12a23455a8a13a56c8d96e1562e8b215214a2344890a1562cc5388d0912a4318fa14b48c8d93f2b65b97119c18c8d88ba8a4dc71464c3)
(k 9 24 0x23e9988dace1cc46c4711f26a5d81943989939c3887395e31c5da2611b0913044b88d937252899ce274b68fa2664644bd1b23eb081ad131764648fa9216422e248b12662a43289312244c46d1913a31d31286236234398910fe738bb24e2dc6394329c30c9705d94e4f850cb720c14b4cc50c370fe619522745292a08d0fab4a7607b2a48da460b70f644ca90e631c6788d94e45846c29c1251f18e1dca79762bce719e508236738af24645c638cf1168991e09f8651831dd3117114729e9491b13e8c898a9a618a12be08b232282528b11528d816d5d1eccf0a92dc44ca0ac611927e618b5a9e27c1947d14215d46ccf23e07d116679192b65ac8fabe4bc1f4b750c06328ab88a4a9a2c2949862523e8a129ea982323887b2da6795f1194bca191f14e54cbb0898a69865056129e09698654cb88bd2be899510ea8c8539762dcb9a9617130d230af04fa321dc63931214534c127e1192bc7b11e57c2c21524592a1145b89307b31a238611371f446cb11061165288c89316ccf011cbf8f608b5cd3705b1dc22d4f33c09333c3d8870a627da131a5e5192a63049188528418698a3e9996622624e18e1864292f11e8c8a90fe12a5b84791326a49c0dc399272dc1cc93ae650411e67a6e0c714e57d1318223c2a4b746444ca14cc30c27e8991b25e8c8b752cb30c748cab))))
(br 84
(br 153
(br 63
(k 9 22 0x2ac2fc478710ab9562842fc254a11ecb313e4ec2cc3495a6792323e3540690f64c4b32fc4a8ad27629c8f96e03d94133cb324c2ace7024c651192fc2fca712a0692fc4d98a3d91f1ecad87712621c2585f91625456ca72760be2043d86109a4d82325f8c525a288cf10e598e20f64c81a4bf0cf2044646f26e5680d68c97e17e4e8ab2520993148f8ad2520fc978b34952304a85f0bf4dc538f6304559ce2c209d56c2ba325b9861414c415311e2f8b0828a529896e16e4c85b9268c81c55325244d2d06f28417a2847b2ac2acc108c8e69b85584d89897e3d8948be3048f82f462851c378c50ab2fc6b1ed3f07b0bf4a49ba8647c2ac1449d08a23494a6218f1ac49537305190ab2624b439119504c312f09a094986c58c51560f6ad94d0a618a608899430e45115f1564a58939c194968558b88d208b23411a9b8b09063157116112215d62c9f8b2558a22e205e9f8948931564186e8c83902887315623c4e875464b728247c509661566a99635c4a42accb0e21ec2cc538d754c2cc8f0b327429e8cac26d8e3)
(br 27
(k 9 23 0xfa5584d12a524929772dc498a715a3549b8a113631423c2ac2dc431425dc13a2eac215f1ec4705b8d25f84594a282589661560ba3d8a50e22fc498c115e284379364ec26e8991909b1bc44cbf31426c26cb32b4cf0af26e584949ce02ccab17a1744789f0e28c91f2fc738931369180be4597e4ec3d8ab046a264fc4391f0512fcb301dcab1ec4f9430772cc1662447b11949439d1313e4191f13b2fcc502b16612a3d9360c51ec52ce729c0f24589f12621c3b85f93629c5588d08d156598ba0cf4dc314a723e44c4d9322762528c8598bf44c8f84bc7b0a74fce719e568738b33042624644aaa64a4b730c0511dc46a4a26e5f8b728247c4d4b0828828966578558af13c2b85f1434bc8f827e558ee54c8f8de09f89d2357129c0de2f8692fc274478559291ec0f6114474228eaae88d25a9889f8a9a6238854d3f15652c4791f2ccb746420c4698226e1532dc3788f0ea4dc16e45d8b1640a21aa523161064895616e316558711341c42dcab08f2cc9b92a8c94a09489d62d192822968f9370a508f194ab04794a5f87d2f415e4b4ab35414b23c8b97a262558bf2843041bd4f0418288ee61a7e1822344e97e05313a028a38722f9ce658d70659372ac508ad2c2246304bea321365cc5697d23258494a5a2faca8a99192c2bb85093715653417d3153c6b860a766d8e3)
(br 72
(br 57
(k 6 17 0x156494b72cc30e5ba3626e2d65fa4646d1f2465f8a50f60f628a322acc313644c1c4a11ce24c678d708d1421192dcbf09339c39cab098a326182dc8d2cc0b25588d226528d532c718438b71ae23cdb)
(br 69
(k 10 24 0x57cbf14f464a68558a7a3233c1c4bf29a0681ecbf2fa38d230a52529b8898cb1892cd490d715648c9315f23a534948512fa48c35d4114120c9289a8d724a8c89291a008718010cf2845585ba461ae38c870b311930cbf11f534232618cf1ae36c65a6e2fa5048c8cf24635c6d8e301d870cb1b633c718599490be33cbf52c2cc3294d14a1ae408cf1aa38c2265f8e31ae55b4a0ab464928cf059a3241871a461964948d0b31562f46797e2462ac33c5597ea581eccb1b644c5994218632c6d8d71c633c23c598cf2fc464508e319e19e44c4797ea5826a88464b71b62ac718d70a118a378cf0cf0be2dcbf0830c32fc5095a9682ac7b0ab11a284b307e47c2f86f29a2946786d8e348c2ac6797e386156a0855a6e156418558d71bc32c718a123438c50a4633c70c558cf2fc4a45589b97e354718cf14aa5b1a137284a0850a3220c38c6b9561962848d0e348c09f30d1b16e23c464ab14d5f42f8cf2fc2fc678a12263549185f95636c71a96ba8618bf15633c6b8559b638da50c317e2ac6a8cf1ae36c71ad213e38c378d711e20c23cab04f9862acbf19e18636c558c510635c71a5e968860d719e20c558c31c6142918678cb14130cbf0ab10635471a9624a2848d0c317e2ac6a8cf1ae36c71ad2218918ab14235c678e305598632cbf0d515635c718598b72463546519e1ae36c658de1862cc6797e0c64a45294923461544250464bf19e5988731e2ca9194d11919e38c50abe1c654d410cf24636d370b719624a8c8d719e36c71b0e25214235c8f23e33c234bf0cf17e26846abe1ae2468c8e35042ac6b8bf19eb587193744c528454dc678e315657c6a871a462b436c678d528448c9329a1062ac6ba82232534ac8d75f4252918e32fa5cc106558e34644ec5fb7657c2846b9134dc2345590e156a6b6216647c3d881262354718cf14ac9b8618648c508d515633c6b8db1c6c3b1a23235c438e31562625f84a4bf6ec33c288b719623cb308c8e363c6788ea46246be89316b0c31ec6588f22626cb306797edd86b8ab21dc3062a3e4c54d0cf1ae32d3708995f2465086ba824a47186b94f1c6be8618cf1b638d1961d7506197e47c23d131aa4dc678d71c636da504f9862ac5b8b11aa33c6b8db1c6b48598b719e35c6d8e31131963146d8d51ae33c71b2607b19e2951911e35c71861a2619633c898d71c6c3a369689e08f32ce7)
(k 10 23 0x14235d232822fc4dc5292919e354718899252adb10ab13748c678a51aa38d930c30b74746b8cf1c623a6591f1b626c35c6d8e327d1905b8b32fc6b8c319e156918931b638d8733c328292e65349b88c8a220c9186a9421424688fa8235c17e618cb0652ac5089ba46294628d51ae33dc31c60f61bcdb0830b32fc6b8cf186156918931c636d87634254988c52821c6418a097e4941ac5f86b8de27c288e30ab1946288346436c348d52844948d08d0cb1b62cc6a8cf28457d7d0e31aea086296d0559869291d19e8cb860b71665f8c314248c558cf1ae38c6db0eba82528c95f2823d9370ca2843888f15a3545b8cf1ae0c3464494b71aa658e307b36da502fd19226314a095330c5093711e11910e134c32ac32cb7162354678d71b638d690659134a43886ba624945086798a2c4718509b60a64944c9565594e5f8d724a38c678931290e44189b942134b286d98a23235c1ecdb1c619e62862d1911a2ad296ac2ac6586198a684b28e31371566db6e18a58b9e3121ae46475186232948b092916444d650c3314718919b635244c8c88ca52564718d709894a33c6f0c33151b062a329a8628d71c658b0e0b344c13e61a3233c6b8e306f26e6daa217e0bf4a51911e2849b92517a3542fcab16e36c678d71c6ab8494c311a2362948c95326e5f8b71b635c678d51c613644c718d71261744dccb13255b269685f8ab39c284294bf1ae33c464c308c96e14a5f8d719e26e234a0986e181ecbf1422941ecbd1aa17e5b8cf52c24c559ce16e35d230ab0712fc9b94117718aa594d1ce47c6b87392929a8985f14a35467862a46a888e85597e5049b8cf1ae39c35d230ab0a4a321144697e6184948d12506b1565f91d464354a128233c6b853ccb39dc308c9662fc5288ea62534628a107b39c6a8cf246a5aea12532c8f8bd0cb23e61861a26314468a11aa33c6b8659ce15691b4a1566d8598bba3235c898cf24616617a8c92519ea593f0cf1962ac918658b730c4948d0b30bf44c6a86a91a17e558d719e48d5167c2845594b36c8d88c93115a3145985589f30c6a8b719e36c6baf6232584264659566242b4810db54c465370b70ad16e5fab235c44cd50cb11a35d2964d2d0928a11026585fa6e11932c4388f14255894a460b732c9889fa6e284b323e17e898b10ab39c30cc519e35c2ac9b9b61966aad238c43)))
(br 36
(br 87
(k 6 16 0x19623c4989f0b714a62c8d22633d1924636c4d8d708d13e36ca11c613b30c294cb1191ec4789b17a5f86183e89913623c3285b92a494254d532c6d86d942186628e31ae558c48930c312654cc126248ce7)
(br 57
(k 9 23 0x6287397e2be08d14c47a322846a93732ca08a519e48c6b81f48d13623c5096617a33c738b1119142628a991f5946a9294e42ac898144bf0d6598a10ab39c9d8930cf26ca08d70929862945e88f96e1614c4e726e354cb5d47189d92536c2343293116548c288a69ce1713223d850ada142dc828afa714118a717a2da474656ac284738bf0b8a9a564a496d1944a43a8e316246b1a15347c71a8218d5c4ac96d24a8c8898ab0b724a2325e8cf2fc50859a4629e6d8a49ce38d5d08c89f30c5984f98a44c5885996e354678479b638c6242345139d7552c32cb2839c752ac598c511911a618629624a430c7394d14a2dc918cf1ae0b1234678a50d6284b3634494254254b68ca5f97d0c319e8c9230628a273865a821ce508d75d4718a69b6c383d8ab0710f65f8a10bf2cc8989b19e35c0691942cc754641c894919494b287112a182624e7119314508d532c16e5589b9422ba8c9b638d69062531232b885f98911346437887142b097d26a262a09650cb1aeac8618b314f36c8992519e38d4b18931e284929b92625649486d475262564565292e22851905fa324944388a17e464711255355d1290fa284c486584c8fa3a83e96e1c41c85f89a252a19650cf14e628628712c49a8898cb1660e4d088ca52284b28b11ae38c4dc508c5156464db6dc4a51912a3a8e319e29c49892a9a0e41d44d1a3314534810c5144508710e359435c559621ae36c718a721dab0a716e35c4787190e27c6786f17e0b34bc538990442cc50835a32be89d97d63c36d3729a2322346d8e31145349370d6906199629c5b8db14238c6b8cf0b708d4646b92518a5fb2618618a658931ae21c6d8e30cf16e0c6478510ab29420c8714e284359661ae38d4d61d2d)
(k 10 25 0xab032c6b956ae8c513e8c8ae8a21c6465410b71aa4188d0929b6508628d748c2ac9f92339c464464ab08d36c2ad4124635c32ce71c6c686a85b95629c5e8478ca144354508c520c2ad4111a48c6b8e30ab23673aea1422ca11a6185e9360e2598c213632c35cab141594750831341c44188d0a132c47b1a11e39cc507399630ca68b307526c2883d8b711e329394a4bf0bf2ca474a088fa321429a8cf08ca6a474a694119eb18ad9312467385f88c83d9ce4bc5b98626e8993b28235c5cc3795f1ce4ec5094111e1ce35c929564dc6a99638c534db634314254bf11a20c73873ae619e35c5b4c30e732c6da6e5045b8b08558db284a688d0bf39c35d4157c9a84389487e35c4a4bf0db47c36c750d727c718cf14123c23c4d05f9862dc6d8a11ac4946793530629cc54657570c5242fcab0558ea8c9592a60b719e5988c97e5f491a522a6738d51c60e7262658739862325b89f0a51292344d9372fc6a8cf1b638d8d0bf1562da3285112339ca08b8a329c89293115631430c659ce504be8a10c318a10e949374646a8cf2462626d8e35d54b18916663c589b92ca4c4ac9290cb11e28438a321b635c7190e2c2464948d71c62294d1131962324c4929652fc33cb294235c33c558509b632c6b85b8bf11e598e35759f0bf3142cc6d8659563142cca11c635c6783d8c51964dc418b709a08a2dc752ca5fb2608c85b96630b4221c9b9b907213433c6d83b9963a94d2b2226b28b11ae38c2fc678db3142fd295ed2d02ac3589f30cbf10628430ce70ab2dc6a85f99e35c2ac2c85fb160ee4a83789a5c41346097d0511d4b69612923287113120424a948b33424796506b23e23d3718a2846a9960ca464a796136c71ad21192fc5b8cf1b635c7185088e8cf4dca083aa3214236c468ab1c635c3d11f11d4646b8e30cb19e36d3770d630c66b44987719602c530de1566186b9321f42ac718cb0ab16e5984f8e31ec67b8623a4d4b29412322688c8bf44c4c48c94a4a45ac8e96d36a4d438d970ab2c4508b598a6b42c4a52ca11a899290059313723e33ca78771c62fcaf94111d4643153561c4d49194d39c19630cbf14217e35d2314d36c6a8e30590ca2945095618a156658b719e1bc5093724636c6b8e308c98633c5b97ee18a086184e99644c94a324dc918ab1ae38c494db61c1423d89899648ce763419e2dd5f0d719636d370bf1b635c71a460f624a4a88712620c30c9f1352dc50a32196738628cb1b633c5b8e31ae1860d2388cb16e5f83e8a123423c5347b39c3d12517e20c32c59a6e5cc1429198a5f4a08b711319e36c71abe4d40a26185fa3a2dc6d8cf4640f64fc510a14c4e770c2fc33cb31425049b92315635c2ce3d9ce38c6db0eba8a085b97e24aaf82942899620c6b8e308f2525fa3225217e558d51ae38d231ceae8508db11f2fc6b89ba2617e618e30c517e35c71a4617e2cc2fcc305144c254c51ae33c7184c87126c44c718b727c574db4641263d91307b2ace75a41ec464bf16e33c6d8d71c6166284c79253724c4ac81d4b31c623c418a12e28c867a521ae5647190e2c2284929b92ca4c4ac828a320b2584898cf4a42cc6b8e321db71255355d0ab1962c46b913342594465291c629e4c4db0a102217eb084daee0de02e3e8ea0e44a44d2ca1861366798a1421d4628db0b4314389622329ab9218a17e5b8d519e2c46b82f8b336c71b5617e35c898d508a1ae355a118a33c7183a93124a284570a724c2268ca521421c82dd2918a268beaca18a36cb108d15650c6b8db1c697b86b485985598a14e65889a523549b8cf1ae38c4c46b91924a1346297ec980e232d1930c5b8cf1ae36c718b08d70c52c4898c31131bc9a8a52ad874b44f)))
(br 18
(br 180
(k 8 23 0x1ce2fc1eccb2b224c5e8738ab16e20c464558e71aa658659425042ad231ae2460ea738931ae14a2844787b1aa2dccb2bc5508d14213e7381eccb1ce44cbf1aa1ce558464b693b2fc9888f0b1314498a115739d2314a33c6b9161862fc21c5b847c899865f85f99e10ed188f083294508289132ac5891605f96e4583899e29c5886b07411f2265f862a464584a91a2bc50b125982a84588f13aa99372c26d815a5f93a166898cf0b3284232619662bc508871eca093729e23cab17a2c40ab2fcb32dc30c9489311e44ca693f2627393b1191861bc3282889920c9b88c8a62f40e41a49f85f144e7282284cb1ae11a2845596136c6a89e0ab3146782dd1f0319290fa618a51568c89511e186678bd2fc2fc8d0bf44c5083d9ce156498d7028a3211e234b71320f65e88c9560f673873a9a0b72ac2acc32cc4a45b8ab26e2f4898712941eca11aa6586b8b71962b43d9b6398e3)
(br 156
(k 9 21 0x658d726e2fc2fcc30cb1ae5586ba4652dc309aa3247c498cf24635c20d1364cae833cb313e1ce464c30b322635cab0cb1ce48c933146b8cf1662ca658a517d6842685585b9663a9290d72c439c468a128236a8c8d71a30d6629291aac98022264645292319e11e1f4b307b14a33c918b373d5106189195644c6baae4ec8d8ab92632c5ac8988c9411ce1325598646c2853b0951aa4dc4c99619e39c930c34c5b11668d8c31265cc464cb28235c2ad1326e26e7388fa46c98918918a139c5b8cf1aeb1b8623232c898e725213458aba19e232619230c339c5053b12635c30c5b8c51ce354cb61c4f1c61422ac13c8d13a6d833d370e357c38c628bf322918b29421ae44c71b3e16b315411b518a8c8618db16638cd08718719563a8632ca26e8988cb5a2c494b2608c98633c6b8db1c6d58719195042ac5f88ea4614aaf862a823462a228a32cf818cbf0cf2628c862a46232528d71c626e8992964c3d1230d762ca98d525238c898a69654dc2fc898b719e35c6d8e355c36c658cf10618647cbf0c318c528e31ae17e8992964dc305f8de5dcaf8a1a8247c91828a3268c44c65a3a0b346462a6a1c658b0e17d29a5c48e9892b2d5846535113534948db1c6c984653529a36c71b0e1c6b2a961424c4919ce458738b718617e1967388f986c994123233c47c59a4617e1669a8ad2623148f85fa9a594678559ce35c4649ba26e195d0a11ae39c9305106597e0c661a3223489862956284918d713139c32d4161c7189495d36c73)
(br 198
(k 9 23 0x6a9310cb39c1ecab282294679370e70514646793114a6184dc5592930d2313a0c31ce3d8a519e196af855a821863152326e35c4f08b0cf2fc508ab0f648c0b71444197e2345084786b2ac2858913cb30464c323a4ec9197d2fc4691314239c498d70b327e316288e718b4c4508a51aa658e6252196262739411ec6a93719e2325f4a085f99e4c47398629426e5fa4616e23cb313a0e74642cd2328235c48c194c522639ca09861ce2cca99311aa4dc529962785585988c9865f97d282234508e71ae19e8993b0d724c2ac618bd13139c508d514a658e6d88618af32c5f93114e23a5b8b099e21d190cb28447d411ae0c3144be98913e284e70bf0f6918558619962846a8cf1ce898a08d72469d88c8e724a294679231ae49b261ce35c5f93b0af26e65861a46608e316129a6d82dc67867a262a62acc312617e9d8d70e715623c508a532c2ac469b63547189e18a32c508d51ae26e678a50cb1372fc47865a520b32fd1314a142678d70ac1ecdb0bf1192cc6b8559b61b63188f8cb15a234c30bf44c528860a24c4e71c64580211926e658e724624c33c5f4558ad2a64a4c324639c498d71251664c49b8a51aa6589e131464af88f9194dc4989913e1865b8b11ae2846a8598a11ae678a512526e44cab061a6273873a464582dd191ae1666785c51930c35d411130bd4646b88c986505cf11919644c9b8d711930ca08561ae918989ce2464c4931cc7185dd4d36d870a11b630c32c44cc318a284678db4642b62945b9960e65989f11e33cab1c60469868c89d8bd47c2851307b262294cb19e5f88f8a12fa7382fccb2262465e8b118a032d290acbf2fa54c5598633c4c4db1232ae738618a69312fc4989913e0f6558b116e2846d8509ce23247c418db48c6a8cf14ac98e322d4b)
(k 10 22 0xcb1b65346b8b31c62fc30c6d8ab1ae44c71844d6d4dc44cbf17ae78468ab1ae1566d8e30c32fd9f0bf18a18c6b8b31c6284898a69254dc52b2639c1134dc33d1928235c6d8e30b318633c6b94d1b638c4dd1314ae7af625229a558b5966354678a51c6c98508bf1b630c7183d85991e55891a5218636c71aae1c63191314a1563543e8e32359f1ce4585f4a0919196252619231ae2c26d8d51c6c989f9ce2785591326e1634646093714a354cb0ab18a91844c16e55a321ac4f0ab10c9b8308af26e6596638c534db0b12cc5595b14a33c6a8e3047a4a5953729a14212a558db21db10679371568c850a462264dc2ad1919e5fb3e1191ec4652926e26e6786594a534918d51c6c986d9231c6a091614214a8c8d7232618ab11a23e6593728218a29c378c58cda465f937282e78a11aecf89ba262822ee2944792317732c6191f464196558bf164235130cb1ae50b6218a2fc30c464cb2ac9b8a127617e91855a8235c4651364c718929b6398464cb18673b860bf30c5b8e719e36c7182ad4f15a2da8c8e71c62fc36c0c2659562cca6862a4638c294bf1cee795e22636c678cb1c629a186598cf2fc5b4e722c584b89891255b49a96529a156be94107126e898534bf1aa4a5230cf2845f4e71b638d9352c32c154c31ae36c498b31370a12ac6b8db22c4dc6b8c348c2ac918d712529a6d89e38c2cc528d71861868985999e5f86586b96630c30ccf0c353435d2314a38c494db1cc32ce761c2be23e35c71a460f61664988715a1c43e89508f2fc418a14644f033d291195ac4797e23250865afa234465730cf50409d464c3166918559b635c7185f8e344c8b13127e738918654b08bd2b6658db464718534b72461962629497d30c6797e0e62b6534cb10e19e598658aa38cab0a139c08fb168c8a11aa658cf1b65049181ccb716633c12a2751930cbe867a925f8509ce38d930b315b0b7262294464c36dcbe94132c508d519e13130d2314d19e558559b615330c17ec599644c6a85995617e508cf1b6d5889856d1932c508db0ab2d6918d519e19652b2629a4c4e71c645a96ae9d5))))
(br 87
(k 8 17 0xdb1861bc628ab1422fc6b8cf16638c5286586298633c5f9231ae26e6d8e31544e8558cb1ae38c598678db2840f626c5b88f20d1907d1c62848d0c32fc48c4785f8a12323d8588be1626a8b319e38c464918cf4a42aca522c3d03d9061069186a9421426d88cb360db2855f07b23436c6f0c31962f4bf07b1962645b9562788c8c30c32fc9d96b13617e899230de24c4649b89b2261825f8d72ac718db0db17e35c718b123436ca11cc2641ecbf26e53ca18a708317e3142588b30ce7)
(br 57
(k 8 22 0x55818255a8223cc509d96e282618678469863d97e19e568a10c339c0f65f8e744c2fc3b91324a23c738c10bf11e39c9791326e3d8d532c0cb4c44da3244c39c8d941136608b316e2c42dcbf142354a71ae38c16ea08b30f635cdb0b3144b330d1929a232609312861b69292326e09d09a8c8390ea5f88c8a118248c6da3e09a36cc516235c89846c898c33042f92339c07b1651911e50c4d8b12262263894a17e2dc479132322cc6b99e2466aada0c32fc4788ca3e24c464558c52d65989b22635426c3c88f0559664dc618b713a5f8d510e17e5699e17e918a10c11862369892339c23cdb1aec185f86091313617e5287d464304ab0c12846d9231c635cbd)
(br 69
(k 10 21 0xb72cc738751ae1ce3545989314a65859aae48c1bc558bf13e618539620be6d8e30cb1b62fc678d71c60f648c598a51ae38c678598bf19e38c6baae0f648c598a51ae38c67af6d285596229a2cc8f91319e35c918e317e39d5d46c15a5f8b70a52326589197a284558d516217e6285986197e678658b729a4ecdb1c635c2ac13a5f91330c659ce1e8464bf0a232c5596b14a4e89323e619131aa2c42fcc50bf02897e5999e0f66d8e313119648ce71ae158658d517e2dc2fc3d9860f66d8d70bf33c528e3154186658b314e2ac2045596e2c4628d50c30b72cccf1ae1ae2a6919b622610e6192339c71886067a52234b997e2842fd5f1191b6918a51ae38c89830d31282294678558bf1425994d0bf48c718f20b717e658a11aa2ac6d8cf11f16636d231c6a5838c6ba8249438c30cb314a33d190bf2b44646d8e348c33c59919284232232899861622fccf1b635c71aae17e2d62f4475832269b8525375b4136508d72c22fd4104f9862ccb98ab24a35c6d85999e8c8618db1c691af615615633d370c61966b4bf0db1c69189ba262942dc618db1c62ac67a3222632c6ba5216633ca164c1863d8bd0bd48c528b31623542cc6596e33c71a96d282ac7b1192cc378a519e5341c655a462462cc6797e1864645b8a10d532c528d719e38c4ecdb694354328cf1ae36c7184a8c52ac1ec918cf1bc36c6794224a4645b8cf1ae36c71aae1665dc2ad231aa38c948cf14ad28a98cf1aa534719371234a42cd1314abd85594d0be2cc6a8cf14a38d930f432c6d8e319e2262cc6797ea5aa210638c23c3197e11e5046b9561aa5088d0b317e32c6ba5219e234718d75ac5285f91944c11e33cbf026986418ab11a57c6b85f8cb11a35d290bf44c38c6788d1aeb584a94ad285b8db1964643188d1c635c30c6797e2328984a94a29a48c6ba521e82fc450bf2929b8ab25e24cbe86ba8217e38c47a4624a9a8928d7465c306a99630c6285ba3233c284db1c6a5aea16e2466d8bf2262cc2fc27d1930c718d70bf16e36c288a51ae3788d84796667a5a2460a29889f39c61)
(k 10 24 0x2ac5f8b726e4946a85599e08d2fcc30cb1868992312336c6b8e3032c4d04d2dc6ab1a5941d4cf0b297e1c82ac751aad086186197e2325b8cf4a414e4f9b6166588d71c63c8af9410cf28248d8f1ae534438e3094a325985f8988cf1428c86ba461ae438a0a9a38c2fc2dd4114259b620d528435c978e319e5584a8a20fa254bf0db1ae378a091a10e156658db0e2534464b31c6e7b3e1062fc2fd2328223236cb09531c47184a5192cc48d4d64c30ca08ab24635c7186797e2c2e28bd038a322cca092329a21c6b8e373c33c6d8ab29a48c6b8a697e15616e5f8cf14259835ca121c71b6223244c6d9231ae35471b3e1060cc378ab1ae28257cbf10e35421d230a4a8257ca99191c448d4d1c6c98f218617ec98bd1aa33c588539b638d4b0830bf5044948d0b31c6494ab10e17e23c2cd2919e8c892a9a1b638d230ab23248c6b89b9b638c534918a11ae3547185999e068678aea3248c718d746d6311904387236d3724624632c6a8ca2464646d8f61425e8508b319635c71a822d632c6d84aa5211a528e30bf1422688ca26068bf4647b166559590db1bcb988311a57c509231c635c5ea36bd82ccbf0ca20c468d51c618a38c598cb2ac2fc5e9372842ac2887b16e0a2658db13623e35a32c9889898a3236c508a6aee232529231aa33c71a96d28658504b32dc2fcc318a33c33c588bd232899231ae38c284469b6a8827d1324635c718658c51c64649788312f2ac6b84689f1254bc18a4f9562859f0c31b63786b9132fc0d11b1666786b8e3232478204948a52463547185999e0bf534474b3246294988c2a9e22667b4a0688f70c6248c95917e684b28a7a522c24a46a95319e38d4b1af4dc5347189d99e2949188d54430c6d8d719638c564b30c31b632c719130e315659aa22a638c711251c6a68b6a6ecfb9e1962dc464c30ab33c918db1ae2e60ca9296638c31267859a3236c5b8bd2b238c6ba36bd84dccb1b648c598b10bf2dc6a8d71c616644c9b99ec9a5a09b19630cbf0830cc20d7d0719024643e8a090e0e43d8bd2ac134418bf1442fc6b8de0d2354a10a124a46838d2308f1ae9b84d97e1062fc5089a17a898a509524a48d290a78650ea5589f0a20e25f86d94216e41a32d28329a50a20cf2fcb08bd5f4a08658bd2465046b8e324a5586a8db2844945091a18633c418db11a38c50a321e85b8d718636ca08e317d1ae5586b8bf1c6918b98cf1ae4951970c26e2ccbf18644c628a11aa33c2acdb1c6a5aea3088d820c530726589f22648ce70558559666788f0ad27c2ad410de196618a71252dc9182f8b30f66d8659062346b8e302886b1061dccb1360de89826cab33c5088d0a12f46b8e308daee53cdb464134568a513e23c2accf08f13e5b8254c332c0be6593628448c1847b2f4bf09f02b95623cbf14e12f2623b8bf11e6592339c4f)))))))))
(br 63
(k 9 28 0x4655d2624941494ed4114e575531024a4afa3e4b450d25057c510c697850d3749424a9d8b747cbd06f09d50425d5325a4985e82dc9711a5049d87d23e4dc4aa864c996314204e713e294588d51ae33c1068c82c69b84eaba2ba9391f0628d69aa3225e5453b32c47c2a68a97b0ce5749c9574c45687b08b8e25044188d07122c464b727626c3d825c9ba3265a860e232c4ed1f098a7e49d6113f4a48b919494bf018a9d92e928ad25254c4dcbf065af63142cd692621ccaba329689b865a5e5748b9ce05b4a4b1659d532765f89b88b97e6284dcbf1193157d1021192fc5693b4a44a45fa62136254608b715a18aa986b0144a19163889b2762a65b97e27694a3e1190a893f1c43397e9b85f95a928464bf0c547c94966919860590ca928928c58c50fa20d611254c4a499624c9184dccb284a984dcbf464599560a71ec8b8659561292fd2504587b1c42753124a20413722c4d97e4644b98a18a5584aa520d21346704fd314641c48106294925c145314dc0acab32c4a4c130c494464c324c18a18a9b986196558af2462549913e0e2528968bf33c0651963d89d12a23c3997e26c4189913e24c4b8a12b411f06c2329485a13723a6351914412e948bf29a4b52507b18c6798619e528608634cb2bec988f2c61cc45956598598cf246588a689915d25c25c25d2930c4dc4dc8b2b69185354345ce70ab3551313b29e0ca47c1f53f0d72c64fd412d64bc25d4f0c14ed531362a62ac9d0ab45c4b4918d726294825ca7a5e2c68cac26d8e3)
(br 72
(k 9 21 0x53c20448d310d214a4a84b5434642348ca366189f1361865e830d232524b4ab0a89190a7a32949865844d89f17a23c55a4a5f80e64ec4f86f039a4a4ecbf0ca9b848c4b11626d1f09297e4088c88346cc3142628559ce33c08aa3e5b83aa625f92d14b12522e9488f464464931194dc4545e88326e4c88b84985ba7625c9b86b494ab0bd1294651b094a325282b4165254dc40856a8225425c6510692ac217ea989b91a14b2525fa62041a4a5f8c550c276b0a5a0e629294894a4a0a74dc8f9531375ec3081324b8e662a968c83095626e4651b30c29c5b9aa14e53c53d2714345c5f51b39ccb1ae0f645c4984b4cb14e1022da348bd5a4458cb0f6288b4a925f83e91a16615a2b8c52368c98624a1966195604f3145593217e4783d93e1291868c94a24653425d1729e738478ab166588d519e898658478b70ab32c6512d53cb089b0c512d156658a7186186388b725c29c4d9611865984d8a11ec10ea79171422049195a29e4fc3da326d8e3)
(k 10 25 0x5584ec9289ba325f91712913a738ab03da329786291f08316e2343d97e09939c9b1021312fc3291f4a45584dcbf0ca2ad2548c47c264c51ce53852c4a97e26c5588d2ccc304e89b2fc4689911e2841ec6094e24c4a430d2339c15e6181c4c32fc464a70bf2ac5288f14259873962355131ae092a960de31a508929569789b91f4ec1c5172f49889f84681ec9d2bcaf27e15c3788d4dc33a965044652d14e15e20d5313725a9d89d9312fc63d170358732fc3e86f12629c46a3e61852c832824ec8b8a191a17e4a8ab0fa4b4b708ba324c4e7055a966a89f89b1ce24c4c8619563042bcb30bf294508579aa8999616635c32c6b931137194618a720c26c928a70a62f4a10b326e4682829d8de11a618a76145bd7712d18226e55a9e58435c92963464db1c61362263d848c3898a2341ec48cc507b11a8c85d2fcc3123286195630992c46a88d84f9864b4b70bf33c29c2054322673855858a2607b2fca78a724a3149f91725e1ce11a5fa260bf3153b30c11927429c8d0a72644389f30c1565f94f2dc8f89319e8d8ce18a234509612c653cdb1ae22639c2fc29c7b23e2ac23453a262544c8c130c30c44c73906254478b113e6282265f8a718261a7613739c9b19e2dc4984683897e23c5089b2cc6b83d9b65788f8e70575170a5a6e7393b25aa180f69da6e4652525e13a17e8c85fa5207b10e27c9b0ab18a4193b4dc5746b071232928929669182964e8a6a6e4a4bf15a8f98624c39c2527395e304498b308b09531453822cbf2b40e25f9661027388d1232645585791927e39c7b1826188f05f2f46aa2635c07b2849b0a114c3c8a70652346b8b315a584a79b61b8e355c30c898cf15322e738931ae2d614356cc31131ce35c598ce1ac499532460c530d3b64c46cdb0c322633c30ce71b635dab09b16e50c9d89318636c6b86d966b18659231262cc48c8a8c51ae29265af670c5ec6b9b618623e5f8db4ec1365f8cb19339c6a8cf44c33ca193b24639c35cab0e71968a8538b312630c44c7393654cb586189b48c9d8ab1530c550d1570c4a45596b36c2846d8ab1ae156598c322639d630978e732c5b839d1330c234b30d72ac2ad3b0b736d7b10c2d635c1ec9b2b632c48c61a862829d893166c986192322e4eca0ac611e6d8498b31862ac44c314cb0c530c52965252c986b9193424a462925162bd8479b6968b185f92350c30d130a117e35cab1631b69daae578ae86aa2650ca091712632cb28559866849d8b125211326e6588c98696848c8f2526d86193b17a2326585fa262765389da822c24944c55d29e45cdb4fc286658db1ae39d151cd6900d6618739964ec558b317736c196a18c32462ac4ecdb1ce9f8918db1ae39d150cb18a48cb289d9862c49482cccb1ae23261a5a2be65c8c9b60e732c2acc30e729c4ed4117a2b62a6a793b36d3f05999636c6b8e7454730c30db32c6b86d9661362ac9d85599627653c8b9b69f8508bf0c52ac6b8e745435430cbf1ce89af6b489212330c628a10ab2622c462a2639c678db1ae4586e38d9f))))
(br 76
(k 10 26 0xc30359230f6578b10559426089719e8985091b2ec0a12ec8c8b71029193313a2c42dd1b2268f8898ee22a1562b62ac4b9864a5192be52c0c330455a322c4afa3626e5d88c96e53889849cab3045b91e03989f05cd430ce9b8da55c1251cd3717cad97630655c48a529188111e2ac30c0c628a8b88b2bc4f89148c4095b15689847c4f9762ac61a36246464b495b1864fc8d8f62862eccf08d91f2ec6188116e2bc3f88f1568a9362663365dd2d1262c409e9ba3626e4183f80e47d1a507f4dc1fd274b445c2f07d58c4ea262dcab13723626ea196916e5d81fcab0e22dca18831764b8bc8bb15613320cc346447c2d69b94311947c4fa461dc5393316d13a25214e4e94319e8c84e96e46cc309b2044789b89b2ac09d1025791f48ca688f13e29c1ec2895607f2ac9707f25267a267395a08c90626e1455051f39c2491715623e63a4628614550c918e715a2843d87394e53c4b8539568c8608e72668f855a6e31d1b017647ab631cb3863a3e9196129e4cc53a4a0512d24ccab14d27c3d88b2468984dce712f18e559622861370f645c428fe3051309505f49f1625944dd451690feada5a5242da0e52d53d132ac1cc8b08f25c49ce709b464cf03da7e2ec25c67a2650413a4b94e26c2ec9fa3e07725c25c3596b1629f8371769b814e17d4f23e2dc5d89f25c3d8cf16c09727416c8995a1fc2ecb7236226589069184183d817d4524aa192309d2dd1923653c3b92d13613f2c42492313e29c50c5da3226c4651b4dc12529c3d93a8991a0a710606b1ed131fcb787711903f2ce52c8b94e1351ac464a729614c4da269f89b8ad0864f94f09789794e1289b8771fc9709ba7656d1516b23606e9d91313307b1fc9b33cab11f2261020fe3991307f4dd2312345c2ad2f23628647c9fa6673986628eb0a70979175cc136a592626e9984dd5113645d1f12f24a45d4309f89b47d490a5a2a50c4bca1aa222a8f88fa925e54f28422e9293744c22a2965d5630be0534b49712d4cc75a4a25ea49432dc0a70fe398530ae4b80f62883698e978930c705954c1c94545c21c4bd51634a10a105f0e4711334a41269f85907b56c4b93a0ae1cc254c711e2744cc4e8e211e5584a8ae9062c82754311e28650cb191a5049792723a56ca9ae61bc2be5053320d3f04898a1c43ca962f8af8a2a8652c5582c94a2b46d08f2a628624d270a18e2978978a5a3e5684f14109d4bc3155345c972dc2742b4418cfa5231c4e82798525cb70a52ac368c146c1cc2be2d8715444e84fc2287b28493252898eb46418a2bcab07d09f89d2de4b4a717a25a5792e0fe28226c9a8fa18b4bc274af52c1f4a5a6615e89826c468fa9695618a2bc2349494e20c4d8870fe2dc954943882784ed3722a11c7f07f07b4949ba5a156978830be2bca195a24a8f85681ac2785388e15c5b94a21c4fc7f1e42b4244a516427e3f89d3142742663f84722e1dcab15e46853a3e16e41852c41a7e0f25691b0791162bc4e94a27e628be28614f12947c5b68c5ac8998a0e6488a18591fc9709f86e03fb1624c43a662f224d131ac8d92f0418e6a185595e15e8f9823ad1930c3360c247a320d41dc9784f0c644c8b828a36628978fa2ce175464899373155f0370734bc314c329e08f6e436a26266b089722a2328d8478c552cab05111e58436897b1a454a589749c46c4543f9564d81e41e4971269385109fb163ad190de2264d96715b27e5b49c94d22a5a4c52b445ca98b4a7e3acbb0811454645d91b0de1b44d8490e65347588f182a189389f840a4ea191b2d2286a68929494547596e7399611f20c2b420d190a54dc284ab46c2929da86232232a188c90e24c4dd3b0975243e8a195a26e5599615617c14a8c9061c40528c85895a1768d8714dd231d66b8e3)
(br 96
(br 140
(k 10 28 0x4d98a5b8951422946b8cb2f2544bd87f12f13f0b7574db24e1b617a2dd5325e8d86d92f1ce49c36d1b50c17a47ca9996254bc88d9ae54462a823782a68d867953296a08de4fc2f454cdb1662dc4fa3e1b6938a615b08312aa28652da574b707339d231d638c898598ab136284568931412fcb69132f215e284a187b10e2ed6b0bf1ce9185992908d48c5d9131422b4a8aba11a5e8cf1d638c24650d5d2da1668f93736c7d0ae8b1a925b41955904690e23c714af0a127c558791832545dcad514db17e1562fc16627d451b6254c5059294b70b728255d1d0eb1967385b88d1c65d42ccaf2da20c758ad2261b6628a289b2fc738428a29b638c7385d2ac3ac1065596e9a8fa09b1847599e07f15e6d8e32f40f64bca99421b6508db2ac4687732c4f8950512b4284af0a14749a8a519e20c918bf1ae39c46cb71d638c6f09487592a2f4b71265ac508ad15e46c898d719611a18a5b95638c0ab27c1ecb6b5a4a4c1a8a156292439592daa98d705baa6a78949591c6c49b611309f174579370ea23cab24621c254cb1d67387599e29a6619b043a8a24c568ab0b327d330ab03bb369b8a226e9189ba5e2b25152936c2342acb79272f49b86d88a65865a26196738eb0ab2fc1369189112a50c9483e848d451b650c8d17e0fa53c6da52114b31762f47596e928658514559360ae91a509964bcdb0898ba5695302348f1366d8c51965784d4ab27c528126b79530ea5f448850a8a6587d26a0ea5289f15e5e81965148f2f43e89b18a2b473976126266558cb2fc0f65695311a27c528952262fd2919e08709b2ec3986556c2f94312a36c4996e3ac71a2e05d85121c4181d4514c52f28d94f2ac2666592673825e156bc95306d0654cd5132ca12364a43a87d2f439c25c4793114226a489290e76342724298a0a25691d0b25587395e52c45c498ad12a474cb16626c5da260610ea1561d44d122658ad0d746c9489517e52846c13cbf2ac4a8bb1362f4b71d638ca702294e027cab2dabe85944c21c29e89a524a84888a5985382269492a5985a19547c55847d9520c538b317d44cad05442d08a9281e495574be9960ab15a21c9109132c1f46594e16610e2cd290872828d92a12222b5a09532c3ca3a09995665815ac686f0ee27c4b8792ac4d15e0128ab2440d439514ae87926a5980ae27cad26e3c939282544ba8650fabc824c7d18409f14e634ab22e2449ba264744390a2e88f8970948ca47c438ab26a2142546b03f8872548e9350be3087d04294b26a5592944cb30af24c2528993e2dc2dc9b17646846c0e4328578fa0ca46a261e4b31790558fe5987912626c5384d32cbd0488a18a2a3e4a9310ab26e2c862c8b92a23448af26594a38cc3)
(br 60
(k 10 23 0x24612a36c8f9962fc6b8e314a2c41663e8951c601d27665873956354588b31ae2666792312336c758e31fd5f09504cd131ce48c598eb1c63fabec483f94104f8fe9b8cf0ad35c738e30cf1aa5f8618db09f39c598bd14a2c4538538810bf4a5251c631a862524c45082ac478850d42ac410fa284e70bb1962842cc7f08119652c5291f08e6195a09114273848af2524988ad22a4a45297e1132ac8d1c69a86b8cb17629c9289f1aa24638cc30ad2948b8cf0919131ae38cb111a11a3e9410db4946a87194a0c64a8cf5b45b45b5230fa50448c950d74c5890a79ae354a1020cb111a6d9411d635c5d856a2629c658d51c6af8658c316635ca091b23a38c898508db47c30c65a520fa1aa438ab1431bc5049f13333c38cc34dc284569131ae38d235ec0c22ec758409132accf2da32c8f92514219e5288d2fc14a5687d1c69a9360952462944b8931862ed1f11b0bf2cc9b1412ac5396e26e29c38cab17e57c918e722e262a08ac8ab49457c918e728229c504c316ec38131250cf18636c6586595628446a6e22e918e758c282bc96b252252d29412b238d170a62823e88bad6488e48e34541c6378a9a6e12433cbf1ce1c6a089a8fa2368aa9e18439c9b8d51b69287189113e61af62462c6618658a692544c494c35ec6d8e31fc9c82924949d9231b64a471922e48bb37a27644c505231b638cd58fe5bcd88af8659225ac32d3b24654c35d591b638c5bc2454f29a2465bc9d8db524a98568db5645044c5231ce36b8661c5d91b06f09730c44c98a4639c35d411374944ec899231b638c7f5ec48c538d74a5a50a4af64e4a09250d71c64c4928db4dc504bb13148c44c8d9ce1c61c65f892a822629184892314e30c6d8e33864b8e761d9967c30c899251ce36c71aba1235249896b28245c134a0a722345945387230cd09250371494dc73941184ac8598d71c65047388d2c4254255492b23a852cab1ae94a8a0bf26e48c73a922269485f91318636c0136f4a6a965ccc49292ac918558d5524a08e71c6ae850865956156a288d065956156a288d1b4ae8bf0d71c6918559ce505390db0cf2ac1b69bb3e30ed895f1c65745f898a46156738a4a821b8a293922639c9188998638c44d291b63fa663ad27)
(k 10 23 0x9886a8b1102245250a125c5682f52504d9374954b15a294989961427386a97e14e6b8e30b114214e5b8e71c6628b2ac93511a50414808f50432d3714f36c679421743a89b16e3ac658c352c29e6da6e1428985e8d5494a095608993659a460a12466d98a05ba466296238c2cc4f9372262ac6a8a119e5f85049139c3547186d88308d2842dcbf4cc2dd4119e14e184e724a17e354354db0b739c678fa30c951242f56915a25c3d8871062c43a8850b119e24a5e8451aa1d42c46a89720c6507d0f54b12a1d636c628cf08a508678d51425f84a8bd09709733c6d8bd19436c619064cc0ba56838cb117a35444c4d8e330c652ac1b43d0a72853708f936284568c50d52fc71a4616e2c4e7165490a88e717e24649c8a9422b4514a198a644bc8b29451969b94d1ae38c296bc8e72461444dcb7b221ce2445928a28a17136d37284284d54955923a24a4dc718d723e62450a824d445c1bc36c7398a2868b88d0b32dd33056a8a38cc32ca22e1133148b88b9ce29639c6311a2dd330c51865ad2354415a39c595235142a8918c62355d0b296d2ba9194d5644dc618628de0deb28b6ab25748ba5e11f1ce4dcad0e7314978629429a83151f18632c6b8e3142a091d01bc7f2ac478931b60ab1fcbf17650c4f89b87f1aa33c7591309a11333cbf196508a78bf156598658559ce568508509ce9a8739622dc48c5686d8812ac6785b97e2c4c54956908504b95a38c5f8b318a1221f48f1ce24c2ac8d53c47c678e35042ec898e71aa2cc658eb49433c26e6d8fa4946a9412841566d8eb19638c3146797e18a32ce712f19e4d49291f226354a14cc32c234971621664883f8558ca568e330d491a41b644c7185f9372f25744dc7f0ab1b4739235a426a38c9bad239cc30204296a4918a10fea08b493118a2fd170ad1022544695d09529c6194124639c0fe32942a288988ba4629c598e318639c1446d91717a2346a942ab833ca10b318a29c718cb15a558cb8ad2fc1562144d14b14b18c5b523284be8370bf505ad0b12344dc48d1f1ae38d6b0a119e2fd130ad14273a661c87d0fa30c8b852c651bc5743e9061171fcab0c50ea294bf02c545194150c522a14b220fa2044285b8d52557d07a2da288288bd1aa294429420ab0a429c3ea8a28a918a2a2e052a59791b416c2ca398b284d1422d8b126c5b4751230942fcb70149361d4589791423688ba6a26e48cc51231c636c2c4c322e3fad224653c2ed1314f36c538e3186ab8578a526e2b4538659232845a42041cc30c7f15e329360fa1e8568c529c528510db284ab0cf1aa32cbf4cc194e716430ca288d18a28452c3e8718db4dc738c353c1f44dc618e75146d0a298a38d4112345c1f4618e726e186918bc8a15048e9175a452453cdb2261ce618e355c10e24c7388d07b2846d0428e32ac315231132fc24ce70e71b65086588a1566186e0da44d17039c9f0da6286794224c5286b91a18c2925596e06f2847388a1ce618b60e715a368a11f42846b9970c52b42b52328238c5f95e18a4d433cbf1aa1b638c6f06f1ec2cc9a8e3504a18630db2dc39cc308a45c731131c632c6d8c30cb39c7f4cc691d69c817a9299615a2149188d104144a716629e6b81942099e5f8428810329562dc2e8755a44884a91a98815a44c30ccb16ea59562541940fa25cc332c36c598cb2b53705888d15a5ccb348c5388d8cf2fc2b4d70a426e11a659132ac4942accb194538950899369188d85d99e5f8d7124156658ad09716612e234cb4dc495230b499e5f8d71a529)))
(br 88
(k 10 27 0x2da4b4419b644ca886d8a19865688f8c622e2b4738bb23c17c44cad4d415a898710a6598568971ce5b820c2b4c348c36cab07b44c7398a35c6914e58498ad20568b7494c30c339c9683b89b46c46c8f0ab2842ac738a12ec24a5089d8c54dc189811222acdb09b846abe2dcdb29c7583d85698a4b4495372cc53c6a85d8c31b65685696611b4dc5b93b28630c282929b60a61b656a4639cc51a471ab21aa2dc50c6d92318626273833c9b1ce3ac5dabe11748cb70e719e24a31cbb1869b86d8e71dcad026cdb284630db1d63f88d8918ab12e1fcdb1d64785682853314ca78558c230cb30e71425384d87b2341360fe4dc3553b16f45c31c968c65085988f2ac1c48d0a72dcdb09730c57d1f1250db13e1fc558b318e5b4a113b22e2ccb711a91861830d352be27c3788d14e23cab0b32ed130ad0ad50c2ad1311e73ad20b2a822625595d05f4b4a684d92e1424b47f0ab234db16e26667845ca12ec618eb22608f4ccab11619c9b0b249c9a8b72864944689706544c4b4710cf2b42aca123e5982b4c319e3ace75e447c9d8ad1d64c4919ae38c79036cad0ad48ca08928a10478c34dcab31418662a260c326e48d1309747c1dc62a821424582acc512eb9891a4a598d71a430c758bb39c5382ac5685596631411a5598647c71a961361426d8d70ab11a2664da262ec7184691f009b2347b2ac3889119e628b344c719869b85087594e1565985598a38c8b0b30cf44d250bb16b0d52acdb2263ac71abe16630c50c4d86f1165ac9b8c30618ca14256a3e6282bcc315a2ec75a260caae8d71c69182363893644c478ab03d2b4759ce2c89982ed231b656891aba19e36d4f0ad47c1bc67a2618409f4dc2869ba269995d07116e2344ba961169196622653836c9b867a6650836ca14c426c6f16e23c2865094e0852851f50446ca18932622cc7592335c44c16691a3e618918b349450c9891514e3069186192e33c759ce38c7903298a1064d81ecc52ac478a106d98a16636ca11261b6558eb0194c548c5598699891847923315250eb1b60d511e558559b69b87124a2dca70b32622364685ba460de8f88d8c20ca538ab24aa080be618bb2364d8cf1562dc2dca71d6738378a0a626b8e31254906d95a19e266142a78b7067a8253d4336c758de28629e56a2e09712f26631e9184da6e5084b96e6d88d08d2ac759160ee6184b450d410971429b9b6156568b71d6538142919b61dc8d9371868f825a6795a5449a88d2468985583f93f19e6189194219e0e250c33ca109a19533504a78389130b226ca485595a45889838ae65380fcad16e4c51f2cc5148b859a661bc4184bd2d0692ac57c969334dc5048312e6d84b8ab30c1a523053cdb4dc918ab164514998b32462ad3109fa6e14e2352d24630c4909b94536c6186192e8f845c59923116156a790a23c48c9b89f9562660da5390a22cc30b310625cad05b26c0725599e8998a14e6b8e34e43ac5b86d84ccdb2364d4ab24609b48c19e61a86738194cf2468995a16e186739131d650ca709712326c29d1309723436873a6e29475a3e2d224a18c7925a03f986558470b225c539250c6898898678eb1fc9189b1945b856a3e234b30ad35d29)
(br 72
(br 140
(br 91
(k 9 24 0x1069391705122e6286186789f11e1bc7b0f247c5389491726208f0e63d96633c0ea24ab89660ad1ed1711e20c5eab65f828a418c711e33cc512d3314b18607512e598bf315230c509481b8e60ea4796633cbf15a27c528a722c45c17e17ea49b52da17e3892518ea58a70ca30cb324c0750be24c38a664946186319e2525e96629c56936023a14898906494624a995a999665f92f22e29cab0a7867d330e65e4a98a9a9e33c9196624e53c931291315045154f24633c9b14f19e3785294e5f839c4697926c4a92d1061974cc4dabe21c4c54f0b329c6798a0a717e6284396648c5292930d1b14504d4a2a2ec586d1cc1864e8b664c4596f036a8a28a9494147c4bd630948c7494beaa211762c368832e29385a52f4b4474a794129254c5a5172da31a2ac6391713653c4944eb1630ca99294d45852725a22e2cca1a8a2822929493f25e8fa96049a7e45d7328e27e56856ab60be2fc7b03891a1e5310712f42342747b15610e2ac949660e25e8628da18a9883a0a708a1bc8e84e84d4a717e2c85595a0187568ca52a653ca388f0fe4bcab0ab22e5dc690ab2f43062f91a11e4bc8f94322e2d89791f07923d4b07911e1fd870559663283c88d1bc2b4558a520c11a988a50832ac4797e1b8928538615e41a84509a11e252538952945e89303791e4a4750a763414a2fc590592cc9d0b0af21d4184a08bc8f24e8e228624c398a50b61bc45cbf1360c21a48b92f2acad07508d18e23d3f315890a896624a9f97d094a4aba85998b1563152d12d286528c5ada1668f931145330870b35c42cc9893312d64d9d32a2a6be98d0da63ca097518d0c5504619334d4a4854d3361414a2e65b53154cc59493b2166294c6b0a31a312598a51b54512e8d99625a4fc05b0f63c86f0598f29f828956a2a662364b92f2466d8eb)
(k 10 26 0x8f16623a9195646c3a89d09a1661fc4952314225c7d0b322c266266559660b31ad230ad92329e3e88b0de8d85f12e0f65089d26c1ec7102464e8e25991709a13f1c48d98524625d1307521412451d130b346c7d1564997e1421645fc1dcb305315626cad8f62953309a93a2342744fc36af210ead94225c0e44689d1651709d09d12623cb314a458979170590591260a6268f61422886d2529f8498ab2cc22e2c92e9299612a156236308308bd2fc4381f4bf4a44a8652cc1845f929144529292949885715603f4cc3915b46c4a4525451454ccb6a46145144528b31260785152305d2cc9693514a0e819cab1fc14424c05b174ab1fc116558a259a261561568990626cad026a26692945274268a2979294a897a4c45397e09e318ad10e388429290712fc970ab26e52c4d8ba568b21f489943059c7f0d616cab11c8d923254b31a43e8970278fa1349b2621452911a1c41fc5e9290bd1c44694a0fe2543e89312e2941742895a2343884a13625a4943f8358ae5585123a1c89f8528b21330e4ad0e23097e4bc7b1290432b613d332620bf27e0ba8e8b2bc8952ac5e51307f50c1fc9d1ec0fe5582da2c8770de99af250cbd09d29c08a1644e89511d1c4bf11318c11c5386313c14e5f8ab4fc25aa1a5e52811c5394a21d1f1530fca18acb1e3f894aee49ca5913046b0e5cc419371332aca5a9e46c2ac49420d292862c22751d26a3f94b2369781e51323620c6712947c14e9f9271260fe030a5e3992d07620c359561e428a494592c224cb99351069fa6626e8d828a3e4388d8830a51062b5291dcb3059a921fc525890822968e92e6598603d8cb0e62544e86f0b22888d21c4b89b13e18c2141cc1948d0ae25c9191b21c2744dc6926a19624a4e91ab884dc870c646d952cc2351706926245cbf31446c46cb32a26b8eb1c62a61960cb4cca189f11e59853d532ee30cad0a745c504598cb47d450598468f62b44ba8a8d89b97a145266598a2ac61863d94f12e286be9bd35e64d2915b07b0bba6627c4796622cc3a8a25c5144ba3630c4cd4f4b456c2ad4f27e9792336c25c1961965fab655861d1b0658c51d4504ab94f5d5334c424c24cad4fc44d231d6738cf))
(br 148
(k 8 19 0x15603297e22c2ca4a618164bf29a21c5394312e22c2ea5393130ccb14a2f46b82388988f91a98817e5594f234759ce33c6d8bd49c44c6792d24615623ce717a35c630a71132ac61a4e98a268994324e99865a762264fa6e1312ac49abe13b30d1f098889a4a61a460ad44ca525a2f4678d71d61562cc919b63f86588d92311630c47855a265f91f0e71d64f8db0810ab36cad0c32cc1ecd719e17e5e936057c98845a962cd3318925e55a4a49c2fd1732c57c7597924a196a19ce11a8d89d8a7a362cc18652428a65a625f89b16617e8da9636d1f0a497e23e11f29a5fa622b42c8bd4948b93348c32c46d4f4b4b7)
(br 164
(k 10 25 0x1965992336c719251ce33c0826587d18623cab0ca25430c5598e28432cd500fe6a956175651ce36c2acc319e5682cc450e71c633c38cc31744d05e4d52ac9284a93b30c73847871a76268bc8e757c08e618e70fc2ad4d19e5f86586a97e33c5389295a1942284d2dc5e40b349461af227cbf16e32c6b8e32f414e638458a71aa5f8539662dc2ac2fc9196e1165985b94e0bf47c738e35049517a3a85087585095636c718de15632c1aa4a8eb09a5b86515a38c282919b62986d94e05f97a29c658e2194568569563ac7189530c29ce701c95627c7d2742fc5b8919b6494234ab14211a7385f8db1ce3a8569ae12528424a65a3e5e86592535471a2a3c8c5022a5084fc8a942a099627cbd1b61b69183d8db1aa4c4d719e136618951c631411a6286298632ca796e26e314a70638c332c32cb31d613326cdb0cb2dc13489831ca111e48d251865e84d9ae38cab09993e1ec4984ccd52ac354354559411f4a184109a30d250751869883e9251942ac35417ccb0bd44ca10ca10a6191a046d130ae4ec3d8cb1d65084e9865e8a70ea2766a8e213630c9513b3146783549506531446c8d04796632c558c34c412a8f89a196354558eb4fc5e96e5f846cb70ba0f61f4ab2463ace71241565f82748d07d2ac2fd234c411a65a4a25426e99865a4a1f46197a22617e48c4396618c9298a1566b8e3055a6e1425e8c5186186919b604fcc548d1f11629c55846a4a5b8cf08eaf229653c53c2527e25e48d6b13f5e56516563453c6c491a8a114bc93523a4e8658bf0a72dc4e8bd1f409d2da5593532c1f52304a3ac71a661963ac91a4a0ab4ec6d943454d505d08d32c4d8cf08a2dc759ce2c810cbf05fa4a5b82b4cb39c6b85b9aa284678eb1c626630cdb09f91a0b22344a89f2fc4589398618c63850a6a186568658c3044d3730cad0c21aa33c9a9421aa4582c91e38c7f056a4a39c9188b0cb23648cbf2dcab01d4bf2dc9789f10e36c3b8ab2260ab30c308534c347cad0ab28244d2514218646c48d131964946d98a35c718cf2cc69)
(k 10 25 0x1370bd15f1aa558b70c348cdb24a0b748c25cc33143152d1d66a93311a294598b715a0ad4b44ba6222c8b93718626e3e9430d51794dc184b72ce2f617aa89151794ed2d22e1854dcc32869289698a6585585ba662344d94f22e3ac598c318a48cbf06da6e4fca19312763ac919ae38c59564a0935053cb30ab32c5b4ad091942628bf04dcc332c5e4bf14233c2fcd54942b4d71c6ac8710b31ce2ac6a85991f2dc36c47c67a261569791d07f09d19e36cad0cf2dc46a6616e2fd4112319e628de1c635c47c9197e31433cb314a4585f89514a1c42acad16e33c71a2e1660e26285996e32c44c0713156d16d2462c97e5e45595a38cc30ab14b32c48c5b8b2352738b792d18a19673af209d89722e5f98644c478e21864ec918c50a695a4ec4589710232c1fcab2fc4fa6e1561565b9aa1aa508eb19e92ad23482b40fa599b61661b6459ae1b68b8919861ae538bf14122a4cca28ad2be52ca68bf25a4dca199638c2824dc9684e96e234508bd09d354cb24692ab21c49a84b81c8971666189f14208d36cab07b15a29ce714a1b66a86597a12d23e539252dc17e1c9350c62345088f12517e598ae33c2be4b49b8b3125262898db0e444ce71d61d624ca08b319e2f44f8a707d2349b8a51061b65081ac5989b0e40e4a710623c0e4a10b2194ab07d5943ace74cc7f0618619561565b99646c2acb31d61662ad130ab12e6d8cf04dca0a4a50850a3a5b4bd1340de32c33d370fa5582accb504538bd06a8c332a4dc8e8eb2dad2867aca34aac9b91135342b43e9254d4be88fa825f816638a624683d8b31d636ca11252827393a11f46c56898986494508a594309b8bf1421045ea4aa094d26a14a354ad0ab16e9889d91b4b44b4db32c73a2abc81ae166328cb17e149b132aac96b0de17e8b9411a5584c484112a3a8658c30ad594738d51c633c0d52ad251b633c7393a053584750bf15a2cc6a8e34540fe4946788f2c24c44c4bf2ac3549f0a730c23c3f89519e598a114a2f40e4ad0391b639c678a115a3545e84d1c56d0569aa196738cf0c715a2ccdb1c61314cc898899aa0ab355230cb2cc6b8cf0969966d8e31fd5f02f46aa969286594147c15a0ab4c53730c9684e9421d51309897e226569ce9a8194cb11f22656841a4615a6d8a11aa35c738cf1c617e1b6468328e324c3a89894a27c508cf2cc27c4945f9425ea8604cccb28628a9d825ccb5e44c4a0ac222c4989b13126a50cb69868f97e2ac2b45042cd332ac8b91f36c2b45fa461632662f25f98d25a4543399629659923494b75a479))))
(br 148
(k 5 17 0x14f23e2f44cd370aa32c3f9130bd35c4e8bf2049395126a4645288d)
(br 80
(br 140
(k 9 23 0x8b1e44691b1ec1c49f96914a25c8d92633c0a511b48c710ce27c4b8388f65e8ab0f22149b0c25f8af11b09d1161165ac9f8d222d7713604a2bd8d0612943c83d91d2753333c2b4c704993a46d2307b44c429660a50512fcbca3644c539761760c630923166544d718a08d22e27c8fa4626cbc846821ca72ac498450d25dc918971368d951018a288790d24e4ab03e95629c3097ead97712622e91a267385284e46504531a24c790a21476344dcab22e4946d03f95611e9783d90ead8388498499171b44914b21c4594a28a1e49712f07f16649887031a8629621d3f12f1fc1fd130af8a3ad24dd3f4cc1563f83f8734bc459663d83c92e4e8379251792ac25c9d03d86f23c2748725e235171641e421c4b8630de9f8430a225ec684e92f2cc1fcab0e42ac6388f0de21c1c86b06d15424c09026c7b1343f88d10e2c89b88f28a31c2cc591430e40a20c87f0d61661ca663289783788b07249823ca545c294ad8f6388474928ab4fc4589716689aa25e8c511b184cb1d603b8a226d3717a22eae83e9372821fcad92515f17a9791725c4dc8d1410ca1cc14545cbb23c1b4c70c7196087514c529c54c3687b25e25cb79371414944dd2d2f451453d252ad3f14b25e25e4fcab24a07b4cca0a6e2da8f89b83d95a32c8f94351426e9f92f29c47c47d4508d27c97a365982cc6388f1aeae8adb2a2dac594316f18ebb85995b58c9b85584cd594dd2548cdb)
(k 10 25 0x1331aa05fa4a5ea263ac0be156b097e25c5985f8bd22a6591b14b2ec52a6a0cb17e5e892a262948ba8607b1fc6593622a6b89295a17e44d6d09ba5a22eb295d36c07f26e4cc5da4a0ab2de92a2635cbd061294568db1d693845cab1432948d8b32262fd3108d8eb204638bb39c0b30b34953324608ba26679565e4b693b1d63f8bb23e15e658544b294f2da388632ba14f1c45d8ab1961ec32a820f6a29b605faa231c969aa2cc8d08b97311f53c569b64ec918bf12d26e275131aa3ac6589f50c12d2b433cab36c9191f2262fc6598a15a5284193326e9a82ac092a6a55a265f9aa4c45391f1762cc13b5e4968ab58424c5593a25a8983903da6652c2669a9aa50c2ac9b22e9293114a6582b51333c07b44ccf23e48c5d8cb26ab28928d545423c14cad2da1c43f8d536c790498cf1a426a8995626c759ceb482b426cbf46c758478af14e2cc4289b15a6d83c8569b64b4678af14e3acd514103f95a294538af1332fcd50794dcb6855ac24c4cb12d12716626ea193318e07f32c8b89f1565f923494bd09b1d6738b092d2a25b436d3111a48cd705583b88329e568cb36cc50a702cc9ba6654c9794b22e65892a8646c759232f426c26c26cab23c4cc3d8ee1852ca9190a26ea7892ae627e659b62b45f891898a363ace713129436c7599e15313622a4953b16357c6d9961b6919431d66a8b2ac89b92301b4612acd7226021d3732d1f17e0f689853d1f35cbd0564cb25ea5a4a08f85592f23ea588f9666592303d95328e24a9189f44c2cd1f2fc32cbb11f26626659a6e3ac32c2868aa6e6b97a4c46284d84689b17a2ec7b09197a2bc5f1430a708d5055f0cb2f4b318a6d89216605995611348c9289722a4997e31c7589a8a0a4a44c1ecbf11f4544bd3732c48cd72f44d8f20ad26612ea79b60e235c33ae62fc4dccb2264946911317e5149f97e21ca79272b61cc0f65f92f52cb9826e3f87932c45aa6544ab09f0bf2ac9b93650c1372aca894725e65a660a9b3255824a6e50ca895e0352ac29c379966384dc0de4d93a24e999512fd230989966b8979372466d8eb354226474979330e208d966a1a823146911316417e8991b18a36c4d8bb4dccf52447c35c9f05397a0e20f25393f53c4284b8a18ca4782ecaea622144dd3f14323c918a60ae9762f4712b62cc4c53311e3b87b0ab18a16d4b47726e53c5749692354448c6561422cae94125a1169193607918a4595a15f1b4236968be5044b44c45f624b69510f626e286b492e26e35d231bc2e60bd17c4d98e918ab29e514a5a2e6d8558919312eca194129e17e998eb39c17a5f89f14e3ac5d8af0a497e5a4288eb2ac32c5f96607b2acad18a45c98a2614f4c4d08ab2ca5448994a0fe26c0c61661a47f03926d7d09b1662fa568bb11551113099aa249c69136d088bb2a10226e8999508a36cc50a88728e8558bb17e2688d93717644c7393a0d25299e35539))
(k 8 19 0x1e45d8af15a1fd790e24d4938b72a2624d48c50d295a23415a9192d2f222632cab12e348af0c516432c9b08d35c718bf14ab48bd106569370fa12423c6907d32c4e96117e35c718ad1c62dc790521243e85925a39c6b8bf4c42dc3484b9361242ca4a1331a41a53724a26cb085926213736c50cb748c1645b92e39c5f92d314494bd14aac826d4f28647c898bf1c638c8313632c738af1ae2b45f8bd2262947591618a4dc36d231ae38c738bf4cc2b4738ab2262fc2b49519638cc306d98a2fc3148f96e11a5787193a2945e8ad0d71c62b55d0919b638d171311c64dc8f91330c1b66289896e39c6b8bf15e13f2ac5f8e719e568a513a2f48aa9e3787d4e481))))))))))
(br 112
(br 104
(k 7 21 0x34c14a978c51752a44c95d5848c8aea724c49094d23a4e8731215f455c5d9562aea995e23eb389ea8e09f90e1944a9560b28c55853f27211314a2bc9c8ce2ecab4b41569ea3e474bf047451c672ac9513d654b08578bf152b285781ac8e92a20cab2d42047537c1a64e46d9674bc9991f26247537)
(br 143
(k 10 30 0x5985692e15e45ca38648ee25616651d1b1a42cd3911b25c2b46482b464aca28e2541ccad17a32264aa68d8b2a722b97e12a46451cad2924e42b46ea422960b60b659816c953042b49746cbf15e5b82bc398972fc2fcb726e0458af0e61d456aa64e44b97e1535144bb125dd1b4cc1220d29088d8ea324bf22e1472725f9215146e92523412a2a4c9046c954ac9a92528a043a36959372ccbf8194b3324af1211cc2fd470568c12bca8a7223616ea38a125cc323a0fa152568a11ba6985a92b15a45c524ab23a75811a5e81f906a389108d2a4234b30a99492a24a8972c28e9210a12462a4529926f8568dd196474a69452722bc5b82b425c9a86712a5b85695e1422b4a932c51cbd27e4ad1b02b44aaca6589ea6a11aa28dd4842362b4af28e32416690a7245c484b712125c8e89130c6993a0418a15a4a889715e1d45a8d52b4649a60ad34c4389328ea58cb2721a68e869a564fc4a9665149a9171521162666094513925c4f4a9a7e15a31a4e53d032a8a1652dc9525ea593f32c4cc4d45b996578292a296d3525bcc919625cb197f106928929a63752112528a2b48b93514a26c6492b12f2fc2cc5949797e5591d3ac13d09fa92488832cc6492b15a9081c40e6368c913a5a46096d2b5210ca4c48c95e26c256325211564e49197e61847495122262514b0a6a166508658bf16e25e156418b19220c224454a3a598c95242cc22c599562dd2b09525e909be3f8294598d534c2cc34ca954c6593f0599a69c94512a4d42da5693d15218c54ca297e1dc153304bf14a458b713d272598958b726e698dd4845e8484a512e2cc1564a92f0ee2dc9189e952b785584e497a7a5993f0ee9b858c598b7525450b31422a25e850a56b089e8c2a3a5dc5153527e989be05696532d3d26a4946e9572fe324b1a2e0952cc648d326a13d484929350b31922149a92528e3f9451172b448a7e1521224a8b326a5fc8e94725c5e9862be4d41824d46a96627a234a89562b42ee9e97aa384fd47514515172460ee6e85249fa8e4844889915a48c5251749427a9a8ad17a4951d3aca704b97e05930d2b1323046581d84997e30cac86e8bf524b71474fc24425e8c94d26aa9858cb7186a4832d192b419cbea724fc9584186195a0ad30d392bc624608a4a9a4644653507151406e5a8ab1192dc609454e444c465352b4bf2cc2dc5f828ea497e0ad2fd1915e59859a564582cc830b72445149c8a693553c2449ca7a65830cb726415e4684913d54c670ea14d1824689f96a5f8b1afe0b2568235a514e14a2cc2ccc31649c8990b32d4292a9ad23752b48405932d390ad30cac8992fe16eb1a2e628514eb26e4c497875a6a48c368c32a63749e88b0998228c50d2234978a103b95e558578c521c4786097e8d92322c758dd4ac45d3f09715a15a2924b92f14a4582ac8d16a17c7589914a0a545c714941164b8eb18c22c24a4595a15a658da0539562c9170a9a6ab498a26a22e2dc5aa4a16a07125c5a96952417e20cb52642ac590a26285a4b711e2fccb06d14a304ad020c9b87722e1962c91a0e4c515a5a4af2046ea422425243044dd174f4125484711173054513d126658dd13f5341ba5145246e91a5352109e87126e375492564fc9328e056926578438972fd1b03b92124d3354c2fc485251491ba3ac2b4b545c62809475a4a2b48d83518a24a579260ad4842fd4711b514751a417e8d9470cb15a4cca9824cbf0932bd1b153484284c91a53502fc569190bf3ac9ca8e2325390e2bc28a75875a6a8b88a48c0ad4f49097f28e4ac6e846cbf2ae514a888f15e2b453a6a0965ad391534cc8724612166c25857a9223c9188d97e29c698de17e21c538c645d2f2cc17e75a3a08c8c12dc4648d18645c52a7a2bc2dc59a8a4741c43e8cb4c429214e64a429280e27594e5097a5d8db)
(br 103
(br 106
(k 4 11 0x12b2324bcd910a2dc558a7136304528a1)
(br 97
(k 8 19 0x54ad21631fcb7a560212b4264484a92322421fd2b4fc2bc732e2968428154992b249442a5a5d84292125c2a212a4c8a909b952a297912f464ad13f22e1321b4ad2c6c68595451246442157d4844845ed1723295a362b4ad4644794910a2641dc4094963421c590ad07711e508da15224a365a446c3692e159634b4a56016c450aa969025d42646d2925da8e28a21c428951322ecd90bb0994b4830a28548a11b4284992428d84c9765a48ca3a0a12fc2142fc9912620c5d89d51c8b8c112b29ceb)
(br 142
(k 8 20 0xc4aca5e462949099ad2ae8a496530a3149893527a0932bc5b8b309b0b31b4aba8e27a56d332baba81791e45792a2842624a952264428ae97d1d575292a78a18d78c8ab69eb021494dc5dd652e2614ae8c54851b034a598bf5e4635992ea3c95f2b6664b8961194574a10a15241b45253515d4cc329922b64dc56d336041952146c8c899ad297826c9a89a092508b324a2b4bb0c4899aea6649a9252a451d79147524b4aa229228426c790508510f28d93524a6643a9524cc46c4789098127a5bd2f13318c3c93b0598af46c509494dc56c4a94f3324dd470712ecc92d24654509913d1e4eb)
(br 151
(k 9 20 0xa29be1568d9a51e5a5365890a25a45b9332cc0ce3c97e31437c9b51c4cc832420f2364908ab93f5a52b03aa8e31a919334641360ce46cb704b9322326088531427e264752fc2668c8a92cd4715e9680954653d6044d58d28a13316626ca91355c52d11956428acc8a90da63499096952908ac85853f4b4a28a796128a464a3a66b484c45a5451949a851364ad07f12e3145793300a24b93f14abb93510ab4862a320ca5491b2b49594212d6dc22cbf05cd192b24d8832b64dd7b04d27a4641e51b13a5085648ca5a56896a2e14a2b4b30794ac2b41c943256292ab896a264953f09693252521169364bb04a8ad95e3d84d4a29b21b24c82c94948422cdf29c4cc7f02746512a15a254218ea3d814e99b461448da6a294870459522ac568990ea2549291b1f41dc5396e18228a9f84cc559132551b2fc6d857857a42418bb0731162ec8f1350d90d90eabb8791351b23d87f25490853c909165b8664730f61fcad1063122ca9091e11712a21c5487915e8d88b1061fc5d933294b30a4ae62cc51c9aa6644c0b69ab0248427e9093128651c9e9352aec688d98d5142a4df0954949b0a909228a91913284c9)
(br 61
(k 10 21 0x579331d646c1424b5712be568419be25a4cc6ca7e15a8b87592d2323653b0a786caae65cb395a2dc545373061372b5710ad57c8b8835fc4fc26e909312362ded6a8a1545149e9216545c46c8df0c6a8a908ea13d5d57d0a7a3637d6b24a6489b921232494a791b27e4ec2de9b9211214b4ad56431455d3314f46c8b9370c51694b46c9332bc4fd251d69582d23c8994dc6f82cd694cc8d91727e2a44fc5793313311e5ac4cca90bfa669fa5a1524cca7a8615225ab4a262262bd170b30991632a495027a6e5c44a8762422647104cb323484ba265e51b2b418c2b28d8419324cd5714f5e445d8d1592f2908ac85793716b4fd2d5a52b09b93320d490871574fc538df36409f89e2a4b34dc2cc871cc3194f16e8d92b07512b1949a9310f25789891319c45899856a6e3f8cb85ad4f55cd912137c4cd2532565057a5a4cc4849991324a46d4927e1e44dc6f8eb28653c9f91b5646c91915215e0c18bfa6e999254b4c695216927e5ac9d85495e9697912d53c928d24646c95a1212a42fc59a360d2be93b2320a713f26d2111e2cc2cd1b0fa4647514527a5683649d2362283aa6228a5085508b0b5a9e1669ba362663f93b1b24a89ba4a6485693f45d89050d210b28579254b4ad15d4ad330648814848b095a4244c670548ad4c42b5331314acd912b2fe15a26c9509a19c89a362424cc485131252c69692e9f8bf82a52d04f0514c91325689b4fc2b4a946c732560ca5244c9451811214fcc9142374b4826656ad206e548990b34ac41a5a2563c95e1690aca429f85a5714ccad13320c974dc2424f48d98d1b211629c0b245a66284568bfa36232494af4ac5e438822ca73649299224aa8a7e20d5709991b4ac18a9695e1b4b884c8a90ce9088328a1322a45649085989926650d2d106578a2a3256819c958438b68d8508dd22c26646c8b2764dc8c92b26244c9526a64846c9b836a662663195a19c63c90ae217f4cd130db20c970670568ce55c931166ca9e0b315a28a54a3612b46caf0af5a41328d9634fd17092a7e53ceb12137d77)
(k 10 23 0x2dc6fad22fc20c4c47551c6083889d1425d83989b09998a41825a4d89a1f44188f117284bb26420c58ceb2422f2284bb1641646289513a0492ec7594228e18a418ca1764c8dd5244d415e22c4ccbb05520c31ad236d2d0b22cc2cd791694852b05d9210eeb49790da46cad1470dd071284bb0ea14229252906254182248750a4bc8998b22b5890b31161165b89b8b32564783985b9169084c95e1363f85f9211661dcbb1be648388a72422144e8bb3643ac8987315b2cc4589b90616e5d8598568e68b8ac84cc8dada0e427853d3355c58c59a7e24a899762664dc8311b066af8198eb45c29e1993f26e95b3615b4f4a292529237c46d370df4d49f8d9a2e6482be5b82cd4f55d332c61768982b2b79872ed371d62f68d8df0af45d83046cbb53c55d170a7aae958df099a6a9f859895ac6ac84ad4f2264188d959073324ad18c2b441a761be6d84cc9fa921020da2ae528b25e42956913a1366097627e5692b09b95a2bc458eb2360e644c4857b17e5d8df0bb0e646cb999913314c2ed134fc3ad1708d95114299a564c841855c999422cc6e97615e374538bf0512ccbca563c8b095d26e26e2b6a797b04109229ec4a424d48989fa569e8aba4a2ea1829f937306988485331214dd4903295726e8d983514484df324192599b2b28ae2a420ca384f54707a27a4648373c51c928a90ba18a41ac208a152114d90d92549086c90a494ad05d2c212a28437d3d242229850955d42a92532409528e378c91821f5cf15a2a49289690a2c802e4e88512e29c2b4a90b095a168568861525fa8a314ba8951d40812744b83391620c0de598a396e2bc4f4830d92b4951511644524a3141b2568c521404992aa295a12a12a5689311e598a70ad17e2cca90ad6142c864aea2144b4c51d42746086c92530a0d42a98314e5688518a2eb4613d2542b4c52c618a2b5855f44ac4acd91335148b95d0c95249e83b9691b620415ab48550ea29c132b48af31450b521b61dc6f0b21e4c48b3099afe548d94b43ad250bf2a25144c94912b29d2111b16b0ad46d371b616632426eab8e64ac3a8eb2de36c41b1e27e325670998932863ad3f24a44d5f1371734cc898d9256a38df0b31d68bb46b281262266f9922265b82846f91657819cc91be398609d61be6d94e14e41848495865514b292b0aea4219cc914209e4ac328b68d84cd692149305b26e5b92513329c0931dc39a5a1529092e095aca13cb89251922c2204a90811b49308da7e3981ba2e5782a41b8408b6214b492625c6c8d61b26d95a05b0812bc4195a1cc5388b0ad19c2284596e056a8a5788b28424c548b7116c285baea2360ad53d2111b4dc46cb713d4648b890a564a85149b9922a42321991725a20c8b23c525252cc2661d52b0c132451ceb12e2665697e10a15e4991b12a5e420c8b132524c55dc2bc594b737469))))))
(br 108
(k 7 15 0x6d89889aa56324758db2545d84a838a622ec979960c316a24c438a72cc988fa27a5691918a1960c3123515470f658c48c911193244a90ea2a6217c9d898a6e5a4919b61222b4a508c9861ec528ad4d44fc31491192598eb13727a23cbb29d17)
(br 98
(k 10 26 0x18216e5d856c958a289a8e29f84ba3a304a69232fc1234bcbf0d62dcaf09795e6592a1969b82b49c8579861450cb464b751c3748c8b50c65da5e3025144e5470b528a26aa38625475241c4bb4bc5b88eabe11d14723ac4a5e27ea294d26a4ac1baae26a1135ac4e5752ce9e8a3a8a4ad1914928a29256d3d23227a9f92b29aa7856c4fd492fe9789797624c27ea3a46272a68a4a56ac97e0bb16a5149aa5e9b96609e2641f8265470c29662445292a10e5b4a116a9e8b6aa25fd390aca7aad9792565f89e8bf0bb26495827ec08bb25c91a7261853c59081264cb13925e2645a96e1760a28a32a6c28c331a2d46594b4e40b25f82cab232c4e4bb0d255c95b829e8c6ab6578a889b3061764fcc699b0bb30d3d0bb58ca389e82cd3d18248c9fa7256c2ec10256cbb1b95b4b3a8ac697f14f2daa3860a565f84dc5916b17617627259d8d1653d0c35bc48d5b15b58c3052b2bc56ca38be9765ba921365fcbc9512b627a9b85f4524c14f45093f4e44e4a48b54ad6513f0b52fc4fd3927a28a2845a9472c6a4a6a375170ab09f8af54c0971ba48d532041029195e5d8a714617658c77048a7e2468d89e91b0b71829b8388ee29c4e96d2ec29c6595e9c8cc91b35a5c4a2829491a369c97e09711644c3887f1394fc810bf13a050b7a4b84bb0a06b2265f96f294812ec5189c8ee29c28a4b89115a1024bcb713f1dc518a732c9909927e30a9c82655b1bd0a9a72c29251229f84fc9948c8130c0519162bd712751945c176578b894e2a65f81824ba2e29c5688d27214a2b497897a725789e8bf8ad8bb44d5328a6444f4a78a9a8eb689f8adae2b08b6a565f89788da2e56c45d4727e658488a326e2dca58a71a459048ab60cea38664c2aca56c07f114408e29e89f91711746c9b8b29c85f8d224856c0e8a713a2ad2f29e4ec8ba6a1764e429e4e495a7e5f9595a42e24e8ab2264ac8d829d5b23623657a5e22ec1846c2f97ea389a93d22e5ba3259a5a28e04d5193125e4b48b49025f851cbf52453a7e0ac95e5d85da324e46254928e29c14a8c9492725a4b70565534b41cc55a324e462549139514bf4bc9b9660bf4fc2cd390ab4ac4ac9f95e2dc9b92a9982fc2368b93725e3749294d0970a784ba7e8b8772864cd9b25e31a5782eec69825f92b26e4097612f09b45c2cc9797e4dcbb14e32d7f23428a594959372665349e8cb2356312b1948e8514a794d24a525591635e48e84b4ad14d4ac234b5a3a5f85449983ba4a53cb2ab25e49a91d4dc0de0e213d2049745c514ab13729c29228d451565f8a4a9a468b704096d45c398ab1710810daaa62ad335b4c096515124abf9454bc9fa5a13d45c5f8b726abc8dd2ec12545c5f8204bb12b4bc56cbf5245391a24a4f49aaf212e1e9862c825a5f8cb1640750304454b525292614591865942894529aac89d16a5d97923a1c826e4fc6e85240ad21760b28b35a49181d855d6536a4d4ce97ead8a495b6151d4bcb68b2a8a5349e8044d3d54d6573454cb52fc9b85aa9a9f830c48c2468d85da6e2c8b57342042c8ca2941855148d246dca7a3049aa2e9c8b48b508b2ac27a9685348127aa9949125292a283391a9f84bc619232d4c88ab1132351b0b50618bb2d4812dc5a4cb0bf09f97e2449c82dc5fa5a304bb2042d49c8ee17e4684b93a8b840896860ad212ead9810bb48c25c5d94a5b88d4dc13f2d4bf0ab234608a51962d29b91725445c5f94e4ca42040a665b840a7e4dcdb)
(br 93
(k 10 25 0xde10252ada2752d2b427a9284b95a26a4b51909687558429c8da7a4c446d19091a365155d24a2aea48d30b495a908de5984384388ca66484712a25e85e9862ac6ea5e25e5452b2bca389289892122c2924d92b09b49417c4d85954c8e89683049b0ea294a2a7a25a2464da4a2363ad492629797a0972423e82ca326581692955b2721a44e95104dca512e9686d28a1dc5a8eb4bc9ea42568dd2dc46c26a2bead8a9afe8d94924a5dc55c514465332624954721c2582055718c1268d8de34c2ae8d86f26657cbba2613d46cbba561131c48c94924a919662ca558ab8711563322acb588999292923125525210558eb0e21455dc5395a9084b5531390ad11a24452a7a02bc52a7ac48ad0a20a29aa368c8aba6218754d2521c34c8d8ad94924a4849aaae378b093127a52492a8a59a5e5f8bc9492362fc142758a4a5e4aca193727e0fa2922dc4c992909390918afa7e4bca109a56465a36a89312322da0850e22324c4ad1d44645694a5d5530712344c49d11930c508322b8a62b28a983ac9927e1dcb18b3312b2a4a24a0971d6409692649caa29682848cada49498a6a16d5144c49a84ead22d4ae95a4640bf66499061945274979a103a8b20ea42aa68c9591712dab284c861a32332c29312b20294996656d594ad2a2968a28428bf4c497a9225a0b8ab29695a25a0da5693f312325971451514b4bf1590ee508a2a329289f896a324bc9a9d6ad823d4905257d1025c56516a11e649351323e85a95a2722d491857ab20bf09b4e55d0b50752ba9c92523c2bcbd09295e15eb28b5564b88165390f24092154c0594e553232be85d4578b24845a8b30711e53713908116f5655313f2b29b9212324ca5a0bd02648f6145926e48440a5a5642b22ee3ba5a2cd7131a524649395145945288d04e456921594a28ea1715d5191422952d2742fc12ea28b5284648a50bd04b9374fc25d5b09748ca11c42fc4d4ab8ae15715d6d08e22c9586f2fc3182b8ee389661362fc870970a12044d93710e4c8c11230a11452f4468bf1660d23a92e12e48cb518247812ea2a9e67cc587310e658272598c32aea29350aa578578a316a2724b85f91e07908d4e4712cc5e49c94256c5b45e935139514cb0b3325310c109b25e9896e1590eaa282bca12946189c85b9024c8c8af228a34850a6a2725a95a8da7a37517)
(k 10 26 0xa94dc5143f8ab4bc4747927259814c2ac9b2553103f8752cd2b13f3244dc2bd2b2264bca11960ab0531361a4810ca4a96510a2a4b737c9289789795a2dc214a29222f41645984bc49aca579950852dc10a50aea9c82b557016c434bc3f86b12632c5095e54857a329680ea2ad751026f84e4df0309be5986f8d632c508ad51428a25e26cb75a4c49194b492838846c1223251b0692b413c7b2cc2149508c8459925993b2ee9a84884f4573243d9231194b41957711b4acbd2fc54812a64949153494bf043992524af0ea4ad211d69f8d326e26e5b8db0a3a621e49c8c92a244c909be15e1b69b93d24a2b45b9191428e92626e166254df1162a4958a29b62bc09115a5f8c92562a46d9263ac9b8d34fc6a8b88a90b337d2f1fd3322e09523a325351524cc9594716615e25c619474b44d42f44653546c4bd49054816d1b2ccb7a5e1fc5198625e9596e13528a65a42065a5e375350b34ac9085b97a75848425cc30cb19d1b0e61212cc7f2ae1925193f12d24299832cb7236292978bd2bd371a61522da6642a4598cb1365ba8a152c4854a72214db01925144aa361fc518974f42364bc4787f4f49b139192244a10c927225d3f09751c284a28991365d44ba5a61828c16cad2920ea28c56a5a12f46cb7949232a28a2a7e25a4884885495a2346ea429e9963ad172744e42449095a2f48e82423249c91d1954525e5f84889095a47412eaf992a29792929f92b23a908d52fc7301cd2107348c9797e20c7f01929f8e6a9890a8aab85686a97e2f4ab91d2565180c957c8b2564bc5ea7e5584842fc9693711e24ca92b42425688f22c4192b23a25e116514bf2569c828a9f97e4a89097a5781174b57124414b4851725e9c96658c25a4644a8ad4fc1fcc912d2bc4192b23a13f08d4846aa2e2bd39012c2b52d45c558e6354bf0929522f42a49ca2e9796330c35430ca32dc49495935232474608ad28644c908bd1862ac5b86197e48ceb05b9662fcd30c4a7e07b48c484b74dc95895a5e0b54ac4d84aa426349a9612ac5254537c17a12f4b44b4a91ccb08ab1aa5f82a4d31965b8508558a522c2465088d2f4df045a5a2a45b9391dc2c62dcd32cc1234acdf0df2564789faa22dc4e8d526e52ca989fa8a27e9c8b325413f51491996296122122a589732d5326e12e28c46ade28a3496345c11e0910fe3394b26a9f8549462b417a4b8a32fc698b74b44a98612d2cc16692a2e25a48ccb1250ee4f4b796e22e5e86197e75a8e013d4847354c5e9472569f81532fe4aa4224257c8b0fe4ad3f28e55821ca9514bf16e02a4ad54d2105b4968e65241ccbd27aa984f52d292c5839ac21422b5451aa5f85e9211212fcb74bc232524a293d27297966089a423f8971462bd3713711d254958630a12562549895612a3b8508c92625e8989526f84d53f0bf484598bd246758459a6998133514648ca2cc524255311664fc2cd2b4dc254ab37c28a1454cc919375d4af0a595e58cabaca1465b9194b4246548ab27e9291736ca7)))))))
(br 115
(br 104
(k 10 24 0x4c92913f4f460832d3f48c63450c9d14e9b827d432be1334f4baace13e48c9895f26c2464f828c9f4c4a199614e8fac615d29a6389baf613d58d570834cc7515f09f8c14f49a89b9432522d865a460be6393e1596342c4791522645383d96a98afe2b230e15e368b52ae9e8a69432c220cb693d2469b9330732f62d51f0b3a6ebaa8e14e56cc385797e48cb685384f96a2c68f8bf266a38ba96d2feaf83051f5cc57ccb0ada7a57cc296d2ea47c62a6e2be0b55c4a9a460a114656d3d0c52d4afa7e27a988c11ad4d5434e42ba4d5132b65349f8cb1412b654cc194f4c414f534989415e45d4ae95218253c8f8a0a620ea4ead21ba4c4c708993247c988558a99324c5791572f22c8bc8c132c634b511329a47c928d215f32a3cb122a4671790ea5ca8e05c8a126e47c7f06e116ab8a09466092915d48c4a49fb1a094aeae295d09194631d9905589950494ad29888f9ba4f8bc9410c11312a43160f2989415e460932374ab13a0b532c4fca931c9b85049b88fa6a374b195609318227c9a9560da54aa61375344189b1964949a8ae1ba4e83c8a931c60d3f0aeaa65fc63a62b48a08609932ae19324cc6aa65589d152282638b1a7e29a315371ba4959917914d594cc94126a5ca5609a3069b8a682da261422889ba62918ae9310d42649b95631c1af4c45132c15b54c4988313a28a7e1161025789b0572dc5485b84995e3289d08132c16e32d532ac32c15e62a46948b923626232cc717c2fc9b9460959310e45caf21532babc8ea1964dc5a54d5942647d0b725631d1f14226e94829e47c8d91a2d457a9a2845498a09b33a4c4af1969188f9370654c4508a096a31426c4a5752bc47cc70c74ad3f1b41942ae5598a0ca2ac9aaca18a4ccab8a32045a44d45598a595530d1aa65dc8f8c515350442969142bc89a91f07f0a128cbf1964e83a96513a164b915d2da32d1b3053949c15657a6e57d3129a4a4bc96d1394f492893ab662c4ccba857a72a78b994724a2729bb6e262262dc8988af4e44dd5b24a53494b522360fea394f2aebf82bc93a9eb182d226e6394b16a0fe4ca6248d471794f49292911b0c70fe29c62a6e5e42e6caa9e0af264288650b1a8eb28b296a988b48ea9cae20654c4a094d14f5a56714110256ca38a985a87318e2dc53a6220c2969894128c4c4cb2c62ee9484a4a353c2ee9ba469ca7e15351c3029c8a30baa7298a6e28e659250a353c55d7309b9470b64955323655c15e5a92748cb48a998e0c72fd7b11b5cd7f13109999631450aa656d6305a8720309422544eaca115290951d4b481eca11311d4a90a71963486e8a1265710b1a662dc4fcbf0ab32c26c9498e2c63044c8bf28c6642844ca7a5e494a36b393e09f9161162f94e1371649f05932c4d85589f9472a66589b1fc33819cab1164dc92a4e1164e4549271322acb708113a05955c589560fe24c3892726c20cb7098ad2284990b712919b0fa254ab55c4d8559261329f82c93a3585883d9265395e27216e32d291420cb4c42c9331425498e95a2a14e16e28c20ca713932c7f13928e2786f15d0c12aca98a347c4dc8995e0fe1d48a85f0af20c8984dc8330417c1d4548b71cc21465156538cb27cd3)
(br 99
(br 113
(k 0 0 0x0)
(br 117
(k 8 18 0x47a3e12b0631422d51f23c4d97212a08558c9b2ac1d4cb1862dc22c4a97f21cad0ad26ca389f11a4f40ad5fd1f2ac5c8c316e3f82044d8a12d43f8cb29e50c618b717e9484f57f06191e252535134ac2143390613f4cc44c9381e44647326a1fd170eaa891e0a08d64787f47cb9079172a3853c8f14226649d4327e0c68f82e51315133647c9fa663f822c4f8fe0fe0fe575511ac61a562da2569994503fa6647d5d10a8c8419490d650d472b42e4b702323091e22d2b0d620c93894893106a384783aaf228eb3847ac62329593e1130474cc8b10650cad32cb109fa3e090a56389420358e2998a128619c9292a1262b4b911f45c23e928ad0712d48b89f26c2b45597e0b150c4f99612a2d42c8ab12b2b42347717e32c7b16e5d8558b50ab1272562e94223c23cb11171414ac378832e4cf)
(br 141
(k 10 30 0x4ac4d8cb2ba13e8b95157c2d51331e0c32c48f08f1bc6f88f88b83496a28a45c9b1620b525c9983b9425584d8c20e232c469060174898b25588f0e245c5a8da1a4588bf1964585a85f9563d98a23e5182989f014d2b1962f96a196458b5b3e15d25614cb52d620c5186485f1722453347c20c7b0de26e50cbf0358c89962844b93e1465fa2e5d84ac20cba8588e21b4a115a8f89b0a110c47c5711f1845486f0c923cc3044cb547c6283288f284488cb1171ec19c4788b18645d9f0949362ec6595d23e44c1291ec9b2265a86591f4cc9f065a2e1768f99f1862786f05a9365f8314b92f25749e86f11630c308792662c41ecc912a57847c7115231414c2790632c4f9172922e49724c6fa9a0a130caf93a0872fc418298932a620c5fd1749c2e4513144a93d0c22dcb52ba37c7b0e21e42dcbb2a64d8244bb28c1226286b0f21d45d848a4e21c13648ace658c307b0b51366290211718a4dca38cb24c519332a426c998c511613e48917274186948a304da865d93715a2665f9921263145d94215a1261dcc313631428cb947c17237c9b0b94cc32c498d61723a8a318613326e4f84d84f972a192b06f2842e4998c316a2843f0619422e51f2ec0a2618df0c545c4ad3309f12b26c48862a8e60c5b88d32c519520832ec284c33246d12b18620cb111711620c3151f1431d46f850c568c508713e18cb912a2845896a10e464a18634cc26c832ec31409b50cb52eca392b2ce16a1ac4310605692b60c5d85318316251c5489f0cd772a69999611f27420c1c4bb0c2121564b1041a56bb9422ea2ec2751f0da5246493623e0c9594bb254c317d3f05f28628c47cad19610232c18c388812b533050a524982b4b11ac095390ab16e19619c499621265189b09b47c911630af27e498bf0959260a624c5a8951331446f9961224d8bf4a42545f89b0912662889f47c32d7115a23e9c9521964ac8f89517e11a13e5894214235a7a17e19658832c932a49c95d0b115a2545fa6647c6f8ea047a3e0f64a49517e2c4930ea6480be288c947c3b94311a0ee4f44a45f0c947c9b11f4dc4cc619060951061c45192211a9997e09a92b6452912927c9c8948308a2b288fa7a50817cad2c40da25438a661228b95d27a6597619612b16332c5331a4e42b4914cc12432ca90f65a88c8c20912c64ac9ba2e5ac9e8810c220c5091923e4e49b0ab1192448b0369330f6468998a2292388b52ec58c558ad1264acb11be62a6217e2742aca125226a28cb9083126618cb1926e85c4b510608f2d53916216a38813e1bcb50c55ac930c8a2e1965a96208d45ca3106a48df15309f8bf15e62a921b4af8954cc18a588bf1361225191f20461859c28d332a630d3913906fa52418930932669b8499331c52b12a2665f9420b215a26626c5a8c32844aa3e272989490a11761061429985592626c710a1116408569862dd2b14932d590b504799625c43a6624e27c4793314221c5791f24c3d845c6587524c9b04b1bc1268b8c618a23c5091f3162bc8313328c1ec569865481ec9b1064cc23e4a9863744784d91f26630ca12ce2b424ca318526e4cc958a90959368b8ea2e624e5d91f2ce5f823c9593d2ce47d991262a4b132515)
(k 10 26 0x1cc5d533454928cf11516245c9996a0dc30e4cd1522e458509430a1a3e1623b8af1ba26c4a8750a1314284cf14c14cb50428b114c408370b12b45b8910f641831431483142998b713645ca949c07345458c93906374a112a6f81334aca113a2dc0492853354c3389595a28c4ac9147c5445b94b2c4b894911f1434cc4d89c8b9252374629220e24cc6794214233c949629088f97e10e50c51a6e099a568a95730621454c9b0f628c144bf2c653ca1a2e2c615d5b44889d14d4d4a592116322d1f06ea3ea8828d5d5d455c9093117552454d632a29b81446b0771622ac4f8cf09f2869989bae622c2d69995f47c5301fd3314347c5358c0fe3b91f07b0cc231362848c8752ac4388d16e2c43d87917204a4cc4387b50426c22c91282614508b91441854305f1565352520c1840bc67906106288860cca9a50c5c969162c28a18514c46eaa628633ca9a2e0fe2860fe184a79175fc710f62dc4f8cf24d2b0288855d48a8a115a28c4c4c917250c4e8dd2fd272ec0df15e4c45d8cf45c4ad3315a59ca787710650815ab6a2e53c5b9922a433c13112e6f9334ac4e89322a28ca91332b42d6908a32ec0259be4845f22a4949b883176508cf2c42a4478b73251f04b84ba5613f20cc399e2bc3394223e12e419521ed4330c1761412440ca4892b23423c9b09598a3884987515a27ca945451871ca798b1293142ed3d4fd432628b85b5151524ac5ca6651cb19390a937c0c44ac550c50614c425c478a794713158c9315423c314cc3143a9334549f81d4931fc2b43093a37c24cb50b50a98a3286a89760b51166286b0c510c93153286a38a58c528645c9d0c55bc1d4a98958d2086548831468a85ccb52a620c4e8a305d89d50ca993115a5fd17049a8654d634a42ac5f826225ca910cc514d2ec13e988751462b4629161468a89d4cc910ab09b2ec2acb515a26227c9494b11e5484581ed332a45a8ad0a92ad470a912e4fc81117274791990bb08b4ad7509f5444e858c4c41c952998be152c5822c2f9174554b1175e458d430350be296a1a7e588a685345353314c314b554414b534a08df3156312912e16a14cbb0da3c8b113a11750c16a5daa22c404345d433142c52b2de296a3a7e5ca4e6580b14ac4f93925c3486784ba5626c55942b4826c26ca125c3504b87112a12e509495a425d39326de822e549295a5a110209726ca58cb15619c4e88b2441064b8c316e12b25cb105922c51aee1490752565492e0e434b0a16b19e4acb18675dc518cb2e42bc3143149f2a45751f0558ba568468931ac1522dc930d648850493065952628ea16a1fcb912b32445c154544cb0cb2d44189d11626c5598a18aa38a592b11623c5596229a9989a9412968f82acb10771064989486f1565045a98a23e4585893a16264ad24b84f8ab0de2c4648a8a562d4cf49c1965480862a5273149711727413e2ac4ea4e508c91332c42accf05892e618be37513))))
(br 139
(br 107
(k 5 13 0x4d47327ceb2c449959232a8860a8626a2da8d92726e5d822c5d9826588d8bb2d23acaea562566791f)
(br 149
(k 10 24 0x25230c1acaf0af039956af8c914230ca706593e4dcbb02e49f2ec2bc5f186d782149f0e21a43b89118624c2442bcb92345a98a0c52ac5c8750e61ac5384595e478478398d61d58f14d0730ce22c9f09b2b61ac31533116578579262b61cc5797623c618f612630c9a8aba7a97817265aee16326caf1631569782bd5b30c5d85d93e15e29c8f16318623ca1afe19626c23c97986d7857b262b615f524c518f4cd8505798a6ac498a715f32c23cc30af27c2bcbb534970bb9962b49e89f31a4d45244c8979966286484d98a0992aca48ba95b26d5f29c4cc2d4c6a525784789b0912662a4ab14e22c26624c5f16a3145393e2bcb10a4a5e10a4793530c13ea18c6a6a2b46589b09f314bb4c42a25883b85499630c5789a8a92c5331571224cc5494e06593e29d7d15e2f632da531413e33e3b8c614262976608a696b0af04cc7727c1dc7f14f2bc14cc118d08b5445349723c6b4215754c4c50a9aa215a182a98b94ccb10c504f98225d33274ab0532a225c54cbea261564989d26c2f219f27cc529e50d7d2a656c1364893329e23c9316213e13ea98b522ccb09704993e16a5584795e62a3612a03b972a994327c17825c2be4f972be8d7aa6998a887e1240a624d7f1431ac7f0af15c32c358a198254c4d93a15327ca1a365d828535135192be9752d2464ae93133d2709f1314bc2a6254a71592d42846d099634af02f92f55d730c960c2d49315f33e19ca78af0c549c2bca9a5e52cab8338eead8cb8d625c458ad8fe14925e52d6329c63035b2e29cc997311616a29c26caf46c7312f08b58d1f15f2d61932546295e5ec398a591625c1622b4b513d5ec48a3612e5385689747c9304b98a1fc4f494abe2542552708f0b50ee3f88b63c0d65095e0fe15e4795210e29ab5847a7a8fa665592306712715726c6298d2665784584aa9e5382ac9389b09b1cc9193218a4e83986b156338628f64f84a8a716209f4a49b1163f84e84c92a2d655a3e26225c4e8c10a11823384e95a0c558c8fa9e46c3d8608c51364f8ee5d8548978569525fc31453a365a4772662da5791f14b18a68c8f0b108f15e628991ac2644784c92a32429ca908f14e264c52340ce3f82c4930511fd2f07f67c4b91f26cc3027c9117b1b45aa362961f45f09f6bc9885645f55316d3318717b27c9bafe33e9389184ea665d848b1e24654c52d2753c1228d89f11625c5380ea66479968a8628658a10a5a465889f4a427a524c313e8a93717222a22a9988a88b1fcab09191e5f4948b912925d1f37c14e1422b45314118c899530a12fe61853a9a52497aa214e94827d5114b2c6234af91926a8f8cf0994a4bb08993e33d5713514118f23c5a94e2ae4d49f09513e55cbb15126a5355f4cc26caf92f1294d51b24e758e3)
(br 113
(k 0 0 0x0)
(br 100
(k 9 18 0x8989b2bc3f87312719e29ca309322c358bb04a45545411f2ec3888f454790bb30417e49c359871542be8a9825195115e0b654847cc315a29c4791615e89a6626e30d3f09f19e2bc19e948b92fc2f85791e0e623e27a4dca917e49c284bb2e61aca304315e2548f8bb13e49c9b45415b51494853a6e23cbd9274543589b9764653308f23e1af2543f88f1372a56d30c05da6e4daf622a55c8f97e464539332869f82bc9b14633d1348c27c18ca756c2e4bb12a4d85385395e4582a427caf26c930af0a74bc459862b6b984f8af1152be98826c9793529c2bc9f4f44553759c24c312989352a21520e24da7a0e613d3729c1524d9622f813e5dab624c26caf0934dc6b04bc6d0589160d88b24625ca92842857912f2be4d53129c5d83695e15e3589f28c1355bcbb9372a41cc6d15e2624dc9524e26c4dc4598627c8f09313e27a5d9330da25461a8612613e26a458939825d84d49b29c22a938a718251827d354cc0e2538479465484c49a94e6197e8d826c5b45c8a29352824da3e5d8514952f259ca309a9365891315a23ceb)
(br 93
(k 10 18 0x27e50c4e8316a19963d82e44d89918a6592e2bc2866591f18a6085889b58c3148b17d07725cc287b0b10a158d690c6a3e4dc6593d0a718cc11412be50c544a1afa4d53f15f05c94e5651f2861725f93f196db88f82c4bea7ac68c111f5b5a905c85f86b2554326e26e4f47713547cb6b3699829c4e82449d22c6098a26e508950972fe0974fc9f129624628c32baa1862a669182e54311628614927c9d18a4c407e4a8ad2629481f9165f8ad8a129e2c4cf1315bc46427cc10af94315b3059b2aca98cda621729485193a48d3302a25c97e485430a193e9986343154556c9993148c0e49985a15127c998760a29432a64e93326a4f8b12629484e89892a4cc490908b150c15d50c911652de146ad9720eca893e2864a491a961462481ec94951242a19312fca0a7e15ccb49c1dc8f8a61dc9511f29c8d2920934dcc519649d331362662be9884dc99996c58a123e5f97f12718aa785f8cd8988b5a3e2748d2c63143054914949c65a66ad8c305f827ccb0b22fcc51364e8358cb15c4dc4e94209b2847304d942368938b49424a84c82c8955b46286d47d2345428c5381dd274fc3694317d0fc4a84f04ba86af84c89989b2924f4a9afe6bc4e96d48c0ed4309d57cc3ab64f82da378608b950cb197f0b957c7708d2546289913f26c1422e46098a26c12326c6286b0f6b693228c9f4dc1161cc178a71264d8178a613e359970a12546bd432bc146144a19220a3244a18f60ee0b24a45cae20ee24ea1afe5081eca118a918438628b949c49c553042da9193315e24c56d27264076ad8a12fe24e558939720f649d8b19f4dc2347301d9324d93e17213249c154771ec2642722a24449cc10911323884c9364a97e08d3164893d1162622544c48b2fc0aa5f8b90f260821c910ae1cc5c8de0a349cb686f0c650c5395f12e4c86096217211a488991263684885106d1e41dc6f17e27850c908a32649989d08d26a50c9108d07c3c89995f26e50c6084848d0f2919721225893e65a3604a94e9487f19e4cc33c2786f56c53d7f123266142ad93e07f2543b93615f09aac63055b0534cd452f25fc61d25242564464a2a9e28aa5858cb5a3266cbd9512669f94147ceb)
(k 10 26 0x11505f11e28c5f8ad8a3455272ae37c1510a4972514c529a9388a9234845cd352ce292097524c514e151525150822e413aa4af2948478cf9463153732d4b14509915b17354ca2a52988b904d8df12928c26c234bf2ac60937172498af8a926a1232351529d491a9292a882ac48c8d5245c93a8d8cf09b05ca5225e4c5150a157c26c8f46c9f9271be25e6291f19eb189184e8b798a27e539512b66585388d92f27e27e6289497e658df24c5582be1fca727e4d9271beb182a422a48d295246293f46c3f8df54c8f8cf5fc1510ce48d272c627571025cb52ee52c9a88d4fc9309d2fc4a8a15c4518204932ac47a361fc2965495b10e23c4fca889fa424b8c113a2fc3f98a2c48f8cf50c12f46c1194e998658a88b492358cbfa521962b617e9194d4a5270ab2c425d1f04595649d3319e898408a30da1dc4a8b919e7582fc932b613126e6589b1262845a8af45422a274cb12711928ccb97e22a4d89491b56d23149129274a694526a558b3929142a8854cab1262365184857311b48c2ee8d94637ccb4f42fa8d809325cb932ccb88d856d2332c579462ad290518578a324d2915635a861fc05b26c9a893042936398498c132d1b0fe53891865891aca246ad9511362fd270a94543f8df2ae2bcc50c12ae2b65142bca796907b56d291510ca5d4c129a37ea1a4e4f453a26226284cf04d8315492aca894127e1fca9a6e46414d2620e69b95628c6fa36b3826ca756ca78aca8613649848c56c930864d94f0c550c4e87f1464ccaf19e47c24c078ab09309b1569082fa6623cc523e1622d4cf08f23e33ca31235142aca744d630a70539512b647c339232c49f9294643d8630ab2844a84d52926c29c8d0a72d4b88a31270b14d4cf011e8c8632ae99951282b18a324e609d60498d692e21d2709b22a1162421164985b162628588ce1628a82f49d2332ca99632ae1672464fca7326136a9973029c5326c2ac6356c1566284d8548e65389d2fc09731458956a181ecbf1622a49305252727a2faa1ab624e18a19cb922a12223ca91452c417d210da26c9315b0408991222355b3145b12328624c2f1230b64d4a895f055936a994e65a3609d09319625cc532e2c45156f1561623fa4e4f48fa2615b12347ca724a504939d61d6678589bebf93e30c18a2fe12e4e8535513146095626c2aca30ab63423cbf84b98a588172498c514228a4ca523045195e8982ac58a26152579314cc1432449313e2a4988244931324585b15113a4b84589d4cc544949190935fc5fc9d0408ce2458d31413f48ca587917c5585b266588c69466582e4a194f1460d25089944ccf0b104c8b924c12e2644e926304ab09326c4ccb11290932844889918d2a4c508f0b117c28c9b33d1358c29c5484c93f0b18c591f48d372924c4a9058d332824586715e6295130c17c5192712e4cc3149d32c4cc1b44b9465ac8f09399655a2a16a29c6197909184d88e5386b1e424460854c9128a26a998f25c459cb532c28a0b51022f84f13ec699658c578a73141e48f07b182314314b50b5454bf13f1362923689717e2743a8948790972641ec5244096a4cc4b92631a6084c8eabe83489998d246544a68912d4c51332c54306589b24c3a85498a5e45105fd4518a5755b11e1ac999421292842ac510d60a2c6875054a8a538790911425895d0adabe59c658c54542a414956cc526c4786297e10e538628a931a575430f25a85f8c698a99a6208a952a88918595514549893558c314ccb1a0a24c44cae216a286a88c6a660549865a98aa48b94dd1b0266a294f2da53853a925349292f4644fca593649c11322d2f27e2be9983193347d511190a707746467c8f8632a64f94d11957d3315126c918a2a4a11e54527634b880e249cab634b8923282518c33acad))))))
(br 144
(br 107
(k 6 12 0x15e196938a313f1821161166094e5751b049cb12c64f88b12633ceb22c539252a6304508991962c4759432ec2d4d3)
(br 93
(k 10 25 0xa088510629c6e8c516a25650852450932099284b914e1f4628b548c46891196172188c11b4264eb0c31c613a758ee4cca991b0ab93f2742b91b0c548c6e829c7d0b26a8e306f1aa47c234bf0fe4d86592633c4546e8e32ac2fc418cd8234b598a5f84e9964ad2312719699831465a462fc9b0ab0534cc5fa3e27e25d1b1a638c9912b0690aca3628ae20dd234a2a5224613639891a5647c4b88fa362fc6993214e2fc7b05107b1329b86309947c931271ba5582652323e6794224612919ece9361363f848c9b26416446c9928426c524cb236a284c95609928425d1b246348e31ba5885249e97e1271a625c3f9962443a8af1562dc1fc658b23e824e3199648c958b115e3583e885236538698b747c7180ba2c8415a41481d541264c50272ab87b24a938368732653309948c47c9ba362ca698c32846e982458678a20a24e95111646c4cd7d08a0a71eca116a0ce2bc4591a01ac8d2847b16e28c428450da1d4390b2ad25f4758a11ba33c498c207b234c31aa948710751231aa488af2364a46e88d5241795a45088d1aa948610e25ac245492ba494234c30ea2c8a492b05f943196949491aa31850d492a24d4508e20e2252938458d51564885584994221c6a8c32756908b0e222a8f96e0e2468d206903491b544710eb0eb1ec8d91a08d4a47f2846a89b16eac81ba3f8b24d44987516e05b892282a187f1d414a92608286918ab50429c368af234718389d62468d829e918a18b747cafa7e16e578c11791794f494a3627e51c4ad9f2f29385e4c10c60a44ac91a7e3ac57891a363a80a02bcbf2843e89b04950c39a462668f8cb1c627e7584fc8d24623e50a3613633c38c8d1790c15b4a12be1968d89491f1c611a8d8a22c64a4eb15d29293a562c86553d29e4948a92b18233c2d4508252caa7e3043aa86918e305ad2716e919431294ac8d9252b29b8b19d6b8932060a4e11a8da6627e47c1650e49e9291642689191f10638c751fc8d8918918eb0ea9f8af23448ca18eb236b888d8758ce2bc19c50882236608c64c83a9330930c12641a4a10752bc630a115e4688a0246368624693224c4295d0ea244a093611a27e9389905253f50d2319e5a9724a84b9512520d650cb6865a6a57c6285c85f8b9156608659629385f94217e3045c93205f9324e84e972354508b487313a13a938a19722546e84e862972a098213216b314c122d1f0b92bd330dd1432e45393925215d58c9b0fe314348a11321261823f9330a10b92343f8c53264b8a19630e6454a98c11ba338595732c650d3f47c133304ab18a374658a193a26c1ec286509822d48f8671ba5c8678860b918c4cc33286b18304ab1ba50d530b919e49a4e9584fcc515f099abe9fa5618aa489f99627e18126a9f96d28e57d7932a5754307719616e32cc112b5fc970950a13045f53f04aaf2948ab0bb96a28cb947c5945cc9aad658ca18ab045982234a1a669ba3627e13606726c43ad609926d4126629d370b098aa78948691825f8264c52525251b059053cc55c4990a73044a8691624e8ca8a116a18a468bf13618a9397223627e53d3d05ca7ab784f4b54a49b8ab93f4ac2829e94732d4319d35450c26c9914f49ccf48c0e6919a638c274b689b16319c57d3f0fe1729a8b73ac9f)
(br 149
(k 10 23 0x11b15e15e29c4f4c51426082c4c119f29c9f06295e27c2bd7b14e918dd060d231634f49495e3324b9272a20498af4fcb52d60a8a7eb595f13d5e4c294e5b4aea364549b11516d3143d9130a913322c3583f88f9164f4b298a6085951f11e4591530452569152264c12822da9c98a2665f447862a2a3da4e07d1424941d48b3042a492a2a5781cca15948f88f0ea574be8b722c9e8b146c2a44089926c2a4264c518222c9709391b3144cc4f8a647c949251625c80d2a598246c4689b08b3148a86292e57ca702bc548a124a93a2a4a8dd2ac2a28f87b15e4cc6e9be09c9569380ed13264538b1916156c9824c47cab58d7b16355c9193f33c09d28426cb148c1429fa362261269f98a18a162248ab29212e2ac589321a45383f92a32223625cbe8e252450c8d14f07b4fc918df14e454a12a4831ba0a14fccf0690992541e88f1ba2c4594a708322cc102c46f85216e0c86d072949490d22e2388236bba525c49c91302d48c6e838a924085591524629211a24c9791f14e509154a4a90a112a2e25498204bc5951b0e63d8df2848a86f92f22a6291f2a4142252b287f11a549151132d48f8951ba408948c61525584a98211a1c4608ab1a4510b133c4b0b492e23615246c972843687b11f3044a5230950af152508ae2463088f9231ac2751508aa462c42ad1f1fc46c4e858858942458a92342342c4408ab284204991824782465484c92e1dc5bad212e5893d1562364fc2a52326e2aca108f93715641949454c51231692bccf1ba2c98628622cb683e8a911b4f45c8bc92751c9d0548b51f446cb907d4a44fa661331f45c899a862c8918919691566091e0a90996748f2f28a85b860a861829389391b04c93e60af21273048d91e2466f89181659d2f294849c7d21c23c991ba459620df27c1f4950632525494e0a963453c57c4c94e2969992231a9e89f8df2664f8dd099a362c845860a362a2899231be374b122ab38998498c1137332919695943989391e24631a6093a266558608df2e42645a92e0a5a465e5651be4cd2909ba7e9e83044b8c322658d652da8d86f9271564dd15314cb09f13613633cb90e2162468a10b913622ca709eada61865a4e758e3)
(br 156
(k 9 26 0x22a07d18a264ab13609b5bc9492e8982648f89316a29c91a264549fb5615626d7b093099314518bf13612628c9989113a5393f22a2d28fa9618a3045187f17e22613a5fa464bc28462a3e12e4d8a730c09193a5091f30c5249f94e23e29c2851315626c268144a12742bc750c3234970a72d4284c50b290631424c753051b0990c513a47c4a446cc51825ba264cc8a82745f85f96b4552323e1422fd1b28c44c47d1b1372869f810e62828929274a108318a274992ce9184dc999428a8c130c26647d410ca454ab20424646d2930a3045049d0b493a29c1225ca5254829e5b89e96a2ac81141264b484c982628629674541f46285c89f952469151ba2c99622a33a514579711461469491f12e8d85fa6613229c5487513a0f4329560628fe2d46e89d2ac1326092e2dc314af05a8f6bd848d6b1ba5189b23629d130305234cc58c1652725c8a86a94e12651851823459264a08a727449c671be14948c5393d4fc4d446a36374cb27c3142742645482669b8b221cc548cc329e08326628a629861ac4889f47c48c548c12ce3f89f94e1d429291830cbf252374244a759c30410e2bc53a2a5ac6f93348c6192706194259d294dca786e8c147ca303051b0a4a4630cbf24e518dd18a4985c52318a49c16a628a726e8d84fa660b2352488c527a204bca5211a2d2525230a4a469393265826e2e9452ba4d5850c64f51b1261fcc113326a53c8fb222d4a094b12e5a45bd1524e374ab097052d6f25ca2a8e2448f83225056b36a69ccc9795b4b895326a14b4cd6f28a05e57126665535634d99272baa398214b2d24baca0c1971594618cb16518cc548c2364b8a5a462ac1aa3283296e5b4c14f45ecb4853a4649c55c65ada246a28284974d448a523751322c2ac51c9993e4f4408bf14247c618538252e429c29d3f0ce13e8d8a311b2ac47cbf0a722c753ac58c0f69389b02c6cda4e4c89d14e5594144c45889986678e3)
(br 163
(k 10 22 0x24c9193647c4b8c12868d9692824cc12ea589b09b1ec5f8608609522c48b057493152a58a728662d2308b14e0bf2a4539824a45c89e932558cf44c6e8458a096e2524c8cf0952e416e539627589189b123182539a611b1563751312a4fc25c8d93618246d2319e16e1ec1a45049915613f57c608ab1ba589292043146d0b4ac612e3791b2e62369f9526589f9be18226c44d2305911326448ca2a5212949c898df236574c6a9212748c8d894a26374630b0a4646d3f24a658b2860ae6494ab19e45819e9397e0c6588b71424a45c9d64882ac314a183fa4e53c3991b1be658a123e548142b993729e548284918ab2a5430c62868f9862d615e1ccab0c14cc4b8a9a36898a19d613627eb584b8a195d48c898dd46c54d2709b0d648c73061a363749393f0c11cccb0c32ac544df04897e2c4eb20430cbd89191326c558498c398648d1b04e9526585f9d61562743a89b454950509826989b85497e58c6fa4665853d2949c4cd8323e25223e4dcc346d233154f12e284578bf26647c6309d0a13157114e1862468d95324e47c9b0ea33c23e3746798b2e653d6324e558a924e164a08992ac949770c15a43046d23625c6e92309724661a2618626a589d634c8b20c1492fca7837d2932c5ba466bcbc84a54f2f257c92a4e31455d4323e27e48c48d490bf2ba6149a9372bea191f1ba8d850d27236558cf0cb15630c1568f9231ba2964b86098a4582ad2716b25c52cc355c142ae89198657862860a3e25c578da2ae252658af141172558dd20422c6e84592e172928ee0b92ae52c9d1321ba8f860a4e4a89399e17725d1b44c1028f8970bf33c618cb09493a5b8459627583049334c6711f09991b2ac17c49d691411325a5630b152429c4591b24cc11ba8984b88998220c9e92550c4d846c94936918304afa6622c94862a2a11349c8a92e3744542c2ca97149c28a93a52918948a0a46338938c150c4cd3f05894e3051b08b37ccb0c11561ec4d92912e69858d1333c44c5889191b14512a8996e1963e98b26a1728f8a119e1725588f97e1952c4559290b1226c58cf14219e5f85fa3e939d64f8e3)
(k 10 23 0xa10c32ac6d11a2643b8cb23630446c5b89b1962ac32d1512333c7192a2c424e25c5a4c50998a353c9fae6574cb0cb27e234c323e186a18d31c62f6156628e314e12e4da2614e15e618d31aa5082ee57d7b25c57c284ab0ea194be8b11326088d2468d9520ab254eb04ca662bc3e8a12a215627e53cc31963046e93a14f27e618a31722dc478ae13a2a44d04ba363ad1f0af1842ac758ea13632c48d3f12e196758c1156374b10cb12346c609131932ac9f98a07b48d1511315648c7599e38c810a793f48c24631460a666589189949c30c971372bc32ca30cb2dc32c4dd3d46c2648d8dd47c48c9494e11b2829b8cb26c0a746d1f24e374ab09b16e13646c6094e15255855932898d317b1867582c4a318a3accf1c6458a59130a599613f32d434a4538a30a7ac219618f584c5106a79672865153f4a44fc6f94530e5195d48c24e2da5e529094a9624e24e5e5295244a5532a2b299650c3044d8a70a728c57c5e52918a65a26b18a085fa9e24e0dab889925e25c54929282116a793f58c248939632744fc22d712ce5046fa6e1b45f49548c2829194f54ccb24a8a851a3e33c44c1169389904c88f0b50fc8b48cae84992e16a2886d05a98a274812861823b834a2627eaf9962553316322a204099a921f45c98226454ac64a467a265585a84796f0bb94632c970f62ad631823751b01324e96d26a5ba521fc498a793315629cb117233c8f9d638c9108b14612750ccb14e4544a45ad15022cc5094ac293a9e5746f93d32c538b5a269184591326c27a898a72ac27e4dd3d05fa7a5389718244d1b12333c23e18a9989d14e24cc109b9369192711b2dc2ac5c8b787f2e48a8511829997148c49c4a5231ba5889497124c1568a92306ea4e5894612948ca70585233153f091a7a8d8a0a866580b12bc9316728d232662ac48c4a48d98a2849715d5bcbb83153308b132658999266085a4509828f8182658608f65dc8da66538dd44c5ac26e9395629c4599eb18bc8538b1a2628494a7a13244c9a96213d5c58d26626a8f82c49aac62743f9272ac4f48997e33ceb054d1f246539512521964b9a61670c524c3f87d2869f9632ae2bc14945429e584a494348cafa5258ccb2a2938a723e19632a32c4c8a112e13260a7a50c24c9d1232c42d46fa5247c37c9e9568d8cf05c8ab96f26c6a43f956578cb16916d2ca918c149c2ac22cc147c5bd1b19e8984a52324e46c4f51314127a24c9fa3e33ceb0a724669afe38c9f))))))
(br 149
(br 113
(k 0 0 0x0)
(br 69
(br 117
(k 7 16 0xbd83f834962164b396265860942162318b505395a388c954429c8d0568852c4c30c333c29ca795307529a11e659335444e51f0589964bd2919e8c8428c10b123c4d93919230c65a6a13e29a9988f16a24cce8cf49c4a4d7)
(br 111
(k 6 15 0x6282c4cb16e918629222c51f0ce1ac4c85122a0be1ac591065083f93e18a5788f8952ac246628ea1521632c4ab29c25223cc314e1cc9b)
(br 138
(k 9 21 0x988b114252c548c512a558b70ab11e1ac5a95e11e65aa615615a15a65a9a284a88cea4a32537065aa615a558a10d6318a58bb09d32c9307113305149cab11e25c2ec9c89731449c548c527c27ca9b4e16b24e5593a0512acb70ab2a253a3e0ab093956a98da0da6589384fad23f84791f13732d7b16acc8a98cb26c5b42755127e61823c589562dc4986b27e1060f224ed78d191e5586b0a59564fcc896e156bea3e1569b8144ab16a24caf0ab29c4dc54d1f26d8b25209e97625ea5aa607d0bd932509769b8bd89294f54db305a9420b7132bd86b18a1ecc314b23c23caf14e9483f84c98a18a5d85daf627abe85da6ed283154b32d230348992d45088d0b22e61652846c56b09758cab96a0632d45b05096abcaa219255c6296e12f16c619735b40c326d570b53146d0aca3e156304589b314e06e6198a31e13e629524fc5b4cb4cc5444bcabad62e65a93324455c54c5c49494e0da6189ead6b6829246ada998b56340c6ab9b11061b12ac910b10b8a9a132a4af2149265996352709f9860be998de9260a930c4f1792dc58c61c772ac63c8f0d61964cc9f14713656c4f9735fc16b4f4a395661d1f5ed1b)
(k 10 25 0xbb0c51821825da3218a1a54914920417d290f21361866293209b29c2b99218218a2265382a49726d5704c95627c5b8c524c44ccb16c2b2508a702c942c686b0ab1d430414450a320a29c8a8a525d8314ac98a574c12ac658c310e2dc2847d0ea254468d217629c7105089f2ec790314690a2608ad24c3148108caae31aa385da7a16e8f9320ab60c9f8930af30cae91f5ec2845389311e47cc91b45ec2a2a5935232262c38833061314d4b28a4a9a54433ac62fa17632cb189f4642ec4f93f2dd5d0cf94e374948c530e8988f9472f64e44e4bb0d20fa3c99b0bb61c51d371392656b634196a69712ca5b415b5345d5292a68c9492ca3144c53514d5457909aaf223ca891f3043d82ec53a3e19c629571514fc29c9f11e44c4dad636259c9f84fd1f544bd92f2aeaeae618a27e5d9ae48825cb1053913055a3e4992e1b424c7b0349292844887b1921acbb5445444784c88f25c27ca91291b4c504f932988dd2d456c11912a1b46ea3ecf84385125c47d8706e182ab82385645488e60823a9a0c6982be96763c5898712e2ca8f88ca624f8c798751c53427acf94d27d372ac24c5f40b2609066286b14e156c8849a325793f0568b51522c43751f1dc2c497097314314af0850fa2626291e1522328f8131ba0dc9d30c6b859c930a88be30c4c5190b127d3f0c14dc27c8f32c047544af0be13123436a3e15ed985393e11ad295d0a69421424f8dd0932c4488c14d432c254712925753f09f11f07e27ca125234a4c86095e628314972ae2bc5f5770711263153f1ae51c630162ae9754fc27d51272b584aa5254c5754713f31e8f85ad3f2ea9881472653f2aeae8acb06608cf8d726e55c57ada1829aa325da660cb3046e8c789c9ba25414d4f0f62f2659310d613732c930fe0a90fa5891e9989b09b2bc32cb70c106e88562c548a12625889327e25c4d89fa36126578b751c6b86b86916a2dc65853cab1962fe4f8af25c0ca28e5593e25c358770d39732ac8d96512e1aca391e2dca78af1ae6083044295625c23d1b4c44dd3f08f04d48f28e5593e4fc57856c53d331029b9960c12ad1b1ae3d8488b11324d98a1066783140ee28815a508991dc6d10a498368ad982999563740a25592e0be4f84e8c510c2c49989318c13e559ae33c162558c505d0a23f80fe609562b4408da25c0c5094ab0fe4f8cf20d1f0304771ae5587f1961569b86b8af46c614c52ae1ba2ad5106b1ba13a4d84e99619e6b8c609915633c530632c418cc119c16e488cf0608576f43593719e3f8144358fe33860857891025284ab1923690618f2accf89f01f59f2ac43a3e0ccab8b58ae13e4e87b1969989984891f12a1ec9b88f9422f80a23395614c3d8fe35c4e82f99e2bc4f82f89f32c932ed27))))
(br 79
(br 111
(k 5 8 0x1962c4a9858a463148a8988b122a9385c8ab20c58c9b)
(k 10 30 0x5f56b03f97354cbb27e26629e2ae1852e43307b275331ac2d47715304c8f618c6b8358b1182215574cc0ad1fc4cac615e9984f06e418b511e11e339561321ec15e1fc7b1ac6b95311e19c5d83708a1844302897217255d530ce58c2d4770fa099524b591f25c770a20d63e976998ad09b8d68a86288617631818aa98eec981986758c2449996208eb985884a8912ec5f2ac5b8d711e2ba4185599e2980fa2d42996215351cbb18d0ab5a51f0c51491babe85595e1ba3d8d711e9985a4268fe41b5a33ca8a860a647c5d87f1ad19ea19630b120c9b02d85926a0af31429a66266589562a2678b744c1531dca18852ec4d8ad04dd3344caf1ae2265b88f24c0faad94705527e19c3c8c1152574a89470992f250c9887d2c418a9ba2a1151f4a193a099314b91fc28614c9895128e2c47f1ba1328a8b60ee055a66504ba98a156ad95122a1324eafa4b81657918a4c44c84ccc52e4a197665a4e09b12913a164c523e5d89715e91832c2b6898b723e32c57932544196628dd26235c2ac5323e25d3307d24c2accf49c09349cc519e5a923032c9ba662662146793226c67498867c992624cd5307d24c4c56356c5d449aa29383596a1cca18665271ba8f84dcb548cbb11f29d3905892247c2be48848aa21528a939091292c684d8cb30e2d82dc5d95315644c6592223c3d88f95716d751130a954c4991f27e20d5b29c0ab176c688cb0e31aad8c685caf22a4465870634ab16ca393727e12232ab6cf8136398ab02489aae31a1762159f09e26c2ed5707b136122428e647c05b936324735cd3f5d4a71b447d7b0ad9560ab0e61d4a181e45f2921342aca7039ae629aa99432e4bb634898da13d2523148511e17635854c1cc6d2ec0e6215750f20e63694e51ca18baaba4d84284a0a754c6289d0ab1aca18b656c4184e8a744c1823c962ab8bd8a732c1e4262a991a2c68c8c91150289725d83198a051152ba839953464ad94e0c665ae6176a19131ae489320a74c429c2c8851ec8f86b07307c2e44689f8b946429cc52642621b9150ec2444c9152741b4be89c95d4641722883194e9a82f87350cc109504c8e63588c97211c1d8530cc2b2264b18a967cab86306344c0da538950d611929c35aea3984289973c56dbf163226d78539761431cc358850862a447b1e1724b85684c9763e81ac992bc0a755db308e17229a56cc515901e8e662982af8af88d4543049896215f2ea3997622607a47b7e028a26cf9876bc1cc0ee39b3e44d8f0772262c4970a91722549b915162578a604caca1f44a92e2c650c45498b9e25c4f10e8f95612a1762e4328a62145687d15b1623588f05093526e23454b3e5392601f4af3144e8b113229c2185789e61c8f95615222a578da25c2d93f20c6b84689708616c558d984b1642ed5326a1651773144387525c4c86104329c4e8bb57c6cc5589f93711e19883226c78af857ca918a9893f2c4cb4cc05b57c4aa9a2c40735d55f085314ad8ad23e0a74fcb724e4d8548ce1022b64c93110a0f6454a71152c4ab0770d60ec2f8b9142254970c535c1954a4931422c45595e02f932255430949432e48d0ee29c67ca188d21457cb701b47b2e42e5493141921ec8522a25cadaa210a264ab09b10a9384b8938be23e254939324dc4cc3ca2a1d9765aa3617947cc394f24a54ca694928256cab824c26d232ba9f84fc6323229d5b2825d819cbb4f41769f9672be3f88f91946ca38cc829d391aa5d91a16728e53c1f9532ae62c3d88f28253a6a28e1aa27e6044313551ca71471aaa984d4a70ea49849ac62a6318ada2614e23d410a753d510791761694d4b695d08f92a5da3224a23e9a8c62325c8ae95a0d61647f11a99927056c255331f493899a32ce9471a915b6442c8b959c1fc8c89b1273040fa1f95310624c438631325884c9724a4164a88472ed7932c0f64c8ad11e5a846cb135c2744a88c9722d420c9933ceb))
(k 10 26 0xcb03c8b504b9262bc7b1225383144897b16a4d93222a3460e8fa05793f29c5c85f23e5ec9b30e4184b8af4cc5b8d70b5047cb53143149968c16a4d95d13a20c510af0ce508d706292f14cb92ac2f6ae89f89f9874bc5748f12e5a812e2f8832863146b8731453312f11e5c9968d8558fe54808f2e48154450c2e4b52a2559190c21f453d3126a0974cc18a4c8418fe55855a3611e285130c5226264af07f0a7b7a558af1f453c8f96e35c3144c51512e35c9b033a6e46c5889b13223c1324d81fcc532c478534c52e41444b2662c4ab0ab05146c970499965b8d72d4a949c08347c4b8fe1d49f8a713148c5b8af0f63144d9be0af0af3141269b82b8649652bd2f06d5fc2c53f29c262538988a22c4568be26d5746c2bcd297b0dc31569051058a362f84f0e65a84ba9e2368f82ac28416d61ca126e14e5790626e464c51372b51b1446594f4cc6f48f8fe12e30414e578da4cc5aa260511fc47cc50ce32cdf2a44286b30c2e4102a896a0ea4d89d162758a09352860a13acc31a764c3ac9b04dc5ca4e12e9984dd274fc4dc7d1866587323e29c26e6186586592e0be32c672d411932cad92e68c3a89d16218a8f88f8cb29c17d5f0b623d330c30498a71445896a23c9b1330e626c5b9221965ca3635ca90b3a362dc5387f11b4cc618eb44c0731322662645a88f25c0f89889313a4542c44995d23e2755919c6ba3608f96a1d44e8b119c5c8338fa4cd2715d01e4cb18a0ed2712e2845117244c7f2a4ab061b1a4fcdf1dc2520898731922dc9b0971921cc56986ab8b50b99226594e2be14d30eaf9514a4578dd24c15e498ab1965442b64b86d30c3aaf68d8304559260c924c988dd1820e63d857906016d5f69c932e63a85692e1564e811e498832bc324a730d1b0a732d3304b9311ba30441a36244b484ea6648c24cac89992e13c1d47313a13124c672ad1f030c8c94e20c358750b924c20c9b16e04b29c4d8b52bc29d1f0b519d1b4fc11e658fe12e47c578ab0670408792645787d24c5089112e2752705b45b95f29c5586193aab85b92616e4885b8ab0670bc8ce558c915e284932d430d3346c0fa8d8488b24c449c8f1820cea787f09748ccb45414e558b91966f83a8658539265693d1924a45085396a25c2d49b13a2e4eb075aa22a2898c333c950a10eb2e46b8ad0b5132938c90b91dc182132266469568f97b0ae1429b95113a0fa9484c83f8f60fc274558990f6b584c8679721ec4e83b942172609261266581851907d32429e6788f9564c8c10992e4830268d23241441baca234134990790511ac9289b1961dc156b28fa1c84fc609323a8508914543083a8692746303a95613424579133039284a18592e43084cc6b1429b81d4489568f84c99e0f21725585c9822446488f8a119e5aaa214b2ac122558d68a8a69383e9650b9a7e0be59457d9126454ca70830359322a653aca57aae24c1f404e368a1894a622f9151434fc3daae3985788c84c95e4544906e286649860ab4642f88d0558d627e0e2278ab21c4c4285352a22f88e18211c488ee1924b8238992bc525431510e21724689915150d6504295e29c29d1f22a3743d8771cd330bba666582f86b1322dc1dd311362345454317902f13317d511514f46e9152622a2489292ea2842ba4c4c915a4ca3e5aa3613650ca39350a104da524c8a71fc1fd510712d45449a83f8b22d4bba662be1322b45926a2783e88d0712d44a4a593229c50d2347c26a46846a3e29d4f09933ceb254bb))))
(br 154
(br 79
(k 10 26 0x91179035962408b9141314cb0a0996518af33e0b93040b92ecc153c32c9d07b4948f8dd2fc5048f1ae0a60c525ca914232425c648b913c2e4390534c511e659222d2a082845aca098a5589308b1ac18a4599615604e88eb4a72254578b1a821732ad47192998b88c26082a45086f2822e42898a05c98a658a314223cc58bf07d1392525343e8b912e62956998f633d131310af2ec4e87b0da062a8a2f88982ec4186e24d6b11316c65982176176ae92227a5182dc1c86315d49c244c5305790c51422446d0bb2ba35c4186d25c5ac28e4f56b2ae5f92914635c7b22c30e128bf0b70513143192213722c93044cbf2ac418b64f42fccb12923e15f2e6c395d5149ea6210a5344d88f0a1119304ab1b4136458af8a8ae626c138e620cb186355c44c2acbf1362ec9b8f6152055aae57d872ca47c245634c4126c38da654534cfaf25dda90898c69565acc130e574305b115f05b26c2be899472e620cae95632c2ad870632ed4505d8ae956318830b9116898931b420d5756ca700f6628b123e5583d8ab2b42bca30af14e648d756c57c4b97623c2b65c9962e6524a3893044cc52ac44c9314e2ed5f05c8da23d1f196a68af91f56ca387329c2444a8b962cd695117967ca70a74f4bb2922b657c8f98b2fc14e2394723e595670bf50c22c8f15e23e418d71672a66585b4af82d94e55845a8e1842ac9e8972745891f44c23e2fca39430f65d8a6947051cbf1523a85f8c91444b95b57d1324c24c5d8b39962fc6b86ba3e5198299a3607523e0655b333e5fa6617e17c8b2ec418d726e119244939af32c54c1b42e431a6623e4dc732ec5dc931065382888b09129c22c5c8da4da3653c929412c69f84cc8f0c12ac5ec5ec24d3359c24d4746c519571294dc4cd270fe2ecd31be14635ca08a727e5cc49d6b0558d749c5d8a735e4f53323258cb382745c88112a6095b1261aa1825d8561745ac8509327a3389991e28c4ccc913d2ce19eb58a358d1f06ba4ea982fd3323e2ce0553051f0534b88aa6087d0f62dc479261cc4ccb997e538539195746ba36758e3)
(k 10 24 0xc95ec7193f0de22d4f2821d649c5cd3f0eeb594b17650cae92518637c698cb2a64cc8d823c498b591618a3058b262574cb23e35c5f8af11326c32ca307d02843c9824587d0da25d1326235cab2c49f9472e24cc5586195b4a46b899a720d729caf09b2fc1369f8af1ae30829ca327269c9497b1568f81ed3312232c4fcc33140f6998c1053906ab93a15e2e62662a8f62dc5c4a312f0f63791f1ae32c1dc6297e14325c8faee15e2acbe8a10c921c51d711ae608458594c12b69995117130d850ab0c34a4b8a62c48122568d70f6187252a2a2632ca711f2862fc578d727e9982fd332ac16344c6594e35c3098a288618619424cca49192ba15635c4e4c30568ee15156d6729c4e46c5332bab6856ca72924cc911b31ae458adaae22624c658d714630c48af64b85186188c84f4c9284a30d732ca709e94ee28998115334e44cd9530e6f4d88a32bab686c4bda3e2f69e8c566427a51ca71623155730428e998b89469f864830ca3129325b12e267d315bc0d24fc4895d11a13959c6593f4cc931022fc438b703a94e518629565ca3637c44c50889b161d46b9432620cb4cc142a69530c8992608d726253857af68d92734c719520c10fa374bf13323c2fc7f13a4c49b844c9347c4d82b65d8dd2c6999560bca962e4bb15223c2e5290c144c2ed3132c6788f824c518ab47cababa13a6184983d9929485c8498dd58c4081d563304274a112247c1863d992998284c927a1925742451f22cbc8a308c9825242fcc919b5ccad82451f58ca3a66192618999962e4bb0ad25223e4cc0de3aa8e0a25da325242ac3a8f211e244690913744682ed292322a4a116509893357c9485fa9aa987b16525c1514f49991f28c1ccc3322146ae84a4a315326c61a8ab384b85f97624c1eca311e4599253a361761371220c306b28ca995f3255728a5388313a32c61cad053a8aa3856ca727a50c4ea6614e66d1f09328a336bc97118628c2dc9494b1ba1e49109b0ad8bf26eb294e14e238998e626e2fc8f89328cc90bc8631ec6188d2520e68c9422e4bb46c67a7e37c28e28e49a36324948c597633c28a5449f8872ec9494719e28e5f8b909b3251f0a392946d710cf266939d638c95))
(br 159
(k 10 34 0x16350ceb1435443ad1914657c629292624dc5acb18d707b26c5d860d2350cada4e4bc6f89382520caa52544a486319cb514f18a25cad0c522c9314527458853d29455270b7a9e4185684c83f94f4a413262ade2c41fd1549c3151927a91830e9196b49cb3a8e094a4693a721225395d32c8f858828cc91c30b128d5d1195144a4afb0e5389e95e0b53144e4a393d09b54467c9313d284988a38a357ca70a898b18a2641cd9f29c4997b47c3243146d2bd6b1ae19f61c26c28661cc522a4dcc592f2ce4c49319529cae8b12d4a29968d858ccb28e4bc5780a899257ca728ad4864b3650c3b8bf0ea4546594624c5785117251d1b4cc18a02f9026285948c48cb11724cccb23e6f952026c7d09547c539760f650967152059314244bb1521f48f93a0c52522c464b4a47c650bf205232a257c22ca19b92725c4b0a9e544a398b39a28edf88ab463862eab498d654bd828ca1a9eb18b28b79651724e4a8a9e28cc594761c988594995e4ae818a8aa46b58a2828c995755b24a65828a5954f2861021062c9322c28a9250995046e9962bd5307d24a0bb0cb2448aa9e5ac0869494657467a4619e5a97e35c8f892867865a8257432cbf16a50d231024da4e0b916221454851d5d2464894e19c518af0af1274544e8c50bcaea53932098a8a48ccf94e22c930af94723e464a897b1cc2786712e14629c8b0a993657ad623ec3815f3249494e3984995e16e588538910f222c578a11623284dcaf2e4518314af8a221c4c97e5a857a662861272645381e49b26e1dd432a25a9330ab8a72864c85304c136ab84649929c8513330425ca309195d52421c4656b4dc26c950912ba28629262a6626c244b52fc5ac5f9232a64cca706d14e2a2488a1a6628c588538913048aa3e39829c7b1330f647c910ce05f24426d992ae15f56ca70f648c26c8fa6e08d14cbf264264a30310f628c9384d97533e488792ae29cb52e4132b59330a4919244a701d5192fd5d11947c1f46092a4e976147574d71431792442eca3869d5b5149893d0daae8bcb3e5ec2342a55d28c1761722591911928e1bb1a54c3145394311a43a6665a3605dc2054f24e54ca931418a359332c654cbc9672e48a99629c4d9be0cf49c8c846c9e94e2365a94f14f18c41a5224e9288ca661332728c9272a28f85ad1958c28a8f8cb136594a393d11933c5b84daf6919d64f818a2a2538949312864dc24c6d07417b56cc528647c64819c811752ba455bd1620e96a51401d29cc90cb24ca32662b626c6596723e11f464bd9924dc0625795a4e41cc4dc672d418a33a962885a8454c94cc538a35bd1b1be54812919432c8f9be46c21c7d1424e4831470c507f51cd790662cb39635ec17b4553729e18a8c89b14629c4e87f23e568285151263385399218aa1952918bb1d6618d3)
(k 10 28 0x13950ca895715113a58d4109b28656cab9474f43f9d613248c459472828c9292624dc979131570a7aae26cae94617e11653c4f8ba8af28d3751413e5745a976a185d826d45574a78b556ca38a18a331a9485f52909f09516320451af614566c3f8592c225c588a7a52559321bca88358519451eca395113e13e5596a03b2bc2647d26d131391512fc26d5b13950c6b9d69387598637c71803f93e8980ed135ec2aca311350c990a31362ac408919623e82544f9325d853cbb22c17b2c2ad8b144c5596a38ca09251a632d271be24e75a924549991b2a609ba2a50c2d413d6328e23c5f8a68b7926b19514a48b04089d17e16a479164c89888f25d270e635d3314311512650c9eac629ca30534c10da26e8a89896a13251d872e29396b54c26693a8a0bf4a4988750c511ea795d14e24e9b93d266a581d450c479325c4afa4e4649e8a72969c84ccc537c49cd332c28e266568c11274e46b99624e2c4a34bc31623c59c4794e8a84f8b24c4a18b3ab61152fd290972c411511528e5885a98a93a9e147146a793d0fec38a72d6574454b1899062b3e4f8a38c6b1e12218a4f8b19a313ec595b49c8b115127304ad04547558c4c9469982d458a4e3388a8629152b499a962ce18ab183154d2625c4b29472869394b4e40ea628628fa24e478a329613e275672624b9961325ac4e95d26c57826d1514e14e3e89991e14e9894334d23007f63c50d470a69994f49ca98670e60931625752728c2a699a5e2d42b693a9637c69996558bd92913328a0292645f89b1332bc0a4cb5a42daa79712be0b49487a32229a99875194c5147574177304a68c94cc91b1614730424c9729a2c47352914d31464a8625e23c24c4b8488ad32cc516212932d232d462cd30ad9a6b3a2611518a919192724dca193106252351c4dd392c65bc69a66246978c930c2344dc6583ba662fc64ace05b2bc6184f81c96723c2ce478b393e9198b0418fa146b398265861992588998ae8c326d4315d18619612a09e25ccb1a61a656ace1964558b0c150d3306523250c5889493356c286ad8d31723d86093364c32d230d3136c58378af0fa2665f88d4544cc918c11a6478b611e246232aea8e312a2830c354e4235151249d1330cb252312999629886589f0cb62c648ad1330379965acaf85f45432c8f0751ec4b847a46b384ccd320c1ec5ec5a91e574618df30a15e919361624cc5ac9b252988998af96f15e34c4face2545c88356c1671bc9895b4cc4f94b1365fcaf85fccb2c54309991e2b6a18b11828992613e34c1964f91e22a196479160ea454608ee0c144d530471a610cab8948519233424795b08f4f427d332a23684d94d1ec1d432897939226514c913e6084892e16f097624c918b192918ae96f1d44a4ad07b27c698fa0992662388d0bf28c28cc915f04f88eb586a61c27c8f0b534d1559c4a46f89ba2a13eab89bade4bc28c6196e57c69a6253826cb50a6844d872d4afb52a3805058a8e2c8a28ea132488a3a3226264453851c899565a84185353327c488c3abe6589995e30c8c8df58c534b296d28a5684bcb5312614b28810ea26c122a6a3252cb6a722325ac4c4b50f40a75149f3465d46f8c35f4c51ae8da9247ca9))))))))
(br 113
(k 0 0 0x0)
(br 111
(br 137
(br 103
(k 4 8 0xb52d4a917d2e53716613e91826539374648db)
(br 108
(k 7 19 0x2cd3d0a296e6294112a2e40b927a9d8a34dc5c8a957cb72d61ae8b85b91a11ab489598628aad8b10b736d190b88628b94742a29d8b74ad192a63d85f8d732452818a23c9e9355c4c31ae20c4acb11922e4dd13f17e20c6d95325e0c32fc9da964dd31)
(br 98
(k 9 22 0x2cc45cb927c4c8a90a531c45c48c698930b911e34c5994130a8b88116a9c827a5ca2e37434c6eb0a0a14fc4d8b20da4cc4cd636b44fc4d8dd12e53c8108c92e5993e0a088f25c2d4814e4534a9ac654858ca1020432c9d8da50b322a53916a12e3a98e27e2d48ca3a5881368b9852a648c4dc5aa7a0532840bc9727c2d4910b5474698dd2c4b8a4209f284d105c94613e4c8a119618e18e9b863a46464598688c725c5483d91e1424649197213b32c548b315c2cc4c9ba26e6996213928258931027ccb2845a883172348a913240832c2cc5aaa62325c8d32c4630285392f2272a0971594549192b62de128c2aa21364c8284b69622c84e4c296225454a7a8ba562e6a484ac2645e52b25436a6e45c5894504c9460d6959062b87b11629ca29330920a99065143d9463984b92214e3293e0e612e589362720d64c89b0b21a424cb12564082564193226c4098e1621641624f4b1a6e8c8810de14a4196929231c6e9661194ac4d83298e48440826c5125c4ac26228a460628c8b12cc27c144a327a264dd2e420ca088118e6896e054ae24f88c9232e22464094917ea285dc8cae26448f081232c6833890847a2e9185997e50469919025d1748c45cbf2ce4644654911ea2a72153204142408c184b8815bc8c91e128a98a98ce5bcb11ab2a44881326eaa2296918d32924cc591330fd2b0a2a920a92ca55d8548ca08a8a328e9861061a44b8750652320a126c7b2d227e4c42d0c626e126638ea0ea41825ca71424c55f13709b8d657cc4834a7650883504a901f9424f82048b30c0da165191a22044dca914d2725096212e122292408a70d29b96e29213f26e4888515218647a3254c4ac812ccdb)
(k 10 26 0x13e4a87b10a0694dd652843a81045709592a5088f07b11a03992246a8a285192cc26e4098e6d8a316a2fc5c86988d1532d46e8a917e35c5981cd1924436c9b8a91462e5332dc54c254b92f42dc6e932035a8223ca130c0d65489710a648a50af11e2322f25e9391065084a8b30a2a8223cc315e6d8b70651661224b84b96e28c578a503c9425e88b9969b8478a116115236cb316e5a89914118e6884e49f8b709126457a666e83e8a12c29189988ca3a5f85f99235c9309309320425c509665942a8204b3214db1331d4284bd14a2646489c97e9b85993710232850875186a98598c90ea2f45f91e08136c4c8fe12209f4dc618db2c25086da7a658c71ae0f252c9c9ba2e551091952246498918a31392464a8931392a4514a10c25e81fc258c32fc5089b2fe4c84e55127a184a51170cb24d630a91d429656cb312634c52c2e49894912e4d4399165f8918599721725f89b47407f48cb358cb70c714a648508988991922dc930d61d4d705fa3a31cd147c2841ae4989da665e88f1922e41261665c89ca8a2a4b797a4dc7b0934f41d447c5c9929183e8d713d0d71943995b1364ad1903e8954dc8f97e0d226410a9e91a5941ecbf26a1e4648d31365c89a9a25b86b8d119623c26e2a49313711e1d4a892332c4597a31c6493e0ea28a0d63a93b4fc4b83a85089b99225c650a908d4645087523caf26202b9222a5372cc11aa28912dc2545089f31cdb29c3241ec2dc2192e16c22e648de04a9b90a1f427e6486484b8ea11eaea8a1e411e4b90a4c45c89f88524ca70c9097214b287d262918649a60b96141d45c92e2323788cb2a5044e44f93d13f06b58c8d2465441522f4478734647508d2e412e2087d17242a8a17231c2324ad854dc4694b28223a1d5231e46996609c89f23a36d19296a285c99234c9b03688127631cb3132324324b92425080c9614b92142f86d1362a82322722725c88a1f4a8a8a2842a91a1e469996045d1f1a627a3d9921a627a15410aa8b0a0d57926647c4f92e27e34cb32e4659692821a61a6958a684d93e5c93909e9a66494229634d314d407d4f417a3d8548fa988690639231c5190bd0ce5099625cb50b524616ac28d33442a258c1e53d09094d11e514aea7a165390bc8a5a729e9612cc649425286583c9660811e4b48c92942a81f465a2e5a8d11632b64ac9c89d8b0a56a888b92b4f535374b1))))
(br 139
(k 10 26 0x1624d82c6b99562b24ecb18b126c4ad390a94f4b313b2663b826cb32564ecb18c71522bc8f14d2ee28a535850c5152514b994d27aad859a761665352b284db01dc27656d3726ca109102126c429562c4791374e49e8a9085284b30790f61424b85596612a9da5613945426d45234db5040ee4dca1012629ae65584a94227c2ad2b11a314b30154639421421623a8952acdb16e18a618b291a4da962d40db1d52b28a2944a93f0a29b62a636c6393d16262a82059ada50a6e27a5a8bd32c2522da2a44e4b116a628bd2d26052b48c48c2465880f6588b31562a24545595d48ca112a1956d3022344b9274ac4cd5f12b52c5a97216a04898a2d5730a32729e96304b966958790479865088d48c5582d422c0a148d4719c51c4ed232665fd3707d1d53d2d25884546287512eb697d2d295831523025a56244a129218a5a96930ccb47c15f534a293f2846192323e6489e91f11f314d30488d30c92e6594bb96b146192619390c924c659331a69e8648ea1394cd4916d0918ab1fc638a14f434cb94ac08b48cb998634cc547cbf031c579b610a9989517a5091f1863125dd2304988d01ac4b8ae23d3707359d450468ea5b45149b90a55842a526d8428930951d49192b23e5b89f17a5984a9b20a89922ccbaa464e448c504c91421926189524c26e919b20ea9597e1b60fe8f96a0f225648c5345452b2ccb913e47c19c2acb913705c89313e4e4b32ac6b0b91dc2e48f0b927e544a397f23e2bc6192e08b28c4f992a284b8b926c2ac3caea0f62a82e4852845a9621522cc285291450ac9451c48f12227c959790da2cc24e95aea2e42d4a12c45b41943aa8a4e4959b611a1335145c8228b2588912565d51f145093091926948ca142478a3a3e2ac2b25a8592565898628a51cd90c3254cb0671962d432c918b512258875032d4512a6192e0b11462545aa464f85196314930c93a561865b8534514972a423c6396211e06b5d44b9529f8b736c4e46d92918e2525b8514588852564b9863642c4b92cc28e2493718e23c525452fcc504f96630ccf4641969b85098a47cd70a586b08b0ee5886292e958ab06293912a4545912b1d4156b187926e2669e89b97f4544991927c12633c792c62ac45922266284c32765989984f8599564ec678af2723253723c4ac9491913e4dc5989e92609352cc513d18aa989c9474ec4dd1509aa8e5c4d932c314d313735cdd)
(br 143
(k 10 22 0x29e919663242729982a52b13216e4a8289160c66484a94a31c4ad1d2625e85392a17a9f89595217a4c4c715e5585e9262724ac528ab2cd232fc23a04990e9195605297a5592729e958a713614a514c912b0b92dc4acab192096498a7a6626ca32fc58a964ec0c72542dc27e5e8c72c45e91d2725989548cb389ea92a285599e2ea958b52e449824c638b309530a5597a266166918ab2dc0c612a5597a2dc4d94e5fa3202941e5314ac154458559668c8fe0b312a3f81224aa325e93f48c1fcc913328424d152fc9d8b130c2f4d304b8834644653714a2d42cc638af09722c1020b122c972ccb70a91164382d4b124c4ac0a2958bf2dc9912b29523094a4604095256c419164cc4ec94a329f8464a95242fc2c4508529329184e5232542043289197e54c4fcb52a44e5730bf0a590615e5485497e15259a46b483186911e152328598e68ca5608b4ad2130c48414a2c45c9169594934c28c6199e6283f93516a2543a9150ab14e25629d1d2a62e48aa4613931c559191d43c8a118a4d428c29c63a46284b51a62f8284c71664dc69aa62320c65a8b31724d46286a06331c59a2a2462e46283388aa46315371a61d42ad191b418c262598ea3144c53516a1232e4989592728aa7658820d4516a4544a87512b0b92f49a92118e11a5485588d28c45431d230fa508959165888115c1fc1cca114e0c516a1d4c713f09ea8e95a2a4d42d48c94526a2e48a97a16a9096212e5f90e00b114c41942958951224386f48c5594a1560b51951915324408315ca7aa626e4648d2841424f53716a4cc1025093948c699190b5147284c51221f4b124c18a418591392a42051d0951fc24652d2b0d64d49084a84fd23314315190d627e47493156548b494b2c425291919119574a493511d471355dc314588a159c14a2462f4599260b324d1907c3f8ab0b12322392212a454368b102f962454bd26a18a9090e0952a42844649124c8a88c96223262a4e6199605c96e29c638a148c2f4bf0a12c42846d0b181e53d48c644b4881132b2836aea4d42bcb51234c47504f53f25412a58c458870faca8ea54c4f49ca5612a8e893832acaa58a3aea4c49a812a918a25a8ce0751692bd2324e5f9562725342153134cd11491534c48c8c50b3294978b7192244d7)
(k 10 33 0xcb1924dc5f8b317228e988c284a9661925f84fcbf2524dc4c459d4719b20c4a898a3a5c90a12a6585984683e8b32625b82cc9897a254ab0852c467848c8314e2cc5593e5c823cdb32c6485e81f523324618952fd454642521ec2149f2664751929e13e9e88ca622a45f895102264528c331409914731c24cbd152a08b91390b39568e8a093e0d9254588a313e2a491a8e0b512a27c918b91e49c97a0a38f227d41284cb0b552c19658a9e24652cb709f95631c0b156c5a92f15227cb695601cc7551c792760831e49f1026585a96ea094f027cab504639424d82ac9916a4cc9194f04a84191d454ab0ab1d432a8e18e9c88a91d2e451c9c8b916a2144c97a5f8629a6989a200f22545747532c4ca8256cab0539062a45b97e18a9181e4cb2045c85fa7298a4e1362342e44c89f04a84c96912a3a8b526aa086384c84c8dabc8d9254b28bc96a2ea254bc8be4f4b68a6ad228eada824d46b22a26609996f5d4990b78ea4d45faf20a25a83a8b52a45b4d95048aa62558590791f409f9315e4952caa086510a1468a8b50672c4a105ca2a08ab1655c6b13d0a7455630a91d45b581141474ab0ab2d42f4590ab1629884fc454b12622648713151c7d48c2ac919a66885f82ba4a84fd1d2c4b913127ca6b0a5d465a320bc95b246b0853a622de2549b0a08d65f9151314d42a47d2ac16553055a824f4bc8a9141144b514131c1468a8a711a1f4638d90b22c4b90b94644d4d30bf2ccb703da322c42324188f48c5993716a25c658d3314528254ab2522cc628c730c6d8b69929580b196699ae61969f94715b1632cd2f0b757c649392969e89993b1a6949270b124e2921969d92727c9c94b13f26a94865a8e156978c91a69b84a827d37276658c51661629392925e30d190a70a116308308331ca10c612a99899b3a5382665c8a119222ca71f41b445962558770b70c70b927c4c8b7192538af1351a2588558558a12e4648c715e418d63140214a72e4508af615330f22044882a24896527c528b13140d629c40853aca25c9f11a18a5b8a101aa6a1d4b11f42ca4e43094e1453d2cc1352c44088516a3e89f14a18f29c2c4b309f162284a3916294409560fa628b798e9481511457312e2dcb2969292294c526651c948b104a46b1722444b8a12cc12e628812664a44193e51c4c8fa0ecb794614e0e654c598610c50c222c9129459c6288116618a2cd2928e464b109f09f2cc7f1471625584d56716a674d132c2326289f07718c15b1dc13e2d4832969f86731428c588d613331a6288e17c9915603b20c15ca39352842985f1961842c46b0f232440a5231c2c4b30b11fcc30b906594a19c3589918662877161172164ce95d11a324a68ab162538b2a820b792a2146186293ec58c9172264204a531c14e0672549e8d60eab293f1220a092ab79962a24f4cdb0a5588b0c728c5c859162294254c30a519620cc559c06327ca714613e588fa4d4d94acdd013e599474dc4ec9ba7e374a08a5364374c729e56cae9152724d4a98cb292484978a124e4c4d7))))
(br 109
(k 0 0 0x0)
(br 105
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 98
(k 0 0 0x0)
(br 138
(k 0 0 0x0)
(br 84
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 117
(br 103
(br 107
(k 7 14 0xa4853c7516413626a7258851936589230fe21434828cb10d2938fa09224658c4d9021dca50b11940d227228d1b2d49392b2461646c8e210629c515271232dc45cbb10a1f4388f207b2469389585322c4d47113529e318958ab2fc3f8a796e26a1b24f8ee5c84182692722e5453908229449c6524662449c34ad22e4c1)
(br 95
(k 9 19 0x23a3f8b3853d6f12e12eaf93d26a5447f14e55d2b13323a28612d29e4d5774cc518d90a32cea889f89fa66aba568c8428429351412b25b49e89caba1869aaee0a359c4cc9757c0ceafaae9596b18c28c2e45a92550c3c84ccb925a1fd3528d332949f9510f21f45d8951252845c9322b22384189a9772865c80f63f932b48a1ab2132618aa18628d7951c2e62fa999414fc21c3db0623c53c631464d85396e13928e4ac4fa660751164744844f2dc474b2a7e4ad4313314c07d50547149272999734d463ca797308e27c9594609993ea7939464286464990d2524a78a130d1b0c3972047a8227251c6950c13e4aa560954e45dad63189cae605d2e4c11472864ac8d9332724c89c8630552e410e9c92b50c4713309513915c8eaae1cc4754308e0835ac9591b23a23aa194e23a4b9360b22642046928c106ac85383c9060ee4ca3a2ee08b182bba669c8a304aa3a1d45cb122565dc9d98d2d608e9c93e13e5da328f84d551136564b092d2f25cc5accf85456b59c9084bb362e6af94f4cc8d8b9a7614a2d25cc53ca35ac8d82e63c8a527d330339468f8bd8a318c18c1143d87522c61a86033906b9a7ea38b582396728e08e26c3da662923191b27c8f8bd98750d8d0a387b136a88a8ac21868c861a422b251c5cd252d2bb8a8a5a1064945384a8f69a89d9470c12a2998319461465dcc327d2b09f0531d4bb83a8544b54cc214a307b25452af22663485384f8958f69990e0d2a186148b28a9085a83930d3909509a1e42544e93223e25461d4336209550da332a27c4cc2690628ca709d9322a2998d9322bc86c96a0bd29cc308b1334acaf8be30612a50c9f9452a227c509323652547527)
(k 10 22 0x8b89a89fab65393e2665d8494a717345c90823c5897627c3f97f2be0a72e24f8bf9628c8b748c10c26d330c68da9e0772ed4308b8bba6660c9f93b0b993645c7314ea789308ca66b389a8b550c41a7224629e0d653cb726a09aa7a498832bead891a865384151c2e699826ca7171246a798d27c26c8c8930a8a9e9c827d3356cc68ea13309b56d390cd8b9b1224299a7259491a9e09b4e58d20c22c41a8e18f2d4a29471392c44d9252caa1a4e0ee0e229ea0aa229e9a93d24e2e6c5b26bb99509a514690a18e29e8ae951504909794e42324f57726a26c4d541246db8464631355dc5e49b6a42e6a389294524e464691361731dc9e849a3226c655335dd9b0b513d1c4a283b94111929c47aee0ea4d8b983a9062b82ea3a9454e58963453c9eaca13624e4288f2c405b23c9e84daf219c909934e41545e53930406a4d9196349193e04ea6ab28a796210a4d8690419362c49906391e05b23c7727a19c9f06709527c2286930421415d771c56305449f01cb1e3a89d1771c5192ca5040e25a89510a504b2a7a51c50492a862eeb1afe05b2644644c9334d44f54106d1c4a184e8c608f4d5651410832649b1625da3e0fe2b658c53d4309d3053505112e9284996a0e208f14eaf85b05a94724e2855f0b619c931ec26c9766c4d48f92707f1822823da8e0f62823a8bd63c2e83894123234851d3528649c8c88a15151c28ecd8f663dad0b523249c9294326a1fd3b20c4d431855d3f28214c3191712e58c7b0a792724acda6609966cb183d97ad683f8d22b83a9351191192d42e92513d22e9a8970691174642eb5a126338aa19b23c6311726ca087f117141494c117308f1069989aa826b4cb8bb2649f17509f2d44292548c20c4d44591e29c1d49b06311420c16c7526648c99014c4192e3187d2ea264638a7214b102d47722e318a78a624c51c4947122e1262993f5cc4cd271432665385e493266cd82d43d8ee25425c8f4645cc428538f60334cc7513e24acd84f89524c9b0a191e53c2d4a794e11eab847a3e2ae24c5b13313623c4992e2f293abe06053327535047a4e3a95d1b24f46bc7f13d025d334d49d0d23640fe9a96229d430530f62c49283a94e2649b09992a2d425d35464835dd2b)))
(br 110
(k 10 21 0x1f450857d3d05c8e24f5510929724a49c92b4d41fd4909d9171175cc9f125474b715b2aea396608d27c4a89916a2dccb0254b327c558a50d22642cc8316a8c9670458bf4ac099a9292892a566191912b0c351d29069294b312a27a0794f481172264b71950c322e29695a6a0ab4fc5b94726a256cf93b22e929650cf9664ac4954f4cc1ac468510bca524081868c9664acb1a7e54ca393b2924ac99a6a928478de1864884091608f2cc0a29296e5ca7a4f93a0ab13d07d4fc9f09493e4f52b2748b8c71d4132a88a7a520794a58928610a31ca889315a2642cc8d13527d3314703290e5984c94931d2712d45c1222b4c716625217e9993e21c27c93059996468528cb26424a4d47f22e16626a46a5218e27c550a51664a5430b3272939869589a94903b93e2ad3f15a49ca19172dc0792cd2b04c8b1a4a132b8a7e35e58d3524e4f8b546426a0bc96724c792dd3f28e2445092b28609f09f5cd3f12e574a494723629227e8c8b72ac5a89f96e9294915b4a48e8b528646ca38ab4d4959661660b996e2b4168f21d53f23621c958911564a81acbc8ea11a284ab31c1430914653f21429a0b74fd711e5252ba232a48524914d4568428914ac214a109126a50cc730d3d29c14eb398b1422944b84d52b13d52429c4f49588713254ccb2669f93e14ea18999292364d42a294a560944ad3b2ea13d29253ccb28623c5b86a27e4a5190aea325289e9565982cd2b25a51cb2a2e58823d4908b4d4465170ce25c5187514e166568b500d8634d443875094966958958998a74d4bf1352724951727c24a5684993e234a88710949266598e1264d41fca70a332c8b93204b8fe21d3516a2145682753516a4f80d2609665384694123a4984e8b325422c308928a71572869a88e8fe22c99067214a483f9872b4c713509da6a9c91924a8b9562ba0a511a4ed5d0a545cb315616627c2ba5052b21c4b84389f23c4c821cb30b31fc4b94608d2cc1f843821c9157c8b0a31d44c94e1221464f95616623d174d416695a3a58a3e26a1964bd8b28e59cb695f0a71272fc9a84a99695816a559412f28e85fa5e49c4ca8616a61423c55c8ea869a92b1432fc62d1727618553527464d9)
(br 107
(k 8 22 0x3f9791162cd13292b09292422a2a7889a8614e2ec574538a78a751c5a91709f2649c9623552b05d89f1929583f92f28616e2ec4c8c951c27d6144c324930b312b24e50c2048ba26a3827ca0a26a889691b29229e5989694529e5049d92310252449d2b2368b9215b425a1fc9fa264e4bc9492be29ca789fa5611cc72c4ad12b17904fa9a4fca0a56cc8bc8a722645d8549c2cc8d2f62be49ca691b5b44b535095abe5b5490599622468b96e24628c59a9e26a1fcc91172ac0f64d52b15a1dcbb51ca197209f4acd912d1724d49f85e5272646494905b8a552448c9914311a5087d17911653ca7055a262cc5b94f14948c9f01ca92c48609355a464aa216616e0ab25e568b925a5da2e32463aca13f0de4ac4da2e1171723ba5a55c22e9693f256544a756c26c5392b0a12ed290b689b45ca185daca4ac4fd274841c41eca19652825b8b50b208a48cb91321f42e49f36525)
(br 101
(k 10 23 0x12b12328e2529389929c514a488e827d3d57ca185396a49c49d6d1495140bb4752b29a0f29e945584c728413e28a8994e5f84e89f2e45649f84cc7f1362ec418b527226a26a53c3292b1364f92a50549028487524bf026c9f5255d1490ea2c229e4e8932569a8bf2e44d427ca297725e13e4ba9213ebc8b50490f29c83c8a382b94ebb8710bb8f24689718e0ae29c2d44f97724c2752366c2d44e89709f4a52f2541c49797e12223413e54497aea25ec29434e412e5749f2a250c5748d15d4a54516a50819c484a28fe31c9f07f25c19c9d02391631c3ea6a13e5f9729e85e4264c71334ac9f85396a509354751f13f2a64ac919350a71720a3a4e2924847f1234fc9f09fa8e0ce5441e49b0ad27e9385447d2e42769fa3215a6093e3288c8a728e28e5c8eaa2813e90abe4bc8e93f2462e43aaca0cca924641bc4185b2c64ccb914714727a464999722393e17297a6a17a5aa3e28a59c8e8468468a48af95a4a46549c27c91a7a28a3a91929c5a92f44c48c043a6a19450a3226a3e93e27a40a3e0ea5c827ca744c8f01fc9f47c47d431352a227a08d292a2a468f88f8994cc2986f2e415a8f92711a328b50272a18a7514ba8a291a4751f13315421cb508fa3a13ea794325a939421221412e54503796508f11a539423283a83188b286a295a2d513049a3e08a13d27222aba0ca5a89fa9e4ac93a4627e2a24cd45256a98524cca3e50ca992b0b549cbc97513253d3b0a14bc1168fa6a8c98e58925049c474b35148d92b16a4bd191331b229c4f92126a2664ac569470fe16613e95921021cb885f8ad26459921292bc93ea38d929d272469298608f0d915ac18992865c52f2b629c9d897a520871b22ecad9434bd330c393e12e478d925e4fd27099a4e1b28e97e2862865c43a8952929391b26a11e23630c938938955e4364bf1275149f0c5a369a8bf2e252cd92fe2c4b19332364e45d92325ea18a193d2522c42ed3331d3f019a7e48ca19352363584f849c9c95d2c54512a4d48d9668c824a0e250d3f2ecc598e2f4b39211711354cd270b346d4f04d47927e9386397227e5f848c9d4bc948bb51c2ec4953328a29a9195f13a0f6539651b208f2ec588bf07f54c24c6b0d957d3d13324a0b2b3892835972bc84ba86a382664f89525a9f92908f12511e48cbb28e162b398e23225492a3a08b27c639294f460c5c863ae2254afa8627a5ea5e12524c569661722a25691914d24259d3312f0a4a8e53a4a18e968a4a523652744cb70165595b4c8828eac8751642c4791764a427c538af893a7613e978b72c4b884a8a72ec2ec538b12da94a92365450459512c45d8a7252bc8284c7063853a7e0b12847b5145c57927c56429c5d93b2a6a29661862ec41aea28a2c6598999765c56d46447c8c92b133296464bb1629a81f4b116e2cc4a81fcc717a4d45984ea5a26a958a2a523c8a389212a3485983f84f9664d43895357c4d824ada5445b94e09f93327ca113a13a2b4b326a8c84a49f2765643c9331354bc2f2438b31c48c8b715a5d85a89a83c94f1fc379192cc9787313b18d4d48ca6616353c6347c16626c9988d27c618b723210eb386b3653d03c84f9b225e5d84ab0630c870b182c90ebc89f0910c6b396e2d44645da7614727ca789a93f2ecb30951022b44f4915c42546c8bc8b32ec488b54a45085d8a499121c5a86f47c2521865093e2dca7494d5)
(br 137
(k 10 27 0x4f82d956a28852c422e116428a297a17a2a956162ae8b2a5a4f40752f54547c2157516a53925047c9e83c91f26c9f0e25d84ba4e50cc909309321410a378a3a4e5144f4a2a3211ea89621510ea5891924a4c8589430934f492a3e0ea464bb1170ad49c4c8bd0ce4f827c3c875544a38711171bc24245d1f24c93967056aa23588f9512c41bd43324c70bf88a534b188baca5045252f27257424a5cd272be2c44a82a22e6cba4a9f8952ba4e41329f8b0a9a484a78ba97a255275e429d670a750c49cc70b08c762d4525ea382ca5a29a17731cb1022d655e4a29672328b8a4a5e13e23c5887512f254a28a2a329685886b1fc15f594a2a2e15a9689697a538b2893a9a4e83593f14e09f595214953308f14d0ea2149095f2c45e82f4ca9255e44793a0d6a38a74f40ca978850ad4943a81896549cd92dc53416e24a24aa69212565c89c97a53a8e13a13ea48a495657c5e92b28a9992d1454a46c832815664a9251c8e92514949c4693e4fc1829e89e8558e25385192e474bd47c0a10fe4286514a588588ad19c2ac7111e28e06118cb12525b98e10212e4993f2dc9c9471395b4ad27e6149f176588b50d92942dcab0ad0d9099a925896e10a4d84d94a6483c97a2340cab289d09f88f13308b1fd6d2c44ccb72b45d8e0aa24a54d06ca8a38817258c46a8a2f49f2ea162538fa2721822425141949b2c438833a4ea494214e2f4524c91422ca5c8d92544e42dc5149fabea488d2a2ae8998c2853d6551c851764a4a896d14a5d579056939514654bc8af858c9f4a4939395144e457d3361442962162558d946429428a58a66254b88ad272594514bb1422f42c4c90c2af25945d97216e948d94b429e27c4784d926126638b73243f8a793a0a0a8ea794e14729c4f8ad2ac324d905054729d2723292a2e5982552702caea5244751f009b1648f9274e49529c29c7514507529c4a9724a42922857514a4e9565e85c8b29924a4a292d1364f48c93e1252acd914d13928e2f5332a60c9484a28b52ca9e92f00929c9491165383cac29f92713f0952f40ea5e96513e5397214e8c89f84297a4bca2a862c85144bd3d13f494bb95724ea19b20648a50ea2653f27c4a88e8ad3645344fa4e47810251d3f2922325242053d24254d250a4a665689f9b24e9662429496e0e22865589f2ecbf07b0b10a3a2e3c96e0b145c2c52108f2eca195613d2c4c905b8f61d43189b3644649e98e0912542c5190e225a5c4929495e4464ad17128e2325d848495a7a465791f411a4952962c4644853d50ca704f4929492ac8c9631064aca194e26c4e94208c9612baa5a6653ca493f2be54c4fc2ba465290bb133465892ca2049f16e20c2c4ad51425292a8e2ba09f5252124a13a948b52663365d85249f153464304b71764aca74f445cd92ccd5)
(k 10 25 0x4f96304e94709228a9495d142a48a8ab226a3492a4b4bc8948a4850cb718e4a9221345886504f98e30ca10349562dc618e2292186508721362dc5b4a189231d79058c998e21ac6092a2bea486394230c594f42ec5b8c313e0e41a51728e22e8f8a489213524447c954a45b579038a921a4a149416258c5b8c317623e2668b92f165491275a490827c27e999832ad1f1212dc0c23c9692ec47ca749416e4f84cc1e4bb184458b51862665398e4845ec648a9abe5b4a88458f213695a929e89092704794b0875ccb70d61f423d6724e26c41a4a6c899822c618f22e299af229c2be95ab21162549586197629c90a7a0fe2ed251b29695a0f22c45d91f1b20fa1171564fd3316347cb117648429c2ed1714747c2752711701a13c5e8a7514951655754901365882c94e4f9470b12b5452f2274a111f26a54c5d94725213527ca390627628e2b4ab13420ca113313a2d43586f1b20fa5d8e204f8fa4e8a130c0fe558164949424f8508e20e26194e13e23e99894a9e2523081985093e5388b0a38fe3783f93a2526c8ab2542b46c8a72dd3d0590cc88f1e5790d20651471925582b4591425e49f1fcb18b292926a8ba3e0fe23c4cc9f16324e51d1f1514a42749b16ea488b84ec9f274438b7252358c19295a42524f85299219256894935274b48c20ab1c41c44192b11a2dc6918226a4f9790a14a4a711f05fd7329643831a9ea897b0970c621d6d04ba6a9d89a88d07d3244d45927c52c9f91f26cbb08713e49c4d9b2929661322545589e97210e2b85086f11d50c264870874cd2f054579474508a32925044c8389725384c93e13510ea38991562664f83ca3a4e825e4f93b29228c28c0c6cd92b1829992a9a856a8613b4cc5194901f53325e4f83053325418ca34d421c4aa869282ac950a327d3d12526c22c2544740faa0a8e598690952f48705698e22c2c8990de069484978590ee3e89797a5581d44bcbd2acb91fc1c44a8630951dc57c9f09f28c1c44a9665d9925f82ae959354fc538b705c52b2748e8b70b34fc5dd2d28a4d53327a09f0a74d4a69392569fa36122059274494c896e1864f829c9f1f53f13f2d44a8ad3641869a92b4bc638bb23e0ad053ace14e9a86c96699a2e4f4a7824a4f9664bc9c94f4fca1813b5151f058c570a30de2646747d3527c9584d459956538a4a3e9a91e4ac508650be0de4d8a727c4d48b01f43a85527c53ac65580690fa47a6a5443506709aaba4f8b7256194452cc6245156d2142cc4b829d3510a2cca895616626ab396e3682cd492b626a59c539395158514b2a2a6858d3516696a2e5884fc5393e5f82666b4b730a2cc2cd395145a8952e213e9292b25a93806347c9ca8a09747d352c447c8b97124c45c9925627a5d80ce4d51f2c45f92b27c14f4d4c296245c9594d24ad092702689392f61496895819a3e9a962998959276341272c48b9635149289523ea898e5c8af94312a45c27d6316216223422e4f84a49f266a4ac627e1764fa4a27a27e36455c9d14e4f86725427c53a5a22e4cd351171171170c64a8f22c41495142752529614b23d1f27c27d2d58c254d90e2cd96622e0dabc89518ebf84e93330647c438b117629c8305252524e4ec9781644a5452fa53a660c358d3d0b347c96853b1a4f9420b1514968711d4176a48a88a8a9222c1845d8f22842da9d8bf83996318e53d494cc635272c42ec8f92a36545097aa2cc8618b18bb2cc12a9993f142928a713f47c9783f86197614e5898e9e86c8b19332b2544538b3afe4aa5a5689289998e12529d1703fa4a133494bb2ccba892ada18e1765983c95a9e8afa6a176348750b33657135519))))))
(k 0 0 0x0)))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 103 ≤ p := hlo
  have h2 : p ≤ 103 := hhi
  have hc : p = 102 + 1 := by omega
  subst hc
  exact one_case (by decide) closed102 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1.result
