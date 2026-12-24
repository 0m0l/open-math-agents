import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H3.R1.H1`: the innermost unequal reflection pair
is p = 110, the pairs inside p are folded, and the colouring extends one of 2 cube of fixed cells(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H1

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
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 117)), (Nat.shiftLeft 1 128)) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)), (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117))) :=
⟨(br 107
(br 129
(br 103
(br 134
(br 96
(br 147
(k 7 25 0x13b27c3f19a274af9930fa2540b86323a14c3d84711619c4684c89d24c379230d1a0a1069c8812324f43e89d29a2944c535222264a305a84c91651c8927a1124e94d24a0d25f8b914a1ecb714f0b54e49a89908a274999620f62744a86b1064c45c8cd0e25944293324a2945f83893e24d49)
(k 8 25 0x494106b092516d5349e9972be34a5d4a6aa216e4c8448992c42949548c4b53913b46432ea791f151584c68872aa05547cb09320aa23e8ca72272388cb95f16a2bd6312353465cb093916a4f4a991929a58d0f1332b60aa8f96106113a4682aaa223ebba4a2722aec4a7624a46448d512b6988b18a0a729696f09cae655d474d415748d411514949c8d22c2424235510b7554528a88d22d29293d2ea2660bc478bf1064f4588b74e45a499aa62ae212999391262fc41ace0de48c9e8bf4ec65c631392d26544a8ada4a3450f1890e2a68aa8f223e8ca3a11a2da929490b751c534710b72c4ba96b2be4f48f9391394648109996e4649c9631264b48ea2228e49505))
(br 136
(k 7 18 0x22c5884c8b90a616229c8f0f60ce4b4a312621c172a787b2ec1c48107b254162329730ee4649e96e6684597e026916938a78f6494cc8432ba55c49d332822c49193d2d42b649ca08b110a28c9996a544478670f21fc970952bc48d63)
(k 8 33 0x5a9191122121352248f9412d447c9e92d2548e85a8c6282408b594e146828791195553905a93314eaba4626622c4c86b10652848c8f9124647703f92a5f81764c97f2625ccab89f14e2c45789392a4f5392321d45a96520a47c919721f40ac9720e6c49510a21e44288148caf90f0de68cc59492b62c49e8bf10eab89514e22cb592d15749c9d08713329c3b95b2e66682553b02941724e87520a3994510a1bc3b82994e0ed232724ec9e8952dc318bb1461acad8bf10625ca7aae4782d51f24e1ac464992c668ccb88f29e3d82bc993442a2a083b8a78993765f96330a32e2ecc59530fe27d2321e2ae4ccb515e9a85c8f628c2ae3b93b16a5b84eca516a3484cd351942656114114a1323b8410ca6685c9494143348113b08516a469a221213a688cd47456ca78a493a594a890f53525)))
(br 146
(br 102
(k 8 29 0x8314e624a994113ea88053545350ca5c91a172308115512842e57909a08d4d53d11126a5a8a89352a65e45da32132a68184b94145945d9052221444a94d16ab684a8a120aa488c8b54745249390213e0ee4c9921410ee104b9127414bc94929a0bc9e8651922545091d1024e88c94a0d2124bc85d9324f4b691929629c6494611a27c27505222292518a129a47423440849ac2648919412b647cbc96513e4c84fd5d07e5e43589a9324ed190691921924a899133464a53044fc4654b276544999632b62744a8772ae47c538c90fe20529096a9e61c9995b14f1dc8f92923a30e9d8b291d4f4a98c950c2645a8a314a16c9196714e43c9f8414a094b0ee4fca987f0f622c9d8955844c91728643cb90a0a0a1dc5a8a314a3289aa3214e5753d0952042a63b8a722e1029ea520f616a4f45b49cb7)
(br 130
(k 8 32 0x4d453c4d426a3987f0f614cab9432465b88ba4e54c9d0a72d45d8a99412bc48c9f2e448ca1a52252518949022b64f45ca7213d2ae1ecbc9728483a85849194b2c653432943164b711e2ec4b89f15e2fc0b25b8850ca4c44132a47452d093120bf0ee5c94f0c61fc3284d0da474468c228649d11143524948a35940b65c89d0e2204519291a411a9e89f0722125a85c8a208a4787f17625c5185ba522056d0b511e16aa794a26a4c4a08cda5254c4f57916d26a9185c94126a87854c9a97e9c84e96508a63c3787129a9389a929124594a19230e24a4690dca6a5942e54324ea78bc8b90469729e92929ab481729f93e2849489e96e5dc519792ca848594b92724d5173041165c85f94a1266084f96a2ca51851a522bcc909c94a4c43a9612f22746494d25a4443d8a79461fc4b8649292a6104a686b25a4fcaf17611a508648b24f4a490914e1f551)
(br 90
(br 91
(k 7 24 0xee1cd4b10e2bc3d8231a36ec45d5b14b5ac459632a60769d81ed1746443d7707727622d6705558b0ed3f087942316a98a627a4654308b49c2542968e90e4443788eab64f449d0f0ee5f8438772b623aa18650be2aed1a662862042053d26649cad80f14622ca7)
(k 8 21 0x9f045a4ea6989069274275970bf57417e4c8811271f421c2b043214319970d2ab847d352523d888a7a15e3256d0855fc1ec9489929a63c9d98928252ca989d50c49c5349927e0e299a322122a40ca548ea594648612324a46889d4740e234485053132475610fa4644a91a15b28629e689061949493d1294641589488e21e578388af52c2352318721e22c63131424424ab9522ca4b94610a07eb188b09f1ecc483a94327450c5508b2228785dace29e8c9171dc28c14653c3ba6a23a8c93f574294290a349c2748c82b0fa18c4c8af0fc27c3d86f07320c439270a62a84f48d05244420d1920414a8c93524e5844c8951163584649f10c2bc37a861164248881710a08b50c870032544c84ca321325089f09f2321f84388e132159612fcc1))
(br 158
(k 1 0 0x0)
(br 82
(br 75
(k 4 8 0x43cbf1272ee6891914629c478bb)
(br 64
(k 5 12 0x950fa264a7941544549430fe49c5b8644c115e1f43054d1762a519)
(k 8 32 0x18d3045b8492d2524b292d1352329c8a1132172172918d22ca5b4a905c8d213a288a15f453c26ab292121e5e49394323e1f4a897229296a82055ca185d2d69aa9e4b4bb84593e0feae8932e45049909a2865d8a133628c2e4b709946487ae210f304a7aa614f4d4c2a9a2960ee919432bc20c5183e9261260fa3595e2e4c90a79572ba9a8b2ada54ca092728656d3b0a0a9e4648789916e47c23ca91192ec4a8a329a2bc50b120da232b288f93a23c4649f0d226aa992d29a14f4eca994d1769097e0716145f8bb16e5c4cc9690ea0d2509650922a24fca19230a24d4b2a325e44e8a30c10623e865152174c4a3a12328645c8f8ee4643053f1192a447c8c90f08f1ac5b9430fe264bf31294823c359332ba4e48c90f23e544a9846a465c8bf0932325349486917e4c8af08f22c8e8579462864fca0835a1e47c8b94f0a7ada4649686b48c4588795e49c574a3304d1)))
(k 6 22 0xe63793f182182a89270b22143f9352ba27e3049aa121266489707d27c424a30d11923d8349272dc152608a13121ec328771d449ca18a35e4538af))))))
(br 140
(br 102
(k 8 28 0x146a790f23a4fc8b89309328445ca513e29c49cb517329a16c29d291555442e69f9270de48c9d96a1326093d2be1dc8796e28628ca891d0ca5e491ac226a60c498a711e48c8b96d29e9986097229e2baa689fa86604ac9612ce5a42d96d2ee57c9d89f94331a60cbb89488a4f54513b252878b7a4e0754d5891292e25758f14f2ba178af93d4b42851d05b1323053308796a3045b90e2de474710a68ea16a8e8c12da4b57911d28a22eb986d545110948c118d2354323a48c5c89f12645d1f)
(k 8 25 0x29414a8ba722a414aa693d4fc91838a6622e4cccba4e2baa18b897f44450c88b4614a2843d8a31122c42f96e13d0b99165b8af2d4519172722346886729c52c684288a9162224b485f2624a49e87d2b2554499828f8608a1853aa62babb93324669c158a594616f50c9d955266b5868d1145c5355f0be5242c49dada2924450f1494e42be51a3e5a9214d444453c5ba8611a6093f0a9514a688e962524bcac21623052d13516247827d3d11a584b69391222a4b90b90715745bc8316259499))
(br 136
(k 1 0 0x0)
(br 144
(k 3 4 0x11f1431422a4b7)
(br 161
(k 7 29 0x449411525e4b5933304578519925343247d11d4b49d12e29c5886488eaba61ca693d1625ac3e93325a4a4cd0d10e25286690a23e9c8aeabe13516e5749c87d1316751d1615b44c5331792665aca5a7a5a428ccd13561c4fd5511d1522dca996b27a9488ea8a282828972be214a696a14708e946418a928a1bc5fa3e9386891e28e9d8a2a92264a78b9)
(br 82
(k 4 8 0x185064a3aaa8a910a5aca492d)
(br 167
(k 5 17 0x3342c248cc123e54cbf847d352f629c4b94b2aa5cc5faae4244e53d28a0833054d4c43f8a9)
(k 8 30 0x2344cc848651a213a9389396a2042a4b12be11a968b929223aa09393044c847499aaa48caf97514e504a48b94d44e5172d61274f43e8d129612a5494925a9494502249c895474a094914e2643342d51d2c6284a893d26a9186697227e9996b04fcb190e28cb52a49396e2ba4e4a48cd1524d54d02e6a0a464fc5f8a3152ab91e0a6a8e5b92942417f1c4a08534aa96b2b64cc7127e19573142224a29a92c2594348950b5474b715265d170b94b46491f08908e9122fcb524e0754d45908d22c2ed170c91743254d135524848a6a524f43c84f8d216a3289e90204492a2d44e94d4d49914d2bc2343a8b50b5174bc88f0d24cc849172aa5c83a8b51325083aa5a12a9c845c4a97924e5b4b588312743d61083634d186f2a652c9484aa4642445d3510916749c8e89519a5455713530aa084e88d09d5349e8952050509515b55ca930416a0e4b58632721a440899304d14c44244a92d19a28c85)))))))))
(br 93
(br 96
(br 134
(k 7 25 0x4e42269293329e5e4b494930a28217246a46a885caca212b08a8b12272a68b08ba12a58853565194aa8a48930b90a65293b29e2bc5184691e53484a6a13113323c5c80d11256ca392d02718d352641bcb093524682837896a6a8888490510f2b4a394d07e17c15a8785f29a2e94f12a18c18cb108d5fc5f83795e4444713709948c8996f08f132998a528e424b713326e5448f84753929519)
(br 106
(k 8 30 0x9e8ac8a88a927a8e9a21528b8898722264f455151574c897b1295944c8a0a6a0933447d24627a152aaa925349d94f05788747d2d27222e5b82a4d127a4d44f47d2c24e4a7a6e21e524630b723a8288491a0fa8884784e87b1c49e8371291a2498af117194194a30c625a4c84194a2521c47d1230ee2944e96e26a2dc950cb86e2729a83296e246b093f2a65049e96d2224684388f15e4fc3788fb86a18418b4a7a4a454a762c232e3293d4140ca4789c9a21dc5293512a21e2b8254a92b64e48493314aa78a990e2ae8f8d6928344a31320aa3e84cb1216240858a5a11e9e84791a0b1154a1a6611a1f42a85b106438408ee0fa224930651c42a4998370c26243d90f2125b83e84691e4a42383e8de1dcaf11d13221c4488d21247c3387d0ee3589291d29e2469493329519)
(br 102
(k 7 25 0xe226a14a265252fe5b52311f4b458846a0a5e4b795b12d51c26a9291f45c15747c8929a23caca3a0992350f14129aa4821d2525a4c4ac9494f447c5649da3aa189291744c2349d93557c2744c8a10ca29529075102254a191d2261e4468a5162264b70a115a8884b499a6a26a5c91d0e22dc5689f9421944fca514f43caa88e912162b084c95547d19)
(br 130
(k 7 22 0x4e492850a125b94104e96e448148d2212378cd9062045c8574be8bf0ea1e43784d1422a93216e3184e92612a5183b91d2bc5683789286505a1e4a696f282604255315844e5351515a42853d1612b45755917b2625c82653757c2256d15b15e1bcafa1226a15e8b898a12a391a1252345b8bf10f4d41945f9324a4a5)
(br 148
(k 6 20 0x5d0955949b8438992ba4dcbf0ca4f45887d125262344389370ca1e48895537ab685f9334e4494631572249693529257c8c923)
(k 8 37 0x8f94102bd35234b08792725243e84d08d184bc8918ad1d4968811325f42b54d0d6aa256c5f83f27e55c438918a315b47ca52d623c4ca8214a8c891aa64ec23e52a669289ca262664b42188f2b68888911f26a4a82944187b14126a5c89911a23c37a4a4e909046a4a989470a091a4453d2b2232588ae881092a22569730de4249894750c17e4644e88cace528752e65646444eaaa4c4848928bf2a415292ac22c22853d01ad252a4aa9a223e1843d8812b2b281d4989524e43c92a23ea38989612240f227e8fa4a4f4448bbaaa1234fc9d93d1d42346312510c0f2a89652aa24ca511f4c48c85449527a464b89415844788f9192c4ad03e9091a22a69290e1ec2fc4f0be23c47c6f13551c319312322bc4653b13f53543474294b2859112464968b12124444c93709d1124653511d254b7))))))
(br 106
(br 140
(br 182
(k 8 27 0x24614a998929452d258cba9521529a85a92e2d258868ab23263b835aa626a498a9a3a53414d53d630ce4cc8e90f16e2be9f84305724c96a7a14a2344795e10e4f49b94624a43c19d334441f41ec224588572aa43c5b8af2c24743e91e16247ca308e1464681f4a520d1708915220c870de24c4749708f0865843791d10621ca993f0fa15d2511d0fa8485fc6d292234548e22a653443ae618d2b4d15442223689fa3a1125287727a16a5185299a4b42a4af12634529)
(br 84
(k 5 13 0x8793f007e92a7a478891322344f53308347c4cc7126e2b465)
(br 193
(k 6 17 0xd1a4a25cc796f27a54c4fd4927607b53c4b96f31e3583f93322eaf82c53f4a427ea4b162be4fd130de39c4f44fd2927653d0f)
(k 8 26 0x14c8f0fe1bc9988716a2dc4dca308729445d1f133474295292e62668989292914f47c9191d2a61a2ac88124216a9e847a6a534650cd14a25c7386f52424632813c8f12e54c9da5a0e441943222474a293529a5884946bd172b4a68e72224749a84c96a5bc1f52928615a4785688f2c650c5a96215a2c49aa7a13776c9e90f0ee53c970970a64a43f88711247ca1a9216a2a24c90623e4985696e29e1fc8f90f24626e53c5aae651845cc71af47c8e9291622d4908a6a6a528d3896aa23340c40c4a299a94858a7a22e8e8b294f2be568e714f14f45d111251253448f9352523348e92148c2948f94912e23a2a96ae289e91711a898f615a4fc2c8771121fc478b726a19a948528fa2bc378568891265890911d12e5a8588b528c4d41c4ad2344fd1310f12e494498a34f42c449a3e12e23c4991d34599))))
(br 146
(br 84
(k 7 20 0x21e4741b5292a21092fe9f94f27668849b2e16e9b821cd12da1484ec3f58448c9ba6614621cad0650432b48108f1022b53d19f2da2044e91d15a8b856841a2e1c51f0ad25443c53c571a217c5b8af1895844a91f0a34f45684605b23c47c4790e08a5b8468de2941bc3712aab815a2a82c8f24249e92913a478470be47c3a8530812bc23c7f14a25455c8709554c6b)
(k 8 23 0x5b94308f56c3f8ada6e14cbd8af1ce0de8b88b92320439c7708f27226434a1e10e2351f0b6a125254f08ba9e43c8f9652229a8528b728a5742e8b519a27458c772ae948a193712947c3f90f29e45c919a211f0de3188f2c212a15a688392a64148886f2343a94d19a1f434445cad0fa50c9909915a388254228f2334b4891932bc8a78490e2a48c1a121469484a53f26e2b49994f0d1264438e708d26e8b894a86504a49052741c43b9111469a8b08af0ee43c2984a95a5baa215a28c5a8872762465b9612f24848889d292534a09352da4a53d))
(k 8 28 0x28c56d211521dc418d10e209e96e515230d148487a520990553449c96b0ee948ad27aa88688fa11e9994f0ae83eaea564a69491262dca39414f4ad9172725ac4c9334d415a48c368812ba664b49594148d0e750c0ad23490a2e17caa9051064d423c95332504378d12b25249493d2d648ca1a5a1fc8491123a26a091554b689d2ae4cc849430c24a8255291323e8948aa50412a2c4c0a6a5e4ac93929e4cc409514f4254a9050c95554d385aac2654ada3a10e4b4b89952fe57ca49371324e4ad1354840fe948a90954741fc6112950c122388ee1292a53d2466885b4ad0fa2249a91a8f82dc8ea7e15e8b9052721bc45d2109520a87890a6e1528f8ae844a923349684aa7a43c9c94d4a423a4e4969372b418456a7a4148486f1322a88e8528375245493d1323f81fc9eabe3e84fd3d20a4684a51d1574f49089101f93aa68810a924c4c90907f45c9c88d1434b44f4ad34513)))
(br 102
(br 143
(k 5 14 0x688ad2f25248e8a32522b24a44ca861463a8469356542056d0285291225bcab946af8af9294644a4b1)
(br 136
(k 8 34 0x1352eaa78a316e19cb195708737e494bf89296e63cbb8a114957cb2a7e13524a2d53f0ee55cb2a5227e57c8e9572e2254829a70465bc9d97731e70ca096550c13228cb595953ca197d2da5d4ae96512a4b48e93527a144a692933654c9d98f0ea10e504b287126a4749497929a63c9d96b2fe54cc59434fcaf97320a5bd51096aa2504c996b3465ecbb99f16d63c9a98721e57cb785899b2ee234af96f2ca1dca7afe29299858b165e51713f29e26487ab627a524c79630e21dcb695325a4642d86f13d4944cc8ca2e50c9092944c4d42649d8ad2324155112621c5fcb72de44d0d)
(k 8 27 0x5684dc7522e8c9432fe4d4132a69354cc0b25b8830ee254688a0912948534b756c0c791e4eca9a6e5b92123a16e8ba622324dc98a7a16e3f90d1ce0991fc89856a7e435471311ce5449e93329a29a3890d0fe1dc6f13105a9612769f8e746486ad60e750c3fa9e1192b50f0919132ca5844a8ad0e24342c51d08f56ca38474895441c4a096b12a3c8898ee11323caf93f4cc43c23d132644fc8e8ce5b88794626247487a9a53d5700fe2997125a50ca2aa24c8e72761452651733e5b4a08829724d40455449926aa785b8b94cc4fca51051232dca1a9229a4fd790a9aa28c8bfa7a47418e9b93f16a18c9aa522b6464bb87f2a6274b69231234f45194f0992344a53543d25)))
(br 104
(k 7 30 0x2a49c93f4745c863232928a696a57c21c4741515052512a3c94d13712a9693d21a5a48d1252e4234a88e212a2882ae5485b12e43c47a3a3a854539204a48a69252925542198926653ca9a32282af95a23a0a712a2393f2ae67cc78632620bcb397f2de54ca394d11e2bca792126e5686f2bea186902b45ca464ec98955544128652be28a4953912d50c348aa8fa2242b47512528c4a9321462d5291435642e47f)
(br 92
(k 8 26 0x12111a2628991923e25a918b290526a8b889aae1f42648688d15a5a8469234f40fe8293b03395a045170991c4518a91174642644690521a53c8c8770fe1c4e389501a2a5350b28bf56c3886d2121a43d9350ad4348f08d21a2a44a83f0d269c5a882a6a4642510f15c4d53313f15a28d3d4942a211e5f8931514b43b9194945488691a4f4a395f15a14317e9290d24643c8ba0a3a8869352862d5590468a71464644ecad26aa894320a17c3f92112644c53d17151132224b993b2724b4419352329f8a7a6612a5f88cade2d424cd3a7a13f44c82abe0ad48ca788931e5e4c695f2de4ec9c95b2424d45aa1e8889d847a4607b2b4a196126e47ca39410ca11e9c88314a28d2d2ae1fc46535212588568de90d1375444dd432264849196123cc791704529443c9328e2d4b695f08e2a4264a32b22c49d)
(br 90
(k 8 25 0x13223e4948690e29ca686f2be294495352b627648cbf8a914a2649b8a70be21ca393528657cb70894145884493d2be4948c88323e1f52914f17e27a87917444246a79370218f6af947129264434ad24a1325f84c84c8aa44456ab6b18b091326e2a48c85f85b9121c43e9470d69a821cb7494264a1a6656c4184653529e5e4aa94928210c3d95b27a8883893147444c9293b272414af93526e20d7702b8f658855499155474b793d47d3f027a9294d20a4342c96f43c538b7a6650c43d3f28e5b91f29e1ac2b49917e20c9d04c8aa26a8888693346443c8d25c10e5b85729a53c1f8ad28c13253d2523a2869e9672f65b4868e728e45c9c95f23224a464c78e722e5fc868a10ee0dcb711920a0bc739172b61ac8987710653c5f88c89eb788b94623a5145890d2da51ca493127a5045485b122274b794f2664fc8b95f47d09)
(k 7 30 0x14512e54c5f9332825d49e94328e4847391108f2544188b93a968af1521fc879230de424ab92926a0fa4cc5b8951521fc418a313a1468b9350de4251d056c992928894726e2ae1bcb71514e48989192a2a24e4b68b6a323091d11325a444a48af5040fc999490ae19c4989715e53c2386b17e20c4a93a29420c20c6128c2b44c8fa11e84a1a2461468e87d0ad584af88eaae4a44e8a112a286638bf15e1bd1f)))))))
(br 88
(br 143
(k 8 34 0xbf09b12d4644a88327a3a44489110a3394f08a15a3e94507d2922fca18e910627cc90ae1fc5785698e1bc9a90904ea7a5a89913518e5d4a289529e26a2b84d96a1bc26c9f0a351c3a56515e4248c8992fa5643f86304ca6a6ac939192b22b43197e16a18d1d0ea86813a9e9829485292712d45c9b94921a2a43f8a116a4f49493529c48c749720c14f4868b91420c14d51910a5145a853a3a45ccd1432c2654a29652ea2a457a4223205526c548c12964e4939430ce28c20d192a29e8bc88a2528b89b9420cd464549512ae50cae9471265049aa8a2da26a575296942d84db1e0a30ae19c498830fe9e95d1821e4549172742d51d0c115f335610509434f445c9aa32474a795e25219a8ba5a29e2a24d92a22e4b4c900aa51d3d2ba9496a45ce911d22e464ad1354842823e92123a2848b9430fe1350a43a91d0fe4f88c9062a45849525a2b4c70b525a3346091326419452d1d424d5)
(br 158
(br 90
(k 7 27 0x2dc24625c73a1a4d91d11a5a416eba94d4a45490911d44c50886a7212e26c578949426a89f8aba668888991d50c7485788e82b8812224744f5bc2d87328649c292a697f2be4e50f17e11a3789393e086244878a320c13ea487e0ae42841a7613f4751308e90d5fcc98d51d22a4468d60c107d3549b276114cb87310244c638bf23a2a44889f1542ba9f8e916e5383592e14927d3310d425191352da29c9b89392923aab886a7250c95)
(k 8 28 0x14e8e8c71d257c8795d29e4dc5c8950e915b4444e89526e44c3793921256494a5a2662926095911a12a88860a722f24b49ca9e28c74899a3213a184b928e0c230411a4798e28c4d8b728e43cad0ad1453a4899110c12547d0a78af534a287d0ea2542889b12d15e5c94e2264650943449c4dd333024fc2d89d2c25344196b28655c7393513724e909472ba2469488c96e1d2a0857c4d4441f55b12a2661f5131334744dd0f3542244dcd509b4448c93f0d51292924ec49a3208f2ae5aca090d2c251d353047d1412b42248696e13f444b90b950c2225ba2627e09f54496a922345094d0b73045349d04d26cac83b0b72e49ba6623250415a47a9e232ae94331c5d45691924627e232418ad24659c2d92113f4cd110de29a49d4f11128c4a52d0ad5c444c5ad3f50c5356129ccd))
(br 148
(k 8 28 0x2248799a574be92d29a12d5246394316e50896ad62fc355111822643286d23a07d2d4b68378ba945286305492662244f9791322869b83f90666844a2631c4089717e27e8e8668b984331650c5b537534d79131752d69684dd874d47385a89743c4fd1d13513f524638b729625a9b9132661125481d8fe2644189b9468b9aa2665242d48e94522e4cccb9354fca5860a6e2255d05343e8a11324d51107f28ccd14a1124885ba6e2a44b8c71ce2bca74642265092d26a1944c8c12745d4a192a1aaad9391172324b4e9)
(br 168
(br 116
(k 5 15 0x21a24e638c122e25a6a8868fe2bc5484352d274515412ba14e9c8a2a1217ea193f)
(k 8 32 0x9685689fa2e57c9d85cccd4442668b8a74e45bc1349996308a5948894525a54c3792712eb69aa8c856aae0c299b3354525a704ab9992724745495d58457c5287556c45d4f08c95327658c96a8a55d4913a39c15a8ea8e25aa082b51d2545340d6c28812e25751931219a898464ad29c54896a9232435539112254ac8b926654ca38bf28655c939411ce9b89ba1e27244d0911d29a2dc14e8c8a4a226bc4454f2be668474b29aa264b898914e574891922664dcc11194e45c94121251cab89d12a4b52326a26615a54cc789cac25ac9a888ade2c25fa4e23ab387d0b751c5e4c12e652c23c57a4639c5850f0b92da56d41123574848bf893a7658c7388f15e5ac8490f2bea48d589aa4e1e4bc95b2fe5ac468c08b929223c578792d64d4bfa2252cac89aa725eca394153c28e91a6e06395a5cd4512e52c5790f1824dc4cd391ce8c89c94d127515131111392644e56128a5c4739374b50d))
(br 163
(k 6 22 0x9683f9d29194107f49cab896a720fc668d510d48473853d272429a848ce91ce56c9aa1229eb786a8e945c549430cd1828e83f8b521229c4c8d50aa2a45b93e15e2c28e90d44c44d3f)
(k 8 28 0x2dd5f17e31c5a88915f4844b9571174744988991a2a49c8c11361829390924653c4b5371110a71d44fd172e229e2daac92d35444cc113f50c4455f0b59aa4e4609432e2a492112d4dd1911929a3544b54512a19c5f889a82226a189d16a55c9c8c12124c89f937022a8a4dc919ab30e274cd2e429eb693929a5fcb08b92b6514a4a762be4fca18b919249cab94d13a304ad8954d460c918752762d4a59713764d448d57023d614d49693a24eb595d0b72762b4c491114e29e5bc5f8b532a445792bea6849d4944c30493a322cea289aa120afa2656cb72764d54117929a4251d08e98249c295a52129c82dc4d86711e57c8c95a33496a4216d28a47a6e8684b453a46444498972ae4e4549431aa29e3051922e49ce9))))))
(br 143
(br 78
(br 96
(br 81
(k 7 20 0x4382385726c4983f0fa49c8789aa8611a1366a92715a2d44a8b9212af84a44391726c499472863b89900ec929092824749b1061f48712545c948992be06826caf87e53c989471812344c82b4a492d2624d90e23aa188b15145d9302a23d9aa2948693126c49899286bc814456c5729e22c3983d9424749b0ca0ac2f09288e1a45c9090ee184da8871321ccb78a527c3a850493292564ba89f26a554af88ea5a2b4252928e91725287d05143471)
(k 8 29 0x831d40ac9b0b524a1cc9693714a939430b624a5484c8b954427ccd06f2848781f04a4b527e434378cd26c0f8811321d4a88a195213ecb8548d12944d45b08a12c3990e0773244f85b0ea5684d89490e43c6690d26a2e4528a10b62649303b09a2e48d10f08e1dc8b0b50b65448781f1262945484314222c568e213e09b03e92856114198cd21e14a498b90ea2b8748691121644a82905e3448486f0a224a458ce28214a9a88732a564af90d11d26a4d8a486949c32e5a9272a2504a4a7a13227c2b1254b410652972252508cb8a51023244c927292548c68a4a1a1528e9292864b44512524e1c4ad2fc2fe52d251d20bd17))
(k 8 43 0xc904388b0ad5c4949924245286f0d22343887f494325171321469e95f0b54d424a0fa48c9f9372fa6889f9421e44081a87e07c9b17f45c4755113215e4f5350d128c4248d0b601f1bc7313519c1f47f07b1464182346f4cc3069491d26a438951121250ee6495a26a4a48785b0f2244af86711a204c495912a2844c87f49c2bc94a42146136388791124843f94a6a8438991371ec5292726a2352d21a13623a438890e251c4c94333425245c9a9365489485aa6a2248687f19a1165493e0b291d324548730b61bc418751161924f8a34944495f2b24249e89914243428cd5214474569171424f486926125252688990fa53814a519410fa24c4d597123344cd93d11a0bc6482647527c57a4a57c48547152132569592e427c2d5292c24349e85c90a4744d8d12b257cbf10d094aba4cc578a8a469295f15a48449d2d09f2fc4347f2622a4e9))
(br 95
(k 4 10 0x2841828693207e568850a54941fce911d324ac92d)
(br 68
(k 8 33 0x11650c8c9390b519221c3f97114215a638519364a44a45c4ad136a18a188713622ccb9a20f6428a18a32a44989f14e15a52a3a11a4c84d4469821d4288632be2445091912621450c9911d2b4a28a514e45c908c73342aa072b98bca7a214c10631545d46b09b28426d8928e1462d4a90c1204304610de1fc504930a327c2aa8ca122444d4990992541361c493a3a6889f86b26e44ca085f13251d450b52124682be4d4b512a1b4689512d6948930e24244689f0fe2455d11d22e264ad129171474a5013c4393616c228731541ec8d0c21b44887912a5444c87f13d2a44f88b85aa3a5685492619c2650931c4e4919350de66c9987d14a2149f9451262344889913e31c4a9926a83342d4c12a24fc578c90c94845489514a27d352e4132134539370c69a92308d344488b915e3344084c94a23a568754344a46a89a8b5434e9)
(br 83
(k 7 25 0xc724e2943a93d2a251c969431753a49a82b455c3d94a92856a1a50c234690ad1c45487f07e0e94d4548ea282328a306521a4c886ab25cc6889ca325c86390205b1022e2a19270de31c429352d452a3a1a29484695125a3a43a89914a4d45792a24a1322b45c89124e1bc46a8224a3484c90e22ea49792324f450cb528e5f43a95923a4a4cd)
(br 90
(k 1 0 0x0)
(br 102
(k 6 24 0x9f0f220c9e87d11a5ac5c894942182a3885132099305170b90a53444c8d55042e450ac24643289124c5683051726a1f45c92929e1d445c24d350ea20c4689b2525199248ca18c7)
(br 104
(k 7 24 0x1522941462bd250af125304711321365085b0a32a4354730f21942a47f24c1aa6094315253c7d0a523a4584a47d2269e8910c10fe42824ca909b1aa609431222845792a15e3a83246a91d2321441fca50c24f4a3122264438752344948ca1a1465c923)
(br 92
(k 5 20 0x29e1411fc8baa249c5495726e5195f11a529192c21255045495a2c263886a8e05792686a7a1d2ac943)
(k 8 31 0x10e2c28b86f1065c49492603887d3042996b0ca234bd94a18c19d17029452cc90ca8b9264d4a30ad49ca78568469825c49494f0fa5488b9429289113905049b87b45cad494a786b212484a39312b24d48c95f2521dc508952bc2b49902344d95a4643293112a285171225649a9294b426e16d2528e5acaf8af0ca1fcc70af48c21d3d01c8a513215a64935494488c72323a88ea8613223a5492d129304205712be1923a85491a182a383ea464f41f4a394214124c909095244a51909b45c3048510e12914a5c450926142c192329e2524255f0934cc1f54106b464246578a92824c84d87d45c4643f90e6389e88d25a55c910a907f1945791928c60cad3541821924948d24c3b86b1064f45089f152254e900e29293d2aa254b29372be49c8c8529332829a8af0de609090f218c3049924c489592461d50d)))))))))
(br 148
(br 83
(k 7 21 0x10c116448a50a51fc2d81a93a2442954d22212a194205890812842748909f26c2251109f494b50e7264b712524e11c3f93720a2048e8a528e224c709d13e0f49b9190da44c26d250b717c3e8e213e495390b728c578379d213e1bc1a9112264943e95215e6882325b89d1426689523a414529232723a52d)
(br 68
(br 116
(k 4 8 0x1175b44794113e3445f8d5)
(br 136
(k 5 17 0x5549a90f2ae56c4b9431b45a87d1466a89915e324ae905)
(br 87
(k 5 22 0x2d51321e484a487f2624645f87118e2942725aa3a28664898a121f44c89d22e23c548d1)
(br 106
(k 7 25 0x2fe086a195713a2265249b84aaba19a8c845a7a1cc334398912ae44c8796a0e6474a103ca8e154379522664646d04dcc0a7a8987922e1ccaa93a1528496e28e4b89e9432ba1c49a9272be48c3d89512e5444c89b0b546452867212638508a513726d3913d24c22e8785aa325184790f09545c8c89923a2a44d4464b75ac51c9311d50c8489b9a927a3793f15721249c9a93e27a8288b94926c2d53930444c879a21132d4c9)
(k 8 30 0x25433513554c296d1021745084c88b1332742f87914313a15c9b07210f3342f8bf1443486692213a2e88f11d1fc334a309527c50a6212319a56cce91328aab92122e2854911d1328c855c899372ba594508e713e5044e8690babaa7a5b87d11307b09d26c4f8652e226217e8492a16a3a8791333355710f08a554a391322e9b8aba6a09d414990fa24c3344f9170ae24c3c8b52be51855557524665193041194fc5f8a12d44a94a2ae1825199216a2fcd112e16a25427a82a269c85a89519a638368a302b304a9)))))
(br 78
(br 102
(k 5 18 0x133037aae63c3f93f494b594106545c2996e5344c8494a5344354a113d4d43e8c9)
(br 116
(k 4 10 0x2dc91892a7a50cab9372de23c5f921)
(br 106
(k 7 25 0x1161d43221cca123c1649112521ca386b10615e1b42295111623c7d132136518928ee0ee528534b70f2554af8830d68789b92e0e89365a9a208b4dc87a4e27a494a913724c1366893532e21c829472e622c4b95f14643c4199222e1362bc3593d4943e8a91a225c6492a1172665b89b1fc1dc5a8a51324242dd2518220c3e8d119224d130898e74949f)
(br 150
(k 1 1 0xc1)
(br 71
(k 6 25 0x47427e26c878b7414509231055e4b6899aaa1f428d090a5344a4898a2e26a5b53d2be22e9b852a866087f12e26457913)
(k 8 28 0x7710e294158af09623a1dc4092a10229843936073902928e614aa686526a1ce1d4408388d265c439470ae4f44f9161ce10f55d352864889a83ba4a21c992dc41826d253244b87d2d43384942deab86f26e15e9294327e0c18529891324a8796e5a88313225c3e8930d63d8578fe2a4286544a32261bcaf9273442fc878a91321ecb78ae8ca1bc5095512628c4f91322e57c9381c51d11d26c1025a86f2c61ecb728e2a6898a302f43c2dd231322a2246cb9132aa8284c8ca57c4c52711324aa18939431f55705d13608aa88812863243295f24e2654d0b510550d3709da4a24a5a98b1254dc495552864cc4c54d0414f43e8a92da9a85044f8d226a6494352424a0de9887d0aa24d1d0a126cd104d94b2664dc1ed351351f49189aaca26a8b84faa22a24dca68930622d4ba9a250d25294c1))))))
(k 7 26 0xa509fa4a1a29b91321e6a88f24e2549e8a10ee28c889310d54148c8cd09911d2a269c6691929228c26c9393e1f4b294a232af89295213e9a92d08ca4a4448490f1460de689aa0aa9e94710209f2943588128e624af92725426c494a50ee51caf92721282812a3ba0a9888491944c27c4a95e608e9))))
(br 153
(br 78
(br 137
(k 6 21 0x12d23a334a499727a4344f95724a5bc2d8b90731525f88e8bf0de4dc8490d1a23244c92d2bea88b794e182358a6a4e50c49897)
(br 73
(k 5 20 0x548ad61c9f14a9285b12552ca096f12757cb39471ce26426d3122e4dc74897)
(br 77
(k 7 22 0x27a23a6089296e50c469410b74344953113f334538ac96a1aab79210e949c1bd3703ca1aaf8b082aeb8a6a5fcc48a71092dd2528249c909432de57d7d1250de5049093121a4d54911d2b414a9288ea623a4a096f2864d4a78d11522fc868671492b44b89aabe4848f0bf1d23f89888f2be3a517)
(br 139
(k 4 9 0x262474b75344b4d50d63a43f935)
(br 45
(k 7 25 0x2a4ad27c5a8810b52349381707614c6886709291e2b4b90fe50c748af8528b519a2e4a495928257d5706f5bc4dd2125a13e938671251fc4948ea7e23aa185cd0d2de1fc5493f29a50ca3a6a5b81ad2532414a2dcb797f29e2d46896129a5cc56a1a0a93043896f24e0f25ba3a1829889da4257cac9411d21d2969371ce5f89b89f1820ec529732b2424358a10fa3445a8890fe324749aa19216a748ad14e27c97)
(k 8 29 0xc119a524a8afe4b4848812b6484a387f53427e5b8d112a51c3fa3a23a5a8c9172504938e726a6bca78a792704c95b55da31315cc4a86a95b21aa494112d51c9e93f1ce4f83b026a3a8970fe928939922dc68a3a5cc969490c10fe344a9a1a53ca08e926e39cbf05ba6a56464897282354968e757c4944345293d2dc8494311e4fc23ca18b7474488d514e24a4b9472e6504475311433a49b8e722c2a415243982112478991572e4af9210c149c3f9371d239c1528ea120e24b8939211ce3045c9a224a49c9b9312fe5a8608ad1252e4378b524e4dc3f8850a619c748d148c2825c8b50de22c3387f1d23446491a11e5389a8c115a668568a91825bc3f9093546b))))))
(br 95
(k 1 0 0x0)
(br 75
(k 5 17 0x5c548a724caf8951ce4dc2785f28622c6894f0d12d43388f)
(br 69
(k 7 35 0x44445c4094123a2545293d0871612924f4848a926a5b8812ca254529472829f827ea69170fe5b96f44d731354e4a70b919a26c8530e14e8682787f27659ca789b4945cc6711723cd793713216e7485cca73446a8c119239c3795f)
(k 8 28 0x27e23a56c989251923549f0ad8a955c648de2fe528530ce09f11c8515f16c61caf88f65cb382fe60936a581f8be39c3353708898249d1311d3442e49107911d2b41190fc2985b4448e94105b4d4265570712d42b54d3344dd430cd49c13e5a9520e92d44349f42437808d3349a86d13ca391321c4a85f1524344fd092fe13f2d49f10927e4889bb5626ec389b89f4b45bcb911e3a4b70478a91aca6889126204a188713609b2fe5048e99a16c4454f1263c85c9a21bc9c8e95443394e17f29c549351d24c4355251920a93547515719a528499720de57c8c92728e61d0d0af855c6f2bebf91324c9f09f2b423c8b8ce1aa84860a5a11e278298e953c0de57cd51d24dc648b90a5434278ad19a53c890e92d45bc5f2866385b8d797329e668e728e5bcaf8672862149f9091923540de6a8b92a49c8e91a22247f)))))
(br 75
(k 5 23 0x17e829231a251c869092724c48992125a31c354af23214e549350c7474888a34f4498c9)
(br 158
(br 78
(k 8 31 0x14321e1132dc50cb529293923066c4f8b28b2ab66fca481193e5b85c5351a4524ad10f504bd8a31415ac594a0a7613f5951313b50ca997226ca8a0a21d252421051ce54c5096d4949895f112484a195111a1fc4d8852b2408564b51128e88e9a2109292409410f621c4189b2be48c46849c592464887d1a21fc9088526a23c66a9a1725481d454823d052da50c282b88a10de2d4b729ecc95114626c27c8d4942a53111d069414ab9435641a4569021726684945fa0a9681d4b928653454af22464484da1a52420a50c2a95d2a69287510253c969792925bcac95f28251c98a1216e4fc9b9270ea51c4688f1bf23a49c9f08b24ca4a2660849c8ea262829b88e96a3349a8204b72a24d44f9271525742bca10b51ad251253442824d4a18610f65b8910fa574a78d1484d508f0bca0a9186715e3449892d1265bca390921a484414d52ae1fce9)
(k 8 32 0xea26e574a597928228d0504fcb9152505252dc4152d2d616a8c93121a16a899212b21254fc65cc39b529e494bc9652463a91312a24a5b4a29514146fcaf0b55bc869a70de1192e4d389b21a254b6a5a20aab92144429e82937246564b7a4e51c24a4dcaba0a6385c87f27e23c548af2961bc49ca396e31d431111252223353f14651c4794120a39c4f90e0bf85ca7eb29111461ec3795310e5444794f4144f84923239d3905496a4c43e86728e5045194f27223c828510cd2b42a4c715e43473a9a07b06f2a4753064944a8a30284b74fc899230d651c4f8a324a4385120a27e8495113f4e43f86711e0be1ec6695a112638af47416a49c4988f4745c8a33442dc4748b21a4946894112a53c4886395e1065486714639c3f88f2044148497f14f2bc4090d15a55c8892125a344e9))
(k 7 22 0x27c3888d2821a5054c4aa93729e43448cb926a50c53ce909b90d10e534aa8e72b4529434b450c5692748450c7f13524e5485c9a216e27ccb8852f648c8692125a4d4a89272861fc63a3a22613f246989432dc4194f21a4dccd)))))))))
(br 130
(br 118
(k 1 0 0x0)
(br 103
(br 102
(br 134
(k 7 25 0x9197209d5cc7308329c22d530c621c4d49f0712d44b88892624eaf85a89217224d3916f09349c249732c257c888c216a518889392363484e8695441dc3e9371262144790f0ca4ac939022225d84e8fe0e22dca50a72c620c4985b97210a2dcb289328c5d89f2242749b1351362dc889650ca27c9184e85d10a1a488972224224bb09328cc1)
(k 8 27 0x14309c94205b4dcb92525451b13e1dc5bc8f1374b44d8930b2972474919173040592849aa2e4a4a495323a50c4f840a4629c90a6214226e4849897232829eb29572824d4b99824c46489713e28653aaa14213e5c8fa08d284a50c116a0fa8b9760e2558b1832a4628c4d91d21e56ca89290a622e988772dc09f5e45e4632e511025c3da9e21c94825d4f28c4a52b0ee0f62a96a0aa4f92d0fe23c4983491a286b285d93a16a284a50c29a334a24ccb87124e584aa94220cb889492b11a0e4b08da2044e85913e5a49a9821922ec324b55b42526096919424c649110c91c4a487d26c524a712909d524b702744f88f2da4c45094153cc4845594bc8930a98b892693ac22863b84289d2865b8b2aba0ee1c89388321e1cc5d87113e23c49a422869585b89d6045954904193a9a849a2224e30424c9d26a5248886316e50d5b2e525))
(br 100
(k 8 21 0x2ae2222124e8a52bc5185913d224494e90af2929882687710a4f48b92a2562955f04494a594409370de0fa3d8870e60a53a48b08928c4b89f12a8d895852a3620c3788b0c65f82948b17e1824f85b1022742fc850de45d2707f08e424879172464e4a191b29218c46c9295e0ae478578e21d2b695f13e0f63a4ae88f22e1c493a225c825450c8890f22e5847d1170eea889d4942553708223a1b4c097313a594592be2242bc444579469e818d3d0fa93857927304594389272e42bd312d428649c26c26c9d16aab87715e2ae918b2b121571f44d8950e21356d08788f5951108f5440bc3894625a5245c8b50ee48c88896b121c85c89b2222788e8a88d28ba4a224ab)
(br 96
(br 90
(k 7 22 0x10e4f8890632fc4189e90a1291dc319371cc25657ca5937282ab94d262274b9853246a183894322c22d6509514f1c42bd2b21a5182e5430894d44711b12b21e9aa2226a8b828645895246508a526a4344e8810de54c4f83192b2152708915e0e42988b08928ca69090b22744c4229590ea508458b61cc494850a550448d0d141444b704d0e621c348831160f65188524e2948d)
(br 82
(k 7 21 0x1270b72e65c87123a2544dd570a343c8d8abade2e6aa89a95e24a49ca11252da9188b849c9315e53491a724b4b69993125a44584b53903a624aa96d28a474a12b2a88185570ee53c8e96d2c25643c97350c30255c11e30a469297325a49d291d225a28e13e54c96983184c09173365dc8e8694944d5411691354a5971355cc5056f15e62425292a8657d2b)
(br 74
(k 8 25 0xa1286458712e654d370e620c4dd230aa2a64b54512d4d448c9a93f28654d3108b4a448d2b1260e614450ccba461729584521e5b498951102262115294944d486a2224a12548c6f26c23657492a6e57c889232ae5149594f28c22421e9492b4951d0b71652a6585251d21e4948928ca126ab84e90a444448928a353c114bf12526c8ea4e11115e4ac4e83d9728685b9421422dc5c9270caaa82bc5092d6248e92b0ea274328814c42e49aa4a8b865c610934a49f)
(br 78
(k 8 26 0x939172e45b92321e474849315944d8429d25440e92b252224368711310b24f453ce90452a25dc8e89b4944950905ca4aa18849176b449484a56508929432463a4af941256ae8810b94d42dc4795d18946c518bb4344d4a787317e21c4f8832522869191d2821a448d7b07754416c4994225611e91abe1251bc32959252224a784197e9384693614251848ca111252cb794726a4f49494128649c24a228e62ec3d95b14643cb755c434929172f658c918ac96e23c9a8a312550c4948313d2842e53713626ec491d12b42421a50c694c4a89291373a52d)
(k 8 25 0x50a2e2628e92d18146c48d432da27c18d250775a44d4388b69425bcad88922e848228f210248ce909b07145c8d89f2b643c928bb4341143689b11227c3c88126a27286a4e0a1494a192310e51c3493113e3a4868890ee1d228e9295e5bc9b823d09246378790a32ec11251a8224e8ba561362462bd0d02c91124e50d990f60b4a295931254c9691d35a508830d23a44f45f92b27c850968af0d214c3788526e08a5084f52528a4c4a093550c4255f057a465b90f24e45c8d05316427d0d09f1e4308892e42242e6958812ae49c2bc9aa2e1049e90929a4b44c4a110d4943589290621a7488691724e5c85096d2be474a995b0ce49c8b1171dc8d050a5628c418b927c1d23195b0ee49c4946d25220c2c88926c93)))))
(br 77
(k 1 0 0x0)
(br 90
(br 91
(k 7 27 0xb688526a244218a11594f51b2124a44a53127e45428d1713d11293851a9a50c0bd2514115e2083197e2b65cc8690f0cc2d846c508c645c7709caca2341dc57a1a1124c5893024241dc50895494115490814a52304685926e4349e9651372245388129245494a465ac53048c8d9125593f0f6184439271022449b8a31cc46d11)
(br 136
(k 6 15 0x10d149031ac686a6a5749f8b19064949488d92715b4e45090f27e53494aa22364ad3d0518e2b98d69252525745844ad5d6254311513f2864f55148c50d65)
(k 8 27 0x55d430508865f9372ca16c49414946cad96526e3184350c849152144d50d1432caa88318660e2878428e61435948322e26a172254a189d21a28425d511435dccd84baca2fc50cab06963c50c958668d89f2a6b18399435cc23a9288921a4ac8aa4657c091a1292aae50c399812e64f4b2883012355ca70ab50c95a4a14e228b89162ca318928ee14e1dcaf1354e43990a274528bb13e5c8848fa0a72e4911122548d2622a223a4951b0812bcad95f26243c8b90d0a50631232bc48d571314dc2f02f1344190f13124a2988e8532148b8579120922250d13557c4948687b1434c4a592b2b64548b90f2be254691c450d3d04e4632844948b2622949489d2a2236238673029380e89c9121f42c8958d2604a6819ca70fa29883234a303e95e18c55)))
(br 93
(k 4 10 0x13a4d4bb87b0a61cca095f12545c8f)
(br 87
(k 7 21 0xab13a143494a12722244889f1165ec1149a82c2a38a6a1890a4611a5584d48d4345cc331432748889f46c494a39262ca45ca992a4c44ac4996733661cb99470664fc2385b2622744596d3a40c21e4950ea09a4689126e2743f93f0a79091dcb1937076184b594b27e18c5b1251ac15d9b2ee22c3d9412dc50c7488d0d61fc459371092dd5f123126444c49972f64e4af90d0e24c50f)
(br 78
(k 8 32 0xe628617e1dc2290d2e62343388f08d14d1b2624585b21e45c1989a91548caf85c49695512a52490845594b783da7a5eca094b3464548696b1a327a12d1b08522c50450d1b2d652d371251ccc988487b282435732b608b4dc9884330628492a2e2e61ed0f2dc08c2188b58c14725a194849610f6b299b2424345290a4dcbb9410e24d4b194912745c8787720c434a19272567488d8e92be4f893895a7a58c989472e64b445c8b2ba454a493711e4249093f21e27cbd87715b4d493)
(k 8 35 0x2345289f84693922a5cd372be1349088f0e9244529112920e9244a4a6a18444888a1a11c8b94e2fc086a196e0a7494868ce14346c888e91e43a53108504329d23049a4a5cc509572224fc5b94312716e4d419a5a2a63c814c85106284b99170d216c9a871126454ab88911e469312465584586914a234498114631bc53d2310d2149508f26e3a45d0a3a4a2a60c64588d46c45c92ab611a3c89ba2a1d2af8470bf1c4918fa11122c50a1e11129d2b11b2a64944190f22255c4987d0ba4c4918951cc4443d8fe2121fc3d88f13122c9f)))))))))
(br 138
(br 106
(k 8 23 0x9d06f13b30a8794914e26c4988d25a4853114908523a5a887a7626c599731264453d0b70bb16e4491e1134c49e8ab93b222584ac92d22e29d270f22444684697623c5912711a4f4214b727c0892349388f4f44f8fa1492125a8850f2234648931765785d98e0892d40ea9893d0c25b44b4a296d4ac4492713e648478fa112a085b97621e4acb691b25aac811a5da2e1d4790bb0bb2d46488944c4f51102c916498448bb29cad0bb075324598a711a1f434929212574428891944eca48af0c64b43b8551362cc4989396f324479d20892dc468c71763a47f)
(br 116
(k 6 23 0x468a713a2b4b92d625c4285f28e4b49d89191327a13a959472365a8569162564ecaf09a9721729392616a4485b94a16a5982752b2fc49ca396f3244787f)
(br 152
(k 5 15 0x2fc55887136a08bd96713549c9b96e28c538579094ac52d0f05caae47856a761a449917)
(br 100
(k 6 20 0x2a229a1365691d2265a95e16a878bf13e1123788791e21e888938a8a36aa8a88892d61a48ea2e2362bca1893a2e1bc9d0b50752b44e8d6112143175491432e55d13724c5247f14712b46c8894b2a253509)
(k 8 27 0xbb091a865049a83ea3665cb591724e4ec11b44cb74f42dca50ad4ac518ab97644856a9a1122ec46a22276ac85f87124e28c4689b1644450905931c1f44e94735a9488d8d217319b1834d49315748d1124e2cc444a305395a28c938a550c28656a8e0de49c2da362862dc598c781bc1bc8d21457ade4b41ed9f07b51c2c2468d2286bf86346c0f68d9462ec28c51d232f63a89191b294246a694357c2bca6a560de938932429b81474dd1b50c2b8ab13e57c8886324e5f866c5a856a9a274528a34acaa85ba92256c482a8d25ac45888a4e2c6a0a1e15e15e504bd8bb17e9697f2de57c4f847a462463b90f09533229cb592d49c2bc6911b4ac49a2614303da224683da1e958a52ca27c458b7282256445271fcb9)))))
(br 93
(br 91
(k 8 29 0x518af06a8208a550c1d92d15a9294903595e4f49f88a334af88ba621bc4883ba12264264a715f2d44a4a8a222a22da8b90914e2d43787f0e612a88b4615e2769b93f182b982bd312245ccbf94316a4f49493f15a484a148c2bc8ba1a1424ec8898b0a652c86ade146ad855cbf95d2969188f2be554ad8a5212494508990f2246264c115b1944345315a346578a593b2b69e93f2d62465cc505491cc3551104e88f15a4fd5b3349ba1e262234879891472bc57cad31e5244945aa7a0f61dd6506a53f2d49c81ea7a4341fc9544445c5386f0ca2644f56509a2b53713d2ee9686088f56c0ee5aa3a13a2b85792d504142a489925a445290010864a4a50ad91e2249487f12d4fc8793728e668a38ad2520f2244af0de3342549d0ad22e9688896a22e494c135513)
(br 70
(br 168
(k 8 23 0x25a6a8595171024d4ab96d30445d5d18f50c8e866a261f4a090922222622ec48598d60dc84a4a1aa1fc9f87d28a4b48e95326a4e4af95722250caea760fe5284453f2be39c3b96a22624644a7a2ce24caf96b2b62229f94b1122a69b8bd96b2b64fc3e95728a5049e9112a65753b13d4d455c4997127a5749da3a246b98ab8a144d0f0531124e48e913125584b49592ba1a4504370ad264378408990a644d312121f49a860a7a29caf0519131328b9350af4b42652313a2945387d24a0c14e44c95a5a4305110b25650d)
(br 158
(k 7 25 0x534a710918253459a56654bc8e728e4c44e8a315a25a1f4d52ce14e9b96b1135048689fa3a17209ea19792ae5a4498e726e286958af13f2b41b9410b94e42e5af10228c6aa4a111354b514b2be9d892a6a0611114252b24647448cb69571025945185949423c7d13f2d4475591252b4504d51094e50f)
(k 8 26 0x9887f0988b9ac22549d92d51cb59572ca6086f11723c4c4a3946117354abb122be4fd1108f29611e9f860a462e2c489fa2256895a7215e1dc5293b25622625a9598228e6a8a395a5bca294b1ce1bc9fa862864243791747451c9199f2ae4ac4e9a30a3ada9d8274b944c4fd8911723c37a4a0a3a56608e722e868578a185a4342c9252565b44ad2d18e55ca598915f4fc37a6e2fe20ca595d2ce504968a195e5acab857a4a47456891a7e5bc8688b95f26ead8535ec28c888e70f64fc849312ae494304af25a28eaf9432469a85c8a127e44c20c479825ac929652ae18286884a3a2741bd372f68782986f21e354b5)))
(br 63
(k 8 20 0x10f24a22ea886692b11744c54d0f10d50437909096aa29288baca60828551182888508951d418244498abe524bd96d21a15e92866a1e5c85f8b9276484bf95f106444a896527ea1849495979226a184c54757c9a90f2229189f92509543c898e72921828892d4a40f619c518872d629c954f42966692521a4aca08971224d4578a717221e3d8668ea50c9e91e0790ce244449513349e88f14a3e8598a322e1bc498a71322a27393b12543c3e82e8cd244d5)
(k 8 34 0x11d0578f61dc3795d2822453d4ac494cd10628c4949498b2be444222ab94b14658c4e55f33e684cb98d0554242f94130629d2b2860aa4346f13d2d650c5aace39c27a87a7e12a578256879491464fc9d9434a56f4d449457c4b5433049c92127e545471252222bc558910fa4787394715e5689184caae39c519511066a89e93f5945742649da4a15ea1a6e2462eea38929232920e4518a3a1a11cb7887a222949c92d4d42bd652425c8544631112245c92b45c4e4a695324a39ca19572fe2fc878a315aad913))))
(br 148
(br 83
(k 7 24 0x524d512316a22c4f96e4742dc96a262263e89308994224cb312746c525110d54ac10624c750f626cc70b716a4ad250f212d48ca199b12e20c498a32561f48d91e0b516639cd522223a3e8450da4d42d4c71264b47108e96e39c81063a2625a2d52306a96e50889a4e1aa5984d8b55749a9532aa1aa5188ea624ac4992a0e239c354a126413a50cd5123544af0d523644c5b9d216e31ca5)
(br 68
(br 82
(k 5 15 0x236284498ab15e474478712722fc7487d19b3244a899)
(k 8 34 0x739130a30ee14654c4393507a2cc1ca7a27a4f86911112a369821821d49b12622655816e84a7aae89ea820c12d49394f21216a1d41351116e9e95528227c5597e23c4b85b9222361465a8af22244c4799228a3254913d15e27c49941226748578e90aa44c939550921fc4988f13e28c598fa04ad4f312594b593b23a4dc459822628791323650c938630aa15e5b8b3254a488f1d21e4558971225045d09b0812dc6088f1d21b43285d1261fca10609130c91b45b8ab26e48487aaa4c44b89896a16a509390953a499060a3626ca18bf16e0e2a495512b2822d4e90e925c2dc739321423a47f0e91f49d093a3a4f4a496d0b548c7491123616a53d2b08796aae873c9d0fe27ca091112689824cc916a4c8498aa931255090a106f5bca789311628c2f90f1d223c4f8990fe44c7d35454c8e95126a5244c5232421352d51b0b31fc8988d92727c52446ce72dc226508b74e4cd))
(br 78
(br 116
(k 4 8 0x1424ac598a992325644cc1071354ae8bf)
(br 106
(k 7 25 0x9f1564ec4988f2b65545192d082a893d26e44c9385192a1462ba9189e94944cb795b1514dcaf89ea4e43caa9312dc46c4a81c8772dcb314f3344947d0b515e28c508830ae4fcd587f1275d4598932b648448d372d64d92b1491660de3e89514651c4388f18213f3047f16ea183890924e4b84d8af0b549cc9)
(k 8 36 0x2dc0de91b0256c8e93d23654c575132560ee878c0ad666c418c293104d498aae3b8bf2a617e87a9e26c2d5730a35e46049aa7a1424995b08b4dc27d133124b44255f1355544c52728212517e4dc209852364f4aaa6a2849da56264c109faae558495230879092dc4c93d23ae792b33657846cc12cc2cc51a861822dccd0a31256048987f33a2cc9588f3360992d4a087f46ca18b223624a2dd811352fc4d93721e44ccd95f24e10ea189113224c5787919405ba925a8e23029d8cd12616e578792943e86084a8fe49c2e84a8931463295f05a9462945595350c1fc993241929293d136254508ab19a23c97)))
(k 6 20 0x24e26c21e4a94b28e4ec5193516d29445892aa20fe8989a884a564f53109949c44d2d12724a4fc989511255c41899a504c11561094ac594a8a4a2569a85913749c42492a261945799214a354e9))))
(br 158
(br 78
(br 100
(k 7 24 0xaf12327e56ca88b517e2ae9a93657c55d4304da469693b28e060d3f276b29574952713f5ac2b45a96b3525e4ac8892e65749193b1064b4c114322c43d310a4a6a54426d570ca5fcbd89125a57c48d43302554b5a9e0b2a4a87a120a330648c9da4e4d48789295e544b794946c54ce917b24e57ca396f17e2e5371513024b513)
(br 96
(k 8 24 0x2d45904f88d09a5acaf93f1665a8878de1425b972172b982c91616a2848912748c225a91250d2224a086f5a41414942d8a12de51c5ad612e4af95121e5642e491a6e2ce4491d1234c45052b4ec09a5988110e23c2cc6906f2dc4f88915926c850bf0732dc8993f07523c0bc4716522c11ca3072146348449422345649b05bb42144348ad2a22344d91d142928c22824344fc3795d2d65c9262e21724590d25648c53d252a224aa189b4b414250ca9869256928ada6a2564d95911224c28d7328221e8993111357c50d2d42420c458b916e26cad93f17e424e9)
(br 92
(k 8 26 0x15e55cb3a3648c9b94f21e2fc598959469a93b26244c9682deab8a125a3d94321e2fd2713727e2bc9301a09a95e28c7b0ce2844289f9260de598bf17428624c552624b48988514d29c5191e57c7489a92314f042b025cc4194e8d93f12550c214a6a2624ab082bd3566c50c57ace22c49c9313e24e74891abe43c8d12521a43cad091a3615e06f65c50a46929311254d459d430e957c0f6145251494d50f0af24ad0889aae29e9d88d8afae25bcada6e14e116cda4e0bda3655d7722650c7495d12d22d590b316f46c4946046f48c1f89fa26042478af12524e5f89291b29aa188d93724e2fc968662f64ec52d971232bc9396f17e2b88da1224e29e918ad1d24dcd793122608d1653f0ae236b78a48572365f8c2a5a2bc49c1152517446d090e4684938e957d6502d88f2de28c60d0f2862bd1b2962264ec9696710a93a821251842295714615e898a0ab214457d0914e4ec7488b27cb7)
(k 7 19 0x1aa4489b0ba4942a8e911a39cb511e2bca49090fe2362366a82f28e9aa57cb388da4623ab5912236a6889a8612a8488985091311a0e50916648c8e93749496873a4e0ad26214e4dc989aa424590ca16a4a8a8a1a57496ab22b67496e053a4e28c5789f332424a48e92d44d87f1a443535))))
(br 92
(k 8 26 0xde2ac508a30ca31c4f8b50fa0a32144895f26a31c3495313e1f45a8ea262214b795f2ae05f46d3725a13e215130de32e3f8afa1a23c57cc70b54d48d12604f0592148d05911c46d0d04f55c22c9f0c71fc51816485122614348a32842ca2357130a66c5189f2d49aa4e05691116c749250d211e1e92d1221fc638a19160ec4dcb312621a9891a57855cb6896abe2aea18569262f2888331112cc26eb7a6a4689f14695848c5a94915e9290d12627e95896abe10a9c87f0912dc9883d8b744c2265b87b1264d5270af24e4e45b83212610a5b96613546ccd9273a414326a4690d46ca48e90852dc4f9112964e44fd232fe2820e89fabe2222889a8ca15e9887d12627e9584fc63aca15c3395f16a24c4f9410f64d4748510fa93a9a0bc55)
(k 8 26 0xb54fca7a721428d98725a0aca185129215a4880d69187228c8996e10628c428458218244b744ca185b1462722dca12149896a4343e8e91262c8888931ce25cb49490fa2ae4b486a4ea885185096a15a4892a25a26e2043097910e5452326c29e4fc4d9511ce5a8310da0be518a795a23c4b89391627c890b529224e7488d9423486a85aa4625c9586918e3a4938749422924285b93e23c550748b5204498a1112578958a4a469a89182da4e07a44cb70d23f8408892cc44ca193523a4ad09)))
(br 102
(k 7 30 0x12314944c65c0f2208a10ca5b4a98b31514e42b4b9494a28752be4b48e9212aa4c454c91a4e08b1ec2f4fc868bda6e50c2348d8b309e28ca19574ac4ac8da6a12d48c60d2711624aa192b53c0e23d9432964d40b90d23a2dca791b25655d6f052a4a2142e4a108544c194790b92642dc8911324a86898ae629e4952b03331c738fe10a0ea3c8c70853542847b0d22ae3548904716e5c8224b926424d350b72b49f)
(br 92
(k 8 26 0x5983a942224348331324e4b98fe10a488ad05b2d40f84fc3f8f62b43f11b13c1e42842887d1fca31560a1146938b729245c9b893a8657cb991603d86916ab2a4e0714949c8e926e4c43d88921a4687d20c57c3f84e96e4c420d272563584c93e15322c4f85524c4342151b4d42dc0d2a796d1269283f879234b591726a4344293904f8a34949a8852924ad1b0be13e434ad11b13c5ad3f1230ad4ad7326e9684f84490644c5baae11a2868d89ba4a0ec3f8330d610c7488d91303e4c94b16645c2d45694611a4948992124c0c7234308850aa3d8a30fe9188d87f11caf)
(k 8 27 0x12744c0d64e493a269f96f12e26244c7f15f2e6518a6a1a4dc2b489a364ac22c5692d2ac3544fc3c8f6638bf89c96aa989388998e21c5592523613ce90988c70d22b4d50f215a748e753c3542d450a461e4958691562ae6393e1d216a22c4a8a32263a4d505aa7228c358292921d4ad0f2224af0a88b53548303892a4982d47383f94224cd515e5983a4a889709e27c3f90d226638791422ac4191b10e1ac5189d1664c88989196e4ac3f91b24e2ac4c8ad16b4b4aba862ae9a8524b71d2224a5)))))))))
(br 132
(br 118
(k 1 0 0x0)
(br 106
(br 93
(br 143
(br 140
(k 6 19 0x2d62a49183d26253c4695f2ca2be312b2a8a146498710935644ad15123264264b89ce132968359314bc1f549)
(k 8 23 0x2da222275552824bc518b10eaa88254b59415549189925e0e250473a86ae9650955140c6a192f272594a285d1541c44d0a34b417c6a47d0772a23a9292c23044a4d11fc2aa3fa1e2be264204a08e2be80feb59292ea388518ba4bd310654949ad26621c26aa25247107d18c96894a5e2d4be9710b0aba888c1494494b684eabe5c4448af8a7344495430950b27389289243c4c4274d15f42cc9290224a45d1512d0ea2446089910e204b6915564494b8a220e2a091a1122465396116614e439170de24c558390810ab2548b8831264e86896a13a444b886515428c5589318c544b147414e9289fb5622e9888712528c234b305b4894c441943292264c292508729d451492624a88b94539c2e292a522d61175fc9d1ce2d426aaa24a1554acb992325e4cca7945252494178ba888928499a24ac3894127e4cc25511474a9))
(br 137
(k 7 19 0x3444fc16d334b43e89686b0fa51495a5e12d50ca38ee25234891a4a25ebd88915f24c8888baaa12b24aae847a2e4fc9997308d444a90578e2574468ae92a4a4969112dc4bd190928a92bc988a3a525ecb19332b2514a0868a5a2c44494916a8a8555291454950f)
(br 135
(k 6 22 0x9482755131e52c2c865125344b98330c65ac3e95516625e498c9a5657895ade14624a9791756c11a929592ea57cb796532256c2c84d25e5144d4439172f257cb7965122b68892824e4bea222468e919)
(br 139
(k 7 19 0x14d2664d4b584491e4749c8af93f0ea9685492a292554b587b0ee3444695e4bc4cc7f12b0a71462644e95d30aaf951106204545490af2a44bca68af4d4274890a92a2254e74c42bc4fce725a3045aa3225a14cd19190956ec4c4af3165b8aa95112b1f511)
(k 8 27 0xb694709792aa88b51a257ca489a848888857511494be94125e3884a9494d44c8a3ae63ea56256444a49521470ee23c5a8911122549a92929291a622562be88a6624a5b82a24cd310aea8e4cc9f8831324a44d4e74944a48f1254ac53d5f1310a297a4624aaa93a2461063f8b72525acada5a0a38ea534378c12e22acb789331e4a4ad8b10fe4d45b95e27e88889125554555612664b51d0a392b48c246a78a34c45988311e5fc9f8530fa4cc51ce70de25aaf8545234bca096f12656c2da4a8c125a56cb78510ea21c979712be888739122466891a246534738932aa5bc9693523a8c833a688a316613c328890be5752b0fa252525250de23cb28b51622468c94123a246969112661fd15)))))
(br 138
(k 8 29 0x6303a8e224ca894528e548a71665243c8cba9a0af534b696a2248e92d025ea68e24a4b52749a95f22e2ba58454989292564948a72ca5148e94126a4cc8892d2de45caf96e21426a4e92203485b912ce8a0afa51c578205172cc9d18e24c224a919222e3256d16d1122c82d52b1b5574c29174a42d4578a70a931c6517d49496a620b54bcb694d4645b48996209d2d4a091d22e4a4889130a72345995d26a1fc488524b5224498791f42365792f08d2144486d11324c8e8b30ee4b44e9d2034a56134c298913e4a4929652f657cb515e1f4a4895ada1549895d25a24c3f89789b07e2cc949330a695e4bc55a4a2524f88fa6224a2a88f1331fc4749325a2149d0af0b547ca90b315e898498548ba25e24a2ad2322e1544191314651c9d1661fc1028fa3a1362a48b91f23a5a99225613a5a8969929a82bd2f464d1)
(br 143
(br 100
(k 7 26 0x6893a136a18870be6ac8993310a12c4185504a93609526c2589132a688852ac4f8c70c61c42a51109330410a548af2cc494a30af0ee2644f88722e20c4a8d10d62cc2cca92341c4610a911d26c2a4d108d2cc50cc12be15e4e84f8ae8ca43c998929664a8598279a2255510951f411a9898e3f823a4d9a25a81364a87508a17c9c9410da4b4beaaa18c898b31466a42a824c952a4b1)
(br 96
(k 7 23 0x1f40921b48907724cb091764c2a8d10e21315747f11128a3a83a85a2861e84a89a31a468588754b426c5753125a22e688716fc2524d8b313e5b43f8a9274514989230e22350f0750b14b51909b0689520924d939282c999113f3268c89c91913adf843ac22322550f05f5b51d02743d8550e231d431d41f44eae213e2863fa520ee4988891a0ca4c92d09d4bd25)
(br 73
(k 5 16 0x43a2249446941262524c709889531ca92322cc4c89110a28c2349d)
(k 8 42 0x4ac25245cb895b2d43586113e564408871461d42685f474b29312725141562d4892464bc9894313e1d4a909d624899a20dab683447d5242924a413a4d9a24bcb51562223e88149427422e4e9a2af8888d118c15f48c8b8710e72ccd1222504b691a09f47479151252ae8389321365882245484fcb50ca5394509a8e85a91a306918a2abe23a28c9894f2be48cb28d11d416a539555642d52f0ba089474468711f411a449321e4a497d46423a2c4469112821d4b29552fa5a94913a4282743e8b313e20432899232594a288522218cb5162234ae95e11a4747f13105aa2ea49222544a43e85b4890fa4a8770a91ac1dc750952bc4945d1222d42acb125e5042a44a93324a2d4bc84d2a2a48aa85d5f42aa5d56d464286588951192a41952531e8e89c8558a7554be8b525e29e92a6224a4644c8712ba4448d31c12a3f82547524a64ca710e1845189d1662152d))))
(br 135
(k 6 22 0x12b0ee304aa96524c8994f16a2dc68838824c358388fa0e2548834a4ad94155c24d6f2ca18224c6892a47465d1327409d2ba4fcad97525e504b595f152988d10fe2c52923a444892c223442919)
(br 148
(k 8 33 0xee1334ad115b43f91325e0990a955498a5651c97aba2568b83895e0af2547d054ca924cc11462da4d444c8d91d15e54966077554910c10ea4bc4ac9315645c9188b2740665791307d166038aa24952b12f4749f95231a998ab116498498ea1fcc903d8290721442a9170d220c438910ea4cc9f92f23a1142c8958fa6b44593a444a284eaca44c318891525a82cc9893a2864c439d2515e2625a8578b51a43c84498257d8114744ca284936a55439c6309d4bc4c51723a4ccb711312522614c4d94f0af48c3c897a86152b293f2662268b88b274286578fa16a328e718524d4d026d5723651c305170fe50cbc8b7254c893327e48c97850c952264e864a9a474b10bca463452d)
(br 153
(k 8 30 0x234a922267c26a5b94d5242628b91d13e4948894726a194a192b23224c74a5a11345cb31ce2324289f9352be45c8991923a444c1053a564b845d495fc4b4a48af96e5548c91b10a2cc73a9e1d21434b42d8931ce9892225a262494b729e26c214b30fa226b788d23213c4f88f2ac23a5fcb32361d45588b2262544892334414d32a474b891b22e39d97282544d7893274a195f0fa344278651d22444b91918e9785584b4ab0fe1f4a726427c24d133245fc898c71d2182a488c9360fa488958aa8fa64860a9a2745b962113494919172aa2244454925e3a41b44685d0ea4949791d4644949d262534b5)
(k 7 26 0x1352d48e82344595e214488559322c42bc9692a12d31c5513e1624184c8b10d244c7f23a1d28d87711d1624488ea5ea3827c7d2925f436a320a494e214968af12245c48d1316a4bc8e87751cb709691324a20c7487d1ce25c8e8af2564bc3ba8e4e85454d0da474ab89f3440d25a9250fa15e4e92d23a14e4f86f0c61fc4d89912a1625b913232444b3047551554c91493041495444d92d2c493)))))))
(br 90
(br 138
(k 8 28 0xa59734ac2bc51cb98518e657c578544af50c59a56584a0aae594057a86689852be504ac91b1925c4a31724c51f13d4cca48649ce286252958b12b25045c94926a2352308517d1925193d494146262ad95923a4cca5a5e15e95a2e0918d21c4a311a5843687d18e2fca08b11122568e93614323e2b6afa5627a5c82e5434cc9494517d0a34f57b0e2172a08b594119e5a45387131a594b192326659cac92923a8d8a2ae235a1d5490bb39c5cc999293062ccb89432d2674328711492553507d45d11057a5e514b88e717e5cc9e8b12aa474a089b2524ccad95f26a5248ba9a09ea6a4c458d2b0775644d469296236998c755ca48bf1ce47c5895f13686847d1b44c4aca493d0c62c4a388509f2bc9292f0b12fc4d89d3a448c9997f33a2fca298f22e5243a4b1282584b291127a50c505132aa16523525111112978869ce1352868d9134c45c52923a5b8d693511f2c48992b2be604b990d2925b519)
(br 134
(k 8 35 0xb14d451c29c0b94d45b87d46ccf09e11c4f8bf55ca28a4a7226a3898f30252ca784689996e9195b16d4942344a88713e48c388a723a9589c88d57c8508526c46d1911b162a882693a09a0a9b2e5fcc59252c653ca0a362a29192b2326793d09718c46c9e9a2246c786792b2b6c08a311d11a1342889910a18c8c9822369c8ee24a4cc87a260894d4ad89d2c2534be89b21e53c919312b21dc4d54145c48c1125ba3611c4d8b30e25e42352b23216240855a3a4942c4750b743c2c49d14756c98829c3aaae13a878632269e8ab8559461468798104d30428c4711b2dc28c430853444948da4607d28c458c66795e1025d88e88eada54428d2513918c4e57d0415643a88515117629c4296b23a14e2728e94611a5899713a1d491a2e162304a48752fa44cb592357c4e4b8a3246d1f11b1232dce7)
(br 142
(br 143
(k 7 25 0x28e5d81dcd11c4b683f0ba1d44f89d16233c33c6896d234428c909d0ea3252528c358550b59464d93327e21e4bc4bccf087224408b109d5c426d251251d4c10b1192304cf8a88e20fc3a92514227a408cf4444941a4bb2824cc978bd99e1ac4493f155151494ba9451025942e94127a2e651971444588a1a3254823268a724bd17)
(k 8 27 0x33c2d25c4aa97b28e5e4a8aae1d45192946c5491130227e5d89b2860bf49428cb999e17c33c9aa660e244860a7e27e88854d112ec1ec608a112f4445788d2552b0c123633c33ca15941ec51808e51a5667933272538a99332864bc2bc5089b26a2a43a8cf1162356514e444b7067a4a5e4229610cf65cb68c1077324978712e22044697b13650c4a90a0b72741c87534a2bc0eeb2a6a19e8885b97610a4d97b2e650c08d33d2b29a65c9993f2720ee5b89b0a162c1ec832e650c33d9d2da31e8daa21a244a4615e26c5089ea2228cad92f13a58860a2e2965448b8a72664d4a18678871469198f2de14228c129351123893d0a130429d2b13321519))
(br 146
(br 103
(k 7 25 0x83068a52a99670b618cb28a909f0f6888a88d20d24449787707251cb389d132c481c5114ac2dc8507132448c5b8b290a4689487d27a3242385b9461024689f8c665c959112bc2b6a686495e134949110c11f57129204c93e2ac5793d0fa1ec26aae0e42395b07128c3182353d28e56c1c90a02093d2e4a384d10e28c8d59404e3ba522ae1724687d165214c90af524524a915728e4a4a496e13d43c9996529a88a6a11a5b494a3e1352bd19)
(k 8 25 0x538870fa44446d3d31e5fc5f88da7e12310e344a71b418c5183a87b1165b828982445291490c7444390bf17d2bc4cc773025c450d2b0da0e2888851524648107510263cc096127a5ecb39711d256c959491293445c8ba0b74a49e89fa86464b3a260e29782c2998b92b651c378af11112a898b2a3226c268a39a20b66394e10ac78b8a564bc344772341c42fcaf11a4c850d230d244450cd139c4d454c7113656cce89791a5250f0772521549f913236204c90990a3172538c947c2a44445b8692849589710e254a391f11325621c4b94717247c54a7a0f64a55111f5b454c9d05ba9a4c847d4339c5c4254a31325b45b9471ce3448d23229a4f4979432664a4919474d4bb))
(br 136
(k 7 17 0x14f17d47c9e91b29229a9188f92a20c2a49a93d23650c6394e43c3a8cf172133524a192f1624a4368950cf2662ec5d4a70a71624a85cb0614e94842ab63064a4c14f45254f4ac2c49a853a7a3044c88116e1d4678b911243ca6a8a22e74913)
(k 8 36 0x9485f89485b92f55cad91733c772a20ee48d9d292989651629a84d443152554a495b25e4ad431a22544ac8913151409a172b689b16620d350d6344bc9612b6254a191a2844282aa958b94d49f93916e5149792351c28cbb1d215e8c8465354cc8991f0b7044a622546788d29a9a8d11d244c508b1232368146578e92322dca4a6a2ecac95516d2c43a4a1919246a684693a47c9491329c048cb718e3448c96b21e59cce9752fa45cad86d25e3058d4c5351763485049d292234810678b114e232468bb286274a6a6a3a47d0958b32da25cad96b26650d350af13a2c4304751422ae4bca98832ca50459887172428304b11a51b1d20e91724cd6f18e5fc6794f06a57ca713551c26a8d96d2569496127211943c9f94b2664e4a19470a7144948a12fe56c749415342dc8123e26a5d9134f40f69a87121e48cb6945252584a193910a0e26093323e44cc9))))))
(br 80
(k 8 36 0x2c407110e585554744a82997e29c558a30753a41c4bb0fe2cc304690c14b426cb10a92042054d2744c9390bb5142ed110678af1662c49d1a24285551d12946c9c91121e4b48b96e2223a55129244c9880752dc3f87112633c5589b47474860a9a0549a28eb12312b695109b1d24093a27c4289922292858abe46423e24a6094f2264acb4892ac21823a4ae92b4f4a8959274408ab09d1d22ecac91325647cb30e92148b9192724c447d2d15e5d4a28b11322548889f234638b9)
(br 134
(br 140
(k 5 11 0x96874917594594af21e0eaa88e710f4f48a88e9612368f949)
(br 104
(k 7 33 0xee9a88515e4741231d4b90fe4ccb689f226539170c622c2891f10e24c4b8bb08d28c2bc8f93310a3e847956224494b31362fcac88e90223a7493909a8851660a34d492926468810a3166bd92d0929265d84ea3e2bcc11351a411aa68af17e2ec4789b1d2488a68e91462055f)
(br 96
(k 8 31 0x5791d058a564742c4bf2c616244a6a21c3b8a592511255c9321e23a9e85d8aa1552826249691711d2553321e2ec9e8692622e49285b809c959324285125a45c2154d4d455d6313522ea482a97324c9d09a93a3882c56d04aa669a8b710a2bc9b0b692a8f845c951252f22245d93112a4f4b70ca4084e89a85f0bf2dc518cf2b613a4d97d2c42154d13344c87891a3e16e33c5527a1c55f0a6925262b281dcb751c9c96109d5046397b16628c3488916511223ca595e44c95841a1e057a4620d650d24e4968892564d96f2b612d145504b745c4e51f12513a2c4b2a3a09b45c47d472542cab691324c4b4a0891a9a4e49890f0bea4667975256af85b95f4f4154928952664ac9c8b125a4f4bb019e958b727a224afaae53c9c97231c4c8830c62544d8ab9462cc1c4af09345c4ad2d17614f04eaca6787f34231c959721a4318950c22245d8a315e9184a85f10a5889585ca7a4950f4d48d)
(br 95
(k 5 17 0x1fcb121e58c41a361dd3529e3a4af88d8d24b42c44ea5639c8f913)
(br 77
(k 4 12 0x12326639cb721e4f4ad88312e4ac8f8e9)
(br 154
(k 8 41 0x7319e5b85ba465b4538ab1262cc8a92d0ca264418a30fa45c4b95b256236468878a711b03b96e33c3d84f8b612b23cb991527a1d4a588930654c2687b08f23627c3593d2dcaf90f2de56ca391a0b25383b9062cc28aae45c2dd490aba9e5893a14f2343d94727a14e19e4eaa613a588cb9562a6aa88a91e18caf08513a43ca49162ae11a11a4c95e4cc8b8fa24a15e5892a19e57c57a5a13a1dca30a321e49972236234578e725a56c879250b15453911724624a8796f16e5d8578a716e53c929510c21cc369230ee1743a8a319e22ca49d219e8e822e1fcb90f623ca393910e5348e926494a78691322ac918bb25a1dcc7)
(k 8 40 0xa295e9186d0fa22a999850fe5545384cc0cf48c8996e54cad94b21e3b91a5d4cb98516628ca28a715e1d4aa90a2244994925a47c9c92b27a0e94b4a6829a8211ab68a3a2643c4cd1b0e9454214632a2146a291f1454e4638a291211a5152b15f4f4b104b4e92565149c8b32346514505953328a18c3fa462bc7729224c879854941dc2824543a90f2262cc53997074a9a45caf85bae699851132468892a24e92b0e924c3188d89922c9e84ca3e524638aa0af4e4bb1330ca5049c94527a2ec49902106234a293927aac88d9ce2f62dc5b48547455c8e88d2724ac2dce911625c11a7498e16e525591024c49e8a723e28c2dc5c9321d239c8e966112474bb24a154950b724a22a5044cc75146224c287f1764aca491f48c71)))))))
(br 138
(br 78
(k 8 31 0x979925343b9552925043e8548a1a4a226a691b2825c85ca2e20498892a5229c2bc589492822e8649562cc27a739252da4b4aa9310ce4a4a4951172534bf0cf1525c48b95127a564a68a717e2aca49411661f49b0b12ec448928ab91e08533c8f95523645ca893d29a51ca489513e44caf0812fc2fc551ce29c558bb1722cc39c7f34411b3458929a8e89e81dd2512a614a48bf2e48b96e2822624ac929525c4ac89b17eb086888e9762cc5488516e234a69312921a4ac9411c42bc5b82352f2e46789ea4a45c989d20d12864f45b59d2a24c496a5622c1d54916e53535)
(br 160
(k 2 2 0x648bb)
(br 104
(k 6 25 0x5d91728c950a8935474948610ea244be93d0851b43591913627d2f09555c4488e95e46c214bf19e11f2ec7d1352e4a68b3)
(br 62
(k 6 28 0x4792f2ec4b8ab13528c3c89b0952a48e8c7226464928889d21c431c6914920443831cb15c4598852fa11e1fc739472e24743891922621c928e92fa5f895a52534448cf)
(br 171
(k 7 27 0x12318f0b6958ab16312f31ce923e1112dc444c710a5c4409595e43885c96615225e9591324a134bf08d172444898e923e49451871112308898e929c4392a25644d29016288a5647c8993133a634389473122bab295925a2629a8549ce4a4444b291328e4d56d0b126a4292a1622e5230c726a27a548b315e2146b1834743099216ea68cf)
(k 8 31 0x2cc5c84d11a594b88871ce474b0931232494388738518af9ce469470f625e5c846ab211e39c268b315e1e88fa3a12a388b9a6a6484a96e24a28a73935292465232260792e4e90b2a624ac594b928a584888852928b92900c65889310e5c4999670fe888b29254bc950a945c2ca4a9362042c8588cf2e2468aa8e20bb254890b14a42c497a3a27a5b895a9227a9a9612624645745b9113a45d09e9352fa124988851d42ac9303a92b444429722043248d0d61264f91d03891d254b311131c4d88914e15531cb10e72fc8996116e464928499d233c6d058a7a4a492a9a146246928589724745b94926a3a4b091129a4652d))))))
(br 92
(k 1 0 0x0)
(br 146
(k 7 33 0x6f0fa20c5f95b2f650c33d3d2ba2044a8a9a1e136338a306524c48d2b093312c788d0ab92a20c4988b23651cc788d1464388da521ec4fc55d350fa5c49790f322584c78aba525ecc109f099a7e1f4609292ba6487b0fe29c598710ea2351f07b544234bb0a198213e1d55711a1442e8ab0712bc234c907723c4d4c092623e1d4a93442541c46790a5ba3a15274899274888c7)
(br 152
(k 2 2 0x47cc9)
(k 8 30 0x27a4cc3a4678c91345d9292461923044ad2d10a074459232a22dc951060e90d22dc64a3a8d89921e4e94f0be01fcd10a350c2a52f11a1942a4c92a28e8532742488ea8214319220c2a9572be5449d19c3046886318e2fc7b0878ab15e2cc4088d474852ea5144c89e97d11a5044987b11688864a721522f91b47c8c8a69232524bc99864a2e1468f88f93623e598890952644e8c897f346264a8945282444aa94d25a5b842896a4654446c9d2665348bada46446c5592925e53c8c97f13657c3192d1325f84aa3a3a48784a93d4ac15d44499a3e53447d2f12f4b49e8c126a55c4789ea564e47490f56c1765191d13623c9c8b319e31c3d8c111b2dc4c91713d4b43e91921e4ac7491a5883a85f8c111f2ecba96111d46cd118e2cc50cb089526a544a910a1a45b8e927223aa084e91a24488899093324a694f23238823a469a212948cb129c254539232b62cc8c8bf2665849c8932822743887b22ea4913))))))))))
(br 134
(br 118
(k 1 0 0x0)
(br 88
(br 91
(br 139
(k 8 28 0x91132122449190488379668d8e929a3048c9510852754911b2b40cd224852725c85c8912345cc878470de4dc1d8ad04611a91817c9a86d0ea19c5b0de49cd79371122e4a78b328e2982348f1acad848a2a24667a7613a4d84889d13629c214cd11a51857c7f03ca72a889b3663048996126656c74874a2a2b62141cc35a3667a5a2464b4bb04e48928c4d9270324740e6a488a5342d88d2d4234528b52262464d8630d6254136678de16c544ad91e26e48cbb2bc1724c89a92228c244b794e2e616c9508d2244d82554f0bc1bd8f1652924d4a293b56c122468bb19ea6823d512b42142654518228c579750ea4d44a8b505e554a493931eaf826ccd12a2d4c09550c61ec1ed1315128c8d8ad1229389a8c112a2666691b2cd11)
(br 90
(k 7 24 0x22434a922ecad97923a49c3583986f0ce5648c9270d62289f12326c12a9188d9464288ea2612219e4291d29c15e8e94763c4e8cb8855342364a8b613a13e429132fc32e68cbd95331e534aa97f53cb992727215e8996f11356d11123236444e7031a2223429c850e62244ea6613728c4285b2662fd3b)
(br 83
(k 7 26 0x14607527a144cd1469194b28211e2644693329a67893a72266ad8594cd4dc1126689151c48cb2a9219aa886691111e5249e97b2724dcb595b2a62cc0fd3329a204aea8a2d648c2ae91a362be9c94d1192cd3511b232aa842a2a0b62cc9509109a5281d5231322444d83f2b427c2664b4cd11a484a6abe8983788f22627c4694d0fe8e8e7)
(k 8 34 0x1722144a91d07e29426a4e2b408c2996523c4d8224cf136b3867ae617e8d8918791022b45f83f09e554a29392324848886524e2244d8a48968850ca54c5993a26c2e48d27239c26d111bc5241d291a5a46c5243b1ce14a268528f22cc3d92205b0c6335231668784e82c84d1452546f14a60a9e1661575249d4544f4255335ac27c5f0428a29331148a88948c53d0f2362b4328a51ce17d4104d4851a44cc912e6304968e72769b82149f12a4dc4d91525a39c8e88f2ba166a0ab609124e4b4a09374cc91a2603a8852321e54f1720f64688948ccb96f22a4e4a5844a760fcad9132bc11e378af2ec524b98c12824d48e84d2ae44c9692351c5184e8af0bf2e4468e714725426c48c8f24e2444289a15e5d848d4725a8989a92d56c28a91866a364d4939211ce2fc328854442bc5052310a44d0f04d83591e918919761cc888a333c254669472422e4428b30cd1a44e859a2610a44c4889b2fc9b8ad4cc99))))
(br 140
(br 143
(k 8 29 0xb54ec5b4b897722e9993d0518b94d44d8a70ea64d4f17123453d4531e22ebc8aaa3a11d29551059a72568aa91d5f41829994f5744747b060a6aaf8990ad2361a43a8912aa4f4af933172574a48a714ab284c979166ac8b2a4239c9181266089a2fc4ecb316a31ea486095a1825185853b20c5c89994e29253d990c148c55451a560f20f2668599462d460939256a889e8a8a664d4a49450752f20d65a8ad4ec670a28afad62d8f619e2b2468a78c61fcae85aa6611a9a92b46c0b6468a32bd1105a9461731324196d19a5fcae95f2466085395aa588e8335175ac7392306f4ed370a71462765a8c10be4b4e9)
(br 138
(k 3 5 0x58c9986794e236ae8e9)
(br 103
(k 7 19 0x46c444b51d22226085a932151444a295324643c9093514a4dca307d1823f85183918246ca684d1e427a4495e1d2b28a485ca2220c630c799a4d826e8d95e4742bd2b13945c3043114e23629d3d0b995e8793324e20c8d0a78a546c749392224f52d)
(br 153
(k 7 25 0x3a4b592e32e5989b09b24c4792b2e618e1395148f35e5cc2b555166244a58a516a67c4d821ade22260a2e1fc4f8918e92c24ac34a9e26e968479651825ac4d9212fa554529372e2a4830a8b99a19c9592d2a653c528b52424dc748334bea225944689f0ce9189b23a2cca704789753c3e8731321bc5587522213e5a9550be1fc468a746c1652b47911118e3392d26e4acb88a52aa29e8d9721725ad35)
(br 93
(k 6 15 0x22222e4ad4d26a2d44449e89ea8a294b895324252c9a90f53c294889615942229eafe25ab5824d5123a23c5786526a26539)
(k 8 31 0x889393048d93714e4ac488971a51a42d45293922e2649087f2a6554a294b07f27a9d88da5614e9b9611826684b55113e524a99112aa498a783199a428a68b922e57854d452724dca585aa7630416d4d1269384445aaa25cc4449c99a5c445d490c12bc428528aa99a8d8a888d0ca52c5293715e2d45994eb7866937474444e726a14f4ec57857a9a24c5449a8af2e4ae8992c21828ea1e28a1465c8691272363049c94b30a5545288dae26688d8cd214544608cd10a54c930cd47446d371ce182879355ac49c958af1ce48ca6860a2e16a888a7139474514ac91d4dd790294748ad544c10ea214489350ad29c4baca29e08349c4ec970864749a90f15e0acb52562cc12e5a8c62b4378349321ce4d87f2ca5f88b89188525a6088b9d249c24c9912312349c32885256888a8a3a4d4c7))))))
(br 77
(k 8 33 0x2664b49e98f25649c2f65a89a608958ca09a599590124b50ca20d113342828b93a4848e8544c111e5649991103b4d445c888810f24b42c99a4744d4b3242182234654e42bc678592920fa5a89d5342668b9792564845a94d15e1a4448ea09922e4f4a596729e584ab8a50d660860a4e266be893933032295652a616a47c939174d4ac85aa3a2043489d12225c950952ba50447cb52420fa8e88313a23cbf0969352c652c8b933126668b50d22bca68a512a5389092b27a73858ca99173044d4bf1355ac3045a99a39c3a94d4dc126524ad8cf23e60a1e0514991ac3e93730247465ca491d5d4478479121a49a8a53043f89d12222255ca30329822d43b11129a4181a4c15843044a9021e45395912e1591494f48f96d3124cc60a22224cd48c4cc48d1f0188e75443b12a5686786a4c147c2d4af17e2cca69111514ac499d20cf3a515)
(br 63
(br 116
(k 5 18 0x52c9e89daa24e49691d24612a8f88e8c2274235331455044c8970a511a4188b9662be5f8a7)
(br 136
(k 8 21 0x7507b2544288f0f225d2b0a60792643d88f11f3049684b8ea668598a307e23c4b44ac9548c28c430f254c4ad3308f87e28c598c7182298ae8952bc2bc8514d46d4f06308d2642987d07e4486389510a4d431d332e624c5184896633424c4a88e12a2bc9c83f2ec178534751e4164544950ea2149387d14e3345b45c30423c951393349687d0c11e4650999232a24e4aa92d17f23d5f15144c4ed2b14f19a9a891ace484a6a7a24e544e714f0fa1ce4c84a922534578972825f8b993309548c90851a2e534cf)
(k 8 22 0x8b80d25185915e19448a2e26442a721321ec950650af0b64a8de172a68328958992553309a99a2e4a70ea1355244d4992a21643288923a3e8e703e94a5fc9e93324e27c4a88948c0720b6448790d6608a70b22e4428e72340b2a08992741823e8650ea1bc2d88f27a26417c51cb92925785792a22e8a84fa6622a27c9117326a304b089926653c469270ca12a1a4b327416c5794e25c51ca78852b243c4b8af24e26aa095d05a1ec1a4992fc224bca3a0fa2742c92b07d0ec3288d132112578479720c64a99e39d1b)))
(br 70
(br 116
(k 6 20 0x13312e244598c118e1944cd3d2ca1d44a88515144414c5cada0ea4452d0c22a24c846cb918e3054109b94620c358972d42151d)
(br 96
(k 8 27 0x5140653503394631c4e86d0e61465d87b16620c992224f42a22295a12a1284ab2208a1c82990a222584ca85b302112d48ca0421f5991110a60f4be9710fa15e9a99927a208428af0b624c9b81908f11245c89937114ca88995a0de15e4c92a1412ae33cb09792a624c428af27a51d456a53908512a8e82bc88a8a4d42884529a1bc3e86d0e631c3591d13a2148985b2d428c8786f29e0ec1148f01144d514990890d4b285f23a074568f211e33c5d88316a2543e8a32944d4254bca8a2048d93d282534328ad32a47449)
(k 8 31 0x2d8b904e48f31c29883082428638ab47c4981f17623e9a89c84ca3e2e44989c893246478e75442ecaf883126b08428de11f2ecb316a17615a2787b1261761172ed2310628ab695b27a1764983a94e0f2558651ce4784c83591e9a82ac5b17c2ec538991bc4d4910a749c1d41cc8f86b1261ec3c8ab31d5f02f98e23c3790a09519c810411122b444cbb08f2543385f2b64b82ec992d4244b344415b4eca293d0994d5112fe4dc0ae19c4d4e4a3022ea8a725da1e05389a20c4484127a518b92a216ccf11f0918a8972478575230ca4c91d10a4e4af82da3e8891528e2e69a8cf0a728c31cb52bc4e85384dca38b90de504cf22648c9d86312a578519561ac3985791e11e4e8830af16a1cc418ab16c4d4910af0b64b828c7b0c61cc9989511e2751d1ce11e29c29c6b0b970429d3315625c398a30c208f2e48eaf2194898832c22d4850a71224cd110969462ac48c898a316a42a4e132224a89662b51b)))
(br 78
(k 4 9 0xbf29e2ac4191d16a4d4ac897)
(br 147
(k 8 29 0xc18992de2942f95f07d03499e2044c96a0bc329592724843c9371232e4a30672cc898888991ac25d330cf1cc33c7b09729e47cad0991334448e89725a45c9304c9113343589719e3784ca1e172a684a89995a5f88883d95a24cc708899e2144a86f09919a5985aa1e1ec418c717e60828c8b89b96a254379334e4c381f98e12e1062764299a18e4a83c96612eba84299e12e5a85c8cf16a5186684499e254498b311f5fc2d5332a633a221112144e4a318e47d2d0b52fc1948f88125a184358a51065e43e94d0de214998ad0a324c638998b527c1ecbf30447)
(k 7 19 0x58c9913912b1ec2bc8f12e4a84b96612e45ccd29a12a9184c8935ac1110a42f9152de24c57939624a694622e2d43f091982528e70cf09e2fcab8af51c2542946b4dc1ce518992461ec9b94715e8f81f89725648c8a96523e4f50f0cd08f19a678299561bc4a8888f624423caf0a099e2bc971512642bcb908f28e25c730cf4cc6942d8950f62bc9ba3e21e4186690f2cd1b))))))))
(br 104
(br 142
(k 8 31 0x234890890891761648d0bb1242d4af17e11a4787f4e44e4790fa16a6685199e1ce15667a3614e47c5d8bf1562bc4999911b28ca68652aa26c5693a11f11f24c5398911e468cd0a233d2510f23e44c1488b0f651c6686510225cbc8a315629c8d8b50a323e24c8917e5944e8b3059a3e5686097330e46c4b88b15a2ac538b316a5944e9794ccac94a1552242664482d8af106294c109a1f4d4a6a0b6b293d29a4942c8ad1742d4534ad17e4947513914525649c27640a3e43cbaaa263414e46a7a2724789c8ca4d4aa867aca3342e87546433c4795927a4cc33cc11261e46911f1654cc26c9d24a23e5693d11e1d44b8a71562fce9)
(br 154
(br 82
(br 140
(k 4 10 0x17e2bc3a4cf2963044ec6125a5349c915)
(k 8 29 0x13a4990f17e25c578b319a2d48f8851175042e447c710c493a5943e9511361082e5575543f982276182678751165a4304516043d81852528c4883a8920c115e58c24d694946922a2242cc504990a0a3e4cc4f8a8a5a4ec4697222ab385c9471674cd6d14120c6741d51f132614929532aa34a3623e17e19eab86916a2663f88d93e2ac5997213e448678894dc4cc8d8cf12e4c84c8f613446c9294624a4b48b92720c26ec4a2ab880e24e932304b288958419a20cb309b2d44f94f11f166448872be33c2ae20ca795f1321fc8513e5444987b2e42ccab05ca364794e2664549d95f09d2fc4d8ab1665f44589728a2d4128af092134a884f8ea1ec5189114e5854d0b92a61ac4d8972da334539b50a32bc224a88b92cc33c830aba8249c5192611228d630994cc265251530e42e47b17e23c33c6e471305391632a265c4895b12605989a335392643494d2caac8a88cf09f29c20cbf1562cce9))
(br 138
(k 2 3 0x33c8f919)
(br 116
(k 4 8 0x18224c8d03d88d47ca712e594598bf)
(br 140
(k 3 6 0x33c608aaa3e24cb2939)
(br 172
(k 6 19 0x15108d4f448c7b23e28d1b0a72ac2348f05196a3189b11b1fc47ccd11b2fc47c6904e89947c4384315e19c6694d2cc4995b15111a5d965)
(br 102
(k 5 11 0x1c49911e2ac47c9297626c47c428932be244176268854e4a72c22d49e8b3)
(br 156
(k 5 18 0x5d85d8c15443089716a28c24d4523418246995322174498af25a1043094536a1c8510ca2444298d)
(k 8 24 0x23e5ca3621c4d8ab0f624c478bf15e11f2cc4c52512224a25a51ca707b24a8f8932e447c510b31260e4b089b10e27d3306795e1724984296622c4d8ba07526429c4b84708a604b08710c24285210a13211f2cd1b2c614e4184ba662a84688e14e3f961136d484cc8d99e5bcad8831264782c6b28132624c8af08e26cbf1690f62bd3d03a8a724620c4f89195e1cc23c932e4b08b223e2fcab07b15e23c8927429c4e91f26610a468b33022ac9d82bc7b224b50b504697256c4996511e4289117e264690b308d8890e224c4c9722363b8a885ca6626e9d97d0be53c8784ea7a4c4b32343387b04f99e4184690e16a4587d01dc5b0f61fc418931126786306a184968710fa2143491e1264d85991f2fc579820958d223c6785925a534a291a2e4a302a822e4793b494b90a26a4439612745589714e09da4a5b4a588f2c25349d264264af16a4b4a28910fa28cbb))))))))
(br 115
(k 2 2 0x5191b)
(br 160
(br 138
(k 4 8 0xaa81c4b94945694a57c44879)
(br 70
(k 8 26 0x13a8f84944ca3e5ad452724ac5353b37a5749995906228a56d6d0664bb11625c518c1199095252723a4ac9332f29682d8ab15a1a82e4c114b23c568a3294564650b915a5155f022cb95446908f8cf3049889112e51c5d8678b91765b448a2e1828986514e49825a8d8c11d2b689f1462b4850532564b492937226266bf8225391255451f1d25acab8a8a365988f92315a29c9b15112347c9c94d0694ec48ca7037aa2c4855c8957c4cd6d1510d257cc496d3a44296a1d24ec5692d14e5943f89317657d3d)
(k 8 21 0x1590e92a24c84589d9822762266088316625d5115129cab88fa462ee47d250349824d8bf29426c2944b8510b25eca28910ba1944296514e4995a11733c14a8f9330f223e3faa22fc63125028c59abe8f87b11e25c538fe55c9189c93646ccd02bc7109d1555125a14413a9193618c2e846ccf45c4cc4d94eb68748528b315a20460aa22fc2941947f15a5fcaf11f55c44d650cd215471594f409a4ecab97f2d6304b294d13a4c97d2ec0b92b247cbe94a10246c9991217c45c7b0a329c295251d22b45daa24f4b5)))
(br 82
(k 8 25 0xc10e947cab92713e54c51410c4ccaa927304ae8551462d4cf0b547cc69254ec3484ed4d2142326092531a13e99a462762a2a991f2264949195e1265345dd172665387488f94d46c928a9a8e1ec2e5171d44e4610215330b9266554ca9612b24853b5345384993226c3d8af23e4e8aaa5a19e296938bf21e44c3051715747c2fc9b17f4842fd610b928c8c95913311e494a289b3a45a4cd0932ac47cb30b32465388c95e1822e4ad5944cc8905c95a4943887f2e21ec3485ca2e57c4d97d2c222515)
(k 7 28 0x274468bb2ca07524c2e44c93e194558971222045182353b29e55cb317e11a12b4ec5f9332de53d4516d194aa82b5511d4899764f445ca711b15a57a9a1548a81172b24e56d0f625c4f99e11a5993d14ea687523247c5955f1022fc5688922a2bc850b913a3a4304772be29cb509927a4d81320ee679590fa4e88712225c3a4b50f62ac3183b9761824d8ad0854644945a94e16a0b65d8a72042355f534464af1124548fa4627266869))))))
(br 102
(br 136
(br 103
(k 8 23 0x811892b2524408bb0f64d47127210610648c8d8652c257cb52921fc5443e95f1a54119b1641ec8e89311e6149693928a4d51914f1354ac8f91711e24d7704cd512d4b593928a1643283d8b52544988f29c1323a8812142553d0992825244b84c946b28939362465e4428750ca4acb18f227c26c2ec990d25244f8830991bcb185b0ca464429820ce1cc368830fe49c3183d97646c5b9233121412656511723c2385b0931e49e82989908e254850a72d411e3482dd412644853d0ba49c8c9562362644787f27cb9)
(br 93
(k 7 25 0x122a08a889a88f8a32421986115a5e4b0a824c8a791e0ae3a91d2a62668c85152329221ca98f60b55045147b2ca524ad95363c464a793b24256ca9afe26a464e70c107b2e53d0c1038a3e29e9191d544a996527a4ec48aae1320e4a991d0f240813c1ac7f11e9195b2dc53c8f93917411f4955112a1d4b896f23a1ec9194525a4ac9e9532ca1fd13)
(br 143
(k 8 22 0x27c4a84d0c61c4126609721362984a84f972464429460b95449295a1462b42e44d26426c9105310a254488ad1323c85688c972264ab092aa2172608aa09912a2144887128c3189e95a0e43991301f24e5593322c1026089507222c2c9590452645585509f2b4348c215115a174c38872cc2ccc115727c4c8d60e72ac8e85693e3a8282389261ac5698e46c1c49984586d2365c821c530e21a47910613e9185c95f28a5049ea260e24886ac7926c2b4a30910e25984cc9c8e21243493d26a4a84a8fe1262424c9132461c45ad4f18920cc729c27238855aa22547389b22649c5689f0ab2e4b5)
(k 8 25 0x2324888b27212a244458710fe26447a665ad4f1ce2be8b857d175bc4cd3508b0de484b585b1662ad2714f24e4d8afb1612d07949d3310e5bc2e5173162ccb587b11946c531ad14948c298bc93229e478b309f4f44389187146cb5857d5758cc5870d65232474b195710e1ecc094111ebf893aa639c2b51731e5bd5107b0990f64f88f4ac23ca307520c49c15a4f533047abeab925272474d79772dc9091b24663c9587b0e258ca996f44c06549c8b8ab0ea63c7396e55c4cc8f0ce28c9588356c2a217c3f9630532ae60895a5a0b64786092b1322e48c8a718e1bc4d8ad19367c2ba2e18eb7a6639c93))))
(br 142
(k 8 29 0x3880ce46ca888f13aab85bb2e6789f14e14e598679824f42dcbb0be31c8915916429c3895a04faf233ca29510e21a5331763047909f1824d87f09f494214608750d28f82825b8a32242d4999672a64ad1b2a251c33c7727a2ec55d1f24a9a80aa608ad6242057924c17624c5391245c5a8a302b18292838889544249590ea24a4082ac9d19e31c5a9171763b84cc892f622ca886532e5ccacaca2c24ac9e8cf0f62ec478b72e63f8449362b569092aa2214bc9751161ec4b93d14627a23e4595a13e2546f13333c558c705199e5a82d4a507f204bb05da7644cb714723e544a72369c89a95517629c428544c126e29ca50ea4f519)
(br 154
(k 8 28 0x772dc2d99e184b783b8ea4c449c6791258c4b53727aab9190ab8b91324ecb98772826785c89f4cc4cd6716f08533d471ce16527a6799f2a2504919474dd1b0918cba66ab9312325055f09c85a8d22e25445a9591d4b795b2eaab9532624dc9e963232a784c86786346d2b13b09bade19e2992d28e4ad1b2be39c34a2e2de29428cb727a53c34a1e09f29cb306313227c4d88d8b914e624b28ab1ce518b30558aa4e92347c47c678fe10e638232388a347c679333a216c7389f2a60c631d631664984cd1f21e5949b89d2461d48b97609326e45c8f933264a08890512e416e4c8d219e37834824cbb265390510d20a24d84d9061669c84e8fa0e4264630e2ab83888e524184298b64f4c10aba561323b84d2722cc2d85c9260ab99e23c770ae16c3d941126214b48e213653ca394e0e2a498106913229c1649b47c47c34a1e19e47c7f12b2ed25)
(br 140
(k 1 1 0xb9)
(br 115
(k 2 3 0x24e4c91b)
(br 160
(k 8 22 0x14e2669191b21e5449e8ab85a9772425549286f5249692b33c2ae91a3e2362485d8ba125524b693d1124d847ca50c12245ba7206087921e22c3d889294518652da6244888528a9c92626e53c0f2529452661fc9caa226e569252b629e878930ab2728f92b27a9d88d8b711b22456ad614e46c458612f65e4b795b24a4e49590f0ad47d61060aa22dc4d93d226af8b9033d5547c2e84532a16e8d88ba5a48ca2852aca22e1468f9312f21dc5e5652769282dc56a7644c1c93124a184c492313916e52cb189f28ab996a2a2b588f92326c47c1a48fa9e44cb98ad0eeab826c2694a44c8799528a2e415a43d17494ab92616e33c2e47f2144ec3051f32a614b589d2265944dabe16e16e9d92558499)
(k 7 20 0xcf15f06533c4486f1765b80ee4cab22ec9589f0e29d95b10224c8f826a722720cf5944991f2951704d14a3f8236919172fe514af91324e5a4b74cc2ec1e44ca2e5841e52313b624208652d29284a91704d264569824f424a2643d93d48c9b)))))))
(br 116
(br 96
(k 8 22 0x17947c46c47d335942828f8c24ac24d192aa52cb38b709523eab89c91254c2828fa6e12d4cd4709f12d57c5ba7a2ae48c3e86f53459446aa226627a458af0a553c449550c69a8518af03ea462668e91f0695449c96b11946ca50b913b2dc418af15408aa89550a559444899a3a9a88e92a16e2bc4a8de2822ba8e85117e5445c93328a30826652a9a4099e2a24cc9c8890af2a25554129a474638b316e8b847c998bf2744d8512924d4428af08d1a4b5)
(k 8 31 0x14f0ab06f55d330b62bc3e94b0ee44c9d91b2560b74451726e0ea4b547099a225b48502fa224a85d1152945f89aa3e26a2dc990892cc2949687710a4e89319e0e226a22c55d1f3025e49c93719e4cc8d08f11a0ee8f88f93e2d4a506788b94a26a8f91a2d5710aea3ebd80a545467a9a2752b57c1dc6788e09516a9a9321174d559057a2a1268f89599e3185348d26aa782762149d11f24cae94b234478b31564cc638a32aa514234b550445c55d4f26e44cb996e26653d1109d2fc2344984ea6656844456a664d48a92528a48433d3727216a5294e14e0a754429d352561165ec9311b2742756528e13aa589aa2a4e48d2b22dd3d2e411129cb513a4d85390217e8e87f))
(br 96
(br 103
(br 82
(br 142
(k 5 16 0x18415d3903e2722392313a2d40e2918762329b8ad8922fc56c9c906272614a288b1e41069c869134b2895)
(br 154
(k 7 25 0x712a24944182926e0445c5492ca14128e5aca993330a49c8d90f544b282126e24646c8b8b72d6b9819c9347c16c8f97e13e1c4a98614ac06d27ca0aa2aa83889592618c4183ba2e1268f8b7634114458471062345b8bf2145c4c0a9a5c823c4996b1760ee8788308f11f20ca9893256a882d96e4b42e62d83ba468d9725844d93a19418519)
(k 8 29 0x4e409b16e274248e2bc8250d25a4d482924a0d42dc55c9d22e5ca8265c0f235a4acb915e23c45c7713b2ae8fa822fc1c4349361635052513b22e20834ad2a88b491f57c0faa089b0ba0d49c86916e184990a893a57d490b72be2fc4188fa4622e4d9971342762a25c8852b62762688324a48ca489b504afafa276265270af8451162642dd1717e17e93972b286345b825504d092b14157c938a0852124a896909d2646357d08259492ac214148c1e42696e49c28a1c89d2be1c446927534650205651329d92b038a9aa886127226cca97d2924b48f9894642462468d895a2e47caf9270c2634b91361f448c9f05b821aa255cb931a5248f83c93657d410c6a829c849c851575dc4ed2b0772565444ca46172c6846a3e2924d84ec4d23e9c83e8f2bc8c6ac2b882288726e194bc8af09a52495)))
(br 90
(k 6 14 0x2dc4d09f10ab591715e48c2bc269461122e5812921465ac268214442645c88916e26a274428b95043e8712a6aa8444b70992344e84693e654938d22222bc504889023185b9272764445789f10a5b49a8952324e51d)
(br 52
(k 5 16 0x428a09552c624c96931274419752c24e41b4578b70ca9289f29211a5c911)
(br 160
(k 7 25 0x8f87f2624acb094d22e20c9b8711360948e82ae4ea6a26a474af13e07d4d4b294629a5849991b13a4e438a760f213442932468e48579721f4428990d435a1321dd652342487d0a21c49b8590f2204428ca26e132ab89f0fe5fc4d54f29a5e43c85114f514389a914526c4086523a4ac20d6148ca4823e594b90942754f16e5e4579c92c228c4d85c9321643287d23a204a4a4a1721548faaa09a9722bc5197f46c4d91d2b6554a69492c29e911)
(k 8 28 0x3f8bf10608a5b84ea3a13a239490f20b92648e93d16e888632322224744193613e54cb291d11e2244183128c2d84c95e1790f25944c89d15e0ba2092a2e49881d072154a99191342bc71083153254318710f25248c8fa09d1460e53513e0e2578b90fa0842244993d2f255c3e88b26627c5c92a232288514a7a724b4ab96b1164cc46c3e93925a544b288b2e4ae9795c41123b9320275712e4b29311461c4b0a6a2645787d0c25e44da4a15e2682649d2c227c9e8612144cca28f2468888593021f4469310926342648895d2624493d2f22c28c8ca0ba077084b886f1322bc552ca5544ec919893426149a9750ba594aa83107e16c6527a0af14620c4e9324f4a39550da268a2a721644d47104a09a26c7908d1251325c8290ca114b081c8e24f41324ea6a1644f90a04ca8a579350ba1325c8851f44651d2924454d04695e28cc0851a6222c9289913e1065f86d0fa146a994717627481)))))
(br 93
(br 70
(k 8 28 0x528791a9023ea0a2e5c86b49448d5754411f0c65c9133221c4bf96b2caa8975624444510ad21c98814a2a9450c61bcbd9b5222685414e42e56927a2ca8c89989323243c2965288b89da1e23c9326644d510464392468b93922255ca79470fa4ccad1190945189d27aa686512321e44cb70af2761944993d26e4ccb592b26252c9c91913a4489c919112b085448f91716ea29330894449883111f2a244525141584445190268651062e5414b40c4352644ac22495a3e55c478b729643cb092a1125145151911759452c8f15143c295411172dc2cc6f0794944ea3a13a55ca784f0fe2549688f1372bc3e94d2322942249e837aae1123e97223e595250af2dc8884994608f5449686b13a4cc8f94726535)
(k 7 24 0x770da132594952c221c378b307722221c2c8830f60e4264892821bc294650a50fe3e8a8a7a9a84d4932c221c329495342948111115e2949e8530de534a096e0b90fa23c1c9311064f45f85d0ca2543b8472c24b5352922244093a0830670fe4988106a21c1e4451661bc57aa21944788916e254710451351844946d17e4f42982e93a1f437a3a14a504ad1170a5514c29752aa53c3293509194a43c8f93125a1bc9aaca2244793d05144519))
(br 143
(br 63
(k 8 22 0x2151b16d14c9184aa6a1723385c8f612a12a4c98e1c41f84a90e1665f81242d145104a084a9061394444093507e1dc190d221c38888972518409360a24641ec9292a8e8a892b12a24a445790ae1a4c693d11919405649aee12a8e88918e2fc4d8851f423a3484c9122365c8bf1025249d09daa260c4e91911911b2e5652561ec20c990650fa1ed5f034ac22ee9c88145c26c5447d06a2644e4999720d2468bf13319445c8316d48c2e45d09b2bea496515f1364e851a36a08c4848c61172094958bf1065cc9983509d46c095395040956512a1ec65c395c4126a095f0bf114639191655244d1390695c49a9a924e6243e93b2464acb288ba322751d1332be49c8d8af44ca5)
(br 78
(k 6 21 0x2345c82645c87d0f60dc41893154c096109f21e20c4591d12646a6a44c1552311d1c42244ca2e22e408d88930e25284492514a46c9d97910e2645c946126494408a515a5e41f93609a8512e44d8872944485293559549)
(k 8 24 0xad0790b303d926888512349595751413e5ca6a28a1a8652aa27a2b45f89f13615a2890a135234af8b91c4144144224ab925234276d2a6a0a24d89d8d688849917151234b4a3a0c2234712540892be46a2e1390f24f4b59269d8650514d4a49555044945c95713e46c518350ca3482691715e0e4348c717e1bc4d9351162723d9552d444c23495126112518851162fc3c8449365244f88121c1e44d54915a13455cb90c71362828b93517227c45ca31069c8928f65283488b88b92524c8d13611a4383c95a2c246d275941542684745148d444184a511d0e2b087d0ad21c4ed2b24c2b54f0ca46c32a4696a11a2d5352468c85044d9190aa08a57c8b8532e223a3e88e89a232b294a20c9309314a5186f0d20e25a87e0831110d24388b13e2bc518932242347d0420dc4dd1305a912235270b52143c82684492a234cb87924a4d8a094a48c99)))
(br 86
(k 5 19 0x22293a664948998715e2fca594f26e51c52847a2e46c8787b2461274cd1d)
(k 8 32 0x8508516a4695708c96f24c13a9a91b10a53c8c9232760a25b82987313e22c494c72342dc6f0c65c85f0ca16408d2e44796e18cd687918e4c8499360b92621a4a2a2e48c3c9392322566385f1345044d8fa04ea962be3f9132464dcb285b2948d8c216145c5b49e91b2829d9372264ac96846aae4644d83f2aa1941bc4c96e4944384989927c4ad4f2925981329d91a5a82dc9d1362ca274b32044d45c8b71355949b89a8a549cbf0b305a5351a44c44d2b613223c2949f13b2fc3f97226c1dc590994ac23c9309aaca11c469314b45348108f13e24c4387f0dea489a85ca46a093a4dc898d699817cab89f09389d24d3b17e998590532dcb28a316a8e8ab87f13e8889a85a8aa9372643888305553b4cd1d09a23a8993a1669c881292166889122bc11e25688859a2e17c5a93729e2fc5ba662044c8498fe266a391321e46c9187b16913e1669c98f0be2fc878af0fe1243da3a19495)))))
(br 90
(br 136
(br 103
(k 8 27 0x5ba66555890c21f4ac9790691a946ccc8832f248cb494514f564a4aa20fa46c7b15927c4d49c91b15445c5387b24655cb91732468e8419352664c8b593b06948cbc97713ecb8b58918a8a9e8d97719760ca288bacebd82251b2ae2e53d07126a1f4408850c653c4195915e514c78a329aad855d5126a92812e9d93532a38853102534ac92327a4e42ecb94ac06e2ae95aa24d55f04c8aaa72524918b9976388633061355ac7b1332044cc8515e0891591a48e8e22649e94528d1f047d3329a564710f613e5188bb122729584fa463121ec4b8a720c4ed1d4640ea4749a8616240ea31899a3a4486b06f2045447b1331546248e92b46c2acb91320aa4f899a4613527)
(br 95
(k 5 16 0x4184ca6a4945988115e2451f15a26c7389f24e44c5b953)
(br 91
(k 5 18 0x54417c8989114648cab83f13621c5d94e133176a895b0c61cc8993b1bc1ec9f11322cb7899a361ce4c8af)
(br 79
(k 4 14 0x27a4d44693305b2b495972244598430c221c40885)
(br 77
(k 3 4 0x918a8a66554a7)
(br 87
(k 4 11 0x3a91309ea264e48d9350892cc5191d47c40863)
(k 8 31 0x4585cc8e95626a49c8c90618c29d230872464f4a495912289a3e58c122b588b02285f2468d89588919c4183f08991a568898830da2149394d11a3d94e1564a80e44684694e8f89112a15c2f96609926a8f91b08945c3a99b24e54ca32e40c744c9187b0ee1cc8d05e0c72345f1064ec1f86316625c438991ac4089c8ac8b9068c4f29e4cd1f2b609e3b96125609947c6f12344c4cd2523413c5729a27a254538a34745042f053a3e21c4311f0fc21ca08be08d66c8e94d2924ad192a6a881ac2aa3e25ca48b91325144895312b1ed3509c88f88d4ecad83f2ee1ec8c95730627668d2329253551119514a991363c03127a5042353b5444a8912461ed1f31254d7f12500f4ac99ac611a73848c95a9e5ac9d86711f56c5593310e2547389128a09dad65dca787b12244d1f1235ecb191a1469aa2e26a15104e18c830de1ed1f06f4ac55c8fa262e62f9335bcbb)))))))
(br 141
(br 103
(k 8 27 0xb70ab0b99565b55712a45c259550862fc4389f06b2dc770b62662dc8b07d28c2e4aa8e6246318544aca7618d8f0b71532645b47112a2823495913e4e44d48d22a4f43e89581c53b2ac4a86917e5c84a90216ec790a2b22647b0ab2aa26a2685387d28c2383d8aa45c8e8aa8d223a1d4b731e2042345194a1464d45c88b12e3185c8631372244ca4657828d3b13b68c9598b2b253d270544994ec4ec449461dc99a320892943364dc99959294318bf12a5b89d86626aa68b91350e23d89a93e1534d5271534654909994a1f4264b92e21a44094f2b265c1c47b0a525653c28c7d0a74cc8d133154112b58c626a9399328e66d1f)
(k 7 24 0x5b87115a16f2c65ac599334d49d97331e39c9382bcb92342344d5731ce4ac9f454234578e714648ca709f5fc294524a753c8785045589f4d4a79132665dc28c1a82f0de1cc898b315e4cc9d11a2b51f013aaba6a5643d8a313e4e44286324e54cb913551c989191ce48ca691726409d47c5787b22a9a89aa9a16eac84288e2269393d1ce5f8878bf10a234539131ce2648105f91229d1d))
(br 146
(k 7 18 0x19e2a25c85048d1765ec3d8a88ad45c9905791f2649d0518b71c4a71631723485ba9214e4d8bc8752a293855c2cc91a3e0ea99867a564c85b11f28c2e485033cb914aa893927652caf0990af2e4690b960410e5d8cf16e0e49989517e26c308855241d422c8513e2dc8f86513326ca74d42a25045297226d150524b72da2ec56a824ac48c993525e49c8bf24e2829d90213933cbe87513a19ecb9a925631c9d8ad17e2ed1d)
(br 156
(k 8 31 0xb713205b93511a2b53b051a76a78670be2fcbb1ce22ca492713226a1352761eca7a82564558951024643b91d11726a519761325f89b11315a638519161722d94913e1467388994e8f8a094734a204c292723226c898e723a35a6387394e34aa230628cb998913e54c5688129a132349790b621489827644aa225c4f8a726a26c9388b18e2151d16e23e739495d44d49d8e758c15a4d51f2a6534b18631465782687707756452831a9ab3213345c958630f64d5512ae4dd4129a16c29a4590a0c68e85fd3b08528c4a86326629c9b96e13226a294a323257849d35524cf031d5124e43c5f89396e8e8cf1222e53d)
(k 8 24 0xa88bf13213349c4f49a84f49d5641dd330d22552304d5490895042b93314d57c5d89548d150bb2264c85da321764cd1705597627c9994d0d25ac2492722e4651d2dc2ecc7045c45caf2347507e244a489d2e40a6a99150c616113515e28ea485b2765647122a12a2494d55c235190772652317e5ac9399e052a922248e86711649cb717244c31caf16620ca708d1330890ea8a9752a645c539132dc08914a91aae49cb5961116a4853a3258c2be5797222e4c90a0a8a465b9472be49c5789f14e33c348a896d2be26c9aa8217615e678691360ec4185f22e29d1d09a9270ae51c2bd2312a2ec5396e27c679631161841a48122e165150454772dc53a3224e4c92b1725191f)))))
(br 136
(br 86
(k 7 23 0x11623e579171331149593902d94f22e176c7963514ae844b4a28a49aa215e4282f92223e23eb2af61a547c4895311a46c11f1d48b18e5545189125ab28bb075214c788da9a264234b294d0f68b8a8a568c8498bb25427224d1f29a4eca991323648496995246234998e228a4cc2f9671462544f88b0a2554a084cc5b47c4c94917e92814e28d1f0f627c8b18e2fc969231229388f8af0f24945d8ba2a216cb7)
(k 8 28 0x1230ce4c8af08e18709926a9587712629e3d8950b620c2bc3da4626a559732ec4f95f092a6611229c579322664985dae61323f87947c8d0a71192564cc234730a62fcb78932ec29c9f0932bc8f0af0954cc8502ec9915627c494af2a624a918a72ce4b4afaa214c12a5da562fc42a2626a1d51b09994e938468a70a612a4c95b11e45823c8d18e4d44284691618cbd91923611a4f8b30574a9aae5349d9231165049a94f13e2ac4a86f15f2145991a1ac24c7f23257a7a1352644f87f33c11a938852e61cc5989914f55cb709994d26a5ccb19210ba4eca49531562ec7511f2642664cab624c3888f08ca7a45c8989eabe4ec234630e61dc29cc707e0f41488311e2dc4c8b30a72ac3d8bf2e6428892aa14e464a49212364cca098d1122147d24402f1fd1f07f4d4a3))
(br 154
(br 141
(k 8 27 0xe608555c3999708e1bc8c86309d2dd3323e20c264b308b11e3f8958a68fe518458991f422c5183494a27c13a999324ac4487d1d4264678f62e619e8f96717e5585187316627c4e87f256214950530b697e1fcb192b13223c9b94106914c16d230f62cc4193a2ac518a9a1e9282989d1061a4598448a545495a2e19e2ae99a7a11f1d4265332824889285f9325789e899a3e1324287f11611c214832462441bcaf156464a70770de4cc3589514a17c274a71221fc9592d0299661ec5055316e578a893d43c1d49f0c613d504a3a3e28213a9982699e27c4cca728e4c810418ccf4f49d90f25a27d6b13746416c890b993355c2f9152c62668b9670d627cb78ab10643c3f86323c8d)
(k 8 32 0x8b33c24e654770712443f88926e214b58ab08d2a6564a89472ea5ac279370fe4c4489322ae57867a822ae5ad0f08d1412d629a2a14a539190cf2664651708d4e453c2e64e99e13a4287f1164548c8bf26e9696e22e5d89392611a1265da560e6061154b347c0de2bc29c992d62145f97326e5d48c87f22e5b8c71261ec9e8d214125a52c9387b2a61d4b193713a5292b24645c429652625d49e91514e534a3057a2e5242652d2ea22e8793124e48c8f87f1225942d93d0ea28c9b91513a4a87d03480a63a8cf2dc9886728e5041f94b2c620c598ee4e865c9d4ec9b90f22e0992749c95b2a248c27c7547c48c1c8fe23e3d8615232bc2752b0998772749302563b963274a48931569993926e2fc5790f23c6383b95b2ca51c8b895a76524dd96b0772fc5291f2ec10c958a5a8e45c5588b16627c4189323e5383a84e97607e4dc498824ac478af28d25))
(br 82
(k 8 25 0x878478851761fc5989317e22c504a3494544992b248447c47a66123544a3a5625648c48ca88a728e504bd8bf21e264458a329224d2553447ca6a260bb504999652ae5356b0518fe4cc4e8b2ad655c4cc9925a116ac8cf2566144487b29e29d2707d2821465694714e23e4c88f0f654cbb94d13b21446933093a7623ccf46c13a55d2331a0fe16c238ab31e5bcaf95712a4dc278860b44296b13346c46c8b17e11667939091a2a879132dc54c1269da9a23eb293314e575190a707f28c23cb714d43c9695f0ad24c494c714d53c5253908b24e2dccf03b87111aa88a71124ac6389912b57c42a3e1510c29c8a78cf21e2549da4a24ab284d13a264a497646517)
(br 52
(k 5 12 0x4543d84554410a14e9288a93d22c8d2dc368468ea16e4a85ba4e464638a3)
(br 140
(k 5 15 0x23653a4622c8f8b1ad64b48d2ba2ec2b51727228c2e933)
(br 160
(k 8 32 0x928117535515949685d851ca78b34b4ea98331e5344c9b95444f868d2333c2bc9308f21487a4a1252ec98933092aa291b3a2da4957f0b6aca24645525126c088d9132662651f1175cc53ca88a78a610495a760ad19e9188d95e2748f97312514e8a93309a24d570ad5ac4cd5f1514f42bc892341fca30b32e64dca38a71121332349e91546ca495321e55c318af2260af1122649d85d0995cc9e93a2452311b5ac16cad1465b816e2b48d1122a9732661144295f2ae55539)
(k 8 39 0xa38cf093a661ec538bb11708992333e5bc3590f0f618c9b8730b65696d29e1bc55c9d09d33c8f27a49c4ec8b1221254ed1b16651c33c9914e4683b89a0994ec7f08d852cbb0772262ac52d4745cbb88b0fe31c3788aa4a24653aa253c8d11309948c9d0992466785d27a579495340228a667953534208bf2565bc4489da2a4cc8f891a7a5549094905587714e2bcbd9152349094917e928ad2142568a93722611a455231472e64297727a54c998bf13e274aa94957c51854cc2a9a634aa85d27a5453908f8fe4a84689d00e6428912265153322a27c9891a4e4a88274929452aa998ab22a22c218634ec2ca919692a24e49891328e9e8a394e2fc234ad09924a45caf292a68a3112254b7))))))))))))))
(br 136
(br 118
(k 1 0 0x0)
(br 106
(br 143
(br 102
(k 8 25 0x14627e2926089f1fc26c9992a2662cd1922e1ac3394109f29c284710712ac0fe5094131c4f49f96a16a8d89e8ea12628a608c72361d4790a301c8fe509021424889e83f8fa6488c88c94e4e4ad0bc8aa1f48c89f8b25845e54906a2cc518518ce0f2204654af8ab2f644ca1b0aa289fa42146368514908931023e9652ba1888c83aa7e4a49d86d1944cc9d9292ca44cb594149c286408610931f44f4912b4106a1a3615a4651d175236244c495b2a2524368b0a324e53513322e4ec4287513e56c8996523a204ae893282609621491fc2a8ab18e12664864a4e0c93048d0951ac4d820cc128c4fd0f1495041fc46a462b45aa4a0ab50c4945694928a20c0c8550724f49caa21bc519350932c460856a3210e5a8a18792442543586727a1544095d234bb)
(br 100
(k 8 39 0x9b15d27e1dcb986d08a5242a87d1fc0fa568490f64a415e2986f2a42b46713e1063c86d2724985698e04d50f2bcb295f09a17c9387f2520fc3d9390f24986b2e648ca184693e53c8b9330de1b43b88310e308549561564491b07f15e6083f88d91242844c7d10e2344989f0da26c638a92445242344495a20c598929522a2a78448fe0eab985498246ca30c127e0de4989f0c14cc3c8978d65cc4291b12229e5587d18e4a85fc24d491823e9330f2164ad91316645c0aa3e8672a22cc20c7f22426c2447f2545b5270da31c2684a85d2a44f4418b31842551d06d28c569620ad5249e81232862cc2909a3ea922b44193627a468488ca44c928a90e227cb5)
(br 99
(k 8 28 0x568711522544a454853494aa8498ee1524d8549290b657c58a920a6525191062666a4388ad11263cba9420b62665691a0672b44653f15e26c428aa9225149a8554712541c4254ad2a42b445145234928aea522265e416cb112246456a7a126474558910e22bca10ad2be9094e133184298b130431658450abe5bc9a97329e4ecbf96b0ad2768a8b5883554978b6a2629e5ad2545c1341d4ad0da6649c8a4a325e4308b12b21a43387b10619426a49c7b0d61a489861152204a70ee2143888e93e13f2b49105695215a8c8810e227cbc9151224688c95e28a928448ad15e29ca109b304b50b108914e50c2c8ab0ce5e4ac92113e244a48790a72c44d8772b4235750a72bc224c116d4e541)
(br 96
(k 7 21 0x3a84f4b34cc544508ae98f28c578bb12a24c43d350b34cc53d271f40bc0faa796616c2287513d2ec5189a09a8faaaa2e1461f4508c213d1f48c87a1762462d87d4742a410e99a921e48ba821621f456c9b11d574b516d1170faaa91316a36826c3f92a2849391d4940895e43e9194f49a81f55d2849285196a45c8d)
(br 90
(br 93
(k 7 18 0xa90b09120631f54929e1d4acaa21bc13421e5495a44c8711d19c225350a295a46854a4a2c40b35444194e2349a8670aa524949251c42b4910a711a4d5750630872345984fcad2a45884392217929c1348329e1dc3e8b11222a8afa264953d)
(k 8 29 0xa10b327a1128c8af9492fa44ca094e4a47d14958448965149554168450aaa322c4899992ae56ca09612b21129e9522aa4f43e8ca1424f49c8a957405e11218a92194418091522848c9360a721cd289f08a2a420c2d2ba56c29cb31229a82a8538b30aa1d4a08b10a716c154a92f2292ac8bfa8a1528986b4f44d02f9421e826a9e9435245489f332564578b1454285251492325645483d1222247108c82f27a588ba04fca8afe20c5558326a0d4c8a32664329572b6564ae9394746d08314e5849797d22666438859b525e45795d2b64948a91b1225648d05184327e448a4b0e1c4e38730a718423467332564488a914214e4f8a88d607d29c489362922acb30716d405149993b2d64489f525ad29e104ac8a15444689168c28c2cca90b319c4d89f56c4644684f952284388aa14e8983e8a116643c4f80c88d2a448a3614e5148e93f4e4475251192bcad))
(k 8 32 0xee21c598ab0a710e4a4319130e64bc9d8790c253ca0881081524598af0ee14c7127a0ce2f243a321192ba2044a913272244ad24c4184ad192c42a2254488e72522048c8a71f4a304488727e8ca2e07d52424458a521ec5392f28628c8e84aa724653507d112254438710aa0aa4884494e27a578510911e48c8fe15d0ad1e48e92a4f49aa4a09a1025393b16609a3b8870fa2265790f12222a3882ca4a15d07c9e8790ee1f41e4af21e4949523406214650c9491324a438568d65393b28212329c1fca32268b85395e0ba5889d9262ac08a8b8f20fe29c29d170e624429c8724a48c55a660aa2bc4a4a71061b95211a2bc29c550da48cab9490ee44c3e82247d2321d43b87124c2321c4a09523c87b13d2442a4810ce4946f))))))
(br 137
(br 147
(k 5 21 0x2324a4b28ad1295244cdab3325d457d5b149564ab8c3aa61569c91b2564bc96943089554a093f)
(br 148
(k 5 15 0x57ca18cd0c64b49787d12622c998a4a2e145334498b51524f5191211c4524aa8fe25e2ed25)
(br 182
(k 5 26 0x15727a0b732622cd592d282324b59732728b97f35e67c4989f2b250ca48d4a7a47492a6654c9191b)
(br 153
(k 8 24 0x608bb57c5b8aca8616ac196723a1ac3f80c24b45aab29f8c913f2a4b103185b23cbea562862c29f8a90bb5e557143484b4854aba31250c8ca4a0d23125494309f464379a733e5ac23270cd4a7a5a55f29c27aae8c90d894e5757125659cc49692242a49ea824e4624624a19192e69fa920a0962c182294e27c4395b0a75bc465670de69cb58c293d0614649697131a68caeabe2be5049324aa282ed6f152234af97f2425cca085d8a2a7e1a448973142325612725e517)
(k 8 29 0x9285e429d1d4fc3787d15f654459252d65044955d1251a4d484a8890fe1bc598872ba54cafa92176bf84953f2e222cb587f2babd854ade2925049288b0d6978c94f448c8ea722be9585d92514e4e49302d4508a929c929872fe5c4458bca3a5bc3f8539665546392f1629f84f8bb21c54d390b124cb5a321430fe8e92b25e5ac469192828d816e5395f0a111a978b34f48c89eaaa5c44388ca3624c4f525116b28c4a2e15527a176928c94fd210afab2464122539765ac3c8c922e4952d)))))
(br 140
(br 148
(k 8 35 0x2cc26a0b6ac661c9f9512d65654526a5d451a9226a3499a4f4498a712e145524a10ca1592a25d4b295514ea49691d45b5852c41f49397512e20c539125c453ca909322c45caf05099a638164cd176928a295526a43cc69172662ec3c96d2dc3882c43c8931645b8cca2e1c4c88bb1824d52d0a90b14d46245ba8a4b43a8cd12619a3e858889304458da2f23341351b05a6341e89f8fa1749795124e45c1f453ae24ac21e3e9451529a853aaa4cc928bb0da1c4b5)
(br 153
(k 8 29 0x1af13d09191e26c2b49e91250cb2b0666443a9223408f45c5b8672b20ae3c9512c44f84b89b166938919820970e47f33228aa99715b4da80fa37ada6bc4399924627c9788d68c5b46513f2da8d845d6d4d4458711672fe498525354ac544b68871665cc9a9431ce5151d095a9e9685c4bb0fe5ac458ab1362844f9772ce4bc5fd2749408919ca78812d4459431675ac22c5111e0ce6397126a39c11a1f54509b18e56a2e15a43823c534ac4acb325a2b253c4b9651ce4b51b12614545c4fce724e4949e92d2361cea78439175c41169f95a668af8a8a2e4f414d4f0fe11a668359664b44b8872eca7)
(k 8 34 0x24e538d197f2da8e90f17153c468a485994e614bd95311a5b4b197310629e4fd235149689192f21e5fc348410571f460a4a019929c752ceca9871629f94334e4e4a89652f654c5e49c97b2a2afa461069796d0b11525589f9952da102378538fa4e48d9772b2246a996f5249a853ad65c4236a7a7617628cda85b2da8785d89694e524af9661532764fcbb25e9282253f21d3d1231661f4cc98515211a2a49c92f1461f4bb0fe15a494a713925e4fc9189b67c515670929764097f0bb20c5557325a8b8568a914e5248b88f30a5b411e929752da668810b51bc468c725a38849ca724c4fc8b)))
(br 146
(k 8 27 0xb50b896a20c55856a465392f0b545c0e22a4b588f1461fd152bc308590872545081d449d152a44391731c4ac4f9152cc4cca899a19abc845d4f05494eae98d15e2ccab83d0714ac2e8cd2764bd291823424f40a4a90a923c9686f19a20c22ea495a0691c4b50a928c4fc87123040aa23491a2922663e9820b2bc8b68a90de1dcc68b51464bc9e8c119a25d292ec0e26245e4b70952a44b9762cc6687f1362f24fc4a8cd28a6243a91a2566083e92b4a42b5271423c8474b6a56234608cd14229c438ab19f4cc1d57f15a4983e9511525b48e83891a594a094527a16e3283a85d96e28c4b88b2b4668c11692041764a4a919a3c89f8592c6574b48b5126474b693d5e450a1e25e09390f1d4d688713e23c3295a1264692b0756549e856a5a1346a46945443cb30ad21e4bcab97d2da2342286f1263348e8f211e3e8d490f2d449c9527e19a9484a98253cc9)
(br 138
(k 6 15 0x9e87d0a48b52bcad1762a255d5f054a92c783e8761122f845caf16a5843e9350de3885685696a4f89eace13e93838a5e0b54f50f)
(br 149
(br 93
(k 7 21 0xa795b2ae2bc9093f11e27e8e90f25e29eb785745785514ea1af2162b09171394b40f2388979524fc3d8911262a2a08a8ad216d545492424b4ac9395540b25691a0fa2c4ba95d1260f4bc98d19a2daa493f2661552913315b55c39ca90fa2669a9af25e5044a50f4f45445790f22e53c2688712e29c2c48913d2a48e92d0da2346f034aaa4d41f53d04f21e1bcbc87115450c56922234b5)
(k 8 29 0x9f94e2cc379525bc3d86122e53c2c653a8628c224b50da4b44a431c6f2542923194114e3e9790a912657d5b0a72bc1662d52915e1d4549920a74f45a93b0ee584ca94f0b5474949171295741e92d0a4a6a3e8af09992664aa20de2da4cc9f93d4a413e598a93241d94114e14e3a89e8a72d4304af26c1e45999a0ce938538408c74f4308a10fa2cc318c924e1e4ad1491290be59c9784714e1494f5513064ec9c90f22e9a8649662da5092d0972b45240f26683b1f45986f25a29c1bc970da28c0fa1d95e0b18c63253d31e45c8e86d2d427c1d84799a53c9696d2849b13313f4749a92d49c0cd5249993f2b29e9431335b4a792722e27c8e92d30408126c4288924e1ec4f93b11e1d4969172b2474c112e4a8a185531c53c539170a618e45c892762d436952588598a715a45c578870892d48d11d0cd2b45495516a2bc71))
(k 7 25 0x14317626ca094f11a136bd9952e221c53d6d13d2a44fc99a2e26646d510b1a9e5589195a2aeb08a7ab629eaf8588bb55448c5154f27e5b85888515625c3f86d23a2345088b15228c5ba4e16e152589662aa4a4a08af2a61ac3e894a664f4459234bc4cc93)))))))
(br 102
(br 103
(br 140
(k 8 34 0x4d4a296f5342ac2f1f44b83ab6a074236a7a7a1064883a82a1061b4232da29ac289ab4a12d63c4d2c43b8931350a6aea3e91723a1dcbb2660fa3482f8b59064ad790b10671f45b0bb4941d4b692525e5b85142c89b2c4650264451d450d6f11b2869a86507b27a92853d1b27c26458a6647c979721224389291b0e648c998a33121848f97912e26c9789791f2de5d4d699b0aa60c5396d2f2534ab16e1948e8e217224629a4f9326d4bc89c89a2c44953d15d4b4265730ca6248e86086d172244388ab0aa2e897236508a482c445156264114c116e2e46147510ea28913324b4bc9710b214e8e8550e23c83d94d3362442c4a192b4d4a889910f286bb858a3e0f628c9f14349428d2305d1a42869aa5e24a1c4bc9350ea1951d08d9464fc33a7a1351c49f91d4cc1c4488ab06a104c29710d65249a899099134a29252dcb5)
(br 146
(k 8 31 0xee0a323c378770820e24b87b53c3f83ba1e1568b840a4e4ac12e6489903899228cc492916e292124810a7aca4c92a26a358a89065a83b8b72564284c8692464acb692728221cc49290b2154358811261fc5b91d0f65944788514c081254b54f4254324ab0fa474459360b52564a93e0830a24a84c96e6084c8b529c2c6918bb99b4ac27d271434f4625610931dc5749b0712ac2551d14e5085e4812765042a86b0de21426cc487b0fe1cc939330321ac1c87711e214b72c21c44b89489496e5a89f0b224c538ca0a0aa2a788f8ee16ac492d1231fc53d4314f49c6244a882072bc8348ca10a2dd3d1232829589ea1e174b9)
(k 7 21 0x6085196a29c12a5a8a749c114508792c4284651512ec156428932ba5cc3b93d2e42c250a3a2640f63e8a30bb2844f89707512a4c89a8b924e264b513d474538539369584f53504787924e27cb92525444b8bb1321d44aa5614d49ca18655e44f4b509ea6ab28589364745508f93228c5a8a495647450861136388b7)))
(br 93
(br 143
(k 8 28 0x9f89fa865b44fcb68812ae2c45c9494e44a57514613f0715044fd3335a0e2339492ca0ce519430228e256a4a4e4958b1125474475190a34a457475276a8828cae9735445453f25e154309652520b95cc990a32c421cb312250d351511514d454533292af82453543c0b21a5510ab2e4538a11224d494a7a4845743f93527e29c8c92509fa32738b68ad10e254538816ac19c2e875292204abaea10e2391d25e1724d5410992354514303c90e4945084947120449493143264525350ada4a2b4b354450429d19514879211434fc4951310c2349e96524a5e41f8498a21ac234811251549487507d2c44c8a0b1e12a2048723a2b4c1)
(br 137
(k 8 22 0x3a83d95727a1f8b096e15c4f4a482f312bb89107f2553f05c8ea2c25585b13f27a5fd232421c48c9411191412ad2523c5dd9f0b71bc23438951272b789f8b72be1d4b516163c2ad1d08d2e22041fc952425b451163119264d2846b7a11a5a89507b0372acb711916e2543ab1263c24a468b61411569292b2a650cd398d2be1d49c9491c423455ade15628456a3a12a2d451157282a2a5e1751232d4998bba4a16e2ba7e232a286f2b663d4d096a329485052516d4cc23d4927e25e8c899a522be9585255148d17)
(br 149
(k 7 23 0xc288f2eabb94937e6b42d4b113d5b4a099505ca9e9a8a1a3a15f4cd172324941fc27e9995b57ce70e748439d8f13d2824d492a1e27a48ca1a5e0435d4b184ca724842c53f12530443d2f4a44bcb893b10e1fc589170b957c4bcafa7a6b44d52d31e24a9f892a9a16a26a978ea24aa98a789a9622389e92527e8e89a91d5cc2c49f95f39d51)
(br 175
(k 6 21 0xa2aa2919392ae58453d3325a4849a90f09fa465e49092d2d64cd3d0918a72d69f9332424b49a8be28a9d92f13d50ca08998e25944a95b)
(br 171
(k 5 25 0x27ea888f2ba5ecc896d28a234c4959272524c697f31e4bc5887521e5cc53d2948c9a96f)
(br 183
(k 5 22 0x27e4cc9ca3228ca09732760aa418b92a6254b293d25e5ec8e9612b650ca8921)
(br 153
(k 6 30 0x1196e2b44a8910de25c3fa9e3591748c1d97314f1cc53daf2a664c45c154a68d61dcb989fa7a232388919825457f0c65ac498bf8a65dc978b328256ca1935)
(k 8 37 0x62d192825249097f16639c9f93905454928625e2e2a19412e5250ad5a4ac892ada1d450ca9a525cc29ea89492fa564c49530d6244c19172e61322c69796a5b4a29290a20de3aa3211e292a88b715a5048e96d08ca9e45c4094125ea296213f286a894f282b0815150d29464b699512a474a092f63c4fc45c9e9625843894125ebf8a28a2a522e2a195368c50c94b1a11727e31cd19872fe1ad255944fd3924214f22e5ca5a91829ea895925a484a985127258ccf8a1a5e5fc4789922e68cc79730ea91aee09eaba494bb97b0f2634b2aa6584a087143c2c69299129225cc397b2c265cbb9731724bca993d4d427e949732a230eb1af222e25a2c620cb69a129a54d2512f5154f10f4fcc68cb94f5e454456aca504b094327ab5827aa7a3245c5c8ad2ee4bccb8712c214945d512829d825a1bc9da4aa7819d634bcb093f12e20c9e85baa6244538b32e650d5b))))))))
(br 88
(br 143
(k 8 23 0x4645689c9021a4a486f06a0fa3a8b91421023c8910672ea1e4990a32d45d461c44cad94f49c979572862844f8b50632054533228c8506346c2e41c93f1666145a8318ea0831462d4a786b2ea318a709f11c498fa1222c81f13226ca8a6a0fa12642873932232cf833aa21ac3c83386a194a48811423f8a289f91b4d43e95d226194a08aeaa227e50879102468c283e89911929c2c89b4d4a895d15a204368b52262a81fcb313624cc107515a8e83383590a11b234830be9562446f11929c464ad08d11c6389313e26a15a8c8812ba9f85188d07c19c9d95f1fc4fc9b17507d2d4a2935226a889a95f28626a4686d16a574409511362a88c8a31361d4569820ba9461549089f1f45086f4a53d)
(br 140
(k 8 29 0x2d416a29aa7a922ccbc8236ba9d1322564bc9131d55d11365429a8d9134e42d43e8da25e5250f0b51492153b07d14e2ca7a2644ed1714f226544c68932765bc87a8a14e958918b54744fd2d09fa8ad6858c7d13f46cb39532be50cb696b25e16453a6a02ad755349e90f16624ca7a7e03522ea496951429c9fa6a246a99432760fa958a7ada2ba515511754bc9685757526a8d89f89594e48cc797f35a4bc990b6a6a36827e4b46087f0c23a891574368ca08310f26c7d2d42645a94208f45d134a444c1268ba5229cb59ad0aa2a25a8990b5097515850752b4514b90594b42eacc8ca47442a4e34a39c9e97f25a574b686f0465bc1365b461d6717f10d4517f54459d3518227e96a2e24639c9f0a28ae2ac4d92b25a50c429352fe6a4bc8b353c4749aa5e06f4d497a3611703d57d4525e8984c87d2d40b716616c79182a28b549d33)
(k 8 31 0x4d429c4cd4f12e5045a84794f2da73a5616a2e4a19354fc284a193226a558a7a765148e8498b91324cd2f0b90ab29ea8a2e13f4f4a691725a474a29651564cd230a10f64b49a9650d62cc28cb949c29239c4b9692b25b48b8994ac909450ca4749c92d266284a792726c48cb712120c54423d492d619ca9921236194ae93d2de4e49d97f27e2d43d8c125e2644ad4f1232dc4194514f16e9382e9912725aca292312b53c5aa864b52911b14925629cb091b0aa4eca695d2461b43987b1261f44caa219413e9590a4e48e92d1722dc9e95a27a0b54f54943c0c60fa3f8a190a1bc4c899a5e5c92b2da0ca29c428c90b61f45596f2b624c4b8752b429a99a9213d29229d6529a5ecb689932a4aca11230754cca095d2561555105c90a524a28ab45c2e42b495aa29385053d47449d290a12d513)))
(br 83
(br 143
(k 7 27 0x544308911422a27396a0411425b55110a464b92f20e72ac4a8a14f42442845c91a26d650a78b54d42e4ab1d44d4a892512a2845598e18e3c88c92526a4f85c8790d61444da8a1669484989534663ca792b33219c8d9571464e4c294924257cae93d12244c9384daca50ca095a15a49431c711464845c92b12b4d427c872364c85588c96a2b44d52527a1d51d)
(br 153
(k 8 35 0x1322e4498b315626c3c9790a14a490a4a574be9412e617153cb49a32e66b4bb9672ba56490939282b684c8a89725649487f2e650490835a4e2cc49b0e16e458949795345ad5b0b967c49d4923a4b42e53d26a50cb795f0ea2be24e16c2785a9ce54cb7aae1fc9486391e0fe5c8434ac53c59a362de5fc9fa2e0ae1e41aca997927a2cc499734fc2dd870fe27e389ad14f0e25649e91e50cb589e98959c5157713f4b4cf96f091a7e1c55f11627e8b88b8b5a7e9a8509792d650c5998526a8e82388711e5bcb385b12e1bcb68ad2ba8d84c9ce2de13ebf92329e1348b95f252525274641172aeaf9432ba1c4c8869614a88a196a2f2d487d3125a4948a1232312465451195b4515491452542ca57c379721fc5089535e2b41f8512de5048ca7a1195152713d47427d2513d4e513)
(k 8 30 0x2dc16a2dc2dc478468d213e558512e41723da56918931464d4a188b0428a791a22cb916e08c518a112a8d91d2829e8c893f28611c1189b12a28c8e94f2b24e4a0929142ab8958a11e44645b8a12640852569f94f0fa5fc94a7a1fc519662565685b89139c4642647b099285170928a148c24a50c638ad1365249495f48c3aa7ab285c8a356c16a32e20cb792b1265448c87f1991792d6b291e5c87d0c24944a85994211a4e48c96b2de2d49286112a3d85b9191441d4ad2525053d2ce1e44c99f22e63d130e223251527)))
(br 91
(k 1 0 0x0)
(br 90
(k 1 0 0x0)
(br 53
(k 6 21 0x2b0ce23e19c9b0f21cc379261265c8938ab9824f82b4b345c11c55c3391923a54cb311a4294f1161d44b88f94f4a42b49918e23c8d87b)
(br 81
(k 7 21 0x11926a494284312284b90b93249307f21c0ca609252342843f1222321c4469792522ba929322140fa3f9490994643891d1d42e44586492a5584c850892932474ab9210d2ae82919218c428711222ac6103f93d304810c92725249e9451822b65ad272b51f0c158c9691b)
(br 75
(k 4 13 0x49c8c8831335249a832a4a27c3f93d25619c8787b)
(br 76
(k 6 21 0x2d611f1334942a24d53330693956066154b90b94ac49c7394225e8c8199194fc4790f1250c7574690771144947f12b54c31d290f64985c89308a234479432264ac9694d0ea4d4c1)
(k 8 33 0x4948781547112a244429561fc9300e20889b3248c92b0391b4ab87f04a4984989a1722993d0b220d51045926254b28490b21e44290e09989b0e6569510be1fc93286194ac8950714642485926a20c438c21723485c91e114156214c48450ba4991b0c237843cab2342a2999020ad102499420e6214478810c25949a89b11a174a691b24620c378871564f81451f11f22cb284d07e1843e91719212a568631061264388991e204c117f13e27e1f82342b0a68b92b05309307f26c50c9514212621c89881234c118d1744880c4931c413e2847f1224d44a8862e62b42b4811e469c27d510f2aba3e09aa2e499250e633857c4a8609421264382d95a2ad1f06743c2345693344ca1aca46cb30194a1a4a4d4b329223c2987d1164642cc5d1222ad2905088d12a10a378650fe4ac4f9265942848f15a4a49e98e15a60c9e89111a13c3288310e1566494325620424c9f0933046394f2523a87b)))))))))))
(br 90
(br 138
(br 116
(k 6 14 0x23e29a3a88fa7a23eae92b0a745c5f8339620912351b0a72bc0ce4691217e27c4688b2ba2bc538b11f42342e4a90c626c5b8a897e1522191715e56963)
(br 143
(br 141
(k 6 19 0x276146a096513e5acb889da6a29c28d5714314c1c48325e286958a18712fc55c4f57306e19c958711cc50d2713b2cc3065c8b11462b4b091a1355dd33)
(k 8 34 0x7392a1ec50c1ed5d2ca474192aa8aea9212a5c95919c4756907139c2e5350890953243d87d102146a482194e26cac8a197239cad08127d510632144742e4ad49c06d2b4ac9252be614b098327a39c2e8950d25587b36a276b98910c92a43788712f2fc1ec1c4952662145c92733c33c9f07519e4085c95d4d427c6b1271432b4c708705d3249b0712864742e4470fa4f45494e45892827c3b9724948b11239c59856ad20ea648a308917239d510752a431c811624684189286d0ba4cc318b11364d55d0a91365e444a7a15d1c44487b2342a24d8a923a2c4558cf13e494c9063afe2ecda83a89f11a4cda309f56c3243309b18c545990bb494308929020aea4891ab2568548a8841916468639925c85d8aa89f28238966188b294325e45c8e89f0ca664c28bf14e172678188d22141a49512528215a4888567c228b11432be4486b097992146449591624d891ae211a409350a72ccaf))
(br 69
(k 5 16 0x27615a8794d23a26ca484ba4e1cc5253327a5cc44844a3650c9a95f)
(k 8 23 0x127056d5130e5689e89b13b306a18a8952082af92a4a4a48a4869564176b1871136234a69220bf22459b2a03897629c4f8f623459833a1e2a4b912f39c474338a349c1ce2c46711a2a4b38532de27c2f99932649d331271274d4a198f15a60c978e746d2b0a32dc21ea49612ce2e455c9f252514a093313d4bc8d9272f65fca18cf16e918539552924f45583a93656c358b326a43c2b4630ba2c46783885ca6a8d9290892dcaf09515a0ea5c9330de2c24689aa5e15e678b745c0cf0f627cbc9332542554926a5342a53d0bb2e42ccbf0ea10e5685d8a32c42e4568a92345244292f14607b234b92241c4468a32aa2cc4b8471ce5a45f95e2a24da562aa525291f449c5b833ca910626c5ecc917250c4b88d58c48c9f0bb9892ca5050f2ae172979170a91725689594e22eb5895a8630693aa228624ec388516e21c4f8b333243cbf0c912315aa18b91432345b8b32bd25))))
(br 142
(br 103
(k 8 24 0xad8732e624a4192326624a4ac3088d942318aa9275ec1d4491350e43248da7a56448c9989e94627a928552a42545093d3045bc9990f2b247cb08aaa4e5eca09351c428cae94326a0a11c40fa5f88b1a4a906a24a1f8494a914c4bd9908919c3d8b11551234acb9892ac219c299333245541c8752e247cb48a15e4284c107d0ea2253d1252aa2fc8d9831824f57f2b2a882a4a12dc9c827a6d51f2c268d4329a4ec1ec5f26a4e4b289db2208a3043e89f4cc322a1a5e5bc4bd6712e0e228d2b13f49468cbfa1e14e6b4228650e227e54a4e106106518c12c519)
(br 93
(k 8 23 0x55c5e48c9352b64944b88ca1e21e5f8449ce04492a5849e9352b649489a3e1bc671195655111951426a8f91911a2ac2fc690de25c7390f1544f48c97b2264eca990f26a9c88796e0ad95a4f48c935119494acaa20f6a288ca729785196221e2b4a105187d0b6062569130891463883f06f39c1c4a7544509520ce3464ac918aba4a54c4952f1894d45b95912f465510b723ead897a722a273838925232878860f612b5549e93b2d619cbc90f21c2a48d089204c883da4a0e2ac889a7214e235190ab56c4f492a6a0e25082a52523256cb707b2c53f)
(br 176
(k 6 14 0xae9922fc879590c729a27a64962112518468469925644f90f17e26cad0ab29a564ba9190952c4b892549c508458b12a43242866495a1acc69591424948c94d0c23883253d46c2acb7)
(k 8 29 0x9584d56922613f255790fa49cd4a3e27c4b9892b22a55511a0e430442a3212a3088f8c128414325493b465049c8a115e2345557f2325688981ec6347c28a8f885234a99672b20a1205190c15c447ca90a917b44cad26a9e8a6858956538644468a72249e9191022a4508609625184488c854a7a2344d8812c414e2fc9d989322464892b4518589823a88c850c215191622844da7e5bc4a93b0f650429d5725e4d53d21e5b81621bc9515227c468811421843a9712b23051f29a1929e93916e43c53ab604d8870a24d4890921a49386b15243cd48390fa174daaaa1d48c959142184710a8a7e4e4b49a33325c4c894d2b225c4f95d2a659c9a89b14e6242acb724e17f2ba9f9272d618c3392b16615a638c146427e538c91c42c55b4cc0b7465230de4d44d92b2b639c9391f0e22ad25))))
(br 146
(br 103
(k 8 20 0x1454a47b23e4ac939351520ca97895065324389a913515227c959a125231a8b92329a26a8783da4e0714cc27d4d4641ec3b8ab142254d68bb85a0eac689797766c0eede93e35aa29a90a2a88fa1162842e88f93e4cc5488512a5c840a8227e0faa195721e584625511b5464428a185a49c4ccab9272a2c694102ac753423e86f09a634939a92821759d1722dc690ae8da1724c84d0d22a4d4aca13f21e352a89520fa9485497208757435a6a26a146548ba286bc8549924653d)
(br 96
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 147
(k 4 11 0x2b4b912a4d43782b4b92348b94d1023065b897)
(br 87
(k 3 4 0x8b13531c4d929)
(k 8 21 0x2ac28c4d8871560d21ec948c09369f8a12dc5148d0696bc4f4b90ab08d1443d89710621d6148c5847d13f0b74f4a19872ce1bc948c731e8993513f0c727d2b1ce2268b82ac235432e45985690a2544d9291463a4308a10d220443a3e0b92461321a54f0b95e45094910229ea1969226a88ae93516905b0e22acb91ce21ca0949544515172768f89988faa2948919174645145755127a4d4a1ac615d27a534a99460fa568992825142b5631420e25c95214f51415aa886748cb70630b71022f22ac8d12e35a4c9a52d24a5512762845454515150427a235512524ed5707143d2f13529a1d4298b9106174468a11492522869a8a116e5347b14f16e558538879722aca48b712a1845095a13521e46a3210e17e1346707b60421c6914d17c1c52f16e39c20cab2653f13513d43c4f4b91351291c44bc9f8b921e2847507b5942e48d119264234355742a545038af643cd0afa0e2284b71451a14d45d5d4bb))))))
(br 137
(k 1 0 0x0)
(br 154
(br 116
(k 5 14 0x11f19213ea792b2324ecaa92929a2668b85398e49c9f8bf)
(br 140
(k 7 16 0x47c50da30a746ca993b25625e8785347d11f514d4981644735651294cc1d467838a6643c9d91b2a658c5d9c927e684b9043a3e1c4d09852560bb5149790f1625358d23443d4911b0f617233d432a61ac43d6311b2c69d8b1a5e172146678ca236998a1867a3658c5194e11b43c9796e21e53c971332ed3d)
(k 8 25 0xc3a7aa998d19e2aeb188db46322369332b62cc55d4d0448c63249c94609b5249e8550ea27cc10ada7aae8aa95b1942ec1bc5191b17e2cc998c65c84a9320c92548d82369e8c633ca78375244c94d0a32e418d335841f45c94e2662cd2704f83e9468d98d0ca5745392717656c0c434aa22e44c8552a44cc176c699e17694861155224ce8648b907a225851c43244f4b9234554438648952e62e4ae84ab763e8450cf01f4896445ccb90e657c7b094a36ae93b21e17251951266322324519c710e548998835253d1492ba6085482548928c5396614928620c5985313612a5d8fa3885dd5526424420c2a51b0aa5449999268c4f5bb09530416ca72b6264a2962172524634bb05499e524608750c226c35a7a149694b10990e2598ba07b29c4c8c11625a49c88730a112648a32351f)))
(k 6 22 0x2be13f47c4fc6350cba89595d2665249e9291422c55107125251854843a7e9197615a2346b15e22c8d92f136051a7a234b10e24e42bc2bd2948cb70bf49c2c4bf89929a1842c49eab64a42f87132414c598a31364f4a7))))))
(br 86
(br 138
(br 116
(k 5 18 0x15d6b24e4b4ae9672aa47447864a2e2c4639570a72ba4f88b96e0c716eafa7a2cc4ccbf)
(br 91
(k 4 13 0x49c8b22e5044489394e4f48d8b3102184488bb)
(br 77
(k 6 21 0x45c498790958ea5789791625eaf89788b49c9685795f50c4f94123a1465899215e27cb30c724a998811225643e8a7)
(br 100
(k 8 27 0x19d0a304f92625e9993b23a458b325a50c63a4e58c91893a36574146146a191658c6391229250d5f1434ac4bd170632bc3582c92f2ee2bcae92b12f4ec4ed4918e11622543059112a0aa20968be3088f2c415caf8a28afa868f851a5615e28d4113b28a215ab08965c39849a6611243822c932a221c3999717e1e44716223e6387b11e1ac5308b24a9e85352516d24ea28952de57c2a295a7a24aa18c7051af68f8498d62be24d3309722e4484b96217b24a2ca82468978850aa1165f88d18e25c4949791d2f649c3687314625e4f84312e11699926504a9)
(k 8 24 0x1761e48d92d13e5cc9188522e11a638892c624c5185d8fa0572a414c5384b55f3065796f27a0f22bd0f18e2548d1162be99895a4e0eab28bf0bf2664ac9f0930ea558468938b658893a3614e4ac9e9632de11aaf92123653445a862a2126929270ab50cb29331629783a83aa862ba5449e85588915d2ec5451715d5ec575ad28a1891a1b42ba3192a14e5882f08b4841ec4f95112a5aca08b12f61f422dad11a4ac488c749c16c16c930c6484a911b6551f2e425cb3)))))
(br 142
(k 8 30 0x2149da3e0a918224d550c11d49c8812c22344d84d0caae816242b0a2243a8bb4cc0654ccd395331e2bc4ba264bcb592321e1eca88aaa8226c93a8a226464b6aca0bb0ab50d332da49c5790f2aac8847c9d89da82608752322ac4bafe10a2a4998e213e10e27c544ab27e1ac50caf2e28f84d0ea26c8b11f05199223c3a8871362bc5d9262c43d92a12f324559272462bc878bd8a90e21ccd393b24627cb8a3e1745088108f8b23a89b2861e48ca4a0ea0b1152898532ca10ab689f304bf8950e249c465252fc2142421143a90a305331161949595512a494c709395625c9094e18e748b7)
(br 146
(k 8 40 0x2c85b4642260af29ca78538f631c9992f07523c2f8791822143585348c23c7311627c0aa29c592ac45c950ab23e4983c89195e2157b23418e5d85db1a14e48d3d464176468ba07514d4f48c97623c1c96310a22c5195b43cb90bb0f22144588737a5b48f9432840bb4cd192041025d89f2cc24c8f8898932861b48b94e22c4092110e28c23c2ec9313e2465392161c08d2ec4fa463e8538932bc1d40b91f43c16c8796613e6395209347cbd8bb0f61cc4cc9f0ba388a18b297627c4582a9564c8e712e2f659456d0f3222ac7387313e4ac8b89732408b4bc33a6623e5393f0f22d6609430ab28c28d4f1ce43c5992d18e938265432322a45097e09924c9b08515619c3d89922e11cb7)
(k 8 27 0xc70c7226172484911d24e4a4a6627c9387d07d1d253cad87b2aa2844f89527225d3d1462726089b02ca5a1e4299550898b74b4991654f4978aa8fa524878711525d844c8b92b27e49c6087d2e25542ec2f25d95918e304578792768b92b2e249d514b4bf8e90e28c88b91247c25a589132ca3049e8af12e1c4548993242ec5b8c114524e898711725549e8e90bb47c408a950423e5892713617cc897f1224645b92b12a2bc638c12da4f4176a289513e05e938af1828986087d1942721e52d23e4285b9d21c4448c222c1829688c9552e4cf8972565fcb78acaae046a5aaf9552a29f8a095e2cc2b2969412ae4ec9c8e951428c459921824d92129212a388a90c949c8784fcc91168f9260b72be27aa78a2a32554ad89b2361c4c788ca561131d49597696851a4e17244c9395b1264f85144a89b4b48c95e47ca7))))
(br 96
(k 1 0 0x0)
(br 146
(k 7 28 0x22c2ba459721643886b18e1164b8458c909a5243485d0b226c248970e20c4368ea2ec9489d8b70da26ca899f0ba8b85c9d212b1d24682f12e1744d8519922fc269528a81acae9630ab234234a90ba1c44d8b3454d68a1a5a22a9985cada1342a45789b1469e9290b915627c5512e3e91d0c24a8a710228424c99)
(br 137
(k 1 0 0x0)
(br 150
(k 5 14 0xb116626caa8a1a6628c388ab9d222c5b8a72d64bc4ad27)
(br 92
(k 7 21 0x2d873192ae9352662cc4f88909f47c4ac8b90a22eac94511713e3d83e9d212b1f44f9ad3926a4ac9651d2aa82f28f8fa1fc4f93307d5b4749ad2caa484693349c47c3689e87f17e2bd5d2c623ca49162da4cc518e90fab58b7)
(br 140
(k 4 10 0x29a1763e88526629ca88652565b42dc8d)
(br 93
(k 6 23 0x8f87d28a4ccc696d22e23e4695122a286519390b74f428d492764bc8788f08b88112e1e43186f29a50d150ea50446a5615b47c9e90f2864ac478992929a81f55d1ec3691d)
(k 8 29 0x3f85f91e5444684792e2242a4710bf19c11a2fc289510ea5c44386d23a648c245c4980a4b110a4bca30b126c4f4998bf0da56c8faba1494ccab04890a1c4ba9632fe594b691d2a24f44ba8213e47c3595d1262fc339292cc2a48b94129e25c8b01f4c911a5449093f0de504b123a2cc4295e1ec24ea796e27e5389980f6b192a24c4196b14947c5388b9d25348e88d2c43885311628c598a48146958b3254a291f2a231d1726a2fc28a3a8bf534a188d23a11b2fe26ca48de9e89e9561223082a4a29731ce4a45f89ea6631c9390f22e5244b92a23c8b0f61167489595e6484cc9502d92a478e910e1ec5989312e28c4588911a1c47d0c950415e7496e8a82c42a5292665f86d03ea52498a311222c28c5d15e2dc5388d2642dca1)))))))))))))
(br 154
(br 118
(k 1 0 0x0)
(br 83
(k 1 0 0x0)
(br 173
(k 1 0 0x0)
(br 153
(k 1 0 0x0)
(br 163
(k 1 0 0x0)
(br 161
(k 1 0 0x0)
(br 135
(br 138
(k 8 25 0x979590af324d9941152518519aa2945887d29a26e13b2d4a3464282465632142c64f4c3a76214830b515e4641d55719e1fc5f8bb3441065a8c90e21a21dcbb5cc4ac730951622ec931731922ac579191261f51f13b30e2dc5795f17355c8b96331659cb092723e2da958a0926255830a305796f23251a5e5c86493b16a2743f8af12610a8b8b10fa25652895a3e4644a94d17259847d572ce594b99852ea5348b9411061a2b6a4613755ccb9772be49c8b93b24646549)
(br 106
(br 66
(k 5 14 0x4191d24248d1f12650424c8f89d2aa484a0a6e1c48b84e9a255c95895)
(br 143
(k 7 22 0x2d6146b68afb4655c358772562444e85194525655c4651b15657d870de24c2255d282057cb50b54dca30de4fc890d61fc4982656b1225ec959410de57cbb0449466089da9e9888c95e1761925192a1461762a5370d62bc4e9a2126152418c91c45ac3f8bb2f666d251251560928deab8a32ec1c4a913109d494b50bb146418b148c2a430e9d9552b22ecb531226e4acd10af25446d1913b5849c83f88353c46d41077494b3)
(k 8 22 0x5d8358918aa8ee5daae2240e291a760bb4ec570be13b65cb393d24a4189889295e225810995cc4ecae9255b42ec46c8ba76b784f53b24a54c7f0b297649892a4215e8c8b10909190b69d893282254b592522e2644f5572629b82bc9d97613155c6253b13153c3e94d132325972de22e3f8c694d0fa1c89335e5044953768c1469d892aae2ae4ed3d13b24d2b012e5197665c0d24396622d3b09d4943d854992132324929652e622c609261a24f4b9945106554c189ea765a84995632e224b7137276c083b855c77574d891715153cb593732209d264558c11275b4958cd24c4ec55db54f453d4d0b71762cc9f93716a2a4c496b494c2a62322494348fe27a2d4554932c4304588b31a22dc8b89b96a534a788d8ee8c848d2b2c61fc2daa796349418d8b32e2cc5183e92524c265190c392622c5a96311e28c5ba6e14f4f4b12bd29)))
(br 102
(k 8 24 0x6083b94a2d42c891172172648711312a62dc4c457282584979122524e47f05b9724ec8d094a4a2cc268911122e49887124c3045184da4a5348d8b516e4c85590a4844951d13b1252ec97a321395cca99632ca0fcae84d12e2ac92892a5e26c5cd3d16a2dc8d89897324a2dc495651dc474909731122acb290a0a55248c8b54ac149495532362dc4647b4a4cf0b51294f490824d2910a8c92f27210a6789eaca58846da316662ccd9772f616a33c3e88d9624192304c99e9292718b2d65d4ab8cf336585370fe4ac1054f2be2364dca792b0fe5ac438cf15448ca78b34fc23665c9e9570be0acaf9450fe53ca3246b985a9362ae5d85d883136246a79a328233cbd8b32362569d84186924ab5838925236c1982282262b592524d1f)
(br 88
(k 6 15 0x6094d52446446d1f0a34a53711f26423a5f90a23e264a992a1872ba2444ca522552b14948cb51262524651709d504908b9)
(br 90
(br 66
(k 5 16 0x29446c8d12e624b98691325bc4dc8f94129654c229890e2464a28a98c256459a3a1723a94d)
(br 143
(k 7 16 0x4ec94a362fc4d99b09912b2c260966236a084da460a348c66d3134e3363592726e15628d834942da504bb95f09d49446d1935a518bf136b583688d0a32e4be8d1192644a094924a9c89d8b30894e44ea3a1824a4678a51222a44d86097e2cc318679321f41dd2513a41853d232765acbb)
(k 8 30 0x23606b166504b28d1082929822542c8bb2742495925e2444683a8bb2e4548929272522e4b79922649c894813a91a5254cb996f28a4e47711a5b8988af4dc4c49588d4ec0c90d26083b96e1a23889e9762562ba52584b592f27244851a3a1763049e92f2ee0f624a5d93d524ac939152129524b70ab93a294b59611724bc892ba2a65dd3b28213ab285993b2344bc92a6e13a1a45c8631664e46088d26e57844869042604b297326e3449d8490e24e4b096f09d4c4c91313224944693213b2ed1d5441ec4c9830e620cb382755127a60cb3a625cc8e84c8688e2244b988907b077265291312dc4a85c8632343165cc2297d2a6a8b060c68e84a8891a24e5652bc4dccb95325220c9594d2729d8abade678578a48af29a65c9e89115225cc68a311b0f69482bd5331665cbd9672be4dcb5925296574c68a368cc186333c348731762cd19)))
(k 8 33 0x15258c9794b146534a995111a23c15e32aca23e2da19eb1953146ab94f304504a9965065252534a899119753cb1992ce8a99632fc30423cc915618c304a30cf2fc469a2033a468f9671fc47cb30cf29a5b81ad572ec1a28f8b30fa534a883ea52c0813a6499e1f45d815e47ccf17e20c3496b26228c9e8bb2e21d4294a90b22cd2511b22cb993b054a3e4e4929a22a28b9821254f49b91e0b493a9288b2a64dcb995d22e3444a8cf1ec2ae4e96e06b236605250ca514a59892aa2dc3896f272306b593b2e65648b90a8e81dc3493a3244788527a24c5051f27244854c9c92310a5dd574ac0fa2ca929828c8b59372a2166ab91b25e4aca594d2c62c6679532e40fa153674c1274268d12ee4bcd682752907b47c6791735a4bcb3977634be88d90a2aea0894aca25549))))))
(k 1 0 0x0))))))))
(br 118
(k 1 0 0x0)
(br 161
(k 6 31 0x9d47c344b794e2b458856a5a4c48c88f9121aa4bd1d11f57c354a392929a57c558b12ce29aa4863aba49447c7712e2525992d08912f1dc8f9922dc2dc7f4551311e1629f93d2663345d8cf29e4ec9591b)
(br 135
(br 106
(br 143
(br 142
(k 7 22 0x2622a24f4ad94517b4dcba9a2152949970a95b45ed6b1714e45c4649a717b63c3492330a1e4519372525aca29394944f47d17b17328220d512da19d3b07f0c91525994526e55cba830976284588cd5742a42a48710a284b50613562cc2cd7f22660c2a53d0c69f89b868ab61c456d8530e5ac4a8b5a4a1ac2ccad49c0e220cb516b2a45086f0fe24d19)
(br 146
(k 6 22 0x9d1bcbb8a32521323f91b12344c5dcc4b4e246cd93710e56c2758f306176b888d98f2e2274b30a95ac5151513d24c90927)
(k 8 23 0x1668c8a9090afe689154ec454b8921121514a3175624344455612b2ae8388d11ec27468a361622bc5dad6028d75464648830ce9d91b2d61e47d2ae0fe4ed391261664844f55f0f21c4344a9272242a2a822823446f09eac24e4b893f23649c20d190a948419cb312a232d196b226558344b32ea4ac4a96b0835c49395d15e16d464a587f31e514a095d28c9c8935541065ad3b1a25c49088d24e4e4af95912a1bca29412b6a7846451aaa4845487b23655c9396b07d5c44649099a276a083f93a2342a446aba4c85555d13a53c259950d127e20c5099718246d3d0ee0ba2a4588bb106518689562365acc916a0a34f43e8af1264dca294b1a28c82cd5d13a2842ba3f8fa2ea9584a8f22624999115d6148c93f246a884c9412b24dcad95729e1e48d8c116a2ac9593f28a668ba96b1a22546693149d29)))
(br 138
(k 8 24 0x276262262689812ca2ae92837a6e5d83ba4e22cac892860c55916294a592530a4ac930a345c1dcd112214615a9295264822c549268982cd3b1fc152ae87f2c24c48b82d9a2b981769d8a925e584899a22ae92868abe56416668a5214a3e92322e3485d96b25e8c8294d12144f44f428d3129a276948ee24e689611514dc49d131294944595f0b313d1a51908921446442877226b989893b10a57492aca0a3214a92d449c4ed192c4244899290891a49287915246428c8b1195c422d2118d45c504852dc1525d8c90a90e24683f88d2440ee68a7a1f41fc689132940e2a88a91232ec218b32b48c88c95b1592cc1c46b1225b4519132d448c47834a26464519712dc4f4b108ca4a1524942e92b232568b10de2565987d24caf)
(br 66
(k 4 14 0x504224c293925e2a4b50fe22c918932da254958d1)
(br 148
(k 8 27 0xde4dc12a2644e96d2be24c1665b8eeae8a91515cc2253f13f164c29650a94ac24d454c42dd4d09526e9e83889889555d131511f44c52707f0e25b45458d0fa0e29596528a164af8aba7a49c37913344574b287d05a10c668ab0ee2a65ba4a06d2965d4c291d5e4689371522c49f868987236674c68cd0f64ac6929e45c47449ad65142cd4d0b6495190890a913a5a829a4e9461bca99230e22b68992512a5b82a42f34445c4191d29a494528970fa2642a4219a22d4b313133426e5b8831564ac4b96223a22e554438792e64e83d19a2944c8b10fa22c4b85b87b4947f16d16613b4f4aa96510c4c94f15227a3f858ad6534928d14644948c899242574932844943e83e94b272918a30c611e2755d0a32268e84aabe5141f4898911fc2745b99714622cb2a9a4641f43d8b72329e89e84ca32588534b71622cc8c92b26e5082a437a4a1168c9392824982189197628c8985aa5624a499194c4af)
(br 139
(k 6 24 0x28c41b464fcd988d29a5049c95f25e5d91b2964ac20c5985f1834749b94d4644ed210af64c4657324a15e495230e658c474a1)
(br 145
(k 6 24 0xee5b87d0e61ec518971062341ac4c42d55709906f2a43e98932e1a42bc8d4949e84ca76a8857afe0ec4ec8312b5cc4c5132be5d85d8fe0fe5092713b12b495390d148444cb1)
(br 80
(k 5 13 0x5bc988d11594ec2494f13b4842dc4694f152449394f4334930b515e8c899)
(k 8 25 0xb529e0830b74749d93a2542bca911625eae8a09262829587d29e0589529da420a2928ac8af27624c5488d1a49c81f53b3064743d9134653d11963c0fa8eb020bda622dcb895f2761e44c8894bc909452721994ec49a32b284ed1d0e25ac4c94529a1f49c91924a3f8578a08a927e989510af3449b82ccb985915128d310f25649c94d2e25144753d15e54d3b0fa29610c344690b21843e8b126e16c5796113b4bc4ec5194d2a64bd6b2261bd19037a62498126b68831122549b8b52e26642795d28a9d9572821a4ad93227aa789d93d0aa94d4649e92f16252c379415452b0ada5e4f45a94f0cc9691665e4358990f625c3f96b26e53caf16e1dd812726248ca4a044d252764e4398835ed2f0d22c24643795d2d62ccb99a34c4c494f2da2e6a8859a6e23252c9d8afab65b49328a1fd6512f16e494ba87d0d1624af919484bb))))))))
(br 102
(br 103
(k 8 20 0x2e45351912648497892a5206494624d7509d2e4919870f2938519210a49468c8f614646c29a8c93f13a1544683724648437a7a5888caf611f28c8cabe23e4fcbd8932368e87f1412a62c49b1192be5144652f30e4749e9761172569387d14a16d59446c8f949584958774944c58909b21c47c5097323a4c52907d1429e8b91622ec4c44aabe1174c4a0af609da9a60c97a2e20c9e98524a8c98210a2323b89492a0ee9d99330611226cb9929232518b797216c2e5230774c4b7)
(k 8 30 0x2620774bc27e44c469713245c8a13025b53d4942769388d2542dd1700b53d0e21fc1f86310e60cc79810ba62434a4a45c932be23a2ec75064a7a44856d1d4e41dcb513d5544ec8b94a236474529254844949915b24a47545092a3a8c8ba88d88d15657cab96522626c214b72d44994112f484b595d13248c8b92b2c4232588a2a2658c57d392da2745985b49514a142a687507d2c4c105aa9a5d8b9a3a14d3045b09ea323488ca7615f4e4a48fe1261423051916655c5aa4a11253460a360511452d43c8b31566243293b14a474771625ac475190b64e43f92513b2924e89b065534b74a41a7132918b11564d8a30ea28294983060a7aaf88ea4e23ab589ca764844e51912946d1f))
(br 138
(br 143
(k 2 2 0x5ed41)
(br 146
(k 8 20 0x16a2462ca12326d2f2141d498ab66485fa321a2c086797214555d831232ec5984da521fc4ac345292f64f42a54d2d62e48c927524574534b9048c712d45693128a4f4b595b24ea487f1665b80d2294b5192152bb893a82a488d45c48ca6863cc91528b869098992b284e8cf5040de54a261369487d1292541fcb314d2fc11a9194912a5c81c452aa22345c96a0fe1369496e29a4a4a293d1668c856976578a08b292b27a2b455c8b86f27aa696d17752427529324324b317646493)
(k 8 34 0x44c11a918958c92f61744089d16a184459452be49c91ada61453561117504b28b124229a8e8a6aaa22e294a0a9226e574b9a7a15d53448d412de58cad89326e2c4c3a262265256b2b44749b91216a8c89192a12a948d105a9465ac2325c89b1762fc3465195a4f418d7b4dc4f4950cf1762c52b16308d2e48f1191cc2dc5684497256c378730f22744a91764c5449b8afa7a6485c93d0b5464830548959365184da7a64c9391913d1d45d8b18ee474d106795e2552304696a344528549621165b824d8f2ae2545291d1a25955d0ad16a9586899216e9484aae289a5e2a22822be0ea388952ca1dca31636cc26d59326126938730c91ec41893a260e249d290c94748c844c4d9265488c9762fc234568a90c620c898bb2324785045791a5c85a80ba9496a5855d0a3474ba8ad1521cc2d9212dd2f2e652531)))
(br 142
(br 90
(br 103
(k 7 21 0x5091b053246929970b718c2a55127660c1c4608a914218cb791725e4fcc196726e56c3da6218241891a4e1828f822ca11562944b98329620c31a320d98a54e51909daba3897d15d2a256d2f04388e928b3b9e0f63042b15155c4949708d46c54463038912234c99232a61128c8952e24f49296e0ea24a349192a4284608af24646cab95b13a2a43f13712525d2709ea364284f56d18233aa892747ca3)
(k 8 24 0x4dc4c44dcb74a455d130891ac285250a3324c185719747c495270894ec0754a49196e57844d2918c47c8d15216e8c8a89131922dc8ca7216f0e629529306324688630fa28454a3616e44c2dca30b72844a8c915146cb10608b72a63065185ba6e1a49391f4a48c8a91c414247c8b8872744949b3120e29c88d2322a4ad0ad24a4e41f89c8aa2844a49c8409422a652cbd92334e5c48922e1469d96e2769b8a692532e4a48997316e5149c8284a316e2ac438864dd190408ad1ed3f04396e548548519255444ea3e5d826e5b9272c485))
(br 91
(k 5 19 0xb49420f24a4771662bd252322c4449821522553d3022b49d9792e61624944296d0e646456a2e22eae88b)
(br 86
(k 7 30 0xa9092939544ad85d092184289a21a23888f8a64bcbb08d2ac5457908d18218455a7a26ca68174d1274494688b20bb146194429523e84d85789ca7626d1f2364bc23da713d2ac47cd11650851f54d3241cc4944e94644c4b87915645823e54a4a1cc9c97e0a32a4428ab0592bc5f95d24226cbc8ea11f0866893b10a22c5fa3224a47d2708f9821449786317646c439190ea4483e913232588494931624dd17)
(k 8 23 0x47cd11365542a4b30fa1d4898bf1764640a88fada89bb3e1764083e97e0c29391b4942bd192e60cf2b64992710246d170711764a53b1391762fcb0a8211647c4d86795e44cd117313634447c830419a25f8929762056530446c8908c8a345cb105d83b92648c8983c9292da4ec8ca3e0a645889b1246cc11025745589716622458942272284649192145946489502e2fc6888316244c8f05f85f9734f4c904a946129284bda4a09b2842d95227a4293b0832fc2fd41129294c10c144c59421448c67936235252aa1d4528a112a1c45f95e10a2a489956095304528850951a29296615223cae8791461a44996129a5043282a49e9826f4c486b2f21e4b6a4a2bc55d7314a5d8a08544a92b652cb09552820513045daf66245052726e152328a317b1e43048d0ab9522843d8796d44fc7149433c495510e260cba8672f22e29498924e1943d97d1921e4d12ba8f8a095d2c49d))))
(br 73
(k 6 19 0x5c97660c9c9652fa2144e52727a22e5945097127a548951662041f52931215a1f4329a5136254938732f60fa9e9920c14a4ab85d11a2144092727ab684da3e0ad59519)
(br 90
(k 8 22 0x1dc15e38a9a0ee4a8a6942104da99b2dc3e82945f8a696e948510bf264209412f2a88390608b73264f44ba523489e9925ec4a4a097d13212926d6d47c5c89ea4e2346245b84e8ba96e9482046d0fa8c85ba8216e9e8529522342651f0b74fc5348b94923e569762145342043493a1b42e9ad3422a22bc2e96d624be9711530af48c518951a2134348a9234428a88952dc48d3d0c910a63cb592b13260d270b712a2fd650af4640843d9650a3464a106915e17e0e63b93d2a6294b713d5144184bd8b46446cb5b260a3284a94a448c5854147ccf)
(k 8 27 0x226165544b692f1dc578578a08652da2bc9c88d15715e3e91924e6099e1162ca46869242624408972841dcb30679493125eca78750f228455a4613a3f88997e234be9271668f8518b311e2844a5512a65ecab96d0f623491aba0ab48c8f9722b4a50c14f428212f15e56899234aeaa25245486922e182508b488b9522da6898959430447ca95c42843ea520810fa608fe29211a5096e0a545c979790d25c46893d464bb0cf04e8b948d4122e5348c97927a428a89292da2da2745687b356574c187123626447c1f5511fc5c84d8cf2ac2bc9711e9182bca5234ad85689b1525341452928c25d270e62528980a32bc93b1e67a2e2cc1f491a7a6486789b16e5ec3f8c924e0c92524dc5994a49c68a3e192348469420fe5c88527a27495)))))))
(br 167
(k 1 0 0x0)
(br 158
(k 6 26 0xc90ea6889315e58c28cb114e4ccb68b328226c1612d4a6a362a4b72be0c92664bd1b47c2d52511b1522e2224b12344bd2b17644c8c8b915a35515)
(br 153
(k 6 21 0x9589f23616a9287f1664dc8f97f23208f2a45691324e25c5a9412be224bf08f2ac538bb19e31c5c8d51362dd15)
(br 103
(k 1 0 0x0)
(br 93
(k 1 1 0x11f)
(br 137
(k 7 22 0xb5049cb547c51ca7494af93124231ca291915a2c43245788f23e56c31c5995a9686a952252252638fe23e608b916e25247c890ad0752349295529a54c9b897156354b28a715331c5ba3a0a935448d2725e14e5691d2be25e2c4b90af29414a979492524589296647c28e46927324256a388d1474bc5454d24a4a48c8b72d515)
(br 149
(k 5 15 0x11724c979572c62c4b991f2461fc4e87d16a16a8d8a7)
(k 8 27 0xf29284dd5713e292928752329187f06f5342dc9bac623c26e519230b12bc3985329a1d44787f46c548325270fe2bc8b0fa12548c9b94e11b26e1bc3988528248caf96a1925794d24a1fcd10a88b124e5b43587f08d2a4c909395a2c43886330651cba91b64c3d8a713a584558730c92365a92147c0fe6890624a23ca08b516e2b42986323e5f8538b72cc46c2b45794615e918a887f0d65acbdb3e1a2bf88dada49c2c4830de15a8f95f064857c8919c5888b0f618ca306314c2bd292b220c324a90c949c5ed2501f0c64944788364c4e86b4bc224ab11f162398b30b529cb0a2e1170ad2bca697b1272cc4f99215aa39190fe0a35444592723a1fc489410f22c4a298713a5d4ac94714e2ac4f8b347c2b47b11f24ec196124c16f2622b44f8b546c9b95711a29ca307f2fc1925188d2628f89314948ca595b28a51ca089b936236b095f16646573)))))))))))))))))
(br 134
(br 104
(br 94
(br 115
(k 7 21 0x8fa3a1062164c84194e44c29d1f1351e447d5915628651853a3a8d97913522e848a18284a317e2cd1f1064dc538538830d61d49d95726e2fca392747414e518de132899630be09746caf10b24e9888fa429c817c5f8a742d4f0a38f6244a18672f221c9e88316626cad85f29e47d2b)
(br 111
(br 178
(k 7 25 0xbb5144dc93a2e2f245cb393324e53ca186b3122fc858a151c1a441242654aa8a09892f2484ca8aa151264ad3022aa4549101a4835a4b095b29e9a8515472ce2449695b2aa1768b92106a2cc5f9135641235148ba8e2ec489212aa44cbc94d2663a8e9)
(k 8 32 0xbb13a1c4b69812c22d451c851355c4408ad12e57c508910a7534469ad2824e52b19e24e9992d2b25e4909131770b199e9b9430c2a864dd470990a64e84395a14516aa889714222c938850921a4771471e4265131221322eca189145428eb4a56132a9853a663a523024cb34cc5048314115b4dc919762663f85d8d615161c7b0aaaa24d52b1452b289867a8e1324dc95a2a0fe34a2e10a654b094f2ea6249091722648c1283508a194a0848a2a2d4a69811154c4208a08d22729a8274990831a4aa9815a50b0bb28e554a794b09254ca190b2664e44d5272424542852b0bb0f625c2d5471162849991521612448a460b4a8e5390b2264cc690a72ac49cbc97e3a475))
(br 116
(k 7 30 0xaa09d2421c41c53508a2844d4a503d936504b50a0935154518692662148d29d1f2da11a2ed0f04291d05523e9a8831024240c82d08e12cad86b1371a4a714a2fc20c6325624c3e847ca728e56c958831c46085394508314e9a94609750ca121e23e48455c474a72343792b21e2fc5088312e4d825c772ec51c4190f1fccf047ca309c98951cb50fe47425a4255f0f24753307f1664dc1fc4d86644cac8a50ae1ec8e92e2a23794e43d17)
(br 96
(k 7 29 0x558fe42ca188707d4dc878650ee12343c23a48ca526e4acbf87b0ce50c4286127a194830a12d41a4a185f29a4b4bc8229322821a49a9374acaa91d2361069c841a7a0a4508490b22fe2351f28c26a4d95e2722d47133c568499660fe33c428ad15615479055caf0e229489a3e53c938a115a20c6b043a3e33c8988315645c50ca311d284b493d2125d84d8a089b09a5e49e95f286534a8a564dc3b8a124e1c48d91f2742942349b0be2d533)
(br 141
(br 137
(k 1 0 0x0)
(br 103
(k 7 29 0x4303aa725bca392d0d660ca091616ca72e654ca79271471fc9d83a8670b65789386617e879630a518c4d4970bf1cc0f63a88fa5618c3f93924c4dc859460bb94e959370fe1dc3997321e61d170770d61d52309c96a25c1dc9d1421f48488597e2951d)
(br 95
(k 7 27 0xd91a44c97d08b0c24e857aa20e430c750831fc9881dc830d213a339310c247c278b50d62944dcaf06e055214a70994e420c7f14258d0b1271321326c95729e4cc8f8694ec0751542c94e2b84c94354c23e858972c6132418c30e654ca68d31b23d826430c9d0fe9a89743c274939632724ac348650fa2045a8b314225c5388e26e8e8ab)
(k 8 35 0x4741787723e25c47c5550b156282b896323a2355730e12630c558a359c22d4308f83497211c8e96d0fe25caf1bc47da302753b47d7f0af23ea782389711a61c91a8e0ad1265c4b324651cb187526630c23e4e8a51424cc499a6366a184725653c469874dc4ac8324e061a9a554ac98311604c119572c624c30caf57cb898727a22e9b8239372c64cd4717142c2bcb32a60d922a4dc858932c655d5f23e54c4b94610a07723e42c7f28d27085a3e27819b28d2b12724cb18c319a9a8a10ea22a4f54d2a63788a87f11559c8590618b2c25b44688b57c2d8851475fc9e91512e4dcab88350428e8b8af06f10a6c93d2a64ccb891f53c2bc2bd172b4558a88a12124cc858671161d45284f27259c578ad4742d225c859212c6544a989216cc08ad2ce4cc4d53721250457899abe53ca68ab50c4f453c6f15e9194e23e23e3648e96630c9596d2be284558ad11a20d0f))))
(br 95
(k 4 7 0xcf23e1866c9130af29c9b885)
(br 86
(k 8 24 0x3289b85da724aca594725a55c3885792647c85a2e246a186989714a594aa9430f28e88ea7a07747c9594524657c3589307e13c9e88d13620ca685f21c17d2708d4cc23ea283ca9a42c9e95110b17122c7511728ab28a896348c5342f04294f13647c968bb45c4589e11f2668b90b55c45c8faaa2ea8e83888f9370b68595e26615e8f94a23e42c4c8bb2624cc47c999b2564c08972a60bca6a86538858519230f65792123e4c4a997145445c8a96b24651c2ed4326617c9e850d0b10b59417c9b27a53a8223e2cc50c8711a20c3b9274ec26d0f)
(br 81
(br 166
(k 7 28 0x49c214bc9270f2424a88ab2828b8a51274746992120608328a2944299e2ec318ab1a625c3f86f29e2cca59692122e4a09352bea18214cf242244b290326c50ca89632f25a4a59412424245c9572be9e85d4a8a4e8591516712733c8a9352064ac9da6e23a106a78a526a52c8a9410ee244af8b92124ad23)
(br 181
(k 7 27 0x9382decd95349ca2931296504678a299b45c9094310b26a24867a6e4f445c8fa3a13631a720a74e4b69632964249891728a4848e9570c628693a8e12720d3b029d1726e484a09432764f53925c45cb314714e45c3e8b32ec2145a9452be19c8f89da724750312227687915)
(k 8 25 0x5642345543651d49cc897f0a656c49d370c394ea78d898728253c7f11d127264b487140c3199e57c4d8af12d4d44d48aa162fe5988e8ee15e42c319590d947422c2f11a2842cc7d12321621c9b11d33d1f0a3a3e274b911514a4885791d4244745c41951d14a2451f1764c49092b02495f25657a6a23a9388b93730cac88d1472f256c6b48ea3e554a893d11d2d4818a559c57d53022e3392b29d35216484598ab2f25c49b857a3a4f45d8a5206cd8515170fe4b85d91743c1e42a2a38b510240c859211344888f94a214aaa8208d43c17caf4ec07359c59c7126e22c969092349e87f21618caa8849361242e81e9021e436442461214508a533d39)))
(k 7 25 0x9a8938cf13433d1723e624114c3022194aa847c9989b0ee2444192721e33d351550d44b89a88356ca39032e2534229b208b94abe9715e411445cd927624e6194d2f2a280d91546794e0f43b94d0e29a8652621cc4589121e4ec3c8b91422ccbc91a1511541358d03894e6682aa8a1949092d2aaa080685507a4b4ca97511723e9a89b9b25c493a1609a91f4ac9b94d20644c9094e49c8593b21e22c85)))))))))
(br 142
(br 115
(k 5 11 0x27214629cb51392944e8ab18651c2fc690f214d56cb3)
(br 135
(k 8 28 0x9b89b0b50678a8a4a2d4cc91a2fc3f90930457a3e16a3588f8ba23e3d859851cb328c26a849824dc9396d0c120ccc9132944881129291a16640c8f0922bc4897602a95b0e22d458d252258927a4e82745589b0c12cc8984d2344b8af2122fc328a10fa1a4488f216aac86089a99e8d97916d3a42d4528529d21f49aa321863a45d92716a3a84f5392325e4ac87b0ea2d4494bb2366684653909259c8f85913e4dc4d9272b246c47c8995714a504469d25688991f15e1743289d2da30c9a89a97e5942d44d847a6a928569662729388d9021a4d9)
(br 139
(k 8 29 0x23611b5bcb39731361949d96514251c8d24a2b49990b1561d44782a2b79832ae5b49a90b15651c9993b2269c89d24a24cbb0bb1223a47f05691e274c30d91f423c8f94a174608644bca3e594ad8ada8e5844e5250fe23e4e87921213742d1b05190b12e29c8996a4d4d909d23c2b44386c93930c5d0d90b546c7d08f96a6088d859a3e44c6094a23209352c752aa55cb09252da1fc9a976578498a10ee2128f884aaa294c88590f2494a68d92f24649b95905a8a530492a720d68d83595e0a123c7506c91a1549391913620c5594e67860833c608609125187b26e0f6859131364cc4951f0a3126285590a71d4b511e1822bca5122464748d21664e4528b515a44c54492a3e304cd)
(br 102
(k 7 36 0x8130447a72144cc8bb156364ac979232244388b52861d41755f42ac538b30ca4f86b1462853926e07950c388a10ca1b43385f0e62cc5189321c4885391e2ec3089d2ca50429d792c20ea4e4b096526e24ca50ba4949d8d9182568538d218d1f2e246c4b87b)
(br 86
(k 7 25 0x3a9454e424c2e976176248a8a4a2ac1542b2a29754643895524a28c4894e33abc89c8b22b24e84687536429ce947c56442c10e1153d0f624c288a59230be2322c9551d419c6105105cb082daf2194ab94e2726082c93907542cb09792bc1d52547c47c9d0872ec1668fa6e11928642c93853aa2184509250622cc3286d0fa8f89313a46c419371512bcd92d461897)
(br 143
(br 58
(k 4 10 0x528e915e2449c88d0fa49ca38b5)
(br 116
(k 4 8 0x266608a709d24a5f97527a56430545)
(k 8 31 0x5524a1943c86311624c4d93728621c47b123645046097e5e4ac8518d30d30d24dc8c9713048594313a18c5584e97e5283045d0c65d84e92215950c9a93711621c939191360d26082766c9192bc5f88b36226d390c124c4e4bb1225a81dcb50a53044e8511ec156608da0ab10e2745289117623d432d62fc7d0259711b21e45793a4648495908f286565612721513041c5192f256444937294cf08719e14a4645d8b30de1e4408890fe2fcc113402748f0e255d892f2564849192722d4bb0f2678a888f34a63c9e96506240c8589d26e28c154a112626e3e81cc891c4224b509f26c528b29514641dc4b0d213e849820ee3f823c9d8a328e21c849821bc699661762691a06925667828e13ea091a464939370ba9c92b21242cc11a62cc3f86095e1f45d89117c0ab2343492327c4987d3322725789d44c2cc16a9284e9664aca32f25648c843a7212421c710812bc488bf156294a7)))
(k 8 26 0x284d33a44793b26a2566c87b2321bc1425fa16514ad9471352ec348858c12d53712623446ca308d1fc4f828448c93a864cc8596a2869b85d0c14d42345f0ca0d92d446851a129281824690617c9290953416a6c8ab1f4286938a74e42346b0831dc1a44aca30e622cce98f0ba5cc3c87f12e27c3e9812762ad1b09ca4e4d84dca7182578a2846a4a47816a449192726097e08c8a8b46274b89352c255d27304348892b22bc9b92523629c8488f2941262bc9095328a465370e627c5f8832b659c818bb24626c5592714a3a8528bf3a4cf)))))))
(br 154
(br 58
(br 111
(k 5 16 0xab9310bb2649584d89f1a49989b9262fc9292708513ab285795617e4884ca720d23c8e9)
(br 116
(k 5 14 0x5aa3e06929e564c489f2d4b194d246264a994e33c47cbb)
(br 141
(k 8 25 0x13e19e5793723e1312650b0be13e4191706995ebb85f8cf1161fc5a885a3e34ca70428af2a65443b9630472165f90f09a5287d1a416a5399a16a2fc4192e13e6c8859530ee33c4187f13e16a33caf24c29c5c95605393e124b50fe2e46c8930fa11f42c9d0a5334558e217e0d234cb939c08f9392be39c1690a22c239312e48c92329c4197311f27c47d430d31fc4b84fa1e2ac8d09d0a69ce4244c8912625649c86729c8b90f2a242c998d906c97e57c999250e229d430af27cc30e72161268f8738b92bca185c86923e39cbf0e72344cc970489ce4f8364c311a25c9b91f43c4f43648d2ac2e49b8ab22e6788791f1ce6691e11705b2465797220c9c8ab97e43c17e458af2a260c2186311f24c9992310658c8789709345cb51571262bc918d31064f95313717ea384e83ba3e2fc448991066c8499471161fc4b88f2e63648b8832722446990f13246829cbf32a45ca69ce15e39cc30e73347b)
(k 8 26 0x732ecb18771262145788b11733429cc30c336447d0f11f51c938bf05ca3e24c2942ae9983d89f14e26422a3e5c85c8f213e9d893274274ab11f4e433c970878cf274af18612618d2e46194a1e4448693626549ca8e17e47c3d847a1e172ca89715e2ac4c9473642ac5c95b24e1ec4d85114e988a390f1a64e42ad5110e09d2e49f11217234867a6225c8d08f93a15ea885c9264ec2753307b184c08490b92243c85ca723641697604797225c558bb53c879434252512719a5d46c9220c0a5645ca7a4a4f48a84e49949c2eaa78f61b2b7852abe42ca18e75342d28f9390692245c4d094a424b5))))
(br 70
(br 115
(k 4 6 0x11710a5c8ab1661862cd3d)
(br 111
(k 4 11 0x10b14e0ee919275649292b0f221474939)
(br 103
(k 8 30 0x4e8b624c3b909494558b8820d2508f12535a54c594ac9d33a0cec384c93e256a184f8e6464a284e8fe23645845a7243c5582253922e1c43c8d925a43ca3847a6e5d97225c06f28e61c919632863389726e8d87d10e43c9d8bb15627cb509d26223e5383510a4242087913219450d2d1561f44794621e1c43d8d925a1e49b08316a1724f8ab29474824c59477262464a696327cb690b11f4b44392b24e56c8b84e4b90ca514108550a223e4493d13227424c8f0c21ec988ad92b45c4e52d19c4b44f8919364184f8570ee9d84d93b09d27a958620b927485052a562a21844288327cb503ea3e4ac3d0558cea1858c8313649c8d83d4dc2ae4f92b1368784f94611e099939154b687d11e448790ca1c42882a93e3b82292646416c8f8264244dd3109d4ac154991394b447d4309f11e0c44194328e358a32ecc1)
(br 133
(k 5 16 0xc10d314e4f4a392347ca796528628c6c96329a18c43937)
(br 135
(k 6 22 0x59891912157304b91162445aa3e04793e609592965ac4c8b52c22445595327a30c5184d2ec2748304c91e6c88fa8e25c46d6d)
(k 8 26 0x2d2928cd86710a12c3c8d30e92ac4947482cd3b24cac85510a2649f0609264ec4c8876d41e44288b28e50c498d32e450c9105c98228c9d0929821342f8b91321ec4e8fe2363043f86b1321dc3d8b923c1251549694528e6049f10e16448959594304ad85ca4a50ce18632760aa559760ee17233822ab62ec1dd4714611e698308e226c6945f0b905124c2289d11c23c519470ee598448b517643ae68f93106085a51b29c8ca3e3a44195b4f44b4c312d25c23614647c3f8b957c9989f13252ca189ca9e2daa39631762aca711e6c85c414e4faa24f49d95f28a464ac92d12228c5aa3e3a49894d28646cb18d918625d2316d06ca9e11b3656729a16746d6f1661393655129c2366c94755c1b29592d6045b53b16d5cc4cd1f2b614747d250bb5942728f8d915630c3388311e5ccb289d21c29c8f92d11e6d4e91828b88f853a8e53c45ce90d930c9e88f10623e9389297630537))))))
(br 158
(k 1 0 0x0)
(br 82
(br 138
(k 6 27 0xcf0a889112634c5588f1468f853896534b98a3a6e4b44b84c95e17eb693b08527c14e2e51f1c411c3d90658c2bcb38833524ec4ba2e28e2564c99e8d88ba122c68c90f)
(br 103
(k 8 24 0x10608315ca089b14e10aa993a0ceb082ba9a236a182a61fc459412752543c5dc4c92e464215390329320d62d95e0e256c2487f27225c448af2324f8c6893857224b50b297e2bcab09942c2d4a31d211e1dc4ad2521e5b44d88f88f10e58c8796d2fc27d4f12b2bead93702750928a43c9397d2e48312b50c0932e49d21e19495b7208a13aa09325846248d94d13215ca299d25a154e497115e5a4bb9650420aa174a992b13e1849d5441c41c4614e429eb1a160c2248e9061464c1)
(k 8 24 0x12d0e921445d3311e25a668b2b3a1174cd57059a2ec082ae539664b45c93e5cc9d8b515e39c8781c49f21e21c6686b11629c4e4af16a5945f89d26e0b327621c9f132166578918ab17e8785389f24c43ccd04490a1543d8390d25aa4a15e28cc38e717e34c4f89d4ac4e424cb917106113a4f8a214e1685c9ce1ec4c84b0b32bc34d3b0c61725593704f9660ce1fca343c8ca36236224348319464dcb291924424466cb53a51f0998e746c878a311724643d6530c17224c3b8490e91a49c8af91e2ac4c9191255941c44e9572e2ad84b3621721c50f1a52bc24c8747cb6887a6e45c4198215e0af2451b04ca365f85f98253c2fc83172464b28adac628c2249f14d39d0b)))
(br 50
(k 7 20 0x25cb30a329cce88d90f2bc6f818d314944c4c10df21e4cca5819122134969764e8e908d90b28e4cca18df08333cdc8bb11747c13e429950ee0acc11164e856c9d0df61c2f96d21e1c46ca2a0534c4ad959594a28695a49c919)
(br 103
(k 7 21 0x46c24cbb28e1fc9590f0c149c23d251252fc2e47110b07d1c43f8ab17e8a89889a3a46c9390388bb27457ab20b48c85643e8b61724289daa617c3584e94e10a3d88f87223e5588fa1623e2fd2d05f93a2682995e2666c8aa156a289b)
(k 8 30 0x45c4295f10e5cc6094704cca7a4a17c3888516c3b86f05b127594a711b134594a305d99a8ba3e05a9d8a99b224c05359cd90f624ca193730c28c8b8f222e14e619061f45441824e93e30c428d943c1464948d89f334a190f25c2868588f1263649b03351f2ec4493b10646c938770ba1a46087d05f11e26c3e93e43ca69432ac23e928c10bb1b28795308a24c3b86329a25c9390b286598939174540fa5989b2464acc886914e1341348537c0b324a2d8379720b65d91521621e5194712e37c9d11b1be48c4995321e4943f8552323c8ab1824e44d95e0fa15746c42cd9033a4aa98bb18237c2e6a0a5617299853887a4a4f8245332566cc6c95947c59446cd930c9d07d26cbf)))))))
(br 160
(br 64
(br 115
(k 4 11 0x4b4518c316a55c4e93d26248cc492b)
(br 116
(k 2 2 0x2fc2ed25)
(br 52
(k 7 27 0x26c9582266f95f27a256a1841a165a8551951956908fa164b44993e1bea28128c135a134bd87f136194a19474944dd650ba1b42d48509f31259846d5156413e4ac9699e47c538a3a2a0e4268892946188997e24a27d3b10b334294c493b16a5644ed1b22a5ac66a1e1be48879)
(k 8 29 0x559be47c4c89111f2b4968851431beac846a1e3344d8c30a2aa22d4a18ad14a5b49688515e37cc111b132bc94d14d1892724689c89c99ea1833c9b91a2cc31ada9d85a87119a26c9c8921824ec2bd4313b33c6f8f208747c7f07f2fc2b44f9a614a1be16460822a8a674c09a92fa1743e8cd544329a1059182bc84889227414a33d59264274a28ad16a0a48514516ac486691f15e17453825132165250bb29ab2833d591be624a6849272b48c694516d0aa514252ca26428ca502526c2347d0af1746691228a154b29251223347913334c2442747f13628a3c8d34551715911a2bc3e98929a2b415a46d3729415ec28ab91733cac84d1222ec5fa722ca668898daa7223ead9370cf14c5f88f9820a745c9330227281881a9a214b503914e2fc6788d13a3c8568cf4542d42d51537d0b))))
(br 115
(k 5 15 0x11f08f826a5a4c8c316a9c96522a45ca69312561a49e923)
(br 76
(br 111
(k 5 14 0xa5a8a194bb12642c988244bb28a26c90a2a116368468ee1a44281a50b2fc234cf)
(br 139
(k 7 27 0x8d0a291a57c74a5a55c4786f22a25a3b84696522628c4186b2aa1f4558ad17623c378a519a454972e62a24cd3b0ad11e498348930b65143c848d252ec519150ca214488b347c0b6528ad156194a28851725788f8af29a21c5988f2664d8c1057976878234b926224ab695522a1c4368650fa29c5783f841936528608f2564cf05699d2ae5792d17615e8f8c109d33c4694d16359444d3314d4c50b)
(k 8 24 0x5190b1451721344386516615e5282bc4889f1142f87942c42a3e25c498494a529c6183122e525544bd8a70ca5841894d2ec1762e48599e51c5788516644c538935b42168d8cf2fc1fd150594aaa3e1e4b3a162166792b1632569d89d97623e8a84b84918659c31a46a18528cf0af19e8589113e3a4498bb1f44dc5551f085a3e4c49594364c9285d91f1252e4618a510342d231cb08542caf10b58c2fc8b1260cf42d150af0af42c498ab18230c4588d12e2ec6308f8cf10a91a1e2162fc7f0af18227c618b311f2fc3a50f13757c43c972669d93a24624a6093611f454818a1aca29492897065234a289b25a15e1765651f06a1944888b12e4cc4d90b14a27d230a724c6195a0a542c9996d2a25141352528625ccd)))
(br 82
(k 8 27 0x9186928634c2ae19ccf1662249b8af23c4ec5c94624a818912264cc8582cc892f244c8a8b928e3343d82bca32f22e4b514e8f857819aa88652c22145794e42cb496522a8b95a24654451d0b27c454918cf43c1a456ab219e2b44cc4dd1521633d170ad4ec2b4b90a395747c9f2260ce9188590623e87a3623e1a68d9472fc2566785d26642c458a31574e4818af13e24456a9a2760940ce4acb49032361a42e523544b695f15b42c51d4311753c23c8b91f12ccf10b2b433c870349721b43289d24a5e41c8ad5942e49589a2722e85c97e19e45c9290333e44c9991f0ce9b845d3911e2fc9b8252bc48c2b51f22e5950f13b2f22bc148bf13a124b2b92334c1)
(br 111
(k 4 7 0x99a2e272929451d21e448d0b)
(br 103
(k 7 26 0x919573043f92b01295122e5c92116a5849d11613e51ca29260b493a24c1886d2861fc8f1641265c90a2a220ca709f28abc8792b25ecaf860a1624a5148ba722a243cac9612721e423d6d13e57cb59432164d89714510650c50ca710a57c8588f1364b4b289d07d2ec3c946176146275692f246cac8ca11e17650c8d9610f26096d05197620c4ba9e57c3049b0c143c26c9d14e558e9)
(k 8 29 0xb911222d2510a1166989123624a21cbc989256214c147c5449d11757c23d6d0b90c122e22c4e96d2ac5191b2622445696f2ca51caf92b43c2e5430ad28651d5b14514527d3b06921e32855d0f11747c4d8d3286134b30e928a2cc9da660a75950b02ed2545ca694330c43d3d08505ca4a42c438892be2444e9792565642e53909f46c4288598214e74a3e15f00b48c4294e5e43b8b308b5eca69892da58c6091b2e62f90f2765a88d84cd174e4449431863a44f93d25c28e2743790f11e4cd17176266a684ba7624a4396b2ae23e9c88fa16216a188b9d230537)))))))
(br 166
(br 86
(k 7 39 0x16a6c97705e0fc408c32ae11529e2e4991b201655f234b0965296274a89271a615c4885ca9e5dc929b226c859150ea0bc1f8469862bcab94e05caa2538c30f24543d8af0ea3044f0172af9892ee23c8c8d324a6c89d22a26c858c329c3a8a209b2bc8108f057aa220ca7266494bf8930ee25ca7976127264859428b8b2b0215e2fe4794321c0725a8d927c81847a760baa2e26c9991532a4c8ba0af29c9d89f26625ca5)
(br 115
(k 6 31 0x8d2be34c379612c6539872a263cce8ab1465cca995746c46d3711b4c48484291b3422cd2722e26e8a89c91e52c919452765949e943)
(br 70
(k 8 31 0x33c9b89110e09345c4e49591e6088ba8e4f46984994622e5384ec6089893624cac8790ea2467493913b2d45199e2469b89caf6256af93d1a6ab854517364266494a894726e59cb99870fe8b88b2763041648f13e20ca1a36117276928651222643a8d916a50cbb22606d1764848b8a290622c4e91b24a2142c87533c539420b929c29c9189b1b24cc9ea9e29e4f88716a44cab08f40c1828b93329655c91867a36244909472268583050b2461d46c85a8a7aae59c458a10fe3044f91346ca19650c12ac928679374ed270b527214e8d8ab1d21fc4c89f11e4b829c23249c99a2e6144395b26e23c5c88b2144e86f13e50cd921640cb288ba4a4ec609861572d458d391d2264b28851161e4df03a51729cc086f11b27c47842ca12ec49d3d0df25c37d730bb4ecb3)
(k 8 18 0xdf42c37c7f242494a19232724ec1fc6f89749c37c9f13327240cb992b29e49415e85a6e55cbf0bb46424a8b90b0f627c5d9431c424c818a31422aca98af15529c1fd4727627c9c8a9a5613b1fcbf33c0fa91a8a12742c9b09091b26658ca89094544e453a161272fd570b28fe14ea78c145c1574e517182494848a1a76484af11722a9186093b40c23ca390b1822e4930bf2324f84dd1b0991272365c89f4944d85aa46236858a11d228c58c9185093e49c3389ba56608a185faaa81841841aca5584dd0b256578538bf26e4ad4733ca5))))
(br 158
(k 1 0 0x0)
(br 115
(k 5 19 0x15f264518d329e52ca29312b650c4795312d05c94a334989954e50b2a213a9d9655648b875)
(br 138
(k 5 17 0xb892322e0cf2a29289f2a65acab9792d248d2711726c29d192265848590f)
(br 82
(k 8 29 0x1472fcad97f1661a68fa4e58c4dd2315e29c3388faa20cf15e4ca2e13e45d69212929450a293e21211f2e4a39532be2849f26e50c259610ca24ab499e26447cbf11724cc1051a4e9084dd2543c4889384587b47c4695327627c599792423045790f2b420d19051ca88fe23cab90f0f62444197e25c4d95f28a54cad91912613e918a715644c8b8ad11a2cce90c122e58c67a1602e44c85f8a63a88f8c20eae4a1628ca983a88499e9d88fa069c846d472fa23cb693b28a554539270cf28d21067a7654c2b4b3a16b0845c67a1651c9595327628ca28695441322b484a724ec8daae26e5451914716a514aa8ad22ed0884937256bc890a4615ab28544b50ee4ac4789f2762b43f8b319e74842d1b2aa5949d07f11933c8b8e915a8782fd0b12e2acab9712c633c9588d33a5840e4ad13e464a994f2724ec9195b09a544b29454b559)
(k 8 21 0x1be0b347c550ad49c514b90fe30c268858df23449d0f17e10a6782aa4593b46c748429be2aab390f2a24e846d1f2466684284d9575146182bc85274938b910b3348f93b1b28b89b8ba90a24ea290f1be2fc678114d932a54d8509a10ac6a720df2345683a46fa8a554550e90d4c688f99a42d1926228a19a9c8ab2064ec8b8931862466c885a321366789193a25c6f85690b10a5784f93919e4ec4b9632262bc41874a1e45c9589d08337cbb1230bb37c9d8e91b230c4eaca13b234c68af2a6464a39430592b46682d13652c939571be48d3106fa165f8ea23e66c4692310a18c4e831a2e272b388b92e11a878cf1312fc0aa5683d1221e49384d19e42c8d88546465))))))))))
(br 92
(br 118
(k 1 0 0x0)
(br 136
(br 115
(br 133
(k 6 19 0x29c5447526a8f89ca4e55c2262896a11e31853d2714c4e4d31322bc4e96309916a3351b0a7a7260ca6a8628a9184c9835042964e4a08a1aa234c51a3e2bca68b1a3655d3d)
(k 8 29 0x4189113e4e4b98bf16659d352ba26c89855c4e95d15e31c0fe4ea823355127207f1751c5512ba59c4288f29c08d1ed515e48d8d313608d0f627c58afe1bd3d0a70f634d5f4ac56d4515f1a65cca596f0c62ecbd8c34844aca796f226a182b4ad86f23621457a565a845cbb4644d452d4f2b650d6504498e234a18b31062448c8790fe214478a326a1bc1263a99a1512d4bb09334c146a797911e1fc3c8b11a61d4b293518c0a234d5f50434ccf9730f619cbd8634844e45a85aa7a2cca294309d4d457d411a61f816653ad609e698bb28628c3395617f14b64d5128a2cd171710d32a2af9432ca18c3796b46d1f0b51463352709599a2425d9671790aa9c849a36296939532ae53419d4522e58c578c32641452825da3e34d23))
(br 139
(br 103
(k 8 29 0x2c620d570a653551292047a9e30438aa2535350a0a5abc8429b22d6b79931265fc13620d5756c2e6aa8fe46469834d6b49c5b93b1352ec8d89d8bb48c2142149b4cc55465d6319c22cbb99930e2bc2ae4a8b517aa889313a2b6a09651332ec4652309d34d1f11f26670cd194125a2ec1064cd6b5cc20c538b51161bc57ac61fc8d8b71a649c7b0a686934c4d49330656c5456329e1061ad3b0831a626c53a821051e57f0d32c458d1b09b13a58c8f08f2b64d45055116a2e634c49a9a9983c8a106620c58cb10672bc5a87b136318b18a8b5e5d8a092d48d2b)
(br 99
(k 8 35 0x9582beab9511125389515a2565885c52b2da254c393b116464aeade5245a9454cc5e48312b67c5445f0d2aaa5149aa9e1556956514f14e464af96f1861c58f0505232562569d93331e5ac69d4b5442a295b0e5d84695e11e11e418a71394cc22c2f07144c254aa8fe11ab884a8b14ac296999592824d4b594f2ec608af08d0e20e28c9262824ec9997115e22c4ac7f48c29c2e65897924a1ec1795a69a3e0498af94e2ed334aca499f24a554a28b52de63c579192ca53d4d0359266345a8ad2e61d4449790e215c4cca70860bc1f85f30e2eca59132465ecb284718622c20ca588b2e64654f33e15f53d8f15f0f620ca7ade29e3184a95e26669ac614f0b9a3eb58af16e23d3908e20c9384e51f52c9196511f5c44ccad29a58c4cc479414ac9b)
(br 97
(k 6 23 0x15a13a1234ac6986d2ca494a295b16e2443391a284238a7a72176418469050672ec238a892b26a11d3323c1344e97a2a20a29995a15aaa94e166b98b5)
(br 91
(k 6 20 0x364364852761bc46ca2a721fc518b292222459c59c7f2ae4ecb99a64d4364b314f49444c919252fe5149d8b32b614e19a5687f4cc4da0a30429e5397a25426644d71292504a894f1622b44292527457955)
(br 83
(br 108
(k 7 27 0x8620c4d4a2a3e2bc3f9131160b50b520c8f8af1761648d0aa0da3d8790fe3883d9451f448c530b524c4d48f08b3344d4bd0268f651834d392964645a86913956420d45112274850cd10a4e4b108d0b111a9a92202f90a6b48d0b528a49d7712611a58846a3228a698af08d23cad05517a27446a5a08f4cc56d3559429ea695f09191a34d2d1394cc11ab88ab0d29a8bb28a59505056aa22ad25)
(k 8 29 0x14510a1769a8b520a02346f2ec4e8a291ea896d62453c59aca2b42a2b7a3222c1fc6703c86d544338851161fc298a3126278a7b1635ecf85554f2725241e5251168996714f25619c2987f16659c4289111624cb29af246bf91b12b49c2f95f05da9e5fc5452b23224c9395f2722b4cd0ae8ea4d8569a619a29a698958de2de8988b1390cd0d3504a5a563f84e53523c544bb09d22461457c9b5944d5191192cea2828a2fabe5244e8bb2265684e9412d53308d07f06bd132324e49aaa22cc8d20a5d95e19a4e4c594f0f6266469131132ec5e9592ba10a2f4c1aaa1354cca7ab6272a59230bb1512b5250569761b40c8752be5543f8a3232214214cd11626c114bd5142b2468b307b2745789b2d51f))
(k 7 17 0x2c6318534d948d2b0d944c26c931422ac44811a9593528a6c93b1366989aa820792f4aa89c93534c5a92315552c1144d92a494a2a3e2be44c3191e1a6515650ad26a60847c930d92f4b30711131234ac49847ac64e44a9052342a2918c615152cb30711ac58c24cb34d448c598b1464bb))))))
(br 143
(br 99
(br 90
(k 7 22 0x2d89312b24ed28af116336999231ec1124c87504d226214508d2388418951220fc5692708622c1c5232262bc4993e13ebc85d8c626aa183a89f26c01e57ca71222549d8991572ec16c9f15e34a4991a14e27c6788317663c3883226a0ee469bb31e26c569822a21329a849a4e4642f0551162964e4a2ae60f69183a92350c57d6b0993045cd3511349d0b)
(br 83
(k 7 15 0x11a26a4c8bd0ea2ea4d42dae21fc5689e96508520c9aa862425449a8bb0b6a284c9950862be388c7a8a33c5e8bf4cc266568b891a928c389394555ce19333362fd131132be464568bf42c2f255c5eae215a42c6787f1362445ea864ac3893323228a42a460772e23a9252aa0ea3899519e0fcd3)
(k 8 27 0x1d42e88d03b9194ec5d5390c6214499132ae49ca18a8a8a4cc5e49994561c1d47113b2f255cae9430e2928aa92515a26ccca820a1a8a494bcaa25d44326a30e514bc94312516c9393559427648ca294324a4cc514ac8cd24e4949db1e2f55114344c2b47717926c38b761655d45fa42175544a1945282858b29252f2224a589f162122918932bc1122a87b0ee4e442826c9f0fe0b69592a0fcc12642642144a89108622457c3f0a2494ad0850e25e82f4991fc2c4570d21621621d44c98b0da2149295a2bc9187717f6fc7b08f1ac144368568ea1a4508916344984c8950ce6789a90b28a216bf89524a48c2b965334224a188992342c2b86b12633c418695c44ec3f91924e4d4b68910f61124c87527c19c2bd431220ce5689b2348b)))
(br 83
(br 90
(k 7 21 0x998660f62183d82fc7b0e23a90626c4883487527c1c52316b334518b307521627cca834936504918712b63351309f28a4949992b24e37667867a6a44c4d8b324c10624ccf2326549a89b2162b44f834919126b89136b42b44d88524e244448752ac2a24d47b0861ac508910ce1c42449f2ec10c2ed2324e42c8c86f17757c5589f236156418e90d20bb2acc092b0ea3884d12213e8988516624c8d)
(br 102
(k 7 26 0x19e1444d475132574ac9230a88388d323642d7510adf838aae44c42d8b256232368b5a7a2baa283c8ee2d6ac82c49b5053912b2ec2cca293e2821554b0c0a7a2ec514d2a322be9990b2d65057f0bb5941a624c7535a20ca092713244cb58a312206a3c83a9360ea28869a722ec2ac5513a1c49595a15a28abfa4a10a4d4959a508b514bd)
(br 140
(k 5 20 0x10c918bb1a62c45b1551222289b13327c4988d2b4518558e21652b4990ab69442d750bb4d4678b3)
(br 52
(k 5 14 0x17e33c2748515e44caa8b31462ac498469a620c9c945)
(br 94
(k 7 23 0x7528a694ca92128652ca09b52464cc3591b1451e49e81d4792b415aa29b213d146b58774d44d52b1352745ac21615c5888522c5086f0f24e41ec831322751313d504514429462827355b14314695855ca34d422cab09b13228cb38a11562189597128a26c930772cd55)
(k 8 28 0x1c4bb14f42c8d95f24e14f49413959296244a084cab669453d6511646c4ad5f2342343da7a0f221648c69ae2106ad99e2720f64e93608a49cbf05c48d24a524aa94107e698cf09d2648503a976a28a28af1160bb1d448c9395d34a52cca893aca554555c41168593357c3689d146244ad8a08e226c4985703e91a5049286709620c3885109322c2343107e28c3689d1226986f48d242274a096b16b42c851452664f95a0621544883f0de1f4ba88508d1c4aa85697653c4f8cf1322fc9a8b32ac1065d8851562fc7f14328a23432a4e9394d45192510a6c857c07e574ad1223a86f06f2acd31b227aba92b1361fc5989919e4d4b1))))))
(br 147
(k 8 26 0x909352765dc2aa4c9712765d45a98326ab589b1352aa46d0b18757c20c7311b27c9597e15a4842544e8b527c4689a9625fc958cd0513045ea662263065d4b6a72554b2af207b50c2764ea6660c6ca4a226286b58bb9892ca9984e8c617c57c9b2f21cc214831b22346687104f932609251fc08e5683a906334a30bd34c06c288d90e252cb30951660c634c4689b1b2568a30e22d4ab1711161d4e18668b5226af9261574cc2fd9313614f2ae524a2b062d48328659453cdb8ab26a27c6c97955453c6b05aa86928399321268d84e46f34ccf)
(br 59
(br 187
(k 8 26 0x932d46688f12236423c6f0e221427cad07126c1b24f8fa50c3189a8712363044682da863d84493248427c1145a8ad292555512765044d4992425ec3189b2da066a193a2a264d0b07b15a4584597a08a4ecb308b0ea2f47f03d8ea69817e3d86313656d4f1121a44684788e0c63791b33617a224d332a5e42346ca4a07f34c4592516aae85d92b2ca1bc38885122494bfa4617619cb30b327c50c4487f16648c99099304af07b0931c43984996a18c23cbf10a16a264349822aea18a191642c1bc9984e9266984c89e0b64ac8d99b1a65783d88f08b34c4c93613308f4d44f93b2b25e49c8b5154389412ba5d85a89a93a1142e88524a1f45e8af364cf)
(k 8 22 0x2d9650b5114bc89913a13e3883e92626c6985fa162320aa338711192d4578d313642ccf17915e5e869cd913e4944598f1130c620c5a91224c8591a1261260da144cf1c446c3a87d0cf4d43788f42c0716d4b513d6555906f5941ec85a4624a2d49188e19e2ec9a943306448508511122546317a19b306318ab13e5e4bf0711514d5750b28de1ec5e9410e64945d49f1222145984f99a4d82a84d99e6083e933216122a08cd34c2d4608ab1412648d08921652c699872f25749e92b1d9166cd844a461225e84499e3041d5650c191a928678bf1824c9592bd57))
(k 8 28 0x48847962254608cd16a0de468a312611a26c258cd1461143a93e13e558568bb93e3882c57913a3355b0b107b2749982908a2b4a28a31260de4197a11e27c388ab15e11e4d86995d16a9585e49b4e4a299e13e2acb30af0d91464183193624c27cb307d23c5ea162e233c9589595e9184783e89d0d24f49f1261bc588ab1462666c860a860e256860936136668bd09b0b53646310607327c5782e2a893a2d46317a2acbc84c8bd1562c4a286913e4d97e0b11564189f11e12618c18c8f32a4e89a87546c2d5790711ac1154533c2825792517e69863c5a8710965049f13224c668b117a1261c44799e19e23c5696d15e558388b528c2349d0cf18c0f2958fe0fe3651309d20c4cc4c87d16a5ccbf0cf0cf2bcd30890b52fc2d4cf0471f4ad8af04495e3884fa8a34ab28994d452c2b4a09452b6a885fada9285f81a4950bc3889d26d670c11a62745e96648467)))))
(br 147
(br 103
(k 8 27 0x53c53cd796f132419b725a0bccd8932be4d429d6709b132ad844a3610320d0b0a719c4faaa5e49d83da6629227ca18630f61cc6993b2de14f17a55c968ab13e5443d9af5543389920c554b52f260c9999b2fc17eaa8a746426614f29d6b2423486b0992c45dc669361622c85897a20a2f4bf04199b53c508931363d8aa93e1062fcc792a17e35e418d30f670c8d9b33261cc9994942c26c428a189a4146c8239122d464c9f0a719c59daf1792fdad4e40a740c4987118e305550fe18c3989b30634c91b2e085182265330828c113a9985aaa25d4275791ecac86b0c62724193b04ea9a545252aa2869685393534e564aa92d1326bc3492527646cc19260a7126bb92534d2b)
(br 108
(br 81
(k 5 19 0x2744189119a1741c47d11b1994acb296727650cb58c313a26d6f0452b429d250ad19c1ecb50fe1d44a89f)
(br 95
(k 6 15 0xb71121f46193315613a5393904510a1f41f4b12444cc5d04d97a3d85395a15a0fa99856a064f84289b0fe2748587d2541064483d93630cb5)
(k 8 33 0x4ac6682914f09b29e2cc9f2b21a44991311213e95856ca71c45ac83272828968b75549d84fa8a11229e4195105a18c5589349420a4e8fa2263981ec4987129c2ca9a93a13c53d1316230c3f02794e5e83d96a17409ea790a15553c9c89f1d429c1ec5b86f13648c5993b1564f85baaa136928750fa2f45a85390a20c898ce14e35ea5a8612d4ac4ad3528a50c9d8ab27220c2e8bd1791396c48d1b12aa1f4910ea24c7f12a16a24a554419652462065a93e174168730c62c45e89110a1d44a89327614cad0c793612b2345b9332864e42156b2aa19a4cc9109f59412227c512b42b41b45a91a558668ab2c428a3c87f2f4a709b42c418be05ea725443694e15f4e48d13e16e6689593a1d4b2814a8a236274b292b30e5683783b93e5a8428fa0de8984d4958d317a6bc909192da594b394e4e48987516a27d332761220fe41a862540fe3d8b726d6f)))
(br 133
(k 8 30 0x12316e28cc089d12246c5a94953c6049a8b529270d332d629a6149a8b593218c4192129256454d5508b2aa54cc5861aea31c29cb529234d3905a8a62dc6989f51427c5b9820d359ca7a3636e5fcb28752be62cc996d13255446d531a618c5e8f65f83782997e34c6091b0f628ac796f18e24c5357f65c2d42645b91617e4f9330bf0e2174518f21224e8c10a72b455cc726c0b753d391822745d4aa95f30634c919932ee644b291629ec385b8d667c15a4589d5bc3e853d392d45158d0bf2eabf8a7af2139332a7a9a17153d490d355c2e2a795f4cc55cc715f59d1315f0c29772cab58c315f31c5b85fa6a13e898b2af2b39394b429c698a78de2245a87730e1fc418c114f2f4618c2afe13eaa9972dead8a784c93e2d4cb89b23644cb3)
(br 153
(k 8 34 0x2749c85c43485d35e1bcb69570ee245650f22ca448d318230c2244fa0a24a3e9851254d427d451710ee428bd0951ec255390912d4bf05697e27cc709f2723f81fcb14ac2c45f9362ac13e4e9391a6598af91319a0cd1ec44c7527c4949d01e45891627c7b2fc27cab08b2f4594a692b28a0acb59430a62ac468bd0e28288288911a2d44145fad631c588bd0535153905324405357c899162742b87f0de2448511308b2144f8b30ae63c3c89d19c17c0ee3a8de144559a609a13e2b49d28a2f49c8a19a66184e882a6a594a297f18e4e49914513a4142f86f26a1fc348829133345084e90a1342b4671134e42b4d31860cd4144147926a4886991a0d2234ab13215a5e96e53856cb89a659c568530f61dc8989f09f18e13ea58771862b55112b1fc4acc116627493)
(k 6 25 0x1f4ad0ba24c5585f8ea0ea3d86f1a527c3382d96e26c29c66b1e28aa681f8951fc5ad3515f4ac17e22b0e11a15a4aaf22cc2645b85faaa4e83f8a71792dd1b02295a698a29860bd1d49a89d13e2b4a3)))))
(k 8 21 0x9a89b09b2ee1995dd430e22bc26cb14ac48c99a065ec2ed0b15115e2823124da561fc4f97b07b4d450d8712340c27d0b24213e8c84e8d919a2f4378b511656c9d91913e08293a998b51325e44d49f4ac4ac9b1392428589595ebb8ee0aaaee4796327227c4cd2b46c6045449d10a23c8c92d26a50c8d84d08599a9c8859812f416d971032bc13ec096a5ac2869c90325a4d49289f55450ccd8a8a4658c4cd5f32e5e4588afab65052b29c24a4e842d1b5542f426c954e4608af08f3344d5972dc0fe4cc6f099a5626d5f1192a2cd9872d64ec5446694111e2149097909f4cc574b117a4145ba4611e26c53aca0e620ca1ae613e9e85d96316a4649c8af13e4ecaf85b246818a892b1acc7)))))
(br 130
(br 103
(br 116
(k 6 23 0x2ca2948526a2544e9470a72f45d89311b24a58cb99392ba2ec5f94913a9b8b709d16e50834d1b55c23d2b14750c41895a8a27c57caf21e17a214b69973165cca996b2b65ecac95f2c613cab93926a50c4994115e4ac9b)
(br 96
(br 184
(k 8 30 0x112299031161e40a8253024b4b28af14227cc680d0bb1841840e48d21414c3d0b208526c5089f1162ac528d20c21a422c53d171364689a2f2378a785289a176308a206f2344d85110614a30852ab65945087b13e42c4292a0af29a4d8a113e9e8b29371362162699a08d1dc4cd4708349c23d1b13e14758d0f08313ea78a790b23649d652064e89a95f24612a9386913a284a785093e2ac5794320642cb5053d1726e50c52947246418bb15e12c3389f20646c87820c6989b45ca789f4ac358ba26e46c20d4f16e19c4dc3721e40c2985288512a928b5037aca13a8197916a55d27103144bf)
(k 8 19 0x12b29e26cae94726e2aea285aaea53411e26c3b8a221444af221650caf09984228e28b4229e8185088524a534d090b2364b4bf07712b09b55d171354944ad0f157594b58aea860b227c8796546c4b4a3887aae5f896a06a085089b0d21644f8611730ee27c5f90f0a14ac5353510f26c175752749e85a9122061a49290f63443c268f21371141c883189224cd06125431a34a729888b89c95b26651ca697907b1365f93d1475055712a256a18a3aca2464789e94528e504b991b1332829c89f53c53c58d4340c3124a94726a514a08250e20e4468b519a1364e8bf286288878952bd69))
(br 93
(k 1 1 0x135)
(br 79
(k 4 14 0x255354ac5a97f0e242c7b46c40d4f11a1fc4d883)
(br 91
(k 7 24 0x4287f15608d29d7108d0a23c85e92a2ea50869ab20bf1ec5397322e2723988da865fc2142d92717e34c5384305328434c77262272908af1174b453d4342c4dc9387714e468ea05d0aa15c50c21479142614578892420d50b12ab88450a1684669492b2b29410570bf0ee2bc4a91b2e656d3919c19a2743a9390754dc57a861ccb989ba2ea385f8938bf11e484ab95d282494258af2bea1a0617e26ca0a1e2ce4ccac99b3125cc4d94f26e42d23)
(br 161
(k 8 26 0x4b4bf1d45349c9a90a58c2192b11b11c46c8f1472563887f15742c14247814cbf2be5389516446c46c2ca8d94e3a9634dc0298ea8584728e1fd1b0431c43388d8662589297329e4f49595e12715724e63c3e94911e5390a2bc969632ce55815d1d499a6e8d8ab2ce61caf87f0ae22c339270272565f8c612b46c4ad5708f1ac5784b1161ecaf96334c4e4b48a52825cca48771a658c9b95b25a418b29332ce22c9c93715e58c5587726c594b1a0615929e8d93534620cc490b13657523)
(br 156
(k 7 24 0x25a2bc29c96893a9e6bc3b98f316524b9a3628ebf89aace2364ac5285d0ce614398c70fe2544597302d94e5f8af2ce6984699d0856cc3f8ab28e40c879852e638853cd34f40eaa7a1613346c398c70ce57c8191e25649cbd97331a51c9e8bf2822bc5dd0b2a631d3713324e4d8478d92a640c87ab612b2149b9170f651c83)
(br 51
(k 6 21 0x12551c854d4b188312623cb28631a61c49e9032fe234ad91724657c29c2d455c34cafa4e53863214214950832fca288d8fe10a578a398e23d2b)
(k 8 31 0x4f42662f68d8d329255d4f1674d4a293119d4f4a714f56cb9963034d552149b282069ad29a92d28251c45d7309b43c5a8af14f2821fccb9572be49c9e860d5f51d1b246958574a793d2ca3a92508d2ae31c508b256c5383aa662c6bd8459255b454d27096292858b692726c42c732469b8504938b1a8e23c850854d4699060a9869a3699aaa514988b511a56453d4728208f07f53d3327a2eea390f13d2bc28e8d86308d5b4af8f65152b0d35fc43d67029d6d2be554859a30e62bca3a3648c9395328a9b842869a4e41a9a26602751b22ca4aaa4ac268b514a1f4508432c612549cab12a3a8490ba23c39839a1e0f646c2b9652823f84293627a4849a9490fe8586985e24e3189aa0612c51c832fc2fc4b4225472de306ad87315b14c5f8a382389b2b68796354c554d311b4ccb98a7a0626e8593d21446cb99672be56ca09312665149690323d6b)))))))))
(br 108
(br 115
(k 1 0 0x0)
(br 91
(k 8 22 0x14c07f4e48d25a3340e82f1120a2af94e0de3a89c95f26c1bc61ca72fc4cc4897a15953444c750e24e81dc5f14f1fc5f87513aa38279990b8a4e4b4918598a746c9112d0ae6696d0a314e338859432f449c8d84da722fe3990309130ca182c91e46828c8513a23461b120af10b1bc912722fcaeaae0a685d46cab9272d64895928e57455d1308d4b4bc889b1251490aca9b8aa8274518a72144d8890ce15c968c349c3c8cd2922bd250489372348584691e11a6187b17356c53d570d619b53c8589695e57cbf96544c4e48596627292a2e16628e53ca72722fc9293e116236494bf92312744c9d0ab4e44f49b12533446c92a6e0f622cbd13d56c8b8a592308b44c818c32350f)
(k 8 29 0x4e424634ca496514651d171262543f9632aa50ca980362f8a329c5089349c1990b46c92846c114bf1464285d11a58c4795608d93a5f88b2721445e91712610a274a306f234b18b530c45c5e88d28e18c3c9632aa42ca18960a1234aa9492ae51caf965112274698a30fe26ca987d2860cc6685712605f49c8589d2fc9108f1161f4ab8b512a51c49d251d449c49c5f97329e11a2ca3622c698a312a0bf49c4694321651c4a87912613c2f96f20c46c8f0a726c34c752c62447b1651121dc256518f623c5585391a26caa9432bc45cbb061abe4ec2b9370ee5b45a8a12ae2ac9e8bb2262365f8274bf51c4e489af626c9395b43c2fc3f85521e59cad8b321626c468af12523c9f)))
(br 133
(br 161
(k 6 23 0xa08478a6935165504c398d11b2f49c9731392ca969591332729890312d514bf29625a578e74dc2bd570fe48c9094f)
(br 141
(k 7 27 0x2dc29d4f15517a12250848a662b49aa6e16ec783029997ea4822d331862f8a49274b453d5309994d2925fabe0772fd7309b8deab8538991fc2dca49412ee1fc4dd4f2a64cd391372ae5bcaf94624c50417d492a64b4c787f18259c318732ae64c498a3106a384dd4f0fe8b85b89998645c6091e14e20cb993739c4dc538b52fe54c5f95e16e4dc579532ccb182dd6711e2fc9f)
(br 145
(k 5 10 0x28e5fc5189f15726e27c4783f98629e6096e20c5d963)
(br 156
(k 8 25 0x4b45694120654cb19331821ec418b351c4b4bc8c1342534a59552b630ca09332be9b8bc88355c4494f044cad22c2dc9119a31c609570c11bc6989e9374b42dcab93e1a61a65b91216e264e749c4dc40d2d13e5bcbf85515e2e6a58b32b658c6989e9860d66088929e47817aaf88912a2945684716620caba4e1bcbf8e72de2d44f94111e52c5794629e34c5f941266554b78e729623c579492e69a814d132ae5ac234579ab23caf86acbd53c618832fe26e518134b715a699630af0af4dd2d08916e598268bb1122dcc145c52440d2719d53d21)
(k 8 30 0xc108b16ea698728a57c4f434c9d1165e42889911a2945c44c93755cba94513d2ae22d591821a44990304dcbf18257c2fa9a63c6396b206568bd49c98805096e5f95f182a693d2b2b297331e54c5e90329252c519411662669ba8e58c5782445691331e224b395f14d29d3314653c4dd450ad49c305312c626e57a2e06994eab9372ce5cc2f87f11e2cc498bd15e4c4b18bf4d41476e4aa9992b293a42069a9a939ce065c6f13251d8f15e29c9e96e96829d271ce4b483063a6e2fcbb)))))
(br 93
(k 5 17 0x12515e45c538c72de2fc56d391394cc518e915a39c39d431335949e913)
(br 83
(br 153
(k 8 38 0x1772d6294cf97f27207c5089305e15cc795f1325bd270e228e04549c929390d62f48b1425b849c5693a4888d0851fc2ac2b95f0fa23452893142244348710fe2785f0ad30c3c85fa562d44e4cd12505dd27292514b6aca5f9432825bc226b290329255d4726a57c1164dc46aca2d45995b286674c786f0f2a6893a56c3892892b0e63853d134b417115a5b90a24c9585fa721c4af85114a1a4d31270ad53523044a7226c9695b2562b5170ad0cd142ab95f2725244992d27c085334b71421a44689313e4f4a692525640c618c723c4dce91132d65dc598772724ac5a8a499a2bea196d25a1c45e8930912562b4aaa2e1a6298ab0d22723f9350cd22e53ca99771565a469aae26e53c3fa8e27d1b)
(k 8 34 0x852729b9868d88b0ce59c5995715654c4995b2962ae39c9694129a95893a262d439c9c97a1ce594a095d2a655c8d0a32bc4d893abe18619cbf95f26a01ca9ab288d2be4b428939112272ab8ab8e29384297a2367396e11b34c8f12727c17a9ca6217e0bf0f6274af92d594518af8be30d2729624ca992b13e23c5795a24e818ac8555595954309f2be638428d311e2bc6392b09f2b5231d22562469294511b504a58c7a7224abb85ba6e40c738e92ae53429a29a3d869165495132ee524ae93928a2d43e96d2f65fc9092d26a4acb39411134dcbf093226494c78a329640c919570fa4dc7497f54c127154a7a362dc8185b97e2cc3887f27c2742f91a11a1fc4d4bf2bc2344e47f15e524b693512640c7498e0cc92d17a5ad6549cad9592a661cab8550ccacab49212061c49c94926a5745795f11a5042fd6750d47))
(br 68
(k 6 35 0x55c2b4a48a513e04f96e93aae2343785309e17c478b51562cc4d89112730c3c84299a34c9d9630ea998488fe26e91849d574ac878a305b85bcc343c9d10627c2dc7f0bf266a3a360ad2dd5b15e45c73939)
(br 73
(k 6 27 0x25a1323a4968b52769592157c4191b09ba7a9a8638ee26e518ab16617c5689f17a51c8997b06f13327d2719a34c578e7)
(k 8 38 0x9991b262484968851bcb996728649ca68990ea0fc928ad18623643c9298926a44cab8a50ce2348f13e0bd28219c6f21e4d84dd0f24a4b4a183ba26608999a611b2dc49d0308b50ccb95f11e11324a5b84593750c9888193e54c2dd4127615aa492d09146c4c42dc9f29207cc797727654c47a9e24e2dc5e95328227c3711358d3309f2ae214470c343c2769990f4d422c4292d236304a99a62664d865d3315cbf12503ca4e494b71fc43c9392d28627ca309897e15a939060b726e49d3d2863a4929661751825b94d2423a4928a310626c3f8c31a621ecb9492c6ad87495e2aa49ce70bd25a6249b93528634c2b85f95e266ab94f2b639d2b05fa4e014cb712a11c488bd594ab9732764b43f97e6c45296329265c1b85705e54c4687b26a9990f0898991164ed270f646c3887f11a48c8194b2b65249f10f2cc9587914320c518cd15e39d471131861bd17))))))))
(br 94
(br 116
(k 8 31 0xde28ea791329ca289531c4e88d9624ac26a6395e20c2b49e9971175ac5289528a8f858853c7728a8f8832ae51cab0c718c5984dc908751424cc632fc2ea294a298f05e2751f0a7484398bf26c26a8f829d1f27a389461212365787143c4cc878bf15e31c898952dc53c9e95907e4d4da99f2e656ca186f07747ca693b0be16c4189ba1e136ab8470ce1414dc8f9b508e2c4878672e6136aba4623e0a65395b28653d670a751c14e9198e0ee958ab86308e26c2d90f21204d47ca72bc29e4d97312313a9b96e13d1320eea7a6e31c8f86716e54cad95728e4ac6b09b2fccf)
(br 141
(br 115
(k 5 18 0x30c7b146534469632722b45f89521213a4c8859222ac6984a99a24657917)
(br 145
(k 5 15 0x20c45caf13265caf8a51862ac0ce6786f32e5387f13759c29e5dc3589929c419a326a59d272e622e5690f)
(br 133
(k 7 30 0x7510610609a9163a9390860d2a38a5214508950565f83aaa611c0532aeaa94723e538f614f2ee4c4b794d282459331621745288d1325686315e13a234d30e615e1d47f07558c10a4c92249c4dc4888b0c62345084f08b2643987130c0f6698830e61fc9996745c29c930afa3e45c2096315a244318d328c04f4cd371a617e678a724e1ccb709129e4f4b3)
(k 8 32 0x2143aa3e1665b8d912614c528b10d61371dccf15a5ac9992718620c23e3f84f4c3346938349472dc2dd410cf4e449d5309d11647c579b258c54cad07f28e5890f2fc17e30e388b11165387f16610a6988d12a23e498ab1152bc4885fa1e18ce18a090f1631669bb0a28251853a7a21ec08339390ea5b85982fca719e8fad614e4dd6706794ecb81bc1e51f05e2fc4994e2446793949c16749c2744186f0e62c5372fc388b30ee28c4998621e17e5051f15eb98958cf11f5dcb18ab16e2449ca660cf1dca38ab1462cca184716e84a6a028e3fa562c46188d724a494129a594278b187f53c49895ace256d98a7b3a2aca70a72b40e25383d8d6234a389592658c544b31565785dd2b11a4e45885114211c558835cc0fe53a6616e878348af12b11a498b10a750429d6508e126b194713743c43c7333d17))))
(br 91
(br 171
(k 7 25 0x9b8292be50d3508a4ec989152822b429899a2e2cc2bc37a26122454569412fc639091ce18ea390310922654cad891a822fca391743c29c8797112a5cca789b0e64e45684ea664c88b8a728e2b44ca1609b49c8a8ada2e40c4e4a728e48ccf)
(br 161
(k 6 30 0x1130b611ca088522c1985f09e0cf14c9a9412d68a8c70fe4f44d84316628d0b0ce40c90867a462bcaf93b0de2724cc8992d53c53c569552724cc458bf49c73909)
(k 8 30 0x4cc4d951262514bf89bae226453cb889b42c14f42c7544c3f8454899592f212c3986328a5ac9889b22c4c86f2fc1fcb321212722e459350fe2cc6c94e15a2fc9e9711552bc6708b1360ea53a4221663845c530e634c989212b22344c97333c4c44dd1750410b4d46c94719e938d315a424a5834d371368b84d5272e2a9896a7a216598a390b56c53c45d3714619e999452124f5730b992d42cb893d2ce56c63a2627a27a938cf5641b2a2a622e29081644d2262444292150539096a2603a94e52ca3a9e61c274bf0ce2cabc8ad19e938859b22fe8a95f0de42575045d4d19e9b95343c4dd031ce14654cd496724222a939731554f45694f1173648192d4ec262a79150ce17c568a389b3644c845a1642426d330d60ad59c51d372265c4a994129c53ccf10b39d23)))
(br 135
(k 5 23 0x1552644895f15624c5989b0cf4d44d56f0f244c5295b4e43a8cd13928c9e84da2a3649189d)
(br 86
(br 73
(k 5 17 0x11f11f05a54d57d1712a4683d9465cc618d30a74ac42c8f9364ec2d89c9561163b883)
(br 161
(k 8 29 0x1132ae5394130a254528831464541451461c4a72ee5a45786312a4551f48c9889b820d1f42ca29312c6b28bfab24ac42d4d2a62161512d29195530ac38b4a6e2942995b11f40c558a312aa3829d1f19c0a89160f257a16624b295947d4f05b1624c857a7603ca6e15ca714a19c558950af2448185588e023e8994918e538530c6859312b25349095322a458ab14a3a8d91a655c9597e28e31c4f05fa16618638771365dca78574cc47c47c139622446c8571361ec1f933146938578d324e28ce7)
(k 8 26 0x27222e578630e24f49992714505152325644d5f1172bc1a8991172149395318628c41a9a22e4d8a8aaa47c534a893d2d6a089c94a538bf026ea691659ca797f2460ee9391729c1ed1f0bf20c398538552645542154d24431ca509397e31c950831166181f82891f31c9b0a71375342b0d90af29ca6aae0fa0f25388328d0b14d13257c3a8a50e22348b87715e08f9a61c4469032462946726e53c8b87715e458a34ec0f28b895831a465789ba6620c5f89190b55c57d2112b49c2c65f8af24226d9d15615f45c938ab1064cd5b0af13c264558a34ec31d134542be54495a9a49c588990ce254488bf10b47ce7)))
(br 163
(k 7 29 0x57a3e1271864cc9926a6149b90322e17e8586b22624c558b3103146538cd1130ce578638a70aa146428cf04a3b8b98ea14e6ca72104142b592712a9e83c8af48c2bce70e711f2bc14cc72ae524ac94d26248428d0307223e2a8baaf224cb295512a1d44e93d1b24cc8a92322e44c469220b148d2b)
(k 8 30 0x9a89b2764ac244e724e21610614f4d50b29a50453aa21545288510b11f164528c24c490867a560a72145294614e9982505390a23442cbf15e25463962058a164249924430c998ce0b129c42d270a6484b99091864ac75028c9b42c4d55109a44c4685510b06f14652d1f2bc528cf26607e6385898615e57caca6225631c428a50f20fe8986b0ee30c598ab15e1d57345c2643a9ce0af33c8b8c3266121264938af18e8f88b9661d428ce72069d8678af26230c3b829d5515447cc70c74cc228e70ea2147114d14e40c858633649ea721350a312a33c9989110b1d433c851568b9032424ec5f8e71b24f53958c4ad23)))))))
(br 88
(br 116
(k 7 27 0x6b53cb994715a24433c852060fc2793922e4ac499131562cc5191b23e14e5789f02146350cbf0cf2464d8919171262465687b0e628c3389b2a64ec4e8a097e2bc4a8a798e0ae0fa8f9174ac48d4d1654545b9a617e878bb)
(br 141
(br 115
(k 5 20 0x1ca162dca18a3aca5743188d0fe25a4e949147424a88a398626a9e84fa46216a683fa2e0a6578a3)
(br 139
(k 7 21 0x99a5620c498b30d930c2566c94e14f29c910cf2648583199a11a2163a8830de0bc448cd0e6164488ab1261744e9a614e518678ab5cc274698a322a244338a70890de2cccd2dc2ac4587f1262cc5b92a11a14e6989916e18c9195e10a07b12b4541c84517c3654f2165385387955434c8312a43cad)
(br 133
(k 7 40 0x5c4aa99522a4d4b59410a2524a68a50fa2842c83a90617416e2f8a52ae568992e654cb194726650c6c8939862743987b12a26e24409e3a8ad11251c5b94a16e4a83f0b726429c2b2fc47c930ad16e51829c831fc0e45287f27c1444c94d2cc30c2dcbf23c264af0c617e14a2641fc8b23e23c6c89d15e3a94113e58ccf)
(k 8 30 0x2949a8a31665b89e83915d1ad370c324c3655708996e6684d44a96e334498a31564ac264b351c16e61a2a0d650c26a5b93a1ec558a11b2334498a3256234a78b349c51c9e86c91a5385cc898952dc9f26626a2342e61ac2580321e4e49588f2865f9472261cc3d88d12628c4f8ab1fc4cca726e50452a3e186334631132bc09da865f92b51c8c8730c647cb994f11e4dc4ed270a758ccf1370554bf4dc3f97533a254559a5272424618931662be5194d13a2bd351552dca989e8bf0de30e679392762543da4e2b4a79a60b71321fd273361143657f1474549a86313a1bc5288f13e2542244f87f13a2549a9730ce678af2c643d23))))
(br 156
(br 133
(k 8 28 0x1163345d8c705351c5f94d14e30c4b453c639272f255d7104698e34c950a724e5e43095730abe88faaa114a68c326624c6c95a06994e3a8cd17649c368911363644989f12a30c2704b48191618c449571063344685f11e1143089b1b23a87317618e998c311c24c5689511f514578b345c1154107922e4cc3089b1265044a8911b21282b49511e0752b4a08c328e29a1b84f0de4d4469170fe23ca707517e1162346188f26a538910a734c508950de24c3f98e2cc578cf2140a715a4658933e29e8b8a11361342b4a7a8e668631b22bc3c8b317630c4794623e34ca3927136464a784197e2ec999a70a745cbe85fa9a18e6184f0fe4d46794a1194b48b94529223c508d91225fc1125390a5bc23c4295a2bca38b304294e5f8568428d623c5994725430c1d48b2ae51c5193518e5285f8d927cb7)
(k 8 30 0x1064d45992b21230ca688511e23428c8f94e2944a8a89a626a43d4120613e5d855c6716e51c528d91a616e5399e28e47c5395e1751712543fa4e056ae23388f0fe8f88fb2a2f26792d20617695847a4216e47d3514a12a138370ae504b18a72fc0891832b49a94b17e2144f8af4ec3091914e8f8a194f0e69389308e276a08a398658c08d2653b2c69984793523e5650308f29427693a9a106698b731c8993702aa8f9a64b4ad11e2dac28959462668c8a3a4e1bc4d9510d318631d3517611a214cf09a98e26c9502e26995a8f88f11f4649394d28e234998691424d45d8cf2942cc178fe23e1bc4792d2a21d49a87f36426456a1e10a2344b469085364a89551371664a89b88f2942264795a0f28789b0d32664dccf2dc2345d95e8b93d))
(br 161
(br 103
(k 3 4 0x4485354704342c75)
(k 8 30 0x1328f9270d318e484575232822ba48d150c746431d2d18626ca99672262b22fc5289b2ee23c1d447c5b1410c6429154dd0b01094e6c8504a7276ab84790b53c4dca996523253c518ab13619d030c32fe554a28ab11a46430c9939c29c91a9a17e9989da4e56822a4843d88d0be29c51a3e569412de55c11f2b5714b4a691321240c4b4e726630e938638e748c3f8b351c5553507512223c2f9572121ac7393313748c18725a9b97e59c919571335bc9e9210fe8588a8e714a4242c87f1a64b54108ca1639c3f93d2424cca390912c5fc73923226338ab90357c08b51d2722642d4f085a5a39c8493d28a4cc8aa6a0fe21639c9194f23cc72dc0e719c638570be5686b12d1ec4ec8d16617e4794d0e718e8c8a0a2618e919331864249a86f0fe5d82fc998ab14623c618d3136564a095a1bc8a91926a2829bac610623c48cc714e54ca694717e34c939092661bc3f9354ac246638d91562645f8bb0e723caf))
(br 91
(k 8 30 0x4c8b991545c9e889a8e2b4a989394f2fe44c5693342c44ca392726a6389aa6e39c2fd3b20628e9186c937226878878d926a14e9192d28e2fc8a89b98e34c43ccf5641d46c95b11a23c99848a6a5744c833a822944a8e703c91e63889a8e246579090af34c51ccf08b9b28786c8b319e56d3b014a6a5f8478668cf26ca088513e26e5693b0af39c214b328e2fd2d5c41d413a5f8479193650b0b22ccb996508b15a9d94117315a454358990f628c3f84d24e554538d314a26ca3a2e1670be56c9b8a749c45cad2825cc8c89b19c4ed211372842451311331c578e709d11e39c89a4606988b2b4d92824d42144d92242cb99570de2bc9d8a11ce31c5991323428e6c8a12822649d88511a48c284a733c1fc9a861a2e56c53d7328211e8c8a7a420c323c8d08b2944d8cf2462bc5191343c21e6c89d95a39c518b327d4d)
(k 7 24 0x28e364518bb14a58cab92b14511924e4acb193317c4648f45c4643f13a5444f8bd9514ec4648ba1e0d6464bf12b5040ce234558911462f89d2ae1ec419a624e2fc958c626610c4e8c1a4e52c909450bf3650b08513e23c5d92617e49c87a2618e2468592739c49c9b))))))
(br 82
(br 178
(br 115
(k 4 13 0x5448c98d13e29c8b8a6a3648cab8a0a8e49c908b7)
(br 103
(k 8 26 0x7711f2ac5f8d307f23c54c08c5391b15740cb893a23446d4312534cd29594d450c6988d6c429e81a820a746d2312313a1a6a1ac66742ce56c8c97f2c69d94126ea683a98e0b62fc29e928a72348c93e0ee11e4f88b0c6212468d324e04a4185f8a6464a6841a862464d84588f106b1893a6e134c112729a19cab8a794e1423a893912106478a7a364651701dd1f3042986329a50c3f8274c120c9b97611618c398770fe49cb19172822c6608bb42c45c53ca98d324e29a5397f21245c42d031d41d5232dc11a27634879274af8d3133524ab853a1256429e91a8a23e8a8a3a4229e27669a362466081e44529256535091a3e4d85b93b26ea984d93e2ece9)
(br 143
(k 8 32 0x4caaa5f93a5c4a184e8fe18c749a54d44d8a111a1844995923212613e4ea761828592315a2ac5982644544ea4a44ca59592424cc5089f2fc2388915a1354953b24613a3a4a70a7234969192165d84ed2722c0eaaa8a72162345592315a22c8f06128c06d0ae23ca72e6464bb9414d4ac8610570da9197f0a742c14e9a8fe26a93830a76698929571a646d090a38b628e1365393b4942b4d32120fe6082b9474d4bf8a3abe0fe4f89a9a526e57c6ed4355c9082ec6095a8598e055cad34c9d8b328e65cb693513a1a44c8bb0fe30451a4a23c7490b2321dd17)
(k 7 28 0x10a0ea638af84296e2b43087b2820f63c83a92731c564639410b43197e858216534d324aaa9570ce5045689e05597e8aa7626eb887490b4d449c3f2c609b8474d49094d2825391528a56c8191308342c4a88d0a72b4558b3116a386390b2c620c61a4614e29e63826a4e93322650c3d8c349cbf1a623c7f0bf12531c3b88f1d24f8a309b97e27cc10c70c742c4dd3b07e2344f9232ec4dc9308f0d329a8591503f98ea386190629e5d8a31d230517))))
(br 154
(br 138
(k 5 16 0x11f292674a099e34c74867a2e26e4ecc30a399e5b87497628c51c5f94d27c4acaba4e2ae878c7)
(br 168
(br 116
(k 4 7 0xa71364aca98b715311a67917)
(br 141
(k 6 19 0x33ca39490cf34cb390b1863469693b2d64246145f93b4cc2fcb703b93e59c4dcbf25665ca496316eb98538cf45c47ce712b2ce4dc47cbf24630c5ba1e28c2dcb3)
(br 146
(k 7 23 0xc747c13e4e963304a687122e03f35a49c9f26e0a6468a4a8e0da3586149f35a22c388aa306c488f93707745cbb96b18251d4133c31a67aa61165388194713e31c1164ea922ccb705c4c10e28f8a722e3489998612647cd319d372524c689b2722fcb511f1ec4cc614cf18947c2dc950691742d5411864c82fca0a3e43c8b8571861dc3c8b325624c4f94911a5d8a3)
(k 8 26 0x45c9383481449f067206678c70612fc9d98222427c5f8f634d1f04cc7122e6088fa1e2243a90916a22c698bf13a4d8e7067aaa5b8b311f4dc6245d95313e39c9b89ca4e5385d86999e47c3d8bf2c616e478e726e1066086093e85826d1f1ce34c8594616a17353c5f98329654cb190b30a9c8e72124cc55d1713949c5b8b326ea386091726e09f26ccf21e2fd4d04d0d209f4cc51c8b99e608679a62a63a9371661664b47f0bb272a686994619e31c890bf1576049d14e39d2b0a721e17e5b92b30c176117132ab99e22c5a9090eab89850fe22433d2b18623e9990b14e6a523))))
(br 78
(k 8 27 0xa3a3626c9d85711a6790326e42c9194f0692822d44688b16625660a3e19ecc94b0a745c26c2f0a791758ca3896a5647ca59061ec2fce702092b17e608750ba424618b314e39c9f095846c9f2d68f8c33044d8a3a9a2cd0f067a4e28e9b89f0f629a8b8d30673047392321e5b84f8e728e30c4194626621e47c47c8313322c58d17304d48850ea56423e4cc4598218d411ce2dc4c84f8f630c598ab94634c5384fa1650d9d04193708e50c5f87b304388890d61d4598e714e27cbb04c8a3169304a188791e23428d810121ec8b8d347c49d5b1694ac2fc93af62dc5383042e8a31a68f88321e4ad1b0a697e3c851ccf58c264bb0bb52c2aa6788d2ee256ab9230f61235a43d8711862cc5b93e58c2dd470bf13e23c9189b16630c5b9630f63383a94e52c5da662aa5cca390f24652cb487942525)
(br 198
(k 8 25 0x11f0a397e1a631c34c9ba4a8f8c319c22c8309b9266082fc958a713623c4588d9125654109a1824c893aa6678e7060a3e2d50f0608e21fc8787728e2568d87d18622c3d8b51062fc538b31ce49c9f0c10e25aca18b309947c9b8e713e25a304418f621e23849872182929761820e239ca19252eca30458c2858338892dc2060d6939172566783f11e1a445d6f0f60d66995f10b46c4f88588f2664dcc31ce25a2728587f18e58c818e72fc8782d469cd325a57cbf1164ac5588f2ee43c46ccf0ae27c388e747c1a68d8cf13218c3f87121639c931460fe28c2fc612ec750bf09f33c5b93325645ce9)
(br 150
(k 1 0 0x0)
(k 8 28 0x47c47c7b13329e85977092a3e8d863a561d24f885a2e28c5d8264cf236b185f98610a3885da1e16e7382ed491174e45b91b14622c67a8e22e40c45ccf1ce43d0904782d91f11e006ad89b11f20c850851c459937494128dda8a19e5b85bb4a18e47c69a1616f42c678bf13243c4f93746c2dc494d328e2fc61851d2b23e638e726ea1847c24d39154bb09f23e5191210a2168f84f11658c51ccf0cf45c2654f21e28cb51821a614e6384f93733c56d531531c422c699450da54c7f0b9926a68c309d8d333c4dca392b0d319e8da3e0cf47c8309c932178b1a0616a258b1a1e27c10a46c9989f14e26d3922c43cb722420d0b14618e2fc879170bf4ec3b91f1d25d842c8516e738c102a651c5f945694c2a725c49b8ce6a446c5b33a2cca688d8a71d424d6308f99e5350f08fa7281823e60a7217853860a3e24cbb0cf23e1c49f0cf2e645c9b90f28e29c8f8b50d250525069a3e5185d9ce08f3050b185a1))))))
(br 166
(br 115
(k 3 7 0x5e48493925649c5a91b)
(br 157
(k 7 20 0x5b91b28e15c8497e34cad88b11a45ca789598e11e4984e93e10654c15cbb15622a22a2b91b2fc2fd8312b5042341fd535bc49c15d371a622c558b756c0fe9591e21e4f855a862de46d4f12b1b74dc8d92716e2fd4733c1a65f85f93a4ac2190922e59cad8c712627ca798624e236a7a662324ac9993722e34c4796611627c264bb11e0fa469330c145c45d4716e30ca1)
(k 8 32 0x13323d7317667cb797b1a6464a785d9428b85b13a24645ca987f2826d4aa93909a5e44e91514e31c2591b0ce57ca78a9a921d42b99e2461362ec558a328a52caf94f1661ec61a2e878504cf27c31c4f94951c54c3d8c313e29c4e973132234a896e2fc31c304bb2aa51c908a38c7524498a30bf1265689f42c1dc5f8a3942216638304a133c5194b132938525150699435244ca6622e504cf11722a878a10cf68425631c6093316e8b8ad6045f851c3052719e5554928a2f29c9a1132504182568cf13228c5b94b30e674ad945272464d0a6e14e49a164284543a88a95a6388310b27ca390f11b256156478752a627c8783ba6e10aa48274771064d8a9abe2469383ba1622e6384f91711a2145383a98e5088b88ba1e49c538c723627c9333c51899847a1631c5b95b03e0bc23c930b75441f9a621e256679762fd57)))
(br 160
(br 115
(k 4 10 0x31c0a44ecad34c4ca3e13285885aae48c5b917)
(br 139
(k 7 27 0xcf1510a734c29c9b09b1fc4790630c3d855c44a7234cc70478a733c4b0c70538fe4c94910aa3847d250a751c9d13914eaf833c958d316a22c558c309a2cc358410ee2244e9a52da29c674cc3043d8c72921dcbb01f8d312657c17a3e23c9994918226cad1332dc0fe638569a633c5d95f45451823d5743c14e9c8b718e8584b54f19e43d1b)
(k 8 32 0x93156274dd94f16623c41951167132bb89f4ed1f05f96f33c4f89b40c2fc4d95b29e9b8418bb13e4e45592d13624cad0bb1ec34ca194913a28619e69a4a544c28b317e53d7f0ad0cf25aa195130e276929374ac13e63ad644c518a897743c2ec50c4d84f91e264ad99e24c699551464e45faae21e48c5d96b12655c34ccf25a27d150a799e43c9c91325650c34cbf46c454b711f0834dc3f87b14631c56820d8f2c6454919211164c8b712685818f5c4ad0f620c5fa3e5dc3f89f31a58caa8cf1374e450d2b17109442d210ad5ac8d8b729c2fc4f842c225431a68f8a725a5696313a26e8d85399e30e95913143454518b721eaf818e272608ce34cb586389d982479370f626d1f22a4b4818b32264ac5394316e2be85a6628603714e31d2347c2dd3711213c5986793e186958a304952331c1f90318228c498b72b447d1b2d62fc0bd5f09f32a2ed3911f43d47)))
(k 8 34 0x12d13b27258c9691312631a684499635ac3388313e43c8b14625a5d951047a6e43cc30a339c12708b47c96a72544c38a8a8611667a164649594e08f9a62eca390f2c6216678a5aa230c9da72272468a31ce8b842cb727415a8f8c319e918678a75e431c4ecb711f48c85a2a1b5146a888d10a6649593b30e58c8789f17e39c5389d22a464919492d42be699170c644c3b89516624c4795122a2acb88672c654c4c90f256216264558950fe43c8f88f11a6794328e14e1fc4990f28e6185aa7639c4f82643887b22eaa8aa95153cc28419ce22e9599d13b43c4f93a09d29c41a461391d43d92b0bf2d44f90f0ce48c5693b0b423c8c90b21e11e8f89f15a20c8991618651a3614f33ca38bb2562765f8b7272246bb89f22e54ce9)))))
(br 76
(br 160
(br 115
(k 5 14 0x272216a18a18633125fcb596728a4251f1474ac2dd6512b5348b8c3)
(br 90
(k 7 24 0xaa82a89ba762868f90b0e6d699e2b42ec339332761dcbf1361571124ccbf18c28e33ad60ce2fc8793e13730651c4d91518658cabb5a5349985da166385fa2648c5fc5d91b2ae1dc554cf45c19e1364dcb597f2be2bc8991531dad26653431d0b16614c31c770cf43c048ad2764982bd3924a4c49991340c16c459170d61dc33c930832ac4f89b21e28c8d99a17e24ce9)
(br 102
(k 8 23 0x216228318450a71dc0a863a561364f96511b2dd350c724c23d2d1254ec15a3388b18246cb992d02a4ecb28bb0cf2dc17cc745c47c6f0bb43c26a46c9b8cf29c99844a1618e4d90f0c64282149121e14e8f92b11e31c5d89f07a09a2884286920c23e20d3554426a3f84f96e26c8583d2ca2ec1505d51456aaa28e24c8994b1561bc4d8ad27657ca7867a6e27c29e928858674d4a184d25611e6091b0a74dc494ad47c224114cf0964282d88fa6a24a3083d27644c9089b2be12b495371350e48b826a8f93b494349631444952d2f21bc9990b31c19cb708fa6a4ed0f04f84199e29c8ba6a2b43887f05b2dc3786327455)
(k 8 26 0x5c51b10617e3f88f98248c99847cbf42c47c678a39824cc91a8623650c0905ba6e618154672ec304a313b2169089d8aaa6e4ac989332460254d08319e7487491f4942bc5b87f0a61a42a94f11e1c4598a32c645c8585797627c618930bf16e878ba10333cae96508998e44931236044a38b289a09a4288b21e27640ca28a72362dc87ad61062364fa1618c358c304d2444ac74874a4a4e86785e49a93728e3389a8ee43d1f0a653c28667a560856b49d04489b47c3190b26e1dc8311f024c10c70c747c748cf4cc47cb982e98253cae826e11f31c5d4948582ea2e4490f25a1642bc538a65e445c9d0af53c5509a0aa135392b24840e976226564af935216244b190f13630c8da2a46856c1551531c8d88b12227431caf14742c6155f053106aa8919560d44f89d90b2fc5359d12513942d451360c742cb721e2b249463a2e1392369b986136498929154b4ad))))
(br 154
(br 102
(k 8 26 0x4e51f13e5389b11f42c5d85390b24626c2ec8331c4e54307b22c24d5f08fa722ec4f8ce206d281ecc74dc13e8f91e28eb182ec3b94747c9d04f88f1268f86346c40c4f97326246c3192528c232539560a72161bca7a7246c46c378f68b83382293a6089b95f157122a789f2724ec4796e09f47c8b8a326e46cb504dca3aa6ab93b2b262420d6528a4b49c89d93e2a6a192301dd4f49429a0613a3049ca3e14f17355d3932e2ed0b0b5a168c82d91f0e22245550b13e2ac8ca3608a4dc9c96e67851c7b1192564f87f2a62dd0f)
(br 90
(k 7 22 0x9b022c9d2fc8aa3e26e4987111a42c3b83588c8551ec4288d1161345f90308d47c858268bf24e51d391552564f88191f5ac5584988d20ccf02ae2a8f6234918ce5bc5994f21643c819760aa26c2cd1f2168b82ed1f0de1dc2fd0b1822744988d22e318999861061d4106818f624caf86f09b8ee5789b0d223e9988f97e2e6624ad87e0ea988aa93e30c2fcad93717640c3ba16454c7)
(br 70
(k 8 30 0x11f08c91e4b43b89b272534c711f2745996304199e9b90b0c745c31d470c72144888b14721645c9b94f24a2746095e09b95e274458c708f27ccf11219c4ac8fa8e07746caf89b112464b795b3566744f92d2063a4a712b45c59827cc14cc4ac7489a24485b2e2a23a4489592624dc3a5171124651511b13e618478910ce1fc1b9331121125389b13e11e9c8b32dc494958b316e2244d8c713e3044193949c13a8f89291f33d0f063a3e0b66784f94b2be1cc9896315643c5b88f40c968b322a2441349b23213620c299160b733c4e4c7182274855ac31c8f8c604a9121bc6388301ac9f2240c84512a1f4a38590de02c4184d1551f2de1bb47ccf29a14e8582da562bc47d170a72cc45c9d8a615149467945186534b590b09a45c2992b4dc4e445d512864dc1c89d4b447c8ba1e454bb)
(br 78
(k 8 28 0x20cbb04f8832664c457a4a6796506b14e54c5990f2ce53c3782706e1c49394d15e2d82a95314e17819d2524e19e539150a22984cd2550c33c0aa678a620d1b10f1a447c7f0a742c318609462dc13746ccf08a1825b88a8de42c7705b2062dcc31430a394e1dc5315e42c609092e22869687f05627c819310c632e4948d9474cc46c4ccab93e1dc489470fe42caca3e23e08a30d334ac46c8309ba0606620cc125a42cbb027c5540c3f8690a630d0f0a8a6e29cac8c30d21dc46d47216b188792b454bf)
(k 8 38 0x9b82981bb2665d82f096114a18b61a43988b09a8f9152364492d11e42c5522e17e678858de2141ac1545b2bc5187706917e16c8596e22e0de2a8771462ec6105da1628c751310752fc4dc5122a4d86789b17623c33cc728e42c518288eeb1806e5d8b65982a95507b2ec5988f03742c3b9061194dc1ec8322a114458bb0b642c5188b95e2cc93085a3e26c938932464ec8188f15e33c8782f14645cb28b713954c4ad1b24a3f858c19cbb136679560672fc45c3d97645463)))))
(br 68
(k 1 0 0x0)
(br 166
(br 115
(k 4 6 0x569761769c88597e2ea93893)
(br 133
(k 7 17 0x8d15e679470aba6e6383ba4e18e33d6509b19e5383b8fa45433c4f93a28ca1815ecb91a5ac8991519e5546089f2dc0639132356529e2d4ab91b24248caf2b44841375948546c938a110627c5d9631824e4484c72fc2bc93)
(k 8 25 0x4840ee91a8e2324dccf0cf26cad84e96619e3045d9471512fca186192313e26cc74ac4dca396557c26e678c31062ccb384dccf51d1b12b15a898928c715a53847826e31c609250ba26d652decb95715e918bb2724ac29d132b643c5f8ad53c2b43f92624a10a678ab21e234568a58ee0c356490afe256ad85fa6e16ea88b78c628c50cc72462aa5089b16615a4994f14e44d2713b13b33c5d915061a4e53cbf2b62cca191325624d330b293b266679551462cc6191311e2d449919060a763f86795e2b42bc8995722a4ac2353b21e1fc288c319e1ac418b52ec11e07f33d25544a789b16e1763a955266176b28b310a44c49942095aa2464bb27257c9389b21220c48955266454678851862dc5189d0af1dc8d89329d17)))
(br 116
(k 4 11 0x14724627c5394f21e33c8b84e8bb1c49b8b7)
(br 93
(k 6 15 0x90a7625a12a22e3a91a13e33c9696315e8582d51f2424ac3389f2fd390af48c47cd3a3222e878a309c96a2b420c3939c08d4ed1f4544549d)
(br 81
(k 5 21 0xb1a1639c8c9312ca544a994325648ca386312a1570fe8596e4ec47c9f16a43c57915)
(k 8 27 0x26e32a14f5d440cb996a216498b347c2b4a711719ec282dd375148785ad1f206938b189329e4c53b4e44dd6513a45453c4e4a7a765148996326e61cb389ca4ea18a182699e9583588f822d1f24e8588f95e58c56d2b15a3a96514e454bc89d28eaa84e45fa4ea98335392c62bc8a89c95a2746b49ca765e4b2a4222a11f28ea186b13e45c879272424ec50d152b451ccf48c2d64689d15f4ecc3143272738a393936a53c958c6a3e28ea88610aa8711d42a88526e2ccb1815072184bc97d11a8b89d18d59455ce722a48d2d053a3e49c9da3212130c6789697328626e98847d4f25a5cc61a7227450d6713939d0b15316f14c568af16630c5b8934ec2d4ae96b2c62cc898932ae29c579732564c46791745424c15a96a164ac8a88ba8e2bc5a90f12d2d68f91354428e8f92124e30c9888f15e43c2dccf0bf454a98b32264ad9b0c624e4dc6189399e58c878e72568c8618cf48d1b))))))))
(br 70
(br 154
(br 115
(k 3 5 0x8d91f1762124e8c7)
(br 116
(k 6 16 0x23ed2a56182388771560ee4f96d095156a788b8cf58c14e678a619e4d84f89199ea689993b28e5b8538a399e9b8b3)
(br 96
(k 8 33 0xa622e11e8f85d8265788313a34c9990b16a11f14d21e214818b508a16ab1881a864249d08246410f0c4bb4ac028aa7142253908308324c1315e6784e4cf27a50c459330fe4ac1763b97d20d4703c88f19c5f09c97616c4590b11e4cc0b657a3e4f43f8d30a24a91b1861ac275270770af12a8b8ab08e15caf9472164cc9396608533c3b86b26649c8f8af26c2cc2cc8786f28e2549e8632bc8588b1864cc5a8830d62744b03589b26e5349e87f2c63384a99e42c26c9588f20cc70672dc13a8f8c71362bc504b58c3212494931252d626ca68b72c642ca3a6623e5d808a7229e51c9385a98147c3592d23220c4d88b0f26780b57122419e8faca23e23c448bb2ac47c5b85aa3656c4cd2b0b751c2dd5f2162ec578ab2cc9f)
(br 91
(k 6 28 0x1220d934c42a7245449d5330265c9e91926230c928afa3648ca186ca6e40ca712a19e578578d926c454c706c8774dd0f0d32665cc9b89509650ca393b13a3589b8cf18e34c8f061a8e1868793e13e1dcb3)
(k 8 32 0x5784ad5126626e9390313947ccf0d3224988af8532322bc2be5052b22e51c0af24c4e8ea504d18730ba1c53709b93ab992313761c2bd9d11f46429aa39732accf06725429c5589623e3f84dcaf87f2e24ecb3909214a1895a3e2544ad73156224b59a609b8af2be298d323e1fd2b11f4f4ce9870d31a48c8951561b2b199b0964786988f2d6418959668d88f86795667c4a8b31171565797613a40ca18bb0be1bcc311f2562bca398e2724cc4cc9d9770961d43794b33634c5592310a4ac4a8b323c3485995e0bb14e479432ca2743d88347c33d3726230c4cd4713949d4f06c94e30c8c94313a47c9105596314f29d251b257c8490b29a2129c8b30de30c9f07b040c8faa22553735e13cb69092725042092b3062148c96f0a24786ca7a01d492b2e4e8af2d640c5d8831eccf15617645cb69532c6144a694753c2ecb322a26d0f)))))
(br 74
(k 1 0 0x0)
(br 115
(k 4 7 0x2464ac9d94718e45c2bcbb)
(br 160
(br 139
(k 8 29 0x2ec958c1166a295f0de2444186b0fe43cbf84dc958b316e5e4bfa8a134449312ba5cc418c32721ac8f13616e638568891662ac5da661452ac5b9650ce6784293947c15e2b5390ee33cc097f29a2ec358b32b2214b509b9230e45b891256224a38ab91f1769c8b529c5942150f27427433ca794e2d42dcc310623c33cc10af54444a3618e1a6539d212323c9b93b04652c18267a3e51c3c91302a2cc5683aa4497617cb28a7077274679312365785398e19e5e4850c70a895e51c638ad16a5d97313a46c42af618e4ac9b0bb30c11eab89b10a1fd0f0cf1a414e5696334c33cb749451cb181769295a564a72362365b89ba1e26d15)
(br 135
(k 6 19 0x12548c5a8930ab8932725ac8d92b3122cd1f0832ec494cf30455d3b04e99e51c4da6e24a5b82b4bb2562cc9bb0a1768a89d91530c6155f)
(k 8 27 0x10a7493913e3049886324a1fc8d89ba1615e286236a79672a29188926210aab8b52b64cc1dc9f20613e858a2a72678999470c62751313745451cab08f2ec2466793d28e29d2b09b2564980a646d250ce40c99891a8656c3d91516e6796b2729686792b1934cc5a96732a4c4ab8b728a15a8a8b32264b55f04e52516a4f4c489333cb995d08f46caf86b08f27ca28ad2a216e8a8b32669d82a2918229122d426d6d2ba4f4c10bb19e26d430bb5ac4e8a3a362364256505a95a48c4e8672ca2145598929c2140ee6994f206539392a25745946f32a1f44f9d21230bb19e1c4c7aa21fc448b316a24c50d3b1dc1125b4a59672422a85f2363384ec894dc19ea888b0fe50c9b8b31ac33d472f613a6989c8bb28e638224af2b42244b45595a4849c91b29c33c3788915a4da4a18e48c27cbb4544e433d4328e1bc4788531246c539954ad1f12316e4ecc3)))
(br 139
(br 99
(k 5 14 0x136498ad0cf53ca887f13915a45444d4729e5784d8ad4cc26c4d12b4ec5d85b9421768c851)
(br 40
(k 5 14 0xb72362ac8c87529e6c877095a2a8789d24a26cb98b5)
(br 90
(k 5 15 0x9193329e30c7715620c2b46794e2ccc08e918244c5d89b)
(br 66
(k 7 21 0x1232661acb988f21e11e13329c478be43cad1866c83f93a21e50887b0224c9d826cb72bc5648a97915751ca79712768d83629cb0ad28a293342420c579a521e6085c4ad13714ea38932762cc4d84515e4644186f11e58c848c119eb28454b299e51d25)
(k 8 29 0x210910afa565cc8c9312260b2564d924626caf045872a795a29ebf82a8de0c323c4d8b343c29c6c8d61821a66c89b23214e9189333a49ca7981266c28aca7211e3f847a362747489d852cad29e6c8c113a5b85b8304858d90b226db914ea28e921e4e44d09b2ae26e8d9731b24e4b294f33c09a608d92845a4a285d85cd3733c5394f0e426c33d894c41a88aaca19ea393b49405696e44c87847a5630424a2c86caee1bc9c94b29e5d9095142ed5b26626c859731452e62a29d8d30b72bc8584eaca134999391b219ccf2322aae207b46c538878b3a4a4795908f514899191361b253c4da720bb26e5cc6990b1594543c9132bc398c4a1e22c4d95a3a475)))))
(br 133
(k 7 28 0x2b437ae21e4228830b709ba9e1fc3e8268792264645d9430fa1ec9c89f18e53ae217131c8f12626e5795f1d430c37b422e667820c853042dc99a2a18c5c43f86f1064e45d96329e51c4f8cf1b21084f8ad2d44dc42853a8e4e433d73165284498b52c62bd1b0b70d315a3a8931362cc4187f13e51c619632862ec28e919212326388d91e15e3185399e455590d911e31c51)
(br 145
(k 8 32 0xbb33631c4d85f1226b4558a72be2d45691510a3369581c95e1fc46c9f2c6342618d911349c31c578e918226e3186b15a20c5589f0c144c595270c730c3c8bb0853642bc17d3719e104568792dd4709ba5658c568b754c2ded091317633ca393b43c43c27cd955c09f26e4c5331063045aa9e5e43c8310479371822ac5a8ee2d9670fe50c33d5105398ea39130e94ac578a397345426d2721e12533cbb13b17629cad01d5475a4609811475fc4d88aa562dc618092665e49d90f2142dc879b222a46c93a320c751c9b8bb24a28b120de06f28e285370d30de2d4a38c71869394e1b24f89295e14e41848ae613e8986c91b2e62bc608fe4ec24a5b93a15e4792b0d943c304bb039125274305510a114e748a3af629e698999364644dcb727a16e26c538671d48d85b9b249c8799eb886c94313629ec09452262bcb993b2c64ac1b25b8c74dc3650f11e2ec29c8d94f33d59)
(k 7 25 0x9d0749254accf1561254dcaf13b23c9891913749cb2841ad60ce618499163645b9090cf15e8d86c8aba36484698c72562ecaf94524ea789584ed2524246c9389f53d3308315e2769b8ab11e57d430494c32324243ea762d4608bb2cc53c3b94e2664d913))))))))
(br 116
(k 3 3 0xe245c29d37)
(br 91
(k 8 25 0x13a0772753724e28c448ab13610a53853a861892752d092464388858bf39c45d090cf40c49c9688b14e46c6393318642453d17053a6ea187131a454910a727c12a9b84923240c6390910a33d7505acbf46c279090fe28c4f8af26253c9995724e33c818c722ea3826ccf17e9c81bd4f22e40c618a321287865453ca7146858b8b7657c2d89d0d95d4228e711e4ec0a5372062ea9184cd6f46c4dd430e727c4dd4714f43ccd067854ccf06b23d510fe51c40ca724624e9994314f56c1ec9f11734c9d1124e525)
(br 141
(k 8 28 0x266678a733a5d4a685d0e21fc9391728e2449593a28c23caf2a614e59c9591f0d220c8c88f946254cd0a343c2326c8930fa20c9394715e33c668a727c22e27ccd1a6739091150fe39c6987390b28e1fca70c613c9c8c1a1e22c2f87d1262444f9332321dc449862564dc3491f0c620c4e90f17e27c5796a2562be05a8aa9b89bae667857a16b899d0d225ac387f13723c4889f23207727c5792328e45d0f24e13a2bd1f03e93e4a85794624a49c831a639c29c9984709a14ca188526e1e4448d30fe23c654af12a5f829cc0a56848539863d829d1f16739c848b524e45cab)
(k 7 30 0x254539431862741272fc9191f0a21a433c8322e1ec3894b13329c24e5f97326e58ca5a8e1e4498a595e10a8789590f206849312a2081aaa4accf21217e60c51a1e2bc5393323c9d0a78bf106478471121e4458a71861fca39270b62bc3d93e13e63833c1549f09e2bc3d8c314e4792b0c6224bb49428c7385b10a1c4a69561263644d8c717e42c31c31d1f2be2fca690f19e3d89d12230c17c9f0a221e5d96a1b2275590d32c62727389d26e43ccd))))))))))))
(br 116
(br 96
(br 103
(k 8 24 0x276a78712b62c44391d1128f95f0d62dc47c5094f16e4d45191b4dc2aea787f16ea184991f51c0ca8f90626a2c48295b0be4e4a688323a54caf9360c61363c8b117a604a28bb2aa2154113523622c638b72ce50ca79455ac4dc136b5a3e878a48b70ae17cbf9770fe4ac2d9370ce1ec47c9310e13a5d84718e09b12b24c7723e136528bb07710e68cc885b2fe524ad8950fe464b7284af895a8e2c53314f29220ca3a120854cc1d879102224269452124d43e96d09d10a2848492b0691f4a51061ec5889b13e17cbf)
(k 8 24 0x5f90f2465890517a2bc8e92d26a59443c5891621c29e878de1624988e97608d2262ec4e8d3504b585da6a1fc2d48724615d1f51d0a28b523a2054127c2f48e841a822fc6f05895e44ca08ad31e1c4b58a113aa393713516a474a50a08ee53c9195f0be20c358b113a21c9b9168f88ea1201785a8e22c5411471141c46f1062f2358bb05f1fc59dbb31e8f88f93a15e8493d26ead847c58d41292534a595e46cb292325a2b45091d11d4d49b8b321e21c4189d45c09d16e2ec96a6e5f8bd26a2ac3f94922e2c44688b0e256c4a89b0be4ac49a6614244c8b88317e27cc7))
(br 94
(br 103
(k 8 31 0x48c4f428e9bb2e614bf9392222668d82dc8b0f225a638af1465ac5282f2aa08d46c9c8e24449aa9e09b8eecba4232e8e94e13326e53ace29e318bca7629e2088d8ca5ccad84a94315e95851ca720c14e5b853a6a5f8508bf2422ee8d91d24622c7f0a492d28250d8128a5ac5295526a444ad9571464e43f8af2564d80c63b93628c538b284294e23a4a91a12a38829d5f1e426ca50a50c6276b2aa2286a283884d9462bca28a54d450cbb17e8f8c288e97e26d0f)
(br 143
(k 8 24 0xf23a88515e1161d41e4852343282bc4524c234a31792b42749e9392660dc9b11b2725289e97951426c2f07510a594889331422949da4213a0f6274a72fc15e4d96a14509b5e45689915e2d44694e2845945a97e16a17aa21362fc8e893146c784e8a310a2b45a88d12a1624184a93627a378470ea15a499331163184e93d14a099b6a5a8275855b44a83fb2a10a3b8791592948e94e3884a857ada0ee4d96b09d17eaba1e14214e4a9761510ea4f4a73122645d8951062348ea6a26a44c3c89914a18c508651461dc5d89532e5cc8b90f1432b537)
(k 8 33 0xa64b4b389716e28d47116274a727240c2fc14e5fa6e9089ba6a14f234aa8a528a5245188b1332dc9c9352de5fd5112625aad9112764ac8e8a0a3620c31d1316614f31c3586716e2740a656c2394b51c7f16628c459732ce2664b89ca2620c95a2e146256a784b8531fc214b317e2563196207b2644e89b92a1623f8b32ec0bf2dc5a87b14656c9185398e46c8b89325622c9aa6e1fc898831663781165b853aa24d48ea6e2745f9432562423f89b9262ec5991b4f416259c8991d16e2b495a2e5788d91d24248caf8909762fd0f09592e44c3886f15529c8e8959330e2475672ae514a793516e2cc6bc4a8832e648c8996729e43c9d0ee54c9094317e4f49b)))
(br 139
(k 7 30 0x2262b412b2224791331c2bc5aaa22ac44cb712b51c8784dc9598e23d4f13314c519620a4aca5c43ea660fca69410aa24c2665690a4949a9150de2d48895715e2a22d54f14744cb394e08d1fc4291926a2ac698ad20c5289d0ee26c8f8b3)
(br 89
(k 5 24 0x13b464428af2ae524378712824e49091b22a51c969252be26c9593511a29ca1913)
(br 90
(k 8 37 0x11f01ed1f2065f8c62b4a48851224f447d1508e2ac518a392e10e888a1126254444a70a748c14a8fa3623e5889aa5612a18c6f04b97eaf95305fa065cc9d8a31262224d43493b0b617c2b8910c659c398a315624c4586f1328f8ac87b21c4b8588975dcc494d4644642225388b22a2644398e38853ca72342845f93e13e2244ba1e13547c4e8930e22348795e17e26e8c96e23e494888851262bcaf91b0c64544692b44c132294bb88522a2568c94b2922c451c9a9574ec568912065f8a08de274bf8970bf28618c58881a3217e3389d0de284ada6e17e2f88b1462ac46c9f14d43c4987108e234830b12224d49991520a58ca695325617c9b)
(br 154
(k 1 0 0x0)
(br 135
(k 5 25 0x2642b6569574ecbd94928e5042ed4f2464f44293913a4244dcb72261bc4595f0a0a3e4696d0e21624d925)
(br 87
(k 5 16 0x29c29ca088f15a0ca454bf0cf2942fc679321c42b4a10de22d1f18e2dc89925)
(br 91
(k 7 22 0x9183594a11634c2c51925a162a98698bb13a5387714550437a6e25a82822ccf234266162504992aa41437a6e6385f92351c29d57063a8e89836a2228e90809d2b45387712a999425649c9452e644ca088b2768e867a2a49428c9b)
(br 78
(k 6 28 0xce34c8f855212264bf0fe56ca78950f623445812a40d5721222c3f8972c49b14623e0e69b8552f62546991e1dc4386f1262ac538bb13e44c92871)
(k 8 31 0x4753728255caf86311d47c23e5287b0c256c8a9a622c49820c15334c8512e51ca887b18e5249690329c4ca6e08529c8d048a6e234444c753c11933c8d92d4dc9d9030c64548b0850e613708a6548d87b272234a7294a386347c8985444591b23e9b8cf0cf19c8f126588428a10ca2943e9461691330ac83c8aa5392d2768f8b110325c514c70ae8c8db9371461dc4989711c07e15d1953c29d5b08755c47d4915951ca09132b4bb051c8d33c4989111634c5d853a3e0bc7f0e20a533c9b08f8450b624cab88d2be244528a32b451d1511625c9c9412aa494388d310a55829cbf24a1c44d87f12222c3b8cf27c22c55447c2329b92d29c4c96b2a6554cf06798ea782b22a51c16ca78fe44c25c6312224c11e6795913254cab94705624c3197612e31c9f2c414e54c8185b12651cb111a25c9587f22623c438770aa1e44894a29e4d88fa2228c5592a26e2ed05)))))))))))
(br 95
(br 118
(k 1 0 0x0)
(br 108
(br 115
(k 1 0 0x0)
(br 135
(br 130
(k 7 26 0x1491324dc6194f2ae58446c8924e26a0f618c2e8812cad48392561d4a49814945447f23a2442549292132a4f48e94927446c4104ca6a24a4e8af1763284d48511c4d41fc9293a4784c83fa36a684f88f1644f4a10991392149b08996a2c24e89ca4a60c9a831a422365982a96d13e4c90309d09d30c3d93913e9382751b2264884c97a5b88d92708f4dc7d)
(br 74
(k 6 27 0x9292b1548f94f19e23eca89b4d41556d0f644c26c299130f6a987722a4c83d91e15c3f84713a2842644c4b522a5e49397a26a49cac9621f456919)
(k 8 32 0x1371472a652c909865248996d0c64ac939792c2574ab8a382e8c310a6243a87f09baca30c28947194b697924e8e949256535250755640b28d8652ae18cb105b90a4085b97a4e82365ba76224ab92553c3093909baae454218772c252419e4ba4a46c2a88e93a5342dc4d10614c25cbd166236588af2d4244928f613746c4488302d4632249881e52512e244b32b22c6b0806b1949d494ac9152da46cb70a893a8184f8939372d48305517c28e9296d4e42d42a83296e42846c9d1d416546c5bb522c4bd1310e53509d26a4843d92553416e269250be3f9132640b524a9b84d11d2145594f2265249e89f09f2c4b711e1ec28e5ba721fc4594213d2a65a89f32a2acb096529a2445e85912528422c8111e58c898b126c13709749c819311129289c9162f51d1035741e55929e2443097b09ba4e4c892a362c4ad05f11d4dc9a91b2925b5190464751022f43f87b27a8e89923651c7d)))
(br 103
(br 91
(k 7 21 0x508858a784ca6aaa8ea2360ea93a0a20adb88589d19c14d3b0754442757f14326626650c9b81308e4c49d1272a2508a1b1664c9d91b2e610b274829a616a5897f47417c828b1125474539972ce5fc9b83b2e64ed4709d0a3939216a199b27664cc197346c34d270f22244786312c1330775cc9d4744789992e17c4d97f28e4e47302286f4745397126a2c49c8b517a4c503)
(br 136
(k 8 24 0x4cd4f13319c299772f62a22a2aa96527a5745bd3304eaee958b28ee2ec9c88750c5943db1e0febf8998b6a86858a2893a8624ec18a186310e27d6f2fe4f4998bb5ac2c45e9a624ab989392b12723aa197f1a64653b10523c49c8e89f2a24f4a292d2722ec254b12e60c6818b512b28640c9a8bb26449c5e8892ba5acba93d28a5449c92d16227c4c97326c47aae14d29e999672e623c3986728608f53d0357c8d82424d485a86419830ea4cc21c0f63392a5d8c3b5612acc83da56216ba844a3a46c21c791731cc1e49b03992a20c4590b27c5582c48ea862544f89aae642ca893a21613e4e91e26623cae92534d1f)
(k 8 28 0x14e494b191525a4ac3b8972a651c9ba6a2849d8a890b49c2556112526c26cb113917a3f9320952c640ca99270ea2d49ba6a1e4698a1162ab965085932a683288f12a104508691024e87d0b293a4d4448a14141d44945e8a72141cc671560d24e892a5658c4f8a3a6620a2f4d309d23c2d53b03f93929e4c5432564cc4f93213229cb12320990992853742d1b059c9591b2f29293a2665e88b1361fca18b897342c589591252d49891924220ca295103fa363d88da7240cae84e90347d1d)))
(br 143
(br 136
(br 86
(k 7 28 0x11d043a3a18c2c86108a244a78b507214e5e85d49c4586a54326629ccd9320cc5dc571432c404326620cb59951442294e23c2e8630ea2d5192be0aa10e3198924a24a2b92a12a15c730ab2324f88e8999624644889f2ccb984ed2505129cd315115d2664e46314534c635250b11565151d1431642a22a94e53d130b508b4e50b)
(k 8 28 0x4f97d1a650c5595149d6d0b095927a4a9452c4ae84d44eada2bd670aea562388b1671d426428a4c8ce13e9988b68c5b4858ee2ce514418996444cd1d09521c18c5589515e2041947509f2652508313e21c4c9510af899275332fa514a704f9623d84a85993e1cc3183184a9952b21d4c897511646c2aaaa29cb889d13e4181ec830c64ec5789d0ce8e88e88314e27d2508342cb508eaa22545ad2728a57cb8a2626649c66c95244236ca97515e21ca2895850c552a21a4459062bc8e8a728a5a84aaae0b3554ba95715e5141275f4268d25644f96710a1048e8a7232514b50ea338ca9752265145d05510e5148f09b2453912b1321ec8582d47b1342663394e51427453a3a12a214750a7162244564a287926442c9a887296514698792721d47b0794748308513a2aa4a88209b12a538b12162ac9d89d164bd03f84949990e5a9321749d87513e23c558af1222c4bb))
(k 8 27 0x4dcb994311b24e9d94f2661328a94511b1325149e8bb256584bb89b13e5a849d5928a1742655d2fa524a78a793b14351d1b15d1dc49d3312759c564aaa6e9c86992713b0be932938bb4e4564a2869136898816545dc8194313b26e50c4d962478a72ae49427213e15e2ea9c9124a97116d50c5e95108a052ac8b6a164dc9911e0aa4e919292164c08348822c4a2891044841a164c84714e50c3f9191a6604998910611325884cc9d23c2644fa4a132254238af1a62441ccbd14342c7b46c2cc3d89f4f53504d8ab28a51cbc8d31425442063a8792e64dcad4949d9190915c4268ab89d44cb68a71021225e844c57537127494b593b2aa5693d10226c488459625b45e89394ea185a88b5651d))
(br 155
(br 91
(br 133
(k 7 19 0xb50bd22c4d8b328a12d1d0452c420a8e93a272a784791912e61823d4d142b485bc9d1bc20a28a2ea9a44c448811625444747917a25c5aa4e29e465350cc89126a19444a4e4c8a19532d65652d16504c95a2c45aa9a8a8b884ead26ac30da333a23c274690d65cc1dcb31332f49c8b10b32b49891924e34d1b)
(k 8 29 0x5e9226cc508b546c2744c94716aaa97314750c4d54d28a20a969771622de1ad3b03ba369991529654c8c8ac85650513652c448a116254c2e9224ed270752d29293109393246cad16513b1164c4908695bc5395328e24299afe0ae898ce95733e6fc2d2a6b6669c5c58f33662c29c99aa64d45fcb51131a44cd252e64ec4ccb799f37e69cc795727665cc68452a64d4928b550cba88b0ab8b4a9a4e81395a2d430261aaa29a928b8af250c9da362d2a395d15d11b5552106f171274928dcad25654b0c305ea4e99a8a17a46d311334651d11d262284c48c32a62c4a68baafe4940b51b25a5448c89929640d39))
(br 77
(k 5 15 0x9389125623c992c65c49a96523a15c2149d16224aa693d)
(br 140
(k 5 18 0x8d94d28a2845794f2be40c439272564ec348b50de30c53935)
(k 8 29 0x29a5649c9332a22d412a1325aa3644c9689d13920c458af12e284274508bd244664750a12a25b4969391492f44b9130e4254bb26217a8aa1614342c49d6b18c46d572a629a2ca31a4a18613a2f50b27a5e45a92124a4e431a3a13218cb1065cc31431325385f2e61d44a84c96a1cc5995115e2d292a3618c5d8a88cda369585da0657ca78b14d446c24495903176284990c69d861850a1644c399031064ac3e84e9662ec5891e17a4ac9988b12e2bc538a1021ca124a29c33a368e9632726985992d0fa46c0e4b10995640e4650772061946322611b5c4d394b2ea4b4939314545355d27655c266588a691b24240c8986b2b22bc4197a5a4938d350c2868595d2b22b86983a9164ec116a28372ae46c2997a574c485508a8e88596a29a5388a9391155544a8851a12d6264bd1274ec564b509d02f5714744a8832065749c95942c750bd15c2164caa229c8711d494ad))))
(br 86
(k 8 23 0x24a508591122444297147441849459ca1921624448792324e4b8a3a3a90b0c253c59c22a1d4b3a9a17a989391774ed7f13a494959432a64c84c8830471061948a8fa5881428ea4a40cb88b310629e8596a2662f4950a685f2764c8750c64ac3d8bd0e634ca194f36a475590bd44c5fc2aa419322c252cb503cafeb28258b52540fab5861c4a8d35149087d23a2447916a2161b89d2729984c9554ac50c4ec8716e4744b8c62662164b84c96e10a2a84cb324e48d8d3155274558910994b44cd2b44c28a2d6a694f4cc1e5831455849688eaa614527c6107b634aa88eaca92a220b72c453c7d52401e5452864e4488aa2d4510872e216c2f84b2b2238530512a21ca22594162514bca225f44b89d2a22d492a9a02193e14c4a8aa4c83d8b157c5f5130891222c4154991562281ec50c248392368e8f24b4309130a21148a86712e2542597a11d2c4d30b151ca7)
(br 91
(k 8 32 0x9f147040a4a41426859114224792aa4ec555212e28e84f8a2584ac93127427c4096a11213a5384d1a41368293224a57c4b93b2c2534ac96d28a2041345396128a449051324b51111d42c24a29d1d20a9a82748513e5884485989b1624285396aa7826c50d4713e5a92d23634c598be0a8a3a4d4889791324c49d1365c44f85345f2365a859125134588ea0751025aa9221614e49547222898186e389aa2244cd194b1055fcbc8411124f49893a1743d99109d0f2b684e91342c4093b135474174a10652c44d45f1311d48a858a9248846c5ad7f16d44cb52925148e8d30fe2449892d4e411b079274a706e0888691643c94e228754744b96126253ca482ca8e4e413a8e8de0ea8983b9220d22441945f264474bf913104bd)
(br 76
(br 136
(k 7 18 0x13304eaaa4942cc9527c29d2b10b18c2d47507526c9683e97f2562f47903a8c64b8538bd0c630c348ab13a1f419c61a56224438fe2560790d22c52b2ca2ac7f10e42c1549f12c4ac4ac7d133494a182d2da564a297f226b08a284314e0fa13a538791fc29c690b51ec4d50b0552165b4bb92d0fa44c3c86314e2ac4eae226ab282a93e10a1e49b20c2142689a93341491)
(k 8 26 0xb50fea395f25a5645653b0670871fc9097926625c9682d2e265539296276a293112b13e2ac5a89510e25a9c9570890fe274ac96120c4b90316b27299895966514988394d449425692913113276a88d2284ac89cada514988c61252749597d0ea0b4a587922a4849c83391b0f2428a10632d4b8945262a18508632c410a8d82aaa225c3c82d06a4d4ca9311252754d14d28e1ec4a96912b2f252c3a8b11fc4b97d0f24b4b891528a4c4318fa0fe414988a1242534588c396a4d85ad392c22a23182d28a26c4b5792625343e97a05f4e44e91325a674819652a64cca594526a1d4a68c1ace8588d81354704d42c969132ca5a50522a194989332f226c91))
(k 8 27 0x4ac0325143e94e0b54ac2aa66a88af8d60b24d4a68751621ac23a3610c44c4ba1615529c268b1474cc853a8e18429d2d1110ea18c449051fc21c6d05a92a1542f88923626c7311d28446c9f0bd09f46c9109534c1bc509251e42748d89f09d09f49446cb52544951d0c32c42d45885aa3a25c4d9211945fd0b12526a474a298d2b25548987f1060f22756f236266b290b09d30c1744aae22ca2048d95929a51432a0a0a719c3183d22620cb789b2165aa221332c4408870aa26c3d86112a0ce5a89a13b2743e85f11130c4186305a1e42e9432265244448286b0fe18c958671869287b22427c7511d08327c04510c158810a21e4a487f1064e9470f6124a709d0fa4a84f96a0510c64e9490fe1e42e87522427c9709d26c0d24e95609aa0ab388709217c3a93b34c29d4516442c888672442d42d4a792a414268c30c64cc92a721050ea244619192924ec92a3616216a5390b0be8e8790a68454753328485)))))))))
(br 96
(br 133
(br 111
(k 1 0 0x0)
(br 143
(k 7 20 0x13226a504a516b5d41e51d0a546c8c8a0a721625acca927102294b293520620c4f8438994e48d8d325426aa194b24e888458a3ac259cba8a3a36445791470a14e45da9e06709944c59a7240c508358b14744f8a393a23a6791b2ce102264832d45142a8a28fa284475750812d421c95051294ad)
(k 8 26 0x266474284a3945296544a986322622621d39139534a48a50af2c53711b0ce4c88e90640c2d65e547266504b09634b44dc13a96b2a5a4bf856a264f4a984dd2d2942596357c20c46cad14254c8193553c4749f1370a14e4588b5137524b384b2be40c3389f33c0ce27cb484d2f21a56515a27a4d44c93740c5ac5fc6723a54c1f88716e9c8b3a5a2728982c89f1062cc3387b22651c8d96a25a2c29a91b29a29450852aca14a56a9293853c509510cf27c3485b93a29e5685693559c2b58109cada8e88e8fa9389ca5a5cca093d2868885091d2ca4c49689f12a4d4b18992228c88293529a26e67896a265dca387f0de4744f961142444bb)))
(br 103
(br 130
(k 6 18 0x5589508a2724086509524e5a89d04951d1765e440931274958690692d48893908f24e0b44090f1062ec9f12b26c1145d88b28489103069284a50254b522449)
(br 136
(k 6 18 0x7310612b2642651914218cb50952065884a8990fe2c44785b1065348513625627c4a88327449c2664fa3ea497f1031952d45897328253c958850d25fd3913924e8d83e91d2ac4643f8632ec50cb7)
(k 8 29 0xfea089394711927c464bb23643c9589b9575041f4a4aa25288d8852dc294a092511927c9586927a47ca396a2922649509509a524a09192361a68f8b506e53c9b8698ae0fe8785ba06588a984a93e15cb68390f65043e8a1a6e0b52643d85720c2651927a11908e34c7d1366243694514a0524a8391321e44ac852c446c87a12132164a09094e41621dc832064488d92b2624644d92d1561322d87717c2644c44a88a4ac4187b0ba9322543b8d327c274a88575c4265410a21129c84129292a6a1620192553315627c4d87f1165fc8d90f2ae51c2845913a6242496902ea664483e90a0fa4194116a14a114b289393a5741065ab12134690f21062da87a120852844d8be11f2a258c9890f1a4249350da4eca189528e4e42dc4d4951d)))
(br 93
(k 7 26 0x4189503f93223e5284721214aa48448e60ee31819c952bc96a6a23e8c96314f1571320ac1c8b12ce8f92d2c6204a69052a681847d652325042b87b0a2174a68811621328294723a2849ca6e2ae4e4a0a7a052a768f87d2fe4f44251d0ae2c44e95329a18c82a8613a4651108e89d0fe4445508e40c1f55714209f654a51492acc194f0230ca9d83f96254c29541052a6a1c94d20a51c31a661334648f95a222898df)
(br 130
(k 6 18 0x448a384c93e5a42693749c264853122848891b25a2664c52b0349690fe5849893b28251c929128e8830b543cc08a5)
(br 88
(k 8 24 0x12a116698a493a58c24e6993e10aab94f25a09f34cc70b75f456852a6e13a4dd4109d14aa6849cb343c5349693718c4cd030c70c64dc398639a649d2b08309d22c4f96a24e43cb68b731a58c9b9392561325aa322562ae2cd2723e50c49d490f246427c5aa3612a9c84ca9a2ac47c8787d28e292b682d92a23e264832560649d07d24e2d6a39632320645592b4f42d429aa49471f4a99651494cca511b425352261390698b69d9132864f459a3e55ca38b714d49c4656314d4dc5589d4742543f8b510a5e4aa89d92b47c3c87d07f24e4c869139474478265272742644cd4d25a18c349415945253d0ad2ad11)
(br 82
(k 6 20 0x1a42541f9491562644943288c899134a083fa923390309544d1f29e37c47d3709d43c276a492713a41821d1d28421c7b2a65344f8ad)
(br 53
(k 6 21 0xec0b7224a888121e164a393d0a218d1d13e534555491065e413e929470b22dca69312a64dc991411344d50927417cad)
(br 160
(k 7 23 0x26a2743f9324249c89582d49d4744d53913e5fcbe85f1064c4692922b43188f9a6081a6a2651f29a594a4a1e1432745a90f4ec47c4d93724a40844c9d2fe194b29452be4e4a491115a18ca39354cc4ccb709926a57ca387d15e15c4f8ab31c3c8df)
(k 8 40 0x34a4e4d4a184521c1731560e51f2fe44c5b95d2c654c8d93121e4ad25043865c8755cb19471a5371a65b48493b1064e89891f6242685a9030f60e44789f1442484dd5516a424592724651d04793547c8195322650c2f88309f5241568f94213acc84909a1645254f11f624275792320d29c85a49d14420d3d18e37d110f223a23a4484d0f61e4408ba2e651c9aa8a19b2d24ac848792726251f16e5943195318e37c9b90f28e3284944193a5fc6396327254c9b90f28e2565fc5094518e58caa93926e51d3302ae9390f27a51c4196d2ac439455a42750909a1e48c93947427c3c919212514639632724dc879471843d90a212a684e8938998b32864e51f35a1e43189b1429284d0be13e898a38f616a4193126421c4e48105ba6622c8791f0a116e849390f234d1d0812224f84084e93e308aa96526426a4f8790824243e88b21e15c8e8a10a22047b25413a525272320fa2a88e8c615c6987b0a2534ad)))))))))
(br 94
(br 76
(br 133
(br 156
(k 8 22 0x16620c4d8c70a64c45b8ad11632a2f25291318e5b4988530e44a8b504d33c31c3d14201125c438af07214c8189504d2041ecc71062c8418af22631c430971be31c3c89528a20c528e71fc4282265e4a75141647396b09618c43a060f42986912a0c62947f1662c65a82f8ad20c1e4cf0e722c2b43f942308268bc95e2cc9a8b504d2dc8182f95a20c910a1a3e20c0beafa4e33c47d4f1794dc33c64d1f0f2c88d28911245e4192a22b4514a111f24e4d44a8a11a4b1)
(k 8 31 0x3908346cb68550909152b4899352da55425c438b2236b396129e10646c43a4e214508e729c2544d0832743189b09515a5b81ad371ce4889096113a20ca28591428f85c4274532421eca88148d61a51b0fa40c4a9451424c56905393128e20d275e4b180884194e4841e8a112a44c4e9be05aa9a4d48a98924250431b32284a889b0d21f4a29792c413a20c269912c214c89a8e244908352362627386f98e1f464d1f1423f89a8ad2d22f2aa9454445a4cf))
(k 8 27 0x588970971342c4b513626a5b818c9545446ca715e28e63853834a566f823693a8e4ac5886321e37c9d0a3a3637c20d0f50412d2c459a4e43c4e4cf16b37c3e8be1514e50309da7233c20c3e8fe08b20c950f608a1c89b099a365384eaae8f8458df2a20449095326249c5991f21e284bc8b10c628e5b90326626c9ca6e44c1fc4d41347b1542bcb10c623e1fc5089d1620c9530cf1063e8429861061654516e2726fa2213919b51d272ca14e5b8af11658c4d90f13931d0511f13523e43c3d89b5b45b4b10b544c4281fc9d1be2149390616231c879371f4988a09472c226cb49094544445f137414911272364149c858a7614e8f9ce2221f4528af122414738b723e154ad))
(br 111
(k 7 22 0x4d499911127155454488568d612220c8a93a2e2508998d2292a5875133444a2828ebc8f20f293a5a0ea2f25694d2aa2744184ea2a515890a50ad1064a8af1551d4c28b50794d4989454e430e569712720ea5097548405329c488855e4a486b082164c09450d224a1614a21650975282594a28e726a454abaa2272b4893ab24dc4d52b)
(br 91
(k 8 21 0x1270d251ca71a612e19c4cccf20623a3186b0e626c2ea1d45910e4449d2d425ca483a8d222833ca709d14e9993912e42c7915507922625a4e9352429b91127613a8186994715657cab89b0fe338a642423a8488499e8782151d12a102349090ce43c4e9160358f240ca714a15c2290f0a62846995a13a1d42b48b39c44c5248291123a51c458792742f89693914c0b293af20b2ac845a820d28783b89224e3f826a122b44e4e724429c1351d4791221bc49d3b5245a9692b242422d0f10939d15)
(br 86
(k 8 29 0x20639c2b87728e1746389742c9385288e811c2985f22c214a542ca71e45584cc4153908a2150b2444a822c1e4a749c8294f2664543e8e728208b29c06722c8d94e52c8112a17410a50cbc9162ccb142c4903e86b1e45289518c1ecbf822962508538850792545089156412c42c5584594e4541cc2988e3c831ab214b23e8595e11d10e8596b0be4c4209152661cc5290223e6987d0a530c508ea0f60be538d30a612e578ab1861f4438539020c342c911641472ae2557914a2ace091b29252c2c931226454638611ce14c3e8af0ae504791a624453c21c2987d0ee4544b91b1065389508624453c9c9270530ce125791ce47c6b0830fa114308751864f45706114e2541c86708a30c3e8911650b2762a969)
(br 135
(k 3 6 0x5246791f0f23f951)
(k 8 26 0x53c5a8c322620c99893a1613934d370a711d15e29481154594af98d3121bcb09592a653434d9708e2c43f96330e216a39575242d4578a51a6a08e70a3a9249d150831434e4a492b2264cc5795907d34d1f0970652c45789b9a61f46188596a1ceb48474d44e4154832824cc2091523e12aa48cf2d20d249c678a728230c2a87f1160e4670921d41a45387b1564e430c9715e20c30cd316452842c5a92a48820d47122124b18cf20a4ac8e8fa42842812c7b2660bc5583d20447c5a94214212c5a99e0594e45302c94e2164b89b19c2ac830508851e45786f0fa26c5a8939022ac750850851645d01fc578f62485090b1643c9672b255c9104d26623e538ab142638ba9352740f21bc45a4e2d46789c92a1043e84e90a272a483c9060fab382551f31c24e1164a87d1ec9108e9552be2bc338911a631cab8832923dafe2b2148164618a14e45d1552ea2146187d16a6242e9354ac1c9628889d91f0a739d09))))))
(br 88
(br 136
(br 115
(k 4 8 0x9a9432822829094d2fe2328593d)
(br 147
(k 8 25 0x2d51916b0c329c558afa9e1743384316c534b711d08ad288987d5e460c8e87d1322d48d88112e4ec9516616f5545a86927447495a6a0851132a29c89f2d453587332114218791a62721125243c8990c6a285b92a56819cb54ac25c2b4912cc2152111d2924ea662a20b63d84e93230c7f1511452b44298708a132aa89c8aa95a27c48847136898790856644ad7517516a8d85153334c44c69a422cc44c44c992924ea3e2be5fc419490c195f2aa9ca9e5e4618a898314e214c39991225e4c687d2ea584991455345fc5fd4f4cc18d6d0b5a9e8f8b6a3a2b2a589ca6a1125e44c95959c2b49d14b27296a1612150c5549d1034e446c31b061cc2d53309d14e40d8d0952645d4aa89d4ac2d49f13334ccf)
(k 7 20 0x52422c9989d2923389998e0854e43c94918422c4ea9e0ce378bb47c22c4d92e2b2524bba8230c47c255190c6534ab96a2662ae4a84b99e44c3e8c31ec4cc1d49988347c2d49b1a61fcab879156538aa91d1765942ba4ccd31d4318a113a08e4a89d92208e18cab09c9a64cd132b42d42163498e2bc5d889922136ab87d12e23e4e9322864e4b7)))
(br 141
(br 115
(k 6 21 0x8fa32aa95127a2dc5a8a70862866185b95a484147265714b450cc1a16286a68a390b4dc1fcbf9572420729bae610624430d474d442c51cb727c1fc84a2610b0e563)
(br 133
(k 7 22 0x17325c5e4a782dcb51a69b85a9376544198f1952944dc4cd3929e678aa93a0a71165b95a1664f9832c6a481d5370752dc9c9414b45e45c52d29e15a508950d324e2847b1270ac29c7f1375055f19314d25a9b87531e29250cb751c2dc4e8cf23c2545089113a4c82943d8488ea538af9162cca083f13229e0cea493a2866781c8832d51f0a711e264af)
(k 8 24 0xaf19c23e5a8c32124cca882d46786d166594998854649929e51c3909527433c2947f15a1cc970ad26e878b38a7a6e4cc6791e55c2949b84b15a4e4b388b22a60c6796d1bb30ca392708b212a19332dc1865b89ba1ea0820c3e99712a5fd371662bcaf90929e4cc3f89f19e1bc9c83711f19c4dcb724e698428564529865b94109e96e8494d1372d4998ab0950fe29c2987d11e424cf10f46449d1f36609a2d4348a726421461061a6e50c9583f13258c8f8f614d4dcb39471322acab88f24e1944e87226e578aa93d256654a994d2b25ac9d93909549c578a698623e4dc7b21269a6a24e07f2253b28250c9a9512721572d4a109ca4e2b2619a626e34d330951a68484795e2ad1d)))
(br 91
(br 115
(k 4 13 0x29aa394526e5445693525a2168c93b09b2d4ac909)
(k 8 27 0x4749a8cf2a662c848992c24544a88eaae8782451d0cf22c1cc54ccf2d44ec8193260c59829c4ba6e5b4c30854552712753c4eca489519e4d4a79370c326e9ca8e035a9217c8a8a72b52105350f4757305083f89934633ca986b1665b53b048ad6818539864dc33d49187455272be55cae90929ea18214a8845a8a2949e9152aa1854e4ca8cf4742292113a6ec2762f88e89a30c524a507929d4d06e53b5356529e2ae52455d672069a8ab8a14dc4749b10350d274cc53c9c9472e6454999434b443c8aa82099aae9ba2628a2a69c8cc89d2965d4a889c8b549c4cd4517127d4931e1375258110333c44c6913727254c67ab22929a94111348444c48a8609ba9aa4895112504b591335e464c794329eaa8b8a2a0754dd2d0568912825553729e4c8142a6a4e44c8c99d31e8e89b94f2ce44cb598f13250d470a389ba729691d20659c5a94f242b98604ad23a51c3491512a554a094b2e650c8c92d5850b))
(br 77
(k 4 10 0x4b4ac9352828591f19e43c5094d)
(br 63
(k 2 2 0x29c51cc7)
(br 86
(br 135
(k 4 13 0x2191f5ac5d8971324542b9472ae574a7941)
(br 149
(k 3 5 0x24e34d3b13b46430d39)
(k 8 26 0x17c4a90b26e6044ea4e0a1a6e938c657442d3311d27663caf91528eb38a72e61061161f4d188550c4753308e048a7aa194e27450a3e32a12750d3b524564ba8991434ecb2a5a2ce216a195f09528693a0611d49c50d1f0a2a7247ca893d2ca5753b085a8681ac223e51c9392d2ca18e8ca9e24e42ce714926e26e429471324549689ba7639d530a18a1a6e8597f12d39c5593d1c14ed4112709b93d4e44e43914152473852a4e8597f2a68985245389949d571590ea30c4f4939372f26551d11f4ec4ec8faca22649d4f053a72654b58a12a6624b28632be1844494929eab84e51350414e4dd394b4d30a38998ab26e18cb5a7644d2713b4e4af8528674855250b12755c4ec991150994ed19049ca75fca289993e63caf899aae23cae8c313224e319732860ac89a06155292938992ee18c4b82b3261423d88f2ce24e5383ca3215cb18bb13751cb295728631d4f0a4a6e4549d9ce5054d)))
(k 5 14 0x2d52721218e12a93a1623cab8970394dc4d50f2a650c6789d90f10b47c8192d2a68c8a7)))))))
(br 76
(br 133
(k 8 26 0x49c9b84dd1f2b29c8df04532e2a2d691146c272acb221a34d48511164c4e57f1935b42b29b9452da23e269632fe25c63a8209a528a289cab22544e8a3a6a18c639112bc30cb195328e5049b919286b382196e0aca3e9b888a4e5fcb18ea2864442951b2c622493942272a689aa2a2e65053112726e2cc8889d12a738d785cd372864589d332286578e72c68188893529a5b53314724e5b481a0a07522215aa885091241539075534b18b713a4546f849d114cd13)
(k 8 29 0x2da3baae18c8c82664642ca2a9392b15333c454632821064550f15e9d8528c313e504439471225cc3490915e0d42c90a2724dd0304fa3649433d4147c1ec3189a9ad5042289f21e464bb0ac89a17c939032662bc8d89113a19ebf8df4442ec3a933125444319421374ec6188f9252743d95a09a8f65d93b13e4a89c9110d24ec8182cc0f6bb94120d1f31258c47d030674cc4e8938df25c4cd5314131c550ad32a4640c8770ea5d48496d14a2ee2553513a37c2585f26e1168198918c4940c64d54513a889092622849d84b0be1bc4b8df29e4dcbb09aa3e46c9894524e6245095315ea389996e30c21e9aa2a44824eaa91257cac8912a627cbf92b16e2ed131251761762a84ea0643d050df08713719c4e493a261648292b21e4249886b3122dca99122848194d2c60844889f26c2ece7))
(br 111
(k 5 15 0xc4a564e4b49192b22229394326e51c525351ce4c492915)
(br 91
(k 8 22 0x58505088a4e5246913744c49c14c691574e4a488e949222898116348a110a0d240a4e294a0a060d24cd3529c44c2053d39c0e440c226888d5a06938ad2440f61a4811642186b2a222646c9882ca0a5085386939c40c5708b10246c3488714a39c8893a858888408aaa222365094e08b2045926250429ce72760ea8289218149c40d1d2764d51913908e8ea2225cc8593b06340c691022948c9422223388b0e66790905344089709a2549a8691648d8ac95a0d4529251134249d43c14a8c90945450451c1d5270d25cd1d26a0e6428a714310c0a54dd4924e858505372fe5b42f92507a2048e93b2e661854c4ea3a23ab795f21610c529092828188e90346442c8e89b93a60caf88591d51c92a260528e651ccf0f62544d863226878a08268a294a4248990a8a86b49112a216aa9252a22b48993d44489)
(br 77
(k 6 27 0xa70a784195109e214399332e68f8970c24ac5390529a3d85d4439332862cd1f0c24ac5396719c5099915e22d1111f2947390f11127c4e915)
(br 86
(br 79
(k 5 18 0x420dcaa9311ce43c9d81722649482873a3619c1d4430aa5044e915)
(k 8 32 0x2e23a88f8bb1642f88324a29c11b0a12269c8ea8581452718c8904489ea2685a921420f653a320a744c928bb1844748c81450b0a293923622c0e9490ea2887d47c1c9030830c68c81907a18412a2890b104a791230c49c9108941473a2245424e44c8194e2bc15149d1d4e4254630672ec23e8c9392de18cb990315e5dcae96308c90b47c5da2259c61d5f2a6a185d88994e9b854457a3eab89b91f51c2ec4595926e9d91511127411f23a448c69288f9370b28d88e93d15e2749d8bb29e51c8a8635342bc4e89110329c1d4490a75a50506316726e8595922a49498885a4e4ecc4953186a489c8bb43c4e4e70530c62724dc8e9772c6534aba0639c2bc31a264ac8d92521ea09020d60c624e898bb12e40c29c8f8a28f60cc638430d61cc4595f29e18c9d8859763a885aa615e9b9122165089390b274274c30488a23085391f2ae2484647556487853a8e13aa68591ce50455))
(br 78
(k 1 0 0x0)
(br 93
(k 4 10 0x12a14421ca747c7389f12e244a9913)
(br 138
(k 5 17 0x4482162248f89f1028d87d2e2428e7282514a512a16484863)
(k 8 25 0xa4a6e04191b42c9985329c4889f0cf226ab82249988599e88959254236859424f52715751c46d4115e43c15522420d272e627c50c4a83a94e5092b44446ccf0e64cc084812c223a929472828f8889ce31a47ca50a708312729d1127a1ac554cf0c2133224a513925c4f9312c2084a68af0b25653521211b0c712aaa8913121ac308af13e25c10c53d0b2841d4530e654c61a2219e40867a9a43c9b8a546404580d0b662482935224671a41e94f08a284638e70ae1843589718c2cc24414ca510229282847c3926649d191734748793b143216678539ce8d84e42c89510b2951b23222c1d4679021125790928403394a514379752251f1422bc4b8c623608729c4fa3e23e4482399e0ce224cc93914253d330a719e1885396710c464af08918c18c3e94d0ee59ca78af07a1ac6188712e27c4182246333c509161222bcc7127236ab8e744485))))))))))))))
(br 89
(br 102
(br 135
(k 7 25 0x1b206b0d956d171364f443aae27cb08c31752b626c8c8890a65849e95a13aa08930c21f45a9872c611728230c9a96e5b4af84a9262768c8a7a8e2d51b07926a1444d88124e92826a4654f186588bd0fa45c4a88724a60826d4124a23a9aa3e24a26e589761394941843f9624645a96317652824a5b93517a1f49c95d364b688d9222d4528a112526caf8ad14630505)
(br 139
(k 8 28 0xae0ce14753cb99331fd392c65549b85eade1268d834d114ac0be5390e1332dcaa8932ca26c8f0b7266ad88c89b256a885051111e224244b702656c8c82f0b753c29e47833a726c82051b1263656f13627423d5125c29c4794714a2044485baa22742747f28c22228423c85079594aa847a361f4b10c2224499050ee30c438a513a56812253cb725a46d391192b48995b42c4dc6f0d916e594a588daa242c939472264acada3a09115523a06e6c9131114e43789514e5b92b0ce24c8f21651d5709385b8ce2b49a9b2928928a59192be888489a61548588929e2951f12b2ca30c2b8612ae2248e89c853a224786151d2562249d11147c2dc4751f26a9288fa8e13a5685ba162584784649724a518530ce2b4bb11d162444c1)
(br 157
(k 6 18 0x6c88f87f4940a62f4d7ab69993d49c47d972ba093a3e928c3266185471732ba30c4ba3628e1fd4f28224a9b89baae0c349d4307d4ac154b5)
(br 94
(k 7 23 0x13546cb7959262484bc87d2562448995323a4145ac5b87d30e1562dd1b1229389a89a96e1f55f0a72be4b81468f94e20c3e87f1022ec4889750426e5ba66025a3e5395f0de1269589b102284a488711f20c3e9631760831c4858492d429c9707913aa089144457cc311f08344429d1b1274dc8285392ea78c1)
(br 143
(k 7 25 0x56421434cab4d44184789521659410a9e92b2721949f14220c2b82d0511c42144f89d1422d458a3a24e2e87704294e1c4871768881f49f12a23c5088928e0ce2846949457c23c558874d48e94a0870b119c378a111e2d55f12a4945289b0691c4a303f0a22949c8b524a21c449470a542cad02328e87712a2d4c386514627495a2221ca712617428c2ad1149425a9294a24a56b062665048e847956608338871421945285686549451c7d16a40863)
(k 8 29 0x2dca74449e96f2aa304529471860ee8595756c4452510210a8e94306c96e20c5684093a2948585386710628c3e93e8284f96a20a4d53703b91d2223f8c69388d82dd1110646c5a92528e554216594aa89b2dd051052941865b85f1c44d4b10b728c30cc149c444ad12518c5da9e0b71112ca3650549c2e8b10c62b46088123a8984954f0fc13e2dc408930e220a20a858ce284414c127a0652dcb111d18d2707e20c5d8de0a316e37897122444a389babe4ac5689f2e62ec870319193645293326a2228e88ea7a24c588c115a558828305054cc8f))))))
(br 118
(k 1 0 0x0)
(br 96
(br 111
(k 1 0 0x0)
(br 91
(k 7 19 0x2748e88e83396242c5095711a06e44c8f1735bc88a2e0ee1564789611d2764f57f27c4445c50b11251d4f0811732c456c3f91a49489a1e13a13b2c49aa1e42c9284ea663585089c93e57c9e90f2d22649d91141419d43049d0f2744251d0ae0f4bd16911245c9290517a4e4858990ce57d37)
(br 153
(k 5 14 0x49c24c5d8a11124a89928224a4e844847aae19c389562ae848939572d41f84ec44a3a5044995a04522487)
(br 88
(k 5 16 0x2344522e1129a89b92a13645c4a8690c6b788b85e50c2747f11726e5d91123c1bd0b0ae51c26527)
(br 147
(k 5 15 0x794d48e98902f4e4bc919125155474af9120a28584e9322be89a3e30c8294d)
(br 133
(k 7 25 0x8289526e4643e8992ba2146182f09e23a5a85e86f1322720ce3091b2fa4644781f05e8b8a8afe4982245a95a248651870792b43791d23635852d1d15a258470b50922649f11322e5084dc9a91107e144298731062845e86f47cbb11711f51c2388717c0ce25469a3e20c618fe04a86f2ed1753c19c9d)
(br 143
(k 8 37 0x10226c15e8e92a284568d30af4644ad111562d404b464af0a22ac5e9090ee1ac4188723415aa08a488f1260951e4a484aa3a594b4aa21bc508a1a124644e4652bcbb05a8851a650d1d15620c338a30f2104a48bd2ca444358651423482ec958670d21ac8c95e4c8498234791324f424c692bc1484110f52445d190931acb588d96a9a821cad09293525646caf90f0e21841985d05a4241dc9909928c4991a26c3f8a10d624a8886f0772040f4690ca11d28613745d3522242450525234328691321fc450ce5544d4888a091a134b51830ca55c9a88708d57c4c93721e4a83490a5783f07f2ac890511324e81fcab1022ae6989b12515a1bd712be21c0de184890a20dc184690495e48d2320d22744a9320931444c8870e25a88e9194249f)
(k 8 29 0x16108b8770ae5dc23aa20eeb68810d61511251dc8d1352640710f2414a487d102a8a2e5791123c4dd3d10f44c3196b14626a3389f2ec13e25609591ea8a2e5d8672f644c17645cc597f32e1a45a9735449ba3a8785448b867112878c65b55709a8879265fc3589f2ed470af22e5b43b9132d620c3381121f55145c318c30d22ac4291e3f824c8f46c4ec0ec56c952bca49371465ac9e95313e8c80ee4695d23208d2bc8f13ea894721c24c9b1a60ceaf943))))))))
(br 94
(br 111
(k 7 19 0x1570a2aae8982853903b87f2eea895b2925842bc911425d8488f28b8b09353325a4d69892424c4958ad2b250d1508d49c2ae8989954c2a2274419266188b8652c214ca88938bb2b42ed2d242176898a128653d65052a5650c8996510226a3c94e24e4d4e7)
(br 115
(k 6 24 0x50c42cbb12e5341e54f0b149c618b50de34ca496321221242c8e93924e519570bb2bc4e51314116a44c938c35449e85d94e15e8b857a2a2dc57c578a710658ca493524e51c8a91322e4ac9d)
(br 91
(k 7 23 0x8b8a693309d504348a112a50c1b228ca0afe538fe2640fe48abe1b288856c6f12c49d1b06cab6ab85195f1229b83fa2604f2648ba9e22e0691c42264c8850de3284ea3a25c53c9b11d534d9157234615411422550f13309d19c05e6ca1e45448a7a1322ca8b95a0d21ac2de6989711753c9e8fe1224c8b9a36132889432ae29e27a161330de50c9d22645509)
(br 87
(k 8 25 0x51c69931296514b195a26c254569222e63649d85313653d3910b0eeaa896a2656c1326ca5623412a4e49929c27256a3a28e3f89b93a0a8a569c89ca264dc3f97618612a2344b90528a2b4bb4442568e89ca8e65cb294f1512b44d88da1656c889460331225183390b1791dc4dd172644e4ac87d27650cad0990fe4684eb0e139504ac9552fa4ec3e9650fea58a5a5622e1fcd309d10a46c6f09915a52c3791753c0929c85729c1c45188d06542c15c9d15a2584e49da821dc21d1714e4d42346f2ca1fcbb04a95a4dc9d8a74741e45a94b0de53c2589c95a27445cd910b2642563794e1222b48d05aaee5044a8ad474254bb4451f0ad26a1762b44991a214a486927a26c0e221c5693230ca684712e5948e89b364518488c330e3f8a8a2a87846d1707f2725dc358d313655c8b89d2368f91329a2ed09)
(k 8 25 0x1450a342446c524ad45c2555118611a4c887a2a5886983f9466c83f93a02f43c6f0ad29e28d110ad11a264dd9a70ee26c8a89d2ae46c37a6613515a2750f2225d85695b24e12cd79131061dc17c4c89d096a791d2362ecaba1650c28c3f845c28d110a31fcd905645445d1b282958aba6642c49c6508326a9e81fd2b22a42c3287e1574ad3706f0bc29845d5530244c848be0505111a74cc4541bd3346d5f286958a19064f4670772361f45182f0ca1242f95f13c1b22f23f90928c88a3a12d46caf9130962642794323a4dcaba8e0de444bb1511b20ce0fa26a1c52b20ca30a32224e85a9421462643782a9354e49b8a510e216508a088d1dcb297626e28e518852541fc28cbb16a2345e45513a42419d1b19405f3644a885444215090a61541e8275111064dc5285519d1d47ca7)))))
(br 108
(br 105
(k 7 24 0x24e4942785f1420c21f4ae9532ca564a68972265ac318532b44d54f26e09514228c358b72ae454928570fa1a49a89d1024b91d45c2ac4448e8912145b84f2724dc2f94f1621024186729c27c5ba0a1252749595f2364444f87d29e4e4338429623f88f86114e1a48f1052bc438e7)
(k 8 31 0x11f1865a9372aa49451aa22448988f236388ad13a54cb295f02ed17106244aa94f2fa5948a8a32424c55929a46c4e89f42ca187f13628e5b856843a3e27c479432361fc174b71361a51d03f89f474850534a72744453b2162de8b8a110e57c2dc9927213d2704f84c89293e4ec8588e96e4e84e90658c57849d4d15f46c9b88312e4ac9107f50c45d390258de27ca110b2d4c313628ca38954147389383587f12e4c49589ba4a4e9391272d4535471762363e8618531561a43e87f11e408244a396e2ac8991f2b61a4aba3a4644a8ad1368785b8af12515e4ac9b85ba1e5649927213ab582753721e4f48c87f46c29c4f823d0f1a44389296e0140c89705a1042654d28a132236879222165784b96a5ac49c8ba7209153c67c9f4450528624a4451d17613245c9514639c5145aa3e1453510f12e14c2392b23216e3f88ba2250cab93910f2b43e8e723e2724f8a313629cb1))
(br 133
(k 7 27 0x912dd1711a2ae2743384883793e5b8a128e4292d1265882aa69a2eaf857d1b2ae51c52a6e13a2548ba3e0fc28c6320a1a646c4f9470ee59449a3a162888870e214e5d8af0a695e2ec5b9322222dc9a9ce1321625195726e17c3f95f10a46c5ba862364445d91e04292e19c3e9a627c46caf1ce55ca188f23e2ecad)
(k 8 30 0x991ce8892523a21c338388630e726456a3e11250d3b04fa3ea4873a8e0891ce3794924a15c9c9452765649893528e47ca788723a03f28ca745c22e5183894e8480de46a2e11129c8ba3e8c8bb8a12e651ca985f10e4ec8e91f4dc24a5193d22a2b42f9332264dc3394325c37c37d3323a53c9e9861268d88b8d249c264bf8a32922944291b0a34543b91f15e8782dc6187f2861868ea4e16e4dd0f087a3624c8f1354ac49ca322618688861806aa48a108d2545392d1fc9391313623cb710656c4ac87a2a13a4c820c4aa3621e5b92e0c3245112ae29e3785b9468b82dc952762949f019c6b32e60c2b95b28e8b830c46d0f0f244c7313625cb712628c3e89f2b4126478970be1bc999130ce4b48887f2ec081146538ab0a12b419c5387e69888a764dc4790f13618c4c94747c0634ad4326a51c4689b22649c5b88f39cb111717639d05)))))))
(br 86
(br 118
(k 1 0 0x0)
(br 108
(br 115
(k 1 0 0x0)
(br 79
(k 6 24 0x119053a669394544457c47119604445530834ec26d252e224ab288f2aa11f24a428450aa23caa8b50ba1d51d13951c8788c8992468d8116b5a72858589112dc59cd311a246a68af)
(br 102
(k 7 29 0x16529c89824e5891927a8893928e494a193704c962ac8588ba12e3a8538b75bc2c49b25620c5f0991dc44c1365389928e28cc095525620c2e8bb11725d4f1ecbb84dd2354c4393b05949b9622ac438b88ba1544c9032dcaa89524a50c4d86323c22e9b86122240c9589b31e8e82d44c93d2c25243d85d1625b92543c2650b05a89b0b5116214bb8a11226549387908a5591930a514ba9554748b88e9172c45655f28e2643187527642d1f)
(br 71
(k 7 26 0x21603294e44cc68a58ea5dc58a2e0730465b8830fa44496a165d90314b4ac4dcaf2c2296a185892a46caf8a1895053a8a888b12168f84189523e9d88c903242194c28b723a47c8988baca8782c4b71322bc45aaa2ae29c9591f23650d1510f4944289b)
(br 105
(k 7 34 0xce13129c6b0ba15c5084513a2244a8630e61ec5187517f4444589731a58caa9392161843e9252ae4ac8e8156a78939334451307955c2c51b05ba8a56493963296cb81165ba6e244b19312664e43a91153492889a3a0770d657a5615e31a2e11d2344aa3e4ec4189b)
(br 88
(k 6 26 0xbe0f29191d1110421ac4187b23650c2c92309612e8982f8f22721b91d2341784987e5390f082244318bb13721e1cc4c89126c858b7)
(br 133
(k 6 20 0x8b8c489c91621443893176144b597a0ee44ca18932642bd4d0af0fc29845d1325c47c9b1794442dd271134cc5a883)
(br 157
(k 4 14 0x23422e53cbba3e5ac999532f493893156594438b7)
(br 94
(k 8 32 0x853361cc4889735a5949ba4e51ca193917cab857116026c5547129cca8f607d5fcb88190e24849591a88853a7246ca389147ca9826c2644a8852062ac4183f23626c2344f49c5182bb2e31a9894e222bb853aa614d49ca2a8e0b628d370fa1cc2548891624429c1e45f1164b8515112ec0f6625271224f44597755428a889552a65942d89729a57a9e00b2b8b0e5a4309590b3aaa3893728e53995272104bc8910ea8fa3a1431434441ed5f25a4c4a70ea454a290329a25c0952ee1948e8854448194d12619c4d82f92e13717ca316e5391549ca39652a6b588e88aa9a8784691323e4c4958830a789ea885baca098a46a69390aca72898a2951444af0a749c594579332564dc8f87e08529c5b95b15620c9b91f12e14e226888731561f49889111624c1b8af0594e45188314747c2dc8711325c8d17c2dc10e58c8994f57cbb85312653883131266535512cab5857a360b744d1d08343d17)
(k 8 28 0x5145dc1f8a58af21c4c87524a4ad51444b39972f618ca492d21e8f89728e15ca996529a4dc54499857a2258c9694d4e429e20c9991a24c15ea2a2611a3184648895e3882f07e2968e88709c89187d5448d0ca4543a92d47c4752521e8b88e848d1723a23a8791a26e2e84ba4a08bab2899320ee8183b87e5bc2f9332dc15605aa3a564bf94e4acc981d14246828aaa454928632ea10e2e84745791a5d4489552b20fc4c8635c42647528e4b51f2a615cb298312e53543))))))))))
(br 102
(br 143
(br 135
(k 2 3 0x2f68e927)
(br 96
(k 5 14 0x15f5942a85d1064644a8a50329192caaf88322c8e92510e1124e8ab)
(br 115
(k 6 22 0x9583a8c6aa26b469888abe9c888a8a5d4aa89cab22829d89c8a09162e8a89195f444561093a22588b594346c6548da6e13e49d471415948b8a2a4628248d2d)
(br 99
(k 8 25 0x42c588a528e2ac5390310b44c998a89112b28b885a4616a2a8630a894e44443a4a4ec14e9991349c42c93aca1562c49b883226564918672168e88f0a71322c4aa8a54642329c8aca16ba869c69c8f14e5885a90e26c388b5a1624655ceb92126e21c85a820ea2c452cab242514998a560c29c8887d16a5149193308926452abea188e83893728e538a88421144795910e15c3a93d08726e858a091126e474b10a71564ec528751124f83aacac384e5412469688886b23a294238610889431e43b87d29c318a09472864193d0991d450c50c8759419c3296223cbb)
(br 71
(k 5 19 0x24c9f11215652847455858a225f4bd9551122944896125a2226994e46d191024944d863)
(br 79
(k 8 23 0x3c94e2660a751511146bf97509391129d6b29e2323e9550d32941f53b12746c5a8990952be2045090330e184565451114644487d1324b50b099a2229e9392d2165ad6511d2162f2525115040d31e511043a7224c8195d42c898b51425a42162a90326456ca292b2661f48912752557044a3a4b4538992d214628511272156a0a4a216216888888a115658885a260bc1e48712a10ea4853a4a4d89c98713a5a49691b2fa56439973132544a4824d2559442d13206a385890b232284518a511251d23)
(br 136
(k 7 26 0x8c96a45caf9232c24f4519a535a1848983ca8a0a255828a822364989d0a5af250cb4893494a483aaca24459442d452c42ca3a8992b257c1b92b2865dc2283e962494518b228a57ca1921185634959412d224c4889d2ca2d492b020ce08a4c8912ca274bb03c8ab2265885124a464d3)
(k 8 27 0xb12a24ccc081e4870d3294c6843a5656c2c527075664228b51895d49b95f4645656115151c96921159504b49490a52a255ca59591511b44a8ac8ab30664cab8a322652d451132d49695508a1763723c96b06252496b2a226a3822c2ed750a52ac1d4d30f28e8e214aaf86988e91322c8585292620c3b8a32d650c438451562d5410a89b92d619c3b8a34745908e94a5d4aa959245390ab1832ba28c4e937346244a39772c25042da3a2c4af92d48c0595651d07542d6501854142c5889528a28291896aca49c9902255129245cca84925a22e69899294a3848c8e9691c4459650ab34cb5961292a085f1462752515f23234ea18d31462551b))))))))
(br 135
(k 5 16 0x3b82ae5d96e4e89914a214508932be2c44189f25623a8c89b)
(br 115
(k 7 21 0x4648d88d93e45d0b2624ac9193b11325608292653973186afa8e292b28a3a82127444bc8892ca4648b84f236216b393b09b4dc4992b26442c9d09c96514e89885a46544bf89d23657c8b93b2624ac9baae2165448b9760308b712e1f50b17c4acbb50c13c5384e49f44d6f0a322245c8f)
(br 73
(k 7 21 0x49c559470ea2948282c55f25a9c88b83f0ea308910891c49288f29c27c9b04643892b12a8890b25a20c819252ae5393208f1161b4a99412ca4f4c090329c4a88114a4ec8e8c12ae495370ee04d92745ca98771065cc959470c62f85d1022948e89d1764f487)
(br 78
(k 6 25 0x2063c87b28227c20a9b8792c246cac8b122244ca78ab0a24c8812dc448631a64ac9e87121651c444225252162548e91b2b22b6419492564f44093b1822c5271170ee51c53858a2249c97)
(br 71
(k 7 22 0xab9512b64ac8d89c8ee28c508c103949414c505131454648e93b1135ccb1829e8896e918c31462323b8639428b85b9361992d25e4ac873186214495032dcb08c10ab46d6513923231828a539852824748296524a46c31a2e3085388522414e8195b50c2dc40a7a2466989f)
(br 59
(k 7 28 0x4dc1372dd4f11742c69a0a204959432764748888591318b52c0fc83236236ac853a8e28c4b84c95616eb7899a561112dc22640ca71a654c3a82d27c518c30d35644144f0ba20442ca512e2ac20a5390351c14e5b8d6a786314745c9da4e2ce4388894731c22ea09112ec27d3d)
(br 93
(k 4 9 0x24a2dc4f28640c545110c622e8c90b)
(br 79
(k 7 29 0x24a1a628ca595b0fa48c4142a21621d49090522c4c94e61c438474444451d0790ec29d5b4cc9892d0428b129cada8e2469e853840d4f3164c4aa91d25a1f93910a34c8988727a4d8898b72b224622c4b5130fa28a56c969394446194e21c34d1b42c11929c4a95b04628c61a2255d2b05f20460842816d57206524a710e4ac890a283da728590326229ea3888a9246429d2b1034f429c81881186594a48871324495b14641a4e4ec42ca1)
(k 8 31 0x2329192522654c829410475942ac712b624e888a30e61ec318d311124618c3991b0f69989b0a74f45093b14f0d32161ec5189b45c8282fe9396b14624e34c918998f658ca996557cd6853d2744c5452b28288889085a9e25699a366040ea9992d52431299a864f42869688910b2c5470a9a1612d42c85246504b79433029b8a492d494a708598e46c9e8a30f62aca1091a9e4dc92a06474408be07151c318d322217c5090610b44421949142224818631024f46394321c2664dcad90518644ca094e45c0f242a8e15c2e86516a1b426c711234f4558910c61cc4b87b1021361274445885892210a2c54729c9e91d17c4450b02f94e448c727640cb7))))))))))
(br 96
(br 111
(k 1 0 0x0)
(br 78
(k 2 2 0x4490f)
(br 99
(k 8 30 0x16221612d14255d0b22e4942c565276544a485c50b124674791129b88ba9e4448f15628e4185588349c17c5709391630c5a92523226c9f0ee09542c8b822650d412928584aae2594216474b292d28648c8b0f64644495734c9e84fa221a656c9ba760a25049d90608327d272c41ac550e226c4644490e23a20cab91110a5588c88983d916254b10ae27c508899121c42247d08920c3b89b08921c558492342163c97a11244cb50314951f05ea3e4ec3190529e48c8b84791a2822d49294f22e23c52911246235130ee4ac4d95e111099a265042e937474b28613020fa1849ba86464af8952342acd32aa1c569)
(br 147
(k 5 17 0xee14b11499a220b45950b0a551c5a81153b4743885895621d1f29a48c828c3)
(br 153
(k 5 10 0x4ec8c89b2a223222d1d24a2d455cbca2216a2c4559132aeaf887)
(k 8 27 0x1768f89c91928242c518c32920fcaf9430c62948f08f2260243d82491a21444c4145f4e40b623d170c60cc1e9650a41c4318570ba23c5905b1ac9313b4f423e469362761a61545a91108d14742c4d8b510b445390b11e4670b5464114ab27c41842c5c45109f0e43e84a8f220c19c8f2324945591747c9b8bb11c0d6494498b511a8f85313e26c418790be4388c91f26e46c89851c319764dca2a721765348294128eb494927a10c45c6104534c465430d626c7713911d0c32aa1f48e8a52ec8d88b0ce2d5192a61c41647728e2f489892a3e504918589364144649f12322eafa1e08991a2292510a22caf8c308993b1174ac9baa250c23c494898a345c1694308993928646955292494818a31264386b1412222fa3e23e2383f20a5788311f282204828e2282444558c310a4153d162116272928872624146193e11e52423c8f85510e30cda91910a2d53926246c21d1128622e2e8b11068586308b34c89))))))
(br 94
(br 76
(br 88
(k 5 12 0x3c94e2ec358af87b06a14c8991625c2266383c94e8585948a8670f6638c62444d90f)
(k 8 25 0x1222260721e51f22a2dc2dc9b1ce234af10630d0b02c8d64dcdf18e24605f48c8285320620ca79130eea383887d12618e3d9032a64141981ec7913944c8d2bc45d5b0229be4b82869b95e1174e5131be46c418af8df484918918df59c48d4f42c2bc8b93622e1452462943e83957ca191525a55cc723626d332220f615e1e4610a220c2265791a092b29152368f84b83ba9e1e431c7b18646d2705511521626caf39c5b94e05b8e71be1ec9091b42caf26613c2bc49a3e30c6388322c18e5454f2224542225645e5395140e555123594388910712941ad3b0714544dcad88d2162bc6314339d1f0899572564ecad91129611a4b95e2260ec9896718e25c9ba464cc3989310b20c2169c88d0e6594a6a9e4551704693121c4082290619445c51d2b0e244d150871cca986192126645c9b91304e0fc2d85f0ca5942587314a204610a7044154911266f853ca71ce25cb72ec2dd0f))
(br 60
(br 135
(k 2 2 0x308b1)
(br 111
(k 5 17 0x2f25441c915082859312e20aab2824e5291509685a9254c9b9590a38ab26621cb891329d2312239c29d2b)
(br 91
(k 5 13 0x9ba2e03b91657a164540ea458371020ae5291d21619c3d91512a21ca7)
(br 143
(k 8 24 0xa608b42c46857d395e450c8585f2ec3e94e10b4e41f87b2943985d8c620c22c1f48d2ac42c0fc3d9774452712759442cb11a62844882148b04742c998419761dc22c7b06e266216919130e2216528bca0620ca70bc94e1c48588307e2ec5089155c206538298f6578bf9271f4c708582f916538710961043e82f0e614c33a538ce55c2c4651761dc488a510651842ca746c4e4a09432f273845ca89612665387111a09c94e519335e45e47d14550442d6510b46c4e4e70bb31c870a0a8639d15)
(k 8 27 0x1d444c7b29c2186b2861c4408d31221f42e86311a2729984b069a6651ca1a560c729ca9941286558539ce11729c294711a61ec4881eca712a2440b149c8584329c458411221f46986328c3b86b15614c534c70b2a8ea1850ca72162446993b4cc13929d272f2244958532865651117c5149c9ce28639c9593722e42cbb53c42c8702354317608d12a22c42a2e594a1a2646ca994e40c256a394614d45d5b14b226738470198a345c771110ee46c42d1710222c488529764ac818d608b1ac3a8c61111acd32bc28c458d303889191a39ca72bc49d1328620d15)))))
(br 156
(br 44
(k 7 31 0x15e1948295528a0e4338388b614542c3195120a3088f90e154558b70e615e429430af57c2ec1851f2aaa0845caf34c2ecc30af0c248823a4094e57ca78a2a224b42a92b262534828914f42b221c711221cc61a4e23e99834c9112707145c42ab2474a298e15629cb108b976508254b115e0be4986317608a5b92e0c28785d8c339c5c4df)
(k 8 24 0x47c4d94327a53c1132a28ead62942048f95e0525e545141554a70a730c4742d8c328a4f43192729e3b8858a534c44c8598e23e53c9388722e4880512048b0aa53a660d32bcb702ea5451f474a72662dca08c30c2514b18c72ec31c3a86510218c9d8a323a2445d96218e2eca102d9268783588ba9e2bc5b90f0772ec3a8a725c022388bc8c2244e70af05892e2bd170750652c4c711723e2bcbb0bb30c73861a1e05da2e5792624e2bca59c335a4cc8e95f0af39c24c8194326651489a3e10a638b70aa20a1546711f0e239c5b855294295550ba80d2aa415510aa17ca18b72ec204aa96225ca70e444ca893112220c125172b239cdf))
(k 8 25 0x18e538d323655444c539112aa8f85790e1cc45caa94623e4898111b18eb586318626212347c61a8618ca292d2de0e23097611129c8d8c3102938539620ea22e4892e13644d0f1ce0e6244b70aaa8228e9693124e25c739be09716e5d94217623e26caf11f2549387318e18e1f48507121c2bcb70899a6136639220a731cb10910ea53c8d8b725c1624b89318650844caf39c2bc5ba1e2821849b9be09117cab85394f29a57857aa24f45353309b14e8a8939260a727a57a3629e5085ba1e29e39ca28752ae46c879622820b114ea18a234d1f1452b24dc484bb1ce6f892a4883))))
(br 77
(k 6 23 0x9e9172bc8591d26627c16419d3947c93857a0609942cb1917444264a1163222a496a0e27385aa3223c6f90f10224c4e879)
(br 88
(br 135
(k 5 21 0xfa45c2ec4593922a274c32064785ba462542f85ba3a08523c670b755ca384892e16eaf846a2647c9389f)
(br 141
(k 5 21 0x2443590a1cc53c7912a55c9d8991264ac508831ce2744f88b28e2ac4b91f)
(br 99
(br 91
(k 6 23 0x17f113246a796f23a49d1708f03142c3194127648c8e8912de1ac368670f62142d8ca9164f493a6e0d6af8e728e1ce23c9f)
(br 136
(k 7 23 0x46414e6991925a58c5d8a784b5449e853abe0e611a3387b27222c3c91e2bea1899a9224e61a8a06747c9104791a4649694d27a32847819491a3eaf933186104488bb12e5350b042a3e0ca29c4188a4f8214a1a8a1ec2585d256234538650f224461b021130be534619192151d08f91a4b417d1705f1b44282f13e05a8589125413c22ea288b14e116698ac90a8f89f0a29172ba1051f08d53c478be2b2958ac8a7266a185e4ae94347c99a3a3a8e7)
(br 142
(k 7 20 0x55c5091911945c1d4a0816c8587d16f45c3a979062698c3aeab888b8ca272b589c9421a659c50d4b266465831432ac5e44294b27a4ac9396b2ba6ac99937117664c39750faaba3e14e10ca68672828188f89cb065845589c8be14347d5714259455d4d2dea386994326630c5451711f464b19212ae4ac9b89c9375353b)
(br 161
(k 7 22 0x23e0791412322d95d48c318911864cc10a91a264682f11f0fc47c8993311a20ca792b5fc256bf88d266024a1052a3e8188c9ce15629c430992e239c9ca5a11f56447d234f42824dc5394f17c6186b12e4ccab94d34c28e4e4a693d23ea79592764cd27)
(br 105
(k 6 23 0x57c2baac852a82234b39272962ac5e53334e8f853a9a2be9596525a25c27c8bad60a6a7833a761163d853a4605386b47c47c3f29e1ec4b94d2769caae23e27c83)
(k 8 22 0x2b24dca29212b64f457c45c22e9bab68c847a66a6895a8e44c20c89a4e232538478baab2968469192be818535190fc56423d19296524939ce15f2a2ac8a725a44c818969228f8a88515170be6153922aa0822c1fa3e13312240ca28952aa48c3291e6bc8a85151f50417523c852be1744c8a130e4b43a8955c407e8f92355d3705ad3925a19ccf98f28e272af97508b5fd372c248cb18c317c10325a47a723d8235392ec1594e45b10a1e43e9631161ec2157f13940c9194e85844c44d4d12a85881ab653c958e70e620c9d93e272464959572ca4b4c08858fa08510655c9591e4b44ec8b84128a8fae60e647c558a760c4e56309591e6189ca4e1512c656ca69194e4c99412ca4f45acab9631764f573266a788fa0611e73857d2b2e291848d2727c47))))))
(k 7 32 0x2590a4444f216474a7186244d30ae2643193b0e62ec5090313a55c2ec05d8e65085b28a0a63c89d9220fc8a8a52dd370c62144591e02d96e1cc1f8992762ec5f19c518ab11124c10323cbb2224b94708f39c44473a5611e17c468ab9ce49c6990614b2651f08995b29c9f))))
(br 99
(k 8 31 0x53885a2214e1252d64686307e285512aa22c3895f11d1ec5250b14339c11a50d255d4524af47c1d4b71be4494d0a10a72355908b94e42ca6844a3a49c2344187b12e57c6f8c313e1aca6aa20e461088a3e2dc2493d15e4885588582251328a40c3d8631ce27d1f2341cea891728a4f51106721621648847d1329c6f89f0e444caf11d0532bca14e421627257a261dc9588341447c0a8a828fa8a4492529a4ac48889a624c85388e8a715e44a321631dc5091905b45c0f9392920bc739110468a2a825acbe9475442f999276464ba8750e21f414549272564738490b22a222e48c5b2264cc8185305e222558732645089147c21c738912ea2843187e11a264508912ea0bd0b0929692b65ac9d8e75442354308d286c38a1a3256448a3a4146f97623e04128a44c999172624699516ea094d10a39c858ac8a693112a4dc8b9325784c88957c2bc9114d4645344c93e52515)
(k 8 32 0x2164c91d07e9b84f20a4f49989313a57c938e713e37c878a788e93b22e16c5096f2dc4ec9904689923a17c43a1e24ca4a9a26e8c82794e19c11d4e4449455451f0b739c17530e28448a3a18ca393b47c47c468675044e89729aa188cac614329c4e9492ae2641025387e858524772e21d4538e737c13a3ba0a5d814324a1b4328ab0c2204a089113a1f51f29e538630c3a868c889926264508970be5344650f2ec2653b10a176a490524e27c83023a9ca3e08122e21c4685148c91a1849c89d2925640f6148e20e450d0b10b23a5048b87e39d5147c4896329c45c972ec45cb711646c9395f13e2bd11)))))))))
(br 96
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 71
(k 6 27 0x29c2565394f2be13a8b93b146619130a747c4ec9f2824144c8671222ac47c4c93609f2c4aa96e2948a845c9d905126294a131c9c89592a42c6991d)
(br 102
(k 8 24 0x1392ec3089c96a5242ed3d0bb28c4ac754449a9052821392ecbd28e10b2d51b09930c5144eca32c445c4c8fe0bb162174a12364e86193913e142638b52144444f96e176254589120fe2725b8830c228c3a9192921e442c8912755c2dd3d18e2ac2dc28c41aaa5882253924cb183c93a2ae9188889f4ac8b9360b72364f8531862f4a588314656c2656f29e236919171474ac3f88c9760bb2f40e4b147c1468f89597620c6985d9862dc899212468881c46916e28cbc84f8ea5a422238a722725d8894f4a7)
(k 8 33 0x13d23e889412924249b95114311347ca284da561128b9492b253cad9312764dc27d4d0712842dcb1071414b511d51c3e85b8ea1625298e1163f89913a454538df03894f22e234a2a2212a6f85396e2443e94129a524528591632848490512b2c4bb0bb21647caf8af1222944f92710651851c1bd2b2c51b1a61062364dc4751f2ae23657890a9e5185d0d623e4c85f0a744c46c5905f50c2a249c5095326a9c91724658c5795729a23a8593605aa724d9221222368e88dac6142ab93a14328c48820d1b58cb10994ac2122648f92309e53c2f95310653a8e09910b29d392ec4ac3aa2a22e2165390929226c8a95f15e17ca79791f44e44e8750be338518bf9471fc19c438a70de4ac8ea3e2bc2f92a08b1d429d1d0aca3a4e8672be4542648492214e5d8b7850a9a3f96e0a74ac4ad4708aa561c45097619c3a8ada2e4d429d65069544488ac94f24252c489171423c9490ee50c9c92737cbd))))))))))))))
(br 110
(br 133
(br 140
(br 135
(k 6 23 0x47847a225acaf98714619c668c11aa5145697f2b619559d1d14b4c42c664c4d8572b625cbf4bc9f8534664ad2c2618b910a5ac9485b0d25c4d195310e2d43b8d119a11e30c3d8691625f9490854bc0c324c8f2cd37)
(br 142
(k 8 26 0x9ba5a05fa8616a2254b59458959059d4330ca9a5a2cc29a9699a14ab096f2b430cd308731c68828c5fa5a544468b315231c4f87f1626085f8b609a1a25d5032c22d43ba621a40671a63054b28a2cd4d2c6424a892625a8f935053a7a4c4ac89b166166608d32b616c348dd92627c63a7e27a27a8f8d318e2944b8b11434b461d350a730c47cb308f96b28634c61a960a530d2d1129b8638a71669f9aa19a31c14e5a94d50c3b8d318208929cc30a71164d4a98972d25bcbf096ad64d8a1b162863589a860b0e3e850c5f9654f4b094d2ea63cb497b31661cb79732fe56ca9af227e5989e8d518e34c598c12ee6143787d2f65bcb49592b65e51f44450d29)
(br 86
(k 8 29 0x2c49b9893022044c9612863344895d12d564468c10b312d355110d526e5a97d11125a4fc488cd2fa524cd8d14bc5cc96a9a16a31cb089527e2e46696f2fa2646091125a8182057121418647c9129a5f43a9032b24dd6504ba92604b7859a5a46d150b52ca1866aa6251420650cc310e25c4a8d318e2fc1860c9aa2cca78771a22d45149910a1625c8a7a3612256cae91b29250d1119a1324b48896f2368f8aca2a28a28a4c8d33322b2ae91b12a4f48a92d4c58d04dd592626a9891625743544ca5e1aab593f11a2ea81885042a5a254a794923e2d511182d48a185fa5e5149f96512d534468d513f65cc58a492e31c3b9532fe56ca7ac60cd28667d5d2965bc638871aa0a1aca96ac65f429c9bb422249f8b316247ca5)
(k 8 32 0x4ba5e09723ca4911244af87f2962e45489309129c0a65394654c6a8ae82ba9aa86b196b2de5ccaf89309354d1b0a711c4d446cb1922a78548a315c2fc9b0d125e8f85c848a361229785c91e2966a89b1dc2fc17e9a95f58c870bf22258d7f0699631722c4398832de53c3f8571269789708f29c5199710e17e8f95328a4f84449f25a13e5c8a914a354c70d5286514c588714a14316a31c994d4a491b25e9f846c9fb2e56cbf89b0ee4bc1864194e47c5ccc74a419a488b113523c519151aa59826d2f3044bd310b917e40c4988512a3445488714e4fc458b519a2cd37))))
(br 143
(br 142
(k 6 19 0xc72222064d496a861aa2ccd113e19a5188f1a61715645498218e318549112f449c8b089504355951350a955d6913d1a231c698c142450c4f5672fc34c9396b0fe1dc5f8a714331d29)
(br 170
(k 8 26 0x4c962594b994f27a5a42964cab2514ab97d13d25e55c4789f4a451c9795a2524bd4115d25260cb988f2de4dcad8b5172236989571465044f94f4d411e948b90b92fd4309695a638a193d4242f25e84c49d2d469898a9e61414e5a9a223c2b4b127a6a84c95d17a5242fd3525e27cab8d50caaa2638aeaea132698ad13549c57c264b95042746a89117284a220a71325b4a094f29265cafa2250cbb8931350d324cc71674bca294726e49c34d570e6132669030d328c4bcd110935489)
(k 8 30 0x1492121dccb8c717f5745897728640c2e26a8afa8696896aae1222b54f09115ac48848b91525dcc290328655d7d033288ae25746aa7a55c4698931a2a4a4aca56cb48a5aa215aa28a5053a5aac855d2d2ba59c5a856a225154104f8832ba514bface1a6498a317113eab87f0ad31c1a65f97a50d2f1571594bc6aa6e25a9384f4d52364b4609452829889693730a514b695b2924f4a78d11829a86a860866a5e46c5ccbf16550c664b9143524595a74b434c4b4a596928c438a718e5145f8991455449393715a5e81666a94318246c1a66a95a2c45f8b91435d4c286aa7a14eb284254322c265414b57117b212544a79412065245a88492f515310b52e661cab8a723650cae94f4d54705ad3d574bd96f2d26145296d16656ca8931132504969450d14d41dd2f14649d29)))
(br 152
(br 106
(k 7 21 0x17a6042f5151551a6455652e618649863a5a2aa5a93f2863045988306897a28c30c9d15231c568b5a8a5644b49916b2d49992729aa389ba5e15a20c9992f16a304a1a3623c26c5085384996a344a90ea5643b89ba5a50d1d13727e22cad8d112e30cb585091e4250f05e94e26c4794926e51d4f)
(k 8 32 0x1532064cc5c8b528a4fca495a15a0c897a4fd7925a8e9092d2524479590d21465089d1033442b4b925e53c474b528aa19550b39868782fd4d1ec475411151032ca2a45a8bd28653d2f4d429e51a5220625c3387f13e21c53947302454b992d26425a2a4ac89925e152818a12b4a497327e1c49a87f1264a4c70cc85c8993125e94925e2a4a082f44c84c8ea568d328e1fc4e95b0ad234650aa1a5265550bd2d54d1495644dc7b0bf4d4948b349c1ac8789913a1d49385e83a8bf43c948b32a64754d0b3a9a4bd35093206514978a151cae92d30429ca488e87759cbf8554bf94e59c3492f0ce1c43f91d1825e8474ad4b45242b460ace93854cb327e498b992f43d1b))
(br 167
(k 7 26 0x8f1a32ae4fcbf98743c539434a452c4a45ca22aa8b192f21e60c4693e2e2bb8aa9aa236489752ce1554a50926e2646084b95a10f4dca9967206574569452c6a6894a820c321e334698d117a2e454959122544ba8d52069ea6a05994e2fcaba364244dd7f31a5449a9452aa99947)
(br 155
(k 8 26 0x14e16425d2f2aa505152b225e9a85fa1e132948b3061a1e284699552b25046692955c2fc2949a93f28a504588a71294b4b09c31152b4c32be5cc819331722cc8f0c6a2a43c8702b4a7129594399a711e96861a1ea6847842a664a44c95710e5642d69794d43ca0afe0b34d49992f51c1a42e5892524bca29352e24fd4312911e2b45998212e2cc54c5cca90f2594a725a34c3588f19a1aa618588cd10e2f4498b51ab1522d4a70d12ccad1711aa3b94106a94255ca18d325a59447ab214e2b4a09730ee14ec38cd2242824d8a31662f42ca439261422d4568bd1843a8b125a6085189310e2cc3b8a74a42d4594c10ba5a4948892fd1d)
(br 161
(k 7 26 0x27e568b519a51434953212244d085caca5fcb48a92fa354ac8a9a364d497818e5c8bd4444497f0bf4bc338811625049a969152b8856a9a2c6438419574a44bd4703d97e222ac9472ae53418c3a94214e6bcd511117e348588a12a414eac90a52c5c5410b334425c4495728e6189f8bf10a28d090ad0a352cbd13f4a51d)
(k 8 25 0x11b1590b30b313f29cb516230c25c549332f214e2c97a6a834ca946c55c46ca722423c56aca0bd2f21a4acaca5f86aa061ed1d06aa4ea481225e88911e6a87b07b524b29032ae1d45f94d4d4254454bfa9258caa8a4ace564c58568b12be21cab8d316a2cc5e95d2669fa2208aa2258caf93f13e534ab9274cc45453a6a5c846cc094e26c4f90329234c5c88f2ba55ca08c30a7444a309fa3628c4b94712a1744f88913652c59cbf1421c4698c71a217e9987b11e57d0913f0ce1ec424bf0b34cc565972a62a68d85cb1628ca39490b33543552714755d2d08f2ae26cbf850a9631c93a5204495b30d1115258ca094d22a344849290f6354508931464cd2f)))))))
(br 138
(br 146
(br 106
(k 7 20 0x49c274b30caa3ea88a70a945c2a46312726c49c568ea28e4ec4f51f26618c604ad5c41d47f0ad2342cc5a95e1368c84489d09910e4f8599066988c91e2e651cc302bd312b4a28c350c0d620c8c8894ec29c46a3645c3388b9864bc3aac609315e5682aa3247c4d8a91452cd370b512730d0f)
(k 8 29 0x24e11226d7b2a25ac234632861a29d82cc8d2a4264510896f445c4716a1cc2e56505f906228b39631274ec9f13b136aa83f89d14e58c224bf1a24382fc831a63445184295a558234ca932a98128b515a6b44dae2524224a18b50ad26454902112264a28a916a1f45d0388af1364c8a90d32cc9b94316a13a468d2152069102c48c720c6185926e19c2fcd32f62ae3a84dd5b2664d88da321495fd43146948504b91431492861ecb297e29c4ed27282aa8b514915ad68698936646058502acad31c590d32cc49c8b9861725548bb362342fc1545c93e2d4a184c88a21c31c930d22cc2e449cbf27449cc30b989f2e48d5fc2745690219534c618b55c44f4938aa9434bd5114327645d6344426ead8ad0fe60c498a32d62cc6188d2a649d0f))
(br 106
(br 135
(k 5 17 0x688912f22a45195909d2d4979190ea1265645497a444b088c8fe2245896b)
(br 143
(k 7 24 0x18e24c2b48d0a62642a46392209a398638ee13e3584fb0615a31896a8611b2b4cb8d12f43c8244568b511a4995e1192d4a30ad17a28cb3020d7f2d49d16b1fc2d65396215e1d45e9a616a25e4f8569264dc2d4b314316624c1b8d12f41344ed0922427449a920fe13e549460a36447907f2c40ca4c859a1245c9e88934d4703897a2d4689430ea282938599a612629d3522e2124485e9628e89b868a3a52c338751062448f)
(k 8 23 0x3f96617a1a44e8b30692a44c8b529c20d3b0b30a72b49305696657830ca724449ca198e29249c8b89d25e4d8688999665cc9f0bf9864785988715e4d44d4691521524d8549a21dc6454911d0eeb188891226629c9113327c4188d94951c0d2418910ea1ac4488b18e2bc3b9490b513e68a7614e2cc9d8b123c15a9d92d4bd3d0f21a22765a9271864bc63a3211a2b415a5a93628e6184da3a2a44e85689d90e17c3784914654425966048ad64d96216a448238992c62bc2b4c309d234488939621128e85a85197a548969665380ea6991914e234ab8b32ba45c9a951122618b123d37)))
(br 136
(k 8 24 0x5f85ea08a316624cad1621fc4a89d2a22d45e8a493b0b324e31cd30b12f45752f15f25ec28af8fe312c19175545059b0892f20e22f57f22e998bda3a1592ee6995d0d255c4a89116a5444752f5c42cea08b510e2f427d510ea594ad9773365c45395712250c3f91d5cc5c4a4a6a2aa2fc5895b1662a25e8ac8aa97229c848aaa5aa189f05903196a84a3a17e4256d14326c4ec2b4aaa3e56c9791d34c574af94321227d3315d1a41a62ccad52450cc304495a59c5e95514e2d4488698feb88245714d53d0239912f43889f16a16669ac616a30d0f)
(br 141
(k 7 18 0x16617a2240ba5ea7a50450cbf51c4f48f0b158c58c505713444b4a393d1a61a2a190a0b551cbf8d3212544b68892f24c8408d31a21625c8752ce1225e96d2b40fe5c4698699275045a83a891344276a09092f25a4939670ea38a3eaa85e8d32862a43f87511a4d53109315e2122a4bd2ca34c5892d47433aa197d2e227a9a9861a617a8ea521862ee1629d8c325e54d6323e21c468ad24e34d19)
(br 140
(k 7 29 0x9ba5a6044d89f15a43cb985fa3e49c4382fcb91dca4893276286bc84bcb12beb288110a1369488b21229c132589522cc1592fc8f8b14bc2b9732d629c4996526a28cb512912a2448f8a90fe2e4b58b516629cd109323424cc7)
(br 171
(k 6 16 0x9882bd432b45e92916223418e5697121e4d9552e62661712b59735625c398879869b84d53726625c418c724c1d44cd2f2a28f8aca920b52f44d9460b12b4b3)
(br 61
(k 6 21 0xaf9531412644f41264794b0732648f94310a9b82651f1521fc5a97f322344988972ca5849493d51c93a5e2be2657302623a932224a986b2ca26caaa5e5849e87f25229cc70c328c47d49)
(k 8 28 0x2be2c426653898a6e514969910ba5e95a5f40bd4dcb10d25f55526a4a4b180f22a4a74dc4298315947c2e9350d242499a3a0bd29c989332642b53b0a70a71594ccae84185c94e5183c862424bd16a11d4dc851221724685a8ba1026389913730c524d10a74a4be9352c63a85f97723a424999371a24a49a8b51c44d411d5d2ce9e82351f0b61a48e91218628e5f86f2c65545885b15e1c4948970ad1524c86911a4e827a5e9271128f9311fc2b42b51d13229c8f1531862f4475430fe49ca38a31262e24a45895304a4632fc618431261cc469324d43b85c93615e5e86193517a5a869946282a3a6e0932b45ea7a26e2c45c89f18e4cc564ad0fe968a381acaf08d26a4791d15611c4f9a626e2b5431411265645e97b0991d49a87f10a1acc714328c1264c8ee18eb593347d2f))))))))
(br 143
(br 88
(br 140
(k 8 34 0x29c8b14a074158254bf2bc3798f12617e9b8831220892fc4a89113e24c2f96a0c140c9594931e16d2713714e07b5c49a94b0b64a49d86f0be116478950a72ad4332608b2fd6714532e4a4529350f2524a593b0de1ad8306f1cc2289f2e624c550bf26417ca311d1434449592f28a3045189916a6688e8cd2cc23c5787d2343a4608a72a42ba6689c8b3982bc92b1665c47f1392fe2bc598a52e228cb90a713e264c399714a1ac3f87916623c969aa09ca6eae9a61031669c88316a2e4699112b23a51709c92b29c3348315227c5a8b90f60bc398b31461466a85998234d4f)
(br 136
(k 7 23 0x17904fa66504a783a9323345aaae17e4585fb1e17e418ab1461a63f834c6714c63c958be13255c8f0ab06723c8d0b90cd5e48e8af12a2d43358f34a5541144ad5526a5e8bf29c2a2aa89f16a52c9997f15a4ac3f93a17a2fc6a9662aa57c5692b069a669aa2e26a23a538ab2525242289d06997e27c418731aa64c4c96726a4ac53aaa2560fe8e9462661fcb30bd23527)
(k 8 32 0x20ca31325cc9585b13a2564e44e85b3345587312624e8d8b311e2d28b87b1fc1fc9f26e11eab8b51521325f8a18b526e9783f84186f2fc4e48b13e49c8b94f34c23c53cd309345c4192726e29c471d20578cd14c329392aa24c2089f0a54ac7f24e1825986697211e5f85787b12622c8b94b26627ca78a79aa69829c9c95526a354508b31d23043788a28e1789d0a749c4f8af0a723cab93728d2d03f0a72824ac6a88349c598a112624e4f869ab253c5193322e23cad05d527256544aa8d512a2444997a34c34ccd11e2fc22cac8b325e1844794f1aa5c4ad12d504998b51524d53d11a0a74dc304b31a660c5f85f91e0fe3a894b2a1aac381fc4f982998ab0d545c45c1fc9e94e55c34c9f1293344787b17ebc82ccc115e1949e82a97e27c4597916a182698a724e2d814e51451a4e27c4a8a54e46a9571664cc9585fae226e4691711e5686a8c115a51d2f13711a0b63f8bf3a51d)))
(br 83
(br 84
(k 7 23 0xfa474474bf08917e22c5e850d3d24e418ad5ac282b585fa4a8d83a4bf236c085a98117e8482fd4324a17e9a8f21432b45acd52a22653712527428c9389f09913e41a520651147f09911a4ac6a8932bc5449a850c831266a879252214c714116b474474bd212604638521162bc8d9221514749991b24e16c959661221664389f2661aa4c8af22e4a48184fa4a2b4d111d23c2f4b9)
(br 70
(k 7 29 0x2ca0794e4ad2d25ea3a1a48d9110f627a7488916b2845ad5d13208b09aae9430f2214c2b5a1a29a98128224422d1913a0d12365c91d33447468a1223a151334d11162bd25066af6126559312122bc8f0cd2944ac28cae97a6a857543067083264450455cc2b5030832064282285624a50c5b26a26616cb994304357c7b05cc1919c3d8afa866a82d87b24cc7)
(br 140
(k 8 31 0x15f0419022e51113e3a48d88e8871720642d92b13e5f874a061fc31c9913915a474d10b963c9b8b31460b52049b93521267c9882b0d62b4578a19a246c9688f12a5cc518991666a81aa688a50934d43e96b2224a45f96a0f6a1846cb52144887713e264358ab11e40c5c85f92925a264a890626a3c87f0c994a25a229510f24a4c70531d223c4c85f2e624c214a52064386a96607e5184f85ca2246c4c99a1c8748ad2220875bcb513e0841b8529722d6ac82fca51e44985a9113342948f10218e9485588f2062149489f0d26885a85a94a5147488515e3449687f11e6a89491d2cc55)
(k 8 29 0x418531ec748448a4a224d498a4e2844cc939a245c4d55914132ab28688bf4a416a1563062ac470721ec9b95a1a494a4e2847488f4742362b49597e20c7487b2043a4144ad2442fc7495e06913e1ec5e48125a294a093525293888b1e252a886731c49814a5a8d12122044288f154d505f82298e4c468909252334c48aaaf84b4748d12624d49488111d2d4b2845a3615a4383918e9382b142354498af2f410e3352713e244b313228c3441e45e43b98f27a1543e8a50a122c450ca2ac408328d21aa264870a3214354d10418b25992b2f42d8599221aa4e857a822242646897213a22c7b07b2064f81ec5b0d24741984485b3544284ccd5059264258670eec789105b09950c19013a864182d8834f49589988310a2ac33899a4a40da531c7f))))
(br 68
(br 95
(br 136
(k 7 20 0x24e4c84195a3044592f0938ce24e43a8627c13a458994cc22c254c711c49c6395623c31ccb95e15a2744f8ae24e3b83483e9561d44c89f08e594978c188715631ace0835449c93324e22ca188f15ebb82e54312a1569985c9061825683892727447aae12727420d1926a3984c83a982266569390635949a84fb4a49c2b49d122204d3)
(br 142
(k 6 20 0x871d224a1f43388524e344399822948485591608740c2595e0ea4a884906464a3845a86055c5d494a928e25474a7a2d463c9b87523224a4088716a294ad)
(k 8 33 0x282688438b51326ec6389f1825943188b1a62ee9b86097d694554a3b2a2064cc6093a9a8ad0751411a44f8551b44cc21d355252501b5254e4aa9570aa1cc429732d6244959651d23045696f06713e9985446311659cab95f08e8189504dd2510e9a8ad1d4504be95f2561d2304b396513224a69a6a4cc97a36b885aada52c34c3044393728e4ec999430f64bc5a49d10613a8d89509d59448a6a5249594157449481099099494979475142d4528aeaca1a6a2843a4a465090b89474942685c93716a7048487d35607c4892b294a90a0a725944f87b29651ca19331222ca568819025b4a295f2569382e5352129e83b81d4a394a1dc31c9f34c2948707518c27c8b0632ac2ac7309d4f44e52704394a41841a3214326a388af07121c2391924e5a846d472a529)))
(br 99
(k 8 31 0x7524c4a8888d50ae1748e87b356664c393524e1a48319a2344a4419420ee3f89390a10e254670b5244304ad0871e4544a50991560fc608a50f61cc4993322c44419c690fa1ec4888312a4d46a92f14a50cd30990ea26a418852863049e83b2ca11c5689111a1fcb905a9aa548698992225782e47913222c9f12713e2043f93511a4a42d89309f1732664988111a474c10ad21413327d1115a234b90b98b6438569aa15a41863094982354569523581e4ad1821825084711a4d43f82d89908e4586a8b515a304a90e60f6698a391d0ea1c4488459112b4304d313e558469111222a43f9352e45f)
(br 90
(k 6 28 0x4090912a4444e899122388668be1a4af87312603c0e8a9083354318330b645c458b90aa11c6886f0204c1474bb96525e3a44289115a50c1c8990c117c5c8a50c62a4ab)
(br 67
(k 7 30 0x930d191e554ae93b28a1144091125210c23c932ac5689d1322aa1c4849112322b43c89913a284938ee1cc9587b13e26a2122e8611321fc3c84791a5182e8ab07128c50c5191a0e2408469322844e88e95a24a40c4988e1fc530af132344498672ba33436903102234928508ea23c4e8ad0e63585786b194212578d12542a4d530452883)
(br 65
(k 1 1 0xcd)
(br 41
(k 6 23 0x2343b95e1ac3f89295a2044a88b0ab28cc10af34408d2acc11c44e86311728424c5588e0aa91e6094734c28cd512217c938a5)
(k 8 31 0x34cab09b88f14726a338ab122699032bc4e8478990ce5185f13e4ac0ee4989c857a525c4b29410721fd250af444b69090e650c27d2703491e1acd306724e4dc458be2542ac9d0ab13e57ca39372862bc9392b28a5043f9461720732ac378fe2bc8b9320558ee49c9f20417327c9d94f28645c5795d4944953512a24aa281dd250bea392b2344d45949aaba42493a320ea26417c9f3542ac8189311e11e4dc3f92722e699431462bc469426084f8928d32ca1bcb926e45c2388109f24ccd06897227c5592728a2446a9290fe52851cc12524f48c93722e244578a50af4aca909295e5b4af87115649c4f8a910a254a28811251271d4408cd28a6084c917156234a513d4646a95a1250772acb98d110322c3f971252156999430e60ee498948af15c126ab8ad2d652ca187323c1c4670408e28b8a092528c2323ab1e608518934dc5284f9aa5e51d)))))))
(br 78
(br 95
(k 8 24 0x204939955049d893aaa286b892f16534c2bc8d86316a4c845a6652c5d44085a932a88528e9574504a7abe24eac8265254c40c692a1228e4945699b25614aaa85a8a94c44a8e22ba524b88870aa57c968ea13e21c528632ea46c27cd316650c2948315251c3c8a3881a5e04b56c9f2ea4ecac8c110e28e9694312f46c5493212f2649112f4ad350812121a474a7a1022a24f8c108319c34c750c626e1a6a3a5e1371c4e90e90711dd2b4a461cb389f31203893eaaaa226a9392f2ca2562389295d2b44d44fae225e13355c9f34d11)
(br 96
(k 7 27 0xab1fc51c6884711b0d323c9995f20649d550e6194750de2a45a8230e92662d42394125a1a49394b156424408d52522064c82a93b21222c398990ca478951a62a49f0929a6569430771332642b87f0ca2b45195f27651c1f91b2864dc8b9660b30772d4848a91a24a49f4ac23c568b314c2b44784721c4d45987f0e60b64984d06e4a42b88f30a0ae5492b19b27651d2711628411cad10e50caf93707534c6b)
(k 8 36 0x133276424cb90312618cbb87f2642651b09f1d420d2f2b24ac13e4c99a0992cd291021a227c958af19a5286990a57c8b8e902663b9172ccd32e2062334b929e0fe95a2213e25a3b9aa15ea18578b34dc24c27cd51d21ec5c8810d515cad0cd15e0ea2943e8530e21a4258592b21bca088b0f62044189f34c8b95f25250c6a92b11c1ec106a89aa5a8a88cd15a3546705297253c4f8419324a4408531aa1320e24f83b8fe5986691a2d4849461062e4a904c9662b44196b2864bc1f8a30ce3442984716a558598888689724ac9f0f62765691b1d2564548a0a621a26a9290d52d5270849aa2ac87)))
(br 95
(k 1 0 0x0)
(br 73
(br 99
(k 7 21 0x9788c96a4c8bd0ae234b291d0833544bca912f27c2f4a515e0752842c9821323543f0830e23d8388329352324c892b1e5942d4c114a11c9e97224a504850b51322765488525a4e4928d32062d8544698ee2445a87b15e2e43883b9324ac8c89f10a3e84f8c11352bc6986aa321a63b83a8fa1ec354a90d520c494850952946b)
(br 87
(k 7 24 0x4a82f4478e2264989250c624a2729a972244d107b10a5682f5351541a28b8fe1822f4a91460d68882b525234474688b910e4dc11d3048f45c5e4ad1228c82645c9111ac6a89ba6a1fc469190b61c443853296328469110ad2f4458534f42ae6899324a0bca381570cd1d56d731724f4bf8870b60de8d8689225985cd1b088a2e2b4b34ac4445993e1374d4b5)
(br 155
(k 6 21 0x125282334b903a92534c2986911d2344a46b2da2e49a899304458978e94644884d51d2cc2cc8e8a32a423a5986714a2446993d3544749a98b2f64ec3a9031224646f0d52d428cbd)
(br 79
(k 7 16 0xb928c19c2a96a2765489c9a61c416c818d32661bca584794b61c344819332965c4548ad55c24a9a91d1a2504848e22e22b88897116a344a385f28260d7906f0ee34c2f94b05a51c2baca2e61aaa39514ecc11570770e268a5212955cb3)
(br 63
(k 7 26 0x5e84bcab11d52da31dcaf89114b17ccb81dd7351c56c8b0d34cc9582f46aa8e298232558ee52860817aa586634c469332b63b8a58a617a2e55f11d25e4ccad92b11a5086e1bc0a62f95b0ca24452846972c382f8b61825549c8912822f48e82f12a172529930ca1ec9585345c23c570c10a62e45288d1aa214489660ce1a63b8910d345c599061a61851a60fc948ee22cc385322e35432ab62545e92b0be20c47055a2e5482985e9664ac87)
(k 8 33 0x28cb923c4087b23a1f43986f11a284a89350f22321724643d87111a5681f0661bc3c8ee14c8b92b12222c3442b4710a091d0be1f4aa9564a44c833819c8d1722643caf26949488512a0ee0eeab946474279a62328b8ada6a0d21461a43d8851d47111916c2b48723c958474771ac17334c8f2b61ac4c8410a65145696d2be45c9594260819c5686b1c5470ab9a66a8608a32a40aa608a12d42e40349292aa61d85232ad847a2e1bc3e8d10e6559821725285b13314ca38791162a45a92b0d62389a97a1721e45a90608c8912828d89aaae21454841a564391d0ab13c13d770ab90e378998832568b84191a2aea38330b65982b4b91824642b4d1152254489330fa22c1446f25614c2f8438ee45c23c4192b122354b328e11c3985996a2f457))))))
(br 99
(k 6 21 0x19a44402f6254f2645e91d0773048c86512a14c19ca51032bc2bc6b0751755cc8c93d24a264b588d354244a90f6116132418c12e4958305711564f8a5857a062ac87)
(br 89
(k 7 24 0x8d2563b86f2be56c998d10a33345796b15250c5581648509c28c5c86919a444578591a214c3e88115c424950853045048e94721c13921c5e93314a93843a3a1563b8950bc2546091124a2949a8d31062a455a2e03d4745789c855a3a8b94323c2148892722e334910a310a1dc6993314f4449f)
(k 8 31 0x24a34857282154a39a620c328850d12325286891a4d495833828d7925263c8e8852b610a264d30a322c9a8712663b825e518ee9586988511a328559a20ada8e52c7725e234dd8a10e600c178a615e4883895b23a40ca18d609e85319c8361c5cc958848ee11c28d430a334c6893310a2445f05c8955e43895d10a234c787d0d2204998d11222b8d38e945cbd04c97a9386987716c1252641c5352ac265552566682f222d470e24189922e3544a85b11e5486692726a694948450e2354698a927c0d51f4770aa1a4af96b08e13e5c93317a12c8b88d9331462aa5ad7713e2e6a389988e10cab0a31cc3d88b04bc775dc8b88b56c27d2b14714c9394304b24e1f4558570f624e398710d216c6888110a2844584722e146a193311e236698be0be548a591b25e0ec2187b11661c3796b2be56cb392b08e16ca19172bc49c6b30409c9462f97a0ab17d4319a1cc87)))))))))
(br 148
(br 83
(k 8 27 0x7f27430c9e92b0f25b44994922e2ccaf91121410a4d96a09d1fc969321321ec8d9420fe5884c8c70f62848e8509022c4a909d28c18e4c8a30ae56c555110724d453ca916a5ec46d6509930c6254911b11c46c552d60a513295a9a5e8272a89431fc498a325a474cd09929a0592145e89f162264a90a619c619392fc1468ea6e1394f527030d2b2aa8d8d126e28e8b85524e31c4fa621251fc555172be27e9e8a315227c5897f0cd4749b91e3a42d44f8af2ca2fc4fd9b143634c38752be52cbf8c3125099086a1a5645c9393712b236444b291726e49d9d0831254ac9b89319c152a198e16630daf12514f46ca293715e535790b290a8e9311463a519)
(br 88
(k 7 22 0x41a5623c4ad170552ccb58558ce2a44d8d31192fc0feaa88f2864b4a2a5e07f4acc110f4dc137464c11468e85f92f27c46c5994351c4dc4d89f11e2cc5fa722865152705fa222cc47987152464444b511119c8e94126e51d3d11d146186888b328e20c4f92f15234c4c91b22eab8a894325625ca38a50aa46c9b8a2a3249ce9)
(br 73
(k 8 30 0xee26c669191522ac4943493911d0af26c1a45493523d3730443d110fe25c30c591375243054713e2ae164a393715727c688851322ae9c9660ee26c428a32f41a48c9114f423aa89330c334c549090fe51c4b84b88f4652f023a479362cc2cab627c3d88ba66132618d317a21c9d852d0f4244b86990f4bc4eca313725e8c8878a351c9ea621460aa98668c4295f26626c9ca6e334698d10609428e86194a24a30d1711d21c848ab23ca389713e4443f8ea0c143d1b01844391e25cd116a52c5e8cd1a61ec979062aa45c9992510a6388c97b26a544e90b5088986599370ee25418c598b513a254c10b321c545411731668e85994213d2cca915f21e44419da70ea294579931060cc2b87b10f4dc9b0c315e2145489b0ce5e8619631369788c99a0e22f46191928c2d424a60a8e3449f12f0a68e2a88508fe25e9887d09b45c284a91114d44c51931d2b)
(br 94
(k 1 0 0x0)
(br 78
(k 8 23 0x1250c151c7481666183d92d2629a92b1423886192d1fc264959823344d48703788f30c6306961c8b830cb357c11e1ec832a4294204831472fc989a68d88ba4e27c1824293d2564ec4c85f9d22ca8d827c40a4a2647496609f1dcb515b28e64c3f93127a5249589b4bc294cd0872843047b08f132518748a92fe2249e9732562d4264692be1fc4d87b14627caf04783897e2ccb694b25e578a110a236af92730d0f058cbf2a43a854a5628ca18a1a7a12e3f86702655117b50d251464bd4712b16a3049b25a17e4ac4d8ee1828ba1212b30cb293f2923344384192b50c6091712b11e2ae46ca497e3343f86690e50c1c461a7a9a85fabe3a443c9b059a6645ca19a649d11)
(k 8 26 0x21211e19c5a8429868e91b1a60a530c938ab16a3a87712531c9d91113912f4948493b23649c88aaa236a48358c74f44dc8c94922e668508b516426a4644a8a31529b8c112c45d470c1186878878999822ac9e9471521645a8618fe31d4f06988526c9f025c8896a335430d1284698a39861dc519062867485784b8a51325a8bf8a51ac26ca102c91d2c6464a7899086638970c633461a861a230c8308e98254841a3608351c9b9460d674a562324ac2d49929612b2d51112b2bc4bd0f1114cc4acaaa6e212445390772568e861cb546c30c9988512f34d4724e15213e6988331657c495430fa5b4a288da6a2124d84956921450d1107747493aae0ee18455d1114a748b89350ea1365a9111863a53d0a5232444639271564f430d37524bf))))))
(br 88
(br 140
(k 8 24 0x25d392fc56d3710626e498b315d50c50d1b1374fc5747494340c2a6ae84aa2253855a4e53cb688ea8a0ea6a8c39114ac5749bae60ea4bd4903e9825c4518c3166144af93725615423ca528a3a42226093226e6a8529112e4294cd4b42d45997114a444be96515b5aca7a7612750ca994f12d4ec3785589f3341752b461a8654c9a95f29c1949d93516333493a3618619a5c4a71525185396a11b21e54ca793b58cb908f26c49c8d9a611e1d45b0bf15b5c53706f0ca91e4b48898649c50c7b15a978a792f26e74813529d750fe46c2289329249c9b99a4bca28b51a69f8518a72cc2cc538af25a1fc568950d626c479aa9e917)
(br 136
(k 8 25 0x15d29e172969412569e89e91d29cad89d0d21e49b2364ec26c5aa662ac15629d752340eab19a90b65a49d8ab34a2cc4f48d1a6286aba6a14e12b1546088b2822ac599431869a8d352429ca089526613329c25d4335411e9a99a19a3d84795630cad8c11fc29c1e43fa6a26c328b52644b4a192b2764cc4a8b53a43a46a87495f0fe17e699552f63a897a6a236a49515944cc4e8e931e554a192d0a330cbf8bfab6694b59792ca938a49271a65944789b2824b517)
(k 8 34 0x89024c471362ccc88732f65e8792822f28b8893543549b92b1865044992d0f24bca3057ad22e86185194e1a69689f1265048b89b2b417e569568e82cc7f24e5c859c49d2b46d4913723654454979112504af8ab2ae5244cd172766081d51d1361fc8f07f26449ca192b14620c598539aa4eca386aa922bca095114a23c5a8b913e2fce90266584bd9470a64fc5a97a9b85a937186505570f623c96a3a2bc2e29e94626e9795f2ba11e8d89392f1fc4755113d554609491514ac4c93b12722e74a721512661aa9e92d11b5551d1362565f8968af304ad95715927aa19891721464cd4908a6943049d13d4bc4793b18722e49d3711b264575394d44bc2fca39412869c89b2ba4cca89570f62945a95b1864d46a8b9292264608e940c20693893a8e878b28c113223c9b9352b226c8184f51b3a54f)))
(br 153
(br 83
(br 155
(k 5 21 0xe9142344618d516617a5a846a7226c0b922dab3324fd312924ac4c92d13140c6692534e50ca7951)
(br 116
(k 5 14 0x5c51d50c988b929e1528d94724e45c4889d24a23a13a8892d0ee40cbf)
(k 8 35 0x474b196f2d656cbe94b2da5e4ac96128a554ae96950c16150ca117a574a9a7a0f6989410ee1aa4985e8935442e54914f10a29a284d508b2f447450d2551c215550b52442346715624a568bf46c2845589319a5245491e24a23499149109594959411329c82725e9aa494a789d2924d84994d57c2562f44594f18e334ac94113e3f8d523a969270929725a49c9592922f5350bc94315b2869296d11e5648487b4749694913a53c2655126a81835818e4695aa189133a1865087d2d219aa88b317a57c9a89a89117a31cd516504750d590bf2645fc9385ca862f5490b5a869c8b183ca4a4e54f04f97230c6a8a198e2fcca85e96a09a25433a4e166b68929271e42865c87935a5a5350b91274d44d99d15a49466b029584f93913d2348e91e888b989a95f2124b48e8888ce69c6a8469221124e97f11126c444b51352a4275274ac47811d2b2924b4ad0b359517)))
(br 141
(k 8 25 0x9a92e4e97330e3045c86f34e5dc2985f0d62f43185faae12e2569a95524a2fc25d510991aa2943789150c9c91d2cc4ac8d06085490a3544784babe4c49c82f29e1bcb311612c7f01a4618e21ac9788d25c8e9651aa69c318bd0fe5dc671351664e44792523a55824c9a89a91a6bcaa96515a5994915268cbf88b2f23a455a2e17e0e230c9714217c3b9730c617e559170fe3a84985297e2cc8b87f0ce4749c9a605f92e4e85f9862ac3f8d522e47489)
(br 129
(k 5 16 0x4b85f84f8972b5250bf3a448a2231caa9391354749b89ba6251c4dc98a2e18e2f47f)
(br 68
(k 6 18 0x1551422e4568a90a69589786315653c339472aa294959352fc09f4948eab62ac3f8bf29e25c9b26e57c2751711150c4944f9472825549e93749c2fce9)
(k 8 29 0x4bc7715a12e95a221368b896abe2ae45cad9a61669b8a892b276136424495111091f4c70c15e42f8b304caa24b82728e96534ea8a6223a318608b32225244293d1a74244b87b1fc09f494c734c74869a6e23a0509821e4cb9513066444f9311568e91134c3188e9661c44756d0fe2342cd5d23c2d459abe18209b4dd3922234e3f8e945c9308b8b927a2f4ad24a2d46389113e4bc4752b08e9362cd090c117a4ac5a8c757ca79520315c4c28a52a658c7492b2925b4af95528e594549372625044d97e0972b4a8959282524aa8e9092a229593126ea18958b49251522744c859a2249888a922229e92f29e2ae4748b89914a30c3a94f1224b44b91e2e223cbf2863a5350bf12b2cc5089b286544488e935a504b28d1152254c294714a564b69372aa4f4445350974c527)))))
(br 155
(k 7 40 0x6a8e924a6acae8971162bc5ca324fc5b53914a264a09892f627eaf8689522ce4d8a119a2fc5e93128616d4f4d19172b61d468846a7e65cbd89ea6a224dc83c88930cd585ccd529aa289b0532fc624688bd4e46682a87927e4e4a10d150d1d29c9783553d24a9582845ea3a1ac4b92b1a69399d31e0a34f54927609c91a3a53d40cab8478a11023a4ca9532f256d0f14d1aa24caf93b28a5944c8a517a504aa93954429d2d)
(br 158
(br 78
(k 8 25 0x1721353448f14249c51cd50d52a44488da920d2408a310a3a41ec61a122ac568688929aa5a83b97e212354a588124e2ac3495f2ce56c2d4bf5044d4d30b93344ad5902822c8b95251b1d29689793540c2fca184495a1a49a87b0ea284518a72922560fe4f8bf2da554568851091c4b91652bc544b504b94d50c25d952924d4494a72da55cc314d10a4ac9d9590ea4bc438ab2344acaaabe12d30cd50bf1562d45693629217e4486197222cd30813a511)
(br 141
(k 7 24 0xd25e943212544929410b5344bc8e90a12242625e9472e25043497210a668c305eaca4d4488af282494a8889256344618fe106594bf11d2ca2ca928558474d4a989aa5626a2f5910475441a57311226a668348832fd810a697150ca894153c5f5390d51675345fa4e26a51ca8a921721d44084697a4d47489115a2242f4d516a2865fa220fe54ca39434b41a453d111a21aac0866aba204a486aa5a2725f8a1a6a1774e49aa7e49d19)
(br 163
(k 5 14 0x2d69f893a8629a958959aa1a49283aa6a4251d1d257ca492d)
(br 147
(k 6 28 0x15a2062d26642b543272a68adb022caa2856ac25645a4bd4745995116728c2fc692aa2843d8e916b2ce6a8b2a9657ca092b26a4c4a492d)
(k 8 35 0x1631675a431c928a68b18668c7444a6866a0629a6886196624d1d0b519a30d514fc18e81a8a18eb2a325742224187f0ea5c844ada3a43354917729a56cbf98b28a5b4688444ad2065451d12e5553900b6b9a869f97f2aa11c4b98754c23a8c8d5017a866395b26c119156b894d12226cc39732ca284aa96d1715453f53c3342068c86196b286888b5ae662c509872aa5953f2f2574a494f2a6a584953f4243542e48e8850f62052514628663952054a7e126569a32a616ac389f16b56cb79391664246889714330cbf9734755903495927228681a3a9888e8812fc5841aa8e9392921a45c8852129f94f2f427253c464752ca52440a7e5b44455921254450cbd4b442488a8207f2325cd2d15256ca693157c0b923c11a668af18e2d5254fc518e9262525350bd32650c30a2e5112344d85e96a5142b4a9111212928ac8d13544453517f15228d491514c457c4d9434b52b)))))
(k 8 23 0x51495823a365849f88da4e2a62a449cd512b5ccb196547415249cd517e59cb99632c25944fa920f6b586aa7223a30cb9946056d654c4a495525a8b9632365684e49696d2f658d1753c25a9589908e92d4acb8a1256c55965272a189f854861a928d8c1a4e18619c4997b26aad83faa22a2578429650f68e83a93510ea985588d2b460c5f97934e534bd95b27258c2fcab2ba236a885591d2b4234af50c2a4a494611b2bc9915127eb98a88c72b653c2366a9653445f9730d529295a121430a7aa23fa3645d2d4944e4a590925a5449f92740c2f4e9)))))))))
(br 116
(br 130
(br 135
(k 8 30 0x4c48d86485291e4c52504a96e2cc458990fa574929870fe3252910e25c4954713123a3048d29229651c43957276498479520872a4bb023cd959c8313133c8a84953d12e2445c85c96e5b4428a09523044fca52c2152294a7957554568bd2925149c8274a3a4a5d93b1294c45b498a3a24a51c9d94946c265152fcaf84a4c11aa2f4a38c948c53ca992916e938948d91822f45693d0bd4744f48e8c11b22b45e96e16649810312a364a095247a4a5249d95328e5845a85f19e18c9487713b2fcbb0c11512fc4ba3617e33cb591d20c12e3b92513253c5a8a91512cc4793115a46867a4e9b851c5e8771b254c9b85ba3a2a2479762145a8598c61c42dcb913f26c6484d89d2ba284c491d0fe94894a2a09d50494a4e0bd2a4d50bb16e4f82752923a424c10a0a6249cad0939b25448e8ad11256c4f8b329a494988c123513)
(br 147
(br 103
(k 7 18 0x8324c11aa781e533182959870fa20cb58a8a8213a175250a121c9b14f28222c4493e2824b89298e2825dc8e9312dc48c23ab0ae259c4d8c088da9e246b394325a9e89ea8a1b28a8a7a2230216e6ca4a17a17a9e98e0ce294890d925424a5c92322a444b389323a1f4a288912a23a5e8c72a424d3129c22a48c3e93654c9b925146304c9)
(k 8 29 0x48d3d3646997731e57cbdb064546388712e4ecd59032a61b2b383f91550ca399714f4cc2cd370d95bc4183b92617222626c448de52ca38c70ee2b499915028ad68de40ca099b2ee52c449674dd3d10350c5ecbf94b1524cc449352062dc7f16726e988a19a62825e48993e1729285e93d16748c929111714cc8193506f2f65ac8994b2be6384d499b125c85e8d522659c458a918ea0846c5f2b42d44f4b397a598c397518e4b492aa62be1ed470bd1b246c5993d16f5ec818fe13a11a5e82ba265b8a9a522662466c9a627a2365a8b31522dcc391114a44c6993ea794e1151ac2f94f13e44c4197525a2b52b12505726c899ab26e5bccb94725620d3f))
(br 103
(br 141
(k 7 31 0x4684954f0f25849c99714a564aa93d2ae1d4a994911d13927a4748d30a64cbe92d2a6282a497a5eca70a923c2f4630b91529a8234bd25427c57c8d4ac1a4a792b1422f85394909e54c4f56f2ee55caf8670f66987f0772a227cc102391e9f83b9120d6648274a99524749a88114a27c27c770d254410e4e89114e1dc4089f0d25092d17a0fe494970a53242944e8a38fe6084fc5e95234c478711923d97e1a60d31bca72e657c3388712e4fcaf)
(br 145
(k 8 31 0x4cc23466d3d22231cab9310fe4aca294912a4a44789994a2863646925a2664f4969823245ea9e6b45cd4710920c2349e8cea7211aa89452929b82149b9432be0b4c49592226143a8a92e45085388a27e6c89710e28c2e49e9252b24a4a28870fe2248888f08a28c4b89f95208a508c12dc21429ca931c4dcbb0b9146648a784e94e25ca88c71762846917127e4a4a296d25453d2d2920a729e9b8a32964b4549452b2524348c093650c9f87f106424bd0c118e4f97b5945c44dd332565ed1d)
(k 8 33 0x17e14e51c4383696e0e42884d10214f29cd90b91f44a86c94a10aa486c8d225c61ca394b2fe13c3f8d312e3b85488b31c2fcbb09b325250a74549885faae24c254152438bb1221ecbf0ee25c604a72b65bca09574443652d0a54a40a5474b3a7e56cc105fa3a5e8439331822e4cb8af29e28c6389307d10e4d8358a652c338970ee25aa385f8de29e51c9e8c142455d351091728a8a38be26a27e5491e958ae92520c514364a78c10a1286494a989714e5f9412724c49685b97a23a9485fa561b22fd5127a9985f9920b2942b88bf28e294b988528252ca19392e4cb9491064d5370c716e524ab8a72864555f)))
(br 87
(k 6 27 0xbb13ab993b2fe474988b328e2529582ec95a7eb38b92922542f89b12b55caf94f12e1dc498d92262dc8a8a7)
(br 95
(k 8 30 0x275332361eca796d4945b8a105b81d4a69522e5030a92152528a4d44f5494dc2747714155c2ecc903e8871129995529e244ac94510a504a495744426e5a96f26a29c16a9b8912de4d4aba6651c5b91b1a69484e98213740c2746930246caf8a1a8e55ca515a1514d4bd13312921ca797b1a6544598832be55ca193d28e9d85d84e8ad18251c94a7e96834d2520663896892a524f817620c4084d18e1b45a87d4fc2d45c8ae2245291b0d227d2525a8481528192d0ee1a4948c91025043689f28e92a6202dcab10e4dc4ba664e89b2122a4b685494e31c5d899a4a8e80ae4d82b9a64e84728e53c3b89718e4d454a5613f1824aca796d26a9987b292544819112364a46485e94a57c5d8fe2a659515)
(k 8 41 0x11d24a2e434a7e2a43b88511a4b44997f44caf9290ad053a664e4b0831c8f4f4a1a462464494109923a6c85b8ee54cae811d284819494ccae9412dd3f1260bb262a8a2620c5985ba8e2de9489e8b74d444c9fa5a13f31c548a314a2d4598c928663c9a8d9495370654bc94126256c8eac24f4b98ad25228d370ee51d5703d9291521acb399b3123549aa46056cc74943c93129a244528b525a2743b87f15a52caf8bd29c18e9b96325a63cc296748c9a8ab4cc21263a7a24a8993b08d2ba4d4a092d25244cd908f4fc2f4a3192304698b311250d4f12344429d1508e8d324d2b15b27c4d91b))))))
(br 129
(br 106
(k 7 32 0x9d45cb38579561844892927a51c568751b2294508891622a459cbb47c8c8d108f21c26cb52ae2ae4f821c9f1ac27c8311731c4b84e8439762d4589192661d4358d911259cab93f212a188fa4e05d933464aa925122478632ba4e49694725245c1764cc9e98e574a088b27e28c949624bc4e85d8e21769a94311a2323b84e99247c5292716a2f537)
(br 82
(k 7 27 0x47c16726eb290f2743e8b526a16a538931b20d929c21cbf15225268894a1e8f89490f0bf2ec9713721e2ec594872ce29c3d8931b2a6a4a51c93892a2e176578484bf10f2ecb70d929aac8c102fd1f12e56c9d93527e4a52514d59c2fd372ae21ca392324e45c3699211f29c4b8b724649ca795326e5e8b104ea4a468ad)
(br 88
(k 5 15 0xa6a6e2f4a48af25e0bf2f51f0a751c4e84784798e2dd1721223e2f5234b45a929)
(br 94
(k 8 36 0x8b8ad9311a25443793315a284ab8951164dc9f9452be2ac4d8bf21e5dd1f0b6a3e5649f8b52a24e84596e23e9184dca717e6388face17e5141f51753c23e98a5e27a14ea7a4e12743c48537554484a793353461c9b9772ce2dc639572a24fc4e94d28e4cc4a92730a554a294f16a5949ca8614f24e538ab24224caf94305ad4f2c26b46889a92a2b4a726e65c31a3e4fc97829d1f246554af93f25e4d897093a9e50c50893106484cd9332764dca995b2aa57c9f89725e9e8a7923286638b7057a3e4fc5b97e96812a5389d2828f8810fa1049195529a1946893d12631c4b93f21e4bc569760a8a2e5fc499572ce4fca28b717e9893d4242fd11)
(k 8 28 0x47c55d3d2229a89d034a4a2ec459472dc5688bada22e4689a95257c4d52713d56429d2307522243c649375144d48789fa2e51caca9e1254448b8ad27aaa8949112aa514a99892be4ecac97725e51c4b8c724ea184687526622c2529ba4a4442e95528a1768792715a365190274872fc8c88d11224c2348313651c6c8ad2644a42ed112862fc1a51f1522642a88f911234ca95912913ab68b6aaa11a9c83ea8a4cca38ad2baa084e88b94e8496a18e22243ca08832fcb295b1262349389b16e1e42ec9d08d3444a4c92a251c3f8d9182a68810ee23c5148f8851025249b95512a1d445cc92224652d)))))
(br 132
(br 106
(k 8 28 0x15ea388d0fa20c5308216c4291925e1949d92b0af29e4b44ad47226214b10c722444c77123054a9a58499a2e4b43293b2364749592f2f451c15244cc70ee525152964cc5191b24c14e53c9995f2566395710ea185788b97a29c9891328653c698890ee21c479362622bcae93b23a554929512744b49a91511e224b3028e3f95152453cbf89b15621c448911529894b2ae4748c86f11e5392b34411e588831369f85e8af14e1dc4b86326a11e8c863a76344448b32ec25e4789529e2143b88913629c5993e2261512ec9c9172362f4b310a20c9d9192ae2350f)
(br 94
(k 7 35 0xb9a9e095266a3979272584b3abe55c378772fe2bc4189b2a652c9f92f16250cae8bf08ba669593b13546c5ec8da7a17e45d111335142de5393548c2fc53898a2ea8824631d3514ea793f27a26a8d895a3a51ccf020cb29452f29796310a5ecb991d30e53c9b0ee52c9d91b24645ca38a916e0ee45ca494516e51cb343c5d913)
(br 96
(k 5 19 0x4ac9f8b6a7a2cc4f4b715e8e92304bc9d0ee8ea8617e5d9312922549691329e45c63947)
(br 150
(k 4 9 0x6391725653c9f8cf1662fcb1)
(k 8 37 0x12516d33c28e04cca929a679a32e620cbb89f25656c97a7613a428771425f90f12e929432262bc598534870d61a45089f2be19c9c91924625c3b93319e17e9a97615b2568c9432c4a505d054a4a48c879570cf4aca1913294428751562ecd1034c438971422ac87a4a2cc5794a3448d0bb1262dc43caf292a881a50f0a526a444bf2d443c9513531c29e679352ae50c888bb2b64649895f226538878cf0bf344538b14f418e5b4989494cca694745c49459c4b89290a5848c93d08533c19c9f0a523c348528ee55c49a5e162a485f98e2344649293d1572d45c86911a31c88893292ad9312e607d28e4f45885289d5c42a51d0be5f925292234478771724452b12f48c24c5a85f1462ac3b8b916227c888a52da2744d92a0d2565130b113a1c49893515224c998470d621cb99232921dc638b52225d82bcc729c33cb7057c9516a28d2b25e52c8e94d10a1dc4d96714a2dc98a2e2cd15)))))
(br 135
(br 106
(k 8 32 0xaf21c54c13e264689522728c90e65ca592325e232a785308f17cbb2b657c344670871fc53c9e87d15a1dd47054966ab8a795115c1fd170655250a9344464952ec4e91713222c489b310a28452a6e10e44c3b8c615e2cc9093112a2243f93711e4682f88f2c42429e9292621bc11eb3a3e15c8b8488af21c2744295723ea785da6e15e8999216655c2ae4f89da6e10c2a8630fe5d94722e3585d88c95312a2746884e8fe13a8d957093234b31621662c48f0b52a49703693708a2a42c86f2d43f88f20c2348991f15253c588d114220c9b91d2f42a25a89d96625d27)
(br 138
(k 8 29 0x1762d49794d10613b4bc4393d29655ca388f9525b4a497e1bc17e5a8ad0d21ecb28d916255cada222cc2268ca5209ea5e5f93623416a8892f2e45745697b30a54ca594d2ce2cc4b89b0b54bca48bf27a648a48cf2dc2645251f27a4bd2123a0b72d52309d91eb5844cc949c13b264948950f62355d16644ca491f24e15aa391d4c425e5f94b1062cc9886927a1dc4d8851711364bc499922a2a485797225459d110bf2dc9191f24e14a6c8a491f33c47c59857a6249c889191562a45b91a9289493125e19224e67a762dc8b1270ad4c517)
(br 142
(k 8 39 0xc10cf07f13627cd098d3065e43887b15d0874951f32e56c47c572fc4784e92e5ec4a9132a40fe689752c61e4478a312e2ac5787d46449860833cd1465290cf234495410c21363784e9664f426e599b212e18252a4e0899825291611624e4e96228213a5f8c12dc54ca59452b65ec5596f2d655cbc8812b244c8c89311a22c33cc11622546c90a0fa344cb97b2524f43f9191b204793a504889521dc688bf14547c9ea4a1553444a98218458976025c75344bb0bb5744d88d116116608b717e5682d64aada2cc27a4b8b697b33c3393626e5f8ad8fe2c447d2717627a44cb72f44948c9310bd2dd17)
(k 8 29 0x46c47d310b3484688a097e2d446c971212dc918a88a897e978b6a6e23e93847c2225f96d0ea44ca78535442cc931165a814cbb2bc2fd3d13d22423e5f9411423649d0531dc2fc2d4a12dc2748311e29e47c9b0b723e6792705a8bf11e2dc5797927aa694124e5c819c4b9360930bf112114bb15d47c1a49d136a892129447ccf24e6486793d12913a648d921414a5f85a9b24642a4cf17649ca093d34444c4b8690fa6a44c94d10a4448c98126e20c13e8f94a23c548b71562cc8d494232529112da176948d113a49c95))))
(br 137
(br 106
(k 8 46 0x5048d03f8538ab2ba5843c8bc9591fcc78aca925143a8bb2f4568830612c450a5a1369c96747c17a26d1f4c48d92b05154147d212a655415aaf9574bca685352128aa384d8a2a3e54896977126928539214a4234aba7e14e3384a44695e6245d95f152514b514325a49497a2a0a750c5490e08ba5a8f85f116514589670c221c3894717625e8a9920812349487f2ee4784689f9364f84d91d2862a44694d2da4fc29cb525e324949a20af51cb307722e34443a3216a147272524b528a22c5097506f554ce8379661fcaf88dafa1232d4ad12522aa68a397a4b4a70b63252712912953c51d150a92ec8e8ad094a4e2b52d12f0be1bd5b11e2524549894514e8c84a5272328b85da7e63831d4f14547c47ca92ca152a39670c722cbf95f1661524785aa2e25a4693f1294bd37)
(br 138
(k 7 25 0x18e4a8638891722149694d11f3252f08b15c4a5250449924e84e8c71dc2749f09521c4d8b311f23c2bc6395a15a18e5a8b30fe5245485a93a4b847cc90fa2cca50988c7152534bf96f17220c5995f12ea3ad60a92ec8c89b2a623c4f95f2624b4a705698e5252705d25a5245988d0af2c48e92736431cb7)
(br 147
(k 6 32 0x1622924e57926e1d4a71422cc8893f2aa2dcba95324a968514bd5445c88725e27c608c918e23e5a863a8e5c457d4d232484b7929)
(br 142
(k 6 27 0x22c272a195e5043a9451524fcbd1172b4439250711525d81796216f50cb4a6e26e5049d0bb27d1f1431b22ed2f05e89b18245d1f3444782f51725c59852a5208f4dcb71454642f4c7)
(br 91
(k 6 28 0x15b2ec25c4386f15e23cd924a968710ee1fc4e84b96626c4488b94e06545caeb1a04b8ca2c51760c1b25eaf22a2a689fa8a254548c125251c5c8b5)
(k 8 41 0x2da57c07729e5792f2c24c43e8832ee575412722822c42b89c95f29c989368f8bea921163a84692e54cbd14f24aa88588af51417a0fa919891625143395f2ba5c4979592224851f50c52853a8e4a422e1269286512a5bc3587514a4d88928651c38826caf4a4c91252cc25e5a972162608aca3215e5d844897976638539112a41b25041d55f2b6214579712422445495d2624bd1f0a7274cb8570ce2cc57c4e4a089c91a574a48911b25c498a3e25c959690a5544b78a0a424642bcb31528b85e9763046391125251c7f0928a194e8f90e13a4b46391e0ad12a2e4609452ce444ac8b547c358830fe4bcb794717657c5995115221c478a54fc4945387f2da10e5d91912e55c639112be5645893e08b94e5e8c74dc4bc9488f1362cc448b913a304568af1924dc4fcb11b2aa84bcbb1a229caf9571822a2588a897a4dd4d))))))
(br 94
(k 8 28 0x23a1b253c91a7a1dc519351262562845b8a08e25fc5c95109b4f4a48a494629ead8c712628228cad91d20c53cbf33c4ad1b0cf25a2d4ad85152750ca71762a2598958b11762dc3b8a72bc09911a14e57a6a1143f8e21ec58822aee0e23a89fa3a172a2833d572ee2149987510622c5d99214e5689faf22f2ba8a131e11d29cbf13a2f22bc4e9492be50c3f8a72541c414c9b08d2acbd8c90ae8bb1263ea6a254a28a12d461cbba4223a29cba94515a2d43b87f49d1f099a3a2d4a493525c4d40e2a7a3e6046396d35a5dcac94d13a25c5b8b32aa2c517)
(br 90
(k 8 28 0x4b83651f4d4aa8ad27646c3594b2464cc938a708922a6391913550c25c5751f0a73652511723e4189589b23e4388c9251b2a282ba8f9152361aca49722c4aa92929a2b49f05695e5989389a91a2b53f0af22a4e862cb1a6a46ca29491153244395525252c9d9332461b229d252b62cc8c8974f41724f84388f93e50c598450ba9e95d12218c5089916204c8629293a0b122a3e95246429cad08931c4b94d2fc274b701c4bf0a190e5397528a0fa5486313a2b42fa3e15c6388aa4613547ca185312a24c5195b24657ca79574ec5991912e2dcbb)
(br 86
(k 7 32 0x11d0ab14e99843a9254ca694b0a1959162504ada3e9d95109da3e8d97e234918c712a5549388fa3226c2ae5045c97e5344a93f14626d2b1922b6968046a3e5389f17e69a2aaf8970bf14e31caf16618e5b94f0c918e5948c93f095a2a58895afe62c23d732ce53c5b91f166505170a70c945c93047ca71328a92d16e45cd908a92d2aa53cbf13229cbb)
(k 8 33 0xbb17206949c518a083a97e8e8af1760b92fc671664e84711523c3f81152a21652e61e4a087d4953f0ea549530d24f4bf2aa49c6c89527487054a2a2bc598b924e11c2fcd3136464a493d27c33c4588f15ea285b49393d28a5844295529258ca59232ca55c5d9332a6534274919652ae4cc3688529a54cc91b28a8b31423b84e92e08ea86938bf2dc13a2ec8e9522bc5988f9725345091b2324f4a48b129c0ce9e8b30a74cc5f88fa425545754912e5345babe095a2a93a5a1721764c8c925a2cc5ba6a15e34cb69271565243d87d23e4d46c8a926629c5b8b945c12d45d2b23a172a198e0af4ac2dd2726a0c92363649a95e27d1f2824649e8b327e4694f)))))))))
(br 104
(br 133
(br 137
(br 111
(k 8 44 0xd60ce154c395b29ca184f90e0b2568890a723ab38952d4968790892744c85a99214e12d50c1d82f13e75cb99af08e2745387b2b26acca88a8b21d4a693f316ab8abad225aaf89329254c1dd2f29e10e9e83252d65c2e6ab97112654d1d0bd4842f95e0b53548e94d1f44e45e9421fc05a5386490a5dc8e86f1261643e8a122c2ae5a96726629c4089924229a8e92d06489955c909390be27c5793f0ce49c4392f2b45093613f2d42b94115e484a916717a49c9ca6210a22a488b513147449cc92ca5f8978354c94b4908471428b8504a193d07d4bcc598955c2f8a192d29c266538c3aaeb396f07d45c14ea192d4741d54f091a869c85353925a50833a424c4bb)
(br 106
(br 96
(k 6 25 0xed05a45f03e2ec4395e8b9570e22d45289c8d62344e89f9261cc45835a122242984755710e4d85d9664cc41927)
(br 151
(k 6 26 0x25a2f61f4b489d2c2564569492ba9b9871374f48c943137284a389ca6211551d0927e25a4e4b2a2e579670af2be5ac4c8a53365fcad8a12de2a45a94329e4c4bb96728e4dd1f0bb1fc93883)
(k 8 37 0x27e9c9931323b4ada3e2cc499532da594b49612be5248484dcab93f23a2b4ad93928612450a3e2cca9a5a1da9896b0532526741895f30e274a49092d65a88511d2a4a791918d272909632665391529a0ad47c908bd2624e4bc85a8d61f44485d92a294508969662141fc84a8e14e548a6a5229a4885e8b31765bcbfa3a16a4da2e15d2c264c2d97d27e66cac86f4e42868e8a92522643f9760dead85eac661c9196d2ca5a4af94923242455c45c5d89129c4d8ab9172cc47c3d8ee14ea185990e04947d374b4a994f13133a1f459a9a2ba4248ba8e29251c8b94f2724fc8e83aa9a50d211372844fc2e6ada725a8ed22a5788b1391224dc499592ba51c9186f23e4f426e57a3a15e968a939c29c5a8ad27e5fd27047c1794355cb595f12612cbb9ab11a4c49995326e4fd2d09c95e2b44ea3a09d2bc9faca23a5488316a22e5d8890ea2724849f9370ea64c999314f4b388b22a49cc9)))
(br 118
(k 1 0 0x0)
(br 115
(k 4 12 0x948d31292bc5f86694e14c5c8a511a2243a95d)
(br 138
(k 5 21 0x3e89b9792ba294af27a27c5ed3135e2e2ce9770a3932a18ae84e2e22b84714749d2f2ce2cc438b5)
(br 90
(k 5 19 0x14e4dc2b251caf2b68b96309e2725f9532ce19147d4315327c1828faae4cd1d24e42437885)
(k 8 32 0x9c95e3287d0fe5b46692712a055d8b1acaf0fa5c45398d26259c5997712f16443857a3a51ca79432ba1d4157594ae95b4e4cc9613426044e8c9171564a09510544a195d27e57843ae25e84a9762745951d09536459852b3a5641acc94b46544a8a710e2754902bc97a725ea6219214e9c93e8f9332420bd2bc4e8bb33a56459943262474a48872e2a6850caf4642ba2651f2826684fc5e88716632497a5a9395a14e17a0648bd45c6b11617a5395314215a4e95e49c3786493e272949790bd3352d0af1fc2b4872324248514730e0af2f4a194e2ccaf853a9e27c4753729a3342bd2f2329e89783e8fe5f8ab82944a95a22ca38892124c49484b48eaae274cd93e2641e4bd187194298d317613e2f8abace2cd1f2ee17a8b827d1d1fc45c51cbd2142f54d0a52fc17e8e92d10626c5988919a275370cd49cc1)))))))
(br 143
(br 118
(k 1 0 0x0)
(br 106
(br 115
(k 5 15 0x2c25e444853a722943a9732460f24888519224c24c598a72a496947)
(br 87
(br 142
(k 8 19 0x81a8610e0d6a186f1364a84a92611eb5891a7e0dead824cbd17c27a48d5727e60ca18a914223ca706f45c1bc4d8a392621cb312325256c3791710e24650d7916623ca302308617c8b8359262d85988707b40c4786314687853853b4e1f4cb94716145c238339360a313651cac9192e629477254018a1931246b78318871664782f4b320627e8b8a72465647152c61c24c5990e5dc389592de14eb589ea6a15b1bd1714b4c42f85b21e48da313927e4f4b09572aa564575292e20ce598509464d41ed170b343d37)
(br 150
(k 8 27 0x20427549324948592726445d8a70ca1a448ca89321925289309314e1946104c93a29c49a6e0662948504c8a5544a189301d184428e22a226e64a7a2ae4a8198770ce29c9105b13a438255931766082549894925250c9a93d08e5c4aab261443187110e4dc349471225dc1e57d2f42642b4bd126184848a510a166948529924f44e4950c924448cc11241ec2cc3db2a2644984a94628e9e8ad8ee48c1ec4789327a28c2cc918a216c8d89127e538be32a4f4239230ee274a1)
(k 8 29 0x8b8a395f2de62c319872eec98a8a6e46c64d0f2ae4fc26a51b0612251d091311ac2f5391296cc3a894a0626e568ad9490e2272818aa94e51d211952fe21cab8274a71dc268711596444a898a6e16c3d9095cc0e228c4d8950faaa8a717a4984d49ca422aa2925ea52575430aea522f44a4c92723089ba461510ea594c685d252aaa3215a15a2a94b29e15a358810bb574bb88ca3609b1d44089529e104d3a722728798313955c2d4ab93724443d350bb484a38949921472525395932e46c9793f192988a49392f53d)))
(br 93
(k 7 23 0x3296615a8195f23a25421ca308717c918604510b60a60a657d8111227484935292a1847b36112248224c0a860984689916a488b0ace0a22f85cc9a8ce0f6ab8660beb0ea197722e19cab8de122122248fe0891023487f1431ec234bd0ee2864e4412523a61986f092102489230453624c8be93712a5444787727425a2889917ac583d8be5183490921c16a4e8258992240cc3791a13a478468fe07a2f83882590e2243f8a30625496653893)
(k 8 41 0x9194e1b49489910a45caa8710fa338890f21bc3f9b3142294d19830d65cc17a5187f2c28e84ea8614a45c258950fe1e44ca7223a2d84320618c3982a88d2be5545289911e17c3885188f19c3987f0f20a21128e88f11a1e49d0bd524b311d16a49814e598b219c5a90e13a2849e9820fe0a321ca72a42725a8be93a24c429431524d82f00b987aaaa7a574a18a1a3a23a8486f27227a2a96a539830b52725252308618c818730f21fc8b8c11d411a498a51234743c90904950c4c8872421ec218632061cc9687f22e28c91021c2a4930c25a8810aa2544648d14a17c4888f29c2191b0e6274969172421e44c8b32b4274c9))))
(br 142
(br 96
(k 8 20 0x1472bc26c9f1c4b89172ce16a2eaadaae15eb28a389a12326d370b510e1e4bf05f8932b65299516645c6688497ab085fc4394a504c89832e24a4448ad8892524e99527a47827c21caf19e19e26d3d1652b294aae13633c7b0670f65f85f9a615721e4dc439512bc988530821369497a15e8b92a19e2fc2bd5726259c2994b05fb0e594379770fe33cad95750c398bb2d645c2724a94323c5e82b4934dc698ea0464750b622c4d8434e49a95e2845489f09528c668b328234c5f)
(br 95
(k 1 0 0x0)
(br 79
(k 5 13 0x49c29d575c412a3a9231462cccd11e3242cd292322ec678e7)
(br 135
(k 5 12 0xbe2ba9b8a328e15e819292e24d417aa38fe49c678cd)
(k 8 26 0xe25a84a97a1712bc9385d1121cc528fe21c6680de5789a1c4069660fe0e25789526c4985a89c86512a5e88d0d259c9a94e1931ce26e464b52045e55d10303498a5209194ea189b0ba2545a88214a2f466a2e17a67853829cb54e4b087d13a134b380d22e6b4aa85392a4d4c99761664dc5d91e14e5485e83896a40c4585e82587b2bc2349197614c5489d1225381e47513a1f8538e3a0627429cbb0672548702d5391522eca714a518730ad93750c6302d4af25a5441fae628c31993176498528951572d42f0b51032bc5d9590e628d1709534c33a538458930c21f4368731465e85d10e204468a926e2843c8a526c07c294933344e4c908714a464b30af10228c3b9170e624c468b31924782953903c92a294af19a6244e83899255454ac256849822c19caf12228cad04b124698518c62843d97a4d44488d1664a43782790e49c2f4c90fe334254cf11e39c5f)))))
(br 86
(k 8 31 0x2ae05e8af264d48cd1462843985d1162b640aca3291b2920d629c29c8b0993345c94a0a72bcc685b1722857d04cab2176a091e045a72b29192b25f4a891b0be4685c9820a3294309a12a22741f9652fa3345993e0af2f5710af14a13e499924f42f425e2944989113d204c497117346c389550d905529d771362eea186529e5e95913e5786c99a3044683599214a8c92a05f03b85f2f42f4810631ec18d2314a29c5095e0fc3249f4b45491909f0a24e85391a364850a08a3857aee52981262564608c90c114a4c42b8d907e29c9f4b418ccd0c95c48c89eaaaae8649211d41434b4508b32f44a9712323043648f13617a5d8cd0a527c9090e17a878b5)
(br 102
(k 7 22 0x3b89128c1d42aa9a9032464c84ca8619cbf84d4992f45285e8a30fe2652929c2941d49a97a564b398155c4844c848819c992369c87f14220452a5a17a988b551c0a52151b0a32e49f0a321c4a4518812ca1dc3f87126a60ca186310e2f4b311908d13217c2e87717a204a32ec2e52f0951362e4bf8750a551c8c8873042f4698871761354e4a32fe305170990b946d0f)
(br 96
(k 6 21 0x524af067a120954243e94110e5dc93a5a151254458a10ea1f4b39493124a4aea6243c51c2bd394d4254519352ecbd12912a4f8a393a2fc8c88f)
(br 151
(k 6 23 0x1ad2d1092424c43e94309b8ce6c89128caf8968934f45e59b09940c57c9b87713125a9199e0ee2447f14752c424d30770ce5f8518579a68d8498ea26e28cbb2f44789f)
(br 141
(k 8 25 0x1190f65a95d0b52fc24c7109334cc18731462ae50ca38751722bc9c89d25450ccf4d45981ecb50a917cc90ab8f628c5996724e53c1053135a64cbb887a1215ea3824d3525234cb98bf2925bc9896b29e9097a13d2d429c7114226a4a97d17e09334c578a3324598cf13aac828d4323c23498abe2ba04153d3d0be4dca489ea8e17ac485aab24644790213d2f49384fa62a084d4b5129292554ca97729e5e95f212464ac86d11e5044694a14e4849904c97d12a4dc498a32ce22c509270b929c9897a0912f49d0bd234545410b34a42e5591491432fcc90bd192264a09592f64a4ab93709629c2f4912942fc4991e286678738e627d2d)
(k 8 36 0x12939c5c8af026d392f4cb9870ae9ce485770c91b41c4532ce51c9b87396a1bc438a90961f44685787d26e234b30bd364488932ae0b52bc2993a12a678a593717ca30af28e5545c99f30215e1926787f04a1346c84b0f21b4428872b22445982148497a26224c950af194244d90a61b40bca510e1312bcb336a464a314217246a721ce51c9b887116284c093a9686782bc9a9370a6244aa9310da249b523251a2e17a04b0b29686d05926a144a319e4f48c88d36a5f45aa72274a7014e989772424a4a78a127a33c5a8772129c97a5d875091212564528bb2624644c95b26e8784d4a327c4a49a85e857a0650c4595919e2e44f8bb36a2852d2321d45297e1462e48f)))))))))
(br 171
(k 7 37 0x14629c1025989510a21c4c88f07d324a68a70d34fd290a123a9e8478c94b44fd670af4dc9980cca78a12bd2302895e59ca78a114e4cc6993514a1bc4288f1d42446495229e66826c8914e5a8a19721921d45a8cd17a4fc29c6b46ce70af4542cd4713729e938bb14f24e4f8648b917a40ca58b519a4cc3245992259439d4d1324743553f22a1ce9692717651ca093945c878cf1822b4978df)
(br 152
(br 111
(k 7 25 0x272554a89671021d4678951121f42fc9d1522b4b184196a1794b51d11d2ec4f88e936136498a195e24e9781d4af8ad0a75ecd39530ee346979272f44d8af13e4744489345450cce94d13e21c9396d2de57c97a461aa59c8f)
(br 106
(br 115
(k 5 18 0x2bd4326c9992329e19c3987709b14e5184f0de2a410653966224478599260a32f44988f0932bd37)
(k 8 34 0x9301546f56c9f91b26eaf9232666cc56d671331a44a84f0c31fd2705fd8f5549195f65c164b334e0b349d4729cb191d182324418bb2e623c1461552f4af8e1a8e3f9390469465a85195f1865d8af8c34dc0fe5d89d28e17c2251d16a1dcb313f16c1fd3314f16a30d730a123a5485495a27e17c3a8951424894e1762a46095b29e4fc5091e8b92f09b986878524768bb2e60ec2187b0de25e5548e94725a5cc518ee9b93f0d626c5983a95129e5244dcb30ed46c3d8618a697d0b647a5e1ac56d6d16b51c2b65186b0ea4d93f45c56d8317321e22c3d85b0de11cd196d11e4bd9308f0a326d631372543169b90f2e621cc186b2c626c59afe1394dd2307f07f51c9b89517622e488a791e0fe4387b1171d4bf93f11616c2394b24653868d2f24ca995e14b1924cc8da6e23c4486f17658c8e9392e653c3f8831664b49f96710e29d43))
(br 118
(k 1 0 0x0)
(br 96
(k 6 23 0xa116a2bca494f25e1a416a1ec40a3a40cbf0b39761fcbf95f29e4bca390f1424e43a93d0cf2d43597a15e4c85e8654b44b52704399e4dca793528e24c5991a21e5689b8930d22645f93515e478cd)
(br 95
(k 7 33 0x29215f2f4579270d2464b188913e15e0831728a92711e6b49d1121f45489f0ea2ec58c954bc4559d1355b4818a12642f422c9d1762a4238891b42f47b0d91242751d1332d41325e94e26e9c80d629c7b26e20c4ca36738298e724e59d3d11b1ce9684c8a711b39c4e52d28250cbf9292322045d847a3aa688714f22a39d47)
(k 8 31 0x264950de2ca578770af474254cf232066ab293ab657433d7f03794ea6a7223a56c7513a15e4fcb50a695a1469396613f49d3d0cd53c475670ad19a4f828c4fa3a1eca797d22e5550f0b7946a1935093887a6e5e93928e27c568cd4bc1424e51712a27c4d94f2ce4f445c7525e50c6793523c15d21e0ee8b8bb2bcbd8731266cc699332a633d3716a1fc35819ca199329658d2f2421cca99331260af28ce99b345c9b051a6e43c5a95530634cb18a91861fcad89315a45c830c95244394725a5cc4f92716629d150b3049d3956ca313953c9b89515223c538752e659ce704a8a329c2786f0d65bc2bc7711e1ce648c317343c43cb30fe534b189f8e731e5bcaf8b54cc919530691329399d23226a9794313f15e264b18a313f5546485f25e43c9393d0d66785993e19a33c8b90f53d1b))))))
(br 140
(br 118
(k 1 0 0x0)
(br 102
(k 4 11 0x24c9994f25a4f49488318250c978b3)
(k 8 38 0x19e0d633c50a7e1e43286792a1bc4087f1a6244348d90bf2bc4f88d12630c5d8544bf2d459a3a2143b8a709c92d474a32aa050a3a2943a95937e5a42bd514dc909292665249a9552ce58cada2e023d375cc9f95b30633cb8a3a26e5f8a3292214aaa1e0a5534608b32b2af8678bb2ba5cc4f9491262cc3b86911a29c4295f15a0ea2fca893f43d3d0b510f4dd2f059a2e4c84f5373065349f88f2be2044c92946c4b49b8a91720912fc678931dc5d8b2955254b88b50bf27c1229ba362cc5450f25221c53a2a1173054f06195e1fc5348e8264a68fa1b47f11a4b4998b512d15a1a43788d0da25414261a3a11a5a87b13f20c28c619524cca745c2cc5790f27e18c399032c61dc4195326622c6090e052c8f16628d3743ca692d10661c2bc9694e04794e5fc8194f45d672ec4dc5996726c4e4a68d646c0d6264c314268c468a516a64caa8a30fe58c998951064b4b395b18297856a8624cd5)))
(k 8 41 0x831431432f4bb961172534a39370a349c4487527a5244688f4e4ae85ea124d49991523a45c02e97e489291422343b95124623d430831324e93d11234c48c5c92d0d29b85f91615e49824c8f2a649ca309d27d1b0a193327a2bc458d313e24d1b22e51d730911722f451851a6e17c5091723a56c4face24e4f4479431435cc49849a6e56c4489b2a42f45192d33457c4f8bf2d44a425a9b93516a474b986b46c27e9a92d2465645a8bd23ab38a30bf5244f95b1551a6534af041a364794e1271469c9660af4e45392328e2fc3589f2d649cba96127e1d49994d1434254f14f16645c498a5129116538a795e324324a910257450caa86b2c228cae88f2e64d51d13f51c13a59a4e1173245eace17a29c418934dc22d331092524e42bd4311e2a5231352522942f8932be2bd1b0579361849e88313a1dc4a88b2ce4dc53a5a6a9ce484878cf18237c5692f))))))
(br 129
(br 146
(br 148
(k 8 33 0x11e8f99e5292f26e44ca6850ca8aae08e90e54815c4393a254c129a574b6815ca921410a20cbf88e9824e936284a50872644752f1572863b84ea6e10e6c88b2fc23d1715d24c23a25e429311421ec9d25c43c8b8fe1268c843ca523224cc30bf12e22c519171524e4a7052a3e4dc2e8a10ee50c25c9b97e4e4ae825c7122447c7f12a33c8c88e94e26caf06791e20460a7a21e33c9d93312e20c47cbf14629c898c92ec29c1c53f3121369b96d23210a8b8c91762328782154333c5ed2f0cf14e548578bf21e45c2a95d1524744e92e5a84b88f95218ccb983266284ad87714a1ac5a87f1363246188f847d1725e4ec8493f10e4e87f2bc8c89322650cd509b1370a347c4d94e668e7)
(br 142
(k 8 36 0xcf2a43f87712a504b08690f24e45591911643c1194fc9393128255c3c8891634e4bf25e0a533ca93044088d12e03a97e2049d2ec648c30a914a5789ea2610f2ecad1431ec668579aa0979066794b28c4249b0848cf31249c23d711022ec3c931232584bf1aa3124d85f96a30c2fc9727244c668c90f62b53311324c2fc6694e39c44c67a2e05d8af32e5490e19cbb8a70ee2b48b85396a146545390a709d112bba8615e3f8cc897a865f85c49d21e2343c87f1aa2b52708791e13a5f8ad30645c4d92762450ccd0c98a3274118a094a0e4c18650f62d4a189511a55c9399215125e60c498731161ec579172ee49d8904397654850cc194a6086096a1646246909d2a24f50919267a3e18619c9787122e2044b8a714a24c6793923249c4d8ab0f6334294ad0ad2ec28cb50d239cd9)
(br 115
(k 1 0 0x0)
(br 95
(k 6 28 0x2743fa5e654c4864afa28447c8f0c953427896a8220c8c871294609832b65b4a996315523e23c40939212464cf0a52542750f27a364538bb)
(br 153
(k 3 7 0x324538ad24e26c9d939)
(br 173
(k 6 23 0x538a888c8518de6a93f2ec3f88c8ce1d4234cd2fe09b274c90a32951727220c30cd90bb2daa681a41556d0ee4c45086b0fe29e579763345c8b514a3244da1e12e9394316316a2a45d8c921e574a694333c9e953)
(k 8 27 0x4bc8f0a92bcbb1266a88717729c2648112f54c3f83550f30c544b90ad26c204b50c694e668578a894e1fca50a536414a2b44b95e2144a8b510e2a24dc5493a55c469533242ed6d043d1f29e65c4c8751513245da464f43f95333c09d5c4bf8c915233c4d87f1568f8cd27a20d4313d26e20c53a9a46443d2709c899234a493f2fe5148c9611b2284aa93106099e21c5089715a2bca509c9b23f86c8b912a1a43f87515e25c6788d2a4364a687f12a305130b4853ca71422ac4eaa21846c875102304ad32e1fc67a3e047856a3e284989492aa464bb2961646c97f14a214288692e25b4a73345548f96a1370d659c8f87f18652cb98a1544528b52266a82ca678ad29d270b515e3349b0968715444d8b52ae43ca696d19e49c469928b833d430af4f53b)))))))
(br 106
(k 8 33 0x5142a4a09391464643387f26e2351f25e48417628e4b49c90923a22c3399d0d697894a2e59d1313d53c4f44f5472861dc648fe2525095511311945d5b27607945c8f2465441363b8bd10e514a793928e2a22ac51d5f29e1bc1b95b282286648a10ae2863b89b2ee3f89e89d4dc4e42751d09b3249b9490bd2444e56513918c1fc7515a1461dc9c8750e21ec978ad5551711e1170ca3f8930de4dc4383887f1dc478c91292fe4c89e95a1321fd2112f0be4897617a25e5da4627a474b29090ca45ca28a111e2b42ec8e92f2fe50c4b13615ca909f849aa250c358e226cc107d2725145197f2b24f42ed29117474a1a3217726e4e9172d51f2bc26e5d91214f45cc310608f21e5d92e4cc938e7)
(br 96
(k 8 23 0x25a8f92722e43c528a91122743b89b11e2fc15e1511c53913a13a5f85b25e8f85f8ab146a18631521a32fc3b85f16a30c558a315e45c9390e14715221d431265548791720c4fd6d1772ae4fcb392f28e45c8788d1268985545a97e2343b9360ea4788f84399e24ca89393225342fd2f28e2a28b86795e136938832da52a3a23a1524992714a4cc4689d2b41434b4bd4dc14a11e5f8950f617e5796b0cf1dc4d9131768e8ad2be43ca780728fa72194a7a2e48c9b899464294cd)
(br 95
(k 5 26 0x17a23e57529091554b0953139534908a9264649451b2224678752ae2ec8790927a2ae8e93b0e74c48c8b5)
(br 135
(k 6 22 0x12747d1d0ea1ac3b8971b220ca09134e418344d5124e2a44d8b91863245a95a0b50ca224a30ee1f44b8a92da20ca49192269485194a2144e93719a554a7899)
(br 115
(k 1 0 0x0)
(br 71
(k 6 30 0x28602a24694e45ca79552b4a495b0fe1c44ca3e1bcaf95926e3348489709695aa69764ec9492f10a152678a50cd2e42b4c3)
(br 102
(k 5 19 0x4a8ea8c95a54ca39491294b428d4111d55cb088526e1ec9191329e4c44fd17)
(k 8 29 0x5389199e15e5685d93d0c909785c8fe5792927a12f1fc5394625e195410a321c545232f444c5693a8f853a6215145c8d0bb28ea6891a4e09b0fe14e9397a4ec9192e0ad8be468a733c2b56d4b4ab833ca292f11a54c4b8832265e94d276a1859c8b9572ee6245d95111a21c67a3e4ec52a1212329cb523214e45c21c4482ecb514211421d1912228a52c61c5594b31e51d431192aa5146caa22864d8ce8559514e4bd139584ad0711192b41704593f15e5ab062664a4579525385aa5e0af136a193a0af10e1f454a864bca58fe2862d4cf04699e19e389928f828ea1a621fca28750aa18c3d86f1521c49f89b27241826c2351f14250d3913a2a46492f44c2bc6492f23228ca504bc6493b28251cad1525548c87f45c6792e14b0bd15a52d3930e2746489c99e59d1f22e25c4188f917296a393d226ad82b5171134bd4d0558bd47cab92313a19c5285399e14e378772b645c6188312e1fc6492f49d1d)))))))))
(br 132
(br 106
(br 115
(k 5 20 0x47c4889d2924b429c830b34cc4495513e494499170e22945482a51f3243248d9172bc46c53a6a17a29d23)
(br 135
(k 8 24 0x9793a1524784ac8729e27cbb10621423c771171fc4942a495a3e5989291f1b41c49592e11d47d4507f1f42625d84b8feaf85753b0b993a614c89174a4b3895afa47442a6a23e4acbd057a4a0f28f88327245c494b325e17c4289289a5f4a28a297ab282bc27d1f494428bd2be3264aa8e0a79532ca2cc3ba6a4c5291732248e9670fe2aa429475b42f43685793a89825cbb08323c9a91a04aa3a5da322320fa5d92515221423e8ea52152ae84e97a0af2ed6d28e25647d5f25e2328988f8bd2355b)
(br 139
(br 87
(k 7 25 0x1470a5a722bea386b47c8d93b29e4d4bd16a14695821d2b1c42d44b0b318c48813a9592d29a2543b88f55c8d93948c60828c7f07f26cc914d1d41c4bb09129a51cab9230c64e46492b3562d29487744c29c1c52b30c1fc4a8274c312c8989128a47c8e9521764e4898c32a22d519)
(k 8 22 0x771662f45294d0b32564e895ada2149685e88525a2754707f11e4684488a93a4d85585e966998a88c31925344687f272554a385e97621499abe0d25482d52b4640f61544d97a524aa8ad8fe51c534ada661761fc59a5a0b51465e87f2aa2548e8891222f82f49a87f4c44f12d23c2cc2d48d09e554850bb0be4744a9511c4524a914f4fc176a885dd572525d43b9312ca514518a92cc26cbd157166468b0a4623a9c85e88d27e4c443af60bb57d2d47c53caf9490e24b453cbb0afa8a8f92913f23e4d85d8fe11a59a262be2625fca899156c5985b2aa1dc448852ae13c52871152256479860b547c4088514a30c23533464a7))
(br 154
(k 2 3 0x51c8a95b)
(br 75
(k 4 13 0x9189d93117a1dc3e94d4549694723646419893)
(br 157
(k 7 23 0x21c17ca30c38bf94925e27c470ae0cc6b2ce48c5185f2bc5a807caf2cc1acbd0af2928c815e4785793a1d48c84d1121fc5e90ebb8578598fe2363187312328c42851922286478891261544751911d11224c4e8bd21c475671dc2148d47c41957)
(br 143
(br 87
(k 8 19 0x488c691517150c9d0fa2a24bc9898d0c21fd5f07f5149c8918772f61145d94716650cbd09b14f48ca38bb0a350c59a5a1234b55910e15f28a3f9252a26d4958392ae1f4494a88c625a4da5214613aa18a7126aa827497afe54896a322a22a256c2f57159ccb91916b5dc14e4daae04eae2ab96122a2eca88319155dc8c8bb8fe5649796b50c2542747f1224fc9596751c51c259520a359ca392608e22a29c52c3e9662ad7f0ee24a3191907d24c18ca321d1d)
(k 8 31 0x12309f9292665fcaa9751c4a70e65ac298a30a944c2692d25e24c3e976294ab8655512524bccb87d2be5a84a5231dc4a41c51550c2ec4a4a90948e228d572ce60cb587d2ca0ab5454732e1dc4a54310a4b4469661121c44286712a2cc3b92d30429c29ca91262cc428a509f2741dcc911a57c978c11fc22a8e88d2f43181d47129e2f422a2545592548c9d0bd4a41785190e05e1887f1524bc598c111e3249b18f16a46c528a91825ac3e88d2be59448d2f22a5f519))
(k 5 17 0xa3851d4d2ca5c48e9512624ad4312315f44c9b0715ec28e57d2b4a4454a90609768c8c38fe23a8d977))))))))
(br 96
(br 93
(k 5 22 0x4948f9892fe5aca78bf0ea204af92911d4bca194d2624e84a95e15c2f4770bd45c89919)
(br 71
(k 6 24 0x2f64d4aa89525250c23eb38a91234fcaf93b29e23e9488313a524a693512546c4d52b095a4a4384d49d43c56c95a2e13aa184995e5283aa7a0e244931)
(k 8 28 0x25224caeaca4ac9187513e34c8c96d11233c5542a48c92f2462844188fa4a46c51d2b11f34ca5112256b684096617e46d430812762a42e9594f413a3888d28621c4190f1d423e56c4994a2bca19191f41024e87b0a527c2747710646c878af2540ee8f89313a27c5f98914311f21d2b23643c43d6d14315ea396a8e88da9a17e17351c428af2de27a8794f4ac988691251251d52910f29e3b8b32862e6524598692bead84accf48c4953312b21e2cca188512a53d194d409f4744d9572ce54c21d7b07a2e4a4856d1d4fc4744e9911725244b0bf4cca794d2be20c9d88c9791021fc5c94929e21ca994d28e4ec9499e4d49194a4f4989134b41524645a85aa6a67931172524a689529e43c598872268b80d68f95e2ae51c8313a1541064accf0ce53447d1d26c6989ca860be20c4a87f1a65348b94321c47cb307f44cbd)))
(br 81
(br 115
(k 6 34 0x2860c904099259c529365e8632d65645087d10a46c9293b10e23caa9170961c4468ab24627c488a947c618890892d413a8f96616a498a7)
(br 161
(k 7 26 0x24613629c558a525e1221ec53831a5e1f4aa897a7a514770774ec4f4338630fa0bc2587b2724a47f165224ac85e8470c61bca5859aae0fe69859936244548ab03b93a64a3a16a2f4870a523c46a3e20c124bb13b46ca689ea6a46498897)
(br 146
(k 7 26 0x2a4598af29259cca9832ca5c49d88519e0be4687f08d34d1f2da4649a88305a88533d2b29a17125243c9d11253ca686d0d21fc468a510e2549b04f8af2321fc545772949a8bb27a23e8a857a7621ca682a4a533c8f0bb0a916a6792e11f47410e8f96d29e4d4a68af13a204b517230ca7)
(k 8 33 0x1129c8cf15223a23a8b93d52c4553b17609713a10619e2bc18b2227a2e8651174d45097a15e618b90bd25447d390cf2252f4ac22e8f82a4834bcb510e12a2444d88516a4547701528ea3e17cb3a5e21c9f05aa3a45ca70a5a3e5743693d2a663c4f96613927a5acb29632a634cb097aa784d52f5241369789ca9634caf93b2da5244553525253c8ba4655407b47c6792911a4749e92f28a5e9152da4d46189713a4ed2d08b96a14a1751f0692bcaf94f25a2142951546407f2bd1d22a25c678b529e57c9e9552da2a44193551c19e25e4d4a594f2da21ca393b4f4bd0ee2f28e846a322244788ead6584aaa1e19e12b22e4d8cf56ca496d13d22a5c845cbd2544389f24613d2f50f1151364eca493928e1dc4390623c5984aa5a29d3112905397a4e44793d16a30cbb88d1292ae5ccb1a3a54d2b08f4bc4f8468d347c4a48e87f1562f4cf29e4651b08ea7246d4d))))
(br 141
(br 139
(k 6 16 0xb30852da5441f48a91d5544548f0af284475791472aa5b4bb95f2e23256113328e2155925e0f630c6788d266125310bd5242f5394aca794d)
(br 61
(k 7 23 0x28e4fc9ea524d43e88f2be24ca489d17a4bc46825ccf13519e5f86f11a17e4a4a710617eb984d52f57c4a58709711e87a5627a25643d354c423a51d2b15ebb82a4b553c4551913d186a186985ca2a2949291928625e5a9592be2351f0b50b53245e86311a23e699730af50c618528a72fc448a1a6a73923)
(k 8 31 0x51c0d66791f1351a6524a198f27653caf89735a4784d0da54c4ed191861f49191329428e4a449899a26a697f102224a18a388f2743251f149574e706493511e2ac618cf2fe8a92b2524c4a494f4bc32423e5f91e4a86491f2baac8a494d23e39c8c96a1ceb68999130e747cb689729e4ac5449a99e5745991a25e4a49a89499e5e8428a188f1529489496a33c8a9512da46423c2f4a99634bd3501a4854d427d291ce464bf12f23216a7390214e10a8f92b0ea23e5e89a93a2528995119e4655909f19e2ac618bd23414e7394329e2fc4e8bd5353d1350929474d4a895d25e44ca52464ec989190cf2d48fa1e27e43ca18770bf33d1d)))
(br 94
(k 1 0 0x0)
(br 166
(k 6 26 0x29cb91663252527a2d44896327624c20c4799e464a18bf2aa2ec0ea294af15258c6188f0fe2ec598a72662fcb795f2aa5249e93b26a33d152624748b939)
(br 139
(k 5 13 0x12a33c3e8bb1331723249d26a4b49c89b262464a494f)
(br 135
(k 6 35 0x2460a7a5225c9192b0e2604b49750f69a97b2b6544c68a1272514d695d23a52423ca886522610a919493061723da3e54c5ed2f2948c96d16a08f4a44d4cf4f42746791f2daa388f97612323c5d92a9293b)
(br 146
(k 8 25 0xa52bc27c2ae4e999474bf1561fc538bb0cf0a218c9c8ab2342949b053a3a4bcd305f93a4a8b90a506533d230874ec8aa3e0af177136a18439521265583f9662ec5c85299e19e388339a61e51f12327c40819ccf234176a188d254c926a25c0bf2bc9ea524d45d89fa3a27c9988d09333c33ca12924b453a561a65b4ab93528620c4ed3939c2bc3889b19e20c5597d2322a4698891294ac4cc3ba6a09d294970b91b4968958fe14a5388f96613a4a96d1764f54f1290c947c4f4538812e239c6798913d5b44bd352325a867a4616a52847cc92662cc2c8a710627c4cd471021d4468cf0cf25651c25667a5e4fc2c95528628e948b34d4b693d27427a4bcc919e25c539292e25b4738d32322d5150691862e4aa8952465c4468da1922548c93d14e33c468e74b485)
(k 7 22 0x4e9651450096bb8ee8faa222a50d671362a469a3a23a9484749d4f4594850a52341a62951f2527380bf55d1511a48d2b19e9a84546797e2a4699331762ac970cf1724d519073a3e59cab93d25220c6193512e9694f2920c945531))))))))))
(br 135
(br 106
(br 118
(k 1 0 0x0)
(br 93
(br 137
(k 5 16 0x25e4dcab827d1f2724ac9f97726e59c3e90e464598830ee02e468bd)
(br 87
(k 7 22 0x24a318950c31665aca992f2760954a45e9790a6504c793b23e9584aa8e38894afe2564ecc091d28a4f4b68911868a84c85993a2445e8ad23a1663b91f2722553704a4716442994f2824e44a91f57c9089184e9669883b95323ead84385a5172648e9312fe4f448859ab60a69b89f12a51c2f91f2a42cc7f08f15a14ca795b0ee45c2b49b87d12e14cb313e25519)
(k 8 25 0x1252525f4ae95532628c3188327aa7953166252ad85488d047937234c797f25e57c4dca928e9886313517c1cc348e207123cb99470fc20c4d03492e1065495f1024e4388bb89ba2e1342984f0be1dc5b28e5983bab60569662649c8a915625c6191e4bd1904792e53cad92f0591a48c8d69d8a98de0772cc4944a96b2525048724615a118ab04690e1dc9595b13a48caf9468f84697a0b325c3b96717a4bca38872a6494558fe09191e9295b1865ac5192f0be57c3f8a90205571225c4218ee1f43f8b30e62a24395b1934ec2cd5f2d68f8918ae25c15d2b11f4649f)))
(br 140
(k 5 21 0x3048d88d2fe53c568952c654c9288316a44c95841a6a4bc6193712b25c50917)
(br 138
(k 7 21 0x11e20cb193715a11f24e59859a765942cd3109a07155d2526e4e8599522444582a4b321c10a479861122cd131292d447c750850268ee10a9587124a1d49baae28c0ae9592530c3f92e11e1ac8f8b313744c0fe264b31252a451854a2648c9d0b330c5a84ad6d23a4f4b48911921dc2651f16a17d352bc0f23f9853224f44396b25e44c2cd2715a20cbd)
(k 8 26 0x25c4384aa6a19c468710b61dca387f24e276494b30c94dc16654a3a2145e818d2b28e53c1dd372b606b091644a595565ca797f28e254ad8772bca2835a3a26a15e0c92bc8f0770af4d4b31064ea4a0ee3484f8af1fc4ac9b8b511e508358872fe514ad9370b323c4b90a0b523aa88ab06b27a548ea26e93856c389665ea521924952104a49d94712aa8860a6a3f88d26e182938449521c41469a849535274bf838983474252a8ab61515dc8d9474ec49c9aabe24a43823c9d4dc56c8d137112549661460713044889d23c57a460e2568938af15621cb58530f65fc9b84714618c469391525a84dd3503b93a3897a1321ec4897b11a18c398a910e4d44493724e48c21c9f17c204918918712be51c2b8c91222b45a84727c2b48f15216a3993b0c621c938d60bd0892ad231d51f13d0a91124c413e4853d2cc368a297a6249597b0af49413e3faba1128e9374a413e54a4609d4a52f11f23513)))))
(br 118
(k 1 0 0x0)
(br 146
(br 142
(k 8 34 0x1662b611e598650da13ab98c116a13a3a84d92a11e66a522349a9270c959c14254c8993f13a4a4549662265797617615e26d2922e1d49a8870af51c93a6e09b4a4548c90af2949397e0b18a32464c4cc85911260aa24d43d89c96a624938a9192678578cf60409b2d5290fe1e46688d27a324548a899e49c690438af2745d96b13e1d44a9392262466685297b1fc648478a52fc544a30751522bc23ca51821fc5f8b34d426c4684494665cb509b26a678b896b28e18c9a97b0ea33d2718324e4e4ad47c334284cf2c626c8982ccaf2b51904f8a507121cb30ea16a4b84d99a4dc23e59a522a28d8bb1860ad10e898f60c32744d97e3062ac4d8cd16647c5aa6a028ab620cab8430d625ca528e1bc5a8bb0e230c3d88745c19a3f9a526e4bc2b86b0f6224419ab32a4f49195322626c4b9310de27c458871762fc3c8710ea2d4690a520461c8fa4e33cd9)
(br 148
(br 102
(k 6 19 0x6b23e4787b2c61470d61bd3522e4dc851561b4518950893042544c97622e5083b8b32745a81a45d9311561fd351b22748992e03f93e23c4c89d2946093618227481)
(k 8 27 0x28e4493714222cab96d0822d46c8c312eae83b92f292186a596d11621c47c5994910e3f8618f61925188f93e1526c84793625c9d0a317e6794a09d23e23c508ba25c368bb32a4a86787f2ae23c4488712e2a24a8750c630c5d8711a446d310a589927413218c32a54a9633a52838aba152378358f644c9d36a05423c972bc15723c9d5ec55c6916a36413a4c8da13205d264af29226a2a25e3644dc6d33a554be91712e5251904c8134578c615e3d8970b354c4f85588f9662d45192b186cd93a11e1664c9b21466794a1123483aa620b5174954d42ca11e2f6544a09bd3524dc40a3ecd8632aa2cc988a12748c8af0d2264c10a519e2242945f89f22654c1acc319e28c0e25295e26a4b8548b20bf2a4bf87719e27c579732a628c25c9b08247d5509f0c62bc4b89b2cc5093a464d686912a428464a55145b53d))
(br 154
(k 8 27 0x4e97e26ccf048c8f0ee33c9d0c123423d6b04793a2d85296616b294bf47c19e4692a0c133d6d08f94626828c9d32a26cc08751725b43c8951825781d42747709a254458b519e16c5787b294b693d17423c69023864a3e09d47c4195228e5cd3709d53c2749709e1ec59d6d2721248c94a104c08529722cc4a86921410e2cd1f2922ac4b9713341468f84797e20c618b32da52c9e8fe09b1173062e4978618b35448f12e51c2694a33c5f87127a6c86787f19a25c5195310623e4d86693710652cb195353c619470872cc33cbf0594a887f0f6ae88f294950af19e4285989b17eb688d264172428d909908323c468711463046485b17e2ccb884d10e5296d19a9580ee4791a2745f92b1b22bc6084f9321d4bb)
(k 8 33 0x2342951f24e45c5d8d922a26447815122ea0a2a4ac504b332e54c4393713708e67897a8e5288105f94a938a123e0a92e4b18c325e44c958a148c5d82fd2f11517e33c5994a2824d93711751c4557d1572ec5451f1022859511f4c447c8d1272d49e93a10e23c6195105a2e4468972920aa3b88514a1c49e89b1025682fccf23e4dc9c97d1d44a82852f12f2a55d0166166479524e4a51461dcb889515a454ab92716526d172ba2ca468579764f4509535b41ac15d2745a88a8b52bd1f3569183aab625ea984eb061572758d17b5f42d456a7a22ab689b84daa25b4cf13d25ea3848c9595b29e4dca996d6244bd3d15a3885b4cf23433a5f4389734542a28aa5630ca78b328e8b85a88f9525d82fccf12f17326d1529e2cc7f0978bf2752732427a36443af660c5d96d22e668575150ad36519))))
(br 141
(k 7 20 0x2cc2ccb517e988cd13d5743288e99e1524a88514a57ca48b381ed314dc6684e91e1323584e96619a948a54d422e4c415cb517e5dc2f45a92e9a88d0d92a41accf26e464908ad4aca794702353d2722fc448b6a526145084e8fe8e8cd0d92a45289910a484af91944c0951723984fa4214c558af0c609d2bcbd0b519a5185f8fe1466784a94a0ee52433d374653515a44d1f)
(br 96
(k 8 28 0xb312b24e26c2521414d51f29218cadaae0c6a283ba4e134508bd4c4bf96b0e26687f1350ee23e27a9c87f139625292a66783352b13708327a9599e51d2f13d2ae4bc2f48f8b309f2744d97f2d64e5312d4274bf12f1762a4469232b22bc439512d62d51309aa3e12a4d44488311e4dcb6a724bc1668fa5219e9385ea2623e44cbf15217a1892a415259aa212326ccf11a166938cd1552a21c44a8a94d5571351669d855d135ac55c8f2751d16d33a644aa894a7244c9794a0652345a8a511e09f11329433cb54744d5750a55542942e53527ea288e8a51a42d53d0b32fd1f05a99e57847d35264504349172aa9594910ab0833459a3e2ec9784196a56442a32095274a78b30ca5144d92b0a92325ac979610c626c9595523c5e88516a294ad)
(br 151
(br 137
(k 7 25 0x2a23a8b515627c3285ea7a57c938bf0fe294a088528a15e24e5f8b908e27c359450ea2d45d85acad15e5e4a389f2e25042b49d10a648bb9472c2be84d94a2f2574710c94f43651d0c90992b45586927a4746c9528a82bc4f95a59d3906c8bb2b51929227a508ae912262264cd0af1924c45e8d917628529)
(k 8 29 0x17209d14a5f86b27a14c4f48315a2e4a08c94543347f28e09b17249c4ba2a2a45694723230c469462a2464274bf47415a28d2b17e5d85855729228498a4615e08e95e4d94648c4286b28e2fc5d96a08520c8e8a115e67811aa886f19a6cc9086323a57ca315e2144d458c58cb4898a6a2b9d306e19d2b2ca5ac06f4552b56c4295f0a325c4ddb312b64c1dcb50ea4e4bd8ad9b24d890a4649c5f8c32f44a48c851855c9b2b6464c78d92762ec3fa5630cb08bf4555304ea6230c3b93932251c2f69b9b215225427c61a5657c2f47f08326c58d930c354c26ca324e1474dc7712926a8c83652b0ee47a2a2ca4688c95a19e25d2313533499))
(k 8 31 0x4ec8d464c69570f61c43fa3a51ca095526a5d8b294a4ac2693d0c32bc4595110a1461464751f24e2b4bd022e8ca3a27cbb1d4176334988a89831d44c95a14a578c307b54c9194112a214aa9352566c85d8bd2a22bc9393723a9482948e95127a8f9120971362f427d1f474a99472be3349387b192294a092322e4ac429292aa5149a8579125a8bf05ea6a47413b644a295f1424dca493d2b65e97b24e4645d8a517260d1f0ee1ac5f93f33c5b42ecb597129e4ac9b94712aa884ba32324a091f14a5146692717e27c3f88910a4a513)))))))
(br 141
(k 8 35 0x29229c5493d04e8af2fc544a70a72d42d4970c612e6984ea4e1f455a5213e29d1d08e9524984999a23e5c82bd29266474c906495e2e4528ab0a74748913701fd4d2a493893112aa8d324a4f427d2b0bd2522384ca262562fc6b1555444ac555732a25849e894a26bc85ea6225257c9b91e17a2a42a4bf47417a4cace10a1523f8529061528983f8d61529888111325c4582e92227a4485dca5544265270bf27c2fc950592f4c908914e5a8648a907b2d51f45429c4c91a1714dc418a90de49c3f8b523e27c949462865b4448850a72bcd526a37c5994f1b23b467919)
(br 154
(k 8 42 0x28e26e6782745241f4c91152bc4f97610a3f83f9362ccdf0a32a45f92504555124a2cc4a8752e26f9412da56d1d4ac2ec4ad5131659c4d96948c2928a91d11a2a4790d494545c990df15113a6492f1324fcb48cf4cc23a6f9261152d24952b2aa4fc6789922e5388a8990c959c9b8cf31654491a4e2245c8d91da22a5a4454b48c317a4cc47a5e2fc3f89314e5249f8ed19e62caa8891723653d1150b513628c5792f37a2fc4f89924e34c4e87934e5746696d1264f52b2462a44488d19e3b46c8b929a5546492523a98864a4226eac8958a7292484a395b2869c94f1824a48f919)
(br 137
(br 96
(k 1 0 0x0)
(br 111
(br 138
(k 8 27 0x1410bcb024f45d8d54bc4384c9372c25b4a09212be29d4d0f22820af25c9ba5e2b4545852c25e8a192317e1514bca094d2da57cc926648492aca14e4dd7315112f091534505950af514aeaf22b4c296d2c24944bd6909726e4d84b97e16a53835a7a4cc2754355c25c359260bb264a188b2ce25c4d88512a2b45a8fa1414dc9599b12e988274bd12659c3f87d10226c4f8bb16a2a2439451573243244a8bb1129b8448d260c2f57115a8e89889f49c4c49e9452a229c4a8ad46459949)
(k 8 30 0x8e8954cc214910ce2720c4a78731161e44392f13a568998a213a2e85e9aa1a424c99117284474a90d52ca3a8830a74ac4748909322e354a288927a6488e93e17ea984988e98313f2f49595f4cc4294922e25e508a89662fc4bd5b2d41d4325572bc0ea1a4a088729cac8c925a918b397725e25acd88b88714eaf9492e626e4bc9d2fe0772864ac998bf55cb989295e2725e94d29e57c9b85a91d4c42d5191315243252d0bd2844c4469321322b45e9892922242bcc926254ca092f24aa289c961232264b49732920864495f25551011d25523654a6aa236a9786915e61cba9691522245451713269410d851814645b42bd1930a58432aca2a26486493a524474d51232624bd45242b78578a68af4bc499491920fc928a110e9e82ccb0a2e464b792127a4e4ac890aee256c6897abe5fc9993128659c2f95329e5cc538bf56cbb))
(k 8 26 0x8a88a92647c508bf0fe2e44e897a6623423ea094d28e4bc3a9592520fe4d93917b24c9988d0948eaaf8454c92a44bc8f93950c2865991f2ba234979121a624c4e9723349909589d454bd027cd329e9284c91a1a68a91f0af1ec5495f29c093932928d3286a093d2521225e8a911a584ac95f24645d2123a13612126c598a7274528a90752bc4f8670a722c19c8913924c2bc5499224e4cca189b0e24bc3a87f14e9282cd1f26614c3d94325e22c3fa5a6a951)))
(br 161
(k 8 36 0xa72925544a8831422a49892137e26cb895325e959372ca4e4968bba4a2b44ec33c468ab29c9b8aea322f28a88327e1929689b1374bd1d0a393754559046a329e829d2b22a4c49095f29e554a493d25ea088e895931455270bb1922464bc4c93b2f6644cc9772a65043ba2a33ca49372ca5e82745ea56599be2ca4646791d56c29c959152b24c4b797f11e4fc6795f29e998a689392f2ca624ac95b0ee4951d23257c9e93929e4fc9b88114a1ec478c119e4ecbf1b23b49491f)
(br 96
(k 1 0 0x0)
(br 106
(k 8 37 0x2462a25998b09556c988872e65d93d27e4bc4f88524e8c8b5119454a789e9422329089117a5048e8c91ce1fc4489d11551c37c9b011e57a2a1325988d0c92d4448951062f42ec4a8991a42654509754c5352108351c4dc9b2aa15e28ca7955242514ce93b2929784eca2947455271474c45494127222a2243485e93a20d1d0648992e622ea393113e54c9e9212ed2d11d132538a104c96628c5388a86f2969192f23a2145489b1428c9be1662646484e9762d427889142294568a911a49c3a89f27e29c9091918653d334ac454931da4a49291f)
(br 167
(k 2 2 0x678a7)
(br 152
(k 7 34 0x9b324a30e64a44196330630c999532762751504593b48c9089d2f63345c8c32a23244c95f25225e8ba6e2b4598bf0979be0bb1666f8bd17e60c9795311e28ca693315a4f4ad8d9474a093f13657c9491719e5649c91f1929585e9a628a4ad1904b4e74549191f49c7688d)
(br 111
(br 158
(k 4 12 0x1235c49d9592822fc5392d1422ccb2921)
(br 95
(k 5 26 0x584539272d2514bd15e5dca98690ee52cac96527e5049685ea664e42a4bb11d494908b315326450949)
(k 8 30 0x1662824189da6e2c620c22e6489928cbb93b14515aa0897045cc929a95a921924f8ab2a61694ec5589f2cd1527e12f4ad3915b234192958952f29682b45994117a8aa420b323c9314d145234bb89328e54c4f87725e99824a22a2d44794b15653446aae64a2e1fc5489927e4e4968b326c2cd650b89652828a89b25e938a885d8454c92bca085791254c544b313b4849984ea5a1d4b88a94ac9c8934741471e52b126204348bb112539590b52aa1f435925152254bf87f27656cb395f0ea2849784a88e88ea56a88a91222ac3d89f12d21cbf96f12b56c4988b94229aaf9731374bc5397652424caf10a49c8aa3215213b2d45791914d23cbc87d26654d371322f45399e03597a5344783a8bb296649411521765a83584a92d2ec9d4ac4644dd1529c5e47708e97692897937232c582d453af26149093b51c4ec9299e176b28a39424cd23)))
(k 7 21 0x5199234c8f86d24e51c41827a4296616d214b50fe92845caf4b43e827c939664ac9493a1372d51d023d1f3244c952092a5e544318a92bc495230ee20c9386d23e3a85794e09f494ab13304795e4952f14e5acab8b330c0d32a64d9924cca294d28e4f4939370ea4acbd0a90929329397e0a09668f8c32462545a826c992f45494923a23d61))))))))))))))
(br 137
(br 95
(br 118
(k 1 0 0x0)
(br 133
(br 94
(br 111
(k 6 22 0x29c2544b88505910a48865029c554e4ad0b115a16981082272a2aaa0fe266aaac20911e41d448a72c483a8c607515a3c8994c40ea988d22742c63a95207f5dc9f927152274cb8ad5244bc118a886a2642c9062628e8c9)
(br 136
(k 7 18 0x27e4e43e85e53f5549482e53927a2f2978569436345acae89fa7220cb692716b25ea2853a7aaaa5a13f1bd13d4e52f282aa96d0c24249992215b2be968ad2665154d05ca5e2b65392921227e99a9e0ad1d49f8612125044e84ea4e2645999207d4bca099129a2cc90929524574a2949212504ba9732726acbd82b5a757c978a198e2aa9f8bb9928f8b893f4745545485553f474b5)
(br 143
(k 6 22 0x2b42864c8a8a72b898d262968b68fa25abe8575372be50cc38914f45c4a1a922869f853863a72a089389d3244b54528e2729094f16a14e8492903b94e504488a91b21f51d)
(br 91
(k 8 21 0x13250c9f9270914bc428978b2388528a193a1164d84594e25e2745311d11c22c791324a82648b08c22c4f53112e5dc1184729e4bc9f83892d2122144087925e4fc4b8f6a682447b1092a412a118350965048483129e4144c9160a710a3a8952d639c2e86914a15c6c9412122384e87f1dcb907b0848e70ba3d93724e1dc91021a7e5a89d1325084cd2d13253c5ad090ee5142594d28e4848286ca4e4544e51d07b4fcd314d1091fcb303a94e5844a85d0ae1c42f88103521c978d914a1395549107925c22c990a716425d8b1422ccad)
(br 78
(k 1 1 0xb9)
(br 83
(k 6 20 0x26e57896971187131574a0a860994153313351c4f5211534544e54d14306c15e22ca39a728220d3f08c1ec9f8fa39c4154f2b42724c4a4a8ec9929155097264a695f22a9386389bac24fc7387d47431c9b)
(k 8 34 0x2441555744bc1169b9852a6524ad88324e6c8a516615c43a828a8504aa9492a639c938871668aa8a4fcb58b09c11614bc5c89bada26e9894124e5eca4a5a2622a4a49414f4909050d947413222c5488aa922e96b27a4c49091d5342844a8a52c22441b8610ee0fc9788316225e4c8a38875042b95f1ce09122c588a51432642c8a1057505370871b23d8a617728251c2ba5e534638a10c71325883a90e39c13245a4e0b6298b306cad0971152447f02ba5e4749e94d0ea1742447f2145dc26e18e97af22b44c40d0ee25a4b89ba5264c992421b25e4b697129a4849f8b32929394527a25a3a86ca3a0fe4bcaaa8208b474949212c6998e70b11b2214bc90510527e3f8b325ea3a7211c5349492f0fea78829711ce848b5)))))))
(br 130
(k 8 31 0xac89697207b2144e52d04514222c910a151c3b8b522a5b85085696a988998b71442744490e1724f8569875ac2851d12d58407d2b44a9729380b2a495a4085098e1390a992a96972272aa8810da1f4b69321a4172989712be53cb092d2bc1a65c8ad12a528a68ad0fa49c50ca1176274c78a6a3a5ccbc8a1a622bcba8c711e294348992a426659422d3929e27e6395a49cbc8bb21264857c9e96b2820fe84a5a0752141d4ad604a785684ca5a5b4a08b5166938428a0ac249c9d1122a626e9c850af653d7330429c49cb723a54ce705aa924c4a29392c2554b987729e142939710714b48e9be0c10ee39d3313d37c6387d11e5b48491515e264aa92d2c2ae8274b725a39cd909ea6e39d29)
(br 138
(k 7 23 0x50ca38471664644dc1325aa9a29a4b4ae962474ad1372924a8a6aea1a72c48f1920b12bc5549724e4dca18a908f15a6149388508e2244093a11e529790ee132bd89489e92a648c48c95942bcb51432dc98a5e15f2144bcaf37c6745755925221c409791922629386756113637a588b89926144295324249c969832f221c948812fa5245ca82474d908f0b21e49486d1521225997923a1fce7)
(br 142
(k 8 28 0x9c94d18727a594a09552da222594544ba9692f20ea5b8890c651d3d2b610230e5bd3318ea184086d0b2306a19654e4224c7ada5a8ac8b52742a4254c14c42a4a0965142b88a5018d192da21c989412ca5689d4b4464989550af50c4e9b29f89682725895a3054d0ae28a2683e94a27ab98609761a43b8534c10ae29c3795e11e4485892a2b24e8a6b722d62622a69c96a61ca2b4e1872dd290ad272b883a9451a755498969102574d94dc2ca9b92d10e2756109105b539222b887528e1dcb28a910e5548b0aa821cae952a193728e504b4a7e27a9c96a1392c5610de15a5a47d08b0f62ec2b87710e478445553644b410e88a7e4e8569a71b251c4ea6229494a3e2aa6f851c6c8a52c24c4b295a908568df07e25c8f947324444e7)
(br 163
(k 1 1 0x11f)
(br 108
(k 6 22 0x2722664fd1110e5249b8a4955564648514a483096e5d4b28c94bca9ad639d2d03ea229384c95d47c19541112161265310b7484ad29e4a4428b5)
(br 96
(k 6 28 0x8f1924dc418b91665344f927352424ae8b5a725045089b0ad27437d750ad58c3f8bb13921c3245c96323227c9c9272952d1324a45b8b5)
(br 148
(k 5 15 0x11107d29a58888b3e5c44093325a5ac9c897262574978a5)
(br 67
(k 3 3 0xa111f39d11)
(br 90
(k 5 23 0x3e8a92a65344f95f058a929388317250c5997f4448488115a2ec529452624dc8c91f)
(br 64
(k 5 23 0xf6214b12ba53c4f8a7272224c19311224648895a254a683194a15a168a90752dc28899)
(br 40
(k 5 21 0x8913a6f8ad18e4fc37d2714e2dc8485c8ad47cac95d1621724c9410e72942b54d0b94649b931)
(br 150
(k 8 25 0x509624e4b08bb0ca1c44196514a5245546494d12f524614a68bd992b5828a554b114a18ab269c0fa3a99727c3521c4b995314250cc29191d4a6a221929383a9760ea444a71be0c92b25c44a9626a4b68bb2ea2bc528914e457c318df11e2dcbaa820ccaaa28455155464418452c20d31548c8508323a89519208aa0891141534ba8a5264155652b41d5310a695f19f49c9e959192589ce37a162979a931a0c92b42544b0d226c59a7214e5293115d284698af0fe2ec5ac9d2ca8f85b85ecb299f2225343d8af0ba27d6b14a13e0ea4784b1226385709d1dc295412be13a73898888aaa5045287749c31cbb11111149c738a529c27cbd93f0e75051f0d7977564a185d14a3248894129a5245d93f4e4ad1715ccb9)
(k 7 32 0xc928a2749992729ab89592825953d2926f89092f0f627c2e94d2b44a873a7247c5c8a2856a665542b54d2fe1fcb899f2e60ea9c8a72865746f850a422be9782a432489332564a48830ca1c4df1425745c89513a2ec9989f2725346394327e2b53d0e71724849794312e4c829d5f27250d1f4444e4afa1215a2e49790923e5289ca320fa9b931))))))))))))))
(br 130
(br 108
(br 115
(k 1 0 0x0)
(br 135
(k 7 23 0x284a3a3a674c585912924a429390752b2bc8224452cc23a1ec89504488929720854949c91e11610a9292a16e9b83a8911849582dd5b2aa1fc4a8b326e4d8274551551a4489321252824e95149c2645c97a0855b45e89d0a917a4c89b15125c5048f22a09d4951d172252c4892a5628e265270a94dc7d)
(br 164
(k 6 18 0x5b8a10f657cbb8bb1332746489ea4a26ea381f53350c959291414b40b25b8b319220cbd07b0bb4949514726e9c953)
(br 147
(k 7 19 0x1bcb907b1f45551106f07b155444912545547514f12d4452b09517a308aa9921721552e4bd4e42a42dca70e25dc4b89b2a22745c96a09ca7a4b51b28413a9ea660d31422a4448755544b89116e2d4a089d26413a5488315629c5a8a125610aa3842a822aa1d4c68f62fac283d9722a6504b09651662ac50ada10a5544e8a1256368428c94e44e52d1552dd25)
(k 8 29 0x14108f274a18bb1421b423abb95b306624a087b35a54c6496d176a8a4a5142dd371372fab08b0a5a2aa4acaea220b7266564a289d2c629c9ba7e4acb508ea4a5aca092b0954cca29152523e89fade142af82555125657cb89692b21ec5554113a5f49494523a634a1a8e2f45744acbd1422dc428b52822868e9474e4584a9af213a2ccac84e45d92b11e53cb69425659b08122466c5719b2544756b2be4a42729f9552bea389c87b144275111370b54745d9552562e2a793909ca7e244a112551d7709f90a50cb595f0f6648b2859a225e84fcbea3a10e8894f2d64a47d0b28b52ae4dc9c92b4fc92842a3a5ac2a28db362f44454f28e3484445851b4fcca98b14268caa9792d65744889ba9e2ecaf92b28ea988da829e89b89f89d0e2444508690f65f4bc9474ccb094522a5742752d0fa0f6418bb2564944947508f15634c951bb2d4b9)))))
(br 138
(k 7 27 0xa487b2dc568cdaf65dc95971252077525410a4972428a1aa62868e8a50b92525c4a88b32622644e95216e2b8a1a5a16e1432a42a5651724a45a94e18cbd09916e4785c8bd26c286569929b8bb0fe15a03d95abd97a27c1d55708b2d446cb2a8e5fc46d2b12b4b425571266325270ada622622f5530f64f43a94d2ba5c4b28a50754cc64856931474df055d272dd0f)
(br 93
(k 7 28 0xf627a999872b6294a09712ba2a4aa94515e15e294a08a14942d51d37c8793f0b5264254999092c219c3b93d1426089b9724ac94860a8e4b44b4a18c71be57c7f08e96a29ccd8284df5dcaa9a724a31cba90913240c5792d11e3048793f0ca51c5ca7212513f089274872a4508772de4ac338a709fa66494ad8b30ee19c4e96a4e49689f8fe25c94a222624ac8e95524a2cc1184f04e1cc478a106e15c578df0b25846389928e43c9c8b90ee4b4ad)
(br 83
(br 94
(k 7 32 0x4fc9b97d32e8d97b13653caf9032ea544a09270439525687d1272e42b5453125242a52b141264bc9090ad2ae9892d22237c26449cb71422bc458df23610a8e83d15a4ad390a90a92b40b23d92e4245c89d1361528e8c71560352b48b0a895a3e8a3854a3a5aa660b750c888e71bead8508b729239c5751d2564c529)
(k 8 25 0x11610a5b8ab04890a08b2b42147b2dc751034c41dc5108b27c2147d0d25745342369ea8627c1653325627a8e881a621492b57521229a4e53f0ad09b2147d2d42a42a45a95a5784cc854b4244429320958ee4fca993349c09f2e4b740c2b86923a2bc2dc5ca6e2145493a0ea08949c494a916e2363e89d2d41d4ab2b6264a106d10228ea189ca4e264ad8af12a2b49694a1422dc9b9390ce524418af13a0b2524ad136a88a4a5215d2e44593f2f64dc1f8b5a7a5b43389b1525445592931c2869e8b52a650450d2531234cb09af3164e42e5271256344e579252554639514442d49c87d15a20c8e9ce0ea524df))
(br 63
(k 6 23 0x1d4b708e4b42dd3d10623cb91422a4a885ea1e54c54c879822e24ad111534a44cca09651142dd1d0bd39c5c4df2743d8c7)
(br 78
(br 158
(k 8 30 0x3a86f0a24c4968a795d2f23b82b9365248788193e5b8af2a61a44dc5ecad2621dc969610ce0d2938a18c66489396b0e251c1712e4c91522bc8495d2066fc3897925254c54cad50c9594123a928b31420891425b85d24a5a4285090fa21c949491362e4348af2d424aa18a928243c8f0524b52b42b4a12064b43485711e2a55107734c25251d250812065a9691725e4b594f11d16a53d3310326ea085c9972fa938a0a5a116648968a0a4e2dc9288528e5545993e0a95dc9589f93e849821162e4e712726e4fccd9652a610a4a8e70714745096f28e24eb092b19220cbd0245714cc968bd043a866498d256192b78568c9256ad89fa361dc4b9552528889295312a1c45092d2625044882bcc92b4df)
(k 8 26 0x3193755c9692b14946c505472be34c51d4307d1829385b85b97a738a7a2216e05c95a244a3a86b285cabe182b485b8ee26c51c9f9311364b428e5ca925e495951504594d305b9725e8b89772568885485953f1a44b91b29a27cc90554b713e4453f53c13e988b2ae21552b54109f2d45952907d172888b3155262958a117a938b48774742545a91d0bd5c4df030911212564a494126e9f9af1a65e4df99b26210a2ae4dc8f2e465c7712e286b785dd3f13ea785bad637c3054711126e5446f97a2b8a091139d33))
(k 6 17 0x4944f422c8492a2d4598259426088f0850b72d447a3624e2d57d0852642d55d0af24a264c91311f42dc8da9224a52911)))))))
(br 115
(br 88
(k 8 29 0xa381cca9aaa284b29732f68d829d1b4f45354f2a229a5c54112d5142cd4912d584ae84ca3e13620d3711b4644b56b09950c6488c95a29299850cb723e2843189b2325744c949266848b88b715a4784c8b8899a2a4797b1422665c47d13353c554a197929ea28b5155504545090489554b484a3e2c65c48f90a08f5c52915d252425470814f42045699211514d424a924e4b4a48ad0912c62b51916a8d89385d16a4dcac8a3a8a524968ad2d653c6495127a1cd5307f0350b24588f2125ba5e25250c9396126e11c9987312927cb588f28253d210c92521924d8ab88f1d43f91908f19c29c4f96e13a938574a491e48857d512b449c4a54f5340b49492f15a4c8ae9434cd11)
(k 8 27 0x11115a4649092726e51c2b86d2864e4a68610ea2949785d25a14e2b49497a17a0bd0ea1ec9147c5a88b26428e2aa9787524e2d4bd2c619c4f8ae8a72b447d4108e0fe2c85eaf22cc42a2a0ad2a43f8750b21e4948630ba19c9091910a1c4a1a3a09b2d48e8b324e50c3fa4a266494c909b0fe4783781ecb50bd22ca70ae2b4338610b21d45c88f16650cb705a8e22945048882e55d24257c4097b0b227c4596d47c94932252252aa96e08b2642e51b091424a484b27a544bd0bd28425e5e95228e4289e89f26658c5291516551c969291d42665c9530f251c938a922a5685e9714749d))
(br 136
(br 111
(k 7 26 0x2be2889d14e1d4ac8b317a15c8e92125a504a296525e56c164b713216a5489e8af85cd550c2244348a90523a81a475266245192541689916632a5088eada2a21f83a90a27a4e842a9a256232aa8fa2564f56101f53d55cbb1552725e9620a91629e9922322d527)
(br 142
(br 143
(k 8 33 0x1434943642f26646482b55560cbeaee56ca285a8ad14eb2892b122b2595332720b549460aba1025759150c3f8538c935666551092aae698a89732de73cad9b334ecaa7e1434943f8ee15a21cc72d666c978495831832b4cd92f18e55892b460b7b0624ab293350cb996b25e624cb977272c789f8b11564f4625432ca27c9cb0a3066549cada05387b11ca88ad4fc398b528227a9c96b25e5e858ac208b13d29d552da5945e85692a644bc89e9892722143796b2da29cbc94214eb0844a4a31d71)
(k 8 32 0x35207d116349411c4488af0c65648715a4e48c89b10a2dcada7e27403e94e9e95b2a44d8851434cc4092f13a4e4750810428ea53af210e598bb8288b54f414e5686f25e10e5a9a32d6505550ad6443b8aa92e2321a45a96e6141124eaf2060ca92aa5e4568af1662ecb510a56c5384393a9f89fb2a1665598549412521c9795a16a5985692e2e85b850d250fa5046993a1ec2c88f1222ac813641768ca9a0b74fc4a82a53d21c4289b2845049982ed69494c48b5272464c1055aae2f261c4e863075574ad8d917629a9980ae538ea1bd8305b96a56c59987242275a70a734e559414fc23c972c450c545252d6504c48bb12e64855ac20972b221c5b9394f44fca11332ba584ad1791b2152534b52ba4cc418792726245694e504bd0bd0751a64cc538a91925689b0fe6396d))
(br 94
(k 8 26 0x5795515d12f53c438a7021ca7555270ad2dc114589320652b4b303d92ab69413645c44c93a1b229d2912b0ca5d44892f12f1d4a11454cc4a44e90a28a27e9992931c36450cad1552c43884704e96e114578a910a0b23a8b115a5c88490e08e6383a8a9a7220ca7029d5550d210a194e25c7d0b72cc5549f95928254c5694316631cbf8a755c2d45b9430a74e51b07d2de614a29394a4136388752665145a8a91565249f87f1664844585496b0a920caf96d29c254c706c92a2445895a12129d71038aee0950eabb881292514ad21c1c49d47c4bc6984252f0c72c5574ac1f4b69093365d4a29531330ee9789717231c3a9920b112b29c7b25e25e4e85d12f2dc569452853d08d890aaa29eba95d24e9f82996a544a09452b64a54d)
(br 66
(k 7 26 0x10e5acd383d88f8ea2856511f56c1d4b71025688f94e1b215c4a9192ac56d531322861ec5491916e49c508b310254d710ad5342e25aca295329a28440941152464ad27c3652b25a9282e4274c916a568d92be2652f2f22c417750c6995a10e9f89b2321b25b89718e1a44089f0ad29c9584ea5a30a5884eabe9e96f12b4a42e87f)
(br 147
(k 7 21 0x2aa1321664a99731a2861669295554408c89032490a4a6543a9712be4bcd91f407d14e9289912e4bcd9182a285987d13e998a894353450cb5133284ad1555e432a64955132484d389533634eb686916b27c53d4530a15a9f84f96b14eb8a3e5bc3f929)
(br 99
(k 5 17 0x9917646405d2124c9765a86112f324558a1a9a15c2e28f92b1562844a94e5b4948c125a14e5887f)
(k 8 26 0x1770ea0fa1ad4fcad2da484a2a3eaa93325253417210e534b511e2a63645c8e216a338ab4fc0aa4f44fa7e2ac94b525b48c97632a28a56d831564a45db1a0f613f2b51f66c0a28b64849e89547c89176465710b50ad1c4770aba9a95834c21c633648ca5a09932a08f34c1dc9955c4f8812b42d53d2be2ac47d452f24a423a5e29a16a2e49782649596a27c908a89725342b8ab1c44797104797254a4a27eaf96d13634c9d09d050c698672a65343c81c90e3a8ab0a914525232569820d90b2564a49390f22a44489d2b4478a10bba4a4c97925c11f15ca28c11161ec5488f8a8ad6594a79b21b2388aba5e9289e8a18a928a9294125e28a22c979120aeb694d4cc4fd5f12e648ad8aaa7e4cc959621fc1332e4c58a716612d4fc5a9b22042c8a12b49c8c118d2c44881629e81c4993642b8b52b5550fe4a4b7)))))))
(br 142
(br 111
(k 6 20 0x1554c4b497310a504a2a2a2ae998a1aca2629c8690b12ec548979920354cd3f0254791525e8c91769b857a4a5344b519)
(br 135
(k 8 28 0x1312524dc819410ab93a27c5793715a60889142b68970ea17617611f25e54c578ad494508952a4338a98ee18cc10715ac2752907d10eb8aa21165b9792ba15a32e2b52f03a95a04395a574558752a51f2a6634168432361162749888f0ae5b8811972141c4c94942a41c4ad1f416e45a726c81b21b25ba4a32e3296129a29451d1f274ae89112e1ec5d8951fc5042045286c96e13a64953494b784e8fe5742dc750c1254c49361361f48f826c8b4a49e97a2823651511515a2dcb11390b122c5d9452624dc9e8950fe4a460a321b22ee21cc69a32c2534b70b73041d4af153214b78a38b6aa62eeae96129a5485ba061122626ca2a13d2c25b9621525d8448d93063045d8af464142ae8d910e4fc9b93625260cae8a8b2a8f832e9896e6248f939162129274a12f4b5)
(k 8 26 0x4d99225e54a665e4ae92912e08524a5442596e6c892a824e8ae93f0fa3f85b94e12f4cc538d92f414c5497616e25e608970fe2545d91e1574ccae9452da29ca08a52c4294c70928b8a5e6c8b108b10e58ca69552425a4a98892b61f4b6a7a24ac184bd332b6ae9410d929c21c4f8a712e23c4cc592a49885dac231cad0428b72b42dcb14642860be5694e3043b89f85390e13c4c4bd1195344fc6f07527c2587718225c3984d9a32744cc539620bcb717631cc196a0a9b0e4bcb595a27e608772ae1fc50cabaeeb78d389e89e96909d305510a9214c4a4a514b095b25e2ee3b8a892a13a648494c1142514b588f2945884d96a1822d45898e16a5384d85395a9c80c655aee5e4638a7282564ad95d15226c4798f2d65c5430b12f411e42b2a1fd1f)))
(br 150
(k 7 27 0x818554bd1030c92069e8650fa588819820ae23ca09721032f47f10320c554911416a440ca513e1372b46495513a8f8818c91725d8acac60c732a3889713638a5b93d0b91fc9387b1a655cada4a0f68c85e8bb42423c4c9a916e5c51515b1192ec429411822e48f9094e440d294bc1328189d29c958d9)
(br 88
(k 6 25 0x10f04aa722b42f45a93345437ca919227a428690ca2943247d11521e448224ad21ea08aaac216e6c8594ad14a2d5190bd4a45748c98723c294569720b92bc5e97914263d094bc22a94a9208497a9e88f47c90903)
(br 96
(k 8 29 0xa3a1e5f4a493f2ba42421d4d2c22e4988ad26e09f28e47ccd887a8237c9f9333225297724e2b42cca195508747cae8591325a84a52f2da27c2c9095c42529790926e164c912f23e2b5310948a913223d2f26e5d8950a52e41d4a12749c91902dd292be2acc58af11e28487a5e5544285517246498a7a21e465450274b527a60c4787b2ba2a426495266928450ae5dcca88715627cc48bb2e22b4af85d11f3248908f88fa5e6442e933294b09391724649888927a3f959)
(br 83
(k 3 6 0x40c3d8994945e927)
(br 63
(k 6 28 0x5b85b93d05ba1e4fca68c724e51c95a622128d94929e9788796625e99849d3d47c2ca255155142654313125281884a72212509212f44785c94a22a6f88494d21e4a49ca4a08f29a4a4549474bcbb)
(br 143
(k 6 20 0x15d0c713a172848b52721925d88495214aae85aada15a6c8bea8e2e28aa4a2369e95f2b22f42a4b68a50d95443387709d23c55d392aa514c493743c69927)
(br 108
(k 7 32 0xb282b57b504939692a22545a89929e2baa388514223ca48ada4a4ac5d875266464af84c4a892b28253c9e8410fa23c99a4a24443cbd4a41f48193d32e524699512be4656105ca7a9c8b795b50c2b57105e9314f43a8992c24848ca3610313215c5d92b2e21d4409512d65244f55d286978b311e46c9c86f26653c50937242ac856a7e22a28e929332be554a191b3242ed45)
(k 8 28 0x13155c0fa2748a87910c4b82f15e46453d5b21222a428aa88913a5285a8692a52508515cb7846ca096b28a534454712dc9c97a09b2948f43ca189e816e56cb514215c47a4a2b4494a92740b74253d2b6264bd0bd2e42f42f48ca1e32443c5045e93a25c55c952c2214a9856a9a46429a87a7a18e5785a8fa086a188f56c2f4a910f2945c8548274bd29a2dcdf14a5744487d1024a42246f10f65c57026c4f95d2e21c5572745ba12262544429a51925c454d2732e34c95884b1650d4745422a22a2548494d0b63248da1e37c5287d2744f4ad28a4644792511217a5e24a4dc4292f11e5bd030554a69292752f22a2445e93d2724ac2e4ad05f5031521d43887b25237d2528a164478c72725049592127a4fc98854a8e2ccc926e9982522bd2f103325250b537c2d4ad056a5e5085ca7a0978e24c8c9292564af93927a5050910f152a38948af464bb))))))))))))))
(br 129
(br 75
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 166
(k 1 0 0x0)
(br 92
(br 115
(k 1 0 0x0)
(br 135
(k 5 14 0x13120a5b93715e1f45a8af97616e6c8992424648f8b1)
(k 8 30 0x2b4b297b2c24ccbb13646442812508a2a48ba825daa24e4b79092629788ca6e2d424cbd1822744f9270c70c9097932234ad12a57484aa2304494b517150c1fc638c92125284b4992f419c4952f2d623c2b89f2bc9082b5172a493a3e04d9432b4af57c4bc2396e09296ea09192be5c45e9b226ea984948d1312dc2dc751b29e85445688508e4e45292722e57c5589b16e2bd2f2ae4848c96225a544af8b7083274528c928a3645d89f242464ab943182ac8b088b93f2669295f16e15a6c87f2de1065cc4d8ab2be4fc5b85592729c5fc5392d266594649212c44949d041a4a6c99a25e2ec8b8b12de3649caf22ea31cbd02d4bb29c6c84796e3249cab61765788b95b55455c559390b62ec3e96f16a53c5797314e20d3d4443344f899212a386384949e93929ccd96f14f51cc393713229e9997f49c4795f09d1122aa49cd928e4e449d3d0ad1b25e8c72dc498c90c72ec6086393e2bd05)))
(k 1 0 0x0))))))
(br 92
(br 118
(k 1 0 0x0)
(br 130
(br 115
(k 7 22 0x53c488ad0ce20c3f8af0f66991714d4b4bd93713615a2bd0b1392f415a8589349c4cd43037a9e2848491128659c478af29246caf95d2dc524578b72825fcbd943136928888b724a4e4558b50ce24c4f87b4f40d6568b724e494c7)
(br 135
(k 6 23 0x6c84f42b64e95d2469289e9472e22ccb595d65caf81ac6f49cd92625b8c929a0a2608ad13209d57c8f08f27c3048d89393e2649313d5bc5ec3795f2ec36515)
(br 93
(k 6 20 0x4fc2bc45cc72b45155f0b094d2922ac579390ee31caaa2e8893d0af1932b5970af8ad45ca99231b24549e8770febd863a4a24a584af8ad0f6bf82295d28a2545996726e554a493128e3385493e0ee60943)
(br 139
(k 8 24 0x1611422745e8508ea1dcb72de27288884a9e28e4489c92631a9289c95e07b4cc37a5616e4783a89c84e45953c9f89ca224ccb709ca9e5bc9f8955144fd4913927e9288f1472a44b55f125272959b21254fc4796f2aa5ec4d89920c648234d3093a229998e08511e5383f1ab53c4d8891264b4888772ee31c5787b2b43342e65e8d92dc4fcc732609b95a57ad627eab98701d52d24e4cca39932ee5ccb594e65c5bc772ce6989f8fe045af29b973292274849630fe55c55c4a9a6a78ab83f8b30b71bca7a7236449afe10a3643652d17a1dc9982f11c292a69692824c49690908d2c29f9672c656cab86c88e1f44e88929e478a48bd324af88342c04dd3923c7527e57cb08a942c4e8b32aa4449595b0ee05342d4724a20cc1)
(br 99
(k 7 20 0x53c34c4592d1369393f15e27c4944f9520334f4928d35ec574672fe27e34c8f12326e5b8c105b8ea324254990535330fa4557f1fc5fd272de13255c9f03f1412bcad09b5ac15a0731d46992d2dc4fa662348487d19d5ac1dc992c21fc9191e1a649c3796b0a60fc3f8a395e53a1609927e4b44792b1062349ea722a4538a395e27c2829f94724e20cc10ce454930379274cd11)
(br 100
(k 1 0 0x0)
(br 96
(k 5 18 0x2722644d82f09658d0b15e4ac568ab12627c49d332122d492911)
(br 79
(k 3 4 0x16e46c56933)
(br 87
(k 3 4 0x2824c44586b)
(k 8 34 0x13d21663c2b87503ca723d81224e5652466c89cafe0dec19970d91fca68a784fc6698b49d3730e5cc4a9670fe5242389ca4612c9894342cb7029cd92455f0d95bc364aaac616e61d5b03d9b29585384f19a19c4495a05b8d91fc988ad25614129d3f49cab94951c42c8f017a4884f13d36409e5694e15aa794d28a10b334488ea17a22d3906f19c4aa6e51c3f96e9985e8aa83f97a5ba2a0b74dc4787f0de2343e8a52562d4418992cc27e2f51b2664985e54129a514b2899ae20a71122cc5088b1325fc4a9235e49fa722b5110d910630e364378ad1645289b15224c4a97f49451c2dcd925a0de9589914f1dc998a517a1ec4a81bc9f8470fa5549e92d08d364348a529c1ac7b0832cc5e8955c44e45e54f2de57d0b05926cb39150ce6982d420c2b89131ea786c8fe0fc46c6905917a229670929b255d531554444c94e5fc27a538de05b94e494bb9415c43397f132998429122a44a83fa2a24cab))))))))))
(br 136
(br 115
(k 8 31 0x27ca695f22e26c338b891709f4cca694117f42c1492624a5687b0af93e214338859265a89910b2cc5b8ab1232bc5389d0235671322443387b2929994324a56c1f92312555c4e49e8fe2664e8a1941266524b78de2cea6823ca74ac2ac47c6f49c42caf109132979a613934c34d1f46c07f13a8f89994e14c2290924a31cd32a24aca786f1664f45789f16e2545a8935741142c84d173122469410b74842455d0ca0c723c4295f22e4a86495a2ac5389913a588a6827c9594d1561b48f1322b4ae8a6a3628533246484a087f14f4e438846a7a164bd89d0b149c19258a8608f5944195b05a1bccc8471921ec9194324e5fc979a60bc8a12864f4b1544539272424e4b39361514e4c694328a49c2be538da53c9e89509332490a3e14eb881ad3d2dc1414e52727a47cb393342ccd)
(br 102
(br 99
(k 8 22 0x990a88de468ad13e624b28a88c613d23458a3229e5b94113649c242b294d12a55c2ed255e405da4a4ac5aaa24b49089b24e9f8b12a6594b592659c544938a688e1423889b2322b4b58b74cc2c2c393d0850a65bc388991bc3b823ace1548c84f12327c5685b2e68581545887116a2b48c8a127a144a297659c3b8631362ae5849ea161265e85a88e15d27e5c46f17a59c4d8ad4cd2f064a4a162494a10ea24abc8a8aca62d17049b4e2a22ae8594324e4bc998ea1444c9250992ec264bd12545d1f)
(k 8 30 0x132929332361945a87527229229a2b48d8470f627c5bd394cc514d913942c5c5610b54ac4e57511726692856a3e538388c1156504b29870fe5fc64a7a1b22668b94516242c8f85ea7a59811f494a48832ba4b4a994d2de2e29f9752ca4ac9caa22443a88f8912d44f8ad29cbd90b28616a9e97627a1391fc515190e250c568a88712429e8d329c95842a5a5840ad45c4987b2ba5acc689f2e25fca6aa250cbd8630ba34c6489b256928772ea478ae83ba7a978af92525427285827d794bc5c497ac22328b827ca752433815a22a8aa88a493a28a6c84e57910a9e84e9392543642c53d13a42cd294d13e2669392205942c244d924e2cc358a7292336a6aea26613a97917494b7))
(br 94
(k 8 30 0x2b43a8832565ccae94f0d5aaa42cc699715556cc2864ac2214a09090b74cc41a5e18e0a089115e63b0a428b32be1dc05388361c4d86f28a3d93910a2741dc7f1565044892f0978e263aaa8f853a5618e5ccc907b1741eca993328216c3995710a6146992f0a726c4888f95e28a2c55f1562462bc429b218ebb8932b46145792a037a9e4cc508aa9229784e92a504848b314e5ba7a1871395dcb394509d2dc0d4d92ae6143e9491d42dd0928207d53c8485ba7a504911671744f4b389314e3648509ea5e47cc704f4774bcc907d0a64192b5d40d953d5510a4bca089510b31ca287d49c2c4579a92824fcb08b32b61c45b9911b28b842c554b1055544c71332dc4e93210b2aac29752ba5cc9e8772fe63c1fd4f15e6745595b13a57ca8899a2e5154d)
(br 108
(k 6 21 0x8a0ab0a922c4d96e3a85d0fa24c5a8691622542548d05798b11e2ac428b52b4ce88311a5c45d8912722545997945c1ec6f0ca95a8f87f)
(br 99
(k 8 28 0x6cca727c24a538892663a89116a569831512c42c4630891141684d13f24aa6849469919654228a92e25345b8a105a2453d13d2142c51712517425e4589b22e47c489921a43787f1760539212868f9330e24642bd4d2f229a9e8c104f21450a4a2dc4f80b627c9587129a9294e464c186509a5bcba979144378630fe2c44bd0b234534930b114e234ae8a110622435a1dc3695a29d1f2461812c21c4a096518f1b49099947c5096f5f41dc3a88353437823c418a123ea890b2e64cc3789f2ecbc87f1262149905d9061dc458a913649c288892f2194498912de2bc17656a3e42c4cd3d0fe1bc95)
(k 7 29 0x8d2a64f4999430548d32868f8ab977132b88a4b1e0bc34c8f29a23e9081a62d943132b8a661764e89b2b4bf9632562be4cc3288b1362152d11f2ae59cc29452ee5ac3d9172fe534aa96f2be938b11551629789f12616a6084499219209f9411361dd1f28a264515172c6484d318227c4995a4ac4bc8f97622e5846488513650c69a5a534588b72bc2865d92d1221ec598ab2662c4378c924e27c951612aa254b58bb2428587f))))))
(br 115
(k 8 30 0x14f14d10624cb084513e50ca484794113e50cb798e15ea786390a29cb108c95a27c5392b4cc2ae1fd0b2fe4ac339322e28f897919292224a189d25611aac9a611e4cc8588313e5048f94a266544a1aca11e18e568af2161b4c90a6a5a54c4495d2664bca089312d33463a7251c48c5b8b14845644b52f46c57c504b7272534aea7a16e4e4bd16a02f52f29e54446a3e634a38b315e21463a725345b84c94e45caa91914d4b41d48f96225a4f897a7a1329982cc6b0b21b44a94713e4f4c90c72822145a8912b642ca48a92a651c9313a23e4cc3253946d090a39a645c978c719212a51c368ab0c734c3a86994a484ae92314e0c72947f1472751f0c74cd25)
(br 133
(br 96
(k 3 4 0x9f19a0d6638b7)
(br 71
(k 8 30 0x1712865dcb393329a968b72be569170272c79672d625a4285b2b42b46b2f225aa293131c6c9731394646499f0ad50c2b57f2825bcaf84aa3e29a4e53d4dc8494f0254458c914a69cad1615352d08b32a47c2394913e3a89ba7246414a1d49e8c91623652d1424e44989b1761dc2389f4cc6157929e18e848d5a2e1bc4195f2629788b8b70de224a789b292584428952124f4468b114a4e831ca08c908e48cbc8a71415241d51f117272254239375652d12d2dc8c896a42424a78a0a7e2c4af)
(br 91
(k 8 22 0x26413657a2a2846c8849172342547f07f33404d15e5686690a9685725e2544687b1411fc999094fc27e968d313c424b598703285e0fd2d13145425ea09570c250cc395a2fe2780ee9793f48caf048a2a5c42797908b3644fd2d0ea9b859d2d0d3454c389b4cc09e9b8b326658ca387b26253829a96a6e1dcbf9672b60f6ab94712d0fc3f9872128b83a9432aa5ac57a4214e13c5783aa124542588e15545ca69475ccbd09b9150c72b4c39232324245084728e9787f29429a66866922524508a68b20ea6c8de27a2c48c866a4e2945693753c0d22bc52a5a4549f)
(k 8 31 0x1924bc0f604a9c86116249ca69430962ccbd0de29c214910bd12a3b82ea8a10a418bb12f1d52d0c748431c9f29e24244829c184af1169c8ca2620d661c588a731ca384bcbd2ce50c668b14dc14131c48ca0849a72538a093e4c52d1412c4504cd47c31c5ad3948418e968af12f4f49fa9a0b8a865353d13e5954f26614e2721372bd2f2e626e9f8648b10e6698578ee234b3857a6225e57d1f05e95e4aa5a11641869a428b95a0ad31ca789f0952bd1905355522e214a48952664c52d27a2343787f17a4e8a180d66997916224c9b8470bd2f2be1164f94a2c24bd0904a93247c9e8710f62145396a18750c9382f4179270ae58caa8d313a2c46c91616c2786f1760595ec5496328e15c938bb0b64985e8fe27c1d95f08e1ec4189b4bd15))))
(k 8 31 0x1325352f176528850f64e4a08b103ba5e5b84bcbb2740c929a9793a5791b0454958c931c3d8570ea2745b9792724cc589494bcbd063a3e2c45da9e11f49499a7e15f29a5ea7a0c75348d93d2824e4b511f3040af534a48d90de2ac4a87f454588a509b0c9282214459492d61c46c87f454234a92be478aea6e49c1155052f2625b86645d87f2ba2dd152644f45b8b11b26680ad4bc9295e2cd1517611c548a519a5a81592dc9b93d454a68852921fd2f04555526e2944285928a5b8930ba4ad411062cca78b119a5e8568a53042b46693d47c8d8929414e423e4fae227a84866a4227a4551943c2648f94e2722dd17))))))
(br 89
(br 102
(br 135
(k 7 29 0x4d91d04d83793a1fc54c8d94726e65c2e8c152448a5224a6c87115a28a5289288a534365050952f4b70ad24a498495291f41f41125b8de1c4508ad24a9388d15f2ec24c495292be5345087d464129224338ab2be9e8bb1b22f41b84518251ca68a111b1f4b08ad2c419c5d92730e4fc4696a24e474b08ad2368f8ed)
(br 130
(k 6 17 0x17a8ea6619c8596e16e6c88517f2a24cc5283796e2346492d49442cc10b744424c2dc452b42565388323a524488c115a22e8894224e9485b8b50fa42c608ad1264449f0ad2225d8ed)
(k 8 34 0x4cca2a7212e5da3255c69a222225087713609723d2b1253251717750c449612625545acad07f5fc55d370ad0ad1b28b869a161fca986f0955549488588b94e2c5190ce15a44888afe14d4fc8b8772fe9b89fa62494b709988b9192924fcb8869216235451192445a9792562164a499a9a2326a895ac2888a49924c4aa937286af96f095222464928891421f45a8831564f804cd110c25696e484648710fab69572f28b95513e24c5d87f2561bc5a8a70d949498937252a084c54d143555471110ab1124c4a72ba5044b8b512d27c9295f07e2b43e9432de23d3d02f44c5172329f8770c64a44796e16c418ab12e2d4b09252de27d1d0afa5259c9f9410c62525e8254568a155c4fca4a7227a8e87f30e142bb9274442ac474a74942753705094e9694722e4c51f12712515a4fc6123242c4c51709b4dcaa87d30457ca68968d516a23c9e9332ba25d4f27e8d8ed)))
(br 105
(br 115
(k 7 25 0x444a78198ad08f494b38872244e8b706b284a68a712911f4f49996b05650ca384e90613a478948d2112398a3a1614e9c88ca3a09d1bc958d60b247ca10892861ac4f07311f224670929126488f90b11e3c8538be216579aa16e29c8e8ad0fa548478b70de5bc5489d2c247d15)
(br 130
(k 7 27 0x24a16e0af45c672524544d86c9126a87f06c96e4e84e4929aa2653f0991aa1f8958b75242dc8d12223a52833a9a1225482dd172b42bc254d93240772dca796324e57c9586f2668b92922a4f43e8972f4224c11274444946a92b192304b385393e4445e89746c1b25391150c7688f)
(k 8 34 0x2bca13545894109392b2668b91f0af057a1656ca193324e968ee4644185ba9e568a69432363e86f0354b72847f28e28e5fd3103e95e4fca79270564a82bc874dc15e56856a164b89694a15a4482b51f23c11f45c3e9111825350b0fe16ebf8872364dcbb9631364ac5894323217f42d3f07f5ac45d6f13723c4fd3312e8e8a79271b21fc1855d4f42ae5dc93a3e114579512d64b4a68871321fc49c8ea1653ca393e067192274d517a1aa57c8e96e27ca3a5228e2f423c96a16444a691927a84857c42494a3e1061174e4388b29686d1522744b53f131504a6921046a7288896a6e58c1649f96e0af45c4e51f47426684a560b711e85a320ce4fc95a4e0b8a228f8a10da4b4528952624644389929e534a38b72524f9aa5383046d0ae92930e4f4bd93f2868f83f2ae60c4c8d90fe2bca696b10e8886a87f45c49cb712e2548ea4a2168a8ed)))
(br 106
(br 91
(k 8 35 0xab9254f49d10511d13f2a6464b29292a4464a111e9293132e29e9b8a53645051514114f4a485082869274bd15751d0f2662b44751710f24a9c8a78a12c44744fc9b93924e59ca7a2e51cc3a1626e54c8d94328e5149f842847a4a8e9390fe4b44e48ea2e4cc43d270952f4610474892749288791d184670a11b25249293d24e53caf8ab2721dc8c94e22e274a48472164a49e8a944443c5085f11e1fcc09332324b4a489b88f42c889820c210a3791127c4e42f49893a848a790925a2c45055f0be2b48593911e738ed09d1624548e9372723b4df)
(br 115
(k 5 14 0x13a20c2ae578b107e1dc3687332455ca714f1624289f0ce15e47889)
(br 111
(k 6 17 0xaf85da0a45ccd96523a0922be5392726e12a225670b5a6e2f8a933223a9f89d09f28424c794cc2322844293f56c499d728653c9b9af20c5049e90561c4dc8e85dabe8a8ed)
(br 135
(k 5 21 0x8e83791224a8283795e51c8d9091293043f8670fa2b4508b50ee0b54a51913e0b54a52717a176468ed)
(br 100
(k 5 17 0xab88ba624943b96711f16c42cad29e11c4f94710b4dc4a9151622be93889)
(br 139
(k 7 27 0x2eca392724a474d38a913a4ac468a129e22456857aae26c1bcbd1114142ed370e61423b84dc16d6509618caa89914a2c42f83a1443c92523a174398890de4e48f08e2ac418478579114644a847a0a4dc5acc99330fe53c4a88c91e8592703390b2eca79552d64ad5f0bb24a4c5571052ac2f82c9572565e8859425397f)
(k 8 30 0x2724cc9e87720a66cc394f28e0ac8593728610b1422c44c89526e2742f96b28627c8891929c438b22a48e8ad1060fc398790fe3045d90911e2bc2345a82d51125a252849062528d8991af2bc20c330a766c444bd26e5644dc9508e96a2bca111116c938938bb19c0a24a48e8870fe538670ee27a4191e1766088895603e95e4853d25a222949152ce4dd5f12926e2848ea8e13d4445394723a5ec495271764f8242afa2261c4188f0c6264224a92862f4494af24e5c49c94726e4a54101bca70b54dc4183f42ca095713e9886a4ab95b27e484c394122a27cb39472bc8e94f26649c549251062ac2d95a3b51f)))))))
(br 100
(k 8 24 0x21e2d51f20a294a689912e15e8b83048fa522528282a4870ee42847a9a25c04b9362a50f474ad222282475172669285497609f44455cb512e4dc8d08d2c44cd5f0b120a9688284e4af2a651c47497139414c387d27a4cca79212b488a1615223e5295f15a25c999111624b51b0ad50c30456825d3908e20cbfa161bc45d1110f46c4a84690521ca197a14124a5e4378b1535151151b220a9490b49c1129c8af844a528891f0992444b48f89f10e45c5792b27a46857129494a6854c6724c47c47c9f27a4b4444912de53d27093a4a47d1510b12e4548f09514912a114a18831125691f0fa5885acad2a4e7)
(br 118
(k 1 0 0x0)
(br 94
(k 8 24 0x7111147c20c8523a2225789ca1217446d0f11b088a825ac2b90512e53caf2b40be25a25a9c95e4744d92727e1586f0fe5fd1708582f95e1dc6c90f2b48a91b27a47c46c9594e1f85a91713a42445c971362442e90f15a5089e887a8215c9992d2865149c86b06f4142744aa2a2b44c4a293d12e57c8287f0de53cd91412168884890f424274a72dc10b4b45d95e554a392b23a2d48484a4af43c2b5051062ac24c990ee49c5093316221e4e9822a61bc4b9792ca15aa48a08e21e43082093a1fca784aaee1944684a94e2845892b29a162176244ad87715e20cad11a8b8544950f22dc538710ee4acb28b0a8a1fc5da3a6f85b8b113a0b249c8f85d2c61bc9092b23a4f4a88ad4e4e7)
(k 8 38 0x9b85a8550ca4c4a288892a24a568710f214937c9d1655bc348589422a23f91d1492951729e2a49e88727e47c4749f28e36457847a1e02d47154454a4a23d29055c37aa25f4c38830fe11c1fd670be28445c4a9394dca989d29225cb127a53ca08652524949f8a515e47d2d2121b28a86f94922264c2785f2a64949588728e4fc478af0fe43d0505795a85842d1f50c1564f95f0548b50952ec1dc9d23223294a3a15ea494f43c08d2b51d17611c2d94f30e50caf937232228879620ce9989921245c43c7f04958143c45cbb4142d69b91f106464a498708e2750b0bb23e53c9987f2522c44e9094b419d2710522213e9696e37cc11ce2be4b48a94326e414949470ae4fc3486f23e1fc4688714a424858af11e264a7)))))))
(br 135
(k 1 0 0x0)
(br 93
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 86
(br 158
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 102
(k 8 31 0x14529a46c4f8932ba20ca188b11107d16b524ab92f10a614b11a61c4a1881132535332aa5c45353714312f5452d09692f2aa99a822d28f88b881286644b287b0ee25c4a86d0312ca3a87d1322d4a787126634c27cc73242d22c9712ba554cc89b0459365893a16b29c8c9271425342c9552865c49692f4e42055313948c4cc8c92f2a645cbf9412e20c69c8c949413a8fa8e14e47ca095122406d34ca895f4cc5254f0b250c4e89b4142225896e053abe8c8b889927cab90528e332a084cd054e44b4c92861920a650d3947c324af8b5a3e23e2992627455c56d392250b)
(br 78
(k 1 1 0xd5)
(br 100
(k 8 26 0x2245ac54545155224a494d2b2504438931271674949f12548d150fa22a5a863a9e45c1268aa3a11288859c8891224ca692729245d3315112627d2d08d13e57c4442aaa2588a2892a82554645372ae5845a858a465248b82c52f13e2c2a0a5a35425e589234442c5270b54742c47d26c18e0c4438835ac8b89f11e2d48e92329e2228f952162a18698c733a474c889715e26ca692d17a584a4a7225a5149c9872de25a8f8a195326e48c6b09f4cc5a89c95e26647c7508b33aa791d11f2f42e296a2e4550b)
(k 8 33 0x2326a91d2b61f48b92524e4ac63d2d25e5bca893322a47c444b393725a5448291d33e4ac16f2668c87d2822dc698791335248f15622a178771364752f050cb12da0cc388d34cc2183715615c5b95b24e21c4d87763c266b38be51c9c88894325a4e48e8999a61c44da3e2a423c184a49572b261cb58912ba224d529a2a2bf8a914326c4cd3924e2dc3b89742c278a692d156454a38752ba21c8291d1334645493927c2228f833a7242c3089713627cac85d29a414b196a22e17c3a94126e4b42251f0b15c43e95b2a65345490528e2d49ca9e2722225aa4a0b542c9695e63847429d2b2bc8b853a7248c9393307513929d1f11516447d7f057a3a4149cade05f42d4f0b72844754315d266978979625e893))))))
(br 83
(br 99
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 111
(k 1 0 0x0)
(br 159
(k 1 0 0x0)
(br 161
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 87
(k 5 27 0x8497a4e49b8350c2234d50d21e43886f0b23a9610bd2722c4b3a3a214449191422443388f1324948f8d3)
(br 51
(k 1 0 0x0)
(br 146
(k 5 20 0x7389d27c4791d14a1329c8850f22d49996325645c3e9550b220c5491f)
(br 94
(k 7 25 0x11b0cd9068f9ce59c42454af21aaa487388d2c22c41e9372ce0f68f87929226c548d61aa8b86aac6129354b684cabe544a294129a26c2a8828fa42c9c91525a1e5550e712b35446c8d1364b4265392163282ae20ca9272544e70e75843552311b534415170d542c39d092924b4a115f095a8e414a096329e8d92322e4b49c83a92a132858e205547d1d04587f1d42f96e2142c911)
(k 8 34 0x739470a12444f48f2ce09e5153708f122ab88491245439d1b2321229c848a461ce1b8488fe4cc39d1d0458f667c3f873a4210909617c489ce13c82a8e26c6996727248c8a93327cb72de45c958830b21f48f9aa0a794d2424f5332a65249194525a414a090b1361c43d8ab26e13e6a885aaa216b894727213c3f8ab85888b27c3888908f4e457c4b08f2449184889f1168d896ace22229a38aa25b846d292e208f2c51128e414389395bce711b47c216588ab20a5444cc3f91f28a5c51128e4e517073a165441fd1120a4e4830b2474cd)))))))))))
(br 80
(k 8 30 0x21605913e45c3e87542cae87f26620c908ab07916a8f84087512a4ac318ab10650caa85a8b25c450d2115916d4a4889aa588424a3962468a687d0ea2bc710891b4c706aa3a234419212a24244586d0fa5487b24a07f4cc458af34c1bc5791f0f2564a893312e4ac418ab1524e86aa362644a44e81d53925e1bcb7157132418870859aa4583b88325c3551d2562128d855a662525889088fa5255c979632561745a9052a25649c9090de53c5898e5e823c9288b2126387116220c4f89713a46c4c87b24c08f58c409570fe28a3c82a9995441e48513312ca396212ea18910e21ec829390948fe5449590512e5e8419260934442c94310a4bc5896a126928464b146c2c4b891b22426c9d334768d9)
(br 77
(br 140
(k 5 25 0x25a7393725e1629492b18e669251271da6a8830ed2ac264931b24fc9e91523a4e454933212294698b5)
(br 146
(k 7 30 0x5e4af0cd4bce708e1f44f95724c39c710f622c4b9430b50b5324a487d25648476915212448648ea099454bd9772d647c8e8c727250cb194f27e4244595b13e47859d1522e474d320a2946f87f11d1da2948288b22a2d4d51391da5b89d1b24ccaa8a9)
(br 111
(k 1 0 0x0)
(br 74
(k 7 25 0x2123245296116a27c4a5110a913ea28a49623b45255d0bd132a8894a0a53c9b84f88313a3643887b10a334528ab17a4452d0588b20b2a483526e1acb727e4cc3b52b09597a8a88aa3a12339c9792925a4543250924e4cca793f26e0f68f8914f49c955)
(br 164
(k 6 21 0x256246969621aa2a28892717a64c4f8bc8f61225ba52122554528b526e59c4192b222a0894a0a1414a4af96f2d6444a295150c5d5210d557449d391554241f43252f179444b094d2124e53d22a3b48f885)
(br 170
(k 7 28 0x9c97b25a4aca29510668b125a1a4388854a43a8a52dc2bc930bd27424cc717b47c2d53d0c95ac42d050b791e49d172ba2a28e9091394842dcb89210b28885e9a6093112274ae8d344424cb52a45142f242d4d4b4514bd14a444549212e62429b90528625aae896a1217a9c834cbd192a085491217a5049d12924e4bcaf96e2ba504b9a7a6a806b2f5712564b4a986d2ba25c4e8ab2a21dc5b8b54bc6393d21655c8485ea3a8a8ed)
(br 176
(k 6 22 0x162888b725e34c2645b8c725e4e43c99a4f447cab0c92a447cb50a91fc47c5497a2124e88fa3a0f23243884e9522f5510b14842d45ba2a3b444850d0b22a324668d90da8292b)
(br 182
(k 7 29 0x4c8c927a47c204648f247458cbd0f61944b85e9521c43688d10a2944b44691d2bc2ae578ab4e40de648a92ba498d311f0d542cc70b10b11324f96e10b51496927242474498a0a3e5451703596e5a82bcb716a4249d22a2864249c8a911f2d4958c922e59c8e89ca422948a945224444a68859aa8287d)
(br 188
(k 7 30 0x648994bc428a69224e48e88d16a1b44249c89396e85816488992498858b531c11e9789323a2d4368c75443355d0669328f8888b52ac908484b11fc324958f60af42c8f97a0fe2243e92d2a24f44789f4542f4a513a3b42ba25ca891d16a31ce72a422a6494f27e4dc8b8c726650c5893934c6c84a49688597a234368931024749585ea3e2ae4f8a514529a5489d14348413a8496e25a22d3d109224e726653c9f93716a6a871)
(br 194
(k 6 15 0x29a478588d51412f46391116a948a6ace4742dc478c923a8585a8409923343f92725e9c8889392ea2728488d13a16aae8712424b48ea3e23a2dc2dcbd4549e865)
(br 200
(k 7 23 0xcd14a2a45eb3a274909272a20d65b847a2a3b444822d3d121574a89116bc444b527e4cca784f52f2a6224b38912464aca793327e84894a7222a27c5155b0b54f49090b1da2244bd2324e4dc489170bd474a893327e53c5795747c2c943)
(br 32
(k 1 0 0x0)
(br 56
(k 7 19 0x84b3a2dc908c726649c8b88927e53c22ad487f59c59c9f13d4ac2dd390548753243f8ab1da3348f1391924548e88f15e8f8668ed19216e4c8449a62742d4ab08f2a4908a50b72f42dd691b218e23e648a519a2f45a9aae095d)
(br 20
(k 7 27 0x5b9672720a9444c91a61152bcc70b74dca793f22e1516a44f4892661410b2b3a2a4249c89f2169782449c93d11634c6683eade57c2c4c9126738a924e5cc8b93f13e31ca792b2ce2d4d50cb90b17a5dd430fe25aaf9212a64ccb78a1a4e4fc325370e75cc9594f22e2c47b05a8c917a0d52725eae27385a90a1928b85e98e1ce8e8af47ce088f)
(k 8 27 0x3119a2dc6390913d444ae839d3d354528649561da2646d0638d51b4b503a272908a90af27a15e9c84991e1f42645b90213223c8e87b2c42dd2113d364424d315228647c6492d23a414ba8852725e82750931a27c9587d28a4749092d12622c449170a93244b4b111733459c8496e0eaa68ed16a6a8648b11da1928e88513222e6692d2ea4146c8bd44450c6a91f0ed2246490913227aa68648769622a49c89923c31c648991b22f5112d25d46502825899297943216454848992d219a5b9450c72d450d0509934c2d5391b216e4445c5392f43b45b8c92722f4324992661da8f95b29e132b385ea122d4d52eae084e85c4b122a5d45a93913e4752f20a19a8589e9b225e638588b723a414ba8852f45484ad3d2424248a90b2664fc9c94f2ce2d4d5023cb13244c8b71b22f5116d459)))))))))))))))
(br 170
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 74
(br 140
(k 5 14 0xb119a4cc3b4b71292448591527e4f42c4d32864746c8b5)
(br 146
(k 6 22 0xe718e0cd2249f0c71e44c86aa124146f86a94a1f4478389261fc4443b4d52ce4146987d11e4246f89323e1e49d0389aa5785aa5620c8a88f992364b18a9)
(br 158
(k 6 15 0x2522c42bcbd15229e5b85e9111261ecb50d547c4cd430b723c51d0910917a46c9589f0f64186a85891e144318872be46c1ac9f17a648888a396e2f4478ab334768df)
(br 176
(k 6 17 0xaf15223e8e8b522a1da5b84ca6e2925888aa4e1622f46990b1be264919375448293f0639922dc8291523a4445ea5a2246c88890b1123645294723a6692b)
(br 182
(k 7 26 0x28a252a193720a2169692723e45c999aa2d4244791da1aa528889062c6544a90b525a95899a3a109266414a892d23a5ba36264175524579092ca9488da3a2649595d27e54482945126214969112f454423cb132431d151b20994a4a391f12620c5a8ab0f24ac6c8c914a668df)
(br 188
(k 7 26 0xa88c921634c549052221433551d22a46c4e8ed1b22645a87699a0a29aa7388726e4fc9988d24e34c8284b19220ca892d23a2ac8a89312e5e8444e71ec388df04f8ed4245a52722e574918488ed4b43b55109d5fc2c54523a2928a93f26e4ccb7)
(br 194
(k 5 17 0x3545890910a2124e88d1472868e91516a44423e6a8b522a1aaa2aba2ba4c8ed0c918ea892d1b216a42ccd)
(br 206
(k 5 14 0x354c717a1fc5792d1561a68a84896e1224b49d0592ba0a4ac9453522748d8990d52f45a84896e58949)
(k 8 22 0x42ca393714f216969275240ba415492245148512d2644244ea3612b23d33143252888ed063a223344452928a2929685e8e24146f8990faa88a28a9a928a8a492317a5d45252d1da5cc34cc926e2928a93f0b75149397f10676495ace18e594aea3a2924cc9b8d91925fc9f81f52928a23c848b5a5a29291894a5e292a8884aa622abf93f62c4bc939372248e88e87b0999ce4886392e264668df1492dce69bb09153c3b54708732431d451a6455432b62925c48b9232fe20c4254714953cb99651334448e8a4aa222a475371495a44454527e49d6770446c3f89d25e294478d51562bc2d4b70c945458885aba162654b891116a27494a121434a48494522a264bd1da17a354a288f16b31c8a8d91928285b86a93e2948e8cd2562f52d29ed482925148e9511320a5c111d12f514a8865165b51122bd1f)))))))))
(k 1 0 0x0))))))))))))))))
(br 95
(br 75
(br 100
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 78
(k 1 0 0x0)
(br 130
(k 1 0 0x0)
(br 152
(k 5 21 0x10f59c61a5e54c3b53928629c8d93718e51c9392b20637cab9492d4a0925)
(k 8 42 0x28a9b96217c57891149254aa9650fa294ad10e204548b7222858aea064ac84858953206214858b327a8792926a0979332b22bd0b29a164b127625e9497f2aa2ec9590f0fa8a8ae98615a474a712f0f6424c711153c0a74742925885129a888872b423a29cb14f420629c358a12aa589121c45acb711d4bc598a923653c3f90f1864a429c7d22a9382a5111114bc9b93b14210a4445d8a729e8189b0d22049a9294946785791137c0ea9b91525e37c3490921e4a49a8af2640b88311025d4b3a4e26c4a939474449291762c45b88ea06134ae81555d53d11111514b686d1274f4494a694527253c8190a24e4c90b0cc9394bc50d031665b4a291d4d4b189595e206848b291129e8d88591b4541d42e8551162bcac91b22a29c8595a0e653c29e9a90640c19e8e8d92529389aa564544944188515a1ecbf9114bc44485894a4a618859662ce4451b43c40c8591b57c1628893531c2b53705995e6f96a3b519))))))
(br 140
(br 118
(k 1 0 0x0)
(br 90
(br 142
(br 111
(k 2 3 0x10ea8933)
(br 149
(k 6 24 0x6c8cf14b5d49f95332256c33c5f10a24e568bb0bb31c49d7f02da86254bf8a11b256c154690cf10e56ca5a6654ca707b15d19c5396211f14e33c67162b382c5512bc9a86793f4bd1114a26619e534b130494937)
(br 136
(k 8 25 0x32a56d0b30629a9392509f4ec2e8570a108b1063899e2161ec4ed7f21c42c9502b12a33cd89621dc42c9283a8caa7e40c428b13060e81692a534a704fb2e1ec4d891112254588c18cf4cc8588595b2d64cd3d10b4d45fdb10b10ac5344390a12219d3b10b3043b8fa054a164583aa4e174a58571b224e4f8c112216e5089507524e40c8903aa7e1ac6c8aa9122162183f50c10e858c64ecb095a33213c61840c9560c2c44092219e508418418a91362557f2d68586c9661229aa1e0f663833cca8f64f4ad9673325749a8c7186978438a194e5d8438c112a5dc22c671352a210e9f8cea7228a595271b1644dba8612a20ca8b2e30657421d3564c12ac198e2d6b38338e6286544b08c10e259c9aa764bc0872b4a715b18c6c80e99e304588b593e2d65d89b09531c56d2f4cc13e6c8892cd1f)
(br 151
(k 4 11 0xf65bc14d5324e65cad8cf2864cc5d91f)
(br 135
(k 7 21 0x2dd2909b14b4944dd292e26c82cd372ce63c3b841a9627c52a9a29a3645295e2d6296bfa062062ee2dd4b26e54c59ab626e4a52714d30413721cb733c112bf89c9b22553b1532c6304b1057aa240d6104195a0da6c8cf47c29a5b8cf2441dcbb)
(k 8 27 0x3682b29c8707e1cc3b891142254318b593e08a2b41b25383aab61522725399e2044f5332da9f82594d2aa33d2906214e8496e286528cc8812d660c9c98229a49c3587d106588bb0ad0a750cac92947d030ad14a638670f64dc5b44f40d41c53d50c50cc132a554b68952dc578a2aca0a194e8196d0f610ab289f3062866c8a198328427cc12b452c9c9330fc15a9b94318c21c48848a0614e9c86713e1dc4199e32a2962e24e49f95b50c9b83db2a3044f95a4a450ccf2ce8f84d49ba866384f422a062ccaa9372ca27a1744889f2864c4ad0ad20c2b47d1651dc4dc538d92bc4dcc72b6a6a160cf49ca186710a2549c9511b22b4999351764dc8fa76162b083644f4a727627cb3821c54881052174a6a0633ccc8678a75b421d3b13e2543596e9f8939825843b86704f9b25844a95a14e6387b1764dd25))))))
(br 138
(k 6 20 0x9482dd3b0e660c9a8c31b24945983b90b2b54d13746c46d4309129a2e4ac8a515a1729a92b19e46d5d12f1f49e89391b52458c9992b4242bca494d37c4bd1f)
(br 172
(k 6 25 0x2d64cca193f42c47d6d14a4ac589610c1604ae81b4c140d350c11625785b8991622949491f4bc2c53b05942421e26a9e90b2c416845254508ad2222eca2881)
(br 86
(k 4 8 0x49ca91422642ed3314e5b525)
(br 146
(k 7 21 0x16e1352f233cb743c9d8bc8cf2864ec599394dc33ca510f2cabb84fd2929c2ba3aa6610a3652b17631c29cdf1651b2b384a50f46c4d5090d927a54c99a5e29a938224870ee33c5390317750c1dd4f1452aa5b8a6a7631c1ec9d8bb0ba9783e8678ba9382e98126511)
(br 64
(k 1 0 0x0)
(br 158
(k 7 18 0x2c63aa3633cc0899a3e16229c6793f2ba4c4b70854ec9489fa8612229caf0b136450c4187710e31ca791f26e818bb085a7e216aa89fa964ec4fd031862e29780e248ace27e8fa1e10e59d1b1621626084890f2dd114d493939)
(k 8 22 0xd21ec9b8af2c6524a1893a5e5dc61888858a7e2944c96d1b25249d88503e9432be4cc95a3e162888d92768d8a1a7214e5b50311131a29c5793b2862ce6c8bb2724acaf95b5344a43684fd0b5348198d2c630487a9e0fa40cc709918654cb18d92069b88788194d14a112b68711b44a9492225b88d8c110a5252f4d41112da678b69722362644884c972214548690aea161dd111395b58d085b1a9984389ba169489b9621626388596e10326e4ad4d25e46ca491f1644443485b0ee214598af392604c69a12622dc9d8a1a064a84a96d3653517417246d3508d8c14d45894914340cda98506a2855d08da6aaa885a5e23e9d83694a05c9451b243c5d5751124e535650bb27659509))))))))
(br 108
(k 8 26 0x9791e1dc38887152214bc96b29e8592b2548785127240c5093d29a2dc8e84e48d93d14b43ca693f12212d4fc871621250e62ec9c88519d33444a7824a9f88f0c28885d10e244b728a111254438852621f48195f29a5c45089127a9391f26e39c2440e48b15d1251164cc1ec5328a9f82eada2da8f89121c2b6999251dc5fc08d6713342c1dd5b16750c450752665883aa6e11617c3d87326e116859451225b81ed0f4bc738111225512065b4a91a616455879162284b88b88fa20648a4e24a95a3a2da39c9992128a4f49591f24e5949d90f45405110e429392ba2ec578790da8e8912be09f2e247ca28791226449c859444af8ab154ba96529e4b48d93722a39c4a94e568978bb25640c878712725145b86d27a534928a923a40869)
(br 148
(k 6 21 0x25a23673858a3a49c3050308537c50c8a96d2ba5ac5d95b23a4dc4dd2f1be284818fa216a7858a3e0e72aa3e9030ba4d44a8811865c4ae92d4444452b0c322a878528b2a6e1fccb91b222214638b71129293d)
(br 96
(k 7 26 0xcf13307d47ca19532fe2dcb283e9434243b83ea6e8e83e8c257c2552713224ea792b0b14bc8d88e88329253c3e93b1324bc8591f16258d0f294494851124f488822d3f02c4a18b5ace45933474af84194a5e50b1114bc2c54f0b146c3b92b099a229380ea8e8772d64cc5788722c4447d07d2ec1f4a52be2aa9d9790c24aca7a3e49410e47c8b2765249585714a1ac9e8bb2a653c598928a65e430a1e37cad)
(br 88
(br 135
(k 6 18 0x11d0b722a4dc56c550f62ba1549114a22aa28bb2b4228978c225e9a89908eaa658c958b31021149a8a527a1843e92a424a791b)
(br 86
(k 8 39 0x13304e4a72da214b190b07223c9ea0627c5096118e0951544285910263d1110618e29c4b22c49c5f14a20620c358730f615c408a524423e8592734c54c888a12ba3e88896e039916b593f09118e1f51114a34caa9872c69d89398621627e9e99d31e554ae8a514234c63965222a685593b4bc42c339768e95f11d2869b91b13223e0538b922c3e88f1423a8950478ce3194b047ae22ba8e8b314227ca287d47c5283198e2450b1111111d4aa8a510a24463a4e1034dcc30caae2554a28c7156594939594f44753311d03f42cbb1672168d84453f0ea514909652722dc8d92726e4c84449cab659caa9211a631c8d89927e9d84f5552222164a9392c60ea254b911f46c214910832945593b2ca47493a5e16716c9995314e8aa5a15342c9d91509124e1f4aaa662cc4b49791f0ea1e4ac97112a49cbc93b06241822d0b31c31c9f08b21422c8894e2225d8c339c42c5fd1124e4ed4f0a74ac4bcdf)
(k 7 24 0x2922367393505bac627ca7a162165d87393b564a29111712222169a8ae91147c2fa73a76222c68cf18e2b25949a8a54bd5502e9ce4256d0236a1a164dcb29ce1ce9d97f24231c39c9ba5e56c888cf176a689782da164dc6d097a169e8979354ac4449992f14e30c3687b27a4ad270c30c34bca196314e4dcdf1114e44ec8f93527a4b48591147447503)))
(k 7 27 0x4fc4e48d9ce25a2eca50de1f44583a96e2e2a78c30968750a22164fc5318622cad0ad21442d4d0ba1f51110b1fc4cc54cb74d42b50313f1764dd250bb4ac4dd3b07549c14a266888c3236524a695d24e4d43fa5a4952f0a521684824e539552c64843593725e568af11e46c4a86d2249e8cf0264af29227d0b2ba4f4928cf10b1765552d23e4ec959274544548188a986878b295921e44469)))))))
(br 143
(br 136
(br 94
(br 158
(k 8 29 0x50c254c90ca5045788a86f0fa2acb90b94845a84094e26a5882546316a228588a71674bd5f0b914e548a185aace29d0b0a709542cc708123a324488730ea2a4879411355248704d8b15e4b691b2a22143b88b14e4d42e52108b284578438a72a44cc4188a139244c908b2e24e48e8871922bc484b916d28a50829a820c63b8aaabe05e5889088731c17263a5ea18a18af1362c4a48a908329d0b1ec59c6955718e284d30438b1254b308e8fa2d457885136324142c39490c63a90f10615c338c38672822bcb6aae4e4615590af2440fc8d8532b24e457ace2523b88593a0ce39826d57142598959510ea2cc5b44888b0ea4d87d2be4ec9a899a920f68792912942c8e8c92544744a9392ac5249ca5e12a2da8587531c5ecd30a70a7282418574491063d8bda2a1563195725e116698228e619299972388a18d394e28a858539525241c4950a918c4e53308b12a3988596212a598489a6284ad)
(k 8 26 0x671546f4ba89387938631ccb9575b4275492e44e4731492725cc549412da274c68e221621c9094e149764b09c34ac5250f23a9a89a93334c5443e97b21253c3a98d2ea34cb994121e26464b0a2c21ec63899939264d289aaea21c538831a66b49f9290ea614a4aba23a43c2e4c9252a284e49f95d614a295a0b1254b30baac2bc85096a14e57465c1f47923a21c6389c853cb94fc8d93b23aa18538dd99b2ce4a94123ab9864894a864c89ca9223a4bc5892110e1bc730388e6a8a6a11629c858911065684a94f2cc2554515d14e2cca10a92824d4d30952d55503d92a0f65c88b2aa69c13aaaa3a09d1ccb113b5ec32499a5e24e174438b32664c84859126a53895895972848ad8488992e44d90f10e2748e8a70ad1cd4115d132364978b12d515))
(br 90
(br 161
(br 142
(k 8 28 0x554241f9270d66e4d485694e4cc2557905336421c6f0a91d49d99910233ca29912824e4346a286ca7e27e9994110952cc88c88b893952d6b07166408769cd1b3aa884a8a711268c4e90959433c4098355c42cc111528a9da7a3461d55d13d4d455caa8c785488b21c4e84e99e152409b22844a9092ca2ee5ad790e7544a085f43a9792244e95d33230450ae22ba9d84d56b13621c9d98e9284953f272424578c126a26cb8ab612a27e6d53d2ba56c9a96213b2a4b8885112152ae93513b64561)
(k 8 22 0x135254538a113a2643a8812825245683a82e8f625e5dcbb14e27e9a8978d225e15ebbafa1764bc9d0710f6738a8a821ce504b293b49d2507115218d151362924f45d9272821c48a9222c44941d49d1252b49790b31a5045f4568c12525946383325ea48254a28c12b4b795f1ec8d98508a24aae8b293b25e8a81d5150921f4911492c45646c9290d25945393f2e22c53d09d18155c9e8c731a574b49492769aaaa2ae32622a3a93b1595a46093f2fa10d772ba2cc5f54107131c938a14ac39d39))
(br 89
(k 7 21 0x42c284711522144c8608ae1841a47d22a2a24f43e89117455c4c8d60d6298548569326c83493a0ab92a2a53d10649cad84a4711320a654a4a142545492be40821c6711d3642694908943c8a85d2b6274489362160954d44ed2522a0a2439090c242c711575242643b87d122284bb1064f8939512524d455c4f8d928212427c6913524450838a4e184871255c4af8488249765488e89f26c19c8e99b1064284098205daba9293239d6b08113d4d51b)
(br 153
(k 7 22 0x19e2ed2519d17149473a3a32aa293b2bea88c110a2642ec474cf3064ec588872e22649d27246c489152560f624ab892b2b62440b64a8911365c8929320911c44d93a2e29d88b063214a284f4225714fc1ed5113b5844949d09567455dc72825141c55b1222c4c8a3a12b1ad4909b3048d9394d427a3889289911646c5cae22a2af95a14906b5c4ad12527624ab887b1ce8e88ea6a35a9582698210e24a8e89926c39c5693e4e527)
(k 8 32 0x15524a4ac9e89ea7656ca491b4d41d51504e8ea5689d9452924089295526410e3d94107b49cbb82e5351142a44c8d24e57b18f2f2588b58b59251eca589922a4d8474a29554fc8da1603d92a19c8d83f0ae1846c88b0d60e4428e207112a2e9522242687d0cf1122884f9420ba4d82e97207b174268612aa2e4a2885112144450639523a868c33c94a4a22d510ea24450885204588494810d24e8548a890e5684392530413e0e29aaaead829c19c9296b1c46092954463831ca5aa24ac7b09f8715445ad3d272514a598355c5451b0bda7a152c8855d3f2a21dc538c7494ad84c83889d1323a8c72762a4b91a346c58a6a418a594f42d73))))
(br 86
(br 138
(k 8 30 0x1162864394124a654b282a2a19712ce46cad95f10e458790d639c4ea4e1924789f02a8c61ce9389f20c505730fa34c34ca71762bc488324630c90a2168638a71d42ad512e631a6984482c8752ca9089392a244990ae08e2247d0996544f97219226620c698892b229c3e89f1d4a90b116550c54a3a0b14cc548d310e3985d8d32cc0a95c5332f221ea082a53d4742655511d614a187509eabe1a69d8c9a5e4cc1dc7357450c50d3b49449ca095b24a4bcab91b5ec21c1ed27484d9)
(br 175
(k 2 2 0x5c8c9)
(br 142
(k 8 27 0x224738750d91c46388513e284488790b249c2bca88b0855c7136587366674ad98f25e2543d9521522542a5253043643197618750c9e9276144f50b16d24a4082769996159c9e9622ae698ad813e55ca928210ed395b2a29299d2f2244ca9b26142c8ae9561924a8b99761524082744f88f1566c8790b22044a9392b24f47515b42c494d31552c53f04312722c858d912556c4f84a9020cc304b312520c4cc630d934d710d39522aab88810ea53829cd91823252b)
(k 8 33 0x1430b90979326549d9552e2698bb10e12a0bb31c5c477264558e714e1ce11631c7b49c50487142a183d92752452c9f13b0c65986ca1e9290b0aeaaa588810a08751b228613aa08e749c18cc72762865592f13e928b315e6484585ca4ab9839c2252709d21c5592f32a2cc9d8979a61124fa4a29c6c8b11764e4958914cc34c998b91cc3243d887176254a48a71422044fa7a0575432da584be9690e655d8d3522cc43a4a4f4a498512f3643649524e43c9593909fa4aaa8a4b0624e9d84f9a60c94945d89113a21c4ca82204ac90b1c42da648b911224aa8887a7e10ea48750878b94955d183282aa89285313e4cda533a2764a8c1b0a1b2a28c18c712a66c4fa7a1325cc598c936e2ec8799b21660da725e5643256525603e8a716c9397224a4e9212ca4f41690b16614c43899149325711025481064493d0723a88107b2e4275270452ec3c8449922acc1))))
(br 105
(k 4 10 0x127054a4a8e85ca92244508811120fa60899)
(br 78
(br 76
(k 6 18 0xb12561725945d87131a4d495a860a1a2a26ac193b27e59cb924e41824e8a97292887216162548531662046c8c1)
(k 8 27 0x1431521a43053329243c2c421c8513e1092c44944d90b0fe649590f22ae54a3a1363057908ea6623a4294f0f227d610c91dc1829294f2c29384248513ea492a18222c5d88f0c2524578a92241121152536405d8ab11c3244d0ea2c49389122a1e543102064956928bb2244949f4744544489f2a43248a8810ce41823d25364a48fa1694943052710218ca110905ed2555c97857212162bb992286ae97313359c4bd2b1222ec8785113e5c83653313359c548ab0b949c494530c22ae2a54312a284710424c11b28e865040ae6448608ee0ba9384394258424a1529a8a10fe644305272f24551d162585332920ea2c4b90d9102388e60b10fa8e8651120ee6089f21623a5488a8588d955cbb82893eaa86ca760cea485886095646d270c1284af9292cc0b120c458a90e2aa8bb23a73827c348650fa1651d05650caf92910e10640833b6219e2294925646c4887509f4545d85312a284a7))
(br 96
(k 1 0 0x0)
(br 80
(k 1 1 0x13d)
(br 142
(k 5 22 0x13e0b312b2a43c97913e0b3424bb13333c408750f64a89e91249cb89352c21f45794114e36515)
(k 8 24 0x2aa10655421499a7a648a70c72e49c8959712aa5e4ba8af23629cbd87d2a227a2e4bc8c92a25548493b5f44c9414541ec12a54a2a5e413241aa212aaf85551526c22a4a8c627a448a7a161c55d09a8b94ccd90162aeaaa4fcad92a594455350831552ba4a9652162aa9a893912d184ed5526653ca09792c22bc711333644f4a71551572561f453a7a5c864b52212b88aea72a182ecc9634574a196514e43cb8a920a18e75746c93925242cb28a72549a8236424458e7454b290b14e1f4950951b2a1a7a2644082553d256264939353524e4b15b407d5c43899b0f22149e89e84f8fa5c8af10243c6c8a7255250d910211e588739270ce33c4089f156634a495b10623c438ea39839c254bc8795549c9621dc4382a4831551b24a87932422a214c91344254931a0e72542aa49c4d939254ab9621e56d0e21324484aa4a2bcb3)))))))))
(br 129
(br 146
(br 142
(k 8 23 0x1120ada4e654c193a5686909d2e6678508a915e3a82bc9d10e9a8408ad16a22ca886b25e1745093e15a638548ad29c2b44483125231c3595d19c29c4385a89d224368a12ba5442d4cf1c46244093613a5d850d8508b0c1aae4f4a195a15c22ccf1292ac9795229c13a368ce16a225351435742749b1026c818c545272749a89b09d1c4578c70d22843a8bb14e4a86395d0e24a45a8650962845d8a710933c4089529413e388549124d44a47d2121bc458504a88aa0fa112ab8712a42a4ad2744a4a104e83899e1f439aae2ae3a8812ce2bc4592a26a5a81cc9d1121e4348751422949c8b5055912b48338d693813a9a8d2294b499526c1d4c7304102648c71fc21c365350872a41c4a50a5254578ab1020a93066c8ab2b43049b0fe31c8f)
(k 8 32 0x1410e23326242941065285aa1e304679324e9490996542d4950b55a43c8bba720da268304a51f53525a4f44e56d09d11c5086095d13e60cb89892ca5f49e8a708e1829aa5214a2649b06084c96a5c93927a9380c13124fd554d44f9692f221c848c715e134508b52942ee27ca51f425e1a4b52921d5292720ea9e92d069254850990851769a8fe25e2ba5a90216a2922d498a6a6ac9796910f4f42e843c9b89f294b9176254a90b90b9156294d387528aa18c12b410a26ca88af4d42a92f10e27c638429521944a95d0e217b1f4c115a10a3f92d14515a33c9a9272625b49485289793a33c9692911642852982a099226a13a348790fe26ca88851725143e9892826545593d1025b4648673642940ce4e86315e9a84f95221c9c867a5213a4d852ace31c3f8d91762048f))
(br 71
(k 5 15 0x13a1824a96d262584a088b15a31ca48b926e4e44c83a91d26e33c3b9290de264a79551b24d50b)
(br 171
(k 6 23 0x993044f8c9142988ab0c126cbb9892be2a4998a72da294a89432722148482d42d48926213a3e98218c304a1087544488379522665586095b50450d0912729c2a2538b54e45b49b0a729450cbd09513697a3a15a4bd45)
(br 148
(k 3 4 0xa1a3a4bcc1)
(br 132
(k 4 14 0x1422745298219c548b11925245c8a728a254584bd)
(k 8 29 0x25e49ca08870ea4fcc102e9655acbb821cad584a09910569161bc539121b2254438ee5644cc609422ee2598f2ba4bc504cf50c4bd311332ce60cc79a72b252cb58b88bd544215410ad0ad4fc3b94b28231d0b0a729459d3125e1fc4d86f4e51d1322165c9492be15290937071162077324c195f16219c4bd5d42cb589f0b1216638a724e1222e4aa87715e204ae92f095132648bb29e14ea08711569c827d0b3044382623392f18e25e48a162725547f093a164cca7941106c984e4b92624d8aa863a160c6b68a1096216e0885a7a33d4310b2823881ad2f19e4c42b88724e1843a992274bd05acad584b393f2ba5443a85394a52ca28aeaaa2c2998459316542b52f19e8e8428338feaca5a13908b484b930a36432531112274a496d27a9a84f41b22a4508952ba5654321c9a93132a33cb484593f1822ec3188519e4d53947450d451624bcaf8a517a264b5))))))
(br 132
(br 96
(k 7 27 0x4e84d19e928bb2aa254a5152284d293128ab28892da2ba949891625649e850d3f0812d465d6927258450d2b2ba5c421ccbb2a2ec50c4b08a10e5093b12533c4ac770871fc4f52f04aa86c48268952941fc679a68e834d1d2f60fe969492622e43898915220cb693d31c2d5412be2862550b)
(br 142
(k 5 19 0x4cc4395211ea193a9287122a2ec3d9392562d4398b316242c698bd)
(br 158
(k 6 22 0x6442a42148306490a59cae8bd0f67399317b2868a92f46c3192d13606919241a4a1622f45c8e72c24ac9c92f1cc998a39252cc23d510e757c2f4d318328664cae9490e728e31cbb9932923d8b319e57c318d30e24b50b)
(k 8 37 0x15108a9920649472f246c43a4a26cb094a554ab8529ce29d5d142525431432a44bc850a95f45cc730a54cc389291662525a873ada0a508f2746795f2a22cc428b92da4c45d9923e82ca5c89f2925ec2e4834bcb68a14b457c9495126226ca49450e62cc678a121e5e89688d97a6984294325a555590a894928e8a8a72b21b45a8bd1425b45a4a88a91369496b2ae4b4b106a47f0c62acbe88b16a2144e9470bd4b43e9930e251469a5e0d34bd152ae2a49495114e5b4aa9315040bd2e4e70911b439d2d25e2c539050cb9176738830fa04c9ce2ecac87750c398872924a44288f1061f4a516a16a5389499e22419233d2f2de55ca59852fa5c4ac9552e61f4b694925619e5ea2a0c94bd331623d8a182444192d13633c5395d2f4bb8a196a294aa8b118e5f447a7259c9789ca8a5250b))))
(br 138
(k 5 21 0x4c95f176106649a70995d4544ad39cb094124e26c3187b0a94bc5991d26a34cab943)
(br 153
(k 1 0 0x0)
(br 86
(k 8 34 0xa9053a425c9412929e8d92f422d83162564528d31824bc4c8b98aa92f15e23ca09650479325c94510a274408ac8ea15e528504b11f4d330e1274e49bad621c07386e5c9322e2c38a51852caa092113d3021f49b9492ca20c22dc1575430b29392f4ac8698992e4a709ca825943e88513a324b308707d1d4c14b50b0e655c5a92504f5390a08224baae2544b58bd36ac393919251d3d25a56c58464aba4dd4304b6ac17a21d390962d59504490259829d431f50b0e655c928304a95a42b29f96114e2ac3995724a9385490b2b649cc18a8aae5c45e8ac95b2624dcaa9472ea4b4a595706a574e59a71565c4458530e62f4a89735ac53ace2725043a9a64ac97a3a1550b10b8a864c8af0990952e4d310e2ba5e8a3a820bd34d271735ac564b28a8a822144a966968b384a9321d49793f4c449ca1a9e858989ce1cc5a92546c3053b)
(br 151
(k 4 12 0x12d0b950c9c8a52424a4449491424f48d8c1)
(br 105
(k 5 17 0x5091b2e24fcbd4b4594a791b584909491314d4a288da7a27a2625c8852ce2254113e1bc5388f)
(br 96
(k 6 21 0x5249d2522cc5788915726c42c5312a1f4b09391629a88116b0832d44485a91608aad85aa7624a5090b2724ad1d0419391769e94750c2c28eaba23a5944c94f28246cbc8c708a184a48b52762e4ae8a129496873)
(k 8 27 0x8960c3f9892722c4938264bd141099494b50f62c4264a7a4213295a6a5144789a85e8954b4478a518e2249085ac5397a1162644494912a5646c8af13a2145c8a714753c4797950c50c738a1a6a5aa360f62d49385e9329889aa8a8585054312d264a796b2ae5145ad2530639c9882648d8452922f4548b120cb564c05aa4ab6ae610a12a10a1c4cf0792f45d85e93ab994f2569a89496224a3f89aa8209b8f69aaa22e69c84293649ca28e61431434b49294926228673a724f4398c60c9a1649535242204a281a4255352d4558911021e4a4a721b29e8a11921b2968a78fe1252d44a8a127a4e8a902d5252ba949932d64849694a0fe4782551b1425889ea862b6739661212929a8a90c6504b09452629d82d25487524e6c86ca6a16a3d9511353251d))))))))))
(br 149
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 129
(k 1 0 0x0)
(br 68
(k 1 0 0x0)
(br 146
(k 7 33 0x15a2fea3a361e476856ab64dc6994d28220a8e8a114a4e87690624e2687691b2921248e8792523a8571091fc39d152c65549c88e83595a2e44d94b2b6554b18d3286538274b94842d51105a8b949d2f12725e648d915233c5d8c1)
(br 96
(k 1 0 0x0)
(br 152
(k 8 38 0x23a8a90911e3248282f49991b26a26ca3829a2a58c8e87905331c3e97f0b51ec968c91a62bc23a8d94f2fe58ca388318e22c8a89b15aa18d64a454826441a3657ca792928e4542792718e2bc488671a630ca18b729c478df42c09914252cad8a725a7385ea3a31ca392729e26d0b22a23c6f8fe0c914e2b44c8b539c9b9050c255c938df27210c951150488d6858831561fc6489b11e37c4f8ae04a95a29c5089b13e1163b4b71868595711e24e6f90516a3a83fa7615307557476a2a42d2f0c92ec3b5211b233c4e8b9)
(br 155
(k 8 35 0x30d4723a152999271da4a446c7126a2c65b89b0d629a37d5313b2a257d730c323d152722e44cc8e9472725244c89b10662c9695b2c623c648cf1b254c94915414474a10c62364554308daba23ca48cf2ce57cb8846d3925a828ae91d5344e4bb2fe26c5b83b464a3aa1846ccea6623ca09512e24f45ca2a4d42e69a9411da1163b447a3a4b4b38b916a4186549e96b2b4631355eca7899a521292722987d2ce5849992d2d61ec8eaa618b2d63255349c61a162363b4479732c62b420a8d88f1922ec4d8b715a99a420ab9864ec4da2a58c5786914a2444787912a6046c9452825a4ac8a123a4e45c93525a5249492119e2eca9a5e5e4698b3)
(br 158
(k 8 33 0x2ae948ab14d59cb893b14351c578458ba27e3387503593e2a96214e5a8a396e0ea20c4f8ab10e2bc4587d102284275332528292746c4451d0f608346cbd11b4b44a5210b392746cb98b324252c9994111e444af95b4542d5391763b41021922ca548b546c4f9631762369c83da8e0a72d4b8a3a2665e8949390b5474b70b52cc2bc8f08118c4fd77047a668a9ce09f46d2d16731c4a49f9392ee59c698b917a4b55f24233c93a1624e324ae949266292478b529e50cad8ed12755c38894a3a4e44a4af11b2ac4d8a10ed2e4a08cf1b234c5e89113e1ec5d90b4bc6f8ad)
(br 161
(k 8 37 0x588bd13f03f8b6886af96314d51d1b0b753c53da310930c425571474152916728e5c85889aa165ac6495d0f6a4864a962d6192a78ea2aaad8264b14ec21651d295440a38fe68cc693f6f4b294946c5b4c92c656ca7a66504e709d2ec56d451652b40fe56ce70ea4d45c8ab11e5149994914a236524529b52fa23c64a0a2b42b5110c6254bb9672ae4ec58a720bb39c5e8b711b4a4ab88f1624249d95347417a8e98e11b57ca89672b64ccc897b2ca4145d97727e474508bd2ae53c6393b22296899a4237c97894853ca093339cb11333245552117a4e4969470ed4749d89491b2b25148e991272324b6961415271b229c67915)
(br 157
(k 7 29 0x11b2b4b99472ee52c9a8bb18e33c9f9452d64a4848b333a2844292f0b38b3a2a51c618bd0589272c68a9532e6bfa3626a8284197f1d4a294115f2ae4bc93a5254476842a3a1da4249996e0c946c589572d64bc698af16a5dca58c727e5148e8d92b45d8cf12aaa92d169292ad921272584a7911)
(br 164
(k 8 27 0x59c2668588f22a5c441a361925c4b194b55c2f293ab657c49d473165142dc42d7311e32461a5224e30cb595d2ce2cc478ad28a37d7f085a4ea08bf9730b349c6196328e59d3f1334244245cd0b4e4216424a593f59c9492726696816e598a760c6f88f088a52594ae8a768cc998d1114d4b397318658c999472724b484a9e1274452f0ad2ec7684fd7319e2ec6c8c92c65349695b21653d2102b5110f615a858b339c968b710a23c638bb1be33c648d922a828a1)
(br 136
(k 7 29 0x2d4768c18c92aa588a719e3645e9050b14d4e19b31552ae5b4d9885a6a70cd19790c658439ab629e5ca4e59c4d51b13f296b98bb085aa646c6c8b117a2543194b1665cc94a721da90893a2a4744548da5e13939cab96128215b42ca88730fe60c769712c246cb3a4e484b9b264b44e4aea661da618d3)
(k 8 32 0xa71624d49995d15a162599751765844e8ed3261ceb5820a85a4e5c88f25a4bc6f8c72ae59c8d85cc30c59d332521b43aa6a2f429c7b1152645696128a5044551d25a2be908414afa36bf93929613aad94f176738c7026aa98b528a504532fe52c9f95b25249c8e983093a72599630afa2a474cb93531e4fc3392924e2cca6a660ce3189a8f626647856a9e7388e98e0b3252454b397323a58c8d9ce5b92142c678769be2fe58ca292d2d250494899ab64846c8cf1764e49a8d314242d2f5542f215d454a911d4cc848690f23649f92d192514325352a22369488e9424844d5055546f96d1723e895)))))))))))))))))
(br 129
(k 8 58 0x3340cf18e52c9d8c128620cad8851462554f22e2bccda6a1ce4ccbb2a648c4d8d91435fcb39270e74dc2656321e9296f08b1ce45c87b1a24aa8860a3e13319e9a8c123e5a860a1626aa28b392710a28ca58b513e57ca191f2a65149d857446a3e29c2ba8f93f29e6d4d08d91465290f1ce9a88fa169c8679374f424a585351ce43c9393714259cb701c46d18e58c4ecb728a43ca51462ec6087d31a5bca890b27a1826691f5f414eb28b74b416e39d432c40c72951728622e85858ad627eae925053aca6c885aa624a9194527a3045a8cd2b424ea18b716aac8668c7a2e19e2ee45d2512531c9d8910cf4d49c95553c1c4af1172dc245672be15a14e9289127225467a4e24e45c9b0668c7176569274b429caa96b2be31cb296f26a27c9d94313f2dd6309aa9e8581554d49299e2bc3b92d53c3395b10a2544d95f2ce4e4b18ad16e9e856ccd43d11464a38c92825c89d20a4745e8d529a4bc4b957)
(br 135
(k 8 42 0x26a1743d94f36525534508bb31e604678c127246c348991355ccb896f2164ec9e91115e26a22226e4f53533cb194f14642c364b3135454618419765a89791b18653c4288f06b22a53ca895b10a28499222ac86c9620bb92f3066c9174945193b186514444bb27a2344ecb113742cac9312b44ec27d1149c4dc15b4bd4d1129290b052a2a9a971146304ac96e06793f09919c4284498228c3684f9665a88d8fa15ea7a6a624be867ae226e858b111e49c56a3e0b51dc03391e2b49c95957419c99182b3a3e23e4bcada6e4ec24d2707f176a783052b1368b88897727649c9b9532aa1569791b3644f45992f0d945cb711116658c5189322e8581dc338fa1b25a94d11a2645d8cf12756c60893ad642c1b2599732dc56d2f27c4bc4792b26e45c4486ca6a9299a3b4b923a355192ae51c43897)
(br 140
(br 92
(br 118
(k 1 0 0x0)
(br 138
(k 5 21 0x13663a9a5649a86f0fe136aa9630bb2bc31ca742c4185d99e27c5991f27649495927)
(br 133
(br 102
(k 8 28 0x2642640ea9a89f24657c4694e11c554852fa14e9693d2fe15d1f04886a06f364988990b62148d93d1d43284512a564b986b2dc48ca795b09b50c8f93339c33c8f8ba23e14e1064c8635545097f2c657cb88cf07525a57ca89ce348b309a9222e273a6e0d95344991f2b2284738b30b74bd17046c9c97f47ca712333cb885d0f611c4f83f8851b222c4896e29e99853d3945c28c5b9661434b52f13514239ca28452fe47d372c447c738771264cc5a9672b2254978b113e33c3c8b32ec33c4f9821210fc2dcb88750ba20c5f2de15c3b94f12a3644f8b50a723e254e72fa1629795a23e28647cad1334bc5a86911a2dcc716b058a6a534a998529c4a8770fa4cc639430e759c4cc9f86b106b18739355c456c8fb1a36429c8f88515a5144a853b0a5ad3d14f09129cb70b14b431c8f8b8a6a2ecb5a5e2cd11)
(k 8 33 0x5344f84e40f6b5a7e53c1f83a8ad2dcb69332be27ca713717615a9c93326426656afa29a1e86914d1745345d8de1764fd2d06f50c2ec3691b23e8483b88f94e2ccb391a738969b21b2978c113730c4bc4b44ca6e27c4d93f11247c9a861212638cf08d1324bc8f8b72624cc6096d27253c5993545c33c538a698e27c2ec63a2229a518c12d447c6792f18223c9f8b31354dc228512a2364428950d22645288918e3e82451f2721fc4f8832be26c5988f0aa99e24c698c311e2146382d2be4e4a70d21445ba7a26629c5b91b06984c98e5384f1761bc3f8a513e2bc6792f0514c30c624c5188313e4cc7395a614484a5212478569364452d26a2ccb1))
(br 155
(k 1 0 0x0)
(br 150
(k 7 25 0xcf1b249c5986d16e0cf365712aa58cc688515e4bc2c6234c297126a6c838b5e62c508b32725551744430867a3610629c63aca058cb282f2b4a6a2e62c9f9731af1425144a8cf25ead943166889352ce5d818e4a86527e4cc4285b13e2bca1a2212a939ad30a33cb894914d4d42551b2422ccb10cd4f45291f)
(br 143
(k 8 32 0x15d05d4e41ed3f08d46c24cc113d33c2b406d0b6539432b628ca599718259d5d51427d490cf49c09f5157f2725d4c712211ecc8a290a14e9a82c45b4ac63cd292a34a1321d45a895514568a31625d8538b50ab214959661a617608f2ecb111a228a31222cc4e52b25e8b8638c693d12b1f5352fe194b685390a2b471334574a78651824f56513f06715a28a4fc6d0ba27e3987b5746647911a1764a8b6ae2176176a8a2e2da488b6a6a12a428b89461665c4558a3286254a909594e2ac9a83aa722443d9a619a5d4a1935266594a289924e2d69fa9e08a4fc4d98e738264ad32660ca28751461dc3787f0f25d48d8b311e14e6988b1823646794913e2543e93d55424c5995e424574a5)
(br 158
(k 6 17 0x25e13628697829c4fa466787d3349a8af2aa42419a31c494cf2ca5144a95f31a4e45795526a88ace56c59927)
(br 103
(k 7 26 0xcd5c424ea8a9a224a7943312958a6a4629e9c95f1620e29786692a16ab785a92224a5d8b7a6a2ba4d4b7aaa246b28495273122c56d024ca7534b2a3617d4ac8d93f2be634b79332da2c50913f24e55495a8a02b94e9a9251622ecaa94f106424b28a503a99a2545888326c1368892b51490a2e12b2d48d)
(br 173
(k 7 19 0x49c7393624c2849394e0e74fc66a560e72854f0c31ce4f83352b176254b30d90e74cc9fa720b294e9291e2729d87395e1b245c4c8c1186554448af1765a87392719a2449c8b52669782bcb525639cc595513e4bc9d8b72864e53521216a638a5)
(k 8 27 0xe704f962494b889b16e9987d29a12351431c50c568512e2668614cd4fc48a6624e57ca92ea0e76154d0519ceae859d330fa5fca194f0e75bd1b0b118eb294e19a4a95515e28a0a72b495895166929713642c4144c72c21323794b14d48c2648f0c72544cd4531a246b795515e1f4599651b25d84cd271334943a96a888669331b29d80bb4452b29e594bb91b5445b9272b21b258a5e05392b2b24951b29e60c9d8992e22ec9f9551362cc3e8b524631d334d439c33425ea793f11a5149d8a32d6584929ce176a68b5544b28b316e2566c8a894d212b784cc48c8f29a1ec9f99a26a598a11455444cce718614b2ecb3a4a266365650bf96f27e2cccd1b2284338832ca58892aaa424a745c4cca5))))))))))
(br 96
(k 1 0 0x0)
(br 90
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 106
(br 133
(k 8 21 0x89162538c712e0be3596f0de1fc518a516723c4dc2c45087b0953353f252164b78a797923c4d873286424b708ba6e4d42c92328a50c4c9092362c4999520932b45b84f1a625c518a50fe23c6713715a41828c699232861e4a788f1025c4ad1524751f14f16226caf0569a6474a99432ce2648b95f27e5984fc4fd1f2cc9997313f19c29c7b16e23ebf88f93f20c20d6311f0de20d2313f166a98b38bf92323a988b5a3e9b88f9371dc2b4af93f0de2dd6f03d93259ca493329e2dc4b9370eea18a99172663f89b9432bcbb)
(k 8 38 0xa2a3e5c456a2e08345d3513623e58ca723a5d49294329a4ec9895316716d2f24c4b39452d2554ac9174cc8f8378b30b12b62945696731c37d3324a54c8e899a3e535514ac3342ed3348c22e669161335acac86308360c528b12c6264af9171732cc445430bb4949a95329a4ec4585da4626c44453a5223e409314fc90847ca89764944594d1324ec9a88114a9c88b8b14b40f21ecbb0ad1ac4d88f14648caf05d8a747c9688b29a264b895515e0cd47d172a64ec7f0ac83aa3a57c909652aa4a49294926a54d3314e22c4c94d24c14f13f47c98a2e5d95929a1669a92507b2d619c3f88916258ca795924a4d53314f2bc2cd431261d4a981d51f48c9c88f13684829c519431625d9234dc47c8b9094bc0c74451f2526984f96e0b15444ad3323e9384e4a495515e50d112124dd1b))
(br 142
(k 1 0 0x0)
(br 91
(k 6 31 0x14d2225543d8914fcb784729ca185396f4dc3f8891371dc9289ba366695f11e30c5093b14a4242b51518e27e48cbb25e49c548b3)
(br 105
(k 5 25 0x47c132514a9891574a899930a5251124e4dca79430a75345192f2e24ec3492912a1fc9a889)
(br 99
(k 7 32 0xa18a888b92929e37cc888713e2bc4888924e8887d4acb796526e56c10261a2a2ac5493923e08f4a4b086310e5545593927645cad9374cc3b847ccd07b45c3787d2762a49b86907f37cbb09f1629a84794a13750c3996313e24ca993f0f61bc578a922e8588893617692909)
(br 132
(k 2 2 0x538bb)
(br 154
(k 5 15 0xa689984acb123e2545d94e4fc9c889444548889662bc978a5)
(br 136
(k 8 30 0xbb2846f8468951be5983f1461664292f2922665389991e17424c5192f26622c558a712e27c428912b49389b02650b2565b46184fc9928a539952fa09a4b9250751e4a4853a9a0f22e95a214348bc92210b184a106d14225439869544132534419712d62844891729c8f8ab2fe4bd4f28623e5188d0fe185544429c11226b4a2899a922a29f97f0ad50c418a308b28a4d847a5e136938a292f29e4cc5b55947cb10ab29225453a5206b4e48f828c8594e2c5511514cc4ad8b08323ea187d13f4a44aca192a52447d451514941069f8a197f53c95949266918518ad23e19cb78ee14f29c47d3f3162c49594945cbb3344a4af)
(k 7 33 0x8d9172b41be478732b224cbf94909a959622a4a193912227c418770fe2525389506f95f2fe53c9f9170de54c9987b152564a18b34ac9c9250ee29c5297649c4d91f1430bbaba1bc3f88d93726650c5d9621e4388589462242c4339392da1944b8870f21c4448850f61bc9b13913e2ec5909b9622e8ac8d2162c28508da2724689511b4a446c771592368f99a204528b311e2bc54a1612f45565))))))))))))))))
(br 92
(br 138
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 62
(k 1 0 0x0)
(br 69
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 130
(k 8 29 0x1d45dd3929c23cad59c419630a75fc29d471431dc5e84e45695b27a27a0c46b16a27c2852529c0451a6998d64d4bf87f24c30c698b21125485396d20c2a45b48d27a51c9a9760be27e41a8613e3b8524aa85328a254a69a64f45389115250c4f92518e2bcbf91e958a492b28e52c9c9332be50c968bb282514ada6e15546c9695f27e56c99a7615a224a48c71562569a95b0de4ec5193f2ca5fcb08a6a6e20c4fd2515e8b85d94308f4f4b296f15e51c4f8bd1462dcb3061a361dc4f92d17656c59a1205e587445331b951ca29392ca28c5b90953c4cc88a4e24a4d85b8d30fe29c998af13e5cca4967067ca74d49c8af46c4f48f25a31c5d94342c1331a628e9299a2944e55d0cd2144e48d2ea5c4a2a565fc968bd2d658434c51c9b92d2b2494b09492a662c9f94e5fcb99431568d899aca26e8b89b1462dd21)
(br 132
(br 143
(br 139
(k 5 17 0x2ec388a529e504bf97110a20c5192327e2a24e93b1222f43252d)
(k 8 43 0xbd09a0992f450879059ca0aba67c57d392a2979b102b5cccb879324a30835d49993f1fc8d8ab16629c4489307f14ea389f2aa06f1562ccbd24428c378950f215c648b31266244f955266146a083911229d6d1432ec0a3324a38b313e2ad651760f44495131a654b88a74941d4246b892512657ca09461752d16a1464e8a90a34f416a24a5d932468624a317658807526cc95749e8b315627caa88912d42c9d96d0c923453869a822a44e91e19225e2298e0928fe2344bc4d93242c4999227c5d95527ebe8624c91c42644f49503aabe4ccc70e25f42648d35a29c4883896a5045ec9d15d2869f82553d27e4cc5997f24a514388b528227453b060daaa89e9521921764c89d0ea124488a30c91b41483f2365543255d11eb88518992ac28c1d46d0f25f454846ae22ba5542c8b32661e46704d5b44894134d1109685d1226484514a234a38b314e2545593b2fa2a44c8b127e27485))
(k 7 26 0x5249e90b12a6985959c588c924627c3254f11b2869289d27e2369d8c717a0d329c9989d27a9685892514e2ac9693913e24c50d0b20c50c9c92d316554b39252ba57ca893d27619cbb05ba465048896313e57ca892d26c46d1725e0a145c97ab613345cb3))
(br 136
(br 143
(br 102
(k 7 21 0xbb2342c828c7511e4889507e09ca6a5743b94e46c1492f0ba50c519562c42543a8512be6486717f27c2c43a8952b40ba568bb1929284288f0a71c52b0750ae9a648d3909fb7e1a695a420fe4f835853a724ac6d14342c24d1b12b274256909622ba504a28538da568a185f106484bb0695d44a93228212f4ac324a3544b295929e5fc575450994fc4d4910712b44ad2309d48517)
(br 105
(k 6 15 0xc18ae9320ea5384c8da27a558b689caba4885747555429cae87b18e19c3c8a30da568539ad2a24849a8368dea08146a594306f2cc9919f1d49a8ad10626c9e8a106f5449d1651352245389d2820da29c90afe4f525)
(k 8 28 0x3d8830630e20d22545a90b1ec569762c42f8859660378c65144a90b2ec9924e2a41325d8fe1324f84885a95a4d84891e27a428af87f29c1325d84c90624426c958834fc3c8b10c927c9e81ac99274548b989d1524cc2d03b976cf83d86f6241c49310a03b8f60f84f13e5684194e4bc478b32341fd8301f07b27c5385d8fe1172ec8306f22e60c9987f10c19c4f9432b43983d89f2be60c398990be29c930bb1e42649125e21419c544632162a4939390f229ca311e1464d8ea12329c379513265ac4a86710627c6487309d264319830b5132a18538fe0952b45486b0fe27c389831324984e9661224d92f11e28821447a2e26c1368b83f0ee0c43896a16a9e83195a12645d8307f10c1268b8f216b3268b89b24e4f4830b5136a198e0ee2ea4c95611a28d1b)))
(br 133
(k 5 18 0x46c4d8a191e1dca49732ce2d4ca96b2be4cc29eb388f2922ecaf93929c9a9552b62cc56d27)
(k 8 30 0x4fc0ea4d54f0e234c318930fe2ba176a69592ea52caa8631a65053f544428a691e958990bb286af89b2ce5bcb291b1565149085d81525d8b150cb38a71af23cd299714d5b43189f9a69580f69594e9c85dade53c53d450a9a9aab83a92b4849a818ca6a562fe3a8af1928d85d8a757c29cab4f420c5fcb38a90bb53c2f847aae2bc4da561dca292527e24a2843a8910b19764195f12659c478cd29c59d651672aa2449fade2568d9212468b88b89597634c5b96627a18609d45c6695b15a58a562bea187716a2ac4ca5e28619a11e638b313a166698298931fc3b82857914f1d44fd8f1662b44f94e9582c5435bc29d2316d0fe254a293d2c2524ce8670af8febc96b26a14f1acaba862b45596f2ec18e29c4a85392667c3b9494ac5986f1562ed1714f15753455a4a12b234d39250e2674ae94927e0e2a89352ce2a4618d32d62aca1ab64bd331330b1334ba93f2362dc3b8d32aa31d27)))
(k 7 24 0x299594e4be89d2a2524589354b40ad4b4c90a3a5a5bcafa86a097f2ce534b9853a6e0de0fd4f17a2e22f4538a7a6e5b85b84fa9e9e93313708fa6a4fca987f2f257c4f92329c24cc91472544e4451355244dc6f26630e2994346c31c6489ba6a8b8b5))))))))))
(br 89
(br 155
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 63
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 143
(br 87
(k 1 0 0x0)
(br 171
(k 1 0 0x0)
(br 115
(br 136
(k 8 25 0x15b0a30fa2d45688708d13d2d49aaa216a9f91208a4989588525419c5f0792a428cb1324544699061a62d4499510f21cd7f09316a21c4f8831621cc548ad2445089d0a915a57cba95127a1e45089d1461462b4859621523988b8c95b49285691a0950d64949927c324771214d4bb04696a538ab1020675449f93312a2b43e9091a62344f8730870872b42f8b1126135544671090de5494113e5d8568d608934c850bb0952c41f89f2740de19449952538288632124cc3390210227ca10a72acd50c39623543248903f4943241f11a254146928951525688114e2748f)
(k 8 32 0x6a837820c9914a274488319461e49f9b150c2f84395227cbb1361524986a90a17a5382a43388d3545e94134c2f420c9f893112234bb12d13a2f4989290671a6092284bd13a59c9902f89514a2a4bb21c9e85e84c8a60fa5189d10a4b46994e2d69a84a4832b6254649470be5cc15a9e6a81acbd10a488648bd2d42f43c8b89221065193f10a1765485b4992d421c9505e94512a4c87d1524f49a89b0ee234428be27296a8627d0b0a91922748f0d308d2ec5a89d2b40ee15b2964684ca162245089d126378a290e10e1582f07e57c2e9330ce5044fd352762b4bb0be23c4292b1222d5170698448c65ac4386b2a2234a28aea8e4b44d8bb22e648a713a8a81aa42cc91021f4a31121cc3c85913a2642a45b428c831268588d2ec2ec951092444d5472560ce5692113e29c8a9622861768b88b8fa29c4e86a9520765a88f2664951d))
(k 1 0 0x0))))
(br 146
(k 7 31 0x2354f15a59cbb13f2a2252699831022644a42ed3d31ea18a11512b4444b50ce19242a5623c3249310515ab28a524230c11259c2bc5da2e6497b4544f48aa7622a34d4739c34c4ea4e0c914f2349a88525a23c69827c69a564e8a51861928a9ce24e9097f4cc2d4449be12b20a738699322849091d1462948a8790ce214389431be49ca716e36454909)
(br 152
(k 7 31 0xa793f24e8b9290338a395e24e4a415a9e59cd542c0de8b9461921aa8e9050ce4ec488a117a2b5431432d42244c8932122ecb995d2ce4ed391334ac4cd2139c0769352726aa9e4fcb59471a64cd170b22444f869a3a17a2d4c994327228caf97b0ee4a4699470f24b42c89113e4850b0e219c9394e13b39c24cc923cab85d9be1ce61837c5e9ce8a8739092764cc8b8bd2dc4e8d9)
(br 139
(k 8 43 0x4444442b4b11352bcc92de2ec2153f1da176518a113542425226a5d8b539ca08c30ee2bc9d8a8a4e4849694753c3b5050e742c6c8454e72f45387102344489715e3783f08e1dc538a52be21c2962688316257cc911e9a9730674fc2f8aa9092f4bf89fa3a1769d8a7ace2129982bcbb192216998a7a124ec9fa9214f444569712fe29c9d91d252a092114f216444aa9732ca55c5ea5a11a828444bb0ad2c52b0648de9388594251c8a8711862d4d504789339c5489d0ce2bc5d8a70bd244a3847a5615e5a864a2a256828a123a5549501cc9708a89a5fcab92d2aa4ec9a9692752b1065642cade95552430ca51525c42444696a2b48e84ac9916259ca88af2ec2d4ad91216a498ed0e22aa4aca1091162224958c3152b09be34c9c8b7)
(br 115
(br 133
(k 8 35 0x5e8bb04183b8872ecbd10224c449491621741bc9509f97a3e97d0a14f44fc9d07714c8e83b92227a428a79521714e44989d26a20c4a8b127a5246713e08555c6a94914229ca889f27e4cca685893a88a520992fa948bd2d410e578948b51bc4a4c90af57c4f94625250c8f08117a0d6648992fe6986a9392dc4ccad1290993552d0bb17a3256714d27a2dd1511d0af355470bd0b12825b87d3165fc17c53c6f15a4e43b92d0ce648a7a7e27c2145696a4cd27)
(k 8 41 0xdf23a564bb8af2822921dca29330fa21c419592822925552924229cb99672de2bc469612864f4bd07928c9689b26a2a45694727e2144785a85f28251cbb96727e22453935286618d52721271322ec4897a2a4a689f14a584428c316a1769c8ad11e82893a9e027d57132284122ab9be2a25683f04b8de37c4989f2c437c670792bcbb0b10b11291bd4f10e23c2a4a715e2b4499862be27c47a2a49d2b05545930d67136888a78a49432828896e13a11125217cd5326284bb8ab89218435854ace57c908508a613ea3941286174938954aca793b12928c9c8910ce1aa4c94d16e2b45291534c28627c0e8af2928885d8be29e29888ace252a884c8d52b24d42a54f0fca08af9261062c42f94912a34c8f1151625692d1570bb4551d1112524cc264672861bc9685523a5bc4093d27e9394727664909))
(k 1 0 0x0)))))))))))
(br 96
(k 1 0 0x0)
(br 86
(br 158
(k 1 0 0x0)
(br 143
(br 87
(k 1 0 0x0)
(br 164
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 115
(br 133
(k 8 27 0x9c869a621aa48d591021f45e8ae94629447854992544b881d43b992254538bd22c4c49f161146a2891b0e32a295410c950c17129c518a11aa9c87d12234c428952b22a4a189d11223c4989f4742f44dc7515227c4396b087224c197309a254c709f53c4c4518a72d40c69c89b2e253c27d3f14f48c324a317f21c19324c9b13e5a8a892a1a64789f8d3272538a198e3551115909f504919712c425a5183c97a8b84c92327e28aa18a1a82286968448a128a9c817c6701f2862347727e31c530a59412be4fca7a8645c630d524cbb)
(br 93
(k 7 24 0x494389712be665430a62be638a11462ac4980f879235111430d64e86aa2e29cba80a63d8ab12631c438430c61643c8cd444519430d520c508a55440b514e28c92aa21e48a945444455610791842d5391225d4334a114a3b8bd1112c49892d)
(br 83
(k 5 25 0x15103f25624c9993f34d111461324787b0d346c5a88109251c8b88911a2a49892d23a294588d5)
(k 8 33 0x11624a25e11663ab6554a592b26660c31d412461264c9a65acaf8b13242fe264d31b452ca8a4e56425e458c72d64c4a086d26c2c4792ea1168d8911522acb086384c9a61624184d820c670be6989f16224e3c8950b248ccd09b50c14c8b87d1324bcad8871262545591212a1124f89b102244558e212623ca904a8ab4cc9c9450ee20c918d306e56caa87d19a5644d83e9266a85c44f9a623cb5827c934cc34cab1060c931cd50d326c91864a8692a2203255115222d112244d8d30ea8e844822e4d8672be4ec208ea49c8894108f12c26c8713e0c249a2a53cb08cd12711a588589aa2768e9432b22a49c84ec8b46c3e94610220c2ba5593224c4a8a32744cc22c3887d1222a44c9362acbd0254af98e8893f22e554ae93727651c9894125e4e4548938551164fc932b25d42e89d13233424c9f24646cb5))))
(k 1 0 0x0)))))
(br 118
(k 1 0 0x0)
(br 133
(k 8 29 0x96829d3f54c4984993e19a698632de1dc5188f06a94e10c318d3296544358772b651c938b753c4c4a79572aa4b4588c71921aa8e92728245488a660bb3548a91d0765cc2186312631c5b8c912d2a64d91b2bc56c6488f22249c8301368e9572829f94f12754d5b11e5eca29712925cca594723648d390b52825b44a94913209c99a3245e85fd872bc9893691891a9e2463b9472be46c99a861232822251d28a2344c4a326657ca889d20a24c6685353f11e8b85797654ca184d9452a255cc911719254c66a5a16b4fd270a32c422e578c90be8a8264d31461468b9432664fc6a8bd19a8d848d3f12634c5d91720c1366694323a2ec54cc72d445c41a9e1a653ca195b1dd37)
(br 77
(k 7 27 0x24e4ad1112f15e14649c20c5f0164670c25a85aa5621c549262c425e494c192b1d49394116a1843f32425e146578872820bcc91262d5670b11f428c4991e23a4f85788f24e3586498e25e25e4752b2c2564969492de4dc9889f28222cd30979831d49292d2825b49389f16a918a496e37d1505797a5386693a50c9c905)
(k 8 31 0x4fc2ed514ac9685da4a22c3b8ab23a29e29c4e96a28c4acdf13e2bc4143b9860af96a9988324c938d30aba564dc4c96f17649c4f8833344452316e0d316e82a8e22e20a474bb29a5043a85d29e4e493853a465e84ad1123c23cc906994e19a0d529c92895292164c797f2de2743b96134c4788d24e2f50515e2665a8b719220c98a364bc0a8a9e17cb38a7a7e9590517a5fcaf8af1524ec475472de594bb19246c9795b50c19a958c702ad3350c4fa362369795b17a18e5d8534a09274ad1728a2dc5393b2464dca3962017c544af2ba4cc5a96d3242183f0ee6346b1222f52b2fe28c4ac6998e132192959060eeb78619be1be5d89d1520619524acaf282444928a09be2246994e1be29cb115914614622e4993314d2565acac93b23a5cc8896712a25623657a4a6983a92e5045dc990c32c4459922f65489d14e47837d232dc37d270ae9922643e9311522dc938b527d15))))))
(br 83
(br 147
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 143
(k 8 41 0x13917605d91b4e4cd1624f44589d13917651a1605bc492f539162af89b0992a42f4529211026d49689b13e20d4126a4ac7687690a1da8e86711e1412460d248d7d26a5d87511e176b585916227c5092b05dafa8e8668bd2fa9c85da7a2122125e89f2e252c9592127a4743a8590ca224509392d64a4c199320c29e9c98d14251caa91d1524849882a97a062a888f13a2288488597a1580cc4292d12223c58a162f86705e9464c51b03897646c4335428cb50ed16a4985d9562369982f44192127e08d2ec2a52325a4a4b88754245885f23a284a392b2726a88511e2ac5a8671268b92501fc7b16a4cc9a87d1220acaf96b07515616a4a91d14c0d25a89513a1c4a30b507b2a45f0919aa28c158218a34e4cd0a30f65087906b2be4c976204334bf96b2c44d51b11e3b4335830b524c5ea220a8a225d8d52661e44c86711e46c589354546c9492ae2bca18d3)
(br 161
(k 1 0 0x0)
(br 115
(br 106
(br 73
(k 1 0 0x0)
(br 105
(k 6 27 0xa3855cb70cd4fca388ea4616c238378d62624788d14a4b4b38872be858aa9670d64144388d2be5cd1124a2ce4f9210a396e4c4449092fe1ac8e92946c4c8ab0fa20c9992b)
(k 8 38 0x4e8918252a7a7e04b514a88551322789727211c3789d0d61fca39062469e9532e25e89892222e22c9f94727a4e484aaa24688891a5a23c4449f02989f0664e45189948c8bace13a9284fa422462229f8a34744742169ca46544a08d1a2e4849292d2c610d3710b23a4253309fac6524b39372aa10c245170b14cc9694713e4849299a162424488b396e2123f8df10610c4fa362a22525ea56147236858a7a6e45cb389ca5657c2f88f13e54d051232b614f20ca584f2464cd092be14c9e92511759ca384a4832623165195f0a65cc2f8b395522e9992d13f1fd0b2422ce8e8262ad91d45ca491124a4849493927a13c2f89f28e8284c45316e59c918430d658c518df4dc53c5198b0a64dcad90554c4441f49d316222aa96725a4fcaf93924a4844cd052fe08648d5308d2648ba565d88d8bb2ac1470972ed0b0fe26c9c96748c478a12aa484a895b20a45c474a3256444af)))
(br 102
(k 8 30 0x9c96e2164a42344d8d32721ac94a560e25a93507f59c59d3d2d62564d4850715242d44ca4a2ac53c469352ce618b396e8883794629e48c5452512226ca49352ce29e3a88545ca389ca6e2469684a54f5542224f89ea725248b83d12220c2656109e4a4a392d0de494aa93746c4ac8d8bb48444413288abe222698aaa6a5445194f28e1225a89b15642c20c9597a2165ba0a11b29e51c3ca162169ca6213d4ac2229494d25a4e4a8a9e2ac8b9370af98627c488ab4cc8f)
(k 8 31 0x26294a4657c998871562948a9050df2169b86f82168d9464fc4c8df4dc8489c93f53c9084249491d2dcb993114617c578988fe29aa789922a2626f83f8fa9188a92310c475052f453d5b087058c4337ca88751510cc9f94f0fa5e8a120a4e49282a5234444c89b10a9585b8919be488a08a384e4ab96e8597a246888a522a0d64892d2421468d92b26607f2dc990bd4149288554c2163a96221653c1bd1511b41437c8a94f4ac2f47f0df56c4292514f424888ab20c0af0fa59cbd85f2e626d374548593f13257ca595729e56c9591112b4cc4888545c4984c42bd370de4e4b793f26a1c420d051324751b2e648c2bd672b653c10a41a222dc929860b74448490b2b64149f083256478d3)))
(k 1 0 0x0)))))))
(br 80
(br 164
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 106
(k 7 27 0x22e49caa96218e8f8710ee1ad110c71fc859471224744c8a31a64e41fc1fd1f1324bca79370d62749e86f11722c42cb128e25c999212565e888863a3e5592511f26e1bc2f8a922e4ac888711124944589f46c4a42649492511e27c958ab1124da0a29453c4784ea4a51c3f96e2162565892616e45caf)
(br 71
(k 5 26 0x638950c624c4c8c34ac22c834445b89f26e4241d50b2621c4928a320a2ac9c89123a34c528a9)
(br 84
(k 4 13 0x20d0b17627c9589318e136888af13a30c6f8b7)
(br 102
(k 7 36 0x28617609f83f8f2c299f2d655cbb12e58c9189316a4a49924e23e5449e96b24e4cc358c716a858910711dc4e92f116116274851a60ee518514992c64e4488c710a1c49293621c2644597f24e176639568888fa6213e8d84ac3b8871a6419860712ec449312421fca392f10b48c8d8f61460832ec388b52369c86b0f65e84fcbb18e2c4a7a6e25626628c9b93b2424fc989768b84a50b0859325d91b07f1765186390a2ad05)
(k 8 31 0x5882d49f89d0ea2b68fa22959762144088711624c1ac9f06b2344183b8830ea4244988d30c2151d09d46c9b8438714142d4a50851be9383893609f2645293911627438a160bb10b24c408b111612cb51061fc9391b25e2444394618e5582865d8c32c45188d21246c858a52bc286414a793711625c9907f28658cbe971236564a993b29a0ec23aa183f9764192120a27249c6f12e5195f10b4fc47c618d60de42c4b8c317c46d2f059ca34248293625e2525189524e484b10994ac46d17011d4529628c998ab1751fc909766f97a12741450c6389f42c3f8c325e444589092dc2ce2ac4890b2c6848c710e4cc919210be1c48e92b26e2dcd3))))))))
(br 77
(br 167
(k 1 0 0x0)
(br 143
(br 87
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 164
(k 1 0 0x0)
(br 115
(br 146
(k 5 21 0x93324a896d0b250d1122a1cc5193514a1432d4c713e23c3f87510634c9c8d5)
(k 8 36 0x1aa0d527e8491524e544a293d2424c4389552f428256c9497524e2c43e93d25a3f8871220c997a48d2f2aa514949272da4dc9e92d5c44bca293727a244b5ace25e989730991712c25cc3695f424ba96b0fa2bea085eaaa5b49b92d5744dd0b08d03aa12184318b12de1f4bd12249c9b92d0e2a188493a484449462526681466c4aeab65b43a88d0be245094e44289c833ae6164b09430c928cb512d2723349b90b23c0fe8495611e4e44a8b51922f4c713e1a69586aa6a0a92d21ac9497a2d442cc94742124bc3b86b112214489aa31c5589d23a3348a92b16a24c91a2e19a2543888f2da50cb88890a92126a95522a1fc3e83c8992da544c19091162a44a9621268e8a5a4628c24c67caea7e54424c7f22e5044c89113e12a669930f222c4185747548c0951f4d52c4334a30519626a42c8890e22e8a197f2b628c8d04490e8e89a94527a50ca09095b42d4c73243549d0c734d11))
(k 1 0 0x0)))))
(br 153
(k 1 0 0x0)
(br 146
(k 6 36 0x2e622204996a5451531e2549687d26a4fcc94ac5192324e33448c9f049a5628c7f09f294558ed106484a19632aa4e48e8d50ed4144e8d916e424678a9)
(br 149
(k 8 34 0xa58192738a5a9a8896d0978a913e1ace726439c7d08d34d150994dc9393f02a258d1157d152522443f96d24e34c5ea7a514a09352424b416a324b696f26e45d154742d4a52c217a9c9431aa4144449d11112a5444792123a294cd02a21bcada2e0ce3e89f15d4fc8aa2249ca189916a22e419ce1924a4a694326aaa9370cd484164bd12a34cb092d0f64e48e9620bd15e60c2b96f10e25c93a2a4e4b393f22e48ca096129a50c6388f13a988a305ab06324359be36467909)
(br 152
(k 8 31 0x4c89b953296192a19aa2524995725e0c91226c4ba9612ba264a29592ae504a31128a92139c39d3913e34c55850d0b2d439ccd11705aab68592d2ce34c638ab286938df04c9292e658c8e94142c5e894a8637c4795f2ce3b44f87324218c9790922e5b842d2923a5ccb388f2de4bcab92d24237c8aa7a0e733228ca999728659c3c8a94dc3f8cd2a24f4978ab24227caf95724e31c8ba462d64fca091d21255c3b5172e659c6f94319245491a0a274678d9)
(br 155
(k 6 24 0x27eaa9ce2bca189711e31c31d1d22e1f41928e876a5a4e44c89719a31c829272522d4d542c9092f09916711e6ac4195b2aa648b712654c638a9a165e42f54924e5cca18d91a635482a2a18e6f8cf)
(br 158
(k 6 25 0xb52465bc698cd0ea2f25ac37992a192d2be4242d48294d2f61fc9a9492e61bc4788323a27c4e4649734fc6a88b2de949ce4848a92f10521627cb38d549c678df)
(br 130
(k 5 27 0x5e884a7e20c3f9352e69494d24e24c889212c227c4794939cb38d31be31c8b91519e36464923)
(br 170
(k 8 34 0x55c8b92d106524a094d0ee54c5cc9a8772ba54d6f27e59c4f85488b16a8e91542ce72c225439d3905ea722dd271be0c496315e8a8b518e4b48e95d16e1ac9f9352725244a95317934c6a8411123344790b56ca1a5e093a9a2744a91d56ca18890e742c42cc70c74fc6992d17a88817a858d51162745b9ce4fcb392d22a34c50ccd0c942449c8b98e37c45476a5e3284a42250b32439cb709391739cbd11d24e58cb997f2ce45c6b1be0a6a2a5046a9392221cc4f889216ad9434bc478d319a4fc710a1a923344a91715322227c9a8cd0579ce49c4c95342c4a543129424698b510b31c47ab61ceb392d27e37ca88fa36467921)
(k 8 32 0x18e2f466959109324b589f96a514888949065754311d534b996706495d212216574a09aa34c528bd0aba164b44794623a2d49d50c2c48e96e57cb18c748c50c9493f16a31c8e95f4d49083248e95f0fa4d491a16a892f0a0a86938a19be3646791522e11149c9a99d2ce4b4a18c723a05e8b726a475292d65749688b1291f44a4d511d59ce722a1928b85aa4e23aa6a1633c16aa18c922e4546791d424244a18af19e42d2f1be48447ab604554955cb99672de4d4a88b512657ce72fe4846392f19e37c56d2707d45c8eac202c694ab6564a295d24625aa48831262950b13f4d4a8894912216b98bf91e584e71b259c9091d1be4bc678b122e21693a7212d04457950ca088327e6552929659c9a84b45e82fa522869f88342cbea12252a888b39c9091d042c42cb51222c43b94150c479732ce08e91150d0b2ce5444593a484e72be5b8df094a86938d919e4543e9175b43b49f)))))))))))
(br 170
(k 1 0 0x0)
(br 74
(br 143
(br 164
(k 1 0 0x0)
(br 87
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 115
(br 94
(k 6 22 0x10922a0fe529331322d4a38b10be2120fea195d2c2154388b52664c49e91d12345c8a9352ec28c4cad60ce4d51b10e11528c8b0d64ac42cc7)
(br 105
(k 4 8 0xc921228c9313e49466877)
(br 100
(k 7 28 0x2462d444428c4692d5c4c19331aa4ec770a31fc1ac990ae09f2ec5f0ea1bc4fc8490e11128d1710a22c50c0f87f31c26437917116424a90468a32ec8a90b1164189293523a45c2125dac2454a504197619c9688922a4945298310a28c459330932d56b11113324c4588893e58888884952204378711324949889f23c2a40fe41946244969331621622d5432469789983d8fe2c51b)
(k 8 33 0xbb03da4a5ac4c95f2b25d4b093b2ba152a2858a5a60c2ec9126284848846a86559350de27c2c48f0bb45c1ad333544291d256334126bf9170fe1d41268b8b529e5744ca5660c4881dcb50fe60ca18990ea3d85aa460e64381fc338f63182357f5ac1765a8592461bc3f87514c2c4959271324185d8d5106274a917f286574ab0489521122345496a204c184eada27c4cae222c08d5e43a98915656c9a87f13e184379122b2388a912520c458854745fc8f4442126a91714a1c4468570fe1bc5488f28c4449992b4bc173266889272d44992327651c418a510a23c24d2f4542d51b))))
(k 1 0 0x0))))))
(br 146
(k 6 30 0x8a827c6f84e90e14417c6326a13e6692f0ea1fc4984f9aa414e717345c4291b0969ce4c8af1a628d2b0e720c2bc8f0ed2ac52855a1233c6c8a9)
(br 149
(k 7 31 0x46d0524e27c46cc919a05d89398e3588339c1d4b106392f39d430bb45c4c87395202e98e7393d1525bc9794f23a274828790e73548d92d27e2646691e152b38478d52bc6c8bd4449c84f85a41ed151ac9685722e524a58c72861ce3f85a90e10c298a509892352c3888122a10c638ee2924188f2ec4b88a95e1e45493937c3b4d319e28cb0909)
(k 8 29 0x19a34c6790b53c978df2c21dc55a4646c829171b22f4638b5176324ad94722a4749387380d54fce71fc9d95f2ae4bcbb12f25c8d9270e734c998b510e22c39cab11e2bc39c9191d1162946994920a2f45a93328e49cb710b16e4bcc71be33c8aa8611546c8b8af1521f4648b11323b44552d149354ac857a8a0c717a544a49271462ec3e9aa11e8d94525e8588e8c910b1dcb188597651c7692f10b4b45a9154d453c42d172ba4f44c8b52d694846ce716a4744b8d318e5b49794519e4a48a93324ea188e91723625c6f85919e31c4c8a91b23244188f414bca6e13739c4787396e2ac9391513a1925a841aae27c39caf08f31c678769be1921dd2f0ed1922ec638d313a2acab90919e51c5ba2e0e750c5489d19e27c6f91519248c93a0a98939))))
(k 1 0 0x0)))))))))))))))))))),
(br 132
(br 114
(k 1 0 0x0)
(br 73
(k 7 30 0x2bc5889083d8a394a939765f8670f254c4089f1521d4669aa2242bc5888720e1dc4083b0b227ca489514a4d85d9061764e8d318e30c2ec3a96113e554a48952324844093f2224bcb312154426d3d11e106658a19424948b8a7)
(br 158
(k 5 21 0x53845c538ea27ca79412ba58c9384f99631cb109f1a456c539292921cc990b24bc2248312a2849c911)
(br 106
(br 64
(k 4 14 0x13129d232f49c91125a59ca18cd18e2cc93917)
(br 148
(k 7 29 0x1390cf9212ecc28a091227ca2842af24d4bd93948c53d6d09f1624789c93a2b6a99610bf0992ed430bf1e426a1e52321a1cc698a32a650c4787b11225c912be1662fd3f10d17e8b8478b32a449c588b714e4d85d92d28e23ca19452ea4e44497b24e9d859ace21a56c4e88f2be5848b9512ce21c9f8ab28613264ca887520c20d4f0bd2a46689191225c48d3b0bf26c398d30bb2cca985d8b327d071470a72452f)
(k 8 36 0x45c908630e628c9f9532724448c8a3a4e17e03194e5b44a9762c4a998b26429c8909613129c4c4b12f42c85e9061764682eca72a420d4308b90d2ec539432942c45794f27456c56cc29790f6594869352c24843687122212c4697e1cd550891dc3c85e8a090d14726a5f92119f2aa2f49d9854c4dc976224a192214e4b84194615b29c4c9a62da29c8f14727e9c85393e0b14eca09532ba49c9f8d30a72bca69390ce67ca199a14e5ba462820cc5886733e274488a924e50d2f0245434845388392aa880834c4429a13526344e95548c939392e650cb888d2c224e8888ba6a59c06f28d5b2c4839212ec4f96619a0e614cb990d1a620c6389d51c9b)))
(br 170
(k 2 3 0x20ea3917)
(br 139
(k 6 33 0x86824ead9510d2624830f612a28650a0e5d87911267cae84890225249c448a12c43985f2f44385d9161632ecab2e625c5789aa9212916641986142638245292fc2864891e0ab50ca50bb2a44d8cb)
(br 151
(k 5 22 0x1870732fc10630e2c54f03e1ccbd1a630c2c96f09649ca9891286918770af1624d93915b2ccb3951)
(br 88
(k 7 30 0x5f04784e91629c24a5fa5212a4b8330ae20453c92aba16c3352148ca98ab1422864d84da7ea389182d94e4f84489109f4fccb014e9499a4642f8712c656c3387712a275232862ac23ccb13654d3b04da5215c3b94f13a18c659230cb2444a8a549c26c9182fd472f47304328c17c15c8382f58cb316e08b0a217cbf2de54c9d8711231d44a9860be2544a4b32ec50ca593b54432cc7)
(br 168
(k 1 0 0x0)
(br 79
(k 2 3 0x49c918af)
(br 131
(k 8 32 0x1429d96721a5cc5f93105d83328219c4084d4a5433222b6b688f29214e6596b14754c5b4b312a0509765ec6b5635bc2ec3b0a221ac78bf0a7a62c295711e2825ecc6985274142948ea2a451c5988f152564b68812aea193b050b029c8989452764e4a084d2ca14ea3ac217956d5d163166a985342499b12a0ecc6841352164658bf286ad9312b255ca988f0f29a85d89494e9084c8bb166338658b321a204ae85d88158c4a922918918a09391664c4bb10223ca193b15654d4b0509764843395919629c598bf4942c25092528e224598bf0be4c4252a394e4853f0a3a620b348c529732f25b4b08572ecb394b27e56c2c935286484a98ab21a524658a392a24492ae25e92d)
(k 8 43 0xaf4a4252a181635bccd94510222ca7146234bc8790a2584ae8a39526154f2ae1cc9292726a0c28762a4a70a3a1a614b197b1521ac8924e4d4b09254a42ec77099164338ad92250d2303b9761d55304c54f05589d092a193549c929764a82aea1a529c97a57c2f4c986b12a4d4ae99f2f655c699430ae28ca987f18658c8f15b4fc2ac4793f12e28cb889196630c5399616e4d80ce4ea462a4bf2ce17651c53cab9661dc55d390fa252a18ab16e30c2f48f2e659c51d3f17e17a2ec5995226d4b022c2ecb18a38815bc3990621c2f8531292a42c85112291828e93906a185388146420d390a72c647895029d2351d250a55ac29d4b0bb5cc1764d52911621c4b95d0a314a9389115227236a5da86176a082052355caf853a8e286b5ab65e8418b318e5cd3f2ce26c5f942127196494b791912a5249f9312be252a797312351cbd2ce26d3b))))))))))))
(br 136
(br 114
(k 8 35 0x266b98a31562bc5a8b1145254bb98b16e1dc2cca70e220cb494d24e1ec4081fc4e93222c5187511a2bc4a8b50d21664888729a10693834a621522b8791332049a8b1156ad8a99122665097f06307b296539731161cca98514dc4fca29612962544490d13a5c4a68ab26a54c5b89b252b38274931561fc2c86f26a26c458a70a74dc8c8830e628c4a44c48126e1bc4683f956548c332c16a2625098a14e54839ae626e5897614229c6d061932224a28b110257c3999f15e5bc4a8a11564a4971291552a517062a6e1ac9884c9624a426e274bb2965744b8af2aa45c438b72852313129a166918a12e221c4d93525225c518af15645c8f)
(br 139
(br 106
(k 6 21 0x1520be5896f10e23c909370fe2fc4ad291565a4399231462bc9985f922256638cd0449621fc578552921b44188d0f631421ca915628cbb)
(br 102
(k 5 20 0x12b04d96a31c5488b27e5143a88f3143187309b4dc9193313f1624549999628c578ad93716250895)
(k 8 41 0x2a97e5d89396617c9f8af0f2204548559551522fc4b887146252499961762749f8af2242445f936162524ac8690f2a8895ace2924cc3887310e4f44b85f2ce4dc4d848a5613a5f87f1462585990d58c21a154bb12a5ccae8990be21c5488115e25c4d86b1665085885d93a618da98905248c9512ee10c3786d28a504aa96626c2d49d10a5655b2043f89492e21c458690e20238cb0da5b4ab87528a5644389b204a689d12e13aaaab65bca90a95cc32d211451669184ca7a0ea2cc6591227a508515552c448c8f05a88358ca697f4dc06b5c49126e106c48aaae62c4bf09b25e4f4c326612652c5992731626e36a4c80f11207e1185709621d5b15230cbb059ac65556704349486f06e1f4b30fe2fa939321664d8872a21765085992e051274a902a4bb2aa5244492756cc59151c4252549961369b85091e16630cb14acc512b17658cc7)))
(br 168
(k 1 0 0x0)
(br 147
(br 98
(br 64
(k 7 23 0x27e0834a43a94118e1acc18489364982f87b22c8e92b09b21c4c84d96e2ca39848a2a22a4f8262549969988a844a3258856c9916a32ccb88705e1fc99a461265fc1d4aa94b08e2dc379910935f55b0ae4cc2180c45f0b648ca593323a12c4e8510672724889b256548488e60be56c8505249125627442ab627cb50832c62743b00915b252288488ea6581655b45426c890752c4b3)
(k 8 30 0x5504588689d154c58530e61d59f23a2d433949099454bf0bf24c9f8c71122ea4f813e498aa4d8464554ac176509061266581f9552c45982685995b1762fc9193217c6389b0756d426e488cd10a1d49991d24c2ccb715b1c448c56c9d266508245b52569f82649094927e1cd370da3543e96b0ce1d44f88912226c8b0510ea27ccb0a113e418a29623585f9232a4b18a9814d2cd0d14b5256336664c508b1a7e4e4aa94504e49b24cd50aa21c5b8b5aa627ea78a9a6e0f62dc8b13f2c55b1370994352312327c14d4a44f9521526349186b2725544389f1664899614517d4a449ab6614588bb29264cc697e2c69983555b2c69585c5532b64ac6386d45531))
(k 8 38 0x2fc9c88b146234b189d1022c41661560b526c39a621c4368750fa1544e9262fa359192724888714622c5248d17e252589960b5245230b305aac62744386b17e6586596266d330af16409b2d5392c616a8a8810fa1d4589321661221366686b4552b0cb27c5251d0995544ac1ac3d93a154bb058936274b706f03c9562f87716628c5790d13a2dc4c91206b454830339322ac8e8cb19a24419c8915e4fc458791065143a84893a2042d4932322a4951370933342ed2b0b21d44a8832840954cc918772aa244b112628c4585515e634439713065943c9392924a4468b29521265084a93a26c9f8508b11524acb70b1334409aa2622244e87f0d62fc8a92b16a2ecc7))
(br 106
(k 7 24 0x13f15e34c9e88b16e152418cd053871262254328bb2a43e85913f4644e85991214e5085d8d61521cc599061dc4784495d2566987919a3a89c8bb139244bf15b17e2725d8549662889b8a730a22c909450fe2c423c1422a95929c4e89b9a6628a792e28c244cd05399a578bb2321e4314b309716353d3f1392fd29)
(br 102
(k 7 24 0xa758c65823c244ab93729c29c6b2a656cb196d102949412ba9593312b1228a8538910761cc409330ce27c9909122a4a83aa5e2ae3f8508af22a30c40ae212929c5ba7214e2a48313f07b13f2a49c97729c27c871021cc204b10be13e4b81cc8693227e9588b2dc58c958b210623cc3010c6527c618a721a23c2a87f10e2d4cb05493e29c29c570e656c8688f2564885389f34cc5)
(br 98
(br 151
(k 6 17 0x10d1664dc699591162725f9331592725044584b29c8e89c8bf2445a9a90538eac491909d17e30c4b8b32a4244b1)
(br 155
(k 7 27 0x14e059264bb2424a49f84fca70e61ec5d92214e5885396a129244770a732c554ac9292725f84c4bb0d65d420c992ee1065f8cb06929c20c4b08317c9087d0b5204214b110c13e9f95b0a129ca90b123c58c4a5392ca6341e8650965544887d0ea2525486d050af658c9f8b71ec2b9151022c48e89f11e32c53858a42458284bb0d61a4538811166982a57d176474489550da2245a83d8812849d)
(k 8 29 0x13d1060914a41545a97d27cd58892325e4b09692b25344f4b78870be6ac618bf09132c39a7e1294fc9e8d628a2c6508b53265f4b0979232224ac96965c27e48b0627ea08baa6256c4f4ad9291665d81169e8752c2262be840a7e949692b21654b53c28a9f9212a6aa91d1534e45cd1502a963102484a70e620cd197313a56c8e8ada624e46988f2da554a093d2a64552b027ca758cbd98d27256d3316117e14e61454ab62a695895a7212b2625387318613a598a290608f2c668ca595b53d6117667c4c4bf2725b458d0d4a42a69ca2a4cd57)))
(k 6 17 0x196244618549762fc3389f0e69495d12a12a2c49d03b8a7284274b311a4f4658bf43434c5389d2c24344a95513229e4889f2042cc204914542545f89d11214c5485d94e092658810a134c2ec2ec4aaae86a6e1865c52f))))))))
(br 140
(br 114
(k 7 27 0x5c4204971364c8950f25843484d2f21d4468bb1811848e8c0a522c232d3f0bd18a4886d1295a4554ac91d22429d2108326e26c53a8208f21a094939324cc658951122ac514bd15a1d49491d2c2599510bd1761dc48cb325e5c48688714e2bc558ad08f1765844997127ea38a90bd45c4d94218a48c4a86595a56c979410ba30d31)
(br 139
(br 98
(k 8 34 0x249220b19761a4831374fc2e87510e2465f8419861ec2443d88326e2f86391e5082f8832de554b99672564ec9988f12968cb30488832644792b0fe40817cb35242b423cb32660d4970b30b32444b8892561425f93606143440ab215b2cc5e97f12e1066388b1766a8cb16508908133e5bd7124617d2caad87f2de57ccf92f246132a288f58cb39374a45955d2767044a533048a7e5bc4b967112ca83397625295865aaa6ac2654d0a287958c4593b1964acb89551323a841a5a0c720c5d85097729a67c9497326cd50bd564584408c2266909520489552cca297f0fe22d5b13623c95844a6e1222aa4789b126658c72c450c9f96f2fe4cd1d)
(k 8 30 0x246534b88970bd4a4234ad32c4396312b2842665e9560da2246387b28c2525095e1274a499050a5632c549862862447f1aa27e17a6a96f1465fc65971152334950668fe24c9b8af11a1ecb795b1021b423ccb12a2ac5485895a5946393605717c6a97e28212a5888d242544448b197a0ee4cc6a8614ac618931460ee4884ad232b45497604acc692f2b2354b7aa24a4cd83bac60be9f97a2fc4d87d09725442962184b88a888d1222bcbb0915249286a8a313612cb88af1224945d9420ce618a91265991d02cca1871122484929232fe5249b8871165d8ad0ce1e44b93f0d65e86a87310e5d43c92d27e1dc2f87512e2ac549321524a8bf11e24c4d8c32e632c83))
(br 168
(k 1 0 0x0)
(br 147
(br 98
(br 142
(k 4 9 0x659024dcb493f17e4ac44981)
(br 88
(k 5 10 0x5fc56c9316e35495856c910e65984593715a56cbf18e08112222c499961cc5092d1331449f)
(k 8 30 0xb494526207b284bd0691dc1c89488a5ac26d2f2ca4843081ec4d9524085e85949b2a4911372dc5995f0b8942574bb96b2be4bca495528e1e44bc4525a5145105da6ea68428ba0498831662b49b89fa6294857176574909521dc7509ba46a084f8a94ec0498ea1ed5b2fe51c6388b13e5494f29219ca08bd17648c358773548a894a6609b4a48689f9aa4bc3d8949221cc1165083b2c65d43e8ad1769182909a524418b722a2ccbf14114151c59a5613748c2fea395b434a485ba5e24c12226ca29392928693f2ccc091510d4ac4352112b504594a38e628e2cd3b1371264092d0489522dcb295f112262514a695f2825994f11616e9d92310a0d62cc3f93e07f08e4da8e169166214832ec19c568511662ec2189885a5d4968791525044297e16639a5228258d3307f03f936164a917627cd52642c62cc49afa4b41d4652d2574b293926e5544f8b88a25dca295f2d64ec959330bd48c3092118e534cb)))
(k 8 33 0x1422862ac3388d26628c3f97a254578b31224746a8568b189528a1bcba92d27e6444f8a324a5987f2fe2b6959472c44cc4a46a94322a56c9289f2cca384a8a61a450c7115a20c20c949470a2508579221623b8b18a129a4ec6aa6e0ee458a3a5a474bb0bd12b2ec6a9521330b32c65594708148c1dca314331c2ad2b0ab27cb125a474cb051a52286a391d07f20c2c4cb0d62b4398b326c132568d511a1aa4a4b10f62bc2e2ada2a59459817d292ec8e926094949354a0933242434990d52844d89192a1e49f95d22a2526e43493f0fa514bb9611162143087f1234345b89b12a62c338790a618c262919432c41d8588e6156998c751c1161fc730da1ec5b90d2862cc5092220c2c4ad152474bf))
(br 106
(k 7 20 0x4a434c868419520b66694e1cc2aa4cd4f27e14ea385399a4b85e93f26e458590ce27e8e84a4bd28c14e284c51523349f0a912129c598772ec4c41688521a1f4598539764a4a086b04b284a18792bc34c51d3f15e5b8a385394f5149592a28e314b695b0af21a2543b84323a22ca716e2f4bf1471fc28e5349494529c15ea38954ac598a3ac62dc2aa3a9474fc2546704a9211d4bf0a292a5d8599460f21547714756cb1)
(br 134
(k 7 23 0x5f85085529c2ec2fe12cba8910ee22c5529c5b8b30489165e85e9a61062842888717a3c98a1b43e88a92a0792ca4c82aaba5642b86290227c4395a2b22f438921146254448912c2204690988913147512f1374548d0a79320612644f94e132489430c632c4387533431529)
(br 102
(k 7 23 0xac8cb3426049888332aa394325605396316e4549951cbd83f0a24fd3714213722a50ce09912825893153443865a6656c162a38ea3225648d065a8e4cc2c98b2b220c4a85395250c508492b65e8a1ae21944fc6c54f32260429d712f65644fccb28656c9b8588bd2b28a8a7a6628a98a522664a44697312a56cbd91513b2429b93f0b10b12b44b8a111a10c5b8a68f627ca727211a418478a72f429c7f0a917a2343394122a24858a861cd61)
(br 98
(k 8 24 0x9b929045a8a4cc9c9212de259750b0a529f8a18c69612ba484b8845b06116bc8431715bc998d32f4204b794129a5d45f97156c51d2917f4fca108b040afe9f8988864e44fd21091137485652b60f861060cbaa7e949552624e48a989322594ae894ae2564908615a42dd2f04dd632aa4aca194f0be8c2a38bf322a08a3906147684449855942f55b07711ea68594ac95b644490492845dd6913711e534b492b2fe51d310aca4250459931266644478e628227e37a522fe4a49f9695c4990a107917e2dc9109710c2fd3f081164245552d20bf14e2cd6325e5c49089b97f4fc75029d4726e3a87617e4dc730a70d64f8116ae94e4fc5b8c317e0ec5992b08156c5c4852b416c3c88b08f2a4568c309129c30d3f040a9e598618fe5a44fc4593311e94996588b09472fe5c51d)
(k 8 32 0x1621632669b99930e60c378d3574a1825d7d1524ecc78a10de614cc8d35bc455552724742c91e1245984310612e2bc458bf30a15d4c4a69522844184329c14e2c629aa39624e44491d23cbc9592aa56ca1af608f12a594519622845986f086474419391cc23c650ae9623f851d6330e2bc5691514e5d89b84aa2a32c408b314e50d2b05122a4e4418a75c4514358a32fe6bcb4840aaa162bc8cab722a4248892866353f0990a116625647847b624c4b12660b12b4a314f2ec53cbf93124a594a195b5c4514a695b1434ac6f14768c454774a409a4843aa8e4dc5985097627e9487322a14719c14623cad1e4a682fd472a45d96207308b32cc38af2862cc9493f2c41dc951761c4508491061fc915844552f)))))))))
(br 144
(br 88
(k 8 29 0x2fc538265554dcb08a909f32ca593b117122b88b8a864b4a893509f1a43c9590a9a2a9480fab492918a919612aa564b589b12630c5553351c2aa659331665446389498a95895a4a17a2fc6a92d2565d93129e07f08b1371ac9f11252c4dc8f25a1aa33a4618c4b8ab0915ac4d82995727e57c9489304da6e1fcb785dd792b227c3889bb16a39733661169194f5fc11e4f9235b5530314910c52fc6a8972aea3848a46284a7b4628e9282eaa38ab2fc9293f0ee2245094f12e5c4bd14628e6185595528ea1848cd518650cbb0c52cc51c22d8b18652c20453d292aa316af94b3664dc51cab0aea99961511cc338792824b4c393f29618ca185455326c65894b3e25232cb304b2f42a49f943346494a39861566a8bb4ac2442fd2d3320c6ba84caaa27c559510792cc2453f0b35ac4b52b09128ccf84993653a0e15948c555174bc4a4e5)
(br 138
(k 1 0 0x0)
(br 157
(k 5 17 0xd529c29c659372a6504ac98a4a4314b31174bc4a52b14f2929993d2a2264728cd)
(br 84
(k 8 28 0xc50c55542c25a8c726e1fc4d9470fa1244188f17e1d4918b717a26e538a192926e4ccb492331429c48cc511a5f45196b1563544991722c4cd2d47422c5f92d2ec2e6628b51169e84f432c53a8e4e4a1a4627a5a862a6e3565c57b07f2863c89692319c4f42da9497d26a3548e94950caab0e27a474aa9354fc4fc61ae65ac56451cd552c55a0e10248c32d4717e5643c8ab1862345283145fa8e5e97d26a18a5aaa6129166838b718623c4c8a525a3545d8c715654ca786294716e32c638ab61c979272ca4cd2b12f12657827c3f8a32fe5249b9ab2465f4958c310629ca394b4a46a9352ca49c4992f15e4cccd)
(k 8 30 0x1e42f42ca5eb362ec2245d96a1443e8bf4a42f48b0bd5bc2ea94a7a2bca882f494976252102c29650f25bc4a4bf286628b790683838854d0727e5a57f262554a196d16616a2ec55a6e2349302a691afe2f8bb5e43152f0bb2522aaa585dae28b894a6a0b52da49c578c71864bc55971126949172aa4d44f99a22e2cce513f26e25c988b326a16e9192f0bf26e4bc938691362bc558e227caa88322e6a89b82ed4345d250d518517e2de628458bf2ea5dc579aa2f42f4bb2aa9195f0bd296a097314f20c52ca30bd1aa57cb09732625986294b1a628c5e8cd2644ad6b0d54d4264931474fc2f52f29c50c72a661230712fc3b98a5b43589b0762cc4192514e2caa589e9654dc5588d14721a594bd2d626ea18435292ca9588396f1566685ea6a2bc728d503ca52938c725e4cd39)))))
(br 134
(k 1 0 0x0)
(br 168
(k 8 37 0x26a0c519a9f8b32c6534a09371aa53ca184789597a12e05f25c42a5641c9f9421694ac39aae1864ac670bd26e28ca192225630c5301aa564d8af02b4a12d2cc9332962444acbd0a1644664750a225658d413341421e4bd3542f458c5994320e3547924ac68164a11962d266ae209b0e622450d6322a4cc284af156958931465aa2e15a2fc495072662ccbb12551c5c49f0532ae3344089ba5626eaf99930e18a9f8b332216a509431aaa989596314e5844893313e51ca793727e4c4be9534d423ce54a44c415328e57c9b98718e629453225d452b0a6c444a56254ae92f1ca2f4b294d1aa5ccb08a129e50c999352829d88d25a5e4aa93d)
(br 147
(k 8 46 0x13f0d19954c4a2a5228aa09330999374a4c517129454962674504b32da5fc4197925a13312d58caf99b316628891765354926a2829e84caaa53c8e84758b132394b69451765349b93325e5fc2254f26a5e49e9472a61dcaa94152c4553b08a95b4a5232722840932d4508b2962166b197f112296a48e50b547498a52166d288d1c3504335690b12640b30cb45ca798a4cc3f8890b52b4a912a28c9188711a264508e52d22f4578bf11d2746686b282be82c5172ac2c4988a1282638589aa4dca993b0b15345f54513e5540da475292ec4fca6a5a1669c95d28e4f452a861129292b)
(br 148
(br 151
(k 6 27 0x6117c30c2b2ad8ee534b688aa8a4fc31c612be4b4b1095ab6d584b0b11c450c4897e13f3145e906106518ad8959629b8b1a6629a8e851a924f472a2e29c9894f)
(br 152
(k 8 32 0x2c433eb1a8a54cd587108b4942b5850bd19c55d991062ae9a89a9762252323a34d070cd454728b89254fc50567135091ae2584c293d0f24d49294f1a63949f8278694745bad21524085696328428e8a91d26a2ec50afa1672c49f94f264a096f2a69d82f2b1a0e59c638a29152c4419352fa22aa38b4a7e4f4a79414ac55c22a24cca94d09a28c41ccb15e395410f253cb126a59cbe91d0e2284910d1ac654c6992b1662445f8a126a4f4a694519631c4194f57ca48a98bb22a4fca38af2ea394a49671a64753709ba3aa189ba962469995b)
(br 153
(k 6 28 0x2f83891e4b4b093f2c42b49312e4dc5582c4ad2fc25ccb14d26ecf895a9215625858c770d612cbb12b0b358c7345ca393923a0a945caf11739445c87276494a994f)
(br 157
(k 8 31 0x16262c448990b21dc479b119956c6289b28259c9e94929e50cd09611420bf856a4a61861a8a55c3989f0fe306a98a70c52cc56c9599558c5a45e85910419c95a8215a4aca98e22be4944e8ab13e29c9b8b551c549625241f4a10b3584454bb2863549c8b0862ae22cc2b4bd2866c422d9915b2ec1f4551573545c58506a9422753517b4e46ecadac62b617a6a858d71314a18cd272958a28cd1963382c5572d451c2c4be9b129e28ca91e4a0a46186204a18bd26e5251d07d0ab952256a2a46474a18a32920ee5a9532446449194713f6c44c94f27a50ca99493424e48e85da4a2725091215b314a196d1464f48e9372be53c9f9674b507)
(br 131
(br 142
(k 3 3 0x16a1225e97f)
(br 150
(k 5 15 0x2b29188bac6534658ad29e20ca395f2ce5249f937056a2e4d4a79a928251c4193929259d5b)
(br 84
(k 7 25 0x2fd630a12b55b2be16a3f89126e6ac598b88b131a4ad830835bc5189f9264f44dcbb09d06922c2da6286189b8be5097a27c284870ad3344c8509022724f5af12218a288a39375d45147d16311647850a8613e5a8b30c52c64d4cf8f226e286a296213ac585a889176338b183fa8e6a827a45ae254ca38b553d23)
(k 8 27 0x2b613aa38630ad24c26c910e627c5d84d947326504628bb4ac59d990e0a8e24a9589d176a2856cc312554c5db0e17aa693d1594d44fd6f01e4b489730d4712218c4faf625651d3714513a22c9a9372f6cf8a29572de62c4597b0934fc5d8730c6244c193745c54cc589f26e518244bd2cc2d28b97d2ce53445cada562d4d29612a6049ab66288f2be59d470a327c56d371760934fca29424f5631532aea78959aa176204a39b129a1e467d4131a0c53168bac627c0ea9296313eb88b1b561cc5056106ab0e9a850b3217629c27c7f0e624419c970a214e668b50f24d52b0670b29e845a6e1595c46a96328e54c5a87953c244b196126e142a78795bc23c508971661666187d0e64f4518a297627c27cb509f4d45693a918ab8aba462c6ad861a7e4dd43))))
(br 167
(k 1 0 0x0)
(br 139
(k 8 27 0x1162ccad0b21ac3f96f2ae10c288770ad2244b8598975c458cabad215a9a849a2a19750d2329a382a288a97613605f334c327e1d44e8b50e62bd250c324617a5998b2da16cc98bb1451cc1362685f58c30c918e2166658339632249b8b4971454024af4ac4ac4ac9aa965349f9574f426ce51571222ec5a8e523a28a17c48c8116295895a9a2ae5f80fd2b15a2c5630cb15ac88ad92b2240f2bf8a352455c95abe0811943c9ab1464d49e9691422c45a9665bc9b8619630ad0ad17f204c519a3545e89b8ea1a84b0934742d4508c216ae095f05aa86b48a335612e728890a49452da4d46a875142deb221962fd230bfab63948eade2c49ea7e27e13a569691492cc72859a560c517d9311e0b326e95a9a16356d2309314d3946298111264417c4f33e2c4cb52ca90a90a94dca08832463952d)
(k 7 27 0xb155c3d95929a2ad3725a4e433e9b87b2de4e49695712e534b195b132a389b9632b69f89b1665e49a85c48f11254c3c94d13226cad8b898a2cc2c4812f24d49c9414aca584ac8f2c226ca58b32f2264ad8c52e24d4a996d244a495f2ce4f4a18a1))))))))
(k 6 30 0x11e919732d64ec9288aac22ec55ae217128224c5aa2a3145496f2b2a9a0e2469e854d15664578e511528e9595d0505594549da7e24abc847a9a28e6a8c70b098a9682f5154dc2554326a56c9992f)))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 110 ≤ p := hlo
  have h2 : p ≤ 110 := hhi
  have hp : p = 109 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closedAll.2 (fact_or (fact_or (redAt hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 111) (hq (112, 0) (by decide)))) (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H1.result
