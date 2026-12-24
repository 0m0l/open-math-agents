import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 3 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 66)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 153)) (Nat.shiftLeft 1 159))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 48)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 66))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 30)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 48))) :=
⟨(br 168
(br 177
(k 8 35 0x94833d352929194f2625548393b0ad42c9796129a354554cb11a25642cc914a50c9e8db0ab38c45cc32fa2468884d50b35c4448ea8224a9b8559d224a45c9896120e50ca69371b642c8891d4342169494122e50c8f93126e22e97864a0e11a2ac4bd0b20e7485e8ad2cc30c6492a43430d11111216434d727a36d1906199b35c8688697e5245094312614d4ec478c912a1a4448d50fa56ca989314651cc193729233c5586532ca091912f42c46435ccb41c4f55911f53c1962ad3b47435c9a8a52a65b4a096111e4a4ac94f20e5348691d2cc30d171c636d0513d21a6e8e7)
(br 189
(br 115
(k 1 0 0x0)
(br 192
(br 30
(k 7 18 0x24a474444bf21a4dc24d190cb324294e305ba3e8285c9b6232172918be9314a49b891a164bc6491d11918a469411374146a8ab1d238cc31051c62fc9194d11150c98889a4a41c44482a1a17e478929422e4d710d20a29cdd)
(br 45
(k 7 21 0x1232863a44d8af9c6444b689daaa42c86852a6e232a789b8e323289889ab2136444bf0e950436cb910b1c68288b88ea264ec5b943032abe918cf0b93543165fa22262979411193a4c312f2224149b8e326250c8388f2c22e486825e8ea4641c98a322fcd71431823a4dd)
(br 15
(k 8 27 0x5c85e8db4645f8d51d2494195610db4dc4750711d232508e311943447430c6ba462f46d8e34142328b859a2241c27c8328217c8692b08d47c48d5911e1866786a8fa44c9b88c8db28436d4f0d713b474918d119e564a78db1c68288c9721aa2e48997e6382287d0c530cc90993744748f8e326251c48d372562e48994117e374a18858c317a8c88291922e2dcac8d515a50c83a5e22e7489492f27638c9a89944420a8c92b3442acb08bf21a4dc5ba4a1726d88610b2ac2b455a462469d85993e2e44bd3116d4dc464a11252beac830d1944c464948d51c6a788991d33c2dc5e8d519e5f8869231194dc9491723e36c71a0a14a18a618e332438c749ba3386386392f20e32d190c7284558d111917a2fd250a51564786392555444498925584494b91aa18635464a6e0a22ace30ab2627488ca1a13735c9d89da1a47ca691714e34471a0a20a3a4dd11936c7f)
(k 8 24 0x18635c4152f23e4ac948b91424949884485597a4c430cb913e36d190989864acbf1551424651310b1d26e865861a4638c62941474314618dd3244a49188391135c5c8e9256434414a11374949885e8a0aee142988db46430c9597e2524dc8c88744c42c749ba1c64942f51918a5051d0cb186374c901c5f45099120e2945c96d26245c48d130a25fca788f21a50442c2851d28627c9890722647c6da3223a2accf09b1aa33cbf1070ab4eca78931864a48894d21a36c71a0a1c630cc910d1d26e83222e4748388c9d22329295511a26c8889ba1a20e4650510517226268a462226d85390514a71886883a0a4448c97e1371665f8b112a29c568b91421428588c90e89855882a6e44c8693b119294a689da822324791f0a14ac47c9297e226a193110538c415071726b8828e93742b))))
(br 207
(br 30
(k 8 23 0xc526e2628396110d42ca092b28644c38cdd1292fc47d2f0919868c8599d21562fc64a2226e3748c8e92e4126829432b24c4868e32222225f9071ba6b845d0d0a51068c885a6e41c7488e8d715948c9da0a15630cc912323e4d4b710537441450d231ba718b612330c5e93149417a5c9b621a47c8993515a15688853a5e21a689311d20c932c6ba3211932d171532264bc748dd246949250cb2165b84d85ca462645292f15633c4f8c91d261837505222494649260d74c48e9c61726d8ce1172fc6785f913444434ab1a241c748619191429285e88e986828919072165b8649c610722656523256284988e335c414749ba2766d94616e2fc869412324dc649050b71194750b13122671844d23123414588a526a2dc979412223246a8ab1d238cc313b36c4149193120e284678b91c66b87190d3747f)
(br 45
(k 7 18 0x14f196294294e31ae30c9b8d11314944449b17224a41d131d22225f8959371b645d0d0b69ae4dca191713744c4a5311422fc6488ea9e2465c90d20e36d190c327a53c9a93b26e5045e8a717e50cb69591c636d050c11d2414dd)
(br 36
(br 195
(k 7 23 0x5f91920a35c918b71c625e25e918ab17e618529921d26e85c9b622e2468292f20e4d44791d1aa2e45f92915a494558e91ba21a374b713115a3146e9c62826d8fe1863a44dccb1c62dc464db19e434464bf06ba1638c6d9232b25b5050a5186648749ba458be91d22617a8c9292aa4345586a91d19635d050d723aa085097220a5f871992374c70e317e35cb69251d22ad11)
(br 15
(k 7 20 0x42c6e85b9962b447ce311d2ac5052b06b9465f89196620e5c8a1a2617a196558c946450cb088ea5e354588b71c6618519313a442c5e8a149414a64841102234588a11a243448cbf1194bc2f525119504748618659ae474598e3414414869ba3f86191724644c9d91d1c6888db13b09b48c5594117e17e5c84d8cb4142fc5590521a4c4838e335c20a8c8ab1c661861992374c7)
(k 8 20 0x15621c38c5596b35c234c30b3186978718de1562168c9232944dd1311e23a6786191d2323a5411231ae5048c895956282464558a14741f452a2624a9885b4c30d7294719314dc7f0db1410d548c6d9065c8a68c30824c45b8d52562ac658b92fc48c35c61a0a1f45088f92b2e64949b11d20c3796d13b4dc2acb91111728988ba6217a2ac598db2628c84652324a4a4888b92fc464828e315a2e47491111a5294618a38c61992226414749ba2524643a4ab17e17e898a111732a9d89da8220aac8828ab25e564928e348c4646d97232438c35d052822ac678c94744949b8c9232988828e93748b)))
(br 51
(k 8 25 0x858bf21a17a8c8e91ba2464ec558dd41442ca68b926241c6aa6e17a928a190b2dc44c8e8dd38c2e4db1291aa2c4888b724a3a47198612918a5b51d1ba254c90ab21620c5b93114233c6a88d20e142748a19074144ec95913434226858599869b8628c3324434dd15b23a718b59b6038918e31b630c978b914a3a48890d0db46436d6d137041a16378b71862346289b2ac4bd7f16d142478748a12324f82f8a156445c8591323e5542f8a153c5048899e0c3464869412fc26e8c86ba1a41ca1897ada564498db1c68286288ea0e2fc7199220a3a4dd0643542e51d1254444955f1422ac2850b22e50474937052a26474469110d72ac5e94f19227c839314642fc8ca1a23e1968e9071a226e6b9430ab5b4ac8e3414414869ba36c1f)
(k 7 23 0xbf19248c33d0726a35441ce32aa50417e8c8ab4444749491115638c8d10b20e9b8859423444c4e91194345dc4651d18623e8689322e1aea196d2b238d050b71d2414a08a737448c26c918c3414475191d220a44ce310537430c8997e2824145f8c9444474718e929e45c8ca621424647497220a2328591321a38c4194d20e374d710c10c9a9592da4748391129a9289d9b60f88b)))))
(br 237
(br 195
(br 63
(k 8 18 0x42c899111112fc435371d20b930c5f8bd4644648b91f28648d050c332444c8b91138c3a4dd12921a2169b8bf1aa2268889b8d518a9189195613b474a192322e8288e9920c644c8b91138c414869ba0f89b868a0a3746a8ab1d21ae928b9232324444bf10524a4645f9962822628c8cb172264af88316e354978e91922acc308122645c6e91138c4915f10d4dc8c8c91ba4142cc4d90b15691832c829114648b8bf16e354748ab192618a791f0c645ce316c504db)
(k 8 19 0xcb19e5049b8ab19235c6e90511148c5b8648dd38c464918dd23a8586b91329a48c628b91563a4c30c31312845f8b93442e4db0c30c34649b90d10b1962ccac8d517a41d0511110d414b71c625219e898b32565f8718c33243a4dd0b336c3d1250e34749b8d71292628c8a092f56448d1311923c2ad4f1252fc4dc8ca1a0ca1ae598b717a2ac6d89e9c62fd050c33243a4dd22c19e38c88a4653caa90b1d24dc48d251112fc2cc44cc323a29c6b8cb17236d190ab2be4dc6d91d4341968e95929e47c6d88f9c6828869053745b))
(br 45
(k 7 21 0x33c5586599238cac9231312dc26c8897e504434b911d232828db0d511945c45d2315623a8589ba0a504748e3192618839232764d442d0d2223529297d10d4744dd4330a654988829c621a3e8b991e232a088e9722fcd710b1c6414dd)
(br 30
(k 8 22 0x1d22225f90d26e464294c909b4144ecdb1c622621a8c8bf26e4149d8629560de718e9282324c310d15649430c8323e33c6293120e44c5f85f93620a6585f91e20a718b91426b8869053742cc618ab17e4dc38d052823a4414dd1131862ac95889aaa2850d11d1864351912923a4948c97221a464a1855a4a4ac5c9311c644c444bf14241c6e9ae2b26d88620e0a2928ab196246719411d24dc4dd0d1230e92945e8c926241c86a322b235c598931362ac71a0a25e3a4dd1b63f8838bf21a32c9b91913b414718719921666d88e919226232929412223a46498618626e918bf1722845592b1c66b8828e9374a3)
(br 15
(k 8 23 0x2dc314c31362e4528d10b741c6a8d712933c7485f91943448c6b8a515626caca0a26e718868e937417e61891a2242c568c51a2534838b316e35c474cf0ab3a47188ca1a12335c8e8e3414414749ba2485c9b624638c8b92b22637442c6ea1a1928c88291d21a4ac8c8ad17a2ac6e9ae2524146197e276474568b320e42d2f0dd2627488c92921a3a4718c94444744c52326e564c894d494464db10c4945c88f1252fc444e315645c509411d24dc474bb94f26217e899071728c85f91943435c45d0d23e41c4d9591c6828869053744ecdb19c63c3551d222494948ab1112fc509411a23a430c6b8b922e22e989074644650d094a7653c9a92f2864448f89b22e56471a0a1ae38c829ba36c7f)
(br 51
(k 7 17 0x71a464742e4d71254c4838a10c310b2ac9e8ad17a41c6da321564a4928a15642accf1252325f84a4bf1ae4650d1112162845f8cf1c6a78ac93b23a2329190717e50c9a8b722245c32d1f1b638d0510718638cc90cf20a3a4dd)
(br 21
(k 8 23 0x978b316e33c658d526e41c3250b10e2325588d1d236c718899072324d8495372826b8325191b6508679371b68688b8d723253c8f8db1c6828749ba22648c8290b1962469b861a6250448d2b1563a4444868a14944742f4d72262fca1891a624ad190c314a6488292338c38c678b93746d8fe11920e4dc68a464ac748db1c60bd2fc6788726e38c58a261b6508918c323a3250b11926e4f4ac94d1622846da1a2ee50c8e94f0c342cac8db1c6828828e9374a3)
(k 8 21 0x1371c64ec528e912a2b4538a123226c4789d8ab23e4ac508c51c66b86b97e21a45c4497221a464648e34c455430d19142898918db2163a4868ab17e4445296d12950448c9892521a33c65a3a17e2e432cab1a236c50a3215f17e9192932e4bcbeab223a42c8b907262354678b71b638d4f13b0cb35c8e8db1c6828619923f8070bf12b48cca96d1294644657d07d284a08509234744648e8d753c474558a12e420e919135642b24752321636c71a0a3242ac1bd051c63a4469111925294620a434dd)))))))
(br 195
(br 36
(k 8 21 0x558829c6374538bf2562dc9183e96617e32cd70b14944748c9721963748ea1619256c858a510b33c379231722ac74986186262508bf1726889d9b60afa0e4449294323e4bc68a4643412a618bd1b68c8558a09424789b8a153c46430d172fc29a9d898a3a4bca0ab21862466b91d1962ac6d8e341430cc910d1d26e8b611348c5f89ba1a0ca2fd3110d53c38d1d06194a2f46d8bf4644647493524a5046d93618635c8e8ab1b638d050a50bf30cc90e93748b098858a3a24ab58ab25229468a464342f46da3222657c9497d21aac8618db276a78918d71962ac5e8db1c6828509722265f871992374c7)
(k 7 18 0x8693723248c2fd0519220a2468c91d1314bc888e930c44c918b9156534659252566b868925105434b70ab38c3a4dd13b36c4c438d1d216494aa96d2823a48885386194a2845c8bd1b68c894937142a78929112fc2fc679192be868dc97d2862628e92f282ac89195921a4ec838a71261ae59891a3e2ac5f8db1c6828658c317e648869053745b))
(br 45
(k 8 27 0x8e8888c323a919551415b49b86a9174c44dd4f11126c5c8928e344c5f86a9171b64450d0c31ae2aca791f0fa20c5f86599223a988b921a41c6da322462468e94f11f4eca989322e3545f891a8629cac96d1b638d0514320a38cdd15522628c678d714e4a4688b91b62cc6585b99230c858ab26e2be4dc8fa4a3a45f88589b4342fc618ada9e2fa6b88ea62286b0937172434838db4642468e88fa7629cd498b29e2f45f96d2b236c71a0a216414749badb8889251d2644a685d17a21c4448d21a6a4434bf2da5645592f17250438d1d12f53c4c42e4bd1b68c88592332442d051310bf4ec898cf1563249188c97a4bca08989d238cc316d0c5474528b9262564868cb10538c89846a8614a68842c9f19e3145c88f20c42c918cf28433c7d17e6b8749053758d)
(br 30
(br 81
(k 7 20 0x859412224942ad372aa38c32cbf1d22225550d0a79861868e9311ae36c50a3218650c918bf17a2cc6d8e34143a48292f37441c494bf21a4dc32d1913b414718719922766d8658c521a3448290b1565047498620a44c868cb232284958e335c414869badb848c889864dc6a9071662845b8cf1d22268e894a8224632c5f8b717a2cd051c62264148c92342c444528e3324414749ba36d93)
(k 8 18 0x1252464745b90719e45ca08e90979862fc42cbd464718869372522944089315638d051051c66e87186594a374889921422ac444bf21a20e9b827cc317e2f51911d2760ae6b8a51022ad050cb0b341c5f99220a6e86e95520a474e373c44c8591116632c7493713743494888a8245c2fc528bd46424c6194324626e598ab1c682838c91a3a648719053759313b36c30c63d312da47482888a7623a5b874a8220aac86199216e344858ab48c29c5e9c620a38cdd08999e14a2c4c313e4ec658c910d2dc2951d1a42fc8c9411ba5c88588ca0a50c958bf0ab26e9193117244c444e3142196838dd35c1368f94f36c43))
(br 15
(br 219
(br 51
(k 6 18 0x11108f2ac465172262265f8cf1aa17e6588ca0e2324c4e90bf284355371194347189b91911d2cc9189b0bd47c5f89d956564498e3414414719ba23a47c718dd3244ecdb)
(k 8 24 0x92a4653485853a6e246ac85111a21c529412762ac32c990e934448d051051bc48c829291c68e8439920bf44c978628b945c32cc913e1bc5590b1d2618a088ea462ac718bf0a74144c8888cf35c648678d714e53c988a516e54c4f86f192618598c321627c9b86f11241c658a511e35c718fa1586b8c315649435d1926e33c47891a261449886a94213230c558d121c41c988de20a30c898fa1052845594a12548c7188f14e44ca0a3a2e42e48997e2324745593b2264dc5046d9422825f455ab21b6a78979072225849b96d29a294bf91712633cac94f1c636d0517217244cbf0ac38cc931c4348290b3741868290b25649430d191232fca985ca8623a5288c9d223a4ed111053743146e93138c234918cf26e38c6ea2617e4148f8558b925e918c512b24641c98a3220aa18829c6374d70ab36c43))
(br 51
(k 6 19 0x2ad1d2825643288ca62262aa86b9315b42647d1114ec48ca50ab2e442d0d0db4dc464a10cb11930c8e8931565646d8e341435c898c32622e4bf0cb186444719921d2414dd)
(k 8 23 0x28488858a4a5648e9410832648b8aca0a11a3786795617a3147486f16242cc31072625c8468ab17e4788294a156172314c30d529c3785590e2c448c9914117e5089194a19642c6d8b11c6295050bf142444288a51f42b06b84aad64c94f09a4a4aa86ba3226e92892a6219e8985590529c47517092a46354504a11f442c3d8b71362245589b8832cc719862e4354828bd2fc4149194a63832c5fa3241c529921d2414859ba1074148e885a324ac4651312f48c48c7d0e318664897a82132a188ea9a1865f8829ba3a44644c9050fa4ec718c94441ec678cb1aa3244f8c515638c598db13730c30d6b26a2464c84f8ab2463750b0d7136478a6232474918b717e9282e4cb0fa21c8286196e38c6489e94a33c748db45c430a1a462868c8949d253430d25172374d1)))
(br 51
(k 7 22 0x8e8468db1aa38c508ab16e4bc68a464341bc9b9132865fcad8b310b4bc8393113647c2f8db4642764acab35a44c6891f2aa17c4dca153c44c6b8a1282478254c721a3546588f2522accf0bd19e354a097e27623a48d190a74a44d94316e4d4889170d747cac8db1c6828464cb23e2547199220a3a4dd)
(br 21
(k 8 24 0x2e42fcbd1662c448cb726e4bc838cf0b72ac508e91134744a54111d14335cb68bd2b282832d1d2262268c8bd1d2858619921ae7188290d3746d88e8979ae4ec468cf20e4ac38d230d725e3291f11e1ae2f88ca262524346a97e14a1ae5f8950ae3547d05994a5085b9231b64948c87198644c9b11d17e4653114d222204838c51963547491321c2f4dd0e31ba28458895216444c91370ad20c5f8891ba5c9160d74642ad1d0c34dca088ea7624636ca1059906ac8618bd2328988ea9e2161ae9191d20e29c48cb3129564a78db1c68288f1111564147499e2e4444898b92fc38cc9113374c7)
(k 8 22 0x9185592535c689192aa33c4d88ca622629b882a9e20a1ae55a7623c30c6f0ab11a284a513b20a474718c515a2b22b49b0c528447897907222494414cb1c66b88e8ab2329891610631c8f85894233d130a11b62acb90c308b44c828d707d44422cb92fc314464c33243a4dd11314222626c6ba464dc48d310ad11a3486da320d25589b923066618828bf11d1f4510a111a1c4478350521044185ea321ae55941222344651131c62fc618de32420c558e911a2248e8c9294414749ba0ad20c508dd2e4a3)))))))))))
(br 81
(br 115
(k 1 0 0x0)
(br 195
(br 45
(k 6 18 0x5092f1964a4cf0d142c88861aaa3242ad4126e36c718e91371b657d0d0659862f4648bf0fa2cc508b91ae36d1913b22e4bcbb92923233c838b30d720e91883a1638c6da0a2563a4dd)
(br 27
(k 6 22 0x20e25e67892a6e45c888c9107504718559d216e30c2f4e917e324598b911332c508d746443468935142564a794127a33c979772524643d897a4641c4750b16638d050e31d26e85c8cf156414db)
(br 36
(k 8 18 0x9a93112545c839412aa444718e90cb26e868618bf1962cc448b924635d190890f62dc8c9070b748c858b317a2ac71a0a21a3a4dd0b936c1b69191d09b50441cbf1864a4859111d22264dd0d0c53242b4748bf18a3444187d1122cc5c86494235c6da3223e2949e91920e1629190b1662ac5e8e31b6828868e93741915520e20c554a125e42c8894126e324718e90c317a32459861972284658d746413530d5b0b148c41d0b1662f4558e34143a4dd15936d9f)
(k 8 23 0x137232414439410f62cc59c5993609b2fc508b96143a4a510553433c82a0e2dc26c5ea5620a33d23123256444d70d716630c659552222345f93721a12330c5e8a146419e294c32462ac8b8bd4159f1370a54648e9291ae232a086aa222823795f156156435050c31662e52360442c5f8a5324324e30e93742ccdb1110ab494748a11aa32c9b85b8811422e5190ab43430c45ccb2324aca69371665f89194d21a42c658b31aa2fc5ea0a2623148e86594a648649c61d26e86792336c3d))))
(br 183
(br 30
(k 6 23 0x5ea5223c978b110e2e448cd521624a508659562946b867a6e45ca08c91c63a44c4898d746450c23e68a7635c558e317a828718e93744ecdb)
(br 27
(br 210
(k 6 13 0xc92765049b8db08323a20e5f92f11a32488a463a44dd0d08719216e4d8a517236c6ba3205132c858d11c62846da0a20a3a4dd)
(k 8 21 0x475251b642c9497d2aa2265f9411922465551113735c7489ba1a0c9474888db1174c46ba3219e4743d8b30b342c919071c636d0506190d0cb2953b24a18a3e892ada20c9885f92526ca79550b71968c8559230bd1f5131232261aa4d94218638c959ae2464646d8a517a2acb967c414749ba1d24345f92510d23a23e9198612a4d85290623a3e88ba6217a8c94f2aa17e64423c9b95f1d255a2617e2acb90db1725085f865a0a2844191935c414989bacc86a86897e284438cb0a52ac32cc920a0cb434928e930c2ac899072e44acd70c938c1c69d90b1566e85c86a9962cc828468ab30c2ccc90c30c917a919431965f88c889a766b89188997e4645e8ab192958749ba192374e36c448c889912fa32caf8e31ae4dc7490d1425045b42dd1d26235d1911d10748c9a94314238d051051d26eb3236c1f))
(br 15
(k 8 22 0x1aa2648b91914e1f433ccb16e2cc474a52822ac828e31922622f4648cb14e294589411a23a4c30c322638c8c9ae20a1aa8e85e93641ca0911131464648ab0ad294748529662266b8649c610628444c9b2761bc528ab20a2266b8c90bf0bf48c468ab1922947498619271b6e0c8558bf1425c8718e937448c598bd18a474474b726232429cbf0cf45c35c658bf14e14e8b89f1d226cc30d5142414388fa2aa2848c97220a718718e914e6e8828cf2463245b8b31063a49589d9361365086a8c315a3145e88f1f426c6197e18644cd710d16641c509721d26e86e8c938db70b71195045588c91d48c8890513720a6185299222233c4f8ab20a344618c92fc1566191335c47491891a4a4dc7490d09896e32c6ba3218635d056dc324e30e921a42c409ba14e2948e8c525626c888ad226284748538a111e5c86a8c323a2e46497e18644cd710538c2643e9411026eb32ed8560b9124db)
(br 12
(k 7 19 0x4645f89b12548cb688ca621625085fa3a5048288c90513e2fcd711d3243448990d22242c528e930c4948c8bf156224a697217e434ac9312da2acbe855a3227682861a8214a354618ab474314c90d1196294465131b626c87085a263544d9421aa2045e8ab112294b911322238c8391935c4ec9885fa464dc468a50872ac828c910538c6d8e928226e4148890d1d26188e92b0bf44c7191935c3545f8bd1565cb4a158158e321a42cdd)
(k 8 22 0x1ae4745f92b1364948c861a260d2aa88ea4620a254508c51f441c1a53b4dc44c5f9412561f48290725eac8495232329885597223248c5f8d51b62ac831313242ac8c8cb1ae18c64911136234a51052626e82fd2323a5048c8d11624c426ca110e1a2828ab1311c64acd71232263788e8d722636c588ab20c4746a8bd2e4648828b91922248888d15a3a4a510d2626eb3e1234948c91719641c9b88d1d222286883942186648618d70bf32d0510538c44c748829864750b1052626e8db0ac01)))))
(br 201
(br 30
(k 6 17 0x91a4a434888d522e42c948c911d50444d371c63a4136a18e920e4448690b1ae8c89b88ea461ae8c90d21633c838b31c6828828e9374284db)
(br 0
(br 21
(k 7 31 0x156584be8512aa234a095329a2dc978d52b64ec56d112563a48685b9662841ae91a0a20a464cb10524621a89a6e23a41488a0e0ab48c495111d229a868b311328427691a0a2824148c99620a2b68c8a6a1a9b84746b99e17e88a0e0c85f8ad18a344748d72fa5344690d2525048c8b912321c3a4a50bd2cc435370bf41c4648394212f48c9ba0ac082fcc3324414e311920a434838b71d248c508b342c44c828e93742e4db)
(k 8 23 0x678c52ac8687d0cb20c508a0a3a0ea2acb90db156a788390d2226b88c92522e444bf05b4c34eca794d2b236c5985f8d238d05094a4621a5c88ea82464a78a1a261a44653122e29c688511131bc36c508fa23244cc311724a41c869111665f88e8559ae26c5e8db0d22cc71a0acf89b861a0a23c949131a20d52848e9111f448c828e91442843e8822221a291afa0faa081f4510f6504468e932a2cc6904da0aaa85e8898fa2b46ba3226e2cc83ada11a2fc4a8a14c435c9191922236c830890be5c83218a6482ad1920a324888e31d2234a510b20a3a4dd))
(k 8 23 0x2fc17e329412e48692f1024a49b8898c34648588ea0a19e9d81f4cf1662dca110b2225588c905156438678e916e344899232942fc414a118a2e4559ae11130cc91053744dc6491338c20cdb14d22e2c241cafa4a3a46d8e321a2cc50886a6e22648d0b0c3324324254ab14a20430cb915a2265e88f1ae36d190c321648c688e31b68289d89da462464645f8b144c5b4aca4a252a092f11323229471a3a22e21c50a620b332d0511d3244a48b90512320a9d8c922242c528e930c48c8391121a4bc958ad1c66b88e8831664c46b82d1c62e447861a2642c42c6a9424bc7d0644bc748e33742b)))
(br 207
(br 30
(k 6 22 0x11f23a345291aa2568686a95632c9788994212548d1721641c6494126e3a444c4a49e92f26e6190d20e53c858a119232c988d74644ec528d715633ca690d20e2cd050c938c414749ba172284db)
(br 15
(k 7 23 0x2464748888d16632c868d512545c3795f21624655888992284a09371c63a42949b92f1925b448d7712f56ca79072621725b8a09ae8c89b9112522769195923a4648390b21a246678ab1432cc71a0a25e414749ba0b94ecdb)
(br 45
(k 6 18 0x9891d44c8390b22223a468ab1925049b8e31d22aa4dd0d0c310744c9888f106256648b30a51f44f86197e2465c8689ae8c8ad8619ae53c6790b1aa3245e8ab1372fc42ccb1c68281f5051d26e8db)
(k 8 27 0x8e9591a23147490d20e4dc4a51911753c4483e96623a26d310cb32432cab1191a23a4a5089a462324190d1425348397220a2ac8890d35c3a4dd11720a374e3046aaa6d88e8928cb44c88846a164acc294d14e564568871d223a838509072264d88c95923a3d8679662269885f9073242ac598d51a23a44094a286232829072c2434d70bf246284839721d26e8828dd136204889c61726d86e11136c5051d2322ac718d70599364746b99e246224c306797a4748893715632c448d71aa1aa4a8ad1a22845c9072fc2fc6191d0cb35c688b31b638d050c532420c144ab1122e47491111a324a510b13d414749ba22657c86907123444a18cb2fa42c6494126e3a44743a4a52262e4618899ae2851902f52318627c55a7635d0509ea0a6e8828c938c414db0dc01))))
(br 192
(br 30
(k 6 13 0x4948c8e921a23a2e4bf0b323a8885999238c48d0512336c33c8c889a464448290b1193244d4c51d2618828bf18a32c959251424645c8e335c3a4dd)
(k 8 21 0x5088ea0a2545888298644c62862a321429888993718e4a46a8ad2fc48c5f8de19e558948ab2e444c5c9171c627c858ab20c4148c91d2944c4224a532447c9291320e1f45f94325632c418b91c6284d71051d26e8888ab1112fc3145985597e2845c8b746430c9192b0fa289411111426b88591321a2e55511d2b28286a93721a44474a7614a648829ba1ba414e30b936c156918aaa4a38c5c8e91424343243a4a515a284689411772f46b8b94641629d8c323247450861a1653c71a0a1d26e8db0ac2fc9b8899424745594127626e6485594a2265c89d9ae1668285e8ad16635c5c8d548c414e30e93746d8fe0f850850a464745593b0cb4144754117236c2ace30e3196648678679362e4bf1191412fc6490b19e4149198618644c838b32324ac6288997e32ca18b91c66b8828e93745b))
(br 12
(k 7 20 0x6d8aaa4a4dc648e30b923a2b251d252622769b8d5159262948c948c748948bf2268682fcbd14a29c569311922cc4184c5172e4324a113132c474ab13135c2ac891b68c8449232ee5648e90b29e21a678bd20e252538434d72cc17cdb1c6828869051c66e8859191d243417c3e97e1d24ed1113b414718719922766d8658bf18a2ac3152f1232e44146f1aa3248890b1d2618418bf156314509191c66b8748e33743d)
(br 30
(k 6 17 0x18642c50d112c2354868cb1134dc24a91a2e324a08e91310b948c529071662844189496e4346ba3227656c9189da3a53c5e8cf2162ccaca0a21a6e83e91738c4ecdb)
(br 45
(k 6 15 0x30c528e91a21f45089b17235c49455a2623a5f89b8db2268688e8a1a624ac57d852ee48c504d71232e46da320d74ec8e91929e38c6da0a21a38cdd)
(br 15
(k 6 18 0x1292aa2ac5846aa2232c5090d1134dc649411d21a226248d130c32fc5994122226c30cb921a41c4c4b710d35d190cb2462f4a78ab2165dcac94d19e41c59a0a1d26e83e91738c4ecdb)
(k 8 33 0x2be1a29193711d284a091911d4142853b09b20c314c909d9865588e92320a5046494a1131125f90d142534839721d26e86e93738c464db0bf20a2ac5c8c523250c6e8e335c2468995b16e3146b93b0de5346588d2224bc8390b2a617e5596111e324a08d51424dc6d8e31d217e5b4afa1a1562528e8811724349e9412222b430cbd1ae36d19061a16276918bd2b236c71a0a29a4c4869ba15889855a3220c6a8e92224342e4b31b638c33c889ae0e25841c51719641c6a9112fc1129d91d2162cc6d8e3414314c90511062e49191d2222346494a1171426452520e58447852aaa5046a9371b638c7484acbf2aa868688c9141314568b90c92f4c28619122846b8db46433c48cd714a2f45390710b2ccac89b1b638d050ac434828e337401)))))))))))
(br 69
(br 115
(k 1 0 0x0)
(br 195
(br 45
(k 6 15 0x42c8c891a3a2467193b0e3414a089d9921365f8b311121a534979371963544c4e91c66188589ba2630c658e335c4746a9721d26e8db)
(br 39
(k 7 21 0x8c85fa2616e6592b1aa2243550719e284a6874a162163a48f8d74dc4ec6b91d414314c90b319e91883905222718749ba2264dc989170de2325294d0cb5043a48d09f1ec4bccf20e2565088599238c44c5b8cf1a2918618d723a48c71a0a1d26e86e2522824190d1aa41c448cf29a256186899432fc42c7491f26a35d3711132447c59a0a2269184d8c538c3a4dd604284db)
(k 8 19 0x38c42d1d2221b6928d125244c44c8897e3a45e49ba1a17e22661865a3a4345c90714235c6da321664ec6b90717e828749ba0a532c4d4db1c635c6197d25242c649110ab3a457d0d0831864746593121a41c5c8a11ae36d1909d99642c6b9072462ac6d8e34143a4dd06448c474a111d5049497d2225548682e4832824445e91d464284cf0b725632c5997e14a1c66199228642c8991121a33c918db0c938c4c4e92344ec6186ba1648c558e31b6828749bacf8948d52be48c71891a162846485c88997e8e88ea823a448c8e9311964342f4b914241c6ba3227632c858d712641c918e34143a4dd0b936c37)))
(br 45
(k 8 20 0x6ba164ac8e882a762764188b91d4c46488b97e1862ac3a4bd1428989b9291563552310d374414918dd222718748c321a374b91b61c6474689252622e48988897e3a442c5ba1a2622268e89b29e42c6b885aee226918b920e36d1910b27648c6d8e34143a4dd06426c4ad1d14a35444ccb26e42c718db1561b69d897a0a17e649411190bf44c868c918a32c6a8e91c66188c8a122233c5f9051c66b8749ba21a4646d972c08444bf24a4344bc8b8a0a5650c859071428c841d1917e9b8ad90b4144dc4645b8e915a5293115633c8d09da0a20e56d1314335c44d2b1aa4c5550c332430c8291919243868859a0e44c948c91563552311120e45ce311d1aa5c8749ba36d9f)
(br 0
(br 183
(br 27
(k 8 26 0x6b8e303a17c838b92261342945d11348c44c92986232504830c94f432c5c8d7226194688fa1724d85caaa0fa2cc899420d72628c95a43430c5e941192354558cb26a5f85f91121a4dc748c92344ec8e8d719629c6d8e34142944ec929591d2618ad0d11f425455a2623a2349b1132e444c8294225247486a622622ad4f11317e4c49794155414a284c720a32c5c88297e36c64a3217e464828cb1c6284d76943a4dd13b1ae50c5f92b2aa2ac898c915b22641d1913b22666cc18c95dc50c89a6222641c8293b1aa4452310d374374829c636d9f10722621a44cc322e5048890b11f324558e90bd1d241c6590511d2dc649314644444650b20a32cd710d3744146e9c636d99)
(br 207
(k 7 19 0x23e2828e92b1ba2527491713749444c8e8bd1aa2ac6ea4632423a828bd1723245ba3216644d3115b23a7185c9b60c62fc35c8e8a5284c8888ada17ea08a18bf53c4155512b2ac474c90bd23a8c8868e34c4324618cb1b65b84d85e9ae294748bf19230c8d05ca4a284658ab1d241c98a261d26e89291920e284868db31449)
(br 12
(k 8 23 0x23a494748c526e2b4479231a220a528929362844148891d2822fcd712b1254dd6d0d7142aa88e9920ab16e324a546430c719174c42ac2acd71c632c444bf0e92cc50a261d26e8868db0de4bc55917112314529192e423e6b91921a444478a715a3148b8d51232e4464e90cf1ae83883a6220e17e829962224d8869ba18a374e30b936c2ac5885f98638c748cb142375130ac1565292320e2cc48ca11aa246718cb1b611a4dcc30c333c38cc91191b6324858e323c4dc899072fc2948e8c31b638d050e937467)
(k 8 25 0x588859562dc418a117e21a4d9911235f418c85a6e20a4ec7110d1054dd6d0d753c2855511d32429465a322564348ca621d26e8928c32223a4838e3196285130ab1421a2528bf1ba5c88690514a474a08e917e1a4648dd234434929191722846d8d73144dc8f8e924a26e86894996554a788890d20e5f8c90ab1728c84ad174c432c8693617e30c748cb26241d130c920a718749ba36c2b13b0c5474748e32261928c88e8919862c49d90d4c438c9b0ab2e44ec898ab2842848994310530c658e335c30c44513196324568829ae2e4bf0e93746d89e1d22e4838d113714a32cd71ba19635d0d0cb21a988929372464c48b98622e474e30d10c32fc2fcdd1962848ca2636c67))))
(br 201
(br 51
(k 6 18 0x35d0b0ad2ac47d3b25620a5089b91a33c415070c32fc345230a524641cb914f0c34642e4bf20e2851309598b2b624ca192323a8c8bf4c432cc910537448c828dd38c4ecdb)
(br 39
(k 7 25 0x8388ea0a32471861a621968c882a9e19e4149b11944c42c9da6e18a5089b8a115638cd70c324626e8997e0bd4645f9721d26e835d0b1d21c46894d0a217c4ac8311a224414cf20e32c2ac959424c4a18869ba1ba6486e8c538c192659051ae4d4928ab15a444bf0bf1a2375230511863a4719071962846ea26c08db)
(br 21
(k 8 24 0xfa46430d5917e0c32fd130d72844449b11348c44c91a5224a24a91883a325051d13b1ae44d4f0558a545c89a620c530cc90c920a71855859a4a3a4869411a2284b90e937435c47c55986494ca8832624749589ba2620a2f85ba461663e84648e94a5085585591330c918d52fc1868291124644c9b085a324148993119e1862ac88a46354870b30be142529072e442c444c3324414dd0ad1ba718322822fca78a0a7650caa8469964ac464a10c31ae8286a8c532442cdd0c317223255a4618a374e30b91664c4568e326e32c749071323751360448cdb)
(k 8 22 0xab22630c418b70ab4ec32ca11131962cc5697e1c6475230ab1664dc9a88e97e284a690d4c438c8e9921d26e85c4a10a22ac8592f2fa504648e91baac87191720e2844750d1b6534c510d23a284c29311c6294a08dd1d24682385591321c2ac5091d17a3a4a510614a2acc30711f42946196e23213e3e8ad16e5f8254c33243a4dd04d0d529c588ad17c1f42ac951a44145f90d09a284569362aa324418a121a36cc50c921a284435051ba3a443511234190a797e18625519071194464291195dc23255ada2224d885a0a1865f5590d520aaa86190e5042ac5f9252226b86194123a3a48d065a3a5088e99214a4748592915a20a869111d29d88e8e3226344928d721a988749bacf8558b117a26e528dd1b62ccb9))))
(br 207
(k 8 21 0x186c882eb2a24ab6882ab235c168ab10d5f4414a50c510d5b4528e923436c8994221635c959291d2a088b923222414838871ae5dd190a0a3236cb911932441c2acc322642c9a9291c68e850d171d238c89a621d26e82acbf2563546791714a17e509371921964a48c91d20e828a08568ab4647488d19285883892a264ec495111aa918868d7226295310c920a7188b9230be44c839721d26e85c9b61b88890712530c8e850a761422ad1310515646827c37a323d882a9a33c4ac899432fc23a8c9374c442c898b922e41c5e8cf1563552311d324434dd0ab20a374e30ad36c67)
(br 192
(k 7 26 0x1191d24348b8510be32c9d92b0f641c4488294233ca18859922565f868a46232434b90c923a48c48d0717e988869ba36c444ac91d38c35c9b88ba761ae508cb0b34744d9432564c46489597e1a216683a46232434b910d374374629c61726d85610647c5f8b90692f44790b10e2846ea2610d42c9d94d2aa2169b84aa0a22442ccf20e32c32ca126250c648658c32fc41c68a4621a6e88291122e7189d9b62322fc2ad231c632c508dd44c4f)
(br 12
(k 8 20 0x950de48c2cd130d14ec568a51132844947495626eb685f9112166b86b91322e4448e90e27a3a44aa8223a648898ab18636c918b312a32444a3220e224529192e42845f90d232325310e937431421d051424448390b0e929448d190a117e2acd70e91ae4ac9291926c7185892314230d130bf232435311230d54347189b10e504888e9234256aa861a46294a0894a3221a5c90617e3143151d3243a4dd0ac4444ad192461068f89893e1aa5088c93120ea7891a261c62848f0ab33c38cc9061a2641cbf11d18619e8691f1b638d050e937467)
(k 8 20 0x2260fa5f91d20a53cbb882a76226508868bf22242cd711d26ebe89e8e912aa08838e91b638c898b721c474c909b9862ac6d8871ae61519119123474749252aa35c71a6220e106528892e42dcdd09b90744c47d23282284829771412168e8678d7162354a0a5620e45c449722261068c8a1256555311372462ac4150d4ec23261992192414e30e93746d856166222618cb1424dc558e31b632444d0b13735c74836d3743435c4a5312b62249193710222286895972284838db4644749d8a719638c6da0a1d26e89e1ae2ac8e93b1962324186294233c648bf13b48c26c528c34c4434dd11f23a7188c8ab246224598c32e46d891885a322fc618dd44c67))))))
(br 207
(k 8 27 0x948ab0b34644d51d2ee4ec9886197e222aa8618ab2229188599236c4c48e9c61562fc5089344c0b4414a09322545389b0fa0d51f4a107d32444c47483156554888c91aa3a4a5119136435310a11262644d89514a35c8710d1b6464295172e42945f9192b42ac568b90ca1f4448711362fc6497a0c8718bf19e23c8394f2621f4688e91962dc4743e96629c4d88e9421b645cb90e915642c5b89b1925287190b35c48c5f85d0fa8988e87d1422544c8c922614a9e8b10ab2e436d0d20c464ad0c31b642c978ad0c32ac7194d1aa3a46497a1b85f8b70cb294898bd0bf33c4649b2221066d8c910b4142ace30bf0ca324558e91c6618558c317e414988e335c430d722244c8e90d26215a5f8c910d30c7491a1563a4dd)
(br 183
(k 8 23 0xe311144c7490721a21a6e8648dd4c441d1d0ab3144349b11d4641025588f0b320c4686b12a33c6e9ae162374b90829ae4c48e91328432c8984451330cbf12f17e33c528829ae2dc8688299632429d1710d2b46a89d9d217e53491a222324349b0a52268388c9171425c8a190d2323253110d3742ac828dd38c6d85626e44c8892f111504445190e945c6488f8b34144648286f1193447488d1363250b14320a41c859111aa918869ba156374e30b936c37)
(br 27
(k 1 0 0x0)
(br 201
(k 8 18 0x24a24a6b9111054745c94f26228642d1911d11d414cf0ab44c3448591348c30c30d530cf2ac4acd511325686882a6e5f8858a5324414dd0c920a4446e9c62326d84ecc31aa29c898e919619e50867992192414e30c937432c6197236c4643a4ab16e3742cd0511348c26ce31b6172464558e31d2618658e318a648562262265990b08332c2accf19220a6e86e89b38c6d871905232324c30d120a3a4628c91ba4688e8b921644ca119c2f4a091120a23a659311c644c358951ba6b88e8a6a56494a18d10fa41c8989b11332c48d051134d4414b32fc19)
(br 12
(k 8 21 0x5290b2262b46a8cb28618a9d8559d218a838898869864d85f9231565c8869232323253110d37444c8e8dd38c6d8a08a12324c4899071052fc718dd35c264468628bd15a444bf1232e43792f0c32264bca7956113464a508890b44d5512f21c475052821112ac828e32566b89b86ba0a4ac948cb1d24c53b14110b464828db2843a4dd0a1102374889921588c9051c6232434c313b1444646532a20a3e84693644c4ed230b12e4414dd1232329886b90521a314a08e32628e8528dd3244148e93117244ca1123226226618ad2fc67)
(k 8 21 0xbb91d276614678a117e48c48cb91174c42fc678cb41c48c5fa26216648869ba36c4c46e91d38c29c558d11d244c44d1926219e5086599236c414619c624a44c6592b20e4c4678e335c324dd0c323a44c9583e9963748395b2fc4349b88ea0a38c6e8db26c43444cc31ba36c21d172e42b0e323a434b692b107464aa891a26226a7841a6e1c64d891a0a50448c648c34ec4c4898c928426e8591325641c988cf1c66b8649ba25223c6a94f1022ac6e889a0e2266b97e1aa3746d9172e44f05f9864ac858a114a48c444c910641444c618e94ec474ab05b90630c559720b32ac648a121c434dd11d2264446e9c629e6d8508ab12b2fc718dd35c43))))))))))
(br 201
(br 195
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 33
(k 8 24 0x41c48c82941474aa9291a2494888e913b2625b50d0b74644ed4f067a4689861888a26414a988f2865f89e96d27650c8389da1a14a9594f13744c194889132f4474e30c34c4d708b9862dc508e921a554b90e921a6e88291f0ab48c48d2510d4dc4dd2b125554345411d22824151113721a41529052a3a53c6892910b30c5c91310520c5b93146421c61911324262628ad38c414869ba0c8435132da11e4a51d102354474ab13d5dc1a432d1d1d24a53b13b2dc4648e9111193a4a50c323a438748c3564474e30e313644d3112b2862ccaa9372263a4839720bd4ac918c322649444c831c6256494898bf56c989ae1d2434dd67c1f49294f21a464db12521a21a9b93110d44cb089aa2223a6a8749234a49d82ac588bd24624668a764bc679591aa44448cb717e50c838979668285f9231565c8839192b2474a69111d2a082951d2524445599221a6e89b9231ba7181f52336c3d)
(br 109
(k 2 2 0x26523)
(br 192
(k 7 20 0xa7abe554a697312550c4ec89a3e232a98a0a564bc4653720e2325088e88ca8223a50a1615646486a0a1ae46433d111372fc828b722e35483929172918838b1216294559113242b4629c616e6e886850a16444465410c32242e54d2621aa838a099e08f465171ba23a47c8b9194142ac6199215630c408b92523548f8dd48c30ce311121a2fc6a8ab1722768e888a8219633d2910b14a648859194142fc5590b25e9185b9ba0a2444e31fc3d)
(br 12
(k 8 23 0x559ae4c48f82b97a186748c51723548388f0e933c4ed0d1232fc2cc85a561862fc67a2620a0de558890ee17c568b71664c48386aa565fc6789a97e17e8f99626e22291885a1a17e8e9072821567491712f14e1365f89510b23c2f84094247c98a3220e21a6b93529e45c8f8b3415a511920e48c4a8993241f448d3138c35c2ad19142474718508ab1c69186b8c31f430c831252624d8528872aa2344a8b31365fc2c4a144c4dc829231c68f8858539862cc7187e23c4348299e2464648ea822563a48b90d2824742ad1911e2322f85586f21c44d4f1234ec0a28cada1565287d119284254474a123243468a0ad285097217a35c599051aa5f871992638898e320a42cdd)
(br 63
(k 8 18 0xb0a26444869411d24dc29444cbd2222e4868b7216285190ab1193a4a08d12aa47c959234a42868f90b22e46491a0a09f30c5299219641ca08d71d24342f5190a523a35d11123156829310bf3243a4888a199647cdd831a76246c592f22e26e16655a1618a649861e85ad2326e718828e937444454ce324a50cad92b1964a45090b11d5049b8559d22264750d1130c32fc648cb21a2dc858d746435c5243ea3a464a18a5136344ac94f1c68288290d375a5)
(k 8 21 0x1112fc8682fa162325084699e50433d0711e149474d50e921a5c87490d4c42ac1bc41a328b827c9198632c67a5223a26e47d3b1a2564a7a0a14a648829ba2d67188591128246432cc91ba23a8285996e1ae9189d92b2464985585fa4627c4ed2f22e11a858378bf32c649861867187a1ae2dcbe8d519633c42d0d13b2168e907282156749170559ae2fca191329e2851906590d35c5f8b31a253caca0a14a30cc911d18635ce30e32566eb4a2222cc9e94325642c48d252aa4a47194126e3a445c9ba1a17e25e6b9311a232c5c94f2861564192b16e29e648859428c85cd3b13748ca189313623aac94f1c6828868e937448c48ce324a2e4948a1216156a09371d22aa4dd0d0d70bd44c2fcc31063245090b46430c30c559ae2cc9a94f2b234471a0a1321f4dd6944f))))))))
(k 8 30 0xa7aaa42c48ce31a249495871a2e5049b8e9050a6e5550d0c327a504a192b2fe2fc3488723e27cb68b09ae32497889ab62269897720e4345b89590b2b6a78b946447447d3b0d748cac8cf20e2cc71a0a20a38cdd10b03da4a50cbe96111e55485a26246838d10de1aa4188d11d32c648889c61ae9b871a2e50474830d0b13744c9d8932d641c5b95528686894898a2642c9e9412560a54a5852ee2269188689790b2f49e9ae23a5ca322464744bc8fa762dc8b89eab2196a78bf1c6828828e3375b7092a26444b088f1aa55448ce315524a5f8cb2562169b917282222748598afa265550d04d8b314e8986597e53c8e8a1a1a21a6b88e9728c830d3b1ae26a6592316638d050e920a6eb0e2826d8e7))))))
(br 115
(k 1 0 0x0)
(br 81
(k 8 40 0x11144c9b81ec5b96129e4d49b97e4d8a72565249e89f21a42c438599d225427cad0bd18a1449594925227c7490d2344c88311d28444891a6216e6881268994f26a534408bd2fcd50d521a5885f8434b30fa2f45ba3a2b4378b126a4bc949171a23a4cf0bf0bf354cb1112323a4a505fa3a33ca78a51968289882c94a3a45f8892ac718db083a3a11d48d1922632c4c4a09aa50c7488ba4a434448b31052466d85598a5c8315071c6648a7892a2626e8e89b93b4a49790b089a326894913158458848c5393725e5dd195046a891a3e24647c50d1914a27d1103ba16262a19922168289299e2b633c4d9d261830cbf142474b689b1724dc8390527a4ac6590d0ad2ac48d2f1231774145690710628459a322325648ea6a314719ae1c63a4dd)
(br 69
(br 60
(br 109
(k 1 1 0x13b)
(br 27
(k 6 25 0x24a5fa2617e8893d25e35c568cf0cf4dc468d114a5042fd0725643433ca11963a42cc5f8c312f2242e5310f625429ca518535c8686ba0e32c50a3218648c48cab20e42d050cb32442cdd0c3107314e3)
(br 192
(k 8 24 0x42cd706f30c6590523e26c1f88f10b27c4145599e2169a85591a2765b88ca860de8988995b1662329597e0a52e45590b48c64821c6338c3a4dd1231725049b9071aa284234cf25617e9490d10d32c748618b317e4ac6895b16e1948385709b23c30cb921a32d19083a1648d0511f32413e319c61d26e8560b335c8b9132762c45e892a6e3547494d20e0fa6785099617a4946a97e1362e46ba1a0bf1833451120e4745e8d548c30c5b861a4642d051920fa234e30e9374610a08c30fa8e90d1072fc8891700ecb32ac288a713e26c30ca520e2fc6889515a2845c85c91232d190c310742d051290bf2ac9b8d520a2952319211a314e30e93744f)
(br 207
(k 8 22 0x618cf10b2ac494bf19224a889291365042ace916e166868858ab1c68288686b97e4145b9311922ac9a8c5554314568e92821a48d0b320e32c6287112a28482861972216a08b70ab4c430cd146442c2165e9ae2dc9d82cd1930c35c9f119222495550c333c4dc37a2619630cbf08591330c9893b156918c911320a48ce310c3a4dd10b1a2414628d71963a43a4cf1115342cc658c541c9288997a0e27182f5112fc2e4588a52b4354678b943435c5591d20a4688e99216642c889251c64c423cab2523a442d0d12344c1868897e166226529230a54c42888920e8c80e1d26e85f8d71865345293120a20a6793b16e18a2e4508ad20e4945f9961862ac8c91d48c414e311d3243a4dd10c61)
(br 222
(br 36
(k 6 15 0x2e42e4cb14a3248e9230ad42c62c8b88b9d242c4c8c52b232c6490530c718628888ad42c4652517e434658e335c2468c874a22284c892b286524234b11a24342fc8c8951429893d44c3a4dd)
(br 39
(k 6 20 0x598b923e23c538c5196324958a108941448cd111141c474cf1133a433c89a1a1412ac868b719e4ec828a11aa32447a161867189892b2264dc26d2517e2b4658e335c3a4dd)
(k 8 23 0x26c898c316217e5984d942142478ab0cb1d25285f8c320a2dcb90ab0ab30c83913172314659ae324324919c61d26e8828a5166444918ab0e942c444a190b1d23248298638c46442d1120e434719ae24635430d1110654c8f88f8bf28442c8f0e31864085f96216268a261d26e8563425c44353122e2fc5e9191192047492920a15a2fc6a93526238c7489920a8885b9722be414b10b112a2e4509a222e1028c8cf21ab084a898a323a54111d32426e618e9276294ac8c524a434858e311924a444718bf35c444838d71113a495917276414588c94742845f9190bf2ac4d88f44c070e93744748c8d716e4144bc5b8e92ac2fd2310538c6485f898a2215ca18cb1aa3a471986226434829361d26e85620e33c618e91194442f5611aa1d29485ba4a1aa464bf0bf434504508bf32c414e311d3243a4dd10c61)))
(br 36
(k 6 17 0x2224646592b20a434858889192163a482986262718418888ad42c928bf21a32c719ae1662ac538b915a264408c51623448f874942434294558b12344648f44c3a4dd)
(br 39
(k 6 16 0xa19863a46593520a226718718cb142324c510533c32cb711318624a9194120a3a4718cf45c26c194c50e22dc7188f17259889a1a0e94749d8c91aa23d0b13125644c9b92517e2b4658e335c3a4dd)
(br 48
(k 8 21 0x26c888b70b731474835d0b16e928888bd27aaa898a1a16e5f85b8c50f62844a8ad0a222483a3217e3548c8b720a38c470b916e2f45892315638c0bcbf2263188896d1364d49890d23a314419191c426c4752320a2948d11d3241868c8e91423249b887276414ac8619c64948690b11f23232c958e317e6b86a8e925e4445e91720a29c3552b16e2c464a3a17e4644d8990bf2ac5988f44c070e93744148590d22221a559292263a49286b91321a4dcbf0d70ad2e48f85f21a23c4f8bf4644648990d20a4d8c90c31ae718749ba1586b85b95633c928e910b2cc5f83b8bf0be3288991e17e6a85fa1a1722845690724a2fccb10538c474c90e937443)
(k 7 14 0x92856a224144acab2163a42250d0bf41c30c47887172434b30c31722ac4994335c2dcdd0cb1662fc649231ba3a4cf0c52462ace311110748c294a19964ec55859a1623e2229190b1d2414c31c6256494888cb1c66b8558cb1862226b891a161861f8e310b23d130e93742b)))))))))
(br 195
(br 48
(k 6 16 0x46891a262fc88846986246288284b147438c9b90b2ac4d48894a24647c5f8b7156a08869070bf44c718db16e50c8f91153c41c5f9ae14a2165b8bf46433c50d2b21648c6d8e341417e8c93b3243a4dd)
(br 39
(k 8 31 0x26e2ac8988897e2828b92b29a41c30c598b90b32f45b8cb1428c8838b721630d0511f32442cdd0dd11930c9591323e918444bf14145c9592f26e2228389ba161862e45985f97a2dc50a322164ac42cc3156828859922166e8374cf25644c6aa46de891855abe718538ad17a2c45b92f26e2aca688c94a17e59855a161ec838cf0bf19e5085c90b186828859922166e8598b725644c6aa462267186e1862045289911e2e4558c515a2dc9b9351364bc4650b20e32c678a11073544ed292561967488c8cb4344ad0510b324345230c538c3a4dd6042e4db)
(k 8 30 0x26c26d13286246528d111e1429e8a0b2e6249492b2e6554b692f0c34445b8899564d436c929553144acc91131928594f12b2166b86d898a264d43a50b2524bcb68bf1929b88e90b2be868618b70b72fc2fcbd24617e648a79962224390d1412e4838a11ae8c867883a561ae859231b62ac71a0a1d26e84791d1662162ccd719229c898888dd1565f8a193b2623246b8c520e44c568b332c232888a1a2632c858e90e94dc679050b935c464c930c35ce308d36c37)))
(br 0
(k 8 38 0x5984445b9862224d93d2922b4bf0951bc438a51722be2dd1d19e4bc9585988713e144528930de235070989a241d41059a268585e98a2265088394132c504db11d3244c48985338c38cab14135c41c355131ae36c568e323e4a4658c925e9b8504ab3a417e658b31622e46da1a04d4b32fc3a8574444087725645c4784e96e1ec5386f0ca42c44cc510e27c4492f12a12f30c5392b112558989d22b44c4a50c317e2dcd11422226485b9722262dc5692f166192959962824bca18a11966b85ca1a41d190d714332c534931864449191f0cb41c6d8e34143a4dd)
(br 27
(k 7 28 0x48c858e921a4145392b4746586911912f444d711153cc88829a20bf30d13141276b084449a8cf2fc749171aa524b092921a414711131d25882fd1326e1bc9d8cf25641c2752314a2b47492506197e328418ae23c18a899564346ba621a22cc3450521c33c5e8a52461947d15f1231865f9050b72ac629722264148691918a5088e8c508732cc91131054d4e30e937426cdb)
(br 12
(br 48
(k 7 21 0x2169b8cf09548c3151910b284378ad0fa216648618c92942f4bf0d541431531099192354928cb20e38c748a10fa3145e8c620a474b70d714221c8c8e20fa2f42690d26c21c82862986186558e316d29448d411921a47491a1d26e85e8c316e2ac4785f16620a508dd1d236cb9)
(k 8 21 0x988cb0b92845585b85f2cc2e4650873246d8e310b0ab30c598e32866b88c8c91f42e48293621a465131131862ac588558931622dcb915a2268697e0a52dc6285f17e2b43e8c90a11a21d4569721c65885c8d71c4830b120a2dc6789290d23255855a621aa32c8f88d1ae8985f0b923a9182ad192264346791724a44491865a0a438659920cb50cbf1c636c17e4e8b116e20a4f88294a1661684f97a0ca4983293223a35c8291a106294858cf20a0de6b8b310238cab08d156438570c51c6649860a2072509311b62dc6884194a4bc478c50a13247d11120e48c828d70bf2cc6d9361586b8cf13742c4789790b20a20d190cf48c48c828b90d5284628be186414710a72dc284828b747c17c9f10b21a32c898e920e48c44cb91b63785b90526c3a42c5232524147190d23430cc91131112324146598635c41467a564d4bf19c3a4dd))
(br 207
(k 8 21 0x30c5592323e22e7488ba6220a888c90d72565f874a7626e868919ba1660e226cbf13224c8b90b1ae375130c318a7184d88c94a29c5b8ad1666584dcab24a14a8c90516e19e61931141232a1841a76156898c9088a8644c838b32fc4bc869075543548890b20a2269d90719e3252313538c2b442c872461a45f89b1863a48d0e93746106136c2cc6286299622e6786597e1422fd130ab21c4688990b26c4c4b7105156618618ab4ec2e4859051569186299221a6e8889051ba48ce30b936c43)
(br 222
(br 110
(k 1 1 0xe9)
(br 39
(k 7 20 0x6792516e226558a087d1023544690719e748cb19236c30ce321a16e36c9b08ca166b8619170bd11a354538ad156898cb0fa43426d2b12b35cbf1072325c85c92b1b648c618e323a828438c522642c648b31b62b4928e32842cc7485e9052266b8629962b4414e317236d37)
(k 8 39 0x14a11a618b91d21865f82fd2b32c6d8e30bd15638c678bf35c2b282ada11e1563544d97e898569251d241c6590d1c636d370831132ac4d856a32294aa90d0ab2e4478559ae33c5088e894a264c45388f23e4bc4c50d1ae2168ca6e11720c67a9e22230ca087d2325f86189eab236c71995252475050c320a4656d18448c0ca8697e1b683889a9e1ae9786f1131442ac8710d4143a4a54ec3147186594a648688cb2762ac6d8e90e94c432cc915a38c30c1bcab44c504898fa17a2cc538ad2261f4478ca1112ac8992528632c719ae15a4ec658e921a44c988e31b65082868994f2da5ac9d97727a314468d12be5049a94d19247c4f8b710245cc319e4144793715a35c6a90d20e56c958cb2fc186898e920e32c508ad16e186598db26c1125f9051562cc508db2e42b0e917217226ccb10b2dc91913065156618c91b622671856885a224349290722638cd712312630c4f8ad10d2cc444ab2fc43)))
(br 39
(k 6 21 0x222678e90689868c85596e41c869050b329c2cd3708332c54c829422260ab48c8b89ea26354588c516e6190d19620a958898ab4eca78839725f88291124a41c1bcbd2262225f93135c4ec8f99221a6e8898dd26a718db)
(k 8 30 0x61a222ac4c89511e2845384b15a21ca793b1ae24a30d0b0cf3a48b8d518a2e42cc5f92341c35d0d12337430ce305fa5650c598cf20e23c719960ab19e858a118a534988b923e14a8b9231a232c2c50d11f25648c85a0a3244c45c8d72fc42c9d9231968386b9c61d26e8c21726d82fc6122217e8c8598c548c2ac8f1ba12550c8c8a711e21c508831c423c631112868fa260b32845b88c94a19682886919162354ac90516e4c46295638c6d8718ab44c2ac989131b69185299210b2ac828cb22e3a48988d19238cc309e94727635c8f98641448d4331653cbb8cf2b623c9b92b0fa2b4838d521a32cbf0af9864146a88b96e36cb90e937450c9b92b19e57ca0889a464146e8db26c2b1231d21869d8a51a24c44750722613644c8f0cb1d22ac5b9aa28644d0d10509a44c508ab15a4342fd071665c88c90722244c869ae17e648869ba2262349a9c636c43)))))))))
(br 189
(br 63
(br 109
(k 2 2 0xac93b)
(br 192
(k 8 30 0x618b317e284558c50ab3a49490d06197e29c6a8ad18a898919262627185299210b30c8989b1263444a8c915a35ccb119142444838bd19e2225f8659aa17e9485fa8245c32c8d1192ac22e198a1276354469d21ae8682acc338c30c658e341432c42cc33242b1051d24a4889592823144c8bd16244c918ad11d2dc284e30d50a141ca50ad222464929ae1624ac5e90515632c5b8d52fc32c6199230830c5f0d5224599722163a4dd02cc831c654ca694726e42c4c871a0e2352326a4f49792b23a32c4c4a111120e64871a2e19655888a823a40ea27c6292f22e1ec2886f17a618bf1852ac918a51354c48396714229e294c90c32166b88b9728c88591943423a53d1921a4ac8f8e3414414749ba0f84c489a463546592b25e42ca493726a474474a127a4a4a08619111662b49790725632d190cb18664865856a32468ab07d142324e30c73a4474889194342e4558c323e38d050e93743d)
(br 222
(br 30
(k 6 17 0x284465251922fc264928d113b30c9a90b25e88865853a3246864a82186315171562764d49e94f2b24dce30a51194a4e90b12224650d0b915630c71a0a25e3a4dd)
(br 15
(k 7 21 0x22e6492308990638d250a1aaa88892a521725584c5132fc42d411d21d214a5992318a494538cb10b2ac2951717a2225f90714214a6496710b35c45cb94642fc8ca1a0c14646892f27a4ec65865a0e4349591f28614271a0a20a434dd)
(br 195
(k 6 17 0x20e18689905162584688cb216444a08e921a0c530d191111964acbf0c33243a4dd05ba3a17e8885f8a114a8c88ca5626274888a4a1d2558ac9c617e30c558e341430cc90e937449)
(k 8 27 0x464444d71c648c8b8c517e1965c871a3e22e7489b8b924623d070cb20e4d84c52b216868af9372322f471a261c6434dd08124a4a45f9190c332445cab32222671889962344a085f88f8a1a2641d2319238c55a222324a4e910b16245c8ca1a2561966b93b23a8288290d3742b1192a64dc5692b1962222225e97e42c5585fa0e2845b8cf11f18a8b88e91a1622f4529072763546788d3a444caa9374342fc558c34144c4e30c33244dc30c44d2548c8c88e99220e4688595624ac88899c6344a085991f10e2648e89f14a42c6390719e2b45b8639ae3445588d1c64bd110a125274855913216868838ab18638d050ac20a959230a144c1f50b067a924f49a9ae23a61961046a462dc8e851156265111d21d2a08628b91428c8ac9c620a232508ab294474619923087190d37401))))
(k 7 20 0x3a4528598e933c558a71aa3145e89897e14a4685f8919662844d9ae17a5c85f96e216648869ba2568284d9050872cc988a097217e899251ae658859251361ec5c93b0cf2765f91718a2645b8d51964bc558859d23248298626e14a829232b2374e3))))
(br 110
(k 2 3 0x44c718e9)
(br 99
(br 100
(k 2 2 0x4ec12d07)
(br 51
(br 95
(k 2 2 0x2f448d05)
(br 192
(k 8 25 0x14720e2ac9d86592f4dc5652b1052e415691b5e27c6d8e32861564d88ca9e29e4ec83055a5e178afafe23a32c6da3e156414cf12344c4780225e444af891a0e25e868db1c650c30c8312b5cc2169d9775544651f2fe15647d6d2b2286a7891a262324785599e13623a618ab1c636d0507c434858db19638cc585f20e50c4193b0d728262cb989f1b6af89b0a12e41788ca3e232bf897ada256ac888a9e2468988c91e20e6785288695630c6d8e34143d)
(br 222
(k 7 26 0x14a2166b90d11d4dc8389f1c650c48d3b10614a3e86b94220e4d871859a6e2f88c97215623a5092b65423a9b93162c38d7f11947c4dd131715b444c5095f5644644d8c316e47d4f11923c41ccf0c315606f42ccb0d7344bf94f20e27c8f8e319e36d05)
(br 12
(k 8 31 0x35c6f09524c35ca70d650c838b31b638c1bcc30c55044744bcd70bc1ec7d11d10530c5f2fe14a4f84693623230c8311924620cb913744c38c598db47c4788e99e1961ec6d92f1c62ac599c715f5dc9888312f1f41797f0be23c8f89d99e2564c58b13b65430c9b0ab5b413641ab22468988ca9e2465c86589d98638c678db4142ac475191a24dc435050e965435d5511e2328986b931284414508ab0ca4d8558a9a0ab68509191f4414a50a12e58d07c34425e559ae232528830fa41c4d85f2fe27c8f8cf22623c504719192842ac50b161662ac4a8c51d229450b2a14ab688c8c353c5044698f11e53c898ab564464b910b1261825589d98633c8f8e31b682b4a1561c630c74a22284b691314a41c86861a321862ad4f0db2e432c558c323e38c6d8cf4143d)
(k 7 24 0x6b88ca5651ca189b3165548393727620c2f8c59232825cc6dabe2325c89193113b29442c59a3a156ca88eb1627c4d8c35bcbf88ca3e26a4756d13744c4648f0ab33c30c558e311e43489ab22762854f0d715614a658b920e27c8f8e319e36d05)))))
(br 21
(br 192
(k 7 24 0x4ec989071d24f495895a0a4dc9489ba1a45cbf96d1314644c51f10b20e2cc4accb23e33c74a3a0a14c4b912325e4ac9e9415644ac8c94353c8985091e17a354bf0b9a160de979072fe17ca192b23e33c8988f29e2329b8678db156504a11721aa5f89b8bf43435c5290723e33c718db4141f08f9ae26e5591d20e2945c888a8245ca79130d52fc4450d0bd464216658c323e33c6d8e34143d)
(br 222
(k 8 31 0xe32861948697f25641d312324dc378a1216232d48adaee156294618e947414a5586f1424388eb1611a30c55b2a2823e861972232b689ba2622242c8b98f2fe4bc8691356411a37a9e1424788c92b21a47c678db1c68282acd517a5f861898a3245cbf94325647c6796d11e53c4651326e1665f85f8fa10b2aca50bf2e444c959251564645f94219630c8f8e319e36d0507c1665592b08d1c62ad231232168c88c8fa232bf8559374bc38d1f111156ca86197222e4758b11720e2849794332e4a5592da26e8988c91e23236d4f16f27a564b694f27633c8ea0a20a2f4bf69436c4950b1252ac5049791f23a294b693529e4ed1111f44c445290c545c5c86a97e222868474bd464172658c323e36c718cf4143d)
(br 237
(k 8 22 0x88a6245c4394114a2628c91f0ab24630c5992f19e8e898b1614241c559291a23a595119262b686197226e8985097125eac82f8cf53c42c618db19638ca78cf4144785e8d52fc42caf9071b638cbf9432562468f88f19e53c9b9130db24a464a10c32e42f4bf13717e868658c323e38c678db4141f13110d4dc61897a3217cbf91f19e23c4949591928430cb908399eac91317353c32c6191f19e36c71a0a1961ae558b32fda50c314242c558b925e45c38d1f11e1bc23d130b12fc8685ea3219e36ca18b7232a78658c323e36c718cf4143d)
(k 8 23 0xbb9232762846897322620c2947d12355448c619172264645590d4c444433c8362c36c618ab1a23a5950ab142b688c8ab53c494748ab20e43489ab20ab35c618e341447435c61a0a15a8c88e942194988288b30de4383782f1f4bf88ca9e186418918619ae2f8619361428989189b22621d1f11e18667b2620a2846d9720ab3545e97e0e330c8996d20a4bc2464c8599868e87194a23250c4994120a6b8978a115643489ab22822848c8fa20a5c85e8ab2fc1f12f08ea166b8619062be2f84f936222528598ab6542dc7d1195b4bf841a3e33c8988f14126236c9591928438c838a125e50c89ab22325cd4f0a12e42948c87b20e47c718cf1b6828828bd2fda5))))
(br 15
(br 192
(k 7 18 0x9b0c34649d9410e307d42cd705593ebf88c91e2328f89d91d5b433d5922628644d4f1192e429432d1920e4ac5b8cf23e36c71a0a20e45c8f94f282216474618e341438d311232e433d4318a216434a12260a142c9594326244c4791f4643d1192563a4a79550d74dc4d94327641c868db1c609b465131411c636c559172325088595310748c958cf23e38c6da0a3c86b9111962ccbf)
(br 222
(k 8 26 0x35c618ab22e1442ad3b14f44c2cd3714a23a35c529421d21a455b2a14223559119222b688c8fa1625c8658c323e33c6d8e341438c444d71365fca185599e23c8f8aa94a1c69d96d226286a790d0a74dc3e8b913523236ca10d70d748c5c92b23e38c678db41461083892414354cb1665f8718d72b241c9596d2762324d94f2865fc465372261362388ca3e23c6786a8e21aa36c8c94223a57cb70629563a47191a1aa5f88ca1a2464acac94f23e36c718cf23a828f224641c8b97714223c8f9431195b4ac8e30afa469d88ca2623213661a9e4346d86199e24655832d0b15647c6d8e319e828828bd2fc3d)
(br 237
(k 8 26 0xc315645c378a08fa4dc38d3b23e21c5288f11d2325086b91d11aca898b16216b6897ab244c20d4f0c32e432c6191f19e36c71a0a12341c4752f2561566790d2864dc3e8959192844dc5f11120e50c8592b12b2ad9513b2e44757f11923c8f88c8ab62c46461ada24624646ab2232898718db156a786190b1962dc8f8e319e36d0518432c558b32fc1f430d1910e26c1f4d709b5fc5c88c91e47c47498b16186b691311353c354bf11943430caf88711e63cbf94f25e434858a111a505590c321632c8f8e319e36d051e444489889a321967490d1c636c1ed3b0cb1c636d051412ac2be9d92b09342ca197f1c644c4794f23e6b8658b32fc3d)
(k 8 32 0x23a444928832aa60c13e91b1e2dc9a9472824f4a186d90b33c9492b12345c4452f2fe24a444ab11e1368f96d10753c8990d0349068c865868a1638c6d8ab19e8286a8ab16627cbf0a509325e6b85598662cca9590ca232418678fa1864d8af8c323a2f855afe2324791f2da232898b9a9e2322c4b910721a464958db1c647cb68cf4144446a97e308918e91422cc9291112338c4d90d1b62ac232618e31b62ac6796d41427c3789b98653c6783783891a438418fa4bc2aca50832e43444723e23c465130db2624648294216624c619051c636c558c5144414618ad14e14e418b31723289220e44c8884da3236c494ab0c30cb464838cf23e38c868db2da828c21aa44cbf61c30c8c90511e2844156d05f4748b8828de21630c748e321c504508fa1ae5f8355230b1285131071125c8918ab2958d))))
(br 30
(k 8 24 0x2be42c9d97f1724ac9788ea6e45c8f88f0de5b448d1329e2225f90d05c9868c824ccb18647c718db19e82820cc315642c97867a6e44c4786f29e2225f8afa1a1868c8418ab0d730c4f91f19e38c6da0ac986186195629c929170fa2943286f1972564151d10547c30d4f0db2e442d1911e21636c8c9421428985c8cb1665fb4a2be42c559072762e4bf92b26e4bc48d1718b47c4786f2da53c8985997e17e8684bcc317e42c658a11068c8658c323e38c6d8cf415db12314142c2ac6186f25e8888f22e47cb694f2261aa5f90d07498627c5290b1428c8858ab18647c718db19e82b7a20e4dcaa97314e344a193d2525b49d93128245c38cc317253c8985997e17e8683a4c313e42c528a1464156858c323e33c6d8e341581)
(br 6
(k 1 0 0x0)
(br 95
(k 3 4 0x10526c658b3)
(br 48
(br 60
(k 7 21 0x123123474b390705f4aca1859a6e5fc4d89199e23aca885b160a142c418ab27a4a48691756438ca0a762328f88e93b5b48988c91e232a783d91921a27c8391f1c633c6da0a10d35c619190c52563a51d1071bc4dd3b1192e44651f1195b44ac97ab2222a788c90d20e47c678e31b68291311923d81)
(k 8 23 0x32c871232166b85f1112cc4948ba5647ca18889c636c2ac469861661bc830db05e4d88c91e1a22847499e1192847d13723250d4f0db20a464b904f95626c42c97a462466785f1192844648f0de23a4386191d6544658b1172829d8af9722328f8b88ab5642ad6d13753c36c5c90719638d0508e8ad48c5088ea822325288eaee23ac588eb2a1f448c4199711e4a49e9435645053b2da142a78ac96d29e33c9d91d415bd0a509335c2f8830fa232478b90e347c4d855b161566786d92321637895b2a256344948a527a50d590e32829d88eada142a78618e317a24c30c8d21a36c55a0a0cb4a23248d13))
(k 8 21 0xab1ae1a28c90b1422948686b91a2469b87190721a2353b0a5142c589d8c3156ca8464ab5b4465130a153c30c658db20e38d050ab1236b49490521a23c89ab21b632c618b31f420e8297215612c2f89b0c333c5c89b8de2ee4387190b4ec4c51f11f262c5891971156ac88cada44c478b9a9e1ae1ec8389f23e33c6d8e341438c6b90b0b74acbf94326e13e4d83e99e2229d88ca3e2ee4c58b12b20e42c5292921aac888ada1368989b86f53c2848f0bd17230c6791d415bd1e449)))))))))
(br 33
(br 60
(k 8 28 0xa5085956504d717245c98874a222825b86290b48c648bf0d738c09342cd70d74148b8d51d238cc30ab0ab48c9b1052625248c91117e868a991710e42c4d88d0c348c9da26182494494cb1625649e85ea564c4a19171923547187192f4445b8cf0c334448cb91172fc32c71a3e232748658b941c30c88936292464ad9431664444acbf4345242fcc326e5548591f09b48c9da26de8829411370d747442d4f2568c861a6a1aa4185699e2dc30c9b2860b117a558b748c414e30b320a3e89197e16e35c5f8c31665c8568b314e26447a2621a4644351d16e3a42dd252622b4719421c630cc960447cdb)
(br 210
(k 8 24 0x1728c8e928248c9e9611a250c9d95924a44430cbf11123a3a4688b326e98865a0e2322fd0d12b2d648c9b1b62b27185590d05e956858499861c4629071361f45080ce55a16284b317e50c47ce335c1726588e90b294618871a244445c859d219683859a1a27630c8893636c718a494123248c1bca51616a49889d9532843e8a091e24aac8bf17250c414e335c190a0a164ec628d120e2465c865a861867484ac9d9362e50d0b936c294e315316656c328c510523220c91a1641c8f92b0fa1665095917e50c414e335dbd0c32322f42fca127a38d13)
(k 8 23 0xe30ab45c8592b11e4bc1aea49314dc8389da1a5b438d130c34641c6658c332436c718c310d2ad4f0ab14e33c29cc31aa4448391f2862dc718db41433c9291120a35c48cab111534598c92fc20a444e30cb4648e850a164ac6786197e1c68386592b30a534ad8cf27611e9b93d2b24c48394312338c8f9ae25646455891a224d8659d208c986468bf14238d130d722244cac94d26220c588b727617e2e52314250c9b9071c69288593b2861969b9531664650d08d36c1f)))
(br 192
(br 100
(k 3 6 0x47461859a0e38c4a8c5)
(br 30
(k 7 21 0x14948c6a93d2aa4c4444d117232c838e91c626e9488fa8245c16691a2653c30c3551318a2e4a493d1964ac9b9352fc42c88a1a14e45c949132620ca16629c9d13627c5298615c5688b9722848f88f0c32fc86a3227623a9592305ca326189f08733c8391f1b638d05)
(br 60
(k 8 24 0x30c2c4d717a1f44d8891292b441cb912a186a19350bf31426c61a2615a1f426942142474a50b91ae42c5691116627c478bf4645644951120e3548f8cb22e4a4748e312344c4448997e20a2ac5fa1a1562944d82f98629c828b920e45c658930de50c8997f23e23c4f8bf4646d80e10e222234a79ae28442cab19623c4f91f16e1132ccbf1aa41c4a4cf0cf1667488ca1a0d142c444c323e828829c636c2b10b2224948391f19645c948559d238c35d131111363549b9412fc42c9ba1a04d9862f8ab22e0be3b90712663c1f86f28644cbf88394e1ae4787493e47c5fa3236c1f)
(k 7 27 0x42cab21a41c3e8d12262e430c830c31bc2cc871230bc1668ca9e1ae5088593718665891936232bf859a3e1aa478598a127c5b8e31b6162314ac94729e5249e9252c25545c93526e4ac6590721a2f430cd52fc35c508bf33c24c9189d98636c71a0a2b2314658d725e16635cac8b72aa48d0b2764ac44446a2617e48d3711928444cd520e2526788f9291427488ca1a38c32c35d0b11930c4351d20e47c71a0a36c1f))))
(br 12
(br 100
(k 3 5 0x83a3a38c4a8c5)
(br 30
(k 6 16 0x10b1a2156928e920e36c718b922e14289889861a7651c838c51725249e8cb2564dc9a97e17e2dd0d0d717e14e4689f2da2b4508bd4644349591911930c919111a25648f9071b638d05)
(br 210
(k 7 24 0xc31361868c8b922e4ac1566b97a15a2e4aa8892b650c988b30be44ccb0cb2848f89f0b3142749070e93544c48ca1a2dc44ce31b6262474cf0d711116e6185ba1a4649a97e23a4646885c8cf17e264a189b35c9189d98627c35d2f14347c889071b638d05)
(k 8 24 0x8330c30cab13629c5c91706b9565e85599647c4789f16e2262dc658b911326cbf1192842e4d520e222678658a13a42fc9ba1a0cf32c5f88c92648c8884451930c4654323e41d0510538c6d82166b95611135d2323e27c5b8344c329e2e49a93725632c5897e16e508859aa41c444cf11d1867489ba1a23e24c4d9731734ac918c341430ce30bd12f2ac5c9170d72c4464cb23e23c4f8b704d9665f861a6e2325085c9aa41c444cf0a113a7489ba1a2462829d95923a41c8f943414414e36f46d8748598d70c344c889314645286b962166509071aa1425b90d1c636c35c8e99e24a1a25b90d232314b69351725f8418ab24654c498db18638d056341f))))
(k 8 26 0x2226b8b717a47d2327a4dc8e8599424ac6a8cf1723142cd0714132c2ace922e0d74dca792b26250c53865a2e41c30d130ab2848f85e8b323c30cb91112fd1911926e868af90b06f2acb98bf2a648c2866b97730c4f85ba3e33c83a0a2764742cd073244146b9c636c44426261a321969594313e216494c791e2868f8889192fc8386199e22e41cac8a1129474e913123a8681dc45ca710e618b144c2fc61865a0a2f48389f25e2dc679231d250464a7636c27ce3105182504a98cf246474505112622e44dd0d23e15a23cad85f19e5649e93123e4accb2861668389b885a46898c510526c414e335dbd)))))))
(br 201
(br 195
(k 1 0 0x0)
(br 33
(br 109
(k 3 3 0x26a27641925)
(br 60
(k 7 21 0x166678cb2761412ac494cb1066b88ea6a2344453119237433c6a9291724948f931276375230ab2fc37447d05222465430b30bf32c6ba2623e21a8596e1251d25fc4da1626e898b72ce45c42d052a648c8f89f0d11d2468899aa33c2ccbf1926184dd5b2d6374e3)
(br 210
(br 207
(k 7 18 0x234464a09074dc9d90d17e2c295891883a6e23c6894f2864eca0ab22329e8888c31429289d9174d44dc30519246948504d723a4ec888b7246246618cf23e17283a0a0bf32c6b8b72329885288f9864c4888bf324414dd13719656ce3)
(k 8 23 0xa48509d24451d10b4348b8888a722e20d190d744c988b91aa234474c91ba1722fd0510b2dc2166b95926231435d3b11a2fc8f8d513d44ca98559d2324c312523241453d2b1d24c424ca4a1a2165989d9921aa8391f0d7172a185c91d2fc2fd1332c44c4dd0b1aa1869897126a4bc2ad112aa4f442d0d11345c55561131504474e91310e94748990d20e2fc8888346423a858712d62dc8f8b11a2444af9552624eca0913246948ac91125e4d49494f276475050c3324414dd6f456c5592338c48c524929074dc5c9532c255420e85a8223a9485c8ab3a4718948899968686199216e2fc858a121a41c898831928c8464cb14e27c5f8d122248c464c316e47c2e5071c68288290d37419))
(k 7 25 0x15632c649051ae2be9189199e1562946489b9252ccaa9612224346891920a4a48b9131ba858598d754c20c898bf23433c74a6a1aa414324cb19e495431432a644c9286ba469d8a08c92162c4568bf0c14644f8b325e494a99112463749313b0dd42cb70d71194148f9131232fc6a9531923a4c30ab2864d4e3))))
(br 109
(k 2 3 0x20a5c8b3)
(br 60
(k 8 29 0x42c9b855a4644c0be8c9d2222928c91ba414464828ab23e33c648bf24a6584092f1132fc379531d227c679862164dc9191302fa3274888a4a3246e90512b21a33c9a93123e3a4648bf24a6589b91920a48c8b92f2162dc7489f19e61b7a1ae1669b8bf10b48c868cb29e2462fd130b34c45c82e4cb45c648dd0ab0d142d051131662328b92f1924148589f19e61b0222244c2ac8989b4949b8ad1262cc508d520e33c958b7252434434cb1d214a35c4c46f25e47c918bf13150c5c92b16e53c83a321ae1ae858c323a8288f830cbf44c478a52b64bca993711135c4950b20e4ac6a8a119e2dc9490d10d32c7488990b0be1864d88f19645c4495b061a229896d1722dc9590d20e8c8658b719e23261a0ade88b8b32262ac628ad20e284958cf1aa2e45b92921a21a658529d211e26c4c4c31ae47c9189b97e196a18b916e4ac8690746442c6192b24682b02196648859ba278278b70fa35ce3)
(br 210
(k 8 32 0x13132253c689892b6554a994728614348d1119e24a858c92564bcb08889c6222a6891a522dc9e891a6a11d2fc71a2e22e22e98a822262ace909ba628688e90b1424c4918c911153c5c8bf13150c47450d1117a23c9e94f44d1909da3a0d124d2b21a4443d91f10b41c71a0a0c329e8992f25242c9b885a3a4d45b88e98a23a6593d0b747c95826cbf43448d0709b9aa4d4aa92519e50888a822462fd1712f0a52ace912511e0a531c478811bc5c85f1232dc8f8444c32fc23c7511d21644cbd0c71025085ea0e8c832d0b2464ecac9071611722852b41419c47ccb14a648528d738c190559c6434859ba14a41c5e9551aa13b28689a223442da8890b5c48f9892c228ea48899c632495888a5e196a6889a521c69e8b71234d44948896123e38d17059a62a089b8a13a42fc88a1a0ab262898a199656c9590d14142c474c529241c508859925b51910d2325b4a793b23a828828e9375bd)
(br 0
(br 63
(k 8 28 0x48d4311157c8390b196234688839422267193d26a19238d17111216a08c88a13a42fc5591143450c8b90b1924ac5b92311d2e48382ad132565e8619ae8c86191925653c558e341411130c409610e931c659562c4a094d0f64ac5b8cf2463146b8d120e0b742c9194223286826e61a2641c6592b1112cc9a97e21a1ae8590724644455a0a1ae48ce30e314a64b7a17e50c9d8cda46294678d726e23414a199d24ac48d0710732c30c8ca1624a48c8c94219e26d0d1c624632c558e341432c619131665c83e93b10b30c7194f10e64b0220a3a4dd)
(br 99
(k 8 24 0x48d1d24a33c499071c60fa4189b11930c20c9aa222164748d0ab50432c8c8ab57c30c91a2e16e5c8509194342f4bf0b911f30c32cab19e38d050d124641c53d191061566185586f12a47d1108c942aa84c91d2344456d1191a44a47d1195044746192345c284b910719e2e50d0bd2fc136919072b62fc4f4ab19e38d056f447429d0521a1568c853925284bf852a9e15632850a6205e4647d0c320c30c5f05286f2ac8290e26e48c988b12863147197f1660fc61a261c630d1f05f1864d88f068986678828a12e44148897e0c8858ab0ab21c5b8d519e26c6182ad2344448ca51232264688ca820a5465170ab43442c9188f98656c678e34142c45e8d52fc43448d0517e5cb0220e648dd)
(k 7 27 0x4451320e18a928a111d13e41d371374bc9e885a6a22694849a56156868889d245c2fc4092b2b62b41d49b14a2dc8588f12a0de4988e97a224838a146424c559232862fc48cc341430c5299220a6e8658c1a9e50cad9552a65049d91f25e534958464bf48c9b9070bf2344acb70bf156828598c316e8588290b2844747499e21623244cab1362fc468c515a41c479ae216414558b322246489a1a18a2fc438c3324414dd13c13c8b90514335ce3)))
(br 110
(k 2 2 0x868e9)
(br 51
(k 8 25 0x618af95524a8990d20e4dc6593d2924bc9a8ac91142c2fd611234a4a089b9d214e4445f88e96e2f519088a323a491a2e1722dc619111568282cd131232be5348e8c51aa32c5b9864ac9e92f26a24a4450b0bf58448d2928228274829ca515a2e4598a110623a5b8bd4642346192345c172a08c32222ad056f4172828c31562329894d1122cc2dc92919284445430b11568988299e22635c8586795691891861a2650c958889662e4bf604156529922264d4e3)
(k 8 20 0x8586ba0a186898e919621a46491942232598829c62621ec528749862dc4d8cf2ac44c30d1916e2c44650b1194445582ad1150430c91a2e43432c47cc315638d056f430c2dd0b0b732c718b3044a16294ab0835fc32d1f092a3a5082845f26c1bd130d520a1bc8f068986678658ab2b63a45992511d24a508cf21d811312462cc449722822468e8810e250c9a93d2c23a442c50a32494415110c34c41ec1ec6f19e558ca16614e5597e15644c2cc61a225249e92f26a2468b892a16156a0886a52262748598619062265e8b71428c8619432462c48891f2562ad0511d1d244441d411424949186a972142464d70b945c2ad0d11123e48c83917232434958cb2fc1968592b24644455a0ade88b90b0cb44c44cb31052ac464e914220a26d0d085a226b852941232948a08618e9464388559422c44c90547444ccd8ab25641c85a46c0882889a46718fe19630c859292462ac628989c621cc9)))))))))
(br 109
(k 1 1 0x105)
(br 60
(br 51
(k 7 26 0x14e4dc9a9592624a43e9411d244c628b91363545b91721a1565f8c91ba41444c988cf1ae2dc6499617e17e9195f1924149794d13e33c7489b30c504a193b0c345c8392b1962627485ea6e226868978d72c24dc688b12824ed0b19214332c48cc313e828dd0dc3545b8bf15648c9d8889ae16e344629291aa23c65a161569885299e3246e865a0a22253c3789b10e29c6590525e2644ecb713e33c6a8e919261b7a1ae30ce3)
(k 8 27 0x5997a2c4af9410a2564948930ab33c508d516e16e8b8afa1a2561568997e20e648869ba2168285588c9d24148f93515a2fc6a92516e324cb12316647c97917196246858528de216af89193b1ec48d4d12341448ccf192618528b714e30c6e9c61662164dc5093111e41c959ae3a46887d1363545c859a260d748c898b92fc648859ba216828ad94d20e172828bf22e33ca093126a324cb04d93a57ca089510b464194ab22e4bc6288110b534a984f9324146588c94a2765b882972354464e912333c649861862946b91338dbd11720e2868984fa162dc9e93526e2849492b21a32c444e90d716730c8591724a17a3e8d11072e45094f10b2dd1905c99630c8e90741432cc91ba27644c6b8dd38c37))
(br 210
(br 12
(k 8 28 0x86891a2217e8c95f18a4d45b8528b719e8b89d9923742fd050ab14a44c8c8c91d22dc658c5282204414d11ba85848d1925e47c2cd0b29a17e8b89891a24640885992216678d5172414528e930c2948988f16e374e311721a48c2fd111191aa898919923742dd050a520a48c5891119e32433cd11ba276a0a1623244c8b94f2be4149798620a374619c633856855a2250ca08d111e2dcad92923e4ac5c8559962cc44c831aa284838cf1133a4465171114344948897e2164ac8690719e8286b8a12267188e992374c7)
(k 8 24 0x11115f48c85885a922629592f2c2226948c50c3324444e316e4f448d3511318a8b8a193b252345410a13a44ad0d177352222b684d8be1f4c595b05f4c435ca120e23a64864a9e23a5c89196e8c8a78cb25650c9d8e312b564888a1936828718e937448c5f4afa4a2b285889923554b0889a524bc2f5371960cf4dca11922267193d1234d444c528c945c50d410a13a44dd0d16117e226529111354c450885992131445231232dc42d072da8c8a196d1c6186ac93b23a828828e9375bd1112262fc9593525e4348b8d516e0ab35c8c8b742c294c91ba2168288c89f09b2fc5b8d528247c8b88991a33c35d2f2be3a46490530c2c285917282156988bf2aa26e4651310b41ccb11314a444508dd38c37))
(br 0
(br 12
(k 8 28 0x226918cb1130d54ac6589b2fc354a113b32450d051051372ac89887276324a0a162822fc445591114c4658c912350c42c8110b33c528b91aa1567490530c44c989c620a3a4dd06ba1644c4d855a3247c5e92f16e204628cb11e2e4a085ca0e1866a867942186748ad92320e47d0514116244474a2e19e42c89a1a2165848c913322434689314dc4ec2fcc3324414dd0c338c671052564dc8c8a12b61425989b11950c465131c62621ae558e322e11a6191348c464328b31f441c2aca5096194a18c516e1ac4d88f0f62cc4711915b35c8693719e26c830a51425c89d8ab1965f88e992374c7)
(k 8 24 0x24644c29c988c324a5589ba5e4ac2ad9123e2228b8be92916e4d4b10835048389b93d2521ae9192b0ca5049d97e21644c3591f11326c958cb25e4dc838e95542fc65885986648988ab2264dca48c51963a48d1132162628c93d25e3a4a110b2564650d0ab14332c5c85398626d050a194a4d4899c620a3a4dd1131110d142cc493b22e44c6293548c2da8993624a958c91962829b8be9d2216584495112da53c42da916159c125311232262f9070c332448cb746441c859350fa4649e8e928444c8c91d2be8686b891a3e4348392b4142846293138c414869bade88c84c95645caf8b128222216289a461d25089d99228635d05141232166918b71051f41f4c942c44c44d0b13d4c4a193b10b5343d89194a2166795f1193a4444c920a618829ba26e30c828dd38c37))
(br 27
(k 7 22 0x1d24449192f142504948918ab33c438b90fa45c6a8b721a0b135c8b94f15a4343e8b72328585f99216e6e855a0a19241c8993521635c82885a8265850d1924651c6794d16e5045c93d0bf1568b89291f26432d2f2be1ae828859aa2166489e9d2618838889924145b8dd14244ce3)
(k 8 27 0x12331c678bf18a56c5b88884ca3a3148c8bd16e4344f8b911e2865f8a72cc2fd3b19221a6e86ba0a21619c86863a263a48b9051925046e8bf1722dcab0b717e24c898d51ba35c828fa156374a789f23e35c5b8cf2be5048293613510b31ca510b41c8f88915a2dc5985b8be216a08cf17e14aa188e9926585b8a18ce246928c527a3a48f9131921665f9861562848291711a20a528b71ba718559132864345f97317a5c45899123e2dc978e91862268889b8e91724bca98c3222af84c4a150442c8899245c7185990b2762ac898c51c6918989130bf2f432cc907d53c5088e96e2c26ba3227629c464c315638d0510521a6e8fe23a22650cbf13757c9a92f1d214aa088899245c4dce30d1113216294948b7444a48c51723245091d312216a09171312523145b9c64d52305f91d2626187b13623a5e96d25632444c95a9e284104a796e2c26ba3219e48c9d93720e4ac71a0a25238c828d1375bd)))))))))))),
(br 69
(br 135
(br 87
(k 8 34 0x266889253a49d9231924148e874972374528d11ce13261874a521d25386192616eb584097e186868a19aa16e47883a6e21a23cab1191ce958888c556c2cc6e8cf26c6b8829112b226c9b8cf12930c2853120e3a4628678c32d643483a3214226525098a866b8b90c319e2cd1d0d529e30c648c516e264a1846ab211a464948c929433d3717214a6b84c85c96e4da66658588d513b3a49193523237473a2624a33c568a796e54c6193b12550c828a194f444a68a19d23550b1c62b60c69889318638cdb)
(br 192
(k 7 23 0x14a16e618639d2276b084d902354479290e92e44ed0513b5ac55861a3212a868598b94ac6e88292356c4ec5590735c41c8c8b92563a42e5251321862e8679ae14a14a61a0a16e2951d1432b4cb1312764d4948c324637473a26106136918c32a64649a8ab36c7182cc67a4a464588c916e286628d10d74ec464c30c348ca68e91aa3750b)
(br 207
(k 8 25 0x1290899866589f15623c929051ce3a49a8899aa26a4c8dd15a14a588e31b62224948e8c929a3546e8e942c2cc2b50b20e38c748dd2f4186658a717e2ac9191317a232858dd1b638c474e923450c6a8bd14a2ac6d97218e2f46e8d119e294828a71622fc898e71c60e214a659864d84c49d88f1866589909b36c598e910e2ac6a8bf17a1864646d8ad17a3a4498ab14e1d259972132648618e92c43a461a16374b7149232504689311ce14d4c4db1313a4234718db41cc5)
(br 237
(k 7 33 0x10726e4bc8b87b25a33c2f8d127a58491874a524d426d1f17e1662fc55a221722fc8f9072d64ed4320a276524ac93d26e474c311d46448ca521a166958dd1ce24a20c9d9ae13648d5b0c90a12e42dca505f2cc6b8378d10a535cc309b2b4cb0839aa18e748dd2463149a9191ce89849433d1111e6b89798a24c9188c9865346a88e9d23750b1c62c24649a925222224a78cb12a2645e8ad15618c478e313126cdb)
(br 195
(k 7 19 0x30c284bf15a2c48e8dd1ce32435c528c622639ca71492163a46e97a38c6d818cd72ac1aa528ab21644c32ce92463747191a1aa2c4529722163a4528cb20a36c618e71c64d85c84d99642c678a52461726d88c8db216618ab1ba5b86d9311c648c599131a239cc5)
(br 210
(br 171
(k 6 31 0x889611363445ba1620ca994323e5345893122e4ec33ce91724146a90721a1721729891d1ae65855a463242dc4d97e39c48cdb0b71722649b8cb1aa618a18c31aa23c73a262166e8e3)
(br 231
(k 7 18 0x414678711663a43552910d30c2cc3891d1d288859a6a282494948a520a4747393518c718748469ae434ab16b2766d8529110cf41c748ad0e28c8348b314a234988b10b92b44ed2f13b56c4d5231073545584c9b61b6474bd1ba5b86189b11e2e4b59551ae44c738d13144bc8888f1623245b8e918a48c688c31aa3750b)
(br 186
(k 8 26 0x6188c97248c6e8bf13b4acad8d71ce29235cac9111a24c4508bf15a314cb13b4d42f4618e91ce898db1c624a444a68e91ba3550b0710c32fc6e8e91ce38c6d86199613241c658a715a23c5f9131c66b832cc30bd2ac988a116239c6d8e30bd44c30c8718c464b90b91ae30c5e9253144c48e84b10e48c558e91b6262618dd2dc464678b318644ca392324a39c6d8e326d7b08d18648c8394318a2568c8dd21a56c7385c93118635c8899618632c748e744c6d8e30b7166474738d51ba30d0b5bc30c5b8ad1aa26c8391126a172688bd2b21729288390e186558c50b93a495883a46186858e70c336c39d131c6142294558a71c623c5f8ad18a2e4d70e937533)
(br 21
(k 8 25 0x50c4c4c719e324828bf1864348c8a5256374738839ae246ad85c92b26235c6485b98629a6291d32c4748c9291ce8985f8d11ba2ad3509336c35ca19112a64a4a68e91aa3750b1c614e2645b89891e204495370c34344985ea564eca689b17223a898859aa3742cd070b713b41c4485c96650c33c61a6244c2e4d70b7314cb12517216e888c31aa44c91956172374e91c60de18c559b69988589b9862fc29cb715a2e442c73a4a374a69131aa2228388e8cf16e4648889918a30c328ad0b72cc30cc90b756c8999624a2dc2b51927648cab16b1866d8e307b0c741c5989b19633c6e9d2bd89492323a30c8688d2864142951116b10d50d7113b1d2658ab0b31566b86193120e2ac918c613730c9da6a196ad865a3214a35d2b0e91963146b8bd18639d1314322248c5b93b23a5346a8e91ba30d0b1b638d6f)
(k 8 25 0x23a44c6b8dd1ce2fc8388d2222226189290b25e41c5b95b18c284988e731444ccb13b18644d430c910639c508ad46435c5ca561ae30d051532622dc5f9230c63148994d1d230cab11325246495a1a38c2e4db08d0fa56c4492317a2cc5c8831192846490b19e35c6e849a0a39c5f83d8b31d248cab0d71964445b98638c2acdb0bd186414ad8db256374738e326d7b0b90cb35c438ad29248cac93b26226c738989b644c718464b717e2c44f8ab17a6185293521638cd50ad24a2c46893111a35471a223744745c9d21ae44c598e341d33)))))
(br 219
(k 7 20 0x6594a11a748d70c32ac2ac6a8712629589291d44c32c6bab617a35c89a0e3741aa61a462262326b8e71865983890514a5c8e31b617a196619131d238c284b31ce4d88e88fa761629892516639c648990b92b439c8f17a17274864a5620e6a8ab04d15a6d8dd2dc4746d8c308f2e44756b2aa35c898d11ce628264344ad11e6b94d1d2314918c31aa3750b)
(br 228
(k 8 21 0x2dc7492b20a49441489a866242fd411314442cd2326a2462dcab1b638c25e5b9311aa27c328ab17a26c889861c64349293b1ae2e4c511d2264c47391115a2e46da321ce15a6b8c314a3546ea16131434a08a0936314a19351c63a447473a4a23a35c988b922639d190a52621a28c93544430cdb0cf27639c618dd42d330c71563a48690719e2265f8858a5192598e71c636c142468bf232658558bf1c62cc8c9862222346e97a0a1474568e7226344c5172172156528c51322823499109623a589310ab2344c4c30c3324644ad1ba5b88c8d7105284568b10ad3744143a8b12e4711111b6434449052b6564958a51ba44c36d231ae17e48cb324a39c71936bd86e8bf113494869051ae32433cb318a2328e8e70b31d255874a222264c5350e92e2644a091154c31c55a461052dc888d5226618e308f12326cdb0e71ae444568a51aa3a46e8c342d6f)
(k 8 23 0xcb17e2e432cc324628659888a6a39c718528c32ac374c90a5156374839232263a48e8e71c63184d9b61965c46d8a9ab64bc5f4b31922ac6e96e1b64346493b1ce35cc50cf23a2dc628ad1422e4958c91ce36d190bd23a39c648c518648ca68e91aa3750b0cb1aa1326788997a39c4f8c308d1865886b95611a348619112c2374918b308e4148388f29a2646a94a18e2fc5888726a3246189f15639c631c636c1664785ea225346a8e91ba8586d9052e436c618651d22cc5387490e17e2989795a324558dd2dc4c49190715a1ae4788e96614e30c631ce44c6898a0bd4448c9252b6414959131ba1b6918d70a12cc738e326d7b)))))))))
(br 150
(br 87
(k 7 25 0x12520a2228591718a1074ec95933216868a498611a35d2912b50441ce91b638c4a46d8e347c314528d12e236c5c8a14642c4478c5292264658b32b241c5c8a11aa3a5130a9a2242c619351362cc9494123e36c71a46156056a2630cbf0b732ca694125633c749aa2849b91f1c62e46d82fcb14342349192b23e23d1718a465311530e2264a493725244435d1914242c838d50d72e448d0516232471a3a21a6e8e7)
(br 207
(k 7 19 0x11a2765b9231422ac8b913192374494444b32fc4ac4ed0b2263246aa1a2462cc6b9724144648f847a62474868951322625688896616e628529922fc898d732c17c5c8cf0ab48cdb1ce20e32c649c614a2e442cb31052dc4751113e1729186588c96e9486599e14a3d89795638c38cd50cf3a4c3)
(br 222
(k 7 20 0x678599ae2f45c9171ba3242ccbf0569ae94855a464144648e838a1a4c49b9860bd30c6e8a111e2648ca261361ae8591922692886861a266a8e7131186374e305e9362e4618cf36c1868c8a114e1865989896e16e5686d98a24a45c9d8d718644d7709494a28464ac216e30c6b9132622b46da3e161444868db20e44c719366583d8899192cc8388399e374e9)
(k 8 37 0x8988ea3239c6d86916230c3a88910210e6a85593219e3545894a11a5e8719921922c4558d11c64d46e8e90c332c2fc64a3239c6d8c61863546e9722224146d90724638c2e4bd17e17e5984392344c6e8e726c14a558b111330c6a8c91ba39d0b123107474748bf24a4347398a232474748a791e494829072c22b4988e7156262294838b32e4494d51ba5b86b935196504a689f19e51ca794320e23c978e31924f4238e720a3749b846a3e4ac748a186a8c344d0d1b61ae928498cb2e42226b8b92cc3a483a3a20e3a49288f1422fc30ccb1252e4568619662626d8e726c2fc7493d24a374738b91c68b85088994a3245c8ad1b639d1912b1d24148392f0f62ac39c8c8cf1566d8dd1665b89588c9d236c9192521a39cc510521a5643151d232494479131aa2b46e8e742ddb))))
(br 153
(br 115
(k 1 0 0x0)
(br 60
(br 162
(k 7 22 0x32c718db15a314598a11563249592923a3a44752511d43433c61a1644c2acd709b282434bf10506f2944a90b18a17c4789f1ae2fc678a11b68c8749ba14a20a888db1564946491d1d2172868868e920a8588ea261566b888888a46434bf0468ad2944f8b920e42c6b9130b72ac8e9251b63a5190e9375cf)
(k 8 20 0x16e196828b31d242c8685c97e232898e30cb2264c53713136c474c9065a3238c9d8cf1d25dc8995930c2268c8ab35c3a4dd0cb0ab33caa865a0a4dc4f83d9b61b691867a161aa5f84da262267188e9922220de5b88c97e4bc4f8cf2b23a4c30b908f2ac5f9ae1d26eb621121aa618b323a3a42e5190cb44c4bc898cf246838619192265282ad111b62848995526e988918ab25e718568979562fc5c93135c3a4dd64c2c25c8d51a242c748bf20e44c32d251131863248e8e94442e48ea1a22671823cab17e6b8749ba2466daae1294146d8a11c62ac7495526e494444bf0d5276868c90a511a8c8929111aa3a51d0d5232898748c518644c64a161562b4538b917a2fcd70e9375bd))
(br 45
(k 7 22 0x6489ba1a38c888e91a2166314bf10b21a92886aaa26e355130e341c6b4858859a25ac444a52522e48b91d48c26e658a713648c888ad08eae65b8b31560ab3250d0c519e3250b0ab2fc156859ae18a32c7498614a42c950cb44c5c8db464222534cb29214a2844799e2c45e8bf2b61865c8932462ac718d50c34ecac8919b616b32c5295941c2dd0b4143a4dd)
(br 0
(br 162
(k 6 16 0x11120e38c8b91d11d504648cb1d223a868d70d71864349b97e23a3551308e9722b4528db1922851911129a2fc29519246224558e311936c2accf0b71368390b4143a4dd)
(k 8 23 0x17223a4388994a2265f89b0d114a82843a8210532c5fa7623a4149da461562cc898e312c194508bf11e44c5f0752264d4408d51321748e8ab20c48c2ad1d25e2944750523448c9891725e4449d8bf28229482ab211a46498913216aa89193123a2946910d3242c46493721a2ac6288d12a32c6a8991192945e9590c538c445131d26188c8a117e6b8749ba0bd474284568bd12a4d87d096464349410a22325282fccb41436c5593117e44c599722322dc6293513248c2e91d1564189191d11d4142f4bf25e2ac5291a11a4c48990b554474c909196e2c4324b30b72fc2647b1aa2225588c94a1a2ac8e311144c749862322845f9ae1d26eb7a16e13b32d0526e48c4f83d92336c2e4bf13742c4445ea2618a718629922324742ccb72224a4559371aa38c4f5592263a4c31191422fcd70e93759f))
(br 87
(k 8 26 0xcb47c32d190d536c4153725648c5990b0c631474865a1a2627185b8e9276558b993723c32c8b91117a2c4918e31aa3a51d0b31b62acb910518642cd111921a4ec8f9235542fc559ae22246485a261d26e85591926e23a858e30ab35c48d072aa1b62dc444ab1aa2354f1114349d82cd0d18a6488c90b44c4d44c5112824644d97e19e294838e323a828749ba22635c2f8db19641c918b32e41915f232554829231173145690b0a134432c8310521a4ec6492333c415071d219211cb30c338c48c8297226e898888cb16626c478c92fc38cdd0bf35c20c4790b1322dc464d71d2558861aa2643d88f18a3a4568db1721c6598568d50c320ccb1372161028c8ca11a44c479352323144d97e2222326599215a3544c90748c3a4dd12b24632c838ab2dc4f)
(br 207
(k 8 25 0x1862fc4c90d17a4c4598418a231456883aaa172438ab1072628c86594a14a5b4949590bf4c48d0569566b84685ca46464651190e92e486942232564c911916e2be6592b24a1869b8d51193a51d111232898749ba1172225f89b94a564a0886a761c6564c90d519638d050c348c444658c524a35474a3a2824dc9e9492c236c4f95513617a6b90717e4156d06ba224348b8e31b69888c88920e48c6d85294235c599721d26e83216e2347187d0cb4c4344a10711422ccb914f2fc2dc48cbf26c29c2e4bf0962acaa91919417c4d90621a38cc908d192186918a51569d88891944c38cdd086986474354a51ba3a4cf0a11ba5049b8cb35c43)
(k 7 22 0x83464435050a52ac5995520e1969d8529921365f859a462466d8529c61d28586a91944c2049491912a33c448bd25e4dc6588894a4344c8d51c61aa898718c5232558e930c33c2b4bf0ad4dc659ae1d26e8a08529560b732d0520e1969d9231191d2858d11b638c22e8e91121a36d311232fc4748b91944c2ac528e332423e468b312a2f46588894a2646a8e32161aa32d0d11144c38c629192ac749861252ac538b917a2fcd70e937419)))))))
(br 171
(br 115
(k 1 0 0x0)
(br 60
(k 7 26 0x568c526a50471856a2e534678b71964acbf21a2949b8db1921d23251d0ab2c24443a54142c254568559ae222688b919e8c85b8db19e4d85ea0e1c644c749172aa2fc8c90d16236ca111913b2dc858ab11f38c888db41433c588c922e414948811aa17c688bf2761aa5c867a162ac2c45ea2638c2c4648c512a2f44c8d511138cc348c3a4dd)
(br 195
(k 7 29 0x5089310e45c6194744c678cb1364746295b2e64d44750b1b62dc978658a11b62dd411924ac15a345112524d485855a4a1b65086d9361a2528b911347464a4625238cad9472864dc8f89b16e3249a92b25e22285aaa142748898a199645c598b91ae2265f9111b68686791120e294294c31d2226538ad0c919e294b717235d190a1a3e35c8385290725e8c8ab12f4348e8a1a5618635d0b4143a4dd)
(k 8 30 0x32c688ab26a4a42acd70a144c8b8db11738c36c8ea3e226c885591321636c538d71c68883544eca3abe898d72e658450d1f29e4d46293d16e524a088f1964ac9b888a0e5f88899218609b2da5e4cc9892c22953b29e50d1326e42c958cb18a5249e8a10fa1aa41ce31922e5550cf2627488891d1375c4445312c236d0d0c921a3144a8830a52e4568569428c89595922e4745053b29a106858d5057a16838db11d48c35d111231ae558e34143a4dd06b8e914a444719561c64789d93e15a3d85f125232448a099e47c3a46a8db2844455529a0529422e4aa91131c658d718a38c6d8bd28283856850a1623430cdb0a14ec5586a8ab2be2cd130c338d231371aa15667a1a21a32c529921aa3445c90d11124656c558b315530c9e8a10d54348c94918a8989191941c9b93512535c648659c65f89185e9c641c47d4f27635c175190d74344ed1d0bf28635d2b0d742d050e937401))))
(br 195
(k 8 29 0x56c718c92262268e91117e23a8b8e90afa264dc86a624d495885911192a08aa9112829489b90b28236c5e8b7222838598ab136314508b70ab42c6888399e5046493548c2e46489296e2b46d93711e32c445130b74ac33ce94644dc2651f25e2dc32d0714323c48cd511d38c50d2b216828749ba2462625542fd292925844da26314554e31424dc9e88ba5e2228f92b12318a8e8db12b20e8586d8919c647495a822229a8889923a44dc679492aa4c50d0b716636c5393717e284478cb25644c74a3223e0a63d865a6e4646a9071262ac47cdb11d38c24d2b12b42d050e93740d08d23a18a918b71964a47186a91728e5dcad94d18a2dcb992b26e33c7197e11149471aaa3a433d0d10d23a30cc90528a717e1c48d27a194868d119223a5088915a36c5ca321422bc50cb929a36c4d89799e1962992315622e71857a16828749ba248e7)
(br 60
(br 231
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0xe9)
(br 183
(k 6 15 0x22e7191115636c8589b8659c6898559ae1622f4718c51922b4958b91ae5f89892523a948e90b11928685b85c9b62ac7193521682848ca517e4c4688b922636d19)
(k 8 23 0x1962ac9289a89b9c65f9291b63242cd2b0d10a14942cd1d18a4c4569171112949e9410c34a45c93548c7488e8b91928685b88f9b62ac918e323a4d485a0a15a50c9294120e36c74a321c641c8e92517236c41d0b071a4689845d11226314648cf2fc24a9b9ae13b57c859354a44dce910b1928686d8e311a5049b08b9c6534868ab1b64d485a0a0cb294558e90b72b430cd70ad2fc6785294236d196ac38c648ab1b642c42c618cb44c44c4d8c32fc17e8891d19242d2909497e6b8e90db1928685388e9c62ac9590b1b68285b8c515a2e4559171174c45f8cf0a52846da32cf82f5131364dc6792f1962dc9d92b15530c558c928236c22683a162826b89892517238ca08c9216948858db192868e90a50b930c6d8e946432c41ce3156354958b71b61968f90b4157b))))
(k 8 24 0x5049b8c914a1b65089b16d21656c8f850abe89871a0e1962dc8595b19e284449071b68c8a18a698633c9492b21a474588ab21638d0505b97e0de7185f9364744c8c50b742c9a8cf0a546456a461d26e848cbf2be50448d1d14d20c2e5070ab21c5285f9421d29a8719134dc45cc90c94344dc949ae1b64d8658c31b6828a090519230d0b0c314a42c5b90720a56c918bf1b633c50a321d26eb56186222a08e926e36c71871a0e17e45d130e326c284528ad1562e46da321aa1865b8b117a2ac858e341438c444c316e47c9789f20a2ac679190c542c56a461d26eaf623a216889371b632c6493d24a26c89830d1313638c6b97e2164948ea5229a7485fa1a2461726d8ab1c64d485a0a19e32c6893113e2fc5c9131b68c8749bab78e7))
(br 115
(k 1 0 0x0)
(br 45
(br 110
(k 1 1 0xe9)
(br 36
(k 8 21 0x928919c6474a08a115a36c658145111c65f8889923a436c23cc94342cc88883a4628455913216494568db1d28c8659772224d4af9a11264eca692315636c45ce32168282f54326e4746a86aa463a447ca6a0a162414e31193243250d12320a2fc679372823a53b19b17e48c598c94ac25ea19132846d86285e9ae858859232325688c8e318a36c858b725e3a4ab6ac24a899112165046d8cb23e45c444aa9372565f87191726a42c469414a4444c91d2192868468529922ac748b708d142228b92922b46da3217e3445c8cb1b622e719412da19e9590b4159f0ab10638c508c92162b4868989432564dcbf1d213617eaf91d24692850ccb0a53246d92515a2ac74a321324ec50ccb1b622e7190b4157b)
(br 231
(k 8 17 0x85864a1a36c749111112fc2fcafa2621683844d110e357c8b90b26a9188990b08332c3254314141c6d8e946448c48d4315638c6a85ba0e53445cdb21682862d1110d45c9b8db0c942c2cd130e31b62dd071110e341c44d0b1a233c8b8c926a91886864a8632c5c91320e36c74a321862dc6a8e31964ac38d0712b33c4dcdb21682b560b14447193723a41c858c928222e6d8588e317a33c5b8c32522ac6493548c7486d88599286841861a26192a1867a0e4946d8e946435c918d517238c8388f19622e6d88ca5642d0567c4c47190d22e5546d8a0a5650c74885911494324a0a521b6195070e316618a8588e98632455a4626e44ca19251b641c74a322b648c718cb19e2dc6d91f0832469590b4157b)
(k 8 20 0xcb21a4dc6d8e922222e5f88895f44c42d070e320e16e858d119e4d48b8c948c47450d1124a2cc918b908744ca0865a0e36c74a32186464444cb21a33c6a9070cf36c474e32168286495516e42c42d411d22cc8888897e17e36c7191141c3a488a262262be8390b16e3446793522e3252309515a2866192b1962e430d131b63a5190c314d50c918ab0cb38c6a85ba0e4d46d90b415ab091a0e36c858d71a24f4285250a11c630c55a262aa38c508c928230cbf113192505291d22aa2ac57cc943441c254c311132c6b8ab0c344c5c91d24a36c74a322223545f9071b623a718bd1ae4346788ca5642d0567c1928891d29a43444d3728236c9790b0bd2b42fcb72863a444c2fd5f216928978db216838445072265048b8c914338c55a46222324569251b641c74a321321c6658d520e2dc6d91f19e2869590b4157b))))
(br 183
(k 7 18 0xcb1074742ad1119236c41d0b11d24a2cc478d12c2524988c344c44c63cc31664dc9a8e31922e4bf11124a345291d222233c5fa1a2222aca09ae1ae2e4448a51423246da322522528891720e4ac5c92312338c8e8ab2321726d90b4143a4dd)
(br 189
(k 6 19 0x2dc33d0b0cb38c8c8db11930ca08bd0e326e4647495622236c67a1a19e2be658e314a64857d1123e4348394118a2849b93522e2e48c8c91ae1967197e25e444838d516e36c5dd1f0a51729590b4143a4dd)
(br 207
(k 8 23 0x888e312341c6d883a16186898498b318638cbf1111962e49e9492563248591d4a4748618629922fd0d15f1426b852895112222568c91428c891888a8638c2dcdb0e34d46b8a1a5642d050a11964c49a8d51b642c3250d11d2ac48c8ea5e21a56871a5217235c4d8db1c621d250993a40fa898c30de4a4978b726a42c8e86894a21c6b919192888528689074ec6d8bd0d52e48e85fa4623a71852a168281a1d26e82cd1116e32c958b923a246678ab18636c48d0b12350422291a3e45c444c91d23222fd0d10d23a2fc34511192285190a51b648c558e30e341c9a8d50db2dc85a0a1d26e8ce2321345896b17a1624689ba1a32445ca51a255441cbf25220e718918b321a2ac5091944c7482c4bf232325110cb1721945092b1622f4558d721638d050e937449)
(k 8 23 0x4c48985c97e30c38cc90e32947485f8c541c5548991d1d249483a2226e494568bd14a534989412224d8445432be42cbc94914231421c98a4a24a8e852956324a093d0a54a45c93548c2fc6789b956504d70a50a5284449352223a435cad12a8c8388499961865b8ab1c633c2dd071aa36c136658a11aa23e6d9232e44645ba5642d050e93744c444d112321423248e8fa35c44c618b11c65f8445132ac2fc658e34a444d3b1434ac2ace90bf1ae465250a117e2acb911311930c5c8b34346d86b86ba4a4449491321a20e748c942c2fc8f9130cf4dc6d8e32824d8528cb0f64dc478991362ac718d520e26e6d849a5642d050e9375ab))))))))))))
(br 96
(br 153
(br 60
(br 27
(k 7 26 0xc544c679172821c6528cb1723a433d0d12336c38cc31231b61726191d4144349292320e2544f8d115a4ec3e8a520a8589190b17e6b80f4a526a53c4784d1421944682e95623a234b719e434748c505299e5687d10523a23a5b8a542c5f89590b35c174b31b68c88699220a6e8e7)
(br 99
(k 6 20 0xd14646d92511932c508ab18a2cc284e31d21724750d0e314a8388e8a542c0fc6a85699e898888a135c38cc90c92fc6e8e7)
(br 51
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0xbf)
(br 100
(k 1 1 0xa5)
(br 162
(k 6 16 0x2cc6592323a38c7488ca4a1aa5f8898cb47c628b71131c62e5171554346d88691919e196618e916e8585c8cf23a2dc464db2162f505)
(k 8 23 0x11d12542c838a5125262345111075b442d4f2261365f95509f1aa42c6da1a0a54ec8e8c341442c6b9131861944790d17216e828db4644948c9172762166b9312222342e48f1aa38c4945694220a30c5c9192ac5f8858db1ae868718c319e156888d123e8986b8cf23e2c46a8bd2823a4918e320a8eb7a1863a4889251423547195522624a46498a6e1665f858a1a36c4648591323a30c259561aa2045594a1b611a6191d17a8288c94f2623a49b88f16636c48cab1aa38c8395517e11a2fd130871721565284d0fa5085f8e34ec1aa5fa1a14a53c8e8c34143d06d972344628e91aa434838cb12338c38d2f11e33c5f86a8c319e8985e8c319e6b82f4619ae53c6a8ab20a26c9d91342c2dc6a8571565288617230c2e50526e4744347191d234a184da9e3144355517e18638cd713727630d0b10729433c9ba260c316e46875102186528b91c14145f84d9ae36d1907d9f)))))
(k 8 23 0x42c8e8e32462e4619311b63a4475410e945c5f842d45252224bc8cb2da23c6d8ab07d5046a8e321a888658db0d130c5291d4143143a4ab25225450c4d17e4f45684d91e11e3e8408ca1ae86889865352524c893113e35c5f9612825c8b31b68c88699239c44cdd10522e34426c71a46474748b326e1c68389893b43441d5514a1aa38d130b71622e4bf086a26444918a520a85826cb518a284619ae28a18621c509234142dcab1a23a462855a1a1f4838b30cf14a32d0b0c308124cd706199e24d130d72fc6da32292648829ba39c43))))
(br 90
(k 8 34 0x25e0ee6588f0f62f49288d25633c9d8a120e4d4688ad16e314748dd0cb29c19e659ae27c2c4bf0c3192598e70c322e918629c636c21c3789b27641c6289f16e3445289315a3a46e8e742c4dc4d95920e47c9193d0d74946d9351d245ca084da2241438c6ba3a1365f84d8c34c427c6d98a1b630cb710b1a25289b94114a38c82a86112434c911f18a36c5f87111e5c8869ba18a14226ccb19e21c539130fa25e23c4f96635c5f8db464738861321f49789f28229444cb918a4ac8f8b712a284538ad1a2554588bd1aa252748dd24641c5f8658ab15a2dc68a2211d32cb897d1aa4a4c293b1194dcac88fa564348389517e828899c636c3445089515a2fccf10b222132598bd2c241c658bf24a17e679ae39c670c308692a2041d48f1322842349494a23e9b823956584cb0b318c4983926a3144149b1622f46a9231192dc324a7172374748598cb11e19e419ae1aa5f8e71c636caf)
(br 115
(k 1 0 0x0)
(br 45
(k 8 26 0x19e1568894314e4ac5291d11d32c42cd71c650442d1717241c4f4c9055a3a7485997e26e21694a1a21aaa8a18bea224dc5e91d44c32c4a91d0ab29424c8d10e5044f826cab13e20cc32864d4918859d22268388596e29c2dc2dd1731430cb30af11a2949189f1262dc8399216e5f8528cb35c5c8db46428a8c86d91a5044651d0721c4948630a51b65c861ab24d436cb727648c234d10a2a325050b12f08d4346a95933c465070ab2fc5ea0a10b434dd)
(br 15
(br 87
(k 8 30 0x9891a2045e8b126a2946a8e321a0b4348b914214242d372b22fc19e658c316e48c534db17a8285f8509966485f8a799630c6d8c51c648c8bafa21a414a49235543a4618cb252a08888919b638c6290b21a4a47492517e9d85590528636c9a8b1172354498b71863443e9231353145384695a2f4598e31d20cb4644f50522e1565c8829b64949b9070fa48c2acc514e14a568bd1193a4598e367c14a1f4509294648888591a4f46d8e31d2534aa90d0cb0cb2ac618db4143a4bd08d2b59908d162354bf0cb13b4448293516e5645e992a284691918a2dc598b91413a43a9051aa2f4529231c68e8929312860ec3592b19647c8691d17e13e8c9ae23233c948bf23a2cc8f9171624ec6a8bd44c434dd)
(br 99
(k 7 28 0x8d30c47d1d09f2ac27c3f0ad53c5052f11e246378568be41c3a46907d144186468ada4652855ab21564353b1194dc38cc90ab10b1862dca78db465731190e3234650749411922951d1c636ca11075544448c9ae23211e67a2611930cb90c92fc11a6591f0a730c558db414434dd)
(k 8 25 0xc308f19e4ac2391729a20c388c932c5b88696631474865a0e18a57c749491a228a6195927648c82a16172464db11d1927185684d9962c46488f14e3a4598db18a38d3708f16e1965585b96638c26d230773242dc658d11d238cc31071664f8618b936c12a4d8659563a4438c333c430ab04d956324348d520e45c2f86e2ccbf08c88d20e4ec6a91723a2accf14a2e4618bd1c68986584692323e4d8469862fc438b31c62f4d70db2164747483e9c62849b90704695645c8f89f1663445b8e90cb31432cb920e36d191112fcaa888865a3215661a260fa474c909b1962ac678bf0a735c988c51b68684a8db1562644689f1422325b90b26a16e6895920e33c5f8bd162828ce10b434dd)))
(br 110
(k 2 2 0x948e9)
(br 87
(k 7 28 0x1191d2204538d12c211d3a485906194b6874956186918b311e2e4ac8d50c54dc71865a0e06f4444445590647483a9e55411a8c8ab1b6868629072aa29c748d125243485a7616d4344651d20e64891907093464d71190c52d68e91126a194aa91f2762c45ea262322266a97e14a2e4949232e2444cd8d50cb45c4995907536c538b71a22fd05)
(br 99
(k 6 19 0x8d464504ab17d53c8397327614a46491a0a232aa8510ca1f46484692320a2cc719411563a4c310d0e921a38c52a3a41ca11112326b8bf11d21619e8ca26142186828db0ca2fcb9)
(br 51
(br 27
(k 6 21 0x15a8c8c523442d3724619e6b8651aa38c5c87494223283871a7619620c588bd2762e46a8e3156a79550c34341865c8db1a28289d846a3a6486597e15646513)
(br 207
(k 6 17 0x3550b11d1868c8ab0d74c48388e94a1b64d871a761074654f0e31a2465112aa23a868538239662aca49591c66485c97e19e2ac8ca2609b32c678bf15636d05)
(k 8 30 0xab14a504ac89b16e1d261850a621969d95510748c30cb3065a3a648989b638c5f883859a32284d709894248c8b8c305b93635d190e353c434c913b4142348291723e2b4839231aa2dc558a12945f823d051b641c6b8b317e354b96ac42c5591944c15a8c88ca3a1869b85ca0a56442d23192156598989b638c2e44c49b1942e4a117e19e465130a117e2e45e90d0a1464d766433c528c326a50c9e9552c25244f8a715a47c9d95916e3146888c9d248c838918cb4c4464db1c62fc4dc5f84da326b8678ab23289b2624635c36c6f2321ae6788f8cf12c624c311917c4f855a5e55457d3b15f56438d4f06f14e2dc68a0a2762528e9921ae5f89b8bf44d7b0cf26e41cb689b0b94149884690530c30d5510d4ec41d230c32cc564db1c62624ec4f4b90fa23c508cf19426cbf0b111942c5f8a135c41c38cc332447c8c8cf44dbd)))
(k 7 26 0x2464dc6495520e27c529190c353c30c9b0be23e8287191e4c429429cc32864c45c9962d66d89891d1862ac4399e1725f84649b10e29c598bd14a38c61a260a14749d95f10618c6a8bd16227cac90718a29c5b8e90ab2e4918b31051726d8e309a8ca2c46a85d14a324558bd11a3a4719861724ecbf0cb0b326c558b917a38c61a261b85f8c314e2cc4c8a513728448cb11c62f4d7))))))))))
(br 159
(br 177
(br 45
(k 6 24 0x1410d748c5e8d523a26e868c91424945691718a4ac6e8e91ce2fc48cb3196196838559172464dc748dd2328988e88316e4d4a190520e4ecaf8d11d22b4899231ba39d0b11322e718db)
(br 99
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 2 3 0x474598a5)
(br 95
(k 1 1 0x105)
(br 30
(k 8 19 0x9b8ab2322166188f87748c48d7311955445d4f11935c47d3b10b1ae828869192161a2829731ae38c6d89ba2615636c8591348dab055a163a4658d71b638c4dd1310b1662ac89a46c08888db2329885592313744c8c8919864ec30d0511920a6b88e94123230c9791f0cb23c5049f0be2326b88b8de4ec30d050c320a20c6d972c98888db2329885c9230b9414414d70a11c442d13137314a18858d72268c86d93753c4446d9194c58101c4741f5371862268c8a51171425c891a7623aa789da0a142414d710b2460fa898b910b1b68c891a7617282882a9e142414d76044446d9194c437)
(k 7 21 0x50c6d9312764ac8994126e38c5e8e911935c42c8ca0e43436c6ba0a1863a46b8cb1b638c4dd1311721644c6da4610b30c928db142554b694126e3545e8e31d22328390d0db15682b5618642c558e924a32c6d8e313744c4ec858ab1b691b0221636c749252aa38c9191326e216465072762326b90d0db1ae82b2609885889a464dc868a51ae38c828db0e32469d8829172e41d48c905186354558ad20c37))))))
(k 8 34 0x2cc5f88c9864dc868e90cf4aca08619234144ac65a0e1362dc61a161726d85f9c627a6488c8a0986294828a717235c30d1f22e3445992316e31432d0717e1962fc8c89b166898e90b31969284156b2a648c6aa6e24a718db2d46e8e711f23242c4c8cf21a1f4a495929e45c8e8a715a41c958c918a2cc4eccb0cb2845f8959563742fc67a2622230d3108d3a444c5e8b749435c8c8a715a434838b918a22e5591314132c44c5e96621a648559d23745f85e8b74947913b085a32658e924a216959370cf44c30cd71ba2168285b8c348c33c32d0b15a1865c8c51422dc839131ba2266b8919663a432d2567c42c9b94114e2846a91726a57c838c516e3445c9231ba3a48281d8cb35c4748988f1724c49292b2cd811132fcb511738c20a5c9b639c37)))
(br 237
(k 8 29 0x61888a2635c5f87d0d7464234568952943788c89b1ae5089d992196314718e91924151d0c32322fc295052e430c48d131ae5b45f87d1134643785b9421564645e8b71621c6919054742845f9051562b4b90e332432c61888a262aca519c4dc5f9194c44ac2850b12b4c4559052b235c30c64a762fc6d88b9c61534748c9172e6898618ab21638c6da46d58918558b923e4bd1907550c8e92516e2f46a9291424ac7488ca1a5344353712338c38c8ca0e28626d051b60ab44c3a4c32462c45690514a858529923c8899053747381f08c9863745f93724a43450c869964ac50c8b8bf1ba47d050ab1ae1ec6ea4622e08e9192620ab685e85e98659865a0e0c34d4588bd2b247c9b84dd194746a85fa764ac8b8a1a46375130c322657c9b8bd18e2c49a89f2a629e748ad20e24c44cd10c32dc9d92320a37473a161135548b9c636c5b)
(br 201
(br 207
(k 1 0 0x0)
(br 99
(k 7 23 0x2ac9193527a4a4868c30c346430c6f12953c5293b0e332429d0517e14a414b9123232414d71232262264d8c30c34644646f11153c5293b09b4145f85f8a12be3148c972276648718c320a6b8561b623e9d92310d44ca1889a32276af8628e91c641491a3a246464829ae1aa5f8869923c89d8ad8e930c6592b1b698b020f26e8e7)
(k 8 32 0x2ae89a3a2929286b2860ab44ce300ace317e33d1326c13671a0e16d44d2b1132cc16a474838c904c989960fe7493d038cab45c6593b25626d2901665aa265585a9aa35c5b8d125232511098abe4dc2d54925e4acb09291ba3150d035c7930c6e90717e50d0510536c1561968e87d33c4d48e92325e50448cd726e4a48696d30c2d53103e99e5f89192b2dc474c91ce36d190c50ab8f2899432223448382ad1d4ac8b92f1194a40fe8e9d223a5293b05a9966480fe658c54749da1a1a2918dd15941473a160f40679962acb512a2848988b97241433d230de2c48f89f0c329c33cad1313449a90718a18a2acb707937432cbf0b52522ac478b917e2dcb30b511a748658b349435c6190738c14a29c598b927620c4650530c588bd19e2844148f065324414bf1aa222558618d71923545f8cf4342ace90d719e92848d1338c6e85639c2e4db60467)))
(k 8 29 0x21623a6388d14a2b46289b2264dc44cbf0a71865586199e3744748c905142374d710b2764ac8988997e2846e88990b1623145591f1ba285230dc2fc568b314e2644acc915631ccb0cb081172618b126e2845e844992186828d5113216558dd1110ab32c85a1a3c8858dd226284e905089b0f4538b916e2cc26cb117a928e703226a4bcb68c527a5345b8bd2c2564a48e925645c4d4a1a324a48e94126e1aa2dd070cb3246e888a0a27630c898c51133a4689051ba858e711313b30c858c526e222559411aa4bd2316c44c838c338c4645c848c2b414db))))
(br 171
(br 189
(br 87
(k 7 31 0x11317a33c32d0b16e1132fcd50cb32483853cc9222598599865848b94106b222718a09d216630ca78a713624c9e87d15a314a093514f3a48f8a2a8626a9896d1a248c2b51110b41c18e94a262e450cd717e4951912336c4a4a09792b24f49d90714e2fcb395534660c918b90419965c4a09592ac5b91123e36c32c95a8623261a0a20a6e8e7)
(br 99
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 63
(k 8 26 0x24a44c418e920e2cc868e319636c4149b0e92ac2845584d90e1bc5688d0e329436c829721722346512320a6b891a262563a48686ba1632c6d8e318f48c48d131171b68fa8a31647c6d8ab1c6af81ac39a5123040b528c84da825543286f0e329442c89b16246ca8839131364188c8be1a4464b91195b457d591232326b889a9e43426c6d8cb156828898e90a5284719952b236c30cab1475b444d3b0e95043486d972186464d710b1b632c558bd415bd125125464344c317236c528e311944c38c5691348c2848292b19653cd760448ca695527a1442e88fa822228c88ea0a434588451aa1c61e4a50a51865583e8d50b448c8c95a17226c408ca2f42ac8e8c323447c658a12326ba8a0f86a97e0b3474c9)
(k 8 22 0x918c31b61bc528e30a5186858828ca14a30c470cb29eb98478ab20c30c91a26232284b91190cb2945588713648c6d8e308d30c41cc912344da50c313623e8c94f0de1f4478a12260fa2f8a50db2325c889ada14257d590c323a828558c324642c9787d14a38c8988f0ad0fa2e426942a28719923c8859191422b4868bd35c3245589f2fc474898c31231b64d86595621630c30d131724951911d3242e4bf0e309b30cd710b20e434958b723e36d0507c24685871a8244c8c8db119226444c311913b32c6da0a1c66484f97e246294618e92ac67))))
(br 63
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 162
(k 6 18 0xb310b32c749290b344435cbf12350c445311923542acb922e1d25b8a504d97e32c50a2626e1bc23a89a465849a93d2622dc9d8e91563246892f22e6189e8a138c45cdb)
(br 113
(k 2 3 0x31450925)
(br 109
(k 2 2 0x414b9)
(br 192
(k 7 18 0x13132c7492516e2e4918bf14a26e4345c8a117e23cd70a51868b82fd37246898260b332c7492b21a186a99431aa2dc50cb910556432cc914a48c32cbf10d0c32048f88f1962845f9ae0814645a8d721a47c478bf1724f4508d544c1f)
(br 222
(k 8 23 0x19630c24d2b2862f46a9071d247c9291716e2325984d97e5548885fa2615630d230d719620a349590fa2945c88ca261aa5f88296e1869185891121a4745e9663c832d3b32430c2e4cb0d61ec418ab17e17e95861992156918889670ea2f4649661969287496ec38679052462fc6b90b0d72cc3a4ab1923548b8b916e29432c6ba261a232c328b927a2dc8b8e91922ac6a9860f8618b914220a658c90cb2cc5f89191944c314ab16e15674865a4a18632c5c847942354538c917e21a598ab1d2196928b761c49)
(k 8 20 0x19242c558c328648c6290723e19230cb30ab2fc30c30d1d232898b71193a435c5ba4a26235c5e911216162598c915648c26cbf1aa45c5c8b714a17e32d130571725649e92f2621ec9d91110517c5b9171d2324558d530c1f11914a2e4414a11aa29c5b8ab0ab3a48888997e1866483a8bd19259865a4a2322045c89b9424346a88f14e3245f85f919192598ab0cb4945bb0e248504cb1864c48f8bf1563a433c445311ae2fc4c5431728c85c8bf45c26c5f8a144c22e619231962ac7491114120a498619921923a4868ab2cd870bf1ae9285f8c52dc0d))))))))
(k 8 30 0x26cb50c32949e88ca263148f9071112c435cbd1723545b85a9d222e44c6a94216241d37043a3244445ce92ac42cc909b2fc6e832d0b1361a2619430cb2aca68bd27a41c5f8b71ba47d050bf1ae1565ea4a22671832d0b19e16689a1a39c2cc174d727a2b45c91f20e2f4a192b22e2345888599e2dc6285b9d224650885a0a186558c91ba2169288c86aa265f84d8ab2168686b8c30a5186468b913647c47c9ba861725f9070c344c6292532c284629c639c430c309b2e4db))))
(br 201
(br 115
(k 1 0 0x0)
(br 33
(k 8 33 0x6585fa2638c9188b9232ac464c311d32428665a1a374464504cb286375051231d24144345e9ae2dc474b30d730c285130c33246ea161421862dc4d50b29a3545ea0a234888c51d220a5049a92f15a444948989d22e4919562329286597e0d742cb31c617e464718c344c474c91ba0d25b4a194f2922cc6a91126244d0d69420c4696b36c48c8f94315a2848b88c91d42c48d0718a18e32d13106172598469d23245f8dd0b31968688c865a0a3245f9312469588c8b71622648289f09b48c27cc31ba1bc4b09b12330c858f6256434628e92ac32c6a8bd49430ce30c336c790d71370e26593b226324aa93d2622264a86ba22494494bd0b950c5885c93e284324a71aa2fc5686581c9ae234cf10b2266893516e3146e86a8cf41c1a49a9d220e71865898a7635ca78d517e44c59a1a36cb5)
(br 192
(k 8 27 0x8c874a3a30c6891f14f4346a85cab22323e88394a0c51055cca3a166b8948b117a4346a92b28e4ec9e9312aa5fc2f91f29e898869922166e864a862565f864885a26888618619a22fd2310b2263545ea4a226718db10b282156628b72da57c648a51ae2168988c97e5546e825665a1682895a6a282a189d9134443549590b4942dc618ab2264ec6ea46156718919b6c388993b1562529b9191072224eccd9551b61bc55a9e4342e4bf083a768286191342c216628509d241491a3a18664830d2323232c718b317e314509ae3743d)
(br 222
(br 63
(k 7 25 0x6190b142172658832262cc5644651321a354889052ac354bf10d3242dcdd11d2b24c46b91f2e613e265372be5543e88d1422328393b11143430cc91ba1ae32a858ab1ba8288997ed286188c8b720a858cb0813a45f8618e92ac30c74a2e17e648dd09b28686844d29232284b361c44c85a4a0fa2ac618c51ba9186b8ab38c284db)
(k 8 25 0x21a85861a322fc598db1c61c6204618b919e2b45295619630c32d3724620c479131aa2fc598e31b616e3a4618e322633c529563c8679a51d23548290d0fa494718ad284294c910b2264dc658b31062c45e88694235442cc31471868292312336c7186793b2262fc2dcb91865588e865931464a094318647c838b31d2494aa9110ab48c6d8e30bf44c156658cf24635c71a6ed285c83898642c678d79ae20c35d3b1662fc30d130ab48c6d86b9c61962fc918d71c69b8f21866489e21a6e83d12b26e5b4bf94f20e4448590d1114644f92f10b19636d050a526e38c6589b09348c6d8468e930c9784ad0b19636d0561c434658c5226558558d52fc474918b914a55448d1313e23c6785cada21a9d8658e91c6a088891935c0b48e85d1562f5050d52fc7912b26e2628c8cf12f4ec48ca110b17c4dcac8ab5fc36c8f0db47c5656d11944c4dc9590d1aa32c718db53c354bf10b1962ac6da0a1e88e992374c7))
(k 8 27 0x5589b1862da8c9050d520a5c85594a17e4d45b8c31b62f291a761c62b44690d284648858d71314ac748b310644c918c926a8e8a793b10b46464865a56554b9855a6235c35cbf0c348c6d8e30bf44c32c678659ae48c71a6e27861919136294898988a553c4c56d0ab22648d3b10b1426b86d97221636c6586891a2ad050b91365f86199263831ca51722c4568b714e314928e92624448b92b21a18e8988f111226418b31922fc47c9595929244c7493121a494cb1c620a6d84d8b92623145b8e914a30cab61c434dd)))))
(k 1 0 0x0)))
(br 177
(br 90
(k 6 29 0x86888a3221a5c92929a5849a93116125e8f86ba461726889ba4a222538a695a45c6288e96e08332d0715522289861923216588bf0c32cc738929c636c1f4e912937435c7193d1ba3a4bd0bf1c636cd5)
(br 60
(br 110
(k 1 1 0xe9)
(br 115
(k 1 0 0x0)
(br 100
(k 1 1 0x11d)
(br 33
(k 8 22 0x4387184d9569d8a52164c46192312344c6287d10d2fc48c828c335c20e919432264ac8288f17e36d1907b3064aca08a71d22543289d95a2f48693114a2468986d8fa21a5f8718bd19e30cd71232164ac898d711e2fc6da32db88e91328248c29cc31622f44685c94f19e5592f0e3294464d70cf11930c32cab16e36c5e91f4144dc8f0e319e5faf6196232618b31d21869b91f21a614a18d522e2326d8468fa15a528e304d21a50891a261725f88890518647c928bd18a1868c9aecc8659412462ac5e8e91c64343e8bf10b1422fc719ae12333c9ba2621620aa19170fa44c5f8db4659f)
(k 8 20 0x41c858cb1863548b8db1c62fc36cb90a51c61949a8990ea074569422328685b8d11b62f50506193e32c898a714223c598e319e4345f8c535c35c6590b1c64746d8e924a2fc36c5fa1a0be33c8b8871561ec8588f44c314868ad1ae1f48312921616e328b921a2ac9b92b11e45c898bf1b68c86e13e20a6190d15a3445b8a70c32e48b8c50bd2cc6a8bf1b626e7188c9d21aa2f49b919494464a09372264148688d19e38d1d1fc1729593b14242c659430cb2944747d0cb0cb2945c91f16636c1f4468ab30c0711d38c4644389b2168988586295630d230cb1863a46d8e322621630d230b923c4653107d1723484f8c32ac1f4748651aa1c63a8bd11a438b6196234558c31b64ec89859a4626e3486d9721864ec8ea0a226478869191421d4658db4c436c618d51622ac569061b885919286284869ae2fcc7)))))
(br 45
(k 6 20 0x24a42c889130679062ac4950b1aa31461a4650c44461a3e3a48b88892b24644c838a122e36d191192fc48cbd0bf2328686191915642c8390d1b61428b88ca3a2f50510b23245c8f88727648cc91ce2523a4dd)
(k 8 27 0x26ca18b90b144c658d511e29c558bf0bf4ac42cb71432cc42c48cc3324748949c616e6e8959b639c46419430c6f414508d51922ac6e8bf1194ac628e713b1565b8e90c31963a51d0c51d22b46e8e742c314e312b36c3710d2222168c8ab10d4ac41cb717e222718db1d22162c46a8b90a62dc918cf11f30c558bf1b62f5051ce16e6e95e1191361d43290b15a1b63e84daaa20e32c7191a18642c558d51d211a658db1051564d8e31fc464828e221a36cc51071b63a47196e23257d431052fc38c5999239c414dd0344dc64919172374739050c915639c8b986276918748b32222f4558dd14a5b8598c31d442ccb12938c6d8261861a2918b92562f43e91723a29c838ad18a28448d131562166588896620a5f8c91d218a718dd1ce2326d86e6385691d0ca584bc96d2aa4dc8c93d21a2f525))))
(br 189
(k 7 29 0x17e4a4494e31564d48e8c528e2dca191f25e2226490b1b63a49589ba8222638d170b31c630c978c91422b4a687126e2e45e9172f25249e86a84c9c6928a4a3a1669586ba162166289b9564d4a0a4626226aa198528242caf89aaa62cebb888a8e11750d5b1895f49e8b5a6e47c475070ab18632495a4622e282b0907284928db46447c8b895a321b6a19110db54c618a1a5e4a41351d11948c1968ca162f5051ce21a3a4dd)
(br 45
(br 213
(k 7 20 0x1c65b48891318a45c6e8e713b41430caf8ab48c38c8891f1aa3a48ea6a12f1662fc658e3192889792c2524989371ba3a473a861866d88888fa3a50c8b92b20a1869188896614a5e45995a196648a1a1a39c6da3219e57ca794d15649486907192414b0891a6e24aac86598a2dca08e91ba39d0b)
(k 8 24 0x9d95913b45c4acab1d244435c8c91148c92832d112cc17a59a0e2be17a9292911933cbf94f2564dc4dd1d11e47c4956d12323a3a535119284628dd1ce8986584fa861446a9170f614a4bc5889922e27cc312324c5595311d3a4628b71ba39d0b1132467185c9b610530c868a19963a450c65a2249426c1d4d115a6a45093b2563746292522e9182f5112cc44465a0e2a630c4694326a48c588bd2c23a44653721a186aa859d115b42fcd518a37473a2627a17e929c61866d835d191074749a971125564949111922ac74891a823145b8dd1ce85b6e2525648b8ab1d223232d1111f2229182f5112cc32d070ab186a988b88ca223a455888aaa4dc868bf111354b08c51ba39d130d71963a4465112524346e8e720a85850c4d8c5216475132322cc658e7494624e30b936d87))
(k 8 19 0x354bf44c2845589b38ca089b9964ac2cc6593742c5c8599b62162acc310b3a44dd0d0c512a2b49e8a50ba1f444c8f1ae1948684d97236d190db25648ca186ba16284be87523a2f50513d324474718db252324a08e92221924748690b22e41c4752514236d190d70ba2865c90d1a236d051111aa3245884d19e38d551291434647490d1b69e8558db26e568558d118a38c44d072562b4858b108335c8fa4620e45c888c32824d48293d1d25e96a2166e8e7)))))))
(br 90
(br 153
(br 87
(br 109
(k 1 0 0x0)
(br 171
(k 6 20 0x1430711322f45287b42c4786e96e2e46a9171263a4828c322627622e98898a92584a09590cf35c7492513144c26d0732c44c839c615a4448c8b31965f8e7)
(br 186
(k 7 19 0x1920b3464cf22e2b42fcd51622ac5b8e91ce23231450cb31d261861a0a2c24a459cb71614dc5c9531314345f85b9aa25ea18a39532865643891308d4ed170711dc4c49b09b0b74150705d2865988b98a658ac83b1aa7186b92f22230a928a7ae250c9190704d99641d371aa3a50b)
(br 201
(k 7 24 0x53d191414746a86aa62674434990dd2c426c465175844c5251131ba414e30b32e25688e9532c24348987713e2c49a9231c618c628bf12a35c978679662e4a11073a44a4988b717e204499231aa13e2fcc310d2ac49489ab23a452a2239c4144c4a526a2c48992f13e2cc6b8bf24639cd1)
(br 231
(k 7 26 0x12a264508a523a564318812762dccf14f24c6a88d14e26c628bf1ba2e446459986186748e71070712cc4c9ae28e23441c991023441f45c931254234890a1112528a70951123586789d8e24c45290b45c42c4a8ee11a2945f91310611c9891e0e21066791f186598988c931441c9b32c49422462a0e414e3)
(br 113
(k 2 3 0x4c4828dd)
(br 213
(k 6 27 0x1964f4a49312a6232948569071a28693b1aa554919590cb49432d1d0a123aa086186aa0e24d0511e1966b8589362e442c61923262558e91193365cc9d91f22e41d130d520e2cc6597e20e32c5f9614dc6e8e7)
(k 8 26 0xd70cf2cc434c31563745c9050bd1865f8e91ce262284558a5102262478991312244a87713616e4ad07071106598c532c35c598c51922f4444c316e29c6e8b91ce17a4ecbf05e966838828b74ac29c5c9aa1aa2ccad1d20fa23c438830f6114388950cf0ec4448ba620a23b8469122b64d85b91924a445070590dea98b0a6e1322942c91f2cc584c517e65b7a09b2fc4c84f8e217e8393511a4dc2e8a115a354538c511e1a25b91d1562e46e8e703199e20c5e9ae3a426c21c99106262468468762046886491e0e2234950a10fa44ca510522410c3896619262996cc88983196626c44c9926e4ac508a71721866a8c516e374325070d52b42cd251d239c41c6794126222222859119284528679a25844d88e8812dc23c2c8712cc584c532d7b))))))))
(br 51
(br 162
(k 7 21 0xad44c4746196623c958a717e1866b86196e1ba222618b91aa3a45b95639c57c2848e85094a30c5ca3221a9b8bf2aa41ccb1190a52dca19350c6224388951064eca490d2462fc618b941430c4f9c62264748c8b111123a5b92518a2646b88917a38c6e8868bd11e598ad1d21ae2fc65a0e16644d1f26c6d8659712821326b89b1922f44f88c9863144955929211e588b70a11aa528e91ba39d0b)
(br 207
(k 7 25 0x691961565284a9661f44389333c538b117e19e4f84997a21a838c50cb32424c4d87b18a4bc5893d13e25e4c91317e564c310b354126988a115a5246a93d28647c9d92317e30c6e96e186354b909f9867486588889f4649594120e2c4689594147385e8c51aa264598ab186718db)
(k 8 35 0x33c264c30c33144ec9311a26e4f88f14e1865f86196e414739230c311a3146e8e916e414ab03e91a0fa538d12c250c598c512a2e4388ad14116e314a10ab2866b99618627c4c9c62b241432d1d29e68c0e8b72622246b95513e48c6e8618ab24a59882a0e20a41cac9c64d8db1112ce6149193529a2dc928d526e6a45c52913e2545694325641c9d9132aa3445886894a31450888a823745056d1d20fa34549059a3a30d591ce858418619662844984712a1bc33d2b13e48c4793b14e2fc30cd71ce1865b86188d18a374748b72ac1bc5282cccf44c2848311d35c5c8618c91c4aa886a6e2fc83996172474589351a28283e8c338c30c8e8b714e5649d89f23e4d4328c5052996558d116235c18688a264ac9188f17a374598990b749432d3715a22274882a0e24a7193636c4449286189520e33d1913e136568a7aaa564b694928219e50859a6a19e588978c32945c4c50c52dc6e8e90479ae688e742dbd)))
(br 45
(br 186
(k 7 37 0x32c32cd4a32534a18650ee2e49288312a2842328888f2564ec929362c45e8d515a3449a8619d2196838689261925389f1192fc6e84d8c92cc23c4c88d14e35c958e91ba3186ba461722fc4d8ab1d21c8e71251427188e861a32344aa99b27641c558e924638c568dd2dc44c8392521a3445c8e731430c658891322c45e90711e2528295526e33c9d84d8c31626b8dd2461865c8e236c46488847519504918c515a344898e91ba39d0b)
(br 36
(k 7 24 0x444b709b2fc598c910e12a26c4451321a314529864945c91d0c315a2ac479ae2228288884da62256529170d544c5f9370b71ac284512aa0f64650d11341c186529312261ed4316622e628828a51aa23cb909b14a6b8648751c4cb1ce2221865991748c314a191720a374e31b624a504508b712a16e688ad29a48c62865a0e1ec498e91ba39d0b)
(k 8 30 0xc91192944189b20e4c4588bd08710726cb711333c26cbf0c627c3d85c8cf24c6e823ccf2cc2cc5ba4619626c8c871162262465110cb2642fc7b11d314294b71d261844d0723e474828c3166718e71b622213126c4448d32c4447b0722849d84d9322229a94d07b18c29cd50cf2b47485e8b11aa0fa67a4a39c30caf93538c4446886b2aa2c4b5863132284958a2a0a41ccd89324645c32cc31564ec4ece915a2fc6e89f2dc4348e90724a2b4748d11ce6284ecc322645c3d8dd0b333c828a70b709b30c678a11323545c99648c4444a93714229c5c8ad11e32cd71c46d82accf1862944a94d15a3446286ba461968387b1263a46e8e742dcf)))
(br 33
(k 8 38 0x156889491a25844999e5349a9072824c44dd1d10b13e2ac3495b4645888d15a1ac5389b0992f45b8dd22e314648d51723a43d86e8cf166534a095b2a62dc8b8b90d65f90508c85d2945b51d1ae14a3e885a6e1dca690d26241c599130ab0ab11c348930e21ec468b733c1f49291d35426cbf09b2e4474c90ab16e324c532c3145693b14a2e4678d11ba47c839312b62fd230434cb26c4c85f9660e297864ac2294a988126e1741bcab04697e33c3792f1562247b26a1366289793e17e27c5296e35426c6297217e588e930c7384951323a226839051ba718db)
(br 109
(k 1 0 0x0)
(br 162
(br 36
(k 6 22 0x464c31aa42c8293b1562e43454d10723408f4651144c5653d13d2f44451d15a24633d250c33a44448c90715a868dd0c524a2246e9c6216504869110e223c6e90715a6b8e7)
(br 231
(k 8 30 0x16219e858c914a24c5b8dd1a219e5f8b91312322dcc30c335441ce91190a53445094910b6845256d2622be2acb718a324b0894aaa19e5689890b232a09961861964d8a538c738498ab1ba45c539431112fc6292f11e2c46486e96e3545c8e920a2624646a8b71d26188c88ca1a1f4979432162166a91d2fa20a9b8c50a5324465611295542dcad32c45c9b8c9166414e31cedb8222b3a326a4a489925e3549e8c51724ac8388c9964741d4b3a1a5547488e9294ec464889a9276898dd11d4dc4457d10d2842fc14a508b732c918b11a22ad050892922846e9c625244c4451923a2fc35d231c62e5251ced5848cb30b324c3588f13e29c1acd71ce38c9d87196e26a2b45b8dd25e3547495618a4648e8b92da354828b7189232528ad0c535ccb11d14a4c4839252aa4dc8992314338c4748925637430cb32da4d84c838a22494a48b11aa3a46e8a142d99)
(k 8 24 0x9917e222388d726a464328a118a41c6e8a717219e5688f9aa216478e90e91863745f96e0c342c8c8628fa17c1689b20e23a5288385d2dc2944d0b72b4cb0c3136294e311111130c4dcd70a741c6e8c52322e4568619aa216478e90e91865b8989112da354464b717e47c388c926e5844649b90726c62894aaa16e5699614341c8b90538db70b722638c2951725e4ac8f90b10e136928e91ba226868658a516e38c588d54741c46a97219659c9793b1aa38c5b8e930c444659371322e4478dd15a6bb5616e4645291d0a53249b8b90b74142cd230cf14a858ac8cb1362fc3e9ae2825549196b2324bc6a8b71d2618dd11324a2846e9c6cc8e7)))
(br 12
(k 7 28 0x2b46aa264744c86f1ba3a4838c51722942ccbf0d627c2cc4b11e29c5b8e70c338c30c870cf1862dd3b13b35c2228c8e911e29471894a0a29cb685fa1a5649b8619ae2e49b0b309935c478b7162414718dd1d255898821d194745290716113689889a1a1362046a9721424c4c510521a4753b11d1314644149b5b42646a8e21725688c9ae65832434a32264868478fa19eac895292354a0886942196528d10c32765b86898a1ae588e91ba39d0b)
(k 8 21 0xd70949314442fd0d1aa3a4c307b1866784a4b34ac2cca716e39c4bc41d5b276718978889ae23c5b8b11ba3a48286a9c6558649050a530c67898a8614a8b861aee4bc3e94f27614a30c749071c65b84484d89a2942e8d216e4148b93b22650c618e956426c828712e4254434990fa134538c931426cad08c99e6b99619619e192659662326192318a41c4451314a34426c7b0d726e344a192f24a41c5891323c474b71aa3747485c51d186ac8e742c35c2642fd0d1aa3a4c30ad16667859a561665387496e1364bce31ce25e18a6b8b120a23c718b71ba3a4ab0a103a4ec8988ca625b44c54309b29430cbf15f1f42ac988c31c641c5f96e136414389721922645c98a172568a185099e6b99611d2e68c943256524928c5282284414d124641c26d371111426a8619623a46e8e742dbd))))))))
(br 177
(br 135
(br 109
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 87
(k 7 25 0x2522aca095929e21a2952b1d2494629190ee2cccb17224a21a9591f252464589ae24c5f8e712f23e4a48b98621a8e9351111569184acb32323a55310723a23a658e918a35c7391944c2526b91916e12918ccb29e50c6a8931863a50b)
(br 63
(k 8 23 0xcf0b7474528b918635c2fc6193639c2e46190719e44c6b9961ae29a619132a648c33cab1261862892b0d742c474b70d12941566a972374738888cf26a30c64966e485f9131564ec9590b0c335c748e709b17230c678d732da515b11930c9590b1d21866b8e70b717230c858d732d9911317e2e45b8d121637430cd70c326c748e71311664ac5b8cf20a41c414b91ae65b0222230c6a8ab16e42c6e889a0e3a4738a191120a2acad8d131e4948c8772ce2cc6790b1d24ac26d1313b35ccb6c43144149b17221c478e71ae2dc5293114d4749188e891a3e888659313546e89da0e2cc4748ca262327488990b23a3544f9311562e52564c4a4978b720a3542f51123a226838e91ce0c34348391112a344558cf20a56c504630ee59c5992523242c898e90b94ac264d732d75)
(br 27
(br 186
(k 6 13 0x464619252223a435d051134747386789b16e464648a198644c2dd1d2ce2cc629961194a453d2511e5f4a98d51ba3a50b)
(br 36
(k 8 24 0xcb08591918cd70a524c4d89f2462cc898599d213644d0d23a39c2ac8e9292a64bc8592330c8b89294d14a4c4918c327a4748389196620e5e9131111a29a8ad1ba22246898a1a1ce628889d21ae4745f8b92268cb6207b30c2ad2325617e35d131ce2622869d91319214a8e8829ae28661861ace2cc62996256464a68bd1aa474568dd1d285b3e24a4748892b2322dc74891a0a39c14a958b92622cc6198f226474b38c532c464658c51a2474568e91ba85b3217e2226b8b713641435c9198639c5b48994315b4acb38b332c344ad8a51ba33ca18c342d87)
(k 8 17 0x32c5286590b1666b88713e2dc5c85c93639c3545b8cb30c2cc83a3a1024348e8b91ce6286b89798650c748dd19e2fcad8538bf1ae898b0a5639c51c2953b23a35c618b932c4ac659431aa2b4688e91ba85b4a11930c6b95b09b17e35d130d54ac7385b91d2262e46b8c332c35c6188714a3750b66433c35d1313b30c44cbf25639c50c9d91d17235c619960ad2ac6a8e91ba85b0219e1ae618b91d24745f85c86a97e35d131ce286434958b923a44c18cd505296e30c8986363c30cb32ce314cb0929561128c88f2a63546e8e942db1)))
(k 6 14 0x9b09b2dc6295316d4ac928b323226235c4d8bf13b4ac4f8e722ea1892a6a186445230539962dc55a3a1963a45f95b1ae39c8ca2624a196948ada3254c6a9431ba3a50b))))))
(br 159
(br 63
(k 7 22 0x504cb26e29c628e322e2dc6e81f4cb434294c923248c44cbf20a1666b8434cb2222f45992f1c635c7498615632c978b32e42dc688bf1d21663a4c320a3745c8598c335c4a49293723a464474b713b3245c8d717e6586e9052924c4a09c6d8815a8999e2dc7484da4a14a82859a3a2e42cc619ae21a4dc8e8c52322dc5f8c917235ccb0dd2aa504e35d4738db)
(br 45
(k 8 26 0xc321a5649e93711e2b47492514332c8e886a5652432d072a61ae2fc6a8cf44c35d050a516e33c918dd20a39d0b1111964ac73a62286294659c60389ae618ab1ba354749250d52e430d3123a29c5f86b8bf44c4446491d2b247c928cf26e3a45f99626257c9b94138c73b6e17e44c8c8c911730c6b93b0e31d2a084451f22642c86919554434898b34ac30c5597128254c6e9371aa918868d11c6828928e9232314b91ced588e91f2564ec918c51723749b85ea2621a6a8ad14345c35d070c324c33d251293a45f848cd72168285c55f1564dce31cecf8929430ab4ac7491d11d32c5c89b9361968385f8cb1aa26a67a2639c4445fa0a10d474618a5246374828e742c4146e94138db104da461ae4450d1ba0ad35d130b741c2e51d12911d44c888c532c45cbf1ce12335d050c3136282529231ba39d0b0a51ba284a09c6ba8db)
(br 27
(br 109
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 186
(k 8 20 0x48d1125642c9b8dd17244c44cad0b935442d071293a42e51d11911942ca193718a5b45f9961ba26ce31112162268e90d26e4f4a492924a2aa74867929216958524c34146e86e8d748c374e310d1174c46487d3144146a8c32e5b10d728642c7492523a29c67885a5622e5f93110d23a465131112564348391f35e44c9b8bf32c3744d9c6cf8a091d22645c42d190b73243a432d0d18a6188c97e2866b8dd10b414314618dd38c3744d4d748c30c828d52e581)
(k 8 19 0x1ae222599070ad2dc538ab1ba2fc35d131d217e35d25143232324679410ab2264ad0b17e6586e8aa96e414a09c625630c6494126e41c5992322e37422267a262fc33c6aa4a252748444d7156828b88b738dab14110b2dc89852a3257c598cf2462e46b8dd0d74dc828a190b26e414b68d717a3a4c311722632cbf1050dd2dce367c2cc2b4264c335c478d529e3745c8619d2136988918b9474538bf0cf1ae3748591944c4a48c8b718a50450444d1942c5f99618a504928dd38db1))))
(k 8 21 0x1ae42c839251d22cc42d2b26218a8e8a717e21626d131191131f42aca71862dc8f88326e41c5c8d717e658898dd14a414a09c613616e9193724a50c748b325629c5f84d90b44c3548595f22633c9b8e917e6585047d186374e36dc35c558b31ba3a49291d14e2fc42c4da2621a41c858ab1d24948f91326e2fccb0dd13630c8f90538d9f0dd2761ba859072863a459885a5629c5f88589b44c2168c88fa1a44c9b90717219e6b8bf32c2fc528c31ba71b62136294898dd2562fc32cd72324144386ea4615633d0b13b1c62f49e92f1ae3a4599861aa414838e92e593088a7642c839431d22cc4952b262474538bf0b31368988f895a3257ca191326e41c354b91ae2fccb15f1562fce35d4738db))))
(br 21
(k 7 27 0x619411ce4f49492313e2ac47c8eabe4dcb68c52322cc30d431d237432d310cb2464652511d222868918b31dc4948c90d13639d2b11145c53c8f96128e45ca18e90cf2fc8e93718a3748c8e744c4444646f25e5dcd49c13424a49585926a5e4ac949282314b88b11863a46e8e742c4a444d2523a718db)
(k 8 24 0x8292b232232a19251d2196868c52623745982dccb41c4749a8c51364646b8e744c2fc47cc345c294838b71862b4a68c51d237473a1625e4948e88938c6d88689da2257c44523342252a4865a3a5b4628dd12311132c62a0e12b2ac88a2e26e48c8e8cb1ba46473a26112314e309b14a33c748ad18a37473a1636c3705f1ae1ae6582599e186858558d20ba2ac8891d0ea528418b31f42c4748690be27c7b0e911e2ac8b91921c2cc508951c45385997e1d22348592617a262618ab1661ae9188f8fa24c5f93617e718e71b612b32c858c520e344558e317a3a46e8db2dc5b0ad9071aa33ca198532c498bf13b1d2618c51114d498888a522ac6e8e70b320e415230c545c3a46793518a46450cd71ce898658d514a33ca69352922c4568c518624c748e742c2c48e9c636caf))))
(br 189
(br 135
(br 109
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 87
(k 6 19 0xd715619e898e917235495867a1a2228285998639c44c354c32fc256678b711e56ca78a1a622cc6b9371121666489595610b254c320e18633c5988f44c4dc9488f1565f46a94a2e4cb)
(br 51
(k 7 15 0x24a898e90ab1aa86859a56414738828a194a1c45987d26e324618d722616e8e9961aa33c738b718637474a16246226598b71aa3a433d0d1721665f90506ba5e2dcc31ce1862949d92b0c31aa9891312b1ae30ccf12b2ee1648f96641ccb76c354445231192ac858b71d24144648998639c4ac9492523a30c33d1311f2864ad311052169b90732d81)
(k 8 23 0x10b1562dc7490521a3246a8b90d52fc4346a8b730c7389b9290ee17cb08bf26244ca190d1723145390511d32444cd50a518620c6891a2dc2dc619366585b8d724626c5f88691330c7383194323a186a788d26244c18c85a762dc30c9b0b741ccb67c2ac5b8d51d24345c88691330c44c6a8c32fc738498d70a550c5c87717e2dc4d89d98618f4c5130b341ccb60410e6787d09b2fc5b8a517235c4646b98639c26c26d131721368e90b11135ccb1131ba3145389b1d22fc26cd717221a44cc31ce0c633c3e9772b641c828770c92cc8592b17235ccb6047f)))))
(br 150
(br 87
(k 7 30 0xcf28630c9b91d172314648bd1ba2aca689924642c5b8e720a47c2acd70889862dc7113b26c9585c9aa19e8386a92f1122dc989052c2282889431922c2528444cf226c489d8b71c44ad4d11141c20c5313122259889889932618a694131435c8e8b926228519136658535293a4444479a9156584a68b90fa5b49b8c51ce465250a120a718db)
(br 63
(br 109
(k 1 0 0x0)
(br 222
(k 6 16 0x2cc898c31d217e6a88115637433c264c31aa21d0d1721866b8e71132da10e8e8b91d25049585923e56c4dcd713605a5646b8f62229899629a494e3)
(k 8 22 0x5c841a262ac6b89b08919e4649b94d30c30c499172fc738978cf0f62b4738662dc24c618b31569186a90b1665084d8cb494494509c60de7488e8dd1d21aa658b917e35c20e8893639c464888bd2da504749860ba284e30c423c9889799e186409232522ac3a4d508599629c4d90e0c344cb90c315626c4c8d72942ac859055346e833d132463545b8cb2168383553138c5b11321a286a496d2625644d9411ce3748f841a2e1ce2cc61a462ac748509131d22e5191111aa9286e8a138c4648e9051023245c8e74adb10cb0ab2943e8831361365f84d8cf29a294918bf30c32c599ae17e30cb90d5142718e719c48c4451d2764a4a08dd0dd2945b8b69d223aac86191f256564748a51a226c6e8bf0cf19630c52a26008e30cb1c63553109b9962ccd70bf13132c8389f14a35c5997239d93)))
(br 51
(k 8 22 0x8e94a23e598b71aa2ac6e85b9d22169b88897e19e86883a4616e9286788999626c8390d35c5c842cd717248d051ce28e4ec979232862fca689f1aa2dc74986186374e31b62924748b9291d2464889231ba222598918cb41c2229491d21a6742e4d524a19ea185892a31473a260fa374e31b60c9464a68cf0b15249784450d18a9d889a525046ea16de88f91d12545c749191ce4446e92316624632d070b3186314389432625249e8d526e39d13111232284588d112627ca08e716e858559c636d9f)
(br 33
(k 8 22 0x8c8659ae2e44d91d10e39c33cc32a624a9186789b8a630caf8950cf1864682349316634861ab62464d8c51ce8986e8a124a718db1070c3434929492521ae588a11a224c738b72828588e8659ae2e44d88713e2dc5f8e713730c4952312354c444445312b22945c8659aa0ca8e8c51ce8989285338c6d88c8cb26a644a69372da52423cb118a2846e8d1126474738b728285b7a23a1966b8b913621c4f8b717e39c4dcc313754c495230c312526c6593b1ae50c32ccf0c31964689192a31473a26142494e31b608f4445b89f20e5346e9351115c4949190b14dc4eca110d524a0a160c841895a622e44f88713657c9d8b717e4747395318648c2cc32d4323230c30c9b14f56c9d8c526e39d13111153464508b11a224c738b7282858089c636d9f)
(k 6 16 0x22e4ec8890d19e186918dd1432cc48c74a0e1114644d9071aa3a492888a8629c628e744c30c6e8a538c6d88991128e4ec9298f2be27c314c325e1ec918dd12641d0b)))))
(br 171
(br 109
(k 1 0 0x0)
(br 87
(k 7 27 0x83a16504a1885a2247c8b8b120a2044793b1563148989b1863545b8b91193a42cc499372565cc8c94322e35489a4a3744ec11a41a56106a18c310b21a9b89b23e3a435525226226838ac8a516e989960b14446a9492da314a093520a45c619192fc32c558898c6718e7)
(br 63
(k 8 19 0x12615a598ab1ba3a48388991e25e9b86ba4a20e6a8619721ae868618b318544c679070c342c6b94132c142528dd38c4dc8c92925e2b46a8b720a2ac6e8889d216e9286ba1a25216e988d1166554b09071d24646494132c2946e9c6de86b86a9862dc7490d1ba16612a618b72fc46430d1320a4ac838c92aa504584d717250ccb0a51ba71b0211332c678e92322b28691720a3243a4ab0d7294294b911d2dc4c432d1918a4ec7494d25e2dcc31ba24a2946e9c6a28e7)
(k 8 27 0xa093723e5cc4d883a7648c33d111d24945046591111e26c539ae196a184189b23e50c91a0a1ae354599722fc32c59a2623244c6a889a222dc749861314744d87d1d23749188e9661232ac5388f35c4ec9b92320e2cd53137166a186b8d51665c8bf1231ae2cd131290bf4dc558b913e3545b8e930dbd11710b19e4ac5ba3a37442d0d12521a26c8888f14e6b88f91d132445050cb50c32c6a8b32e45f8888469aa8986b90b22635474986c089a867a162ac5b8d51ba3a4538b92262765f86b9131d22dcc30a512b33c9494d2824dc5991320e22e98996a289a8dd38c73813223c83a164acd722e2346a8c528624c6e8b71d24945389b226136494bf0d52e42ad0511911144c748b730c4746194d1aa2169b9591a24f498898a7641c8f9131d2232868bf17222e1ae82a861aa928b70b726ccb098a26374929c639c43))))
(br 51
(k 7 25 0xc328627c9d89314229c50ccb15a3144acb717e1ae4d8d11d239c505370d714a8f84952326e47cb31ba24632d0704a47b444328d51325b45392b22e41c8e9251d24349b8dd1ce8986188ba622c4a08d516e374e31b6132256658ad13e41c828bd1622ac6a94d24a2dc504e91ba39d0b)
(br 36
(k 8 22 0x15632c598b90ad19639c6aa260cb44c7390516e2f855a7626a35c599060e24a49793b1aa3145b98637442d070bd12344c55907166374568e726c234628891ba718db0dd0b1254e90b712330c7490716650c7385286b99e2cc619a126241ccb11d0cb1868c8bd3422344d8618d719e58888ac23146e8e744c1f462925112718db1191194449294926a2c46a8b718a374568e90951c435c599428588619e19e4648892923a2c28999648c9784bd532aca68ad11d3542cc93111494494354b120a5f8e71830f64bcb68b71aa504c30c51ba2c2449c636c4644a8693a4af)
(br 21
(k 8 30 0x48d111aa56c658e90cf21a958918e72cc6e8658b347c2cc74a0e16630c7490d17a4dc4d4d510750c628dd1ce8986b8c318a3a4528dd1ce8583e8c31ba4945989b38c6d8898ab18a2265f8bd1922465b94320e3545c8e920a0fa0de528ab0ee2fc6b8cf16e26ccb14f19635c9789f1aa3a45b98620e4949a91d20a718e71b621867867a2642c6493b07d24c6a8b71563a45dc5989b2624146b99620a5c885865a261c44f89925e354748b730c49444c9b14a3748e9c639c6d8fe0cb4345989e94a27c5aca114320c558c52321323d94d24a1924788f96e166538679a217a5f823cb31112fc931720cf4a49b95a20a4948f9aa232445070d720a4d8839d237458498941166534e31ce36caf)
(br 87
(k 7 21 0x276192958b315a264928e716e2564788c9362629b8d51ba2868f8e90a99963a5070b31d22ac9311923a4345f8a513d21a618bd17223c6a8e915f4946289193637473a26111494b892931648c509351aa4bc749071292f4a4874962858b092324a718db)
(k 8 24 0x48d1106a996958e915b4349889ba862628f8dd11d2cc32d070c354c26c8c9071aa3a49289b923136a18c51ba39d130c31ae48c5b9071d23747389b9662942cca142c44c9284da0e474829c636c1d2618619ae1666788d10b0ea30ccb12321c32ca7276276464ab0c32fc30c9b8dd20a4d474afa11f32c5f8dd2462cc478e918c42ca10b32329285688d1d242c6e92639c494e30cb1d22626186ba4638c568e726c6d8b092520e36c7498a13638c5293d10e30c688e91ba47c6d96e2d81744c98623c568b71aa2ac6e9071193a41863a4b31ae4d82ccd716e928e70cf0cf30c8395b14e3a4a085f90b1ec9889b09b172958a19ae658918c314a3748e9c636c7f))))))))
(br 201
(br 33
(br 109
(k 1 0 0x0)
(br 150
(br 87
(k 7 30 0x11119e2844f87b25e29c6e8d729a4145f88893623c234ad16e54c5c8e710648c48cab10b24c43482a5626244432d4314a4d45b9aa19617a5989b41c444e904093742c5e96118a4646aa4a21629a4a45c99641c888d5474414e3)
(k 8 20 0x1aa2229185b9d24145f90716610e23c598cf1ae899431ce11a2dc4d9c623a4ec82943166444838e30cf1aa23252a2665888843a261ae588a129213e68855a7623a30d592822dc73a161ba30c2dce917e41c5986288f16633c6ba26186a99431ce24a66ce30c31362dc71888a8625232452917464cb0b31130fa888711624a41f54918a3746888294a19e8c94123a2dc73a16de8738c32462ac284929c614a8c871a861563a4a18e74ec3a4930cf1ae2cc4d90528639d2b08d1864645c8d71362dc445431c6658659131134949794329230c738b728241c48c4f88c956474a9a223550b0641868995f2762dca19231ce38c2cc718e726c374719191d2558888a52322e46b89b2622dc35d431c66584a50d2b22b2928dd2325b44651d0ab5242cca11265045b8e742d9f))
(br 135
(k 8 28 0x9b32c5b867a5648c9a8b32321363a4738c344c44c618871ba3a4738d716e3d84148bb4a5e4a993525e6ec9b89f19248c59a860d74a49b8d527630c6e8e942c32c4d8c326a2dc39c5fa4646430c598e91ce8986592b22e2cc978e7246a189b90523a39c5b9191aa30c6e8e942c1908d0e93145b95324a48c33d2b26a26a599190c31962cc748e744c32d431191ae4dca98c51a24ec6e8d51d285b0222e20c8f9370a64bc898b316e1bca98c526a26c8e8e710e27c26e59a16196b58659860de30c418872a63a53b0cf11a4ac6e8d711221c5f8e70722dc4d93513e42c979531863d89590b1d24d46e926226918658c316e24c74956578e3)
(k 7 32 0x15e19e2945396d16e558d526a4f4418932d647c8b95b0ab22e9593b1ba3a415e67a1a2224654329e2e4989131132fc4450512316e3545c8e930c4a49593723e53c89861a622dc44d0714150c24c9494323e30d050b72fccb1251962ac5b8a138c2f4898dd10b31464889a2e41c5f8899aa1aea98e907d1ba324588d5434354b911d14a4c45c8dd24c8286b91109944c6a8bf29a54c9192f16e3a4c3061a2e41c829c69f8e7))))
(br 21
(br 109
(k 1 0 0x0)
(br 135
(br 113
(k 1 0 0x0)
(br 87
(k 6 22 0x9893b13e2945f8e716e1aca98dd2464d43d8930cb15624c4f8a50f66189b0cb1dc32d190cf1ce598898c31664bca989f12648c73a8628622e658b724639d2b11d1ae2ac618932763a50b)
(k 8 20 0x12559c2ac748dd20e47d3b13e54cc596b26a2cc918658c31d235473a261964ec5995325e48c73a5619e32c498d51863a46ea161863149188f18f2464d87709b59c48d170c34d43a493135226cb88f9661868c8b3865a2e56c3b89f25e48ca98b31cea184d8b31ce2dd2b0e712654c5b85324630c748dd42c4f10b1ba3a45f8b91ae1362cc5c8d730c73898831a7650c9590b0cf35ccb1fc2766594313b30c9a8b324619e2cc33cd718639d1310516e2c45e8e74ac24c5993527630c6a8e91ba8586a8b31921ae8586b90e1ae6785129a4c45b8dd0d52162cc5594a20a354b90ab48c738888859ae2646292f16e6189e19e4746b90b1ba156528b90cb4142ad231ce2222acb59532463542cd1316e42c979863fb0218a44c838cb1d244430d350e924c39cb30d746426c6191125e48c598e750c26c598e716e958bb8e727627c5b8532463a4618dd42c19)))
(br 171
(br 115
(k 1 0 0x0)
(br 87
(k 6 25 0x51c9b9432c245c8987b25e2b48893526248c2b4b723e2c4498658951324149192f22261888936374444e90cb19e2cc629351074dc499234942cc6197e1294ec8990b0cf2cc6ea1a1252ace3)
(br 63
(k 7 19 0x464cb18a374929071072cc41d1315a3a42fd1106891314a859052463a48b8dd4a4474528ad1d26a84d8dd43442c6e8e916644c5f8659ae11932c8f8c529a2944f92f1d235cc36f4196598e920e4c45f84da9a45c828cf16e2944dcd709b4346e86b8dd48d811130fa718658c32562ccb9)
(br 113
(k 2 2 0x2944a513)
(br 39
(k 8 22 0x2166593513650c6e84199e27ca98bf0ab48c4ec6e9262dc2cc8991d4ac35458a621ae3545f87113e2ccb90b91194a48289929a2dc6a8c51d261832d3b21623c9a94329a1ec6e84199e27c5f855a4623a2cc5f8dd24c3a4b70cb2264752b0d51629884d94318a2ccb90b32162dc918bf1aa2048294d14a33cc36f44ec6b8cf25e4d42ac3ba161ae3d8858c923c4f8bf0ab48c4946e9261d25b8b091323a9585b8b14c44146a97219642c82840a222dc4c8c51d26183219644c7491120a53c8b8438cf4ec5b92f26a4c45f85f865a3a2cc989134ac2ad231051aa5c84a91916e42c828e930d81)
(k 7 18 0x5588599e2cc988b92262fc44c7489f30c464678899564c4868b309b17c30c8305f41c26d370b747c30cbf32c19e858b31d229ca793117244c5f8898e913e6188c92b1d244c8695b1564c444cb315f17c30c8310b41c26d370b747c30cbf32dbd0ad2223448f9131aa41c6e88c9d216692849a1a1865f89492b29e49489847a6e16e8f8bf32d81))))))
(br 87
(k 6 22 0x8ba2654c5991f2c250ccb25e27c4d8678f62a65b86a9531ba55897a4624c4c4888a516e354a692330c444e90ac8931566787d29a6a4628b923258498a4a1621aa6197e20e718e7)
(k 8 29 0x2948e8dd0ab2cc2fd2307d14a5b48e8c52326b8658b74c44dc2f8b32464bc5f89f30c35441d052e47388692b1d24a4465250c32e48e8e72462da222988a50fa2e44451d0cf45c6a8e744c44c618b126a3448389316627c3e91d1ba39d0b6f430ce305999633c8b92f25651ca695328648c4f8a717e2dc3e93b1ba27644c6e8b329427c42c899562fc4d92318a6b86a8b14c444ca192325e2cc858b71d2618618d525e27c5997221629459888a3a19e35c55a26166324678d54ac2ccbf16e23a498dd0ab48c2dc58a6223232ca194d0ba21a388d516e3a4c30cb1aa4bc928ad1665c8320cb1ae9585291d42c444b317e129444b088127a35455a262162cd430cb4c41ae55a461965c826c59a2648c82891a162dc7494d14a61b7a14a18c618b738c7389e0cf08732d1323a26c474e317e12a2fc4d89f1c6294978b31d2618444c3166294839ae1962cc5597239c7f)))))
(br 109
(k 1 0 0x0)
(br 63
(k 8 23 0x5644346924a444ca919141129444749251aa2847d0d74141ae8c94a1ba7186589b1ba35c5992f2523167192b4c44348b92f22241c5b8c5192414918e314a8e8618d52e429c5986f13e24c348b714a4ec8e8199ae2fc2fc6b936196a986e8d720c2cc65a6248c474e305594f22e4ec4aa264bc9b91d20a1968588baa618a918e330c32c629192e52d1ce2561942c50d102354478dd06596623ccf0d71ec32c9314e1bc32ce30cb2161029d96e1d21368993d16e45c568c521a374718a520a5586189514e2b4838b7256136498b32fc38c55a46186354b91ce19e2cc32cd710e4bc8b8ab1723244f8b714a39c474888d51664bc2cd1330ca984dccb1aa196598d11d23750b07b156918e343d81)
(br 39
(br 135
(k 7 22 0x6b8c316e41c4989b1d244444d231ce16e2766193122e2cc5c85b8e222e6291323a658a18b70ab494888d51ba3a50b09d996196958870a656c4194330633c598d71ce276434c323a4d432c618b31d239d130d7186a9832d370934a4a98b71a2354748dd42c35455a46c08e3)
(k 8 23 0x2dc679532461623745b8e92ac2cc930de4c45c8a71062fc4c43e86527a3145b8d51723a4c30ab15530c6794310b354388c911d2be5b86498a47c26cbf32c11e898629ae26c8b8d516e21aa186f2a629c4189317e132286868e916e354c312b2aa4dc7492528622650c4d84d27a2b51908347c26cbf32c191130b742c44cb31ae48c136418e91aa2dcc309b1665f8a191918b57c6b90722658426d3713b20c8f86a97e65b0209b56c494ab1864bce30cb0e94ec958a1a0a2329291d1192863a46eaa615624c26cb31863750b08ea56418468d71ba2245689514e23c6a8bf08d33c5e8c521628468a2611135c4990748c374619c61aa414b90cb22230c7492911949445cb906518a8e8949612864d4628d1142898a694354c18a4c8c309b32c838b723a3746aa1618635d230ab24671b7a968e7))
(k 8 21 0x1664a4a093b11335cac8c920a3749b855a464c45c8bf0991134345b8d51723a4c30b71aa2768e8e92da5048b9070cf42c649960d74144bcc31d24a44c52510747424c314b313627c5b8dd42c1d2888cf1622844791f18a166688a717e10e6a88892a89835cab48c35450d052e52d1ce21a26c478ab16e374838d51d24c45c8a710d12f35c5c8e930c2ccbf0bf11d44c7492b26e41c4ad0b32c7386593125619e4194319221c598e71ae1ae6186aa3a26eb5935246162354264c31d239d1311916e4d4629072862fc41aa623225e9495326e30c2b8dd1aa3a50b43d8112f13650ce3))))))
(br 45
(br 213
(br 109
(k 1 0 0x0)
(br 150
(br 36
(k 8 24 0x6b8b31cea18c32762ac494629351863a44c5110d550c73a2622630c30c8914a50ca690712654c6e8e742c1aa33c6ba261ec4acb30b31963b8a713e5044993b16e2328e867a622e40d2355132fc738465130c542c9d8390bf3545b9410f62f4564e930c190ad1ae30c6e8c51ce91835ccb25221c8e8a19864ec558b591120e3a49286aa8639d130b328644c9aa462261ae678629862dca091d1ba39d0b6f432c6193b256314748b0a4a27642d052e218650d4910b2ac2866b8d11728c93106f10624c388a70ee26c5f853a86314598e744c2cc618e748d9f1251125c4e3)
(br 216
(k 8 23 0x9d8cb2160c52ac8ca261c6a9855a4627c38c32ca513254c9193b12627c4a8c51d2618718dd26233c6589891944c4f89511921a33c5b89511d3147498618627c22513104370cf0ab136658b70ab14a8e89f0cb2263a471986cf8658e31aa5f86186a97e344748dd1a41aa6197239c32c8587b24a2f46e9072466b85591120e4345c8e71c6598445432162846293b23a29c1f4ad06534445d310ab1a42ac5b8659864388297219642c5e90735c6e8e70e7142598494ab1723546e93548c354929c61662dc839d2de84d8b32262b2928e91723552b)
(br 21
(k 7 19 0xab0d538c658464cf16229d130cb50caf89f0e348c3a4628e330c3a4354e319626a3551313e1c63a4c30cf18629c719660c8294cf23a57c5b93b10738c4f871a46196a188c8c51c63a4c36f421c21ccb0be1f45b8a50c348c30ce31311864eca393726c2cc67a561b82851315a344588dd42c44c6191911e2046a89f12a5f8568e916e33c5291d1ba3486197239c4442f50724a4bc9d9231112b4d7)
(k 8 25 0x4ec9586e9562fc598e920a2dc2945ba3a232226749050cb42cc31192e42cc6187750c2ac61a4639c284929c60bf2328995f2161563545293132c3549d8c2a166188c97222246474949262a18558c348c738928d538ddb13b19e32c9599d0a62cc8c88c8ab44c4a84d88713e314748a516e204719862324c43e8e31aa314bf0c512a21ca791d14a374568d219630cb91ce1b8888b5a3a5649d88595a4bc3d8d52625348f92b1ba19e8386192626e598889d220e4ecb71371729286e91d23e53c5c93121c2cc61a4639c20e989c6cf8889432c217a839250c34bc4452309f2b4d7))))
(br 162
(k 8 25 0x6a8d71532be659371d2434738cf0e92ac6e89196622248c928e91aa22ea196d18a37473a2612333c828d52da2dd0711908ca4a88839256564a48bd09b2b4b88b12821126294d0a21ec918931d237473a1624a44c8390538c24a899432163145f8a192f142474889190cf494cb0859964386196e4ec44c8592608f33c584b713e2f45f91f0f623a598c5286838828c326c24c61a4620e748dd11d11d41c6e90538c4146a92314a5c82c4c31112945e9070f623c5585995a6b8e70ac276888a9996434498e724a33c4a4b31564dc748dd1231968388c8cb11e2c45e89b1d235445d432da3146e8e744c5c49285ba32164a48a49592845894129a24c568e91ba39d0b11318a2245896138c49)
(k 8 23 0x4645b95f2162e4a48e92b24a44654112547432cc918b1965985f8cb26235d070bf41432c859134ac6e84751320e41485a6e18635c6e8b91aa9185853124a4a4829c6216216898899d250cb0898a1a1ae44d371ba1ae2dca092f1aa375230c34144dc8291324a374e31411ba46464859a464c45f9054ac3a46a9052e5b11ce22242c9594310b4dc6a8bf2fa1aeaf9291554ec4ecc912b50442d071112cc6e83451148c7486a8d719633d251ce17e42d050659862945b8dd38c49))))
(br 159
(br 109
(k 1 0 0x0)
(br 186
(k 6 15 0x12f2223a492923196464958a19192cc32d0711d08f44492888a6a4ec5e89915a41c7494944c30c6ba0a1862269d91d20a48c6e8e742c2946e92320a284e3)
(br 216
(k 7 27 0x8b8d11d23749b90d1964642cca1a56196838678bf18620c4c8b926e54cad96d21a314bf9430b9464ac9612922b49593b1d21aa83a2617e4ed050ab29a524a092f2564a49b89324650c8e88c9863a46e8e742c4148b91324a374e3)
(br 231
(k 8 30 0x10d1ce35c928cb16622291865a324742cd2b29214744451d252324749195927652474a262468284bcb31964dca991920a838898c312654c919352762c4b88c51a23a46e8e742c32c9d9c61661965287490e26c5c89f14e4d4444d72d6226918658e92dc9d8899261568284350b17235c628b71d2618898e920a48caf8a7216a98899352fc222658c30c3464a494d1d256430d0550c73883961226494e36dc50c8c8a128e414b59712925045ad612b64a450d1f2464bc9d8c50d52b4a690716e22633c5c4c31ba858888b71aa4bc538b91baa98599232264ec5fa562227488e9231ae26c5c8b7494738a99372462ac5f8c327671b3e15f21630d112923a4ac92f2522168e9410bf4ec4ecb713b294474898bf4ac6e86ea4618632cb905598632c478b117a41cd71ce15642d050c314a26ca193538d81)
(k 8 23 0x2325349290716632cb09432b244c2869284a91a1a45291d2762325b8226969964ec5ea16232a09594444a4e914117e3148c8d117239c829615245b49a9192864dc598e74c432c6e93b38c4c48f95b26e4344d8e90e94ec5c91d14e33c5f90710d4ac136af86191a4d4498cf111464628a717e898e710d17e8282dca51ba2fc6192538c33c558930a530ca08e91ba39d0b6dc4448586298623230c6a9372562e4b6a8620ea4895ab6186a9888ab222e5f9310bf4ec30c839261860e26790715a355130b3196928929d239c35c85a0a22641c6e90538d9f)))))
(br 150
(br 195
(k 7 17 0x276434a191111748c678dd12b2cc4c44c4a1a22584a48e925212633d1944c2cc65a0e2da7189b8a3a2254c948d525e374a0a1622e4ec869111ba33c9184d96624632d07119166222618e914332cac94f27a17e39c6593623aa486a8c31c5130cb13624c4f8cf1864bc6e94142c4c4508d126a628a19c6248db)
(k 8 24 0x2d611a4ac8c99656c59cb31672ac4149b11954c31889afa2869d88ea462264148e9231ba9a8a18e920e6288690528445c738d519633d251232dc5c4e30cb1ae59ca092b1a224c738b711345ca9a1624a50c7491922248c6e8b31231968387493b24a4c49e88c91150ca48c544c284989c61ae50c919132a62dcac93b1ba39d0b6c44749590d19e4446e92316624632d070e911d5244693127a09b4448ca8617e9d86a8c31c462a260c530c4ad132b24ec4995316e37473a162e27189236c50c618e9232444445231ba2cc32c91a0e0d757c658cf26a23c5f91f27a39c6e8b6ab626a8b88e98a13b59d070cb19ea7a2624a4c4509c636c4ec56d0d29a31450949162504838d12a624c6e8e742db7))
(br 195
(k 7 21 0x86865a22414a997711748c30c5109b2fc738cf1ba21a4bcb30cb11148c2e51918a26c4789926e2c2568dd1d239d130b31968386792326e4d49592f2523a46ea161232dca18c338c32c5f8e920a42c4f8c523a2ac5b8dd1192e42ad231ce1566b84c87b25e2dc6a94d1d2618858c32768685f8a516e30c2f8b32623747393618a24aa19c6248db)
(br 219
(k 8 25 0x92891a22354748e714332c25465a6237447c8c9660cf246af91911e2649b84695a374748e744c48c33cb3196838ad8c309f48ca690714a24c748dd1ce8588289b23a3149a85f27630ce31b611241c988b32b61bc464cf0ee2264793513e29c5b861a461965f8529191723145393b16e958678c31aa2dc748dd24a4148ead61660ca618919566b8618cb1d22b4478b7156196898bf1ba4d874862986374528d742c2dc50ccb1562464d8b3186718e71b615874865a0a36c718a71172fc38d1311353c4dd1f0658e9262618ad1421f4528b91342fd290c317e186b09311b68c8829a215a2cc2fcc323a678659131662fc988b91c6478588529962866193b1562b4d711914a648888d12e22c4be8bd262354a492514338c2c50d15aaa8869ba39c374748e71662fc718db50449)
(k 7 25 0x51c44c67abe4dc7394123e65cb69051256841ed770a519e9d867a2e22e628748c55343a46b8872462b53510d37433c4d96d23231482a0e19648cb71132b6294919072a624c748dd1ce858598ab12532c5ba6220a1f426ca10be2cc619c623244450ccb1d243447cb31ba19e32d070c3136294504d71ba39d0b0a1996988989c61aa32c7190b19e4d45292319130cb087493b4dc2cc559ae37473a26248db))))))
(br 109
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 150
(br 27
(k 6 20 0x8291d27627c558d71362fc5b889986256a68a6a623744745050b2cc41d231292b442c41ccf17e57c918cb2fa5648e88396e8888c9d22b2444b094d18a26c8c8b70b935525149142494e3)
(br 63
(k 6 13 0x8f90e2948e8dd1722fc4a48287b21a6b850ccb1324d46292f16e618888ad13e4d88c9d21ae2e44da4a29a494e3)
(k 8 23 0x3e8d72b21ae3485f9865344d8dd0c348c5346a96d0fa50462a622224c45593d142374a50cb2223545b90747432c618d141430c6e9c62b2584898409a22c4a08a127627c5b86a8c547432c6a8c91a22c49789f2462086597e1624749b87118a27c6aa6223a718868cb17e26c718b31d261b7a186354b90d719e30c44cab0f64ec6a8bf1ba2268389b0c32dc4bd5311d13542cb310748c5688991725e54c9182fcc34ecbe95923a2dd110dd2327486b8b949430c528dd38c4148e8c31ae1ec4d95b1562829d84aa9a232988dd12921659855a462b445c8391326a4648e8b74443748c9d20d75645894d1aa4ec4d8b949426c828dd38dbd08594a30c8990d1132acad8839364c46e88591d2cc41d230d15342dcad04da8657c464a51134d4ac91d16e8888c9d21ae2f45894d27626c5ca4a142374e30644f)))
(br 162
(k 7 28 0xab48c4dd1333c5548c93130c4994129a45c8f8c914e314688b713b2fc21a89ab611333c8f0b0966958b91133542cc2ee5999e83830d1126c3145c8c33a411e6b8d51a24ac83a0a29a4948892f15345c619372c250c4d8e908947c42ca9a0e1aa98885898a524dc8695923a8999637424a839051421745e89b23a374e3)
(br 134
(k 4 10 0x6591d1ae4ec5f8b915644c4d8dd)
(br 12
(k 7 21 0x10735c658b922630c8f865a622223586297e226ad84c8899869d88596e2264d8599d237444c6e9c621647474a561ae48c588b71c657c8e9371362e525085a0a4dc2dca1a3238c6e88ca2620a38d070cb1c432cb30b71132348f10726c568e910b22630c5b8e944417a598e30fa4749b89b1729286e26a28448ca1a3244c3151d29219e98961119504464898c3444196858b317231507136166748629c6374af)
(k 8 27 0x232989350e24a442d712923446e8b12c2196a089b0dd3a41ae3d87116650c478d523e29c5694116e41c6889b1d2888858ab2222fc61a0a18a50c978b726a414a492538c48c4dd0b2562c4b09352224f4628d126245c9d91f1d237444474a2612f42c6594323245c6289b1722dd250632267188588599650c464b91aa4d46283e9362824c88f07b0d51f46297e23aa68559191344153d0c320e3548d17a2b44ecb70b33a46e8618dd38c48c588d523a26c9b8e31729289e1721ac4a4cb0f623a35c61a161568b86b8b94ac6e8618cb15a27c9b1073a444c6e9c63fb7a23a23a658d71862569895b2762ac6e8b0a2608744c5b8b949430c9b1412162cc42cab2be4d45ba221667484c4a5186374e30dc32c8588ca224bc508a710b3145b8ad0b73446a8b926226e1aa67a0e1069d86192637432c9b1193a43748290738c30c718cb2fc2cc748c326238c9f0a099624c748dd45caf))))))))))))
(br 87
(br 153
(br 98
(k 6 19 0x1968b8a6a1611a6188c9d222e5c88e97a5844a8dd17e2b49289591915a4948594223a48c83992232474b68b908d4c50d13144c688e7)
(br 115
(k 1 0 0x0)
(br 91
(k 7 23 0xab11a29429456c5295a4d5190a51aa838930a142c5cd2b0e9504142989b62e62ac5094d0cb41c74a8a13124a658cf21e27c4994d102196968994742568389313e18c8888123a23c5292929a828529a221e196838db2e436d2308d2c424650882aae718829ba10661823d190a14142e94d2c22045891124630c3e99220e38c6e87b10e36cbd)
(br 77
(k 6 21 0x748d70d71421325688d08d3a4408bd33c18e4692d26e474478892822ad310889966d86ba461d25c8678db41433c889051052f433cc721a23d0705599e234b1107196718749ba0fa2546e9a215a5982be88a2632cbf)
(k 8 35 0x328751493243e8810832b41965f8cf254528388de48c524a10a50952844188913e48c6b8390c919e8389324a23c74824c4a99e294358d724611c6595a2fd190e94ec1c4e31310c34d4db0cb14a5349187b072354588991ae38c749560cb26a1bc4187b0c6444408c333c4ed0f10710d32cc9096a1a478839aa1064994d24619620cd71621962844c9560cb43ce904ca92344a09430cb30c6a93516282a1616630c558891b638c7497a1c66e84c4a29592564dc4a90b3544b5071122526788126a554a49411d24640e4a10a11d28e8508cf414918444cb14241c978e91124648e94e23224c25450a0a474254ab24618ca513e08332cd70e92f432c4794d1323549b955142524638bf2e25649199219612a8c8e912644ca489913e2f4c3085a22264618879d2588509311866d8869ba0a132c6d8bd38c8d0e922632cb9)))))
(br 135
(br 177
(k 8 35 0x1d230ca39491724f49b8d512f4147385ba5226c31ccf10d27cad874863474355250c914a8c898ace19633c7713b45c26c930cb18659832d3b2ac27620a3199645c9291916639d2b0559ae22268a6a18639c8e98a3744449598b29e51c9e8c91024dc6a90d20a17e2dc4d91911123a4199631492a0e1ae2ac2dd1117e41c6aa4625648c8c93b10630d53067935494b68c52623a4a19191ce8986b86ba865048b9470a553c9d94d0cb47448cc52a635433ce9186858e316b276136918c31c62ccdb)
(br 189
(k 7 29 0xad9d253c498b926a1ac53d3b2864948f87498a3249b8dd166344344c31ce2fc82894a1a24a23267a5608f2ac679ae19e4c4a0919102344888b7143264828b9a3a222ad82fa9e314564a50512e420c890b741c59859905222648a19ae2764ad6b13b2622cc8888914a2628c96b30ccb1371070cb4a53b2b6276a991f256314a193527a48c4d48ea4a39d130b708118e658ad25e4146a9292224ec4ece91a228261a1638c4ec498b32b638cdb)
(br 201
(k 8 34 0x234464e92563444d888a864bc6b883a0a3744483b94a21c588b917a1ac648509661665f895aa61369a89f07b24c73845ccb30c286659171d2374b70cb10535c7386f1263a461a1624a44c4d90748c2e4509b625632c868dd17e48c6b8e72262166198a2762646a8cb16e36c7495638c41c32d1326e47c11a26cc715632d3b09b5ac445230749054ec4c88f0a65ac3587b1362ac9196e24629c9326a1ce4749191130c32c30ccf46441c91aa603b41c6193e1563a5170cb1ce5349795316e35449a5620a2768893126a4bc3d9231ba41cad89b1cea186589b2562fc738c92cc2cc2ccd71561ae2cc931aa3a461a161660c6919b638c2b)
(br 195
(k 8 27 0x2dc4d8b312b32c678e72ee47c9796728e4dc4ed5f26a62cb58ab0cb30c56c55a461d232cb693528630c73a2620e3a46e8b324639cc50831d248c61a161863a4688c517e1d2838dd22248c5990b54c31c20ccb13b30cc5873a3217ea98d71362ac6e8b30ab4ac4ad3509b156918a19191724346e8d717e344598cb18639d130ab196354748c342c23a989071664d4568bd1ce374c50344eca19372e64a43598913b2dc4ecc30e746423d5331626c558b30b34ac4ac9da6a1362ad230d51d217ab6935286434658c31ce898468c90d5254569051122f4688b916248c32cc31c41066589329a3a461a1616e39c618bd192628922766d8e3)
(br 207
(k 8 26 0x11312f2866591713e2cc3d89315628647d3b14362c50d230b316ea98a1a5622244d350899962fc599862466d8898c31924ac738b91b68c8498419963a461a1611248c988e721a374c50ab0e72cc39d131861866a8a18b318644ccb0b711333c598dd3a442c658cf1ce30c5f8b32464d45bab215630c918932164951112b2466d8ac8b3222324658bf26e4150773c32c678dd14a2cc2cd2b1ae1ec8e8a1a761ac1989492662c3756b156166a993518613630d230cf1293a4928bd1865c46a8e744c32c498d52763a461a162624ecdb6c432c59829a5621c3d96b13e1acc58931561069d865b121669a8c30ab48c33c658949d22f4b88c326e354598e744c18a32c599434c4888bd2c234458858972388a98cb12627c9d8e9186858919b6248e3)
(br 219
(k 7 19 0x9b1a22ac748559ae2fc44c4da0e5dc6e8619134c42fd1713b2264185b90724695873966226464528b317e3248691124639d5b04d8a1226988cf2562545284a9865dc44889a0e2cc6490532c2ac658931d230d0b12b2466d8e3)
(k 8 29 0xad8b0a26196528899862b6a990b1265dca685c8ab48c39c9f0ab19639d2b0bf1ce4d85accb1d25349d9531262ac6199e1963245f92b1ce598919b63744ec8591f1b62166597f15659c50d2b1675844ed0d0c30b91cea1b16276d08b3943186b689d9235dc2c4559ae2864c5370cb51c3a4958db53c2f4618cb1a239d131231664dc5f93b54c4dc44d19262354b090d56c48c899412224ec6a8e90e954c2b54d33c6eb4a22230c6a8891322b44c4679d21ce3a4b308892b4c46b91323a2b685859aee658679372564145590b11239c9b12336c6eb3226248c958b323a44c94867a6e2864acb58c321697885a6a13733c91a8e1662954f1431d242d5307b17e9d832d1311348c7495617e2c2898b32761aa868e9216498678b318648c9590d5344ecdb1bac08ad889a765849b92b21a2fc64905196838e3)))))))
(br 150
(br 189
(k 7 31 0x262464355071294346e8e712335c9b91f0ab4144c49292923e4bc9b89b166414a19110b7166414b9a0e6585f8b114e4d48e9191363444c8892b6204528e909933c8388ea6e24a508d716623c1312fd114345c8c51292f46e8e744c41c98891a22374e314313b48cdb04a8c332c9195b11e4d4599192a62768988ca3a2329493711d5244ed6116239c132678c517a344d712b5050b)
(br 201
(k 8 35 0x21648c6184458f44c26c7713b23e658748a795648c498659868b8918c32fc41c65ace1964648592504d9968992326a24c74a5619e1aa858bf25e54c4f8b7246a185088e9922e4b306b11154c929c62466d8e7094a764448c96b2b60cf2acb58c323e2c45e8d11723145f8ad0d620c9a87b2b6899051315346e889a0e0ab4452311f27c1ae6591716e4bc8f94d26248c6eaa621a2d6619260c942cb308895a19e658b316e27c9b0a1a0a5cc8b9352622dc5951917e1ec918ad10b24d2b0a120e4c46e8b33a432c2f4ab1d26a4988b30ab1665f871172344b091918a928ad8cb136718919b639c2b)
(br 195
(k 8 24 0x13521632ca196112f434474738dd26ca4889a5216e20d1911317e3445b89f30c2dc5590b11aa988889b2cc3748393b142354e90989422f45f8e72322e52509b8c35b4a691d16e4a4918b91ba388284e920e4948890510750c868618e94ec35c658b317e2bea19610cf464444d121a4944749196126c73a2621a4dc9492f27624c919531aa2ad0b73c26e2a674a3a4349298a1d233c568a71ae4a4a98d117219686889a4620e648dd20a1365f8e70bd19239cb30d111a12a748b730c4349b92925e4ec499232a635455a1617e30c658c916648c948891ba388839251d232c6498a248a99c624639cdb)
(k 7 19 0x1963a48c9111ba2cc33c50d3126a3144355b1ce3751311916632d070c319e2b46b8e742c344628a115a45c4c8dd1ce2cd2311316d33c6b9311ba48c7387396629c9b0cb2226d8508b90d548c739194942b6b69c61aa30c629071663245c8a197e37441d050bf16e928628bf256868918b31566b88990b21a2fc6e8b326c42c8991f0d54acc5885a6e59c47d0513143453d0710d2cc42d29172658e71432466d85b93538db7))))
(br 171
(br 115
(k 1 0 0x0)
(br 189
(br 195
(k 7 25 0x2aa48c19b42ccb25229c5c8b34644c91f1494ac5f8588c344c2f46590d2b43248f065a1a6a8b713b2468388993619e32c9593b29a41ce90ab38c48cdb08e99630c8f8db1c6828898e937444ca18b72aa32c958b326e5244d8e31b646525)
(br 30
(k 7 25 0xb325641c9b89b19e30c628b706b38c6592f26a16e30d0b06ba2255888a822468b88e99213742c4dcbf256868e90cb2564a48f93d25e27c5693526250c919110ad24c32c9b10723c2b4e90c544c5f9251728c8919b61ae4346d91f232444294c315341c71a0a2263a4dd)
(br 210
(k 7 22 0x186136898e314226e85885a6a4f4a08db2561a22e5290ab45c44c4691f22e5b46294927a4d4658c31c64aca09372fc474c91d226e36c589111928689b91d27a47ca38c8a564c45cd430ad48c2acd717e186899251728c84ec4a51d32ca191f25624c9191118636c71a0a1c63a4dd)
(k 8 21 0x2a648d0b27641c6487b1362568689197e13b48d130cf216325371ba216828858bf1922ac8298625242c50d051d230c53d191194c45f885a0e2328985ba4a6586e8ab20a1ace312b0ab0d12cd2328226c4a4559d21365f85f89887d1a22948ca46898598c94dc6e885a0a1aa2cc7489916e414c31532822cc9d8e90832764a50530647c2cd251861056154322631e44caca62658388a119647c359c6de88885997a166648ab1323545b941119156748b9a1a0992cd371ba1ae42d050e917e3245590530c4749593b1d21d253529186232988bf23e23289882a8616e929961ba1ac508ab38db11b623223295841a0e0f68886898620e7485652b286868464b3106494494ab22e24c32d0528234441d3b13553c5b8c31d2858829b615632c359c626e18e38c5fa46465130e937581))))
(br 195
(k 1 0 0x0)
(br 15
(k 1 0 0x0)
(br 201
(k 8 26 0xcb13750cc190b25e1a249907056a325985997e48c2cd1111930c35461a263742ac6e9d212333c6a90b4944648e90d1aa2b432d1726a4bc42c9317e1ec989110ab48c42cc323e21a444b313b24653c9e93141c2ac30d1921a284ad8b320e898dd0ab1ba748355131962cc6b8cf09342c8ca4a1585f888956374e310b10b2cc498ab16e4bc9a93d22e444928bf0b32e41bc55a461968f93111f30c30c6aa26256748dd0ab196192599131ba868b59130bf32c24a89956504838b3119324508679d22269b86a8cf192868dd0cf0cb4ec618dd41432c1f5232862b6898509663a4414d10b330c17d1742c2b0159564a49791f20e41444c6b38c3d09194d19e8288f2825acdb)
(k 8 26 0x24a888d517232cb0931136314354bf1075049e861a52222718b71114d444471abe23a6488e849992868e9064a0e25e658e918a4c46b853a1a1868986597e2e51910b19248c559411d28b8db0cf0cb294918bf1ae59ca189b22221a5584da0e24671a0a15a3a4dd123055a469286197e504314e316e2469a84950b26a2dc9e91f13630d5f11d45c6d88e9923a444464a1a18a196558c911e41c748b71112b45ca3223219e958db17227635d230c350c4ad071c6828898e9375a5))))))
(br 177
(br 36
(k 8 27 0x828cf0cb2848689317a45c6191317e53446531166276888e30a136c4644d8b316e30d2312f16b2348594d17a444618b70d74d4718e92ac2f44a8e916e2b4414991425048c87d1945048c8a7246494328b916620c5f8b11d22b4444d121a285550bf232628ac911282648719ba2820a3942828a5105464cb10b5dc4493122e26e898bd29a20a6189310b09b33c61a462265f8979311aa294678c3131314a68e92ac20cb30cb21633c598c53246e86e90538c2e6959b60f82accf0899568c8b91aa24a9b88897a30c748db22e2268688588399630ca194d1b68289586aa162dc9892310b2b4538c31622e4284d118a3a48990d554414e30a12cc32c958ab186314c90e337438cad8dd26241cbf16c7388e90710b48c888418c3464504bd1113445f8618db45c4449b8bf5542645fa1a14122e24c6317e0cca685324617e6186b95636c71a0a1d26e85f8cf29a3145095922e4a4498ab16648c6e99239d87)
(br 21
(br 115
(k 1 0 0x0)
(br 45
(k 6 18 0x2462ac5b8658b7464a1889a6e1565e85e96630c7489b9c636c5f86da2e1b64650d1772760fa2650b1862fc4d8db1c6828658b9a562fc629233243a4dd)
(br 15
(k 8 23 0x8594d19e50d0517e30c26e61a322269189d91725e53cab0bf2cc32c598a519e648869ba226444e31190cf4ac7492523e26c989372262fc33d230e916e3d8a189f30c33d170e921a598869ba24a4443b9c6b78959b62262848c9431b64dc7490715f142658bf0bf43432c2fd0719e17e618ab1b6828869ba23a444829c623a4446291917e598224cb21a2f45894114a33c6e992db889855a324dc2849b17a2cc618bf14138c748db0bf1b6315170bf4342766592b29a3443289926a2c45e87b2ee2fc918659862ac6d8e34142ccad92329a648749bade85f85ba6241caa91d25e4ec8294d0bf5046788f8bf20e9186587726c20ad797f1369585f9662267187191315a30d3712b36c4445988919e48cc912b37599)
(k 6 22 0x2262cc32cd71c624a9b89197e30c748508c34642b45c8c514a2c4978c32861868c88c91a2ac9e8e31254dc74aaa36c2fc6d8c545c1329ba1a14a534918931362ac6d8e341433c4f4a510d2cc5f99221a38cdd))))
(br 195
(k 7 28 0x24c598c348c5588d12347433c6da6e216b69352863a448c618619068c88c88ca82aa8559112f45f8618db45c33c5fa1a0c62949e91f25e4449186b956524a18cf21a0cc6194d1622f4688b917e144498db1c6828749ba1122945992926e48c678dd126648e7)
(br 115
(k 1 0 0x0)
(br 45
(k 6 18 0x4dc928db2161729191125230c584888c31b68c88c8838ab444718b91d2aa8a097a10630cd117e1b68b8679194341aa9594d13633c918329a22f45c8bf1b638d050c319e2cca69233243a4dd)
(br 15
(k 8 25 0x16e3548ea462ac5c94319616e8c93718645c5f8a09c626e6d8e91251252fcbd0b117e868b09112ee48c6a833ccb35c5f94329a2f45c85112636c71a0a252464888cf2826488290d2826e89591926e51c2928e9114ec53523166434a78a491950c444d114e246618949232568f9170c3262498dd1c62463748ca2615674819523232928b59b6cf892892a2647c2dd1926e2cc619171252fc504e313736c74897919434354889770b72168392317a2e45f85129a36c71a0a196434a699220a434a09ba15620e4ad0524644c9b8bf10d1a23a4c30e926e4f8918bf4942fd670d50d520a6594224633c5f9921568b88691d2cc434dd1252227188b9b6b7b922824442dd192aa24c598c326e2845f8839c63a413b2da8399642c71a0a17e30d170cf17e4650d1112d66d84650d18a42cc912b37599)
(k 6 18 0x23a41c505231251568888591e282948b728645c50cbf0a11b68c857c628b729228523282465551d21b64650d0cf14a0fa6b8bd1b62e471a0a26e48ca68cf32443471923374444828bf14a374d1)))))))
(br 45
(br 213
(k 8 26 0x24a38c2cc558c31c64f4a093548c8f8678ab123284af9431728c88c97e24617e8c92f27a2e468a520c309348d110bf38c38d3d08d2ac9baaa17e4646291d45c7489791943430c33ccb10b41c71a0a25e21a6190b246648474c511d38c888a715a2cc6b8d11722165888e8e32f44449497e0b724c418b326e465250c30a1464a08b333c30c65a2e3a44bc8ca1a196186529a10a5344538bf29a2e4288e34142566592314a314c903450c749ba2263a4a694326e3245f8dd20a2a65048c91723e1d29493d25e56ca1850a62658858f61122ac44ca519e618618a117e5983d91916642cc588713228467a4a17a4145b8c3192374558991aa918a090720a374e30ac4145094322228630d170c324c5593b0ab35c20d37067a3242cb094326a2b4478e92aa2645c8d51622f486a26222598589432be4dc8c8c52fc0c6528b319e648629131663248591710b2b46aa4621a6e89287118a374e31246d8e7)
(k 8 29 0x294504d524a2865b8ad1c648c4f89321a2ac23c558e335c254c31052e438cdb0e321a2e4b10cf2cc748588a115a688468e92f42f4254d5142414719072fc4745552521a4647498a1964648f923324444558919c61aea08508ab4642ad5911950c15a8ca521868b85e88f1aa2dc6191714e3445c9261567488ca1a17232c41d0b18638c8fa0a36c25e6796620a2ac498e313647c9d9072fc256658b319e48cc973c45c749ba0d130c4d8e908f2ac44cd70d1232928559421865986e9921564ec9597e1423a4448a52865348388ca264c49289897e1125599626e48c5593b38c2acdb0ac226659110a54144188f1262c4918509a229c5e8ab17231448cad29a20a6a853d0b41c5982cc50d2b32cc91d217a465251ba20a5043e8dd38c38cdb11723e4ac9d8c915f354829371ba38c8397e248e7))
(br 189
(br 115
(k 1 0 0x0)
(br 195
(k 8 30 0xcb1922844d9412165249e8c3156434959371b61b67189191114e2fd071d2256216c18830ca32c5395526e36c7496d4944446585f9924ac479071d24946da3214332c5b8bf1aa47c838e3414262898c920e5244c50d26e36c4a4919c63a41aa918b72562f4b987117e2264a5550bf194b6a4a2222fa658c91b649474a3206332c6191f1b638d05034414749ba20a2b2509351622f4918a70ca314688b925217a5985e97e26e2c48329a256478ab15a3542ac65a4a19e4150712326c5b8569d22e26842ad112823a494a3a21a6e8559051ba264e311f36c49)
(br 15
(br 109
(k 2 2 0x50d17)
(br 36
(k 6 18 0x6588390b414a094d17e48c618ab2623a42fd250bf2163a4a189944420cb30c50a14644650d17a648919310d549454cb6a323a486a2621a6e8559051ba264e3)
(k 8 24 0x9190b132216388b918a19e2f5131192b42b52529a23c44cd516e142235071ba1567488294123230c7491125e54c9e852a5226e415430951425989b9414c42dd2532c444828a11ba7182f52325627c52941216166648a125e30c4c8d516e374749050d71d242cab1a911d2846a850b422ac528bf29a4c45b88894d4143545b8d141c2fd67119494cb1230e237441cc51427188c8c917e26c74859a4a232b38b709b4ec4bca11ba4144647493b2ac30c415592524648993117e22ea18e932c444828a11ba71b6e22630c8e89924a2228c8c91aa2dc509051ba3a435c7490b2ac564a096125249450d1111944c988bf0a52ac7499620e414558dd14271b7a0afa262cd112b62949590b1924bc324cf1aa2645b8a120e15a748dd20a1ae3a4859560a14648692526e414838509662328985597e658628891422cce36042b)))
(k 8 29 0x232262569591055048e8991aa17a9285f8bd1aa2dc4c855a0a504598c94442c465961262a488c891a262ac61a522866d89191d24a314e31193a43a4869ba2224348292514a374d11251aa33c5b96127a4d46191d25e5245093706b38c474cb1372ac445411b611348c7190b4a448d170cb3242fc64a1a3a43245256b1112b44796117e41c928e91728c82fcc30cf32c858b723e36c71a0a21a38cdd73c2cc6889911e41ca48b9142314b991727a4ac5b90b0b74946588595624a869372820bf0cb3251120e495191193a44ec6889916e4ac5c89b17e4dc3d9231aa50c344c315647d0510d37448c838c51ba7188b9b615834465a222b46290d27a5649588c9362cc3148c9922325088c9055244649b941246988658c905ea225f88329a26456a522ac2f52513b36c2fc829c615a748868e337449))))
(k 7 26 0x9b91f1250f6889351921928e953065a6e958e92522dc3a54114316e838a0a2e23e6d88591311a2b44f87725641ca4937166314a093127a4a4af8c922e4d471a4616e2344091d14a246649292262848381c8a3a464d4d795f1926785691d4dc444a0a2e2e46d8bf46430c6885b996126858db12338d0510521a6e8e7))))))))
(br 63
(br 177
(br 135
(k 7 21 0x23e4948c88896650c479371724746288c956354838dd0b70bd26ce90ad0c350d0d0b30b321a4d8ab11e29c5c8c517e35c528d5232898e709f9923145f8b71421864d89d9561125687716659c41d1325612a2fc26cad16e324cf13b42c414859ae658ac849a764c46193511a6d8e3)
(k 8 23 0x13715647c284e919250c6192f17e2268692511345c948db0c942c888898c525e42d2312335c32c918b92524945694f20e4749590b22636d191191a21726d8e323a35c85a0a1d2434dd0e31071aa8e891a2236c8b85299215a858e91a226e868509ae21a4a47197e0a542c919071a236c898e946435c8f84a9962646a888a0e196858db1c68287490d37448c83867a6e324858d11d218a868db0b935c48c8697e1a2324988a517244c6b8db4642c45e8b717e42c558db1c68288290d3742b062956226918c918636c858d11d2192868509ae14145c8390d2fc324889071a24946d9131d28c85090714147432c9b0a2344678a524644430cd70cb42c71a0a1d26e892a28e7))
(br 189
(br 162
(k 7 21 0x18688886a6221a6490b2821c68b9431b6282958e913b16e4dd251131c62cc41d0b17a4ac45ccf25e11324c718ad2fc9e88989b4a4a084da3e324494ab26a91835c2b4a52cc6594123a45c628a70a530c558569d24945c8db46432ca692325e4444ed070cb42c6a91f1b6828988e921a6e8e7)
(br 135
(k 7 21 0x2224a49190b24a1d2558a1a6e354648b914e2fc33d2b1071ae869050d52222dcc31ce2622dc568ab0c32e44c47b11341c30cb307d42c6b99615948ca99b60e933c194b30b32dc4f8d514e2265f86b0c52ac2aca512f4ac5c847a1a414534888b71a2618e70ad23a26c558b719256c958b913b4141f50b1ae65861931136444659b6c08e3)
(br 171
(k 8 32 0x48c26cbf12b2468c8c51722f45b8ab0e945c32c9ba765042948ea0a16644c748d142c48cdb0bd38c42c1f4cb3244444451316e32c8591923a33c9788b9d2324c31230a1494719372824348c9051966b8868e93743a4658ac8822645b8bd10230c2e8051121a46a8c512a2465684b4d720a48c8d11126a4a4b092332aaa88ba822ac9b8c910d37432c6b8b31c636c224c318a2dc648dd1f448c3e91346446430d051922ac718dd2942ac658b31b65c8898c317236c508e926e38c5592b0d525e86830d110ad4a51910d375310b916e264628bd1622cc61911282262234e90ab18a8c8629921724aca5475bd12317a32c1aa1bd132fc2b462a322465585fa2e2dc48cb928210e64867a0a222528838a099644c74a162466d8529c62323446d8cb16e42c978e930c2648c90719e5845688f21a2e49b9051966b8749bac08e7)
(k 7 29 0xb117a30c4c8a11921944091d1724dc8f9230c33544ed2f20a1aa5594d2562dc6e82fd232322dd2510b246838e70ad186186538ab16e142958679a2504445310b747c30cc932c294509351ba718b091f21a30cdb12912b2ac6a8dd3a42fc4d85298627c8f8d716646429c8f1232ac5b94d1ba2c244d071134ac464558dd3a42dc9b8b91aa928e70a1156254568b90b741c2e4b31ae31442cc932c5c49891124a7189888297230c888bd36d9f))))
(br 201
(br 207
(k 1 0 0x0)
(br 21
(br 115
(k 1 0 0x0)
(br 192
(br 135
(k 6 20 0x194858898ae27c4088f1aa11333cab2a62fc4652b11d2dc2aca50ab48c35c5fa1a22e5c84eccb4142e4888ab16227c528b318a50c5b8d125e4644650b30c4ec6193111a6d8e3)
(k 8 23 0x10514a8e8e328220a8c89b936142a185989b9428989d8cb1c62dcbf1132e44645f90514a958598a532441c30cd71c62e4cd92b48c3a4dd092a4642c719370b1474a68c926a4f4325290c545c42c88a821aa5c8839d217e3250d08d12a224508a517e325190e321632c4d91d156828749ba1e82b450a3220e8285596e2325f85fa4649444d0d0a138c648a51051865c8858c311133c528e335c35cdd1e421a64868a0a4945f883a322944acb92860c54748888ea4a2e51311948c2cc658c335c5845094138c44c9b90d1c64ac5b9194c43a4dd05f861a0a48d3b0872cc48cab065a76a79431073a4718718cb35c494918e326e3a48e91944c1868894123238cad92b4c43a4dd0f44d498883a3a354828a51ae4a4354b911323a35d0d1ba1ba7486a8cb1ae9286e98f20a718f29f88c8c324a4c4db))
(br 222
(k 8 21 0xcb18622e7492321614241c5c8c547419e4da1a2627189493708f196858b920e2cc868bf1c66b858855a62444354a124a41c918e30b915a41c958cb2325f89b9195b442c8f12347d130ad1d26e89d9b621622246486a2618647c948c522e2853b0e337474830d3b1ba828b9064a1a3a52b05c97e9285c9591ba4ac85a46262246264a12222c4649410ab3a482a3a16632c718c335c4ec829432562e44652321638c4647193721a8989d9922162dc838e91c64d4928c54742be8894123238c95a6215a3a4dd0f4414919b620e414678bf2523744d8ad21a35c6584651325e4a485923192888559d21aa32c6ba4a20e26c659c62626d8f29f88988e8b332c6893b192374988c50fa23a2ac4187d2dc2ac8594a2265f8599131966b8659721722ad23033ce918a4651328642c3a52f07b2949189889f14a6a8b912321635da711122e48d531191d25b98611e32c3d89b2867185e8ab36d2d)
(k 8 26 0x59859a3a142989411ae2fc5c93b11348c41c8d09da1648c9310b3246e9050b922647c5b90b1ae65889852a322fc5c88c95620a6a8589d2324c307b08d2ac659c621630c5f84d474a6e47c9291711d4642951144c474c9131504b59530c94ec2fc8c8b95546e885a0a2325648e8dd48c48c619ae23a0fa649231ba2fc82a562222cc4dccb1d254c95850a1626e9485fa1a28648c89a3214a648dd20a1922942acd5172344628b713235c978e930c3d0ab1362fc3e8c30d632ce30c320a3544d91319e2fc948dd21a35c65882865a3242ca0923192888559d21aa32c6ba4a0f61acc58cb0e2718f29f85c91918648cdb10b13726c628dd1ae2dc958c91722fc42d230ac99e2fd0d20a2221aaa18b7216264c30c32260ab44c8920e17c3b96716650c9588ea161326b9962a648c4d9b638d0f))))
(br 192
(k 8 27 0x10b16e226444ab29e1c65f8959924d49e92f25245c7485050b16e294618950cf41c294c946447498867a323250d1720b924c5588318638d051071061ac718ab17e47c3d92b48c3a4dd088a264d494888a861328592f0d545c42d5328226a9d83e87510e294629923a46e86190b4144c45c91d26e3552510b156375230919863248c8b32863a4a08899964ac435370cb2262e4528d725e838dd15b41444ca09191924146e92342c3d03d13632c5b94d38c4ac749110b34342347d0c324c4ad5511753c3548308c9865f95309b186a185589918634830d134ec45ce310d3245288c9ae2e44ac85a0a2166e87191326a374a190b48c794fc27a9189b2326d8e70cb23a2ac2ad2b0872cc2986328617a6b8a51ce28632c559862569a8a38aca7e4ac9e93111d3148c94326a2fc73a2654c2049b953156354688e91ba858858ab48c2ac48cc32322cc9a9b638d0f)
(br 115
(k 1 0 0x0)
(br 150
(k 7 17 0xb0895a1a4448b8dd12b2fc4acd711d1864384dcc354c528598d724a4646a8b714a4ac8391d1ba858958cb2e457c9a8889d24a45294923a15a8c8949a21863548e8a14c42f42cd1d3142ac0e4a114a41c6a86f17a2346ea162865ca262222fc4990748c4c46e92338c4ecdb)
(k 8 22 0x5593620c8b91115a19e8c8b10fa19e5f8b714a16e5c832d1d41444d2312336c474c90a538c2223d8cb1aa414294e312336c5e92f0d142c2cce930c48c8c90511e26e658e335c2b4749ba21a24aa4929105344649712c22268c9411d238c2cc628cb2e250474a3a2264dc868e32564653110d20a6e85f9131c630cd713136c4dc8293b2aa494a08a124619638cd710546438c868e911a4651313b3242845b8c32322f4888b31622945c8d71c6314829714742be8894123238c958db4c4414869ba1e8598e315632c4650b111344465290b949448c871d221632d0d0cb1866b89191915632c6a9592623a432ce31314351310b37448cdb1e53f))))))
(br 45
(br 237
(br 135
(br 113
(k 1 0 0x0)
(br 109
(k 3 5 0x23cb922220e6a8cb)
(br 159
(k 7 16 0x1131d22ccc5889aa62a6a18bf21a46444d2b0d74143750b11d18635c8999639c44c1923e8cf32c5f88990b30c3752311d21aa98619132465985c9134ac738618cb35c2cc5f8c30f65ac6e90b24db11591d24749d90d1254ac3a495a522be82855a321aa50d3512354c4744c5252c25c48c8bf44c39c9d8c342d81)
(br 195
(k 7 23 0x27c858c32a64ecbb92b0e924c35d230c35346e9070bf1ec2dc7487b156318a188599e4648f97720e4accb1ce25223c868c91724acb30bf45c47ca188914a39c6b9070c348c30cb30ab62c48c3b0f6286b38a78ee25e659170c354c39d190cb4ac2cc6b8e918632c958e744c54c948d51563a46ea16068658a19a330c5986aa46196b3861aa64648b891b162ac32d2b0b318632c958bf1ce898a99291aa2ac748dd42c49)
(k 8 26 0x23c558bd17e50c8593b10e29c5c8d7143117354c312318642cb71ce26250c9592f2ee42c8399616e30c738bf13e41c4acb324c41c7484d996186598d50fa1365088f13129c438a512b2e44acb70b322259d231ce16630c659ae2865f861a2e0b314e2ac529074dc5b95f25e51c4f97724621c6312322641c85aa613229455a760ab33c4786b94a30c3d889a0e27c4acb324db10cb23a4ec5c85990d30c529530c348c738958cb35c2f4748cb1aa2fc619611ce898919372a6354558e91ba85b3226e53c978a50f60ee6586312621c5392311154c4788997e39c5b86791f1ae42c5fa760c530c9190b27c32c899251ce958a994325648c5c966276474528dd45d8110d26e35c8888111e2948b9051561ba5b85b9aa166648b914e2fc44c5f8d118a2cc4d92f132618e7098a2642c6b8b92564bcbb90732db7)))))
(br 159
(k 7 21 0x748749352565549290b44c2ad1127638c6d8c91414bc2fca0a3e1868b86d91325e42d230b31962fc9b8d71c636d0711719223c868b72164ac1d4cb18a28444d2512a4bc5c9071b68c8888d523223e6d8ab25e4349b92b20e42d0510d1d26e8e7)
(br 195
(k 8 23 0x1ae50c919190c34344989b2a64ac6e865a0e2468b8aa925111464658ab26e3a4868dd44c232568e91ba85891917111624bc91318a474949c619644c85892a222469e8d125647c9a8e92525540d2568b914a285190ab4344448f8618fa2e44d92b2fc314718a51966487187d14a8b8888b717e2ac6592b19e42d050e31d26e81a216142898ab2221365f9170bf434648dd20a216a988990b14135c6ea461964ec414d516e42c4c8e930c4c4928c51ba718922566d8e7)
(br 207
(k 7 22 0x4bc56ccb15a354749250b317e32d0722e15f4448c91d2f25849b88c9d25246ea2610748c6596e1961266b8c91863a48b9531ba8586e90524671854cbf1c62346586f10630c55850a163248b885a823a44749ba1a15a234508c914332c5c8bf22e8c87193b1362ac6590d19e4ac85a0a1d26e81a0c348c5e9412522ac74891a221865f8c911f19642d050c318a2e55309345c6e8464cf1ba41d0d125262444e3091a223247190d172598922566d8e7)
(br 213
(k 8 23 0x20a4ac5f862a2609b14a89a322264649ba86276af8658e942c294599921d26e8898ab1c6918a191d18a264658d513138c858e930c444528d51d23145e85296e2225f895a1a3248b8b920a35e4dc5592338c2dc5c8e31a2314658e930c3a50b0b71d26e85617e474438b912b4145287b09bada7188c9054d44dc33ca117e2e4b313b57c32c74a161132cc71a4621632cc911317e354314b713232c4c4e32163a4c30e93740d13b11944c918bd29a2b44652523a31433c444b341c30c62a2e186858e905fa2642c59a1a374584989112827189223257c8584a98638c4793720a374659ae2326d8e7)
(k 8 26 0x1230cb1568894d0cf41c9790b10b4dc4454119245c4dc919c63a43245fa1a14a14a6188f16e3249591721a196858659ae2e51910d13616e7188f19633c9590b41443457d112163a4a08e310b2828391711120e4bc8b8c31c6918294c309b33c508c921632c3a4870cb35c5ca3228638c9194d1323548390b415cf0af97e4344353721650442ca0a0e45c50c20d0b16e2646293519245c618e348c7485688d14232c558bf22e2e51912312338c658cf25642d0503450c1751127a4d49591d32223438d1729a4bc445411961c68393712342c32c5b941284444c91d217e3250d0a518a284294c91728c8618d117e41c958cb21638d051242dc749ba1866d8e7))))))
(br 162
(k 8 28 0x13e568629562f49186894a2465884d8e307d48cb30e31962acb70e32765f82cc588bf33c528bd20a45d2b1052e42324d8cb42c1c48899211150c718b71323146590d2d61a29790b1d2618749ba19638c38ca51722322ad130b92fc2e462a4617e2e45b91d0e3414930b11d222665a160fa19e508a51962e4b310d1aa6486489920a32c979311aa38c11a62a2e42c749861d26e81a1a22844489514e2fc588bd11a4bc6a88716e2265291717241444c8b89b38c2cc71a4619638cc90bf11332c5b8d51c617e3151711126c7498615a3a50b0b71d26e85617a2868f95f2824dc97865a0a4ac918ad23a31426c65a0e18a8b889a163a42fc8990b15a2cd0d1ba2625045991d222718922624a48e84da3220c4793720a374659ae1866d8e7)
(br 109
(k 3 4 0x7385ca462cc4ecc3)
(br 150
(k 8 30 0x2f426cd71132ac5f8b727629e27e8994327a2dc2dc5ca32196ad8a50f647ca698621632d2b0bf1862646e8b724c23cb312922245c6e9d21362e4444bf49442c6b8dd1869189891124a718e70d71861369588c8c30bf41c6a9351723151311d2cc978628cb17e4646ea8613630c9b8dd3a42fc5b87b1aa42c5c8d725e928838dd18a9184d8cb1864c4e31ce11d252524a79312d64dc9d96744c9e9070e92848f874a2e324444bf28637430d050cb10b444b092f1aa41d0d11317a355250d52e442c6b8dd18a918e70dd192294e315326e584869314adb114312311e3544ca221665b8dd0b7166838889361669588595a39c42c5b89f98650c9595b20e2cc6b93132c4a4889171ba748658e722235c919191721726aa4a112294e3125bd)
(k 8 22 0x24a3a4a11ae434889232522ac444a51231962ad190b72e44ec85992374828a18b719642c4c8e930c28441d312c2494919c62162cc8c91710e2ac528b710b5049d8b90b348c648dd20a28623a6a96b25e2943d89916e3a4c309bac2504989c623a21a9d89ba163a492864a322324451314126e4348ca622e44645f8c920a9586b8e322e264858c548c3a4dd6c44444654317e534af92f1925047492b26e17e465071ba18650d050a115a3a4918dd42c504989c624b7a17e2c45688718a2825b8bd07d38c2848d0e32165589894a17e42c89a76216829231052e438c8594f32456c8993b15f354718990b932c8592f1d2618a19131c623c1eccf1966b8749bac08e7)))))
(br 115
(k 1 0 0x0)
(br 150
(k 8 23 0x9d91318626433c42d1d2324c44399620a4d8869ae19642cad10b48c2cc35cbf17a41c6486a9964d4af8d12464a459d192a6136be86ba3a1d45ba2222e57c9b8dd3a45b48594329a2dc2e4d5232928374a51427189d8c336c27c504b30d530c5592f11d2162cca192b0fa65883a461666b86193619e568be847a3232430d3b17a2fc44c9b15627c3a9172462dd111312c23543e9371ba7486a8bf0d52e44d8b70fa5348ca4a2e24446591d2627185b53136dbd)
(br 162
(k 8 21 0xbf0c9444828b92d621c2fd3b1561561425989926a3152310729448d171ba23a17e4d86b15632c9b8e921a3751305096632c288bd10623461865992414a08e91ba8585f8c313d294828dd38c4d48c9b62260f638c3588babe2ac9aa462264d88999624a9b92b0cb324166928c342c4dc64a1a3a4474224c314a16e6485f8a135c5ca3236c0f68f8ab1c636c9590b414414869ba1e8328811aa19e508ab1964f49a9370cb1862dc95a322462228c9312e2474a09354a46489191120e7185e9d217e4650d1b6276142718ab21a36c9590b4142dc748ad37479)
(br 159
(br 60
(k 6 17 0x444bf2263544c8c50b741c3552508f35c2fd370bf4a4748dd0dd2168685b90b2822fc6499624a32c838b738c414db)
(k 8 28 0x558889365acad9291d243430cc915f4ec4654126e196838dd0b72463550508e94a45c4d9411ba718558c32aa4bc918619924149d8dd42c42c9d9311d24346b8b91ba4152b11d18a2f4979172524449889b16e18a61885a822166489b97e2e46b93b0bf232aa89b9072169585590b4142ac8990b48c4dc8292338c414869ba0a74748b9111623145e8b70a530c565411132fc5c8d71554ec6485f9191929588591f256828a195f2164d4a091948c35c6190538c414869bade88f8c92624d4949252225548c89b17a2265f84d95648c2aca51724142ac5c8b117a2943d92f18a2645b8e930c30c529c61112cc838a514238c659ae1d26eb02226286aa9191362326592b2824dc29432cc92463a50b10d1d25086491941c14a8b9c60f638c8595b29e26c95a0a21a38cdd0dc3d0b920a4ecdb))
(br 27
(k 8 21 0x898a09564ec958a1192276828828cf35c3d8a50d7232324a08e942c324628ad17e2e50712520e2646aa461422f4e310521a6e8509b62462fc314ab19632441d3b16e22242d250ab3a444ca111919226d0d0c314a44d171b62e641cad88326e48c30cbf14a24655a0a14a174e30b71d26eb4a0ad2322945e8b71923451120e414414cb1d22568685b8ab1969286b8cb1863a464a1617a294e30b936c414868ad26a4946d8c517e38ca1093374790ab1112fc919190d21f445cb720a17a85855992136528db1132322944d8b31b63a4559862621f4e30e31862848c9051966b8568e93743d)
(br 222
(k 8 23 0x5588ca16284468bf2764bc49474a6e1722fd0711917eaa88ca1a19630d0519219e4645f8c920a9586191920e4145b8ab05c96692a46226294889c615a3a4dd050a3a32494898a222ac48c6ba4a1aa38c6293d15a2dc648cb26e4ac949072fc345351313a42945c8951422b51915f1924dd0d0b910b30c558e34142b4749bad289d84ece348c559732b64d46493711326c9594119623a22692a163a42dc618b9102142528bf1928c8509552328686b88f9862ac71a0a15a3a4dd0f448cdb055a2619e8c94120a1ec33c8ea1617e0f66ba462dc17a5f898a3a5047490530c48cdb0a11324c4e31920fa35c618e3192528718d737479)
(k 8 20 0xcb15318685883a8656c4eca51362865c8bf0bf23242d1305b9423245f91720a9589d92520e44c9791f256918988a538c2b4749ba1866d85591114a226508e929a2469293d1232b42945c85c9422b5190b9186504bd21a17225495869102234508889365f8ac93115950438cbf1a248c6d8fa18646452992172276558c31b626eac86b9c6828868e9375a50e90c94446d8e30e32acb689daaa1c66b88e9251ae30d0b0c94342cd4f0a11552fc2fd232528985c8cf1862845291317e325191190a538c858cb23a2c455a0a15a3a4dd0f432c354b91b64148e85c96e32454c1c4b91aa2ac748c930c44ca504b14a14a989c616642c8c86f18a26c658a51866b8718d737479)))))))))))
(br 60
(br 201
(br 99
(br 153
(br 222
(k 6 24 0x618749561ae8588cb52232508bb94a1aeb687d17223a8b8cf085a46ac835d194dc2e5070ab5541ae8c8cb1b6a7891a7619e868588a50c32e46a8e323a2f5051191c62cc55a2621a648648d52fc6e8e7)
(k 8 26 0x2ad312464744750b11d5f438d7308745c48c6197233c4ad5911d4dc8685ca0e262aa88c8cf1b6a793b0b91864750510d32414a8c8e344c35c4d97e37473835d110b726c6e9411c630c7486ea0a22630d190d7132162568d516e374a5083a0a3a4929721c630c30d192564349288f1d29884c92f1d24445890d0fa2949d8599ae44c6aa3a1866d8e701c26a8c8349c11621c46e8c34a49e9490fa186a095911349435450b52226718e908c8d2868414cb1d22ccb90ad071444a690d24a254479071d2988869111c64dc7487491e3551d1b639c671292da464348d10bd44430d5907d13635cad0d72c42849188c9ae414718dd29432c748b324a5c8498e31861868c8dd256434928e94c44445b8e91aa8e8619b639c4f))
(br 135
(br 177
(k 8 21 0x6318a44c8c8930cb23245c469251aa44d2b1191ec4145e9111ae27c588c91aa45c710d516eaf89da6a54c44d230d730c32c264c350c1ae8c9251324746ea162622e4db1c61aa44c2cc9596e25644cc50cb20c314531191ec2e45e89f1623246a9171c435d5f13b4d4a98afa4613b35cc30cb186a189293b1864746ea161366d8e304c18a5585599630c5b91d0c32b68c86589b50c39c8f0e72cc6a865a0e17274865a1a26a30cdb0cf10e48c73a2638c43)
(br 9
(k 6 17 0x13632c5283195620c438d713b30c4953523a0873a46a8b914e2f4738c344c32ca1abe186a9855a461726d8e30929562944f892a3a2dc9d8c31aa3750b)
(br 33
(k 7 17 0x1ce20a65885a5e4745b92318628642d110bf3542cc5c9d21722f46a8e749448c888ab1d24148e8c31ec4c4db1c61d235c9791f24a196958b326a30c30d2323226a32c4d8c344c30cdb0e70b932d431c6099494658b71aa444618dd42d81)
(k 8 20 0xa196644c5c8c319617e6a85991e2dc988e91ba16632d070e91962a66b94324630c7b1432261ce4d873a56186469532461d230cab1051aa6588c92319626c7b0b32562ac6585f27630c948dd42ddb0cb0cb1ce9589f15626ca18d510e2326191d2a648c3a4618cb44c1964dcd727630c948dd42d8113b22626c9192b0c3246558828d532c2b4658b31863d8928cb1a230c5b8c51ba85839cad24644c2accb18617e6a85c9d22563a46e96e10e2ac6589b494010831362cc958868d72ac3548299613132ca18b324c3a4658c32322dc7b125196344618c51ba8587a1961ae8595324616e6186b93237432d131aa196838e90cb4341ae859232a650c6188593219e898659aa37432d070b93a432d0d00442c4ed2f24644c618cb11d2dc6a94d1ba1968386ea520fa74865a1a1d223c8692520e1ac6292b1969887ac08ce38c4c4db))))
(br 171
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 1 1 0xc3)
(br 95
(k 2 2 0x718d5)
(br 189
(k 8 28 0xde0de8589f26e434838e316612f35c2f0fa11a2f97f1362328f8b913b20c294cf0a1156ac888ada1868988f11919ea78659070f627c2f91f19e36c71a0a15630c4194110d2842ac61a322e4464c50a12dc4d88f8659ae30c979111aa33c8ea0a128558a51362e46198b23214a678718ab564b688ca2623c46467a9e1964448389f23e36c718bd1aa33d050f447448c61a6246427cab0c31bc42d3711d5b42e45591d6544c58b1374ec26d1311923c284cf0d725638c468cb11e43489ab21864ed4f0b71861ae9789f1b647ca78e319e3548ea0a038978c7a76256bb8a52aa20c8385f0e320eaf89595f65436c9b0a12e427d7f0d747c4658b0e933c5cc67ab2276b6867a9e1ae30c9791119e3548ea0a23e8988c91e218989370be41c9797725650c57d3b17755427d7f0db2328f87499e1aab68858ab56450d4f0ab12b32c6191f19e38c6da0a2468985c91923d81)
(k 8 21 0xa485c86d94292898a822949a94d17a4f4468e92aa1c630d111374a413250a1a14a186898b911e33c6ba322323556d11328638c6d93b53c32c618b91b638c6a91d17a8289590b15662c9d892a6e47c8b891a260de869892da14a15a8590d20e23c679134644a49290d1aa38c6da9e1ae32c618b91b633c718d523a82b021c62164d8db06f19e3a4a09312ac42c870d245c284b911a2948884d90b44c618628b918635cb69134644ac89a9e23e20e858cb1b638c6a91d41443))))))
(k 8 21 0x22618a8e867a6e42c86931088a3a35d190d51195056d1292564dc378ab53c44d3b13721636c5e8a11c63550510b1c612c41d1906f44c618db2462465c82e4a115650559276286464869071426b8a18db276a789b90b1c623c6d8d54158111d0b7464918c31563a448ce309b4346d8afa76142464d70c31c641c4790b26e3550510c48c858db1c644c9b88c8db41c8681728396e4446aa0a24642c6d8e32264dc4646da0e26e86871868a9a444478d54141311d1d22465c8a519635c7194f1b64ec38c5c8db11e3550512b23298891a2621ac61c6354bf10d3246e8e7))))
(br 51
(br 192
(br 135
(k 8 25 0x5992b18a4648e95f286324438bf1ce19661873a6a126b59230c31a2264928a71ce8989d8e90e2224629072865ad5317d252474889612a64ec748d51ba8584c8c336c7185f8d723a33c9492f16649461865ab650c50d1926a1eca996b07148c35c6587d16630c538e744c2b48c92517a39d2b0ab2ee30c8e911276354748dd42c2e4619b638c2b0cf1ae2949a96b0bd4ac4acb31ce2fc619230b313639c61a2619630c528bd2da3245b8f624632d430d726e4644f88f23a39c6a8b71d230c6ea162462e4db1c6218598cb26e5646b888a864ac868e709b4142cd1d12b5ac39d3510754c9186a8c31d239c53a2622239c679291862dc6a8dd1d2858989b638d7b)
(k 8 25 0xcb0cb45c9d92315a2642b5111ba41c59835d192224344d89f16e3750b0cb18647483a261962e4d5050a32374e90bd1112fd251310fa1046e9c636c464a18d1226284918bf11e2f4828b926e354355251113a4648828bf232838dd0b31963248589f43435c4949b38c2ac444d713154c4790726e3546588ca522e435d251ba1567484f8d721633d0d07d136718562324148591326e3546490717e1aa928dd0dd3a4414648dd1622fca989f43430c4d9c6218989b69f8e7))
(br 207
(br 153
(k 7 22 0x19641c568e90e22fd1916234420435cab1a28884a51923ca495913749430c8e9aa0a532c5f88920e2844f8b34c441c6ea0a13650c6291d26a7181a48c9054443e8c923a4c46aa1a1866d88c8829b60be618d51422948992320e35c6e8bf1665c8e7)
(k 8 23 0x2164ec4352b24644c8e8bf232196232889861864d4d50dd2dc2f4559d217e35d251ce2766d84d9732565b49a9192861665289f2d62fc6b9531ce30c91830c9b16639c53a261ce32c6a8c318a374748b742c48c5c9b6878928b1156354509c620a2828593b26e3246e8bf24622261861a2619630cd50dd0b92ace90cb49432c559c623230c5c91d2764c45f8dd24623e8286ea9a19e95867a0e1862e4d50b31861f4e90bd1aa928588a1156354e34b44b44f9b616e23e658e917220c918d11ae196838c91ba186828658c31bc5f8678c923a35d0d0bd1aa9288993717e48ce31192626da7e39c26e859131ba19e748bf2562c22fd250ab186354748f617e86898886a7633c6b90b0fa3246191332c7386184da626d8e343c43))
(br 222
(br 159
(k 6 27 0xcb44d1923a504948e92624ac588bd11d3143551f0cf28468865a4a48c186889252da3145e94335c35d051923744646a97e1ae2fc8ca0e1922865f8cb1423145c9051aa42d0d04d96e4d4a19c61726d8e7)
(br 153
(k 7 16 0xdd09b38c26d1d0fa33c2aca50cf2cc5f8658d517e37471a2614a2cc5fa6e09b38d230cb1d2494869232262fcb90b936c19e53d1920a4dc4f8e3246324354bf25e618588c317a3142951926e2845c8bf24637442c588bd0cf2cc5c8c52b423c71a0e6b8e7)
(k 8 23 0x11f2522cc649351414746e92317e30c988388a546432d131192b44649a8c95842ac2ad1310241c868c94444448e9aa222464508dd3a42f45fa4a2b21f4988cb38c23cdb1ce1ba222598cb1722fc6b94318648c294618b3172314868a1962162389251aa8986b8c34147389d9b617a284e30a10a52ac3789313627c5b8dd1ce858658cf2462f4598c308999e8c8b70b34ac4443e931252748a18c34147388f8e736c48ca19c60b3162344a19371866b8688b121c3541bca55843e89f26a2dc6e8e742c2b0628bf16235d2b1ce26e618b32461962cc264c31aa2e46b8c51ce89861aa6196a18679b61965ac6a9c6186186558930cb23c6e861a461ec23c9b13e39c5ba16218498b315648c6a8c90cf42c52867a321665c855a0a216156598b916e2fc988c51926588b8e917e4bc918c92164dc8298608d48c509c61726d8e75ed2d)))
(br 189
(k 7 19 0x29c2f4959ae2fc8f90713650c26d130d723244ca191f20e15698867a1a23c9b8bf17259867a0a14a21c5389b22614a598b917e3545b93118a324cb111172324a68e917a2c45b8991aa61841cd718622eac91323a718e70c314120a5c8e723233cdb)
(br 153
(k 7 23 0x5f93632c61892a6a39c718e913214a6a8869922be5e90711124a4ac718e750c6d84d8e91aa41cb69721a22b4828c317e2e4738db46448c658a12c254c6e8e9172494738db4ec2944c4b910553c9d8989d22328e8dd09b1867196e1564c44088f26e35c899071c6434648dd1422fc7398a0cf2ac689372da504828c917a24c8e8559864bcbb90f13e4ec4645590d23a4942f88911e374839ae2765b85b8c356423a6ba4639d0b)
(br 21
(k 8 33 0x20e2868c93122e53c9e91f1ba43432c9b10521648d2b11923a41d1311123a6a85c8a11ba7485f85ea169286187d38c33c4dd0b2262fc9284bcab11e2fc8f8c9172599051130772e46b90b11e2261691f17e1f4988c932c4dc54cb329a4c44f8c917e48c829861362866b8d538d2d0c32466d85990b2da1f45b95311e2e49892928247c9793d1134dc8c9431134ac68859a4a19e9188891935c35d051923745649897e1ae2fc8ca0e1ae42c67a1a17e136558cb1927188c9b69f8e70b716614a6b8889862224d85b956186a9894a324d43d96b07148c354678c314e39d130cb20a2cd2b0ab19e39c5b9231aa3a4618dd42c48c9d9b638d0f)
(k 8 22 0x4c95635c2ad11106354839130ad26e5085288ca826588e8cb246468bf19217e4650d1ba19630c9791120e4d48f8b71ba8286592349432c559c62162ac42d2325644c5f84dd0b22647c648bf2cc2ccb920a22e26e8993b1922fc9190530c16e528d70ee33c3e8c90cf30c5f9961362ac658a11aa71a5a23e2b25c9b623242c898d508d3a435455aaa23a9b865a0e3246e861a0a2fc41c8b9194942e46b9311622fc4f95343430c55861996718989b69f8e7)))))))
(br 33
(br 177
(k 7 18 0x1492764ac858cb1d24dc64865a0e256598dd17e216a1898925222465130b717e3246e94138c26cdb1ce1d230c829251314ac8e88316624a9a89aa464642ac4acb936c32c618e716e33c74a1616e0ee6d8d713e42c738bf0a6ad873911166a18658e91ae314988a723248c73a2638d0f)
(br 192
(k 7 19 0x17e4c49d91d16e21c9184750733c2e4db1c618a2228c8db276234558cf1d2618c912327638ca504f96630c42cb11a24948388f2862f45c8bf18a38cd70e937448c6b9131964c4a18355131ae86856a563744646490541c444e90cb1ae9284689b18a2dce313136d3f1ce20a26c35c930d530c56d1d0ab4ac599251254d430c6ba461ce8c865a8618632c474cf1d229c73a261ae4dc8c89f11e474738d516e3a4618dd42c26c5c9b638d0f)
(br 207
(k 7 22 0x1961ae598659722fc4645b9861869189b84da1a1ae8c8b923a559131290b7464ad0cb4c42646190b2b24ec9891d2aa47c9194322621a4648120e15a68a2219644c619aa15616e5c8c311d464508dd3a442c4d8bf1964ed250cb2622dca18d725e56c8e9591022c46a925222718e70c315620a5c8d519e39cdb)
(br 222
(k 8 28 0x44d19119474295232824ec4ed051232fc2dc558b317e5c84f9b63241a2888ab2321dcb08c90f657c8591319e2fc978e930c216558c516238c618b917a2fcd70e9374474529311ba23a7484d97e494829190bf0a532c464b31a22f46a88744c3545b8b32e4136a79b611a2e4444ab26e354918bf1924147198623226c51ccb24a5045e90528617e478b918a4742cd071c66ba5a22223a868bf16e4d4b6886a622e4465170cb4149e9430cb22230d4f10d56441465a762321368691f23a58498a6e20a25e8c93123a958dd05fa2289833cb3192838658c33544c42851d172374e905f9562c45ea4a2464949788715635c838cb2867185c9b6ab85b86499642c918dd1664ac89826c3e9311728695a0ab35c26c85a1a47c89a22196325070cb1866a89491d186748658a19ae9286586a98614c558d738c2625c9b69f8e7)
(k 8 23 0x464cf1962f45f8871c617e9195527641426c294b716648cb910536c6484f88ea9a57c5f8cf25e3a4c30ab10b32c628c31722f45f9ae2163a4dd1591ae4d4a09051d26a4718db1861562b458888b423a4a68dd1a435d4309b12a324628b31423e888a321ba5b8889190ae3548b94f2b248c898dd29412a8891920e2b4748d121a36c62a6221644c6b90725238c6aa3a2c22cc8c87129a4745e8b124a2b46a9729686b8e325232c349a92b22226186b95a1ae8c8559aa2765b88c8b715a444718dd294444e905f9ae928718a108f464748c520e4948692b4c44649285998a44c6490521a41c6aa3a1866d8354db1d232c6b86f1051868c86b91e21a5f8dd2e55711917221a659131ba25e6b8679192b45f88e91f0b34c461941192414aa93b24642c89a221722f50708999630cd511d1562cce90cb1ae9285b8bf13648c559c617214e829b69f8e7)))))
(br 153
(k 8 24 0x4745586197e23c6e9251d214344c5c96d32c718e70b936c354414b914a38c5f90719248c6e91d2dc444568e924a3543893b1ce234950b315638cd70b70cf29445cb911a2624a94f1a2414738db4644745c89b1ae44c838e321a3743e88914217a534ad12a6283e96d2825dc588d111924a1c44790735c4f8d519230c498529074ec5b85b8e9192354498c347441d231251a2ac8e742c32c5b91714a4647184d8e344c38c6e8892a65649b94113e284949134c426c5b9664143a45b89f1924144990d1368e86590521a2fc6e9132e42fd230cb1052e4db11924a41c6887d17a2345094120a3249789f16224c9d8e92463750b0ab0b94644655310b5546a9051a21728f86a97e48c648e330c264235191422fc928bd18a50c838b91c623c6e9ae39dbd)
(br 21
(br 192
(k 7 25 0x33c8291d1862945c89b27a5b4b0861a6219e949351d238c414b710d3244bc858c931448c8591323a4943885591e3a4888ad17e33d191192224c4a68e91c6a08749ba1564dc958c319246430d2320a226324e31232da6b86186799638c95a862323a486905246858749ba9f85c9b639c11a618cb0e21d25b8c524a2268c86aa6a18632d430b354c324829131ce958598ab1263a4618dd42c35c6e8ad16e2ac6890748c30c5c9b638d0f)
(br 222
(k 8 22 0x48c8c8e90d54945b865966284648dd21a41444ce30ab0ab48d5306799638c91a8616632ca189f56c584889410de4d4748d11922c45b8dd42c2dc508bf2464152b13111a4746288f1a23749290521a54c5ace30e31866b8898c34642cc658e32b6a185984c9560a69d91d16e24c618dd42c32cb90e92322dc538cb24641492a56968969051566d81f474a26494838dd1ae1d2628afa1a21ab69050cb38c47c91aa61568c88988c996226618e942c24a4d97226e14265861a1648c71a8623221a6792511e35c5390517e9585c9b69f8e7)
(k 8 27 0x1864647491d1ae2465b8a1192374869050bf5b45986e87d1ae7186184999638ca98b350c2948c88d0d5284829231a2324588dd16e8588c8b71922fc919054ac2623a51325232c6e90d0d7494828b69c62263a45ba6a1568c8ad8cb1c627c9195350c2cc558658889666b8b724624c618dd42c3a48691914e2dc82a569685c9b62761868991d0cf3a4948dd1ae23ab69050c31aa2dc9a9c643444d190c323224c4f9771622844794d2823249491f25e41cb996b2a62dcb311311932c618e942c26c284cb1c635ca992f0c342c91a86162192598b711e35c5390517e9585c9b69f8e70599d230c828ab21a39c44ccb0e235c3a4c52b6262475191115b432c888b31cea189290522639c91a561ae24a558cb1aa30c748dd42c166619b638d0f)))
(br 192
(k 8 25 0xa0861a3211e598cf21a42c2e489a6e4142fd0712521644c41cd5284648464cb2942ad230c338c564b69191321f45f94317223c719ae1d26e81c51125218a86905192464918528c938c4ec7191318a6b85b8c31c64ac91a861a23a4619132468586b9ba9f8619b639c0f6658c90a656432d2b26a60c528d70a52cc32d431195ac8e88717e39c4ec658991566183149b1322b4688a114e39d130d7186a9855a461ce444658e91aa294618dd42c30c5c9b638d0f)
(k 8 18 0x1361aa5c8b116e23252874a3a414474cf246226718c91b611a3549d89525e444648b11c62f44c8e930c4bc3451118a4642e87115a41c5c88f1c66b87190b374738618db16623e6585e8d544c9489aa3a45c2b4e90e925636c949231864bc6e96e2da2fd251131b639c648d54343a4868e714236cc51131864bca18db1ce8c821a4c99e2f46491d1262dc50cc31aa37473a169688c8b71722b49b88f1aa2625f929099262354cb1ba1aa928b09310cf2346e9d208d15a45c3e99e354628b917e8684d8a51ae7185c9b639d3f)))))))
(br 153
(br 171
(br 115
(k 1 0 0x0)
(br 207
(k 8 25 0xa516e344828dd15927a4c4889c62222ccad09b41c132598679564ec8b9050821f4898d518a32443a1a3a44448c8a149446435cc521a324828a52264a46aa3a1866d85b88ba3230c8e8e924a2cc6d9721ae222b68b71134c4918c91ba47c5088ca2e41c9b9051074ec41d591aa2861868f913222718678b31965348b8dd20a41c438a1132354628c943430ce912317e465250cf1d22dc6a8a54742ccdb0cb12336c7492521a2fc8990716635c6e9721b8868569191424743589918a2f4d71ba2b29586ba0e4142cc6597223229e5b9861ba9d85f8cb20e898658b93545dc618cf3a427c5e8b749430c6b9c636c67)
(br 27
(k 8 24 0x345111d245c6a90727a41445cb58b347c6e82fd114342cc858d74ac2f4838991aa8988c8ab16e9286a93120a30c6b8e924a6589d8d7226374e310536c2cc688bd1aa2e42351328632c649351863a449474a3a38c4c45c91d192374b70b341c2e4db11721a36c6e98a22221c3e8b923a294b68d710528489925464232678c316e4745249296221a6494120a3a46ea16de85b8e92221728293b1232fc32c5ea2636c7188c8e31323546586a97e33c978af9d261859867a16464508b918a50c979071c632cd70e3375ab09b20a1125590b2462cc58859a2234426265a1a15632cbf0b336c2ad131c623a4c49d8e312a4dc558719aa42c8989919633c978989d2618858ab17a56ca192f17230c838e314132cd70e9375a50a0a3214a88907246196828919b623a33c65a1632448cbf0d544c4c4e309f2222fc8f93721644c658cf25e262749861135b4a19191423142f52520e2e4618e314132cd710b37599)
(br 222
(k 8 22 0x2ac35cb305999e868dd0b32fc8b90717218a898d50cf1ba2ace90b719e45c748c519265865a0a0814645c9231a24bc4f88317e3248298626a32c989c636c33c8293b23a23a7488897e41c648a51ba156918e30a123237465a262466d8828b09724dc748d517e2ac718719926186791914132c918bf286232508c51c62e45e8dd35c4310d2323242fd1114a41c898dd0cb414918899c623a16e6589f0cb29459a162766d82045ca324146892323e17a5f8b89c6324c310721a0ab2cd112263145e8c323a2e4478e31ba6b89e1ae4c44c51926e35474874a3a1d25c84da0e1234c59511d62c45d3b2aa232b6841d1953c4c48ea1a1aa53c8894d21a2345e91d414434c911944c2f46a97e374c7)
(br 210
(k 8 26 0x679ae2dc4ed2325632c4743589f16e5649d8e920e3750b0e91968b8658ab414444749492b23549e90530c4dc6a883a1637513113186718434d720a4746a8e910b4945f86ba0e0b335c8c8b714a888748559ae2e4870cb44c6486a8811192ac468e920a324c310b37442c59d1123e41d2313118635c899c6218618b936c2ac41c33d0d0ae47c4792529e3145e91d2cc474b71aa2e433d171923742ccbf0dd44c828a79412b24ec98913192658688b91192dc6a8991d2618898dd276718db13c4bcaf93723233c838b911923c48d1f0ab5b4aa8afa761b6a785c9314344ec564c323a8288699244c4446a97e374c7)
(br 216
(k 8 28 0x2cc5ca3241c888d51d219625e6b8b71d255865a260fa2b4599423246e86b9132fc35c6593120e9286b8b91924c48e8dd4344ec989c60b30892acd709b4c46187b23e56cb58989962625288ea2e55445cb91924143a46ba765644148e8d74ac35d070bf1aa4651310b37426c558d521641c9da4626a1f4989c6218474cf09b35c658a51172e4aa9070b72344ed051923742acbf0bf13132c6b8b326a32485a5617a21665a2627642c8ea462223a4859492b244c6a93d17e324829862264c46e95938c4f13136c2ac315192161f45c9372b241c35c8e94226ab68afa76232a789aaaa2328689d8c323a82855a2616645cbf192374c7)
(k 7 24 0x29e8892f1969692328657c48d251c64a49a8b708d3a4aa9371ba19647c8e9114144746b9131723749da1a18a2dc568a114a32c5c90529e44d1914f13635c658a518610d4fd1320e48c6ea161866d89e1961ae8890709f2fcaa9371925649d888a263748292313714a35cbb8c929a1448293b20e4bc6e92313e858889312262fc6490530c2dcac9c636c67)))))))
(br 51
(k 8 32 0x196186588cf1922f42f5351ba3a430c899351ba414659a239c4d43a49b09a5082c4558c31922f5111ce284bf09b2b46d8478ad20e3a4b91110cf2226591d20a23c838e924a36c73a32162294d50ad1b61b6a68871061c44f893162264509350db45c5986d9862f4678d113b48c978619aa0cb2b46a92f29a948bf1313a42c426cdb23292874a3a262718c91ba5b8718db1721327484ca4a2042e4bd0fa2244a8ad20e35c8990d1423246e8bf1ce62844cab1965042893b1122944accf04695643438a321eca69071061624785282798e23c2f88924641c9b09b3443e89f1252f46a8c911930c8282cd254743245598a15a4946893b2dc2ace91ba39d0b)
(br 21
(br 27
(br 115
(k 1 0 0x0)
(br 210
(k 7 20 0x12917241426d3b32c5889f16627671859a1a17253c599b632432cbf11117238c8c88744c2cc89a161722dc2649f2be3547492f0b94642e4951191a46488c97e232529860b34446186788f32ca08e31723144195526e2329288ca861c4838af97e232918a135c3a4dd)
(br 213
(k 7 19 0x20a1726d8e314241c8992926e494918dd12d20a1869d8cf14a38c6e96e26a2dd1d0dd32445c6d8dd31450c6e95526e57ca08c52fc2ac2b49b20a36c658c918a3750d067a5a24c918b71d25046490514a37461a160ad16e558811a21f4628b923a222828a10e21867485ba4a36d19)
(br 204
(k 7 25 0x11117e48c6a8bd186474528dd20a38c50cc908891d2cc61b361c62cc6188e234136898e31d25584c88f1c61c6a19ae1929588297217230c528ab11126c828e9252494cb0c31726d8659070db4446892524657c5f9351d24a47191d192374b70db29a3246196d2862b46e9071d2628a08c30761ae16e6794a41c4790d0ca2045f85b9a216e5c8a10c34146da3219612a8892f24a1ec5b9070b723c32cd521a204688b11d23750b)
(k 8 29 0x1722ac47cc31323746b8618e22222651305288c9ae284628bd26a5995a0d7445250c33544ac17456a321c4509251a214ab086ba1a22e33ca093b4c426cb0a861aa43c9ba3e24a629960c31445c9071ba748988a114a414648dd38c48c6193b36c19e5f8bd1863a48f91d12d45c59d412aa21a9b8a10ab4143a53508298632c5f0f61ae528a1a0e19e2fa8896637432ce30b936c44461a4632449448cb912b3447490714a38c5f91d192374b711d21a3245f9231ba628b0855a2213656861b521c4959671d2494508db4642ac918a518604f0de558712563444682d32c585370955046488c8fa414748dd42dbd)))))
(br 45
(br 162
(k 6 23 0x464858d123e26497865a0a41c265370814942cc8f0a545c6a862a3a20a30cb910b1192fc464c323a4dcaaa26324748889051623250d0e937450c839112264d46e9c61726d8e7)
(k 8 27 0x14a558c326a3a42351d1724942e4db1c639c23c5690d08e2ccbf0678ad444838b920a30c474e90d14d4918dd1112fc928e326c1369885f20a48c2e50722e1ec678a51c64746e96e0b719e568d70659565289520a14a6191d17239c6da3214e474748bf12a494568d11424346d8e73143146b8b116e4949190717a2b4748dd1ce8586b8688d22228995909b49453d531134ec2ac811133541f46b9c63246e8719191ba8288890716e4ec828e31922f46e94a15611e6b8e31a2374508c54c44442c4d10cf32c628a120a1046a87d19236d0d11924a2dc82937282284748d54743745f8b318635c8c8db18a5c8e76f42e43a51d1ae4d43d8a525641c8688d1111d21ec9a8a52ac6a91720a42c42d3b13738c42c2e4d748c48cdb11d32447c718d112a2ac6b92923a42c978e930c4746791122e42d130e937426cbf1ce18a2943a51d1ae2b4898b916636c5f8e746563))
(br 39
(br 162
(k 8 25 0x38c6d8c51ae2b4599310e32ac509372164a46491d1d2162445251232fc4148e8b94344351316b0cf41c858b920a30ca191d24a36c74a321623449a91118a2b4b092924a4dc988c923a2526b8e91112fc4148e8b94342845c89517a47474a8221a898444ad14a5849a8a118a474928db1d28cb7a22e48c5b53126a4a49291d1d23144c50d0ab36c4346b8c342c4751305b8b32b4b09791b64749a92318a414a08b09721c4262889a24f450a32d588f92526e4445293109b2ac5c8c923a3a442cd70a52845684d97e20a4745ca1a2be898658cf1123148e8711724141c4d11424946d8e9465990e915a6e8e7)
(k 8 24 0x4d99e3246a9172464ec8e888a2630c828dd24a3a4718db1ce20a3a4618d11c62948e8c91ba5b8468a19366b8879050c3444528e320e47c9284da264dc5f898a1a35c6499621e1726d88920e38c868c91ba2fc4a8a11ce6282ac4195a314228872a61c49b87d1114344088f1172e4a78d1142414738db46435c528295192cc618d11ba314a48e92821ae3a461a3a14a30d591ce8589185b9172ac50861a262225f8d51254a448d551234dc234e919237431489a3223e374a68a121646483a0a14f16e8c8c320a38c648bd1ba5284d8c312335c688dd1423153112922245c8293b10e2844c5130823543e8db18a3250d13121a4148c8c90e9314508a51aa8e8828db0b741c529172b2474898b317e35c6e97239dbd))
(br 115
(k 1 0 0x0)
(br 162
(k 8 32 0x1411021945c8ab2c2534b387517a264b58a124a41c6a93b25e474475370d555430c55a0a3247484d8bf1ae868829ba23241c8298322e3746a93523e9185b8dd18a50c9a9c626e6d84dcdb22238c918cf10e35c839312164a48e885a4a2825f8e911d1ae2e50d12521a8988886594a4c41f5612d64ac929431b63a5190ad1d2584dd6dc3448b92317a314a78cf11e2e46b92b2525548e9252164dc838a115a2825f8e910523a2e50d13744c32c5b8d12c2262a1882a0e284928db1d28c8748933759911123e35c979292564748586da4a344504bf2aa20a4745ca1a3a42e459a0e0c333d1306d8d1444929071d28c8718e93757b)
(k 8 21 0x22630d1110e494444d712542c7484d8d71ba868b695941435c6e90550c35c23d134642b26196e113464718dd2944a45f9231c6224618db22e5046e83d94a14a5082b49b1422951914d3153112318635c7191321a414648d547447c3550d24a2948c8e920e44c8e8d71ba2ccb90691ae2ac9b94122e36c618509c63a42fc6ba1a0fa6e8c911129a50c5090741444d1911916e196888e31ba534a505893648c7188922e36c618dd0ad314439411429889892516e284a08e91aa8e84154f20e4c4748bd18a474598d7226374b96f42b2558c911a1f49d95326e3546e93d1d224a718a084a8fa3a46e8c94a438c5b8bd0fa8288c8e316e4ec6e94d2944a4898cf1112ac9b8839c6494748db4c430c8b9131c6414648d547426c6e90523231421cab1b63248ea1a0ba494294d511e2b4749071ae44c598dd2e563))))))
(br 216
(br 99
(br 222
(k 6 25 0x25462846a6235461834962104b68a527a222568bd1191f433d070e920e5c88e8ad0fa47c5e95b2562e483a9e1a245d3b2aa26286826cb911a4745ea0a196354888929568988897e3246e8e7)
(br 177
(k 7 21 0xb71c69794d21a584858718c941c2dcab11d4ac444db2261b64445c9192162cc5f9131ae6588385b93632c858db23c3442dcb11422e52513b1564ac9e9352aa1f45091321a4645f8dd26e2e48b8e71b65685f8cb35430ce9)
(br 27
(k 6 16 0xa11563a4658d714a374918318cb11d26cb316d232388a19c61866d8838cb1d24acb90cb0b926c618e323a3a46d8529563246e96e13632c6d8e316639cc511312335c83855a1a4ec649051ba39d0b)
(k 8 24 0x26c508b114a324434990ca2328e84da6a05a2b47b09918c264568e23a46a86d9190fa354528711ae30c9509b1052846a8c31022643d85c94a1d4588c92dc254648a11112b45889a19635c718d51863a48d1ba17e35c5c8e316e42c6e97a2c2494718e91a24346d8e73142b45592f11e44c26d2510541c4188599636c7188c98615a6a8569d221a4c48c9051a25c4588db1c44bc659071d25c85f8b90d14446a8e918c1c42e9111d22ac3a8d51a22645884d0a5234164ad17a3246e96e24a38c659070ab35c898b91a24346d8e73141f065a22294464d712342c32d172b22329b8ac9722224754f2762328395521a27630c8ea0a23238c6191f1068986a97e3246e8e710c26c26d131561ec5284d9132cc648e70b941444c73a16374374ad8ab48c3145b9c62626d85c8991d235446986166264568cb35c4f))))
(br 27
(k 8 19 0x8591d22648c6e9311ce4642f4a51421626a86e99221a5f82951915a222588c917a4146e8e923a36c8d0cf2b22c46889520a4c46d85898620415a6594a14a8e87d1c64d85286d9363a4738bd1aa5c8688c31aa35c738bf1b6464748c62321a46d8b91324c48e8e91a239cc5045d111aa659051d2474415231ba0c54c4e30e94ec38c5cccb2762f8838559d22fc688d51ba14a658d220a2ac5985c9364752b0ab23a8589d9b60a72e4748c913e3145288d30cb7)
(br 45
(br 177
(k 7 19 0xc91622f46b8dd0a138c238b30b34642cc8f17e0ba5c84c8b913e48c5f8b126c2fc6b8e3494494c50659ae33c738db2b430ce90a716635c718c917e838558c31724142887b08129432cd5125136838e310537436ca99291aa2ad231922fcb7)
(br 207
(k 7 18 0x5e8b9192374739190c31ae2c450935172558bf0712cc35c5f8d518c2349a9c60d14443889927648c6e9360f6354738cb4942e4a68b314e62832ccf26a354528a70f63148b8bd17239c6d95a22238c6a8c920a21c5ca0e166232618e316125e55871a0e5ac858db0d120e9d8dd2dc284558559322b4e9)
(k 8 32 0x1862fc688dd1ae36c598b90cb0e28c8a188d23c32ce307129a23c4c9361c636c658e749430c858e71922cc538bd3142f44d8a714a2e5070b929e47438898a222c4648a10b94946a8990db4ec5e85ca0e374b70dd1722ace908899e264628a116248c689552924f4a688f25647c5e94326e58435d2520e3a4a990d2763545c9171b639cad04690b30c6b8dd1a21c44788e9662f423cb917e19623461a322221c44c9361c636c658e7494234648e717e2e4538db17a6284691921a354988b92461ec8b8a51ce36cad0cf3a442c33cb317a21c628b920a4ec64a0e1c65648e88c9723a4aa90b0d14ec648bf13141c42cdd2ddbd)))
(br 39
(k 8 29 0x1622543e833c9b1621442e93b17e4d43e95a26a689171192943891d172196828e31b639c474d50a517242c318711aa3a4c310d3242fcdd0711ba3a4568b91c65e8558bf1863a4719191b64686b8e317a2b46d8c31d239cc513105f2e48e86d96633c32ca52763447488791941c5f8988c314a4651111d42c648859ba1b64948e91920e9196e09b2cc7184c8e930c738db04d9c62cc748dd1925b8868e31862dc749562b21f4898c3111294cb12511126c828e71ba4a850d1135c49445d1d21a36c738953144a49a9110a51ae5691d11a3448686518a285190d718a192314cb16e2326189b9a23a46e8e742dbd)
(br 222
(k 7 22 0x1a238c6e8cf08d4c452835d0b50cad96b11d5348388e9d2354434bf0b30a526c71a261d2434648d520a4752b09b1622ac71a7621644c5b88122e2cc828d514a1a4648559ae658db0c51192ac408d12c23545f8e31922c4c306d96e46436d6118a2b4838e91ba5c8e7)
(k 8 28 0x19e32c7495923e13632d111aa4ec468b722e2fc464b92aa2169b885a0a1d235c870b91ae838868d524a4748ca263242323a4ab17e324829862166e86b90b20e4ed2311d141444829131ba7185c93b36c7388385f85f9ae44d110cf4bc918c30b93548285386795a276558559722cca18c5192658619d21662fc65a4a0dd2949891d222494e30b92766d8e711d1234c4748e322e1d29d9591ba42c38d0710b093475250e31234ecdb2dd9f0c30cf2b45290522e48c8c90b1622fc6a84d8c334430c8708899e3551323a1b630ca18e92e415a4697a17e3a46b8db18c2fcdd1ce1ba42cc910715a2fc618e31aa36c7487214a30c748e71b638c64a6a1862166588f15a3a47398a1062524d8a51564ec718dd10742c6a8295110b9464829962762e4db19220e918bf2dd63))))))
(br 99
(br 27
(k 8 23 0x10b22e50caa8e926e41c4c452862a3a35c6da3223236d4f1072e438d3b1194342342e85c9a238c588a121a1f45e8d523a8283a90d09a35448c9911d2844488698a254558ad20c434c9119156898648d52fc6e8e70ab11d4645c93709b41cac93b0ab22e23c9591a232a79550b943432c619112b24ec6a91d11e33d0513735c26455875112254628ad20c4946b8c32762328390511e8588699213630d130b91365f8dd1ced58898c32864ac6e8b311d2524d84da4626a718a18d532c1c4a19b609930c5288d19653c32d3b0a52ac9a8e923a3246e96e1364946d90d17e374598e731432c8e8b9186344898a129e39c6d8d7464464888a1abe2dc83883a5e35435ccb0d723c4f8dd42d991370db57c9792331e1b65c8cf0b930c48c8d1195545cc6da9e4ec30c8ea0a0fa1945891129a1344a8c50d54345690621a64847a2617226cbf1ba39da5)
(br 162
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 95
(k 2 2 0x648d5)
(br 100
(k 1 0 0x0)
(br 137
(k 3 3 0x2e62b29b8ab)
(br 39
(k 7 17 0x14a8c91d0cf23e9190d1194c436cb911f35c9786187d21a4745e8cf41435c4d95f4dc4144dd1923c41c2b452a324ec6b858a3e4bc464a117219e41c918e34143a48fa6e0db4dc8f66441c4c51124a4748fa9e2162168c8c31563a492874a3a23c2acd70ab4bc32c6da9e2229d8839721b68684bd0724638c67a0adb85c8a526e414468e31b64ec918598e31d22e4c311935c3146b8c342dab)
(br 33
(k 7 20 0x4745291f1ae0de5589f0d71c69193b0e930c4ec558c32344448391f1565354f0ab4bc4646d9231c642c838cf41435c414b923c474528d72aa2c46a9371c62e46d8c31d21422ad4117a2762ac6191a2228685293d0fa3548691d17a82b7a0c314a8c93723a38c7495513741c48cb911d4341ec5291d1c633d05664464719411b61ae5587193e2e438d232761d2618718ab23436d4f25e14a30c6d8e321633d050e323d7b)
(k 8 24 0x12344442d3720e4342e4448a11ae294388cb23e36d190ab21a38c8e91a23257c94a9e15697852885a0e48c718d523a33d0508326e4148f0a51ae474718b91b630cb68a71d2156475410d72f429c558e323a46888a1a14a4f43e8d521a4745ea0ade8b598f24a2d6918ad1d250c3897929a2cc839552161569790d06aa5e444a6a0a1869b88e89b23c4646d91d53c344528c321667b322463146b92b2164dc8395521a4d4a183d8e91961c4238c51b647d190e31564686da9e23a978658a520e3548e8e319e828718db23d7b11d0db26c2dcb914a30c3e9551191b6c196d14e3a40fa8c91d19e2c49794d50435cbd0ab26e48c7191a2228688893d11a3448691d17a828378719861c64184718a10ea094d246196559430d523abc88696618a32d0b11135c1d28e8b91b69bb560a54649b8db18647433c4f95617a5c92f12f2225346a8cf4144448e92f23e2ad4f0d71364148f66413))))))))
(br 222
(k 8 26 0x8322e42c7493720e434284528a193635c6da32262aa88e91110647cd79552bea793b0ac9862348e8bd41435c6284d12a4f4568bd0fa5b461838d1d234474b90b941caa88c91d1b6a7855a76142868718619724745ea0a218294ab23a4dc2846ba322465c85ca0e23a35c719372344c55511923a36d4f1114ec4c50d0ab0e32b26191d17a828262625046b92f2ee5649b86b91e23a67888a9e5548388ba7623a5c850a1a0ba2e48e8bd4144f0c311d4dc55a2621a648648d52fc6e8e7)
(br 39
(k 8 29 0x12f28665cb688cafe246c795f12556433d3711e2328f8869421b65c898aaa26a9d86191d4144646da9e1c664867a2617226cbf10b3742ac628bd14e23c4a93d23e4644c4ad0fa2944dca111153caa88ca0e23a5c885a762164748d09b43430c8ea0a0d533d1310d3242e44d97e375a513724617c4197320e554475051862469888297235ca184d97e23a898dd0b90e94748990b1ae36d196dc50452923276232aa92f11e2e4ac8d7143232564b6a6e1c6a786191d11e33d0505699e8988699217226cbf1bad58e7)
(br 213
(k 1 0 0x0)
(br 3
(k 8 24 0x22630c559292aa5048293517e136838c91ce374918b31c61864948e9051c648c558c91ba5b8618b936c45c718db21a2fc6e8b31ce628558b918644c6b8e71b68c8898dd1aa4ec658d714a41c4f8bd1071ec344c325e8588e8b91234c45597326e33ca1865ab20ab4dd5f04da3a35ca10c35542cc6da9e26a9d86191d19e8288c88f29e8988699217226cbf1ba39da50c315619e4d8d729a39c8286a94a37444d0709b2d63d9230e957c354cb1312da9d8e312336c4648991d1ce48c5e8c31ba1c50b0b90b92948e8e31d2344588bd1423246e96e24a38c748d121a36c7398acc8388c30e92346b859a3a1862ac632be15691835a2611a1ac470d732c4c4b6a7620e494388ab19630c97a162325c8e31b60ab33c899051c636c6192517e4d85687d17a2345586914a30c8e8c91ba5b83a492a3a3745f9191a24346d8e73157b)
(k 8 24 0x4ec3a486a3a26ea788326a554528509ae50c434c91234c426cbf10b44c6e8628b918635c898db4642348e9191ae5fc4188ca3e11a4345f0db2e435c8f04da3a35ca11315542946da9e11a9d86191d19e8288699218641d130b92265f8dd69441c8c8d725e2842f895ab243432d3711947c4456d1315541bc8c8db53c38d3b05ba324785c91d4143a48399e1c6648568cb1323548fa261ae26cbf10b3759915f23e46427d770de4bcb693711923c2ac6199e262aa883a76282ac94f11118647467a0a19e8986a97e3744346e992bd8e7)))))))
(br 45
(k 8 23 0x19630c0f68894a162688e71ba284444c91112fc9286197a14a6a8618e31aa36c9289b18c48c46a0e3a42ac598cb17e1366b8e71b6568748ad0e2354b909b11a53c538871262548e88f0e2222618b91b6494748e74644342b51920a4946a8bd1d24744990719237473a162324945e8ad1a236c748e73144a41968297236c7190b18627c4c8748b94744c45c8dd1d2494559770c54648390b0e91728eb7a102172618b319636c62c43cb92ac4c5611c622238ccd8db57c3a4658db21630c7185c8e347426c6dabed283a4ab1862e4928db26a42c3a471a3acc84988313e1ec570dc14a18c71a6248ca790b04e2cc4c84451930c30cbf1255643a4839262624f8db67c41c9291123ab68659aa11132c9894d2463547196125e262928e91055545f8718cb41c28452a1618a648859baa28598dd20a38c858718e94744f8bf0b332c6d91e23e3a4839171aa36c558bf4ecb7)
(br 39
(br 115
(k 1 0 0x0)
(br 222
(k 7 20 0x688e92262cc9b92b1724346e90506b48c6b85b8b314e718235112322dc6294d1d25588c88c94a25456852a8632462888ab24349d8d732c2ac418931aa23c628b10c932c5b8c30c33446e8e942c464db11d21a18a4c88894a2542c44d26e38c13416a4a11a388478fa1d26e85288d18a2646b91f13e554899731062c45993714248c6e95a24a2c48691d1ba3a43e8ad1949b)
(br 162
(k 8 26 0x20a32c888c519e35c98898a462cc959551564dc8592919247474855a4a2465f88291d1728688e90d44c19e444ad142314828b918650c6d8e946445c2b5112624a49291d18a3a44c50d0c51172acdb0a79ae4ec828e918685885a26222222c488b85f2b414d610b74946d8e90d11c49e8a1465ab095a2e24a9190b26e50c5690709b2fcaa8e91554344447192928236c85935414445130a195a32c6291d0e22e4828889a2494508db1d28cb321d22b4dd)
(br 27
(k 8 24 0x15617e568a116e4ac9b85b93138c6e8e923a262628588d71c647c918a123a928508d72624148e8c51923750d14114a4c4498a120a1d2618d146430cdb1051562245f8b31b635c6e9722820c34453122642c9b9352524144c53b0ad1f46a8588ad14244c628c91aa21d0d11356426c6ba4a26e7488993138c3143a5372464348c8a120a3246aa3a1866d84491914a2cc838dd2e5a51251ae4a4aa8c527a47ca494122e654285191864146e84d9c62324ec6e94a3a44645b88f1ba4dc838a124a3a4628e34c450c4d9051aa234858c51928688c8c521a38ca990526e3a46aa3a1866d83a51d1aa36c828dd2e599)
(br 204
(k 7 21 0xfa1aa30cb895526a3249bada46482929282226ac8db1354ec11aca8b117a2850b0c32dc09b95665a3238c6e94a222254468b114219e528c31c62224650d1ae22e4ed6d14d3146da6224a1ec978b720a5049b8d51d28e85b9051862cc6d8d717e374b9)
(k 8 20 0x15a22635c619375b45b4692322041f4a11a250444d590dd41442c828e32762c45e8c916e30c6e94a09b2cc2ccd7226314618e34c42ac2cd3723248c718a120a3246aa3a36c4748c8c31b64c44193716635c5f8dd2e426c989291424dc6e8e316e3149590b1d21d28e8ac9312764d4af8b723a928af90b25e45c8291d1ba32462a1a0ea32c9a91729e47462850a164146183d94a2dd191b6196186989071122cc6d93b1ae2fc6e972d5889889ada30cac9251134ec948899a90fa8589496d276388aca6a1868c86196e2222dc719051ba5285b8b114a30c418891b6284718659131ae478c54c44447488924a48c86919142414648d54743148c8891b62cc838dd2e5a5))))))
(br 27
(br 210
(k 7 18 0x15619e858b71ba48c3d90711d1ae50c5b8a117259891a5e354374e920a18a2e4598d11ae324829861722b45588d21659c295430ab2dc2ad531663146485650b20a9b84d8b920ccb0c50cb2dc9a9431ba718618b91aa6d8e7)
(br 204
(k 7 20 0x889351d241c434688d719241cb31ce38c30c6b8e31922cc928e717ea18988a1a5a4148692924a6586a9b61d24948e9892da5c86d8e320a344ac86914a2e49592926a374444e90b94948e96e0b74742cccb2da57ca18ad20e39c748d1314087444cb11130c2e5610b350c9a90725e4dc9191d24a36c73883a0a1427487146435c2651d1922944452911d504629492b21ae408b11ce3a444c739a23750b)
(br 207
(k 7 21 0xab44422688888ada678d517a4d4749051c626a648749721c68e8889291c6618658e31862fc568d117220e748ab26a4746e96e09b4ec48cb936c13630cdb24a38c898ad20e3a4c505996e3a49a8d11724148e8c517e27c9187d11130c5e4599ae20a9b8618cb44c6da3224a1568c93b23a192868d50cf2045891311330c6e8559d22b268821d1d1ae4788c93e858e7)
(k 8 27 0x28627a6196d16d4dc6a88697e1c64383296617e3e85895a1a430d351112948e8b68bf35c26a558b117ea08a497a2be5c8719ba26a918c90b920e3444c4e3252494aa95f1112fc7493523a3246e96e20e36c5f90d1ba6283d88899625426cad18a4acb38e924a2846da32061a228c971162344868bd1194dc5852b10d324a08e91ba18682a1639c2345591714a41c9295526e3248e8a08a1a2e36c9491123a828b69ae2224d492a262266e8a18d52fa564cd93d19248caa9372924a4af941256314bf11117e3548e8b926e5246d955252324628dd43444426cb30b34a48b97926e53c8e92f1d24945090508d1c46da3216e1ec564c512630c6a8cb17a3229b8c925623aa09051d237468a1639dab))))
(br 162
(k 6 23 0x4146d8989564ac6b8a12aa2b49b90716642c948c923a17a42d250d72fc7488291d17286886a261962946b8c51722c2618a11b63a51910b2266e8e7)
(br 207
(k 7 23 0x42d1926a48c4c92f1c6414b5898a7623c6a9592265342b41ecab03d95652881132344a98c917a47c6a8e34444c48c90541c30ce912311326c6d8d510e38d2509b1ae2fc6591710e1f4828991aa3146d8c9434132628cf13e224508bd2561f49d91319235452a3a11235436d2314a41c989131d24746b8dd1665c8e7)
(br 222
(k 7 22 0x26244ccf17a3248e86594a2225b8e91ba1728388389b26a4bd250b721c5350524613644c8e8c52627187484d9964449d90513e48c690b922e47cdb0dd22632c59a1625216e5c9371aa3a4558559c6324354bf30c32c508ab10b4bc9294320e38c5c8bd1ba6b8e7)
(k 8 26 0x4ec4651120e6a4ac9131114c444d250c3354748888bf232374828c918a1ae55a1a1862dc989c62823a49890d2322945e9051923551d13136c24641cb717e50c4d8a09b635c6e8b32e435c838d526e5549e90526a4a4a09490fa564465251916a4294a19c63a42ac2c5251c6314958e94c4136588b314245c8293b0fa42c628d519221d0d0e911f5049190d2322945e9051923551d0c536c36c928ad1aa3a448d071ba2ccb9694232ca94d1aa226529050ab56492894b521ba718e9088ac219e8c92924641c9b94d24a3a53109f16644c509172764146a88d21631464a1a11e4bc5b8e91aa8e89d9b6196354389312925846d8dd1662b474972cc83e855ada4ec918e922e374a690720a186ac88c8e31ba5282c4688a52328890729a11e928c51d2988495131aa3244393b15635d0d0b313735c748b71c68e88f9b62d6494568d51ba41c74972bd8e7))))))))))))
(br 177
(br 21
(br 135
(br 45
(k 8 21 0x948cb2164dc9590d226196a193513531429467a3a22e5f859a3239c2645b8d530c4a46b90b1963742cc659d2232958e717e2568685f8cf14a464538e719689b92186464898e71961ae858bd1ba2622e46e9d22fc2cc6588396e42c6ba4a1aa8682dd251964148ca562621868e90d1ce62b6213622ea191120a4ec859190b319e748538cf474738888d519642c5e986c086792b1ce20a5b8c323a5acc789f0e74ec8b859956186918739234d42ac61aa61d23148c93519639d1311924a2f4748dd23a85b3238c2dcdb)
(br 33
(k 8 21 0x6b86ba763a48f90716650c8692b11d1d2465131ce1722b4a08bf16e2cc539131d2658598c336c24c2dcb319635c4d8a522245c26cab26a22e9190523239c32c6b9862563a49291d42c4c42ccc336db10ab19e2ce918c320a4348c94309b4ac7384689493630c5b91918a658558c317a3a46e91d42c2cc619b6cc86b89b17e4ac8293523239c354c308314a5b895aa65ac3d86295617e9185f8cf1ae32c73a2615630c9d91d1aa3747489f42c2cc619b6c08e3)
(k 8 22 0x6b89b10b2ac898e90b74749186b9861d24f8bf0c94347383a51d1863248c8e711e599170c336c4444a4e920a3148c9171ce1722dcc31435ac26cab12557c4ec59a3a1869188c92b1ce9a8598c354c33c748a717a32c73a261ae4ac7492523a8585c8c336db113b1663148992918627c8b9530ad4645f8e711d2dc35c829134ac47488a4619e44c73a6a2563a4928bd16227c4388f23a8586189b36c6eb32252464898558b33a45f90511d434958e709596e50c7491918a6585588f23a3546e8e942c1ec619b6c08e3)))
(br 115
(k 1 0 0x0)
(br 162
(br 45
(k 6 17 0x4148985ba463145394317e45c9d889a16065a8253cab1362cc5f9ae0bd2cc2ace94746488292323242c8b8bf30c434dd11320e4146e9c615a2acdb)
(br 33
(k 8 18 0x38c48d0722e36ca18e917e1b63250d10b18638c6da0a17e38c85a2622232c688b32264aca18db1d28c8749ba2223249e93120e2847494326e2fc36c64a1a21630c9a8db1c68288692322242d131412864ac6d9131d28c8749badb8494bf26e4648285ba16256494868b923e4645f9ae32444c74a3a22245cc310d3744748892517e7189b9b6bd8839052324ac4ad0d22e16e8588b90e1362228ca461366d8c911121638c598db1d26188b85fa46465130e937599)
(k 7 16 0x11f20e2fc9b91921a232898828b34ac32c82a1621a648598bf186918749ba1866d871888a46324858688a1494a187197e3a436c64a1a26a1ae6190b1b638d0510715a50c9590514244c6d8e94643a4dd6f438c869111b615636c5891d1c682859a4624689827cd714a2b461a161723448888912a2fc9e93114236d190e9375ab092a465b4a19370bd44c5f9551d2192868618db1c64d485a0a26a1868891d28223c5f8d114236d190e937599)))
(k 8 19 0x1d22268890d20e42c2cd1919237482845cb7262354748bf26e61828505226374a09c624646441d0b26e4ac4651316620aa18e91ba2465f85f91949444c828dd2827186a8a19c63a49b8dd20e32c8691925619630c74a1619656c8890b1ba465130e314254c9d92b4c5b713b15642c465131924745988ca863a46e89197e1ae2fc8ca4a2263746490538d8111f22e32c918e90c34645990d25614a8589b923216465130a7375b110c53c4953b2626d8a191316e226918bf0b3464648d71ba414464829171aa3a45f93730c4dc828c31ba5046b9c636c5b))))
(br 159
(k 8 23 0x4a4748cb1864ac8b9372da1726d94317e324738dd0db41435c6e8c9136504e30e72268683a50f186132718db21a39c6e98a19636c619134642dc41d1d18637473a1618650c718c91ba39c8290d16626e26d130ab48c33cdb09b12536c719051862fc918a5192374b711d1b6958928db0db41c3e8cb1d22b44748f21a21a8989531432c6d8c32268c88285ba3a30c6e8e742c4312b19e39c948bf1ae50c5691126e3748688ca26216838619aa17e464649960fa2825c937142554a18dd3a44446a8d723245d251051ba35ca09c61aa6d8b60bd4446a88ca4641c628bf19e3246e8e722e21e74873a1a1d21aa9289b2224651313b4144c4db0c920a504e311323a374738c342cc7)
(k 8 24 0x2564d85e96e464648e71aa21c1f4c30c323447ca50e73144ad5303e9d233d1d1254d46e86a8bf48c474749191ce32d131311866d8e312b2c24a4a98c311e3546e8e942c44c8c8ad9d226c6786aa1a35c8890514a39c464888d530c2dc6189b31e2cc74859a1a59c3b913232314cb0b91866d8e30bd15614a8c8e71aa30c748dd42c370b721a46448cad1aa44c8889791921644ccb1131968384d8871727482dd1d13642c6b9174947189d9b62d88890d20a4bc444c3156354af8cb0a520e5b8988e21aa928989b62864ad190e724a8582b4d117e2346da6a38c50c8c87d3a46e87490b16e30c7197a23a2646d90d1ba2245e8e7314c7)))
(br 189
(br 99
(br 135
(br 51
(k 7 17 0x2324ecc32b61ac4d92b0a520a354cb0d718626c5592318c32c4d8e71868989b98324630c948dd42c4149190b22241c5c9130ab32c6185f9aa172748888e92dc17a5c8589ae4d48c89b1ce92b3e12330c5c8b72b626c4152b18a1ac294828d532c2cc6588313630d130b093735c9d8c32523750b604718db)
(br 216
(k 8 22 0x4c42b523226584868711aa32c4c4e91234144744d91949415a688bf1ba9a8748e717a6286b95324630c948dd42c6d8e31411864c47490d23256c2ac5c9734ac358529051aa6584689b1ce2f45886f19629c61a262a648c5e92b27630c948dd42c6d8e307c4ac568cb16e474388992c25346e865a1a44c44465a0e1966a8db1c610e7485c8d713639c858db4945b0e919639c6a911156294438d72464143a51d1132466187491354c35c919531864a46ea1619650c2ad2318646435839cb34ac3a5530cb1aa494538e91868985991d14a30c948dd42c1f0b722250c9191d29a37486913111196838659aa10e7486b89b17239c6aa4a2d89595b0b332c528d72a648c6188c8e92921bc738a71868989b91d14a30c948dd42c431b638d9f08f0c611a5689920e35474842cd732c1f4209192623888297216630c5296e1962acc519723244c838e9474718db0b318644c6588f24a39c6d8e326d81)
(br 45
(k 7 24 0x1c43e9192b62045f89513e48caf8cb1c636c8586195623c20c870dd20e4ac688ad1d238c8d0712e438c569251964d8ac93b23a3746196e0991d226d1d232434738db3144ec2352b10e2ac4d86aa464146184d8c3444354cb0c31965b8478cb42c6d8e367c1325983d98636c7190b08d24c294d50d521c0d41d0a641c7488991e16635c3e8e22325c8718ad24a32c9b06d97230c5e91d1ba5b87190d23242c738db31581)
(k 8 23 0x9589d99635c4d95324630c3a4868e72464751306ba3a4ec618dd42c30cdb1c627632c4689f10e4743d8ab2be4d4618c18c32a63550b10d5342ccc51ba1968387496e1862ad231b638c50c838cb0f623c928e71b638c9b6044445992520a2ac6e9191d223286891a3a1966284d8cb0d639c61a2614a18a8e93b1864a46ea16186186988e921a4644794f0b74ac30c6b1171aa414cb0d519e2f4438e7186898c195324630c6ea16ed8e313536c414495231864647490d0e9474494868e7246475130d70c54749d8c316e27c6ea161866d8e367c07))))
(br 171
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 1 1 0xa5)
(br 95
(k 2 2 0x718d5)
(br 192
(k 6 26 0x26235c0e50b14a6445c9c12aa624b6871276142a1855a6a3144693d2525044951721a216136294cf18647c5ca321b650d4f12b24630c8f8cf1b638d0512344c4646d8e311a2cc8f)
(br 162
(k 8 20 0x24a1a28891d2aa3a442d3720e43430c508d118a2e48fa321368988c8cf53c41c6592f2fe56c1789f1aa53c8f8cf1b638d051112be33c6d9431d238c2cd071195fc8691f26e21636c6a8ab282508a1a9e21630c6a8b72fe53c8f8cf1b638d0511f44c1f0559ae38c464c31191c41f4c516e2e433c831362328f861a2622650d4f10721630c6d8e3414670b311d25e5586594a26c6d8e30db1ae988919721d2618528c323450d4f12322241c678d516e36c71a0a186898862e65048f)
(k 8 22 0x18f2be13eb988ca5e62c27cab10b4dc30c858cb1bc4657f0d114a678959374ec26d1f1232be41ca18d112b20c9788d27a4a486ab25b447d130db2824788c86199ea782dd0b15636c718cf1864445e8d541448c35cad2822c45e87d2da4dc898a51721d233c6a8b1156508888e32dc2ac5294120e4349b8e323432c558db1c633c6191117a3550507c48c8c89514241c3e88e94a142ca89d93162c4d8b909b20c26d1f0a115638c86ab25b430d1311e18638d4f09499630c8f8cf1b638d0519c42c4c4cf186276bb86a942294504918a54745c88c92b5fc4651f10b1232ad5911923cb688ca2623230c718db276a78658b923a30c888d5414430c31062ac8c90b26e1b64d8988a51866784750b21c48c5593721a9d838d232164348b856942ca88c888a62c586ba3e22e4448e90727a4a486ab223ab688f91944c26c8c91e232314a1a9e0d742c6591f1c6354678db415db)))))))
(k 8 26 0x3d86da0e3a46a8632160f6b58cb123136a1886a5e17a2acc51191b6a7891a3e2822acb70e323230c8d0ab19617c4f97f29e47c678d51b638d0509195630c658e328236c958a1a2647c38d171d24a486835c5295a284628b91b647d191191b6a786585f13e47c838d519e36c71a0a03867855abe42c9584da0e19641d371114bc232558e323436d1f1721b6868678a144c50c6da9e15f564499172b6354bf94f23e33c6d8e34145b18718a1c45b88d1354dc8f0b31c6354bf10d3244748989b16e45c628d11c64dc6d8d519641c48ccf1d24a48685290b1862e46d91f4644ac618e316e47c9795f53c26c858c31b638d051191b6478c90b91365f8ce39c42cdd)))
(br 51
(br 162
(k 6 27 0x918c3262314a493d25e4d49b8e31422ac9590b1721562e51d1131362e5291115046d871a2e222648e90db17e8686b8b913634438cb722247c6d90741429432cab1863a4928a117e36d191051c66e8e7)
(br 135
(k 7 22 0x42d2513630ca193b11e4ac898d529a4146e9070c513233c688a11aa74855a1a39c4442954327630c30c889ae44ccb13b36c7185c89595648c618e70ab14a2cc3e8d726e3246199619635c5291d26e29c598c31ce898678d11ce30c6291d1aa2dc748dd42c1869d9b638d9f05c9661ae558c32324ac8290d1ce1562945987d26e324618d732c32c6b89918a474538b318639d1306ba4a54c9b9291863546e8e942c7184c8c336d81)
(br 171
(k 8 25 0xe919e2946e93717e32c32d131c622250c628e320e26c659ae26224667859a3a44d190bd156314529370fa414448571aa38cc30ad36c534618d516e3a4868dd1b65c8658e9232324888748dd42c32d0d06595682865a2618a6d8e30d12222346a8cf1564bc74874a32294c310d2322fc4988d28644c718c51362326188f9966bb7a1964aca18b117a4d48e92f222252918c91112fc4449916e47c6e86585999e83861a2619630cd51193a44dc354bf232928618bd1ba718829b6c08e7)
(k 8 27 0x2e44acd723e41ca189b2262fc33c6b87d17e3445e8b71922e4b313b13635c5c8c932c42c91a0a39c3a4888ab2164dc5c8d517e414c312511d2c46e8cb142354e308297230c679b614a2e46a8b117a374649051864d432c4353b18c3d8db1ce20e9188c956232af888897a1a464838e923a36c8d0b31423a85ea4a10e2ac868dd11232c5f8e71922545098a26230c7491d17e374b705898635ce31131964146b8b31b639c618659071d2494651c64d86592522251ca691d1aa41c32c8f13e504738b742dbd1071964346491124639c6185f8c517214a618b321a4946a9371ce8985b923186828678cb18654c9d91126a51ca089f1ce2dd0b1072626d8928b11ae2ac508d538d9f))))
(br 33
(br 171
(k 8 20 0x1f44d8c31d21369288594935c35d191595042326b9111c6374a50e31ba44c8c94d21a4ac2ace907d49483a6219e30c7492921a3245b8d547447cdb0db14347c2f9231860fc378ab11e2fc6e9192e47385b8bf11321c4d8c91ba54c26d2314a17e8c865a0a0a744ce30cb16e8584693b36c0f68c8e9111414558c917e18a71986222464918dd26e4149e9411a12464146e9534bc2c53118a0bd4451d09b41c719ae39dbd0cb14a39c3a4c310e11a558db23a17e1b62fd111ba4748394124a39c9b10518636cb91354bc32c6194125e444d70cf1a22fc618b920a39d190989721945e88d14a3748e96e23a2ac44ce31b64f4869191ba39cc50cb0a54648b9591254bc499531d2444a389ba824d435c619131ba9d8e716e85b02216222918bf21a4ec465130d526a9b8679363246e855a0a21a41c858cf1192944d913192658b393b26e32c6a94d16e3a46498624a41c89935222718ad9b639d45)
(br 135
(k 8 19 0x2ccb71ae26c619050e92ac5f86190b4442cd0d1ce10b35cac88d27626c464c320e44ccb0b71866d8a18b323a33c958dd14a1966b9231ce30c30c658e916639d130ab26e4a46a8b71d230c6ea161864c4db6c450c474b31194ac5f8d713639c619230d716626c658c31ce898a793b23a4a4618dd1aa2dc74a161aa30cdb1430d532c5593b26a23447435cab1aa4a50b10b29439c9b2a6216618619b637436c85a462324745389918648c928e744db10a52764ac6b93513639c619230e919e30c6592324a39d130cb1ce4a4618b71aa37474a161866d856c08e3)
(br 162
(k 7 18 0x19685892a2645c5f88ba864bcaa8c908fa4638c558db216325110db246838e90c917e86871883a5e45ca09352524ac8f8db4142b4415431b65ac9290723e3a5191051c66e8e711f22e50495892a6e50c838db09b0bf44c8593725633c38d072823448fa463a43245fa1a15638c9193521630c4dcdb41450c2b45599e30c6d8e9464434829ba39dcf)
(br 207
(k 7 20 0x30c598449c648c30c9327632caf8db1061661c50b0c3196294ab0d723c18c388471c64ec87131226196528db23436cb910d22247c438b320e494738e326c2cc618859963a4689311b639cc50e90b936c718ab25e42c6196e2224bc468b117e4d438cd50c941c374bd0a149474852a320b333c5f8db1ce1b6658d52b42b4838bd2a6354b910d0c9444828e3232a187391923a3a49298a0b936c748c314a3747190b2ddb1)
(br 222
(k 8 21 0x2464ac26ccb0a7234648c326a14226cbf18a1aa928a192b464738b713725e51c9d8c33064d4a695328239c5ba1623e53c679b62224946a9c6226374839d226e2cc4c49d9b639c5f839d7d44c2dcc30996a4465671052847185f88f1723145ba4a286958528b935444c618b91ae414529191c66586d9372c2354718c917e8388991d3a5b112b1863546287517a474648dd11d28444d230d54948289195639c5b89b8aaa7651c918d523a37432d072a64d430d4d16e50473a1624630c739b611154ca193b1ae7188e87d3a42b)
(k 8 21 0x18644c32cb326a3a48c85294217e6a8a191e0c64f83895a286718db06b8c655855861a3a2946d91a1aa32cb910523a2e4618db2dc41c749251b6464868953144448992313e30c8f8e31ce2dc53cdb26c2c45f849a1630c92886a3214a5588ca6239c6d8e31192226b8888c310748c738e31b64d8888ad20e354748db0e432c618db2a64ec6a97217d444719051ce36c5b51f232a18748db23239c5e9253144745c8a518637430cdb2165bb6209b1ae324cb13e21ca987b18639c4ecab0c348c172658b318654cad8678f614e9d859a4a2326b86198a1ae438e744c1666b8c32324d4a395316e50473a1613630c679b616e444928d538c2b))))))
(br 135
(br 192
(k 7 22 0x558a71924746e8e920e23c4f88997e1ae5983897219e3a4829230e22345688896230c9b0ab0c350c8c90b1d2324390bf1569a8e71c636c2ac748db21630c8e8dd2dc42c739171b638c5c8dd31430c2ad0b1664a449861996276748dd21a36c718928e918a4d5131111ce38d430cf186194868b91ce36d190e920a21c3a46b92630c7197ad888990b0b33a48b94314e4ac8688c97e41444c6b90515645c8599639c4bc3451116e354c31b638c2b)
(k 8 23 0x2261427491d2824442cd2326a196859050cb25648cab05f99e50c438b9464738a191116e354c309b0d532c6b8ab27642c2ad2311721c2ac59aa61562cc9f14e2fc33c748a7196898e70cb2222dc6a986d885993b15642c9b859a562fc3a49292314a23c6ba2629c45c8990b32c35c65a8639c4bc888b71aa6185638c4ecdb10b2264744f87b10e3a43a54114a48c35c9da2219682852a322a63a49d9232ac7386b91116e354c313b0e926c475132863149a92b19245c858dd14a23a3a4598f6136829191531d24ecab113156918e71192222dc6a986d889d9b638d9f))
(br 162
(k 7 19 0x1194445590b1d229c8b90d0ab2fc648dd20a20a2fc558c932c4448c8d5132314a68b71d26182f92917e57c47941166444e313b36c738419051c62ac47888a1a2865f871a2e136a08748a54d430cc90bf3746d8e709f166172618db24a39c74a3224a4748893b1d236c648dd2dc17a9191917e374738718cb1d25598a0c530c5689320e3a4738dd42dcf)
(br 207
(k 7 21 0xa50d220c6d85f19e1266190b13e46427c810bf15a39c6d8d525430cab0d723c2f45590e17a186658ad0be41c7493b0ea38c6d91a1965c8839111d2534a089f23e48c928e71c64d8ac9411a2284988db1ce628558dd19630c858e31b65b86790b18637433d1910d2ac32cbf0ab15a3552b05f3a42e45f86a9963a4a110b17e9d8e70c336c2c4888d5494444ad8ab38c374858cb15630c718db2ddb1)
(br 222
(k 7 16 0x2224ac6a91f20e32c434838d528649473a260d72ac9788f12639c5b8dd13e41d0b0c336c11ea19251aa7186a894a3a4c4e911114332c918b311121a222a18d51ce898598cb4944ec8e8619ae39d0b1ba25e32c8591141c30cdb11d0fa3245293138c30c6e90726274b62196234508dd2461a261850ccb4647390515619e32c528e716e37483a161866d85293b1ae2f4559c6262444838dd3a42b)
(k 8 23 0xc31ae374838e91ce2525988f14e14a8c88595a36c23ce30632ac1a2618bd20e3a44f8c90ea38c6d91a186354659721d24449190717220e5f86e8ea494738e326c3a48c90d1b639cc509b1074745c8c31b621641d3b0cb2169796e28632c8594d23a26a9d9a90ea48c43465a5e23e6a86b8cb2844646aa562161c48c91123a2848f11136c32cc50b12223552511138c44c988dd3a42cc6b8cb1c62fc6a90b1b683874871a0a3448892f24a2e4858dd20e222ce96ed884682cc5f99e35d1319248c5590511342c5384152b10642ca394332c73848d1315642c9b8b91aa414c30b936c35c8892538c2b))))))))
(br 45
(br 213
(br 150
(br 21
(k 8 23 0x44c658e32562b4af8e9111494948e7143166918af9564744748890511a38c64a6a113136a1a0e1c657d171b62b24ec52911186474b71071ce36c868a131453ca988ba5650c868b91b639d190b711332c6191d1ba39d0b1071964ac14a6588f1254648f8dd17e2e42f4c526a898a98c32cc30c4c8ad2562cc354cb50c73892881282354949351ba39d230b936c4446d92519626ce30ab1662b4e96f41c4234d50b923c4c8ad0bf4ac30ce922e4347388899636c30c828e31a24446e8db2dc41c738db21a284c5067a262266194317236c73a3219e32c618e742c37)
(br 216
(k 8 23 0x13515944445d6b44c21689a86196a79770ab276ad8899175cc4ec85aa64c46e8e706b95654c948dd23e39d2314911f136b693538c20e6b92521a2e4a795b2621569d88c8a719e23a5586a94250c98a263742dc8389948c738929311ba284e307109a1f45689513239c6a8dd20c3711914a35c41d1d20a47c868b911d4eca0886ab24c46e8558c348c32d251ce27a4c4528dd38d9f0cb11e50c718e72cc354be8a1a1a474509050ea19e9d8e716e19630c8e8d728237473a161564a48e8a12cc2e4559531aa9188b8e71aa2dd250b1142294989c6de8658b716639c6aa561866d85e8c515a2cce9)
(k 8 25 0x28648c8f89b0712b4a4997312474af89195f41c7484da5228692889a1a1665b52b08d2be8b8a18e72be4d44692920a238db0bf1723443a8a124a53c7383946432c344c317a54c648dd1ce858748dd29e42c658db1c630cac96e0e94749291921a628a18d513226c5688d1d2166af8a195b41c8b90d12f32c6d8568b928636c73a3219e32c6494120a36c738bf4ac4ec558cb1c636c619592dc3a44d8cb18636c7398a0cb44c6191d1ba39d0b0dc38c658b322e2ac8993b23a32433d3517239c1a28890517238cc311328630c73923276238db074a7638c558db2dc3a46d925286434c50b718650c958db27a284b8a320b71f4ac8a51864746e8e742d9f)))
(br 162
(k 7 21 0x2b29288589b172235492625046d8c327a2fc6482cd2315644ca08db2164d464a220c944471a523a442c64a1a19622e7190d2162ac6da0a14e33c5b8751133449a8c318a50492844a3a14a508b91b68c8e709b1d26e86591f2764ac74885a4a142598c90cb2168685f90b19e284b988722e3548fa2619641c678b317e9b8859ba1ae2dc839172162b4928d51ba91889850a0a4d48e9112527185c9b639c2b)
(k 8 22 0x19644c9a867a3223a8584dcab21c2fd3b0ab48c8288c9b614a1f4a19c614a6486291926238c7498624630c718cb35c4d45594123214a85889a7657c17249a46414718c91b616e354718991d2618888c320e2b4659ae1b8559370b121c5e88997e13665859a4653c528b920a17a142529c614a648db0cb16e2646a868a0a474718e930c44cb694318a38cd76042e4618d72b24348390b1195b45dd7316d4dc4dc8ca2623e3a461a823242ac6191321635474a3a11338c7490713e36c8ca62cf8749ba20a2268c92925e222ac861a6a14344d231234ec35c42d3b20eaf8828c35046489d8ab18644c858d51d28e87193721a4646da621d26eb621562e46290715a3249b8d52522865f88588ca26658898cb4946e84d8ab3a414e528b713630c6b9c619642c629191928688c9b6158e7)))
(br 216
(br 159
(k 7 30 0xe91724a48f98b2d64ec508d51a2564528c924645c7388897e2466b8dd2da2528c8cb1194ac2e4598cb41c465050a19668689890d2b22fc6a96126e524918dd0cf4651312d1964dc9193b38c44c748bd15a3442b4b114a37473a1629e354db)
(br 135
(k 8 26 0x9d95b27a584a18ab25249423a74a225b42dc61b16414414cb21a2b68c89a923286958959431073a4618dd24c142749591292f4658c31aa39d1311d24630c19e8c8c526a48c61a26a984986b95632c618d51d23750b097986494918ccab65ac6a8ab26e5849496d20a20a6590d15b1728c8b6b161ce32c6a93b1069589da6a23a48c61aa628619e8c90d1a2494618d51ce898c189b19630c6a8e91ba85b6e1ba32cb586596635c958ab0b72869d8c31251869188c859a569a8678e917a5c4618d51ce898619131d23755309319630c6a8e91ba85b3e38c53cdb)
(k 8 19 0x9189ea264dcad848cb313e30d430c32869d8748dd20a4355315323ab688893538c4c48ca2e1726d86e92318638c559191b65b8a18e71b62e4648cb2323552b0e91b632cb091921a494c508f25e21c5b97713e4ecac91d1ba39d0b0c311712959d1308d1ec559531135f4444db0ea2864652b11323a4a48b8e74ec465251172227186a8db186918558bf1ce38c6da6a2764745c8dd2322324152b1b65b8748db2324349298a16230c529071922f4a08c516e4746e8e742db7)))
(br 231
(br 135
(k 7 21 0x1564ac41a76374c58cbab62565988392b0be1bc6a92f11a56c55a4616e3d9191961253a48284c98646473a8610632cb69531664349589595648c6314f2563748696d23230c930b31aa2ad350cb24a4647493114e30c688e744c24c24cab19630c6a8e91ba858e314f276464db)
(br 159
(k 8 27 0x186464478bd1aa186658e91923144651d1ce2e46e93720e20e95865a1a25a2868892526a48c9b8dd2328985593b41441c4d8cb38c20e564b0a264d4508c52924dc959292824345e9051d24746e8e742c0cb4b48c8bd28e31459a263246e92327627c9489185299e3246aa3a29c44cbf11117a41cd70659aa374b88d117e504b920a08d1623245ea224bc9b8d51321a2749861564dcb99412464ece31cedb8a18ada2647cd48a111343495891b125047496d23a4a4444618e720e8c93b0c325e50c9196b20a11d350e91966285e8d51ce928a99231ba2fcb7131117584a391f13648c9497138c1965291d1863a46e8e742d9f0678bd11a2fc5b93b1962651123a5046492b1723a457d0d26e17e465071ba39c48c6ba0a20e494a193538c48c8e8a51863a46e8e742d811071aa2b4db)
(br 150
(k 8 23 0x262222618e31ba33c738c91252225f882a3a1a29188ea5623a41488a6a222434b308d1c657d1708d136838db0c32be44cb90c31a236c73a320e34c4618532e24bc559191b64ecb7074a3a4948c90d31435c39c9b1862866587d1a2504a9a161111ae5fd131c62e48f8e924a19686850d5f13e48c959362628e88e95f45c6d8898c328636c73a3219e32c618dd2a639d0b071a3a2e4858c31b64ecb7074a3a4948c90d3159f0ab1864144d90d2562fc738b31d236c444468e94d44452508d136718838cb1c64d46e8db2dc2dc508a517239c2e4cb28636d190e924a36c8c90d3142526b8dd21a32c738cf161504a98d542d87)
(k 8 22 0x28644c718b314366c5f888ad662c9584d9961c69b88b9923a44dd0d0cb1c6474af9354143a4dd12536c738528c515a2e47386899e20e6d88891228250a3213b2b46b8c920a48c629712823a46e8e742c2468891d1aa32c6192b1c64dc074e912b3243250d0cb1c6474af9354143a4dd1b639c2dc628ad17239c2ccdb0d133c444891428c85ad2328654c498c31d237473a16cf89793115b48c5596b1364dc9591d18a3a42ac8991726e9285ba5220a86861992222415350e33746d8e70812be5242dcd118a4749490d17239c41cdb1428c88c89195a39c648c318a4a4748dd42d87))))
(br 109
(k 4 10 0x5b8c31c62849a9611562cc658cf)
(br 219
(k 8 24 0x2be8993720e3a486889a3212685891a763246e90513113232c9b8d51d2618979612864ec659c617e3545c8c527a4ac50859a4a16e5593713150448d170c332c6488890738c2cce9067a6e868658e322e4ac8590d4142542dcad14a33c5090d1728c8749baa28e711d10630c8288f1262ac918e70b92cc86853899186186658d523a18621ce91192fc29d070bd1aa928e744c2b26193b20e24c8e8e70c32dc6ea1627626c5b93538d2d1110cf3a49e891a4a4a448d8b14356cb69050e932c869190b31ce958739234d43a4678a514e264618cb1ce898658c31aa3a46ea1638d0f)
(k 7 23 0xbf17a3247b1362dc6289922e23c5c8d525619e30ce91ba2568385fa1a26221e8686497e5048c937252658e713b4144dc285071ba414e30509d2464688ad1ba39d0b0dd15618a33d132a648c6b96d2321568590511f22e4dc8992f1ae6185988c98642d4313111144c748a11924dc9592521a2e46b92932c41c659c639dbd))))))
(br 115
(k 1 0 0x0)
(br 39
(br 162
(k 6 20 0x858678ab4448395f11e3545c8959132fc4d8889964dc648db08d162314474a1192718e90cb0c335c718b11a236c5c91d414324959131b6868838cb16e3a423c7124a0a52cd0b1252846da321d22b4dd)
(br 150
(k 8 22 0x2e45e8b129a4ec988ad11945c8e8d516e56445d250cb5045f86b8cf16e12a6191923a34494a22156474988dd3a4264568d10fa324628b91aa86892931142374e30cb20e4645685ea4a1726a85ca52252b094117e14a156569191a21f44791d2624a43aa2226e374558873a41322c42d2621f4648c51723550d0c91422946e9c6de8a189b1962868992b1d2226928748cb45c3a4c50ab2568687491a19e8c8598cf16e2946ea162263a4979232163548f9051c66186e27630cdb)
(k 8 22 0x23e15a8c9311722469291d11935c5b93b2824ac5093711941c474c91d22168286b91318a3245ca1a2326d85e91d2763546b86a9867184d9ba2462468894119e2fc5b92b14257c5c9370599ae38c9a89b494504cb17d3a44944685d15a1d2d496d2a61c49b83b0fa194478b946453c9d92b23a41caca0a17e32c898c91728684d9b625618685913156494504cb1361862ac91a0a2d644c8593b4a44c4899d22262e50d12336c30ce310d1564945f88ca2238c32c8f1722b4d76f448c8895f28232c4c45b8b946444ca112b41448c8c8d12262dc52a16226718c91b617e4146491916e38c749861b85f8b737557)))
(br 27
(k 8 21 0x22257c8691728241c19e59a3224644d0b1923748288c88323a2646294d1922328b95f2d642c828e930c354838bd16e494e313136c26c678cb18a4645288e96e41429489a162766d8c9113232294679310ab3a4649860fa44c5e9c6196196858ad2222fc9185ea0e17a928889c66b8749baab845ccb20e414978c312948ca186aa764c442cad0ab50442c44cc326217e42d3b0d148c8e886abe4d450c9d9361d45ba2222e4443e8dd1964c4e91112b24c4a68a11aa928194b11423745e9c627630cdb4b456c35cab1423148e8599c64ac658899362569493508719e9b8c91b615a4950b1d21b63250d12313738c868db25647430d0b41433c414b912a314388c30a511448c8386198a858a094236d190e937545)
(br 92
(k 5 14 0x828db2462ac599071061b6868619ae44c2f4c51052845f8dd)
(br 109
(k 1 1 0xc3)
(br 162
(k 6 23 0x29c598c325e47c42cb117a3145f8a116e26c30d3b1134ac44d171aa23226d251193a4648dd0c520a41c5991138c2fc6587d13e3250d09b0b135c678c31d23551d)
(k 8 21 0x41459d1120e4742ad411135648b8dd08d4c42da8994343435d250d71ba7185893115a2cc4f91d26a3888e8d71868c8718bf16e474619361ae20a6191d08d41c3b8b308e32c4d882a561c635c6321a19e3a4659591868586b8ad4642226b8b126a26c5b8dd2942c4689171c64744c8a518689aae196226619372b227632ce326256c4a4b325623230cab0dd21c4448f9363a435d2508723226c4f87d1aa3250d10d12535c838e326e3246aa3a9f826d1d1195846893115a2848390d31433c628e91aa3248b8a51a23745f8cb0cf0cf2cc4d8a71622fc918d11ba89865a0a15642c658d50fa27c648c54343243e93113e2dc8e8ab38c3145287d17a38c5f8891924146a986de88e92322e44c9b8dd0dd25686861a0a19e30d1908ca2637482a160ae2046a8dd29581))))))))))))
(br 153
(br 115
(k 1 0 0x0)
(br 135
(br 27
(k 8 20 0x11d10b35c6e8c50a532c3e8e907d43435c710cb17c22255936216828e31b61a2354c310b20a5649291d18a30c7492b1ba5b8438b30b335c3e8a51361ae618888d532c41c61a0a38c6d89d8479ae3750b69435c8c8c327644c748b6a1a4942dcb694318636c6a8b12be31531125222354978b11d238d1d6644349d9131d22268c83ea0a3743753d29a2b2444a5061a7656c948a122e4ac918db1ba988988d749435c5292f1922f44c88c9d238d1d5d420a528c31b62c4898bf1ba2ccb9)
(br 237
(k 8 32 0x6b9191864ec898e90d52da869250e319635c588c314d2945b53b0b7314959371b6988889251aa4bc588e91c68e85b8c322636c599720aa9ae858ad2764c45f8b71aa2248b8c517a324678d121a3a4958a1a263744752311d414718db0d71c644c6898613644d070b7186314898b31b65cb6221a32c599352161ae929130cb2164d51d0cb1a25b88698a3a44444750b19230c67913464718db64c5b49d91311133c6e86ea0a5344ec35d19226529250cb22626c4f8b11ae38c6d86b98616e629374c416e8894d25e354748e34742dc619131b62ccb95ec35c2954f2765648988ca1a5b47488996d2b2a488c9595049285b89b18638c868db1aa2fc898dd142315310cb16e4bc6a9111d238d1d0b718644c6d8b32e5a5)
(k 8 23 0x32d1d0ab22647458a62196294748874ec9188998638c6d86ea1623238c8990d1a236cc51110b32b4478e319641cd70b722630c598db2e44ec464d72da44c6e89d9594144354d1594d44ec8c913294565250db18644c6ea6214a314599111d238d1d1191863a4598db2e5a50b71d24346d8d719e2c44a8d51a22fc898449861c6648dd0d723a314749291ba5e8658db1565686190b1192cc5594329a3246e94a16644c619191b65c89195927656c898cf1ba53437432d11226529250db1ae30c6ea620a132c628d727627c71a3a2323a4619131b65cb9e21a4bc8c9112b236c718e90d544c5b5251131ae30c6da621564ec9f0b718a2cc8889f1d238d1d0e31962cd070b31d230c8c8db2e59319525e374898cb20e1f4ce83eac22b2a68d513b23244ca51d22b29286d8d71863753112529a444748e34743a4898c323236cb96957b)))
(br 110
(k 1 1 0x10d)
(br 95
(k 2 3 0x2cc648d5)
(br 137
(k 3 4 0x23232c6a8c3)
(br 210
(k 7 20 0x21c294a11861068c88ea5e2826b88c91e21a4651f2aa23aa789aa7621641cc90c32e44745c90719e82826c91a3a246af8c319e294838889ae1ae4648f1234bc4c5550e34ec35488a9e2465c8379071c636c858ab41430cc96f426c619051722849b94f0cf4344c5190c33241c6598b90fa32c528d51d28e85090726e464659ae0c89190d2320de5587193e33c2ad4f2aa4ec32d0511d3244bc2f49f19e294c310720a48c598db2e437)
(k 8 20 0x42c4186d93624a5091703788f464a50a230c3a46b93723435d071195544454f0c34ec2ad0d0a12e4234538ab2b233c91865a0e344618db1c6828529921a2156618d726e41caa8749424345285289795626c6b8c31b68c861a9e14248d3b0a12e424c5c8e315636c85a0a1c621c839920f8aa8a126e2465c93118a26ca7861a32324464444cb172414719231aa3a51d12320e4dc8c9ae13648c6191912a2b43e8a520e1562169b91935c4c5551231569d85091153c284b90b918634471a0a1c664b7a26247c6d91d11d284719172aa3a433c508c31ae8c841972232868538659723446d8e341464a8a1861f4928e3276474748ad2623146b8234a51ae30c64a3213645c869421421ae5591714a5dc618678a11868c888a9e26a9d8658e31a282883992de8378ad29e2465585f13e26c5984d94f20c30ccf10523c36c71a3e1ae50b322321965089f1122ccb90dc3d)))))))
(br 189
(br 135
(br 192
(k 6 15 0x15630c9d8e921a464ad88ba56186358c50a51662248391926e6584c8cb25639c4d8c344c6d8e30889ae32c9493b1863750b)
(k 8 27 0x1328693720e26c7492523e474b687126a464b595b0b34ac6282944d96e3549b91932c32c7489b1ce30d131b638c2ac2ccd72462949d8c31ba858658832862cca99231d227635c61a221d28e8558d718648c6312b4643a46a8e713630d1305ea4a32c688c329a3750b1c62626d89291921644c868e717a36cc573c2e4a192b1362ac6b95310e232618e71255ac9a9230e71d232c61a2626a1669b92b1964a49d8c31ba858e313136d930868f64ec4d9251d2464ad84da56222358c511120a3548c9961d232c6289b1ce30d1312336c7186b91113b32c628d11863750b69430c4dd3b1d2434ad9190b34ac294889051aa658618a519626c5596b2b654c918c625632c4d8e71868986b86ba4a276658d11863750b1c636c3a48c91321a39c718db315db0c32461c45b91f11e11c4d89da5620e358c50b314a4748c8d732c1266588313639c61a261ae2ac658c318a3750b1b638d9f))
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0x10d)
(br 162
(k 7 20 0x5088ca462ac8b8479c636c2acc321a1ae5f8658e324630c688db4142949191318656c8388f13e33d0b10517e284b90e332446438d2310653c9589b23e19e8987197a41c868598fa4dc38c8c9421425c87199217226cbf0cb0a138c6d90b4141f12310b444898cf0fa53c48d1f1112942850725245c868c30b31428c8509723242e44d97e12626c8589195636c718cf4143d)
(br 192
(k 7 25 0x889231ae47c4448ba625644dd4f0e350429461a3244c4788e99e13e5f8494889ae30c4d89f1d233cab0c33244741f8a50a720e3789f19e50c6d8e318623a35c830db26cbf87191e1ae8f88eada20e57d59226222a78719922325c86b9132fc53c9192b18638c6da0a0f889850a3a4342855f282464464c30b918638d050e332426cbf0e924a5587192520e26c869131964646194335c3d)
(br 12
(k 8 23 0x12b08f42c838e924a434434b32261969b8509c620a4d84f97e36c294a786ba5e4c48890d1d230c4d8bf19e5586199210e30c4bcd727617c4791f26e2765dc6b94223aca898b161b64d88eada09b20d5922653c38cc90b12e435c8997e19630c718cf1b68287484aa4636c9587d2aa4ec7189b20e434465131194dc464559372842c4b90d52fc32c958c31c636d050c3325bd07c48c5685d11a4f4b694f22611a8e885a8243430d1917a29432c858c31aa434888db41438cc907b0a2126528b31d230c4d8cf2ac2f45c89b2fda5)
(br 222
(k 8 20 0x5ca0a30c6d8e322613642c598e31b69184f97e14a48c9791121a3a46189b17e33cab12314135c2b5190c31442aca51191942355914f1f44456d1234ec465131194dc38c55937136508509722225f8a992325630c718cf1b68283e142474a08a51861868c8af8ab1424348389f5644349b09f2e435d1f0cf5b448d1311923c4dc50a9e1aa5f86593b22230c8f8db19e38d050f441c958d722611c2351f0de434bf9370cf46447d5f29e4bc2e4418e3186354888db4141ec2886594a2cc748c313633cab0bd17226cbf694294c9)
(k 8 26 0x4dc828c31c644ca08c50ad0a52851911916e314868bd2e430c8993613e5f8db1230cb2948890d1d230c4d8bf19e558619922aa4ac4ad2312f63ca397f28623c67891a3e1863e891a764dc2ac9b8e328422298b16262b6823c835648994f0e332448cb90d72265f8658c31c633c6da0a0f85091d12344ca0919096226264c30a153c32c6d8e3216828719921365f8749252ac41c888e3262434898cb23230cd70f433c9b86d88d47c47d1911923c4ed2f0c357ca78418c31c633c888db41438cc912f24653c4f8e91865fc4d8cf2ac1ec5c89b2fda5))))))))
(br 201
(br 135
(br 109
(k 1 1 0x9b)
(br 113
(k 1 0 0x0)
(br 33
(k 7 22 0x9d92b1325ac4989f10e26c558d722254c619230c34141869d92b1962ac3b0cb50c26c658c31ec504ac8c32763750b13b196294618d70c344c4f92347432c7489b1ce444444c32460a532d0505e90535c468c31ba8583a489a7626e859530b930c41c9f1352c491a3a0c8838e926e4f49496b24a47c979192a614c9a867a562cc6192313519626c61a26196a18559352822946893723239c6488d27630c828dd42d81)
(k 8 21 0xcb1863548391d0b73a435d250cb1566289b0cb41450d1114357c226658c330639c5593518c30d530ab48c2324dc449ae4ec618dd42c196b9855a562cca184c9865ac9a8658ab13639c61a2614332c6197f1ce60cb58ab18c50d5f0c354c2ad2308c9371126b93b1863546ea16c08658598d650c61855a46196318b709622232c2ad231d226a828b74ec4ed530c32463d8828b31ce958928c51a232ca185f27630c6ea161062dc59861a861aa95888a6a5ac5592313518a23ca192313639c61a261ae1ae598c51a232c21c5f27630c6ea160c84d88315614c928b323e4d48c96b186276a19230cb15626c738c344c48d531432463d865a5611e2cc8e8c51964ec6189f1ba85b021599f))))
(br 115
(k 1 0 0x0)
(br 171
(br 110
(k 1 0 0x0)
(br 33
(k 7 15 0x20a156618629ae1ae379191052842b468885a225286d9062fc354588e3186898c91131d2464918891862f441d051928e8558a516e30c38d0509b20c6488c8e917a30c378ab19241491a3a2fc414a08830ad57c508c517e50c8c9ae1e8408e91b64945690d1622cc898bd17e30cb910d0cb414918e31b633c44cc31921625048c93122248c64a3a24615a528b31d230c4d97f13e33cab0ab2fda5)
(br 21
(k 8 21 0x46421665a0a20c30d232b62264d87b1192565989197e38c6d82891306f24a8593b13e2fc8287b24633cab0c33242468e8ab11d44ca791721a30c1ec618cf46438cc90a12e426c5c97e10732c6191f19e36c71a0a0e921c35d3720e2225296d0d230c3e91f22e434294508ad18a8c8509721aa5f8858cb18636c71a0a18664b7a1424c426cab21a45c5291318621630c67a3218664850972192354bf05299630c4c8db19e38d056043d1131c626c6d94124633c6195f0b91c630c6a9111b68289190d23233c6d8c32be2da53c9d8db415bd12321a464678db18657c14a658c31aa4446da0a0c8c91372323a4889231928e832ca5106314a692521a25e598771362043d92307e5fc4f8cf2ac2cc5c89b2fda5)
(k 7 20 0x5288c9ae44c9d88ea6e26c5e858a1a26e4687d1b638c464c32aa1b630c55a461365f86d8bf2e424c5585ca4630c718db41430cc911920a42c6b88c96644c378c31c636c2e4718db48c44c8586f26e4149189f19e558719921662e44d97e232414858d71192cc8986f186216918c91c636c2cc978a51962dc9a8c313648cbf95f13e33cab0b317226cbf065a5))))
(k 8 19 0x832162cc2ccc31d247c4dccb24a20e8c92317e2324ec629ae19630cb90cb50c4dc5f92323226c61a262d6718989b625e33c9193b20a156156a08e316241491a3a232478bf1112462b4479071c632cd711318641c478e32462fc6f0a532416e419052e44448693720e45c508a52161ae8c86193723226d13192312444a690d1424946a8e947435c5c4a0a3a30c30c6ba321425c85ba9e4ec354bf0c31c636c85a0a14a64b7a2562768f90d26e41c8b8a114a1ae8c90b088a464644d8b944c648a08ab0d748c64905475810f44445591323230c6d8b74c46e85609b44c8c84d9192468e9730ab18648c690c355448c5090d2566b89591353c9d86f0db2e4354bf0c31c636c85a0a1112ac858b31965285299237413))))
(k 8 24 0x2f46b8a5172324464c313645c5cd050d72262c45b8c338c17e918e921a4146795620a6d89f8cf20e27c4785e9262dc2f87d18611e33cb31928585090b0cf46488891986434648bf0c326c32d05099186718db0c30d7294598cf16e26c7495619e16e50843a4644c9b89b17a30c86865a0a20a7184f97e36c294598cf1863a4ab0c3325bd083226246618ab26e4345f865a0a2325085f90538c414db12316e41c478ad18a11e59a1617e64a8a1ae414558bf16e2e46288293620a30d191b620e23c464a120a858828a11c63a45f8db1f4294c914120a36c858c921d3f0f44dc8c93b0f648c4191108d30c9491721a38c6d89b17209342c618e319e26c6d94f41430cc90a50a51c65094108d30c438db1362e414a658e31b682885841a0a2343d8c3105464510e33241911d2824442e50513630c718db0d544c30c858e31b691871992de85691329e27c748cf18a2ccab0bd17226cbf6946e8e7)))))))))),
(br 63
(br 177
(br 135
(br 113
(k 1 0 0x0)
(br 201
(k 7 24 0x25657c32d1d2da4bc4d8ab18a4dc4f9174ec33c5b9313a44c494a1a23e9a89596613633c6b95b1864d462a4a1ce35d230b71868c8495290cb474748bf18a46473a2613b30d53059a224149791725639d431291ae2f46888e9d2224c58c324654c6a8dd42c4c42849195e2cc4acb923245cdb)
(br 36
(br 195
(k 6 19 0xa08e919e4c4588c91ba3145c93b23a20e5f859a1a166888474630cf44c4c4e91365848c90d13b4144ed0b1ae59c958b932c172598ab48c7389d92f0b34444f9533164645b96713b45c9189b15642cc312329e30cdb)
(k 8 30 0x444324418b319e26c4c86f126314569131726583ea3254c6b90b0cb4ac41c5b8b34144a4bf22e1d25586591317a534838b31ae9285c913156918e701a298a866589913e0f68b89b15654c858b730c54c9d9b626256c6289b15a2e4499132b250c414b30d1444a695311d3a4434bf0d742c8b87495617e35c98a4a23a325190b3156918e71291ae3449291922e1ae919532162dcc31352621ecdb72419e9891d1664449d8ab0ab16e74859a0a1923550d1ce2c21a28892f1723548598621a2869893b23a262838829ae2e42626aa26216495611412cc2ac4d9d215e324378d71322ad1132c30c54cb31723148c9b6de8494bf18a2dc3551315639c42cd71232cc2626190b44426c3d8ab3a420a9591321a3248ea0e19e35433d432562cc828c911241c35d3b11d42c474b70ab29e4ed5b0ab2e418c5991925262c8e90b30ccb107172354889b637599))
(br 21
(br 210
(k 7 27 0x12915a35495859a0a4648b93b21644433c599d211350d0d0cf24a1bc4793b1562fcb98810765343e905112324838b30cf4ac3249312935c3a50b0b32dc344b932c32cb589b0cb4ec4f90b14a31433cd110d45c5b9192a6618e70b911e4446a91713230cdb)
(br 192
(k 7 28 0x2868689f11254c9791918a294508dd1a256c568990ab44c958b30bf23c858679ae2524d84ecc344443489a0e1362cce91ce1253548692904644c8e95b1562864d94116e4141f50b0b33a424d0708299e958539ae2865c99621a1729291922e444db)
(k 8 28 0x30c4d8bf2462cc9b94f11e2e44986b1ae54c85867a5617e33c8e8a744c738498b71565dca38cf2b64d48291924a47cb394f0af4aca18891662e42ccb39862568986aa1635ccb12336c0fa599592a624c5f94327645c5c8d72164ac4ad0506f16e2644488f12626c55867a1635ccb0bd4642cc55a4639c4a46b8d124a4648b86ba462dca990b30c4d49291736dc90989430bf4748ca2645c9d90b09b0ab2cce910d2168282bd130af3a4538bf15a3148c87491126c8590520e32433d2b1661266b8b7172658e70d708ea7e6586ba222acb392313e45c628b70d142c434b323254cc30d51422e44c91736dbd113252374689172864649d90b09b0ab2cc8587d3a42265597e166958a1a1a1668285f89da223145b919216618e709311123a1444084d9262fccf1922ac4745589b4ec2ccb71722764bc8e9292ee63cc306942ccb0b929e30c9891136d99)))
(br 192
(k 7 31 0x83a3a3745694d1ae47c9b96125e54ca190d19253c538d122e19295892a16264a09190b34449d8599d223a42d0503199e4d4889052161ec3b8890be1a4958d116e23a24cc90468f62245b94e4fc2848995a3144dcb31432e4284d732c73882882a524dc8e89fa464648b90d16621a4f89b0d54945ad531561a285986136314354a11862ccdb)
(br 195
(k 7 25 0x42c558e91663249586ba0a1aa5c89da1a44411a5797d08d3a4598c91565249e93716144c4750d07726c8291f23259c958b932c2dc858ab48c7384f837996196598d718a1964c91931659c20d171562dca989b2166185c94f1866d8dd)
(k 8 34 0xcf08d3a46b8dd0ab4143d91117e14d18ca18989d24349493523e494a790b1311dc53d2b1262cc50d131ae2e4cb10718a2fc898ab48c2fc64a3239c534988d7316684bb96711945c918b32a642cc312336c50c15e5b8c911233c4a89f16224d3b17a3145c8bf22e494a788714a374ad9591ae44ca9892a1613132c4d9d22262ad230c946473850ccb1a235c388891722c4628992ce4645b8a515626c4f8b32ee1ae919532166188892522e6db922562cc5b93b21639c2cc928869aa6191909926c49430d29444234e909b12b2cc6493b41c4c418667a86474b597729a262958892162566b86bab61aa5c9070c94ec2623bb1e142504284c91a244c3a859a2224a348c50b7264408c6658a79231864c4889b637599)))))))
(br 115
(k 1 0 0x0)
(br 159
(br 201
(k 6 16 0x344828dd137434af8889ae2228c88296632c1aaaa93126e464959231ba8989baa61171ac4d973126534ac92b19647ca4a861922fc9591341c57c66d3b12b15a558dd28648d0b09795635c619c61232e4db)
(br 81
(k 8 21 0x12f11d33c9196b2a642c9d8ab1ba19e74842d2b4345388291335c4bc8b9233164447490b30c4dc8889497e5048c8c920e658528cb1ae7184d88ca56444ad93b0cf3a420e5b91141457d0d28619e3a46ea1622248c8b8ab1d24bc859862263248f92b2624dc8c90732c1f49d8dd28271b6e15644c958dd16d41435c95a3257c2466b8f62564d90d2861d24ac83a1622642ccb11913b47ca18e919642cc30dd26245ca08d738dab06ea461368992b117464539530bf2ac4ad3b1232d65b888a8615657d0b11925e21a9d891a2245c5590b1d26184650b2aa5049b8b320e6583e93122e35ce367c23a48c889361567492b1724a48290b1293744ac4da1a2468c8a711112b44cd710d1aa444858c92326588c8b6a1650c629592625049b8e930c45c3e8a128271b0228a4c4db)
(br 36
(k 8 19 0x68891a4a38c6d90b1d21928693710b26e8386191f21648c718ab1b68288b91125642c569131b68c8558e937444c718c924647c9594325236c858e926e21650c4753743444c9192b2a642c568db4644444453b2464ac858ab1b6828749bade8858e910d4dc26d191664446b88990b48c42cc91ba1668284ed0505750cc589b15632c858e930c57c9b961082504e310536dab1232824dc48d1321621a8891715622e7489590b15a44c8ba3226e7188c9b625e2229d92326e41c958e315636d050e93759f)
(br 21
(k 8 18 0x17eaf92328244474865a324ec32c859923744ac85a0a22632cd7092a2220a919171d242cc30d714a44c658ab10230ce30b325644c41c5592b2fc2dcb927623a8588994e18b434888e9216618958c335c42c47cc917e44c9b8e932c35c6e8c320a504e36f44648688c97e45c648ab1ba2229186ead64149d86e8a542c47c4152322e42c7498617e2ac5e8dd16e504408c338dab062a3a3a4475132322269591714a17e9188b9723742cd0511d14a858918cb35c4648885fa8645c858e930c14a9888118671b022464c4db)
(k 8 38 0x4dc2fd5f246444a08899d216e8c89590b3246e8b08d127642d051131966b89d90d22e22ea193725e54c858e930c5ac9d8d7156414a08c338c4ecdb11d0ab48c9593b21614a42cc91133a46e8a190b41448c65a3218a444a192f19642c7498626e3748294138c464349b6d584d9232565c4858afa22554b08e31a2504749370b71413249b91f41c48c8591313645d1912336c48cad88fa765c4a496d28223c83897a5642c6d8e341438cdd67c41c929b33125fcb394f2b6204ac98b2da50c9e9611564d4aa91f2564dc44d0d2224bc8b92914a42c44d190bf48c45cb91ba216828918cb35c49486891a2235c628629962ac4c90b1d26184f88128230ce311936d81)))))
(br 168
(k 7 24 0x7193724a4c45b94d2a62d62cca697e41c5090b0cb2162c45e9591863152f10b4ac41c889d221a5c8c928213b2624955f25e4ac7191347444d171b615912662c9591d4946789b16619e898599b64448585688d35c9793748c50c95897a5254c9893d282252748d71b64dc86a321024448e8a6a1a4a46790b23220e535230c345c50cb315638c6da0a1c6434dd)
(br 81
(k 7 20 0x2c28989799e24688844d5f47433d0d0aaa226186198a2aa9588ea821562cc5c8c32525b8869921865044452345c44535050aaa50491a162aa7489891d2d65dca39531664dc6b92313141c5851325642c65a321566d8ac8c32224744391711148c4a5711195045588c9b620e858d51c6828748e328242cdd)
(k 8 30 0xd0a3a22671935252554a0911061abe8b8a0a1636c26245c5e90b49441d111ae5044c8c527a4a49aa463a436c6593720e2f4858ad1a244c74a3225e33c5c93d2a6474958d52462c2a49292b2232a086590d42c558db22e38d0510521a45c689ba02dd594959114a2f46494d2864bcaa93d1864a4495312e2344b09351430b732c2d4b317a19e5686590d2ac689352da32511125222315171315044dc8391114235c619c6222504e90e90b335c6593111f30c649371722fc9590d22e11d2f49191721632d131428c8559b60cf2a6659110c34ec30d230cb19e35c8895314a479170cb26432c5ba16354558db1c68288290d3742b0b72764a48b94325e4d4b08e32aa324a0864a2242c6d849483abe4445b92f3663148593548c748618e912a4dc9590719629c988ad18a2e46490d0bd44c2dd1717e16e508889b6345190b725e4ac8c8cf0c348c564990de45c32d0b1aa2326d8ab1c6828568e937449))))))
(br 81
(br 115
(k 1 0 0x0)
(br 150
(br 87
(k 6 20 0x2f450937162464628e916e41c45cb91114346490506523a2c45e88d1563546493b42c1f4648a1262354408b932c2341f4991aa2f4688b11d2294c313b36c4c4e3071162264688a135c38cdd)
(br 207
(k 7 24 0x9492b1ae2646e8a718a45c2fd250cb28468888ac2524a089d9d21131a44f8b719235d190689ae4ed050619322b4628fa2221ae8c94a12356494886a4a374629192e435ce30929726d8598bf2463a4718cb1b69889b86a972232658b720e2cc678d707d23c9490521638d1d)
(br 222
(k 6 16 0x4ec3e88e96e294858dd0bf14a558c90b31192948e90519217a5f923156374cf0d1222414629ae1aa0fa56885956324cb11d1ae7185c9b62264a486886a5e48c8f898a3a45c858c918a23a4a485a32504354559d236cc3)
(k 8 22 0xbf10d33c6587b13136c468c91562dc528688448ab17e899051b66185891323a50491a163741f4678cb13136c468c91562dc5284f51326e3a46590b20a36cc31bad283e92318a2f433cd10b32dc6e8ab09b2fc414b916d0ab42c959962766d83193b0be19e8b87b14a48cb389b0ee2324458b20a42c4f8db30dab13b23a7188985893b30c6591d18a3a430cb720e1f46e889966186528898cb24a5c892a4623a7184dc9b1662dc4acb910e3242fcab1321d28b8a70f62266588989b42c344a508c88d44ca190b1d26188e9c6d58db4fc444918b91664ac658e335c23235c5e90533c5b86a9722ac6e8c909b1aa5f8598d51926584ec890be18a3587b2ce2268b8528ee0de4d844474a264149795614a8589f30c2ac9d9c636d87))))
(br 159
(k 8 39 0xd289809b276544c58d1715252465549ba2621a9588ea1621c588990b52b497917111294a08928b32f4cf13b47c4ed0519217e48cb720e3142dce915620a226869ba22e2ac928dd1a241c6a895a2626cb914e14311344444d2521a678d128229c5c8c520e6b82f5232264ec6a844cbf2762f4b986f49458850cbf4c42fd292823249e85e9721628285f9052e6868919320bf47491abe2765388998a2268b82fd250c548cab11f232688415432269b92f1373a44650b30c2866788892925e20d0b27624a5f8d70a23145c91f11d25e448a49322ac226aba6226e4656d061a2653851d194ac57c8e97719e1bc5392925647c9d99219259888a8214e839960fa2625291d10235ce305cd1f1aa5c92324a4c4db)
(br 162
(k 8 39 0x12521691848c8c89f0d29285d0e24bca18ab2165549e8ad0de32c6a99e45ca68a510b504226505192b2618675194d42fc6b8cb14a2b4978d54a430c30d171aa988a090714a33cb693511a42c558c51665245697a1862dc628830821c45993116a7486786a97e6488592520e3a4a6ac25c435cb112911a2c48f8c334418c1d8bd06363c56d530ee19e598991aa27c588b714a5344650b05ed2544d070b526a2cce913b50447d311252ac33c61a5e1868b8928bd11a2861864e85e99e5f85996e19e5690b1624c426cd5156918659313251112b23247c889251621f44d88592b4dc5f82fd2b474438b91ae12b33d3b13744c25e6190b5550d11f1362cc8393d2b648c9b92b11f246a491d1114a49a8c896110232d190d737ea08ab14123285a0a2262bc9793720e414e31071963549e94728633c6293133645c55850a32494db0d720a38cdd)
(br 168
(br 189
(k 8 27 0x11320e3a48b9112822262fd3b119474474b71922ac32cb9107414464db11313b2268b93725e41468889a163a44f8db30c3248e9c619633c8293725638cd70e31d26e82fd290cf2946a8b723a324a093715616e5c8559b62762946792341419e8993b156534528e921627c6d98607d294e304da4638c959ae1c63a4dd67c33c3549b1d21365994114a47447433c9b25e6588e96e14a648ab17236c33c6da0a17232c32cd531622ec196d17a29c5889923a504628c91a24146d865a1618a558e914a618828a538c33c54d2320a38c5c9ae1d26eb022221128c8bd22e2dc628bf1314944dd4d0cf2cc528529d25b4ac941119474444c913b4144745b88117e23caca0e22630c6a90b162294598cf3065045b8ab23a315231172e4444829ae1d26e8559051ba56ce311f36caf)
(br 207
(k 7 25 0x554bf031a269495326e23e6a8e31112ac5090b085a6e9789ba561d2a08c917229e54cb695b23e4bc959314742fd171171ae23a5c894a2235455a460b9284db1111d24bca1865a6e41cb084121a2e4bb96d19135c9e89f2622846494110d4745b8db46447ca69232b236c5991d2321a2528949ae23a71a0a1c63a4dd)
(br 195
(br 192
(k 7 27 0x578bf26a5349e96d2b2294958889864dc9493122e50464885a0a48c5c8439b621636c74a321964c49592347442c869312cc2be8e9c621a414658e31424acd71bb2f2434718ab10e68caa93716619e474cb12326c4dc598a11dc958ad8a3a3248d0b44c3a4dd)
(k 8 30 0x8991133c65867a3a2945591716e2e444cbf19219e9188ca0a1666d87489b8ee45ca994325e14a4ed1f11f27c918db30c3248e9c622232c2e52326e41c56d0d13638c959ae1d26e85986a8d11322f4588ad14226ccf14a2ac5b8b91131965f8c913b4144ed231b62622226792f29a47c3d8a51173a42ad2313e36cc304094a718918658ad33cb38b331e27c3e89314220c5f8e32566b85b8e9374371250fa284a69730824c4b68a52b23145c95322e41c9591d15f2fc4a5372823a42f4619952da504bb91d2622e5191072dc16667a4622227c838a123a2cc628b917e4ac498cb35c41c3450b24646505123166234db0810b21c4e30e3374af))
(br 27
(k 1 0 0x0)
(br 219
(k 8 29 0x22616498852a3a4d46891f2c22c44749b1293a4628d514e2322fccb08714a5b8c915625632cb913b4144ecdb11723a444a08e91a2464c589b1194148588993b32c1dc9f11f36c6498607d294e315f26e48c589052862fc5985c93e21a418a11c66b8749053744ec8e8ad1a221a3549b1d23145388993708126ccb11d2465b8c915622e5c8db10b41444419e65a262e456d1727641468865a163142ace910527c6d98623a718474918a0a225a8d118a2845290516250c718b935c3a4dd6042fc205431aa284568a529a4bc4d93721641c8688699e19e598af94e2166884dd0d23a29d3b17208f1f45c93126a4744c8a1156324a188397e354cb28220e344b70b322248ca189317e6b8559d22162166589b1565ad0508d125284db11f2267188f8e3374af)
(k 8 30 0x16626e284cf23a48c2dcbf11d35432d311922ac32cb90b3414464db14311d42c8b97724617e9d891aa64bc45d1f31626248c9d92f1d254c4dabe0ee4f8db30c474e31132220ee618cb1064ac509071c66b8718e93744742fcd52522042d48712a2b44c91714e2c4748d113e3145e88ea0a196988c914a23a2ccb71562e46d888913216474af88ca2e62c4dd531921968284d85ca269188f8d127c6d98623a7181c51321a5545090526e50cb088f17238cd71051d26eb020204891ec358ab30c44ccb25e4ac858d11622dc4350714a2cc4344dd25232474474b322e48ccf1252327485a9231062843b87b1a227c628b917e2ccd70c313b474a78d709f48c8ba0a15648cdb137226718748e3374af))))))
(k 8 28 0x10d2164a48895301625a99e8590517e2e4434cb4eca08829b62764452307b24642c43a2e22e6186da3e256528949d219630c528b318a434838b94641728c888a46276869071d218a6d9374c44944dc9dafa2fca992f10747c5b8e90e94a4558d514e45c5c88ca0a20e32cc5065a6242d0d1628e84e9051114a45c8b111e4dc869ae27635ce303d91917a2464d8772fc204a70bf2242246b10e24a5586a95a3444c8a51623142ace909b1568683d9ae1266588ea0e2761569b9c622e95865a1616259a261c63a4dd))))))
(br 189
(br 162
(br 113
(k 5 16 0x4448b86aa262f44c8a109935c528afa6a4a49b850a3a2226488ba82246828dd)
(br 109
(k 3 3 0x276276a08e7)
(br 133
(k 6 28 0x1252be24aa3953444ac949162584508ab1554ac5b90d276504828e726e3246a89293741c2cc29e599862bc3e87b1ae4ac839964a441c29e899964dc9a959156354a68e933c444528a124a2b474a5e1266e917)
(k 8 39 0x16618e6b9172f29195320a3146494d162284b895927a474739412c24d4978a72765242dc8ca1a1ae4c9291a253c166829174ac6e861a6e21a478e91aa0bd48c8e93727a53c379732c24bc5b9530d6564508d110226446883256434828d527656d0712319220c948e71aa45c9d891a0a8f8869192a64ec3a5112621662dd0732c0b530d1111e6245e888a0e252568410a21ae9d85f92a15a3c8888ea3145c867a2e5641865e8cb1724f4478b520419e88a6a256418a71321025280bd2fc3c98f10e30c9b0ad32d112f2564a493d14a2e45391726a6a8465114742244d45f93a59465892a3a6246289518e2e44785a94a20c3e8a7292564b3088a46b8847d552622ce9aac20bf444d10889963148388305124c8e8d11324686896d2c24c46a8992b2524958b92c42be8c88f8be4ece926e11f2fd0d092a46474a11ba39d13))))
(br 135
(br 113
(k 1 0 0x0)
(br 87
(k 7 29 0x8ca16276264e92463245c89324a1ac8b92b17e2dc55867a1a21a264688b718a6189b91323a0c62844689b0fa1bc3a8834ec41c9928e224b383d9662768584cada1aaa79051072dc4c52b17e11150c6799206f4c4ab0a1a26166858a72ee2ac9d986137474be9ae2e4cb1ce26256cdb)
(k 8 27 0x59a1644c5f4e911e584628c922e27c494b727635448d2914e16e958bf11d4145c8959561ae33d0d0d124a2ee6a92f16e618e713115626e898899864149592f2ee23a858a19ae41c0ec6b85b9729d84e8d122223c4988e96e204628c911d2844c8ab18ccb13b1964d4619b61364749191324a20e9b8d50dd4a45392b17e4145c85f9561ae33d0d0b910d2dc8890b1563148c98639c30c9493523a444474d718a2b45085f9362ac30cb714d4145b4b920e56c44d2b19223a2c26ba1665854cb316b2e48b9b6de89b86b9662dc8e8d51724a45f8ab1431368683553b2325ac6890b24644cc31ce12f1865a87b0d20ec444ad29a2dc8395b1562cc26d2b0c342c434d71432e4cb0a113656ca991736d81)))
(br 150
(br 87
(k 7 29 0x5f861906262498a517219e5992b13e2dca390b20a2b69793723e22633c858c520a13e74a2e25650c4989617e4146b10b3242fc3d90541c17e899362563a48b94217a3544c8a1252324828cf08342c5b862986918dd0e91722fc528c32ac4f4899411a2204434a11d24942645092a354628d715a53432531172658a791f23a284929c61566d8e7)
(br 207
(br 201
(k 6 18 0x474858dd17a33c6b88e9661ae659251111ae4d8859a221a4945ba761965f89197220e6d85f85f8de374628b92462f4928529321666b8a722e898889251965046d90b25e2dc718c911d464558559d2618e7)
(br 36
(k 7 31 0x1292fd132924f48b8bd18a29c5c94d26e2847390510621a5b8899aa47c434ad1131868c8dd1171ce46441a4a1ce4948f11341c42d2b15616e2e4b691d14e354a092b1922ac9899620e2e4db07d111294374c938c32c898c3156374e9)
(k 8 30 0x2c5130c72e48e90b22e2946e84d97e39c294e30e319626cd70b936c2867190d2562fc5c9131ce36ca70a51725845f937156434679231b64448586913635cb30cf14a4145b8b91ce688888e90a52dc828952323145c8719ba2fc444c91ce1726d8fa2224bc6a8b724636c7185ea1617e2cc739194942f46a983534a08559d2618889171a230c6494913242c5593725e314a691d1ce4145b889a3e3742cd190b323c16e888499429292b0d729e4c49d8991aa16667a0e09935c8991d29a2e4a092b1aa4c45599627641c928c336c2b45f8b71962f4538c324a7188e91122e374e903435c958931963a48692517e2e41a4528d71ba898558b321c2ac3787d13e5048f8991ae4949b1132ee1969b91f25e45c55aa624a24c558b722e3752311319e2948b8c523a35c929191d22ac919861ae30ce31b639c67)))
(k 7 24 0x2868989b1a252464888a164944c888a4650433d2920a47443448c8f97e6a891a9a4bc73844ca194f24645d1118a4bc328ab17214a6a937282618284b317a1725f8c916e83830c4da2244c8e91917235494941262658888509ae30c828cb23a7185c88fa466d84651d11f45c8387d252374e9)))
(br 115
(k 1 0 0x0)
(br 168
(br 87
(k 8 25 0xb533c599411725648e9171561966488ea0e27653c89a6e1965f8a988fa76828898cf48c2544489914e59c2fd2321624c5284996627cc30cb17a414478b935c2fc619231362cc434cf1564ac22686a6e3242b45e89898626c5988f1728c8559d2232a084bc8f9962cc61a0a22617e618e919e8bb9e26e4a43550729a294988b72825645f92f22e14132c5f98624c33c889662328e84a4cb286828a090b1d2558a690b186444c90bf1862ad2364c28432d3717a2626484da0a5345f8a51262623248c8e930c44c4da46186494869052cc2f4b912b2ac490a1156434db12923a354a691138c38cdd)
(k 8 25 0xb686ba0a256ac8619aa23c4ecab1134a444d9512322605a47995464104dd0c52b2718839251ba4ac978e92329886592b226494918d71c68e86a8ad2564bc948d11d2284648ab16e20a6e91d2946d88b92326e294899071ba5c88c85e8cb2fca68b32a62dc2dca51725648594123a136918749561724ecdb0cb4dc294e30a520e444c9086a0e47c8ca0a1d24ec38d232b6474868d12164dc4d4a193724a264468e944c6498626e38c8892510b32c5c9ae25e3a4dd67c16a678af9962cc9b89f14e45c6a8ab16e2947191d12327664892ab21d2a088c97236c36c65a0a2aa4dc828d11c629444c6aa6224a9791d19250453c988b9464749862c21027193729a4942b50d26220a688b11422e4d70e937581))
(br 87
(k 7 34 0x6b9310b348ca482fd231232d49ea262165589aa5617e4a4c3065a267183551d21a5085f90d1862e4b11112522fcd111321a2dc858c92e6b08be96716e534cb97132229cbf96d34e524a18b121a2e4a991d29e4f4979731a24d495891a52ac871a821268b8839d222219e85832c9d30cb089aa6e16a3a4bd0cb324444931232fc47889a5225642d0d06b1d28b883867a166b8b9464284db0cb2a612a3450b15630c71a0a2263a4dd)
(br 192
(k 7 32 0x4651d0cb41c41d1120a1965c95922e20e91832c51cb315627cc79234750b13b1725845890d2da344a791918a50cc588f14e2349e95323a45c8593718e1263e89190e32c4dc9944c4dc6590738c2e4db11d23238c8889b8d142c3551716e4bc4c8e91172165588ca0a0e34446d89928e5048591919e4bc8ea462326498611e0c730d1119e4349b94109938c828859962165084752320a589ae1c63a4dd)
(k 8 36 0xe31862da8989a9ae4f474882a9221a508928a48fa4a489ac20d738d4116d2268c81ec6a94d28257c9b92f14e3146898632c748899c6136588dd0e32ac4ed0d25622264a6222642c35d231925046291720e26c4dd2b20a2c474a3a15a44c5388f1a219e8384e9d23544dc63a522dc6490522e2ac6e82e87d15a374e32946d8618db0db2dc3588f2562ac4c46d9071666585895a374b90435312da50c4c91f0fa4d86928253c4494d14e4ac6491914a474688cf18a35c2ad0b1d217e838b709b2e46e84d91108f474898e916e29c5c9664144c4678ab1ae23ea096d16e3245c99621644c9d91d17217e65865abe4bc4c93d22e3145b88c9a2136748859563248298624a1868b9071ba2ac4a4a526a32c4f50538c5344ed2336dbd))))))))
(br 201
(br 33
(br 115
(k 1 0 0x0)
(br 87
(k 8 22 0x15620e5986ba4644c31ce90d74143a49d92318a2acc313716644c558471062fc8f90732c23c6596e1ae2cc568931861865f8b91561866a92f11e166748898e920c2521d8378c92223e88f15650c1dcd517e2e4cb1171262ac7496ea88559051967185c895a762acdb0531062dc4988f9861865984188593b32d370831626b8bf1110e256c6888f1ae2944d8b30a21945fa2610b434928bf14e45ca10c348c32cb912937432c858a523a3a46195619654ce312336d2d0b32522e4478c90c63543d8bf1d22dc498ab12f43448c859862524d48e91120a324a195b1122ac858b712b4ec5c90732c2e4599b638d0f)
(br 192
(br 135
(k 6 16 0x222a186b9662e48b92317e354499050e92ac4150d10d1ae2ac9299b2d62cc8c913216618618b31922846286923a2fc35cad0751022649b0c32ac5b8b932c3545588d1426d8e3)
(k 8 24 0x1170e921a958dd0c348c30cd709341c4acb308d09b4642c4bf18f354418c511e264508dd44c30d530cb50c1429b8a513735ca989328651c54d3b12944c8b8678b363c24c6f0d11864f8749561866488e8b11aa2dcaa91314a30d230c34bc6ea162d62ac6590720a35ce30c336c1564d89ba762948e9231130d5474bf16e17e6494117236c27665a0a1362dc32cab17a2c45289f1663148b8b91a2232828bf11148c435531313244c4e31b661824cc326e4ac8994317e20c598539962b45090717238cd70e93755108293623a858859864dc6288722e16a748a510b3742ad531374944ad190cb2e44ecd710b50c4dcbf0d51622fc4797311220c3788d0d52544c8a722e4ec5c8dd44c32c558d738c414db0d71132fc35d3b2562766d8e31563749790b48d3f))
(br 207
(k 8 24 0x12326e26c9d8a11921ec6e8bf25645c558749962568688f92b41448c930b354c24c59a8613644c598e921a414b697722e4ac9a8c91564bc41c3450519244d3b1ba858b58ab11156c839051ae7188292336c24a4150b2763a435507226276ca88984d9868c8869ba26a1f4e308f1022ac6e8c91aa45c7194a19635c74a6224644c829412322951d0ab36c4ac2951722623c569071ba5caa2232222918cb26e4a495888a4a45c48d0b106216498ab0a53a44bd6d1172e4ac8555131564a48592b26e4646ea1a2b22ac85a0a2da1c4509c6246444929b627632c958e91b64653113728248c8288d16e4d443888a162946251907d3a51d4fc1626b8bf15b38cb5871907166434b70ab4ec2cc6b9962465c82993136c4345f8678fa2e46e8d722e8982cd112324dc528949962e4a68888ae17e6a8b723e48c929531d22ac718db30d2d)
(br 222
(k 8 22 0x4648888b9d23749590d10532c4ad071662524448b8c50bf48c8c95b2562846ea26186a9865a8626e2ee8c97311a4743a5410e92ac344294a15644646ba0a4bc648dd11922241d2342c44c559c618a48c6e8e91132fc8c88ca862dc5386317254c498958e91254745c8b714e59833c9b17e41c558b932c41c899ae24a434888d10d74148c8748b0a323450b0ab54cc30c319671a7e16630c29cab36c2524d8930d72cca98bf1aa48c5c8749561668686890b17e1945c8d52266186a8bf0d130c598c523256ca18b71724ac23d0b0a70a124cd732c1724d8ab36c71a1e1ba2fc3e86a9962cc7490523a1d25b8659721ba528439c61721ba2cc9b226314658e335c29c989b616221a658ab102294a686525e2dc918d51133a435d531722466d8e330d2d)
(k 8 22 0x6e86eab24d49e96d1114944949e8fa24a508b6ac23a428486a92222a086b91346432c6489b1ba38ca98ab24643495a621ae19e4d8c313e1bc558b11323a4628b8a1a17e8b8c90b31111aa5a88d1d22647d1194151d1171a23a45b8cf1ba4144153b246474464d72944ecdb1132465e49b92b2b623c6291916e50c5294d15a374599722164944a55524627635d052da4bc8b8e911344447d9510722622661a321366e8ac9c62263a46193b1ae528658d71864ec748b34c432c9589d98648c588bf166294898e347430cdb12b1b648c838a516644c6e972a888c90b10e18e1d2464cf28e1bc4dcbf14e45d1316e2865c9531532262e53b12b35c2fcc91ba256828929112762dc6b8ab48c196888bf15643435d0515b62c64889a321d244c9d9231a285855aa66188b87d22635ce307d36d3f))))))
(br 207
(k 1 0 0x0)
(br 21
(br 115
(k 1 0 0x0)
(br 87
(k 8 29 0x1428593b47474885a5253c98864a221d261849a2e19647461a0a1d25586592b2fc41d230b32e4444659ae1aa26c5990b1d24a4868d711925265a2620a48cdb12337432c2dd232b636ce315510b2be9d95327a4bc95891a52129435372622468b9410a13a442cc90cb22630c598bd136294478b916e3a519061a7635c91a0a2462acdb08115636ce30e3375510c51a22248695b13641c678b325642c444cb0cb524a09291231f43443e96e22252894a322da7488c8891662fc62a3a1965c85c8cb1266b89d9b6156222868a119254c919972aa2946891911e2e49b92b1ae36d310db2b6718719ba9688693725223c5c8d71262fc5585596e2163588887b1322ac859861862266794320a42c6b8b92764ac5b90732c284599b638d0f)
(br 192
(k 8 26 0x20e2a6658c30cb4348b8ab1ba414465230ab2be2dab58cb16b464ad92b27a4a46ea260d747433d2b2763a4889410ab4d48b8748a54a445d7310748c978dd42c5ac4dcab196414e312509b9662226b96a264538679a2314588d522e2565f85fa621f4294c913b4142ad231a114a5b8659721722ac4452326e2946492f22e246828899432763248b92f2468598621a6e86187b1ae71aa217227661919123234db1510fa3244c8b71d2464a088ea6a3748292f1054a41621bc558990fa898c920a8884152b24c8b953067a4a918598cb0dd24c559172468588f92317217e355132da2228c8b318a1aa69ccb132504464c911f54c9b8898cb50c43468a164bc749860a12ac659051027188c9b69f86b859a262ac2dc5585e9667486aa1a1062cc679131562e46b9960ab32c538d71723445ad0d13e31444d1916645ca992f16e1ae85986132166619b638d0f)
(br 222
(k 8 25 0x44c4ace910b35c44cbf16e2e46e88985f96a35c988b11925043e8a71725986ba0a16633c2cc692624d4b68b717235c6499616d44c7491d12345ca09371a241464919196166254928d125e85891aa661882889a2235c659c62466d8868ab222504649231ba19e2f4588b720e344bf065a3a5c8659ae29c48d170cb24c32d290d741432c598ab22e3a491a1611326c2fd3b2b22aca68c92a63369b9172462765b8992d650432d2925e0ab44d0b1d2618659c62465ccdb4fc18c1bc8e99e2225f84d9661368c8648fa2765b88e972196a184d8d22325288e92654c2ad230cb1668588290b1966b86b9c61566d865885a224a48292318a4d442c4456150ca08b70ab1667484a50d3244dc85a321ae50d530a538c6d9869686b894a262ac2ac2acb33a43550d0d721a2ac3e8d5172324cb09d99650c919112da27c62889a3245ca992f16e1ae858869132ccc311709b30c4c9b638d0f)
(br 135
(k 6 18 0x23a44c858bf1ae22635c5c9112cc3550d0ad1563545b8c921665844ccb2861ae8889b11148c4f8c51134648b95325e2dc35d0b1132ccc30599866d8e3)
(k 8 29 0x22244c558c520e37435cb31134645b56113b226658aa9d224642c97a921baa086a88f92330c6e8e92323146492b4c41869893516e42c4bd491323a44654113131486874a2e112282618959662dc7d1414151d0c322635ce312910728e4bca192b46441d410c348c8b8c920a2ac6e8559c6528829b622630c659071ba4ac598db2e432c8e92321626e33c918bf0fa8989da0a1366d89b859a2648c2ccbf2be2763192f10d45cc5833d13246858db30c44c6194338c112619131662e4988e335c434749baa883a48ca3a27caa97723e2dcb588ea564a42fd311724bc8b94108742c2fd3b11d324434dd0ab414a98678dd48c4ac4750b246374930cb35c4c42fc91a2632c9b8889aa434948a1a0a1328b89d96e1372cd0b13b54c978e930c15a284ab1967189292336d3f))))))
(br 115
(k 1 0 0x0)
(br 87
(k 8 24 0x26e17e618c90ab42c5b89a996222949411d222630c6488313624ca99430cb42c32cd74642b455a46156718a09b625e32c418c312336c558e341438c749ba18632c559372165044dd590de2e48e841d3b4141d25596e1966b865883a56418598c526e6482acc32fc262949112ce2169b8bf17245d130c348c2466a8ab36c1ac6d94117a718719baa88618cb1b648c33c6588f17e558598cb41c4c4a1a6e08932d5311d42c23a7488695b5b4b08d10fa1a432c61a62294838b32322e43a5290c348d130b322632cd710d374294509c6968598cf1ae2fc9d8b710b18c498ab0ab216618598c314c4ec6190611d2523a4cf262156138bf1ae19e958b344c30d530ab48c234509b638d0f)
(br 192
(k 8 26 0x8888b9d22228390d10d32c5c867a0a3742ad230c31564349e88ca2e4a49b8d514241c918dd44c20a3e874a8230c689110bd1569291715b2224ec94a26232918c925e3750b0c319671824a88aaa4dca089ba524bc528b92624744c4c922e2523245293121a5048e8b94646e85991f232828289311ba204e30c32164ac2e4ab20e3752354448c5c91936c4744350b065a3a4ac8592f2529d862aa629442d1922e50c222494cb2b220c6786f1a231c8688e87b2fc539171114651311135c2cc3194f15621cc917221a6e8858b94149184ec44d8b0ae8895f0ab48c628c915f45c4c889a6e50494868a16222828858cb1065b92f1553a4c311d1967188c9b69f84d8b31ae1568890521a354319530dd24c988bf17248c35c9b92921a2ac5c8d530c4742ac9b2261d2509250a135c1a4259022266889d87d1ae41c5588218644c478ad25635d311052e4cb0991862cc469b638d0f)
(br 150
(k 7 22 0x870ad26c29cb30fa314418c90899364d48e97e2765b84d8cb2e419e8993b13ea185c8ab18c4ec8e9262562dc690cb54c2c44d84c9ba3450b0b31ba5285c8931966b8559c616e1567185348c2e4db0811664344a4cb16e4148f9372824c48b92f1aa4746286506a91a74862a4636c1566592522e4bcb90a538cc3)
(k 8 23 0xaf855a6e166509290ab504349170d51f48c85e9722dc31ca50b941417e4d9412324148b8a533c2ad2312336c32c529c623a6487488ca262c4a992f28647c444bf22e2e4918c51113444650519238c4ecdb30c1368583898644c2f507142414478cb1c66b8828e93741869d92b21a222af9172524dc4a4958d741432cc91ba2868c855a462aa15f2fd3117d464b98e92925644456126e2aa8f92b22e186918dd44c2569b9111d223a8c9550b54ec649051ba48d0b0d71567184c93136d3f11324a166748b7256434829290534442cc8326218ca989317e2e49184c840a762165b92f172354c307d18b30c53d31197316b594d10624c44d4311d59c1a43b0cf1dc26d7311d56c838b31132e49588ea160ba29c2e49335ccb0c32764c4559b638d0f))))))))
(br 45
(br 213
(br 115
(k 1 0 0x0)
(br 150
(k 8 23 0x22232c32cb918645c6e86e95629433cd7065986324a991d15637456a1611a4643549b24a3a431c7d0c735c9b898a1a5243a529172375130d70b341c4c9531564d46e8c548c294ad91d1864946b9c623a30c64861a7637432cab14a1622b4658dd42c2dc8595314e438b90ad0b12845595b2624645290717a0fa5f87498a21630d430bf2cc5c8dd44c41c899171322ac9a8dd18a918af846a7650c9a9c621a1ae6596b2a64ec619170c32ac5286b84198632c6ea161ba32c8595321c4acb90ac91d2329f85599e53c8f861b5e1d29b86a9192fc3e8b90bf29286861a2e4a46ea2624a30c8b8991564d46e8c548c474618cb38c2b0749254ac9796b27645c558c30b10d7344838dd15a858618e922e374648ab21c494b911120e3a4a18a724a2e46a8dd44c35c8593516e3752314338c676f448cdb)
(br 162
(k 8 34 0x828e924a434af94f1ae26c9a93125e4a4a1867a222820e4c30cb2344f4bf1293244bca990d0761449e95917e4c49491d5c43a4d510e232c5865ad645c47c7494126a234648c51ae33c9b90725617e8ba761864985994237455816a67828a5217e5e8a714a4ad190670e44c88d09b24cac874a6a2c4a193b27a5c4508ab10e3149b8d522e3751313711132ca091917a3a450cb70c74ec2887b14a24c64832d1914a534288b1282618bb8c312641ca69ae282465051ba8585a8389861f430c9528220e5c8a126a2dc649171323145592f1ba355230b6a224748992926a374829c618654cdb)
(br 207
(k 8 20 0x13b1962e44bc749865cc5995311f50c6e88ba320c932c949172a6988959ae18633c2ad551d245c6ea262262ac9d90b48c50c658ab1ae196619c628219e8c92911342c5f8dd20a10b59c65a5619e2fc434ab4ec19630c8b96a44c5f19b2521bc5f89917a41caf9172c29288591321a22e8c942216648558bf1964946ba6e1ae3749da461ae30ce319c414599230e942c35ccb1194c4564c90b92ac7187490b45c2dc918e91c64d48c90b4744448b8ab11a4dc918e944c38cdd0343245f90b25650c32d3126e24c5c8b30c35646b8dd15615623a5f9171ba898898ab27642d231310e25c4e312448cdb)
(k 8 24 0x5052b20a30c30d3b22e2ac6e88ba3224c3a4618dd42ca98619472da2f4b99652e2524ac92b2164748c8c499e4ec5f9171ba898444d72263152310720a50ce314110b4dc4acc91d245c8984d8c316e32459a3222e47c95a0a22635c62a461ae30c559c625e3a4dd11f2162be5f8c523220a465430d710b4648d10b2842fc8e99223a35d370e921c45cdd1720cf1868c93b1ba8989d8c32162ad2310514241c659c61584651310b4348e885abe1aa838889662ac504e911945c434dd10b41441c2dd192841f49896d22e2be5f8b923a9288599210e24a558bf19635d370d71ba9189d9c633b7a2466d8495432525dcaa94f0c31922fd3b1194ac9b8ab1723744ad050b72be4ec558d115a3750b14335c2226788898641c958871324ec588ab1423544650b2b24dc7494322e3751312f226504528dd20a718444d71ba35471a4636d81)))))
(br 159
(br 115
(k 1 0 0x0)
(br 109
(k 2 3 0x2cc53923)
(br 192
(br 21
(k 6 28 0x929562fc4c8cb1134c4598d114e4d49787d16e5aca99432761d252852a2e3246e9230cb2e42cd051131ba4749191742c2846889f2821f4d712912f4449191311923a6584651f4148b90b1d26188b8dd186414e3)
(k 8 27 0xa391744c474cf2864ac978dd192222599290b324c1f4bf0b32dcb59530bf4ec9189497216e8282dccb15a48c6ea1611d2cc559171ba48ca51130cf2cc919412526b85ad111374749d92f2462862a689a3225e94888a0a1aa8b86296e232858559d2618529171ae30c8294338c2ac4d8d517d4448b92f26a5aca994311d42c468b70bf4ec444a525216632d191132e442cc91ba172829230cb0cf2cc4f9ae23e1ae9d9371434649188d0bf3248b8ab1434bc444cb1111aa8285b98a27a4c90b1d2618898dd186414e30342cc4d859a0e276618cb26a50c6e84da0a45c45d1917324c32c3a5452762b46ea16216a98494af98643c7488723e5649590b26e186584839434648b8b91ba8986ea4622630c30c5138c20a5989493b30c7190735c67))
(br 207
(k 8 25 0x15f2aa4d45592925e47c9b91716e23285852a821966b86590e11d5053b10b3245c8dd12b41426c8990b48c3445f90d1323145b8cb0cb232859411373a415cd730c1f45297114235c989c620a32c4ad0d11930c8b8dd1371a237474a161865f897aa624a14a3555523245c6ea261ba91889889a5648cd7137196718ce24a4c4a49591d24ac418a10bf4749488d25e20ea0886a1633c32cc914145c554e311721691850d1324642c2849b26245d1910d23a41c6b861a764ac858e341442c749ba06891865a323a42852522e1628689d89b1965f8919723246e895a0a24644c8c9431133546291725e264928ab19642c749860e230c6b93138c49)
(br 222
(k 8 27 0xc343c56cbf28232c4992f20e2aa59865a522e441d3710f4ac444c91ba2e21569da0a2625cd190d71ba9189193b54c2b4c49191861c49a8bd14a23c685611321aa508b120e4ec7488ea922be6888eab218a9596d44c32ca085ea3234487889a76324828dd246858659c60a131ca08a71622dc658ab2a624c2264d97e2cc2b64d92b286988659ae23a5c8c91ba22642d230b341435456c898cb4449193b1614a4b58990c5564a090b1373a4c313b38c490ad09f2cc494ab0b724c5f93b1962162ac979171d24ecc30c313641c870829665c885aa61aa2be888e914a47c9590b26e24a4751917245c6ea261ba91850ccb15a24c4790735c414e319c2ac3a4cb1665049592f28645c5c8dd1921ec474b70dd5ac1f53b1131362266792625694888aa6226918a0a0a1d232c91a1616632c4f9ae26226a43d1123a48c5852911f3242f465a32504858be9d26185293b38c2b)
(k 7 24 0x2946e92523250c3d8930d126c8598313e29c438bf1961965c8888a193617a8c8b323e4ac8b9372165546ea2654c2ad3b0dd48c2cc6589f2766b848cb315682891864a76354ad8ada262269b8a09561564c846487a2265891a5211356d170d142c45ce925e6189193715632ce3))))))
(br 135
(br 113
(k 1 0 0x0)
(br 195
(k 8 28 0x33c5989d9862aca78a72d659c2ccd72a639c5f85999617e8b8558ee24c2cd2b0cf0cf3a49a9612a64346e861a462cc958e744c4dca19531861ec918dd42c56c9d8b91ae2dc35ccb29e5643b87b2ce62c4d8ab0b348c2cd531ce2fc30d171261669586796b27656c529071ba48ca99671ae1aa618b325639d1314313b3a4a98891861ec918dd42c0d13119e3748383b33651c478ab29e35c3b867ab626c1dccb15b2ccb3917316156958930ab54c30c55a4639c3543550716250cb08e91664ac73a262862767495311230c3d9231ba8589225653cdb)
(br 231
(br 192
(k 6 29 0x3542845296d2624bc588b323a678a718a2f4a186797e2e45b94f0ab324474d722e44450d0b12f216a9865a0a21a2ad3b1131ba2dd231ce12626c9789f1662dc858990cf166659861862ccdb)
(k 8 29 0x1a27492b252444918bd1564348290b22e35443493192374a18c51132fc5c8899ae29c4ec3d85313b2dc6a92f30c738978c32b61bc5b8cf2ce4acbb90b20e658a992336c1dc4f961172414868e717e45cb38ab2b607b18c4f96715632cc316626c2ad2b25219e39d5312b14249865b1620e4ec55a46153564869292da46433c599d22f4b08e744c1866b8e919648c6ea1617248cdb6f450c4ad291062cc888c920a474a788f1261565f8a710e2e432cd713e45c5b86e8e942c2dc85aa619e2ad3b0dd10735d231ce21a44cc59672be51c979251362cc5591916e42c9b8991472626598611e30cb59b6cc8928e916e3743d96b0ab4eca190b0a135c58874a823243a4c50ab2e44ac859a22168b88e97e29c35ca185f9aa42c6289930c738978d1a8633c5ad672b61ae9597721641ccb12336da5))
(k 8 26 0x4d8989962cc5e8b713221c4f8b90d54745386f2d61ec9d91715624c15624c5f89b33c6b8b31ba8984990b54c44c6b8dd22e26d231ce16e1ec659130d748c5989b0b727c388629321962f865a5e45cc30b318654cdb0a392b33c8587b17e2e4438930679325586f14e2565b85bae64ec24c5993e1568b885aa62162ad231ce2763544d8989961aa898689322868b92f30c24c598ab1326d8561062224bc9291918a6189b14332c5586596645cc5855a5625649861aa616e30d230cb2fc7383e88c942286748990b330cb88a716223a868d12c237473a26186344748c91aa32c918dd42c17a5c8cb36c49))))
(br 115
(k 1 0 0x0)
(br 109
(k 5 13 0x20e30c9e9472b249430d2322e2ac67861a6253c51519)
(br 168
(br 195
(k 7 19 0x678e918a32c464b70bd2fc6a8b91194748b88e91950442cc91ba2a6828558d71ba47c8b8d5136918868cb27650c978d529a5dcac93116e2327498622e414888811ba7188e9130ad4449890b1a22164a5251254dc748afa1a26e4a486941172475190d721632c918e34143a4dd034344508b71112fc628bd1723545591711950442cc91ba196828558b71ba3548b89b48c444869291323145c8b71aa3a4c30810e24748291138c49)
(k 8 25 0x156464869952da5046a92920a25648d590e953432d770bf19e3a44f8b71569d8869ba111604e30679d235c838d51ba45c7194a2325c89d9192464ac9a9414744ec494ad1aa3a465a6224641c32d11192504719371313a44dd0d09b1864c4a091d1728c8858cb24638d0510d1d26e81a14a2dc6e8871ae48c8b9530d724c54c498cb33c44d3b0cf1d25588997e2be5648e94117e324829231ae45cc30d7186374e319c4a48885f9aa17e9b94111a2ac748c90a526e30c9890d282474a98b9464264858cb17e2ad050512261c4409111ae30ce30e93744911326e2f48688897e2dcaa8d522e35c22667a16232bb89bada226ac88ca3a2e49d874a82216648dd1434142cc5c8dd22e1564d8d548c2e49794322235444ccb2622827484994335cc310720a444408dd38db7))
(br 195
(k 8 21 0x6a8cb0c3444918e91ba246928918cb41c30d170b122218e918889862644785691a32c559371d2222869611110c34a49daaa1aa16683942375130ad19623274925156324b097121a414ac92925e3750b0b7276718a193b13b414958b72a61ae9193513631448c65a0e1868b8dd1352462848c8b31964ac4648d252246559371d226e868dd44c246568e91ba8585b9c60688c8b311123a5f90b20a3246e8829561a24c855a2e29c2fc988b91ae324cb03d9662dc8b8dd48c1ec4bcb71963545590b1d2618a195b38c49)
(br 219
(k 7 29 0x20a5044151913747447c658e94444455326222291891a2e1d26e8918cb2768388889297e1ecbe8d511157c57c8310e4ac9d92314e2642d48d0b524a4085a9565c4465610cf34415aaa9621aa9b9171373a44450d11d20e508dd44c2d449491a225544655f26e5e432d2929223a5097121a5645585b9d23248285ba824bc6ea1624a50c978cb23a4ece3)
(k 8 30 0x50cb589b27a614bb8cf2624a450d2f0d748c4992b15637474848d114944ec918cb41c8b84449315b2cc4d8cb1112ac41979292584748b0a6e19e8685f9a219e4c4a11ba898a18ad126232658e916e2ac8686aa0a324a99171ba8588896d23a414b89c623a232748d52aa2f45b97729a4149782d51917e4ec4389920a8889793b47c64895a822269184d856a466b9171ba1ae1268988711a354658bf41c2946b8931864bc7489f2a645c648dd42c30c6b91d38c6717d20e5b46290b1565c45896127a4bc959353222465088d149474ac9370cf43448cc922e216a08e90d10ad2845e86897e32444d110834c4228a709b1bc4691746441c6193b19642d050e9374444b690538c0d1050bf1662f4628b911a898c92162645585996e45c538508d717221c649961662ac6e8679369185b9231323546590b1d26183247138c49)))))))))
(br 115
(k 1 0 0x0)
(br 150
(k 8 20 0x438a14745c8d72a64ec5288b8cb20e2ac7487d16629c689291174946aa2641444c494b348c1bc2fc7d14e494659c61ae2cc23ccf1962dc5591d28245d0b1b61112646a90d22e2dc689411132c4464e91671ec82874a5e226528449c614e8f89d8c52324d8db30c32c5c91d2d645c3d93b15616d4442f4871aa45c3e8dd2528988e8e920a9a859abe16632c558b71ba858324b32942ac59a46246226538cf1561ec32c8910d2cc48cb911f4142ad1714a618618a51ba7189d8c336c37)
(br 162
(k 8 30 0xbf56c83891a76314af94119e12341c61ad6234508c91aa4f430d2926a0f630ca0a0a4bc558dd13b43448d3714d24a3a486a56112474978d51d24a492937262444838ab32c1864453b45c44430d2525659459d3110e2229a8a711a294479492b213632c9593b2e615a91a522228b8991422466a8c516216a7486b8bf172284748c52e22c51d16d2ac33c8ea6e4346ea2628e2be919532864fc465352765649b8e92560cb464812923365049bac21d231c6a89911a52440923144b888896223a32c8c9352846488c8d71868291714f196204829a12825c52913724a86874a5e3750b091a224dc8e8d720e414a08dd14271830d1f0c3464db)
(br 109
(k 4 7 0xaba461862cd0529e2ac92919)
(br 159
(k 8 26 0x51c9584fa6e57c3d92f22e5aca988ca161d255874a821569d88599221a6e9051132169188c88ca2642caf94114315642d2325e3a4c30cb1af41c6e90538c26e17a8ca262dc5c92b25e4a48b88ea164ec648899ba4142cc858dd48c47c4451321657ca089e9252329192f1d26189d9af2be48ca185095632ce36f42dc678d50cf2865f89b9564bc8b94127657c8588e90b32444cdd0b94142cc5c8dd48c21a888c524a5549e8d12c250c3497714a5b4ac888a621728b92f1d2618b585fa7630c558cb38c3704651333c9b89914e27c588b72be504979172d6226558a527616644d231172e4294c91ba1a28288e8dd1d245d0b09914145c858d120a2461ec4d8cb1564145e941444978e930c2948e94d24a35c6190538d81)
(k 8 26 0x898e91ae48c5b8b91921364ac5b97e226358dd1231ec4642d54310b494439491921f4a78b110b4d45b93d28229c5c9661ae828bb9291074c45c8d732c48c48d1317e45c3a4ab11957c4954d192414c3083a6250c9a92f1ba414658b738c24a8589a8d123a598d514e10e5584112b2fc2f87d11d2dc1f53117225635889ab62162ad3b0bd1aa4d89d91325e47c8b8dd3a435d0511d13135c8996d0fa2dc5c8c932c42c89898ae64f44454125e2fc8b8888e92ac4655f1921968298624630c508b723e54c4dcab22632ce36f44ac858cf0f617c4d8d70b52223a4478bf16e29c3e8b92cc8288c91327a45c5ad1f192414979861422cc6893120e324a099627620a6b85fab62ac6591338c3706ea460f6598e91364ac464cb12b4346bc9488c97e48c629371ba898598d71861aa659611022c49b8c9107504494a11d219655a1623e41c5291338caf)))))))))))
(br 81
(br 150
(br 87
(br 45
(br 153
(k 6 24 0xc524a264508b11aa2b45e8b914a26c838b72563a40fa468b91a22044c90508e1c4234a520e26ccb11321a42c8391713e30c1c8b70c63a45599e06333cb30b336c2dce311337441c8f91d48c2ac33cb11a26b8e7)
(k 8 23 0x22617e688e920e1135b4cb1052cc6e8e31b622236c598dd48c4ec469051922ac91a161a2494c50a188d444718469b646462a622d620e509ad2624bc8891926e1c4408b11c623c94a3a1123444a91d20a2b4598e31ba5285887d14e6b8918db232494508bf2522ac628dd2e47389889da2e47c5989b1ba24650c9b9052322cd0712f43423a8b99615a4647499d27a5fc98855ac21d2948c521a21aa18b32461aa928dd1ce8988c9430ad4ec6294120a47473a160fa2dce314f36d870cb0cb4ac59862a4619692842d3b41445d4f0aaa0e748bf13b1d248cc3131117196678931861c45f87497a2cc9189198a14a68847962898828cf35c4ecdb11f38c434dd0c51964c4918e911e38c6e8d72ac246828ab1051bc5f92911244c6e97239d7b))
(br 115
(k 1 0 0x0)
(br 33
(br 92
(k 4 9 0x1051b6434658b320e4a4448dd)
(br 201
(k 6 29 0xcb324478ab0f6354918449421f4a189b14e4bc3152520a264414d120e2f45888396e2b44c4e91ba17e59883868a1a3a4889051922ac32d1d0872cca08829862c46e99e19e284559ae196718db)
(k 8 23 0x23a1322944ed1d1434c4cb2462c45e8c51232dc4ece91232fc2fc8298619e2be748989aa30c5f95b16611a418890bf48c628509a21aa5288e962898828cf35c2dce310d37448cdb06b216314748dd11e2fc7185316e4c4ab06aa461f433cd11862623546799628629e8fa0a20a21cb316e31421c8f0cf20e45c5b8b33a4284469050e2224538c517e27c588b719230d0d0cf2226b8dd0b738c4c4db0cb21a3a46e8e31ae30c98956cf8869191864bc6b888a864d457d231ba256598469561a244c61a16222434294cb20e2cc6b88e23a6289d92b3a42645e8d514e4d844d0b2222fc6187117a928a196e16e7189199736d570bf1861626890721623a5b92b15622e7486a95a20a3e8b30d10fa2cc8e8810de414748c91566786894a37431ce30c51562fcd70c92621f4264a5106354234cf0cf26ccb14f36d33)))
(k 7 29 0x27652a0a2345386313638c598689ae21a495590e21a4588e90e93542c4418ca1562086d8d52e43a51d03e94a4344a92317236c598d14c42346d95a14a2343287517230c5ba3214e2b48297a1322dc748db172246588d515a254a108d15a2e4688a11665f89291d31432c8392319e314508810821442e8b31622645e8a5324434dd))))
(br 27
(br 60
(k 7 21 0x50c2dd1d1254442dd0d1111294349b10557c628dd0cf2568382dd07276494508bd26a2e48b8c51564a46e8d548c2629990719639c95a321a2222678ab10e19e658509aa474928b917a23a628dd20e232598e744c2dc619191962ac5988ca3a3545e8c915a2946e8e742c474e307d26223e618b936c444988ad1422f4e9)
(br 51
(k 7 26 0x2c4718871d232c6e8b32326a45f8c50d114e1046e8cf1664c8830a720433c890410141a4ad0ab25426433cb713e36c628fa16e354a1071a766486b90529426cac8dd24a464628db2e42c4679a91422cca891f1aa21a8b9191d249471857c9b2a2918889564ac6d8c54c441c74871162162888749322ae3285bafe54c989370e9534464a51024a441cb90cb1124456b1074bc718509aa8e8e7)
(br 45
(br 159
(k 8 23 0x264508509362cc448410ba444564bd102186348619a2112568569ae13130c950ab1d2474828e31ba5882dc991b63e8988d727638c6e94a1294148c8db24a5c88292b166444718db24647c8b9291d2494434c323229e1029d8d218620e9d8dd2944346d8c52325c84689b1b62e46491918a988888c51d22268c9352168eb7a21a30c8591323e32ca19351495b46e8a128238c26d2516d3a4434c508ba2630d191070ab3a45894d25e4a48c9111c68e8838e91aa494a18e34c41a4db6ac4bc8391328619641c6a9314344ecb70bd21656885a9a0f6598839d248c535250d72621a48992517a474749594444d4e31b6cf8e7)
(k 8 28 0x13b23a42c948c50c3434568d50ad444928e910b464988959421866486b956222a79171ba2225f88b90b32c33c314bf1362e48385fa4a20c26c9914e23c2e54f0931f46ea2638c6d8e71491594348e883abe2be948e914318648c8e95f1363a5110e928439d250e945c6d8e312b2763a48b8db29e374558e32dc5043888ba1a36cc511317a30c528a119250c978db1ce8c86189b0cf44c8e8dd1ce85b562463a43a51126e494629191ba0c74ecad92b17e3250711125e8688b9960e9234588d725623a5f88317229c3d9070bf2f4448ab1431d26286796637473a261860fa8991d1ce37495a1638c30cdb61c3141dcad1664bc5c8b71ba29e82889a762864f8a70d517a2ac598c913e5f86288c992234a68bd16217e6787b2462945c8e920a6184184f9863745090735c35ce31b639d33))
(k 7 26 0x1c633c6584c4c9132618898f617ad48a4a3a23a50c46ad613b1c4410a14d41ed590d10ad35c690c91ac958688fa2225283897223a2842fd111063a48688e8c31721f459a0a4d82853136c434dd1ce132294928871721bc8b8c32ac4d48e90d142344988c931436c618e711147441d2f10d4a48b8619d23544acab1ba38cb70bd17e22e9f9072622948691116e14a6486516620c6d8e746420c468bd08248c628c91565648e8dd16639d0b))))
(br 207
(k 8 26 0x53c658b30cb47430d1312548c418618722325685e9d2232508dd0508fa5f8e311920a434719ae246414a092922e5c83449910e44c4f8bd2621bc2f5190c322456858906284648dd0c325430c8c8dd1f430d0b1c4738858a51ae30cab0b936c48c23d1121a45c859191421ae8e887196186559590b12b41a26188111e4746920e354718c90d70b13442c4e320a324838ab294284324c32fc30cbd1b6468568bf27a2f45c85c8b117a53d0525647c434db10d4c41968290b20c7485fa4a1863a4538cb17a36c5ca321624d4ac94217e36c918a1132414b3094a664dc8f92b2466b8dd1ce4d81a283a46544b092924a4348888696654c8c96b1d224639cdb13b45c49473a1617e6a8869ba2ac7196e2821c46b8dd17e674558ad082584508db26232441d0d1a2494c5)
(br 222
(br 45
(br 159
(k 7 31 0x44cad94f27a2e4658a129247c9893525217a9291d28245c7496d20e11a648dd1ce26648d05089a6a558529c62269587489da1a3745090722e2ac7196e1924d49298a113306888a110d45ca18b71ce4ad1913136c44c88889ab24148e8b71ba39d0b)
(br 153
(k 7 22 0x6322605a6e8589862fc48c951562b4598618b135c6485f943192208888ac9425c4588dd6544453507d31420494a321aa24661905156324478d21ae156899051c6374a51051b6464b9071a224346d917232988988c51d28e8e7)
(k 8 24 0x1110ab48c658a1a2659c5092526a39c444e91134a48b91d0a538c6d8919071d24748892f22e374558e32dc3a4509251b61f4c50498bd44c5f8c32862e46d92f1ce325190ad05095a678cb0cb4745b92f02d37473a1621a2da4d511111534414b325e41c5589899659c958e914211f44d251c611a6d8a493115f2351d0e326a2fd170c30692f4508db1724bc739291928c88392b1d221c978dd14e2cc718db2dc4c4689431b61f4c50d11072dcaf8688e72b46591d18a2f4b094125e37495a16c382948d16238c598bf28222e294b706590e318264a509921c5e8b30ee0bc478bf11c42c50a3250c21d251252e444cc51251c44648e8b94c423c6e8cf17e414598cb1ce4d8898b90e22544d92f29c29cd70678b144c48cd717e1944a90517239cd10931322945b8b91b639c628fa14f3a4a19471962ac5c89da5e4dc9190521636c2fcc50bf27c648e730d7b)))
(br 51
(k 8 28 0x715b4598ad17a4646186b8631ba528958d221a4a4618e31d29d9590a5474226598899862f4508dd42c30d310470c65582acd71962b44f8cf17e4bc8f8a12324dca6850a3a19e8386b9c6354344e90c33245e91a0d720e5047487d234294b3156264618c917a3747190e20a45cb91b62322f4638a515a2cc418bf04135442c8f0d5584988a10e92c46b882a3e1726d8dd26c4c4688db0fa628e712521a42ca192b2763148b8e910d374294ab1b638cb7)
(br 60
(k 7 24 0x538264d130c5f8d508d2045988908d2946485295a2825c8528811a28c8a0a56172222618dd1aa32473ac223250823c8d1724749a8a11c639c6a9622564ec618e91ba344508992dc1ae8891d24a30c5c9191ce9886b88c9134445c8e90cf434414b30cf41c3a43a51121a5b84a97e37448c434d52847393612a5b44c8a124a1bc5b8b92ac4c4618b936c4c4508db0fa6285288696632c558c911930c8289d96e31430c529191a43151d1ba39d0b)
(br 33
(br 115
(k 1 0 0x0)
(br 159
(k 6 16 0x19686a763746b861a3e3a4839130b111a50c5e8c926a888618ac9071ba9d96e28617a8894a20a50c6d8c52e430c294d717236d1916d13636c8c8c54c452498865a3242c718c51d24d51d)
(k 8 26 0x629052564d4a18e92322cc26d1116e1ba2328ea1629e6bc9195f1ba35c658bf44c35ce30b936c4648886597e4146d8c930c2ac9d9351d23746592b0a13144ac67a1a4644ad430cb2cc0fa67887172294444cb1ae17e21c9e98f30c598dd44c474e311311d30c628dd16e2cd0b14f36d930dd14e3a45687d19638c6d8b319207491a3e9861861668990e0fa628858dd50c558888c535c5b4828e94d426c6196e1868c86b90b1862fc558c91a444c888e31ba528868db2325c88b943246314618dd1564ac6d8c9232988c293118a26474a3a9989592509b23a4ac6ba0e45c6a9291563a46e9191114342348c89b18a1c4cb0d716e7185890d14e3a4658b30cf2fc6b8711722f4628dd44c2e4db11323a414869252822dd0b0a722611a658bf1721943553118a3a46b85f8d72ac464c930d7b)))
(k 7 26 0x2c4a712a1f46a889166344265350822f4418dd1ce11a5f86b95a284344a50e926a8e8538b117a2b49a8e91a249435523105194508989661425f8dd1ce4d89899223a524928e71b645c3e97214e2f4618d1106324598509ae2e46d8e74644c46d87d1a262861923172294839291d233cac83d93f2b24ac83a1a3546e8a79662ac7196e27628252865a225645991d1ba39d0b)))))
(br 97
(k 6 16 0x5591d2462fc504c50714c426c689622465c888a9a2dc8588894a23e474aca0a32444c988bd1922e4bb8db18a8c8e7)
(k 8 27 0x11d2cc444e925232c648dd20a36c990b723a4ec418c918a224678e3196228051ce2265584d97e1661624749b1ba0a6558c912a39c1ba2997e15926c294cc444828c5166464d705f8c91ce2ac5312a315310828c5264468ab17a354478bf102324988d20d7444588c51363545e8292522343495a20a36ca09291123747397219644c91a2e0cb45c6b8b91c6374a50ad21a16e748c52824145f8dd1ce36c41c6e8e72e497883a4638c32d0b16d16e3a46d91917214a6592319239c5585c84da262ac6e97e21a474c50dd22247473a169985b93523242c868c51d238d171bc44c7192b276374988b91b635c7394e13615a6790708220a44ca524a4643b87108f2cc328891322844a8a71962fc5c8c509b2dc739a219e1665b85b9723a4284bf1ba234718344cf111294294e31725685b94e24a6289d9b639c7d))))))
(br 159
(br 115
(k 1 0 0x0)
(br 109
(k 5 14 0x5050520e45ca88c51550a726c5352315a3053b2b24949b8cf1374c4888ab)
(br 133
(k 6 28 0x2526196b25e584a289b93532cb88ad21a8c9590a291333c5b96a28a3d96d17a2c2a08a110d4ec838c91193146e89da5618a32cab1d20cb46430d3711944ca092b20e20e5b8869562ae9194d1aa3a51d0cf1a230d05)
(br 77
(k 8 34 0x9193a544528c10ee21c4789918e2625a88992323e5446386507d2d447cc110e2949a9aa2c430cb708f2f456a2211319e30c9198b57d1d1550b748cb304751326a6a8b72847485fa0e4ac28e3368993a3043b8a715a21c638c51a22946b861996186b085f96e1964782fc67883444a896114229c608ad18a3446b94714a2dd7d17218647498a1a19e959074642f44ccc32463549589a9d2a0844cc34dc2ce919a332e614bf9612924f4ac94f2a24c4c191d0ea2948f89927629c5c8b710d57c6a8b117a4dc7492b282948475710b717a33c47982434a68b1086a86a48a6a825440d766cb588f644ad90d2a24d4aca2223e9d89191f4a41dc91a6e1194ad4712b07d4eca488310e51d610b935483a0a29a3a4dd)
(br 101
(k 7 21 0x1864697e17e888991563144448e9924ac444d71252529b88e9172943454111d22624a585350618ca8882cd115042e6aba5214a8f837a5e2226b8c726e08d2229992912a11c568b308631cb09810c94c4a286343444c8e98a4ad1909ba3a45c30cbf1564acb908d23e1f45c92b226494aa93717e46507)
(k 8 35 0x7123e26659c50cd705fa328e93544430d3d10e17e5b86ba9223c4cca71422b45986b94a08930c195232e45853722e564748dd0c30829863d91710e5646ea1a13126631cab9433065ac41941464438b323e2c45b850c8897e8b92f1aa3a46b8a10899862e45b94926650497aaa41c44430d1943430cc926e22216350c979112a26194929e41c6ba0aad86192f1132cc838e92864956d0c312335d5f10d0bf1423251716648cc505c85c91d1325289b9ae2c46ea0a5b4568bd1424f492846a265442cd0718a4c4648d51d220a46464a1a23254486a52958ad91720a7184c4bf11f48c5e92912a544a48a71232928e92f2da2aa8288297228444ce322e16ea08c910541c958899d23742b6828b9a3e35c98925226374ab96d15a41c5092b11324aaaa1a22638c6e90d3153b08d15f26a2a26298619e958a10d72b4528e91ba2dc2fc9291711e4dc898d7186224b90dd38cab))))))
(br 153
(br 115
(k 1 0 0x0)
(br 140
(br 109
(k 3 5 0xbd29e4d491911)
(br 133
(k 6 25 0x1770cf344a9867a1a5045ad050a51dc9a9611924bc44c6591e2563786198e27c3456319b28227cb1a0e226504b08cb5145092318a1365e850cb320e284378a791a4d49189f19624cad19b11e748a78b31d2524b7)
(br 101
(k 7 19 0xbd95f0c119e2c2b9a2e4bc3b8d716631c32497aa62e64186083799e9b84193750c4ac9b0608a5474a2a0a22e44cbf1720695ec528b0a2e2c29894f0c14d4585451725dc8f8ab8de22217e3392f0de21d5310523a9b92505f19e4441b91f0de4d98608930cc5)
(k 8 31 0x82ab60bba8a4dcb1a4653c8697e31c6788f0cf16e5982d94a23a5086194e19e5688708e94329e828c7252186ab94515a58492972222988c504c511286ada2e26e7482bd230ee59c638a12c24145c94f41c2fc678873461dc928b320e59cab8c71064dc3789309653caf94725289856c898d120a54cc31922f45b92f11317c3289f13a17a8f8c710612a8686894e284568bb91f2c24c45e93519231cb316124662889859a1a4386394a3a42fc8992311356d071ec2f417a67a4a17a1452043499e31c3a88f0ee2bc748c114a17e5a88716e2b4294274bf16a5988990688894aaa28618688a0a0c1414b90bd20a55c9493718a2b523040847a22679710ce2f4a190518a29c5f8b922683936182344989412a64345c9612863245b8a7a0a3a52b0868c126c839131294acd7))))
(br 110
(k 4 7 0x12f4348f860a2638c568e9)
(br 130
(k 7 24 0x2dc2dd432f221c9a8a720e16e9195510d196a88ab0579966d888966222544a2a9e29e48c8b972222186a29411061b66585997e41c5155516d4d447d3d19e23c9b04ed2347ca7943524ac861a6e08d32d1d0679969488692942c42ca291f2b2504b5885a0e17e8b91d4ac474e3)
(k 8 31 0x898b5a3a534a19350c53a416a89aaa4bc22e74a161b69e8d1042d1332c598e31b63145e89f25e5dcb193b16e2e48f9352625b4ac91d4942d4d700944aa525a8a113250cca867a5e5941a4b1069534ad8892da51435d1d0f62cc9896118a2dc6d91743426e92a0e23e36c858e91c68882246891130c4756d0722be4987113e56c30cab2b20d733c8f94f17b30ca386f03b24c9e9570cf186c78cb0c34dcaa8ab2b631d1314d23a958618c145c33d43035559495350cf23e5e8af87b26e5985998a2225b9072fc4a430c2350d444558b725641c21a57a16524a089526a4f4434c52b22225288e9c66484682753b1aa56c5792910e33c494d715f1aa988ab1b616e598689862be8e86aaa2888b918a1428b93510742d23)))))
(br 162
(br 133
(k 7 23 0x2cd1123a678c311a2ac4090d1625b45253726a314b09411d218e24a598811d224cb087497a1d25b88d1252848b84692517a48c88986434284c54642328992b4a44646790d0a62844c9291aa31c5b92318664832d192b2504a4a0a2566e8e7)
(br 140
(k 8 35 0x2f48e891ab623c4f88d0de45c4a95329e47d1118a28435d4117209b22e474af87b48c6298628252826ccf3446753127a4ac314658b34d449488a5220e1bc4996b0f64d48f9171722849595a2829b84951d26a54cce84948109b48ca988d23a948494cf17a23ca78cb0c30b333d470c354c30cc708d59c4d4d74441a2348bd17e24c9e92b11a4dc9195a1021ec8e9792ce31465a2e19641c9594a1356a5310a1a6a50a261894ac8f89514e4f45e92926e31c5f8949862cc5b9920a745c21d13196b08989114344f4674888bd27a4a49a92b0ba5ac4458148c8b888a0e4dcb08cb282828e7111161414db1370bd186314388d10d12d51323e2dce9)
(br 115
(k 1 0 0x0)
(br 110
(k 2 3 0x59c828e3)
(br 98
(k 3 7 0x48c89925262344868db)
(br 91
(k 6 28 0x689050ba164bc89d1aa524438c323a1a24a4b09252e44149914e2cc2fcbd1624d44448d0872844a51713b434414599b621a558e315922230c7194a1c6648e9)
(k 8 37 0x24a16a30c2d44a85f11e2644195f1aa2f4568588ad132494419ae2cc2c49299e5b430d0d11f32c344a550c50d31444b0892a922869b891a0e5049a8929c612f1c68899221a95823ea197e2626493d2764acac887172294a08e345c07b17aaf8d12fe4ad1319233c618b92924f4a092f24a948e911109194d33a33c599914449797d1724dc95a861623454911f504435171554a45e53527a38d05149474234224c320e2b4419b61292d459c2266793a2268391f18e1026a8b92fc5289913b2865b48391a2cc16a264349652e25b4209491c4bd0b52c448d3d13150495937071102234528d72524aca08b11868e8e908895523e5fa1a2229a8345232222462226193547c9491d1aa8286a857d131965051d172344b096d2622c48693528447c6a91120e6d93611325e17a88935234b08391aa2b4378e9172494ab)))))))
(br 168
(br 51
(br 115
(k 1 0 0x0)
(br 189
(k 8 20 0x42c9593b1110c32fd130c12ac508c911337444d17034a0a49459a462ee5b51912908144c478dd1664344156d1c63549b89f1b63e88286ba32252898d11aa3a45b8dd2944348b8c92323a46da6225e4a49588c992504918e347445c918d722641c5f8dd2e448cac92b2da37483862a2e2cc30d0b1c62520d2caa26246186658b09ae374858b31c62228989da6e27c7d0d71664a49588c98644c748b71ba5288991924a3a53112520e4ac899231c68e8619b622e48c6b91320e2fc6e972cf88b871a22324a093712336c4750b1d21372fd0d0bf2224742349798626c23cd726e1865e90d17236d190cb1ae434858bd1562cc718db41447c828e925e6e832262226888e916e1965045ba3a19642c8e91743441c4aa0a1726d8899231a242c7488b98a1d2678991b61968e89f25e618e308fa32194be8ad0ee5349892511e584868b326e11a7192b1726b8608e937581)
(br 183
(br 109
(k 2 2 0x4642f4b9)
(br 27
(k 8 26 0x2dc9d867a6237464852a222ac8289a88d14a29c628ab16e8e8389431666b88993b26e4bc8590519245cc30d72262e4989960bf44c30d0b2462dc474989052cc50cc799e22642c3d95f156a989b9ae18a35c6e8e92269d8474cf20e47c868d517a3752b0bf15642c9f0a516e30d1773c44c688a51362dc598b926e172748dd13b41450c889ae22642c8895320a5046491730c294988b32da2e46a90532d9911313227c588e92823546285b9362cc5c8bd22e4442e4a51134c49b8c90bf2ac6e88ea0a24a444d711d11d4348590519245cc30389ae30c6289b17265b4a23a374e3)
(br 207
(k 6 24 0x8c99e50c51d5f26e24c9ea263549d9410d548c44d3118a2f45b8b9067a568385299215619667a2e21a6e86e8cb41427626d1322e42c2fd0511a504558c51d2324c311d0ab35ce3)
(br 237
(k 8 23 0x23a4790d172354464b70b95044d95526e324538ab1ba22244cbf13b41419e958b320a6b86b88ba2626c5c99621a42c888c52823a48291719227cc30559ae474e308992b23a678b728642c9b93b1923744ed0509596e558889ae2224744dd0d22e42c828c930c4c49290d20a2945c96d23e6588e8559ae71b6e1362cc5b8b91aa3a4869551194c4649371ba276828a191135c5b46b89b1724dc6489da0a65844d232aa4dc8290b1d2504649860ab35c6e9c6cc88c8294cf26e898dd20a2cc42d1d11120e17c59913196324bf11d222256659ae1aa9888991720a42ca08e9192618658ab38d93)
(k 8 22 0x5f991494a09111c64dc7486193743450c6596d29e4f49791f2c2194869371362cc44cd71724c5190cb27635c558e341417e4f9ba1192b4748b317232c928aca6e3242e4898c92fc3746a8c94c43a49295622644433ccb35c2dc8292345c32c8994e20a2fc6291717a504748c930c45c6594113271b6e1552fc8692f17a3148b85fa0e5049b8e919211333c5b85997e2f464a3217e2ac6499618635c55a0a0ab35ce31051d26eb4a22641c50d111c64dc7482fd5f4344a49e94925e50444cd726e26c628b717a3245c9314644746b8ab1c6828868e337593)))))
(br 201
(k 8 23 0x42c888b322623214a8e8dd33c3253108ea462fc6289b0ee2cc2ad1135c3a51711d0cf35c68917166828a193b1ae44c5c9962762ce1bd1321645c26c9918a11935d2f13727cc316b1567184a513161444719371d217e30d0d12345c2d69489b1134ac9b96120e32444d0b0951944450d17223a50a3225e4a45252323a4644f91729e2cc71a0a252414719ba0c80c93136c21c679131d241c4750d14e2ac5b8dd0cf21a226888c526e41cd70c79ae1326e91d21682831868a4642c3783184e63c3b94f0cb45c4992f18a27cc316b10e7189d93136c30c898b317a374838db2e59f10d2521665b8b117a354648ab14a4c44448694f11e2ccaa9a32c247c4d8c52824dcd71721d28b8949ba0d148c6e95322e2cd0511119e2269192f2a645c649052166188c8d711e30c4455517e276828b926e3249891f0a5354cb0cb1567184ed0536d81)
(br 207
(k 7 22 0xcf4444a5192823145e867a623547485f9072165045e8c519221c598b125e8e8a70a52ac5b85b8e92e45b43ea0a2762e4db13b0378cf2d45593744c5c8e906342c42c8995324650c74a2e17e4f89918a4bc6d98638c4dc91888a86414a7865a3e4ac838559c66b88692920a3a4dd)
(k 8 22 0xbf09b986ac9111075544456d282414415171423244bcdd06947c56444d3b1ba918898d7464434749111322cc6289b16e20a6e888a4a20a838e31aa27c6d8fa1d2434838d51b645c649194c44a495973282414918d51c68e86b86ba0a32c958bd16e3a4414dd1072b4444b31194746a94a23230c898dd20e36cb9067a2624a91891a22314978bd13742c839172823a46484d92332a2566b9310c891a4351d0ca2e4474a146442c68886a3a30c8c91729e27c59a0a20a474e31291c6414dd0c336c1911d2522e4aa9231aa10b4650d0cf2ac32d3710b3241f4889432463544d97e27653d050b936c48cb59432764447486f08942c828db0bf27c9798638c4bc48ccf15341418d3b23226c9584da0e23e3b8c511150c598b91c66b8608e937581))))))
(br 45
(br 115
(k 1 0 0x0)
(br 110
(k 2 3 0x2dc828e3)
(br 189
(k 7 19 0x47d111d251c929431aa16a8587494d1aa95889942222a089b9b64bc44ca0a2e32438d1d0db2222ac8b90b252345231132ca4dca796d0bf2f4aa844ccf4c42fc9f13741c4dd4116132442d1d0c335c4dd0d17236d19068a46286658a72522ac6a8bf22e2cc48cdb11d38d05)
(br 177
(k 7 27 0x42c5f9952da5646a94727a4bc4ec9796d2b251c6895327a618b3172294a6888a461968e9310b941c8b8c92824dc504e915325253c5f93122635c9b8b921a8c82253b11942c2ad2316e54c30cbf23a45c59a0a15e44c8884694a35ce311720a3144191918641cdb)
(br 195
(k 7 21 0xb911135c5f8b328238c474cb0b72161aa4445ea4aaa88e8b930c41d2b26e17e42cad8b92da564839311294dc5b91d16645d0d0a0a5274848d290824bc4f9070e91964f4a51614446488baee2569896d2822568e90d1232dc44cd711d2e51909d9a253c6b9070d748c558b319638d0511f106584839252fe33c4791912b53cdb)
(k 8 29 0x1969497d14a2c49d8aaa222dcb08d5106284444ab27a4c4959071c645c8588e9921aa9b9411372527489b86aaaa8688995326e27ce59411926bc9197712f4744bd3120e4345b88e84451333c4f9ae2465ca3214e2526b94f22e2ac598bf19638d0511f14241cbf96d24a15e9894f23220cb588f19e6d859c859611c63544f93b16624a95aaa5645284950d4dc5c93d26224a838aa94214f42c889772fa4c49d8e32a697894a821566d8a0a2e2e68e8889921562e447cd50de3149495f13e4bc68868a1645d2314f2562c2888a4a52226bb8c90cb4c4a089493125e8e8a192b35c4d888a1a1121123e8a12624746517236d190652d642c35d2322e23c598a71962766d8d51562fc474e3415b7))))))
(br 115
(k 1 0 0x0)
(br 36
(k 8 26 0x61885a1a5cc9e9310b544c9d8e323e16a838a51725f4558949d20952fd11111504354a111f36c5049da2e3244349893524a56c7192f2563151d098a523146a94d0cf474528c90929ae888b325e41c4ec98a6e42c68a4623e4c4a7865a5621c4d93720e5b4868b923a0c132c67a1611e444929412464dc5c96611d196678a39d241cb09430e94445c8a127a898959070cf5ac9793d13e5848f9412866b8a79b68c8a083da7a524b6891a32444a7861a5245c478d50c34344eca6a3a23a4650b10b2ccac8ab1b623a71a0a25e47c9490d1d22e4dd)
(k 8 35 0x4346a85a9864ec9e8bd11a5345b8c51c626e7489b1812fc44cd71374bc2ac8688d2fa5cc9d9294444445f92b17a3551f092a163a488ab217eca96d111294445411292e49885f94141c16e8594226e6d8a08c345c648a093120e8e8898ad0bf44447cdb2a632444d1d16e4bc2e5071563146890b05c9b642c899294dd230bf1961024c45286791e2f5291925b48394117224a41c5ca3a0bf4a5110cf18641c888892fa504508c923a3289491135c4a50d1b68c89e9532c24444691714e464a790b13730c8e8618cb434434b117a2465b88591e2465f8d510d2ac2acdb1372cc474e34141c41f50521a42cdd)))))
(br 115
(k 1 0 0x0)
(br 33
(k 8 28 0x8892511d4649885f91a16e6a93548c48cc50b72ac33c9b97327a534558d52765246298328230c9892532c2fc2d4bd1234ac4794f10e35d071ba25641c6e9d224a3546e8c92a64dc959051374648f98b2da53d431112cc4dcaf96d2d66ccb987b13e2c4ac8ab2b660ca99492222dc4c54318a86830c9b2621369b98b15e2520a26a8f62b65e88c8bf4ac30d3b16635c4749b9551326585f9061365885f8ad27a3a4a10bf4346ea26193186474475194dcaf886942336c19410cb41ca989ba2627c4bcb11aa2f4628474869491aa50ccb3249185889d99e568679d229a26a678e924a444a194125e598478c328214c4a88710653c569832a648c748a52ac48c5996e3750b092a0e444658ab20a45c5b9c614233cc483f16e5649d99b18a22e47caf0de5b4db)
(br 60
(k 8 31 0x9893b2564a4929172822e468a4647c5e8b120a314a7852996354558295172227489dada24a474828b11aa4a5591314342047490d26e4bc478bd1aa2c46892915a32c5590542c3a44395f0f626c6289914242c1825f8b92166a8ab1a24c4598b1196898e308d17223cdb19212311d44c8b93a4f44c4c525e42c7485fa6e17eb088c98e2226a89d88ca26948528d11dc2fcab1192e444ca711332c4750510536c314c930c0c346458a224f45c8cb0cb232828b30cb41c9492517e17e7192b21a28430cab18a6b88688f9c6414dd)
(br 78
(k 8 28 0x26d114c523162324b687b1aa2dca78949d25ac55850d310fa26c4396b172554a494d28e2aca08d532c97891a6e22e53c5c9b60f632c959291b6a98438db4345642bc379b682819e59a9e4ac8390d2923a4a095f15648d0b1c624641c4dc9290542c648a71aa2f48b8ab1593145c898a822dc344c305120e6d88b94a3a42bce34ec4d45c51909950420ac08a529e264a69294aca492f2a62829d8469194c432cd513b44453c9b9d220a0fa6a91e2c51d0cf05aa628e895a1a2ac588c318a38cd71110bd2fc2fd1d1aa23c8f92b29e4dca493d1d21362fd290512221865f8d712620c50a322c21869299624a3a4949111068590d0630f61bc528c52ad1312f20a38cdd)
(br 36
(k 8 29 0xaf13126a6449e8b117a5249294d2e65646aa5630c11930c5288f21a41ca4911286a7a160a542c838b918651d551372ac50cbf0c357c3a54112f2165ccb595b2a62dc558c34144dcdb1c6262464a193508d36c528d10d14ac5b9052d62ac85a4607d34483895a0a36c6a8ab14e2e49e91718a22e718e90cb0cf2d46da1a21a294c94ec444444a492548cac93110541c414cb21a2cc494e318a284d705fa462b68889b9d21d25588c99652445d2926a3161d250a160c342cc50cb2162c4b894122241c8f1310cb3050d4741822b4b093623a888e91a22aaa78c8ada17e8681c52550c17a609072b6444a785e94f22e5292b2865251909b2461360e4bf04b186468589265b48c86894a988c50b52643548e8cb28457c30c5098a1bcab1662521965a831cc346431483a4623c41a162869ea2620a38cdd)
(k 8 29 0x12b2762328b8991191ae918ad1194445e8a11923544448ca4a11d48d2f0bd19e4ac6494f11e8389196e246414ab11d3141ae918b126262c628c92da53ca1a3e37447c838dd3a41ec958cb2cc4c4a18c54345ec464bf07e54ca49470918e915a2e4438773546183b0beaf8931ae2cc5296d0b32c42fd1f10d4f4465170bf50c478c5156375131110dd44ce306599e324638b715627c978608b113e4bc5b94a162568829a2226918dd0c719e434a192b25e3249187d14a59a160c3414db)))))))))))
(br 39
(br 9
(br 153
(br 90
(br 109
(k 1 0 0x0)
(br 162
(br 231
(k 8 23 0x11120a222868888b31c641c8993124a4dcaa8dd1cea184d92962426d1d0e92c25b53508723a4ec918c31ba38c7496e23a494568e71a23a4c516724a41c568c9256344658b7142196a08889d211730c648a158519038a324149b92b2aa232a08e716e6a4d09792b23146a9291075c4588dd1d25250b10d23e4c4b094d1664747192f11349474865a0e20a26caa9371ba39d430e92c29a8d09315b42b60d24d8c9196888a12462229894146424c659590a24dc2c8892f255462971142524588e716e354748dd42d99)
(k 8 23 0x41c4c85f93623c6292f15a2e4648d51262165b85f8599362646b8c50ca5045c98620a464989351315042dcd118a5549b85fac2658888cb3a4504e31ce1562b2599250a21f4748b920a3548b8930b32fc26c3d9350ca1744c97d2be5546285f96e354a08b91d21dc979860e228285905192464d48a119e2325b49e9491d25b8c51111d22ad351314dcb085b893344cb0b7162718e76ac226889492525546896122e222a08b89112b22e4a0a0a3a450c2cc498cb08a295110b7344448859424c4748ad4646e8589c639d99))
(k 7 21 0x3444190715a33c4991d18a37448c7b14e2e45f84c93717223c5f8ad2cc33644d1117e194948d72aa2dc4453b25e42c584c515633a6a8b91173a4c31ce0691aa2251114219e26c9a8a52322e4b684da620814749889b24c354a111c4c4499a221a3448894f1d2494679072dc4ec5108e8af20e44c1f4bf2623d8988a22cc5389b90e2245c8e221626c2e92f23a0749a87135c5044651d262629962262345b91d20e414e3)))
(br 99
(br 115
(k 1 0 0x0)
(br 201
(k 7 21 0x868d72ac504889592624946b9661aa4189290722e2cc88a261569d8264899431061949b11135c5386f17256c6a8e91926186ea462b64742393717e5b4b990710753c8c94318a4c48992511235ccb0cb38c35c2dcb596633c528d10d730c3893b11944c6a89da0e3750b1230c54c4db)
(br 171
(k 8 20 0xaf88315e13661937226284828dd17e48c4444695f26a314a09051ba3a4ab13b38c5048f9172324dc2394318a1c4989131ae6588e90d20e30c6b92f2263750b12b2d61bc8b93b11a28426cc320a44c6e8bf24613635c898c51ba3a4ab1c623a494449732864349891318a35ccb11d1422cc6193b1ae324378cf25e3750b5a42164d8b31265cc30c8314f32c30d0517344c2ccc90b32fc6e841d0b48c57c858cb16e3149a9051ba5047495627632ce36ac53cdb)
(br 210
(k 7 21 0x30c498b31c62fc828cb12f1d232cab2aa27632caa93711e54d970cb624838db0a523a494aa8714d4524c91ba2769185f89b1861bc418a112632c6da3215632c3185320e24c979230d627c378d50f63750b14f2564947490723248c6186f11a3246e8e32dc2168e8e316644c6890d26236cc5)
(br 204
(k 8 28 0x749371423244990514326c5f8dd20e2224749292f1865992910744c9192b1c62be658db10f22233c348a520a38c4691d1ba3a53511112b474578db1c648c414c30e91c646865865a0e9d85c8de3246e96e24a38c599071d24346898a14a2e4414b32262f44189f11a2fc648d70b90f6618a124636d190589661566b84499635432c9314a2768b86f14330c265131ba858bb8ab09653cb99832a66cccb9cb376186b595f0d64ec26c828932343a55b0ab4ac918e319636c33c56856a8a1a4448a51c6474468dd1d29a85292b23a2e45795f1862346d8e90de38c648dd2dc504718db1664346898a1962e4414b31122046b91313e2f46188d14248c6d88317e325190589322dc1050d0a2204448588b714a688c51451c42dc8d1aa1bc648dd42c37)
(k 7 22 0x791260f261a1e6ac26ccdabe21a6492b26e1bc6e8a117e1864186b8b720e5cc5f95f4ec0c6679070d645c9d8c344c2cd230871aa44c74923186294264d720a29a6e9560de4ecaf9c60792dc4ed5f18a4c48e91315e2be6a8828b92261950f07b20c9b8bf0a518a558891ae65841c898c5162598d127624a2f4d70ab21a6181e4b318a388d50b714a414838d529a658dd42c4c4918a717a1e4618ab18a2e4db))))))
(br 115
(k 1 0 0x0)
(br 201
(k 8 29 0x4d91d17e00c319a726e54ccf16e2c46289f14e53c5c8dd26235c498c90d51624d4a688714a2e4a88b719242c628dd25e3a4ab20a10b17d4449791926a6798b2c220ca78bd17e1ae3890518a21a5b88f10515647c8985126e194508832c2494579723249896627a4948f90748c58413a18c85847344a98651921c43792307b2fc558d7444538c50a73a42acd508c93a4ecb704d8f22cc9d972618858932861f42747721e1ac4790509d15a23c9b87d1022e4688a70ad1565282ac9d12a194c326c288618770c333c558511aa136a894326e15c4795322e4184d8792fc42cc911d27e1e42954f1d2276558cf16641cb70af0a11e45f94d1724c43488120a41c264c91124dc71038a3a23a5094f20e44c9898a65832cc5162324528d71862dca19c629e4348f82749b4c4aa92d09b4ec2251911f48cdb)
(br 171
(br 222
(k 7 20 0x6b8ab18a8593114e45c838b9192374444bf0dd24c2fc679552925045295926e23a918569424c42bcc9172598888d52864a48c9171a242d1320a1562464a44c88d15635d112a63549e8b922e0f68f89d9d23244650530c5cc474bf27644c5599114f524b68e928221633cd718a34241d3132c3149a94338c2bcad8b311e2e4db)
(k 8 19 0x3a4528858c51d24ecab10b22426c5f20e3743d93110b17e918ac85589d444aa9410b75849792326e256838869922e4b305597a34485a261291022cc6ba224bc6284c9561a25b8b909d3547498623a1192948ea5241c899491d21d2a0821d0b35c45c86a6211d284c511d1ae4ec415291d24c47132c16e659591624ec9a9c618653c5c88f36c4349191f1a235c4994323241c35c5594f1ba85842c55a2248c9b9071925986b8b32e449491a761252f468a2612313a2cc6ba222dc6292f1112aca98b9113354749862322be8b92b276494b090721a6444a51312925e4ecd109b4c4cb05b9964ec9a9c626e1bc9188f36dcf))
(br 210
(k 8 26 0xcf17223c9b2264dc498dd1ae3248292311311333c6e92325e42c628e92ac48c988ad08e2f448cbf0e23142c4b711123c2dd610cf284649051052e4b30ab2263368c9231921565f8b909d4348284e8e93543449293b1d229cb730c2b68690715a494494832321125f84e9722843a49691919241c59a1614a2884da2629e6893109b29ea186795f4d42fc5ad73262224710ab2161c4d716b1029b8a8941262629962622628391116e474828d722671832d3129e31461937246464db1af0b30af4657310613a828419052e420c4ac4f8630de30c3d866234eb99b69c66c572821966a8b991e284a986189b2763a4b5abe276718989b60b332c6b8a71c636d371591ae1c49b9292a63552309337454c498379862cc319230d65f88e9251aa32cac86924638c748dd0cb11a6b88ba620f25c84e9611363747498a1aa4d45c8e31963a4c30e929432c5989518a3750b2ac37)
(br 204
(br 162
(k 7 19 0x4748693125244438888a462465b834523222c48a0a6a50cb6844d1124a554bf0cb142294949372164ac7193d3244744450d2462349485b9b61b6318e326a42d0514320a186106414478b72cc5e8c90cf2b63245697e35c9186b1b688861a160bf26c26c8596654d071431a26bc324bf12949457cdb26e658889d28c8558e922642cdd)
(k 8 25 0x35c898a718a2dc5c8ad97e4d8831263746490524613611e48c568b92fc5b9051ba4bc858c51d25586b8679134944451d10b143444978711428688f16e31413e4d9072565f89b99241423a829725989295910d2b244c5f8651ae4a49d84a4d75ac4655307b2ad1113b354538c517214e748868b918a4ec538e92465b98609d16c349431aa5043e84ea322b4688a71722768285c97e1a20d246443c794445c852a862042ad050b34d4344bf0a520e4ec2f8990fa43c3588f44c470a221626ca111d324494868ad0932aca08d111e2e48e8b3142192a696e0bf1f46488923a2845c869262388858349361666183c8fa1c4509ae2823249898a658494c514a2dcac9051ba2b29a8b5a867188788f16e354658ab09b2845c891a0a464db))
(br 109
(k 5 9 0x514cb12330c2dcab0c32cc26cc517a1962dd3b0792625846a88124a314b9)
(br 113
(k 5 12 0x6199635c45caf88d16e414ab0c3226dd88e93122641c62b1622641d5b09d50c9d951)
(br 101
(k 8 27 0x5289229c3d8af0ee2244c89515a0342985b0ad2841e4618451321a4ab0569321a4828811941722041d4870d616c47905464858af10b1364180d0822326488c942136558010af03c8d24745fa2220c2288c9422326483a14a2e4688ad15e4dc2bcab17e232648a123ab69511131862e4a08899664c4978d750c2a6678a51aa2ac748a115a9a88e1442bc57d3b057a1a5583ca1e0fa5f8ad0792e413a8c8e915e6186550d24a10c568af99546457c6910d24a5585781a1426483c9a2175452dc0bf274ad9862844b4d50d223a30cc90872e42dc5c8c941c20d4d0d54c423c891c41428c9252a24c4c5)
(k 8 21 0x678d526e20c898a113e29c6b83c98a2e44d4bf26c434dd1264146492312522245c438a517a534a884d96e11a918c91724149790b18a15a6e8e92ac0ba1111ed190254794445293628a565350ab16ccf0e20f25e88f16e2e41e43e8991a24dc8fa0a16e648c509f2b62b4898ab1ae5f9662861662fc7b34e07b2750d2162ac2ac86ad6166978d712515648ca08c920a29c9e9323145c842c9b3a44d48590d1d26a8274bf2aa17e8294119242c878a70de294749232dcc3)))))))))))
(br 201
(br 192
(br 171
(k 8 33 0x22e08ea7647c8b97e4c4b5a263749b94920e4bc47523196534a098927a1968692b0dd3a457d0510f36c948929111b6564a09231a24146ea6a117234e307b15648c598c314a474a08e91ba38cb7095a2e3745e8e92823446d98a0cb2d65249ea264dc9792b19e4345c89320a2524449796e0c332c3288f21a4dc6b92f26a4ad3119248d1910f1864448c82ac92a6e434879472fa3549d9530c61bc54d170b724c61a3a1868989ba460d74649190d192948434d14146ea1626e48ca98bd23e45c7490722236c9a8e31354c436c9da861ae234830ab314a7855a261c6528559862e42ac6d9132224d8918e21c644c9597e2aab68b70b320e38cc91130c326cad93717a1ec648bf10648c65a3229e4ac558c31b638d051ba638e7)
(br 109
(k 4 7 0x2564ec4c5511723048c8e7)
(br 133
(k 6 12 0x2b22dc869050c350444c6ba3224a35d071aa3a443c2ad2524632474a220f25ac838e91aa45c6193524a48d1d0d727e26c918c322637529)
(k 8 32 0x43c828c916a11c3795114e2bc2b68987b2be4d44f99e2565b88995b5c444cbf11328444cc18a6256418d50b32bec58d722e0cf44c979171924149bad617e4dc87a762b64ed431ce2224ec8986b89b2745b8e918a13a8e8c119239c2e50515e54427d1721a15cc30e928629ca390723265ccd88f2fe4dc2743ca2613630d5b13b5cc8b867a5639c4fc6b18c23e6b8bf25e1ac5b88f14e4dc8392b54c3169591d1ce3549491122e18c469532764986a92918e54c9b8a115a3748392b48c7181e50d0c315e29c9491716a274438b91ce898d711348c978dd1d22a27183c8af24638cb712525e25e718e9314ab0c313a0ba444879051924644ec9d12627e529730b5474631192e4464d70c32aca788788c8d52a28990520e4dcb995b256276418a512b24ca193613623c509511512aa6a89dad621c9b9051924ac71095a52474719072dc2ac4e90d142256648b7314cb))))
(br 109
(k 5 14 0x1328792525a0fa5c8a70b745ca983c9861862bc718b30b94ed050af48c2a2579821868c8e7)
(br 113
(k 5 11 0x27c4d45688d222414ab0ab2dc4dccb05595ead827c7d18638943)
(br 133
(k 8 20 0x2aa2a220a688b30f25a5a9232374629411d220a274a094913e4948c89294235c628dd1193a444cb31f434419689a322645b8d510f3a4508dd29421a8284b488a1a4dc6ea761bc9a8b522626e8c8968af30c4ed1713b49474ada1a221e4343ca22234a4867942294628c90cf41c2bcc10c14145b8499ba35474ab20c95248c86f24654c618931252744946096a27635d111115344dcd516e2a215e6591124a86857cc10e2264c511727644c9b8cb182748354a1282414649530de24c91a0e8e8e7)
(br 137
(k 8 24 0xf61d2408c703a4dc5c8a7142224438bd11e0c31ae33cab2322846891a0f610e6588911e284568a717a186598418d6388a8856a62344608b514262843d2529250c4088d14a4b45e857a32584a883051d3a43a4d10cf4344c4748d525a3045e8dd16a545290ab0b51312fcac91f23a55c9d0792b4608a395e186b38af966166a88c74449b1250cb2845e8bcaa21aa5a8d1079304475371175848383c9d209b2fc5e8e913235c91a220f24c4b09511d24448b9231ba438748c31ae284558d523408f2fd6f132314688e914e00c948b918e41c608dd2464dc6b90d1c4444a391721e3749b92350c0bd26c6399e30c91a32318e7)
(br 169
(k 7 21 0x2e4628e930c274d726a21c9b8a720e23c3584091119211c448ab14a33c839960cb20d1912619b4ec9b8cf23a5646b8bf21e39c378ab18c4ec6192f2dc32c30d432b22ac6b86f1ce43c448965ac1725583c99653c528dd2aa47c5a8e720a464878629ae95923)
(k 8 24 0x4646587b262444298bf19e4144189311750c868b98cb474738919ae1962d48394356c49583107033c559264d87123e54424d4314345c649960e47388e90d2dc299832462353b02fc9d16e51cac88793623e6aa8635c7392f15622e27c50d0d1321626885591a35c5c8659aa3a417d2f2be13ea88738e91a25284d96e22e60a761ae3a4cf11711f1ae8895114e2e4609191ce57ccd8879563145b84b60c1563548312a45cb39912fe12c8c8c548c5549293d21a56c5c95116e3143b8a72ce46491ad661856d4f1ae286b993123a2846488317e4dc8f8ab20e60cb58e72cc16e8691f1a241c4349b882a6a3242751d2a2658658e21264685b98a141274988c94641e4658a620aa19231ae39c10f1e4508c91822fcb7141464b08589ae20ea894318a4d4988e72cd2b)))))))
(br 150
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 162
(k 8 33 0x1361962fc448a115a1ac3b88f14e2e4498b322e26c5e907226524989371baa1889a560b550ce925247457ce31110d1414718a123a9a8469b624a21a959071b63a41f4559c621a6e96e1595acb094120e344748db3141c46792326e1ec8f9170cb4144794116e3244152b137584748918cb41c41c9591724c6da3222230c4489529a2f46a8b713e2649a86f2b252474888919256264a4a0e58463874a821965045b8c3414288b111a2325088398a156649231ba24d0b)
(k 8 25 0x6e8ab22623c5c89192535c8c85ba8620c41c9314e2fc35c3d89d0ea1f4274cf18a24c418a11922265f88e96e16e8694f2cc26c204ab13241c888a514e57c8b94116650c33c8309b2fc26d1929e2ee5b8c29ae324cb013a9a88d16e4bd11554a08435551d2504490bf0343a5171414742745b8cb12a2f4a08810ae54c9487b1728c83d886a7626505192132444858b718a9198605156c6189320a4bc6b93b20e2dc389c61ae2ac679191622dc9d9411432844ed1705aa2650d0b0cb20c22e8997e21a5c8c91ba1ae828930b519e24d2317d22642c328b91aa2acac9052524ec42cd1132324345231315047498616e32ce36f42ac32cc32c23245988f1aa2e4828dd1ae1969b832d0b2562dccf06b9862dd230c522e7185c8e916632c6488f1aa29c6e8b99ae1969b86b8cb33c1ae618b748c45ce306438c6597e608db))))))
(br 153
(br 51
(br 109
(k 4 10 0xad2620f29685b97223c2e4ab26e48c8c8e7)
(br 113
(k 4 7 0x792ac6389aa7632c5b943)
(br 99
(br 162
(k 6 19 0x4650d23e4a49293b1aa2622946ba2223e918a119245c898dd17e39c4444453516e3146a8e92ac294558a117e65841ccf1623545e8b713e584978c31ae3750b)
(br 222
(k 7 23 0x4993642c898cf2a639c198598761bc26c1b10b0b9226598dd10239c37896172216898c6099216598d21ba39c7b10d17244c7490e35c13685a761ae9182cd0f1920b72cd1926244c6a8e91ce6185998a1ae284568b718a3746a8e92ac26c1f4a50712e49891311235ccb)
(br 237
(k 8 27 0x20e8c95b11944c4bc8ea0a5ac44ca12161362cd370c31ec3446ba46166648dd17e39c2b46292f16e3746a8e92ac314388b720e47c5f99616630c6588d1421868989b17f42c42c4fa6e23e918619ae32442cdd12518635c898e91ba558598cb2fc73b5616644c8593717e17c6789f1ce0cc42c0b0de06c172598e70de2584d8b318c39c8e8f622642c8711d48c6b93b0a51ae44c538b91aa3a4739861666286285084f92a3149916e3746a8e92ac2e4a68d10a256c2f91720e4ec988892261c46b8c532da507116e1aa4d86e9131362f50b09b166318858739663d9231ae2349d8688d722629c378bd1aa2e4748c91ce6185998a2222b45b8dd18a354749561062ac599311122fc8390532d9909b0b70b731474a3a5545f8c92b23748284d9724ec2ac88a2614e1565986896e3547498639c37461a4620e1565289b1124c4898d732d93)
(k 8 28 0x9b1112aca684c98656c9d92b11e24c2accb1353543245ea0e1727486a9312222f4688bf1ce9286593b1ba2346196e106186828a12161aa216b9a261426b86590547451c4fa6e16e35d230873245f8dd11129e44cac94918a5046e8e92ac73b6e11a2aa618e9172284444b319624a2cc978cf1d2504ab0b72323784d88341c32c6890711a82868a46166648dd0b31965f8e76ac37439c4d9661ae37473a1606c39c748f61ae918888b316e354748e730c2ccc509da1a44ca08811ae48c618dd1aa3a4ab0d516e18a3d907262224cb694262468a715a314839171d24742892b1721bc4986520a1065986b9421aa89859a6e21a648bf1ba39c2dd2311115a30c5f87b18a2dc6a8e92ac3545b8628f641c9888932d93))))
(br 115
(k 1 0 0x0)
(br 90
(br 162
(br 213
(k 7 29 0x26c618d121a5844f8a70cb2cc478991aa4bc439252aa2b49d91f0cf41c2dce91412ac32c8699220a354b908c9866b86b86ba0e9188c97344c6e88290d11a474508b113e9b85989898635427cb724a41c9488ca264ec4156d246314bf)
(br 204
(k 6 21 0x10d42c5587b22e27c828a522629c6489316e374688d51d22e426cbf0bf0f61f46a9352822c42c8b71ae3145c8e930c1a28c8409861c4988a11aa2ac649551195042fd3709b23c324c50d547ccb)
(k 8 25 0x1966188596648c8f85993e23c538678c32ac4d4a0ada286444a692f1aa4944c8ad2463755f0c923a628af8cf18a3446e96e4dc494e90712623444f88114e23c4a8a11625f86b89910d30c8985fa4a2b46e88890b4649586190b2dc5c86e91e2266a82cccf17e838a49d224a2be1c5192622ac859051a241caa9371d21d24654109508926c238d115a1141d0a0a16508689415b42847491d4d4474c532dbd04da162ac3b92308e1926288d0ab186679431134d430c658859ae33d1905987726c6788d12c26a6ba56216358598689963a4568dd246234628f618620e6b8cf1ba1ec8f8de1665086588912a284688b911933c1c8dd0c613655926173156658dd23c3549f0cb13635ca717310e2accd8c51d22b46e92314e5b86584d98627c9192b0d6222598ad2fdb7)))
(br 222
(k 7 21 0x35c558c511d2dc6e8e90439ae2945e8c918a23c829662e426cbf0bf10d26c3d8d510d2cc5c8439d224c629860812dc748ad03a4c45c8239a221c4d8538e215626c8f2da28234438a6a0be4643888f16641c410c92544485c8a22322dca10c9314cb)
(br 213
(k 7 18 0x11f24a33d1d27653c8984d9ae37448c24d732be26d190599564148f10727c2cc6b94e14e2ac6b8dd19e1ec4989f2461984988390e57c8f8a718a3747489f1bc1ec9d8c32dc414374ab1665644fa6e18627c5e8d5276234588b7246314bf)
(k 8 24 0x11126e196838c90c94344c55523e45c555131ba13630c418e915a1ac95a321ae32c6191f1bc136658ab24c32c9b8b31ba4785993e19235ca7065a3a50c958b12b234505065a1a53c748ad1a250c6e92314e5b84d8c31962f45886b2562dc9197e20e2b44791315646426c8c97a45c648931ba354628b714e3a4828b909b2fc35c5c8c51661ec2fcb71aa3a4c308127614e5b8cf136344388aa91919e9884d8b728423c511120e249482966314cb6942225590d14e2dc374449071aa4c48993614e4988c90d23a2f4478c5192599051721365f84d8871264bc5593d17221a598c516e354749862764749290d2265346796d2623442dc71172144449070cf1865988e98a414cb66420e2cc679ae3246a89f16e19e9d9050dd48c5c9311262fc2fc5987b132314498b91aa3a4c31511414748c8ad2c23a426d2509b0f6948619195c42e4511a220a464344a54441c430c9b4c4474c532d93))))
(br 60
(br 162
(k 6 18 0x12311d4dc354aa93723e5f90d0b70a532c4688f1d21d25e8c515a29c33d1717222286a321962cc444bf41c4eca08b11a223c5e8d520e16e6785ca3a8288e8b310749486942324414dd)
(br 222
(k 7 18 0x2dc5285b9661066785b8de26226c7490e1663d85591e1724f8414b914e33c988dd24c9d842cd715691868a2616e246558b92fc50c4e8c51ae3443a4b927a1728293b10f44c6a8b130c2948c8c31d21449b8b90b72046894928219e988599ae1c46485ca0a314cb)
(k 8 23 0xa12cc2f4d719222435ccf1ba44c2acbf0dd48c48c89a622269d85c92609b2fc678f62222228c9311d2324829860cf1868c8b72762acaa9370e2324828c532c1666b8b116e2f46a8b922e4dc2e5052b21569d85c926374465131921132ac5697e2622628985ca323a46490530c35c8991111126c448b320e156859370e2324828c532da5089a322c44646a8e24744bd29129684475412b249416644c9d11e1365f8ab12a4346a8b109b16e234ad1313a44c54119288886942131444ac92518a29c5b84e9862e4d105c96632c61a0acc88c94f2161729485c9d215688894996524ac86b90b4ec33d13064996988558cb2922e4bf2462222643d8b70cb16e9493d17f54c558b91aa3a482986c98828cf1ae0d733c5ba163744651326e20e64826cb32fc27c588a525e48c558a717235c68892932354748c920a6186b91315f42c388c929e314828b732dab)))
(br 162
(k 6 16 0x4444145998613130c6a90717232cbf09b18a468839ae14a30c6b9561965085689596e31517111232898919050ee4d45693b2262fc4689309f21c20c7116e6785b91f324414dd)
(br 222
(k 7 18 0x464324c307d4444653116d2829a898b2a19eac86184d97e374630d12342f4c51112dc26c858c927a4d48394114a3753b0c926e5546e91911a868679d221a3750505fa3219426d252623144c8d525e29433ce912535c444a98d535256462a6a8e8648568de1d43b87111e35c14861882114224810c30e23e8d20c320c5f8dd1a2284b9)
(br 237
(k 8 29 0x13724611a8c8952864acaa93d15a314a090711d53c528d71ba28435c619a21aeb08619722327486b8b9524504919051baac86b8c91ba27c508cf16648c9da6217e2ac6ea2615635c2849896624c5c91306b9662e4bf0345114644c91325e35c6a98623a2fc2fd3115621c8993714a324828c51ae65b5623224630cb715a2fc35cb10e917e318b910b37418d311111625048d0411311a43a4b106f2e444936132628898d722e162858cb26e48cca87d1724746e8e21622e48994226230c889131ba2e4d166421c314d71362946a86797a23a5b88997216e3d855a7632426c9311324a2dc2dd191aa61861a4608e2ac2e4a11023441a4710ab4c49b84194a14a6489898a65b260cf1565985597e29c828d50cf2f46485996e2265c891a761663d8559261ae18a8c913262354c30cf16e20c2b47b13622433d0714a14a648c532da5)
(k 8 22 0x28442cd715626e9186299217a83858a0a37430c6597e1ba3145e8a12e432c618b923e3a53b0619363a46e8931564ec6308d17e4149d8a11ba3884d92b2821bc8c8e90f64949196e17e2ac6ea26065a32618d72b22169b86ba4641c9d88ea0a2e48986589b2b22b45c8d52da35c47907286314bf0c314a648869ba16e324568b91aa50b5608730cb588309f2cc9d913112166679370c335c23437a162166e8a11921864985ba460a520c498a110e204ab0b316e3d82e85114220e408d10691c46b8a5192314cb64c20c5f8cf20a2344442ccb71aa6188106b17e2884d83611a4984d88319430c37896166508c91053743746b88714a204749561862dc7b0b315620c3d89b20e35c9a88914a194648c532da5))))))))))
(br 90
(br 109
(k 1 0 0x0)
(br 36
(br 213
(k 7 21 0x18643471862a62584a690716644c928e91071d28884d96b28e41c9792b2aa4f4a09312b235c929131ba38d43068a0a44c648dd4d42c46b9112da41c4ad412b2314618e90d74ec898dd42c474a08812c249433c1d4cb0cf2cc4989511223c1363897a32432ca51d28886593129e35c899a214a508389728c8e7)
(br 204
(k 8 24 0x19e111434b32764749188d20a39c1368c935226564528810ca3542e93b1322dc628b91d261898892ad6718468c51d22dc718dd20a55833c1c4359550ee61a322844486f14e23c294619361364983e8710744c88c9921368293715623230c8e96e0fa474988a1314cb0cb24a2c48b8bea5e1ae94852b0a5244bd5911d24a3444aa2220e748679aa3750b15f1663747391d2464ac554cb1564d47196d1d2222838888e31863a48e96e1a24c4c504d8b319232c228a51ae3a5112922b433c5991334444868a6222e50a3219e35c2c8a1112144bc9592925c462935162222748dd42d45)
(k 8 29 0xdd19e3143589f14e2dc5790514a0514cf6f4af13221ca78a52cc33d3117219e8e85fa7648c4444d9ae39c2344f88710633c3b89514a4bc4c88889d2ae5c4b08a52da57caa95926233c2c93524639c979410ba598c51ae2e44a4e930c144408b138c234628b71ba3a4829561420cf0e230d5f0d641c1c50f4646a899038abe6486197e5f41c5550de0b21bd730020e20e85287b20e23c958771124d9370892ac1f42bd0d21e38c7492b22e5b41268ca3a2acb713126a1c450943314cb0d719e2224c8810b241ca08a50f62846886896e1bc6a84c8509aa174889251a218644c8c91701e074a199e1363885111208e59892a6a314cb1112c441ce91ba39d0b)))
(k 8 29 0x4d91109b2dc8e89297a45c538d51923142dcdd17227e33c6e9073265f8689d241409d2bc8981f1ae5f41689a8ee0eca989310e15c2c9370c66789b156294434c911e3145c96616e0b64f89306b55c4683b0a1a1a44ca896617e4d90b18a0e24c859a5e14a748599561d25c84c9ae618e71132621aa6484e9862849a89903d93a348b908e93a1bc5384120e2cc528af30a11933d3111123a9a86197e15e42c7d113232a1861a7614a5c86195335c47088b26558274498a51ec4c9371562e4688951421948388926c0a48c8ab15a4d4a094d2c2554a493d2863449588ea4a10c4945129e294749072dc4648e98a2be26c3e8afa0a354cb9432aa42cad90716127630ca195525e42d730a14c42dcab2da1d29a8204c320a554bf1122cc2dcc911925259c74949119584988d1119284aa8e215642c508cf4dc4348e98aa29962262345b91d20e414e3)))
(br 99
(br 115
(k 1 0 0x0)
(br 201
(k 7 24 0x1052dc6e92f2c248caf90d18638c7488ea4a252494710cb4c46b9130b71d24c48698a21a494838e91c647c6596b226888748c320a41c378833362ac5f9252263246e9234ec1429291327a48c6495520a38c6e8e94d421e598c322e2563d84e90657c3785b99616e30c678c917a498bf24635d190598b726c718cb25e4ac6e93750c32c6b9230d746464905256554868c5276276838b9a263750b14f0c54c4db)
(br 171
(k 8 25 0x23e44c91a2243426cb31234a4828af9c620a658db12b2da5646b8dd1d2475350e911e284438d71261864d9131968c8448c317a2c42f89f1a22344e9372824148c8658e223c6a87b24641c4eccf1ba858494ab2e6564649231d238c6e96e24a4643890d2623446d98a15620a618dd22638c4d4cb1313a444d0713520a2e489a3a1863a465a3226a6d8648ab0ab32c919071ae23c978d51ba858494ab2e65b42cd4f2b248c648e91c6374b71192c24c4688db315bd)
(k 8 25 0x71811cb315f38c748dd1ec2ccc517e1863a48290624c8988c8929669588396b1924146e9230f638c5f8b74ec2cc4e8a52262bc6b8a717a2e44192518a3745f8ad1420bd30c4f88f16e56d430b34ac48c8288317e2044689f17a4ed071aa4d8898969663146494117e48c5284c9ae414534dd2ac1662941ec792dc2dc3d88926c4653111914a3785c98a4dc2cc4d8892ac354bf0d544c6b99612f41c295190c644c868892b23246792317a24c474324829612bc2bc7122214cb316215e688a68a54ec2264c9231aa6185590f1021f48c88d13a2f44f85f0de2949188f20e6b8dd42c32c7189a9422f4a191918a2e4db))))
(br 201
(br 115
(k 1 0 0x0)
(br 222
(k 8 30 0x11d17e35c958a122e2626a83cabe4dc44d190d713a2ac5695b17e4ac1565f8d1096294839491ae42c43a262dccf1ba32442c9320a0559ae888712aa194a49592a64dcb88bd2c253c6288397e23c434b72824141e48e92515e5c88691d284649312cc35c558dd23e9183445f85d0b31ec3250b34e17e2b92915635d1103897e5b89294e31421cb909d23e6a8408d5172554859d26186191909d44c98874a6a45c6a88c94223c3e8a717e2b45c88891d20e284a49412dc0ee679ae08f44c82a8629e288948b726e294419a21131f47491923a5c45c8a10d235c988e219e0f29f93720e44c6b83c95613a4494d14e2325683e92a0be5c8888b71724ec4ed051aa3a46891d1425282e4c34c49b131314cb107262444468b72867185b93b0b34d4a18c510f16e61887a3248cdb)
(br 109
(k 4 8 0x829722626195525a2621e44ea7623e91919)
(br 113
(k 4 11 0x4dc929430fa47c6596b22655482907)
(br 101
(k 7 21 0x7909d4748293b0af2ac23cd51194d41e4d10b3284285170af1f4a18a717e2b423cb91512821568891914a3441e4e90de2fc8396e1866b82c240a323542088e9d24944a50d15b5448286791241c2854f1891891e4838b718631e9d9054441e4d10c314a9893610223a5088f1a2172618a70de1024a88907d2b49a88e87926417c3c93720a52456ada132274690af1325c44a86932427464a6213a6b8e21894744c925172434c5)
(k 8 25 0xd72262225f99e2e49b11e27c5386b0879365b82749b15e2f4438b121629c62851172294989411d255867926324434dd074a3a44c9490d1a229c6b8b926232449a3241411135c89a1e4b457888906504b09530792f46285697e53c4788c96e4dc2dd0503ca0a57c5596115e20c9292f2e424a678d715a508c91114c4b30af0f2294aa93119245c8293b27a4bc8c8dd16e41c6a91f48c2fc53d610f254c4f93b2aa4f4a89412b213a9885b94e16e6285d1192469289295613a434d704c9ae948578b720a43c4a87915b2cc5586f17e5547b1192e44d48f89b16e42cd50793a4c3))))))
(br 171
(br 115
(k 1 0 0x0)
(br 204
(k 8 26 0x29e4ec648c520a618891ba33c9590721a4dc6b91306b24620c588a128633cb32be2be7186193b2262cc6795f2563d829e4a4ad883464a196b29a5649d85997308130c91a5a166af898a82355111194149b92b1ba2762f46ea262849b1130b7434449491724c4649231424bc8b88d18a5047193520a15a6e8e92ac3a48c84e9354746294f04d98635513282344465051ae41ccb0d70a116e678c52824646487b10624ca788c98644c6a8b699625216eb09412b24eca51116544ed0512521a504959a11123551d1373a42dcdd42c53c8890d20a23cdb)
(br 210
(k 8 26 0xaf0c52ac5295528253c8c87b2763550b0cf3a48b8b91922fc6e867a0e1ba4983c84d89912d2ad112aa504918a526e19e838869922e4b305f97a294598d144c82827511276156859131d21a235d29119324274d50e92e446553119414c31711d22e43c94d1122cca48b0a9e23aa09911ae41c4651312f3441c4748ab15a5349d9251aa5b48e95f4c44344353b29e4c45c8ad1052942bd131312248393623a50492907314cb0cb1253149a8b738c4b49b99d24623cdb)
(br 222
(k 8 24 0x1560a11566b8d518a8591717224c648bf1ba1ae8384e8c5262344528569ae554a08a9a464dc4450710d3245c9661421aaaf87120e4646289914a2cc6890b44c2ad050b715648cac94127a47c6b89923a314988711d22264945b8e94a4474d52a613a5c86299216e829860e909b4a48126e414c881d29223aa089a90b3444ed6d14f50c345311193242849485f9a2504b70af1444c4c511d14f524988bf1d244c7132c3149a94338c414a78a126e23cdb)
(k 8 31 0xb32ad2d11e5346a95323a47c57a2238c508db25e4a48b97d131504aa826d11252504ac8e322e234748db20a4ed5f11f23a4946ba6a166838a1a262266e8c911f26e4749290748c2228693b18636c748e31ba48cb70b0a62494868db314584b692f1d2284538c520a2e45688f2a6434839371ae17a8992b0c317a33c328a52825cc508b92564d4419372cc56d2314f21a1928b8e924a5846b90722665a3219614f32d192b227ca095520e44c9d85e8cb1564bca994f26e6b86b9351621ecaa8d532a9188c9d23750b)))))
(br 210
(k 8 24 0x9b17e284cf18a2e44f8a70b135c26a6a9111623145e862a164bca08e92ac648434ab37447488a46156828465111324dc4452311941c42c8f10d23a5088ea0a20a5c8529925985b8a18918f62dd1111154c9784e98a1369493b09935c5c8859d21323a46495521a4145c8bf15e5585f87b16e42c749aa618e708326e5cc27444ca51721a48391911e2b44c92b282344509361364f45c8d12321750511d3249a88291120e494749191862fcb704d91910e2cccf29e47c9793535c2845f90717254caf8890c34c42644088912a648b991e1029b8e22823a48c92520e6299617a32c4c49298a294a193516e71847d4f27630caf96b23239cdb)
(br 204
(br 109
(k 5 12 0x2e4b30de2245e844a9e5649d8a0a622626a9230c315e4dca291917239d25)
(br 133
(k 7 22 0x1c441c928c788cabe45c97a8a14c68852a9e14a2d996166ac8b117a28a2aca792b20e5645996e22e6288c9d209913a658a526e4ac468bd1625046292347424a4446887917a6785591e24c2ac830de53c62a2604ea3a21c4c9962ac4450d18a192584628e217a2ad1329a354918e930c4342751929a44c9b92314225a61467a4a30a838628b123c4942951911e2c5430d114a53c448c318aac9ae16e6e8e7)
(br 101
(k 7 20 0x821945f4811a249430d1323a35c9b9530de15e5f8b915a13a2ac104d52321265f84e92a0be2d88911d2e463c828d509d2fc5c9022325685794120e464c787d0792b4688b910530c7710f20a41d2b26c464a10a228a2fc6491907930c275311ae21a59869131474354b91c44ece08a520e53c718e915322e8c88698613a8e8bf088a32232a791727638d7311915e2645c91d21e9296e2265a4868b326241cc5)
(k 8 27 0x2269595b0838ad2c28c8b715f2e45ad2f0b753c43888a264d4b31ae1352cc5b84e97e4bc438790d63246a9171ba2847118a2349d817a5f89914a8884651d15e2049693b2dc474b9256554a082dc794142fd6109935c9b85ea5220c4d4d511a3745093628a3146b8b126a4c4a895f1451ed231ce1192dc4442dc4c93a0e2b083b2a639c5ad2f0ae2e4b310d172a68598ba16e528cf26235426ce91250b115e16e599612a647c86a221ce979551aa3a47b12f1351ec6a8b916e3a53b30c41c9892923a444929131ba414e30c30811051e43a85d14c1f9170cf18a23c2389d26433c5e8dd1723146311123444c9a9aa1c637486a5e0b94346e96e3a4ab))))
(br 213
(br 115
(k 1 0 0x0)
(br 140
(k 7 21 0x27c2cc4743d86f15a2951125e3a4cf14229c628c905e9711424bc408a54746886f2be5b82fcb7106314978a11a2a78a18e92c248c628c94c44445e9ae20a5c83d84f883192294b31ae2527485849d18a5b83c972618618b9226186584a50b72cc274bf0932b42bcc914f3166883c94e0ded78b89730a52b4b095f282be9251311175cd3d26e31426c678a528433cd70b71262048990b1ae3245332c2e4db)
(k 8 29 0x186b688f20e48c6d8e31d21a2434514aa9312fe47c9e961292534cb11135c9588f1d22226d8a6a6e1968388fa821a23a48d2264d84d9420e3444be96b22e51cac8d72aa2849b861a4a2228994150c38cdd1920bd36c618cf1ae44c688dd1d24a48e9254d44345f8a128245c3793b0f6324678a520e48c444a092322e4d4958db13624a948e9514444928a12b248c71a3a21a6e96e23a494748d12c241c8698a21a166495110f650c9d9070b73445e886a0a4ac414a50cb44c13aac9352844351d125314285411ba3a50b)))
(br 109
(k 6 17 0x4d811c8929a564a08e711a3545b95e15e3d9230ab4c4598c5105131354409251ce5c8538e318a4c45c91911a39cc3)
(br 133
(k 8 23 0x20e2dc9783ca2243c5890511e53cb31924ec628a50af1662ac2cca19110be23c5286318a4c8d135c274dd0af1ae5fc4394f2761048e8a50af26c298dd11e3148315f26e16e879d21a2498d5094892a22559412921567488ba32344544d51412325083787d20e53c498ab0f2294c917320a524a190724a46441d4f11943cb7141314cb0811a22acac9512262c427446838a1e2ac64a2223243cb729a2c213a1e51129a2dd250c548c264bd0a5354a08679d2618e7)
(br 101
(k 8 29 0x2bc3c8a71432e65dcad8af10e0ba4195330c5f8b911e0ba828619921a2106578679421bc284ad0c32fc4784c5cf3544d4c9172388ab0c30c3444a1856a6a2849b888a32434295050a55344490704e94a1f4444991113542bc5b12b4141e4d109d2fc2bc711426793654424a4651d0f234443c838d136e49474a76276474a50a12fc2bcad07920a2ccb909d232354a68d121e324598a50de2e4c30c9232294a693b26a204978d52522e49e8e31d24acd497929223ad088cac2192b89072aa1561e4a48b941410cd10e920ea0a8a5b8c8864a624344c95128241cc5)
(k 8 25 0x444528679052bc414b915b12c23d2f2cc256678d544c4386a8274af95e284db89317e6788f13e21c5b8a51ec4bcd7067a269d8106578ad33c5289f13223c2ccb10bf2dc2fc5ca0a2222f5611054dc2266790520e4c44f89514e2e46293b15a2350d11317a9484c9ae3745085f91125641c8694120a6a93609d464af9351624148e92f1252dc3da4639c5acad8bd0ca4346b823426cb90de21c62a324f45888129a166868a52dc44c4d9252646a83c9d21020832cc9791f1ce314494af2745f85796e13a1dc418ae226948d51d23d82225f8f629c5b9a71724bc6b9511d29d98616e1e49d94314326a3595138c1aa5349b11e2da26c30cb31c6888e925e0b34347496e2823a4c50e922e5048e9052e22c488a6a544ab))))))))))))
(br 201
(br 87
(k 8 29 0xd742c8990506f30c24cbf0c348c6e85f91a1ae5581751d3142cc6e9d21062fc9193716644c5f11319630c558659d227642c2c87254c330658d515626497a3a5085e826d230c6678c317e15642cd5494132a98cb1664642cc93434464679132462cd430cb2324744650d10d2cc5f8bea261965c89da0a3742ac6ea461962aca98b325e9b8aa8cf2ee47c8b92f12654c8e8c32822e4ac93111a5349b9052463246ea5224650ca98a509f2cc42cbd13744c5f8c535d510cb1863a4b7088aa232ce3157159186919b61963244986196620c8c84da522e42255311944c474588b719254c9794221a4646489f10e54c9788d1629b86aa4637426c598931a22c4bf0a111a374648bf2464bca98b718624c858f638c6d8918cb2563a4618e324a1064d956968e7)
(br 60
(br 192
(k 7 22 0x11724a216878d510619265826d0d1ae948b710d314988c312538c4d4a18e72568f8859d22da21e30c74a7650c828c916e38d110c318a4bc4dd251ce2fc9491116e354748e3474294558ad16e374418e348c33c618d51722b44dd4318a2f46e8e744c30c4a51d21a23c4187b0c332c254e90bd18e434648b1262888e20c7344628b721a38c8d0618e92945e8931132b424d3111e4345c89196e39d1910d186284739052322e4db)
(br 222
(k 8 24 0x15b19623295905276232a08899423145f8c916e3744d4cd8ab48c264a09351d2464949232564bc688a50fa45c618dd0a144d0b03d9863248292316e37456c9597e2ac2ace90b913b32c89a1a13617a629ae9f82e4c320a2ac648b11661d22b4468b91623552b061a266b84d8b32fc464930e92dc31455a46166a98888ab08e96e508811ba21a6894112f2c46aa16968929111ae294414b31722264dd190d550498a861ae226b58c338c4ec6793118653cdb1ce12b5b438865a6a2cc54cc516e1ae9182cc9917a23c658d51d22dc6ea161ce4ad1911d1361668593b11154d5b0a514e284598e72628988591921a494898e710b48c8b8a750c30c5c9b638d0f)
(k 8 21 0x2cc5f92b09348c4acab12350433ca12da4ec648b70ab226868dd0b9996828598e919b35c619131ba1ae3752342c126858a717a2dc9a9311ba2fc59a862b632cb59c617e4649891125e504949531862ac9d8619924144747489ba2630d0b0d73741aa618ab16e918658ab38d3f0e30d74ec6e8c324a3a48c94f18a2325086bb521aa898898dd0d2408618e21ae30cd10b72322f4928c32e4444718c52329884c81a9aa4449894d1d22ac71a3a968988b92766d8e7)))
(br 109
(k 2 2 0x26431c9b)
(br 99
(k 7 20 0x46432c61a0a4c433c6a94217a6288c97250c648dd17e1ba2ad230d5186898599232dc7382f94f10e1966b8b90a74ec5888d0a126c2f46a8cf1c43a51110b196688c313b19626c61a261962ac9d89b28e50c32c4da265ac4995318613232c888dd1aa85b7a1962ac9d89b28e50c32c4da265ac4995318609935c659111ba3550b6042cc6e96e2162166b8dd20e24d2343c32ce3)
(k 8 26 0x1964ecac93118628455865a6e44c648dd0b32265f8618ab48c4ec30c68a0a50c9588c94219e898dd1132fc30cc90c315691aa20c6216558959364dc2acd72e614a4dc648b91868c8264631bc15631866136418538b918621c4d8e20ea32c538d731421a598529962268b9470ab5ac32d5f27627c44ccf09b2164986baa6276464898e92a624cc30d718662b7a23421c3a87d1121ac3d8648ee2ac378a713710644cd70c327ca9821d0b33c32c6188924a2b4438dd4d432c618cf1c41d4658a71ae6288d60424c42ccb50c30c558d11aa375230c317a2245388f16227cbf0c32323749796e5a8898c31ae718e7)))))
(br 60
(k 1 0 0x0)
(br 51
(k 1 0 0x0)
(br 171
(k 1 0 0x0)
(br 45
(br 213
(br 150
(k 1 0 0x0)
(br 162
(k 8 31 0x26221a09d8e235447a3e44d1120e45c9888d142374498ad9c622e2cc4988e39d431434ac5585794d16644c9593126e658658b6a264dc958dd1424d92910d4741a2828e92fa48c718a123a9a8469b610d4ac718db1d2107555251ba39c38c55a465b85656b2c2504838d11ce36c7498a20e2221868b9252d62f49b9071cea18408750e930c448cb12a29c4791718b24c0e4a52c24f473a26286508599130ee41c4f8ad906918db4642228c907156474448993426449582325a996504810e95c4465612be2329b8274cf136254a68890be9285129219e5885b955434504c518e22650c588d528433c3d91a25664865943186354a6a0a39c918869ba24d0b)
(k 8 31 0x1aa4448b94f07d50c858b7172294af8444bf29e619591ae50444d3b10b4146482dd0521644c9b8d714a3252b11320a6e86a91116e918a185b95671865868a322dcac94928224a748c52be2328b89325642c4651d172136276618b11aa8689791d26255824a5219664832cb741c2228992b23a504838c92cc35c95a0a2266e8658cf20a42c4da6e119444af90b18a3746a8b748c73c628b738c4448b9132563746a8c92be16e8593711e23242c64996196538688cb33c30c5ba4622641ce33044448b92923a4ac718b7276314bf2d46d8e7)))
(br 195
(br 36
(k 8 24 0x22611e22641a8648c438a72561bc1ba4188f17a33c3783a4c327c5684f94e19620d5f0b322432ca11c40f6304678a530c5389908e48c958a111221d3b12b24c2bcdb14338c204ab0cf24650c6190d1251aa2cc658e9286594868c344c9b11d226444748c114233c3a4c307d36c30d050db4348d0a392333ca185992312629cbd13e2862229190d22e43c978b91d261891a0a4ac648e71b68c84088d10e30c608ab0ab4ec5347b19e3742cd0711d38c6d88e95927637449a465b8838e921a4f4929612621967192b1ce324508d11b66284d8c70be20c6b92f1ba26e29ea19131926593b0ad9d2374ab0749364f8e70d71963a4978c530c3a5530b724d0b)
(k 8 28 0x26a1726d8cb1ae38c558c30b91862cc6592b11e38c6d9061d2438748cb0b521a414878a150c718ab1ec1943e8d21bc30c608c917e17c838dd1121ec91848c61ab63044f94f17223ca98e925e41c8790d2be324b325616a2fc3788929a41c878c120a33c6499638c2bcdb1c433c4752328630c5650d16d26a5846590d1d211e94943186899360db16a1f4609c627c678679ae4d44d8889861866883d8c113630c5a9d24684dc31d2321a4bca98cb33c8b9430598e944c6b88717243c5397a27c13aa18a71a22cc9191f18e4349790f1d22e4c31232ee53d05256324738db46430c6587b15624cbb8cf1ba196838db11738c4448c9661452cc71a465b8928e92622cc186468891661d45ca32132868c91ce156544e31b66286598316e43c6792f14f10532cad90f276a18931ba18a35c6ea4639c35c658e925e314c30e954d0b))
(br 36
(br 133
(k 6 27 0x4b4748831aa50c8288d21e434648bd1624ec4f8d1060a7e4ec878d130c21e8c8d12dc33c648b116e4fca12a648c474c70af182344c502999683830c284a52c2504cb0f648c2f907113304d70b724c6e8e7)
(k 8 28 0x20443c718e726e63c919732ee66c6395f27641c830e723c09a408f61826d8690de13a2bc4084ea7e1924788e93e186918659232262e48306f1622052b04a89d192375b715a22450a7638c6d8e2102558498e913e2ac9f8c30ad35c2b46d9c64685795f3165ac499831861a29186584e99e4dc6e9231822cc4690d09d30c444c72528988888897e3a4828d711132d4326c2cc44c5f9352524bccf21a43c8e98b22e29c33c9317235c828a184e93f44caf99b246618c91ce24630cc713f286474828c91ce3a4638c116ae4830474b6e958618f613a2bc5988914e23c4392b1424146499636d1911114532c8e8c311a1863787510f21ca987b1264ec6087495623a718db1450e24ec6e89348cb708c91d0bd4946094527a4342d4990c1105b72c243c988e71a22846d87391d1c636c74a6a324c5))
(br 219
(br 113
(k 5 14 0xad92f24a62c658b723e246629430d601a82891a0e2224942d5512869d8db)
(br 133
(k 6 22 0x11e18ea18678c135c508b725e2ac6a84d4a519e4aca690f26e186948a7aa24bca49770de2866399654c464879d221a494878b71ec32c6b9233064bc9d9432a61ed070b724c6e8e7)
(k 8 25 0x15ead96b2ce57c3d9771ae27e4d8ad98e304a395318662c36d1f25e60c4c48790d2aa2cc5c8d729e3748290725a39c4fcdb0e74dc9786a8578bf30c4792d0d543c4d94d18228a828c529e264274b71b64dccb50c36c931171ba35c8290d3064bc31893186558618b91a23a467863a0e374738319ae20e5b8931569d845ce912617c3e8d123e464a190714336c2ac839362fc878e7052ae6474cb1ae286464628b716218e64886a4a47c878db1ce59a5616620a8c95f21e45ca18c30c70b350ca98ab1322b4afa2239c6d84d9072763744996e1b66aa461232aa2944388f1322b45591d2be8884d88e1112fc509371725249484724643cd518a2f40bf274c323a45c9689919e13641c55a4626a8785e98a9286191a1064a4929d211a26c26cd511e50c62a1a37426c598af1422b43a4a50815842e641aa629c498c11355c433d370934a45c88f04d97e2cc948ad14e45cc583592643cbd1251d295a3239d13)))
(br 210
(k 1 0 0x0)
(br 204
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 222
(k 8 23 0x30c6b82d51126e474c595b2464149493654c20e9f92523a4a52b11725626c9484ea4a48c6312f22648c7494919e3745088d1924148e9291c44fc4e8dd14e39c5fa7638c4a422449a62564a092311a38c7492b1369a8db13f1861ec5989fa4632c4fcdb1c650cb713f23a41c648e717a264688e92b236cc509fab62dc8392f0f6434649291ce4148b9cb1266ec91889a5619e2d45c90d2524ac479051922dccb1b68c84e84fd1920a4345b99624c2d4e920e374928e71ae8592d)
(k 8 30 0x22656c5596b16647c9b92b2524bc5b90b11a5049d86599225652868a463a4234d703e97e324528d741c5c8dd11921648d0510726e1361f51921621c3788d16e50444ca09562325293b093324284d70d748c5c8dd11921648d050344d4a19c639c1364649daaa1d232cc311a28644cd718a2dc67865a2e4acac9412520bd16e45d192768e895a0a19e30c748d142c166959923744143548391932c44ccf4dc2aa618cf1622dc9493b2562e48297e1864ac5b91721644c6ea4623e4148990738c7396a36d3f)))))))))
(k 1 0 0x0))))))))
(br 78
(br 153
(br 99
(k 7 19 0x5b8dd0d14949886ea5e17a8988320e39c8288e8a116e2c45650517e39cb310b1312cc6e8711a2a68598bf20a21c4193b15644c648a544407b50c378c929e5ac5589b444898b717235cc310b354444468a09562e4509311ae2625285b973464355130ab20c41cbf1a2658918c32623145c8e736c444828db226718a190726e464628ab1722dce9)
(br 87
(k 8 30 0x4c82cc618418e26892313626486a221bc538d711a3145b8a120a2ac648b91ba132166889310de2344451323e584508b918a3245ba0e27656c318c50a62344d905162374958c915641cbf0bd16e478838c3354738a08ce8a10a22e63888bac22b5190fa14133d2910d2ac414d514949416e9291914a45c5591344426c465410b2585370b50fa294d10ab2fc16458c8ca2217c9296109b1c4628a50c947c569494c4cb1071ba444e304d9961ec988469862e45b9372462cc739b62322225587d0ca2d4629590de2c45e8b914241c4a45099e374e9)
(br 51
(k 8 34 0x35c9a8ab262474b091f0de1ac9d8ad0f645c8286b9623745389b1072f45b8e90ab1ae6288592320e33c871aa324414b91072222c49b88714e26c6a8c51728988393e1350bd26c829665f819e5985fa6a1ac468a517a8888e82d27c9e9310b258458888a5e26c37887038a1a5b85b94e1a2ac9411192e49d8ab26e0e26a8c51ae618e70e925249450d311a24f4a48bf26a14a474508c4a82216a2867a2631454cb30d21866b8c7a6214a9b88e97e2b45ca32262474c90c91022846891f2c25549b8b34348386193b4141c4858d121e3549d93111a2dc869072c21dc558e90d121e4d892a3e14a478ad0b71561363297e2328288ca268899623a4446b9131ba7184d89297230cdb)
(br 27
(br 115
(k 1 0 0x0)
(br 210
(k 8 23 0x9b22635c8c92f22e1ba858598fa3146486794a1ba5b8e920a09b2fc8992f1923146ba3a14a438414b32e416b2fd111412646892f1ae354c30889361143488898635c5c853a622c2444a51112165989a90b54c42c26d112263b8b694f344cb0ab23a2dc9a8a538c2342049b36c46426c9597e2dc628dd0b71ec8286b9063245c8678869562fc3e8b920a284b31052322225b92f1ae2ac9b8d530c4dc5f9730bf30c294c915620e978d10b31566799623a4c4529c617220a619b6158838d116e314588e911a4344188897e2844391717222e355131922266e90508ea2242c6b91320a47c4c9371aa61838941142344a791320e276828509666585b93518a294e30c336d57)
(br 204
(k 8 28 0x33c8388397e144a08a10d22b42f4d71ba17e5885f9a21a2918c50dd0e926c7b0e954c435170dd16e4f84d90e1262947d0b120c648b90bf1ae2645b8889564145289597220c509661432fc9d8950ca26c3d93d15621c538b7071314528891190ba29c52931344978b91ae354c305f11120e5b9671ae29c3249523e19e9b88f1a20cf30c509661564188c90e19e222559411922e47711125245c838771725f88891941423c8f8bf54ccb0c9246374829c60f62343e86f12326cdb)
(br 207
(br 171
(k 6 16 0x8684c46b8f28c89897e2848b8b909344c648dd20a2762e48995910635c559371aa6189891d2763a4a792523e2fc9b9132aa41c4ed0532c30c6e8a538c30cdb)
(k 8 23 0x21622692850966414418c91aa2ac42d2f1d217a20a598ab19221c74a2217e344a692f26e564928d51ae618898c31362e44447114a4c4354a10a13246882389b20c3a4618b7234504c532c3749190538c26cdb0d717a29a5b90711a45c6a8a11ba324828831564bc2dc949d21132cc44cbf23a5042ace911a414438c94441432fd112820ec8b90b1564bc6b87b2264dcac8d530c5c494961107222a08949a21dc628c910d28459888a620b726c2895312a0a24387b16645c3248f1068c99610550c9a9c623e26cdb73c1d24d8a514e27c5685296624c32ca11051665c89291f1bc2e5230c5324418659560bd1622accf44c49426d1119220c8294d23a48c5997e2267184d9b62b250c978b91a20f66589922613221ccf26e4944186f1aa1aa196889592fc20c8691324c4f8ab30c38c658b31862ac508bf2466b8568e937449))
(br 222
(br 171
(k 6 21 0x19e2dca088ca2241c6a93b0d748c4183449b2fc509171721aa898c91ba4142fc8985f96e2e4829371aa6188e8d52164dc528c911f5044a90713b4144d4b332c314b58a538c30cdb)
(k 8 35 0x24a4c44951920e5044951d0b74144748986920a324a08a54442ac8325e13e2fc868a70de21c434b718a4bc5c8d730c41c9a91f3542dc559d21aa14a8888ca823a4568ab0711f4584b922635c4348c94213b33cd118a23250d3132c414839352867185c81f9866d89b9552be1928b8db2164aca08d714241c3e85f9722944448590748c4341ecdb2524ac9b8cf20e57c7190b10d47452a0a26a4444a55518a2e48b90b44c30c2dccb10e1f4838a518a2e46b93110b14a688a115a8c8509d22863a4dd0ac3a48c8810c61dc448952924f49b92b2624948990d20e2b4474bd162344628659721728289f0790b14148990b2cc35432cab20c2e52319209b162678c52a61ac6490513e48c558b71661a45c97e14a718db0ab10b26432c5f0ae1c42acbf07b1322fc3907b48c26448c7b10242cac8871c65b82ad0b27c38c6f08f97e6a986282126988d1162284d70e937449))
(k 7 24 0x19626c2fd111a22b4929372163a457c32cc910e17e61a1a2166b85f8e3222838a291125253c8586197e564959232764dc7191d14a41d0511d44c32c5e9230bf1965b8c511e4bc45c5ca6241c5387d13153c2cc30ccb42c32c59a3a16e408ad1d219633d250a70a533cd10c307d2cc8e8cb0c32e453a2623a30cd708d19250a3221a414dd))))))
(br 36
(k 8 32 0x15c4f86f1aa1dc5392f0a71f426c8f0b521c3d8631114d4284d11112945c88790d35c6e8e72460c6234db0d538c2cc508dd1ce29c7188d1ae1bc3a8b90ee21c390b319638d0708d1862e84d8b92b436c9911721e7485985998633c3d9070e929464888a4623a718719ba5b8b0971262324508d13141962cc5f99e584978e918a2b45384096e27c6485b89b24a1944a85d21a17e658418f619e4392f14e50432cd118a618658e94ac28e829721a26b888a4617e324a11ce8c8504cb24a344838a50874446a87b13e156498e90838ab32c9189f2922b4b71ba39d0b)
(br 21
(k 7 37 0x107162434139372821dc33d3108212c2f8511124749784d9662e46287b16e4141ec7494a16e4389f0cf35c8b8dd09342c6486290b1d227c438d72ac2cca705f99e1ac6486796e0d4289071052323245383596e528b30cf35c5c99620a2ac6b9171aa918a09170a199b464b5a2229c4c93b2aa3246290b0cb2ac5047b0bf3443452311d35405d2fd1129a4ecaca0a2223452f1722826b98614a2b63e8d71864ec359c61866d8e7)
(br 231
(br 207
(k 7 21 0x26c888dd246222858ab0f6414648b928624a264c31071866a8589d20ee0fc35c8f25614c418870f62b48b8e91928c8598c3314314232678a730c6490726229430cc28a11d24688991d3545c88e9ae0be15d0b10b19e2fc5991e65882843a46374e30c336c7386189b07d23c8b8810cb1ec2ccb92765647485ca0e10732c5c94a3742cd2311d10f32d0b11d38c524ab08136c4f8618dd24cb7)
(br 162
(k 7 35 0xf654c959472762c4af95526e23e828a714245c8689925e3245586894a48c7188d10e19e568b92163742b4c50bd35c19e598bf1c6838db1ce0bf464679051b63548e85f1052824651125e1aa8386151917e929962524448b90b1b62ac2889f11924c2ccb92762044ac7b24641c7185993d2946e96e15632ce9)
(br 222
(k 7 28 0x444619130cf1ec9194322e29c5c861a5e226568a120a3245590b1ba17a6b8e31ce1ce6d88d05fa8636cd50ad13536cc50679662fc71a0e2223546d8951a244c4090714a1f43b8cf07726c17c8315a2e44c45c91e18a598bf1310c333c6d8e22620768e87d35ccb1851aa534498ad17e1f45988e9725b45355914a41c6e88e9c65b8988b71ba4bce9)
(br 189
(k 7 29 0x23cbf19e1ec9e8ab0a62845388714a2b49791f192354628d71d2166838b91ba15630c3da461868289888f23a44c5f88711128e4bccf14f62442cd712f41c23cb932c47ca19c639c39cdb09b16627c5583e97224c3d96d10e30c839611074ecb7)
(br 204
(k 7 22 0x26d2522248c558a9abe13e8e90711162438d4110d4f48284da521969583891111a9a8989b619630cb912525e19e888e914e2b426c8b98641c918b913156c5094f19241473a321ae15a9aa762b21965291d1423a46e8e742c26c558719864ec838a09725544aca50b958448d192dc474495311423443894915a3a4c5)
(k 8 28 0x8b97e2226793708d474c497d28220e6b8c92aa374829230714d45dc6e8c3246318e70e720a57cb31c62626d818c92a865c8238554cb30c358889364149192b15a3a473a3211a35c6d8e30f69d8678444ab32c619412b23246e8e917a39d0b10d1725646e88e95641c5088ea325849d96e292284649411a24c4568e931446457ca0a3a2b46b95526e3a435d070cf2cc828dd0c4a1632cb98a716695861a760d54dcb991d1ba162aaa2620e2cc55a4638c6d8388a19aa23c204b71ba5849d8c515a35c8397e2764746d9131ba584838ad1d25c8e76ac4444454322e2949790523a21c32c6a8c32aa4693b172374738d714336c30c6b8db136c486b8db1ce6248f0710b332c6490529e54c978391ce48d190cb41c4c4e30ab3a42fc658d71ce2649d8b92b42ac678499ae2b4748631ba39d0b1412623446d8ad1ce3747498a20e3a4b593b09a4349a93d252554a78dd11129423a2ea32172b08b12dda5))))))
(br 207
(k 6 16 0x21a2cc444bf15647482889a4a29c2fc6898620e6a8558770c3294284a711e2cc5f85f8e21865c9961423246e90538c7385c9b617e30c444cb1422c4a095920e38c528dd0e32ac6d96e1721bc5b8ab26e374e9)
(br 162
(k 8 32 0x17e2e4529192762f46290b1d235c2cc828bf16e4ec50a0e324475171c636c0fc3889916e324379230f64bcc31431d26e88b95f26e2346ea260b71a24c4498b12fc509231564dc2fd0713216e4795511d22248cd525e1372ad410ab0f64bc6b88f20e4646f0bd18a2acaa8d51624745091a17e32c529921962fc195712822c4a493d1724ec4392320e38c52a0a3a442c749badb82dc5e8a52821ec4386f12620c64a22554858ad25e2225592526e48c748d71c617e838b90658bf444a08a727a38d0505f97a2c4858d51062acaaa2620a3a4dd11d246464a08c9172508db6ac18a648ab136294588d115a3a44650d1ae18a14e6190618a3e88ca0e1c632c5293b14e8288c97211935ca1119162898898b318632c9e8811ae224838a12fc42c749bacc8e7)
(br 237
(br 189
(k 7 20 0x11a558b119237432cd124a23c23cb30892f423c65a321c68388c97e3a45685988898632c718d10c329c6d87497a1ae568e220e414b91110a13543b8631662b4918e90dd23c9b071262344a08992922b47498a23a41c9487b19e23a718c91562941f4408b9374b7)
(k 8 29 0x8c8c311a2f4648dd0de11a4f84f8b32fc2326187219623246a6a1864986585897e414538771ae2cc9b8a11ba48c9b12519e3d8598c31aa21c4c8dd1d231861a761962347495638c7385c9b61a232c568e920a324838bd1ba39d0b0db1964d4738ab1322b47498a3421743d90729e31417e618a2172a68c91c61c66e88e9560ba2ac7194a5b888859a1a344568db1d238c838919ae2e4444aa97e26e4751309b0cb30c5b84194a19437853992192508b94644745c907222564718a541442c749ba39dab1111962e4aa8bd11e2b49592f22635464917142414838dd1ce48c7186e9d21d294888a1a21a2c46e95528241c568b91425b8739b621a4746d8d11ce3747498a1861865989296e41c6b8ad1ce3a44ac6793120e2cccb1428c8688cf1ae314838a127644c6e8e742d99))
(k 8 27 0x8685ba3224c4f86f1564144c53b0859ae4ec8b8d548c32cc91311665f8db0cb2224145c86f10635c558c91c616e9286597e282254d530c3a4dd10d1c62cc8390b222465131ce1c65048c9050d223c2f8a51311f4aa883ac220a388679062629b8b911d2fc6b86a8d71c63a4b111944c688749ba0e925e8e8d71922e4a11b624a4446b8db26e41c6aa4639dab0d517a2e49e9252524d48294317e5f4aa92319239c1c4dd125284474888e350432ca08e917e374718a12dc48c868e72526885051d21a39cc50c322230a6594f14241c989131ae39d1911d1ae2b46292320e4ec898dd1ce8585c8c336d99)))))))))))
(br 135
(br 177
(br 201
(k 8 26 0x598cb0632ac39c9b2e24c49789a94d6cc39c471622dc32c74a7616e4bc930cb57c88855aa62269186a8d730c32c1ecc350c4948e93b13e30c6ea161866d8e306b1561964d9710d550435d890cb11c4ac7b1622345b9110630fa20d3b0cb24c16e6589357c4655311348c4346b98619630c73a861ae24a319231863750b0c336c7180e1ae4349194d0d5494b0853ccb4448c86190d24a45c9791931624cad9232562ac628ad11e26d310e72cc30c4d8b736c42c345111323549e90516e2ac499231ae5288e8e744c31c2d4b32622dc679d237450c898cb0de34491a0e38caf)
(br 36
(k 8 29 0x50ccf0b73a448cb31ae41486855a221aa41867a7616e4446a98639c0c6b689aa7e186a19671664642dd2b29e13689861972192508509ae314cb0cb1ae2dc648c317a314588e91ba858828b71ba2346489597e2ac438558de20e6b89914e1ae26c528b7172658e70bf222314988cb1aa618b638c30c4d9b625633c4348c8e931e414ad9252e64ac8e94f1312cc5c8949ae6589d89d90d4c4a698608d23a6589b22426c5b92b41c4ac930b3256a98dd09b15691850d2521a46473a2616e39c658c31d24750b1c62be0fc5b87b36c11a389250d22f4208d1314af04c87121a234c32262b46a8389962522e4e909b41444c748cb46448c494cb1a230c6ea1638c26cdb03e99630c6d8ab1d21bc8b8dd2dc36cb092515a3a44c8d1314c7)
(br 99
(k 8 22 0xa18b710532c958c513644430d23113286598a0ada1ae4ad0b13b0cb4c430d292b6564a484da1a3144448d10d47441d530e716632d1312542c5249191110532c868c5111474a988ea2642c3545097d1a22f5257257b17b16632d190af1366d8e30ab3a4444658e915626c6b8e708d414628314cb4743a5531112629a8618b718a2ad2316121a4a48c8e744c4148891d24a3750b0c31726d8e367c58492911111344b68b11424c43888d0c347430d0d0cb3148c8869191ce32d131252223545690523a2646ea1615e26cdb1c615674b321a24444452315645c9295b1ba1567490d09b46450459a561863a55313521a4a48c8e744c24c6591125e3544c8dd186858e30b936d87)
(br 87
(k 8 28 0x15a32ca18712222dc839131ba3a4444b30e72224d8538a123426d0d12b18639c6b9072268c8958528c932c598ab4c44d459d4327642ca989f22e4ac3a5291861362ce9a88d13b63c8b92b4c41c48992b1ce5986193120e8c8348b118645c408991a2528dd0c32162ad2361c4149290d2322342988313642c7487495624c8b8bf22635c7388b9111d2678558de25239cd104d46332c6a82d0e2464378b12ee2dca9899216618dd09b16630c55a46bd886883a222e4898811d21d2598aa8e220e8c894b0a2242247494a08330c739a20a53a48d1ba24a5085893513550c469172ce4ac8ca62cc85e8c911a628e309b0f62dcdb)
(br 27
(k 8 23 0x4148892520e2ce444cb16624a41c6a91148c35d0b0b33a444d2b0c543432c6891126220d191192222b47490d1ce4d9171c61726d84d8cb0cb4448b8e70b33a44d51d11148c504918991861bc8b9251ba5b889a1a25644c73a3227639c6b8bd1623a46ea161d2344389311ba628619b638d9f0c30cf42c1c92b17e2cc828858e919631859a3a24a8985f8fa2165588717215614a6890517a1bc538c326c4148e911234738e30b936c48c958db18621c948a523242ca68599d233c6e96e196246475072622b4928e91ba344c56642fc6b89305ba7659ccb1ce2ac6e8b30931669588892b1d24685babe256a98599351569186a8e91664348c8e744c4647388713e30c588e91ba858e30c336d87)
(k 8 27 0x928599d235c8691117e23a4ac42cd717244ccb0bf1928c8858b7156918e709913150c6a90b30c17e988b917a5645b89f1ae29c8e9251061bca99171564ec7386b93130c4948c8e91ba8588992518645c6a8389362ad237240fa42c6e92b33c378d721a1669288322e24a5f8a70a51722fc5b8d115623a5399639c5c46a8cb22261b3e19616e958ab27648c50c888cb1aa618618cb20c4344c52b1ba444469261563a5530e921a4a48c8e744c4a4295192223548291d1323a46ea16cc8748b320a5249d88321a10b4745c8d732c35d2911324c34482a4623a32d111ce22232c6a9531ae42cc361c718db))))))
(br 189
(br 87
(br 113
(k 1 0 0x0)
(br 109
(k 2 2 0x4ec2cd23)
(br 171
(k 6 16 0x4d9d2136598738f6414869192562d64aca189b08e314b694f1562dc648c332c48c931372865249e90d1ce8985685999630c888d51263a50b)
(br 201
(k 6 21 0x1310b34ac8e8a1a7624a45c8f93725653c830de29e19e74a5222e358d10a639c5649d865a62618618e92ac41d6b10d24c4ed5324620e50c4d96117a2c453ce916639d130b31ae54c498c31aa3a50b)
(k 8 27 0x1d226c5987b23e434558d111d48c738dd17e35c41c82a560e908920d1121a14a534b58b730c82898a4a41c4c4b30e94746b8b932c35c6192624a3a46a94321a39d130cb24a2dc5689920a354888e942c2f4a088d1923443e98a19627674898a4a26c648b91ba2fc6b97308d222828d118a4347396b13b0d132c6a90d30c2b4888b915691874a521d232cad8b321a4dc618d54742464d8c32dc4445592627648c5c8dd26e47c59aa623a1869290d12658473a2629a32c619111aa54c498e942dcf10722239c6193b1aa23433c6a929136204209610cf284588b51727488c8e74ac3a4b716d0d641430d1d22650c5c8691020f63e88394e17318ca50cf11c4c8a199223c5b85b9366589192b2ac4742852529a354888e942c1d28e93531449)))))
(br 99
(br 51
(k 6 18 0x8898647c9189b0e74ac26c6e96e16e358598cf14a3745f91f2b641c498ab246318c50b914a35c838891a2658748c31aa32c4d8c51ce8986b8a6a3a4149491127630c6ea161866d8e3)
(br 45
(k 8 25 0x1962869586f0d730c35c932a623a2ad230b313632c748a71ce8986592b42c6d8e30b31d239c6b91d1564ec49895a0a4443d90b105216354948ab48c6d8e314316e354c376c354688e929a264b89610d6444b58a728216e659170de4ec8588b89914e26c9195636c7188c8e324a3545b98620a39c9490b19624632cab0b730c41cd507d10e748858c3276888db1c6cf839cb30b730cb994322256c74895a322866595308f1d2354658b128658473a261964ad0b1b638dbd73c0f6748b31ce45c5586aa46434829112160d54ac8591332c6d8e308d1c61365b90b1aa6187489b1ce35c8e93b15624c829112a642c414858d515a2ad231b638c38c9284d96e354c36f449)
(br 15
(k 7 17 0x11d28249498885a22354948e90c54342cd190ab14a35c989131aa344cb1b638c26450cb71aa618a191911a26c4c52b196232528829ae1362dd1d07b54c2b43d8ab48c26c378d1162234538c344c474464829ae30c6ea1617a628e315336c49)
(k 8 22 0x14311348c558e920a44435c49a161ae232529072623444499636c7189289196e38c898d530c30c30c9b11a24c558c525254c74898a1a2568c8888d62563542cd0532c2b4598c313232c749611ce8985989b9534749d8c31ba858e30c336dcf0b71962946b88d2325acad91128621c4d8949111aa61839d43156319530ab48c2b4598e92b632d1307712617c474cb1564ec618dd42c30cdb1c6c984389b15624c3d8d714a54c858dd11348c35c5c9860fa284618e717e2ac5396638c30cdb05b91932c618c91ce3749185b9561964ad0b105156264528c314239cb30cb23a414838e9234474a093131430cdb1c6cf82dccb156156528870f635c6e838a46256858898e954c2e46b9860b135c528b918639c5096638c48cdb76c0d))))
(br 109
(k 2 2 0x3b88f)
(br 113
(k 1 0 0x0)
(br 51
(k 7 23 0xd11253a4a493d1724dc4ed290cb4344952f1255ac4455b1434144ecab0b31362ad2b18a1114c495a32276a98678b91862cc9a96b474738498c311d32cd70ad16e1c46a93b252444988ab1ba918678659d22cc618d51ce8986b91d11e2c2928d12d6534589532464bc4c8ad20a35433d111d23750b)
(k 8 28 0x898e923a4a4358658f61d2a98c921621a49859a0a44424d3b13b256558858b7156918e713b18a32c6a9131326186884d99e314648bd1aa2dc228a70b71ec9295313520c3586f22e27c4393b21628642c930e9276558858b7156918e71191aa4944c91130d9f0e91963545f90d246324828b70e942c3a51127612326c6b956262284588d12325c8e711116e32c898d530c2cc528bf14e1bc15a658b30ae29c9b1262569d95321627c324870b348c3146e8cb14e584b712314a35cab0a12622c4689192e4738a689891150c858d7226354c36f40fa678a70ae3246a8bf29e45c478929262269d95310e27c32d0b10548c3a49d8dd126434b70e927648cab1ce23250c5b9251aa444c367dcf0b72262225990b1564944c8bf14e25644c8e8c521623c648a716e2e4cb1ce2625348993b2461bc5b8d530c49))))))
(br 99
(br 45
(br 109
(k 1 1 0x123)
(br 113
(k 1 0 0x0)
(br 51
(k 8 17 0x25e2b46a9071d226a50861a4a16632c4d8c34c426c658c324a688438c344426c4d4b31963a444c65a32226b08c309b186888688dd0f632d0b0cb15635c6189b4c43a49d9231ba5bb4ae782dd2f20e524a18e90d14945c4710d558445c738bd19235c61a3213630d110d11ba32d0b0cb15626c61a6220e5b44d94309b2ccad8cb17f2dc50d2b09b19623889a321ba4650b4fdbd0b31362ac6a9110d657c618618f61aa65830c9b1962386188d4ec4ec918dd2dc276618b325632c710d71962b46ea16cf8558b31ce20cc5)
(k 8 20 0x2aca189b20a4d4344c312b4343a4c50c3464474a199624a5b4628bd16250c7396144c2dc4c8771aa4446e8cb42c20c26cc316e16e6592b0e92ac3553512b24c474618dd48c4348c8c325239d130c51ae37465a1613b50c6b94f31626c2dccb0e74ac4acab105156918599262863a455aa61d24d46a94321a5b473a2616e2646a9111ba32d0b6dc344a186b136374869350b34ac3a4c5232256ad830d3b1ec53c45d2b32c3a4629431ba434b68e744c4bc6a91115a37465a160c350c5996b0a132c4152b26a256558558d748c2ac931291d22ac6eaa623a30c6a8dd1ce898678dd19648c3da16dbb3230a4c4a68dd18a41c65873a56276558930b348c3a4868dd16648c928e71868986b89b1ba32d0b61c0d07716e2cc5585998a0e22dc5693610e30c630c346447445d2b32c2cc4c8ab24c3a49a8d5286434b69611ce898978b71aa4446e8cb42c49))))
(k 7 22 0x11a4ac629192b650c4d9230ab16623c748e744c26c8e8a72263446b9961866d8e30498cb35c9d8c31ba858828d723a4ec558832a657ca189922218c344c32b648c2ac5988f1d239d130b923a29c898d11ae6582864c9ae4ec618dd42c7185c9b6de84192b16642c498d707d44c618739a22da414948c929a41c5cac21ae58861893166528dd0cb0c52ac4d89316630d31113186918919b638caf))
(br 237
(br 109
(k 3 5 0xd51864c4658c5)
(br 113
(k 1 0 0x0)
(br 51
(k 8 18 0xb33a4919131ae2268688699e4ac9486e9354144ac5e8c3172325191ce1ba4ec9196e1963445689f17a2dc508e918a3750b0599d2292899231ae2a667861a1a4ac1c5291111864d5051131865dc958ad1728c8e70dd27648cb708c9863245e8c513e2dca68dd42da573c5c492846a62474a08a4a0a58474838a521d230d1112b27648cb70e92c2628898cf25e24c4f8b72a64ac648e746430c678e713e2dca68dd42c57c5b897a564a49d90512630cb595324619644d3512522239c74a861ce44d190cb1ce30d0b4fdbd0b70b348c558a19961969888eada1ae9a87498a23a8c8658e71aa9587489a99e30c6a8e744c1866b8cf1ce2dc6e89f42d9f)
(br 36
(k 7 29 0x18633c6583f30635c5f8474fc4c98f14e21c8b88311f10645c6ba76196ad85e91e26239d8b06b26a4f8658ee2225985995616639cb9a5616e4d46e8d511a315230b7276156958d524c2fc978e71662b449923156a98494e90e9344508d511950c5e856a1a524434b12c239d130e90a532c618d725648c4447495654c6a8932b23750b)
(k 8 26 0x222988ada4a4749a9371255ac5697d2924bc9487b08ba8635d3b0b34ac4acab1072862ad2312b21a2ac930ab0c34ec738bf256a98838599d25b49a94309b434629492c239d130c319660ca18e91aa54c4987b1ba85b6e08332c6796b2ce29c4f8332a64ec3d8a198639c50cb326a62c6b867a561d25589592524c2cc9a8ab286355231071a24d4928a12e2354b08e744c4dca78e718624c6b8dd42d9f0c317e314a78dd2b641c738770a523a658d72ce1965998b1361ce9587495624c30c738d548c3543550728639c33ce90e72ccb0a2630650ca997724624c6194d1ba85b0e1364ac918a722e2226186e9731661ec9d8c32dc6a8e717e1062ac599172d635c6199622e222748d720a48c30d3b11e434958e750c2fc50ccb136374599492562ac918c6286132958d511e374931251355643a5291265f45690d125264644812922f4738749625851314f14f60ca188e9861866b93b25654c498dd42dcf)))))
(k 7 28 0x226494b99352864dc50ccf11314c378d716e21c418e708b9966186a8e91ae2dc419562263592f1312223a46891f2524bc6b83b4ec35d2312622639cb30cb2263545b92325e24c598e74ac2cc5593e2223a46b8ad54c564a991d24624c6a8c31d28585b8b30f66d8e3)))))
(br 162
(br 177
(br 45
(k 8 23 0xc30d1444648e717e23c41c82a562b46a88e9070cf414cb10721a45c9303551d26c88935232314a18e744c32c949190de45c294c31ae2f45592522648c588ad1ce858828e71726d8dd105282374929c63a423a9291116e3a442d0d1721366b8c91ba17e8289293523e4dc5984691944c9585b97e0a64d9430a120c354a71a26588388896e1ba85917132355230858cf32c5b9412463446b9531aa6186b9131862946e9c61566d8e70ac30c30cb7166354838a088ea0a65865a221aa4dcaa935232314a18dd1ce898444b51423248989f1262ac6a9712462c45e8b71192b4628e71ba8585b8b1222718618b936c2dc598cf3a449)
(k 8 23 0x35c738bf12641c1c5130b0a764a4898e92824744452520e65865905282958868aaa2247ca99411ce474445132cc4144450d1ba55888a4611a374639c60af234db0a0a0e2cc41cd70de29c6893521a16a748918c717e29c9a96126e3a5130d721a6189b90d20a2c498a56222b68929b639c9b11f26e20e9192b22e44c568a11ce8c811c8895f20a2e4cb13d30c2fc3322e0f67186f1563a46d8dd1ce23241c5f8ab10731c6ea465b88e94324a4c4568989d232c688db3142be0712d55532c528bd256104288b12b2524465610cb504196aa942129142aa95a2e21ae50a46119504c50b707b2ace90cb1aa444c91ba39d0b))
(br 189
(br 99
(k 6 17 0xbf1ce1a2919051ae3749b91f0b732c478559aa246415070b117e2b46a848c9b41c658c51ba39d130b7196104508d515a1c4505111621ba2046f25230d0b0e72866d85788f17e324828db38c33ce9)
(br 87
(k 7 27 0x1070ab4446e8e718628439d0d08345c45c55929106504a6931112076958e908335c9295f1195cc4d53720e6588c873a563749313124a52430d1914a23c2fca986516641ccb1322b41bccf11923450867a3a2e4474d716210274937137434628dd1ce8989d888a4a5248283e9421aa444b51614d454d1713226aac8888de5c4588e90d725e3a4888995043a432ca54a50b13d24a4c4889c613b12330cb391f4448392518a39cd11050b347cdb)
(br 51
(k 7 26 0x2cc618a119254c41861a2e4ecaf89f0de2fc4452312319e688ab13b314738829ae3a448cdd0bf2be2cc379371ba48c73a3e14a26c6b887102284468d527632d070cb12530c3a4cf1114d44651d0b145c5545f9aa19e2fc8d12335c628a126e37473a2616635c5dccf1622ac378ad0b13a44f8a094a37473a1623a30c30c358e22c4888d738c47cdb)
(br 36
(k 7 20 0x1191194ac9b882a46474438ab097a1a9d8e91ae16650c9186f1124ec6ba3e3744ac828bf1968382fcc316633c8393523a4dc33d2318a10e4688e94e35c508dd1ce8982f883a2623ce30b936c33c6b88995a41c748a51ce3750b)
(k 8 26 0x23a494aa9311172ac4d913252344618e90ab44448ca521a0fa11a618bd0de47d190a116e478658e3324284b90b91864ec8b86f14e35c6d8e34142dc65883a764ac508e31ae2e4bf1ce25e3a4dd09f19e2b6918d517a21c358a71922fc35d3b1ce24644c1c4991aa618469c62861d4a491d20e5dc9e95f0754d4508e310e48c9d89318c3a48389914e3246a93b286294468e74ac1a46b95606332c838a525e2b4748dd1ce858658618e25c8679552be5dc508ab28e504828a1a6e47c14d231ba1232cc828cb2c2838e726c6d86d89920e2f4389491d22b4c511d186324918e31ce1d26e85c8dd294b773c2869892f24611a528919ae3749b89aa5647c47d251723a49491d11115a47c5388714a2ac618d519650c478dd0ab3a49b0b51ae2fc5c90519624a1c49198632450a3239c6d8918e911e24c6e8839c62844690d1b65b89293114236c738c91a22b4c512f1ae2b4629071d22946e8e742c2b)))))
(br 45
(br 213
(k 8 29 0x11122e48c2fc598a117a2e4528d720e17e8986b95b48ca493126e3246e8e750c5584691138c32d2b25247439c8e9054d4234db10721a26a718619961864d9291b61ce4d4cb9532524bca1a56374b71071ba7488e925262584738db1d22b4c516b11e1eca99173122265691f26e434469070cf32c13688a862225b891a0a284a092b1435842dc91992226748e74642244648894925e264cf13e2f4629071aa16e568c90a22ac50c7b0cb2942dd231262c42d4e91ce3750b)
(br 159
(k 8 26 0xa1847d434446e8e726e4d4445192da314186a1a2e22e4446aa4618a48c978d554c41465a0e222286af9492b24dc918dd44c4348890717a2c45b8ab15a3a46490524637473a1623215f2fd1321637442d0511348c414b914e1566b844d1116e2269d8ab2d64bc6b90b30c4c447c898bf44474949252324cb1cedb89194338c44495861a0a3748c8c522e2762ad232da2229a865a0e1192be889232923a46ea263167189b861a32324829231ba39d0b67c444a091d0afa868b8b926e3747388ca0a2762ad23105196838678889365ccb89652a62b48392b17a4ec588ab1aa136af8e9292564475372463751305a94126e659531263a4948c920a48c6e8e742c48ca19c6c08db)
(br 195
(k 8 23 0x618ab18a48c50c8311144c9488891a155494a10ab20a9b882a6a186648749ba2aa4956d12f38c6d8e70bf11130c539252521bc508c923e4ac868e70814148ba3219e534929610de4aca78d52224a47492f1ba858958b313e4ec4bc8f986166a689310e35c4d88b95639c4153713b33c6e8828b348c28465a0e2222329893b20e2328e9291d24342fd251115b4628679252846e8e744c4dc9295913e2c4b896125653c8892f25237433ce942c2dce308f36dcf08d16e4746184c4c327c538930a52ac4386193620a9b8d71ce276678dd0c516e2b46aa462464ac65a0e12630c41ccb16635c918cf1422ac4456d15f4d4475371174344448c91a37473a260e927c2852521a4149594f252444978dd1ce858e30e736c49)
(br 219
(k 7 33 0x57c57cbf2da5e4b88a127a5645c8d72c23249b9491374346e8e716741430d3b1252ac50d2b282186718889054d4444e91354a444474a3a20a4c4678bf13632ca0a0e36c4ac2e4db2522fca08e924639c6e8b69c65b8718cb20e36c688e91ce2b4c5089a4a50c8b92b0cf284829410c358430c9f0cf4c441c658b70de5288895a3247385b9d28c8658c30cf2b46b8812822c4748558f61442c4a51ba39d0b)
(k 8 24 0x2464d4898c51d24343a52b12b32c20e5f9051063145c8d72565e49b882a925646e8e950c4146e9c6222554a0ada36c7384d9230bf4445e86f19230c868e70814148ba3223a5048c883192414528e91ba39d0b037a5623e6191710e35c4d88b95639c9b8dd111156918918cb41c48c4184d94357c9b84da3e53c1ec6f14e2ac47888ada17a628dd1ce898888b72da718a4856a464442d45b8352a645c28a3219664891a0a1d2528dd1ce858469b6e78828c31ce4446e8558d748c434659173164ed1f185117464918cf1562846e8c51ce898a19112464ec8d0b313644c658d541c48c6e9c619e2b42dce918a27c649231ba39d0b08d36c671111314346593518a45c558e910535c7386aa6e3744149187b2b64ec65a0e17e50c1dc5f14e4dc8f88c91e222b68b58de2ac6288891a2d6d097111928445d611ba39d130a115a2c45b8e9156246828a522237473a1618a5b4e308d36c49)))))
(k 8 29 0x9f1562dc748288ab20e5f8c917221a6e8589064143585b8cf1ae4148588317e1f4509661061bc3d8a713e21c8b92f16e3146b8d51726188b886a6211e889070ea4945b8ab0422846886887133ccb11d14a30c8891338c33c35cab1362fc4746790b23e3145b89b11e2fc3e96617e26c858c50c52dc6b92f1aa618498859664acb991326e2ac5f9071072be2fccf0cf1aa3248f32c4449293123a2ace319c1662166191310e658b113e2265593b0c548c5249193216649861a5e17a8389b0f62dc5689a94318642c168b71924ec8386f2be26c918ab33c2dcb911312330cd11410832cc559d220a6e89890523a2b4589ae0e216e358b1282444e32bc23a8994116e234659371d243433c468c346441c5593b41444c6794207b48c828c338c2ac919051ae2843e8a542c2dcc91ba638619171566d8e7))))
(br 171
(br 189
(br 99
(k 7 22 0x91942224494ab0d52fc888b311338c688cf1232943445c8e311a618659ae1c6648928b319636c378d141c7485e8689863a4658bf1928c8958cb1aa38c9d8a11922fc5b8db53c464898cb16e36d0d1191aa41c9a8db16e33c719114146e8e7)
(br 87
(k 7 28 0x48c6a97e5cc978b9256474344c31ae2aa658c516e1264685b94221655898a6e16a4dd0d11f45ca08e90b32223a42825299624c378474cb106618ad18a2e420e6791313753cd10c3494204a10359865fa322267184c51f36c35ca19112b24ec539231125345f90717236c71a0a20e1eca18c3126444c91131d26e8e7)
(k 8 22 0x8593b2564dc918dd17e16d2324eca9a162fca190735c47c6b8dd20e445051051665c89b8bf1ae898355131a22646b8b720a618898c338c20e6b8e921a5049b8c91ba2fc2944d9311ae23a8399619e32c959260a5475170cb1ae828498b32e446448cbf1ae898898898b32fc5c89f25e31448cd10c52646b8b720a6189a9432da71b7a1a23542cd1119633c8f8899c62945c88ea2e32438c88a0e3a426c5c8c31ae44c56a3218a35c5c913136868a08a19ae4ecac8d522241c71a0a20a3a4dd064156598839ae26c434b71923745f84789599e41ccb0cf1964446e92613b32c748dd45c4ec858dd4144145997219635d1304497e2cc6789f18a4bc5c8d113b2646b8b730c44c6288d2da71b0223e6d8e7)))
(br 99
(br 201
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0x10d)
(br 21
(k 8 24 0x13630c538d108227c479550de53cd493114a14a30c378b34644c4618991624ed6d0c32e448c7d0cf1234745c94232438c4d97e25e41c928d126230cd70c315627c2092f11e20a2f86f14a23a30c378b346444c41ada20a3e8619721a21f45c94232426cbf11d20a494988d11866bb7a0de44c6189b9412ac43465a761c6828529232e44647d0d52262c4538b928438cc90e31365f89790724a4c4688c335d810839962dc6792b11326ca186b14a2164987b16630c718509b6324af)
(k 8 20 0xc320a26c528419311861bc59a32136b68619722264647d06d9364745c9423242cc4d97e1425045892f24a344988c335c19643905136294b68a08689864c519119186414b90899362468e8b92846482cc9b2fc2b4658c317a17a8390535dbd0872764dca18db1c644c6189da0a264918899a22321c6828fa2321b6829722261194949b172508c90cb1362acbf10b1964142f5071c630cd760418c898832462fc82889936142a183e9262cc618e31b6324af))))
(k 7 25 0x1a26b898a2647ca785f2aa23c5b94119e26c3785398617a30c67a3216e4449a89916245d6d08d22238ca51723243545c89b2fc2ac6b8cb17e38c888cf414474898bf0751f4a08992461a43784694a41432c6d8a51665c8c9125083444598ab1aa618988b11a26bb7a20a29c6d8c322649426c6d8b116e234a11321963a4ab08d5b43148c94353c3a455a2e1563545397e186688988a11626b8c92bc6e8e7))
(br 9
(k 8 25 0xab15e64c5896106da4a2e4589132844953d125554282c986da6e98810691a4a9488b91338c1c48e993136315070af3a421c2ac6895e3a5110af889a468891f2562269293718a41c6793d0d738c478a499622e9a92916e5f86584cb2686842ca188906e6588724630c719920d72165786592648c0f22945393717a1d5ab2cc4acbf0cb2164188892330c19630caf24a35c858b717aa186197232630c3d88314289a321413264eccb156564978cf19320e6b8b11723266d85c84999629cb711f38c88a0a15e22e719053747381f)
(br 115
(k 1 0 0x0)
(br 213
(k 8 23 0x2561aa898ab25e4d46e8c922e43412333cb316e858918f641444c4c8d530c45c33d0b2e63249b8ab17e0e28294132c4d49293138c41c9186aa262ac9a91721a37464826a6b9662dd0b20a13b2fc628b71aa6188c91d2522ac869371922fc8294132c1f4b896b38dbd10b09b19e5f8b70be21c5c8dd0d61ec23a928a52221f45c8a12cc828688c51ae44c26c5387b18a35d2511f2dc6a8b930c30c6a91f19e4dc324bf21a2dc558a120e23a8299626a262628b738c3703706f30cdb05f986354568c514242c2cccf16e0fa6588c94a2e4588aa9d25044948388c9422c4389111d28e8444bf0a533cd108d156718919b60e22c4689ae1d2354648c30c932c9a8e31b6988898e9374af)
(k 8 24 0xab1ae50c988b92262fc35c2accf16e29c3e8bf2cc8285f92f16e354c315f2565cc9b8bf20a19ea18d105f42c559961131d2559431261ae156678bf16e29c3e9664142fc978b71aa45c5c98623a4ec464a12264dc6888117e4c4648ab32dbd0898e92aca189308e9ae2dc3e8b92cc8284451316e3545c986276126508b91ae44ca79611022ac5f8528934c468996c089289b12530ca68b115a24c6a8a1a2224a558b325e19e2d4e91190a53a4588bd1922e5291592329a8d70e92dc2dc67a1a3744ac618b720e2e46ea0a11e1323447713e1bc4987b2461ae559170c332430d0542caf0af156314e312307b414db))))))
(br 177
(br 99
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0x105)
(br 201
(k 6 13 0x859171922fca78d72264dc5550d0db26a42d0513750c32c898c34643a48c8ab2462fc828598cb2e4718db19235c2dc888d530c07)
(br 192
(k 1 0 0x0)
(br 6
(k 7 16 0x2845f87d28242c5291919221a6185c8e34142ac8c88b97e4146d8529c627644d2319223238cc308e9424dc8685c97e4642e5051c636c648718d130c1311721a30c9b90517e324718db13744c47c9b91348c5b6ac414d70ab23248c828d71c636c30d0b12344c26c5c97e324464688b92959f)
(k 8 21 0x14124619e558db2162948c8c910d30c38c9a919216828509370c3464b686da9e4ec38d051922325f89a8af9364646da621862fd430bd17262b7a1866b85093720a35c5c96d17e50c38cc90c322632d190ab1c648c899371ae22eb68bf2861c6648619131968c826085a3a5090517e324558e31b626e898d70d122635d2316c48c8c98ad5857c918c9156978d50bf41c658e913149429442d051aa1946d8c917e32c7d0c31d28885f9a21074746b8b928438c919251962848691326e4ac628bf1375b44150b08d294a187199216632c61a321b8918a09562fc8c85ca0a38c6d8c91ae1a2464719860f88393717e38caa9111b62ac529190e33243447198635c42c4ad071aa4450516d9f))))))
(br 201
(k 1 0 0x0)
(br 27
(br 115
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 36
(k 7 16 0x8990b246374a09191072cc494e922226e464cb0dd18a7187488997e2cc828dd0b343442d1914e2266b86b90625e494888d530c4dc29cab08e35c5b91f11d2fc688cf32c2dce36f45cc32d2b27657c378afa161d2558aaa2620a6b8559ba16e4bc3d8ab1ae3752313538c1923e8c317a35c6e92313262b5623244c858d724645c6e95910b5042fd051372ac5989b9d226a314e30e9156234828c923a156659594459f)
(k 8 19 0x6b90726e48c5f8af8b72168289b92344c3a4869ba1968c8888c30c342c9d92322e2ac74885a9e2464dc8ca2624620cb91ae24635c5fa0a20a2dce310d1c66eb5625625e5590b0bf30c44cd50b33a43a468a22216156648bf26e6589a8dd20a71b3e14210726cbf246464888b90b94142e48311335c2fcc911116e2e45995324635c9b8991aa618829ba10271b021d24348b911216136558a52323246e8d710b41445c9190b30c314559c615b44c6e94325632448d051114649d883a1617e418a70b7222354859860c94647493732c1565b9c6de88991911d2fc8b94111d42c9d95f1ae3748285b8bf172355230b70d74ec6590b14e61835cc518671b560cf2b6898dd25632448d051134649d883a1617e418a709b222354859862163245f93732c474e36042b))))
(br 109
(k 1 0 0x0)
(br 36
(k 8 30 0x868cf1aa2b46e8599d235c738bf25622265865a0e17e4dd5311d222464474bf2463751313b0f67185b955256324918dd20a39d0b12b21630c9193b2262b432cd51132ac50caf9c63a455450a4a16a44c8c9052463249da221ba186859232322fc629a239db710b1d22b46891724a4349888313e23c6793719229c5f8b920a2cc42d2b10b21c3a4ab15544c44cd70ab3742dc2dcab38c374618d71aa918e76ac44c4750b18648c8b8dd16618642d051254ec44cab1253a450caf9c626233c559052763a45ba2239d9f)
(k 8 23 0xab17e8e91114a46418cc92462e46e885a0a20a6b85f9111aa32c858d730c4ece31ce19220ca08bf1663a4888a510b2ac9b8b90b34143a48713744c6b8528c338c3a4dd0b91864bc6b93b48c73b561365048c8859922e44ad051ba166918829ae22242c919251ae618af93b38c73b3e24645ca18d51254ac748dd1ce35c65865a0e24a46486911246375130c319248c748dd20a39d0b0b738d8110d15646433cbf24624a6b8b919237426485a0a1361968593b1ae6186193b38c32c748bf17241459885a561d24389ba261866b86193b38c3a4dd0dd18635c6aa46d588e88ea26444918a52323246b8b91ba1728293b0ab1968585f92321635cc30b738d811251294dc8c87d14a48c5c8d71ba4149d8558cb42c2dc888d519642c6b98618671b7a39c2b))))))
(br 45
(br 213
(k 7 19 0xc31374ac5553b10545c45c4a53b50432cc909b2ac6e82dcc326e2b4948931365ac8396d23a8c89b88c9862b4508c91ba4150b1552162329a92b23a4ec838ab2925649b8e921a375130c719e3145c9051ba35d23107226282b694338c6d8e7)
(br 109
(k 1 1 0xb9)
(br 192
(k 8 26 0x958dd1ce554829112321ae2ad2305f0f648c658b325639d1f0cb41c50c444cb2b647c6793b2565649b8e929248c6ea262261d211255a3a5dc4dd5f25e4ecaa888a46324a78dd20a39d0b07488897e4355523a3249792b26e2269191728237473895a0a256102445131ce226918ad46444c65a0e16a2dc558cf19248c6e9051ce858ce18a48c4c8ad136354ad8619963a49b8dd14241c4146594727632491a561364dc32d192b61ec9593b2463751310712344c528e91ba4150b1ce158a090522e4dc598e925639c6e895a322222cd2307516e48d530b319683830d191325b43d8c50de5c4b295327a4d45595916247c3553711a4ac9d9231ba89830d1919248c748dd20a39d0b0344d4e3)
(k 8 23 0x24c959412161ec9d9551412ac33c8719237442d050b327c4748994348c3a4b90ab29c2acd710b28644ca692f26e3546b98626e30c2acbf19e22626d191422dc2d49b929106528a19922e46b99639c2866192f1964ac6b8b91ba39c4ad0511715635d2308896630c8b9262d648c978d554c41465a0e28649460c9287b44421d071114349e91f2764acac9371d2524918dd44c44c8c91d2823a49d8c9246374828e742dbd1052867186592321a53c5c8d72564dc738dd23224650cb30d72764ad050e75b4445350cb41c26257d11246524748dd44c48ca19c62261868e8e9276374828e742d9f))))
(br 21
(br 201
(k 8 21 0x2764ac648d71ba4144ecc30b948c32d350d52863a49d907196434628dd44c2cc528dd186858b89051ae494918529a22263e861972584988658b32fc4948c91d284648dd6f4504898ab2461725f843a162942f4d707d22e3545389926a828c91bac086e89b17e35c8c94312620a44c858a72cc2ac8c8c917e2e46b9962864ec899370de2fca992316e354c31050bf4eca186f15622e618dd0d148c4d4918c52be4dc5392b2da45c8c8dd44c4dc434c322648c6ea16de88285fa764d4a186f15622e618dd0d148c0ca41cb08c52fcb692b26e3a4539172322e46ea2626e23a8c886a0a324918dd42d8119c44c559c611e6d8e7)
(k 8 21 0xb74649b96b0f62ac9d8dd192226919050529662dd0b08ca2648c6b8991921ec8292f1aa618618ab27671848cbf22e41c868c91ba24644d1920a23a32c5b90542c29ca08c91362fc828d530c4949891d38dbd09497e2228690717245c648dd1232268c883a0a1962dd0b10b11944c9187b25e35c4c8d530c35c494c338d8112526e21c294d11321f4379050a12e4648dd10623250c358ab2fc5382952b2264645c8d732c4643893b0cb4a4628d1172294b6897ab2504465310bf354c30d718620e9d8a538c370dd2563a48694323256c4d86a99612b464618dd246898598a51ba30d0b1050d67198e1566d8e7))
(k 7 18 0x2fc95905192374af95328630c465230cb4d435467874a6e48c6ea2622621c5053b20a294618dd42c32c9d8dd20a57ca994318622291865a6a23230c9b9231ba8984389b14a30c6ea16de85f88ca56414a9935286324618d71ba2329188c8c326e48c6ea2610e26c528c31ba85b0238c6d8e7))))))))
(br 60
(br 99
(br 153
(br 162
(k 7 28 0xd71d236c8f91d14e2c49593b0ad45c5588ba9a1f45c97926e24683845ce31b65095511143447c4f51722243429d1923a2f46aa0a15a254559250e22c4a490d18635d0b0b31d24ac5595526e2229188ca1a38c6d93b0db18632c888d541426d0714322219e8394a23a294568659ae858ce26e50c658830ce2ac5e8b123e355130e332426c6b97e21a6e8e7)
(br 177
(br 96
(k 8 27 0x1192e44651d11d2843e897ab22349889b9ae0de23e4fa462be5587499e11930c30d0b19638c6d93b0c32ac434628e9475bd15f0de32c9593120e35caa95927612636c59a462ac868598cb4142cc4191e23e9b88c90753c3a4cf66442c868a520e3a4628cb262282508b91561864646d8cb2629b852ae620a9d88c9ae1b62cc418ab48c1bc718db1362cc4185f1422164f84f95622241d4f0b323c3a4cf6641305ea321d23151d119284aa88d12b35c9d85c8db166918528c32ac33c618db4c43711120a26e8e84f956216b988305f4c4a18d52b233c3e88691928430d3b10b35c4dc6b90748c430e3324465130d52fc6e8e7)
(br 219
(k 6 21 0xb11861c64f83f0de2349b91d1424c4464d70b91b62cc2fa4620a35c9891e25e5588e8c314a4dca18c51121668c859a0e234988d710523236c41a4624a27cab07c2cc7499e14e649130d52fc6e8e7)
(k 8 27 0x4bc559592262262ad1123a4942ccc31aa1862e43d9b638c26c4153b17235ccb14927a5044153b23a4a4718c91ba5b85c9d206f4644655f20e2cc4184193e172aa838d5f23430d312b24ec504ab14217a6b84bcd720e9186d83f23e21c4fa6e20a35c8f0b33244146191d33c8985e8d52fc6e8e76ac20c2650b0822943e95f2a6464a793509b4ec14c3e8e2286988588d723436c5e98a1c644c8ba3e222374b71111ba2946b8e31aa33c748812262288c8d71d26183e8a4932444989a22321a2888b720e354748d21d238d1d1ce166262658e923a1d25c8858b3196898e31b608d50c6a8b71d2618e707cd5af61863a4294cb2b235c738dd15b196988b10b70f69192b0b1136898618539362fc8986b14a374918c638c5b43192320a2dcab0d13140fa618b936c464558c3226474738dd42c4c44d87d172294628d728599)))
(br 27
(br 96
(k 7 22 0x1a48e90d1052e45288ea321c4465310a5232509430b93144647d10d3244750b0a10c3464d714f23e30c6b86ba323244788c90519250474a3a0d14649f09f25e558919191929886899ede8618ab10748c4c51908f2cc4145ca6e1c66483e8b91c430d4309b314284d70d71562cc6488f19685b5610229e5c89914e2c4568d70b9284648618e329430c8c93e18627cab0af98636d310d133d9913715633d130c92fc6e8e7)
(br 51
(br 109
(k 2 2 0x4c931)
(br 113
(k 2 3 0x32c82923)
(br 210
(k 7 24 0x618bd1ba50c748bf0822cc568b113b18c928b908f17c41892a3225e23c2f8652321a48291f13e20c6e8410c62e4330c323a3a45f8690820e8598cb23e5b8569311324d87398a11e254358ad13e1ec4d8cb1ce688658e9166508658b9166284588588d544c71)
(k 8 20 0x234ab14a18c498b30b319644d190e917235c689862561ac6a8b113e388738a519630c5e8b11aa27d0b0411a2224838ad2624d8738d5284434a08692e648ca19591a22946193b23e2b4658dd2dc32c32d6d16618c29d131022c462862a6222632c4da8618a26c82abe1569185b91122e2248298613611a618cb1aa3149a8bd1d2388598b70d730c898e746421c4d8a516e47432cd708930c5e8dd18a1622f4648c31ba48c828e285b7a16e14a658ab1022265889b25e30c32cd51132622e5071d21a22cc8c9231aa41c2dcad17a324828bf1d28888990725e57c5f88924639c59942d582dccb1665b4628d722618a6886891a14a408b126216632d4311157c2dd230d11d245c5c88920a618658c317a3a4710e716e30c828bd4642944951d1861c49d8d520e44c6e8cb42d99))))
(br 231
(br 210
(k 7 22 0x29c2c4d71ba2ac5e8c906328435d8909b53c2848726a4641a46b98613226c648dd20e32c4788912a20eb69192162f4410c32dc444618dd29430c7492524644c6d97207d5845c9111621ec6d9351c45045e88d31436c4d8c31961868c8e918a9880ca59a224bc718d51d28e8e7)
(k 8 22 0x9b16e4d49592310722235c989662228985296b1ce4ad4312b22630d190b720a658738bd314474e30c31726d8208b3102344588711aa85844d6d11750c95816a6a1364ec6b88256c658558e915a3488889b2944d51d0cb10d4746e96e36c414408a51ce57c5e8b12e43a44ec8d2be988869311b626c688e73142f46191d26232c4f8a51ae14a3d8e71b68c85691120e474928b70d14ac5e94111d48c62ccb0ad1625845e8cb14c618589aa23ab88c50e285b7a0cf5cc468cb26e29e82837a3a1626b87b14f57c718c90c34ec4dc6786f0f630c5989f192858989b618635c4d89f19e2dc529561561863d8871b63545ca4637441c598cb2fc73b5609930c8e8bd11241c5288d1ba3a44c4e30c31c42dccb10523a57c3889b1b62c45e97228626cd7071136898748e31b626c598e73142cc4d8c319636c82a3215620e5988917a354588870de24c4788396e11e4f92f1963746287142d99))
(k 8 26 0x959252cc9d95b18a26c4188895615656885a5e38c2e4db0d11c62e44698617e6a86893120a2e46b99627630cac8dd1b62acb70b93a417a8991113e35c528b11662dc828379861ecaf93b19238c4ed2313136c35c4d8cf14a55888861a324148e8c942c6e88c89b2fc2846d8ab1362cc858d131473b5613222688898a0e0fc42c5d06f24c41c632321663885c92548c2cc4d91e216978629c61726d88d0889a238c5c88d30c2fcd50db13b2945c8d732c32c6191d1c6374b70b93a599))))
(br 222
(k 8 30 0x9b226474a095b26a5b4af87b19620e71865a0a1725f8dd19239c30d230619362945896b25644c508cb17e324739661724d4db15b0a726c5c88994a2f42fc7b11d48c6b8cb1b639d19065a263a4928a126a414588bf1ba48c4f8c91c639d3b10523a234898c31d235c4392f13e1bcab0928d1282224959191822c430c5f35c89856a7e1bc2ac3f09f2264984d91e0c34652f2520d75b4948e24ec3d8d511941c47432511232868dd0d732c4750542c2ac5e8db1a239cc50a69720b9464c320e3a46e82944532c718db10d2acb7)
(br 33
(br 115
(k 1 0 0x0)
(br 201
(k 6 20 0x13723a32c628ad07d2845594311d26c4ed7311d53c4ed5509b1728c8509194c4648918b9294444869070e250c62861a32284d706aa161bc658c344c44c648bd2fc26cdd)
(br 189
(k 7 20 0xcf16641ca6896ab22da9b90517e3246e88c95948c44442ccb0f62dcac94d1aa374a504da2236c9291918a32c74a6224a4c4a68e91aa8e86d8b318641c7497210b35c9587d23e374838e30c31ec6d8cb0d723a2ac989362164dd130cb20a2646e94a15635c4d906192354bf0319321f44089f15624c229170de3486d8a11074146e89f17e5c8ce14a47c36cb90be26c6186193e23e4bc8390b48c2e48f0b31426b87499e26e8986497e374c1)
(br 204
(k 7 20 0x25e27d1d2aa41c2acc30cb2326b88eab2284649050c32be48c648ab4ec464af89f2e41965c8d723c2e48e95f10530c20d7f11f0fc4146f0b953c978d70d72846484d8d72ac25e6b94a3386aa261364745293b1863a45599e16e6e8898cb1725f88e882a3e4c430c9f09b20e38d230b923c1668c9ae1d26783792f11a554678ab26a4ed4f13744c2ac6497e374c1)
(k 8 22 0x172a793b1863246e861a322ac5b4918dd2326b89288f0f64ac748d547424c5985398617c4f88311d26c30c4f97213620cb991e2764746ba3e37430ccf0dd23a444a519c2945c8871c641c598831364c44645f1922764749ba3e1724786193e23e41c71a46186284d70e933c6e98216b33c8f8dd44c27c9796d11f4c46495909f1c6618988be4143a4658931569d86b8a553c27cb995f2465c88f89f5fc4348399e106898678db1ae354588c31569b83790519628444d7319235c8f09197238c6d8c30c32ac2acd719e27a5284d8c31068988e8d726230c9789f2461ec859131b68c88399233832cd713647c438888c35b4ca8688fa11aac89894220c6490509f25e47d1d0db1863a45997223a35c8f10d20e6788c94f44d571bad284d8d71622e4bf)))))
(br 51
(k 7 27 0x4988c9864442cc7b17a354838d71050b130d0b10b1721984dcb30c326c828d529eaf86f0b920a2546a9062165680ecb328430d3b0b93a4648869ba2fc7384d90b2b24c46e93b48c2ccc509b14a1366b8e724630c6a8b71d2414ab13b22635c989961ae44c619c61114c4db)
(br 15
(k 8 25 0x26c498bf17a2c44f87b0c52ac27d251323741f44c9052cc2cc5b8b916239c558a616632c5589b29c5045c93116239cd10859562c4d705995a2dc838991d244441cd723a1a2448558e94c46e8598f620a16e8387b1124c4cb66435c958d516e3a48689b20a3748393b17211e1ce59a2622229ead93132d7b11923a2ac98a461323a45b959226354c30cb20a2f6919c623a22e618ab18a3a44dce31921728688ea1619e8988891935c6e86a8c91725f8e730430c5c9b669430c8993b33648c6e87b0cf2b65995f1c627644c6b99624a41c869371961c4b6913292b588c8bf1ba324b993750c2ac4490720a35c59a5618611e6b9131ba4bd0b1b639d57)
(br 201
(k 6 20 0x29442c9d9862e44d91705ca328e883ab2222988c917e37443c2951917a2fc6e8a744c35c6590513e2fcab0bd16e6285c9d22922e4988c51ae3748ca1a0f648c659c61866d8e7)
(br 189
(k 7 22 0x7b26c4dd0b26a4ac8f8bf1ba28689856a321366d8e30d72266585690b1b6464a687b1964c4530e723a35c8f1d21ce32c748631ba5c88e8c33542cc4d8cb20a38d070b3276474718c31ba5b85e89b1c62ac988db1ce628438298cb2644a84194e2fc378619122ac30c8d0b927c44c6591e2461723887b14a32c6a8b724c1ec858679662ac630cb1566288292338c2e4db0b71862846a8bf13e29c8e8ab24a23c4c4db26c49)
(br 204
(k 8 24 0x14f13735c2cd1d27647c73865abe20e5f829d1d1ec41c9f09b14a2cc5f0e72242b45993b23a3a4cf10b374374838ab1724ed2309b156314738cb4c444c529c61726d8468528fa1d44489517250c5e8a71d2354c310b14a1725b9292be464a787110b26c468868bd35c3d889a3a22426c39cb31d2678dd15f2261ce8c8cb4c42f44c98a1664c455a4618a50ce30b936c2645e8891721f43795f2162765b88d0e233c748d530c490871b627c2f9771862866b8a12b220e82865a7618627cab10d1b6a78719921d267847a26156324bf1ba39cc1)
(k 8 23 0x3a4718a526235cb691314324c30d1926e2fc56cb311913544d2b09d986af85998a1ae314749562764c4898d732c444688b718632c6a8c515a18692888913186314a18d5196e786a9424d8558a518644c8e88e8c3226e787b1ba8585c8c311f4645088c93e23c464d706f13e38c55a461629887499e2168987199221a6e8588c92fcc10b936c7384791f20a4648e84693e2be3784d8829664ac6d8d753c45d131560fa20a6191d232978838b715a2949d8e933c434c91ba13720e859312b64ec558e31b6355231071962cc4f8c92fc414918e31662e4465131132ac2f5250b730c6a8e908f9862aca79131c6324378e920a888868b91ae1ec748d54742c4658b317227c6497e1866daae39da5)))))))))))
(br 177
(br 162
(k 1 0 0x0)
(br 159
(br 96
(k 8 20 0x8b94123236c294ab0b91a42acc30a135c9d88592322e36d0513723244c6b848d1d1864c8a70a13444ac6da9e4ec2cc6ba0a24a4dc8c8fac986593b13730c5591309b2268c82dcc51d238d1d17326ea7b021132ad3117e10e30cc90e320e5045c9191b615661883a761c6648509ae27635c61a0a1925f88988e91348c6490d1ae1ae5f85f97221636c5ea321b642c9da0acf89193b2264ac57d0b0de32c718db06f18627c67956156988bf10b18664b021b8509370b916e8c88ba9e4346d93b0b31ae828ac94123230c6d86b8832269193b10b15636d056ac18655a621c66486497e0d130c748d719636c7189ba262162cc5591348c5f8858c33258104c6e8e7)
(br 201
(k 7 21 0x2262466b8cb1aa29c5f8c922e1ae828dd11341c32cb91052cc2e4e90b30873a46190b4742f45589b31432ce31b639c4745c89b1aa2f442cc30a72ac43c8595f23e4386191d2943a4618ab24a9d89590b41430cd719237445cbf0ab21644d231c636c7382620a32c9190b23217e32d2b0cb20c4acb310d22246453a2622632c6a91750c32ce31b639c43)
(k 8 19 0x1132324a4718db1564ec6b8c30b31c635d051194c438cc912320e464bf1ba39c2cca1891a224ac4ad1311e354838cb13b1ba39c61a1620a7185c9b60f62ace96f44748c8db0d72ac619412761ae38c8386f11e2f46aa0a20a48c6d8c52e448c6d86b95630c2e541111282ac90d13753c9d8618ab1b638d0514323236c5b8c55cc130ab4c438cc911d22e41c8c97e37473b561364ac858e724657c42c748f613642c8d12b4ec658859562263446ea6a20a7185c9b623a23a5c8e91ba36c5596e1362f4738ab1b662885888a264946a8cb1560fa74859a0a16e32d190b936c414e30e31323547490b30c1f0c328616e9185c9b62862386d8b91c4505891964348996d1134ac2fce30d12622ac6d98a19630c89a32276474318dd22e30d0b0dd9f)))
(k 8 20 0x1ae888d520e32c7484d8c316682859a1a26a6291d0b91869185b8c31d2a98a19251d246473a2624a314688d51963750b1c61726d86b8cb20e2946e8b313548c26c628e744c4ed530e956c32d190e71563546592324a2352b12f276444a98ab23a48c931251a232c6291d1ba858619b638c47c6187496e126958db1ba1b69187396644c44c9192518636c6ea6a18a4755b12b1b630d190cb0e730d431c61ae4949d8c323a3750b04c30c6d8e911e32c35ca50a52dc2956d23233c32d071ba1b64c42994d1ae374448a556c39cb308313639c91a26256a18e30d724a4ec618b723a3750b10d93)))
(br 189
(br 162
(br 51
(k 6 20 0x54d0b22e18a898db1aa32c718e911334435d070db2e4354bf0a517e3447d0cf1c62fc4d8d52844650d05b9a216e5049909b41c888db1c63550510d3246e8e7)
(k 8 28 0x13630d110d72ac478cf1b6354659071251b62e4a10d12dc748688c31d232d190bf43442c6192f2fe56c1794f13e47c6d8e319e3550505f96630c8288b95643417e91a262229a86a94238c6d82c4b315632d0b0b923a4ecb71193144449891f1aaa0b022462ac9597f29e3a48f93721a15629461a1629e27c8fa861aa5f8db12338c2fc2c52344c4746d8ab21a2fc8c9420f86d9291c63a4928ab22250c83865a2e26ea094f0a512a3151911e1b68f8959231c63146da622fc48c5f8db2e42fc91a261c642c678db21a4646894221871992374738464cf11a18a558bf1aa232658e916e0bd4648f1234bc48d1f11117e36d071251c64f45691917229c6d8d12842fd0d03e99648c619111b638c6aa0a17e648dd1ce2262c4aa93d22e584659351ae38c6893117e50435c5fa2217e948b91b6226618e911316630c748cb1b62fd190bf4342cc958cb15630c888db1c6355050bf3246e8e701dcf))
(br 135
(br 51
(k 6 15 0x2224d84da5632c74891a3a156a98658e91865b895a3227630c918c6196628838d51963a4628e744c30c6b838a9a54c949111aa32c6ea1638c56cdb)
(k 8 24 0x2ac4989b246226618d509b41c48d5f0d532c3a4b70b30c54bc888d516e32c6ea1638c30cdb06322630c5b8e91112fc444cb0ab1868b88c8e954c48c658c31ec30cd50cb2464989294d15a4446e8cb13e3545ba1624621a65a8638c30cdb64c1863d93b0d532c30d0b2562fc4486591e27c264478d51964984f90b48c15a6b95638c6d84c8ab15a1ec528cb0e24d8558cb1b642c6196e17a2646d895314374474919663a4508b917e1723589da2629c41d2b0d532c35cab1b62264ac29cc31b632c478e726c2cc7495910d474618dd2dc474a08bd31471b9e2162cc8e8c322217a39d2510b56ca9861a8624a4ec839231ba3189a8e23144448ea622568686590d4a41ece910b1863a465a3220e2cc7495b196898619b638d9301c26c2b4cf1b61c4738e309930c30c5d17a354648b10389ae32c6ea161322946e8bd18c2946e9592162cc6196e26a2f44d8953141f0a51362aca98c31d238c8d))
(br 171
(br 192
(k 6 25 0xcb0bf44c17a89a323a486865a0a14a7189a86aa1a464a10c336c48c61956324464628e926a4151d08f18a30c8994142c60c9195b1064ec6290529e41c4d8b31964f49590d23e38c8994311e28438cbf35c6e8e7)
(br 222
(k 8 26 0x17128217e89874a7670444d9124a35cb096d0d71c4504508fa1442b464a6214a1326b9622b25b43791714a88867841344286718cb2261664d85e98a1bc858be1662944d8dd1a43745e9052e46d84f86f0a74945b8e91aa618e707b2162ac5f8b922e4dca08c91ba4642ace920a14135c898bf2626584ecd738c6d82992f2be45c7188ca0a2dc6d8c90f62ac6a8e919e618e707c26c2dcb30a142c618e921a17230c30cd729e44c628ad1368c86a8a532c1969d88c98638d050e33246e86589b13e5f8db0c312f35c528bf19e558e719c2e4828858de4c49d8c91ba4dc5f86b95621643883aa61ae8889b12d1423749b89b276465130ab24a13689a4620a35ce31b609f4644d8d117244c468d51d233c6d98639c43)
(k 8 20 0x9b19230c829230c34442e4e91ba47c30c5f88fa463751309b0f632d070b324630caf9131ba858a18b718a718619b639c2ac35ccb0f629c23c6e9371ce898678a720c39cb30ab1424c4738a749444c6b9c615a1f4508a714c6d86d8b315639c6794113e4d8628e910b35c658ab1b626c6e9322262e4738d7344464859111aa2dc748e31b644cc307c162898a11aa45c7484d86ba1644c868c546426d070d532c32c74a522fc30cc91ba12623261a0a13230ce30c31ae2945f8cf2ac6d8e719c3a445ccb0cf434648dd20e2cc8895310548c48ca493d27654c9b8c344c23caf92f20e33cac93b1ba32c89a161ae30c9a8c920a718619b639c43)))
(br 51
(k 8 32 0x1621143b86b13e2b49b92b17e50c539131192cc4350523e2dc2941b0b10a421c658a622635d2511f20c1624c8cb17c2649b0991d2314690d734432cb910b1963a4928fa23a718db1252224c4529191722f4748d530c4348f92b18644c889251aa41c354cb286216a08868dd2dc26d310cb226628e90d738c3448b91d156264618e90fa38c8d0e915a26c738cb4646db3e1262844d8859562225285299624624c6f0dd45c3445686f1d234839c55a1632c3d89b21c2dc659721a232c5293123a284749251f4474e31b60a5444929191722f4748d530ddb)
(br 231
(br 3
(k 8 18 0x13722654d0b1062767189b13125e91882a5625638c65a862463454d13736c45c4dd2f16e17cc311d17226c898db41c2fcd512f3a41f4658ab0de4945c89b13136c54d170b920a36d230d738c42c888d522e29c71a3a24653c8b91f1261bc6e8bf1ce32d130d71ce2e4d10b324a2dc678e91aa61bb60cb2b44f8b916e42c45c6b9562269188596223a132888b12e23a43d9312cc1f4e30cb22638cb894e1726d8738b911a4146b9a224a2dc748d530d9f)
(k 8 19 0x5344c618a116e29c8f8e311350c958718b732c5248891328629c719661966a83d8d716e2e50713136c474e909b26e32c558d7216156918748cb4c45b84d8cb50c2ad531c61262ac6b8e34745c8828ab19e39c5b8e31d2598989b625e3a45b88d1aa61bb60569625050b25644c748828838fa444b68b916eb08aca4a13635c5c8a528432d311c6192584888b926e5054307d20a464a68bf1ce254d113136c2dc6d8b91ce2f4c50e3226232528c32359f))
(k 7 17 0x10541c2cd0b24a2b435cab11a1726585c9b61ae7184c86f30c32cd51d221a1665c8c31ba5b83e8a117e39c8c8b91026888e8bd3142cc9290b13220c558cb0b936c474e31861ba474718c32dc1f4828bf1ce4644a8b91026888e8bd31432cd51313a41f))))))
(br 201
(br 33
(k 8 20 0x26cb31254ec618db26238c6487194a17a30c9da2623a4c49d91348c32c869561c62e4bf0588b342c2c4ab18a50c5093117e4344191320e38c659ae37421c4d86a83e932898ab17a2c4464468bd30c2ad311921c6414a512320a30c6d9721922e4bf0c528638c659ae3753f1ce13648c6d8b325644c628688989962cc5f8c51ba36d350e70cf4ac6da3233632d431c611924a6b8c323a2dc6a8dd42c49473883a26414414cb0cb2dc44cc30bf3542e4e90cb1ae42c61a2222642d231c61726db0225632c5289b11a35c619230e926a30d130c31d2a986592b24c4bc65ada22632d4312b2862dc8e88724630c7b12513b2b4888cb16e3546ea162626d8e367d0f)
(br 192
(k 7 27 0x7190b16e29c4bcc326250c48cc58a3a32af8538fa27c53c9b14f5fc418cf1234ec4791315b47c4ec858e31964750513122635c9e8a521a464a10e332426c6a8bd2fc3a4828db2e46e8e711320e434888bf17235c464c32521668285b8ab48c718db10d0c34749da161c630cc91ba39d3f0cb2162dc42d3b0de44c2f5250cb2642cd070b74742dcc30bf3541f4e90c321632c5290717e888958c354c30c55892a16918e30b936d0f)
(k 8 27 0x12314e2f4588b70d22e48c8c30e92acaa8a51195042846891135ea789bada232b984dabe4ec276839111aa82855a621c66485c97e28641c5688f18a38c659ae10b2261ec4397326220c9b8cf464ac89ba761bc30d231c61866d87193b23a8281f92f19e10e749561c66484d97e226126919192562cc508bf20e23c718cb35d571ba39c2e46b8830b350c8e8873064ec3784d986234b586a9071963a4b68e744c24a9594313e0fc3796b10e4744689d9863d85b8c32622fc648bd0cb2ac5889f18c23c658d524c2766594357c50d531430ab44d230b936c7183e90523a4642ad1116e32c6a8dd42d0f)))
(k 1 0 0x0)))))
(br 51
(br 153
(br 162
(k 6 23 0x48c48cc321650c9e93518a4ac9b892a3a38c5c892a2620eaa891a2e3243250d1d215a2221969494a2fc7489518a2e4508d121a11e2b4538b944d190b92324f45891d1364346885e98638d0510b1d26e84c8d51566d8e7)
(br 27
(k 7 21 0x3d8ab33c2f46289f1265b886a7620e898b909345c6a8c926e37426cbf05c9668284d8bf15691888853982344628bf16e2e46a8e922e414c30ad22619e6b87494a30c4c5371923540ee468d20d25b5250d52e430c4da0a65832d4326a718918c31726d8e7)
(br 207
(k 7 23 0x1a4d716d2cc6a87d192494464c328227c33d590c32dc13e86888a4a374919414ec2224d94927a284628c32565586ea0a27a12930d192942cc6591918a494918679569884a50f24a2848c9d218635ce30c91d22ac8b90522638c8889f1621d2528d506b1ae8686b9268e8868e31022544796d26e4c4599b611732c464c317a5649584a9b63144784d9d241c989131ae37430c6597e5c8e7)
(br 222
(k 8 25 0x136588a71662f4648b913e4bc8b8a510d33c2ac59a0a1368e9230b91a2414c30cf21e374839d215a4c4db11d38c7389489b1ba4f49593709b494868e335c093294328bf17a56cc313e2cc868d11422b45c865a0a39c6da321664749290d25648c294ab11f3a430d171a25b4ac8dd11d38c2ac868e32646d96e0e226a6d8b92322fc448ad17a284688e712a6285592523a2f45889911930c4f865a0e3546486596e0ab284c510d186688949ba2767488ea0a39d0b)
(k 8 23 0x6b859a321ae6588d1362264386b8b318c4f84a468a322cc5c8b11323248288293e618478479663545e8cf1622b43788709b27c4b04099633c5989f1ec222618cb2fc4dc6a8b948c14a474d51ae172618cf17a324828e92ac35ce31ce1862e47389936c32c6189324627c55846ada39c6d8b91c69d888859986434b08d515a4ec558e31a25646e84353b32c47cdb2dc2e43051d1ae1ec899071c63744489509b2846490d1a239cc5061a4a48ca0832a32474408a11623245b86098a3444f8dd20e186748558b319627c8f0cb1d26a868a0a2224643e8c913e4745ba1a39d0b)))))
(br 189
(br 162
(k 7 24 0x2dc6789913e29c6b8c51ba4145e8b11921052e45f91926e23c658a1192598888e94a432c828bd2462c46489f4ec44c659262225588e919226868628b71568b81f4cf2822f42dccb1563a4929171aa3149b8dd1928588591918a3a45584f97e4bc9b905192618505171ba4148387d196718e710523239cdb)
(br 135
(k 8 24 0x6592b1aa4148e9292d648c3a4658b71ba8589589b1662c49789f246b98858ab56442d530659069d86590b1ac29c919592162465986f1ec434988b92b2474439232a61a46491916e374930cf17e314538b344c7389b9251254445c8b71aa618e313b36c2ac9589b0b91aa658e71ae48c2e455986286b58658c34ec48c618e945c25432cab18a32443959166474588d518648c630cb2568c88caa60b333c618d51ce8986b8cb186344478d52525648e8c51d23750b1c61864ecdb6f432c6795323a2645b92311930c48d071aa0cb414ab0c344c4148c9251ba9489492523a344858ab3a444d0d0b31862ac2f4e944433cdb0cb19250c9a9231b6494959194c471b3e16e35c5c8a71aa2fc2cd131921bc4989487d33c3a5171ce11226c528d7222324cb1b638c166928cb1123545c8b113e2dc719860ab444748b924a434958e30b936d3115924a4648890d34581)
(br 171
(k 8 23 0x18a559ae3245b8a722e3745f8cb1232163752909b09342cb995328686835ccb17248c6e9114142e46b8cb18a8988391338c23cdb06519e20a948d513b1b620cb91111d25589b97e38c649860629566b8c916e29c8b8dd17e32c48c858dd4a424c59898a5668ca994343435c8e8ab17248c6e91141441ce306a97e32c628e344c2e4db08ba3236c8591110233c3a5290b926e898558e93545f85f9c6324c36f44646192329a26c59850a162825595520e23c6a8a09194dc444bf0cb3246e86189599642d0515915942c989432223246ea1a21a474468c52161869b9191ba8982f8829ae44ce31b6c08e7)
(k 8 22 0x11a6b855a562cc6585594a4941bcb90cb3142626593626ea984d9b616e36c9913b15636d2310d2224647391724a858234d71ce688658930cb3546b89914a2e4628e714e8988892917e2dc2c4e30cb33c494d51313a4c30ad14a39c3e8959ae1ce208a11aa1ae5f873a321665c4ca8a11aa324418410a74747118a14a658444cb18a4d83e8a79965c8db0e319636c648b918a9886b8b91ce6884d8cb166264628e91ce29d130ab1624c462889972294648e717e224828e306f1aa9b986de8435111c61c66e91f1234942ccd114221ab094110521a9582fc9b44c8e8c51d221a4143894f22620e8e865a8238d490a51135c4508d11ce8c8598cb14229c648e924a38c628b94c44c433d3b36d9f))))
(br 201
(br 21
(br 192
(k 8 34 0x44c9b8bf2224d4658b90b74a446525153414648dd0ab48c2465c91d1ba4985f95316645c6789f1d2618618e921a2846e861a324ad311232924f4b996d16e314a696b2b650c5c9532c24645853723e4bc958e925245ca085fa0e21a648dd0cf186828598c322648c6ea161922fc8c8a1256375314fc2cc619c61366d8e70cb2762dc5c859a561ae8e865a8644c6a8c924623a6786592b19e8b8e70a72fc204658c51622e43d89f1aa2dcc315923249486911344264619b638d0f)
(br 222
(k 8 30 0xd52fc6792925617a8c94122e156858c91ba1ae8292312b216498265251962e444cd516e42c748c930c0fa659c60de2ac9593111a4ec8988897e26ea98c91ba41432d4312548c19e6589924a48c6e92613e33c42d1917e414649862d635ce355c262919b60c54948b8cb2a63546e93d26e47c94907113464828b928652450888a3a2c435d4111d222988509313a432c558c523250c4f8d50b326c64a1a1ae474869311d24952b14338c314db4b47386191318a434b69192862265988b91956ca992b1ce14a504388ad18a34450931192658988c32461629592627623cac91d1022c4688e716e354748dd42c264619b638d0f)
(k 8 29 0x2ac6591919e23444cbf26214e9d8c91ba1ae8292312b216498a093122e444659291aa2dc858e930c4143e9c61562cc8c89d96e33c4686597e3246e905064996a18598f61569181bccb24a48c6e9262324dc7490b25e45c598b717e27c679862621f4e355c23c989b617e344478c51724f49b8dd23e35c839052521728c888a3a50c5088e8d1524444b111150447488a621322f4e911319e354a989b4342b465919226434928e9262958658d738c30cdb4b47389f843a2648c41d5f0ee33c30d6712345c1623151324631867aa6226314d70cb56c2dd192da18626c89a8639c26c658c3222598618ab2464982350523226c989231ce9589286293224a8888f23a2dc6a8e91ba858989b638d0f)))
(br 135
(k 8 21 0x8588d2223a46286ba3249417259a3a24aac859a2648c48c839112324948993613e32d310ab1965f8e709936c4946a8b12222dc6d89f30c20ca18a71868b85b8b312b2ac4f88d13618cb58c32461962cc4d9311ce2c5130c5186a98494ab246498738cb22248d430cb07130c688b11ba27c678e71aa2dc74a162626db7a1421f4238530b3264284c511a2dc32c2586b1c432c9b0cb1ce27d170bf14332ca712b2c432d3113b18a61855a461362e4db0b910b26c6190d1966886189b16639c53a26c08e3)
(k 8 22 0x658ab26e19e9d93518a26c47cb712b2860fc4789f2e4469311923745f855a461962fd1312315632429d051132fc4f8cf1d26183e8d738c27c9d85ba162264d8d70d72ac3786792645c538898b71aa3a4c30c32822fc648d732c16e619c69f84fd3b36c44ca49052865049d882a52252529230c94c47482cd13186494838e9262888838d51d24c4888ab4742f42f49b96631433cd10bd2c4648b70b72e444cbf11348c32c6ba6219e3a45f8454742e444cd52762dc74899192414c36f435c6596b38c2e4db10722247c718dd10529c2dce91a21c6618508bf49442c4eccb1ae8685c91d2628c84189b1861ec53a261726db3e968e7)))
(br 115
(k 1 0 0x0)
(br 162
(k 6 19 0x246899311354145c92b23e3a44dd2523a0cb47cb711331448d1713743430cdb0bd16e2e4898cf083136618db1428c8194b318627c868ab2262829b8e942c38cc90e9126344dd)
(k 8 19 0x74956464678b71132fc44d3b10b37464883a0a22642c8b8dd48c44c8594117e414648e930c2fca18c326a2dce30dd2462ac869050c932cb695929e4ec35c65852966858918dd2524651309b2162ac5f905192618558b72465b48690519653c9d8678e91962dc6ea1626e3746a91944c26c858ab17e41464986de826cab0b31728c91309f4dc44cbf1ba3248288c91317e4f4828c922e618868b724a2946486a942344829961b86188d26a2dce355c4fc9d9b617232c284d72e227c2ccab0dd2c49186597e1d250c508b924a465310b9344434264d720e3747494114f57c5f8d133c444929311d2414c30e924a2c49491922244c618bf26c35c659131722846a8869ba3243a45b8b325e5589f1132fc2cc65917156678598ab0fa9185c9251323545b8e925e414c36f432c6b8bf16e2c4408a10b73446e8588c94c42fc858cb156678558b31ba9186585889944c8b90530c3711d1867184c8c336d2d))))))
(br 33
(br 201
(br 177
(k 7 17 0x8c8ab19653c749310c31966b8dd0cb20c464b317e17e46491a2619642d430cb1567185c9b639c4c447ccb1b648c738bf0cb35c5991916120a534839251aa9583d89b24636c6187723e32d8b0d724a8588292b23239c6a90b1b6ad8658d51724dc73a8616626c9886f14e48c73a2638d0f)
(br 192
(k 8 32 0x21a4946a87d12620c8f8711364d4468b719619e8c8c322e444a785e8b70b732c61a0a0b74ecb90858959566b8b748c11a61a62186648dd17e0b342c8ba8618617e42c9b13229c658dd44c32435c7b10e2cc5590538c4d49589b91944c528d713750c30d311721d294895a0a1569d8618a532442cdd0b71aa186898dd1569185b86298635ce34fc47c829b639c35c678bf1ba41c41865a26156748c52324ac868e70c317241c6b8c516e2ac9592360c4acdb13513630c6d92622639c6d8c3196598678444cb26c978c517a3246a89f1262fc7386196e186918b35cc1965b92b2262fc738db1aaad8258ab2464ec618db54c4445992f24639d431c61961aeac9050cb30c8e93b16e354748dd42d0f)
(br 207
(k 8 24 0x7488291120e9d865a62494868719ba14a5991908f156628d10a7166898558cb2561dc478b313744c989361362cc658a524623a5b8be0ee1aaac9b6196354598e30d64745597e0879074cc95877246298a71d24944eccb13e18c5f859a262323e84f9a21bc474c52e426c42c9f17e48c3d86f14e20c5c8cb09b2225585598a494898e335c4645291d22227c5b89924a3545f8b11a231447541137216b688e91156427d531252269d85992336c234e90c52ac2dc629c6618e7)
(br 222
(k 8 22 0x55c234c30a12c4568831564745e86197e39c6b86591350c32c5592b2cc30cdb0b319e1b6558bf0cb2847388896222252867a0e22636cd51131b627c738d11665693618614e6d9491d24a4738d71965c832cc31ae21c294cf14223c569110c358430d5b17e2565e821ca51ec4ad5321a36c73a3219623a8c90709b2cc9188e9565b4ac8e31ba23a45d0d13b36cb70e30c12ac388ad14239c5e8d11b6254c506b82653744cb324627c1ac348b716611429832a3a1043047d1962946a8c526c15c439560629ae558de14a474e905e9ae92843a2e1661d2558b112627c5b98639d0b)
(k 8 35 0x42d292be45ca493d1114c48688e97e49414a94a6e55450d0510b4ec434c91055642e5071ba20e30c3d8b717e918889070f64645c86b07e47c8b8830de23caa93b1ba29d1313126a3748287d28671835d0b29a3446a92f22e47c9e93521a3a4a78559964945b5112aa2349d835ccb17282852ab24c4648dd11d1665f88c917216a18bb91d48c32c598d744c26c8b9052164ec468c90cb2ac35ccf1d2618618b710e35ce355c47c2f9b621a35cd4851162414948710dd204508b6ac25042fd490d738c2b48894a3a41f452a32222324748e34c44dc4c92915635471a3a19e6d82dd1d21a50c5691924a3146d9729681dc5e99e14c5f8959260fc2f8870d727c3d84651342c8b8898de1ae9d8a708e9665b88591348c4ec899250bf2dc6a8e930c3a48c88f14e2dca696d2824a4559770a74ec6b9311926586196b1567186a9b69f8e7)))))
(br 153
(br 96
(k 8 28 0x68861a0a354888c5142434285310cb4ec47cdb1c63243a4718c51aa33d1d08ca0a564464c30c34c47185299218633c71a3a16630c9d8c913b32c6d8e32aa16630c6da62de8438c31b620e9d8c90b932c4758b24a38c2e53711f17c2e47d0c326caa94f1414c44c4a166430c558db19238c5092526e18633c71a3abdbb61b62dc4f92f19e24d2314f0cb15630d3b26e4c44c56d0fa3a49284d9421d252853cb9464718c909318638c9892b19e8eb3e1314646890d26e474628c91d22168389b9b61927188f90748d63061a322f4718a135c4dc464cf44c136898b116e48c6497e17e6e8e7)
(br 171
(k 8 32 0x14122217caa91f1a214a8c8d52b645c828c51724ec444890f62924454d0b941c469592261112cc8997e11d14a67a6232442cdd08c9ae91892859a322e4648ab1d2414c30c516e718869370f629ca091f16e464629311d241c3e8d514a2e48b82e4ab2fc35d3b0b144c648949ba4144ec294d7226658558b748c2044a8d12623142acb91323242e5051626185993516e50ce36f456c5593124a434434559664ac3551309b57caa937192222838dd0c34145b45b91d107284a088d192294898dd20a85844cc34ec35c5595b23e918749290c94c46b91332c4d4468a516e71b3e23e6d8e7)
(br 231
(br 162
(k 7 22 0x2229891f28642c5f90d1424dc56886a5e4a44352511724a24a85a4655447c9491114a4bca191d17a828e911120a43471a0e216555130598ad14a888599053445c9d10a618a2e456ac20ad62c929472c257d910c350426c85874a824c48b90e4f49186894236d191051c66e8e7)
(br 207
(k 7 22 0xd7166b695916d44c6a86a89b13e6183498a16630c6e9231aa2fc7d0691562c48708896238c658db18a988629123525642c5311c61f46ea760d22f46190221a44c5585710230c6a8e917a38c8d1922823a4504c51924c4588934742ac2b499102354648c3254474718db2265847486da62464a106a8ab4448e8b31c648c64905105374a50d514a17e919191ae4c46e8b323a41c7484798a5c8e7)
(br 222
(k 7 24 0x6b84795a2fc3d91714e414298b925617e6a8c524a1723548896e0de97855a460814948c8c525e4c4558d730c35c4351317ea188591341c7389891d2762ac8287d38c29e5b8c536c44c538989860d23287b1725b4828c519250426d3b0692dccb0ab1724ec6e907262344e9)
(k 8 30 0x2cc618c51ba32c565251d235c54d192924a44a41f5115843a488959276b88838e9504444b688f1ae688898cb1664ec929231429888e9c61422dc8891d1d2464a50c336c32c36c5296e5b4a18dd0cb2cc838e90a1314b90d72da53c6a95b22e414ac8c51724ec465131194c433c7b0bd2242946ba9a1562dc8d19222245c649352fc2f4898b9192838598b71d2444a0859a0a3248719b1562a65f9732aa4dc6490530c42cdd09b21641c5fa461564749a8b738c53cdb6942cc5acad98623a718749561728685fa260991113445093621c5694117a2946e8e933c26c559ae0b144c5994117235d2b052a622626197926e5b45994f1aa2dc6490532c5346794f2b241c898dd10748d0b11f1962ac719134ec53cdb664444444b321614a8c8c52861ec978b70ab3a4584449314948285c898a264ec444d732c44c989592a62e4d105ca322ac748c920a6181ec9b1569185b91d2627188f9b6bd8e7))))
(br 115
(k 1 0 0x0)
(br 162
(k 8 34 0x4148c8b724a4dc9191d1054bc5690d10d3242325094116285886959282a68c18359961ec8585f97a36c9d8e31565042f505192888828e32262e5070993a41368888e8d72ac718d126a284aa888a4a1b662852a5e41c42c8e8e348c4d54311f18638c5292923a828858a50de4a48b8810f648c5392b0a744c6185293d32c33ca11294c46da3210e74b7a24642c42d3717e1c683888a263a45550d28613630c7190711a42ca18a5252475051072222945e92b28636c74a3218664b6e2222866b94d26a264a49551422dc9e9371374949193b23a354958c525e47c26cdb2523a47188ca0e2e42fc8ca2e1114650d0cf1b62948f8c31c6475050b30a12fc6193b13235471a2618664af616e33c438659723a433c9911935c354a1067a32898538b92fc15652a2e136688828fa48c35ce319210224a5c8bd0f6264648ab1c61c66a8b125e3a4c311f0de6db3213624cdd)
(br 177
(k 6 22 0x6ba2242c2dd191724148e8bf2623246a8cf22e156748828e94dc6e84da0e20a1668e8dd2322e50d0b34ac24c838cb16644513053a761ac3d89f38c2dc6586f14e0fcdb)
(br 222
(k 7 29 0x4148c94927a5643e88914a30c9b91f15a4c49d87b1ba44c2cd07067966a189b90b1ba41d230c335430c5985b95648cbf06a98642c3d8d61aa41d2b16d11e29c558cf0ee194959412626588e8c31567486783d9862c45f8c917a20a464b910b48c26cdd4a432c3d8c315623c6b9c61aa32ca18ab166314db)
(k 8 31 0x4d9250cf2aca18d529a294538bd0d65049d8e923e2762e45f19222444c6b8bd1921bd070ab16e3d8898b32fc4649d8a11929884d9ba16626c89ab62e62fc37a560d7464469312563a423cab14e32430d0532c26c558d748c65c9d93726a7188f8b3262232619b61565047491f0e24d48c91326e314ac8b717213e8b88991a22233cbf14f4146486b90d1921f45388914a2e48b9052262fd1d10b37441d2310b222234648ab1d2414c308f16e4d4e313129e6db4a0cf35c6e8c51a21c43e9432622342ac9b0d732c2851309b15632cbf0e917e4f4718c920a6184f91d1ae29461a3216e354838cb15a3a4b914f36d990d72622c4314ab14a20442d4117a2e43e8d52b22dc2ad3b10b4dc32d0519221616e678e94742ac2e5191d2324829861366e85f8ab48c2dc3e8d71867186291f36d7b))))))))
(br 177
(k 8 23 0x718ada2645c8c9050c32769188895626e444898cb2863a435c619c6de8618e908d38c9d8c9222186918ab12327682b0227686865a5619e3a47192f20a54c45d3b1134442dcb5a4632445cab10509b44c659072322cca188c9d222635c619c6db88c88ba26166828e3119284a08b5a46324414ab66441430d231422ac8b8bf1921ae30ce3105232325435ec3250d13524a4148ca56a288c9051866d86b8ab16e47461a161d26e8e7153037a56678b724645c5590b0cb0f67488b97e4647386590b30c2e4619b621a5648294112f4744bc65a0e15a6a86b8a523a2cd11131222748498b313632c6193746432c9d8ab21630c919110b93a46ea521866db7a16624a6190b0bd4646e9130b33a4628898b915686867a3a24a2ac658c32fc7385c8cf36c2ac494db1d233c5290b11e374b76642fc9590b16e1ae294898b92563a453931192658e7125125444c30c317e2ac8990748c2cc619b6c08e343c2b)
(br 96
(k 7 23 0x1622945589b17244c6a8dd1922265f9110bd4946288596e1569188c86ba463a46491330c30c528a138c113464cb166354748dd12b2fc8885ea4a314494b70ab48c2cc898e9119414558d51926189d8c314271b7a01da326b93b1aa2ac30c8d2621969a8b918a26c47cb711944c5f84451950c30cc910b3743445f8dd23e41c8e8cf20a2ad230c514271b0219e6d8e7)
(br 171
(k 8 24 0x14a55852a322e45b88d19237442d050ab0d733c5ba3a0ab2cc5b87b21c54cbf1361312f2659bb20e3244d937166565430bf10b2ad230cb2323a4898b71372fc9d8c90d7414c313511a27c318b738c738558cf28226c948d516e68c45d4327617274867a222fc2fc65a262621666788ba564ecd1913474534888cf54c1aa49862956918e70810ca2e46291312532c6a8689d22dc8298610530c898d738dbd15b23e4c4679b624627a8290d192314688bf1d2222718718829868b86590d2e42fd070cf1c6434a10cb18629c598a12168984f8a515a102748b0a4a1d465868b52285190e31d26e8db1cea28498ab1192e46b865a8654c3e89f17e39c35ce304c9ae2e4738ab1c6598598dd11935c498e71724385f8ab48c24c6589944c494678c51ce4d85c9b620a38c6b91d1724ac5f8db13639ca70409ae26c658b91ce6889d9372524c4898cb23254c5c8d51c62dc6d8e930d81)
(br 231
(br 135
(k 7 21 0x354cb1ae44c2ad3b23a4d426cb70b3276564688dd13e8585b8cf17ea9824d1348c7386593b2266186590521644c749250e935464889a3a2e2444bd0d52e4434c513b2165b85588ea26918598bd2168c8e704c95629c329290e227c5c8b71aa61b7a0a542c444c32263546e9071d2286868618bf22625ea19071664d45c8c50d71868c99639c22e7496e18635c5c88595691b021866d8e3)
(k 8 28 0x2fc558b325e35c8e93b282374648598ab414464a11194942ac6b8bf13ead8869193142fd530b32dc2ac2ac9b48c2cc6289917a3246e84c9564942ad2322e85865874a322ac9b8c920a6181689290e41ca187d0be4ec6b9c639c42c4d8a51ba464628b90fa1c432d4f17e494374812e21664949d87b17227c589414c42e45fa2e24a2c4b888129c2cc5892f3443a4b70a1a26918e70d5156324738bf25e4dc8298616e2e4588d52324344493114a508a09110fa4c48e9c619613b44ca98ab25e88888a166a4b384c87d1c4b88810e95041c432d6729c17e26ccf3443a4b711348c2e46b8d1262928e71611322dc748d517e3145c93720a6185f8e921a4645294216e1f49891d38dbd0cb22635c858c313e352678aca5e196ad86a9112fc42d5314f2ce51c9793750c26c61a7639c3a4b71131869186a86aa229285c8d7136294a113b26230c8e8d738d9f4b430c7389a96e29cdb))
(k 8 26 0x8c9732766b85998a4d45b8b90cf44c2948d07b15645c3e8c91724386597e0cf44c9b08317e51c9783313e4dd4309b156918e70ab2323a45b8c91ce2fc829861d24945387d2842943188d38c2a68f8cf1266d8619112322d68991f0cb50cb392b1422869194d23a1862f5251ce2165b8868cb35418c469c610e26c7187d1928384dd4f36c2843e9d2de8414b314a2f46a8c91623148e8b922e27c5b8599561ae2cc74a1654c44d231ce2522ac3d89f1722dc6a9862164649291120e354748ad11e39c30cb705999639c678b11861bc4b0a12fc2fd6b0d725639ca991356c29c9f0c322650c7390716e4d8598c30b342ca192b1ac26c618f626235c9d95621635c5c8ab48d810c336c71a1e10535c294cf1623145c8d10ab26c13267a261aa5f867a2e1ae2fd2510b2dc4146a8fa2766d85f8ab48c2fc6b9c632448c4c4ab1254646490516e36c718e930c42c719ba39d45)))))))
(br 153
(br 115
(k 1 0 0x0)
(br 210
(k 8 22 0x232679662846a86a9112c45b8508b3314828dd0ab3244ec6b8c51a26184d89526223c5087d0ba35c5693b20e5f8838b3186314749722622262fd110e2344418d70b75cc85874a6e284225251112cc648a0a0a6586291d262718a788f36c1028593b0cb414838dd1a21a286868a9223e5888ea261baac9251251d21d44a89b1a227c5984119241c918b14c42dc5289697a30c8c929196504408d51924149185b8a520a325070cb34474a2221a508478891ae294509c618647ca788f36c2b0a10d711d2accf0f62945c9171aa2325b8898cf4ec2ccbf0cf1112c5311923742cc55a46414444264d71a22fc898d51723242e50530c2945c8c31ae44ccb0c516e4c4e30c336d57)
(br 207
(br 96
(k 6 14 0x2945c8689862ac628e91c61964ed070c31d22c456a1617230cdb0b114330c718cb35c46467a2609a936898cb1925f8dd)
(k 8 26 0x88a8633c9295f2522ac5e93b23a1962ac8d2824ac9a8e90b3414918829111d26189a9c627e2cc618e31ba3a49495f0cb4348e8ab2dc4d43a51d12a26c6890d3143546193b36c5846191112944ca784794e2f44f8619291ec2cd310e94746da321062cc648cb0ca2765b91d0b121c195230ae23a4a4c314a2ac26c528c35040ec6886ba822c4530d11ba408b091135423a8c9075c50b0d71111a26193b1d22b4898829622842dc6ba1a166988a70a532426449a3a0c34648e9491d2564988d72e46e88588c9864dc3d8dd1aa4952306193644c9d92b1665f87490516e558688a715a4ec8e8a51d2375350a126262858931222718618b918a6d89208d4445388591e2dc4dce920e354508c922e15623a5ba1a3744645b8ab11e4ac838ad2fc30d050b31ae30c988e92e4464a08b6a6235c899962864d4e30c336d57))
(br 204
(k 8 23 0x21cc30bf156598bd26a325111d24ac27d1725219630d0505c91d26c6a8c92562350d0d710533d071ba16630d230dd38c4a427cb93362ac8691d1c621a508c90c31665f8dd10723e9188f90d57cb709b0632ac879430ab59c958a112d45c6ea2622e47c8e8e91a2434c512328a11e988b90fa53cdb09599e2cca98bd0cb294628b712914a6185986098632cb90b320e494568e92c29b88386193644c4989f25640898a1a0fa6da3223226e232379251564acd70cb2dcb89050b7344438b114d1562dd0d1054ec2942ccd741c35c41ccf44c4ec9b9d23750b)
(br 213
(k 7 22 0x35432d0511d30c9a867abe494508e911341c1c48310d10d5b4d71921324148b8d51d23246311720a71871a4637419e898c31962f4a49292fc2b447cb923a23a8693b1d2374b71612624948698a2760be619231426d81869488f4448285291714e284a990532c30c599721968388ea6e4ac26c958bd44c4c50d1b68c8294ab12d2dca087d1aa3248293b08cac2494c311922621a558bd16e5049d8870f6474918c920a30ccf1d23750b)
(br 222
(k 8 28 0xb14b457d3114a4dc6a8b917a47c8b88898620a9784da521aa958c90d14d46e92315f3a45085f923166222619072da2f52510d1d24c46490508d11e4c4bf47430c9d9c623a262928c11423448698a20e2948b8a09962ac508c52a614a8891d1d22da295610e94a432c9da1a37430c559c65b89b86297221e6192336c26c628294c115a1944fa525844a4bd10509b30c6597215a2b8a109b0cf14a619022561ae658c32269b865a1a36d1916117a30c60852a6e554b891d2821867485996e2aa9190519235444c528d71928388e9131ae3250d10d2042acc50b316e688689623750b)
(k 8 24 0x3448691313b57cb592f2da3146e9071232be6b88393538c4b48b9d2222136598512524ac89a321aa33c8292526e3a4868d71c64ad4307d0a528498822a22254b685ca0a324464b30b75042e4888b33444a5371ae314cb1252323a4b0959256204a08dd1a22c50b0c31726d8648c524a1ae388811422c468892a7611e988a51252e46e8618b144c2dd2b1192562acad0cf3540ca888b9192294988a114e504cb0d52262e5070a51862b42b8d519e14a43c87172748a08a1222718618b936c2b0b91864648e87d192216528c51d226230cdb0c338c32c618a135c23471a2619e0d26a8b119235cbf093374c1)))))))
(br 177
(br 96
(k 7 16 0x23a4dc6490d2321726d8719072325f8889ae2863249b8e313744c6d8d70db22e42c89a4623238c919171725fb5616626e618ab1b682844d2321a4dc7492508598632d190cf1aa5085c8bd1624ec558a541445ce313136d9f12525630c868cb18a42ca08559d218642c89a321a22ac85a0a1726d8e36046e8e7)
(br 21
(br 210
(k 1 0 0x0)
(br 135
(k 8 25 0x9d88e9d242c2cd2b17e2268688394d4944453110b17e918e711116627ca990b30c4ec619b645c2cc5c92b0cb20c498bf1ae45c7384092930c564a0ad62c418cab0e7166af8838ab252918354c354c50c6296d23239d130d718621c7491d1ba27c58a1616630cdb6f444c5992312f32c5b843a76286b389f22e226a98355054ac2dcaf8bd3a425289a1a26e4344c4e925648c8d11325639d190b714a4445e8e91ba2c50b09b1862ac658e9142628988c336d9909a82f9368991916e39c2b89309b4ec4388f0b71bc32c830ab48c2dc4fd3b30c30c919135ac2ac4d93e11e8b89193b11ea98344c31d2434738f620a39c92a5611e2ac408d513e374748b142c48c619b6c08e3)
(k 8 23 0x20e1aa868e91134444ad191921ae3a49b9861664ac68a0a1ae314e313136c47461a1628248c8b8cf1d244464864a1a36c48d0b12b14a30c6d9171c64750505c9962fc47cd713636d190cf196282719111864aca18e90cf4346d865852a5630c718db26a82832d0721a45c898db1428c8888ad2c23a44091d18a85861992de8af8bf22e4346d9410db44441d0b22623e4ac8590726e2fc9891327a36c50a3227a30cc90588d14449a92f142314838d548dab10b1ae2225990714e354134cb0cb33c8b88ca2623a5f85e8c34dc4448295626e748a11920b14145c9552322850d07d18a718619b6cca8a1d26e8e7)))
(k 8 28 0x8290711a314648dd26e4a45f8e72864bc6a8949962849d8e924a47455873a2e0cf2fc8c8dd1ce898888cb4342dc629c610d4146491913e2b4628dd1ce858918c31ae2ac898e91ba20e5f8898b34342ac648bf32c2cc47cc324a4c4538ab17e44c6b8cf1131a2889291ba1ba7488890b4345048c8bf32dbd15f2823a42dc50cc34646b86196620e42d051ba2162dc9793b1aa91b560c335c988b92262fc42d1d2764a4558dd0dd3a442d0d0c92322fccb67c2ac4f8c538c73a7e24a4c4618b936c26c9592317a23435cab2be374869131d211e6d91d1ce2fc3a44a50523a30c6e96e19644c958db1ae39d1913126a3246d98a38c15a6b8c51a23a46e8b142d0f)))
(br 115
(k 1 0 0x0)
(k 8 25 0xf6919132563a4568cb17a226b69350d728450ce311d50426cdb13521a558469921922fc588a523a57c718db17a2ac5c8e910e31895897a0e4ec748619b638c6496e23a41c868a11b66285590d1924145888115a8584f86f10b62c4d96b2b6764838cb0a62fc29c4da2617235c4089b4dc4153d09f48c508db4643a4dd0b312f30c658db0e91b69a8649231b6415170b9276474528e92dc17a618b738c5551313720e38c868a11b6628658ab192294618ad1d285845cbd18648c838a0881294a785ca6214a3449b99e285190e93755712b26e434b587b162226558b72824ecaf8c91ba13b44d2312b19e828678cb2263749da1622610eaa917282324af88ca0a42c749860f64ec5583e992294e31532466da7e196354648bf1132ac9a89f0d12dc2fc55a7626e2aca18b31072fc8b99e262af86b8b348c314868d124a1f44094123a2dc6ea16262494b09532523248c8a5172414c30c326a284e30c336d2d)))))))
(br 51
(br 99
(br 153
(br 115
(k 1 0 0x0)
(br 95
(k 3 4 0x9b0f60f6658b3)
(br 110
(k 1 1 0x12b)
(br 162
(k 6 12 0x11911928441cb31c636c234c313119e554919561065c861a1a2923445390717a0ca5c8e31aa828588d544c2dcc9)
(br 27
(k 8 23 0x38c2644694e35c35cb126220e6284d92a1828c88909b1f42ac9f0ab136414b30b11ae38c6d95a0e91c68e8c51ae5086a9051561bc6194a21a41cc909b16e3144389314e16e6583e9d236c71853a2611a5689f166119136609231662c46787d14a35ca10d123a828898c307735c4d8cf14a55883992de88e8e92762b4528d120e11a988712863144ac61a162be50d730bd1566b89290d28432c6d90b16641464a3223229c4fcab28e53ca191f44c44c17d0b24641c8c8c914a4146da6ed58528859364ac6a8892462cc5087d19e0fa8b86ba2611144c6a8b319e3a49190e142718db11d324465050a51ae29c9286f156354748c91c661b3213e21c528b315626c6d86291342c2cc418be15638c658d1232284d70d711a20c508d51d2a08528e32e633c9196e2166490510d1a24bc5b8d51d232471986d28194c314a2f44f8b11b644cb9)
(k 8 28 0x32d1d09b2b45395913233c4f8bd20e314588d11722328985c8cb24c42cb313b1728285389b1062f44fa6e216918829c636c4ec8986f25e33c4f95621a6484648d1724ec43d130de38c648ab1aa3a4c31231862c44687110647c478e322650c60861a3224a509071966b8314cb13616e5c91319e2f443d0b10b2cc2765ca0a28e1aa4d88323e2f44fa6e2169188e9c636c44c5288790e4bc538438a61bc4f92319e5583e8a53244c48e885a261bc648ab27638c6a8e930c38c5590b14344c5c95521a4dc234c10c3464494a120e32cd776c4ac504418db26c6788f13e22420d190b71bc26c7111944c20d3111150c2dca50a5136318828d142c24c619ae1b6628528d719620a538d513227c628bd1c61aa988e90cb1c65691a1aa1aa33c58a3a24c5c88c94a3a4718d728443c8e8989362cca09051d24bc2ccc3065a166b885a4615a4f8cf2ac24c52907325bd))))))
(br 189
(br 135
(k 6 17 0x8992b24626c26ca188f14e44c958e72cc26c898d624637823cb32264991706ba4a4445b8c51a23746aa162262e4a685f0f635c98907112658db1c616611a4d89d9324dc6d8e3226354c3)
(br 150
(k 7 18 0x10508d1369191728643433c4d8931ae374628e744c284568b71aa4948889f1372ac94917282858739721ae2ac204870fa2e4598b711e47c5f88932c414e31b622250c9292326244c6786f0d12dc6a8e913e38c8c8b919239cc3)
(br 115
(k 1 0 0x0)
(br 162
(k 6 17 0x1292ac2351122633ca7891a3e24633c6d86f18a2f5071132948b90d0bd18636d191132fc2fcc90a117e5c8a08b714d32c434ab186354888db1c6828dd)
(k 8 26 0x22619e8e9111a21bc948b928236c474ab12345c2ac5094a2be6187199217e868528bd19e20e6494f17e44c65a3214a232618ab23e36c678e341448c3a4ab20e222528690fa1566191706f44c868294c319e8c8618cf156c58869131864ac978a51ae2ad951115b457c6d90d25e4ac5590b226ac888937106a786d8a12e4354bf10b15613b57ccb2fe1ae6894f13e2fc6790723e36c71a0a18664b7a13e2165086b97e26c5c9411b6216558a0a2e29433cc30e33242fd0d10b10b30c648bf22632d190a71622e45b90713620c4f8cf22248cac90d17e232618ab23e38c6da0a0c842d2f20e5fc5285f19627c678db1c61ae61841d1d20c4349b0e323c4748ca3e1ae4aca393b142b689592f56447d130a126e20c71a9e20e648509721133547197e276246558c31b638d0560444cdd)))))
(br 201
(br 21
(br 135
(k 7 21 0x468c3136186a189db762dc5985bab622662873a3223c4148994332c41c91926276a98918f6166414739234ac35c5ad1d27630c889591ba858619230d544c30d432a62dc5995b15b46462873a5614a2cc8388f11235ca19960b74ac918cf1ba41c599261562cc6587d18a344618dd42dbd0cb1364d46184ca86336918c52325ac5984953521a4a48c8e744c48d531231ec41465a5615647435cc318a3546593b13e3750b6046d8e3)
(k 8 22 0x1ae44c8b8871134dc9490d1b642c3a4c319220e5285f97225642c9a91f1c636d051133742cc898c31962fc6da321861568e861a3220ea09731135b42ad311235542dd4f27614a648bf1112324ac659071426b8508bf2e430c9590b1c636d051bade8bb88724630c285191374c448d550cf53c48d3b1920c3464a507d2fc30c2ad1117a41c509ae1422fcb90c325642c9a91f1b638d051bac08558c3119414888c91ba13691865a3e246232618dd1aa89855913222868558cb22630c2acb31923750b0b323a3444d8d72aa494889051921a2918dd23e2322c46e8d544c2ac8991143421a5584799617c898c31192cc648dd42dbd09b0d532c748a1192374838a19661ba3148ca261562cc64a1a15614a4989b96630c48d131923750b60432ce31b6ab8e7))
(k 7 20 0x10d24a4646e8c917e47c8895316630c918618c544c2cd4310509b2ac24d23282464468c918644c6ea1639c26c658bf20a464464b32a64d4619231232322fd130cb50c2cc48d131863446ea1639d3f0c30934ac4d9230c31d2355130e750c2cc8e93120e2242f8d72266586593b0ab35c829110de222918d11863750b43c32ce313117239cdb))
(br 45
(br 213
(k 7 21 0xa121630c495192e635c4dd130c350c27cbf113374648958ab21644d2313b26a718db08714a29c61891956226a789f1362468f87191e1c630c6f119434284b90c319636c558e32168288294f186494688831426b8c909f2fc6ea8a0d742c4acb116e2f4418cf1663a45c4989134646e8c91132fc42d050cb2e42cc5c8b71ba918829c636c50c5992516e3245c8e322e35474986968e7)
(br 159
(k 8 20 0x15b4d4c592b09b464b593b16e24644c749172766188998a27648c7b0b732c48c658931863750b05fa2648c26d431132865989493b5ac9586a9961d230c738c92464146e96e1d244cc50cf1ce3245e95309b30d190e72462b2618ab1ba1ec65a16de8af9352fe584929070c626c48d43088a865986193b5ac47489a5632c2cc2cd232863a46e96e1d244cc50ad98633c4a87b19645c6290717a39c64a321a22ac6e87b19630c82a16c086b8ad986718db)
(br 135
(k 8 20 0x618359562cc958738c312357c9b0d532c32cafa52286ad8658e91865b8958cb12a2e4648e74642b4688dd1968584ecc314348c8992b08d13b18d3508d136c486a9960e294898ab613632c618e746432c918dd1865b85684d9a237465a16d284d94311a30c74861a2211a3d88299656c32c749231ba30cb712b1962545c8c91ce8c8474d70f637465a16cc89d873a5632c748a1a2619eb69610cb1d28885c9071925dc738cf46415a6b87b1ba32d0b0a715626c444c30c632d316042cc5b8e7216374c51c636c2cc538ab08e2fc5c8ad2321861ce899361aa658619432c44ec9196e2462526191925632c7112b19644cc511d18633c9d8c51ba32d0b1b638d9f)
(k 8 24 0x2862229192b23256c44d1d26e47c8285fa7620a44c5f8c91ba3886191945c26c49a0e38c354cb1b614944c8e95327639c6ea1621650c718db2765b85c8d713639c6e98a136186978d51963a450d250cb47c718748e30e257d170e3196838898cb1ce30d1912b23e4bc918ab0de3747196e1322345e8ab3146d84986b98639c5587b19e37465a16db8598e313627c558c323e1ae4186199e2468984d8ab53c464918de2525c8a193723c27cbf12319e23c4f8a722e2fc4990d0b34ac858ab1b638d050bf3242dcdd1ce10d2ac8b8a71b632c7186b98619e3289785e1c62f91309b24641850a9e17a2948f0832e4444658c321636c71a0a19636d1f1922fc6e8e76dd45))))
(br 115
(k 1 0 0x0)
(br 109
(k 1 1 0x105)
(br 113
(k 3 6 0x9d8bf28232c64905)
(br 162
(k 5 15 0x256918ab11941c8b93721a0b94ac61a0a31433d4314218a494869050a54643e892986858659132fc648dd)
(k 8 24 0x18642c8889b1062165593720e21686861a9e2e49d85c8c3216828c911337432c8997e12330c598bf1564346593509b50432c55a2e3246e865a0a17a2ac978cf13e2dc2f8c30d72cc9d9411923750b06aa26434658c326a1d2a088c92345c648dd0c34142f4294ab25e33c4f8b70be30c35c9b9664eca08c91ba85b7aab8a1882a4619e958e91ba47c83895a321966286a93611a30c67867a6a4dc5589b23e2fc9194318a375130ad1421325594127630c92865a323246ea16226222618831923745f8cb12518626c9793d26e374ab1311a414a8595b3124f48b91f16e3749aa46262959490fa50444d2917213635c888c341432c618598d70d730d0b1724ac8c943434284e914d22235474a3ade84ecd711144c6594310b30c444a50a54d450888a3a3a492861a321963e86591331447cb70931663745f8834ac2b46597222630c9b0dd2d)))))))))
(br 90
(br 153
(br 109
(k 1 0 0x0)
(br 113
(k 3 4 0x11309930c5b905)
(br 115
(k 1 0 0x0)
(br 162
(k 7 28 0x418592c21bc9a9ae4643d88ca2647c4f8d10bd26c4649b9863248b8c514e3745c8478c315a5f88c92617e8286e8629865b85f9aa1261ae67a0e23e374e9071111464294d111958447d7117d50c838d527a52426c6aa623a4204538ab26e5348e8d5494584a09310e217ca48ad12a2fc8388910447447519284cb)
(br 207
(k 7 25 0x559ae4741f4a517a1ae4d8a120e45c6e8679a211a498c50933242acb10cf10e6a84da76196434a713e23242caa8a517a18c4f9591ba48c6896e3a432c8ea0a07732c8e8a713e3546b97222619e598b72465f8438890f62dc978b323a1442949316d2644348d09920435cb115631432d4111d1664f862ab23a4c3)
(k 8 32 0x434899431534649b8510d65543b88e9922228392f23e4ec464a713e226628b117a19626c4f9430be5549e8ad2dcac8889a2374748678ab1662f49d92f13e2dd250b32221bc508ad20e54c9793b2262ac678cb262614a187d14a464539ae26e24c8393b2622ad2304da1a828478951422048b8710c63149191314e27c6a8b32e432c3d8b32fc24c1bc87936172528528879366b838a5e2c435c9907d27c2e4c50812dc2c4988891965f84d8b91962944c9aa3a4c30ab0b13048387b1aa1f4648434d72262acb316e45c628989ba27c538528509112828e96d2921f41bd311291566b8c932c42c6e9072764c455a463a432c4a93d2324ac919591668288e8d51ae5c844c9b16648cbf10d246294878cf17e1ec5c889166144978869320ca1365c926132408598651725584096e2764749f10d2c4628e930dbd))))))
(br 189
(br 109
(k 1 0 0x0)
(br 162
(k 7 22 0x35c1ecc314229c498d118a4346e862a5639c9b91711e2b46a8e90d520a33ca397312b50c20d171262cc6195326e6586b859a56204468c51aa4ec54ccb41c4449d91d1d20bf30c4ca4a232478afa1a1869b94322e3146e8e744c2228c959252254a084a9d227ca48c50d72b433ca11375c430cb11ba39d0b08d1862dce3)
(br 135
(k 8 22 0x6e8b319e24c44d0d1722fc5046b9111aa2e4c31ce19e11e6b92b26228624c618e94ec33c6a98b11e4dd1320e658a09592523a48c895a624944c51d1434445ad5f0ab48c4c49d9232b237455a6a1926288c8cf17e35c598e7246508958cb34430c9daa623a354618b11d239d1311116e354ac92b2e2314688b11ba3a50b6f4444868e923253c98886a5624c738529311921f45993718635ccb0c34744746a8a89862c4748e744c4dc5592916254c8889f1a2166628dd16e35474a16cf88891925639c748618b34342944ad311921f45993718635ccb10d12648c59a3a23a26a6a8b11d239d131252564dc619291aa37474a16c08e3)
(br 168
(k 8 23 0x41d3b0be47c749431ba26c9292326e1ba8989f17e25e5989190b19650c899ae1664346e95524a9887497226e54c26d4312f4ec434b115624a8589f1193a4c31ce0cb35c30cb32262b294889b2a2529d88b9563a4494225954444648991116e4d4ac93b1424f4748d5156374a50cb22635c599721aa434478a525244c55a3a1aa32c8c9254c473b3e16621a678b71ba4dc435050b324c5c88697e18a44c2cd111d235426d0d13b24cc31ce26a49430cbf23a3249b88f90d2a62fcaf9370d241c5ca321362ac4aa0a65b02186374e3)
(k 8 23 0xcf23a5ccc1855a4650c4d8e91314943a52911d5645b8658ab2469d88b8871ba4989593b28648d050d71aa2ccb917e17e32c59a260cb4648993d22e50cbf88997e2326790530c42c6586b9664444ece913b43432c9311f1ae48c32cb354c32d430a51ba8b86591d41435c6a8b32e42e4bf1231ae2cd130d713744c978e928627c628b709f2fc27d0519e61b7a2925044d9111d24644ed0d1412463a4acaa610b32c930cb50c4748c8dd45c4346e8e94a40be6591f19e828828b32e42e4bf12519635c59a2611d26c8c8b316235c558a519e27c828e930d810c3226718e7)))))
(br 201
(br 109
(k 1 0 0x0)
(br 113
(k 3 5 0x1131864d455905)
(br 21
(br 135
(k 7 19 0x1430d71ba41c8f9174eca98b331626cb58e716e48c30c558c513639c59a261362cc738b74ac35c494ab126354619191d23750b0cb1362cc6b88713e2dc2946298622e8e8adaa6196558e70c35ac30d2312521a4646289b2562cc73a2619635c888c51a22c4748dd42dbd06ba762a632cc32560b94ad050c35ac8e92311d0d54948394910e2c47491904e4ac598e744c32c35d37252354748dd42d81)
(k 8 20 0xcb1ae26c3d8dd16623a4ecab2461668988c8d51665c89da621665f8378d50d74445f8b713e3a4c30cb1ae26c4496d2b21ec6e86b9661663a4ab2462322cd131191aa2ccb90d54c432cbf15316e57c978cf17e27c74986de8558b319e23ca78a72862e4988932262fc4bc5b8d51723a4c311923a44c42d492c23a435d2917e3443553132d8112b10d2cc67855a462e44993117e1ae2164f92f19e2dc5f9862264948e9352625548391f1562fc9b8c91174141bc5595f19e50d0b32c4bc858afa1a17a9b8e925645ca091d14f10d474898b9464494aa95623a6488b89520e14a8ca0a2764ad311ba13e2524d8d11262e46a91f1ba91b02a88e7))
(br 135
(k 7 13 0x55a5639cb585296e30c9186a8c31d239d130ab25649865917226a18949372a634454cc51ba35474a1618648c9586a8e944c30d5328639c4742acb91362246b85b986324cb0b924630c9312b26e4a45095318a3446a8dd1d285b7a2562ac8892312330ca18e704d8c32269d92b19250ccb05ba7630c918b11ba49892861a6e54c9d9052223546e8e942d81)
(k 8 20 0x598ab35c5c91d26248c8986a97e414498898bf0be1dc4f8b31d224c8b98620e4ac378cf1ae2cc618bf0bf44c8f8e91292324c52532c33c314d716e26c44d2317224c988bf09b17e2cc628e922e24cc311725644c598ab31e324a694126e41c82835c8f42ccb0cb10b30ca989316623c559051aa4ec3748c96d3a430c6b91122e44d0d10d1ae2fc598ab18a5c84350528246455a3a19298b3e26e1ae5584d96e33c44d2317224c988bf10d09b42c898e922e618b593b2565fc9895b23e19ea18bf22665b02a88598d71361aa5f89310d226354859171d26188890b252324a09171312522e486a3241c6b9969f8e7)))))
(br 135
(k 1 0 0x0)
(br 171
(k 6 20 0x1ae16648ccf25627c6a89316e29c2f87d17226c898bf1132a62cc5f89f22e6186788ea5650c474830be57c5f9072262169b85ba3e6588291338c738db)
(br 162
(br 45
(k 8 26 0x17ccb16644cad9072621668f85ca461862ac508a710e494568bd35c32c2f9071664786b8c324642c558b12762dccf10d37432c598c323e4ec4f9234dc2ac3749b19e2cc62891a4a1ae32c8b90d1022846489546444ca713e2863a46e96e1ae9d86e92613635c9789f30c4648691320e4c46e9234ddb71ce19630cbf030c894445888d2da4d4628a1143226505190ab1663744c8c51422e4478ad1aa41c444898a132c32c898bf1058112317f30d5308111950494a561362544f8a72e2284588e224a7488290b5244bc9d92b1d2415610cb22641c5392517e414498d717239cd111124a22239d434c53f0c338c6d832d2b1920c620c6ba1624c4bcc30a51868b88891944c226658bb9664bcaf8ab1864ec5899e37432c6197e39c2cc21cd715647c5b8e71ba918619c636dab)
(k 6 21 0x558b3113216374cf0cf16649859a6e2e42ccbf0c524a354748b717e26cc3032a222aca68d52da5c45096129220a949371372569888994e47ca08e932c234618b738c738db))
(k 8 27 0x23a0be6b8cb23e2cc35d0711e2e46e93108f0ee375130c31aa4349d8ab1ba6786591d2762ad050cb2564ecbf1ce16e20a434c313e47c6e8a710d2cc3748f0b103b30c6e90714e8986a9071ae434688dd33c32c4dcc3192355310d518629c629720c344cbf1cedb8468c338c6d83555516e35c6e9051261772cc658dd33c24c9193b1ae26c6290b1d2618658c92823748292321629ca989f16e4ec4986b8cb166374cf09b13254c4989f2762dc5c8c51d261b7a1862468990b20e3a46e8859134642cc2cd0520e42c5393b12644d2b67c32c6190b2269b87493721a57c948749aa50467888a462dc8b8c91ba24682889a321a2534978c51d237483a1617a2dc748d724a2e54360432c6197e39c44c6191d20a48c5589338c2dc20cc320e2cc479732623749b8619ae24c538658e92ac54c9d99e1d242c8c8a72864346e93744c44c6197e18644c8b90b16e375230c30fa718e76ac6da7e2d96f)))))))
(br 153
(k 7 29 0x239964144f8bd4642e4b70cb42c32d2b11a33c32cab0cb47c47d3b24a2b44445b89f28233cd12b226e6288f8b91362ace911d48c2e467a0e17230c989b61867187190b10b33c5888f1426b8679291c647c4c8b11aa2ad1303ea1a6e82ac9b23217c648cb19e27c918b31ae5f8e7)
(br 21
(br 222
(k 1 0 0x0)
(br 159
(k 8 21 0x598a11862ac9b89b9ae1aa8984a4d719e9186599236c35c619c627644c558e918a50c30ccb0d528432d0705699e3a45ba161562cc4ecc33246d86b8c338d9306593638c958d72fc42c47cc919e38c6d8b71362e4aa85c97e53c6b88f8e31ae45c6d937216918858c326244c6da3224642c8f8db29e828658c31062ac30d05119156678d70d148c23d130ab21627c91a6e36c48c559c61962ac718b92fdab0689862ac598cf0ab3a48384689d906284d711332c50cbf1194c430cc91b61ae30c5f9c6196284618ab0d74dc435130cb2fc42cc90d1226918db10728671b5611942c8994317223a9193b0bd1426b8918de16642d050cb3244ec6597e36c3245f8ab38d8116ddb0c30ab4146493b22648c48cd70c917c508d509b1ae9b88f1232be678558cb1725f8db0d738c42c8c92b1962842ccc917e11d4dd130d11ae2846a93b48c6d86b9c62d86e20a6e8e7)
(k 8 24 0x6b85993e8591710623c8f94f1721969587490533ca188ba6223e6486b89b156918559ba1665f88c8bf1ba898e310536c4142b9190fa26e918a107d23c30cd510238c434ab05598633c5e8b71d24386188d1c63a4689130b42fc8c91d4c436c2ac812e41a2619051563a4a51431c630cc91053757b06f13245c3e8a716e3545f8b9192374828688a723e2e43799626e27c898b30be5fca192f1926189e9c61362849e9352b24c49d9371aa2ac4654110d3746489da0a48c4ec42d2b1ba48c931432461bc9793b14145c4f8e91926189e9c6c98c99b61c635c558bf29e29c688559865048b86d8cf43433c6b8831862fd190599ae475050e30cb30cc91053757b76c1b8e7)))
(br 159
(k 7 18 0xd521641c888db1c643414e618b91b62dd1909f19e4645b97e18638cc90c328653cac9071b642d0511721614a899231b638c2fcd70e323a618658c30c344c6d8a14642528ca622465f53b10b2be48c4399212b35c9d91717e53c5590b415b70c920a41c749250b92168c92311944c4ec6597e36c30ce31051422fc898e319e6bb0211930c508cb1561ae9b886a261965f8859921ae33c4f86f23e4dd231b60fa71b562166e8e7)
(br 189
(br 168
(k 7 21 0xe317230c5294f156474989170b32164dc61a262265085fa1a1261bc439250fa26c1bcc317229c598bd1b62fd190529ae2c44f91d16e2fc4dcb31565646da0a20e30c7199220a6e8a990d0db4dc4dc869ae20a2ac6511d564415610ad1d294867a261564784d97e1866a85f9c6186234718e91a244c2d1231294646d8d74c41b66a97219e1a26191f16e2e49b8ab1d2528838c31c6648829bac08e7)
(k 8 23 0x29d1d1862e4919131661725f8b718a2ac7482acbf19e2dd0d1b638c32c32d0b15a44c598e31422fcd70e919e4644d8b924a232988b316e2866492317e4442c5131b638c196468ab20a3247198618633c988b911e1364690d24a38c508bf35ddb0b717235ca793714a3445091d0de1d25585594e1c6a085ca2e1ae44c719862228686b8469861945e8b917e8c8658a71561966191f1b68288e8c3325bd033ccb4645e8d516e30c55861a6e4ec6d8e32261721066191316638c55a4623a4d56d1252be4ac9488f25eac85c937142a78658a715630c6da0a11348c658e32322cc4f92b2fc32c869071c664b0217e6e8e7))
(k 7 22 0x6a91909f30c558bd1d21ae88850cd72465649da0a324414dd0cf1965f8899070b7344628b91aa45c74888a1a19e658434c3196564294d14144c49d92b15644d5519220a6e82c5132fdb71ce17e4f4e31b61721966b8b30fa21c2ac9b262444898c91ba16644cbf11f2dc44d2311920a3248998623235c5e93717e2e46a8c91ba1ae828b70ab48c27682923172324c354430c899c62626d8e764cb79ab)))))))
(br 87
(br 153
(br 115
(k 1 0 0x0)
(br 96
(k 7 28 0x8589299e2f4598a51623145b91f2764bc6a9071c64f44dd3124636c5b5351d250438c8588d4444751712912b474839920ab354bf0cb14330c4a4e914e35c89894ac248c505371661d25e8650575b4478858b33244dca117e36c5ca32252186868b117a5046a8a717229a8e8ab1b64ec4d8bf1294acac90709b33c344b74141d4dd)
(br 36
(k 8 29 0x88a32504878a72c254c8e8ab18a2e46a9170a794533c558a53a42dd0d085a32aa8838ab4dc24c6b1921ec45c5597e414156678108b71320cc7b0ea26c378b903319e83846a6219e1d8899a21421f42c906136228478d60ee1d4358a614a4a89294e0ab0ca679312c22e48912520e6299612a29ca684997e0e432c890953a4928d50c621c4c8b70953144f9861864444a89914a3244793718a2e4b311337435c598c322e3546e861a3e918839111025048293b38c286989232322ccdb)
(br 231
(k 8 28 0x3899e0ca4c8c914229c40856d112fc2644a8c617e6a88f0cf42c4689b1562dc628a29d21662f45088315623c589ae2e430c598a715635ca509b18621e748d74c444cdd19b2162dc42d7321e336a98bf10b44c9ba0e0ee4445c96d1aa2ac8f90d0c34c44352f0a51426b867a56222748444949369288f8cf20e82820c928d74ad7708d54c234294e924a50c8389b192a7821ccf20e54cb71251d214cd09c72e25442652d1532246a90d05f4c45ca3a0e25f8a188d23a2ac868e926233c4752f0d68b8388cf0ae2944796610d45c5050b314cb03290718aa287b2524ec42c8122e3745c8d5156918659072222043e94123e4145986b2767189a8e317a2e45b9192462ccdb)
(br 204
(k 7 26 0x12511147c4c4db20a2948e8b924611e6b84d96616e3446b93718c2dc679d2166838829c60cb2dc598c31b68684449b2524dc8ba261c641c5c9431d22546898a0d132c4952b23a3145b95313e1a24991720a1a2618e942c196528679a21f48f8a713e30c5e89b19222466d07246314b086196619630d370ad142868b912336c32cd70b9142898bf4643a4dd)
(br 207
(k 7 25 0xa08c922235c588d117220ea185091d29433d3108d2ac3188997e136598688bf4d442cc509b15645c4996e1aeac8dd0b7107142678dd3a43a42945b99629c4f96119254c478679661966b894a264dc5c8bf4641ae858b748c264648ab11a2f45b8b117e5346a92514e564628e930c2f4e31311c65844a8b3172464db)
(br 213
(k 7 20 0xc51d220e65a3230c6d8d715614538c8e8d748c4a4749231428b8b087d22238c499591b6a78839721b62ad3b08d18689888a1a14241c4497e189464889591626482dc2dd0732c558db0751b65988699e38d050c909b32c558c311750c718c51d218a928db4c43a4dd)
(k 8 29 0x953a44d88918641c82840a3211e68856a1a12a588bd1261965384798a2e442cd713120e22467861a32328679661666d85993720e26c94a4618a7185b88699e35cac8b10c626c918b31b638ca11a318a2dc8388696624cc910521a36c918c51ae3a4719561c66e86a91125232c4d9472764146e9072fc252888a69b648c598b91113447189aa2624697887a1a2625f8929593142848ba86286444c91111c6838858cf20e748a692315941c6788d14a38d050b3185186659170bd3a4478659ae2fc5c8db4643a4dd7244445f8d124a2e4508d511e2b46d88d1ba38c6286890b17e38d070c915a234989431b61aa618a0ada11a8e892a6a464284d108d262464a50d52e4324c511135ccb071132234588ad18a2f45c9071b638c6e96e156584a28dd3a569))))))))
(br 213
(br 36
(k 7 23 0x5f92f20e1312fd132524dc9589ba3a4d42dc59862a3a4f49a93148c64891a2e166a08a091138c4acdb0953a419e65885a0e2cc6194d2b22ac9a8db1c6828749ba1174c44099124a2dc8692b23e23e689772c2414839370a542c42d4127a23a5082cd1112a494958a115a45d231b68c8e7)
(k 8 30 0x354b08b12624a44990d4acbe92f24a2fc20a9798614330d3b26a3142fc4990545c45c8d12b22e50895a6e374558418cf1962849e8bf1322c4558d526e375130cb12a28492865a1a5345e88c95a24c628b11d2858e70389262ac5089926a234628ad1ce1865b8d548c3743552325e4ece30a196623e618a1a562869785fa763145b85f9363a46e8e726e2465585cc465112465a91d1422ac5f93721a37473a26226444658d516e41491a0e0cf44c5292f16e5dc838391132b449832986534588bd282156748510be3243d8c51ce1ae91a1626e48c9d9c6e789294d1c66d857cc30c34343250b0cb4ac9b85e8cf26a50d131112945981ed1141c41c35d0b2263149493522e91883a8228241ce31b62627488e91f14142c2fcc315636c9a8e341444c8b8598e230c24d0b196324508b727a2d656c5c8c92562dc8591748c6d8e946438c749ba39c2b))
(br 177
(br 135
(k 8 26 0x25650c4bcd723a5644389f1ce45c9d85f9562864949898623232d771311926286792b26c6e865a0e16630d231071864349312313b30d5313521a4a48c8e744c156285252322649d8d51863a50b1352766d82cccf10d4ac5590b14e35c6890522207604d294678c620c598bf28629ccb0b315635d231ce21a4c49190b30c4ecdb1231662fc6b8db23239c62972158858c312b2cc508e91322223a46a8c61d25b8858c323425e95a0e37444d5b0c909933c858bf1062dc378a714330c839961663a4c512b2162cc9da4622632c748b90ca23c2845f106414448b317e29c5b8e726c224378c512a2344c8c32ac18c919b6248e3)
(br 115
(k 1 0 0x0)
(br 162
(br 110
(k 1 1 0xe9)
(k 8 25 0x9490d1c633ca090b2222be648db1070d742c598c51863248b93548c7484194322621ac290714245c5f8db4641a2658c327642c979110cb50c2ccdb1c68282dccb1ae4346192f26e1aa5085a99e2aca09590b319e535050ab2fc30c859920ab35c898c348c41ce30c345c41c48cd71964d495883a6e30c4dd0d11d2fc8b8c911150442c2dcbd17e28464a3210e748618b325632c85a0a226282659c6de8959b622642c959592764d494889a462ac8e8c312f434474bf19245ca0888961282344989074642d4e911925632c85a0a2566d8598771b671b6e2321ae89894aaa33c9d8c926e414a08898c348c2866585ba464d85989b9962fc91a560cb2863191312630c959231d285889862a6a7188b9b6cc85611132c748cf1c64ac629370c54745b8a111150449494a164d46d9171920d74446891d48c20e658c316650c9a8db1c6828659252462229894114e3449b92b21a45c5f8444bd44c508db46449))
(br 110
(k 2 2 0x828e3)
(br 96
(k 6 15 0x5544452928254c5c8d521a4dc6d8234e91ae2cc508db2c24dc868b9464434619372862526591d166354558db22e82850d0b324474e312b2262ccbf)
(br 21
(k 8 27 0x44c9791d29a4949891716e2265f91f2ee1968389b91323a47cb30cb2169585b95317235455a462766d842ccb1d24c48b8a720e26c8f9af26e21a59885a562865f86b8bf19e898959b62262cc618db48db711f2227188c8e917e50c6a97329a4748390d0bf14aaf88c99259cbe88ca82232a98b314117e9593711138c464db13b1c626c9a8db22e8286a8db2e444c598c31b691b4a2b620a6794d20e4c4a093710d2cc2cc61a462fc4d485a5619e2f49193717e8988890538c584bb9b6cc842ca519e47c8391d1662868989d97e1d28b8d7a564dc41d0511936c44c598c31b6918978c538d81)
(k 8 24 0x8fa325049793126e68447d052ee534464c9097a6e838a98b91aa24a55a462766d88f8ab38c4c47195b20e5f89197d27650c469072223145b91723a2fc649371492864f4988811724dd191195044c4839d210d42c9d8ab4144d49197736c474888db0e271b6e23a32c4bcc31ae4c4598cf1564dca68858cb4144ac858c53244ad170cb2fc4c4598bf19e898929291564745c8d548c33c919b622247c6287138d871112524948691d26232441d052be53441d410ab196bb89590533c4648290718a26c678b92244145c9661569b889849a1630c6a8ab48c48c8b9b616629c6d9c6cf8ad93121a216959232762848382995a29c629171d21965f86b90d2cc41cb90aa9ae32c9b8bf44c32c559c62464dca193136d99)))))))
(br 189
(br 135
(br 113
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 36
(k 7 22 0x47a8631c8992914330c30d3b1132764989893b4342fc94a9a29e8586597214332d370931662326196b216a9865aee09933c4991716e42d2b1ba2561bc65a0e1d235cab0b90c72cc859291ba2ad231111963a4928ab14e374739360b332c838e91a21f4c5)
(k 8 26 0x1922dc7388120a5645ca861aa6191f1661aca7865a562568692926e2229d87495621a4988f93b54c354524949d2434928e744c256418931d2858599132be2846a8c511a2dc858409362ad2312f0e74ac8694712319639c6ba8621a6a865a5229eaf9370d65ac53cab0a70d66188f8831562fc6b92b4ec48c2c52b1ba4987493b27a24c6a93514e34461961286434929231ce898678599d24bca686b2ee374ad92318a0d6b58b7156a986586598624c6a8e942dcf12528632c598ab276276618598ab48c33c618bf16e3d8418b3186a986594e23c48c738b71aa9588692b24c19e7486799624c618d521a37ea18c51ce8986586598624c6a8e942c2b))))
(br 150
(br 36
(k 6 18 0x45c1966186190626c838b314289861a7639c4446b90523a39d2313736c36c658c32ac2c45e86899e474558e7186858588bd38c13430c391627487193b18632c8e9171073a45c8719ba5b85e91d19226c3e8a112a344c5)
(br 21
(k 7 22 0x50d131114ecbb8b3256196568b712f564294d529a48c6e8db1c61aa192598e314e8388c9d223242c2c4509d231471a3a17e166508951592f462a4a119444838a708d5344dc89a8614e4d856a4a24a508d10e329531107166224898dd1a25c8e7)
(k 8 40 0x838e94649786f1924a46e9051ce186b588d0d62324c46491128625ed190d20a1ac838d717265820ccb57c50c358720833a53b0c3226234930e749435cab0cb1ae4ec8392f1a230d0b1b61862e46a86ba162ac6e8e711a36d23107132224919411ba2cc4447d0cf344538e726c39c648bd31441ce310b1963a46d8dd11f38cb707491a5049e895112534989112c21d26a8a51624dc6290d2562cc1f44fa322e4688bd12641447483a1620a6b86aa4a29c2264c4cb1623445c8d70d624c6f0cb2fc6e89d99222244c6593750c24c598ad1aa1aa678b748c7389589313648c6e8d720a4dcab12336c56c9d9c61311c4468c514f3a4829431b6276858b30a714f32d2f0b348c718b730dcf)))
(br 115
(k 1 0 0x0)
(br 168
(br 36
(k 6 19 0x2aa4a44ad37129464649771194745996d28256441c8e91f27682861943276888859ae23254cd795b17e41c9ba2621a6e85b88298641c888b322e355231612222049d9c60f650cdb)
(k 8 25 0x2949b92f3425349591f24a14aad89b94d2ee47c9295b1022fc690811f436cb31112b28689b90d41c2ac50d3725241c59a4619e2fcd512938c36cb914920a464a0a3a23211e8e9251c636c74a621b64aca99131d22da8688ca0e1668f86b91348c41c918cf3544a4e31371aa5b5250db2e424aa49052325051d0c322638c6d8e94c5b70cf0b54446d883a16344628d71562848b9411d22624ed0d0e34744a42f48121a23c6da3218648c598db1c68286d972186354828e32fc2cc558933258108f9292d47188f97e644a08b926e234508919b624a9792b1561aa7484a5551b62fd0d14145c35492a3a20e6484793725227c2b88899e4c46494123a4345c8db46432c2fcc31b626e598b712338d0573c434749ba2224944452323a3546d9172823a44a43448121a23c5c8db46432c85868986564558db1aa8288f92338c32c85992256464a692520e4dc8297e374c1))
(br 36
(k 6 19 0x1aa32c558c516e43447cbf19e4d444d3722e5044a4e90d719e3a42d4cb11a29c568419a23145c8a09422525fa3226232e8690b3242866589aa162c46193b156828869ba20e3145b93b38c38cdb)
(k 8 24 0x7130c5e8cf0b74145893b0b30b730c6aa4623250861ab221a314c913b5046e8ac95607d4ac61840a26232928b114e106689411423743b0959063a4558a21863745997e18628665a2e17e4d48288f1922345b8dd0d72ac9300ed191422328995332c498b11d285823d5b276718464d111922e658a198a24a6b88b91e17a56891a6e3546e8a18b347c748af865a3226c32d250a623cb09371d212345d431423751309599e35c4392f21a1328288d2b62fc5b93b19683865874a564bc9d9371121d26286595a494a68a9a0e48c6b86b9262c50b083a4651c9d9c6e78928bf0b34ac4d8b70de5cca995f26e22230d2323e4ec558dd1d224633c658a711a2fc9da0e222276af94f11933c838589d21d2b991f0e947430c46935286918b0a6e26e868c5142375130890892545589f11e1ec464ad1ae24c35d230a2314464a116285855853ab64ece30ac47cdb))))))
(br 135
(br 113
(k 1 0 0x0)
(br 36
(k 7 23 0x19e24c5ad130c717c4edaf0e94c45356711f27c3b86b90b26e264508c61068385289b8cf44c6b94f20e65829873a86c5865aee2a61aea1ab637430c8996616624c899071aa958959b607144c3190b1b69189289918644c6b8b917e558598cb1d24945f8b70992ac738a71ba4d88e8ad11e26c4a8a11a21f4c5)
(br 21
(br 219
(k 6 17 0xad86393627c3585b8a74ec4388f2d622630c9195617e2acc58f60e932c678ab20a106918ee2762ad5312313e1ec5c8a711e39c619661aa30c9310519629c9d8b10de39c5b9171aa958494c312635474a1625648cdb)
(k 8 24 0x1261d28593b2d62ac3d8c31b61a2495130991262cd4312f13753c6b93b21a2e55b0931ae265230db4c442c5993e1b632c5986324635c688bf1724a820c711862ac42ccb1b64483a44197732c618931b648c8d0b32462b4c50b324624c558b71ce2c44f93637439c598cb23a414a08e90cb4a43a5110d51966186590d56c4ecdb09594a33c6e96e1d2444a18b91ce5cc618db46450c498c32b23a50b1311922f46e923315bd0c3106354498ab1662229186593244c39c5995a2466d86593619e48ca18bf25636c73a4a15333ce90e726242c9198a1961ec9189317226cb71bacc832d0b2a62ccbb9592d61ce9589306b30c3a53b0932a6558948e72b64c49aa262566d85986321636c5ba461ce224859413142cc918931ce2dc4f8ab26c6eb0222648cc593b2b632d07))
(k 8 29 0x33c9589596639c4f8870de0ccc586b26a2243d8d712654c8e9592d616e5593b1861724ac55a461193a455893136434628c31ce898749432464ec3589318685865873a265645593b11a3a43a51109b2869186a91130c4d489a52136222658c32dc44c8e90d1364ac6b8b91ce8c850ce91ae48c688c342c2846488d15a2f4c561c48cdb0c31ce66c3b88f19e2fc324618cf32c6b90731626c6e8b30e71aa958619562862ad230b324c14a678bd1aa114618991a2286868e744c106618ab29e54c498d51d2858919b6db8988618a526e2044c88f20aa194f2b24ec6789b1262cc6b8598e74ac4bc4ad732221ecc1aee3742b455a460cf4a45888917a56c918d51863446e93128624a86892ac239d130e928626c5589324630c62a162466d850c9b2765849b9052564348c8cb41dcf))))
(br 168
(br 195
(k 8 26 0x869530cf2cc53cb71d22ac628b91aa3746485997e17e8b84da0a1d24bc858d116e618888a1a1a4dc42cd520a2e4bb99639c48c679b61372f4a093b1b63748f9c617e34450ccb12626c6b8658d72ac42c8baee2565988397221621695a9e1d232c4b49d99e1d2988bf16641c9ba2639c3a4dd0c91322dc618ab22235523091ab62dc3153b38c50c919b6248858a9a2632c9a91f0cb4dc618ab13755450d671131dc4652b1134746a886a2e1961a261a0a20a598599922265f8dd1ce2522dc618d51569189d9b623a6288e92938cc1)
(br 219
(k 8 30 0x889372522044f88f14a1d25e8928e92ac2f54318a2e43a4b11aa24aaa8c911d2dc24c8b8b71929d874a82196828dd0d72222b45b9171aa9185593110d2cc9d8e91aa20447cd130c4ec988ab36c32c988dd20e5f88e91128e53c3591f3162cc6d93b38c50c6193b1d225a958869420e924a67a2622e9888591120aaa8c9067a6e23c5c93121a42d190cb5dc5cc8293741c4ec9b8d723a314558b91aa9188294f2622acdb1ba22656c599072fc4bc6593b1b6718562264d4889312863a4628bd1aa1569d8b9aaa5045c833d1921a41c599ae10744d1d0cb41420a598ab2222dd230cb3242264c48599614a748d130c6e86e8cb186354bf11323a444e31432466d89213748c869110cb5545b90710d2846a9411d22b26d91712921644ca98b321a2dcb08a111e2e46da322461a26188e99636c55a0a1666488997e22236ce31ba608e7)
(k 8 25 0x12b22647ca197323a19e8c9411723549b8c91ba22e5f88c8b32b65dc6798615632d0509f18645d3b0ad9865dc6e85999e42d5311727642cb710722630c599171aa9188f9132222cc9d9c624a286c2867a2256c55867a3a3545c86aa622b68686baee1a2a68869661666484757341c30d37107196828ad9072fc434dd0b720e2ac888d548c48c8f8b322229c9d9c6248658c326e2f459895172464db0948b948c9b8ab18a32c8b9411d22226d8899170a2584a98bd286136408a11664dc478b91b68c8918c315636c65a0a18a2ace30b33242ac9b91920a2ccbf1ba608e7)))
(br 195
(k 8 22 0xe945c97898a9a39c948a519e4446e8889051ba9189592f1d237491aa616e48c65a0e15f50cb696117e2ac9e93722e2b29a89aa524346e8e713d25230c5e8b91ce8c88e98a898a79b611a7188990521a4948e9192b24bc9b92910d226618d52a68589592519650c74859a2227632d2f10525650c6ba3e26a2fe9896128657c6885e9666844d888a461369285e98a39c6ea262562565993b1968389d9b625e7184d513276354558991194748b8688cb30ca9a16e78a6865a2e29a988a522233c6e8a19111ba9188c8cb2468389d854d5f50ca4861a464f49b8ab25245c56c749234d42f4c51ba39d1314f36c234e30c72e2192888ab26e3549486bac2226ac95342c49)
(br 219
(br 21
(k 6 19 0x19650c3d8c31054ec6e8bf1262ac26c494ab48c30c538ab111464508a9a6a2be9193d23e2462ad5b0cb1d22ac8f8b12468b84196622e5f8dd44c4c49d9b62b648c9d9c61ae344928899961a26191d18a858e7)
(br 36
(k 7 28 0x1d46a8bd14a2843188f2562b47488891349430d3508a20a4c865a524744c4748ad234474a713b22623467a1a1a2838929492b239c564c342c4442cca10a11c4718e92c239c6d8b91f4414858991ba36c71a8213630c748cb1b638c6f10b11a3a5170599072f46493115a2e429ca10c3344bb8db1ce8c8678839d248c6d87b1a2294618dd11138cb71311922f4c5)
(k 8 19 0x15650c74886a4a1668c91111f1669182f4e921a6283150d1d24446e92354c48c6593b41c524919372763143a441a6a4f457c65a86136598ad9072fc6e8e744c53c9891136c284389c61324446893b08a39c5586f10d2266192511345c294d50e72bea9a1614344c3a51120e45cc48738cb4ac4455311348c4dd7d14f36c3a46da760cf444949612b211c8288914a375351552e22226894124a2765091d42c4444989f0bf2f4648c328642c929710c3344738db464234889c61d23748b91f0fa32c6d8d118623a7196e1d258438925315cf)))
(k 8 31 0xcb33c4c8b117a3549d83921a444619350de1865f88993524c29ea1a0a2766e8e715619620c618ab2a62b4648e742c20e8288315a39c408d5172374508ab48c284db0e91132ac8f9231264dc5e953192196618839aa4ec828db234474838e91a2494c50c321632c6d96e24a3a4a09291924eca78472b25dc18ccf0ad8e25c51929a39c33cab05e8e2324738ab142564890713744ac50d0b41c49432c634c442ca19112be2ac98a4636c29e4c4bb996564648bd14e35c498c31b61b69d9230cb41c8d131282344508ab31441c658dd2ddcf0b719e1ec9b90b2b2534448b117a216838bb9863445c8d70a12cc1aea1a0a19630c6f2761666d89d90b1b64948b9261666488b93b2fc6e8e711d10b4149a8e71ba284468b71b69184690b1ae2e46e8e9262558558d1262628922da47ce30679322c4b893116e2e4a08b31ba39c828830b719e39c7d04199e39cd11132325085ba3e29c9b)))))))))
(br 153
(br 96
(k 7 33 0x26e554828390e218c8c8d517a2c41bc6485f1624a8cf1112944995927627c33cad0a5344918a120e3145b8dd05ba52564e909b2cc2aca710738c6d85656b095494b08cb11150c30c7d20e142679ae39c354588e716e32cbf)
(br 36
(k 7 28 0x13d23a4344d9051666599b105344559250994dc11932d1135c5688b98a1867486b905262838a0a7614a3146890717a2cc5893b14e24c55a260951aa618ad1ae23a4f8b116e314bf0a518627c6b8bf2e43a5551ba0c335c6289920e3745c8ad1aa45d231ce186204589c636c2ac2dc9b186314444a51a224c30ce91ba39d0b)
(br 231
(k 8 30 0x12a8c8890b2534928ab13213218618936354195350cf2b4538631ba1867488289b2e4262468b310e30c5104796629c2e89f15a254144111025f86a8cf284186659231564d46e8e914e35c568a11043746b96239c2b4619c61422948b8932562ac8399b2b24ec5e86324629c718dd17e2b44f96e21a474839251d22845c8e731432c2fccf13e314564b712639cd11110cb4343e88c9ae354355372aa37483859a0a32e40832a5e262a484c89b2924dc8391714e8984d95a48c27cb91c46d83d8cf17a5049593b29a1566b8b114226c5b89f18a48c464a509b344498619d219624d071ba39d0b)
(k 8 24 0x16620eaa894a6e42c8b9111921a2a08889d20cb30c2248710226e8384094a26e4349b13156c5ca321362e49d9594146e86b8b715a2e49890722e3549da4614a2dc619c61724749893b0ab42c838630ab33c5b8dd0772cc4f85ba461663d8899261aa33c5997e26246432cbf16e1965c8c50ab35c588e930c294619c6de8aa88690b29a94867a6e41c5294112f4448b8c91d22264a49b90d1728c82ccbf1723448393b2b2828dd0b718645c4c8d548c294469c6b1865852a0a4942890d12f41c8e9231262cc4f85993533c26cad0d52e430c4d84d97a2dc4f8cf1725f8b11ba196748678cb16e24cd10c305932c5c8bd0b12acd7062a62284e3514738db))))
(br 159
(br 109
(k 1 0 0x0)
(br 96
(k 8 33 0x678c316637442c898b920e5848f93732c748598619ae8282e4c321a186598ab1ba3a49886ba2629c33c558510f63a453996db8898a518a26c618b71a22e46a9171ba3a42cd0514e18650c659aec08658ab16e48cac9171aa33c4988e86ba264ec7495930c30c9195315a4dc478931923548b92b20e42c5586ba0a33c688c516e374748598d747426c8c9131665c8a710b26e41c8995532db7085986226678b71d25844650d1135548b89e9923742cd231aa1965c86594e18644c659ae15642d05605db2d22524348c886a8623c435131055846a8828d52e42cc619923743a48c89f23e4946a9052169b8618d716e3148b8d51ba91b5639c4ec6597e25230ce3)
(br 231
(br 213
(k 6 20 0x22e13e859430ee29c438b91ba4149b86e99e2566b86197e21630c5f93519e35d3b10b24c35ca98931665589291d17a1868c8d513b33c5f9171ba898568d716e3745c8d548c4c46192920a48c32c5f276718e7)
(k 8 25 0x8ba7637473861a464dc9589310d2cca489a9432464dc6e91919e8989d8ab4142cc65a0e28630c559232825c4a98c51a2374749051ce8587491111348cb693523242c3a46e96d23a2b4b712571c3a5590b724c828ada5e1ae83861a2e1866a8464c31ae56c9591721623d4314e2264acbf1191bb2d6af886a164dc7492b2ca2566488eae6186948a19ae658e76dc41c9792319650c9d9c618645c23d0b2262ac3b8b326248c678899ae0f635cad90b2924c447a86246226678934ac5388984998626c6a97e23a4644454325642c438b92aa16e979291ae6585087d27630ce31cecf84dd130a2a4a8c9711195045c9612b219694892a622169d88595654c26465a862cc44c32d5f2a62dc9793b2164a45557d19250446489a468885f90b19e2dc9d8ab1665344a52b0c332460cb91ba8686e9113a47386b90b1568285291d20a48c2f93b38d81))
(br 213
(k 6 20 0x2948588c84ca1a618a09d249426d1d1724dc30cd714e24c35cab1663742ac85a0a16632cbf12526a4745f861a3233c6ea2615a1ec5b8dd172355230c314a718e7)
(br 237
(k 8 22 0x13630c434cb23a534568b322641c6a89d90b414474ab0a11a29289a9d222647c9a9bf24642c5b93b156564528e94444448c925252374a08c927641c598ad1ce9888285c8d71d2619070559ae8985b88e2223b86a9071321785b8de23c23c59a5633630c91a1624c35c598c333c538898b72565f84c90b16e56c30d43256354558a71922cc7499639db70c314a4ece314316e2ac9b90d2163a46e8cf27641c26c6ba5623e8b93103b98633c9da2629c26c5997e2322525288ea6e222aa8c9282226988870d52e433cd732c738528c338d9f)
(k 7 26 0x23ac48ad29a434c8841132494d08a12925849d9131aa2c443559156232534b09171aaa08e90cb1ae1a4a08bd1a21a2528b723a3a4aca222865549d92b23239d310c512335c5693b1aa2ac6e8b91113a48e8a70d744c2ccbf0b34c45542ad0b2564dc539291d2658e76dc2ac32d131ae4ac5f91711930ca9859a4626a6793b1ce1d248cb7131314464618b71d25c473a1610b2dc748d716250b3e162314e3))))))
(br 168
(br 177
(br 109
(k 1 0 0x0)
(br 96
(k 6 17 0x1ae2225b8dd26e4148692307d1066793117245c6a86e92626e434b091d2a647c4bd431662e4748b726245cc30cb2fc738e3)
(br 21
(k 8 21 0xaa9ae2dc6791723a50435d190933245c9371ba286828678b348c32c8c8d71723a4c30b738c738599050d72f4474b7276314648b92621966a9170871a227c6e8b333c2dc930cb2fc4c49190b1d22e4c30c538c73b6e21626e8993b1133a442cac94311e6b8858d74ac30cbf0ab16630d230919864748992b2621dc9b0c32e46e8e708d16e71b4a2865048c9312aa4dc42c619ae15630d2313b24623c958ab26c30cb90b315648c4d91712629c5fa26374738629c6cc84351121641c8e9410c30ab42cd71721662dc61a461d28b8dd0c3414186868d11ba41c748a72569d8e70b738d81)
(k 8 22 0x658b30c52ac4d93123a2e432cd52b245c538b70ab4ec2dc9310b25e4dc8b98615a32c5997e39c44c6b8379562dc47d2329a20c4f8869663749886e8b333c2cc930cb2fc354b910d0cf32c21ce91ae2fc918b930c73b6e1ae2ac5b9291ba2cc5c9310a73543746599e16e8b859a1a166418930b32fc738858e918a2cc558e726e414918b930d8711720e3a46590d0bf19e35d1319221a9b8e711d4144348890725654c74a760ab35c658c31d25b48e8e742c6eb3219635c6195922e3a45c8a1a1a37433d310ab41430c74a7639c41c618d721a2b4748dd1ce85b3e15a314e3))))
(br 237
(br 189
(k 8 23 0x13d26e8992319e0cf44ccb05f9061dc8b88f50c33cad0d717e9a86498a10e9d891a162563a4918dd2ac2b4618d52164985991329c738629c636c1ae619052164f89592318632c718db2dc33c5291d1ae4dc6a8ab2821569d8b7172374828678b348c27c444d71723a4628b717e4c4c30d5286534408c338c738db0ac232618e92463446b8b91ba1ae32d071292624d48e95318662c9193723e375131ce1968282047d186718db0cf22654c4189313e48c838dd42c490d72262e4414cb11e3545588999e186a984f8ab4ec498a70cb2fc4349b88f17e598c51ce1d25b8e31b61862b44a4e91ba35c738d542cc1)
(br 109
(k 1 0 0x0)
(br 195
(k 7 23 0x4748c93111333c4997729a3245992f26e3744446ba4628648c6e93611732c6ba5639c48c618cb2dc48d050b3196838bb91d1ce33ca792b06f32c978dd42c2345b9c621a22e9d92b14e26c498b32462ac6e86599e10e3468c9611722ac9b90d2aa375131ce1968286b8cf0c327c498b723a37473a1611a50ce312432c648ab25254cac8b72762e46a8cf0dd24c48c898cf25e32c858b71d245cc31ce22639c6597e38cc1)
(br 113
(k 3 4 0x112314618dd)
(br 219
(k 8 26 0x7494f4442b46593b2a63a49b94344c32d2f10d45c30c6e8cf2fc45c868928e944c59a561963a45698a39c3749d9232dc48d0509196632d070a194f35c8995316e4746e8e742c35c658cf2623248e9412762dc5c8dd0cb41433c59a4621a0de658d516e2fc7498639c2b10b10532c648ab2b23542accf16e4ec2dc930cf16b35c9d8d52a613ea192f10d2e4748b730c44c6597e39cc10cf166494828572ee50cb684d8899562ccd70d71bc3b8bb93e1929888995347432d1711329c6a95916e20a9d88e9262562ccbf0d52e44dc9d89ba4635485867a2e232748b91472fc8298639c49)
(k 7 29 0xfa3a48393511929497864a624942ad770d25b45dd05131166a788593e246438a9a3a2e4539170cb354ac8b70ab4ec4985b8b32fc2cc44ccb25e2e47494d21629a1c4d730c7385286ba9a33c739050cf2b6475191052cc30d770d11ae91873a622e4414448b31ce868869ba16e35c5f8cf41c4907d10532c648ab2a65645b93b1aa33c3749311d11f44c9d8b71d245cac98639c2cc9d8cb2fcc1))))))
(k 8 30 0x22253cb08d51563248e8d721a42c419411723749b89f11148c45cbf0bf1ae32c9b10b41420cb70e94ec2cc6e90b24c20c4d8ab21624c3788717e4ec628b71723547487493e618e707d286294e30748d713e618b70e914e9d85599e24c5f89b9662e46e855a6239c4a45f9192624346e93d26e39c53a261862c4409c6248438599ae2dc9191717235420ccf1261ae4344a4e917244c678b730c2cc45ccb4c4738738b31965f8e33046d8888d517250c495552462946491d2823a445ce30e937473889929262474868b946448c71a0a36c11e30c52996374568931ce8584350b0c344ca192320e19e568b935d81)))
(br 36
(k 7 23 0x14ea1895142166498b11322b44ac8d1aa13d50c9196e22e55831a761866284d5110cf32c4c8a7156234568d518a39d130a708d27c50895162388588bd28617e6a89911e2b4294b71ce4d8dd0b30b333c6a8b718a838678c314a41c568c512637473a16162718db0b10fa254e9)
(br 231
(br 189
(k 7 20 0x6188c9663a48b8d508332c43488861a2e39c47a861ce4ac5b9262463a465aa6143276959231ae8f8618cb1663749188d0c335c2348699d33c628e91ce8986b8cf16e32d0707d14230c829c636c5cc9b92325e1ac898892761dc5889515a2ac6b85b8cf30c4f8931ba39d0b)
(k 8 26 0x27688a3e42c50464a9a5dc42d2f1ce2228988ca2e15346473941162678888b710227c5c8ab22e355231293742fc658d516e1666790d41c25e65925156988659051aa2fca793714e24c6e8ad25e2225988f1563a44dc65a1a474434658e9232284929174ac4a49a81dabe2ac5993b26e474918dd1ce898918b3196838838cf11135c27ca128224c7497116237473a16db8a1897a464ac869170bf16e4ad3b23a26a3145b956186498888c3246a98418bf12621c2fc9b0cf4dc868a715623a33c8f2da3146e8e744c26c598cb41c27c678e71ae4bc6ea16c389a90538c6d84d4c32263744451918a32432d1d16d33c4ed0513b45c29c678bf1362cd2b0871861ec474cb2dc4ac4d8b724c738315132ac4344a9432e241c27c9b1073a45894915a284288930f63146e8e742c264568b71ba2e4838d51ce9184c47d14230c829c636dab))
(k 8 30 0x1191664352b08916654cc312b24cb591715619e30cb59531365f4b99371623545593b23e07ea196d18a3751308988326e50ca69961443d8c51d241c498dd42c7383d8ad16e4a4408d517237473a462863a46a92f1265f48395f21a4443d9051374ec4ed4115631411e9596e0ee3548e90526c4ecc911113b30d55065a324ac748ad22624c6ba1637423e8993b13e2fc678b707b1ae44c3594116624d2b11318626241ccb0ee4d84c89526e284748ad29a504628510f641c49a16375ab1ce0ad35c6e8c517216e838d51ce91b6e286246888e911e35435ccb23a19645ca18b34ac224324b347c508918cb41c24c4d83f0de1365c81d9aa29c8f89ab1623435c8f26e23a8694318a37473a261063a433cc31ae48c898931ba39d0b5ec4447492517e4bc6590d1291aa958dd26228448c6588121a3149da0e1068b8658d51ae33c73a2619e196558c32e2284588e912637473a16b183e8dd142718db)))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 174) (hq (175, 0) (by decide)))) (redAt (p := 66) (hq (67, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 153) (hq (154, 1) (by decide)))) (blueAt (p := 159) (hq (160, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 174) (hq (175, 0) (by decide)))) (redAt (p := 48) (hq (49, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 174) (hq (175, 0) (by decide)))) (redAt (p := 30) (hq (31, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 48) (hq (49, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3.result
