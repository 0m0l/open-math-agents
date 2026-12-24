import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 3 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 139))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 116)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 133))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116))) :=
⟨(br 115
(k 1 0 0x0)
(br 107
(br 130
(br 141
(br 78
(k 4 10 0x8f92511f24a418678de24a5c91d1565643e8d3)
(br 104
(k 7 20 0x1fc24a5a9361366787911647448899045a5226c9291f1424dc294852824d4309272e21ccc3013720c3b0a115c4093e468cf2b25f48e89b3042d48915307516a4a4b395328e49cc68da598528b52ac52c33cb386d166a497712f504a896b09654c529472762c68f89ba4e1028e83f81b56949c8f97726e33d250a526e1b43e94f16251c9289baa226ca08ab464bd)
(k 8 26 0x51ca29390a52ae47ca0a922b69799b14b0a495327c5109f6144a96128a4eca385ea7249c282104bd1222e4a289510a22c558cf47c33c6717d2daad8ad895272aaa6a232182454bc8c329233c2849391f5cc328994d42129a90213e294a89392e217c890bd2e4ad81d92a292aa85292753d6f0609852c25449395b4d5670c309b525590b096f2e6264ac88f4d44a8671622acb39932ee9b82828f95128e52ca295b2aa24e9ba6a564b094f63451c3c9532764dcbb88923219e938fa14a2b6558d31222bc508b10be5dc6198d26e33d250c114a8e85c852d6d0eea49651735544d9852b25dc4bd4515e15e504ad9852b2a78a2a766349489ba3a14917467a7226e8c8525392aa1bca09592525b55309d91d5249c88545417aa489f1227345256715e6ecd489b2324d45ca4a04f28a5ea8e23a59c6853749cb3)))
(br 132
(br 105
(k 5 12 0x4c92e4546088917225e2ac5c8c12c2514a091d5344ac2e44992a544b691d0f6534688892343447d)
(br 147
(k 8 29 0x26e3044dc342af96b0e6302b7a5626ebf9572da53c5ad3511e16655c3e88d2da5c96350453d7d0bd26e27d4b0bd2565bd470bd16d26e9a95d54c13a224ab95f26e9597d29651d550a0b426bc33d5530a5eca597f13753d1d0a08734ac4d8acad2584c886d0fa5fc5a88d12a23a6096312b55c8996d2fa57ca594764c4dd51039a9ea682ba5e44a959304428650fa2f44784f96a26a5983f99e644aa9511629b9472c26892f05990a4744a8991721f44e86797a0cf4dd2b13719e4bc971511ec54c9b0b92fa17aa9b0a29a2f5474944ad15)
(br 87
(k 7 26 0x45450c9f30e1f4c99512aa5ec4d51904b97a928b311954c2ad571532744bd5f2c222a5348ca8a0b0aae8ca820c132c514609350478b95bd691691b4b985b2be61c9297b2f45b84796a2bac285ea9e0b95bc6091a17a17a5c99e2ba2f47b04b97a3e8c98cf14251c9d04a97a284a091204b25c27966095575154ac32c2dc4b8cf11257d6f302304a097d29a52d1d)
(k 8 31 0x9a91d2f44a85e84f92b2ba584b294d2d61bca88558b55643049595957c4dd4109f255570cb92b4d4a8a5e2ba3e88c91e4b853c9f2c22ac4489519e6889794b44c1729a8d14944dc4b8558b116a2f52b2fe12e978899a25348ab2624abd825d371194bc8a97f2265980a2614a894d28252c9f55c2d45ea3250c378952b244c599252bec389788992552cc3ac614b4d45989aa9e23c8997f2be56ca0915137474c29612565ecb18fe26e5649a8b351c23a9b8bd0b5a56684b49650c1564b098112b44c8a895a8651c4a84ca5e23cdd9a932e544c294129a4b868a4a53c16a2e45592e12a478a192b1fcaa85e9a2232a78990d1494a395114744d3512558d6f02e45e9512822c45a895a26ab92e1ec5994f14f49451563113344a6a920c12929785e986554a98cb19e44c67))))
(br 138
(k 8 32 0x8b113033c4791628458aba5352b1725780ba5796a4f95f0b0ababe8ab84f96ab685aac62563b85090229a59869c5a95e2cc658b11b43051d024c5b95e6bcb98cb13667cbb85b14533c3b85a8da126398a2af6534574b31621fc55d5f2ce58447a56b5858a8e10727d270b929a2841749d93549c5357d1575b44ac6d2ea2528e8a1ac608b4ad4915623cc305acaeaae2d455d194d49392f23aa58a48c12c261c3b2256a192f2d65ccb6916286b18332be2daa5850afe12a3684a94a32c5bcac98528e156ae94b1bc46495a762ba57ca5a9212a2e57d0b916a5995e29250c5c98632219c5a4af2fe32cb686d11e52c9496318693850ca49452e2959692ea59cbd93924e2c51d53c22c4b8910fe2143c8b50ae32c27c7311d30c3288f08516a5c8fa0b12be524b52aa25652853d2b2e422d072fa5b42e4610b14742c4c30b1464234a688120e224418b72fa5b45891d304d3)
(br 147
(br 104
(k 7 36 0x9b8b68398412be2143590730aae93e252618508da674c11322c42d8a50c31942a98d2c626e1626199e26c1cc81049aa25985055120e614aa9632f43c864cb319ec08285412b21593047f4741556915912a6143e9632de1dc588cf54c4ac6791e1552ba94b321514dc39a4a1821069481687f09311d3712b4942dd631351849789b01698647823aa625410a3053766426ea092930e8e8ce12523e474a5126214a987d2820e6588958732d4d3)
(br 105
(k 6 15 0x14a30c4189d19616e3e89920e13e1ec4c8a520e2dc4192911e544b50c32e427d2509314a2dc36947102588958959722dc77)
(br 94
(k 7 22 0x1131722d4aa925166264a596927610754cb794f5042951f0ae9626651d1612da27244d535c45f52f0a9a82b38b085bd5d5a43e8b0b5620ede88fa9e282d7951326a28a98b52fe2a64e94f30420ea2986141574d79614dc2cc8f88914a2de678409822d2a2867a6e9a8468c3a4a0932bc6113624a2d84c8e62265a85a9821414946709313a9b89bae226ad585793914a2d4a79470e64dc8e92519e3e83c8c130d2b)
(k 8 26 0x948a78234c14a5a131a4e4a08b928a26e2954d0b95a447c6708d5443058511e5542545455d44c2e4771411724084f84fa9e23c5b8a52bc2cc369320b6a3e6094d17223caa8304af16a14cb3067966898cb09726458aa61328e8b7853d850b35045899716aa99374943e814c9d1222dc4d8a52d261c4b86f2f626eb094518214110a6586f26e4c89b9862d42745797207d2745a8c310216c204b911e0f63989905c9823086088e28acc82c4cc9592752526a16a1bc2e48d0cb2dc9a85a94a24caf27c1261fcb30af1269289713615e3983694a23c5888d06595e3e84f96a1664c8bd87930e618588b60e615e6085792525c0ecaca82664b92552b))))
(br 105
(k 6 20 0x5242ac25c58aba4a8af0ee15d16a116618b75bc9d8ab29e2bd571120892bcd599312e23c8395f53453c4788911664c2f89727d2b12b13a276116bb945292544c9aba126a69634bc4ad252fa474a394b)
(br 146
(k 5 12 0x598295532f4af5bc26d6319e19e5a53523a4dcaf95b)
(br 177
(k 6 30 0x1164089d0e652c558892ee5794112a4d46089b13e5a4bd2d657c44d5719f53c574b719e30c658b92b653494949)
(k 8 25 0x26a4dc2f444c0a55648b0bd2d4304c31072ee8994515661d2b26a17adf89bafa545571572268e8979664b88ca8e02f55d46430d2b23a2dd571fc2565343f84fa3a2c5ab2a2a494f0a996512a554a79491722aca28a785aa8a12eb5855aba2b2238a2ae60515acacaa657c9784ed5d5852b11914a5ad7d1195055719d15754d1d1472cc4648985ea8a564a69710c251ca89414d4286ab95d2264bcbe91d30a41c5aa5215d44cc28892aa50c52d0730e524a78cb1721bc2543044090729e5e84b9561566584b89533c304b94ac33c5e93a1574ac9aad60ab53cac92f5040fa29455a560fa658bd10630e5c9492be4f8ab99128252cb5865a9e94822d192aa53c5086090632c5c89d2924a57d08b12633ca589f29262c5c89128e2742e46f142598a0a9a0ab1262945c8893025acbd2be2c44f89d1421bd1d5bcaf))))))))
(br 138
(br 105
(k 8 29 0x10212a588ad04fa4e5bc8e8af2ce2b4ae92f04c450ae6469450ca172be8cb1025854f1474cd350cb1828488e8fa14aaa85891d57c29e9a8a79625a82e48b2220de328a125e1fc608548fa17cae8af33a1872e61b42f8ab15e5c8b72b45bc4d07d56c30498a8a1822aca295b2d4588b0853d4923ca293e16238827c56aaa4bd290b90479521f4448a1252529961723b83e8469721a4c489f1522bc659090e229e204c12e21722acb11614c462cb79615642943058b20e634a4a8a0b922c2e5092b42c4b516f4a4152a68672ca624ac9b11261c4578ad0de32cb893116a0da2944989f2c484945554954ac20cb68cb4641624a42ad4d24e2e46454514724e6c48498110a1a5551111343ea5652c9897d2da928888444c341c56811e61abe5e4438932aa4ec5797252c294b50af2dc186839334a4444ab12b4744749f133127514b084fa5251c55a920968c8bfa6a2ca475310a549521)
(br 141
(k 5 16 0x1572c251c6186d1561c45c8952b64cc5b4b896118233c408b128e2a54923a1f466925)
(br 140
(k 7 17 0x14b15716a95a522145486195623c9088112512b2acb693b17f1f43f96f16a53c2ae57a522da53c5d54b3424c42ad2f28e9a8928ae8b32622a4652aa5b4a689f15ab284b8cf26a478ab85492e51c5592b24a53d67294294b11351355b44952b1962c533)
(k 8 28 0x8b11e4bc568999861724f94f24e51c54945156424ac8a68a6a56888888c257408994a29a56d0711324e9496a20eae8899869094f24a26a988912e2a58ae85dc8989f11e26cb39650a6a964a44fa0e4ed21212564c09110a951cb89252d4831350b308b09752ca38674842f84595e1fc52c9f19e49ca52c215e3b9711525089a94f47429a14355c929312c641c57a9651c3387f24e90971222af852c4245a99a574af9252ac888b7a561f49504fa6a474c0971262584af9115a458853d3529a55cae94712544c81016a94a425645994a304488a90a5594a28850a51522e9692e24d48e96113516a304ad16216a4a88152413e609812d2184548b116f4444ad5f2fa15a1354c4b912225ca395d1622222c45296a19aaf956222c58549025848d))))
(br 142
(br 105
(k 8 33 0x2561492bd270ee1eca59412b614a838529725fc8c9310a5494485350a55bc274b108f0f26185290a2669b852a9e30424e4ccb70f61e4508c3344256408b115e2145f12b1fc32c60853c8f15e2c4608d10f2137204a113a4a4a52324c49f0549374ac4294b1274d4ab8af0fe17c4449f0d14a46087b2b641ca0847a921d48d03c94a2bc419950ee5042752520e1ec42a3e29e4dc2788f1323441b4b724224253cc315f41c26e68a962bea487f12b27c9a91f22c0c30fe49c358651325dca989d344a794a2e45588f2e21dc5792146c84884854c8c8e60ad93e9aa6e57c4e9653042345109f242a287712741c32834527242478938f611e4c85b9072c4484a526213549c3e92e0be9986895614a234ab97226a8f84d49093e2151b0a52bc49c2e9332ca46c4289f0a21d4a92b4594a282a422c8f0fe688851621a44b81fcd12049a8a1126081344c1153274344ab15e26a65883a422925c94a1dd39)
(br 140
(k 8 24 0x15f2de11612554d4b2f42d86715727223d35109226bd89aa9e2ae9d82965ea9e44c9d8608de1845495e26a5684d49c9132f42f5371cc989290bd09a97aa594f2f619caface09ba6aab9552825eca7a561561160f2928c12aa5293115e1375942caaea9e5ec3a92b2be6544e5850a5494294972822a6aa8528ab276504aa8b715e5ec4e8be26e50492a8a5e825cbd26253c5589b16e554378cf2b454d350a532d3317129617aaba0e13a5149893b33262caf8534d7a124acb28a94dc529072523f829e4dc38916204608a1136114588934cc22c6093a0af94a4d45ba662f8528de1e42dc368a12ae26caf8a926a2946095a2624f87f29a26e4d46094d424839a20af55d1f)
(br 155
(k 8 29 0x8b0a489c9826886510a2e4a088124a5949a9692e28d87911b334a98938cf182495090ad1cc6aca904596649c9d06124a4d4668474ac24e5986119c186688ad16e9985982e5332f21fcae90931e494478991272946784f996234618678b33345044e97a9585ea6a16930e424ba8cf2ca959356bc17a5692513a294619331622cd4b0998b30ce23d2b05633c6194b17a4d4be95212b1022149f1162a5491092661624e88d19a29a5689a88114a50499982326ad82f42935e2a4cf0a0a6a30caf89594a594598ba26a8faae141274848a509f30c479752ca2f445ae62929c92e296898a49350a50bd2242f94f0a9344bb8b10ad2cc3444456f3342349d46c425532ba4ac16c9586f4cc59c5e99b32655cb49490ce5dcb785ea6613e458e60ad17a8494b2e61945488f24a2745293325c2944ac22cbd15a6aca98cb07e55ca786f15299abe47cab)
(k 8 29 0x344a09772d2444588af46cb896523e44c52d4313e5744c53511b2b4524928a594923e9a84494b292304d1109594529422a630e55abe1272bc5695d23e5d49488b4ac4245bca5a7257cc592b2ce5e8af833527302c29670e664c468a791261ca697511656c5e931296aa849c328b3182214899432965d44688b17aa092e26a4ad450b72929089292b4cc093a6a669423449093314a2f4831851552bcaf96929a33c50d75252344a79932f62860b36142cd0930e6649489caee2263996929a559751215554b05795657d3314916f485451130af50c672761fc2ad1b13547c55527256ab86098708d2bd07))))
(br 102
(br 90
(k 8 21 0xd12ce504bf95f28e4bc22cbf82ad5730a5dcaf1454bc2b8889722b6af927484555330b928a4a4a9927222a685352926aa7969133095a9a4cc4c92f2b6575294dc2bc5049ba565ecb194b2263444dc8b2be53c5347f26626a49d2f4242ae15b225450f25d5410bd49c528d12ee58cb4a3e26e8d8166a3a3614f46c8495f2642948b11b4dc2bd6917226a93857a9a26e5152904ca4e888a089b25c2aca29291112e46ad374ac5542f4a51a24dcc2a66928252aa96529a4cc2b95f484a896917244507)
(k 8 28 0x1372cc08f9852043995b26e53cb08ad504949424c43a9334d42e511155132548d10b3294504791112f416611b5054f332236cb981242574a8890a9a5942748d9a22829489a9321024d909284344790d2444998bd494a28b70d12ae30a574849532262e62e68496f2bc50d612722424ccd11314dc4bd2914759c4c4a99092ce5c4acabe1214d5571292ba5f4b89692cea7a9647c4d43394f17a54cab8af23e4449992946c4844c92526a47c88a8a0a9a3e4dd1b32651caf92f2ce5c4ae857a4215e4454d14d2b647c9b9630a64c44c92e14d2221844d8b72cea29cd32e584ac94f1a24dc9a91b55c54d6912f24244c3ca1226299a8255823659cab33a194af95516e614528a94c45353323e5749389aa524e48d09795e17a2ac598b72f633ca78af05c9370f63444d89d0fe938ab2665094725e9284baae58424e33cab84ba9a53d374442845591a1374cd290ab2b6908998af2424a4aba8a4c52b))
(br 146
(br 94
(k 8 26 0x61c849512ca2de16557d3316e26cc797f1530278fa18c3b90626c444730292749a8b32bc2669c90922c4f8a6a9e15e13e23cb39068d812e9994d2824ac3f9352a246d3733d1916f16f26e26caaaba4acb39352924c4a08b928a49d2f029a960b7a12578d126a15ca48b914b57ca2a5e5545296708caca534a2a662625bca297d29aa78a5a72444045aba1c97f37e999a5256514c587313e4249a92f4dc485410a529e51cd2a3618b53c4d92b56c57c46d4f13e19c9589b2ccab02ad212c6615472be3443088b0d15a451cb30a5a661c4548610e6a79451215f42bd11282089a8ea58b1282554b4a721164cd371450955bca7839b362a454459b0a15e208a98a952c2bc711411f44e48307f34413a19d551664da4e09f34453d650c21ec8c9910e2166908a4a82166578b146c46c54c8da9e554af9112424bc95ab65a89383ea9e26c2f8d10da33c528772c65751f)
(br 82
(k 8 28 0x272a7829ab797d0fa4c55d13a0688af2625253353cbe9562deaf8a9aa2266d58b90d10a25f45913e4449493516f4bcd30aea9e274588b794f25e4a4d30fe29e5789f29a8c84bd4d14f12657ca38af286ae98d2fa2743e89f292a5899949514524b317f0b734c4b93314d2fe2cc50b2a1dc679531852565c84b90215351cb785bafe2e4ab1632ba4ec5c89da965b5350d3445210d12428f825661d595749485a8af8a38be554c594515d53d2b0a99a2b384599e998688fe2d2be89893a0fa4f853d5d2a663c3789f0fe2754b1664d53709f05b99112129a5a9112aa5f45484d13a478970f21ec498af0d12c4194cb14d1f41f4b934c0b526a5a4d134ca589924253c3787b1261e43f89715e5f43e86528424420c650f65b43e87f0f24445792a0da4d87703c8ca274b307913a40a4e0b32d4699351522ac27c408592748c9652924851b)
(k 7 28 0x1a64449a9290c08af0f62e4559852fa5bcae9632a2888479364241ecd107546434d410b92cca294b12b4a54d27246c4a49a8464754844d5692ca1f4a0ada1324e84dc958af2965154d2c427c27c8494524229a888cb15e698c316e0744c8a916626a574a09112421942f0fa1042bd2b13625d5b)))
(br 90
(br 132
(k 7 24 0x16d5a4a394f08d30c2fe5685688b234998cb15e25c3289b2864848c9133044dcb70d16844c8b6912232182568ab2cc2349793719656ca18b929253c579335341a25349788f132544751120eab486924244c959a111a93827cc11a22849092a11b28e4bc4bd2b504a78a8847ab69b89ba9a13746c599a250c56d2102ac9f20c4bd3711e26c89a325e8478535274dc6894729e22ca19452c624e9091b26634d11)
(k 8 27 0x28290851448456ae68fab62ccb394b16d17a2b48f8d1116898ada5e24ea7849c9f12752cae87122625c8d26612152c5c94725e47ca991350c2c6ad95924eaa8b19671825e4b888f2ba54cab93b2a25146988d2b253c93846a725254d1a92aa958534d14dcb4810a8d9064e42f49b89b11a23cb894d12e4e434873156184614a69210f6284d1090a9a2844d252b685348326e5a54529e15e53c978d14cc4a41746928a388a29961425a5132ba2b5191550a8a6e5ccae8af53434d691375144dd1b15558ca089d889a8aad857a8653c9988d94546511))
(k 8 28 0x55c65c9796314b4c42f94d26650c4b84cd414ac528504af484424b798544cab29e2428f9390d189f11e418af1335fc3994b31a33cae88d12e4e4a692125e186348b596f1574e49795d08b10699861a8e2969bada0be4e4a995d29646c304712e250490845a9ab18a59213422364dcc34c422d4f17f0834dc47854d374c4c28ab8c658c2ad3304d16923c4d84f92e1fc60825d375ac3185595e5756d4243044dc832ca4c4a694f2a658c2a86508352c5582528619c498b794b08326e4291669422d5d34452cae96128a30cb393744d190b3039a124fa4e24e27c99)))))))
(br 131
(br 130
(br 104
(br 140
(k 3 4 0x1434a49d953)
(k 8 33 0x2dc3b85444fd5d2a6529ad22616e488ae8a328434c9315d674d2869a664bc16e5299e1d44fd8d4a421c3ea8210e1cc528932c428c8515d2824a89b9520aea525194130220413e9b8e61b4b498d0ce54c49895152628948830f234c4a953126674b496a0674a4548790b50a55b45b8a91422446d0ae94a8e83c946598195412a25a4ac98514234c4a56116a5542d56d2ec2baa097a11a24ca89691662ec4a8b52c2a68628598338b8aa29b85a9064384c922142234cf0b51a64a85d97a0b71fca68bd16a4bc4a8a30b70e62145492b34c5994a47a4e2fe1435656d3025a461d5115d58c9d845a5e1745e94d0b19912e2ae9572aa0e6b68831293041f48509f16e469812f232ea089ba9a1e42feac8b194a59c4792f3665355103ca6e5d86093f63c1cc9f96f106b58bd2d217b4a49d87925e57c2e8bd29a5acacac22522544a4b70e62a4d349cbe9862c22b28ea9603baba4ec2e94d17a21c5b97130d49))
(br 149
(br 138
(k 8 23 0x9c8255592664ec5858b0b093f255452a6a68ad94918a54d9d16617f2d249cba858a8a28ac0953534d689f9661fc89ad63025c4b51822642264ecb885b982948a905d644b4894ac22d4534b31692c29398b0cf0b330c9d92f12651cd511331451c30c9723c5249dae657c4cd5357416a292182a298624ca38a32665dd5d1021fc5b8c50578b35149c99e11ad68b095949c4e4b95bc22c30d6b1292e46a8b5ae22e2c395515311a28a5c8b714661d6f0af3142e5792d233c25c284af13e54c4988118aab89d8b949c30c599328e8608c52e230c574608d518a265610b92c44746d24e2a42c4af0c1234d3)
(br 156
(k 8 30 0xb91a6362584a08c10f61cc5493f17213a4d9870a525c2298f1264a8c509d2ba5b82555d1842546d067952c6850c9f96e5e85796a0a099e4fd2727c1412e46f0da14cbd8b112263c5e8b714a5982044e8d3172a28a118a61c498972822925b95f13e2d45993f0da458978b5127505130cf050a8226e24462aba29a5ba4e19e4f88b1276ccc78b52342e45e859a829d823d5925e4ec29428a52104b88590d2244389411a626c51857982314548b529a1a62d45047d514d98ac8528fa5c822d6f2dc2ba4eca50b7634d99770b92a48d09515e2946cc6d25259889b1e2f4c3)
(k 8 24 0x16f0a099e159644c30b14dc4dcb70bd1862149b8d31aa28cac8812242dc9d1696045346089d2442dc9b0a0a9a564bc97212a274da8b11f472c5c85f295452fe27e1f457cb916e34cb496717a69c5ad531912beb7869cb9584574a996f65424c584b7a822ba9d95315d2d6ac854cb5a82da85297b2d65654d09315e54c4e8992d6c68c796f2d654cb51610fa276a08810de2742f49909562c5856716b6d45a9531e4172b78b499e2bc3ca6607d584ac95d079294cc8d35e434c608772ce24c4b89b13e2c45c98d29a2ba5b89917d4505ea82191504af8972746a9370e613a6985b986234a6aaa18613727d4113a2bccc9452a63541f4cf0acb22488499621592ba4f9822822dc99050ae23044689d16224c3e85496e3884c8b91aa4085b8c32f4504d304fa822fa3a9384aa521456045c8c09222c4698a11454a4bf88d524514b09692264ec5e8aca3a50ca387f27e52557)))
(br 94
(k 8 42 0x53c18293aba09b94523c4f88332252ca195b2ae60cb295f19e9c9811821846a8892d2274349552ce5ac4e49b1328e8c288932226cbc89f96b12612c4e8b09371a35144e9b708f27cb749c5148b2321a54108c91d2bc2a9670a61a49b96b2cca38574b5a828f8a28584b74fcc397b2f2664c597d1aa2745a88b2b644cb394729e4dc8ca7616a31e22627ebea722cca3937296ae91f4bc474be9632ae2723e94126e47ca393f13ea982dd2728a59cbc94327611a2744298111e1e4b593b0f659d4f23e51c4992f13f2ccb90514deae258c67a3a5754901f5273526e4cc9a131260462919322ae9532922ccaa85323e4745c851153276474a78b916a4594a2d214a5c5392ca5045041f5612c653d6b2aa14a8e8bea322c46a94930c12e29e58449a8a9795316a5046196b28e2dc525371462eceb14114a6046197f2e254c9d9670a0aba93937033d91176614aa93b4649ba722c4758b927e52533)
(br 89
(br 140
(k 2 2 0x52c5b515)
(br 151
(k 4 10 0x93941127584585151272c2949432924dca594f)
(k 8 28 0x758cd8b5a6e32ece8c131a9f87592e4e42d49f88f54c518cf1720de4eca48bb2722e4a089319e264a195e2ba18a7596722a33c9bafa22a2945c8eb19e554a1a8a29a4e449816e51a7e57454cc101c462aa62e44d8de28a6a89316ec389cabe0de275371223023f83f8a629a758b153c53d512961592c26acbc94b2d2a69552e620c4b89fa528a863c5289310e2baa896ab3894a7608127475887366534b586296e16eb8837ace2c449a8201913a2dc758da2445295318a4ca4e14a27e13f52c49a72458972d618a33caf14f27454d950a7a72bc84fc8b50454c4d87127659cbc96b12614a5ba4e14a314a09320a14fca58b88b949cbc9aa8e82f65b423d6714d6bc9da4e19ccd893b061675059305d57ca4a7e4749c89f8eb554112c38952722e4cd9732bea786aa2627ea188e91627e2844b95d2aa5cc5855f045a7ea789fa7627e588c11d68a84753f1163ac3389f90e2dc4fc9f2ba5fc1f8cf4dcc3)))
(br 169
(k 5 16 0x14f4fcae9412d626ca19472263048c93b2524dc75933)
(br 78
(k 3 4 0xb734c5c8eb)
(br 159
(k 8 34 0x514eb0c2224468b92724dca789c93730cb582e48988311e2949b96721c338810652ec354af0fe9386196209b9865ac8a94921cb50bb1865188a84dcc33543d88d28223c899471022945889925c2de295392aa544a38990b950436949142292ae88eafa2ec5a893a8a2728a93b2265b8a08d50af5151f0b1ac2524a594329a47416d22cc50af2d4a894d27217ca48832dc16a5da8a30e8f8948a795e57c418972e43145280f94266c4a83789b07623a529723060ed1f06f14aae812e14c6f61cb094515c5ec378b920c47452abe28a4e45d022da3176af91e61814d23a2a4508b1302215712aa5d4b294b0ba1fc5cb06a79a305f56c474a510221c4188b286264a488e927574a2a6e09b15e2525c9bd11e2ec3696e25442893ab20fa5a8585276cc9794550417220cc33ac9f1452b22e533)
(k 6 21 0x6aa662c6758b90a29714753904ccb9684a3969162644c08eb2e64e4af92f5345757d0b8a2a56c4c8b528a59c6192f34ca09752a22269b91f))))))))
(br 138
(br 105
(br 98
(k 4 12 0x23c172b384792a9588d15a644be97f19d21cb685f)
(br 167
(k 5 14 0x988b4a662d24a94516215a8ea926e44fd8f1475cc2945aa7256c8c92f)
(br 144
(k 8 25 0x5d8b70b75149894a1dc22c464b715e568eb08b2965cc3b88d0e64a452c472725c81726a92e14214a188470d64583eaca4e423c5d0508b90ba40ae61cc19e5095e17233c750ee14a5d8528af2345cc8716e1725184c4b92a48c9860c32945b88725e5745094724e4ccb892930415e618eb24e4c4b2871182448528b9a4e24c5489397222c5b4992ca2ba9897115a54c1861e86515a1c4b88992aa2a54509894a608eb2542844a82a4a51862644a49523c24cad15e1fcb5)
(k 7 24 0x1311aa08f112528508891b43e9520a65d87f06f2bc2e4771820262b9a565548c98659c9f87f182528bb2540a12e44087d28a464951aa5885090a1aabe85f53111e172525270954a47591a023c5092a61aba2dc589322e61161692a4d50c3916af85091a9585ca9656c94939474b684a86aa6230422cb92524647585b94a56823ca92d44ac9f97b1123545895f1822f6679391272d475aa624e554a2953131634be95b2224742e87d2e646487))))
(k 8 34 0xaf13324e4bc598959492ca53ca3853d29534b18d528a1743e96a24448450952618b08a32ce4ec9895915e524b90379452d4be96729254cae8391522ba8887510224c2e87d2b22949523a2aa4c4ac91d12ab485795a0d549c4b9432724c44592f26647446a96186ba89596205d2624743e933132234a5aa6628a492111a264988579212d42cd6912152c8e87d0b92b4b709492b12a5f4a793b25e4e4388a10ce398528a110e254652e61e45c8d52d214252c389690ba354b333423c2924c44c95b30e6196716254c5a8ad12a314eb0ee1fc66897a965d55f121172354949454fc6089789922253c5a89f2be4ec9c95916249c98899a521294c4ab93925e49d7312926649c9d94f2be23cb888b2725644c8b115250816a3689915a204b0975484548af19a53d5518261c444524d54fc4c56923a5d8988a68eb14d514a996f0c33552105a9aa94875a9e29a9d86a8c11025c5331628c89094f0a54cccf))
(br 142
(br 144
(k 6 21 0x578bb09391e28aa0955095972af81064b9166087310e1755057f05c91667823c990de33c3b8b91aa57850852a7e1dc5d87327249c354af252234234a9282618548bb1864a4d134c5994310a27c668bd)
(br 164
(k 6 29 0x93814b674298b106330d2717624cd11722726782990a11e958771161fcd315e2724b81a2d294a5aca793e0b9294b30a1594ca8aaa8224e5e85045ea4eb88699aa2dead8938938d534c4d8b32d62f545)
(k 8 29 0x34426e21cd10c14fcca94112b0ea2e4be94b0a34fca998a1a24e895a8a16e315690a1354d30fe2fa504ae9530ea28c478ad0a52dc3f94b2aa2c46688925c4d8508d10f25ec66868aaa294bb0471765e8574508aa8a130c5e88d18a9b93e15513f3146187f17658cbf9730ea5ecca89f34434d8d30a25cbe8853024ec315411aa515290b928257850869a6e67825c25ccd0a1354528c54dc2849d15e598ae830ca516e54c1fd7315d57cb886298224c5d941047a7e204a08c32ba1dc23c832e21c43a9522e43145c941274d305ea6e4289f28a18659812e2ba4197a57d532da5f45c5370de274bd8a9aae1061a25296626ea788f9762ae6184795334d190ad8a54fccd0c109334c5c8af0d4a6e5e45899129e5a4a5a7e654a08a92e2274a14e427567)))
(br 140
(k 6 29 0x29a1bd534458b328652ca98bf9b5346234d68852fa30d6b11f5d430c7d0a395f10ad18a916252c8fa8a989aa56c89929059a9a759372761d6484b50eb53c3ad6d2821d6ae85e96e4e44f8d1)
(br 136
(k 7 31 0xa7a6e5aa4e668c314b5744dd3311a47c9894105ad3713a4a453c949631462a4ad8c3514515653344dd5f1855e43148d27652c515212ea2429988f17d50449d130c52bcae861a3e4c53f06193f2d52b09f16e4a4b391f13754cbe9732b658caf9a2554678d3)
(br 143
(k 6 28 0x2622a49f92748451c28e34d5d0af30ca989d1822245c8ae93621c518cf11618694a4227caca8a5ac34cb516e1a6a0814d3545a87f19e2c45b939116564a09a6b995f13e2f49fa5623424e6a94218ab48d1)
(br 160
(k 4 13 0x592d469a529389527251cac93715224c44cbd)
(br 105
(k 7 30 0xc30b54a404a92f524a395b554a284a8fa28a418a295523c2353f0cf24eaf85d30ca589307d13f294af852aaa2a44c97628a568aaaf22740c1abe11c3993f5344398624c5794b2e42fe4a8870d620cc59873461e43e8b9142274c088b2ee2a42e9634cc0d2aa9452d4294eb484b694f3549c8d1)
(br 103
(k 1 1 0xbb)
(br 98
(k 6 25 0x5ea8a458988b90c24ec9c9554fcbc9271452e2554b193b2ae49c9c8950b659d4f0fa27e5a92f2661aa5489f0b53444c9692be2349594b)
(br 149
(k 6 20 0xb8a8a4bc5e95f13a2044693f2ca15e49c6695f12a5345e92f1874fc469332c22c4408773549daaa266ac931)
(br 155
(k 5 21 0x35416a60c2e5532ba2544684f8b32844fc972aa2d653cd511e2ba5685ba665254d4a454859a264bca28bd)
(br 180
(k 1 1 0x8d)
(br 175
(k 6 25 0x24e16a2cc3342a4c30ba1f45c94b0fe58c2d4bb2861664bc2f95b294a3845a622542ec813552109928c9d85aa723443b82d4bd27cac8b1)
(k 8 33 0x6a9474c411e097afa0beb594732256d4529a294af08f26cd51122744f8b70de908a327628a9c9270ad93ea785d95219a2a5331622e41aa4a4a394f2965d89496e4ec555390cd252a68554bd49c2a45e96d2a61f43788317252d4905ba425189507327c608b12d44842425a96e4685a85aa52688a114512929252885132116aa8b117a224485331522e40734a42f4899470a52a4d55545b89f1122e4b50894c4c30a18b519a27caea5204399a2525aa9a9f8939262dca3894a261d69d816a6693f0ad4852913a15aa6a8a2523545d14d0d549c751210de4085d955564335310b50b524294931186284991622421312bcd529e1aa5a97a11617a0759869f95713f49c2d5131726a8a1aba2deb9a425649d83ca522524fc7509099a54c8113124e4ecb9a92252a78b15f416b4fcbc95d2626aa961212966a8b927653c609134bc242294a696a274ac93f2629c827483344b3)))))))))))))))
(br 103
(br 130
(br 104
(br 74
(k 7 17 0x13730c2843787f13e28c5497d29aac98d0ce30a5643385ea4a196b78284bb17a28c92a6e11a534aa89b14a2f44186d2b2b085e8fa2361fc5da522a41f44fca52c41369a8a931a5549288f4ad27127094a4e2ec508da46c8c97d12944c3c88d1272f599)
(br 132
(k 8 33 0x25649c5198b1362924095b0ee21cb197d2960b31932b6c89531821245e852aea22428cb12f25c429652a921e45096d4741862f51d1822dc8d10a5ac564b787f4d42aa8e88d4cd372a214654c3fa2623a5d820c4f9491464ac509930c322d372b653c3b89b2a2ab895a5e27e17a95ac20b11762f46098d4dc524c593330a5eca892f294a99351495cc2cc7115556c339570d626d1b16f0b6a9613eae89aaae4cd371515a4309651355545552b1768c8a592723a23228c17d27294658bb2fa5854d0bd09387f4dca787710e2ccbe91d2944d94909b88716652916039a3a2f53728c4dd1b052841a4e9b96e23616e998a6a4e3a845a5e2ed25)
(br 176
(k 5 14 0x4d4182529811222e6294c38bd19c2954d29626ac28a88fa16e2f4a894d25666423d2915cafa4e50c49d59)
(k 8 36 0x9392930e3043f8af9160a349c4289385730ca183b0b111c2987d159116d598d1521cc2f88e8a55d48f87730e1e45d4cb1290e6464a0871112214c10a52cca4a6e0a54dcbd08b5a403988b4cd292825249a83ba7e6345ea6eab893894996b184893f13730cbb12727e4d89794117a32646a262260ae91a93a6e10a4d9552b611aa789b97a4bca191905089f14658c852de4d43a8b71366352513753445829a939354dcc396312526a57caaade4bca197b294a489a96f4fd5113325e1dc4595f2da5345e95b2ae4fca184d43049a90a2b28e94d1292343ca4e11e3b92f11d4644d5131272f4a4a6ea585289986087d28c4ccbb1634942c51d0815344ac899370fa5e856447505270a51dc2443e8a514f4cca494327e3388b54cbe8528812c6292ac86b1372144d97730a5eca996925e544949251374d48c89387726e8f88e95956d1b))))
(br 94
(br 91
(k 7 22 0x274388a78e619c3c94b0fe08d2e46b26e1362347704da263e89982ba565484b9272264784b89b2ec25d2512b136194ae92529623c998670fe1c4578c120c53d1f14629e2120c2a0a4e55445933127494ad892a8629eab884a6e2128c83ea3e0e64e895946408424398b09724b89d1763ac5d166266464929890ba1448e828aa23041363ea4e47ca5)
(br 154
(k 7 26 0x5ca5e4dc26d2b14a1c4b095106746c758308b32724fca797312a55cb38292365844f955152514758be95e1d62a53714a545270b313e4ac579b11361665c8389523ac3394323226e2cd1b12b2260c4548670821dca88b311e224a530c3625852714a50c45a3e0b94ad331392661c49b844a1246d25)
(br 82
(k 6 18 0x574a2842a5649c6184ac7d23622d391454642055523e04460447a6622647c8492b2aa624998622663ac93882494a889b9432264fc20d7d272236d08791392245151f1534645c92b1022884189b0a644c459093043051d)
(k 8 30 0x53c7586193949ca1861a262748491924a2ba26e1743e9730b657c4d9550834e45789b85d21293825a9e9589cafa28ab394b286544212959430ee53ca4a2612b49c2e884a9e928a487730e5dcab98b32e5fcd494b2da614b98892f6554ad9392662cca887924a8d8424a79132369b93946453c8487d24aa989ba3eb588d10909bb26a08670ee56c2995728653c27ea0830a4e959551275145048b13954c4251b0aea82524e29b30a64bca9a3e15e8c84ad2713a14c459630ee5248d91f28612e9793749449c9b8eb4cc4ac9988b2324240ee9b85f2cea491f2aa29e92b1e14549c5d8939371125f49ca7e52c0c264c478b349c57963296554ad94f29255d4128626e4fd3313f1dc4ac4d8b31762989ba3624e194b49492124dd25133236575190a7a4e8f8eb5ac81))))
(br 149
(br 142
(k 7 18 0x1711092cc25ca909114530c54a4e04542492943274698599960cb55c4952723e27caf0712b24542c8691a612e9395b1591422448a8a52a4599252e4284234a918449c9b852a126085494915ea08949332ae54c4d92726e53cbf8cb08e1b449cb31525882bc9b8370d659c4d916152a79250b91f48f92713f2cc308468b31c42bca108d504b7)
(br 174
(k 8 26 0x2bd3928a53c4f92911e4bcc99752ce4dc458b59373325d557044ca52b65845796b4e4a29673269f82b22949549cc1060a4e23d351751594fc6089ba8a27455caf05f0a5305271274d53302fa4e27c9791f27e6a43b86f045284b38530d61ec28a4d95228a4593711e4083544e95349c3c99930253ca28771274ccc996726e1024a4c08692721bc4e982266ba99627e14aa2855d3926e54cd59893025e4b88c32c2102a0999182938579331dc2ae25d3322cb10cb24e62cb092910626cb70a30c326e2184ea4a64c49d6f0ee59cbd92f29e16e459661622042c48f24e4d48c9692aa5ccaf9531674a455d2f0a13544fcb317553c22ca796e8a80be4193f32659c49c8f09755c978d1a3e1aa53c772545b9a613a27e9397325e57c2749395b0b664c65a6e55c3e84e94624e6a84e92e0409625288f26a25c6193e1162e85b8af2342744598234d09)
(br 69
(k 7 25 0x1a3514aa9492be5a4949372822b29c99f32a28ac086d1571812ea26cb49614fcaf99f2f62cca99671372eac68549a6304578670a2a9a5ba9e142455090535bc428a7a5e0452cc6082f8452e44d8a912e04da7228c52a9ecb852a5e4e91f)
(k 8 23 0x2660ee55cdf9811022344f9973264dcb38b72669f89f9332748f861a5e1a616e16e478c31421ec4d8a28b628ca908e15e23c672be11e9b861ace22a4fa9e13a13a54a2627e30cb30b91992849b89f8d353cca8a6af2152a28548a208d30c578e22c430cc106995e408a68b9092614b38c11a64e84e49b8792be34d4f3464542548a881584d8857af26547d0b595e14c4f88f26e06f5acb907d2de4dca2853172ac8510812c4608a69864d45ba820a92344d4d583caae504ce88d2545b83688d304428c20fa2a44883051513717c3ca9a1529aa6693808a50434d4f29a4e8b91aa6b49aa4e4dc4d5991b10a793a4aa665d497a4a10a0b72cc488c11723545285d49c3087722a55c4dd3508325c3e8d326652509))))
(br 154
(br 70
(k 6 22 0xc10af09f284c311f46ca888f1462363b8a90b798250cb902495e408618af1292e5330b90dc27c9b88a15e3885104da9e4dc8b037a4e5b85488312e26c478b713e308194ae952488479d617226d09)
(br 30
(k 6 26 0x14f27c8c9130ee23c54951136224a528a5c423c1b5331225d8aea4a12222860a120c12546589b0a2578a31512dc14a535512cc15eae88f0aa0e44496d1462dc3a9091c43086090213430541)
(k 8 27 0x4883795e584458478a930ca88b88325047581b5592c23ac5189b1165f43909396628853c898c32540c8a3136144c10b313e1dc4d8a91140de508aa0bb1662e8af5342cc410bc94d2a4b084113e1dca49192da224999515143050916e0950f22442c2938ca284459190ce61847c652bc0a64a91b1dc535511372369284591309c9426197611630c9b09b4cc2bd09047986494999510a21dc8499611e254a906d08f4cc8c96e2124082ec244508fe22c518af5745748128a0daa691b2cc4494a0c3254194b319614422c1065298624e9293310a46c2cd0928410e488555c449c4108b05708b2044791b284848a31612ed6d1272dc22c5d8b721244d190951dc29489282268a79492862868a8c1272424758a930a26c9297214d2944540c130ca1945312b694a24e4089b02944c524b9272b08b6a662a48492511f5442894114121475)))
(br 159
(k 8 27 0xeb65c4a9852b653c8984d88d0ea184578b713a2e2488d5162294c092f06a254aa89ba829c81f54f0a630c4497d2ce514c492f29a4548ea4e15153c4dd4147c07d11e26c52a726d4a28910ca604d19552ce5048fa3a3ac4a92f22c5156b0be88f07722ca0a6e55c4e86725e49cad8af30a47d1b0478ae95b28a53c8dac208d46c7711b2ed371166148a92f0c31a6504578971060a6ae8359168f849c5b26c61ca785d2baa193e2ba49c47430d4f14f22c1bc9d09e28ca49454dcbf91512759c0da4aa82186ad84e8c306f4e44d8939461365b8771768985288b29697850831aa79814dd1d2822544095f19349cc396b0910ae4ea3659829e2c45ba3a23a3b96b29a354d485d83b94a4f8c12a22baa2a6e26e4088e95d2aa2dc9795b5044dd671376ec1dc83127292b098513613a4bd131274550914f11d46d33)
(k 7 22 0x13323614f46c4a93319644d371a602751b53c898bb14f5253924e2ba328a4a8a2923c9152ce4bc29614a8e8af524c394113a2b228240a4e26e41a125989b82843f8a32ba8e9252525ec8a86730e2bc2a29c844c9d5045cd3749cb32663782729396627441919084a929b87d11d2349f12525c23a8daae058a3a494a88a1294a096113650c94854a265b91f))))))
(br 105
(br 144
(k 6 27 0x18624a5dc9d9454ac534aaad6594b689d11a0af49ca2a2a4a427695a2218657d1d10e3225b89d91d55c5557f08f9252ae5acd556c30d8711205ca4aafafa15aa094b1574641864951f18249c578874bc2b535)
(br 78
(k 6 20 0x971391d64c42e89915b15a1c4758730852565c94111a4bc8f12b2bc8c9522c44a85f03ba566a89f09f3044e481)
(br 149
(k 8 24 0x2768ea6e2bc1b94f08e19c292549611621a4608af2629382e51d1ac448478b915e4243595a17c0b949cc30fa4645792a23a948938ae16e9c92f10214d0af127534972548e8a796e0dc2547d12723425406e204a523c3e8a12a4524a28b923ab98af8952b423c4b93e07d20c5cc8f11c1029388f17c2a4570478af2549490923a22c4f8b71863391909f91e4eca785f0ae27c579354bd150458d6ab82bc5653f2224744f95328a2dd1526e494489352ce64cab9091dc2943a85092e29e4e41b51524e6182662e4a1494389311464a86191a22a22a5c8ee24e20c811394642324a8b90ee17c9d94f1321f4b11651728489291222a5685495e6a8af88b2224649f9691192551f)
(k 8 25 0x1f4508b909c9aa47c1726a91e1725289cb52272ad81726a91e2858508f1421dd2513724eb988f91a8e9110ad11a2dc474a527e19c3895325e5c5152a422a989252722b42e8812824a4950be22a419191121aa2e429a9285c93729e8e875131254a911d23453ca31732bc8c84e5292925f445933232b086a88f2244cc2548e91e5684dcd513241822261a3a25c4a8eb28222c308910a2234438af2c2264548890ee4f8c108b2925fcb091945423a2928a91123c508892dc2a449d1520535))))
(br 138
(k 6 23 0x11b21d870eb0cb1d62cc8d8b90b65a453d1361c4ba6a484a584baee57c4cd2b13505714b4d4339872aa32cb9a9e2a44f95f2862e44b9212a6ab88da9208b464b710649c6693f)
(br 140
(br 106
(k 7 18 0x468aba6a3aca894515746c166a79421f43ac5ea66166af89aa4a1374e4998672f6514b985b4ac0eb1bc95a9e54d1f0b313a1dc3387f1163ac958af20c4e45e8b10fa21c5d9312f61cca5821d3754c758af1364b85292b176254aa86d1625b4a88ad0fa49461d3312b59c2b4b313a978458cb26252c598a12aa20c75913157514569330de5ad21)
(k 8 30 0x23a54cb288e84cc929065cca695b52ca0852aa668898ae208b20caba6a32c21c5296644c25d511411414d46586f5141a21f4bd13e2cc308ad0fe44c9d94d26a958574d10ea584a085da6a2ccb89516c42ee30cd12e2a188e8b291a54830e4dca5a3a3987f09b2bc1589b91623a958888c22964f8aa96614a574a13020d12ba5a44589f17a55c94a3a5d85b8c32522bc3e84e9663789aa9a26e4acaea8a13a928528af13a5543889b28a494a91335454f0bd254068a3a9987529625cb694f226254a292b4dcb885ba6a9c859c3b97b0f24ccbd2a255cb09393424ac509294bc2ea689d60bd4dd1b0bd2ae4ad210bd23628441856d3527659ca992b24257c3794f5144e9751d65451f))
(br 155
(br 94
(k 7 23 0x13504c4a513f18688898aca3551d25e47c9c97d2d62042e8a6965222554a095128a1169c9330561095cc9c8532de2257d49415a2950923e1dc54a6a212b0893a2626a274951d64b85cc4752b13949c4253508b3548f8848d62963980e684a3a14c9f9332b449ceb25c3ac6a91a44c12e9aac253c8d972093a6a4cc4451f25651449c84a7e222be895a5e4b84091a12a8982245ccb714a44c97474ae85f29e668b3)
(br 104
(k 6 29 0x10616e2cc31a3a1842d89f26646c6194213c4fc998691624bc8493509e2dca59162a44e8c11351d65187308f5d42b51f0ad1e43045891b11e5d47d06d2145d8cb22625498911)
(br 80
(k 8 30 0x14d204328d52cc6189714127c7591b1325942e93319619a5c8b12721d414a958a796f2566c4b68752829a9431464cc8d84b9aa9281fd2b1465c45d8fa1aa468b71820b326613f354c30cd1fc588bb24a94894b323ac6091b2544d549191282266a995219a1bc848b91822dc9d09a99a5681aa2947730c9985ca5647c8985491e1525189596227e658eb0fe14a4d4bb09f2b4256529821164e84fc9a89924e335712824943a9ab2122b43345313a0872366a8fe2ec14c3f91b29404e3fab6598294b32dd1d)
(k 8 26 0x11e1dc5c8a30da12e1d646c8f26617284884afa23a2a4658c11b440827ccb28a4cd252944a56105c92e27c851355b44ac9292a0295334acc30e628c4f8cb0929092265047592e1ccb08651225c8b7182418608d52fa5b4a6911102254929412c23e86a89a92a3c80a94c4b9294aa8c116e5ac4c9412524244188112a4684ac998690fa4c4848c5a4a21c898eb25c408952361cc519612742a41528e93313a5ac929612265b43e881106234849aa27c5291253c2a4275092a252c9487d0ee4cc8989916e2ecad12b14a24e2943986511a1bc3b95d23e1e4998a61724cca913212e4e87f0a92dca7814a9392b0a24a4258b71221dc999065691b09716e2a4a30ad2ec265130be668b3))))
(br 86
(k 4 9 0x9085d91e4bca792929a1f484965)
(br 165
(k 5 21 0x9289294f2365bc9f94d2ee56c5b99a584aa8d12624bcab94928a2945e8d5)
(br 147
(k 7 27 0xb69212b254ca49391863451f0bd474949092562cc23e408b34942e4b0a261423e88e92b226424a491a1252849488f28a5245ea9a0ca942a091d1a2584c788f2fa5245e9452124455f2ba04ca4a4fcb894d2562dc589592848d91d2ba58484911252344479452922f5550929662bc848d11822dc34911162264ae88d12e27c4791314a5145e93a282694da8b73225b4aa95f2a621c2986f25252490933186534688a911e2753102d32c47cd5)
(k 8 35 0xa192e4d84b826cbd2e6545410bd28c2e5970992945482e44493f61caf1871bc355290fa0ee689391628f89aa9e2be2e57707d23c4e83029095f50ca7aaa292ab84fc5499a5a4b98d12be23c529421aa8d8cb16627e8992b0548af99aa19732ae252a08b325647d4d09c9d613622408350cad94126ac39422b69895711e2b62959b2be2e4598cb22652495a7e272a789591f14a3446f0a93543ac998bd25d1d0cd42409f89b29e11ca8a6a8f97a1bc548ab921474588c30cd2e42547d0954ecb288ea662748d92929a5544488f44413953c97b0e25d250b324a2f4b7)))))))))
(br 91
(br 147
(br 130
(br 104
(k 8 24 0x8f847c3d2a25c4469a650427c17c9107330c17c7d0ca2daa899307f23c21cb508d5dc2d5250424299514fcb989f1fc0ac1fc574c117c7311d30cc394a9b8b8ad21122b2554c98932ae53d3716a4949a8a088f5348f8528d662c4fd694ac13ea68b494a47440996039a129b892aa214ab497a26c1fc328c10ae0fe9298b2d2544a39350ba5045e96626a2968495d2ee55c8f89ab128981963055d30a654ac96d4d44797133a2f4c09b333252c3682d0aa1f4c69095841fc8f82da6649a94a3f8cc95d2266089fae20fe598b507d315370c1614c385a92634c305630a555529)
(br 149
(k 8 23 0x608e61e42345992268cc53220ee5785f16134c4dd250c544c508609361666189b827d2523a4549a91f0ca4cc4c94a30c4d87332c326628b31a647c5089b0c51f58b09f0fa366a08d333225c308c30c691a2750926649427c2707d0be2946085510251cb08b229a9a8528a6873304c50c11222743c89326a14d1cc8d2661f4a78a65c83146b0f24fc4d8572d427c13e1cd715bc308b78a66643b84f9726bcb99371024cc4b87f23c1824e8418b92bc2c4c32824cc308b55142bc4e94d0fa2444b8931721728a8a52a453cae89b87d20438955272026a286714507f61c4dcc11843057304d8b94fc528b60892ae40899846a823089913f5fc5a86d0e22944ccc10b953cc3841ae6578ae94f494bd)
(k 8 31 0x4dc5985c94105985998a18a3388f1d62041da9e30453d130a96ec5da6e29eb399316b252514898ae91528e224a69092944687d5842d6b0906172455850b311244c849a923a2d6b69692ce544c294710929ea59932f45049c89f554b193b4fc2e452cb30813ac5d8a7b06614698c527658c530b08b929e5e9572c614cd497722a2a4b59295ec14a14a4796b16a2746284f9722c2514bd0bd44c27d374fd1f0b35cc1845855d0ee61c5997f0de53c9485b26c615251962c21829494f28a2e425c4485998a2e4a295111a0da84861b762ec4c973083166608a69d69b85299629e29a59aaa26e315a90aa8a553ca90b30b31b446a2613e4a48994b2664245c95561457525034d4f27c628cb15e44c4696a13e20c9293610644cc38c10c22264d8b329e16ca595521227e9b83097209b42571047ade52d8526626e6744d871102928eb2f535)))
(br 98
(k 5 20 0x13e19c578da4943c8a3057a6a26cc10ca274445451112247596a2643b8a517a1664091d)
(br 105
(br 64
(k 5 23 0x4334454899474a98af0ca1bc2796725623a4e43484893e478b91095844489d294a385d0a54843b87d)
(br 78
(k 5 11 0x26e152122528af1122b52b0a511f4952116a4a460931)
(br 101
(k 6 24 0x8347c07312527e4ac9b87a6897d242454a52625a4b888728a4783f12517c5c84c95e0a515e548fa5044f877)
(k 8 42 0xa90a94ac498495371821e4be97302e4cc4c84918621c4887d0c20fc179af2fe5148f9392622249f8570892a413e529850fa5dcb999f35e4c444a1211124a9b96a58413e9a9992aa25c3794526294828972418528a912e1b45c9671124249891a12520d2109e09f47caf0b91122b51506894624d4f04dca91425343e8a8a565283ea7e424948eb0a928a8a85f4a9224b0829a5288d2c24dc9c9520d0a4a4dc46b3a4c53528242494854a3a3ad4f071152b884d4a2a3a2945249aa2a4c49495a0b94ac5c51d48414c568712821bc3087d27e2244c8910f23ac690b51252e620c52c532622929b87d2da26ea683995a529a2478a785d25627c7702b59d1621f56f14d1354942b9493265049f8b12629b92904954d30a4e4aa86f29e28c9a99d2524fca528226eb493114b1f44988734409f1cd37304345710a51ac554772c224a52d451122128a8b0a422e45f))))
(br 138
(k 4 12 0x5d945252335550c352c3b8b317230440931)
(br 90
(k 8 26 0x504658892aa0a50849a2398691866a43057312e19466a6a1f427cad068a12448529964e5371375143049b1354840daa68529094d42f44faaa304ae9392429589d1d625628a6d5372a40fe2129f8af0d227ea28a10bd304c28a28af485352b2182949771d62751312b057a9a1d4b38871865dca593708897a484b194a4782bcbd47c30c5314726c2951316217a294be9520a953cbb8990ae26c3288913a508309960a50aa21ca591e11e1fc518670f29b98534525)
(br 144
(k 2 3 0x29456913)
(br 80
(k 7 38 0x6180e63f9b1494bc96d0ce114b38b3344be861a6a54c1fc794dc475490d0a6a2ccd29636745d84ac73304b089b19932c89892a3e34a56868a7e2bca532a61401cd4b17652969474468eb10929254c9aa9a19ce49134dc1fc569352ba23468b3a584b195115eaa868ae2176a086093a13a204a49351a2244618eb0fa54852a7216655529)
(k 8 29 0x4dc4192b1366190924a6682124791130e28c9c8c127e0499125cc974743ba6e5e86f07592508a28c5296647c9d15e1722444488f292a780b33345c8830cd2da554a0aa233ea69930cd4c46085ca125248f93f0b313a4c4399491d44fc7d1252f49489a8bd2921cc4e87d2ba5145cac29b92e2623b88f13653c9f0524338a50fa282be96125c2a89593f275372c62bca795205b4aa8712665344099a4b87511e9b8bd29226e5294b22620c4d8770fa424a799530a46817a2244989f504488a91325444e86f0971520ea848773342f4a511d1f49985e91a23aae94f4dc948af176568d1))))))))
(br 138
(k 1 0 0x0)
(br 130
(br 155
(br 143
(k 1 0 0x0)
(br 117
(k 3 5 0x618a913a234474bd)
(br 89
(k 6 21 0x5315656c4fc773261fc13cd10d159cb99451412f433a3a0c513d2b03295d2da67c4495128a4591d132344bfa264d4345190d149411d296848a326a9f87a2a427497)
(k 8 31 0x60850c7f29e29a39899ae259ccb8c1133224b999313a8e9510c34e45c93b28a11a548448b914a664368811526ac1b45b32609e2f8628e62841bc2e4c518217d3309f34429a22c40a6647828cd11863f93b4ac14a4cca79932ea504d127627c6194515d2d462951095a7e9c845a5217254a9208323a23cb90a92249704784496f13e304b39a22a459d3313a8e84597211e9d89728aa58a796f2561a29997112e2a430d394642942d48f2ec47453c51a121770be59caa94a9589749428c6092b12e2ec5c868a4a9a89582fa9e1452ca9fac2464c58408e61c4a884251d1125044f9a2106609350d12664ad2508f4ecbd13f14d27e95ab605294908f344734cc5d99603f11e17c3387f2fa5946ac972da256a4957086282c98bb0c352ca18d12ce9f9192a212ea297f26a27e2f4689824a513))))
(k 1 0 0x0))
(br 155
(br 117
(k 6 22 0x3f93512625c5889911a1d4329612662844488f15a5145482ca478458a90c350cb31764d489a7e54c5fc4694b12e5a4ab84714a4d49c93332e5ea3a26a514c50c54645a949)
(br 132
(br 142
(k 8 24 0x4cc9f97a14a4494f0a510e12c3e8c113a1ac4193b22c25d5518632c0c322c3ba66398478610ba17c498891222f4609a216f166a785f11e628344bd28c0ad52d3508129e5146097a28ca98a7a564cd190610fe1c41e87917232c4189310e19c5189909aa7e4b99a0972f45c8cb1a23343782314614a618b498a53c9f14b2561564585e92e1065186293e4682ac4094a4cc5189d2844cc6889f0d114227c3ea7e3344b8c12ec29a3049f08d2222e44c8a9a6612eb489323cb89450d632c40852a6a1dcd3)
(k 8 29 0x27c3988129e29e8985e9668c8cb172544508ad15d4ac27d9313117a4784f99a13144cbb4d455d4104c59b19654cbb8872926c4b79562d44ba7e292ac8b10514c514f334ba87d13a5b4aaa6288812e28cbd1864444085e9662e4658bb13123ca79514d4509552924fd4d02acbd514aca6619611914d23d6f30e112278a6aa663c4e95d0be1fc598ab14217a4b8ae9535dc2ad311732ec30c7711953d4b1674cc5652b49409991e4ac2f9b10ce1e458859294169344d59872666c452d9f0ce25c5652b2942b9061c4449112629287d1722644d56d15a1ac3b881292234d3))
(br 154
(k 1 0 0x0)
(br 164
(k 5 15 0x53cc50b12a45e86985198a1b4d1474b08ad16a13e4b92b2a25d4aa941)
(br 162
(k 6 17 0x15917a0811829984793a1dc2245694a27e65a3a352889310bd2560974ac8897329e2ecab94b474cd08f2d418422c2793f4acc513e44c8f8b3)
(br 149
(k 6 21 0xc327e05691e224378cb13f11e4b8b88772825d4489551564e8478be8e9390a130c30c5599a14f334458ad10623cb50b909e334c50b785f0da2b4b89932ae8e8a7aba5045aa3230429e1cc609562d4bd4cc8993b)
(br 179
(k 5 15 0x1690c112e2f42acbf96f1265a45f0de28411943474a989f97227e618cb)
(br 90
(k 5 18 0x27e9c94f1322c4888c11422b4449710d647c479192762725e913)
(k 8 37 0x72d3f344408bb12e559553322a4a997123e2f426625c5d9932265aca18771862e458a7e1e4c399918223c25c8b0da1f44fc598b92f453d4b0652a44e98f09754c54c55861933594689121330e625cad89fade27ea78449765582ad3f1764ec6891f2aea9868afa172598a9a961e4c794a2a6b98a983443689113230c5188b08f6445c89729417c834fc12c7f2d25cc8f8792825c43b9a602f9a653c62a7e50c358730de1b44b88897a5683446688918aa78bd08f27e55c5196f1965d82ad4f22c398c312e27e418418de63d5547408b4cc23cd3344266544bd0de34d5316647d25034d3f19a8e8b317a314344b88be4f84e492a3a5742261cd6534a27ca88c323e2ccaa971176504519a24eca10c50398699533451d29434c5f052a3ab68294bd27230469a9e0d3474c30bd5c41668e8ab2de30ca094d0f22344b8bb2ae5c575099a3a4e85bc8f0de569132a24ed19)))))))))
(k 8 26 0x24a909570c508e94533e9c8b5ada64cb1a6a11a3e86298659c689532520c52bc5da764c5190419290f2234a98cb0ee1bc4c95926257af614d11659d6f2ae574ac94f18a30409b48465a6a2ac438d115228aab8bb0fa30d1925244c28a8c97b2aeb496a24a50814a5a8484a5534588891741532d5351b45147d25615e46851a3a2445c881292152a087734c4845a93a2ae5682d46094d5bc494d3262464ab8a091a1464e949256276688ad2d2a885349c8e62a4328ab2625a45191d2566685048e8d11222428989b13a44426d450892b44c9561350a9514ac89d2ba1b5412d4528a09424c53f)))))
(br 87
(br 143
(br 117
(k 5 16 0xd50888a529e51d4509b4d4bd14121c3546f1412e45889d0d52d46982353528e5045e98a25251d49)
(br 105
(k 8 25 0x23c448a11962745c8a688289da8219455a7e27e6195b1352242fa1951d524c51735dc0c29aa8e2e6414a89610fa4a4d511d2b409514a938891729d8970a0a4ec98938ee09f4145f15a2846a9514ac0fa27e4a46d14a5144795f2929389d32e51c569732f24e4bb95b46c4d5310a511d4d4588ad2a6414a895d4646544ecab8c30e225c478b90ca57cbc8b114a265272ba5451112b14214a4f96a24e53ca096904c8ee1fc5592f34e5fcc98832de27d490a94744d5512b65eccb854a3661c1b48928a2752508904094213b464be86525430d251251bc3d8b98832346589d15f264d51725045a89f27e2b521)
(br 144
(k 6 26 0x11328a9f8a2a9a1764d89d2564ec60812e28c2f97510e2d4ab88b254509513024ecb688f30c6582f4c3196ae94113a8c8535635dc1a3514a997b2de4ecd52ae5b55f1874944949a8c349c354ad)
(k 8 29 0x13509aaae2d217aa2861a9a5c4575772d628aa8865aa653c30c65a4a2d28e9290bd1725348e8a10ca112628b491a1ec3e89d5042ec32c5092930cc149c4d48b4149891114746417a9a95612b03baae6d41dda34d49d91d2b619c4ea32232b786290e2de58c1489d08a1f57b08923a294bb0176d1a6a5ed190bd27c5492b0e220c4d95922632c5c89d25c4ad7719a15692855a3626a93895a624a53918712e2f4529132f253c8e943141151282204a3a4e5744154d0be53c1514d51b12e2ada323a44cad98632c23a62a722741029a8c53346a8b08a7a362e4a68d513a314668cb23aa28ad0d528a959310c34453f15327223a2844b97511656c669772a6354529514acbe860a8a17aa39310a2a728c91157c5142f53f52420a5bc8c91130c6a8b915717a8d8ad29254c4d92912727cb5))))
(br 151
(br 149
(k 8 23 0x508671a651c34d5917a2329a8cd15d494465512f64c490834dc71725a44785f5141a64c4a8a6a494a28b913a33465a121595553f1a157c0be2854727253c9297711623c61a0a24a17aa491913a2b4a89291974e45c94d05f514515551931135554710924ac384fd0528abd88aab218632c468932a22c44c89d15a27cd314548417b23cd34c46692e0a3a0a61cce93118a3350924a2aa9f96129a4a49ca820de11330c2950526a5244e8ad18a20a8493f17235265aae51ca894126264c6695924a48477)
(br 144
(k 7 20 0x75a865dc2744d5952fe524a091517257c504cd2aa286a284ba625985aa4e2ac69861c65c472b64385f0d516a2cd5715726661d0918734c4782942a5153028c95b13a1f44c8b916a34d471555142d4c127e1564fd311152624244d8772b657d7f12528293834cd5524cb)
(br 154
(k 8 28 0x2ec21c4547727e658c50a153c2ec8b16a544668ad0812122268c8b92aa564a79662aaad8598be26c2e4cb97a22a9888c8b311925d41098a32a588c91e143454a593903bac64cc2a5152125bc898a79661aaa5a3220a9f9551d6a388c88c92e4f8309692626989ca9229653c8c8cb9192c653c5ea9a50498a4a1251725a971182234b09450a2ac2234c988f1728294b1aa534698a2a9e2c253c54a2a4c5270a59668d826c618b32122b48d9414645e86596a21230d052962c6aa8eb19a564a292717234d57)
(k 7 34 0x1aa27e49c212584a489d17223ca088d4fc9997f12614a759692ee5e8a29521d628a93aaa62c44d4f2e6535052b620a2265e859ade50c4e9452b62ac988a128222499a4a24a6681563065bcb192e5a42f5871871bc5a8c3a9e898b79521264688913a62cb994d4153913146c2e6939414a4584849592522c44695b0b326c568ab26252d150b320a4fc558a92b64f85a884a0a65827853ca932c8a8ad34c5bcab93314d2ed19))))
(br 130
(br 137
(k 7 24 0x29e9a85982ed614fc6d18230a398b11aa27250439a56166184529020da9285853564c5c9450fa16a27e9c94107d2c2a289314529430c409821532cd25145354614730452e4bd0bd0c34fc6a8b91425485e8d51724a48d059aa64d45a8c10e6186c994128a2e4a8ad20409661e94b18a16c9c8b50fa1bc3388310e23425c93139284588910cb2945c9290cb17a4a93a06112930c388c128a24c5885f254548c516a0934d4731453545c8469021f515)
(br 93
(k 4 8 0xb314aa989b2fe3543e8bd)
(br 182
(k 4 9 0x2cca8aa634c619972fe4cc23d35)
(br 149
(k 8 22 0x9d0972e41bc4c9aa2f42cc5c85e4cc3985b0419662383b3461862e4a689d0b33544687d26628a398a287616c9515915d17ab78ac9aa2cc1cc3b0f62044985b3462e4c991e14a534354911026043f8bd1629286288106f2e4588611321f45e87f28a23ca90608a12cc275252ae29ea99451bb4ec5fd930761cc2d84727c11c9b1410c114a4a853d252cccc93522a24aa68b793e0fa5c811ca6942b085349764c64c5091513a354548771024d48d141474a28ae97f23a2ba59a7616224a2789f16ccb0cb1422445888d0fa1264f8599022decd8610de2542745b2661cc608be16a0a4618a11621844c8d51260f620c488a513224c6f06f1f45bc4e8b91253543e89361c23d9b11a16ca308f18a28aa09810991aa65861ae207732cb113f14a5a42c5253264f8409461125a861a2a24a5c82949f17cd3)
(k 6 19 0x12a575852fa604498b11aa684c997718a1fc698c32fe1964d54d0fa0b32eeb98a913a2e43e8950e21844b881162604bd)))))
(br 137
(k 7 29 0x19a2ba11e29525136484bd0cd5a4438a1162234568c51531b4848c11934a43051514132c54c2f4ae87d1322b4a7835514949151422c4448c1254454731112e44e8aa8ae8ad10e275852da5649499329e2928a8cb2e65a4589aa5a8bb0ee242408a9)
(br 77
(k 5 18 0x2e64a44c8bd14946c2c4cb08916c27cc52d44888312e5843b8669022ec54931)
(br 105
(k 8 23 0xa693f1521521aa3144552513a5049515a126454b9125081294a11250952854f0c328c2b46191211e254990811253544c9211261f48891d0955cca08ad11c2e4b12a29583b9760295253524792a4448a93f37e212c99212a29881bc498b14ac418be0a53145693b14275c4c93509e2c42f84727c484234832d416d2566a92a2244ac6a87710224a8e9112a42248d11d0a94949d07d27ca089587d3142653f09923abf84a8b113e2424c4a689f295090aaa4229a929112525044494913e3082852b147494438890954843e89f26a13e8493108f4fcbea2a14a14a328d51321324384fa122565c94113a2045053f252a78438832d4cb)
(k 8 41 0x12b0fe5551d334141494a494f0de24c4389a9325c4ac9510d22828d87114217a889661112cc2a65e92b10ea087d292a28b91822c417aaa94d2221f43192107d4ac44490a8a6193f18a0a5494b895d27e2e48d99a17a334a685906d23c4e98117219a25ca1065074589aa0ca948588b323651494a2a14f092aa6554609712ba329971154a42f54522219a1949091b2225146095d4d4b329a4fd4b0a087f5246291108f494658b1182208a791b1112e49f2d40a1555492b40de4f8c32044945f0cd2562e47712b22a5f4af8a519a2749491d1aa17c328ad0ee204a591a0cb27ca90cd2ecb0931)))))))
(br 117
(k 6 27 0xbd444292688a32821dc0f26688d16a4a8811221764c86b0b520c458890b51bc47a6a2a455cb907725c26c7d13529458868a3a274484ae85d2b4938d3)
(br 105
(k 8 30 0xda5295f30cab88b0fa504a994914615c2e6529394943b849ca5236688a911a2744ec9285cd354dc8c94d08d13a8289b8ae96d2625c488a6a0e61c49894126e9489913a0e62a4488bb34419c8d0a928c3e8b4935525273142a48c89920a11b2729a9972a62752520c2ba6195623256824e6194a2343b9451322ac4e8ad1520829a2939112825a4a29710ee2b23066894f1562ecbd9532c655cada7e4c4c50da08f5cca79412322acad9314d51d0689252a6274a5152514568912c411d11b414d111d2b4a29791062f86115722ca084a986608949252be5048c8d120a3045599602955d0e65b4a0929132274a287d4948891e314ad89f8d12e68d9570ae3044e51915a5a815f3046294a14a5884795a22430d110a52d49ca4e18a3b8b3a62464559294ac414414c30a1474558ad25c49423c67262504ad93f1561dc4b8ad18232d21)
(br 101
(k 5 18 0x528689762c45492b0c32e42ec8f0cd4a49894949c14a9ba7e26a8889d09d2ac4d4ada4223a8c8c5)
(br 93
(k 7 24 0xa68c50c530cb98c12820fa5289fa3a26c4fcb94152711d57c98858c8e94149c6893118a51525092a6e5342d64e5374fcc29310e657c4a4d1334a481862a46d4144dc9da7e5aca7882a8257c988c51a28d91123220a20a4797a1422be26450a8204dc5f4e49291126214d4111e629192ce54ca484fd1b04617cbd1220ee829560caa4e4446293929a35ea09365a85586692524e11e5aa9a2e4af8c114a4c521)
(k 8 30 0xfe28d3f29a50c9784726e2a4438bd11a24ea081cc5ea4e14ab695b28a5641b45a89b1123154d12728ca18c29529aa0a30a4dca0a920a32c61cd0513710cc289dad2204b58c557416a94ae626e5595f04146d2ba525272b64a4458ab28a0f246d374949c8414c109b15665cb39571429f88b17a8e9310b54440f247492a6e22c449631562d4970d111b2764c4b1a6a4751903981e4a516a1b4b92924e527039a0a294b095f2e626d670fe204629312222aca888b25295817a8ca6a4fc4651b48408728cab1425a44fc50a3a1e42851b2be24e9289496a58ccd))))))))))),
(br 132
(br 139
(br 138
(br 115
(k 1 0 0x0)
(br 105
(br 131
(k 7 23 0x16224cc581b4b9294b08b50c74cc2e46392a1fc57877029d2f22ca589520452c6b08e94e25c358aea966a86a95952415e998d532261cae97d0fe5cc5bd5f5aca3853c498c332a624be96523a638af25e4449e8c516a18ca58589aa51d2d0a515e1aeaf85ec9997252c5b8be1dc294810d3a9252ca3a5a15e6a839afe132444388b512a2c4529472963f88e9594bd2b13d36c12a574b90a717250c589473542bd111632b49e8a3a5a36d31)
(br 107
(k 7 24 0x25a46c26a11a95826a9e4a93325aa4863ab215d5ad430420dcbe91d04a9621c4408210de4bc8e95629204fa929592f2661aca38b59561ec5386331c5788d96a24c5b8b92b420450ac218e2dc5a9614f42b458a621612542ad492e64ac8d92f2624749e97d6043c82661bd5f2de4b4ad0ad4ac50d310e651c5791b1021fd11)
(br 101
(k 6 17 0x3541e49550c628a1ada64404d5a55d2925845cc7934a988b08d54b42c4b9a3a15e12662a5629a4b4bf8774cc25aa79332c2918a98a55f41625352d2223549192f2961aa9aade25a14a5ca7a04a94e2ac5791154cb5)
(br 149
(k 7 24 0x16ed2851d6b29e2ac5c86295e30c6246b0c60b63c82d96e4bd350a393d2961f4a989910a114619062e51112d20413e60aca0a11821dc5b2e652c408454742dc5796218a2e48e8e218e18e518b10c52bc619473542dc2bc50972c784f49f2a62dcc78ab1725a824c9f09f1fc6a8a996e2ac1bcb92465ccc794a0c7254304712624741aca527a2b497)
(br 150
(k 1 1 0x9f)
(br 53
(k 6 15 0x14322215a988b11422d44a8408a78a6142b991126246c5a94a18ca71b630253cc707f14e2ac9715f5ac50d23)
(k 8 35 0x2661dc938528b19162f60f2135351632be30456a62a18a6ab226a13d4914f28691855856a5e5fcc59472a65253314f5bc9383b95e2925f4a3a361162bc448c60c66d82b5431433146a91b1b65f4b4a3a53817c398b091146c23a45852a9e20c8d8af2e4a71b616113e1ec2da8640a7a13553c919331235bc939312fe5ac5789f0b636cb71490811a353c988a78ee25449b1614abe97f1235bc3e8c30c318a4443b8b7246b08af022d311b618ca71021d4d51fc11d3224bcc99610be58d4f33e49c4194e096134a38731fcbe899ace1043288908e9495a43e9021bc3186d17346c29c9f30e286918a78c52462dc458ee16c6d846c62ae661c198b70b62acaf2d61ec870528ad0a527a2345692312a5c8db2d654c30c5595ea196f13e1b6bf84596e1ec970bd94e18a4f58107a194508952d616c3d8db15618cc7)))))))
(br 145
(k 7 22 0x5bc5c95b2ce5a4438c71aa9a95f1ae5345396324e4cc9f85c8a5b1626a6395734e5646699130aa191b01fc63a869f9332be2b46292b1325d4ca99d382614b895958453c49cb111b57cca8cd9654d42dca517253446d7f0c76d426a6694d162cc82c4ad36a5345b8cb27c66c2e4a52ee5956112732a4d4669aaa497d)
(br 150
(br 131
(k 6 20 0x9f8b131c8e91a534ac857afa18e5086394f27a4fc889312ca29ca39632fa204b715f30418e9e8c13145356108d18a334d50d712a5a8478d752c2dcb3)
(k 8 22 0xe62acc71163543c8770912cc4b85393d1562cd5b0c512a618c10a68b12962ccac95a474d709732c26235cab16e564a68d5292668292af92731ca98a718632cb084a9323342897d2ca5085b871166314b68753422da5099118212a58858a9a5946a96a04f98e3343c88312ed08b50e2244228c5072234304511aa9a89389a9271aaa78b72224083888895f1ae0e2444a7ade4ccb29350b52dc334ad0cd4748f2ae304254b09112042bcc505bccd444c89312a65846086598a3225b8ad89aade8e8b09462c4ab01b51d2845248d22258465820d11314a3865a621f4488810bc9564a856858559222d288f3122448e93209ea4e2d92e12a12a53c5599f5bcb10c391e25c53c6b1965242c5910de2ac9a8c11062221084d1c425c9a837956093942e18fe2bcb331c3345a8c3196204629353552b))
(k 8 31 0x2cc12a12a314b591119a9a862d3569cc285792f5744d56d08b4fc4cc6bac22c24f9562ba4d4d550cb385c9912d25854f11e49c29428460855aae6746b96b4d458865891172204568c51626a86aa4e2deb082bd1d50c9f95d524a98538c319a49cb094f46c30ca48578c52ba56c4b88f474658911b61d4c78850e23164a8b313e2b46b8b12222d42ac1d4973543687d08d33a254e68b90c89565099a15ab0a562b6be823cb72568385ad790ab57cc194717954cbb8a996b3525dccf93f2be1c46696d2f2575891223122d57d161264c2832cab304305491621628e96902b579312474588c12c2204ab5344d5271612853d)))))
(br 142
(br 105
(br 107
(k 5 19 0x9b8ea2156f0f663c9089327a5b45397915e5344d4c70ca2e455899)
(br 106
(k 6 19 0x2de5c9790b920e2f25393325a10a8c9812042c4ad17128c558a69b612b162568cb10e2565598e26e504c099726a3b8538fe02f2949f0b7902618b78c31964c841d6f0a7504c5)
(br 101
(k 5 21 0xa795d24e24c958c5294388830ea2143d85592e1f432853a6e1832949797214e578770ab27c244c7)
(k 8 31 0xe6b78c70e22443e8a3266154c12ca1bc83906214619731562e4a788704091b0de10a5743ea9e2faa589e892296318ad0812c430c9f29453c8d20e13d15d25ea793326e174488ad0b91cc4ccb12325285693e1543f91631c6d94e03f93e6088518663c9794f2661c4558b94ac13729ca50c3344418650ea4ac5186f18e358298a590622c329430a52e463883a5636c41c6b04694e5598a10641caf053883ade2de59483a5e4cc2bc8324e5ac20c9f2946d8c753429c15e6295f1021d5070da5347703f85f0ab13c52ca79533442d235a564cc5789f2941fc4f94f10c14e529431724cc638da1dc2940fea59a21dc6d86f15e205072dc2bc8d89998e3d8a592b0688ab294959334dc58855aca1c4378b70459072d21742193326e529720be3a84587f13224c53953102418af08b27c3d82e8d636c27c770b284727a504519724283f89f31c97))))
(br 140
(br 106
(k 6 21 0x30c9710a28c9396f204968bd18a162638418c21bc3c94f362644c086146149d17a4087d0ea59c5683f9863144d57d5041862f5412ac27471)
(br 98
(k 6 13 0x20e50428859aba2bc448a0ae21262dc1a4b3244244598792942ccad98615b31c458af25a5585689124e1221f48314e2244e8a510a6085b8af0a5244cb)
(k 8 27 0x2ad2f0a990235c4884590a9e92b09d4b43f94108b4d42bd330b33442cca305295ebe8528d10e2224b88911425f49a8f210a0471625e97d142244b30e24b8a5856ca527aa99860a504b94aad96f52c6b9332829b854c52d372fa49c4e8a315e27a6894f29a528711652248385e9665bc29a4b49d1462bc9b9ae10a4d4a13045947d1532fa5bca694126e2c414a619a246832cd294f2969e8b30b78af24e5298d2fa53ca9ad241c50d5d0c11f49696d0ea5045c4c2a9a2d2468a592d1854d49e97d594b718b05bca720e3045896b1266444f8a352cb316e11e5a49695d29a194688b135c575271352bd950c1065344304d72b4294a58a7a6e5ec4dd63126186cb98d12b60c5fd5b0ad95a598d709732c5f4af04f57f294c786f33e58ca195725a504608d72be998608a7a6a214ae94114b35c57adeba84dcab906594a796311e35c5385b9665a4658489412ea1846188127a2c46530249c3e9852a6534c7)))
(br 150
(k 8 28 0x18a1165388332a5dcb69692ae2cca98cb1492d21c426ab78b32ad2b0c5224a693f0304ab24213f6aca788d5b4235491625a56f14b28c5bc90aba535370ab2d2504a69a526a9981ccc760c26e68862a92292399772d22c4ca94d5e45742829aa924ccbcb0a0ea0c7524468cb56c9b97929a484cd12114d2565049a93f0ee322598ea3440ea9b8c60c34d4651752da2c44d031982a487114e32c971412745f49092b2d25d4a69890e22f4bc8b9a6e274d497b2da2c44899135409a13218e3a95a1662a83aa7e29c1fcc113f06a46a6a16ea989a8ca1f44e9422f252d6506191a52ca78b72821ccca8a5a5620452d370aa08f03292e638a71665e8811865ec578cd5d42dd850752846a94941c5bcab94f2f62249f94d13a29cb196d2d652d27)
(br 155
(br 85
(k 8 22 0xb18d52b21dcae94914e46cce8b315f2941aaad83ca821426681cc8946c524c111b29453ca34d418e2a89aa965a4c08a34f42cc3f897296328a595f50c2cc2fa284529411aa46cad9663125ac8d8872b64788318627c574c74d53f04f86194e9a95f1462b6a190a09f1a29a8e22b631ccb0638be21c3994b10a11a619b52de23d3306b27e1dcae86095d2cc1e471041a7e1dc8713546c5bc998c152c1fc5991e27c4288d94e16e5c813c7f19a5286898632cc508d0ad2245b87929a4cc4287134a274d7)
(k 8 26 0xac81cc8927e1a23a9bd4d4428b91621af2f45884295a2443b8b927a4f89a8ca0358650962c45b89aa565688b31c4d4b31822e4a10bd29c4e8a5859af229cd506a8469129a959135334be83a96e6189f8b792e13552c4492b32e1acc329412e0aa668bd31c4e8a710a1866aabe0ad4d4d705b8529429a9752be65830c5087f256235350891c46b8a50a52dca308f31215a2946a8cb57c388d74cc2cc618cd27e13e31c8d3123046b87113a8d84b86a95f14ead96f0e21425b85527a0732841ccbd14e27ab4a6a27e6b85694615b1aabaa660ea0ea5e95d14e0946a99129e154618851ae3583f93a1aa65859a36b68c5))
(br 85
(br 159
(k 5 13 0x29e9e9431aa1544f4c518e27a32cb714357c2dc9aad20d69785b8c5286a4933)
(k 8 29 0x1752dc628d13421ec4497711e27c38a5618aad89d0af32c6d96d2c606da362dcc52cc6b8c58b32b6a183d9aa0d0a9646cad8b798e5c4695330c727c2cc8f1b662859aea354b1a82057a862865985b996a58a0ac64b8304c514e35c5697718e58cad85995b50cbc96d5746146a8712ca286af8cb1ae2dd2113d12f2be4f4cca8632ca79490e2a68b79332c65346053d14e27c6b95b2825b42952f0e207f57c851aab48638b31860cd1fc5ba9616e508d719630a5c85d4a52245042a9aa18642823cb324211ead89f29e35c7654314a5e82b4b36b4282b48b90372f45a55d19a2bc2dca565c5c56b03f97d56c1fd1b3442964acb72b6c98294b714e5046b95d1a214aa185b91229ec9852ac65e55f04b9861126b8c7286468668d11711e471022ca752c4b8db13e31c5995d1960dcc10790c227c6095b26628c5787b112234b58448e2344af8a531535))
(k 5 20 0x1543a8b310618e6095314627e5b8931622042045b95e29c6d85198632c4d4b90ad1943e89d))))))
(br 150
(br 106
(br 144
(k 8 26 0x4b8ab1a65ecb592319332c9520e5f43b86d0f210220e2f97d0f65787504d4cb2bc30cab22c2546588124665c469131ce52451cd31cc2044b8d320e29c830b592a41c4688f18e29c9f061a3234c918af28c2c2478cb2d40a725c4dd5f0ee52c44c732543297a11326eb9907334196a69071465e49f94b28e5749b9132822d49d08719a1cc5787717a1b43d8a72f62aca58b5226184ad1193120bd6556513e5e45ad611465fc9b93119a504a493f246574b3)
(k 8 27 0x6986f06f2346185acd314d32c38a39cbc902af8b516656c1bd6516b14d12e1d42f56f266408ad2ca2d5191070b326654ca48de4fcad98a16d5bd5d0c52b6234a4840862a92af9892ca4657d58425c378816c42c26294d166266a4a4612232c9595b1464cca58af0c21028c8bd16a232618e60d26541c88117a2e8918319a6288468d31c46841a6af92e464a59930369a66588c97a12e59891b22588a6919191624caa4e1a60be23cb129e4fc8384911918e599a92faa38cd26a14e26a898b312e4cc14725d6d41c29259a9611abd89aa561861864698a0ab44c235071844d4cb1622de08125ccb11a29ca796329a31cbd94b226938938cb48c738be94734d4115f056c8398e53cb1afa6fc4596d57430ccd23264c56c9585398e4fc6294f51c31cb30b12fa658e715d14764cd315f18a2b4588c316639c8c9932c634da508d07334d2312b49d31))
(br 94
(br 99
(k 8 24 0x9f89788f3521fc9f93315a4a84a82a0a34d4838ca5ac2da898d488b12e9a96b0c38690b24a8f23989a81f458881464468259864a96b57c23c9a8579122757d0be96f4d41fc9507318628c5f2662622ac838a75ecd683c8f626ab589e2265b8478234732429a89d0f648c8396d16257c9f8398f20e613a9588b30a0bc148b688e4fc9a8478468d64fc4a8471128992e3a86b88925641c4503e96e15b4dc959472f64cc5bcaf2ae9a99f13513c4d55f06526a3c8a70971731d48f1191140be26e47a3248c6b88d1561d45b45253544c22d6b2549f90611e0e63d8919160dc1591320e4fc550468e616e44c1adbf4d456cc308d1ec0c15fc88a6a55c4e95f4ac2544509719459490931102614a987315b5f422a320e62a87a15620e222b789e464c50b712b12a22c8d0328752341d8931321ec4e89f2ca22c8f0aa0d6558469ae6689889a949282274ac9774ac9e9230c529d27)
(br 107
(k 8 27 0x4e9370f60822342dc8f1265e457c5708d4d49891626a3283d135184235530c11cc14e5a93513a9982f87b0f2224908b70e64cc988b12ac2ca1564a916ae83fa462a60b3594a68d1162a5a3217b3160dc688792a6b795b24624c5392b232232398ce0588b60bca691a0770e49d14e5245687d13d614195750ab694b688c9351fc0e43d065334144898c12dc3085a9190543049aaba26a13a5a86a24216a8c8b354c1123095320e4a85b8391661f4568990fe11a4e88a5782c2b68a7226524b18b32d4a691926248d27)
(br 78
(k 4 12 0x3142d45391118a5b95d0ca56c2051912a16666883)
(br 97
(k 8 30 0x19411e344ab09a91a57a26055a6a4dc2b847132564a9a261d49527a1562d49eb1211a51cb113526e8c8731192be4d4b287b27a1cca326615623c9f0d612a27c9986b11e11c8b08f5ec9385781fca095654c5193744c99840a4e14b26e4b84595e05e9391e11e98a5613f44c11a9a92b1354dc464b525c4dc4b93e1b4254b298227e3584fa4e1c84091916f49c458af2cc2a89b94124e2cc8c8d11321e4989470754acc509709b88f24e4b8a315e524a989f2549e84698a26644cbd9311374649e89f18a5585790611abe94e0c523c4089ba3256507)
(k 8 26 0x464ab09f94b2de4c49e92b1a4a789b8e61f41cc931320e69989f13726a44ca784ba7e2cc128b513224c22c4b956097234d113e47823c4585524651c24a7e1b48c89313227c33933314b70cd1162d4498b113215457073266538b08b349c16623c690e62346292719a5188c9270c23049503fa6a49c628ca12e13f0894dc350ea5b95f07b4649993d12a49cb08b10fa4082cc12e478ad13227c692dc44c7329e16e538399462045bd270ca24e4a85b88f314adaa60b526255829aa08832dc909190ab314989330822c48f14e15c328812b6254af)))))
(br 64
(k 7 37 0x62488889abe484508992547399a32c28407311a53cab1131962bcc73425044394912627c938630fe2245cc9596639ccd0b328c48c99121164c692a0d42cc31c8b0de1ce3f8870c252c398990ee20c658aa1940e618c971ce3a86d4d411a9a96e244b09191a629c608b1)
(br 136
(br 102
(k 8 21 0x41c5789a9412b652c2ac7b44c41c22cc72dca68a597f30651c999072b69184a8b7a5657c970d12be328619632ae52c3b84796e3984a93a09525c25c91a5665832d4b28eb685a95b15b1953d12b0c331c3a8991962dc3e89d1655742ad850f22b53110708f2dc2dc7716f27c4e8ad18e5ac95883ab626a6b84f99612a98a6e1162743147f12e28c498af0c52d4618452cc2cc1a29898a624c196f0cb4f45f5412ee574ba859ad2226b6855ab65343c82b4b725c2dc2ccc54dd5316f28248ca694b13551d27)
(k 8 24 0x25c468b336a5b48391315e56cc98d72965f45b8d316d2d64acb198328e5a4ada6e4f4a985bd3f0d764c35d0714e27c27c5593d0ca1ec459a656c23ccb0afa96318a58b093d0f632c91ade44cab94f2b64fc6d0ab2bc4f46592e0b75bc558d330c35c658b125452cb317b27e1a65589529a56c59aa60d123d272d42d49d1412624dca98d327a4cda517909e8c34fcbb91325629c4590712a1165992308d27415e5991354d4b14b32c6989898e186156478832ee24cb587b0af56c30cd124632c2bcc713734c93ade628898d708d2c55d))
(br 172
(k 8 27 0x558a482ad495bc9e9990fa1b49912349ca687126e594588950568b134c2de9a9564f4be87d30429262ac216e478e70558ea23c639272841a62dcc70a2284388910fa2bc26a4fc7395a608c3196594970c116e18c2569a92e1c4be95332626a698a48d312a704d694d0754d4adaea2d625527127644489610fa30c659651cc39c9d09396244c2c45989a9820aa4d4951531f5491531c426a4596e12ecc82c49595b1cccc8b31b43042e94d2b62b4448b318a4d53712713734c608b308a254a114111ebe85b8d35842549d2d41ceb78b318632c9e9472fa2dcb293501a4ab504c55741fc628b52da49c9e88912e31c289b5332274839370e21412464fc994d4cd093b262dc2e9952ca25cd28ca95a0f4d1)
(br 88
(k 7 21 0x9f12a31e53d6b25e23d9327e3269b9270d324c344504618d30d12dc9b85b916c687058d6245084984214151c4b9560215944a84aa8216ea49371756f0d1282a581b49f1d4b50b71a6918c72ba04b9231a63a94713aa09a132a0e49385d1a25744c448cc72a61a657d4116628252d272326d4950a398e328a692b27ac48d0b322ea34d370b326e28c4b8550ca284478b724cad)
(br 78
(k 5 12 0x6288a2d41323fa422425b8628da1654112228468895)
(br 154
(br 104
(k 6 20 0x9f9332462dab7895182594ba94d0e625cd496908996d2562894d12a084a78c32921cc3485b91e668651b52b4508a496a46459521)
(br 72
(k 3 4 0x8d3145588f)
(br 58
(k 8 22 0x2821826b8650ee52c658b319a30c58c9912a39c304b70991125a863a4212e308b789705535c4183296a1dc6988d12a182308b798a27c304738599ae44d490b532c2f25bcc10c13152b04f96a334512ac39c658c31a63151916d16a194e89a93625a4ab94725653ca6949196314710898899561cd6d2f2234998d32ea55ca394d18ecc85e4335212b4a49470ad24c1c8c30e21e4738c48c129e524a691a32c698599492d4624c515b29a5a4738a22964ca6e04b25c468b50f628cc994b0ee1841e863a4e15a598cb12a30ca1)
(k 8 23 0x6081a4c106918e628d7362594b68a711e56c668515e415b31d13504314d8a326a41445052352418eadb3216a3056905595a27c5392b3121942886d12a5094d05695648cc28952ba4fca38a729e5d44f9651a50ca6ac5388711a29262893a262ba9f85692a2fa2925699aa08a487b30a29cba95d2ca27d991136a4334b296914e234ab8c536212ea39336242d5370c715b4dcb287726629cab9470ad2cc91a424c844c558c54fc919d13822ccab9472324aca7866aba534b494908d2d471))))
(k 8 24 0x4aa826683085b9566296112230469830855982244ad06b91304223c95895504e08cd2ca66429d210e25a83692105ba624cc3795b13e5589993f2b6a985705a57c25d4716f49c0b4950c52de4f44f95b196594368955843145b926196918559a64c88c94920e5e4988c30c3254d10c52cc2ac66866860aba2549086b8e20a24c8d10e629cb691a464488a11a605095f1d469ade11a4a8cd2320826295a29a3348988328e4ac5992e12a25662a4e15a33428ad615a2e891996638628478d711225ce0995242284569231135d48d12a328688584d12ea51ca49892d537)))))))))
(br 154
(br 115
(k 1 0 0x0)
(br 106
(br 99
(k 7 16 0x29e29ea0841912558730469569589593730c254af13732c4785bc8f29e538438af146156669662b60d2b792b2a257c4888312e29c14ea78e627c334cb48c5bcba848c7353c56c90a9a2b6a3845ad24ac484cb1695ec32d331a950c1e4d6aae315190cb26e14725d2b0832bc6283994e48c32c6334c29d27)
(br 87
(k 7 20 0x17a2aea68b52922323294f2564c42d4ad2a22440ad2d4a893f1325992750430c419a61a662817a9594d30c52d132ac20c8988b10229c3b94d0da65c5e8ad29e2cd5d14b2562accb93f2b623c899721662b44093111a254cd0ab0ee6d811e52dab464a78652561a63b8b91562322d457266334cb)
(k 8 25 0x12e25612e5a8da484988598c34642e84faba14a4884dc972642cca309f06d2e4a789916a698db09513134cab06d3141732cd21102524575312a21cc30d2b12b49c2acc51b653c898551725e85985a9722ac34c692822646d8910ba31523026497102a08711721023c9212626d44a84ba460478e24b93f26665c898a52aca799a12e34c26e4b91e65c4184ba321ac9194f2262d46d91a19a184459192e20cd27c938bd4844684f94a0c4478ab2261cc488b92b4134a79230d329e1cc9992718652c31523294ad861996246598b79315a42088913723ca084692365c1b44694314a1a4225511b6484b50b90ab30cbd05a8d31b452cbd6142249187315689851852cb397d30c3192e186698c52668c8628b92b4a7)))
(br 102
(br 145
(k 6 18 0x8114f2be2bead88b31c598cb0c755c35c408cb13ea58519372d41962cccd98ec78898cb1664b85ac9597b28d7f08992e22663ade2a252d2717b29650c6b88113e4dd3f0d72628d933)
(br 155
(k 8 20 0x5f4b70509662dc25cad17a6382dcc72344fca306bab6b189fb4e0892dc2e8770ae2545c8ad1ae2cc65ad617a2dcd38a30de2b42dc691aea5863a9e1862cd1b06892e23c529931ae0ec8d93119622c5193f0732dc9f02247510a2844a89325c2dcc31721c4988550a523425c7705c92e27ccb2363c8c50d105b94629e638be0ba4b8898e627e3b8988ae4bc4f84b98612e35d3d1a74ac27ca78bea7e31cb30c52944bca09510aa27c9e8c51422944287932cab0558d72cc5289e89f28c2862349730c4f44908b08f2aca08931465b86b97211e28c7314744c5a52b0b31866a4b38a50e22251b0aca96a4830c9732cb5)
(br 101
(k 6 22 0x4b8d116a1a25b95111216a598b6a7e4844445a97929253cc28c566426440afa16a4fd4105a94125c9faae16a438d70c519c2645b9162de9389f1410c62aca10a131c31531)
(k 8 25 0x2364fcd714a1e43186f12616a1c422c751025f43c8a12cc1564fcd72e41566b94627e358578e60d72ad4303188b222484c59631725a93f29e224a694315e204398d711a4f8578ab1fc11a6b827d5b2d4629430d731c1e45e89311e2bc4f895a365984991211218e46c449022345693f2842ac2cca118a2b44681cc7b56c639312e541029e6ba7e2941fcb32ac770598b92d41dc988d115a58c6394f14f2cc2cc8b0c5ada4aca49432f274c4987f2b6da95616a4485594a8980d12ac5f14a24c56afa59ca192b0a562c348c313e14ab78c71412cc50d4d0da224b718b29618e8999905b8b25057d13e156399671332042cd3d14b4ac4484452b0ab2cc4acb70e6534a097f1132056f0af16a5c86185e56f4ac5947737a224408b92ceaf8638a528497))))
(br 98
(br 92
(k 6 16 0x5e8af0c323429c6d96b1964ac3096f2962543d8c134c2d475045aba5b85798e10a50c6592b126254598ab16a28d23)
(k 8 28 0x22c28c6988d12b48c5e8c32b616a9f8b714a9b95726611a5783045b9751661ad4b10e182998672821964f92312312352c5995b13e0ba659135bc0c68fe574b70ee0bc2481e9869f9191969b808f66c2487b24630430a7e3f8a52b469836c8b0a52226987b0ce5749895b1825383c859a7e428688af14b15e23c4297a4cc568db28cab0b509f1743b8932e622c5186d15a57c504bd0f227e4692b0ad2bc29ca51223044f5310b79512ea5b461a6e698b78a494b29d2346c464a08b51a632852c88971182194b508734c46d4149c1560894648d8a321c464b70c157c5389915d1c48d0f64fc5e9511660c2918308ad92b1664f44aaba5443188f13126e48c59a32a08b78991e40ab5744ca2624c4f92f0611ac9e88f0f632c59afa13e2f46d0459372343d8c127e2cc9118d4442ac898b31065f411a5590e3a8226c78b328221c99a3257865a4e14e4dc919430c65f4658870831e45791934cc7))
(br 90
(br 92
(k 6 18 0x1569e8a112a6b94f14a24c5689b85348d0e24fc5984329e6b93e15a294a30b325c4ad230a6911246539a632c328458a593e18c898a710e32c4b893166578db)
(br 141
(k 7 23 0x14b03fa6e1c44ca7a2543283443fa965c4c6a562b64486b2e62925388703fa564dc3a93f5044ac5d0af2341664f85995e524c109f2b44ac7312b1695b41cc3d9a51321066185f0bd304458a12b218c444b34f4305a10716a45bc2f54b0eac286086091a568a5a4e2563424dcd10d12b54935caf84286ba929184f8c10d714e4687b0b791a9188715e5b4d3)
(br 147
(k 2 2 0xbd93d)
(br 85
(k 8 26 0x12e2cc1692dc8d0bd30c3449f0ca304c28951b612e5985b95aa58be93d29236c538731ae2bcc3943256a08234b71ae2cccc86095a9185693d2da254609a6166ab8599962d2484a095f2b68c85ad3717335cad8a58e6524918cb2862bc48d5729ea68cd94118668c428cb246bd82dd7d28656c3d94125e2144a89f17a2cc618469ae26e6991929ab1933057b2619655c970a72945984ba9a5cc25d5f09748c9b84b9410d722c35c959492d24dcb898617a6086b93e0e635c959a627a8889e99636c4f4b302d1695b49552c35c3444488f2f4428551a63286b8609a655c9988f2b58b05b9692461ec959491826988f2664fc4b8af13e1123045289730c2b4650d756c4f4cb0c344c2b4b31b62221a24692a04b9a25b8cb166242618d35b433a9b8999ae2da57820a9226e6082aa260fe328950a529c918db0972ccbd0d71410791a4b71a65c44f4a54656f)
(k 8 19 0x1864ac898a729ea588714a4644984654d2da6583f8a097a5b8389661ae30d6313e3445b45b53d4fc1869f89e89f0ba4445cc544b4a7a618b7a8e23423c4f8399865ba961661ac0ca618b632ca7ab609f2dc978b328221c6894e0bd18629a39a9611e5398d16b1a259d8316648c1cd5b0c31945bd8b19651cd716f2b627acea561160a5304a6a7a1969588912b344a396d08d254329a69b812a6091110e4fcd71262cc448a70f625cab9330a711e25cb70ca2bcad)))))
(br 141
(k 5 13 0x29c2de44a6e6197325662cb38598a4a466b92713d4c4578c7)
(br 147
(k 2 3 0x5249888d)
(br 85
(k 8 28 0x25629a5389796f44cc710a12e2b689a96226cc8ad94d23c254db0238c322627c972cc2ba638b735c29cb792b1ae9984b8b7294296469414fc504a30b78890f257ca892344c5252b0c761c48c2f9060aa9f877053c8d1a49792a3441d48f16f52c2b89f0c98772ba1cc9734a4bc2a92b29622c5bdd313e28cc308921448c5389f1412dcb314a16f31cd74dc14b2244799930c5b8b79ae1126395e09718e5bc9e94913e226478a59ae534abaea0ca1e840aba352129851575b42248508b12628c3c83911e25cad14148c528479b614a234a703991a5b84b93f08e2b49e95b08212ca79231ae17cb35f41664b84484f12e574c70c74c4b48ecaae18e288899825ac28cd10d12945bd33098aba4ccd712b11e35c6095e12e6943c8b311e4cc574ad14a29cb746414b4fcd71b62dc1ecaf262294504790b72cc9b8a312e27cb9)
(k 7 25 0x27c9752c56c2c6c58b196f0f64792b2f61065396916330d1908d5ac2249911927cc705f425c9f25e9ba961ecb294f11659827d1929408b14722639a6e4b82514a14e5197b0aa594b70c32b60ae4f96b4fc4ad571672869981e44192b16f44c4998e2cc3d8b5a7e2149994b14a9185b85b92e28c5394b1664cc6197214325e53c5752b14e63863a6655ca58b312e578cb92311e3449f9ae18e2dcdb)))))))))
(br 158
(br 115
(k 1 0 0x0)
(br 80
(k 3 4 0xb514315652881)
(br 102
(k 8 26 0x51cb70b72ac2dcc30b716a4fc2dc8925e2b4a50ca2b24285a96646c5f4c54dc2ea9b8c531655ca795957cb28a494b2361342dca6a6e205410b52bcbd8ba8a58b326e27e52cd72d462d6504f9564c4c51022ca2043588916627ca50b55244dc4d0d715446c6356c0ab344909ae5045794f12141c4b89d25e46c504c30972143b91126217a5989b902b685a8b72e4314c705a96e14a4b8651024bc988a6a8218c428c732c5446893105a114e299513a234b482c94920e6294d18e614408e2040a9628e9892129e4bd8b0ab234314c72a64fd43065ade46d27)
(br 94
(k 8 27 0x13f29414aa592b05b2145045b88d0c3315370a510a6d898a9e18a236538aa0515445c85f1622b42d8c11022740a94327e14a3c8b70ca25cb313f10a6b95649c2ce53839a5649ca7851a0e46c6892f09f11a5dc8384f94e56c8d95f27e9b81ec63c5911613a8d91129c11c3f93e2c46189914b2bca489982156c22c5b9562fa564d28adaa20fea695f4dc13d070a594d484c294735a16eca9b92d22c49591b2ca445a9022d376d49391b30a9f9ae0d49321b43289d23c4ac13d3722441d430731f43452714e4b85b94d15112e9b9432ae4bd8d08f1862348512111b1ae2941fca749cad83fa864bc4795315625c9b83f90a598db2d415e6298e05ba9655cb314650c4097f1074cc294a70e653c2bd2f15b2a661861afa2969385a8b6a662665394724e204be86535c624c79334dc2626292126e2045b92731d19)
(k 7 21 0xb28528838af18e27cd31822cc98b4a30a1561144788d2654104ca821882c90a30210aa08ad1b44c4698711221b47919930a4457d0bab32614428992d42229895b14141c6093f1842baac89ba82a48ae8a51228c89991116e4c49f855a6e07aac84398e1e42ccb50b5214d10469a652d27)))))
(br 98
(k 1 0 0x0)
(br 66
(k 1 0 0x0)
(br 76
(k 1 0 0x0)
(br 106
(br 166
(br 140
(k 7 27 0xa50e416a978750fe2ac468ad1622f4b3a9658c4bc8398e39c5cca58ab34c4bd9303083d2bc6396653c544ad8d350c56cc9a4629e518295692fa504544b78e731a65ca997d2b631d714dc52d6b13751c32c558e74c42ca4784a99648c588a72d64c45aca9b5a2a29b8b78af51c2bca096a2b63186594b16a6180e4cb294738368269966992e1964bc518a70fe1f4468ad18631c5e8952da504bd94f0de204b38a0a9651d27)
(k 8 24 0x48ccd0ab15b2869196b0418be504a784757c41c6b09091a504a71415ec2acb5ada23cc70cd52c2f4539b615625cb90ab2966184fd4b2a6224bd96d2ae5a4518b129e234af9332824dcb509796a5784092332c2869193149c2824a8832624cc9184120e4dc458a48af14b2461bc2094e1dca38539b615e3d85787732c294578cb266988539865c87f0c327c63829cb928c53c578c7242558a093328e31cb10c71864485e4b791651c5784594a2ac4f8bd8f649ca595a15a292838412d620ca38af24e2246596a698e7))
(k 1 0 0x0))
(k 7 25 0x1852ea1f427c95044a6e2cc4f89d23c5c8ad0b71565282cc3995653c2a9071dc13f27c44a6e5045b85530c578b6831cd12543f8ad30a2bcd70a50af2accb0b918c1432ac951c44fc9195313f11e52c658a516654537137504286a091226e568839725a84b8a196a938528ab127504a11ce66a9a34c8c8b1))))))))))
(br 131
(br 106
(br 115
(k 1 0 0x0)
(br 105
(br 90
(k 6 27 0x1714bc7d2466343789795a5b4469552ae29aa09430994b49995f22c22c450529162c8458da53cb788522a49c5792b)
(br 88
(k 5 15 0x39839aa60e69192725659c9798e2bc5294b09712a2bcb915526c438bb)
(br 93
(k 7 24 0x23a17d2947d07a1944755d14d51c9b87511e1743b8af28255414a28e98a3255422d4126e48c3a993254254990811325e457a5a28e2bc3b8a719e1ec51ca519360c319792a214a108412b414e2bc3b042264528cf1721f4a89674cc6da421b693915)
(k 8 27 0x2bc05f4855512656497857a9a514c99490ea22c8c8910f64a94f2462242564548d0731d42b44992a0b64c8970a692a2b42f8970ea2382d89595e1885695312e1fc978962ae4cd6506f29c69c4752b20429d4f05b5ec31e568f60732b43a8951321443886910224c8b09395a4549691223a2044987513259c5395124412a5795b0b625c3587b30c1f44897b29213c938c525624d2331c095aa64791625649c999231264a87f10e29c448ad294a582044a8a70aa9087329e48c4487d1222b462936246584529312a2234b28af04091a0baa09911491945698d1455e44744d88d0e20847907910245846a6654429a3eaca90840a4e53c8a97214929c4395d2424acdb))))
(br 90
(k 8 28 0x2d6594b328a1b45298f11651c998a0a4657c49c9f0b329cbd97119517210e2f4478b193e1bc9b14355c23d3301c4bb10e24ca091626c4f8b926655ca708f1545bc59a4e90813f2ec538832e6a697515a57cbe838a6e56d211235249996d54449c9baa6282958a492b27e22c5294528e12e918a73324b42b45fd4d2461765389fa8e27ea98a994d2be29d2748499aaa2342cc4593708b4b49d89092f4ac2e94716b2f44b513121514c314128e24e1c5430b35b424c7f0e652c24c8b12127c9982754125e56c9593b0ba2b4a487d2da51499aa22824695e28204b654bf9372821b43c86f11e27c4695324e24e618a69532feab93348451c49889ade4bcad93325a4ecaf05e8a7484534b32ea634b693b2664dd7114522519093936464aa962095ae2a592d2c28a8db)
(br 140
(br 142
(k 4 13 0x568b117a634c196f0de1c49b863a5e49ca592d)
(br 144
(k 8 30 0x29a10217f12757c97a465d92e0deb89530ad27c18ea6966079534870ad28a5d49897926628aa395e17aca83cb0a03e85512652cca8a716697953262a6aca26e12ea6b5a07d4dc12e5da9a5957d09717454c710ca05b31c830da0599025e8ad2742746147917a5349892f26649c3299e0611342ccd392313e2466395a2042de898952b629ca58871161cc4b93aaa8ce89d2145f414e5d927534a50ad13e6449b89712a294538a6ab664c4294b234504a98a0a9a0f29788d24e4ccc314729a28eb284595e27c2e84d9261023784090e1cc5344b98e14d2b4cf03c95abe89791a2de2cc5e8c7274296b793313e4183264b8731164a89f1666745795530d2d)
(k 7 23 0x19e1662c43998e2622c4ad11a1623e94b1364cc3f88705a54d31c54d272662c4a395e08d0dea689b29c5281848d3144cc5e98612e54c9b8b32f652c4295724e4f8a693b2464181f5232ec2da9996f16f31c4f8a517648c9ba8a0bb4c4468b0a9a8a92d)))
(br 98
(k 5 14 0x569472461c4a086394e9689fb3215e4a9672a65c4a5951)
(br 145
(k 8 26 0x24215f48415a3f8b11221ccc709b13cc397f05f27c9726608b4857b0c712e58ca78a6a5eb3831d211bc286a696928e53ca49632a21ac9d9930cd5544e83d91218ebd85e9362945c8852344844a8b914e56c9d89b55c5454b0c897627c539ab2921bc5c98b19e2a2a593b23a5ec9689b49c31ca096523a514a88a5162334388b913695812ea693b0de474a71365444c94f0f227c468b936c4bc58c4dd2723a4b4ab84b98e22c49c6f09729d2131e5246d92b1555fcbd8a519e53cb3)
(k 8 28 0x2f42ed2113e15a5b4b094118e29c599552d230ea98892b211c27d4d28e4c5432662de0932c22944094d17ab797669c2e89f49c174938aea9a22ca9aa2061a3a93a56116468588b9a4e1762cc9b22a4c44884d92a102668988e21624c4ad9410e622a45895266638474c74ac2825e49f98950c4c91d13a12a388b329a27cad97d2fe595210274afa862652151c1c425ca70af30c29d2712215b2bc53891296a6857a76224266678a728250caf8970cf49c9b0cd4542449095a0b98772bc4d93f30d472340c30c6504a587927e275432bc8a8ad2765f43788f19e44c2864babe282b6959143474588638e22cc830468c72b412e56a4e22c25c9507329c2049b0812cc18e468b30c749c6f1432be418fe968db)))))))
(br 142
(br 105
(br 66
(k 4 11 0x1165c8c51621dca78bb0fe29c40887)
(br 138
(k 6 21 0x25616c6795a4bc4987b15325e25c3f8c708f2a64bcb4a7a459710c75145c4b11452922dc308af25a284451495342b54f10e58c16d272961c4408db)
(k 8 33 0x12b24211e1321494ac7f2dc5194f14e12e6b8a48b21a2b895d13752c1b43fa420d63b863b060b29e86b8ca29e498ad92b33c31cc11762bc4daaa4bc28ca9868a5656c5249927a4843b8a71762bc4d85d9263042dccf2baa2890853cb71cc4182e88d3443e8a314e17c4849307d2ec4889b18245830cd78c124226c2e8608de4b82963f9a25b89794e0e69e8186458a5a222a64699f0b69587b06d4bca78a713624c518cf23c21c47a4e2bc1ccbb2941223989913722c3d8a31763042454925e1826b83d89133cc189b0d12942b55b18617630c651412bc2ed6511404852b33c9e96f2945888f32a31c8b1822841e8610e224436969282242444608911421841e9830da5345d9412863a85d0679212948d2da49c22d3729e28aad8a28ee5c8db04acad0730a72b64792b2942b4bb344a089b0a736c4acb927a1b6638114c72645798a24212f3452307f4ac939370d653c81)))
(br 140
(k 8 24 0x28254c9e9232cea28c134260436844923302aa8aa8ea162ba8574a297a42848cbd1232c461af610631c9b86117612eae82f5452f6684ba9651e4388b11224f8b2ae230212e24419e5990656d532942e2638a72b62f4288c30ba26e528613142ba66463cc117a1b44b8578ca2c4c710a1c44097514a468ae8274812cca10315631452ed372d65d4508832ae26ea997b24e24ea599530a28ab38c994b4ec18e9783ca8a296a1aca2764dc752da296514b8aaa13a14e56a4611a0d2b29554b4d1)
(br 145
(k 8 21 0xa289782cc971452ed6f2ce9082ec9727cbd84eaca07152d2b145179484569720b9176515792f6a485289d56c2de5085bcb72b612b2924dcad1222047f1d4b28b908a49c5398e18e26eb78a32ea294b289b0b715a3445293a2925c99a1422dcdb0b7a8606b35c5d8a757cb189b14363cbf82fa5e26e5286da4e5e8514b71662966b85682a99a1ae4b87312b1622dc1b86f2ce1cd6f0f6638a190a0cf2fa60cad89d52c5994a12e3889b873102344598c71725185292d2b26345e57b306504a5885242938a19b62562dc6d936418c5035aaa334529650f62745389b1652ce504a31ae16229d5b13717aa485286513627c5e9022b6334b910a1161ac5189b13a594978a714a4b81fd6f26e314b492f2925044d8851ae2e452a560b75bc5c8b2a92a58a58a336c8d)
(br 92
(k 5 19 0x5d92729624e5985ea8a4fc678a318e9b8b732a454bd96d0e25944d8c5)
(br 160
(k 7 21 0xc70ea0a1959554228af0fa6394217431d2d0cf214284770a127c12b30a654b38af2ae4fc9389b25ca5ade53ca995b2f413f5bc4d97f14e5c4ab9672a6af92b296a28574c73146d8a28892041cc9386519e52c628db14f2f45548316d2149d)
(br 77
(k 5 17 0x938418a196d17c2dc2f93a11aa492725c22c552ba304194a11755f4539151b61b66289f)
(br 150
(br 162
(k 5 14 0x3ba864bcaf965484644b11221693123aa221ae388a1a56344538db)
(br 186
(k 6 19 0x2b418e64c5995d1762845ea429b94f22a594a683a99a26ea597d1652aa644ad89b95b574c98bb2969d8508a1ababd8db)
(k 8 25 0x99065444498cf342039194679622746084ea4212e4f85688a090a6e30d5507f16e4541cc3d89335a938c3222244c70d722c7509726e6883a8e208f284264a48592d2664c4959554ae8d13340da588a71862ec8a8cd3121442e9a1154284608fa36c5e86382847f57c2f4b697f2b2534538db1a2574cc93b29e1148a96eb288a9215f46284481a4d118221c2745915e15ead81a4d129c29cc331416e63861306284ad8b119e4bc608d72b427595062a22284cd058aaa2a8229994540a73149b98e22a4583449f9832b629c498512f630c5798abc89ba562849f05acc71628aa923323686383498a5e8454369a12fa24c4e8450f67044891118a5942c98e3a83345698e27c5198b2fa304578c317a9085089f1466d91a18e149454ae9692b221c5789f2222644b84526e668751591946097d0fa2f481)))
(k 8 31 0x14b2956f31a60cbc95712628c18652c3046b294519831269385b94e155294b487d2ba5c4294852ec294cf0a194a5985098e18ead8528cf2b61c433c8d27a31c428ca1762cc1425b8b318e0b42282a98719a54c752ba484888509321a40a4390d162431d3d18218ec1aaa29c2cc5b99e18ead8aa9892342cc852b40d1222a195aa28428a109f31c6795b2741a2528a110a16f2945393b30c142304a7aaa29c689452ec16e26458ade5e49e89108a1544685b94a29c4295a14a67abe0d2294328c71865e8214b316e28cae8a71862ed6d09092b2dc489712ba28c458c116629c498afaae16e644bd19e30c31ccd0972945cc2de3fa8653cc785516f2dcc99872e25d8b8a96ba8c5))))))))
(br 138
(k 8 30 0x12a4b52b5649893b16a10216a11e69835d61334568c515554c67a568885a931276334b692f5c40579a652a56a484b41a6b28c12544f9592e22b52b2c42d45ba9a19134c4a96d29a2b545041ac254d7d09e9a6284a48cd28e14a4a9272765f4a69691025c84789914a5145b9591021324b8b12cc4f5190ad0d4a5a32aa485253f26658961302a693d28a1a698888ace56c11a58a5e24eb885885892a2dd5313f15925cbc9611025c4a49450fa4bc50a5622256ca988895a2cc444569161664b9320ad4accc856aba59ca48a1aa65c4a293d06996299888a6214d34d5b55422630cb087d16e9f8992925d82548b2b64bc5d92b13266830d111325645b8444950fa5d49e8b32c4c28c14ec5357d0a18cd1822643797f14e44cad9ad1a69695328a5249d92f0d324cb895d15325e1fc898bb27eb697d0d35645baca12a0952ce56cb12c2a68c12fa8c82dc4991a264c531c6d8e7)
(br 150
(br 109
(k 5 18 0x6392a17a5b89f19e0b2a68b310e244254811822ec3c8732aa514508d3)
(br 136
(br 174
(k 4 8 0x6141362b4bd13ab792a18eaa8b7)
(br 144
(k 7 15 0x12315f25c578598d718e2354316d28a3984db26106bd8a296e1662dd4b16f12a31c32aca11a25d550389452dc578b7a8619417a478a726c5bccd15f4dc4e8669665a852d4518e2be9b9a62be07d0ea5b97b23c5ecd308f4cc2556d0d312e4d8a2a860ce9182249713e4086689531cbb)
(k 8 26 0x4dc554b292e2dc4d8af09f1436442e94f19a52ccb97b24e2242a8c52f45941c5450de28caa97b15e1765b8c527612a2352731c3122345b97a27c669651363c85948d17a56c4a8b115a344aa93a2ca51c9e9272cc2ec4a9472ca234518d70f65ec249b727656c4d8af04d9763444dd2723c5ac32b261762286d0c309b16e20c8f08a1b43453715a1364aade26e49c5b8af52c2649b8a31862cc348712862b44d8c52ca3524a89b9a2668598bd274b508d2042825a88996e2be694baa6e26c0bd2d48f1d4b286192a2742c25a966166a182dc998bd2ae52ca395912a9b86515e0ea5995b3149182dcd134c2dc5a8b31371a44c85d0ea2bcc28bd12a35cad0c316e554810cd33c2f462866abe27e5b94117b5643986295a0972b55506295f19a2c48d49c314d331d2b)))
(br 140
(k 6 23 0x52c55c0ad91e5d8af12e30c1d4b34845bca28922dc5747715b2e6c78a2a62b2a8e4dc638a382554729e50c2b95718e5e92726ea68112a6a424086898a2c4c293b)
(br 144
(k 8 23 0x31c608a71862bc5994b176654c28c8a8a574aa8950af334b2827a4591e2cca194d13a5a8b7af618e40828aad8952fe4ac67aca31c52d6d1655ac57d7b0a308d2caaf9332829185a95f624594be97b31251ca2a5e2622d4b29892923125944d92aa68515652665bcbc8bea9215a9194d2ba4f4b714d50c5b4a2861afa4f4ae9020ea3325045aabe5f44d9453264ccc496d28e5ec25c5a89b28e23c958550c2574b75d4bd1890a289948c9f8c716e0fe5f4d292311a16e63a9a2beba94927a5e8c490211aa1ac20c7504d30c716e33537)
(k 8 34 0x5a95516e15f16e34d6516504aa4e30c67975266594a18d35854118e2465685e98a12e5055b33227a9d85e99a1c52b25e13e0be4ecc71666a4508cd57458449d412625d4ad96528abe82f4afa8a49c9788f332684b08b519a264a193f2664f42562ed412b255466adea480d32c54548cb298519a3144e95d27e4ecd114314957c5b9271415746893f2aa39c5093b1a6408919452da2dc6393f27650c6288d17d57416a57d3f5044ec97b2a2825152b15962416e31c4e8cd4fcb58933462549798f2466b4d282f52b57cc497b3321c42ecd10e650c31d5d13119a2eca592328a344c51222844acb10bd2daacaca0bfa8a314bd18e49cc28aca9255caa9433165aca794b256b7a261494bd370b71a631547050a4e2de234188450b21b43989b93b2fa614d11425044589f9665a93332a286ad9552ea574989472ca5154d)))))
(br 105
(k 5 15 0x95862a461233149e95a254a995d23249c409491b64845894d)
(br 115
(k 1 0 0x0)
(br 80
(k 3 5 0x33c5984aa42a6913)
(br 140
(k 7 25 0x594bd2464dc484484a68bb5f4ba8224971761646089f29e4ed451222c46395d0a3a4256c588c73362cca594f2d227ca193b25e5341a5815942c49091a0bb29a5e96a2426e43495d16a569514f418a2345a965021484a28b107a5e961008eae97a62a6e18a4f86295a254398a28610d23043697530a2b42a9c53422c4418972464844a98e1d44094d504aa971)
(br 137
(k 1 0 0x0)
(br 162
(k 5 29 0x12126e51cbc8c118654c688db27e524c89692664c49d92f2ca4ac389592a226caa971282574a68b1)
(br 174
(k 2 2 0x93955)
(k 8 33 0x2942dc5d9272f61663f9672862dea38a9a7e194ca9330655942745b8d26342c9491b65a82dcb52ca9593b2b2614b489b091823cb513354c2889d18e204b9895484b493f5341a2919212ca5e8235215b4345592561512d404f8bca7e5451139210c3b8b796622440b6a9395919e6246395f53449d4313d5b53709e97223c599912c218c3f86112a5b44d9432e2344acaea04fa7a24e2749e94a1d45989518ea6989276544959595540a525cca902484d08b915f61448491afa266ba84109f1844dd6d1215945c4712a24aca5a9266808d2c24dcbea465545299a54d4d4c424219a36c6b9530ca4cca49512861c49d8b352cb524e554990b52c424e4ccad93b2ce6144cd2b29e1bc578590c68af1ae93a9210c3056117f51c26d111b65a96510231c5c9315042d414a91a9a26c0cd694b49950e6274639555352711a2c4a095a11130a59438a56264c506389097a4f4679591864c46299a264525411624ad2f))))))))))))
(br 115
(k 1 0 0x0)
(br 107
(br 94
(br 130
(br 147
(br 183
(k 7 19 0x5796620c19cb917b24c2bd9b07b62c4f8c326e23cb183d98e11a4b84b8e62e654ccf0930952cc625132a62ba24c4685993e1666087d2be23caba6e11a24cc992527a614599720b91ecc709515e398bd87330c2544686108e1cc4b84a947232224af07b2e4494c30b312a23c44926b4a5613729cc796319e0fe4e83f92a13a398c107330e4449f07f0590fe2349f11e2d8b3935226544a792523257a360b311e2252b12b1ccb7)
(k 8 27 0x3449f89f2f64744b89b2ba4b4345250b39192cc4fd8523a2a29a92d0cea985f52553c60892a5626a5c8889475a454d4312b326544c297d2b24b56108317308366ca589b24a9f8b094111e6148d89b2ae2ccec9b516a224688c12b2958b0b4e0b95b49f95124aae88d94b13610668925664584b394e0a746c3f8990e633c46caf182664498974d42964d51b13a29c4d5515f53d06093e254479a514e24c3986f12b28e4b8b5b1e638b392b0735ac1fcc30cf23c2d63592e50c4ac9319362cde9a12a6254538a8a969b89b93548c1cc1ccb90409664447b2a20a24792d0b32742cdbd169224475a115330429ea9afa17d2da5649796b29ea9a6a14f2747f095b4216c8e88f0ce9b85c91324a27a9a8a99a253c24c53c9f316474b389d37a12d3708112e54c2cd370d623c4dc5b0ce26d2b33c9189188315e1e45c87d14e4648e92511e13e4b95131d79))
(br 141
(k 8 23 0x3b0b32e658c3fa9261c418d098f06f01db1e4d96f1669e9a906f5f42e89ba8e10aac91109b1fca2ada44c26c4dc3fa9216688aa22a21562b24d90a9189f96f34a5643082ac9b27e9ea4a13d2344753752c2a2cd84fa9656c4a95709e95b4bc54489a6e28244d3f19eb7829c47ade1948989eb362543b2b214b4fd8516f2faa38ac8c626e51c61a4a26d350b3a6e22cc297715b1354f52f2ca2dea394f27e28ec9855b023029289d4ac4d426ab790226a9e96524a112a884bd372ae20ca388f11a688a396211a2245892b2d651c4084193a26cc109f1f4c28544d148d19)
(br 137
(k 7 19 0x1570ab4fc598730de33c5b8ab93f0f665ca098d13f5947f30651ca882cd3f5ec26ea393528255d1913f4bc22c274296589531ec5c8b757c25c9315612e5989faf61cc979354ac2344fc46a5a4d42e4b71352ac598a0935464a885ba4a2ca5e4a995126a2dd851934bc22c632bc4d44ac9695125e63c618b326a54c55a7e15439ab605b2c6af8a887b4fc5587325e9186084695666c928630de23c3f85f06556c4b56b0b117295862d1948cc7)
(k 8 30 0x63c12b36653d5d5bca5883464b089798f52463d2d34223ab588cb0e0969f9452b25f42ccb713f18c5247f06382c56f1fc5c8b34ac5ad532b62a6a18610c61025ba4a24a4d819eb692529e20cc39a128a305194d44644652b112564ba95f11d4fc57d452c2166969871194d452c9598250d370a1a324dcde8a599e5dca495b1364fc9aaa21430392ccb397b464448c119e5144c95b26a154968a9936b183046786093d63d1d09b51454d7d08b1fcd096b1372dcb095928225e9a8bca5a296b2846ab6544a388ea8658c9faae2be2e49b8b88b912a4953f2b62ae4d8b7a6a0b125c2546131cd28b09668884e89b1022e4559932861cc2e43984d94b50c9298b2c62ae9b84698e2f252d35137296d292e28a4949aa3226a26a638d12865ed5b0b32dd23))))
(br 140
(br 146
(k 7 25 0x2864f49697928e2a6478a6afa6044f51d07b2cc5accf49c9b8b395327aa58a9aca5145ecc71670b7595330b294326e4754b0ce27c578c72f62dca782e8f655859cb324e8d8b2a262ba14752cc397b13646ca78b311b18e1f4db8562bc9995f23ab2a5631e5348991b07749c644a597934e4dcbd94525654c8d82896649cc0a8e2ce14490ba216551d951952dd5116712f5952308114b24646ca68692fa51cae98519e484d115e31d35)
(k 8 28 0x25e3269894f12f4f4428a3a36b28b2ad22045ad612a216aa0868a9a2a68e84d18e2de55d4515334a9b853aba48cb885051d4ac5f51314b2fe27c3f94f28625e9b96b0a295e2acbd98544c1564b94f09a19c399872f61fc4f88330a24c6793d2de478aba4610a2625592330a8d8a788b11a998999130ab2bcb70d126c5e4a095d10a5a4368b329a5c4189210af1a2182ab9330c117c5594d25c349231374c4ad044a6e48c598a29371941351b1412ac4dd7106909b2252109744c5348f097234b515313e20c2144692330a688890fe2be8982054b25c52d5d08d2b42d44d0c62964c4c28cf23c304af29c1ccae89723627c4088995663a6a1672d49596118e46c3a9532fa47527))
(br 145
(k 8 26 0x4692526e9a89ab0a2365c87d0f224c5b846d351062e5272be50c1fd3f09920446c9d09d15b1cd4d11d11b2d446d3f26624c6712511a5949f9790ca51c9995f29e484988812865349b25625e13f3629a92528e53cac89d46ca68930f257ca18b72ac49d6108d15622693a5a0fe19a19a4f91a64c1ed2713529c9298e0c61066884bd1b2d48992b2ae4fc3c8b72be50c63a8a25628e18e9588ea6e5ac52d4d24a2569f8a88f63f8af8d62ac55c9b09564c2ae4dac61369789593714d25aaf9470955c4c996327e544274b513f26c4291a28652c968cf1364ada509b2929984854526e56cc58c71b714e61c9f9561ec1cd2b13f10c2d89bb4a18b17229c2691325659c8d27ea5863a669a8a597926e296a889b49c97)
(br 90
(br 150
(k 8 18 0x16e9994d0b128e92890a9628e978b2a8a256b0892afa2423f85ba6e38aac897a6a23457c57c97a6a50c54d3716e8982d8449364f4909472ae0fe2dd3709b1ac44ca0a6a0e6c98b308f1ec2a69a96128664c5b85ba7e2cd2b4440891a247ade584328b30c291e9589593a12b2754314752c5bc51d531a2928898a1ad2888b0a7a1822dab586a54d6d4a495327a9ba4e12a4849b89f116334a497729649425d4d09b16e9f92f0af1ec4fc3286f10611a0d86b0f68989f8aa2ccab)
(k 8 31 0x1214f4979a12ee64cc296127e53d1b04589514e9a84f1351ccaf8974dc1ec1a25253d46c4e92117b4fc4452549c46ca39672be584a793f59426e4d52728ea684f48d4cc4bd4315628e5e4ad9852de594b089d15689824e398b34dc9099329e274a88a8a4a2ac5a48b26628e49caf15b2aeaf9771136142ad3f2865952b0c7a7e27c5995714e4843e88da4a27a4d446a5653c51d5913f2ce53c6698f2d6254b887d2be564a39132425241fd252f225d272c21352349389aaa25dc589130fa9b85ccb6a4ea994302891a9781fcd12b650c208531162ad4d1474cd4b12f22618527e9aa364ccb799307f495450c10f612a5983f91633446c5995627e8884ea9a14e99844d212560f49991b13a64c39a8a2a89092b09f29a9b866a262266083049b827c6b5347313a4fc33a4e5b89a89ea422d29392b0f612a5994d25e19a9f82c91e5149b))
(br 146
(k 7 30 0x54c9e8734ac4854b28a1a2418a5a9a166ad96d2625453728e4ccc897b286594be92f32e1dc4ccb730a26c89851c50ca59b149cb197d27e594ad861159344a293329264498895a420c6a983dada22c54d1325e2ac2424ad651a24c48887307313a9384e8da1f49b25c5ba5a266a791b)
(br 194
(k 7 23 0x262574a494d14933413695a3a54427e8894150c2dc99a9625626d5f0b744c6386ac938255792b695a5a26aab9832ea282b283fa96222a2896aa6564a68ada3a4c44453312b14349c989652fa4d8852ce544970a794d504a195f2ba59ca293f24e2664fc9392b52d3d)
(br 85
(k 8 25 0x8d890a9627e27c3789325a8e8a284fd432fa545354bc4b56108d6f434a9ab5e136c989fb4228250d1114153c52c8ead20ad95e448478762e44593f2869584d9355241354fc4b52f2351307b16b475770892ea9b813c4e9125242a8998e644cb704695e4f4234c726e26c5052f30228a9980a24684d85e9a98146d310a9895153514b285526a5249ea66a6825e4fd4b26e5048b29e2744f84a936598888af8ea23ab288114926c4289f0854f44cd3f08d4bc4455114726e31cc786f09fa3a4c4a0a5e55c695331375a4112a39372c644c4293f0ba1bd1113e2cca6a6a27e5252112d51497)
(k 8 27 0x1fca28979430c7444ac96b15352c8e889a4253ca39370cd28623a4448d0c6958469062962a889a7e23a4ad450a194925c9b095a8e93a5a28a4284e96e54455cbc9450c1097344ab9410c717949d6b14b20c2b5130bca5a45a6e2f252444d3751c4dc4dd692cc3454f2ca226a883524ba6e524af856a9e51cbe9512c620d5b12b50c66d3107315e31cb49632822d2938b328a2e4409512629789b9274840892ccde92e59452d7b1454bc9888b13653d3f4d452c52c8e995286274639412c24c52d0aa2f24c57b2a222cad945143484b2a9a11a14550c26d211214ac55d3534a4bc57d4f11d64c5b81d48d4dd2d11d60442846a9625aa49274cc045a569a842a224bc3d89f25cbd9512862dc4d82532a1142a896a8a9e91b))))))))
(br 130
(br 74
(br 149
(k 8 23 0x15d2823f91b093234ab8b484e8589715bc5aa820ba9f8588fa9382355d28e5e4b28716b42749b08d30c4954908d2ac504d30608c72464bc4d85749318eaf91b18652c158573a2246bc9a516a4687d454554a485d2644942c4498cb2a624a9388f1a626ca189d182ae87d16a56c6d051ca7982172b49572a6ae9412b6264635552b2494a486d30a48c59a6a0b14544ca8a2de444a08b109aaae4f8af0af51c5ad3f0b1186504579a557c4fc30cab58450c9293a246a286884b98e2b2618af23c4546317716f4fca5a6e1464d86394713f2b26156f0e669c66d4f1695e4378932ae62ca593528615f5e4305934dc31c27c5093aa08b4aa69380e29398e2d4a28919561628a88f34d2d)
(k 8 24 0xaf14312d24e618a315e46c4c92324a13a659661dc48c8d07d13a2344997224aaf83ba9234c48c9385089b9266085c9662d4898652a629244cc30489152a6534aa9492ae53d7322c4ddb109f6a42e4ab08f2644bca1a822de9284592512e454a68b529e8889196f16f44d850771128da6a04ca262c46524626a3b93f2be196a489f91a594a38d09a92ac3d84fd1332e4584546556c1824bca091124e27ca3a6a57d7b09791527e5543f92729e3b8b329a1ecaf95b2224dd6d0a793716b4fd2728e4bc48d354944d41952f34c49c8a88d07719c1dc7d46cc709326a18e4d448d2f186214b694b5249b83488127eae82ad3510624c3994b14625e57d2d2b251492a2626e608698a49561b44889329e1e45089296a3043995750c57c9f92529e1d48b15f11e2d44f95928a534aa94f24a16f4fd434442c47f03b2925149292346c4fc4dd4b236939a212d25e46cd112f30c578cb16630420492a4e2749b))
(br 90
(br 104
(k 8 27 0x11a2362b94d09191a54cb788b14229c5883a9123982788923c368a688b25e4fc27c8f1ec13e9384fa3623c3d12d2cc4b45fd2726c44c8707d2464ac9392526a1744690a0fe23c3694928a48c8993f25e1ec4392e25651c51d1b0daab263ca489b2be4ac1748f2c20b2be94325a1f44b8a10422345893e26a4ad1114d27e304b71371828c854d1b5142cc478c126e1b45088911a514a38974bc43a7a1a646c235231164dcab820d4b4fc524971662464448d88b11e4484691b1d4ab)
(k 8 31 0x5c93f4d4c09252a223d3d2461f49689d28a27acc89f91624ea19712c211b49caf9432a246496a6e24e494c5a2224ea983051b1a64b4a196156c27e8da920d34d4a595b2e24dc929972922e4235230e24644e92d0fa5852f11127e5584fd1b2861f45593606d5bc2b86b0fe13426c590c124a56c8889f91a135234b927c11a0dab491634ca293213e1c54919d5c49184f93a1f52b28e0508ae22c3f89b30c6594d1352e4968ab12b27426a3f89b11652465a9e51c30c5589d264b313708f22a95943246256a291313f274218a715651cb71271a64945591b232444369530b74f4b1))
(br 70
(br 104
(k 8 27 0xa14ac2b96f0a34fc698a72dc2586b12327c458a49364bcad91b0ca54c57497956146534c30c322248c498cf14e3d88502fabe14ea78cf0a32b652d372de54c33c810ee4bc204a38fe21c1ec8f0da2562929186d1cc6189b96e1464ac8da2210a56c9307326c1ec17cc72ac5344ad2334cb103582b22257c3195318e0dc5387b2c44ac1c4c724c1c4a30de1fc6789a98623c2c4731531563b87d0b11024d86393e22c970b722413e9595311634c9785182b2e25a4358711122042b84f9068d84d4c3194b2891a9a13d2849a9272565743288128e1ec358498e26389b0b7146b08bc9132d22266393d0d248d2d08125cc1)
(br 99
(k 8 22 0x2de45449c588d65ec4c89e95613a3d83d8aa9563b893a221735742f98f12e48c8e93726a23c3e86b14254d19065119454968c12d64dc9397b44c18628c5595112229c5c8834f449c650ee22a3d91918223a504a89491446052313a8d88a8a312622a398a71152ac4754d1322742649711b5ac889162be5244bc1649f2e4305230be0ca9b88a9621163e83691e18235840a7e0912bc7b12e15f284a31322f226a9b98612e1724f85c95e2c425d130714fc1b49fa6e0f64ca4e11e45423cb91826982c5152ac3045c93a2aa13e609914652b)
(k 8 42 0x1bc204cf13523615c2aa4754b1352da8d9110f248cb927c46c7d0608912864442b86525a44c3e9169f89a92321c126958ee1ec44846cc120c46c9b08d84f91b23a444a08470ba26aa797b23250c2e5530da1845248eb229587722c9692711b26c4181726086d2a24645091113619e8d88327c731152924643696b25a4456111b2244bd4d027cb91060e49685d26a45a7e44ca395e1723388d86795e5447f0498172938e65dc6188a9165243f86d27c554a111295860a7e126b589b24644cb711e0fa04f9725791626c618851125443688f0ea4b827cb92264f48c91b09349c4189595e2049d1a609b1126088f28c2e4a7027d2f2da1749a91109f46cb913a26c3b82ba9e5348c9130f651c9188916e5585b92315625c3d87715e4c8b1)))
(br 62
(k 6 23 0x10224e4fc918630a25246881948533c3d9430cb4ac40867a3226cb114e13a4b8919a61625c88b22a2244fcb7)
(br 78
(k 8 29 0x11b0de1820f216d372fe49491a4e24e4b9661025186790615eaf88f08d93f2cc7714f2324fc33c552841d55109350c5044081e42d8fe4f88f03a8565083b07a19c258af0e65b8870b32641373052b1372dc41897a264584f81c4af0ce5449b86b09622c4c8972cc4394354c5444f925286264a712b2ac1c416e1947f1061422148113f27cb30e62bc2cc9715658819e24e26e8e89f1fc27caf4aca896657ca695b18220c558732ae15e4dc5392e12754d2f09f48c2056332c08a08a5196e19441953162174578970e25c88c8598930932563f86f0ba29c284379820f24f84fa7e13e8d83d86f14e4ca4e13e464a88419621544f059a32558a8a4616629c3792325a4fcaf887142264328c113e2e4246c89652c44947525cc712b0b34943c897182236ad8831122ac3992310e29c658930b32dc9b)
(k 8 30 0x5891b05883b46c4489110630cb31233042852b10e19426e4092e1866988f02394212733c608c30ca1a4b311b2c428d530721548c9431375144789b0b10f419e5983993e07346cc114650c4d87929c2441ccc118650cafa5e1a22cc6086525c2c4344c134c49ccb4f42cc29c284b31b44791616629c930538810d134c4b86530427c9111e24ca28ba236116328a30e6204699232642cc1e9721364542e8b12ac18626c4589927c50c4d9530ca2242051b132598608e61022c859a9223c46ca70c328c464ab0cb34c1429388b12623c558a32be1566985d2e51d))))))
(br 102
(br 145
(k 8 22 0x24212a4dc8da6a1643186d13a2b4498cf16e102234b90971514dc4484454d5844dcad13a26c2d51b056a6e9084d9564f83a89b96a274234b924e544a393316e4442e4812c24fd4105a93362cbe827c9b2b4319270fe2dd2d0ad0fe49c4e92b0b94549984f9568e82ac8d94f0ce17251a6a51c5451111126a938ada8611549c50893902498b72cc2344d85a89f89b25c3c85729e28c508ad2aca393312d4444fd4311b49c4984fcab1661f4449251361bc4f96e26a4085993a68829e4aa6a2863a9270f220c2f899a7e1265187d12f2244f95113a0ca15f56c9f97b0ca5448e911286689470ab24c5251518712e64ca393f13a55c4b5110b94752b14d1f44491a09f2e4630a12b452456890a564fc5185f0f62744f88712e46c6587d106584449270c64c82647b1fcc7)
(br 90
(k 8 28 0x4f9412364f45b8892e23445994d04684f88b4dd1b28251c4a9850d14ac46cb31475243f95f26625cd094f2d25345b92d141242224a487114225446c4b9a29383a93350c484cca4a9a81129f961264959772b62cc1215b4a49852aa264a08af0d12553524a2dcab44c235150559161ec22c7f27a1442285593523425c9f29a11e9389597213e318558968e2534a986f29e2664786324e26c3f87334427c418da24e5984fd2d26e1cca788f21c2e626c689a125656d3546c1b4b708f45511)
(br 85
(br 155
(k 6 11 0x23a4fc5b846a224bc23c5988da7e1a29882a95a166a784b9969a832c7112a2b45b93216e2644aab229e4bd4d)
(k 8 30 0x4fd3518e54d4330a55c9e8d12c20e2928909154c45b8a0aaa4440714bd1d2d65646895318e2dc519331810f2ab961262484504a995f1264d5552229585048a94337a64495a7e4443789325e898a092f2864544ac639212bc4d47124a2be4ad551254cc6895951c1154d4b49492ba5649e8992b65054b27e4ccbe89892a3445996128e54ca68c7222a7855c1c43ba7e0a28a9850a12cc688ad2669a94f2b28d8a792f28e045a969aa7e344599431412dcac94d24aa883d8971664bc9b08b08a8e262cc494f0d2154b09490de114a095929a1ec4f92125497845a3a1d4688a989fa56264909492fa55492890a6a1bc4f85953f2b68992f2825640ee46a3a1132547931c32c9d1351a25b84f96627e26a6393329a24c378cb13e2cc13e2ea2a494ac94214f1354cc5189aa262a95a14206a998d126d2d))
(k 8 36 0x1941a8af09f1352425f4579410e233c4b92711e26cac88313e4c87b10e24c5c92529a19426aa08710aa4082eaca172429152842bc4c92a0952bc5692d09331c4f94613e2549693709f8710da5798e4c4a689704c8cf4d5130aa21431d15234242568d226a5b85b9530ca2144a96113a46c6393134412a23a18e26a93a820aa979612a629e8d89790e50815492a4ea684a87219e318498e2454811364b4a88b72cc2cc1b47309f5342b8568f25844789b10225a4e863946594678cb1062e45b9152363a85680e24a87b27a16e8a91a1946653719e22a31cad4b456d210c73444089b96646d11))))
(br 90
(br 154
(br 138
(k 6 22 0x11929629c6988f28e8d8951121443686529a4b4d48d09490ca2cc9e86d12a5c84f9425f4558468b92fa284a686d166444710a12dc44545)
(br 104
(k 8 32 0x1fc4d825e4fc9b83a55466d1b2aca79332562b41ed190a30942ad43048c9f266a58764683988d1344a8234698a3236568a707621c4a92511234852c8d1161fc4a8691742364687323c4cc5f5232dc15a5356f4440e60b49992f2344f9232420e44a8398d2464e89492b22852d0898b21ec518450fe20c4385696e2244a91b5141a62792b2362b89581fc8d46c8512f2961cd3d0ad12a08854ca692f5bc2897125a4f4a59491240512349f8b313620c888428924f87f28e4cc4793d49c4b465)
(k 8 32 0x9ba220711824acc30a124651455a5a3524acb392526646c42941172888ad25423551089144304750d31273043889b05ca4646c958ad2a2468568f62a236893a7e444a1925151136a685c91125c23496941464141524a29a12e25445588f2b49794d08d4649f8710a225c92846972444a199714953c1824695b2a24448c99d24a13447a56b78a095b2b250ca98ab24a4bc8c8591420b497228c5387f10a5442c91a8d8d34f41829b92d30a5b4a993f0f625c0882f8521442688b0e220c9e9512862ac8c8a724a4444a8d223649c990972221d44d94d13d0d226c219452b2614a18573046951930c9f03a87f10626c578a31164f8992322324494526626e918ab2265b822c5b9b72664bd3f2324944bc8c947142a684586d264ad89ba4603b2b48993369425c631671162e4608a124a5349509f49c2649394d4f5210af0994dc4f8a30908ca4b83aa3621449c6906d3041d5a511926e568ab11b4f4b3)))
(br 138
(k 5 16 0x28e1f45689f14534cb68b91825345b81552c49527a22d2b2341b57d12b182b88959421645c4b3)
(k 8 25 0x49d112924f84dc4ba9a4bc4d93f0ca23c558478da46cd10348b927a2bd4d1a61e84449f1f4458b2a562cc444c314f2564c80ea1cc3f8ab0aa2664d82794646cd113e2362e8ac94749c3457d2c45b8591162cc9093a24609f12549c3a95f30c658b728a274a58b0a469592f0b209728627cc987b444918ac96508d2de27c9389396e64d1109751491865296246534b093a9f889afa28a23c999252aa2b42e94b12ea49a20b129a939332ca2b63989392e2248c875226584919420c325c4444bd4d28644c378d311149cd114d5243455b0ea12e4c89393726644ca58b709e32c57a7ea989384ea7e48c3291330413a95a820971862dc1947f15e28c69a224bc4ea422d20b712e524cb9372be5648cade28c3f8d34ac2564fc4b95f1a688a6604f2be88a9a4bca58c122c49c49c992cd2d17d0fa22c9092b13d44485)))
(br 146
(k 8 33 0x67923166688791270d153c99868a461569b8451027051914b232d8868a7e17d0ac92ec893f3126888b0aaaf86919132c4649b0d129c2c4af16e4e81fd6f23227c559b916e52c9997912a6744dd7d0a5a324fc2c83d28e2dcafaca525a11232323e848c48c574aaa32598a30b32ac2ac9b14e2bc2469f96e4e89f868a6ea694f29251d810930cb2c4388a729230c6890a4c4a889122214314220ca68ab31ccc89b4b45c8256aca8e53453c32923262b585d0c65144d91b25e6984092326490935)
(br 138
(br 140
(k 5 12 0x9a98e4ac46c91947126164c13122cc369130c7256b88b7)
(br 74
(k 8 25 0x15f11e51424c5549192b0a6a469f88f2c4c72960930b148c3795728aa693e28e8d89f8a696297814949cb131ca595d25e22c4f8795c425a95a2628e31d31059c810b92848d0ba11ab88ad0ea0e434d3125a1a53514514909fa5a30cc98911463a88125e27e23c618452ce5743e92f09a554ad9421944498e0c349d6f2c246c15a18e969620c72c4ab0b132c1aa560aaa56588d215a286638ab2ce8988b564162938ab13e1b42c4c329618c4d9452c246c5c84d0f2598a193f046a56584ae85f2869689b18622cb693528a46d11)
(k 7 26 0x699612221e43289725a22ca28ab11b0d31492c4c484ba8e1645b04f9a6a69710698be244ab096865564c489105e5a4b89314d425c398ab0d21bc979850da4ac9a89f11258448a461232c4a709a92327c509615e44fc95896a6648d1107b122444b30530de22c9e8a1a5e4c48d90e25a8998e24c0be958b32dc236584889672be2dc5392b48ccf08ea461e43789316e52c4593515611a60961262444b9)))
(br 142
(br 78
(k 8 26 0x12b0b5a6e30212b205413225a49f850a6e26c2643aa4214f1d4d113752d275542ae26e93941136464a5aaa918234ad9892323a9794b418e48c4588713227c90aaa8d893895a5a286918af236ca92f0d11364f4a092d0589a22a85908a32cca8a7132484554930b12b4458b916e2bd330b712e56c4d88d0b21145193d1551622a91b09732c638af25e55855863849c1d53723658891a9e0fe248ad18e688791121a44c88b0cf48425c559960d12c4ac9420eaa086c44118e228688cf1bc2c4af0b12e555194304574a116215315648c712fa31c4188c8be29cd10ab2142dd211194f48daca28612e959a50aa53cbd8a308b2dc4ac5bd374642e48312356c9e89189b4bc57825cd12461e44c94115e1645ba662324aca198e46d45)
(br 154
(k 7 29 0x12f09b1a113718ead9694ac3055d0c1514448af10a4f8608ae1944793f0a49829384fa7a21c22cad9323428c84ba461424fc49d232d2bc895a661a248cb7018c9e89b3044693e4fc5188f10e2bc3b88b1a28d853c9798e4843d92327e214ab09b91b30428ca12222645786533c2245592313e2148c84f98233c5b96618231cb9)
(br 104
(k 7 23 0x1453225f4129111421b4b888d0a15649396d2ba4b4a48348a11560d44d83291a49c25ccf2325b45154929a0ea3683a8ab24d55060aaa2a8a4b0a12b1cc3f88b2dc234a70a192e29c4f8152fa57c8c89b0f612e6983915544496985075266918369260fe23c7d09fab64689988d30a5196201c8aaaa8d30d21f4499492b29e85d)
(k 8 27 0x13708d1421bc50c65246aa93d1552aca2919055a661fcae87729a5245092715e48cb703592e24cc18251664f4468a127cc28a182284b0ca27c4dd2355450d451112ac5b8b6a3216e5053d17c1621623698531c18e9192f4843d848d2b11a60c498990f646ca792f08a4849ea926984844ad5731c9988f23659c5797b1454fcb694f12113c398aba8652cae92f136ad82563f8a10ee224348391264bc24d2704d1ec2f8ea21c25cb12320d49989b0aa4f422c8d3042ac9394e16246c9f92114e1e4a289723215c3288f1564284dc4988f2842852316e2568c9450e625ccf08d18e27cb9))))
(k 8 31 0x54cc71164cc5b9231d498855a42222a68888ca2864ac5894914b2ac59a8a304ae8509a201cc7f25e4ccb11363045792116621c4f92e50cd484511624c4c92a1892c4a686882d98e1943d93d49c9088b133256888a4afa699190aea9a2c40e465132164a49a13124bca097d23450463890a6644c8caea18e1a4a78b72225349f92f24618ead82568893e368398ee51c99849cc126e4a85b91644c27ca2a321264884b8c748418e3a94222257893921226244a3933119305530b72b625c8f0ca16e44c3d89b1374ac4a9321422426995d2322dc3087b2965589389f2322dcb3050a6e514cf0b719e304be9112422ccac83934535))))))))
(br 103
(br 130
(br 94
(br 155
(br 91
(k 5 15 0x13325634447895a4e44c0e641a964b8550be2ec5188e94e2cc344a5)
(br 140
(k 7 21 0x529a225ea88b30d25dc8e925266266a292713a584a08898a58e629693aba0d649c9996711646cc707f14528ea591b18e55c305354ac3041cd352242cc588a7354296458bb8d64aca397d2b613e5d91326aa983c860912234c3)
(k 8 23 0x8f28d1b2a659c9293511617c46d3325e48c4484193e08d93ea88ee27426a8d92308b4cc30c4b29c1fc1fcc310644c14e8da5e2964595323a4cca508309f94a478570ee444309411021463e83f93e116468459252ce25c6908f2c49984b98e2752b0288a72349292b08e27c4e8a52e413e1863f89aa5e474a516227446c692da2365c96626a2465888916622648c4989724a474c087d2c24446094a4ccbb06a88f14661896966282348c705291e4b89d11a177584a08d50ba4b4810c20d2588a7816c4956323ca508a1e464c8d16259c918479762364f9a211d294b088d25a174589232ce27c6384093a4d45f13d24c25c4f8a31622ec59c831cc31c2e95317699823c1fc832d6494c594f266474a32361740fe9e92522224c5d94a48c4f86b1132247d0a7a6a5049e9722361aca998727a538448a730527)))
(br 167
(k 8 28 0x23c4f852a22574518b908f2742dc478b920414a898a724c2247d07d34445852d274f427c6111325623d4902393d49c8e949116428a392d2ca5749f96b2b617ca495f2964cc8c8b594b4f43451d09b46c24c6b12b22c26c2249354444cad94b3162968ca6a2f252c5e44729c584898c71725b85b8b92c23443308caca18e9a92d48c8d24a13646c46d4716e48c518959162560c25ba7e27e44ca585910ab384e98e17229646c3094e9982d85394626c4e91e1361fcb309e9a207a928929aa4b44fd612e24446082fa8224a8e85989b2a231c5bd3d089ae6b588f71c0ae5187f1ac5049293d2e5271bc51c26d1b2664fca58305352d2584a08b097d5448e9331414644ac998ce4f5270598d22244fc9b0d61f4c897f2922e4571475dc4584d92755c116a58af2ae3b823c7331c65)
(br 147
(k 8 24 0x9e89b05cc7b1aa53af62a28d8b38ca12c26c5b13d14e5c84f5672bab0816cb33164796b0d12ec29d970891ac2968c8be29646814a1f4308af27e929062e446c9b13a04726d7b29624a44820d7b11e2246f09f1125c4bd8a3282584b315f28e5ccb593f2a60742486f16e224a59672352b17324a234c497b1a258cac830d514d4a38a58b130a59c9fa5626a6b4ae97b54c31cc11472a2978a8a3230ab08585794b409d22551256584d3a828984e95317228ca88bb12b26d3309b2a20b315e2dc608851bc8c88d2245c8a38e613f26c518c7316c185994e112b3854d135e429d6f0a358c998b99335ec46cb08c71822e53d0bc94e2e89f5b428e52d790735449993d08f0e6b780b657aa64485d2462da222a892d27ab08a9b1e256c581913e1364e8d5123113494b918b29c97)
(br 151
(k 7 17 0xb113312e52c95a320b668868a46226b685517215b172bc89d2c24fc6a92d2fa4649b0af232274998a71495e43451d1474b451d3d09d29629c45a364684948992e57d630af08125655c9b04dada60895a825444cca727a10292a6a0570ee468891a25f49288a14a4645cd3d2cc2b62b64b93627e51cbc97b15f58c8da26172bb8b789faba52c204bb162598b793a15e2325288f19c44c9a8ae136ab823d1331c65)
(k 8 31 0x31ed8a6a5e4d69772ca1a46a8b12ce4f42289d22209259c25c5284b94b2bd191722de5b85ca6a0c24da562963544d91b27a54cbb873176bd88ca462569689289d0f609d24a48c2b9411165ecb5abe2dc9b1134442a98912d5b444cb312359c4b57723a4f425c5756718928a5b889b7649444d6f09d5dc52cb34ac2269291154448ca9a6a0929365849e8928eea391d24613695a3612e59cc34fc2de24aa395b2ce2269a88b4fc8d9511675144b4a8a824749eac612e16e5c8c30e62bc4fca324626a4989f23663826c23226cac9062ca9292d172a38852924d52b34a5b4b19514cc5ec9a92d2462664d94e09f9364d52b1472dc2dd192365f4a89672c629d57)))))
(br 104
(br 162
(k 6 26 0x4ad372a629c408672b2244a393f1661625b8852ba5288925e23a48c97abe236a8858ada0812361944d94a6088ca9a24c1331cc2486929e214a522244c6592f2361463289711231c5d8911f49a92d)
(br 82
(k 8 26 0xd658c970b128c4394d1160a6a4ea999656c9f845a9e1460cb49c6d2cc4cc9e92b3049182cd5d44c49c7f0972565b83988f5f4232598458ca4cc4384192e224489470ba0e649c958813041b5130811124689988d2ba3b86588129c47412d331465b82587f04b04b4f4970d22b22d848966186b582d07354c4f85b8ba234ad8a685b4fc1285987628c4d43f91612e9791e0ca23493051a3a48c898cb1f45249e83f8938868e92f09727a44c919472668c8a5a9a0a3b4ea5aa214ead8cb2c5371370b30b152449c6d13616c8c9334f407a478b30921cc3b89b474234588772fa674608ca44c4f47d46c49c9b8cb16e5d449d5d0fa11b11e25c4f95f2a64bcaea7a1743e9754ac3289ea2248d61)
(k 8 27 0x1861860899265396f07a20c3b96b0f66388f0b64ac8d0b125c6242882d0ce5642287b0da1246589312e29cc10b11fc4acb71532364d88884991a4fc659132564b4928d20b12346508d1824d4448cb29e1bcb08c716e46c3c8899361947306386092220c328392a626c48c638e61624084ad3d5843046396e2260d2958732b624c8d88d9629b85891e3425ac449330e66191a5182685d1365d83089b8050e611a8991b08d23c3b8459365884ad372224b48db5224c205530b20f45d82eca32442c57d05096eb796111225c2149f1963e83288116259821ca116e1cc458468b725c658b30b726cb084693e2ec75)))
(br 99
(k 8 30 0x9d0519492b64cc9e88e8911822463f8b10da52453c4f8d656c4d4c34ac9791a1464782048d0c149c4392625ca101225b9064d48a9450a61ad2b24a48c9794f2361d4b68970c224639822a4691d27a958498d61cc97a4e162618589a612cb904793513520c3687d08e27d2b12e1ac518f605f274ad9251722449b8a124644c29246a362369a8c109653815e1f43491a2325894e30c328c10a611a4193f08a94e5243f93f24a20ca89371a61847716e1d415d4ad1526a17cce9712825244189d2e43988f22c2665395b0f65ec898b5a561fc5788d23630cd5046c4743d8a706f46c2c8b153d2708356cb282d8a3aca278b292754449d23274508870452e4b684896e1ac102938ea454459352cc2ccbb)
(br 137
(k 7 24 0x528d51b4a89372325143a8b92360a9a4ea39112464fc48d5112b4bc5453712f29c4ad592f619d49c49d4b5045754516f4b449c9b10a4e84e96e24e29461a6a26e4b5490a392b49ca8844a6e29c508b710a21c4d8a522a5249a94610ab68bb)
(br 89
(br 164
(k 5 13 0x14b25606d2845297b07129cc3a361365c85289a48c2e4b709a94aa692d)
(br 106
(k 5 20 0x6f4ad552749b88c86d0820e83525e4b44dc4d0ca224429250a210a5884d8fe5b4a8883)
(k 8 23 0x1420de3689b119040a4a08a6591911b28234923123245270671530f62848e8831229386d1c4232ae8ee0af204a711d0ca1e44889391b1468c8918c69b84fc912a61bc550912c427e24ea9a4a5fc3c99b2b648c9b0791364293a0591364e836aa22568c9371061bc618871023a850ada0de4dc338448fe22cb705c48312b1e4388268721263281d1851d5271272dc288311025b4b90811229a81e46d0892bc4449d1613169784588f1760d49b8a307a214159222565897506505123cac8b928a26c9e9810de8e8574a393d12293840a2a5440fea8a6a2145d8b92842563387728a204578a7116418b793d176274b096b15e5c48a91129612b5754725e2de9a89a0da28e584588912222691d11e5144ea9a48c53c4f48e93514620c918bb3369b8af06d23648ca686f23a4ac54483222205252f62e4116369369f820cb12dca5)))
(k 8 30 0x29537304a108a986468571021425887d1aa1624e81b9462f60772352f2e412c295372dc07f4fc9a8ee2dc6595e16e08d2e51511223c575190c22ba9a8308b74dc6a88553c29e59c2f94a23cd308e88527a2893f2b2584a28588fa354969a50b71724e86114f27eae83555734c8d93612b24e2bc3993712e48c4f51d09a1f44183391e494b90da564888419621424284f4b930c448a30b924e28c3f889116116a78d32f61ec2345c93611a3a95b0e61b44ad1928a0ee57cc697d0ea5148e92323234d1b30426e5087d0d62e4699191625d8618d532c46c22c3e8791ac888cb28a2244885c90223ca891912b2c423ca30b91162c54f0a11fc698618ada362365c87d26c1029b97629e3986595e52811e0e265a561cc3f96324646ca9a4e17c3b857a3228c32cb12a24e93e24e48c5c91b25a1169b86991a53947))))))
(br 105
(br 109
(k 1 0 0x0)
(br 106
(k 8 28 0x26248c1365554924a2ba958aea6e1748e92d4843e8850a52644dd2712228c4ac29c9b27c27d8508f172b9895a322564482424d85d2048c9252625cc3e89126a5789b8ee2425d89a8b953c49cad09b1062b4a39372c407523c25c23d2722a4842da564ec1ac4b12b4cc4cc7b2b49191b08f1fc4bc7302727c9287112622c2241791912e1bc478770c60c6244b795d25e25c3b95a4dc4988c91614cb98908d616223c39a4e5388718611b2644acad2bc11d4ac9087314e4d4ad20cc7)
(k 8 30 0x1374ac49c4ac459191121a5372c6534af89ba424f8870b653c3591e55c0c322c398c11629b9062224743c86511a13523a5c48892f4ac4b8d655c9997b0e648c439720834ac2368e88a87d0ea4843588d0ba2241063aa6e5449e97f12223aa2a5615e9a9672462569789a92b2461bd5b0f66385149a87324224cb194b1768e9331dc46c0ee2246b039a3a2441cd3523c5798ea784791526e25cb92b424e49447a564849683b8e61945c88e92e4d8444a29354b4a092f0f656c3e91b51c2564d88f20426a9b9252f654ca394f2e609a94a398488aa1bc5346d2962243b1214b41cc4185316225c4486a11d2b4630962763e89a93614a428811211ac31c7712122ca7)))
(br 140
(br 106
(br 65
(k 7 22 0xb328c4cc9595e21c29d9f0ae1663b8a38c21fc3384dc3985395ab798e32c4f83b91611e30c908ad15e26c538871961cc4f92e0972965e8770fe1844589b89731ca999319627d5f0c70e62cc3083987618c3b87b1362c4a995f12e32c4fb0e1362cc518772665343f96d2b61cd7b09095a29c598cb0e6ab89d84844bade638730d626c458cb26a4cd231652464944488d11627cab8bd6042c515)
(k 8 35 0x25a18e12729e26d4d25a5149297a11a358578ee4ac26c5b06a27c658a596626a3290218e2cc9395a1f424e4088f0ea1fc26a5e8b326c498871861dc4585ea9632c2465995a1f46f0bd14e113102a392f14e32d211cc13e23c4d8930ee32d210c41134854729e5844389f2fe4dcc29351550ca13c3988f09a27c8119630c4105e90244814e5791a494598a20b7a4252c3e8f2554938a70a25b4659852a64955109395a988204af0392cc7112126e4ac1a5131121143a8930da1dc5987d18423515023d210fe5689f1122bc4d893116146288c29021c46597613a26c478cb2564cc2ccad0ca2ec9887d23a528b10b103188d2de22d2b1862ec978a7266274918890e62bc2ec938a72ae4d97a11e2eca51371215348e9350fa26c4495a1464dc5885b2ae49c499230ee1ac4387308f2ecc712b27c2949392b32c97))
(br 94
(br 75
(k 7 25 0x2565146528256c2254b1451dc4586b12d23c18644d4b29444c7514528cb084d4734dc5bc9598e2de4dc6387d25a27cbb13548c26a95aae08f2ee9b8c75341125444d9532b65052b4cc09a97a7a0d149527068a6e26e398c71121270e66892f09a2248f2828e8ad9512ca4c49e93315e30ca392708e26ca7)
(k 8 32 0x28e1b44d4a52d2262b2861a8a1f42eca2a9e4ac27c618692a61f5370a51264f55d14509d5952d302584a88205353445c44488a1131cc348ea0ca4d4a88529121e85787313a29c1e8550eaa08978af1264f4ae87d28a4b54d141256604b899525e294b2a3a2260b79362b5130a34dc618e60de478568510ce30c9b89f16e1e88988a1331cc4d8b113a5347514e46811a578a51134dc33a6a1f4968538ad13e2ccc093b1762744f4a52a252c5952d4bc1669a873302116ae81dace4b55713525aa282345294e6045da6614e2954d09f48c504a2a3a16f44c539362798524a0a74cc8e8af08e87a9680ac810ca15c638734d40c751ca5a6a3443e8399624c4b09412a25ec96a2626a25652d6f57c4d49b98514aab89295128255d8127a4185282de909511a22c44d87b176b3a9a5ecb98652ae2a6ae8551371d424ab395d2968e9332c24c454d2d25e48ca3841a5644cb894129e1e527))
(br 160
(k 4 9 0x49dad0ad4dc3e9452ba6143b88b)
(br 144
(k 5 19 0x52c9a97f2b648c959331351664aca896d13a978b7aca5848d95726e1e44689a98e514b88c1)
(br 86
(k 8 31 0xea8e9710b30b881d8c1234c715b25c998b88da52c5d91b0a127c6243908a9a87504a1a4588638832b65749b92753429a58aaa1662c89aa7a584a8ade1354749313126ea28598ee0c725626c3686116647458b42114be891050a6ac489d28a0e43495d32258498a5a23a22aa68fa14a2de4b45d93b26654c39913246534b48d08931753515d49c9895109394a9e817d1d2ae48cb392b2b6aa89d05bca5474a693d2d61f4b113551c4757d14f24654c4dc752627449e95138a6b4ca97d22651ca6a8a46cd1)
(k 8 29 0xd128a5543992714e13a4dc478ae96f2ca51429e30d5527a2ea4ac92a6e2deae825da51869784b9575151d12f5f44949794511d19535344a502c483041a6e4ec9e86b0ee4bc6588f26a53c4d8891225288d47425cc31424f84f95e2ec8d89a9332de40809d49d1d2ce54c54c672a256ca792f2c255c98893a7a51ca296526a28a5791b12728c54cbb294b314f26e1229398e052966b883911e0c43a8410a2184d09811a2284790d128a9689788f17648c8992712629ea29612ca2c4399330fa46d15))))))
(br 145
(br 80
(k 7 22 0xb346c6888324232cb396f2568e92d16e5349a92522608e454a692523a29cc705989394a8e8c713a14e4c88e9620eea087d4dc16f6444d4db26e274639210421c4a6a3a4945b961342504b914d22a4d49094125a4084d88b26e49c3f8a322617b24a4084da365989d05994130a20c08e409729a86529e474c70bb18e2e86395a2264c84d927166c899a2ca4d44687d29a2dc6889d0ea2c551)
(br 65
(k 8 34 0x1514dc4dd5b0771160cd2be5c4a485ba8e2dea89550cd1829aa6e32ebd9654ec05b8992c230ade51ca8a6e2cc6a89d0293345193110e67ca497b17c22c2d856a6a2c4a88e60e626a57cb3a7628c4e8a893513571c3188d292668b7b1667cbdab60c22769a94e2768a98e3164b8a38d544c4eca88d624a6d82dd130fe2e46d9510e6a58312c58872be9ba6632c56c4b96f22a4d84b8664475711821845697f09711ca29360eebd85191a19c454c74ac59825c9b25a09b2e4cd09749413625d2b166078958ae08c568a28cd31c4959f0ee5b822c3e84b2c26397f0ee3f84e8ad21c4946aa6a0fe28c544c728a2be6a8334c71369a856a2a1726da264dd3f05e4a4a6a1f44e95532a5cc9994730a4b4b0a7644ca5889a2a19a9885e889ac24d88e99636d27)
(k 8 27 0x11d24a3345286b0e60fe6a8b914e344438a295529a51c6889291d2925f4b093125a534b194557c164812d662c398a726625ead8db26c23a5c99617236c4f8c72c644d150a72b62ec6d85e8bb26c62d2b19a21c26c63a2626e36d3f137226688528c126e658668e29a851c4acb926c358909964546d8c72dc1aa44c8e9364dc6589f22a31c6da4e1160909726a8908b926a5e8d129c28c638871721fc2d95a0ae1163b8ad1a225d2b12b1168a88d9b623a398cd049ca70f24fc5192b14a244389553545891d08b17b17a5f4a69354fc999271b62b4b916f1aa4e84f8db45424e4554946c9b0639372564fc438914d40be63a5a1f43886d09b29c2dc8109b3346089d0a713649cb912d344588a50a74546da26468b3)))
(br 150
(br 78
(k 7 25 0xad5545049594726622c4f93111317a90895a4e6a8d11662aa32c650cb2dc5084504697a2be3451329a2c42dd1d08d53c978d5222b282dc9b14217a538651622b4658b31a224ec29451540b29366445b8a72226244984da422da29c5b8d21cc1cd372f43b8a125c2f4979332562dc5199a17a6388b0733444f8cb29e2cd25)
(br 137
(k 8 33 0x3542f9452f65549d95a64ca589b56c3a8bb0fa4849386d2be1891aa5645387b18623c6594b0da264888bb32653d3527626cafade18e16f4fc57d2118e52ccb97711a2965b8730c70d4b592b25cc78552ea16ea784514e354235272f42c4538cb1aa4bc9da6e08d4d43a9421362dca495925e3444893b29e92826d3f29e3445b8ee05787d24e4b89fa4a4ec2b6b1a5e07aa78772f43c8911272645084510e17a9b8b09a22dc8104bc538c725c479610654ec6a97a0ca3c84b9622844883a8fa2968895514b27692af21764ac9a93b08a5e4be8a72ca8a8639372b64c4b09a532a614a48932ea53cb792f08d2bc234979312c21f43b88111e4c84b94249c4d5110a0a6a568451651946a55511149453d1512718e6a99a1026d8ad9612de5f4438a72ea4dc659252b24544c8b72ca2c4b3)
(br 101
(k 1 0 0x0)
(br 83
(k 5 17 0xb117a22c9084755b2221dc355211165549727651425c9ba66454508939062dc6d8b3)
(br 89
(k 3 7 0x504b292f24a2dc58875)
(br 138
(k 6 23 0x8f1762dcc711d1321ec5886929e24488827ca123ca69311352346a8938e629ab09532b4335250c75b43549b12b1822c43f91626a978db)
(br 136
(k 5 19 0x9a89aa7e9388b2c25553734624ec897f2666742b469057a561945309f5b43b83fab62564d945)
(k 8 27 0x568cd1aa938bb1625845854d2a651c9e82f535344ad88b2ea9b8adafe1dc2b6aa8a5a6a11ea4868ae65fc3e8cd30a354b2a3a0ad15e5544f88f4d449c751361f466847a8226ac286d4bd2042c53f2c219d49ca39aa17ab282b45e8d557ca58ba96e0ea355650972bc2b4c14844743345787d162585272852b08d13714b4849f95728e504608bc8ee4cc579731b69a9652f66549e9274bc26a5681cd1d13711e2c46895a2048d08f19a2ec39aea5842f4d50bd5954f0d515e2562f44d45e8d54dc3e8a10bd344162468be9389aab626a978ab8ee24e4d88b0d53349893d1b62b6584a492b48426a95b0a29e4d57506a91a23c5889759451ca79372b24d49e9494cc17a939332425f4978cd0c75944856115b354264795ec6503552b4744da8a29a17a4d85e9065949d93311627ca48db2fe34425c770b78c716ea393b1225146aa5653d25))))))))
(br 138
(k 1 0 0x0)
(br 137
(k 6 24 0x5c89302dc8924c1b151cc70ba5089b27e142b78ad334574b329e564929851b63444bc6694a32d351625944e8d5)
(br 155
(br 75
(br 147
(k 8 32 0x14a8e84748f17a54ca088d29a3045c92126a334cd8810bd16c473165ac1864ccbd27a2344e94d23a284568ba15a30c5e98e0d2474930c117a30c8909297a3e859c5b1cc08520d1d24a294224bd11a20461ade17a6443985c8b10e6928a5296358638bd35423c4d4cd13a584468851023546187314c3441951d0ea24c3e8851825044c87f172354cb16112b24a204448294753341fc9d05d14a5e866ac21c48312223a6583e8bd1622b4519831126a93e17a2245095315a05d2f440971292474c89615ccc58638d617a428238a63042b4590bd2dc2f4d10c62944f97609618ca7)
(k 8 24 0xa29533425f4c496d17a1969a8891a218617a2562963f94a9a8cb14e2c41fd5f13a5dc1423f98e0fe3985d8b11a21cc711464fd25052d251763053514e32c3996d0f22745897d29a554a088d4f417a498259aa26aa89750bd5b4bb9551064f4ad1254cc0d2535252dc26a0969e95b13a2ec6332212b30c5196d16e1ac4f4bb1fc538458e632c17a9588e2561dc710b19265bc3e97516e468b68af8fe294518d530e58c5daee2da22caf8cb17a29c1cc771861c46aa668e892895a3a504aa86510a16e3f89f0a530c16e4794d3349aa2207f47487))
(k 8 27 0x2ec939590b303292f2cc568fe2e4478a72a632c6195f2a21272cc409760b64693314b15d4bc439992a24cc2991624e24e9aa9a52849cd11f43882b8c71354bc2cc9aa3a14a3f8a990226aa683f8b325e1dca994d0ba0b31fc8127c27c498a5234cd00da5991b2952714622c469470855443896224e1fcce87d0ca5448e8bb2ea166334ad04999a4688b0c6535410112599a74d45696132226a4f99a4cc6585d34a544095750fa1b1205250b30d4688938ea2c56d11d0fa5b8668345274949d))
(k 6 16 0x4c98e090a8eaa89f1664bc4bc5252711b4f44187f24247535081194cd15d23a4e8259625342ccad9952665d43b8b91d4658a7)))))))))
(br 99
(br 147
(br 130
(br 149
(br 94
(k 7 19 0x17c5b18a53d3f0c51cc2747b32613a13a4aa8e2ba5c88e9595c449860a6608f5dc9989327653c3db4a28e4f4bd93b29e0fa96af24d42b29f83eac21ccd28b0aee182bc9331722de64d412e24642bd356845e45844e9192e254ca7941126b793326a182d28c561412d5e495132274928b727a2e42e53f0b931569)
(br 138
(k 7 30 0x1914b4169254b112e59c5091907f2dc4f95919616e628911823529a8b918625aceb760956ec9a9591d44fd6104aa5a644589192aa2dca79661226a86aa3a6949982d8a10e29e82d9592c24cc3153d1f412aaeae21a1574629910b318a969112c21d4b899d15d53cc687d26647579)
(k 8 34 0xc4b793d0599621bcaf93d24420c9f93d0d51624f41b2bc28e598932744f4a312527e4d4589372be34d4f0ba29e2bccb09b93abc85794208e24c1a4d525c18a25ca994f26e4f4508cb26ab789327c2ccb70b895e284348a32ee11cd293729e5e46986b12612a5891a122998478950952ae3f8a312632c509852b21bc731912364d40bd7b0e61d44f8a311d5e45b93330c2dcb88b7a3a27c588c310212a4693326a4f4b900e63792d09e57c8d0a12544e90612c4b89111d09f1421cc6b24ca985ba7e0e6a784988e04f91a2748317c698468f61023b8a306d03a9264e8954cc2745ba8e020cd14b45c95527a399532322757909144c344690a109f8b727c6b0f625c5c87726644c3f98618625a4695328e554ce84727e4cc8c85c8c54f4a091d2bc1b40dea793a5986284f92a6585a56b28e604b891923a12a599552664f45b9626082bd6f28e314b08589726949997912607f4fc6594f2dc7d)))
(br 137
(k 7 16 0x3f98f2e62bcb783e869cbd25cb99761cca789b859a6ab589aa4617654cb5923282968a993528e176378834540de5ccbb2822cc5786d17a274b5883246bd84b91a0de4d4504c309526424d7d18a4dc2f8a39aa2823e8bd46c46c2c4cb232504c1)
(br 155
(k 8 32 0x16b4d45bc518830b15442545d4fc6456713d574644474b32ec64446cc162c4f45845db225449705892e39820c3e95126a63ca79572c650449a7a2ecbc92d2ba1444b96f3164f8ac9551661fcc09412c22ecc78b08b329cb391911e5dca8a7605989f5fcaf8b931e2ec629710e613d25c39ade25a4a8c15dca7853b2634464d3504c8fed79960a25ac4a94f182a9854d7733a494aa85f4cc5f4688bc94f4d48ca4615d15d26a2dc5c88f16616c3a87d5bd3b282604c691d2be1acb884a97660cb58b08d114c4b47713a4fc5754f09d544464aa96d302584c695f2e24fcc187729e4689aa7a182a986188d4cd4d)
(k 8 35 0x9d13227ccd95f18611c2d8d3172166488650af2845884891e6c4204bd0fa2353d14f04996b2753d0ea3543e88d17aa085f53d2d6a68c294f0589669e95549459cb9b0613d5348c9552364ec59d7329e2f5510b58c14f51506f162694c58b72d657c5d84aaaa644889412a2495331150bb59d7128e1662e625ea69252a24cca08bd464535112b25ad5303b92a5445c859a7a4545ea6a0c132c5196b28e46ca89351762dc3a87d13e4f4629a205b8b914e254a993a659712322f4464d511a4b823427d3b36a554cba9a4cc3f8bd28e5cca7a461471535eccb8d12c25544e8b5a9e599a72761744f95f12e48d3f))))
(br 105
(br 106
(k 7 20 0x1cd151121969185b08c9964996b05f2d636c7709f2b417c3591528c37832c4089529c8f058a6227ca38934ac15912c4089f32c871330a7264c30ad1e40b6d28a99471c44ad4331e4ec4f89999604b32c8708d484af0870d624c4885894e4c4a88a30b11dc4488d0b15ac1bcad18660ca3a9a09aa2a24ccb1ec29c3e89595a21c619431b627c97)
(k 8 28 0x358579192ee5c44b9311826bcc583b50c5c454cab9552622e42b46b4d427d971350d65a46098a544455330c551c3e83044aa2a5449994709f3143687d12657461881564264711790e25c4b112d5045bc28c6b1794cc4982f0da8e84f92e16e314a38711022c53d2429589685698226a4b93106b534918609269b810662a3a4c4ae84751b4542b54d09950c31498a2220446cb11374b4618498d6538628f636c0d62bc4987b2be27c478a70fa29a3492a1e4a083aa2247448862af25449e8971022e45b99605bd552c4a683d33a6044481b4b1284478c316e2e42547d1468a93530a5f4978972224dc8c91d0c54c525))
(br 140
(k 7 18 0x4845546887d4741668e98a1233154109598a1744094d3044c44897629a4b86896216e2f42a8b10ca5344692d2b42f4929472544946296f2a21544a9230f2658449251761f45e83e92e16925d1d08f16625ca3a9a2a64ac9d91326e5448d0a7913555310b39552ed2314f5b41664e89f23a2c45799629a5852d35415a234d546c2043e8c118627c4685128e48c4a94128417329e32c89ae2588d528e1aa9586f1712dc6093d2fa31515)
(br 145
(k 8 33 0x26a36c3d94d23a16e44c1424c99a07525ccb1b69f83a8ad4bc4b48e8db2742cc7711d1f41154d43a89d2846d91115a534950bb2f413a659aa15a2e4c989110262c598712f25342a86d0f22748889312a2f45897b27646c6d9af29c5cc4d4cb57c4d44d55f25a988484d50974d4355331624ec1aa59a3a5e48d8bd4dc6282364dc7724c2585b0e621c8989716e4fc4eca32341d44a865a2a3545e8c515a4f8236a88bd2f62cc9d865ade9a8bc9492424fcc698317a504ca9851664d51d2c24b44d53126651c32d150a89332deb38f61675bc969af2421ab32d3f2a251d431b644c8304f9964d48997d0f21766698b0de2b42851b18a5c45e8d51352e29b87b26236d4f)
(br 150
(br 109
(k 1 0 0x0)
(br 158
(k 3 3 0x2b21628a941)
(br 70
(k 7 24 0x554a793f2a650c3d9412922d2222b58b4a3a60ca48685693045bd5d3222c44d4bd0c154c31561179624a0a5626e3045744dc4d56f5a52b089584be9414ec17ab588f041a6a9da9a2f2504a48bcaaaca9311972fe4ec4442dcc515a5245084a962654c48bca6a26a60a560c14ad730c144d15137226282959aa2861862bc5b8cd26a2d2628bd153524ca89d1aa5052b2daa38ce8d129c4ed2f)
(br 98
(k 1 0 0x0)
(br 163
(k 6 23 0xa492e53cad05684a9429594f2621f4b12c65f425ccd316256b5866a761eca187929a504292668ad29a4ed351252740fe9597a11e186598bd14657cd50c892e2b4af88329e4eca7)
(k 8 30 0x13b12b55c538bb226d08531354bcb584538a655152fa22aa699108aa5654ca6a3a23aa18d115358450c892823042c4af9612a64d49784529a5f4c48c128256833488a262c4a095f0aca2a2a69aa562b257d790b362c13529256a565b51d11126a50ca09a531e304bd29a162504d513558c54c2fe5ba5655cb194d2c22ec6a851abeb585094e2be52450d531635046a48a9aa28697825b4e29c4bc4bd4928289ae60e211e2d88729a58c254a314e3d86a93514e1664a8c132c970b4a22344b08a716650cd2869075534618b10ca284bb86a8bd0a7644bc94d1968e9532769b8369110f229c388892f2204a48ac94925468895a6a32c6448a83f962254c49352841fc8aa76132b089a9822c2a68d555427e88a620bd19a5f4c6a225e4a48a10b14bca793b0b695d32a8a8b111525d590a1534445311a2928444971265044c8bd07f354c18a30ad17a20cbd93b14624c2a92a4c49d))))))
(br 138
(k 1 0 0x0)
(br 98
(k 1 0 0x0)
(br 185
(k 6 17 0x12512a4b95325e4ec5699530a2340a1574cd0a32343a84b92a1666a89b84a1725e85e8ad29c02d854d49887b18251c2cd55)
(k 8 31 0x2f4aea6a254a196d0fa0892f456a9a1254dc6d0750f44d4cb1252742b446aaa12b2f4b49832aa1b4ae8cb5ac24a3169a8c105d5ad37092a561c891196344b087d0d526a524b38a7196344b1a9a15a5b87111a1aa4e9132a6b781126a9914dc65a6651c4953d25e1ec6d92e654c294f13527e53427c534d527a0ea0e26a8a15542e827cbb0974acc1844a7a64c129314d426a4b95529a3542dc932623682dd256445754f050a6a2224a85508a194928d532d3709587f12a355372340de1fc509914dc5b91129e5984c9414ec5051b0f6668658568751fc494b785082a9352b47f0569351fc488ea14299a6e07516e66abe0894941744c92130a36c538b11fc25c8715e4e850cac8732ba568cb26628c408a70a224c5885893a348508fa0a6a6e65453841a562747f2341062dca126a4941287d674194194ad196b88358449766a87b25e26e13e5698214e0a4354772f51d)))))))))
(br 151
(br 105
(k 8 25 0x12112b05b4c5152324944b89123c438811352ac1ad1d049a2a5088a84923622c9f09530c2de55a863026084548f4144ec630ad142688629721a2588a98108730f25586d06d1829b88aaf6224918c091d182a48a78960d54740f43c8a123a414bd953494449194ec4c44c51546c2b66088915648c8a9535bc224d696f0d514266cbd88923d3508d9aa908a788a95e09eab622a218350a21da760764492111b0f2484ad09f68c24a4f55b31e484b197729a0acd18362366188a8a623660830a46b38368b110222a468a11561444a8790ad2244788aa621ac919160c0956569671aa4b8ae8c098a23490856921162264b49aa5144089512148c1584d0d523a4b49088124a254a29164d54310518646ca29351820d26293109525c449a25386a8b88de0da9a8952c217495869282464455051024841f5230af5340c6c084d2c453c75087344354ab27a18a8e8a11822e4cb)
(br 130
(br 98
(k 7 19 0x598f2a497126a1b45c8af0bb2f44689f1231761b45e8a712a2344f8af0e24984f8e62be1c4235714544d4328c21262ccd109330413c4383d8821d44c81ed351cc189490790e2308bd15e1151c4a092a123234d117655891877171454a88a896623260892a7e2264645e91d24a1f4398914ac1a53d13d232b08b796118454460b020a2305410913446f)
(br 140
(k 8 21 0x51c2bcb354c2cd370ee53cd0829d5b1663685994d3045349308d48c595132c2504234588898a725c438c30b11dc1ec9f0b124448c469422de578ab9821aa598599132f64ec5093a1822a6ad9230ee99859a36b382ccd53666841d9230a224ccb1234ac2f429d7b1964f45989525650412a6592b0872cc5e8ab0bd25c21d7d226498c3b8a2ec5bc5708f16624ca695b176a389594d57d5d0c112e0da488234732666942a9421ec5348f0c132c234870952ec254af1862cd3509d94e29aa78d088f4d4574cb1664ad15)
(k 8 23 0x5cd231711ec9e91512e29ec08508e22442842847f30453cb10971f44f4b909f1566896105797a1f43891d27e48c688b94ac1fc5d8ab1d453cd514f5445ec558534535496cc559732c250429d3d24c4dda111546c5cd470a74d49f8454a748c46d5108b0a79829a93b282594a483ba7e54424c971492e44d4a715114ebd83ba468991a0d22044c8c107f1f4588a792515e4ad5f15f18c8e93d1726582444f22a0f48e93d0c62e4b312529e544598c12462568e8c7a7a1549d)))
(br 140
(br 78
(k 6 19 0x24a156156929410c50f69e8359aa0f25989e2840695b4d52de584a89412665749e92515a44c9583525c1ec7d0899aa2049517d0792f4568810973552d)
(br 80
(k 4 14 0xa711a144608cb2ba8aa9a24c3e94124a594504ab)
(br 85
(k 7 25 0xa3976314a7077224bd0a70aa568908810841125e8c50dc2055d08117430c3491a15d4958109a8e6958870ad2cc578910bd4741c515196304588b88969312c25c458881122b18c50be98aae8c315e4ac4d51b12d55ca8a2618a1221dc65925474d1)
(k 8 26 0x6a88b1350ad254589211614b48d0d52ec288958f611a3784b8f21aa6186191224409729cd50fa22c3695d1224093d0899629285698214e8e8d10810de94e224919690ad3049884108f2bc8da6a1142341e4ad12a304550fa0bb25a30c399773164b8af3540b657a5608d29d1d0654f44849184a92e9284689292a5897a11e2bc1848d1762549691d1822444398a28612a3548d8d61aa478451a23144387b1224742548118211e5d92315e2c42993e24a474cb095097069254578553543d8c323a3149e96608d1aa4943591b0e64f42a97a14e27c9698a14e1589723a1dc6589e97621c598710c234448848a2a3044b4a38631765f4a095127a474928d52c493))))
(br 145
(k 8 24 0x5089a8b3334488c10ee0f644c458a18fe568588fa36c14f2ec6091d50c9f0b33541c49d04e8ee5e83e8971963355f17d0ad244458a124a6243c8d113a254a78b184b0f23885d8e65eca704c976474438a1966304538510ea3445889d15451427e6a94d19a3f8711a253c2446a85696f29c598d113e53d355446284ccad0912ec4087522a4940891cc4895a5948a92525a2043a8a10ca0ea438fe11229c2989313e2c43c8539025e84c99607f32c454509661945e99a2a221c53ccd274166668cb15a0f65e891254334a18bb2f619aaf92d07329c598b895916227513113544204d11c42ec2b4a70a74b4438cd1664cc19a4ac9932c2b51523a0872b4d10a7274c52ac50c1ecbd0ea2546291d2e42c69a89aade56c25d1329e21c2669a8e61aa4e889a5a2564fcbd94d10e53d430d560444c4d4a74544545398a3348d)
(br 168
(k 6 20 0x5e9212ba5b4b889aafa4ac35666a261665a4bb9491725b4a284ba26b7813cb33142653d0ad284494b12ae242a085fc98a6e2c43e96511e2cc66a3628219ab48b123657cbb96d2ca4687b1454fc3354d)
(br 141
(k 5 16 0x4c46a8630e21f48e93f0f65d88f1662743684d4b311e57c9993f33460915)
(br 189
(k 6 20 0x7f47415a5093f454628d511d18a354792265045e84491516627c5594923a12a6894118a29ca68d517a22660a6a2b6186305132340ad285352921c43f87918a51cbb94d16661caf93d24a2928e91e9692b)
(br 149
(k 6 23 0x28a0a3a6e59d131cf54ca794533a2f456a6a604abb0e474af95b0970470cb24a26e23a6ab489baee0ac4d49295f0b63f8af8c556c3d88e982b79212624549f943)
(br 150
(k 8 24 0x2553513523a584a099a22a48425c26a50996166558771fc2ac390d51ac4544b87d2661ac498c636d430d1162564379492b425c3353515a3545991e2f4304c505355d2423f9450a12429a89a9823153714301aa422c42421cc973548e86f27a4ec478fe28450c354634542b4551a2314a709726a244c88b314d06592e6a93f1b6a187d0d5274448c127a344628e205b07f2b4d88511861a453d410da12e5e85592a2442f4c14d433471141182628a09aa282525611a20c32844b8d3a82454be8632c2564a287d24a2746a9021a25895744c28a5347f26a314c48950d144c6a8bd097112a08488aa12eb089b8ab14e154ad8cb48425c2ad3512c4844baa612a2643451d2843547127a3c84d4ad0ad474af97727e584588358bd3143154129a1ec2b49fa422269d89d0aea26b289088f33429cd516113f1829aa2a4f48d)
(k 8 25 0x12156c599832769b8574629712e60c290a6e36cb08ad1724f5432ce242389531251594743155d31e36cbe807f5bd375dd5f342304a996927a594a6ac626ec98b291a097125121534a28fe24a389691254ec468db50caf96518ac3833458c2ecb31fca78c11721cc4f825cd529c25c2ac8927a11c4f8b929a1b4e18c12f448471013eb188725cbb18c1e48d0d51422425691e23a484a09310ea534609450cd5bccb11d315374d42640ea608971322f4989772ac524a11621122ccd52760ab15a18a3355b28a9a9810ad574a19492c2a082f4668d515e2e4a2a6a574b389d2862ccb0aca4951306aab60f218a6894d2be5a51d2a64c46d93b2ca44d57056d313365bcab31236c9d96711e524a695f4fc99915))))))))))
(br 155
(br 137
(k 8 24 0xbb04894f2ecab0c51f4368a791a274418a11234144145e8a3a36c089892e26a4153f0a38976a49199133a5d4505312c25b4bb94931e53ccd0a3a56564908cd1aa4c55d18155c9684b427e62a6a56490949574304bd07f30c2cc8f13f4445889aaaa2baa29690829666a89a8d5334354254cd232449810932c629e3f9811355a4731452325549aa46162234bb9752d248ca494525d790ab232171354a39511a22253512e27e618a1099312968b9096a7e8886a93a1214d4bd02f49195a9a98204b4b55900e6969472a255a6a2ecc9896a2219d4d46a88895a5546699b48c2463048d4645c8a397a628919192c45acac8c12e254491aee2566349f9550b15144e8c4aba172be9490c54b4234599a10fa2844e8b91bc4b4c30b13543056d4156f)
(br 141
(k 8 36 0xab2ec4198a4d53f12629cdb9a509e0fe15a2ec5c89518a1f45e97d0da5b4b094928251c8c95124a5a4b8b0227e0be4749f9732edbb07e0bb3769d89e246c5abe0919771846199957c4fc908bd224a293d15f1b4355352c621cb898f56c4fc0e29f8d12ec8c88d2b6a783150530418a2f44148e94131e21c5e8bb29e9189e9122469286a8c54fcb8b024d4a893e027d05156c0a7e24c908bd2e23549a8d62b6314468a7162144498d309e5a45e8ad2324780772b4ab2ed3105517a27e8284f89322251d3d2ea4952b0950932ec355192cc4e8a484949a89517c4f87d1aa22238a7e24a988504a498a355910da2242b45993511a5cc5c8bd051ab6378930c527c5d9472c263ca7a4618653c4f87123ccd)
(br 145
(br 183
(br 101
(k 5 16 0x55418ad68a128634d252fa63c34d4514d6648c97115f4146883ea4229e12d35)
(br 159
(k 6 20 0xb717ad58cd18a958bb5dc7f31e1bc3e85d90e04396658dab39653c4692b22214cab2ce2e45ad330870bc1f89f)
(br 65
(k 8 29 0x4d4235210bcd98950460d29d9712d2046b829a85b2c268cb89251216649582b1cc4b8958ad33434495a2218a5c9510d12424ac7113b2dc0bc470b924c9f11912c0ad47003d2b1cc2242b4bb9211cd550ab3341d85b8b62569d87d12215a2aa8e9351aa27690839ab62685b87326a0b60b98b306b58259c119a5a47915126a2be334b0a420b64f82d96e26ab489122c25462cbb8ad55457c473822c4828795c45049094524a888fe1211cc8705e81798a334b09050e25445b8e602f1cc2f89d19a2dca195122d67095aaa584af94d0731fc4994712109f4953b13b039a329a90502b0f4aaaae03993e15ab610523a29c48a760dcaf9412c21fca395b242354aab6608b17cab08b1812ea5ac829571cd83068921102254828c209a4d4bd0d5704a689d0fa2e4889715142ac0bc7321ca889d81cc2f22caa8289562443e84b1aa2e44995b0be2385584894e1845987d06e21c4984b13c6f0e6ace21d33)
(k 7 28 0x57cb3806a5e8930611cca716e57cb489113e28418a539a2242cc86290e2e5350bd2542f52504b2744840d29a94e27cb487d11211ab39aa2ce2cc4f8539762ac5157708b3544709dace2cd0507f1566681fcad2c241462ad60a713e9a87d13a4441852119a2e41fd6b14c4d45a51d1352f44d55b3365ac2d88b1352ecb09050a72e45a4cd5c417a3545688d19a9a9a32225a54f1ab2d2244378499162e52b))))
(k 8 31 0x4ac9f8694ab30214ccd94324a16c4987d10e2845b8d316220c5692b1fc32c9f0bb8fe35420cab34a71cd996b31661c1fd6309f24cc7855c613265381fc8292e354629962be4fc9113f21d790cfabe9d8af89713c25d4710528ea78bb84b90e2ae9d85f2c653d5b02ad5f1846594f18a9981dd3520a52417a354a74644d49715f59ca18af91d32c17d9f0bd15f3545ca422ee53d330ab0972b45e89914618a4387d2664145c89f4fc2e4a12ec21c2f26a9762e46285da9e59856d2529a15b15acf83b08e5ccb18bb31e4fd35056b3e63c5d9712c68e8530be10624a438b74cc5249f911266a78aa9612925aca095907e6bcc98b73064fcbb92529e9584d5511422048e96316e599473340ee5594d24a6044f8b10c58ee22453c9f2f451c8d03b2b4a184f8a629e6047f24223a9588312e33473))
(br 149
(br 96
(k 8 26 0x5bd972be1ba6a1a28288115d6043ea32584a494509a2c4b89592d65549e86285a4ab5bc2253d2321b4588810ab28426a5684714624ca78568d62c4408a796e1542f9752341fc971722b611a284358b95bca2a0a30c3e82ad6f0fe28c4f87516e5148297a1051775649aade5a46594f186af8468bd2be2b2bb9b329e56c5091930230c82b0611a1bc628ad4cc09e82855aaa24ca287f306284ad8973664cc8c93a8e85ad5d2b26cccf88292e0bec08ad0fa2c44a8bd28a30d3f)
(br 89
(k 6 18 0x32666882a32604518830a38b723a3349eb260be4595b5bc244a108f67c23c3f0b72b64b83f8a78be9f82787f55c1d4589720c54748c8890ea222568d51420be4b8de116464c3)
(br 75
(k 8 20 0x106a3812d4723d190d62ee889591260934649f1115442de8291d4fc2ee47899986284568ab11227c2f4558ad2ae0bc4f8be20a3345dcad05f224c185b20c5dd471265b88e8564bb89d366444498b720cc5b222244689f1862ac7f01586919a234478ab0b622c61ade61cd9a6a18b23223a5b85b9552b2bb8558a117282ade2d2d987703a96e99892aa217a3795b1cc2c4ad8ab0752dc4994717726a3f85193e0fe51c73172146619a616e334bf8d527e34ccb)
(k 7 25 0x1428e8cb18a67c9e8c308d1564845c92528a1b4414bd1aa156628af94230892b669f84f0ab69418a8e9110ce30c4788ea5a398569a64641cc2847f2be27c6a8c34d416e27cc517a23c9308d1aa6949a893326284cd18327e54c9d9192baa884d5112e2564a09751aa4f46694551c2b21ccb59125449a89f8ad3325c4409050a14d45e8730bd23c588b95bc26a4699a1126586692651c0d68e8951024144c92513a23c6a8bd1622e466a9e5755b))))
(k 8 23 0x4646288c93115b484224508de1b448456ca720a6ccbb9ab09e66c5586b08b20ca992e32d5f08e8ea2b42a8928ca3144a8a09aa34c25c699515640de4b91a12ea384684aaa68282324ba3a484a2ae22b6414469693449885b88d20a34d1123c4948e82b45e88d28a4148f2dcde9431565bd4d0c316e2ce4844a94518a534988cb25a4655f3044942854d0464bb2ac4e8d511a334890cd17c828c12a224ac08d32dea784b54536a4f4828892423544f4644d11112252509292e65865a9e286508a7905234334888b58a120a5b8284bb18c618aa91a15638e2acd5aee76c17cc3366418d9ab618a20c470c318a3794f0a112e65a3a9f949)))))
(br 159
(br 130
(k 8 30 0x2dd1512e20cbd8ab2be48c15d57c3594f1560c216e265152d65ec3b9b51c44b52312d5848d94113b4748d0b7154254d50612f448c2b05e08d27c0ae4f8e22465e82d96e26429e3895629e156388bd1acc50af16208d22a53c3b8ab0d60fa4a84797add8578f62d8c31fc0f62d9ab2fe56ca78c112a3149d04c98a156488af186598bb84e96e0be30c558e20bc5992e958998b75b446d352a213d314bb09a8ba4b43a92317224a5e87d0ee5045884d5152a622a9691a22a5ccb708d18ac083b92e12a0ca629762de1425bac226a3143f9892765ec3a8b30da1f4308b116e6885d859a2a8d83152d2466a84698d28251496a56176a88628b312e5148d97b27513)
(br 174
(k 7 29 0x5e89511621cac89916e2b42acc50cd32c4d55b2c226a8a8b29862c450cd51535dc32e9aada352ab84d55b312585410bd18a6d8629354ed2d28a51c5e41492349519aaf82ca88a5a44c508b13124e8929132f457cd536a584598b712d314a2a5609d28644d112822229a9712faaa83144b95f2aa968b717912e285150c52cc928d528a8e951)
(br 145
(br 137
(k 8 26 0xb316e21c5c8b10d52741fcbd0972b41dd7b28e26aa88b7a8a07f2b4be8cd12d4d51500b8971fc178c606908e5581729e59c3e8b91462f4c50c2949334b085589d554bc9470cd4945546116f5146d9810b32ec4d5150cd0692acd51bc057455590e22544e8812844d42e4cd0c266c184ab07f4ac4b88a87e46853cbb2ae584a29432f63442e8b31622de454ad0c52dc242468c52823085bc611e42346d09511a3e8555156042ad2512d2842568a92e15aa886288d26a2045696f165354a3915256668668668c54b49d0610612b41f49518a444519472f45f)
(br 93
(k 4 12 0x32c0cd1fccb2846d8a896215a6a8b70ee2f4628ab)
(br 167
(k 5 17 0x16e06698a10ea19962b4a48b58ae0d23b91b26636c519562f422c8d12554432d35)
(br 157
(k 5 17 0xfe8a9411aa264519bb2426042dccd28e2f44ea560c212a4c8cd1aa2c45bd352cca8933)
(k 8 28 0xb30cd0d588b09d2cccd1fc5689512218a244570fa2ee5c8a312b59c5f17712cc988d0ad2ce0d50ca8a89d199242534a899a22a568c1a8a5f48d8958cd69c1fc6592e16e6888a94358432d6705764c5f1511bc830d397750cb39353260dc2f010ccb1662f87d017c8317a254a494d24aa18cb1722dc25b021150ae0bc4547f17c1b85dc7f184184b718a959350d55442ee95b263b80432d6a1b0632e59a2a234d195113a0fe32ccd32643859445466aaa5e45e9411aa19aa89492c23152b23636d471254cc0be1069594d31e4949a9872365ed9716664c65b8e0830cc0438be17b8e16c5c81708e4acc1a860be2cc231430dc17c4b017916658959b659c49547266b7832e9587b35e4942d8a30fe4f97b0960fc3b91b6cc36ca48ad2c21ec3b97b18a235630cb08d858996355970fa20c258fe59c2b84706e51c3b8bd11a4ad73)))))
(br 192
(k 5 17 0x658ad1aa58cb68b3474a39732765f4b2931226544a794d)
(br 141
(k 4 8 0x11d0c2a6a5152129257c6292b)
(br 149
(k 8 26 0xc533430a8a88a9593341213351d33a56cc4aaa2548982ccaf8b73342551515a2deaa83a89532c89a2202ac9d12a66a226243ea4a19a564595472f415eaf8b713e554ac891312304508b11c42bc8a93d31212a3444c95b0da4687d122524608790de44c6d8bd2b26282555f18aa0825d113762cc2548a8af9a25dcab056a2ac49491b622aac8af90219a908bd22656c50ac22664954508d3552d0c51aa4c4da8812925c4889592aa32c5998524a2228aa7616f48461121226584b28d5222c9951)
(br 142
(k 5 24 0x1430892ac588c132256caf8aaa4225c2845b996514a09594b41f86f1a2184c98bb2d24f4b3925)
(br 201
(k 5 18 0x234668a113e2bc478251829a95f222524629672de53c9d94d)
(br 150
(br 157
(k 4 14 0x3342b25553513a314a294117a5846a91144c9295f)
(k 8 34 0x2a62260cb53c9887b2c21dcb997b2a656cab2aa5b4cd03445f2225ed1322a1ec6589f12222660a6a1aabb855a7a5246d822a55a86b58608689312da56cab9452925843b8811aa2246589113a558ad5f41fcb107b2f415a6848a89f4d4bb96b2fa624b094927a36c4e8b728432c2d6469354546a92128aa68b28b72922bc2596d10e30c408992b62c4b797b1154d4b315b226ac80ae116344c51022845e826a888be4c8db2ac585151621f465877166525132ec2346bcc3a2a4785795b2da354b19211462c4619452aa196a69532b22ec47abe062a22b28db2d65f4a29492da57c5994d13e56c5e8d511e1fd25055a26226ad9cd12a1651351fc46a262c44d495113495a11355645649e8893224c4b097d2228a8898da5244d4db10627cb586693332c30d5f1155346a92e0bfa9e514a98d530a484ce9573125ecb0a2620c56866ab62744d4409210f64694d0cd2cca496f2bea0947))
(k 5 18 0x185334ab96b2de444629310da9a961121514b388f29253c9d94d))))))))))
(br 137
(k 8 26 0x5895d22a2b45954f2768c84bafe52448d5116e5b424a5e9612da574a49515f44c84acd5314115464bfa567044c9972925b4a89435c42ceb7971564888a792b5042c6929210ee5fccd1554c44646694224218a2ba5bcbd1452de6a85747f58d1914229e6691b4d40d520cb78518f212c3156311546c314bb1420f2928b316f25d1923c5742c4628d51690b116caba6211a55498957162609412a22744ad5d4642ba9aa420d5455250d52cc454a119a578102aa8912ee28a588d12e2315192a63543e8bb2fa4445e8b7a4a5642cd492c654454c4989933a2ec3497d08d454ad8b317a9a860919236b684e8bb50505)
(br 149
(br 89
(k 7 18 0x4649d17b0d789eb7a5a22a2f8828fe20ac09410c5055a9e2bc5c97f1322dc50535414414d55744b4555192b42bc619421aa3084a8a10ea2bccd08302d84ea322dd874148d8ad1124f46691e11e0ac4645b14630c9705bc6f1a4488a314f33523)
(br 59
(k 7 27 0x14f1590b6ae89ea364cdbb0c396217b2ac4087516274450857839aaa4cc1d469254710b13542849118630e3e8509a609aaba5a1aa8ca2a5e4266af85b25c25c8a95a097574918732ee5e8304918af5e48a8b4a7a6ecb994112ec986a9932be48c9ea421230e2828c1262454a08ad60411e4b8b915e3149d08926a3540e2b5a2a1b43d8970fe604268578b723c5c95524a46ccd)
(br 71
(k 8 28 0x1752d6584c998914613d4147112e8a838a6a2b45e83d93a30cbc8892a208d454c88792c215e829311862dc5e898b2614637973061d1516e244618a11464145eb761cc8307325cc08588d520a3884ba662f64e84b8568c54542aa389792c44eade2b64b525464071415150b125c4c5330b75ec618a317a2b44489693a2bebc82f44e96ec8846972494a8a2215a093235bb27a27466a362ba604b79931429088894f2665bc8d9315041aa2dc4089112a579411862e4508ad12e4c4ae92134c2de8c93332e4546297b11234c2251b2e653d77)
(k 8 29 0xb70561c449818246ade50417d550866048291b2ba3f8588cd5a41b8bfa76276cb95b0d530c6bc3fa2a16e25c5b05095116e62c5f27a4946a8bd99a0929886a9112aa48c9aaae3144955b02b0dcc3892a6602f8c3246cc8db55cd393365c5fcaea761c48d85e5051723358105f2ba3784ec61b768aabe04b8c3156bf8fe504aa9193264cc9193b6cc6043545e93d13a64cad95d1263793122a3344bace23217a414a48cd2fe67c219af1b64545f30e65c8daee20a4d46a94927a56c9691124a1ec2e45b8ad093315150c52ac454b799124a514ba93d15a584a895f2e2564aa8c32244158113148417a8899a19aa0862888a624e866822a5b91a2ad05282274a12bc284568388b91422545695e484d3))))
(br 141
(k 6 16 0x13d29c37699a0a11443a2a2f429d5b0bb48434d350bb0ad454b313d22a6085d98115e4ccab0598ab2ed4114907d2f6484aa9af2b65157d31a2f4cf89d31e918cd)
(br 173
(k 4 13 0x96a9e5dcc491928236ccf95728a5ecb8967)
(br 181
(k 2 2 0x4b55f)
(br 109
(k 4 12 0x16f12e5143993508f454559732ba4f490883)
(k 8 37 0x13b091a66c5891834d8f06893515653a9a5e4c697d2be27466899a5ac59410ddace4d51909d97117d5244e91919ac5ba65754f098876c19571230ab62d630ab54c9e82f98b1a66ed4314922a494b1897112464ab96f1fc61c9687b2420fcab829a9192d16757ca72422bea195312e998a48fe0fe698af27a495a306a94e41417a4b46989d28a5345b88d2aa624a19352a61ec4887d17257ca08cd2baa793d23267cab8af2cec58ee0a99351824149187d2fa274a68b927a504b395d62c8ca9e298c396f5cc15ea187f2de1bdab0505ab182909bb276454a48d12ce0e65dc6182b3862bcc19ab1231ecab94e2decf8a30ab61c2b48f32625cae9532e634c259061192eca496629a262504b78b389d29a5b51929c48ca6a4a3344c52d06dd871ed530560d34cd430a765c2580e6a786f33e58c488a7a32274a710e30c668af2be5589a9a2266888b3ae62ce5993d2babd83f84ca9e57c5b)))))))))))
(br 147
(br 109
(k 1 0 0x0)
(br 91
(br 104
(br 155
(br 43
(k 7 29 0x12e9f87f2d627ca996908662c6984f32618c4983989715a5442f9061794149aa260ac1a44888d0e62d84fa9a11e9d8958da106918918ee1766084f8bb18a5385e8cd18a2c49194f1420ec619662a62d295a6609e59c4f8b132c2ed31)
(k 8 26 0x12609729e174479029584b86923a5343398308f27c3195327653c20452d4f2cc9193116c4ad3309fa964ec4891d0c8906b798f09e4c4448b312b4cca795312c1fc9593330c20c999461023347712514a69849a260598fe4799b26248ca78a329c25c19a9991e2c49f8791261fc5a9961052f46291916234c508b526248c6084794e44cbb0474a6a9668cb594326225d8f11d18a2f43c8ad26253c3b93e08c2ec5302586d29c5d91e13e1bd832ce0474a517a1e45693e2c4a794e1fd6f09f0ac2f2a59932de24c4b9232762d89d8528c516a25c9f11e23ab585d8664c4bb84511a2c41dca58fe2f83f85394b2ba484bb9830da2244b967262bf92311e6bc2f90618a545531691061065286f1bf3045258307f544a79934ac25c5d8c509e294534b695352c609312460ad330b49314d5130ae92d23a4787f32c73))
(k 8 29 0xb325a4786989b16f27a40827a4687f31230c8895129ab087320cb996d23213f25a5ccb1ade545910e28285994f29c11a4fa8620a464bb2262862aa698a131a4fc3152d54c27e8e9960cb25626c9f8bb1661e44b84d9865dc22ade2aa34857167256554a89470ae133664a3aa68c882a5a0bb5bc3c98a2c5250bd04893b17a4ac628958fe54c4d94923ab792d0bd2ec4b8b312d2b48f26244d350a694727e4d55308f414a78829354b54b24624a48ccd0b08b127e05f4149a94d0e24685894e4941994b1192e2a98958a727c8f28644cb5))
(br 105
(k 6 24 0x53875262614b59254d496919112584a7849a560b65a85a8ae14e1588102d91e828204a52ec2b47708f32c16a9ab064f8b9)
(br 94
(br 130
(k 7 19 0x4491e294398c113a26c304a71662fa4dd4f089282898408a711e1cc8d0539824ecd4973312614b493f16626c57a6a26e4fc4f93d2e42cc52c9f10226d250b328e8c84489b1722cc4516b29626c9992d27a6051d099a82204c38930c21dc8c810623ca5aee4b8a0ad2448a308f2e44649b0b92cc5849b94a13a4dc4d9131412e45bd5d28e5842cd195c412e2bc732ba28c5fc9b3052b)
(k 8 22 0x29a06b0ae4b83c8d29b89a99a2329e8b4840a328e8c512b27aa08b797d23a4d84d4732345c54f2f626e54c1fcc529a1a42a61a9820e6228a9b2a11ec285527a2744ac3fa4a4c48ca5a27a10692981222564ae9352e25046293f2a24cca4a762322949688126a26cbb05690625c599432264fca48bb1366146692d14f2048ca460c23044099530a5346689d246b084f52b04ad414f4a89350a514e2e890a4a44d370544891355054b54c54c9b121464225231534b414e2093a27a61496ac226a1f44ac25a4d93a4495315e608a0913095a6a9b9232c24b415c478fe08226c9d07f29d112d44d40dc5284e314928af29e4f4b9))
(br 89
(k 6 18 0xb08a12a62e40fe6289b16221c50824c9d2e42e4a50b94d414e5285f0fe3048141414282a5a0829725295325a1fd1507f20c30c8f0b925c464ad04d80310a4ad2c232c408894dc750a24b94f18a294cd)
(br 71
(k 5 20 0x35a564f4af895ae28a89594a484448448cd4fc9f0936cc3487f19644c1764fa324c457897)
(br 176
(k 7 30 0x918958a092e26c50d231424643049f8cb1722944d97d2da04487d27e959023145c8c48b258c75d431364ed3d12d6145049f8a5574918b7a9a2768c8a5aa28283696a256b8826c2e52b2e2464814540b913a5dc9fa5660ca8a0a464918b514a3342194d59c4b44b5375244b4a8aa626e5d8a6a4229c9f)
(k 8 36 0xfe5287d2de30488a6e50444c9b99a2bc22415c3b85684b97230c1d84f0ce1fc2b4731ac2e4810ad172298398568fe9d820c3f8d65bc894dc4158506b53c4e84b55327e0b498a20c909111622643c9250fa3995127e15c2988909725a6686690230c304419421422b4a502b1462f8418b62453701e44692e2e88293a28cbd8910c131425c9315a334b90830f224c304a11123342252d06b4fca895308d15c77262958b7857a0a0d61d46691d1221f43b88929e48c338432944dcc52a66582944083987f1ac918790912e4bd9311969a94e090a7a4c4919a920a9b94125a3145a9760c560c498a715a2f2918cd2de2ec968b526c11d4ad052e25649a96d12b4f43f8bb24a32c539312923345692d16a8a93e0b49a14dca993e4ec5696d25a544999472464c49e9152fa53519)))))))
(br 83
(br 89
(br 90
(k 7 22 0x8f0a5225210413544282948f1444a84792e24232c34926126888a59214dc15ea088994729ea89192e25844a89d0be8d8a10e225a1fc8a88da6a6088298a0f62363f93e1aa15cbb12d14a14a368952364f48703694a07f46c5d8d228c4b9a20a53443d9552820c4208d522a4b4508c112a1c54904294a24cb9)
(br 80
(k 6 24 0x18c38af21fc2a9024d51d0bb254a894711d2924645891b454c98990a54f44144a87f1b4968571820472944b85525e5442f87f22a584cb13727a46457a4226a474489a223a2089d)
(br 164
(k 5 17 0xd51761544887922a2543d93b236344bd8c513e53c9e8a5)
(br 130
(k 8 33 0x25e04127a22449855146214529775ec812f4628c11a215cde85f15353c204a78891824e828c52af652c579720fe9b84e8960fe3582e57b26e52c888572ec4443454f14a574258bb23c27449b2217630c368c128615c5c8c52b2274408931a24f89689a97a9184084093227a1b4a524a5442ec8f0ae14746c9a98b08652c9186b53c17aa09132e42f51104b15e618339112543883888f314254c106094d2ed3702387612c4f03497668852852a363f8918550e21fc4c85e9822e49d09911e2144389528c6f08128244c9692522a1c43f9aa12f2248996f0e217c3f86b15e48c9708e9352649e8550be24c438c52461fc608b114a344cb)
(k 7 22 0x47424cd50af10225c2ba9295727a564a5a3a53c8d8b906a354bd0aa13b5bcd797f146554608d117246c8311d179276544a7aaa91832cd51a29684649190a51c4f55515e4b4a7a822463545d88314a2bca794713e9a84b8a3a5a27c3787b27653c2f69697a48c8d89925417a5051915d4f44652d172564888991aa4d4c50d518a48d15)))))
(br 104
(k 8 27 0x4f84f8de1c50500de8297a5d92d09751c25d6f2361c42e90212e3c8870da20c4685e86088329a13c5187f23626e63c4797a1694949eabe0ee2bea992e17a3ca0a2364685e9021371bc4791b46420a47a5e1794dca18cb28e5252d04d94a14a30448a0a1e42948d26a4b51d30c49832d0512e17ca789f2c426e8287925a6288c95a2362c46089311a27c2948f2d40955348994f414ca8c530a1b4aa8ad2ee474c58a79265845288d25a2c5230a793e1231822249691d27c18a3998626eb084f91a076249051624bd3b0314294c127cb68c34dc368711622243794f199414a991913549498a361121c49bae626ea188d8d632c10c54c8e85d0e24d48da0a2344292d12630c810a50a696a0d8692224b48e8c518623a32c6287611aa793112e1ac4091e15f54cb093d0c13145a93115a23cbb34c2d49d)
(br 141
(k 6 28 0x54c4143044dc14d3d0828c522a52c378892829e9824749f34c34c6715f28c5c87f09b8871023548eace5d85d97a23a928928bd5cc5b49e8bd24a9884693d2624bd630bd44d351311c42f45d8b52bca789d)
(br 78
(k 3 4 0x1192bc4f8b5)
(br 94
(k 8 26 0x6326e5d9231371370fe5f4a39131513542389baa65d92e1124796f09e1232a65d87612e5784489093715a4c49e9192ec7916726e4685790622648c504b38d527a8caf617611c570bb20a304529231064f8478449aa5a84b4929024f482937022497204525232f65d8571062d44fa862a616a47923102a7826e465bb59cbd81da7615324223c4dca693d28e27cc3464790961aca789b12112a27c2096a25a9888ca465243043b93144c0ec8312e398b9)
(k 8 27 0x22415a4f83b97614a65a6e11ec289bae626c49448c9f1322345798553c23a23c928b52944ca9215a4dc61a2624a13e23d052040699764ec4194b30a26c4b88518a2b4abaa62d4469715251509f246a0861865a9a9984dd411222e299877226454d516f51c30c534bb15a4ec65aa2046aa2628bb29a4943797b15e3043c94712e20c619414c416a196699832a21fca68bb4dcbd9152629e8284bb0bb414b914704b9961aa9194a21c4dc991231bc48cb912622448c354a3967204d311d1aa4286990623248ca113512534ca09231322e4b6891a3a4f8a686a9a64689a8d52c22bc6596a0613544f95a0e66085288ea6e50c57947262584a08ad4f521))))))
(br 89
(br 130
(br 149
(k 7 19 0x46c2e493142254a38972ee30440847a5a54c244a50a19472e2889352361a48c91d27a276a084f9825e83f9962364c83f9862c2504d5049925264388b091229432c6282b24a4e8a096a1025089118630417ac397227632c7f0628f6bd8a393d46c2f4608b907b24c6589f186418928bd1863545c8a390632c8d87f5cd6f)
(k 8 24 0x4e889a8e2a69da2213e3889118615154c96ade2841512f4c289312a4b49da4a6a8ae92d58435450d532c253d411672a25f5711820c5275551431aa5f515040a862754d14128e24abc8a1122454b91532de5051d1511775853d13b25e8d84b829aa897d1bc48a4a19759cb78b5a365cd3d28227a8a8628899762d46194a1731829e94f0e45bc9e896296099205611425c4608b950c50c8d92d4442745e91122a5ecb592d27a574a6a8e2e69da7e0250a0a7ab7b565ec978810bd54c2f4619821824f889aba11e294cb29a2a69694f0bd2e5350529223544a86f0e2284609791412046189322a4f519))
(k 8 28 0x4e84e8d502d8258cd52c4392e224bd93b1762444715a24c60a5a11e354bd0720bd204b09152aa264498d511e4d84aa361fc628a50bd14b0fe3345107f48465812a22296a68b7889a364f52522a10e2652d0a5187264889211415848a94d25a2b44b89518c2544c93613d25a05422986334a68e250c4b44f5412e255452810a421c49d04e8d26285295309095155535135242534249132c2a38c392660c13412547196534a8a8212144c5452529e4b54b12e454d50a528428cc12d42d42d49d0c21443288912124a5e8bb18a304488a695a1828e8a39061814955d18628423ab785a9aa284a518f4c43552d12b12b494978ad5441e459d4d25a5756104094a17a969215e40813555546c4853d1534551903286d11c21c711364948883918a454ae8831224f44e91d17a204b9))
(br 167
(k 6 20 0x17112b4c4d328216159d0509f16a2f83f8b111a1dca110209f32d4d062a56448658f613e668698d52ec314669471261fc8d8bb11a2d4a50b51968c82c4529968985d8813042ed3f13114a4e8bd)
(br 94
(k 7 22 0xd51765256104785b4b4b693554ca091b2961141a311123d2b1aa619412a24f44091b0b65b5050be27e1029681ec3b95108e25c4686314620c95a7e828c7a3669430cc11bb4c51308f1aa114bd87323627c989361432d5211195344e8b9)
(k 8 33 0xd50d35dc4ac32d351590914d4a08890fa21cb689aa622b4a6832cd5256909a60c32d4cd2542944ac5a96d2ba2b48a92a8c86594123a2946a8bb0ee4d53f1151262864ec8c94712618a52aba2d45c91b2820e2448c110e5b42954d1aa2569f89d1768280574545899663d2b2f21bc4388d0be5349884318a106a38c13062c223c3b8972961fc2043f88f16111eb78961026585bc40a564c4710713544394d0b6464c31262745da5a01a68d88120c6680b18272caf97712e1bd6f04960c2d86711515c57c770b39a6cb88d9262369f8618d29366a98f0be95841a421ec5c86997627425612a969aa10ca889d12d5e4276b7a321329087f1612849e82ce2ba561dc4d8c52324f43e8a529610c3f94d2a24545da0a13a13a2b9726593e08da2a26c4185f1122c23982b8d23044b8969621bc454872f21964098328e2b451c8d91a25a5d8930cb176528b913a3549093112b464a092a54513)))))))
(br 151
(br 109
(k 6 20 0x12b196274c08a52be5bcad93f1362964b91313512a1dc9294f296454a2a5a2cc2f4c10bd29c25cbb14555cb38a1)
(br 89
(br 130
(k 7 18 0x12b27613227c5eade29453853a3a18a498430b989ebd850a4a1022f4194c1142294bb09b0bb51c4986f26a25c958c6149474898770bda8e9f94f2565dc7f14124a25c54c9eade2855109285eaa2a9915256684bb859d532765344394f186c98a0a6a5840a2a99413543ba32060ae6b793f2825dc464bb1351bca7945136544a3a3613515116946d4929c495530aeae650c6099322a6851927e22a4752b15d14abb89592551d4b)
(k 8 32 0x12231807a4089715a5e931082144355412ca1841aa4a81c9021bcbb0e211e4489293a1029e81e49532c0bd25c814742744aa362448aa3225a514c11720e2668035182409125e88f1222e42f49d15a3348a84b889474bd91b0fe1ec4f89326c32c92aa22864c85685e89b1262b43f89519a9088908927a2884d93227a5a51b06a93229c9e89f1c446cc10872e48a96a1864644e9412841fc4d45a82b1764749e93112215a8aa320bb464a108ca364c44789d23a514bf88ea7a5dca8b361024d4a888f0a2232908cd28a285870b50a752c5094527ea194a2622d43545aa6a1aaa09152b2474a292d2924fcc5))
(br 101
(k 8 30 0x302684c78a508c9aa244988a115632e13e5355715c478b94d4055a0a2b9514d4c797d2ee564928b114a56d6f14b20aa989aaf62329988c97626655d6709726aa484a8c14b44b44a9330fe9f84d5195044b49285734c0951763554d28212a368cd27a4b48991d09f1fd352ee4384cd190ca2244d89699a29250d8713f1dc4fcab19527e5155713f4ac1a632e8c88913a2649749434d3109f282b38c108b14a5aa4225a2740da4083d06a5449887d116274a294929e528911321ec608a99422242051d1191dc3c8c527a2a6829130a128a8a85296a2c4a7)
(br 167
(k 5 18 0x169262698b11021dc4f8bd0bd15621c6a91513a8c862a0a524a094b2ee26a899571354744551b)
(br 79
(k 5 21 0x5d92b0bb484d596f3862b6cd98720a176a18a527e11c4e84359c5e898aae30c43897)
(br 77
(k 6 38 0x204a396927a494a894114e4848d84508124246d1929a354988711325d8930f2244569151723346286d04c9a625a4b85da3217a4986f254414770b955c3d8b113a234508ab0b94ac1c4b5)
(k 8 30 0xbb14a14a12e5ea321aa8d87110e24a3d8931623048294e20a899151722746693f11a2d46280fe354928ab1a65344b45ea324a8b90870992f48f02685d08f1e45094e908448bd31429d1d113334bb0bb46caba6a18a36823438a2619a8d85eade4cc6994b2420950ee584d514a2e22a65e9212c21c4438c116224496a3214a3d8890bd4742548d1421192550511946c46d150bd44ca70ab06a94e408822260ee5d8ca0bd2825e51327652c90a7e0714c4488b52c22942298a6180bd29c9f88f2ec4692e01c94e8c8b91124fc388c519a2345aace1764395722c4845291529214e698cd172304238c527e2345a8a12b42ec8da7a26a2964b8812be5dc2acc52861fcb38628ad1724d49e91d34c4595708295d2c2bb89530e55cb38d513525c508431dc4984845e91e1dc6709097a4744596f15a8c94108294716a34cc31142d45b13a15d2b)))))))
(br 137
(k 8 23 0x28211a554a99692da50cac8b5ac6464538930b5a46a7a6a2feae98f2560cb11a9f9692ee5245892b2d69685994127e30cc792b41416d4fc5d8a71269a98f1625dc0c1564ae9932aa1bd7f1354fc58a5a2768c89591913b16d0c14ad892d69a85dd2d444544bb1052c54f2d22e698825d935154b0958fe23c256bba0a48d4706196928e9a96b2f227e8293b25627e96abe25a14a334554988afaf2156a088d102156e48831862e53519322c4d4cb2569f84ba0a6944fd810e651d830574b88b52926d4888a5166485a15e4c98a8a8a5a49898327e232c08cd28254d57)
(br 145
(k 8 26 0xa14fc2311d17c3790516a61ccd86eca74cc2f490aa218a6597620c2eca32ae15a2945a8b911a2748709995666827c9084f8870da2ec2794a2d4cb0c62b4458bd25c25c53cb58a699a58d3f2cc11d25d3f4ac3343148e96313a51a763462cd470971762d4d306b13534c9581dc9f28cb38b58bb4844b8c090633453d470459a29986f1cc1025d8cd172082996b192123a22c5688725c2ecb508e9211122945a8531352b4688bb4fcb89cb31655865ace08b4fcbd13f24262d3311a26641821cb392eab85349f1a253c5c88d0de2acc59572d625c7301cca515a2e446a6a2ac359a627e11632c6885f0ab2cd4f0e655c418a7b8e01ec593b4ad6f)
(br 105
(k 7 30 0x5281a2b4ade55ca89932661aca99470a54d43447511d44417c6736224c3e941047a3a4685bd1d09714a24c8f2b42b4d294b2ba96a5653422d490a548425c5295116a4f8448ee1a24084745c94f0ee224a392d1625052b3042b531)
(br 149
(br 157
(k 2 2 0xc98c1)
(br 159
(k 8 20 0x5c43265ad1d11d2666058929ebb94b25a60c25c5fc2cca589f625052aa2eeed9c115557c65ade2d42b2688b92e250432c9ea3a8885e42faee4b45dd552d6514a5a4a2822aa574e096b28256435a3a6685986690222c5a82e9726182cc5e96b2ee8e94524a28ca093d2be2e419a2e40f13a4598a33a554da8ad1a22d46d4cd10516f344b5a5a0beae84746690516abba4a162618558618cd2243698a11d5dcb58bd3122222a9252e2908828c314660c5a99d1553354105692d1863143e84b93a8ea8a2b861861a0a20a5a92d19764ca292518a574a594f6cc44551)
(br 89
(k 6 18 0x1352a24458b14a314d99712a615a1fc478bf92e17ca894714212e378b107f28c6584b93e54d4b14f304c38c3)
(br 96
(k 6 18 0x1812f44581356f27a504bb95f0fa17c559722be6885ea4207d464b501cd1927cc50628d629e8e86f2be344a389e1420519a239861092234628630764186d2be53c3b88128222c7f)
(k 8 40 0x22d332c23356f2fe5744f89e80d119a8891e258931020ac4f8cb0c22acb888d28a2e49ea96266b396b0ab54ca496128257460c2b24789f65d7f0b919a2a6889612ba358624aa95d52ca2a4215352cb0a324b84448b53c2329998a1564b4668c529212e6587104611c2986b0a7916398529122b23b852a8e29e4086d13e24c4f08293d25d5f06889eabe13c2f455a964b8298fe0d631820d332ce5657f0998d636868a321121fc810bd0acae81593e53c3b8be0fe25c68899906518ce85f2422f46714f15919725cb08ac8cb5bc51a662923389f222c98478a292e574a394161c2ac518314ab0910f22e4518812948b1a22c4474a29354644cc9e91a14a2d49f04796a618a10d11163352d08b11d06a2d42c52513a32c23ad98de116618e657c4449a91d2be6689108b2e463c23a4f9471774456f08f57c464aa9532ea4cd5714619ca51570d144427d1d0892045f25d69)))))
(br 164
(k 1 0 0x0)
(br 101
(k 6 18 0x55a7ea682952129e51498891162888992e211e828770b14644e86f0970fa4b4828bb0de15666969474a08c5)
(k 8 30 0x3442f427e6886b2eca18432ae2f80796ec5089117cbb2d624c359870ba1b4319672a62d8669020be3382ec6691e13c8b03e84594a0d65a8750c620c8f0da14a4092e27e03a92e12e828932f48c8c118a244588a114a5d84094611866d772c606b0230a63345a8cbb1e5d86d1064784f2da50cd983f0ce22d3f2ceb785d8831bc22c2acd114617c8c8a116a20c338970de1acb790e0cd16a458bb30c3765d94e16f344ab85b0be11e5d85dd6b4846088114e2ac7309884188e9a24b8c78d64b44985da222e22a6a6b3e25a344ab0d161c4656f23c60b1604f58f144316c78b88750f24149739668828ace2e45fcac8d612e2d4468931b4344bbb0e2b26188102989e2f8a6ade25a4752123ca1a961562d48292d24a23215322454ca52622794520a5e96f2ae52c2ee54cac8c114a554bb4fd4f)))))))))))))))
(br 131
(br 138
(br 109
(k 7 28 0x4ac0b9574a19a655c22d5317610a22cc711f51447cd52fa25aa59692aa8e96311d4f44b4a727214523a9f8b7166304b195f2964e49692b15a9d822cad14e9092f0ad95a3049713208b0ba51cca8c510e698d513b28c5989f069a864ec9794e11f34c6f17d564aa8a91121d44c89512298829c4d88d1168295308d2644fd5f12e51c569552b2354b592f44c4745395f2c64e4a5897256528a593f2225649c96113225517)
(br 139
(br 115
(k 1 0 0x0)
(br 105
(br 90
(k 5 21 0x17322257c9f8b715a4cc5886f22c256459464b44187f12a3544e4a71265ac5794b)
(br 117
(k 6 14 0xaf262a393304aca5534b904098a968509262564c4ad0a552c2949913311a5b81f4af11f2e5490b71722b4b11290b12e495)
(br 165
(k 7 25 0x16f1021cc5894912f25ca993f0fe528af27a4b4b88a698e53c5b8958452e235c3f8af4741725298a14a4c85c91d27a53ca48a6af2568628e21721cc6b92f2c225e4ca424441694f49792b25a8e890afa172b196d28e584d5)
(br 189
(k 8 30 0x538618ac97924259cb093f27a186272538d70a721c3788e91a1e4549215cc9994a444b91320be35cb7047d1d27a444a7819d5f35c3d97254c588770fe21c4c82945b8872225c93328e618ca04e49e94a459721e44c8652224288e8b62b2638a79630b193f29e5cae616c4c95a09722c619330fe096538a996e4ac4c87110e16d310ac96d5bc21d4f0864c4b189794e1fd290c361c51d6b0e60be98663818c5b95a5c85b102445690639864a4538b723a9682e54f26250cc38c30979290ea65cb7967142584b193f2e4638435cc8f85b2d64b49587f35404b29d732d62d6af92b18e16cc5)
(k 8 23 0xb28d71862925344ad392da484a396b23a23e5692f27a2d6a793f2e414a5c89592f5348893f23a4082bcad2622644c4c30f6584a78872c618e0b1254b922c888815a429e568d718664cc18870f658d2d08b4a414361c94916264438c328e1ec4b56f129242534a392d5ac30e2bc509392e51d11d54c2624752b10e53c5b09798635898b3e29a54d9b09097259cc49712ca2648889310e4b494ac64fd730c591628c29e4591f33651c9f92f0e6528b598e5a49689922247457afa18e1732620cc439932664bca722c968c30b62b4518af0f66284c55f30e5cc9684589747430c5d23e4bc29c6f12b1dc2e4ad0fe2c42a4c728e28e5785b0971ecd5)))))
(br 161
(k 2 2 0x5c94f)
(br 150
(k 8 25 0x4686695b5ec4387d0a920cc49111ae1ae57c888a314e58c4395a3ac2443ad5f2cc354b515e262b08930ad2c4948a48cd22247c9e92b2b628c4c8971862a4988948a11624f488931166638712c22525a88890219f474a58871025f4b08d720c5396e18e11a618a11d62bc398871261a42a4990c32d440929254354588a90de28c3f8b316e1612ca5b96a28e88815e63a9e2dd4b2b247416e8895b23a2c4a59631aa5e4438911465645985b92e5684788898e35c5b8b33422d4988d52926685b9d6b68b08b53042bcb58b59d61aa988cd0de12b30c9f14f24c30c9923a30428c758cd2da4c43c8c3a521228e88e98211a568992dc548335112d4444b3091564c5)
(k 7 30 0x5789798628c5b9d625659d5928e0618772dd335248f85a87595a57d210a953c2dd3d2724c48e89905aada948619aa0ee4c4a7061a66354978892042d49512f2724f46196616d2dca78d73341666a8b727229c48893132204a79312b24745889525238835c4ba964a45395715e3f8262949330af4bcaf94b23e15e959d616e9e91d2726285b87f2723349493d1ae19a5491d284524b08d74fc608c7)))))
(br 99
(br 130
(br 106
(k 7 27 0x238e2ac9792d25848c8509625784589a2da4c9450be56ca495f1a6162418588d34744b8a782c4af4cca90a11066189789312d29eb597d0d35641d87b29a27a8e8315912329d84f55d49c27650986538358b113b2844b8c31323221ad5b12d57cbd8d324e09122c3e89f2c2264c563c2642bca112e20c628b612e5d852c6f2be2144586916224c6291910625cb3)
(br 98
(k 7 21 0x27c3d8a31f45641ed4f4743186b0af2a41bca717616e29c8b2d615e998b30912640b72442c97128c5787b15244465051ae26051309791652c9389912b29649d3314e1132349493b32257c5c8b8a3a24eb0aba2ba9692609f2341bc931762cc548651714744c8b60910a31265791a29e4f86b06f14c2dd6b0932cc539821322bcd3)
(br 66
(k 8 20 0xb30b34bc8989ca322329485889f0aa5ac8c8e2186958564c349c5d47d06f1161f44689f29e116dda7e14629c549a61bb2845889122229c990b90b92348c86d4cc27c5886725e23427e49ca1162444c319e24ca78474a956c5b52912f29c2da9fa6616d2a57509d94f49c4f9392b616caf982186176ae93d4642c41aca934c304234b1132174604a108d1c4368588fa1422d86bad613b4755f1762cc8b63c56430d3d2722b28e96912b52419cb88510e25485093244579)
(br 74
(k 8 25 0xad8fa4ecaf9712225ec4fc899165746089708b4ac2bc9f1462442d65c9422ec24ca90b12222845d95f0af2a49902da562645354b1622964fca6a9e4a435857a761325d8c149c2bc89858a8a1829da32142256534888a91025793f07d2646989716d12e2448c9272c496a661262645c8579165985885d9521fcbd82bd4b49c2bd192be244608971a65382e8bb0a927e518a71723522a45c91a11a2a4b10b1222b68a6899a765789789da4ebe88891631e6085c92b1521eca285b2b26983046f46408e9689717b4fc2a8b10975ac6088b2ccc3)
(k 8 27 0x15e9e92d13327e49c49883276142898fa164288a693d2b65247105a5b430c8f32229a29c65441b1e5ac618d488f2dc1023e8e615e0e295926588a486182d96e44c7d0a25b4524610b20b438929064284142b08aa144b686111e2a4389321396844e489ae2184a686192b0f6184499a12b634c3f8a72ba22d4914d15f12d56ca16442c461ad2149284684a91cc4ca3a0b726653c3989598663c338932da61d71276624115290a96841d88b16229a408990f6488b8a221a42ba2291d304111574c8897ac25354f2be0f69394b31a1949e89ead229a9591305a58f5742c87b3322c4a594d27a8e85b92f2566b4c693329a9c8a695216123a2c55b524b90570979265087b0da5c40e2498833043f86b0c21265884f92e1025184996d0d2534a488f12e1f45d0b1444d7)))))
(br 136
(k 6 20 0xcf0b688b2542f84a86695e574c31262dc254b11a61862697924209f126578b11c48d0ad2442345b98a1ae19a4ac4f8bb30c3f95f1262643892e08d2545692129c19e14c9fa9657c6188b2e41c485)
(br 105
(k 8 26 0xb715b1211f4539270908fa9594f1821ed1d0a74bc2b5330ea29a5884fcad22cbe88111d24c28420c285532fa0cc2f94d14e578890af53c2b46b11615e2f6539626a85890a1334ac5752f0b64a85688d03d92a1c4908a753440846926314b911d1720f6a79192621acbd8a70cf22c93a5203f29c9984f25e2249593f11e3045c82549fab25789714625e4c840a3a14356c978b611a4ac608990b62bc478a11724652905b12a3046f0162a6a5625c449535649888d29e4749788f14e63d7b0538d6428548751ec04accf174aaa9a194be9191594bc2c52926216c952423044688911e1bc5191d102458b730c186af861a5e23c5787f097ab65ad4f0c316c2547b0a62524586f10a474d7)
(br 75
(k 7 21 0x7d0b7334a192711d44c6b96512a0a3305290b32c45386aaf2132489332322263347124204ad274b43351d30c539331165c4909812da2e4a2a9a094a4e9682a4c3474588b71192b44b52f066a3aad8b912b35c2868e8b714e2557512d19a898ac89fa5eaf88e8a710a255550ad22c6094225a19a3e89917215a89897a6616260a960c322d53)
(br 170
(k 6 23 0x2865349c99a57cb29b129e4ccae9a9126149334948936445b9421a41453105091ab084c434a522049098128a8c88eab225247499053495234a995f0a21943498128a4744195916e5884b48d29a334d7)
(br 140
(k 7 21 0x2661273549994b2bc8996528a4e463d3112615a9492d16e30410224c60a9e62894853a9a30c9114d15a2dca5945186ae813b4a48d2bc63cc314260412616c8d102284204c314b49c4a52d1f416254c30d4d1f498858a8abe84eca58210de134af15d49c5d859cb144cc0ae2186348619224a8d713113123521)
(k 8 30 0x2a4cd24e8e86aa9a52c50db125e59450d3912608b474ad93b126a78a6abe27eb0840a522869984094e3426b49927a0cac285994f2663a8524811f42bcb10da28629a939a92662445489393b2ca24c58a524bc9502eab21528e84d2c21f4369295745b8342aea3a5949d92f0da2a46a88b2be49cad0751266085691d25225414d56c9594b1164bc54902354b291d0a26689589396d226488ad0a2628990951aa0951f4359330fed092f0d523a458d0aca2643352912629c49caf8d72b42649496e508252508af334568cf16e24c628d50d529c4ca7619a2647105b49527e2446184f95a2dc509a54a4999792566088e84ed8f5ac378b712a1c53105ad6d24e4accaa925f49781f4c32269f93116e2448e94b2c48d)))))))
(br 144
(br 115
(k 1 0 0x0)
(br 105
(br 74
(k 8 24 0x815cc948b515212f27e4cd2949c49c990ba29a30c8f31224e8c8bd86f16a24c7d08d52c14a93abe0a1986b98652aa186af88731226c2e8a915e2d4499ae2521632047d152265710294c32beb194b1324ccaaa8e14a29a29c8f8af2962d42e8cf13219d6328ea98eb0a18188fa1e44383e94e28629c4d8a333c3389330e2bcce8291522d54d514988619822964ac9f8a31362bc988a10108a1294b915d1942e5330a335c5a85745d4a475aca1192bc5a8612a6176988c10ea24e468b90b52529985c9ae3acad)
(br 69
(k 8 26 0x4742d4d71d64c45d89b06d30c438a110226411a5a89a33c1b44bc6b945232a68730a74a430d550c33ac4c89e8ca594468a9a62474568a982e57327a4449895550c2d65da7e286a589fb8e15f2e44487315a25d2b11e17350c9f9110fe4a5b10652a44a53315f1726b8eb5eca50ad13223a3288f17626661887232234408619d61c45d0468a12ee97852b1626c29c63c5f1365d96b16a21c8892b16b4fc3b8eb09335cce8328fe2dc2948f14b4cc25c259330ae618b69334647d02eca51328e9290b9aba2ba678a74bc2e4b512f1cc13c8714b54c65c67a5611e172af92f30c8c9331d66a85285c8afa22a28a1136304568cf1324cc468468b530c8c8732623ad1f)
(br 178
(k 1 0 0x0)
(br 96
(k 3 6 0x5d89b14e654a3933)
(br 84
(k 7 21 0x25e1f44c8bb1724cd270b73ac54ccf1ae4c4132568a497662c5c8a12728e84c94e3062bc5a87b0ea1dc4d86d0ba1366b9310b94745094513229c2b8528e6618578eb2e235c9892f1864743e8a1102ce86185d1361bc5788317252c0ba8e88e2b469d330c31cc1429396a2628c82e91d514d5)
(k 8 24 0x44416d1d09a4bc52c5389b02a28c3c9a52225c86a86792b07d4bcc98b71324457b0b91aa39897ada1722951d0a195525c3ca7e6189f8b729669c3d84da3a59c25e4fd7d3548c8a124e5d853415eb88fa0f4c31ae21c3f97903d2dc890cf1762e49391105a64cb38b717b5b4cab220e61fc5794b2aa5842bcbb28e5e5391731730763ac4d4a429a574caafa464186b694b08f15f474b992b29621c8c9952d61fc474d71d6bd8af06b09e9862686f16e4743f88e528528a117224c1d8eb1ae398891b42e42e4a50992ec448ca0f249c508af2aa194a587313f474284eb0fe468294aaa4e3acce96d27a1f44697b27235c5c9194cc29c8e82a99e2e80268e8b693323a6443f8cf2aaa694a1864c8710c32e48897f0c217475))))))
(br 142
(k 1 0 0x0)
(br 140
(k 7 32 0xb083e84089b09a5295b2dea68a329651c5359d2ea554c68b306a8b3a8a528508a52beb197f2f29e85d8da2b458c33ada25eae84f457a4e6783d89b0af25c4bd5b0ca1fc5196f28e2b4a591a09530e5ac6a98645830cd514d49ceb14528e5bca58bb4e40bb30d2f5943551301a4d52964bca5112574548954c41866a8bb102998619ae07d0a727c5495b27251c8993311f22ca52dc514c1)
(br 74
(k 6 15 0xb52ec4a46b88d50c668b186f28e35c8994530c2d41c54d11a2bc2e8a549c2d4a909f14e30c4788d57c3a88108d284608cf)
(k 8 31 0x888d724e1e48989314e4bcb5034aba2d4b595314e29a5b8cd2e41272d44792f2661dc57a962a4569760b92ecd519e13e2a4a193127a29cc31820b92d43acaf9aa5085a8c32eaa381066a8b914225c50d9b0714bca9852a8e15e2e445926172b682d4a52a4608cf16ea58a19865982a65a8cd2625b54b0b54bc508cf08d30c990af16a12f27ea596b0ee2bc678c11363f829a5a9532ba29cb191319e2ec608a10c62e43b94752cb75942bcaf89b24e5f43552f1121744296d27a35c5b902186176a18b70c35cd290a98949325dc4387f146134b50f6574979110a5136334c310a0e25d89305a94a2ec518930aa508a705794a5fc518d710e444458b693229ca588517624c5b9792cc9e8cf18209922cad0c31dc46811e6685f15e29c6b96a1e42686191a1c4448c112e1a5294af88527a5944694219a5693e06b99a5a8a12a49881d5291433342b5132be4ac4a55d28e4fc9787715252cbca8a20555))))))
(br 149
(br 115
(k 1 0 0x0)
(br 130
(br 69
(k 8 23 0x2a4255452521c430d1d2be20423cb11aa1869d8619d613633cb313311a2a4408931362cc3f8d72961062549488d1ae1bccf11e5785293b18235cb081c55d36a5549e8811621d45481d0faa294b083234b706313633c6a8711262a419e8e9623ac3acb31021ae33c5d09993634c548eb5643f8a5840a8a3ac5a87311e35caf11d29a33c6996e12935c8d17b1aa9da9213b23c7598a12f1f41f424d455942de3e8e66449c8a296a4ec4f86193d2ae28c9f89f47c574ac8af33c16e9db5a1aeb48a69d613f564a588f15e594c896930e3045b8c0a8a9983193f2de4cc3b8b50aa23cd68a315e1c425c8888d1aa6982b9d62dc6293b13423419e4a9b7534758a906224d8d0b72cc0c134ca48360369f95715e11e3047307d0c42dd6913e244564c52f28e97215d314bd8971361b43e8b111a2d4574b716f30cb586baae3ad13)
(br 89
(k 5 16 0x5a8629d60ea5c96b2ea4b48e84f8eb14a18c6287b1361ac579861726b89e98215e678b70c118a5187f)
(k 8 25 0xd724e0ac93e5742e57949c9796f11e618eb2ea3469f8618d524e314af06733cb58d309f13f33616b1cd430d62dc3689f91e24e6a95b30c2dd4b0c33ac11a589a614667a9a13e2dc710a115e24e4b89b2521fc498eb0c318a0b760cb91273544687f2520f27593e0c32e44d84f98a2c46a8d719c2bccf11114d574ceaea2525245ca3a29a514b795f0fe24c5c8cf5ac162a69a619e3ac5b8c51c47d0a312e294588b70e234c6a93211a28a6196f2521c4628c11a63ad3302854d1624ecc30c33545a8c116e9683084a9d62143d8751222844b8c116e16e2942c86d0c634cb58931826b8771aa33c4c8b604989f2e4628eb07d2dcc8aba6b45343a9670ae25c3da6615e968851aa474588c12043ac534529862dc5a48d18a1a65a8488a16341b5551454e415b284399868e85a84a986588ae93229a13e5ca2218a2d45b8cf4b4a9)))
(br 105
(br 84
(k 7 26 0xea674629aa2d49c8b710a55426c554b71724e4ac8c516a52854ca51f49882985d1262dc3e8d716a9686196229a4a85a95a18622caaa3a1aa3ac8e88eaf24685746195b1262243e94a1849c8752c24cc5084c4c33549686aa8e2aa4c496a221422dcaf16a16a3885698a254474b11942b2618ac89b18a4585d1261d4449392aa2c4534950a12b45b91116ab485a8c310a4b4468d515a3144a87512e2bc99)
(br 86
(k 5 17 0x2e40d7444588b72e493a9a4c424c5b8b62840ba459793046a8af132314678b5)
(k 8 34 0x2e42e47d014d730cf12647d5f2fe1ac4d8fa146a581cb22554378ae81c95517c378931b40a45c94b2ba4787f18f2c4a50b90ca2044d8c103935cbf8610ae1fc498771621d8890c330e47cae93f0fa4e4399692964c4a28eb0ee1bc4d87f1822245190609720c5d05c46ba92508612c23045c94b2d234a988889d61fc4d052a7a1d65554d0fa47c9fa6614d294588ea2aa3541424a4c31360ee5c94b1462051d2662aaae8758b64284b8d73165c49c9292aa54c419610c34c4518b12d21fc758772342348e8e24b416229414c458b4ab228cb90b90ec1f47306123c555292a65154d2621022d8c10b11c4162a6a5a4a830c4792d11a514889311263ac8b0b61c43b8810de56c3f95d15e4c8a688b1aa4448e9790e2304248b49726284cca514d0faa29272d42965c8731325546445c91e1846953115f2c4bf877081224b492d0e224cb7)))
(k 8 33 0x4bca913e11257859936186938850fe2f22b6a68b53144ec9885a98a468550a394a3c8938c54f422c5a9ae0f214a4595a1722bc950c326454c294eb1262c4ac93d12a2b42948d23a15e668479ae15e29a1bc5691d126c396b0f24b875b3218a4455d0c35d440aaa28a18675a662522b4c10af13322cb7075a9a3343c82d4af444408b104696a4ccd50aa2ca6091d2b25d54b14d2965153f19e09a05ecc325c678af2be52c489aa56d1d1d635c3f8618d722c5189308f2dc3686691a0c32a5471621325686a94d2b23ac6b93116eae830d4d23a2c47d0334c32b22cd270b1132478eb2ca44c489311164a8758d54cc17733449c8f30cc48931621fcaf8d71612dc67a222de3ac5b98a304444334d70d224c5b8c128e5a87595b19e1fc6b8c116e254c58b54ed2d))))
(br 89
(br 115
(k 1 0 0x0)
(br 164
(k 8 27 0x10aa1a522ba5a82d4eb49c5bd452d228aaf8a6a8e28657cbc98729e49d3f04d94a5a44b8369320c25a829a7e20a6b87128a1fc1e8cf172b684c8cf24e2d45d11d09b4fd3d0c316a574950575274ed4b14b23a548ad1821320af3544c86d28665449c758ba1d48e89b284474790c320c30c9711d2b4284c10c12d52d04096b2b2594a395f17254ca13025c49e8a30ea4ec528bb0c22442d497296668508bb17251c668b52c29c87594b24e4fc4c92d12e3346096e23a30d31)
(k 8 27 0x8893d2aa0833549c91d1ae26c888458830aa2a46a98612a444bb16144c6447112225230cc10972c4334b714d3152d28a12918a2444092a1c4b79652aa0e26a94505aa4ea688312d44c6b85a97224e9e89d8992262444b8528a598a45883474176409910ee5c4458b09724f438a5e06f4a4ac8b9304264b10d711d3144b8b12dc66c5aa722de2dc2546b0865fcaa94f0f65b4339132764bcbd98324e2bcc341444461a6212949c9c89b27a29a628528d513b2bcd09472d652c139174a799e458b112e3045b8378af07a4ec4a8c313e52c9e8d531422c4b86092a568589468c91d04d9aa224428952c224e528831422442bcbd857916618578c327c194b10c325c30cc103394a2da52c8b272284418b112e27c8109914a5185796329667a0a1422969398129e51c9c965182564948b0a7a2c45a51d2625c85693b2621293155d28e4f4eb14b33553)))
(br 140
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 84
(br 164
(k 8 32 0x96814e269861b4b6a9a1743e88d13216a589130ad942579392624ecaa87f11e06659c4587516a2949d95510a1f44b5611425d83ac8f254a28698952aa4ec4f82e96a284ac8af54c3acad14535c29a1aa999452625ccd32722b4b90d3176a586a97f15e664af86114620c4b87f2a62e4a296910a56caa94b0fa262468ad27235c5893b4741428e8b1176134369912aa1f4b088f94a1bc4096b28e2344c57128a4e451414cd54cc12a49cd32a65cc8f93923a2ec5295553454cad276678aa9532be52c8f93128a34a8e9390d32c4b493b0d32962b44c93b2a65a85aa5a23a5096e05319e2bc4c9472b66245189515a35c5ba5a584b894b27654c5c94514a668618eb2262942848d11e1d69d87d16e0ae942999722663ad9d07d5145c4b79454744cc2bccf2b61d4b689328e1f45a8b71a62ed2d14529a4b53914d16d5acac9471422e4a193b54d05)
(k 7 24 0x2965c95318651453452b12222aa92f1052444148114220a9c8a28c32c42357914d3548e84190523a54cb88a32221f4aa8b910a2944c89515a314a588291e28a5c4b09762c55909696e334d70c328a4742892d15a2d45742d52d0b749c20aa298631435d33444474bb0a6ac2b684089b1766a8479614e4354888e21aa194b10b1254444568af9055349991d0e24e4a7972095584a134c1c42da4744d29e0da5c8950c51c43e88d23e4cc3552d34d31))
(k 8 34 0xd501a44ca2226c618a318a1763893b23a5b4a4891182565291024c412a2048ea5235c4694216a58888a9608d30caf02b98a35ccd85f11e284a596e11f14260c5a92727623cc31363784593b0fe4c48e8a31022bc8305d16e20cad0a13552d18f05d8b19869485f16c176948d7132224c392e23c3147112920c63c6f12929253ca69432f6b9835c47aba56425cc30de26435c8129e252b9ab616ea585d9aa828a5840a9a20a6a9391614bc9d91d262af84c8ac9024155504794d136828d510252d530588be88f4445b8810a1a526086b8e22bc6aa0a314bc96b5144441aa3184f49493b33a2448e96d1165d95b1b730caf9835749c86f06f31446851a9e2b64d8318b152422c810e214623e4596e23e2ecaf414bc85dad64c4b9))))))))))
(br 150
(br 109
(k 8 33 0x5f411ab595d282989210c72420d3574bd9ad3321fc4088f0a32dc5d8a90c131c9598a11e5e869b2a14b3147909f50428c6992f29c275230ae95a418b305e91e4b8a105b96d2f49d94d2ca5eca18d31765f43a89f1412743989b8c72da50c5d94b1375bc9f98a13a508cead22cc2d2459223042823e92b30a1cc59891182594694142742ba144ad13a29c7d2fa5042ec875d4314574d355414e2b44b8b714252460ade5948289f19e1cc9d92f26c2f621ca09a650c5e47d14e2cc609212922824ba8a8e82dc8288134c418a116f234678c112a26455cbd47c48d610752ca5aca793702b5651f4b695131c1226389b0ea274990c729c2f4b319e0ad25cbb28a31412a5d85e98e5443a89d09114e0f25d98a282508478e614e4389f9361765988e982176504cf4141bc9f8b723513)
(br 139
(br 117
(br 107
(k 5 18 0x2be16ead95a274a08b3252344a88932da5243891915e20c698b1)
(br 136
(k 4 13 0xea56aca2cca8871334959612da29c5e895)
(k 8 39 0xa0859314b73525b45692112e23c4185503496e28211a9891f26656c208348aa14c1a45b28e0d259837ab215c978469261163d84695a628971065e8234931f42dc910cd174448d10a71222dc668b32b2618a0b2a0b1a9e51c9c93327e30ca08af2fa56cb68450c35643e87b0af11a498469a26288312e1752914217a24c4e88f2521b43e8831122844b8ea17a464a09ba0ac9661ec9d1224642352908a4bc14e489860a730c7d09121c418890af23c244d10ca15e29c4e8d11064999512e374518cd1424080ee49889314408b70ca698618bd27c3345e93218a06f11a578995942b8630bd2042e87b12627c9588711e25c6e8ad2664a43a8a119a2b2af9491a234c9508115f2f4b106294e09d11a1e4ad85b3144a8992bc188471061cc4488709914e6197f12e27c11e6295a2842f457b2a1741dc21cb595e204238890e620cca897132284a485d34c2d65788124458823c7f334d5)))
(br 149
(k 6 19 0xab8b295731cb78b796552c4a8b518a2ca6884754b2b6a08ac96f5ec9893d28e4cc9c96106e99a2f46185798a2965a895152234bb89f2ae2cc6b8b78bb89f1865495f31c6985e8cd27a20d31444614b296126235551)
(br 69
(br 189
(k 7 24 0xbd13e2665b8e70b791e619ab0c344c0e68893114f334444c516f65c9c98e133444899192045951d06692f12e39c478b70e228c609bb106b791d3564649e91332e10d2905ba66464dd08f15e3746284a8a32349488110e03aa26468b510631c9189fac66acb711d34c15a638bd2c416a6b93e13e2bcd50b72a4738fe27248c5b88312e254999211ba3045a8d31ce5386285ba3a57cab8dd14e4cc4a88e9ae39d1f)
(br 197
(k 8 25 0x9b8898972721cc4a824d192bcc72520c225c919662264dc948732d49e91f19114b44cd716f5fc5fc9ba662623122f4568951668899a12e234a90475193546094212e2ca5bd1d1ae296898b527a47d5f06298e21c9993129c29644458aca4a4b592323e65c53957152254b79333742dc9988fabe2666e8a916f44c629860c552c8c9412ba5d45946e8c31ae4a96b14b2d49886ea6647c2d53d1aa27a948a5a5e113234949311522d4618b72be9b82dc975656d1ce18212a588b716a23e618c50d529cd3)
(k 8 32 0x5782b457a525b8c71425dc418a71022c45e83aa3a5648995713335454889a6e16a598a8abe16f4a48998a4c42d463a220a131d231293745bc2f5332ae57c9b8c546429a3a91916a44ca49570b5544538599aa2344a8599524b8474b70532324b88893223a6e8c10f62045885b91a2ca4a8d514216a13a898d59ba2345094912a3555f1132b22c2888d55441aa6393e1ba16e44c5787711a254bd24c31c669461822bc4a94e19a548234cd23a14e5788f2c2354ac85b8f26286a95122253c669590d557c548931322c45b9660c55942551119a524a69592c2354508dd24427a669214cc2f43751d17d1426148ea425044a9aea58e70930d529c588a30ea0ea5b8a588335c4a8a596a698c3)))
(br 61
(k 8 28 0x334a389d1aa2d4c393f1ae24c4f86195229cac88ca3a18ecb8a109fa425dccc98b2c25648891957c2c66388714e3f91308c9aa694378932b24443f99714635c3295e30e39863aa20a731c0cc6695e27c5498a39c47435d19062afa6389511d4fc2cc57a2216a126a79a618e2bc6990214223a669aa11d34d5911d1ba488234d71114651311d10651c588dd16a29c898af2224b8e752c4444b8d31664c4948e748c2da888b515220ca58e73122848c9311a69980be5791a34c3e97f2b220c5491d12223a589230ea284594a38af2464e4508cd35c2324796a17a4a88e8af21c3348e92e3742bc91a2615e20c9f86392a5945884b94625e5a831d5b23ab7823c8e9590b619d3f102178dd0a331428e6a9a61a604761d5b1069998618e0e64b8af27c23a638639aa28e4b95924621c898a11063745a94e39d7b)
(br 53
(k 8 31 0x11e2de2a43795f1422442dd3f26e30ca32b21465686198a4641bd1d17a1a24b8810b744c30c4093319c31453c35d632d4438911023f86194e55c3141cc53d650c50fa5189d2dc484a912229c314930548ea314bd15130c6b98e0e620c35ca313e584508d111d053cad27a5b89d1264640fa3a97ab28a91ae6388e86899a24cc50d718a4884b9ba12e28cb50c729d4b06189f25217a568b50c757c8d122564918a10a3464334972623746286194e4a8898a791131c1132b42a4d7122334c71d431c6692a374334b505e92e8c8c514eb58398af9862c4b692914b464628b510e1bc919313541d41d4cd1ae2d419a4dc5383f52c4197a314464d525e30cb31ce16b0ad1d4948991a2314438a716b3551d16535c35c9516a30cd3)
(br 45
(k 8 32 0x5793f0750a31525a89719a30e3996e1266284f92a44c2843282498a20c25c7330c274519020af8be518834dc282284752be2da898c30cd2b24a9510a792a8c810c388932c21fc8d3142b42a48d35cc70af044a3abe84fcc3204478c515a5ac3792316a6a84781f4932dc5a84988894d25e474ca8a90c65644c86516a3745091e25caf08f3342b4594b71cc2dc9f0ad98a1188e8dd2225645089722623a51ae62e63b8594af1a24fc24cc714c2a28982a2638fa3a8b51ba4188c88335415e5e9590af4448e92307f28e4f4499612324b86298e2645b96619a19a689131ba2bc13a4698a3549111316e51c9e95b2da244669611ba5242f4b509e91d28eb294d0c724c51a42544375590c7504d752c04796a6b89d26e30c4085492a186628a8b2aad9a32d6354989194cc738d3)
(k 7 26 0x17a5a8dd3525dd210751dc345110c6204538c11462544fc6b9192226388998a17a5992f1195344449105eaca254628d729a5dc9c94925e66825497564464d50d734c0908ea314c72dc538af1ae0ea5983aab20ea322468a72da57c6e8c15d43683f8931dc0ca688afa42374bd0afab6a08638d3204356c899d2da614a08dd26434cd52928e8e7)))))))
(br 144
(br 110
(k 1 0 0x0)
(br 106
(br 145
(k 5 15 0x18e16b15a458970c71cc3d8bb334bc8a704b96a264678a726c31d4109b2de2d5331ce262474d3)
(br 163
(k 8 29 0x4d98656ca883d0aa2a49bac60b52b62649b0f66682f0fe52c6787300ee4d92e2f4b293d26eb1879126544568992960542387f2822a4bb04b93f1422b45aac6698619932ae4fca58ad0de248c89792fa5445095b1525ad190d309ebb84b8b51ce57c9b95b27e17a668d312a08f97627ead92a5549b93d16a2ccc30c494e334a695f52c39c5d8d32b62544d9322b6a0a8a0972bc738d32ee5752b1634cc2ec5384fcd32bc668e703a92e1c45781ec972a43985ec9534c2bc6f10617a9593730c30cb309995ea5a621431a44a92f27e1dc4197915a504998a10aa2bc9885999a34ceb)
(br 152
(k 5 15 0x17b3063661971bd7b4cc4ccbd23e46424d4306987254a9a2ca5455f2fa4f42e899)
(br 181
(k 7 23 0x29a252a1894aaa28a5356f2e65e4b297f1d6286a58948b2a8a9f8c4a7a28aad81a69f9552b694aae2c65495f16309f5351f0cf4ac31c9f93323e50d4126e32a335130a4a7e5e45e53713f55c898c1a565742ed5b07f2b6af94b17f0bb64463ade39d1d1432a2674aa97f0de55d19)
(k 8 31 0x13725e0a0a8a2b5bd312144208b199a28419aa293225eb28ad8cd29633c5ecadade1a66383c9760deafa3a1a6368ada9abe860cc34ac5f49f9360de504eb05e986066a9a554bf8b326e52da127e5252f0825dc2a95f2f208ca9a5e4c32dea286f0ad9a6a08a69422861dcaf8e717f34c50ca114d55434d37256176ada3a179474ad95f12a584aa88e99a5149909799a758668d5a3a5bc5e4ae9931065d4bf97d30634ca497765456d872ae1769f897a6e28a535890c34649584d8a709b34d1f14d3ac292bc95b57d8f27a4081fcaa9412be508e711a1ced08bb232595131134a42c69794108e4a42f4eb15a5953308e97634ca592b30e2f4af9650a7534758aea5210663894a2612e34c7393d11a3ad4126649815a6844c8a1136bea5e0963794127a23453849a261262a9a925234cb5)))))
(br 94
(br 117
(k 6 23 0x51d5f11a2bd650fa5f42ec9526e4ac9f87526644427eb593650c2391f04527c5144fa5e14e618a2a820aa5ad6d)
(br 90
(k 7 20 0x4a857c5984b93646449a8a4cc5187d17613635c8887d15e15cb71945155535230ca68a289727a0e22b87b12a28c2dc598a714626c7f0c323426caf0cd2a42ed130a9226a08618d726e44d1925e4784f489866a6e5056511a50cd48c329a348126a091e35cb5ada09f8964cc459ae2bc6a53d2221365188d14e1ae44cb726e1ae5b4d497d5749d)
(br 155
(k 6 23 0xa58972aa5b89d17650c4f85b8ea2a4678689665b45384798634a5d577474be8952662622c65b94351c33461a5e16551d19)
(k 8 23 0x31c4f9330aa89895f2545b98e5ec3349d23413cb08c326264c999635d444c63a8a35c4cc0cd4cc9d2265044c8a72fa62c3e89f1862548d26c165554c72c2444ba840a824c56d09f11a5045389b186548918498a313e638cf0cd4cc504d716630c7506ba9613c1e95d1022bc791762ba2ba579330ca1026191325e8c8be92f05793f14e4cc97aaa51ca097d0c311d3349786528e24cb0aca46889aea2a451c61a8a4782ed130b5a26618b5aca4cc4f83e88117c41826c8115a598568a935c35c9d0305452aa5b48984d8fa174239865043f95d1634cc29c9d0c331c1164e9ae232186a39111ae3348f0a318e51c4588924627c578ad1364692a16d1f41b53f1665244e8408c713a47c8b2aa4cc6696e0638519068e8be27e898bcafa464a393d29211a4649508d23a988baac21554748119124650c9e87b0fe4bc4a88eabe47c48d7d28e44458cada824654519497))))
(br 142
(br 97
(k 6 28 0x19a5ac379652f64a49789f14e26c4591a1343c8a195f2845d897554a282dc5488b28a2ec5999a3a84522219a2e96d1a63043687d)
(br 83
(k 5 18 0x8981f45ba464dc97a8a21c5786391a226688458f22cc608bb1ce284ae897)
(k 8 33 0xcd08f1cc8996e2bc4988d10e26c194bb14239c0fa6389b8bb5e4a28830c74a44786d1360ea309110751dcbd85e45795a26c9488b34c2b4549ae0c71d49f0bb68c35ca295732652cbd89b61c5181365489f26e5687333c409950831a62f25486b1162f2c994b2745fc468bf92e5242dc9b15528a4bc2b45b94950c4d8555e426ca919e35c234af129284cd26218e39c468cf25e1f4554af296b693213221c6b84b99a39cb306995a31c4eaea0ea2cc7398215f1160c757c4794327e1b4948a120cb70f627c498730992cc678b28b735c7383346b8ca2843687111215a3348d0712744f92e5345556d16d16e6985bcad0e6284514a58a114655c4f94d30a4a5651122a4b689d1f413232976304d1027e6992b2b55b142234a196d12b2deba8b7a5252541062d8525e5d46518f5e4bd9312de5b44d8a91024a4a49430c715b4dc9786d2222042dc5791a0ca4e95f2da5ec9894b252aa89f29a5055d)))
(br 64
(k 7 30 0x2f6b692a94986194a384d9761d44c8e730a6684ca8a286899191a619a534c497d0fa5149594b1765b84c8a6a6631c8c8d3274af85d8a12be44d2304b92a1bc8985124622c678751322dc2356d10688826c3f96d2be27c5b99a5988895228a759792ea30453941)
(br 152
(k 3 5 0x6198e524be961)
(br 136
(k 8 30 0x1ae1512c66144b93e164318a93342dd750d75542a45849e94729644ccd0cd1bc334af05b9523285ab464dcb5a8a176448a70f21dc1125a9292aa1b42dc548570d2574899412ca2244c8fa29cd104f96a5985995b14652c9996f1362bc539371760898fa5bc59aca29644d451ae16a5796e568264548b3334264d125415a5b84a89f2eceb09999a2bc9d052c47a2658c3187706a4f4c299a274448ad3165d4aa89f12a29c8d048d652dc578bb26616e5695528229c0cd594ad17662c95995264ba8234cd2546b98e0ea26e5e4a199a0ea998d10c72356d0c70b718e655451d6234d30d30d12d434cd71d61ae4a89f11a2746392611348ccf02d1320fa3485d2865546884512a234248a908f0cd2bc4f8bb256398c71d612ab68459a633cc3)
(k 8 25 0x53457d5527a594539492ea6d4d3ac635cb6945069835c4dafe6ac43895514418a1504ba9552b42b422c8f2664fc2649d1a22cc3287d0cd534b52c24dc0972ec9997719e64c5b87d10e48cb789b0aa568832ba28461861828cc313e3a84f8fe2b6db85d09d2bc7387b2ba24c51c5b9322da4a858d5d34c1372dcc30ca1fc538a124624c5685d1665d85b96b17624ca29a25a82c623c4196a6191a0af2342cc5ac8d2d431d8f09b95a3444cc4dc8b2d4a68578ca116bd820c752929f99515b5142d51f16613e6b96e0ba16a5b8cf0b72345da861863d85da8e2d6176bf96f0de234998cf48c16e5a89519e30c48cbb0b72bca387709f2cc4b93639c35c23555284cd4a433c28c48cc71862ec578a11431ce19e5b9233352925628aa582eca58a314e2bc9308b2dc738c31524acb50ad2fa624aba7e57d13044d5528e2245096e6a4be87d28a5b4af97512a29c57893099504eb))))))))
(br 149
(br 136
(br 99
(k 7 26 0x66833465352584a093f2fe0ca9895915930d651312a425d270b2a96898419a616e57d370b312a44c5492712e2bc9d0cd4f416e4f44089f1862a4cd5d49d8b0aa20ad2bc688d755435ca184aa4e2a45b93d2f424c4ccb70d65ac4784695a2f4918531662a4c515935230c9b95709115ea58aca9a4f430d3b2668282cc9926615a588828a613e5494108d2f25449989335c4ccbd09134c75)
(br 155
(k 6 22 0x61819abc8c334a5d4b72b24149d9472aa688b296f34c34ca910533c33c4faae14d34467947122624549511a6a582dc66af230cbd17923a55489891186186b295b2d64ecabb0e1864fc9504f96a30cb30a918a54533)
(k 8 33 0x26615ea19732be52ccf0cf24c6687314625c3895116a61c2d45e8d2aba5043a91d1625b8334b52829f85b90249c35c5e93e282629ba48c49d050bd234414eb0992cc34a4a8cd0ca16ac483897a55c5ad270dd5441bac395714649c731022348284a98a19e4f97916656cc309b2a422c2bc9387d2f4d191333241424e6b8a92d45bd8b13317a49cc3049ade4a8c513e33c5991e2de13a4785aab61dc989a615d0d70aa5ea0a3345bc99aea13649c8298611e255651522622466692715259898aaa544574334334951e44c9a91121a4a58b32ae0ace586d08a4cc498a92d41cc5b98a29a2ca9f84fad66f4aa959081694588913742d4d358434c12a5e4a399535c5551d2764c4938669062f661852d911c452da523c2558b08f33cbf8b3226274d1)))
(br 90
(k 7 27 0x1c54154128e554a69652465840d35046087b09396e5894b126828d52764f4c295715a5543a89907d2de47cbd16951cb288295748ca4a8a1610d2608d128e1843445132a2646a8a16a4304b29772766c4c894d142344589414e4a88cd)
(br 142
(br 152
(k 3 4 0x157157354a194b)
(br 160
(k 7 21 0x14d2be24cac9930d534c939691271a656462a8a24e6785d4c718acb86a8b4a7e31439a3e24e65d5d1051590a156cbfaf20caae8575a115e624c889b15a48d851912feba86185f3542dcb315d50c2f461cc31aa3046b8b30ea2b493a9216e62ade16b31d130d52de704a18b7b0a57469d732eaa58bc94d35661ccb97311e50c8f95f296c58a69ba185292b7863af25345fca48be5a4a595f2263143555b11362d83)
(br 62
(k 6 19 0x5942b5451321324eab230c468dd31209baca2f4a4ab2d880b131d792be56457a9234eb78bc92731250cbd36217a8f98b28a5944ea0a105684c49651d439cc50c72ea594a193b30a514c1)
(br 164
(k 7 25 0x8b6845993715a3745ac342b78d099a49c91af25643686197a2cc568bfb2a634d10c7244e085bd6931270415223da112e34c939593822ccd88d995b27e6a86a95e264534b15e4c6863b2a19ac28d08d12b46e9421623451f0cd51411a5ed052b61a2699951ba2b46694b0cd0329425689b17a2c46eaaa63433a6995b3545ed4d1551a29389f92718e34583040aaa5754312747c0b734a48d795646e9432961a2aa969515911371ba514c1)
(k 8 27 0x3125b8298d734cbd8b5a4e0b1554549322f230c9b8d74ec6295f16f3048f8638b7b22ad830d912caa2825cd50ab95b34449da32262bc4d8a9312355450c8ad63a866986314645051ce0bd18aa298218628a68a9a1a52d668aaa2ca56c69d792be704ab98b28449db117917f5bcb998b1aa3055d13f37462424e66af21a4c698b36668cb9833cd151449d570cd19e618b78d134c5dcd2ab660c5555f0e708e5bcc51b10e6608b78d359427c48965575375644dcae8911626742cad89551ba624bf87528a60c6ab22a5943)))))
(br 130
(br 69
(k 6 18 0xb78bda2631cb086196e2342ba9f97b12663cb59572deb289f93634c52c4d9ae50c1f452cd713e33c698c31aa4e463abe152a69230c727e9d8eb)
(br 137
(k 7 23 0x18e2b617ab088f0299a2489452dc348c10e6624b586398a0c531d6f1ce122598a29361a25acb79ae18a1f55708f13f5146796b1aa2de6398616e3145495e3ac5746796b32264cdf945182654c389b9a22c4c296949c35c14b49d452de6a4bd1522849b85e9a21a226cc11863146a93b0e71aeab8b295b2d25ac4c9492ba314ac8bf9872bcab868ade1a2d4862a4615e9d98e3ad79)
(k 8 27 0x14d0a3564c98b11422dc4e8255452bc274d708f57c2bc8114114333c5882c56f28a17a6a5592542558f0955341f5791662dc161564af28a3457f05f1ae4c85641cd415849b08d0c716f5149530c2a45884a8c32bcd549c47c6a4bc9a2614d88d52964f4a68b11c406aade3045ea7e15d4fcc32e6ac86a97931661430d612ea61cb994d504ca893a8a1222d68fad223e504d70d3186ad8a6aae28a2dd3314d28aa1b220d50c730d592f261c4fcd12962c4a6a6e1aea3965095145345230ca97949c0deaf98652ca68b79412baac9652b69c86a8c732a4dc48d455242f2619d632e2bcd193735635c688c312a594ad8eb27e51d3b)))
(k 6 22 0x13239c46893a824f424e599aa17a5795b28e1d6504a89692c257cab92715253468a3e24e6996f266304678c716e5acb2923)))))
(br 159
(br 136
(br 94
(k 8 26 0x50c50c5044b84b96330c518571bf49c378a19d657c6529aa288e8cd0ca9b83e8cd16a28a4d8d72dc2d46691a07f2ec418a30bb19a9389f08b2bc11a2793622632e47446ab6534938712dc10666a6e1766191e1551d65149b8cd0f228cb716a4e84f49704bab2bc93123a59816e518752821ec194b10752a44685d25c2a8668fe1362dc4695e27427a4d9d623a1d44a9664085189b3142a49387513b5541d4b71332bc25d3d06f314c70ad91e35c2b94331a136328b3306274e68a0b2257453d3d26e31ca589e97f2b66456b15b2d6574afb7a27a758cba7629e50d331bd614565474142d6a199730649cd494714613ebd8b72762bca58eb2664f4dd)
(br 79
(k 7 22 0xb713b15cad8812961169b8a915b25c28c8f04d8d24dcac93123a35c4194b1222bc478b712e5988293a12e11a6684a95e2a4c709b0b735cdd15b2aa514829d60cd624938c71ba4dc414eb1526183345b92726e3c8d118925c388b116b01a4954a4cd2be65ca198d06d19a634c32aa2fe9e8c8af20eaad89b2d4414c715f564988a923a374bb)
(br 110
(k 1 0 0x0)
(br 104
(k 7 21 0x56c2d4b12d65fc4745892e52c5d85198a0da3d85d8712644c49508f16a68cbf88b0ca254988b12341946288e90e9b85a96611a34c8e86f2762cc4b85da4e2a4c307f16e49c628b32824dc9d94b11a2ed13037af62dc2b52723a314c70c520429622c618812d64ec8d0a65143c8832ae1ec6b8bb08d2a428cb50972b45999a0a321c9d)
(k 8 26 0xd326e5494b12e16ac49290fe3ac30cbb0c52bc2c95d02d4a92866199a16a3687501526187b2d49935c315651050c32d4b70b318a2d46993a18616e69a3a08f2dc6b8c32342dc274d327a2ec1524c94d19a1643b88b1461d43491e12e3d88711a17c9493707b664575652b413223ca92962b65d86315e34c3b88b1454dc989592524742c88113a588555270329522bcc30991e4419310a335c23d5f08f1866285a95a0b530ccd1022347589d2541864a84686b334a08af0af22c8e8890991124e8c50bb11a5b84c95a1866984086692a4c4234ae96e4f45bd411525e54b0c335c5ec5b8aea0a5e4a595f4ecc7)))))
(br 142
(br 89
(k 7 28 0xc308b2766449486193657c6cd4325e5b45d85d9621a4d516e16f1766c45b94b26e50aaa2aac28186949aa27c5d8b709b2c5050a08715bc9b97a282a28c515f16eb2816e6287f2921b45db2212c3c8cd15a284910a11860e24b9820ac98a1bd052725e45086d0652b44e9a214252c9d86b1761fcc28b715a264b2891162282a28c10a13445d0991a213a8286f1aa2bc438c32822823d93b20c73931)
(br 152
(k 6 25 0x3297661c3788318a28c5797b17b1635acc71bf4ecab95509d35c2764698653c5ed5959431c5d9a62a4cc89b0d3354a58e7)
(br 104
(k 8 26 0x5645654b0b79592aaa79375b42988322651444c629552ecb99430d318e124588bd19a20c508970965d421c4b97535227c2596b35650d4514515931cbe97f10e2843da0a30eaa8564be8f6bc841545184204479971ce58cd989d18e9bab613a2b26294519b4dc469ab286458ac89d17b514cb9732868f8639454ec4148f91366441416ea599125e60ca696b28620abd87b2b220abf9271822ec5eade2d69b8c899a5f43348287d18e3044898d2fa2a4568d3515490518bb3145ea7206394614647ab25fc2dccd0b127431432af20ca4695f0b750c5e545594684c78c12ca534ac8b789c96e3049b8e73141415bc8d5ac5089d0c52b459462aba1425d86299a18a938568c513e30c3097f19a414a085da4ea28b68234a3162514cd8bb56c739274ed29)
(br 99
(k 7 21 0xb49650acbc9293564586b932276938508b605622c6b94606f4e46b08d1ec22c4c8d718224e588ada82698508d32a45745b8a128222c970d52ec5149c9492ba2924e44896d1762f4ac88f4142c64a50528aa08288993147d0830f61424589715528c504a90c52ec25cbd09d11658857982408468a13342a4409272f24a4b29452fa50c56cd515b5642845499a1425d82f65088b23429945102304b715b34cc3)
(k 8 33 0x2646194110e28c3225ea8a1bcbe814cbd11a27cbe8b12dc1ae4f9821869b80ee829829486085b8ea6e8374b70bd30d550146c897a6190525211a26cc10c32a4810af3542825ec4d9550f21b4359912762dcc313223c459852ca1f4609290c33746b87f14627458942026c4595261929684cd14109f18255c4391a374c509d25250ca495526e2ca5097923e1ae2f4b11aad88292479131946454529a21c4f9432da16e17a3e8a694926c972fa1c460856a6e4a4508cd1ba5d8e713708b10e20c4789b08f2ecd51ae16e4e82ca8a6982dcc51822745d8174a9354418dd15a1f4588509a639c91)))))
(br 84
(k 7 26 0x17b1455ac9b95529656c515132662841764dc6e88b2da44c4dade52c39c6a88f18e3349b96b56c2dd332aaac88992719a4dc8d1132f4226a08c712a4dc6e8bd1aa624aa85d2b25883551f28a4cc44cd11425346692752424eacafa0b744d5f1272be5348fa72226978342b6ab657cbd96b29a5f4c494f2aa4e53b2f251cb0931)
(br 105
(k 5 17 0x618b516e1ae5ac4b87b18a21c56cc31acbd85b97622c988af1aa52c7589b)
(br 99
(k 7 25 0xbb0d6b28334c31050be3146897d17a44c25ccd29e2dcbb10520c3789491a1763d97949c9885bd2717a354b682ed132dc629792fa2b4988af5040b9aba66ca2ac2534b49572d653d0530e5549895b0b70c349caa93129e344b6a722266a8ad19a57cbca762ca24440862ade524a692f1ae57cc196b27aa58b2961282524a298f2b245933)
(br 163
(k 2 2 0xbd8eb)
(br 137
(k 7 25 0x594ac8828758308690fa5b93932e16e5d8a331249d4114f2f2c88a0a5e1769d8c119a4c4bd048941262b28a11825844095b5742ccb50ae9663045aade1652de829ae16e414b106f1615645b93730c1025b8c30b75146b84395a2c4bc8cd16a274d1)
(br 157
(k 5 16 0xb58b6ae65ecbf835c57a52cb85a99a564a695528a3546e94b2beb08bd)
(br 165
(k 2 2 0x59905)
(br 175
(k 5 18 0x26c5dad64e4b99871a235c4f92f30a5a4a08dd2f24c4a4955)
(br 178
(k 1 0 0x0)
(br 153
(k 2 3 0x534a08e7)
(br 161
(k 7 23 0x5bd4d2fa5accdac256c9c85ac5b87f28a53d271aa39c6b89395e16a0d113e5aa4e18a61d050c52bc6a8e72ec5ac8d068ad64585d8a2ad624e688d71ce2cd9b1d61a2ab8a296d56c49c4ba7a9489797a29abc8828d1166b4931)
(k 8 29 0x5045984e849d7f0bd28239c61ac2b7893a9e1629e94926217a57ad622c4f4b1ada282468a0b2e1ec0bd49c6297d12a2d49c9ab29a8293605ead665c5894d5657b09394f1ce5aca0ac64f82ed273062cc9b9492725f445ae627a6852f02bcb727cc39bb35a28ca28ae94135a534cf9635cccd843936564588d51ce2da2dc5194d28a564c314f69c27d830f66cc0b31a2d58b12825646a94f2ec6189b85a94d15a3146a8a119a374bb38612e37871cb326ca7ad66ec1595fcc197b2ba614a7976504565490c14f59b0668d64185d88116e47ca3059976354af05ab363d86284f96b0953345796a2fa8285b4bb53c5acd55cc26c4f9731461ec5b9ae1a22cd4549c2dd974a4bc88f93d20a58c47cbd0d129a35cba9572c665cae8bb1732dd2925e7585fd2920a05793eb6ae603b4a4b71ae25cd98d133639d5b))))))))))))))
(br 164
(br 117
(k 6 20 0xa09365783192e1364f97a23e458b7113334a89271ae2849482822dd0524e184688ad44c948cd2cc698b99862446e94d)
(br 74
(k 8 27 0x1232da34cb78a71623049886b15a0d32ec5a88d0618d74a55b08f9a62d5051955b4d112318ea086197a17a1a28fad62b248c8b0af1ae4d86aa6e0970af334c716a20a5d8631462f4939231291ecac89b44c47d471271ce19a19a50af60042a8b50e716ab68bd1294142ed470a11c4b30d324626c63a660bd2ec988d729e5fcaa89f31a58c699470688d330d1f18e4e46692757c1a144c5ad6f0f634c5789941445989137234c6831ca114634c578d50eec189b1232c4998684979868f94711f5342857d11f504b093119a49ca90638b12a4598bd26e5b44f88d2824bc999431a6634c193119a49d4b)
(br 110
(k 2 2 0x2c4bd)
(br 142
(br 152
(k 2 2 0x4b8d3)
(br 96
(k 5 16 0xaa8ea4a4699c12fa1f4538a7a8a114ae91f1a25045089b)
(br 104
(k 8 31 0x5b83221ccad2dc3b88991633c518b1264c1869a3e074388b32aa234618ca1b411a32a5215a0a8514458492b425142069a8a35c2489f1465688a17440850c2c4d315231c9194b26e468458f6564be9451662ed0504f9452b6634ca9851ae23c4dc8d1f4538328b70da29c5689933c5995518649cbd05191a49c6b879176764a69a11662445083509a2a42e8ad13e264cd050c9b99a52d5525e634c194f2de11a5884687334c7391f0c71b416e31c9496d744d08c3102284468fa11a5e85b4478a926e468b32b21ae5e847976515050c750455)
(br 102
(k 5 23 0x12f2a433d430a956c9495926e47c47d2728453d2336257c5d9aa0c331c8d30a1845b87513212ea28bd)
(br 162
(k 3 5 0x244ad1772f4a78d3)
(k 8 31 0x31c35458837818d5b1164dc5d98620c478509361046b9521aa8f858812165a1179264948598598af20a0f4a1644264790698770d649c4d87f11e5489314639ca58b73622649485788b0f62cc9485330a5544c87531c5d9020459aa1422a927684c891f08a4a467831c8b4144c8b31362ec3c8b729c18e4a45b8ba234478a314e49c5d8992961429b93e1662044f95b0de5746188f23e2a46d0af1552c4518e71ae2ec4f822ca16846784507f18e35cb314e5685b431ca108250cd89592fa25c4d8bb132828fa0ad4a48f95b10223c6105ec4795b30c6b9912521f5a13622ec7117b18e22c26cd519356447d231bf1d427d372f431ca591f17f29e2ec2a51f0c757cb6863ade166938a192313622c3f8ad34c44d4b355410939aa0579166546994224c739231062dcc288f15a2ec14e2a42e9aa654c287b1762dc418ad31c2c47d0a127c599991024a5a11632de5ec478469a661c4f9931361d493b2247c91))))))
(br 130
(k 8 24 0x29c5e92f28e2dcb78a89470fa5d88991e1769b9411632264dd610c32265085147752c2dc5e8c33445ec1dcc34cc5144086f27c152619a611e6b8588d115253c998d313e918ad92325e34c234918e62264894515130caf94d1794dc9987b09191a6b98e0ba2f4b59232c25bc4894f1462dc6888d1ce33c6993d26611a1915149b47c6b89196f2825345d9452be4dcac93d266354c70d727c8b097a2648cb684691666cb58af08d354a193316a23e698bb13694848cbb1132f42bd4b26e35c618c728e244b3)
(k 8 27 0x1765889786f11e304678b72cc4f8919ae30c58c4f99a35424c6b8911ab25c354cd16e3443e883336938689571461f4738ee0ea48c564509aa53cc70c70c71aa2d4bd85b44c3b96d0f649c8d02346aa266394712e5fd6b0508bb49ccd9432d6234608b716251c1555b2bc49c2ecc729e29ca08911623044d89f0ea514810b54cc53c918cf1ae30cbf85da5e5bc44dab0c72dc7385691a16a4bc5d9a225e9b86393e19acd93322c49cd34a423461a3e52c548bd))))))
(br 104
(br 130
(k 7 21 0x1414bcb28912fa444ac97b2be0d1a4e4748891ea6850a8635c16a5d8bd44c2e68f9462a261cb295f2b64748994f4ec4454706ba5251d5711f4cc4454b127127544b08ac9512ea5f4bb84b11653cb1a7639c9785b5574742454b1295ac3524ed592a2b294715756c99a6e06b4a450557165282a588b0f62c22a2c792f4ec2a25853b116124be89f1661ed4f159534504234ab9410c1132b6a525e51d0469826b84aa224ccc7)
(br 98
(k 7 23 0x9393b1864cc598d314f22c504619762da4c9470f656475a521d6be9650a30a731c6195917649ca194b2be8993105acd34a40cd4ed2931c4dd6f132286a092708d19a5fd550c32d62dc9bb2252c2644dc694c434d790ad5642649d0932ec548b34742ca9889d1e42dc9397a11a27c2264681bc538f24a431ca3244be8399022d422c7d13e144b70b72cc4dcc311d11a9786196f2f45ac6193134c5aceb28e8c8e7)
(k 8 35 0x1a44aac20b5235131a656c595392ea9494b2864cc0b72b47d12a55c5394b1766943299519e57ca18b313213b2d46926259489822d431524ec939292de654ba88996e5e4b098e12a61856ada24e69a2216f44c684ad4bc4a547028cb7176194679571a63ac618914a51f0ad1a65b49391f16522224e9492aac849c2d56d18e65c9996b34a30cad8eb1a694a6e16113a889372f41ae25e49cb596a4cd292b651c5e8d49865f44e8a6a6252c1949106531c288eb46439c5d92919e0d4a089d1821862743497a464698b316e4085a825466cb54ecbf94f1029395b16d444758bd2be4c55506795932238a4c5192d623c33d4b0e214344ca7959186888aca5e18e4453b2fe3289b9432fe5dc978a119a5aca693b13e264d49a12dead82f4b78ca9c92924e2044ec9b9432964c55523e5051d)))
(br 94
(k 8 26 0xaf9432329b97b2b247cc997d2964f531098a2613a8fa824cc47ca0a5e102938c29415845054716126e44cc10b298e5e4ac8c12c225493a762b229e1e4c112a16e4e54111329eb28a091356c1fc60a6e4cca38a0a3e16d16e9d99b26e52cc194134256c4bd7d2d635c758a093b44d610690c128e5ac6299127aac91d0f223c9987d23e38a0a3740822dc6b86113a829a927220a3e8712d451c8e965334aa81447d0d717611e2bcc316a4a8b686a1142b83e84ed611646182141426c3d12716a33c5b9051945843ea8219a4e85b97d2c23b86696611e45816846a665e43f8d70ca464c70950b24f83e8a91325f4b789d0212d41913328227ae2ab219a326b68822864653115a2622ccb08c706a29c248b711627c228190822d5550c747511)
(br 130
(k 8 22 0xa8a9e22c5456d1ae5a4b796b2e6142b289d9a917635cc2a5217b2455b07d13749c3d9860d30faad87b1162eca8a720f2888b58265114ec9b939252594a78c30f622c5d92f2b69e8a589794f544bc95b2d26a827ca12d24e44c88b3064bca593b2ca56c5792a0a113a4a4b192f2b69ea822fe4dcb998312a504c393907f544ab92f093adaa583ea9e1426b8b59825e4274508c118a504b58d7104adac20d552c609bf24e66cb7845af616c52d1d2d260cb08a8a522b69791114b5ac52c2bc5f54f61c1fd7b1874bc594d54ec2a46a8a898a5d84e9bd23a564a598b2ca2cd4144c23533)
(k 8 29 0x2bc4ec29c57a261ec4593317617644d1913e9498a122598a908c88d4a4b495a25c25c899326541a531081334ac88312712650889a8230c328d7045850d910b623c57d4f0fa08a9891a2a44c499314ac85395b10223c2b46292269822906122ca846aea35c6184899a322508970a12b627c60aaa142644939432966a83e8c319a5d44196523225c3d8bb29a94856d432764a4509275051d0b2a965449e9412864cc6b889aea4ec408930e230d1104f8c32bc5d8b313a1664b8a715224c234ad1820d22e8569322846a898a822321c44c8d51422a4a194d56c284d30c156495))))))))))
(br 144
(br 110
(k 1 0 0x0)
(br 142
(br 115
(k 1 0 0x0)
(br 105
(br 106
(k 8 29 0x2e9526181261eca90faad92b0ca5c84b0ee1fc3585499126c2045c94e15e9e80f69f95d2864bd7b0ba2bc4382f12633c3f94a12b2bc990b92b4505231a90a929cad8a50be03d204a08653520d4b90578769e84b8ea2b4368692ec948294ae93108e4dc3d88f2ec618550c21c43a86d0f224c5ecad28211e3b83295265421c4b88f0ee4c83e8a528433a548ba458399b629636c3587f45c4e8d38d3a962b6284a587b31e24caf0a957c6453707948cc7)
(br 82
(k 8 23 0x5b9ab1821164dc4fd291521163989325e1166189d1744d83292910e26cbb1022be4e49895731e2b622d3f09d304ae856d3f30cc58a4a862f297853b061b42dca59551874fd530c325e2ecd196b4a425253a2e0bb2dca95ec102574bf9570be1bcb594325e1fca5ab624c6b8ad14e1025d95e2524ac608832b652c0789d35e29c478b715e2b4cf0afaf64a4b188f30655c4bd4b14556c9e840a4649c9b840a7e1735e543032af64f460d5b1642b69f92f26233c9e8da13f4f49496524660cad86f5ac2babd9521168b8108ba24cb9)
(k 8 29 0x3f8751060d42a4a10751143595d2dc4b8418731424bc16c8f2aa1b4578ca28a5057507d29c5184c8970e64bc5385f22c0ea1a49192727e4c4b725e50ca693d25229c549411295544591a256678639231ec3449307d3041323e88f0b722c679552525d86793608b24c679652e405d31c60aca4a45c8af1525ec53a2e0ea574479b608d30a50caa8c11425ac8b15a1162e89ea2e1b4172a09171d4554a905529c29c8107f36c5145141e5855e49893d1b65947d02dcd71461d8478e21344188714e33c990870fa514518ad075264469a24e8c3)))
(br 145
(k 8 24 0x4598e2b435c73136116274b914113a29cb71821ae689651371aa5282953718e344bb0d10991166399a24e264669460b794e0be3197614e274c725618e6b85bafe16f1fd410cd17221c4c96636c0b72cc6f18e45812717d5f5e4ad8712fe334b189d18261c548c71b6c785d8639ae1c46088b16e2e45293e24e1271b6bc94e52c1f45398e978638ab8599523a94b2c62d6938a31762dcb28938be294539a24b8679130a70855044c8d12aa6388724e19e4d86899a16e2e4a51b64686b97d0b349cb789b04fa8a5b89394e16629c4f91624e344cf1792ca57cb395b2fa35c2e5392624f4a09462966a93715736c356234cc8b72ea13d5f0de504c789318229c4f8cf30e2de19e5c8e62a4898a59ae2d6938db31c83)
(br 189
(k 1 0 0x0)
(br 80
(k 8 22 0x15a1a21444c8bb14e22c5caca334938b31022be6183a88d1741d4db0cf0732dc3049718622c2f2ae9760994fc60abe1792ed750af9721cc328db59452d172941d4a48cd2a452c618aa837aba638cf25630e93893a5216b49d3d1b66a8176b28812266cc2a94a52c2dda5165274549274e45bc58c598af27e0de21c418b61ec29c8b2ea0c6258af8fe0de4d81f4c724c1bccf3541fc5d96e1b42dc8d0c71aa4e44493a13a11c9f8730c724e2565789b2dc0ea5685b91a448ba93e18e6a8c3176aa8275270f622cad84fa861fc518d719e3045d89b11a2b4850a913f30c2f88f10a186938872be26c518579721fc6b8930d72dc5d88d20541)
(k 8 24 0xee3e8c712628c1e4ba9a525e56c549452f42262b43796e4586705d8fa6084993a1760866393e0d12ed550652cc5f417611cb713e13244aaa4f461d651996945184591a0de22c4c8a20e23385baba21452c4298b45ccd16f0cd31c4389f146304730939262dc2b98315d56c16e4596645c5d89f2e4234a709f0de444b28a296e1f4608a30b723c598b914e61865d3f0d62e41748b0b92ec5185d986176ad83f8ee2865394a16f2dc5951736c2825c88517a61c668a513a52c5485993245c5384f98e11c08e5d9860c349d2b03b97611c6191636cd5))))))
(br 106
(br 162
(br 115
(k 1 0 0x0)
(br 105
(k 8 25 0x1760792bc5c9861c41412e44fcce9763e8d491f2ce5054d2461722ed5b05c89665449923282bc90207d14a1c4c3634a88750b918645848ca526c0e652c918bb0e2a687512626cc299e10226c5786f27e3f9550458c32ba18c949532953d12b2b626c1023e88f24e11ca097601c59d532521029180e99e20c2a82d2a21d445932116294538990a71a4208eb0fa568378a52ba24c4387f0f60a42d8791324e8a687515a5547589b05d2bc5287106f2749195209624c3f8871522648f88f1861bc938af2d42e4db07b29612a35824caf4ac3f8db11648cc7)
(br 90
(k 8 25 0x10e4589f0a92aa44ca582e8930f23f84d90e2aabd84fa861261a82794a1363491f2ec14a5d8cd48c1fc6f07d10e544a98610de24c5689f17226c5489d29c2cc25810936504ad8830c229c1c4b925c1363f8aa166534a0a320b3334348a72f4136668569764f4548a0a7e27e958a72f62828f89d2969384586913247c3f88708b23c7304ba8e4a4979a329a4f44f9490fa56c49d411274dc184831412e4c308c92744c9e8431161fcbf84993633410659aa227c2f83fa922e45391f2b6578db)
(k 8 24 0x1524fcbb13a2942ec8b10631c56c598bb48c31c6f04c9d63c8758c728689814e9192ea8854a8217650450c7927e5c8db19e13d174af0a91431d655c6793d27e5953730c14a918aa0fa286538949326542a89f16b48cbc8669520fa618af91e176a88b91b633d7b1230992ec6394b23e36c678af2ba0e625cc349c0fa2ed7b14a57c338cd24e22c9189196620c2ed4113a2b448c790bb2e46d8cf1864d80c227cce8b35044085393d2f4a89761232ec8b0bb21425d87079274378379060bd5041ccad03c88b2bc9533c17aa087d13e22c5ad4310a4dc91af224e15e4598e12e548bc82ed2330e54c4e91649ca51d623e2f657ca88792ec458eb18e50c54d2718f2be9b8938bb44c134a930d19))))
(br 137
(k 6 22 0xa08af18e3ac389a911a14a9b88b09b1a457d3f0431162bc9f9712a450da525612b1b65aa4e0b548d7b09396a948938c713a5089b8c306f28e5a923334464a3a6239d55)
(br 158
(k 8 26 0xcf0e72aa20c6d8a7186bd94b14d246a89410e71a6af9890b546415330cd326e2d4a691725248c3345315a5284d91915a20c6917b2be52c739890cd544638618a64646d8ad234035504c31ce5542991924620d4313f0b52465ac3c97620ca18db18e4646991728229c7f05e94e4ac418b92bc1844cc578d318e2ed1913217a2cd4b0a517a9184695133434cb915557473a622462b4d18770992cc29d410bb2e414a5acb32bc334810a7284468a08a733c4ad370814cc535990af0b512e5393a2824dcc727e14e4dc50452ac64fcc30b526e5bd5d16b18e2ec5a816a3347f11e33cb318eb1857a866649fa5210248c4e8772fe1bd534af23e4fcaf8b5252698db49c51c998a3a824fc948b90d231c6d89d29648d5b029d4330c50c4f96617a4d84d8ad2ec665270bb24c535190af34ceb)
(br 170
(k 8 27 0x1a919a25212a698b515229c5789d15a15e5994a25ea58e758c53466abe29a8c8bd0cd29a4dcbd8bd2be5bc9f9712565ac999022d65ec34c73a6652c979a523256c9594354c378931b605d99a52d632be4dca691928634c5397948c27431cd32ca4fc5d9370bb13334cc313315252d4d1b61364cd2304caa2106bd99a39d31099a4634c5ec34cbb13e5a95f2564fc50c9f96b2be5255117b2469885a8d354c2cca895326648ccd0b52a26185a94b2465c4a68b799a4fd910b89a65bc8c92a2a22a291b1a4dc2942fe5a9372cc3346925e19a468952660632ce5d9a615e63a5236d2717d13a6048c94d17a262919372b6392958568cf17a4acad93752c408db0bd2ccb785d99a5dcc693f2f25745aa8e1311fcb58b59524a42ec9b0bd1863789309f986939330bb464699d604da4e3ac3ac6f0412043ad5b60449d2334a4645696b2a223541)
(br 155
(k 1 0 0x0)
(br 166
(br 117
(k 6 17 0x6541c4538b3116bd88312f56c4ac9b18727c30d2924e0faa093315f176b28938e6464294419650e61b4478751162a4d3)
(k 8 29 0x12e8b8a8ad604b97652d19172a384719a11e07d5451930c50d5d09b2be69466aca11a30cafa562a24f829c668b35ac8b8c728e9182ed2325650cbe86d2ba334a5b722e611ab28369a522e8cae20e632a8c8db0bb5ad1f4c448d810f22845a8d085ed5d32a13eaf9862ccd28bd963336c38930c31bc6d8b1b162626385ca2e1a65085996a2f656d8114752c9185a99a19ab7a5e28e48d291230cf58d331332d6a08678c308fa6263cc087934c5d95d2fa11cc68a116a2fa4c55f1734ac949412de4cc4c4bd19a36d770bb28252c6d9334fc52c1bc172c28ad1662742a942604a4850902a085ad31336584c594b0a74bcbf85458d50c29c5514111c5ea321662ec539491a65a8498d34a427e5aade10231c69a665ec14a598bb0b534c27c8d17a16a4b8ed8d31f42f4a0b1a166668c748d27))
(k 1 0 0x0)))))))
(br 102
(br 115
(k 1 0 0x0)
(br 158
(k 8 26 0x4297a154a59332aa224568594a28c32f53714a2844c825d5515a624bd89b286654509a528a9494715e2c611e15c2c86b0aa1b4af85eac65b96d1861122b45085b8e25548b0d72cc23c9b08f13622c8d2862224dc730b72da9484fa4e2e4b505b89f0f650c5996a8b83ad2926250c9399530a624a289ba224e8a2aa216d2d49495b0b55acaf8b6a2e2745c8cf18e204d1949186a684d8264b71061bc679a52f66f4ad8a1136b594314568c2e4b186f11a1546bb3228c2d52708b19c5ad511312a258d3313145d23)
(br 166
(k 8 25 0x830a22da4687d15a16a1a4af8a917a2bc5b83681fc591d4b886106f1c42dc8d2b62542d4b795b2be4c44bad651c3491eaa84684194a889510468a90a517a2ccb71462b422c9f1761a42d4a2a2211a4a91ea58458710b55544789515a35c58c5ba5216a339512222ec730998b5444b905eaaa2b45993a31c344528b90951722744da52252459470a5252b28b590e16a5e837ade16e3f84589b0fe2d48d1312b62cd170bd4bc4bc5da669182864d91a6784f8b5152544578570af1cc4e8c70e22e46794226617b554a1ac6266a58750fa54c10691ad630cbb96d2ba51481)
(k 8 27 0xbd1312225b92725616b2dc6187d24e19c4aa5247c9784fd2925e5d89fa8e0433460c4d29474443392b1165549389d0a94bd3703492e4bd4b0a55445f430a1948b2b6274a8a2213a27d910d2222408b5b2a08a1a43d8d7294544cf25e2fa13a6897a1763385456b5552315e0d24a42bc1ac8f2d656ca889f2be50c9784312f1fc4a4bb0af51c919571712a22baaa6244bc949632921c44f89959426c5484c8af22c7306517657cb196d31249ca1a9625e372bea7e16522c9f88f1434bd3705baaa26c3894730c61ca193f2d60ca598a19ae30c2dca591e47c1cd292ba2bd110692e4b5))))
(k 8 38 0x9889704795b2be17691ad615e3055d2e231ca6a3228ab685fd5d35c16520cb795b464a1a661ae2964c4ada326251707934a5c8464b71b61f4ba8c7172468464664833364cc6088d48cae98949c515110b6a322d693a820ab8329764fca524e445454dc28e2a6479331634dc638aaa828c93f24e2aaa68b92ea444c306123226c429232661164b81ae5791f22e57c918991944b84b93a4cc9f94109d5b48311a13620ca2a4e1364984793e2b651823ca988b28a26d6d2cc464a2b4607f2322dcd715c28a1ec4f95e3884e94e52451d370a50f25d8db05856d2b6232a291122e478d729250cc32d44c45ad451415545ecb288d23e27ca71554cc3e85397613e6184ea9a49ceb2f4699511424a53d)))))
(br 117
(br 130
(k 8 30 0x44ca188d03696a2741bc4787d0d62343894f13d4acc317a24c2f89f92b1722f4a0895a7a514528cc92617c9f1022552713d296514a18a35744ac7f0bd952534b693d13e4ec4d87f2bc544438c315e2f4c50c31722bcae8574bda264f44fa5651cada720c34ac438c51024f44a9392521fcd3093a56998898a589d1a69394e2ba27c5988b0da2044c92935c3569393d0c3132598a928e29c459332dc49ca693927a254b295d2b62f43329393d4ac30d5312929c4ac8b2669b85b8bd952a48b994b29a4e49b8bd2ec25c3793f2b651c478932be3143688d09749ca88aea82274a689b90e34c9493d1ae27d2f)
(br 110
(k 6 41 0x13f29a5ec4995712e27cb38a117254cb092b15a51c9d943162564a095f18a26c27e9595e2f44452712b28c534a70af5d44289faaa14d45d490b752c575390889869e92f0a6a728c85ea3e254a28a9)
(br 106
(k 7 24 0x4a43356f0fe24c569672564fc4a4b793f2e259c4992b53433456a8a2f5272ca57451c9f9412864a49595e256698811290935343f85f12a2b4588bd27c998544bd98a33422cc313e1644dd3f2d25c4a48bd282204a5a2e4f413e2f54547c16624ca194b504ae93b2665449e88129a4bcbb15114b2520daa8aa6594a28ad16225445caf14f34cb38931764cd19)
(k 8 34 0x629472a64ac888850795945a95529a30cbd13149c4a8349a21d4408a5059a265943a88d29a948a91325248b824e2d41fd913161171ad5328651caba6e35c4fc68a8a17cada5252c252295171062e45689b4cc23d2b12925413f20ca28b94443f85bab622c4ed5d2da52cb28d122e60c9f05996e5e854cb997b2fa27cb18832b6a692b4e42d4998b72969e80f654ca532a284aba4e4f4284b52ea544b295d52427e61a5e16f54c3d93725e4ad131291a24ac991291322f44a8b32ba16e8998315a4f5310598bd2764dc9c92f26221d4527a5d84d8bb17a4bc4688f146314176949a24ad1f02924f8632ba5992b4a4438991273149c8ad07f2dca397d2b22ec5e96527e4f5553344ccb1044d452561cc948892726291f16a4454101354d514b289d13644caa8af16e2cc4a8a925e5c519))))
(br 147
(br 109
(k 1 0 0x0)
(br 130
(br 149
(br 158
(k 8 19 0x21559132419b51ae13e4ecc313f6ac4dc9d0a11375c45894b35618e354a297b574afafe2b299826cc3050986638b530426eb08bd9864e4b31811615745e8890832cc4d8d7296a08635410b8ab235d5d0c71660c5164598de2bc40982186bd8d1a721ae308c796b2d431c564c114a2045a9ab4ccb90c32820c716a3885b95937a4ed412bc2649113f16a346419622d66ccab9552be70cc79b51225644ecc30c70b52e44089d5bcc10c112657c48ac21726aad22ba3466194d15d5646cc575596042dcb898f5a4588aca6617231cc16642d62dc5049d2e44c8c534c2dc204bd13a33cdd)
(br 143
(k 8 23 0x54c51461c2dd455846757919d68c35d6b2ae0c5444698a12c22046896b19ea98a98c7a8a998d55345e95f0ce98d514b09431321d45b8bd09d3046897f0a6aba9d8d1a7e285590cf266c28b496b30e2f4999ba09b146254bd3221ec3985b2a616e1ae5c88f2be254a998527c2dc991620b927d4d18a3545485184a8d52a62e4af0b6678ce9ba0e64446e95f2b26c4609861721025749516e6986b95311e68a820c2374619990b94fc389910d5284505870b72c41c42289d17a608a68b92ae354a98a509f946acae21726985b8a097a3748105094127cd717f3451d)
(br 153
(k 8 20 0x1822ee286b496b342a68b89455e42a56f0da6542a6a6b0a159514bd0618bd18e24c5ba724ddad0af16230cbd85eb6a5e45b94d2d62b2b886d554352a69432aa24c5b93723416eac82a5374e45e8b7aa659caa96b574bf8508b117a204dd0cf1772d6a284eafe1592aa5eade15933d530d335452c6787334e534aa9532d65fc5756f31c2bcc309d35667ca697f0b92dd3705899e2dc609baa0867833d6b296224bd8b59535c4ae8638be55cb487553431c2dd995fc254dd32a5bd111871a6304d1)
(br 183
(k 8 27 0x17a374b896113a05eacea289d5649b93f0a119d13a2cd5926e57cab8aca7e342aa85b9325855d08d31e2f4578570fe24c9b93f2c25a8564bd0e631c498b11a66891105babe069c6f5745b84d19e2c4408612e4ca8d1302c89b511154c172aeac22ce2f5450c1342bc84a8d75542f4c315d2c251446a6e16e6ea82067ca15744a8c55044e9a92f663cce86895d564614b098f33a2245e8b31625ecb715964caf85ea2255c64468aaa2826ead62f2644c5973342614b88d386453718a1ccbd9852f2bfaba2fed5862ad618130e9fb3a2bab38564bca8a5ad531532ce4fcafb1e1a2ab84e969083505551ba8e8a096b19e374aa86e9862cc4c8d12ae2baa284996b47543)
(k 8 22 0x7d0bd16e61ca682247d2744c844c7f5fc30cb50a0b6606a1123e92623c565772a614d5fd6b13b2646195e2b2344a509ba9a564b4b1ea283eabe2e26288985a95f2e4a996b14d33d8507918a1f4ae8a69a61865788513a14a678c70af2f4aca2229a0cf44cbd2baaa85c9410c3294a185531e2bcd88a930a6a4d28cf0cf5a46089d17a554ca91a2760fa59d4d08154c1fd5f2aa16e15e535a15742baa9a2628230d370812ba60a720af504bf8c516630c264c72be69cc58a08cf34c685ab13b286554ae94561c61d370c3a82508469a26651d)))))
(br 104
(br 93
(k 7 18 0x12210e2524f85b13223e9d8931524a8b597a2826281b49110e5382f49744c3045e8ba0c50ba4c85b97a0fa4885e8da55426895194574b18b1ade614bd8c127e1d4c893b23e4a4b396d474252244254c3574a694229a24c8e87311e2a45b9a60b14fc9b9132f62cc5389193e2f4b5)
(k 8 28 0x639810bd0faa29872c617c4a58515523c5c56114533ccc8a796f0e6a18a68499a6664af8b6aa223c50583122a588894527cd185894f2a24a4b19852ee23431ccf11ec783c95159c8f8c78c7252244d197f28633cb38a2a9e998465712829788894d4dc44c634a6899ada5ccb096709553c5e94323eb593725ea985b44a963122644ac8b7b0654c5b57316d50c5b47d102252ce85aa8a66c16a94983336514a7aba2865e9132aa3589f14665c8fa7e16d31e52cae95337a6c4d29433326041ad4506b2f56b23e4dcb3a3a14e4bc23a31e9493e18e9786b96a2a2c8aba6bc14ebcabe5fc2523e91d29a9f8bf8c30c325453a3e01d94ec796d18e2dc218c10fe0c15744987f0f22dccf8b527c2597f1cc47c97a661261e5670b72f53b15d1531793053b2b2182b8963222634c18aea3e47418660a52276b386727e5bd7b))
(br 159
(br 143
(k 7 26 0x4391e5b4574a08c327a184b92d42d4bd0a9354ac88109f2845cc6535e5d85d92e1765b825cbb17c30c7104f9863784a5632a2584b895929a60ca993d29e2bcd789728c5ac30c5ea764185baf60b92a44e8bd37e1bc338af07628c2b8972de53cd389b28658cc19532f63d85e87b14120c4b841ad630cd714f176504d3)
(br 148
(k 8 28 0x16a03096a23cac91d136ae8c318a4f9111ba5d86f059d3b0f62bc9f65c30c1735749f2765acbb1ac2ec770bb2d61666a8c11061dc7f1730c34ec4dd9b2b2274a299716a6fcc398327a0fea1861af62ba3d95310626c378fa13b2eccd93d37e2bc4d96f0c35eca306eaba30c4b9592765bcb88c8ad65ecb716b15e1ba4f8c30de54ce585da761eccda821412a65ec9f0a089527c6e97650c810598f65749b8b7336a781fc518970f64f8519866b8d305f55d282444b6840ac21aab58b32ec378b729e3144689d07d0de20cac9854ec23c4b91116e2744686f1a620c2ec7b29eb389b95954c1ec63cbb5ecc7)
(k 8 27 0xd306f11e2dc3b8972e65b4b389931c21ad62f44f87b0ce26c578a30158830598a95bc628c71362d8d610cb989f22628c3d888a7658c7f13b0fe9c815d1865456f1ad6b28244ca99732c628c2196d272c18a295d1435a4a895529a0f616a588dd2aa889630dd19b58c5b85797a69c5a85c9375ac8983e98ea08a08528549671f55d2aa31ca1a7212e21c2ce5e91e26cc30b8ae660c9f0dd4ecbb07f0de20caf96b5ec504aa8c1a9ea58336b197125e21c5993729a6eca89435bcdf98716344c574aa96d4ec5054b136272c197b65c1592ec608b52de6ada3069986136284bb15f2d44c8a7902b58b59c11666ecdf9ad356234b08af9aa6255d05e96aa5857dab31ea88ae94d1a6584dd8b32f653d391834bc5ecd58831863d825cc316a5442e2beada2d64185c8f653ca58d350d3d)))
(br 99
(br 179
(k 7 31 0x4c8b19112a617cac8735044ec378912521e47b17f14152c599912b22763782f25264c9c9532c610caf0a60de63c67b2e33248c3b15d62cc6837a1da764bd3317953cc182bccf1394cc4b8a11662dc4cd4b5ec6f4274e194b2f61cc5b1994ccc194f5ac22299ade2a65ad5106f15e23cb58a113e2dca898613d2fe4ec9c951296b195f2d61722559926648c5b84a93264410d6d1665d8264bb15d5049486f1865ac4694f44c2e6a593334c4ccc1)
(br 181
(k 8 29 0x6785f0d353c5e8b91622644e8a78539a61f45e8b913a4799b0d35cc5b8b312e2de3f8ae91306ccf97f0762bc4f49d97952c5bcbb2be2da27a57c4698b34265c2ed6f30627a949330bfb4e6f45796f504a98505bd316634b089d2529b8505bd44cb9aba2762dc5089d172244578bb6445b54f09315e2ecde97a28acc8c8afa27a6f4cca9a28a29e61a2215f4f4a689ea9654ca7999226c286455d29e8e8ba1135bc5e58f2a22644dd3315e18860929276bd923)
(k 8 31 0x4f40694ed3d28a684792aa5341e51d09f2746b85b89d886618b185097635c6b13d60c2753909d2fe57ca69a12aebd8a69452b23d85dade2f2c88aaa220f28984bc33253b1e9d959272634c18cf2dea982ec664a28f2534a9871222ae86f5c413e2f55d03b2a64a4979866083d89daba2ed33025a76159126c78cf35e60ca69530834ccab96f2fe46489aba5785cd632de29c99a9e2da232bc8b90b930ab08d729e60c57d3d22658c8ea962320a71824bc54aba35457c9798614e578aea665fd3b048a7a30cc78b129e464a28a91f415d57d3b2aa5fc4ed3335653d85099a7614c9792332229c9c94529ec588c95327ab886b8c316c2846297625e89aa20f62262fe1ad3d26611d1e4bb06bd2f58cbf8c115e948b08f61ae8889db222769c8a8adeae94f50415eae9d32221ec8e94d27a48cd3)))
(br 105
(k 1 0 0x0)
(br 94
(br 183
(k 6 17 0x3042f9670ce504504b89610b66ac8896d16a3749b9760f6a989991162c2722cea08c129e54d5d61c282304a7aba2d5633321061ec9d)
(br 165
(k 6 20 0x2be54c4f8992c22f69e84cd5329e8c835d5d504584574af26653d671412c4d08ce8dd36a614b499934265c9d94f2da584b197d2aaac8b39612fa664aaa223565158d0b0a7ac191d)
(br 153
(k 6 18 0x9ca7629cd197113b282444b398764ca18b3b162763596b1762ce2f93724617664c97047a825b85042dd4513a54c9baba1ac449231dc374b1)
(k 8 30 0xbe91111f286ac91d1621795145151130e63569362276c0860a5e65cc19370c12f20c151433ab22f2c699730617b5649da7a6ac4749ea322264e8bd93b22660c9797d31a0a74ecb9ad25c581051581204611596845ed1157427608326e9eb1e5fcbb98d2265c44b97323e54cd097d3064655d13d65447d8b29e61c888b15843360f8c330a24cbe8bb26e55caf823a3a48c9e9b116128a4f5712b22c430d11342634b3aaa044caf54c618833362dcaf92326cde8899762ba9d9593424dc2d44ec3094e4dc6e89530429cb14e469415e47d3b54c2dd3d1265c4d99a15042be564cb9a131a60c2d9532224649b9550358ba54d4123aae8890cf186bc92329eb584ecb3a7a1764089f3423045056137a53cbd953067aa62ba5c8b112a504d18dd4e45051111947c574c993b47563))))
(k 7 32 0xd88af2946a8c3ab21224f88335623ca7852abe0dc279112fa28c0ecc117964c354b6aa24dca7056634c185099e30628c9b06797d5ec5293711e5045a95116c13765c5384f2b220c37a7635829c529832bd4b12f25c5e45f55d29eb796b)))))))
(br 142
(br 110
(k 5 15 0x27e1592d26194d2920faa087f4ac27c5b936136538b595217a67833b16282a587b)
(br 105
(k 8 31 0x399530cf0ea2bc5c87d099214618a50ee13a4084291a11e39a5614ea78959aa0ba1621d463d450a5174194c30e22e52b12b2a4538958fa14133c608c311c2562e90a14a4686186b09591e6893d19e4bca184b14e0d6639631cc1cc42955152408678578fa30c5c8a73545fd4f5bc4fc9eb061412a46a99147c2fa478c310e29c5191f15e6289593648c9c87b1430c526c524644af0b728a5291f13614a5487117208e3e85290a0ba6458509d2046148d0b93152b043a9231c3e8a735429c4d8a0ade2e46795d23e14aa4a9e17d126a78f614a292a7b0648c4fd3912b4f59b0b481f5375052b2c633212d5328614a8f94f1361a2c193d2464e43db1636e31ca18a525e4f43453f3462e49b9ab1aa4e4a487b4a41623e88514e47c4dc264d13145c88f8a735452523068a3e5546313f2949e9292ec5ad4b)
(br 143
(k 6 22 0x2f45094e59c4d87514a14e574831455a43148d0e25b42ec851531a24b8529452a4be850a523545c9490b94fc30d2b)
(br 140
(k 8 24 0x2fa17a2bc514c71ae14a6787d54c50a762ecc5af21575144e8275533165ecbf96d31cb886734a14eb78c1344222a99372cea7825cbd2da171142bd9111ec2853718218f31460911142689415741765e85e831c6f2be538a119e9d85e96d59c5b97d0bd3449b8538bb1662a44f967314c30d117a224548b11062844285dace2343a89d6345e4314bb26e18a4e8c160c634a28598bb1ae5fc57ade276bd9675ac20c638d89a21ecb894d30e53c31d5d12e4dc1431acd118a30cbf9710f21a2b797b15e59ca7ad61a25da5229e9e831ca1354106a98a71863146a87913e2a49493d1424d94b)
(k 8 29 0x4ec2a4638b79aaa48812724f45b98b1535ac4eca70b927416e638be10a4184e9a210a5d82cc1f4c730e60c4f92e0bb2ccc394f19e1f42cc6b3542cc439a230c224bd1450d52853d15554c282a282a5452d62f53f0ce154b18a293a54c678c35e41f4358912a633c438c320c4f494a769b82769baaa4685aca152c3041e58715558cb789d1550fa1d44d98b1a2b38509aa918a48515592d214c508851aa13e619832724a4678448449a227c9c983252354bb29e1423785ba7a4ec469234dc53d4b342444ca98515e6689b8a31261ec538cf1762cc3445252319e2cc25c795e49e94f18627627e2ed5d27a23ca989b31a04cc287b16f354a10a14e448c6194f2ba8885993f4a4a58af2944dcc5)))))
(br 105
(k 6 19 0x9f9531cb30ca589d3446392f5142947b11a1865743e8b92fa48c5289310e0ecb385b3162ec409aa26ca492b)
(br 136
(k 7 33 0x4a42ecd1296234ac85153725c555511594ac09f30d3709d97a1fc6148fa566e8619852ba998949a20bd26663c688672de1c4bd943172614b18a523e5a8dd2eca78a704fa6ea2893162a69310a68a69862e4dd0bb344538bd5042d41764ec8f97b08a20d454fcc282aaaa574469992c6274538af2a44dc5e99e35c2a20ce4a4ae8952c62bc5e99a6c4c28932aa5a9662666386894548c12a6eada1ba58cb693b176544b88a92aa2cd19)
(br 149
(k 1 0 0x0)
(br 145
(k 6 23 0x6282ec4dac6254d288d0bb334a896b2722044f44d933664b88a7a8a28a6889e98a948b898227a4e86894f266292a89412725bc609792e24f5550d72f4548dd)
(k 8 30 0x16a5ed6714e52c4d96b14a0cf2f4204c734a2d45292931a5a4a8857a7a18e5095d13d0a74644a855172a0830cc74c4af9aa334ac8554a99aa1543287516a6644a8a526252d370c709b96b2cc4989498e1ccbd9aa13a9995f0c7276a088ca6208c902a995d26220c998f62769e8669761aaa5a9a15d2f4389371722444389b186294a989913e2264dcae8c30e22445c8a5234b68c692a5646698a2820bca9a4ccc51134a4322a98d50af31ce2857b666f54115327c3886392e166488b52a22a6608b14644a53d0bd4dc418cd2b25c5450bd96617b2949e89da826a88311a51460a920628a89665d89929e5053728a18ab99530b34ec4f4a11021426387b14526c468832f69f8554c29714a44bd3d4e406f31c439aa2845a8a516e2ecae9521820fe28cbda5233caa87b296524dd0a296e29c4a8d712e24c678c30f220c5088d34257c5294b2621265e899162564d1))))))))
(br 156
(br 142
(br 139
(k 8 34 0x588b798659cb48528be0510a5009ca76957b26e09ec29721c4ca8772ea5243f8a90348a529cc507320c518a99ae0b12e4538932dcb49a61a647c2b88330c54caf16610a3145898e4585286186298ebd95927e5e8638d30a7315410b914e06508a2043f9a6234368d711e44c638a30aa2bc4f93716f30ca48a9282459420b712e30d7b1664dc750528a916e6991318635c478b3142358cd15716e1acdd022cd33042c55303f8459a61124e8a7294b71532a42dc8f0850b2524548770da2044f9721a64dc5c88f13ec18529660d7294af1370831a2528b92f41a64698a27a26e5b4628a727425cbd292638628c297a57caca823342dc3a8a514e60c428bd3754b)
(br 104
(br 115
(k 1 0 0x0)
(br 102
(k 5 15 0x28616557ca29434dc2a57b194ca99d11f6142285515b24659c9f8ea14a508c5)
(k 8 28 0x1a648c2a62a6bd98b23e24cad9a62b63f82894607a3d830451142af8a90ad9a662c5ec48943152af98614934c548b726e9187712333c1fcb32945e86cc48d6f52c6184bd5311e30cd323e2a6ad8b296716c1a6528cf1663d84794b1fc2265291f246284a346417a4b94308a48c518d35040fe514a323e4a49fa76052a7e44c978a72be33d6f276162bc85b88a154294a10d30e64ecc315369452d3709d47cca834c1548f23233c1ccc30f64eca50aeb285b8d719e1ecc593b186949412462f48d0be9a612e358932ae4dc30c8b0be9ae2f49ba962969d8518972cc515410d748c34c9f941186234871670698fea58a5aa615b1fd3f0a52048f84fd4b28262c458711262445091f23c106a284b2a6bd845a524ecb719404094a5391f1862a6ad861a7e11e2d8408f6698bd16e2e29188ca762ccc50b39532c43788113e314368cf1231a617ca48ea0ca29c8d13f2dc2dc731866385b8c50b7464bb)))
(br 99
(br 102
(k 3 3 0x2ba0a122c97)
(br 93
(k 5 14 0x97024c7d2f4464a12f62e4598c5414314b729629c9194f)
(br 105
(k 6 17 0xa0a0a514538cf26222c56d433164dc29e9fa9620a5882155b25e4dc538c30ea4089fa9231450c5087529649923)
(k 8 21 0xa297b2da1fc548a2ab629c2c4464bd152428508ea10a9d8baa9e3142821f55d2ea2c45c8a91422f4b282bcc513a35c5c916116538752342344ba7e08b25cc308d0bd3147b292175504b792f0ca57cbd96528a91850444d9756c44d6f25e52456c5154b12e4ed7b17b2b65392316729eaf8538ae8fab281f55d27e5245394b4dc57c57cc54f456c8988b17b0b157d3b15f4dc5ed8118b50491af205c96e16357c6b234be8af1162f43d95930c2a658cb394f25ec593b14124c1f43054f186ad82055329c4dd831534f42bcadade2ba3d8a7a9648d194140bd1bc4089da0a8c9370a0a32a581269da322e42586b29629c4648b1f42a47509d19e4f44f8c32924fca194219e918ae90527e1d47f1052b652c9197b27a594229312dc18650460a0a50c4e8a71161294144155328233d3b13724c1bc618511624a4a194134242882a965f42752323483))))
(br 105
(k 6 16 0x122528c505d95d5bd055c422d4b0245492948287518abc839cc51c43089d0c55045d4a10d72c454c4694e1729898b)
(br 94
(k 7 24 0x2dc14e408b792f2a6b889b9762c50504144995e57d5d27a5b430ca729228a50c4489316e5d8610814dc4dd310c32c48f92e2322deaeace2a65142ed372266cc8fa82097504414c305726cb693b2f65e53f0a733615e678b72b630c8f882b4e2f69f8bca764dc830b290529cc18d72b64f45d96727ea5852cb795b17b4fc4d98b16754c3093b0812c5052625045da9e1455e52314b08b27ebd86b0c326cad86794e294dd)
(k 8 27 0x1752845c89d129097234b48a31a72bc50cd713a2b6a985caf62b6a78c0a7a828618a31166e8e705ba0a294bc8c512239c2349f8e730c1ba9f8c20c513a828a51ae46473aba0dd2eccf0a097230c2b87f126514c586b1364b84e8a11ba578308c52f62826e8e709152427eb79451ba2747b10526c514ac97d2deab98b09f8ea38923634374619622921ba5db0227e5bca08b754c39c8c8bb26e27ea78dd19a27eae89d3021423086196250439cc5316c193123e548bd8bb18a47c2862a45b97b28a5d96d13a3144686f27c5ecdd1ce4649198b1dc11644c2e6a7a7e20c2e42b98627ea0a0a55c55c57a321364b8abb162925d8378c32929b86199a184739232cc504374a18cf182334628e70de61c4e89725e48cb69972be4656f13e62c9b9452a6654b2a961ba292234618bb13e3748ca0a594ba88c94a14a52c9d1492c65b8a9982314a7))))))
(br 102
(k 6 18 0x22e39c39d2b09f18e4ac535172664bc6794948c388919361ce45c528712d2564c515222eb6848d2b1765249fa3e57ca58bd)
(br 130
(br 148
(k 6 31 0x31c9598a1712a25f4c996313a638cf106284b08b514a554bd8639512ccababa18ec692312325c2cc9b17625653cd598b31a0af4ad7b2de26c5d96e50c6989f1ba4cc9e93f)
(br 109
(k 1 1 0x15f)
(br 140
(k 8 22 0x459466181869795344c1f461afa48cc72661864d8b509d29433c22c6393325e5e8c312e27ca395e0dd1364dca39332b6294bd2dc4cc638c51862947b06b1166984bc518d329a57cababa5045b89329e27c2bd4324651cda8dd35c12a5748b09506391689af64f450c831634dc31c5e95f246538639862a626c6b0a725cb303294728a2262cd411224f55d1a62d4a68dd2ec2fa2fa538932b6244a898e2eca08b528e2a6b19331ba9d89d8678a0aa68994f2e256c9b98d16a3754b)
(k 8 23 0x52430ca289d19e9594144c4788117b27c48c619660c3a829592331c35d5f0a5889af62969e88f22c4ec518ce152639471862bcb794e057ade9795b2ca58c4ad3b28251c9faba29231d5329e2a62ba6394132e26c2d95716a4fc4f8a32b21262dc918911362945a8ae9412cca988f13e5852b1232ec738c32be628539a618e1365e9594cc2ba54cc693f15d35c5f4c329e4ec6994b4bca093d1ba27cac93329aa8848caeb2e514a396315d29297895aa657c9994b29e56d3706e95f2eebc8b327635ca88d337a4aca094f15e574a993f26e4cd43))))
(k 7 32 0x949370de57d8b256244dd12a5655d02dd174a54d19e28caa8b112b4f4a28d31022cc16a8b8b722611a578e73144f54b1522ec34cc7047ca518645cb686d0ba4ec898b511a629a24fc6d9491171ce98832a594d289537ab898713a5b46554f2aa44ca28be9822bac89a113d534535172c23451927648c6288b9872e2644ba96d2fa53c68862aba2ec8f93b29a554a59492c244c9ba624ac9f9592822e4bd))))
(br 136
(br 110
(k 7 24 0x2962e22b2a191718554c8b05654d2c266c5894f22ca9af665c5d4618855b44acbd97a22e6b85b88d47c50c9b14b2824a85b89b3144ad3f024c8b2d4cc96d18a5443688130a21461ad22da948b28a5a8662cbf9572c656cba97926e53c5891f27a5a4a09970bd3144aca693b27e4a4a594f574539532da54505)
(br 130
(k 8 37 0x31d5328e2ed3b2d655ca588d2b64f417a4ed191262e86194a1865a8a291230e398e28fa59431d850b72e49493728618e26ea98cf2ce34d6305daba05792a8c98ebd89e9195c4438315191864885b88d27a47ca194b14a18e54a9e18614ea7aa218e574a093d564a68698b70aea3e2c4548952fe50c3993b18e53c6788c90629ac389726e61823c9b9865e9a219e0ca618b926c534a185b8bf95234cb597b352286a6a8a594c296714d53ca893d26e31d3f0af15d30c6286392a52c9b96f312594a989eab6674b48a1a8227a5e9294ac5c523)
(k 7 29 0x14d16a54462c25cb191e8b8af19e27a20c4d8bb1a62d51f0a6a6e9f82da50c6789b2f654d4d335290d318625c9d8d712a23e5a862a2ea0811631c4888714ea995b2962b44e85e96e35cb785ea2e5453d2ea34c294629852b65b4ba89316230c2949716a1848b8732bc548bb19e594294d112a8c82f42f630cbd54ca79952ea17a4288c96a2628b88cae29e88d28e4ecac9292a2504b28951524fc689912d25355d13719a4c52b)))
(br 149
(k 6 24 0xa08d294130c6795311a26c6297b29a34c186ce97b2823749e8bd2921822f45eccf16e2c4b88458b75043c8a9a92c48304aeab2345435149498719a1a69b8d72a24c4738a0aca31ca5955)
(br 159
(k 6 25 0xbb11a30ce89520fac78aeac62741864b8b72f42dd850529591aaa2943292a6a0a28a9e94f15a35c988e7069a0a4f45e94716e2d4a298a3346393708337497955)
(br 102
(k 5 19 0x16a48c738a12a233c204dd28a1c4a18af2d252c4d92f1522f48f93d)
(br 140
(k 8 30 0x478d530c6296f14e2dc28c6b13152c23cbb13d20a9d89ea6e18f554a989b98631e20aa98de1863e84f4c358c4ed512c22b62ca82b4227a98861a822b62f55d0933143146196e48cc70a9881415290ae97a5681aa988a354ca393b20a48c9b030d5d13a694d89234f4b78bb2ca5845c531294302829952ca57418f31cb19022ecb58792ba2dcbd04da7a12e639822a6a89610c318e2ec33cd516f5742ca224af51c2f58523ea082bcbd2ba568354638a329e304ae89d15a34c678b754d3104a8c326e184539892a2304504639022b4791524f4398638fa6543a93b1366292304ecaf5ed2910510252a8a21c0852522044e93b63c498c54149104394a04595329447d6b30c3d830ca52f416e3e9a652c12cbb0a74ec6386d4144e9a20832caa99ae16f28a1865893b176344bd14f4dc414a52c24a4548389aa314b51571ae15ea993723e5bd17)
(k 8 27 0x17a28230c48c710bd28629eb695b5242a46d1ba274cb8419234f4152a091a2d628a524bd2dc738ae8dd0e75b49e976276a68b6aa21ce18629440a9a2345e9a28f85485d92316e53cbd2a21b419e5e9ba2344e867aba534738c35ec2da2c4c48c11125e854aa62826882f56d254514a0a5e246bd891aa252ca1ace1452a25351f061aba5b4d11aa2344e93d34c94a0a1ce48cc504ea0a314b095135a2545d92f0a2972a48a92aa344a08ad1aa63873a62046a82a68ae96e54439cc51465ec638d32462a45e9692964f517))))))))))))
(br 130
(br 99
(br 147
(br 149
(br 94
(k 7 23 0x30ccf1251865653f2e25141462f85b0da214388971594fc548b728e8984b49f13f2bc5b8f215e4fc6d8d246411e9fa3a13d4fca3a360830ee5dc478db1264a8d727430c730308cf564998451865e4a291909527e4cc550d747417c7316eb483e88312a628b793727a51cbc85f2662749d89fa22494b90469671849693d10a4ecae89f12e464234c3082274348b723a4ccc1)
(br 138
(k 8 30 0x1c53311e4b44f9ab0a63548d9bb16209320c478b11aa11e254cb0c12dc4f93b142578578cb06f284698971462dc8e87510616e6293208f05f254a29324f49d94d1063145b08d2c214f1bc3051d314b90ac8a15743023124a9532ee5cd5d584da98532a6746a8b098a2c29e9a508315927ab093212a23458a6608f2bd1909146c564c0a3a3e854d352ee2e45b8972e251c5848d27e464aa8b3a8a305130af1422d63e8cb3361842993d12e2d6c491d35c3044c860af246c8504a95e2445c8214991aaae9660ea29a1fc4ec1f98d0da2141787f11e25c3a8a30452a42a42e9661ec1c85093e25a4c869564b492a12d0a16a561234284b10b11528882cca11522c48891d1241bc1f4a911a5a41385116211a888392e4284b71aa464c3)
(br 103
(k 8 23 0x5489304a9426186997235424a488929860f65c84aa221b48f0954642144743691e3551b0bc98636d130d317c9985082a9723c83d89315f1394cc8e8452e49d04a9191acc103b1b624caf0d32dc27e548222379724e8a11461e48986d0fe4b4073a9e2585b0f61746f05214c8e93d1722824747f07f24caf1621261ec910a92de284c32cc15f5e49512651c2985f27a2cc4f46090a4cc5b91d3442bc12a5796223c4b89112628c3d84a9821824643e87f174254b927a2f642842a3a1424f87108e92615c3f8970be2223d8389020f6519370972c44745885523c1fc1c4af2cc1bcc107f27c9d05327e3042f86908223c5891910a24c888429224749e8db11c21430c95182474d116e4184651d14120c4b5130934cc20c899a254c2e4b7ad62262bd3511351c28c8e9190d24780ad3513e0ec8d9864f48d)
(br 96
(k 7 30 0x50430aa0846a7a282aa94507556430c5ba661864ccd1474b09470afa665151908d2bc4f4605415e44cc2cc9bab22348c94128e584bc98153c03a92628d1d08a12c4b86910a1ec3f9470e217c4748d16e204598db1bc504d714f46c6593a2ba4a854d1915d505391694d4474688d714530d2d12d061234c98e71771d46d8b70e73144e85f44c27aaf8af3164fc3f8b113e30c24c8ca8254cb093928a254bc93525a51d4d)
(br 89
(k 7 20 0x9293f1410b10b14f424cacaba4441b58d0455e42bca91029293a14f1524e86e0e22ba094d715924450961091444990911712e49f94f3142448d9a208cade4f49c9412f29289912e1e43796e04893a2bd2509d474a28692c228e8884e8de13a898d14b4738505472721acc18a2ade134389372261a42bc5193729a4f447ae25844b8851626a82194b2366185acb128e1525c95913225a57881125081142a08b10da164931ce28e5345892535495)
(br 166
(k 8 27 0x284489264e96123228c274b107b1e4238cb04e92e5b9391252821623d83d98a1446a9572ce4ec4445f1421aa4648d2d60ee378e71af2dcaf0a0abe9e82bc6d0f63f81ae2443f9264e8b11a6cf85c94105caf24d4509594945489105f2bc9f05ca8213e24d251aa0da8e899ae224a3e87f2b2061445470af2b2a29610af142514b09111252c4a08cb464266b887f15e9eafe0e62be4b89f1962843f8c53441112f227caf23a15e5cb1632ca98e726e5854f11112228447541088af292a5a1a62e45894f25a1ec24a4a87f2f2579861994453f)
(k 7 19 0x912264a89316e2643a88d27a474348850a31f44b4d70a90cb2646b9110a64e84e87d24a5c84c8d11aa284378a31e435420c478509465893d1ce0991a215e9288896217237ade10cd59830fe3145493e07d24a3598322244c6296e08f1fc2c46b1252e4a78431ec4942bc6b8b9146a095d05d44c1c4d151c6da7e09696228c5c8b725c8d8af1792341c47b179474234588b74f44dc6b1371145bcd50d34ccc3)))))))
(br 109
(k 1 0 0x0)
(br 137
(br 141
(k 7 22 0xa701d4954b4b88851aa6797712d26a8a867b2611a2f8a9afa2644dcb324a2a62ec4985f1f44d4515152964dc7388332234434e9ab4222a5e5bd141296bb8b887d61454cbcad229ec992514125ea8ada2525f45d9592a24e44193518252c9bace1aa33c4987f0d610c2f87d30620c6093a2a65e8a883697a33cb986b1062ec5447d33a2b24d56d1a24953f0e713229c3e8bd13f1661948cb5e24aa58cf29e45547)
(br 101
(k 6 18 0x2cc274cda5e2dc6a88d31e1a229d230871661f54f04c92e478c48c49aa578b695910a3146a8a91672c4308693222e4c09710aca5a3e91928a8a82c54107929cc1)
(br 93
(k 7 18 0x910c5122968968b32545084390a0991469f89316e1bc628fa0ae6184789326e33c9a85987951ca5867a52544428da1622646297a29c0ae0ea3688f0ba4a8b710a4b86185853f2965a4aba5a645150c30fa25cb906f26e4b45c9611a21dc628a71421e4731790da2f523)
(k 8 25 0x30412e298c8951194cf1395bc33cd12ae1062f8b48de2e2a78b79631a253cb312d45473814660a6a6344e9772a60e663ca78b09512aa494b694f2e22ee5c5d31712f2d08d60e6c589d33c54c2da2a19e0a71ac3423693533cd791130a264a2a9e182b497713aae81ac478411060e6c599e0fa8a96313a2643b0c78e6a386797f31e57839ace05f4b48aaf60d60daa899935629eb18a798223c24caf1a727454525093264538a9a8e5985ca4611117f5646a92d282a78d124a5ec91891a8e9f8ae8d992912d344a39a72a22146a99333c5757715d5a453c3113548c2a2d3a7e16255c5396b10a1ccc492328e0c4a29692f25c4aa96145448cae93a18653c5385e8b12826789d1ce2babb8b5a8e1a2d382ccc34fc9198227e5ed5312d4b))))
(br 155
(br 141
(k 7 19 0x2aa222b889fafa2826099d0d148c35cbd1514945153523a2f296861841a464fcc787f0d123c48cb31234ec344cf0b6af239c6786d17a2653509fb7a5fc67ad62b2a783455927e92853d23464a08aca721254fca79aa4b53d)
(br 101
(k 6 14 0x9927c5890e24a2ba8c9ae232398b18d748c1a2609930a748d4f26616e16b1b4b8a9a5cc2c5232ce57c464c1266b784b97224a10ea78d12cc2e43f97123229c688438da35c8f)
(br 93
(k 7 24 0x1a2644504c8a4a54c9987926a27ab88aba5225a8889693f534b084b5730862c69e9334e419e2cc4b88731e3f93531660ca693b26652cb39530d25c55104b9322f45c86f29c544a99634642dc344b317a33c2f4a748c39c9187906523a5848c92d17a678531cc26a9f9713165349d9532f2584a8829a220da2dd1912e1729193e2ba1b44f4b314e63ca997126a5348885e89511e1b4772c24641dc7313e1e46b)
(k 8 24 0x2224a53f092aa255cb69592d65e4a2a962d69e8889a227e52d5d035a22d7837ab5a7e11e2cc4fccf53c538469a22bad59413165e51d02c55d2524746b5dc1ccc9a322c24748c8d111e35c3b8b32c627ade9912724b81ac9729e4e4b19bd3260ecafa6611919e53c6b14f64c999af54c14f3026acc893932e5756b0ee54c275332c24f48c8d6232495511110ee60cc589f322544a9a5a18668a9a0c09421d44ea3a2044b8a72a262c4f97926616e2c44094511a4655d06f2be498bd12a4d4c106193eb392309193d6646091d0a746494853b46186a894124a13e6899709a94e20c5f0831ce2a4b18d118623c7f09960435c4b16f2cc3592d06b54c57d771295753b))))
(br 140
(br 179
(k 8 26 0x3546f18624c30c4e90627c3b861033c932cc9111b344998a58fa25c918731765fc2728d85e88a9aa2c46789f13d18629ab69291757d0815142f4588be2362a84e57b4742764091b0f2544a08d119e0d93309f4444b88891b28a34ca68c30faa584e8d215f0f63544a8530ae2cc0995e0fc978cf13e2144b9260be2cd8f01d9154ec4e871102234a68b119e25c9111523a5d84ec91236918304618cf0ec1e47b12e20c20cd32a21c47329c3042f6bc94e48ca791b0c14a44788da2a54414c23c7b60c46d9712e31e09f4eda124630d4b08a94124c688c33062d82c54d0a13049289d2225783785b1a663c888975bc1ec0d23793a25c8d8c32ccd7048c3b28230cb319e1ec5d8d111a2743e9332fe16c87)
(k 8 25 0x14b18627cbe8619734ec63d2529e3164b8a6a22254bb85b19ea99150a98c151c5046890229a54836a2225ccb0a38bc941222bd8d154c438c323a1aa658429ae4f4b316924c25d7f16e08aafec794f23a55ca696114b6cc8896f2a65f439ca5a8e1aea285b54b50458d3914764434d330c112a284454a295e27492857966658a28508cb24a544bb8cf2fa5358f3060af32ca094d1061bdb317b2fa3d8a7858996a98658d728224cbb92529a2cc67a8e444a757424a32c6d26630c8e8bd0fa5fc5391529a25cbb1450cf2f657d473ae5dce29b315f1ae3445db1e30463d733422a68888309f19ec2859a4a62cbf89346c1ae9e8870fa47523))
(br 146
(br 107
(k 7 19 0x13a1fca98a5a9e59859a7a27acb85892e13d2cc851414d44ecc309d92a6884289d2965453f04996229c6884a9864fc6b14727e30c58a3609d2c461885126126368fa1620aa4fccc8a71024e857b2e15e2087509d1f44f4971862549a84287d13a474b90772f6a68f617227a588a126a254a98d113d5bc358c314e4ec8d93e2ba0ee27e9ead2276889670e25441b54f07662cbd)
(k 8 23 0xb7834d6f4fca891b23c5455d29a54ca39331514bd4f099a9ebd93b07b2ec4b4a082992f26a9e99111d2c44f53909d54c30c57a223624893f1390b9122a994d2baa3819414c910f25044ecaf5cc6054f2d6b784bcb3a9646caf95329a5b49eaa22da5348e8b5ade17cd10bb0bb1bc2553b0ee29e6887b07b14c33d1b2a2438e72cc16c18c539764b80a63d86b266296b585b04e1668d8a10b3314264756743e95117a4ec4449520c5741695754b53cbd93514b5f44f5992760f653c539112a21f4cd9770be33d6f09e9352ccb189f10e5fc3e97b2b220c49a360ba5d815e21caa94f14e565732ccaea8e177575790c365ca68971fc08e2c4969512b2598d51062dc2546d11e12a4c85cc508bb11e1049a8b916e1985b3364383693e10a2f8c087a13d2cd1d0871fc64c7307f25c2a4a687f12a54c4e4772e653c7d09f344cb))
(br 169
(k 1 0 0x0)
(br 136
(k 1 0 0x0)
(br 158
(br 101
(k 6 18 0x53c2c42993e4cc9785b89e4541f88f171574564b895e1475756106b929265350b13440f225ca725a614214d1304304b0af617126629d671331aade84baf625e4cdab09d252cc9b10b130469a3a2ce56541)
(k 8 21 0x4d48d85093522a1231ec50857a3624627c5e9820e2a89411a21236944e85c98225ca69411a28e83051b24418f214c112e534c359ca71152362d88e8d61222f6a7aba0d619e8d9154fc2b220cbd93f2c651d1b296296a086b11b69cae829c9d0a72144c8d18592be2c4d50b930ca895d2fe5047393553c1a48e9a235e5ac1bd732c65753911b08d8de5c8b71aa6d443a4611b5cc618d508557c739234ecb313b13f14e2c459a3628ec288d93f2e4b18598b60b32649d11b1ac17c7d13527e27e598f62d64b89f96753418259d5927e1b4a5896ac227e3e8469628a89d94b0c35a55d0c127e23a4197a16725e17c588b398f27cb891b29ccb8b4a9e51c3f93f48cd7097a361325984c9aa236bf8b117a2e4bb))
(k 1 0 0x0))))))))))
(br 141
(br 107
(br 105
(k 7 19 0xc620ca708d0f621c9c89d0ee20c4a8c12c429cc307b0ee5588f088923122274b1068a7e4a85898227a5388f17c21c2749f0a73046d1412bc0b621c13e3e94623c558c353c97a2a28230c3782f14e51c1ed4f15e144918c12e41a24fc9e96b2225886f1562463b88311e29e5783d88d18418ca70864ac99)
(k 8 21 0x2143044f81f43690627cb113928c538ab54428c4f0a70c12347b0ab0fe55c41855a5e28e9fa4605ea9248c9b8d6a4a30a2f88d1820c12156d085344292ada5aa88e2296304618a70fa4b43b87a2521ec378289824446114b2549584a82849b8a317a62c2b96730457a964e45e49ea5e2644fd2314b2ac4ac7b14151d350c12f202f29c1f4b110614c234c308d56c60ada55427e46a2627a95a2a13a2ac4e53506d26ab689fa2a474b316d1230da17c3587b10623c6703b1352f4bd9710851b455915061a2a6548d14f64cc0b3651c59c1eca71f42352b13954c1f4cd93a13a4bca38af2cc282bf88f61519))
(br 137
(br 115
(k 1 0 0x0)
(br 103
(k 8 26 0xa595314b51cb198f2b25149c89cafa11a4ac4714f5dc4657317561c3f91d1193445052d0a7a52a4807d2154f33624c46a922ec4e95325aa88a89b613911aa8a7e25629e3361f52d1a2494a2853d2564c4b5911932f4a912b4a44b55162461cb98508a088aaa62a68e9932225c4a928a4fc4fd511295cc4b4d112d36c54d190774ad4f14f5dd7b0bb0da5e4b58b33126bcb989325a344a0a6a0b994e509772c664c3a849afa344a895327e51c1989a93f30c5da5e11a0a1544a48932145d46b44b56535e6058925e204c185d346664c79112ee5c4a888e9594fca90a4adaa385944ea8a38895a322329c85e9b64d537)
(k 8 22 0x4bc4bc9512f3143151d30a18aad84dcc117656cc29772a64388e88ea6eb386092f2744bcb90ada5e1fc619aa0fe30c9a8519a24682cc9126a1fc52d6d10ea3851c4c8832924d445887186296b69661662f91d0c5184af0af2f43e82348c94e28abc86512f16c1b58f15e66c8e8465392da2e6a997528a23294959173314198b4a92a785786f1865f4ac94928a4d4ab10652c21d6b1354b51511917b2a65651525a514a095117617cbf8832964dca4aae24a1522b2a89111b66745ca822821b48d28a2b65046da3a23a2157d12523a22262b920da314610772a22e44a9650fa5d851c6d8b11b4468c32ca5ed870a08da444408ab11a474d10db296608be95115b204bd8b90bb30c6da722f630cb692f2c28a85b46d22a9a8a89472ca56c9b8b112a1bc5d8478fa2ac518b92f53f)))
(br 155
(k 8 31 0x9eab233c2349c867a7ea78d6a763322344f5352be344be8bd304a282f4cf2da20cbe93b2a4634629661fc8c95125a1b41746044f4d114214445887146524af88f172264218950eaac9b10ce3543e89aa5a10a9981dcc131e4689a8b90612f40b6b591a1fc5899e0b94fcbb0cf44452c5d8670a28c83045891113259c8513f4d4b295f2322549696605388d33d4f16d2a22da928da4b49a9192562325e9526181f45dd5f33cc799932648c9f94b0a92445256d17a634408595452ea604a5ae20932ee2cccba56ad81dca92ec17a958b112252c5392d32e53cb68da18953c4096d17648ccba6611a6085e4b594132652ca2981524ac8c62566d8a494f4e44ad6707d3442f26894f2822f2a48db2564b4c51491822cc9c8bd1422c4b886d28236c918cf4f51d)
(br 115
(k 1 0 0x0)
(br 149
(k 8 22 0xa0b1a4949a8c318d272a285ea5e6b44892d0da4544682e4cf26651c5088f08b06f2e48891a464a48a91a21163687d1862322a46294712518a264b388b28a4646191e1b4bd034c4e87b2bccf11e3146895b0d624438a5a06985123236c4787b1823b88d2bc0de468db2b25c4a29572e4688c55e4684579474bd4f0a3a9e5242549292f1224d4cf25220c458c318a2e43691510a598514b926a9e8a09770d613a0ee6243049315957c6899ea7815e47926978508db2b2604b393324a264558c51a22c440af213e2bc831591265984781accf1a628c459721a4688679822cc62967106c584949d1a2524308db3022145492215f1724e88d17c24468967302618624b35ad1d)
(br 89
(k 7 21 0xad8d124645457a7e27e9e88532e8e821c344a930212a579292caa496711d4fc4fd3d054a4a4e88e93f3142bc618992528a8a88d2a785495113a3454508aada1254fd1d27a4b53b0a49734fc4a96716224c979720854fca29254d41bc4f4b912d4ec428d126a51547095106444a384e85789d354438ab16222c9c8bb59c5b4410be13a3489108b3149a8d12b621519)
(br 65
(k 2 2 0xa2915)
(br 53
(k 6 20 0x2a40b9494a933c6286d06f4542a5452be4ec5252f1163443f828c2e4d333c6d87f18a3449d87b29c60a9e5448c935)
(br 97
(k 6 22 0xd52b2a485ea7e4549693d11a2a41bc0966791e14c2796310e0cc2d8ab296b5837aa61523d8a9a324bc2bc096234a999e1a62994e0d43692527e0cf29c2d8ab56c29c9f8be2b23d8ba59c4f4c1222a7935)
(br 47
(k 6 23 0x26419e22c8d2a214c3f8c512211a51d152ce2746094e36c34d3f53c9a8a386794ead8a48adaf218c9d89d2ce4d55723221c5d8ab)
(k 8 31 0x33c5088e8d12c25cc8ca5e4ec1465ccad9255b45786792f15e538508da19e298509b60deaf87f0f222c57d5108d05311667a7e14e628538a888f2ee578871b627ab389c8af18a0b6439612a21c53f0a711a1c4408a32ce2c43a89d2e4d313f1b633c3a8d514618a5e9471622142da478d32e4b391512a2347b0d3009333c8f524b92a434d3d0da44423c3c9b611eb388e8d34fc45867abe14ea88478f627e2a44c8a33144714715f18a34d1d19468822ab6822ccf27e5796310e07f15267a3aa482c4d327e0f6469514f45244986f4bc28e699772a257c9c94b4944f423ccf07914c929510cf22c439771a228d8b0750cf2a42e4d32a23143f8db2ce4fc438a35cc7713d15129c29c8d1a452c6793324a1bcbd9b331e444698539268c8548a72322c4314af0a71468a893244126a38d308e54c888a31494fc5258b4ec5586787125e36d2353c2748e8cf12a2f4c1)))))))))))
(br 138
(br 151
(k 8 25 0x15d1aa2baaf8314af0d32e44e55f0c55ec930d351c585230c0a9e2f2b89992ba284b092b27e9e85ecafa9ea2851d3d264254a2895a3a21cb097b27e3f82c2b989928a54c629671665e4af93b5756d17d30c35c5853d28a9a86191d2a43222f6b89813662bcbc9a72b63049c947246a7861d4f54c06f5f54f246d28bda8a3429a85ec6595b34655c8d28a5556117b2da28a14d355bc4b4ae93b6245845ec8d25226a9c91d14f48ca3a5626a5ed3f44c0d363cc51321a65892d27e57c508c1246998c58b384894e4f4555811a61acbda7632c9a95b2ee2ce2d22daaa897156538b498630e9ca2614253cd706192a51c4292930235cad99d2269580e88b0899222c42bc7d28429dbd0b16641046f0af57c2bcc317d34c9984d5132ce704a9322ae856cc313d29cb793b0c35342048b1354cc1744130444c3e83e8af204b0855a9a4f4699331131a62ecbd9531529d89f31519)
(br 159
(br 137
(k 7 25 0x23a5c4c096528a5f4a9959172a785ca6a1352ca5654f172625610b702b8772843689914f5b4c494515d565351591722c4a90871f4a48b882f4744b5a330c4d47105f4c3194b317b16d30c850821325b4c48633465f43888b16e2caae91d14c2848e97130a6245888b0fa5845b48f35430c2a57b4ac624355391394ac9698a1562dd23)
(k 8 32 0x53412a508b1312604609392522349d91129e584c318134c3485b0d329e634ab93d23a5c86d8993141fc61947266564488b31325b8698c316e475450971460d353c5483e94225c9e9725141f5890b75ec53d9f0b918a2a5770c5244474b32661224cb769598f069a9e1943b97b2be6749c98d2fa5145493d2b2388872da4d4276b3859a9e4d499a4614d04a91a4589c89f3141eca913b34c4746f1594ccb086255d116a284a9452723889d9327445984687727255cb78d52d6584a2a9e958b591116e2ac2d8871526182cd1d4f4b69352bc186a28459665ec4388d26a5b4a7ae604455d57c9f2da2ba51cb68c32225898f16621c558aea7a4d4d7))
(br 163
(k 8 25 0x604af11ea79bb29620c9d8cf2aa57ca28a68534d32c2276af9532525bd4f14f4b41f432cb11566b89694d4cc5955915d27635d7b0a9a9e2653517717254cc510a2be29e699aa0b95345b9355152b05ca922eca58c11064b49db1e09995f2c21f4af2e6a793b2fa276b689d8c1514ad9394642646b966172126959192b25dcc692d1aa2652312b13253d3d0a295e17719c465570aa14f2bd6f18712b5757f28a4e5291191192bca915d1194ad9912b52c5756b16d5d407d2bc8d2725b8c3a4615d6b53508530513)
(k 8 28 0x8b12a26a12229a56c6597f0b091a634c297254d3508f4cc35c5c9a61165886b8fa15e042619522dc1ae588cb2b25e4598911422a51d1491a632cab53c9e8498c306b89a4744994d30223c56d8708f584aa95353c15e6bad617b22cb1046a72b38a595215e5b8d391d4cd5f0d9867a6a2ac5ba9ea2a560b28b726a6252d2ce664ba97110a13553c55182a585b9190c34d48ea5611a4595b2a689853ca68a32924f4b98d31570fe56d5f14f2c48ca569d810a5988d04f9ae2ccb910e28c2cca9162162698ab11d22c898b753c99a461392844587b25221c4acaf12923c3894530e4f4998d335457c2e49a8a90a91ac468aea3211a3d89a9ae2ce65a9e2be44d5b08b54c1fc4f91118222c9688f15e5fcb78c32ba2553b29c4c8c5))))
(br 150
(br 137
(br 115
(k 1 0 0x0)
(br 159
(k 8 23 0x5b42a48e9572ea574979532faad85055b116344348d711c4bd830692b21f44898315e444c509d25c344b09592969a830cba9414d4b191d0fa49456cb72ee5f5390975ec2a45d8b718622c1f4bd12e2c4314b31ae2bc5124668c614564a59a216e5092f169494589c918f2ae2356d0b7584584a0a720688be62afa141315111bd2726d89c8bb48d6506288d11620c28dc32e6cb8d3a6a2c22a4b9a9e3329586198248c2cd4b0b332ebd9114ec16e4685755922254854911314575350c5494a0b1207130c61c9191a16d2bc7f1aa27443857911314d19450298ab1b62859b244928688fa2ba5884a88f106142598ac9a248c285250a14e49a8b11b624a1b5112a45b4928bd24612248cbd94526e2f53525c0faac94925e6249c8cf12e1548888f091614588a113b2a43152518f30c244d52c25d84a88d13a1f4a49a324a5642f87f35d6f)
(br 171
(k 5 19 0x12e12312a2f49c8bb524ae9731232a52f14b304628aea9e5fc2f92b26e2ba5b8db)
(br 145
(k 5 18 0x67848ade32cbd8bb1ae25e929652b24e4c296b16f52cbb8db16e26a9593b)
(k 8 33 0x2a25a49c81514a49aa96296c68d53065954f09536c1ad532d22744199e2f695825e5d44a935149574b08bdaa62969584a9b6678c114b0ac278a89352f636c55a72a7ab62ec524a99590954d419e9aada17c1adaf106152a592b054ad65f4c799930a4ac8895d1b64d465b121af0af256a58a71b62eccf34e32c41af61a238ade094a9621c52d6f176274cf18217652d512c636ca992b106bb8508a90e22744d48d25c156a78d11871bcc5060b0e9d825c9a91a5ccd70174b29752fe1b43999125e32c558b31594ac4e93b284a912f2c4b09392524442b2a5aa21861f4710b994f1f4b70cf36c1162c4bf89519e47461aba2dcc10a7982628594cf29ea98a78cf3164ec4454b17625ca28c52a61a44c96b4d40fa0fa8e96d35e2cc60aba2fe4c8b294f5ac9a92f2a6b18cb88e982314a28a48c537a5146593b254a9965135544264b334405a5dc5454b12e5fd5d1b64aca295367d37)))))
(br 154
(k 5 16 0xbf937282304508cb17a154b1945252564ad82f54f5249796d)
(br 145
(k 6 28 0x3b8a791a5acba969356a499f14b0d32ad5714f274d72c64cc56ca892b25265cb59332c656492af60bd5253d10e3145b8a912525251499a7e25667895a8e23a9c96f1b64ec5d973)
(br 148
(k 6 27 0x1ae5acbd87d2ca5045d9392b2514a589513a2bc5989b8b3314738cf16e0d12eca79452f652c9c8d315e35d3f28e2a69d9852a25ccb093d)
(br 136
(k 6 24 0x59834c6189518a5ecafa562cc5bc619069f8bb0e625c0fe4a9ae186ca86199e5cc538a699629e438a7ac612b2a4a8a6e5b451d45)
(k 8 35 0x4ac56426eac8910afaf2644bd9892b256c6aa92958479a60f6628730d15b42754116f122c296925e26e53939474344870d151407a4cd1d18a30c3889527257830c4749d4ac4a96d2c6544688872cc4ac979962d212b152478a10a95647d0a93545582dd492f25f4b687b2b2644b49862f49283d933254284c102a53f4ccc503d1a43146196611629247895a4a578ac86da6e438ad8c129c505450c11cc2cc4f2a226e9c8cb08e8a929aa487b15b4e4204b128a29257849aa250460a5ea78524aea9e5649bae65842b261a7a2d2056c915a4508ada822d6619454aca58bb4fc538cb18255c9b8a09a229a9997927a544ac9614ec7385994d0f6314508d12da58cbc95125e29c418db19652c5d9392e625cad93f26e4ed4709508d14d1b430c9708d1ed2b1490fe5e892ada13a9e82f55f4dc598699372726096109d544d7))))))
(br 153
(br 142
(br 115
(k 1 0 0x0)
(br 155
(k 8 18 0x2ce17611a478ab4fca98730a71b4234cf14f11e548ae8508a7244a08c52a61acb18ab4642dc5e8b127e1a4398ab08e0fa5484891a4b817c971294fc67854ab2618274b729e12654857cb8b12b2824ccf4642a44e8ba29a398ab18a9584fc9111a1b43a8cf1622ac4189c86196e1d4539192845e86930414e628a917648c314db16229eb682188d13a23c498a912e5b84f0c4a56504cf1b129a4e53d2e448c0fa4792e658478574a0a7e52c608cf246468ab17619e5394519668860855906214478bb0e648c6593934a162289530b71b453c91a3211e5489708d33c87)
(k 8 34 0x5b8be23c62a56256678afa4a356cb82852b18a2dca995f2ae5ac458ab06117c534679292a6565251824f4a59392bc618d10e64ecb698b2b62cec78adb4a5e42c434cdb11a5e4af94b15918204593a17c5187d33c9499730e56c3586d156694b7102284bd9792be344628db4ac538b4a5e4e42dc9fa7a48d4f069a7ab189e9960f630429c469230f6678d12a64ac4ac5f08f2dc2dcc30d658c418971968c8c783da7e17c8c8ab12e304ab96724633c87)))
(br 145
(k 4 12 0x5bc33ca59491524a54f2f619e9a8db1355149d93f)
(k 8 25 0x5e8a3a9a39d2b25e156538a99b65442ad3727252d4f0c31ce4fc97824c52ca7244588a11a229a9a95127a5b42e4b753c53c4988f14e14b2bc738d11ec63d3d0bda9eb688726e2dd192d62eccf051caf29c9b92f0b71ac4e98224a1861625ca6e4bd6303d8e72da9293720c06f1264d48c959494a38b92524e4a88bd27aa78c14ec53c5c89e982658ac8b1a6e32cbf92e12b4fc24a5498650433d351a626e4695109d4a424a678e609d26eac92e3144ac5d8b70b133d470c512b2749e9631a430c4e8cf2a22144689f98a4884fd3712e1ec8709f89fa9e172678d31864d44693d4acaf0a599e538a78af4642e4cb2768886783d82a4c31a66784acc34fc498db156a7861d3f4ec63d1912e26a34d632ae26a6089b94d2ae418e70b132d5b14b30e2566984a98258c3595f10e23c6589718656ca48d127a0bd2ba524b896b2b261a6e4ec7394d27e4bd45)))
(br 137
(br 140
(k 7 20 0x29cb326e2b6a7856d5d27659ca098239c55432c53aae4ec5e54f2a21aea98539a156c474c32c617aa086b8fa9785bc5455d4bca38e72bc614305a11ce958a39372b625c53d5d2dc12e588bd16e24c958af1ce478408a592623aa08c7a6e39c16d470af2dcbe8bb33c2444bca39822842a4bd1ce9a855c8b3b672cdd98b2b65d4bb8cb2c64eca5892a8e514ca87f2564dd23)
(br 154
(k 6 25 0xc38358773052f2a264c9493b29625ead85794b1566b85f0489862dc6d0de0cf4acb32d625e33ca732e61457454cb0a5e25e5e963116a78b0a7e0bb4bcb195130a5a49f897916be829c8d1ae9186789faa2928e7)
(k 8 31 0xa98b70a0ab606f53c598a0a562e245b2e5543556517b61ca987718632ec7855afa1972dc2f42f98a928c2aba28233ca9ae636d3f07729eab89581a15dd2b2dc459572c654cc797d37652d3f2de9b81766793b18623cb724a55c578a9af6d28adac2296314c291d11a4eca99672ae5bcbda5235c738628cf51c2d22f25486d2de634be9932b6bd8bd0fa126678c328e4fd2f0bd16e3146799534a5e4ab92f1ae4dcb088d2d69189f822c8d1ce4fcc50ea6b43158528e254538cf10a2f4c10b7a8e2f451d2f12f11c9f9590c617a4bd231b619e5b8c689131430aa396b1b6a98238cf29e5ac8d03ea5ebe82ad5d09daba5996b0b9abab198d15b5ec4b9712ae48ca9a5213f1ce4dd8d29254d4b09d11a4fc678db2bd51)))
(br 174
(k 7 26 0xa71ae1f5192e62fa618ab176554959a116e5146d94926a1669295912f23a56cb09751824f4629512aa6846d95924a65c5ba6e2b25c96b15b18255c9aa7615ea38e702dd2b57c558bb30636cb58d326e51cbe9532c24f4a79632b25449aa7e0b149529)
(k 8 30 0x12b0b317b53493122594c78c32b6515190775f4b59590af49424aa791d31e58cac99e156a398508c8b4902326be96f2c233cc6973256978b7ab615ea39412d6494acaa626e5c814e8c9414bc1e89530a2f4b19750be1b4a395931414f54c54ccb1765ccad9451724ad2f11d314b09852d65653d1b612f17a33cc0a9e30c6cc8d091314a295731e36cba96b2c651c9ba9213d2e4b713b29ea88a7848a5e9a8e706352533a5c4ba9552caa094d10e20c4953b2a65849b8c331e36cbe9472c65645acd711a5449aa7e0b32bc274b916235c6193b23a6b4468bdae25449a8a74a44f44dc4fcb79251a69ea3a27ec29510a75848c8afae64d45dd2b13d5e452495a762b216365d3f1264dc4649f2e227e9588d2d64d4d715965435c8e92b29214e9baae1762e4b093527a9785392f51523))))))))
(br 104
(br 115
(k 1 0 0x0)
(br 147
(br 107
(br 141
(br 94
(k 7 19 0xe229e4bc9194e2549296f1624fc4785c47333c33c6098614e4c8b194a13608eae2609532565bc8f8492223992527e2466793e0f22044c92f0ee2240f2a88ae0cc27c492ce194b304190a1943e88112b26c3f84d91e19e3988d1112c42951d12a2d8a0841962a38b789eaa247c979472a64fd3b)
(k 8 32 0x468890e6674488c113e1061cc4689a9a64ac2c49927e9e9b104496d234538b31110b4a30671664d89e84f982ac98502343b20c248b129e684a39530ce4bc8f854cb31bc1699d31633c3049b03b29c2c4d30b317419c99294328a988d1d41cc8f0cf24626c7d1230c12944a4b34742346792526a4a8608b3135284519234b41b4468968991066843053d29c5051d2221123e87509110629c5189918d19458c8f13d47ca50a510a28c978732c40ce1d9666182349f8b36dc4183f8b314629ca3836aa611a1692f13f23c4494a0fe13e598ba0a520c7d1231cc1454506d13e3a852ad211a2542b87d0e6444b113d28a634d48a124a1d42948f05ace828d2314a514a394125e2245986d0ce25e58b1618213e959234b4b5))
(br 149
(k 7 17 0x13f0b551424c6186d28a2f4514a50732841cc2b93f0da5a92a2cc3051923a23a146a6811d6f5044a9352aa564488bca5a5844b416d872de294aca222822cd3f4dc2829b8b4aa617aa28a39114fc39a2612d54c2544ca8a4648891d34c5bc9b8cf11d4fd2513f1254dd3d)
(br 77
(k 7 31 0x12912d132244ac97f26a294368b70a50574fd2910a5ec3a8a127612a5fd5d12d0751f096a529182b8b5674aa8ac9294f41e44bc3d5142344295d0c154c598a54642045347319e2944b8c31f44b4255290795744093d12429c4188116e4b4339631672542d4492765e8304bc8b30da8c9510ce0e29496327e254b094325ab68a18c127a5148f88f97a2cd1d04b97a51d2512528a6648f)
(k 8 34 0x31a949812f227acc92d2325342cca72ba252574a691d16c4a58b2da0e6a98aca4a1634a44784513e554a798f2f247c8c96f16f23e9f8252a592d336304ca98b2bebf96928255ca79792c6574df9512da5bc3b9254f41029f8e21294f43396627e2d6b088caa647d4d1194bc6b0608a59415e49e8a5a4651cbd07a2463e86717134c252b8a3a1d45b55114b54ca1850d195349693f23ea284f8409664b43c93f129474a98c14dc26e348c325e27ca79552a62e62248f96116a23c4f847d6b53c23d551ac2f2a5ada296a69230a5a525a46095d142544b69374f5350a29824d4a998725a53c8e92527ebd85855d1354f41b52503e93e5b4aa91951423a6086511e1b53703b06347c23c6b54c12a28c419024b57b16f06b28c59b2628616e8f86b2244dd2308f2fe5ccb69592c22f4a89551864a459a7e9d86784792e2d4c196f1a615d67))))
(br 103
(br 94
(k 8 25 0xb322616626e24a8d9611894f4a294a348478be0962cca718b50428c5986d114498570b34bc29c8d16227c1242faf62965b852ace13f2365292d4ac1f4bb0832962ec9797128647c599251625ec8c8a715946d1d0b118228c05e4b92a0a41243b10a1462048d14e12623689aa228a5b8248b62cc1844a8e211a2f854c810e6928b39610475443f9732564949f906167494a791e4d812c8d93f0e6518a994e2cc4dca28b125a1e453906296278958ce0e62d84187927c1257b2ce0ae2564792e13e2c4bb1250fe554b09450c2254a192b2f24f4998a72ce5ec4f88326cc3)
(br 142
(k 7 24 0x5712912930492830d2912423d372941f4418ca27e304750a7a6e47c294cb2dc32d450c10f25385b94b2a40a34a4a50ce4b43a9621965996f159332694c092d28a5e45487d30a5eccb98b3221c45895324a1252957314e8d823d3f2a65e46589316e1e4968c14aca08bb)
(br 82
(k 8 20 0x24a2668f83b2d628c574b11662dc0da35823c9732ca28a3023962234830cb0ec2cd8b1672dc258862461372044792952ca295f4fc4a57b12926c5bd2b08114620c328c33165ac1389e8e61361b8a914e13652cb713f67420ccb13d4ac550a306d2cc588270e662c328a746c2148d8539130d64fcc311b10250c5488f06d1bc519452cc418cb91b4ac4a85890e256a68b719c44c1cd552c21fcac836a6e23e1969ba7a1024ac6f2a211a8d8a112b2aa1b4651892ae50cbb92f08230c64d6d23657529097514c1)
(k 8 28 0x8714613e6189311208f28c50875102488791821422e8ae86d29c26a5d87516d504888b12a423c9ba560a724423c5098616c328b146c4f48d86d1421143a8a911e32c9b0730b70969829499926c38848a6e26ea5841ade1024a4b10b132c26c870a3102a985891e0a20ca588910da23c28c7346c28ca709127c46c659532a42a426d1b11e2c4c301c88128c498d246858829d3d18248a8a0a12044ad3707d2c45489a986a6826cbb09b4b4a79370e21543388f145194a592b0bb32c4987923628c0b40c9822ba154478a30da304a10c11424ac2289b1064882eca1174378518552341745886f14221ca70b112e54894828c5723c548730a61b4998cb12911a4d8b11671425385484796227c5386f1364d44692e07f4fc8330c950651221745488f28a2c4b3))))
(br 91
(br 148
(k 8 17 0x9902fa7627e4d88f13720c8d08129c53c4ba2622612e1793b16352c6185b0a734c50c8990627e475372941424fc7f22226c608972322764448c9465984749913e30cbb94314e5d8478b195125c5891313653c9687d1761fc5999611927e4dd8d0ea314d295128a5643e89b8c550c4fd2d226918c692d2ba104ac96d28a474a08971322c44388f166498bb83986d25a12420d3f2c4d68c508315ca084188d0ae4cc971670ac0ea5293e24c2343a857304b5)
(br 155
(k 7 19 0x9a963112154968a892514d4d4a788ca7a44c8e89304b4cd4b1612ee5049fad6226294bd088a964cca891923ec98a5ace26a60827c2951d2964182f022af2618bb94f28a8988992614a4b4619661225144fca511a2d4bc96125a9e847a66958448ac8bd2f21d436899474a08970bd44c548a116230c5a9760a89225d852a6a44d23043a9a30c544b182b294918bb0f22cccb)
(k 8 32 0x47c6292327c658752da4b42a85d0da21c5e84ad1d12209f5bc9594a0cca585296632c4d91e0de504450910399366243a96d16a32d6115c1992948f19407f10655491ac25b4c391924a544a523a588658a7023a8f8b110621cc194f0d66995113619c26ca729611d20c3b93d10e26cc107332c4456d29412e8e97a4b42d45717c2da5e95510ea083a8bd11427e2f923194a18438f208a1d493514136584a89cd36662c51473504548a110e2443a8a516a2c51309716f58c9587d286464898c108a1e415986020d2b196b09130f230458541113244812665441a625636933146528790ee26c5853f1821229694116330c438712268f869a3a4648d)))
(br 50
(k 1 0 0x0)
(br 83
(br 105
(k 7 28 0xb7a3248c5440913049f34a25c5288731e09b27d1909b4bc5ad4559c59ccb046c8159d7314f0ec515434f48e92d068d29464a791d57457453d435340295234f49f25e32ca794159d611231234a5350a691d27c4486f236a9852abe0c52948f0810da0950c31743c94527c2685510a10a9e9470da608cb23a2d44689912e2c4266a694a8f81794f13b27c2ec6589f13229632ca523c2245723625d25)
(k 8 25 0x488f23423785498a4f83f97a09e5991309b25c27c8f04085d23a5982b0d626c3687311227c8706724c418b10c111b1cc1a146ca19692f43b06f07625860b0a1821cc6d09f5dc15c9506323a5089709b9124784f93711ea68b683797a4bc4787211e0ecb30428de25d2911f24a4b49995d2521364b94d444176a686712a26c8d89f17a2643c98a6181664f9765a810a5983791d11e3269b8191fd1b18226e1221ac4dd1b6c47300ee3f8a12a61ac59986244438856c44093b0562583fb2e0565a85f12625c4d94a08f5a446c7f12e4681b44294a24c25d2d0ee12a1b4790990ae898448c323418252a3a1623f83993648c23e4b92f11e27c9d87f1324945088520459810a618e617c5291d11a48c5990e0ba4744b8732eccb))
(k 7 22 0x3c8912249488d8c517c304a105f124659110e628c304871522945888d08d94623623c6f0e626e1e45b0a928446c6297632cc316a37a46cd295d0f22142b88125a1dca2846d250890fa4a8852ec4eca30852c4958428792a61344a95f2d44fd290891c465846c5a9432debf8a512d32ca285289a47461871304d3040996077244618872ec97))))))
(br 141
(br 107
(br 165
(k 8 25 0x5245291d28a494919292b22a2a9851a8e55c565370525295449bae2246474a292928eb392b15127a2de9b8abab251454467a5a27ea08528bd51d350a885a88b12230c59adaa492b4bc13d2eeada9e4d4479472de4bc17d8f0ee294294c32a611d17c3d8a54fc2952b0da1862ac8934c08327c9f95328251d3d1866141fcb329e4a43895928a4b433d2b0a8a6ed08a88da1868981e87328c2d4538a534c34d1d3042de9e98128a0e24dd352a250453d8f28e26ac28c69352464dd7116d4bc4a4a09451f4ba855d3525ea981fcbd4ad19)
(br 183
(br 48
(k 7 19 0x23440a7e0810f69f9620d42e858a5a11a4a88b0b52b21d44588112a284c104f982254a712210608d5b4a38350ba53c389591229f9562da8e856440a6a2ac4a97a1592f44687f1a62443e9110d32d44d57523a448388da26a4749287133c23519)
(br 39
(k 7 20 0x13f04b13723437846ae64b4564c3544b389fb5e61c17cab1252924b4712560ca27a458948fe14a4685e92a1cc2cca30bd4b414a5997128e55c0a87512a48820c9f12a29c379822765b44689da6ec580acbd19b27a3f95b56467a6a13728c5588313e588538c10bd29e59c6094a11a5889a94623c1b47d0a52ac95a320a312a4a48e9352ce1ac4294a13d27d3f1820e21e4bb9064bca385895623c234a70da224d3)
(k 8 28 0x55ab29a9871a6104468692ce6a448889b365b49b94704a86b1021d49f04e1fc59c572a60de4184691628ca39822a266d770b50c12f4490b51b466ccf08d17ac08488cf46413e5a8fa1660d32d4a482b0aa2446185453729c34c2d08a22c292528911865983f942166408598c146430c6d4f46785a88f0ea1e4608570e6204358650c116d244a113f1ec6791a25427c1ecb51f43042b93f0aa0da598cf0ca1cc1064f8fe1d433c810832344a87d11c2d43e8e20a334c4a9870f21943e88d2e62042386f26426e53858d3527c26e3f85129e4fc3287930c27c8f13533c27c8b09f14e4682cca7464bd2145440e69e9a61a6538452c627e9b8bd0a51b4388b4a322564dccf0652cc5592d2c42f51d)))
(br 192
(k 7 28 0x244a314e1165e83d88f05b07d4fcac85710223cd32d2186468698ba22c564a709b90622c670c311e22c6d08e27e5e8368e214e2f43ea4614a2f49b2142145886f1366780da136698762344090a5b4d88a30926083782955128e174408fe5982cca51232a61d88d1675a42cd7923e51c6789e9828c84648d2ac26d1d051a6e1b4508a710666cb484dd5148c609591235ec30567119494a988ca5627a234d31232ac7307b19e30585)
(k 8 20 0x15b12f5b4a081b8a894a54cab85a8b35a43d8a14f41b51f102166678950b30ae4c84489b15b55c5a57716648c29ccf07d4bc27c792f4246978b3a32444a9962336524ad97517a282bb85e53d2d64456d2342b29e8da89b1a44a8a10aa23e5292f13d34c2951903b2344098224634cbd8a10b26a44a89b2325d4c687d08d23e504adae249429d67256a7826c47cd31125dd2d0b1ab69e96d0b133c4f4c10a744c524678912ee92869a5628eb392317128e48c95a6e24614260a3214a34c186cd8bd0de5389f9062e64f89b19b2d42343389b1fca389e852889aa25e89d98633cb19375640ecb305992366c95a3213e0e63f88b0bd26c3891914748c26ccf1223e8418b32822844a8ac94e2764d98242b2617a5b51d))))
(br 51
(k 6 27 0x6188d23a14c359730fa4ac9f98f2c647c47c772260ee598bb0b111e29c5e8b351c2ccab9226788ca4616c418ab2ce4dc4d8d3)
(br 157
(k 5 14 0x1821821c4b4947162244628bd0c14dc4694e2a43e93f)
(br 105
(k 5 17 0x5395930a6445492525a4f8ac98a1d4a4829d2d254ad87b13d2943e947)
(br 97
(k 8 26 0x2ae14614e5e982264588224bd2ac2d8a109f56c54450aee17a8c8af8a230e3d84f91e1369f8650711b4548750893144fc7d06f0fe0de5394a2b623c3793f14e5dc8991a06f2de14aacaa22344a83b15914cc3851b2e166c284dcbbae2b183f8715b455d190770ca4b44f88d2a45655b2f60eea98294bd0ea27ca295732e6144dc50a5a2a40c69b91a5ed3515f0bd2de9a91911a13d2b0a91372351d07f1221dc5487b0772ed13053cc08deab9360e62a428c89a6a2844684f1664bca733c0bd15639a6a5f4368c52320ee4685b27e2b23d94f22626c5487d11e22d67)
(k 7 23 0x2264694a16c4787d1131e432823c8d2c41dc9f09314e2c4a11370e64742d89b8ca284608479472946051f2ae5181fca38710f68989b9465dc4593d23a29c3c96623a12d514652a40f25382d9362b80fa5093f14728c9791d44c44c1704e2a61dca916210a1b84dd132a622c518ae27c478b32b655cbb33c115670468a113627c5488b2ae0de5d99e11a8e84a8fa23c4c8c5244114ab))))))
(br 153
(br 103
(br 93
(k 5 15 0x12a5489322248c29849a321862f8b713612a948810c34bca38cb)
(br 64
(k 3 5 0x8c96248c9a92f)
(br 43
(k 5 12 0xa914e083444b11434a43e88f8bd54432cc109529e8c89493623416c6589b28a5b923)
(k 8 33 0xaa8c91f1962245649797a0e6919291522446085280ac9b9631942285f05a1164786116229c508932dc3c8529821165187108f0ca5eca191a16e4b57912926c58ca194f14e26c60abe2f6c0847c3ca8a0e61942c55d0bd3053708311e50c3395518226c8fa564bd1904dcbd464388791122c449045897092234bd8b12564bc498a327e26ca52a40a712e2845ea6e5b9870f22c4b197b25a17a608a927e48c1cc2e97b18221c498692521d43e95729e1ec508715656f03ea6e47c258a1116564a5a828e826cbd2544a48508e89798f464a510a4b425c7d11d24413652ab223a5485d2d651d5311f07d11e1c49725e16228c9b0a316c21d4f1522325089aade1461d8528658a90da23c7713720c4bc672de1d43d88525a1065888711928409647946328a19252324d52912914614ab191a0731dc4b9590e21ec4d8ac91e10625c670ac9162e88714e14a51941474c3))))
(k 8 26 0xc30be3042f417c28c5511652853d7725a3148912b3051d04b29e504969832a2a6857d1d48ca4807e17c4bab25041dc8d12d5b42ad432b611e3083098a8e85189e524a886c52916a605254fc13228c53a3a5fca48cb16a5d84692b18a2ac5d84f2462d45e95f4442564b9452f621c518a28c61dc4dca291623acc85711d11a1dc4592d056408ad92b11a4884591d4ec1ccc508d18428c3c9762b2494564bd95b574a289f8d65246582fa560ee2347513d11aa792d2821142b9560a32563e8290ae53c3888d17f2ac9d9490d6494bd07118a1b43e8a51162eccc94924a32c588c32764d85296a13712e3994f11612a558b11960d6488a90c326c5b8d304529a2c44c93719617444897204245230c31b45085591a09b2053b0d321418a6188d1465144b88517a22c8f16a156534534d30ce22c5254523a21456d3710e05f4744596e5294e8f947))
(br 157
(k 5 22 0x14b44c2ba44c2253723a53459ade58ca88bd29653c949ae4bca193d28e27e4bd2513f48c548bb)
(br 107
(br 94
(k 6 19 0x14726a4dc4d52b27e4b8550e24bd5716e0ec44c25d1d07116e8f8732ac106558ae039a3e4b8570f60ec7f18b2565e46786d282156ab95b2a253c9e94725ea589f91e08b56447a4a08d26d23)
(br 90
(k 7 28 0x1ecb78971664ac9f9750d315ca49561564d8830ba2a234cb793e2843c86d0fa2a225ca591a0ab5144387d2925b825cba883296524ab0821f4a291627e2860fa4ba3e4acc995f4dc4dc7f13516f256304d30da106bd8378ab25c6dd2307d0da4d54904495627c8b123292a58e62ae4dc545291465845988722652c0e24a88d1665583e96e4bd5d0b791a2c56d0950d32aca486d16292825c7d2964bc8f)
(k 8 23 0x27e0aa28c5881eab24fcd482e92226a1bca3a8a8f858a3a11f2bab79292da1443996e11f2dc6d058a3e30ccf0b711d252698912b25146195112e23e9296d2be4dd9314124aa5855c8d0c31625ed3f19e12ea18abaa214b1955f08d58c24c6d44c30c5184aa561e46a4d30da8881cc5598623ca70899252fa2844987d28a474974bc2545249727e1e4519112526a42095f2a21b43499523a5649a8468fa9183883484b91a8f8af91210c478570d61fccb84aa5e1f44986199e1b4539160ae22615c4751f28c4f89aa4629c29cd31132dc19545092608b3)))
(br 163
(k 1 0 0x0)
(br 105
(k 5 16 0xbb1dc468a295918a5382eb2e1864b8cb1621f423c9496e2d51f24a48c88887)
(br 90
(k 5 13 0x16225c9f8a4a821ecb788f87b2eca986929657c978b3)
(br 103
(k 7 24 0x1160ee5d8cb2f653d1f0974ac5b8a70a321c4d847d1d4a412e2dca7a56b79111020bb17a3044689312b2965b4a895315251a6e26a948b310226c4fc3ba5e25233859a9e2c228c204a091a0fa289292dc54c54cbb2f63984683b0814fc2b85b26e13c3385d8ee8f8468a11521cc5190e26e53a2622244ca888f1369283289a8952be50c1f57b08d32c4892b12926c5ba3e52c2349aa5e20488aae23a23e4092f08d21c5488e8e616ea788b14e55d23)
(k 8 35 0x1124c85d0da51423a4489f88b0ee20c9a92b4dc2886d2465b4136a288314e2ac112398379368997a226b289b9225b8a11622a426c3b92a10e978534bb23c16f2dc30e9b93d24a5a48886b0b69f8632c248c9a8952f4608932522845484d9562c43d9530d221c9789125c15610e54c224c52ec2eca30bd23d1f29e1f4b188b2f64fc9598610618a4fc0fa6286306f17cbb09521c4d860aba2a430c7314d48c3d8a109525d1f2224f89291128a4d489a9608f94627c14c2a916143246a49352be5049e95b352594b496110623c89a7e14d4dd2b2dc34845ada44430d4b2a64bc8d02568e9632a64bcbe8932464d5570822846095928a2ec9732c30cb3)))))))))))
(br 109
(br 103
(k 8 25 0x17a8e85bd2d23a6044b9154ac15e3e92d5144555908da564288da7a17246c8b08b256528514c095d2bca58b716632cb394312e5645291529c2e53512d28257c4b8712225649a8b72a29b84aca92a647c419590a734c4b96716e50c9a89b2ba5452517b25a1fc6092b1764fc418b319656cb389b2862dca89352ae454aca7225a23a5c93948c172479451662bd6305c8ee2bc4e4968890f25549e9432822a49294b29c27c8328a4fc4949b12b23c4d49f92d2dc4dc9295327e51c43ad615eae857a3a4545d9d607d16e5e8cb12a2cc2dc43976102578aea8a25ab588d91d0e62ecae9721768a853d2d11e59ca99432464dc4b94726a538c10a729513)
(br 79
(k 6 23 0x4fc9188b136224be9534744a94523615654c3b8b72c246c6593714e5152d12d18248c889372b2544449452745149910a1762e4658b72a24dd3b0b94942ec9294a8f8970b94e4a58eb)
(br 146
(k 5 17 0x19926e5744753f0f646c6aa6651ca8857a5a4ac4fd6312e52c9c8eb)
(k 8 28 0x23413d23cb88b38ee5e45483ba569995d15d53d1d2ca584a195f2925449d93922623aa29350b312e30475a5a0eb11e8e9455048883388711b1763b8549422742f48f1aa12a6989991b07329e9593b2824fc1dc8713a2f45497213355c4c87d26c06e9d89d95314a57cb79112862bcac8bb4cc4ed3513526629829a8a14d48d4f145584a888aa365042a6584a698a9683797a17a1e46994f1564494e11a226182454ac8a54ccbd91d1355144d92b12d55c234471331bc4ccd52bccb1234dc304628752e657c1dc8a97248c4488eaae0892e259caba3a444a49350ea1f54d0ab5644cc9b0a7a3a528658c54b42943897a22a2ad8b16f25a224ac8992224e85e8b918a4ed412261154fd610bb14abe8998a69129b95108904da6652a8a5ba3e09f98a2564d48d97232c4e9791822f4a894f0c14b51f2ca236a096f2c652c53ceb12e4cd47))))
(br 149
(br 115
(k 1 0 0x0)
(br 107
(br 94
(br 141
(k 8 25 0x1bd410fa5acb98578938b32ee4f4ad86103e2144f8925a89907330c49c7f0a53261843988e09f8fe55ca491f2ca51d7b1ba092939360de13f49cb2b0e6449aa4a28230cad94712a23cb3893a4a9b8678c10a3ace3749b26e11c9a91a27a0de9a89a873494b98ad91f26d891271271fc4088f07a254468610e647c49c9b2b65943316724e26a92a9601786f25e4d95725a1e43b8af5ec8f94b1255bcab09bab2474a28a290a64ccb93916f60ca79250dd4f4b298122c51c52ccf0c093a234448ab5bc204a50fa55c9a8c12d23741f46ea8a47d19)
(br 147
(k 8 23 0x25c9b9530ce6ac1ec4945889ba3a44ca99661f45bade0fea783d8a516e2cc4946733c4dc15a7a09d1fcbd87d2a64f81f4a2926166929530928de1845a8450fa514388f64f4af17b25a3045a86b2d227c9f94f3064f45052523aa583789323c2f653c4445888105e3d99e2cca996111e61c428a50d62749f97226e12e5c88f27a6184946789f0fe28ea096623c1fc224af1eca78c303795e25c9f97224a9e8861612049b0af0b925c2f87116e8f89288896a16a9b8a28fa25aa3892a7e126588b788a0970fab78cf2264b41bd4526e2745a93f504574a0a7a0b95a49f88d0da2d43589526e3089b16c1ecb78c116e1fc5a45a95e24a304610378615a51f29e15c6187d1321b473)
(k 7 20 0x1823f9492961542085111e1f444d411132928e84aa862be38851d5f2c44dc34a4a2c24d8aba6a0972c5230a7867a4a2c56f2e2584495370c889726a8c94b12a2e4a496555cad8a09432e22349b8c12c226d3f15727e9189f9254f53909f8c225c398578fa4d511)))
(br 89
(k 8 28 0xac8930aa0de5c8c10b930c25a2e9161425586588d8ba4c82846f1323689b03f88a58827c6784b8de9388e8aa0654fc7f26a24ea584ba2a24e4751b1460e2458ab0a326c25c659321627590a1828c8b709316215e08e94210c2d8de2824094312267833962938678f251450491a5a08533ca30498b113622448947226505272ca28c20449c912265845c9450ee24c4d889114b709530453c27e9297927a26d2d2324bc4091618249c971253ac6144952725a5ec97833a82362ac8791728d81fcc116e4f80fe1eca98b12844f88b12e4a52509f3aca292325e6585b95609124e2c4b71273ac8d9324e86785252511522c8103ca6e618a78a793f574a393724a4f52908b16e5c833d2746c22c619561162c43793a16e5188e8af2647594a1721724f85c98624ea19470ea4b42b89b9322744f4ab08d9864d84f8a52363f846cc3464b5)
(br 79
(br 97
(k 7 18 0x4d423a8d91611b2d52d11b23c1fc430b523e1fc6e8e60b51ba45a3211eaf85a8dd2ac2948d92a1ba2d49908d16e26e23cb549c22a5b9112364d46e8710c210c938952e452c8e95f08da229a8b70e616a5c89a956374a309f96a4d446c9522a15ca494d08f54c4888914a22a94897a4a1124c89f8992acd311524e23e3982192d1124584c95611c1cc7f1a64a497)
(br 90
(k 8 28 0x2221824a8e628c3047912922a5b89910a13a478a584329215c4e9293224fcac94128a4dc4788f96e3ac8b07d2824452d12d24e3ad25093a6a2dca106323e4b49294b24e2465ba8616e15c4706083e9d6938471168d84e86b071038a3e114149613062545293d0d6939432e4238431ec4d4ab0c124a28a8d84aa4e4d83e8a312a4442dd3714a22c4d84ea363f89289ca6e8c88894d07d1849282d1322365886906f2549a8559290fe9183784946d444559361492c54511113a124a51495042344e87f304d3)
(br 85
(k 3 6 0x27458845a2a4fc5191b)
(br 66
(k 4 10 0x1ccc1292184478950fa494518dd)
(br 110
(k 1 0 0x0)
(br 76
(k 4 12 0x578eb08b494a49372b61ec4b8730eb48c5191b)
(k 8 30 0x29e5c87f12d1d62943d84312617caf13a16e6984e879049a9e1b44493f0c611c5089b12e1ec274a52bc284489112463ac730af10c3ac4b87f50456ca09531361c4d3137196968fa0af2e4368cb14a56c4b8d33041bc24453c792e44d48a98207d2bd3927e1429693713a48c950a126a2825c8630d63ac528d30fa8d85bd1d27e244679451d623c8d93d1a62e4610b913a4b42d84e9a60be679351825183ac8d05755f272468eb2e43992d2a6514ac87f2522921ccac87f28a4a51d28217288822aa78610e61fc6798b0d650496949234a58948da28d3523623a8c89c91b4dc2be5c8ea224478398a526c46c9d1a60ae972134ac8d34548c9450ba474658295151f4478892824b44e852a6e5b9161420fa4a84084ea8263c499112465a432d4f2521448d9a616c608972c42de6784fc972e42c47f1232dc4d48b07928c274eb0b109e92733224c3b923274b734c4f51b13f4bd25)))))))
(br 69
(br 91
(k 7 28 0x2748927e9c93d06a2e44e4cf0a22ca608cb94a1728a852a220de8f84f4811724dc4c8732828e8408ab14f0a7acaae93d29a6cccc97b05655c1986f0ae982a5873226474b913632c5a89913a1569685ca6e4685589f87f23e52877112504ab89113a4b49289699624c4c9a618452cdd)
(br 97
(k 7 22 0xa18b509ca7e55845467a3644c6e93b2ba53d3511f29e4fc3758728c1568d9721351393756f0a24949f87d2b25748e92d52c2f28a85184a96a9685727a5248e92534c52c4d46985e22aa291d25246c6e89129422a53c6e972161454d327e1828e8911361fc8994111523c3892525a54d5f05ca7e44434d350b933c455451155ecc185ca961c4a095327226c3f8a591e069a3eab8e62968e92553427a9a91d2725153708aaba534699111ba47519)
(k 8 33 0x81234b923e4b8295151154d48e953035a9a8712b25794527a474c889714a605152e44d4a79d64dc2951133c4d475a4a142a088f8cb2d43ac9d0204235292bc3a94503d92a25ca51434751516a2ae8f89d226504c11374b444d1b08d1ba2143e92522226a528529021dc52cb928c12a5c8af23a4b44e93f23c5342de4fcaba2a17c5293d3125ec8d086514ac846a3a46c6e95609546ca28eb25a28c888812921f49288513a2d46e87526c2e43583591f08aabe4a98255c5052d052972888810fe69829457a2a1932ae4bc8e96b12e4697226aa28ab9464dc12a5244887f294389650da4f48895734c6e8518a7aae9c89d2822729292d05723a558234b91828992606593930a6949294a4dc2bc9313a2d55d0cf63433ca314b15ea687d1a63745591d46452c2d4d312d3ac99)))
(br 110
(k 2 2 0x46c46cc3)
(br 174
(k 8 28 0x5ca4a2d48f865a76264494c31a614a609132964fcaa82d93f0b15345a8c313223cb3a822a629a8894151c494b793a2de9b8889d61d6a482c8c316a042ac850b52222348d31222b2608a9a3e5852d0d32ac9483d913156204b48932ee2344d8d314a2449a9a725e322a995707d5c430cc1135584a08eb12556c9494d4e41328f9a92ce4fc949491d626d450469724d4204309a632c4d4b525a1865144996226c33c710d32ac5346d094962172508ab0be162698679020bec993b1260d31f4a52bc4a462cc330515)
(k 8 32 0x55d1512228c9f87f1361c4408b10678b926e1c4228a31564fd4f1620766185706752434d29061a2aa189324611e9d8a79d64685195f28615c3f897296664478b52464dca98fa23e534389591224dc4b8af12648c3e8da26a898af9994444d41465c8cf11514523cc3111186398c0a6ea6830c8d4e449a4e0ba182938d30c12944086995e18622860926111454ab14d22a444b16741121ec6096a33c4993a112454348c22d60fa6794329a1749a95917224e499110931963788d95629a46cc3292a082e426c6f33a4e46993f0da5bd271d646c308b496a5249a8ab1869289494126411e4c83ac990aba8a58857956658970ab1d432c931462b21ccaf8b130415e678932342826786f1121ec899231262645bc8d8ab445950ab16234860922282454a693f12e584ac8518fa1463497b2862ac184d31360d3654b11222be1bc5a87f0e61b4c130d2d)))))))
(br 103
(br 69
(br 117
(k 6 22 0x1bc2e48eb324b44d93d13a4444f8a30ae53c308950672c43d8af12d25c53d230af4a40972949a8812469785725a20ca493345446c9191d2be1acbd)
(br 142
(k 8 23 0xc104f13a37444827996142308a190a23c302514772ce64c8c89496e4d832c452a44dc488a1182184b388515e49a6616e2bc4dd332aeb789285485ba669b9460a9abe284499451dc359972de28c479672465cc5988319c4cc2c45b95328235452867322a79a615f17754d3328627ebd91929216e6999714555c94a3e4bc1652e4a91792cc588c115711a6192907750455d7b04e2ae3389b46c4fc50c2e5590b35247710632c2bc572d234c252468369225b8284af5e45e4c31690d353d2f15911e8fa2a2666649192913322a3544b55d2de2ca2da7e22a5788903c84faba9f8e228a658dd2322b21e4a0997162524a2a6e246524a291515224cb794b6543052f0a149497)
(br 162
(k 7 23 0x16707712e5351f4cc2ce99b2628c23cb393336e69ca094917a9f8a7ade52c5644d54d55c9488f8d32a64a53d08cace55d391152ae6cd2f041a2a0ae5e96e0b747c9d1773741bc328dd27a16c4d93546c46c9e96f12e2dc529331ba9b8504a94b445523)
(k 8 29 0x8f8850c22a44fd5719620447d1511e14ab08ccb2e266b382e55754c6a96f25252c918374a488f16e2bca0a7e9c8a5a3218655c5054b2f25249e93503e65c478b32e616d1b1574b4928564a925a52423661abe4a446c5ca6a65c9188d2329b845422a4ccb92325bc1dd2910215d570fe378b7b360dc1292be5249a91a1f436a2a1aa8c92552cbb8ab8663742e49293a05cace37533336338a584694123e494b72669f8ab8d54b412525aa58199ba26d7729225a3785b46c2bc8d9191825eca588f1660dcbb85b2be0f88d8b718623430caba3257c1b9354dc91859ccf8a524a274b79330a92dcb891f2ae5c99d25a224d353c5242e4498bd46c304af24a48d2f07711122a24a454950a94b49a84a9a625a658b70b917a4e5710b930457ab22b255c5b9672321728a89b3264fcb092925a8f8b5a464bc97))))
(br 97
(br 94
(k 6 23 0x1f44a8a54945c8a90952cc47c9b13e14a578939063744687914b1111fca28792f23b827caf59c49c9ba66184444445252ce504a486125e1aa5792e11f4cc5f09713e28c418a293617cc114527e4dc6a91b55c25ceb)
(br 110
(k 4 7 0x1270cb59c4b8a30a34dcac885)
(br 89
(k 6 20 0x24a2944f87913f59c27ca149c2c47525e52c9b89388e1722785712a0fe4dc771452bc1fd4d0b122296849c8511e20c4d96b12a4dcd5)
(k 8 25 0x34c950de564388891aa17c9a89a8a51629b85783b9aa3ad6703b92a46c6aaae1272366092d0a52c49287d1aa1bc490771d42ee55c8f85f112578a50f620ccb08f0dc1fcac93515c224670b111a1964a4a527a4743547d0661d4478891464b8a68cb24a1d458889a6e46c4487591e1146d12514a2ba5894d11e4d83b8971121d4468cb0d61ec4193704705515c3d89728c9484691e15e3684a90a19c8e8b108992e46c46caf29449ceb13650823c92a4e53c1dd1b04e26c534294d313e26c4694f2261149b8572364a8eb10a5c8a684d9722249e8b125a8881c52710a19c368770891fc3e82391a11a5785d13e13644c3892e0ee9a91107529a5281dc97136234b90579aa11a9699624a2822448892729a9689f8a34dc0ae3aa8a0d3174b92542e46a88d1a60da4d83bb1a4749b8eb59ca9))))
(br 146
(br 151
(k 3 4 0x9b15e4dceb)
(br 147
(br 153
(k 6 15 0x34c6ac8e850b3a2f48898114a5789305e95d0e21ec8e8a90be578d32e40de4a89315226c9716e1d69b81d64a93a2a48c8a31962c43688116e4793d)
(k 8 26 0x4f4355592324445882d64e93d46d810d559c2cc298b14dc5b84e92d0b14749e8ac9696045e88c8fa17a889411a63ac5748898123a4f420c17caf96653c9d1620de5285997a1022848895f0be4484a8fa1064b8448b134caf05049d2864d4a795e152ae93d0fe3ac4988f26e08a5999615e2ccb75bc1a4534950b72c48e84ab4212a1e85bd81444635412e426c28e4d4c694125a578eb14a5349527a1524784195314a644888b10a51a411c9b2cc2a59b2960af2745087d35a5348e93527a44811c5295e1fc9f04a89b2749708e93a2ba0af54ca38eb29669ccc93a0dd973621622385f11e08a599351266585884994a4282223793a5e8588b34dc254d30af2dc09f18c5b90626c3d8cb31a4f48e91b14d2d20dcc68a68a61bca993d23a5042a49f17a4e8d32e579))
(k 7 30 0x57c9f94b23632c5b95e272898a353c06f53cb98d51dc5988310a0ce4988f0b926c5287f2ee28c23857d7544c6053f11b1a6a599906f6345ba8e18b53d4d27a29e57d1d051ab29b82746989b4cc4753f25c15ea79332de4dc4ba5a15e26a34d4726e28ceb)))
(br 62
(br 94
(k 7 18 0x15e1629698f0e21414fc5b9a916c2dc575272d6518b5ace2224289383a55c4fc44d272ae9c8889d624e11e3f89395e15e5249795f10a2c43b9574e44e56709b3ad4f0452723ac28c492324bc3b8518f633820caf1d6294478be08f28c4f9190e22944b46b1d63c828c49c9314726c492ae8d825d1f14149c5488114f5248886aa32102968eb27246d33)
(br 84
(k 7 20 0x24e26c2e4a283334c8d8cb97112a7587f26e13a1961992e1363d8198cb0f697826d131145047584094d13a2e4388952bc2749b1ba4b4999151242bc47a9206f0671ec998eb27e5ac4089105e5789b26e27ca10509752365c9371ac194a309391e56cbb92d15e12c488971125144b4cb13a4dc8986b1462326e96e2261361c43386b122234b10f627c8d8b914625475)
(k 8 32 0x378578cb1222149689d36e07458a4e154388750be1963f86b0528530feae8891720fe4b89191a4f8758ee2bea791b09616c2e45784f9023d8578635ac20c4e9750b646c6e8970d61bc8e88946433a578cb4cc2344e8a52321c4a786f0f246c1ec9f23c09f49c6e92f112074ab94f2365784f9d64cc3a8a125a498a28331291243582793e184254792362244289106e2843f85b0ea2949b0b10d513624c2b8651724b47585b2360ee4e9112bc1245c94a1362e43304e93e3a93d23a23c449a602714244c758930f6578509021bcb59331ba1d41b8890d623c9b897136518b7)))
(br 55
(br 160
(k 8 25 0x26d8d27a31aa7889a7e514ae8dd17a1192bc1dd1f11e534a58b329e44d671454b434c8894b29e2cc898ae1a626cb7059a3626c7f07f4741a45989b11f0b319cb923628a2d86b09b1670a14b45eaf224caea260b64285784d9422147f05e95e6085c8ea13a3043d8470952f43a88d2de3548e85ecaf1825c8850860dc5f0b323c17c5c96e14f2e54b0254d52bcd309b3752709510637420ca11a61ac3a88f12704a1446e8751a63546093647426cb710a166549460a92e41024e9365244986b146272698c10af16e474268c14b42e54d09532c3a92e11d46d370b909b2f4eb)
(k 8 26 0x1966a89693a23a164469351655c46e93d2e4368a98d5204454c10a923ad39490b951c9c9290af122355191471728d825a2392a5185ca6e2dc2e4508469822743494a26a5142be304af23252c9b89714a8e94927218451d1b2f4625111893ac11a574b90fe28c75837e59c950f611a5c8ee2942a4470a944c338d79661a655d4b2bc2e4548a28acaa64e88d8ba322368554a2a368985788d0af2325649988911e5849d172454d51894fc5154b49c4cc46d272ae48c69893b228e88a8a2a663ac9194b0f22144789332c5846a95b19623c8e9130a916656c9195f2843a88d1d69685c8eb1021dd3708119628cb71ba0af6f49c91b1132049a9230d51552049a9452c28c82048c966338a525a1aa7588ca225e854c950951ec3684a91a1a42bd7f2b64dc338509962142e43394a1d45b91d3054f))
(k 8 31 0x26c10a248d32ae2a4b381d8ee4b43d92a182ac87529e2dc2d82dc832f447819c8d12e444ac9450ba4f45e8dd2525c85e8b70a520d1d08f46c25c4fc830b934ceb0419724648e88f2363aca792612d25c8da6e0d22348e8339261425284b8ee2c42f87516e12e4094f1d66581c93311f0a2a664098d1a627d6729a474369292364dc4780a64cd672f4a69721672bc8988f2342e40bd4ccb959c4488d0d228cd501341e8650fe4a8572bc4f87111a4742d86b0f624c2f48919623c46c49cbd2ae4a44791d0bd2e49b26e2f828cbd11a24e2e49513e198093474969aa548b10da26c4f88d28432649cbd2142544cc5797a7582144092a48826c52c419192bc3f8d327e535411414dc9484d0ba1dc6086d16232c5088f2dc1525787b136474488cb17259ca79393745045c8dd0f2214518b70b127c608ea308b3))))))
(br 91
(br 147
(br 94
(k 8 21 0x4ca8a4d8205450fe5bc928832bc55cc5a2627e5c85789b1b45e4b79190fe1728e96609f5dc9f94a14f11f5043c9332ee24c810b344c22ae20f21f4bb8730fe1b4548991120f28992d13f2bc574a5126222228a21412bcb0813a4d91117c148578763142644d24a2c2368b3037a3a2d4b094a61d7f11d14524a235412c2274b913f52d6916911d30216c3e95e0b69f88d1454dc89840a2226e368b48fe3084d8890e62e4711113741cc8988306f11a474339362ccc1)
(k 8 28 0x598c185c94a26c8c94528c27c5c92223c0de5992e1413147707d18a53c968991ba8f8528e62de12e8f95e125224529a608f27c3c8d31ba9a85751f18c14a5c86b36211427489073314308991ba40847cdd1662948988f0f23f82e49f0b92c21f54f25a5c45888f0a534cb59134545a85988d16f3740e63594a18c28c4f16a16a4b86e95e13e178294b31ba14a358fe11e699860672cc27cc516a49827d6f13730c2f89309f1e42cca6a3211e6984e95e166295870d34546d04898aa382746e85b23e34c408a591f4742348e92e26c498b317223c9f0618995bc3e94a13e8a85ca8e2d4cb2660454dc4dd1d122514244a50d32044dc9309708d31a1c4bc95923a8a9721125bc4b93a14a59847d412322849a93928a1dcc698314a4fc999ba54811a2951f1bc4b8910e22c46193725a14129e2cc5286d1222256f3564b51d1611868a84ba8a1863f89316a1942e4a093a23e6e91328e4ccc1))
(br 163
(k 4 8 0x17226ca593317a4fcb2913)
(br 89
(k 3 7 0x2b252d392224ec8c91d)
(br 143
(k 8 33 0xa0a3a5e88e98a274af1222841162b92d1452b228cae8a519717a3042f4ab25c4f4608562b225dc325a156a68ae8c10f42e46313218ac0a3a14a488a7a6a28415e469594441725e4bd292314608890af5346e8a2ab6a085e8da0bd172524cc86d112374731dc22c6e98129a1143789916a69cad94f57c141474ad89b27e1c4a495f2f42e4c50bd3743688f16a244508c2998a282bcbd1ba51425c6588f2e53313355c2e51118128c9182e59717a528888b94fc4895214a11d4cc294b928a48c4487308a2d4a92c26985c961123514b10d30a30e6284c195e26cab93e1721724b87f2c229a50cad89b172264ab9610ee4fc588a5122a289f30c9d8a28cb0751522bca788b0c1314b908b0c514d30c6981793e1dca508b1d43886991a4788e82d94a4445088891a2442e4772c25144d95616218c9f92d11a1b44f822cc32764796a8a929)
(k 8 33 0xbd9ba50cb389111214a62a3a17c4d8a5a261fc4ccb8845a26284c311d5fc4cd5f0c54b45045c8a12521fcb485f29244c22d3912d4944889b25c3756109b1524084752d2b6ab84d93f272608266458c12fe23a949872ae5e4899494dcc69812c2116b49411132f29ca9e4ec3023b86ea722d44746f07611c5087f1133149a93b0a94b422d2513617ca317b0608b94dd1d51450430d5708b4cc3c88998226c9da3209fa5a6197126a17c408a513a4f46e95d13604f1dc9b97211e6293b44415507d2f61dd5927a574bca3a0faa786f26a5249c862a8227417c474dd2e4204a511d46426e8e91a99825c5c93929224d3323c2e5250fe4ec9684dd3f44cbd0608bd18765d3336e514498999526bc4457f1bb5bcb387f2524644e8cb2bc2d69ca462322944f52502ba2296861a8a12e658b795e23a4789b27c69915)))))
(br 155
(k 2 2 0x93933)
(br 163
(k 8 28 0xb50c5494a491b13f2c42b92f2ce4cca28b90ee25c0a6a9e5ad671064a9590954fc575270ee265151d6698dd22628459c888811425042c21ec4e94d162504a11720f66a85a9594ed2715629e978771153ac14a22258a4e354a092d2922ac759294949e8ae9ba6585f1333041961aaae8a09252649d93525a938910b944417293a3624e52d3d0992947584bd5d276204b595f14a594969194542e53f12512624e6a9152ce6288c92f304454a78eb2225954d2cc102504c89492d24fc6a9711825847596652cab91b28a05a92d49c229590b530417293a820de4b8eb322524b31241b88893214c5047591111a464398891562f8610fa4cc8f9672f4af)
(br 87
(br 147
(br 105
(k 7 18 0x32d1f26a5ac2b89292e18a448888d527ea09330892642544f82b0f22226594a11e11e2d28d91235425497056294c30a92365144c8812668a82751f17c1326585f27e3542b91f236204b109f0a0ab24451f1624cc4e8571aa294b50528a93142f94512e1c45892612e4f48a8b107d24cb9)
(br 101
(k 8 24 0x1021f425c57cdd2646096b1732c427ca50a113e6a84087d2aa1ba4ca3a0ae0b64fa9e222375190b12d412e2ce41a3e6a4478d50ce1ec47c6d08318c355972f628259c9c9424f4c3296177574a6a6614a23c218b793e17c6a89689f0c24445a89913a4b93d1721ed2514b2ce2649689f023d2d2553b13363c5c85f1aa8a84b8c309e05b264298c315c3554b08659852caf9660fca08b11822944698f0576fd1305a5534946e8c12264545984cd53172b385f1aa584a28ee0b12764a94b1321dc3d8a593e204265250be3f81144e4a51624e84792a13a468a09ba534a582de1e85329e63d97197254d88b31115346e9150493268f8234832be9d8c088a8e664c478811ba8caa62841ec4c88124a644589aa1aa494b90c31663f86e93b514a9)
(br 106
(k 6 17 0xb7826ca10b92042048f0ee254c891904a94f5c4712c25988ea9a23a218c88509728a8af9152a6504a5a2612e8f933)
(br 89
(k 8 25 0x18b1410d288840b0256525322514b88c984353c5056111e1728d88d94f65c24aa09992369e8a28a91fc488a10953042224e9770e209c4b88f0ae224a992d17924a444bd0888c15e438953236628a12d42d49294a11e0570ad1b08f1222947b1424ecc30b916a46c608c34544449298b332222b089122a4ec8d8a1264284c888d9195c4a29611193045ac3788906f204a288f0c527446d350822854106f1826fca18a108e5ad4f0c5294284a282713e1bc2b98609d19cb59772a62842b84712e30c478b9a36122528a62ba5dcc88a51222d4509812656f)
(k 8 22 0xa90574a69063993f25a2ce8d9152541dda314a2362364b5112826284449c94132e5549992a6e80e628c2587b47c9e93312e63c4187f1dcbd0bd28a8984fd6709525c4491514a4784a812a4786d25aa9a224fc4fd1b1226049e89f14d505250374a792a3b94d03b23c1386712e59c1584193e11e1068d8650aeb788daf611ea58a317f10c18211e52ca9a2a4a84a8e212a378790ae3744f8e644c3d94205617a1068f84e19c5489f2e657c219970ae28d3b)))))
(br 143
(k 8 32 0x15611a1f45889f2d665a2a26c3692916b354528c52e657c4189d17234c5344918229a1454cc4cc699594d44c86d19c9494113a2b29e88b1ba30d671592c25e46a89d32e5ad2d1330b934c8f04b455a66196ab92911e6dc4d56730261c4f986454469192f634c2d84597226c2eeae852a2a4bc4486f1574d4c9822d155346ea8a2664e92e29e18a29e0fab39963053322a0fa2f89f13222c8104baae2b2504c38999aa664a192f27a5eca794928a1429685f0b90ae4592932c2a4d31572ce3143385f172b7a3a1a62e44d91129e2044e96b09759d3f0b39a62a46e89d1068d85ac4f4a692d286ac9112e661c294a983044531a534489164a46a9451354bc284628e257d571452524ccc39112bedf8a69454fc22d1d1a61424f89687d23234c4f91d11a4b8248bc916285a930c2ba4a88d1aa27cc689d22a4f48eace12e6e84b82e8c25c8ee08912e559451aa3144791b0e23749f97a13d34d3b)
(k 7 23 0xafa3652ca094d30e19cae96f13a24c3042642546996a1f42cc8b24c6587704a4eb2722f4a29191194d55d2362365a8b38eb17aa78ae2cea0875a4a05716625cabb42bb85a8b312e68c3e94f24ac78c30c512653c9d8dd2f64d47594927a12692849a264648d96f1a655ca50b11822f4a08a11362d43785718a49411ceb1454d44e4d316624c7f4bc11b35259c9e91d222264aeaee3b85e4b45dd33)))
(br 89
(k 1 0 0x0)
(br 117
(k 1 0 0x0)
(br 179
(k 7 28 0x5bc29e5144e89734c0e614526c8d85f1aa25cd323a4f8910c316a5285a93a29e4087b04e93e3543c93d28a3045a88132c27c4b85b13a4fc4094208d98634c831025c88d8d31dc2d4b149c2363997a13e4588d8d32ad1f27252c49933)
(br 153
(k 4 8 0x28a534bd86d23a49cc38bd)
(br 151
(k 5 11 0xbe4e48993f11e06714a1ac549866fc4992511e22c77)
(k 8 29 0x30c8a87313a4f99310219c25ccb17223c157564b995b2d657d772de64d1b47c9d88d89f95312e28c3b85f2765744e91927c07126cb50ea18c2d4951aa284518910a509134c5e825cb5142514488751c41cc4b9821ec0ae4f9461064d8cb30c34cb106093f20c3585f13616c3389d1a65c832c9f14a2f49f85f27623c4e8fe06193e444a31361825289d1622844b8991dc1a64f899204b5a3e9380de0c516a938c32ee698dfabe24e1b8a48ce56c5c8dd04d9a6659230f68f847cc30ee26c918733262b8a10b64ec9f53c9280bd12e4fc38873252294c355c3d87715734c9d89547c479160d30830b79a665a4e1964b94514214a354468a12d45e89397260c35861ab61963f89689d11e2e450a361065192527ca912612730c4ba9608c95f2824d4a689f30c9e95d29e3b9274e403b9a655c38929222464bd8bba364f84fb7e284a59390ce23cc324a32cab)))))))))))))
(br 94
(br 159
(br 107
(br 141
(k 8 30 0x3f9510812ac24aa8a466bc65d9b2e6346aa86eb0e10aa08a89251514e54f125125282a887a2a25258915124ab686044ecb11824458f1844ed6f05994a2654b125246504c493b022564214b295b1825bcb688911e2bcb8891a8e26445953282444a2959276a887925edd82952544c12cb688ea9e4ec4f8b528e4bc919112824680ce4da4a5bc8993a151234428c31368f8a096b246564339254dc52cac96110a27c1c51f16172c58492afa22630c4a89f4e43392f26e4f44d9454d423c20c4e881494a782751f1ec678929472cc495130b32e2a082d82b90661c8f98648c2c2254c316a4f4a786b13a4943ea6e0af7149b93209f30c9189b23527)
(k 8 24 0x584ac8a38b728a2ad1f272968968ae9162e46108b16c47c7d11f1612ac50c9e97d2764d53911f5a45289691f564c30c360412e5a87b0fa2ac58a460ab24696a9e0aea3e9696f27a23ed887d186604670c124625c9b95d26a44d712a205d22c2c52d2964f4339234bc4d481051139172589b53324bc9ba4a2c24748fa822a22dc5c9591325149a8aeac22245854114147c4953d0ab53c66c9b1662ca8e855ad65789a95b27623d110830c31324d8b716627c5a88991f13e16c5b8b927425c7b13d23c5044e8b949426c26d1f2962741b52509ea965c95e04b9251aca08b75aca8a6e09b5ec9e8ce24a1b412e274209062cd6b07f58d6f11f036ade47c608892b2514a88ca584919554ed27))
(br 103
(br 89
(k 7 26 0x1a424e5bcbf9495043b94b2e653cae8851bca193714a0ca1121b88f12726c588b792a56cc306926e96858a3a1369183b84759c24a1bca4a365746709b2dc0d51bc2b86716227ca287912a4dc14a825d8518af14a4e48b0c30851769b8a624a46d2f)
(br 137
(k 7 20 0x5b95324e2ee5f4a38a0a4e146a785852d2dcb3897aa248c5051d1f42822824d8b65f4a796716e3783e8e224e4b49d18709b3262744a86b176a0a362a249c8315109393627438a360dec78a52222ec28e4d96529256d631114b45f4b749449c8d88d1ba2242a8a8a9e274528b92969b83c8dd0dd2944a854aca25c5c8451622bc41846ca31c42c5250af47c3d88d9360e2b3893af656cc3)
(k 8 23 0x9289393610d4328e2ba3b85b092a861bc9d2925048d84f493a3a16b5045895b4945b88ea8628288a9e24e1274454f4d428a999491114f52d1434bc0ee50c9b1433ac5d8a30ce49ca3a4608f2ec11d162479511868d9162541e49f13a2dc4b81485d49c9184b8a529e9988d94650c224a09110ee5148314f23aad88891d4b42dceb4dc5144b55d2c2336619410d55ac4085493353c26c3e8710bb494a0a4e0af26cbd8f611d26d5b09695e1369393727426c938af1372eca50a50a930c63c9b0e256c6b14f1162f64b9612ba19c259372b61acb91252820234dcad9862e41dcaf46d1f)))
(br 117
(k 5 22 0x2a22d4919351232e48e96b2ba2143d84da5e2ec3e9331564444f8c32b646c41895)
(br 151
(k 6 17 0xb324a504a384585bca39512bc598992ec5a8a8a824949da2625a554a496724a2e43593d13e2cc4d95615e9985ccaf46c9195b)
(br 91
(k 8 27 0x13708b2b2514a18970478b92bca88ae56c5049b3022ed3324a1414dd651230b91525fc9d96513a1843894f15e5153330e23e4d9812ba2649284da825251d13744c23a53cac88f2b6524a08a926e8f8a7a261c49c92324a4449da5a1374749f15d23e554bd93d0c1136b58b0a824942e23e9412269b83584ea4a5c88e84da8a4dc5ca9e1821b53b49c24a504b9226264b3040ade26e9985118222c4c98927656cb094704087d2b64ec20a3a444b08991164949aa3e5244455116a44ca5)
(k 8 32 0x25286354a987d1729295949ca794128a0c14f4a78b4a4a8e892a5a2862cd1106a9812be4b460a4e504be8b928a5c4ac961222c382a2598832369391d25a5bd772bc9d8ab2921760e28d81ac9f0af1dc2bc5191e2a29285f49c1dc5790615646c6714a2e4a089d47c23624a599590b924a9e94b2bc5592d276584a4a7259446d5b11f1562e4a596b29226cb38b3272012c992cc318610f61f45dd1f49c9c88311a166618a931e5789d2b64b814146c4e8a89113029294549cae9910892d4a4811e30c4b97693a722c296893af6166a785311b26c4595e2ac8e9652761868f95b2ee89823ed8935322564b891b226604b295b2c2544a091130c9d89d55c09ea36524b0b3625ca195b25a57cb295d30c9294111f4745c9132965aca78b32729b9230b78a19768f95f0b648c4e95b26e998282544a28b3139574c79613965acbb106172a58b596a1412cc60a365ec9da4e48c969331564f4a49672b647d47))))))
(br 169
(br 117
(k 5 18 0x9b22650c4b89f23a5acac94126a4cc9395b06f09544c4b8ab2964cc8e94e23a9b889aa22268893b)
(br 107
(br 141
(k 8 25 0x2d41c48323a234a712a06f1164e9360bcba9491860cf2758f1722c44c81c4c119e4f88c9562f64d4419511822a267ab618228abe95928e5d43e8712921dc5c8951622644f84dab62ac4191111444c238ab58c29c61c8b3744d4a50b507b53cb308927a136a48a519e66c6548d26a36e93855a4a2b6c38bb89a99e8c8ad871166418ce1510a529e8fa4e5ac2948cb8611f5a59b14f52449d8114f29239852460b5e9c88c92f24ea5913013cb36bccd8830c25cd3d14f193504b59391165249e8b18b3a4e53cb69115bc4f5812a21823983787b2aa53dc308366c0da2088b14155d4b11ec28418a3a96928b994b14b4e5770a52acaf)
(br 173
(k 1 0 0x0)
(br 187
(k 5 16 0x13612c4795f26e9685506ea968c8810af1c43393b24a514a7911)
(br 110
(k 2 2 0x1c519)
(br 69
(k 5 13 0x6f11d20458d6b26a53c5a55911f50c4dd3b14f2945988ca8a25a89911)
(k 8 28 0x44c2751f0558b192e494b7a3e52c1ec97993136474a2a3212c8895e2d26149e91f4ec4bd4f0aa87328ac9867888ad2928770b7af6b98b199359c5b56103b97b112554c6ad24b4b9bb22f6a789d89b50c4645b57b51c62c5f51972c13b29c14e9d95e63d1934658cd598b13b24a2b83d92e0f6c187309b33cc694712a20daf092ad264c205992a24b44f8a78450caa28c31690f639858d3b1863047947c0e625d690de5bc418b319e10c6b07b166494b908306090622413a6092e59cb198f27212ec38a526c618b311e5bca79735ac0fa2586b2c259c4643e91d26a4b4ac9611ed4b16f44c2045ed1f0a750c23e5391d1325749d0732be5ccb189768c3165c57928eaa94f073282b688e9720975ec3c9412762d49684f94a274a8a4a12e1cc6b0af2de53c6791e0b1494a8a962964d49c8a0b16544a391f09630c47a2623210624a4b93928e61c9b29e5cca5ad6c2a4e097162678b30ce1829d94328e2ad37))))))
(br 103
(br 141
(k 7 25 0x5149ca9e4b49a95529232a8f9412ca0f2539330a75441e4a896622c9e849d4f30e22cb5ae60fa1985d54749411c3c88d1ba4d4979471dc29ca0853a9e51c99afe12d51ca8ab62beab80fa28e24a9e2ea8991f5040fa0cafa092b08a088224e5855f12513549d730492c2d48538a3a82308a0866092c08a398224a14ea09332b62d2565a754424a176d7a8e3b8a894555c458de135089232234bb94536ea38dd44cc988b27a55d4b)
(br 147
(k 8 25 0xb6d389d44c972ce14b23c4a9670c20de4d84d88e2964b8c31cc25c61a860e65ac25c9d0e21e42197326e1745194b0d653828c3b08e4dd4f08c91324a374a89369c815559d1929e6bccb9412c2564968cd94125a514e592544c9a8a7a8e2cec593614ea58b188126a5bca386f0e22391d0b1ad618c2687914a8f95e0de15e53c9bad630ca596623226a4d93e11929c2e24d51f162604609411935e46193326c2d94b09b28259af623a1246708f986504998a8a4a1122d96307d4dc1124d8c611326d6709b50c4f837966374bb)
(k 7 24 0x13692a724bcb499327a26e8c943113474bd85d94726a5ed1f061a5a51c5c9452ceab88f93750426d4f05494f4b4a89435ac12f2c65ecc34b44788f94625aa59870ce29c5996729e2ee8c9161762249793d116474a29412ae53d6f14725aad8b58295772d655c3d98216c5d97f29614ead8b594f59c305371713621f4aa93925a4086111d504182a7b022d25048c92d08a588c8971326a489aa5e2b24d4969a325e2e2a294b5442bd4715949533)))
(br 173
(k 6 19 0x26615634e1146194f4cc2d6a897d2e62e452a3609e338bc8970c311489883352b388f04551c1789d26e8f82f28f89727a4645189b2864eca797b30c9b93e61c9c8b3)
(br 110
(k 6 23 0x62c4b91649c2be20cc39970a65fc61d4f26655c2488b11447c8f31e58d1b2e633647ca297f25e5cc6b0b65ec4d9431372ae25d13)
(br 143
(k 8 28 0x15f03c885226448a931e8d87d18a0a65297311612758cc78bc9635dc226b19560538c12244a91918a8d8650fa22976176358b68a51166d4d19912fe2544e8a323a154349492261f4a38a70e6478464a54dc2548d80ec609862944e853116539972ce23c2ecb395614ebb8378fa182359374cc29c5e4af18218a29cae8e214e3d93711e4182365388f5a42783993e29420d6b1764dcae9630d662cbd89d94622cab814a538c130c4782f13a5acab9374cc23c6723a51d930bb2d6204a081e4713044bc8f0a747430d1313a1869b8550471a4a387d4b449c5787b2c60c69986b0a92265589d25c2bc53846cc131e354548770fa2048988f14a3788d0255632bc3984a85e4b8711061ec4e8ab26c46cb9)
(br 85
(k 1 0 0x0)
(br 153
(k 5 20 0x4ec5442ecc79592222329d8432d664c2d89749d671065249e8b92ee5fca3937)
(br 137
(k 6 23 0x20453cb313626a0c12cc236599029c89916f494968b128211b2cca5aa224a5449c92d0722287d2bcbb83d86b1362c45a8a898250c5c844aee30a5286f30c059976a38972e659cc68c32bdcb25e9393727622ca2965)
(k 8 37 0x53c29e9c96559ca58b12c2544a2802ed794ed732a25b4a096b2962e64ecaf34646c6a8b523a28ca713665cb311b2d64e4a289b12abb8cbb161f45cd830a08aeaa22e68c96665c9d92f1629285bcb364c4b8538772a24bcc18b109d8a2aa252c3994e63cb59834644654f0b326c2d85392e0a28a2604a094e184675771625d8c2ac2232504a79113325155559c176528974dc0b363cbe93729c4b8b52ba5acaa94129e26c8e82543988d12e5045295e5ad6f26a564c131a93816a8dad253d4911b4f453c24e5dcb32bc8e93d26e3052d02ee18f272584a7ae65395e2e4c9857a364bcb489b2cc53cc149c9e9492fe59c4b93751c09d27c20c63c6bd775ec2d89718266c2b96b0e610caf0a728e6bc29d6f0b65b45a97614a4952f49caf85da6e22d43))))))))))
(br 154
(br 97
(br 107
(k 7 19 0x14b49cbda2626e9289b2ae47c5593923225e1128f889a4e14cb1867a6e1044288f8e62a259c770dd5245246711f26c9291946c24ea59632724b822461137304a79572324945bd112ba25d3d1a91614bca485f286236898b1a3e25a5857d2ba494a293927653d5b)
(br 103
(k 8 26 0x13747c9c86729656c478a717249c26e5388b15e52c519272b64e429c8f2f627a4649f0b626d1b13925aa183896623e49c7594b28a5442d97b2724b84cd1f59c0c64484192e2541c4b314612e5383fa9e4e41c48f11b2e51304126e92859d1f22653c3f85f1165e433919292544189392b226e2484116623c5c8a910a2249294a26e08b2244f8b90b62cc39a365ccbd86713753c5ec8309f24ea594308913e514971d629e1462a537032104ab9334b511)
(k 8 22 0x12f08d8a714a57a2656cb9893a9e17944d4b2664eca4925057a4e8884da3224eab96303f8dd1d656c9794e9b94314f046caf1672ac772261ac8913624ebc82bd2723c2ac5f1271ec24ab194a2e41c4b79132e65e4a495d2b250ca786b13e1fc559ba0e20aeb39274cc304a892d226538a288da4e314468830a74ec5588b09f4b45c8991465aca18a916a23d3708d8a2a222353726610c2789b29e28d5b15123224e888b92c230a9684193e50427c2f0f626c9747c08d8e29283fa6e2de0ae53a2614e6089b92e26d271d656cb3)))
(br 151
(k 7 19 0x5ca262f648c32a8da7a9394f2ae52c9994326e2668f8dd2b646426c47c25ca75ecad853a3628a9984e4612365d89393727c29ca51192cc46c9992d2324599e0999762c657a8a1043889b17253cab0af2ae0cf2daa09672fa8d9a917229452d7914b574a789e96949cd714f3ac49d25)
(br 160
(k 8 28 0x9285bd252a255429d132ba938a89761665b846cb7a4e172172a3a4a574bf88b2a2678a88544cf44c9eabe2e6ac85bd2759c2ba5a527584a489ca322360b544c6b97b37a52cb395151cc10c5a725454f15617929e8994751414f2a222cc28ab31657d7944d2d0c9a36ad8a3a860b72d22ecb3af65bc5bc8b1ae2aca385154f0645bd432b68f88daae0c9a36c687711b27cd096724a544ba8a915628c4b95d16e2c25d94f4dc2e4515272aa5248d95728e29cb195b4cc4dceb)
(br 153
(k 5 13 0xcf24e2ac609512363acac8a528a23e5d8a28a797266c528eb24646caf85b1563d947)
(k 8 24 0x5389b82764fa4e246898c128a584ad89b15ecd96e22c1e51b09b0a52de8d8b92b614e2644084fad220c47d451724dc9284949f48c6e95b66c49c27d1b2a2468608a529e45827c5ca4e4649735c66c8d9274e41ba6b93914a558939373ac236102938cd8813049b95b1ba4e4d7156464518d203993d49c9c88f1365744c8612864b49f03db36578eb2d62229291319e51cbb05852711b4945c97311e56ccd94f28a33ca48ab2724f92d286464899472cc2cc59c59c4d94e4ed270692ec575630bb23e35c991272d45bd2504f91f24a136a796b49c45a2217244cb89452de55ca19492d24f54b2b646427a4942d42d4c149cb89371ba182d096135c5c8538c216a16a59a2202cecaaa25a89528a5544ca4e55c5491f1765785a91a0f6494c796333c5bc30a4b46935c5d91119eb5a360e63749b8ab28a524a18cf127304375132b6464b71273ad89)))))
(br 68
(k 1 0 0x0)
(br 164
(br 143
(k 7 25 0x9b10255c558af4bc3086791b44cb594f2c62c25155915f1c4102af96225aa38a394556c4dd3b13337425a5d87148c1f4544ae92d1061bccf156294aca4a0b194a8d93e11a08d44d2d2dc114679471752d251d1b50428ebd92f2762e4559372da22c528dd24628a4b96f0ab26ea195f16e6b826c971aa33cb192328a4dd1d)
(br 107
(k 8 32 0x578979370cf51c3693b0a787f24a51c679552d610a4d8835444ed3915665d23058b02a58589ba27633c6e92d184214a58b12cc5c83f94a564408ada828d8a292e11b55c9795d25a2bcaaa3a15e48c97a8614f1ba5c4c39772ce2369795b544b195712e184499592825748991d17950d890b30b314c4b86114a204a08b92b25142091d5bc2964589795eaf8678a7a3a4b426d410f62ccbc8a38e257433d452c61369d95f151294a18971510ee515135b42bcb7)
(k 8 38 0xa795e2eca580dd28a978411725b48e96b34264cc298624c409591164ec52a362a2598a329cb195725a3ac3ad132ee15116656d2f25c3753311351c32e97a8648c4ccb709c96e44c594eb25a2c46192f2369b88da82028ea894553c45a72474a084da5a4f4b696331e2cc998c98a72a22c4a388108d23ad797d0f22a2528950a72cc75a6e03a172a392f116bd8aa93d2a25f4af94755c5949e88d082584978a5052a6ea886116226ea0847ae619cad97b16619a3659ca188316e15146c4dceb0eb2dc29d7b0eb50c14e8da3a296418a295728e59cac8b29d69985c96628a96a461454bc2ec4b51b4dc4bd3916e58cb385b9372da57c5d8972b650cae8610f24b51d12f5049194744ccf0a78c323a50d3905ba9e99853a820cf1f52d0972ad25)))
(br 117
(k 5 21 0x899392d65646294128e544b69852b64cc8897327a20c5989f2764dc474628b913651c8887727a4ecb7)
(br 147
(br 110
(k 3 4 0x46451c9b2762662dd11)
(br 103
(k 8 18 0x1ac5056708f2ec73061a3228cb314b1761865985dace2e8544bb4e40765ac8f16620c6b85e1763d88c93727c30827d1929c354a293727a4744f969266a7844d4b16662ca786723a4e44f9720fa2e49e91f1a3274514a72da2221782b2a299d1ecd097725e4e4c594144c28aa093d2fab088e9aa5ac5d8b75ec18c5ac6f08d20c28ad491125a5841f4505452dc5557d5ec07d5e4a093d28e58d7b17223c9295111c5aca28bda6628ac588eac62322d9550b92c29e95119b49459ace1024f4a88b30734944297d08f8caa288f2ec5442cd132c25ec96a7227c9b)
(k 8 19 0xd70af52c4448e857a8a29e619712a25283daee11a2c4a88712764e80e6b49ae4d813b23a5394a1028f85e4942297616a1f447ca894a2822d84b91e24a5d85854144c27d4f1614ec6b96e1766a8294b70a559c52cc313e9b84b52529e474a184d9434eca085acbd8bb2bc5b89710652c9d8a51aea3858585185504a88b724a4eca7ade51452ca19790b1494a0ad22ee2b24e4d5276504b8896ad2514b0a7a0be295372cc0d766c4996f12a2ed1911d4dc329a114550c9d89b89d9865ac4dcd713b2742ecb715926d1f0d1a3250c9b9a12cc2d69c89b232514a0a2615f2749d95928230c5d91d614c1)))
(br 136
(k 5 18 0x24a29e6794516e2b6b899b11f57c968b3a3219e5d896aae28aa59410dd4ec4645ca8e2cc898d7)
(br 89
(k 4 9 0x11912f19e899432bc5b9370cf28c4bd4b)
(k 8 30 0x226614b9aae26cb182dc58a5a5ec6e9692d656c208a515e5d88f96150c5c8b89432d26151d11323ea784e5133025c4b49612f62bca32aa25aa385bcb08bb4b497a8214e53d3d13727a50c50ccf59c12e8ea8a25e53c19eb786eaae8996316e2d651c3497b2b651a3211353cb088b52c4dd3b0a30b944d2508e8c12d2504b712e6149e94724a2c4a893b13630c9789795e13a2bc53c3d8bb2828e96306526ca888ea4a354b589b91d5646e85286313658cac94125414a9b90624ac289294551c2b26054f2e4cf0adaa29688c959040a3a4949e92d2d64bcb495618a4e84096215ea89410a74dc4dc6d27635430c7b04d96e5c89788d3745eca096b04d8e68e95f0d56142e8ac8f653c9799e8fa6626e26e6089799e4f84bc55a26474b589b29e5a4bb93d23e25e50c55d1f2b21eca08898b6272b188ca8a25e9b95b11f4f4a885ad5726c1ac7f25c9d92511352cd7))))))))))
(br 89
(br 115
(k 1 0 0x0)
(br 159
(br 107
(k 8 25 0x28267a36524a195d25a0b923a2449c93a21c14a52d272a233c428972ca51c53116524948ab03299e26ca497b13d4d455a369284589f15625c3a92d2824ed111434540822ac589592e2294ae82f19e2243893a8981364e92d0ba2ad250da224951271d62ac8888b0a513c9908b13d0928ce31a365042149393623a38895038916ae82192e3625749d87510a44cb691d13e1e42487128225c7f22212aa68ac89924e9683f836a265b98624e10a8d94123a2ba01f5152d44c4e8b7162204a39822be2dc9b89511b53cb094515625c5c8c122a49d230a19061ec4b84f84192e1ed3d1462364388b12a0aaa784b8e2186448208af1162844b8a51fc4944b94729a48c9e936172a489911b1d65583893a1324b4ae8ab44cb5)
(br 75
(k 5 19 0x24a1692e460cc30ea5045a96f49ca49470af44c4bca19361fc919370d62ac4295b)
(br 76
(k 6 22 0x8711d3543554311215d2ec8e9114f43885d8aea2a5548d86f254167355812aa0bc3188951caf29e1dc0c61c4af1521940589510e07c418ab1d622cc31475244283693a48c9b84dc573143595b)
(br 103
(k 8 27 0x9e91d16d26a284a495f2864f49194d26e2928e889ac624488a4a17656d671252dc2a5450f22be54c888a595d2a6a78a893626ae38b091e1aab394300894a444bb1252de50c9bad627214f46c6f136244889610d55457d05358c444a9b2e065544a594d16d2248eb560b2544790a991ea389ba5227abda4e11352cad89395e418cb91d13a4dc57c9395126a0dab6a4a0da1144189521c5b5491275745bd4d50416e4946f26e14c5d8b10d22b64892323a16ea0a5a1492725051d28a4a4969352a2272a188eace2dc578832ba45892889a5a97847423ca51fc49c2c427a8e83716c43a6e56cbba362362791114b574a685295e4b44dc0ca3f90e4a89b91d1364b4b994322c44c93ace618a985085711e618771466ecd589ead666c9188e9162ec30d2f09ea4e30d1b16e51d15)
(k 8 30 0x44cbd8890a12ec9e89b13e2dc2bc3f98615e92857a823ac5196b29e44430c2046289d1bc4888f1121864a8832de13d2a254c9496122250cc5356244508952825bc4d93e12a2588704e96125250c288912d623c14887314a294a2ba1aa929112ce50430d6b10e2986287f11d13e505250960a64d8314eb19c52c1e4a684528a4b49e9d62e4438a10ea44c3389b30cb70671866083789f2223044896b142294bb12512a314888c12265ac23c3d986224438a52d428251cb489b222b9a760fe3ac51947182504b149c24a2e66a94b2d6305271866fc49c9290e2da898b796b27ad58cb92f59c528928a512a5d85aa8e5251b12724a9195b)))))
(br 91
(k 6 20 0x2045591328a3c8ce528628fe4e427c9109f3ac3ad491152a44b4b1916172608a4a8e08b1fca49ae33c4b89d)
(br 145
(k 7 26 0x4bc12e28c9f10e5ac498b10b929432d251326b89399e0c113d2e4a8a6a314328d51565ac4caf60a719d6705c94e27ccd9252c6b780a54f44c86513693a6a51c4b97617245829c5d8c51222aca48cf28a26c5889aa5e264bb8d54f417635cbb8c11aa9e9953025657d23261caf88b24a51c35d4f46c14e6794b24a8e89d)
(br 154
(br 107
(k 8 23 0x92a4e08a1a4214678ba2bc4591924a5151b0c128a21c3051b2da1dc8c88144c18633d1b2724a4758af0aa1a44392d1b424e4dcc11d42849312f2ac33c978cb28a24c34a8e25e28c8d93226e2ac9491927628c60a9e0cf1514bc4c8af46c4bd4708b204af93b29e13630c3788307f1952706199e8882652732c265450812c656d391d628ca50a5067a4e2e2294888c14f4758ba106578a3116454388752e428449c5c92526e5448894a30475a9a27a4dc27cb78a508556c30c4d10e1865585587a4e44bd1508651c4ca3626e2789791522c30c971463ac27caf1110954dd4d14d25a4a48c91153cb5)
(br 103
(k 7 23 0xaf12519c9e8b90f203f9869b8772a657cbd9a713621c57947053a7a44492941362694294951525a43aa4e1865ca36226a786193d116116478619471168d8b09728a846ca554406730c5292510654430d6b29624a1bcaf12226c10d3749c3429297610a5188b57445430d1151429ea193d26e494a8a9a0a8aa65082e97246c3a83d29620d390a112744d2d)
(k 8 25 0x5b49794a226618c11262e424e1025da263149481b4a529c608b90a2a4e59c4791130a11eb697330c254b589b10266c5bc9312729452d111272964a4b79962265c8eb53c12a93aaa12f1530de36929106898b92f652ca28eb2aa4b5472bc4bd4d2920b791e2de5a45357914d544a714d2e5271364e52505392516a3694118252c61a320a323c579154ec44c2d429d2d26e23c890a6222b387510a226528770ca26c4b5731135244dd551722d29295b2328d82264a8851369392e0a717630a2249b9612c6a69ab0cb4b44d8851825752725256c8a9432324f82bcb98b09020c346ca888da4a27cc50c32d42d5410992142762e94b34e27cb185c4a72d4b90c34a418a8d8eb4dc1745cc59c4995e28d1b0ca4a49b98224a4b8948eb26ea78a88a722a3ac5c8c132d272229e8ab)))
(br 164
(k 8 27 0x954b46b93b0b12b2037a5a1e44286524a4a54f13d544cf09a18c389671762e48ea365346280af29d1d46cb694d33256c4285051b2ecae8b9a5a336a88ab0af23aa58b3a522964b57730e15e0de5a45a96525256d1b2de2acbba2629e9294709b25c2d44d9ae9785bc5a94718635d2f2962ee8e9852c64e54312d2260a9474969ab1461dc0de30ca93542c48f0cf27c28ca71725849e89916a3ad1b29a315371471134b433d5f17652c4c8a72ce2a4a293927a4ec8e94d12e31515)
(br 107
(k 8 28 0x6526e504a28a529a474bd9612b65549e94f09b49428c58d2f1472da494559851068d8a5a6e1d45a8a59865151908c98f22257abe04330c5889d07b24a224298650da196338a286746c4d885186678338af5042bc990ea2de2bcb506f25c4646189922625d2f0a694a24a8e8a20a25bc5193e19e226b689b33e5bcb991d56451c09d33caf196474c594d2be8c865a525ad4f183146535371292de51ca784ea4a96a4e162504898ab2224ecad94725e5ccb096d08625a4494506f52c4b4a329a19e9b8971164a82645cccf13e10ca792f26e9395f1565dcada861322e4eb)
(br 155
(k 6 26 0x27c1aaa696d2ecd786f15164c19c9d12a056278c123a28c4648e8cb33c2ba5b46087729c5749f28230d2949c1462eca69af33e57d274b4bf94f2ca51cb18b1a5e3acad93d)
(br 158
(k 5 11 0x4e45d94728a50c5892d2c254492817d29d7312f2a26795e614ad88315652d1b)
(br 103
(k 8 28 0x1aa2268a95e10a2a4464a3a721e42d95111d4bd1b1252ec41846d1314a2e4b69152c6534af8c323aa585151325e2eca595128e968d588350c28214a5086f07b224a6af6226c58bda2a14e2796b06f52c4d8430438f65188986e1ac25ab682bc9d2fa564b588710a6dc528aaada52c565411bd1b14f13a328579190821743696d326454428a536e5345b057a8e2329c82bc528de448968b61194e4b5b56574c5857a964bc44c9b29a0f652d6704532d250274892bc438d50f22e4494a525a214530d50da226379672d62ba5294d14b5cc8c98629624abe9592528e82e46f12551c2e8a894a1e4b09760f60a7186354298332bc2b86b0f6214472a25ac1584350c2bc2bcc32ba13a92857a820aeb586b0a31bc3a88520d2711b23250c8b)
(br 173
(k 1 0 0x0)
(br 146
(k 7 23 0x21c2751104ca220de474d51060de6286289d2365bc9c94a1c4af09f3ac4d8c88a129a488474d525c15eb69110d55643c82d08f2945d96a2f22824449f2e411eb994b29a15e5048914157ca188da9e05329c4b91127c3589b2326181aaa38eb23226d872be30e9c9952f213a5298b2ce5b4a688ca822dea182bccb25c61aa231e4652f0b92c527)
(k 8 27 0x43aa22444b4792d62828d93b2ce14a8e94f09e07b44cc30bb534a18479060de4e85d89d30414a3388709e658464bb12a5a86192e13a04727c4ba865c8a18c53ac1d6a79460c294a4549d8eb29689825e93a262746d1392326a8b7ad60914e4b592928a3048a88b27630d7309394e4ed4d09d56451511094a325149d8315392ce354ba9452c644d791365651d13e2644a54112730a9697f08c85eca7132bc9292a262d2716a1964bd131af5642c293a2a4445bd6b0a710cc189b06d12a314b3976186a0896916276af8eb50c12f30c4d96b2aa3156d28a5e44e9731822e4294bb2fe4751b0bd82b9932ca1bccb5f407d8f2c6444b588b1d622a44cd7a364ec21865b065dd4f12903784eae62225aa4e8c8a7a363045c8eb0b4865afa35462a4e5ac4d94f2362e44448a96a30475a26232a092d51caf)))))))))))))
(br 84
(br 115
(k 1 0 0x0)
(br 159
(br 103
(br 77
(k 8 35 0x254899450d522a5144cd1f11324a2c469a9e5b44cd4911324a968928378fa4a89f2bc2c46111616275889ab61162824ccd54742c4918a4a6649c9a9ba21449c438970474944a8771ba5284cd251025c44884f28e564979132be06c9c935246534a183731a5f48a8eb13e11c9396d2ba2bc4b9490d50ea44c488dd14a8e8612e456c35455cd312c504b914f0e447c4f97763cb388e861162284458a30ae2145c90e23a4b84a8fa0da8893506d294c308528a10ead89196344c2b88f12a4b41622046514734c0a2204871122444e45b246194998de1271bc531166a84754924e0de51c4aa4aa68a0972374bb)
(br 110
(k 2 2 0x48d37)
(br 137
(k 7 19 0x3794524a0ee2da8d95f2224dc529860fe1372847710e0ec355852ec1dca58a157413a3b8a525c21d5b06f14a0de284530c225c3188d11c10e2e4c292d2ec46c9511a176938971ac65cb10bb1724dc938a525e56c8a8a10c21948f07b2b65dc9a8ad8b689546cc9b0e2045894b07f23c5292353c10a24421cc31724749191114a5d89d1621864686a91b12a53ccd9672ba52caf5cc5b84288f17625443832962354a3)
(k 8 26 0x5c88e9a6a7a3624a4dc8e8a78af2fa8d8a7a92b9893a860de1c44aaf61a6b58970d515e4744a87129e4481948928c12c578d525a27446811e8ea362445788d2f64d4a18972e48b17b1765b814a9294923a2344591e758b983225dae64744f8b747c75aba08b24a3ac7748c9789b8c395e2922dc3394725a4bc8a91f2d659c8f176112a189714699857849c8f87b23c24a2dc8f4cc4f87f11b2bcbda9e554a192314623e0ee6a976c284e4a091112e514a49470b947c9697d25e47ab612a25c4695b2661dc8e8eb08b2bcb10236cd96b4dca89152be6146989bac62c6b99391d65eca59431dc1b92f26619c4b96724e56cc3))))
(br 151
(k 6 26 0x1dc2fe23caf09958c3d97b2762acbb95708e59c458294bb22a5447705e26a3886e8c31422349693b22a2644596f0ae1fc1784713614c870c53ac3149d44c6989713e1ac5a95b)
(br 117
(k 4 15 0x474938850fa3544a8c513e34c5594923620c4d923)
(br 91
(k 7 21 0x918dd22a4b43693b24a17289851cad8c32e42e5332a2454488b1294194710b91ba5094508209394a4ccad8774dc890a88dd156529761065a85c91e26e4e49393b1462044783b9ba2d54f0712742eca784e94b11a2acad9152aa5248f08350c274770b948cd3)
(k 8 31 0xbb25446cc511a58c8aa2613644c6e88d2825556749ca6862a9e1064389d2bc4586b06a8a51165791e27c24a44ca38c349cb92ae1864b8a316a48c998ab29256c9b811d354bb186939490c3454ad86aa261ac49c831421562224492a1aab78a79412926a4ad88e976a2850cc34cc2ac1564548893324e5787f14656c2ac7b27626c459861ac8706a9762ad3709518a8d8578bb1471766a98f2b64dc388a110619443850a262545191e03b95657889a364681764091b0e224e4193715e30c5093e51c2bc8728a3e86a89291e15129e61a361ec408871562348503e8ee254ad85711e26c9d13518f46c3e9371562342e96a22a918888699371164091b156514a789926621c4a89b9862d4a50d50da2144e88d26e20c9189196a5885089f13653c8d8b522a14a6184391a2749197213325a6a49b8b930ca292737626cbd86b2b62c45a89d25d1f)))))
(br 78
(k 1 0 0x0)
(br 164
(br 110
(k 5 22 0x4cc5ec9197d2ba5fca28afa6e1942a291a664d428a99a3e50cb38a196e2823599e20c558919965cc978c5)
(br 103
(k 8 26 0x4b49785acaca5a29c5788b16e50d732ce1a68f88daae5f4a682e49cae6574a59592861869683791a2dc574ad9392445288d9625048fa3a0a723637661a3e4d85388ea72918b191d226c28899872de1bcb98d32969283ba8e2a226e8d9d614e1869691b0b8a3e54d350fe4e515065236a28b1857af657ccd8a52fa1fc4598b2b65449784e4494a7126294a88a09728994746c294d30a555c5bc29c588a32fa30c57d1f2de22c2d9774b4a6ad61695b492b0212514222ca8a364784bcd323a3229693551430cc098328a51ca896f2721fc588cb22654d371450d5454c596f14655c23c5896b14a30c89a36a582c51b25a918979233ac44cb753c51c354a888f53c8d8a88ca0faa288aaae29e968a78cb28a294478b708f1365c84d94f16e23c5c8820af53c5308f06e18cb58b717629e5289b08d34c428ee8f8a6a462460ba4a8a510a46ceb11b4dd33)
(k 8 34 0xbea9e475252de55ca894b28a44c4cc7b2361714548e83548d986474b8942604a08811153145bc8d88db0e51c62b76236419452a21152ec51ab622a5288f08a95e4bca89412ce28c3d8bb2ac22a618a513e5059714d12d2bc8a9a60699aa53a460a530c479622ae10e5d85d11a29c559132d42848d97229e15e2b2a6a5a1a69d8c32b62e4a29510b948c3f891976294cb0968b392251d15194564276a69151564d8534af11a21cd095b26aa788aa8a1565c8658772944546524699a3e28e26c16d134e444c1963544f95e0ee5597b2fa34c4d8a309b29d1f2de52ca39231392e45894516a4b846c7d29a75823450a9e474589412a24b4618bb16a514be96e17632ca394b1364b492ae623e4b47591b25e25d37)))
(br 110
(k 4 8 0xa733c8c85ba661132bcaba362ac4c8c5)
(br 91
(k 6 14 0x4dc758ab2725149695b22a2762bc558b912726e619452668f893a8e23e8c8939372c6898468b4a3ea0857941266244234eb0c222cac9250ba514cf)
(br 90
(k 5 21 0x27c8984d8c326e48c2a91311a294a28951722648c8712822ac448cb47ca3897)
(br 103
(k 8 27 0x25e28a2249988997212a658a7136619ad0a746cc49532a20735c48899730a5548c92535a6243d89f11254ca88a2a9a46c408a117226caf12f02e9715b45186530c4589b2141d457a5a10249c2451b11632cb69190b8972a788f1514dc454eb0c246849c24ecb88f54ca888b2ae4648d03b973136464ad88f5b4459572a255492a364ccb196f26e05791a18440ada2146d1d656420945504544759412865141424a83d12226c3a9864b4254450c210a4943088f28232892a660a52a6b68a128223c898b96145148b12d2244e49b86f1d649c96a9a464bb)
(k 8 26 0x12f25a4544a8a396928253c9d8a0b0a4ccaa95114f4445c8eb29a0a55b453d4d11b30c5c8ab1d64e5252bc3a84490a48c54c8d8812224ec999512b648c528eb1a646844c951272349987524656ca192e093a4a5788514a4f9570a792253450a3219622c14f1b4518650eab7a4a0da99899142504294950a52ac27c9b10a24e4cc27ca50da504ad83d30c1b54709db1e8d8558a089f1965443289130c4791a2b6284a791328a2941b46f10628c4d92321c65cae9190c34cc5089b25c174314af2e44cc6195715349c30cb909925430d451850bb1b51b29c091224c316d24ed094f22a14e898a892e51491a5a8f88891b092a9a46c4294e464919411513ad37)))))))))
(br 79
(br 159
(br 143
(br 138
(k 8 23 0x56cc3236b09232e64eca288b0d31c45cb0e1423045297112a4482eeb09864c8b70b09765fc418abab635ca993b2b209254cac971162644c0871276b6aba09a92ac395961411b565353466045c911376d888d945159186b08b716d5c4d1a921595745b97b3465cd1d0bb286182284488d530c378a9ae618626d110bb1ec918c7a365ec770bb0b911e2dc6a9862a69697d13646c9197b4f41a6618619ae08b35c579725241722d96e1723789aae61a69185b8d74ec2ad530d335426c5799e0ce4784f54946d4f)
(br 145
(k 1 0 0x0)
(br 85
(k 6 20 0xa28990be112608b113a2d4a78338970c31dc5889d1022995d06128421c8d91e2443584690608891a6189535c35cb90d326c234c689d60430c85)
(br 141
(k 8 22 0x2e827436a52214b497518a30a9e869a9208d1f48108118435d3b0b51bd4f07d2ec4f51103796a4c80da418d766c889912c256c9d868d3d2ae56ca989ea225857d26e2540baaca92234c392930c18ac09492769285b4c2ab2544a291150416a5f4a296d24a21c9ba4e2e46086b9252147393d19e13d1b42351124a4a4a298611a1869e9252fa514611a3282564bb63403fafecd9532ea3466b8b915959c4d98664c1326255149459d9d2e22a2be8acab61869d9612ae17d5b4abb0e51535)
(k 8 30 0x5d8b71a633c8f0e21ec588a11821fc4b88b05d96e4d89d2f60ba12e28c45a526b85709b0952ecd50c118a1625d90229e5744e9632bc136618574b692509528a2d438987186478a09029d82e9aa5c43b93d34c26dab34650c3389299e1252dd7b0d628c7389726e09b0da4a82246f1a66284090a294c3850a862b26a82e46286f1a63b83b1bb14225d53336222928e71f415966d670666185c8d54ec0de6a8888c30de0ec4d85116e28c3388726e2e4c51624784a83e8812945c8d612e504a892928a564b08ce941574378e717c0be2548f0a08de6a8970d64c8b08a0a5a4f57b047b0e6cca999d0d21fca194512a25c23c4d9414a41d84d9725ec1b53d0f62645296a5d818a4d8e766c618408c111a4f4d353c30c6784d9a62dca088113a5ec928a317239c4b86b26e6b831413aa088f1124944d857102474519a61f44c8b94ecbd8871ce146679ab0d330c3585b8c31fc9b89720d27)))))
(br 115
(k 1 0 0x0)
(br 107
(k 8 26 0x4a49d94a2e42e48117b5644c85a9a66344ea362dc28c698cf112305231874d431a8a88b50c16aa7a5a26e4744b8eb1722dca79392764b4a1ab61a63ac4b8cf15e3049a8ee09bb468d92355446d2f09aa2a3aca79370824e55d115444252618a885d10248c8892d16e6ac4b9294dc2e47b0c32644dd5d16f5ec7593b49c1a63049395116e1d649c558c12a29183d97250c9a88b12924e5a4ac95116e58ca68eb25a4d56d1234446ea9e2b697a7a11b24e4d4bd8415bc3b98525257c699972ca5449692f13644541058ad213ab287b29223ca095107b4a4a98bdade16d544588770d68d88b0b92ac4d53b06b26c50d3708d94a17c3698613649c61a5e0fe22c578a325a2749792308b25c888529d66784a4a52a657c559372824d4408b928625cb193b2222dc968eb56d25)
(k 8 28 0x49c1429397648c46c26ca125a254918b113a31426c8d296a78a309b3744b87b09b16e7580772ecbda4e504b786b22a5244b87f13a3acb71bc30e5049b246494518bb0de52c2385f18a4dc968971d62dc8b0b714646c9186194133c3d8eb20c0952c43b99e2745d88318a69852c6e8a112e2144a89d11e3548d8d349c758bb26423c2ed371d65a8a19560d353c928bb1d621c619410be29e5b95e06eaa22c24c88a96a53ca292d2be5c4b493550cb79652722969484da4a12549d3d0cf1ec4dc8e91523ca488b1563ad5d27609e9368d86f18617c628c11062ac5b89916a5745186712e3ac9691527650d5b0a18a18d51fc75861182314338ab1324d89395e1023b88b12e1bca091b2462d52f))))
(br 115
(k 1 0 0x0)
(br 110
(k 6 25 0x5657928a5bcca92f0f655cae8658c30e628c488b90ee8f97b17352ca086f12e5546b8ab2b626ca494329e22c30519)
(br 143
(br 138
(k 8 25 0x11e2448d0a2564b91761222e48d9692324f4a2889082618204b713d2ec9d95301361d9428d98623c65811a408790b2b0972528bc9b1116142528ea24e24e54d61276684b5046ca9ab26256105a5a434a5a06b96ab09452ba34c34c8f1224ecad8ab14e6242885a96e22c408cf1841042b6209421b49d8cb0d2244990b8a3654ca290a23623c409272f632c244bb0c32ac2dc309721449d98a19e32c5b8e21670a749cabaa635c2054517130c5a85701fc831a6528c512a234c395b28a8d88c9562e4c10b70d335c2d4b929e2de53c3b861b0a5186d136172578cf0d33142bccb0b91322945395f1361b4bd8af2ec58c20c731455cc5ca4e1023145a89e8e628c5b8d714d32e6c4a999b1762bca189b30c5c94f4ec4f455d5346d11)
(br 145
(k 1 1 0x99)
(br 66
(k 6 19 0x19e2da6088927a23c14e34c4189b2326088f12a1692ec890a519c5a4cf46c26c6199626e19c67b5e56c2d25284910233c4b95b19665cd70c153c55945)
(br 92
(k 5 15 0x4f4608c515e5045349511a1866589b0c11365a84699e11a11ab48cf1368d86089b53cad943)
(br 157
(k 7 17 0x2dac38c98d22545b91e16a3d8af18218653430c564c15845747b30e398225114940c5584a714228c6b8b711a2bc4490234257529132060ad24445096312754468d9326e5d4c31590692229e97d2d4c389924a8d837eb0a9aa295b)
(k 8 24 0xac98228206d5a4aeaa66344794f28ab685085789493656c6994114e204558949161dc518bb304284990d315e3d82ecc12240c26198a129186608731a625c1ccbb19616a9b88f49d2d16f1853053d0812521825384112d514ad9251165444799e2a6574a78a98a7634928409962ba9b86591e27aa88538619965cc8d28a52829c4896d2d2514c124a284ac89918a18c47830cc10f22844c87b0d22d4bb0630c33266087b28a4655b0539821425d873116494cf16309e5bc30cd716a19c438929672da2546795f16d54c6088726e9386baea22c56433d2729ca294a8d84dc911a149c2c6618ab28653c57ab2122469112e21762a693aa226e6b849c9551419d6d1631371ccc194a1a32de938cb12729c49c6593d2e25bc618bb64cb6847ab225cc18b730e5cc459432b635c5594534c444544ab55d4d))))))
(br 147
(k 8 24 0x58cb917626c67432d991995c4a296e27ad589bb0e16e26cd307730427a698c116a504c389eaa26b89295e26e3ac8a9451722d44da222a21724f44d879494494c529e2c68a8a79a648c5146b96a11535cc11112bd4d054d371712829e97627a5453b11a5ec4d8204a532ca28a295930e23cca97b2a650461ac22f667892ada08f4f4d3091a6e948a893d3ac534a58b94544dc4ed251726b85352527aaa84a53d26e48cbd8c153ca70928b9aa25b4bd9636842f2a6a22264295692762d4629712823044689b2c20cb5853d2aaae80da608b911e33c9495535c4c8c51761ae0871a6a895515126c304d71722a2979452a6bc852a4a57c304388da33ca730e0c116a5144a9aea08eb13d2d22343a8c516a29420cd7342454758af30d1b0b51795352d)
(k 8 35 0x13906b982284a899310a5bc5c93d156a789912e28c294eb1761ae5bc61ca78608b517223cd717152c53539176132a2a2a524a88b1a5a27a75a5e5048889780c15b4b89512c61dc47911102224488ab172ca94b2762d2bc92319e6ba7a2644f4eb28a1a69686bb0e2ec2b6295572c64eca28eb0d333c29d8730c1826baaa0c34bca09870da2545d945464afa3625e25ea5a4a08d08912d5849e86335d1b0cf494949192462b2c98b6a762ac30cbb28a53cae94d12e32c5ba6e272454c5))))))
(br 115
(k 1 0 0x0)
(br 110
(k 6 17 0x47c9c853a36619270791566594108f986a289c9ae2324dca189318532a5cc9b95d52c5096d27e1d44888710249c999821612bca088110e294559bd2e2304c5)
(br 107
(br 150
(k 6 30 0x24e28cca87b11e34c3f86d1065e4d483911a5046530c3b8890aa06f304af0891464c8a08af514499230710a11549189712234cab0398ab224a70910ea4d850961182234b506996a34846c4dd1330d11)
(k 8 27 0xeb0888ca4dc1fc2f16a14a948570e62645389b30c14a3695e0178da164a514e2042287b1366785aa36132444891463321792522bc6509b98693873136ae852a361143a89fa72204c1093aba2e25789714e28c3acb51a62244d0d30c31dca78b52e40da978b91324989795623ea09230c105093f5849c9294542c8692221c4408b0a823ac14a618a349c308609121964c85594e1825a81868a9892a6504d28a9b1a8f99b25e24c4494b35259c9d8eb53c2d52312323e444a5a6e0518c30ec228ab14e26444b0a5cc758b546c3ac204a1a7624caa92326c5e43888128253d49234584a495b31248cc289331a574ac87f2a64dc658711a615e34c939231dc4548913729e6094b0b90e62044fcc350c55ca784d27e52c4795526e5252f1794945849b1234e54d))
(br 103
(k 8 26 0x48825c899271594dc8d98619c4bc618a6186658998c31e4444892941d52d12d28c2ec570d329c2942c61e4a51b49689329a57852875146154a68af0f21643083d0da5148887229a228488a710e3d836a820af2843786128a3ac4885720424e106204cb286578591121e43089312e14232ca711e4dc388731d6468888c326c0468aa0e6528a154d1f029d275b4a59391164ccada525f41956f23655423440821cc32c6115290c24b5131271614b4499671061dc47ca51169b85556d26ede8b086184510249ca7a5a0eeb68b89124882a6339732b650c5088b2e258d1f534574969152664e49487b146624a089b51447c49d3728a46c14e1bc45a5a4cca6b262bab39891360bb0712844d98644c328da0ba3d941102ac8a2a460b6a9e54d3325e2de899232364dd193044cc292585a1115304c48532342e87055d49c53d7108d4a48d88da6e116918234c344c30d1113706747d4108faba44c61111494b9)
(br 73
(k 5 13 0x1322d4494a094d11a9393b2464dc528b90f622c29ceb)
(br 87
(k 8 25 0x176b085589699625c948a118a0a549d151822a6294234c10388bb1749494b514a188915665cc30af88d1414b4d499730c5594746c49c8a9470e652cb7832d2716c5189b156a784b9728993b2660a3ada36a4a226a482accb1824cc2acc323619d1908aac229e939392b24ec4d9492e2a6892897a2a69850855ac23044091110646ca0893a4a2baa393b1725346994f2524cd3f0539252d2225530cb2044597131a2449f8a98de266559290528baa28538c534c2226596a2d228a714ac9a1454408ae8d34fcc693216a284a98c11229680649927ea08284731828d81cc770870c2244698710774ccab14e29e9d89399650459c3b92e10e1bcc10b584d1cc628a714a5c454cc11224484c832d2d2925c45593b2664444b91551449c550d22f25285291a14abe8ca29e0b54fd2d14a9483361dc871495645295f2c65e56d28a2c29699746c22a50cb39293622ed5730a4eccb8a1b0e8c98627e454b947c454eb)
(k 7 25 0xbb2ac1b423e64c450d21ecd485f11e9687f07728c4b9864642846085e05a2ac488972463049b036a3e9d8a99270ee53c409231329b80e61151f2e22aca593928a6189b10e48c9293b1024454d08c86d3042691b2222ac408c50f252818647a4e2ac8d11b26653c4691623e234308409222ac9c9492521148d9412324944c88734c5a8eb)))))))))))))))
(br 137
(br 138
(br 115
(k 1 0 0x0)
(br 99
(br 140
(k 8 30 0x234628a595620c12a4694219e5b8a398612d3045086d0a91462acba97d25a0a42295d05a31428871242304255311222dc8d09091a46cad0c322d350a38c5574a78b755c23c1a4c31062ec428ad0812dc4b8fa2ba32c618bb28a2966091b49c2da3152f0d2bc8ae8c54945b4176b39a90d25544b8a75c459c8b256244559311534b4a285395a20c1261a54f28a0cb11a948a351c5b92d2865955d1476544a5252c416d11a9c9272522e29a8654554b44b5a904e4a71f49484560461c832842d240889242928064a11534b4b0921162494989520d214296aea29e4d49095a1b45f48d853a8e494ab14f2f24945598a6a8d7)
(br 75
(k 7 26 0x4a4c314236c918a74b43086f1163345b8524978a92624845999a2dc328c113f52c30c6d172654ae96714e2ad350c32968e82acc316229c8e9ae25a30c458a716223c67895a5e26a6091a14e3e88504c85855d1165bc3a90e969292d25545992f182484918a72b430d47)
(br 145
(k 7 24 0x242668a7892a5a1cca117225a9489faf62c42c5890a920c53d570a1a9e8e8a78da09a4284b52f0e620ca70d551c252a19590d553c3495714e5e48e92f0831bc7d07d19a304c509f98a5b84d54f1430fa604a29712929f8c51874bc908b10c61565b95a25ab58a19ae0b7a5a1329f8832ee5096b49c49c9a89f894a6a5244fd2723aa797b0d513229d7914f2dc22c9f98a16e27e4598228e49cc393f3348d)
(br 150
(br 98
(k 5 15 0x2922ac478ad1061cd5d252182a792717925e3e96b14e2f237925)
(br 85
(k 7 24 0x53ccd584ac87f11a0652fa4e4a78514d4c491d33a5b4d529222cc88b6a62304234ad0a92c44e5254fc5381944889c8a29a97d2b21d44d49532212a40866b122b41223556127e4943891214250d1d0b315a588db1829785b52f4a4494b7)
(k 8 28 0x52c9f9ad18d5244993b23a4acc3939049c994d425e27e40a6a6689399e1323f8932ba24ebb84d4955f40646d32a0ca3189104aa523e83f8ea2b2b28a912f4744d43a91d2b403aaa6574aa9495649c97d254b16840554bc518cf2a635cb59294d4265272ba0b6368910949323e84d4990e41fc7513518c18c3a95d2b40995bd3559425452c56a4e5886195d2a5610cd644286cd89493549c54d2f2b64ec2645794932c32ca984922c18d5712b6445845e55b14f2a432d430fe4ec939494fc54d2508105d23a0a9474652c24a42d643922d083288a12f24e29c4cb423f82e8e2ae89382da5e589aa23a6082842d8409126189310e0b6ae9290cd22c228508fa08b284ad0a783b99a30c34a6a144368a92642b43494629c684712622c42b4d707d3045ac63c9392f0b12854f26a224bc97d2de2b426a5088933430440aae26a9f8334a1276574bc9496f40b5a90d24c4952344a4176508832b4458c1186494b7)))
(k 6 22 0x1424954709f96b264284c32de2cc958894d44c4b118550c2bcb72b24744e48ea9e29c53cad09a9166b8354568c351d29081262628c792127229c8e8ad25250ca78c555c30cc1)))))
(br 107
(k 8 29 0x3f8b715930ca91661421844687128a1445c8691824c53504a942268b088d1bc4d5190b15c4234850b504fc98aca4d4a9234488c11425f45994a05a94a1dcbeab21629685a91a464b88da1d61b49f92d4940b72a4b52324b4be8fa1354645c4ab2042d4cd0ab0b32c4b888148c2d4ad05496a59c4d4a512a204a713518652c928cd16a4ac8c9572aa1192953b22c30c2b42d4cd0c34d440892a321b4a51191f4aa8295870ae5e5234844fc2aea5845a5a559231868e88c845a562dccf97f19e156908ab9863344845b88ca5624622c5692d16e9a88f1625a859a4a4bd29)
(br 103
(br 109
(k 2 3 0x2ba9696b)
(br 144
(k 5 20 0x16f204328d5464ce955146a38992c64a45d92523a14e5688ea7e5b46691f)
(br 140
(k 7 26 0x23618610e25c598a3a9659ca289b11b4ac952bc5b8bb0a549c2cc6908d2529684a8ea040ada509aa0b30572854f1824bcad0871462de5387312623c4d8579661b43885092a5544b9311222945b84893125e5694514b5745d895a4e5485996208154c9495d3229285949511b24e354568a32c47d)
(k 8 25 0x1822bc5ba6a47425ccd1623552d0568a525ca724a1e44fcb328e53c2e44948d8a32ba174d52e21b430c578c11724949515d2b4428b114a0ad53c6189389383fa52a7b0e1b4428a524a13549c952be10eb395d23a5c425a9391b18659c9d9390fe978b38ee14a5b8a7a8e598578270a61e46086d12e25a4a8770af52cb89672ba2145194e1f4a10972464a45297d0974742855d5542040aa26d611964c424c5199a4fc3489112e5dc8e9911822c45ba5a16e2449891d2e24a4608b12b41fca50a11f44b5552340cb4d4b594f0d0a4e469392621426a93b2465948ea5a5fc3b88eaee59c4b4bb92724a9f8b3a5e51d2b))))
(br 109
(k 4 10 0x1d65393f18a2bcaa88f94a5944b8d5)
(br 91
(k 6 25 0x56454ccd28e30c4192114e26c5c8a10fa554554a52fa19a9193b25225a598918cd156b8852a3a28a958548b92b44ad190a996662965)
(br 143
(k 7 31 0x1620950b68cb2bc669a92bab086932e1c43aa6a09f95e619aa1525a846a3a12a4b8ad18a0a12a4bb01aa49ca111a5ac8d8bb0d22041987d12e17c92b425f4628992bc910ab4c4625b1322304588eb4b4529212e21563ad23)
(k 8 37 0xc313f196548931761963c81f16a15316329c8d9574b4568cd23a2c62c6a995b5745757109daae9f8b92cc2ec5b1192ac0ad2cd5359c16ab191b2622c49487d24a55c37a8e1292d4c09312e22c48caaa15230c5991d28a2e49489b1624b8628b91863544c8b126a1f46693f2b24752b14f0a951c5c9d6135166354af0a103f92a1425398650c9f89316607f18624caf0fa0c4208750a25a82244989b284398a30fe10e26c3b9961029f87902d23426d950d219666854a56166479aa16629c710932b411a61922252c88c50b530498a5a0af3549f88d047264398a948412a2e43aa6a25a9487315a26c519060471422246594f2b229caf294b8814e6a92528a1f5530c3234ae92b46415e4c82bc30d212cd290ee2a4b89195542cd230498a5132599d614a48c3b93f18623c2bd2d1261aa8c9760539861f52d24632c6689924a15e264b52324b8618cb1824fc468b512d4ac5d8ad2c527))))))))
(br 150
(br 148
(br 139
(br 110
(k 4 8 0x4dca79652c226a57a962daab8c5)
(br 117
(k 6 20 0x5794f14f29c5182dd4f2cc6157f06510456ca99510fa7451909d1d48e8770c51566a82bd6535c5086693225c1fcd10af47c978b1)
(br 145
(k 7 22 0xe69a82acc7314658770c529d4f09aa9e5088303487353c4a96a21c334971354e4bd8639592ca644c597316247c4d5852c24e45aade0bba9e28ccd14f2445a93912e59819a2c4b0a9e6393963c31c629aa2962b46a8b535e67cc79392b25dc418972e6524c597b49c334a78912d6584418a115a32cac8b10b725d7f1ce23e2dcd7)
(k 8 25 0xb54bcb586f28252cc286d0f61fc25c8887b30a29c4798653cb18af1ae15e52cb715a16a9a8b28aba3e20cb787b12a23c978d715e274368811cead85682656554452d192ba4e4234cd16e4d4c794f15e32cc716f25e304a78b749c5dc4086d2b24e4a094919a0c71d56d4741566381d4b752cc896514f4e420d930ab29c564b50b70f42ad7724e15e6588f2223344c85798639cc51aa1ce2bca09872da4dc3788f07f5bc12e8caa613a9c81598a12e8884ba5e5fc2bc4393918223ca315b060a963553526e524264a32824e46117f0fe102628d50ee28ccd08c85bd35354629112bc9b866ac62c4558d71ce0fe4b97f25ec983a8cd0ab314b70bea9629e58464d355ac7392f49cb3))))
(br 110
(k 3 3 0x1ae14b25cc3)
(br 115
(k 1 0 0x0)
(br 144
(k 7 25 0xa284b98220c538af1422751f2dc1f45789515a6b8990bb1ec658c30ee1822d4618bb14e5985b8d72964dc55cb30f66688f9021ae2bc16e3f8af30a5693531c4dcbb8c14746a88f9d648c23a688b31373346a89b94e19a47cc30955042bcd7246514cf0ad05531c6a8b316a2b646ca5ae62bc6b8eb30a26c8f)
(br 104
(k 8 20 0x1511760c147c8caae1ae939852b616ea593b11f53c2d52f18e2ca2ca9b92714e264c511f1ec7584182345596e2cc978589ae5a85692e3346185698e1942dc64cc11666284692f14e40a920c5524978cd13a654bd89723e61425d651425d475a3a08d12e49c515232b4545190aa67847d4526e25c3688d2ae49c4a84d99a19ed08a29825dc23e2dcc13142dc13945162614a785b0de2ccb52223ad530c532616ead94f1272ec65848c8d31c24d3716619a6184699e59535)
(br 69
(k 6 22 0xd70568d52f65648884a92ebb84698a54c5798e26c2d5350de23c3d897b2611e5249a8cd11a1bcbd8bb16a2bcb72463acc291f)
(k 8 39 0x6199e2b4186234cf3545a8c118a44430e6781fccf296544b096b2ba2ec2bc97986444a089949c488b10d256c5257728a1d40d533ca1254ab81fca129c49c8318219e8e9850a12746285096e0bb2829389113a314bb95714e9188f052caf49c2888311e254ae95b18261424c6915a5dc3a93713254cb506f09a9aa679852ba474ab8b525e8c8ab0cd0a72d45b92e598a49ad2c21412ba678590ad2343694335435414c2ec77284951532a255867a8a0de3a89392f0ad2542991914e4b89b94f27646cb595b161464888ab4d449c9a8956145744a98208d304c50d52ea29e9a8a487d18a6595b27661c559772ae9198e1351565692723a47c3289319e26a658b714926a2d4a98cf11a1945b99a2463e89a98618e3045b8c30fa5dc8eb0a2462983ea320cf2ccae97d246254498b7274d7)))))))
(br 136
(br 110
(k 8 29 0x4a81fcc325d4b19a2444e8ad0ce0fe17a5b9161ec33c7306d26c0be5b94f0bd4dc3b85a92a51866b2e37e5588707f08722cd70cf46c17a5a8c56342caa597924c36e9f95d15621c3995160c132678c32da5448c89b0c35dcb594f18a1ae8dade14b12a2744da565bc628ab10e65833c65b0e17a5b95e0ab19e32c57a6a5445bac612a26e2acb58992764acb197a2dca991b13a21c810d727eab822d1913a1d4318b515a57c126669572dc4389705b89319654c4889d2be25ccd1dc08b4fd6526ec199731a10e2ad6f0c31b430c5b90215a2d56307f3142bc9a97a35d17)
(br 139
(br 152
(k 5 18 0x15b3345e95660c28cb318632cd588b2f631d3f25648c5842bd8b33254c5e96d55c8c927)
(br 102
(k 8 31 0xa91d62ea2a21162b46baca75838aa615f0865fcde9270fe478930e64ac9705f2d4b49d90ad6942a5570fa29e54cd116548cb703aa820ea9f94f2461a4494450f62a6409270972a45e8b52cc35c7592a0b317cb698a0a69a858d5b5bc60c2f8570f6544cb8932fe5bc6b8a5a464d4a787332c2ac24e9faa64d43b8c51a253cc30c795b2a655ceb62c2a6bf8b98571322b4c19970be234bf9574fc6298b14b5b44fd8f24608d66cb79852d24acbd96b06b28c618931632cc48c9f9732f66597730622c4795353cc70468629562a5652e660caf8cb2d65b426aa592b2d624cc192e54cb48bb8c75446b9930b3694c5a6e08156c0f631c3b8952ae9f8733065ecb595f2a616c45a9e4ac498c296f25c52ccb8812a22545a925256658614972cc2ccad15b62caf)
(k 8 25 0x16a24e6189a9a265439951159244408a898e12e49c5a95910216a548b29321b4ba89511aa08a9a4a1834fccb16f12257c9f89515e5cc928eb2b60aa61a9616a2dc7d2f21512de2dc4995b0fa568cb0cb6549d1590559591529f95e156234c30c72a616e9f9222b23e8ad951246de98a16150416f30cb095f2ee5d45195356c3a89513f35cc9ab20da2a8628b7aa253c5396313f49c518731ec5649d0ab48c2bc30c971ae5984b8952ea2b4b08b711a4646298515e638579d64d4bd15b18a0c529e1cc928b12f44a8ad13a55c458cb2bc2bcb792e2969382f54b31c5bd850bd3ac5bd532d2b68544972a664c5a95f16e0b15945bcb54fc6189a9512f45d57913f31537)))
(br 107
(br 102
(k 7 25 0xab12a4babe3445191b31e31c2345713f4dc3797712515e5982a4972f22bc7f07f2dc27ead82dcab65cb68932864ec8d9374c42cc909d60ad25c46a4e12e11a4d423ca915a34425c8b16e5587f1571cc9391b2d42be4ac419272d44885595a5e4d298b1663d8bb8ab15b2de22c57d2b2f610c2347f28215c9d8c74fc3991b24e1563d9312f426e49c349932424b8b717a5dcad87b2ba3ad5104ba7e514594931662f43787318e56d230970e62bccf)
(k 8 28 0x9b9622dcd1152156b78a709a9b709750d3f0c31fc3e9952b215b1fca913f2dc186b7aa60fc5395d0de5a8b78ae2ae398b78d146c2a422cc3262694ae87324a1dc8d91e27e7582a4bc91b2465a8d107f2cc2185714e65c498b749c28c2ccc31963acaeaa22b615625cb5aca1d4aa8eb0de23c8d88b26a8e84a8ab2ae5784b99e2b64ac9a82b6af92e9f9772a61432b65788318624cab87334e5dc37ade11923ccf08f4ec56c2d4af8a90e64789314e11e579312322b6ab9231665447f0ab15c4c4598cf46c0b34fd2b1565dc8d9532629b85985a9432f62a45ba7e1cc8d93122cbd04b86f5bc478a90b7a7e4c45586f2f42f52716617a5789fa4a48cc7))
(br 147
(k 8 23 0xcd2b24a89b8af12a5a9c514b6942d59515a2a24fcc524a51419a5a84ba821ecca96d11a19ea298d2369a84689d1374d48d9a2296274aaaba27e2ba494619372a250ca796b076678c531e2d42aa679354ac4d48d09a96a334cb05f3456f0a897a4946898f18a166bc94e27e26a3444689914e19aa889d0ea1669295517a1a2b692e5645bd4518a4649898e0b55e431cc548c1ec2645692e2cc448c523215a5382bd6f2f427e4acc195e3445d96a2965b8eb262a98db)
(br 90
(k 5 17 0xd14fca886318a1cc69089114588c316554c1ac65b0629c5a4bb13f2f46d86d)
(br 87
(k 7 23 0x4789519e1166298e18e028970da0da568bb4fc19e2343e9530f657c4dade224478eb2622ccbd08918a26c47895166694c589317633827e0be4698e25c9297f34a62c5d95f5947705bcab10626caf8970fa2353f5e412e5b8db1665bc0f873236ad8a28952d64ec618ad24a22c6695315623462b6e18a2b48717b55ca88a7)
(br 103
(k 7 24 0x5d8b116e2da4c4bc94f2ba5acac9412f45757708f4fc4fca293612e3481bd4f244176265352ba4849f90e12e2b45b9510bb53c6d06526eaf8569650f632c408772de5446192b12a2ec8c8fa07d5044086918e244b796b0e623aa78ea27e515230658871a24b9190e653c9d06192e5e5250548a097a574b28b798e5ac9a8990992d61cc9195a5444dcc325ca78b33344dd1b)
(br 173
(k 1 0 0x0)
(br 175
(k 4 10 0x9f99a689512d24c4658bc8912eca7993)
(k 8 27 0xad1350b30972de558b7a5623c21c931621765b8c30a992e53ccd31d6917a03f92e5b4a195131e63aee36c16e4c84b9a21bc5398f4845953102ac8708d2dd4f165504262569750daae82a59716e68846af60872ba6382506a2ec4a92e2ba4784b8fa156928c31d60d1242328991655e45d943051314a2817c32c22c6889b8d13145f24232e5995610c194a19452c26249292eb28c38c52c653ca0aae086bd88109930c1865ec972a40973444caca274a18b311614c25cbb102254618344a192e60c629521569585b96f5ec7f02ad43594a095d0c50ee22c419892dc2543796618a92846aee12a6184baf6bc93b14306f31222c5b98353cbd9251975052331c15d5949296f282c48c523ccd0c51a22b409117d4f0bb344a093b09916530a2ba4a8cb2ac2ac8d0d130c52ca91bf2cccd1120ab334569451525bc4488f1061765b8db122628568da63a6a26a1122a429e4a99a2dcc72463147597a26d3f))))))))))
(br 142
(br 115
(k 1 0 0x0)
(br 110
(k 6 14 0x5d41569a96545c1dcb10da2d6aa94519e314256619590c3304678992f45648ba3e2965bc8d95738228a9f8bd18a5482a65eaca1b4d29951325048d94b25655531)
(br 106
(k 8 27 0xb330c4e95f23227e65a2e1423b83d9226442b52116220c284a70da2f4988930509528f95e46c2da578b326e45caf9193ac2acc51572ec91853d3f1412d21dc2f2a0a7e156504278bb14e56856a4227e5ea6a15e14c29e5087326e24c478911bc5393b0a14844c8b12a426e2a4a126a24cc8a3223298821c988932de5587331411214254d691621dc3c84895a5dc9fb426c52f0b11b46a44fd4f48cc701bca798e25e2ba29cc311e1665187f14b50c4bc932a453d5f1495dc53d3706391227418893106114958ad27218629c9d9772721145992f2facdade15e6589b0af0c331d1913f47ca1063942c88991622f49885394148ccf)
(br 98
(k 8 32 0x4698e2744788113219a3988b2dc658db13f30c9791f1361442344ac45a7e47c9795e2b66087b15a2cc55ca70bea7e27e688ad9432be4fc31c5f1192b6aba625ec17d1f11f3043052f0af1ed5d0d111f4dc6d92f64c54823c288c114e638345654654b0608b324c6188f23e5644c8db5bc5a5450234d131caf87319624c978db48c31c3052f2ec4dd1b11f03453f1762f8351161cca99692565142053718236c4fcb32dcb791b15329e10e5d99f1261fc504448512342589f86a2a65984fcaea820d69bafe27e2056f0c4a8222d690e610e1fc4e88d1166089888b91255caf31c28205e988891666391f26410e5a4c748c19a8b91e10e3442f91f13223c66a5e1ec2b4398c729c2dc9b11730cab)
(br 102
(br 154
(k 7 23 0x27e2d2568aeae626c2ad2b09933cd894f26e5249792323e2de6e40757934427ea086ad415e4688592ba548a7a72312264b4b521212824c939055204a102d97919ea092306a5bcb295d312484bd0ad244081284be985524ae8c2a425a445c9f97d23ea089f8a198e574a48cf20c8db420ab0389561a8a3136074b2b0a2a44796915e27e908cf25e2448d937142468b48bc93748555)
(br 58
(k 7 30 0xab4fc2cd5b2be5b89111a5a49c88145c0772ac3988d102505172646594513732226e9091b2765142a4995e4a4890aaa282a188b8a0abeb589b8bd89094157ca9a2e0a08ca8b91a478bb30617a28a5495f2864e45d94947c2dc2dd652aa2ec8d98622eb788ba9e4bc45c4c447a6e2fa45c289830b7684408a2a82554c7a7e28250d4f046a86b792325e63890891141264988c3166678234b72d624c5592f1022a49b)
(k 8 26 0x2de918688d71412cc5683fab647c32caf11e65cab14323450ca11362aa5a52f06f24647ca799e0ab5157505e4639a1246908aa53c488d12724c56522e25c23ea992125631c478931865744883125b943514579972be35caea7e2842aa618d14dc2dc9b131234286a2a9e2863452f05e88d1bccf0b4a3eba9170aba6269448921332644b49552f22ac9196f095a7e0d74c4d10ab12e8b86b92607f45c8f08d5bda111730c0e435c6e517234b486b8ba2d2b79790c730dd10a92869b831c578bd2fa6c4cc9b55ed2f13f25e2a4186988a250caa9233325e55f0c2a425e4ab9452aa50c31c8b142c482be9097b2dcb58af2462ec6398925e1e4568912863489b06f33c2854f59465)))
(br 94
(br 58
(k 7 25 0x4dc2b44e47d15263a2e47ca292311723ea08b113a11e5188f8c72ac8c85884498e6191b0b727e56ceb1b618e5d89889f952564bc89fa421f44b89f96248c5fd4108b13125d1f2326b8318812724645b91b17628c4796626a4d89a85157923e2cc18563296a09770b14dc4e873236464cf1174bc2ec6085b98e1523e8b116626d4f)
(br 50
(br 178
(k 8 27 0xc44796e4b99316228a52c9c95b13754c4dd5f0d7176ab8711625644e9a226a5646d8a917611e5b8a322c25c7b16f1ae448b30cf48c2324b8b718e46c518a91761fc4795626a5645488911e1cd2f13127e3124b8b10b757c345350f62cd170afa2e7583e936312312ac9861ae15345d31179484618bb19e4d46d95e22e5dc5dd371574c4a18a5a7656c91ad616f27eae8cf15e31cc499513f097564afaf230c4dd6b14b27e8b846a6a26c35d231354bc990ab0d14654f)
(k 8 28 0x274b747c598c3116a28c729626a9b8d705492e9791729e1ae2a44d9170a9a6a45c9b8b32dc989560cf58cad89d10665ca194f1ae3ac6394b48cbb89b91f5ac2a6a092155c4dc6392f1d645c6785ba3e5dca5b1227e26c978d72961c45e4d131233c909372364684e4ab574564a294b22e53cab95d2ee23451521272d48c297529e224c49411375e48b93157c2f26b9430d72245689b15d4bc31c979372d6c1855a9eaa817c9923e5146b89708130c4848b1a212eac89fa2e48c9cade15524246a7626251519))
(br 42
(k 7 20 0x2424dc8f890aea31c515231ae1e44e85b5492b415668ab209d4fc598a799e35c9da8216e9c826454a6a1e43895913a6149caca4c42b4b113546429c4bcc31ae1ae31caf97b5ac35d230b726c55d1913f53d55041a7e53c8c8fa15e34517)
(k 8 31 0x6849f92f2b23444c8cf11227ebc89b13747c5982b45f56c18e469396a452d9307348c8d841a8a2a4588aea3223c3262bd3527e4bc6b8a2a3222e30c9711e26c26a28cab96e2b51f11f15e31ca78c32ba45cbb8812725b5a90ad1ae1fc758af11e0fe449162a45895611a20431c9b92e116aa8b308d29c26e53c8b8c71ae5b83a6a425d9309b9022f84695a1029188f03d136514569561028c8419522c41282a1361cccc8cf23e564af9230da08d45cab0c653c5e53732646c15aaf9430b2a29b51521215e5555d422426a9f91715626caba4250c8c9392622c454aca08d26e1c422cc113620426cc323646468a6a11a6b88d89715e31c4584ba3e26ab79653223449c919224548b111e248235371362a4af91b1322c4409412ee4c45993f17623cab92f2469d81a2a09492dc908f22825549d0d70794647d))))
(br 78
(k 8 28 0x90831d3730651455d4b2de1f4551551529f8142908aa2343504553c514db2820d72a4d11552c420c14e468aa6786d9451a2979392ba25c8b8ab85b95e54cc18cf2be1455eca195d4fc22d6f29e18e6d92f0a91626899708b28a8c9170108b10be638b324257c5489b1d63422dc31caf8b70a61a22c92f2d223cb1039484d715e2d22c41c96b15e6585b88a1a2a786899e1063e8af86b88f2b62cc6396e33c9194f25e152b493217b2a44d96f56423252ca199328a2ac4b8992dc2ac59a422c4bc96b246244ab93925e1562c49098e53cac89b1a56519431cc114119e05498e9f88b5e48c95f1794dc53c6d063a9e40895ad62caa992f04096e484368d73ae68c75a2e19e50caf8711364e48c8a1a42b786b941102608284d72de25c9794f0de23c4d8cf2cc22cdb1d40d625c678ea5ecd18b12ba3451f)
(br 154
(k 7 19 0x12108b0c145c6c549117484284d71171a4c18a712f36cc70a733c27e638c113657c6ba8216e8f845cb714f33c6d95e26e4fc514b491f30618e8b88b504aa9a9332564a489b1224c89ba3624236ca084ba3e24c608af11633cbb0d492f15d53cc289112f5b4a498e03cb4226c4895f25eadafa0ab2ed1f28a159594baa6e46c2daac9491360c15248d132b79a22d2312609b133256d19)
(k 8 29 0x12129229c28a3acb72462a9a132e60cb785d9b62a46089b19e0cf5151916228422c8d12e142234af0554bc2de4c93f0990e6aa88ca9e29e2e8638678c70c726e689552dcbd98909719e9089091e26c33d5f0a935c1a24fc5d2cc1326b83ac63a62564d10c72ecb7aae1322a450ad211a09fa421ccd11ae5b9230d7564691316540fe5b86f0b355d6b1910c899e8c868ab2554c2a9e1214fcdb0a799e4642c88b17636caf0c70d133caca5e0b70cf54c9f97b30a57ccc9a258aca0b756d4119452454d6b262304a08b596535c2dcdb25e3a890857cc9a7e07f14b31d3f2be9085753f5a4978a59a218f52d1906b1d65896b03aa7e23c97ab218e2baca07552c9304ba7ec1868969152b78594c753c5386395e304a094945c16e505451b645d1f)))))))))
(br 106
(br 115
(k 1 0 0x0)
(br 147
(k 7 34 0xa497714e224df99330e5a5892aa1a4d492f19a1e4a193711ab796b27216f232554b19574e4a195f296574a4b2a24c3357d09794927e45d6f6345bc91684336122c396d25e2ee8b97d2843494516a2348cb226c4b09312464d433d41)
(br 103
(k 7 29 0x9a89a8c72965acbb863a6ed08bd256644a2921464ae8b11224c453c51495a6e8d96329214e8f94104d9424c53f0cd11f234991190b3334af8911622bc3991f20cac82a46195f29628c53ca732e1864d85793f12615c448991066c4d08a7a5e638b119748431d2b23250a4a2c25d82844d92b49523)
(br 145
(k 5 19 0x2829f94f1625649892109332c5a88d2fe57c314eb25e19a2354317617632c5a86347c9a89b)
(br 99
(k 7 28 0x14b32a1a553d2f256254a193926e5097d0bed099116f48458a32334a08bca7e514ac8910a79521428c9592824fc5885f49445d3113508c8de19abe9350d22744c8b12cc4884d45d2c24489f8934c44956b2b25585044c87121cb59352b21a44089115e628b695d32a334a0891234584989411224fc6d)
(k 8 27 0x2c22da2f25e9d62c44e49116556c669211494c45cc598eb29e32c2d56d18a9f857d4f2728f8658691869aa2e0b31d62da628b51861d692a2e2c415ecaa4255411952cb58ab2928b8b12d265490955272ad8a49222ca9894528646ca71762fa2fa494b08ad0da57862a622546689b2ba55ca18bea422a44856b2564d54108bad63ac47c628b329c5dc811250873ada113650c5d9690b7a7253d1911f1022eca29431529f98f26aa9893053aa655d5927622e564ad893122334b69431424d46588711e2d4b79691524646182d42d8bb0f2334ca945126574ac9492824fcaf2cc44875a3e5dd2f1691173ad37))))))
(br 154
(br 172
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 110
(k 3 4 0x45c810d7306594bd)
(br 98
(k 5 16 0x4dc9794b342104a98ab3051916a224a08cd23e4fc2ad23)
(br 72
(k 4 14 0x234c723647c448b31761b4a587512a2049193f)
(br 107
(k 7 26 0x514bd0c7a8a54cae85a99a554a195f27623c6394b26e0b52646884b97a2a4438cb1662bc23c7f09915c2ac3296e0ea264c70b51b53f09f94b2ba2dcaa8932f4c106533c45d231a122e8c83353f2842645153f22e2d422cb724646418e9f95b00b28c5e8730f648cae8972325595a23e48ca2b2a90816f14c568a32b655a7e27e2d49712157c3351f15b5449c9411192a25046693945cca85e8b530462d231a45a48d0bd2d23052f)
(br 102
(k 7 21 0x4b8418a089d98611a13250af2638a093747cd1a7e17a27e5b8bb05730cc5883099284ae96b2363785db2612e4fd5f12623e1861864b9374fc234284972642656b1412b44dd5d33c16356cb72d42549b89f95a5aca98830a2284614cb13f5cc30c4b9a216eaf89b23661cc99560b752c32cc718969cbd9410ab56cae97f2d68b85bd171ec61467845dbf1429f8d116a26cb314319e56d23)
(br 97
(k 7 19 0x19e9b9170aa1a4b28d114216a5eca88bb23e05a12a6386915e27e8f88714e32cbd85484b9931165744fd4b2f42f4b335629cc2a2e2de29c638aab688bb2a0bd4dd1b0a309547c8d8c713f2acbd8b533a1341a98551521165352978b7)
(k 8 23 0x9b8cb1822ec1b62a86931c235bd0a596aca8484c71171cc99031d3f1a29094f1824644994b196a295f0b70692b46d96f0ad3451f2362322ec4b94b23622c518ab32a47c6591e09945c8f91b2d22ecaf07316a538484b726c18eb6891a8a1d454c2354f14e46c5d8e626e2345f14f2bc4fc9babe23625d1f33c14531c264ab484659951821d4a7867a322849503998e0cf2345da324fd2f10214f2766388b0ab16a578bb1172dcc2867966232af92329618290831c67a429f825ccf12f29c9b0a746c4fc4fd532822a6cb87b17930426d9315333cde84130e5bc539950af36c33c552368f8688692c264ca491b2a2594978db1769b812e33d3f2de0a09364b8732ec8c91b29616e5589f8ee15c2bc4a9a32de654c38d29096516631c9b89ba9e6149192f514bd))))))))))
(br 160
(br 110
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 146
(k 8 29 0x2721cc548658b30b35e4114c51126688f14e13a758c30891325785b55b2be65c9191f2f69786d0cd1f41945e4204992d62e92e12e2ac68aca0a90f4959ae18a19a18a6893234830ca928445c638ea2ca4ac548c51665a8668bf88bab647c57965314508972be4a87592f50c15635c369521ae3f97d23650cb10810ab2dc9b0638b145c2dc8ba3e4bc7592354448c9791f0a112e4c99e15b54c918af23e51419b54c23e5bab65ec9592e5dca5857a2e1dcd98c71ae48ca48b68c7246b28919523153f0cf2a247cd99591aeaf8a2a9e1455f52f063b0e53c97829a7e28c57c9faa627e5d89b23e5586ba365e84b8274cf54c8d85e9772d454d1712f31c2c6a48b4aa22fa8b95f5e427e3092a17a5acaf902075264a131a1a52f425ca92d633c50a3e31527)
(br 90
(k 6 25 0xba02ed455ed1f2ca58c6b96e50c076ad8194b74fc3691755c47cadb160bd0ea5b98228aaf8b308d24cb585e53f48d210bb46cb095929e4bc938b1)
(br 147
(k 5 24 0x15915a28c349452a65b8db162334958971ae304ae8d11862ec678af15231c50895)
(br 88
(k 2 3 0x45c6b91f)
(br 144
(k 8 25 0x5b4bf86391f055cbd96e57c75a3e33c9597a16e6b856952a2867b2a17a4a89317317b5e4a895b48c5b44a91a5ac0db96e65cd39a12ee5acaeae633ca18a911a16edda3e4ac8119518b5b44aa2e16e2ae54c6b88d15e24c5992331cd28a10bd5ec4fc9515b57cca831d6509d18e624508b315e55d7d15654d170b691a55c8128628a2fa8baa226c2ac12e5b8c330e254548832be2bd4538a6945091b32a3ad1f0b704125c7592328626c578a12b44fc6384fd452bec291b2a250c4992333ccd02351f1d447cbb9652564ec6793f17354caf95d11b2a6b696b2f575)
(k 7 29 0x5b8b31ae2eca798923e05b97a3343b91f2928b8ea65cb681954f5445385b99e19ea189b0db22e544b68b32921d45591b4bc2dc4a95223e4bcac8a916e45c6690205696e48c4997a224ac8cb1363446d8a917613a3984488d1b6564659564ac30a8b9632ea6b4b287938669c959570d221d4f08d23c565530a746c204751861026689925e6286791f5142ac4fc4392e638a1))))))))
(br 64
(k 8 32 0x2b2a488fa8a56cb094b2720b7a4a4b9572ba31c9ca7e1c4a785895948c1362bc619391d62746087f1628f9564dc24aa28a48c727e5b5594bc24a618eb18e2dd17055a4a4fc9b8cf0ae20c3286a09ca4e4bc8da4a51469152234494ca9394641255254561412a2a68c8832da12a8f96122e4fc5b92126e5d4acafa162928351f41492f25849b92a9099a2ea45c5b8aa18e1190fa4dc4e8b30febe8cd1524b8c89611164bd450aa2dc752f436c5b8a914f45c2dd851124ac928c712522e4bc438c73443c87591a5a4489191826284baaa08d254908b12aa49466a7639c508dd)
(br 98
(k 7 32 0x18e13f272494a48579465bc63a2e5142fa2ca57989112264c596f18e8b94928a47cacb360febb88f14b46415a75a6e30c20d3b0614bc11e15e8b94b2b2988579d62fabb88c87256c2cd6f1254fc1bd2f1320dec491f1b6a988f8c326e464978bb1652dcd1083131465272f45a83e9313741655449c92b2f28b91918e5b44488b8c21c46d8c30c33444c9892924688b92221c738c1)
(br 94
(br 170
(k 5 17 0x2421a74c5251869f9511b64dc35c90b5214e569851572769586ba322b23349c8c12a24ad4f2922de9395d)
(br 190
(br 102
(k 6 26 0x224b7484084af27250d6528a4ec9189709515c61863030c2246535235d1727250c9daca4688b89531c4d8a2a3e15145ca49792724ed950b7136344e29612722bc4c8fa132679272ea53c97985)
(br 146
(k 7 30 0x3926c3e8d754c5aa7e624a49792b20730ae20c3b8d108a09d1565b936db9a529235cc994f2de1ec61890a86574bc868ab24e48da3e1560fa2d490949296a9a2e22e5b43e8cf28653ca29591fc4e4988a71452468f8932c44c52723216a9d83e868a9249d2f)
(k 8 29 0x3fa421ed171ae0e46795109893f2de4e4a591a104a79a91563294518650c4daca08b9374c5652da30c5389b19e28a6b91f1176d4d492754c2c618ea997b23664c5795728ab28a991735cd28c12b653c484cf0cf49d1902dd171d49d94f2c26e4d4aea26e29e4655322e0ca4684daea6a44e81d4c9b725148f9752761b53107d6d4451456544e4a59432761145755727e49c8fb0a15b27e5bc5d94b28653c2089b352514652641ae27e8ba4249d2308baca5b52f08f93f18257c3922e039624ad8b2a6224d1911932a9786391f19e18e8b92f28a4c81c94548c1311868bb4236c9193b25e28ac49271a21b64c89b08425ca99ae4a8a98464b697930a514950da1d44e8991a25245d23e4fc499232c423e4a897a8a5d55905d8731aea98b598651446d3b29e1ae9b98513718645c7d2464e45892725e564b5)))
(br 147
(k 5 14 0x2de33c9c99326247c9b95728a2a65bd2f2c23049f923)
(br 157
(k 6 20 0x256b58d12ae9b94f14b54c4657b27e0cd4fd232ba11a6d9595942dd8508d5d427e48d652d42d52515d27e978dd)
(br 103
(k 6 19 0x30e9b8d72b6335531324fc498db0db4bcacaca2a6ba8a994e0ea9184b9535144658506392e524a891928a2b29792b23653d25)
(br 143
(k 5 16 0x4c4ad92ea98b529e35cba8c1272374ab92312545c9b93f)
(br 107
(k 6 15 0x3044b93f3ae2ca5445649754c25c609250fe48c731531165ac8bafe2a6ad8b2b2a2624fca88c12ae578b289fa425dc60b122b2978a591a3122a68c93f2d648c6098e25e5651b)
(k 8 32 0xa283ad1702b4eb2b65b44794f256655172324e4a189b8569d6a58c599a1171b69f8b329e3ac558988eb2322745982b9563a95b54c2ac1fcb31ba1d4a30eb48cb71535144d82ad1730c8d846475889166154bc8c31a21fc90a6e514bb13f1a22ac5d8b12daac92f016e8caae9895b1625bc598552364fc2b4eb13253c5d8329514bc5ecdb065564af59418b2cca48b116f30c9794f0b32bd1726212e918344b74fca291b1769289894b2562a69b8af2b211e4c4bf9532aebb8a5ab611ec284dc9c8ad45c23d77186154b7a32524a184ba5e112a797531224a22e12e929752ee5b9232f6614a18b14fc595451826385bd512be4e4a794928627445d2316e2cc4d91b15e514ab93711a5384d86389081fceb57c1cc57a3230d1728648c4d8b09194bc30cd12b236d652541612dcab9191192cc37eb2aa229c5446d1628b91b1761626e92318236cb5))))))))
(k 7 25 0x2b55316f374578930b71d630c6e8af1968b88ba5e565652464fc368b28d12642ca2ca5b91717649c5495a2844696b0de24c9f9230ea63815e15d30cdd15333c4992f276274ac9235945d8c11662ca639621b49f88d1a4a48a984794523e39c4e8579ae0ba938751961a25dab21ae8d88908f8e723622497917344488755f4759310285270fe2a5591762dcb327e33c63a4a36c908cd))))))))))
(br 117
(br 142
(br 106
(k 5 23 0xbd0b58a725e48cbd15a224af88711e32d1f2565dc8d94b19a464908b326e1fc2f517)
(br 101
(k 6 31 0x8b4fcac9312a6b2941274b72964a44d87b1024ac4389912e152468b10fa214c19451762bcab857a5e29c8f8d1)
(k 8 32 0xbd14e47c2721169b832a5e23eba85790615e98897886274a597a4845092b1b6272599555741b648495a8aa0859ad60bd2ecd10af2343a815a9f8af31a5b4c18a31262ad3113752c8f92b25e4a4a09391621c44187d1422242f4a72328b85ba4a08bb2e24cad88131a50cbc827eb2a6e3f94117a22e9c8bcaaa15aa28adaae5b9292de2345d92b1a220c5089b25e47ccd0b31a22dc8708b96622c559a528a4945297b2364e45896d1364645492b25e47c4b8af1b64782a4d128616645852a6e1a29289710e1ec1529b94124a4e4ab87724c3889ca32554334a314e1432cc5295623c3a8a2857d374fca585381613f2ca3f8660fe48543117296c681fd3f24aad854a4609e238ab1171bc4fd5313f2bc4fd5708f4a4b70b31525885482dc7f2962ac4985730629c94857aa64ad170b7504b795716246c6891a4bc3451f0fa6b82ccd728629c85)))
(br 70
(k 1 0 0x0)
(br 86
(k 5 14 0x6a9270d52bc2dccd0d744454cd112125c5752f29e2d5450d546458917)
(br 146
(k 8 28 0x54ca527454c9491f2423155d25659c9194f0314b71749892b15308f2424a56527454da51522968c8b29a227ebb894ada1723a85702753f2624acbe9ae4ca2e15232c5d89528a5f4408d14bc2741431b4d75746594523e2ed1105b8d117632c4994929653c97aba45c62b1213a938628932625149f8cb0ea4445d8b91ae13a5ba82047a2211e52847a5225cb71062241b4c51424ac5a89513634406d2953f1a22046296716749c444b2a9e5bc45d291124ac4d83792e0d24796627e2b87b0b714a2d45c8a112a344388d72ac117504a2911246114b70c625ca18711062844d8951a24ac9911747c1665b99622e978bb334172498d72420a998a2a45a95e528fa1961174e4949812f2504b4955296524d28a7b121943b95e4ac8d94328a2569788ba3222e5a88ba4e15e9082e976334d5)
(k 6 26 0x1534a45788b296334ae93f2421570a951ca8a3e36c5293912e594a196b24654ca78b52562c4ac9290b09aa97853a4e242888265411ae24e8893915e53cac866a5229c5a8db1522c4b7232a2917)))))
(br 141
(br 115
(k 1 0 0x0)
(br 110
(k 7 24 0x17d12b5bc254cd17a52c2f51d4d44d5510fa5ec8c9ae54c1166b87f0e623a5191e1322f42f4b119a3045689d15c51c9b1261621865e99e12a4e48eaee2324d42de6186197a50494a8e24caf04d8cf28e2bcb3a563382e4459ae54861aae0af4d4ab9672aa4a4608831162ac87)
(br 140
(k 8 26 0x56c928d52221410b535420cc72bc3f9211a214e31cc52ca4d45596616a2f4c987f1564849a95b2ec1065045998e5bc870a0a4a24a6391e0a0a4a1532cd452f24a43e8a92bc469771ec20c6a82946395e355850bd64c31d7712753cb49860c717aa38c3304515310579472f46a89116261c4e8a52f253c30c2bcd514a5bca891a1f41f4ad089284354b515349c68a5e262484368b3256544b397716a294b795f11e4bd3705084ac7954c15e2a4439950daa08c314e15e9ca421945f48d1255b4505291454ec6057b1624c44ac9d9415c4d525e4dc51c1861b5471662fa4e49095e31cc1857aca26cbd97a11a5289ba5e4a45ed6f16d5e42da548c209c9693261fc5686b0f646ada4bcd48931364845997d2de509251229a892937344cf0bd07f14b18264caf0e6244508a310e2ac588a9135344618cf0af23463a8e4bc49461ad219e3e85a4a54dc2f4ad26255cd7)
(br 147
(k 7 30 0x166c69a50ba14b0b35646696d5444a97d3222a2688b12e614514e274bd2e665cc69832f25248f8950ea2a44fcd7504bb8bb2d42d4ce98f2926048f8a517a5bcd5494568668c99aa5dc67a520da608494a58b928a2824e96a31c6797125e51d690b315a254528aa9ae5cc504a92be3445d88714e2c43e89d1b65dcb4a221694d49491a0c34d53709495e62931)
(br 98
(k 6 27 0xa89112d624a4742342348913a614b992b17a2b45988899a9f89aa62a08a793215b4fcd11824bcc70af4a45a95657c61855a3e156478db09ba222a4b79392f6524b28d524a1b46094b25e554598af23a36ca7)
(br 90
(k 7 35 0x147050451d5533461a6a28ece84fd351521fc51d554943369ab5a19a3687d0ab2b4c68b293a24ab68a992547c294b113556405147b484bd4d4438c307f2943e959162be8a5ae61663343353f4444fc8d14b23e1fcb796b276564a39394dc2caa891f5dc294c104e5474d466a525a4ab9ae53c6d95f1362ec6a92f)
(br 77
(k 6 32 0x77335251622ec608b0aaa15c3f95925624a4e8ad2521f48e823aee344d799e176b98ab28433c8f28a19cab92f2222f4418a7)
(br 168
(k 7 36 0x63a8224c488b10be1ec609311b622c688a116659cbb87111e05997a929ae55cbe9371322b4ab0c62424692904ca8224c5982cc928ad2722726b95b4d4ab849a8a53c8f956156bb89ba624a4cd12523e3f9692be21c2f44951f25236c5495729e31c5794e4bc504cf)
(br 175
(k 6 26 0x23a5dc608952aabc95b28e5845696b30e54c6892f0d153ccf23e2ca3343897652c0cd2043e8752a48e8991622ec6891f0fe928db0af2ac242a094b51441911)
(br 85
(k 8 29 0x1fca38cd11d4fc1471aa204c309e1546b8a38652bc8888e91a448a11a22e44a8cd0cd1262049284f10a2244c8b9116244a596f2cc474870b317a1d41a88b2ae4dc468b11324443982a99a4e84491e15e296a39972943d9520bd4946aa3e13f4849282bcd71a22889f97a22435c9295228e339591262ec35d1f08935424a639112cc35c8fa62304b489f9691660d6638d54dc1a26bade11131c7f0929552d26b94a0d74842ec6a873504ad02f42526e17c6b85706f594eb8a095e1646083f0e21fd3f2de8e8569372ce5bcc794724a47c870bd1722bc9285ea8259c438ad08e1fc5d8b323c4e5294d41412f53529c252638aaaee56c9f9690fe3544791f32e2bd2f)
(k 8 31 0x6a8b92d61f4618c10da2eca596f1b622c6896513a204b395706797511a344a90ad9aa344a9921256a08bb29613ab28c131c5accd4742daa98ada7e3444789311d52495965494177474a79b32d62bc538db2a4569652ae4857b0cd47c2828e9ae242388991622941b5334439731ae909a12b25845d91f15a0cd2e65853f15e1061aab286b1162ecba8b90d5152a388f10a9288723e35c3f87515a23a4693750419e24d972b65cc5d8870ca3446b8b32c217495051d21334474a395a59cb794b55435c730ada3a35c8f9375a430ca51821aa538b4a5e9a929)))))))))))
(br 144
(br 110
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 142
(br 87
(k 6 19 0x4fd730a114a32c2b82b8be1351965d5172246155514b0a093a4488b0a614ab787735c55d2b11724c5d9561aacb8cf0bea7e45cad1362fa1369a96615660931)
(br 155
(br 75
(k 8 26 0xab068aca5543399a2945e8ad0b74ac6189f91611e6b89306692b32660d9b57c23dbb1bf28c26a234918a50c72a59b5bc1865287f34a4d5171652de5dc9188b0c71bc528a32be4ac6bb16048d355bcab98e3045295f286246304c996eb589f9b60618ab0c75bd3f22232e658b32ae24d652aa5acc99312ba50ca28d752c196224d09930f248c4588f10a2cc3b98b1b6bc95d2ae52cb78b91825d86394b0a55dca7046ade294b28d71761bd29041a7e2b45954b182086c386b14e256a08a599a2964e8638bd60c30c5d88514e6585ba5236ccf)
(k 8 36 0xa592928c958db19621cab82b4cf0a18cf5bc9d8cb272504a49570cf2a523050a6ac98274cf30433c770674acb698e1820db31ccf2dc2b48f0b71425dc67abe4c41ae6192b0fe2f25b8ad063a9255ca196d28a15cc1975344354aa8bd2daa08db4fc0a53453f2464c4e98b91824a439819a56945102264ba8672eed587910a48c2b56f13a30422eb79311cc50c6891213a548ae87318226454ada1125e8669aa1a26198e1a21a29194122e5dc988c12522e4619460fe2b85693124cdd8a594524659cb5931182504a995d2ae4a5730a54ac1522aa9aade2dc9193125224cd70284b715a30c9894664c60abe1664d45696d10e2746a856a86294afb060fe32c618672de2a49a91e2465395613f19a6389f8a52dc478711aa29cbb))
(k 8 31 0x22e044a828b9561a745cb992b0b705ea6a6395f1aa26c554d750419a9a99e19a68a7e29655d8b0b7294ba828d3f51423cab8e6ad88b0bd2aa13a19a31cab35c538b9a2e3124d4a1b0a1564acd50b733d790d71c52fa17d56c4798b2ce9a8792d68b95713a16e4589314e4aca2aca28214a19e2dc63932304344bd1452b43448b1353349c86ba8218e5ca7e354a595b14e5ad2311715694843818e1125b51714e354ca89314ac49112d655445d5f2ae5dc4e92352ca9830cb297109a1948d152354ba96b2f256ca49534e4ae863a8a4a435d2b0d750cab1b613267868936b78689411412f2668c31aa294bb)))
(br 146
(br 140
(k 7 21 0xc28a989d28a1f56f2bc2a65e9452ba1aaa392b196284a88b549c33c49ca287d1162acbd30a5ecb295b22ea0867a762ba9a8a08a29aa5bca89950da1f44a95f26a2245295b52c0bd33c6a8a1156579652ec17f25ca993b2f4678550c997a275451664d4c702ccaf0e61a43e8951521b43c96319630c5da8e2ac9a917634544ae987332604b999331e5fcc495f28a45cb193518e5bc4d5852b64ed6d)
(br 90
(k 7 19 0x49c5bd5514735c4aca88892da29c0a5344d74fc4d9730972dc5daca0d7444b90bd51452c554b28d707f34445cb72f45c8a28d74457d0d14ec2a62ac45caf52c5bd2715d2e449cb74d48f82accd0da2ec4fd270d894315257d6d47cc098516622e19619d3f2ee4acc298b0aa344598d72745b44e8fa06ba7e5e87313a1f4a585e9662a4b189314ea282e8752e541032c958c31761f5472a645c439932ee5cc54a4e47cd5)
(k 8 33 0xa885ea3e35cc2a8a5591724e33cc688b8cf11e2ac4d981286156a8863a222ec5e86396e51433ca29ae27e3f8a99512aa26cb98ab28a578b18b32ee2ec6799759458c938adaa6af85153f47ccd08115619e6a93b1762bcd09856544fca28d20cd54c638690ea6145e9451365c84d5535ec0a92a2594b197722e4d45ca7e5595f19e49cc6b6a049d873352b34256c8b8bb17a1566897323e5ecc2b161452f426418531d3f1ae4d42bda52ee17a5983f9a54ac344a12ac264890b32566a9553342f454c5e98131aa087528a57c2acd72dc9880fe6aa8e4d4a18d11125443a99e0515e4a889949d4b1910559026142b64089d30a638b30d2544b286698b0fe5e8d10cf26d411a51d445d6f1414440812acca99913a2245e99a26cb792a282a2ada1ae2dc4e96d0f2444aa8bb14252822ed489a89726229cbb96f5cc5c97a294af85e9ae47c4d8cf24ebe82e8991aa3e82564091f54c6d12b17f31d5d)))
(br 154
(br 102
(br 145
(k 6 17 0xfe25c2349b96e5ec498b28b5a6eb189ba4e63c398811aa24e948b3ade2be5d85f4b1aa22cea58a13524c464d5507f5ac5052731c57d5b059d41594ad96f2be234cf)
(br 155
(k 7 21 0x2841425d84c8bb1aa67a7e19c458b28972cc31d73155142b085ba3e12e33d6b0594974fd170cf4ec398508aa96e658678a122e528b081a24ca2e54caa88f2c257c5ba7e47cb985b94a0e25d8732ac1612dc55a7e1565d9271aa5a8554a99a94fc5a9610b51a4ae856a82116de98b2766b8ae8d12be2ecc793f13f45c2dcc324e16e8f8aa9ae2966794307f35531)
(k 8 32 0xbd4fc5d88d18635428e344299452de214a88a9614c38b911e5ccaf88b83892a23c5c8af25c4fc3d9ae10a5985047f2b415ea5b4a1462ec35d3f2d40a08ad4fc5f13f2ccc798e23cb78b52beaa9560b6a7e27eaa9432a61b54135211a558a09a216a4b9420c711a508bd352514c28b3176448b68ad33c4d80cf31cc58b3505792ba18ea88beb422f4af8b928a24c5158508d5bc33cd525293835d3f5840a2578d70e622c4987f15a2ccad8b088911a514948d11361cc6a96a2845546ba4e64c5d8cf2942bc9f88327651c4fcc70ae57ca98c31660d137e26c5c9531669fa822245846d0992ecbd8cf24e5b8b68b99672a235d5327264c2ad451aa62c369432d6574af8cf47c32d31)))
(br 80
(k 5 13 0xa994a49c9f8a317624e5c8b696e23eca89f91a1361fc5199e22e918c7)
(br 94
(k 8 25 0x5b1162963599b0e62fa4495d19b4c4a085993123eb589f98219e47ca88b31ae30c9393f6f4224bb1b61415b46a822434a961cc6085531c2ecad2c20a098e9f95f11e9b8b68f62fa554a09ae14e2bcada3e296ca84fc971ae5c89b89c8a725c1e56f23e36c29cbb15e52822d3f12e598a58c71654fc5d8af23e9895626c2da8b8731ae2bc478b686ba8ead85053747c5d8448ab2c212e3488d0f61ae618951b62cc51927136764369170533441a4478ca2ec344af9a92c22ecc98952dea2a7e27e6a96a26e24e6793f08d5bc235610736a433c9b26229467446833cb9504529310f6b281cccf3543542351757d230c398e2b64c45a9652daa586d11725c5286b0c14dc2dd5f0c15bc3d85595b2cc1ec282a5a8a57c9883d9865b430c6b14a67845c5a95e6b86b8af2969d89b1313262dc8b067a6e52d230a518e15e679765ed19)
(k 8 23 0xa586155528e54ca89450ca2e5272d42353f13f16d49c2e4950af1343059530a5157d23227e2e45584d28e6b95b2620ab27e2246d91a1b49b92715d2cc5b4b794326e5f5190a530498a2e27e26eb68a52be29c4dcc130a4c51f0b71b69184fc8d17649c8cb1a232678ae92331a638465172f65bc9b8972be4fc4d8d11825b4344d70972dc4fcbb14733c33ca5016d4fd412ec538a315e5a8579ae8f824cd115e35c5c96d11a31c678c114a36cae93149cad))))
(br 139
(k 1 0 0x0)
(br 90
(k 7 33 0x179412bd8519665cc19290ea2848fa4e2ecc992311a464439372ea594548db05e89b0d2224a986bb0a2ec4a8a091e62ca48cb1322a622cab1231ec2acb313f5bc5449317217a578579861cc6aa8a2469488d06b89915ea288914226cb68ab14523c35c8b1762a6a589192e6843558511a1cca5044a822bca196f2c258cca9291aa57d1f052b0aae99a0b71662a4b595d07e51c4e96312650d41186594af96f1b62ec9194b11a21c8c8a756cbb8c1)
(br 85
(k 7 25 0x23e14a2f4a315a2545c8b308b0fe55c970b732c2b4bb2de0fe22c8f16f52c4dd4303fa7e578a0aa61ec618d551404c8ad5144b8812da9f8a2ade574579311426689501a2a09232de194a9937514cd27494851cd527ea186b97a6383f9362348c8a7)
(k 8 35 0x6385c97a2ec6187d02fa9f8952d624d411274445944dd412d61fc2f49d98e91868ade4c4ad863a52106594a514123c2645049733c16e49d232b6aa87b2a62866a86798619e1024ac67a7ebc89389752d4513f23426cb98639865099a0c72d65546a8c110e23c830990b74fc4a95f14a52c3d92e312106939432c622c4dd510d512e4a57d0d556c3348f05453f30252c8330a684a49a532eb295f182a08a28f2234234bd2b448ca09455d452c3983795a1b45489d1422943e88b17619ecc97b2c65d4ab96f46433415a6a99e2dcba88b2a23043c93b2222355d06d91a20c6586198e2eca7018e30e4ec5699e15b2f4c31428c9730fa4c452a8e24e9f88b354af02899e8f81154b25632c528b71411ec9d9290ae5e4ae8af11650ca99ae04333caa8a52624fd6d)))))))))
(br 156
(br 115
(k 1 0 0x0)
(br 142
(br 110
(k 7 24 0x22e03fa96c2858a32b29752b227eb38a328a19628c5b94b54c142a5a6a2a60a19869f8b75948c9a52ea4d59715726c4fc9a97553c14b2dcbaaca4983fa823045b4a09452965aca99bb2ce28c305190b753cc1ac62962a4cf0c2aae8f85053f31e59c608a59865ad5b14b4a430ca794528656cb589310e58cab89b1462bc28c9a97a33d6f)
(br 140
(k 8 28 0x9788124a48c498a32b64ec61941286294a58988852d2684918cb2d629c4bcc52b618ab18da9821d4304a50d151454d851b152c35ca355c18e5e96b1562948f0c153c48cbb09d0bd1825294518a494af13706b53cb70a10ea5145d8bd10625ccf09b98e2ecb19570a12462f431cb319e979aa15b19ea78d11ae504b294516e52d350529690f64d56f0ea1f44688916e126658c30a530416654d6f3142965997a15e55d310c111e2cc6592e2ca19631cb9aae2f4ca93529e9782bcab18554c4797517a336b7859a6e61cc58ca859aa650c578a7ad263865af615e3daf218e15631cb30f650c5a54b31a504989aa25e196ab94314a53c3d96b60d17)
(br 145
(k 7 16 0x314314508b2a865f497a7e14930ab296f4d44fc928cd1aa20ca299e25e1ae9fa6e24ab98a193608b4fc5d89fa6e1fca28a72dc344b394556cb589fa8214e176bd8b90bb65cba850a6a19e2e49b9462fa4d53f06091a20cc513a2fa6b8d50bd5bd1f)
(br 77
(k 4 7 0xa90b33544688b2ae508a7)
(br 155
(k 8 25 0x31c4e93f03a98e344b719a16d1fc1731fd171ac19a594ac8bd2eacbade53c428b294a18a6a94506298ed285154f27e518c313f35c3151f25e146478314c729cab11f03587d1863144594b1729f96e4c43982aca5b2e204dd8c51aa5bcb589331c5bc5098250452ca750c1ac5284e9a2678628b70c12f436863a624bc2accd0cd23c528b319e5d8344b786b1ae2a53f23e694978b332e14a11a5487533c5d8b78cf31c594cd068865a2e6f4c88651425292f19e2ec668c716622e344328eada86687d1c41d41d5171412148905d86b17247cb69414fc6782246b1d44796e51497)
(k 8 28 0x234344d719119a5f4468cb18e2eea18c145c2944ea9e2ec35ca714f13545cbd0599426a80d131d3f166b793131429ea1a52035b568b8bb14e5b8a7b4a29e594d288f12e234a19bf16e59cca8a72eead8a7819a6388b674dc87f1725f4b99ab1ae9f8ad9aa24c5388f28613f5b46089715b2a65f4c596b11619ea79121525b45b88b30270c5c99d0fe5f4c5af60cf4fd732ba19a6889fa7627e6b89a91a50ca10ad98e5e85097609d13f355b917a3145c9ab3025ccbb94552c1aa58d174a541045ca78b295ea59564fc2a57b28aab86293f13f15656c6093a2f46797b0679426a92928a8f92f))))))
(br 146
(br 174
(k 5 12 0x6b8a2a32244688578a8a8e5a4ad97d26ab293123e4ecac929)
(br 140
(k 7 17 0x2c4294c78812aa514bd1aa2cab6849a82153504b68d1142354cf27656c31cbe9530a56744b8ab16a06b93a16a1ecaf52c9d8a513618e558bb15149c15e589412b6b197a16f54cd151c354ad99517aa782bd6d4d459c48863ada5f46897526a5458d)
(br 145
(k 7 20 0x17a165294594b92c6be85f53f50417a63a5656450463a6a19ec58c5252284a289f8669662f44989b2562e4658bb18a6a86a8bd0aa3144d88716e294ab0d12d433ca70bd0c717ab78a52fa27e6285bcc732cb38870ee06b504b71ae2d22f54316916653a2e17a1729f8d513a3346b9170bb5bd1f)
(k 8 25 0x35d3f504be8a3b1e3444d8a098a5249585ea9e1d415ea09aa173204316a097a9a9a51411ae2c56914f4a45f4a50c5050d7d4fc599a531663cb797a5a431625d410e2668668a52bc644911692fa695350a92c42c45e9aa4c5170c0a7e3545388909d2bcd6857ada06a9129fafa17a5f44494a15e4d84fd6f126514598b7282688a9ab62ca2ca8b93515e49d6914127e252688710e623c5c9691aa668504af28e56c5896953c53cbb2d42ac6894525227e6aa3e29e2825453f1025a4b295b2962a653ca295931c9d929262aa8cf018e6793f2565ec8b89a98626d410d8a6a5ecc79491356b48b94354cda840ade54422e408c74a48f99a59431aa59272d42d55902bd4326a0b32a4c70fe5ec53d3f11729c1149b1431f454d270d3a7e8fa825245a9ad3541749387d2aa544b79652b22d494b3a0d5274750b6a2e5885b4b516e49c9a8ab5f4a1))))
(br 152
(k 4 15 0x1655543e8cf3549b91712e4fca59711a256466923)
(br 159
(k 3 5 0x1412a631c6a96d)
(br 140
(k 8 29 0x2dc678d725e52c5152b22e204689a132a31c102a2a8255431c2f51718618622ca7917166a597b1175bcd489108d045a8266c61902628628ea10225cd68bd17130ca994a06095e1c4aa96d2e263cb28ab11e30c918dd2f4ae86098e6b8459a22846841ae45cc12f42948d1a21a4b50af18611a6b86198e48c5995b28c51c608712e22966e8d10ea5d4208a5142244cf0578c32f4678a0af622c2bcc52a65f43a85594a12633c61b0e374d48911a22852f06386899e5e8c529e2ac6e8a12ed350294bd28258cdd0bd5c557055a5e14218d1548d2561065e99e2c4ba9630578c72c62f4be9852ee48cc092b2344e95328aa08b505522c282b6a2e0a7555570fa19e9b8bb35458d5112f14151527)
(k 8 30 0x608a10dd10a33c6091f2aa9a8a293a2fab6a5249cbc89aa9e29c4a54115202bd4131cab1232ecbd2922aa2826398a19a688948da0c531c2dcdd22e524548a10da354678bd1d4246668bd2825a44d5551aa408a389a9ba1ba8b8cf17a2ae8f92720c3446e8fa02e4dd23e9a9452a626cb6a5214245ca314b344375570dd2ec5b46e8ba246938369aa28a4e8c50fa524548bd2d42aabd963176694cb95328649cb88811663446396d2c412a59c2bc56c60861a9e51cb8a963146a86ea4633c48d1f4d4334c72ae24693a5227452d6d08b2c4b494117a468ab8adac651c8f92f18a174505450dd2ec26a948cd49c304c70dd33cb89593221172343e9590ba5157d093a6a354a51021ba588bd2d2ae814e938812ca2dd5522e5b4629491a22a4a894b28a2f537)))))))
(br 115
(k 1 0 0x0)
(br 70
(k 7 23 0x1bc4c93f1292d2a3822230c972d628c3988919e53c538ad1aa31460a6e19a345234d42955d1512d26a4349790f226ca08cd2522b4628af2fa30429452d3f2923149b9852ee3055d2da2f48c89d2d431c0994a4b4a6a19c4e8c12a260d3718a988db)
(br 146
(br 80
(k 7 23 0x14727e5a430cc71262e48f88708a1f45b9a55041665ac3e94b1535b4c192f2de5a58d2320af635353542ccb48ea147355811495f4355593325443555d0cd1a257c54c448d12b28b9812aa5f48f96f3322ccae895264464a5)
(k 8 32 0xd085998513f5dcb492b0bd5bc6b9171a216b1792ec6597b31a50d850c48b30e650ca519e5455d153344aa85bc8f4ac6849d29e28ab484eb2628ebb8bca968c8bcafa888aea5e088aa61ec6b9853521544a8bb1861c4be91e9a80f9355249882ccaf2de5f5590bb9665a4ac89927e2dcc504797752ccd23e28a15e1ae24cb532628c538b709d33cbb8c31766849897a1b42f47d32e17a8f8678e6166669b12c62f2b4846461433d2b514b588cb421a2399172c64fcbd08f3344c836ad23149a9775442c4a289319ec688b8bb91954cb491f2924d57d05d85146f2cec597a21c3696331a3448150415e35c574c30ea8897213a2bcb485b4aea96bb94f2f65bcc48bb25e5f4658b331c45c52815e599352ba464ac8892ee295471525a8cf26247cd5))
(br 80
(k 5 20 0x524355351375c4b09411555748b866aa2204334d11235dc2d4973029496904e98e8c8949822c49f87d)
(br 75
(k 7 29 0xad2d42d66794b0269410992be356bca6a19430ca09069b9173342d44389b14a2f4ad32a2d2c28a8aaa30a0b54d463a7e554678d22962e4af1532a2b6a2230416f22ec495f335230b192928e2bca891718666a621112dc638af2a63e88893a28e5e43c8a288899a34423cbd15a1a4166889725ec39a6a31c608cf0ae1329888113aae8db01c53f1521dc408c12629a8cf13a36c7b2ee4bc58919)
(k 8 37 0xaf2f409d16a95a8e6a87d2522b41e4611295745bc83464388911293042d4d1063a52a88a5aee5a46d899051ccf354891531aa5288ca6e45c252aaa9215e1e531162252ac97127e0f615e5aa221aa2aa8ca4622227e59cb79792c65448f8a925e2e4445532924ac8b96a668a384896b26219ca88c113a5ed452e24dc6683c9362646595d27e27e47cb495d2d46d94b1194a42d54922ebe8948c285991e47ca78b72c60c314e2ecbc97d16e5044a91eaa832c5ba2215e3d8bb2fa9f85e8db0da1d45baa65642dc690db4dc4fd4b07317236d9305791e2dc5d99a48c15a598cd4a42f4c12d4638d519e4c497a6a08cb0a2c4cd97316e28a6088ca6e5a95f112204a58a917a5dc8b8c719e4fcb493122236d6d))))))))))))
(br 64
(br 106
(k 7 33 0x29d152725c88a8af2c628c8d0a720c4c89d0a72844753727a494a483d8e72ae4f4b193f24a2544e89926e505211d61765288aa368f8579151122744f9231463ad170af32c45cb319a30c5888f97a13a2bc398bb112454488951ce264454a32be2c45e8b32763346188d31c31ca09172be234668b91863ac8f8d325c548cf24e4d496919)
(br 96
(k 7 27 0x5187b4744594b2f226a4a89aa8e0914d55d1194a4918a195745cad81948c91d28a5549ba4e2344d91f32c49c24e3591f10a59c475450be22cc319648c94a5629645c5195618f4ac948cb12a5e4a395b4fc0bd5649f94111616e28c4ac8b4d44d49709b1144ac852528e8c512a48d3307314e2145c95d12225c4e8a312a6b86b87d14e22c4a91f11f4b405b254c322e9489d12621d1b3749c92115e2cc418a5)
(br 80
(k 8 45 0x156214468732529598624cb387711e21ca49632ae28d1d2361d43f92314e6e8b71d62a4698968eb32c9288d976186588cf1ce19a46caf8711524d40a0ad2429750d72863c9ba2a46689f0b19ba21497474ae83aa5a23a7587f07f2c4328e719628c928d345c578c706590e27a3e91b1252bc4d88d10a3ac738d719e2c4948cd2742369a9171561342e89d19631c578b11721f47588d286194699252541964fc2189aa5a4bc9f2465c47587f19e2c46b8cd1462542c26193d11e1ba9592307923a5044696e4b4758e70fe28ca78d745c6988ba361ba5495d13a2ec578c724a9385c966063a7e3744dc6992d45c5d95d474928c312a2649494126a3352127245468919)
(br 136
(br 110
(br 139
(k 7 31 0x17a3ac26a5b89f29e4dc9688912a12c3d89392d29c194bd0712ac254550971fc4ac669d6618d705352b26e4a4b710e1fc488931332ac8c95929e5044f92d19a23e478a722c35c5e8ea1162e623cb395b23e53cc326e5046b97213350d570c31d65889d0c32141fcc50b718a65c419412b63acae899b0a9f89a82f4a51ae398b11724fc2e95f1122748c8c50fe53c4fa7a13d4a44389d24e57c30d690c55051b045a5a24e398ab27a4d4cb)
(br 94
(k 7 28 0x4ec15c08b5352b474a195d14d4d4108af89b12e6b86511a3144aa660969632a653c4588f2da5651d27a3144aa6659ca38b6266389191630f28d846a4e2563f89990a10a24e539d60ae0fa47c8ca3a26c5395510a2544788d28c1169997933c51cad88325a50c8f92713d23ec9893ace2326b89692b1d62f88f93329cc30aaa4e2f229cb70fa16e62830d2d17224ca1a6a16e468d74dc4dc2545395d5543a8d72323acb1)
(k 8 29 0xc313f2dc08330c9fa4e53c9b94113a4b43a89906d11624e24e369321f47596e1624a86f1432ac4293e12a438a592723eab86ac2564fade65c9496b30651c4791923e26c3795349c498ab0c2214c50c50da47cad91927a53cba94327622ca70b114a26c2c49523e4b89581fc959864f94727a4649d861a3e26c418a728c4ac9a9720a305f4b4c327a2de5b8851726786682dc2c25ecb72944e8572824b42dd750ce214498b122c53ca30be2accb94726e49c378771d63152b4cc1864ac9546c15f2e44c8cd26e4a48c916554538cb2c62c4ab89a937254d7)))
(br 102
(br 85
(br 107
(k 6 15 0x1e48b2953713325c3883796646c27e4b87326c2829991a27c1668d8f616675915063a4a5044f96113347c31d3d25622e9087b13f26c235431d646d23)
(br 117
(k 2 2 0x5b8b3)
(br 99
(k 7 20 0x57c30d3f03da6659cb4896a86658658d62cc17c4694b06b27c4b84b0e662c51d232a6166619354ac19624aa7a7e28e599672ae5b4a2a8225629699a420b312a166454cd95318a26427a560d64f9294b432d3f08b50c1ecaf13f256999630cb4851712d13d2cd1b0958cb0fe30d3f2da2a418a9f9062be4b88d8c32865984f94f4d44cc32c5148537)
(k 8 25 0x25409545c1c49914a578872464dcb187f32c468a31162c611753c3a98b3025645f2da5142bd1f24628c23432963242654c28af12e11a9189ba4a5749a92d2821d423ea0a8a99825a8ba7e4d43a9452565996e05791e25a9594f23e2b29f89aa6e26e47d630af21d1728a1ac418b31366183443a96e5d84dc3454111a5a4a98a925615e6595d26a52c96851186998b32421ed1d047a9e50c30c772e625caf93f3025b4b191f16612e919ad11729ea994523a20c4d8bb4544544dd2d0752a445d2b11f1cc23ca313622c8e890a8a2ec9f12b14547c59859a5a57c9193714a26d1b))))
(br 145
(k 8 25 0xcb18a16e8f8c7152454599450d10d724e9f92129a28ac289525a25a6289b28627e4848b0d756c31d2b0a696e8f899a2a41826e4186f2dc3d8a30fe4ac8f93d17a2144a85b94a2668a93213f2343ac9f13224c9592d1462544fcb910e12a638bd1665154f0bd242254638b914a2825993d22a53c4f8a933c13b31cb49812ee62c5289b2523ac832b25145c85148335c35cbd1a21a29b94f23e1fd250951722946288a8d64b4659272b249459a2e2425d835d252662648b8bb0c732c5e8958ea294428950d709fab28b9660b34fc8f9362f60cb166a198e26c679712ae56ca0a8a28a35c6386397668832c639214cc5d91714633c4f92b1ae2cc428950fe50c528329529b85b8d716f5048b93349c97)
(br 107
(k 6 25 0x4b9354ac4951707226c388cf16e47c9989918e2e45f4a9117172b985991723e4cc3c8c7152b485c9062f44dc5487d12a2e49e8630aa26c5ba822568d87b0bd2348a8af)
(br 141
(k 4 8 0x4d9d62b68a8a91764dc528b3)
(br 150
(k 8 30 0x49c57c57d2713e13ea9a5624c32c29ad618ecb9452522b299892a7e5b46954328e286df829ab621c14d570cb2ec9729e24e2f4bd92b26a474af89f2da5f4c59452862bc4fd611731bc51c8332e56c2dd4f2524ecb309f0196958832764a95b2bcc31d614c4e8a9017d154acb723453c5eca78cb2528ba7a0254948b92b29e4d42a84192a6882bcc716d45c6898a0b725c9b049d2b2c250c9716f254be92914329ea284d9764542dd3513e28e55cb6945484254c70952bc9d8b333c26a45c5b8c30c35ccb193d0bd3440ca92a4e23430c31cb325432c93a8a27a5d89388f1526792e31537)
(k 8 35 0x29a1694943d8711329a9212da2f51712923c3e93b12b4dc5d84f98e24aac893ac212b4dc68957296314a7a8226e3289a93f574063a4a5d45295b4ad37474495450991293ad4313709283aa6e51c2285530a5b8c712a2e4628a92522952732c1372c26144e87d2dc4fd431252e41864785f2865294b10a2543193524e4b94f4cc1274ac9a92e584b695d2b64eca2849d3728a4d53328617c358510f22cc23d4f33c49467899a7e4d84d82889087132c518a91721943b92b1364b85b8c30f21ac4a8b91363154113745d1f09396e57c5d8cf0fa266195372c22e44dc9513716ea08c51a206525c3b8b327645cb98d129e6588f9363789b8a518e052a6e4b9414cc485170c650c2a85b9363153d09992745c6389d17a26c628b723402f9272dc2dc790e6175370b723e4f49f12616e5e8a312719c4e8338e224e5c8951664b9470c61546289b09f0954dc518c72be2dc2dcb91666788d20c8a8af))))))
(br 98
(br 105
(k 8 28 0x9d91726e55c959291328f895847c8d4d4919371329388b8fa3444e89da7a22a4ac9d9332d24dc93ab224656d4113d1944f51914155426a46c6588515248c9e89b27c2e8b915e4554508a93e5148c8339a24f4a0895a662569191b0ea8e895865a2e9682a48ba4e24e5790e282152127504af122419792d62646592d14345c9993d09d3442ac61a6e08ead88b90e2e53f04548b94e1c49fa3e22e579550ca4644386b1964b47f0474a9186214b688d0c34551f2aa4f49693328e2e43f8af23c45c8b099a3a5549693f36c22c4c89f0b929c32caf11d2acc7)
(br 85
(k 7 27 0x23e1a94b45b96d096ade53492ab6604549690e629499a9e15ea280c323d172bd6326e16e5c82369f94d256144398a90fe5642e986104a293e09d294a70b748c428db0329864b4b313d14f4b4418871b629c5996928a55491a2a1331a28f9231b652c9f89f25a2825788aa365d83445da3e2e44387b2462145484398632c4ccdb0a94fcaa94b13e1fc968b32368e84a89f9961ac91899a860c29b8d10a62cc4ac8b13245c5398e1b630c9b)
(k 8 29 0x22cb709d13224c488bd25a54c4798e15329c9688b0fa56c8d95e25a16f49c4c93d2b246c9f98e9588ea6a36c2445b98613249d1514f2822f4918cb14e1b631c18e9695e1b62bc4289d0be31c2bd412ce32c692469386d8c34dc23a6f5271f44cd8109ba4eb689394a18e5c86184594e8d91a0bd24ea98baa6a18654899a6e27c3f844a3616e328939a24fc4284fa2a2666d8bb47c66422416e52cb59732b632d4d1162ea9f91a968851522cc8a91b10e1229188c94a65422cb92666042e559043a46a096d057a32b183f8a54dd17)))
(br 94
(br 150
(k 8 25 0x970821e54349c5a51d26623aa788ea9a5644ad3f0ea11a29c678fa18651c4a89b12b33c5388ea664f4ac8db20c30c25ccf5144aca291d12b464a7ae607d0aa53c9aa56514688a72660af15ccf0f25b8378959865589f92b56c4acada3615b33d2309b256564a087f18646c5b9272ea4f4eb0c714e0af30c8d8a356cac85b92e48c9f857a7a3ac3aa2e1564743a93b11d2bca78792561949f9591275145b9231d65982da4b94d28a4849593f2b2474514ac87d1523284bab622e59855097256679862dd37)
(br 142
(k 8 26 0xc71271dc618b30431065384952718ea785391a18e1fc5992b2ac53c49ca5172484418971cc53c7d17b26c4cc528b312e26c5b9211334ac5c95e13318e6146891912e5592314e1f44d895a4eb7868ab623230c15e2e4529560b4ac62bcab186215192ee156a6a6611c2954f0430552ac790b723416e57af628a918559b60af2ac469352861fc3b9cd1865753f47c57415e1f4c89772e2a293d2828f95729e62ca689d1a236c30cc708f4ac5c94b1664859508f94e2dc3a92b3ac4dc91a3611930e26c5c96f27e938a0a4212525c499562324784ba6e12e48c730791fc1ec49d2b2765543894f2ee2ccad92127e5789b9a52ee5d4a69232aa468559450e24fc3f98f26e8f82942249ba3226d3308e0daa788d2aa4589b92346cd7)
(br 145
(k 5 19 0x27a35c5d9692c25544b99b2b21fc58867a3650c48468a8a13675852a9a2a45b927)
(br 70
(k 6 20 0x27a538ba89d10a8f85508f9d6908b936a4ecd29855b4c08c72aa15b27e9a9ae0eb4d54d090a6a4eca6a6e12e9387d)
(br 147
(k 7 20 0x845395e1d4ac8a51864181f52b0e6232c38db25c26d631721544644952b1762e4792364fc1742564b9862e44ea6e28635c958c716e33c9f91f172bd82bc464c326e4fc8d8b91e54f095a322cca191b27e1869b88ca8253d4b0a7a3226c28e515192de4cc6d8c70c226467af62323988ca965c41e4bb11247c7b)
(k 8 25 0x8f97622c3ea422cc5b85b1b62426b84853718e12e26a9987f30c5986b8c708e25c9287f166a08b12ac4cc9b0999ae294a289b2bc1fc4dcab4ac2dd4f27623e2829e981162564a795f0549862c5371668d84dcd70a2a7a574cf16e2aca19690d71671ae1ed3328252cc99374d4ad8b096d34e2a4a195727a186ae8b71ae13b1ae9a8a519e4dc5487d46c4e85b91b19ebb83c89715c588bba828f82ee6b91f19e99857162584a093553c26a998974ac58ca087d3025dd171668c850d3327e154ba89b15e58ca788b8d72b224a9b92b0aa2a6a78b123255935276a68b69192ee534ac94527633ca18b724a25d5509b27e1364cc2e93b25651ca79574d44a8b12a630c5b853a2e2cceb))))))
(br 92
(k 8 29 0x24248ca295b2de23c8d8aaa7a52c554d292114e9b895a9e09086b0de619ae1dcb693d13627a53895a9653d1503691d29a23c4d8cb0e64dcd32468f8348555212da194289a66784dc9727c48c5b96616e49cb68a68aca7a5b4d345c484a69451f44a85d15511713d2469995d18632c4d9292e623c4a89f2aa4dc4552712729c47c939374844751b0ab24ea594a36c578c72340af917694298750b71e45d86b1368a88711e1ae47d3f23652c938a719e528698e627ca7846a6e5542ea6a29e2357d08a8f21b4d295523a92941)
(br 107
(k 8 33 0x1230d10c30472dd252aa1663acce9370aa5d4428a92c651c3696d1165849493515726e4a4b08794cd1911d634266959472c65849493512b55c4cd3f1455549daba155475211331374ac65821a325bcd313716e574a28b31624653d16f1d646826e999a64643c8bd91a5849493d2562547592147c2564f4c30ee8d81b4eb45c0549a6cb85f2c61e44653d15d484578954cc8b8999d646c45cb32ac27e494699192c626c379552a49389712527cb092927a2666892b10a33c4a8b323645d23075a2e55c8e92b2aa4fcae85f2da4d49391b116061a668f93b27e23c9491b1562be45c4d5692e6a19550b74ac9186187d11229c5f08ba7a589a61064852512e254678a7917116254539252aa5789293d2cd1529463941)
(br 138
(k 8 28 0x47c6784d51f27cbb27e20c9584ac329a623ecb87727a1e4aa89724a26cb70909769189596210625c9505299e59867a9e24e8b86443c8651161a6b4890a8e25cab84fa7e17c4ad4b16653c4a94a49434cb094f24a8b869a3a2e69e97d1275542e9860b709596e48c8d92914e9391d0ca06530caf2aa698a9a7a22c4d86196214e4b94f1d636c4891a0a723e59c8d93527e4ac438a911e26c5b94a1d45991d2aa14a9195624663846893899a861c43a88d25c538a317653cad86f0f218e558eb26a96845c9295527e1a64accf23a11e8f94a11c2952316214a598a90ba31c85)
(br 66
(k 5 15 0x7584f830d1f34d1d13a528a91564f4598650e231c4a8d1)
(br 74
(k 3 7 0x16349c3c9215344d8af)
(br 50
(k 6 22 0x18d0cb47c4ac11f614a7a3a2342691904d4ac23cb111d6344746b32c3b822ccb0be34c8913608623420d5d1a62ac459a21a63e96e06b49c948ab28e5989a8cb45c23a999214f4464cf)
(k 8 25 0x4dc4641e4b749c3d8369861f44f8b322e4fc9092317329e50c9392b2462244d91f13a7589394526a5549f95e23e1e4bb02c49d16693893aa627c948a39d622c45d4f1764ec45d3f075a564d4af2421768faba13a2669b95623e52c478d1162564a78b315e45c67a7a16629c4682aade57439836ca726693897079494388469123ac2bc5b8fa1662bc2accb1621d4830af16e4d8639a212715e4ac699963ac3c88d47c464938830b74ac4cd5f0a226c2a93f1351192669b9960a94cc4dcab0fa1441acc313226cd30b893f4cc3f9590a29182acd30fe5a44894e1e41a253aaa02b1525b94f0f24ac559162321f4bb08926a1e4aa96f2bc5649393552c23e9f9d62aa26a939452de56c4d85ba565752113716e4f4a292127e53c918ab2cc48d1b2951d)))))))))))
(br 144
(k 5 22 0xaf2aa1492aa9b88b95e31c8a9231368e8474a75147385ea4a22e698dd186254669191324d494941)
(br 140
(k 7 37 0x30ceb0bc91f3022544296128e1d6948ab30cab86712609f1e4938831262ac9596e4f44ba2e1629685593a08ba9a938730fe2c44296d27a474969452c65d4a78ab0de4d4cb1172a430c8b07593e518d719e093af226c9d8ab2a622c9a95b1aeb09812f42ce35d3546c314116758852ba4bca396127a5289d27635c4a8a919e32c4b86193d27654c4294f2c21f4bd5c427c45ccb11730d4122a4cc698af1762cc638d1)
(br 115
(k 1 0 0x0)
(br 110
(br 103
(k 2 3 0x4d496927)
(br 74
(k 4 8 0x12d30ca986193518a50c938a19968b8bd)
(br 142
(br 117
(k 5 14 0x12b22e1172ea5142e98614e4f49197a9b89590617aa18a195625a4d84f9961625491f)
(br 101
(k 5 18 0x27c14e5482a47f2dc58a4e14eb384f90a27a959832b62829489e92952c26c732a60a719d172ea27e45971)
(br 79
(k 6 22 0x9a88f0e21fcaa89b18a2960c52ce2e4c3146214bd88f4fc968b5a3e1e45e4911361ed2716256c45ca71412acb88d7)
(br 72
(k 2 3 0x23c5385b)
(br 98
(k 4 8 0x66819d272563028d98624c4d8a9)
(br 107
(k 7 22 0xb646cbd0b745c5294b10e1c43f88d0a55345485e97152432a5497217530c5a5334d430a13d2dc49b0299a8a17b13326466a56624b68b90fe48c9785ea865259113713547c9e96728a5255718113354c9a9492eabc8a19174a42a46743a9452dcab93f2925542e48526e21d410971452a4b1)
(k 8 32 0x650aa23c3a9732ce56c9b94323e6445287d15329cbc852a2e22e53c5e99103d2941b59931a5c84da921fc5892914508ba5624e9b91f29e26d691171fc1fd490bd0e6428a794629a9485384529e26c3892946c5d49494928a53caa91b6444d54104488f2dc2e8b112b294a48a31334fcab96729e4dc2184b9561bc4687f22cc30a29355a4a08a708a2c4a495222e514a189906a114448a926a16295a5a0a91693165fca98932f25549e8a526e16e8f85d1464b48b29e9997b13358c2a5570ce12b22c428732ae19cbd9672aca4812d65cbda564dca7a6628c5c9290ce5253f12d10a514338b917c3788b8ee21c3f85ca4e46ccd)))))))
(k 7 27 0x4a4eb2ee54c4f875a9220cb3844a3e50c9e92745c519751624ac5e91b1362144d417b3ac4ac2dd374ccab89598a46c29d3d14d1d420d2d15d2e452cb123e302a1853a4e34a42a2e9484caea2f44d98626a6b88fa8a09a8c545ca58938e658cb88eb4a4488852ea2c4a28ab32caa8a9))))
(k 8 20 0x176528d326e2e45b8cb29e504504bd18a25a2464b49d97a14aa285ca2a22a4685c9a68f88aa7a2366382b2579632665e8c52fa2544e8992925c4a68910f225c4691545c29c53c47cbd12e2bd3310626e8d8294ab45c3ac850bd4b42f4b30af1d64d85b91a14a2a44cc52a465c852c4b9251064e87d09d48c598b932c2e49794b454554d3028a3e17c4cca711f1064b446b0a2461a93b29618e958a514f12331d3712b46c34c8f8f62cc29c9995d0f6455170ab133294650ab22e9784545c8a92ae698b727e21c9b3151d)))))))))
(br 136
(br 139
(br 110
(br 117
(k 5 24 0xa694f2ba25cb688b2c64cc8d9592a655c93857ab6214a098657c558b719a29c8f93f)
(br 141
(k 5 22 0x5c4ba9532ca6192d2829586b11e53c2f48513a2b4438b113d2e456ca799a18652ca716749c4995f)
(br 63
(k 6 28 0x17353c9396f106055a6e53c9e9ab2de234b716225a5e88516a24e4a8730f624c1dc9712d20c5289695ea589694e19aa195723e35cb595b)
(k 8 31 0x25c498ad2ba57c9e94f28e2ac538af12b09596e20cb689113747cc30da1d422cad08b57c33857c772fe4dcb90b72d44282565b9372da2a6c58a69564585b08b1c4a396b1626b84594e26e16e57c44a565ac558a725c58451d35346214af8ad25426a61ab69985b866a6a574b395b28253d630b90be4ac4a86b29620c5a45b94125265c9e93730c22caf13a16e53a8604794b4d4c32be214ac85b93d10a5d55309525c295313125dc5897a16261c578672626585b8c30d61ec5597b2d651c4b9a332e5fcb981e54b4ac3a8d746452c5e8cd12a32cc50cb17a23c488ab15e254618a718a4c46b895b2e4f86b8cb05e86d286585372dc4f867135286d59853465ccb794732e53c25a4d4428972d65ec2b8d722c772b620c628af4fc1ac4c44654332c368668b113e9586591e0b65e8a18a6a565b88c8b51474ac2bcc514e9686592d29658c478a74d41ac3d92e93852c19a5b95616ead8c512a49cb5a664b557))))
(br 138
(br 105
(k 8 29 0x234528348751232341164c4bbabe4fc5187335c57d4b04f4469ae458790e652c9f84592e528348d70ae46c3d8529523697d2e424e5291236c2be2f8538de6382e45291a5a48513d08b27e5291f0e654c6d97d25a3e829446aba1ae2c8a92c42947f048cc70f646c959ae58c389250ee47ca593e1ae43827caf96e36c20cc70a529c5891f1564b4be95e25654ca5925112564948b125a7584f93f2862e48f8a730c2949908908935c2ac47cc310e52c4988d2e42e4ac86f24e4b44c87f16e20c9495a13f2be494589230e64b4d74f48d8af1b65a8c38d724e264539312d22bc5592913e1dc6392d32c29c9885c98e4ac29d1b16a14a32895a464b42564f98625a30cab0b958c29427cc347cc5)
(br 145
(k 7 27 0x17229c2e4d705b99a2c4a18c514e5589ea662cc6d89f9961ae314a1822ccb2ea35c53d2d242468669666386b86b94b1cc2b49688d31c830b316e20c6d8a714f31c7f0b725232cb18c714e10e5343da862c4bb88d25c53453465d6116e5e490a7e62ca78a30e61b6338659ae29cb99572be5bcb393328e5c4b496325a9384f55946c4aceb)
(br 143
(k 2 2 0x9a97d)
(br 107
(k 7 26 0x2e64cccb831ca908f1352ac5699a19aaca561964d55b10e5b45384acad2dc2b646a7a19a5985493d16e588989864a42bc4c4c716e30c4c4cb24e5bc94a7e2b657c4a8890da30c658f2968850b7186256558732364d4909292d44b4af90612d19a30d6f18e09519a3ad2d13e1a45893f27a5592910a9285697225652943)
(br 150
(k 8 23 0x9282a4ab0c74c4b304a93130a24ccd18620c9992725222c3c9962b612a2ac32cc329a1f57313f5bc4c5852522bc9708f0c31b43b95d2dc2c45585796a538588619561e43e8b724eb08668b54f415e6392716e569350538c30de66c3b96d2962ad4f0cf93f2fea9893a9e13d29e5d5316944cc5313156c9a95d2965e4a69962d48d09f0b51a49885f0af31455849da94d4498468c531c254b10ea0fa54863abe15225c9388d24449c4d54f15231cb705ad2731cad16f16f4d45cd2709557c4d4c515a29e5985796a4f4ac8ac893ade4b84b8469565b8ac846a62a999a958eb)
(k 8 31 0x15249ccb8c52e257c909611944fca1a9e5a450d4d2662245696a4d44687704b9d60eb18650c3c9731121fcb5534b296914f32c628ad12733416a57ab20d28af2d54b0eb535252ea46c14b2bcb5159314568550ce1e43348d37a46cba9874a52b10e36c0a9916959852d4c38972fe17c4f8832c656cb088d2da2b4be95f286116628db0ee2cc5c96e14f50cba91b29c2dd3d18e0579520a695254d5929e2cccd2fa2b2948b70f229eb882e94f5744953f23619a5b5351352fa3348d08d17113532d4f2665849591b4f490850cc329e1cc5188d11623c8d8db15eb18eb52c3349e89aa9e4ac6395a55931))))))
(br 146
(br 117
(k 8 33 0x2dc52c1663688f5342e87b05b8771b45a93e5b4318a6a4e1ae4185b8ca47c4b8938554aca510a13e1861ae3b84f83f89a922a786511e5b43196648ca51460fe154ab0e218635c9914b214a0867d351265fcb798f3061ecbb95328e22ca08550e2958478b72d42652116f0d753c9588f16a5c84793525c2e51f3341fc4acc31f428c4f8972825349087d4b42e4959272fa54c3e92d25426a528c31661340ee30c6d2dc4a95216614f312348732f6174558ad8ab1642b8a31261ec43823c5927cb69273345a9210fa254419411322a48f93a0598ba244548b712e618b90fa2744a95e05d4d5191121726985283b94f5349397d06d5b4388d3232264429411122743e8a912a4b4a7)
(br 147
(k 7 20 0x12d16b54c5b89d03396a2a6b38d713e13a4b8b38e65e4cc8a511950ccb05aa7ea5833443ae62bc448a71ae53c6298e09d15e5bd5317331c274b7ace1acbf8d734c54ca79512fe25aaf8730bc8bcaee4b8a52bab793515152c13ea998534d2b0b194f2e64ad6f30651c2d5530bcaa65293162c59c5984b56f32c8c94330652d7d0c31a616aa594d2da5f4538a0a9e14c5e9790ee5c8db)
(br 150
(br 105
(k 4 12 0x61a9a5aca9ab258c9894b12e2749193f)
(br 72
(k 6 21 0x35c3294f0c532c5b845ac60ba618668a78ca30ccf9774fc334990aa1664e85585d4c425c7d0ea1143689514e2c48c8af)
(k 8 27 0x2c473cb712e1b43789d1961d43e87927e31c3482648f13a2bcc59770de5b4a7825c4f93a054518c315e114114b72cc2b2549961a22ccbd0b71f41a24e8f227e2cc4998a66815e549564383d9ae0c52bc314c70c61943e8791ae1fc951691661b415c970ea274438694643443d8368990a58f608b35d3f2f5a903d8fa2e8a7912152598449a90b4464668822c40f62cc629532bc6886b9464f55902ac4a8931fccd13e2dc3991918a1b40c8a91122c45644108411e3e84a99a4b8618af1a935c4c8b10a9084550b198635c3e80515e29c6903e9ae2cc518ab1a252d8d0b32743a96a25662c448c50a898e598a72fa1f5230af0af2be56c398970ea1f41864796aac8871462749193f20c19a4789f96612e658690cd1cc5385488b35cc683fb061963e82accd21c2ac8317b18a618b297d48d31)))
(k 6 21 0xc72ac286559531410c72de2dc2b6b994b4fcbb99a6ed3716f2e428d1f07d18ebe85a8f22da545a906d29c2dd9706395656cd730ab184e84789d2d4af10626e35cd3))))
(br 150
(br 98
(k 8 25 0x17aa58952ae46c5a92753c8c87708d29c638831a937a32e2f25793328e59430a565ccada9a2b623d63053d4b6a449d2b2cc0d230c9e8994ad5914b4dc31ca904fa6e31c3d93d2c624c659a611b53d6d049c6389d2a51911a98893a4616e464989370ac9865b44c48f1964f86598e29c918b32ac17c2dc8f18e2444c4cb15a2a49397725629e4ac7b0ab05f2dc650951314acaf1372d415265a462f2644c296d0954c42c8652462741bca927a49c488af2cccd)
(br 90
(k 8 25 0xcb0ad851a7e32c6697312a1ed590af53ca692312346cd707f2cc17a57a9615a2dd5d12e0d72dc3355f58c27c4f4acaa25744a9863261ae344cd4d40d14dc8d9952466b9a606d35c344b311b1861b44a8ad0b3334b08d10fa57ccbab20da2a8369a64d4a924e26a15e2362bcd756c4d4cd15129e2b6668b7a6a4cc548f62f630d9114d1912cd27057a4e4188dafe1864b89d061b124d53709715e53c4493d1262ac9b89e9666585489f34c186534698975649a9852ae11e939950892ac564cd13a5b84ba4695835cb19272c225424ccb1864dd4d0c356c49c970af2cd19)
(br 102
(br 202
(k 6 12 0x2de4a92e0cab29510eb4d46442a49515e1bd4f08d96f4ac998d71d6bf8558b72a24d55b0164951566449e95116e9587d1525e96d)
(br 42
(k 6 17 0x15e15648c5e95b24e1fc3b811a989566b92a30a1044e87d26e3a8c315a0ab17cb70156688452346186f2da1e56517a26e548991442ac56c7b4d47593d)
(br 178
(k 8 24 0x1312565b8a91961964b8990689262bc9509511e3ac9f13130c15e4b8eb29eb68b69312b44c43a96615ac48b69235444ac9b8af29e3c86ba7a2564c45485993f0754c4650ad05465c548af56c4853d1370ec2a4cb15f18e22c4f8af2426240a93d18632c5491a2642561a42998e1964fd4f05f2bc568b31864a8398c715e5bccf87f31625c6184a996bd85b8912ba0544c4953124f55905995f0d158cb715a2644a84a0a62b4598252de4a4a094b29e4f45bada332614b6aa23acab06887d2dc5485492a1529b93d3125443c8ad1662280bed491b2567045ba6e32c6b8af3162963d9b51d65b535)
(k 7 21 0x4b8c71d635c31d6d09511e28c2da9a9862446586506192a48c30d3119613431c659351d4759560ea4e89a8ab2cd7505e52b13151cb7abe56cc88cb18662451d6d61413e9b95a262318758c75444c4618770cb2cca991b0ca35c9489d2da938156658bd2b63a8971634d43e84b9a221c5684c91e0b32465588b0fe23cb795135c2debab4a54846863828c6b91a1fc54935254568b34acaf02689899648c599351863457512b12b4dc972a65b93d))))
(k 8 25 0x1564a8bd26a21c9f89731c3a93d2da4dc3e95b05b5332ca34d312a25bc5484326e1449a8568da26a8c8698912321f4988a91462bc2a8651a264c890a948c5753d35c13f22cd713756cae92310629c9594f0da262638972962f49396e29e15211e9b92b35c3e8b70b72f69f8d10f252c9e8975d426ab993714e56ca79752462ac4f8b70bd35c6896617a34ceb04691e266989a5119614ac8ba8fa24e2a93f27a2a4a89860af2543988d0fa3acba8d326e4e8cb))))
(br 140
(k 5 17 0x135052a7a58c6292b2f44d5410c352c4d52926e274a889f16653ca68eb)
(br 154
(k 8 29 0xeb27e1a43289114a2245b83b8b1ac2334b294114162c5285330a5c8669863445692918e314658b3057ccd4fc52879106234538132689972ea22c5b99d14e5856317a2e4448a51ae6189f8ab31cb58cb3169b92b0b19663426b8b6a8265456d8b2be31cc28af1d655c9fa360cd17a758d1112254b38a50cd112af8a71661d6a5875aba2a252cc78871a22cd5718e32cb694d15a3149ba9e15f0a89d62944987f0f25a95d4aca58b715e31c659792fe0cd504a789f2f231c949662b4628a72da4fd2705356d0b8a7e9ba42594b484cd63504c28c529ea1864c3346b8a556c329a516a5594d1061e42ac972a24fd3d0314248af2bead9692ce1ccab2c26949491f27a50ca394f29a55c5295d4c41726b86ba4229a5a4948d70f65b5270c74c49b93d12e3acd3)
(k 8 28 0x5bc428b917d15f2a29187f3345782153134c34469aae0c52b25c4dc8b11729b9334fc236918f2141334ad03d8559ae18a418711721f435ccd0de1e432a3636c314c716e2bc2dca52ae5e8668d7061a6e48c528d746c564a78b72f4ab8d32d4236156429ae5b49896516d294578c728655c698e626234d5d026e68a9e48cc52ba2f4958831b632cbd95f28634c5ba962862f49b94b1a6282b692e09e9411374ac9f95618e4fcd113d1bc12a558f212ac2898a46668628752b44185e8d716e52c9196a2b269a9a2862be98ac61721dc4e88f19618aa7a4e14a30ceb13f1410b28a52ace69915b49f99a236918b6aba23eb19271a63ad21)))))))
(br 143
(br 110
(k 8 35 0x14322ca891d2ea2bc3b85b91a65c93a665cc1272dc8caa65cc9b8972d656ccd8953122ac6788d16221429498a3a5e8c514d0bd4649497d33656cba9712824dc5594f23a618628af13354467b0e0d726e9999b2fa474c3b2629e24eae943232504be9292a2bd84a93b59c5349dada2322eaa98aca564a56f15d29ab18ae88b55c8d854c56c8e8d729e574bd0f6505331412542dca7073314474a795d33c1dc5b44aaa6534a195d2c6282be9192e64dca394f30c30a5e94114146d570c399912a5f4bd2da1ecae8ad14e62cbc97b2762dca0a4e9a8998a9aba5bc3997d0fe2a68c97315117a2e45787f19e30cb99474ac5f5670b5236225630bea366289aaae9e82f4ab16a7584d4a688f14e4a9962d61672ba939712ee2cea691d2d6106a1a565ecb19371274ecad87b12b1322dc589531d61bc439370fe65820ca08792d656c9d8850fe50c2997b0ce9587b2d44d4a70af5d4a785baae22c4d4ab27a35c9f)
(br 105
(br 109
(k 6 19 0x5583c96e33c4f9410e2224398a90fa1d44c84cd4d2be504ae9312ae1ec9f8890b727cb09372a24688513a18a9291b)
(br 104
(k 8 33 0x8e88b294b70e61dc3f8972b24c4b08ab136504535212fa14a9e89912751416a9986d2fa264750f624e618938fa2ec5883e87b0de1fc478938a50fe1b4988732dc5d9212b49482241b4a691e26e3293127a2c43f8d70f65292949416a478ad21449c4d8a5314294294c52744742349b2f622c958cb2b62249f8b78a31274dc388a70f222c534bb2ea2146595b23c4955d2fa5844949d2461ec49c494a50921fc3887d0f6274b512135c27492a5224a9e8619564f8ad82d93714a694229753143886d13a18a54cac862afa50438a7a2c51b)
(br 79
(k 8 31 0x28a29a6288d23a1c4d18cb4fc8c85aa5613656862b162d2b1a4e2ac8f093a2ab093d062a4e484578ee16a494938cf1122ec588af0ee514488b719c4b8569ae55c16aa996d2fa464a0925115314b19572a25149e8e60c323a4ed274dc9488e8aea4a1dc9093115622c9e93a3ac514152619152da62a360a522a5a9411d653822a5a95a31430c6289396a4643b91e18a0ed370911362b40ecc511653895a8232c4dc3148f122474bb07355c24e2d48f33656d3f08f4f427a5a9451224c4b685289d94e2d4c51152bc4f5791272ec67a360a749c9b9194a4454629562764545589713255c454d719e5f46187315e0f6a0847a4e2bee39b526e5b465a422a64a4558852ba47452a4a3ad35)
(br 98
(k 5 12 0x2acaf0ad2569986d0999528a88aa4a1a423c990ea4f43f88d)
(k 8 33 0x6b81b4b92fe29c4b96d2a68a8cb1762641f4ad2ae505210fe2342428a8c32dc2b53105b94a1742387113655c65a3a18448c731254dc575290ad2422244c8a724a514309312c617c5d87b15626c6191e13f4544b8bb24a678568712144883f96216a4e8495213ac4dc908c32da28ca691925608c996528c31cc5c84acb92345585c8b518615ca69210831b40da46a56184558730a51d42949b05589716e8a9121c4488528892144747d1332644dc558972c41945589096a4dc5ca4a6b88e8d71232e45a95a04d2942899b0e22245c93724a5ccc897d1454649083996a478196535692be184be93f4545887d11d0da1cd2517630c4d871172578589352fa5dc388572565848d8af2421ec26cc31252e4cf0b715e5b4658892ea4844292508935c4ba8209b33c5b852a565848c9a5242224428ad2744744748d1862c49294e5489585b85ca2a56823a568bb22c7595615e4c84596230c77)))))
(br 109
(k 5 16 0xbd15a3142dcb788512a57cb095148c4695d26a27cab10624a8a8cf)
(br 140
(br 117
(k 1 1 0xa5)
(br 168
(k 5 25 0xc34f4a0b0a5e46b961332604b886d2de2a4ae8b892e4dcbe92754ca696924632c67975)
(br 147
(k 6 21 0x1435745744e8891222c44b8a95141a2a2a820f2ca8ae9871a22a44e9632b42948d18a2a65352b4748d96116a4a498895)
(br 166
(k 1 0 0x0)
(br 149
(k 5 23 0x1350b726a32cbb8d154cc399913562c474ad1315046b89523616e4e89f19e584a19472524ec55cb5)
(k 8 29 0x6b84595309e9ae30cad86bb16ae8bb2de27a5e45495b2d216a3895e2ba5c44c4ab2da5bcb495b66410661b0e15b58cc52f42946182ac468972dc4c4d713166458d6f0b756c518665350da504ae8558e24c4af19961c9197a186ba84596210e2dcc5053956214629232ea5d84b9968e815662c5f5fc479530bd16a152a288d11d1e42294e12e388529966882be56c43a3a5055d2ea0a52f53533c26a25cbc95d2f498ac228a2d41a2a99574f4ce96d4dc2f42acb716a3149d04d4c32f4b692316325c569410ea1a4bb93b0da2343e89116218a688872ea2a45a93713a4c4d68cb2540a90a72826b8deb4a2ec2d49b94a33c2d4af2de5ea6a15633cd1055afa604bc9612e253cbd96d0be2d435d6f12a20c129672b43e97513a1ae224a094729e5dcbc9752ce2744f85d8cf3625e4a516a5bcc09714f51b))))))
(br 145
(k 8 25 0x32d1d1365b8cd1ae998b397a04b8a516ab88cd4cc4385bb5618a5398712a398a299e50c22c678a718a4945e9522e49485a93a1fc4f8eb2ea54423422c22c2a4d71062c43b8ad2d65584697299845a862ce24a5b8d727c1a265a6e15227c5692a16e9592913a0a2a3a4b9511620b725c6b0f65e88e88e9a226e3445299a2b4b989527a2f42dc9b0a927c53d2b252274a305c92e0c492e8e94d27a4543ca662f4cb929141544cf08e9563f819a4d8b928a4f9252562a435d43145254a39d616e17a9998a9f83345c9151562f42e51d27a16abb8ad18a32c68a7e1d69494726e2dc998970e629cbb)
(br 155
(br 98
(k 6 18 0x27e5589515229c6197123a14aa9866a6a1b406893e5dc538be5d8c30e69385e9120688be1fc988c3116a293d26a1dc6502da6646c8d04f9763789f8ad17a418cb)
(br 90
(k 8 31 0x9a8286a2a4249cb598b302242ba88dab2172d08c30ad97a449932762c4334a52be27ebb89fa7a6b849ccd2ec2ec388a92be478242a299a564a197114118649d352dc17a319812b225d690b0a6aa6846cc30b749c4d53d29a57d67066a4e4f45dc9e8d72e2544558b730256d3f2b2a9851450cd11455345d8c3334cc8952e22e490a660651332dca927a19a514909a22c44a89d32c234a086bab62f427c8da7a32c5c94e13f26690813e90a7e15f4f4a8aee286be99358cb494d1535644fc448c32e627c535c949c4d4b916f065a7ab192735d25)
(k 8 29 0x34559068aa6af82ad3f65c2a5712a25844953d1255b4a185f53d282908398ad99a1765e850458d1d132534a88c30ba2ec2dd254fc9e87f162558ad99e186b393b51425c0b7334c49a2584a19210b74f42ad454cda50631312ac8504b8b12da5f44188914e2eca90fe4a82acc319a0bd25cd70792949da6a15f32e544b6aea4849a895276468174bb16e152c8a4e0970a286f0ce4d451471344a889ea4266828e6892e2e44187d494504988fe1a25d8632dc2a4d7112254588a732c4fc19a92890a522244c8d11620ee5597523a0ab2e4448d12f41ac558e64b93e11229a678909962429e85b91a19e689a514629c9d0a70ab4ccb58a306b33c16e4fcab22c9d8559311722a45151d2ec1454855b11662c9d96b20c5ac52a4e12e4a89a91a5689a8334448994d45c8b135c4e9590be4f51b)))
(br 160
(br 90
(k 8 23 0xb717a938d108f25cab8d73343d9752b6194a791b05d8b72ba4ec5c99a0cd49c9d98635cda8a6aea1ecc08654fc5589d2b22242b40ce9a83995d266c28669a229c971515dcda9910cd2f46289d09099a1764d8b70cd4cc4cc7d0ad2a4c695d041ae6938568f608727cc51512f425d4d13a9f86b9210a72f4895145341325d99a2ac49c448ab30c6589089099a5785794e29ae28535271d424e3a9c512a3e85bcbea425ac4fd5b35cac8a697213b2dc688ab27413ea9b1a05ea4e66a6a9283353b13a55c5e8c526a2ac8d94f2b29e84d8ad24e15e958469522f4eb)
(k 8 31 0x494538d719e2bcb4a8a50ccb92b30a5844695d1355b49e86baf22f2a79772b24ec9387d26207f25c26a4f9452ea5843c9d61d69e8484eb6944854d0eb29aae95325629e68822c972dc4843a9522ba988658da0bb484cf0559d64c4578bb0971d64c8c30da33c938b66682dd4d2ae6287580b735c4d8c31d62ecca97a50c5785b8b4aea1ec618cb17222d3514e5595d0af16c534a91a5314695453769992747427a4945388911a214578b11524f88a0b92a44f8bb1862bc214c509999a6887b0da1f43448913329c67899162438758cd12a27c4f4b718a46c938cf27426c2f4b726216ec292723623c448a310a2ec5889f1792344189f84596e27c5c9312da8e8a294e2742f4c50eb26a9e8a2a9a2a42249519e2bcad))
(k 8 28 0x57449ccd09f125334beaa22ba5793d11a50c27d2b0f6454b68a70970ee55c12a494488752da24a528a308d334b915b26cd709f22a26d890fe21c4485a8870ee4789e94e2ae29c9e87712e51cbb0710f623c3287715229c1e85d2bc2d4a28438b911e5a4b394724e4cc4acb5334cb05c8710ea2145493d1164f8af33d350cd08f1364accf0ea35c35c991564f45388511a32d1d0cb16a2a49d15d2562a45d9152b40f65dc4949f2942ec9918732c1757d0ea4fc2e4cd1562144e93d0b91564fc9e95a27e2bc8d48423a958bb1965889a9450b6a6aa789a96a2644f53309aaba4cd1d1572661ec4b97614f2bcad16d1721f4e19451766b4ac8a513d474bc89d08a5389a84a97d5744d56b4849d89aa8e17229d2708e89709f1dc9b27650c2ac9587d2864ec9e91d1063387f07d49c5c947334bd))))))))
(br 147
(br 110
(br 94
(k 7 21 0x5444192d2fe59c5794b041aba5b98714609baa21e9190acade5b85f07d1ac4b4a683bad64dc7f4ac30c8f15125a5549b8b529c46c9594b4742e426e6186f2ae5291d2da29c4ed794d46a4be9432324a85b95108361c475352c65e49d96d14b23c539434cc26ca1a8e19530cc39792ba4cc2f899af628c3993711e29c4ac4195d14e9a8aa87527e5899e2ba9885288d12e4d4b385f1461dc56953136254eb)
(k 8 33 0x2c412d4ac4accd30c5889b2bc2f86714a1bc1dc970cb6045196710e5e49992915a23c32d3714e052986b797911e32c4ac7f0991861dd3707f2c430cb912b28c2de9595311e5e45304dc519592ce3342b8995444797b19616cc331a2e4bc92d13a0fe9f897162cb8ad0c305711c30c5b12e52c3b9792bc26c6f09598652c5185f2f207f4ac2685327e2c43897908e2e44a85f16c3d93711e5a8a587329c26e618af4a49f1812862149689a955316274bd96b15e50c9f1352dcc69334c4574b789713a2b4c68850953148e98328e8c85445a8a716e2749695527e5ac4a9792524f9d619a0b120ca506f2b44ad3f14615e25a589671965e4949932664c48c8a30e64d8588d617c4388f14e4dccf))
(br 107
(br 102
(k 7 22 0x494b927c3442569b8774943e83791a4c49988f25c5047b0a926c20c4796325219c3c91b0aa2543d89b10a1529a9320b927ca799e26e5282cceb2dc2e49895125a2669ba462463449b8b70c72644dd35236574a795a12e514af0a3a822ccb094f11a2565c827c9707f15228cb34dc9485ea860761eca19322523684944193e7587586d2dc3ad3304d26a494a503891e4955d13748cb512b11b2d515)
(br 138
(k 8 24 0xaa9290959a62525aa9a286b98a6ad22562ba928ba27e3a84a4b509493e699894842e48509b286be85c8651125cc948972cc3b85346d19e24c3a8a50fa4a869ada4d416f2d52b16650c9496d14e46c9aa5a16a1fd2314d0b923633c498b70b527d2b2be5f44b5352465b54f0ae96d0de4d49f12a568598a94744ac4ac4accb2d4379350b925411b4acb530c2e4b395729e5b53314e48c9491a11a27e30c3b9a69882624a9250861548d8a32ce5889f11e57ca78530c21d44b46f1262e4428af26634cc7)
(br 145
(k 5 18 0x15550d3f1523448d9952ce6345a9452525849889528e54434519)
(br 142
(k 8 28 0xca23c568931461a25887109716e3a89f8fe1d63c895a5a16e9a8730f614a8d84b91933c5e5210d32bc658958529a65c85bcd30f6344448549621a65c8730a51fc27c790b92bc34d1b11b4b46d0d11724cc770368ad5bc6187b1191fc399792422243b94f0f22bd830b919e4284fd3b2562e4538bc9324ccc191b31c4ec958b927e4dc5bd2129e29e9287723615d2b2c291926e485792824b4ca8fa09daa611ea09451694ccd58534af31c1e4cf25a8c8d792b12b26a54cc198d13513ebcad2256678a54dc4dd3f17226e8d97a12b2b4b68cb332614338b918620c5395d15e46ca7925232294b3)
(br 153
(k 5 16 0x26e16a16a688c323c30c9b90a14f2568c97a14abd87597214a3b8a692a9282f5252a6a289b98e23456941)
(br 152
(k 5 21 0x35a958c324a34ca094d2c24a45c97126aa386990660c4f86b33646c65919)
(br 86
(k 6 15 0x25a2f4689931a659c5b85e8be1368c89b9434ec7589ba360751224a89b8b529e574a0ab2604c195114a1f52b0550d34d44a89710a2d4528eb242538b9)
(br 148
(k 4 10 0x27e32c32d372762fe8c87b23629475921)
(br 70
(k 6 36 0x12d17a0a314e54ca8a5a5c42a8c313225c478bd0ca2c4548a697232c428d893b2953728e664ae87b15350c4b43e92a6942e46895d2821f5851554644dd6913f46c639811355b475891)
(br 66
(k 6 18 0x141494aa84d81ed3f514598c2ab21f4218551721ccbd23612eb683e9a6224678eb0d313e46c9b89728a4643e8618b51121dc8c92b28a2e45491e2c4a5)
(br 90
(k 8 23 0x1ab5348d8bd0a6af259c5895328229aa884acb58d11b4daab29b9811512e418b4ad371f4655191810fabe8a9a860894b42f94f0fa2bcc587b14a3ac50d5100b2cc50d7b2e259d4507b1554645c8eb14a5385bd2b2fa4fd9712b29ac18ac94d3022cc25d451d650c3e93f14a2e54724212d0fa9597d16650ca2aba27e14a479511534b4515690d10d291e5e95f316186368478f614e4f8aea4212e2b2535531cc484cb15d4d44fc529814ad6f0a517a1b46893524254c635ab12b60ca8a6e2f228a5744a8692f23296628e5e4ae97213e13628a3298b2765e8a29524d4ac8b31724dd7d09f3ad25)
(k 8 24 0xde30ca797f26e654bca321d4ae83284189b92e5e8911960af25c4c8b712212e5495114653c758cb1a64781e44c87d1064b8e60bd514b397916e4ac688cb2fa3ac7700faa98e633c9d93f14a5e95f08f34c2b93e2ba5442f53748425c534a52cc4aca18d326e5c84c8a72762e4c749401f25c4ca4a55c9f91b172225410d30ee5ccb094f122194ae8892fa4b4bc9410b4a9a6a4ca8551a218438869132244a78890f646c5794125a95a6a15e2c4598c32422a4658d118e4d48d8b90da60c4953713253c95))))))))))))
(br 103
(br 105
(k 6 13 0xa51254ac30ca0a422362ed3714d224504b912526a5384f88f122514359192ce5cc9898e24a1745289ba8a1cc9188912548450ca72ce4e8514ad0ad5548a8c324a968db)
(br 75
(k 8 31 0x4745c8732c221c488790a530c4a82999a2dd3720c1f4a391d4643ad7b0832245d8688a0a564d84f8255370d6514b684da6a5e8d10e614c2f51d2529684fd3725626c5c88c93a2bc969960d397a9594512b4743886d17217a2d89b8d65043d8bb16e17a5488e9120f6b38730bca3a6584fd370473349aa5a36265d7b0bd26c9884b5372e21e4a297d4648f0358a518c5ac9b1d632ca712b0bd1864794313e1a43987110e2245c8958d61125d8d114e63823a28a66a969b8a1a3205120d6714b24cbd84d53719a958275371cc4dc528af1525b4398a61064d4998f60fa5d89b06f2542ecb914e5689093f2661766889526211d2953725a918968cd1762dc948791322b45c8852e261ca293324259c5284a9332ba514388b914a484b3a8648c2b4a726a18e9896315e8a8db)
(k 8 25 0xcd2f42a24d889162918919721bcb68a90a894a335251232544ac66a9e0c34ac9294f4b4568b307331c6d88e9a2574988252ae95a17a2b4a5a3a2943a85b0ca1c4b692504ac9d474274af16e2cc9684e89585398e5787914b4b4599612f427547068ace4ac5295a296082639611222b4a2aa24a4830d12aa52d714642de2f452c792a28c8a299a5545d96323636c9693f4dc0fc928449869a820c52a3a6585b45687d2c64b54327e5cc638a92e24d4ae8c30de3349894f24a4ad15)))
(br 99
(br 105
(k 6 18 0x13115e286a08999722c4ad24a36c2749f0b924c172569152e64dc4f8912342e4750ad2146583790e11e6884985486d494464a987729c8e8b905c9264643d8875c427ca305f4dc29c47932276688ad1b6628c3)
(br 138
(k 7 25 0x2f2a189712a0a93342cc4f85991e2ecc30971252c4658b71322a4b795f08a1549107712b23caf0992242549895f23a6444896d53c538bc92b31429e9fa4696805f2640fe6188d2c49533a1a42553b2462dd2d1723346d1252463a88504394d1432cc9a92b4b4578b92b411a618cd1062bc5c9671bc1474acaa91a8d933)
(br 140
(k 7 24 0x12514515e1548e84f83795e2dc5188f26e1cc2f96f20cbd0552b43485686f21c25aa691a0c32f46510a1864ac5392e32c474b309d48c988568892464c4618972e22a4c288512a4b4911251522f44891b11a1b454d2d0ca5c44c5331412cc91896a9e344c5)
(k 8 29 0xad12a5b4668264951ec1d424a548691462b4b089511a2d29a8bd05b91e6199a1bc5e51d0668478ea194429321743486b0ee53430c950bd23411e668710ea1ac468db12a548b106b1964acb906f2441fc870791cc21c47899972244ad4dc13730cbd5541cc4894e4b83453f1326282a65aca584a986504ac9951765b4a293f51c6592514e4dd2d13e5749a9294c44ac2a4474af11e494299454b4208550d21d44284198a15a25c871962448919134e224545451795eca38bb1965544a9661721e432c9917a11a378451a20ba428550cd1a4ca95511253c2348714e31429caf12a2449d05ac832a2a18b10b12345388eaaa2e450c9f89511a5545c95a23a3b9731664cc3795f06593b47425d452662665d8db4dc3353111b53c2f2254a79414fc21cd14b4554539452f523))))
(br 91
(br 109
(k 1 0 0x0)
(br 104
(k 8 28 0xfe4b861887286614ae97b14e1dc4d9534b40e64b93e25a2a89b88612b4dc6d14b17c1964bb3206f114a509b2d2b1857ca534c0971863f8a914a2642197b146328d327654c4d8bb0d69f85a8668be999310cd2cc514b994f51c21c26c929352d4628430aa09b4953f0c54c45987f0b534c234c309f92e224398430aa2564687f29e27e5a8c529425c2b52d1a625a5a852966bc8a292517a2345287f13e14aa78b30974c4cd0a514f58c3cac2478629451965ec5a89b2c259c1945d89b28e50ccd25a4fd231370d35144fd3509f8cb29653d374b4555192ba4c529)
(br 94
(k 7 21 0x5343996a2ec25d4512b5549f91e15e5144490626a568b698a19a3b8a702b29288312e4d59d28a28aa18a72d49b04f96a528b913f3ac5e49b96625a9883e93712b06f2bc4e84489b25d250448fa538529472d44684498a08953c4952b2da4dd2d12d4c4294b346423abc8eb1764cd23)
(br 98
(k 6 20 0xa712b2d45794324a27ecc91908d4c4448a51664f8948b3614a284f93523c4ac9b9350ee4cc2cae20de4e89b8b348c5c865)
(br 140
(k 4 9 0x13a54c494a99665292d16a2b4948bb)
(k 8 25 0xe624218426cb522a498ccaa60fa9f85a8918b52aa49a861d64c8c311553c1129b9152ec4aca519929e22a4d4c594128a555611d629ebf88916a26e56866899122474a18a52ec5785a94326c33424c8f0e62e52b08f26ed9ade19a2e46589b32a57461d2d4a4106668c307653c3b91524248c53ceb1122ec5a8731fc2c22ecd30a53ac6592d29e2d4a70c302d52532ca29150fe529350a6a2a474ae87d28216a299250fe24461a5614d2d4b686f23aa78529760aa6687714513a4543ba5a1914acad12511e14a6589f29e334b90b52822ed2305a8ca14a2564799a11ea785a92660c30c89125186504a59a61dc504b912527425cad1254746b44691d4cc4fd231332ed370d316a539521352a42a49689a94a8a89b2469885cc5c95f12e7593b11232cae93125620ca087525a1945e427c3792e4c4948488572821ac4389b0e21bcc312553c498a922a1d4308833344c52306f2b4b3))))))
(br 109
(k 1 0 0x0)
(br 87
(br 105
(k 6 22 0xa996a2b45293f0ca08318613a52a561943b9330be6296d28a2569084ad250a25f4969191365044889f26a21c4686116a1dc4c996286948264a523c5c8a7)
(k 8 30 0xbd02cc968caa187d18a0fe65859b2e29c2f4479362b4b50e61212a632c4b44787d494568a717a5a8a51624a86191a12e3b8a589b22a32cbc9332de4a43ba9e2969a896896ab26043e87915a2645e8a50cd0890ba264224b30cd454c087d2d4348910952c48e8ad12629451c7718a16f06d32c588931466049514a46832c598b125456b324798b4ac196484a0a8616a5992b27c12528e5e8550fa1a46289310e17a528d4a4200e5896a2b46688d23a4e84683e89f334618bd2a409f2aa5c4b487f14f564b32ce2968a85f0fa26a52841b4626cb527e4751b0b32565f4b882cca29512d662c4d86199607d6bcafa5653c2f5334945688d0574bd30d1d14f14730ca194d2be9689f54c18696a3614ab7929464334b0847a2a494be89f28a46c949354c409aa9a498a728a21c1355044d9269283d0e2599550da2b43e88d2e411e1cd192362e4bb))
(k 8 28 0x2d49b8931322c40f25286d0bb286449372622864b8619662d44d97a2328d8a1a5224a0bb294b32da46c488b126220c6189b0ee1f48e8bd2e41765e95212d4d48d2460a794a619d626a658928b50bd2949d11d2b411b27c6588d1365a92315f12226cd799f2de53c5d8cb11a8c98a0a64c44985d25a5844c8b90ee2344c49298a2b4d301a414f494b52945196630c4c8551362c49888354c4b89a9524746287d2362b4469231a68a89291d17a16a598599d620c468b798614a30c9b9a613a1669b88d1bc2245d8bd12a26e618831d62348f1371d6454ae88d23a9a850cb52be23c4c89d1862f4758b35844d4ad48427c3589b0da214468b126a4b49884da8657c6588929e1e414a2c49489d11a4d4cb13e314a1862a4646cb51461964b87f05196a59850cc50732d44a91911225cbb0b32f41a65294110a574a187912a2363692d0a52f42f4971192cc6594f30cd1))))))))
(br 107
(br 141
(br 110
(k 6 17 0xa89364b44391911e1625596523a16a9a8a30528950de29d6f2f2214419630b664c9889aa32618544429165c8a08953342f56d)
(br 155
(k 8 25 0xb694514a5e9a54d4bb931246594c99810ab11a254909a52da1c44f88f15b53c568b69a26cc958145310d64ac9e9792a251c638b32de2953533434a5296d2ee4ac9f95926264cc094529eaa89889f91a11aad8731121862f4a9044952a28b6a9e2b65989a8e20e6334b697113e4c55913348d1d13534a6043e96d15a4746304f4c32d48e8d11fc2e25bcbd46417a46495a7a3c8428b50fa31c4fc4fcb10f22443e8a52b44487317269817ab7a6a4f4a79771354ac5689aa3234c4c4c70b517c2259316269466854966968cf)
(k 8 28 0x262698c30a5344968a09721cc8a8b48d16242946195259c5a45553f2821674f49da6a5a84fd4122a644c4871098a82454b398956c9689aa56294cd15713f14a1573ad354f4b4aa21354b56d09aa5626a9692a16a3451911d33c4745bca0a5a27ead8b7a76262418b6b0659c3c95113f5142d4b593311a5049f96d1192cc398cf2b664c668aaa5a2e53d2f4544698969a291864c2f56f464234d330233419a558a5326ad8669512326045c88f14a4d52b1d615234d1516f2fec389aa7e28a6789fa46a38b6817a449a55ec3e88d1d6244678c7133334569732fe4f45388cada9689592d4744657111d59c17a5498519e56c949412e23354512b54491891a7e0a099a474c09a10fe33d7b14e6145c9552522b69e96514a48d310959524cc9f96d13f1fcb89234554f)))
(br 153
(br 110
(k 8 30 0x5e8b616e2acb584b9364d4a39712ae5bc9da9a62cbf89a85e8bba5abd95104557c6ed3f3164ed4f14d56c53c4b4a894f27655c8b12b29ecb85bb165fcad8e25e4b196d03ca5a12b534b69292a229a3892d1294d42e45b2ae45896af258c2c422cc330266c0e88d0ad3344292a12aa0a860cd16e1c44286692a2be9a94716216c255414ac2ac732fe58cbc98b2da3b85c48b302564988b11865d4c585baa265cbf8958e653cb597b2da4ecad94111e29cbc96327e20d5306695d57c2d8c33162565e97928258d3d0b707312e4a4adaa25b4a1a6e0a515d2e44288d1294d42acc315a25c39a560ad22c3c8610e64dc4293d27625c4196a2c4a3)
(br 159
(br 94
(k 7 18 0x4accb94d2862b4a91255444693d0279565b84a936156a793b2f628a18620c4ad4308f1064d92e31c57c5a8289522b44494727a26c5b95696825cab26e9182d44b8890fa5648e8b085327aa2a5a24a548c71725445295e23a51535)
(br 102
(k 8 24 0x10a17c9a8570aa1e423c8d28e5584796e1f44b46309716e4d44691d2624193b04692e53c4c8a52464d89293128a0be9b82fab653c9584d85f1c41947d0c625c4789a92a2b4a312b05488d2d48b32c2dc25ca90c64549a9232e425ccf0ab16e4d42549b3ac4ac22ceb26a454548da15a1165b88d17223c5445b9d633c528ee0a89351c4488af81fa6e4689ba460be8a95653c568632762e4c70990951530e4ad9250a615c519562e45685593623c4b8558861f44845c92928a54c9a96a2424186d19e294af)
(k 8 32 0xd10da698972a25dc6787929e2c5252622e411d2e4d31862ac98a56584948c888d11253c5d5892a29b80d6b49524a43c9312a257d4514328a34535191484224af0b74542e47712a528c70910cf4c52d1370969434dcc72425444d8a9044a8a5b85890a2bc529351372e422c950c725a8a8cf2b424aa288511a344bc99729e674a886d12a2e4909292c231c9691548c34431d372a226cba88317229edc93519645492a7a054a4a698b92b2514a78890fa61c4f53712e254948bba464845688d02281fac65485f07d4845bd3d08f4ac91865a9e4ec368558278d34dcbc93d5641a61143c88b0fa54c9aade4ecc9858952174469a205a2342b47d097174514450c62ea3692926a26a908751842b22faba968ac84a9165dc3e96324a4f49d834d632ee4ed5f28a48d1508b2425796a15f0b69892316a4dd41)))
(br 167
(k 7 22 0x8f2948d09494a26d254644a95b29a119474928b919a254a68cb2b609e9b84291e11d24a545374ac4955d1252bcab18511931c6d05e88d2322c553256594574ad12a1349489888934491a5a0bd4946884dd5b4b456854d7b15365cd295f534b88b4ace1a2669232d44b44aca91364f431d4314a5c4b3a2a256196479892b616545529232344a88a54d44645b87925a5149e9152ca2b4589d60af4accf)
(br 163
(k 7 19 0x28226cae85ea324ec449210afb0a69831d2548ca68b494d26e31c568cd26248d2d12d196584668a296a5053512d26a8a8969413764845289316e2d4b08b926e16cb896750c758bb94d1150971a6bb95f4b457ceb26a9584d4bd19a0ab50c0daaca5625c5a55312b33422a638bd4c454d452524852d0bd294156529a65784642f52d2c24a4a088515a2e46692e2bc345230cd3accf)
(br 104
(k 7 27 0x4ac2562f4b8abe58c11e529a64c431d6d14d2a53719e5a49188ea324eca19291a30cd30e2d4c59314ac334c72769682bea6a569282f8ee1522d44298119a2dd530ab614bd8328cf5742ad4504b93d13119e5a5192c61b333d6f4dcbd8710cd2a455d4318b08f19e2ac832b65ed7f0cf48c4f4d32ba4ec4dace19e4ad35)
(k 8 25 0x1561312b64782fad617a37abe13d23ca18cb2c2684c9923484b78529412d2332a695124264cad85dc6699914aaf9529584748ca566785496d112484a292a17a12e679432a62a6bf8494af97a3685e9122421bc959432d44ad6f1654c4a2a5a26e165156638c30e6224388bd08b2dc4d89086155f4aca947423a37a6a26ea184ad352d450c95037a6e1569892b2b650cb19873345044f0d319a2d4af0bb96a2ba4ac9d97729a5445b8a98ea5e82bd2b2a428c57aca27abf8bba422ba2bc2a52b15f2aca893d0af50c535211a6638ada6a4a475a5a12a4acbf95d1524c4438b114a30c5c9712ce4851524615a29421c63a6a2d431d7727a4a45d5311d648c61a3226e2564644dd2d1d64b92333d57))))))
(br 145
(k 8 28 0x2424b86894115a554c494f14e286143334399412aab298331229ca90a74744298e12e9b82d53f18e2f4a39312d6504a7a8a19e28e9f9362bec982acaf96725c58463a7ebd8968c729e1064d87323a9e89b93129e625630652dc8c83344fcb52be5e4aaa4226e9e9192565aca7aa227e16a23a9f9752aa5e4538954dc2d4b90a931c98895a9e464a312b12b2b25594549415231c5c8b52b44b91926215a9e9250de5c45282828e95a2e4928a54ac4696710a6980fea29473460ca4a451d65494469550b55e42cca1a7a15650d4f4fc39866866956638b58de12b2d4afaae2864acb892132a5e4b595b1261fc469a618e58ca74540a52dc5445b8850fe6689ea525e4c19431622b53f25a2548a89312d51c53866a42464eb)
(br 162
(k 1 0 0x0)
(br 144
(k 7 25 0x2b634c27e968cb2ba69cb395347456cc492515725a694b7abe2ee5e83f99a9b89b90a25a2f49514d1a62f45ba8e2f615e604a68a5332af9672b650c6995712525a14a6686d16625cd28734dc5c9292d424a96b2a25a23a69b16143186574928c75dca3a2a5442c2968d32a61a69b92918e9d89f8ad19a758dd4acb6963)
(br 150
(br 159
(k 8 30 0xb713d57ca097914165c16d4f2ba1162648e95f2aaa19ba17a474830974c4468b31a212e27a6698e2a42b5152fe16a2f52515f56c4c453cc735614c2a56f0a922c758ada3a21c9e9250a31165b856d6f50cab14358c2be6388326226c5aa760b5344d30b78b49bf0da34c2f0b516e2f4bc8d316c5545316f32ca684a98e1520a9564b519a14c6398917a2b5614ac2ba5ec55a562a4a68c72f234caa91d2b219a988e21794ac6a55b29e9e96310e4797d14354c2dd2902d4d117a13e5dc973826ccc98b319e61c618625592a427aaf9b13266cc6196e49416a54a9e2446ea561a21a2bb9c12fe64cd99732b64c4c392529e669532c650d370559164eca38a30cd1fd35)
(k 8 28 0x55c3521f48d19a62c5992a64cb998f24a066a8e1bd4f0be0d64f91d19663c518b511e558aba321264b855c4c99a2c45b8d117a1f42cca3a4a4748c8b557c6795b0c715b53c12e579575dc2558b0974942253b157474d2850ccd2b25ecaf8b709299a638c30fa8a8cf5bc152264688691224a8558970be6687d0ab92a5a95319e2dead919584758a985498e12a4b8cf15e15e31ca9ade4647595a2a622427d7716f2b4d31ba95929056c972f425ca397927a544adab215434834cb51f42f4a6b4a15215a25cb55945e4ad94d16a9a89a92a18e2f4a396626a4884b83f88d55ccd0cd33c6e8aca4a1191a62549a8cd2a20acb12b788d232154669350c4aaa54d1d5a425cabab616a2f54f1ba9593119e50c734dc25d63))
(k 8 33 0x1722ba2e4d307d234d28a389f9153ac6996a1725985c95a2aa1d6a192a1d61d669b3a2aa51d2909f96f554949432b2b9827e15269aee58459a2a28eac9692a2c684593f2b25a425d4d55c28e699561d64943ac6999d15a2de5b8a39565a85dcac9612d55713253ca8abe1150aa9165c95b4fc5999515d6044559b2521a65589fae6694c593b2a255d3d1ba50411522c9296912a2ccaa8992ca22a658b71865052b1062ac9e94312e28e6996d15a9a851d2b54c27e08f2d4b90b61cc4b8772ca2dc55a56454a380e29f9d650c2d86f10625ca992922c5052512a2bc5499a15e1991d6529a70e262cd30eb1dc9293516654ca7a3a4c4b18d117a31c8c937)))))))
(br 103
(br 110
(k 8 39 0x25a27e4c4cb852aba27e9e95126e62c2869fae65e896a5204b9162f42d83b27e14d3302ba4b49e9169996e05ba66458ca25ca0885133254949892aa4d44cd510ba3b8a8ade5ac12ab7b2e2662385f0b753c4cc6689512e214b785f19c25ca31932a25346687117253d470a6a666189f8184b74cd374ac2b44acbd4642c43f8af11e3d8419354ec0cd57c7715152c3393514623c4385b2e661caba3617720c5bc9b32e136a393756c5e4ab98710e5049b88f0de1f4254cd0a330c428a517256c6b04752d2365e88529c15e9584596265967)
(br 145
(k 8 29 0x4849da3a54462ccd2c65ac5d91b4dc4cccb1524c44849b2f612e3ac45a8653450d2d0a745451ca88eb4942c451d411a226cab93113e22c8ea5603b92b1325645d8852de8e8871221f4b3a6e4b44495b28627c4d91534c6d8958758b70b94849991b474ce98d0eb5f42e4850971d64cca3a7a1e44f48ea2a28c26cbb25a1364a8c709b2b412a7596b24a4cc5d8a313325c8d8c72f45048e92530e4cc4399a095504b5987266344428711525f492895a2a514aaa760a39368a8529d62245b8c728a69865a6e0a9474c293d2aa2144a96125a4543c93b15a334bd87f1a6b1831d3b1724a44e93738e12ca89669f88e89bace8c84fd2509b334c388728e4dc538b327a31c6d8d115a4754f)
(br 141
(k 6 22 0x12d4646688ca9e4fcbd09a97a4d84c52d2b4548a39a613312b2b4a093d2f26996d26a30c4aca51122564d89b9b64b4458d119a2f4a7a3a14a4ac3089b2cc4fd15)
(br 153
(br 105
(k 6 18 0x15a2a42869f86cd65042ae29b89bb920eace8b2a326552b13b61426d25045a5652a3a152b3863a8e0b94ad1513f2569a85694e26e464a197b29a574b395726a26d5b)
(br 138
(k 5 15 0x9593127e484428a512927e694cd96910a484b38a517257ca294b50c4ad4f)
(k 8 29 0x13f14f2f44499b1762c49b9a511e5ec4fd511375a49e8ad014e4b92a21c498911321f49e92918e224568d11765bc9b94b29ea1a5a0638d226e9592e4d42295b1a22c45394f2dc24a2e4b39372b60ee618a50ea2c4ab92e4d4a79522c61a2a18ad2ba5ec3d935025a6e4c52b2b659ca58af27617c5394f57c0775c49f8c70a629c4dd2125c3447113757cc297b2ba05b96527a53429a6ebb8c331617c388b92f62bd2b26a53d1d05b89f95b2f666c5da861cc9488f4b425dc30b61bcd798b02753f25d2b14e27a16c3ca9e27eb3936131514ca951242594bd9852ba2ea9689528e4d4ab8a712d12aa193d5040d14ac538688e61169e8871525444f57125a2f424a8e9862ed3712a6144d93b0b2a6e57c4893b2b616c4a8eb1362b457a8a5ecae93508718e2f430c9512622c4888e93a11d1e49b0bd294ba8b11524954f46414a92823a5b8529522549692e29c588bb4dc3c87129e4d4cb)))
(k 7 21 0x61852a2a698cd26a5440966687d13655c5785789b1964e8d11864949a8d30c712e5046893512a334ad0af91d2aa544971a217c9d9354dd2d09b62c14a8aa5207d01a5152b61749894a2b492a7e6994117a4d4668952e44951914b1221f4619610c22969b88b53c1dc15cbd17232c378b384caae4a84a8af51c2945e9862e60f253cd885f12ab392d0de34c9a89322a4584192e17a2544294113a474ad8972a4eb)))))
(br 99
(br 155
(br 141
(k 7 21 0xad0b195627ccd1762c43692b11229c4749f9a655427c0d68e8ee4d4699471262c43f90e15a47827d2327e4ac9a94f1625c82ac93151244568791725983594726629c378932d253c549231121b4aa89d2544f46697a13123a558b330c256448b34b430d19)
(br 154
(k 2 2 0x5e51d)
(br 152
(k 6 25 0x478cb065cb8b166054f0f25b44189704698a478951a62c5531b65145e85f14f2e4474668ab24ab388c9860cd50c349ad2822c45ac6599d474c98bd28a2e42a4d332e18a5d8c329e36d3f4cc3f89f)
(k 8 28 0x2b56f2c22f54527a54419a9195f286a0843aea12e21c6691a22496a421a223a57cb09793343452d296544b496b286b284cab229c2ad4f29a25a9285452d32e6196d0cd24a488919a62424a85998a1868c817c929a62b208d47447565334156429254f41d46694110a282688931b6a28668ad5343349525c34cc5041a7e9183345689912628d6b3762a46585ac5f48c5d84a92e0be5c8db09e438b78e662c48c09f91d21c90a46e397f20c4795f2da25c6f0669561b69f92b53c25c09e628690ea22c3c97511a18ab78a72562643992110a57c56956448a29234642ec2562f82e91e0ea39aee6ccc594f2d22245591918a1bcbd04495650c688830da5944784492a2dc4748d1a661830c892de51430cd589524a36c65a7e4acaf8ba989286256af9510c32a42e8958e62bea98479961a2628a9ada24237855a9e66812a9f99a17c910da96a660cd27a2552329e54ca59191862253b))))
(br 163
(k 8 35 0x24a0ea988988951322b4598cb24a34caf24624a32d4b4ac2453515d08d186314bd95d04c95e658ad16663c9a891a7e25d2d1a68a96310e51448c18632c9294d1a22be9185596623c57c97131246a583c88d2beeb8b28ccab29f85788d2be4d4628ad19623dbd1152862b29195f26ab78bf88f15e2cc928c32be9da561bcb1a5a514504a2a426696d14f2e4484a704e9514ac0ab29a52caf95e5b5312de06295e2f4c8a5650c4a96f04d334618468891e4948d12da14c5da9e106bb8264cd18652cb691e2fe6653f066956b186593f5652d13134c4b53b12d29c32c69a8a18a5c86289699a21cbf97727e2c42ad431862f429aa78530f260469a5619a4888f17292854c32d454c45d8b918b4ad41069a5621ca096126a5b4a29632ce2c65595f1724b853c958cb2ca21c4e89115ab4832d2d4c4ae92546422ab3a46998b2895a7a52caa95117a22ab49772da156b39352c65149d8a714f1662b51917248d1b)
(br 145
(k 7 23 0x11614f3349928234444859a4a214335210cb254588ad0cd05f05f3347f20c5e8b797223a29ea284589124a28660ccb8951666cd152e61bc8315c2b4c88d1a5a2e4a08d317a5155912124ab185bcac90632c949452c2554439511a653c65c7f4ec0ae2c51512a2f4558ee12e2e4bb23629e4f533)
(k 8 31 0x23a658988d308308ea2a27a6695e15eb7841952116bb96308b5146985594517a928d150cac84398326a50c9e8db1a2a78558a7a623781bd4f23c53d3b17696823aa18d30d2658bb11e28c588ad17a4b96704389d176575315053304ba866186597252c59859ae655429aa595d15a2745e88aa425449989998a244ab93d0650b322a2744496e1b42a8b114f61453c950cd09120cad15f2f44c46248d584264488ea5545846691d2aa60caf05b92228c56845aee2545e8d13142bc17d83286199334264af65cb08b29a20be23a57a66554334c30aaac25e807257a9e629562ba3353b023c5311a6688305330cdf8558c32fe8e95f1754ec2bc6d14f2443353d5bd2d066a5a5fcbc9892ce5acb99410da4f4cf9292a257caa9211065dc8a93b4945c823a9695e0bebc85897215e2d85c8e25341d52112d4ec4752504495a1d43f89f1328a8c334d2b))))
(br 138
(k 1 0 0x0)
(br 144
(k 7 24 0x514af8ca4ec5299a2fe1961fd3f17634c538732de8e8668d12d44fcb906593f1a22963ba3a2a4949512c29988e9860a58cab28770de694368bd2a25852d11d1654f46c54b3025544741a28e9511f4730d330c4cccd1561465aa5627a4b56d0958a51061dccd28a684378b92821fc4f8b3276929351ba5ba6e2548d8af)
(br 141
(k 6 17 0x998604a58a3a5a5bcc311e57c9d97329e4fc3392a2e41864cc770eb51c8e8a72c646451c539872e623d352f4ab887)
(br 153
(br 74
(k 3 6 0x26c1369692e19c5395f)
(br 83
(k 6 25 0x5d86d1964951d09294a32c5885f22c2d5670de14a6987d12230c428971722a53730a232374518a91364944188d2462d4ab96730a214a188ea6a3ac6d89728a30cbd0b751c5795d)
(br 94
(k 8 30 0x29aaf8a6ad2584c29590a52bc29625cb74b42dd3d0c52aca88b105798a468518e20ea2f9474ac4280cc494116a78890e68e9560ea6e8450611ba6289fa8a1562e46e8ae0d115aa683d0a65c4a896127a4685148eb22234379061751ba478ab1a2314a2a5a5ba6e12b2955d14f12b474b69574d44fc9589715e51cae92d26a4f49b0af09a9ba5a4b72a259cae855a4a514a394f30e1ba9687b1621dd430cd0e6a0857c968969066e9630d64eca293513a1ba559252825a839a4627a5145aa322564b4eb0264558851121cc498a315a9b86ea3a1ec5886718626c8f152464319570d11dca19852f65749a8af2ec5d4db)
(br 69
(k 8 37 0x15e09e2962b2a894f1512f69f97726234d2b04f34427e2799619613f6254f28a5bc9eaa646429e234b691913f30ca91bc07752cb499b2a65bcc393702214cdd3964646881f05e1bc218d31d648c41b1615627a21c6f59c32a4f4a286911a5b48cae25ec9a9851a259ca78cb50c1562b252a9e628359710b953cbb8b557402e4a55c43a86d15a6e8891a2958b518a49447535246112bd8ab33e04f3754f2325145d9632763acb386f1962a55f0611125780ee53d5d2e43986126cb709b17c1122a4688a6ae25049196e4c44ad192be5b4c286eaa627eb39430b725c344bb2ba17c699351362bd5700965594a2e49686d1ba1e4988c312b1a2534928b528a2ac3c88525c15632cb757c294c50b49a28c84b8c32ed3714634c4d85f0ce5749a8af23c1dcdb)
(k 8 33 0x1968ea7e62c4389d1511ccb18d329e4c4a289591258432d232321262344796a5b40a6668618cd4ac51a5a13f334ad11d2ec0bb9062243f4fc2796d2c62ec0ca1b44187d4fc8f13f53c5652b18b29657c4787d1dc08652a320a54fcd312328a27e9292b2d42b42be4b94f32e9f95329a1b44683ca4a2d444a5a12e27e528d330cd11b609e23cb186d2465fcb79672be4fc1192b1b605f4fc399062e44889d16a1bc358cb3146ea6e013c9712c33487176658930e652c3582b2514d11121dc2f8ad1569f90618c5c9a518a36cb68dd0da55c9e97b28e53c95a865b9852ba26c9a8af)))))
(br 162
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 105
(k 2 3 0x34461925)
(br 93
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 150
(br 163
(k 6 20 0x13530c4ac9f8eb2f4bc9412ba1d6a789316e2a43d89b13f15e4c4c596324a4f44391911a1cc5389732cad84da860b132c5ba762ccab8d1)
(br 83
(k 4 7 0x26e1374d465a964c4c28af)
(br 67
(k 1 1 0x9f)
(br 157
(k 5 23 0x2de4fc8b262474489ab2dc338419462324d8958d255c468951d65dc3f95b15230c688b3)
(br 117
(k 2 2 0x4f92b)
(br 87
(k 5 21 0xcb83f822c6bcb50ee1793f15a0ee2b9412dccb85b97a0795bc9b12a9584a8ce25c2dc4312658cab88f)
(br 161
(k 6 24 0x1952ee1fd2b2824944896e65c26e4acd98912dcd49252d69f84b93656ca997b30e23aab8b292b4c4b684dd3f58c2dd4f1523443b8b3)
(k 8 31 0x1770b760c4b8594b689f4d48f2a6a58458b132cd1861ad69b95d10616e16ea59190cd4d4af8d2af227e34446a7a04a9ba26a5a91623454852cb74742dc671565e43988f07f25ca99963861ba9b8a92f2555514ac0c55944743748e86d17a4f492a7e57c4a9554dd2b2a24d4be9292a61ecc596b095a7e1ccb59532ad970ac91d1522546895f19a23cbca5649827e4dca095330a5a4ae8cd2dc25c8f0b74d45dcd10cd2be4d4a9044a9e4691909f96e558954acb594d5bc30c9b0cb0a78fe2b4bf85f07f27e3b8ab32e25cb717a23ca9af62ca9884946597926a5549714f4fd5b11d0ab53c5e9660166618bd2b20c325ccd2be9582cccd4fcb72da5ac98a6e16ea995d136ab82f25e89495916a4f87308b61c27d6b1a56b41ad533469b83faae12a4b98f2f6614ae9971265bd63))))))))
(k 6 26 0x27a7582d4254cb3ac12e759a50e228c6588b0d626cc314f2e419d770b393f3aca597b1261ac1ad6f2864f8c51569588e96e29e478a5a3229c9b93124a2a4688b3)))))))))))))))))
(br 138
(k 8 38 0x29c968572b64743993311e4fc5595e0a533cb905d94a5643797113b1e442896a62514418750fa54cb4852a3a494a6a3e10633ca28b9304598cb05595a6382ac9aa3e6289584748d31475863b0e23eab96714e51cbe95f24a264b18b928a564aa8a52765b83f9aa14a2dc0eb50ca74746a9470c14ec3ac9f29658c2e4cf1334fc4bc9912e46c474c748c18a2964b9612944a87d2be2465c8871322dd17013e5698e4ec498b727a164388792465f4b49552e62ad1d0af94e23a8f93b28a564418a30af24c9f8850f62dc6397214e438534b926c13e6a976224256638b73042e4a904694e1ccb789718e5aca391b33c2b4c888d2fa1cc4288f98a45cb48ba13f4ac8f88911a58c9289f10e33c9d8ea23e11a5c91718e4a847c8b8895f44d88d10e694399232aa4b46293219e759a639c5a8a129e464948b1)
(br 144
(k 8 32 0x26a2661569785b88f2744cd3d1062664bca289d27aab899a7e614b98af1360a54dca1ab62666591b0cf2cc4dd2b32a266aea3a15e4c89aa8e47c4745b91b2d60a72e4b6a6a2acca95b26225a2dd332ba23a9584d4eb2ee4dd1f12b13757499a7a07725c4198e5e86791b2e657c6593715147ca28d318e4b5250d314a47c5b89917a14959421d351324942a4524b7294a8997175274b093d1a69b88e95e57c91a2e17214e51c284b912e2629b88f8af45cd32aa2f4658b314a26c2e5233546e8b512a50494919)
(br 147
(br 146
(k 1 0 0x0)
(br 89
(k 1 0 0x0)
(br 167
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 74
(k 6 31 0xa750c2d87725a23c04654b2bd172ce1cca688cad658d29286224bc87f32ca28bd23e0ea32cb3a564ec2949b08fa6a8d8958a728c2f45889133c998a991f4dc758589521352868ba7e22e91955)
(br 103
(k 6 24 0x23a2622a21a4c48892b252cc0a8a5849d94926a4ccbd27e2642569a88f31658ca694326e5444489d1424c49fa8207a14c6194b26e4f4388911b42f48509b26a4b4b593148c3a895aaa2fa8d929)
(br 94
(k 7 21 0x2945a92b0a528a23e8e986184998990c35244ad3f27a2b2256a493f272544c491f16a58829c9b2f64e423afa14729a6095157429d3b11d48c30d1712b46c4b48d9471364cc4b9870f22d4be95129248c8f896a2e75860ac214a0aba32a698629aae8af16248c8b8992aa46c999594c426247c8d9d64dd35)
(k 8 31 0xa08a1953136504a492930c43963474cd97b12b16cbc88f2ba1ec9d8a707f12b47ccd9960c34ad4b13d3ac3052316a0504770ea564b68711425ac528b1149584cb0c550c50c6d2f63ad292560c313532caf0af1fc5e43fa5a196a186d10a286b198709f3051d13d23c5aa2e11f4d4bc93b2ba2c43787d16a5ad3702c4a294110a4e4315295244f430d4328223d850c51b4b386289b60c5ad2b12b12b30d6f27c5a95d1374d4a89474fc2dc1412bd1f1365ac9f8a4a2e48c979391422c4529612ba5bca894732c428b916a5483acae9515cca293326e2524f93f24654ca194b25626caa92d4c40a2244989411361c4969860ee18a538528488592825798732c96a2e1121885b95222e3a8659412da6943886f25a1d49d06293e608474c35144a46d15a12b45cb10c52d51909497930d1b)))))))))))
(br 139
(br 89
(k 3 5 0x8e8ab16e25c4e53f)
(br 150
(k 8 21 0x629d630c6085089a9821354a4989532dc628ea1825e85e95e0759614dc6291f15a19a6ba524c4990668a718a2444e8a1232758c11ae2bd7513d2ae4649f9332365a84dd1904596a948d7262524b104b8c515e2a68f87b2665ec8d8d730c5089919a504988a78cd3ac950459622643343a96e658af8b719652c318992364ccb5a561965484c8bca6a26a9589fa9e16eb68ab94b52452ca712b2e65bcbc96d10629caf1591c435cb11334dc614bc8b12da162ccaca0fa264b49492da1d65897a0b71d64e5652da5e4b494d0b130cab8af1228c829d413144d42bd4b2566589a91f2c655ce094f2d61c49b89123225c8d93f17a5482b4b723253c3ad1f0ad35c4f899122304538af196314a48a94c51d)
(br 140
(k 7 27 0x7908558c5b9871062bc9892b23e56c4f9d62d45683b9621b45489597a14e244a093a156608cb0951d647c3f94f28e2f56f16f4f46b858c958328b7a3a0bc98652ae24f40886d53d2c4248c093a2f4b0a962864ad5d12b3ad3925245810c8fa7228e24c7595e1e44e95b2de30497057857a3e2d5392ba296b6861a8e5843ad352824f42f5312fe5cc2f4618c12ea594c189359cad87925253d57)
(br 115
(k 1 0 0x0)
(br 90
(k 6 23 0x2521a5351294f44d49513d27c32cb113213513e5b4a7a524f4a1aba282668539d62ae8d87589f314af8d32a2524688a911a2f46a925)
(br 110
(br 142
(br 98
(k 4 12 0x8d93114a3349a97127e5bc46cbd1822a41dcb7)
(br 117
(k 5 18 0xaf986624a596d19a2969aa6e1b4ad8a91062acc289f15e15e9591f)
(br 63
(k 6 23 0x16e4c45591b4e435c1ae4791f1569c88907a29c4f89930c389411422b46086d0a7052a364dd4b11b5d4509992629a81c4b733446ca195e23e4b84e4c355c4fc608cd14e2be8d8a115a2a485)
(k 8 22 0x22c16e524b10b150c5e4891711144f531294234bd0911c44c465cb194a548c293f0beb0a505434d4286c291f1d44d452d7553c1dc1acc323e23cb186711f55c2f47314e2a46590a0ab62c95937095aea0e65282c4a530c4484799a296388a127e0ee608a72dc142154569162f460861962194538da0a69754acb7316296bd8a72dab285589f8afa6226a16c5ca824dc6087122cd70b707757c5ed1f2825e42dd6d14e578b48a5182ad86082892911e29cc32821cc8509a9413324585b0e61ae2f4bd8ad2b21cd7506b33422cab8af96ea586ecd74dc22c5395ea182ea32916294488a10aa58c1e93f0da29c578b110a0a54c4bd135334a94cc5245385b0c61b44c85384592b35cc30958ee5785cab61ae1565496318227a9a97a24d1b))))
(k 8 31 0xa185094a52c2da9989f31265cb996f1374fca496129e55d651592ca65ca697f28e58c478ad14e584b694f2ae4fc668cb2b647ca495d2e64dd3501dd9714e5244389312e2c5371426acbf99530a5ec3e88315e56c2952b23e254eb061a723ad1b0ae94a2f4c697d2d24fc236759694d49c8cb4c4296528a10e21b4b79972361869aa7a11b2669490a14d2f48daea14a2744986d15629ca195723e0cc91b4a4eb0c25d4a08b918224444a6a15e4fc9a96729e56c4194323e29c3a9a531a61cba963182244308892de55d4d17a12a26e98a662646589f1524f4c5))
(k 8 23 0x23e8e8b795611e6396d2d223ebb9492c623e4d5410a54f4978a595e57cb0898a725442f431cd32724d4529aa0a52bd2514f0b72ac608cb0cb314b495f24a294b994327a20ca58d32c29f84f4d548c29c4749892b26e9a8559aa1aaa792f06a8a6a725644989d34caf13d4944e53f0ab32c4cc5391e13315e5393f1a6a585389a96e3c85652320c34c3553928429c4792531cb90af14f4749e88917a052a3a55a9611d4c5410f611e9f8568d52846085c8c748d1b)))))))
(br 89
(k 3 5 0x8e8ab1aa57447537)
(br 104
(k 1 0 0x0)
(br 109
(br 143
(br 103
(k 5 18 0xbb2ba5044c8bd2b446887116254b0a5a2bc918b911d0a74d44a8b928a758a2a4a17a2951b)
(k 8 27 0xa496b2d2244a28ab08d504928ab93662a5a2ec509591aa1a69d89912d46c528eb0d306a91a2469a98a1fc928bb1060f211a24662a3a1fc4e956264234bd098a3a584b79350bb2ad2d0515143551b09b1ec26c89133236474a5026ca087714a234bd4d4568b93ac3ac8e9425384b53f32c2e45588d11226c5391d0d50772acbd0758a726256cbc8792662444ca6a5346991b11e2247112d26a34d470951672f5250a697261c448a925a2648e8b624a4e88e9352942b66a942172438a08a12fa1bcb495f12d1ec44996304af02a64da5a5c45297d4c4c08a12de2ec3f818a5d95603998a919350bb15b4dc4d52d14d1cca9844a8228cab4cc48c62aae17a3f89b9421461cc834744dca692d2a24d4a08834940bd4b4ab2bc4b4929372fa9c8314529352a65ccaf9565f44cd411322bcab891942ac831452a669d82ac4e93710622ca087d2762245c95a69813f2acad474264c518220c474a5514b7))
(br 101
(k 4 13 0x15e9f98e4e8a70a21bc4188511a354528cf)
(br 77
(k 4 9 0x57434d4f1aa4cc5c8c510e29c33d23)
(br 146
(k 6 20 0x67848cc70a931448ca72822244b8c293e144348d50b72f4604a515e3ac3ad2f0af14e53cae94b23667a3a57c3ad47)
(k 8 40 0x952bcbd2cea793f13e1d44395918a4dca28c708f10a7589100b923c4393d1269994134c5e8a914e2240ea0625e8734cd894dc4fd652760d34dd1b0bd21416ea293e5cc554710aea562f43a99e1fc33caa933234bd96d26a0ab27e6398a05b91e9b9162664fc67a4628a28a568678b2a6e19e15a63a8a4d52b0c73144dc9f246ad899a86023c95a360f65c96d33c438a32b43f88b14e50c9a95526619e9185198a13a4f83b86287b1125548f0871a4a584399e1cc27e46cad1761a65497d1f408f4fcdc94b4cc679352e41754113350c33ca705399e9198e031cc54cc8d89f26a4ad372ac25a6797aa78678ab1d64ac628508fa978aa8a127e0a74b52f2bd1d05e88f26e31d2d51c33c5e8679d64c81dc758a32dc5093f1064ac3e89713e52c3f92f0a146ca393913223a5794a15e0a734c3887f26a1ec438579562ed1d28e2f45c939276294d5)))))
(br 140
(br 149
(k 7 24 0x514af94729662415e5e9821a4b09ad122b2898a6a604b58b114f1513026194a0514b4628cb12a604488c126a274468b5962b789894d5c451cb38d74a45bd1d08b296ae8a58a589d4b4970c309727c368931622544d8a915a12a629d60b151541)
(k 8 26 0x9683e9ae9b858d392a60a9a6e614a7a724589694e518abace16ca395b27626c18a5753730256c989952e259d4b1714f40c316e604d1aca9b8a72e26c4ca97913656ca78a54744e4a5a862765757b15d4bc2622c51f12d2d4b897b29629caf1312ce2729d97b23aa2923096a3e59ca2896a96604b0971246b78314559d65e44b88d19e2f46185e94b28e33ca994335a5d4ae8a7352514468a505f4cb29617d7111633c468752449d9234e43ac9d92316e1d4948b515a3145eac21843ad2d11d272144ae8ad19718c1449112a52ca28318ab0f225aa58af362e19ad252609310af15747c34a829a8b887115a144459a12620e6628c11ae04194e22c3596f54c2786b8ee14e1c49b14b28cad8b1a8e136ab83bb1e19c1c47f126296578619561862d838838a9e2965cc4531247cb885b33cbd15b10ea0861a523ad1b))
(br 174
(k 5 23 0x12d06927a4ac5694313a21c5492f0f6504468cd09932c5c8b52927588514a2c499953)
(br 142
(br 94
(br 117
(k 5 12 0x5793626630e9b94e27c5188507f30c2bc7d0a712e4184d95626e9591f)
(br 96
(k 7 24 0x2b24c4a58b110a2b49c8971394d5331461bc538a198655cb192f1392569b9671390fa0ea5b8ad1371866ba7e1868d859cd70ea2dc46c8b15a4aca69375245649893910a524a2a3e2b212e5b93531226c539452d246c5786d4c88ea50d332724c52d)
(br 154
(k 5 22 0x14b272b883ca7e0541b4350c21bc55cc311228a629670d746c468751c4bc94912e29c96937)
(k 8 26 0x64caa9590b2a365ad6d0a925d3f34a5e4b194d23e2629b854a9611f5654506ba561dc278a68ce23cb18791462568d96757c26c23e549ae52c22c8d0b628c9b8ac93125c57d4513ea981861aeafa629f92325e15b57d3726626ed298523e5153904da565789eb122964e49b8458224ab4fc4b87f1626b9531371e4b18af50c11eb38514c29864f5390c335d490b3a3662852c6912b5549b8a927e4e4534aaae24f48f98d2ce12b4cd6518a099a8647cc395b27a6544cd6b2625546287f06ab88998aa2343a8610da3889caf2524b715f1361862c44c47f2726147d1525bc8f9892f25a44dd490554b2a623a95a2aa2c43e8a91b42b4aa8f22244dc6b87d0f20d4228af0ca2dc548e216e6282fa8a96816ea29431a54dc2f95727e6f436851186184ba89713729422c8505b8e26ba6618ab386294b4b4bc8b10c352499155292614ba8c52de58c9691b2ce514a7))))
(br 98
(k 4 7 0xa099613e988c115e96933)
(br 84
(k 8 32 0x8f0c2684c08a31062640a2ad24e4a588f4cc4686114b26656d41045594d0895b0226a3f96e16e509ae04d45087d2dd4135c4888f26e96899a6226aa485894a2b65389708f2bc3d89b23626611e9a92b1121ac3d89b09f96296843a3603e96226c3294a1b448a921bc228a104533425cad0ab8ee61cad95e26a4cc4c45529ccf04fc50d4135cb729205092b4d4419755052d3021444d53114a2444d86f2362c4ab1d612d4fc0ca9f8a7262114eb2562d63ad1f0b59164d4a532c0a22341e93515e0830c47d2b21b53114e29e4e5410e2244b905099e1c43f8eb13228c85)
(br 79
(k 7 24 0x978305354b43e979171112234558b1065ae2c28b2a5a1b4228c10c34d4c089592e26a66a7e29e4c49497914226d55096a6a57858991264272618b15144b432d1f27a4dcaa92b5044d4558a513530ceb030c53c8b294c4a7e55c2da9c83d6b4cc8969465244fccd0e62bca28eb2aab5816450c4530c3786d132334568a32143aca7)
(k 8 28 0xb785953114515a608af12228452853d352e44285c92e2ea5882dd3533414f5ec4b96e52c5bd7733c5c46088526a5055f0a59355a45c4a0abe0a52dc488a1694558b49451c57f0b71821c4a2a6e998184398b292e5ed330fe2bc5c4b299914a244cd5ac106244518a116219c678af0ee9986f15629aaf83892e2d2468b88b22ea5c4489312aa9a8cba8226665d372ce61852ca98ad326214c094527e5aca794135c668b115e5dd1b0a59865349b8b728ac480d72fec28ea2bd332ca4c4b882ac452145c4a514f4d45651f28a296b796750c16e678cd17216e6198732e4dcb3899ad6266518af1335049f9894a4658588cb3ac2de968b916f2dc6594d26e50549)))))
(k 7 31 0x15e292968234998af5444d4999412549e89a93e13e9684f98226ca189a9d60ab3acc54a411f1852e626c9c9492549984aac22c6a7a6a06ba968d8eb2b655ca392f26658c96aa23144b5434a45cd5908b02551b2853505e50ca531e5e49b82965ac9795f0ce4b4b2a568da62504c304e4eb1ae5e4a09334d49691b48c1ae4d9620d72553f04692b47c47d672f425a254a7a6aa685eaa60cb2564f96e1322bca9))))))))))))))))),
(br 104
(br 97
(br 131
(k 7 27 0x27ea696514e8c9432aa20cab8aaa3651c2e93717e13aa08991291a62e5150555154bcbd1435142524f8a513a54ca28a114e1c446a6612f2f44fca51122e45395128a1a44085d2c25044689912254c8ca4e1155c4a489d1425446693f1e42bc93ace0b38d32945c94117a2645091b266a69554e4555591292f21f4508472e6274a991b2661d42a8633065d42e8b90e22bc4c8bd1a6504b391545c45d2b)
(br 101
(k 7 27 0xee51c989450a218c2b9412da4a4a888e83b9321eca383b8fa20cab88a91621ea88245592a238833a3226a2649f1374a4af19a0ea93823249c3988b29a9a8650aa5049b97e4e92312b46c49c811261324a4a684093a5389889921426a668792325344284ca8a2528d91a14e4644a4bf28a1228e8512aa4553d0af13a24489127132234a1)
(k 8 30 0xbf09e94d474388890a14dc3689f19a2e45349d29e1442752928a2042e48d13526e9c89b8ca4789490a2f45291702fd2f2a224c3f95e4a43c92321645c2f825caf13913e5ec2b87b11625c4bd532ba53494957236514bf0fe45c4683287d2da504a695f1a62349492721648ca29170be9ba6226e5085f8bd20c52829539334990534a795109e26e66831a864a48a8339432ac93a5e45c2b91e17c3988b10611d2ad3d0f624c4b89d09d1e418c5592913a13c8d95e14a3581354bc3b83f0d21f44b95f0ae2748f24446c9b97249c9494510a5fa320939325f89326e25c2984c90648c8b9194ac23a5284648d214aa88122a23a3c93117a26423c9e84a2322087f2b252c199371311aca7)))
(br 94
(k 8 30 0x1431aca49172bc4d88391f2e25ec8592723a4a51526624c3988504a89341c8b8570ba54c918a28932ca5694d0ad25e8e88111a22c41ca50ad2144889188726cd310612923a57a3626e5c825d072d411a8e84da2a538ce96129e2c69ca6a12924e5649c97e2a24d48a88524e0ee6987347c2e85fa9223a5694d29e29c4d93e0ad2bc8387f14e26c8b90f12f46c2e88524e2352b11f08793647c34c9713e4ac8595a46c4749c97e136214136b39321a69d8a2a46236498a1a5615a3a84aaa215a2f88f8931dc50d0f2169784d96a17e53a6225e47ca18952ac25e4fc454469368e8a1a1e46ca78a2915236b8843afa534b288d92a2144bc9ca6e26e9585694e1a4409352522fd3d)
(br 85
(k 8 37 0x4645296a11e08f47c2e94d2624f42188111642c9196a1cc388a9112104508931220ee4f8a18fe04315a5a87312643a3a2e22949890627e94847a9e09791e8c95522a4c44093d0cd474a391746c3488d04e53523c294ad2aa564a08a1a625c80eaa187f152284418910d24795e08f21c9b0ad29c0ce5a92a1020f60eab392228e458478830c61cca908f2725ec4f94710e1cc53a621225c89d2fc23e0ceb488f2fcbf95715a0d42bc8a86d11642c8d9932c2534ab97311f4cca787312634c3f8a71363b92311a25e9393f12e45c99)
(br 141
(k 1 0 0x0)
(br 70
(k 5 26 0x167262464ae9331064fc8590f13153c4d9172564dc48ca72b44b87b11e50c8389912a4d4948cd)
(br 83
(k 5 18 0x5f91508e1fc4d9372464f4b093126a474478932862b49c8af)
(br 76
(k 7 28 0x26213a22c832fc32d1523e23a4d42187722a5b4ab95f27e43ca994f58c4d5330a61cc499232161ab4bcae93b0fe4cc9f89d2ae4e40965f91d24e4d4548532fe55c3fa3e28e8592329a1acd314225e13e8f98b2fe56cb08432ae26cb988fa464fc8794d25623c338970a624caf22e0bf454c89832561e44a9590ee4fc8b9272ce52ca6953272284298731261fc698af41c0c6838cb2725cca98970a61cc9189329e2843887f3349b943)
(k 8 34 0x58c5fca892727e51c95a0e4d49e8d326e94841cbf26a43c95891464b0852a720ea988a9a3a1964c46989121e1ac4a91526a474a90135464d31571528f9310892e28e86b25641c47c4a5074cc4ccb52fc1228eaa62949f0a648d2f0fe0a916a20c9393322e43d2922a4dc9e93126a4749705291549c3d94f2661fc3b89710e43c9f92b24642c9b9362841350ea56c4ea5e20c9f94921e2ae21d1928a5042490732c9d91708f93120e2844e91d32d2911d4f49588391d5344d4549311141d49b2c223a9c8548a22945f88f2bc15e8c95521645c9188122a5249e9311424ac4d88515232c9309b50c0ba5297214a23e0fe25ca52829788712a334a293d16a1e4ad))))))))
(br 94
(br 131
(br 138
(k 8 25 0x51420d2d0c626c17e5188d27c5487f1161a91d4d32ca1a6348b715a654c08b90a7a3eac84f88b23e4bc3ba7a069ad6266aaaca2a44f81a8de252ae8a30b729c214c30c31642147d0c311ca78b8aea5845c44cd5917449c5394f47d4902dd2d06e53d5d11147cbf9553021e43093d2ca5c48d8b524e5ad6705b92f4cc58c6988b2b25f9752ce28c6294314346c13256a4e2369e89394e3529b8aa89f30d5302e98118a49d3313211c548a309f186ae84d0c65aca78872ce1fc9109f08d22c1f4d32ca1a66184595229c47cb514946c34d2918a5788884b5495e45256123e56ca791b09a18a9d981062ab2a293709f4a517)
(br 136
(k 7 26 0x13916a27a9f8952766744a55d12b554978a51555e44ac5353f59c2dcd49a31865f45c9812c2564c29872d653cb694d2ce4cd5332a1554bc9e89511629cb593b2be5b48594d5d450cbc96b29e4ec5b87927a4cc69a962baab89f8a69a625455cc349c2345790b2d653ca18a724e4cd1f14d2668b8458aeaaa048a16ae92a2ba27e859952ea4eca58952949e84d93e17ec38574991025b94f26613e539170a317e5882ba5610b27e5292b30d2d)
(k 8 30 0x1162b25687d2964bc3f845946514a787115d2651f11b30c42d4d11731428c9f14e26c61d2b15912b47c8589f4cc17e968a792b30ca2828d2b4bc2fd3304ec4595742d5d2d229ca695b29e4cca387f11a4ac5793e33aac8ae8af2669c85245d2c425447cb129220c3e89f45d2905851719cac94b16b2b44f8bf14626c859712865542954925eb28315172f251cce97128659caa92f25646d3f0aea5227c27d172ce5b89994f14e1dc4696516a2529589f2ce30c9f88da862dd3d05ccbf4a45b8d32364ecca94b2c22449e93f34e2aabd84728628c2e8712f259c4c8ad0a74ac9c96b16a93953)))
(br 143
(br 105
(k 8 25 0x29e2220fe5187d1522943490b0de1dcab93125e4cd5d0859169a81f49d91511a4a4a326a2943c90b2664449f0a312442c5d09a91525235a9890b0bf4bcababa4c89c89c9328b84b82e8ee45c528c52ac146568bf11123a2358527606b264c292923ab19352e64f4a18832bc26427c3f94b2462b49b85728c0ce4fa5e0fc2fc978a625ebf84c89b92d28d850a35ec5c8a91172ac2fc51aae0fa27c5688d1061d464d1722a444ab93d2bc3c94323a3884e5492144cd1b)
(k 8 27 0xb510611d4f49788d12a1064745c9432d62c43c95f11a5785ca9e518a7a921568b8c51391432da4ac50d4926e15c4f8a92164592f2b425e518fa0e22b46b0714cc50c22c8b91d2521e49591a4bc3787f2a249c8593518a1f45a92e24612f1dc3c88728c489171165acab9432e623457c9896b0f22348b95a4c84e4af26a15c2d64a5390d61e48b9152343982ad5d50c3489f24e3145494e1462649587726653d1b14312f018c7d4bd0b14b60cb985d52f16242d432662b4a2aba2868e8264488ad28a15c8e8e29c8b983e90b27a2d4be945574558791222b4398a759c1c4470ad1542d4d294349cab91b11d11b2d4a915d1934bd31097a864451503e943574c51270859162bc5aa224dcb1888a522662c8b92361322c64f97711142c9389730e2225a91d2365188d90b4c453a6a10b4bc6291b28629c9995926a2868aa925f84cd1d30e55c2fd292365ac5288d94318a42d5522a45c85))
(br 149
(k 8 27 0x13314911609929ca3266c385496253c0d83315a8d88da8618c59c8d9a32965dc9b96315a50d2f2ba252878bba722660c6a184f83e9462e4568e20a319c9993608ea863192e0c63584c8a315a5384287111d1105384c87d14e5184f8b658c1dc8b0518fa29c3fb2a0d64984695a07f2c48344450c9726216a16428c7d08e27c3c86b2862b51d16710625c5391b43c4d5372bc2865a95d48c1f4146338b90e62c42f86b0c627c3b8474af4bcbb97e236234a712f25c294832c21061f43c8b112216a4f8518ca1065283897223a50c851511164b827c711541fc4294e14e46a220352645186b17752c28c6f2be4cc4b8d190a49d390710fe49c46838a6a4bc58a1e2860ee4588d11c214c50c38a728c4f94712e52c1f48d9474bc4184ca1e56446d394c44bd2326e6188884aa363144f86b34e5fd17)
(br 155
(br 91
(k 8 24 0x38a9a5645948aa625444549695949ca1aa610b4554911d4d41d55d29e23a2fd6b0b2a2ab08b88752e45348ea52262079564ad48c2fca28a32d69c81944daa62864b4a6af254450d3311552c5f8a5b0e23a939292c219ca494f2ba4d4a703994e14e499451a64ec918b2ac60f25c852d4d4cc1e55b26a4549483c8ce2963aa2e17927e12c7730e6bcb592729e574a485d2c24d4969294f461cac9311552fc55d35292574a7853a522628b85ed434544c45d43c07a574a292d12d15a8a9352642c94f1725243aa5e14e45cc5)
(k 8 27 0x2ba22a4888ea6a2545384b13523a1714544d5611155549e8b530e5acac8a995d4c4a59452a25f8b88b50ce6fc4550b26c2fd4911d22a9494d2461369c8a991529c50d2728c1dc4bca197e8786151d4fc29c35a2e098aca4594d0a197e5ecab88725e2bc1948a93211d1d05951d25e50d535c44cd4909b4fc2fd2703b95e11ca4a460a5534a193342c4554f0af45c1e4a586d12a4b45282c8355ac5ed8729257422d0f29e11a8b8930e62a49992729cad))
(br 139
(k 4 11 0x399531450f25b893302b392927e4cc6194f)
(br 158
(br 95
(k 7 21 0xab9461224e4c30a326a8d8aead60a31c44096a135445770c325c54d330459434cca695a07150ca889b12e2a46292926287816a3891b2d64bc33a224389c94e0a34554909f08b43c309450a634c998590ce4bc5588707110f23659c8b12d524ad0c520451897a7226cb707114943d2711b16e27c4753928a55caf899a221bca59471674ec34d2f28611d28c4f96a14650cc314f43c2dcc524e4a485)
(k 8 38 0x9793f2ce4a49391b2465ac4096e1562c49182984704e4591acbc8888f20263996b15626c5648b0ad55421461cb5ace4ccad89f8f2b882c85e28a4f8a196b12cb71628e807950c9c96e4451d2623384695e2224a8c5143246968ad8b74a450d15173286535352921434555d29c2bc4f82bcad29c830de09b2dcb5057829d4354c938c548c9a911276244ae92f13e1bc5594609b2dc4195113e3140ce538952149a8a353c10e0b699936698155286a795d22c978631262d4b72923145349387756c1dd670be20c37a1e1461464693509e57446d3f0c61a456c931562bc5a8b112222c4f85d25e618a19530872b4629350fe2045487729e1743c89112a24c5589f0d31bc5184595e30c71))
(k 8 33 0x11d26610e19750ca68a1ae65b82d4b71dc4a84395615a5184a98726a2d459c650b61dc9995b46ca72ae13f46c54d4358416ea195728e34d4f25e2aa0b54bd1d25a49c4593323648c22a5194e2ac34c5b95d0ab2b44f90e15e2ca5692a12a29ca788743c9b08e90f25ea198605aa5e5b93306b27ca383b94630c69a1610a2d44cd1513357462855d1d57cb6852d7f2ce30cc787d2be2544b9730ce20c4897529e5f4a293b25a2b50b079179475431435ec2aeaaa522aa2868aa9215a2a6aaa4e23a42c93a6a2ae15d26543216474418c343c4bc5a95d26ab08a9885a5e564bc93b2524b493949266266a6a8e4e411628d1d0a31d43e8d312a2644d4c30ce17354c9115553c5aca791526a6e4d098132abd90f15520ca194915314e568a98a996e9984291d21e1dd2946cbf)))))))
(br 139
(br 152
(k 2 2 0x5b887)
(br 141
(k 5 14 0x5ba5a1dc41d4d29e21c938c51a614a4a861a224d48e8ab)
(br 131
(k 8 36 0x2641644fc9ca322749986316322c3a89911904727cb728e2225692b0a715a264959471229682b4b757c55d670da47c4487d102284cd12d0b71194b4c313e1b4b10b116e8a822cb125a11a3c84694e29441858a325c8c289922a4a44f8e219a4dc9492d1fc12e30ca29753065ecb996b2a659c3587d0972b44c828a56a5a4543285f252284b70de589a611a2dc6992b2ba5785343352d14e2e4999371452644b4b111e2045083ba2a5b89110657ca392b06b2bd4b0771a6204538af23e4543389110627c8708c9292dca392b12620ca08b922a29c578b12d45485352b27e5944884892b4b4b09530da24c0e294ab252c5b8a90a534ca091531434c95)
(br 105
(k 5 31 0x99a965089317264c368971161e44e8a928e24444a6e1f4b38672c21ecb594f2ae4445289f18a254418b1)
(br 74
(k 4 9 0x8fa221ac4196116252495937)
(br 143
(k 4 11 0x3199a26a3c8b10a648c6288e95a1cc408a9)
(br 171
(k 2 3 0x4e45b963)
(br 176
(k 5 19 0x4f87b0c32c44294509f4e43e86d464a4888a56232444ad16a3144385895656454915)
(k 8 33 0x1729c94d16a2144e8568f25cc8788929630c2741e44588925a5288513948c9f8b52524f859d391b42b4409290da2d4a590f26a4558b10f0d41e4a595928245494a925b8a10fa232628628f627e14f08152d350a61d44897929a22c96a225148e94924e2f29c86d2762fe22d3715a116998a598a18c8f1372a43345384dd39094a6e4d44a4bc85d0ea53c388815344e4464a70f618c408892944e49a8631261d442a220c34dcb51394cccd17915a4e843d3713e454b914b26ea4856ab222a5096e2a448cc51dc54c3988114a5645092d22a4a49986318ab584985398613c2e98b1455e4ab15b14b29c4296b2762b48303bab2578538af34e5145a8cd1521864f8a118a64d2b09c90f1125b92b2be49c3e84f29e5fc1142ba2948794f2dd4d26a1b4b69472521f45092b334409150af444588830cd27cb58a91564c80b2102102a9af2314b713248c9a9832de51c9489713e4443199a20c87)))))))))
(br 149
(br 98
(k 1 1 0xa5)
(br 82
(k 6 29 0x48c22251c8c88d24649cb79832521d40fa8ca5e5193e50c4184714e13e4a4a197125a8385314212e4c87b21e6191b1362b454895)
(br 97
(k 7 20 0x13115134e8781326588d2526c4d193f4752f04e857932b385109a93aaaa2226a5d5190910cd444550af2845c8518145512464fc998ce49c4c8a121e5a828e3347127419cb11421ec4c83787728c32c4c88315c4282fc9a8ce4f81061c5110aea192e1261dc4ba3223a9185886b15e284af8751324c4949972de1e43da1e1964653722c2ce65865a5e554989435141291325a84e90a889753065c43291b1424b43a95f16251507)
(br 73
(k 5 17 0x32c32c32c550ca2524a9622045486596a62c27cb90d6284475310ee25c4c933)
(br 92
(k 6 25 0x5f90711f1620fa1465a9732c61ac58c8b0aa5044d5330fe26c53527444918a71192b44450f05aa22838a127c4d51b1524c44288d)
(br 101
(k 7 23 0x1671dc22c274a69462b4af9732865148da8e09b14619d112be50c8d97e05d162234568bf27c5089b41c23e589520aa5a93714149c9189188328613eb3a1e04350c5193712948c4f92705313e1b44e8910ca214a08bf1461dc408af2642c4a929a5389a9274c4286574969530ca5389510a5143193b0ea5343b93126e8c8b1858a82194448a116a4a43b9890ba2b42288d28a2144c9a50e2282a694726e4bd1d)
(k 8 34 0x9c9465449694124e584a38a71621a44d90f26603889d28c458672521a41d5732821e49985d12726a3d8cd14e23e8c83d8aa24e2548507d224554911362c49f09f2b4275434440b52aa888950ba4f4a493925aa889b1271a46687914e224488ad28a22258831929504a1a0e0b18318cd44497a6a26c28ca28fa11f444388b50da5152711143c9f2864c84589b46c2e650c4c93329a4d48da5243cb392706e134a912f2a65849394d15a4cc8ca6204baa25193d296624b695f2aa26cc29351066fcd89a324e22c32a9a98544496844a8208f8f62a49f2524c4aa9454cc3684bc9f2042b54318f46c9ba3a5f88d)))))))
(br 154
(br 79
(br 143
(k 7 26 0x488668670fe25c488ea204468832621ec4392912a2744c84648a8aba5a16a939460c69c9772b607b18c10c8f4cc444ab8873064b44e9061634e52905509920d73041a224597e16328ca914a266172519620a32c65f94132c09c8e25a86f1525f92f2621ec4c8e60b555d231190979320d43b9271622ea1bc9e9294449d844a7224e5497e2ac529a61162645a95e1722fca7)
(k 8 29 0xb72e44f4c312a28c6689710e4b49392321620ca391d0d62222ea8e94b26251c4589ea764a49692733a554222619530b7186b988b43c5550b13b264bf1232964bc66824511246224c31462a4588878de49c4392d13b24e48cb8a2a2628e84ca8265848c4c5671721724454f24e4bca9a1e56cc593325a5c4b1a9a4e452c59c55cb39152164f41d529156618478be1465c92353c2289515714f2d49d88b08b15b216618d312a27651885a96b38458a332cbf08f1964185f89f831648ccb2742e8892c213aab93925e294c317259cb708f15c3b8832763584fc8f2de1fc918672a611ea7aee24632c9b04bc8590f55c4591e54c9193b35e3788712e21e216a7a628c88c85b92f2fca388324629e6595524e5844649b27a232408b12824b48a933524464988444b925227443c811120a2549552dc48ca514d4e42e48f0512c45349925a2548e88716a1325588c9312fc5352722a4cca7))
(br 97
(k 1 0 0x0)
(br 82
(k 4 9 0x14f282264458b116a2dc538b9)
(br 92
(k 1 0 0x0)
(br 98
(k 3 6 0xd229c2048f16e5588d)
(k 8 27 0x8f10f1060fc2891d2c45187911211d4dc3894f2644a5390990ba4883787b09649c4c8ea658ab12e4cc43ca194f0de4cc888672aa51c9c87510626451c938a747c488554a188896722c8d92a1565391d08f12a5a8a19320965b9392c4bf0cb16e5854105b91e26c23a5b9165843f83d0ce51ca68d31061d42fd550f22453109ba3a5742992314653c699330ce20c3a95528e4e41d42c88127a46c5394123a8f9111223b8a19310ce4b493875122554a390b23e28c888ab2ae46c978518de4cca086596a0de6993a16a19623e5a92309550ca488d9114649b91d09b19c2552f1194e42fc9916e2326996217e9885a8ee17ea088d8b72ac5190e038a221ecbf12e24403c348a723c22c3393266821ccb1221528787713625c4a4af1121c45192f2221844e8991a6474989412662c25b91a0b726e19c4a48e98711646c9d84aa3248d0f0ea244a393932c2c4592aa2aca094904c996988af26633493))))))
(br 152
(k 6 22 0x12906d474474a924e4648d86512f28649c4d94f26e51c53875272554b528a13ea09491729f89518a2fca68a3)
(br 97
(k 7 24 0x25a4e5190e22ac52c7510a51cac965042a529e866a8a2842dd55066a0e8585088394aa48335294cc19a8393d49c43d23099a2258ca692924e4e4a38334bc6bd410ab14a284c286d2525551d08520e0bc214410ee584a7923010aa696e6692928a8c889122504aa91132c4bc99)
(k 8 32 0x5acc392324e46c8785111a29d3f2f213c5d42e841916584b10fa122a788caba5044a9151154ec1262e88b5342c494a0e6591f10e1a62225386f2aa4748a89514620c3e89b23e2bc09199a4ec2294b27a2a4949454645795525e4749388c8aaa9a41c8894e1064aa7e27ea08938fa1028f894a2a6583196a4f8222539333349795522a2845191b15e50c8f8b72ac5040a9191152524bc5b9470fa43c9e96211632858aba0d66543290a5345697e2a649ca189328a42c8d8d30b710e9b93211141c3d88f08a28c6983a96e0b7554a71112345f94326e47c3288522a5c8c5012333497a9a1bca292d27cbc965464888a12521f4aa8a32864dc8f8811562546284f9a6474a5))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 110) (hq (111, 0) (by decide)))) (redAt (p := 117) (hq (118, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3.result
