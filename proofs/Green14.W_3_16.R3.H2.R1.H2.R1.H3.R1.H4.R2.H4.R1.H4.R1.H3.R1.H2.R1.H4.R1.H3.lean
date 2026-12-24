import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 2 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3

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
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 113)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 140)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 144)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 140)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 113))) :=
⟨(br 137
(br 138
(br 107
(br 146
(k 8 24 0xad16e5acab24615e2ac5686f24212214b42caf2fc2b47303e96eb185590a0e24597a15222cc709197a618ac856a822dc9198a15618a5694612a0a25692e10a254810ab05d9564888f1162bcb08970b224cb78c318e184628638fa52809529449a46314579061945681845053d2943b89321a6943892e42c5196d25e49cc11272be5f4b495524623e31cb190b24ea08a3127152214a2933256978ab0a595f2b45104d1843044a92215a9f89090b27648c3d8a724e5e849cad2dc2be608e2122868a09026480f6a099b2944a87f0ee20c4b8a095f0ee4ac9f96510625d272462fc5d8a704d21c184519522762f49190d324558558e260407f2f4a5282324948ab10e1c48696e17a2a4510b7484d3)
(br 151
(br 160
(k 7 15 0x12a5e8b724e4fc918ab0b724616e2e94212a2b29e9921712ba58ca28ba1f4b392727e6c4aa98a0af2945e8a916e1cc27eaf935324cb90b2461552acca96912648ccb93518e302628a22c29395a0d327eaa83b94228d390a52aa64ccb95f15e55c2ecaf8872345e9270a542c284b70a116e4fc9388f0f628c5d8ad0b224cc50b72fcc1)
(k 8 21 0x2bc9488720a2ac548bb17e14a3042dcc90649a64a9370bb414324a315e14a6394e0ab5bc939631bc2d622ca51224e438873152087294a311e127304548c729c49c930d32244a8bf21a3e88589b88f22c548532462fc5d87110a0da434ab08b1bc5b855b02628558c726a244b087d2c657c4dd5d15e126918b724e568548951a6584434b715d1bc23c89105314234858c516e2ec9385132a4e46486f33a5697a10d2524e4aa93d2ac2dc9c93d0b61cca108921a5487d1221565386295e5842dc6494a14663856cc52ec1c46986996e5e822d5f2d2568508b70b649c5d8bd15e2b46296b30533))
(br 156
(k 7 18 0x8f8628614ec608a0a1615a42d3716b4d4828d31371fc2846991f1f447c6f17e11e26e5790b1765b8a712b20a474c18a30fa4d53f042c698611024d56117ea08950da2148e8569690de216be94b10a1b55527a525230b71374fcc3)
(k 8 36 0x1f44b83e8fe31c5d83ea1617ca50e21264a85b92b2bcb78afa3e24e0fa8595f23e5e90d17e05e88d2d26acad98f1265390d0fa9196f23e4dc5f87325252c48c5f8a926e6ac958bb49cb585b8a90a7294508bf2bc0c52bc9590d2c619c3d8851f50b0a131c29c5792b1765685394125d57050a962ae9f93507d14e9385392616e56882ad647818e3fa6e12e8f8670f62a45695b2de2fc478bb21c48c8282d2aa5ac9b8bf23e52c578c52ac28229c638fe13c3388f15e2ec8590d17e9d8314b732431455850aee1f49a8950ab15e2b26994a31c4b8c94cc0ee14a25c53ac2554b585f0afa463f90b23a12a5e90d16e609050ce31455c8f0c13245f8ab1526186f0568af17e4f4338a707f18650a6e186649160b596eab90d18a2548e8ad14e22ca3))))
(br 99
(br 151
(br 130
(k 6 30 0x2aa4cc49937152204ce93f28a48c9a94f3225c45285d8ba1f42c84ca7a214698bd272624388b6922142b090b0af0c6694ce9410ba2044d93523a48c52971266244498a92723a8c9)
(br 105
(k 7 25 0x14a60a4603e8652d28e9332945b4aaa721445f86f21c2fa9ca8214ab085e9122a48687105088b21c3050d32443423c7d2dc21c5b8a91462fc5393b11626c146628961421d47d1026843058111a1bca08711125845e9321322fc9d91b1525acac96128229c5792316e3386490d42c28232c5f8992d23a8b71412a4288670e231525)
(k 8 28 0x144ad05d9234d49496f1521f4b8891a4e4dca11612fc49861cc89428e82948e91ac48568c52f424e919222829c8608b58b594226eb791b27e5e49994f1026285b1232f5550a10b097332a1372342e95b32a3049f93506759cacaba159272aa99526ab589498a23ca108d10e154628712fc518aa8bf2f4505272b4bca1618a1465ea4a04f48d122569350e2225230ea5fc9c91d12630242cae97926a2ecbe97113d49c216aaa7224c21cbf04caaa564ae94f14e1f4429392ea8e8568ea509251942b42dc6096107d02255d29e469692c2c388b17e2d69c9531464d42851b2de56a6e2c24985694e0a12e26044596b3064e4b793d2a69ba3a2ec92ada09296b42cb08c15549493d14e4cc9d94f1761766282bd71216938aab1a5fcb6935272868db0a71161525291b306214a089b13d21a9a8a7a4e1164cc6d93b3042b4b714149449cbd0ad2d64942850d42cc9)))
(br 143
(k 8 21 0x528c90990a5197284c520a2fc154a908723457848b4a125314c1087325232da1925b44ca362b21762352305183f3065aca9857116bd9925e82daa79792ba32ea09532c21469289d9924396b12c5bc46c874d49385845d8732349c89b84cd3724665887051304a11392f42ec15e9b9232ea19c608bb28557031a7e26497083494184c906124a2f51b13319232d052dc0bf4953b11a4745d93526e236b58cb20a4fc30482ac222c4d52363c272325491762bc919551521fc438c196e4948688311b414c3)
(br 147
(k 5 13 0x9289e90d10d49462982216ad9691761868d88589318625c60ac20c12166355748c698db)
(br 155
(k 8 30 0x1d419657ad6624388850be4fc3786708d244518aaac21361cc5289f98709653cbf83704e55c2787f15219c1ac8589f860c412bc8e93307d4a40b8a90d609e4d9965b9422ae4b8a314e14a4585b487304182aba760fa6d95a18236c3789720c42cbd08e99631422c99106828468a918a4d48e8bd2fc294b09a62166489f82945acaf53c4753f20a5b85797a132698b3a46252858c910b16948c578c910e4fc8b17e12918a28cd68bd1926f4ad17e4fc69862a4217abea820d348c5494e1422525b89e91d14e5050530c2dc6988b4cc6da721020fe14f4741fcad2d6bb82dd4963c27983126282629424d40c6314389613122a4b293515a24d6b2bc2957f0a515a514b398918a4d4b585f10629c304931462bd3b17a15516e1c4b2a9e59c9a8bd324294629a610e2846497e36d1b)
(k 8 25 0x4948293326a1062ec389210335c48e84ca7224a5e8c7b662846490508d29c9a94f48c152928cb2364d4a48c52e24cc2b53920a484aea822422ec18d5726a2829c8a0a362723252512343455d730b741457b2e1252b41424994a2f424d050934d53b0bd8c1102629352fc4949d8bf5b42dc48c52a722728e89b34c30409717e24c62a464c9961bc4594b1a61232b5391575fc649052762729aa160b74148d84c95a6d855ca108d93d2ae5843e942528b6a162f4bc85b91250490891a4a434c3)))))
(br 95
(br 147
(br 109
(k 1 0 0x0)
(k 8 35 0x9921a4fc6497634d2f10624cc9843961252484a498926e304a093f32628c5149e922124db8a08ee264ab054cab35656c2993d25e124bb12e53d5703b89129e978d5126282378d31ec4346aa9616152c5384bc6d1023145e9610ee15a3f95625cb70ada7ebf816e56a9655c3b8fa16ed18978c133658cbf8c52f225ea08771063250b02d90b1926a89e2b642c2b5412f22ac4195718c16c7302643b55c628951572464dc2d90b19256af61212dc55891161354515870de1cd2b0958b710b4bcd51371ccab8ab9062164c94517a2ecb50af2ae48ca089519261830c6089530e434a79452821063e92910eaf8619224bc5d89f92b15e21cb79a312656a3612b2824c8b7141314122505532f618c5652b52c2eeb189589152ca28c0a5e5e85e92f42c2243a95317a64857c85a565a84392b14142c978b4aa631ab089f8e2324868649825685b8b18479923144391f564b287517639846d5f2826185b90b34d25))
(br 143
(k 8 22 0x3121dcb69370d52366193b12e18657d2309717646c7b0c3142354568632da1c4c915f1bc1dc7308b12e27aab93729e52c52d3b1575049c83248b46c8708d08746c4e5235ec4bc23a9b90e2c2475770e69a8568991aa23c2bcab27628c4dc43a36236339630c347418c43a5e186bb89793928252c918410aa4fc4a8a908755c508a32361524c93b1922d4bb18f2463998a03886d32c338fa1465e8c11021dc3193510e2463992f0bdabe4945693946c46cc312f474b7)
(br 151
(br 105
(k 5 17 0xa708d2dc5780de538b719cd509528d2b18a1822c83e91623c3d8870c5474164bd0631aa3a8bb)
(br 91
(k 7 26 0xaf89115a958a92824fc4146718a8d83e86f26e5040d837a7e26e8596128c4ac488ad0ec23458456a3642d2904886f0764dca354c28c4950b5dc5dc99033a7e2981cd1b2a6414cb12617a558b18648ad18a8d82e11a2f4628b51322b43695310c46d3509936c43863)
(br 171
(k 7 18 0x2f4ac83f9323242a5411022842ecd507332c504db16a176284504ab10221a6d8aa9962d42bc8f1461cc264558bd19229c5a8f615621c2a8b2468918a30ad3547d16124c2345087d17a2b436d5f0e624c22d7708b0bc4393918c4f429c565792e2af8c917a2b422d4f32e4e42b4a92524947105d840b0248c9c90e2843193714617a10e2195e24c07d6054127253c958b22d4c5)
(k 8 26 0xbe8be98f236b68b795d314648afa461964ecad822d4146c55840952438959531924f5350b095f2562f433923152458c39564d4a999735656c9d87b53c5844c95517a19cb524a36c2be6241b91656c6587f0ee574b788f24a5b46a92b16a4d46d8a31cc54c458c92c22a465856a365d93f09104311a1822d8bd0ad22c16c631463243dabe0d557c378fa05691a3e8e22be11a5d91b21c398488db17a548558578de2648e8bb12610e648b52840825794127a10e8d95d26e47456a6a53818a9b87721a4e4a792531e4accb9352bc9f8aa96a85814e2b48d4fc4789510e154338bd16a28c62828d2b27656c658fa14e319390872a40915553f42c4e5350bb1cc4fcdb26e53d77))))
(br 155
(k 8 20 0x2a494939236414be8a328a2f59d048c95234858cb1525745b89f8cb1822829c91b21656aaa2526a85b8609225b44fd451b64ec48d5f4f430407d48d614f4d30c690b35a54cad07d2342c8c3196196ae832c8d704be89c8815b46a9124d446c608cb272a483a93925611a1614ad0b27657895a961cc5b4a31521461ccb712e0992dc858af0b25a8459920732dcbf93d10b1562829caaa15e5193b2962a4ad12312b4f4ae87316a4ecd31791865149f8754d403b8e65babe4ed1b28446c5e4b717a2b51d15f2e258ca993d2ba2b4949351576f49581c53925230c9d9354845083e95d0e24844111b2964d4bb86f5b46f48d8952041324594107d4e49a8ad16a6088d8b7474c5)
(k 8 26 0x3e84cabe5646488f19628c6a9390a72ac4949c89120a5941f5410bd1065548684ac7d1149c88292e918c92dc29c52c7d4ec2346a89d8fa54cbe97320a5856d1552824e42dd2546c4e4056afa46578bc95d16e23cdb09596e5c4468712da4142be92a764e42dcc909d91a8d88d9b6152acb0e0d517a5b9250b7504648751262ac9d85bada36d210569212845052517616448d0d1921228d8549562bc6db2e0379325698d2fa2548688b1922ac518bd16a574bc85b9aa304ba9491232450b09e9552f25ba3a0962c28586f14621a5b9832be5d42dd252361645d91d0f64ec4b9a60a129d350919964d48d8a0a4a29c8e88d9921541ecbd11b0952a64f47b57c2aeaf8c923c828d505dcb51aa28425c8b1dc57a1608a42c908a4a3a5c49e8911925b98612e2dc4e4c310624c30c5b8bd2ea3548da960972dcc917612e46d1d0d516422c5509742c15cab11b4d425c6189321652c9a95e1bcc5)))))
(br 91
(br 147
(br 141
(k 6 18 0x354bc8a096aaf85a95a282c38a0a8a2e2388868d32645048fa9e2921aaa089914a514be9832f2132b69421925052f16d1f45b456a520c12d4c5044a821f4958ad27e5b525064a1a618db)
(k 8 29 0x5095a10c388a70aa4cca28af96355c4853f15719ccd82aca595a9b8c589baae9585d92b3045049106096329e4cd570c64b84893730c55c569632562ae9ba7a2e216ab0a1a17b4dcab98725620c4885a89b8b5584c112e2528689598abb857cd5142698db16318a2b42d4d542c15d2b49f873354284bb17a224b8883056afeab99f35e62c5844a57f4344349115710d142244bf9aaa783e98a34d2311f21a514c90bb1791769187d13d4cc2a6918afa6a6454f2161925a9290ceaf227a4da8231615a5590b2a6b089193d56c2ac53886976698a98b518a2b4a79615b46da5e05ea4247d59152294b68810da4fcd09913025a46084986297634c5389b5043293d0c14344858d06b256858a9a5e16a2ec9e8ab25c0a2a095a1a6338c88bd2444fc27a5d8a90e6478c51212b4b296d1a65a4564b4a1a6482b45e96a18c54cc19772ca1c49089113242d2b1f525))
(br 143
(br 49
(k 7 24 0x16a3f8c313932a4946191d2f2658ab2d64bcaf82ad2332630c4dc8e88721a644bc8c324a2b29c891246a593525e296af8a5a660fa4945a9832ae48cafaaa15620c4d8aeace4bc57d5326a55454d3f246a0855d6727a1dc918e657821ca105a8fa2b45ea6e8d8aa9410bd244b08d525e828489920f229427e6493630c97)
(br 59
(k 7 16 0x246312a985d9712aa9f855d250de2355f0ab4cc2669ea5e2469a8a5a361712f4afa8226a10655a6e15d504b0a0a4745546a93d1411bc309a52da1b42ecc306d2d421c2d52f47458cc92842ec4389b14a4fc398af23a478868b58979364e53d2c24947d)
(br 159
(k 7 26 0x2bc5d86715a2aa5f4ab292604509833225c4ba9372ae2442c23e94f0c12aa92a464d44d539125324998aa8a90a92b49c9251554841b4c5139242554b89563254115916a156628c920458cc78c94142e22889ba0a61826ea0aee8d91d)
(k 8 23 0x152a58579752be2c22bc3e97aa0857a6e15eaa93525e1525186706d0bb1232a4508a0a0aba93515f25e99855491925242a08b88a91365553d26a5793709c2425d84f4bb1aa2d49a92f26ea99022668e8b599215e29699a722a60b554c558992be9b8a9a5e4949c93358c2ac578bb16a0ca1766291d27a4e4b092508258c54c7d1671c42707d28c509820ab0272ec9b99f54d8f0c91354151b0831391532ecc527a4744889e8fa0fec790d0b546c6482d50d2a432497a4a0812d45acc51524948d93920ab18ba855c81314314991461828689197a2a44e4b193d494246304bb0c21f49b8aa2728e8af99224a434488c51928daf6052996314aa8da5642bd3914657c19d570bb46c4384b0c520c3e8829222a45c4d511b324608c32843b))))
(br 155
(br 98
(k 7 16 0x12128c4145584696a474af0994bc18c5aa3616a26c978733042145c4a0a724cc8d8c94fc2bca086f14a2643e841a663549784f20446c5784c95a14a6185796a15a9989ea8a2368e839926324519420434e4ab9850409063e8aba8a1026089fa3a4b89f8368a9a72574858a0a5e55c2195e16d55cc30b51321bc7328a2729981f44bac65ec658c32668e8508610fa50446a3628c67)
(br 80
(k 8 29 0xaf94a21c4d86f1f41a65281fca510e1cc632ae30c388a312c2e8510c323682833a9229ee3827a9593934d2f0658ce18c528872ae1c4af0438aa9963e85106a0842e9291822aca487138e41434c7713c1443795f2ae1cce396b01f8fa1cc3691b1fc554ae8710da5790620a4882969c91b1324142883e8ce57860abe0ee46d2f1462be99b360fa30ccd9022666482e91d24c2948d0c92a44f458caf13934c4d56d13d4ac4fd331920a74f4a094613d58d5d2366a83f8d30318fa1cc518d307d13318c51882afa6a9061a62786a9260d31f4a296d07d266b1842aaa1b46703e982ae8b69520fa07d2361dc9f89b5f4b690515241836a560faa28992d561095933236318ab11b0da174468a510a2a41e4970a20c65a8aa85116154c8d92f2824fc9190b0ce3545a88d1525785790e15e9489fa662accb06f324ad)
(k 8 30 0x2f46596d2fe6bcce8448cb2725fcb0aaa2820bd0aa46c3495e57c6b296133485a90af5b42bd3f14a2464895a11215eaa98627e538568e20be2bc6086f14e32c9c82f4af46cb485793923632c6b11c06b2b4a291d15eaaa7a1aa19c4886d94e2a4498ab12e1c45797f1964f423057ada2144993d28a6742f87f0f25043789b14e20cbc8bd09b15a5295f1823542b4378c10ad2144d9390e629cb5a4604c92e569121868d8af8cb182294a291d20a4a45e96d2d47d13f0bd95aab90b2be5840d4bd0474971561ac6a8b519256b3a27aa597926646c238c1102282a4a9e11b2b44d96314e2f42bc7f20a5e4608c927a9783548e9531f4978991521948d9671822ac5a8c928c28a5a86594a29cd3)))
(k 8 24 0x9c84e49296a4342851d04acb523a5c46731485aaa31e6a8bd10e1422ac8588715218c5e8712b410b554a124426c5a8558c516a2288f0322aa16a0191a15617887125304284910e25d8b18b50ad63c259cb0b568cab8bd0b52ec8e885a5636c7304b0b511a5d91d28c1421cc8dabe21a5486d17a22429d5510a1026286a93d4944e49289e9aaa083995a1825a9920992ec1f5390c62a45a91d2aa0b193315ec39422a4559961aa3885d94a27a648bd1792522e29e9550bb32aa098a0d5216509411392f455899245050568bd182194529321bc6289f899284b589314153c21a5d94e1769288582b1f4234858a72be3988e90d24a314338c115a5a82eca118a8283585e24a2acc90af24a36c9b1412be53c6487d14242c8748c2ce1924695928a8693d10a1029593f0a1184378c10fa4144c8449552d42ec448a92945052506712b4145e4b510e3185083eabe3045a9050e28e84790d2f4d3))))
(br 87
(br 147
(k 7 27 0xa7a5621a5a93528258d4b0ce69cce8d386a9564f53733625662ccd87360cad89b10d2c25d861b2616a4358912b5fc186b08d52968582eca10de1f429993292634cd88916a26c62a46048d2126e12633ac2644c28710a1434b693d1226a8830ae294438972663145d95a05ea1a2ec8d1461765582ed233544f4c510d2d44f55b2da9785a8ad93f4bcd304988696d2acd993f4acd38872664f4bf9832822568592f15a9285094b26e8d8db)
(br 151
(br 109
(k 3 4 0x46af291941)
(br 155
(k 7 20 0xcb42c3046a85293923a196569421429ea462164d4b50b524c2b46f0b5126305630b546c4f45a93932e624b191b2f4474488aaada4f4338bd41412310e31ac22f44d9a60de2b42850b12a2f48913d28255cb686f2c627ac98b50592545185f0e22f4ab02a821cd53620f4a5284498510d5604504a323a08b3547110223a19c5688d304474338fa1428d8a09a60ad28cbd1412d4c5)
(k 8 26 0x868c515a2842726290e9185b1631552e65849e93b1412eca991b256ababe18a33848d5724c5046f0a10bb31453d230de24c2ed614145bcd30a120a10eaf8aa9a6474d193f25624db302baa0956ab8d365c122ab8ad1aa494608930cb1dd6d04798a2be9196a26c9a8508a31321321bca98611463387d0c64ac2465096a13948cc10698ce2b89c94a47419cad12257c3155717d1225e4574c515f2b54105a982498508a09761c46a8b52c28284a88f282314518c123a2b44d8b52f44e448d55266246a085ea0a3bace23a304b68bb1362a42846a8a91362449920a23a5a82c92a2462d448a1a24c4349e97a12b34d2514126a23ccb96d14a304ad29c58c554488aaa8212a468aa9422566289195a5b44e4aa8952da61c3b8ad1323384ac9ca464fd612e6ab9a31364d43789593917a2d448a0a34d0b)))
(k 7 22 0x6a93923615912aaf93916a2f46a86a82c881304294a33144946f0c532c4e51d2ac4e443a6a0c1624555412d66cc338629aa5bc694a08670eed389b0de4fca789916a26e5bc9c91d4d45e815abe91850855cc51412ec9c956674be97908d5844a8bd0fa2d4505250bb414868a095acb82aa419391222d68e9350cb414ab15a20a5dada2362a48688911e32c32cc51760de2649723a4d4c3)))
(k 7 22 0x5da463d89291e15633860b1234c57d7118b09f91e1928697606d26c670fa0912eca11ab1565a87b09118c1ec7313d2c659d5b13f33619c3e89934663cb19a69789789112f1cc9308715a2f43e89796a2344b96113220c699462c248cb89861790c158d5f0af976978672de13ca795b55c125564c94ac28c9199b4dc43459ca49928d8db))))))
(br 141
(br 109
(k 7 22 0x17613a5f8a8a72176579310ea5942fd550fa17e4a8851963049785f8979310b621c8d28e5dcb287d1054dcb78850c341c909390e26a8a89922ee5484e853c4ea0a5b8992ca106be9412424c4978752da1b45f98e2b41fc398bb15a3250d)
(br 91
(br 130
(br 134
(k 8 25 0x28e4944cc56c5398308751cca88e5ac2ec5a49114f514b089c8e2378b0ada5e43555508d1973544e90231458437a6a1425aa5e196142214c726a71c498bb2ae66c5496228ea889a84bd355cd1f18623a2cea292b27e564a894f28eaf85d94728a554648a3a7228ead95f1475c49590614904b2744fcb115e2f45183787d2242c4b54bc9295134c61cad8af0fe5c4ab92b16a53c6195f2eea585489fa721dc53c9fb02594bd84f2a21526188707347cbf)
(br 98
(k 7 27 0x12b27e30c5f9375b4c49852ca16aac9913024a46497d2662742851d0fa5542755112b2a25049a88d17e4c83e9aa083176a0a4a23a2053914105e494aa96313a4dc5f8830831f49c8c923a5e830c9995925ea487d30a5e49593524a20471)
(br 156
(k 6 20 0x11d0c194f2524cca09552c66252f2f61414fcd794f25e9b94225eca98524a1835f507056d2f224bd1670a92c24e9af29e4bca88bd51c5dc508a4a8a4741395528c4fd69)
(k 8 31 0xaf8e6474bc947362c9825aa22c24687723e6444094114625e25e5e91d23e5d81c49b97ae494b04745395b266a487d186564a7b022ead09ad18117121494899a5e144e389317e10a3e8730851dd4514752c3028eb4a12f55591061b0229423a539761c59d107594d88a294b58418c3697508d31c9491f10e52c9fa822aa9a88e9612d452cd50518b51cc9985508a21c578910a310a538c30fa52c9d0bdae223a2e227537604948cd96a28aa788eb2232ebc8c0ada0876044eb4a2aaba9b12c24d57d0428fa58c519a5296354648bb0ba4d5990a38ce5b4a58a5106244948c9176282368c31292d49a91d634a115f11e5548f8aa8fe19d2449d31a2668e8c915f2ec38935256112504b698d33a4acaa9830e22ed3f17e92847caa94717ea09350e25a49993f13a3249597125e5143548d26e544a9))))
(br 105
(br 134
(k 6 17 0xc794516926a95a4e31c5d85a95e2be5155710e554b894f2724ccb5829c428bd13cc19330a74fc638538c62d410e5c56917128cbe8bd4e45152b09594e14e468b55552f13f17a31ca78bb2964951d)
(k 8 25 0x11d09a8a0ad25d4a29512d44693357c2ed8332a324488871372625b45f93f0a14acca94729e6a857d2f27e4dc5494b09d26493941306634648fa15214a8e94729e1844cae215f474c09512820c92145f4d52824d53103e9425458911d3040a10c228ca52a26045d88d474995541aaaaa420c60da50ac21aa4fcaa92717e4d4438a4a66142a78b4a8e2624c9412c29c8192272998fa51493a620b2a097a14a948538850488c929e6a939132a29472c2388a388713f2d42fc41d8f0e65ac5787115f1acbd2ae28e57ca50590a52560c62c49d1323e84acd510a4888704fcb518c5499212b1f43297a1123586497633a9c85e8e293849c9d4d494857d0710a146529290c12f51d05ea7e21c8e84b1961acca9070fe24ea792931c27e8e9274c525))
(br 100
(k 8 26 0x14509fa820de638d793f52c5197a17a319790a363424ec691f35465423d272b449caf84e90262847d6b14f5dc9993f5cc0fa4086315231d690a08e65fa4a17a31aa093915a4dc36a922345089293f1861454fd5f26e988bb892a7e24ab594508fa4aaf86a89fabe54547554141355314bc59c17a28d370bd4bc4f0bd25e638af9862d41cc378871f42b45f12f4ac2629b87e2be41c8f32a25e28c639951869f89f94726e604931772be3189797e34e33a3a0ad2beaaae224e4cc2aa328d515a4e57132a4fc5e8c516a16a01f4bc732660fc5f92b57c2d4630bf27e4acaa93330c49c9ca3e1595149f95549417e4ad2727ea58a59454c451c9787313357d1d434282494a28869255ec4d9671950c61b45495521a30449d7924a1a4a396a5ad5f12b24e5052f0ce4cc1653f1273065d821c929452d663d5f25e4fcbf033af64fd1f11f30c21d1d18331d35)
(br 90
(br 175
(k 8 19 0x1752ec10a9b94b474474bf16d3040e66093a152a283e97a2622f41cd2b1451f4b48c13542745495517eb08505690fa51420d8d1124748393f09397e194ba9451364c48f93a9280b24e90723e23a9b9452aa2ec2288d1cc144a331417eb1854a5e1cca59270c659d290564a88bd262959450c65ecb3a4e4fc4d95525e2f28ea1a2aa4340de5388f07326c2746315210c9b93f144b08311412621fca10512344c51d1274a4ad031a56554868b10862844d9471324749498626e282145272521841452512726aa591d12b56c475451374bcaf)
(k 8 23 0x4ea6e15212c3393220c5d89594715e5ac418c1494ac94516b4743047d16b2564bcc7a521964948391f2d6a583e97e1420a115a9b9452f231831a4a52c5d8a311a2724e8948ad654d50bd89b92f0c24cc0fa3a55c94941107515311462a4939471825845d829e4193328e8f93f13a2c6938bf1274ac8e8999769297a167256c19570fe28a9b88111a28c3094f20e4fc4e52523a2ec1fc3386124a53cab93f11a28c5d885264938bf296628508608811424c8bd2a25b48e9312b21f45e4bbb1e24e4e83e97e8685f84c8bf1fc60caf20e09f8c649d8328e9b89ba3a4a4c3))
(br 95
(k 8 29 0x594a49691624c4a2959494c793f26e2342c9550ee1fc4fc505252b6544b289ba8a2c693823c48955495472f42f42625ea8a2a52f04f0e69085e8a0aaa594a39215c44bc9f92730614529c51c5ea4a4bcaa892a56afa1a14724a4c4bd88349c3f1372aa3385183e97a284369371961fc468aaa5e314990a7a6e52c4e53f24a5e51d056a4a5e4c79550ee5ac9793723a9a88e8a90b20fc4191f0ee51c5c4d530c4bc1c57b18a28a9391d4a42d239892a1a63c9b8670fa314568272420dcaa94b23a4bc4bcc7b4618487)
(k 7 28 0x29e2640fe6298d57c8f862a5e31ab88af8a496528e6357133a5b5453060c5474ab9332965653124e2a408f952aa85907a18ca59272ca1342e8c53549598d2922ec6089950457c265691b469c4757123e2da5158324e9c8294438c224cac8af9aa30c9c82655f474539334d42569891f26e1f4909470c14745157515f3149d2c22e2474554b588f23e18c99ad25849884291a0de938a92b4256aa92715a52c368c72fa9490d))))))
(br 97
(br 95
(k 8 23 0x17a9b89d29213c5495f2766293114e28a29caf87113a9f80eea385e84a5a53f0774e41f8a390e2be538c92b227e4ea4a0ee948a2850a722a48f92924a82847d055441792a53f2623243389d1aa23c438c54341645389d1924ac1f8870a9276185372529a829c665912b65bcb294b2f223c2c9692525249a8c513f2fa2c44794b4354726e0ea19cc913121ab88494674ac57ca097d1aa4a49a97128a3fa4e062a969b89114e19c3889d20a2f42787b10e5451d)
(k 8 25 0x82818d8332a4ecaa92910e1bc6588920a29ca5a6a24e478274a38bd2bd4514724e8682969390d2d52513621a29e6a99247423c828294988890e229c9b93a11e2646094921a8ea6a53c4e4af0fa14a3f8bb024c85434a912508547c9b97a50416c9095726e4c44493928e2744151d0ce1c56d10d23a614ce96d2aa1f4a28af35e59cab8a52824dc9887710547d510869352621c4a08853252731c20c82849caf50449d370a74fc52d2b1271224fd0d048a1a4c49a9792822943c8a929e4ac6088f3248eabe04796a8f94525613a508bb14b4345e87123a19cc50555411224d8bc8e259c478b11251254e4428a90e2648afa6222c294c51050da5d8548c92a24c4c70c114a29c314bb152508aa9612924c43b8bd122544928bb0a920caf0aba825a4949372729384d8c5176114908c910616c549372d507))
(br 151
(br 99
(k 7 17 0x314a5058ada4d4264a90a129c4d4852a22ed0509314224e3e99218a9982c45e98324e86865a0a2941f4c534c142498a74c41769a82ec992722f5055043243149a8b14e4414868a4a3a1324690e132548a7196071234bb2fc21aaa9332b410e24427a0a2b634c4ca1a20a648ad26e262a88bc850887415350c90a30a72c457959132294b49a62b4a8a662f29382ed6d1a64c44e891192544938ad5046f)
(br 95
(br 61
(k 7 24 0x549491811453065a4a931a47cb78b0a724ec29d49434a88538e220a3f8ad05690e628438c94746985a9054d42646e4435052a4b7886a920e68e8a48e22a2648a895a1924348f98a0732c45e4994d469a8e10e0471cc8d12615c308c50ee11aa0853c872b4244439412f44146f0ec5044395763c2d4324489521c4568bb272474829354fc31527)
(k 8 23 0x12249c4d4a08e61623e8235055443f87116d61c2d4c513953c12c868bb06118710d1844b0e66549486a8c8896a08a0a721928e82a4a141429cb122c2445d856a82c784c9272f4018330610e6498475cb18a354d98a923e27286a9e43830a7608d1dca8ad611a1623b8710b11329a9371371fc48a5605889d34d3f2c656c4995129e1cc9a96b0761dcc788b0610991630e60bc2649113ab691a3662ec8712b34c34c9a91221a3e84aaa2366568468ee27e34d391051c5470bb25622d5f08d04b26a538fe21a57d2707313511a4752b17a3543891f26272cd19514dc6f))
(k 8 27 0x21a0ce5a816a57c6f136254389aa60c9d865a1a5449389397a2442f51d15215c5d82445d91a1bc254d52ae0de9b9390cb284354b50ce2a5050b393f35421a1390e20a266869312f44e5371394d454886a4e1964ec4c4d52d4354670b11325d85d89d8de2b886a3a28e509a626e2f4389890bd57ca898116216a6991d5ac4dcc12bc09ec397928264829e3044d96a604e18872ae49c4fd4126e2a4af192498294608bd26224c8705d92926247cd190e2b45086327249c9f92b504b58b51366287b)))
(br 181
(k 8 30 0x4dd4b1925dc132604c716141ca79cf366a399305f9269c88504c98e434458bf2a41af51cc72ee1fd510ee0c715e5494e17a2fc234c71bc4dd7b0a397e2d46a8772ee9a8928a1057a7629c9b8b5266484989251928397b1161dcb998726c0c51972bcc09cf14e1854724c508b116a3245497331e20c28e5f97b1aa3246f10a1cc5289b2ee59ca305d0c72bc3b8c918c15e5ed375bc05280b292afe5786110a2a4c711a4ac9309d90518a2349592664a8e1fc4586714629c4146489b07e1bca59a31164acbda9e5bc31d8f0af2d42b91e34caf91f)
(br 157
(br 143
(k 6 17 0xc72948698d1421321ec7f1622544ea0a15a64826431d4710a63464a0a28caf86f2f4bb9371aa24a0c7494829352be096106548c909c2d8730f64383d9aa13c4fc9b8de5f8b5)
(br 90
(k 6 22 0x3f26cbc9511922ecc78a914e27252cbf2ee27eaf8d307d3142947f0bd17e3245d8d31bc9a85387b4342eda31075ec31937)
(k 8 25 0x4e4a71f44e4b08a71925a4afa4a34c3f9571511622f4929391a64883e8ce21a23482921142204348c507d0b4569352a4494bb0498ae2a54107d4dc398870828bf182274bb93527e9281368688517628c9914e5a49faf20bf5e4608d32b2628305252945e53108759c5e4bfa6e26e2fca11350bf2a4a89922b418a82843a1a24aa58bbae620a5387f0d31bcb88a5912126508ad0872f2aa88ea6e2ed4f1391925c45d8ad1372a5410bb17a28a584a49511514fd052d220a6285494217aa089f94a17e698ad15c4945889d11a544b488298a2bc508ad0af4dc4fc1f4c90fe2bc504a12ce4dc4692611a538c66389294109b1765385daa22a4639ad0fe2bcb683f85e9462826283a91d32c4748d11d2142f4649522ce5d8508a90d263a0a14e142a0a8a20a17921d1d4dd0708289a89aa0a20a474d32d22aa569a32cea390e5045393f2de57d33)))
(br 73
(k 8 25 0x17e0e615930255cc7a4a58c638a1252939212a2a08355815542b4711390a54d5050468c22145097716a306b79670c69b853c8d41c1bc29c3b90d14221c9b82798e4188f26c49c9b90d13618e23c831423546585e95e5485f82d4bb89b302928a92f490847a6a5548385490e4a4b896704ca4ebc8a123a16d4950511a21aa8850a6ea585042f52521a414aa96f0e64d4bc97e214494a905941c2649b14a14a6485f9422d46598a0bf0a52d46a96106e37a318ad5049092923a26c639892d22a4509550a911a82828cbf1825dc4289b152294508730ce2d4c50c52aa31d370d532d87)
(br 131
(k 6 20 0x928c197f63ccd8695255bc3156907720c2ded1a9620a9b83b9aa2b4508a596f474aa85bd3359c2f820ab695e4e4649892aa1ec5d8ad23a136929513464dc538cb53c53c8b0abb1e5bd5f)
(br 179
(k 4 8 0x13708f8c68295f1924ccb787b)
(br 83
(k 4 12 0x2f4771429382709e2b4649bf11e53c4e48b)
(br 100
(k 6 27 0x9d21a184338b11222845287110a28247830a0acd89b00de9283611e2dafe5046331c31c3b0e61ec24a8f9165bcaf892b060f65d8cb0d328c41537)
(br 99
(k 8 29 0x4ccc3811e214938bd2525289934c9a85f0de19c869370762b42d2698612fc244a90204992a49b9491121c4608ad08f2843b99720c2649296218a4949a89d1522f49385fa1a8f85f89295a1842fcb12962f4bb06997a5186994f2d228434c8518202c5890d15a4dca08bb4cd9b04e97e28c4d8294c526a8288d0a928493893ad21324150d08290d1623053524e1f4a7af218247c9c9160d33662f45497e9b8548a31250912f505142a0852cbf0bfa4aa095a20a34d331055c44b023a5094910619c1b07602c3890d2c6304568a3062836434cb316cd92511656caf023cbd23a2c4bc93534e22c8f88d2e24a49990d5fc15234c5e8c505d2948f09e32c19120c509528f86990a828ad062a962f8508d34dc6306288e97e4a49c91f10a2bc5e90d26583)
(k 6 21 0x4589282c49c8f64dcd99165441dd3506119cb783148b08b4148689baaa116219250b603c1dcaf296116af845aae11c991a612547cbca4e5f869869932318698332b62b4609370c627933)))))))))))))
(br 144
(br 106
(br 131
(k 8 24 0x5bc0aa8de3a8aa95a30caf1b6161555571962ec5ecb70a920d2308b21cb1828e918bb18a4f4af19615a5b94f52c2dd3311e14e2eca3853c4f1554a49889d27a18c4590e28e8585da2e6986986994b1365b88f4fc15e142aa93f0fe1f4c52d629c8b8c30d3296918b72fa2745693d24ea084a44c8b715a579170a72f4548bb3124cc45cd324e504b50509a61bc629650f22145b8329522d45689e8ad1cc34c9d24e6485b8870d30ea21d0b26649c318699164fc2f42dd4b32a21d531472ec2ec53a2e15e1c44a93d30d25)
(br 95
(k 8 29 0x42d550b52f4b293b2521c4b198905a97a92a8e1fca788faae24a6989faf618952d3d0b7849a96578a59865f4c98772c29b8a38d326e9a84d46129c34c858ad13a53c4590e10e42d1706253d5cc3492b25256cac8af27652ca29411614dc479552161b44fcc315547c2745e88b9426288593d2b451d354e45149e9792624942bc7d24645c48d6f1391174dca595906721c478a124a554d30b795e34cba9394d447d0b57408316a518c91f43186d10224c1f49d0e22845685e88f126929350790a734d5d2520fa338871565b8539772ae45c518b52ec13a20c5d9252b658c3a94111e2b5171463249a9552965bc578e621627e9c93107714e698919764ac6d891aa62466486da6e29648d350a2a7251c9593734e2ec569292d44e45da2e28a4f5411a91b93142646516a5f46a51f0ce1ec54ca3b2228eb08a2a1610e5d8a2b3a1766985da2e15a5ec8b8ab4c4314c949527)
(br 91
(k 8 23 0xa31832ae9b9290de2342bca79595c44385193714e61cab03e97a26a9b8a08a72ad6306f282398b889293118a21d1f0af16a55977282a58579313124fccaa7a2ba4e4988db27aa285ed5526a494a793f2ee998a293f26a4a44d83faf69189e95534a1e4c988d26652c408854ac10e559762aa4f4319752ca5145692532427aaa92b2626982c6a293d2bc858d3176192929350b54a49992351c1f451442cd30d316a59d2315626e9a8bd176578a799229c4e46d09b6846d89c98a26a998285575044c44384d95615a5784ad4734d2549c21c4f43f93928e32d410d34dc918b08e64cc478a097614223c5d95a1374fd3106947d17)
(k 7 24 0x27e1615fcc59310fe32448c6d8731a6c98b08db5745186d8f614748c998db2a65dd570ab21c27e91a2e938ae93552cb589faea14f34d7908d27a6288b84acd32bd2512718a27a9ba3e0618af495272ea574699351255142bd3711f284495171255e5410d329669cce9893265fcc89612f25acba88594129647c4e8bb1062b5250ab1a69e85599228a8b91e08d4d4a38bb0bd42d55))))
(br 142
(br 131
(k 7 21 0x1322960cb4dd4f14e63c58caf2dc5e8c90a5992478bb0c551c2dc2dd4f14222c5a9a616e63c69a621924dd6f02d44eaa652d310b72b49e8c529e34d3f0b70d319611a9f8629164c4284b54dc22d6f11e56c5d8d70e68b89f86996e45c7b024d552d45d89d2a25aca384c9375bc538bd18e6185d9b629616e2d46d8bd2622b4539511fcc78c304f13d2625e8a730634c4f55b2bc2bcbb28e16e51c438b50d322c4f5551b654cb38bd53d23)
(k 8 27 0x5c4af06396e4c9831564ec988c326628c458c14dc8b8bf19205f8bd4dc3d93b156266648bb11e4fc51c9b0bf30c2fcb531430caf14e5f429617eb58beaa69b89b8bf2ce57463a6218e648bb0b52bc9995b13751c478bb9472a6654cea9e0c545ca38bf2e629c4495b11e59c5d953192a296e2da9aa7226e296a79872625f4b994719223c4dcbf23452c17e62b562bc4dc7f1825f42669b96e6b951063a6e2ca9f85a9365e4469352a253d230bf0bf1022ac2e8b70c52749f8b11451f418a4ecbf32a52c5653f30a4cc5385fa8a32c478ac8c927e26c5388f18ea78ca28a51c57afa1363a93503e8b745cb54e4bc86291a6981565b8a70b72bd371372fd55034ca7a7a17a48d314e4b79792ce55575))
(br 146
(br 165
(br 94
(k 8 29 0x9328e2641cc5d88faa61f44784b0830fa9f8a3a720f44e96e0fabb85a9534ac2dc8715a2a623cc92de2caa782ed5316e0cc5795923e30c188990e61fccf94735c3253b03e95eb584d89993a16e5695531635c5498e04c95ea396527e09351c9d12721c1e9410af0e65489386ba8e618b515309351d2b04b18622c6f15615e35d3b0c72163a81b49e99f51c35d3b27e2acad0ad13a18a6189329e4ec578712c6ac85589d3241e49f8b52dc15a85ad616a24e858b710655c6493b0c947c559465f842c4daa65dcb785ba8e5ac4a83d26649c548c92b235c26cc718a18e5688b17621d071412fa08f2a435cb70c6324d485489e4f44a8b10de1622dc4b0bf28c5a92b1761325785fa6226c83a8e20eb58be8a33363f8a38bb2aa3144a87f13635c83ab204e35d3b10b53c12d3f1272acd3)
(k 8 26 0x15a49c4a89d0fa1d49f89305bcb295a16e8f96b0be95d2b54716d2542b53b28a4c98d05b9329e88109a895a4e5696253c49c518b74fcbf09917612cc31271ae1765b8c12d630c1b4af2ac42cd31b915a838156be88315222cad316684c48d4b1a1d4a09650d75644f5ad0519ae26cb58c35b42e87d20e514c932a2ae0ab54c379350ab2a430cc905347c39855976304d70378bf35d0b10b53c30c55cd709742d2713611f35ca312734c6596b0d315a26a64a8e0a391e368d32b21bc2e89d18228c568932bc12e5785d0e61f4bb8c92d426507035c9d10a5596b28e2b42acc90c62641b4b52dcc50ae96d34e0e4ab8831761ccc697d04c8c551c4990e65421d3d10232ca793f2fc5b851c9d90e6485b90a30cc7))
(br 160
(br 188
(k 8 27 0x39a8e2548fb0217ac991707a4ec830610e64d4a99852fa204519ae17a2d45d05187311e3044497a25c41cb51d451d2b0b530c25c8b9561060bd1bd2b2fa2ac51c871860d351c9b07d1572fcd707d25d270ab6342563141d4bd2f626caba4e17a2ac8327664c8b8c712741c2d51f0a32ae34c4595b2761ccd72745b53d1bd2d65648389b23e17a558448425945b5ad33a714338578ea2ee4985e87a1ae2e93508323e4d45dd2b2d41f49727a08631c8f902156c685593a254a90870a94fc5f4d715e614ac8c723e2fcbb)
(br 68
(k 8 22 0x9f8cb09d2da314ad89530cb1873136196548a714615a43847c9387f2d46289390e256398b187f2fa5149d1462bc2285d32a5b82dc8b87315e21c4aada51c9d9952b25142e97618ac682ecad2d62042685d96a26cab0bb31c17e2dcb534c09b47cc797f60cb18cb29e65449c870a722c3a93b0ad2ac2b44597e10e2dcd307328c4ecc70ad1462e8bb324554628c70c734c23c993161fc9f8af05a96e324830c747c2ac2d13f15e5f85b8fa16549cbba5609a2e8e991714e6bcc591f1ec12647873156174548ea0c75ac268ab2b4bd)
(br 172
(k 6 17 0xce0a924e5696333a5f4c909a28a4a8c316d2ac28a93af615aab8568c52ec1f4af05e8fa69893865a2e2ac618a9ada4acc595b2aa314b5)
(br 162
(k 5 13 0x18e5e98117628e548970b517a2ec608651525b8c3156324c198d11718a3249d)
(br 100
(k 7 21 0x18742cad8d72b42b4b706318e28c4389b49c49c691562da9e82097a4d42d4d30b695a2f4c1056ada4e8b683ea4e4085a9761912d417a3e91f2b4b18d330a5d43a9b113a5483e89d65423c5e85914647c5f8291ae654c693d26a2a44e85515a4a8b685a8fa51cad8b6b8235c5f95517a2b4c5)
(k 8 25 0x16a1ae56858c8b98716e5f5270bf1862653f0bd2ec264c70bd2b669ada1569e80b48bada24cd28d317a55c5d9475d46d4a908bada634594ab98d23c15a8b95742c5b5bd2d65f4c585f58318e5d5530c190b2eeb695734a5ecc68c7156aa8378bf35c1b4a996b2ae1a42e89f97a5fc6ba3e17d49c36955366694c199d0bf2f4cb98d51c49d3d0bd25625c6589f9862bc9385a8c61529d87510e24c6b8990bf06349c5495a05a1d44c8bd27a6283a9360552649398e17e6085b8992747d0c50c08fa5e89d31a4f4de9a613a4f42a4bd06f34c47d550655f44bb2ac8847c8bb0266ca787531a5fc6b92b2c62545d8872762aca995b2aa27aca8644ab2b651c8b93b38228ca993d2b459))))))
(k 8 27 0x2f40fa5ea2e62d391172ae53cb51475149a8649a51622162dcbd2ae62d271474cc56c8ba7e0e62bcae8c914e31d3b1360bd15226c65a8e4ec5b93509d324871472ec34c34c31ca78a72f641d450fe5dc54d392f466d2b1570bd5145692b10b594ac8bb12a2dcb697b27253cbf06997a15e4985eaae2ecb505ba728f851d6b0d321d331071534e46cd332561472fcd71b42a62dad395a9a85e8bf30c5f4b684d8c91262a66292b2f469a7e1572a69c9452560b754c618c94fc9a8a7976c186f4b697d13631c8388554cd295714f42c4e56b0a3634999356555513918a4ecb08c89921649a9631769e84ac2b44c8b117e5a89f99234d550ee28c4a92706293f5b42e6b695a49da70a30d35b4be92742c2dd950ba4f44e93b22e4b8aa89a8ad4fc5386996e4ccb58b52ae2748b92727a4ecab)))
(br 154
(k 8 26 0x15a26c2b4b580fe315555b44fcad4e4284c70b73251f24629c698b6a96062aa65684b2de34c3b8bf18e9b84dc9f9392dc5390a51416e568bf18a31c8d1372964fc5397518e2fd3113335c4dc9f8c326631cba94b2821a647c32cc7266b595b1aea38a08216a7ada564c5266654a28d32c2215271410b7314918a71a61a4b093a15a2da4c88d2541a64fcc52c251c35d5526e5189393719652cc78590db2fc1614e4a12aa5b83688d2f2614c50bf2b4284a718e35c349822da31d3d)
(br 98
(br 100
(k 7 19 0x2dc48ca993b1862ac5145158938a4b88b1172ec55d1f2825d53d0ab2f44f4d7155116518bf06b91720e48d3d23e1465f8811129c84dcb70b71469c95916a23e49cab98945c25c6b9a66c42859d2aab68459472762628b8d7117504ad)
(br 162
(k 8 21 0x4ac18c54cae831a8e4fc6b96e34c54821cb726e42ca307d2bc9d89bada10a52cbd1560b25a89199610617691a2e0d7164458bb27a1aea587517a61aae0ba0bf34c5d8c16942fc54a8261434d310bf48c0fa93b2a29e558c305d5bc17e5b8bf8ba4e8504bf24e2ecac9472de48cdc99d13a4f4b197a2824dd5509e8c3174268aa97a2fcaf0c10c11f45ad6d1d42bc164b71a62fca595515d654b54e40faaa8a302ea465d89195e132a089cada13a2ba4c8d3296554ca96a0a11645a85da2e264a39370c623c9f96d05935cb70870bb51c2c89315e46826cbb0d32bc498a316e52c9b8c32f507)
(k 8 20 0x2b44c49fa462ec5782ed2318683850b1e17aa382048f8bf2647d14b23c48caa90726e5b4c7929352132ca9a612335cab08b89306551d3928c9d8b6a822ae2ac83947081174459173522bcc110718e4fcab88109924c31c4b09f9329c8d311e2bc4dcc31764accb05194f0cb31c57a6e52c9384fc5f8fa6546b8af13931c5554f176a985fb5217ea3849d4b4c4ba9072662ae2ac0fa65adaa084cd3745c20ea593722e51c6097518e24e9c8bf25622e9f8bb48cb7)))
(k 7 21 0x17e1ec1f40ca8b9474c4c891f4e449d2b0b715a6b8aa92315ab08aa89c8fa9b83891f2542b48d28210635cb594715222caa96f08716e698bda625b48b9532825d5070caa7e53c850d311a5b4bc8a311e47c379572625d8aa8d322e5049193b32412aa58d32465585784188d2545183d8c927623c6393619231c578a32dcba9412ae62428a5b8c72ea6a441c6534c5689dada2acc1))))))
(br 147
(br 134
(br 145
(br 151
(k 8 21 0xc68d194f2a66a826477048ae2635532c2a2858a7e15a2ed7f054cbb336a294f31656c2654951c1764c8ea14942c5d98e1a62646098a13d14e56c9110b6f42449517e34cbe98d2b25fcca8ad1f42e22ed452fa2f4c099931a28e4e8c54c416966c9f98d15a354559769a81bc991565c44e8558b7182d59592ce57cc590b2b6156628a28fa11a1cc5d8c52b6ae8539a62b4d70b093a3044a8bf1ae14c3087518e2b429cd518a648ad86095a57c698bb27e1fcd59353161f4858579561d442cbf2fe5a8db)
(k 8 23 0x4a46644fcb78a395e1fc5d8bf29e59cd50d54a4ab86ab02152aeac254451cb530a3141822c23fafe6bccf8aeabe1825391715753c51cc30ea22e22e2a4c786097aab8c316a5d86397f5bc54c2f8aba2e2ec3d8d72de648649474fc3788589916152ca78c91761828b8ab0de29c5e8b51865fa8a14727a2acd51222545888513a304a881c4d512a2c4b28910ca538c51292d4ad09e999654c18d30ea214de9a52f253cac8ca94f4a453d570d7604a889498a6d43558569c17e2e25e55f31e544d595b2de36d574c4186648c12a231c53cbb0c335d35))
(br 105
(k 8 24 0x27e256ac9ab3362b22acb49450ab2b61aaacac21f4438831222924fd170544aca2e354478af2629594b0f6ab8649175c427e594539564cc9e95117eb189b57c0f6b7a722922aeaf9354a40fa5b8479ae55cd58bb2e24e5831732ae1392dcc288f15e63cb3a9e2523788baa2292518aba8a1229f93114f4d4b28b49175842445aabe12a6b8aba9619228a6b88ba722f42f46318e322b496515f4ac4d4c198292a1616a5949494914e45c42c8b9aa13318245d3d57c2dd4b07d63c2dcc72de216244a5a7e26d7714f0c615635c4f2664e4db8b493356cb184e4b709c59cad95e6ec42c5595f07d35cc386b14e9f85a93f68c29c5b9330e660c5a87d06a9332524f4b727e56492ae63151708f1462dc5a53f2fc18227963162142579361922e6a28a718a26cc708b9562fc4d8d712531cadb560de2a43a8550d617c6b88f0f606f4fcab1622845f8c50762f45a8731362d2579ab2ed2f)
(br 100
(br 180
(k 8 30 0x23c538b71aa6b4d2845d4512e69ca596d0a357c559490da609771455c44bd8d0a49221f4bfafa58c4e89e95a22eca860aa656429c21cc115a354d895932a9a8a28b7a6a2ec558671aa2a4c303989b57c8b85b9865fc30c9a9aa47cac8752d45146a98a045d47316b095f0c12d46190b2a6665450ea28ada98d2fa2b42ad3532a58cacb125945b4b292f2b2ab842c5a9461611b44fc244bf1545a9aa22ed285095a117254604b52fe53ca396d23e244c11172749e8b08ac9361bc50a8a13a4fc518a916a58c6b98a1464bc569331d42d45396f3061d45f861a7e9a89a98e9c85b59b2c65fca590b25655ca791715322e9c86a8fa31e47c4e50b2565bc5dd572b657c4ad4b0635256108122e664a790b3062d5892662c24fd2f0c8a72288104c118413a9a9492662c2978510814fda90d0a92488b089b18e2dcdc8c516a245452ca56525)
(k 8 32 0x1b6b695932aaf9575243e8c319545c57cd70bdb7a7141c59b2e6a289718e2aed58c382c456cb791f2a66dc95b0eb097927e6455f2ee1795149709d27e51cc8a922be4fd7d131594275591656ac634bb09d31d25092a7e2f5b112f0a32745397d1ae5949f8bb2ae6ac638976040a20970e645d6125e2ac6dabe17ebca8a2ec6a8caafa31cd898219c52c988afa924cd6312514f5843055f25e29c6a96327e45cbe84d0cecc8c686194b5157f036c8ba5eaf83c9aa1aa5686544aabed286aa7e30c338a298222e644988ca2beb28af98a9e82b64acc694e30cc997f1b647c5e46196eaf8bf13f1825852515f1d4634c73129a939))
(br 156
(k 1 0 0x0)
(br 165
(k 8 35 0x31428a2d4948912a2a39825945755915f654c385a9aa2eccd85a95613a304cd95925c304d70ab21c28a12a524c131a6043e9772d2594be95f2b2bc8853622b46a9312c247c949a70bf58ca898727ea99351570ad2d455d7942c5246f0aba52a78438d728e998ab98e16a15e628730c626ca387d0d71d44a8ac8ab2f435d0b0ab2b42f485a3e2162f4559aa156594bb05bb4642c68c4892b12b584305350de47c57d6526424c5b9060a25881283f2f42be9593515e1d4b18e61ae558bb2fc51c30e5f8c14aceb9531361ac2d8ac97658c54d0b5dc564ab9651225dc24d631762b4c70988af8511a361d4706e2acbf2c628ceb86b10a43a4a0bf3462146082dcbf35c2ac53060a8e2acac96a9285f87e1322d8a39aa2eca897114231cc3)
(k 8 23 0x35c6a93f216684be94f252524a29350d726a2d4c10b7a5628a85a4a21c27ebeac60755857107f1024945a9350c69782ae3dafa4d4614ac97a5445b8a89563045895a16e0a362cc98fa2bab19b32e660c588c310e18d471350b52a253c51d254ac4acd512b58c2dc8717b16c45d9325e39835cab0d551c4d52b2e256428d7b1475fccc8a995e5459b0b50b70c320c6b85624a6280b0c30ec468319322f6c98478b61d41cca32c62444949e8c10f64d42c50b2b42dc6190e4b8db))))))
(br 146
(br 105
(br 133
(k 8 22 0x4a932584488b1152294428c120e2ac4b853d1712b2d4418ab2dc2dcd70a932428c4acaf0e241c5f88516a3244c8ab1526284b84896e2ac45c959352966a8c91620fa6b8164a53142fc5b95b14652c478af4c416a988ee4e82947513a1c44bc4387112e608bf122574295171922c4c70438d72fc21caf0850be4896f15653c68c8f0d74bc2dca794a1ae278a3843b46318d284b2e66381f4478b151c304d71d4694b28d70d75f46508315e5a8a094f18a664604d72c62457f0b729e64868caf88f6052b0d717e6bcae92b29e5bc575174e4bd)
(br 139
(k 7 22 0x3682255d2942949d0892d49e85d97a5a43d83b9ae16a358528871124186b92a2be62843946176264378b70e64b8b7b561f4146af8634a088917c5a8bd30251cb71763144ba560be16e3ea9e31c2823e8891225845885eaf26ac2d98312e21c3d9732625f4bf)
(k 8 27 0x1ed2f5e4d7837a6235d5b0962becd9a32826ac12d4b31663c3592b0318bf14627e4189653c579a711e6cc35c5d8d613c2d45044489732a2449d10a354ac8564a0b02514bd09d32451c711415a42d23999928a4e49aa7a58d2b16328e4389fb061623d8304548b51622743994f15e0ed4713230e9583194a35c28ebca962561ed9b1812cab4ab62961060d717a2a43984f13a29c4b11e0d619a56af8a58e22bed3852b2a0966a8873061ed8f0d54bcb70bf16a1768388315e25ca598a25e4fc9b0bb04f23c4d96302448913229cb70892942bcb529e26c64abe1362445188f2829889718a256294d727255863cbd0de096a585716e0ccd9969316654c7)))
(br 100
(br 98
(k 6 16 0x288a297a45c30c2fca90ea6942a85b8f22d4518ca8a90422fccc95a0fa4e8978e62725e85e89ea2e5d8ab50457c71)
(br 180
(k 8 24 0xb516e1d4438ab1765245189d1493546388589b191354428af93f5e45d8ab27a31c25c26cc721628c428bb1565298210e8f8a28e20639828b88120e2146a8b70ea52c3d8871461c45d8ab23e14a31d79584584bf0650c71f4a48ab0955842a8a935c23c6b88b982296518318d72ac23d2f08f2a456cc71771828f85a936568274c73121ec194d50711f44292214a0c625c4989b156568c32162ec6385a9172ae15a4e94f2b258c6b93926a47c28c56a7e1c56d04eab24bca58bb1569e8a489f9ae644858bb2964f448935634b1)
(br 156
(k 5 13 0xa791f23c858bf18e0c66b85197a21c29c9b17631655907)
(br 188
(k 6 16 0xbd27a634a28bf04797a47c4bd630b51769f85b54568423c6092a0bb4fc5d2920ca83a820faaf8550c109b27e47c5a8bf5042f45116220e618ab25e45caf93a20451467)
(br 204
(k 7 27 0x7d13612a2a4639652b48394504d2f41f59d12f58d4104d0ce5f44295b2de6b9a905653d6dc8395327e2aca79730ea224b285526662c19d612de47c42b225b4c485105eaa65dc710289124e85048bac21544287517b0e66a4488a508e675ad1415f4504bd28a136b68ab29e608c685517e27481)
(k 8 31 0x58c9783126a2be2c228ca7b0e4d47910224458c3c89b34630c5f84b86315210c9e96e2442a8a3102a085682b5612c657c5f9655042d45d2ae245490ad1311ae588a71022be5a85687314a41c55a822449d02fd411ccd50b114b2b45389131c254bb1572e61a127e5e97f0aa2c435c3998d2a62444d97b274d6abe52cca8c3a7a19d1ae31c5f89738a4bda91aa2944a86115f1c4b689126672458842cbd89b57c4896f2b62c4a5b425fca795727abe89f92f16a5cd8909f82443198d5f49d336af99d27aa4854d412c2d5a8a21627e4d8a722e2ac4789d16d35c5d8ce2c2ac8b081cccaac20cabdb165645f94f35e674c1))))))
(br 95
(br 160
(br 40
(k 7 18 0xa38a90d512c156568da1ae0ca35c4493a30c22a5615ab19790569560ce204ac8894ac548a31326946398a0b715a959172a6bd84183995a1f4488d723e3d8cc92b2fa134d28b1922146ac87d15a5e82186295f52c378871826346aa8a07616c5e85146293126a5f473186258958ce47cb50b70af93231cad16a13a6185495628c2d47d0ea0b52bcbd0d7514b485a9820ce48a161ae1ec35d2b10b47c58cab33a2f539)
(k 8 21 0xfa0fa9587b1522bc23c2dc6a9612fa3e885a3eb68870b735c0c64c8c716e568549222ae0fcbd0ad16a23e3d9760d512c12cbd07d5ec3388315a11e438a3a3e4bc21c244bd42c274568673140ce6a89116c2d46284130c23cab02095a0e65e9571864fc6085b1652acb69ae16a6ac5ecad4c417b21c8b8c51ae3045a8ab2b4bb0743540e8d715a58455861ad22f53d17d09d2dc4985509117a268c2a9615a9f8958ce0da1e46115730c60818ca9a5647c339aa10e558538a30b72745590211e2be3e8c30b62f4a596a2a61822d5172ec37))
(k 8 25 0xd1a3e1266ba8e3142f4c332a2ac35d6506e05eb4e2acb28f2204488c542c9a86bad22b2bb8bba9217abc93108595a0b15944c5b915a4acbd09a654b48811822faac9350732c62b2a390e17a3a8518a995e5585798617a42ca39aa2885685d9624c4b51472fa52ca788597b29623e52cbdb0266c2b563256a4857462a92d2856d3f2de68c45da52ca54cbf98925653d6d0b14f42458d17d302b4858cad09e1dc54a6a1312c451c9e92b2f55909916e408b484bcad604244bd14e4a86444b80fc95274579aeb084a89d0ab15a3698217a21ca597b2ae2ac9e93f176304b4a8a1471dc618b715618c2746d3121a32ed491471d4604bd0bb2544c4ac98a28ea28c095a2c6dc838b1a5fc27e5d96318ab48a39594acb09aa09707323cb717a1069889523e2bc858a39aa0b11f43aafe264978c509fa56574c30b7132568bb2d55f))
(br 99
(k 1 0 0x0)
(br 93
(k 7 23 0xc30b716a52c4289523e41c791ae0de579390860b711e41d6d34a184504871ae14a578a092a3685e8b52c251d5d0951740a51b54105baba1ed310c42dc558a508a21c5795a1ae38847d4b2661892dcbe917266af88114e488cd91715e61433959061a825a8770ba4b82dcb52c429c1ad390e245c2398222e2be1c48b96f4ac9f8b125e4e53d)
(br 90
(br 86
(k 5 19 0x751870c52bc4183f15219c8b87f0b624c4c92f216a085b92e14e518a08512ac60895)
(k 8 26 0x8f0a31aa2652b0ab634bb90b18b14707730c519595b42bd8d1563a91f13109f97a26c9329617a5589918a1d48592f2fe256618408bd11229c4a8a31061bc558a398a5f420c6713257824cc322e294c396363428e8b8bd2fe58cbe87f25e2ac329aa1868f8a9a0e08318a61cb1a2e28c9f8ab05918b2242acc525657861a3e17a4fd074e5410bd2621026282720fa5797a4c4b4ac647cc68970ce22e2aca298a18a2f45785e30d4102bcbd0b2c096931a5f42acc50ce0ce2c65792f31a85af206290214e338ab5048394511e26c4c8bd09609c9692c657cde8b21aa5141a4bd15625c2e9350b28b262a56564a493150419c811449d1620328792f4a78972fa55c4cb02564b684d82e51425cab2d217aa484dac213a9a8a389a1566291f0a392b2fa4189d52c5ec58d2b2a64bcad95922e5a50b304b709f98215e644c5a8e264448c51564c55d))
(k 8 31 0x314bc91f26221c4d81fca79392b25e84e98a2a453d9b58c1b9332dc2987b07f2644292f141081274a312a112315170af17a4785e8b611e61828cc535c18aa088516e2c46092e1312f44e86b98a5fc6094f5744e45e8a9a965a46187118a112958c10895744ad1735435c4e4bd29c1ac634418d71024e85912229cde89519c1aa09b1e42784527e294328690971644c89d1224c5412665b85b9ae2965e8a31822545895a3325842d8a083621c3158d18711c388619222f42dd6319908e2bc38969644d28b49824fcae9451624e53d)))))))
(br 154
(br 165
(k 1 0 0x0)
(br 106
(br 148
(k 3 6 0x5d8d314e57c61933)
(k 8 25 0x28e4acbb8b50999921fc9f8c654d611b61448589316928a4e44e5a731e42ca99560b75051f0db4dc58457cad26242ca38c527aae82564e4a128e27e568db302a09a50ad66ca493118a2be8f8505532b64fca493d5f42ac5bca72b642cafae61b69bb060db50421c3195912a51c6d96f156b098118a1a49897e33a6045f97d2ba0c554d392fe42c6d8c0a6e4f54f01a6aea16b093d141256a995f1763146d9320db4dca38b4a6628e9e9836242b4c99a92b2704d395b27a514a494f35e674988a799257c62a4617e28213314e4399216e5693d17e5585595e15e9187315f2d434c9928e0c527aa09472b627e4c891aa62cea78b52665d86489c97615e9f9232a668cadb1615a5cd0b1b60b553c306438a49566349e8db50459d3313f16a36ca105696a478a08d32649b0bb16a54c505ab34642cad9331b6d3a5e0670b9a823269b93ac18a09564cc5a53d1b926291833aba57c2ac48cc92ec3147f06d624c3))
(br 90
(k 8 23 0xd351c418972722b46287b25211a5595f2462ec6d8448a115a1a49889c9a61391b4c50ad18c5f869a5204da825d9471064acc78d357cb716113f42d1f0a11562b46d94e2be26cbc93105596e36c62a5e47c3a9922522ac6da6e09c982b68b7aba4c45d8a3192224a50979122b4988b10a72542dcbf0ea36c2bc6d8c12642bc3255f3144bca52742fc1825798a254ad89ca566142b52326e36c5d85b9a63242dd1f5fc4dc33a50a7248c5589518a2ec6495f09a4c4c3)
(k 8 25 0x4e8950ab1b4b3a825256d02dc64a822acb79592920c44e8c15b4ad35254c3042642fc5bada132698ab0c72740dab683a98e274c119b4f44f46395a0ba265490ad325414bc28228a4c8bf141132ae8b7272979290c12ac4eb421c413a9783784e93224c2dca1192b68a0a7a234810a097625c6394913a2f22baa09992f66343693d0e26b993106214568c948c31c5d83245693d4bcab2b6304bd92b25257d3309d30c4e407abc949264648b4a664ac61aa213a2058509931a324a28d32a25e43888524698937))))
(br 191
(k 8 28 0x25e5099112f57c174b291f584a2a7a15a918a5a6e61529018aae9611ae25d3d18659caba4658c8592f056a5220c6b8bb5049996d2968393f13a18aa88c91a62525a9591730999a625e45d4f4f445d6d1175dc618db2160c3355371692b49485c53d48c0c118e45c5e9b94f4d29473145c5691026d4c29771221236444f55928e694c296723e6a8b11175444497d1b6ae8ca8b48629422b4beaba2e28b967266614e09812da684a8aca0be9475b46398a3045ea822da1f4b502752328e5648b8d311e2f45953d23e6aac29c979)
(br 158
(br 109
(k 1 0 0x0)
(br 106
(k 8 26 0x4bc325172ae22e2fcd196313663cbdaba0d34bcaf1716544c864a6622ec48afa8e2f65a4c68792b2574c891f584584afafa2b245cc113f31e5ec5a434d4945c2dcad8bf31eae8af95e27266cc5a8eb9834d1753c4ac2c8bb122314b18c91872c697a820c9504285691821e44a98930c3245ba0e2c2a5861a6e09d0af2dc4fcc91869c853a6e57c2c23b93f22ea38578c32fca58629761768394f282918a597b20e53ccd9572b61dc1dd4725e2e255891a720ee5d8bd8579426184389797e8b8a087109e14e8b93734c28a4a8630a141c9c89ca6e6082ec7707768ca594f58d29)
(k 8 25 0x26e9c82fc3eafa53cd331223434caf9372962ad29034c7931e24c4e8ab2c6624bc97326edc93911aab841d4558428a2753932416e42923544515a506520e47cbc84111f1c44692a091a6245c99a8a53c4e47d2b62b494a5e30a4c541031056a464e50725e20ed2861131324a50d315b35c9b8af0f2234c28bb13962c9594b11e47c559412f260831ca12be2ac2dd8f05faa231aa09334bc4bc8511734c45cc110768c176838d72c6bd84bd170fa23c8f8af29e1424d8c317e5ed39107246123304b19871862ed391564ccab9515a45ec5ed3931e6482dd232f65e4af8b4a5e30ca795b4fc2469c9572ee4fd370c32f6a584dd394acc5)))
(br 196
(k 1 1 0x139)
(br 160
(k 7 22 0x314314a11924dc4e88938a16d5c46299d0c55f4638aba8e35c4bc4bcab98a5e8b895728e5798d4c428e55cd52d495818e5082da2e8592bc61314268b50fa9c8b698231612b51c57cc94c4a58bb26659c25660d312f64ccc296929e5ccb38bb31ace85da0eb085096117b1b645c6186b12e6bcda99d14a35d8d20e2ec5a95f30a2f420eb69932ae9494b25455d79)
(br 176
(k 6 20 0x59c274b887d16a4e41f4b99715745e8b684a4ad3119d2ba9b94b117192304a795d6b4324952b214e694b392f186324cf94f22e2f58d0f2142b48608b6942a4907)
(k 8 28 0x13948c950e2224c28b9aae17442d3733aa48618c91294bc4e52317d5448b98a18aaf848c8d41c13926ebe8a71397644e5230a21849f9c55c4e087933a324c0951122304bd02f4c5162a49512945445096a08ba721824698a272c28bd162ae85b4918649a69c8fa1aea597903a98e2dc558c329657c2be5082c97e36c958ab1762ba4689b296314d531a0bf4e42bc5d9932e251c4289b11e314c78752be52c1e92b354bd1391aa57c550d51761aa69a0e2ba2ba30c4396d2e22eca38d318a36c5593322e9c9071626346712b674a88c9a7e17a3c86284686b93f314c3ae662ca886ecbb57c3c85f9421568b8db4bc0b69121ccbd9952ca6aabe4e49b92331a4ccbc9512962f4c901642685ea462145d11226c1129195f2ae1fc61c9310a0fa268822469b93f354355072961e4588992d531)))))))))
(br 153
(br 130
(br 131
(k 8 21 0x2d42dca117b282282a89811895c42345d2b26155d0b125451dc11396d4155284bdaba605a90a511ac889788d2b26145894718a30cd89912720bb524c29915059d09514a5142bc4a9224a4c08b10fa5ec9d8c3322614548aa98a5e8244b70c551c549512f630c9d93a17a314d286d0fa5ac4e8c32765ecc4951162324be8715e45a424539165274ba9592926c4d49910b70fa3288908f1c425ec887d5749d8ac8c8aba548c0af225e51c479552764085b98a928b89391062746496328e1f4c28bcade17cbf850a7e8b85889f8af1326946a9631765dc979392845c4d308f16230d2509795d2aa5ecb29b317b5657134a3e8929b14ec2bac88af18715e5ecb28d34e49d98a18a34a47a8212f1f45799112f1c4628990c52ec6ad3915b45c9f9495453d)
(br 99
(k 8 28 0x147048a1a0872945e98a2c4434a70bb18a294a106706626c244470c6544b58d32dd2f09916e07d1ac5d88b55d1f1554dc11c8e94510e0c56bc6f14e614315492ca5ec2dd0d12e4dc2dcd31068b8869b60a15bc173192dc99d16b55c4c8b128a524ad8629769ea5e18a5794b09b53c5bd850a14ecb38579172ce9b85d87d10a22c9d8bd23a4bd4705089b4bc34d3518a08f51d5113b2bd0d1411464f45096b30a5646496f2f64d428448a1aaa84e8b710a6da7217612f0821f4ac96b5741f539314575510a119c5885d93b1629e85453d1a6142544c531230a9c9754742c4a38e21572845ac9c9324d4474d315210a26c7514930262a1a12e6d99608306b2846d89b2dc8693b26a6184bcb729634c9d9472f2564ab84890e27ecb8a526a01f4cb1bc5d8a90c6978b710656c4789d0b74fc5e9625ec6749793b47c264c513f30d25)
(br 139
(k 8 24 0x2eca89410bb4bc2d655cc297d254544973244e85d96a13d25ca09860c94bca097a2b6cb89e9395ec2a86315f3545c48907152422417d0d0f61a45286b0ee20c3e8b10590a9324ae8670ea5fc8e9472822ec4499606f156659464fc5a8bd34c5044e55130223e6188eabe4fcc506f11a2c4558c327e244978871aa508ae83ca7a2f4b189d2ae5eca889ea3e57c26e5198a1462f84bd712c651cbf91d2724dcbd96b13a23c4e4a32942f4398e218a618648a089c98a3d8fa1762aeafa562920f29e9962ae5fc3397528e58c9b96715611e628aba3e4b8524912825d53f0910ba8e66595715f4ac4bc671993541f5390cb90e56cb396b2ca204479512ac2ac4bc912ae25e9c9761694bd3f1868684747d2ae21a9784c88914e43897922272434959472ae5057f27e1aa4fc8334cb7)
(br 109
(k 2 2 0x61939)
(br 157
(k 5 21 0x34c0bb2bc65a5e4386598a214518d524a08747cab0cb25cdb97b0f630c25d3f2ee55c64947)
(br 181
(k 8 31 0x378cb1929794b1064dc9c96e3146983b28e0910af51d4923a614648978af5542ae4e4b74dc4bc3b0ab16e1dc478951a61646499623e4d4c31b728e20c33a1a15e53ace06a8bd09667cbf9352a223c579364e43b95b36e2ce23ca39b7324ab85a4af2acb72de52c8f8579512821d48f86715628ccb03396e12c518c934c09b26ac789514212c65a5e4945493915f1dc32d5710618c4796f36e21aa394e30c4f11f0a896e8e9472724949705895e9580912bc4494b23e9b82721a5b9751320ec47c63272494a88d32debd847c69ace4e4bf8c32c651c9e89924a17a518d52de5ec958f60c32bc8b)
(k 8 26 0x47c62d9d33663c3557513623e6598728a56cb714e5bca783b09e4ac458a30aba3e9f88f9251365446596725622c699352ac9c857a8e0d30c611e354ab95657c17632c336ec51843b365784b19256c3d82bc19b5614e699a314a0c995e294aa887096d58c61ec3e95f2c66ec0fa28425867136ad8559aa29462a7e51c59d1d0ab09b18c51b3615e3583245486766cdd9ab0c612c558ee2e656caf8af3966ac2586f2ce39828cab0912a4a391d14a1f439b162ba2f410a488579a68691d1524f45887719b05d2bc8e842922324a113f494529760a52ec3997328e4745585d95e2ce139965b82acaf22d2f)))))))
(br 105
(br 139
(k 8 25 0xcb28204894e0e25d8c935462abe4e5310d5284314d731e5fc16b2949b9962445e97513a20c438c71ae284b7a3a0589390c55bd1d1224ec5d89d1522f414eacae655cb0a7a574514d516a59c449414bc4bc951390c54bd4915f2ae63cb08a1292948af8d52fe19c3d8a92e63145e8c91711574ac5a8c923a524a296e4e421c5388b0a316e6b8458fa1423d93f0a34ed2f12f2ec1ec17c5d90e19c459960b71962ac4397f2de4e45f1dc5acc70a713f2dc5895116f10aaf8bb0b727e6a8d71bc32c3e8c927218a2749f8de4b82ec4693b07d354a70f62d65b89c92e2f4324c70fd0d)
(br 91
(k 8 32 0x9f93513259d5515521c355a902658c2ec4b2e24a44d5390ce0bd324339256ac1125e92236615b4349a93959c9f84e2e2cd89c87b0c24f45a93524a12c578870d61f4dd93f3363189a9395052f19b0bb4949aa8e52c9b8575251765c4509412524d48697f15d59ccd94f31e20ca394b57c11e1f5670d52bc19297ac220ca393120e4f492ad61424e4558aca7e5dca394b30a4c4b5a3a23a504af889176494ac93521a66c3d93f31ebd89293f26e3b8868c597617a274ab3364742ac6305ea5e4485494a2843e85daf61375accfa9651cd7052cbd28e47486abe4d4c78cb16a5fca79391aa9589c92926a07d32d1d2622d62590d27e56cc7)
(br 155
(k 1 1 0xab)
(br 61
(k 4 7 0x5545553d0911622d5254bc3b897)
(br 159
(k 5 21 0x26a5d9ae23a6486b93d55cac89a98a5043b9a731e2d43e85293b31cbb812cc732c29cd512e304a3907)
(br 151
(br 175
(k 5 22 0x8695509e6289497a4749e92516a3046a8852ee5bc4d98716729c659bb33615ed1957)
(k 8 30 0x8918a0cb314a38711124d4588c90d64748731c5485b0892f4ad83044e4428a9294b087131c4e8a112a43421cbd0bd15cb58b126c2f45495b0a51925ac9b0ae16c8f16710e5d818e378d6096519a335c59c3b028c9a885314b095112215c4e83790e2c4434c91963045e97759c4c95727a474ab0628af28e2449e89d0fa3048f0af2642644783b31c630c119631c4e89914a5382a4278ac8559922748f14a31ca898a12a314bd0b99565f40d8a50ae58c439b32ec5886b98226c3e85194e32c8b15527a8383154514e584ae93d50409c5d8c923a68c5e8a514222cb514126a3245582ec63ca3a6a2725e9072bc29486a52b389c8869765fca39412f227464b2e6dc2bda327a22cd50c711e31e6585b2b60ec31463136162458629ae196d181849b19617a2788b18a438ab88691629cab0c717a4344889532e18c5391d11e35cc11b32ed25))
(k 6 18 0x28e18e41d9b1161ae41ce584317619c4b0be272a790e28eab8a38ae18c9e892ad629e5fc5783b0c663c4a8a797a55ca095f2f63549ea762d42ad0d)))))))
(br 100
(br 134
(k 8 24 0xa393d1734bc6e45d4ad94745c8e99530a2a48f8c707d23a2f49c93f12f45d8924a0e64e82292e1822c49896a5b8b8af659451429c9f9470b7514558b18c230c0e2b492e16e60a2e28a4d8a2a3a0deaa9252ca53c8fabe12531c9c9970e235497a7608716e9796b28e36c9f87318665425d5f2769a89e97122e4d4a49250c24c4c5023d4731d4b09792a274628b10c62449897127655447d4b0ab15c4bc6f17a4743149d91a26a60897a8e0ea25e31d4545c2acc315728e4fc47d392dcd7)
(k 8 24 0x9a897aa26293b2ca55c638bd2625844bc5e88f8afa5e5b8950c7156528a38afa5e4d8518732d415a8f89b15253c3e87728e31c970bd5ec35cc30d73149da4a17a14a569315044942f45196935c9d94129c3148d0af96e6a82dcd54dc2f4569312f652cb893b26e544a0a0e11e4fc8f89d98e0a92c4d715f6945a491047c875a46bae623e35d4b28a28462897aa25549b85655132a2c4509611aa594bda7223eb888fa620b74bd411b69e82728f98a11e569072ea0a296eaf98923e55ca48c509641cd517d2d463cbf8b518a55ca891f5049789ead28b8cc8528ca4dc9c94f0f64ac5689117a47c538c72ea0c54bcc797f23e0c54bc618d7214a793f14e5bc5d93912232258862a6e1225ea7a14e3149c8c72b635d31035d394c49e94f2bea58538b730a32c5a98215a2a2638c50bd15624460863262614b726e52c2dc9755423e5e4aa86116a1c5350c718257c978b52dc35c810b723e988c54951d))
(br 146
(k 7 24 0x11f0a95655f13666c9a823a3b867272274ab8ad2d613cb72d44d45b92e29c4d4cb88712257c41b1e25ea79772562be9f85ba0e0c547c9e93516e53cc790727e6189faf618a2a48e9972ee55c3193515657c8f8d710e9d82dc2d8c126227462a0ea38c7)
(br 134
(k 5 21 0x52415a47c4d407763caf9a366cc08a94bc9f96e16e4b857d2f12e3e8c32d447d635544acd710e36c8b8c7)
(br 90
(k 7 24 0x2aa0ab14ea08c118a23c5da5e5dc9d8c34d4989370f625e2b44c87b2728e8db1522722722745684f12f2ecb18508ee36c28257a7e9a92b28e1f4948a2a6e09babe6aa62252b284a4558db25669c4b9471454dd552722651d2dc23e9baae2aa15653c468a92a2514bb9612ae9ba962624e49d854531272aa94b41c2728e84e92b272234d545c16e2bc8f91d20e9892925e254c48b1182544bd)
(k 8 32 0x47d17117146264a594915a51ca292b2aa9c94f2be4fc578a713911f0b595e658794745394f27e5b8b106294f2aa9c98211d45c638a72342bc9ea0e272548629392b21169e9aa256b09570af14253c988d52c215e838d712a2a48ba52043354db1450bab4a45ccb89eabe5fca389891f5f49f8c133a20e2d615241cb093f5145ad1f2964f44096e2aa26c9591729629cc31826a8694cb18e2ecd385b322584cba5e25e315390732726d942a08bd013d45d412d65b8af15547d3115a6444589713718a6594f1826246b835c8f98a2dc478d514e53c6da722be5dd4b1174ec5152913d01c4af4dc8b99629c458bb12b3045e88f2ea53c4693f474354315394bcab139025c579712ae57d372829e95623e8eaa20b5a3e156354339470ea978508d532c314c2a72057ca113210e3996e28ca38a94bc458c108731c6d95a17613959cab27e30c419ae2724ba824749585494e53d35)))))))
(br 105
(br 151
(br 160
(k 6 22 0x26a3142c9570875545849f92a274558c916d31c838aa96e1326b88589d9aae080d5554a514e2ec5aaba4ac8b93f2ea2dc9a96115625435c9d09d134890b7644314bd0a507d31505)
(br 139
(k 8 25 0xc8ad24c4589452e2624d2a7a53c3895933a1ae629630a73065bcba8b48c52eaae8bd2522d2a7963474b38989692ce35d611120ea6545a455c8708742c378c927a53cd50a72ac2fcbd0bd35c55d291734741466b98a14eb7865962868a4858a1a2ea5e85298a63842d4929e5c49896d0c505094a5bc608bf4f45383e9aa4c42fc5b8d742d6b0b732c35d831594ac5bd670a527ab088eac69b86090d039a165b8c905b8e66a8ab13221a448bd12a41c6296a3264ad511570c1a1a29c58a922d6518a7b1a5fc35d6127e58c2d46a8ab17a1f56f23a16223ac88c1ac20fa2ba7a5445245595112ab38ce9611126849907d41c196a880e28e9aea498a14e32c28c658b74f4c71612e265c8595d2a222431c5ea92244b396329505)
(br 167
(k 7 25 0x1693061ec8394928e4d4d195117e12cab99527a0f6324b48af5acbf83dab603e88966c8718a17a458b702594a6584397360c198378a54ec22d5731c2dcab10d26a524388bd2b25ac1f8c91692dc1a95b2a2274ca97f0961bc8e93d17ed59370bf0c54345a8c91121cc5293529255c4787d42c58c21a5ba16324a489d26e5452b)
(br 174
(k 8 25 0x57842d052dc5d89b14e0fa2c43463e95b14e23c399aa13a4383e90a4ec838d718c23a8289e15e0c114616a0fa1a544b72b24c49d8d759c0fa5b89893d354415071ae0c6428de20a1125b98e20a2926a9161452748291d1962a45889b0ea2d45795604d9074f47d13a224ba94916a2ec3a96723a5e81847d16e474458bd20e15e9e85e9ae674a49690591128294a20a2444e9712d6684be9a92da294ba8d50658fa4fc858ab13ad18751765243553107d4742848b11d2d4b388926416a4ea6a10e24623a6594a11e3f852a7621456d3f0cb41c2950b0871bc1bc304b88890de644a528c204a90a32f40a535c9bad61468599b1964ec86a6210e0962649d98e4d89f86f33626c868bd2ec204af07d20ab38b508f0ce5649e847a1a32ccd96707a1fc608bd13621cab06714632c5d8a92ce26c528ab354c5)
(k 8 23 0x12b27e4142044fcb715626c18d5743413c434949632a21f4b728e27e8e85288715648c306d593d2525b9472c6276524a89ab20ab394ec38868711361d45287d13a16a5f95208f1762942c4bf146538c91564a8414aa89513651c4388f15559ca4889142c393201f2dc26c612f4396a39161874fcb388b41c6b837891a3a638434b715e9a86498a0a34ac628cb10e26c4590721631c5ea6e08b31c2c46f2161ec4a8434ab23a2c43e8c71826488297e1494acb708113d2dc478c909e26c3e9aa0e24ac5095e26220a5c4be97e1748e89596e4d46393212b1cc8e87b1322ac4d8a515e13a474868c65a84596903a9166384597e2d49583d8a51f4aa8a8a0a1492753509913a13c2f8b5214658858ab2aa478429920812ad0d0bf1fc6a89b15e6289a9550c7435670d709d2645886115229431ca315e1324a89ea6e26c3d8ab2ce1125b84784c9ae2243a84f18a434b38c913631c7d2f56b)))))
(br 139
(br 95
(k 8 23 0x1aa0b626250951434a092310d4145d82f14e25c54850a6e1c4256869311064e8274d54f42849e8952fe48c4b9051522748723a12532c5b9312462629b9620912dc16420ca293d1f4a326e13a438988e2262919411625e8274b71466b8929310929ae2fa0a4c0975414a896128a4dcbd1255a428a8292a256a79411761d42629e925282184268751162045d8bd354494890d55245a8a12642822987d10628c3d98d0991d42c86f032952504bd1762d4c5)
(br 159
(k 8 26 0x12c1bc12a378b894e658d55cc5758b0c7274b18638a624aab818c8b0fc5082d51d14620c9d8a15a40c6538a317a15c9d8ab50432c4f4c52fe14e828d51429184b8318fa2f4146528de2744f06f1dc13d64c8b0c75ecbf86b12e0b69d9310e23f82e64596912e414632c6324e583330628c5a8bd41c18a528f612a15d25c6494a5d86585d8d52441f50507d50491860d6315632ca52dc58c254448990fa3d8a12762740ee51a3a1c46386314e1765b8c90b72ac564628bd2c258c4aa1a4c4d70a712e2acbd86598a9b90b)
(k 8 25 0x27a41448cb998a1325d89525614635c539921768689892b1765e851ace2d41629297d1762acba86b29259c4c4c718a434cb125246474458b517a29d070c93541ec35d2b58c1325188294e2844ec4a84dd6b3148286397a18aab82ba5620c22ca71571255fc9586f2eca50c13545a8338c52ac2563e8872462744948920a5448e8d72dc5bc82ace10a5f4bb8c71ae59c949312925749b91d2a216e82ac62fe12b2dc55a0a868fe1933565bcab8951626c53d25609d2849d97d1564ac5d8d520a3364a48e94e24a4489509525d0d17d6447041966aa7a9b94104399b4f49290d1761c45e89513a196a38aca1621a94892a560a54945a8a73062f45d8c715654494a821969bb3a196304a089d0fe20c2585d2d651c638418a499109622c4c8891062057d1451945087f1714149594a18e548184ab32431c691aa2825e8b51766284a56959d4f)))
(br 134
(k 5 13 0x4fc5f85b92b29e4c5590b71ae8e8d52e24d42dd292ce26a5596b)
(br 131
(k 8 26 0x575a332c871762d4cd95b2bc3f96711629cca9870f60628fe4f4494af2945b8ad85dade55ca38638712bc5754509b1125dc4c9472ae328c52f4152928b113a62c6388b0b7176224639ae54462a0a16f494495af15d314a88a147413a13a82ade53828462aba4c5710af09d2dcb529259c64a4604daf65445a94734e60c53a469b852cb390e47848c6447f2aac286f2a25b4b895d1425dc9ba822f69485dcb753c15e53cbf98a2f60bd48c988b52b231c5b95e4a4a09a32c62fea38c50acade478439160c2246372a39625944894111e4a46f062af6a7851d6f5252526e8584744e87517a5d4aea8e654b49711254f4a496f2b22545095526e3153f)
(br 107
(k 8 32 0x1051422f4b69612621dc9929201bcb118243923146638a716e0a38fa61498891146638b10d62ec918b710629ca508717e28c1ecb714e2ec7f0bd17e4a8ab08298e61cbe94b2622c4aa9690ce2745b85ed5748c18db71762acaf021d7b17eab8af0de3245598a0d7a162fedf9751931ecc596f2d2c28bb306314bd8304bf1765acd7a4630a52d63156d185f54752525020a5f8c56145d8a12e24a4ae96951c539551462ac3f9160bf0bf2dd252762ac53a562fe48c5baee2de2bcbf94b24624a51cb74f428292a6a2de4ec5094915b1462dd5d2d61ec5d8a59168e831418c6b2de51d6b16942c538ab17f5053714928a5bd670a592b2ba2ad232b256c4953b12513aa3826458a765ec529550bd3245d9311565bcb19591ec0fa48c5ba4aa08828a518a24aa0a6a22d3f)
(k 8 30 0x216ae8b50ea284554929aa55c958af28229c9a89518a27a142aa92507152462a4612929260c0ae9425ed6b27e274bf11661ca49291369189eb5e21ca39aa27a8e89eb3a21616e5e91d2e251c459454c4555410d510e3049491d2961cc5a98a9b84749f97e2545292e23a4f4aa94726a4943da9e1aa474ab10b23c28e57ace09917a2d66286283f9969f94b2b626d2314620a4c50b15b2dc315290c515d4f4575051364a49a85294e578aeafe2aaa0820a4cb362dc648bd36655c3597b2965aca08a71161bcb39612aa4fd4f0c522416e1bc478910c117f2ba47a16182e0889105524629350b129264444b0258452d3f51c3149fa825a429cad8c517e2244da461ac27e704bd14a28cab8b718a988b7b2a26a94955494c713f07b3145089290e18ea7862a524c4aa9670c74d46a85fd25324316a393142c1ed7b2562ad3b))))))
(br 99
(br 130
(br 98
(k 7 23 0x3294a14a5b8691262bc188368821d45f8a91465c42644751715d0590ea12cba955644b88cb15e13ca52b2508164a517e2a4498311465c47d037aaa1b44d87f11e634a585b12e20c5d8bf15e4a4a78693024d54117a27a45c574bd21a56420875102284d49491c450525)
(br 168
(k 6 20 0x4bc29d8b2b230ca49174f42b645cb717e14451a1a5ccc28aeaaa23a659610c393f29245d3d48c48d3710d59c4f4d726a2fe94941)
(br 82
(k 6 19 0x1324d88504322e4bc3587d2dc439a519635c5388f0db2bc4e88b07d05095e2a4588cb16e1645196f13aae89b09d23c35d2f1556345ea1620e0914950b14e474c90a125e49535)
(k 8 23 0x2ae2a50b06716f644852b20fa389410b15841f4c9494274a10b132c20c9183108628ca28af0bb23cb70e0967162508bf35e29c578a930a5546b94b2c69b86d85b17632cb182c46b90a9285495e5853d05197e1929b9160b710e6948588f2c292899142624b393715e4d892a6a1872dc9a88b0b727e35cb11021524381ae8594232c4d8a90d22449eac6132ba85486724c45cc90b722e07d1421265b93542c3f8711ae2bd0d0b726c1f4a928253c5386927a4ea5e06f4bc4594726a29c6188f0a916e25d874a416e2c84888595d2b217e388bb16e9293d1361a5910de0fa42c6512f2ba0fabdae22164582c4590e2515a90520b125e8589b10648c3297126ea482dca2831146bd90b1322745886f5841f5412f433a4d8a3a1a18606713a379a514f13c32c5d8731fc478af2dcc18bf14e50823c9b4942648103290a23c5792f2c51d))))
(br 100
(k 8 27 0xaa824d072e65fc29285963152296b6a3e276a784da7e1bc4fcc310b27e5b835d0b2ca5ac61afa92892a7a14a42c408912fa434b587120e5949e97116e60c50ad2047c43ada1825b93f49442d3b09b4f4b4a9621a618a589d0ce549652e260ca7a8e2aa5385bc2750b17692a2e147182478a91ae2fc5396729e5a5450ad21615242cbd10b2dc8394548c1165e89d11742d2f0a50e2a8820cad20e524a5a6e0988c1494408a128a4d92f13b30cc185ea6e25e4589794e11f25e4da46136a884d8a70a12a25d54f2d6568b5a2e8e84ed1d246554438214c1494b09512ce2aaa783aa5e9a823e53c7d0c11945f84126a0a910441c9b26a2245b91f13a568814943695125e28541)
(br 95
(k 8 21 0x48c09a98a8fa164ecabad60912fa4c85fcca8a32b28595a0d7264baa461629aa4a04354727448a9648c3a92618a18a929874fc302aa89d89d514588392da2452f08729613cb693f058a6a9289147448ca714b18aa78314ad1528b8ae89d2042d64bc918c10a15ec2891628caa8a921629c65a6e21a08b17d145470fe55d252524fcaa94f22e4bc554a903aa1613262a461469b82aa628ca9e8628715443151d2f41221522882b4c5104ac84c8ea1bc314a34941856111f32c1123152524cae95126a2042c8c1142a08db)
(br 134
(k 1 0 0x0)
(br 154
(k 5 16 0x2d662832d3f495232c621cb697f01bd63314438b123e584a499f14e5acb7a5e53c94947)
(br 133
(k 4 8 0x16e6284ea3e2b4bf93f17a24a2846f)
(br 80
(k 7 28 0x27e0da2b5370d297f5ecc48730de2645d88128a2469889eada15ab184f11e5289195e22ea784f53752c2642c6574cb15e31a6956d0ea0caa296509e9b8d297b2da2ed311371b44dc3290a16e3e89108b08b2ca2653708745cad0a9a92a78658af2c453d4b4745ecb69860b2ae229e6296e4e8274c511d2b4d99452de65d7509e9294dd5509b932388a704e9c12d252ca7adaa08a9)
(k 8 24 0xd62dc3a94522e6088126227e5198a1964489f91d2ae2445195a5444c4a914e2c426cc3153554a08db04c98a13a1161d4388911b62ec2dc9b25c5882c51d0c145c5395a328694a50f4274a904d84e96e8f8b498a2f6278bdade0cad785b13f29c47d894945743049f96f49461aaa05b96b1761768b8cb20e628db162244538c34f43baa21765acab8750b622c9d96513f5548e90713f1fcbd12516e314af0831615a4329470ee54cb28af2b616d4118916f3154525e91824a568bd16e0caa894525e918a216e0b8a7e4a4a88279514f4c51b629d370975542894111e2bc3152517a4bc6f))))))))
(br 93
(br 100
(k 7 20 0x43462861a2e2ac2a4d50de12f3145390e50430d7d23e21430c9723a18a53ca08a754421a4b96a06d314a5055087314bd0c311e4d84350511d21a494bd10d5fc9e8928e2282a783994227e19c2849b15628c3998a12b1174bd0d18a2d44294135449483917304b709197e4bd35)
(br 177
(k 7 26 0x13d27e17e08915a585414d43b9533125145e90d0a121a8289a87f18a5a88694e20aa891d1594f416d070d536d2f15d2a29885ba9627e928a090524a26243454d252ac2ad871412a43887f086a0a1c43f9551bc5049714128441569092956a58a735c2da9286b2ce4145089f94f2f4a496f21a474315512624bc38a2e2965dd1f)
(br 159
(k 7 22 0x5f4628af0c55a44885582946548c8f882ad2156a5852942246aa892a8241c14e414838bf162354b492516c549412aa3d84952365cb6886853aaa4c4b98a132e474b69411aa3152f08282da466ba6add82bdbb26c414db03298a5b8b5)
(k 8 28 0x8b9470b70a2504529452da4d41451d21a3545e82f45686f1163044b9892a24742b8c50f629c9aa4636c8307f0af41c2d85ba8e36c9585ba2e47445935415a505b8608af47c505170de20aa8b4a5b49a8a72ac16e8f88b14e5a8bd91e2a251ca5ade18a4349e9510b721a554ba88b05b2a462941414b686f23a4d52f29e26a5bc558d72965f868cab93b2b624aa986f2de918ab91630c08b48d1f2ac6d8a292359c47d4729e29c17a0ceab8ab49448d450c55bcb68d52a24348ea2e1aa288bda6a26c50472cbf4bc08b3144d91d2a24ba0e18a0fe4bc8394117a2dc43557162a894b0c098a928504c52fc27a978832a45ec9b1474d50521c30c0da6284d85ba4a328a148c0ca56952276b68558971461dc8b97b5442845f8a21364a83155314252c8392b2b655ca792f4f44bd3511f43471))))
(br 87
(br 159
(br 155
(k 6 17 0x25647418691a7a56430d830b28ae1bd0b17d0b75746297103559448d3d34e54ca590714627a8ea0a256538a990b53c0a34ad55504544db)
(k 8 26 0x17d15d0bd314c594b2f61525ed251254ac2fd230c52f62ac6b88a18a61a0a14e156388b11864756904ca465685594a2465b8b69aa0c516e9296d2d24bd631232c65b45b94207124a5b4658b7256314528d57454f0bdac654491882a5e30cb505f85b95358c8fa4aa08b18d714253cae90d23e30c9d9231634153509590d162a882da6a284528a89560fc4d8d513530c8385a8a10de3549e97b18625cb70c316e3549789b5a451c47cc31472fc3b95d25e4f56d12b20e494a79310815049785f96a6293a2ba0c521a978832e65949e97b26225e6bac652c4b957276256c3882a0e2761786b8b2ac641c5b8d52ae9286ba4653c4ed1f186aa85f9b629651c65c5b855a5e9a98717a17e6a97118755ca98aa96113a2f5232ca0ce2fc5554110630ca7897414294504b72e253c619652469588fa6241d0b))
(br 183
(k 8 31 0xde17a16a5750b1894f4a88ad1552a226c9305acaa95964d2b2a2379af10e5ed372ce29c47d4f0aca3e6185e8ab35c30c97085a5e86869d0b52c35caca4a1694dd6513712f5b4bda3a1ae9d8aaaa60bf4c48689ba3a13292a8e0c1a4a8586310e5c4a38a925e5445695927a26e8ea0e23e35d3508713230c9e9611626fc5e9673664744d86f0c527a61c8e9671868f88586f18a47cb50c551c2d5891560c34f4a108f90b4dcd50ae9aa51c838c115a62468d310a92644f5712a659c5391d4bc41cab94726e254ba96530a584aa8bd5445853548c1232fcae8a715251d3723a132244918bd0a15549e858aa21aa538cb4bc21cc30c5494a7845858a4a2f48ea0e26e48c9d94727a17e2f4868b54bd610d7196a586b865a8e9aa0a0bf354ae94f12e414db)
(br 171
(br 133
(k 8 27 0xdb8aa98ac690d4bc588990bd16a82855ac26bc28cb71865049294720e5cc6bc832962aa48d1f0d75fc62c414a10871325249292b1aa2f4611af0d42845134e0d548c4589947c2dc3546120e5a85b90728c3545721abd8869472aa52c609071865049291f2c24dd6909295547ca09050aa88b17a6aa5e0faa289510d17a6b89799641c770c312522c514b728e18a6b892ad21dc9589d15a4349704797a2ac568b7125314a4882a1a32c524b526e284958d554c4bcdb)
(k 8 23 0xbd1aebda4a24635c92a0a24a6088299616e2f49298607d2dcd50ab5b422ca8a8e4349d8a08a897e316438c1196144918d54bc23e141354cb9495ac9796d0b22b4a99472b626453d2b21a5b8bf1ae5081232d63595324a4188f19651c2c95b15b4ac554ad12f434b71164ec5f96a14741430d5141c4bc4c453d2f1ae1169197e1425b85f92352c30ca793b25c4f4989561ae4eca792f17a2ac508ad13a54d4121a1565045fa4a116a3845898a4a5eca38a5a822742ad6721a8f892985126544ad93715a5b4a793d17a0fa9493141c19caa86d17e2b4869250ea47cb5314434db))
(br 165
(k 8 27 0x9d8771520ee5b88b0c51526188747c61d472b62da8586aa520c34dd3d2ca16d2acd7a4a29ea29530b524a83842c2dd2528e5449148c16a3149b93d47ca896511f4a4a2861a3a54c9197e18a4942ad0b16e6b84ec9716d51c4ed6716753c498b72a6869350c51ae35461a0a2aa0fe2d45ad372ce2528e8558622fc4954721a8f85b8bf53c21d3b03d15a26cb38b726428e459ae1ae8289baa609b16516a24d0b1525244c94f0de928c541cbd047cbd96a23e4b8c517e56c265474945ecd715620ea99652e259c5093520aa092b)
(k 8 29 0x828a08378911252f45ba0a56c2525a9055149ea0e16eb593510b2fc5549a9051051ae564ad94743426a304a8aaacd86b8aa8de3b88284390b3542bab396a2c42d482a1a50860d5554c2ce508a98de35c5e81d98a5b85fa7a9782742aa4598a20a868b396a18a9e9534bcab15314f4157b12f4742b697a620ad26216e628b6a6a35ca8a5e2fc9e92514e65c419af12e958b388e83ea8a57451c5eace17aa98b53143b87120a2a41562f4c509b24c438d51522c5891a5136264538771524153d062ad64ad970975ec142948c532e60cd189313a2245482a5051f4b28b529266c6bd310ee59ca295914520aa38bd9534742d4b6a5e16b3361855534665c4a553504b710517d555514dc5543549785655568cc19515ac5ad6921a4d4a7813ace2aa438a7a164951f14121a4acdb)))))
(br 159
(br 63
(br 77
(k 2 3 0x196978db)
(br 107
(k 6 19 0x26a12612cbf05b25c5392b14622caa8635dc3d891a2e0f6df88bac60652743596e11652d3711d27a45ca10bf1164ec64c42a2e28c1844593b126284a50b729c16e3293b17a314184a530c1ecbb92e16d05)
(br 154
(k 4 7 0x97ac65b8a70bf42cdd871)
(br 97
(k 7 17 0x8b92b0971ec2b29587b41452d1f11622e2d44595b04e1dc2b871216354338b609ea564745ea6e3785395616a6588b91e1170ab5f426e62aae4344790b264ac852c4b10542caa93723a5b8628de0b23d85a9962162ac868c5354bf)
(k 8 33 0x11203d2f448cd5282488869821172825b8714945945ea3a17a3542ad230be584aa92f37656c2d86b2964aca09252a64ec458951528285f92e1125181b4ab0d517a2043096e6286096a1632b4a885121a4bc3b8971821d44a89932c22e5b92f0b732d070d512323e4bc8b9372824149114625c2dc4c9821aa6589598a22c838b51a42ac6a8b518a32c5b8828e224c5191e23a59c989552824ac9293b0b72a48686aa0a20a8394e1522f45442584f52b2ba54c98a6e5b92f20e56c1bc5b09322c2fc91a7624a658a5a1a1962469b9aa15226e5044e9632dd1f04c8932fc5b85b9468b8fa25e41cdb10502ba9b87b2c2204be93b25e6aaaa2dc25eae961414bf0988b55548697a256a780da9baaa658bf86111e2f4ab0a4a1a8b882aae07d414970d5294839411b63050b)))))
(br 69
(br 77
(k 3 7 0x4749293519248c978db)
(k 8 27 0x152618a719260cbb9232160c324a434b18828e21a4494a093720a5492e12e3789114607d2a42a50521a4c48e8a529c3126295115a4dc488bd1aa28cab10542d171b618a0bd314c307d0c3216339170aa18a828470ee6a8a7019d231825b498a6e2643d88f08e1dc58922262314a90c32562a50d12321a8f88589eb12a38648c50c930c49a4a0373143152512218a568932163885e8a59868e86a9b613742c8291717a474658de10548c4146287d47430d2b2620ad4f5371b642c4dd55282a897e1521512ba829550c9354bf23a314314aa96a2ba918aaa8241c29ca54bc1961dcbf21617ea39bf0ae2b4519a725e9a8929350c326a5c4bf14b5442f54114226a2f50513520a2f4558f6256df89a8c94bc1929a9821412a51726e0ab26a51d5129624aa089b98615a2b90714128c4dd7115d26e988c10990e24f49b89d07b28c204c912630ca1092aa60c6619371825c48290737e1ec97314d7))
(br 75
(br 130
(k 7 23 0x27a5b9861812b2bd9712fc1172dcb88a928452b1225430c8513b41c2a46b0d218a5186194e16e488a49612aa4dc5baa2246a58a88b723a558388c324a2c4539ae36c1929b8bf12a41c504c521a8588393b2464d84945bd0d35d35)
(k 8 28 0x569654f4574d719255d232da16e30c2f8831ae9b89b1c541c5f94b2761569594f3022d4c52c24c45382b4bf052aee15748ca917719460d530f6296a385135c3145296e18a838648c545c2d26494b26a2fcb196a20e4da4a14b3142fc6188927a5c49b8991426fcae9ae4c43247d14e2443249b0991565b8388b720e2466baa213715a0dab6877146654ba95114a2fc929968ba3a0fa26c5285f9072d46b8294a91565944e8c10b223d1711f28414a32456a4a5640c29286e628a38b714236c4dac61ae9595d2a24dd41054c3e8b60fa2d4c49922dc48a4a2469e8db0ab16a61848c2acc94943a95127a36c5b8990b72d45394a2a69baaa18a858658a5a761524990b2ba2965a86f1512ac2aca70c145c2448b96e26d0d))
(k 8 23 0x2ce4d46286f0c555419292a8257423a8ba6e2f46582dcc929c4dc7108e92529c9b1372642b47d02e68b94124a5b9ae24a6285491e29c5ec16ca72f42b69793615323a55a6e12f2dd2b0d74d5050a0917414868ad42c25e27a5ba0a2c62dd550c12042dd1d01b8926485e8910bc3255112514e2f49d048a2e9b8ae81f45eaba4344aaaa858859960b742c548750f64ec5089510d276a391d1473142dc930d75f4990a71964ec8b92529247c988ad156324628559ae42c711254d4bf05fa4a4acd393b0c917e5053514141c2dd311254145c4c51362848f95126e42d4b06a97e2aa144b70bf4143a8b11263244c8a512f41c1525b83f2aa1d40c86f2ee32c9582f23e2646488f27616c2a49b4946285ba6a2acb5))))
(br 167
(k 7 27 0x42c1824acb702fc8b11f30d692962dc42d2b0b493a8284eaba282a29872aa2569baae21aba95111f0c945d3d08fa5222c4151721a5044dac622e494a717b47455c24aab8c222e9e93b2aa5444f4a126e59cb79631364745ba0e4b8db26a54ca392f)
(br 81
(br 177
(k 8 22 0x18a5b8314b70b74f456a5e10e42c4f52b2844ac5f10767c9294714747c2d4c912a0d54dc5e94120a324928ab21a254658ee07f2dc970828de4dd6f0bd22c2ba6293723e4c4a39730c54748395107f4142a24bade19286a2e0fe11f2163f9072565b94152c5ac8689aa0a21cad9732822845685493d47c20a97aba25c2947f07f25e5b8628fa18a6082ad1f494494b135c5546a95321a494cb97b1555449a8d710625ca094e0833142ac5e93d15c3e94701f4a910c7b0bd5ec31459102062d05544712da498388de0cea2e5e8ab1172d225d0d262858498628e642c408fe07d434b69512924f42f5552620fa9b8549ae4741ec3798a18abe8b526451c245172e619ca0849a6e29cab9aa13722c488a925650485a9618a4ac4ad492da4c45583d8c54f4928bba3a18a2aa9892516a2745597a17a5485ea965b8628b79555acae99b1961bc5a8d529625c8e8a724a9a8a385e9162dc35cab22e32c9b97b47cbf)
(k 8 29 0x12e11d2d4558fe4156b36e5b88b34e61ca084b1261bca999b2ee23a5145a8a90e65449e8ab15335c869252fc9a93b0c514542c47cb72ea4149da8e11d51ca986f2f64ecca93524a47d6f05e85e9325046b96eb386486f26e4388f91e08f0b11823250b2ceb793716e5050725621a5446597d2da152569412ba2643e8b114a2d424cbd0d71fc35c9d1aa09295520a1f4508976ac4ad87141544d716a14a8b86b91f1cc2b98a1ae1b335cab12e5453709702098a354658bd504870bf12f22ea88d71aa5385584c8d52fc648a717a6089b8c519251c4189710545c608559aa52c5dd7f07d5045fc628bd14b434b51170c147d250488812742047d32e26ebd8a917a17a388559555443d8972fcb70aa8d517a1568699f10625ca597b2a6494a883e91f5fcb72de22d0b0628fe4eca38c916f10542d2541d57))
(br 151
(k 1 0 0x0)
(br 83
(k 4 7 0x10509d49491a2e35c60937)
(br 75
(br 131
(k 5 16 0xa55042b4cb1422d48b98a24a618b106f42c32ca90a526c45d9f1b62dc5bd1d)
(k 8 32 0x21c5ac2648597112221c5489523e4ec318c351cbf10a15142c8f12550447c6f0c52165284348e97e1bc9d96906f47d6f0992d422c619415dc1ac7f0a38c3314858534dc505670c92ac4d8cb13d282156928c3252594488cba1661c4dd512ee0c6a384f2c654ca28bf2dc958b78b541413b2fc8b893156928c3048ca513b274b18c919722c478bf9561568f9ae15617e91a2e116a380560ecbf2646487b1566198a1323049190d624324568a094b2aa5ed1f2ba48c86a1654426418a4ca2e5bc24a45dab42ca8a0a20a1263152515a58c529470e6544869551525a8db0b490b2ba59c618ab47c829632e65bca8923296554a287f32c32c2b4bf96f10e1ac6590b23e2acc54dc5149588f93d2c65a4aa94b1569289ea6e32c8684956942c4f55105f93a1fca890b0c220c4ad3741406349462a3e2ac85891063554a093718659c9595309e514828ce36c54485a8e5baae2762a6295251255bd35))
(k 7 28 0x17ea98c30c54a4a0843861aae858a123a304d720a2d416b61c42963182aa95328a4748296f2ee9b8b5aa210e4dc5719326e30ca09872a65dc438de0c497e6b8494649ae314b49412ca514ab8a51628586b9422146a93711f3042fd5116a4154709918623a9b8270de42c42cd514a0fa5a90511e5448f8571fc5ed231254d44943f04732c4d907))))))))))))))))
(br 131
(br 147
(br 109
(k 1 0 0x0)
(br 145
(br 111
(k 5 17 0x58425a6184a8ce2bc59a7a2245389cab260c2624197a1063c8bd90b276274a98b32b42f54b0bb31c6a91d)
(br 134
(br 151
(k 7 25 0x2bcc1514968852f429611a9997a694ae8e116e2a434d7f08d17a4c89e98a27ac88698c525a2dd5b35c3f86990e284136a2a3a18a2845987716e53cbb145176538538b72d42345a95a0a716e4d8bb1221d44399216e18c998bd1324c414e31976384d511d12235c3787b216216698ad19256cc7)
(br 87
(k 8 25 0x35cc505b8c52b2a28609c220c18a4992d122264bd1e452c7508d12e284419ad0aa35cac8b718c4744888359c3047092d2b2266b08b32a23144c8a725461848875067255810c12ca314ad0d70ea29c4191d35a1324a9811425885e9aa28a0308c65e8a132263cab9512625943aa6659c4ccbc89710e4c8139865745984a95a08d5fc9896f08a63c598d335430cc516e53cbb0b118634cc28b70832f44b49891a12a29c5bb0612a4f44d89911a5745b92d35c3224c53d355290568f20f24184d2522c4b5)
(br 63
(k 6 19 0x2dc16e6b8c70f21f4bc835b2a3048d12623a648428c91826543788d1321acad0ea13217c4398a29e1764392a15a7084c85d8d6176438538f23144f4c92f429c4a83ea9e4c4598e135426cb5)
(br 93
(k 1 0 0x0)
(br 100
(k 5 13 0x1ae2541615949899513cc0a9e184604c30a589e5a82798a0be8e997)
(k 8 24 0x5689647431c4388e96659c6a8c516a18609e4896e0f6d188e8a2922ad95311d15a1e4da9a325d4f09914ec885e88594b2a668cada9e314c885e09e21c6a8b534656c6708ea9e3a8a985f1861dc5a82b54f25c2c4b720c1ec2dd4f35c3842f8a10c61e4468bd0ee29cb78930a72b44c8d518a34c5a92a0598439a629c4f16e35d4f3461dc29d7b2ce18d7f0b516e15a4742f4a72b65fcd1a9e54c2dcc70a718c3f32e0a79666b8474b30d35242f8c70c756c4a87731e15a34c2c8671362445c54529c6a8b51e4a984c8c397129cbc8c61ae1cc830aeb0a4759105b8b12a25f4569ae4c4538a5922354c78b523a645811510ca5fc6294506e13430ead8bcabe57461a3a54c5458116a11a24c6a89918a2d4a98c3254564755bc4cd970b29952fe9e8c52ee4ecb99331aa322ad9bb16a54ca8a520639ae588870d72dc468c297a15a628b2a3a1862dd7f02554f35cd31333542b4b559c6f))))))
(br 176
(k 6 21 0x1ae1929c84d2e217a3894111a4bc9da7a2743a8bb09997a294a08c3254c285d85d9391c22f53d2d25042bd290bb234c78d5139324af98a1424e4891395242ec6b8a111231531062a42a78b5)
(br 158
(br 98
(k 7 17 0xbb5142a94132238415e2ec714749c85795f29e564bc941272384c88be2b6272c89c1142504bc94a179474568af1920b34742f4a52be5fca08f24ed370c79671aea79592f20faae8c3276384a0895176d6835d871822546989d95b1ae579391860765da522722ec34c3b0f263c2ec714bc5ed31)
(br 106
(k 6 11 0x6f0953245b8b38b34a42b45d92e3842ec56a421763b8388af9929889089096e324978c312a3e85783ea524cc9d8e118230ca1)
(br 148
(k 6 15 0x29e29c2947d1451c21f4b29410c128a48838a720831bc4d8992be1223f8b318e4e4a52f420c85037a9e698a7a62106654a1)
(k 8 26 0x3181fc4dabe4dc5b95a50ca71a608729d4f06094aa294b06494f47461ab60a71323245b8b3294b2a9207f0de568529861dc1f4c71ae4184e814e9695a514a51342824dc9988314e3844c9ad152484ad23404b8fa4e8c94747103e99235d3111d2ec29c9516516528a3f85947d145484a09491224b4988d71e44e8379a61691f44d0d30fe20ca508d2ec4cca78bb2be2c41493052d504708c3254bd1a5187053b4a2eca54b45b8850e15144e861ca79911ae524359671662eca547498a5e16e07d4745e94e34c2a89510a17a4c8318ad0932945d8951fc12eaf8d70bd34c6f04b8fa18e5689512621d4f07d12a978be0de12a12a968ad07092a3c89cb0a12a2684a94a07120d312f42b4c712d2745e4528bb0e28e8699312964ec538c323a5985b91d28a4b95e17914553c29e969411664cc4c9372b498939294294c918614e5d8950c3274a1))))
(k 8 28 0x284a5829d2d2b49b94328a15a0e39425387511a53c6b96517a54cb39432968eab234a14e568bd1a62844c8714bc3b2b2850a8a112978c914a4e86194530a595392662ba14f30c648812a22ec710be23a9b8a7a96384609333140f28e8c11f44745785994a4e45893711d29c618e10fa296c28bd2d460c56d4f16a5bcb29911324cc951674a417a569831864a4539771675cca985692953c2f55d0ba50cc296f26e2649c8b55042a24a44884a94216aa589695e25ea0a92594d50694c294a6444e94e284a18c30e259c6a8851912b2b286b0d56d4564cf94f30a1c44c8852caa48b505a95a3543e93310a2654b26e31497a6214325e5143054f2524c47098a18516e4a49898a9b8ad05d98a56cbd12a3546488314e5f521)))))
(br 133
(br 134
(br 100
(k 7 28 0x2c40c1939142af9622e22cd5930c4d91e17cbf8618b1ab26051f0b155ca9858a9e4c42c53f2ba091564790e992ea585b1251222f4a302b8fa1bcd313f12223c26c7d1fc26c2583f1262f52f13127234c1f93f25a494b295914613a4896e0a4abe5645859912f5a52516e1940c65892f4e44bd790a612f2b45baba234494c50c212a59cac9866b85684e96230c2e9573025a49c8928cf95a14d592f259cc197117a4fc2f44487315a518928aa234c7)
(k 8 29 0x1c212615eac96d1360de4b9611be534a284b4951666b9851022b2b28ac94529e534b489b30627454a4a12a4298611a4c8790e128c2052f15a1aea58d092d2f415e204af95726237ca8a5a25a548bd25e52c599aa0c30c3644a592f2ae59d2d10a1ec5994d11a2b43a85797a2646a96a1592bc978a32621ec508d513257c3849711e26c438c331417a968c31426382752d17a16a568991ae5b8978a98b494b2a66b9652be92847946644534532ce2725a8598d70ea53c6f05e9267080de6ba8a5fc5a91a29e384968a115221c5f5390ee4fc5188f15e0931f47097a2445a92a16a2dc7090209532e5888130a5949f88f10624c35cb896eac8534b71aeae8c50b7354d3))
(br 146
(br 100
(k 8 23 0x1bc972cc2b459abe2741f8bd32e0fa638638c612e6a93634c24c4d99912f4b44e8c10d356428d9b12e1e40b45e856946174c886f14162c2998e0c11fc478c610a56c9893925e5244d94f12220ca99370ee24c6989512e5894a0f2136979392425b815a1c9bf1e43887710224c488a913925a5a4a48d2a965881f92a25e1266397a13662849aae18c0f24bcad32a594a994f15f4e44e4b194b1a652862b322bac18528ad254b4ab22c25058b0ad17a9085299514c484b735c12e564a50b619c639913320954b4d51ae314ae85aa422dcc3)
(br 107
(k 7 28 0x63a5e19ccf9910e225e4a89130e2144e92d2d257c34d4b1621cc18c479061fc0e62bc2f85704e6989525a61c4bc5b0d318c54c830ee2dc9d92614a254b30c71c257c5993b29a2dd5902949334c3f8831664845b96925a4ec6f18626c0de5294f31e30ca69a72422a44ecaf94b1a66344988529e5883f1664b82b23792e63c4d9413061e42585704e24c5e9531662dc979212b453481)
(k 8 24 0x4b42765698e2f41387714b34ca795318ab18a596a14b1aa569612d22d42b4a36344c463b3e31a54d21054c5ba8215ea694925a5fc1dd1f29e2c44c4c32b24ec5681daf6b182c47d2421c45691f634278631be23c830bd1865cc384318b117a17a69a425ec63861abe5a42d458b2216a5b851a6e01e059946698b50a32dc6186360c1d8932942d2c1b3e5dc0b125d5f28216269a5a05760c43a761912c24dc6189d0ee21cc294129e4b9b71662ba629532425a45b89b98524219cd3565390b32fa5a4af8930ee23c5b92d1a631d2f)))
(k 8 35 0xa59aa5646984897a3242e87916228cbc8831ae5044a8a505c4af8b309a2dc5287329a26c2946494d59c2948930c468c71a6a4861a6220c294a30a55e4978bd0c22c42da6488112a2c42bc830ad6a42b43ca621944c4a108f30c5296a16a14234c3788711e5048361425c6492f2b62c4698a11862da304268b12d44a8fa0fa15a0511bcb2ada34c5088329a4c5410a62c4309ae1426fa5a0c33545252d3665f4ac98d14a2d5450588c314221c6b97112237d2d12d614d293b2a659416a5045ea5a5694f0df05e94a2d46b9712926455f29a53ca992f4c4429454e4b081524aa522da9c94b2fe58c648ad3142822849f95915e354d30b72d44697d3225fcb18831922b521)))
(br 97
(br 100
(br 144
(k 3 5 0x26e9e858d414948e95b)
(br 88
(k 7 18 0xfa18e1364ec1f4674941493704346320c4389b46c4b45a8d71349d15f25c388a103d8c64fcb996926e1c44b49b2542545a91b47c23a328954f40fa9290a21a5649888523a5d89e98d1314b42924955f2a2304b984725a8e89b16a2eca5)
(k 8 28 0x1311494b54d276262a09390b759446c9d966276c08319311712625846097718e5a51b2a24cca1886a760712553910d65c21d41063594428282274a895256c3986721c378d704d2dcc556419c1ec20d1b2548f058d5f2864ed1f0acad28695d2ca60c4294f0952a253cc52ec25c4d91b1761546286d2942b66292547447421c9b4dc3541f424a968295412664dca19226a885143474c09512e2ac93118a5847908692a21a8d8af94a0bb254c52e64dcbc951282574a993124a4753f09fb061662953b29e11e13c47459a7664ccd98317b58c9884b98212c14ab197623a1764ba7e23a5445487125a434c757c21c2ec2ec96a3e214339aa3142795b11e2946391d26c125354c111d1aac89612e24c47906f18e18a9da6e1364b43193729e0c14ec52abea089694f13b5054316f23e505334f425cb5)))
(br 169
(k 5 16 0x26cb5494628d528a1374fc6f96f2929c9732be1422583151d56c3587b14559c6b90d)
(br 90
(k 5 9 0xfaa694127696858939176505251aa0832c50d08db064ec278b311e59d1d)
(k 8 29 0x9115e46c948b714a13f2453b58cbe99f10d0af27e23ca189b25d8304b922514aface13d244314970a226c8d9772ceb884f44b89b92ab193916e2944d90626e5c45e9692c44941bc5791f58cb38672e25144ecd5286968294971634ec258670ea46c6284197a3c853c4fd3b58c62ab604d8a5564498a90b65ccb894113b14a24cb494f66ca69294b4428c52864ccad8b317a2dcc19ae12a1aa8f90d11e5d860c594a688528a15f2769689b3555930a4dc685292f210e9892226e5284b53b236a084fd373142c68689da5a4183549b9591c21d44e896a764c4a29223c8a4862a826b831a9d95f14a4a8268a7504bb0bb2ca1f4c797d2e2614ab981292514539692ee5e44c9612622149b94d16e35c529292c4a113b0a12bc60c4b92534e63cb98af4fc2952d0a51ec564bb28607930623cb4a924ec4394546c2956721a2f51d0c524a35ca286f1065f42bcbd1aa2ed21))))
(br 91
(br 151
(k 8 32 0x24a0a723426c23cbb14a5aa5a13637856a3a4cca985d817a969431520dc5196a5442ec990fe1bc6aa7e27e5293329e05da7e2f4b5142a082b4c187f4fc4f0e60ec598c72a618d4b08e8d552c5392d1f456c5d8c118a494870d50bb2b4448bd2a652cb6853a1a4cc4c93110a4949114921a214a993318a9c853c8d2826b8a6821c7727e13c29c9b2a62ccd506a9362287b09b14610e5d8b30fe5e86a8a10d526c550c72961ecad0ad35c2f456a3a24a09d494a78bd142a583052523a28c50ab62ec9c90a24a58c1ec6f2662f49f843a820fa3f84949b2ecc501cc4f1760bb52caf89317c4fd432661ec1ed530a30a2379365a9922621ae9289f8bb52c2244b09108f2ec7b14b0bb2256304e97a1aa549920713545d9424e42bc5d96a21a11e928a7a7a13a3883b2c61aca28bb47408f2945b0be6ac4987310e68c54c5d9aa5142598f29c2944891d2ccd3)
(br 187
(k 8 20 0x2665046a866cada422a62b54b0275ec505671625a89b91d21a29c484b52d260ca19530b52ecc58b32f646d6f04797a4c4bf8a9292284868ad0c631c5d93d20c4dc9114b2823148d84854d3542c6af97b1a35fc8d84d98e3141fcb34944dd5307d21a2cc1e56518a54ca1a3a2424758109b4cc26cb5058abe544574b48b51aa3c97326650ca083b9670fa54c9989b21c2ceaf94118e8d85da424788d8bb63cc908f0ac94e86899976264355410bb1ac4351b16a1764dca591b4742245251d294d306aa824942f68dabe2bc5286a96a4a42ed1d0a354d1f)
(br 169
(k 8 26 0x4749b88e860a4a5245789ba9e4ccae8d556c988ac8af2e623c528d55ec4c89fa9a4a426c50a425144849ba8257c4cca0ace05ea429294521a34c4fd1d14a5a8474508c94844b9416ac4fc26e648acb365046a90d10e4d87f0adb363d89fae657c6989613603255f4fcd798f23ec18af0af34ca362c3243e885092a6e4e94514a09e6983f11e31c568af2c413766c9b2e657c5896728a62c868831a6358a082c42c4d309125c52a7e12e4783495a0974fd1f16531c26e28cc91fc4c4870bd0c621c6a8c537e47c5695e928a691a28432428ca4941144908791062942bcbd2d424a6b89b242314489372644349f9795c42d4b29254744953315f5154b)
(br 141
(k 7 21 0xc908723c31d4f2e2ac8929362ec28c6115210e568564bd3225e4b290627e1255eca2941564a714a21a10e6a91d2525148d14129e5145657b2844b44fd2514f27e8e88752c474991cb1832825143792928cb509112d4745489c98d2e24b50d05699229d59151514949620a11e48f92913223c0d8731aa0d318c870bd28c18cb118a2b24d8333a64dc528132cc2c42c4b525225a508870a78de6989929618d67)
(br 177
(k 7 19 0x6f13d4fc8f812da311a26c528a116a1594c53f29e47cbb13f1ac25a1925e93f0ec27a98a9a4dc5089916a1aca7af615a354699374a416a649510a12ec4fcd325a8e82ec7726e53c6096209b60c9e91d29206cd18355a32824f43996525a3b94f52c12292892a3a24a9685691d2944c8c519b4dc494d31712c4c707f0791bc5389914a4a4a09371a625cb3)
(k 8 25 0x4f4868d50c129a30a4355949461cbd8bda4a968bd91a23a9488e929272295910cda4a9b8354c953c24a4e8bd129294ca8a313d10a65451a1a5e4628bb31c24a8e93209b534b504796a4344b47d59c2a221c2d81cc638854941d88d2822cc6a922648610872a4358a50c935c0e6648b126c35a9291d2e20cc3e9461062446b85f14610659c6b0b353c6a9a61aa1831a49b16230486892a3a214504a528a14a21c910d51842b46b18a34c4743325c5ec9f892892a7e4487128a2149e8c50c54745688d2625d80d55fcc2a5aa086a8fa514b297932231413d5b17650852892a8272c468913362b46290d2644c42592d15a60c282c1a7e1cc60d7b2d54b))))))
(br 151
(br 55
(br 100
(k 8 23 0xc72ce56cc391d11228456d492a634cb99612620c129a1ec6398b5a4584c88c10e6162204c72baaf92116958c9885692153c9e9411662c654cae8968c757c1c5690c770c23c31ca74fc56496a1a35ccb89693f56d3b03894629c6994f15b0e4c5ae6928254acad2182568b4a922842b53d2e2604a89392425053304345689528c21a6449b07614c638b334c2cc730b31fc4089fa3a92a960d713b2cd251a64c45089521413a568b303f966a58698ea244d503e8591aa14a5e9362da5186aa620fe3d8518671022548f0ad0f628c2f8d34744ecb313b1cc2554b09b59c29c772d423c2f86709a0824a8810e22840e25195a1b44284ec4b1cc2f451ab61a649835d5b0ce3d8a0a7e1dc1f4a094f09e59ccd9ab2b62747f09b2d4c5)
(k 8 25 0x25a2b22769694b2665e8992c625a5292126221428cc514128428250a7254c304629660b6a5a5c4a59825a85e92d47457cc688725a1c2628d749415ea596328a4f44383aa5a2946084d942314d505088e94e5289113a24c1d94d0e2264868bd2662149298e0b4aa65cd9b0bd0b14355b0bd4749682f4b09ae9284d92214a4953f06291d66cb093d25a434d984311d18a0ec931534fc2944b0e60a309e5049693d2e64cd9b35635982163494a284f25a254ad93352c0a354c5897366c9693363c318628a087126c9f8a324a21c4089918f244d984a8c6294315390965780a4a51622bc258388b628cc70c1136538949512de19c9e92d3663143d9cb2cc1ec5389505255b4e49b18a2ccb50bd354d3))
(br 61
(k 8 29 0x5b434c17a69a729e97924218a989490d31362ed0d1412b45385150d14a9685d89525a40857cd306994aad8bb2768e818e5e92d0e61624d9ae60c339332e621c2c51d16662c9d8599760bb34d410ee1fc408a715a9283e83e856cd3294c71422b41998716613f49462b1615c4947f12527e2285f0ce1dc4948512a16631c13ca53166b84945498e2d82952512a4743385f21ab980fa5ea4a2a45886715a2cc3b87f30e498308a528c4cc2388f0b656c57c3e8b325a504d798b2762742387f26c5690e0874949891d1222c45089511e5d85d8a624a2c22d94e64829d5b0a71fc988c515a21404f242cd9a609e9c8ad0965fcb193619c3b895146384b5)
(br 73
(br 105
(k 8 28 0x17a294488a1152264bb84a90a17a4385282d99221c4c84956935c399a303891eb389126c2d4528990bca08570d70e60bd1ac1f94125a524608470e62d48f19256c43a960b6324628358d729a544ac8c952c4954128a3545f09c8b55a49694d04652cb384785e08f1aa5e88111c23c578d51923087328215c2b14b2b61d4429411923049f85f1aa1d80fc438571822c44caa65382bd4b05e27e6b8962f2494a0929286c7823c5a9390b619c8eaa62bc5398f282d580b166cc894f1122552514e4a41583b15e16d532fe05e9f8a5ae62a6db82c86491d3660bc398a523c54ca72d44958f03090e2044487930e1a4db9670be1ccd597315e3394117350c29c9c8af2964fc4b1251d44f13924a29c6b8c624a23a528c90a5a4a0fa5043892911e2449b1325e82949b314c7)
(k 7 20 0x568a58a596717a5792d2d44b53914a24426c5199216a6281e4a514e5cc988af12210a44871272264ca8c528a63811caf15326c488c50ee31c6b1252964b4a096708e2b44a8d50ee1f44d90e28229c2d8b52842b42d85289293617a314af2e64e48f03321c338238d62440c43b0871c4508a718e59817a9287329a254a894f52cb999518a27e2f93d11a2bca289285b0a5a4a638472e6282a2a5a264d7))
(k 8 26 0x9e90d2ec265390a74b43e886a620bb09a5995b314306628d513a4b4868a314e16cd584cab626c3eafa1454e5530a0936279a60a52ec4c8b11364b45e87d09e29cd195302e8772ed8f2342645894212a5f49695a0529592ec2bd63122266d087f31e62c4d93b2cc278772a6205250929362bc544b315963c5086990262c34ca707616c494629764ed1d025a518c25281b11a204548bd13a2b46a87f12a0dc3366987f0304a595f494c894912a6998b12528d5303e9669d82184e4d82254b0ec197494bb8b114a504a197334658d9b3164b45986a8fe5382c4a09a62cc1d8ce0488a71469d88511a2b44e86d0660dc4a83b1a62585b1cc34d6705987d2f250c99951262524a78a10362745888f0e634d4b0b312c238a6069ad29293d0a64cc2d8539aa2be259c30a35cc3992d296ad828d251dc0ea214b314a2540d93927a4c4628370b6544c78259a625ab383b2ecc9))))
(br 157
(br 61
(k 8 25 0x62ace4346a8bb23a26c4388f0a710d2f429525136968b308f2d42f45a9620d713a4e4a1a5a17c9f95b2ce1c44190d12d2c44489917a28a468852c25246298e1428f84382b53d17b2f22f5594944f55d13929463486ae62be434d51594fc47cc78b160c4f5331832d457d672a232260c644d710e24ab98a5122284ae96747409a2b24f441494b289d122272339510d72049f8a116a574b3a82095282568539aa5cc4494314214e86847855d3d57cc1a4a29a5053f09ea82b388696a96992176284df)
(br 67
(k 8 29 0xd54f450c9514a28c5d85329258442939179474c90bb0a51fc4f40de479665cc8697f06f5e4434610611fccb89e9490b62548694b11e4e41f8b10be5d85046160cad823d5f54c23c53325250bc9414b48d1530a0abe599812e24744e9513143022961254349b27a59c7f06611c0d85b09614c3046a8c60e2c785f12619c5888f3247d0b30ae97f1fcc09712a2504a499217c14a608b28af8b3494c92925143048d0c9505792a650d3707308d07d294a328a2544b8bb20c0c118a9293925c8e8b111e2244190d17a17a5047d0a529caf0ad15e0a7324d523a314504a316250825cb315e4c81666497f5a4a590d2529984cc14a1e4bda9617b574c127224458a4a27a5354107918a5e4428b114a4944785b0c666c418a62744946289295a534c887d302b49513244692907d1768e89915e8f8df)
(k 8 21 0x14128c1925198f252504c19594fc434bd1672b24349b14215d384588bd296a287087091d4fc8689b2d40f26496624a13f494a89451323154b31c6a86083785652563c5e4ad9515fc5889287e354c911a17a26cb509b0f235426d25166538a14b45243f96312252c4199f24a68c434bf98e1425986492e1c25385f23a9e84b8708f29b82f48d11d296644c79490a597a8696a2b24b4494bd2b4384869532c61e48e8953142b4314a51324b863d3f15d4b4d70b53544f4c72bc284df)))
(k 8 21 0x146a584fc7b2e621c2f48f0d74344746b086a7ec58628a595914a23d2521a4d9a610e254518fe1926a8b3060d3f2624a49088d29e59c28d0d2f4c88b494b31c6a95e2f216c97079146484868bd35662c5089729c5a411e4c4b88954fca2a962b4648a72ce136a7869ade2d23d96a2621a619234d4b2b21eccda4a2b2b79392a21365bd451214a45095d50423a494869a62d43066996228ad58c763c18a31d5b0ad14b4743585aa729282c54f66c2b4d517d534474a10438a726ccd8538de648acb1e9b8df))))))))
(br 141
(br 112
(k 7 25 0x13e07927cb30bd2524fc359632a4528b110d1cc27cc515a18a4349f94624a434af0bd5c42c66195129a5146a8a34c448d6f0c552c18692a4214247c9288327e2346a9431622949992328e28d0513f15e30cb88d520a1ec9196a04589f9461cd2551cb890523c2849f85483e96a48cc315a2bd3904f98a15a578fe092abe4143993922e5bc9f8a916a515470fe2849890d15e698162a393f29252ca295f0fe5fcb18c34949092321a354c1)
(br 142
(br 111
(k 1 0 0x0)
(br 105
(br 139
(k 7 19 0x9d03c8b1274b7306324928bb05f14527216292ab2142ba8a2b565289910d14a1f4bd07d2d424429e50ca717a20cb2a7232ca388d2f25b4a292d14a8281dd5916a4fc5998a0fe12914a4dcbc896a197f2a251c378b8a7e518828a790e2d521)
(k 8 24 0x126608cb1225e45d8a716608f294a116a142579212d61429f8468538988c2264b48772842149ca1a0854c47925229e5e843a0a27e27e3e96a142c78538c11592942caafa962d423d471260fa21c4cb1e0b11959115b12663c1f4b12d6828c08588be5bc988c14fc5acaf494096538b33365185a955484b70bd10d09d09d6452509d2c4908c59462ec2f4a390e184b708726c3a88d09d284710478a30e22f4a196f12651c278730fe274378b32dc4c89b2422847b15f2d25ccad9372f25b44c5651461d4a28a89475548285b96a0b54c5210a54a57708f24a4fcc514910e50c9c8588c12729295f60c57c3565990e18c86813c5990ebf89304f63cca85b8ee14a3a82dd5f31c2c4a791a48424a539494141664d89d0e22345d9872d62dc304a52f44c4495390fe28490932262544a198320a4843987713218e498a12722ecb598a1265a85e8d2a62294264a107d2d4868c52bd23))
(br 130
(br 98
(k 6 20 0x16b13e22ea68731362bca5890a9e2f2618a193948c30d0d18313e2f491937264b485e5435442b63d96a2a24856d16d24230c5286195e9f82be534a396f13e4c93f0fa56c619891555513b15f50c9f94729e94925)
(br 134
(k 8 36 0xa4848829cb716a6197d196614408b161ccd841b421f4bf9730c30fa32c3797f13266d671871fc5788712627e8b85bb4652c57cd691753c53db127628653d474e4b596d2f2234554a595b29e50c56c9d0c75144e4c35445bcac94914f28657d512d29181592ce32c9d8c18fac3a725fcc2abe204d7955116544bc9173365cc9194b2dac08b1856c9157cbf98536253c4fd4d132634be8b52aa6643e96502f4912dc498651921f44c8610e26949195516a53d6917b564b68892f262525)
(br 94
(k 5 13 0x654e40daad83e9290e26641c41c48f2aa664c0b224885d8ca92848a866c446921)
(br 56
(k 5 20 0x16249426c16c489861a4a888913a4288b0b31fc1fc8709b1f421ca32961d4524cb1322345796d)
(br 146
(k 7 23 0xa518ead8c907d162324c9936272658afa961621e4c68c205b986329221623a8329762bc59833ac089131a4a4a51921e8530d23022445d8af1963f8c389b0fa4c8328c364430c56c2be208fa5bc3f8bb0996942c991091324b70a61a48505b96256ca694b1765d4599993124a4a49912d42446191215f604b494d2de4fd6d)
(br 90
(k 4 10 0x618c91062da5b82c94ea489f0b72bc4687d)
(k 8 30 0x6483c9860598ca4488110e234852da52c2246f17126c3688b1232645784489932c3a8618fa4845882dc850fe10a6483d8aa85a5d8429620a51345515e10a10a03f8b20e82c89a36cb708a65c1fc556ac4086311607f6ac9b15e09f1358912c1762bc4d61413c27ca50de21c6743785a14e3f88b1326d4c298915e3b80e84fc4d8b3102244b711618c8519423c21415b2143796f25aa49d730cb70aa53c3388b09f32c578ba1391942864292129a2bc4daaa14c6d09b0871dc750b728c5557f0a2abe2dc4b5172f646827e618cb2526c4d296e2ccbf92d30a4e4578a311a3e94204b0db30cb70ce2c43197f1162643f9690ee234578b327429e508c30af9424b4a534a52c9c83066185d29622cb19420fe4c830a9e1763a9952fe5a4518489661ec53ca70a7122408d28da28a46a921361fcc90c32c457827e4ec57929604d892125a4e4a134a614468fa1392dc9d2da544c7)))))))
(br 100
(br 98
(k 6 16 0x15b18330c2dc5d93f45ca8861ace30a388acaf24ec4dd3113152c2148b8c332c2629b9512b64ec9f8a128c484b515b23c4e525)
(k 8 22 0x12329c0ca538a58db2622ec51a760cac18b28e2a88610c7a4692891a1a10e5e8908db2965a85bca765c2f4a784d96a12252b12276604a893729624c6da9a09894a96a2e08709b2c49f0ca52c51827e528fe2de64c538bb2351709f1ec52c989552ce28d3b0a72aa8684d94b2b22de4fd470b10fe4fa4a2625645885989f1761746387929c5bc8d10a59d2308f09f52cb557c0a31fc5894a14a469952ca2d415a5287d2142949108f63c61d4b0a708727c9b0a71b6b78908871b645c58885296a78428e2a184d8a717f356528db16a21cc30b521a16a65465a6217aa48912f209d166609590792622149128e2b52500fd4d1f4438b507a2ecb109116a5182f52529a2c4bc921184494494bd16a2b45894e1623222c5252ce24a3e8b52424b51705d9622849896706a5644386130cb7))
(br 90
(k 8 32 0x1462249f95f2b6594bd1162cc9d9471025441c8650ba2b429a5b98aa58a10a318ac187b22e0a34c4868ad1425443d93e16e658a70af3061948b89197a50c3d89f04db0622c4f94e284b108111e5e4c788b16660c5393b16245c28c9f2ec22422e5b88f2ec4f85ea1a2966582ed4b5444085089328645c4f8a52f2544b688517622e329622b57501c8652dc5d98317a19c459861914c4619472862842f5371822f23069b9233142f57f18332c2ec5e94e26e8b8988a5ad64e45684db0645c9498f0c14b45dada908db)
(k 8 25 0x871625ac538244a11165b4a882e86330c4e4c70fe528438b10b12846197614316e2455915a1fc850a505b88722eac9390d64eca13221c4c11551432848ba4208d4b4db13213630c6d9512da2942843e9824e85d517060adeaa97a2be2845b89d95128657d4f52c8683284394b60c6381193222cc524a16224215abc931554ca85eb0a1dc2c85d8e210a4e8a79965144ec5394a17a628af96f0e644829d6f16f3147d1312422b4484bb26456c32c8559c2b4659b61711c4659872b62bea494552c53c2d6afa965bccb8bb3061ecc388b14f50cbd8af94f24221cb794e306629390628f2484438b130c10e618588a757cc193a13630caf2849283c83996e21c2f4af2a21d4428c30772b230c5687d0d653ca531e0d64e97f043a964682f89f31e6bc52d7f0fe1bc5793614e2ec52c2798e19c294af2c4544328bd2f62752105394a6d90691822e5e91a514529b73024e44286093a4346294b24a264a3))))))
(br 97
(br 130
(br 157
(k 8 21 0x324418549b648c4d8a098a21637829c5f13e0fa338a121a272a88afa7e0e68f8488de12a5788f0bd42c14aa098a0f826c1f142434a68a191e42c38a8a1422c43788708fa9ab488f13a50c3890a0991428698e08f504538868c9604b08711762465888696d0b63785495e2c26288698e284350af04fa922c43da1a21a4188f18a11e17ac38db2469c8bc91f0d23246d90e2722146f0b515e20d4d10d12a1e44186f31a214a7043ac250427cc50e22c45088f26c1528690b31c5b52925a308df)
(br 167
(br 111
(k 1 0 0x0)
(br 48
(k 6 14 0x2c44e4528bd22c1e44186717a2168695e11ea184d96a17a2844188595e4345a94327c4a42149b29c5bd2d1550fa15e628bd0a14345892d16a5485092126648c4dd412724a4a496925a5b82a50d0a12dcc7)
(br 99
(k 6 19 0x604bb9af33663cb294922e514b59ab2462ce9992d4340b2488bd93919258d5b0b762413c5304da72258db4944a56d0851365285f48513a2dca1)
(k 8 27 0xa7282524478549360654944a8a715e9c92d2861814e50d18a54421409e3e88b2a45a8a515e3923988ba7e2b28f8858de2821cc9093e21a508b788e2de4784290d11ea889fa8617a5f49694d25223c57899162504c495102e9522bc950bfab22c45792d252505a12862d4648a51b69c8bf8af3141f09c93e23ca18af18a1bca08db64c388675250914345496d0ca282628b12dc26c4b458952434624af0de106478afb1a2d62728696f2424a4919370b61bc3994542c2c6a096e3141cc2f53928a19254b0216e29c9b97f16116c9085f0f21d4b18c91421bc6549f21412a378c09922d4628db53460442cb7a4a16e8f85aa4226c629375b435042d2521ac09930e250c6286285b3246d857c4f22e3249993f2de11c41842b364dcb72fe19227cb694324a13eaa8db085274a704fabe2fa2948b1b607316ca709f19cbf93f10b4dc544af4e44b))))
(br 177
(k 7 22 0x5d83147314256c968969764f841a421bc2ec92a660dc2a45d95524a4a4670b62ae2849998e14230ea194d10a29a99899a4a8f8548734dc4dc2f55f0f61942d88326621c5b94d0de9c8999371374e44cd1f216578614bd9ad25a434b394928a9c8578bda6e10ca913716c4d81babe26e20c851572ec57d870de2be8f95b5fc4e4ad91f29ab78df)
(k 8 28 0x3e847cbb2ce4dc524914b4255393022e2be831d2d2842956131a24a4295105550b166655392d21c4b59af3361f4a89230af4b492a1a0428c71761955f26cb68a09712a4a18792f42725250d2c255c3c87326650c176869612ae1e57f12d5f49b95118e184429921421c45e98a07721492895152504254bd2ea2162a43d31a4b4a88c54842dca094327e37c4287d18a11e60426d25266314a487910a5ac8f8a8afe2946f93715e2844b1524e8b6943266a6812c5e86706a504999374e4308bb27e1764fc58549224bc8a4afe5b42beaa93f10a19cbc8b51122f44e8fa2aa57cc6aa2286968c71392bc2bc3996e176216a495b27e26cc09390659ab61cab96b1392bd5513a584bf9420b12f4c696d2a24b4710af8fa1c45d8b50ba5e45e89f2a4a685648f35e5445497f1492e24cc9f2465ac9684f9762bc9fa1a37d45))))
(br 109
(k 4 9 0x6a8b714250c5d8649524e49688f)
(br 100
(k 7 19 0x13e59cb48a52c20872d2acaaa2dc42825850a5a2152111e4e42beca88b96e12a6acc511e2b243853afe13a338af9762423149ba9a9281a84a93914a4c44b2d45a43396217d4846111f27e17c2446f2ce23c4f8c11252dc5fc5d16213a3384a9762d427c4398a0b6354611234c50d0830f2284308bb10a484c7)
(br 90
(k 7 18 0x1750670b710b2bc8310a1542bc7512d2ecb128616c238af98a16e59d2312d0f6544a18bb50423c20cbb26c05f20cb127e548c1a6e11e13e4944c88319c314b70675344589d1316540ee9297a0ce91820cb735420c5b12518a5d83a9392bd21)
(k 8 28 0x1552f49c93b28a264bc96109b0b12a42f50b0961dc3897949450a4617a2e85e93a5445b9065b4a69830952b25548b8a1a7612a2747d29e162d08a29824c456412a969524ec27c4a9362dc515510df0772845e8b72a26453315950c2f45d94352412c2c4832742f45da6291a1a13e17c639311be1bc29cbd16e4285d4bd5041c5370a948437c0e62a45b93b28626c4fa5a25a9085513a37c429810fa25a9b859dab16e1f44e9374c412a968df2f24c44ed0d13a9194210e19c548df194254bb2da494d5050d2d3542c5252da2741f4bd112504a509b0aca5a09b5648bade5dc2956330a4fca092128a4ecc08bb0da5093713221437c508fa24a4e892ac224a988b12da2f47909d145434908a50da1e4c5)))))
(br 152
(br 109
(k 5 9 0xc94945d8b3142514b6821cbb82d1322846a94a5694d)
(br 87
(k 8 25 0xa594d15a27c5dad6141654528a9176244d518a16a86862a762da315ab03a8714b4a094d1aa468a114d2c44b4b698314e22c4c8c52821dc868df24a24c8712110d52d4509f8ad31e5bcb528c34d29013e5ea960f4399411625a93f10e19650896ab217a518c70bd25a8683498a1aa1062425eaaa4e44e50d1395dc9f8c534d0b0b12962ee4dc9493b2665949696f09f2dc379572f4c78b32ce0c2554b79375ec32cd50a59aa2b52112131c6284e5251aa434909a61aa132698c52ec4343b9422ea264bd8b52aa31413cd523523)
(br 82
(k 8 26 0x23e31c07f1acc727214c3b85d1522ec598b71bea59171a63552d05b88f13237d4b0ea4e4612ca0d6a281ad453145f40615ec8f90b564c789f16622c2b51711759c0c47d4b432c530bb514509650a11dc3249198a37c8713712d2dc9f89d0892f4b50a111a2ecb28c90c21dc2988b96a34ca296214b19226cad27e1dc47891176192638439061925e8b72525944b4d30b55544c9461a61e4083194410b72445d8b313e0624fca095f1f54b2c62b44fc0d5953241dc5d0b30bb34c1ac8b93b0ba58c4f9121d46108ba7211e2aa699061752f4c90b54a40c4ad2b21cc6585b976192638698c216a4f823cd3244a30c907d08334c5313e58c5d8aaa8a2925154b15a1dcb104389d15a5187704231c5b9452da48cac86131525)
(br 72
(k 7 23 0x15a21a18e6991a0b131c5b941146494378379a626c8f88f1be5e8aa8bb1121e43e98512658c9c9652824946508f2cc3a8a589195a37ccb04397a1594e4478b30e613c6fa1a5043c8ad0ea4e86983521a1d43094d1466e4469550d3514990a32842f45089d27c26c5986f2aa1664f87d04fca34943687d2e25b8bb15210a468a10ca16531c5989f1965c4b114e544c909909d91a12c2b50b2ce1924f85b8c213a5e90e37cd5)
(k 8 28 0x2341672dc9f96a1766485a8ae18c354930de0b724c5b1160f222cc71bea585a90611ad987b33a21a13b2be5650d5c4949252c421a58a8a0649aaa686113263c9b94514b26e96a421920ca215710b622c6f89328a43832432479116184908961dc3787b1fc1fc19152c7f57c949592846981a4bb0834e43f8a590a14e648a108d1e42ec4f96a17a1963a8c709e2c43f96510a494ad18d24a594c505896a4a43e8851322746293932aa284f94f48451428aaa8aaa9e909aa9185c42dc538a929a648bb19631c47c8d116af8a591e264bb8c514234ca305a93f18e1fd4b1524dc378cb0b51e45885e96624a518a28a328427c338cb0de1e431c751dc1dc28d0d20c284870a298a324214c72342f4439aa37d0b)))))
(br 87
(br 162
(br 133
(k 7 22 0x224bd13229623c831471461ccd3494468908b5314ac892a762aa94905121105584a1069a4a2d450a1a52441496993302354a4ae209096a5c54f2965845085e9554149d8a3a46564cb9494e4274b089294a20a5e8929aa2f69694918a9b85490d10d604928b563c4ec9492d14f524b084154f4dc20c90a4a24a69b3e14220a5483e9a69f8df)
(k 8 22 0x165434929631aa1055055525a4a409326ec985d96e2f42858129612a5484691237d550e24e4182998cb1be86813ea58872f419859a9a16e319294954709c9a61e43993712622c5a8630c24345b8bb0a396a4f99531424aaca920a94146084c9765b42a53918a25aa093710524cb584392d18aa5826c9f18a3545298f27e544b509f4946fa7620a3024357b13a312548c51814a4625212822d4a585497b4b46f8629494e4162418c509c9062a4c697918e3543c8992523157b49416652cbd125274b88929765e45049090558446892a5a0c65084394b5242c50d17731c5b890a6e17626c258b10ce1cd4f0bb63c55448926698548a7a0a5f42ed2125a37c5a95954523))
(br 157
(k 8 25 0x7d15aa78c134a3545d856a66968296919672eaa78a70ea378992c2524a684aa4a0e61712f465952bd8b6a82142858a59252a2594a6899166524a08731aa9b88698a37c2fe9296d29a31486a72142518338a092542c4c8a50e614a4f8a115a21a6a97b12548c435510b12344fccb125314b50494bd26ca88a51aa31cd288d061314234a914237c5054b08d2ec2d44e4bd14a264264cb06293e6a85095211a5d8528478528faac8a724659c630635ac7f14111e4e4548c514e724aa8388a20fe408539222c4449260bd17f434b592326e3fa921674e4529810fe13642d5931e29e9187317635a4684f9660c60e24698a1062348f0bb266508504bd3022d8a088718a2642d88d2a42ed6b0a7079314931be0672f4b525505)
(br 133
(k 7 21 0x18f16a22d2524627c5b8c10aa939242a09372f4484ad0d3524b88aca9a4fc468a1125354948548628bd2929c8aaaa22c48f88d07d32a5b4c094b2b22dc4189f4844e47124618114b27d411222a4d59592fa5eca494d13a37c564d69552829c89cad29289c9a90e24fca48df11a9484a929272b886a84f9962cc488c08b5122b89428285c53918a51c6088d2ca48d0d)
(k 8 31 0x1254156d18a2b2c497b0a1312a693f16325a24aaaa5219b58d8f0a116a568bb0bd4e44e50d12512509e4fd551766984a835537284ba93928216609b25555414184548bb70c2ed6b35e06f90617a378b74b49c95a2524849cac209f414c50bd20a86822c5e84b16ecd8b316c5fd250969612a24dc949213022444e8a90065fc3985b1765344c8b70950662ec388cb0e66a90e2c42585b9425ac1d843a4a6988289f2d417a554612fe2924688b2a2434568b398a3125b4b506f07134cb10df0612d4c109c96a59926a3831e698c713e2ddb3161624434928ea5444c9050a89762842f4b75241a663d252962344c8a1504495372e22a29089090516a2f4a88df4a40b32f44c98134c6f92129624d7f096aaa31c538a10ea2645e9b32ea2a28692124a5689092510d34ca58ad31523))))
(br 157
(br 111
(k 1 0 0x0)
(br 77
(br 80
(k 4 8 0x7f505051052462650d1414dc948a79394b4524b5)
(br 130
(k 8 23 0x3a89f1aa0ca6488d14a20465891976091194a916a081554504bb3144e4710b52b21d45485aada354529810ca1523e89d17a2da9492d0bd1662ec9ca820a72f4528c931c14eb08b31c43246a89d2447f051a1a50cb69b73023142d4cb2a221a638c6a524b431432d3950413a2887121a4b444b9214e322639512444949f89293e5d8d208d16a4fc9ca1a2444e8a930228e5e8a51aa505450cb1670672464f9761e42d84096617a3787110d1766485392228c950951962cc4394b0539923984a97623cb1)
(k 8 25 0x671462be2aa4f95a2aac886498e1c44488f1aa10e09cabeac99217a5884a96a26ec185e94624c514b0b1227447817a9c864ab2bd8de2822f45489d16228d4b12d12d324790c915a16647a1609f2a4569811aa2ed4d0bb14e28d6d0c2992294db9a30ad664a28a927e6b4a697b2da264c74944942f5592ce52c8595128624a4486a8da216a094d26e5b5490ad0bb53c8d0b10a71064a8254612465a99119559c1854b2a210e6084a9aa1761762c4b512c272258730c22145a99616a478648f20f2638324525390fa63d5f2ce604998538b111e9f8792962145d89928c2d44c85d94e46a1a0b52c42c56d0bb11a969814a414d3241845a9ad28a48d4b4948688111e60421c652a216c48c8d10d1e46092914631cc5)))
(k 8 27 0x21631c5d8cb125314a18314bb21650ca89b11225544791a1762f48588f18ea280bb584a19370b62f4c513229c47a821bc58b4a053aeab68cb52431c5da5219620c468bd2a442a0a0fe50c62a722742da928c116232c27d0b32a544a188d1125a8a08a73025c4b298d0bd304368b12865444699224a274d50634a30da1ccb88b13244697b10a6b45392926e604a894334a5b45d95a05db1a468c52842f2c29452ea56450599162216aa93314e45c9b8aaae21aaa88324a32662ec8b8a720c2f6aa91a2aab39430b31822f46a9391125548b83e95ab68588592524dcb39712a250c6a8cb11a2ec328892d452ca112563d2d)))
(k 8 25 0x9514b4945c45fc10ea0842cc11f4d313e1dd252ce184bd0950609a6928752e24cca8929162244a48611763c8548a596e27cb51490d316a27d251225c4a891216d504948a49225445886996a3045d0928ca1f45a89f17a1a64493a09d1b6928bd1554dca8929292c685549f2842cea58bb31419652d372522a49997d1825b48d01847d1229288d1b66a852449517282a78b19712ca2cea894157c858608bb36ca382922e9765043e8b124a04d2ecb517a4f89291e2962ec5e8c16944946995214b25442d251232965648588f2fe31c588bb284a88db5542665d8b11a62f46094115218234c39a9e23c3e854a4a31c37b1e968df)))))))
(br 111
(br 130
(br 142
(k 5 16 0x52c4e422d5d0f25293f10a9289d0e205998b1ae29525644a58613025e88d147544bc840aaa2d64c971)
(br 146
(k 7 27 0xaf10612a51c4ed1f21652cc592216caa8970bd2b652d410910e23c85048f95530c650fa0ca25c30c712cc4d8a314e07d16661979136548548a22da0de1f55529656c4d8a314e27ca396212244812aaa8514ec4194f32c2f4528c214e554518b30a22825e8a907d2c4c713b2aa31c3c86520460caf947276204bb)
(k 8 31 0x10b17630a0de35ea997731612ca19874f458d3b0ce1d45d98624c50d390cb27c083255912ee52cb8a66504534858932b2544409412be2cd2d28a4dc2bc2ea9d9372965c4a9933322614a12d2574288811372f694857aa22761425d8a90b214aa783c8f61061764f95329e618c1aee29d3d0c31944f44f4c31c42ec9693d2cc4e8aa8619a32b6614a88b1322604ab94b5c49106594220c9b98e2761862c25799130a509531614f4969514e43221523894711a29c5da7a144268c7102ac82c2bfa7a4b4a59432b64dc4e94714e2a4948619666aa4623e23e588b31472ec9c8af28a4dc9b01424194d2a225cb68a992a564c316612a9d86f1028f89d2aa52c5194710e2345789f0e24e4499ae06148cbd15523e4e489)))
(br 145
(br 94
(k 5 15 0xa5895244988a713e1846384a94130c8309115e2889888695e30ca193b12a3889290d60c598b1)
(br 89
(k 5 16 0x254508ea2446398309f12a9e8aa8a11e4538a50f62b432e4a9764dc8e94b)
(k 8 33 0xa104fa7a1696260ca59472a2504328258932b42b55913718c3a9791022444c42c85f14e1dc329592b6438a91761424a832c550ee0ec2f8a72821764a95915254463ac22245c4a89912c247cac97911246863a4a528998254b1554244254a108714e588510b118c2ed454f49c84a8b094a4b848a4a29e8684390b0c61bc2690d0be1c44492526e565311265789d15911a2c51d1451310952245084a95a1e42549f1394a44094a1762351d09524c538c70a52a44e9061764344e86f0fa10e988a10a51e42ecb12645642c24a92d2e22143389f2a49884a93a25a508990a90cc9964eca52d212aa09511412642a47b0951b44c49d1454e420c294a11940a11e4a55942a52515112aaa81e4a12153d23a12a21a509590af21c369772764749885090a5d810a9e849a625095924a1f43c91d122589861424349685da761864889e8fa21a9498309529c51d3111252cd5)))
(k 7 28 0xc70b3474998d71aa2ec5e87b10e30c8691f08742c4cc2bc4c4d099128452986594a58a314e2b4284b119549451d4113153458d8313114220cc710d23e50cc59392664dc538c70ea28cb68ad4a458c8689315a494998c7282564ad94b53c1426192557c254509252824a44cd3d14652cad8af35c28e5791a14257cb308595e5e8a3861a1a494419760fa18e56a3a18632c578b112a50cb39a90fa224598712e25448e9311762846a8bd4ed2d)))
(br 144
(br 112
(k 8 27 0x1232b4b195d13e1c4af01cc6f27c498970ba3043d88510226491854caf2d6568b189f1322043c96612e618b51554e4c514b1f415eaa91229c16623cbb96b52cb191713e22e9f84e44d89f4fca726e0fa618438d73366352f0ad06f2165e8b513228a2f49327a1ae2b53f12f1062d49b985152264bd93d1264fc9f05d17a6185f4b54e423c628c092a2d4792bc15e4f89322e29c858fe9284bca5aaa4fcb193912f1f44fd1713f26ec789798f5342557d0b108f2f45d13a117494b510622e6b93d1025185994111a5fc538c12ee20c4b8d712554c1665ea9e274d08b52c65f53309782a49315e2d4ac8b354c37842d55224bd1022349c897a2e274d30990da2a4478a71a62d416abea72186588aa9122fab8862b1a0fa4284f8598af2a65acc5534134519552344e85192f35d050499594943a8891175f41e86516a24aa290b1861864bd6b0e61fc4b93305ea4a6992313a23531)
(br 107
(br 130
(br 88
(k 6 20 0xb1892a9e6943692909d45c34c31c69899274494b70da16ec28aa1a6aa83a93928e5ec4a94f12e4fc8528a30c5d8429a525215432923176514bd07d4b4254aa8971764a45b9455b4604aa8bb28a30d790a150c8e951)
(k 8 38 0xbd42ca297b27ea79a912e284be86d25a4a99738e1552559134631cad8bb1465744291713a30c0e4b70b714631c4c9571c427585085694275890306bba96096a388b274ab834d8314b51c51d2d282594b795727e5e87b09b62c28d170a32b2146a3ab631c5749697613a4288b8fe30c2bc97aa60b734c6384e4b718e22c5989f1a91e49688513a5e85b8b20faa08555a92546185e99285a4a1410552cd5530a4749689d14645c2f95d16e16e38a861452de64c3a88518625ca591d2ba56c5187d5544e8619762dc8903e9a92ba55cb891d2b25dca99912f46192928250c3a89699225c4088928ab683e857a8e214518cb93a25c4bca098e284bd85e97630ca7945286225792a20a30652744fd251425b88b09a2641362dc50a3a494bb09f254a985b9863241612bc9513a12a2a95d0320aa4c85b89793a8e83b89b12a2647d14715e2744a9432ae4fc9f2f4c5))
(br 98
(k 7 24 0x5489b28c6189292e0be328568f21bc28c7b21631c458c115e2ecb994509f1922ec26a46145284990a12da4fc8b8c11460ed1d11d2fe4cc7117a09306b264459524f4a384b0fe126224af12e1264d8578de22e51cbb0712629185789912e45caa8bb47440812e4e91e6488e897a463d89e91d0e2508c109f932519a619224a5190b2e61c4918af28a2ecb7)
(br 160
(k 5 15 0x85855432269a4ae084d0ca12ab689e95a5e82a4d35e42c8a11122164b8c3)
(br 97
(k 1 1 0xbd)
(br 94
(k 8 33 0x1a952c5b85514b5ecd989292f194c88c4b0215ed28d4aea29eca856c4bd4b51d4516360c21c4d30e63cbb89eaa6699170d296534d2302dd4f2466989330228e0fa91a8a58c1f44f57b5dc48c9f1250bb53cbb95d2a65149ca5eaa82a4969a69885b82bc9f8ada5e928b1a622a6b2843a72134bb8a3a2e6984aa46cb8194494bc93f34c4ca5e5dc4f9652724a4a694513f4f434d175b42540fa9e9a6564ae9792620faa2a8617b12d2fa2ba55d9112aa58acab645c4b58b2ce28ea797703a9522549495729aba93912f31ed28a595329a60c949392cab68beac225a12d4530e48cd310a50c7107d15b48d1d17b19234ca296d2b65848904da5e2dc8b95a25a0d3a5ea58b1a8e1fcb89772ce63cc39572ea53c12d4514f25413d6514b54c9493934ca19231252b44491742c5549188528a56cb08ad09532573)
(k 6 19 0x24609f12e26628d472e20dc474453248b86491748c25d0b1532dc1c4a12b4458bb0712641d4d31235144c483))))))
(br 97
(br 130
(k 8 24 0x18527e1cc3b8a793f16114d4cd5315329e9c8ac93e33a27e4a4a093329e50892a5a63462bae4b89193f2a61a8a985e8c2bb89288b045a664f8a72c225827eb08fa0d44a94109513614d252ee6346284baba2f59509993922c551252664fc690a99250c55045b8b314e5345892925c5e95d0e627e9bada27ea285085093e2c4398538c529a27e5495116e07ae09571622daa292eaa8ab96304a93e6292501393eb68530d25441d4314d516e4e44cc9f17aaa86284b2a614c6709b942a28ae86f31a5ec2e92529a58ca084fa665b44cd1f25a6595e08b2da25d3f2ba1cc9192d2728e84948bac647ca695b11e16b18375c8b95b28a2daaaac62f425a7e17a654a6ab228a315c10aaa7e8e86289b31e6aca2a465d82b2caa164cc10a85ac653c5d87512512e694a092d28a554859521372dc610a92f43b91d2da544c7)
(br 99
(k 4 11 0x4f45e9232c21c45490b2e6504aa925)
(br 94
(k 3 7 0xfa4945496a18c388c5)
(br 106
(k 8 23 0x4ccc191728626c15e4f4a14dc3d8509552a6ab8ab8ab94522e634a3aba5f44e93d2b291899953494132254972ec50c9991e27a4945453147c31a4ba9a14225413ea693d314a18bb23e4b4ac9255040da5643484d9631f5551634940d24f44117b4952d0a3aaa54ca1a6242c2ed1713d48c27d3732425451c9e89511f554a189b0aa5089913a534284c90b219226eaa8fa1924289eac20c955581077192928389760bb2b2aa98a18a495414fc2ba4fd55152534555372822ee2a426aae2825352508b15e2846489d246504a18b22ecb5)
(k 8 22 0x4fc5b95e4745d82bd0b2844fd5115324a24c4e8731ec42c5512a176a185d92d26c1764d91d0aa5cc9b8470f627e5791617645c2ec30a5a1543999209b11f2bd25142184ca951286a088ea4616325c2dc7d2ba48c4f95205d13e42cc49291829695d13a654a69532a2ab898925132224ca9292a648c50896a9e604bb9414ccb51514f404fadaa098d13f4dc8592e5742d451d4523e2b69295e16aca88e94328e56c2bdab142a681964b96d2729ba7a1251f458c9ea8242cc09592624749b97132455c9c87b19227d23044ada29a5a95926227a91891a3a142369760ad8fa604a394f5549491714f176919772b224aab9414ccc5)))))
(br 142
(br 62
(br 98
(k 8 24 0x1051231c417d6d34616c4154314b51c2d53f0a31ec6384c96d1262bc1d95516a698b69471342dcc909926c16e979292a60a4b584f95e48c4bc50d2331c4fd4f27215d5b47130a4f42bcd30d33242bc4d56c25c5a8235050ce2d4af06496a9f88b14634c609962e631c9fa2e12e13e274428675742b4790ad29e1c442a463042f28289192e4c8a59810e65bcaa9391022242d8851822745987915a25c8b15b11626c6594610558d17042aaa9f8b18b7296304659052525a88b8b334c1fc9f8d332537)
(k 8 23 0x7f1922f4ae97934a1cc36c5b92e5b4c28a30db12e2aa2148b9920ca9698e18eca864aa20aaaa24b4c29ab2fe18cbd95a918989a60b10992dd6513750c3889b0d321c4f4c129a4b49d0990ca4fc518a72ba324608d333a0f43089729a46854cb6a9e5784bc9197a25c6d98513245cca89d1a63a834c3889d1b645d3d2a232c448a125aa285e8a31964dc9687522e1962e87324622e4b832d4d2bcc48649170ea144ad25230436c5889f1365085788f1421843c8810b21d4c48c10ba2c4d30cb5e4b514b192574bc84930a2bc214993621c49c9892a234c5e96d0c727505))
(br 87
(k 7 17 0x9184c84f11e16e5696a1c45d822c4c8c72b4750c125c2461965baaa31c5d94216a4e850a7a29c555450a134c26d050b591a5e427c5e89e66c2f45b97927217a27af6116ae85e88b41417b53c4fa6e48daf15560c5d83889f25e204cb0b5116ad84595309893e5a8875b40de4f94234cc5)
(k 8 28 0x692965fc9b8590ee2242f8530c21bc8d1b62964f8b713a9185d8cb1261dc5b8b313a22430a5a1765188f10612e1325d8b30b20a3264710bb32c4184b91217652d550da1d42f49d10a2c5050a7a965082ec850a34b48294e1766485b55b1768b84bcad85f342564c798a234608cb09d3245b88316211e508a734c0c548c439321c44185da622cc5689d16225e5192d0651550ada4631c3b93f0de468aaa5a5e8831424589702646590e629a60c726434d2312e3d86989f0bb16627c6098a275850629a627c4196509f4156d03f8a5942438918c727cb788f14629ea993f12e9e8a599215a214930c136c4b4518bb0bb18e4fd050c748cb70b78b298e32c608b148c2b44e99225c6990528a538a38b31062eca78bd24627e4f85b0ce2b43f88b064aaa4b86291e24c698db2d49b)))
(br 87
(br 152
(k 8 24 0x2b4bd14e574aca5a1d49784f8a28ce1063aa463225b9a52a22a26384fcb55b45d8144b532c32cc187517a34cc505ba5a27ca99231629b85884d84d96e12c20c858b113a28c4d9a61362a45ba8e152bd86f0b54bc6297a1641365e90b2ae4f824cbd18c0bd51d0b1664ccab8cb25e24c870bd2ec314ad49417648c5397a4c8a296d2b254c4e98324a29c3494d1622b4968991a64b85a8235373144e99725e2ec698a71322c43a94226617b27c3488d1164bc538a255ca88a893226631852cb721c544b30ea16a21c978a92f428e5e9a50e232d2307d0832dc438a912e106508991960e491a161231c49789924a544bb13d24a25e48d553140c654838a162344c82109912c1c52308355432c599422742dc590592d44dc5d98a2964fd2f34cd5)
(br 162
(br 130
(k 6 20 0x2dc5a8c712669497953312296699c721668c2725841f4b729a5085d2f24b4cb15509f2dd3704c89f554548b52242847517b1412dd670b71c4a896d)
(br 98
(k 7 22 0x6349e957282b893f2522e24a4d507115d31a6549f89ba5e42cd53325089d09f0e25e8792da5341f41bcbd34c55451cd326e0de5e8ce15d136a393d13a1644f94d494182919632da4942f4d30962a43c85513a1a63394d24c4a428d4d14d184b506109f1aa1c42387930a5844b93d24a534b696327e4597616a5549e9232a634d3907d16a4e448d290c627452d4d0b54942d56d0bb2f4b7)
(k 8 21 0x6a49290b1412e2a38469714f4498b535424cb127221609b1f4b0a4a16b48d7b0834f420ca389910e5049b97b574234a90a389e24a5489ea460d6259a61a61c4555612469c82cc872ecbd05ecb693916a3e885a4a5e8731525444b8bb18e4f8234bd0d52d49d05394b26e504918990de12c5a8bf88d1d426cc135451c9d18e4e45d8b12842a44f4b893e1231a63e97a106608b11321532f4b793f09e6542586112e4a44c88d2d41f48f15516a2a4b68b110e264cb272274b7042c698b75549f94d0ab96a9293d0cb4a42d56f0712ecd51252c4a88b208597a07d34c9310e31c398a91464b4659954944b8b70b22ec4697113e48c89)))
(br 130
(k 8 18 0x2642d4d508f04aa169296b2de2d6a588d11f2a4bd2f215327222c5489f4947505e89f31a6acca88f0bd4e5251061d44691225e25ca59392ba264a888d152224cb0a5b1a265230a91aa29c5998917b26ca112f31c1d45b49f0c093e14727c7542c42cbd14713e4984d89f25c42d6f06aa5ea583a92f2da5656b12932a6a4a385517a4cd2315506f2f4a6a726282f8979552ca4e4aca9634cb797b05f09f49450a1618a9f897a662fe918b68b691a34cb797b1622649c8b526625ea692d32c59d6b16351cb7)
(k 8 22 0x1a62f65699517a139494b554c4dc9f17624ab5869ab247c4a52d2dc5cc6a4604d358caa85d94d2b224ab985e8cd9763149e9253065ad555ec2f654cb75bd4709f9a61ccae89f15a5bcab8604d358ca6869ae64b44592613d4dcaca822f6a582a5252ba564a08b130261ca589d1421766a8b727227c5689696b2961a4b54bc3142a4d548c155355231a61a4ba96525a5bc5d95916a5855113d0b52b44b816e56aa652c4387525a1a66048f94d10e9795b31a25e5d9394956d14125e1665ecd32ae2d6594438b713e3554b2b21aaca85a8d525c468a108312a9f8aaa5248d0b))))
(k 8 24 0x10e2ec29a5b88f2d4498db17142c10b2d5471b64585193a14ea98929a61922d45d8a596e27c8599514e97832d4709f0de34cd28cb14e20c3c99510e9294327ea284585692d2dca88931a650c28d0b61c2dc5345b52f4946d89915334c4298e2e24cca193f2a634ca286494f0de27c418b52e250c4697a13e4ca6e1520b6a5ea991f2ca214a8892a16648db2862647f0b2a5a25aaaa7a13e14e20cbd1a6176a792f48c24a5b8b10b724a29cb513a36c9e9951a64b85693d1b62344389d19234cca9421475545a8a310a2745b83f92f3243c8cb1322b452c698a79922ec998c75342f5710d331e4689714216e51d3d0ad1766445a93317a28ab887548cc508708728e104b725e50c2ed3f0b34dc29c8b043a5e23cd308724c3250b06b16e29c5ea4628654c0e6349921064f8a10bd48ca289308342c4952f12317125d370a7aa648ca69a62784f8b31a621c5d8fe0c94fc4596f36cd5))))))
(br 156
(br 142
(br 105
(br 98
(k 7 18 0x17656c4993718222e1eca12b21635b4c284dc4e951262a7a7a50c22ebe946324a51631929282ed2f146182a3a9614a4f4a5a4614f264c386b12628c92ad227a5c505092b2206321cad8e25e8308a12d2544409052bc324b5)
(br 80
(k 7 19 0x63294a68554f414551d3d21c5189783f8b2a7e4bc2a8b354c518c945cca897aba1962ec42871194a5840a1a21a5a84f459a9e29a8692330e18c4355d13129e3d929032c9794a61c9f96f2c635d532864344ea2e22e5d96e1d42944d9172de2ecbd8a3ab648c45c9d11650cae85b94610a32cc913d434a5a9228652c3d9a330624cc38d70fa1d4518b115e48cca95d0b519652cc393f116654588c74bc99)
(br 134
(k 6 13 0xc88a727452d050cb296498ada5e50c2f44bca596e4c45da9e2a2ae8c885e96e50cc107d1620ea2dcbd16629c2096a2a62f4494b116a184608810821c49e9173242146491714b16a324b715e3057d)
(br 94
(k 8 23 0x1ae4c45a95b1061325b8a314323c1c4bb15e0ca5285a44c4b14944b54f18e23c5793f16a4d8528988fa2d44d95b0ea29e58ada162c083892d12d2c4ae91714a2d4828b213607121c1c44e98135d25085304215050ea2bc5a8a52b6c88989232ba50c8b8b514aa482c53f2620b7b2e704d29ab494a783e98250cc0aa62de2bd9b14f5dc29698a922ee415870c157410e3f94948c4591724c1f52f022c8514a988c12da524588b55c41c45b88f25e2c4514512da24aa489922e4b491)
(br 100
(k 6 20 0xb51f5c10b316a24a9192f14b2dc538cb22e2ed31025a4a828a587719626c5d8a518e53c4c4b325e0ca8b8b5302304a895b286c885891727e52c6b95b1822461c49f8bb4c45a92f286a4881)
(k 8 24 0x3e86b14a2ec9688513d16a28c1e95d34245c14a92b065d4ac9910a24b4c128624621c45c495592ba2447d09a1643899514b2642d48529a10e2656508727e2bc3194d2864b44eaea1961942894b4f53104fc8ba6232a9216a5d4a28bb2b66446094922e97832ca594f16a2dcaf899176654b297527a245315c42e63e852ab24bc28d6d25a52ca797f2b6644a49755444082143ea4a1ac9789b2862bc388dcaa2184b88cb1762045aa0a0fa1c45184b94f18e17ca532a61c9b9431162644953f0651643a8414b707b10e22c4da4650c9f8832741f44e87a10a5392d07d262524a18bb45c29cb510522e2444e8b31362eca495b28a9789887114a5796216e2a648c5388715e929910d624a6089293620a5a8b99915b4a193113152418e2952514d2d4829490c4a4a9e9430b548c1f52f116a58588b52b65143a90513f4944946512e2443f8529822dcbf94932c93))))))
(br 130
(br 134
(k 7 19 0xd71960ca2844d9760f659835d3f1c44bcaf07b306544c309d98632ca70a88c32149788716628c378932be22ca58af2442842b65096e1a4308a89325ec9d98e186092ab64bca3a7e5b8cb2c62cc5a94b1761c4c90af28645c5bae20af9364891714e53c328b531231444848a865e8be9af28e2a68b848a7616ac19430b70fa648a70932f4b1)
(k 8 22 0x2044e8772a651c028996441a8b509a12e2ec3f84d0a189a8b94f13f29e21ca70c30c390a5d94f22e17645a7a1d41365d87b0fe5a8439965086195e1225e82945d98645cc50cb17629c488b518627a578b15443142946295d26c5389d15d1865b8b7885684588bd2a263858c1946198e32a5d8a9a2e176a194229c5eb0a1710a717131cc3162136578cb1436a42dca308b1968ba7a05b8cb2848b9a914661ca198917a31457a7ace8e08824ec449a13023e85a943132614488bba7a6054b0a5031ca48ca5b96216e194910a718638842916166578af8b72ec61cceb1209b13e264579222ec388fe0599622ec9b2f42f4b513b1364485286f31525))
(br 100
(k 8 27 0x3594f26e16aa9826d4f0c668cc3a765dca3818d4b09715f27d3f49416e519260b7494a796229a4ed5d04d9464eca70bd09b1fd2f1970a32943187b051a4a4d8b196e56cae94314e23c9790e0633052313b45c2c4c3017aafa2e2949e96713eb197b2b64fc2289b0c214a6197314e43430cb505548c2846725a0c22d54b07114a544409822c4bb02dc7d24a3d8af93653c5d93b1250912dcc194352c5454d0912f4494890a74bc294a9aba0d6869170b728cc7)
(k 8 21 0x18a9e830c65494bb13a31c1e821d6318e56ca19314dc2462c6638bb2869e90d28461cae86394e978578872bab3825ca54b449429c9885392e968539162142dd3715e25a3890d2c457422e4ba5a56c5788b1324f48692514e274a30a114f0b725cae96932e24cacaa65cc25d2d04c52d292bd87521a62cca9252c457d431952ec524c1973376574ba90d28e2755b09b4ecb392f4fc10e5d97a0af13104fafa1e95f162244970c52465b848c916242dcbd0578cb31231d231443056d49457d2d15f2849789f946544a1a960a30fa295370af16e24a2dc4c98222c5982798a07d4bc5793e14a32a960b718250d4b5d452caf94f59c5b44f87d4b415e4fd4b25a22c9185b88695e48c2bc8b4c45297a0722cc918af18223c4187b0ca29c5094917426c6581bccb14a1d44c89d13e2f4af24650c4586512e588cd92f0b74b426cb129a4ec9188b16627c8b90d15a314bb0bb30cb5))))
(br 134
(br 107
(br 86
(k 5 17 0x1921822442c445494498a918a2dc54d3325e2ec9491710a54445899)
(k 8 28 0x5544fc8f89da9e968a7a8e60cbb90b28a314429531321622762dc2dcc517612e6184e8b615e5ea0a1862a43e8b30e61549689d1611fc5b84e97a13a6399216212e858bb15e60c518b717a264428c5304414af92d2da624bd87b10225c438c318e304518bb1052dc25c5195241a4a2762f6af96d2d247c5495313b42d1701354b25a54c478a594529eb7a1629ea893d16f62c518af2ae2164582faa79632ae22c57a1622ea9af624a9f89b17629ead9712ee534d316314f2c2524dd885b0659c4793d1366995523e4ec518af13b4fca994b2b62652f03e9924b430c5b97729e5c4b088932a1f4979454145d955132ae84bca989793a4f4d313655c4b54f2ba0af8971162ec4d88534d251465dcb894d25ea594713e4ec08a4e8bd22e4b49e86d324619451329884ecc52a634c6194728a2644286997a4bc8ba661a6152494bd132314255172ba17a998a398620a2643687d2dd29))
(br 162
(k 5 22 0x9889d8aba165798922e9294d2be2446988709b14454ca6a660d3494652ce4f4ac9692e2284978c3)
(br 105
(k 5 15 0x13f4944d8c2aa64f4a19332fa5dcb894d18a2d4978948bd27e4b48588592d52caf)
(br 97
(k 8 31 0x48962082aa9292a62ce3e8bd10a4ccb495918a162648ca84d8aca16968b3a8e54c26ca3a4a28e948c50e65444a45d89917a1cc6296a11f2922d4b097175c6593b3065bce199b2e64a4b38968e66949295318a545170a89432169689112645807e9f89f8354ec5e89316a9694724a54caf0629924ed3325428e3252d16945d3d04ba7e2ec2bd3b2a625a6496f29a125325330af2dc2164ed913025dcb795310a53ca19612e2aca0a05892e604508910d6b19052ce25abe9592a2314c18bd13e56c5babe1253242b29f92921613a9d84ea660e242cbd414b698e1432164949da5a21d31)
(k 8 25 0x1911662ecd28991629295d26632c5392f0ca2b4428978b510e15352c147584bd15a1b42d8c12969f8bb0c909f2ec5994725257ca9a9e1925a8648a39465444c9334c4324a5a5e9d89791624c09da169293320a6498e18224a2a69d93d26627e4cca78c151c5d8a73249492e4d81629889f4b462887266254539420932a29d95b29a5a4bd8a7a5e5cc4b460a1621650896b0e2524157d0a120aac95309da1655ca9849aaa5a4be87f30e5649fa4a2a29985e8b130e16c2e8811324bc4b95213e10b27d4f2e2544c50d0a16314a88a112d654c398112d564b895329a276979332faa589d885a4a18c2e94d1524f44395912e31c5d92f18a9895e18a028c870f64fc6589f17631cc90aa99250936264b997f4ed1f0a985650b28e60458885b0ea59692b69293d10a554a690525225a978a8a6647cb70329921d517)))))
(br 146
(br 112
(k 8 22 0x7a0de15e4990b2548b8a9857856a7e6b84a96645cce89faba20a5b4a29a54f4c50af20c3044089b15e2cc24cd710e57c4153b106518a916215e2883a8a523c294a70294a75f46502950542caa83fa6e4cc9f87b0529668b8af34c5d435d3f2662bcc193e12e314c304789f15e1d44c8a52c2a58c184993e204528d328c2946d24614e2bc4fa0a1ec28d311620ba1f4c32925a89d8990c10fa528a917529c314b313f27c52c8713f34c9195918641541)
(br 107
(br 130
(k 8 23 0x32a564324d486289913f2c622c948af1c44a9752f41b4a506d2ed7d0b70da1543b8a3166d681f4a50a558c648bb34a62c1f55727eae8ca89faba9d8a7b1a0b30d32bc528c316e28cda922041922389322ec2dc9d90a14a2ec5789910462b2207d13f314a494a2c24a90216e11e178a50a52044186392e324618b309a1949d0a207d13f18462ac2674698a592215e918bd85264452d490bd56c314410954ec2886535a635810af27e15b2dc57c4f93645c1c4bd58c5254b342296bb85ba461a6164214952ea0fa4e8653222aa528328da6344ba1622e14958c859572be684b2a8e96842c910fa9d851d7d3225244a8bd2b6292368c30af48c9d98d17625d812c44b445cb18a7a7e4eca9975164c6859902264628ba88258541)
(br 105
(k 8 26 0x2a623c17b3045b8c91762a45988f21c1fa9618c4b523294a492912d45c45ca596d126216a08bb0b151c94a9e07d2942dd4b1364a53f054cc894a1743f84da4643863abe1448b867564ae8628ac9630ee5b4638b32661665bb2222c3d93f1261768b95b02c962d88850fa16d294ac9171765eca28675853d0a515926c2543e84d8c20ca254a51615b44cc3493a0c2ac98214b2541887d2643054915206152d3114b17414a30a8212a1649885f0de488c89311444c4428590fa584a496210e52ca098a5e8264bd13d1f4488b12625784fc8b8a915e2dc58b7228e1998526626ca3058885a9654c51d5f2d24a45f517096a8eac88b99210e5b8a9a661762be3183fb2e21c94a462969f97a28c71)
(k 8 24 0x9b0608af13a2144989f0e21ec6193617b0de6092e31cc48b348c29463a161765b898ada12d25d4104ba960bb2f44f8af0fa1442088f2c22dcb110e2544593f2a452c4c96918610e548bb27a1ecc50c11624ec8595a15a51825c8707709527ca51662825685693d1bc4ec9f9262766184a8a356c2965687b48c2a4510c10954fc630549468b84f49f2f45ec62a660fa5b851ca32663981bd3b14630c9191731c05292e608911024c45b8638e2524c18c50e6a5a1618e2da45c5195a18e3e8b72c4c9)))
(br 97
(k 7 22 0x2c49895301f09b16d2d4951761ac98a5a1f42c5370e225a5b83898a0bb2943e8c548c25a2c4408511822449887125cc90994cc1f4872ba0a932458cc52465153d08599226cc70af0b557c4a9892825b4378710c63142d50b2f42f6919b609496623d9100b49517a359621669d84f90b1a425c479361363e858ab618b2742f4912466b42ca58afa6349db023163165b95715e17a85ac22be14f45d0b2a62f5410bd9532ba3e94155415e388c931505)
(br 87
(k 8 31 0xcb0b32f632cd592934caa96917656cbb91f2660832f53b08327c4149daba35a518314658bb2fa8293361c2a4ac8d32faa588588710b2f4a5a6e14b34d3d1472fab682645ea822c4314a310b2b6294a593b1bc1f4cb0cb204b50bd1220766994b28231c9f843aa62ecb7082a8e42c34e9d8d36452d049a163065b95d0991bc6292d3045ec5a8c709b47c62a4616a2dcad03793e1321b42e89d15a4b45a94a4fc9994b17618227c62a7621649862a4626c2168296e1822d4b10b12b24cca58d34f43b92e16a17d34c1a8b314e23caa81496a28eb68858b2294bd1222744cc9d8cb0ea2ec5489f2242ec9903f94a32c870b52b42d49d98a10e2d45892e988be82fa3e9a65dccf8699122eeac9890e25e8c504e94a4b85e9321a69496d16d07d3044c4b11a60591465e8a20fa304751964a46296a1612d44e8830a22a4b49532b25053b05e959615372ba4f545)
(br 158
(k 1 0 0x0)
(br 82
(br 162
(k 6 22 0x1f4970c115f08258cc297f2c2564585411f4a794922e292ba8479222924c49d0652c4d315527c1065b90b06086152c9991e4a49d869a2e32c538bb16627cb51b94dcae8db)
(k 8 21 0x574c113a18457caea4619299860ac61369f85fc9f8ae93f57d8b1129685d8a311e4885e8914145743245da5a5485042c91f28c8296a0519825a8ad604244999662465b4c50bd0fa5741888716642cac92313a0c75b44e859246314c1584304c886495a14c5996112a2fe919052c41325180c4870826485d8c9087244a384152c31c699621462c43096a10e276589591346ac2dc648a657c4d8770a31fc2dcbb0d329c20c2ecc921c2d4698bd25a20c5387a3281763247f21c58a4610623c28cc90b71f4538d21460a652cd32460c71f4b10a59a61389b03119629c478d22c83254b04513e518b111656835845cc91520fa3785328cac82124622c4c8613144b40a69681e98e3144c88b9922d4a307703428c610a334c458418ad21c23cb10b1274974c402d28c5387f1522cc5d8414b44e87d044a5a63851ada314a990208f25c638afa462ccdb))
(k 8 27 0x519921921f49d13217a419b50ca29c548b115325c3240a34c4a703b21c608c52660a3097282a584521cb309732c3187304f20a5da765f454c4b96e26212e5b4a797d13a598b716232d0b09fa764c817a2d44c95d0da9d9765f44593e09d4148113323e302154969761326584b9162dd2312624616625c8295b30e29ca785ea6615a5888f17f1ed3b21615f1a4b715d1dc498504588ad0de6488327c458a5aa6ac852c9d9232d4439411265749b95918aa285183283e9928289f18225c5b94515a6382cc6489d21c518831221444989917653c5393f1622d4d326c2b4db)))))))
(br 130
(k 8 30 0xc737a508bd564c30d74f4a485097652c699330a519f1612bd3d1435242a85d8ce52c27ca49a92e656ccb9af33a9984a9a114a698579ae5d429431d492741aea48bd605450bb0c313222d5d2de4ccc51610fa5aa4618a14967ca9951574a5857a669d88f27e13d2665740d3295875844cd8116a544ad8c548cb394b27e978b0a820fa1b34ecc558c186579c253413d31c5797f1ae5ccab94948c5188b28e34c9793f2964dcc28b528250cb1a5a152524388b72a22c26987f1ae067d3d18691a8a2c25d8a114655d5f11e11632d2f0a2a928586b8638cb48cc51c22f69f8c393f4ec2549b8e158c58c9d8e113763430cbd29a24455d3d1ae23d851570bb4f52d45c019650a524ed572822f5611a65bca694942ca29753221a6c286598e4f49694b266a78618ae828581514a885e8af4ed2313d52c2bd370952169784b8d353c14297ac626e255870b1a5e4dcd694f30a34d41175564314e127e53555)
(br 150
(k 8 25 0x35c5549729e12e0a325e8b98e2cc29cbb17a30445cd729436c6b89f14e1a95a29206942c5893d28653c53923296245311762a4c9028d17176568aa05685687d152518cb0a61dca52862853111f29e4d8611d40ea8b89729647c9d1231174ec95050841a622a4658b1146528751b62548b0ad1234c4b28d727629caf11f50442cc30b196d2822ec498bd25e2c4538952b4aa92322e30d290a68c32ae29452458a4651c9fa621764a8a3a9e5042553b0a7aaa48d290af4bc2ec4a92f1468b8db2d41574c44c5232fe4bc9f9552f45088f14e2bca7875252504d3)
(k 8 30 0x6498614aa392f0c3176af8b1a529e9731a6524ad94b1b629ca993b2ca5049b83286b84a97a5453d1ad274458c30a165c4886192e0b8a8a1b46189d0d313a4b9d1171704d88812a22f4c5065644a50950b0aba705451861b4a8aaa5240bb4f4c54c41332dc948652be2657b0ce30c57cbb0fe31c830998c3314c90ac94a35c4a8bb2b654cc28c32525d45ea821922be4195a26626ca73022ba9d89e8af3852306495115a4c4af94b12235c57a3ea68b08628c30a213f34c57cbd35d3d14553cb996929a58c2a64aa823242f5310698c54f43788929a5056d0d342c28abda6e29c25e4f4a891f2624fca52da53cb990b29a14a649961a6418cfa7625e55ce1131192384ad1235241449145c1743e8c316d2bcb5))))))
(br 150
(br 142
(br 152
(k 8 28 0xb71748b8632c59d1224ec449671360d42e25aa962ea518daa9a1496758514d65414eba87d1862285ab6214a5343e8aa0a52255509b1d414a146ce83532c6b8b10a534c328c73623244886945d2843a91a09b8fa5241a85913728d4d2f421c2ba5ac8d176aa8651461628b8a7192064896d58a484f11e2bc9f82ec8b52ca38aea7653c8d08d29c2349708d1462cc5d8d2528a588b28e53cb38b6aeaa1866432aaa2ec8b9652dc22c8b9ae14b324b52b408b22e28ca197a1543f87916629d7514225c5b87d18632c648d31c404e11a3495a6d85944f17a324b19930c90faa58a69a616a4b83c8d31c422e3891a1a64383245aada528ba9b60f49d)
(br 105
(k 5 23 0x5a87513622c3e99d2d22aaac9a332a06abc87b0e228ca69b130a6446491715521c4e8b1)
(br 94
(k 5 21 0x2b42eca586094f14f2c47506a1762294916e1942991714e4696507a184a28a5091414648b5)
(br 86
(k 8 32 0x16d14210e588978872dc6d8528ae94208a29652ae2296588b29b63e8529460c104f4bc2094a50c4487f0e2244bc9650ea1943d8a306f31c4189f1b62cc5c4af9424580a59225291a2b65890e5d80caaa8755745454f0630ea5da462960578d725228d2f294c388f2f21ec4b97b27e31c3a9b532a58c4198504d8972943a8af48ca789f22c6d8b7306a48468db1062c44f8b729c1824bc5093b2941a84b2ba1444394d32a5a45547f14664826e53cba93b31c488399424fc234b693b14e5d94a167524970e2654b2a2e25e3241b4c11b62ecb5)
(k 8 26 0x618c10892a21f41754514645c22579362204c294a2965757504894aaf851aca1652945b98532431c9f9b13222bc5d94b2ca5c54d07d1823a95516a2c429c32cbb2521712521e5552942c6978bb27e52c539592d2644da8a31b6608534b5122bc8a5b0a1945350508d1744146093a2b614aa28d715e6d4c28db10e28c2ecb18a304896e29cc715e828a18b752c1590d4a509a608828da30a2a87504d1fc50ca58c12be2d45793a30a4d85ab6213f2342ed4315e31c4b8550ea57d4d02d29629555524a10295512244e83e96e3044905789d4147109d860889116574af9171fc3188d042124a52aa2c56d)))))
(br 107
(br 134
(br 94
(k 7 26 0x8595e4cc42c42c4f31c3382cc978c715e0fa5ba964fc9992934c24c4f89515e0b3126a59a64a48b0cd9310d34cd4b1122b4468b10f4182469231924c494a9e09e42d1708b098a4a6987d2525a49e9551122b46495213e4cc216a59a6b8815e588e2494489914140c11225bcb188327e699313122dd250b145ca393b0912a44488f09b1524688b94f5b421c8b08d1a6b887917141422cad2ec414c3)
(br 86
(k 5 19 0xab93129256c949911221d4b88a790b2c43253316545ca883492a27a458a91262ec494b7)
(br 152
(k 6 22 0x4942dc4955933e524b116d6144ed910c945c448a928a59ce28468c721634c32525043a4a234b896e28a4495d0532a5751656c431caf0b72cc45cbb0c222c6193d)
(br 70
(k 6 19 0x13306f15e6390b10e28c126b7a2e126648378925884a8c925c514532ba0fe266b783b8e62bc518552ba564b717127c14ca90304450aa31d172ec18245cb10d2244498a31521548295d13e3088b)
(k 8 31 0xb32543d9a64fc5188f15114f414545592da28cb728e1824150b15157431828c8596e8b8ac8c21a65d82b9521769992927606748c6095723e57c5650b2da1b44893b0f614c26c7d28e23c564175052dc4484a9521fc5190e22c2c4c306f24a2443b95927e13f1764d98622c3488f0b12a20326993a22431ca90951862e8af0fe1868587d1464b821cc12b25b49d88f2be55ca588b2161fc518af5c41052c4b888725216e3b88f136698af0de18c308b31520772c4518c131c4586192e1d4449261a609530c498d318e4d9170c342c458589765743f8890752a4518b720c2c44b8f20711055444a8732741a8490fe174458a30f626cb88b316e4f8589332e245c4981c5592ca4ccbc87f27a5a445d7111e69869a7e2926389993e22e518999865741c4a90411523683e96e154c9)))))
(br 130
(k 8 33 0x5094a0952f452a2e17a4e8ada8a05096eb190b2b6514c309f18655ca5a464ec5356905e92a948389911a6a7852af22c64fcb593b12e2bc4d9432ae16ea585b93a31c69885a52195410698e245c638b71462ecb115718e574a59490c22bc2c4329a60a534cbb13e1226482c49513652c8597a1462c428ada1a6d48528488bd6445189f1921447f05916227e4e96e03d0b71864e89532625c2ab22654348b4ada52c648e208712e55c6992f12631cad9692925343393b14623cb289f15e1ccb10ba1d4288b193a324d49590d2bca4a1410bb45c919425b43289716222c4a8d30952f46391a0a55e40b24e8910ba64cce88d2da30c4a8bd504208a5ab224a4b923252574d49711422247d05899230c578b718e22ca09792ba2ec328a511a1f551)
(br 94
(k 8 26 0x10e2bc1bc28e459330c61fc8709545c4f8930872be918bda8a46892891a6645c5696e08910e4186514a554ad84911623c2e96d25e4f43e98929a2b4a903e91712a48c8d07f494338f218e22ca2a861822244688b22e8589283c95a14a448710c707f26c97933166274c112f13a3388714b254c914b099a7a8b89194b2aa4c4c494d53c5bc8b2ba42c48c4bcc890e20caf88b22e42c4982793a2963e85d8f623c5b8a509d0a484b2ed2304f296378b1a2e42c9f89313f11e5b82ed5925e0d4858932662dc6393f0b25244794a1235ecc796922e4fc978fa6089789b1661643087d1a1294208af0baae85885d8e2296528af1225753112f296292918254bb5642ed6922e5753d4944c44c47111e0d4469693424bc9e952125182534bb091976a489d15e23c4986f2862ce534a2a9614a52c7d13d5b4254a4a1624a5495d262a084aae212a262919552da449a608b9764cc8d1a612a9786f0f257529)
(br 97
(k 3 6 0x57c5e56d2622a4858b7)
(br 93
(k 7 25 0x43824645c3590e10e3c85708d5b4a50be50c5495a5142347510634c45c6711e01fc4d45c5894a1dc4785f10634c7b11722434c610e214a14a34ca08610528635645188f1943b88327e5b44589fa5e1e48b8a929a1c4b4a4a28495008a4189b2952514623c3888911a5b853)
(k 8 29 0x85831c9b09542c4193327e45c24ca33042a83e95212ac49490774c43247b0972bc598b706389b1955e4c109a164c48c915e2cc5b8588fa2be324bc8b7166a095d34e2a40395ecc128248c5995d1222542c94f0c66a4610b35246ac9989b18e48d310951625ec4193d32631c518a945cd309997b48c3195f2ae4fc478a318e1ec1fc26cc74944956d0a527c31ca128607547cb582b05291a28cc70fe45831c8d13657831c4d8890621041b94a12e458450aa194bc8750e6594aa93114948c589250b112e50a161492da48caf90b16222c9287331d170a5125304b31172462849315511a15e5296e16e54827c8b98e2cc4988712a11a378af923286234a392e282545331252a2cc82a52555c1c4a383ea462545892f27e45c5ba3e0de1f47b04528c4942a57f142544b892322e05625c5094a12e5884506a2550b324ad))))))
(br 97
(br 93
(k 8 17 0x26c16a4da0a2a44953d1b61124384945a8ca2bca88a92c423c494d52542d44197a17a1365b8a90ea2546d8a11623885e9052ae57d4305b0a7aa22e2276ac9364b8bd20a27c2dea79432fe5ed230970951aaa788f20c5088296a2462a4af1232dd0d057a1a414285450d521c3555727e1aa414408a558c304b11232f45a94d4a4544a18a120a534a494724a2a22dca097f2e250d332622d4b693f0d524a0ee27cb38a126c8284716a2a425c4d8c1162194508b52dc51caf9590ee22c4390616e12a2c47114216e5a9571524140fad628e578bd58d1f0a10ce23ca687121a20cc7)
(br 99
(k 6 24 0xc48868a928a2e9650ea5d43c94d06a5b440925282304988650c12a24c45b8b193e52850ae2123414db15d55420a294c92861c42588b0e65c4aa9622240419521e4479491c5052de554bd)
(br 87
(k 8 24 0x13a12a11f2550b2aa508c113d19c1d44fd0b2a260c9986450b1968f9450974c425c42d1f21c2589e8ce18d2a4a8a52095565250504a9254b7a4612a28479354544858fa10b25c3a94a0aa94227e86a164dc919332b64ecbd891aa24181e4918870ee4942588f0d66a96e03092e19d0d10d2a4b1026a1a42c9186f29213e18c9d0fa0de42cb79491631522469e8a72444794d254122bfa4a21658c498890fa20d6d0912c458c5494a141216b196e82842c7112a1e4b797a20a28421658b06216ba8892ce16e4f84f92a574b5)
(br 51
(k 6 17 0x1524590b18904d9622849ea7e0de3e9230b554411e5a93d55c244791b64b8508b32664c4358a71163889fa862164cc8709fa0a21c4789f1332cc5a84ba161514cd2312509b434509310e212cb127420cbd)
(br 90
(k 6 19 0x5496232c2550b09b2dc2c42f25c2d88b0d605092e0bc3eac64350504d92a1944486b097414509911bc2c4750f212e26cad8790d64ec4590523c3255d09616e4f8db)
(br 94
(k 2 2 0x48c83)
(br 78
(k 7 21 0x13320a544858a1aae1c49712222c4fc9f09995725d4701f5b450c5fd33216a286853f10e4cca285f14e27c25d470e620a3895213b4f40f8b64c45bc4f440a7e1b64591705ad1f25c3795f5fc20c5f21627c4388296eb180974f51f2849289113e224d511f07a58c9d87326623e6089d92368cad845936ae8af8b712c22c35)
(br 80
(k 6 15 0x43448c2a53f26e5649888590d10c5292e2dc48d3313d45ca189e95508b32c2d9230b190d25c4384ba0a858408cb1cc504565234cc57d3147c2168694d2c41824b89f10e2949b)
(k 8 33 0x12a20a8f86f04da3e4ccbf8a728616206495f5ad0516b2463a99b1ec1c57b1061e431858a8a23e6586494e1362c4c1129246aa8ac91e12248ca497b14eab8db09b2869d86488f24a20c9d9550f230465a16133244b313e0a949499943294951120ca9885c47113e494a082094a5e4988db16e2247d0950b14343e8db0f62dca693118230807b4fc912e25049889f11221c9d8472a4608a716623c2a265a661312a499a1a14e2946f10d0a928a9993b08e2dc5988f0951e4438892624d89f8afa1a4c4a395713e48d430a4aa2244609692622dd0b354971330910fa13618264a1a0d4950961523a88f96624c5b8565712c6294a08b709624d050a512a4186b1b61e4438b62824141c49f0a0a4a4193121a136608db09fa1a1c4528a90961e49887d2c44cc6a89f21c8b)))))))))
(br 87
(br 152
(k 8 24 0x5691a1c4928a5885885a8e57456a4a25c4696a0d66a8ac8928d551d0d086a964382d54b55c27d4f01f4bd2c6694548c710e5646aa969b8a394108b18e51ca293742ca1054a8e47c47c4b29e9985b46a91a2e22350b1424f53b1472162d55105d89152c3189331a434ca8b2aaa1465a8a107d294b38a29622349e97134c1c410b5d4b2906574528b72aa34c1a8a3a92035705250892d44e97a176b3856b4a15a494548d331c1c53d05aaf62943c94e16a658528cea8ea884ed5517a28e29cbb35523)
(br 157
(k 8 22 0xde26657429c9129ebd94d058a1a2b4a586f62427ccb1050a90f2588ad4942c48116625c434a10b693e5ec538b131c14e5489724c1465e96a24a528998bd2462cc498a10c22d4d50b50b54944b8a51713550b1631522b4b894f11e3544692927a59c50a820b1a1648c830ce16a25c91a8e24a3a8b4aba1665d85889311a9e84695a284574a53042ba868a71552c6528d510d4cc574b513d20a554a69592c651c5a8d52da5fc8593725ea584397622551)
(k 8 25 0xa709b305230c14bcb2941097982b185a9120955557112f53442d290954145545a90b20a58ca694212f4956d05ba4a9f83040b259a822a4cea4a25c469711424a482a8e10548d5112f4dcb38a8830452af6625711252dc48d472525b53d14718934c1d56d15216a21c1a8550fa1fc4e96e182a88a3a162ce51d0505b8e25449f33a25e928388a12a2aca1a05a86f47c438a71822cc458a951c2f559126594ad93f26e534306a58b516d16d3050d0a164422cbb2d6978b38539914bd3315926656c625694944145fd4b11aa089992f21a52cb58711aa24a644b7102284949a625e2d69494b2fe4dc499832b609699aa20711662dcbb07132c4f90503a9226a8658d520a5084d97a05b97669a8212a2f4598ad3042f4c748d4f)))
(br 82
(br 157
(k 8 28 0x19614252c3545691a5d82be3295a24c598892626382347d11c544551474cc57c5d8350ad31c6a9361aa2be659520bb5046d9312b20c210e27cbb0919765388f1b61aa5993614b2be4fc3d9365185687d04389f28d3127a24431aba0a314b26c1fcbb57c9798f0bb136318e60452ec21ca311e162828b51541a4cc88128a574609794cc2c4c29991aa2f4998912ba5ed8906496d52cae933262624489450ca204449910cb3545e8bb1625482a4988fa1d42c86d13a644398c11022449197b16228c22827c7d2624b8828de0ca5d84d912624c749412c244325311312c460946296bf81a84b12edba1618e27e28215ab1aba8586108d2244a8811621312b53d1760fa1766388905a5482b5312ce4f4308955c4998c104b84691e48c6495a2aea797f12a2cc5a8a954424ac69aa2851709b0c757ca7a860971421bc82a463545a963146504b693f10b57529)
(br 148
(k 4 12 0x2844f52334a6845190b18e2c45d49ea0a2f454941)
(br 130
(k 3 6 0x5241425d5712f2918b1)
(br 162
(k 8 26 0x2be3824a8146bc92f27e654c12462cc2c83912a154448a93320b25e42bea594f3665b585112332ca897a7e0cb51d0b15f36d4105b8891b6af979266282b58b18db1f434c5a97a9880e5235240c12ed5f1a10045a9b92da1f4bc8a92c525063544255710751aa5084a8b192f3425ecb595b292929591312c4b388f12330412f34cbb2f44bc7d1a32840a34c4c5aea5c46a8c111e2843e95113e292b396a24a1f4a903292e63a2e14b284254bb234544b89550bb30589)
(k 8 25 0x5d8b328e1128b93f08fa462dc29c2dcb131c2c5371b62cc11609c8d29e24c5389f07a65847c3126eb688b946568488d50b236c588a30c216d45c16e2c86216c3485d9223543b88f2341686d8a71761843b8c64b8469171232c4998db1662ecc908b0116a595a8f93332c9f8919764dc5388914f36c5186126c52ca914116318d13f58ca098e51c418b719659d1729648c298611162a41688742c091a962c43f57c518d50fa5a84b88f04931c7513d10e4fc5887d1460fcd30a595a47c518b526e5e8448b704da462dc4593721c3a843a1616460cb10bb0bb136308ca1625a85d88745c52c5aa8e06a1dc830871624b83e83f8ee20c790d3296d583c8b110e5684b85a96e0bd51d4b26e1526589b2f611751c2f54b31685814d1715a5881ca6651857cc727e2ecdb4942c46d94b16a2f543)))))
(br 77
(br 105
(k 5 16 0x12505e976324658a710625c54893142274478d521c9b93f)
(br 152
(k 8 19 0x919165e8cb05d83c8b348c5ea96534b505a9763f8db0bd16a518aaa7e0c948c9d0b707948cc70a694616a5b96519623e63a162aa25c5d86596ace820cbd51428c28cb70e613e4587f145192438d58f20962d4cb0b725c49865a1614e1e4c71b69285d86f16622c538438ee2469e9472164fcd506594b08f1d463aea6c43f89733a32432c518b717a5a8a38b515a5c43f99d2ec296648bd07f0d22f43e9462c4324b517651457d230cb185251710a74cc63cbb0871fcc393f3550d)
(k 8 22 0x538ad3245a8b316228c608204c728a2545ecc116621c4b90552c2f4564c957415a48a66928a109287d12a204ac83e942184c913e24a589910b11262844f96a16a948b8a662e2538308a12a428c49aa286828cad36c324258bd12621a539aa15125c4989d1820fa6d85998e2f46a94116a08d27c5a8c11aa2f45887f10e36cbf94e1bca1a4605921a5e48294314658ca72ce2cc19cb508752c21c9709f31c4cc8f10d4bc14e438c70dc9f8a114f11a29c449411661fc2593f08d27c478a09921625a8a1184bb)))
(k 7 21 0xae8c71522343f89d20c598cb14e24a4789714224a5682b4bb2aa494498d31940b727451a4a166388a114e4f43688d3246d85e8a727c16e6488f10e4f4494b116627c1c44b97628465a3e0bd324448a11d410e3788b85490e9985da7622e23e508c224c8585ba4622e4593704b49434cbd0cb0ad2ec6b1330b734c9d05d9922dc2c89d11610e358bd27c13e21c3496d13a9e84f24a24c5b86f29cd5)))))))
(br 146
(br 112
(k 7 18 0x5984bc6329c5794b10a2a4279572c61eca98a310e16615527caf14b21c5384eca351c22d5309f5f429c21caf10a4f52304f9460a94eca993d2bc4281e85125e5395a10e28e4f9ae15a35c650a30f65bc8f8af2d4bd03798227c6b92e27e2cc10e5ea5e09625d8f0b348c1ae9195e10e4bd530a32964bc57a7610eab83797d0f25bc9195312e3d98a0a984a966bf97327e61cad96f1822d52f14e2bcd3)
(br 105
(br 77
(k 7 29 0xc248cd71232b65fc2f54f31e0bb4c46529a2469e89d26e2a6b48ac8f2438831611c42f4510a51d414a978ae1461c4af12f5ac5850d12f0609ae438a72fe2bc4b8a51060ca20c3b97628a2b93f2c43049192225e5a858a0a0e24c4d50bd15b2f65644e9912de1dc379311820dc5390e31cc793f2d66482a6338af2b64fc2585718e61c82a5e5ac98ac61234c47b)
(k 8 26 0x2ba0ca1f4868bb16b54c4193f4c4c797f27a176978710ce08314d2ec65a8e31c9f9a72d228ea78555311312c431aa64f451448cb0976bf82dd552c63585dab619628e58b1e16e19d5ed315ac162176aa92256c2dd614bcaf05889127e434bd85b15256cbf83b9765ac3189d0bb1c45156304a962585532bc2b8ea13a2d42f47d27a314c112332412ca996b0ae19c2f8c715e20c5489112e23c9f97b0bd18c52c9786f29417a2dcaf1061824789797625e43897ac655c4f53f14b53c296b7a6235810e5997a1dc4189714a3049f891af63245192a13f23c4b94716b4bc5185b97615891ab625e1d82b657a464bc5b059a5e09921c5193d2d6529166b82a65e94d0eeac87d146254b490525e4f47b))
(br 98
(k 7 20 0x988bfa3e5d4a78ab89719f1cc5d54f1572cc52d310d716e518a68791662745694b14615735d3b6bc4c4a532413d4504c4c95645189192a2047b087192265371596049782dcaf0f63366196a14626c3e8612f43329198214a69505)
(br 91
(k 6 15 0x9e86a90e4b85796a1aaa684f93a16a28cbd06313e5344b93f2ec2c49e88758c4c4ad1870d2664c493f2b6304b48b115a26e9e92f3241cc918af0632ecd715b1623662c54f28e20505)
(k 8 32 0x3284f4bb25448d0d105274244d50a55146445113b2b425cd717a04a5d4bc8ac962574c90a718e14a91830c4ed2320c48d452625788f09724620a5d88b1664382bd23584294244c327e3d89d86189d53c8f88f34a4c4ae99218e2945686509730cad85797622cd70c314d0914149533a09c27d2314a304ad98729614a0c12ec358af2f452ca30f21925685e96206148d0d0af6b42c4a5a9a13a1b4aa97935a5d4d08bd21a09c3e8a52968284e83784ba9a52c5192a2943c8c115ac0847cc915e51c61aba9d821d2314a4f4ae8ad064a4624465065264a68318af2b658c3e98129a2942895318e5bc2d94729e4fc4789f29615c3788b1865e9ae0c2246a99ab0d625c51a6218641498a6e13e106579371324a45195929aa2936bd8648911ae48d2f02ed7b27c6247b20a08f2bc978bb14a2ea648cb2c42544f98614e4ecc10a5204b5)))))
(br 134
(br 145
(br 112
(k 6 24 0x51cd29ab3326bcae95131e274a72fe18258860aea1d4419670b7aaa6046095e1626b90516f31418cd50d715c2f87b)
(k 8 23 0x32a5c4ad8d08d095e17ab08578bd11a554b9ae22aa38ea3aa2a29912ce27a5545ea960af5842454b20ad28a88cd8af515490aa88316126caf22e31c2587b0af21c47d490de27c15e305453146942bd551aa314548aea8e6ac6194b2aea88b894953d3b054a8a2dca791f13e292a89912ce325811610c0af6296a28a94ecb7b2e29e16e488bb34c2c25d94f2ce34c5b9512ee54c276488c516e27c4ec692a65a54719b2763157118129e5d57f4a433614eb79675ec2c4c313e32229c54d972dc51ca90b1296a885d9a6324544cda9e988275991321d4568912921220c25d9a69785792f0fa4ec4b94f31229ec086999223e4c95d1862ca5b842b0a1625489e9955542e29e9812caa88ca98a2fe2ec584608bb10e69846ab653c5ec2d89d10e2646390629e4b8a9b2e276a88a4986a28628b715a2cc648488d62f4ab93e0ce15e4f8c90de2a2a7a62151254b38b70b621c4ed4f4a4d7))
(k 8 23 0x1ec26cc30534948de6184084f9363144887b1869d94341409b1bd635a44ed2f155102708c0882a525f458857a5e2b45d1551865a4c91811c2698384d323e684d715b1ae414b70d311610518ab19612f623cb39292a26193b16e8b81ad050f622c659772a658c9d8b525e5ad450518bb27e2751f2c650c6285acc32fa5ec648a918a23eca92f16e828d31c21aea2a7a0bb34c9d96b16a0de6493d10e9881525e8c11962ed2920a2dc414af09da0aa8838529534618c928a4c5470534870fa2453b16a684a197d16e2bd4b))
(br 107
(k 1 1 0x129)
(br 151
(k 6 30 0x5440f65d9172521d45b89193e5745c4890911c45254b2f23040a52dd891a6508b8a862925a89d5146291f2825344f45755529a524a59452e29d84aa8e1366483245d8a116e5c4a1a3eb189e9c2564b08ad)
(br 86
(k 5 16 0x1550910d2694a8a4618a1e870a82664a1a7a534324a12924dc5a929)
(br 74
(k 7 30 0x6244ec5d8a31592bc549b7544644a515145c1b75451f14e2857b09750c47ca8ae252c5454f4f4315812528282bc62a0a5e815e4d8c329a829732ca5d4509552b2604a0a9251c47c9e9a90de58c1c5592ea5a4a494b28e294d51594dc504b51a620aa282a44f42c5552bc528625715444085446aa7a9d8cc94233a94a0a2d4414a898a5052304f4a11455443888128e2aa94a0a15e53cac9471aa534529172f447d6314f324a0afa27a70961)
(br 148
(k 5 20 0x8b8ae9712ea34c5d8713625dc9d8a7aa26045e949414c888f27e584a68b1)
(k 8 26 0x19d07117128a6243120ba5288548c8b942828529452d25d89dac65041f4c90a728aa1864aea14250caa882a3ed282dc8505295530caeaf252c264918b314e5784d8af246488618b22e2e0aa2246246829a61171f43252314a4e8e14f4a3864cdbaa2234ae9812e22e28b8e11122ecce825d551a619629caaa469885091728634c369812d22ec469852a23244e8f21172dc45cd32a250d4110524634ca397a28615147c69a62a68684a8a0a27a8ba6e3422768bab66a825cc30828649961d4ce86930c518a0aaa52c4c4332504cb0be5a4b09754f44e8bd2ba5c460a762ae2aa98a9e8f8b1ab634c13134a658c49426bc5e99b1022e234a5d9511c4bf8c14f4a0a461234f4a597f2c69b8a0923296a283553151c7098a1412849893b15e2e26845889b2c62745e9312a255417a4d8cb13d2ecb08c1234414d3514324829692ba3051f1c2a48a28a4a62384518aea3e2c4b5))))))))))))))
(br 133
(br 107
(br 111
(br 95
(br 94
(k 7 15 0x4895a2962565c545083555311472545c4930ad4a425694aca09a256a28512fe254309692c2869051432568a83884e8ad2aa245312d25043c898a1a2dc28628ea992f0ee9882d0822dc8f8ca0ca3084992a09a254af9612ad25)
(k 8 35 0x1712642b53129e5142b52711f5f44690512723e1dc3087f0e21a4b08832fa25cb489d11a53ca29052969a84151f56422c2349d4b426a504ab2a44c45d0c5aa249c3889621a5b49884ca929485492d14b12c939120d63e8a2826a8f95f28a4a46f11e5584aafa53c23d2728e0cc1f96b0a61741944b0ee0710de4591a25c3e9420910fa508f613525a1569c9612628f89aa521f4a090e2a622c50c93932498a092d14211a9a84eaca06d5242695a414b705b95a50d1509126219b1b44595a12422c710ba1d43b8559520721e49792a2be178418c61843e8af12e1ed250988a102c8ea2ac7109a5b44a93a5541a4411551843c9510a12444c84a84a952868b089328e142958fa09547c2552b2a224cac90d06d4d48a929095494988455244c45450d2dcc3))
(br 75
(k 5 17 0x292454951521f49892521a6194f12d5543588f861a4a1f438947132224aa915414a988d032a5a568af)
(k 8 29 0x2ac22c5289692910d55c4296e5ec4c89f286a589498e0e258441850a3e468558d612955d6711f51c1568f94710a6194f0869474b55f09684c4a51e54b2be31cb294f49c8a89787932218ca989f36e674b084e9815a452d5f4942941447912f2dd8315e15212227c458772748a8a515e2243e8c75644c4438ba4ac58416cb08373221044396b0661b43987f0ce1e4548550fa20471122264a889b15a2845792a0792844d49392a1dc1a4ad13653ca38891754ac494b709f0932f52f0b72bc2621d98e24a2245e90624a8a89691a28649cb394725e53caa93115e2dc56ab2a0824a4889f294409532ce51c97820a5a26cae87111a0a54944e95617a57818655850a965ec92a92194389531252f51f1251021c45597b27654ca38af1612f497a72514a88928fa24a2f4c7094a3e4c8604a8a3e244a09452722346387d55444830d4945505)))
(br 147
(br 146
(br 95
(k 8 29 0x13a0978f24c4bd2be1bc9a87f2824c8ab10d2a434a989790da5641b52115e524b09690c2384a08ab23c5242089937e5a4a089a29a4c5910b72042c4868ea0a09652b253ca69532dc6709e16c3787506723c3687d15211e498d29a61565798a09896e204339372824e9a507d104bc8752445844e419d3125a57c9a947102368b12423843a80f24c8da37e629352b2484408e11621f84c84a32423d911c40fea586525a1d438819c9d11e174a283f126a09371a62985b8931928a81fc418c71665f4d68790c68691515e6082a4c525c25c5493722a204578991561c4598c50ce4a8628ab12a1fc4b8531ec1f41749926a2425e8e10c70c664826a5e11ea584787912c2bc488de0c957c298e11fc18c368bd12a3844c8ce0fe25d370bd22e264b70950c6264628bd25e4d4598c92acad)
(br 105
(k 8 22 0x1626092652c3b81d4b114a18c2b96620c4783047b1264c43b8b11061c4d2ab212e5494d11711e504b71c210a5585044d2725244893108260c4185d1562cc990c72bc3047087916e25c3b8b329a434388ab1928a8478af08f54c5984f29e12a0e6264d1966134dc94b18e12a5783e9b71325245b94f04e2745591e9781b52f18e1dc4198315e5897a18e2dc2bc55c9916e504c88950bd5fd4b12e1bc6494f48423c52c9312e1ec11e55a421321e4c714b2141322a43b92612c2b96f09a20c2f84f30657c558852f41343e95e18e60860ab21522ac670af4dcc5)
(br 100
(k 8 27 0x18e1bc618771061fc4b8a926214c3387b1565645f4b103d8f24bc8b8bd18e4dc5489d09b12c5585249765c4b467097174254571265685692f3145046085698a18e5e8670b361c7047b48415a6381984a92e1589b0ad54c4183a986276279830c745c3b99910a12a558568ce1c43f92110221a8a83e97a1562b4c50952a48f0c106092a11e25c2d86723e61cb10fe4842b95a2f46305888f1f41fc9506362c1f5830a611e2e9172622ac628bd07b07f23c2995a3222b4b1a5e5282ac7913a0ba5047307f13aa593712d2c4b7)
(k 8 28 0x15a57ca5a5a4544c84f2d2504c19353043687710215a708ac817c57cbc8c647c2c94b2929689d1322043684b8fa45cc12fe16ca51520af52c4197a1262b4619914842bc5284992e1ec4d88f314454b30774bc5b856819c4ea4252c52c8f12a1329b92f06f12e5798a07923c5689123e5fc3d98325e13a5b8650ce86897a5a29608e9797a16e4bc908bd2cc5895612e14a3845489912626c578bd254598fe0970de5889b2b658c25d5f10224c5991f3262144c814c1f92e9b89b98a2f4bf8af2424bcc7))))
(br 151
(k 7 24 0xafada2bcb4863264da9912fe56ca78ad1662548b9151821f41a645d730b352caf88d0bd117254be99216e9184a97e16eae84e98a2a42548a95a12319cab12316657cb192916e52c9906996e2ccaf09193219c8a8ee1622464c8c615e0b65f8d329613c13d1507345c8f0c92d248c304d318a638234bea9e9aa1a1a62cca28a4ab62bc639511362849a8a516e9684c8c13225fca689525a45541)
(k 8 23 0x69a1a16e45c9889928a34ca889d0912962b50d1865f88aa820ad454a104ba1aab8a690a26e528699291594547914523e9082450d25412a0b3264534b72fc4d8384af23464a1a4dca085b98a12a568b088aa965289481f54b1868a9420ad2fd1f095a2aac89aa4206192a5346396d16eb38618a48b753c4c95d2824854b23e5e98212308b84c9170de2dc8d29a30cc15145697f2fa29a55d3506185b91ea2959262648753228696222e4c45e87d0c32542dd0d4b417d4355f1a62f4c192326e504ab8c88bf324508628d32dc568504990de6b4ae9234d42625043e95a17e86a5a15f2b43e94516e15a86ab217a428ae8b729a2f5210b129539)))
(br 138
(br 105
(k 8 29 0x14b14f584c08a50bd5acc992128210a1e42969186f12e2a4498c25b4ac85e94a10a1e82f4415044ecaf3221441bcbea421412425b4598af4bcc704997a5f8a09920a552d370c510a3d8771c2928a791a25a4bc959370c2574a09952c221c4087d01853703e978a588717a5d42684392a25d250a61fc41846a925284b91e484a68bf3042424352f2722ac419172524b49a9452ee5645296d2ce4dc3797119203c88d5848b9372ce674b294d2ee4e47d2421bc409592da4b4648e2304a08650bd5248296e14a18a22c70a1a44818eb089f15e4e4a491718a564968950da1eca514f23ca1)
(br 99
(k 7 27 0x12f2f43a9492fc648a523c9b8b312109bae264834a8225e4d88714a1f44889a92129a5642fd492d65049d94215d2b2504a4afe17e9290d4b422cbd04b48cad0e113e5781f44dd2f28406f0c645917324348910fa1ec4395a2cc578810a124c9184797e534708c30c92f48687098a608314509822b4970c912f4b49d83ea4613caa8c50d612253460a1a2142fd3515526aa081bc3e942191282978bf3043886710a3845e8a1a2e53444a6e46905)
(br 139
(k 1 0 0x0)
(br 179
(k 4 10 0x3790d11e2ac3849b83f1522cc5589f55c6494d)
(br 96
(k 7 28 0x45a96524c394124a4e5372ea5644387b2f623c494c32c650c95824a9684b12b22c4388307f4dc4ad2f28224aca97f295571c212e64857a4243411a4b4af2f419225e324a51612f44b86722c9192126c0bd0fa45a9625c8699514b2b4b30ad12e18c3d92f10e534b087d18a5f8b7)
(k 8 26 0x18a504b7825cc90458850aa628c90c92f4ab08f19c3e92d12f192b184b8969863142a9870f258ca504f952399234941bc408871c224c3e89f04b2f4cf97e12e9b8b794212e5988d16e2924343a859102414ac92128216e2963792512e6285b95230a31426e4fa0a204908891222a4968971234347d011a52cc7a0a2acab8610f29b8a50ee5b89ba92564319212842a45e87d2924b45091612f4949597e0ab494968a112f5ac7092a256b18b32bc20a5e88d2425645988728657c4a8c917e30c2fc8b1fc2822dc4997530e524b190d12e579231222cc5e8ab1922545f9210a650c29a26e62821d430fe25ca121a2448b0fa0bd22cb308d28257812245a5e57cc39952b223ca4943242534a08972fc284b717f5ed4b04981444b324a48590e24acb092d2ae4dc529811224592315625d252b42ac568830ce4b4509050c52547b))))))
(br 144
(br 91
(k 7 34 0x368fa3149d2b613aa798107d0ee4c83e8fe204328590820d430a4a5e4a296d4149193125a324608831525542c20fa29e132b68832c64e43b8792620cc1f5532ca534d352c6e541069a962a55514f1a63f96f0ce4ac415774940fa92a2e0f26289b0ab1328f97a2621f49687f2240de629422b442943)
(br 130
(k 8 28 0x18eb08a5a860c713a2144586908f6543b88127c31c4b47d2c43385949f162398264b15dc53c9b06d17a274ab0851fc4ecbd94128654ca794b2cc0fad48a796213a604992bc2742c48f2a6574970698e21049588b32a50c10447a9e1a42f5570b125c2fa5e95e6a5bd09938427c4284e956aca4a2240d325457a4a2c43145e93212a2fd4d28618a4b869ace1568b8a5a3e286448b35b434c2f40425e9326343d8810bd2145897d1474d496959495790ec9612549c97d0f6574a58578629324d44097d1862cc6484796228e3d87f2b29289aa3e0faa184a92e17a63815ec8932a685e8c72142640c76a4bd494c887f12e3282bc698794bc618c91061ec428972255512d16d264a1)
(br 98
(k 8 23 0xad92f0fa534a08c92b209916d0d61bcad3325354b0e630c264d32829a834c558c3284c38e264450c9512f4ac4191f0a795719234d3525c34c4c87d2b2204708931860d31b4ab0a689315a1b4acaaac388519226c15645825cc90972643895a2fc2785f98e12e2e86d0ad1cc1e81f499192698698a21161b47952c1f418ec694d152569750b2a083e85f9922644d87b04b1842b47512a1c4324850c71e423cab0ce5e83c94d2da17e2f54126a56434cc908f30c4089b0ce15a4b87b10a0f25593a9281f456959494285350de47c4f8e12bc3227098228e30523)
(br 162
(k 6 19 0x14714717b63c8f1065dc67c4797e0ceb794322e53c5f52f0d32726089b494428ab08f0a9a8e458c722e4aca794132491889)
(k 8 33 0x3a87901b4af23c4f9872c61e47d10a15e598330ce26c31cc9494494950f622451c17e5e89f28613e638952b25485d0ce1bc5fca78b122e9c83a94b3245fc648f213e1141a94d0b6154548890f4324852b420417a57a9619c2c87158431c2966497a4ac8f94f29a3982b48ba4a5344c94f04987b4948b8c71662042b4c92fcb38fe01ca4a3244391e2243d9612c60af0ca4acbf2725843c86d12a3242a5750e65688527413e9289555c14f2762bcbf3366ad2526259cab97323e9a851c4c87f29e0fc438892ce26c4991f52c4290648c0ad2a618457856aae45a9655822c3e9472c24c4aa8e124624c37aa652c3685f93217c4b4952ce5344f8af29e4b84598602b18e296504c90412fcad2da0ad31c5712d534368830ad2bc325351320ad0aca586d13220c9d2c248cc10af22e5085b4988a5931276a382725a0e455d7d0932c4258a0a9e9296722e3042744a92b2ee59c9786122e2ccc9246224d3)))))
(br 150
(br 86
(k 8 25 0x5bc8fa9618c8692b2be4b88f88f0fe18c8d16616d54c25c02e4b84b96626c4f97f4954b04b4e40c64b8fe16cc929a2ae2928f8c92c401f50c478f20647093113621cbd04699254823cc919c535670c91565b446a5e07091624a64a962c43f8e623e2f4ac95524a4ac24a5292a27c5995e16f2f44e48f94128624c2d9650fa28e15c2586f13e38497a4a11a24caf26a12e918af8fe292948ab276a58672fc8b84a4a1094ad6459591495044a44c5751523a96711f2fcb286f2464344bc52a2e17e25c4dd1719447ca69a72764a53504894a1ccba89726a5881f44589b2ea25cc90de0ea4dcbf0bf53412d4705897e8b84ecd383f28e4b86f11e27cbf90e0969784f95206523c4d8a50f24bc288c11222c4bd0bf286162aca460fe39a4a638b7)
(br 80
(k 1 1 0x12b)
(br 152
(k 6 24 0x15b0a914a1cc4b8c91062ccc98af11617e69a8e48c9d85eac661c2945eabe17aa185ea6e36a8fa4a22446967)
(br 68
(k 5 16 0x20ab89912a22948f937152979390ae96e579551863844b895)
(br 134
(k 7 23 0x9781a6a4962929870ab982bc9510c157431c7502a65889f34d252ba1847b1c224a6189b11612f16248c5f89d34c6182593e09d4143e92312634c4f8c90e12fcc598e106b197a116558ac9520952ae52cc1152384b389b13e3f8619571c227c5592e2ae2f51f15905f8e12ca5a5253043e95d2bc1c45e87d26a5543c9291564145485789d644369712a22b2ae8c32dc384254459824d48d)
(k 8 28 0x6091645c61a925e82f42442c4d30f22a4a596e56461b224eca2820a5b96250ca509108f294650828bf2c4970a522c162698f63623082bc971862dc4d84a87212e3f84a8391621bcd325e5248b8a59390ca274439b131658cc896912f14552cae9391644bcb127613a4191f1361e4bd0af91f07252831ab22bc4185925e524d28711861e44d8b322c5f98214a1161bcac8c10fe1e48f0592cc4d8c30d32ac23caf0ca1862a48f92e1a625c530c30d32f45d1750ca338978971ec164c8ac61a6828194bd12a5f82bc3f98d0de3e84147d1648f95914a5b94950409e528b10b104e49d2c5051a605613cc123c5989b0651e414a6087a035982528bd16626c23c190bf13c1bc670f64892307d0a5304c9052962524368c910e4dc3047d23e24c5f89f1664b84148f1923983244b89d504a931c2f41f42c4971a62fcc1186414e149422c8d))))))
(br 130
(br 91
(k 6 23 0x14b28e157244b08bfa8e5749a96514f09661d1709d5642094134d2507d4a445d2f08ba1a448ae8c207d15e928bd0911649a92f2525283098106f434c5069aae4acad8c328a2fc97a4628429ebd9232569b943)
(k 8 29 0x5e91714a5f4a684a93a574cf95129604793e5e9772b21fc23ca513625c574c50d32fc2fc9d14b1225985117510a4085ea823842943e8610e62545e83e8a51a913a2d631d610ce5245e9a63848517e5889583988b2f42f4b113a52c638e12bd25086a5e116545574a4504a791218a52d430b117a30c59a6e302564bfa4628434ca489722e4dca386381c4a488512eae9626042a935082314528810d486398aaeac218aa084bb1a13a55d0d1c29286387126e97855d7728a19c97a461a64488687111234c5293726a50c978c098a48d4b09f1fc5844acb121a4a82fd470ce4bc43492a562824494b0b197e504c397b18ed292306f4dc2f4a505e95d495571491442fc971412acaf19515e508384618a11a9314aba56514a590d53499))
(br 134
(k 8 25 0x26457c5f4c89552d25f89549417f31d471bcad8abaa628e9a85fa5e2bea7897a522deb98649062dc5582fc4ca4a1226399309f09513a2d26293221c38a3e09753d3508b1924183146483f1662c44e91f53cab09713227663aae24a304948992f42525f89f0de61ca395e2b25ac478c109e3246394526a1cd2f10a24a5ba961922d255d255741563029288522c24497182618a98d595330e58c4ca9e1ec5b8854c41252fc6295110aaf92f2768b8ac89a8c13225ecc39932bd2b0b10a5865182928b12f412a2c525112648bab4a64452d3b0832be31abe95b31630457d6b14b5a4a48afa8aab86098a192192af8ab99123ca5a5e24a9a852d2522e988a7ae605e962428290f660448949112644a88810de31a648b75543045b84a9229486292511e55caa929574d3)
(br 166
(k 4 8 0x3025149b91715a64498949)
(br 91
(k 5 19 0x6280a91f4304a5262244d30d3274a389f23ea584e9621225fa4a224648a10ab17a978ad)
(br 151
(k 5 14 0x6084c96d2525f4579a64d46399123e5542bcad2962ba45d31)
(br 146
(br 172
(k 7 17 0xe125c5889d15a2fc15ad28730fe58c3b95309d1563848b1a54d4a2a9615ece8438e117e58d5d0bf2be14ab49550c9504184b4a2e18745d3715e384c70c503498a324488510ca608e113e1c4578671662ac5f9a612e55c5284391630c4a8588e110e30c418a52d2608554a52d66999d0b117485)
(br 95
(k 7 22 0x13a13245849282584309490990bd5046498a1693145884f1c2324711171161bc308e11562d8308aa13a1624c8e109e1546d05e98a578579022c63d8910d30d32f49508f13734c6706512a3f845987153292604ca8552be47c9d82889611654ca393b1562f448a62a585fd4b58c11e4c499122578e116215e3395a13206754cad15e2541c49d25c1947088b15e18e6488113234cc1)
(k 8 23 0x3842a64b89b15e1dcb111e58c598c302595a0fa1362cc4995aa59830aa19c399921624185897a12e5583e8570de0ca1bc294289750b24f8af2c455c8f34c25c17a2cc264478411f458935292a59a62b4288830bd2ac6190e0fa0c113207a3886315e0ca5897a132c68ab34c548ad043a9647c4f9690c21dc970ad274368c325409934c0fa4397a47c378c328615a304c90bd0e2558d58d318e51c4f91e15a24c558b319230c9752c52caf2ba458648290e12fe51cb589915e4ec2c24c43d54c34d492864d45fd2317d2ac265550ab7342acc914f2be47c278810ee26c6189f0e12bc558c9286b689897aa59bd33a574c5)))
(k 5 20 0x6084a49925648c29e4caea1ec5ec8f2de5545595915a47cbf15e55c4a99113752cc5))))))))))))
(br 112
(br 95
(br 147
(k 7 24 0x4bc6285a8cf947524b0945354908194d5434a08a28ac84b0da2c4e29b30fe2654d4ac5344ad4712e56cae92d0c54e4c10b192b33a65c3c9453548f95b0e24a44a48f0ea5e4c48a91625044c9392442929792b2f436c4341c44a8913554d2b42f451c489aa2d451ca914607f1666a8de11e4985a8a911e258a38b526412ea38b509662851c7d2563153909318a58ca38368ce264ad17d0ad2cc4c8a30ee4bcd095e36d25)
(k 8 27 0x3b89f8a315a65cc38a90be30d2d24a57c4bc57427856a4a96943163604b092b45c5154f09312a0fa6286d1222b4bd84b33e22e9f858d2525256c959232b26a845cd562c45c5f12d4bc6194f2de19ca295529a9c84a92120a4386aa3e23e1874bcb193b2de59d2d08b4849fa962964b4b195f28a10e185772bc61c4389f29259c11ea38c10d6524c79672a6b587b12145ca197b2ee5bc2f92328a15a4c45250d18a4848f97713928a644bc9550be2bc548b10b22244f8c5242434c32c29f83552d34c434909252ee59c8f8af41422e9c94928e48c5694553c97))
(k 8 34 0x12d0d318227c6288514a0b318a4f9460fe5485a9620a531460892966568354a31a69389ca86272354608d34fc16660a1a0c513e294b321c4141824ba4a35447ca397f2864398624a1e44595127e414ba86a85198254c4395b4b449d0d0c1484bf92b23c60c9097a8b84b434d2145c5e87715636ca3a5e12555c9589f062946159242a08a116a234ad12b30c589510598c52b54b12557494856a6213c0f292856a96544a4a1a12ab88db49c49c770c55542cc918c521c48455d255145645e92115248ca995129624aa289710e4a4989555dc5dd6b0694c517a1b4918c32d69289f2aa9b8968ad2aa9f82b447cc11529289514d514988b10e22846189d27e9c848458887272929a621aa784b4489a622cbb85198a15a938569822aa9f8db13715a4f892a5611e3b82b4a54e52f10d23e4c8868c5414af))
(br 97
(br 111
(br 134
(k 7 25 0x4a420c1024883aab224e41a9625a4f86726a558ac95e4aca385d29e0872744a84894231c2445092e1948a854a563552309190e5b8a58a91424c8548910a219c579911565e816421c9112e19c3e94213a3a8508da4a4289592621223b8630d212a4c8830fe122254989520af2442889d2d24b43084c8ca5e83e8915442549a9232a263c255592ac2541d4a115e1644ad27039274ac97d0a119c228691064c45e9515844b45092515220cb09512dcbf)
(br 146
(k 7 21 0x504504770912fc4d89d1771949882ba7604f11682a9e13a244ab8a51023e81d939122938418bf2dc2dd2d127286338c71310e24f85fa5614310a55c772564b857d27246a3858c57905246554bbaf668ca1893b1e19c8f88b13e07c4b9561052945e931105504589452aa4ac4a8af28e49c59)
(k 8 22 0x12323e17e17e8f92328e5d4b384e51f28e59d590a11e4a79411594d44289c97aaa89593926a4ed290244b69632725649d98750ca0aaa82894850a564b44f95952428250a4e20a2c223ea494223e9c85917548c2e28f987122504ad9454a432850a4e564389060d52ce2a4ba94716e5f8cb1360b21dc418a912d5149192b2842ea32c752c452d3510a294354beab225615b354a594228e32d2308b214ba95917aaa8428d50a59aa3b89d14a4b8918cb17e14a3e88517a3c8a28a55053114908b21cb386708707c9589894b1312846451f0ce10e96a4e16147c0884729219c971552564c44b93e558528c389193e554a10fa31cac92b16e2bc5e88124e5d515)))
(br 99
(k 8 35 0x18228a9c8ca58c5786d0b20b21f49aa1a19cb10e226c47ca112d36c4385152d24a4d49f94d2aa5b85890a26494858a46132a09370a14542c4792421394fc589412aa48cab8bf8b34dc2844fd7147c948529551929284fd3923e2fa9b86d2ba534929232524288f91708f4953b09289fa1a9c87926447d2113911f2845792d08f9425bac63828a85094526e4946495d5b50500ea5285b25a1cc4085292e1042be528fa58c5ba4a1b4578870ee588852462844c8712824dc8a89b0d636c3c92129a9386481241886d27647824a3a96221d0d13e1645993a272508670e248ca08db26e1e44c8852425353112314a24a6d879224194bd)
(br 95
(br 147
(br 106
(k 8 25 0x23c970c61421e4530de24c4e99202896664afe1b4274590964544894d1322ac5e82996a24a56452d472bc24410c578a589645cbd97f10e0ed471261bc3f8479924dc6d92302616cb18ea1921924787e04357c5ec3182b26a09d18cc925c5583b2fe12cc39372c624c3586f4ac4c4928b084ea922565b967094a725b5a11351b45ecc909ca9ac9857a4a2f5370a125a869231b615e2ac534973144ac4c52523c48c6d93233856c3894722a47c36d2512aaf84fd6d16a1949a9151229b84898152c2bc6054b06ecb8488f21429683a91526a1fc968951342dc8b9924a51b)
(br 91
(k 7 18 0x15b13f139534c50a945458d5d0c55f447d472e6244314c914d22aa58a29395c422e4ea1a1329184549927247c958c926e13a9188a94d2461bc588c965486a6a1172d4488674b44dc9194b25a4543e88318111e4544d0f2438434b522a4dd29)
(k 8 26 0x8f19c58c2649d0da62823d251fc4952d06284b1324787f1262c4b18c926e2a4508fa19221816252cb50ce2ac8ba4a2788d833893142628b624447c67ca58672425052526e48cbd08f0bd4946285b25423cb8a2a10e2760af2d55f1424fc4c96723c2652b0b4a4ab99630af10c5485797a09946c35a96296628c88b619c1fcc924686861c5fcb8961242524b791f29e284b485927e47a8e35eb18a38ce4aca0896a7217d4e4c69152c64acbf88da4a1bd5f26ea686d848c6d9329c92d0c61dca691719229a9584f0fc2d424a4e8ce2446492325a2543245a8fe24a9b892a2a29820c3aa4a314648a10ce48c299350b638823c348950fe1e5251b6564499372465149a82649c92319d931411021e52d0b2244b88869920a6b1864d2521a52c3c92d12add864a2a1c497)))
(br 141
(br 139
(k 7 22 0x4542dc1644c50d2da3f87124a314a382c916564658991591d494a7216e64822c5905b3243a92d11e5088692d2e24c46495213a1645b8b520c2fe4e85eac2324309150b72844f05b10223c32d472c63242d4b72c45646488126e51cc393f15224c9f)
(br 191
(k 6 22 0x9f22a9b82aa5e8c509f5b419c9d1b62a53753c2553509a8d54dc710b30dc495592ce4a44952d06713e0dc2c99614b4dd430629aa3b88f1390fe86963)
(k 8 26 0x1aa4d4a19a732e5bc1b93114759cc78cb0772dc1584311e1061dc7f09e16e598a391632a6489f06106aa6216a868bd5542dca905b9aab881dd0d51c434a49452e24ed690d54a416c3b9310cea1a7e1aa2745a5470fe71ccb83fac657c4b16b1694fc2dd592b658c9d8628e2254af89f99623c4d4b494324a4b4b1a8e2e24fd4108b30e5049d93f20acb8b194f2f4a2a720bd14512236c5894734663cbd854b7a9286106d6349d9326749a9592fa26a51c9ca9a14d1dc1dd391228284893a1710da5a9351522e24e8912dc0c2659054b40fa2f5813ae4145a89513a524928c92a24b41f4a68aca7e5c43286d2a23829892d0612f5390e0a72274a58a3bae2f49294d0674d49dade6aa6e0bd2da2aa5b45ead24b5371aa6544ed2535626e3b89babe23cac8c92c643515)))
(br 87
(k 8 26 0x32c2d232c4e4672962656f25269c48cbd92b2764c4a892926abb8c98ee272a685702e9b8bb91e4844548708f382a386585655510d48c9d93513a2f4828ac90d2ba4a57f18a484a5865a62bb8bf95f65c32d1f07764c1c46f08a92ed382b0aa94248cbc91f18a5a4989354dc1dc9c92321aa381bc6599528263ca5871564b589d17a1aaae886ac6224a284e8b891e989294b53f0b795923e4c4bd8c8a5a2568a8c54dc0b921091296479634944545fc65a564a425a9ca4a20c12e35443ade4a47118a4c43f)
(k 8 27 0x5b90d1425aa7e0d43888f85a82195f25c648c528e132a58afa2e21a9486726e16e1fd0524610632c408b120a1c52d08298aa08914fca2a7205b98a56c554cb3569fa420a684ba5632cad8c245c9b8658ee0972dc54a0a12c32d0d2fe2453f45408121a0d21d4972421bc498b115627c5085532d3f09723c8287118a2749510d2f44dd2501dd3f06925c4953108e21c1f93245ca292d22c0b7564988712924a4b393747c9193524a2acbf94f2422f44e8350964eca29472d202e831a720ec6585305607ca6a5a5843e94231404792a19c772850d1061a426e5088ba5a0ee45c950fa2d44b91628623c4a9261563f8558a124651436891264254bd1172624dc272458ab2ce4d49887f2ba3393a06d25cb74fc0412853f10220c5e8ab096a6e25c3e8b517a4592113f24422ea194f2560fc3388319661c43ac62dc59925454d5))))
(br 139
(k 8 26 0x56c8314d4dc434b5214629291814949882748532419d4146c4c88693759c5052125a5cc238cb115062a0a1b46489d17d169435c346c47d2d07710c4b56709f0c5415870d621c0fd2714323e909af14f07f20c3588714210cbf88f23ecd84f8b511e2388293f13c106828872425744854121a3542389d25a2362d8b7b0e47c730a090520c4e892a5a284a192b55c2d24792d106315732dc2d416a8291e47c988c514a284284478f21ac4389922c5581648f2ba534508acac24b4428acabe35423d9311f29e4ec0fab1a4a22a95882915534504aea4e12a5049d01854920a4a83b8c147d2d55c0ee9694324e5e4a29152be9f8a2a62131504871270828fa1b49689d16a35443927252142b393f55c56443a3eb485d52d20a50cb992b3762c2b396310e86825a1e4aca4a1c45096149ca69670be0e63b94f2c650c82860c8289296a4793f1664a438aae24a8f9210951844289c93258853d154dc97)
(br 143
(br 91
(k 7 21 0x50414b58c7f0a65c50515553c2d5210774e420d2312d4fc5049ba4e09926a5aa620ca2d8a68991821645c50528421c9087f129414b08592621f44fd390a5494918b33542425a81f54b4149198a25a24282899252106b693512d4e52b0d515129e4850532429a4b4b111b4143253f1052649489690e48d0d10518a20435464a4e2cc4f84b4b120a5a8a693a5a4928938b143497)
(k 8 26 0xae4c89c92e4345048285589092e2c63b96929257c58d1b55caf04d4af55c7116220a13e6590e13e09f53c3b94d55d4b1050b5494508c521a4ec988cb040a4a9090a13f55cbf85293ed38aa89d92b2fe8290d61c20a8d8a5aaeb3852c4c5252d46a88751c16aa5a4e26a4342d4951964acc10b12824945050529a24aa38912e20953553901f5392e25249aab20ee9889d2ba2d8429162729389c9560172bc974dc2faaca4624232c4e90d3242942c62aa8d8cb11b196ca89105612e4ac9f97f272939753545e82de95a92828c38952d45647d11223658d0d12927c1426587d4c4af4b414718232c49d252545254d2aa4a4d38512621ac51d211291e48da5a5dc5e8ab90d1250fe1cc35a4e0f259849d3f13c1fc8b1594d44352b12712717a4c4398b351c95a5a0ea3b96a16a4f967057a5a4383545e8a5a5a484af0af4d4bb9670de21cab046c5727e1dd570de25a4b9a72ce4ed050ab3248f))
(br 69
(k 1 0 0x0)
(br 163
(k 7 36 0xc5093a5a494aa94b2fe1e451047a4e21aa790e2569f8a51322965646293529a0b14345e86950d28a55c2aea589d14a6fc36989292605250a119c534b71664e4b526222411e928b72ba25c792c224a4c53518a1c44c84a9252566a816a3c8671322dd25256a088d90e53c26263c6bcbd1aa5bc8f16e19cad94f27e58495a42262355231b693895996578869921aa2f89f)
(k 8 27 0x2f2588368588c1a1a1ac9517a2acc110e1e45994b16346c2c85aa6e224434b192b284304711375844ad3118a033a6e4953912d4ac9a8ab2ee46c1dc9686b25625c6f09558c55d4b0a21e45a9aa12e12b5649c8ab0da5345e982a089c9320592965a9352e21c4ad8d52629084357148c6d822436a922aa1063b81f5053544b8852d248ca086d2ba27452d4d1c14d41f44286d2ba4b5152841b44547d27259ca295d29a6283b8fe123123564a595ebf89c94d25a514bd94b22a53d2510510a314418aa9591b62753922a5fc8701aa8dae2e08974c42849c83c9aa454928db2422624954b13132421c8aa46938ac8508fa3144b9252465044555d13a528488db2563249fa1a07f48458865121454628aea0a23c484a59052aa1c4478910fa5789594b294869320a109f857a0aa78fa20a6292b0fe53496a6e2c49091b28658c9890d4a4b7))))))))
(br 147
(br 87
(br 109
(k 1 0 0x0)
(br 111
(k 5 13 0x55a5e2a656caf89ab06244a38588911852ad5909148c4c4ad125504bf256246234b7)
(br 146
(br 105
(k 8 25 0x2b20b22aeb992d23652c528908d289797a14490957504752b2275470750bd265390bd62c1ad630994c419c4c8e2256564ab08f12a4889888f25e52cb716145427247a1a17a2d4c503387d5ccaf93714a6045644aa7232248848ad24b4244b7047a425a9aa15926aa983e895294498b731e282a384398e1bc5f84389152c2452f08f1dc5652b09912b2f52128c2fcb104888f2dc9c8a58c6314c89352b206228ca797f31e2542dc4a88252852a562fc2f45b8930c6254b10951bc83)
(br 95
(k 8 21 0x2aca5a1a5f42e8710ce13a5194722a06f19c258ab14624c9a8af8f204d4e52d04b32269cb085b126a3848826a5ab189b9324bc908a38512d218d4b3541346a86312a5a8518a39261ac51d7d1560d2319a10e225a9c8992565e8139a510e2d4df89d12e1dcb18450de46c519060f22c24c4a089709912a33883146a38959aa0712426aafa09a2284cb66242ac8a58632fa254af96a17a2653704c89a354911471aa968c12b423c4988316a2646386089e24423c9d12d4ac2d56926e1c4b1)
(k 8 23 0x2825e83c8fa16e528959124340ab20c2c96e4dc548952be2f45298a2726a860d3716a23c958a6aae0c52ad210b216ad498d2be2649709516a4345489d2620b5434378870e2518894b42f4254c12444dc5a8c12b43023147715a0a354cc10ea64c8d8632f62cc2ad8d26e55c4c89111e156484d552c2764a8528608368c1484988d507d2954b1324e43546721a2b4b519d21c62a8e03a96a23eac93508f51cb189110e6089d2420bd20c5588f52c388af94a2dc4345292e58807d304750ce2acb51471b4ab8870761dc5b890931354c69a92c6314af969122978c7)))
(br 90
(k 8 30 0x3f8eaa69230ba2dc5291b284284a314d544409aa16e4486990625a94848cbf15d4dc28c831311aaa5a6a25a3c8ac8a592d282a4aae2624b4a58fa12e2644089311a2ac5294b0fa60851c7d2f41954b53130e624559571824ac4c96225617e46c269374c54514d4841375256d32a47c2ad910d21f4a59452422f4950c112b23e2729b96e2fc4a98a26e2b45b97d2366244acb68a55fc3c9412ae4842854b454524a694b28228e9a8bf17a978a389c823cb122a5f89a4d4498c51021265e8ab0672dc4c896a5628e12d654b4a725643b8a32ae25c5094f1562649503397e1d86a95f2b4142a48951821354b0ab1022dc588752963541d9a628a4d4a89593062acc09291493552301f4c19294b4a29624d4a68a30a316e2fa6094f126154810d21d42dca691a5a45e861ccaada4b4949312925ccad95d22a53c6995752c2dd5914b2ac918ad20d0d)
(k 8 25 0x2d24e84897a5e4b09572fe2a44486994248ca389c96211a4191f1470bea1a698869220de8f92129620c2dd2b12b3045146aa460c11f4b10ac8de52d3753c48d350bfa6e52c918d32ac296a794a5041562749b84aca324246cbca8a524c892926252c9794d28ea089c9aa434182a089b9aa594989290bf51434d0d183164514830d546c564b7169644505210c148ca5a9e6282fc86a9e1e4949352422dc18d2314a304638ae97a29ebc85fa825684352906a856a6ea595912a2f4a99830b34bd4f14a34c2fd2b15648460d4145409152d0d11515a1c45895b48c21a56a6a254528918989425a4519aa0a11612fcad4dc5584dc91b069c89789134c51c9aa3e1a690853d834ac15a5f9b331e55c91886a624ac698b118e2dc9492126e29465579644a0932131574a4841a3e2545589d25634c5f8b11aa15a5e94d25e4352d)))))
(br 111
(k 8 35 0x8716ea59692ac52d670ee4e45895f23e1069688f0b18a107c5695f02616c2186111a254db81dc9d24a67c468a08f24883da8e10e53cad9a319c3f8918a2a96504ac9912b62542f52554c4952d13112256c3894512a505670bd93a1ac5588d0912b4bc98b1064b43f8be1220da568fa14b61c4f0ad18c28a488630b24d4b38a112a5882c43a92315a51c5b8a988a2448713254820d5f282164a5a7e12d1229294f2524e4b9892ad22343e93527e2651f2fc4344988911a2b42f92523e254c28812d22c49684a9565187301ba6248c8f94a15609521c245312b65f8a3055922a485f14a0eab48730fa1023385fa466a8868988a50ec308b10e21f42f858a4a17e2689aa3e2044348d27e504c70670a12b4418b10a15049b05b8de2952b)
(br 95
(br 90
(k 1 0 0x0)
(br 67
(br 146
(k 8 28 0x51d4b2be4dca097f1125f44a92d2f42dc869521624349d16330446c6094123c28e5b809aa39325489506e24c4798a21a18a5748d95f2964c96618a0da4192e1523a8a99561521225ba2a03e9323389126e5a4559aa1821e47f0b117a1c44c9531562cc6085e8fe0b33545e9a62be6b5370afa1a2f5690478ab2ba2cd910e22243e8a90fe4c45b85893a2f52d11f50426e4c84997a2ac052a096e62a7228217a5646a87f12e9c91518c17a1c49131c14726414cb10792dc6292e2ac978bd062899134a48bd1412923c83ca5a1622649a8c6338a389518a20c2da9631a4e49b9410452dc7f04d43146f65c909ad3022f45049919c8d8558fe52c4992f1812dc6d0631663145e9351262a45b83393252c8f0d692e09a3fa2e16618c5e8452822364c8c11564bca988f57c46cad9b32fa4e4ac8c12c629a9686d04b966af8505472f42cd3712f0973042e8a907a1fc228c52823598e568db)
(br 139
(k 8 27 0x2ce54ca886085f447abe5fcd52ca5dcbd9852f22be988989292f654d67434354499672b25756108f1d42b5150afa72a289695f2b2204a8a5e262102a48992c234c5bac64ec4b55b0d502ea1a2b46095910212a2a45889911e1e44e9656844babe514498b7322a785b5452b63044b5392c221a6a92151c43423c8310d1a64889895a22a1b88d8ea574a388a92e2924ec6987528e4e5655cc09957c5586f25e24d0d2b22dc274d531416224c62a1a204be9691a663941)
(k 8 23 0x8688a852c7d2dc6d94d0f61854f11e15f0fe4a43189aa9a304b993911e8693213a1325b9392524d447ad22ba52d1f08693128a36ca392f53c8a8ab0c64a447826a4547f53c4889952cb985b35454cb2915156132b09351b664c9c8ce29a2da8d9792b222a2843294913a6288a9824c4a28284d524453c29e60d4d355394dc21aae91f26e1d49c8c51b6638a690d2622c4b18790da2744988d2f22722c8830d546c354b70992448a9a61391bc478950ad264b88611835144896328e4c4978db5042624dd4f2ba534434a912a1fc638750610ca9c86a92228a9089ba2a22aa091f2f426236d4107d4552d)))
(br 109
(k 1 0 0x0)
(br 146
(k 8 22 0x3221321a44992e16e5986705312c5584c8fe0da228a307b31cad0ee2543a881056a96604d987b14b5642ac16849a2e96856afa296b48558512dc2dcd34340a245c23cab12e1d40fa1a6480944c87f22a2e9410d223e3d8518ad23e22875056a625583d98e2964bc93093272514d092b1565a44c962296524bc89911e324bb94151c4a97a0b10952ad0d1a61fc498b70e24dc2c43691b22e2645b86b14624cad1bc534af90d0be2dc435a10d61fc3d8891262643886d0672b41b4ab0774c464498a6e0761dc56b0211e2eec09692f4d5)
(k 8 32 0x2540b767d170cea49672561aab99510d51f49d8a785b8792b22c51711e24cd314927e4ec568ab2b25cd6508b94d2545b88d2ba4186489a86828a462929494b0a69aa20c468ab16e324a59234c445c53d391aa21aa692329629248ca5aba56cc4929256a28b288687d0a4a1a545172ce4ecad8712e66a92929648d7f02544ba1a5643e9670b72b4498ab18e21a5886a91b4c451d450d5234ad98905b9aaa6a2e96828c5b87511a86886a9a5957909c9670379aa2c4a2abe4c4ae84a93a8688d2f22b45b44ab1615636834c4a8a318e17c6f09aa48712b69781dc7109a20ca48338d52545b8c214b5146a84d2561aa5686aa365e49902647d0ab3541da1a21a9692b13125a3884789a0fa5685892a25a5b55d2f425a24c9f9232963249792928a17a4a99d17d5344c92b4351514f0b74351f098a9a0991bd152da2546493925a9b85e85b8c70fa4bc8f9312b541)))))
(br 99
(br 146
(k 8 28 0x21cb126e1bcb098126250421cb72fe6ccad8990299390b64784d33e05c2f8850d663cb79631620b108747c2446b14b1642c53908f5152d25c4c814d2d1663c937062c2985b0de0cc4993b23c23d790ee47c4b93708511e24cb32c43f89b0ad224c92942c405f2cd5f1121125681f48731645c8f2942b485026c448be1f4a51e421c64a3e11e4985285310221c388930fa62c9d037534244b71325183243a8b33024e4b491f5245487f2c662c368971361925689910a8682825195a21d1508f09b324bd0c910d26c408b13021bc4c86486f0ee604398811261d44c8a92240bd05a45cbf91e6487731a1125e4ce98b0d628cc8a5a1e4408b72942f4870a39a63044c966192b191509b2b52f0bd48434c9789d17a2dcbe91f2b24e4b4881242628db)
(k 7 20 0x435230fa4dc2c9512c621a4e81f4a513aa284c89b2fe5c4308b110a164a2963234504ae8c14541328696323e4e46d8b114a48816e294295392364bcad1f4a48db4b44b48697a29213a869a62ca504978db146484a488526a454c9050a1a2c48d89329a4bc468599a65fcb088522a2642b4bd09ca1a2f43e8b1166214b08ad32462896a8248517))
(br 109
(k 1 0 0x0)
(br 91
(br 82
(k 7 18 0x12e48c6a8a10c22d44c843922041a4a2849c92e6085a97a10e52cd315712d46d6714b5145fc9b8a145434d2b096a5611f52d250c5153494a0a7251c2cc9112534ca306508b9066993f23e48c509292c40d34949fac651d2f)
(br 72
(k 8 28 0x1412964aca69370da1562c97914b5241f47113623c4196527228c9f929246234b385514d08f1929291727e4ac9c8a29254bc45c7d08b8be519aa26417a9287d4540faa589724a564209472720f2684115490a625cb386f0da28a5949d2b2234c91060450de6990e1a61f40bc37992518478c914227445cbd1a620c4688ba7e22e94845cbd5e52d03ea5e4a5231232650d0989561042292311e2a45e88523e4ac9b84d24a504ac8831325682b4a6a1a324b1)
(k 8 21 0xd5125181434d68bd0fe9c87911e47c45c495394b4234831594dc4c91511f0834949b98a156a589a8d50d525ea589b94b13a9282da5a18a3e82691a0ce4c88f1061145485597a56818a56a1a4dc9ca4626a4b421ca3a4a1aa12d4fcb54dc4dc628b12424bca111f24aa591509692f2d43885f2f25844389929a4950d04dc6727e4b5392965584346726e1e49fa46162478438592b21cc9c83ca5e296908378d60da3e898a5a26e2cc9687325e9283588a2645e8b12b443456ca48411562625aa5e20c8f897a821849b97f07717a4dc2f54b34654d2512f4fc13c86a7217a8d83b8bd28c589924d92b)))
(k 7 18 0x5f1922843b95728c192d18628ab304b98a10305255e4915649f856a9e18a988649aa1921bc5896614686860a9a28221a9c94f1a60ab14a9688310d3244c84a9a61b43e85198a53d2512d5346ab2225635432469a1ab38354a32d453d21)))))))
(br 87
(br 152
(br 111
(k 6 18 0x1231421dcd389326a264cb92f1aa5dc2b458c2c49127224aaa92f0aa4ac2a64395a5e8ce8991f42f4ac86a0bd51ca30994d42c49292e1322741d4a1354bf08717e558b7)
(br 141
(k 8 27 0xbd2d5452f22444f8ad4bc8f88326a12f3549f8790de31cb28a6a6a0fcb70c71aa968378c722c31cd31352fc31c870b516e2fc639320772dca083f97e9289191f2822fd4f0bd17e1c40fa5a88323e694548712a2594968b73542dc468b114a508c719622408b355553140992b634c978c716e2953913eb59c16c4132b8af216a1464595a05fad60dc388ad3625dc4d8a33543c8db162634439a323e5e463b56050aaa25a9c9aa274528c716221c6d8b711232c4f8c51dc2d46a8ad4d415a2a45f9614d5410891322b29c8a309aaaad28264338fa564528591524b4489aa2fa918518e209128cad1b692a6e05e96e5a8871062845f96325a4950d)
(br 134
(k 4 12 0xbd14225c6aa5a2aca692f11a4a49194f)
(br 144
(k 8 27 0x29a27c5695d52ca994f26a4ac0ee3545e8d313e9786a90e32c5695312553d550cb25c968a68278d32f64ecb78b11322965a8a5ae69294f11a1a6388cb1654e44186a94225c52d3527e2b46052b09298e96a8e0a689f2d46285d0b52f44e8a90be31c478ad10e979772a653cbd86292d272a592b1062965586aa7e25cb706a93951c568872b22c44f86f19624a4c92f06592e4bca58bd2ee27cb514712e27cbb9420bf494c51774d45dc7f12b28e4e49f89f13252c24a354b52f46296e25a17abb81cb4e5584e4bd1322dc5093531d1f15d0d51966acd78d329eaa8832f64b523)
(br 154
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 159
(k 5 18 0x2d451c16a8f8c72ea2f56b2ca5e447cd54b447d410cb5146294f2c22646d92f)
(br 162
(k 6 17 0x4b46ad3725e26e5a88313253c52ca69a314a63c978a92c66a85e8b7314558972ba5045088d06a89ba5e5049595b5bc12cd3132654a988d29e52d23)
(k 8 28 0x2c614a18c4488f11a2dcb515627c1f4b112d26e294ba97a17a2b48b47c2fc9b9322d6b084385fa6e91895a8253c0bf14621cd516e22c2d4518872922643c9752f45589c9121aa3889694a8f9412c253cada9614b47cc507d34c25c21c6a8ad0b528cd289d1629b8aa93e48c1d713e9b88716b2dc4792316b54cada961554dd6f16f57c1a65553716eae8bd8a35d41c4b11b69c88f8d329a18a5fb1a2964e42fd53196b189194b524a084794b4ec1bca98930962b25b8b11b66554f15526e62cb98acb065944dd232b6162a48db2a64ec54d4b5dc32c8f8b70d528c5899d11f56417e8f95a04eba86752d58c628db51d2511f02892d51c4c8438992b437a4a24a6588f91a24a3c88f94226e62852aa2638ae8b689b9235744ad875541dd9529e52c4dd7110e1425594712334d2f)))))))))
(br 162
(br 111
(k 6 17 0x12a2fc2ad2532e5f4ab84a9254b42fc8309525c4b4890aa92aa08a394114417a5fa9228e5dca10bf3545b905)
(br 151
(br 134
(k 7 18 0x772d4585230ce68c2d4b72921572ad250c158c32c32d5727657c4396318a2f23ba360928ee284a58b116abb97e1262dc958cb1425bc5f987414314a798724a2fd4705f8752c43889105aa8e608a115221d2d07d24a2d4d308a87118a2f4a49632d260469af24b53f08d24a4b4c71151552da4694b27e58cac94724a3155d)
(br 141
(k 6 15 0xaab0252c5e8891522aa25ac996a2c22aa5094d16a8a8b08aaa0a2943554713a6745a8bd1f4554b689d17a5f4c08b5326a082f5492da504ce8d54e462850a6a9b995)
(k 8 27 0x8aaaa16e2ae918bf1212d46991a142b49414ac34d4d2fa18a4e89197a18d32d4710e31ca595d25a25616a555572ee2746295d0ab8ea16a958711522744f86992a0a596aab98a9085e95d29a304be96925a6a95f0db2fc27c8709d13e63852cbd25a58cb683bb16274b086dae61644f8c3a5616a3788718a13e4ac589a6294a7a8e05f5549595d15d2fd230b7024d212f4be95d554ab494494a09152ba5c4468a12564149129211a17a142184992daaa85b56132c4acb72fa4d42840b6469322f55d157624284d512517e354698b5314314511691c42845d0d35342dc3883e9425544c9695c42842dcc530496845555244a49474dc31413a628b720a9591509d2ba6a895b821052758b12b554256b6a422c69484147d242be8132aaa6e17ea48b52da4a4609212f42569ba9a9c8265550508ee2dd231a620aa389d29a5f4b495f1475046395d25a5253f)))
(br 144
(k 5 15 0x9288918a22c1cd412764d49686f18248c658a111a099354ad8a917a5b4a08c529e31c609572362dd3f)
(k 8 27 0x24a314c388b166554bc86f2761cc9692318232c494a52ba184b488d1421612843888913e2f4584952ba314196d58c51162642f58518109546cd538217e518575612744154d0bf282b6a7217a3042963147d4e42e8b0a825643149d08d97e35452966182ae97929a4b42544e87117a588db4944b45b96127231c6295d132b88cf92d2aa60c828b08bd18a5b8db4ac1421cd051522d4a58bd18208b5552d23537062ac29a82c2c099312e5745e9352da9b92b14155462a7e0a5a5a4e4c6882af2264e999d2aa06aa5a34d6b29e95a6e13a6293b32a5749a92552412546c82a8e4aca79394341790bc97e468c7284ce8524892f4be895a9a296628b502c2aaa0a91949574276cf955494555414dc0fa17a6294b2e25b45088d91a5344942f4bf4ac196509232fa6745993917a22c6a8b54145f49526a9b95d60c869632b28a929))))
(br 167
(br 111
(k 6 14 0x1554d4b193b08b4e4494aa9394149f8414bd55c4149f1234541425f88f92a6a8338970ae9584b94717ea08b7)
(br 143
(k 8 27 0x10d2ac5e8488929812b22a49d93e82897ac62726a8b315a57417b55c508d52be574a68c52ee4bc52c4a92e9c89c916234828ad0c527cb5139252a892b0aaa0a52c4b9871562c44a8c12ba32d3f0b54d4a98105604611aa62855d0525c41432c6f1aa4683e9520faae88b0b72643547513b2c45986289f2d416e20c8d98a3549da4a24a06b1aa3088715225458835555390959aa4e89291b12a1d44e4d552c4d4c109c8c52a65b8ab2f426aa095a9084782654b19623d3913925c8d97e2361554848d1414e45999f2a2534869692ba25cc392b26aa3923)
(br 151
(br 141
(k 6 22 0x171142355552b655d372ea2c2a681a6868ad16a9c9155dc2ae86ab23144e4a597f524414a696e20aa888aa8218a2ae86b1e58c53547252484434db)
(br 109
(k 1 1 0x137)
(br 168
(k 3 5 0xb69374e4ae905)
(br 163
(k 3 6 0x4ac9b9692eac390d)
(br 138
(k 8 21 0x1370958da92b0e6998b18a1a62ad0d12b354534658ea1aa2c84c91623c6089b90524415524465b1e4149a96118a20a48d2b16d0ea534ae855aaa2dc9a8914dc4dc2f83b2e61e44a90d04332c2392515622c9f0aa8a120a1ac5aa561fcdb8910432464f88f2e62ac6755c2ae2dc61c991cc379251232aa2fc8b14b244bf9cb17568d7704f845aae9285b9351a657d0517e4356310d13e3545b8b1996438ab82d5570bd5544389b9964688f0d626c1985b0b51bc1d9952be1824e4908a904e0ec5b8913824d4ac9952822f54b21a30e24c959a331e19c8697e56843869a6e22c548911262f4828c50c393248c9a9592fc34c9b9aa0bf434828a565432a5a8abad25fcaf90517e1bd2b05723cb3)
(k 7 23 0xaba4a21c16a27c5b4d08b694d60557494bf95d15a2845b53903ea7294aaa5f4142aaad257c15252c50a4216a274a6939296ab95d14b142bf8b310e5a448a0a1a61425a89515a58c438c11662aa9a95943455c1164ad21182b19792c252c494ad2d22854108b2fc0bec091a1a6a48ab95d2e22b4a69492969b923))))))
(k 8 25 0x14b1150c1ad669cac8acb0a32ccea4a9c88aa9a2d69f8b7a8e5442ccaa94d2b25b4bc88329254462a0a24a132aa8ad2fa6745acb49aa2cab884e569534bc85088131457d511151224154913922a2f54116d564414b146c2b4db0cb13f5ac558b117a61cbd85ac2d8de3398f17734c6d95f28e15ca8a5603d2e21c4ae8991220da274a1062b0e9285f539256274ae8a922a3e8949252aca8a0a2b4b48b297117a142948509aa274ae8ae9225e412cad52c4149490e2aa588db2dc2fc8a93f2b24aca48ad54c16a2563e8a92a61a44888717e0a12dc49aaa0f2254ad14a8a8db2b22c4a891a2c24fc17e8a8b515aaa892aba54c36d6917930469892b3e24ac185fa5261c455570bf31415682941294ac8b12a2918a585ba0a4fc4aa6a9b90d))))
(br 111
(k 4 9 0x2c421c5e9562b49792b12e28e8f8d5)
(br 143
(k 7 22 0xa59694e432c51caa9772d25bcbf2723145685f97a27c51c4f8c51bc5b45e94a20a5586592e0a34e4908ad2de6acb49532d5251874fc6045693f12117ea58a917a284c3897156bc8ac94b2d269cbb95528e4149f8a526aae85a8bf2f65bc5494d11a2b4509712a252537018e8da0a284608ab5fc565392a65c49585f8ab16a61d552a24fc31cbd2ba53541)
(k 8 27 0x564bf494264aa85a515182638c52c25ecae85fa820bd2fc4c8d50bf17b354568b116a20c52a360994546f0994142aa5f95332c5589f49419631c69a4ac38a0aa211528482aae9b86988697e9c88a941182948c38d34845bcaca5625c1472d48a9770974ac94896a6a132b08ab2b65f9212ae5053f0ad2e22943986111a28414aaa8aa95aae8929aa3148284dd2d2b6434478cb1aa314608a12c2604a69772e2bf846c56aaa1624f96a2baa88166929715045055511e5b414252aba09f494910b5434294d50ad21a2ac71062a6e608559028a8ab8aa95d31d630b54fc24aa095d12924a174a0ada18e4689d115434434911372f42ccd51414142cd4d1154fc5e5612a24c85a94b2c241431d554e40b555482aae534d18b12c21bca09592a2958958c70ad21c34d77272285211415252f))))))
(br 152
(br 82
(br 111
(k 5 11 0x4e4a3891ab62f421cab0873540f2ac99616e2e86384397a51851a5619132cb1)
(br 151
(k 5 23 0x11b2c631d392e6554a594127ea293b1660ea919291622b45053525614146d1f16a2f4928ab)
(br 109
(k 2 3 0x26e32525)
(br 99
(k 7 23 0x4b44b80a34b46592e1b44e97317a1469b86110e34d1729625a8d9234e44c86481d45687d0b112428c5b8f22256d0c915425c8baba0fa0be1fcad1921c823cc91962dcba86d1122449b952968afa460a351c5e8cb1324a46291751448c61d2d1322b64dc28d7534c23d9f0fe6e415f51c9752caa856851a2e22e4787f17a6484b8648650b21b45e8894b491a3e9ca4a2d646c8d09727250c9491b2969f892a6a0cb4b48b89ca360d4b0885132514a1)
(k 8 23 0x48c27cd311f11a2aca32524ac5696e1aab38b2a8a23e6595f1921a60d32765dd251aaa5a8e17a458658b7156194ba9672861526a92e12e47c649621564780fa13e5ba4a2c4a292b09f32c4e54f34c648ce94222c4c86997a23c1cc3f8910b654c4388b10a234558cb2b4575670a3354175494328d516a23d2d1424ba2e1921aa8b96528a1e4a192b2c24a48da7e029992518972b255458d1f04f92311651469a4aa584394223c9f8649aa1e4c50c52463546989d2c621d35)))))
(br 90
(k 6 24 0x13508d08327e51a3e53c1786f11e11e0b83389a13f2f4610671063683992127c6583b11f54c214628f20b24b89089e2c4b71712cc6d87f)
(br 106
(k 8 31 0x38a2e2369b94703b11f37c872844190d07115637cbd10d28c9d8418fa06a28c55a4a08b2ac5194723e2c63b99213a52c4693f14205664aee0ab12528c2c8874e48d8df17cbf1364887305583e97e1cc494a594624a869292aa1944d8a78d325a29e9f9424884d8da27e34c8d99224620c2f4ab25a6f96e01f5391be59c4d947244a323e1fc43935246116558891424c827e2969680dd3927e5549da364ac45c0bd2d2765bcc09672364a4aaac622ea389b8ce5f9221534e45190e1cc6495a27e236458a336c1171328d84694613c4d9220a7a72489630fa4b4318992842fd230bf2ac164d30e6214649964841229693927e2648b8a11a637c308db11628c3b92e10d28c4e88d0ba13445ca115a11f4949b88d1424fc69a961ac458928d32ea4fc459670ca45c4697a264659212a42443165f9772ce5649a91f2964acaa94f1329f84a4bf37c398db0df21c4b4d32424784b98a12e574b3)
(br 72
(br 70
(k 5 15 0x13f14d05496f45c4d94f5d4d28972ba1f50d2aa2b442899)
(br 111
(k 6 17 0x2ce3f8992aca79470a34bcac8b10fa19423e5688905b89d19c2dd9f494948590e215a164549a50f42b42b525194a0856a7e0ea194af9a5246274a3a5624a02a5e90d3724a49f967256505452fc2ac6594216e28485)
(k 8 30 0x2b46d8638ad4944b41ab32a56a7211655856a5a22e4dcb11929286accaa4a548d30ad4fc4947712513c3097e14731c5baaa28646c39947246a2804a4f89d99f13a5748b96b19230e324a095b58c4dd7703c98e2a4a98b107958c6989951cbf0b72ac2369b8fe22e47a4a65449411b14627c2789d4944954d21a639b931a164bf0c72dca8aca59c9f85b845cbf05f9469ba5a1250e62a4aaa5a26c5593e5740953903ca8e8688d93223c46d3f514bd12d02dd2d0cea9a4a2ac9708d97a52c34d0d07b1849f94712ea788b91b1422dca093715632c698a93821dc3086d10d2f4a893f2aa97828c22c22ca322e4a42b4b302a31c4e8cb0de15a588129324ecbb8c92fc4789f12d2725d45892f0d44e45508b48c28cab4944b8a10c72364bc508ca4fd1f09d023e5188fa364e52d25e24a86892a6e11e4497a2c41d8db2fc268598ca1bc2f4ab2462844c8cb12e3a831c6492f494328a112e4fc85)))
(k 7 27 0x15d01c47d10a23e9c91b31ccaa4a36c588a314215a9f88d0c253c4c93509d11b2643e9393141b61cc4395a2349f89926a18446cc509e2a4589161923789293727e166628f20c52dc831562424e42e28f9410c21a49a9450fe638b125c25a11a45896a7e4bcc712f46c4c8610de11aa78831568683e8ab0ab16e53c9784b2b4df)))))
(br 95
(k 1 0 0x0)
(br 167
(k 7 32 0x4747c9f0e62f4cb9771564dc4b869812e9c88518269862a8a59c448b30fe50c4acb71424bc5684ec448cb15a2846293e59c97a36544505290c923d1711b57c46cd5246554a588d827d1b11734c2f54b11a2546da8a236648c111b3145684b9aa54c94a6e26e9f8a3a3e24a284df14526e9a94a10545c8b)
(br 157
(br 149
(k 6 27 0x1464144e91e2645a8b110634cc388915aab86f2922f4628b32fe4bc1a65e8810d32c45086996620a628b52ce4f8494bc943142234b48b34b5470ab57c8f8a0a7e13e9b955)
(br 90
(k 5 19 0x25c8f9212be4dca591b27e224aa89521a314568bd15632c978d3)
(br 143
(k 6 18 0xbd14632d2529a14a6290d11a4e4509672ba2644349089289097a534ae89116632ca893f1628281f52530e5d4aa90d25e21ca689918a9c8828a5234c709298e5049092e18e8b8639be17a27cab)
(br 159
(k 2 2 0x968c9)
(br 144
(k 3 4 0xa5a4a4e432547)
(br 77
(k 6 19 0x8a90d4b47d2361921f4072649434dc3248f0c927c46c612c6146415474944c89298a14a09928e5653711e28cad12d434488c92843249710512e5548a9294e4454df31c5586f)
(k 8 28 0x1793225144298118a5044b4ad4943c88108f4144c8cb11a284b39512c25249c88d84f84f9460c928cb3286314408651820a327d6306f23c4b4608d316c31c968fe18e3c869a2a1823146488f1624144e95325c204659061461464b95a20a2545892d1065145bcc9356564bb9432da63c23c7f1822b51b08f2ad2545c1121a6598c917a2b44a8c505751713282ac22bea28830d35cc584588ad52c1466392e12e6082c4a30c2604b0846d79166a58952e612c8288323d252d22346aa8e24a9a8968519a661440861142264b093512e414a4951272aa92908aa3618a2f446d1511531d170ad52c5055d15625c31c9d115192609510658c131c449511420650a325cc7156234ad0ae20d2d03a8ad12e45cc728e4c8d50994d45fc96a529b84e856a5a2243e9472a22c4b392f11a29250915296354df)))))))
(k 8 29 0x34c8a8b11063144f88705f1563140b89f10651869a0a4a432c25a9796e0fa418c920a59cad84bcb74dc28c5745a92d2ea59ca888d12225a4494917a6990527c324b195150c3244dc564c2961504418a14e49598a24a47a2e18a4dc4bd3952c63c51c9f05896113a2f432a4a3044b4a109d31457d2f15f1bcc788f45caa89946c27c0fa5198a4588a9171b64153f03051516e2643f99f136274378794dca192d04ea7258c4c8bd14152c97896aaa12f23c9c8a332451c9bac2296c089ba463143c8a393931e13a23cc931a5b452d2d0fe28e91a3636cae8a592f4552502a52d22a52c4e8774942460829b9754e4c50fe25a478b125c4b53f1152844548d13f4a4315351372ba4a43d8a311e45c4ca0a63846860a5a2cc208bd23659c4890525e544588bb88d1dc1bc870fe1aa5084b9771421fc4591b1622cc438bd23c951250cb50ca48c72a2354df))))))))))
(br 139
(br 107
(br 156
(br 105
(br 96
(k 8 32 0x4b44e832aba264ba8b71761349082544dc9310621ca51322753d0a54bc2c48529a1622542946387f1169e8290a52644e93716e5e82ec9513a3b82443e94d25a324951762044284113b5845b83796212a4e9370bd29e4bd2b1465981e8d28e11928a8928e1164295850d22042956130659c298671222dc4c89d2ba484518b125e214a694e0b12f44e8911463884542ec5997a50c5192a12a58896a5e59d490648510ba4988aa5a2764ac25419cc92763796613c0844990e1924097d12b1622049d86922a214a709d28c5a4c897d1265249693327e5ecb9887106454b717686809a9e9372565293b2842cc5d8a31422dc4c97e2d20f69289e93a5241fc5f93b2844f51507d4cc22d0d1764b51d14324e484b194524a4bc4584185f0de1c4650a12fc9193b0a14ac284bb10218b28a3e85293aa089ba9a434c5)
(br 91
(k 8 24 0x414c897d048a564353d26e50c98843505324a082149ea0a50c244828a52ac6510d4b42c45296d25a6048682c56b27e0e660cacb021ac9d09f24c5847f10d21c2ac95b2220a418b597e4742ad312824852509d28424649ca792125a54c55a7a07114a5894117e485250a55b4495490854c4294419423d8295251525243887725e434bb16121a2a49b96d14244821c7d12b2149094125a1cca48a91265346490d1122ec32a2a2521341ec9783d922b585110d6042788715620c5d8a51913024b48910521aa885b47124a294c093d1ac2245284d07d1c4a491d25a308438ca0652fc9793d4c4a08448ab484bd)
(br 95
(k 7 27 0xa08bd2922c44e8292d21445da4a24613a4ec5e8b193b0e6b29430c51ec3784eb1a48caca4a292958bb4142568291217a9495112b4bc4ad4d04c92518a82a7a18a9886290524a2c4938bb2d28e823a458810fe16c5492b1761ec4e98a5089087120a1f42086116628c488811421463d84e9622ec4a8e11942752d13d1528684dc9588127d15)
(br 81
(k 8 29 0x1ec254a504e93f26e5448a95650c9e93124a21c2e84e90a294c910647410a648ca13e0dc7d0952645081690d2a42cc3e87e4a42cc9d98e15619427a5589894a2f83315f12c4c4388f61560f87d13321c4fc931321560ee648239160a49f0a196b4c4438990c927c94864b025fdab0c913e9d82956121a8289793d2864344a9050fa4dd510bda7e4bd211372be1f84dc4f2844948a92914257c9794d5042141a49f0ee9598a18a4f4928652922542c87110a27440820926434358e11322847f09d29c09d1f5250e243427a8682f89f27a92943414958988713245084e9564a4b1)
(br 134
(k 4 7 0x9f1610935bcb11764c4558c5)
(br 150
(k 1 0 0x0)
(br 138
(k 1 1 0xbd)
(br 82
(k 6 23 0x4f48289110a1f429cc71524fc29d2513d4dc4e8ab12f2cc4148907f1061bd670bb18a4a81852527a20ca291d0fa5444897a4c85f09e27c588c9)
(k 8 29 0x828c516228205897a4a8c5414149910823844884940a4952f4a29495b44847f2644955d06293298858a3a1491924c46290a17cab13d5343145903d28413d17a4a84f98a2a4d48910b331c315310fe256509323244d13d0a69624294e0b09311c218c2690a17a2543796231c2ea4a5349783288ea0a534c5105162648a7142388a291208e8e24287f0b32764fc638872f427cc50b124c2cc670850112c47b12529c0ae959122605252fa5ccc7414958951922cc410b20bd0aa514ce9212fa50c958c50992cc2049f414a0833992b086291613e21c8e89516629d6d13718e4cc408a918a978891423e8ae81f5a126e48ca296d3b2174d49592c2194b1302244988872ce4844953d071164978585052564dcc09712b24f44395125e4c44098a20a448b092a18aa08589922849d)))))))))
(br 99
(br 157
(k 6 22 0x47cb29432ba0c12f5692e617ea79491121525b4708c5454264a12a217e968918c54c42b5830a329425a48d250a32a4708a12c44b52f29a474314338c316629c488b129a4b45e88525e284a8a0a24a4150d)
(k 8 30 0xbe9515eca292d16629c7b10224c2294d23a4548689d10a29408e8f662af64349788f414a49371922be15a304a08a098127e474538a52e621462af62644fd3750c24a274bf0c229442ac617e3586294128c96864aa215154c6f2420fe18a51a0a186146a99063849791623a15a0632fd430f69284598a1bcb2886ae65444952d06311457d1506b2141fca512518a2584955327a43451a0a3856b11d24e43533020c7b18a2948285b26ebd8c92669182749b92125e459411065249883b24612ca690503891620457c8f0b62b44286713a17e6094112648c4198a08b15a4388f2d60ad22cbf2420cc2792310a3f83fa5a2a49394204f4bf3155f0ad494b593313f48c295050ce45418d2d04795a5888521a30c7081fd052f4bb))
(br 93
(k 8 29 0xad1c24c45188f0ad2a4378c31621c23f8588ab0911561ec518ca92837969264a88246494ad5eca493f12d16916256ac65b812a92915162284ad0b114471060a5a19c4c95d2765b4909612924c43d8711464fc478a120c11e294ab1862dc2ac991424bc41a4e04594a9ea8a25aa6815a47c54a5a25a4f4b72422b2a09561fc978c11325e82623049689892d11e21c908c15f4ac8e14941a89512d11e254b107f10e918aca2a56896a9a204a297e28a4f4a68b71462b420c304a148c4ad410a5494264bd3140caa989f9432de294bd96b57d1d15122a23e92a1a17a254588990955a45285114623c4945591511628c4a95a4bca691d21a428b187f1322544f42957b1064fca10a56142f64fd3d584524890651125e897aa21328684184093d494a092f13d4ac5054d0814349098a10a70a0a29219f21ca692b2862c45192f23a2855f14d25533)
(br 147
(k 8 26 0xe116e2acb480c63fa4a434a68a7166304288ab2b49d857d6127624c2746f1066349f97d2a22acc91695cc09a56951112534a182ac5f98a57cc692f2524fc999512ce50ca697128d410b297e256648ab25e968b1051992428a289d0429466485695653c978b11662dc6194a1c5192958c314e20c909432f4314a08629c229c598c315618a278a51625084ec7f474306bd8c190d151126968814ac5ed731465342dd3d24250ca089906f5bc5042b46314665cb894d2a2604c90a7a4a4282f4bf5142fc5b96729e5bc408992a25cc428951ac9992f1062848e8e625a0c51ec538bd1922cd3d1569186489284a89595a9687d112264bd0c93142ac6290612a8686094212d2ac5094347467)
(br 153
(k 7 21 0x4f4c90de5cc2544dd3d0c5304a491618a868830a126418a45a5e0712ac1c4ad1152a4598b109f2dcb0949115434538314c90be958c128c1468e965256514538b70a90c528c588b72a24ac9f22a27811662a3e514315a5286544670a315a2c44c8c129225e28cb723a20d690a962c284514c55049d923)
(br 159
(br 63
(k 8 25 0x3849321a0da8292d22a0a22e8bd97a1165484c93a20aac97e05728cc914a19228c9f0c929c5ec2f4828c922cc315f21428c648568409925f864a1a30c5e98214e14e5096e0ad1c25f8a316e27c6b04eab25dca4870ac291822c5f9262f4d186b23e2a6414b714318c5855f10515a294b18f6192328459051423845902d0b24545108b0f65389e8e148c50c6291520a0cca896d2462945eaee14213a6490a0518d6648ad27d6b0bd116544a092120a2843b8a718212c2d9530ae30c4789320c17e3145183b0961ec2d8919c24b52529a474a88a8a1a4c53b)
(k 8 25 0x9889110292937115143494628e22a6908564ab23a4346293d21458c8308514a57ca11611ec14257cb0a865d4a394d106434a998b10a294909321ab50cb1959242618928bd98aa0860cbf17a13e5294714323cac855ad6434538c941458c98a5e0e23249790d1065a4568bd282608a191d2be505510a14b427c8283298a7085b855855a8620c2d98a15a8a95116b1432ad5f1370c94956306bcc50ca13a4a956174314a514e82857c62a4a5948a97d36a2dc508832a420aa9a9a16e3e8568ab2c41565bad20ab27a928f60ab2c2494988e22dc16d5dd3107d5848295113d4844147b1422d6d1845a3e6297e27a14c4f505434324c10a8a0a9d83252522a2fa534afac6322b6a821622948e96d3765346093b0a532456a5a20a4f4969691624c4429c251923))
(k 8 26 0x829152c25349890d2fc4155125a29c4385b1292ac4185695225a5083fb02214528af84a850cad2c24f94513724cbb8a6a5ab585b0854ec1088715659c59c254492944358115f4144e8b6aa2648e109297e10e2fd3725e4c49582499214abb85b059194428929561928f85fa2a0991f5290bf22a21c4c4c92b41744e94232e33aa0ace2824154d0bf0bf1f4508672de384438a515621454b022c254494931434c51052c41c44f89916250c2946508b13e568850fa21c4e92914216c2fc7b2cc0dc0dc95a0a47c8a8c2a9a4a4314ab25a05f2aca50c54c4b7)))))))
(br 146
(br 138
(br 98
(k 7 20 0x276308a09562a424d210de2ec288810a31612824ecb19372acbf09530c1e4bd16e2146952b08148c7083093b14631c9395b256144478811764345f8e130428c305412b45049f96f24e5d4c495d2da56456d5f2d64ac918d30a25242f4610e2214c9)
(k 8 27 0x6389324e3045295a2822d212212251a821c4ac945037a4e6089fada4a85053d31c28658c7f2d20de938458a22a4b695a282909920c72b52309092a15949c6087f15223cb595a5d81465990d116c89812c21e4294c1176428648548851925589f18e1c4830c90afa7e48c4189f0f62ec951522ac5f98606d2ec24e3793723e56838ac212286921141324c08c11465b85b88b1263046188110a2947d1c22820ac9611464a88b294638933022cca69450d21dc3e98213e5b86d17d21428871156434708bf34c24e1569f9222825d8590e20e2b089f85b97691863a6e16ec084890a0f2308958b3156294a08b724e514c90325412b52112710660822c529820c42086b1061dc584710fa4fc214931a5504564ab18e2dc06104242ac24f8511522fc909a6384bd))
(br 144
(k 8 19 0x34d2d28224e538499520f29b83e8ae94134c9904c9a65d85d96e16e2a44592732447c5895606f1b92ece116e2cc5889f18e18e1c25da5a0e6288939461e426493871126274459562865b45b92732428c3c8e116e9b95a053a4e2c4e113f2ec3f8b310251c5b8c713a28c6490a1461444fcad182306324850c91841e5270f623c5d84c8c717617e2648109328c13d53cab1e45e49e8c2082648648b21c260a82099182a084c9461fc574bf2dcc505749d0e64b4a317605b8faae98127e6996d0992543085d8b71562c4ac89d1161a4bd0b70209766291e07d58c388952ee54c9d88b0a3564850c593a2f4c70c538505)
(br 150
(br 86
(k 7 19 0x318c113118e1ac2c52b3243d96b0b12442fc3d96b4fc4388b0c124e5186393e18e528a09c22560e65f9532c6294b58a923e5b863a461c225e4388b12a1c43f9232be1e45491f16e5d849c24ea0a7a2c49189516618c5f87124416e294649312b29391e11f2ec988bf2469f89f1262824e8a494622cab)
(k 8 27 0x2dc16e5d92f0e622c958750f613a5886b13e2b23b9a6162304c915914a22c7d1272fc49c670b71c4294a90a92621c49e99117647858814e0e4a5126698791270a534cc90b12741fcc33042c56d15227c950529a620caf8698a51061e91f0a51fc30864a4e12a5488f0f22fc5d9460a516e48858a6234cab0b485296d2c4b70e62fc388c3116324639930b71fd050c10871825d85b94631c918bf09f34c2447d04d2a4198670d31cd4107d16270831c1bc95304b68a089549c0e4a095d2f25243e96d29411e294938de4882ec34cb3304618c72da4145f89f156d1873cb74c449c9583dad612a5d9232da1e4829311565884bc5d91e22ce10b708f1f45888b1a65482ecb747cbd))
(br 105
(k 7 19 0x1632b219b4ed3d30661c564bf0a37349f8bf92b29e67c9e98357cc884f56927e2acc892f24c4f495b7217a2be3ca8e0ca2fe1625b9a75a49889f9460fa4ec8eab22c69794a1566285d92f1312ad7d1531634ac9d9920b35a4398a730e1dc518bf1694fc8e8c550c29429c418bf264314bb0a5384598c294632417cab09d2dd41)
(br 100
(k 7 27 0x2b25690d23a684c88b18e2574d58c503391e685990ad1f4528a0a7e146ad8a09060ad504b70a52145055f0a22045049d0b492a488ae8a50a30932b4478a916e62c57d2b0ad1cc2b44eac6b48378e213a4a8aea1a588564ab4c416e28c86ad22c44a82a94a2d25e83990a276ad8c8aba17e2c49787327a57d4530458caf89793156d7d)
(k 8 25 0x27a30630c5ea7e19c5b89e8ab23ca78c12c668c53c6f16115a57455ab214a28c850ab10a3283cad2282564d199329a6bcc599b2da5f4b494f2be54cb195b4bc28cac93a2b22ac6085d8c128c5b89d29e54c9f90631c1822b49888315254c218c52dc3d93f2c63844a81cc9596e1ec5697a4ec5d8af98e1762be3f8bd2863044a8b713a4ec9914f2ac1ec5b931122204b486293a2b4a30ad24c31c524518e61322f53b28618c2b47b09d134608c30b72045584a8b32ed412fc09d1942dd692765f93f31e2044986714629455851cad13a2dcb498f0ce20453885126294558a31e4b1))))))
(br 151
(br 152
(k 4 6 0x15f2b62b69e98a5d434d1d)
(br 138
(br 134
(k 6 16 0x27c2e2969921825e85e9a65b4428b49271824a45da9a2dad08389521764ecbf0c120424453cc127e4ed811712d2a286996b2c6b08304d3152184c5)
(k 8 24 0xa31630ab5842845b13f57d430e65bc3782c85bac26acb59452764fc38a662866382ac56a862f45b97e18a18a5d8ad4aca78cc8468ad2421f42b4bf2526ac8e94d28c5e8b74dc585270558c911a1e43d98a2c2528bf16e2ec5e9a615a1461a69b92b2c65157929e47c538b317a2945d9272d2204828828d324e5b8912142ea2b4d294530232429aba98a2154310566457d9335631c3996924e53cb791e1412849b93b2562fc5e87323e324c125a0ad29e4755b0b7abeac850af208d4b45e88129a6acd89755a4a090507d34c49c9d92a2ea12a6098a2dec18ba869982a1857d6f5ac30448b3e179644b98968c956d3f0db95b31e9f8b6adeb08408ac8ab50413c5d8ab16e6989d8fa28248857ca08ba74cb483113e1cc49cad27647ca10adab296a6615f294b587929e2549694533e2ac5b85b56f315371934ad3d))
(br 150
(k 8 30 0x13d15327e4cc4f92a1c48f94d1520e658cac94f3162d69d851ada2fc5585e88f2ec254255912a4514e106f23eae89e8a9a8a11aad8c92c6385274342b653ca48ea2e28f95119f49c548c108d3246395a16228c6989d2c6325050b116f2744f90524e58c5694f23e5b8b1a6e067d6d2a24cc4f8b32be3045e85f1562dd3d2b48f937153266a494f11f58c524c90c215f33e54cb18931125e4ad49c4f4d30d3254a28baa0a2a4a505295a06395a57c8f87313a28d3d5b49b8a929e58c708951a6514a10c115a5d51d)
(k 8 37 0x156a995109da3a29cb4ae658c4355b2861814342dd6113223a1ab5fcc0967286a29632b254ca8ad621a9d98b10d2ec8f95b4cc1928e95a2d2474b59a327e62c5d93b2e6534304c510d56c5695923e50ca8aea24e4f4b4975284314b19330a35ccb4862b2a5ac498b72a22b4baa5227aa093720a2c61452fc5586d0b72f407aa29a65348e88f89e26e548a290a2f26092711e6293f2662b5210539a6062a669eabe59ca795d2ea2ec504a288b2ea544b1a525b423a9e95a2248292b23e4dca5099a8a4a4b788514a314459750d28bb0ab49c16e54c4993d5a4bb9892ea634a798f34660c9da8a86893b6e2d2255ab086a4ecf84cc519912fa1d50d5bcc98b5a7e13328cc5142264529431334a4af92b34c49cad0afa7aa894126e41549))))
(br 150
(k 5 16 0x14116f4c4176b1a0a4ec1711824a8c897145498a924cc82a5617a6997b2ca08aa28649452a4a887d)
(br 161
(br 138
(br 96
(k 7 25 0x14208129446a7a1352329a2cc908a30be25664848d3d56c53c8f0db9612ca604be94d33658c9550431cbf13313f48c938d30a5475491c227a5b8a481e9a6234638b72f429c4a53f0d317c3f95f342474b19331232b4478bf1f4284254c924258c5f87d47c29a6499d23a484be8b71c4276ae97d1165cc3e85d92a14aa094f0e217c31c5092623c5f94d23a2b47098a29247cb094d2422fd37)
(k 8 26 0x5289e84aa82648711c22ec11a558469925082aca14741844a8a0a7a0bb234948e220aa68a69922142886488d284215210bd9428e8e13142fc9e91f25247493862a664845389114221c708fa1c21a6529210a2524538b32d2194408911422a46498e24e282b18850ba2944f8c714123e474c90c92be998154c91c44ccc1a6e0592fc468c92b24f53f13f4842845595b2564eccf9ab30e17a31d270bf1f5232b4149285051a60af94e534d311e3769f96326617cad9295849b8650e24845f86a490a7e5048e93326e628629922a415634cb493d16629454ac218a3e97a2c629a9b9452ba1f4b48c7a7a2a56d0851765683d93f1562c62c69f9765049993747c31453d612da52448cbf12223c5194149cb7))
(k 8 32 0x1452ac4ccb718e2fd1d2c65444785f9824f4398a914a12117e2dd1d2d248cc58e127623a6095129e2664f49d8b15145d96327eae834c5f8a93154d121134a0929090860d1d4dc9197d314b188d29a2c55b0698214ab2ce60d370e663ca78bf2ea23c5d899ab68e96328a988c0885156294a709d2be2829eac213d156b982f88548c56d6129e23cb494d2822c45393149c0fe629330609a68e85ba6e5e8528324a0a42629692be58c9b88d2ca2745891f2664a81f45b98a654d297d2fe67c468952ce644ac9752ca53c5894d2e647c479410b08d32ee31ca795b314b29454f45e9692beb680cc8b72ce4f4ba88f14e98a3a428af8e6584959274cc549511762fc919412da4a4b48315230be5045394d0e24cc9ba42254b195a0d3584b699f29e6944793f09e1cc314bb17a1424aa0a0c749d49))
(br 130
(k 3 5 0x2ed3f0554ac9e937)
(br 166
(k 8 25 0x16e3324c4a985fa1a4cc698a910d27a284b08c92de56ca48c511d2b4850d311d4f4bf90d23eba899ac6af869ad218a49c9508513d57cae9311465ccc78ad5942b4648ea12a4f529051a622c4b49811525444a8c12529b893a8210d2dc4994731e5acb18952b25f417e93a564eca092926ea283262e2b7a669e96d29253c5f85dac65149d91f2829f8af9410a0a7a999632521713252b15f21426645a6e21a4dd3f0c927e254a091e17a6981332b451abe2921a69992a49cc92522e6b889e91f504b087d14130c5b85198a60a2a0950b731456a82514ad91d2c64c521)
(k 8 24 0x918f234c4682fd4516628c954341464ac9e86d10a20491a4e1f4c50c5274314ad26e2845142dcc52e623ca791f0d26544aa425643a8a503b96e2046388b11e53c618a712b1271235ac418e3af222c5cd3323e12a34c8110e9e85c4bfa7a53d370954a44784cc8316e13c3b88f23e5194a12148c4f4d311a5e85e83d4341ec508872b62ec4083d23e28c498b72cc31c5088b2b4284bf45429c116a2a1a6482f44cc49d232544688532247cc69292a25d50d145614ae8ad2764dc5087514ab4856caca6e2fc1769995b1c29e89d1152b42668a9472d24fca996329e515272564ed41))))))))
(br 112
(br 95
(br 141
(br 156
(k 6 28 0xdc97d0c5594ce8e0a5aa38b0a822045ec933425ac2552b2e62b291a4a4bc6ed3f06f2522faa398b086584b48e2164b38a112f24aa48afa6228ea79430be94f1f4a1a0a12aa8945)
(k 8 32 0x2447153ca095118251464cbd11e5241621d96a292c2a5a5e43e96108f06a9662c43b8a31125d8710fa2043c96b13e28e5e84c96a64c2f5490ad17a5b4baa7e176a185aa8a928584ad17a2049196b2ce56cc4896ab24bca793f2865c4469692a224a6a94928a07368ca11342f82b5272ea4a8928b111a5249593134a5144096113e13e5a8bd1261f44aa5224a11a5d93f2869085d8635274943e8593140a3254ba8352da0a4269610fe22c4386d13e24c628a08c22043c889132304588654945d8a10c52358105b541494219310be264be8b0a8a19446895102284a909089516a1c4509592a253c4894516b282a4ada0fabe83e9520712852d414314518932c608f49c9fa8e27c28d6d0b34ac51ca889332627d2d1052c43e89797a0915144097d2b248cba89927e58ca392a11a2564a95212751c28d3f0a2b46548959622ca969434941aaa48bd4c44c4b092f142234b896929e5445492d2b50d))
(br 147
(k 8 29 0x2b61320fe498b1494ad10251c21c730ad5442183149288f2b47d0499212d2568a11325446292a1e418a929410f2244751a621aa2856851d5728658d0d2822849c949262958ae8ad2be284868a9122264a305695114e438a31025d8a18a18ad10e629312340fa2c458cad494b5092aca4ecc49292e25a4a095129e59c5093d24656447889186204c294511a5246090d4b429c9696318a2d450895073286a392b1222b446847847a4a378cd946073146568409454e4959231ec2644888695a1d4286a38b22042057707f07e378ada8a4389492d13151456d25256d685f49c8712522c92359c5c4cd816491afa9c94313f10ea38379464ad3d3545642d4ad3362b29ca5e28a0a4922518ad4942b44f52b3544ac4aca31ec2b58d12d24a146acac64bcbd)
(br 144
(k 7 22 0x8b1524b448c871861ec478811261f45189f1432344a89297d4e423e10d3f18a4a4a894f286574589310b25a846a8a1234fcbd09f0ad2ec730c51025fcb18a72622ec0da5d8ad0866349e895494970b534c2344c91f2ae2ed05)
(k 8 26 0x3044c49792915d49427ab582f0b66ecd293b284d318a05d314bb0bb1b42ae628e22ae34ca30b58b093e4ad2523e2ec268911621643894914215d16292a0ab18b683e84aa0a0ea5a8bb27a92a7e30611e06f494bb22c60860a7653c30e32aea1414942a92a5440cab184f96a9f95a0c153c5a84b2f624a398a91862244888110e4ac4f89281c4509ad2521e44f92e5886f12221c40ac60ad24c408fe15a0ca4396b21a244448a10ea28c3789f2ec195491632f446892a8a13b4fc3793929e21c4f88124a978978a121a69851a0a0962ba58ca78de0b2d18431166349580bcb395a2d4439762ba2b69f84f4c691a224a995710e494318432ed7d0a12924953904325c52427c6f2042844b89e8e2224c89511822f45a86857d494c792b13e8f88f87308630c2c86f2baa38568b59764ed233552d))))
(br 83
(br 147
(k 8 25 0x28cb115213c1896328619c15a204a49825a8608b190a1825689092a2c41bd2d2f42eca50a517a19c5f0a51fc2b53f0a54bd2511a12f2f4949211064e411e244651024bc5e4a53044e5310bd25449561052a4a4bd4511a50ca8a7a15a3049914227e2d44088712f57c378670e2234519a62864e84bc43896ace57cbb10a25c25e5d9a619c4e9630bb4fc2ec2b4bd28c2b44f13f1ec0de5185d3045084893913d25e58c4e9664ac5692a0bb4bc4296a6a82be16ca187d4f44b84b8fe6dcd09aa4c43c892ab220c42899162484c30650fe27a3783f92a5143c89310a21c928379a62fea18a3a7e0d523cc318f4bc284495a15640fe92906125304979612861e4918a127e34c4888d2c50d)
(k 8 25 0x2ed2526217c9d8a30508a292a07a3e9a628c9d8852ea6949b99f2f66a89795a4fc5249e8712766084949f8fa254b397528a2b4989491764bcb50a31aab184a89ea0a4e85d86a931164958aba8e4944ec2ca7210d68cc113f27656821c7f13e2945695958c294434a49253545684fac62624685e8f221a8282c96ac68598c115a13c508cf97a2f6438928f214a828de9681652d152244b489f15a21c3c88d1421944c88512a2cc265052c443428cad2925d44a9432c22624353d1054fca297710aa885d89c84f53f2ec4a873354508b130c4b420413eb18173521bcbd08f21c2f87325e1763f8b113217a4a8449864f4c6a4a4144bcd348430c9284a9821cc3f8992c64c4254a311a2943c850d3d152284910912c44b4b30528851269285934c30448a1a11e1cc831631a69084fd392ee5e49096d2624349e88d132568414c32ec97))
(br 75
(br 130
(k 6 26 0x2922ba30c388911522c430c8f132929792ce47c4e46d12d2244fc478b31761c56129e2740fa9296d35430c5d89928446892a7a2924e54516329ea189f92d10a1b44689d1522c461861a424f90d0b325a484d3)
(k 8 33 0x13d07715a4c4a48830fe224a311615a598a123e0ea224418a115a22c5d9322a42ec6313d1b424ca7949242224548b34b43148106304946725a594a895a1d4bb0f21f44085d94a244508a921c10e53c2ec6f2c2569620fe314418811ec0f65186289ea1814a60a4a4782b4bb07d314850514a5494a786d2864fcb68872541943f89318a21ca88a128a264a78a906298259a1a18a2ec4391a24a6186192d28621c5293a10d254d314f2461fc3788d0f65fc52859ace18a25a5297614a9f83e939244548448a11662ecc308706f28d630870c559c7513f0bb244a196124a8689c8c318a2ec609515d420c4793711f1669e95a6a828cb30c52ec4985d94a2743d8a913f2b45890d27c272518bb0fa09f27e6289f98620c358d515d2ec968908ca92827e49c9311a23c419464c44a8991aa569670652c4b5))
(br 141
(k 8 32 0x21425a1ac4396349434c7b03a4484d0a3524469850b259c9797a12d224929aa2644c49d0852a4bc898ada0d50771bcc6863494498810bd2946187f2d22649c88d13a4a8294a31662ecc516517a4b44e96a25a5886286d5845bc4a88903da4a698c50d3214564c31320b26a89d11a59c978fa25a5081bd4125e2c4a894327e4e42594f14220c4e4c52b42c40de5d8830e66844385dafa5e89913a0792ed472ce15934c930bb3140bb58c6f0e65182ecc5204694ad0bb2a4254c343425a518929a61c48689c93223c2045a9aa21a3157714f1763782650d2142d493152126434c31472c505)
(k 8 31 0x11e1aa0792942687d2cc11a258b309a17c3e93b10e47a5a2fa4286a93a1a65480aa5e91e588cf92128a57ca791f11223c42906262214b51631a64a8a109ea5ea886993d112a1820c9fa4a629610a096612a2c2629852565b4439490a54c49e94618a4c4690a20a528c8305a96626820cd51cc314851221465884aa8a18a388519162a4368bb25a13d12a214d32ba5088f4e42ec2ecd530c1aa254d30da22c3c8a11622ec5a88d21a4c817a379462d46a8a50964bc43851a5a2c42787321a4f4ad)))))
(br 97
(br 91
(br 98
(k 8 24 0xbf49c54c57c9f93713e6584313f22a9184288f13e4153311d58c58ca794526e20a1589b93a48d2b02f8bf4fc5b0959411652725c1929391510606c1d84b29a224478b314a284ab94713e32c9992b56c5043d8cb2663589c9051425141a8a510e1e46482428eb82414610a113c4151506d504a6833882a86d583fa1a29e61c5f89f26e19c9d14f2b29381fcc68b60b21dc4b26e4543089913f2141ec2ca56096478509062cc4f8a557c4e46486148d1b1151591964c53313d4fc9093709616c34a3e04d2841d84e43b282204c39312242842696a13e4c857497142908a6850a7a4844c91d06e1a4830928a14f4850e208314a4b89e9421069084f9321348da4620a46c989454342a61648923a5148d90d29e49c9193d1021dc2788521cbb)
(br 106
(k 8 23 0x22a2622852d1234cc2585b10e1fc294bb08f23e32c1769f92d05d5444289f8fa1426092b0a12753d0cb10eb989e8f2648969513025849c96d07d32486ad212b12d4c45d9514f4a28892724fd4113158c324509271ac1ec48c6488f23e1b4a69962ec92838a5a9085096a14f4fc988872c656d3718d112494a092316a8d85089093a4c48692d09d4fc358cb10627c4344f9450914c412c9d25a0869288687a1428a86118d13d1b02847328221c3d90d49c274a7584089325610da20c5a92e1124ac39a3e5f85352510a5743292d11b1f4b6899a7a2568f895ac2112514a092127a5d88f8852a44948d91f6044fcb892b14225c4387b43505)
(br 90
(k 8 27 0xda4b44e80228f97609a56c8509f2b6218c11d73825fca997d2e65a491882a8251c9c89d252b083989e2da50c5b28414227c731625f82ed0548428250a4e08db3a5349098525249ca10fa2c825a50a364cca894118249c8a8ca27e0e65f8af992484b981f4b108f20c8f86711f2252d1211a53112d23a414b08c110224c414a513e4847f16120a0ce9088315224ca186090a2b2328262264650d64188f09e5881fc7d14a192938b227e414909760bb4851f11b17e4fa4a11f2564492d16225647c51447c272ec6587d1434849b80da58a5a4ad311230f44f8c12841ec958bb2d29284b4bb1940fa47c8314227458d1d08627cbf25c20c23c4e4998e616c4cd3f23e4944ad6d13325d052e60d44cd690d61fc56d4f1024c4a988d89f48c15f20c959732864a4bf49c47d1513931e4952d1820a912e5891f0ee13c6586b0fe1a44f8893250d)
(br 82
(k 7 19 0x9682ec8ea7255c4e8ab91d1aca19510b29e91b06511b2da5844b95d27a53c27d2d15713c99858cbb0f69f88f284195514142c68a89d2522ae9692324e3049ca8211b122828831050bb46c9f88d8b625c639272ae0b6279424a455d2d15732c7917912e1649c89d28623c598d18a796211e20a0a16644858a3a11b1f45991f4dc414c724e9289c92d23a1068d94113a54531)
(br 101
(k 5 11 0xb11420ce4f94f0f22868a850ac21529e8aba421629291f)
(br 75
(k 5 12 0x4cc4743e892a1a4e9291420fe5d8284bb454908828f62569885b)
(br 78
(k 8 29 0x2d28e92512521a47c32561246959411254b457d3911f41490802447091032a921343e8e6087245250e2204bf0ce20a434324928b21c4998b61275149597928416c5390a28a20ab4a461474943f89f2a24cc6492314922479242096a088eada0e221a50ac20fe24a8686a01a941654c9142988828588872ca868651429693746c50c9596925a5148f9392fe4f55709e95d14e2145b09c8932fc9893d23e2143289623649c7905b19ca08339420964789f26648c96a7e0fe47c4993f13e1c44e44291e224c703f90557c6b0a289e11f11c9391e0c62f92518e27a2848f8f21fc7b)
(k 7 24 0xaf817c9fabe5e43c98d192a2a3653c57cb7a5658c20caf9760834ccb998e2922849593948c4ad3723e1335148a93710653c5454d4f45155708a97627e4e4a697d46c8fac217616263858a3623e48859112162b087919258c3d1c14841f41528d93728655ca695d56c9e9394940a946c9193711e47c9593d6443d945139132a89150c25c4325611594847f))))))))
(br 99
(k 7 23 0x9c9512f44f50d08d92233a2762369694d26648d0d20c244b30a947c9e85648507f159494a8a360fa4c8b10434a94fc932469ca0a23613241ada24a9889294a09e9384ec8f22a22c86921052905214c191521a4851b0ce544c9093a4a3c82948f162a189184c94a414475510b32a4414bb25c294484bd2240a54dc43a864349e915152414a10588a299227a4ba1a1d44351d28223a5985eab224e5087922a0c61fc4794a484c1)
(br 95
(br 141
(br 101
(k 5 18 0x2560b14343a854a0a5449511e1e44891526227cc685908e5248e8d5)
(k 8 30 0x3f8bd254968c924e02b1fc4f9661264482f4712444b4629420e25882c4b510d17a488549061628284aa9212a2c88f04b2420b2488fe4c48e83f92124c346548419623888688ea6250c408590fa2c4a710d0a92d45891d0a916ca10584204596255f1264fca292707a4ecd18752424c45641452b5046257d10547458483246628f60b21749092d0ea0929311c4329472d2224bd13e1645094316a4748682844b24a2a87507511c498e632413c2709f0ba4584ac8b2866282f527056588872749b86842d1255f46ad4d28a2442184dc4095b2da544a19155f51d062a4a4a49594d0c2043494a9286a388ea6212a4956909c98a4552304a8fe2866298f1312a49185091e68d0d048d392c64ac4341421a4dd472c4142258750da4343e93124a474489264c84dcc50fe2049090d1370a72be869220fe4183093e24ea8893a5624e3885e94d2f2a188694d4c4d5))
(br 147
(k 8 27 0x1410258274b0abe20c7f13224cbe9472e654c8f27e474b19431929282747f1422645a89107f4e41223f92b6e43257d2c61744ada302b51c278810c958456d7f0489560ec15af66a82788f1324743a8830c9584ac89325c51c648b204b9aa9587e2862d8968ab286164b090d106474629570965049193911e1ac5304b8a39423a89314e2a456c990a9244354ab0434744183f8b23d82f48e8b50d62ad252b648cb1050d150a7494a8899354918928c94e45052b1151648e90d0d54b44b4b11495653b)
(k 8 20 0x9d045a4a414919672dabd98b03d98a6a8458a0a424142c93b122a19491252925b49e9410f69891f04e88f5049b95f356324a384984594123a2da4c57b2641262c4991568284e9921169b9594e418a9ca46143454bf947162ad8458832462726485a91e25c25c810a61222acad8970ea20c7b09f0479929887b18c25d3b0e251cd54fc514454d513248d2b1ab2c657454a5a0a12d44e44b43251524a27220cb511556ca905d4c43889f0633544353b23a9f90532c3246594709da7e535392b21373554523a09e8e26aa5a29a4b56321aa8808f4e46350c354710b532c4089313b484919631211fc73)))
(br 83
(br 147
(k 8 27 0x2ac1fc50885304438bd09548ccf85eace0f623c13d2ed8d4b44e84b0b256cb18671566a82f47f26416c4948346c27a96b0627a46d3f0a7a4658c4ed3f4848e823c7f292434919331234e42ec451494fca18830da27e3e89302febb86729e6342c8a125648c891234344e5c13546088d876272b9846cd54b5672b231a68ca789ea1a1643396315950c8d8890da8a89284aa2a908791254741fc254354608fe274a1a7a1e423d1d294c908699258c9994d35e4c4a18a92b666c3691d0f21f48d8672e620c918bd0b6284428990952acb1)
(br 84
(k 7 19 0x20a0fe4c846c9526250492891a422144492b086992829aa13a2f8c18f6048a4a828b11920b141448963102869311940b653c419aa2c43e92e13f25c829961aa21a6493d122264959394cc48c9892d0d50e26493e2362366a92d1760cb46c49a0a1eca1)
(br 63
(k 8 23 0x20a9294911e5849893d05663c4fa862724b4832de12e4543047923623c8e93113e182c796f106262968bd2ec21aa884490e5585a4c958c2364e44c87b2769184353970cc19312da4b43ca7e0c948c82a4208daee274ae9512e2a192b2da14f5dd392924849694512558cb096f1064c49fa822b210a9288d943524438c112e4ac9ea6e0c92ec9195726e10ca885da5a4c44389d1151e42ed6f2c612a1f435464a0a1aab388511d0d5414968ca23ab693146c4144a85d94a274970bb20a4744e84b2c62469f91b1ec25448c1c4bd4144c8159aa4f43d96312e868928d52ad5f)
(k 7 24 0x65aae82a7a4dcb093112d434b196f27247448cbd13e13d3244cd050b62ec429232c64dc4f8e60952ec4b0d548409513a86a0a8d85d86a8274528712423199211e3c8990953049703e13a3389993e27e9b8afa8211e4289ca460c94e54f12158c0e23383f0508e248ca38912be2d8bb12a324439412ae07c47a361aa08125c8f21a4748a85b17658c5e8a511c304338bd08e2765296211b0ce828ab1762c46083892325c5654113d43))))
(br 75
(br 106
(br 82
(k 6 14 0x23e4b4951420ba6283f8fa1225583f87d14231430992274114649611025447913329e9ba7a25a02d304949374f44e93159c28485)
(k 8 24 0x4e448d452da2cc4cd4711e53c3c8c11452ec1e4ab17109ea62998e22d426268c43952968262548ab176a9898aa253c3154316a4cd5714f12548d0504a97620c3d8fe2461c454a5623e2468694324a4c4b69830e24845445498f2da23d3d2a64dd3b14712d4ecb387b1564ac8f85a97613e3fac61162ec631230a951cb38389762d52704954524e2ad3d10e58c49c45a7e0a9174428cb1562d4a69254c43687d0989424fc4a89a6042544f99f3224e4c18b50fe5d821d272242625b53d09a27a5d9810fa6289e88711658cb68b3a5a8689c896a7a2ee9984a90a18a439510bb1fc4c5575d412a13e5c4714b44e9332ea3c8244a14544b4508c5302332b093113d4dd2107f28a53c5496d25a13b4cca787d2da3886124a584629150611529085493f285053244fc1a43e92d4846092b0f23024382192a214488909762d481))
(br 101
(k 7 22 0xa516a28422c4f53f2425b41f54d0629c84089a12a8688a8ba21a20c99a8e0a51262049193710a45a561d42a282a3a1161849e8990a24c4508710434849f0ab2824a44f93d0b24dc428ce21c4cc3a8a528e3c98a30445449521099a463249ca7a22ab4899abe28a2669e862ab259d37169246868869215445144f486a66829520a523e9290d11223c509492624cca691d16a4152d)
(k 8 21 0xc54143153d262224142829471225b4988b5474415510fa0ba8685990e2c41024a94109f93a9096d09511d3153d062932528919412425989c9629282d4908b324a2c4559472654d0599572462ad391762845d4c91051ec7102c53913a1fc9887915948430650cc52be2949e8a6a2a0cc959055043143c9154ed2504a892a0a9c8e25449991e1769684fc968bb23a13a959430e212a2748698123a2d49fad22564b55f2c621c21a294a48b313a1e52d28658cb10b5265252469384fd4314355c998471424840b34548687f25418c5a94a2ac90a4e21425a8693a27e4cc418be02c94a6494d21a4844284a8868b25a83f9662ac2384b4b514a4345d8ca928a4a3a0bb1fc9f8b524228459a46123435510b505aa563f8fa4dc17624e9186923a28a968ab434713044cc558b512148c495051272c4a9)))
(br 141
(k 8 26 0x18a27418aac8d52465144892a13c534870c91c42d4b69524c42d4a114a0850e2929310c22ec508f2125564a09234545145a96d11e21c485252f41371e5591762f42d5214742cc4785d8832545aa1a2a22a490a5a0f209c8e223c831662ed0d0a696a20ca88b3254bc8910911766497b0b521ab68a194a16650d2507f50421a389410fa244a90954842565b4a087d2ae1b44887927e4ec630964dc3384f1162cc5f4a529e5fc499230bb2a4a10339422d41c44acc90a62385093216a918591062743247f31505)
(k 8 32 0x24a35491806a1820cab0ac1f832c710d61a43a85f112266528830a51343691d0471f42889d10e2f45587916a0cb2669e92b0d621c3c8b521a28a4f54313d4c44dd6316329e4dcab354415250919063f8418712b24743f9255a40fa1fc3c8832a22f41e4cb2829e92515655c5a9635fc8b0a61050d621c409aa1dc449512864742849924a2743e84fccb156274a18870714949d8893245e8b308b2d43c8ce18a0c50aa3b91d0da4344888b0ce1ac1026a88724244992264b489289292a5a86a8f226213d354ab0f219c4392118c123484c516a264999521924947115f0ce48c33089089324ac85d0ea2f4529630f25a45a88e246414a12ec2a24848288b24a4f4868b316a20c509aa1aa9fa5a26218a414a388116a6a899a425645044584730e21c2a864a0a2824c86a871544b48a10f25d8c6a5a2b64cccb23c4cca18af8712da20d391521fc73)))))))
(br 82
(br 147
(br 99
(k 8 24 0x25a08f15a25aa4869abe224ada4a204a88afac24cd593062345089c82ecad15946c2848f11b0dc518c911b2aead8bd4b469945286988614892ba544468a150413b09a648b311e58c3c86b0f6929312365044088d2722852f25212e50c408bb2828a86992531456c58a4612f08d92f2c4c917625c448814951d0c928625e037982978c892224a589413253b2622ec182b4856cad4b4a09422d25f4999432e251c94931282b0825e6493f13a28c9889916e584bd96528e3055b57c4ed570d312d2349896126650c7b0a13143049da4625a9c823d3b1ad3d)
(br 91
(k 8 22 0x16706a8b348c18a9c982252ad89d1224bcaba7a1768a9630a7ac69289e95b16659c09721c41a722ceaba6215aac8608fa33e50a5a10e2844191525e8d86a8c512e1acb694925e0bb5fc97a2a4954306b13d0b2584b38f268c1748f29e2152b09292f1e4969392d42249288d2364fc3e89884522a4ac278850de16cb52864bc599460834f43d89127e2aca487916a4bc2623548927e9695d1764a417c3286f176164c893f262304c185da5e92850430a4a8a89e8ab256509a615a0fa25c244a716a56c29cada62929232c250c5992f0b523c1b4a12c44ac9e87d2f64cc4ad1b0fe2369795b13d24aa189297a59c4788918a2b51d)
(br 81
(k 5 12 0x2f89e8bb504c508520c4783b895122454968c123a164c90559822ec4186098a5685688d2c42ecb5)
(br 83
(k 8 28 0xad2f44e93b0fa5144785589ca4651418c7d3045088a8a0a76a1895a360914f498a5e13d2843f9aa059262a087d49446cb318d0bb4bcb509592e5883c9152140c2969291024549d92b2861f4428a110623c5891a2928e8569450fa25c9589d2b246c3c83ea4a1125984892a074de848a760fa308bd16a4545091d03ea4a28407d1fc919330aebf8871261cc238509764bc558531694753d3041aa3f879182585430bb0f24682b46317a256608418b31fc5a88d1564782d8b885327a4e448961073304a18c612e0e8318ad0e42449511a48c5096264850c9ca7a1aa4e49291d10a50c508a64fcc18a19762d40da9291513b4f4498c113a23421c850a12d43e89ea721129684eca11768ea5e03f4bc9daae25a494958b546c25e9e91d24aac827a6091b4941f52d2ce2cc988a12c4d3)
(k 8 25 0x1929e85688a8918c52763053d2ec2992b19247453d251063f87d1420fe968959a606aa46504988591574548e93324a9e87d13d4ac5489195a4b43f09508d192182508bf892a7648c9998a1a63049512b12a284b993364c4e53f29e9e8de1a60b2919330de1749883f1062149587d1322f8a792b09f88e9425d85d8d64acb993b4f4968278b217d830950c657c3b9231922445086b1524c408e3f9412ba292ab9252ec254ad0c14b55911d0ad494b1048992478b5)))))
(br 142
(br 150
(k 7 18 0x9c813c3991a4544b8ab0b10c74c539151104ad0cb1841764385b94611a568c720a4488104f99616a22cb10b72ec5bd050f2508af8b794641446cb126625d2b02855929e60c53c7b4e4539b107d32c9f975185524829a62be0a4a725887f16f59c828a32dc4688f2e65e49593347c0c7524a9a6e58c524bb2a24cc9f94f16a2da449452ea34d2f0979424acc1)
(br 130
(k 8 29 0x2653733aa495d23e5645e427e9c8628c08772dd1b0be939214979a518a264c295d50c4e5535248f94218a9289c8fa0feb485b9460a3a725b9622921765b8a70fa32c8901c82dd393148f943196a49592ea2145196916223658c58a4a09aa28928fa22461050a7299831c314b717647c99985284ae8a30fa5d5710ac92f16e28ca4a7211ebc98531a6643c89d2d215b454a1ae230a929454f40a12dc6489f154574390b7236c2892af64cc2c9a517a488ce8ce9d9454659692ba25ca19912b25d458ada065d45674a1112314ba91a03e8b34e525256564bc97110210a9996d28a454629a616618e628890b259cad94f31a5748f975162174429451225b551)
(br 105
(br 138
(k 7 23 0x978c10b9ae2524ac81765babe2ccb59592e627c658c92da9c9692564ec3c8b495f2a64eca7a5e0c1284bc879132a184ac6094957c9d8792e60f214e31d2f2e61e89719250c2f96913e1bc6117d0a14e45903eab2518959432053d)
(br 141
(k 7 18 0x142102284494b10851e428a50afeac8509820f6304c51322620cb1393145992b292988911024f87f28c26e509310a1234b702918b60d69051abe53c9993b28e5144697f2de4ac4f9a12e2544b9aea16f0a4a721743dabe5085f0c55649993b27e2623e898aa2142a78c108d5d52f)
(k 8 27 0xbb827c8503e9969e8ab50c9d8428be1bc328c51325bc32cae8c7276978a19590a9942087284a2a9e5bc9f92f15916e2ccc5a6627431c4392f13e142308a78b22f432cb116617c39a6e9e8a32a214f2beb592f28617c538588a29421643999618eb68b51f4b193b1370ab4bc10ec192f27a5242a98a2c69f8508b253c1649eb6a16e5a82c9621249d83e93a1595745ad3729e2745a93b14e328978c509b8ca4eca3b4a0ca9e86596221448b2217353c329a535a1fd854c41043587f0ca2446394916621450897325390174a12669e9510de17c4f408732c64a7a9c8fa5243c8b10a2a7a979822720a727e5cc978c74e49da7a266ac8a2af2ba85885c4c2a665e44c9750a15143f94928e53c5dd3f4f5690b72d295858865963166162638a70c71469e8ca2b2628379450fe53cd69754ec314638a71922c45a8b730525)))
(br 90
(k 4 12 0x5e8c116232d1b2a2234304a312e4cc5d915)
(br 168
(k 5 17 0x20c4895b1964ac244a49692fe59cc6a366749f8a728aaf8851621f4a18c1)
(k 8 26 0xc117611b30446d311fc46c8f19613e518929915a410e3f8a35740de47cbc98511e605310f24f43098a14613d18d754fd5f13f2c413127d5902e8ad57d4930a2449d8c1234236afa8a2725d4a185693932c234850c211a488c14cc4f42b627aa1933166af93b2562ec418cb236508c545445422ab5982244538215434c4a496d0c5286c1865ace2865882c5591965bc9596e1fc21460a5e18e50cb189110a2f4398b313f1fcb79671621544184f8b598a5185195626231c58850a7a32d330b10fe5383144b956244398b12d2304638cb2dd390285316ac5897f0c21dc419450a12345e8c10c922a6145e8afab22863c83fb4a634284bc8cb16e4fcb585f27653ca398d2ca454c70a165c2cd6d10214331c6496d0ca1dcb78c12c4285310b720d4905b8994e46098d0b22045e5150ee2344196713a5bc5998a18a51a3604f9464fc32c974e425cb11561b49e92f49537))))))
(br 152
(br 150
(br 91
(k 8 23 0xfa4481fc8705697634c41897196379332565ad6711e13306f25c4695a9e821d6f28457c3686a81b9762a48709717c5bd6b27e00c524a30fa2f45a9371068f82246f2562d42f88f1422b42ed831528d841a4a26632c8d9250bd11a34c5090e20c5244f5642b45e847d6f27e5accb24a3c86594926658c9b95b2d628c8d8d3097494c70792c61a62ec1094613c6389107d2745993e0ad10e1fca118e46c699b9061354354a331a2f413e51a4a3585ac55cbb2b49b8a70c732ca28830ad27c2351b1a628c34c5388f1961dc194bb494b1)
(k 7 22 0x18e4dcb2ab259c998831564fc6a83999618411a3549e85699627ca72721ac8f84691b31cbb17a2ea5a88da4a0891965acc6ace1fc3d93f0fa2d4ac92534c06f3243c8c70fa4f8308be1dc418b519606134cbd0e613e5d8651565184f8a723c176568569460b4478cb12531c2448d151164308b51424b82d47d14627c9e8b31765d44b86511e23629c29c8d8975acad2c431c16a3e8bd28c588651aa4f4a9))
(br 88
(k 4 11 0x648af94508f1966497531a1b4b9a721e45692f)
(br 146
(k 7 24 0x648698bb28cb6861064a8658c3788316e1844b9370d328611f236648cb17621cab8cfa861f43088f60cc284e864a3610eac8b727e3553728c10eb9aa610e9da721a63c86989f12e12e9b89d2d4192ac9562722741957d2ba6645a95328e918698c928a64c478c714e66cc0851aeaa092f)
(k 8 23 0xc225e08d2dc55d4105d2d459a36574558a9a662724584f86f25e1fc468648a296e2347d13a2a53d08923c4f4971392ec0c42a95a13a16d5152f4fc16a224478fa32c5d8ab1222b4244c90ca519aa1e45240cb4cc17c4e94f25cb1992af8610b5a669b827539139065a6658c9593f5149f29e12b57c7f1391845849ea8228a3589934c4e453c9f996ac81bd4126e3c834d3d2ea23c5698e2769784dcc92561d44187717616c3288d0c22843ca362664f48d96e6284f41a66293f27a26e5a8732c623ca3514a099114533eba862ab22b56500d62a24fa666589d16629c3f89996e56c6381853921c5ac7915f50c4e4bd4f48d95729e2d523))))
(br 162
(br 146
(k 8 28 0x27539176be82b2be8fa1e4b098b16623cdc98509a2b23284493a17aba869a5ea081665a8a92f4558911840fa32541106274c5069946c685ea8614346c478ab1924fc5397922ab681f43c8bb0f632c478b32864f8912544555d07d1392745185e92a134979821a64bc3f87d2b667c165833526645d4a91835e4ac94918e9688d8968950fa69832976604ae80d3324609972c6c19a962c479430b25d5390c14bcb1054a5a352c19492f20415d56d15d584194b107d1825848a83eaba5245b57909a25a589a62baa189d25c1295a5c10394b45889f2da2a46289cb723253d)
(br 141
(k 6 19 0xb08628a15244dd852560d316a51c51ac25d4454c71524e44dcc5176244a88b15b42fa5b4d499d16a48cb48bb2724acd09711228a9aa20a28cac85aa6e31d2d069a869483089498a244bd)
(br 150
(k 5 17 0x6a89e942544c11965b41a6346509aa28c4cc8f0b327c354b737255c639055c4448a916217ad0941)
(br 88
(k 4 13 0x3726994f4e53d382634549512f25d4b688d)
(br 159
(k 6 16 0x33a5e53317f26e415232b65b426e8aa862beb188289e89d4ccad8c92be26eb19511055f45452f2d2a4860a9e504a393b)
(k 8 26 0x9e9420c12864a8d52c22a4638b70fa25627aa796f12b2466a8699435fc5a86993d16e53c3a8914bc34cc911e12b2464cd3d11e50d4912355c19620c9b96e8285756158c18211eb0a7a639421820c75843a89129258c3f96d284518a912a3089e97a8a951115504948060ac2b585849f4dc2ec794f44a8a32ce306b18aca8614f2764b8d528617c4382e93e699570d34bc27c4787f2ae48cc912f5045ea2a5d4a898a1532662b29588a9925d454a7a26e34c3e9711462ac5b98a18a142315711945dc9995352427ab094957429e699c134a5b4a18a31521846082c29e94226e6a8a91f4649635a43540de31c4fa7a26e6a9422b2d28ac9921aabaa462c2615a11431a61fc2a89515282830b1a2ba5a89e9153726945245926e55cd0850d3d6145a850a0a2a42a862912292d49752c6744b699d5f4585810919964ad4109e92f116564b08a32760ca6388f3149d0a716e254628b52f539))))))
(br 99
(k 7 22 0x282236a48a91a62f4b195126655c3c98516209f1764dd15182324428918c8a5a504a495d2e23243c95a15a998a904dcc11a68a8a91323e86997a0972b55128e9e89e88516224496851cc5285050812824b48927e23e9c9610a911b1466993f0a0b0e82851aba27240864a2a2b4192b68ad13a4b869a7a1a615a629820fa588225871662c456a5a19214134d2d0de47c568c54bc50c7911556d25)
(br 71
(k 5 10 0x1624b86099228220a9c98a1cc3147f1662a253854a362da57543)
(br 158
(k 7 21 0xcb0a09821968fa868a92f0a0a2a4f8928c128c3049289914627c3591f5bc25c254509a628c8f9aa085132254d32cc588305151f450cbd0c894150cad0854145245095716230482a660853243f89d17a2ec5995212313e8a8a08f25cc598a320a4bc6493703544092b24a8a93e1bc8289918251cac95734c4e98a0974b44c9492de5d4a18c51a6a8961)
(k 8 23 0xb50b31961465e9a62042c46495225c428990c91a632d151822b52508d84551b184568c15044e881024a69a3620c4b93e4e50513961446d6531426eb69420b6a0a628ad23446c17a8aa865849785ea7218a9f86294325e204608b131a9284493aa489281924f8fa28539028d254e4c50912b4454c12822c69b92f57428c31425e92a8215a5096127c46c952466a89caa20a90fa1962549f1121125987f0d31aa1bc3f922112408ad494b88c11425452d13922a24a09fa7241525574488d52562044e9a62b29b88d95a1825e8bb8d30c61a63e96725e3549fa82196968a491b28446c4bd150fa2c45a93f234a894e0c545533))))))))
(br 142
(br 62
(br 150
(k 7 27 0x16231c9396e1a616e568468d30d216e3f9630f24fc308caa7216d5c45e87928c324ad2d432c9992e16ed285b98e272c28714c425c450b51212b4750ad1968f85f8c745425254d374bc32c12e4fa2a34ca88b117a53493af2414a28c1)
(br 130
(br 144
(k 5 11 0x17a27c5dc9ca864fca68b51920c28d89b9392dc3d8cb)
(br 138
(k 5 15 0xbf13227c658a33322ccb187923634cd089f97a132c08b5)
(br 182
(k 3 7 0x2f4b889118e284ac8c5)
(br 162
(k 7 24 0xa189d16a2e2574b296251cb7842aa631c31ca1097aa29d9631c52768d89e87126419299a9a16a2f5810c92242a250cae96f2b232ca6a662c55b0588991510b132c3096f4f4a6a6622450af227a4e4c08716a43169ea7e21aa78c097104fa3651ca99a653cb18bf0c225cb78994ac9b99d)
(br 174
(k 6 25 0x5c42a22dca39651322f499a8602d2f45f8cb16a20424a6996231cb8933112c88a1b522853914356c2f5853022d646839ace3229b8a8af22726285c50d47c47ca195b1424fca79372a24952f)
(br 90
(k 5 21 0x2c446d71644b79a93427045457d171654c489709f1fcac9650c22245099d139604468c5)
(k 8 30 0x20cbd2dc4589d0c619669897544b784885ad3f16b4cd5137216265a725953d059a6656c9b91f31c2723890258cd08aca366a4ce84e48511e4ac8d95b0851392362095b0c6044910b11642b6d7aa224a4e8625332a6664d097d29e4ac8db8259c13e3248528e264498590226659d0d320456da9065aa28f89c8feb4892b0a15113a67440a662d65e9c91516644b87f0c258cd0af20bd4e4bc94d2b21844b88109f08528c638d30c746cb789ca7627a9f9652faa88c89928684ec51d39494ad967065af29b840ab254c4e53315b5448fb020551692a258a66468544912241331c46388b0f22fda524a3028d9a127e09da7aa892b3424945f91b274448bd0a2184c519130232c58979286508b581c4a791b2749b88d94232cb72c61694f446c9d3124f81622c8450ba6445096e4888d89d26e4984ccc74fc2dcbf1122a2628b4b3a23571)))))))
(br 155
(br 98
(k 7 25 0x2722364cca799b25258c4cc8dad64fc3c9530b2a365f85e8bf31c2d4610875ec1ac6592e236ada624ac60c8d9820714e4648bf4f413e4e4648e2a2897a76272304e08b3286684328792364bc3049493f27246cbf3022f45aa2a2362648114709727622d6b2f64bc4e88309f29e594ac88133a5ec2d88b34c5e8b5a7216e65851ab617e8d8b68b73465a88d8d32da514c91872729e8614b730521)
(br 70
(k 5 18 0x5b89f12e2fc30e0a14f53f5b43c9632365f4409811a68a8c917a2ba4f5850b7194a28c1)
(k 8 27 0x4fc2365b97b19631c2d4a993f18d311323042d4bd0ad1d438850d313025344b8c10d596b07f2f465a6210a3896916354d39594a285b85e8a79592a614646d632ee5f8cb2f616e58a722723085890a2863c84c4b75bc2c48702c55910e8d94d2da648c893f5742d49f89c97e634a39632dea2832cad16a4b88d86597e28cc725e928568b50b75945ea6614d12150c21464a364bd3106496e928bd28abc89089f9964ac9d8bf4f418e2da0e6c39630f25b8bf1462f4ad16b11b2dc5e8fe24c1e4851825f45a8814542726051b18328653d3116f4fc3022cd6b58c5ad5312f5342cd691592845ad3d12557427c5aa66306b285f98325e4f5790b11d42dc979432d69084949309615c319772c654c9986b18e21c3a8979321625e8b30b52849e88116c4943999623623698a761624cc5fa560af93d12e92ab24fcb497b29a594ae96f2ee53cb89631424ac99a8a454d3)))
(br 138
(k 5 16 0xb883049c96d57c4f895ae25f4bf3421a6c0859a42224508b1a3e2be5a969)
(br 105
(br 101
(k 5 20 0x498408b10a73049793310a4357306f57c2c4a113f28cb527a3144888718e25c4f899)
(br 185
(k 8 25 0x13e0e62be2f4c8a7219c8316650c2dd2f11b2765bc3987716650c97876135312fe11b27c710ea0b70c1a725651b2de5a8791397144385d09a1c420d333124bd0d02fc9d0f21dd3110224c398b70ea2c45e88d24e4c827c830e210658838a5e4285b84d11a5085b92e06327e5acb529c4bc50cb593928cbd8c90a72dc2750d17a9e85e8bf22c0be2dcb530a314c116f0ce97e9c827c9d21c2153f13b49c46cc913b13a264a39592c43048b0a32f44c49127a4bd25)
(k 8 29 0x15951cc130a1e43f9712a2af97914f24a9889594609cabe92a4e0c14ac928c0a8ea285f93121a9f8a291a169434a11313146ac9f98f131544c0a5e28e2b251d3f18a28cb8886aa22d2a292f60d1b12b14f5ad53116051d6b57c51a7267c54d5918524ea794516d4bcbc92b58c15946d392e25e49796b256a183c96b2f6544b4a7a093a9a574a9a4a27aa792b28e204a88a14ec2e2544468654f4628791424fc8d85ad3d50c5a8b790d27a25c3a89898a2be9cb2215f4e57d04f8c75ac9da5e99921)))
(k 8 33 0x25624ec097125e664b993f17a4c4a889ea8a29a3585baa627ca1863ad616a1396449f981494144bd1592743125b8b22242b52b12716ec28275255e4322928e21325089c93f4c424a9398a30264c8d0a29392623995127c31446a868d8979271254c4638c528a0a35ac1dcb113131c939534e431d3f1274ad6301d47118e9c8c50fe4589f8c710e16c5ac7b16a23497046a3665832c16d47cc19972feb198b28e5cd6b4e4c099b2a2514a9aba2be05749c94f27e5ec5b98256cd08875a458c568b6938bd2621ac458cb13f50c2b57949457c9109da4ec088d2a20cb13a9c92b31415957ca793b28e50cc495b2f2928bca9a4c4a88ac98a13ec0a3628426250d1b29a5758513d1222744388b18a25c638a721a998a885b9812f2674a695b162b4858a4a50c5a8c52fa2d225c5f97927a65a8a64921))))))
(br 90
(k 1 0 0x0)
(br 67
(br 130
(br 144
(k 4 11 0x712862dc6051b35a5443d8cb29a146478bb)
(br 150
(k 3 4 0xc711b11e34c9d)
(br 162
(k 7 18 0x1510b4949434a39a917e24d1b2b20a34cd711514ec4bd9d15b15b46ca48bd5e450d3d29e2861c46594f3822dea49470c719228c458d367428445a7a142448bb17a6042c4751329c89ea2a0b194766c499790c61e4a12de2acad97b2662f537)
(br 78
(k 6 18 0x978b7a1a4cca185090a8d89291224abd8970f65b8434592f42a28daf210655899a7a17e28851850a666643d84797a16e698699062acb108db8a2fc9288f1322f4a89991a6144c5)
(k 8 32 0xb484293b10d51c1625945fa8e2ad430ba21a3687f4e451d5914711b16e5eaa2162435530c71a61923f8cb2ce6a4c28995742722dd0d1642a29d8f2162bc89dada0e26284c8d3192314368c7204314588792922ac564714dc0e228c40a72448a9ae22c60a48fe42a362aca1125302ad856c4c8b8a9a868c50bd2be2ac69a722249294f2a650ca8a5e47c244b296911e59cb890d2e6284b7a7a0e2284750c386f4ecb49711494dc8d0a898a18a9e9750da2142cca112218e2dc5d962196538a895327aad86395f1768d8868ea16e314d304591b65c478628f224456cbb069a1a5387550c102c0a6e18a6485992f2a629c4489eab62c4bc91f3024dcac8c52ba5ea662864cc3144e4285491341b8284b718c3ca6e0bf314891372361e52f17624430e508994f46986d0ea2f515)))))
(br 105
(k 8 32 0x1322ac4f8f22c5252721d417e988ca32405ba4e8687f2de27ca78932764bc66d3146c304ab0978cab985b8c62362684f8ea24a3588b09f1ec4c4990508a357cb989f25e1425587b2e2204a88c15f42844c92f2765744b87529230455a6e4e86084bd0d29c359370ee17c928b317632c27c7121428412751465aa260c649790c62ec94a1a5b49b91a1392a2b995f0a15a4a9a7a0a14f498829c64a1a31c4b8bb57c5984e93e2622a88d90616e6585ea6e1d53305fa629091512f0bb9322749d97e17aac97b12e2765184198232c2f48d93918220cbb09d684182409560ab5cc638de25e1765f97321ac785e9730a12fc930a30ab32cc904193217e1469ca62275253144dd2d)
(br 150
(k 6 24 0x11b4bc5388b0b256c9d8a317a27cc78932b4648811825342b65b48dabeba8a6a660fe4e9510b707f16e25d312b653c6585ba2a304a6aca142a2927)
(br 155
(k 8 24 0x4a4ab4e42dd2158c5389495a272989461211812ad432b22044c93e56c11550cad32c9e89ca9a18a286564286ac97b4c45892114e5595b15b63cbf8c115f4f53317b53c524638a697b4cd6f12122a5f86293b04ecc518eae9590e653cb49a558c539452924f456cbf16d4e52f09e98e9282b4604bf06522a1dc598a3182664b73144546f02a95abb84cb1a1b43147508a97ea284ecc52425649886509f60c8514e1424c4568852742fc2dc3c9310c22cc4298e29c930ad2c414e4e8ad494314988928e6454bd1251312b45188d145524c0850979454305891695ec57c5f9892f665c4088d0f22dcc506524a304613251b)
(br 144
(k 1 0 0x0)
(br 85
(k 7 28 0xea8a97d1462c4a888511525c4e851861162304bd28aaf85d90268418a25c5189157c508ad0bb4948689d2dc9d85e8494869632dc8a8770ea16c244bd09221456c8f162af8530f605d9252fd5f2f614c5888f2b44f4928530f623ca70c528c338971ab18a9993b286938315330c50ce615272865444cd752ca1d48a84511629d7309d12e5448a8ad24c2dc8d)
(k 8 31 0x5689d2a214557cc90a4a8a28436893969127514a88b30da0ad19416686a4a22c3d87113e50cbf12516227abe1143a8604588932a25f97a1514348d25214557d2f1395bc12c1dc650c654446a6209c97eaf95125e234b7ae6184524245312151b02b41bca11325f45b981252204c724eafa2a1060bd31c22c9f1920fe5b88a8c6272ae97e1165985bade5ecc51632a24c4a188b02b48557c9c88f24e0e262898906262378330508b1604a18c52a2a29151268d9461515a4988c50a294357c9e96e47d330c508d8a722a28cc92b4cb02b52522a93a760c557c998a324e4ec971910a69432b465856a361fc4498f11b234539450ea56431417a9894346c9e9332b654c418cb17e1b43287924e23418a5e96e22c494a73243242153925c15a5fa2a18427c64925106408c109c95a234a888131e2dc9994510a58abe434bb)))))))
(br 130
(br 182
(k 4 10 0x524388a49421d49b91525a4f4928c9)
(k 8 25 0x4b9121625186514e2fcb88648fe614b387b12523c2cc8692510d34c6396e18e3689da5e1460a63288f07110d3249f10d2fc538868b12742f45887213e1c424a31cbe989286a48452745905ea1a5d82742aa1a368c88c8a4ac2856c9d0ca2ece0ae213e2ec538651465344e90d2246c45e9495451b086a925442f425c7f06a21a3885b98e6149b88683290a5954330234d3918123e36932060d1b524ad9c10e22241c4a32a28693f1324dd4509d1d4264265490e24684784fd9154cb797b0bd13aa897118e9e84c8c905dd3910d544da8e223e26945302574589592f44b84298e21a3688f91a0e2538750d32ba1cc8f8831623246389927417a2750d18e234c494d12e2cc5926e998a8a5a0651466d591454324639371061d43387b36a4f4c28972f61c45f89d12628c47c3984284e8e65fcb1b1618ea7863b6a272c286106a25a4dc9992b29e468a78734f41cc7b04ea3627cbf2dc2fc4f8a32aca1))
(br 138
(k 6 20 0x25e4dc2dd3d05f9672ee17e95b2228431d2d57c498598c72642ec8db421566095a08d97e5693d13e264c08da0bd16e1e4ad5ec3a85e90a15a27a5ba4e1635645b8a48bd4dcd08753022144c97d50c2acc9)
(br 94
(k 6 18 0x8514520cc91251fc7108523c2dc4f0711641c48d0d61064f4c7162169434588a32f2234ae965262164bf13118259c469792da5249ea6e127494890bf0bf434751272b41d52d)
(k 8 34 0x10d12f46c358811060c61ec3b9625f4498ab02cc654e43c84f4c434cc111218e5688f092a3626438897a620f404ca626c44b8cb5f4c09912d21e495856a3663c608b129ab291f0990b70b7264568ca868570f62040ca5b82d258a4e0fe9c95a2242b88113916228c4090d2ac1e9454955f1810b88ca34c32cb706b0f53927a2243c9454dcbf06f1622ac4c57509e2ec6091f11e25c658894cc0ad2dc658b129ab292f23e3052d12f21403997e2726e41a94d514b705d304bb93a2146591f11e0ca4b84e98e14508a5b8aa15a3d8568da5081452dc639a6869372da4c44c8ad1452ea154b485913a2fcb125a4684e8b105f8ca1c4988413223045d8cb264428971d414e868890bf4942fa38a722c4968971764f850824aa4a7234ca69751255e4e09b12da16e28d312665442dc4d1493044ad2d2744293d0da1c4c9)))))))
(br 147
(br 90
(k 1 0 0x0)
(br 72
(br 134
(br 145
(k 7 24 0x609431a667c55d4f0ea214358539aa28a268710b12542f82c5432f25153b0bf4f455d8f053a7a2ce9485d99907f2ac4a97e17e968d30d62929dafe27650c9eab65bc2fd5f05fa929f86f0551511325140aa4e89930469aca35a4682dcad4542b4bd0b1324454710ea1624281ecbf2546aa3612a2864289d2de2ca5f9712be6543a84fcb72868a8bca8a32559)
(br 75
(k 7 27 0x9e812a559aa2842687d2766486090e1523a854ab250c599250b2182588bf12617e4686a96e1ac4c89c84197e4549994d286264ad08d31c2925f89e9332dc2c5252b215a6389915650c7b0169aa2fc5684796215a3781a64a992a693328625a468992ec35485)
(br 105
(k 8 24 0x16e08da4a4e9392562a450ab22b24299112d1465a4548b32545e88d9aa14f0792dcc994e2a4498a12e62f43588716631c519290f650c9fa7a08d94e2c44196e2545e9290f61ac4993b59c23657cc19a53245885b1662f460cb71955cc4986b2c654ca187b2664952f0379aa2a4269250d61d44a8bd1062843d9871665d8a682f52b2a2c09730d65f44a87b0ea20460446ca33544685b92611a5892d17165c4acd0a7624a9f8acac64a45d97e0be13a5387513f254358b111a284ab)
(br 66
(k 1 0 0x0)
(br 53
(k 5 20 0x28c46cd55f4b88a92864ec95855ab22344e89308d2c42697e18e28cb30812364c8558d52ec50895)
(br 183
(k 6 22 0xec5d94209d2dc0ee63c3c91b1bcc39aa142b9838963236c68950bb4ec2b2bb95213a638b332431cad0a724c16e478951662ecbd0a29422c82555f1462ec469621423d899)
(br 150
(k 8 25 0x2545f91b0c928cac86491e17e568609252aca88588ab4e4514928c12f42f44acbf0be4ec6384d05bae25645da8a1d42ac951060ad2fc609620a1274989b122a254c90c71c416259ca889330a5f8bd16e9c86e0b70c6304478710e628c4a8a175c548a394e234219aa0de2762ecd513a17e5195f106614a29250a293a6388a94524a304978a33365e85fa5611e3e85d88d2c42c4b30d517628a5892518c3245709d97e1625e98f06e274468f622a17e648a715a49b4612f2ac15a5390e24c268bd13a514418412361d45985d0fa1829285b946564d18b10b7234234c70753462b44685b98e50854cab0379422c4a70fa6143a89d4e451)
(k 8 26 0xa914e1b4c68633541461dc9e8791445588309a5143a89582ac592361b43a84d11b1fc4c8a22a4c681fc790ab4fcad0ab5dcbf081346adabe06351b2a64ac269292fc1babe24cad8fa1464ac3c8bf0b21ec2a4ad0da5143a87d23c5984685f81e51b192302928a21d4469a357c3d93a095835428b02c69b90595fcbf19f4949488d2ee68cadabe304bd0870de2f42b8631662ac3a8a128a1aa469760b310658cbf15254cad87b0c61d45e88d156588a28928c1324d29732ca4f4ad9912fa4545348d04b2b4a1933176638d18648aa4a93b))))))))
(br 106
(k 8 25 0x11e1fc3288928e2ecc189910217492895896992095943304c9156164699670bb956508852529e85da8e5386b05928c468538fa06488d2861d42a94f0f62143f859282439250ba5d8a34c4069174278a10ea12a50c9891b0ea53c2a90e1b4c90d61ec194a31562244288d2a42acad17a01fd2d12eb3897992614329332e660c32496a7a9887d0f228c236a692d2a64ccad896a7a1ec3c94206559c2252f27a2843e87934c4bc55a4a13d0fa478d32c628c8d96763428c9289708f3246994f4ac2669ea860ca14634d3d214b70bb09529c8d8ab17a2dc3ca4629232223628abe97b32254c6f2e656c1bd2d1925dc5c53d1769893b0c927a918378b74ac4b4a6a8e2044e49791b0da4a45594d2542ee98a4a24a5a44a94716e4c49e8a4a46a189292907112a47889292c6848c9e97627a9f8792524ecd19472565044e5850bb2764a495aee2544794322a27e4b5252b4bf)
(br 70
(k 5 15 0x2462f5150bd27aab8a3115304948b11155b42be15a9698118253c8da2a58c648d32529784ca6214e42875)
(br 75
(k 7 31 0x4ac2ec3794d08a21c9493f0654c44957d4b4b98b3ac627e9d847a8e2842769291531c2ec95266568810ab24c13b2c52527a4acbf05698b346524bc94f4b5231a611e0ae60847aee648a793f1a605a6486d50c2a46392326428c548ea05f96e568fa24a34c254c121430545)
(br 74
(k 6 17 0x5197a1fca18a1a362045d84784ac8f27e46d1513a27ea187d32418cc105197a4186491b0a750c3d85928406e29cb897e544438590bf4b4a398f182568568bb2c422aa1a4621446cd3)
(k 8 32 0x12b2625f95b0e231a156698588239462a45585895a17a5dc95b3e2ec2681545893125eaf9772b64ec559a130224c635412cc698bb9a334223c698e21122b41346d2745dd431025f857cb12360b42594115628c3f8590de19c650bf29c2ee2c45f87314651c5e95a264d18569661f4699829285b88d8bd0ad504548432860febb85e9462ecbf028cc7956569828a88a8132c892f1824542f4a09395641993b1a65f85eb4263c4bc93102928b731c30413d4e48d93f132524a18bd2b44eaca91834c504a49312fc56c9eabe50c1bcbb25e48c608a38bc97e46c3592f29250cc713123c505390bb454bd14e195450ad0c72ec3e82ac49a2a5f8d314e5088a8548a316621cc8a4a13a1285516229c36865142648988890e248c5d8c90ca3044c8a11d449428cc909e1dc3f8ab252454359230ca21c5448f14229c85))))))
(br 134
(br 145
(k 8 29 0x2f43041922c54317a34cdc9a367c5b8c72fc4282fcbb53c5246713d2b2ad85fb1a14329e4ccad13c372608ada9e6356104a8c92fcad8850b6d7850d7f17c63453860992c782b47f28a4c8cf94f14527a564989872a2b09330b619cad84f20c3a85ecbf176a38ac93d5bc4545ed5757c514a38de28e2ce648c512a2ec6385684a9821ec4c95114951c9884d0ea34c2c4254c92ecbf11518a1c41b81b8a73243389509a15f51c7b30229e5d856afe29e51c85564c78a793b5bd1b)
(br 105
(k 7 32 0x12c2dc53c989252f22f2b389532420b36356998bd12662c628b304e99258898a7a56419255d2f2b254583125192b982f4c91666382acc950c21453a760a7325630ab0b6338284b71ac50c2f8b707e5bc5192e2363d82acc91aa3a83a94516e494ac86327a4a46297e07b11a8d8b714658c8303044a9aa538751622f45588912e314bb)
(br 150
(k 8 27 0x4c41a44e5312e2514c199127615c209476e45984488d68c408af939544548204d515a5185144eace17c3a9392ca4186092a15f4bc55cb72729e8a2ab22ce095325710fa274988751024958d0a7145234b10c10a709a1fc9d99250854d310a71662a51b0832b44a9a327620416e8d9421aa2dc5597330410657ca49311cc2a45b84695a8d9530954e4558c12c4bf0a108db3e6e4c916222a5e864835b3e92850aca142b193931c0fe5d8d527a1aa5f94f0bb2dcb989e9394a497)
(k 8 32 0x268304ad12a28a469150b70c72b4c508f1311e4bd0a91d46a87f0b71aa2cc3c88d162c0a364a4319531392ac29c514af96e17e05e86e0d2539821843687d112c08b11521d44681991e204388cb95a06e6a84554917a23c4996e2622742a9151e44e57315f1025ccd69772b2928c08ce2be29c928b112a5cc6389a12a336929731262cc4957f1aa454a18c68d85b8c106e3023392532e2b42747909d5cc478810ea2c44a95611a254254d52ec27467ca3314c9094abe12a5d86b0c958c999511424b93b))))
(br 146
(br 105
(k 7 19 0x644c18851462dc4c8a71815651b11b19c5bd631630bd18ab79921414858b07954c32450d474ec17e5e94712e29ca996308d97a574b18670b254c378c1314830ab4bc46c6315d29a4b49093d10a5649d8609922f41323796e2ac1bc972862c4bb)
(br 100
(k 8 21 0x8f18b2a43f86385510a1fc518b62cc354b712e12e2fc408a710a254ab011cc5a82258b10fa5ecad9432d2cb8a08ab17e1d82fc793142b83c8134792ad5f012eb189a4b4ab6b42bead97f2ae2fc3e87f0a62dc589ad0f219c4b8b318c214b49792822f411e568932c267cbc87d564598811821828a8d50613141e47f0b119c57c479461592b4cf98e25a60d9746c25a6a84d14e1948a93d0852f4314a90a95a458d2112d30429c3546297e2ac5e92a2c4bb)
(k 8 30 0x354bb1cf02695a1dc5988112618a9c8a912a1634845653b3024b84ea7a23c5649c91554d41162558628379762a43e94313a3a8bf94f20c8d81aa1bcb30f2102559592424ec539432ec23c4a89914e2cc5597a0bba625641e5611561355f2425684c4599761848a8c50ad29c399a110220ca693d25a3042b4a91471d44e89097a1761764095618a9d83f898a363045dab2a083a89924c2b4608409aa29c4e8a917a2fa9c8bda865656911b13906f504558712b4968811825b8c08598f250c4e8bb25c2f4564bb11b2dc4c4970fa2aca18931025897e05e95b51ca193b2b24b4b48651821d4598a3857cb1262ac8c12420fea099f0ba5697e63c4085e92617e8a8a310a2dcc7)))
(br 158
(k 8 21 0x918c128216e2624e4ad1022a52d145584518a291a36a282bf96d50c4b83e99217e6994d25e18225a1766097a25a2a8a910a19c4b8d32541c4a11412be192348591065143e843079154504670c12ec2b5230a09924a857d2f4b417e4a9a68a84a8bd2742ecaf8aca7653c638a11511155842f9a32924c4d689513a918609a61769783287f05255ca794318e5b4548951469c89c85ba86534b68d329228c3392f4a44cc638bf23c1829194d12354497ab6628a88d30aa1f43587b1512fc409470c91e4a0864a864ec608950c94842beada5a2b62ed291330a134d3912d2764c46994119cd5)
(br 173
(k 7 39 0x6d17e1833555f2ee194b198d2ba24c58849aca4cc4c885145314aca6248cbc891ac228a508afa920a68538de9693b0fa624b686aaa255cc08bd25248cae94559cc196125e214c697f2c653cac8b11344098514551c4b4670ea18a5848312a17f2dd1515931c2dc8aa425cc4bd69)
(k 8 29 0x2b4478852fe2dc6a88ab721aab0891ae25b44544b9a622a508bb96d2f2574608d329e2ba9189d17a6e48d9512c2649470c113a34d391623222361512a6525673546f2f251c645830538ded18d1aae0de2198d0b72c416256b0a15aac85f8ea16f16d504b28c8a5a1925f8b392d29e62d7d24228ca39aa14e2f896b4625a4bca395931a2c54913a12d2ac2e8930ea564a38d31925e8968bf2b26343a9611322c4a38f625a504b39595ec2845f9651a67144c8c08bb2c22a4c697917a28cc914163cb688f0ea24c5895946c41a9a17a4286742be4b55317eb69850ce1f4d5272114328a10ea24c4183794931a68cc50d525c4b5475146441aa9c94117e4bc5897617a3d86990a322628832da55cb086aa8aae86a9494cc2dd4309ca36b984b4bb27291a6215a0b12b5310831762b4c5115242644bf9631623249d8ad584c7)))))))
(br 106
(br 95
(k 7 22 0x27c3f89f9a6504a694325648c1cc2dd4d28a8d9a50a323c948a19760c24b48d0a305b1390cb2dcd3192272919370dc28c4f1975740990dd1b0f6324558a127a29c7f13912d58d3f03fabe34c610612345c52911e1491161b4919b92b629c928af86e5697611657427a5d92f0fa494a397326e48c5e85f0c21ec4c8b71424f8e23784fd2d08d2ed1f15f17334c9189f992bb855cb70ae13c3d8750fa194538a31421dc4680108650ca28d31321fc97)
(k 8 27 0x548538a94b4228ab324428554f4449853061768d817c22992154352722362a52f064952328359324940ca64946034c9f12e4dca932411e5490e13c8d8a323e1bca10b22743e88d85194321c5497723e14e9188f1424bcad06515a2842ec9e89d26e53c5583285934c870651b43b8a909e8de4b85d8591424f89e84396d2565252d07f58c2087d2462749b92547c4f58306f46c6542a48d0fa236278ad0d32ac9e92523e978ba93325e4e53f01cd412848687d12e27e9b85f0a1106434539520be6983b99212e4f946137284398a290d21c9e92b17625c4cc518770da64923214b70698830bb65c872864e4a49810be1dc4591b08213cb592911a4fc3e8869464942ad3708723c3585ba5e48cbd))
(br 134
(k 8 27 0x2b258c5986d25a3243ea3623c1a89927e4cc256324bd28c5d4b10cb08d27c4c8ea2e29e815234d2516e5e97e1752145e92515409a648d33026e4a885534a2344c9331424e8968b712e2849983527a234a895a05ecbb17e1f55727e2a44c8850ad46cb711a1d458c928ab34c648ca15f34c929652a22ac4b8ad17ea68468ba91b1564f49290a2ec4b8ba97e24a64846aba236a894f27ea18c18bf24616746c9d1967149e82dd2d1760a79769695f2f49f85b95f5bc4b8cb0c20714b4d09652ee534e692331a1d45987b11223c659521a657c4b8a92da50ca6942ba846d2326448c8d90aa28234d317e5152f11b0c90c928c5fa4a6444ada516f5f42f4830a351c2fca28fa264658a10da17a3a8ad12d25c14eafa662ac2753d2a221539)
(k 8 23 0x1062fc1554513e4f4ae89711b156a69431964bc4c827a27a2fcb71465694515250c6994929ab28cb3229c89685190a6d48d8872b24bc0e8bf0825249b96d06a134c90a91d417a5f8c714e27c4b8610aa32c519122a650ca392d06f2dc2dc2fc97564518930ad1912829f85fa3618e918b31762ac648c09590b231cb710a0bf66cbb94327e0534b4bb8852b63e92911e106438a6976152568378b20e25598128cbd04ba5a4dc514d31925885e83982f52d1564ecd2a72504c08d32fc588c927497a4a0b70be31d5f2465944c8512824b444869a362b45386512e9984292d23446ca1)))))))))
(br 141
(br 111
(k 1 0 0x0)
(br 99
(br 130
(br 112
(k 1 0 0x0)
(br 142
(br 138
(k 6 22 0x28c28a4cd811864fcb69b12dc658b317e1325398909b324a7a6e29e30cb292d2524ccba9692b2555a115518a1d43e8c32b6c8842ae21791264b43e9425a4ac95b0c097128555122324468d3294978bd)
(br 155
(k 7 27 0x16e3421552dc408c91664bcb5b025945894f1321fcc699924242939052b0616ee284c8fe272a783d09e0fe5392d5240c32dc518cb3066c49085d14e5089925a614468fa14ab684e55f2da1f499b4a2daa5830d491364e8af89f1862bc5f8c914e26c564911792c4c98c4a960cab6a4a2b25e899827af24949c8aa8ca2f4c5)
(k 8 27 0x56c9c96533a2f4bf929091524c984e95e2042c46117e17a4d84789b2b2644a497903d1620fa4a55b0b129c8515e2b25ea8e16e5da4a5b42755111a4bc12f214a593b29e2bca485f24a4fc5d9625b4618bd0d21fc4d85b89d0ea1492c48511a16e302afa963224c8bb1475b49114f13952456d332765e44fd552da0fe2f54b0bd13d5102dc832c4214b327629c4e52f0c21d45f8bd1761a42664385d92253cac8a730246821c9913a4d8db0a730c2f47f15f5c4650b104893a9c9550f21845d99286816e4a49ca8e53c1f4b115b2145d87f4944692f2942045d87d14a484c503fa724bc9984da8e694a789fa961625d98909fa9e30c9795b5444fc5d92f15e4e4308c32dc528c559c10a869712522942ddaf38a524c188b14e276b68c5043b224c9790b730ca1)))
(br 97
(k 8 22 0x52d3f26e1dcb684197a16e9c89b26a2ec0a64851f26e10aaa87709b19447c472a44dc9d98b26a5b4bc9591765395b49453c9b94b2462ec2c93b2be588b88998a7a7e488aca721529d89fac24d4296969332724d420d3b5444fd872460832744708312253828838a7e2d84e97f1bc2da5e8c20964fc9a96223e244c94340ca8f87913a524b3059820ab64cca790a10a5348f95722a53c9494125a3e89911f15eb189c8224ecb69421375fc4e9492f25b41714dcab93b252484bc9610fe634a894917a42aaa5a496a8a06d2dc649350de214a887f1521ec5e89d1410a74dc58885494a5)
(br 66
(k 6 19 0xa78a731aaa9492853726a34c498a91225445e961048a1a5145989d10e61cc8886a9a55c4351f0a54dc4092107a4bc5889990d162274378a72853b)
(br 87
(k 8 21 0x24a31447ca117a28c4c94d21a1492825fc658979755c4a297753c9f9231b621aa3a9628ed28998a292d25224ca0925071264978cb14a106628a753cb885f9b6548a285141324fa964cc91942242282a2b1a0f48d0da2f4605250a511a2f4a925a1423b89293a28d3710d17f1320a751d0d53c23cc514f32c5192327e17e6da7213e19611a1065ba6e65c4d8a90ce5649a8c528428c910c51c49c92d1372f45152312636d150ac838af26050d25e29e3796b28229c918282308a9235370a32f4498264bd4941f4a505d4b093ea093328e2744790d1264942a4bd3142462955545453c499254e53b)
(k 7 22 0x1061a62942f4833141b46509f4bc2954909b45413629cbd2ec1412f56d634648b10a5284555390a54b413917a28c4c94a9ba8a0fe388a38a323e4bc3c8c93021b43a8a143426441a9a03e87f08a284a6899314418a74ec2f50d17e1d4294434990d21bc3d9762dc588a92344dc0f68688329221ca686f16629c9b8a111e1364c92f1629d92209090d162928990e22453b18a2849d))))))
(br 134
(br 112
(k 1 0 0x0)
(br 97
(k 7 31 0x16249c122938a582443e9061642183d0be21c5b88b30e24c3387b25a276244968de478a5a86588890b490e23c228752844f83d95229cc92744c82689a96522a1925ba4e1d44547d0be2643f89f2d616e9f8bb48c1c45e90a13eaa8db)
(br 87
(k 7 22 0xc507d2a423cbd0de22c53c9195f25e514a3a961252dc9d13525e5682a5471a526299a5a1464945b92d4e415a48d4f146142a289324a20d150b891d25ea296308d2b41f8750c628a4985baf251c2dca126a3149da4e08d2c4a713324a60d1f09288f116584a897a1849892f0be29cbc8a1196304bf0938a32342342b0ad0f43c8469424942fc9d0c227c338931232f4998589521365b939264284db)
(br 143
(k 6 19 0xaf8ac94b0c14ecc296722a2146285f5250f62f4a78b126a5fa4e24aaa8af92d2763188b30616e5092f2d62929989f)
(br 142
(k 8 23 0x1b114f1271fc5e55b5445ad9130229eb88a78a491a608a795526a9783288526a4bca726236c514296aaada6242655f262594a19810b493a17a28cbf9592ce2c5451b65f4a5a4e296628a8a722629a97e0c5524c087d2f656c51d4b28628a5f94d04897650c53aaa4c49cb0e0832444d9311822cc6117915f4bca19310fa27e418c51474e44bc8526a11a4d8db22c24e18aa397e2c45b89b4940c12fc8d1b62dc9c89195a21c6294225e1f4539252b64c46da6615f06b2dd251164bc9986087b29c18d7515f50c49d3508b07d2dc9b12548c53c8d2aa1623085883d9225d8588a70fa3684949114b4c4a286114e5e8272929492c4b493526248cc093325e554ad3242dc5453b14f13f57c494b73065dc9d07d2344952309d14c27c9b25e10a10a4694e1221f4928c212f246a790e3220855552f0a753d330bd314d3)
(br 98
(k 5 17 0x262494126336918b70ea4bc3893924a3045193228469a4e4fcb5933)
(k 8 26 0x15f2724bc6d9232a225e4298525a2be4b46981f8b68a719624d2f26a20c21d472461e45b54b13f4953b12f22c51c9916e4d84e92f1a64b429226d2f1a624c969334c45b9251b6132a385b53b1061fc3797f1162fc6990e53d4509fabe34d570ad0274c12b428eb097a4e4b49812629294f0f63222c29d9733025c4a896956426a4e96214f2be454c889b12656464af246967092ab2125322af9a327e5b4b89852d2a3915146192b39351325b817c872bec18af89122a1d421cbd28e24c3f93f5dc5244c8912b62cc4b49b04d2fcd29354bc12668c479222b43d94e17e26caf9653022ca9f8b395166cc282ed4521c6485b8b28b4a8a564c4ae22a456cc915951c598ac94e28e4c4ad53c244750874d52304391a26c8516525a122a2915272534514569921325f8a72844bc11a97af2614a896526a20c298613065dc2c53b06f48c539a636d27)))))))
(br 138
(br 112
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 109
(k 1 1 0x11d)
(br 142
(k 7 21 0x2ce569325ac66d2f25a34c21cc53223242f25088322c294a304c95a1d4518c92fc314459020c8ae24b4698b7126b69451f53714e25e9985f92f0c2324418d318a14b27e57d4f25a4a4c294912f5e4bd96714625ec0891a6629cac9752855509395a5e85c53724e56464856a9248c458a725e2fcc1)
(k 8 28 0x1464f83e8c54bc14229497a821bc538d325a23e5e82b47d0132aaa5e5094a59c294a71922e2a08a08a528d371414fc1ec4388125a929234ec52c9796e2fc5c4a5855c9caaa5a4a69a330a63c6652d2ca20c949755b4b3857c9a92d1a65053718a4e441a7617129663ca69332525d4b3942b08bd12614b4dd4914148c272919352fc2fc91a4a0d31429da7e2ce16e314b38fa2644893324a18a4e4b894152c4bd3f29224a5fa8a12d2844ecbf3125249f8a726a1bc498d3246515592bc2823255f2fe114299432ee1bc2765685694a204c096115e1f5250ad2ec1429d89126421cc514e14f324930bf14918a4ca464bd27)))))
(k 6 25 0x26e53d1d15f1451fc4f93114629cc9143544969390ad20c294bb17e1c4294708c3106284a9052a3a9789b24e4ec6991f11a4d45e8c5))))
(br 95
(br 112
(br 147
(k 7 20 0xa351cd286aa5a28ea294105997a9292910d4d4495391392d42f56126228e2f45192f11a6282f46a9792c2b893126a4944a4b514d3149f8f6099122434628bd2ce2bcc318228d6304c8d521cbb09a9aa4b4868bda4a568564950e225a5e8a398a3552b1350470590491d4a30ee34c3988751c524929222ce51cb2991262494a6b360ea244c302d496a9a435470ad4d4da8c1afe11e388b307e6b52b096851a1aa388d2623c89f86f0dc93)
(br 146
(k 6 25 0x55c181244568b509f52c9fa3e16c458030d52ec2d4478c56242821e45aa3e30c1f87d28616c9907115a21c588c51446982b44f8b547c1f495186548a32de30411c9351c3d84fa6215a91945)
(br 143
(k 7 24 0x4c96609ca9a9a96a132578650e22ec3c8750b53546088296229a488a49121aa2d49491a14926a62ac22a40fe1671ed4d0992ec54a6a234414d5284414908fa16a10e244d515e3052d1494c428e9697a13525e65cc39b5242147284872be18aa6897aae268893525e4b093108d1aa12a9a93112d27cb093f1c4ad)
(k 8 32 0xb2a1a16f4344b292292948498714e4534230ce29291a8e1ec2ec0b39024fb8e2d45ea9265cb885f2b66cc9596b18b152604176c597f2ce4a49c94b10e5ac1765bdb3256c398127c6cd350c393ea2822d0d4fcada8e10504697621c2195b0b628cc0ada4e58b10d2543e93529619c5e8338e659ca28de1aa5152312b17656c5493516a3149c95e30e4b44693f32e5bc549b316a4ac868f6978829352962a48698610d149316a397116a9789318a14526a3da564849699f0a930d570d985356d2f219d4721a9796b09f57c499232b4a1855cd54c4b18366c699b28a73d2f149314278a68c257cc29792462c45e96126214906f51cbb1822b4af93109e5450d12f2a4b28868c514215c2796b2c24e5052de52cab8ab8a910e3d89198624d4f))))
(br 130
(br 93
(k 5 16 0x6d9329f95e23cbc98718a11ea387319604ca1a5ac9595e3252f1461ec4f8b5)
(br 97
(k 8 23 0x7f15f354a88a11965b49a8b70613141f4b50952865449c95928a2cc2c47d18a5494d0d54b450c9d1230b70591fc485435bc494a916556c5bd4d26a2b6b68af07f57c2d8b795f544485290a92a2a285893560c584a893518a55cb68a6aaa9da7e26e26e5487b11e0aca782f5370772845787f30e17a5490d184b484722c57ca292b31a52494935276135584aa9450fa4a56d2b2504a689b97a8a8b585a8ee398a78548770b79125b88b22a434c3a562b21dcbe8a926a5442792927c2565b93f60c92859c775542864a8b114227c4589d32422c3b90e0a91dd370a68b5a92ab99333661cb798f32e2cc4594310e15550ca49351712dc578ab8fe30ecb85bb261428aabe2deb386aa6eb184f8b313a1bc9ba768f8435390c550c6596d2a20fe2d4b72d2372494a19151622f44789e1cd1d)
(k 8 24 0x2f42f48b0911551cca18a334a604a114e0e2588869320fa0db1bcb482d87312f434a72dc4349930a50c9d08f2aabc81475bc9d2dcdb96d34a64c3a94349414e1cd0d2f22341394fcb753cd30a10a717a3798d16628c408c905a16469943137225150870a14dcc509fa725448a8c52d408d22a5f44090d2649a8539269795112220c142469350995bca89390e6a381d49593220c9a93f2ae51d5f0cb272919591630812349197b2a234c868712b255c12f24646929256a79391a6a393b1266a821c34c932564c8d54941bc86a3a26a25e95937055234555452a213c4bc7308b10e5091d09911e869620fe0e6469b60d547c9b93f2564d45191d2466295e26a2c4a9)))
(br 134
(br 147
(br 109
(k 1 0 0x0)
(br 97
(k 8 24 0x5babe4e84ca465f44a84196a18a2544e9451665484e9262cea584989f94e134d509113a9684fc59c4d57c16c912865bc1b92d2463b82a52365c95810e53581274508c085a0fca393b0ea1f45887b17a2a41ec950ee20c5a8e60a14b4af8c913216224a10ca38954ac9d2764fc8f0590ea4ac3e8b123a1b42682893f2744948f10625411e398811526289e08709918a5bb060ea2641b44a93a3145f4bd15221d5f0d52d452d9715f13a4781ec4acb7132af9a312c1663d86492a12c3ba460a71ed2d1fc14b2643d276314d28150950d557cb50bd4b44d5310ce2c411eaf94b2564ec9f8c51521dca109948caf)
(br 67
(k 8 27 0x5b94708aa465843d8d512623ca68b39320d2bf96d272166978648c2246538a1ade2ce8f82cd5168c5657b0bd876a384197f2da3144784b0f65da9e2ce1ed8315f1063553b0b10b304a8b30da5bc9948cbb1a64b42655f0995ec499811230f623c5999209d29c5996e28e2647d5e4454bc8ee2b209a2b25985b25a5149a859b3e0dc0c94ed9125a514a693533e4742594f1fc479b70eeaf8931760bb1aa5981d9821ac3e8bd3022742d81b36e2dc2599b52c304b113b34c1dd832625a525)
(k 8 19 0x4e8c90b72c4b684d30a1825a5250f62764ac598a72d42d48d0892f422a1662744fc451449c8552dc3085b97a14b53c9316513f53c5987b22a91856a760d62cc548bb10248c4197d0f613a4684d17a4c83d8c89323a825836b0651c3c8bb2e62b49694b1261d44c9232766a8a384fd5f2b4498d31921ec6a82d0ea4b41264c8d51a62c53b13b2f44493149434c57c3787d1ec53d23254910910b515a3784c49cb2a28448a5e2ecbd88309351c20c598ce29627e91af216a2f448c811222346aa7617a2764ca4a17a24ca38a124a258a5a5614634c770379822a49288f2c4af))))
(br 143
(k 7 23 0x16e29a5656718a32451c8728628ea78aca9213f2dd2514710e968265674d451c2865b92d13959c578cb13951ca4ab21474e5630b710e58d250a14d55f30c51d2f02bc871845d9871664bc51c4687f1761bd4f0871ec2796b16a49430c350964fc4f8c92e628d3b0b3a7633957)
(br 159
(k 8 23 0x14b2461625d96b23448cb70c24549c83054f494275430589269a8c51521261b32dd1d34c50cc90594b7256544509792e60b74e58b2ce2bd1d0c245454abe13b13b5e4af28e61ca58bca4627c628a91392dc52d6b4bc53c4942f96e2ec7b09f09359c5b857a8ea289d89d9221222dca296162c5796729e19d3105392a5f49583a8ee4c48e89f067324288a389f2d45e8c0991036abe27ca91aa28aa8915296a684a8d526224c4785514227c488b529653d43072152c781dd5f1922844f88f0fe48c23caf3140d44793a09f2d462852c7f26a4c94714d19c1c8629452844552314518a1ecaa9230ee278d52dc2a462916618af94716e45557)
(k 7 19 0x5b43a8cb95e554d285b979514c48670afad62dca684d11e1225391a15e698d184f85bc7d0ca5b8e66dcd38752968e8b686546d96a53c4995e61c57d6b1790ca2eab695f47416e9c932b38b585a96ea38b789508eaaa51452d8116e0770dc3aa6215e47af229e9c90e0992bc4896b0ee2b4554698ad29c5a9761b613246857d4d3549c8bd4541221d4509311022ccaf2a421c4c98a26213247429d311425795716e5ad35))))
(br 147
(k 8 33 0x29c8e8bd15f14d3425142d51d284a08af8a116e648a08fa2f46a98623a5657117617b21cad05090e388c1023cb70fa5b4c88bb10e5155f15e2a43a8991820fa509c53422042a4951415f42543291d3244692924447c10e1ecc91421bc324bd15a684b30969929b84391a5b42ccd514e2d42b47d0c32bc4c83043b4d458c2ca8626e8e861863491494a583f26e50cd08a726a2bc8e88113c18664a7e0b34dc5a94359d3b02552b5345187b0c32f457c9911a21c569412525f45dac215e18a59c9f8b315e2d4619592960ad52d254ec3b92b0c92dc4ec8f16f58460d2924c5e4598a91922846a8c30ad50c21cbb16a13230cc51610de2547d48c6da2a4bc98947)
(k 8 23 0xad142979551320a72344fd572bcc383faca2a238822ca8a622dd371554842dc8728e0ea968538754742bd252c224a5484e98625e1552be9b99523e55ca489b90e10e5e8a91a64c8c50c50de34c5a853a926a849a7e16a4e46aa4617a57cc58bb2c66544894912f4ecaca820d54ec34d3f32e565250a92ae13e2bc60cb51529b854aca2c6b097125227255cb892d56426e4c895b0e2a46aabe09526e4e4a286d07a24c33899314a114d29e2bea09292769f84e5371372f52314116d3029ba6a1594fc9193529cc30b68b3abe579372f66d8a693f25a204ac8538fe26a9b8911b64a4a789fa465b818a3e8e21dcc192327652443827c2cc459872ce5c48714650c9a95a29c315814dc4d48105b9425a8db09915f2d43f87b11e29cc317a2da57c5e85904c89b97a2cc2c95a9589f192624a18c114230c9147515)))))
(br 91
(br 147
(br 109
(k 1 0 0x0)
(br 151
(k 7 24 0xb618327ec3abe1a68a8b3a6a2bead9953462e221d2317918c3b84e96611a3c86353119228e8e8a905f20426c6487d2c452c5d89a5a83545aa922ce9c94b28e0bedb83bb1e2bd2d02793621ca59732b6314698912da2bcbd02f4ad9a3262538ad292648af2da4749c94716a29a6a8c514963c5da9e1452465383196a56c8a93529a31453c8e95b22a69829c8715a56c9a8c51366494227e0bd2ecb518a244af94f2722cc9943452941)
(br 138
(k 8 25 0x8694e47c12b0f2a498757cbb8c507948c3050d1922b4b50c394e278918af94532230ca721c2d48e9872b62b43c8c51864a4d18439432de9188694e47c9902c22d491987326ac8a733e58c4c96757d49091514b68c314947457d9129a4a54f0354a10bb2945e94d47c569a30fa292628d324658d41069af268c5a94118a30d370a6a561e4ad96d2d25842b234ca5136af835aaca8250c5292d2b49b8a098610a489814942925090d24a1aa3e8b303ea4a5e85e98a256699290c5474a3)
(br 165
(k 8 28 0xa310655c278771261fc478b32562a42d4a693a3145688508547426c8d15e15e698ca97a2440be13a6989896a23cb0abe1a65786997a2561dca30a31a6a684c55f4b466d1f09313a61a4a0af96a5345187f61ca10b315f59c428af1a62343b90e16a23cb99432ce5b4b894517647c9683729268c4689b087474508d60bd4fc30c8e85f57d2308f8bca7e5a84291f51c30d250c33144e87d0b52b448d571660be958910b5234439321711929189910669c4999b123474515a313f30cb692525663d4f)
(k 8 27 0x648d50a1aca9193518a4393f23e2bcc797704290e5c4c896d26261456cd535e68ca193f1312be5249c93f31e51d4f0c928e518a7af24d462856ca291f29e4d4a49792ae4ad5f23a51ca68bb302192b4a4a24657ab214630eb798f021d6713f28c9298f3249192b57c57d730852465091f15ec1828c9b2461462b4af079284544512d402dabeb394f23e1f4928bb1260fe919833241fcc515e20c2748f0ee2cc429860b51aa284a29512f2ac9911474941aaac92530c2b4a3a6a9682a48d264514b894929e564278b30da2a424a4e4a19492b653d4709c96aaca5a192918474b55344888706196a0524945194f0da2a4229351354b4919921dc598712742d4649422642465a97615f4956514f0de29a468968a114e5a9a608d29cb29251062846190a065125274c929a5c44889911f20c598851425696229253c4fc8308ea92af96d24a4ac9c8588872ee698699462846b)))))
(br 143
(br 152
(k 1 0 0x0)
(br 81
(k 1 0 0x0)
(br 155
(k 4 12 0x1151634942d8ee0da9a9a3272324a089d75c565c1)
(br 167
(k 8 31 0xb110d52c9096a07f1415dd6d3222429296312d324b889492d2c6544588c9132244b3a922bebd8258a92ee23c4cb1e07aa38e1a7e03fa1a3152b09d324aa9475ac1063f8618928c3122434832bc6484e12521a15e54885162264830ca3243b0894bc152418ce27e218b8847a921f4b48d615e2d87b414336578af8890ec8703e986256628c10f61ac9784696a2ec5894a06d0af27d051322a458862925294438495050ec4897b27e6581841a8fe5984fd152b408d27c8686d4143555515a3145a93f12d5ac548992722ec184c307a5a42da292315052bc415590af65ca197b27e0c235857922114548810ad5a42bc794542348704b13e30ca50af3045bcb3284096979292864e46dd2d0d22c41494bc9cad6b394124a2e2bd8b39822eeb78c931e2e69f8a50f62cc9b)
(k 7 25 0x5a98a2749993925a1053545a8c52ee274a69672244388a92d26a7059d0b510a26c548914a45894709294109112d5047f0c93145257104fa4a4e83244896d27e5545d8961944d90d1520ee5a8a20c54856109110ab481fd0d5443245785b0e6274a489b1c40fa448b510a30a0a102504488c94542d4b1564414308a90e62ec428a52d2159415152825085a8d2115284c1)))))
(br 81
(k 8 28 0x874344d4a690d30e2ec54852a622f49496a0db5153328e142435051154b41365399206617929c6cd334bc0cdcb2524ac4fc63d3712f4ac4f8960c54dc868d326426e50a2a18a28e8689f24c3242f45da0a4a4628a50764b4698f61661364c862a6e67c1f89789e4d49488687d2844184149b33e4ac488832f252d3f1051fc26e82a6627c2f4af14a4b41825085098a8a8d35ac0770fe27c5e871096294438934dcc514ebb85e50514b61d430994c44dcdb4740db2d545131294698284af4346493355c5644e8b52ae3546092d1a622aa2a4a15e0db18a579052de2a4b6a6e51c4548294a29ca19491924b541)
(br 155
(br 152
(k 4 8 0xc31410f25944c8a915a4b4a1)
(br 86
(k 6 22 0x28253443a2a55449947246314928830b49426ac3c96b06d52c279232662cc538bd1b64d436c9125a4951d19248458959)
(br 130
(br 142
(k 8 22 0x2de1625e55f30e06d2857726615eb58ac842aaa908710a12444e5251552869f8a197a36c147524649ab0a55e4c287f2b6509330fa14207d18c5088710226d212726285083e992604a58af9861e43996f15e20462aaa186388aaa9a3023149917a07f5e5250a11862d43e9b125a5349c9623082d4af33e13c2153335649430c928fe16265862af218ac38bb862b56a58c093a1225e84e4c54bc14e4cd8932e4b492862a5e2929c94313918a5e49699957c52ca496d14557c97a2a0a1524a195524a9f86185a98a4942d4b88c30e23fb4ae0836cc30b613cb68628fe16ad584897a122928b15bc7700ccaf10e4cca118a24c5887127e36cb587913a2d4538a497a2448d)
(k 8 24 0x2845e86283e8a52343183e90214a378a9162133354a58451624d4a48355551b6379611124b43682588d2944e8c528411a27c3e93f1b6a78d524a142354612ce58cb504d8964c81844698a1c4b397a578355332da24c3f87330e50c598a71321aa4943f8830e62cd4f2446481f561162294628a92aa264429391392b221462a9261858c27d5b1524e41383d18a25a58d7d07d1fc6059d10a1422944287111252c549390fea28c095952416a294a08fe2b2ce8b08ce1cc5888527e928505d7634c33561aa4694d13a2f477))
(k 8 29 0x9f0ee59c5a94f2ca234918fa57c548142288b58c65a86f06b3044c9332bc57c4bd712ca6242e93525a4e440816ac89712854d3028e82e28e942a4891099097b36584c184b11a5294129653c870991c4648439861826da2a2742342726d95e674389792aa1b43289b26a5b44bcc525a1f4a59aa2c25e88e85a98a1e4b89411225241e4c311a36c454d513a2f44e46294526a91861a5a17a6483e9a622a2965a85110e5444889b1920fe6a94113a4b4618bd53c890a6a3a5145353956423a4ea4223a928b1))))
(br 77
(k 7 24 0x2f450a3a3141f42450526a524438a7234288919aa5bc29c4f96a0af48cad027a3a29ca28ce29e8a829291a3a514bb082a3a19c4b1550a221ca596b0b529d5909f0791761acb51224e41944b14298821c554bd18a8e85120a2040c88e8b52ec2ec65a8a15a5988ea96454c910517a96a1a184a08a5)
(br 67
(k 6 24 0x4f0659351024e4991422de9989997a3046294b47459c59c995144b55908d68c1268e9a60de6481ec8d0e612c498d329c2446498f0ee9883b8d303e59a1a184a08a5)
(br 152
(k 6 22 0xbd0ad0ee2f4548434b5264af10d284c396b096194538850bd07934ca887724423c69a6a122648ca98a29aa08a28c255452929)
(br 82
(k 5 21 0x32d0511d2d4a126a354448b310558c948c526620aa78949492c26997d0c52745e88eab22b496923)
(br 160
(k 5 21 0x354629551264849c8bb2a22f4699290b69595b2462b54f25a4d4ac915)
(br 48
(k 6 19 0x41447432d4f182578a907123a4c88294e958d326a1a66a82345a86530e52caa88516629c6095926a95a921125e88299248c96933)
(k 8 26 0xa5a9e34caa8c526a9582f496862a0aa78378ad1222d45d93f4cc4cccb1b616a3b8628cb18d0d0a28c54349093926a32d2306f5ac192274628b51822ec5e94b1a6958ad1793266045083ea8e05aa9a51c534c90e23e8ad2eab78c517615a414910a3a8ab5857ca732a5e5490c91934154f004a0a07d29ca789651c3047714b2b4a28c54e41f4b794514e5e93543406492232c46a0a182514bd07d1dc5bcbb0cb2bc414a10c4aaa9182f50527234c63434554ad053a725d4aa873332194909791762b45e96a5449a8c525a99a3a0fa2bd290a11764d4b59330ee304414b50d25a45386510a2f44888e846976284414bd16a16a60a1a2aa568d318a4c816a699232d653c628bc8632bc2bc5a97a29a64a1a4845e5352664b428ab22aa20a53caf26a56464ac616a0b528449935296578b30e20c52bc2f96b1a62ed0510a2a46a8bd0a12b49985e8c1142868910b529c968b0a4632515)))))))))))
(br 87
(br 109
(k 4 9 0x57c294ad0a0947284d515f6244b5150ce11a9b8b3)
(br 143
(br 152
(k 1 1 0x12d)
(br 49
(k 7 22 0x2be11e21d7f21a8292b1412ec2d56b27251c2821770e62a4b79961325dada2445e89d17728e4782649f1c5051052d427c869aa9d84d430cc50c32d4a086a97a9d89aaae106b092521a8a8494d50f22d4868ee16a5043893928e93832c1614dd05504b889124e9d8bd1162d49588f28e4681428687130c21ccb10d41430c252d61649488d25e9689d8cb28e564928c52422f4ad)
(br 97
(k 7 22 0x4c8912724a4a893514a32ca6955152274388c50aa8cb564ba87091e4dc5487113a264950873542d50d10d25ab384b5350e25884ca421060a11746588707326447997252af85b0de13320c24a99821cbd504b3abe1bc9f89d5dc242308a5196454265354dc1dc354a12a413a4a9c22ee2c6afa9e2ce2961853727e2753b14b0cb5dc4c8b5435050c50954b547)
(k 8 28 0x2b286a5a22c4c9352964dc9282da244a501855532c494a509e2445d93e2669789d1624fd3b0a30ac91a4941f4a532c958911672ec204d515f67496b425f40c20de468a33ae71cdb91534e26eaf93e09ccb89127e4adb316607f0a35644d88f1529d89d91a5ea0a0bd0a513e3544c8571222cc5ea9e29e3784aa9613e4d5790cd8bd06d9d2e2828929764bc60a8e0ad28eb695126a22c4ec19c9b272454508c51154d4454ad27cb51051410b6a5e37a6e4d492ad60cb24a5044e8ad17a0794948aa9621cca93e5ac4dd6714b4fc494439711225ec50a1a3058313b26e11515252c4e8aa94729a4dd4108317a4d452899494276a38aaa6e5449a8a609551c4ecbd1bc51d7108a93253d630a92c44ed3327c3a8439222be51cbb32e8288291630427d2d12f4ac4b0829b321d570c50b3a5a4dc62a5e304479c213e3b927))))
(br 152
(k 6 24 0x2ecc682f8d50b51344385a8ea48c5683b0bd1c42d5350e126a34cbb09932c1426a89c96a538a78b5142a285a98a978589864cd0d24a504aa86a83c91e96937)
(br 151
(br 134
(k 8 27 0x11d49c9593915b15b53d2d08d2ec658ca98a2a43053508d16a2c4549450a7a4e4c93548c49cb784554f48c4f858b0613eababe07d57c9a8bb1aa2a49d92d55456c2352d10224c8715714e2749392314224438887091302284d534c17a918969aa4e4aaa8e16a27ca29a326a48c6586f1aa2ec3889114221ca3a0a05a93ea294d31e5f48288eaaa0b321c3c9992e24742b88d28a554c789b0de19c5a99753ca48aaace20ab186aa5a08731e37a761551a6a7aae25aa3a66099414388266a28d314e588a912257c40853ab2474cb14b23c4e8ad1662b26a85d812a409aa69a9e2c249857c8d26a6086a94529e6280c64744795f264c0893234628d349d790198de27c4084b2ae48c4ac99095304e1)
(k 8 33 0x1372a23361f4468a70b228e3a89110e5bc5446715111a5bd4915209c8a6a2a52cb78a95552b34c9507122a4784a976304294a784156d2424e59b13734cb78671462aa4d96b05d2d4454bb2c623c14a9b98226ea48339622a44e942043a9e2d4b5a6e274478bd292304c518f2ce0d3264c78714541d4c113a18a5e9492429d89586998a18a50945137524256a49211c44aca71450de2f47d0cb4ec4884a54f27651d6316a2ec27d15354584a690532a256a4a6a14953d2d2661a62555910516a2846084f98a7085394b0aa94a2da8295926a5ad3713a2f4414931494b4ca85096a4cd1d04549f2345bd1d0ce1325e89128e2ec9c865a9211a9a8829aa5644e92d48c25ab3814a50ada2645492327258418cc516a5045b4d529a5f4504932b2484a89354dca39492b431527))
(k 8 27 0x31a92830cac9425043852511a59d1528e1f412526e19cc32c68a9410d651c4e88d2ce4d4949395845648707913a2d4891252c44b4588e20b530c60c5a89694f27eb3a460318bd27e5cc3cb066444691d2c48f08f53430430c9291d29a2242647d09926cc2b462a44e83591e1224a9772be24d4b0b88e10c32852d2e62cc2d8790d62355943424cc504fc7094726a86886932295232822d457cc526e494ad0a38f21ac62937282254ca92535452ca313734c13246849452cc351cb99672c65248e95f2d248c9b8ad2d462825a2c4c310e4e5a315a59c5194221a2c4d31255053b)))))
(br 155
(k 8 33 0x48cc119653c17a29a6484394e48496a761964885aab25140ed1d29e3847f09b20a6282b21c24296a4ec1aaac95f1222b2a091529a12a9a97114a828598e232c9f0c0a0a2c68a94b0ca1c49593928aa482426a93e96923030a0a534c9020d050f2204528c52564e4648fe4844c92316a32c890c91964382424293e5091d1626185aa621c2a3816a978a910a1fc488c510e4ec4bd152cc6593127e1369194f28a20c8e8c319c48c9310522c2545b04f843a4a2b4a89352425345092d1369d9451c24749889328c698db)
(br 163
(k 8 32 0x494828378a58f2554d50e12645484a90616a414c51292349f0828d51622a4488a514d2151f0fa5544e942136648a49054b430c5d8a118a324711821414143e89d0828a92968f88d16a5849c93f2ca534aa97a304648c523c2d4ad0671ec4992328a4742d815f60cc907315f16ce29852de0e24745a943256524a897aac85a8ad25a2152514953c4c89f9aa0de6094e12a21c4891f23a5995506490e30cbb09696a2649297f11a2c5750c359c1dc43a9611a828e143490817650a9209e6287b12614947c6f15a56c9585b2465148e826d2310e244b68a7a5a1666a97526a314828e1434a59554bc3843388294253c4689d1622943d9550fa2b4868c9106458db0bb32c0db1363c87d11a214cb92f16a6049493f26a10e6a8bb29c2be21c468b1286539811421f4658d55e4458992d64ccaa94b282414528c51c2518d3)
(br 109
(k 1 0 0x0)
(br 151
(k 8 31 0x6282f976224bc8b6a9218a388bd262262c3870a960b359d2d0c517a4a84719228c9f2aa5148a91d0a2864818d4d4c90da9f8f658c9c87712653c3044f0b518c9b176192488324a78de6a85e54529a34c4988d2ee58caf95b29e1368a84d0c66545d8c39aa4382f46489321cb329c2c412a439150fa184ba875324629732aa52c828b5136478354a72644596b2663850d196059d5f29d0d31e41427c991054cc9886716a22a26c7b0a71594b4b48992964cca094f2aa63c828de5ac4991d4ec47c2928f92d2aa284870de56c9892b24624ca291d2940874352311e66cb19732762926994b11661cb59332825545a92b20a38557)
(br 145
(k 7 19 0x9915a304bc857048abe648649aa0de6986a87e0de5d8184951a4254304b128a324c18e609b254c307f1793242554f10a28419253d670de608d303b30c324b30bb1dc8706aa92544b09312de24ca786f13234c5f4349c94104f16668461810a3f90e869bb0be18c3b93f3065dc5156104f2c543)
(br 59
(k 8 38 0xf22d4e11024f8bd21a55427ca109f1742147094a07f038a3eaf85f11e13c3285b1625ac5a98625810a828bb11e2cd5f2e6384c793f2d6ab81aa828bb27eaf81f2e619c2d96b1c231820a4f8b514a2c4c3196254278a311621c6f0aca0aa5826a1747f2be2841c8650f22c4409864c44897309e19c2d88b14652ca088f2d6294438e11822ec65b060555771aa8293e5aca088f09e1ac27c708f20b527c7088f0ce16c358c652c4148721a1bc384a5a7e59c51a2a1c24681ac868a32426a90516219c30c8f18232c468e14b457c7b28a24c6991d)
(br 181
(k 5 19 0x16a294358711222a5152ee5cc969211621bc4689b1c228c988bb)
(br 51
(k 5 24 0x86a4e0a120a485872d2204498330b66bca192d106b3a7655c47c912623845a51d1a666cc1887)
(br 159
(k 5 18 0xa70af8af86a8b65d44598624ca791d11e4c4b999234caa94b434ab905)
(br 55
(k 7 32 0x304312ac92a2c45299223c428bb0f221a0a49824b45996d272584928b543494951176af96f2d29d973064a2a95849559346284c39912725bca88ad2e64ac58aee25a9894149c4582ce8690e698b3946027ab22349d85b1761ac5888b19634d5f2eea79752964848298f)
(k 8 33 0xafa4e4a8b130c0928a90e6284628952824b40f2ac9aa20a4c93e2b29094f176ab8b130c17a1f49692535e67cbf98653caa89b23c469450f62b8ad2620c94953b23a59c026ca757d3b1ec06349c58875066314c92ea11c5a98655caa8d32964150d31e12d20a1662ec0ec2d8472c2684cb98b16260c2086d29a544a1969346504b988349c9999216657c428b110648886a3a4c53b0bb38401fd275643c89d354a095523a314658851822cc4594b11f2ecba921162066479053243148290611e0e4a130c1765045085927224458966354d30648649750ca16ca5a4a1625849a9332346089d14b2ce5558d2629d8e128a2844ed2d30634c8e94a24e11f17a6188329e494610965cca594530628c4690d15f4ec698e131eab90e1414ec93))))))))))))))))
(br 145
(br 130
(br 111
(br 146
(k 7 18 0x1914e49130c2fc2c4c347430c590aaa9eb0830c8712e4dc2593d14e9d85fa8e0c32ccc70912dc5548e8510b61649c93b13e2145586f32c0ea32c4a8972c4a513915e4ec389021625d84ec9123a328584244c3957286ac8b316e25c5fb221f465840a9e684bc91223a58461)
(k 8 34 0x13f0cb18629e578ab1662dc5d95b27609d515610af19c27d2f27e9e87506d66c66c4113d0a10752554513d644ad9350af4ec53aaa1454f45105d92aa88aa90620428420c951968f8b0850827c9d8a91765299647c2ca7a56ca19a12a2a38284c319414727c63a7a38812f2953d06f2bc2a93b17aa29b1342614c89573562049693f2a29c83886398634830c71071254aa881564354584a1604354588a585592e2c4c094f15929e438bd96e1454f55b14555c2549f17730e9d98613d30c22d1f1322145b9761865e9222c228a13d145294cb5849495927e24ca88d50cb2c4488aaaf61965593917a54c8f89e9662dcaf2b618e9da6e04f8bb17a56438ac25444895e4491d))
(br 106
(k 8 31 0x12b2dc459554dcbd93b1375442dca88c54e49e8a78a1454548a293634c26e4ad452429789797629ea58979391769992d1554344bd2517f2aa2de4fc4ea9e8f95e04fcb76ac6acaf24a4a49b9433268f9552a24849c97b13725a5741fd3918d47c8a89f96e5f8a7b521374844dd396045249695152c56461cb718a5443d89b4cc4fc578b62ae12e1dc3da7e4582bcc983708616c5e89513654445a6e2a45547f26652d450c38c995e494999971362f43f88b2a29b8ce266454730bd91f25c9689b28622a9ba761430f626c2d8731fc9989729c27c1fcb70c263cbc8c52c25d9862722fc4ad2f28652c8fa8e13f2fce1)
(br 101
(k 8 25 0x52c45499a3a64cb787f0ce55c624998b3838a7a524ab858a9e0a1515614bc5155114f52c53d2d12d5d44bd25099a5e4b4b096a12d4bc9ea8e12b51427c628bb4bd392bc266a2ab2085069a5e99a3a16e9b89e95e1fc4dc8d1524d4284c5147272634ba9612ba5bd51097a3aa589b91d26a524a28a153c53d2d0af55c1429ba2a28e4547102851d4cc62899434c70b0a5e23a554b093912e64c3153328a5f4428954dca192d4844ac3a91d13d1a68a92d2b24942ae57a9e15e6397e28a14a10a3e89524aab92b23a6189e9332724553b08a850a3a494a395e1592a68a93d21a4ac4551d30c2bcbf09a95e638a197619926ac090223a3388e97525e4d4a18a915753c5a99d21a4952d05a857ad6434a4a66294475752865855104f8c715e2a44a9494ccc49352de292ab94324a5dcb09622ce454544c74ed1f)
(br 91
(br 107
(k 8 33 0x16cad9a667c5f9590ce2bc0d69f8ab2bebfa7a1cc34d4725a286a79850a72b65ac59aaa2c24486f29647c4183fa6e15eab8578d3264284bb16130c2ae50af21421769f94b23e1766193707f4f42852f09934c5789b8dea4834c6186f15ea48e21761cc9b8af2f2908a383591d1762944e46d06e55cac8430f262ca79150b69f8ab95e26e9788f8de628ae94f4342ee1a65ac948e20a591071474c085647d58434c4103fa7e604650af4dc1223294a2ee2c85790215e6292d055b22a78d193f2ed25)
(br 142
(k 8 31 0xb52664e44e4bd9791321fc5a95b13a50c31d5d18a4fca48af8bd18a5e4ad9552ba8aa6e2aab489c8c2942272ad9652d2664b391f2865e4aaa7a11f4fcaa8af2c431c8fa9e26ea2827e8a8ab3325e45799b1b69b91f2d25745392b2b62ec8695529eb888faea54447d4b1912665745a9512d25fca294326e29ca7a8e27e9089c9a61815a4c893f10d5c4a385da8a142448c50765442852b07d0454c9ae23e99915631c53d0d176998b8a8a28492a7a1329b817a3e8d35c429d3f28e9c88a92650c25662a425252f04349b4bc4549099d314428a10c75d42f4a710618a485370bb34ca491a12f4542ac358a131625c4387328e4bd392fc16a8f863a5e4e52d)
(k 7 20 0x2929c93f0a14ac4184eaae2925fc3593724a55431c830c51368f85552f16c5855928e14231d390d34ac6d8509765785c52f50c5f8ac8274db0c75ac9f97b25650d3721a14a9694b17625a4944b4a12ee4f4589431368f89bac22924b49f98714e56c9ba2a27226c5d94f25643496943514c30c515d30d21)))
(br 150
(k 1 0 0x0)
(br 161
(k 6 22 0x3141c51d05da7e2be51c4f85e9222942ec674973162ac508731a62a26551d11d5742564ead616251d3d2642653735c55cc3a8a22d3913d384ac86ba9e47c34d15)
(br 143
(k 5 19 0x2bc6052f26431d3b0c730ca488d0c34d5330af25c53d5717e35ca88c51425c470961)
(br 167
(k 6 22 0x18151c1551254753329655c9b94529251cb092b0d3484314d721a4c8e11929789097e5bc36d3f08eb0e26c97)
(k 8 29 0x5bc9fa3a5649a8c518607d302929371524d4a89852e6164b09550e25244fd3b2ce23a5083898a276ab84f93b09b29c599750712744eca526a2be588bb03887d2c45d87f47407f18e3ea4a4dcab8bb2922544485d9425544dd5126a31428e4fb0a27e4dc93031cb08ab4fc5fd471769288930a5544a9511429d93226eac9ae26ea286389293d34c4ad3b2aa21c9b86996630c5a95e9c86991d48418a4c9c20d71a62a49e98b0489ae674c588b0aa5545497a0929ae31cae94927ab098a2844f4953024845988713b1b622c5386951c1222c5252e62ec909672a256d1d12b11623aafa6e1424f54513b26e5a83e9c29c97e3563849f91d4540fe5a44f469a8a55c57d4916a224a58245454ac549350a75445157918a18a908698aba566b8629c21674744e95728e2d44482355111634c5d9351525246298e9988ea4a1223850d2652f)))))))))
(br 134
(br 111
(k 8 25 0x2fc2fc988989513542fd45244408988e225c4c4b31474942fc9513e06514754491152694219452d21323392d12a234509762fe354958951f46595509512217e5085fa621324e87d12e0e22848d048956498489271425b85e96627a51c2ad2f27c1c44a95932255551096a62284d51311e413e4f466c4f2ecd598b0f209c9f846a5622c5989717ea784c8d520411a508812b25d4549965785692d31c161254a909e9064c8bc85926a604d29272c22449d04e906988419276442dc6b09d1bc28a4fc1649d25a49c951aa0b45145510a45449c910651f49483e8951060542a99526a3553d042a7a988988bb1aa27c9695523e4fc4ab225084a97a097254254a913a1443886b16e12a59ab223e27c2ed270be0bc0ec6b17125c22cb327e4acab08328e17651c4092a92824d472ee574e393d2524b45b9510a91445445f36a64460525156156939312fc1522ac25d5f2b26043ba8a24435887262204a891f32cc3)
(br 138
(br 112
(k 1 0 0x0)
(br 107
(k 8 31 0x5d8644bb2ce24ca78b32ae4895f0fa07d244af0e61fc9a8c71a610634c2893527c4b853c9104cd2f29e5e42897a14e438770ba1acae86d2dc8d021c912dca90ab2b69e815a5392527e2a4369450a7234b73240a9585252ae12249c830a25749e8c91042dcbf05e9a66244b8b08bf2b49514511a2c2978a9314584810950f25d4b38692f647c3f93f18e12a578912ae2ae418c90bb0f24285310224cae82be4a9925393517e12d29255c8d16629c5f96e14e4b8c51272c2574928c517e1f44a9352b4c10b312f12a55c41848a4a5e826cbd34c4b85d46f2ac2dc6094e27c9a85c4a7324304816042ea0c12cc4990a514bd8c72ae24e578a711a5e8c915624a3d88126a3145f88915224461095095304c3)
(br 147
(k 8 23 0x1062ac5244c97f2dc428b327e4884894e20450875152624629612863542bc142468c52644b87b0c129c304910ea36c0ab2645f89151495091214244d50bd16e4d8254a717f515430a71b6255811710bd29d5918e5d8968c092215b53c9684894e36c9d8ce27e948a793555c35549096a9ecf85c52f0fa5840c94b25225e9f8c518e6e417697a5a3055d05d8d52525244a89715655c6d8ce30463a660991b6abb0a1820b75c52f176264358db0a121c5c58912f31c5c4830a725c9b1810db29c9f8c1132585432b40bd2866098915a36ca70b71366a84d92e095244bf17134c2b4c727e6485b8a19922ec308db1025a8a18bf0872dc338c710636cc3)
(k 8 28 0x13d1930cb17a2542dd4f4fc43865b0e5c46098627eb382645b87117e59cb8a3e5d860aae2f257d2f2f615b2fe57a6612f18659c9eac22b44ccc119650cab97b27e34861c9f0af2fc5b8ad26626c468bca5e59cd297b2ae4885d9a61864fc978cb1763246d98e12b2ae9a86598a5c4aa97b1a657c57d4f32e31c2bd490bf25c3d8850468bd2be2acc095516a578c110e5245f96e56c32c832d60c10e220c4b8d3585251921865c4910bf50c4d45b8c70e22ccb594319225c43936a285f89aa8a2b26189110e36cb38a28bd1b6ab8d316e538508bf8d547ca189b13d1866388face18e47d4f0c75ac2fd5706097e538bfa525c53b))))
(br 147
(br 151
(br 106
(k 6 12 0x2622bc2ac2548d2ec4cd4716612a648b51b60ab3242859b15e1f41e54726236c9b0790d636c990c914b2cc6d87d2fc27e2fcbb34a51ce1)
(br 91
(k 7 20 0x2662f2244999560d62ac8d14f68c3d89989926cad84e99251c0ee5e97f1922a4509b52b65d99105589927ea984893a6ec2355b2fe2662ed673462cc3058b0671765e8ad8e6538a78a1262568378c706f304508bf0fe0de5793f19262809e649360f25d8ab0d62fc1624d8be1365697f09b474b50b50be28a26856a3a0aa3893f27a3e8db)
(k 8 31 0x9a9760d65e86b8b085d92a53caf9570ee5c45987d1613842ecbd5141e45e8a16345245dafa1a32353115a13314e1e43489315a578b3a7e9a8bf9a30eeae87648d244284d8a3a4c8578bf3142ac3f85895a2443387d14e1c44d8950f62f49d09910e59c3b8b32b62f42ecc52142bca29b53465244e9910993143e89313518a2f44e97e6384894f4b4698234bf1421544d8ab17a29e9999115a574254a713a1a4292469354742fcc5062976254e11451f43844c89d0950c61e4c89362c48e85d8b313a52da525a1329a8bc92608aae89e94e314d70bd05fa922923787d12a4b42aca737214e8e8a151456922161694d89a12a66e49f99925a266e29ad2ba644be91d14252ca4a8e1c22ac498d32962346290a3223145f8a131c254b48a118a2c4c0853956ad98225a0fa14e578892b22ec428a14745696a26a26c11d3164d94e10e5595b1352e29e95d3043a94b14531c5f89118a648db)))
(br 161
(k 7 27 0x16e4fc5893b1c234d5d1f4a798528e2ac5d94902a4bb2b46988d1622cc565450ab1c22ed3f18e3266094e0c92622447f27e2c4a582b08231cbd1b627e4a8a28c205ba8a4683f9222cc5e8b128e27e568db12a4c81089527e2acc28bd30c25436c4aa9e2a83e8ea0c71923f93f3142fe9e99b2a251c3c8db35418252cbba8a5842a99112a2b4c98a90ea184324d51c225a6197e05f195524b711d304ad8951aa36cb5)
(br 171
(k 8 24 0xf2a5858976176538d31454b43e94707f1ec1f4af0bb4d40d71952d16226442835cae961122d29b91424b45847d0d756c2fd4719217e53a8a29e949353043043e85f30a54caf89912d4c45e55128e5243a8c52962bc4a95a28e252a795f26231ca88a733e5244a96f4cc2be9897915e3043e8b29852b49d9290b74b43a8956441c229cadb762542ed3312653ca382bd6713c3e85f99254c2fcb735429c608832d429cbc85718a14c308af10653ca586b9451f45a83e92aac8db)
(k 8 26 0x14f2bca595b14e0ad4f4a396e38428e38b2617e6486553d1830f61ae1ae9eb520a72f4b713f275451495f44f55d1956442dd5b1930852dc998d1a96574a493b2fa64470a8e16e1ae2998a2ca6e4ad0b4a8a4f4aeaa23262dc5093d2ba215290a119219c0f2a294e0d2c899734a2b45d95b3625f49495d5c435c655692ba214589832a2324a3b4e057a96a296a1a92b69e949354c109d95b15652d4516a30c6489714e17e3493f2ce6444cc186579332ba12a53982274514970671a421c8514513a6b899aca18235cc918a6e53d0d56042bc6086bb029484684d3024a4b38c51aa1865f8469626145a96e2963049d9491762c46b8a4b02568628d53857f1b613d2bc2bcca9652de5f4c0a7e27a30c5a9471c2c38d329eac829d6728a14960419d455fc9e8e11996a4ac8db4d451d31))))
(br 106
(k 6 22 0x29eb38bf1324ac5fd7716a52c928bcaae8f87d0674bcac9472bc1514b4a19472ee8f93b2c222c609810d636c3398627e3b8978c33223365fc9494727e32459a665b8608afa5e2a4a18db2a22dca713b2b270931)
(br 153
(br 109
(k 4 11 0x14f2bc4bcc7176254a88971924c46193b)
(br 151
(k 8 27 0x3046395f18a3325b86095a34a5e8d30ea1a648821c9f32c2444c8c11762b462ae2312a382c54515214b1763023093f3044fc510ea2ac296bf94f4942dca934c2c4469454d42a55f15b1363e85593e09d2dc538b30ea27c2a4bd2bc57c2a4b729e3980bd19c2891aa294f1026c46095f0712a457c910731f45989d2645c4304513142644d8c53022f49298e11a11a4887d3025681acb716226c4895b1560c2609926b81325d8c717134c34c631921a65e8ab2dc3a85ba4a0b89ae624d323e1cc458c498e2bcc105096e224b51962e2568b4892afe0faaa8ab16f56c5d465a7aaf8458af18e35e5098a2ea5a4d28b132e60492b6218e29c5fcd313257c6b9994d44d4a993d3326c4309972fe5a45987128a2ec17cb72e2574c49250bb0b32144587b29e2bc4d97134c40838856962648d899616e5a86998abca3a3360f29293d25a36e215450af62c56d4f0d72ac2ac8b0a29764c8a7a6a0de5982898a1ece1)
(k 8 35 0x3ba4a6ac2aa8e95329e6b4a88928fa5c51f064a4a2344948e95525a5c4a8a3e34d4b14f67c52c0b751cc72bc9f8c92fe56d5704a49b31c55d492b64c56705b88ea4a5844758b2ee55d1f5ac0cb2bc48862a3a8f85896e5144e8c326253c5ea7a29e122928a90ee32419ccb2541825882c48d32ca71c229618132651d750fa474af9450af18ea58c33041f45f0b721c53c4f1575ac2d6544ae9550fa4b4c147c3149f05e8ab96229c9f8c10975d4850ca56c2d8672f651c398bb10630c8f8af14b1bc21ca394f29630c19c9713e4d84e8b312e16c3986715e2ec5389112a5ec408f21312744a8c132e2bc3c9320d357c4d93f23e4b4578672f6558c0b1209f25447d694d452cc904a92e52c21d1d29e6042ec792625685789538414454857a625acc50558d30bd53c5997b52c5694727e314b749421c3e853cb755d671450fa5549d95f29626a5399b4f4d7)))
(k 8 36 0x29cbb17a28e6391f1222ae495790b72c4548a4af616ed8863a76644515712521452dd5911f5446995e1ecb584380a7a9654c9e9697049f96513d64cbd3166989faf629c4bcab97957c34db11b357455d893042c4ad04396eac8928ea2ac948565572bab8860a6a010e69a4a5744696727abc97116729c9a9829d8a909787d2dc24a9d9622a5910aca9ea89ae15625e25eaba8a574b389715a2ba638b72a25ac8f99611616e928c127653ca89861824ed4306093b2a2525570bf5144ed2528630ce10b70cb8ad4944b8c72a24f4b39ae1f4b788d1962d531))))))
(br 90
(k 8 27 0x475431aa4bc6d94b2ae4e4aa89914a32c6192518a2f252c929bb06b12f26c618508f218ad292d11f09e56861a4a5d8a099216149d2107f1926080e6aca3e48493a662924b8264c323a1214743498a23ad38ab2be15ac18bd29249452a6e36cb713712e2953b02563e8bd23a61a7e304399271765f8196284bf152618d518236c978a717626c5291608ea5e5b9610a5494b38c50a149c4a9a61964d4568a2a4a52caf86289ca3a4946593529e4cc4745b9a617a4749f8c119c4dd6709a9825385b8a72b43149586291a4d4968ad55d2f11d29e2cc5095d25a2b45e8a2a4a25d59030a4a25e4ad4f34a59c3692d11a2b4d511d2722b44bc9f30a2fc6d8a51324946ab1228a4946d94b2b23544dd4f5242645b8d530c34c9c8cb4ec5c42646a92f57c4dd3b1494d4a0961157266a793f47c2b46da4e57a2a51c70931)
(br 74
(br 112
(k 1 0 0x0)
(br 78
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 138
(br 111
(k 7 21 0x599791451325f877272504c38aa9452c21322ed5f15669c284bf0f22cd3d11f0cb61c9fa7627a9285f98719c4ec468772f41755545ea9e4fcdd9ad32219c3b987306cb89e8579765385093d1224944f9911024ed370a297e4952f0a28c2a4a488411021c55913b2c2568568bd0bb28527)
(br 107
(br 96
(k 8 31 0x2be27a1849b91f2961f44b43d98621c971fc9985d89f98610e9693627a57c4d9492664ad4f0aa1c427a5f49727e5853501f86325c258750aa15c389331e41fcbd064a7a93813626e4f53f0aa528971021ec9088730c3986720c12e49c7d0c215c5d98a0afa3e53c4087510e1ac958710c649c3d92e1cc338bd1bc1f43392d24a314259a714e2041bc5ead655c2b95e10e18c3d83786324e3f8bd1762bcb30a74bc1c425e1fca70de9e8b30fa30ca113f24e52c3994f30626c4f47b13d4ec9b8672861d49489d94b2f619c8713d0f65d83d863256494bd0ee10e32430e928de18c2f52714e204b303f94a1f4a134c5f8438bd0630830fc3b8618ae0f4ab8c914e21c4bc6f294598af17e4980fe2c2a795726647c4cd5f2564b497106528529261cc3385e9332bc2952f17e2ec6491a07f12e2441bd2729c928b31762bc3a85710e24c2a83c91a2fcad)
(k 6 24 0x4d4b097129c2ae64a822342ec9ea5e52c4dd3307149429c912b41b86488a34c3087d0c914f25e47c5387b2ae50c5d97a5049092725a598af1272fc1e4c50c930c408a1))
(k 8 33 0x25e25c4ac3042a49a8599a6a28508c51f46d9251560c54f45095923e29e9a89132c4f46d4bc4f4c3092a7a9d8a08c114e3149297a1352bea7a5a5782aa284378792ee19cc099f156244cb18220c32cd313d4e44bd930c104f9392ae979a532c3a929106244c094961c1f5250d31825e8db1865797b27e4cc4b93b4dc50c50c35a5e24c5592d12e164308530de30c4bcc90ea4dc3e8830a724462a4e0398790932943f86490e244578db29c3786b49c5991f13e4e427a5249b9214d4a199649425c8b2b425e53c4092d2964eca09591a62f4938831b60a1264cb2bc4f53918a50c32c9c93b2f655c4b86f26a52cac92d0b21b46298613518665a3e1a612c938cb1f42bc7309395a488578db27a1f4c12fc17a4ec909a30d64cca78910fa28462a4e06094a276a1893a825386f0a753c305330fa244ba88b2d69e8c32724946591f13e34c7b0c3055a7a938ad1922f485)))
(k 1 0 0x0)))))
(br 106
(br 112
(k 1 0 0x0)
(br 163
(k 1 1 0xb7)
(br 111
(k 3 7 0x13e4a4a12762ecac927)
(br 147
(k 7 23 0xc924450c2fcc352436ca50de2863986d936192cc85d8c966c6285bb0a19c69a2a4d45798d02bcbb0ad2dccc85697a4fc608d31569e94f1b622a6185743e95e5f87528a50c64ac227a96850c2829e97a5695125a274598c114a34c509450db3242fcc505395b3062f4be93517e274ad2a24b4a28c51925b9494bc98939)
(k 8 27 0x1326542ee6187b0c326aab817e6286195eac830d594ec29e618fa12e54a3e1a40c325c27d4347cbd92212e1bc3e83b9865ec469431ac47c9d9811a61f4488ce13e15e5d8c926c14f27a2b49a9773025ecb7a3e50c92933272af8632525b8578c95144d4618245891a64d4bda7a47cab8aba7629ec08a2a6659d370c336c16e619410bf53cae8ad1394eca185793656439a428a85586193516e2ccb39591b68a8b3a5a16c458731764cca71394c427a57c15f27cd2a8ab095714f27e5bcba877182204459672ae958af9a5145494c50c527a9a9814544e89115f2b44d52d272524a89551794c455d1f4bc2ae514aa9251a609aa2a9799659c538832bc9c89718628a28a4e469a6e1b49588d2b225e488bb23e5b8ad06293e4dc60a7605695e9793b1a625c419322742ad2d2524c4a5)))))
(br 78
(k 7 41 0xbf56438a4a5fc5892b26e29cb89be5a45694327e2344c5352a22625289b1823246b83295131c37c52a5a574594b4a7216e9084c4df1065e44c8852e2544ae97d2424b46489294a3e8ba94211a2fc589651254fcae9510fe2dc9a89925a484a589b1ae31c508ad2bc4cc4b88f98e29ca38bf2ce56c9593b32a5fca189b0df4d49b830d254e45656511a1beb495d25a3246b8a1242c282cd2f4f51d181514939491a655cb08c5)
(br 111
(br 147
(k 5 13 0xbb0bf2b4ac89ea7e27aa78c717a2c4a592d1124c445537)
(br 142
(k 8 29 0xc38f24b49c906c29950ea3225d8c318e2ccb79352ee286538569960f23e85d8ba51c358b7a6e14a196a592e15f26e559392a26d41a8a526a5885da5e26a5f85f89b94720c2c4a709109129c589470a716e20d7f0af25c21db50c097e455370289064dc5898e568ce97113e4c45587713f29c3288312e2bccb186185550ab05593754c2f4bf5742625faea0f2eb94727660c2aca994752c17a5fb0217e156a987d18e97852cacb56624bc9810ea1f44f8a570452d950ae94b0ca5e86a23e2fc7715d5fc19417a5f8a29c8244a525c4e43c8c215ea282440aaba95661c54c970e64ccad0b230c52c7d28a294b10cb0772fa5893b0c217e3894b4fc14b2ac4996f2a64ac9b94f27e1cc4b95a1f5694942c481)
(k 7 17 0x28a4c97eaa8c327604e4c320c2ed5b2845693b14e0a509f14a20c5f9550a257a9e1dccb13b4dc1743893b10e63a7a28a2fc9da4a0af2b4bd05e92231c208c325e2fca19452c218440ab21452bcac93b1451024ec4b8bf49489)))
(br 152
(k 2 2 0x99921)
(br 147
(br 156
(k 1 0 0x0)
(br 138
(br 151
(k 7 21 0x15b23a53c538c925a0bb2ac578608a704db0e5d94a1422b62bca51661acb705bab631c4d9a616e5f815a59ab6694bc9ae1360e2608bf1222ec428613241225f8be0a14cc5d8a50bf264c505398b142644ad0ad2ac264c550405129c2ac46936568bb03a1acd18d30a72149f83708a1841765695b264bd0a50bd085182528671221ae314b38c12b55b27e1ac5f8fa9e8a2a962c2448db)
(k 8 23 0x5b84d4f4565492ae5bc3385597a0f62b43a86b1f45fc8702b49b4f4908ab0ad1ad370408faa594f5842b4bf1924b44899b23a6082449094e29e07f29c1fca14fc52c7d0909764b8b098629ea089f9222feb796e12e2dc438c30f6332b097e14e2fc730ad27a638a783c93d1425f48ea7e1ae5054933230c6709e95a2fccc88518a30cc90a70c92945e94923a30cd08e118e96853ca534c4f45684d29656c4c89e8fa2345b8b326e1ac9087117e1ae2dc5d91d3142b4bd03c8fe5bc9f94f17a204489212961d44288d18664982a18db))
(k 1 0 0x0)))
(br 163
(k 2 2 0x52925)
(br 156
(br 112
(k 1 0 0x0)
(br 138
(br 98
(k 7 21 0x25e2e2182978af96b284aa9612f69e94925650ca584f48b1828f95711f4fc27a99a4209947cba98623e9d83586395921c9095725e3246993f35c0d69e95910e47c9da4a13f4745492f18e2ec698af15a4ecbf0d715a674a28990b70d7224c885915250c618ad2f421caba761b541)
(k 8 29 0x4f426e56d772fa998bb98e266c596f0c10c75c5452822762bc8faae60426615ab093547ca1824c558970c1294d713e2bc959531a69295b19622c5396f564524af843a76b3815f174ac8a12c25f4aaaee0c116e35a966b9811162653f11f057a6e2f4638ab2864fc2dc509ae9e9572761ae4488730c2e29994b27e6049b80a12ddab18e55cce9810be2a46494a1c54511627a658959321a6a093523e978b09332825f46588b1325acca9451869081562665b8bd192694ad31232c2b49910217a324c105d50c618d307b16f4dc599430ad22c2dcc30b89424c8539021a61422ccb58608c6204e09870f62b445abe60cc48cb12e2647d34a2f4284c92953d0b71ae1021a65ec8f8cb29654ca10e2322e1a662f44ccbb08f95aca9491864d4a190e29644832256a7ac29214746d89f94114209113e928811122845d8af26a34c5586996e6b92f07f30cbf))
(k 1 0 0x0)))
(br 146
(br 88
(k 1 0 0x0)
(br 150
(k 7 24 0x11f2dcd711f4cc538c727a4bd590b734ca186dca58a725e22541106524ac9330c134d4f10236d1506091f1528a98623e5788fade06b88319230c558a71b68a92f12f2bcb298215aa48891025a45498957c2f22dcd72924f53f0bd1522dc408891a630cbf11f32c70945)
(br 167
(k 7 28 0xc103e98e4ac5d86f16624c5492e22c25c791962644f825cd72ac21ca715e1ae5b85b90616165d3f26e1ae296578c74bc0bd28a5749b93f5842893d28219c9d8af196264294752563e8bb19219417aa09126985693f1965bca28d30fa2dcbf0bd0ca1964894116e6186b835d7d11654c9f8bf2fe2644fcc31f45584297a27a9d8b315f2bc30494959574304bb25632431c9f88b15e54cad0c10931e4711610c135ccb92b1924098a8a91d)
(k 8 32 0x2dca28554af4bc3a84bc1a65b95ea28bd95f2869f8c92f423e6190a1a625c649912ea36ca715925e638ac97e1b45682bc2969e92e12e638609924dd1f1b615e5f85ea7e0ad2fd570bf29c69a761360aa8790ee608532861ec1c8fa134578b307d10626cb703041d1f5410d30830971e4698fa282268ab8f64bcc50b71744bc8115906b304912941a63e93e10a5481e9560ca648428da0795844384d0b25d4a599125e13f20cc107a182288608de27ea087b156324bd04392f0831e4514609a629c214ab2f44b86d0f62c25488133a6342e8e216e5f85fd592764dc4cd3d17e12c9784d8c931c23e559572ec504af04f9415dc2589b17a2ac6480f94e9f95a6ba2a1568e8e1))))
(br 176
(k 8 28 0x2ba4f4b70ce22c47cc11561372565284bca52429f94911226c469410e219d4509f27e30c46862a9e1d4be8671a62f44191f182638314ad883292468a094f046a8a609671b69b97d09934c27a698a91563040ba484c192b4dc5b94b2924cca798a5f49485d9321d4369962fa9a83053717a6189a8629968f95e09f314bf0ab8bf2965052f24256831c538ad304378a0a962bc418ae9a6182ab8568d60de4992117e15a3152f0ab9824dd330da18213d34c5688d29c5484192f3148f8b3831ad66049595729e4bd371662fc2f8fa142448ac8791c415e21c4dca532e50cc124222452cbf1065e8a195623e26c5054b1764bcc0859a9e514ad83144d9822ac97a6e27a5385592f4ac2ec1fca10c2a1829c4bc8713e4cca494a24c4692117e1dc1a89ea821bc4487134cb7017a31c9a8bb29650c43982afa7a2a44f4c530cd74547093b)
(br 138
(br 151
(br 107
(k 6 18 0x1826298927e31c5489104389b34cab84995e2aca51120b652cad0ad2b63387b05e9a652c6293f0be4289f976256378a78e214209117a2dcd2a7a504ad24265c9a85e982182628c916713e6994b1121c533)
(k 8 23 0x539332825b85f4a795f266628d314214f304a08a09a65bc9f8a7ae26941c5892569e98114f11a3144f8670424b45683555416e629811825e95e26613d1662a44c94aa28cb34a624911922be26e29d4529634cc093615d605430ad2fc32d1f05b85795d3049f84294e26499989092aa833aaf983284b488d1961825783eb122640faaf85b8a729e63c2c982265714f421cc90b714e2ccae8c917622c4d85926e47cab0c12f434c710cb132448b782bc9f9933122ec65aaabc96b32a5a4c393329e2de5c418e61d7127e1426497507d5a55f4f44cc8f95623e27e5ba962964fd972b42b4ae95b2ce31cca9690e6196a794515e4f49b82f2af95a4f4a294b5bc6997e23e2b5350438c11926587d132142b89210a12dc40816e998cb4f49f8d3296574908e20e25f82ce31d711829eab616e9584c8ad1825a48f8c91561e45f8ae945179484b48b72bd373151d))
(br 94
(k 7 25 0x2bc9596e59ca795b2f62ec4592114e26421d3718e2a45f8c327627a1ac4883f97e21c3c94b2b618eab8711415244fcc51561ae5d8850bf0f24c89ba3e51431c2fd3714e1325d96e18e5289b8468bf31cab94122c2dcd3186a18e1)
(br 161
(k 8 26 0x27e13e0b75e49911613217527a5096f1564b43890e1e44dcc5060d3f31d2112230452c9f8458fa304ad97e2425d95a1914f4a58604608b747c9ba921e4a78db2951d28205d10e2fcc70f257cb792d4ec0ab5e44c9670f22949d87313f484a095a26c509591b65144394e296ab85296729e02ed5f4f53f26e55c4fd492425385ba962b66289597e27e14e638a91662fc304c92966844f891155604a786710a2ac38921112309ae0992dc4f4d718e36c439211564dc5f9860a70a72dcd72422244c9492b62fc658aea6e698e1)
(k 7 23 0x9a996484608690e629c3e83c936554cbad65ecaf8870ad0fa4ec5f44f46093529e284a08c332e55c4d8474c74842bc7932d6b3142ae555212924ac649335147082988f897276628908ab4dcd70508598f28f8a73025149d89910e4dc63855c5094147c4384393753ca2996384a5060921142504a793532cba93b1c214231255cc5112384a51ae0c4a7a504488a913d53d6b1491e4bd8d72be569554fc6d8578e116e2a46585693230cbf))))
(k 5 20 0x9b82dc1361fcb7116558c94743aa5e574c18872be2fca08e113230c9d957)))))))))))))))
(br 138
(br 162
(k 1 0 0x0)
(br 73
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 143
(br 112
(k 1 0 0x0)
(br 97
(br 80
(br 101
(k 8 30 0x2c63686f2bc488850ea13c2187915929a54c628190c54745a8528b21d4428910972a5710b8ada474278591323587b06f12245882822c6f27c328910fa1d44287b132c382bc9f4d42a44f92a14a5585791e16e4384dc5b8912721f44c8751562a43588710516e9a92d2bc22c8f27e2a85649694132e61d4b10e2acbb8958ae14b2dc27aa626e9d84595231830652cb723a4d48692d4ac2793710e3984593613ea18c109b8aa25c4391d16a2dc9d97e105554df)
(br 111
(k 5 15 0x4aae2072aa86049514a6446a865342a4841ac22aa3a8b19772765da0a4e493969)
(br 74
(k 4 14 0x58d3918a2ec9d87d24e5644887b10e25c548d7)
(k 8 24 0x5d9320c65a87913635c4887b1521ae2ac3aa4e1f42649e90617e4788510e4142565780c65790617e62ae223a5d89ba7a244204551711e44dd4307935c20d751714b42fc3e93711d5c49e9750aa0f42ecd71322446d09cae28688289695523a26e9eae226ea184d9ae5289b8d721a5d48290a0af2945d89729a43443921304b70a08b6ae28293d15f28618c2d8af294608ab96b1ae30455a6e13c868790631ae5c442881314439210c52fc4d15310d0fa13462ae250443814caf0ee50c9a8d609a93895b0e1714acbf0af25a1e8a5a6e2662a43b8870b61d47b18718a12293a761272dc9b8413244d84790d2ac2bc2ee52cb714c4795704e25a1e84ba8612e1221f4a093b5c44c8c514b4856b13b4dc9a84c95626c9f0b71061064389a8b243490943136609aa09f264b89051564344d8a909a21c3e87b10a35c8b0af8ab8d65b89920a4ec4f5430ea53443921106434c7))))
(br 134
(k 6 31 0x408c88952da5246588b13e35c448c51322a4bf12e6840a8290ca2b2205690bf54c5b96b16a09752c52c810af49c5655f0af2dc2fcd7584244aaa7612a609350939224d52d0b897ec08c709c963244658c11ae31cc9)
(br 98
(k 8 30 0x15e1124b8289630319064dc29a5f4a08d506a4ed0507a4d49f0a516426e4b88228220c512bc4dc7904ba0a1944a952658a09760cb484c91251964782d64d4829591bc2e95e5a89b8b51924283249f1aa4dc811371069381924a91e27c5497e11e3d82425a89d97e2ac8293e2ec529272645041124b8b52862649f96b2662ed0526e21c18c438790632644489b14a418ae82247f2ba26d3f10a5249e99219227cbf0d20659214144d93e05d1f45f9062144383e8f24dc505270834e45d8a99921a57109915e0ba4f87d27a4dc5f9025b8504a510e4cc9d8bd1162544b8a91372ac3d8bf35c2dd1d)
(br 146
(k 8 22 0x12a0fe5f92217e12ea5a421529684a8a92bc4853709b95212aafa7613e12d3545284a95e3f8a90f64dc9f8cb5041aa5fa4e15e254529271642ec9b1be31c0d55654116d484428a52dc5542545aa962a62fc3a8994842bc45902296438c70cb4dc4845fa763229686f8b549c7d09d97e17e49cac95f2d4528910995d5810af12a37c638bb156324c113705b4b30ea6493b26e18c558bd0e62fc6f92a1365d89f1522dcd706498e2dc4a8cb13214a9d8df0a214a37c4c8c71122a4810951d4438bf1411f42fc6093f0ea4ec4c8ab3544dc85060a5a5a85f89560465)
(k 8 24 0x35ca68df13e4b899031ca192e528df0c12dc2948513e0fa4c8659529e8510c1354354bf0df0992fcbd09114a55860b0217a448272528b30f649c5488f254244bf17631c828b71aa648b50cb10516e20c2c87b17e37c4f4990ea2aa5e8c2095414851aa2822dcc10cb2244f46f8bb0fe49c9a8312ac5aac219237c5b8d525a2fc2fc7d1522d48113f14f52cd699f3222da9d93926a534aa85f8b52aa1aac08d7104505592ea122565050ea2da584a506a9224280ea12e5988b0e60acaa8791062ecd710e23c2a9820da4c8bf13b3225a44087937c9505296e214558c127a37c254bf16a3286f8649822fc254b5352654328d5164122448829be304bd09147549065a866249d95926a49c428b516e35521)))))
(br 157
(br 111
(k 5 15 0x5d9421c44b9370112f46a844ab21f4638ad24a4e4b892f)
(br 90
(k 5 20 0x3984854d0fa57c8e90d1421745689909f354314599822de5e89ba6a5794312512e5284d97649c1ecbf)
(br 79
(k 7 23 0x1371460208ad26ea092b14662892ada1424c892abe2049a95e0a32bcbd0ab18a8e84b92f0ab28c3d8792866b85596615e5d825cd70a528ca79210a55049b8379431e41bcbb08147421c670bb26cc90628a51421543c89b32c5993331e2049f9592722f4a18fa055504504af2b24fc9a8a324a324c70c90c21425285343e92f312659a12bc408a30d524428c6aa4215e4c850a6a35c50543414494308cb1aa2ec9a8992b21cc4fc7d11d1e4bf)
(br 85
(k 8 21 0x14d04d25c12a5790e294b68a0a4a2d63690d0a095e58c8d0c50ce26c4687f1662f46492b176478b19711929b9352860af12292857a1a5c44d8304c95349a92b12e29499a4e2b449d1d0af28212ea588d2be4d4bd8555054cca1a9e059d394cc5ad1d2c64acaf24a12e5d899b121524897b0af4d4a182bd2549c2bd3714c58c998a306f5d45ad4f25624a2b53f0ad0dea08868f217658d4312b4bc294af35c1bc938a521a0af49c8112226c568c118a2cc99)
(k 8 24 0x15a528d712525e14b3044c94a1422045d95e15e4a84b90614a2bc8d0495372964bcc10c62a4998b31766b8578c71ae1c4909752926250521c2953911d0dea68ae90525e58d590938af21c4bca52f4534a1a6a2b258ca19392e24dc548a50bf26a504bd8912845193320a26cc79aa1052bc6588f2ceb5835c48451a66504266379353041b8928c253c28d2f0568ce319432a659c0ed2708d31c1849991e24a6a8cb176438453249f85f9271420d730431c6086118a1823786b95a9289290e23a35c531211824289291e32cc90a0a4e2847d0ad3544bc474bf2647b)))))
(br 107
(br 151
(k 8 24 0x22c3883c85d95715e5bd6d0772dc599561163d87d10a1565e85085096ebf941038956204548610fa2840c25598a2cc9501c43d87d28256a5a2f4c70528870e22f52d1666084a8142a5a9e6049087b28228c9a8af17618c5b95a3045e97e14b142ae9411661ecab88517a2ec52d4f18e8282f55537c2e26284597a484c786318e21c4f45584f98f18e18ca68bd2ae628b5982ae837c9b2dc2ac9a97e505370aca9615a296b587b0ce558810c528c28ca51414b45b85595e26c2fcdf09f31c29ea5a663052504d9252b421ca911215286867060a4a388928de2c63d8ab26a2dc52cab90d266494c51590e220450826c8b30422c910a3604304c086721c4f92a046ad65348e9466dc4d99b29e1253049c88921a414a695712a0a52d645a5a58c434ab52ccf86f15d5bc5acc516319c5bada6482bccf90513e1ec2ad5753c2fc7d14617cb785199237d2b)
(br 91
(k 8 28 0x46a823049c91d25a272648410c61b452c5d1491c43254d14d4343248515a0c22b46b1410d63243c8de31e438a0a422ee1828e9414dc4dc52b0615a14b504a52c66046092149408d1e471079504bb88708217449cc923a3049097a0399423c8870d6484bb8ac946434629251f424e182a7abe296419370a34942d8671565f85ad4115d2ee5ec9687b0a350ca08fa29ea4862a562ed050534559392aa5b56b0d221d6317e1e4309711222243290d24a2b45e91d2b24acdf)
(k 8 26 0x14626e1c42895a45858cad1ac2b49b0ad5d42b45f8f62bc23424aac87b2565b4b188d26a5348e95a968a487102e5ac3c8258fa5085f8c90c2244b097a0a08a1324ad18a2fc6f14b414292568314a30f215a11a439421421885122c928b88a111414664922272284a50a32c29a8518952040872ecad1361169a85196b31493a820ad3245254124e3d822c9b92d23a18ab89465046113d23a2343c8712bc116569662be4944892715e184bd0b595a2ec4ac7b1bc22d0514d04b122234548bd29a3255923a2bc9386488a4d44092b29e1bcbf2ac19c5e93737c908c1)))
(br 142
(br 151
(k 8 28 0x15506595ea584585098a264649352869b88117a14b4dc4c93530453d670bd19c2b57902d69bada5794316a5186296d5dc18a1325a95e3b8c396726a4aca99432d65e45a9762a64784fa6626618a1169b95e2ec284c94f427ab892d286624ac8670be204428650e22f4c09391920cb2d49e855932628b8865aaa9985b4a15e4063284cb2b42649984d96a5d96e2be13727227d63056a964dcc7b0eb6843a7a5dc2b5790af5bc0c521c8b3245c4bd1372d45b97e0c552c0aeab25ac5b853c5b8a3166264a11223e95a5f440969322342564c552ca6ada5bc9a97927a15926eae96f50c5e89ea0a25a998c931c554df)
(k 8 23 0x13e09f604ad0c50ab2b43e8649422fc5aa72146d085685095e5ec4d93514a2d44b93930450d5301b5055ac458b50fa244cb15337c2865698e18a3243e89c9822445090218a2d4ba94b0e214aa786490528632a9f93713217758d7914d52cbf87925a2aaba9422be4cc9c9812aa2965097518e324968bd26e6085e8bab02a985090517e52ccb09b97e56821ca5a864cda10cf993534b79270f258cba97b25a57cca8a794924e6249b9852aa32cc7a96b8857d432925dcb8aba0b52ec554a7a0a31c648bd0b52642649998a29ac0826ca128c1ac968fa14220a4c94b0e253cd084ca861f4810da88d2844287d1925d4388b317a6081f4a124415e509630fa624aa8414af32c4cc8293f2aa2beb1b2250cba8509822f464a7a01326594219d711563242098117a358912b40fa5a8f2b582f48937cb7))
(br 82
(k 8 29 0x569612924fc9e9393563149a8831871bc958a5a4e01749a95721ccb182264a492753c56b3625ebb95e2d46482ed275044d85589f17a1566092514620c2ac6f2aa132828c916a26d5f0ab18eb59370c524e4b86328637c3d815e55cb79832f6a092d2ea2aeb185ecae96d52c6096349421d3957c4b53728628215a244c987d2ba5b44d8bb3124fc968b529e2b252d6113725a1745e54115a929430a7ada95a4e10eba896a7aa98a0aaa27a27aa5ad61254b45694116a9789f0892924b443891156504aa899414b7)
(br 77
(k 8 24 0x13e0aaada27caf95e3784b10250cab1634bc2bd3512524e25c518c117a5c52d0ee4dc648630f621c2a6a0852d631221762f4c10b52be56828cc113d484c18270c6146228908f22423099214b4dcc894f27a504b19692b2624bf95f5c5272ea2429c8a694b4142dab18cb2ce62c5d8bd2a631c92a5e25e0ad324524b5494ba93920a9689f96115330496a8606d0a12b4792e25d4b0856a4215a3595507920c8292f2725589089715659c8294d27e58c9aad65b8df)
(br 91
(br 57
(k 7 26 0x2d61715ac3890524a5354b12e16cc787716618c5f891016aa49610e25b52724a28c5f9631834f4b58aca7216a97a9613e8295557c0c64e4aaabe62ca496b4cc2457b1275dc58c7b05b2ce658969552724f49794b1461272bd5f1774cc5f8df4aca1937)
(k 8 27 0x8712f4ac5ad4d27e31c4b45e854956a983c88750428255cb55dc5245752d25e4944b56314954c5c4c729aaf86086116f505351630b598a5852b2aa0cb52d2f26616c17a959560ab4ac9a96d35660caf93d2d6bb9410a12450502b44b491504bc98118a5b4b0892a6ea985e4bba8264cc4854a9e282b097f06f5c57b0a9a4a4c85f04b54154c4c94f21a34823d4b2c63e93d04487d504644a9922604b88a12da434628de9590c1244869714f458d370a0a7a4c96157c264969414d45352b1be12532418a64b225fcb39812425849a862a82156568a6a5614120c5692b296a48b18be1229b8a08fa998b1818a6e18217692a8210e9685f0fa4ac6712521a37d3f16a2420acaa65095a19c5189112d58c53c5c54126e4849e8a32ac59c318a918ec8896a1a10618cb506a9792d4c893329e958485412b258d772bd270a9ad20872ec9b97f5045a87d2964ad43))
(k 8 36 0x2f465883176504414659251822649692715220a9a89a862aa65dc519392d699849d5929a32c97a9612724a3549c92f52d5f0a9a9ea0840893ab2489560a78c51963396b59c2ac9714613e64c4197f19657c51855ad66a85197a24a3b8de14b2b4c704589f58c205552821dc63959166056456ada4952f10225e6293d28249d4f2cea597712e26653c53d41106284658ad20a29e9a87d1162655321caf0834dc6489589a86f24a2b2c1892946938cb01050671bd6d4bcc399724ea79252bc568bd19256449d5f12b28c9f93731e25d6319b08102394637a4e324c7a960fe1bc2386725620896a861aa15949d8d19219b57cbd92224eb885da864e4aa8cb50418e4d495a5e54c4b91612b2ac4793f12e55c5708713f2822bcb899b256938cb12e22c2b9435dc21c458fa066398b513e5f82d4d518c49cdf1251be25637cc89732d25049e943312214911324cc5a85f0d225c7b)))))))))
(k 1 0 0x0)))))
(br 147
(br 144
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 155
(k 2 2 0x638bd)
(br 134
(br 99
(k 6 27 0x47cac8c911f27628c51cc92861329c84951f614be96911a11f182a38a3266628df21c508649860c152cb70494c132254450a3e654c197125237c4693b4b45395b10a594a286f2ee34c4992f)
(br 143
(br 150
(k 7 25 0x14716e5c45a89598626c17e304489490fe929932a22ac4aa9663c2c424460a925cc3e89b14930c2ed3f14768c51d5d25659c5b44a98d2ba59d4b0b153c509852e2159494c595d2e664cc492b2ce2849f94f354a8aa60b11472fd2516a0ae2fcc3296a1855856ab2544b898512551cd714728657cb398f14f54ca5a5228e12b2da9c96757ca99794d454c0bda12e24943e95930a4d4df)
(br 165
(k 8 36 0x1aa37c186354b8953534ac8929be3249493d34e0df11ea68b60ec4a847a56182ab9492c227ea197e06b2fd3b1360569a52fa5a4b887f152544b08b11925f83b0ee59c6190e2f44694f26637c4b8630a65fca198f1422d4bb1460e625cbf9ae2b211e27e304bf112264588971366045da4a2b4eb8a497a4a4b0864ae217a4189289912e584c513314f3548d0d529e1346187930a20ca11a35440dc5087f182144165432c255cb5051a9a5782bcc117623c5498f1420fe5fcb898f0e22849e943252664c330615e5e88d13621c6a8ad1ae3596e16e0d72740de4895a2f443a4a2beab8489820cd96e9293b26c4ecaf06497e4a851ab227a3244acb7252564d516153c2bc4798650c2a6929be15e25c5689516250c9d96a5583029296e564a79431862664f4df1aa52453d290d729260c619434744acb5059a4a9d9470831f485)
(k 7 26 0x16e244304871864f42ac4d49c8115ab30d2b2fe64cab97324aaf8afb0e2d2be95d0c3182a1830d2b28635d4715f0bf2aca30bdaa6358a78e60af8c327edd99b3261cc4b97e24a5198f2ee5cca184ca8eb18ab88f28e5786442fc9510a2b45e8c54e4bc828cc08b113a39e478af6445ea4a17e9e97f4ec28c4f467122254928c34cc6f81392fcb1986af95726650cbe8ab2f65a86097615f18a5b92527a16a2b4c38ab2c44a9472c64ec9b)))
(br 107
(k 7 19 0x618644c7a9a31e9286525a9d97d04ed4d24d83057cc315653cb9b1e5fc4b092926ab8428c5564234928c5204a28acb422be2fa328be98a9a8a6a5209292a6086095a2566289297a24a5d95751c3149a95b26668cc789a94618a2b87314e18a274538de1022789f8c634c5741ed8f304564479332b65e8d1a8e52d2f)
(br 95
(k 8 22 0x2541aa57cc392d28a9584d5592c292a76524276635592445fcc11592c2d082b5255f415aa68d55c45644997129224a568ea24a12249aee102565430af21c2b4a49a50c64fcd98c524a4d52f02548f0d51cc4949695a29c55d6312550c8709e4ec1ccc106092e544930931dc1bc5694614695852c932f66cc3a86d0ee5cc3c8a91626ec259630c60ea4ba7ea38a28b310e28ec38ab2ca2ca929350d55f44945787518a4d40d87f11a5697628e29c284911564b4588a917a2bcc3)
(k 8 26 0x60851cc10ee18cb3aae2c43f8499452d2a6824c5ea7658ca68d549451d4310218256d7d060a8e634b18810ea654b287f4a44b4b49252fa5dd5929e182af812cc12ae2cc3388f27a564be89310650c7b26a182628b894728a122ac9350ea2cc6287b4bc1bc1984b02595a539830f618c3f8ab21c0d51bca2a5e614b284cca706a1d4ad97d2ca684bd06aa5e928c51065d8498539761ecb19a610e0ce1e92d34e14c4ac7b0a219423c33a860e6509861261824949129623424cad0f64d4ac8bb0d61e4518871a631497)))))
(k 4 12 0x911621f4bc98118e2fd532ee51c9a8c3))))))
(br 99
(br 162
(k 1 0 0x0)
(br 73
(k 1 0 0x0)
(br 98
(k 7 36 0x928692ba6745e97521a4f49a92129299899a8213e3f97107d16b2655130654c26cb79510ce4743e84fada4dd2f12f22ca38712c28285094753ca195717e099484a39ae3851f14f276304a99432661f4aa8d32422045e8a526e2dca0a72026632c8d27c4588f0b61e4928831c28284fb065aca98828c64dca38c115a35c5451d47c5f9391a657830e9d88d27a564568bf1c28f92918232cc19391a64dca99432ee57c9791d4fc37931)
(br 143
(br 152
(k 3 5 0xa526e2dc978bd)
(br 112
(k 1 0 0x0)
(br 86
(k 6 23 0x11d17a1d450943434ba860a4a1250c61ecd71f44e53f11d4ec37c968d70aa5ac3888327e27caf93b2c44349a93211d57c9d943152544508cb1329992112d24427caf0b154c4b4b710a5049b8a5)
(br 82
(k 6 23 0x52c5d9865b84f99626c0b127e52c64987494619532e29986111a2843fa3a0a932c4bd2526a9d864aa235cb0855ca5a9225c3187b25e1d45b9590be2049291d2a24dcdf4149c889)
(br 68
(k 4 10 0x2bc9689919224a4e881242214a0937)
(k 8 30 0x132508b137c99858c7d10a5b8428df56425a5b92213b2848d08d1ae5549a9411763244f891292b68b6a42152658aa8a092127c4ed3d11e244a383ea5a4fc518d71865784c8a68a125e9e9750fe5b46f949474474bd0bd16e266618d705b9062bc4f94717635c9aa421ae2dc8109b121152618af2be2dca385f8b712e488e20d71f54109f1912451d05e9365ec5496d25a35c8e99206f8fa8e8c31471c49d8d72c412223a5b89f274a08c925a484594950527208317930292abe55cb18605252ba194ab94f5ac53571133584508828e25442dccb29205b92f4753313a53d3d1331d49484ccd74d4c19472da564266518bd15e5445b8cb1be968a3a7e14d52cb19832b251c5489927e4a49e9352e2284aa9512c237cc308e92f2dc850929864b45ea86091494608b3162264658a115e54421cd71869d84b84e8c11352c4969924f4494bf25e25aba9550c32bc2742c4bf19218c4c89f2666b8854e50d))))))
(k 1 0 0x0)))))
(br 134
(br 162
(k 6 27 0x1250ba85e93a28c4485db42674438ab152969590bd2fc928b315e9789292636c9a88512f2544c8c32c2314a6943)
(br 152
(k 5 18 0x1622f4bf1b61f46187134a2844689d16653c4953325650c9a885)
(br 97
(br 83
(k 1 0 0x0)
(br 143
(br 157
(k 5 13 0x3145a86483999612e5f8a5a8e35c608c20d4a884fa0a0cb15e4fa7a16aa9943)
(br 111
(k 6 21 0x52c2964b8a58bf286558915643554d0a22c6328a10a9ac61dd671634a4354ac8bf51cc28c19474945648526a0912fc258972e22bca68a105997e378991024d4969472a2aa8ac96e15632d7713f2964b4929610e22054f)
(k 8 25 0x14d15e4b824a32cbf13a4f4b38c125d4b13f057ab2a596e12e1965dcbf21c12eaaa6a064a964f5630f62dceb97f1825dca794351c15eaf88b0e216a608a5ae62bec5857b3613c9a89b0b7194c187b1962145e8a58bf51d1d0a5a8e1fc2da4a89925c32c8f13a324928bd2e2196488bb8d61c43d88518215e2fcb70a1a7e9e850cbf21d690b512a16e2bcd50af494609760ee2bc15e4ba9613a648470af2aa439562725d45e89516261c5acaf93932c2dd8926a13d51c4fc4fcc395e26c2bc9f32c5ad7f13f1944e8bd58c3d8509392d62f44a93530e478ba93f0fe4d52b19109b2969c88f2565ad670a914b2dd2515f28ea186598215f20aa588b28e30e9fa9e968296459321eca992b0950952c45d8b710a2f4c120a6b88e8a99392d62fe6093524a674b70b72ce9e85b97121ca483051d29264892aee1a4494a795612e4a8af8af07e204b586a9923043d8b158c07e649ae28658c1a5354b533)))
(k 1 0 0x0)))
(br 83
(k 6 19 0x5545f93b106494205330872664fd470f62662ec9f12636caf82f5252b22746d95e1aea6897a6a266958a6aa21b659943)
(br 143
(br 107
(k 8 28 0x4ca6a0a31c4c51222b4085330f20c64cc4887d0a26042c2998c22744099217e5883191a1565e84d4c915a234a88a897aaa82d69c9462343e8630de091254569510de26d5517a338314791324281469c8bf3244689712f1c4428c52a2264c10b11cc18a518fe0c526a214aa8c90c94cc549465b81bc468c12ae156ac85b49924a2b4608b12b226d2f31ea584aa6a1eca994716e5d819cab2761f4318972ba4ccac88d0792dca395e14b1930a35ac9f0ce0fc3f8bb10a304df8b596e18a4b89d8fa4acaea725dcab8630a31ec3c84d45b94b2a2b5ad2234a9a7e24a16d15e4687524a2ac5684cd5532431a5e3225487f0b14d426a43aa23225c49f055a4a4cc949710bf15e5e8552dd2d16d2a26044688728e15112225eac95615ac08ac91a0c2b085d28e1225ba9616ea78928952745445b471302b48544ab4b42a25f932139245770852044b9be1512dd05)
(br 111
(k 1 1 0x12d)
(br 95
(k 7 27 0x14b32654495829e59c9695e494c9ac6022caf53ca8b0e59d4b0ee28c51cb513e50c95843af65ad3908726aab83ea7e058ca38bd4e4a49051aaa78cb24a1dc2653f0c62d4af11a2444596b13e314a195319c474970f618a4fcb7)
(br 130
(k 7 28 0x7119622c9f93b2ee58c4c9692a2286b586592e20c4746484749f32c5dc8309f58c27d2b122a68952a64d42dd4f0af524196578c90b73022c51d18a1c5250b713616eaf8cb12a23ca49971872bc9a95328c0bd53caa95e4ac5d98f1925acd517d16eab92d28e5b4ac961)
(k 8 25 0x1763052d16a2662524b54b2dc16e97b065dca381924d49f1825c4a79432a25d4a993d4cc13915e24aacabe5595116a18cb398f3365ac6095352c28c578990ba21c9e97702290e2d43399f2ee5595d1550b594325cdb95117a284a999f0fa3326483752c4f57706719258a661392bc4ccbb2b259c959430fe5dcc9a5e5b8b48b751d1d15504395f3246085884953330449491176266bb88d0e22665096e59c95864aa616ea8a3a4b56f12d0b389f2ea4952d5b4bd95129a166af99725625c57c50c1345d9921e45e55514b684b8899b2e5449f47426d6b097a5aa9899aeeb18be896a6a60cc497125216e9594d2b25eca8aae0910b5324b72ae58c9a98f2aa162a388eaa64b44aa7e0af136574ab1424bc3396b13259c12e4bcaf2965a8324872ce2ec548570ce1bcbb8b515e998338e60b527c8e8fa2d62726486f2442bd4709710e5445d9471ed3b)))))
(k 7 30 0xa6a5228e176147284439aa2c4548d70bf17c5547d2b617a5786a9822ea4e86b95a0278bb0bd21c308ab0f628cd70e6ba9a5182354714b42049529a36d2f1473142b29694b29a9a88509f12d3052b0534ad35d6113226626617655d4730225e9f9ae2ccb58db1264ec6987b1aa1ae51cc12da1fc478bf0a397e24c3d8ab2d65ec518d32c625eabab20bb4b52b4944b44f89daae4b8a3a861824b551))))))
(br 162
(k 2 2 0x12d21)
(br 148
(br 153
(k 1 0 0x0)
(br 83
(k 1 0 0x0)
(k 8 39 0xdf02acbb0e653c439be1740fa9f96e50414a6f87d264a114f52c292529661c44f8b135c284d50a91be65837c659431aa2a4318b328221c4f9429d85d90a15e5e95106bac64a8c516a1575b45d8d729607d4ec2dd6d27e50c5c5570b735c22cbb5845b5410d2908244d51622ec47848835c4590650cc885330e5dc9d8ab0cda9250c9a8da144388559aa14a4ec438991ae1f46507d134a116d1d428485162276bf9be2f45a8439965444fc951751aa4f8c509f0fa0995845e9062546ba4261822d2d0e22c44c93f17a2d4ce9b12ea5a4c095118a8e853c7d0a16545e8952da2ec51aaa828ba95a17e4dd310b6aae2ae50d2f1636142dd3f0bb504af969292354b293d1a652c9b94d26a544569314ac9c81761969b8bf0d72d24ec558b115223a65a960fab085daae6f84fc1f4b14145f9612625aca397326e6189906f10551cb58a50ca5845b89b0fa5e8e127227cafa3e304aa9411aa34c5a8c512a4ad25)))
(br 83
(k 5 21 0x4bd250ca51c9b88f1ae544ae92d0bf2d4468852c64cc5d8d513a304568bd)
(br 152
(k 8 37 0x4ec438c34943b8a30bd194ca85eaea694be81bc5b9393725e8929861843b8a335c21cbb1961f4a389787712e2dca799527e59c418c31252fa5c4bc96729e525532ee106b584e8aa89d28e4e4bd12e9b85599662c1d44b8d72e25349bae62aa34e186d596b52c9c97129ac289916b2aa29697aea1552b52b09115a2647d2fc5340892f4ab1622dc61aaa9682f53713a2cc4d87b072174244b71322f65d87d28e30c850992566549d93f4d40f25e8a990e70454d2d12d1125193b28e164658770fa2c46194a8f8a12823246988d1aa2d462921)
(br 143
(br 130
(br 111
(br 146
(k 7 20 0x2c4388970de26e1569d8872f4584bf0af26c288ab82f55d4ec5f93f29626cbe94f28e48821d476045645586f3424ec6594b2f25a44ed810d758432897176618618bb2769a85d8d74bc1769d8971564bc5989d204194578c32dc2dca493b3825d4b687d2965a430947102276c095515d5e51d)
(k 8 28 0x438588a992d3065dc21d3d284388ab97329653c9108761c21c4758c4b8b730c29455861896a7a4d42ad7712226aae861a9614a9f86190e4dca119114a978bc93214aa8850902061ae2554d48b31325a49aa7a204a88ca2962d6585352dc5247117a6b82c635c52b22524c2848a665e4bf96d30266c4d9352c252c6587530c5d8bd2aaac814d2dc5aca90a1294c325e1ae598458d70ce16c4d95e17e4394b2f614a658b14f47d13d2c24d4584bb2a2244ac8712862a46a8b117a32d470911ae204339470b12ec558a11495745553f1511f451cd526e2f53b23a05e89b15e0d51d0810c2528d7099134ce85eaaa17aa79a912a09935aa886d29eb69b11aa32caca9258489))
(br 144
(br 112
(k 5 13 0x5f8854bc419371862bc2bc2e88d2543d89712b23c9689d)
(br 107
(k 8 29 0x6e4e96e564bb8630fe224959532760d2558b094222cbc8b309593a1b4318b12fc1566292e24a52c4bafa146314c909d1663249509296e2cc851251815345bd7d1255d4458b0a8e28ec39710b7504a89594fc4fca98b71122c45098618a254bb09d316504a787f12e2ec619534b45646a52513f2145d97a0bb2964c85d0de564968c917a1772dc9598f2a64ec0b4bb0a130cc55b42f4a689f162324ac8c316e0bb564378b710227c3e84a95e25c2f4c90b72c4a684c87d314314a305892a315354941244c8a312e5344284d2245043247d186508254c54ad55)
(k 8 22 0x15527c5f81fcb74944393b0ac8b698a2549d86930ca395311a2fcbb1552c25b43f942176658564a98ae13e9d829a5d93b2d623c4d986bb86f12d2ac27c871952dca397f11a4b83f83f96e52c2d8cb2a629a4b4a992e19c4694753c1dc6594f1424ac9989ba962ec8b0bb4bc12ab095506a86196b53c5eaaa9297f04b9866584fa6e0cb0c526ab184b87755cc31350a64397f11e418958aa96354c6709692a5d89996316a2fc618751252c22c4619765dc27d372ba2745e85e862a9a574a89aa17a4ca7627613b314d52c623cb59532ae555470684ab20427d3517a10e5ac6f0ee4dc544bb28e5f52f16d26a25c96937346504319590ee4fc1dc9f93725e2da5aca694134aa5b065dcbd85ad552ac4bc6715516b2666294b14b4bc54a5629a5d9472dcaf04f14727ca18bf25e4ac648bb0f625ca3)))
(br 176
(k 1 0 0x0)
(br 153
(k 8 30 0x1422aa659510cb122151274bb86529e2f4cc8a914a2c448ae22ba5084b9aa122ab8afa5e9e8628cb26e52c5311d1965d8509512ac244ba9120a62ac97862b024fc2f22746518632c2c8b518a2f4abad216228c71091186a7a4a15928492a5a4d46454118129ea484f419158d3d1124fc4e99b2fe5243b89929e4b94b2ea1aa9d862a6a494c313609b4943b8619aa2dc5889daa2284bb1254b40d26591619c314a30cb03159950d5f048abe6052515624a9d8b8aea8e829621cbd474a085199659c5089529225a19cbb06753caba5e4f825cc395f2d65455526e1962652f0cb55c2ed9b15758c5e84792211e388bf96b1a158cd508f13529a2aaac92d141524cb0cb53c32c990a92ec2a52530c53cb197f1762aca096e0bb1969e94125eb886a8629862445e8ac8b14f4a0a561af32ca30a11225e432d2b065814b32a6a7a2242357504497a92a3a57819c9926e55cb19592fa54c9687b27625ce1)
(k 8 26 0xfea4aae69ca698f30626e2a2224ac85b9422a4c897155c57d4d58ca0973157057ad66a94d54c3062c6b5ab25a45894126a9f82d6194da97d2ba6aab2504a6a961625c57514b15f2ecc895127ea18b58cb29a674a98b5474c307151c0ab1bca095e5d46487d03fa562eaa594123a618871415345255314122c5d547286a78a089d29e51c9e94d2a22c4388a095e6b8196a78b533a2fcaf29a1f46a8a90cb58c5d96f4bc14958c6b8b52bc1aeb194b30c3222242c8af13e2d4b72ec09f9ae2bca529a2d4b72922ac4a8712c4458a38bb32c58c814942d425c5d9aa176979c20bc871274448bb0bb2949a9ae68440819549284a88952820914944a8a11965445e8d55b435ca08bd2a2355590de2d4a3)))))
(k 7 26 0x1ae1372f44d8b111e13732cad54c138a88872ec4b93b0671aeb59352ac2ac9a91a26e4185e95129a274bb9692e22c4b728e0911345248d1964fcd09832b22c4c88a98b1494b493912513a35d3729a149544bd0651c412e274a688d32243939132224751755c4545352fc0b1494bf1323e8928f60bb0755b49b8972b4234cb30a1941d57113a1f4c887b16e29430a5a16e618224618510f25445889d2aa1c4ab25a23481))
(k 7 34 0x3149911a26c5994b11e22457a42524488a9414698b114253c48427c9c94f2a2524a597e4a9472b2978c281ae9092f1661592962bd213150512f575252be554b394f28e18a9b88d4ec415330d727435d3d04bc5343688911a5f8bb0a3314ac846a8629ab38aaa9e2aa9ca42525050db2b29e890a6e5449989d26a51d2b0574c535c5a96d2fa5282fd254b41f4851aa2f4608ad)))))))))))))))),
(br 142
(k 1 0 0x0)
(br 80
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 112
(br 103
(br 134
(br 130
(br 102
(k 6 16 0x204538538e219c2c93f17e1b4194348649029282bc8d9921c44e9122d6588aa83f9363245498917e1644493f1d44b85789d2b21fcb589315625c8312f2ec4ac85)
(br 66
(k 8 25 0x2ec3696f0ee4dc2889312a176558b109729cc12b22a4a484acbb04b9764d8589ae42c978a711625ea48734941525d8b10932fc919372b225453a8609b4fc3884b1122744398712e2469b89514e9982e4c112ea7826cb91621042688d29e224bd87713a3a81264d9822a40814dd2b12535cb916208b12a6b9331365f82fcbb16243a361ae1824d94f20c19c2b25ac3789d2465752b04ea3626ca792621c478b11865c8732aa29c41a0e17e41ccb09f97e2a44e88316224c9f)
(br 74
(k 8 21 0xab824d252a4ae8d30a961c3985cace1c43049b09b2cc0e65f89f89e15ca49230c22a4a703b8f63a8830b309b1cd370459822ae3d883126574d712308b53c4f92f25c20c4d8c3126578998d732c27cc994f116604304659065642ee649252b25244cd5531a338579521fc1d5971375146b82caae8612b2578a906664c535250af22c305371920f43da565ac47895895a660bf1cc5893e634a29511ae8d8578c1152174c994f28a22c3f8a2a4697822c5c86498254441aba1663d88f1622661722e92f2a45247334d07)
(k 8 23 0x10713c3986730253c9f8ab2aa1844b8bb0b91652ee46d370b92fcaf8ab90615e83841a9e06f684671626081bd752a42bc27c5d9726745494d4bc544b198b0ce2ac5894f17e564c096f12e4bc2c8752362a5230af12e2c4a70304b94ac5d88b12e2e82a45c94d12627cbb32c4ac58ca29230732bc5883993630c29cc113e15e64a0e1829b8b589f2e41cd1b07b08b5bcd70d74fc3248f0d353c6744f8c91125484d8d71721bc3a92e266246589964e925))))
(br 133
(br 131
(k 8 24 0x4acaa8588bb9662de5688711666c2cc830b63041e4b919619a192a98c12ee4c4a49512fa12a928aa95a0f2a6855495152275292bc1cc2747515a2885783995a64c3249b23422c8508527c48cbf4cc246959792925b44f8ad19a65ccd95524a2b2bb87330e53cada8a1454ac7f0ac8a792b554bb9492bc6b89f14932422d672be56c6196b4bc1522565788312b4cc4092a2742b4c9172304589811551cc6185495129a1fc398b329e55c8f34c26c4087529a2c42b426c9515d29a21cab923554255c90c93345bcb9145604af08319c428c311e2fd43)
(br 146
(k 6 14 0x648ab95a5bc6197d10a58ca99130534ad112525572a29989999a266a1835d552fa5d84ed592864ccbe92b31e2052d)
(br 151
(k 7 19 0x8f0af1dc1d4972e21ccb58cb14319a5d98308134c56856865ab253cd2885186204958ba15a334b31550872b45d92b12c2e4564b3176ab8a784ca7e3049889fa8a186bd8ab8bb4acc38958ad17656cbf95e2ce65a4613a2bcb294f27622cd70aaa9e5343c9912922464c85d32a4b4a19650995b4c38c12765dd3304d9322bc4e84a95a23c2bccb1231fc32cbb0b334cc9)
(k 8 26 0x1772ec43929276524989872d61fc2d97b15704d91a5d8a916617627c578b313223ccb0bb1d417e3f92a0eeb7a7e1961365793a172458730cb286634a79710f61b4aa8a91324ec04a8ba48d43332286b586f2a6246898258c6594254c12769f8732b4286b597115e22c9d88127441826c3da7e1cc7525c53c968cb14f50c3aa660bb28a53c27d9123427da52e20ee958569653024a49988110627ca485f0e622c5daaa27e4e855cbb2563ca9a30215a658751821964a96b07f59cd295d2de1cd5f05349d88f15e5689d29e2ecbd945256276c7959116325570ea6b8a6867256604ac87328a27c5d865152204648870ea698aa97d1922eccd))))
(br 145
(br 74
(br 186
(k 8 24 0x861068389d98220e658a72362ae2ae9f832a6660c2351b1135444298d04991a4fca68672525644e8b109b0978ea544af7144287f1962cca98ab226aa821cbe8ca5342bc33963234a70a9b02544318750de624609971620c68d8bf1662c6b58ab15125c0cd2927644c732b4196568991822e464c5f9622ae5148d95203a93326d2f2a62aca8aaa6b85388b1663045693b0431d422d4d14d0b2304c092920e1a49b0608e6228978fe19629c5691a182ae99218235cc3)
(k 8 22 0xde26c4b8a88cd2bc9f895ac634ad095908d9512344b8d77343462e8796e46958d11b21465ca68c122c6182342189337263425cb12b42b4658ce2cc4589788b0ee2c4338cd2642b48515111653cc10bf29a12e1ccb135c2b4958cd54c4acc309915a55913554196578534a18731433044b91366cb5aaa30c830732b62660e6a6aaa6485482bd6f09b0e61b43488d2a44ac6f1864c821b02086ae85793f2362ac710a91641ae398c930422c41caf32c4b84c91b33595))
(br 162
(k 7 21 0x1370ce46aae56c9e85d89917ecb9822a4c384c94e1526b85d9961024185bc8d3243a8ab95b2c657ca78bf2a661c618d725e8d842951334598468538209524292b0d768c21439a864bc09e29c771435445c91b26c32c0d29b8ee4bc631375c44fd3b12f334a689b96625ec695a15a11a11a3c95e6045458d2ba2aa2b4cd0ad64c11a5791621507)
(k 8 24 0x54d5946cdc9912ba27e9795a5243c826cbb1530b917654855b062ae368469624bca689994e568810ab22c4e83d08d1e48512d16f564a891313a4eca78795c42bc4e88d32410a5d8811162fca48d71063245986b8ad2749e94d14e1766583ab6a69483932106325950bb4ac2b4cd0850b110a2a44e9512b44ac59c6597613a5785694e15a2a854a0e4699508d20411a5d8bf14e3245c8b115ea68589532cc1625792f3262144bcbb27e3a84fcad1623029794f3322e4a992e26632c649160a94ccb58bb12e4fc3492f33432cc315729a2664acd29573268394f176334a18cc9492ae29d2f0bb44c995542ec4b93f095aaa32c538ad09b41ca192f0ad35c8508d204ca8b18aa15a988554bb44c9d85895e46cc1)))
(br 151
(br 100
(br 44
(k 7 24 0x4681cd3332e4aca788f0fe14e698bf2364fc54c99ade2ca98856aaa4a84095e15a23c750a715223c1fcad26c2aa6993129246c9f96f6343024a84915e5b43c8890ba1dc4388107a1b4468613125246508f2ec5948d8bb1165b42e9490e64c4cd0594d32b49f8810ad4ccd694d1575dc22c75176928645652de2eeaa96d2ba524408bb09217529)
(k 8 25 0x56c5988d8bb15ebb84516f50c05abb9a624a2b5330bb5c42b45d46985aa684a82d4a450c9991a15a4e8168950fe2354516f10f6bc998bb5944a42542b4d304a95a2649f94d17e604b791b54c5d85f11e3056504a8d3595830af16643ca693f1dc1d54313f302292328cd176135330998999323b83b95a23c5d8d35541dc304954949b0c09495549287918b1810872342a4698b32d66046092a23c2a4490da2043c8aa8a2c8860a92266328ac86512512a9898126c2b46109915a6684d88b11e46c5990f2b24c46598d1056512529a268bb15513317e2b4731162ea9f87f15e43cc08bb4a443))
(br 181
(k 7 21 0x12504f97212e43cab14e4b441ca909226420e20e4da1e4e843cc1164254650ea17e6685f99619a254b3060a1e4fc96a4a2aa214c688724a46c4c8cb1662a43a976408ad061a1e2f6ac8bda8a2aa4294f0ee4fcad8cba8633450c30d7b5bc34d1b14f27e5d895aae07541c4789927e5bc9687714e1e44e9662582f24c495286256a291a2ccc692516d6443a850d774b434c5d8ac8bb91a56ab628a2747904aab21e4c894f25a2cc5d9494a45d)
(k 8 26 0x4b06189506703d2e453a7e6a4b883b0bb2245950f0896948d08d1545989920412d7515935c11a2e5591d429c9d24a33456830eac8408cd4fc57aa653c35d33095266218c38579332047306ba6625827e408b91622a5a129e35c258cb0ea5d8204950954fcb31071862ec4693f166ad827eb78af204ae983176234a793315911a3358116f4a421a8609b2ac468a910e2bc598cd0ea2544493a2b42f24cc548aca0e408ad2b66995755406193a42817e9f91a164ae88f1ae29cc1204368551663343a97524a1e4588ad1442e415a61c65af2524a197f05891a15a8796f5d4da8d1b2a63459ab235c3a93324a274668ba04d264568d32866345655b3064a42ed33196304304328cb0b22e4ba8b11322b43a91a2752d)))
(br 141
(k 1 0 0x0)
(br 102
(k 5 21 0x670fe4dcc92da604bc9492ba6b455d2d2b225a4ba4a1d44194f21e214d297d)
(br 157
(br 146
(k 7 26 0x27c5f425a9f98932225a2ac4fac61cca995959464d331575bc2e95d15d6a4604399632be5759b04f2ce61cbb95f14ec68ac9532f229c4a8ab2866052b0535144cd4d12b62cd295a15a4189589f95a564a69451122aeb78810ea634608b795e6942555d2266481264ba7e3245786f13f23cc18194648bea269f9872545345b0ad58c4588318115a99861a6e6b844c2a410c898ca5689f0ea20c9bafa1444585d0e64ac85)
(k 8 32 0x43cc789f27a59c9993f16611aa79850a688a17514c64841ad629c998469862de5f8933922d6218498e64a48992a2aec28338ab89e4fc6d15d15725c3993a27e2a9823020235752b4c896b2de5b4ae84b1064a4b189d19227cda8792553729e4ac3688b10213ec28878b111653c9950c254ab8af2ce27c751130af21e4a95212e5343989f96b2563243689f0aa53cc123c10f09325557304a685f89d13e26c538a9132469132142b45487908d58c11a56953254418b590215e59856ae227c6488b07f0932e222c9709faae44c9ba1e12e3983295eb28428a8a7ea68594ad12a4e85f856d3f2b5450ad0ad64c459ae0ad55d33064933346535574f4cb))
(k 8 23 0x43c9f94927a65cb385f9862cca895b1a626eaf98f266266bb89b99754c2ec8f2260d3aaa569d133a0d4a6e124b389baa25698d5d40ad554aca6e22c550950a42b4450bb2aa5bc999512925b4cb17e4f4a699550c4cc21d4d53c4fcd714d1825552b061a1e31eb78554a939269887829aaa1759303f92ada85743291a5f5a505d6044e8b1857ade6042aaca1815bc450c9093192a997d0ad08315a4a95d63c5f46719327c5945695d2aa6b8b28aa15231ec9aa20655545549509f64c8d17722d330ad2a621e498810ba21e4f8671164284a9554f45ed5f0c0a6e22cb39771375745545559b4cc34d5f1375442a5594ac2aa5743c97d19299a9a0a916518464a662154f0b18a8a1e2cd3713734cae9591550a44f5c117222ca6b0a0648ca2b42b59d0966d44292a27c4592b2a253cc28568af17d4cd5550d07))))))))
(br 130
(br 146
(br 90
(k 8 29 0x1925ad2b25e1b43b93523e4fc5d2362d62a65c91b0952bc9a89312e27c5d8c908125657414981072c88b114aa684b8a711e388acb6a12a5f81eb3210a23c598d485d254538b920ebe83688f1761866ba6e15914e2b2958a51920965fa9a2ec9c9371042bc498b30a2184648970ee2ec4f8b10ea2945f85a0da5585887507153455838851192428a51346645fa5a16528645c23d3f1624d49515212a9b8a50ea4e496b0a04b2fc478751722c4558a727225c49907192294c10a592b2662ec5d12b46c41c1d12b1044cc9bafa10a3b8c112e17d12612c52a0e3692d164204cd)
(br 150
(k 6 15 0x1372ae26d6325e1b45396d1ae304174598a08b1b0a6a49799629c35c408b3112524b19365fc6508f2165052b2945f87b)
(br 58
(k 5 18 0x4cc369664fc3b8d713e26c5f93712e46c588478b92944dcc108921432871)
(k 8 29 0x4486b88f2944fc23c1123988f41c2489b2565282aca51646b85588b27cb68c117625c3242fc9520e25c4d84594a24c8518b09a89a8d92b1ae5bd590b36054d0428732721dc4989b13e2fc3f8bb15e3041e992348838892a418209a8d8af14a23c9517622c4b8a92041ccb10ca25612a528970ab236658559061962cc8f026c6b9822bca522e13e598c317e1a416435cc10d732cb15b432cbb0950ab30485095af2408559120bb2fc4089f095294ae8972a49c8da06594a12a11e39982214194a9272368c90b12ecce8894dc1262ac2144f88b27220c959623685d0b12bc2c4a7085224598e21532bc0ee958164a9224112839362363789308f21cb396611239864a6e236558831862c49c8598e225c11e4ccc92561dc618ab1625388511b2a629c3f897073224bf0529125d99a1071a64a8ae8af14e4dc9f8714ac4284290225c57452976194b9))))
(br 92
(br 188
(br 58
(k 6 17 0x11a30a256b69b5136194a9162294598d72aa27c4784d04695e22c8d8d709a4a883afa09307426c950de33ab58478e22943c86508b35c4f8850435540bab182926a47c4f9555f49d)
(br 78
(k 8 22 0x33a41cae89c92b12315ea982555715e13a9e15e9b833a5e0f44bc839ae20e35c9a91f26e11695a361ae1264a8b38ba4ac1eb7a2ce5ac4292b0de2463388a11b35c9791f09c9ae1e49508f41c1e86214a48cb587b1964d4aa85d1824dc19d2f18c53c4cc528932465548b11247c5752b07a18c3b08d9ae20c31849a0e2bd1704da721aea09552464bc6992b6b45744489b12641c8b89e12b236339521062244d8348ba2a57d12326624ca09352d65544e4cb07a34c8d9660e24d49f)
(k 8 21 0xa54e42bcd712f4ac4783db5219661869aa62ec51427cb79632aa1348112e2ec8b8609161645485d82c92f22c8b88321427c4b8bb152294164851021e8b2883aae27c17d372ce5544cd4322e48c2052f0959022a4658ba25e554c59372c65d8c991eae8d4827d2f28245b5a02c94a4f85da461bc2e8a95d448cb298511e41c4d8aa94a2462f98f12a2c44fa7225618223645a8211b53cb592b14e9c967053a562ec5c539282a28608671025545d94f5658d23441d7d)))
(br 182
(k 8 36 0x95012c8b29e1fc1e92f1a630c4189328660cd49931a559c6084594ea69650af5bc9ba561942559d0ea29a26cc28bf15e1943a93712625cbb22e17d1434ac43a661248b94915e20d2d2ea2a429a958bb2cc41c9699629a29a20c4b94a4d44981aaea1c49f12b086aa84ad0727e1942995714e22caa8194c10e64084090629646c538592944383991e14aba89704084589a5049b98227c3498f2b21828d99d0b2182a68872ec20c7b060871684c79372b253c588a50921fc5391b05941c4384f07a20c850a513e25c408bb0bb2fccb05f0852ba9591b092b583990711e4dcae97517620e4087110a25c588a71bc14ab1827859176958ba10724c148951d420441a2e10708b3b28d93f2146589f2a48d02f05d41c15e60a5616f534979352ba6348589312e1d4bf0ca594d7)
(k 8 26 0x53441c9f099aba9c8839ae23c9f91b107112ba82048d116388750b505d2352d0890ba4e4918459962343886b89a2a42942693e11e4d93a2d63289796514557432a560bf36a614cb1361349587508f4e4bb022d3330e25c9f84d8b115658c248bb0ac96f32250c4d16224c8b46c4ea9a074ca95d08b12a6582549d59422c9f8bb2364484e54d6d4644ae94a1764fca90750d4ba8318ca42813acea722ec41c8925a194c2afa15722c6988104cd4f59c58ca297755c5383d08d01c594a6a5e0cc6b84ea6e11a29e4bd332965dd5d13756c4cc2553731a218a692f2968f9822ae168246214598a914a5ad4f274ae98509d13426629a7213e5f8a7a9a0fe29e57956658ae8698499164e91f25e204be88f1d555)))
(br 74
(br 170
(k 8 25 0xa999109b08332c2c87515230c3d8b10cb23c8d0cb4dc6357d0a7162428578530d33044586998626c498b311f18220e5793f19c3243b9351262cc7b08b162428378c92a435c538750f224c5991e4e8608609a62c430ccb126192548b315e13e4e43299d2562a4c89490b2468a486aca8102608652356d0c10ca2cc1d9352b224c1087b05a1841e87308b35c2c89f0c12c42745993f0b25b4588d74dc30469aa61662bc589960f2428bf08b1661cc838bf23c711850af53c53d511362fc2f93f1164acab)
(k 8 21 0x5892b46c65861102e288937a6149c98919d272b283508d93a388ab891a7e504a1848d1b1029781b4bf2569984593617e698b315e0beb586592e29cbb967534272d0847a56a281854d256324409451522244d9892944e44789ca364689c96328a5444792f13e3245ad4b1a626c5f92b57409d58c7330e1d49585648b0e6a58d71865441744e95e3022a4598672465443a89f2b2162528c0afa8d84e8ca16207b2c46d2fc05d1d52b5ac29e8d81991b604c913913a5b4ac9452c62d6389a61625342a4a523507))
(k 7 23 0x46cc920e2bc4682bcd72746184d8a533441ca912d19a1d8a685220c2bc8389f1c44bc5f8a90ba214a705da5a23623c5d28a53c1e97d0da25c4185293a55438852a9a2ac428a709d35c618bf0a593a1b4c932c46c3382bc5488f0e634c6741c46c710da5f49697510632c2949f11b2ec2945d48f324b3))))
(br 102
(br 86
(br 89
(br 85
(k 4 7 0x498898fe47c5dc8f08f25441937)
(br 141
(k 8 26 0x1dc58a2e08f1121ec2e89345c504af14121d251414e44953325a0ee5044394b27255cb19331929e8ab8b697f504a58bcb368f832a264ac2c49e9411921c49991353c5149c93313621c9591f29e50445c9a912ac8a983d95e126388730ae26c4a91323e4cc43a620e62243489316226c4f48722647c9994f61c594b19130e215ebb8bc865514ac8b2a4a2d49683a8574d421cb11174c499a6e23e0deb68b1052a4a44c9989d1621a43a844a6a325410c9644494651332d4a7abe25a5043487112a12a5a87b13a2252f0732fa24a4acb691f5049689298756c3252f0b6a68478a50e22bc494c90a52244e8b141c54c4989ba822c523)
(k 7 29 0x24aa283255312a21c3a86f2462a69e841d0b04d87b1952f1072944488393a1749d9171256449688ba8220eb18b51253254508594a274a0a9a4d41945350b0ae57cad9572824b49a93b2c6be852d2f1064b49a8572ae5044ea6e22e9f95e24c4ec9791e0ea49424c418b12c6528399365d8a085112342c4389310b20c5a8c912527a9f8479769c85544e95924a8394f1264fc9a92d1764dd3315308f2ed13)))
(br 93
(k 3 4 0x11b0c60c64b893)
(br 84
(k 8 21 0x3684ba7e13a8788926646c26a1bd0f12e2249e94b24a194368bc86d0821dc8981a47757c495372464c51b14f4cc9303b4bc1cc2e86f1928584dd1707b25aa18194929260bc504472464bc3ba3613a1b84d0935548f892a1657843a0e02264b8ca3d85945c4486f09d1261bd0f1320f63b83d90e47c8384ea664dca704b83989a8ce12a57a3617d5e42987b276194ad96f2628784383712e379261fc859071ac21c4cc7311b2741dd132860ee3287b09d29c9d88992e08a8f8a2a5e25e91848d5341c25c57822a4a8593609f8de2d51b14324a6493111b194c192b14e26c9d88da262363d92f07b065274ac93b08619c9793725c4fd5523e41c8f)
(br 150
(k 2 3 0x26457925)
(br 44
(k 7 32 0x12f2965449f94329e44c9593d1ecbe9072164cc1384b22e4dc3a8a524611b2464d4c29371cc379362660a82900ce3d9920b4259372acb51351364b839833956246a689187b2ae5ec1ec63256b1899a0eaa81ec85a4a48c3a88522e3288384b8ce4783d8fe2bc95)
(br 77
(k 6 14 0x730578ca3b88d8932ac3d82b93a21c4288789313c24c7f0af2a24189192e0af4949a89f9565448d8c5a9a15646ca0afaac8c9)
(k 8 34 0x24c711dcab03ba3662c5dc4d4aa94310a8781bd2526e5f4ae94326aab9560ee8994527a53c5e51f5041264c96a1435042384f12544cb293930e2fd6711b0854d47b01cc43d375042b96346c8709fa2647c54c31a825381532ad8723687a5e236a58988432569d849a462264d446d1f4cc14a39a16156324b79373164bc1a5412361d4919450ca07a19464a624f49984990e21e8593a13d5043991f0f61dc3093725e47819c2a6558c2b184f29e1dc439511260ce2193d28a224a589d20c43c398fe0d242c1a46f09294d1bc7b10e1d421c831122949705d10f0378ee8d89282a104a592629c275130b648c1ec7f077126144649231621fd310478e61c4898bf0fe16c5396312e15c6345c2a61945dca5a3626a5a92308a42c19d1f13545c5ec2d0651c4043a3645c6f1a43b91f12e1148593a15c9525e5782750b24a1ac3886317e29c8791b25e45d07)))))))
(br 146
(k 8 28 0x4a95223c23c7127219ca189323e4dc559352824fc282598af0da50c998a0a3e61cb19371861c4838b116a4e51b14511e5393b04783786946cc90da272408932fe50c46ca999728a4dc3694315e9f8c31621c51708f44c4b8a090743c0e2839061922042ac154c92549910f10f26a4bc2890726c858b122e2944490a09b23c224992ec43c5051b1922a44488d8ca4ac54d2f2761568588da8a21e8385a8a912e8b88794e0610d25bca292b10e5049512e2649d90721645c4489b14e4283b88f1265043994523645c598ab2ecbf)
(k 8 30 0x2248b82951b0324af2661fc9b87111e4488b41cce86927213d28a838a5274498b11564d45a9662aa2345893526c16a4590a16a29cbf11715626c539321b429424683aaa408ce95214523c4bc9a94343ca093d04e54926a5982d53d28a4bc9a84313a3d8349561164c85a90a1664482b9361dc4cd3705f8c35350f137166958af46c4189ea2642c15ea285fa1e19c4e9372264f44b8b355417e9793329c13a2464184096a5788511e2fc2bc958994cc1e91b19245c19c9188b2a258caa8991064ad3d21e8392a0b52562546490727a29c29d17514254831236c4215552824ec89842a1643c6513511b2652d)))
(br 146
(br 90
(br 133
(br 92
(k 7 22 0x2e85b4ad28a5549c92b19b41c618bb5ac25c6090214d5651f08792a25c8505692e2ec578d322e1688396620e4582e8c12945485f88f15a2bc548ea0ad2763683d25e6846991316654cce9510ba554a488389594a5ad4d0752a4295456b421e3045795a4cc6990717630c388750652045985693e20e4582e94abe8be85f8ea2a42b45d14a4ad2d)
(k 8 28 0x14b14b1392fe8f93b17415347c515772762e96f10aab8a2abe11f5152f0972ac4f8399922aec79330ab29627d0f0c9594ad0ad11e22cc7a5612a132478549570992544f8af14b43cad0be94b1747135c0e62bca295a8382b452d1f10a2e95b21e50c52c4b2be1452b4d4951292ab8aba5e59430a6a49c885174a189f1622ae4a95f32e43d6f1454ac2a659a0eb58959071662643912f0ad116304b395f13e5754b0d22143889520e47c879332ca54cbf09791f28a4acad0a592a2b24ad4513e6b847a0e1071ccac91f5ac5f859a5aa681dc8f2940d312e56823d7d254588569320b4428ba41cb28a50a588320e3043994a328bf0963680da38907272a99452ba2542558518517e9682e8b212a3b843d2b2ac81))
(br 139
(br 92
(k 6 17 0x9f2ba3046d15143c5d8971521c4428a72fc2050714a24c5745d023c7b1264a88515e46cd692d0e221e3a81b4898f6548319a62ecad)
(k 8 26 0x51425436a0e23c9a8a282e94e50d850650bc41d3709a9431dc4d58546c35c4123e1522641743f8c11320842593b2265941e88326a3244989f15e4a9570e225c324d31769e89c95d06517741c9510758c41d7f05e1dc528752264b40ca2e97627cb317d0bb4f45882d10a5449a88d88f33658c9c8389ae1340bc4b13d4d4a89315b423e4c52d2363a8b2aba27a47c429512baa297e0fe2544188792609a27ea289307f23c258478b327e2bc318b23d84984c8e607354c8f0965443310a0e634c4294b07343d2f0b315e25c4fc9515c2cc478950fe18c4b84b88313223c7b10a24d590931325dc4288f0774fc579921329a89f8d313d26a3988512e3728796f27c1b4a589502e9263185b57d1643889908f07b24c9c87f1d454cbb9920ba1659b0574d45dc5f56d4f442a361354dc12c4dc732a615c6b8710f620c632766d42a63992e2c625c6b91e25abb99b10ab282ec8f1924d4a188314e25c348d344cad))
(br 158
(k 5 21 0x113176595532ba59cb79372ae6044d51f11b2aea88c929a644a49893364ac9c945)
(br 149
(k 4 10 0xae8ad4bc525070c35bca88aca9a24c9992d)
(k 8 33 0x41c10c83aa6878c916614a4f8bb2aa514478a6a3e2ac113113594a888997256cbf1b459933185046d532fc5c9555b51f25e16255889aba4dc53825424c8d97e5342c8da2cc9b8a71dc53455caf9772262368f95d29a5f9310ba6145392f0b24dc5589a9a89f8654ec4dcab89f8c929a192be8a6ab252c3b8b900b23d8875e4418611322bc4f96517e17269a6a26a648aca9a4a84fcab0ea21c2552f09f20c9c8c929a544a584e09f2ad1b0ab56c5dd6f43c08f1ed352ee214a912f2ec27d330479928386493307b4d455939106564a29660c64bc4b02a4b326e4bc55a6a20c4f85590a514aa8c927252c46c979a626a5d83d8a925c46c1ccab20e2a45d8b328a1a4270a9a1e57a3e4ec0972547b1522968d9591765542a498959296544c89552dea9899b366244fd6508f93b0cca89bd05426a2cd5309c1ec4b2ba89844c21c4f9724ccd6831a369a93710f55c43d4d28a2ac3490724cad15311b2b52d)))))
(br 86
(br 139
(br 59
(k 7 21 0xc684b85295e27c2c8e61a69b8698ae15e379351262140f6b1a7e14358da90a50d22bc418a912615c449762d61622ec733165bc24ccb26219c3d92f27e55d0f0bb35c2cc2a4d31261945884992a2fc2c49f1ae1263d83d90a8d8be86f1532cac68851762c4d291f0b155c9a93f4e42cc58cbb0a25dc4287318219c4b8950f64784a8630ea1a65495d0895bc52849a7e21434d0f13e23c5f99215323d13)
(br 79
(k 6 15 0x5049692e1061fc25493172172528e60c612c699431620fe5297746c1061b4a512a2b852cbeb5e9a849852b5e4b45c97743c112d79920c923614a7e19247885)
(br 66
(k 4 13 0x930ce574a895914a29c289a5322324418bb)
(br 84
(k 8 27 0x2884484488a5790b25e1a44e43981ac932e4838d72c650c35c512263a8208af1ec24ccb0732cc2cc3d97e17216b224a184d2bca713f07f1725144525c094154b323c0debe8b907b25c6992a0892e43d062423d0739a52ca885112ea28beaea2e98f0126be93f5148d94329655cc7af2734ec9a925eb68765a54f41ec3790b23e52d5913d0fe22897a6a26ab28dea82052368a9a26312504105592621a44ca5a057afa2fc9793f2ca4a8b28d24d4229412261b4b919434c0a49309923cc9)
(k 8 37 0x1960cb25d4109720c3a83a8a09a65f8711af2cc8d92a07f12e699352ee0ca3384b9121542790f2ea46c6588f1741844b82e9412a243c8d9721b4d693d0951c49c95d6e41fc8996201bd6b34cb7865a9655c2592a6b409a699062a2478abaee35c1a6544ad92a54d1309743da50894b4184378692ec2c46994e0731532761849e94b2ca0949786d1124e43d83326a4dcd327e5045888f2cc5f94321e13c5391312e4c85f84b84a8ca44cd30d643c1fc8314e32c5d92d0b323c3d8c60bb2825992d17234c9302ec448932cc5d0398bf126598fe29c4b859a6e12a478a9a26c885104b91b1262594114a1bc589820fe0448e61bc2b93f2cc4792a2fc6083994e44cc90258992d64d4950d22e427e4a8de1fc2545d1922ec968a70f646c4995e039a363248793f0b14dc898c103d2e418c9319618225c3d94e1622cc3791e4a84a8cb0f625caf08f4b423c898932ec59)))))
(br 89
(k 8 32 0x1371521a61fc5f8a51cc2bc5fd351412fe0af2aea09912b652d3727e24c5fd8d256b58beaa6083ac6a098d27e514989920ee26a324a5895086a0aee8d8548731742bc83a725745fd2d16b15254c3395f2ae1528fb0e26a0ea3b8a50866bc8f8a0aa617421c991124b44b4d33222fc129763264fcc3a6628ab38838c391f2ae0771ccd351447d392661366488f8ae62c95a162ee15157cbb91f1772bc1bcbb25a64d1b07361c41d672ba0954d06f0bb0ca27e238a097e41c2d8cf9a6324c394d14a26e1a44993f1fc1fc9b46c0aa34d1b1442ec5d2aa4b42d68fa164784a868c6f2da1dc499532ee8d95b065514b390b14a0de58824d372ec9685d266b781ecaca0e16cba86717e4b4c98578a90f62fc3395b2ce27c969a655c34c8391e4cc9f9354bc2ec998d30d25bc3f94144c28a33a7626e564a693b2164bcab)
(br 79
(k 8 29 0x17711b27eb194b12e20c698a512635c126224698c2af25dd412862860934d51b2be4e4b7afa2c68f84992e16d504832962a22ac9c94b4f4aea6e1561374d4a593f392574afa1e5948f97226e26e0449a69b9af17e8d8d750455b4a23634ca198d27a5f4a5b2217e15662c4c95f1dd551412ce544ae96f2ca52c9e92b1ae2369f8d353434d450d34bc1dd330d714d1591a62fc338af1522daa18871369a89a94a23e3d91b2568792f0878e62e498aca0ee46c9354c11b2941ccaf50420d4b18353420d530832e45f95507709510a399311066493341c34c4991b4b425a5acb19072e41cc8f95e34c34cc90a5296878ab42c16f4dc9f86720e17254a82214aa88325a4bc858ab23c34d3b)
(br 84
(k 8 30 0x5ca7e11e699651924ccb78be8bf96308a68cbe94325619c6b85117e55ca989b97f34c44895a7a44d4115347c4fc7b09b1414fc8f89aa6e10e8999128a4acc91574b51b08daca69415721cc58de50c288a712e2bca985d97e12a6987249325a2145385122625c5e47f1940770cc959af5e4428451122e53750417229d412a63d8644a998d2a2a09a92626488d86d31658c5c9af5bd0f0bea362e8698b2aa64b4989774bc1dc2725c93d2f24bc8f94509623c17d24c26c6f4dcab89b9a64b45f91f09319c898451ae3251b5042e9311a44dc2bc5d11e26e2a68d95523e4bca292b07318c24cb90af1dc5f81bc7311b24c3b84510a1b46511e2fa11e1cc4317e4bcd350454d3341c27e5ca7617223e5793320e6445146f1121fc4288717e2ec4d8be91e1ae4ccc91070b94cc89ade14354c958c943c256a2a5e11e2e5650b915725c4bc8f12d0b)
(br 133
(k 6 16 0x8f85d0524bc3d92e16314a14a18d1f25c3049b10a3285c896106378aca2617241d331632aa44c3b8af0765749590f20e698378a99a62148f06f2fc514999920998de1dc8998725e54497192174ab)
(br 157
(k 5 14 0x2ce05d26a23cbb8932e4338a72da9f89faa65bc6495d)
(br 151
(k 5 17 0xd305310e55cb294d29662c5b42bc55acaa992b43c10d3f2824cc8f8879722a6a288f)
(br 87
(k 6 17 0x46cd32de236498328e620e4182e50f59c4dc3792e4fc68d1f5044d447d072ba0a5532660d350424c69852172419532b2236b78972baa6832b120ca2b85d)
(br 153
(k 3 3 0x22634c46d3f)
(br 160
(k 8 27 0x3f9451123040e6699452c650c0feaf9632861bcaba365dc24cd70d221846c7f5bc236bc8891dc2ae8d90f19c0d26983045c8e61949309b20c2b9770ce35c4f0632a68f82e4339a6308498c111e9f854d576bc3046989b44c07a5c8550ce1ec870c914d43ccb02e46924cb79432b24d43283289b99208a89b0a18444cc135e1dc448831624282247f09335cb186310734c3b8c128a2ae21c8f0d750c34d2b23e03e899772fc0ee878870f61bcc096f28a4ac2b86527e44c44c8529c4dc2e5532b650c5d5572c65e43a88796226e18852a9a2fcb78c111e34ca293d25c1268d95731620c4dd6309319210aa68a688a564db816a6a87887a56264214b114a21e6dcaf97e4f4ab)
(k 7 18 0x574449921fc4788301cd0f54c324ab2fc43cb914e21ed285350f554a188791347c2fca18cb1754fcc39572ca4b8ae9632869b85f85f99250c498290731a510a5c8ca4f436aee26e47ca59a512e2ae8d9a60e65d42a9cd2ba54444da51564e44291f30a564b1)))))))))))
(br 66
(k 4 12 0x2822244585129a204dc8c912e27caa84d)
(br 92
(k 7 26 0x3050f26e45c9993f23e2c48d92f13eb694d1120672c6d486d0816143f84d9161162242d16221e4f88ba361d46ba5a28242d2b09b11b4ac8f02541e85d0b66cd950ca304c38d701e43cad95729a7249b81960f44fada16c60a8234daf2663694525e6e4aea0e08f4bcca8870ce30555)
(br 50
(k 8 29 0x1361312ec248af0ce6a4c289327a1b42e88221e658aba7613d54c699631268b865a6e30a5988792f29c12e6091e15342c9da261ae8d847c87a164388b9629690726a1560bb46cb308209327a558bb2a6554cb11b41c43c1b4994dc21cb10895142c446c969664782eccb09b196a58a712d22e2c49b8772aa4789707a2aca2982a08608a0a7a22e2cc43935156254538608af10e26c9a8ab35c4489721e184998ae054cbb0cd4147c205131174ec45c87887aa685852cd723c2ccb10d741c1ae3046d06d216304559352ec83836a1e1d430a6583046d26c8b8614cb2bc32d0714e1745903f9765982c9622f2a289da62b69555f4524305411495d4c9)
(k 8 25 0x15d1266084795246c4b86095e2c45d82ac9e8bb2ba268254c91762e8548aa1442555532c4bc558c120411746ccb1b43a8184858ba1245d823c872f245cb6a824e43a86d15d1125480e623d072364a89f2722ec5911b2165749a8772764bca58592664dc9f89f2562ec3d13d44c21c8106991b174898af1021d43985713e5045106d2c45bd552cc21660c899961749d93f2fe4dcaa90f25e29c5587f1a64ad2d046d4d2826086d10e2a45d8b11664b49b04d0832fa1e8a7372236969911ae1a62ec5489744c174269925544d496a1e19244c4da7637645d2f05d9652258511b1669585d85d9964e4c696d1ae25c548c116d1b464a161491129e94541c99))))))
(br 131
(k 1 0 0x0)
(br 82
(k 8 36 0xb58b30b34bc58875256554a289911222e988aaa9a568ab13a1965c88b89f23c32d891312aa609490ad50c3048b07f1352e49594d0ce4a4ab9171ae29c6585d0f22ac4e8650c11dc4c8892928784fa7a06c4b32ae1856d1ae2ac4d90f1a62c4ad22e2742e47f0f22342b48f2560e63b85991226413e8b84923e17c87a62624a680824f95a6084fa920e645a3612b3048103f95a53cc893114e59c4b883292554609431ae4fc8791744d2d1524e442895)
(br 133
(k 6 21 0x155246514a998f2fa1bcad0be20c29aaa99644c5353116b24655cc786d2da1d5852562ae5ad4309795a4f88b1025240ca22c4f92b2d4c1)
(br 166
(k 7 34 0x13528a1632b62ec9889e9ae4e5352461722f9432de0ad0ad17e684cb983126564618bb296b69571ae13ea888b2729a9672ca50cb78812b687991054d1f2ae35c588c32ee22c409432629aaaa1392fe50d3513556c9d9b52ce554c8a5e4aca79490ad2966096a2aa44941)
(br 66
(k 6 19 0x2366140821ec7303da1e4dc930b62625388f0ab1fc46d3309892a9785586727c0e24a88715223c3f8ee0229564a84325c24d1710612625cbb2b42e899)
(br 86
(br 170
(k 6 29 0x11313913f0a750c9494b26e4c40aa1e2a6a78b32ee2c444896a5e54427c4c99625aab93311347c55c710969a89aa7a29e9186f192304a0945)
(br 174
(k 6 35 0xb68033b0234d43176bcaa66b4b198d316694c197d19259c589412ca544bb96b2ae4e498a6a12d2de4a4b29411122344a8c92629794345c5d5852564cc26ea1a260ee608a99962daa293d)
(br 150
(k 8 25 0x5ac4d52f32227411a27420ada565c12c644c26a63c498ab2525f56d6a44481752f2e491832c5a9372fe4ecbea2e2cd3126629e2a4248ab16221c66c9315722e047ab61d9776a44dd13113594751a91a4a28438412744bc8d13216a5f4a997512663c9992964429e8b96f23e564c8a822f629ea986f31e24c2bd172564a4a097219656c589632ee44c9b84504997d5144931e47cab8bea825ad3d0b50645451ae26eb2bb2564d4ada55c8988ba5248c8f92f26aa88ab92322426e58c599530f60eccd83a96209a398b91968b89b23e52d3146c2665d5132824d49593b25e4fd4311b11b1662bc53c934dc8f8890932e44dd6325603a84b5b51b11734c4d14e20c4d53327e1372ea4bc9aa36d289eade2da6093b13d32c5b4970b528a47d312864f84c4419672d647cadaa250446d5315626a948549724ac9f93b0a0a6a6589aa5e1352a4218b150d0f)
(k 7 29 0x14f27248c9d9532fa614ad8c084f97d2be2acd79872623249c94b5b430e5f4a5a1e6b93b2c653cab8bc95333a65cc19392c66655930a5c4a28c9ab65dd432a221e8f9330d31262725782cc750752a4a88b91264e4878ab18c1aeb68934cc23e43b2607125ee79332ed1b0a914315212c7b2722da8b93708a2e5131170a5aeea888d93e4ec2ed9315155c4b9812ce5953d))))
(k 6 25 0xb5752925f8411521b42e95d28a2cc4e860a9e5e4299130ee26a4a44b51713a324304409ae48cbe87746c9e9890b32640a59ae2964c91f14b27d3d30a1851b17220c8798112e5749508f4e495955)))))))))))
(br 107
(br 134
(br 151
(br 100
(br 98
(k 7 24 0x296a692a41c4394627c2985115e0a31ec5590721656c9b9121b42fc448e615e4081ecaf54c19d330a312a918918732f441ccb0af12430d2514e0892744dc752b446c28c959574fc53881116224a98532661e4558ad2461cc99)
(br 94
(k 6 16 0x12508f2de4a44590b2bc5f88113f2a424a4da661124e8204609364a8a59453924f8304479491cc9393f13e5383995614d1ed23)
(br 86
(k 7 21 0x7b5bc4782b8e632c55855aaa12a34c57a161a6bb82183a91e9d885a9e2aa5bc34c8f54c28c5784f9a62a45594e0ca146929552625355b12509b1ec5314f2aa998659452964ecd69590ce2aaa689b0cac08559314dc5345553348c5bcab8772a62a43689f2662ac91a7e1772b249c731522bc3384a85928c254751334fc298ad9a626c5645494e4dd29)
(k 8 29 0x52d451961e44789b11607714e1ed6f21648cac8bf10e34c0a43d90b0d64dccf8812ee5bc9386f13634c4387914e4f90f0a322c5bc5392321621c672544cc578ca12a30c5195b0ca4cc5f9230a255812a6195b2b2574d295721e54c3291b5bc30d7526622c254ab2164a43c8af174296164a32e614ca98d32ca10cbb89b15e0e63784a86f19c438510ca0ce558bf24615e2fd0b4140e6274328890f222ca70c34147d0ab0ca15649c951b42ac6583693324a4c92320e28ca906191b13a518bf26642c3785521e1f4274670a934c30c8f0954143c86d1162bc75))))
(br 145
(k 7 19 0xc78628ad18232c304a314eab81e4a49772f28594f59c0bf514d4aae306a79935d428a524d5a4ec68bd8791555e4958a757c2ecb395554c2ae5ecc6a4e5dccf8a91575cca79312a6ad85dd8315b292a995946c2b4ada5a1792565655716746d370ada9a0ab2542acbd13a29a658c155453c652f629e629771531555252d4cc5245e4a997314e2ecc08bd2ae6549397f0bd2aca6aaa3145e56720a4b53f)
(br 153
(k 4 8 0x5545c86d1526945d8511bd155214bd95d1761b4c1)
(br 81
(k 6 22 0x2742b8a713e13e4b8af13212a3c8870b92145584a97e127554670850aa1d45104c94555559204548b11762b46292d)
(br 172
(k 7 20 0x4c81aaa62ea0ca92885172096568258ee27c4948129e0ba97a69aee096254990732ad550d31b42b41948daa628854c733142a6ad8bd15b2f6b9852c73314b795d3122a6ce85eb8a1744fc34c398bb56d7532a27e5cd450d34952d0b91532f53113f20e264338510626749886d12d2ec8d98618634d4d)
(k 8 26 0x2de618752ce4dcbb95d27653c2785347349c5943055543c46c5310f60c5548daea0bd304bb2ae17a578958f212a21c368b91762bc5385547d27460ca92763222891b0cf92a828cb34c1cc32c9d0852f42fcb792a53c9d87506349454c5330608241c4c8bf0da46c5d98617229c4e85134c554a91052362bc2e4d313a14e618b799613a3a86d0a71445d8a96840a734c44aaa1d4658a917e2e48d88b1764147d2040c10da59c9b96d2ea4ec829a61a614d530bac78ca12e17a608b7a0a4ec4ca5a1863044c8304579ab1a146c7328a53c448a9ab60a2bb8a9a0e3229f89f98617e4585c8ab19c18228b06408408bf7141e8a28ca4b4c515b29e41c42d772765342986318a4dcad14b18659531))))))
(br 133
(br 131
(k 8 27 0x2e6be8beb0a5945658f14b24c328acaa612a24c5e86313a1dcd31274ad312ce56c2554910248ca797520a554554619051671672fcd32a62aab18d09052aaa5852c951e42bd2329e0f298a8a09d49c5e97713659c5695b2aa54ca59233241924a99d17548cb2a520630f22e53114b51452c57ab256ca494f2522048b1452462565798a0de1232bd2b55c2f40aa5d4d195d2bc930da1bc3e8cb0bd2c44f85103292a608578ba12a5c854c57afa126aa94f17227cad1552743c8274af0952b424cbf196648378cf8861dc850c90c91965c4a695e628a79a72ee21c2b86f2f61dc398cb48d33)
(k 8 26 0x15a53d272da5f42b62bab3a7624ca695910e5ccc995f55ca9860a2624ea49232aa1b755cb38a6a9e325330b3a9a514b69b32b248c328c92aa958a7a5224622c568bd4b412712699a9a16753468d7f2be6cc548af34227c5352b09f5753b15d5d45f56d14d342a88abaaa13b55ca8b1e17e61461cad192554a8ab231e4cd531272b6564a6a8a28a685490629824ad2d494157414275a3304b297510a26ca58aeb1e1824797d2665642884e992524aa8a2a5a1824c9121650d32a624d3b112276ad9492aa5cc6a53329e4acac92328a0ad2bcae923226604aa9591522acc955c5f9675dc1652b45e9515f44c87924615ac78a599217aca8651125cc95812e289a513292b0a514a789d2ea4b531))
(br 130
(br 98
(k 6 20 0x49c932ae29a13627e0da93a56b29770ee56d250494c1594b895d2044ed510934b449d590975d455d4f1512ba4b52306525a6594912b0c155d3715b0bb30c51851a464b51b09f0b91469f83698648d07)
(k 8 33 0x9d86f0b114e2244d8af13e4fd65036a7ea58a6b1e27ec69711575e44ed452aa24e16d4acb3a4a55455d4509b31254caeb1a5fcbcabe5644fc92aa212b5344db061a655d770c925649d4f29227e52ca89592a62bc3297712e55d370518b14ec92ab621c15ea998346c4945f8892ac256a295326e1f4ac9491864fc3054d48c6582e461a7e28c30d271531869589fa92256bb983246838a589593e5fc4c89709e55ca28c92461623b8a694e5d4a491b25a22c5249f8da27e408b795e186658554c14dc46cab12708155c4ad3f15763c9198d3025e42ae60a8a2ac96865aa252422d750da9d93a2ec10c2544fc2197e589590c329ca285d13a24e4087712328c30c5888141c20e4a8a314e12a9197222c22c519232924dca789d12e49cab0bf27c65ccb0b9123086538ab0da28c4f8498c14fc5f8cb4ec85))
(br 145
(br 131
(k 6 19 0x2749993d2a226c255af1af55c4cd5326267c1e456cc90b12a6aaa9e614304be90a12615cbf98a4ac53cc997f5142c55f1860578b114613d330f65143292a5fc17d7914d0655d4608c54a41e4b913d4acbf)
(k 8 26 0x7b2a256cbd93315e24c53cad13f59c3795f16232c6495d34a07b0955d4c11811a4588ba8ca56407f4fc8512a6584a9924b4152589672f644c958544b14fc96aaa15e314aaab6ab8534aaaae32c408a913210a338a98ae28cbb04f47b2f22a4bd86366c14c658a31332b4b127e93818224e9ea9a5f45e9ad1ec55cbc92931a53d530ca17d950a88c5176634c18c92ba4a4ad92d2622bc9e8772fe554cb6140af24e4fc9b8bb0ae53cc1196555510be4f49da8a12e2bc5d83d98a554ca93f5dc1929f87f19653c5f9861d42fc54cc49560ea648559720b2588c119610a6181e48516c0f24a98315a5185495e0ad26c5197615212aa9959654275850569531325d98a1765fc2fc851861ecc985daee29ac093d1cd1b))
(br 141
(k 1 0 0x0)
(br 85
(k 7 21 0x4fd5f1862ec27e5688f13f27c254af2be15a1ec5183da4e25c6e55b1366152515b4dca786598543d3b042996494a7842abe23c5f8990e62bc548790ad0ca2fc22c9932a1749510227449c4599230c5d8da0c930a564b197331e4f45f95f14618f494ad8ae992ab84b9529d8578732f664c6f058d5732caa8732924dc92a1e53c618bb5d432489)
(br 157
(br 150
(k 6 19 0xcb2b263c55c09f4fcbb94b594ad96d24c1364995731455c5d31251415a98ab215724d3349425cc30c143ca789d)
(br 146
(k 7 23 0xa5aca17a15a2fc6298b24c5f5752c663c2e8790bf3253f153574a29591652b22ca5643787931e59ca29311ecd28c955c15a42a9a35e564b39a129a30d8315727e5352b04d15a28c0ae9f8ce1264b9b30ad6844298f14d564938a698a1bc5f4c30631e44084f8a30de574ac94d34a4d856a6e2ae4fd2b5bc13e9f92713699824e64b7226e4fab60c124c4f84f9922de9f8498ba69585)
(k 8 24 0x127594106278a313d52c2e92718a13449c5130a2c54d0a58c7aae568c4b9e5cc2998d16265829a6292642832cc96e40b298a4983d99217425c8b0da18c6589f30a608b113a3c89e825c4298a0cc6cd6509e15c1e86914f27c378cb3042fd7f15229a5e9022de07b2b45dcc155c6295f26e4fc5494913ea286094b21e1bcec98311e56cc086906493a2894f15d10a5445193329e51423c932b458b421d4182a8865a8a4c4d68ca14d2b4c689b2a62c442ab23062642e8bd0ca2261e844c3295a35e43c8985d0aa28c6598530428ca6992182af9271ec5d45713e1d57d0951965f4ad93d31e6145f95929e314c3)))
(k 8 30 0x13f17717752c58a9a15f0c127d3331e2ec3053f29252c53495a1e172534670c910225cbf8c123c8993754c29a6088a1072aaa999d17614d0f2499823883c8ba09541d5909518a5183150715ac48649652aa3a85441c53f29a58c478c11621ec56d5954c5d8a322643c9baea20e20e4f8a6a4e4dccb10727e52d7d09f13f0ce998bb21e524899370ea3183f94d2964dc999551bc0754fcb1849a6652c3daa644c9b90e1022fc5c8a917a25cac8af94927e54c8792b53431451312152ba8289551d49b9864b44fc65))))))))
(br 130
(br 98
(br 69
(k 8 28 0x55a5e5187f13a2fc274c909e2f29a8650ab664438730de32c83897185032498830ab8835bd0b04d29a578859762765bd630b909f1845d8c113217436abe14b274b694324a8b8558a713625c2486712626442c7d0a52742e9020972046585a93e29c3288397227e4e92f07f13e2bca513f0b92952d1172ec2042949d264294ab15b4d452cc954c1062d56d1362644b46307b2ac2ac8109f60c5bd4d1353229784d4558c2518a9a722864e84e56f2b2398a69253251b)
(br 79
(k 7 25 0x3983d86d2543a8cb14e26a5c8890de2944fc611262362bd390736742dea9aba0fe3e83f87a1964b8539322a21f4a3052a9a30c4189326a32d270731461bc1e88912e558b784b8730ee2046592632462c991434d41ccab051ade52d2f13f54c28d490b91bc32452a0e186296529351411cd1b2746744492b2369b824a2d94a26c4c93509e2accb93f12e29ea684ca5e126b290b0e61bd2d)
(k 8 25 0x9d09d5bc146146b197225c1d9990e20ce398bf25e54c41d3f0672aca891b0aa23629448cab1b424c1c44995310e2e4b1aaa126c08c90f24fc379512741265c89d30446c2743186d17220cc31365944389295926a2949585f17e558970de24c918b193f2a69d83989f95629d5110742c4ec918b50b94d48594b18629c5f86f49c2e4c15341cc082a69561128d8338932745c852a0e1d4af0ab24e0fa8d9324a82542e95b32c32c970fe21c9f8bf17612e3e83e9262d42fc1b4ab46c2bc9b14e09b07f1355322e5bc4993b24e2545c89716a1bc5398206d3045a89b0e29b85d8b50fa4c84c85f0cb42caf85585592e978558579963984c96a1fc8b86f04b8f6838218ae156438579261064d8c114e4e9020872ed2d)))
(br 146
(br 150
(k 5 15 0x29419442cb923626cb287117e2648b1862ac26c9f08b4bc9b951)
(br 62
(k 8 28 0x102478479262941e44acae94b30c9f88110e22c979ad14e2b25a827d072945353b12f67462c5322e2de858aeaa65c89916f0ee14c658931322fcc90c914a4d86512b27e8d85bca50cb204aa95909f88517e5188393f12f1ecb516212e37846d2b107504ae94a2ca564530a5194b908f64434c3983d9161243288117e6489905c9592d4715b4136b695122e32cce8c312e9b86248b95f23629d6510718145cc184fab22ca8da722a6a683baee20e528b295f56c56cbba922ba2e4b7a8622e32849cd317e5545d885286116a594d42c2fc14a7611e1029f9364dd7d)
(k 8 22 0x1061dc4c8b104f85f9023d840b6a28c4190726e29c558d30a32fa5c96a61416a36936136328c904dada1dc9f939282554c894929a528236204b51a61646d0de24c2e8cb1722ac3c84d877294649161723a85a83c86f1075bc1c42d5071742d481256a689314d29c1dccb0b52bc5882e94a2164ac61887236272ad97d1565e4b90a323623c6985f10b54c9397e20e172ae8a525c46c9b15130432854d4d0f21849c8a8a7e52c5789314d32c2bd5d18118618c1693f2c42c49709b1565285a93531a62c328bf15e2c42accb49c4bc5f854cae96a27c8f34c6d08509b304538a52b632c4b865146674648b94dc95)))
(br 92
(br 69
(k 7 26 0x1247d28a1bc9a96327e28ca582d4a4a9a5156f0b7a5e2693916f276be8a4aba6341f59d12b55429434af204e90e9786f29a10c9d90a2aa27c97aca082524ae8bf3225b44489cb3a8b816a4e54b41c5f8af1765e4aaa1608112f25c539551f441c9d112126bc8e212f554428732162aa2d44aa9a24cc10529462da8d95629e224ce985216764e299731a2d4959b10a525e60897a9a5952d)
(br 150
(k 4 8 0x14a9784aca52fa5c56f14d5649a965)
(br 79
(k 6 16 0x274bd93f0a32362ca8392f24ea68b797b1c44ac93aaa29614abda1623c1f49c8c2aaaca828d3f2760fa8d93515e196aaaea08f19649c498a35342907112abc85ec52aaa46c1a8b52b25b43c8acb1a2544085930428cab)
(k 8 26 0x2b62f8ada7629a5297931a05f2565a8a31262944e5652a6ae97d05d94a2d50b051a0e294330b514e24c410a30572145284d27e594530972fc448294a3196304268851261e88587d55432817460946294751672562245297d27e594328bf0be88f2750709d6c41a883ada2b6554a489fa5e48c528fa24e2aa4ea1613a48c57a3608313a29e1bca28572fe2248d92f09a2094111ebc97d0ca41c5f8af041594b690b3042be3e97d10759c9a84ba8617441c4115e52caa8ada4e2aa9588d90b64c5548916710aa7897b1a2fa59c5252b0ce4d49d27e127216498ab102b2897a76a6813a608a50c22e8b6ab62c4859490fa59475137051a0e2fdbf25e5743997134a55c6583789d29218c5586725c2fc24d5d3042741562e946bc8aa8429829381742d037a923044ea9a09aaa875162578558c30fe45d1b5bc95))))
(br 150
(k 2 3 0x15e528c3)
(br 50
(k 4 7 0x12f2c445887112246558af)
(br 182
(k 6 22 0xfa23614622c5349fa365a89f94e2de578499620da17c39956a48839964dca299731a1c55245591b26ea884294b42c564972f21371f55b0c92b6ae8185490fa528c1)
(br 82
(k 5 18 0xa68428c289519252c5d26e34c8b8810811f54913e1963698d13a2c45a8c1)
(br 62
(k 7 27 0x23c8d86189f08f2c49d89912632c33951296a685a90249c3c88b08f25c54caa9364a97535a1625255d12f4dc5248d86712e6443b88b102264658c927416214d524be91e7644c9c13224a86726e6b4ae8cb6144bca704f8bf0ba4dc4389314e32d4916f26e46c23cb512e27cc3162518bb)
(br 58
(k 4 15 0xe22c46089f30c458af1925d44c8bf1762145a859)
(br 44
(k 5 18 0x11b0bf27e25e50d1b3243252b1361bc498a711b2c428d4b05d25c658d31126b4ba8bb)
(br 96
(k 5 18 0x1ec938d31264fc4b81d09326c26cb1123186958498b11dc48c411160cea993a5645f8af)
(k 8 39 0xbb264658a314e23cae8146236504ac93b08253c9590a4c851b421466594311e34c2149f8812460b4b514320e56cc9aee2bc5389b023d5b6049f9620ba32455b0610aaa8975242364fc6995314e26d4920e32c4b8c30b52c43d0f265cc68aa8aa9568582fa2c49795552438ade42c348792e263429028cad9322691b0da4483028dab65049d8af27e25d91047992b295128a0da1922e9372a6ae92a156286049a86aa84110621c9a92f30c33861b0a1122e851a7226c554a72964a86f0fe2bc4b85342049194b19219c25c42d232bc4987f2555532c12a6488726a1bc4b87723c1bca58c32642249f84aa468d8378448710ba4a9a614619257a2e20e544c293709a46c4d96227e23c3d9810e24e44989b186062588da146192838af12e48c8d89b0ce5a89f9164e8618ae92f31a1bc4b822d5532c2059d09d1748d8d32541964e96241c5f8ae96a2ed79))))))))))))
(br 98
(br 146
(br 131
(k 7 20 0xb527e2644d8bf0812bc5e8a30ae94d2e4a50a227ec88579922b42053d0ac94b0da30c408bd34a8b99127a146648a5a9a2d51b0de10f2e454c618c942c938513222048b93f24c4fc9c9415544bc205553224f4a68a99261bcbb8a32362d5330aaa165bcab92f24e4fc618a32c60f48d94116a4f545)
(k 8 26 0xb78bb14154c8b82b8af10658c1e4a32b69b89b8413044fc27c812fc17e608cb65c2d42fcab14c2052f0ab26e878569355342b49b8c126c0daa987b1823b8a09374ac2942d466d35226634c09492562f53f117324d282b53f09fa2e2b9912921865ea822b6968ab0b194a2ac618bf256878418c34dc27a8b92d30415a3d8a50fa1b4a48bd12a2049589b186ac830d352b23042eca555c5044f89a986304aca9a8d84d46d0f63981434bcab2ca878c332e2fc4995927627c970ad09ca36575592865bc378c32be55c9f9371364ac6493b11b4f45594d25e25d4512f2e428a6085a87910a408bd0ee71410287b662aec785fab610a4b83d8972ac21e458499562f42b8c125e1162e9172b42ac5685b0da2ec2885f13e2bc3c8c12942bcc90af25a2f4b908132d0b))
(br 150
(k 8 23 0x22ca28b68995252f0ad43c4b99112f554498959820a195a2664c8734bc95843860a564bd0f196858608a31965653b26e30c29214a8d94529e979631864ac9d9433225549b89327c1323992b0bf4cc2787b10658c6593b29e27c9b8c317a378a594f29a9a8459294fc08b2944994542c3b8991964a4a793f26e28c61935236c28a497f14e2bc568892ea58c5d83c97525e1164c8a7322132b68ad29446cc2a6a2b69f93718615a5e95d1261bd171852aa918282528c12ca2fca295131230d1727624c9f9574f411646cb792926ea987f2b228c43cc119648c378c321645d13)
(br 154
(k 7 20 0x16a2da5293b2a656c9d2ee7344e450d0f22e5149b95a2a656d2f0615554e4a185d16ade89bb5a2a6ab84bd5b26649cab93967456d5d15515e91852d3f4f427e27ecba2e54c8795717660c3989f95627ac093913d09ea2e13a4f87f3aaa090f2942949f96733a514c09a94bc4f52346c27a46cad21e5b445d7915b1c4408b92f44a49e897ab64ecaf92729e5554d)
(br 135
(k 1 0 0x0)
(br 166
(k 6 21 0xb7a9e64427c5553930217cbb8931162529f8b1abe57448c85296838a097627248d491391534f495aae27e5dd330c328a9389485794f2d49189f15a0a42894117a858aba7610729e55c8d89b2561bda10525052f)
(br 158
(k 8 22 0x63ca1891a9e0f65186f12631e4cd6f17652cb292b14549c28cab12916748cc896d29229c6586f0fe54c5d85f29661891a6e2de898322bba364e4839554fc30c3791355c4e4ba94113232cc697731250cbd8af2662eca59572de252a994526eaf8838838a30c12949d1774a44a54309fa86a286353f48c2d5370a795e16a4f93f083654295291822fc4082bb1e0a563cbb05fb1e3d8a4a7231e28d650c9146618b3a468d830d23182594a0a4e19237a2e22625d3b)
(k 8 29 0xad28248c9d99114915a2952925e16aa899508b2be4ec752ba30ab796502ea8253cde9892e2654b292b24e1bc498c327628697939342254408ce8f2116ae89196abc84e86495a46c608975b4675570b503baba2e8529924acba9392b225656456cc92b46849789d49c574568cb48c27449ccb5250b0ab92f2949199512a1d5550ada162464fc948652828d8972f42bc5e97f27e2fcaf87f08119d48c7b1460de45891a2e50442c50d2329624694927282ae85293e24645cad15525257c12e5ea465b48b93f15350493095b4249c6756d1a16bc2b53f0de5045ea5e0bb917194a084cb0a4a46088b9292365444d95710e2885ea865682f9120ae3c8bb9721731e55d05d2044a92b56507)))))))
(br 94
(br 146
(br 131
(k 7 17 0xa082e9721a68b8338de6ac26c34d172628d88b85cab6a282e54108f4bc45d1b5bc1bc2d434d4528260d2f2de3286999212e2a44d8af20414c6954110e26c988c312e43c9395720c2044a88d986194938971929e8574ada5e4f430d6f5345bca593f01945c4294d12e49c2a4c31024981944995e24eaf8698ae16a618bf13e163514939751415949594929a5c8a28af12630c810a595e64869a5e858bb849897292574419725646486f13e46d33)
(br 133
(k 8 22 0x4b8a9a1e1f425cb925e27c4bc24ca284b8af204771562b643c9797e12e5c91e1361025f92f13edd8262af92f2824eca997726634ca58950be2d4578ca55cc90af0c91a11949b39a2ac308793762e4a509314a1c55348f4ac57c23c9d94b17ebb93113e4cc4c5171434bc4c55107362ca085d8bf25e1c44ba8a3722bc5f92f13e15e4bca095167cb908796d55c8b93126649855d5315b3245c94513e45c4b46494a28a979410c455c4b13b49c12c2e8a5534ad064a8a24c2ec8b8ab94a2ee5149723c1e4710792045144f08f17c1cc9f057a8a52d271454bcc1)
(br 149
(k 5 12 0x2b22ee9799315625e5293324e2deaf887a7e27cd093b)
(br 139
(k 8 20 0x1a649cb790f0bb8bb5bc698af4f427c2f0bb91e68ca28b14fc27c30cc115e8d812a9e9820f624e2ec324af15224c58a7a478ca13d186608a70816a44f8936ec182a98a60653053113f236514710530e649c478692260de24c899273041ed310732a4d186085492628a528872ec304379a61261ec9f9625685694327a9a81ecaf1a627cb908781a4c12ecad0be1ec618a51022e48508f08f27c6493f13f21e46c938499a65688108f0d41ecb50d325423c5888615a5484589f1262548510f17cbf0438c88711724c49312a568350d314423c2c43a8a991e5698925e1e48d8810d321c5c84a8e2d48bb9060e64f86098617d37)
(k 8 24 0x2b2a99411135dc19497a7e2dee6a1e4cc52c56cbb94b10244d5324e25e9f95f0de4ccbf09786f2e5972621560b92b45a9169d84790f30c50ca9a6e1971532fc6acab37a9f8bbaa260c938a9ab61729d855856aa62a44094a55c2b52f0a990f2cabe8af2ea54443d9927655c97a622be9989fa6e5353528a0bb2ac30d4146c23c8d8324ad43cc105bd2f26aa18a691b0e26844bd792ca65c98aa60c66084bc25836a6a46d0f30cc19332764d82a68da826a4a696715e4dc9f8a991b4d4a2a7a27e4cc9f)))))
(br 150
(k 7 25 0x26a032aaa9796532212c6097d1261724bd5728227c25ead92b0bb94b5b45d99150c4d91342c4bd4511212f43d3513b53cad0ab93f305310aaaae9184c50f26a2254d08594530549060aae9e82962952f26a4dca893d5b49998916d3045d8a932215a54c9ea826844483a8a528a5b4559a15241f54d24629e98a3614519b2b61f5652928d8ada7a29c9f88d94a48c23c5294b14e574ba949304174918a52d446d8926a24d17)
(br 133
(k 1 0 0x0)
(br 158
(k 8 25 0x91861848d751ec6096f11e22d070972b49f8a2a6e14a25c3993724e4f8b7abe13a498529562a641d57060aae25c988ab94a13a9f86f2de2d49ba262fa46d650be9120e63243792327e13e83850507184538c0a96282589272543e8195452ba1b454c839822245488d9375d42b4bb294d684f8a717d1a6579270c163c5484a95a2ec618b102e92a184ae92732a3d8329020d45149308daead28c797d0a22a87d62420452c56a36b2846c698af24649c9514a27c1f4c92ca2c4b545c12e5bc40a0e27c398ab0c324eab93f14157c988ab982a68ba827c9512e49c6192309a1941947d41ca58a98bb2da53c2554904fa2e5a8baa7e0f6618c10411e432a361925048b8c118619565095182a2869891a4e27c4596f256aa81cc952ac5d4aaa269482465d94b46ca98a9a2630c2ad5f29a53c938a5aae5e535060aae5153b)
(k 7 19 0x2c4be94b14a27cbb9412ea4ec2ad5d1992861869b9452a62ca52a5e0a22962b57d2ce324a094346c46d2926614b1528d84bc3da2e5688b99225eae9a512e49ca795556c156aa94326656c4493125ea682b68da62504af897aaa24c9d94f2864cd5705693750c4fcc321e49c8b97944c46d23)))))
(br 90
(br 146
(br 133
(k 8 26 0x3b85118230c4b8a903b91e2ec568ba26c4c4b79771361b45d8c11942ecab09b1432fc549171821c83e8af1565285489714a1c42e8ab04b4ac618c115e5c8618a51368389786094a49c618529a62ac9f133083860a66b694d25e26419a960f65f8998c61722c8838ba1cca18a694b30c1748508529a95830ca9af6ae85fa2615e4bc2bd2b10c294a99760a54acab12b5140fa618ee40849c9993e22c3a83a95e11e34d070ba30c2628795611654855902294c9)
(br 139
(k 8 29 0x27e41c8d93b0ae8d330c4faa618646d8507d292ac8bb14e16f174524811c4528579511946149da5a0852da52d592a24ec9c9312ba5f83881e84094627c548a71f41f454c2197e0b41495127662c589772de1dc5d9d93826156d2624b45285b4811640e2b68c116220cb79850fa2941b4bb0b218253907195650d3192544528bb17ea2840a6e15f08391356c35843204329830fe2ec538fa20e5284f81505a4c45484f9022bc528da1462ec5789f2b2b78518ba0a528c5d8a717e429721162bc5384287d27c324690da12c8989905d1ec69842aca2ecad034cad1b4c08a1a364e42ca2c53f2ce564c1a9617626889aa22b6ce85687b5742fc5f0ad174694771852953505dc7d144a191b2a666c27c60d5f286514dc8d48ca6dcae9512ce2ce5b553336c48bb87d13e57c6d27607ab282bc5d8a35f44f94a1376dc9c927236514329820f61928395a0ee588d397d4d53d)
(k 8 29 0x1372c64cc8d96f2fa0a588797e9a92b18241d6d2ba10f4bca90ab58d5308f1f44bc43d1b5dc09a12a2f252c9ca3649c979511b4aea6a1f454d072566194512f13e43c4bca929466423c1ec61a0e214218878ba21e9585c94a21e648a9a6a9794526e46c4bc9f07b1944d4ab10f13ebe9020569530b95352f16225e3b8a58ba304408a53528787d0b965cc2897aba4ac0ba4d4c35dc4f93324e21ec195f2faac89f855ab62ec2b5832661869387f162204529971272fd130558a9a366053f14a9e8a1a5a07f2fc29cc115a324418b114627e619331a62a53b)))
(br 131
(k 1 0 0x0)
(br 164
(k 5 15 0x2b297a1643c305172e44c51b2562fad18b11361dc45d3d0a948c46c99)
(k 8 29 0x548951921dc4097d06181329ea963689d176296274c297269496a6a29460a3657c13730c9527655c5c95f44c17545098a1eae8978fa27a43d29135236265230b90a588546c9b94f28a4a45d84e9720da4f55d25a1453511b61446d2314a2ea3e89e982236c8a2e09f1c442899262aa8a1860a5e8582b68dab20e61761b5431435144fd29117544ab9790864cca981b48b8c90f69896707b27c4bcb3a964cc45d4346c29650d17615351174ec13226c578c946d231770d31768d9ad2ca62445c9aaa64ecaba7a2864b84cca88b950c46d3d312594ab88b44c44d5505dca9a860da8d98524e9a89f11b4a443d3b0c9514aa88da7a48cab117262858aa9825688d82ad5322e614b38b6a7630c5892f4fc2e45f8be5745e5230a32953905f92f46c5397f2da4a4b296f2be294609392662629d96727e50c93887a9e26aaa92b159262858aab222163e89a93f51452d3d09548d4d))))
(br 146
(br 82
(br 92
(k 8 36 0x6141166585311e5dc498a910ab68a316231a41c518d350450c671317349988593e2faa993708b6e42087907d10c4e52b0bb46c8985d1562de09f42d854b40da57c899416149393707a27c45c7d4ec9793503e97d2a67349986d41d4d10757408f45c2263292d1ec9f92b23654c2ec7f1560ae438a3266282978af86627c504ad91743c8b20e06f21e4c48992d29a10e55d410a61768b84b91e1ac9990725e2964f9168583f86994b0da4cc83927236378cb18216f21e0fc9a9432a64dc9fafa41c9992e1268b87511e002518bd93e4bc196c58a315655c4b8190da0f8a2a9a21cae92a0c2564518550fe1164bc9f91352c5885d0c4282699430a65dc2c91b18229c658a31762ac9688525e42c3e87a5684fc0550f24e21ecf95a4b43c85687a27cb68a926e574a6887a5eaa841c7d29229c5195d17d27c9d91315646c4785510a5149a92f29a55481)
(br 101
(k 8 24 0x504771565240c9aa6595792928b8b129a4d46494113f2ad3d09ea2e4bc87a5a11e15222ca287722ec285785a27c1e84d102574a68b20a1a1619c458972a64bc8f1763e84f46513e4bc8790b0ee2988b88ba8658ca989726628c5787d10a6a4c886d13e43c8995a0d321e2b8548ca2ca4088bb52276a992f1569b844cad4c424c9790b10e60cb196f26620c2f87910a28c8789f1522bc5895d29a1b43ea0e27e2da4b4564ad1a666cd49531415142dabca7a282c08a2a920b12b469a628b89f9565351b)
(br 88
(k 5 20 0x2194be819504288850da704d484929a4c425c368b22ec3c95d2aa176968a9)
(br 84
(k 5 15 0x10b22e6493728a15628a8d8d34f441c9312e1925182093e1925789e9022143692d)
(br 79
(k 5 18 0x41d1b1411921443584910e1e4428499a61f5172664d44093b0d342c53897)
(br 131
(k 5 14 0x6094622c4bcd31024cc25d530da1ec2e8870ee11e4994d)
(br 141
(k 6 21 0x1394f43c96507a2ac22cbb10a43cb685d8da06545d2d0831bc22c4a90e1763e8568c1146184378991021ec478af12a4d4998ee282ab8609a65349589b)
(k 8 31 0x551450de21c9a85d1364bc308972162bc95029d5706345c2986f1170d65789918f26c978871261824291649c14e45c8f24e15c3589315e022c9742c8f22e2c8871362649526628251823cc989510e5149a95d22cab2b41166489b12e2bd550f212a1743d04d8989132ac4b88512f4d4578b7a2e5683d0f28782640a62ad0b26a4ac9991307743c979911825687922c5195d10a5d84c8c92ba316428bb07a4f43ca9a10f04b982858331061fc2ec990991744385d9532c6a28194c10f644d172ba1e48b29228d2d0c120415322c2892b1061fc9794e1bc42887216204939330f224c2b4c29410f24f44987725c518879763e830456976368a98282608bb15c97a2e9b811e8588329a45cc10f21f406097656ca19852564ec4a93f0f623c648ca4f5451261f4538610f24d48b15e1b44389b14644cd3))))))))
(br 139
(k 8 24 0x254cb28a58c5f88b08b10e32c510da0ee498458319261fc9a963226126478ca1925384384792654d410630651b43f8a7264194b105f92644c9a85d1463d86492f0fe6944c9411629b82fc7b10a07c0a8a915e28c2385d0bf41c1e97207b2fc8386d2c62c46493b2ca2e49f1070ba1dc6497b126282c185ca26378d697d31e27ab786f15f6ac54c6d1314dc3253b0935959109e97e0c64993f06d4dc1b4b914629c4dc9f107324899a61160ee478be9525d8379af02893e11e58ca18a30faa0849aa61fc24d375ec898478ee13e254429b731e5f8b194327a2ec51a361940ea13e282c5875164950a20142993d0fa6b43b8a98ca21434847a26649820cb22658c8b1311764fc5c91b2c6368458ba28c544ac9a607b2e58f13f1443425d823c931cc1e84f14e1945198f3042625d8cb27a514c78b931229ca094b2a52d)
(br 133
(k 8 24 0x1f4730c907523c4287f22c3b84f97e1a4388478da182198ab92f24e41c5798b34c1923d94d12625c9912f2ec23d1310e25a24c5d09989341c4b9522c41bccb07d13e10e458428c21c43d845a5a1b417e43c9786d11e458ea1745897204b9721fc4793125e1bc2e83d9924589b15509332507041132c588795725e1cc870979725d8a98da2fa6584d9822c4650208de2628792f0ba49cab1452de4bcaa8cb2865dc4d90f26619657839a9a4c44b86096244c1b4bf0af15c324458972ac37a50cd09772665445786d2daab81b8ca0f49889f10e12e10c6989f18c55d13141304b90d315323c4b89f13632cb787f1552bc8986489f4cc8792f62c95)
(k 8 28 0x23c5e4b292b3165dcb195f0da282ad956174b78d304fcc91724793126a21c2ac971a62ecb390f0fe898368de27e1fc544b296f2b68798b15e5342b92b2662ec698991921b49309332c21ea993d2de09354c978bb5042592b266398878899721b43898227e13297a0e057d5b262879ab2de4ac44d272664ecab14e15954d2f0fe26c2aca315e0f6698878870fe4ccaf95b1462bccb0cb1725bd070c59650da4f4a68710de3d98227605b44c3781f10e4acb929a37255cb2a1e49c559264a822c10c9354c5d86d2264eca9064aa62ec698934dca289893f2de32ca6a362b215e25c979331a6a986d1562969a93725a4ec9f))))
(k 8 26 0x448a54f4609772b21c40ae5d8cb0d29885f8f62ca58828aad87b282304a58d345c7508b2e434d0f46c9b88d95614a9d95527e10f28248d4344c14314a2645494b27a458879961a4a29411629d91b246ab83055711e1bcac8ab1622e4918bf26215550ca89651621bc9498b2ee56498a1e8581a63793d2662ad1b12e4fc9d8932aa4f8d081bc34ca5266ad93712e43ca1885933554265455b4548a291214323643caaada6088ba7e48d2f08bab609f4bd4b2ba5549b893152224949332264fc43d4330a4eca89234d42942950f26a0d49f92328a46d4d)))))))
(br 95
(br 134
(br 131
(br 133
(br 100
(k 7 22 0x2aaaa5244c4c1254ba84917a25e928aaae22aab58b68fa0f6254ad0aa8ba86d4fc8d5642b48288d5743229f8ad3125749299a24a6284ca462e24c49f89512615caf89f246a9828c9506a2b43aa52146624609772e257492a561462c64f8bd2ea54c9f8ad0da2a543)
(br 149
(k 7 26 0x2f8b103b16227c2a2b5b220fe308469523346455513f22c564a313f15c4fc6509318a4292a0d793f595515fc22c4da5e051ada3341ca7ec78a2aa6116a18a28ac9894fca1849aa61266095e1323044295312626c4f9431a6314938a92fe408254b2a4e214ac9052ba3154d0da96325e5fc9548c2d6568a91460fe428c11450751263fa0a11aac9430966541889f2e45ac578d30da92863c6695d544204aeaa65dca18379b353533)
(k 8 29 0x38a664b693224c5886d09f2f424d250a91645c816f13d5524e48c548bd12e5746986d07b2ba5bc32aea5f47533a624a69c925465854849c9f86f2da495c52665f46989197a3a8ce0f62f5af13f12e49cc107f21404aace28c1186d1664c4430f43a9af0dc8865dc458b117b52c1189f10a4684297a1635d4a285226652ca2b461555ac579590520ecaf86d2a64a497898a462f43a8b311612a9994b1944bc4c53f2a624e998751272a4428a6a4652cc2afe0de1a6a286d0931ec2a47510a5c82e4af07b58cc2a8606d10e258a2b4a54c518a292607a99a4a16224c27ccb2862f4512b42540f64395a6689282c89f254658b91822143909913e214e48592044bc4584fa664fca189508d20a518650f22bcc5)))
(br 145
(k 8 26 0xaba560694ac9e96b2865dca992925e132334be8a18cd5543c9312bc314c908d4145552729c1025443394e415330b19464cc9390a15e14622c3f8cab12564af96b252214a6a5615eb38b112e0a32b53106f4bc5d45544132699859c66a66648a6821aa293830d6f1550f293a864a858c28c2b52724c5bd3125e2a69982c9336244ccc9254248852f23a85349e9925443a94535a5e4ac8792868d815ea2975234514790a35ec8d8b3a6629a829952525c89e97915529a999511595144cd1b133286828cd52422c4a92f1926bc66985262214829450c6524cb)
(br 130
(k 7 22 0x1655253f256304ba8591625dcae860a865c4468c696f2ae5dcb5975286aa83f84da5e4ad4d06f16f2645c8b798258c6695f5141261463d88914d49c3e8633245896316d4ad3304bccd0fe648951625144690e2922569797510e57d792a20e60b24b95d1464bc37899152266938b10815dc1469994d2922a43e9924f84cc50cc34ac85)
(br 151
(br 100
(k 7 30 0xb2859a9a0caba83333656498949043aa62ccac97755454db71a16acc9857af62aa52d2711e10e3592b09626614b4cc7b09657c5392b1bc52c7f2d6296c68578a743c28c5558131a2a493a7e27ea185393f30c0669f8b324a2e6d583f09615c2a4c30e614b314999912be5c4a996b25624aae93161c57ca5b32266ba8574c550c1b5492aab78878af17a0e6378a92aa4cc618b310f27e3aa520522a49f93e1492963794311a554c1)
(k 8 19 0x2ca21aaa2e4668c503ab2e15a5545786d14b4fc628f60d31fc8b0ad29c3185398618629d2b12c0f20e55927cd593317316b2ce4a4b793f554c78568d61a6bd879057ade2b29f98f4ac34c1cca329c5ac6994d1a463c9f2661a631e9f9712965ec668c52d65156d1bc18225c878569a64ad6b0f24a4578a32624cca6b4a08b6541645118a25c25c9f18228c14e4fa4e11a5785184b1fc534d30bd10a32262a5228634c6505547f0d634d9535e4a442827d5515c628ea0de1fcb59af0ea29c4f9551e4095305554cc81))
(k 6 12 0x4ac6992618a28c6992730c30d0f059d3d54cad0c913e54d4913f1496748512b1943f84982103b204bb9631634fd33)))))
(br 135
(k 8 28 0x5380aaa694e6244786d16b55cac97731a574baaca196428659560812346719a2f415eab8972b45346197312e9386156f24ea192d09332244c6195d2924b4a198a0a759462867177194c90ea18625cc585737e5e45d93b0bb2deab94b17b12ecb8204972aeb996b09f186988a98ee1d94fc6599725a5ac25c548671361e45d88b13e1ec630e62d6988a695529622d6f15a538a6a4e2ba5344097550c20412d4330410261aee2ca12c29c9f17669a5e1670c909653a7e49c9888f2ee10a398b29a62b4a190e16227c558a706199634cb19132a625e6091a5f43049312f2b45953b0a490a18227e6592a12a5388731222656860b160ad4fcbb9135d56b0ad1d429a5697a2d6c285ccc131529)
(br 147
(br 151
(br 100
(k 8 22 0x18a2542c9a30fe48c3985394614e6186286292a1dc2c84695e18a5947f0952ac3046d0ea1823e89999a076218f618a554a496552c14668c2c89f2963047b0fa3150b0b315e2ac286a2965264628ca102234bd04c8fe27c24a3d85189f6650b17671428c5588913e538bd6341563f83392342cab8af28618d28ca71236e49995a0bd42c2d89f10e2aca794d0a652c3f89289530c5d8a32864789f81ec8d17621ca6ace1dc5689f1460f6989052ae658568c127e31529)
(k 8 22 0x6545745945cd4518a2ad7f2ae50c2f4568c9a16aa9235aca48b7a9a2466e415f48cad332654598ab30e34c9294d55417c5693119627c2b4a72f64946294d16625848d555bd59056896564c687929a5dc564392ca48d710991661cc538c328648c5953f1a65744946d0ad2bc27da129a3486094927e94891a0a15a9980e67149f2165ec9512931461cbd19a6bcab86511a13e6987f15e48c8115514948ca294b15d3145993129e246a69650cb14eb582e48d352ac82f8961d429d25047a0a1c88299a2463c85cdbb55c27c8296734cbb))
(br 146
(k 8 24 0x2ca2ca5ccc317f0a68934143ca56524568828ca29ad2856afa17f5959705327e534ab97d3245bc5352b31a58d5d4ec14929a9d9812babf96712e50d331332deaa8c8a8a15f15abf92b2ba2fa289631675143c9052ae276b58872aabc88294d0b15bca19555642be4faa22ca5d93109f102564304c91522c45c8648ca159254892a25ac315452aa11e534b187d12a2c45497a21c27c27cc12145ac9705309513e4c8a31d42143e94b28a5d8cd30a29a2f4b19850ce6e4bb98d0ee594a88b90ca5eca494517621466a6212656463452cd315e1957d18a26452cc917a5145652b12b55419c6489317625d332b50b)
(br 58
(k 4 13 0x48c2bc5c86b2b4588d30ad2ec9888720a23c998c3)
(br 97
(k 5 15 0x65865a46594478a1a0a5dc9490b0fa648cd17a34c95885)
(k 8 31 0xcd87e021991246594bba9a086498cd2f62c4951561a55143487d2f448c7710a1b4be9850a21944cc29aa78310fe5c8955544ecb30bd314ad1a74144ec0b342c4c8c50bea69464149f1a11512651329212b0be256a28b942c5fd6527a32aa484f98a176bb95514e292ab85944f8bb53491ad608d48d4309192a6485bc27c93292a69232f24f4998a70f244cb8955156af86490b1f455c9994313e314369852ca56895829c1bca34acb78d32864cc9e97d5343155715a524918b383fa5648cb994928612ad193f2d6648b193d2f25f4b99a3156524b59661265acb94ecc10a1aaa574ca84698a29ed28a69926243155f1675949da5216327e919331760bb2e2624aaa16a28b118d594234ab09895548c4c9491024285953f4a434caa93d1565345393e52c2d6b294510a9d857d4d41469c43856b1227c5d93350c0851dcd396f176266b3a46ab842d7d2aa20482957334cb)))))
(br 151
(br 100
(br 148
(k 4 8 0x5994d2960fe438a914929a1853f08d2ec4fc75)
(br 133
(k 5 16 0x1551750672da5dc991662b53f2ba4c4478b695e494264bb0bb3046594b)
(k 8 21 0x1bc18946182a798115252c4f84aaee29c5245549529a4c83289532c264cd0a78ce0736055519652cad09919a52cc0971092132aa95d17a1d43983395a43827e40a9613f2d6539465cc64d6716d2aa5245553f29e27d3314b2e2cb8409761764ac18a9594e5544f8ab11e21c9b12b2fe53c304b887b28cc097316621caa9596e44fc7715713619a9f8a94c40c14cc7315515a5999713f29d77043a7e4acc359418a619bf13f29c6087314614e5db1a0baa92c0993296514b898d2b24c44cd7f24630495a36056a9a598953325d48d9332aa59ca983d84c8264611ec5698a3042cd7b0bb12cb5862aa6554670b6ae6534b89534c4315870af50c2a4c30c30a934630ec992b286204a32a6146658bb14d4cc1cd7708b144254c12aa53826c2b4608b253895196555230bd0a72366293e0f6132598a31165aca992309917c2584c9860b23f8c108d1cc4f8bb1dd6f)))
(br 145
(k 8 27 0x57d792865c4399312a65742b2bb9765394f29a1d44381729f94d5bd671810951b529e2c52b17a314a99a92ba59cc0af24c4969752b22eacd8305792b257c969755c44394d55c12aaa97f2ee99859cbb2de1ec0119764c98129ab3a7e0ee5782ed4925c59cc1172858a78a31321ec5e8cd09925498b2e1972be15eb79734fcd28469594b4c495d2f61672bd2b16f4c429d710295341ed430af42c59d3306753c5556b033a9e5149592d2620c6bc93f3125645d9530692b24b4a689627eb5aae2664acc52b45bc4584ba164cc518850be30c6699629e1595e56717a4b4a29311675bd1b)
(br 64
(k 8 22 0x2ecc507703129c2bd5706f18c4b90b0aa1b4c104f982698bf9551ec1826288f0c12ac6517f08903d414bb2e22bc5193211b3144cab20ee2e4aa85112e3a8469521f41823b8971a61fc0797b15e2ac4395709f1825ec448af2361fc698852ae5c8c50ca4a861d6d0971943687b15255c3e85d8ea5984c84fc992ec3d99a10a5e85185194e31663cc12d64eca79290a32aeb99b32ee2de4fd430c111e69802a57aaa34c8d88f30c0c359d3f2aeac8b385f42c19c5c8da1320fe5bd572cd2b)
(k 8 25 0x25c4fc53cd3156568988fe1dcaa92b18a46c29cbb02b4a18d355465a7e5c48d8539764ac2f43147913f4b4176bb99d2ea1b54914e2aa5c87227e29e5692b24a23c890dc91a2153156414f2ed970f62acc113b12b5649f99b1a655451aae27eb3825555256a68258cb12b2b460a524cc0ceb982f53f2e25d4a692d20a22caa8853660b2c794665cbb82b9a61a615cc114d14e4f8aa8bb1dc17628c7715559cbf93b4cc25655d3f17627c478892ee22c398d31d42deab93329a414618b113e2f4b30bb16630c698690b99764790e18214e6994f2b214e53ca592531a42cb78ab34a5cd310ee2ee5985390e06aa69332b46f))))
(br 133
(k 7 22 0x246bb8d32ec4f8a199633641448c26cbb0c92be60a861765cace0cb514515630d25946295a2ee28c5686912a62c598c31a61fc50d630bb32d6b056a86c3848cc78b92b2568d32ca524af89f2da61c4085d99659c378c955415a4a8852960972b464b1e4c44489f2c66ac9685f2922e4368bb30e3a89697718217c17d6b276bf8bb8bb86f25a458cb262524bc9650fe5acb38b396b58c8296d1a623c34cbb21c2ce568c111e2e52b)
(br 130
(k 6 22 0x1531561bc699810ce928bb0bb48c5192b1655ac57d8d03930ca29490a713e58c6189715621caba8656448caa96d2b2a88ab91e16b21c2a655aae0ab2ed512465bd1b15712e634304a71255bc969452b25453b)
(br 93
(k 6 21 0xa28608468c6bb87d0fe32c0784d8de182628524c1172126408a71562b8429621d4518be95346d230898cb54cbb88f21c32ccd15323621c5888f15a32c66ad65944f925)
(br 141
(k 3 6 0x5bc6195313d65c3b97d)
(br 67
(k 5 25 0x2fe2ceb1a462a6aa8a68fe116559652b212c37891abe2cc899872b4b58611525b4618c929623c9289f)
(k 8 33 0x42829d4d15215a2a4851fcc785695e15c519770cb15264a4615748cb392b4cc4cc534aa97717a53c95a4661cb38c511ec089f19a52c2a210a514a8977534ad2d66341c88f10228c972261d49282b42b56f5349586114f604a58a919a2ae23c5196b2be604c497518958c684a69570b789519c44ca729a52c2b4970c9315911632fec098959417758cbf95331a685652965f5310a72ae958a5856aaebc8eca9251425c598499451565687935629a4a16f5352309295a2c4d499b12d634e48594a72ea4a45799215a8984aa46132668851566582b49728a0f6ab8ea9d8649252465dc4b9552566182deafa46554a88aca26226c796b0afa8a0855bd55262524b19591232dea696d69cc3853c95808b5bc429972b5a12f62646697327aaa8aa8ae5fc2a4c90ad18cca9591594a44d9491869188f2c6535771772acab8d313e4cd43))))))))))
(br 130
(br 146
(br 92
(k 6 21 0xce9589f14629c4591f1f41d44f88b1366346587124caa89707b09f93e4e4b510e1fc2591b1961bc498ab31a26c810972ec608890ca11642935)
(br 141
(k 7 19 0x75099ada4e4b793e2245bcc50c0a0e23d2b19a12a2c44497d63430d5712b5ac45c5ac7d10a64841d533044fc30d635344fc6548518a5bcb385f182534bb039b0e59cab9491764fca08cd2d68f85d8a99394fcac9562c65652d)
(k 8 26 0x850ab92a4485d93e176608b11522ccb69392561942242542147d16a4ac9c9950c33344bd431af23e9d849a7e11255ade17628c750ab25e3291e03d92a4c8891663045492b1761943d09509592a4e4264bb2ac3e85499a2c45bc4b0292d43a8da1321324f9390cd4fc648953140c52ec4f9591522c56f0ca1d43e89596a25d2d22e15547ca895b2de33413ca09764cc5389b15e30c698608c955cae84fc8141c4988b81ec9719a9fa7607d2045394327e9c8998934ac0fa25cbc8a92b234c4993e18a23cbb0c5334ab84a9924ad6d11f09523e9986489321441ccd13945ca188b97613e9a88ba7622e968e608f15e64864aaa654665351763149684fcc925a554ca92b12e5acab8bb2052f0478a93243687f0cd1cc698a71764d44989512e4e43257d085264588c10ea4b4650588c912aa68b30fe2a43292d097976628af2ba3349c92b2ad53)))
(br 98
(k 8 20 0x24e10246846a7e29ca4851a5a102b684f96615e27e2a92a47c27c5b46344d91a182a68552049694954c3a84396a11611a11a9f96f2da27e2ed2d23e5588722e0e29390712e4c85187a0970b526453aa628ccd0bb93222c448fa16611a5d98124e41c3e93919a3246514d0558a7204ac92312611a8398214eba82cd0725a48c2bd2f26a3884f92e324304555634e4316aea4e28c225491cc2643f84f96a2246184095e1022644f96609f1dcc114614d54cb5a0e27e27e9c9262b63351712f2ae102558930b345c5197625e2f29ca462924e45d8993251b)
(br 150
(k 5 16 0x19611e25e5acab959236608564c14ac5384f94632cc2838a2e5c8b11321324accd)
(br 92
(k 8 24 0x538ce0ce2a8430960e45a82909b0ab9565191b3225b4608a714927c5a8b21242044f8c315612c478cb0f63085a96b2aa34860976096164b10851023884d4952245243d8870e620e13e30c518435344996a49c5349709f1d4918bdaaa2a45ec2d4be87f14629c2d4810e225d4913e19d3905ad494e49193b22e5b48f9965d424808a49c594ac8511216a2a45389f2ec7d2f220e55411b20483a9a654b89592469c89c98f10748d7911b20e564b5aea1942b2a6b3a09541c750a69965d8a68aea0e25c9f05d84b5543790b20e27c5559d2b6086a793f0ab47c3a9170ca6089d94d0b129a9391b6145e44f90727e15d41d4923649842825d2f20e60883996276ac860a2e27c50d270af196b1883a361022d660b2222e41c930c14fc4fc9db0ac689585d9361025588392620e23cae8bb27c304b59771a654c858c32f610cad98f15224ca195955441c8708529c2044992e2662eccb10725427d175b48d)
(br 162
(k 6 27 0xa3246734658a72361dc548182b58ab9272765452315558cad91727e0f44f82a5495b48f8590812725a92a13f15541c9523e45cab8b55648d8389263345d91a132be88526a0ca6494d)
(k 8 26 0x28c458750fe2bc5d89722e24612e8b99a1460de24c4695e6544f90215e398a71662a41c55d12f19255841d3916354cb58bb9814ac46d1f1535fc4ec4587315e5bc134592ac264518c10670b21824f91a2a46444691e5455515518241c4ecb19274e57d08f15619328ca988f0da49c338198e62a6b383fa3e269a906d61419d3b2a23044599215520e54549182ae816a4f88519211a408ab5244b8a9064a9a46c40827c4095154c14a0e2a4992ba126609175b412e2dec697b26a979272ae674554a98812b24d442aba45c8d8bfafabc8a985b46d1021c5491d42fa4e45514620e20e958c92aa25c4f8a719667421ca914d4bc388450d309593941cab88b2468d8a910a5887509728c4ca9209ca36a69230e627c1a8992342364e44c8612aa1d4cea9232481069aa6ae88da2e32a938fa4a81c447b1a32c4b83d2362143a8c935a5f43e8c119a2ec65))))))
(br 102
(br 141
(br 139
(k 8 23 0x59493098acaa294304ab223a892ad648cad0b25242b53d13d1454e4448b6ab615a3d88117a15a548c30ad2cc4297f0755257d03b95a5185059711eb181ac810ad24cb50568b3262398a317a30c2ce569269a8b28578b2468186449461d44c86b27a1b4494af0822f42c84927215e3284a9521263e89293d2b4c904fd650af15aada4a0ae6588d06b2a50f14b1665c49e85910228c919352929685781d9250e24994918a2145184391a24a64820489264bb)
(k 8 24 0x5f45b4ad1310a29924ccca97f2da5c49592a2b42ecb52f2166b58176aba629aa5e25626a694568ab0ca5fcb192b5b4b589fa8a0c34d4a78ad096bc84093547cc299131430cad93f16f2f2a9a1e1351572cc8fa5e968618ad95a5b4b29711763145aa7a27e2f287a4a2fa2f24f4adaa62cc969262de30ca193313f54cbf8a9a1e58cad92f2e2a08a48c930a4f4bf93534e65c569392c656c96a4613915ac08bd2fe57c429572a262cd696b286234ac88914d4c43a89ea8a31507))
(br 85
(k 8 28 0x13324a9f92a23e1c49d92f2b65e4858452b44288d06d14454c6505450b2549594f23e2b44588f22662cb595314e4fc5dcc5a6a11a9d88711355d3112513b25e368a35241c43249515aa2838a5a2624ec92a7a14514e1bd3f14549c4c496a1e14e49c879254d443c0868588b14e4a88d26aa684cd3f4f47b04ca164d48793b23e4aca988510b1ec4d4ad28a144c509e9352a24cca796b10a514a494d1464bd3f19614d4fc3f8bb1022f4a19352924c52725659d2315304fc8b42c9696b1264bcad17a1ccb3)
(br 154
(k 7 18 0xc347c23e5a9852b632c408c95142ee8795b55416715a8794354cc58b31534e4979315e443d2d05953f54c5698b246534ad92d1466148913928630c599231025548789ca7e49ca6afa1532b55113f13f43c8b98a4cc6c53d)
(br 162
(br 133
(k 7 21 0x8712e0c64995a224650ad50c2b4490ad58c2b45709312a4ac9198a53423416a9c9025444284ac8149c4e5632fa0c6988a90aa95e4c5230632b42ba0e018c49ada6d49517a20454856ab62344d8892563299129a9f81c44395a5d83885a98a4c8298c326224c4c8a932c24e52c9793f254658591764b4a3)
(k 8 23 0x64819247a2e448991464e42cc4692517a3892b08b96f2b65444b10e5f49e96325a24aaa8c91ec0de9c963286494204478a732418d5315526c4e44c8850b219c871171ec4fd2b25416f254b1a92494ad93127a24a6492d30c4944e4294ec11212a519921ec3892604494613d4e4989892bccc895aa227293a0e53c2aab7a5e3245d93f25a918aa84e4811c48f88530a5dc6193f13256c27257999322544c48992924b49fa461029293b1262ecc5037a0e2a46196d2a24b49f88ba624f4ac89324a4ec4c86732c1942f48f50448c2cd7d0ae52c9f8cb05a1322289184e5945185988b08a504ac8c90b52825e4aca5e286498399122466589e86f2b2838498f61924c92d08f1264b443a4a12662a2e56848d313024fc4796d24a6454d))
(br 150
(k 5 18 0x45c40854c2f5170ce2b52523c32d7d15353445c549860b523d3b12f1d4958bbaaa1328588b98a1bc918a3)
(br 190
(k 6 20 0x9d82c6918c92762724999529a9e88116532c45d4928247d530bfa0e50caf93f102324ab927554428750c343cae90b)
(br 158
(k 5 19 0x2729183d9924945d89928244c0bb4951711a25cb89392ca32c3388b2c6554c791e2b459d4d1174ed53)
(br 145
(k 2 2 0x2d44cd55)
(br 55
(k 4 13 0x12f116264428ad2c61dc3a88d1262eca0855)
(br 197
(k 4 12 0xaaa5e2eca794127624c8f9392da52553)
(k 8 26 0x7b21e4ac56a0e09c8399761ec42a2e2564cd0729a63c4d843d1730d2519611e5688b91f26663ca89491862b4a093f3149882052514e2cc64892a0e524988ad11eaa8ac8ac88b0ea5ec9993915a6e4c08959392d415e929928382bc64a0e30cc6b0e192988a693354421d1f087ab28b94f4bc694b690b4ed530bb0b332487a260648b517626c4bc812161025e88b90f23ca6a4a08545d9510f30c3143b97b25650cbb96723e4e4a69635544694154c45d130294ed6b023d410ad0c923d1710f2a20f4b68715243a84fc9d9432624cc9594d494b5117314a788d19655485aa628c930af2c65042bc4c5172ee42cca98111758ca788ba26102b68958c964465885aaa2341928ba765055357443c1922ca5693945c9992b0ce42c8785390f2b624c9590b61c8980b55956d2aa878a72629f8b293f282b1843c5da2e47c9f9ad0e24c45693325619d77043a0e2b44511319242d3b54c65)))))))))))
(br 98
(br 141
(br 131
(k 6 17 0x11704593e28c578c58852b4b78731294f44f4c316d43c9311727a4085058f4e40b315ac0a7a24a4f99215a494b191f2665bc618792ca4e45056d1926a4a687156454ca28b32e655cb39a30ad214ac97f2f22f523)
(k 8 29 0x2824489f8a1a6a5e5811351262ecb314d69443d4b14d5bc2ad4f1494bc4bd5b13f4ac30c9799321e4945149792527aa6821d3f27a56c3992d0afb268f92f040ada514a59132864fc879532f26e4c28ab4e53509faae448a361c1165d98223e26a3052d35e30c9494b286604b19452562524d5a105da5ec888915b55c5154f05d5a71462f4ab96f28653ca59a55b45699131a58d4d15f6142da9aa7e15b534a499215abc86195326a9e89a92633654d0f13f23e3252559c5149fa461af2ae504b68650af204d291a1463e844aea146d189e96a27a5984087d3269182354b5943044d09f88113e9c8c328656cd09632b248c7b18d214324bd04d4d44f42353921e3246d16d12364448d8519b4f456d4134a076648b6a725685982f92630c5e83d9021e42ccc90ad2242daadab215a609634942b40b2bf98248c9a8c68a9ace48c1657f0ad1f4518490c2ad8c30931ec24d0f4b517))
(br 85
(k 7 26 0x16705dc8b11a27cad1022649c8c154c5bd872761ec4b425a3da26538af26618244d8b056a1e4bd2915b2521ec9f95f276939450368ce4b45e84595a224ad85708b1763b892a1e2fe4983790e63c648af42c4fd3d0bd15b514b594f1262864e53f0774b46088d27a4d4a31530ad1b46092726614343d6f25625a6195f096a1e9d8a30f64f4a2aae08b44cab92b0a318256d4548c1fc4cc3694d17a4d44a88722c3b8958f21ccb3)
(br 137
(k 6 17 0xbb3044ed2503d9662144c9712c68baa63244d4469652ba554968bd2b45184949693954c4289c95a28c5e8924cc4f5271431cc494a18c915a4a4b58a32aeb78494949264fd0f)
(br 148
(k 8 30 0x38e57ade95891ac619c58c9f29e20e8f8aaa4e17c1665d44fa0e19c8f88b324a494b2762ec0ad27e458851865ac4aa0e15aa691713e2865d83ca5e56420e48cad31220eb594329a3888b99215e5348116d2c625c4092f2f445d4b10b22e4bd2712b25e61440b3a20e6443895547c3326248f99d29a389592962ecc2838a166080a6499461463252f2462048fa9216f4acb1a7aa28a18b695512e50c8fa5e29ca7a5a0712b5350c12924d50f13d27e28a24654cb52e6564afa0e20ed299d0a7b1eb68c2a161234f4c299d29a5b4a7aaa4ec55460a5e29a8f84116d4d47654121e32539)
(br 154
(k 5 16 0x15d29a4b4a289c9792a21b44f8892aa494a695a286c292326656c9e8a3)
(br 57
(k 7 25 0x4b07215b22ca192508fab2978a71465b4b592714d0ea4a8269661261ea8a4cc64c9591f29655ca295f0de19d3d09ea5649ca995530c1f43c93d12f2348109195a594a692f07263c4096d27a9c86194143c5b427d4124664a0e2f49693b)
(br 81
(k 1 0 0x0)
(br 162
(br 100
(k 1 1 0xad)
(br 94
(k 6 22 0x8b89f92f2d64f49182465683d11217c651ecc89411868381ecad49c4a89b0f2494a68671550ca5985692e12e2b89f)
(br 146
(k 4 10 0x1672ed1712f5349386710a4e4ae93d)
(br 30
(k 3 4 0xa717650c99)
(br 166
(k 4 10 0x1643893b0fe4bc8d0f22ec4c92d)
(k 8 32 0x20e2145d93918626c4a89f28657460856cad2fe2d4538891364ac4f848cac8810f2458a5aba1164f857b3a225070408a72da27d172ec41d910578972ce17c449912720cab68b513619cab89f2ba67507176304a7aaa2ce45d4909f49c41c56a3e25627c5702b4c145ca488916a1e49586710a17c4f8ee15e4a89c98646820e057a0e9193b1232b28591649c288630ee4bc8f86f2b43c881112329910be5240c44098226c4f89510a5747508591723e5ac9d91a4bc108458b20963d92d0ce39a60853b2a0742689b2922cc3c8151391395b43399d2762ec8584115d5245b5650c2408409072240af2b48d0f215c6182d25a1344d87b32227ca48c12ba3a88512459415a8b8811d44689b10e19c2348b8ad2b65d92b14e25e3b84698227229c468c355c12e21cad41c17656a4e0932cc1687715c4a8979172ca4f87f2642ec694ad0d295ad995532a2543392b18627c2b53b25a47d3d))))))
(k 7 25 0x1824b86742c438c30b51f459859427c5a87d10e1fc53932134a7a5a8b9330971ec0ec268c210b25e3ea0e20e45c6d10b23449487a7609b1b48512f2f445c978b328625c878591122ecaa94f5740e21e46d09a2657913f1769e8838c148c674a792f21e53539)))))))))
(br 94
(br 146
(br 135
(k 8 19 0x8b88b9722aca4843a165bc93854535322564a4a9a4ac4d410a8226a3982acacafa6dc329174c46dca9a5e0f6224939352160d43e88115217c8b9921415f40e4558932b2595532de0ae9785ca2e12e858a98bba2e2825c96f22649c4bab61352e4b794d25e9891e15608927c2a64295665c8b8b94d4ad8a9a5e42c0c56f2b21532ac858d315e4b4398a91354bc4b51708b9264b8ca568498c32f247c56c8141c12e2bd1f11756c23d9724e4c45388ba1619c23c85ade2162e4810892ac3689626a0a92b44fa2e1dccb8498f630c3382ca9fa2e2b89899330e52cada3e2b6838458775bd1b)
(br 100
(k 7 29 0x4bc01f23c499668588b2bc5389f07258c318a927a14ca195712a4fc23c5492745c45c8522622655849d0b19c42c83a660ea22641c952922bc2685f0f625e55935136518858fa28a15e52c9987b2de2ac97ab639852c49a2e6941eca92665345051f2de41d1b)
(k 8 28 0x2e45dc568968ad86b14e24ccd879514368de2fa1c856a6a27e26a698af11e49ca58ca2fe25abeb522b617d2b4adac6b2824cad95a2142b55954d1727a4cc2fa54c69a2e49c9e93344c41c1175144d44b27a5ac5cafa569131896dc938c329a8f830d0724e2e45152f25a0f4a89330e65344faaa24e2e481049a0e2bce29a904212c3983d29a58c9d88395ab782fe4983949cb795308f1668f89b1275dc4285713320419555452c40853514c79170ae5fc5c8ea12e24cad0724cd0725e8588f89f10250c9983aa5e684204b1ab221656847c9f2e43993b26a3388f9572765fc4084b2ce0f4ae84315249c3c92f15e1cc3395628209e15a4d58733e41cab8c0a7e10ed294b1312bc2a59b45cd596f1564f4618672662ce8f89aa9a2051b0b188595e34cd593329617249a0e102978a70de25e9f93b0e62ac9e95714546d2b)))
(br 150
(k 7 24 0xad02595a27e15a978791029a8f611411b56c3b8870ce3d88113623c6512f28c13f50c7b1021c444d1b1f42b4890be0aa9292764bd4326a514c88452b25688123e45c9725608d91625c478935b48596617244d2314511746d310154ad5554d021e3aa3625d752862049192b5241f4b514525e2045a91b62446d3d)
(br 149
(k 5 16 0xc21891552b464a0e534a5a525045048f0ee1cc5595714547c9d927)
(br 164
(k 2 2 0x53563)
(br 74
(k 7 26 0x1515348d8a308398158cb89551929e8afb2232643c56a6212e5c8c88c921e4fca2a82065262554588890ee21cae94d146568ab1721cc4b95729e1d493a4611b4c453a5e2869d88d90f06995a25c9da7a8988795325ebc8324850e2172a18a711b17950cad25215a54c8da7a14b2b50723e8b90b)
(k 8 29 0x2acbc95a0d4dc881252252328790cc95a43d2f2e269443cc90ad0e25d4c09290f24fc5f48f94d15255d311928d85b4b1a369ea6a64427a52ca79332a230c4b93b252a19172de55c8f9a532a2e4ae9912f243d1309f27a5a846c8995a2a645d312ae4f4c895d29a5e5651290575432f24bc949412a2568d2b8a5d51724e2da4fcb796729e3244b93b24e29c338b52ae4a4b89634f45f4d297253425e4c5352ae4ecbb93f29a5644096f29649cc88a712e5e51f51446c7d14b15e534989571974bc919331334f4ba87d252515552160578a35149487d32a0d4a68b548c48c4989f06a1f4ab9a916a46d1728220507))))))
(br 90
(br 146
(br 162
(k 6 20 0x5dcb192d2864ec2192f42cab95a4fc0c12b49895d3368595b2ee8b8858935341349b17b21422e41c4d05452d1b10222e41cbc93f1369e91f)
(br 141
(k 6 18 0x15912650c9f89f162544bf9351364f42c69a8b18fa684c493313566c4fc83902564968c15b42728b9861764fcc3a3e18627e4c4595351a60fa618af15158c9c8b145c6092d20e878ac9572f661c59d635348992b)
(br 92
(k 7 22 0x5193e43c5d93545c5ec49a4e26c8986714e22e2048707b2140e83d13513e0d24995a11613e12c1f4932b427cbb06d0fa4086715e22e42c8f25c43c43c2551721c23c4b10c1b43e8be2720fa25489a1e5543384a95a27c1c845c9f0ce36887a5e60827c7d2f60da258432560da8784995a5bd0708f12a12e4f84fa9a2728995525608520410c9341cc3)
(k 8 24 0x1c49f0ee44c308a715e0e24c9552562a49c83697614b1f55d0c316619c8f92a13e1ec851171764bc4fc9f25623e10ebb8c31775b445d3f2c644d0f07110f1f50723c41c95883a1e5f40e252c9f15b43c5d93145c730812ee44d3d10b10b43c4c88509a0846183b87a63c39931276a688792f08141c9f818c25cc343c9c8bb2561863b89f09f2569393f16b29a83893a2625ec791e24e4fd3b10b02046d42caa89f23cb3840a0e2ec5395727ebe93d5bc10b264a696f2fa3042887d23c938a690e568858838d32264cc458bb2ce25c5395710209515a2ed6521656c25a4795d0ad50c9ca1e27283a2e4f5531a50da2ecab93d49c41c87a9a49852c5385688f0ee29d1f102574ac94322615a32847aca8793d2622969d8b32664bd35))))
(br 131
(k 1 0 0x0)
(br 139
(k 7 23 0x4b44bc2ec4f98b2ea2648d81ed4358d350a3204a990f56c8591323e2364b442846c5148d8969a88dafa1321680548d8bb1661dc91a6adc85c90a09c4988d2a65690b23e98852d1b1f446d4904f95d4c45890b23e58ca59821670b695a9a99136a514c48a31822043e8a75c53d11f4e402912604b5b49f2b413e25cad1c42b4a325a43c91a6a5749787d29230529)
(k 8 30 0xad016347d5f2962bea197215c5dada55d1b14e0ce0f656c872ae6045189714e50ca7a5e25ebb81396615aae8878b885c9292b646c4ca1e53d2f1866152d0a79792b49c87d2de56c8d8b326657cab92b24c0bb12f21e264a196527e569632fa30c4fa3628d350ad25c5395d2aa2343ea620b318625cbb8a32ba9aa2604f95d43c979354b4549291662548f94d2725e4b3a7611f59c47c96a5e30c468932b2a282584b8a90ad27c2b97247d0b0bb25e13e25825a1655c5489952447ca483044991b07a5c8872961cc548a72ca5741a98943c3a8bb2562369c87722618211a9795126657c25d0b2561d40e8510be2cc1e9395544297928a264810c3a3e25c5397727650c9ca7a26a23612e8592b2e49893d48c4bd27))))
(br 150
(br 139
(k 8 27 0x3122a65b4d99450898dead96714658d8d2ae2c42298f2b29292f03791f494a99590b93045f57512c17292892aca658195254f428a988b929e56cce8a593f2ea262a289f99662cac8549725f56d2ae0de12cc11456145153d1515c56b1252622d6b29a115763c979591312daa785995225e5041d57528a096b18a916d5c49eab68d85f4c49a149430a3a9515b41d4452e24f446b5202a8e63784986f19425cb691a12522c8984d2d6574548ae91e15c7504bb421b5850652c41169897725e0da929721260de9288d8e22c41a81fc6f15232849a265988daea15223d0b5fc46c23626a964ecae94512f53cbf9632269a8b693127e2a44b8b943c4bc8d97f16d614bb94b08a305290a2a361d523)
(k 7 25 0x25c9992b1965f4ac96514e5049d96b08b2765dd0f13b55c43c8588f296929262a425d2f097a7e13ea68de0258ab4bc9291342c9d89792e55ca997d25653c4996612f5dc4957d13e54cc38948b925c5395721e8f8979772865353506095713e19d2f21e2ac94987126224a094d30a8d89d8ab09654ca295714e0e25946597513e52c878a71665542ad254fca791b4c411a2a64584f0e64d49494f2ae29d5548c47d3d))
(br 100
(k 8 26 0x2c68b85fcb996d26a564ada8250d531074e415ea9a7a15e3b88daca4ac5d442a7e4cc46d1f117236898225350e62645187f1664e4ae95617543c83ade1435dc6950722628c9996742c2fa4ccab49c44c558538ce1cd3b08f07322c998a32162aebb93b24e2ad2f060834ab64fc4596b2a627cdc91f2da8b8ab91f2de20856d574c45dc6515156455d2f0654ec3d8ab04799145c0c627c4289523d271568594d5142bca290710e1d44c4838e643c9794110b17d41c412262162188990b5949a84f87b46ca9)
(br 133
(k 8 26 0x93193564318cb2864bc21c4996341c988ac94325e3b8451822a449c5bcaf1535648f98f13e2b233860ada4ac2cd2f116126518d30af43c49c5bc6d10e8384c94512a4b91e15e24c608a312e11724c9d92b25e2c41d43686517622487a825343f916282548ac93e5c8598b28bb10a1fc24c9709918c25d1f182114650256443690f1ad1262e4879070da21c21c511625342299122c4fb4206551403e0ca439772ccb191f2bc11e498fe304428578de43c254d30971322249886328658c2294d1825d8a308b9660a814c8b9262883a9532a422ea990712e34c548da17624cb10af0af24c5d8d31465c86990f146144b193e16520e4786d17225423ca906f2de9784aa1e2728b95d5656b04c8ca5f4288a31826444f87a12a2644591f17643cab)
(br 170
(k 6 19 0x5f42e45592f162504ba95f12f2ec4c93354c4bc41c8f91303e2ac4b93354c2ac5312757c951071354bc8f153282598af8de226b78a091f2ee5f437a8a2a42622e5351664ccaf86f2de5149f)
(br 160
(k 8 30 0x56d17059ada55c578acaa6bc9d932222ebb8ad97750c2fe8b91227ecd92b0a895b54cc694d0a9926b68a943c2a68b93915322eac86f27c1c92f68b8a328643ca9a36564539672ae6449e94d2ee4ac9fac615926aa89430c695e6dc5890745c116cc8de57c9580857b0868d97214d16d4fc3b92b17650c9c9261bc27a55c698a92c683a36b585f56d2a65acac90f47c0a58124e17522e55c8f93d54d1306723e13257c3d91630428c958de2ee5992713e5588dade22655c8f97927a4ac578d32c62a4b79272d627d3b11710e4ed2f00932cc6f17d5642915b5ec4284992e27c27caca3e35a6089c8dcb1a66c7745c56551099114a692f2d60de67caf9b308a5344f92b24e214a896b2ee6bc8f8b991f4bd071565bd45)
(br 151
(k 5 14 0x872b65943996f16250ca68b926a258ab13e1451946f)
(br 166
(k 5 13 0x11f21e21e57cab20e2c69986f3125649396f28a2e57d)
(br 181
(k 7 22 0x8f82a6499630fe148cd89f21e5947723e1265c8498a28ee2e44f90e0692e4a99a5182bd8b145c5f45ecd78851522ec4c9573361dc0a2b695321c2bc7b17d58c58a2e47d1b0318498a724ea58634931cc46c198730b458d1f08a4d427c5d87b15e5ca2e4ac588962a68989cab21462cc49a7611f08543c93afa564c88c11765596f)
(k 8 24 0x9f21e09345c651322c4289332762cc4793d5f4272262a1844a960ee5da2e1432728bab21766082acacb4a58a3611726a2eca193311357cbc91f0ab1bc478b315243c4f81bc579a91466ccba94b2ae8b99b2268d93d5f4c4a7e06509c9791bcc488f9570f625afa0511bd3b06506f2f6beb422c64e424c9f1dc28d9b45c228ab5146956f0a28d31175b49317b29cb78a2ace58c5f55931e0c134a49aae5dc50c16d5f4dc95b24d3f43c9593327621e1768b84b36663c4c825c932e445d5923689813e46d7d4d51f0ad91f4d45d88d87a64499956a9822eafafa43c57c4c9131ec8f854a7611457cb10b93224f81263299145caf2665bd270a597b35e6941ea8a594a88a327a5dcc88599631bc988499a61269f8a595b28a4f4565533362a4428b146d07)))))))))))))))
(br 105
(br 131
(br 130
(k 8 27 0xb30a9833a728585d0ea1b4b8857ac61bc9586593a2725a847992192538a29363049530a5e415257499875256b6963494204a288d16a5e48f92b62c14e15e92945254930112be93a4ac4687128a20c3394e1242b98613630d1b0b1a4a47cbc88d31a192b68b193a514b8a2e065294b59652b26a4da8b50fa0deae8bcb3a5f45989512f524234aca2e31ac88b2b0a0af24d6d07f58c4cc5d4a4a722da9585a95e5e45b48d09a1392a4be8b36350b14f27e4bc8f92b15b29a0fa8591f11a478a709a618c292f22e0e2cf8498fa2925a8c2b220f42696b1392542e93a5c81ec25565324254b112b5e44195b097304ac8b9053a7e4bc2587b0ba1c43e89729e2c4a2829c954ac338751725e43698654419218c2585490e1dc5796630d0b023d4d26642d2b09b3044b91a2664bccb13f133256858b358d0d)
(br 134
(br 133
(k 7 23 0xb117a28c2e88f0959452f481182274c796311a11a2c84698628a254cb0a291e4982964a84a8f6304248831022243b87f2564ccb33241555f4b29594fcd18732ee5745f54d09552c555a513f2f4554b2a520de58d6714f296998648b94ac564b105ca7e0ca65b0a0af2545c8b12962cc289851652f464a620979964b92b15e1d4458c114b24e5e851166a28478498c92bca29630da192c58b1494ad)
(k 8 25 0xc30878a790f10ea99264cca193f15e186554a90c31ec3c92a13310ea98493921fcc985d166624388ea14e554451811923289fa4e2aa4b8aab0a0fe11e568ba8ad2b62344e84b0da2041bc274872542bc7f1251142b4553242cc1b52515c23c192d295e15c2b49d0951e45888b102304468ca152ca847a8a2d60de5945493f2521fc9991a4b8468a318c2bc1c452c5493625cac95b0725e88b0ae18c5887f0430c923c4b87b043564b3087192258a690211e6090f5542bc1bd0f08112a649962ee95821ca916612c388b118218231847a5619c5c8b8a8a15c458ad29c04e896564ce98329c9528a2a4bc96724a56c5c86d17a1363a89730d2f))
(br 78
(k 1 1 0xc3)
(br 158
(k 6 29 0x59c17d635532be2c4b294132a67cc08bd494bb94f1392d660cc79950f2234a096529e4b8a9b520cacda2e2829485e91e2046342f51726e22ed49393240ce20c65a2e2343892921c2f54d04aa52aa9712c64ac2f4c3)
(br 141
(k 4 10 0x2da595170934e4c088f1861dc5e94d)
(br 97
(k 3 5 0x43cb90bd23c53917)
(br 133
(k 7 23 0x56a7222cac953514166568890da254af0fa304b18b112e21c11e15a8f94a07d4e48f86d2d65a9724cc2bca986f4ac45c59d272b61729586f2a21dca49332bac780ca504af95ab18b114524c5997a1664ad2f0af04995a4e45295f0fe5c85f23e19c37afe11e5142951f0de21c58852b2aaa82cc8f3242a4254af14515a24c999063242b8770fe57ccb)
(k 8 26 0x54c2cc23c448731469b8991822a48f98d0ee25c7d0da0af4bcad0af62c25e56a8a0c6aa658cce8b3504b90a29a52b46f097aa618cd399926656c3d91f12f514c598124e1dc4b86f2c64ac4183d83043888b1125752f514ab9630ee62cad0a2a824acb188323e5c97a26e32a9fafa021d2f324c598f366514b191f54cb58772b22829b86f2faaf84bc9915e6a4cd97f0a92e42c4b5966132b1847c5787f1822cd5314e0b9174bc86d504b295d2f6528528cb6442bc790930af2b4b5025cb58b132228d632b4bd02947d4e48713710e64a2e0c926c3798f2ba2bcc096b31658c9395928a5f54d))))))))
(br 135
(br 134
(k 7 15 0x29a4f8a712713f2bc224a707527c5946726e9781b4ad1622ec3b8752364945789f24c56cb293729e614a195524a24c8712508f4fcc30cb2860a494e5dc6f4bc3b9270ad27c4389ba365444bcc34c430c4f84a92929c3b87f2a6494c1)
(k 8 23 0x44d1b139274ce9852860b3af247cad33a368bc912236969512ba42c16a4b485a7e97825acc9395554d12f13545c5d89793626a618a509aa361768b95d5949d95524e25ea688da3e42c9ca620ee4dd5b09791e26d491352aa6582e4295310be30d2d1025244a94e17a204c109f0ad13e13127e5b4ad1129b85a97221d171575f44785c8bd25e1ec4589b132614438c111e46c4dcb55e4056a7e62cab92714e4bcae8892bd1757c1824f91726a254b29392c629cc195d14aa98a9a9a13554d1f09f0f649c3b98b2fa24c8d8d4aa6ad85c81764787126c3396722e1ec5889524e1cc548af2f4c309391e22c3f86730e59c8b8652621dc22e938872bd0b494534438339811525748b9372b629ace9890e2b685694e49c5b53911b5242e4cb0a730529))
(br 137
(k 5 26 0x2724b817d25458a4a5c9752d6574af8bd1661dca79432da4f4ad0ad4dc494b51924a5172aa4344791b)
(br 139
(br 83
(k 7 27 0x7326e264578a92b44f92f4b40e625c9395f0d232c9795a2bc588978de21c5a89f0e230c0950fe4bd7b1ccca8bb0ee20c96824c731c43c8990c31163e852865124324893041125683e86922c3c8710ba26457052aa613e658a91621dc388952cc2945892f1761e4618870ba5ca4a12f0d62c4b188913e2d49895a468659352742b45c946172408c28a31824e41dd254142d529)
(br 87
(k 7 20 0x4984a8b925a24c44882ae25186d105264bb8929761126488d13d27e2a43d8810da4d4b68591854b4a78b92621dc3897111a6585197a1454f44c4b68b687b13e658930bb2f43a93f1722ee97a5a27a6484a53550c2865daf227a4a849c9fa6a5a8d5ac61669c8cb8c909512e2f42644a966225450596a49f8324a527e2ec328832d64bc548950bb24d370b51763251b1372ca6345951b59c4b4b9494ad)
(br 67
(k 5 14 0x5a865a361c4a79050f61cc27c9511a1949489d17a0a34e4b9)
(br 86
(br 92
(k 6 21 0x135092b3e5e4ac9292d65449b94f1432f485a7e20cc287f052a7e2c4b393727220cb59432ee4bca790b254d285f52509e174ae87f2864dca79820ac92728624d7d2d623e1bcab9351625453f49497a6264462c8d)
(k 8 25 0x13a8f88d25e4ec3892712a0a52545e8e61fca7815dc30dfa4a5285a89650c4989faf608d8b1494a52ee53c2b2928a528660c8f88911a2d4a789625a9e92730446c9299611f294295351262344b52f31a50c9e96b2f44c4a19390ea2546593a29e23e58c1b92715c3980f13a64852c9787516223eb389d1cc3258509224a2b89327249c9f8cb14653d0b27c4fc47c548634dc4a88d24e0fc4b45e88d1665ac4e8e61fca78ba0731624f85713a13e9690b0d62728f84f1763b812d19224c8f8e62cc5193e29465a8a2fa9a9272ee13e5e93f29e2ec3b83994f46c6f10b14513f2b21965293754c9c89fa765c44b57709e4d51f13724c50d4f13a1594943989d4bc2cc7f0598c15145e94f27a32c9c8a28e62c4469350da378ca25a14b4b58d09ea5a4f84a9922ea8f8b68fe49c5a9372c64e529))
(k 6 16 0x24a20a6592e528a319212a40865a6e28a27c9e9351725e8829324a44e45d84aa0a8d8304b923432c4c93109c91b2cc9f2e25b49a8c927a4e89a96a09f2f427d0511a25477)))))
(br 141
(k 8 27 0x15a97b062726a42b52f25a2e4a4a6e13527cb51772ce868b3a0a4aca7860ca51462eccb8c1060c9890d2bd2f5dca1941302cd815a8f9252864c4cb93919c5c98f28252c7b09cb064782f51f12c3185d9811924acbc93920ab593d05354926a4f49290d17265c9c94126223c6754c5ec9bb0e25e15286a7e26a6184a856a5e32cc295b18261caf88f27e9489a8ad0de12c408c30ad4a4828ee06f43464852a0a2a4b59530f64c44c5352824dc9e9250eeab893)
(br 150
(k 7 25 0xb99774348f82f4b3196859930bd5345a8994bc2b65790d49427cc114d2b6a184ba7604c8bd276514948a72e22952f10542caf16a304519254fc4148306725e24a1255650d23e1532aa4950b282ab8ac94559caf14e5aca19351265693104f8a52b49889b31e4d453b0a05d2b47727a08f28a6145195716a294a68991964d43b9312d624c6193f2bd4f10b4ac56537)
(br 143
(k 6 24 0x5254d2544bcb90ba1b427c7d31619258cc2a7630c27cc14145e8a6afa4c49c8ad024ead96317a5692f0ae4c449c9f0bd65c27c5e8ee31aa6a8a2fa1dd670da1f4828a717220a61a4a4a49b93d)
(br 97
(k 6 33 0x2045345789795f1065ac1793f292104299730a2869310a74943047726e28a9e92926a25c9ca4e2a43e8990f61b43a94f16a2f44d90b)
(br 90
(k 5 16 0x139494959432925543e88129e2f49a824c85a4e5f4328c11362b4b92a64a49e937)
(br 75
(k 6 28 0x25e09d2bc07b1bcbd0ba12a24e6589b17615c458bd0ea50c3d86b234319532b45885790221c494932d628c60a1a28a9c9350a708692f2bca799626d050af4f42bd37)
(k 8 33 0xa693f2622f5451590bd21c588ad13e2744a8a9286192252b384a90e2b2398a919c21ccb0a956c4ac5694e8684e83394eb5818d56cab9a12ee6bc9fa164aca68930ea4ec4089d286614a78c111aa2949252053c9895a3d9852ee4ec2b54d0f24fc378931022545395e09d95a579121b42b4b112f13b27cc10bd14e5d82243d99232c324c127429c8705ea5e2ec9585ea1604f9923395a29c288a91966143e89d12b3042556b162598494978831621dca729e1ec5d94311a32d0543449428d2b1255543e86711a32c5d825ea290b29a1b4928952aa869412b460972938bb80ba574999492aa5945894129a4ac5187b2cc5499531e18c3e86d17a92a4e1fc9f84a92527c9494a1432d65353b2aa1953d1451264ec92a6a09b1128696b26a19c5284f93253c55cad2ce56c95aa613112556caf2ae18cb5897a760ee608adaa64fd37)))))))))))
(br 101
(br 131
(br 130
(k 8 21 0x1464cd39037a721551bc58a460de20d1715368cb58869865784187a0fe29e4190a24eaf8608c529c2c454d3914e30c8b8b224e2751f08b4bc10e5343f93719a2749295915e9ca962b215e8b8c512610e61a3614606f20c5888694542caf2be09548c7f09c95ea988b037a46504b590b2a64b94b23eb18a58aa8a995e40842d594cc4cc458af63c16497a4e21ac68598da18a8d82825cab20e2409392aa29c1b499604548b108121421a578a914e4e82055323e2a43e9270b942c428b198613aa29175f45543e8aaa1a2e4629170da4984583f8de3185188518252c269872162828b92f06b2824b84cca34dc46c628da067266a092f0b925c8b149046504af0628da3d89b8c149c1e4c194904d2244293a12a5394a4f8a5830c93a1a1b45487d2669b84393727429c891172be5357d14a10ea98869372fa2a44c9512aa224295252bc13a998c309d2bd4907f2be2bd1b051a929c851925214c9)
(br 134
(br 133
(k 7 22 0x6e413e24d452c654cad15e32655425c8d15e30d3f246534a48b19b94cc24e4698a0654fc4a8c532415ec68998de418568950ad20c49b46102668164ad09524c518c51021e42b49f1324389d08d25e4fc5986729230c4089309d3244fd4d2be2182bd5512657c9f9850f24bc518cd24a27cb10930c527c85)
(k 8 28 0xb3192314618a315e14e5ecb786f2e65fcc796d11625ca98af55458d8306089f14957c588732ce618b912e27e6297303924ccd98f06760c3d8ad0ee22c3f95b15e87864a6619412c28cc914b1cc618ac892b522deb386498624a25837a665785cd551822144e8630c52cc568bd98666cbf99f49c52c5bcac8a90fa6484313a346258852043725685187f0e6648519862c8a58b3adeb886487313a2f89f82cd3f21d6b1730b3634bf8850a914c5e5710b228c6181d0be4b82b55922c5545888b133264cd0a49552be60ca69672e62c45c8af30c3f95b29687a5e10f27c49cc320c25e46cad12f49c2344083795321c2a44a96230c3c95e11a6282c646c872b43c95357c25e2558d3241925788d90e4cca4b460ad1fc21caf26668c6192e0fe21ca993323619c6185f21523))
(br 135
(k 4 7 0x2c62f62bcc311627494973)
(br 148
(k 6 17 0xb19370650b92344ea720a0a8ae6a7e69458caab221554f44f0f227e47c3d056a7ed189c9920c92bc73030d3d2a28f85949c0f2c295d21421457d392de8d933)
(br 102
(k 8 36 0x47c4cc3789ca46234554892bc4c8a324e52ca493118f2742351b26e19520d3d27e2c4af854ca288d2bc216a294f13a4cc2cd1f4e44294b14546c494a327e4dc9e8b121c21c5788322c54c338af9062c49886f1dc2a610e8587b2bc9289912e314588fe0ae1bca709e9661bc42c9895e2c462a2e0a5246a2a5e2fa0be8e249c3f88533a614108410921149e86112f254349631062a4655145153113d0a4515912b20ca9189d13205e4a519491a8a4dc5489d2caaa89182a5742945109914a56437a9a2aa42c3d9273360caa29392c62a44c93f0ba26ed2a4a2fa588a99230ae20c8f89946cad)
(br 145
(k 5 16 0x18d045aae2aaa893d13a28c93a8a534ad08746c368c992a324408b9)
(br 98
(k 8 21 0x50425c932cc4f9912b44a849c8db665bc3985c49f24c8591a2e229e499162e24082de97ada674c293f32227da108f92f2f25289b95f24cad8c314f54cae8d9b3a42d3901cc59b1a10a439572e64dcb895a4e48f94d56413ed995338a63c274af27e1824e51b24e4cc3988109f30c6354d4f454c510f20ab94b2d6a290e27c498a594660c27cc30fa14a5ac409652964e89ca6e53499aaa2ce4cc9b8812d61249cac613e10c4996529a2725bd1b2661bc3f95f24e4dcc90a30c306f192978e613e13e6485146c46c8b1991e41cc490c911b15c5795d12e1e5170c95ac0da9794d20428a398851461e4998a993e8582949f2d624c8b88125e694ae85d2e525)
(k 8 27 0x172af87932221654c7d09f4f41163e8b912e1cc578af8afa365648f9b735266cab95b2a66456d45c2e45d28a216ae8588b1a82a683eaaa0fa32454c734bc2940f65ec53ade55ca58a9a723993306518c518a2ab21460ca598de09506f264a68a35142909908512e528ae11210e5297210e5888592727c5141cc77172498af8b6aa627c99a6e14127c9993f26eb185792f26e21824d3f25e1fcab93324e2c6858092a288b08620c5486d17258cae93129a28c44991634999a92bc24c511624dc5d09387b2669790b2c64fca684fa826483663790e5646482e8fe2a4b791f06e18d45c45d392bc57d6316f534c0a36568c3))))))))
(br 135
(br 134
(k 7 17 0x27e0c129c63c56c989590c6ab8c92b42b4c50c527d3b09f2863249f96724a5554d03193eb98ab88b2aa29c8f13f2bc60c4ed9730c1a11ccb3ae65349f9373062ac25cc314e978219732be64c379851061564991330655c77)
(br 102
(k 7 19 0x4dcc597d08f1cc254c325e46c5d84b84fd410a2235852621c4a78989864bc9695609530c7f1251764082ad314ec4b50b0859352824bc41956524448b12362eca78c35341029693512a29c5d88b8ca494535731122b48d98a12a49427e4a84aa82618449432043d82ad2d42c30d2f27614f30d1707b2b44d4bc90b18a4949786f5ccaf)
(br 152
(k 6 25 0x45c13549c398bb11655c898972b430655aca2aeb782b4b942c2b57315e11242c8f1574b442c1065595aa685c8ab26e9783b88f25a44cb187f29a8da4a22e4694f18613e9d89d)
(br 98
(k 8 22 0x9d9672ae44d6f31630c398bb14e4dc2ca558b92865453515b4bc09f5ac9a93f29267cc586325e29c61a5a8b8968a518545ca48c12bc1512e60ee30d6d0b64ecb191325c5acbb0e622d2d35a9486349723e4d4af92f32a604b68772522824d56729261c5552714ea689c94d2da12eaa92a2c64b46192f2928d84ed6b29255c55c8b1021c4449a325e5349a8955742d69b91b276bc83e91b3164b425e46c535cc4bc7706d0e6568978b6a2e9b82b53729d25)
(k 8 23 0x5792711e13e5c88fa26172dd9a92e622ca585ca2e22e4b48f8af14c282579731268d8c191f1624b4a1a6e2269f859d6d1762c4539372ba45d3504f9724dc55a5e13e13e62cc1a821168b94b27222e9b89b95e1172bd1b25225a4dd2f04f92e2a4d1a762be24e8b94325e4ec5ca6a12958d3f08b44cad1371562b6b189324e4d579025cb90a52868b89326e9288114e24e479551272ac898c325e4ec45d293042a4aa91715e2ac8d1650862c4a693a1175ac949412c620c579432365354f)))))
(br 139
(br 79
(br 152
(k 5 16 0x9f89f9432d65bc5c89e1ec3b95a2ec9388d14e23c9e89d)
(br 130
(k 6 13 0x14323613a1f4634c12e464846d5b524564bb0894941ec7715b24a5f52715d2bc2c44e4a198a0951f52524e31a494b911b4b418256caea9e5fc9397514e1dc8f8b127585)
(k 8 26 0x29657459c9c8830b310624d1b15950c8f8dca6e4a4ad09c91b2b44595d1024d438a8a2ec3c8c68ad0aa1b43e89713b2544c9122dea788d93926a4dc1f4bb11e9e844a9214a5157109723ebf8568bb23664856c490ae1524793b1861ec4b8812144e40d22b24492d10a1dc3d8a7494ad29217c618bb29e60856c9f96b1725285514e3048d0b92744a4528ad2fe2744dc2ecb346c4a83d2e2216a188512d2e22348d896afe47c428d9a82286ac9753044b52f02e48d92f2be54cae91a20414b66594e29592761ec9a8c907a68446c2953d2cd3918d1932ed2509ea822369a95d16f4a452d2d12e4dccd97105f11ab593b040a5a3249d97913a97866c81494176969252da504b8972ad8968468c92524d48592d2762e56d12d4bc28ab6a4a25a3245c89e12e3d89d94e192a086491f2824b432525276a98b888d13b5145392525a618b984dd6b4f5394fcc514511a23c28a92a7a13a5c8b10c54d527)))
(br 87
(br 74
(k 7 27 0x15a4689d0ca4f4a8848c8d3341056d11219a5985927e56c98856a4a64442c5c9292a2564919310de0872ccb991b2522369f8a32b21c44f5231824c44c8b94e44f456ae22044e8832ba10282afa15a9a8928591164f4349812e2224ae88f0da23655d5b25227411292a7e2e4469051622a6628589063049194950461879)
(br 100
(k 7 22 0xc502486f3148b09e2b42954b06f4fc4e92709d27e4084493d1861a4409661cc48c598a52ea16497aba2da9a83693f4e4478a91323049882a63b9372b441856a821a4858791525b49c8294ad0f21a48588f194628c320a20525)
(br 93
(k 8 29 0x16d60cb306554c8b09225ca18439065f4a52920de4684b8e21cc348234a52041024bc9698a2cc349530b321c3994e0a721c4691223c48c9912d42c28a4b4919530a650c9c92e114b911b4c42cc20c8584311229c978450a2aa64bc858e615c9889f8f225c60943634ae9370d21b4628b911e112408a29534f525162172304919452a623c5889924a828a288d0e620458899056a8a4484f465112528a089ea469c88da6a0872b4588990ae1cd6d11e12f295310c54142a65149b9590d21b54132223c988b120a9299a0de414a9)
(k 8 36 0x2941cc5ac45b0a5649a92f2ae28ca1a8a33605eada3616f56d3706511b25a598a34fc294669731462369fa7248cad18527e4bd2905995a1c430d3d0d24189c89930458879056a7a1648d01832464f4652b6458490a51dd45182494a19910524dc1995a1441645691a15a4b46d1460b328656ca887122c9711b26e4182351b22411646a5230c3c98a13248d4908323c5b46288d14a5249d0c50e2828628c113a28c478990593342893f2fa4082fa56a4a0575bc8587b4b49393f13a2c49a88f0f2988468791124144789d1665c89683da4a164a486725223c588b91122046188320a294a9))))
(br 141
(k 1 0 0x0)
(br 75
(br 130
(k 5 14 0x1356143887d32623cc89232b64942ec6f23e24a5249694522462d6d)
(k 8 26 0xb788d04997648c5198a50c548b594324e52d2931a176a985993f27630c1dc598c314621525152a293112525a48ca18852e44a4ae8a91725bd8f1372a65145c92a28a2f833ae60653348f0c51494e57f25e1392ae4bcb897512d5144f45d0458932ec619372343681bcbb1dc668599466286093f254428a9262a784f51f0bb53c8315d27a4a4968a9173495350a4a5a6443e97524a4c4be93d0d22345384510a23c4c91214a54ca885292555ca18a299a2cc918918349665d9130874dc21c495132463343b8b332228c448a74fc53c97889a7e48c9e8734d41c4528852264dc4c87706f2cc368570e64989fa5212322c8d0730bb2e49ea62032a7e9294f49c0de15ca991f25e20c51a8a50c9b83889924e1f4b30996445acab9354f44bc3791a1262642b89e0ca36925314ad0498ca1143e93110a254538c1186204a48b91351262e4b58813143c88d06729427e338be23c9d))
(k 8 24 0x4e49286f23e52c259b72e26a49897309f92729647c2598a9e84ea6a18a9b8890c923c2b4518e60a5957224c94142b57f06f11a23ccd0469166a4b98a926a18a4e81cc7d26e192a2a4a272116a299a24a4a8a49120862c4314c923e9e8ca0178ca4589d23e19c2da5a0a983f14608d3f314428c12de2243144b03294a1f462a4a4c454c569431021f4731234d45150512f4dc3144f12f06354d1f0ad262544519231121243e86918a264b788d3340ca62a2626244c948ae23cbb)))))
(br 87
(br 143
(k 8 33 0x1572cc6493913e24e55cad42cb187326e4fc6a5531531525e4a89392922556b18508595a5649695535252cb187b172598ab0e65ac5388b2ce54c9b93f49415a8da524cc31535125043ada554a294d0f6494ad4bc1cd3b03355532258cbd9272f211292a1619ac285acad4a41cd3b13b10c5153f26a4cd97097ace65cbc92514c2c662866aaa5c43d8a730c1572cca999a4a43356712f4b45ed271925ac9d935266a784e81782995654cc524e1065c84a8b910425431449d55306a683d94a0f6468a693b24a42c6704f24e6484fa822a62a485aae276668a7224304858ca30a10b225a114d27cbb41424e8589f1921665693327629c45a622a64a53d)
(br 151
(k 8 25 0xa2a164ecb39792965c49b9662a445842cc55245c8aa92a4c413256a4a2362544e94b1624c446ca527c514a6afe15a314c90ac8369925688f15615a514b29551761bc1cc872342049f0ad28c6182a4c90c9264608b90f2204b304f8de15aac92a0ca4dcab8c53364b4a58bb24a2669f8a60ad52d4d08d12a98850c87077234618811564b43c8aa992534ca86d0be15a514a693712a62a462ce1dc5693a04cab2694ad334194b14345e44b56d4d42da8d8c32a64cc5895b1926349a89aa9a50d4f0a49312aaa28511924d539018a4f8bb2248d9455342e464ada13ebc864a46246a4827c6f43429a62a7218a11a918cd27253c4e895194166998a914d05)
(k 8 24 0x63432459434434988952764e4cd0cd29443425459494434928c921c618c68a624a4484aa9e19a4954109d0832244c8a2b1a19aa78ab27263c42c8708330c6493b53428691a7a10b3246093929a2245cd23062b1aa793d0671ec2253b0b42ca24a5da1a2e4a796224a434a793b27a2249f139162948c2a964d40b95553530a15648c3b8aaa8a4ec618860bb5352515515f29e9a97328a50c9f26e3468685994d286a58a584093e60852923172434b1062a9a294c941427e50d0d057d2510e48cb893f18a85965282216264cd1252824fc14afa59ca1a8a282a684e93e4dc6e52908311a50cc79672464dc4fa7631a9e89da964d4ad)))
(br 102
(k 5 19 0x5680994ed0d2b4a28978ee4d42f88f23e29459a4e2eca68c2a0a176514beae613a4488b)
(br 150
(k 5 19 0x15928a274a08c330a4d4b896d11b53c5696b0a515a8584f91b15a9b9552624f4ab913)
(br 75
(k 6 15 0x19c9f8b59050ad24e9285691253c49453c9393b216514b5a0a22c9ea9a16629e998bb2724c4398c34bcaba3e25e0ee55a1a21a4e537)
(k 8 32 0x23610a4384cd0561cc299726e15ab19550b324a9c96b09f4ec2186308930c54d3d15323c10521c9f25e4cc9b93d52c3991310d13e0fe4943290d18a4a455abe23c4353b05bc7f21a648a52f227d2f2c612a434a31370c1494412924c43126484fa969e8314c944c57c4f8430a24c4629352820fe9788914a28cad055492853534a28ab0ca1ccb5a0a4e456a3e938a6861a3613a439060a2a5e2662e4c998328628c2993e58d052e62828d94f15a44c499760494a29312a215ab297f056a5eaa8568ab1329e8b109530c214c505f21c1863f93e5250d27218a5d973112294a091f1254d52729ca993311646d3f09d891a5e23c8f88117650527089414b694926215a528938c319c65c56a6e05f434c526a21ac28beae604ea0a93a7224e5988fa7a22c9faae24a12753497a0a60ca98c31252b50b))))))))
(br 93
(br 135
(br 86
(k 8 25 0x2ad3507117216d45d2d46c27e8ba72286af81625293521cc199330249c608ab2ee2a6bc86f4bc4bc1cd4342c56cbbaba12f4b4449522de058b064fc3187345caf88516a5cc52a364bcae89aa864e5310a7aa60e69a89a98a50c4a4ad92616a5c8b9b0a50493a9a06091e1264397a6ccc582313244c12e559162869787f11329c08f2265e90b2861fc3725eb785293614a45c978b549c1b422ca51cc0ae45c9711e26a9788918226c3f9721262f455a3615321c8d8a98830a51949393145c6090b08f25c5c95e0af11e4493125e42c458632a41822ac3f8a50b929c44c5360c2ac4313111e306608ab24c24c970c61ccb992f1bd2513f06f4bd0d0a985712e24c2191b0934d4771622645595529a42ccd)
(br 98
(k 7 21 0x13215627c3687114a1565389b9821f43982e97214a8da4a24a8b8bba162da24caf25223453c4bcad94d20442c14c5784d8c60cd5322e15e216a091724c25c8314e1bcc114144c9a8bd4b422e575251329c8224a78a5136194b786d25c5791b3343045584bcc154c264c30ab112214a495d29a9286f1922bd0d)
(k 8 26 0x2628d8811162a4469552de2aca095327245c8f0970368fa10e5a91e17a4fc3c88b0fe4489794a098aa26ac4d93f10e5e87d22e33422461a6e07322630c428591164494132e27cc285eae60ca5a91e2a42ac9f94a53830c4397a46c558b10ea57a4a22e1a9494b29832b650c55a5e4d48da5a11211e0312f444a5e15632847a2e0c63691323624d250ea234c10204c1494b38a92722349787f13e21c528cd0218c10fe2a45288919a9290a85865d2509f1b4468cd26494809e18c30cc12865e8a90a611e5885e99223654caa86d2b64b473029c8923c5899a11a4c86086f1952f22620c49a1a0973042e83d24e21c9a95d15246c3e84582ae4b90226e4f8b890e24c55897a5256c8f14e194b512f234a788909790a8685aa2e2bcb9)))
(br 139
(br 83
(k 8 33 0x1bc438452fa5d4bc9650c64d48915227c4092d06089f0de4d4a09912f23344943d08a24a4292f15355c1a91bc8fa4a21ca9992102dd8618b32865f49196b26a5e4b3a8a634892f44153901f5853049a8cd294214b511a04bc870c615c4f8a908a4143f83d14a92b522d446a9210ab682b8813142964fca28652ca4d4ab8bfa5e5249197a5c4468b52725b43e8c51c41f46288d0e24d49793119a4c84948918a5184e48104e4816245157d2824c8b50e628c549311121163888d19a2b6304c688d23c3052d0322348c113e50c2288d14a4c451b5264859a6e48c619412ca314389452f43145aae24d53d05e98a9485297211625e668c525a10e0654bc8b10a20ca51133042948992e25e448398d20de0ae9b88d10e24a4493d2525e844c6f0e65ac4388d2a613c5a8590ba478224af25a5484288708a1a42e8b51821bc9a972264ad)
(br 87
(br 86
(k 8 20 0x3293511a48d2d18d053234c504984591a27a5ea36a281d88325c56c5989323e58d571232643142d88912e668d288d0da9c82cd371321324588d08d4b49188d84511aad862b22224314831432f4a504998a1dc5e8573044dc5149b96723e25c1662652d252adada23414d434bc0932cc3b8ca0de2f48d08912c4b46d0bd0d24b5230934d44a44f5432724d4979160b346c991c425a4dc6695b2b224ca985939e8d849a6a13715c4b8832d65294321647c978a2a7298856c7302f23994a4bc8b0a623c6508f1dc4b4bd02258d56c830368929883989786921c3f84c9522f42948302e8ca4983289923c0ca5299a3142642505d13221c128c517a1986349316cb309309e6084dc871164bcc688908f93247935286294118831264ba4a24a25a498c10a91b4b9)
(k 7 23 0xa28932248d98d25e66c2b86f0479124b97a0ba1124998a2e43148d93e12620ca506492f25a30c894d425a1129298248cb6a0a0204935744f84d0ca20c9298a294be9312da4d466a861829c8b115218d04990614c8294321615c15c7705327cc516223cc125e2a4b68bd19a4c48d1250534f499))
(br 71
(k 7 25 0x166569322587d1864b9970569665e4398c3292978a918212f4b49e96d0a306f2cc30d5926a2046489304fb523c8b128a65d251521c45a97a0b5282928ad132669290598a31864b825d2526224cb50a2324548c14e42b4b905eaf26449493d0f22d4ad8c91125ac8588718624ca48cd50c3249e9352a660c518930961cc6194346c146568650a21cca28cd0f21746188719224c408a932e524850bd23421505)
(br 66
(k 6 25 0x9795a628b115226425cbd106294988731023045c8890fa65c1161948995a54c4c8bd1065742b4c132225e514a985d17a5a8431121e4cb8c51922a43988149412f194408bd5144c8893348d905)
(br 76
(k 7 31 0x379352b647cad27a1a4b30a6644a18b11461ac2b4588531464e4a1a6e0b34b49f1923043c823e9282b95a28c1952f0d627c9709a5a8598da46c1bc314970c64c45486d1f422c204b320c25c7f09f2341024f91212e8284094a10266873)
(k 8 30 0x2b42b4388b10932cc9392f1944d52902792f2b543094a728982f4b320461849428c2b98a9e93e022cad0f21dc656146192f1460ca9eaae09292f1d43391f11a0949663293d09e0bc8f8e244c195370d21663189b8da1acad0652f44f827256a523e8a90ee2048704098a4480872cc3ba6e27a2354518652450d1313e4b88913d13e4080c62e8c113e4b8c30961292b49317a224408e24155301e48928c548b10de2d4988bd0968d80ce32a8a22c4488113730447d2928641828c4098a1f5970b51cc23e15a3792328616a9a92f0f222440916234a48c50fe41411a8293e12e5991b15213e5197225a2f428a978bd17b4b4515632ae24c918832262e4ad0a5a5a56cb193f2a25ac2487d1124f84fc974f41452b4c51621f4514bd1124e45484f94a27e3692f262332a995d2ea335430b32045b45ea361450f25d4ad96514b524ab8b925a62931056aae5e9370c54bc2e51b3054f))))))
(br 137
(k 5 21 0x13d09f8c32c68f87d25a9299330663c4c8a315250c9190d1435bc50d371664a448d39)
(br 77
(k 8 30 0x3b82664c4528bd1329b93d11b1826292947c2947709297a3888d88e1822b93e50cab85ca4607726e50c338b1112264066918b109650c8d3043a8430a61c40da3a99a23d0d02e6608cd3069788f27e57847cc12cc94833aa62942983155748c315392864c45c84742c4184cc4f86504610ca987d4bc4c84f94a1a49493919a25e9b85716a50c3888d29c0b50fe1dc2488120a3151b2cc9c9972ce234668a52ae10c8593321c0e64f8c60c9494858872ae3345c8832144dc928a70a72145a93118a2a44090b19a55cc30216434a994314e4595e48c3f8b114a9786311e21cad05790b11a1c41186d0fa3345a8ad0a69793514a214438c325c51893)
(br 83
(k 8 29 0x55ca18a30d25949294111e26e1232bca18ac90e0ba514c124a20a518c90af2cc2b56b15208910a6090226445a1a15a334198c19662d42b88b23c4344493e11eb98468ad2e52f08530a5045e8ad2ac2cc4c8772461445297354c27c33454a1a1125e9732824c45c98518a618334894d4224618225251729798512d3045ccc547c27c3ea7229a286869332c654425e30c4799316a3344687d266a6a3e14aa98710c34e4989230bd11e5792d1462b52b042a46305290ab0de23cb295710e27d3d)
(br 81
(k 1 0 0x0)
(br 66
(k 2 2 0x39887)
(br 79
(k 7 29 0x5f1128f83582282d07a4bcbe85f25a494438558da4485c8ea1022c939292828225051264a44396618a3e86090546c1668f8ee1129a82096a4c45e857d372aa69c8293924e65c958b923c08746cc51262f49b9552624d54f127294304a0a7a1662f45c897b1e5f4ac8931861d50d)
(br 97
(k 1 0 0x0)
(br 85
(k 6 28 0x18a2e9025ac9b94109e4e48324624c4c98229496840a4a14c14c8b0b150c0ee21a21886a46494a7899304358534bc31439857246494a188304111c4bc7112621c33a364c49e9351523345e88f)
(k 8 31 0x3145997728250c5284d46691f06a6cc9992b1722a4918c118a294b309911a2f454827a1a0a51325990d0a621a4488d1bc1d4438b649c5cc1ad2325c0e68697210e294449592f248caa89724e15d3324a568494991521dc478c54142b5434bc1312665e83f25a4fcbb92f0651322b86f2522e4b30bd5342f52b0571dc588a911a4e404384383292e3aa8a598bd2c69284b8e21254bd0d12d2349992906d2e42e4379060e24cd3f12f48c264b697f31e5f4b594d0da6695a1822649887729a4cc4485b41328f88b0ae92897a622a491a8a1dc7329e2049f85f2925290506084391aa290d12f097234710b317c2ccb90c1494c50918ee25d4342c25e1e42b8652eeab94f12e2c45495b11a294b393318a0a529a2cc872ce56c8d95a34e609392862aea092b27a25e949350c14144bd3f1314dc46d2354c29e628652862e4298cd11e4f410e434b331e2169f860a561a4c1967286234ad1624d493)))))))))))
(br 83
(br 131
(br 130
(k 7 17 0x54442a1a0c9434cd2da1e4a985789d314192869511822c43c8a928c2bd45064a1a4785bcaf5241e44eaae24a192518b7a7e27ebe82247354425831527274325490b60e69c88d15e4a85450d0ee27c8f9492ae4189388d1665c83029f8af4e44e84e8c511a3388523e1dc97)
(br 134
(k 8 20 0x578338af2ea5342faaa15e518669920c213f5543b90a2bc668ba8af955306c581f4c90e45256b286b783355556c254878cd07a514adae224a594c18850ce644b59450c150d270c5a7e11aa995b24e514a496f5e449d234bc3245485b16b1bca195b27c2bc66afa10a2545249f89e28c4f95b27a48ca185185554930a24cc1a1e4fc9e94324656d2709511a3246115521e418c093f4ac214518c927e2cca908314d3246089516243c324613022a4af03493a1c44197d1522e4608b112f28c734a42b24fc235292de9785552f24e175492625144bd4329a07c9e83eae25f4ad96314648c97)
(k 8 33 0x1410a085d14108f554852f43b8979521645042c92a17a268978b60504b943c8f8a90f64c4bd28a16c4a8730fa28c2c87a08f2142a8408ba3045885050f1f42c87315228825c73634aea4a172214398811524f89591a15e4e97125211a9c84f8bd15e9e84ad450a3545230b91254dc9883cb32172a694511a114388af1022749490615508323c214b934a10c91a822b6a6861152574a28af0e2234c688113a28cb8855252be89e833a5254c8799213931e47c288792a2564c502bd5958d250e614664a2e2fa19c9289fa1e0ba95826d4d1666482c8c945c23c5708520ccd)))
(br 135
(k 7 22 0xbd29a9a96f25a324948811824ac54a5e09b13f65c54d731561365cc4088f25c5792d0793044fc5c92d45c4d454d3f4bcbd09f99a958a90691551352acb996f372694c89170f2428c11924b53116f2624ca4a0cd2922546092d1369793a0648bdade60842925144aca5e5f4968256aa95329a52443a5e6a4be92d2869f84c99a24a304bc97d4c42549d8af10625c8f14d54424c5f49b4a50d09509523c8d14d61424a95a721322f4c5)
(k 8 38 0x14b0a30ce958b10de868a91824940828e63789d13250c5187925421a4bd4d26e112a18958ba0bc54895a4a20a3e867324254af0852e414b11e44a1a4697912f4c44ac91ae6525270c958c0c14343988d28221a339632522bca4a4e3b93525a04489fa566494312f56c3892330a868325052cc9a88529a668929372a65f4bc96d0e219ca48b910414d4ad552da2e4a493f0ceab886a26129324435432ae4d53d04f440a9a2bd0d073494830c9099414899231066284292e19218295a3e0939924a8c113a4c42cccd1029c816619a4a912124ba9391521e43e9924a44e8810e22e41469e98a19a4289c90630496a2e123304899172e64fc5192f2f409d43410a828775343e96b2524d42752f11a2565e93108911e4f517272938c523e17c9f09f12525c9b)))
(br 98
(br 131
(br 135
(k 5 10 0x10d09792e5c89f96a2bcd089b84997a9488699213a66899)
(br 87
(k 8 22 0x2d9390e64949f1050932161d48d0722722e84107350412c892545987b07325c112398f213e5a8519920894348594112e1263987922e3388697a0b7a56092aa8dca72468c90732d5290b527e2de9782d47124a1245549713e8587919222e3d82c85ea7a435290aaa729188684a88d5149f8c926e379022720e22348293e174258408d62563d8871671e4a892313932417c9591212e9b82592a2566693a04e5251c54516354c379052525aca089d27a3251f)
(k 8 23 0x5191b17211b2d45ad292164bca084f2aa4fcc69591b31922523252713d58cd783eab24bc4f58f17227a514acb1a13a24d0528c2e51f27c033a3613ca290e5a9552ae1ec8106493e4d81684991b0b625eb592327e5a87b2cc3248d8f209295d27c2f9572de49833896174918812f405ca7e4f98f2465184ad4120a5ac9192f4dc2e4730953243186d1291dcab833902126598790f65bc4d8de16a66823e4f89c96a3353f06716a48d2704a972518730a290254ca6aaa1374fcab8cd1555ac4e5452465989ca5213e2e44093a0a34a4a89572465053d13f12648cab8811725e87925c0e224a4fcb188513246ca327c668b192e5bd0d)))
(k 8 26 0xa6a997724e2743689528a4a44196a26c5595b053c9d25c15c4e94628a8d823651a2e9e86d1360e612e4950f2ac25c8b93f49c12e518c92d650c9792729a43c4d93d1351b5412564f80da559290e647c4689d12546c8292d27c9e8a20ab1921bc4089727c25c95a3e1cc8911b434534aa94525e49c9489721a28c4e8ab25a1cc8f8791025e816a4289b1065c4aa88d13a56cc294520a53c4f92d0a31c48692e1b49591b2e42541dc2f93e4d4b395726e4a43c864a2e1122184f8a2135225550774e41128b8790e643495a361bc4bcbd2bc2828b92f1722742590d19226c3688110e20c4ca4622e0772bc51a7226c8688fa563247b1391392b25349f2e255425d2f256324898cd0f21bc3f89c95e434b3))
(br 92
(br 170
(k 5 17 0x4a91e1412161bc9aa4a4d89d25627cc289789783f9368698253c9c8a943c828a3)
(br 150
(k 5 11 0x479171a91250ea9791b29e0a626cc11528783aa1a26e958a3)
(br 134
(k 6 21 0x12a24c5e86d102544ac89393f27c8792915225d0708d13a494828672962fa4ac4094646d632762e243d2f04089743c43c8315228c850b290b5343a93710f674ba8469053049d895a5e25642b2248c27c8790e13a27c7f)
(br 135
(k 7 20 0x13e07a0ba5a87925c15c5ad1f1265bca4931102545074944bc9891332a1eca994122e2247d03c8b522e4bd2525242cc6a7e26a9c88392b3042e69292b29e61423d0b2de4ecc881ea825249c84d9824a54d042d2b27e5f44383d4942691729e3f8839522745044f88726a5e46092f2528d88d)
(k 8 27 0x15715b4fc4197726e54ca19510c61e47d29a4ac8991b2d6574a595927626c12523c53cac9450b69f89d07a26c24e9593e19cbc84f9528388392529ac688589f12e52c339062363044ad27246224a593f4dc1cc4f96b16226c4188d0ce2a49fada0b6a0e4f92727e48cb59572fa28c2e84fa9a27441d395c412e27c25d252da11e8da0e1eca59662721464f84f9062d62d8b7a4e19c2928396624e9b827e5bca294323d0713925cbc89d5f491ac61521d48d89f0ae19c3584a92613ac68b30b35c458d6d21d0504693e3f827c6f0f220c4b9a52f413941d054bc0b68e65149fa0e49c41c9724a828812722f51f0671461464b91329a26d35)))))
(br 77
(k 8 23 0x13704e90d25c8f92b0a323c599310428a3246aa86f2f49e89196a24c23cc912520c4f813e4a97916223505112434548811052749e84f97a1929196f1634a457d3146d0710552c12a6088592925e4349a8810de2744a97a2a40ae3383387d2d4494c112a4f84d49712a27c549120c110e42c968b11521f4bd16c25e4f8a913a1e45a89741d0f10b1072464bc204a325c9a9052261023b92d0bd20e4785e90746c2f44a9560ae23c4fd0b24624c9693b4349e99a1352364148990b2465ac9796a124ab92927a2244e8cd1021ec3350d11e28c7f)
(br 131
(k 8 26 0x274828b50b22a427cab84144350b4fcab84191f20a92aaa1642f5711052d455c929174f45948292f25248c9ea724b89484fa4e12a828bd1922d821a4785712e5f4b39232525249784a84aa0a4c59910d13c3d9570ee47c4dcb528a4f5271cc4349297708647c24a939573042a84ea0a264548c92242d43d88f126324ba8790ea4fc5e89c89915227c2c87320a3390e2aa1d420abea7224642c9f93727aab8338b63249587b3342744ad1f0ee16c5489309327c2554117a4a491a36095434928b594f23e16c3baaa2aaab89296a46c555711052d6205630bd2829e816d1f16a1788295524c12f49ca9aaa58c8b94104e8ea828b51055c4ab93d10c292829a32da50498a7215726e4fd550714e416847a3e1ecb892b3344e4aa93d04096a1b4339310ba1bc2887533454889252504498c116443447d25324af)
(k 8 20 0x13906092a13447d3111f2f42f46715b24e4793e05345c5914f27a0e82f04f96a3b882a5629e6682545e93e4490d0bd12b47c23d2712e58c27d1715d4e453d3512b106668978832744bc4aaaa13a095534c122e335050c113a2550d15216a1e498895a1624aab833a3612a8b82f1174f41d4770b525c25c8926412545c8f90507611c9e95521a1fc30912264c9042c8f12a5a9230de21c4489392627ca09551922a4592bc20c2d4751172242750d1923347b08313e2648d8c10f64347d))))))))))))
(k 1 0 0x0))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 113) (hq (114, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2 (fact_or (redAt hr) (redAt (p := 144) (hq (145, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3.result
