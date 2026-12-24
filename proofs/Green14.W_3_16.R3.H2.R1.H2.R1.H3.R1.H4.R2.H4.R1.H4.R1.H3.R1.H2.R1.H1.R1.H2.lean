import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 2 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 93)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 101)) (Nat.shiftLeft 1 137)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 141)) (Nat.shiftLeft 1 153))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 118)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 101)) (Nat.shiftLeft 1 93))) :=
⟨(br 149
(br 161
(br 115
(k 1 0 0x0)
(br 103
(k 6 26 0x22203fb165545554558c18cc14545289141c17e838ae2824797527a306b784450716a5d53918e3249a8a29752be23cc194726a0fa63883ac225441d1529e35c9da5a2ae949251564fc90953)
(br 131
(k 8 29 0x5152705547b49c98854a5a1262b8cd31e5f8df09355c514969422d497a7661c4755f0b197e8a88aa961154b4568a12dc49ca892d0be3343d98727e6248a85bb16878a5941306296af93e1622dc5391d25e64855d4507b52c888832d6504af90f1922dc6311d28237d4705389f0ab91a21297a8a5f8a59622645e96b16324c5b89114a69c9d88f1928b828d092825642d53d1094c4a38bda5e4fc21e55d3b2629693914925a8a82928a8b527a53498a964ec87887a824b4b911511124c8798e25a688424a12dc4c4a699a03d97161cc693d2ca2f4528cd33e55c5b8b552d455841554749895925e324bd945276304bf27e2dca889113b192848a51be212a0a520b51094746690f2dd6f)
(br 132
(br 96
(k 7 20 0x16e4844781f50f4f44b4a30732829789e96228e5685ca2e03b9424688315a09c2343721e17c284c927619c938a70a3204588992fc294234a10d615a4895507515a51851aca2525953108d1c4a98a586b1142849f045a7a5c83590211a4789093514915a5549e9310d61c58514630a3f846b3e11ab58b28a7154418810be264bf1472c4ab)
(k 8 29 0x6b977306524ac9751772b4b085198e15aa99471be334a8a820c614649c4f54728a9887d19a5d52d0989565085096e0215914f43e9792625288116f514b091116a23d2111d08896e96a7e16e5dd4b1414bc29450452a4e5d4ac94b28a4d4978b723a1029085aaaa2349f0a515f27aa592f27e94813e2d4a297328c6396b25abb8a8a8e29ca0888a76262939552fc22225a8e89f2ac4c9a70ce51c2969896e2aa478a597526a949270ab31cb58aaa8a25a61d530930b552c5ba5e8a84d53125e6482b44554926a1f42c24bc1f4b095a2dd152844a93d2225442852952c988c927649c479531be8b84f46b9792d62d44f9172da584a48529422fc328b9614388df11e26414131c428a13165845c88f12652d8516264c8b95317e2345a95a4d50f))
(k 8 30 0x22e484669272762dc3d91512d12d1822ace894b13e187534968a99822d4b904aaa6488294b916a24d890a7344b2a224d4304e1058aa62fc9c88b25a52c9e9752de57c9aa4a276908a996e1494b4cd153182172ac94b2425d44949399a29e9688b18b17c2acc716e3851500f2589655345ba2209c3d9a1296093aa6a6a4a64ca497526a4e4968ac99a4845248d03ca2e15496a2a6ba1e0a89875acb296f1165c4b085c95629a5f94b2ea4f46693926a24e968a99c224e90835c7b34e29c5b8ab2b2372564bc94d2c29e9390a506bb0a534ad48466a7611624c418b70e61829d8b6a9a3842fabe8792928ea0843c1ae5596527a5d431abe6cc64ac23349c9253165bca29290f660ca792725a9f91d1112ca3444a9a526a5145094b22a1ec9d8b719250490855a3a988a9aee0c937d2f)))))
(br 169
(br 111
(k 7 33 0x4247b56c9394f26a514949392a218c4f84aa9a26c5b85108d1744f46528229aa589e8de11e5883ea922b422e5194214a978a69064944dd15050929222544b929e5f8aaa3a17e222a589128226c418650fa4bc9491d2a22dc509154c4534c9)
(br 81
(k 7 33 0xa5b269885aa925649e8a5ac25cc58c52c754b44b49e9491f44bc8f075136608a595a055b2688aaa2aa938889275046ea121834249a93d2b25745fb5230e374338d71a225c328ab2dc2964551930e5c44c95922e2ac5f92d28249cae9421194d4ac93d334282849175ac25a8898e26252cb08b715a45cc29751065249e95b2e62fc9a8c125a5055114b4a44bca08c7474a296f2ae53492939)
(br 142
(k 5 24 0x15d0b91ba564689912e2574a094919245c8c8cd19eb196f24e544a293117e4b4ab925)
(br 132
(k 8 29 0x11513704d493454a38bd0fa45ca79514649e9491321ec4f4c12522324c4c713528a648a599e4ecad8dd4bcaa90f2de49c4b40b22042ea7a304ac8b10ea4547d29e1152622c4ab0179321f43a8772be504418450fe5295104dca55550f0ce2e6214971a55e42645550f23c9525e262156aa96a27a0fea582555522a22a47aea22a208c12be2629797207d2944a8aaab64545a83db162c64f4a59270e2244a894108e2f4ab15b1646085aa5e56a221265040b563c2f12657c478ad2f25585053158c4453713149c4c51716e284a58cf232374d7)
(br 162
(k 5 23 0x24a4544b93d14a2c44d98235c6688f2625345693b0f62dc939352824a4a8975)
(br 151
(k 2 2 0x94957)
(br 135
(br 96
(k 5 13 0x939221225885c93e5d47083ca9e0dc5b89b0b94f45f8e7)
(br 60
(k 8 22 0xba95a33420cb127a24c2dd150da264708bf53453ca889d96e948aca5a28226e529492325e49495115124e4b54d1370b7a825e494aee2924b4a796d5342925296b54599117344684ac88505a1543498926e1f44d8912aa464948b71628a8479c292816e6045594a1574f54d1772c4d73161ae29a2643f94a14a08e6baee9d8464a524431c5b9362f25354f14d17425c9f08b8f65f94b1851622fcaa98b49c1b4b512725a8a85d42dca51cc4b8b117e1744f8baa9e0da5a85aab249c8aab638511)
(k 8 22 0x8624e2fe9da22564c58a126a4a4284564432d69285fd4d52c27aa69251624781ed112fc444990d72765b8e10950409110854f45b8911929c9651ecb69590cd2b212a8888d4541ed6114f5bc4ec5351155c5348a88319a2dca50b94d44552506ba9a4a49a9950a68f6568b724a2b69399d2961ae2956d1c25645f98b544550464a6a2a11c489270d60a2478ad2224ec551423846b83e07b24a2caa699a444534b907b35c708545114ec5d42e4bf2ac254ac829ccd1eca8941232284a48bf56c28825cd7172132a68e11b4554ac8b908a464c78e113e544a09492940f61ae4c8834444d89f29265425d254f47382c28a96f115564c193d334534a714d56c3695122235c508a52dd2d)))
(k 6 35 0x3052d1060e217260a22344a783a9252fc4448f0c126c222304aa94f2922aca396127296aee2222485c99e2842fc5a91114aa897512a2c46684790a222a694126a1c24c5190b12b4ad93b16e3744b8c725249c8a87b))))))))
(br 81
(br 193
(k 8 32 0x8896108d1190a49723044895d0e64549a85fa8a5085f92a4f42e48ca620bd19e8c98e29694a5e49c2e417ea5a62888c592110a614a496125263c558c124e4f54114b2825685047318e4a4b7131117284b98b523225447063a3233cb591518249c465172422dc4c5291f42c68c8b52c25ec9398722e19ea589916e4a4238ab09731cd712907116a58c228b71021f45ca225148c89f5545dc6394719e26c668b72922843e9194b46ea12222a6852d1725a05ca968b95108a399a727a5ccaa94d07b444a0838a3a1269f84fb16172a38b199e1635848e88f0dc23d6f13f4a423c9b16e16e4544b98e49c6ea0e19e14741d6128a2dc9787327e53c6b8ab2324848ea4a15b35c5c92725a232b18a523a41cdf)
(br 177
(k 8 29 0x1191ba4b41ac6927a5549a959107504bc9111c2b09650812c41c24093e102b793123a10725a34498a2e4949091d282534529772aa2d4708bd1622a43349f054a5a494668a52d635c931baa2845d2f2e6534aa849a0e374204e12825c82624e49322a45c4f9bf09353c5397223237da904f9263984ba223624e4b799a484928cf57c1555849315f20e5c83f10625c608cf23c4548894d272494538470e6050a8a2e4348e64bca697734e53c4c91d19e25c5a91910657ce5a2e0632e5272ae23c6f02be8ca5e254568df2aa1d50910617c838dd31c2d48e91521220c4b4c71ba5b837d0928a64cd395929a16b212a0a221be4695b0e12128a89f23a3045b9771ba2224b831d0933cab8a59312325bcaf8b945cab)
(br 201
(k 7 23 0x1310b74bc2ad172ae1bea2897a3a23a564ae92928a2dca596b4544b8670f23049f8b5a7248452c8885858b1aea38df2d61ae2f52f0ab23247447b3e34e29ebd98727e19c5389f12e67d5512f31c45d294244b48c92f24c42424d1116e4bcab92529a4e57701ba8e5dc97a0e2125bc9c92918e62ca78d7232444cf08c8c641c5b8a3a5a31cbb88f1724d8dd)
(k 8 29 0x12f052d2f2724958b09357ccf89699e1264b4a114549c478b51ba838668a513635c8c96e5ac5588c91d20e49cdf15715690824cb50c59265f8cf06320e1b8c725a073444ab16b49c8c8939be156514b7097a965ec5c8c72be4549393613f2ac3e92918e30e968559be2dc8c91535c4b45ac90a824646f91e3750911115f45c13e12646891132294b099f1cc4189719e26c28a62d2d1722c49494231c5052711e2d49f8dd41c3756b156222908b711735207711e67c5c9562626b98f0ab4a4538a5a2e5dc35c8b92124c28e9fad68888b9421ae2049e99e1422ad7f0aaa22ba89fa0e1565b82dca79412ea4a54b2aa4fcb59350fa35d4518720e4d890888a5a639271ba4650914d2621728b91d0b92948391537da3))))
(br 73
(br 185
(br 131
(k 8 25 0x468b192e13c9495756423a57cce89914a31d6312a13c9493f1a2534a49554bc648dd12d49427e57c9516e87897a7223a45488897086424878ad49c7381f457d0910943c938172d08e2679424e4888dd0cf2ee08a504aa93f276848951ba43c9c95a1152e449d4523a11c3c96f1021b44a8c72c2374550b92123744a8d23441f4c9155264928aa96a2124297e11d4ec8889507d454c892514a2c62129d94222a4f89b91e24449cc916a3742e50f1092dc22a5ca7239cb1)
(k 8 29 0x2e53b14a55425cb52ca11c3987713616f4ecd716b60c43d5f2fe27e25cb71c20ad0fa5b4689374445851910f484c485dd0f4a4c59412c6a694502950927eb597f49c2d684a2a27c6e84f50915a2344f8cd232254cf13b29a31c9494526e12e13cb722a505390b71273852506b96e2e48896328a49c568cf55c25cb58b719a4848a92928a284969574747384749f91125c6388f0ee292c39291215ec25d190dd27e5b89b8dd27e6b8b1a6a4944751529a23aa29552ae4e52f))
(br 193
(br 102
(k 5 17 0x4dc9e9312329785f98e5342850f0ca16e31c4d89526233cb191723c31d8b0b75bc4552728a3445c91d)
(br 136
(k 7 29 0x13b1271415349f89f87d17218e3d9a511a20c31c5ca0e172938534d71228c8bb93d10a38a761564fd5f43c25c5697e25ab189fa2a2762952113b4c41626b96e24e20c9b0b533c234e113d4742e52f0bca765ac1d8cf0a22f424975106204638791324b42fc9b12e0faac82aad396f4ecb10588e29885cabe12e2c5630bf12a558878cf35c1e4b70ad1872fc9fa5e137254b512f48509)
(k 8 29 0x49c8b84dc929ae1aeb093d0772544fc5f14d1cc4555b13f2442b4a52de25c6389f1192e42a255a4e39c5d49a92d4ec2e4bf43c9890908a91728a9b93f282534a484b8dd12a5e44087b27e2652119226a4545c94d1024a51907d31c4644ca625549288f4bc15a4dca28c910a15a8a9254bc3d84711e554639312825bc9392d4742b49398f2fe4dc49d5910f5445dd751375ac43dab08f58ca4884a3a25a9293122a27c11eb184248eac6544a6884a2a9b86709e24ecf97f33c68c8eabe0cf4749d8b12ba5445f8c71424c4bf96b64c4ec299594a42aa6351d19d2fcc588f2c24c4b594112a282928b112e4a487ade25231cce88f1625549898b2de4f44b9372be9f8a08bf61c1e48a8b0a1e494b71ce1722ea5b4a88d124a15a8aa6e13758c58ac262c2fd3119237494847a7a39d1715f2c6454a688f24a374a09554bd07)))
(br 147
(k 6 30 0x5f8ac8504969365f8d1122545370a14245889741cc58b908ea6e164ad2624d431d4d0cf4e42e5151594442fc9f31e61c558cd2424648b8e7)
(br 102
(k 7 23 0x26a4a50918e4ecb792d2ae4f416e9da1e39ca286b89ba5e8b8d1172232a088ca3a21e39ca89412c2514508b92624649092f5341c29b8970f66cc6394526a4e4689612a24649094127e33c9793b23a2dd2509e91943c9a98b26221eb082dc73b266396f28a2e4a087b23a425a3)
(br 177
(k 8 25 0x1425c97545452a6e5bc6396129a2544555927a4c4a881fcbf2ea2a4af89908f26c474b714a4f42e5bb4b44b52513926226e8891d25e9d825d2f244474c91ba16a494af8bf23aa08e741c1622d44d4a11375446393f4bc4ed412622643228ba9223264898aaa4b46e81c5491baac850ac22aa464950dd1491f53d15615612a2c42acb94dc0cd2d13e33c8b8b713b22e2dc4b8c70e2988b68ad4bc25c7d44427a2e441cad2de2647d07e5841845908e5046e91911513220e5696f2c2508afa622ac6397e2c20ad56d372622946e92d48509)
(k 8 29 0x9d97755c98935055d7741d111ae53cbd817e4dd070f62852d24a255170792dc05ca5abba7a2946b89b26a544aa95b29e2558718f67c33d7515631c4ed3f29a17eb58889624bc908dd2320bf16e6bc4f96512e2d49d95b18e4bd0726253c5157b056a5e8a856d374644bc588bf22e35cad91929ec38a4a4212a0f25c92915a27e468d716a4c51115525235c4796513e2848a98f19261c8c91719eb08554532ac2769e855aee2de508d716f2fc4792126a968dd4242544fc8b8a10baa7e9d9212b40c4b70a11e45f93503c96e4d89f212136294d789f9ae1554f4791562145685295b0ee6bc6ba122d4c482b8418f61c44286d23435d650d714a55c8a8b50954b51713d6744f8569092dc2dc6ba3288842423dad14211e5c8b2a924e4638bba522c53b13e838888b10f655c4b92127a928589c2878e7))))))
(br 177
(br 49
(br 115
(k 1 0 0x0)
(br 132
(k 8 32 0x1375b4b08672e65c4ac96f2ca4fc9d8908fa324b595f25a5048e98512a5249e8dd11516e3751908e93d27e979652fe2048ab3a182505310ada6e3043e93249caa85c8b114e584a094b1151749086b25a20c4ecaf92a2a28b85596e2762c4979412969885c8fa888ac8614a114b1f4ac8ad17a2922d9735e445c6507d5b445cacb3a3345b4a8a5e25a8884f8d6254544a292f4c49f85092750433c5fa7a1724b53b09b14a20c398a727e5043593b12a0cd45ce0a9240857c8889712a9b93b0e6aa89694922222e9893d19a12a3588b9025549dac22c26481cca112e5949891114e5b8dd41c4c427cb125e294df)
(k 8 27 0x182264ba94127e57c4a91d22a4445682ac8b8511325892d2822445384591a5d44d94b14a324df11117eac8989754ec5b8a693f1ba25ca58bf28a49c9da7a27a6786fa5e24a444af93b2822b45b92f23a4547904f53719e8e892a5a52c2fc2b42fc9f1f44b9725844a84b5374ec3066792d49c49c9d99237428a8a819e9ba928e95529a5bc688c91ba5844a94124a13760c9289f0e625cc38a71629396b11d4ec25aa296e24a9f94202fd1727c5e8994b4419992d65bc4889b296474475411174445b9552763253113926260ca698133a204c797313157c5e89916e5548e93d14a544a093f1ba49488a5e8384b4a68b124a8396125e5ccaa85f16a324a58454cf1c46b9352764fc5b9272824644c99a08d44521)))
(br 115
(k 1 0 0x0)
(br 57
(br 85
(k 4 10 0x49c3055f23a4548b92509f22a4c4df29615a5b8dd)
(br 157
(k 5 12 0x41c9c88e890a5e8496f172444444b524e12d5e43793145c1bc9397e26e8c8dd)
(k 8 30 0x1072e43c8cd2ca4d4a086727a2129792518e4648e88a864a2e1524d4ad9651362952d29a4f4455251074e463a8a0a2a5a5d4e195b23a8b90923225488b2e0c94242d50723a31caa8dd2824f59905fa2ea788b9be232ab817226eb08d145ca79352fe23c26e4b48e98111e83a2a514b79551ba46445cdf2821ba5e94d27c9e89ba4a11c4191104fa6e584639112621ac27c4d86628a5388f09b91118ea588f0364948308890752c4888f11c4253d125334b70508dd1094645c9412aa9793d2224b44792529a17e6f8dec186f83349c0b945c638bd1324450924a55c968df04fa2e26e5b84dc9f41c2e43f19222e4b51d0b96d48c8dd29a4942545c9be2aa4449297f33e524a68889be565150df63c5646683f2224bc4b4b723d83272af8af8dd1111454bd83316334938d715f4c41d46ea321ba8e88f272494ab94d22a38521)))
(k 8 25 0x22a2b8bf032a8a6acbc8992ca4f48893f24ed99a72fe3045acdf14d22237d83041d3715c1b91e08aa924e47093129a52d17366af812a8392519249c8c8dd2728b93135e5553b28231c25a12e848969924e4358b541c688dd13728445d3110927a2c49c8b523c4249c94d2964d4a0919334445212dc23c44456a122b25344254127a10949d3b2622d68a8a299a2769c91141c16a29445a0e37456883a7633490a3a17e334969490ce544a594d2be53c9a96f22e2dc8e98b11d31c4b93f28a44490a4a6782b5110a537c174e10f22fcab))))
(br 185
(br 65
(k 7 28 0x52885093a0e14941caa93528a585090cf3045a95a24e688228b73344743d96112943c1b92707b2044d8732961bc9093528421e5ba9a10914a33c4245b0c64fcb7a76674c5884af24d4909370bb8f66694d0e626caf92a37449c5ba3212941c25a6696e9c84eccf8bf25243d0719e5bcc194b0b74dc4ed1110f5ac2dd5f1276745dd4731628a3989b23a4843791949426e2f92745411e8495617e6f8e7)
(k 8 28 0xf60c68789b23a60c568c128a1bc908e11ae49c29829a1218551c8394d37c43c43d071522d4568a113621e5283ca12296888c110948443ca695f2de4dc8e9ae2acb710f29a8c8474939292be64c9ba0e5342fc888b715a4a49a93d2425fca88bba9a2ca9ca1e0a7254c916a19a8c85345b95126a29d0f23a5049b86f23249c9094224e9289492728a31852ade2426088895608f4f4df4ec2ae8387b25a4642787f30e52c888d718e4dc9386ba12484879831be8a8ae94b0bf2321ec4ca2a31ca690711547492884a2267c56c4651537c37c9f14d22aab841cb91ae18270a722ee4543d9114841f483a76116474a94bc6e8e7))
(k 8 25 0x27a2dc488bf27626c688dd19a254588c7232b093f155127212608cd1c2878424b784518e4649a9415849f92733c14d49d0f4941c29290945c3849d89696e4c49f94711a33c8f045d0f2549b83e8ab0f6568bf1091c47089b10933c31d311a21c247894a9a88855a3a053a1e0f6aaa7628243cb713b474a591716a4944784684891e1023187b23a4fc5284daf2968b08b716a1cca088f2f2a382dd0f63c4942c4b75342849d95113b26ca399f27e475371292b216e9893f23a8a89da4e01947d18e52d3d0ee9b84716a5848a84892a3746888487d2b44949b9424c42844891e2768b99e83852839a2e6f8e7)))))))
(br 157
(br 131
(br 115
(k 1 0 0x0)
(br 111
(k 6 24 0x1cc31c9b95d28a4749324a52494850a2e2322843d03d9422e4a88b324a2d9390b156426c4a8c60ae1ec471551442845d1171942c4509922862cc6b26259c45d4b)
(br 132
(br 91
(k 7 22 0x11a284a1a5a4c4a39510ba4786e98e4dc6154b163594a29490cd2923a49784f19229d1d0e95741cc25c8f45c2d4aa94326e868a189695e29cc18c922e1b74750d0b5192cf9630ae11e9f85797a25a638dd5ec3245089b15a25c6e941126948aa8e90ba2c4474850ea334b28b514e58413ca113d4343a55914d52d0f)
(br 52
(k 7 27 0x5d1622329ba4e2649684645288d0ba1d45e96719a64cb194b4b5611821265953109b33c25a294951822351123a07b5545f91d2b41432323da4e574a5867a5a25a888a510a47595024c9905517e0853d2b233424d9b0ae18d0f19e2f4468aaa4e0ae4b856a3a4fc4f5314a424c2556514a5e4428bdac22b4a59374bc2044dc9523a29c5e96a29626e599432c626e988c295a296caa2e0b513f14e5f95a2f54510f26e748dd)
(br 39
(br 139
(k 5 19 0x52c50c5f85308619c1984b15e22ca588f4dc978c91ba15952d2d12e2ca3195b)
(br 161
(k 5 22 0x5dc5dc949ab28e96949145474b39652822f49b95f33e0ae498b521a2c42852f0c625ac9931)
(br 135
(k 7 23 0xd38599931623a464cbf19a0fec1aee2e62522c4264588a131a2f4248b911e598a51b70bf4a5735dcd98f6177254a091d1620ad24c5532e1d2528b52a25ed370b9b4e8c8d38748b31069695123252486afe09369c6329630624cb9a7e18e23c5f9932f665ca59592fe17e22c4988d2d652cd994f0d620c478f61629f8c98ae11e8c8630fc554a08b105e2b4a48a72321143885eaf2af84a4ad91911e3d85fa3a194588a52ca5845a93713629d47)
(k 8 29 0x1ba4189328a29c59931059af624c5891e126232599721d213249a3a23224c6504b47f15eb99b70d656cae89b26229cd594516620c88899326564338932be2fc731650dd2d4be8732ea514ac95d296868166b49922f65549e8bf4b45cc7317b4741063d8730ae4bcd290d0ca294a291a1923189732657c6e9414a414a264468832ba324aaaf6514948aaa1a374a093111d0ce3a44c95f4b48889333c192bb8b11722b49791d12d1d43294514a2344d86499e57c538dd31c23a4bc5a5192624442cd292b2504cf16224d37))))
(br 208
(br 26
(k 7 29 0x408b1262c18bd2d54d25a564948952ee7042299b1494740e95135a2343184749797f2ceb196129a5e46391127e4b49494b5143748eaba0634bca715d3a42fc98842a3228a968c91ba3d89692909694a8c8ae9295dc429510572d42d50d13725aa28a28e9475850a894d14e5ec878461514642f6b0a5a3d94517a374474e90e944421a87a52ba88c8b1a5e0f68688c9722a28b9451ba25a988a2a3a3a565)
(br 65
(k 6 21 0x59449d4b2d257cac8a6a1e294ba84a8bf4b42342546b4dc4dd410939326388c8f212a2944287333421aa4931232588ae95a2922c486a8a262888a894910259c669192ea8e8c293121a2ceba91d28a948dd)
(k 8 27 0x8896915a2bc6e8f62329385ea7e2ca5883d94a25c9b95f0a543c29a1ba968971ec6091123a67ca08bd30618c58aea5145a9932c602da7e3f95f0ba232282da97923c3245898e25c594938b52fc2e48c8ca306c9832a1a14a8786497a12a3c8dd14d12f474ad24c5ecb18ac8f22cc528bd33c4b48792f1614a48e9272c625caf8b533432225ac18bd2ca59c64ac629cd787b232374668bf45c2f4584a50b5594e9062d611cc8690f22224e5c8b9ac64dc5cccf28a2ca58da31272bc4d93112e45d4b12721a4a48c91d15a14a88859a8a304c9866d3723a8b8a29611ba464a69491614c4bb94123a2349391158c50c4b4b305649c889932c63057308f1325a8528b515a2343c9270a63745f99e137222b190d0a14b46e8c72822828c96521e12f2b51d25223226e5a91149c5846e90f1222c4ac89915a529262ba2848e93108f4b4639d200885)))
(br 65
(br 103
(k 5 12 0x1165083f87926c2845d15a17e5985fb3e31c2349399a1662fd2911919a8e84b488a7a2fc6697729645d93)
(br 139
(k 7 23 0x11a1925896558c2a8b514a2042c4478ce29c9e8a288512a5f82956364c6e821a67d6335e64cc197b29e3245e8b50929b9b710229d4b0612d26549e83325a1f4a797f25c28a3f87e0ae3983195e16650c7b0a2ac61ecae92d2922fd1d)
(k 8 26 0x11d1754b42c2bbac618eaf8b197e232a899f11d5142855d0bb962254a696129e5750d15f4fc1628eace2aa13d0632c465434408a10ce25c4f45711e59c11cc749c4f486a6210d14223cad13265c2e9652ce64ca29752c253caf91127eac843d4123a25ca884d97e374509310bf50ca78aeace57cc9848ab231c9f9454a4932f61ac6694b04895a2cc538a112e0fa47887a921292fd4709ea52668aaafa17ed984887e2bc2cc4a94a21e2856104a875324a0b4625aa28b09293462aa86a7e13217e2044790d50c8787910a2f4b08930be2445289715c6e851c1f92d60c60d614645548c94115e594a692d1622948890d4c460cbba9610f17e2349515a434bc8a8a4e5246e8b09750a28c9410a297e8e8938950ae5884352752c585115cc7b)))
(k 8 25 0xe62fcd38b132658ca58b522e22e9b8bd13615a17e4d89933c2345a91e1322fcb307b13249cc904a9922f44699126e172588c126250d0d0cf15a2c45995114aa284d8a517212a649313269488cabe1a721a634af91d306318bd25231cb992725c3244c8a714a1e44b88d16a58d3f1ba1d21329e9492325e44d88f3322cc868c90b34a45e8b112e3045a93743c2042d4b11725145d432a6e0ca164948711323c85d2be4b44dc5c945252b88574b94445e89384698e2e4b192a3741d4428a516a464598ad1364a45c8bd0b12224aa1e16a2c65fa623a493))))))
(br 135
(br 61
(k 8 26 0x122869831d229c5098549c594651190b1434388d11420dac8831d552ca5a4aba7a1a41948f0f211e31c911d28e886863a3a3a8245193340552655529a4e4a08e90cd1952d096a4e4a81e51911a52862c791064e4bea222e62842845389712623c8c92a1d4a48669a23a44290d58467c3347517560c548b309e15a1f51d27e083344550ba1664a8bd0d12dc234850d616e24c790cd49c25491066ae624c5494929431ccd879564554968668a52ccad88f05e16c42a7a12a3886689e966474c915514a74a52126142d294d2324f45358325a62c24c5dc96ae639816d2d50c1d252a3a286388acaf224e5885896625cb9)
(br 92
(k 6 22 0x59a5a4644887d08a1d45895914231c4b8a517e1942951d0af3a49302552d13629c2d8b31424344b91d23c4b01e49311a9b98f18e29c2855916625c668bf4a4388c1)
(br 89
(k 6 21 0x23c9319212618e2fc748752aa55d7707e2d51d17a69c18e4986910625c6486b2b2948b993f29655c3e9a718c24d190748bf24ca595726e1387489b57c39850929294a38cd)
(k 8 28 0x14a13226e2fc2fc8532a1cc2192d4747492617e2952711d2042fc690b5334284d10499622d48f16125c162869390e60bd272234ba92640849a32294a08ad25a304888d11421d41398b17731e2945f863102304688a121ab08aa89311a6943191d1422f455541192949472bc2d4a7024c8f2964fc889622a49385b0e617c3898b0d620c1983f0c65cc4b8d115a29c6698e0e90ba9b98b2524b44094b2c21ac638a70e91e4668d111e254649222521068c84c9d25045486895e2b4528cf9421ac4b4539192529e8334831a24645097360c1d2aa88516a25c41a2223a4e4545432c450c4e49b9628683c973162235590b10b4a7a8e8e916a49850a965b85d42b85a5372ba4e450a3a57c5b88c85fac22952d137564cf95124e49863ce90811a44189711a32424c9531a564668bf282948b09160f2638408e919a2c49397a3049b))))
(br 150
(br 147
(k 7 21 0x9504992a284990c74442e94d2824e46084a8c90ca284cf02bc6524ca58c714e2f4668553445c83053d5e412626c608cd22233d551434e48e9411d42726796a0f624c50888a522f2528b50ce4dd190a1982a28dd09b9422d46e9d22ce62cbd8a13065943d89b8e651525)
(br 136
(k 7 20 0x8d1634f414a1cc478b92547b0974fc55459831c791ec3e98d5642cc8b94152c20c8b8b5286358488a72dc126b18831661c44a9360b52ea5c89128a1d49287d12e2f44c8ba1431ecbf0b533c2bc4c82644793d55c9312229424da72960fa5b8579a22cc2e57317a132928598a533d770339192e44b8bd9432c6469a528a2c624d3d1455542f21e4318a714a5eca59452e4aaa7e0fa5f85c8e2079295251433452f04b8b52e4154d1474474e9)
(br 160
(k 5 14 0x5149884dac618e9f8b194a16639850b064746e9432523a45a8b9)
(br 140
(k 8 21 0x3983392652c58c5f8c70b333c19c93296b2860c831723d86396e0f6668c18b30418f624c578dd2542cd8b2b62c6358b18e626c8f07b0e24945c9a72a29e82948d1e433c6e85998e2e4398b0a9654473cb3aca2965b8b293f6dc1c49fb2624c52d635cc31ce905c9372c6bd8c918e2442d42d4c90a52847318f2344b86316e1422cd1717b2f463c4b9262aa5944895f2b653d670489269f8d14bc2cca395b2ae4bca78b71d254452a520ca4e4aa8c714a3a51d)
(k 8 25 0x2049b82dccd3061e45488d31c529430fa304b88928d109b24a66875182294a58954c424d3d11d33c4c41ec4a8a92ba1b42c88d23c408335253865542722a5250ead988d10256c9e8a72e660ca198e5c4c90a59594dc3d9432e22344094218e55d291ba3a41a263aa22d45ec3a51d5144e4ba97208d52c2cec19472fe34863102334ad85728a2e49c92f14d131544ad9452ea14eac8ac979262b28545771e418c988469726689c8508d62eeada5eb198b1371720c623c5fac24c41fc4b8ae4f4b313d0a52e49bb362ca4c4498d09664944089911e56d57059ac23d89b94547517)))))
(br 147
(br 73
(k 8 27 0x5685f81a9422d458d3d2d2464b904a97e14550cb993737ed798f0863228c8972bc9f8568869653325c8b527a32492b3e1622fc4a9361734642bcc91bf2fc4d8b559c4344d98b286544949452822d4398889192e52f11d0b10b923aa88970ceb2875007b5e5a82198e21a575110a69729f8a093f4a4504af169495830b10369192b62a45e95727a664399712baaaa1a21a19c5788f2e64a88691a62c1a24aa520c921a57a8615ea28970bf2845ab2a1722d4e911d2320fe948b90570f24b86715e3926394a0b9464c183f0a626c388991a2104a18a11d23249102188512a9b85c97e2642e45515223c3388892521a59c7488f2bc9f8a0a522d45d)
(k 8 20 0x1ba2a29488ea221424c88d1922fc4b90d10619a15511d510e62a24a88c94a19c565392ca4442450d02c5552fc534c90a55044b95e14a464b902b813b4e418a725e2e45fa7e286a28dd1ec6086390d16a5aca6939296136888aaa3214220ca19591ba52886aca1723d9450834a44f48689e972294508dd13d33420d191413a44654b2b21295752f544554a288f1222b4528689426099e1824e4478bd10d3246694118e2a4538b114a4644b8630f22e69f84895e51525))
(k 8 30 0x6385b463ac65cc598910e61f43da321743588c99e0639661cc579ab32655cb18cf464cd0c7564059b168c98ea581ecaf45ca18e90cf04c9021623d8cf494a197e11719a5345f94b19e4a87b2e417e4985f97222e17e498830c769c479412cca19730cd1d474a3a17e1662cab196109326c31c469632caa58b197e16558c58cbf2e5194bc23258c9891709e194b92ae52c4b8bf19229c5e955136264588832862b4748b72fa5a8a185a89710658cbea324c442955444474464b11952fe4188e99e5dc5b87b057962d19732b21369285fa962329884a9722324fcab94b1955cca39a52ba2148e9592624684d8bf2961cc5b96a50d0d0cf2222d4a395b2ca17e17e5e5634742189115e305451251a22b45785dc7b2e6aa892a822445c84fcc9334c98b71d2948dd)))))))
(br 135
(br 115
(k 1 0 0x0)
(br 139
(k 8 26 0x2f223cc284327a4dc15aa993925a2e490a9a16e1184dc5b9355344c92124e2a68e9060a8a6e4b55356c25c254232ba95954d7916a8885b94208f12d1ec1ec9915aa693535c22214b54c7b19aa691d1cc4442553962c0ad54d3d2d655ca58a114b464a48cd16249c8498f242474a505689092d4f48c96916a1192958b0d723d1121a4749ab062a6156528498f66f8a9842a6e4b4908a51424d45c98215d4dc9397d2ae60cbc94f2da5a4668bf1a22e43053d09bb369a842a1a2d426e608df5942c290a222428e8688ad21a156a48bf1bd5845c95308e94a5953716aad85c9214e42c2284a79bf1723d90d10d4d42fd5315921a4d5372ca3354d50c4341744a8588bf4dc9085891e2845a8d710d534398848de2fa5e82c543294ad0b514a888869112044248e89ca1a1cc40a3206f444848d719a5bc9a96523a194508714b42bc4d50d15a2f4c10a52e44f41bcb137cb3)
(br 61
(br 140
(k 8 26 0x2521092b44a4d720c9395718f56c0ab4849a8a560cb70c71cc6f8ad9d209719a6cc9f8cbb0635c398ab74c93b5e0909ae0cc4a9262bc16231cb720c488cd11a4745286ba5229a53811ce92d64e44790d49c23cb91212725546f91111a6b49391d1cc2dc888cd1be3a44a94f56c434568418ae9fae61061cc9f8bf2ae56c6bb160c753474841a5218ecb8d72d614c5590d27e56cab8c60a13164188ea7e25c299572b635835cd393912a58873165644298a729627e5f93d14d33469cb293d17e62c4a969614142d38d612a534a510d11114c9a9793165940593955c62d2709394a7495b54c3a4a488323a066588d6a7e334eb8bf083162c1a8e27224c8889694a37c24ce90e92f46685897e324b3)
(br 144
(k 8 31 0xcd94f0a51165f48e9512224e4479572ee6645d56124e25cb293f2f24d46090915e5684291d25a6d4ca9771621144686512a334b289726a5cc9f9a220420cb0a520ad584930a129e5981732b43494aa18b724e42431cb311a1b43591d0ca25250c7d09520411c8f15e29ab2859af23345d4711a216e9a8529820c72b42125e46095a5587d1a2334854f410606153575424329651434745fcb332a29a6b835d7511a9c8849828684788e8de584e914319308d614a68a19ae474b289315e5688121a2ca9c83a94323c6684ca7a28625cd10a695e2942585f12e49cc10c714214a429413a549)
(br 142
(k 6 20 0x25cb14f4a516e34450c650652fc3a9350bf21414aaa94310a4249a93215a5085685baa286929056d43085434bf4e424e5682cd9f4e45c8a535aa489c9493346f853c6f2b64fcc794927234ea19770ae2c4e9)
(br 148
(k 7 27 0x25d5529629442810a22a1a608b0942344478c788b15e2946095a088906bb97b18e18c939472d256c294730b623cd38e9aae12a4990d4f42bcc9056a222bcd395728e2e4a084f46b29c608bf1425985082f2dc1ae9e8b915a2848684d4ab17a608c91352dc428ba10d2aa16cadaa65045096b12653c7919a24e24e4c9473a452c24e529d23246b96b5243a4df)
(k 8 30 0x15913d4342b5111655a4c1a8652c2b6444ad2ca1b46f9392542c4ad94b15530553143222b98a992e0aca9aaa8d72e64f49c8df52429a304b595a2b28894a2aa15e529d20b94f46b8831262cc4884a8e26144f4bd0fa324548559be2dc60837d3d49c1944aaca0b9254389a21722a4939432fc1725f85f8ca57812a88aaa2ee5a441a7a23c649571823c8a78598450e651c938d715631c32a7a2eaa68df16e52814c6f8655545789716e304a88ba97e23c750df2842545e93f1822a4579d2968409852a23446b96d15a2c4a490d33e292a59090c14f5350c71273a49a8b733429a868d727237c5f8cd1d244485)))))
(br 91
(k 8 29 0x29494b065dc9f95927229625214a1369ea224347908a23c1e46514b214b28b508514a4a4b28b52b2a88a6a6a2329c815d372ae554b78b52c22a49c86f11e434b10471544a45889b94a29d0909121255c948a54fd5301e4a4a96a998207d07d55c68a7a37c9c93f142534b0a5a30615e4f55317418c07d2955318e344b48634f4ad9491be5ac8693901e4fc548a125a8e88c89ba7a0f2948c295a4e49a97923a3444790d1cc53427a528c1af2284a48c1a1a1629c91d20cad95748415a336194578d72aca78c70da5845aa422b65890d0d7534479391214d44f52d2d2345430908ca5949c92d0ae5a4a68b4a6e23c9f8c73a4132a689693f058a32a68a71574a46b8a554c23c730a53a4a199a1392b4c18cd11e1cc464af1364f4289431d235c1361f4a18ab0aa22c3989e19ac18d753493)
(br 75
(k 6 20 0xea4d4b28b302b5545a8651272522e4909652321d49691116a9c85991d14a35c5890d214294791423349302e23c6088889318206b4a49b90926a156a68c10de2969389ea5a4742bcbf0ad11e4349a8851823c8cd14d53)
(br 85
(k 8 39 0x3040c10fe2145a95724ea08af0d6594a50ad444b4856a9a554a7860ac212a2f88f1622fc368910af4354310d54c28418290953162585432f237c3888f0a994a2c5550af4345fa121829c8244c14d42b4a99ae0a5425931110a109e908910e24e4868bf24c304a18529be4e52d0bf2421d4d115515730414c831ae23cb59411be4e5290d70a51aea68df464106434d723230415a8c94a51c17cc72929f84e45f14a2fc5093d09095aa18df1a28e82993d12715508f49c5654314cc11161fc37c730be46422c4a94a2c44fc9313f474b9)
(br 96
(k 2 3 0x2943c8a1)
(k 8 25 0xab85a9d226e0de59490893aee26e54d293a49682b420a6ea18948939265794a166c982cd110f25a44288135c0fe2bd111ae55c5727224e13c2386f1926f8bf0258b32d22bc4d89535e4b4c98c9942a996528215c5a94e2c22a60da8c8ad16649cb08cd1d25649317e29c24c6b84094a37815c278bf16611c9315a1bcb1242a684a47486b9be4986b90215e4583a46f88d14264cb59431029b89e1ac1bc9b02e0dc54ca717ead88c9272b2424648498d72ea17c3488b2123256f2c24a48e8b10e90ae2a4588510be3445688b02b59f11d09142324938af13635d3711a1665391e0b514a15ca6874a4e35c968af17e49939232142539350da5c82b4d743421a1be3e895212334b31022445286b0e63444d8bd0df2345384c8a522c444bf19214a3c85f15a6382947f11e5d4508b316231c5386f08f5954705c92631c6891911e3249a90d0d719a3448ca420931ae2f8c70de5689494a0ad24d4928e29d3f))))))))
(br 139
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 156
(k 6 21 0x868d72ca8c88d0bf5dc6889a9821594352512f2442c4bb99233c9082cd0d47498819525437a1a4bd1916a5649097717e4c4608d128a235112d24b466943)
(k 8 27 0x59a960a115a2e447ac217e598529626091923a0cf182a6aa60b10b123c8687b534c196e1664642b48c97f2962fc730d615952c8ea1a2baa493127a53c54d650988ad464648a106b33c5f8c15ec1cc2996e09b94b5ec4b94554cc1b1697828a2fc4293d2924c450a6e594c58ae94927a8e92d19226e47a5e0f65b858ade26eb89261624c45e498a7a4bcc18d28950fa23c8d12d2cc52cbf18b51426eb0ac688a1229a304ac8a98ad14a52c88a124d4465851a24f44652d1929385fa4a232ab8a989a92d27a9b9191192cc54c7b24a5242c650a5e1ac649be0c12425e4a98cf1854c4a48bd2b2534b68d14dcb285c90d4d42b4a78ab2b24845f97532a5949e8c15445251d222494be92714937caba8625e0731c44c8529424644a8479060d25681cccf4344dc9691915a4f44454b2cc15a9ba86848d715155cb5))))
(br 147
(br 104
(k 1 1 0x111)
(br 132
(k 8 20 0x23c408a54bd192864b45588698214a948a1a6e0f66f8e913709526eaaa220b28e730442a922f44a89323231c1ecdf22208f26e508b53a494897a1ad082b4968a5142a18b514315a0f2528992ac678559670a55fc4793718eb18a1a2239c830a49652ba2944ca5e25e86856a862ac555110a0aaa434cb92f5642acc1296232668bc94926e748df1cea9806c568cf14a5fc5a96b30a8c8a1aaa29a9b8569824a46f91107b14a4dca19771824fce91ce348dd)
(k 8 29 0x3a4c18cd2e654c67a32234418bf12e1e40b5a6eb9983444494c1a9a26ea18a6a72272222679a72fe60c4e54329ab18a19374f416325cab52c17e44450ac69784994d3065943d8cf11e2caa88a690654c5ccaf0bf615194345348894327a20c4695116a2fc67ad212f1325c453a1a2844d8cf17e52c8c9692a26489b8cf0f62fc26d4d27a25e8c89c99250c66a42232a082aa2aa5c8ab16a52cacaa617c54cd72d62842728e94d2b22d4931532645fc831a72bc4bc4e455a22488a48ad119445831850fa92a1a0b123cc90af232335212d25053f07b0e94452d0129464793a4398ab44496921294738dd0578730ad14b5cc9b9a72d617e4188f0ad2c4909561532fc3395726e5ac3788f3244d8555532c62b44b88525213664a5e0832fc508ab33d0d13717e214888a12ce3a4ac92150c2fd3d2d2374a092d14a39cc1)))
(br 65
(k 1 0 0x0)
(br 85
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 151
(br 111
(k 4 12 0xa68b31ae29c638bd2528c8ada22474988c9)
(br 146
(k 5 17 0x869750f21ec608b72ae25ca693f2be5049691914a35d21)
(br 170
(k 6 33 0x19e2ae35cd6a322fccb95d2ce6344885f9192ea35c2189129a9f89fac2344a08c0992594948c11ba4b539119222a79510c15142c54927a4c4668a52be4dca191d)
(br 132
(k 8 28 0x3742425a8b926e31d4d0a557458d450c1a8a1596845b94d5e50d2be26e4b4991192422655b14b13756ca095912158466c4f2a2375750cba9a4b4c69612b6264af9592ba515530e9262a18a2890a1aa488c95f08121abaa7a2422644850d16e57474a3a1373224856312a50c5f931444484aea9e074b4e8c890a625dc5f98b28665ca79611ba524b3aca131484434479410ba31cb28991923754d10d474ae85ca5a51488a7e28a26e464a2a1a2421a1514d79772a62653716a6943d8a5634b493111914e2e4a99b726e514bb8b7534254bf9692a62e498aa213758cb4a7a2329f82e56716e57d95191119286908e927a968bc93d25a25a8c9511193251d04aac215a50c5fa7a4c43d93f4442b45288d1662fc2fd1121a638988638e92ce8c90d0c72fca1aca3757b0b0a6e50c43450cac9d32be2e4469cd38e644b998b2d2cd89694a5fc434cf0ad2dc4b98d2b6ba860a624fca291d32a37529)
(k 7 29 0x1631390908d723c6389514e4dc9b2ca2ca568b74644e44e5632eaab84d9575745cc5509b05115a8c8f209926cbf05645aa422e6b28bf14e25c9b3240b54848c8bf0fa458c92fe234d58790aa2dc332378e6a583798209335d3f19529616ac692914e304b90931722549104b96717a325750ca5f44a95d31a4a460aa61770b10c62dc4993635c5aa42584a693d2a62445c93f5142cd431ba8695f)))))
(k 1 0 0x0)))))))))
(br 161
(br 115
(k 1 0 0x0)
(br 131
(k 7 29 0x6eca52b655cb495125a334b89754dca694730a04dd4d11d194408f2304aca4e5b4a48a0b4a5d49f8a0a5a51d0f09f25a504baa5221ea584a4a12142925d52d2fa5bd9512d5942aa2eea4942574c594b2125a4ac96516257c63a2a0ea4a49bac20932e4968cd2d42e5450c74f44b45a9590fa2445293d23a4a49b9454bc9c931)
(br 104
(k 3 7 0x2ac6095b19e5149892f)
(br 138
(k 7 41 0xa153c169285a149cc4866caf605533222b40ad54c928f25cc3ea222222ad7d093942b688b18224e3348eab2748b31ae879091272d4a5821eaa8e129a2b4a394929662c968cf156939721c2475392424c42ac5c8ad3169f85698e5149a85aa5e23c9483a52d2c6424bb8d728a4a498ac220c4690d2822fc9b917)
(br 103
(k 6 27 0xa59290e14dcaf92f2ea4d492841a1a1c23c8a312a2225587d10d3244bd3f117244b48a5142334b995525a5048e927)
(br 152
(k 7 35 0x49414e938a111620c4685707723cb486528a868ababe2e4c58c710d4a42ee4bd214dc21450965192234949690ea2446b8b912a294af95652c28a8697d16662cb78c714a4a4b489524a52d4f26a2d4a98df2724fc10a9ca225849687b16e5048e909)
(br 89
(k 4 11 0x1690969b8af24a4e49e88e9724a4a2911)
(br 91
(k 3 7 0x294908b51263349286d)
(k 8 35 0x2e4708cd2ee26e8486b0ce1fc6b88f14620c5a81c2929a524237d0f0ca424c594b0a0a42475372c222ea28c71174a4978b512f2e44684ca5a52829e27c49a9a4f4b68e61dcb38690fa214328910a1334ac92514a4d41e51d27218e9f86397252c949452ee3d823a849251462549e92118e514a591725216a4dcbb8814449f94a4b4a0884807b43d5318e74a9e4f4a592125214a888b53165149b8ad10a23c4c9175344188d1252ac9795b49c6490d1110708a70f66048e98b2fa92911052a4e5c8d70b5254afa1e11126ea695f2d252cc59592c65dca386523aa088ea7a31c4188d19223c494ab2724d453c558b923a969292b61d290893a1a21eb0886a5e45c6d10f0ab4fcbf052451d2549cba8a52b224e9087511a52ca2893a5e2428884fa9e24a3295f27224aa09610ab4a4a987d13914552421a6488d14a53d272524444dd212c28b88b852a522ee90a7a21e9f855a5a708a10f60ea48493a124d4c1)))))))))
(br 165
(br 65
(k 5 20 0x28c692a633c5893715e25d1706f14c968a121a43ca085724e4c4a697f)
(br 159
(k 6 23 0x17a42490849c974448a86f11a3245b89b92943c43d5f1094d449d53166212a3883a6213743cab0a099a2dc568a71ae2cc5f8c91462ac83a4a39c384cf10721297851a1a14e49d19)
(br 104
(k 2 2 0x878cd)
(br 139
(k 7 28 0x2fc326a99811ae40a4a5e4ae95b29e2845852f2d6214b684b5394642b68ca222d2a389295a1614e53d092946304584b925e35ca79792da4f4568855142e53513d1ae2b4b592f4dc614529450c94952921a2c6182a29190ad4a5210b907e55d0f070d8328c4f4b18c612cb598b15a15c5786d0a326527)
(br 138
(k 7 38 0x8c92728e408c72fa564928bf24243c9c858c848a52e24845a9d26694f0c74446b8dd1074c49a94112f514384979722a6a480f29389943cb095b0a153c428951221549293528a4c4709871665d44588ca8e2a4968a317e57ca08bd11a4246792f4a4738459562dc86937)
(br 85
(k 5 24 0x9487b10a54c5a899162244a39652da464af91112953ca08af10f4e4b194526a4c49292d)
(br 135
(k 7 28 0x282554a489ba4a5845553d0a78c295d29a9394a33449c851495d453c9514d494a0a5231c15924a52a524dcb294119424aa99372f4494509621724f4b527226e70892abe2dc5250d03ea52534a09252de31c709611374248694f2b29082953715b4f44a8bf13622c5990914d4844dd6b2725244255f1723351915914d49c609391274446f99316e2cc8492121a41d471534d46b8e7)
(br 91
(k 2 2 0x1dd37)
(br 115
(k 1 0 0x0)
(br 103
(k 7 23 0x8c92113549ce912a9b8dd0f62fc4d8425272e441d6f0e131c51844519116304ba93534664c8492d4a44643d89f2c24f49487f12a2fc3b89b54c41c9388d1922fcb98e626e598b528a12f4443b8cd0f628c83a721c2928d7)
(br 156
(k 5 24 0x385191922c4a689915a2545e9352922c2379212525dc639630f6334838dd1ae4352f)
(br 175
(k 3 3 0x2124a446507)
(br 169
(k 7 29 0x232534528ad16a5ccce95726a2328884b9112ca9b84ba4a0e6614992c27488ca5211124a2e45098549c399472c255cc985d10a5fc3d8992ca4d46d1824f4a497521a1354645a89b1525645f86d2c24b4519552ea5246092521a4452f16635c6f945)
(k 8 32 0x8ca129b8c911a37c3790d09a9311ba4f9212324f45688397a2642551115e29c4d5731112c4519b311a594a087b28e2222845a93d2ca1eca38bf11a4b48c972494444c706ea0ea2826288a322343d8df146524a293518248484a5243527051a1a1324352112729449cbf057464548dd10d2cc424a292528e9684f8974443048c9110ee29c3c8da2122645190d222c988caea2fe6483852d242444be9450971465d50d1521dc9bb1a11924e708cd1ba1b4989252921dc9b8df55454493ad6232cd8a28f631c4246ea0e35d2f11968c42413e444459213a44d52f1ba26d371462bc5f826e848b517e2348ca4e4b4b91095bc6b88398e5146f9250de43563))))))))))))))
(br 169
(br 111
(k 1 0 0x0)
(br 138
(k 8 39 0x12d2054d28e5645aa5e444668973a45c8c72ae474a493f16e2ac9c85249689f2f259cb594d49c599112da2dc8e8534a48850fa60452911182204e905359c3d84713929c4b8c71622cc9f8b916b49d4f15a879451a21825253504b46697153c25a87a4e584b6981095694ba95723a1429f8971a14649a9393a46794514642497a5212d24e2b4b68951225d49f8d11825850f22251c5595727228c6796328a4bd2509692e4fcb08d12f22cc468a116a988831263747394117e4349b917)
(br 156
(k 7 25 0x1611572fc879492aa4dc428cd0cd27e2e4e91254d44a48bb02182a282fd1124a524a796728e5bc6393f136244688bd4c445c989912fa194648339114646692d26a374aa93f18e97896aee27a6b87096224a2b43191919e2d4ae9452de53cbb9412aa5349e93527e4bc88ac626e4a84dd2d0aa61c43d1910a53c5a9492525149a8672c64fc988c119e938589250e619c5787d17229c6689f2c626c9393119e5149a92f4745190d)
(br 91
(k 6 19 0x475372925046687543c23aba94d2821c4aaa7e51c14a8e83b27a524a38a713656525060a1eb78b52ae58ca88878651824a48c91108a2445a8cd24a33cb1a5a4d498945)
(br 81
(k 5 18 0x1111474252714a25a9889528a5949a884a924a49e83ca4a14a5a85a9325d4af8ab)
(br 151
(k 7 33 0x9a89aa5a564a491d27a10927a2a436947464a53a413158ce94dc4c49909ba124749e8c72c25345490a08c942749612b65249e97b15a33c4c8a92b25749891d2d425a848d1302584638ad132524989275945949b93d26a4b48eaa2554609572522fcba92522245c4454527e3244990d)
(br 162
(k 4 11 0x92a7a1825f8a50f64a48491d4b466927)
(br 147
(k 7 20 0xbd0a6a324b88c93f2844b53709b33c2a84ba4a232428c59732da29c3d9850e64949f94715e528928a126425a98b2a1720ae9b9314d429488867a328e896941524294ab96b0430f29289ba8261ca78a492515a2bd4d079154554c10a54645548894d4244dc2a99524a4a89b9551375343054f1491eca0a5a25aa3a1e09542427cb90e65a8dd)
(br 152
(k 5 22 0x13727a17e5c89b2c233c45c8f19a5045594d1d25246393f1a21ec4a96723a4252d)
(br 154
(k 4 12 0x12504ba1e564949471ce3743d8c123a4253f)
(br 142
(k 6 23 0x1412525545286732e29cb395b2ba10925c558730ce9b89f13619943d3d1552822cc479af2e662c3989b13e69ccb86714e5757b10f5bc5dd5709baaa9682950f252494b789b15e4f51916f52467963)
(br 160
(k 6 25 0x66a1e2ac4b9552ba7495728e33c17274a7e544494c10ce214234bf15a4446b96304aa5a848a50385251068796221e5a8968af21233c4198130e58d3d)
(k 8 34 0x25204ca2e22e9e8ab14743d252522c25ca5a182ae8678969729f8a394211743ccd0a4a4a8686690a2c45688485754753c4b96d2be2b2928a7ad210916627d2d2da494b28734dc4251110f12e594428a527aa499709729cb388498e2e423d6f09ba52ab88796a58ce90ab1491628b82c48f2ea574b39614dc4f8cf3264f45a8e90929c2b589519a425510e912d4249296317e33c9f90d19a5244b51746422e15945d2523231cad89527e2e45f9094b46713f1474b4b796929265c3345998e0ee9291916f59ca886712e3d80e94b4b58ad24a20c5997953cb690912669d0f1092529b86714e0a65f96718e29e4a4b28851321ec928933065c4688ad33e60549162061d0f3a52d1262e4c59252da2c49f8cd2928c870aae2129e887ade26ea889fa1a33c6b8e72c645d4d)))))))))))))
(br 173
(br 111
(k 1 0 0x0)
(br 138
(k 7 39 0x948322969474a4beb2a6ac9f894a22554b485698e748d743c3a519162142519092c6212978a68b725c4bd3911a25e5a88e9560949473a49f8b111a24caf8d719a46496a1e4bcb92425146e8bf26a504988e721a45c9b927)
(br 147
(k 5 15 0x8b92d2424fc368ab18226461d0d15e2aed19631474e487893)
(br 134
(k 4 14 0x908b32de4f49f95512661cb195126a5148b8cf)
(br 185
(k 7 25 0x3744251d14a554a09511361bcc29493a441caa8951264653f17e4f4609112422cc1722dc4dc94a3aa793911e2d48889ba8e3844b55f11d4641d251d292bc4248ea4217c53c9b1611664640f8a718e4444587b0de17c49a7e18c73a1e4d423a31d092ea55c212b1a424a49c87716e44451a5e19e398979ae1373a545)
(br 135
(k 7 29 0x2820bd41c29e83866a6e5086f0da17a598a9182968399562b24b866a7229e5a8a792229e4d88512d2829089094a22253d6d0b295e252cf8a52aa9f8ca9552ea51c9f9722c4574ba842a9e5042a87b366654c296527252427aa78a9102524a514f12e9f89b15e8e88e88ea9e4e45794d1392542bd29282614aa8b52428c8e115f35c73917)
(k 8 29 0xa298215e34a2e1829088c921684b58b185f3666846b99f18c558e93aa6ecb68d10a361c5154712d4a4498b68e92de53c388d10a51f45c9692be146c3870aaa172a3870a3211e4dc5c95f2aa255311172bc4889b1ae22e4c46894d2aa25a9e8951624bd6328288853ce14fc5b8c711141c41c5153f262554428a513653c2a93d26a2ad1d11d18b12e2c6838992ca5248ea5e11c4756f0b561c8895f11d51425a97a7e1bc4bcb913f5544fd471568488890723a0851ba8e9590e64c44a9452525ec908bf15a5344d8d72aa2cc58d1115e9b97738668c4bca31ce51d39)))))))
(br 177
(br 138
(k 5 27 0x1090e650a5e4e4b88b728e524a29252424d45c9270de20c4691d1563745f8e72824348b937)
(br 111
(k 1 0 0x0)
(br 91
(k 5 17 0x2ca2ca9f9452222d456884a3229c4d88ca8e154529571564d492921)
(br 85
(k 6 27 0x24a2d66085718c478a690628c49d7714a33c535412c257ce117253ca29110e14e446851d270da344508b51724d43a8d72ee4844a89114a33c4695f28a5053112624e2fc6095f2ee5052d1ce47484917)
(br 115
(k 1 0 0x0)
(br 134
(k 4 13 0x20c5189749c39892a6e2b4599612ea5549f945)
(br 99
(k 6 27 0xf24d45993f26e8c91d19e25a3449394119a4645c9350ad2c42288392a16526e8488528a444488d71364e44997a24e4dd770b3162464498a726a69cbb92f55c9288489548424d6b25ca783ca8e2944188d1ba3245f86f)
(br 155
(k 8 33 0x838a28aa9451022e2a4a124f4b39312ca8e97b30a27a9a9472c255ca8884a422325a8c124a1bc38455c3ea425044a8b117224cb590923a4bc8ca22374468c9106065484508b929227c5896145c2ca908e91a24f4588931ba4bc64859a32254aa9254e43345e8b914a4847090924a33c3788323224c6ba7e0cd45caf04ba0e142848d110a5c4a88c112a15542541272324988a0a32484465110cf4944686e85aa123448893e2bc4d86f10724c474b989b1a25249e9bd2625dcab9254d4c2965106938bf)
(k 8 29 0x125484938ad1a25cc499352124f48391d0e91262f4368b319e55c608a51025d42e5352424948886f2bea0883a5e088a5a33c6b9672d23045991e424a789e9722829a9312ae4943795f5544448d05c9072ca234319732d229437a4e4bc8ba3202d51923ca2a5e2947093129253c398cf30a11c3791724a2345c9352aab08dd1920a151455d212da4f4b79412fc4b4939060b945c66961262254af9252425d4aa91128a5dc45c889751ba4854727a1414650708f24c9791d4e40b9a5a57d6f23c8e83f262294678839424d449d4724262c319611724bc6e88d1922fc4186f1264653f)))))))))
(br 57
(k 7 30 0x9c819cb314a1e51919b45c319251114844a55121a978e715606f22e608ab16a324a08e7232374678a529a445270b9a4eb78b718e2f69b84e49b8cf1566cca094d2e6bd92721a39c5b85f1ba4bc931be1c2878519064548e9090f641ca7983)
(br 81
(k 8 34 0x97837a222849294519a11c5b8e71ae54573088a5ec18651562642051718e61cb793134620c8390d21224a4642d98f2824fcbb8930b1107464a093d24a232848499725944684b50711a4f93521a0a14352f17e374494ab5cc60c4c8971268b8c1906232a68e749c2521328b88d2ee2aca6886a322943d8cf49ca084c98b25e8888ca1224e9f8dd2ea524af8e7106b58bd89b27e41c6787b1ce35c869092cc0a145d4f0ca61cb79352e6554478c727e41c1b94731617c6b9251563747390921ac98509191ba424598ab4744a4889752e64fc678b71324b44a52f09b27e5bc499574344188babe232a08979ae3347391d28e37484a420a4a4e4744188d28a2d49c81f0aa6ac609752be4d45f8ab1ba5047390d25eb996b2128a8df)
(br 185
(br 65
(k 1 0 0x0)
(br 111
(k 1 0 0x0)
(br 181
(k 7 32 0x8e97535659cc99872ee252a096116a484a8887a926544dc90a8e12eb2893aaa252928a4a2a222424a79155146e8ab3a49a8749374f412725ce94e441d5f0a790917748453cb72be5845785ba524d50f0c65042f98b1ae4f451c9ba4e26e6788d1561ec6e8c91ce4653f1664345f92f)
(br 135
(br 115
(k 1 0 0x0)
(br 154
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 175
(k 5 18 0x1210c751cb693929e4943288112655c8e84997216eb788d13e18c6b929)
(br 187
(k 8 37 0x49c9b96522255449d3d3265fca6870a4a2ca96851d291ec4dcc701ecaaa527491511a2c4b28172e259c2785b0be1fc8893d21222a8e8810e95a4928d712e31c5f92153c25c94a722124b56104b26e4742a56117216e948930b617c6b98b4fc0ae278bf24a23c3d92755c31c4b91d08b1269484b9363163d85b0be2fc6b84b9662e43301b9091022945ca6e2bc3d896ac223a564a3a5217ab385787b1262154f12126e3c8e11ae1c2ab8598b70be35c4d8a520e638a49472ce554949a72ca4f49ca4e21854494a6e41c6ed4d2aa16aa38938f612e9c8b3057a122cc9c91d1724a46ba7e252ab81e4e915a2549f87f24a4dc9c85b2426ac4ba9e2fc6488d14c3782b9372426ac9c8b3a4e12e1b8938fe2d44594714f26c3448e9290f664c5305755c1dd8b093a6e4796116e2fc9f)
(br 107
(k 1 0 0x0)
(br 193
(k 6 19 0xab9252ba554a782cc9b94aa39a116e26e838aca2a0b723a3487b4b429e5a53d20e454b09bf28ecd85ba7e27eb28c484796e67d4d11a27a2dc8e93727c2f863)
(br 199
(k 5 17 0x44414727a939d24e48896932653459a52212b08c72fe2dc9b85f)
(k 8 32 0x59a520a51473344d8af2b24448495729a2dc8e851ca52e45a9d217451d2117ec4829a948a396ec489b33e2545f9596fc1ed39030a74a52534bf9072ae07953c4f17e0cdb3172e58a38c718c41c37969242474598b52722549e8c129a72cdf95723c2dc638934fc3845c9621c2b0892a6e26e5849f8bf33e53c9388114f31d651070c10a541c8a9613163246ecb3242c4863162594475390933169b8bf09ca3a5949e96130a484bd9ab2aacf85f18911551c8e95517e5952714755ca6b4e2344a44d9712ca6fc4a49e98b53c9c94d28e4b4198b717e4f8614d28b3a3a5a44792d12a31c8c937272495270c15445a84f2c251c49d9f2ca444a690916e23a04556d25a4f8852a2694e915a67c278692323442953d23a4e48488d17e9489526e2d415d6516e4849285b9512122144a89b12e2944698ea782ca9ba9e1ec5c9290c612cc58934fd9b)))))))))
(k 8 32 0x26a2b28e9492ba93a6e4a43d8888b523a504ca9852ca555072ea584a68a798e49420e4446e919192594bfa4e9f88491120ebd849c4a5413a49a92526e69cba96129ab3823a574bf96727a55492a4e53ce929a4d4948a11ba3243da8a2ac464888c92ea584a692523a4dc83a8e39c5bd5f17e64c37459c6e9472be595371ce564b094d29e9088388c9274248e91111a374648bf26e978b794f2dc444839452c2554d9977292222a0893a8e4f49a8af29a22cba95f24a4bc9f8e70f661c5baae1372aa5445a88f2ca57ca389b26a748555074bc42468a8a20e638ab29a26e88884ac22e46e866a7a59c41ca39370a1424b0874a222125b8a51095d4b393f19a8c870a4a19a4252117e9684650726e4d4a38b5132324379212222345f8ab16e33c6b9771ce9c89692723a4e4af9211563745f8e712d2c231c9f884a322e4909574bca082bcb089f18e2ad2d52460874a224949ba2a27e55d0d)))))
(br 151
(k 6 37 0x1bd2117e534cf93119261cbe96928257cc5890a321c29c89111929451c9b99e598a70eebd8434e14fc6691716e1ec318d723a41c8a90918e37c93893)
(br 197
(k 8 32 0x9ca2e63cbb94721e49c1295048e97530e5a4ac9490e25342e415445a3a1824752711d4245a4a6a3220e49d111092d42d5494dc25c8caca252525511ba57c43d2522a0dd49c84a6229e9a893a8a7488c91d127424a494d28a454ac874a22434b094f48433c8306312124d171572fc2ac41927326434ab9871266382428b9352526fcbb96523a22c6386364c4a50f2a2304a388317e43539090a2e304a39150f65047388b2a247463907212434b35ac45c47a5a37c64d3f)
(br 49
(k 7 43 0x4f94112a5d5292ca2d43291524a4d420d471112e441ccf272424af88c983136b08671292dc6f8d198e13f43d932de51421e1092229f90f3424c4928d1564a69072aa31c6788493e252ab8df09710c2a8a08d112a2e45891d1e420ca28fa5952730a5bc3388b2be51c5b89b15e64d371ae4342b45391119e558212154e90a62125689521a31c3b81a95619c68a4e26c4183c9ae4e4c39751162bc6f8b72be64c9f926106468bf12745c3d8b3)
(br 61
(k 1 0 0x0)
(br 159
(k 7 34 0x879110ac8a509b8be142a78b14742dcaf0cd584294b916a26e84a1e0b55149a92515e455271261a343c5b9af30e2bcc18531aec984745644a8a72a2a78d12f2444b094d2822c4c18a7a4a12690935212879271ae558a08b715eaf89292751c49ccf11a4346e846a323245f8b35ac73883)
(br 111
(k 1 0 0x0)
(br 89
(k 5 26 0x8b8ab93726a445391a4228b11365ec8a8a70ae5046391d21251c25d075ac2f8d71ce4b48690f)
(br 163
(k 6 26 0xd712522a544ab887a0e2c49a93128a4349e92121214d43c5dd150e930453ccd27a48443d0921a3245596519e9388d23a39c4f88b0ceb593925a66c5f917)
(br 175
(k 5 13 0x10608f2728b92626c63987049a9e8791523a4b484907)
(br 91
(k 5 18 0x21e524aaa3a494579511362d48c866a424f48a94526261cb3935)
(br 115
(k 1 0 0x0)
(br 85
(k 6 25 0xb92c231cc3aee26e59463a9e4f49a93122a74870a4a484a894521a20c938127494579c2138dd2924c48c98911a27c8e893a9e5148a83f60c20d110914256b18333c96917)
(br 147
(k 8 29 0xa0afa484d595d2324a46e9513a4928a899e1d29a9990dd1269888798251423a2ba4959916a7493d1822121423b96f55459c24d4f13e30455079514b297b0ce2bd3711922223a46488a6e3049291526a2de6650f37619d570af0dd14c8793519e12e2d8672121ba608d16cc43c1ad370b91ba1e4528d11922345691d14c284cf0a88a65fc5709722a4d4a09822a425ca70ce0973a4af087aced989b3462182aa9b94124a5bca28dd09f2d45149326a7483eaee234b289b96226a5045496f04624c953664f5870972320f29b814982564a8814a7a12e218478ca20e294a11412622e89eb2a4549a9451452d46e893366198831374e4868bf5ac5ed17)
(k 7 24 0x8b88b888838a5a498c11ba534a0a6e1372722fc4693d19eb5849a2e51424d2d4a49a85ed374c424a8b860c6ba2e4c49313727c609611ba5352110f31c22243c649351174844d99b26e498451625043789f36621e50490a52305570b941c2e46788f18e4dca49514645a49c99930a67cb38ccaba5ec4e557136464c391115e4949e93526251490a3a2428682bd6b4545bc4749094936667c5789b43d09)))))))))))))))))))))))),
(br 133
(br 107
(br 99
(br 86
(br 89
(k 8 26 0x55c6043d83d87f0fa55d552824644dca508248c6f28615c17c308a086f2921eca50a55f4cb84d0e2161184a491f2a25048e9230520f428aaa46406e17c9d2124449b9192821648a8612c40b23d8572862949b88912a4882689d174244631363225f4255552ae2ae9b94108892aa19190ba65c318e62ae254972ac2589b91b272116a189bb0e236bb9090ab47c5ed472be4341bd230ce464174e50964382c4875ac4652f04d8a19352652124a1fc548972d65544287117f0e24a95132a12a58825cb12461f4449452924748c93954cc9)
(br 88
(k 6 20 0xa214cae9852124e4318971630f62f82d12a0f62184e8822461e4329452224249133612225d6f04a8f6ac8468e52fe0fc378970a61228896329a4389191b45425c33)
(br 85
(k 8 24 0x21a4ac8cae64dc4844a8875341f925068aea5449c9632362944842988914a438484ac94b21c0f82c92a0d42943d8c210e9c81dc6529a2e88911a3248b11514a2441a88d1320ae308c96041cc8550c424dd02091122c3790d24a4641e94d0ee26c4291518c14c9d1210f6242298a523a4248793b26e274970a69513024dcab85123a344730c6464a585354c2860aa3d8a1aa63023190d276344ac9095348e84848d9575b4af9552ee0c69d9192a25ec4892529413b2564943797b614a51841a29090d256ad850d0f2b62347290d4dc7904754348443511167494a688dac62369c8b191b5144947293922a4643023ba42a58a189125523)
(k 8 26 0x433242548d48c52c5b0fe246324af12314c42553090890a3a918470b64ec7b0a517c37858d0f2241091ed0f26e08614ca525ea184eca1916a684952323a1bc4485f24253484a6609294a50d0f2a64784748b25e212192909852a6244888e6192b18909331929192e25e2424352310e24692852a6e57c2f8848888f64e49727621ea688913922247492864a5e379435dc0ea22c3d8632464684cc91a1e4349286f08d4dc872421051504b90e11a5048892b2e223c218530b6458690de0fc4493b29a484266484a51121bc2d8731e422c7b12143c649531528c83d97a23622ca491d11d50cdd))))
(br 136
(br 85
(k 8 34 0x328429660fc959431312aa0f6a192a23421450c951265bc3c88d2c42545d0b111a294499751dc0ca58ab227610e9891226e4650d1190ee2245895221a48c4aa4208b0e64c4c5975254254b134426247c4695d1315a4a88ac93126e4ecb39434b48d92a134428a50c61744b8688a517f4c43d97512e9289694d484588278a927226cc086332e1745892112543cb996616646d0d04d9a24c450c9521a91932095aaa47c9b91b0425e43b8650f2574a8921342614b08972548a864d5922a928852462462088928a2aa868e10994244685644ba5a2c484a6216643491139464254588430c61cc1b49b2f471)
(k 7 24 0x25a4b8b11252be5ac4491b23e8783da324ac688772c650c2d88f11a0a94b40fcb110a24a464969390b6194b188d2be29a9593b28687887a4212e4b4990589152ceaa9251a22248492f2424343f93110a4b4598469524a92626c24c5883d9361c4a197a0a525a5148492111a3443890d0891842d88f24c5c84f0e626c7906f0f226c25e55c3a9664b96322c12a3c8890c66a4cb9612624341324a91a2c468858a322ccaf))
(br 92
(k 4 10 0x37408d14a498b122a46cc19434bc8f)
(br 141
(br 71
(k 2 2 0x87879)
(br 76
(k 7 30 0x9525e2142acb11314848e87d1125cc56464a1a2a4b30319563245f0b119c2ad373060f612a988cd25e4749090d48c12a55ac607d26caf0919362bc790919563b87f09521c0a552d2115521a19c9510e43c4d8af0ee3343c9161560ab2cd2521e554485610fe1f4b988750c2cc9886315e2624345292522d3303b95926226c448952ac1586711618c5287f19a2145493315e6883e88912a21c5493310d26c8d0ab37437509)
(k 8 33 0x123274989412ae52c3f86b0ae5e9372761c4214928752421b44ec9508528a1d43696b2248e89895e0fa8696612c1ec6f324a688707b2943c8d10b658c5487716126212d22a4942c9552e6a594310d2624a84d0ca4744e52104492a648379620de254269522ce1345d0be085294872cc3c8878ee1221643289d07b0851224dd3107b4343691216654848aaa2983953914a1e48a886119336428c606d0e2204a90420dc288792620710ae1446490910e0f4b32421e41b45288907a1942885714c8a82890a4740a259a1a21a218f60ae318bb8ee4d84883c889274328a52422548a9a22bcab024a308f65986b08914a3784ea1a4bc3c96308518c6887d17511221c9886125418443122454668af1364580ee55a466e826c2ac878f6919431121fc3e8951162a48d0c917a22d33)))
(br 146
(br 66
(k 7 23 0x28628624c7091d0b2515230a6464389632660ca26255897122484268951324d85f0919ca36824cb10da25c268fa05126c9095216247849916049962328589224bc438cd13a2a42447d0c91c426c951391626142e88b0be1fc3d8755ac27497019487b022a44aac23784ba820ab605192cc1bc5584d2d66643288f13625c54a2a21e2cc4584395623ca18e12941e4d1)
(k 8 29 0x3b87921e24c2f47311e1bc194c910f5849c81ed4b48c978872646683e88b2740ca5589311e1268793329a13c5286b19a324b10b114a324458ab4ac8c91507d09a10c199190d626c668871161cc9707d2a42c4908512622049792d13a21c5289709e26c3e8b0992598b08a19232ac1ccb313621c3781ccb31c2ab88f25e0e12622949908627422cb317a3347b22a25c9506492658c8c86317a54c3d9430e622c5909509325c2186d2821ac8c9150f622c244b31741ec4d89d19a5848c93915245423c5284d0fe18c9187d0e6378b321a4c44842687b0d61e4b485919a4642647d13a2c4c909522c670990aa9664a8511ca1b49582ac9925c1b479099204709450991524883684c92a21c2e8410ea1dc4b8f61663e84b90f0f226c9d09733424c1dcab09325c358b0966324b12fa4642c4bd22a38818c3d8b3a4614c3884996224654890a9a21c48c9b11e4c93322a464d1))
(k 7 26 0x5485899225c458c08908909313245951d10d4d452ce52569c84e4952a41ca3296223a468790559621d42a8792925c47095123aaa8b4955534475430989564bcbf8a92ae14c9987d286274478af12218c3c8972929684aa1e25a849320b1136978a91565e8dd05652d2ac429152321e4589a208923ca5))))))
(br 91
(br 135
(br 102
(k 7 29 0x9d06f2c40de2345a879464298aaa724942754d0ea52c9b1522644cc4e90e0f62744913315cb18770a6a3624a5284920c1e4648b89224dc3687716a45c4388d152264265251cc504af1693444855b1251368a94304493913a8c92516211a8a8b32b64849311511524c5b0b30af1ecb9)
(br 88
(k 6 20 0x214494a109a604488e72cc2aa8eab623424c790932a45a826cb32942cc4da2a1152cc4904e9265788a84911b142599491a24184989d2c646c5b049a72478b9)
(br 144
(k 8 24 0xda0ada86479124946887922a20c50ca50ad96116150c6499332a3986f0d606b2249907328456c8f01f22a4189d0830508ad4ec96925584a50d122a286569492321949cafa14d175454b088f14a20d431dc50c2946129a53cbb95b0e6584578c903ba86424a892b29a509932322747b2ac12d24a399412562b54d0ab4544393b14a4d8508428a6912478558a1454931151630960d4278775348887b2e62959903a861224548830821cc2ae30a320d48885295a1c43387d16165c509660a51528c92d2820eea18b32720a5464610a522452d930b30ee568b2ab616656ca108b34429a4b49c9ab1421ec832b655ca18960b32c22bc549632ca1ccad4451b)
(br 173
(k 5 17 0x2cc5854d282444c094b15a60ca994912d4541853b1a25ac4dd430874e559)
(k 8 25 0xe65748485ca22474b48b7a4a3440912ac2448b0492842a4ad2cc2955d12d13a23c3b9630f21cc998ad534418a68b326c5a8244b34d4534444b32242ccb49110da8490e0b92cd390928a92ca1b4b096b1a2438b51744aca1847a6a4cd1504f1121dd530359091cc928438892ea1348489915a2925089292239cb307358c494225352d6234c993950c11b2ac3289913a2360de9b916599430ae1dc8f9632941594948c9662d44e88d0ee54d3304e96610e46450c8b0560dc8b993086424275532ac7b0730329561cc8b08b4cc50a2a0b896626845b2e54ca18e708b15a2648d8a13445d08aa862d83e9332bc214398891411f4458d109b9162242189d2ee64c6896b23e438af0b615e8a839ac65cc9b05994a54c9a91516a1c4294ab11a2f44885b13210e688b58ba4245089b20c4dc24a5595d2b2344a486d0b51948308b29ea18b90e626e8a88ca662d2848f2a58a68548a1454a987b08b2cc93)))))
(br 141
(br 89
(k 8 23 0x1cc5542a48713220c2b4aa8c223258841a96484a11556541b88b030a322b44f8910ba2c4928a126221a495690b115a268ac9392a25045687528a4ec9092d2329799212f2844bc58ad2434568b492f4640582c5336543254b1930dc13d7313ab589283090e0dc4592103e558438912821061945919a104654672aa50cd592f13e2c4a784d0fa26c568b49425283351923a0cc3592d0de26c334a513a0fa26c4894d132274731560c933452912156868ad142a9813cab2428884648b2821545e82b0164741b46514b224194a50ba0840f95706e284b9)
(br 85
(br 179
(k 5 15 0xc08a893b15aa584f29e46450ca5a420fc2f86f10e26c35953)
(br 169
(k 5 19 0x969311522645794521a1b48f935272399932ee24aaba9656ca18a5)
(br 53
(k 5 15 0x688e6564478870b65549d97723eb1857a6e55c3b84f)
(k 8 22 0x15910d484439170d12aaa78a5a6e37415a8884e473141604295211ceac8908da2422e96f0730791550f2398d105c308ad0458f217852a421122f81a8ae1521b48d52c4ca860ca2749085d11a284af1212620e72255912d45c4545f0d11ce369190bd0792820e42ea9610e369155344b5571ba08c7704f03e485a30a922e21c4291e079212a589887b4845bca582954b1e44584760c9d86f0561a22184586e2cae191712106e1754f2f60ca224908871bab982a52103ba425288910e2442a4bd1211744847b1ba2090629614b22c1f85917a398ad8de4ec478a0b0608e224568130464ecb482f0de0fca784321cab8e08731ba908909574441e44391103290e4682f07e15c61c432ae0dc4c8a5023ade0dc20c2315e55c1791610647866112654464b90d117410ca50848f2b49111ba2083989d11a1bc458a195a23c578b6b18504869832ae29e4853125a0f2929351cc55d1f34664c9d839a6e21c9b))))
(br 82
(k 6 21 0x2420832ee0434ed6713e4dcab92f05a4584190e0865e821aa68c84588722e4684589e1ec2d54309b37411e4195e39c264a1)
(br 69
(k 7 26 0x4cd6f25a106b99432ae1ec1334c4219512ae5a95b286584928ad0f61af14b1943d86b2b698841a3e286b38ad2ae5ccc91a22444c48c94d2b64bcab9611228ab2a0514656326e09796a434489554c43d961086a621f4b1992494a19411a2b48454a91321eca195b18418521aac96a13c6887b2428883997206d09b14b5dcc98b922e98ac621c4348ca665cc455430cd0e60c8454734bc4555b0f63248d1ce0e650cdd)
(br 110
(k 2 3 0x1dc9984f)
(br 33
(k 7 21 0x4dca7816ca98ce07d870b3a321b85885aab22156935e47c54d772822a6a588fa5a4bcad8184339060ce398870b3b0eb49111156bcbb94125eb184185b0e6648a5aae0e621c4f013c735343c8c92b629a3d8bd0d13345893b10eb98e7)
(k 8 36 0x7923219a14423e5c4c385c4aaa3ed797723a6043384f4c40dd6924a2846494f2b239aa623e9080596221c9d92f06706733425a6e137465150cd70c52d930b625aad89b94b35e5dca691568c61c4c41e47306d4b45886b0208b659c178b12ee1ad8708d56c4656952c8881faa63240ea3c912262e188f10e55c30e988ce1125084847300fc1f1ccab85b3340982322a0e6b88b10d64ec438deb185bc20cc916a5dd4b25a04c118a1386106909370f213c358cf85eac6a795714b56cc995e22a33426265c9099ac99c325e9982329088ca5a29a978ad99225a4c8bd1cc1e537039a9a6682f0960e62d82316221d7302253124a344568771443e8790de0f22d51511960c5342f4b513a34823cb51b40e6648f60ee106534cd09e56c6888f0fa1ac999592ce2b458aa62665c44186514d48430828a2a5088c827a2a184508ad0d64446891a08d1b4870668b52422b4928a10f239932198e7)))))))
(br 82
(br 51
(k 4 9 0x458ad16626c3c9531ba28533)
(k 8 31 0x8352c749252760331dc790ea2741e49113215c4b4aa91d2624648a92529a4447b11e04c0da418750f23a43085758c1ec11c831ac4848cb56286c98478e95ecab08f4cc484968770f6184278b113a4cc668575bc7383ca6e27c2584e8ab042898a2628a7493b2ac3587493a006998571364bd4b16f23c569370fa2de3062d29d8e925655869074a6623c578b9a5a9b84793e2664e9114644b43c9a72f627c9989d26e2d42d4e95542c2969332e40908f6aba2628a8894d2564bc999190ab5bc9b8a59720ab55c978872762e55b50448444d2d22e1f4568e912d28244cb59590ab5142de55a6245c97a9616a5943e97325e2445c93a2fa9988a92d4dc4fa861721a2a188528a3a48893316a2748d0a0a966e8e722c25aa5aa6052521122214a89410895fc8b91f26209e5c81704a50c485152f61b450c87119104a68929d25a4ab25e06521d37266a582ad4b2d24188c93a444b3))
(br 87
(br 138
(k 7 27 0x4c4909110fa3449b2c620c929432261dc4f85aa1a1334349b95a2443d84192629a5c85c959226968898b52f42d5171195840e6a2828a6e5089088c9d21dc5e92d2b275cd791e2ea25a899350610f290889a322d420d4d1214442a53908617a4986b1692428b85a8910f2748a1a6e558e7)
(br 40
(k 8 25 0x226484ab09d2d44c9390fa3242d4ad0ca2844d48f9d225a688e72aa0489721952d0b62c43e88319a28468850a42324569391ce3d85354128a4d4b495522652d3b0891571e53712125a8881d49688f1425954d2aa14223448a6a5ac588ad1d244c889390ca8c8b18a107b485250a291239c56c4445e94d224ab13a1125c849a6e4945f11322e2845689b29e5549c92508b4853311f2325ac5588ca96296909090a160c4849ca662963454309993a284738910f29289287b106588494ab44c2ace916f44531)
(br 173
(k 7 22 0x8b5cc5c9372a61e42f8a10889354b49093b0f22d49890d05aa5ab78445135a452d3711308ca98e92ac1e49691d2224dc8695326c30e9688d2e654c8b90d29e5349c93724c11c4b4909560f62d89aa9625ab089a8cd2e49ba821561e4509411922d4748ad21aaa8908888564ab5849d91729a9688e95a3a426ca121aa28e7)
(k 8 25 0xcd84ed8152d2111a2e49b97b32654cb581cc9b3341dc5f12128a55492926276c18792222c42728c9d211748474919222504aaa260da50d0905aa2e44c9d94b2821d4a28b914b4b47492512d2853309d8568a124a5854b28290890a1a126434558a90c4a996b1210a12d68c8105353a42ac312c2242a28a595747d09020a429c8989190f64e4d111f272aa868a6e0688e623ca12ea968968a12e428290a22121604568369a25ac2848f0834348882852d554498e926e2e55909d1265885a92d33473a9a2222621e42d51322426c43089174535550be2624445506b4d444c931612a2244889d22624b52504d9371b48987d24a588898f625a4647492529a4e4194d11622e4cd13121a1e45091d0fa2248892d226a286686b1921e4898448a19130ee508a1a625a9611115143a4830be1ec4649311723a2748c92d0c2244509560da5c87d42569))))
(br 153
(br 166
(k 6 26 0xeba425a94f2565849291521a1211325a4b989d2aa45c968a115a5a8aaa86494b58d12c2a582d926256a08499154dc26c459412c24b4a792508b4dc830b554c3a45f1722aa598dd)
(k 8 22 0x8f26c2788730a1bc2c8bd13e2a4224b3141232174134871261127488ca26484a10851132cc908932744bc9091319a1665e85b0ca1664e89310e5644c8551b452c928aca6e33531028475242334dc9661a7285311121668b8bd1329685982a51928a2744c84ca626689313144c44d4311e147275210891e42cd2f32403620cb313224c4483ca622f8968498e94c423ca2a2a1422b44c8870de52c4704555711e4d8e94dc265730e920c6491a22a22a7490d2422644e931115262479512265a8a583cab244cdd092a622268692b0f226290890a2e2823e88995a2d29788d1721728a861427cb91e48689d1520ca6493524a21a5989b91311a1d4749068c84e53121a1e48988aaae4bc748ad13111e4b5212e626e13a9895110c3a5412d41e41aca8889ab2ab8833748b))
(br 110
(k 4 8 0x1150b0a262647389f0f226d2d)
(br 115
(k 1 0 0x0)
(br 134
(k 6 18 0x61cd5a424c43245696664c4951326e24244cc193726a1943d85510e514ab1131215cc7708312544d152d20f2489510b99565c88d)
(k 8 25 0xa48968b095a899091a2464a68b7a6a5541945687749443843ad213a13c438899329889092526a4c4e92ac1f49686d13a2b5371311434d49d8ada5e4dcb59392aa13a4c52d06515a4e525090966425192d26482252d2324ec9b93129a3a4568a91194e4b90a092d1724d49b939159484d086d2620e21b4910ca15c418989d25a42a4852ac4f89b19a8a8b79610f645c9d8438898a25648b91f2762a4ab28634428a614b0972344b9a5a2649b84d91520c09a558351192a44c87d1a2b485699246828a2e5152b65686b2121729684b4ab08e544359734dc4649f19a0a1a424499215636855832a424b45f46d08e5ec8ca26156418224c926c1b4991e41c43b9431552b41cd2f09e55c4c49d16f5cc2b51303ba2a12ca496d2825a4abafa3a40f2a1898a5e5acab9391215cc8983b95a194748b4a3215225937224b5)))))))))
(br 104
(br 87
(k 7 29 0x1154940f61412551523c3291d25a1d49889f13a2944483ba960862c5592425593322611b2c45c94d23e51c3e91348c20447942102398589232c627c398931424cc968252b2484228e50fa2a4488890ea2549b0790932f4a192d12a44c6711b11b2ac9c8bd1264c82a624a4c8bd26e8d89326c9c88d902294238b90b61243285d2866682843c9472be968492264e48894321e24c408499132964e4ab22c568e7)
(br 73
(k 2 3 0x284458bd)
(br 102
(k 6 25 0x21e53c998810de5889111215c4fa362143993613c10a43c2f52328639d1b26e52c968490ca474908870e6224468a1132454830fe2a45c88b)
(k 8 31 0x1d22363d91517a5849b89926c248570ca23ca987301e45b11e2943d9361ccad1ce4b4488b908d22c0868888701f24443c9c88d082474ac89ca224c43192d13925a4449b9312468d88d91e54c4b49884aace58c3092307a0733428da9622a4781ed1b13c1ec631e4b904794129e204328a12da4c430a361723c888a2a22c5d11b01f10e569114943581ec4788d16c319531065642993129a55cb107911a0f24ac399652e49a8a89221629285ea5a4e42e48f15125452d591c41dc588832b21ac528871164e8224bd3a48988888786312a44c5b48420c478e92a4106919325588783c83d86f2744c87511a23c448a546c2b8e725a2443988b19c14a4d90a1620a119ca515a53427442a4617c8a8891224b47388b1729980fa8c86f0561b42f8631522444a91d1321365094346c9091509215c3287315a23c4488711a4b45c858a1e22c7f))))
(br 100
(br 141
(br 89
(br 86
(k 5 18 0x26a2c5812f25448491d08fa6a87937282246929191375ac1cd2f09a212494951230e62bc45b2a09510555)
(k 8 31 0x24a45c558508b12e6318a907d04128521065092936d686e2eaa588b11d242c0848c852c247d9708525a03e9091207b2444588909b0f6668e225a0ea6690923a2ad550b12461cc4584da4286850a5e1590bd0c64eca5922a988932e334328a890a32e908268122c2848b394b2b21c4b290d25a55436a622aa4592a0652c22ac3a8851163d8490a65cc6685d21e19c919332864dc3194123a4b4564aa89b494434668e217a979091842fa0824cd3b26c5a8429420f6558a913e0f63345a8a924aa78a9842b2a848318ba0f618cb10c2aaa5953125e8c89884ec7b25426d25092aaa2968692d22eb092f5a415e2447b0184af13e15c6b52c48c95095434548a10851c41ed732660f65888b25e45c9bad632e2a42a6988a9254408853021164884a8ba136a8861098b2e908a98212d61f4aa9792848e85786349412a1a84d0d614c308be26a4c4909812a22845950925a2544f9574bc99))
(k 8 24 0x12113e17f3349694524a508910ce1c44e88512a3740dc2b62449888224a3283d9122c28692a07c9084c5216040ca4a91e21a484428319425546103da468c8dd07b0ca21429898a3248cb114b21a1ccac975162424908612f256caa83995b21a2254f25a5cc792ac9781c4869592ac4a95223e4d44794326e242918950612c450c4b35654c6e8a925e568578cd4cc264548b52341ec484434951634c49b8e609ba62358a624241890a66015c7b09e1c45089f20c4885b05e9322bc218e64cc37a625cccd019d67614908a796a13ee392d3622842649095e4e412a55a1e1329ba460ce4c52f1ba08204148d211ba568505230ab12a10c2bcad25e3982acad25e1e8568e223a428568b633410c988992d4458a58fe0de4485789e374790bf93926e5a48e92d24a91892b5a54c145970660d6b58952b23347395212313a3d891a62654299632660fc6e8ab1525889092f1622b46e8a923c9b))
(br 132
(k 5 18 0x29697822d6d2cc4c92b2c643c16656ac2166aa91d25a12e8c8511ba1624bcd785113646441a661b4b4931)
(br 146
(k 8 22 0x918bd15612d5243e8ab1494e43296f21e17c508932cc284558bd0fe4a840a5e15e284cd0951614cc2687f12343c1c43e92e384289520c65dcb187f22622c4a8790ab4c4968cd4842423293a0b4a1e1362696648c9889d32e39cb585997a12e4f92f0950e61165094310600faa23992127c329230ee15cb189d4cc2ac908f20632325aca793b1ce514b308144c255312c64843c85719c2425990f2a421e154b31fc8504a86b0ca284bb9230b652cb18790ee45c4f9021425589d8fe12e4e9312c42725989d14224c1564b96244c9782b259a9643cb189d1131dd2113e24257859a8a2722c48693728a9182cd0d0b34dc3b8412a62743c89b1629995a0ea4cc26c55ad22f4878989622b412a4d45893917a62cb598321eab85b0fe2bd772861562c4549192f64185792627c8f)
(k 8 26 0x5ac1ad1f52c979810952b4588598f633491a722847088f256214a89412860bba968692310a4aca093528a0b310d52d2f28a1fcbb849923166578ab2b422cb18792a225e56875342274a28852ea4d4478a5ab65055730a15b28215626aada965692f10a64c9987f246a18b08a095e6544a965266508dd4840f61e420871142544ad2665a4b386b19a15e898dd2462c51d04742bd2121a16aa592f2a29c87f2aa2845e98526a4ca621131772c4ad0da6146acb31ba4c5190459194bc4d845a962bc988a10f62f44185792615e5585ea6696855855850c91a425688f2a213ab9a720c2598909021432acb1a8266456d7d26654c9b85b4ac95a3351d0b12845dd192d24b50f))))
(br 102
(br 116
(k 5 16 0x9d13746c8992b2ee5348f93b1694cca293914a4942851526230a2d521)
(br 92
(k 4 9 0xa5833116598470b61945e88d)
(br 76
(k 7 27 0x2c20ec8992f12e204a12562a4388e7052d3125a55c3d8bd2e62c491951152262a693313b53c6ac998a94dc2bc50a4a16a52a3615e0b515e474b38674c45290f2b62a45894f24a39c36298a468d93712d1fd530b52564cc9a8911522c49084aaaa1ce92a7226e39c810e724a2944a9711023c8909614bc9b1251ce2c4930e714224839c932622249d)
(br 56
(k 5 24 0x830284852c50f2b6454449312ae58ca59330b614d26cb525e1e44a8971ce1ce498418e622c5488d)
(k 8 39 0x9cae68c8a15c4ca88124a32aa68288de10c9b13e45c24a4db0621473a362442c4a50fe21c898f650c9780a105a18cb126c0fc6f12315c26ca522e5bc738f64bc3f8872f655c3991328658c408ce1242985d26e4cc4b84b92625426c14a50824437a324b42683385105a508471ec2f85722e1d42948108b2bd1b0e623610a24a8b9370fe5093e0b88f622c39a3657c3a89119407b46c328b125e1fca121c48c2b93913a4b454ca5254298419260ce0ce5892e0851844e9350ea5342149aaa6254b887310e17440995224b30b30a509b4c41f95708e2c432a324244389f02bd0f10f274a390664c46d7b09b11b274aa94125a14a5792b13150c4647d22e11c43c9519c46d4501b52520c4489105a1242b89552cab8810fe1cc7b06116c48d2f0831024c4898a50e6498792f45480822b86113e1cd190921944a898a1247473881162234b5)))))
(br 92
(br 116
(k 6 19 0x13509ba56ad855a622be45caf117534528a923e0da2b63287b15257cc29650ea50cbb97b27629498a3a26299855a7209757cb594d2de45ca38a12ae2bc9a89311e2b48e92f2564cd15)
(br 86
(k 8 26 0x8c8589594e49712a56c8b84ec972129591f097294478498ca17722c8d049a1e8884695e22a3c91308a9090f65249a92e22aab951177294cf8370c61c2a68792b623c0ba49a6e4452f0af50c12e5451928a1fc5789522a44ca189991a444878792969188aa360435047091321a113235112a223cb509737418c3744253728e53c52d3923e54ca893b1534357525645c53431a3222a10e0795cd3726a4ac054a092aba8e61155d49a9262824ac9c8820a229412a48879454a986315c25cc384112a2728790d48c454b3a2226e006a18ab9261151cc3f22e2869188f18318c84abe04692e589432a2a488488f21e10e4b8631112543088891b4547083caa22966e96a44cab087145079454a49092a24ac9d9561164b8878559629c8af11544d1d)
(br 153
(k 4 13 0x52850a362f44687310e44c589612564c45790f)
(br 73
(k 5 16 0xab2343e96221c1ec650aa594548578ea25a8982f47b2944a8afa5e88861)
(br 136
(k 8 27 0x578f630646c14a96a2645450c4308f2a64656709543c10c871712261131b5591524249c8a655856445a3658c5793e12e45523045a2a598564a690d28a3844694728660c479311ec1043b93e0f65793723248c2986b0ab28e504958b324621d1316a2a4b18e610f5645648782a4b9898ac6ac86f102aa8438d616c4b88f2a618c91956286ab9132122369c88797a38822627c8b1522f55716650c91a5e08d85d30a2ccab2aea09452121b42cd3722648c2544b87711a4644785d2de8787d14a1fcb1)
(k 8 28 0x3848a8b526e45935212ab9430a59664e42c4a58791164bd1929e2a49b85b0479772acb387728a5454313e09a8950de224bc95b2ad4b2b2504a296d14327ca792f26e3985588f0f22d4aa94f0ab4dc2ea120952cca1a6209a8f6398952a62745488d16a4dd0d03c91621c8c8458254b3aea1943b91929e4c4ab1ec35859a5e2c5151590912c44a8558d64bc39ac629e16c87a461161622cc4b5590b127c7b27248c5a8a947406d2b25049687512a509663f8508b1272c580f6588c652ca788907b22c53d2316a58c4a8b32bd1b))))))
(br 85
(br 116
(k 5 15 0x15511946c214a5a6225ca494313144c44d4509b15e9288da3e2cc4e55714a2368892b)
(br 141
(k 8 24 0xd6394910912254b13a2d441813e3c8e61acc18b324650c4390a03c9691cd25112454848dd25aba88115225a5284186b2bc464630c086d2124c4a18831ba1d4528632147702ca324349899b0862a4a18b310e374388ad2c448c5890d444454b690921a2968b92d262444528b125412a4643b95e4782b49f0850a91cc9b07b27419827c8526e4ec8905690d1baba92a13e21842858a86318298df8c6478af16c2460825687116c278a511e18c50c950a18c62b888aa62325988359c10e1dd192ae64ca781e48354c555392b6232599232862ce968d095a5d45789189108712a528b30e24e5251374250f)
(k 8 28 0x1e425c9ca321ca21ea08bba56614b09370b6a6ec994d2765245445350f384395450955a4274169691529c8a68e523c1948995e12a21ca509509146470a2a9284a8654b4464892623742b4918af12a44c8b8872fe8690916316719421c8f10607b10a3290f2c459c9512d28a5048492b44c25464c9709512d1ecaf55423c2451909a56ca691512a24ab68ba0ca988b391322418c8990f2b428e2b4cf97b2ce4ac8f21e4dcb99932462d89289708743cae90922a514b69551232b44193114c2268c8ad26e4c4730245253024ec96a1e424a393915e44c2e9450a6ba90d444162568428ad2964a93528a3868492d0ad24a47889087524b0888a62222898dd50c1544449112523ca48890532b42b47304f38471)))
(br 89
(k 8 27 0x15308253c9d8752ea514a589f0144e921a1f4498912ba545192125148a8612bc5a4748af4dc2951113210a12a8d94b15e4550f0954b44648709d10a9988d8ae10a39874a2635610c4cc5891f28a454ad29644c12caf14b394848338ad1ca43852c438ca4d4899571ca4c844ce525e424989151252651108110e64c8f9230954cc9d9392962c50f0a095a4f8495314b44e898937086554169492825ec899453a49704a8af21e4c89ba221115447328a2a24bc88a1a1192de8d8690ea574278730925b49d9ad2266044e5331312bc5289721243ca4912232a088890245419c2588492a10cab9491d227c279131111d24b90f214b5)
(br 141
(k 7 27 0x1cc969c32966b41b5552822a484842a2a2944c4dd2da5a82b8dd14410a2a4b50ca2743e8811222c4288af4648783997316256c6e95321a478449d22b4929361ec238aa93512548c439150854343a4af10d2242552d2121d24445889ca461cc489150ba1ac42a322ce3a426c7b0a22941ed1515e605310b523c6e90614a3c943)
(br 110
(k 4 9 0x8689590d262254a588322a4b887)
(br 77
(k 7 24 0x2c654c9716721418cb50e61612c64b93126e2743d85710e97824a9995310e274970fe1cc3d92321e9c88692a21e1cc710a924c2c48312f2221cc928830b192e5a49d84990653ca493524a514a6a66748868e925e4948793213a25c8692f15e4248a92d16aa5821a588512824b87312627c1f87f2222bcab90915756c48d0f29a1ec4cca51374544cc8f1d215cad)
(br 134
(k 5 15 0x266134b11254e48f88aa322bc9711e12e888952261fc5a94b)
(k 8 30 0xe91024ec9a90907653c4390f13244d332224b84c84e9093a4a08a909227ca9911111272878890e22545692610f27456ac603a52515a5053324d450ae1194cc9c97526a5149d9472865cc8b91322258c4991e45425d2d09e1d221e12e97926398126514ad2623a44a88713e47c9792e3d81262b45495313e4ad251531cca09352622245153922a44c4a92e4b425d1113a43ca1a4615a23c878fe0e92124b8a511912f4dc588568ca2944652d0e92743888f12a4990f55c1314e4529352c6394848852be5149728644c4391723e43c9191525a2654b0959d21d29990f26221cb50889262728c94722e4cc5a9090b49170ee9c8a521253ca49312c656cab893286184a29112827488c93111250c5887b22e264918ad2225147923e2c28a92d1194dc0f220c9312a878918e926e4d48a8630e627484b061d22724190926a5f48791f2464549689926e5154b11916b48c8a9432962d51308311e44c5a94b1acaf)))))))))))))
(br 115
(k 1 0 0x0)
(br 99
(br 89
(br 100
(br 112
(k 1 0 0x0)
(br 102
(k 8 22 0x8903d8b74c49b1651f4a290908c96eb6890b2a0fa24cb110208d91211c2c85f2a21cc4586f214588971aa92846492922aa8515252a456437893254464af95e2ba4b49a9550962c44a87d2c26541a90f04b484b69091310930de4a84995221446c91242504112a98912dc52d570370d54fc5e5072ae57c195810c6258488a92424749a9628c8aaa5e262b4807c710fa2dca99911522c49a94149424c928912aa2325495b23e4dcb494320e474879452b2424614ec03da624a9414b4ba93516e144ca8aa91f0c62dc449814ec308812da214a289114342475)
(br 132
(k 5 14 0xda3949694523e204b09551621f44a9311313042b51b)
(br 142
(k 7 24 0xfa43c7b1024c86f0861aa4587f09b1024297e25c47919152174a08ad0e618446c514ad16e15a6a8a4936286a092d26a17f236af92d4c4434e51029081953b1392b44284597e48c355832c44c4aa886a4a56444897136264910ad081484ab)
(br 77
(k 8 26 0x5fa4a2ce236304cb88d8fa51caba4241c5f95926e0fa8695d23e07d434ab94126e4cd4506b55448535099a422fd251194b53b0caa421c48c857a4a112ac97f25a6a80d8ab0afaaa2589323e22c4c90d21e2149092a030a1a5244b8c14ec4295120e4dc91871232494ad0bf0954ed6906a90754c4b96911619c5b88f182264254852322822640a3a663da4a4655302610c4597e24a6145788b182244b89492ba4d4a28ca0a22440921a2a65249a95d28a4356d10d60c2663544c92a22c1e88f16e304a284a90a2583e8851aa22c132258bf1569c87321a25c8c92312a2be8d9474853111924a254ae9572a22fe4cd212622924e56917f23612c75047a76c1892a8a4b52f)
(k 8 26 0x1254849895d0e652c2e83a9351ca2961f4268332ea4d49192d21e22cd52a22729285d2643f8810da41c1314949189d91243c7b1162043f9452fc41c6b07d2a41b44349291f0be57c9188b08e2043386512657865d5925441cb112d21a1748788923c4289296e264979732440914ec5f95e1024c84b4b486941c950339690c65c49a86d1162ac5b922264731072c4a292f554286354b293523e0fa86889484aa890a4a0c6a29952a615cad0a9126244554b12ce254558bf25e39519))))))
(br 87
(k 8 33 0xcc89b0ae92a3356d25a18c2888c8d21ac10e4a9161b42547d1216bc1d43907f60c278116988ea5194523a0ae1468c8ad24a4e9150f66a8891521aa554b086111d1941452109644448c908a929641c4988b0da1f44092a0c22da23a408754e41952108152c2589992a444968a9494444308a1ad248d3f1491394950f1210448f62895a22284850d3925a1749189c91222c4c44b05f4744951111d484878ad4542aa9d9692464743a911434990c08892642f84706a1044d8630d60631d4358611363e87f116134879090b2514569825047097e23c488a5)
(br 95
(br 112
(k 1 0 0x0)
(br 102
(k 5 15 0x9683396d27228d1928a2049191535409d21e339333552520e474a08a9)
(k 8 33 0x1aa43c4c89f93911643c5589f93a1324d94125a1628c84e9120d512d7501f1210d54309da7e8384c95207a24a2592d2e24844d01f4b13544b8ab2862c84da221aa4c44288913a4cca091928d1d1313044c48792a09b2de1690f61844a9234cd3125e4c88eafa266c38a90992c48884a81aade61c54a42464a088ea5a11d2b24c8b145422d3f02a51d4cc8a93930e4fd5506a92147458a1e3161393544344b2861329290e4648387f0ac2649286b0fe554348b122a4084d8865ec4742e86b0a224a44869116132cf8611521aa6086f28c1f49d19c131224389aa24c9f90d05e23a5484b1252c54509c84585f10d08b13961d3119c2b9752a24d8490da4c8ba89e1fc2049712322a43c6111d2a48888509b2742143e89524c24c5107b2ac2a487065126a2892a823047507f0872829c8ab11112e8a89093a214518a92b42324a888aaa4745585698228c3168aa6224d09)))
(br 85
(br 112
(k 1 0 0x0)
(br 132
(k 6 14 0x3983d0e51612949f9574848d858a2a464ad1410ad294b71114b42b4c1095242394ab9112aa5a4485351113048d91525aac931)
(br 142
(k 7 21 0x25a88ace09d444892ae242a1844a72134ac91b0872921744c92312e1cc489370875648c89d06a54cad08147c4dc48a1a2ce4b5550874c42822dc8888110a5149c8e521c868990ba274488ad494464322308632a625cbf8bb8fe1bcad1aa264b1)
(k 8 29 0x2422042089d2a210e9193f26e4b4a481f06a1acb49531110d5111244b394716e214254ad464a282b5194844b45055549455455465c95244528991192b4484b713921c23656b562721889c8ea05f68d0f10f15a218731256fcad82551b4dc1cc87a3e4d84653926e47c4594527e272aa98328e59c9a8ad52447caf9470870dd0d090916ab82b487a42524b3a8621a1825695113a55c4494711106149454888912274a894a07c46d5310f1ac195351114fc68d391254b40f68d90f25a3049f922155495695653b0aca725c46a9551362be136c584d9323164384585e2144e4969aa4a89687322ac282745243aafe24c4382f26c8a8af9820ea529850915049b8d62962951900f93690a621742c28d911132588e5))))
(br 75
(k 8 25 0x4d83349d1622a43a8b92825649a9454e4869152425b89924625a2768c8a910a0ea4d8438750865d4a89235c44e545171304868228cd22a4d4609722544084284299a58922066aaa9d866a626a8a489542421c589592224949085d27228c9195a1372b441d312ea10e5c84ed392c48692516717233432925464264588b71234fcac9455444e89ba1213a264428ad12254caf88f1462324ed512824fc31658875132ab9091574b533086b8e55d214744441f44289288e90e22c849153342e4a913a534b70cd1d44ed070cd1729183a9aa0e22243e90d26412d2124c2724d44e8cd1394545484e96221422a5ca9a2643a8ad0cd424b70711212b4d510923c23c950993043343a8ad26c09666a4a878e1)
(k 7 31 0x4b51103349d12d19a528214a521c0f6669269d89c9aa14a4a89c8b91524543991e8c8224a509325446c8f1822656d0a099a1ec478991192c52509323a29852cb122a5683544652515a56c91a3a4dc5d57117254c6097f2365844c94d296254a0ace27e1357053b04152c5697f22248c4c95b48453455492a5a5049c95d26a45450492a3a485590c11394754903985299a8c8992ba10ea48c122284a1e4346f20e5149889b))))))
(br 81
(br 110
(k 8 31 0x23a2fcb39590e25849794b27e23a8394d18223a988918a1a6228a50d2b27e28a4c424507554b4852a8220eac8a08a18e6b184acb18d68c89f8b735a264244a52a4152a19452ea4fcac91b26a464358b74741f4aa9792a62ca6089fa622c68e9572964bc9704f2ba136528ab29611855495ade52d474b40b7aea2ad2b27e1ac3293124625ca695d112969352d65845bd5725e4642594b2ca51442a9211d1812fd430d623a838b2aaa132474b70c148c48c60a5e2ca48c2655546c51d194545045048e86a1c4489192b42dc8d94912b50c388950ee4bca593115a2368ca3e13f4ac264468ab3042ac5b12d23eaa85596e4648e9870de0ab454a1a360eaa6837a5e0ab10ea192f17a1bcad09895545450d5d2fc1d44ac9115a4749742455c245432ea624839552b24bc4e9632a22629191929a47d0d)
(br 112
(k 1 0 0x0)
(br 95
(br 142
(k 8 28 0x1311d4689322e20ca2bc9935a6443a94504d334a090d2329c8aa89fa2a2244c4750d20754c4cd232434a09450752e50703e93213257a4211a2860ea989324653309688b19a9c9362664e457c3d0b95156b12b0b89723aaea13688857c3d2140f4345390969281314943d1f4668359070ea4988d1362249d0929352aa5443291519a4c919115125334839a25043c8554cd0ea4084da222861383e93a1bc670891431f44095213213a2894512b0ca9083284d26c8a889099334be84caaa4b44b481232444d508d15e1a4428a92a22e4ad0689312743a9560cd50d09)
(br 85
(k 4 11 0x8693f2aa06a96a625042888113a1126084d)
(br 86
(k 5 18 0x4548d08a88a87b26a5e4a39612aa50434a8a468bd12a2248c95e0fa5c86f)
(br 132
(k 5 16 0x1ed4904b2220bc9a9452aa274c993328630409b09658d6519c44a8e9889312b46458cb9)
(br 51
(k 8 25 0x2562560fa1c5391870dccfabe104a682344b2a24649ca0e1eca192513a2240c23e88d0cd4549986b0f61a4868d10f20c66084693a0fa549360c63343087913a6a85e90207b26c4496318213128e3449b0755541b99f2c63e94307b434990a09554c4688470ba13432827232434a2826411518c7d0ca1143c94106a609554c48c84709a4683e93a1251323e8652f42f483ac61ac1121dc3a8352323d9072c611c4e8bd2be19895095147434688965783088d13612a3a88b0f24342341847d0f20e24583ab064553104c93607d2646083e8d108a30466895116988a951c3042733e14721a4c8c10f26a89ca0e3d8be04b0f61444e88162c6f)
(k 8 26 0x9ca6225c6a86b0fa5448a9365ec9f84553124c928a91020512344b8811724b42f8a90824948384e41c8814b4908aa8a20be4685d0d21849903d9326a84e48d1aa534548d6668a6a8a19a25a25a9891524a544a28204cd22aafa72154888792f43789688b20e51ca593f0f2246224999352b22544448688b2969884aa4a51caf0ee17c1b89705787b1842f92b0e22e48892d07a154184971024d8850279264e92110d2341f4c110d2a44c44e84b3543782723892d27e1129592f2aa24c24638b062bca0935082214a685c5232f5310c21a45488a8610e25c84e47d204254d53344d40fa4691124a09613c3b80c4cd17c608894b43c8650651128688688680e8fa26d39222184189350f25544a95e15521a578710ee14c931231bd3126475))))))
(br 85
(k 8 31 0xc8aaa0ad11f295090aa1114c4911aa46c9c92a29a2124aada1674b49093948c564a1a9216115aa086b04882f4c48fa5648c9c94967c1323a9a152c25aa191b21252c9c9495dc4b40d63a94d4c4af01092a688344a89224e45e8688ca524c292149412232a1a22a2b42bc9193947c2386b24a2c4548810a21e4a48231431cc868d11dc2748490e048491925294a88b113a4d49c8a19672444721a1622245295522a25c872b41a8272ad95a8f84ea622bcb486b25a8e8123274124454268790aa5f4b89952da8889d2362a49291f2242e9351228e8ad344345392961d4868870f4065236244a54949f9512924344344891508e9192b26a2aa8493906aa28989471625244391d2721412449191525a46c35aea52c578489a24851908493921a564db9a12ea4944c84d10e5149115a388e5)
(br 140
(k 8 25 0x11d2120852c49104c4912f49b08f2bc548cd0bd1c45d4444630ba4e45e8cd0aa4d48a85e9351522048e86f0ba5c45c4652364442a9222aa1f89d2e42445b9121721522e51d15e2aa66897a124382625e92ea68ae8ce06916f1ec2e8af1021949107319c5486f2542c4d109193925c295092b427246cbb9072b4aa9151aa2742425694a067424479392c44d8b7058ae257caf0a91ac4752b13948ca584acb125a4546a8a5152424344aa8a94e48e88915e21ccd0a925412b2c48f0d13342c5830d60fa86871123224a5868922255312342e4e5)
(br 145
(k 8 29 0x454969392ce172aa9112421d4970e226657847555097a8a3548d172534b391b09ca3a59c8d94d58c4e50711d444ad02b47d52457911182504498b92241552b4af172b08aa9a215a4ac25e4e4ad222aa8d10ee1c43440b2c22b6868468d159c41c5303d91a2e48911c1364b44c969162584889411225296722a9286885e9254b457a3e1410ee14cad29a57c4c84107d13259c8d94d20e4445f0e22aa6885288e4942940b1bc4bc295250de3448d91524266823a455492aa444398a3b0e344ad08f95eb08171261c466a8608d25a4e43889d2224d4428d50821e44c8d124a4d89294a1dc59c8923a3344985e8c121a5c868a5e21a588338af13a17c388850f24d4528470a61dca694312647458a4203195e4da361724449284721a1c46f4c409b25c17c914c44082f07e354568991261e44c4578932943b8530de1312f4b92862a495)
(k 8 33 0x4d86528a1dc1f4bd334479490ea11e2dca58bd11b27241c4385117a5348889d1aa1825289908211a2681c4911cc689361223b848a4a9886095e1368480cd4712e1d49585b0f624266899126294549251a244801087b12d310925e91109a1942e88d25e484448711024b83aab2354a389907e19c4983a95e4246892a0e61360964a92e2bc255471a212e848f23942646885248d2244e4689521a2aa877474334488a921225c4a8de10252418ca5222074978a9052952a693512a1072622629c91112cbd07d21cb9)))))))
(br 77
(br 145
(br 112
(k 1 0 0x0)
(br 152
(k 8 39 0xe7963282534cfade664bb95f2562445c89530e52c258571161c50726a24a4454512e5444cc9303f59c6e87910e0f6272172668298b92fc4b8578ce8385c90e9684b4a8a8a4ccb292529a59cc10c112d41ca50494c917e104438770c212c3a87d2565e91121a60c4891d0e622c6e87911a42821a494a59110ea5f85b10d2344947910d254489352bc298dd2ce21c9909c84b49949451c95232514af29a2449596712e6a89c86484aa72b589ca9a64c6e87912e1844e8712ce2149585348452c9096f14b242184438790ee444c984898247ccf96f34e3d9562222e52f04d4254cd264334d52bc3099710e1c4c396710a11d242255672725043d8319225583889c91d126839722b6075334bd19c21c4698215e1e5370b94bc5283052d3751b)
(k 7 26 0x214aa8d507d264a699a304a4887156928dd125292374a502f5250b2a294910a33541064a4a52567242125334d116124a56883972292282929391a22e4668952ce8a93508399a2946a8a92f22ac5ca320ad5250d10d12d4942ace5112485110992222b45587921a4b452a3e1322225484caaa46c2a4870af3444883445933410e5594a374554b91252b44949ca3e272908889214351d)))
(br 153
(br 110
(k 4 8 0x1512549794b26246c8691d)
(br 100
(k 8 37 0x66a3236623224452c96912668810fa4d43397a16e3a8928f22628d88f1315641d4bfa422428689298224a4c97313157c41d2f21e1312aa4b4a899b2825a4235192dc1184b8c621a4784ba4219c1f84b12625e1991b0c157c87a7608541cbf2123844dd1d0bf19a0d21321252f4969711447d2ba22c46891149165310f20994c4b193b0ea6643c898a8a4b4ae9652ae604b8975102244a09af0ce448e10d546cc1892ab24d452c468bd3043050f2121128e88d8928f62322184b0ee19c4681f4733045b9354844c49b90f1212248f0c124214b584c195d2be9894928a5549a9692c62628e8911c246d0d2bc46c8386725424a1254ecb199a838992ca4348d94511e12c709211265488689da42254ad)
(br 95
(k 7 32 0x22c308810d63346447d18cb292d1125142185923213206720e9c955454a08811394648d12a03a8c610c448811ec4a95f2f44342653924caf0a64bc5147112521411a9c9824ac4389289919a5489ca1e4240670f65545490f25a579322046884313a21c298972322151d10d0b25c8e1)
(k 8 27 0x9c89ca4a5e92b2aa244388a08429414640b266a4a5848e88e8c20ea4aca5a62304b381c52d2c61d49111d06623a439312122796e0e25484e8389526a88f11510a2742452528a534848c114a978274b74842a4428711724a898854a762e50d09502590e9b90f2b47092e264498a6896a92344b389112515a1ec3091b294408930ad2bc23aaba124bc4b4d524207325e528d54641228ca0e12f4650d04b8912dc8da6215a4c83990d304708f20954540af99a9c983464959414c410e8aa1e236848988870fa59c4a95f21e4b92f12d232838224870fa3443c9313042624394a0b9244878e50ce2146888918225c528c623286825ab8a6ea288da3a21e4248e84ba624bc908d12363a8a493120e3049790d26443c8e9192b419c4d49112a3448688512620e978330ea2947291d1321728d973292504c28ad11943c60a763848d))))
(br 73
(br 201
(k 7 22 0x13a0e5254ac96708943c90884a2a55cab0f62326685b97a2d2534b903951b2aca50b75ac19a4ecb72ae2628891528a524b58d10cd2e45291a2562642bc7b09ca621b4ad95f21a4846aad65f89b8888b71325585b99a2326a8988a919a92898a8a4e443cbf14c5342f4bf4bc1722bc4353b2d61e4bf1ca8384e45b26e1645590f05b99a44949095a625f89ca1a2fe2352f1314244e45fa0e0f64a8a9119484c9119145454dd)
(k 8 26 0x11a41ca687110a354889991224bc4ed1908388f2126497a17e09d2fcbd4ac2fc6d08561c2623c96e2a448459c3c8b71874b4319555fc869563362fc5308497eb58afaae112878878af131324ab898a762be928449522b68690746c0a65594a2b220e214cf9ab17214cbf0f60bf4450f1371ccab8ae888a1e3c85fa8a2dc2550909597e8a88aace152324429393028d83248d87b61c92835a1e57cab915152534528d507330e2149b95725622446c3994d2dc528f215e1ec5c97e6689b91ea985f94d1152acb39691221f453479089394534aaa1e25a6489d84493b0da5b8d50ee15e8a8b9212ad85594a0b91e4468850da274a29370b94bc438bd14a2a48f12b37573))
(br 57
(br 185
(k 8 28 0x28a3c95f272454ab9090794bc4a8a89391aa668529723445c415a3c8951222044b47b4ec3884b9aa222a289928207925cc905b8f21184647912a14cab22a25a4d5095543241ed0f23425cca91148429414cab19a9b9590a50ae3246086d22a14a14c548810ea254970c116c4bc630971aa304568af1ec7d09da424d49292f28a5049b92d0ab4646684b88d2224945e8912b64844c84109711a2f45c8d12945a4ab2dc1223c9828f82ac52d3924a58caf92f484b48532aa4dc729151728684684b8ea2644950f09753436820a3229428e878972ae294548bd0da3d80dd3b1721a43695f1522bc528bd09c112208c6478e11090951f4dd)
(br 155
(k 5 21 0x14d43ccd2762bc7091d2724445482f15a15a2765bab24c41e5471712764449c94d19c3189892a3048388f)
(br 169
(k 7 21 0xf24e45489c97241c8a919079324338ad2560531322bc83a624648f92b19219c5692a0992be2352d2942e48c896a4aba85643ca62514aa9070d619cc588f23e55d3b08892d0a587d0dd774ecd394730e14c4791524a878959ba3842ad1d11115929a51cc39571924d48c92a8485789289ca3225c25d2b1713549d8a50f221e8f822497534465572dc3185ba0e2541eca91392966882c90f28e4649d95f10218cb911f424cd)
(k 8 28 0x4ecaf55c8791f0e21c25c8530572f44286711e17a9792b05e866234464a58fa66c4794d14a1820da3343347509a448468f22768e8911110fa5287125c1492945e891182968c90661044c8e51942448e8e52e42425243897126a214488f2075534cd13232446a1e0752348c9a25b84848892e16c469391aa2f44c9572be09c178af0be3243f86725e15c25c9507e104838c12b4474668a50b609525c372a40b75bd79111484e7898b260b74ad550d62ee2dc62d5955c868a58aca5a4e49a8af1c261c8e89527616edfa3e2562dc7286b21a0b88e93b43c12a1c4a687e0f2394c110a2b55f08914525a4d4868f20f29886d0e12964a83c90d2bc255cf0fea389692b69cab))))
(br 169
(br 112
(k 1 0 0x0)
(br 132
(k 5 10 0x16e2b24a93111546c2dc8a8a515e1944681b334478c1)
(k 8 30 0x5908926e5f8c907b46ca389103f15f0ae8d95b0ee25c55c8d95b0ee25c8f8f65583a91a24a2fd0f06d26432424a09e8d9352caa58972ae4dcab21e608ab90f5642fcd107b4542751d1ba1f42726686b09c97e4b44c51b2be51c368772f42f5110bf2ac52c5f93a1921924e8c13544c434ab21824883d9a20cd21e0c46a90726e3448a84d1f4194751221dc1ecab11a47c992bc2223052d26e16c6e94720e0ea5f91d2e41aa558968d510a5643450f2243e8810892343b8cd07b2bc83867036264790672ca334a514b2b4478a586512a3044794902a2a59572f56318251539145262a68a2ae61d4a3898a6e1752dd0f0cd262ac85ba2a46c2d85b9ba204548929190aa4d49690f0ce304a397e097334d50c92645688a90f19a5285fa3a14524a294310b71d48381b23618c568c117e3c852c18a622dc4c51b29a25c408790bf4549591f0c923a2643a92b2ea4e48926e55c5688e8752942fd0f2ac53)))
(k 8 37 0xaa9392326ac6a95b2de4d4b384eb2a17aa290d096444a391f11e55c728911325649091b0f22342f50f23a01ac8508d9af232359b72de5353915c408990f261c1e5bf52c8e94707911f2152109da724848791d21a51cbf14769c17d5705325cab1c223284815c304bf2ac838c208910e12c70a4a5544586d2124848e8751aa46c308791222343e8d1132668bf85585f8fa1e48889d0cd235312ae5343090f09d46417ec78671221e48da0e3443248f2bc25a9c8610963544c89111a978479190ca2fc608e12e44ec8691915b4745c90923e4e49789099241cad))))))
(br 85
(br 112
(k 1 0 0x0)
(br 110
(k 5 13 0x8e8a4931454a686b2124ac4ad631432d29688a87356410ea197e14352c918731a231893)
(br 104
(k 8 35 0x219125287729617c318bb8a6242398bf0f22c40651d4bf23e2764a8230a60890f5630bf17c2a8455550a25a49691d0ee398b111a17e3c92b26450c1d49923e2545d0aca1e4380ca0f49593522a11cc184f236174b386d1262343b8ea4b41a96926e52c9891222cb99531321e4b7098a8655c8d9230909328e83f04f14c5483b8ba2342bc6b16221e24c870752fc2f1212624548d9550821fc4596712617412327e8891b26290a3a4e4408791622fc4e8b20992fcc103c92d21e454c4a4a0842e89524411f0b259cab9162748da3a0f42389912a12110461115244a98438f218ca58b106a56871)
(br 56
(k 5 18 0x23e2aa4d48d86aa623248c8aaa96286b392a192a2893302134319211622865f923)
(br 95
(k 7 26 0x50c254878753541264fd4326413948c1a9630825548b1265fc368891024c46489d1522aa2628692b444126869320d521d1909954c4e457a4a8e8554ad12561cbd94b0ad60cb99632a64ec4992b29a2728693151411aa198208693254c7b1261323688125a43c8c84c91a2f42649d28a21a608c61822b509)
(br 59
(k 6 14 0x53264398c90f64342e9391ca214394282c68e508e909152a623e12b1114844c94a4549a8971cd0907918c58848429852b665dd432a62c51d121434ad)
(br 53
(k 4 11 0x4ac8c8851626a8532723243542192217421d09)
(br 87
(k 5 18 0x25aaa8e522a4349c94b26246ca092307e46427e9da1e0734c43c8b217448887)
(br 73
(k 5 15 0x2f0eaaa85910a454989391924649185d21a2762186d)
(k 8 27 0x3c91112b14b11f256988532ea234d3a5a4d4908551ca4547309113144443088963295230534e454c3f090a86ab821a3600624c8411d4988595549f88a8c28889112e225090244534c48704ec918f6529392c646c8485346450d0d0ba2142b2386908485415349b92b14d25c485111434fc8d839a2a3041da1259ca584494d236644bc9612920e647c474592365453b27e04a8e62761793f50c8d8a1a561bc92a1e21ea98352aa2860531cc56c29ac60d4bd95327e3c95112aa584a94110a1fca484127e46c3184323a238878e512a9b89d9214648a8a98a4a860f2254485492223991908ca4217ca89115348d88ca2a305092942c6318aaa865849296222252c0563991510f4e41cd350430cc9b839a3e2da5545324a0e6a294b50c7290e2924449b94123e1492a24848713a5d46a89a9228e9392c65348d88ea4a4644aa46122222919212ae324aa919434ad))))))))))
(br 69
(br 145
(br 112
(k 1 0 0x0)
(br 185
(k 6 27 0x4848d90725a4691125e1c4a68810d247c928cd514434a49070aa394648c1242494579622142b4d511210d5149288924c15a5c93a464688951321494844c9252224648f88912a5290f)
(k 8 34 0x2921352b48d90d1828a8cd1ca47c95972a299f0871cc6a90f19248415524205ea187512261c1d57929a17e4387328221a3c8909925682b19a2c48fa8a21a4995e28a9686691215e929190853444a8990a1a42264889252aa43c4491923e254a50971072bc429191621321ec588cd1110b25c8850af305390f22565284e8a511225438899244234670af0892649791b2561cc4b89d12264a622424e458951236444d19071a214c3c9250de4c4869190c215a648971432721048c8b1236544988d10a6204928fa0994e4d50991a42bc3e9262224e4b191b0c2104a894123214c40907262494348d519224c4c90a3066642c4772742b48a9221431a21bc4085332e35498897132908e615a3552b0ad22406aa48469a21d44c8af0734948c8892625285f99a0ad1935251505614c1ec970de18425c7912625a83873093334b947412a454ad132294dd)))
(br 153
(br 110
(k 5 19 0x11517e2748e94b20ea188112e5344986b0fa4b49889896e2948691b)
(br 87
(k 8 25 0x6481d4632fc3c9070754c44346d0ad17c3047d232192398810bf224182908648f20f28791e084a2a304209251154848394d2765688910c18c910612c40f26089111e5c85644395a528879a21a266850c6a8a58f28790d0e14644790717e4a8878bf1224544382f07d12a468a18f63249314321a4c49294d2ae23c5294b26e0fc7091b1320a291a324ad0da394668a50ccaf85f20e24c23823256ae624c2e48f19a3442f89607b10c4c8931a22b8760b92dc4889091e3544391520e2fc6b)
(k 8 27 0x872dc21c8792b2429c943030a1e8d85d0ce214979251aa21e6085c8be2645544250f24a0f225d1d2422128c95a14a1824394523a46c2f8d524a2652d08c90e22a8e9a214a1bc8c9312242b24b92f2324786092f0b125e1ac1789d2625c89325a4649291d1aa5f84e92b132294244b117e6682948d1391825c841d550ce4744387310a5688488c9725f8aa88e8b995a8c8673462448f1551574749292129a2650d14b2d287a760b112225492a325843287713214cb988925650c6086095a64812e528b946443ca18879aac095d143214a286a99a212468baa7243490931042a1e334a29572722b51b0ad4bc25e8c9435044ac9929a1870b95cc3795d2dc25c8f11257c8789912a9682e49724a46456a0e21e2e4c108491e244608cd15a6485c9072722728e8852ba2646697eb18e1)))
(br 161
(br 110
(k 4 10 0x12a9595a1ac498b713a2fca590d)
(br 100
(k 6 31 0x15a60831e9095a47caa9452564b49f8f65dc3687110227e1f48908f4942656908f4c44949325e0ad4e4388552c41cd4b058a724e8588d21822b8329222144ec8e8512d24b4928c12962144989d1324249896e254668e1)
(br 95
(k 8 32 0x21e909550f24bc3292b25a474348710da494159311023442f8c11121092b43092d0da224689311620c61ec750e21dc9905051d21e8a86129a58c8392f2124ac968690da0ac988791a2304928890612626a8860992aa43c848ad2bc950951aa514498a611a1949d0505354549592f0562749892d17121a888a695f41c308530ad254b90ad1154242b51d0e22246889ca620d5162218630d21e43682b1124bc838711a2304590ce2122989d5742344ca960992c48506a926668e1)
(k 7 33 0x3199a59c979412565c8790ba38457a5a0e688909242394339151261f44a8d50c22144c91a494868b111223c568468568b71aa5543b92b26e21c8d88d9725288f0795a4b084740f2a09595b4b28d5122254aa8a0a6e1949593515b584ad0baade474b91cc484484a526e6bcb492d0da4ac9a8893440792b44794a428174610ca21c4a9552b22e42e4892ca9f82b1752ca354aa92b12a5a48892d4e42e48498252c4d41dce39594751524a3850f))))
(br 73
(k 7 27 0x3542fd07236588870b74fc2bc6d0cd4b4398488af43c2e4a50bf2142e45b8671224948695d1a2254159090f629458ccd27421e2bcbf45443c890b98ca4b4728670a608c8a9092561c4ab91b25e2745b8731222943b86f26e4c8588838fa2743190d22a3348e8a51aa214928891321d4970bf07b2bcc90b937425c4543892125e15e889252fc428890b92544c87919a294848588ce3748d82bd372447285f8af32593)
(br 110
(k 3 3 0x16e12e4d4ad)
(br 25
(k 7 29 0xb910914d2b4868046a425291d4ec4489fa1256ac6335190712745ccbf10d4dc2fc9909f97e52c5311e08f1cc9889d1622fcc9057a324a8468bf1923584246aa324b43488f0ee4344493113a15a5c83a90e6ecd18b10a62568e8bf05ca3a4ac6b0359722545f8b10ea9c89799217e6692e29a05691e528b710e4849a847c468c926a398b94242dd6922ab989d1622e65786b34635460857a724943391d2d62fcb391b0a6878e1)
(k 8 29 0x5348792e56c4092d17215a2885c8be1b4041424428650c64791f1924482dcad67c1928484110a2044a8fa16eb484ca2a4e425d0724a276688d50369724385c99a1721923d88d22a578848871726088a91943443c43cb924442415a3c90f30a19446965464ac89daaa0e52b490a22354b68d120e4549292d28a1551e4968d12c221c8a91123e41c478952e44b4c108d13b464af19a528e107511e2fc84847897294708308fa17e5782447d13a6485c99a11e0fa334389926a82949d214448978208878f25290715e4e425cbf2365144645f90a15e4fcada961624885f97224a6495a08496e464928891aa214339212948e8e112214a2541bcb923c2dc9910f14a3048393928e578224af32421c56c535094845649099f43c9290d1094742dd4b1112125c85ca72242a28c120e5684b497212484649251aa214528993340de8784a8ad234d11cd63)))))))
(br 86
(k 1 0 0x0)
(br 165
(k 1 0 0x0)
(br 73
(br 110
(k 5 12 0x2561323c8330ee234474b914a2f44884492b1a24548e9521524a8bf)
(br 95
(k 8 39 0xf256c9b93f0fe4d436a6235424292a1e2625889891a4646884c92a099454a09351124b49190f064c994c5251d40ea988810c6454590d628616b0b22345e86b1d5314442a6c385ac7b4cc4cd751312224349fab28382423292d21e4c919246505630a0a4a4645d0db8f6a295e24a4ec6685d21a1aa358578fe444a285791a21e1d42c86b2f43b87d12c454918bd1124392b03546d4e44e43546892524648415d3f0fe4c90f2325548684726602c2581eda308c1d95e0f6358578f204f2640c82b2823243f9195742723e8b20651d44c4969a2504359120a9a0e579750d10d11f4c5a728a89190e1dc194434b1444344cd1072351d25e10e2984e41995126a4ec9196f2bc158952321543c92b2ce4bc2bd7b0b14cc8786119a5c85c92e0838fa2783c8688fa3344087f16243c9925e14c4b8871724ac5e93a09d4447104ea222bc98a1223a48485)
(br 100
(k 7 24 0x90a765788dabe1ca839250811d4378484af2649789523c3b8550e21312422542bd3f23c9790923608eab247a0e1c415e3948382525a4943689523c3a8711324ac97a723e848420e9d9624bc4a91e20416e4941650712a4787b30e4bd310aa1dc9d0b7214548cd17a48c4b891)
(k 8 32 0x4441846684e9a2494535310b921e5782bd19574464d513141c2e5230e521439887911122448f2172334a908d91e1d4958d52424949192f28641c579492623445e94a052a222049092543c7293909658c438af1521c46a86d1624549892320e2149509d08a92b092174b3abe5949a898a42395190ee1b43988c95224441c3a8f63346a85892b0ea394950a907b2e48910a1334ecb705c8954fc5b87515f22457d1526e5250f090aea4442b86525e5283347548c1114644ed2d4ac14496a3a3944887534411e43cb117248c4288915d4b4668d518c22443c3e90d2423a84c44883d2225c8851a22e62ca878851229c9370cd224398a21552e4a29520ea4a8464af19a44444a2a15e6a8589152561d41d49541c23a588911123345c8c6162214888a948d712340a51e45892a4c858825e959352ce5643c8ca0ca888b106543ca6848a2a474b702d1c41649d0c607d43c2c9670f24442dd2f2464381f42d29497))))
(k 1 0 0x0)))))))))
(br 95
(br 135
(br 106
(br 102
(k 7 34 0x1592320fc0218c243942104368590871c44488523a4ec19c630871a42891705090e908751922d24b8811554e445c9d1211424648e8710fa224bb91712e2596629a21c4289d0a60f43aad613f30e5349684f23a4cc4285b08648ca12d65543487d0ea1c4409390b32242b8770da25c958791ec24a409210a61ec42879112144389062344c8508b89665a83d8950ee5c84b84649d2ccb7)
(k 8 25 0x7b16604c9623ea3a16626845af213a5b96107d22a2c88511a3045a813c9d1c44d48e85732618cb18b71265ac2bd330aca3a9b92d2840f6a78871665584b94b2722ac95090877584b38b726e5bc9691127252c4188b1391322749a89529622d2510a24a27a8629e2bccc85baa25942853522e5fc284458f62323895d29a142b086512a5641668ca421429688ea6e2aaa1a760874648891208753c53c930b112e097575111428e8950a791d0ee578a78c223449a4212a23a9a92122a60d191392acad029a762761554ec43a3258c4ed5915506521c8c87d15a0f48aa3a08e22a5b8771d49311945c11a22c5314223a4544aa865585454f48cb91231191554e48a94324d2b))
(br 92
(k 8 25 0x4cc4596e5dd1d29a1c2b08474ad60c474bb9692a256d730aa22a5a895093115159504b4a86334aaa6a2869d8a691d2668c88e95532e61cbb9512764644b832e8aa6612622d352325b8498ba23ab5ac60b729a2863c89ca32498498fe52c4dd332ce1dca3850d352ce51c8e94b27227c3f956a984dc34543454a88b52328b81e4b70aa9262851911545c2dcab04996ea1a5629a0da2345ea2a474459361552864594108b1841d48a84ea3a334930ab344584499369684b42a96d29653c589512d65848e96e0974d5170ca2d44d92b4241434e51d48c25c4b42a94129a2ea8c96726e498a995622424d1511d2b44dc8b049a324a98308ea724dca693b126604568a9296a18a79771362743f93713b25c5498b4ac28e6ad4f48c0fe388950ba4644488a9265aa220a62668a8e11562a69d827c5094b2de0cc9f8ad4d44092d1c24cc9b93b13aa189b92b42450d110af48cc1)
(br 85
(k 7 26 0x48cc990e5b4ac8990c624cb18b31114241164ec889530873451d29658c344c10772644a8568c12968482bcc115a8b813e4695a2a56711d4954309285995a458a12dc0b627496a7659ca390922205c608d112a09e298630fe0954ec371060854744a92b10c64c8724a16eb192315e4d8a5843a9e296bb953089464cb91724659c444919692b65549d9772c63448c8b72a626c4ca3a4ac50c578c1494246438eebf821d872ee4ec9587f18224ce1)
(br 78
(k 7 22 0x4442daaa8599392aa25ab39173068ea3258410a8ca1248c9585349d8632d64b4ca8fa62caa96711aa48449111665545484f2564b43ca860e224c2ccad2542c421c999432dca10b092326c438ad27e50c9c953084a923e9113042b4534b0a12214990889366883e84490a444549391552cc6884393692817a8ca720b758459a4a3445099a0932b4af)
(k 8 20 0x848589410e28e850a5a4ac4249b1395544b5110c11173068ea4a344534b985b84ba224986709b4e4535431334fc4442986b26619c9c90e49413253c84ad65784d94317c6088e8b72868a8ae07115c53454d414943385928622a688b31426688e84985aa3a23a3d8471424c84aa7614c25c579661364289d9822f652cb79675fc4949d8951a213c6094b16153d4314f23ab185dd2522221cb382b29658c60843a6624a2989b28e484e10494af1424d49094d16a4c99a1192cc669230c61428e85b03e9664ecb79371629996319c0974744e53b13619cb79321f45488d16a464b18c12fe1a23d8a122c2d42cd1142481)))))
(br 153
(br 87
(br 163
(br 69
(k 6 20 0x272143142255152b4548771321525144a89914213298843a2e1323b83bb262bea183da3a8685680626c408549621391dcc90634dc51883)
(br 61
(k 8 34 0x811394ec0554ec8a88d04d02d1f4990a26a84d8da2ea565530a8a1a5e86aaba3384c82b254c98a2a4e4448ce5042886126c9a8c11a220c5e88d1d414610c6721216449049075112304408610409664c8409463442055319c19cbd04952c650d53343245e92d2d254ca097d286132a884907d3342f87509a0279aa4d9424242c84da321e4688929122e25346a8753044341f0c1142468130862b852c751063b89c8831a22c4449431328b84494b155246504b686910628d6122e41c218592122345e95a12d19c928bd0671aa5191726a4242f433a1a0ce8e82cca115c26c5c4d5324234ad0651dd45054d0726ca901d50726c548b12e435487)
(k 8 26 0x22e04d8ea54c2f90200ca190d00e45c4e89a8ee4249928212a5e85089b41c2c8d506121c6086a9062c420422a9c82ba4a5341d9451121e4bf89d1464d84a90e20c28c9893b2b20ec3288910626d0709b11a1e4409530c216c519351066a821cd51a21944483198250c4e8a310c2f48a84f286142468b210e0ea21c8d17a3446082b9121e418c835748488a9252c426ca90ee338182929452124b4909230f209c9b0b35fc8c84da1a1242e82c9aa2749f83289d41c548833242f4ad)))
(br 131
(br 19
(k 7 23 0x2c5550bd2fe9c86d1ec2d8b894d2766a8b505e8f66685e91218426ca909b2542f450cc924c3549d0931242e86498222a0d50bd5147512d4ec548b91ec44c0e43d8a14643352528260c434bd0921844991518c2a69c962174204c163c24d1704947505a50c49b1e5181849314245c4e8c11724393f)
(k 8 25 0x1946aa4a4ed552821645c94502749b282204a183b12edf82c8d658cc781b0663384398203b2343489917a63c4995a2623344ec6684f15252c35a4a648c789b192164494932821aa8c8671728982746a88911a204868930c15143f17222ca08ad48c21c4d9372f61266485d17230445a5a0c20b122a2546685d15a3188b00e13c5487e15a21c648612724990606e03f0dc1f46a9153044e8bd13213c9b3ae1242389c98f0b213cae93712e4981f8ba2724393f1722b40f05090d13b324568a5a261240f48109e2a43f3ae21c1b55900b9aa6685693b1aaa284341aa338ca144248d11d42d881152b88b913b10d4c4a095924646405cb94e44c4278cd2a25046886103e1240788115a24c8309b25c9f8f60865182b5190b9a1a465392864c42e4669594dc24d2d0d532517))
(k 8 28 0x24c1d4b312e0b28a9aa4395309320d870468431c262c4e94f11220c871262cc2f83708e48cad19200cc789c8ae13913a26422c438b92b5432a602f2cc7b0568f68c92d45c5bc12a3a8ad21d250ad04c8179266a90923a2e4425d315aa199b1d32cc4ba6e0872b44c83d0ae272598c91434dccd8a1ac61ac22c8330420ccd9631260dcbf95f1324d874ccd86b61ca795f0ae18c9b9171dc1023185b53128a44c32891b06454d509b1ac5e83088d21a438184d504daaa2793909b1945491517a9284b49b1624d47093b21221c9904c84ca724b53712e20d1d11358c1066496323a9f84188711a5685bc872f654c40886b1e3d8c3a9e16618230afe13161c8496328a2545691d1922c41a98f11a275430ee3381dcad106474a3)))
(br 75
(br 131
(k 8 24 0xaa961155515132a63545558f26e2e24dd2311517120cdd1134bc644a116323286821aaaa3244d3b22e2e25689b9192e443420d551aa2743396b27e4dca691727648d9b0631532966fca695931e989172462329da7231e59c969231aa24c4c94d2760919622f44393622c4986b2722cc3e90617a2845888b146338a9a6e226608ad0584755552f4944b46e9370f65c43498b0d620c918514b910e86858aaa4c48c9251664f8ac856555142136989171872628985ca7e9696b2a64949ca5611a2560ea4da6211a5a8a91662c6a88464716542f44c88749445492ad22625184a97208e408428a327c2cca133405726c608a9494409372ba4fca484e82149b2f4c18d526e2723d8b1a46264b893f54c9592f22e2d2899410891522844c8810ea1e43d84d8812825242c8fa968989631821e49f95525e2648b859a768683d9131842dc8d13e24cc9)
(br 91
(br 89
(k 6 18 0x4dc8ba7219ab489f0cd0d46492115a26e1951d11d28c4949791727e1369da1a2a62489d82527e454a68c110645c274cd15a6a86692544c26c6114d23a8488e8cd2120b43a8ad09244c87)
(br 155
(k 6 15 0x14d2726441d4cd26c4c4931394748b84d8cd21c1f4c89721062f40b0bd2824ac5c896a9a2c86693117260c5ad1d234848959250b245cc1)
(k 8 26 0x43a7e226869252e271c5a42e4d525e272a684990ea788c93f67cc78aa8908fa1b4990a08c22748697a0bd22a484868b2a32c38b90b24246e92d28252c3c94d2d644d3109b1aa5cc5c88713924a498495312f44b55d27e24aa684d94d23a2c9095bc0dc4d92521a21cb991301f4bc8b2762aa2aaae8cd2262d68e9191314948487d2822e453c6689d11621c8491d2262e5911256ac4c45ca7e23243490a5e1313345c8872124748989b234554591692324bc8a971276242a69411152e53965c164a68a30b95bc574d52842620da274274bd21a929365c44c8930c8a626683aaba0eac9866aea1328a88711a1644f866a5e2b427cb909310621d3f08b425671691064aca5887226262e19531534e48a94d45c32e1445c94d22e27c8b0be2642e4a30dd1d4438649414e4c1)))
(br 151
(k 7 19 0xc90cd49419266a3229e919150b219a4f83a8bd13224c519b713e58d0d06093e4b4b911523256859d1924a66c428c124270864a1210d24d1311314625a4f84590e4842e49319a15a8489906b37458d250dd26c26c4389321244c6e8f61164e48509f272608274933241d4869aac385985ca7245517)
(br 81
(k 6 23 0x868409724ac30539121384b591d04333429ec391d494102c385ea4a4d87087b0e127cc59092e22e56701ed1d03aac64b46089929a58442a6267c1d4a6a56318833161f4568b912653cd512544c44d3f05f15358d17)
(br 181
(k 8 29 0x8c98b08b59cb79132561dc554a89412924acb3859ccb936434a496f654a98810d52345e86aa9a1823e8439162645a45f28a2b484886a261dc6702b161304a691927c16d332254a696f2564d9130ca2045e85f19c4c87d19715c5686113e1dc66a4a1aa2de1362d8c91326fc3598365c5e9170ae08759cb79661213544c88b22e424d7b1e1dc48d7310922e4f890a9a2ce15d2516f23a898a6085334474b90fa4249598724c59c59d1d4fc2e24d9550fa2a4508c92561d4018172be5340ea325314945e91718b26414c8b19a27c5c85c95a06a1dc2b1c705649845cc1425370d53064e4848c109b3242a4751322f4a691716f44c4986ea5627c1aa4d9064fc7b)
(k 8 34 0x11d27218f1824d9622a44c8ad08713b226b79161aa9f92b064864a4a1642626a8572e23a829a724d8bd1c24ec898a994b30e59caa892b065c42c8bd192cb8648598ce4c818c4396648cad12517b26e9c8c925663c899164fc2e44649b2464249691313b226928b39924ad6164c5bc26c9c92b64d4d02f49b2da1e49f8a118caa959232484555970be1922c4c885936e65c4088d0be4e51d3460ec9d86b0fa11a4583313261c3051315a424a687757c18226e5349194b2f61acc19673866043c84367c959872a657cc5b2606e5996329e4f81724f8e122c8996927616c3b8cb91324a3d865c8b3242cc6b11d1726a94f2c64ac2b0b120c4ec2e4534ad1ec66c5f26e57c4396305336e57ca79873029c91324c0d522c5330244c498c92be54c9596310653517))))))
(br 81
(br 131
(k 7 26 0xea06e8eaaa8a916a2549910a5b444c1c55945444c552822264691717a2c29282792521a2348b8bd5143483a99a16e435191454e43042dc508c107a1ec339362342498322e334a684686696e20c9d0d6a1a4ca620811f49314722a4bcb488aa82274428691a259ca5833a4645ca993924a2cc869192624f8548cd29648c9c84fa3211c2783722e12627c9596930645c2789b45451d132e427c454b9232274ad)
(br 91
(k 8 24 0x3e89b09b4949f833a5e0611a258ca0a62a688ca7217a274cd0a68ce6a8a188c93a848374bd21a464b910d4741129f97f19a4c44b5612ce3049784da4a4849c84c42793524201c1b8b361ca497f2863044f93925ea58928b953c2e42968a8a7a42215311824356f0a12d64951d115181372434968bd4c4c192f30a21a9f85c8b317a274a799144c8e9254646dc8691d3742e42e48913654c5993914225e8c8dd23a485411d444c1f44f865286514cd29601f4651d10642517)
(br 73
(k 2 2 0x54d17)
(br 59
(k 6 18 0x8c8baa4a4bc9f867075132898ad0994742754307d1a44bc56a120ce27c4712554c53ca106ea264749c9431062b44fa1a0de70a8e09f17c898ad39e0dc279b727e4bc1986f14222cb9)
(br 94
(k 5 20 0x3ea865b5472ce5048c8ad09b42434884a8a54c928409c22749c8cd2261361b8b9)
(k 8 37 0x5a1a4672bea382126045493529261d432d658c97923242474508d121a4949c9531024fc2aa8e4c88488a8432a65148489d24a24a2384e95a4e46893f51c608fa0408c115a20c3a8faa3b6e0fa1b89c86f26c5542645bc7d0f24fc8a8ad2c60dc42a3a14723a1e44586329a4fc608ad1ec378be204d504755d26c4288310227c19d4d212138a69722322e454c969aa52d1704cb165148c92501ec9926c6e94b5bc0f88104e45c51c50c992e28e86a8de2b41b909172898848554af9452a648c96a8e4648691d2e24e44084d9aa1471871ec9b1ba28eaf89f23a98898b060c63488a9454246706a8fa455172342623548693645c9c8ad0752e44093f1711328489f2decb82c63a9b31422045983aa264bca186f45c53c01c5f32e4bce79b733e54c1b93e0bc4d93f106668b08850d60ce3782703e18c24a33a261521b89b0ad1ece1))))))
(br 59
(k 6 21 0x97856484b8e6cc918612422843388325650c10ea196b44c8e95a4c4668569232d220c3394d49450c9b8a1a2a4e450d3124a1a44e89ca9a10e4c84399a5b8e114308944d17)
(br 131
(k 8 26 0xea4d81d4b74c426e4549b14244ccd12617c5c46a8fa2924c45105b8eaa288a8c622a2048706125a25a6a84b4aaa2a46898a461474b57f2a23389885fd2d3354d0a109b4c4348875041d45886a94544c6e48126e24c20c5f10e928a49592564945086110e4c49f09299a9c84a83a96a2849b89327227c5489d4646548c86553109f2348c94329ab89392aa544bfa1a13119a35443932106b185128e4fc8c8590c61134c4a89410a232a20c9ba324944e8ce2e29c891a9a1634c49f97f25e5549c91929a86ad223244c4196128a43451d2d45c604898a912d07b464cd386374ae94127252c8b84da1a0fab983549b282b185fd3967d3b08aa62284a19692b23749b9232e22d4b29452825342e25347122e22a3d9134b4464278a622a60817c9f0f68683a9aa02f5bc8991733e0dc871311310f68aa720ea9d97217244c2e51922e48c4e90d1194e4a89410dd264a688ca76494ad)
(br 91
(k 8 34 0x3865544c426d2b5348c829a760c14c56f1062325985ca7222a4389c89910e134688932aa2e49587b27e45c568ca2d264cac91510e1e4219550f64acb193f10600c498ad3541f49c8d11ba454548992e655495a3a1aa1364e8c10c24ac4189f1262b44c8a922a58c21a4a23210c959392aa212a692522e2cd3714d0a2b6e5bc9f8592725c9371aa67c4c89d256484928b350c1728c915296296988599823742e48e9552a245c928b34dc304a8ad2868272b696310e4dc9d16a5949a87125a4bcaa8612d25043d94522e1948e91509d534a18449721725481d49b34426d2b07b4942a48304d96f2e43d93e264cd01f0448b31ba1b41b8c10ce3241f25e1bc9d22a20c2e43395a04307c279360f69288715226513)
(br 139
(k 6 20 0x2622e48e88e8ad35e4bc4c9091123345485c9af19a20c9f1661bc18c4c88d13e13e9b92f17c3718711c3d82864659f17c1f02b47d1722fe6092d25e0f86f12f21c54a261921ec4f0d533e4653b)
(br 151
(k 7 20 0x3254713e11a1812642f8b512a61ce109926c9c97d0e13044f8408fa132848ce28a3427088983e4e4ad04993f2b44d9720ce58c1f8c91324249d8330c670c9c856a261b85548714219c3590d2861f44d8372760872e491ace324319aa21a30403)
(br 155
(k 6 13 0x67cad03e4f89308718437450cc12464685851521a4d82351d21a4653919a2d6474cf98f2be1bcac92b11550c339aa2629283541bd256cd69)
(br 106
(k 7 22 0x9da8e2ce0a1184aa97b04d2d44e92d23a1369c8ce50c668b904d96a2cc7516f08d2e4ad21c51c4f11363c51c1f0750952e42e4ad07d324c781f0ce27644c6311d57c5bc9333e23815f0d46088726ca696327e1ec6708e37803)
(k 8 22 0x2de2cc2c87513a1ec568a197202e53921c6e8832b42b49d09f2249683e94d10e38456a4a26210a16f44c994342b48d1ba23a9184d9395344948114142447569092a1a708ce0872b44352519220c2184700607c20c9f09e006378b901c4e489859a86274a69690472e470833936db81f45bd5f10e929632e238446826289abe544ac973366504968e150c58d4d1132e4b48dd61d4733e0875353f05689f5bc5c86e28e28a1364e820487334868339c21c256a4a10e5c8cfad6b381f4a5a8e5044f821c928ce4d92d08696b28a4da460c25c892a7225a95857ca090a56421d4b48421a339c208108925a2d49a94d15ab78dd172a3a1209921a2c46892b08e2d4a693951c5c85086e94b2724fd43256494a695a164418238a192321c3d8bfabe262b88b1b2e2869c92b24a4f8e1454c1)))))))))))
(br 159
(br 87
(br 131
(k 7 20 0x15523a51cbd90e52ca9963226234648a3a3209921c264672823043d9d734e324468b94b4c396b0a18891ec568568971d450d3918215a5988108ea724989891d2642b48322c08e4c88d28c2e2504a6959306b78cd1524549d8ad08d1269c8372965aca384e1324549c89693910e4dc4c9532c652cbd19251c0f0270c14e4b1)
(br 163
(k 7 22 0x24219a4848aa324244651d0669469888c8c5a623b868cd521a2628e92d0ac2229883da32a985187713a21c549060ee1462855318221c2b95623222298aaa34623a869592ea21d6314548ca4861cd508cac21ed210ab4ecc995502acc11aa3da461314450923a242baa26159296a988a91d44c296899aa20ddb03a946434dd9310c63042464547b1565745886321230415a26324a696b2720f65996309911c0188690601c8b)
(br 203
(k 7 21 0x2221064b8f62653918215c6485195a0ee8e9832c657c318464b319c3051303a89a906305770ce474ad9932fe58c438572262cd151931110dd3711d424226584318d511624da72c65dc51a422221aa0f4848932b44b8ab23a304649392a64dd87)
(br 51
(k 6 20 0x4e44e4ad1123845494304b2644e88892d12e4e44e464d15355370d530415c609920c93046b096a6e274a18c9182418548f6598770b658c138a3)
(br 155
(k 6 19 0x3544348a8c92462622dea49b11a215caa8c184ca2a889711112a4ae89899a5d51d0d156420d4550c0568a94f2b2568464ad4241569c90914221c5682b12e2ccc1)
(br 100
(k 5 26 0xd528aa19191c23b83b1024599325a274359832c654c138cd95611c2ac5722618c2ee3d9262cc60909)
(k 8 33 0x2da29625a8888982244317a55a865341aa509663d8599320f66086b0435152b41e83b18c2649321c2ac830870dc0b21d4171822b43583b0c62ac3b88e54c0892ad4333612cb58930c628c6084395a57ca984e00c08b4447b0892ac238571262cc2e497077242664c189ca2228cd5139264222aaa4612e242a78869c2664a99831462f45c95a1452b5090a30b12ac4a8a10a1264444a28e148c11668d4529e2f42b9092b4498dd92e8a82b5431562643a8a3246b184e4a890924220d432625248c90d3b6106d596b22270c5685145c8918b9354aca8624286919262132519161562d828c21cd569c018860a32ac2704c4a321a5fc8887d2d62b48c8ee1b93b14358c2fe20c5694610d5303d9460f4668a906612c159632d620c458d605610c5188e2725983554315a49849849a222e48a8a914223421cab0ea1ac5693b2a62b89747421c2b4b330577)))))))
(br 63
(br 85
(k 7 32 0x568172a1854a262ccb48610d60f4870ae1bc1388110a53c12321c7515a50808c5088985d0f22c45c8c12b44493121ca7891a721ac198632a6468118aa11d21d3b14923a8492b1ec9b83700630e708990ad28c126bb9112724dc1b8ee030a260f4c586d2d266cb181ed114745c8a9086438370ee4ac3189314728c9b8e10b18562b89917c64883)
(br 112
(k 4 9 0x14d28a2045c9530b95542da504b94e46492b)
(br 89
(k 7 25 0x2c244c8711541c2483e8ae13a9c8888a213aa684ea8e0de4182b4871d421c6710722a5e89b99254c514cd0b113a6087b146098a8e514a98370a14743799a48ca79072864dcc18c190e2428888cada29e8a88e92144c07d4908729a5684991d15a2c488843a26aa9aa19a46421ca117a424354c918240851caa8bd1468993926e3050d)
(br 53
(k 3 3 0xa341c16487)
(br 73
(k 8 21 0x20e9c822a9bae28e88e9595542aa8aa5e2c6b48c90474a4a2a5c89c88897225451b3e9184dd394344353b0b683d91d0ea1dcb09724ac9b94f4e4ae8a12628c89b92f23253c5188312e41c9894359c67c8e9232562646908c946474b39371926684c91d282908454ad2465a43355512150c8893b44c09d1d42593512a1bc8a8632e4668870a12642aa509aa0d50a11d43eaee25e8383b91659c1d46f28c2e412ca310e5a85a9060fa64a5a172264b797d2d2504969870b953450d11143474418569924dd09)
(br 65
(k 5 17 0xd506f264568a934e5dc868bb92e50c9b8770cd42451c631922c45e857)
(br 155
(k 5 17 0x1230b610c19aee564988cd38e67c2da474872b25acbd9c729a505391920ad2e4770de0ec95907)
(br 75
(k 4 5 0x962e414c630fa0a112da7)
(br 187
(k 7 20 0x750a914b08691a8a95a09d475390c2032454388c10c23a90e4ac5c47714609d22c6902c9aaa680966a8a910a62c1ea3a4ac3a95313a2049904b2f425e5d4b596317a4e4a994d51c439433342b454a763164ac2982716259c2d8371bc64857)
(k 8 27 0x378991aa112408c12122e4025b2ad1971172b192b1192622843e85d1122c6242a584395564c08d0751c0ec979315ec2a40383e89916046c18424a35340ccb110716c648d597a26222a43a8608d21a2e4ae8bd28c28d4300e67ca785b10ed38b092d21a4e4a497948c14c02ca3286b386a8334d517a2a4231471425c889b2608b1aa11a626dc20e25b4e5ac2b45314716c5ad433060a2b46c588759c62d0d051a8e9185c90754c3354f1ec4ac1aabfa8e4bd3b0cd04551301707ce3a8e66cd396b28667cb398303393241c5c8d505359c22643889a0e56898856a72484b491350c1d49c86e4ad630b9424648a30de4582718c444574a31dc2c24543d91125e4244c9692aa2564752d17a8994d0d5b1652c6acbd00e21c2db462de28c6311560c11321d55316a1843b3e356265530bd1dc5556729ec3857))))))))))
(br 75
(br 112
(k 3 3 0xce1d44bcad)
(br 89
(k 7 22 0x1614c4bb9532ca4dcba9192462228e8838cd23244d1513128a8489195a5ac42488a9a22a978c11114844249799213747413a66a322c49092f1323048889b95a52491a720752421b4428510d22044993910e1343299a1128a8439421f44756d16b524568c13542c28992f2aa4e50d)
(br 73
(k 8 23 0x4b43ea5e0fa23a568bd2464e8284568ca8388e91213a4085099a0cd275191492324c5210cd534475390a6b2625a8e84b29e455370c90328b54c4cd15a44c5090754c4843a8a322a2d43688113221c9a8832aa474232669154c4b682047d4e4a484b4cd574468693544bc9c83e96e59c9b8bd29a41d0d0ad1490ad5dd1513922a8e89ba9a3468385681622a18c8d21a23a2f496a6a25e22a0b74c5391943197507d1c4a690d26a2c856895a220caaf94d23a848444a6a2a524b893b26e4c48c90d26a17a8388a14257ca686b10e164b51771152b45c44b5632462590d354b9)
(k 8 32 0xc60c6455132341ab2e483a564d49796110a1dcbd07d19ca98409061725889926e1724e8468b71323a8258b73540954c4d513a504408468bd2e4264a1334424668a316e198564ad0a14244097119a4d49b93125a43821d132628685649894652c429611622649a96d29253c8a85c8ad464409930d51d44385927632e91883163274869374e44e40ad5dca328a5ac6085312c8485ca2241c09ea78ee4bc1392f4b925e1d44c9533262d93b12b22a25e968991068985ca1a226438f62121828999208e0ad1d47d1322745c825a7617231889844d771f43193721c2d42dd2d2ee4e4408c926e20c5900b284868bb92326e3356b1554251d08b19a1dc2044ea125044ad2310922289a4227621c5c87b10635857))))
(br 81
(br 112
(k 2 2 0x96939)
(br 102
(k 7 21 0x23a6a95312b5144e96704e534358631721dc2649329e0961b88397a0fa2243787726a2d4a988528a1944689d1325b838951282124499310625745e921132214468b08ca0bd2dc3192308a1443b9352424e89c9211724a8839023a8096a388e17c5c85e1470895844e932262046b09512ba2044c5551314e4a69aa23aa782597a1dc12c631430465b841c5ea62a28ce132075254d51a20f6408bd0962dc83)
(br 51
(k 4 8 0x13a13a226379450863e88aa1a11a6a8bd)
(br 65
(k 4 7 0x9909e3e85ba1a1dc6a8ab)
(k 8 27 0xea16b4752122210a4eaee254a692f1822345e96311d12c454aa96e16eb380aa2851d5bcb186f0c230497a5a23a178a9060a268394b13109d3553908ea2a514ad13915544d0d04e44f2ea1169682795250475013c752d661c4e9712722a5770a78a130627a865052b0ab11d0b693953c6a8408fa5449888e846bb8a1939296d583da8e0be97811abe3a8ee0a789e3aace09c86b24c558955dc2754715259c458810f63782f11529e44ca095a12d26a1e4508ea60863055a2a13c8988125a0f44703a8be0cf90d2da498be1e43d9b309344c5a96950c9794b0931bca38524753041784715a2050709d023254838958b712c5483b95a0f21e8812ce51c178472f4b9054a262144a88104e49d1432962d42792d1495dc919161e47508e57c4a8812e421a8393210222c7704c81dc6f1d46088d1163e8be132178bd060a0e2e46a88d3563188995a0951d4ab0dc4548e8ad10a27424c7715626509)))))
(br 112
(k 4 8 0x21cad29a58c648c116351c21d39)
(br 102
(k 7 21 0x11a1ecb18b522a2c24749b8531064c8631430d243898a720c62645a93b24c4d4ae8832a21644aada11d464ba88313244ca887d55413cc192b2ea264419392da4e9aa08e8994c49d2dc2cc5091d29aa28d10389424243d9720994e4a89412422848c92f16620ca908d14d10e2644e9aa1d44193b2721134c4b72a22265a8d11392a41aa8e82c952254b941c25e508b90a135481)
(br 92
(k 8 23 0xc989e20e2daa189535a4d49794127620e2dd6325a35a67d111634ac50c8888d5653909ca5a54854b060a94743552b44c4e4b1a9615950caa8532ce3668885f2564e40932963b9130f6565430de0f65586aa5e13760c9697b296464898a659c4bcb382c91115223a5686d336a197f0d643aee1392b5630aa8714745899523250450d1125e292c18bb8565341e4410da5b84387b18c2b4509412324dc968508b52ca2b4d9937474298ac92a2c644ca929a83a2a0c61bc9d93125a05321cab16e284c113908d156898a112b2aa8e89d0ab17c9d9111074b455577152a38344d0a2a1845682ac548ad5dc4e9471dc9ca461610c24ad4322651c10e56a5e52c454630ad30509)
(k 8 31 0x6a94530a444bc8792aa46464891962085162499834344488116a344434439521929682c6b493711a2bea1ada664549552224b49192b3064e8a3877032a2a22a6a96921ccf93b284286286439aa5144086710658caa92b0a151c47495a0e3446488a96a10d2b4c116f192968909150ee4a8a90d525a4e88a854a5a5b89091925a3048389d0565a43b02a4754549d89d1622ea4986307c056aaa51d451628a82b4873545650d2764ac6489d4bc4b4a2961444204838631a24342828e92d21c6944ca6830488a624dc498432aa4d44a8b31121b450d1d06715a2f88304708d45424c21cad5142b4950c1594448b519440a121350d54c4919692962149d83391d2461aaa5a421843068a92321a2153707125a2be86a721028490e10e2b49d2561d464883264242424ad1521b46a95f2d2141454598568f6554408a90a9344969691114649886d0753542149d08d2851d075184226569820791dc5b856534ab))))))))
(br 165
(br 87
(br 156
(k 8 39 0x9d182a1860ad62541ec9b09b41c22c8394734621c8b97319a1f43d89b2645141dcb59aa1a2608c910718c68c5710725d2301ed3148cb695929e2544e9370632646a9a321a4849da2200f64ec6541c92a622a4408e129a2f4bf96b31e4b42b8669324d49b14548c41d191a20f65c8838d61064489513a28a5581708e1dc1ecd5086aee1ac2485d02e64c4c85726e4b95f22ea98554a090d514448951452866a93b1c21061d8990ae2f44e9532b426426caaa1a22e15cc929e25ca196b03f11620c408c94dc24645ca197aa284c94521c4e8b6919262194e28438f62da4e91507b26c4c49707b514d512512a2f4cd0c9384b30bd20e3541952525a28a5a9211a21f420c9d1772542acc10bd10245ccd10d17a1f8838c609d1dd590a49822748389519a468435152642ac448b51532646a83f18223451c834c45548381f11a5684688e384a3)
(br 138
(k 7 26 0x1aa4b45c8f611a5184c49b24a254548bd03c9361d46a9431463d906146c783da4228e29a928632e261c469110b255817058ca30464842eaee1b94f0ab17aaf820cd521c262a38b91a264c599432422845198211c4c43194326418c898c108658c514a085d1821e42d8432c650c3f0d61dcaf83729e2b897028c5488d12a3456320d170d511750d3503191350c2426aa4a5545e95a28e1dc8c92d28244d231112aa51d37)
(k 8 25 0x45c0ea1f9410d5166444608810232acad8f61662588996b22c1325995b45d4711758c45d4311728e2a48309511c0ae3a8c121c13215848c8b08d45c2b8e11ec418a29125b4a089d1825684087b2c62744d92e20e2aa10e898c90971745a851d312ee9188b9474640b51d443a0eb184590750cd51c212e106468e11aa1aa64a8a1471ec8baa620e4e83b9472e421c106919432263048b8c91ecab4b404f1dcaa8ad87a26c9a8c11663340383f09628a8390d51c41c172a60dc41c1569887d4844b48d145554a78cd20c1d42f0d52b4239462862cc2f5474dc45c284c90c12b44453717246509)))
(br 69
(br 132
(k 6 19 0x524bf84196e26a56859a222ce67c5688115657c259132ee20c0dd1719f585430ad1434453717b165484c90b32624454706513625c648b328e978a189790e5849b85aa9a4b48c9312aa20c3b8fe26e51c4f)
(br 86
(k 6 22 0xa182c477494919411412d4b089716e5c4a690722e4bc305390634dc88a2a4647093b01f97714648d5f29226451d3b29a4e4978472ce2dc2cd1709738521)
(br 138
(k 8 33 0x8d02f8b72721143086d0ca0bc9b0fa1bc288205630be2dc3e86e132204cd10d1fc4c46320c20d3712526ec1841a9a1ec558839720833345c8ee1aa0b85c88e1728b818c54ac63348716311720c4c92325c534608ab30645cb99252224dc3d8b710725c58caaa8620c2e4cd05f06e5193e13726c4b8ab2722e44f1230a696e524a30d528e5a84702327c3b85ca2e4dc2e4dd14d1392e50d04f13e3d84d90e272112b095620e4088690a19a4b92509b44451cb314726e45c4b90716137441982172334b89730ee194929372aa5dc888830812ac898853442ac9509f16e3445592112e1ec9b88716620c8691324a28a88885136548b194726e44c918cd1822ac889323a8e1)
(br 144
(k 7 26 0x28e928b321a48c1f2824c4b78fa1b44955f1174ecb092f22253404744c7d15443939173149324c388d0c659c3a9632e21632dc379062de8991108351c51d5f1464d89c9322c64f80ca5189712a0e4a6a624645489d0821b44c8328f62041b4a111927c5b4d12826683290d38421cab)
(k 8 25 0x1064d92e3444e8a31421bc3549908d2a42f8a39720ac0e42aa839613124bc208ca28468937232564928993343548c8b9204194a192321c24ab1a8212a28c548971ec1525c8a32224941585f2ac464b1860a460dcb79431314942e55909b4449f09f132684e103ea262e42f9371321464d961083464609251553548b8e113c2a42dcb310650c4f92322e2acc91071725bc968651414945593714625a222b6a622624943299a2daa18598f60caae226d31282918668a1a62a282dd6f28a4ec9b9735ec26c929195242e432a2e0ca4c4aa96b3b661c4f898b2e6bc2dd191721ec5593708c936978470ee21ca186aa2e868649432461365c53122e2323a89e182444444b938539)))))
(br 81
(br 86
(k 5 21 0x454b394d2861a425d111065444e89787d42427d2107d234514b3142212a390d13544c544d513941c928e1)
(br 85
(k 4 11 0xa389f0a122a8b8b72e44c9091061fc92921)
(br 58
(k 8 27 0x226554a89610f21dc5a8a112a2a49c8cd4b48c85b9392e4232aa93a12e232668b92266a857c9b1063044e84da26888a79630b91525ea1a1724e48109b22628a6691a2261425ca2e15937413a3ea6251c8894f22e1a4668a11aa434990cd26212d07ca98632aa6dc91a0e25c8691124a4f845d470de18ca488113e1dc4c93909f1022326a99a1e418c40936908a284d8f22f4248772ea354354cd16d20425c27cdd30427c1b94721a3548984f222284af86317a13e4a9550a11dc354810fe5c8cb8a145d1501f12e434e1)
(k 8 22 0x41c608265394c4544cd0691023444c8492b21bca6a5a2aa58c8687e0814e49a92d2342649d1aa17217a8388528a4bc1824488d10a1f46313222a4088ca6a49424a8393a24a2754f05f25e41c1f89d48c25d1105ca2a8693e0b72beb186693e9084189892e57c9797f00f93e44cafb0e12ebba12106262434b72262046a8b921213c0b8270c611d4709909f2265144099a29e5c94d0c63b8968b938413e9c825cb92421bc205090b90dc4e4e113a1fd6304e93e2f9770ca0fa89889a8e35517))))
(k 8 21 0x1922724448c8aaa262728a8649aa8388891520e3d84e50722244c8505a88941c428c960c16a2994d22a06c3a82c9061534b4b0885192274a08b92f424aa28d5172b196e0b758c5c91132657c60ad60c944c44cb732657cb3a4224a05ea4a5b90624a8986311364c4851113926eb59155cc2ce3d99320e9189d9211234e52f0c92aa8493615125a5b89c83e9926a83a90a1aa8682590e25a888464515114e4335551022c83892d20c4c51513222a8989c98225a44c4e88113220c66a42161325090ad8ea7096629a4dc708c92e64949c8830b7334838b92a658c9f1372824d49292f1aa2e4a99632aa4e48a87924641cad))))
(br 177
(br 81
(br 138
(k 8 25 0x28a204584578cd14351451c98a1a3388693623a514970975dc19ca092d262514928813421bc48c991a220caa91d44c2040b50d2c2124848b0a2627cb783e92ecb84b95f0d665cbb83723a2bc2886f0fe1d4b91c228e44ca683f15e0dcaf8b90de23ab39432ee6a844d2f29e4980ea9a97226ca38a12424c4a99131311a2214bd0ce20c329252e21726a91d161264b714f16f564af8652622344c88309744c8484723a19c585451aa48c70a5613e2b46a9252560dc708830ea5585c94923a272a79213321026a95b2ce2beba85792d494429351422be978cba8a11d0dd432c215e8685ca12385170c1a5a5c41d54917a1729589b2da1414bd4529a33450496a722bc5146892b47444d191612644e55312d45c8684347525616e2baaf8ca60c8b8992aa98812cbd28e59cac86f1424c4498ad21a3044c8b749507)
(br 132
(k 6 13 0x959211314bc2b57711960c4c84babe55426a8c9432aaa689892d35a25ca295559c5148c97d12b57ca1a2e1725591d)
(br 144
(k 6 21 0x2bc6a84084e4970de50cd512d45cd78ca1068c8b39260be4f826d5f4ac1947d1490ad57c8e91715e50cb38a913ea28335191a22a4b7097a324ac8e94312e2056d098a8e48c9794d232868e107523a4ac9195624aa08dd)
(br 149
(k 8 27 0x52413e4ba828395526a12ea685495550c5653924a9685b92522658483aa60b941d1d0b927418c8e9aa2262392f29e17234eb097724a664a99230671061d44696b2464b88396e16e6a896a6a2b6a092f29e6684d4970b94b44e4d508e205190b92ac41c3553128611c60941156db82585085ca6244d2d15a2ac4191d20e584cc94345c4645b90a08399a3552d10725e53c9189726ca08ab22eae8838cd0635bcba86aaaa50c5492510747441c9897a5342de4b91d29a5ad77098aee91896956374a792f5144c4e1)
(k 8 25 0x8314d04b20c40892a924d4a0a4656c4d52f07d0464f8419822ba578e11552e4558a688335412e8988361c494a08ab2a623827d2f46409f55450a5e5b8c3857aa68b85342f525334ae8e12b25d4a0892a5e09a548d551c106898a89ba27cb3a8607a354a08b71ba0ca4b8ab22e54d1d08ea6262c5695d0bbb22a48952fe5049a898ac20fabc8b292d2c2504a297526a304b48c8a2ea194f08e88528aaf97129a584a493529e56d6d1251325345596d17253d551474644649886515a514aaa5e0c1136328b929a5849a89725e4650d083829aaa53ccd16e4d44b945034a8a2744182d132215311312ac5150d13150cbd0ab38539)))))
(k 8 23 0x24d4302652d584334d52822e5070a09725689daa623a8694f06aa72584a990d226a38608ad5ac20e4a83913a57ca994928e3049c8a921a41886860a4aa284e49315c2f44184b5230c251c509410ca44d0719c48c6089c9874948685729e5dc8992e15321a5353915a3044b856a0e664c1a2e0d52aa345392d6574a888396b644a09232268c86a86a90e2b453c971365040fc4d98213233a420ad23a4943585d1062bea2a860ec305530498ad272a197706e26ca99aa20e354990991aa54c4989b26a4650d0ad1aaa785724624a41c328872fe2b44086b2863383392e2868ba2a16d09c9311d5150c2544a2858ad25844545935e4d4968b49390ba304870653241b54117a2a4aaa8648cab))
(br 138
(br 75
(k 4 8 0x17322cd398f2ee57cdd923)
(br 167
(k 5 11 0x598d53b65fc4689b03a8f605a1362683b9562424c49907b0ce5ea8e5189308361ccb937)
(br 163
(k 7 26 0x286899452625181d535474bb90916206a9460628995508d5146700e2c4918d10c6204b99362be5342b06720e2c84a83a8d541c2c9161365e832899119354ad06a8ce4943a9732a62a44585916226c8302c4631aa2397200e9b89a84c8088329323d83b22c448631dc0ea2b48b2463448893931616c22cb68c3a2648c9c8d150c448830ce438508951522a64d8ae06344448cd51062625183688e4dc1ec3f07b21c11cc11434e4ab)
(k 8 29 0x4dcb32b25344d8ab0ee56c11d15a598934dd9311669c898a305698122c07e318569068e88e9a20ab4dd5503f2624346087d1062a4448a10fe2d8839661c241ca304b4929312725188326abb8ad16618c3c8f61565549cb4e2eecf9210bb8ee1ec5983f0ba9168392161c644cf92626289855831a3a1385943ba3a554470688c605918d8715f44caa84ca464941e844c8b1d4345771061132b4930630d51ecbb83764c354ab0ad3048713720e3385589315a2ccdb9a724244c5750c049972a1ab66ac3387729220c2b90d32e28d7f18310641cbf87b14644cadae22824c48c8b12be2ac2b93524664d53))))
(br 132
(k 4 7 0x1663249b9192aa2765691d)
(br 144
(k 7 23 0x989ab50c771a215a4186a91915a4949aa2618c1f89b1664ec4995b07b15a0654e4d507b2a4354cd21c27421cd51025056b0599410b64d48894d51c4389b1262b8c38ad0b611cc10e10ad25a504608b32620f225883136a39460dfa4604d3559916232496832b86a387718750c9d9412b65b46713b26257cb988ca9e24c8995b5ec116b592e2ee53d97)
(br 156
(k 8 22 0x4dd6b2cc4957314762c558e125a5245c8184aca6e988b59972626054f1a25544650d11956c26c86a221472cd3b0baa3253c88935292494434c129a56cb98ac966146bd95f1255042cc972aaa98195371074c42789b96668ca08d529e54c5187b24c28cbb96d1a256cbe9732d22cc3d8c92824b49a99f11d1aa4953711d41cb090d1255554314328a56ca69a32ba4b49a86a93726a5151d11d6b4a98c89072c26b449af614512a4944e86329a2f5072d64d4a306a8994dcd795b2a6574a88d125a4649aaaa1076b4c08cd2a6a0815a8e9456454711928635a4d5af2e2334aa95d2c22f496aea38523)
(k 7 24 0x7707541d23125262a39591594dc4c4919323844953b1554641aa83a2626e5149d9531122344e9110c64d44d85b19c50ca3931131564899460a993698859a7668c9a8e1226584cb95b5fc1946a84988b0ae4ec598831561ec28cd52a62863b816a8e2782844f26c1aa5090e20e2866a99a222ba89d9374642aca91434d51d0670b25245642d26a6084954726e1aa8e919276286899921934dc4991310748c97))))))))))
(br 91
(br 81
(br 110
(k 7 24 0x9fa86095ac2a197a26c5091308b13e25a2798247c29660895972584a893313641ca79315342a22e498a9a8c84b92b29259ca193105e2844d8870ee13c199330b64fcbfa5e0752e4c38bd55c4651b11b09915625ca2913266534958ceb52584a897a5242e51f2ba4d5550832325644394d1425445591323e8684554926a4cc4d51b20e0c4868a913e8e81325ea564648691507d1d42d843952286b388b0ee55c4f91d14222467)
(br 140
(br 104
(k 6 20 0x17a2bc0a25e86508d22a4fc3794d15255c489075c48b99a2c4214a11312ac438ab892956898a384297a1948b86f06a3a48f86110e1064c4ab0731ca3e94a09aa7255a3a22a21c489351ca294b9)
(br 116
(k 1 1 0x9b)
(br 92
(k 7 21 0x4f24c7514a2cca589b1160be4f8c19122968b83308e1265e84cd0d19a2964cd4f2c6224870999931741429891725ab79072ea3345491517a444910a11525bc5d45b4742a4e527219a25a5288e9aa5d4b193f0651aa5245497510e0f4b18a5144294bd0b197a8a8888f22562450902b5344cc8a93e25e4e4e525c26a53c509831354c44349311d59c4c4aaa26272888ad97546c7512e394ab)
(k 8 35 0x11b07312e489210662942386f2cc5888d0652d48b83381ccba9510864549786923e214b316a2345289b29646c8709b22cb1858a722269584392116a4bc4692b29e4e4ba8792962944596345c1424db0622e494ab8312364cc1f85f11a26c9c8b514a5789887d53427e8996309b04b93644cb1ae20e5310612bc4685983d1f4888790d222c7511d051284a90598fa1dc2692b26a234194a516a669aa0e6554ab91316658cba93f2564bca388524a4d4ae91d12e534249171622a4710a7839a9624c4296311a474888a52722c45a9aa224458790ca3944887113e4e81f41cc598ca4184912609a394971521e44e97a034a722f4248710f29888b13a2a4448b32ae4fc26299a3a5547289f09d2450d08b11d2cc50a120ee474a68412364acab))))
(br 134
(k 6 22 0xbd0a6898a724d9550750a11521748f91b11607e449852e49095629e2d4bd20e14260a9625c338e523a1f44f8b3)
(br 150
(br 90
(k 4 9 0x4e85547728452826c8309b25c8917a3944f8ab)
(br 94
(k 6 23 0x1952520c9c8b31ca27c498490f20fa0968894725e50c9c9330ca2bc8394b10e5c8418398fa2ccbc939182166a48490a641c750755842e4910ee09120c359a212e244a908ba625d51b0911c44c89d)
(br 80
(k 8 30 0x5641072861344f2445780bc574b3244bc98b0672bc4d8b0aaa3a848a6a20e62cb293515626c44caf50419c772a2b884db0a264928a3a921364182793f4ac26c95a3a1072448d92b15e3e82cc7516f1dc128d52962441d53507d0ee2cc1bc75236136b78aba2e1662683ab0a1172454b194b9089a5651d211451aa24c1999f30a5941a8891511aa594908894743388e9062262292511a5481783aa0e29644ac620e4547908e9560e6a9848a2a6883052b29620cb191d2aa26d090a9149474e5)
(br 78
(k 2 2 0x1c48d)
(br 106
(k 5 18 0x1661612a4a8847cab25655499931244258b31ca5c8a515e166418690f21369288d)
(br 36
(k 5 17 0x13120cab0419520424744f116448549350ba21c4b0ce14a4f8548ee1a41f4710a51e44c8b31313347288d)
(k 8 36 0x1132ac348cd2c252c2894d0562bc9988f857a863944f87d2e42a48302265591b0c24689f0d2534d111125c3a89119a5282a4b941c334990529723b82643451d122514ab12e11a3e91b22428a5c8558b9294c10e522659820cab28a1d49c8e549425c2e44c91b3349b2121122222446085bc8b8610a25549994a5c49c855aca1bc20c8720e2363e91a1121584493226c12c4f22a6887128a132106234578871363343e9a245c8b29a4943b88d8ea27c5981828391124256ca6ae24749c92b11a58c9f8a515627c9708991f25caa939256474b193f2363442d0972e5310609434ac5485ca8e424ae94b2aa4e44e51d1321f4161226559066884b0ce27c144388c125e21c2e9390ca1144c86726a1d44192e13e4749a84f9824bc41a8a17259854a4a3954903949f0ba4d4444752e44891b13220c3b92511d34479)))))))
(br 94
(k 6 21 0x122688cd2123a48393325e4ac4549b24a25c1092442892b1262d4ab1060d420d250922a4328971d21a44289b5043e8b3)
(br 136
(k 6 27 0x8a8b952c4692104752124a4c43b8b52265594d0ce27c95a824e4848e528a25c3a8a59d22144e8d525e1f45989b)
(br 160
(k 8 35 0xab1610b08a59612b253d472844d9828a9631622a45552f29a1429591f14a19c4f82ea3a0ca3c93911d3a47288500e62ad310de564849425fd152c64ac9791f2664e47289f234418458e92d429a8a9391726882ace91353445987d48414a244988a128a5592b0ba26c3e9351622a49c91d1ca2152508496f2e4a58d111d0ce4e4a692f13e8a8830d148413c8d07d3a4428b516624841909092474ba83a8ba3044d93913e0752848e955162344baae22147286888b1ca27c5492f23e5549c91a1a2908b30e513120d4d16a8d8a28b91ca474748a51562a44f92e0893a4cd)
(k 7 34 0x212121344ac95d292554a694322e4d49c91f24a41c428750419563b89d06889894a4945a9561d48f89d0752e48900e63a86b2865251524a2644f23e41c418d128428422a55a6241c9c91f24aa292f2661172241d4a19851121acb92664bd090b925c3e868952334098a8e13ca1115244ab25e4ccaa9390fa6a84187126d4b09b4744f8b3))))))))
(br 69
(br 104
(br 110
(k 6 31 0xab1326a4c08691263044d91d30e4dcb89194d4b590709b4ccb496111e4c452951236296aa82e299a924c4a88a52825895927647c9594d)
(br 137
(k 6 18 0xf210614abe91d2562441a896ad22c24688712d1c428eb08ee2824b4b90e922a568a5a32558b9a661569a885)
(br 135
(k 7 25 0xb924208890e23a124a59562c54313b3a49594a31e2d8ac8f20f61d252a7e4d423a558b926a44874a322c6378a582c53b132584ad85310e2e49596311e52935112b983a4a526c46d330730f22a4af06b143236224bb9192564dc9a91d2721853b1212ac474911364188c85953b292504a525ab48ac88315e4ccc124a17d50d15)
(k 8 22 0x4745284842944894b224aa88d14b1dd4313f1c49588d93f2b42445792615a294831d255885052a763e85293613e10a4183a4ab0ab46c9b93f2941ac748870e22b4a91311e4498558e9475190454958ad10e9095626d610a6a364b45b5390a5286475950aa5941d474899272aa83da6a232908b3a4a2364c4b1a2a0aab082d0791944499a11f464998335354b4988a1a2208d4b4550650aab28568ab2944646f1ca1568a8b2896a6a2941e488a2a2b259d5525612d21d1d0791bc0e610e9894d52cb386f25655c8e93f5042ac4108d13e6692f162b182c846a5647472866065234334751672ac7288924cb9))))
(br 106
(br 92
(k 8 22 0x23c4cc3e9150e2514464ad0d6474971192c45989c8b323a879432261192b48d10f3045e49108709ba1e96887a3a22aa58879ca1523a951162ac8b891528a0ea44d2d23624410e4ec9c96d564ba8b108d4650f11314a5146086d056474598732da2ca2217144c9585792e1d53103d939306224368c126252d3b1511d48a8590de2cca1891139474ac9132d2868488591121e46a489888ae646c3b89705e96919256232568cda6e12e498e5046d435650f0872cc1228a8a51121644790d0752a49c8612622cc8c91347444c4554b2ce0f29b90d1315544ad570910bc44d191262944b817a3610e44c398af12e8e8449662b2878e513cab)
(br 86
(k 7 20 0x26e0ba4851911a224184710c95842a84649721c88821d131121c4ab16a0a5544a692124a8781f4b14e45485a9210fa4dc4b911137514a693921e8a8484a52265245a83e8e226e4d8a91623255911921e23c979150ab44c5990712e5c44ed510ba1c41e49b0b332444cb50aaab28e8e623243ca594526e4cc419171455348988c94545445507099a761dca291311e20ca52bc26e5590724a43491)
(br 135
(k 4 9 0x2aa8e82791d1625987728624444959)
(br 85
(k 5 15 0x47464a3258c9c92b0ee0e64490d0a52bc728930f224a488898af11a2148d8771121cc83)
(br 70
(k 6 21 0x8a88c8398ea19c3486b09e4ac5553909c99a57a621e4164a51223041c49705aa322684b9922624847d13909a41c4c4b51ca438989552ae3949c8af19220c2a8a50f21f5490c9226394305731062450d)
(br 89
(k 6 17 0x3a83993b12e26c2247d0cd214c903892e1f51d05512e4183890e27e224a50a913423c6085d2265443093f22a4848895525a4744eca512621c65)
(br 73
(k 1 0 0x0)
(br 71
(k 7 18 0x13f08a92146420c652bcab877112232232528791211825a8579920fa958711129985285296a968389132443249288914aa18484c916a4345307129a2249c89123a44c3c8648d216a579150de0fc3a95714d4dc9b11315e2d49d84f11266c358578f225c14a5785d0e24343a87913a2d4a291d4840f24b891262978529131bc73)
(k 8 20 0x7d03899a4844ed131624945789d8fa1063247514b4bc5fd4d4c43245a86d20e44d5512109d1926686902c96a4848a8ea14a1b42d4755e40e64e8a52261dc7d22213a1988e8f20b51d4648d62c64c54d08327644c4b9628c8898a5a66089226a596523a8c95714b0b120c4895722a9294d11b22a0c49795712e4844b48db2a0ea99ac6226888e559c4649c9592aa4749293b29a0ead591125e9b855438911162275192ce44c555710ea224488c90c9305730578a24842aa8ca7647452858a4a1151ac3b8eaa48aa90713b3049a8379622443b899a362669c889ad20dec19371134544848986b12e474aa8e50ee2447329a8681d5331374743b8e50fa16487)))))))))
(br 100
(br 85
(k 5 14 0x7b4847287715252c1649c90f2362a4388e61544e8852120b32fe9095a11e3c8dd)
(br 110
(k 4 9 0x1ac1ad43266a58a583310a4744b919106898b1)
(br 86
(k 7 19 0x16625c5153344c8d889a122269f8332a22424948c8a20e63883ea5e0898ea654a88712324948e89710a43c8d9664d82263ea762344b9172c421e4b9332364fc3e8f228221a52d132241841eca289da1a45c32a424dc4851b2a2232289252bc292435210a222449484a264fc99)
(br 89
(k 7 20 0x43449410a4d91e5553b06f5149f88992224c1988693f11e24c8d9372321ad3104da8a2149707d1741f489a3a2a41369d9350821542e89122e5842496212e21a898da2365549887312e5acc183722645ca284853b494cd048936848e5)
(br 73
(k 1 0 0x0)
(k 8 25 0x13a44cb188d25e5049b91b4c4878b8a3224aaa896ad23042248c841a6655c07d250f25540de4192d5dc8781053116924a55d1b0e25545fc7d21e3983ca6e1841c48d11356d3b0398615148e90925e4e4a090f2aa0794ed690964dc469190e24b8988988cd89dae260a425649a9392b60dec192f23e46c9b91d133464aa85a8912722c4831135a43ba1a242266899631062628d96119a2148e90911b4b487898865494aa9320ea12e2249d07d2145a88988250c8d93721e13a4c51d10613a588a913e2764cc4ecc112f4c41a41847549487890a3a2c49b03043590f1d4a19121f45cd0d0b64dc10c9107520c548b12bc15e9089b0f2394b886521a1125a9511334c42755d27e1ec07525d1309e5744e89f09d26c25d6f304308a910f2142d4b108b86614c9b90f13e20c5491d1623947d1642445884d96a2a44f832a3a1d47112f1314642d53f424474a48b4a1a26625ca1a6211287897a6e226419092648f))))))
(br 110
(k 5 18 0x25a18327d1515a5c8b120e164a68aaa561728491f04715a8d84fa3219c44c5bcab26e25c99a3a11e39883)
(br 102
(k 8 28 0xe615cde97f2c2469394b49794d10a1345293509ca622aa4b937122454a684d1152c43c88d94a8c820c8d69c465130790fa2c44889927c25c898af5942154116151423a9b82c9394d41849f115244a18288136ba89d0d49c87d15227c89a32584388ea26a2a9722322c45a49d4945a4164b908246c8a8610da484a08910b08b90a24e43493f0b29689c8b94648b8610fa5042e8852424687928624c4eca509c97250c2e9252bc6505907512e1f425d312e4908a91220b25283aa2e264a19120e20e6468b1242144b694113111b60c589410ae9b89891211aa29572265a8484ca96a07c529512625fc4c8611221dc3e88d2c2274aa8b93a41621625c82c8988a2b488325c3a8a50a551c48848a363a4b3)
(br 92
(br 135
(k 7 21 0x14a0a95647126a54460d411575b4c093b2c6292588b0a7252c55d2b00f239ae6a58439392ccab92d23a24cb1a323042d2274730b62345888ca6625c8e8aa94a4ac2349325a395090439712cc8e82c8f224cb192b13761458a22133524a5899a564e4b093745422e47c9b91142458857ab24545648aa3a1412924249c91ab088aa561392364dc9d971256445591ca3292d50c2928f93b2662a4a593922e454e9)
(br 140
(k 7 27 0xad9072624fc5789aa264e42787d0ad2441d45b1260ea44c9d0915942b45249d20e2243789893647c651520da5289fa560f28e8aa89995a4741947114b47c8693125c52c9f0288791d4498d613e4349c96213760c988a921a4e45851314d2b515056aaa4448e889a7e46c8f90d1554e4959562667285553b26224c2b91d08759c379570a544c478690752249989b13a1f43592f16212cb3)
(br 141
(k 6 22 0x5285490e0568592624342452d11c61456a3a3948711e2bc3c8771120bcab1361ac1661dc449564c43d9070d6498aa9434cc978b1)
(k 8 23 0x11726a4acab92f27e47c9c8651552628a8a29662e2ac93b1710f247c3e86d10e2262264e8ea22e95839a7224c5289f1131074ecc195522221cba94d22a5649c83e91529a21c4aca512c5992e0752261821e44392225c8d066225671550754e4528b321210ea3848a260cc3c94d13e97829227d612344d92b0ab92e4543b84725e50c88a262246b1390911363a82309724ca389f1120cc3595e29272a5a1d24fc25cc38e50471d4394b3135544a08910b612e9b84bae64cc5cd430c22b29ca5a8e89aa1a10e4e48994321226a2aa474989390da51d2d2568a89cad21045690d11f4dc2c2a48330572b4368b18822de1e432a3e13745c4c51f1664fc328b228e2944e53113c1e4b991509e2a51106d15513544cbd8651d49c9494b54b0aba564e44dc8495a5645992e12d1228985b0c21e48688f0ee1b42445908212247509272578959111315048e91f0a5454e90b3394ab))))
(k 7 21 0x2924e44e49b89f26c11315e47a5a5053327e0e6a584dcb520c4e457a3621c4b4a512209e2942095609e1e435867296174438751f41063891a1372664bc4e9362ac46898ad21448b87d10e19c4897f22650d0d08489b22a1b43503e2822586116221c488a511a1f4e9090a8e4349b8672663a4b304da924dc4e92d2364444891514a4950f)))))))
(br 89
(br 75
(br 135
(k 7 22 0x4e447d492660589aa284479722ac3a8992928e83944394d1264548e9720ca588998671621122189f9221531c49d3026684ed1d324334aa9361562ae5ca121aa478488872f519109292474ba8c113a8b855ca69595c4998ac9aa6445651f21254460941137284a488f4b42242ad954841552e51d2960312e44792d2b23688313248484a2216217a8495a222464e912d0cd25aaa88f18252d25)
(br 165
(k 8 24 0x4956d334a08612229c866a764541714c4cd09ca3241c9b9252e29d9214b44dd4f13725a2848715622a0988e696aa6898615715145450d06b25a44c44c4c8754cc90899ad62c23545d16225a4385ad31454325811154fc749821314b4a2871142224b58c110a4f84549a90d09a9c9491624cc5087d2260cab89451713044b4590c127c1a8d52e444cad04da4a21c88975156354358489392e44454f26a1363353315a15a1f41f4b92a68c89b96229e4653f1d217286841d2d1562c2ab9352ee4fc5694f21a8985345ea5a264508e91624bc5695d21a44cab96d28a53d1555411251496a724445595509b1d44649f22654c5693a1195544d8831322f44644bc73324324ab1d20711144f91226e5683e93a15a42a1213f464e5)
(br 77
(k 8 27 0x8925e4843687113a242325392622e450890a3a2b424a1948e909086ab922214039a5a6488522a232488ad55c989370b43265543084b2ce54cc183355d6f0bd61c242335392de4c450a9a01a8d6ab8aba2223c989530c205c750ab8d524a1f442965334334750c210a5e941142304338b495328a648b488517224466a5e17a1d53712f23c2769886122a3053904eb2a908aaa9a2b5331d2096588195371332e4869112420dc9895b25e0b946460a762669691307647c87096aae484ab)
(br 153
(k 7 32 0x488584cd1aa1bd19346214589350cd4243347d28a1aa8a8b6ab22329789f92d0eaa086710625e4f8990872aa5e92109f1713346a9214c427d4d12d2322aa489350ce27c90a4a52415326266a32534b49410c24545ad2f0b119c90a720b147490a1a087474a11131721aca79492425a49c92521a608ad1611134344348c9672de5cd3b09123a988cd2a642415d3702589e4284796224a1f46092f354c9)
(k 8 24 0x732765645594125a5c858a1212d464a797107d0ea64c4653710a53c910e225aca88a8930fa5d4a086d2e465464a122c4cd12f2a22a245414426a5a2745899a304568ba1222188e9d20a4a8a274b28b4a4a5548e8aa9729690d22a53c3252f1092b51312d23a50466a42ab89690e4c44bc1d4438e932a484cd28a42456913306212ab8328892e48380b4ca93517a4b5192b25244c8ab0512c4454871594342c50908744423a5c4a9a5a5b4a499b2aa69ca790d15a898899612d6444848d547c474e96ac4b45590920e434aba7611265c2e5850be30a438ab35e172a48e921a2721225c8c92a6424908e54642b6cf913276cd88495a262465870130339aa438431d254d3713b2263950764c1152e52d14247c8e8e921a484474d511d0e94c4a092f2426685c8d52ac2429899222245497931242898ad5ec11f4c4912221f4979212922e4868839921229c8e53053f)))))
(br 135
(br 39
(k 8 29 0x13752c3349d9392a20ca588d529a2e44384393f2c251c9b9332ae354cb86529a1ad4b13a1724d48e942162478488a12951914b5242ad430872762ac9cab2149142438c12721ac8494319a46464a5a04890e5ca222963044792d3662149b85d19a2c515088a362b296826c52a964245e92d0ce24c47a325248e899162335550a501e919296449521ac4e87d2a21728884d8b92c4428a119210a27549132236608de0da2765290913226c8e943182212a4a42172748294cd1365d4608bd13252525)
(k 8 40 0x504a6a32244b49570d68d89922e1528f9472b614a9693926e2742688f2aa21ca18d51565444d4b88b6a8255c2946b22e5442695b29e4dc3355526650c184d50cd4e54b0cd11212c30a4214a889150ba26e3551d1191aa50854ab2398438d517a19a378c91362b44989d11e264508b11569288e8528b69aa124c284d28214ccd08d9210ea398d5222448489251944f84294226c4c86689b24227c354b114250cac93709a23684899324604328668549210da448c90c91941949113e8c8a9936316ac8990d528561066a3a4e89d95a19226ca891127e1244c8ad2aa274438a52f4670bd23a4954909d3a408e88e8ea0e4849110ba354ab17a3991527e438a50fa1bc6689f1d22c41cc9b11e24c2849d2e4424c1))
(br 78
(k 6 16 0x1741ac8e9563987d0968ab1cc5e83e2962193f13e24c4784644f156378330c395315a1049d85f27e6a8ce0e69b8cd)
(br 159
(k 6 18 0x669524190d19c126668ad3542846f06e2641068d94a23c5591325a2e4194669af0ea13cc389925e3a48988711e2e4968ab2446094b)
(br 165
(k 7 30 0x5c81429d93126c5889915a21c41815a64b028484faaa2e45485094a1920ba428e5242554ab0b92762a666866906424464a519b066c1c9611cc2e9112e2438210ea1ecb921220c5689b14a304178990ae17c649562c4912d68d9130548928d519a45cc09090a14842848313e64889a320de1f4609721832e25094d192a084895a264182898e509a2a4438b943432466a6e142394a51cd33)
(k 8 34 0x1228c93b2225a49b8752b24847291d13e2645692f2b64b4d994346c5e97b3264cc4d95719c1624ec848892421064c4cd09b64c2a46f0921526a866aae1069990d19c479922ac89851c9c9565c83348304184d2861bca291d46ca096921214146cb49373664ec4989b09e1d83790955c1228d86f2123349ba666486a94a1aa86887226124b988f156428c10098a3289959276554a111e11e968de5d42a8e52a69984b4a10fa15a4381ca764c4b786520c4749f0cd5cc215090549aa5289b1320c920c72865244d7864a6e0c94cc9089f14a144a688711ea089988c9065e8999722122449089925a4ec4388f35e5cc5c89b26e6082e8cb8911314dc5a5093241126690613755487141484232494c92aa2e44389108e2b44c86e0834848f0a12951b0489721728e97532e39484919136264648bd15a0848995710a242394a52ac73))))))
(br 77
(br 135
(br 116
(k 5 19 0x9735e1dca39512925348c84797a4447313a14a5c888ac22328485ca2a17260892a4213953cab)
(br 153
(k 6 17 0x454a691b11b4b46687d15a34415e8a8b146429e5e8871329283a85251517a4e4a096d24a53d4d14d614688a4ae226446d3b0b9425550b490e4551d)
(br 96
(k 5 15 0x9d95315e4543389726e2744783309e1a23583c97212e438b1)
(k 8 27 0x8894d24a2b43e89913a23c3d8d11151495644f0345591e410a10a8c9125541123aa2a2ae3456316a668689562b62b69ca964941123c8ada968882b66899a4c819a1acb1aea2241d58522a394b92922843e925132a68e611a2741ecb91560cd1a28a86d1565788516a0f20de234cd13a2145a9121635651d0cc22a68a422c443844846888a2a5c88710a2444e8468da2825a87d24a4842c8ad1322ac5092609da963585909d0591cccd14b23247421956284568b510a3941e44f0ea4945892110e4b84e53b24a52c5788c99a27c58877324272534928a206c3a89907d344ac92110e4741b4449210f63444cae624c558a120c0e62145549d16a26a44a9a23c3e8a115a4ac64a1203a99a3994915a0a58e6564792e44185693249452c66a9a21c588668834842e4a107323c1cc7d29409124a29e665410712d5531635cc504650c2274cd11f2e4568d1292544888669262d28484990e23cbd))))
(br 141
(br 110
(k 3 4 0x20c5b23a25e2b473)
(br 57
(br 51
(k 6 16 0xb88d54cc53d530f656c9783355307e378378ea24c4cca687b14a60c909452a6c989797a4ecab8464b492d67cb786b25eb191f)
(br 177
(k 7 16 0x282394505210b527c5691902c89152c7297226446453d411222e48a8990794b4ab91d3441649099222a4c46a8b51823252f0968d606e9797a1062949795713a1ac8f88c8f22644484996a00f8b215c4f8c906f53d534c45c84491a14a0ea46973344cd)
(br 85
(k 6 16 0x5cca68ad1721ec9a92d2321255648c864a622aaa791d173394790d62e6498b9ab61ca4e4688c90d64c5210774dc36e3788347c6dd93)
(k 8 35 0x106141394a10ee4b4278932aa54c2e220c1f4c099224c9991f2b2e98e523a29620c8e9211ca1dca11e41224197329a0b2528d11726682aa988350fa1a2b890624cb991d0f22b4728c923461c0c22c906564568568ee55cb505cc8d20c56899866ae63945a8ea1ca1e44194213c49813d332e66489983b8e5222b985a14d4cc3f6dc23a4cc8389e2143291514a1d4568e51063043688f9a22d4990591325cca68c114a11a68a6e14d22a09cc1899172668b506bcc935a604c381f1a21b4218a520c8c9b33a647cad8274c4498af047c8354c3f0831dc325331334dcba8418c91042790d11e2b4bd0464649332b6dbae6c98db95b29635855d731b721ac38a115b324989374bc0f223c2086b25e494909390e21b43e8851ca222468912128c8ad01352e4751e490a9a2b4528851225084c4a12646089096a0fa5e85e85f3249f))))
(br 39
(k 6 21 0x13309b89924cc90b12849784c5372f49085e8a15042bc4dcbd1424bc9087946447487083b0ed786688710ca693b30609317a648132d22149d92f10e08c528430f253573091242534ab0c91bc7294b)
(br 73
(k 7 22 0xcc368590d619a5a95925a19a908d12bc428a130e11a17a2c44c8791aa9882c9722749290d11e11a4ed370d52d42d54d0d128417cc90b910e8384653711e4848395e5cc5b02d69b883084438610512d5311311e43250d29a1ec434aaa2a2b4508d119c2bc4853126e45423c872a61dcab)
(br 66
(k 6 26 0x10416f1929885f1aa5cc1652520c20d4123e6689894256c6088c8831e40946b22a21c978668664744bd690b3a669b8b624213130e8c96721a4cc9b8a1119484648990f24199310e56c8a96925e338ab)
(br 45
(k 8 25 0x2622f43696a21cb496d2c25049287d1a22621315549dac66ac688c3ad626a848af16370cc5a32162868608d10f250860ae61975ac335531aa8f85a8296b196f335192765cc2d4c10b54354f02c9aa2f4368d10b5304305730bd23a86b4608c96a5e9924dc17154c19ab392f13a5bc4f8834b5873ae2b25ad370cd5042326696d2aa5a48694111e1b4b51a20752d4bd08d26462d3b0ad53422a5c9421072f4c913912f5049088aa5a608a68de1824e464ae6998ab)
(k 8 26 0xd503e99a29a244b116a0a21d4648d113e1847902f2f44c85710e0fa2444c92526e2b48685a90e19a8f89bab2112688a10b5324224af0cd0da2446496248438666a761594553311f0b24c4568a11a2434790bd076308ce41820c468570d6154c18a209d2bca123a2646486497a15e5a8870cc1b48a8d11bc0c2454790ae1bca988714a558324484af0cfa322f447c6706559c132c3a9e27c9999a17a5684386d454464d10af43419c5706722a10eb397720e6bca5886419930890c93045a8a52b6b983c83d2ac37)))))))
(br 87
(br 153
(k 8 30 0x24441a5a1423046a88f45435447a4225a3e8ad1a22aa8e844a9e12e53427ca11822b468850932296969594dc18316250a6e2966a8e519a4749ca4a096a4a25c5c9352725c559282172588cd2764245ab1606b1d45a8911723444c8ad2f4504e914b17a5ccb2961276544928e52424744554d2aa2e50d04c50d44c6685e889272354b99372ea6643c87529205728a4b5311851d43c8d552c479591315841e4c1083a965089126a2644e50d16292860a120a392d4c43052552cb989911e27cab9414844c51d1252b4c914b0838a4a766a8b21e435497122224354b50d55d4355371753324e47505a8eaae84c4d543451cb2a420665693509d8b292883b0a2e2334771ca13b3548696b11e4943e8a11124dc9c9db28236866a2a276354279391ca5c89f1a219a324b99512d23445c898a9626e4190d16a5e89286a8cd13e8a98b23a3169d85e8ea4355709d3a519)
(br 165
(k 8 24 0x1821aa4192108c9122e48a84524a1f44e99a1063b85696306920c16317c59172114a98d502e0bc7506e3c82b4970ee3940b9150da16841cd50fc1b4990268e6464234b91924849f092a6e51460844a2a10c8f899292274488ad1720dc8896b156434bd08d0fa53450962083454ab9532c247c9c84316233420d213444948891514264c6899b1ca278688791633244f8991ca1dc278d628e2c29884487341c51d6516a33a6481ba3e44444496a120e64c841d2d4ec5690d26a22aa784ec2c525125455471a225c3254f0cd47c5855b15a26456d1148513)
(k 8 23 0x12d08ca8e4949691511954ced94906e5acc191f0749492aa584a9a825a4485191554941cd2d2d625ac9a26ab822a4b51355c9307316c8393112d20c51c4b90d2b64b49894f08c931334df95b21a09aa088f12d564908c091d3a47308ca764b4ad95747c13da30832c41e48f8e964c454669a302e13c8389727262cb59572b62c474aaa1714c4b48c111e25a3c96b2b6424839a31626484c47324c1cc64b06b785252d0ab25aa390729e2a6a08bd05592d132898971312f454c6b4544f8909411064b45b096a8e08947d135147282e46a87d19a4b44f8bd0ea26433a8e9c84b51311f54c9c9921062c4a09511ca53c8aaaa0ab20c6a8e50ae2748c88f1722f4688cd0d61cd3b0aa87d4549d94d25a49ac62a62aa54c55c4b8f2272988a1222304688e623c4556b16211964c5a90d24a4e4d59db29e41c608971731cc9d8b610d37)))
(br 104
(k 5 13 0x96898a32474454cd2c24847313719d330de44c6e8ab)
(br 73
(k 6 22 0x13b08c88ca624dc16ca10793245a89913926e3a49093b2fe4bd932e62240cc8a91e16a17a2d8b95347317323a0fc3a85b10e4ecb393110c3d88313127621c419671d22c4978bd41d33226374338ab)
(br 171
(br 85
(k 7 23 0x10a2f4888c11722448683b15a0e69c92e12e25a648434c92f4325590821923cb0a08c0f2a98861829099b0bd3a403ca265245c91d113504278434b4a794d3364d49710a4e49b84245693928a2e48692e2269084129ea58e91641cc1cc8e98b2b259d7328e4dc1cd1f04628447ade12e6a877)
(br 80
(k 6 19 0x424512420869d81b23a35430443424ab49929d86d2e6256a685352b1225c8648d51144253711d375330b88a28a8c987e1d225c7513b3945349f02f8e64c877)
(br 153
(k 8 24 0x4346e8a5aaa10d52c9d98711e544a092b25a6491d1094dcac98b1723347303a91511258d832e20a2b48bd1928c85552d24a10ca594116a44c9d89da3243445466a7206c524434c13244851d15a1223a8334912122d26492b1395345287515a5e85e9ba4b8464b90b93346486498211ea686489c94d0d63245105313cc29150514ac8e8ad0731d41d41b25c3049914d0cc6f1550d54ec8499d10d2f42f4dd06f192118ce05c8a2276868d523a2b4970bd21a9b8e3a2a23a5283f0c91d41189959c2d4e9)
(k 8 32 0x17223209a972398c116a4dc3e8d50734945c54b2a659d2d03610d3b1923744b54922a43424a2b86d14a1ec5c9190c145425a89a222142824652526e2149106910c11e898cd0ce2790d2f44ace90c9276908958a9a5a4346e94121252c21a9a0e92f49095a2a24448a8691d21c4d588d0c22449087908caa6668d51d44ec2a66dc4699a399592423a421a721d249447c958e9066424a899a434b3839ab22e69b839a920511d2398f22729d83c8862c58b11327247c9b92122a19a3aa3a4b899))))
(br 51
(k 7 21 0x12f13a4848a93923a53c6512b5548c860a6e0608b12322349d1069d8753242ce64d3b3544c48c87121a29a588a128244c6d25c1b4dd13e1dd3304ecc90d62245294d1643266489e13b2622c84f13244d2d0e55041d89f0ee25e5e86aaa63748f9372b6398cd)
(br 79
(k 6 18 0x119172284388ad21a4949c8dd10a2d4374c90cd15a434478851062d41f8c91ba2d96f4cc2854d05a90d17250533132424648dd3040fa398b91d2374bd)
(br 94
(k 8 27 0x3340f665d3126e64c8492b182604478ad21a262899922725a8a51ba106a68e69988702745130a8c88328a4348988716a584309151820b958d410cd4dc84866ade47c4940f64e94532a434258a23048489296144c4946105147c20d150512b410c911ca22a394b952c4649b88706a2e460866a2a47c4786109e434455132564bc3b1153742a228a89a4a4ac979391132a2584ba97155419a3992226e8c8c11532745c8dd06eaaa464958912a65bc555370ca2565c8874cc4bc8f4b4226968ad29e41c4e519092a8a54c4e51f11eb19750ad4dc9592f4449707b1130da25a3946b139144959372de4b85b08221c41956282304e9)
(br 114
(k 5 12 0x2b24349c9352225043e92125a0734b4b923220e3551d)
(br 106
(k 7 26 0x96801b14cc906d4749c8a10a24843252f15a9d83c9061d446410d324a7a969d92125647444cb889899a1ec3c9751224845c8b21072d46d041a0e4943594b2269688395124297813c8c99a1b4285212e6b786692e398164832940b91449c8b26081993b23a2962d87e9989689689e4382a92d15a08cb488707e4751517310e9b858d4b02d44f4b48c8e62e456a9a09e55877)
(br 177
(k 7 20 0x7306695d2922852d07d304a785ca122c8ad16a324106608c94848a8398c90ea21c5693a1d215346420eaa99205125c89ad215d464a528221ca68b2232c295900e497274b88870ca54cc289929a4552d13123c13a66ae62322f8748cd12d20e464972e45a44948494f25c9c86d22a60a6615a2426495613925c648b511e2ac12e1945917247425c910b612e478ab2724552d30a56443)
(br 153
(k 8 27 0x23c52c2744292123a5c4b0ace5449c94f14a9d8979392d652cb09533262764747496159c324a99612825c49594521a838a516414414ccd5bc232668ae19a1988312d19412b1657124a9b82d4595343249ba120a205a9d8912725049b8a52126084dc388a115a2345921c144a68872762ca44c9794f1648689ca2a0966e8ad2e44341310fa4e883aa6434c911e9d9370929924c88387a3a4464b9137474b982fed88992a651cb79734ecb894202290a5145a90d41c9292f0189924c9731dc2e4a50cd16a52c3a44c8ee574a490d25e504908ad1428a8429ba1d4a68971822762da1252424e90d2a69d897a8a1828492b1075c4c914a4e4a68979215048e8e90b5192484cd10719a25ca792f2e65bc309090ee5a43c883ae229486a3223a24a96a6e12e3a4569392965c8b2398172a3a7641cb59530f2172b398730619a25c7529e5bc418871254dc25a5ca9a1f43a4c113b4341cc608669d25a8aa9323746d)
(k 6 21 0xd61824849893522247d133060cc5c8cd145066a72274494c921aa988997224a908b209144d0903610d3247529a14529aaa9392e241ca98e621c2725c45a8a1164869210753248304f454424ad))))))))))))))
(br 85
(br 87
(br 116
(k 5 15 0x13523e4944953923a454908871422444c83991a1171dc2086128a2a44988f10e47c4891d21e5c89d)
(br 104
(k 8 33 0x4740ea10c1c84509a17ca926e0863995905611e0481f2a64183d0871848d94a10e1d41843a9061cca11632ae5c44841254b0a54b4ac9711ac8f84ed4343c9a88aa8e4dc11120c3a94a1528f8a10650122c8b0931142494611155348712123c890830832844548f09423c28423ca920c3988210e4b4a588a96925a5348c9370460b23b8e61ac8d9712aa23c4f14b11311520c398ea2e84788929e54c8985d1311121b4908590834b421c8f284c10831e42243aa722260d646caa90f11e4197a23e45c8d9192624b4b29352aa1643c82f2e41123983d2641ac4385913223a96836a424644b55524c474134aa93f5048c95723e08c4c9391395648786515910c5284191e46c91)
(k 8 27 0x44c868590610613252105925c8a85295208c44c07952c369061aa3588f10e0d815a42234a99430522641cc650d516f20c398c11131b430446891106448c24542326a952508464833941944481d51326e5bc2d97b2363948f2720f252c399920731d47290e25c242648d6278494c90b5484728448830ba17d190d52a4a688d22a4986487b06d1aa418648863944688a14a13c108890ba134198c92a61e47285e08324a0c21d4c99832a615c3590f14b44c6489d354478992849c8ee11d44c878732720872963a91219423c790278791d42c85f24c1131d4930bc164970898ea10c178d529617c9107315924c8e82f9224e487843234464e52e423c47d572364e425d4b091226324aa90f50c44d25091226868868ca294194830ee274bd)))
(br 65
(k 5 20 0xa59211cca121a154475150f60a51ccad0ad2f43453121217c648988a53047493f1ba44c4648f)
(br 135
(k 8 28 0x50c21c3c845c52d532aa3c8a62a4b91154ac236279422b29684eca194f2724d48b91b222424b924c52d190a5484928097152b891f2e41b941564a89390874946493b15a4848c8552128e84e51d17a74822252a9612d4549a91b2224e48c9090da1ec4b83c95322e4548f95b52cb908d2861ec9d9394745a89d10a22a2764b49c9112c23955913b464d504397260cba8592c64248c89d08c565251320891ac8c92515a4245e82324c2952104b972748c91cc14a4ec9b93f11e13c9c9252a246cba84315a8e88d9721ec6083a49f9152428e89a97210e1794b50c50c748a10b6a98993444241d80304654c959252321bc4b83451d2121a28c92514c164931253a450c749252322b468a2a2324246091524a474688e929491)
(br 80
(k 6 15 0x14a0d63943b835473474368d10731829089946c0423999259c9f824c6ea3a54cb094d212212324db9491aa4949fa960731528e877256534b916c74913)
(br 59
(k 4 12 0x10923a1ac9f93109e4e46e82c97223c17875)
(k 8 34 0x1821d20288390ba5d52d44c6d0988ea5e89d1322a48683a95a122ac84516a21492874a721222b474a2a11925a454c586d2225c91d126438309ba1124ac3c93b2724c44c91f2224349292d0d6374c102289ba2a2224e51d15a5c8931d20861b43987915a328569ba4943a88513a2d4548991c42e4609ca11a908908dd3242447291915a4c4909aa4b842497084888a3a564a58e525c548752e4394d512d3042e4e90e524447456a2a484989251ba2744c885112529431a20aa97a344b395a08c8f92d24a4648684f26203c89e1b49111a04cdb8932722a43d856c608e658c9896723e68c52c6093126e4b42c96723aa193f14a2a43c90e0bc58d532e429468a421721a252c2c8c11cc728572422d44e885132324848d60e66ea3600cd13256534974fc208550be4944ac44c115094970ea488a50aa2994355c9c92109e5ec4391b08724225c5b05b08c21c931a23a48f))))))
(br 165
(k 6 14 0x1250a52265e945145304730b62325688797222668931052a320972952528a28a4953109e9b8a08cd11a16ca29111172e48a92118214a688e3a263593f)
(br 55
(k 6 23 0x4cc0e68e945334a88c12561825a8399422669a84f2622629c85b22621e92887a4245421e5c9152264e4989250ce2d5550a52b623cd10434649f86b)
(br 80
(k 8 30 0x12e4544e9071122d48c9250ce44c9093f02c8f21dc3089f0713945484ba1e3a4644b3a2a374468c90438b10e25c8e50ee244368650e6174568e91f49287287510e53416d1b2ba4542188487d0c23985c8662d69b864a622b492a5e4842ce0f221d594744b50712d514448b6a2a5344750d0b229ab088ea924949788da620b1474c911d464909aa1aa10e3944f87711a1b48b875474848ce21a4c88d84d51b1628e83c9ba464d103993a244464968592e4368399524546a95d1a220d1304489992e714979992424549890e5a92611d2121e47329443caf10a1351ccc1)
(br 86
(k 7 29 0x9f9670592c49711a17aa088f087a6e47c9d9d24bc585210b92224848a8f210e8d84ac9786122e56c2f53b11e3a49329a3548a8670bd4248d90f1622144187495e4843ca3223a2e4d10b112e6e8878b112e6484549726612e5c94521a194339210ee3542aa4349320c2e4dd0f234513084a2247422949162234689151192bc9094a1aa2668989f0e2424b5)
(br 73
(br 110
(k 5 11 0x5548e92b25e5644f85128212e588aa87526a224239a21a21d473)
(br 104
(k 5 14 0x668534cd2e43293b0a21b419a2342da3615e5c96215e5e8334831223a44395215e8e85ca268c899)
(br 65
(k 5 15 0x2d8548c921e1142a44394d2622c46d07d2f48a95e27c4c8910ce25c194cd)
(br 92
(k 8 23 0x3944681ec750ee2345e87d13a0f28393e1949f84545b2c43a45f1121121d42f88f27e41c3d9730e616c9d85110e1947491310f22a5e8e52bc14c44458a3241c6a9151330f61228a88c95e3942c8770863c82bc8aa323347290f19444843cb11844f09d1625543a88c88a43443c9f0b23a5390748e643ca910916130a17a98911091144cc9494544c45d1331a405a0947d17a3a48a8ca0868681e46543c174b10651229a8848e92225149790d22a0d63a5171624683e8e20a22c488832a322343d8a28fa1c49d16725a3a4898889312c22c47493921e32822a1a2c88a88a97a5483c83e89121c1ad310e22628c895a5e10f194b112b534469aa27625a8e89d1620e29c90f39497)
(k 7 27 0x4dc4748495b22a16c9893f0b512d2424249c96120e464276b9935286504ab9612121acae87b2c4c915d44c514e522a0b25486497a5788c93b1128782bcb53a41731624645e95e10d5cc2c8e513e2f4928fa2629790f32443c8746c8f14561c4b89b8b511a66891)))))
(k 8 32 0x4841444480a29992e5542a8a092543c9c91305a91e578411cc3084b9325e85a88a11d20c89915242548b10831254dc910444988af224bd1221b4909152aa2647911319a4e44885e95e4e81e48913c4f85c53721c334464ab890a1e444aa8e627c8983990e13c6b13717a2448394f23a4c44f9732aa464898e219a2949895d2a255c909150d64d43a95528a4fc328ee0e611e87847a324fc3589d1f44445849722a4d49c97211913e564a288723a2442191523c4dc9891723e5149287527e2d48c8bd2564b8b61152e49a8b52424c49f9192340734748c9492a2879070f2534989352c2484a093916227c2d93f3444dc8996129e5cc2d8792762c45287d2724c44e8b921e454c1)))))))))))
(br 87
(br 102
(br 116
(k 7 23 0x23a4854111d13b47c5c85732e4cc54d4f13b55428654c599772c656c9fa2a4ec8fa8e50453d0943c2d490a6a28242490a3622a50d4b14b121505131532364cc8ea2e23e28290915266554970275690ee554c7975296a189726a4ec9997727214f43d81242544a291b49483931)
(br 106
(br 92
(k 7 25 0x8c8838652a247cc8a3a5e44d8930da14f5548112d2543e98108b0fa5885644986508a2544b1023c849881084b688c97925a26c51a2a1024753908f94250d6104388a9885a89c9023a88791a16a2841587d12a1743d96d2462c4548792c243c59)
(br 135
(k 6 32 0x2c22aa04b09a9255648d9772ba47c9691d2765b44d5553623090e5088c8c61a43a93912655c8b83a99325c2085093a32411b21ca10ea24cb516111f484812cc58877)
(br 80
(k 8 25 0x2352d0425b44b8791622944085a84649bae28a8810ce6448f8174830f22344c8812861dd2d05a9064d898a4644d47020c874948c89922e4fd512ae0ee13683a3612d41ccb88718c204968ae0870c641ac628e22a18d0726e20441c9b0ee57c8b0b30f648cb99351462a4a79851570a926a96a3223258899a8614a6051b1355e448d2510751426c2baaa8ca2a48caa214606a9693a1164c84e92316a408598a32f25643d9434551d01ec0b34fc2690643a321dc0d45914a5cc89833936264a1833a46a388b0c615cab91712e4752101387f1ec1f446432a0e60c338968468528d9360faca84d89708e48d210814fc51c239162d6204b091b2e64dc4b8ae29e1dc11a40936af82d0269024c83b8b345cc9)
(k 8 29 0x1992349a92d27e45ca68a510e29a4d43ea42134208a312625c34a32264a88611310968b326655d710728c9230d2264235392a225c0faa38b314720c209794849503186d2421dc4b8a920cb11021193064186510e2325285284b90245c4392a2652504084093a48c4b8993321652522e1d45543aa3222c3695d26a2345493f09d4b4c90a50469311625349b0c60842089327e134518690c221c52a32265150528b14651d0950b247c8e8c928a4fc8a87d2b250c308f217126a28c43a6224c2352112e2c4b5))))
(br 92
(k 5 18 0x10c8d9230b25844d9191661e4508970468a14b4588b30ea4644a8b541c28c5d0922f4046439264dc21d0f)
(br 131
(k 8 27 0x7d23a25a275250a14549b819464a4a5e85094a2d428c8b09b0c644c9987b0ea1042693f27248c2489d24a4b45e897265310136648f62945185d26e21c2749f0b35744586d1329891211b0c94b4a12e20da9887527e24a8e93912d24a32850a2a2ba51ab20968c91ccaa93b2e221c4c892a3a5088e8ca4fc9caa213b26c494c922e1a43a88d97a17a1d492912136324610a10b42724ec5e8f645c4b8b519454d3710e174248a506488d9423d8a313a0ce28cbd12e13e9b96622d1908d85e8a592523a8d8f625ca289f26c5293f0654545a89926e174458492c417a5189d10e584448751522649b8264a313e509a22aa28a4ec544c9494b69371a21242f4670a11634e43191313245c9f94624a8e8649121d45a91511a408218b08b526c4e46509234427ca110608346c8b95905a0965a8812a20ca68925142518408a110e1e49d05922c95)
(br 76
(k 7 29 0x3332412a2d51b16b51d3115c4846326c898a30a345c4c43b1021ec4389702aa99a2a56c4fa361360da8d9210ba18c7307750c4951727e48c4b88706d1ec46c671372944dcb89210f6a691311728c4a839a8e13726d0f04f84a4848484fa3643c3191d16a254812842848e87b12424a4c4968c91521d44a92126c10f094a12042484849b224438971f40fa2d487a6e55c8b88112e49843c55c730a50da43c9191746c1cc9f284498752726889d)
(k 8 26 0x8b12d45c6493124646428e11511cd10ca28e339630fa26c27c9548c8c95327e2323b891a3a234194a09451c25545042c51508e18c96a4a11a399532843a89896a24a8b826a4390647446863126254b189f28219d1b28c284b094b13e464a688c96a22e15c3251928e1dc7b02850f28a4cc9d8bd1260ccafa3611cb189506751c649694955708d13117a2c43e91b29e0d62cc4a893464449570672348b88c91b2d4a284686316a12c9b28c878c94e44b937))))))
(br 100
(br 89
(br 137
(k 8 26 0x1943d89b22e64c1068ba9625c20451c1cc4097f1334348493f26a4c4a9982a586712d03a8ce6092e02650d28aa59822454309293223886b360a99121b49893f1ca4b91e182918ae1228c84b4992a4266869232825540c6508991741849706646445c4ba1223ea995a22e2b49312d1612f655c8f2a6395070a902ba425249693b26a4fc8c89fa8e6ac1b88152ccd9870ce23c22c4716f24c45c8312d1330c28c91d41c9885087d15220430ad22aea98c193f48cd5)
(br 131
(k 6 25 0x12323603da764c49b9431acac89ba5a2768d8358e60ca3faee0f62844c8ba0d6318970e525a4949f04e1328b94752c9f88f12621a8e8ad)
(k 8 30 0xa493911726e25cc288921e9286312512e1242e83722e286998e5514a084da5a3590913723648c9698732a5fd3115746415946c968d51324cc849190ba22c1991f21eab9bf30e27c7093b26209c7b52ca388f0ce2b42ae515492da2a4c08a121a5848c81056f0478ae3548693b21e0c643c670fa286c08a123223e92aae28e1983392515715c4f0a287315d1b08f09a5486a9712bea58868d3a6660c6b6145bcc38c2a96b586090f2365cc8691914752d971232be21e48c41952524b68c10d9aae9c9b7057282b78af8d652d3f09f86151d5b0654aeae629e50d4b15c499a730611eaf86b1c24ed7726211e09911e474a7923296448932622a4509350e646455cd513e18d951365045692e18323ca197329e0c26a91b0d55844b8928a16545845248912e4941c9821aa15292a320964cd311951ac46c6aab68b8b090d39521)))
(br 77
(br 137
(k 7 20 0x57354988a586aa629092323a554a09070a895951c51d4926a25c5a4891314344c52113355c434a928248d2514f08d524d892112e48c41d510d558caf8572ae5d4a995b4640ae22450969494aa9312b6354918670810fa1ed071354645aa5a16f4cc338572a657c5490d28a484930571aa1948683d8ee16cc98b191e558a894123a12e9095b2b458509)
(k 8 30 0x98ade2b46089ba6a52451c0ce46c868c64640b9532ae27c4988d2769b89891e1063d89c92513360d0707d0aaa0e86b022acb10b1182ae83e95228e398609254b44c40d52c43f2ee24651d390511aa05c5e89913c37e3197711a224c104e1cc29e4c93e1254c47904f8fa96a0e384a28ad52c2242c53743c55c5710724647c708ab28a16424641d4b28a358af8ab2c418c8f21e2b4770c14245bc14b48d7f11e2be2648494929e5c49d9353322c433a66246568918f21aab5825a4ec7b4cd252b65054712343cc1847ac646c53ca287523a43c558e127658cc18612ee2a557126908204d50f25ac435250c1224494b10d52841ac7d08d69c1ac478ae0ea354ad0b141c97))
(br 131
(k 6 18 0x8f4653327e5041652d44c8d93909290d20c434a933627623827a62588b08812245bc3c8b622e9b98724625ca789f)
(br 86
(k 7 18 0x45c4e41dc4e53f13f2a55713e45c3c8ab8c690845d210ae4cc9c8e62ae45d4b0ada2624244d3f06e2724493b22e4254712320c9b81e4a09191264cc9b9351214748491644c97049aae8d83c92149414223c1d4970f62c24946113e09f45c4121e1c29c91623e4251b092a8a4e48493b51c339531254dcc1)
(br 167
(k 5 20 0x771ec51461484a0909262106589550b612c4f92526e46c304929312124fc8d9371062a46b2665ac33897)
(br 85
(k 7 24 0x9b8d51949a93104d4969821ca9082b8651ed611132429886a8ba22e4c49ba360be1ec44ca2ac23b8309621aa0e63b93a5084d44c465284185211211dc5e90f152928208869211953901aa3d8ca4944191b0ba1340ca609250b61b48d86b0e63a9420ea548bd0f22d423c810c10bc4c49313e0ee4e8b21773545dd1d21a504489631c25cc9293723644d2307507722645ca124a8c88c92e29644c46d2124a0bc9b8e50ee1324b872a7246489)
(k 8 26 0x21e48c9f9aa3049686d28a1041ed1b10d5748b1062a44b86091b2249b8750ce098a6658ca99932ba2a4ba8d515756c46c928f25cc24a3cad249898a261269b9471393042de608890608e64348c87d2268b93f26e1123c82d57315c18c448c20c6368928c11ec24a4c93f2322442329090f0e61b48926e9c8a922c226608731522649c8b51ca20c368d50f628497098a420ca6a8a9286574495391324248d8448f22e91e06124a15c8f15257427e4493712e9c91323214224cd51572266089f0931ec3e8d61aa0ca1268d947065494b989723c609620c126228617d132464fc8b06b4dc0ae3293f2624dc8b8230ba318ab92e20c3548ba3209c58a9613323c8988113a4dca995b27e48ca580ca899321b44b85d0d220c3a9aa2c43c89f8d611e3986713e18c77)))))))
(br 96
(br 138
(br 88
(k 5 18 0x4d8e114644c35525194b188b09b2f43e8871255045a94b20e27c878e9)
(br 116
(k 5 15 0x2424e4998872b246c9884116626c3e90728a2b411a2954b24246cb5)
(br 137
(k 7 20 0x54c9108d07533652c1798121a1a2504c0a625587d266a383d8a35fc57c6716628e2ac9b031843a822e4598d10b249452899285070a5a8e2e48696a1564b854ca28b31a248492a82568b78ab28a2e42189b2d64b49a89124a5044fc5052558c50c9093525a5254b14335523)
(br 144
(k 6 22 0x1230144ad222438b5166a283d92e4c42d49b0a3a8a3390f05294225c5195628651c878672661f55914526a4cc509312e6cb856a2e08b286a297d28e1f49f9632beab850a4a2226888f068956a08e1)
(k 8 25 0x27c5689b0fa4fc2b419c9b18c2e50f0b910c1e48310751443cb30b921e5743e98513653cd508316626c4f1352e28d85a8a10631f43987511220c3d821d39005942134448632d41acbd0fa0fa2f4911250c6a390f2cc2648d08b09b27c878e129e102418f226e2444683c972166a191b21e9f89894a1471cc20ca39370d6244219112e24390f27225c9f8631365585e4529255149b83c91a4243d90f21a53c5e84f96656a960ca16a5683d8872cc224bd0991f4166a59aa2042343ca1a2a61acab15943cba8ba28630ea7853dbb25d23087a6a4782786a898a8e2d44c94909118c45898a12508a3a9e29e928a28fa2f44085e93625a2f4b30894e44957514730a1564c52d13616ca08470fa3848397229628448a1a0b92249f05254552cb090d11e4945c9092b4136a38b91c24352328c0d6a592d2462e251c4897f09614a5193721c2847d15a26c1acb908743cd1)))))
(br 134
(k 8 22 0x12127ca391f24aa589092e19cc085aa7e14b2922ba2cd2151c4ccad0999315bc9f14b46c9a8a3a7e236bb8c992e2e470a460c0a4a4d4cb95723e45c8893b27ea594512e13c9112110e48c9f89728e5589894517a54c468ab12e45ca48e12ae47c9f9114dc20eb198d06151c278b1a3658833851d2115a4385734e2e42c89b2e65a4cb95712225c8ba26296544e50910b52c48b93f10e1225989f9124843387d0c08ab52cd69060892d4a30b52b5390a9a722e43e97f2ea5844496315a394b48a114644c8f)
(br 136
(k 7 27 0x7910f35452d450354468b52e44193f32ea5959332534b295d1452f5310871322965e90f1f4728a51235d42724dc890b243c8f1316144c4122355314b5130b51395b4ad16228a90823ce51121ca598a38b2294568d50e51f4bf87903a8e52ad210a393627c59a5a2862cd0f0a329644c5890729ea9a4a04495644c9ba5a3943a844a4226c8f87913227252d0f0fa2b443c8f2362e4d1)
(br 132
(k 7 24 0xab1949894d224a596129e132598a51366740c655cab0ce4cc5293524451c7d1060b5484e91492622828f852a5a508908a29424f89092d25c352a398516244cb985592250ca785c9d28b82851723e4849f8318ca23cb08a517a5684393526245d1b0891422964d51b2a623e5c92d16287851c2e5490a543c870ba55ca78b11364c443d1b11b2b537)
(br 144
(k 8 23 0x448b51324d43c8e50ea2c458481046a8a3e8a50a3156928d509693b2723548d9132c22783ea1e478a593957428ca095d2624b4369230fa21c479a20ab16f28a584a08b52466744f0fa0a31d45588b1941954f13611a3546751c7284d9132fe2645a9711164791b21e27ca1046ca51c21595a0d6574a48830518ea20c5285911214a24aa09232b472a8a1c22ad390a119c1424f96625a4793310228a53cae9aa10648c7d1311427485192325a58c1a88709619c7287d15a1e44f9a229e49447d3b2824c49188f46c4c453cb08a39665083295a504296ab86730e5056d1391f421c5054749427c438472ac28a338ad26c07c9c88f06a26c3e8ad13e19c8d9a21665243e91329e58c9c89291e34456a2e28648ce51453a56f1cc16143c6513655c9c8a79ca2342947095a10f2644391224a408319563a497)
(br 116
(k 1 0 0x0)
(br 88
(k 5 14 0x912ac4087923644c9984b0e509e2643e87907d43c0c9361ca438a509b28c4589f)
(br 135
(k 5 15 0x10e10e41a9e1f43549b9662c68d9530a1a9e3c88b08323d2517218c9193b)
(br 146
(k 8 22 0x15106923698a96166408e120c51cd50ae19d2311e5649b80ea9693e21c4896d26a25a91830a6e136524ad1465084c89e039a464184f26e10656aea2623846a89926a23c68a72096a96989370a39429d9392ea06121c4796313128cd11c211ea2861c4790ec189b2ac1ec838a515a0ac4e55925c12e918572a645c3d88f0ce354c694113255c28c2792251d1303291226428a44881266524c89c22764cca1923322354289690f4194ad1451f46883d9630ab48ca109dab24d46888115a1f4a1933166156a8a261662ad4f020c65514a78e150448c558e128ce5)
(k 8 24 0x5188b84c5712baac94323648883a921721e44d93e22ea385c9354e45247d16148c27d8505245ca3eac9231ac2725c88f87d10651aea26a4c53b052956688224791461464d84dafe28a5993f1312440f244851a0e21c6a93f2e420c6a88d90756452b3a0839224fd711022f49a9732ae45ca89852920da5c8b31942847d151262a3865d314e441c9b87922e4e4ba96534426245d072ae4dca39330f69da96146708838d11172944d48f16654c2acb913626209b244a135420c6710718445d490e60fa2e49716a2c6ba8b88d555d13))))))))))
(br 94
(br 116
(k 7 23 0xbb9350812665dca882a24193b13699a620ee8d8a9464a19491112625049da4a0834ccd49572aa5dcbe90f24a5249713b41c46d3f09d90650c8b95727e6041fd632965d49a8a9102136a79410831f4308b54e44248797221e8f8bb9351434954504fd4b4c513)
(br 81
(br 90
(k 6 15 0x26241c86939232424709132542043084913a2c43c8990320ee218ca3940c2868e10f24243b9150863a841936144444a5)
(k 8 28 0x9314b09511c0a2558ee17d432924cc13a2544445585151d4b0929a28d83c91b4642ac750ce106589174c41ec19c20c4e4ab1dc4989509645c4ca622723a8e5194060d312820bc499572da18c24881184952ac3512323286843850c830ea4d5152324fc8895721a4cc72a260be10d0f23b8352c644cab08e394b90495314b452d3947c4c48994327e5042392314a4943b88b85f07e18c498472461e4950ce3584189689d162444255194c48998b2f225aa185bd1943416849172838184652722444649513e274b308990224c4f82d0921068683c8e62e4728fa3061172ad1321a1cc9c89309619c7291e0f607d53c8126c22622646d2323e4195a1234e4529070f244cab8e527e5241d53326a45c434b90ab45424993123544102558794b4102444989412a268cb0832a5a2743b86713947cb18b107b21a4d90645cab8e54944e48691ea28a585c9ca70822e989561224b57f1ca2b509))
(br 86
(k 6 18 0x25418c7325c25d112365148484107a20c1c2444b312218c3b8b90b63448707090e3d821c3d9091724b84a9c2344650b31322889d883133384689094642543288324c1ca929352864cc47872a2289879)
(br 76
(k 5 12 0x2d4b312544c8a82cd25236104878954442243386513698888a123443d879)
(br 71
(k 7 27 0x2629ba724645a9621564b4bd95d0e64ec8f9350ca24cad88716a25c8ba261134b53f1192265fca38874cc4cc44d5322e56ca19411334fcab849a5a67cc193710d5d4a28630f62a4a389112e83844d2503da26839452724dc43966222494e50ab0a216a8389b1524fc3d858aea8d8ba94325a2cd0f0a19ca2a45c90d27e4c4e108d96244d09)
(k 8 27 0x1dc9189b1caa582ac7293689889a7e2263e835a1a8893309724c4b44491f21a4c49190616c7b027d4b29e4542e87d26e24d1134487835a362aa27246c8993b27e42448915032915172424ab91326c888974642d83b95627c2ac5526a3947b02747b1943e9a212e9b84649b1724cca48e12128783e8b9174b102a4ab24a43c528730c624c4090d4444b87d23624821c89983286514ba91b02743710e4543085f2a2a5a464187f0e624c4f93721e26c2484712e5988c84dc975d4951131064cc398122898f645c4392658ca38770fa254790464952c48a92d28a224b5))))))
(br 104
(k 8 33 0x4742323388313e5187527610688888a1e45c1720928a522e5342395126a2843c9062056f2c262c47855274728911125185d0e643c87132115474ac93b152574a587327253c3388713e48d371251064984c83b89d284238950b11943a8a52761cc498830ae45d1b0a34b40ee5c89113a1628a84726e51c438588a58ea4948d8a5aae4dd1125a0b94ec2453125411752c6509527c8a94105e4b41ac9107a5189288a8f69091309d13e4c8a52ac106051a625045095320d252c2174888928f23941028ca2a4ec46c8b12a2721948a9831ca5648e91e2e423c9d9310f29b96216c4c92d41c26cad)
(br 92
(br 116
(k 6 25 0x22a9887310246956a58a112621cab841139126355332e629e4d8ad28a2721e44ba3a10e9d88993b26643d411172d45dd1b11d2368889c86a92e8f907)
(br 106
(br 85
(k 7 20 0x12a2c43d87923a22c1e8218368b11949114f0744783990e12214f2453f1111648b94929a2084a8878e63b88e9462864543c8872ea23a4c41dd5928c53c96ac6262c281dc634dc4984a89c92d1ed7309548c1463b8a1a6e53cb190f13748d831d41dc2b9362ae0ee5544da5a8984c4aa9112ae24c2554711e474555131d458a320f62b252c3d25c534e5)
(br 89
(k 7 22 0x11528621e17443d1952c25a878f625a8b8a5a0e2aa8981fa1a2ae318554878ea2c81955916f4dc1792323255d1d11d22ca1083a262d49b2222264781943186b1163a84b5470cc10e99b0e1ec2f88f0fa26c4a93506e55c2392328c44c9302048711e26ca34e443c97)
(k 8 31 0x394489421843d90d2224e4349190aa1b43a88d04396a2344890f24c22ca90650b22683289325c25c5083291a2d413d4f56425c509620ca24ca184f20e18c3991307a0767287512212344c8d1f42d4918971742348c8a10c61ec879611224e48f04992e464468be16a208468a121e2443685f0f22c44b8ee2a224688919226174308410512d4ad08b08b0731dd2d23e2622c450a3220e8988989714291891a9e4a8498b509125c25c458872c4508770f6358508284a58911e4284b11ca8383184b25c142ab8ae20e25c988b123c2a89504a92344c244792724683c8972b42342b92607e44c4696a4d84387722a09652c21ca593945422c7b1d49189307711c488e50792b4a3)))
(br 86
(k 7 22 0x1592364e49191d0b252d4123222a8891f2d448ce10be126384970e119420eac91b0be2729197526a2242e8932341232864691d2e25449a89311e4586108211a24c91841444348438c610e2e8259361c2474a31442325489713a23c3986314627c8485522a26c22a888f24d44d4410e1174498611ec13341d412c2445130226094ac91722d1507a25c5489323491)
(br 81
(k 8 29 0xa79190772ac9f22212a2e865079244288330ab21c3d81dcb50812222542f86b2ae4348983ba866a44e41dd150954441a8650e6434899121028e855c8ea864449885aaee51d8505110ea788d913131564a7a2e22253c8e913292435192ac7506522e44c9300b41c27c51c8396a24c2885f11c11241c2f86b1164f84f90e1943d913021c4f91304f224889151391ac3d90d0c23b95624c1dd0712a20e3c8651363a8559222d822e8396a4e81391dcab47c838b30d626c41c9c94b222bb8470b527448a4622e7084a8fa0a6aaa4b48f92326a244899631d49983509211c2590723a508a28a12c42ace5)
(k 8 32 0x9d04651126a13c269161f4ac873112468651424381dc8d84521ccb84d11213c3c8630661ccac9560762b8a38750822741984f17cb984faa655c22446a2e2464b93304e48d2b2438b10aa46432a0e10713b444b11521cc1cc4f08215c9b0b12224b49303c93f2ac3193320e24c5d1532362c49c9730aa1231650712d156a1846a6a12341d3309b2742c47d0839624984391b20e2eaea0a921c8d8790ee0da4b87d1264cc8b8d60ba9192c25248b94b2aa3a8974b4a393326a28e8aa260f216a5245493512a20e468868b2584aa89ca32498970ab1ec5084651143c3b831a8e12620e899360c644c8b09538446c8388b10726c46535226274b108c8b118c8992225a7291e236384ac873152244919830d652c898a112e27cb3)))))
(br 116
(k 5 19 0x121294c091f22e41c998512865744b93f2922c48a890a26514ac939)
(br 86
(k 6 25 0x28c4ec24243ca11d4ab89d22225c4d8439264dc44519092184478a593259890a461e472823ca31dc24c4848a90e8983a94916422243a0e0a20a2508430b224c4690712e4448b)
(k 8 27 0x25832966a3893131554164ab0ab13444ca30835d44b849a9e14a25c51c8752c1d47703c9060ce909360a329ea386726e41c20e8c8d62c48987912e1dc4644544556b2ccaa9370b322a5652d12d46c4b49721c184590990771d49b0a786b2ae50c969024c42bac609b2cc630610ae528319165082ae458a59668c91f26e48c999832ea2c45592d2861dcaca1e25a15ce50651730632aa4d8872fe246a188327e22a44cb30b14c409ea188f07e19c4196b27e53c3091510e43d2111710e5189889b46c4cd192842c4930a141c55a3a10213a5885c47529a5944d89d4842688d23a5d53906d29e44d1104d028e6147552c650c65cc3589313b554b30da0ce4d84d8ee1362c83c86a1668b84dac62724b855d212b2478e51192b28e8aa91544c51c8994d26225d230b311b21c3388f1561025888d1261643c8aba2a13691a6e136096508509310c24747511a23c6448a926136ba91141d0d)))))))))
(br 100
(br 75
(k 8 23 0x25417a928954c4868298954b44582191e20e61c4d90d04f354408ad19c1aa4d89f1562b447ade116215451394fc4ed210289328e82453327e2045594522e474909622669789092f0da1d4c397b2de2646a8ad0ba1365893f1840d652ca49553562c44ed2526c4cd3722e5a48f93f11d24a9692f55c24a53c29e5bc508855848ba0e43412ab4a5e9991f12654c61441c2a2838935bd2d1251026090d0c110a1f5211ab5045ed5325e242a791d55c4b423c7d10a17c8e9214fc20e96896896ae2b09211268c8929211824fc4991d20e54c5895a0308994b4a9aae2b4ab44c58456a1e2d212c4e51922648c8e93126652c19c4594128a4fc8e871214ca80ad6b0c2aa64fc162258930ac4956923e6555709b48452c9f9993064c49da9e09e22c3392114c4b4a7959157474b6a0e6a822e9a9392425b43e96924a6aa1e1233552f3343044bcad4244649689911e304e5)
(br 63
(k 8 22 0x61c43d1711226c6690d2461250852551b09b3543d8c106f1365543d9571aa52492a5e24a66ad20ab55c3356912a2b897a8e03727642460ad245c8c94911b4c44253f0e23663d94752c1ccaa95a19a2128d8ba937494aa90d28a20c45d3129209f0868b8cd1561ac96a3a0ce60833a7e1222544711b15d5307d11b0c6588908b0a3684884a5e13c2844727e12546c8788b2b21d491109232524a39391aa4bc92a960ad4845707d1742844ec930c61cc929173346105fd2503a97152c9d98111e24c155550912c53109b464baa361842363ea3a1594ed5719a4bc2552d41c2ae9f9c220e254e5)
(br 165
(k 8 23 0x4641ecaa92a1ac58a1241c21835473039952464a08690862668b9072a6ab90944c1ec2c422ca125e8c9590894e4a29411174848489d88b25e9299a12d41c3d97725e07b41d1b28244cb381ba8e98826244c8b1821744187115c4293b13341c4f11721287866a7e12520e399312b215c558991821024d84d8f65141ecad21a2249f08982763d94126e8d8d511b4942f8bd1521c4cd1ca22e8482b89e09a608e61849f88b1f44644dd3122e514878811562368488921a4888993924254c8c85f04e4dcb593f06e45ce1)
(br 102
(k 8 30 0xce1194fc1d5612fe5a49c95321e116b695928a0e6a791f26249445c631062a6499aa1aa9b83987b25e0fc9b13e50c284409692ca4c4ac93927654c9292341c10661c6f1162b66a8bd09f126a78288570289312b253c4089125a50d071aaaf875336242ca8bd1cc41d7701cc4294112ab896124a378f60a124a37ae612d1bc5fcc3b466bc5e83706764c3d9572ee4cca197359c54c33092a0e4752309f12a4649d93111c35a3993b1268b8ab91723a4e4ac84f1574ec6a97743c4645f26e1162a4498459422443e84713712541c730ea2f427c3706f17c4945712145c6109316a22c989171c51b)
(br 79
(k 6 17 0x2324a899156524a289b1214e49290703dad29895d083ab24245555728a10a2451d15a2c24950f1cc20e8e8c208c9492149c84919c9890d2661b45589b2c446c1cd093041cce1)
(k 8 28 0x7308b1251cc835bcc99810d52a40f84887d4744481044b2b42ae258475149b841c9525e988489620ea13811c9b9452ae398c613b22c8993623a17c4d97725e0fc4587346c4ec31ae611d46c728950cc20c7b11f11d5249288e83e8c65889543c5945a82551b0f639872a5e162264c107343d09033a1241c8b86d16a44c3e9260589228788b12a44c569212ac236338a90d627607330459c8b1074bd332a62c28783315511643c951535143589791d4dc5b4571210964dd3126c2324dc98a36564358b12ba1f4568279821614850f2aa84821a2724bcb3a7654ca28ce424198710f6494609370d64d90709b2c42e8851841422a41a49519d3f0a38d510a4c42391721a1b426cb5092ad22152f0a11f4b384087a41c326398c20a4a4a338d506148426d2d1934648b94106141ca927e998ab2a6425131bc0c9a1a4ca662b4d09852b654ca796f1134fcc39772ce47cae92326e4c41ca47a3245ce1))))))
(br 102
(br 75
(k 8 26 0x4dc464b913a272428a12c428d2f0ea4b40ca554a294f0aca585087d12a204a329a5b44cc5311916d4c5391194544dc65cbba7e4b4b901c8b14652f04a8a11625159512d47507041c834cc47c8e946928839370ce2323a850962584ac91555cd512512622a5c8570e61d496871244514e102a2aa8965188733641cc69372e22723393f0a8a4a4e8b90814542749313715cbd15723a495210a594f16a4745853328aa888922a4dc13924a5549a919244a323a9688513a2c419ca12424f853c1622851d1754b49b91529a4cc9c92115753d1919356421c40ada162929aa5050f21213927e50490a1e55c2d51326241ce9)
(br 55
(br 135
(k 7 21 0xb6853d614d42a660d192beab9172ca574464b4953534ac814cd54b42d25544f89b276ab9752428e85b5612b25fd1510213b27e3391d22e4dd09033a3254d4119329e1ec8b94d23e4dc9d9611024244d86aab23882426a93b0e626c4fa321c5390afa3645c2589b045236439472665b45549d11b17c102429695d41152d12d4552508e90e46c9d93910255c1ed471625048489b13a45c4f97214f27213d1d141494c09152c2484e9)
(br 90
(k 7 19 0x106474d526646c7483f93e5083083f9422c86a8ea232348269552a44c496a8a14211b355312e22a4749412724483f85fd312a63a8e21464a826c2a52d23228cd522a4d434889142424a083992a5c82e4509210b24f8329aa4084d8870ae45c4f9132663a493)
(k 8 25 0x9b9072e2454b098724252c9c89895f2e2a38388a51122544290e0e219c750571fd2313e4fc0612c428c1d4a541c28d530922243885d0a32364942f93a21441d1d14b4dc46c4e88910e9c8e11260515547094723a15c9d8f64189f464748b911525a48470c9686d0b0a7e418a509e22c3543b2a62e42b93751c07c732122765fc1685f0e921c428810ca2249189b0e64dc5ca36236a08e10e924c0a546d312b209b92328e544d541d2d2664ec928850511ec354a3242424495411252e28c81ec6724c74a3a13714f41c832be4cc20d1b0519060f89b0e605c01c870ae67c70a9625a1fc9f28419c8e92d28e0dcc09132321d49c84fa668b85141174b51d3549293721246c7089311b25a4dc3f85d0ce4f84fada0e60966a9721463556108b8631cd4b28427ce90ea4e557)))
(br 43
(k 7 20 0x11d09b9aa338284d514a2f4498544d54744e5211fc2847112208b0ce838810f64183f8be1aa4fd570d54948485aa6607f4fce9032a3a20c3d8752325cca084729648c5e8989d28d84388d88b2466a8b506a14c2e8710ce5042f9371c22f4ab8e6142244748b913a464bd96f29611c9f)
(br 67
(br 90
(k 7 32 0x28420d3f11d1369885185152c1d521354428518a92422951b17a11d1726a9261464f819c2a91d25a5e40c9750220a4a184d2aa0c45486d0ea1a4289aa12c84853136224a0a1e1729c895051242748e101853f0d21cc419aa0ea26d3321e4243551b1122549c8e914638471155107354b688524242481)
(k 8 43 0x339852865b4b29412b2474348510be1743d8ca4242191f2421549a92d13e1d452a361245494623627c8921e24c494204a50b128cd50589463e81aa5883b0b28c8a51222a41aa8c91241ca1a7e16d2362050f20e244a59092a2384a09312464cc950670d546c2e89f2964cd3711b0a34ccb39210a392d0ba328934c4218d527ea288e92124a749061fc458b9033a0e14319ca321e25a0674645494f4fc328338e60cc8e832a6e26c8384fc8ea1e3f899aa20fea59aa24a28d2f0b796b4744d87324a4bc4894b22c848c39093a4184c392326e1aa4289313627c74830a0e25a10c998a8a0e174b091922c4d45c92209e4189294529a544b09412aa0ec354711222043987d2a4354a346ca1))
(k 8 31 0x1530408338e60ce59c9785f2142193712d45d1b04e2e47487f08e4f89d0914fc3883393f11244c4d9730e610ca892d2464dc1cc633543a48b11d28c10f1d241c4128229e1592362c1994b0e91b4458c594609c22e6aa3a57d471c212c12443cab88b1fc9310f1262794209f28c9b8710d53a424851902119214124e946c3549f9720ea2143fa0e20e28c8b10713c41c4b2d42d43a48c87f0624f8a913a1c41fc8116213c9f87d12241c2588b0f617c37045ca113a11d074cc4dc4f8339265bc3184fa9628e8384b0f60ca518730a34cc2248111646c83)))))
(br 96
(br 112
(k 6 25 0x25a12e0e25887f2a62ac4bc7b1460f44188111613290872a960da379132664b5251214fc2b51109b2669884b8929ca4cc9f1312d41d4b915726651d0d)
(br 132
(k 8 24 0x2093e23c1283312255c74846ce915a9b9470974b49f84f0971424850f0b52e446c5e8f61723a43992104a1f49789d20412e2d49f14f43c3a49b09f46c3e93f0ca3588b05b42488127c7488f27e1944d92d2d49887d112284a312d44c45c9791128644c8f9212364c43e9352c41061724889b21c2b89f0c655cba818d5725c8b8ad11e0a147c96a2623625c879d210e23c430870ad244b118b0da51c8da621723a48f91328e20c4793111213a2f8ad1624585691b2924dc3192d12e55c7301f484ab09ba8e10e2843a87d16a8791b15624499)
(br 137
(k 7 20 0x12f123156909070c395a4c45c89905cb0a222439612d6a38558b897a2649708741c8ba9617a4bc988991aa1445aaf61164fc5f09092eab96908717a9686a92d2422b43987d13628c8389716a264a1123123484968ce14221a3544e9691724b4b54cc48c998a1a8a484e5055a5a3545889921a2b48f)
(k 8 34 0x5a90d08a94124654c4e8388a127c525250f65fc9a985286a588f09146c19cb5116484a385e8b52421eca30bd4fd311d22b425c831020be9411d29892e5884b85aa361424c8b11ca3a45689d1065155904fa62274568810da378146988871629991b2966a824a45c7f12e48892aae296a4848afe284909471ca1d426c9f1d22ae5688b2ac19c96a1e09703d25e0cc519594e48d97f2421ec6a86f10e51ca08b117148d311ca43c7d09da5a4c48391722a3543e88b10251c3d88f12d12d3541946d16a29653d390752242729f8d56b458450b2e46c83844a224cc398e50b527c13e8aad618c25a44559276144839310de4788a8a126c27c6a92e1f48708a91b23e45ca39230f60631ca2ac2e93e4393f52c4586f0fa3549da1a14b27c4786f22e1443e9590f624450883a5a518a59d213e23c4548112e21c8890d11229e4e87d1224fc328e54bcb9))))
(br 94
(br 75
(k 8 32 0x13f1114b4c28b526a195310610952440685321a3a55513b09c9464dc55a5a4d84290e0914b45192326646422972096a2618c2f90d25e2d41989b10e5186509214c449072763a4310489024bc868b913149424d392220c4cc9871328a883889873296aa939092a26518651d221c830478aaa2696aea16121a4cc8b9464f828d3f0914e44c8ab53c24a998b904b4a34949d8531622e4651124349f8e92724554512f09b25e4349c8730914dd312ea2044fcb11d23384e53b12f4fcad052d314e4348b91d22644193a1111ab4951329e4dc9a9ca11115a9da1e11152c26ce914b45c4d50f0ad1cc2b4a30e944c16256a3e15a9d88ca5e2e2969331ca848554b095a174a093125a27425e3a88323c53452d2f394e1)
(br 90
(k 6 18 0x46d3109b434a321c4c8418e60b3a36988ce29446c890b22327290f1193a42623390f25425e52c5589d4c4a09510ba23c2c84913243c518e927c3a44f8439121fc9889892a5c425499119204888e54244bce1)
(k 8 32 0x2953b10d2449984892a0fc2f87b29e12a2b85d0961ac41ca30a327c52c878e609d2961cd1909f28cbaa5a21e1cc519090c24388d8529462143fa4615a21a51a8a087083a7e4789d0f651896a8a43513051a66709060a590e2968890d1cca48830e2272c898329a03990ea5aea50c198438ba0a5262a5a4a45c9f9570911acb38b111113f2444f9170b11751ec428a546c2141b4928f68788898b424419490b110e5685c91b0c62e8fe08746c318ad25422a52c2088327626c39a2207f52c84917126122b385d46cab86b12a27c5707f07f2448f10910923c709452862224642e9720ac3090d2621ca92841a7210921c4349b11e3f887abe21ea482e51124a4c4ab8e10e621eb386b0712c46d0870e51fc5c8830ca1ac4a87115c4f1251194fc245352762e4a489523e434a0931212222a18711064548ba260c210e52c2b9134444f92517c10a3f93f0e243c2f8952740fe8789b3a4ab)))
(br 92
(br 75
(k 8 29 0x8a8a08aca5a424a313a22418321c094b13544e90911f1624fcaf93b0d61b43e88b2b224c28c8720e424898962ae4fa3a1aa1cc2f070a2241c588651263544e88b226c882c29b93941ce50a08e528c9891521226c8993b1264fc6aa5e1263542c491a724dc8996b22e384b094d2964bd770b512f13e8a8b20da28c728952764882c53922a2547092d21244c488e523c2d46a99305e21c4f88b08f2547295616212a12a559aa52c4389311112253421c38a6e53c4a8a62ae4f843a125250f18b11723a9b91311d5044dd2f13641ce9)
(br 90
(br 116
(k 2 2 0x4d515)
(br 106
(k 8 22 0x21e2268b80c44544329e9f853d5917114d0f0a321eba88785621ea885444f4cc43c730a35ac8707307528c558a92ae2949b89322a8d8a58ac94b09e11c9195728d390a326c1d45496f0e622e8983a8a3226454aca3a0532a49894714644c3683a90229450a960a29c81ac6f2240da3a9364581e84389610e519131361b85183fa7e2b28789b26e47845423c4b48b51c750751749b83d24646d07089a622c81747f0b69152ae084ac8ea4586f11e1645705491610e4d845a0e1369888988722421c8f059116498a511b2852f)
(k 8 28 0x12a21c9c84d1191ac3193f1521944e89b08492a0b44d8a50a244c258a927e2048f11213c9d88b0a502486521c4493909f23c27c2784327223c1988909648d0728c358438ba11c2b8ea098a5a46c7506a25a2e91d0874fc1f86309f45c9d88b0ae4dc7f09f16444c8e9ca2364984241751121c49a1e2840754641d51128c729c214638422a8d8e509610c3687306e43c8707555c9f8630ae23c1cc3593a4ec41c51936284279130de194458a911238846c9b13e174ab91307f23c2b9170870ca55c9c8370e61b42b8211121644a8e522cab)))
(br 85
(k 8 32 0x2c245848c254a921ca493743c21c890594742a83d962204358164a12922a4528fe44c3884d88d84f3544991114a204449170731bc2b88d8a655c4a88c84fd1128243c2329b96724611c8794146d752be194378a511115c21c9511355c44d172922222088922c358ea07f15923a5242a94d43ca90ca18c5891317446c272458ea43c4391e0931d40ba2c48704e11c2b86b22652cab89b2845288911e1e80ea174888592768790928a4548983711e0ba398812be4dc3584590d1c4870ae07543d4704e43890e1cc3185d28643c7b11626c2393710223c7f09521eab82f895114475170aa1949109b1492e66148a95722c294373a47284484a8388159191ec1982c9361368e88914a15224a362268486a87a0fe1885288623265c2c8ba4383f88e0f61b85489521214c4d95722e44c8f0ae0d50824383d84113723c8a88ca2e074a392a2242987f162458439ca3680e68d8f615c1b889111254728431d223c9f)
(k 8 32 0xa91bc21c8d8f62223988e92d45c24d0709314a154ac93326e4542595f0811d41944747514f0b2878251191165143e8631264dc2b93110d1d483843184474878e621e998998965088e9360e21ec4741d422a3241c4594226e528998b24e42a9520ea25a4a8da21e47523096850a2a21e4551b2a22a4979471fc1b8730a92942a86d1361491fc36859136a59392661e9aa04b4878fe22ca129226c588550fa1b4888892726a8e107f24c474a494a0d6354531441c41ec7527451c13c3f84fc8c94b2724d41b8653548743c1bd0717424ce508889e4e4a49172822545090922a7484086f0fa2541aa4b48f98704e70ca98730aa2744a88b1bc9a87b03e48c849412ae1aa8b8ea1c27286a9552224249a94106e48c2385f162a5843a72294a305d2441740750872542e94207c2f93913a8d8f610c7491110f0dc5193e05288922d0f0d54642989b0ba4bc8988714615c4990707a27c8f))))
(br 135
(k 5 14 0xcaa4211f4451d26a8c96d27250c195592f23a419c748d22b25685d)
(br 75
(k 6 22 0x51955276514969770d6644479490e625a83a3a434435752ae1369092f1594e44e54b08aa3a1841428eada568e9)
(br 82
(k 6 15 0x4b28e48c9691623254c7494f4fc0d533131554308ae94908b4651d05923641c9788c95955450d4b1cc4b5110e9262214a284d28c2629f91e1462628a9193426444b5111d246c89)
(k 8 25 0x1322aa4bc8394522a4441fd2d09ba7e23241a3a1428d8e91130aa568278855442b28d94522247cc392f22a4e4a588ea5a3984e51b25a41ca298703f4643984b19c870caa8e21a0e647d1d12f4c49091521c2b889a2e2eaa58aaa364e4918889830969b8de25a0de224d0a662ad570a11072224742852d0a657c9b9731134644fd3904b5a44451b1d24388903e2661a83794623c8b044c2694b2364b4a30e20fe4988e9164e43090e3a4ab89d1a429620c4cd752a2296bf8baa425b4b794d28625a8d90e4dc978e92ae4e53b028d4b1d48e83911d45428d210d618c1d44b30e26e07c8ea6616446c9c897a2a2769692113b2b421d6f19c4ec9b8458de1fc1c92f51c4cc21d4b41c4844448724c7484f08b296ab82965690e19c28c1f13a24c91a260fe39844c6f10e24c3f91123c2763f9312ac9b)))))))))))))))
(br 137
(br 89
(br 100
(br 135
(br 115
(k 1 0 0x0)
(br 145
(k 7 17 0x29628e4a4ad2425041ec8512912c52c6b902147494bf04d97b1ed5308711d4945489b2ac51cd504488b24a6a9292862ac4895110e58ca494e25c21c116434872963d8470c616c21c948ce08752caf1473541eca725a0fa4b98204d952928cd10a1ae4095b03f2ac4b9261aa3b60f6bda522c618c669494944d8a9a3a24d07)
(br 91
(br 106
(k 6 18 0xa081b4cd04129c892d22829e8511192c42245512d112184b693d1a42c47d11923a948c0ab2152908398a90d254c5887d2b4152b689324a50853d2525a608b492523e50c9995326a23c948ad0e62250d)
(br 146
(k 7 25 0x52c4588f2365ec4c83297a484a488d88f41c52c4331e19c4b850d53434db85588b0f60fa538e6296d0823a5595252d3f1473066681a48e9592a25a4db8a746c559491411cc55c971412a446c8b0a762c50455a962c4be90d0ab51c5a44351d4a42828d94b41c52c4992d266594588a099ad0abe1160de4b855a9626a52d0d11f2a423c7b17b24c10e53c9346c46ccd0ab1cd77)
(k 8 37 0xad1223340e6a081ad211566b45e8a90fa57ca9813c4386748461181244589792e22eeb49510e223a1228da321694ed0930623aa38c108d8c14ed074f44758b1215b454d1f1654cc52c2f4b6aea3048f94f2d21652914311d54c41d291624cd491652365090a11e2ac7505944c90a5d52116d4cc4f5092d2252ca8425651c405a429422524655323eb088d89118247c4b91d2528683da5a1612b48c8b113213b4f4ca8a73065fca39ab22c2b5693261194f4910488bd16250d1b11b1cccd29e116b685854362c214a129230454d2909143427abb8d726657ca3a9625d35)))
(br 85
(k 8 23 0x1aa8686a9422f41ec8e95a52446d1913d2365a496a4a2242b48d96a152214b121c242af92508251c5a9930b62c44988129c4c8448990de1ec4649d90a2c4548a735c2b446c8542416a37aa61322c40ac7b07b17c910871aa184428a3a1224a588438aa18c359570b654cc1051c8b3549286313209c2d84f2a655c1b97e10e3048689329257c3186f09617c9296311623a538ad2ae50c2d83daa6478504c12764d4379492da4244386d0e62648e92e11b4743d85b12255c5f8990e605c9b)
(br 165
(k 6 22 0x8397506f2fe15e8d821ca79092821bcd596946c219075dc8f841cd551cab88d9072ae53a7617721cc78af2b635c51d1f0de59cab9a12925fd2917f57c35483aa618d354409294944b943)
(br 96
(k 6 21 0x1330610f61d45686b04f214998432862443389e88490d584a08ad12250c838e5136a38428ad1a496830a4a4381ed3b2bc4eca712e10a58953)
(br 146
(k 5 14 0x2365ec9f90708d99a5386f2ee35ca39930e625c4598b)
(br 175
(k 7 28 0x4791b1026a8e52d253899142524868750be22c2bc7d0c2244428ad2ce5dc6b82b446c6127a35d3b06aaea58c9f86b2924b5431471a47290e10e4d846d3b1162763389b29235d5712e1494eca893f09346c2d98b2f68384b)
(br 157
(k 8 26 0x594498b28ce63c0795e20e668838de22c184b51072a4c981bc46c548b123e434951ec2588b29c9a85950751c1162a4508e6197284af0672b42f87d16247c3345785926a10c2d88b0be498d38966a863ccd1625a4ac92107a13c5491b16a2444c88f29217c5694707eb7823d0716abb82544794719a28413c6b41c24c470962444d88b09313626439aae18c8f9210be50c6a93521406c28eb092d41c5490d2a60b64995703d9aa4589b0960dcbf027a3d88f10aa38b48765fc359aa1168d82a47d13d2542a29ea32232b688da3a27a544ad41c27a4588907623c5091f0d506c998932fe26d6f17d1622845494313209e214930be22c4b1752d2a48998488a95dd0d047b4e5a44c8b10f652453c54a0e5390e04286119a6fc7b0de4cc5484f4a890e568a1185464578a746ca49ae10e4a497)
(k 6 17 0x8e9192e222c50d2103da42c195717127a9689b29247c2b57b2ee4cc46d0714719a1d4a48a390a1cc4b8e5023a369a88b23e2d2ab90d2669483d94320e6ad8b))))))))))
(br 66
(br 106
(k 5 18 0x16919d7526261cb197f162475332a61846093f26a5149088b)
(br 146
(k 7 32 0xe66789b1621a4489b70cf0ba478871872dcb2894a6612a988cd46c46d931ce45c53d2f0c125ca494741c4cd3f133262524b195123e50c9f93522e4ed6f2461694c4b79472c6204a891923e5249493f52c46d5715651445921)
(k 8 30 0x4cd0729655c9a9212a6398282544a18551221a49d9261cc594bc8b4a3a4c4cf14120d0706f55c4f48708719eaf837a6a13133caf9210be2248c8832ce55d4b1ae8d846c87304425171ce48c1654cd071324d48e8e725c0d74251b2922249189da32474ab08391d46cab943157286a99832be2aca38c110725c91a7e2821ce2ac4d87d08e608b12f65942e8892464747291617517e54cc12864c4425171094a446d2127e1564b884aae2249195f292475450264950fa4a45f9671425b48b9071ce8488d84996a252568e72ca9993105f86f08a4c5695142d2a2a7e52415b46c5aa7a8c856c8ca12264a49612629a819d1b54c8e95f24697825c9996523e28a98893164c28451092f45488da6a2361d88914b484558569164fc1cc9988f09656ca393f2522ac9088b4645b5490732321628d84795a13624c5880d156a783e9824fc2b46707b0764bc9f86b12651d071331744cc894f4464650e7474b7)))
(br 141
(br 134
(k 8 21 0x9d96f02848722c0f64895626c4786f18452ca715f0ac55d2f04f2dc23c3d16a28a4ec9094b16e25eb4845936384929521ae6784887b1561bc309572be3844d8d716ea9835c35c8b5642d8911065f4152acb0e23e584589252dc4ed090612d47093119c2be9d88e9692dc9e8afaa60b7245350875bc4ecb512133c28a98a5e38452cb78ad9168484955923a4cc9a8811ae5bcabaaa398988ab8ab95647c9f95f4ec4c45708e2762d85f11e27e43858ade262978611c26086b8b792621caf)
(br 151
(k 5 20 0x55c30e9aa125649489915a5a44d48b2fa30e5fc9d8992d219565182067334b513557c6a94523a4b4aa8a9)
(br 142
(k 6 23 0x9d8cf08e8388328a5545a9522242a49d8b61b42a22a507244c084195e22c0de9e9251424d4418e62aa6683796e4b49086687316e988ab)
(br 132
(k 7 26 0x5784a82647d2bc588a12d211c9315a244608b509319cc7853b0e55c1ec5a8de0de458ab8af1cc66cc38b528a4d4abad617d29d4b1ae15a2ee458a71313044789b2ac1222553d13d22c378930ae4fc588578c261c3390e1ae0e2488750e61f44c88c96a21c1ccad33c5041ccc127a4d45951917a334b7)
(br 154
(k 5 21 0x990e23345a869162504af86f1aa2b4458c114e4849692515e35c9d8b7)
(br 162
(k 1 0 0x0)
(br 85
(k 4 13 0x2f4e50ea2044c8c10e2284569251aa94941)
(br 144
(k 1 0 0x0)
(br 160
(k 6 22 0x39a0e29c7b16e304494579aa16c94a9623c338930585071aa9e86f4cf2b253c9e88387a29eb192d2a22bcab91f0b124d251ae2dca905b92260498aca09db02544579522dcb19572ca4fc489611824c4c6aaa2d4458cd)
(k 8 25 0x1190548954a4cf0679533363545b9291621ec569331269d855529266354a59793125a4588aa8fa54c50894a7a0e61f49e8691aa2b49f8b12a221ca58b75644ec2dd2d57ca90d3aaa194448b50c6232b2854a7a4c421c732bc1aa342bb929286544ab86f2a657c3483087359466d9714b4c458a7661cbe8c12b25a58141c2761ecbd9531ae55c5e8b71cc16141d292f2594a894327e4b43a9522bc6a84098247c354488af24c5888b49424c8398735a66ca58730a99ca27a8393f2661949885b0ea10731a94a4a678d51822d4459890d22c4b2ade1331194a4ad81cd7d5544d93f1ec579ad0c0a52a989dabe11e348b53122c44a4d5171224b289d8aaa5a594928b513b63458a6213b4b4aa9252a62c55111624ccd))))))))))
(br 114
(k 4 11 0x21a252559432424b44b8a923a22c498cf)
(br 153
(br 57
(k 8 29 0x504ab91941c3554f2929d9a712e624a188f30e66c11925ad496516e6dc5a97f3365057b4bc1aa52d074c46b8948a59aa4bca79432925d49888b2d2a3894ade171464b19592d24a51708712d1d4205071994bc4bd1719e2825aa124d4584a1a4231e2962765fd6126223d7b286624b18d710751c0f69d96325ac285850733c4a56f2424d4cda4a57c8e89d93532e15f2dd610c65c46b93129245c18c97870b3626cb291d262b484bc8b30e57ccd94f0c64ec34b060b09292b5571aa3044791d26a2d25b93115e3d86a8c128660c8ea421174bc5ba12276b789d97f32e21ccd90930e5bc5789716a35c5251752c6f4ba8308f65a45a48722e47464d2f0094c4a1a8e13656c57d3b286424cf434504a18a78a1a1a51cafa5ea28e7)
(k 8 34 0x1521522d2384b1a5e2ea1529298517e5a49a94f4a49093143425d0905aa12494c10551944341831bd2f22c8f10d10d25c4fc54a4a1164248f1825949a8652dc5a42d4a492e564be9512324b5170a90a945d4308722e2dc6090951c0964387d35412522ca384482507e1bc9d87b3542d9431222d43199b18286a9621227645c4b8d743422c8f5bc2ca4245ba7626c5ac5712921c8b88f2965bc5aa0e20e27620e978bf1072045086528250c6b94726a57d6122e4743d96f1aa668424448b508e554610a924a11c328632523349f88703d94226c448bf03f24c610d52b46bc8f1290833541f23e1aacb8464aa84086a5244d9092fa8395126248547125304b7a764d48e85a5472aa0d50d054ad6a18bfa7a06aa8e8390d23a61cd388f0d622d571ae07b434a184715c4b835d3b57c16c6a88b1074ec8ea2e5789785b886ac2848b4b022a4ac951262286aa97d2be5049692924a474668d5514738cf))
(br 106
(k 8 30 0x50cbaa9612150c1ed3b26245c2850714720e9f95e21a4789096e27ab584fc65d4b484bb9812ce45c5b93113650483afe20e10e86b4a0918e72bc988bf2da2ad4b1074fc56da70a5a5abf98116e5adb70e71172bd9f055a424fc57b56143484b588711e29683845a7ec9852caf187484a396b16e2ac4d8122422425793f20e0f839d4b0de24c5b93f053a762dd0d35610e309415ec43422d471562dd631470b7434d58ab27a4fd5712127e2dc1ed070d626c41d7f16f694c0857aae07cb58ce0f666848d2112c41c66ad24bca9945)
(k 8 28 0xad8c11625dca08e723e276474228b12820ac9a8574fc5bc9095722e56caf0975ac48456a861212bd6318119455828657cb59594345ad4726a2c48e88f16e45c8c92d282908ab36e246c089094723a464a08b52a46691624a15a9d89295e1b46687512a2d46792308b50c8b93528225c96a962ae4344a92528a5dc4ba5254c0868e7262184a98fa2c4b088f55c2ae2295aa281bd4b13223c23e569192c639c409171324c49f88f25c751290e62a8738ca2545047396a0d623c2594b41c52c7387b14e41c5b021cc120e58c7395b25cbd9a519c1ce21c4996325c5848391f52d6f05ba1a2048c89515a4845a96514b4fd4716f282a188ba6a2de2962b4989551431eca098241c21d3f18955c2b493147464195651ce57841c7b2de66a1221a13f1ce2dc4387532627e5e90d26a84884a8a4b9a51522c28386053f5ed2f)))))))
(br 115
(k 1 0 0x0)
(br 95
(br 114
(k 7 22 0x12917a28c4b83d8918ea4d83da1a27ead88b1250508e62b4458f65ac215650ba1042b45527e54c259562b633852d2555c1cc5089d116a18af0308851942664293a09b44456aba25c868ab24c708918ab2c44f43d8508e60fc3390727e50c8894526617c578690fa20ca98a312e4a4c1)
(br 135
(br 85
(k 6 21 0x1f90e17c05b8ba4348b15210a2b47321c21d9313655c4e86351c13a1d43188505ea389e0e6a985b9260dc3052305f09c4c85b)
(br 45
(k 6 21 0x14313b2f652d072b61cc3189b13a0dc4b83d89b2f64348a9252c63049693529e4fcc584330e52ca195b0ce51d53)
(br 91
(k 7 28 0x8b55c4754326a8689aa324549292d1774a4a084a4a9112274bf9691424b58b14758c51d5312e23a17a9493d04354c43ab65ec0bc86965282334a193f1061cc274432764d42142788926a2644187b54c4ba9604593a0bc8693d10612d3b0f66a809e2648b20e9d98f3064d49695d336494a194f13b56c4e95317b0ac8a8cd10637c318432c626c9301844e9630d4b4a8e5fcbe82750707c4995b0214a113a9d9aa4f533)
(k 8 28 0x354471494cc0c129686ac20ecad9930e64a44fc4cc1ec5e4a122d4715a5ec2c23da962324f59304b0ecd521c0c299b2e2964a4630af2a41ec5893615b3557f0c994b51d250872f46f95313b0fe4649294b25a47412a1165082306ec58030969423988313307c1982b0762529e96308712c319aa1164f491ade0f651d5315326c204bd0d510d071292664b83f93a08b41c930116209791122a58b12a4f54713666c5692d24a64cbf8df2f641d870338470e61fc968c10c601c1b8974ed57))))
(br 142
(k 7 28 0x4cca78575acc197719e58c8b92f13362c4396f2a64449f87f246334a083164c47d22c889531525044c87315712e2249b37c41caf09b2522b5150be8d52625453329250c979110fe48ca99692829d85249f9aa2d4548a128e21c678812a64a49da321be27e5553b15e28ca292929233c999534b45595b)
(br 111
(k 5 13 0x6f13655c9794b07d059274b71522645eaaa2c41264589d2b45545b)
(br 86
(k 8 27 0x25e1475b4bb94b4a4a795b2925ac4ec41ccf2922c45ec97a52252b7a1220e5451918213b132848a32ca2c49faae266284579432926a8a39294f44a46a95d45c1154a5412de45ca593f16e594af8c11624646aac22969a828e9496516255c2c4d52be2dd3328245c9a961494918848b74842bc2bc67090a8e2bc872d224cbb85096e15f2529292e2963f84ba1228c52c848a312e58c679250fe5dd1718206727e3045894310a5749e9452f62d4b59094cca4870abe58cac87f4bc52c52ca10b65a457897146184608cf45451450d211aa91a1a0fa1624587126a52c678a890d2123986794656c608a895e126465212464e83d891a96a98be94510d694b689d22e4a44a89fa4a2bc24cd51461aa424b52d219eaa9412a64bc83919444116868e11091ccab)
(br 163
(k 8 29 0x22aa596b41c4593b0962dc8b92f30e06a916838b7107544ad851b2624ac395f13a55ca98ce16e1363369d85ba960cf3555f15745c2d6339310ea5448709b5a4454a294b59458833a5e146a48609c2998a58968687f15609895f4558b0b66ecd592528266c21d4b2a65a44bce119e1fcad8ab2ee9f82540d51d53b11621c8a932998bd14654c4195e16e16d5bca5a664949f95d2a2514259414d49e816f22cb1863252838cf07a2f44e86a8ea998a90fe55c33ca315e1468b86a89654c54cb71568c845822c5787b1425146086793a0ce588bd41c54a662dc5593d26a2c84cc7b1365bc9d93f12921a5bc3991613257883a9646441ca192f274232338c10ca5ac668b51025bc9f87f2962f44a8af16455a120a5a6241a2215e50d2304193f0f61d4518a913a2845a89fa4633c2b8ab1231fca182647b2bd0d0a327e48c589574448c8a58b250521)
(k 8 27 0xb703a8cd1aa4986a8b725e25c4194f26a57c19c5ba1a9990909b33cb79530998f61bc1ecb710622ca993512e5bca324621abb95b554558106998732be8390d19e56ccb9772460b7554498992ca3546793528248caf94f32e61c8495b4b41b96f15643841c7519e88899a2e10712f4fd552ae45c868fe19e15c25a8384595320cbb84ba464fc4cd0d55415c84b2e55c5583a83193b18266c589632d654c9fa0e4247f10945cada960265334ec4ec931655bca096b22a54d5529e424cb9a72ae57c2b9172bc43521)))))))
(br 90
(br 106
(br 131
(k 7 30 0x1834749693310e2f22328e9332a66bc465551192bc21c8e97f30a59ca19532ba5559b2ae304b49311365142a49e969262334c9a360961554644323a2644285928a22c8311d16c504e90a12b4a4a7608b21e4389ea76a3851c8726257c4c92d2a6a589689ea968b89d95f44430e5ecaf9169782a5411424b48a87129252cb591725e6044096128e44446d19106678748b90ce1cc9d8cf23a43d23)
(br 139
(k 4 13 0x1212862046092f2764f45691d262444a2933)
(br 153
(k 4 12 0xa393108743c51d3523a50c8d8632ce55c978cf)
(k 8 27 0x4fc9a8868a329c97851a321444347115a0a1a969f90e21a8d83291919aa0857a3a0a14d5550612c216c2788b27e2bc8c99519a52d2d0504671bc4590d14e29429d4b0e612657886ac647c5588f27a2b48eaae2a61531424993d11e1cc3487488f10a9083184f0ba274214272ac5847129c29c7f0962a61f81ccab23a4d43087108e2843a88f13222c498de14a14e9085d0c2284348751322bc33a8e5dc4d4a58a92865749087128e5842b49912161c484e91211a44d55911b47c4ec53d412324752d08c8a097255ace17728e9094b15f5fc339872365b45c9550ab4d50d0ad0ab57d1521c484748d38a719cbba468784180ca9091530e438a7090a8ea18a38ce1bd0f2d618cb494910f0de9194525a06743d5512359c57d5708d86b43c4c9770b65a4a4947296a98cf25e408458ab1064eca987513b4b49189b25e18cc114308722a1065593b2aea5a622b26a4ab9811724746789325e5a44f55526211d11))))
(br 103
(k 8 27 0x14125e4d4888d712a4f51b1551cc266425412b64f4a496123e20e9793514148427a43a2248cb39172b4538830b913c0fe8d85b10a2646b95f24654cb188314e14b425114fc1fc83a8e29e51c9f88304b52c2244088715a1fc4e91b0d619d0711b5dc46d6b11e28e48d531091ae979462367289e9212de2643894513a56c919111065248c93f2664bc5c9554741cc3f9562661ca4751b156a18a99892924d42b51d15f4bc35c5b22a23a90888ad62ac989332122e50d)
(k 8 30 0x3488b923276215070831c44c95711939458c42a362226b8a992343c0e68d8451ca51ca49561ae1ae8c893236978498ab11e46c578951322944e8a0a321ae389d221225e5190f24604b5412124796b28a594b195324c8a93113b51ca5887a468387112d2367088ca2e2ac2a41d5474446b843d15050a2a4d52f222749724840754bcbd3025a442917156544a592314248419d114342ee504a389b11625c5188f1724382e48708e25c2f9112621ccab0ab0238665c8ea17a43d0706319c48ce50848ca2e48d89d3a45084b55345c4b4aaa5e1727098222e504224872b41573a4989261264ec9aa1e35c3897712d2f4519470934bc1b87492e21e538a38e625e28c811451464f4388852624645392f102919170a10478c2b085d0e221e40931236838979c2668428142204355d433a838ba49842a8e21cc4847a2245c978711565b423d0d0b918c518d715a2651d)))
(br 80
(br 103
(br 134
(k 1 1 0xa3)
(br 66
(k 6 19 0x26a4754f1124549186b8e552c418525412b4af88d9aa5bc999a928a5844e85188ea36204b78d513a39484a0e21248cab)
(br 141
(k 8 31 0x8386f33e61c8f92f27e4d4605250a93a424a8207561c6710765c20e9291d23e4cc979290da6dc9a93f57c90848a122ee1bc8493128a4849a9432664bc8f93f36e2b84894e64c5054b16135cb7835d093344e814643b0e23a2a29d82453b52c5552924a8388391d2be1bc979412a64849a893102668cd9870de6ba5a39418f494ce93325e4fc8f991052a0e2c9095049a95b28628cb68e52c252c908e92de274ad0b29535bc5bd3f29e54441d3b06d5045bca313f1bc5384b453cad41c6b93517126226ce514e4a54b07d0da5545688127e1d452c9f8a721c6ba2a10e15a8393f1726a89a9154bc1aa4b492a0e2e4b292f27e28c6b8e52a41ec6b95f1aa26c3789333519084a2a2a43796e0d725a24cb191d4d4989612b657c4a8810ba1c46a92123e544a294f2864fc549292765048a8a713209135c9493129e4ec5b899424ab)
(k 7 25 0x12325e5743892124a334ad8b727613125a8382552d3a49a9430a34bc0f56327615352c9b09f8e91ec839630de3385d0a590928c9d9434cc4cc9315f2dc9d083a96a0828d074541534fce90e94b44c89b28a50c2c2a09172a648c3587b19a83833a6622a4252f0ae033ab626ca316c810450d71fc3949d2a44fca589699a41cd504b54b15a464a0946948b901fc4ea4a45c5b8d522a424ad2ac2c2748b71324cc6d))))
(br 102
(br 112
(k 1 0 0x0)
(br 106
(k 8 24 0x8e06b48c9d8ce4c42c29d88127e4cca59492628381163d98f2c646c9990f2528385250720441d5f26a54d2d14b26c43c3386b11626c8d8df276a0825a3fa0e4844d85f1be4fc5191b2bebb89694103fa1e554afa76ab89194709daa60ce94894a4a5b48d8b943caf94e24641cb1069ca392d2ae41c919332fa52492a764744ed550be3d86f03f8a724664c7b2ee17c3796b1364cd8312315cb195f46446c9d8df4bc0fe878df14e4984854b2d65fcb68b12e24bca193b262514a391926637d17)
(k 8 24 0x7f043d291ec458330ae236379332960ec41d2d03a9d8512be20e37c39a5e2528b89489da0e918968df266a2822ce91be13f43c6f92f2ee4b51b22e14e37c8928a49807c7b28a57c9992d13b0df1d249435a1e474a291b24c2fe3da0e14943c7491f26a4fca8833a824b55308d9262b88390f1334b46f10f51c4b52f09d92651c378499d2215090e92e451d171464081d29489343c24d1b06615c41c8104e4cc2d94b1460dc578972be4d823a15c929453264fd3b41c1fce925e0ae24c83853a5e8d9172661d24b89b14631891887a0e083a1e23684a7618c518df1ec978879ae45cb1)))
(br 96
(br 86
(k 4 8 0x7288d94b10e3f8271470dc87917)
(br 151
(k 3 5 0x4fc45d3341c8490d)
(br 106
(k 7 21 0x329212ba16441890882514a492526215c21d0715558c43d2d0671461f4a49311be104aa92d0be5b8a38a5aaa48c3d8e60438ca67c26953246878752e410e949230fa4c45c955031a48c1089929687a52209550fa224a4a9e868a3a2e21e5589b)
(k 8 24 0x25221c4a52302092515148c7b2ae25c98a1a46c48ce510d0cc20d17043a1e26ca295d22a2e43995f2c646cab821d0f1cac48458488f62122363d835a1e22c0790d0ba4383d936a591705722e9681fca392220c3947309645c4daa610e3944486621e46c3688b17cab0a3827a1e0d4a486d0c245c728fe0728c24344d8851ec9684b0ba2444590e0da2f88a10f23657cae9571122146511626c368735041721f44510a4a4398878424342085844da1a2e44a475135424a295310f2242e49d15546c238a322e37c968f621243ca393314e21c08a87a820ce3d8df0e628c910570824a42f88720c46c3306b0e621e3286d13a65c214929632aa244a394522a17c4391f0ae4d9565b812d212554b586d21e3a91b1151f442925292a08a993a0ae9496e0cc7291715348d07))))
(br 76
(k 1 1 0x12f)
(br 92
(br 134
(k 5 13 0x5585ba1e1aa13a5b9631ca2ac488821aaa383544a8e51221d4cea9ed491725e28c35523)
(br 131
(k 7 24 0x9d16e252528498b64fc2585292922d0f10f4241bc5d50f4cc4cd6b29623a9888ea3645c4552f099a321649f91b29657d6511b0a523a4c4ac9614ecb192f22e52d2d0d52ea2ea9496311652c8c93113a21c4b96514637d2308aa8e43c918df296588194750e2134b288b22e1ec2a47d0da3a49192222a4a4a486725a29225c57a3aa28918a526614aa392f2ca454499310933a44892a0e22c4e5)
(br 140
(k 6 20 0x1c50f23a174b281cc3d96e24c529152be25a54a3616e4383792a28c2954702d89728e84ad645c918848b70a351d2f10f37c1162669691d2ea8783a8fe23aa384387a0fe5591725e48cb29350872bc989491466a8e5)
(k 8 30 0x12325e1cd1506707b2bc24d3b13b26a0c8ab1236e45399f1152040d4c8a36124454a993f3a50f12d2a26f8a38e22dc354a328a4c41be3a4518ca24d0909695e0f4b29451264c45d0d70b10fe5048492d2521150f1561c4b287328e1d42e8e116e36846d292a2524b288122a514a90279264e83a4b11c2424971ca0ae8a90da5149892f0ae4b4518ea5b8ab1d221e2e88490e254729221470814ec58a1e4bc2c5091c22ac8b8b7095087354a30a38fe1bc6d13a1aa21c8492610f21c8d86d1024540e9232828e8354871d25d4b29491021028e91513a514a909325c72821e3a91d24645c194930843885d1d20ba368951ca48a9e07507b0c6b086f0e25b88e8fe22c4084994723a528ab10e102519231152827485715e1622dc971ca3549b084b1237c7d))))
(k 8 28 0x10746c4e91928e58ccd95121204b41c35a96296bd8672ae56c7315616121a42865126664189532520d54fccc92915361c27ab61b40874ecc395515a4944ec438f650cd520e1b57b2962acb182a51923e4848391d15a55492843ab214e282399ae24d1b0169aa1553551d0da96842aa207d09e2764a4851cc748b10891ae3384481b1621d8b48d62a44993a18313554c9090a10a6b92d0da51c21c214d74ecac89310c4d442a12878329191aa2a68794115a6f82326a8df43ca5056a664d847c47c7b43c43c1b1be2741cc652320e62185294e15b46c4528e15c4ed3325e488398a58a71ec5051b2b607caf86f29e1ac4d90d20e51897))))))
(br 85
(br 96
(br 106
(k 5 17 0x3581fc8921c909292924c4919550be2c44c89d22226c3a873)
(br 88
(k 7 23 0x728ca524a18fe0ca4b8990d615425c9d0c2122368810419494349884123c8b82147f12e2041fc5f08e4543086b10623c8707f0d40f6878e52421b44189a21a21c7107115a4584e8ad22e104459452224c4590e5384204e9)
(br 160
(k 7 24 0x55c3694727e84850d3b47cbc96d29258c9a92325a161224b69572364a4aa891035a2a23c5386112e26cb943c2b521155444244a29554c44d53d0ad012d592da1ec41a1e484a293f0764b4359120d440821c9711e3a8879160b72a657c53a1e8a85b0e64452506515a52ce906504716e21c2e9221d22249b08b2b422d1111b1cc85)
(k 8 31 0x1ec22c8d81046d0ea05121c1495abb8278ca51466d5d042489150c20f64483290a1121983d07f26c15a22c8a8610b61cc4da961b45e8be1229683dace0e515abbaae2042ee26c5727426a3d8e924a8b8990e515a2042d8472be1d44291710e4788a92d0e62ae52d1b22ea983989908daa6489153120ae368a990a0fea38a59ca5381c43a81f2124b45c89e204428652a62644e89e9160fe2d8488be10e3089d9470d65641fc7125a144aa89d1222044c84b0c617cb185b26c8a957042aa653a1e09b214a29152aa57cb1842aa65742e413c458e92444185f0661ac4381ed0f23e4d82b93221a14e8793a0f613ca986b23e9fa965b815c9127a23c22a4895a21e198b909617c4c8e11162043988709110e43c7508f39497))))
(br 103
(k 7 33 0x8883d9221326b86b95a17c3794928a4844846bab61c44788511b53c8f92327659ca396322a0ae9f8a72820aa9912c247cd72322e54b27623c2b54125a51d0903947b4447f1194742a44188f0fe47c3882b54b14b264a48852621224e8bea7e2968884654b292c49210fe454a291f29e3d95f25a4ec9191d14a594a994114e928b721a45c6a943)
(br 94
(k 8 22 0x7f444968f657c0f69290a45c9d90923e4c4388e92862dc8a82d8e50572a652c9110a26aba8830a757c2746f07321c245552864b410e29d091fc5149ea761225ba3622a01fcad2aa9d96315344458a9616c8a8d746d0d07f2ee594b090d1d250c8aa460b71ae58c0e915c7f55cad843a7e24c3695f46cae92d0a716d410610e21432dc21d252444983992529c1cd2d14317c3784291e282198928b61474947f13f2041fc378a70da4649d96211e1fc47cb70de29c50c5d4568a0953495852ce232b895b1514fc24a4647b4d420cb113b4348546c2363d813c89126214b71623949d05690e918539d28782450924a2e4438d700bcb7504439352462c50f08f3944b4448a9936748438e62a6424a58ad23e48c868e544497)
(br 75
(k 2 3 0x222848e9)
(br 78
(k 5 15 0x11f0448911cc3786314a5a44ca1e24c0ca3a443c7135c8c91611b35d310d54844d911)
(br 86
(k 6 24 0x10f0ada822b2b09552a250cdf8990e26b88735645cc180bd0f30645c9124a1168f808b13c37a1e5444885e4288fa7e4441168fa1246421a604b391927e2642b89122c1b9452225444290951c22c93)
(k 8 33 0x2a4d728e4585488d8354a50ca5e42085d2da18cc08750a92ba8e86d50429254ac251c8a81ad4110e9288e8e24d4891210dcaa8b08398a094e51c5926a0da968310ba24c3a9810a50a525a4d4399126b813c89474474710ca8c839aa21164890d027a3a4c8e943c8890913614b0b70652444d9531d45285286551d0906d1fc2223a91e2a415546c754348e8bb86b1471290bc0bd1b10d47c4d89313521c3881c46d4741b4330a50de52c8f90d2a2554948871acb708d82b1225b88f102a98a994e1021b8538b62c43f92343c11b2865242a90d06616d0f1d45d10908b0e611c358930b655caf95346c951ca09183f23a0cc8686d02e2240d87122cab82705490e112388410da1524a847c871bc3581713c13c8f07129c2a44386e878878b614a29c43c3d2361d4a485722e3f8879192c4989113544a48a96328a4fc479111524d457d1b2124c44d8373a4b9)))))))
(br 75
(br 94
(br 43
(k 7 32 0x5445787f2ca4d54b0a5aa64e9d2254bd8b90e61f4419294b49993b12224cb585ba2a16e6f8224b71263783053323c2aa3a8b70b72452f0a589253c9493d2fe37ca293b2661d42ea2e122438948579d24c8a091110e24c8f9292b4868e5)
(k 8 25 0x4ec55d2910216c4a91527e878870b74cc729650a593343d2528a29654d352224c413aa5847839a965b874932244408950af9495043a5531ae394a793d122ad892a761144eca98fa136b785b90e27a9489d972968b12d60e554c41c74a5a20ea091521a22ad387290f20e588868e521e138a59be20e1bd3b1151cab587d0e51075949490f21c21c5186f8de5bc8789d21abba46053c75554b18732522649e88917247d2d12248c84884aae35c48cad1be9784b44b2122962d93d1625ac9993b0d610e91a2e1be41c4a46b0df4b44c8b70ad1ae978b113a2e47490d13b15a4549a8911620ac258b921a3a492a1e4989d896a5e11e8b8b71074a44bd1513b43c45d4b2462c25784795515a35ca587d21e9f86b13a3941748a8d71ca5c84d9292be5ec3f86f25a4ec4d50f15e56c3a54b13b5bc52d1722248c444e554d19))
(br 107
(k 4 8 0x1948c97219a9686fa1e22456899)
(br 86
(k 5 20 0x28a4390f194c189d1c2588e922a524978af2824a43987d0ea45d23)
(br 114
(k 4 11 0xb149449a46444a79352c24649688f)
(br 112
(k 2 2 0x3344ccc1)
(br 102
(k 7 25 0x9b2668e95126224a969072d62922a4489250ce4f4ba8b92a221e5549a9534b490a7620e26d2f10f23e2149994b0d62e54112523256c8f96322cb712548cb789d9262622c4a594922a484a089351441c5d4968af24623c7494b20e87a5208526a5b85b9728488388390f494194e920420e96891922484429331622a62e5192128b895)
(k 8 25 0xb910e1942e51521a484a29092c44787325a2143e87511213221a4387526641860ab61824584392526610e3a4691324b43e8752328784e8de1d24549a92604b2442449d90f1f41a89310722a4488f1820ca27656c7d10f1cc4988f5544284291526a5948ea1a23a2754508a8fa4184e87d4944b40e923258465554589351352250f25e162b28aba1a2ee928a9132174a28b090a20c8b1290ca0fa8798925e3a8329155acb714504ea5a144a580c4b910a1bc494369120daa79650e68796e1d22149492528a15c871190e61a4919220d23e89512f2045487526c21e3e8b1066172449191190fa4385c8c626a3789d92a22a918850e912a40803aae2988b9304b724aa285c93b4bc454930b72a541)))))))
(br 77
(k 8 37 0x21c0412dc9089d1620f613a5894126a4541b4890b61d43983a99a5c844a4a1167485886e43419a5b86122a388588fa2550f014a668df0e21d41ba76878fe03a43994a87a76548748df2660dc2d88b20406729474a1e9192f046d0f1d218c478ce0448f61643e87f43c4f10758c3697725e4446f92609c14a8790e28c568de15c01e8070ea2b451c1b22a13a49a0e104af8e921a5450f0da2dc1c4a0a6623c6f0861cc518e525e15c488852f44c88d9822bc6a8cf)
(br 65
(br 140
(br 69
(k 6 34 0x23c2942dca725a21e29c3f2f658c47854a661d45684f03319c2dc570694fc308a335414e55447a768d9111be17c3f8294669aa41c8d93b1bc848af08796e6b8252669351624745696e48852cd545c4a89d2465bc408e1)
(k 8 41 0x5ac9f8732c6016c4f1ec838330c62949d0d25aca79172822045b84e94e1222b86f1074cc8a8610da04b2947310ea58a58fe23c4cd3b21e37c578851520e68d8931c221e5bca89630fe20e518969d21224d50915a2a65748f16e1291ec850e95ac1468390f2829986788f4542b8928e61070ca5bc4096713a15c9a96524c16c578f60f66b87310e21e5b8399460e688a3624645c998b70e65ac5949d37cbd15d15a5ac87a3a1021468d90f11b1fc2148f2ba44430867152588878224a91cc408b112630e4396f27e1f451c7b0960dcbd96b12a4442787f14637c5785b35420e51c929512969d84e81bd3b13b63d0f1c258cc192920e52cbb9471225388d9ae23621e3392932e244b191d2ee15c6babe1072ce57cb79292824948e8d733e9da661cc41ca588d8928961523589343c2447b2dc354cf049a3641d6b0cf1fc29683884a365192309537ccd))
(br 103
(k 6 30 0xa099f2ce5546b9461fd2d1148aa464fc908570438e90ae1b43f88512a265231a4948539aa45cbb95352c9d8b711e19c868b7ad61ec99909)
(br 141
(k 8 27 0x16f0c24989e90e4fc908e921a9d9353122c44f4c113b63c304d523a57c5048386129637c1b8c108e1ec3992d1072bd5307497a4f4cb96f25a6ecb198b32663ca190d1aa3049091f266c382a4928872aa23c730fa2f44c83995a434588c10a922c198630f624cb71290a514e2c49487d26a58caf99a0a91625ba4a274aa90d10e2545689919c3a5671ca13d2526a95321a24c4a9771d2b4831e9d9331534fc2a4732c65b9690b75dc0e65b97a2744a9ae8796b)
(br 181
(k 5 22 0x14e6f8504df2ce66a4617c24c7f04e15c478872ee35c86851a424ec4591728e2dc84933)
(k 8 26 0x2bc2bc5e899a0e2c24a49a92d2824848f8432ee2c4cd0cd2dc19c5ece929c1ec5b8539823581ed4714729c5b17b1fc20e748b72521f4438ad21a5485b8cd1cd3b08fa8e0d512ca893b2dc354e92861fc6f8408d541c3349d0868f62f4af9771621fc5b52c4a49d9ae1d235c868b112a2b4b7852c7d0e64542e8df09e1843a8a90fe17c4a8af1326a86a8b11bc4e88122d0f1070a38911ec4297a2763383da2227e3886686b0b6748749622b42b810a489622bcc104f47d14a5393214b2c443cbd1524385e8e60630f66086712128c378af22215d0d14b07b102669be1467083049e8e90de8791121a264264a30e615c6f8ad35414b3a4cd21a6b813a58d0728e3849487d15e29c5899a45a460a9a1e37c99af62dc568338b73544397720e57cd58430fe074a5a5848693523a878a90ae4843393316e19a6a9671ae9d96324c2c65e84590d10a4249998237d17)))))
(br 162
(k 1 0 0x0)
(br 141
(k 8 36 0xad8cd24cc7969504b1849a3a23c4e84f4a94b44c93f1be1cc29c4796e4845051f29616e9a9330498ad5fcc583163d8e6ab98f10702894e668ad1326ac67099952b494b1be0a541c7f14f64c29d1f4ec18c274278362645e93b10225406c9357c2dc41c29ccd1324fc4ecbd26614e5b8df3264d4a596923e56c7b65c0fea9ace0fe1725b90e3020fe354a910a58ca595719a02c9f9352be06e8f8df08659c43aee03189e1643a84313221cb70fe358838a706115b334b385397a2b44e9331be4983493217c2f47306e2d89d86106a9525b8850be2641614ec9eb4a204a592116206cb28ad0e6528df22c2dc2aec285453b11f5043d95925abb9160d6cd81f06e18c1449687d0e22183d8ce54c4a86153b29cc98811be09d2dccd0b61325884c8852f454c730ba8b91ec568fe4ccd743c6f06f33c978c1)
(br 87
(k 1 0 0x0)
(br 102
(k 7 28 0x254355470a2464929352822aaab93317254c4e8f659c37cd714e1092c62e48907b0ea1f4d52520f64e8278e25b83d94123e1b43995b14e2a4338b614a25254c428ad9aa3d8bd1674fc2823a4952e42549687d154b194b1292921945e93a1521da4614a16e2924644aa0e57d7b08529c9995b03e58c4ed4b0b70dc218df0b61d46b07b24658855d3b1be19c4e85b23c0a253853ab64ec9a86b1ae4fc1d89d2c64cc9343c6f1162441d4a3)
(br 103
(k 3 3 0x28e1bc4b511)
(br 153
(k 7 35 0x1413549db16a397f2ce2f50f0a95ecad8928d552c0ad62c9d96eaa80549165b9930b65444a8bd27661cb4b165ecb395b43c5685c93a424baa3216e264b3a5a24aaf8ada3a1164985b9be1be6b9571bc488a30a388728c4ca5e5ac8b8c1)
(br 94
(k 7 27 0x14aa990923e2e42dcdf1254d42e515053902a095b11e10a9481044c8e229c4988720e2789d87b1023985c4854f42142d8c20e61944387d11e2589287b4350f1bc518e51071ae17c5b8890a223c43c732de5846f85713256851982244b586b)
(k 8 36 0xb10a09072947482823065496ea39aa43451c8f13a484bd8a0a3e1d24082e4b72c4614294332b48b15b28e4a95308f97221c4087112a3a4838df24a4d427a9601c42813cd529c12915253c2e8c214aa08711624d4b921a17c8487315a1f42e4529212524e85c94e1524085892a112428f605043096e5c85d15a41c1b90d0411cc8f9161c422d210ce29c5885f0fa2544088710a21865cc59550ea4d48697d0ba64c218730e229c1da763f85387491649841c9306714e9d8b62762526a85d1712523d95b0d5474539352964348a8949d22743a48716237d2302765494b1022c48a97213a749072424d49285d23e4587b10a48c6f89312a16c3f8d626414e2ca1c48b07b1444d4450458e21f4528730822b49e91f4742145289d25a4643993523e908224b90e648456a825b89514b21c37c7f102276588932466ba1e378910991ca608394378b621ca3)))))))))))))))))
(br 85
(br 115
(k 1 0 0x0)
(br 107
(br 100
(br 141
(k 8 28 0xaa9169492b10a23c9091916e282848a715754c2b8cf24a08b5bd350b78e65ac8fab2224b38b3a1a086a6a225532829384490d24a21a568a110a8e8c19352de9f8b290d4ec08b2dc389515dc9d95310a2445389092a2842251913f2ee2248c9292d6a588c844a7a495a510d2324759307350c96844ade23a54a1e2c41ec2ea9a941424b38a924e4342751d0a12145648908526a6dd1f141276538b48cf2b42249fa1e2d8508a98b74341ed0910d15c9291910d4c4af)
(k 8 24 0x4287349416a8693f52c93893a8654c2d8b112e16525c91829d2330649cc988b16e3d8a9afa27e0f69193516a8e86d11d2245055b11f5bc2b244a7613f4749293b2de5a44755315e58431654ca5969224b70daa18b093b43419548d2511e4749d86d4a41c22d444a7e8ca1e090a9686a8a2b221e5ba5a04b9911c249ca182e9235050f494ad96d19e374aa892a1a21e544b09930da52c678dd2aa9493d10f464494af2625156b08b2d6144678af2622c44b8a0a3243509))
(br 92
(br 116
(k 6 24 0x12b28e524a19512d22bc8495f09722a9a89494a2c41cd3114716a5e55310e296b1895a7e0f64fc4ba8245c8f84ba4611b504919634448e8dd)
(br 75
(k 4 12 0x13f4b4519652822c45794524e2948691d)
(br 136
(k 5 15 0x11632884a7e154a2896a3623667811a36a1247c378cf2ba5a89fa322121d4969462a4529231271628691d)
(br 141
(k 8 23 0x4ad4b0509512aab7a6a2129e8b712922a6e8aba8a1465885d4415042ea9aa7e05aa12baa3e3129393107b0a5a6a458b12a62dc33c5b8e62d4548da252ac8a08b719e54d2d08b05e2d4a093125a2dc358a70a933c3c9592a61cd1d06eade47c5387916e4749fa7614b5d4c897311e28c548a5ad2474aaa1a1355d4425892c24548c92925a4749d95e0b54f48f88ca6a4fc5650d1351c45056b16f4242bd5b1a50ba2dc5488f0b61c49a93b1c29481bca50e24fc589354750f)
(k 8 27 0xb7454499470ae1cc4ec224398ab89e234a98114a525224caa96313d50d41115112294750534fc4a50d0ba5b89508b2be4eca9a6a2ae22c4a8a52c615c4991e22a5a8a5a46878c58b607510e524ba8a50f21ba9fa2a4343d85ba96254a98b115a5188a92d5bca28e507128e28c8781d4a314b2aead86d08b29c5696f16147c58d4750c1ed1719e84856cb70354545d53f089286479310c7a865e4a391711e8485b21a48caf14122e4c4368a527e33ca29233764b46893d14143d27)))))
(br 94
(k 8 28 0xc58938e60911e41ec1ec9739425c5f10621e478488229c2368d10e12544fd0d09145443451d15564394a903c89e3889d14b5144552d14749c5785694a0e22148a8e525a2bc73042a1a98a4a0af2b64544b45515729455d3b43ca29312c25b82dc98aae454408b112e56d090a515e4341a25292526a1811ed290572b69f84e95e2b6c7a1e14ab189f8e221a988988b63742bd151410892443b8a9102131504850da13a1984e95e282438a992a212434578ae2128a8e68d8465470e648c969452864f44a93128246c0e625d412b68485048f2bc5b8d109743446c7144424a11ea99192bc95897088a5a6e4df9474fc4655703da36aa83d8be12e5a8b188f14e5e44985aaba604398a910a46d410ba9122744285f12651c5a91911446c20c8da625882585d52d10624cb294322e51c735dc528dd14b48ce9)
(br 88
(k 5 15 0x43c5788ea469291b10f56c43c4123249cb6915262514888a3)
(br 75
(k 2 2 0x474b5)
(br 91
(br 135
(br 87
(k 6 13 0x24a316112ada5a4244e91d05d1524952112522ab582d53f4d42952903b83b47ca11574344f42a51d26a4fc9d9930c61cd1b)
(k 8 26 0x214a582f594a491f1262b24698924aab91505d0cc23e2147b2fa2d4848892c2b595f2c61cc57c8f8732b64a45a93b1120d1276c58932b64ad2d21227629cc18611062845495f22a9084495b58d41115296294570a0a2a14e28229c4f2be58c50473312ab86e2822d4a89492ee56492830a3e2a4cc8c58e64a51d09d92922cbb85723e234b48732962448aa1a2829a855dab30224c178712c64fd5311d1211414b55b11f1ec849512ae12610a3da7633613856d2d54c56dab17f13ca588ea7e64cb1a863022a4b593b01ec6b294adaae10adb8b5a9623e56d8f0cbad613cd58ae27660d3f06f089052a8258d190da434909512aa564572a61ccd591d2521554a44351d05ead85489d2524d48e93f0e2564368492b61ecc08731063582a44f04f1ac1791f66c12244a5abb85293b27e4841cd832b24a4ad92d29c4fc65d3b64d1b))
(br 134
(k 5 15 0x16109da3647ca392916a2425789492545415ca913554c0a29491b4248b89db36a5911)
(k 8 34 0x2c23a44551b0da5444889d2aa2bd350a90e92d42826e8ea1e4374710da2744c850ae20e2a88a08f61465285a95e23a46846922968a09352d664c3d9632ae46c8ea5611b22cad0893441853d1155244d48ea321d28b822a8e4ec2d42967491b2769688db0213a57874a3258d310968991425d4368910f21cd8f23615a388528f62bc5149d0ad1528ea5213a22a578b18e62b88c92b27e24c4e93b21423254aa63021ba56c56c45142454678a55048b9312b24a44c89f8ae15e1980d69f9d28e93b2864f44287b2369089f89f9194d48b8a39152a67488c855d4b46c264e922e98826a8a9165683b8c193523651c489124ac5693f11b21c9e89aa32236908989d2a084491b22a11657cb09474fc4c4e925a22a4c4aa8a110aab83a5352368cad223e67a1225a0ea5490910a1b4688cf0f62941524496a4648da2227e45525)))
(k 7 26 0x46cb5050cdd28c8c8a115a2283332614647851aa616a4648f91728e1c4a99092464a48aaea212468544aa8ad46d1d0b511e0cc949095ac1cc849292424c82d4388ad46cc992922e48cbfa4e16a88846a1a15c3d9571d24948788b)))))))
(br 103
(br 141
(k 8 26 0xea0730dc278a52b2494ad2761b44893f18254c2b429c5687b2dc8f96f08e2323b88f1424fd090a121295839a4e354504369311922445e4b71523444a8ae0f65044086d15213cba9892323449588f12a355110538c923e2844789b1a149d090429923052b0ad5d43a8488be2ca889b716c4a447894a624842852d23228c5291116a7284a49b1ba344568770a14ec8885685b29c5186486d2864b4958d11524449f96e3549911f0ee53c9393b14e0f22be479710b55d4b183f09e1bc144a7126564969110ad1cc238911aa2a45b2e45049a94b132354a9825ade1cac39112764fc2b9631222822e4555a11a24948c8d51524b5272863f828416cb93744d9430b734492839aaa2b4a993b0b73242b91114e8e80f66494f24a474609311874842b4772a21fc8f8e62a49f8b9222384518e510a4550d)
(k 8 39 0x2b44484284c426494b4a654ac892b1e5b49e85b52cc498248c299632ba4349095f2ca2348c8a5394478b504a4c126a59cbb9652de50561123394109464741ecb908f1253946e94123a4645f9211c29f82945c8731ba46456883584b7009752c52dad32661c5aa12242b196f17e4d491925304b2ac23954502850912a20c5c8b5152b08e523a9682aaa08bf097282a58cbade0f68b88328e0f62fca3424304569ca1553950d0e51368ea2221a0a30e62124bac2434c123a8a81e449444489304518a10fe182a289113a2a4569ca4b48c88f2822d49f9150be294538b71726a8b193f1223845c96f0ee29c8ba862122b4298b72ca474a199208948c2e43a89914a214728832da849190728730a654ca088d2c6d098b0da20c3a8710be264bf0bf246264468d51725689287b1472626aa1a316524a314115a4648f16932421a8896a24658c15a398609924f4591061824285f94605c8f96750d27))
(br 91
(br 135
(br 87
(br 138
(k 7 17 0x5085ea4a30a50c5053f26a5b4d10a1354868a19352b2c786a8210e60ee6090d2ae554b91d214a345191491d28e8c58688e622c4785058358caa8e9232968438a09a24344791d13654d290318b93042e8bd1412c2244b68832d2688d521a142928e90914657908f9a25648e82b2c61cc2a4d50a118521)
(k 8 26 0x8f2c646ca58730c21067480c28eaea624b094b0a527e13f1d4329790f2c28bd12226cad815c3194a26c418915844945d5044749d835a4a5e48c92159453d2912527e4b8a5a6a688929261431b44d4892e45548d11925a0ea8e9291434d447cadaaa63c0bc508872940492958548447c4d93f4944e8f627e1424493d16a1124789713f4945499223e036ad82f0a91ac294730a152c41893354286908b521a5a48491915b4a4aa8ba9723a429452cb921a6a831a4a4d42f2689212c264cae8b911d35423cb533643431a7ea3817a1d58112e4488da9e2d453d29036aa68688db260a152cd5089286355631534b42d43a86d1aa90846c6d11e04cb192d24206445897234c1))
(br 39
(br 73
(k 6 22 0x22a1643587511e2344c8b51d248446ca103ca363083b8e92a4a890915b152454488a11b41b45eaba15a324bf0bf1924588a82e922234a88a1087184b913a1722b497)
(br 83
(k 8 21 0x344b486a8e22843c89907727446c354733565e44282f0e2274910a11474fc3c9350a52248686aa2ac98a394b27e6486490d0d62d43886aa2a1b44788527e1a88a8b510a2448e879234142398c935652d530229a22d4429530c91b446ab642421aad93622a2944397a0a12242c92915b4ec868d53065548496b0962644693f2fc42450d151814a41ad1925a22a8e8244d522a3a5992e413b52c8711e15ca98630d60264d8b914b22aad8ad95315b276a58273061584352964cc1)
(br 163
(k 8 26 0x4e89b04da1a6082a8b2294688928a5b56454119532849d8d5a3a14a2b806d151125e4d79510f64fcad9930aa54d8113d22a5048e85e42427a8687b0b248892aae026948ab83d8b2894b12ab95326aa591d35608c1581591e318949d250c1a2319162824a4b90439aa11ea18a59721722b9091d2248b48b9326554284a51692744d4585252a69f9091d28c8ad9192820f6cd8a09aa3a44746a935252464aaa7a1329293b0872425286d11914a4e8cdaa242473)
(br 43
(k 6 19 0x3ca962a44b8992423244e8850c61424f45e5410d51152123b8a8a362443d89735608d351934b446d1d0a14ac46c508b94ec172bca7ecb9430131322a44b89b1a2594cb94311e18c1987329432553)
(k 8 26 0x8e93f2965ac959291d228450d0d16b64c2840703305e21452a3605e1574a54b336284478e926c5fc5f92d32661c9593d28666caf8e665c2944d8e918225c5a8852aa4346a88f15b0453049f8711525090908d1a21ec848751aa25c5a9433064fc47a6a08d08d08d46c8eaf24a45088f1e4309a508aaf25486512b2944d4972e426c3b93a2f22844798327e504c91ac11e9489910a01c2291d1823a44b5431294349f9220b09124343288523218c8e8608612d24744b8652aa5c8428b555cb28229aa182c18508c1172528bc9a256c6b05614a45886922116438bc8852aa35443452b06398224b932e56c0708d8b91ad434ec26c0f22146b17752c5483346c378070891cc3d8454b960c2aed5a1226a4b81aa3588a304a51220ad53)))))
(br 57
(br 138
(k 7 20 0x15a5c8ab8a5141474509a230e4399914358c22d4703ca8222d2505495b2c2a095513256450cb90e25c4868aa23e50d4b0b946455ca5a5224a908e905c88b242464a1a6a15a929630d623220c8fa5a15f22c5094e6a85084688521a585352524944597e1554a52b)
(k 8 25 0x2b45dc50c611523a443912087214a10ba264468154891d4848a08568651162e4318c09924488511a172289931323c8504d52d41446a87b11a2a47486b23e324ad92b2521749d11b2f4a885e9510652e49709d1aa21421c3545956c748a91252f4419222b64b42893b1d24ac8c88d2125549485f84394e46c4d81f1ec428772a22842b93524a38851ca194110a354469192f2ad8bf14246c7491f26a4952108906526a1ac97152688244548a116a2144e89924221a649125442250917a4a4aa82e55b1ec2e4909551425f883136286689190ad97e1125389b12d284aa85508917e3a8ad9a22b65aaae12e2843d8bd17e928da14e1dc3c88512e26c4945697a0a28c88f9092764a496972244152164d50492e4494249a22148c89721c3443c9091724ac1880309b1844b8aea3a4ec0b8252521a83b885284236688570f21841e44397229c4c8a110a25c6b1d2274a5))
(br 84
(k 5 13 0x2e4454d10da2140bc5c889294434d50a546c22c6a91e1d24189d19221a5f8a1)
(br 15
(k 6 21 0x2e40c6304478f28a8569a2064344608662fc344608ba2822090902e922308a591a59452c2251f25a4a42251511e3a4a514311290885192274354b5)
(br 66
(k 5 13 0x14e12c10e8489323a4b82888b06e24c8d85d10e478410aa2fc488a1)
(k 8 30 0x1749723c087494a1912174d1244244e91060c947c309572ca0d47488f17a554ad115354244568361161ac130a19a24683454b1266951b0d12643a422a459555948f86b11e2f43c94a15a5f8458e94244b42f48926c5084b93a10626c8a8e906892e438412125545085514a6084484d835a4a1544d5155e4418bf3062b45381b1aa46c52c5e9d251c185550e950c5086e11f294145430361c474951142244958c11151d4aa8479aa46c0ea459c12966748d9551428c9292e413645497252474209090aa554a1887089286304b90892b42251914359447d1b0911822e4e90ad1726a8a182091d2525c850c8b06a4ac9491b056688e929450c688e9174508620d15e4554c153c15c3548b0ad92e354608a152c21c410974240974a48b2e421c48a8e2ae8e84748b574355430c164c20d1b43406b3049b1d260c4591f0de2f42e87928e24c3b88314e2966a84115a1543541dc2b21cb5)))))))
(br 132
(br 95
(k 4 13 0x518c921a284a188315a60c49895a7e17c4d857)
(br 70
(k 7 19 0x368832bc1d44f0c14ac2e44892e23c20d630892d42963b9d2095a96cd8b21d28b8c191f0b965c13c734b446c9311b46424cad14e0ea29c568910ba11c2c8b50b967c52ce90932bc1b49a93f16a2bc4385d13a1d42392e2143088322c3a4a3)
(br 100
(k 6 17 0x6d13a26c9a98221412e388ab9425053111e142b18aba3211b55d651355dc2d4a707310aa18ab91b2862153f14122c25cad)
(k 8 25 0x5d13146c2e42e4974ac2e5112864341d4e90bd29c4789890614b22e4b95a0452f438977222968a11322ae4e9470c2a82624a38972ca45c969160ae4447486b21a20c2e4ad14e46c8c8851322844e9474fc1d424515097504b283aa62285550790ba4642b4970a24c45092d5a425c1e43691708a4a48c94323e21c50c3aaaa296a39720f228e4589922221461106484488e914252826c971d25a851caa8770b212e2e9722624d8e910d284224832421d24e8b51325a45295e0bd12606a27eaa93d5044b9720eaa385e8960d65289913a2d44288328c2443a89911e274538850b90e62823594722422c8314728c13c358a510a58c368a70ae4fca10a39121dc4d82f0d61649093d13220c5295e28e12e2854122a554529d215528e48a1a23e29c7489d1321d43b88f2aa08a3890d2d4c1))))
(br 134
(k 8 29 0xc924217a3042be989922bead86a8c1484bf80ea4d95ea3864a8a0d52ca5dc4694e20c9289ea6a66c56c2f37e17c3d9ab15e65c8f922a5816129656cc911aaf9550c959d3523e4f4555252d6b48a5850a36548569311522643693f147484850b928c0e65397e5741212c2494ad05096d3545c931057ace608bf2b218228c630e624acda8e50c3591f52c4c4b51212b255ca99792929f8578c146c51c5aaaa8a84d446d3124a649492e21ec949112a22e4ae8a313f5551d09d93552c519692224b8dd)
(k 8 46 0xa09351224ac9f815a5551b374555510a3236a2851a9e2fc4889d07332413a6e95e25d2914158c5056514b54c2bc5701d20c8a137a50d35352654438a313a0b4bb86d2ba5a4b894927a4c48913220c4791b0f65542243a992154064578dd27e6549894313a5c4a493d19215e3249b0f2154aa8711462824788323621c3d97a24446825c91296688a517e2565ca5a1ba2561152d27a20c2b4d117e4a4454428a113a20c5a8a328a2fc9691a2446495324c6a8172a09592524f49594f2a25145285451b256549ba5542bcc90f22441ac850a0a2a5188a8e94b44551f2ba1ba27e9692e15c4e8b517e3551d0c91314b44b8688f6284a084117e4549f8b90c9474488d50ae8c82bcbd27e888a2a4a1725385ca8e0a3344b09432be13123441a9623c4d88b1ba0d6b28988dd24c538af89913a2d492a8e12e2b85044193d24a2645286d0d64443a98257874a321ec6a8bf19246d21))))
(br 104
(k 8 43 0x296a1981504b693f0a090e3da2a13c6846114e5649d93d12e28e25c8a82daa666c5389d1169285fb2687848d4b2ba5d4a1a5245c96822d0f27a25c4893f25ab78a1953252938878b38a1a4e4a4aea824b4a9afe14a2fc4e9275c42ce54d0f0c264cbf8970572448b8a99430ba47c9e92349c96ac6016d504afa8654caf1d4b79512b213c368a50c229c9e8972528791724ec48878a1106bb849c908a11362f51505714e25c3d88b494ae93d14a45c9492d13a64cbbaae28646852d0f46c399453045883366089703a982a991d2ee5945891b11a2450f0961cc4193205943c710c14ac51d311463a456911)
(br 95
(br 106
(br 77
(k 7 23 0x9d24e1ca9491d1575142f9190a21c4a092125a09539495a2202b434b59270a60dca289d0e24844185f25a324c113b16c11a3687f1325143a92d1921e44195e01e45786f1ed4b24e274b19212d657c3045b3954703d9471921c495955162264c113a538afab64541f887)
(br 81
(k 6 18 0x16f2249685f2ae24c9f88b11a214b597712d2544c82390d25a13c8c94b0c2264a185f45c4549896b1824852708924e2b4b90114511cc9d)
(br 134
(k 7 20 0x24e0b14fc5a488ada55c9aa8e4f49d9171694a4918728929611164842594352cab8728ea4549f87f24617d3102e9160e54c48d0da1924540eea3a1e4c8931061425884fc6d21e4a95e15943d6b0e515a09898222c7321e2b4890ea0e6498af0648ca4c83990a2a89f84490e48d1d0938b143c8a8508c139456898a3a444b9)
(k 8 27 0x22d2d2be399231623049088a8ab87b08e9122b8459725085098214c9e860aaa2aa1125ca4687830aa5a624b4388509824552504493a1ec9889190a21e3f839982208a5889045aae3984724a16c3f845a6225843c5caf2304928878614b48a8aa12551c9d85317c61cd596327a4b44e853a4226a4b5691413049294b50c52c988611264656b028e8783f04e06ca984f0e61747b0e5234a11571e4238b10512744949310628e30a9899730e55cb69590564a9192bc3048e86d0e6252119a725a0b2449250269428a90e1422bc3c91d08224c4184b0aa1fcbc83993a2c45c8c125225aaa95d5142bc4b473161574a596b45c50cb596d0af4948c80b525454a485528a45c51d3149c0b2454969252564f451c9daae55425a494a98f658d410775fc1ed230a124690a1e11c9894324e9f83c8c10952344e8ad0964fd11))))
(br 136
(k 8 25 0x15a728952624fc5784c4e52243892127a21ca181ecad25a55472a122c422cb9179162484a189913a1c4258872ca9283f88d15e0b152ccd9892ca5acb493f2aa728544ad28c2c4438e522d0d0848e622c578418f655c9685917c1ca9894327a51c4655124a4fc0f6aaa5a1c45c89b54c2140e63d85b3943889911627e568661474345555327613a5699b1534c48c92d2b63047508715e2625544e9793265445ac5b2424b49f9ca29c570731721721ccba8b215d2b15729650d410e50e52151d)
(br 96
(br 176
(k 8 34 0x578e504d8c232650c918a70ee428a090e22ca592b1772e496a1e10d43c9592322e4c44593f10e21ea18e115e3f872a4205714e878ad10e14e4589d0a72140f0af2825dc7314128c2143a9252ee154919432aa2b4418810be4fc1dca31321fc4849290d2465dc418ae1ca7088b08e45c538104850e245cac8892464c46e8ad2aa684418af21ca281423a8990ad37440885136a392b1c28a8878592e443c9d9352525747093110a11cbb9171caa98515252524849195722a374438751163984a4a11024ac4296d28a4c441a8207543d2d1ec434514e515a504428e11ba5882048713255c9d89093628e3992d2be45c8a8a315e275090870ad09092952c4588743d4705ca1e22c178611360982b86e60c43d5b08b12c0f6568832ae3f8578e608715e15491a1e3a839a560ea2388492b25a8b84251728c8d)
(br 171
(k 7 19 0x1fc2e4891320314ac949164c49089d1924944284254114628e9385924a54c324555274347312d15c2b53f1622be43c43d3b26254c969c20928c604cbb83728258d0f0e64d851d152bc1128788b02254b43c8b95e28c428731d4276a59252522041b87f192484b18b91c228ce5)
(k 8 29 0x24a061c8750d0f2624ac850c21cc8a9632ba51411543ca2a8e57850c9da4a2e4a29cf27a5c49098925621e50cb698728a2e49597126a6259352c2bd5f0e11164849d88690e43d7f0e545c494538991362bc1ca9289d15a2147096293893866c43a1a45d2527a4d4959310be0a1853a1a9a92b4950f163384494af10f15e52d895ac33652c3a89d29e50c438b5aee2bca28a3a1e9295d22a28626c4e8b928a938a2b1245d59043898a1a3d96d2ba4845c9891c22bc939454a450c09ea5a1e385530568f637472946043aa2929272fe5c4958afa424c45193b0b954c51ce12b29f8c48dd4b445c9a88ba964549d92d2be28c9f8af4241364a4604ac9771368a8939c2878732ba286a59451462be8493f5042b42787707726258d491c21b4af8830ad2963993b15e10e13c1784e28c2385712745c8d)))
(br 110
(k 1 0 0x0)
(br 76
(k 6 27 0x1ec9f923262a393b10d66c3256510a5dc4e8a7087ad64ec330af2c443ce111628d250a724e2583f9064ac15cad11a13f4951d12545c96909)
(br 87
(k 3 4 0x3a89d143282938e5)
(br 152
(k 6 23 0x11d04e8e621a3a95f2ca0e62b8550be5048ea4a23aab93f2d60ae48c9494112a2f49b1624ac648870b21c45c909)
(k 8 30 0x454918162c0a4a5b4a09290da0b5a4687a3a2c6a290a1291469288d1621b4950919152a220c4d8551ca928b11924b42f8f623a22a5188e08aa1a584908b11924b52528262c1af43ca89432ae4a4b692124e4552510e5046492d0965085f2b2bb89a96925a12c2fa3221aaa859125384225090e1212388b90e524250c0e691a4e5048e85089a92124a1fc2788b50c9482c621cb695962ca79ab07560c16d53296a192b21a8a8505255fc2753b43c16c271a15ac43d570a19271ca48447443455454732321c48908aab21a88aa1224e424a312724645c9d93d2ae224a294b1234345192910d54438972384ad08707b10f21a4384e84f48c3851528a22ad088323a9295f01ec85495570e11b4474938be1ca5188e97254c84a7e2a62a28e89da822429189393a24e8492928a4d45194b2be1b457d3f12945d5b))))))))
(br 96
(br 110
(k 5 13 0x3a88e4a45aa8e26d1512e2241d4554911413245aa5a45c5890d)
(br 116
(k 6 29 0xa1112468b92621dc505212b245c94825217a2a17cc096d27e46c3f82d082544ac8211424c4a0850a5a11a908910b220d4b1472422a89095323e564968a11222050f28a09b26a9697a23e528b1)
(br 134
(k 8 24 0xe54ec28e9487290f4ec5a9a71295544ecc92be21e04a488309922349891ec284d8b23364491b1421492d2ca93f2a26044891b262514928bd3425c49494b50c4249494562461c4fc5d515262514b1ac246c939474d4244394a122a49c8d84d24211621caf87306511e5548d8772644193b0c21b4588913244d490a1e6a8a582da62514a198527a4fc90a221512124445aa4e3951714724e21c4b8b10aa4c48892148c4d422a6a9272869494523658c2c9312a22d4a4893a22394b9)
(br 88
(k 2 3 0x11e7294f)
(br 100
(k 6 19 0x394605352aa514948472122ae47c4b5612e24ec8b9232a252450ca4a522c2908891ca494a11362a65a853d2525a554a493d35442531)
(br 136
(k 3 6 0x39424e55ca3aaa5c925)
(br 106
(k 6 19 0x2527288d14a2649081186307b2aa584ab95d14b1d45288d14643ce51165091f0b928a5b4aa93d1365245a9310911e45903a9424185a91e10e96917)
(k 8 27 0x2e6aeaaa4d49899f25a45c2621432347730a23c7525a45c4b8455611222869a8130750f451d9b12e4b49d91721cb90a111e2c8a089111a16c4b8610ae164530b7a8e45c3b8b50b225c9a85e2aa4d4a7a924f44c4524a1a8e4f48906d26c12114ab0891aa618436848a6a4ec848ac9574a496836936224a10a149c4b825aac93b0821548489aa4e184489124a4aa91e0c2a6a6a43695516aa19511274b45055727e4eca78a1a460469482c8b508b55c3682612949c54c7710e29855c7725cb90b510912e55cb914a9e830a368780ee3d93b0da8484d06a2944d82f27a1948b95311e418919ca1272a60b4368552de20c89082514988728bd0b24c4a885110248817aa09b92366844096f2249095128a4c4b4b22554142a0a9e2a69492d0bd2a65ac8d8512aa4b49494f2deaf8470e621e4b52309726453ca527645d25))))))))
(br 76
(k 6 25 0x4790f03da7e24a1360ae142728f62448ba1a0d4969aa1424951d13a17449cb50da25cc912746c4fd09075234588a32223a46e895)
(br 100
(k 7 27 0x8d94713f4944842d23d92527e4850d092174a092d1272824b49a94924a28e9fa1e21e494352848b832b0a4c45856f0e61533549495b2be5ac355572861241a92d22e17d4b049d5b1ec5a4892ea5ac9d9361471ec2a4a594f16a9f88327645c98a320b69aa1aa4794924e878832622884d47b27684843449d1b0a22045e8a109224e848a923c46c7b2961cc6d14721a45c93a4621a4b8dd)
(br 94
(k 7 19 0x28c1222250d2e4478dd13113144541232122968b38871194251b11b0dd28d631091249281648d8b121226c9e92d0b64d49495b09b5d4ae89727647a1e26212e45d2d15b1314fd412ce27e9288fa8e374464a51172c41dc98a3622e504a89472ce495353a4494e5)
(k 8 34 0xf2868e910d05749a8f6b089515f4b49d88aa7e47428e268a227eaa8a9a7a2ce91850a4e03da1e489272ae58c9f971434584352920da4551914b4c450d1735455448a1225c4242c9650ca2a48c9230918f61648ca4e2d44a81d50923c8e8d52c625d11039286514499570ae12e1449889310e4748fa2a1470ba545292aa24c5a943212878dd3a44a41d53139404f1d47721a06c3f89307e24e8490f2ce2be1126e91521221e748b3a2225acb93b2824398f1271ba464949412a631a8491523a21e749bb2ae4886eac68d97229452c0f6454b915249c8489b1d2878950be2366e89724628c8882845a8952926a8a3312374b0a1a394b108720c454748a54844e925)))))))))))
(br 115
(k 1 0 0x0)
(br 81
(br 111
(k 8 27 0x4b84b0e221c8b89325e1063a8912925e87d136284478a901e43e8770e2a891512a17a2a23c92291967212284a483f2c621c999721726a84195e2e2256969252c63a43e8b11322944e8791061143188b19a2f4b704d972204a48870ea2644991724a3a44589d11e504578d54740772dd2d0b65742286312a2a44788114a24c418cd35c091254958a710e524bd17945c748891360fa2f4b71421712e4979aa0832854103c9aa8e8931171173545e99a19a4788a8812566ba321512e48e8af1ae26c4588f13a24c4185ea325684e89a9aa1228c95312e3a448c8c99a2c48d0730a11160e64695a2563d83a99a15a8e83a8ad18c18d6f0ad2f42b49515217a26c9d11716e4184743d96e5c89912b16e5dc9991d09629c4c49902bd551d52701dc755544e8a712a22493354bf)
(br 107
(br 92
(k 7 25 0x2be2aa5b8951e49a96125245ca184d48b81455f2ea5144a9291174b52f4244b88c87b2c44bc5b90e46ca115a29491849c52a467491d21a2d40b7454318a522c1f9533365cc958b10f646c3084f03f11f2665b93f28e5bd4b07b1fc4785290e25c9783da466e884a220894bc5696f2c624cb094b12f12e57c869314ccab827a2246ce1)
(br 104
(k 4 8 0x13523458941074962494b092948c978cd)
(br 145
(k 5 18 0x19e979212c2454a191d1625044e93f25652c7496a4a43d8af)
(br 87
(k 5 12 0x50422c8d96e18caf88d8d611a2245b22206b2dd1914a19a4990d)
(br 45
(k 6 26 0x10d11d44555056aaa282224469472b2b09312923945544f13a1c486a122d64bc88a322124bd2d2d4cf16219a8b866a9608a18cdd11624c3d8e1)
(br 75
(k 5 14 0x8492f33c868a725252c0ca5a9213a4ab92512621c3d8ad)
(br 86
(k 1 1 0x111)
(br 134
(k 5 11 0x236678b110eaa845a9645c4987b08b2965cca987b1626e925)
(k 8 33 0x15f2960e611204b2254b5041d87122209611246c4542452c871091f44196e1d233c3f85d1ac46cafa5e4a44ac4244f29c30a19c8b95f1068486b2222366e9020772be8492f22e1fc7288108921c690632647081d4a124c0e65748896e8e82666e91109e45c438992d420d2d2e611c8c86925e1843e92922c2dc6e8e908a46c5095f0761f43288311639446c81234504ae9331124443c82b25a22c9108a845a5a5b874a52494889491ca2049394a2be4782964848d9124943e88d94256c46ccf10a1e45280f9ba474b710249c4193a11a4a8888a581148310e2643e81f2a21c44992f374888472dc4548111e5487483996e11c33c5b86346c8e92f1224a44e88122e25a4985b95225e508a53341262a44c9252425b84b0fe1ba4391108d96e8488f0c6394408472c41dc52c27e46c9487522a19ea59424f5090f222c234cd0ca294929112dc938e512a2047b)))))))))
(br 103
(br 110
(k 7 25 0xb50ea0a584f2dd2d07c9185b0de08a8a88f10621c4a4bd23243425a2291526a4349486b1361ec811512324a8af9532665649491f11e254a193d21a4543d9522325684ac4d9871325b8e90de106838548b62b43590d0f68e94712d2562f6948ad2f248c296a0ac64d48e919262434b597e16341c3dace1d24b891)
(br 132
(k 8 26 0xa5896848848942279820ca2584d46328a5f84389d22a554a797510a1c44c8cd0923a83e8bf20c1065fa222428d8a29d21533a45f8971cc5282844ac4e8cd13cb709d1e42a84d94a25c418654640652362fc9094913a609424f48c91104685145b114bf1360eca991b1f48f8e92b408d224c123c14141d4913148454d1f2322569784e94228a358438a0a5e4783352146c2362b46306212c4ac3b0ad1144194528e9a96a1615550d0334892321144e95509a1c52b0e621c178509064443d89b0669424a44e8c12221423397e2aa274448cd2a646c529191f42d42d52f19a1f47511b434488e920426c748136b19d24b8b51194bc4884515a4a44c4888ad25a5e4409192c2274bf21a5e8e5)
(br 131
(k 8 34 0x24e4cc0c14554152c142114514399272349998218253868ab266c8a9772ba59426d2f1320ea4bc9d33211ab784784e9a24bc3988114e1ad174b44555322224e19cc58d128e29c3592b4a44a81f565141204a997a09384ea963c97a8c89695110a4543f96f0ce29c2dc9d24e3944a8991ec087244a10ea12b1a2494398a5504189192dc4788112a19c5e8e546c08e20d154745142f472a464648d8a091e4744e95a17a48c4699a0f652c3989b0b648c5e9520830a129d4b2a639416cad14a47427a8e8e512a4cd1b14b23a8a8418418d65949788f1ca47531050927236669314acb509387626212d50418c498d249c52d5314b454bd9171f451ccd15b4bc4b51d1555845b127256949432462564b4668c7aaa1cc1f4ad2f2474214e51ec2a24bc8c8b754ca381b07d4b4998c78c613a8e8379ca24e9482f8f64d8286329551261411148125216c8e87b2ee4bd2d2ba1c40c6b18814544a52712cbf)
(br 102
(k 5 21 0x5e8691aa114488a924e4c44e91b22a4849491d2ce19ca394f11a22450523)
(br 90
(k 6 22 0x28e2848e94317a4549fa1a2941512b4a38a129e50c8a8e523a5850d11d15a5dc9a86124e4551b262aa8950874b48c8bf28220ca592b)
(br 82
(k 5 18 0x25c9b022a462dcd12b245c455532362a46a88f25e474a092d222224304ad)
(k 8 30 0x2f41272f44493f1322b5533a44e8bf1a4304d512d56c07d3a4bd5943551d28617e4c4a193f0bf56c5e9632ca49ca5a220691271ccb089b2f44791d1aa4a4338a9242a092f0aa94725a728990bd1ca4b91d0732b49f89d1ec085394919531f4ae9272c61ca4fc6523a484a095f2961e48a826ce92be2649a8672c24748b89d1aa9692f2229586087492e4449111925a4a42289d11e354429152422b4b18a929c4748c9292dc242214ae94523a4c4bf15299825ca09191523988ca52204a28d514e2b45f89511e4bca191a13a2c2494e5232504484b712a12c5384f1521244092f11e5081052746c544bc98f1252662d6729ab24e24e2f4b18e50e2aa8a392327a515110bf222bd84c4ac9110e21ec754bc20cc10c12b49b0bd1ac2b55b27e46d0d0919d229cac97712d504a191b0c128449ca08ad28656c99a525946a92f23a1bcaf88f0c144416d0d1524640d24d97a52c87)))))))
(br 95
(br 114
(k 7 22 0x4ac23a88890929354b484b2d64b4928bd2a24fc28495aba918a98b91428c857abe0c13545b05b25c458a395f3844c45ea0e2463547085152322e3983e8d22c2c5815a224cc2f4af20e2865c95f12322c9313f12527e3d8b921a50ca9)
(br 132
(k 7 21 0x13552d4514b2522dc1f4b915a959410b89724a4670ad1454c4bd0b915a2dc9393325250caa82f26a4985b9450509312fa584a29491364cc5e9432e55f0ad4a457c5b9790fa5248c8ce4b52f1550ce4c81c4b902e52f57c9492d284a59110d226c609431321264bc429431ec5e9552040674bc6310a49ca596b10216c498bd2ee45c9d16b25e29c9f86110a25c9397b2c652c1ed171022f4b2893434434a1860a5227483)
(br 131
(k 8 30 0x26697aaa19cb294513326c578992ae51c6e8b714758c419171172a22dca9af624e9e95f119136918514ada5257d410b94fc5ed251334c456c49847282888c78a122e5dca995727e4bcaf92326295893a9647415f52498a8a2e4bb8810751ec24695a820faac84ad5f2665b85ba221262d8b09320d209358cab8a92bea29330958932b657d451d424d772fa1262848145c48c508b72745dd29093a464a4af8ce2565245145a972282ad96f25250c5793f4745245547526697a5a12756c4c93f0474b922c4b83aa4e2052f15b19c116978b92a65c4afa8e25e5e8664931614fc6693325a51d2b0b95ec5ec9b106266a58278a98b92be2a4751a225e318bd1324a40dd8f2dd15)
(br 149
(k 1 1 0x12f)
(br 136
(k 6 26 0x11709390611a5793f17a2e4484d50a3a7a4a4c79450e22f44e8fa24e4984748c242a39452c25b4ac96b2be54c8c95530e45c119572ee25c608ea5045ed2f14b4c452cb723a56c4bd2d)
(k 8 27 0x97898a8e52c375352d224c3293f24e48c409451aa52449c1361ed1524e262709452d6a38aba961235548a9aa8683a83aa66a893d11529216c5e93d22e49ca88e10e2274ad1555042666e86e96b2b6266bd94b2460ce579171423a8ad0d298f51c48cad2968682b515354434435a549c1a44d4dd2742b5454a45549a870a8e1c29f85b9825dcb48a9a962529194122e9281ed3324e8c816ea58a28692b4b596306724e4d83d92616c6ea1a2d6b29252b65dc8c9352823848ba4206ea860dd2dc4bad61bd3324a3543752f28a2b4a992315e4fc8b95b47448424ea192548c4552f093a464bcbb8b71723356b13625e3f9170b724652cb582da4e1328b88697aa395b12c4cc8e9970fe56c539271aa2aa9792522e96848c1eca70a92dc8b85b04b1cc93a1a16e69c8b92d282474bb94750c3f83b0d524a4d852d0d15e5ec4092d32e1fcb793f2ee45c5386f22c83))))))
(br 87
(br 104
(k 5 23 0x3d9231322b4c78e516e5d4609430e554cab883a2e2323957b22247441c395234b44d91b2d657c1f893)
(br 110
(k 6 19 0x1d48d28e2242e96516a4b48c8bd16211a52c8392d2444545e95a12d2452308d434454670b120c21c8692316e8e895)
(br 90
(k 7 26 0x19a8a88314a3042788b0c145ce90a122e26c9092a26a1e93d2621153a45088127e4c51908491a569111312e43a4b70b741c2dc750d518245d0d04595a2c45084701b3548d8a517224c3050717a1425b90e087126909272823345e88325a9183a8931ac2666a92d47448ce5)
(k 8 28 0x21c3340b91d49385148c394990510ea408b9a2e21cd50b92c4569420f688866a8222e8482552341c3351b14a1aa42449c3351711741c1389508e29c728419164f443a5a5ac8890d0838e522214c49cd513a4d85f1161d48e88695a20c4b4a71122548b8872d691845c3347b11641c1393d4b4728ad10e51c8890d0ec30450a360c148cb12341363549f95b20e1eca107514128e8395552c3386b1164748888321a5b83288724a5848a96b12a2744d8732f41ec10e5c9290e9252418b111e5ac4d898a361065b97a26a5088919a17a918418ad2948e84a923234908d546422e46889162474888d507a2b6a08912d62dc424b90f648c3590d1ca2b493))))
(br 134
(k 5 17 0x4581aaa3a664d49b1ba1aa9086a8d622a8d8a3afe25c3e9710f62445c91d)
(br 106
(k 1 0 0x0)
(br 110
(k 6 16 0xc5330971331eca092f4b43051523225a25299a3a15557ca5a3e0ea4548e87b24c454a91060834b420d150c606c1784313221c57c9317226c4bd3326a4a4bd)
(br 132
(k 7 25 0x14e2844d8990ba4bc4889693a144aa8870751ec5288a8fa25c0af8ea50a82294b91311d24bc3d9470fa2e44e8473342844e8f217213a5091b0a21f4b283b8cd1428a85c88e29c528850a72d519024a324584d8a394208b2748d99a29c4b91a09126a4bd3310e19cbd85093654c1784303d9724cc6b0a147c284a709146c4c885116136468b51bc2443c91b1190ea244b92f41dc398e920c12d554a128e4f529)
(k 8 28 0x11d25205ea361d4448a141d19119334168688762524b8468509310b8a8a3449992f5050711b4648e899a521829a88d97a8a89d09911221c5093f2c641c54ca288727e4cc48a8259441d5f08920e4e91b11528a4a48c8935c454c8dab208952c99a2e1ec29d2f0a49d246d1d060a969a8244c11dc3a4a90972f429628a52cb2a2e63ccd97725e475072a612e9f8839162523389b14555c13246a3620e8c9a223a28a689652b20ec46d9706545c46d2923e4d4a990696819a26cbaa8a5a8833365dc469171a24748c929484056c97514978a71261ecae93f41c95a5a55c4291b16a2751104cc971422745e92222c25ca50d60a14b48aa5655c2851b0aa1194549992d23e1ac4988b0ba1a42847b14a2247504892e8886726a554b9))))))))))
(br 77
(br 111
(k 8 23 0x2ee464a08674ec1ecc910e61c5f84746494e2044c4b114a17b1ec4397297832448a4e41c4b8e90ee47cbb87f25ea9854ccd20c4bc938de25e3243b93112e2a45892b172204528911063349d94252c20e9d8c92a68787490714254c4995a15514212e2245926a0b2b888b32410ea297e2768c85091928a3a8770c614236839a2a3a42a64bcbf4c40c63995a1264c84d50f25a52c4d42aa9da1e454a9887a3e26aa592e4c425cb287b22a12e8ea322244b5452e44b45891524a4bc8893128a1728e94129421c4188b25655c8f9112a61b428475131474ca84c4754bc2246312d2943253b11d454d52dc63c8f)
(br 103
(br 91
(k 8 31 0x4bc8380268da764f41889894f252495412c21c446d452ce4ac8f846d0727a214a288f11b57cb391f4cca38652924d44488da5e6485fa4225e324a1037a368e85fa2a24217a28e4e89911a10c369821e46a84f0c146c0c117e20d5f28e39a62544114a112f2146dd5d22a8684b84bc970132e68d951027b6e54c3a94f4244c54110952c3b992454958a15ec424424379612b6c38bf106182cd837b261b49295d22a2344bc9707352c6892158c1554cc730974bc2193523a29694884972354a989291d46d2d14b15307520e4d5b739e8d9251715dccd9471aa20e5f85fb3e474748a9a5e1aa4189992e8c85549744411d15a5649d9412c225c732ee59c869156dcbf99b05e12cb592b1063a4dd)
(br 141
(k 8 26 0x938c1097972c38438dd232838609121822652d0dd2a47090d1ca3f8379072f4af8a719a2346484ec1875fcb08a71bcb188f36e15aafa0e4c4514bd13b24e8699208e952648660c90f654a5a21a4ecbf8cd23a2b5730fe2943b856864a8247c4792108a2749998923a1d4979271aa24c9687719a3c829c792e452c8e8479921dc868e52341dcdd1cc284494508a0854cad425070ae4ac90931122204c922a1423b8839720f235438a32192274609151222644294e1921922854149c234304b90ea32472a5a03ea4a5547486d5049d8a71325149792d22a13223c4384b0d24bc2ba524843b8d52a4125324489512e2838e92621dc214a147423c2569697215c42877212669110568568909822343794e284479921d45c9270fe214728772da4550d0b913b41cdd05924a5b4ba945282564a882b4c92a23e93122a594848a72223a44ed0d10d62442443a5e11e968772f45b)
(br 147
(k 8 30 0x284869821a4a98990ea172264539691825f9250ad1d22641f86f2f421a918a11555948325612e3d88f1494642b50908f15a464928d511248d4107b212504a983f172a582825f9c32965a41d8571062748c89912a5bc889292462a47f12223c464b91192b45387489897e2e4bd41c284304e9145152494e695525c41c7485b20c4c83d97e354ad8929ca968838b92564942824b9d23545399a25a2467494b1062648391a14928a2449895125a4652f24647ca092912a2144199217d20c5f854d7b05f4bcc90d64c44648897a25ecd8569552e48f89891112f3050d0bf35443441d2f54425c608b911a464e91231074445c8991aa20eaa93525251c3591f212a5823d9b192282838d526a2b45291949473)
(k 8 37 0x444054a7663c7b2324749487311a2545e83da2216c4e9ca4b4b182706e2224b4bb8c114c43872b0e2641f97e59c8a92f0ee2944943943897e11a60860a5a24a479152664bc7492e1822964cc4a8991822669d93d14548c3955109d2f43992f2824441fd2d04089d232444398953945e8992f25547509620c9497e2948a9531ba8382a4979250f23049091d26a5144bd0d2622f427666c38931434b183a90e13c9a8952a24b43c92e20e428990572fd333242840c48399225e8697b2de282cd86490625eb286f0f21475848388113a4685ea322645f9530fe1412844696519263c1f94726a54c4ca962662144c94a44474a1206f2a45f8973342b425c304ad4cc8899721a5dc41d4723a4ac3a9720c91eca7))))
(br 91
(br 135
(br 134
(k 8 28 0xa5a5212e296a38949490b11511ac9723e51d3549452d931255ec4d53d0e624cad83049e95f2c2bb86312954cc49090ea53c332a59535244995930a2d45896555c4d4a591225255cb29594841854a421521584d0824242aaebb893053a4224caa97e2f45c84b8ea2b6399652b25249aa7617e3251d06e4b0a6a609552b254c9d89323e15b4a4c7aae224252ab9922e4b28929295a44a49a9514f4398ada422ae8eb022ae1295849295516a6096917a66c5c96516247d15028e2bc8ab36b090917a2a2af989252609650e6474ad8b94cc4ec30abb88d1626c54b2c247cb2867126474399212b256c99a3623e4555d)
(br 116
(k 5 16 0x15312d58484a764a4b18972325444b490a8222c9281d47325a68915097304212ae91d28225cb9)
(br 141
(k 8 20 0xa595301a9722146894a14a18833a1204f53cc11932240e65288f1263243281f4c12bec2a4215352c33933126424c98ea14b304b508959423e274478b10fa609551264cc4a4a549417a2785e8a708623c85126564ad89d8e617a9495526622c5ca0e0734ecab96b2a6504a8a3a05e912a084488a17a2329d88b2f683850a5219c614aa9251cc4a55b0a1594689210c94758113b1654cd2d0aaac25b4848b12ca4942e2bca7a4844a51d0d1294338bca822ee2251f33411a3042854b2324486494b214b29512aa33535)
(br 131
(k 7 16 0xbc83253b232508b5b3a2129e88ca82b08ad09d54c604a58972be1cd251612568a85044ecbf19aa992d1168e8ae89d93a5e82fca10d64642c86090e2ba4e85099208d2859319a1925e864a7a0c91cc6095d1162f44391e2b52909988f256b092923a21c2a68a8e20b22a82a9822b458d3d0c1194b9)
(k 8 21 0x7111e2e2294a58452e418c9d14116452d09242154448c290a10abc8a496a1729e8949a21ab5c45e95f2325ac958a983897212e568850cd5842f29696d2ba4f42e5554acac84ea121af4b4bc98265d3b0a0aa6132a497d0c65accca3e52c47c9da8e28e13b5848f93a908142528aa98213a3a9151321893d15a46422a328971192747d09d23c428454bf15a47c1a2389722f4c789914a3347309d14ab480ce4b59d4545293b15e2754f0973252955c0ec2843d91e11a5c82e52d2749e8d14d44b4ac81ec4b9122b2335772a2a9844982604a5847a8e14725a2b4508d10c63999b266484b5899454438608a992e52c9693a15e0970d49d0aa194c084b829d4b0c4999470d1504c10bd1824284b8e614a544aa94730224c998ea13a668aa81b471285150730714548f4a525)))))
(br 141
(br 136
(k 2 2 0xc990d)
(br 110
(k 6 13 0x15c398504c0abe3026484995a252aa83e21c4786b0af08f2b44994f0cc05e2b43e84b56d4b0198e6464a08aa83e52d73)
(br 70
(k 7 23 0x2969d955106b88b284d4554529452da1343ea62af91f1cca783896a2b45550d083225091354a40c24487b1bc4248ca2a2768e92d1290d615c9982189d9061b4b18332565649988ca824a48b0910da508a59922663789315e838d1)
(br 51
(k 6 22 0xd514564d310be1ec909510da2e412f3248c8a22e4488869062743e8893122c43687b424464a50c9184555151354a410a648a522aa084345c8a123e3549491d4c45284f2b6e192d)
(k 8 27 0x2b45085a971142aa86f4ecb18bd2b224c24ac3aa656c9990d15e296335670998e69489292d13a3345ea564d45045a8cd4742e2a588326643420ca52e620e3792b53c8f95725e13357cb48afb0e53cb59532ce4bc2791f1261ecab8514a79552a6868afa320745e921252c08838662bce1973131053a0e22c41cc11622bcb29691069d853a8258c5c51f25632aad92952c20caf98709e474cd11f12c18c57929184c90b18e60e6a584f15e4b43c82f12d1c4438ad25e4d49591d45411664864813d650f6274c48751c58515e164499410912245c81c4c92b41531cc3093d3244e86f1322ea5789d95a58c8a88914a3e85a8229921d4569422823255905549aa825955f39e53caba5627a2e43897115a94824d2b19216a4590d0c95cc2f4ad4bd09)))))
(br 51
(br 136
(k 5 16 0x1af0ca4a4be9692b6484a095f3022146a91917eab90d)
(k 8 29 0x2a611f1222122d4c917249418cad0911b48e87512d344424bf25c4248ca56ab8a712651c4185f8458b521a294d595b2d2ab88307b66c589351154948e96b09d8b528a649150c947422a86a6a3445c92e17e308868c2a3a6e89a85f89292e13c56889169474a3a1a17e8a8b914a15a6e8d14bc1ba4b8ab9922649295e09333618253c5c95b4ec0fabe182aa8af3540ab90957cada76264c192b2525acb18ab92e1ecbf25e344d396709aa122d4c924a47c8515521a16a649092621bab4947132192608931063543242e43256143425c324bf122484529150d6608ab93220c5a45c9a523a454d506b1aa9891f1cc28e868dd2623446a94923e428b4a4abe8424bf15e63c8e9213022c6ab88318f194438d55044c424455cc94246884ad09304438d524a20d2d0bf14a4546493546423a3363797f2f656cb192b2fc10aba99812e2d4948911164bc3d8a5132969551924f4689252322e46aaae2fccd))
(br 87
(k 8 34 0x1aa424748994c4928af93b2b69682f13a4a44641d52d27a35492aae0c1425111095cc58d1d21a23a6e86a95a022a1241d2d1571d4a490d28e264569290aa1948e93524a58c6a9922d61aa424b293529ea586ea1a24c830508969752b22d4a79892e2a58b106661ca08569724a41cc830649066a88f41c8f9570b557c4c83a85e2ae4c50d1293749a850a2a2124348383d0324d40c628473354ae91530425a5253b15a5442c5192b247cab9872e60bcaf93522a083a9664a8e9283748aaae8e86a89758d3302250955c55d0d13b26457ce90c93542769699741c0595611829da0e9682f23e3a4971072b43248384520c2129daf22128881aa64a669291d11f2a6b1af629614551c9989d8d52ca1444ca6260496935324325a108d1d451d290b55743a5410a5992ad8611a22526691123a2b48c9152c637521)
(br 75
(br 136
(k 5 18 0x52c6b24a194b49774b44ad072b64bcc197b0864344246096a47c688bf)
(br 171
(k 7 23 0x4c47510910a1cc3a8433060ea9991f084a625a9493241b474af61d24cda510d17ead9251252b41c456a2a1313243254514a56c8a8848c91d492af20ae2b44a4c90ad43492a422122e44793324a194bd95b0754349113358c1d49d8bf1331213250d2c622a8fa3a15f26615c8ca122524edab2b65dca58bf25e4752b)
(br 144
(k 5 16 0x10d5843097f2324b49a963212594a087515a474bb8e9)
(br 143
(k 4 11 0x28a42443561172454a9935252474b1977)
(br 185
(k 6 18 0x869924248e92b27615f2b6998dd0bf192c9897b0e21abd9af2f2cb860b4e382c182d28697123a99ace296a7897ac654cbb8e9)
(br 189
(k 7 30 0x1ba514cb9ad4ecac98306623c95a66839872d662458864a5e25e86897a2a16a52d672ee24aaf84c4aca665e4438e913a5dc071314740ea4349795f12f37495a660ea8a91d09da665a8d6266a08af92f29e2d4a085e54cad963)
(k 8 25 0x84a5ab09150ea20c569771091626249488d2824745685e84d4c93046e886ab697886b4e24a4392b4cc21a10a424c95848a8910ea2b48e97771c19260864a4a4642f15324a1d4958ad23a15f1ba999652a62948e9af1255a5c7125454282495332fe1d45696523a54dbf10960cc99772b6038b5ac63a424a464b08b91195c4e38bf0b51ba4bc5fb062fecd8d2a2a9998712528a4241d8d591e266449311332e44bd9329eb595909d032a665155516765c419411d261c478b94b42846492d0e25e47493111e274071671d753cc4a5228252d2b2a60e659c4cd4128a54c52d2b3264a44cd4f1554bc6b10912b5055f0568912b24f4a09154cc2fe9da523747497911e584a292b2be61c0395356c0e925acb8b571ce59a70865aca795b25e3248c98313a4c447ac647507)))))))
(br 153
(k 8 32 0x44864a623045695b2aa57442896a0e474688b90b523ca083e8c934e20c324c1374374abab228e9286aa324bc39e838de182b986098112d2e48aa1221a1648383025a90a27458b3a4bc179551324ec848c905667c5c861086992278870de5f823c4888d16a4bd0730e13cab92b26a5048e8c93342fc6e8484c19aa1e4bf9750ea624aa96928a4d4a492f2b2544a089794b1aa5052923225e9688519a6483553124426286975474959630c91570855841c45516a609190be2e4368891574ac3a8aba2a22a0f66489e25a528ad42422a5ec6684523eb0860989434b184c4d566c8311d1313252512f09e674989a72b20ccc389115a264c194f2c615524abf8b9142274ca99733a4acc49652b256c4c98752c52d4713b1bc4988f41c73)
(k 6 25 0xae1f4665191824944484e92d2d4424bf096896ad84ea424d4305290571ac8f817e9893b1124d4948992ea594bb9512d24442790917215c6084183ea389123e8683042648d1628695b25a624b294132456cdd)))))))
(br 87
(br 73
(k 8 26 0x19a939672a24749092501629c419292ae2be8782b44c867222334a2b4e2e45a92d26a43441d0f54c354bf1074f458420c9390f07e2f44785f28a4b45fa0e57c90b1e06714e53c93866906c791510f2fc7b10721a4446491d2e62369e90f15357c17aa98c949490b7e21e2a64845e94545457035651484aaa8396354cbd95b2ae46c46d5f0ae1928685aa5a23649cab95f0be3348e93d465312661d23545688f0be17e3d83d8ce1575bc8499208143cae88311e59ccd8bd41c57c3243f1843240790d21e2e4a91091d26685c9311ca244568a917a434574ec5bcb1858cadb4e54c9688c951524b386b01e494282ada1e07e988adbae13256dbf15b6ec17c4c5a715a59c49d492ba504a99bf13a43d9b0ad5140fd3b41cbd86a91115c19d5f0454d569d0d48c26441cbd1d26e8d1)
(br 145
(k 8 25 0x41c58c3945706e47caf947142324c396714e1dc4b96115a0a715c468810e649d0f0ce21e69c394938b14f4b391124a4c4cd94128a22c18f56cb78bd2a22652d1271729e89ead615aa29250e54c56310f4ec0fd4b15319b4a42f54551c24e29c3f2a64747290f01e25c6b41c2223393b2960ce6a8a5a4a4850d18c0b88385618209722a608a3894acea5851d250fc51c731728785a4b591f30e54ca79672322a45686714e1e48a8c9494d50d527453c6090f48404551d8f1522748f95d0ce25cb38d12a25e44c92125a53c1f87917229d110bd145434d390f1692ca5c4bf91951d270a499b49c27a6497956c4e9412760ea2aa1fa1e494a3896a9609d1aa93896af24942b4732762c4a3a8a0a1354e541c7b)
(br 175
(k 7 32 0x10f12e1dc4e86a0fc8c91d0b23343a56512220ca28e512a2d4538a390f28a4f49695726625c398a719c94811e4b8dd3a4419292ca5e819a968b53a4991a21d21ba6095a2fc264c921a22a3a4b10cd4942651111935455c75)
(br 61
(br 106
(k 7 28 0x4cc324bf21a5053b2ba5e4a28572961dc284e50928d2a1a69cbf94f1925f9410ce60852d3314e4e91101cca399269c46d8527a494c99692ae6341786b0fe5bc88a7629d190c956c52d2104e8e94ec46498971324888c14b45c95324e454c3973)
(k 8 28 0x10f1224349293122a304508e502b8e904e07e1984f22a469872e622243c9711443c9910f1e443cb113b13208d114c137e2c4669530bc19a2045489717a15d0f21a4c4749112964e833418f4ed0f2750726252c2e45722a8c852c3a90d234dd0dd3442964d4aaa76434a28a598261cb98571071dc4b833a4a49cc9083a7606524a4749a877142998a721a649150648e54ecc108d863c374cca5a0e0bc7496f0ee25c8a99a182938589a247c8312922251444460a5a52c2e5091ca2c49a91523a20e9285eca5a0e4cc8a864a4a4d43505521e4249a91526441c928c11ca515310c153c2969d8751ca43cb498317a4550d0a754c9397e14b0aaa964e95d21e3044c883aea23c2b8b921a47c9a96f1553a48e91113149441c84a8a2f25249e9611a241c5091d15a4943289d17a72a76504304dd24e455470bf1924648795b2821d2668d11ba45521))
(k 8 29 0x21e2f48a92928a2d45898f0e93742f67493b31eab814cdd09c3340ee74ae68d828e668a72b6454e90fc162878271063945089123a19d0715a11a11a284e90e92c45a91925a5c85e92d4449288a9313542826a8bd2040da5084d52d2346a86504e2c46e89696a4849883f2642b4c90ad52c68825c3e88d29e5c43384b9029688328e2368793d2661547294b13519b4b49994145463c6e9472a62047294b4a41cc8a8b51ca49ca5a420b64c8469922a2868434571d25891124a354c103f1332b42b8ea0fa3044e8839922f4bf)))))
(br 106
(k 8 35 0x5244ec9597b2c6594ad95d1314b4ba94f14e585232ae162ac919282246948511320fc49c6f0930c655d5f1234848a82e47b2be998395333065ac6489907e2745a8b12fe0c6af98729e58c5392722a3385549191d2423253b4344355313316c41c282838c949c6091514e4752f03344f24620c8c9454ec4c86f10a12cb192713a2d42d8a722a24697a8e2764b4a58830e52d4289292e21caa392b2a61d49092f14b4345ca2206f0b119d2307e29cab91617b2be8695b2224eca292d14e4848a84590d52c2b89323a20c87)
(br 96
(k 8 19 0x49453977097234999272224bc1424c43983f48c2c89710f14e164494b108d3953b0b14449784352f49c7b12510a514939091ca4549793341c18c5090f2ee4bc9993a08d5849391120e1fc398a11ca5a86489494b21a50892a6621e58853a6221e4b821a879624182850f2d458459086a8e939110674bc870948f6164a590f2561331ec878e50fe22d3b2be2745aaae19248ce108d24e0f6878691023742853513a1542ae4686a2d421e49d474342343d0b2394b9)
(br 131
(k 8 30 0x1291ec9988d16258c2d99d1162f25549687f17a514588e548c264870b12745e443a220875e48504e87e9385e8b124c20448c498c9266aa92919a2343c8850bd1262346e93a22429c7310f26645819d2921c7109d0ce374428732d443c729152e42464991928e15724d3322a54c588334710f21fc5a9150cd0fe4547b1622e40e24ec438fe2745a94124d0f10f0ca4c87293b03e1cca08b10de4589489d2d64ac9293328293817948d2516a879330fe3948494522a42942031a8a3625c9ca424ab92922a4cc1cc670f632458d2717a2464444eaa62664ca6214224e494bb96b26254cb18938ea57c439922f4498498fe2c44591d1324aca3a5e0a218c50816499a7612c4487516a2743f95b22269c0fe3890e494508855fcc19872c65bcaf9270fa1554cd2f0b62f23945c9310b621c4495f16a58c4e97a54c2963253b48c97)
(k 7 20 0xaa82341ecb112324ce510e12e8489919b2b625c7283dad69385891624ea992b1094bd111920ceb1844a662848783940f672a224c4bd1c21ca1c42d92b2a622c9089d2c421c428ce14743c9587f1ca484a296924e454a10792464ac9393d26a16cab88925a4848893127621e998988b122c9913b24658c3692114221c8a88b266378869154bd25))))))))
(br 111
(k 8 35 0x16221435cbd4ec2d87d0af254749022b42b4508572fc17a5f96e14e3583a466ac249c97857a66b58508bd0508f65f8e906b14a2a4568cd35c1c429cad0ad2bc488398592842156b07b15c588a913b11240992a280b20bf62c50d231cc2b8a095e568891021acbca8a33474911064a5e4d4839250ba1b4668670f615c9d94215a2dc3791535c9883e8754b42dc911322948c8a90a72c435d0f12a4585b8494b10e24649687511a444164a121e12e5b9312762a4488649ae4596f2a626645c7b07b2bc25c6b106294494bd1d217e284952742dc458851021f40f65f91d2c44883eab24441ec9d132524284a914a0c948c5b94323a5789192f16e1d43c86f11235848844a3a2953107b20c2fc3d92f276294548871624a9aa0d72f4a98ad02bd250894b4cf9ab2fe5dc399352b64ccaba7645cc90cd43c508830de479264aca58b9)
(br 73
(br 103
(br 141
(br 45
(k 7 32 0x41ca9142204308912c24a4988b2a4e5c848a3223ab79552424d48888387b4249283aa1a1c4728e90a12646882a507212234868a11d23946884f3022442347b2b42d4538911a21f4569412f42d45690a0c216a5492124a15249d0d10214e9886b1076042a47109092b24e4793a15a428a08fa15a508e11226482e5412aa24441d091d22325689917a16abe8d121a4951508ea0e20e5c89d2766e82e5090ea2241274ac3a847424b523a274cd)
(br 57
(k 8 28 0x16e554a085b96a4c4748b925e53c3c93d0b714e4bc3ca3234429c9514a4b46e89913a30e4387f0ee41c93821a5a977336b998110a5c4b181f1a213c468b713a2de6e8a515523a2dc6e9193365c49795219c0ecaa91d1321e42123b8871ba41c869972d42325bae21154752d57c2b4bd24e18741ca792f2ee07c9386b0ce648e50cc16311929d6f16eaf93d1a241c3b93331e5fc9794f05a9922e4e399b11e5bcd78a716f69c3d8ce1922787f24e16e2e441d1d24e244688a75cc141474a91322749485c96e1dc4892f26a2f488847a123a46885e8a93740ec2586b16e374870b729d870bd3944702c96a276212a09212b4968a09870ba264999352b24c4909114742785a8f215a4287b3023944883c8e52f42a42b42f41b21c0f6a0a0e29c3c88912218741c465092d415a548766486883da0e06c8d1073746f053a122dccd)
(br 94
(k 4 11 0x688b91fc54cdd0c257c548850b5504668c9)
(br 100
(k 5 24 0xc390714149ca997711a224508410f20ec3585f1bc21c472561ec0f886a121f44883494e2125b8cd)
(br 51
(k 8 25 0xc6a3a5546e935242444928aa96e4640f82d5554243745b922c382399a29ccb92b1ca21c568b18a72565fc9f9832a649c9d89f89911e2749d99715227612250a0e07b2849491149c14f41cb95fd9b18124e56daf0b52fe4fc5381b2121ec708a512256816ac39af34e4ec1b37429c851093346f0514b52a43c888a5a21a8a98108aa0e6949893524a484d39b70b561c889815045052906b23423c83a321ba61cb59335bc0be5b83e29c13c34a12384488538a90568de21d070ea0ea23ce396f1021a4db91910e15854b2e14e358228ee2dc21a508870ba234b788a94e2547908696a2dc6e8910f2178194791c42dc8393a5c8479413355f)
(k 7 23 0x1190869092d4a088d11e08a5bc388ee1872d43b0873741525c8dd2e2464728910c21712e4d50e20de56a0e2322b44f1072144641324790710a5a8d10b52b496a4e15513a238950962b47b1fc21d5f07f1724fc84838a2a6dcc08911ba5bc428561ca11c9991d1220bc15871242214af83e29c668b7))))))
(br 147
(k 8 25 0xc911127a60cbb97b02fd2941c91897129324338e64fc989172664d46b8325232e65dc488b2a120f65f9631ae4d46893112d25c88a5e16a1022462d4a126297a1aad8e917b17b4b54310d20e2466b8831ac3a450a8221a3a47f24a17a2146a8a919a2e42744b9512863555b07b266464528bd1d284856a8258c2d4aa8413562544684f14e2a4c38508da2646b0164870d22945c94108658c3d8ce5cc5fa0e2f619c6690d1323f8274970ce0ce5a906b58b585c85ca0e1fca2a8213141d5319245d2b)
(k 8 32 0x2b4494bd0bd4446a8a70ce0509aa9596a17a1ae9da1a3a41fcb925e06ed4126a66c528912d21728ca5e5ec8aa7e2144c92d2de5544bc8f2ea3a50913b0b62fd0712517e554afad62f624a9fb0e2224948b96b20e355630284872d46b87d1224944284ca7e2543d8a71723588499a25e41cc90928870f2234348a525c5f98722e3345a8b92125ec9588f1aa25a839434cc4345092507620c4888707b2e44246b2423a4969872f61728896e056a122565f8a52322dc919554bcc391d1d24b49097b25251435ab60505553166bd070952b69790d1ae28241d430c94953305ca765289d95b2a658cbd107374918908b52a648c9691124a4743c89d27658c3b92f0965f8cd07b4543f84344098724a978771d2444970d629c73)))
(br 107
(br 104
(k 5 18 0x4fc8c91d2521cc4592119a4b45795b25e4545e94116b49c998b7)
(br 91
(k 8 23 0x12d26a11a5c92908d4541e52543c4a44ea4215326a87ac65141cd7309d4cc9884c49d13543c64a124442a48492513f1122350f2224550d13f0af9413364bc588b94cc472e66e8b984fc86916374324732d656d5f0a92822b4588af1724cc4e9352864a50f07c27e8a93109d22a8488f22225a6e8989925cc43c7310f4cd191290dd1cc1cc7b2844ec878878f64182d23d93524a5dc94a1e4c4848a922a4bcaf81f2c66ac9983250d22c4fd190af9166e88c8af9ba2858b0af20c43)
(k 8 26 0x25c15a4b97a6ac8a84b8af9922d8648f22a64bca090912a2748b8a51ba42864a862b65484b97258c24a398a922a2c49f8671724780b125c938a914a58c4793f54d2543c1324a49713a294448b90ce24e2e55b21e358514e521e246a1a760929ca106939612869193d2425048c9094440651ed251fc12e978990da2248a9311ba4b452917286444879161520e65387f17222ccd0973a443464864925172454869291621ac45a1e4b48c89199a4248b84a445a5a484a29d257848d0f0f655c9f94513f4bc45892a7623c5c92722245c55ce91ba958978b495a254668a10be224529152324b4a08b922e23ca18dd25643d33)))
(br 95
(br 149
(br 147
(k 4 12 0x56a4aa091717a264ab82b19a424bf935)
(br 151
(k 5 18 0x26216a5d48a8cd1151f49aa122642e4a11924a41f4d52a62caa08aea8a37491955)
(br 181
(k 6 14 0x1ca19a15a5ca1e2aea2894a464d48e92108509da1eab95f22e48c41d6f10f3347d1775ec276504395451aa2c4668fa485250b94c4282425074cc42511)
(k 8 27 0x2dc16e16e214ce916524a2a12ab97b1422ae398d512948ca98dd13f16c55d6313f5fc4943f0bba223f8cd22a097584a88a711263c334d504e8bba5225c2da76ad94909f96ea096f0ab96ea99350a748c2dcaba2a17548c3f1771231ec284b722a2469fa4a878888a292e4543fb1627e15522c3f91d2521cc4c95312eab97f1ba504919154c445d3305b89912a3545950928aae85c8a116a308a28e62aedb89faaa12eb195312d3941724b89916e3546e929282425a516348c2ba459db35661cbf8972ae4fcb1850897132968bc9aa54c92a1e24a2a8ab872aa616caf93f292b7857c39a6242887a2a129142398a8ab65144a4b7aae246b18b11324442a2948b6424af8a2a7e252424a296e21e8a85c89d2a68b8fa2a25149e9592ae2c46a92522a4fcb799b2822625c9554cd07))))
(br 157
(br 102
(k 5 22 0x29c448b726a5249492324a16e4b8990a14844e85b2a20da579452664c44591725e16e55509)
(br 192
(k 8 26 0x2dd970c912921abf89eaaa4d48c897a12998569556ac4a58d13313f324aa911286cd8375335ec4fda7155192538458735dc66dd305692e2585fd072124184242229fa1a464918dd2b46aa4231a48cb49072aaa28999250ad4fc4347528620c2395113321c84ade12e424aa8fe0d54cc569732b654ca28d127a5bca49512d24948c94125e50caaa3a0e615a4285e53d484b6949050cd54856113f1593550d10d4cc848849721aa4fc998972129a80b5072ae4245790d4a50f10945c51457d212c21aa988970d54945ed3f0ad26249507030916ab8879c22e4e5)
(br 174
(k 8 30 0x29c0a12f26a88543cc58425552b425ab08b625aaf9453564cd072424c4868555334bc55d7b09d5bc4b51110923a1aa878750be9f8e115527e57c8682b9331ba444d597b10f0ac63c8b10957d572bc41c8490623a4cc63d0f29e21ebb97b2de4348708397b4a4869092221c290ad623a11d63ca48b12b253c869352428799b2be4bc41a8620e2524b43484f13a4d49f8b110e8791128a43443d213565ec2f8bb85d47543c43d072224b8ab90f4244196e2128b82b44b28643417c8312d25c9f898825a5a8389890a384e5)
(k 7 22 0x4e85b8d51cce48970b712e458ab8f24945bcaf22e12e83825ca49294749090d2f63749893554455d550ab92e8886ea8a10f29c5545c9452a64d4bd91116a37497106968224708bd1722b4508af16a5ec4e885336b784b51125c4350f15741ce5096ad214ead95f0975dc63d070e549457d4522e3745b087ade8492f17f15a5145c90d23a284aa88315e4bc28a4bca796f2be2e5a515f55c8b90d23a4b90f08516e6a8aa9ba9984cc7b2123953f))))
(br 87
(k 8 29 0x2a61aa45849cc797b262246d3ab65bc4594f27e1fc2b8972663d827a938472a25849a93156c9994f27e21c4c95328615d7f05e887132ad99714e62ca793f0b61582646aaf21d88eaae16222c8891d43448d2511d45c848459ca1aaaf88b9060a722c584a08a4b160bdaa6d2aaa282c79331ecab95f10d45c434848dd0b69082229198f1923d90f2665048e8ae90f48445d6108b4d4848dd08b24e8aa861535543b2b439454488872a0e3347b29e55c4382f63d9291a24649aaa648d270e562c45c87af248443c9193258c325330c942448d5f1534c56b)
(br 63
(k 6 17 0x3d821eab8ae395531322ee3b822d3f21c21e2b4908f661c839091ca21c9708495a8b848ca9a7e5a845a3a27421ebd90915145cbc8e516a27443a4e20eb1883)
(br 171
(k 7 28 0xf625a424bb91525e4845b9253560f6bd96b1924b8cd03a92e4345e98f2d24fd0f16a274b1858cb734a12cd38849922829683f0de63c909771325bc6691518d21a5552f0b72ee4454316b4946a8968990de5dcb593f2aa425071091babd90f22c1094bd3f20e45c454732fe21a8e9432de25e99abe08a8971ec9683a9aa06c25c3b07b12c4c9691295acd590743c8e96354c1ec889152824b4929451aa54c8790713a554b1a4e1c245ce5)
(br 69
(k 8 24 0x26433e999512124849288bad65689f9925dc21a9fabe3542e44b09904ba664343994318b6e41449f96a5697b02050925c538733245558725a978928ad93f22e264b71aa5ac4f028a8a8514a889941d2f62d3f15f67c2787324260cc797724a5ac8ba3a28669c8a9251295ed0f09493d1a750d0f17167c2752d32e264c58929632fe4b57b192354a286aa42316af91725e9185b99a10743c929312124ccac8d5252b7815a30a8a5449690f2ba25cb09072667289193f25e2dc48d5512f47511)
(k 8 33 0x13f28649c8783545b13a4fc96813a9797f4fc9728a4249092322e04b9294bc588b666c43897aee20e209832d61b44c8d536e5ecb18a4a124d4b882b09e12f2b5172fe43c91a4ead815a5649498741c9394f05614c2b9bb21a5c49722e63cc196f09e5ecaf943056a5e3748a93121a554bd88d1ca3996b2fe20c8e90f24a3553316e12a17a212544ad1ca56c49527087a865ac9895b484395791a215a64829c7341c851074fc5c8398b7284172a997b29e1bc2b83c96e0fc9f9331021dc3486d14e2c4d513224e14e3999a17b395111274bc232454ad1093249f884a1a5bc9097b1554441f491a4a2125ac9f97b5c48e83e9ca3860e64a57b43c24aa99c21022e4cd25c7b)))))))
(br 87
(br 141
(k 8 25 0x8c8848848e62445885127e63cc914a2ae30aa62122c4a096141c3548736e15532408f5bc4c99217d5f0c92d455436ad2212a0857061232838b1141073464bd14a1925bcd54ec2d44a4c917a252444325091534654110e938b08a08b10ae6495f2a42825a8a72d621cab8572be4d4868aaa128a82a42a4ad3246a85ea2a11a5c8b52225b83d8b099217c528b72c64748a99a04aa0e2e43c95731a4d48895f16a4c53b15f3352d0a914e0e612a5485699223d0726a11e2766493d1724949aa7e26aaf8568be26a15a5c96524a1925e8e922407b15d3f24211c3a8d511e2dc4d49d92d2524f5b732e2542f96b1d26689f8a716e5a82aec289d32e6694a59d0f0b134441c57c064309a25b96313a15c4753310e14c41d6f13f20e1ec5caae2ce2b48b02796e1ec7496f07c5cc838bd16c2e4b50bd1ccdd)
(br 157
(k 8 27 0x2b50728656c529972ae2c453a1e4c4448988e621e434970878751225ea5a15a20c86a4610f2b48d10d10727e5688912e5a88490d5bc55ce90878749065e92a27e25a23a9fa0e1aa1515745a92941c21c9743c25caaa322ba41c2d4972beab896846a1e5484b8b52463596f0872128888787b23a749722de25441c1e4b710716e3d82895a21c234970512d48896f1ca21e7497216a908b122c123354ba9971322d4418a50a929c4aa1e2ae7496712e45c9299a11e10e1f44c9170760b743c475072b45893560435820c7b4344fd2305688f2be4fd0f29c0c22c4d522e4b4b48e528a2dc591074c42868688f21255d6f1330e555c9092d22448483a4a16e03c1395f1214949a8b110e4b89f9311aa48c4b917334c90549223949a92123a68854d2d11a5045890d10d2e4dd)
(br 175
(k 8 30 0x22d0f56cc586d29e2942d88791e4fc3389524654c2d4568791d258c928879165388890e2d6ab85b8ad21a8b843cb91d24449715b1d25e85b853a464fc4b917212648830b93740db96e4455b2d653c8b972494749230be0d65389908b2b456ca796b25c116569921ba5e88302c2b64cc3694f2324fc528953546688924a16ec59172ae0b6848831ba3a41b0b90b75ac21288ab614e6484aa4a16e6a8e90b7ab6478831ba15810f2e4b750cb7845a7e16c50ce917a53ca99331ba20c3b05b91620c5388f29e4cc8b88bad644427e5ba120b6a98dd1d2bd86e95b344212a990f27e0ec43820d332dc6e9633165ed9b)
(br 110
(k 4 11 0x2e6568912462645a831e99aae8e899a862f4418e9)
(br 104
(k 4 12 0x2da324cc728992c24b4a197b0b71ac8e935)
(br 91
(k 7 25 0x7d112ad8a195a55d0f2ce70cd598b12e0acb18a19162b6a79111d243415a4ba2e4c42523d93d11923a9994521a424c591122e28696841d33316434b39112aa4b59b2625c8471170d641883a7e1532520a917aa991e4350f2124c45a92126613343d6b13345d7b)
(br 67
(k 5 14 0xe61725a856992ad85c8e922c22c869212622c4950bd464478348b949c16d330b91923a4970b53549f883)
(br 102
(k 5 12 0x12d3a45c4938e90b948c54d5b04129c23d2118317a58a1e62c45917)
(br 106
(k 8 21 0x29cc92b62d4c588b0dfab6244ab8672f629c2f85a9d223c2b87e1163240fc2ba1e5c45c9111225688792a07e43c908571d217c5a83a8b965454c8f10725461c3b08b2b6b88bd83cab6b991a08b48d830c90b92d46b02b8a7162264ad8f62d416d0713f0ecb18950d64ccc198b66c13d16112a9188b41d5b11e5ec3245486b1625745a88b29c56d4f2ae4cc3a5270aec78949061291eca789d2ba514909572f658c3588b1921670751ecb916a58c4594f0be1ac1e45715323c43c952aec78359064cd6b)
(k 7 22 0x25c29cc9041af606717b29d2326255c84847a0e6486492e44420d1704797a589331ec4a811123a4d499bb62d8f615a4657b25a5c84790f1925a856891009d0954c879612625149a890a1a21a8b86b12e6485e96217345c5682721e5a95712a1612b421e2c48d2224cc7b08d11c4b48f07645c4b9350d60b65a9572e55b0ad0b948cb193327e1744c92521e4589188a9234948888d0ad2e42e51712a1723588ca122b8b789721e49ce9))))))))))
(br 135
(br 75
(k 5 14 0x4ec94aae2f4b92420fa648b524a15a2d41ec7522a5088307d3349a8e9)
(br 94
(k 5 15 0x46c308e92524ac3d854992a089921a27421cad0891c448883)
(br 100
(k 7 19 0x2f21512d43892513a4d47321210c3c81449085a8d51b4a70ea2343d8a91624a44e99a2442447d08f0da2442745691d26a5c4358892824844887b13c8506d1128682d5810b221c368ad99a2146706a93525a399092ea1143087d0ea494a10ad0b21ac5889913a4a4b597721221c5487d07d1ec8b)
(k 8 28 0x8d0b14549288f10e3543a8850590592e4a9073122218354a910a2c5070c61727481e4328f64e89902c4912e4ad02187b21a6a92924a4d410c869294544c86a8f20f21a83d8ca0e641c7107b4840d68e8191321dc1d8b108a174548672364384384306b455690a91d21ac2492921a1c42e8359aa4848d0a906b454ae88d2242444395a14441c5c89121a19c2892124a4d44383d8d64e89fa122423e9420a746421ca115b56456883a3619a3386929226446d211d25445890d2121444e96a01a94e264868612249487b04799a3289d122284244590fa3a46d01e5151525c9510c248441c5c8a71cc3e88e9d221c26a4ac849192e4b11322244e86d10a2d48b0a111245483))))
(br 65
(k 4 11 0x1246e8871291d2374649532225ec9711e434324d5)
(br 75
(k 7 22 0x172172ab8870be1cc9d8910b9424b58a116a058cb94fd2d157424948b52f695884929324928e916522a4a442925232688a2929212888aaa1a2120fa3749888708b4ec5886b2d64244284ea320faaaa0e256ab856557474868b5057212434c908699292a6615a15a849152224646ea4216a4fccd)
(k 8 26 0x25a9f8852a64a44e9872421645485f0da354478d11120d3a7e45a0e4688497b2c6474959422328882620b956d3357c4e9164649d92d17a5cc4cd2b35e6e897b364341166a93f17a5a8838838a1604488a933655c33822d5b4346693f14e6480f88c88e17250969067244324ad08922a4589f827812ca113a214478b911c9fb0e5ac9d99b41c1cc2842844e8c911cb5b0e2145899b47404e91a27a0e0afa8214225219b0e58c9d93341c0f92f1cc669570a94fd730731a5424504cd2d44a48e92d2aa2621725695508e88f57ca9336465151752642a4bd16a15a5cc8a8bd16a21c4790a274dd0a905a43c88b06d1aa53833152c08e62b49f93d2aa64a1a4451b))))))))
(br 149
(k 8 37 0x2aea98774b49093f52c52cd70f61534b44598f29e4bcdf8910aea28a511e504568b1097284c19470fe20425ccf0a29771ae33c45a5a2d49f8f20bd4b5730a996e23c6791a2ae35c9794f28e504c7aaa57c284b906b92e938d52521722f4568a516249c67ade15260c5e99719e6e825a4d4bd93f25cb719e8a82dc5294b0ee9f9073162343995328e45c409291aa254588ad2de49c508dd20c1124b8d71ba2545084f15216c488ad24223c468671622c24592922a2d46aa321728d923)
(br 65
(br 95
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 69
(k 6 28 0x6b96a46c7096f23e16a6688d0fe29c7286086e9ae2a4710b747435c6f0b71142dc2f22e15e408484b53542bc5b0c12b44648787f2be5e4548a10b65bc4091b3445889d2c64cca3923)
(br 153
(k 1 0 0x0)
(br 165
(k 8 31 0x1c43f85283d97a4b88d07b09716c6e95e7485789d41c2f4a903a4a724a51c728d72123744a88d37663c4c83f286678af4a42bc9195a09d3a4849291ba284468812fe4fc3d90715a2bc4501ece9336214b787f122264469822c42f0731ba5b82f5272864f4b791f26a48c948d143c0b714e7499e0b6578b1222908878e10a52bc4689d16248c3788119e5a82f45395e374488a111a3844c87b16e34483a3603d88143c8392d03b2f4258b51321ace907105e5b896a8a15c8f85a99e46c3792316229ccd21a0a751c948732362a4bb9312461bc2b8851322444a8891622b48b9aa22eb1887)
(k 7 23 0x2364fc508284af3048b8579ba51c6a89d8a39aa4346e93d26241c608730de5a85793f0de3f92305391b20e21cbd1aa5bc8a86f2468785b89616e688538d616e08f15e41c9ea1e4953b2365bc8c92316266854c4c93d20e2b4688bd1ecb587327657c9713f33ca788d83fa7e594a986f14e5dc878578a994a2a4888b10cf2f446d192ee5ac7b28e2a66886b2464348b94f49c33d63))))))
(br 71
(br 153
(k 1 0 0x0)
(br 96
(k 1 1 0x121)
(br 100
(k 2 2 0x49cd7)
(br 110
(k 1 1 0x119)
(br 107
(k 6 21 0x4b45e8508e12ae5cc731024842768d9092742f49914a1165495f0d60569c22bc7b116334af92e4344389d96207333c7483988b28a3948d94e1acaf91523a25a88898a1a21c579092e422e4596a1165b90f)
(k 8 30 0x12733c2f4af0af19e5cc4550f28655caf8e615e2dd7b0a114743c8393d23266857a2e15b16e1fc458f6254b896323a1192bc8392f23a55c7309619c3a8911ca2945ca5a17ab585c9620871cc9f9311624749784b0de33cb508a8cd2de3d84716a49c2b8cf0de2c44491909657cb59aa0b622cc18530ee4f44492f19e28e2e47b15a464588bd08b2d48b95f2d63182d92d2d207683824257a1e514379772f64b47b2de33c339670b722c8d9172ae9d8242b08cf2d6284b717a46c2b92f10e1dce69a923259c839172ae19c3f9270b64f45895f15e3582b633c908711163d95f2322dc1ec4b3a449c8a9451622d48890d212474b188b4bc83856cb719e3596b27655c9704595e2749f8d523621c9786f11b27e678678e24842dc4592712c1586b0b6334a7))))))
(br 141
(k 7 32 0x17a0d72d221c570468ae304b495b1aa2b6ab87912a968a52ce29c588b905743c1391908c8f65e89390f2d4116df9191aa2e42d95b1ae24ec786710e1f95e1192f57716e17a52cdd0a72323346a84b4a115a4644a8d53364ec3197714a29c570ce374839530862f42585b10eaf853a5e0b50f65dc6e90f0b62c4669ae3786b1a20f62545a87f11a678c9)
(br 106
(k 7 25 0x52c838a5284a29270a6454284a59270ee318b90cd1f44b4a094e23a23a5c82ca5218c5a85f29649c22d2d24a1b41eca50b529d0f11557c9889692a15a4551902e47b10e2742c86343c968b50da2441ecad12a22e4591927e4c45b1152c4af1121ac9186f)
(br 53
(k 8 39 0x17a5a88d14a7487d027e3755725c8b2b61ba4c4929770991ba2748b15756ca7a9613a3796e1a25085e92a12eaa822cd729c2ae304b590912a50c2dcd12f656c8b92f14248c668b527e458ee20435cb91621ec1cd2703a4b925c608a131e4843b8b516e67825a3048c8b507e57c8b96b0c655491a964589510233cbd9271422e425cbd13c2f42e4608f63f8ab848c6092e1725b93f17a3454b24a4bd1504589693a4a4b741c49c5b0a709d1ae22e458b92222c48492e41c6706094e4883a86b92e438a29230fe1cc6e8a119e29c5ca3a39409d2e42e53b1651162a4608792864b4d11121a29293f2dc2dc630b71bc5887f0f64d44092343c1ed0d099324998af)
(br 103
(k 6 26 0x1723d82754b053a96b791f25e2e40da5089f8c124e969193162447289295a264a28a921a3747b1254ec1d85697e4742525f8a8972998938bd334971922d4b58b7)
(br 69
(k 8 34 0xaf2b4648d727e2d447cb71291294546b8e114e22a5896526a374a39172622249e92317e394969192e44d5090e14940c930656c3f8a92861bc369170ae2845ca7648c7b43425d3304688688521c448c10ad56c5a9c22dcbb8b121258c9892322a978484bf4444b42e50f296838728a70ea2d45c911147304a091d0ae35c488dd22a41c3048d1624084bd4723e25c3f8e50ea17e154ad12a5bc2b8d70d21cc5a8b122a3048491d1222bc949320e659c8493120e454a193b25e1fc3787b10e5bc9f891152204918b91baa281728a9632a252c909172de1fca29112124949892f2463748c9d225450889102222514d72942dc504af27a0a135c204891224956120e51c2bd6f0e21f44a909172464918c916229c5f9333342dc5389115a15c3d91129241c8694516243c8491d1292225248c9452624b4b924a4d4a392f13f334918e52663249d0972964fcb78791522844089d162334d1)
(br 91
(k 4 10 0x4b24a2250f0365144e8a595e47c41c87)
(br 83
(k 6 24 0xbd054cbf25a708671272bc9f88714223452cb913247424a294e943c49c729821722bcb120e24e35c87a1a1551322544292112e748ad1824e8608d721e649451a23347b)
(br 100
(k 1 1 0x10d)
(br 102
(k 6 31 0xa104a51516c9881325090722ea593b0a156c6b9512424c4449351555047b0560f692841c8d25a4a84c8951e4af8d387b25c284a51532d4a288787b2762e4bd2bc2d44b3a40f674a461ae978b1)
(br 104
(k 1 1 0x7b)
(br 82
(k 5 20 0x204d725c4e8910fe58c439452824b45c8b113241c878509822246e8b5)
(br 107
(k 6 22 0x1722bc2de5e8b62446e852c972d448d1508d58cab92112d4fc318a11c21724396b1214ec4287490922e4ec9e93528a4749091128655c3c90d1ba494b113b2649990f)
(k 8 35 0x234508b625c2e44384cd2924a4fc8880cd33434908c109e1e42fc9988526a2c48d2a6454ad21241c11a578a920e55cbb96b21a594928852460b13049723e4cc9aa1e3942851d0b9142a38548e5204266394609072124542f8710fe1e48795a5e9451ba3d825caf0f22043190d25e3943387110a234588c39292966148b957282464549110e65dc2c5692b617e449151ba1e42f95a28424e4ccbf31e5e4b182f16212cb920e4a85e8509251ec9d02548d16cb514b1ba4882fc569212665ec398911621c4608f63745a92913a4c83a42d87912243cba9a72fe1c41ec4890f2be60c4e9820fca186710a444ab9072f625c8d0b2a965149093523a3945488515a254b12de47c1ecbd09614f2a651c4e85b21e2e4a58f691894ab64bc9985f9325ac5a87f1dc4bc6f)))))))))))))))))))))))
(br 141
(br 111
(k 1 0 0x0)
(br 89
(br 135
(br 100
(br 134
(br 132
(k 7 19 0x11709aaa65dc6b8b506b45c9b8e64fc1ac3987a16a4fc5891f26a4384aa4224c1224998116f21c1eca98e62784c86b2a61544986527eb484393d182644b092118456450d350c7484d384a90e2f4d28908fa63c4d49f0875bd650c0aca2d4ba8a12d222eaca3a0ea2c4b7)
(k 8 23 0x13908b1224fcb70fe4cc4e4b2a762be4ed790b14945653507d54c5a9230584654ec4a85a8954f49c8438ea4cc4f92509ea765853511d48c9b15914256c40a2e09a23c588e516e45c9f8d524a548508815a429a9089c8ea2429e89096a54c9296912245c9a89a8d52ae4dc8b83db1e174af8b52b66b4c497713554d5912327c4e4a99352d245c245591428e95e1350c725441c37aae4dc558a716e1746a81b88f1aa438caa7e2c53b13e8c89089da7269c8e89fa4663cc89710de0ea2ac0f69c96f0c2342328af07b1d49191d1529d8908752724393360448dad13d12a1bc8e91f2c656c9f8a92724cc5a9350e2244c78ab65c4e5690439211629d8a916a8c88ea2e2424f4549352dcd7))
(br 140
(br 114
(k 1 0 0x0)
(br 157
(k 8 24 0x38a2dea58594b0a6a2e647aa618e69ccb90767cc58a68a6aa6c88a9a521ae908a9a3e2a6a79371812ea4842e8b115a19a1ec1fc631620f6a68912545ccba8bd102114588651223685d5534d4534bb8538930fe47d632e24cca8b2e20e5a89088f0bd65c998632e2302e08a959418e65d752ac5d529056b022c4a68a71524a4a88458da2d4d709a926354af4f404f2558111e1945a91f1aa2c48714f0894f4296c087d2be53c5799a10a348a90ea2d4568669aa2969c8b0a5227a2e86aa5a0f6438319621621749088723c27a1f5752722d4568d52664a4c591f3424dcaf96150411e4494b1626a4558a92122854d1842c254c329331523d8ad16a2aca88a886b2bc5854b10e29a6a9411752c4535092fa53d3f)
(k 7 14 0x2ea4ccc093933458d4117a41c23e58c54c4792635cd0830b165b89f20ebb85b9972ee32e3091f10e56cd593f126af824aa78b89aa4d44899a94857c1d47b24c6a8a92961746b8ad10e5782a84f4b742452c438952441c5cd36e57cab)))
(br 146
(k 8 20 0x19ab091d2eaa797917a59421d5126a17a1394a4a926a2243895156435a15ea88c65345e9d929e19a475291121394753f4f410ea8885161334bb87517a2ac8f024643933544b4937474a694b29e6c4b0ac63042ee8e8948afb5a66894a462529f8750c299a2c6918c614f3354d15f2ad4114f10e5649e866922382b48a790750457d6115a15a4d94d2c44fc635290c623c27d5909145c9505b99529a4fd5f0af45d2109eade16e1bc8e80754c1ad171530f631c4594e14e0d8bba4614e2182852315a2a44d86f14e3f84c86b2bc8f858d234ccd7)
(br 188
(k 7 30 0x4d403f13c950de0f44f853a9626e4285890e091215171352dc245b70952c26683ea0e848c12465c4a08baa5a1324d4a08b727e54c8eab22bc5448e96a23a6a8255413022146093f15e52c894f4504a10d515a304b894d2824d49d8914e4af8e5)
(br 175
(k 4 9 0x5949a8b512d114729952721a45651f)
(br 139
(k 6 16 0x9a8848d7121264548588fa354668a706906554c588d52664a8848c12f42143681786508227c7d2441949a8452a6354b49711225845a9592253d25a2844f44f4890fa334af)
(br 169
(k 7 24 0x9d8428a684d9264a8c10c72645b8af35a4745aa125c44ed2d1092ac6b52316108f504d68992963045e8af152544ad0c0a8223c729121125853f0104955d4a69952ce5cc9f89113254416ea88c719a389652b26246096115e9aa7a2842145b8991ca3549a8af47c1128e9910ea2f4a094d2964d49d8cd4e41070ad2653b16e4e42e92313e4745dce5040891254d74f46a8af10919a284c68e51aa4cc9691d53d29)
(br 79
(k 4 11 0xcd1234745a89525a9e88f2b2424558e5)
(br 200
(k 7 28 0x534334849a504f1821a48e8b1122584a08452d2564b898f594334d508483508a52c448b128635d3b0c22bcc38cd0374757511d6b45493911d276354b70668d566c488811366b4354b496129a564abaee2eaa08af23a2dd290ba87b32a6b5212ca504c09292c21b4668bd07d424484c11612446a8b10e22045497113320e212388b12722649521423c8e96a9e86ad212841f4e5)
(br 148
(k 5 17 0x13b282534b889109b1c4ac8bbac24a8d515e1aa8ea7a25a508a68ea09195766cbb8f62bc8f9672729a8e5)
(br 145
(k 7 18 0x4ec29d4f4f44fccd122284594ad8b134e63c9da3a0baa429eae2394b482d56113d5d46a9655445954304f53b484c498f07d4e46313b2ca104b089119a5a58509d82e99553c58a4263c72969272a68a893b41c1fc1ecc71aa29e56ca8a3a304604ad14e3024388ea0e12a285ad2724fd411612865dc2761c53d214a58912724b535)
(k 8 27 0x11d08f22454a42244b49392b25c4a08bd29a08e1acb2a1247c224d51ca9e8a118511218555c5854f1615446a85d581504d09954841344795203da7a47c428d50fac088f0d24a83553d0e25897108f8c2ac8a7a7e181594a10caa7aa58254c5ac22148e99a0d74f41166b941104348a713d2bc64c6312616a478a7a865642bc4a86f16e6843e99a1612251f27ea680da6696515652c3f8c107a2bc3089107f26629c7309565c0932557b1f45b841c9517a4d4ab94f30a4284796a9e8b29423028f93f424181594ca975424ac91f15235444ad22ee9ca76090912584a097117a3949aa7a1c45091f67414f2e664c998452a23044ca7a1543a8d52d250d3b15e4d49c95929a4752d))))))))))))
(br 90
(br 106
(k 8 25 0xa9a9e0613351926e41c44816f21cb94648e9592ae54d3b05554123a284cd1561fca89260839029d97726a2ac8e85548726aa08710932bcac86f0ba0e24f8992729e8a89412969185453d45c18cc10ab27a1c44f9172465648e89e89f0e248c8b94f2b2c2a4213b10e4e5212ce56caf93f2da554ac9531122e4a0854a327484f4b38ab10a4389da960d6a98438e248c8b9214442a44753d2b41429d921232242ac85c95623a3189d8b915e498aa95927c2e5530b948d0d)
(k 8 28 0xe95542f417a439361cc0d86b2420fe55a76276528578538561cc49a120d61111d44c8710da125091562744a8430ce1cc4988111e2669c93e10221c144e90c21d2888712723049085d0d6428a909f12d21c282438a127eac84785d44427d1912a22e8489fa962462249d95f1ac2ae29d5532e4fc328e23a4b9071087264b08a1242504569ae1572ce484998a727c9b94f21259423d3d31e1944484515328411e49a762323481995e276bb84fa2e282918b38af26e2428b9d217a48d0712d1c4cd07105588723c2184795e07123ccd0e62745089ea7e294b910d1ac9089190a35c4c8ad4744ec548e92da464869210a54748b9090e62144ec992ca35c8b))
(br 85
(br 92
(k 8 24 0x15917a3547284f4870be1fc37851286564b189f06e29e1cc3db42141244b71b41a14ec6d2a416e36a222b24ecdba5a21a29e1ec538da918a785b94f14e55cd51021c435843ace25a4888f0c127ca98b11d2af89490d25a4f41cc952be8b85544ed3d2a614a5b8da6444a8e94240f6368369166b835c21d5b1ec538b72be06b1ec21cb71d2a089d8fe27657c228b10cc4dc7293e2be1ed930b70ea2544787b1d2a984f53b14a3a4728a992a252aa95f24612a9688fab20be29c588488954ecd75bc21cac8950e62dc589aaba8af8b71ae4ec539350fe2b29b86b08722c2d90d0e614a4d4548d50ba0bc9ca7a071354b10653951d)
(br 96
(k 6 17 0x2849e92115a5bc968990830da21a54cb789f1622b49b18e2de8b85689f1322f850858a1a5bc359223a5092723946a925)
(br 63
(k 4 10 0x2b4152824b42e82b1d24948c883)
(br 99
(k 8 34 0x37e2a50d222504928951021c48c86f11604ec850f4b08810c65d48c95525a1b4ac84d0ca9e842a4a10c458e50ea254a5054a3a9c83589b17c7488e95a29e5883d91d27423235852844a4a2648697526a544949390be4b4aa8428630be588e913a2b51d12a07b2549b244272154909551d28e94e1593942b48514e14e4849d0852723684285f10e1c40d8ad1320bc4f4a766c29d4325a22c2144895b246264589526b816c6f07e2a40715dd3b2826ccb38bb93b54c9195f6ac4ed8f1932a61d4b709e94f2726ec2e89915a68c4188b26e2dd3b31e4885f13b21c35c070d70bc1522dcbf9370ca0bc3893926a4344e89b22210a2e89915a2c53b65c4355b06b354a1a960a524d0906149eaf69d98f24203f54c9bab252ca69872ce56c8496313929c2f845abe3551f)
(k 8 29 0x4444d4a189d848a522b64ec4290e2428e85bb2e4fd770a912213d1f15b25218ccba2e6b82f46aa7aa989ca4609e3589304395a4743a9352aa54c35a122b2af80ad214bd25a354870d61125488106b5842ea6b86d48435c35a3a5543289e9171224fc8893b2be554969092324586ba4a5280b24286a9162f4a52721c4a71d210e1061ecaf9224a821c3d9ae24c7286d0d7474a105388b4749900f63596e16c4888110622d4b12a3949d06b90e1bcb108709d1acd398f08890e1c4288630b61ccbd2a610a8e95925a48c4886f162264af8a926c1228491e22e4f85f)))))
(br 80
(br 102
(k 8 24 0x27d234ccbf9972ae4dc3384655b26617899a761d24951709f1530c63993b27e2bcd597f32e2428b94e3261531ccd522e3a445c6706f133185ab1171044cc43afe0e64289b29415f21cd89aa26c4f8838e62a640839a6613e0f8309172b6b19970c61076acb394d2ee24a228a7a46356af85f2c610ead81f26e29ccb831a2e5786f1ac2322765c9aa136a9a3e16722e13e748c241c6b8a70732c65dc9d86f23e20c9989b20e35d530e91ae17c8f8871aa408539175fc430a50cb8de35c9aa4607c5c89e09f2149d93715f29c4cc9192513e10c6f10e45c5c96214e14ea989d28657c9b9172ee17c19c8712227c93)
(k 8 25 0x13b0a521a8389daee06c4a52312357c2544386b0fa1d4af9530ba2746f07345c41c7107b0875bc930b120e8e84d55907b52c5289f2822c4b70870b7394554952a45bc0deac89183b59c218a08d6a788b13f12a83843b0229ea581fd1d2c421c3f86f16224cb788b15254c1e92d2ce27d19354b915a2642a2869292463549292d22e5bc1aa9484fa12434928ad21cc10588b70a5254b907a1cc319251522b44089935c4748c8810d657c8685b90d4249496712a48c5289f1aa428428a9232494c094b3a42ea6b91d2be4344989d11730521))
(br 65
(br 102
(k 8 24 0x5e884a0e3545041bc5292a0ce54852a0e0de4787d0930591ecbd08f1aa0f61941597717a4e44792a438242549532124d4948855043088f1261945e96e1c42944a92210e4ec429354745d4b14f44dc4393e2c220e47abe163199534b3aa6204c09610b22549c87126a47424c870930d647d7714d0f62f52307327c54d070328952442556110227d2903996e1952149458c3d8378ce1848498f0ea5dc6b90705e8a59224fc3a86113e294998318f61226383354c53c932dc2824990e01b29431c930c72544e84e96215f31c4f0872bc5bc5054f2a624ca70930b70912c4428d60ec2825b8f63384996f1aa65c331531731ec2a4350c26b83d83394e4cd074ec244498488d221c254611aa27cbba520a54ed3746424cb093b1774f4b796732e0bce9)
(br 96
(k 6 21 0x52c8488492145c2bd6d2be1125b81a4568bd10e5b4a8a1a1543a8d54ec2b5590e21322bcac92315a22c7d0852742143f8af2442144f25a13b21d39117494214e9)
(br 99
(k 7 22 0x8c9522724a84aa222040d21549e8652466a8548ce23c8f88b18429c7b0552243e8910c62b42b44589293d2dc9086b14e0fa2764293932e6144fd4f0ea4a4930a92724e81ac3196e448589d20d6274af4742543a8af11622474a1208e9394cc2d8ce274458868c8a724889194e5544f4a91d22541f44ed39252112929532c2554388e912a2a49323e4b4990991ca1232643190a2bc3a83795222c4e84c92a10e8c9770e2494d709d9ae47d4b)
(k 8 37 0x29c931d22dc3897a22491855214578491021261ae4a8c20b124c4f0d727403596e428428f66b8ad1263a4a58bb89e16caa92d11e4c81740ce429621c40d85887a1843187b2dc4798f2ee16e9288915a2549188107b2bc7486b0fe274278932440dc7489d27c19ca90be09917a2042789d15a2549d8af54c9186f1cc19c6b8490fa1d43088f0e615e498951322a44f8e521c10a8489f0d64844e8a595e3a4588a9294242434aa95910e06c1992d2ee18c994744f42a5191122448b13b57c296090a8247c3d94a21c9a9514f4588650ea1c49c8614ec2e8330c627c2d89321a2b4d5))))
(br 102
(br 143
(k 5 18 0x137027c99a821147306610c3585b2dc5889d09f14a428478e220426c9513b1364384f)
(br 99
(k 7 27 0x14108f1264749c85d2be1d4918871d21d26a87d2a4254850a21263a4711212742948102a53b0fa29c2c95b4644091d2c42c43087110248499a4a0e924cb903d94d2124b49492110a56ca50fa65c218b905e2424e96e0ea2ea29c5c8590721348394d07e1447b13a0825287d09358c4798b0c202c23cb10762041b8d716e21c67)
(k 8 29 0x26c24c3a8952a410e12a3d9526a84497a27c11e549330ca5283383b2144cc3709f04497a2943095b2f21d42e88f2c22765b9772be0824f92526ea092110e1251ed171cc50416ea095b2461ec4857d0ea1f45e8e66ac4f89306c4844d8950ea35c308d60a935406c9f2762f47489692a26c478650d64084389b17a24c7109b03d8ca4984911e4d48e88c8e22e4409621071c42e4b124a27c8b8672da3a44645cab64dc41ca71024e8388d50a226c29c9d0a72c43591709527c5041e9371ae19c8103512a9084d8a926e17c8b8d71844649088125250427c54cb729c6cd3709535c4f51756c26c5554f2524cca082148f4dcbb8610be498b60b729c08cb13162fabb8b18c60b61988b92a35c2745e8b14ec1125b94a0b645c5f0a521c13a45c5b2be4ccbf95b27e61c1184f08e21cb397703617c9309f1ac43)))
(br 92
(k 8 30 0xb711e3a4ac9516042954b0fa1c49a90d1022c65e8459232c447d1104494a56c3fa3254c13b4640f6458c24d4868ce3a48888f0e22243e9260da2825ea5a13941c071332b6398a713e2aa29cb69110ea1cc4a85883d8da1d44993313c4e48f0b141c968e927457c3d0b10838711d24f49326a434918d74e44083394a4b4368c096e0f4294a731c45c539332be4d45b91913e5b42f9aa0d54e49aa3a0c21412952d1593548691123a35c1e86a9021c43e86a8da14a0cc3d85d0aa5b8438d51d42dc224d552c4e86a9d254826c4f07a184c1)
(br 107
(k 7 22 0xbc214a726e2a48c92504c90a1ecb723e0dc4a87511f2940dcbd08618e2d84a8639624e8274852722645487524a2543193322e48c218d607b31c61052cb714a1d44089513919c9d26c2dca095514e2a47304ed1f1326fc3691d2660ccb722e56c435b30b71ec4e89522c4f44a90d15a4647f)
(k 8 31 0x1a4568550949192424444c9750862b53b24a5284a8a91322b55f13a2424280b29e926918358fa29cc715356c2d89f27210a0854349297126a1844588110d0908fa10e9ca7a10a459071392245646113b0a4969321643a84c95a1122b4a531c31d55058925126354a981e9252945a50d2aa59c3489095a639171164b4a90b124a5542c8810e2444448a72da4e89da12069264e947408ca762546b10e3a45692522e48c4f843294ada9647c1b417d4ec3d94e1544f8450ca8683493a56456845a2e0ca2b4ad9335543a8e93042dc0f49e8ad4ec7492d24a4d89c94b10a3f83884f123042a0e4dc8b935424b125a10a1a44309d8ad07a588821364b4611091b415a849820ce07f0ea4dc8f8b726c4288f14e0febb81b4ecaf92325a4384a94a4944ec529d2174bd045a3a294a589511e10c0a521c4c88f2961ecc721210c9c8472ee9d8919aa55c8f89f13645c498be04393313a1445ba1226c2097a17473)))))))))
(br 134
(br 100
(br 84
(k 7 21 0x9e4e56b10e554254b129e4d824d5f10e52caa96329e565810b5162cc85894e2aa4083a9421363949104d24613b565552bc2c2a791d1ca2d44a9915a43541c431c950fa184588a10ea20e4884f55758c5a9368c821c6127613b2bc0907b0d46795324a4f4978b51622553f1570fe20c4399926e29c565812d225e2549122e48c26c48a32474408b135c162928b512a478a296127a494e1)
(br 165
(br 112
(k 3 4 0x1372ee24a8b957)
(br 107
(k 7 19 0x534185590952449b8b0a4a594a293d22e1612650906125e568aaa6a2c227a4893727e53497a3215612a5dcb7965035aaa8c93507e4f53b29a27c4ec8722ec084a99513e264a2a4213b48448a462d24f4655212dc1ec2ad5316e27cad92325e2a6a2a6209f1172547f065244b1)
(k 8 32 0x2554f464ab95f27eca843886494a297f2c215e8f96f26e1aa5393117707c5fc9109b0d53b1ca5a41225fc57a622c4ad892abe50cd09712ca5d44c54d28a0c726d2113b55431d3f48c53429c37a765148f9252d2a98b784faa657c5586f1632864f48726e9c853826c6131c9b9771ca5a4a994356418227a48c7b1aa989650af54c2624da322b6a28af93e14e21d87057a769c8b113b4dd3504da76534358871ca54cb71691ca534a293b4bc5649d98145c1949a8608e61d48b8589222541bcb50aa8e64f8a989eaaa3f88b8a98e627683ac60e61943a93513215cb895913d45c4f90e09966c1a9592d20eaa987a10e12a8389f0aebf84ec7b22e1d4ad89f23e3085b8ab4840fe10e41c614ec9a8990b62aa15a9a8752dc2c51f0b754c41c9f16a0c21fd1707f0f56b14d11754c2d51f2ca4fd2f10726e2ca4389f2bd09)))
(br 156
(k 8 23 0x4d89111d22c22cb109b1cca6858aaa4f44a86d048a3a3f81951d21c5388ea9e2f42c49798d34a474439210da3543f88b19e394a693d4c42ac7b0a730226c45c92922086b896129a4d456ad229a4f4aa897aa68c85cd2f0991121f55908b153244951254c44f43f86725e5141ec712c445c4aa6e1551c41fcb12b45dd2105cd2f5551935c29c5e819cbd35c3494520e2b4b5097a6254c5151726a534c10af8aa90e9d94d26a304988912d245c9e890a6e54caf)
(br 57
(k 8 24 0x9122e2ee4dd3b072a629782694226ab084bc9157c26c9e90918c26d4513528a4f51d0b723a29d2112117a2d24a96a32e2dc979ae0c626e9d89b91d33c3d8bb89ea2eb48abb5a26aa9898abe16e4d88b91d29a54c419aeb7898a460711374ec9516f4f44949114257ca291d1914bc439235541543888f22e2628389096e1ae438810fa284a28e513d4742dcb486a1d44ecbd0714242048c95f2462f4490b0ab24f457d210c2568538559366ab0210e45c3f87524a4c4c9937087116478671327080fa27a6218c5589f2de1096046b0ba49426d2122e48c494e109121caa9820c62764385e93e264cb8318ba10e4789a8d72ae3d88bb2654caf)
(k 8 25 0x1b46b86b83e8ce145484389692ae8e8e121228a5795a1ac2b458a6a0d65e85689189e3a82f88b14231c5886707b1248722e2b2838e50af1426a85783da762f4244872d215e27d5f0438fe1ec2d8bd33c708c98b70af6cc2dc9b1ae554d196919e1ec64c8330e19e3f89dae6122a98e10b713221c578cf2768e89d95f29a3841fc930a12bc678da1612c42c4b72e62b2af95323a27a988af4d44f053a7a5a4b08870875949a92512a2442c49ea0e384aaa4613d2c25d55945d6f13b26210e5bc8ba12244978e11311142bc55121494729453044ec8e9352aa5a4388812e2352438bd0b6304b5)))))
(br 90
(br 92
(k 7 20 0x2969d90e33c8b9230439aa9e8d706aa961aa409170ce5bc3089327a4f8a586b7142965088211113e224a72da2843089c846979af1511513548b8930c223cb7aae14e10ea5a0e11e4e4951192aa2de4f92328c28c564a691932e4fc919aa555150439023544593b14228cc1)
(br 103
(k 7 20 0x12a1612a48721244435c4449525e222438a12a2326694218a948425420b5e0ca35c5489508c474ab4dc1cc214d71ca27d310894e427c6b91146415a9b9112a24e45bd9957c0d7474652aa27c54a460aa8e26b82b12641c4795f09d4745083590a22c2d94e26e4bc4289ba3a284989210ce28c8c95f55c26e6b8a712a19c9195f23241c478a32f4119262b0a5e4e44c8951421bc5595f2e24dd15)
(k 8 29 0x29618217a4f8752ea22c338ad08135d090c24542644fa7248caf9192221ae2aa38ab227a2f86088512a21c4586726c13e849461ae1cc458a30ce48c54c8b8a114b4f49992314e2968a93e395310991ca90835c3a8a32be5e86baaa485890379ae22c4785e8d721caf88114248428d1909f424919171ca2b52f08ca724980ce4a88713e1a4254a309f2644e875099224bd09f4846b8ad2bc2b2ca89f14e284d795323e5ec24d3d26a0d62224389f2a641c9b11728cd512f13654ca890727a6bc1c95733229c398331462deaaa3a2a24eca9)))
(br 151
(k 6 23 0xcf02aa5c96e8c96326e2144c865112119554cf15a4840cf4dcc9a625651d13b584264c111d172305091c25084897a31c9c8d7)
(br 85
(br 140
(k 7 18 0x10a0871d4511060f64449d0752844d51519b2c42c42e95f22223c988852ea9c85c853906498274d74844a8e508713b31c588bd2be424ad13e0752e4d51571ae594b19371553549e88518e0f6488951062c4478e52a4244e1)
(br 145
(k 6 18 0x7314552c172a591731a6453127e2b42542f54b1322c4d708b97513a6b8c76942e4aa8ad2c2af8678c113e2e46a9361ae4fd2109f4dc39ea793f10e244508d517229c9ba3a172484418cf1814745895230270915)
(k 8 25 0x8488f9212dc639450910d731c4c8a1083151144c161435d3907b23e5482769c93531cb10c74c44c435c612b64241a977564a18488a1a6aaf860a2e1ae728cda2204aaee1accd8a71ec6083d2be0da14565075284729722222e4429171166a85a47b1322b44e88523e4849297d21235c3048f9aa4fa9609b0851620e6489ae57c608b493e286989110892e44f4488872dd4b07f14e47c4789327e1ec589065e91d09da3a26c1acd722e15c2c43f89d2f41d42451d1ae4385b93b18e47430a120fe4f8288909690c28498218e35ce51c20ae65c8886314b594af8952423947094323a3985894b45427a639692aa15c7089b2a43045549f23a394548952e4394308b7284534474b922a4c45889f18220cd54dc2a24c466c9fa4223a7289f121424228a1172172484d51c29b8a722a1eccf0122609594242dcb90b9174728ad1322ae4d84e8bd35c26ca10af97a4a85c9521726aa9647553)))
(br 92
(k 6 19 0x5349aa323844784884393727c285170a15fd4b0714241423795518e22c478b728a4ecb115528c048a963a9422891d22209127c9f85320e4744798122a225591ca35c9c93d)
(k 8 35 0x9a898893194c883051710e1e84f15217a17a18283a961829e9430c15c424a988952ca4f54f15a444545450d74fc4d4e12ea26c5152148c4c4729212841ae1acac97a26c2b8931ca4e4438a21ae3048a8a915a5bcc893720e284af9595541622644789515a55429ca59ae1cc3048707b1bc4f49315241975272564909531369d90904286b9220914ed09091274438e106ba96578555231cc830a595e518488e157d1909f35405215a909c22123843690e1ac988851214644583a9462629193d1ca4e46b99e04290924217c368630ea5dc9d8a1464549110d721c478931321ae4f86b8a313210a8892222c728ad20c35c9d899152275552be26c2b4cf2b25146a8c122e5b8116678e52229b8af1224f49c8d7474191242694144a312a2745688e93229c265692aa2425144a84a9625484ca9635424caf1c241a464549c8b706b88522219c4588f12a24caf8919394c45b9092c4448a91aa39456a3233cc7))))))
(br 132
(br 100
(br 140
(k 8 19 0x17b5d43f96516a68421c830ad16f18155ca594f15a9e93f066a7a47cb2995554d8812123d992f212ad48b14f45093f53452c9b8418f631c56956142b0a76066a7a1845896f2969d85726a1cc26655c55a7664c254c72de52c6b8572ee3d86a05eccd23c2558117a0e63ea7a1d41cc3896a27a9f94b4bc0dea696b27c52c21427d070931fc9a83388e13e2b8a725423c48a5e107214b509f2bc2764bd7517a2829a8478712d4535073345344bd3b11e06c3189b2c42c43387b35c16cab09531d530cd14b2424bc9e8f65344088f17a2965a8b78c725e5699e1752b4534a796221c3a8cf32a0c2c28450e62f42c49116526a244a693f4bc53d5518e334b7)
(br 152
(k 8 19 0x4886693b1224a8b125e4d4a2827c0924a8f62c4cd10eaa854ccd1c44d45553d2dc8b85089133c9084d94507320e2184aac213232821a6a30a5848392219ea784289f28a53cce94d15e264b0a7a4bc4bcb552c2141a4714dc26420d3d1262d44a88539a30ad092126e33c8b9561562d452c41c558e64a89316e0ea678b8afa12a5892122eca847c2654b16e4bcb39226c41f442982091214978b52aace822e4292ab78a59562765146096220e595950850841f421c8512a2ac2149d9624bc4f04aaaa2d49794558569)
(br 80
(k 6 24 0x276aa94b28a0d4ba9171324bc9b80103a1c4608a290a5945155104386d31aaa8732865046692f2ea215290cd474515791374d421c429351454bcad17f16533d2112912a21c2287513e264608ad16e45c4294d2965e507)
(br 48
(k 5 24 0xad24c5588b11e27c850d61ccc089ea963341886d0bd594589552e21c42293512126440891)
(k 8 27 0x21c35b22122a88412de27c21471071604668cc9622042652104890aa095509b0b987127e0ce4099a484488b14ec64c8723e2ac2762444f12627666ade19a4f827c9d8b155443a0e0da5352f11f29ebc85841c54d1029e86688b23e19c351624a49092f6045dcab8ab11635c8522e26413e2a6b786f0fe2422b8710571ec5393f4f4ad88ba0e5641ed1f19b50c97a9606a3262ac585170620e62084f0854bc585a53029e8a096f2c431c995a410a10a8b92f13b1cd3d11718c5049792610ea589da6a22e9089911727c264429569b92a0e20d6488cd33c4d416aa694523a1f43d88313224c4f48b10e31cde8e20baade564c28550ab5544f86918e5449528a604254755041c4c113d2dc13c1913d18226a5885896e0d44f55325227aa091d0424283899e0a596a5853d26e4d4108b719e3042a94523a1f43a85d44f12a428b14842145149a8ab21c589530f410a608b14bcad)))))
(br 90
(br 102
(k 7 24 0x831bc6b9410e92329787489e8e91462093e2962144a90e55452ca093725e5c43a8632762948106ba32554cf09f0cf35ca18e920e45c9b83514621ca104f82120e11e9793f2864d4b994b13745c43863204368351d21949d8511125c8539551c4504aaa3a13e3a454c74aaa0a2ca87490e1065391708f33c32a7491647493)
(k 8 31 0x27c8391122e54c0b86b9324bc1640b65693133c254990a22048506610a34a6b8d610e38815a39a42114368208ca164128330ea0c4b8911262204358398e22228e9611061e8979373a44bc2d9421ae25e4f8e91422b51912f2225c821ccf55433ca3027c8ca421c44599e21c21c4583d2845389b14a54c4a8889720fe7487495e2a2464a78a12421ae9895515347c35ca727e14ec58a52b241ca1852972518aa8429d29d8429310ea224518af12a3a4991310e92148352c1d20b6b593f2f49d85f14a20c8e88f2422644647115a5544583997221cab05593e54c5e88f0a129c83827c74a6e2ad1709b10e2ad3b0850bd52d2f07490a2744487506a444508814843a48b13d2aa4c8509466082c6a58762acb78950ce50c498a58a345c0bd10432a2e5cca088923222e518c12fe9786b83893eb88b88cf5545551d0a156410e6795a3a515))
(br 85
(k 8 26 0x2ee27a2f44d4b108b254989215bc304b716f03f95a8e9891222e4988452aa678608cf2145642d8850e650c9f0951828a8144194ad08720c7497a10626ab6841a7a2e4288e9304584748b928456421c835544ecaab6e0853a4b591f2522e4d707107f21c74aea1124c815a4a4528e65952113e5a4aa84c9422e4cf0399ae20c4884f5211ecb70b914e484608c2a624dc304438951122b95b0b58f68f8cd96533c8b52c6382e44a9160914ec9a94530e55c730d61424284596227c2dd530b91fc2b4588589aed084a9060a226c3f9d24843a41cc908e920c589451166084aa2a15a1d4328b094a54c5892112a26e74ab21422e42e49f12a4546d0b79728e8c88644ad1d2c085131c2da9089333d41035da116c4986b89a9225c81acb71cca985c8fe0b7684570b71264192104f1225d4cf0b131d19)
(br 72
(k 6 17 0x1264d4ba8e90e25543084388a8a328a4d43096f10a144cf0cf27c584b909f1466083394a08533ce912a508c7)
(br 96
(k 4 13 0x3a9535349d87d2525fc4e86522e2b474899)
(br 215
(k 7 26 0x161161282294288811262c44aa6e4fca993b1d226e584cd09b99e4fcb994b0f654c74ab641c33c61490895504498a520e6354d0a320e4749a8e915aaa85ac498a55340dc35c97ad65445299e29a3a5552662aa9d8678a314a56a321722dd2916122e4ec44a8619e4c9422f46393d)
(br 80
(k 8 28 0x35c8b8e910e4a49d8350e22b213e3a48b95958494874a6a47c149451214c43e87494a678274e924c28274972276aa819a4f93f2ee59c54c4a8852866b8a0a9a13e49945242b088c94a2c2b993527645c7b14114f3a51d05ac4c48535ca999e4a4ac95509f21c498712760f68e88e9d2bd84f8aa93528a4549891f26e45c3e86b33c52873081214578891d41774dc94867332679532828382055320c1723d88b23a52c9b9172763a4428290614849a9621315545849784728655450533262664d725247490867a6a1cc418979722548b94616d504ac99922a10e2c9550422825189d1d210a9a95a2c24c8a58a305b14128c3986d1552748e89922e4a450c9ba6a6b84e972294b7)
(k 7 22 0x4ed412f4a88a314d2c24ec214e91469892109f47c9989da9e17a8393f2aa1843883e8cd14f4ecb126e162274c705e99a4384282199a58415c892dc71419a9e8a32d20d449a9a1944a8810f65848a9651373a4ba955294454ad))))))))
(br 131
(br 100
(br 142
(k 7 25 0x1546c4a084395a5481793227ac08410a90c4c88352ca1626a858922282c284e4548870c26452510a4082445787d4942c8ad19449421cad5642a45688a13d2a49d929102668428aa99a5643e8ad2844f438845322174668651b40871c4244508fa369252729885496a102448588cf142264e5)
(br 102
(br 140
(k 8 27 0x6a8cb96317729c29cc70d54cc4f4451a155d3b12312331cb109da7a26c2187511e15ca589da66544b18b754c18d6f1791555dc53d252a25bc9999e6b44f589067aaa6355f1752a2354af88516154c584a898d494c0a5206f24a11494a7619caf96f3125ac9ea7e2d69b811432eaa9525453b35a4f4b19892e29c82f53315e29c9c8b12ee57c9b95727c6844a891ae29884ed9b13d2a64dc4f8895d4428b131e58cb595f5f42ce2aa3093d2ee49429d3911e2d44f4694ecb19894b427a48ca73162a6a796f2be23c4c41b49692a2a6338692a2284cf16e26c2623d8a12bc33c870cf6244e4c693d1362145795117a4f865c951425bc919890863542b89f0d4545950a72c433c6109b0a748c5089f0c255cc692d58d4d)
(k 8 29 0x254679594c4564b0a7a969530ca63421c478bd27a2442a2bb89f2a66046a8b8981167635312fa58c4393d2544b55916eaa8b112d1f4254b50ba2b2c4885040a5a033ca14eca9a52aaaea0550d220420c1f2b24a8a10c2b285647643689f2c66049faaa59458d23254555310712d4588854e41849e8bd2bc4c49eaf21311424a4951522f49e8b10e2a689895729a284a795922404a9523d88110e6153b0fa122448af12d5344a5a11391125b89493e31a5084ed3931a4b45794d2528b8339622525aca6aa22a229e6393908a224544b13629185ad3b09499e4cc37847a5a252b78c2a9a45c6c48725431c4394b09548dab159224588af4c45642de399612d63549511e4f44393b0b20b61cc3e86f1aa2c4a912361c48d3313b31c5848115e22e614204c2a463288baae12a2a2549611122154d15127accac612a0ae4889f0914a4288a790229c1c4612f525))
(br 152
(k 8 25 0x52c9d969494c09790da464615710bba5a27cb58b723233cafaaa10a4ed3d054d6148d6512512aa08969395644944393d45c2aaac80ea7a27ca0a520fa0cf1fca084132e57c4c96526607b52c911194f46b559254608a596a12d1fc5a8912f4c98969190ceb786a87529a2644f8b72be284678b521c1224a9ad16a3541453d0872f416ca08635949b88f2142e2c0827ade284c98330de949362724b452cd51192d49295e09116f4944288729a6949527a1b4b115f2a6604e5)
(k 8 24 0xf610e2a4a98a88f62d4b0a7a276ac84dd3b2a63986313e0ea3558118101a457d670c633d190279aa9492d1b75dc464b148c1995316e0c72545b4ecac89e8de0dec998702a53d2a25653b16a634b295514d4b45b89f4dcb793613b03fa76bb8a10de6047b14e2649f8572c6057b2a2b49f9251629d94121c1fc9f11933c1acb719757c19e8ca9a24aac803daaacaa322be554ab8a76045893f4ec9b94d2b2b895315945d4b052c4d8b2aea504968a729a8c9d137a644ac8358c6936928554954a4254ad0b5174494b14ed39))))
(br 90
(k 8 22 0x12d2a222a53c9d9231360e43285caa64fd391153542e46aa8222a1314b49f93b354831395b4131534389154b49f8930d559cba84aa7a5aca994155454c19ab8a620d44496913221421444a7a4544f4a90a927a265391394dcba89e89eb36a0844844aeab6a3a2aa504a2812a2ca4da722bca0a5a4fc4e8854c4136388af1d4b68a52f433c8e87113227ce515106533cc28e50b22143094b12a2bcad04fae215333c21d2306127c4484f9570ca5083933427c22a66aaa4fc6912309f1d49b09884eccf312534cd27e388614e41148113950432e9d93311e2464f95e0af354504bd24c08a9d8d529e48c58d6b087334518a52e4568a09ca8c821caf1723949f8ad2d654cc1)
(br 80
(k 8 26 0x3f813b6844091525245c011fc19e4889e2a4870cf16c3984f95e10eb385296e04933c918331322044294614a3385645489d10a1643692333d1d0a70b21d4998d501b27c5289319e1229d85148748c565372e43549d82797229a39848a2a1c44c89d1522145196703f9aa584af2542fe6a90609ba3a679150b24a48c8732ce2bc6095a081474b11510d513b2e250ca292548c9f8a947419e379230ba28c92a5219ebc8aba6e1468a86a972246b08588aa94a8c82151915e52c514214a70a71ec9b894a669193e16313e4cca18a92e29193b10e10a6791525a4dc5ca9a0a333d5912519e2fe4a49f12548d171530f64dc3287107b22c24a6786113e1949994b26e20c4380d29417133c7b16c464851464899a2824c4b889f0f6594b08b92464cca194529665c48d5515a24a4285c94a5ac4c5531311cc2e519182264e5)
(k 8 25 0x12a1acbd2be07b15e5e89e8a524d530de21c294a30c212a54828cc710e589750e612a2c4d50bd27c2a69d8949522c43a8a988b2942786f04496e6386709114a3189d12a2bc2dca98672be5e8458a912a6a8cd9632de6245893921c61c9f0534a717a5b86506625499946668e500ca8e8fa588b89312642c4690634644492912a06e5e8a513906e0f6528de27c28c871390b20ce3086913a5dca58a584f14a244308f627c8e95e12a548c091d354398518b10de22c06e5185b0e62146b07b272578631333542723588519c4eca798e10e17a408a92a2184428c74a41623586f47428c2c47b27c21c52922038aaa5e8a507b2c42f49c87e57c948630a321c4889f29c2a4458d506a1844887d09d1165c48e96210e4a9390ba1623889f15ccd48c4b42c4650fa6082949118e474ad14f29a5149e9292e21cc4f8ad15235517))))
(br 161
(k 4 8 0x18e24c6796d17a2dc3987d)
(br 138
(k 4 15 0x13f2622bce92522b45b94d2724bca091f26e2c511)
(br 80
(k 7 35 0x8c85156112a4947b2ca25e9889315610eaf84393e15ea9892a2e0fe729371326492d14e29445c8c85490e48ca08a726e0e14949795f2a656c9491f13e53c2d9370febb866a5a58c16c9b14a264cf0732e45a8728ad1024a45894635c9d9551d23545b8c10c22149091d)
(br 139
(k 7 34 0x2d426e4d49e89914a24c9c88b15e569632622444181945488b10652c5795a9485a89126a20d610ad21c2548886f2c22449493e1f427a9094b2a65e4a79452c21f45e89495a64864864a7a448a28ad304182b79462c4324cd13d19a2a4ab852922968184950ad22c1a4a914a24c5792d0951161ccb68a51226683490e0de228c88f65944f8b114615e608a89372964b44397f28a10c5197a928a796d06f27c448b126e5c9c216a6b82d9564cc9d91d)
(br 91
(k 1 1 0x119)
(br 142
(k 5 16 0xa09d26397927a4ec26ea294f2a69195525a544ad8732723545a8cf)
(br 144
(k 8 31 0x978929921842ac5793125eb598129618c3d89315f21c4a8a90834f49683248725e15c2a5770c927c988549166786493912f4dcb78a91464446096a2724fca895f2de5e4608b797728a2a53748c3249189c87b1526bcbc94f0ad5b4b7b0e3389286495a2bc588810cf2d43889d14616a47a320a94f44bca7a72644cc97914f5bca59252dab384dd390ba22c408891522745887124620c4989c8f61394bd670c9494cd032e2b8e619cb599e152b18cd08e19b4652f1ca2c4498c155ce11d2354638a70639d26b89892514e5846b8e918e1f48c8831aa5293b)
(br 157
(k 4 11 0x544a58a51522e4969792524fc6794f)
(br 87
(k 7 29 0xbd48c4f51124a272a694526a252969310ad192bb864aca5540e910e4987f0d65dcaa93159d9b0995cc8f8438991d2af812a7093110e4b4668c919d9728252c4449e9771725ccaa9290e62a4a5aae3042d86326e3542225a9190e6354648cd24655c9f18e35c20ca7)
(br 151
(k 7 31 0x27e2eea089f2a652ca69290fa232a797f152564a2852c9c95a10e66ada30421c5e9751828881ec3790e5c843894935324529454f421c549390e657c0d97f0c610ca989f0ae5dcab88e232073464b299299843a5a0a35b4bbab62724d4588c113a28c528752da514bf91113e9881d47b24660454833116192438b525a17ce511112d2e472a6e709552c631c538d7)
(br 136
(k 7 20 0x6784e5310be2c44389c97a5584f4cf07f1942d86712648c5584face2f4e105b1563a45885714e464254708ad2324f453a465487490a17229a514b28b12144c86796a4f4bb9ae2322143286f15248c254e154c4c45891923e274708464e52949e9550b61ca568b931c17c728a515a27c9c8b51813845484642f53f3a48f89f16a6b87d20c33648ce131227c5c8a728235c418bd0f617aa98e6354384c1)
(k 8 30 0xa78f61c4af86f324464b90e613c6708328c2b454873296106518931722d4870af93e2f48f09f2642e52d1770731ec1ec8f1324b437941246678438bb99e54d310ac8a6ace58ca791f12611eaf90e54ccd0a093e6084940ce9297323e584ad9924fc66d3d28a53c3356307a2645345d1520955fd4b1355c449433a621445a99e4b4588a308e3955709508b13d1ec3f855d2556498881324528398ad2f45a85ea5a26455cc10872a411e7289f07a5c848cc12c4ab067963272928c109527ca796d2622d45e8a69624d4a586499a2e537))))))))))))))))
(br 115
(k 1 0 0x0)
(br 107
(br 85
(br 134
(br 139
(k 7 24 0xc64f83316c3d85309e23c4686d23a264ac8b916e54c0c62d99215b1725c4919a152c4c863089324544b719e2e2324b513d4444f5311cc2f4254c911227a5c94b3b22dc47a6e0e64184491d05ea46474aca7a4e44193743c12a3245b2c429a5e82e5232ce5644e86521ead8c926e1924786316a58c4a8b71065784a97515a22a5a83596e2344c8b123a20ca3)
(br 84
(k 6 13 0x5b90623a3888f09f28c17a9e8a316152c4f4c912a4955315323418e2b85b91a47467a7609b31c2186b146146ad8b51723245ea4607748cad8591ca2d44d88f29a28c6496211a51515)
(br 172
(k 7 22 0x29a5a44ec9b849c7b52ca79062d656843a7e5dc27257813d4b2f44c47913111e3691d24e445530a999216cb50bca7e2969894d2e420c54d695cc4fc8798156c2f4a99a713e63cbb91d2d216c6391124e56c58d4d2e62183188b33c324c793d26a16ab090f1c2544488679724444dd83169224a593115e20c5e8e611629a33c7323a4c48888ea425b852c8fad62d48e85aaa6518aa8cd97752d15)
(br 40
(k 8 29 0x1550464a89310da2f57748c9e97352c458b911e296a986314626a398478a32d42745a8992341725184c5531ccb7048aa256ca69210c942470937172588c0a224744f45c99e26a112b195323a484398cf1ca9c8194b11721d45a85694623a9e92513d33c4e5530b139527063935262a697321e14c20c8b0c216c518cf23a2322d6a6851aa64c4888cf5a431c2b8a34fc4c49a8631066b43c9b711a6044c51d10e64cbb92111f4449b8e6cd84187089126ad893117a4e467a2a0f610a9185ca3a4d4359650830c910a15d2316a90831c571922e56318116a4682b88316a3248715127647c84839a6259c9293527e2755318124651865cc72ca3245c86b2b62625b890ae60b72f44c91f1533248306b28c5dca987314656cb9829a7606a3241597323e10ca98b7146418989320ae1acbd1ec16e9888115a5145a91aa585191d1451ca5c85727a2d42d4cf13d2f5270a345585)
(k 6 20 0x2e28c88c9224248e8810da48470863a225a448cb50b533c2125688c8e26485c8c923c2963d9192222969f8b513a5e8398cf1065b8a290910623cb69211c21b4408bd09aa68638bd23238433c9d1022d42686d21446515)))))
(br 132
(br 139
(k 7 20 0x12a5145bc8789d1325b4731434d48e9632420e69382e54b13d2f42986b16254ca1a5617256ca30a30a35cc5099e17a2dc5c8b10b1454358832d69b82c53d324484b4a621127484aca1a7a254dd14b26a4848a93728632428ca12623a4af)
(br 40
(k 8 33 0x5d45087903a9122446e99d0ca1c4538b5916444479720732bc9d1290821ac5389b13a1945a87111e218a988fad64081ccb90ac28c8d0852322b8218da06b28c398a62ea318518450f25141646e86526249cb54f422a51a3a14641820c6b0f24f499119142374c905b14614657962232638504508a30cabb8712522744c91123a2c463a4208952cb985d4b50b2a08650e2554368dd2320f25c85c8dd4a449c5ca3a2424f4c913d1728899e17210a16c890661144d9450534bb8f216e359430b644877136a58b105d194505111ba5e85a88923252c2345e8f64544c8c73a40e24e87516a444749210da31d59)
(br 172
(k 6 17 0x45a86242519372de49c4a83692133c5ac530484b72b4731211462d4831623026383255526a16eb689a8da514a58b519ea985685896a1224a9454f42249e86d29a454bd13f26e23caa85f22a604e9)
(br 161
(k 7 28 0x214a9829aa988f27e4c42f9925a4278612964a89e90e087114b7054cc9122444952b45144a5755c42e4a5a6a0854fd211414dc3245ba1e23e54c47cdd23a56c4a8ad28c284a589e9725784a98e09e31cb112126a282a6827e42aee1cd31102444a995b0562545c8b12d428258a4e13515a47cb745425221c5b96528a2d44e88f26aa695b27e1b42dc87ad21ba9884889d13e2d44a96526a4fc87a9649c8a82b4b716c43cb118e4dcbd)
(k 8 25 0xb711d454a30a333c2153d17a2324f5350cf2323244294d13a358ad90e0571cc4585f21e2d4578c72549b89eac627a2e4324951b42745a86d0af4553f13d0b933ca691113229831c950e216e509060b51cd211572561729491d17a60cb19ba0f6454e91190734846e8892aa45414caa84f1160ae13c39906324908f215b01e3c9215cc50454cc90ee43cb18a98da23c9b93f15e2d48a85f2d64a8255532e44a45b04d49393717473099484cf09e8dd2d622c5785f094b186d1122e49b91516a4fc22c8309515315c5393126e1e44489e0f22e4cf05d2dc33d2118c5dcb590e0b90942e4af13a22c5a8a70e6454909193a56f09a8e92bc428128b620cb1)))))
(br 135
(br 145
(k 8 21 0x64c94847585061484ad121534c4890890a2eb0848a6a0bd53c8e8b12c62d45ca2222e9c88b9321a227a568b52ca2728e9632222645d1812423889c8b530610ead961296296a7a8609153cb18a52762ceada5a04f1326895211102ba8653a7a24450ca50952f42889e9522d4850a087953c439172a64b4a19390c918e13a8e94e17c05485110acb93931c648ae29e8b92d2a6bb86488619209e4c8d60be23a538e614b3258306b2bc29c4294a14a5441689d1220a2c199515e54c969391525e81cc9917a4b46148558d25)
(br 159
(k 6 19 0x12527ac18688c75dc5e94f16a4184190a276cb8b58c60bc5395b0ae4e447c5dca90c652c1065493d29a2f45a8ae4e464847caf2dca182985e29c2dd5b0478576fca583196e5dc4354c18ebb85710e4585b)
(br 187
(k 7 19 0x28247cb710a1842e44f18e529391534d42d87316556c54c9ca2e09513a52d534a425415ac084a92122e2a8f62c64482a87346458d5915338415cb184795e264aa8a115a528548732b22549c96a2324952d1532e410a4198e08258a9a03455b4f55325a4e49d957346494c98b12424d49b9694740e6172324ad8b11ec5a8c754c4387104847360cb7135242b188f14d16e56c908b52149682994d4e414d1710c2e45f)
(k 8 31 0x1a25652d54c5684b5534649e82548890a2a43a955296394d488cb2a4d42c631b364b49c8a105ea7a52c9c8711816542149916f25447c92a861124e8ca8892a4578a125aa982bc638aa5882a96a129154c908f25a444949431625c8928b915e60ce10b796e2c45bcbd2722e49686b2520dacba2e286aca9a2c614d4ed431622f89a8a586304a8aa418b10bd3845ca9a2a6b38a6ab217d6b11925a2e48d15347453453c2bcaca7a47c70844a3a12d5d4d107b5544a4c7ada30e4754154c2f96329616e90ab609ea823189b35a0ccb496517a474a784f46354c9692904f464aa8a18ca4942b56b16f25454ca10604908ad2c6ad96e29cb7a2e0c6688b284d88526e23c328d12f4831212ca50ca9a960871ec2a6a586131c459171a24845303098e18caf12116e16e23c4c8951acad88b2a420c298872b24b454845a325a852d432e4a5))))
(br 139
(k 5 15 0x1a250c3452d11d33c4f86e97217a9b857143324589531462bc92927)
(br 136
(k 7 26 0x27a2bc2d97a17a2949893f342624e91160f65184a8b95542556515320c4c83a5a12b44c44c4e93364f49f92723e6383a45c92d13220c8a8af27d3713115e1552a4e915a1b48d15350c1724f8a327a6784b4bd12217c5c86396d15e9b92b2324f49894d22a294458cf286a085484c92a688bc93d2da5542f96f0e649c5795b19e4ac8a9392621b4528d12a250c5a92d4744c53b0bd2625bc5c8b78be2d48a86d286588b7)
(br 138
(k 6 29 0x8c8b925655492931083284329460ba942519230da52d6706b3064a49111d2b4528a096a286538384872625dcb59410c628d5b08d2828f8194a32c431c458630e6158d10732f42e4cf083254a68791d215c57959)
(br 144
(k 5 22 0xa1a9a5046e92925a4dc1cd2309e67867a325cc4185b1462c46394b23a4ec688b7)
(br 99
(k 6 22 0x4389c92a25a5045294614e428d191d1acdd12d272448b2ac6282568d11d20a5a6a2146b0a547c318429634ec1bc389292a41584ec831b44f4a7246394aa8af4642b8b12a649c92959)
(br 104
(k 1 0 0x0)
(br 94
(k 5 22 0x3d8578791124d49685d54c4192716a2742753111e2a4a59391192143893b08516c748b7)
(br 146
(k 5 17 0x578a911e5ac939832ce21c988b11ca4fc368a514622c54c85)
(k 8 40 0x2dd430a507716f4742444588729e4fcaa9ab28610c8f815252474b911d60c1ec8d09d16a474c191223cdd28c52c548b50b61bc5389f14124446a460a09ba948a12a224427d1913a0f4938850b648cad09190e52c2b14324636857038a3a4c8a094f20c2aa4d54b0b74b45a86d30627c2b89923a48c7312d1e416e518ad3264a4b588cb0658c3c92333c52d3b12a0a08a52dc204b926a6e89d906302464890b71b43753925a106b08791222545d44a8792a2584ad0b94a42143085b2344f8571329e85c8a19933064f4b70d61e4d68e512a16e474419270da969190b948cc29634c40873753d0512dc9492d262284388a595a2641842253d0d660c418f6048a5a53c9d963106604a5aea1b41592716a2a4479311162649a88525448c5713e27a3c99209e0e69eaa6095ade8e8a93a423c9695e13154c4488b2822d44a4cf56428c3288d0ae2643694d27618ca98832aa5144a927286214488a916a2bcb1))))))))))))
(br 77
(br 132
(br 99
(k 1 1 0x137)
(br 135
(k 4 12 0x47c889614f4868a115352cac92926e4854d)
(br 110
(k 4 9 0x1e45e9530631ac568214bd2824a8b510e12b614a3)
(br 100
(k 7 26 0x244730399163889d0b25b8478b612cb585e8c62624287f1420e233c4285ea324dc3e9291422bc18cb123a288678a610a4f4a589d12f484ad12a02792129e29ccf25e2042c88517a2542142f1422422545712f49c578e60e62982788635e3396b10e1fc7b1531313343c937116418a289508620c4287f2b24cc478b511616c9f)
(k 8 32 0xa717a5b829aa09732b25a4a58a3224908988e2434c4898a2a4740a25b9625a89506d26428219c5187121acb9ad10a23c9986312a1b48c8b12b29785351910c4089992f21c56854c348911621b43187d1324ac9996e514ac9112524742325ba8220c2dd15102254568f20cd20c8a9272ae4aca586f0ca4bc568f60da2242247927c1ec21c1dca326618c46573042a32505690791644cd212525b8369322045694215325e5aab6115135284285412225b96912a2640b73353122a4748896a1d2ad8ad5540c6508b502886d23a4bc3589d09e224b724e444d583595e5cc3f8792b614d6b31e9b8979410571715040ecb508360c478730892649496e0da4f8589330c656d3715a4681151121b44e8e68c85089d28cb71411bc3287f1322f4cf)))))
(br 134
(br 103
(k 7 25 0x12107f1521848e8bea5e12ab983f8e212cb58b98f60fe2993b12712a918358b6246438a994e132458a99212dc484793241042d93326e48c2b8530c24744c86d11629c3792722a328242569922f46310a28c2dc979371c22144f93b14e14c3189510248c8d)
(k 8 26 0x918a90289321ec2d8ad11e1526395b2b25e8730215232965a4a693b2621124c95511e5e8b115a1ec45a5e07b264438f210e1522352311e2d448c6f0e68783993e0589064cc538a925e10a5a8572f42f4ad11e2044f87910c1e46d041962264af099a7620c1e46387f1161543a89c96aa685ea4e18c1324bd3b29cb48610b51cc4f83995a0e627c4387521ead8a589d1622d4398485810f2514b495a13e938e148c23414e3d8fa13eac83b2de19cb18831232c4484ad07b15c5dc8f2665785695264899870a468a82b48d28c1cc2d51904f4c44281cc8fa9a244ad93510e2c4b583ea5ea58399192342d8112a5a9a5641cd2124a21c48a1e0735cd3704f1110994bca68e621d69119116614b494f2aa68cb995b09e234a308c9068a84c51926e43caa9154ccb7))
(br 135
(br 145
(k 8 20 0x29c5698f07e2761a2378c915c2b5630a78f68882b45786f58c4eca718c1ec430a70ce359390968b11ec7f05106b1ec7107f2840f65e8ad18e324871294cc4f4568a91622d40dc53c732646554d12158c4b4a12f22c6aa85e8b54443886356c1526389a9921326693916a1c51d05a88711131c409714f44489513a2444c8cd08729c548a117a42841858a821ac578a726a58cb08790a68b11ecc91a214e668a8a3a14f21d331934b42c4438a72669c8b18bd18d25)
(k 8 28 0x1a246427a54440b0a254888d131e4849b94b09d16a49466ac62a44ecbd0b72c41e49918e5287105896e568a989ead2d78c78a582b963334aa92514221c3c86b23e564998b11352a613c3b13a2b4b718ea6821c4cc5b8c62348ea7635ea984c83296e4185292a14a6889995a2c637ae60652dd7708919a5a4908e61290794455323a1c4588449a258c4394b2422b44dd6b56c2245e97714c1114ed4d252474529672ae4ac3f95b14d05ea9a9e848962194388464b128413d25073344344ad14d14e494af0d614c3f82b98e05720c9554c3343f0cd0863441cd6914a2543b83f1023844c87f1623240ae9d96f0fe56cbd18e5ad7704f21c7b))
(br 102
(k 1 0 0x0)
(br 87
(k 1 1 0x123)
(br 104
(k 3 4 0x1622f4548c7)
(br 155
(k 5 18 0x177325231065544691d25a2249897316a4cc9d91922a2dc60cbd)
(br 146
(k 5 20 0xc916f33cad2aa1bc508a325a1b44189194d2a44e91d2d24c49d8a514e2dc48cbd)
(br 143
(k 2 2 0x33d19)
(br 136
(k 5 17 0x4ed1916a5149082a64297a1cd3d25e17a9881fcbd1f42d4951532b4458a30f2234638b7)
(br 147
(k 1 0 0x0)
(br 144
(k 5 20 0x15a1ba548891626488313e5e4b68e90cf29e5b4b198113e4b43c9511528c8a314a31cb095b14e2849d8b7)
(k 8 30 0x7952c43b620fe5e9ba16e4286ea7a16e4486712f0ad1ba5ea4616ec282dcdd33c2dd6f1d209d2b49508b2641fc9f08525e508584c927654c9e89f0da25e8c8831323a4aa8892a43744a89916e9885b8a90fe3a44a8ad11a284a5135252518a88b72e24d4538a50de8e84746bc5c4791d2b783ca9648c378b794a16ec28a1132254dd1922a42896a17aac854cdd0de2945388d0f214c4388309972c5185196a58c2f49f03497a918678a71ec3193b0518452665b91d2b221c9d89507f2f44796313eb782d4dd1522dcb99631469c8549d29685bca59533743f87d11e0ee518c926618caa91d2b63944a8a52b2534b102a451a461d42a48535e27ac386b0f21b4538830872f49a8950a54b4958968a714614e3595b066a58468bd4c428c5b374c70bd0bd2b460cb714227c678b5a663a4ac96329a4ad15)))))))))))))
(br 135
(k 1 0 0x0)
(br 155
(k 5 26 0x10e41848cb911647cb7885112464528d11625349f25e33c9ca2242427ca10a1334a191521a2dc648af)
(br 81
(br 104
(k 5 15 0x5487b09929a4bc4f8832c4d488b22e33c578b915a2dd11)
(br 102
(k 6 22 0x1352dc8e899018ccf0b64388d2aa264a588c8732aa5b8504a12aa5cc358712864548e877204a98a09d25a80765a96e4187b0892bc2d4950b71d24f88aa2e31c204b9)
(br 103
(k 8 29 0x2741c4509ba4b48b9150d2194c591121a18c1046e92f26a45c9391912743430833099884ab2b99112468a85848ca1ab782828490aba886a720508dd15a134412aa5650925a4c54b0389412149c852c812848b2d452c9106b22a21a4f92a0714349894119b424a59172464a46e8339424b48d0a110d48c928424b55542ea5a93129e4f4469ba2464a4869212222e8aa93a4b51d0dd16e52848c9783b116474909311424b49c94b10a5a850a123743d8a726421a544a993f23e49c959435cc9c85b27a29440891242234929292824b4a588e8891752dc46820a32244408ad12a4cc5d5152526e8909320994348ca2210d464ac9512224948e8a12824a4a592325a238a8a2e5489388514e4544351d34245cba94111a52c2b44287324e2048e861424488454a68855042e95323a3a4539292422541e8610f645c918ad28422e4a85314e4c92d05bd1d1025a9ba29479)
(br 139
(k 5 15 0x1d25a88890d2bc5085b1061628488491a29cba89923a4cc968a5)
(br 99
(k 7 22 0x2341ba53a3a4a4a687512a1ba434988892425344e83f4cc5484690209195247c989411ba4444e91a43846a9608c88d13a52c8f90e588549ba4188a91110a54c410b9b4e578b90a90a743499046a223752d051266264374870c65cc3c8850ca2c45784b08e49c8a94a1ba2625889d28a1d45c895132848e1)
(br 87
(k 5 17 0x1f4534a121a4e44c92125218cb722220c4a88110d0f62249f25a29438523)
(br 91
(k 8 31 0x25e8c96a0771314bc510ea22a0ecad82f0d62a4979212622f84194e24452c992ca54d0d13922a296428752d22a418c790ca1844f8912243d82d6244aa87b4343a8ee4e92510d2625c84f4b5062184488b150421a5c8fa1414245491a0852eac18450b62668a82142787360c53955332a688309d1064851f1325085aa3a4a45292d13329a14d1044692d2864c49993d2aa9a83aa3a0ee60c21d3520c20d2914b26452c54c3d9064a4438991168f83b91d0f6234278b11322e5990b999b07a2d8b892952c2d48304f1cc4bc589321884194e0160165c45d2a60844698108d2941688aa522525089caa210e5889ea3a2524c95213d14ab78893024e44c88518cdd05aa1a20d11)
(k 7 20 0xe111921cac9852ee56c5292912f0822c5111295042c5152622220f2868b10a8a82708384411ed230e12469682d50d54c534949552da4b49e9350815d49c91526216cdd09c8824a48a8ca1ba434375230872c51d0410be1ec6e94203c93e1f4339730ca4d428a3228509))))))))
(br 91
(k 1 0 0x0)
(br 99
(k 6 25 0xb113b29e918af15a4e45495929a58ca1a2227454d09296246a089d9321063852d12315a276418cd25a2a4b194329647c5e90e4bc3848b14a4346e8c9)
(k 8 35 0x1230cf12a474989191425549691710d13a4b4328ad0ce0a63f84fa865548c91d2e49d81acc948c6e886962232235110c92445385ca123d8a516a13e418850732a40af0e6a993327c2549385287493e419430b50e22624f8e616a5892f44492814c7b1061fcdd9252668b82d48942425448c831193a49d95524a4e84189894eb182144185126610c3384f15aa98ada46a683289d1064cd0d1ba1ba6784f883324bd02825c8531ccaa87b302224509190b952c8693e4e4278a59411222748110a3746482e4cf25427c5798309e1844287b0c6494aa8dd21a5cc9914329424228a6493f2225544690d0b6264cf29a4742b9191ba5486495a1929996b14e1728493b1064589194b25e2b45894d286434418bd4541e42c48334408b0f633c8b972c394b13221410c5895a172b78dd0de20c27cc909e1fc5e86721c4d45a89d262454cd))))))))
(br 103
(br 77
(br 110
(k 7 23 0x5b95f17a4ac16cc92e60cc29c6492a274528958a52a428c8f17511a1e44e8a52760cc4387511d2dc648fa146568279421521ec2325483996e648518a94ac28c2149d1d428c959422942549a93d23256a960711145687b11e4c41584f2f216c3688b13a2a4538a10ee21c3c8de13154c9193323a2b4b90b914621ce913109524cab)
(br 132
(br 81
(k 5 17 0x4551921a23c329071024744c8ad24e31c2dca510a3345e8a7)
(br 100
(k 8 27 0x10d4d42ca9891910e1fc408ab0c6389331225843e89f10d26a5681e5710a2184b09512821642289f0fe2444e9752320c65cca796552c3e8ab102435550ad30421a9a9192b23344897a13a22c4894b19a1fca101e458d21434cf86b23e585930fe0fa988c710e2854514b25e17a16e2a87f1423e91d2ea4845689f2e64286946516e2f4ba9450ad2141f45e85b8d6554a286f12f24e22881085484730ad17a5d48c93724251440a1a132214cd0c11165645387d2324f8908852ad3d)
(k 8 23 0xa591120e33429c7b25e21c8e8e92e49082b4730318f23a92b11224c869650d61169084699a26a9b895a5e2428e96e15a3e88e94b5642944653729a444bf8992662b4b191d31c19a2d84e8852dc3a55505b52c24cab14a5084bd190e62843e94b1fc13e2ac978a720e55d6324e31c279ad2ca14ca987330413e3c88d15a1f44587f07931c4ad2f12f4dcac9210ad15622c3e9152b24bc8f159242508850533042666090e1827481ccb918e5944f99aa08bd)))
(br 102
(k 7 25 0xd5464c293728a2142e4950ea204594bd13b4b42e43194d58c9586493e13e5283556326e464a10bd4543249b850a468ea0e24c2dc8e9462324a4478a52ca27c6a8a122a22c5192f23a2f4498e928254829c48cbd1520e64f95909f4a441d2b27664883a3220e4a4aa97326e4b4c091913e2f577039a0e3d83e94222c6a91d14a454a08a34949a921)
(br 134
(k 8 32 0x4e4ad104498a929a1bc9988d13e08ea6e559311e42ad772a641c9384f8d615627ca70ad4640bc1ad19116264b708d0da13b1e5192722a4b29720f222c5692a24629c4cc91a322a48712718e26227d194bc13d2b5192221ac9c8a905ca7a559631272464f83188d4dc31c4690e246609450ab16e8eaaa0b74842dd1928402f2e42c65c9390fe1dc328b61c25483f93e22d3709331c53953564464aa8a1276728bd1210f215513c932464f426248c83b025bc8e88f2aa4943a8ad06b4e42c8632c64644088e92526e514234631029089f1cc2b4ac92a2a6584608510ae204988fe24250824c608992721ec3aa421ac4a95612109e5b95913e29c9191627607f2b5211842729d8ab31c4ec5684992312a1acc70ae4dc255070991344848f0fa25e40890a7a284a90870ab2ae22cac8ae7089c860a622a44c450ab22ac3c91d49cc911d16e394a3)
(br 85
(k 6 25 0x3245bd373849684f3064a4b991932624c385231214e45494b29e4ec2d89295927224c388d525a52caa8d11422a49da8a474938b914e15a5b915)
(br 157
(k 7 21 0x27a648a713a2f4298a51722b45543d8c72622f4568a51724a887163172214528e515a3c8a095f2624e42d95910e235290b72844a5331290a9464bd9ad1aa2e44648d1b763c9395f0d512cb186aa5a25a378608c928523092a7a4a49c92d26e294568b92a68ea0e4d490973)
(k 8 32 0x1631370fe2ba421f4b084ea324c49492d1261ac529c222c5c8790569c25dc368a51165bc3f90e27a494a894b0e656c958a52ae15c8f9550a2284a69532324dca90569c248c7718e28c538bd16e49c8e82c94502354b08a2dc5294214a4f8872aa2b54112331c9c8a5aea4dc94856a7a0792b4ba89d10e5fc4f939464ac858c91a824649999327a4e4939ca05b2854d0508e52b62b49e9531465ba3a0a12dc6d10225a2628c94e15a4a8a917a0954943981524aa4aa58b715a2628c87904aaa6948aa93124a12a96a7a26210e92865474545751294ccc912323213cb28530e21ec9983ca2a1cc465532524f418d1d098a96474ac91a4e44a8ad11e5ca0e043a6e48c499c22dd11)))))))
(br 85
(br 112
(k 6 21 0xad0ee17c3589f1262ae959391522822388d1221ec278949820a18ae4a89313e2a48907723ca7853d371fc508b9)
(br 132
(k 7 23 0x52c08a96e2b49ea9623c0c83d0c2294428c6b184f09b93d23ea585686a11c4dd0d07514426e86ab226eaf856a820e23581e4ad3241ec2ea3221a0f2a59122963243aa620d66e8e60b72e46e87f2822823c88f2621d4508ad23227a649261634f46e98e1a314a569411632846388f1ba9082caa58892525044293d23e1aca78732e2488509ba43440856a4e1ba6385694a24e4785693e264a3)
(k 8 37 0x14114a54416ea092908e1fc9a8b52ca4549c863a461dc5385952c728c908a9463544c8711a22b45088f0463045b9292444545309124c122324529ba2b46a8572a24dc8f96d1a24c56314b4ec48c98a2227c4442853145c4a4a8896a823544f8572224c53d12d1921ec4f94127ac185196356414e2dc2954127617d3d26e2741c4b52aa146568359a25648a82f9424451d04c8ad28213c489551126e83d8ad14a4a88e8912aa49ca78d62f2389370b747c689152b2304888e613d16a2e97225aa99250958e515a5180aa7a0ac369271922e4918d513e15ca99114640bc398f203987f16e9bab222254423c9f0f623a6a8c12629e84687b30223c4a9510c2304ad1112324e4b48c12864c4af8a11742a48b92748d0d1171ba1cc4f8a9272324a592526e6748c91f28643521)))
(br 81
(br 110
(k 7 26 0xa58510e25b9524d4b086f0ea1e4278612aa4c40fa23a4288910e5b8379164a4a113508a4e8278a92642dc8e94a0892a44f53923c4ac9515520412aa98a711e264408872f44241d5410b54545287b2324a4ad0a51522848d1410e206a08927aa085347cad0c19523e83caa21411f456a3a29c2953107d0ce5e8549026381ec255512a49181d0f21944e88d35223c3a88b14216c91)
(br 82
(k 5 15 0x83893a325443a8cd12b2325a91d08d2a42d53117a4947488a92a16a888b7)
(k 8 31 0x22a4344e84f0c2224a59390912dc74849c7924a484ad1aa2726889515208d454569251aa4cc9a852c9124a53cac92f0914d4b72423944a8811322a48694217a394ba94b20e4e46a8ad12a2a4538e609905b10e83a4e454929211529182aa5687126a4848d1a2274478732124351d10745c00ca46982275312b21848b9292440de5089d1328e83447d31c9c93d050a3a21ca91023944fa0e1a42451904891a398e911e2545ea5a09198e474a688541c9294b0961d4478e912a2044f91717a6685ba2212f13253c549773361bcc194314e57c999072725040bc4322aaa88929620e8c9212c223a98852d393348b843853a2a45c8384f8a8a1a9393114b2244c8aaa3a2964288fa562dc18c8e99a10e4748b06f2044c4aa91f29e4645690d28418c5685b2be21c2b49f20e2045b9171d45ea1223a3348b8bd0c64444fa5a0a94349a88e8c6204b09392824c47291713e2f48aa461314b49c919254b5)))
(k 8 45 0x16a16a5095524a194a290d0e21f43d84588c9172824ac298f657c918932aa4f4b904a96a6043587128a1f4444b906e15ca590d55c3245ca6e2223b81524f91927a4943284f0fe55cb1899142294e12244885a99a4ec294dd0e1304688254468549412322442b89913a27cc918226e45cb90931ec21d2f384082648b528416a24cc93349d8708c90464ec60aa64cc8f03849e87732a344733022e49c96d0dd4a445d452322842a52510a1723e8949190c2434919252724dc39a9e58c2f8324690ce4346a92f21c1413244f4b5252284e12ee3549788712c2ae3393922e1c29ba6622e504485772b25543e92921a58c2f8a124a2d8649320ac93296126272479171ec2d5110f2244384c10934ec5295a1524e51d0dd2f452d2706ea523048c8792822b45092124a13c9694e45449c668690fa2442a96528a454448a71822144e89914a1fc2787317a8481850931c838b7))))
(br 99
(br 85
(br 112
(k 1 0 0x0)
(br 132
(k 7 25 0x37543276554a52f611c418b111f21c9a88795e1ba358ac936286a785699215a86895a6246427aa08b12a62945649f95b2a6aa991029aac9064389b3242b4a32620d623e60d433742751949c0c2518711622444d8938dd2649305689110eaa9310b25e42547121a146474dd2328a89892722a288a08792321244595f2ea43c908b129c454e9)
(br 134
(br 91
(k 5 13 0x3730653c4995b27e0da10ac1a6228c26da322a2bc54943)
(br 77
(k 8 25 0x3684887a0d6428428f26248e8611732c61ca1e447c29c2c698aee47c319aa242b29450f657d3b52c47c6113112126e60a722d653caa98128aac898a3a2765790623e1fc8e95256c09e6a82ee5390f52c5115215c5944497523a2743048515b5141fca913d43c9b8874841aa184a910c29cc192a918474214d548c48c6aa9e43cac8a923e55c9b9392e6298484890da1dc2a42645489d17a2453928a48c4ec2549189d4c49b898a9a5144690a10836aaa21c4747906d2bc9322a31260c3583d8832444989eaca6344a8c90c914b2444391935420c2895a16b5353911147429a888449321ecbe9732b65545691556527)
(k 7 25 0x27e2b247464939159224bb9510fe1ac60ca71524652720ca195b11104a843a3a568a72c64d429cada96173545b1095354122a191d4f5270ad18421d1911122420ca92425852303888549c1a85113249891a2a10629d5f00da14563286a59650f6074208530b115b25523143095354d09121ca9b8932324891d4c42a26841f9590d624c9c899232938aca622a44748728c60ca182a9064c451a9a06d24c518464d52e217451a46454af)))
(br 68
(k 8 28 0x15f28c28235a864acc19ba22a5b8d51321c4608359a21412c6359432a648c9b92b2dab08a70d52b47484b54f1a250c4a93b0591a25853d0d1294a594d0e946495a1e0969aa74ab221e474429154d42bc7486a0a54b44acb1a324dc4554f1812bc9f88a95a34414a9ea3a28cac8e911c62410452a8222a9c9632a65846a95947c15a1d2a7a1e15a438a5a8629c295591410d48c8812c21c43f84718247c93a4a13b15e878932f22765d46b17530aa79950af5941ad5924a21e8c83c90e11c748e51469089c89ca2a2b4c28d526e0d45292523e4b4ac9211d2a283585912a11c4894b2f247ca28af0af29e749391234542bd1925649d110e91152bd31035a1e3449192b26e049a76878594f48f95924a2465283595e5144ec9e91d1a2515110e22b2608879390c259cb71323542148e95929a4b53124e4549b)
(k 8 24 0x2762b450c9d97904393907910e5289b2b42b69c9a24b4294a947459c930a5111474a88592522724a54b2b62965389325a16e54aaa2728f8468e207b26c4eca54641ac4d8bd0539269d8830a521c10647caf24448c5d0862463883795a14f1069191927e3d88f90a4aa1e1aa46451a6213b08312a26c26d251aa3584d94e136bc89da9687831a3e23a4e4ad0e211c98ab2514939151431061611ec6b25614b20d1f2820d6298771a229c21d63094a86294c992314e23e2295f1432b4c18c291a2bc48c9908d58c9508724c244568548ba5944a8aaac215abc88ea7247c3886483d91f244569394642b5350a51224749311d17a9884a8a94b4254528912653d04693120c3a9410f60bca781b15a232104489350622829682790230498a3e08f95ab8b5614147c568ee1528e89328cdd02bd3f2b64894f2621068a88790e304e9)))))
(br 100
(br 88
(k 1 0 0x0)
(br 161
(k 1 0 0x0)
(br 77
(br 91
(k 7 21 0x27619a494631824cd3d15a554334ada321123c9311372b611d2629e93924c18c433064cd0713d2e64dc66ace08e91ece9af2ce4c52109983c8bd08a57c8e85f15e4dccd1268382b26a47c9088720c978668a78ea4d50911f19a0bc83820c87a4a21cc093524264c569292ee5ccc194565cad94f52c4e42653120e3042a89c93a0f4388913061e50d)
(k 8 29 0x5e8a95d44793115e4f4a691f30618d3b0f659cc383da1e33443d730a652c5dc274548bd24c9991f2b25cca58dd0a915eaf85720c0ce4188781c4a925429ccd21224a578838f211e164428953024492618f1ec6311911924c708a209320e6689392a215310a93740d64b4dd52d530dd21e9086e9820a587d20d3b11e5cc8f85b26e43cb195f0ae568848dd2c64386e88495a9789382b5391392bc838b9a4e4dd3b13929c12a878830b6514b492726e384af95214ea5a1a1521e45685903ea3a4ed0f0bd49c21d251314bc9b870a320e249828a2b5812969093125e49c2a4711613040f613d4b29c30230a3a3850d054a1e29c2c91d10a3549b955262464cd09394e12aa584680ea57a6629c7b3120f6388850a735457d5b23a09ebb99a19a198578bd12a1ec4b0be23a5683e8fe1713345718224a1324a8751021a46a9412f2474a91670690f29e9261614c50d41d23))
(k 1 0 0x0))))
(br 81
(br 110
(k 8 23 0x9322a4e43887715526c0f4378bd29c454204bd20c1068a96323ac18b3898b069389890a0ce0be4195222a1d4b98851524ac4381a9729785e9221220f641a9622458c539190b624c95895a722a24a8b29155c44e4b8aea23a4288ab560b65c4a908b52c2aaa890611acb94104aa2a2a47b08d1634749188a88a33a97955262998fa0de25a2289591a1269485e87a1ec2f4468ce17a5b89c8b61225284e43048d2a22156726660cba8a512220424d4125e2563d8831d41061bc9e9524c4578b70b68e85944516e2824692f0c61223d84294a4a5191ac1ec294a086a2448c95a1556141d44183ea565b8991394c430a4692216e9785692a11a408a588318221c488332f4604a594a2822824696b2c65544f535252264504c105d4249883117d1f)
(br 70
(k 8 26 0x2bc4a4cd0af1ec3aa46564448a512347429d411528385b9ca16e8a9351414241bc950cd1622dc29c83a324996b1312327487290e10754c8f1191ca26c9f94512a4cc4ccaf2be5645294b0ea4d49091111e21c1f50923e56849c8c89126215a2f94508722c554d50a72144447509095a99a464540a7245314d422c9312a4e4ac9091c223d0d04294e23c998c114a504455092722545489924e334424b7045a1aaa898a9624e3a92d25297856cc194531e06f29d5f0914cc3351912a394474a510a4f5230a524c334b707e14e3944293219aa589b26a4bcd1)
(k 8 38 0x511c210725253c66d2524e4fc831d22aa868791ca26656870a222e4bd10747453c9893323a1842785f24259c9f8a7a1a49c289110ca1dc5793214d69cd51ecaf809929ca79532829692920c5485f1822c456833507132514a08c12be2c5332424746a93f0e12621f50d049c9523ac18a7444748839a22e43c8de1c22b48707e9191514a56c3591f0c64244992f10717116e3944e895136204a685dd2327254cb195f0de244568470d65e88f22247c830914fc1ad1511224c438b91630a710e26d270832bc5c8931ca4e50d08524e978869aa2942944bc49a4e5945b9350323348aa1238519)))
(br 161
(k 1 0 0x0)
(br 77
(br 110
(k 7 26 0x1550b70c18ea35a9648c29c578578ea4a89788312a2782f4979191724f496a722dc528630f212a3a8ce25a1d43584e9064384392f2d2624849293065c4d79272ea544199411122044288314e2945486b2be8e8388991522f44189d244534ad)
(br 70
(k 8 24 0x33470b0664cb191126e4846890921a22a4344a91129612683883a521391229d8b712a2e47b1c28c83cae616ead84994a30420cad13b2122646a8ad2d24d4ac9412b63049685b89922a43460a0e4dc8e96b4cc4ec9696321c26423aaca720f25792107520e264b2895334334850b710e4185b88752c21c3045ba665681ed0729c2c2998c110a5283d89c98241c6343c4e44491119a4a44c8870c652ca98c114a4749591515a9785681f91928a6685713227243981242172a58cba2220e43caf087972498a5057057d2d2528399a1068c94f0235dc5696726a4848889329c0f2568c214e464d510721424e278e526a214439824bc09e308af14e52c1f8572c24d49885392238429c9d0ea15e1988312a24c24c8897210a8788788521d0d10d45523)
(br 60
(k 8 26 0x91296394b70a699a2444a8690cd41c4285b9320c26085ba9619a344448c118c54ca795a29d0f09914d2e4810b929621e6690e13b46443d4f0219121dca78c12f65ccd28ad50443ccd1330c42994a26a23a29aa0a1e2653707288926e1b45c88c94a24460a765148e9092628882954114e1c4276879411a24844394526260c7b36e1a48e89934a30488a5a2964650d1c20a8a6610c5c8668b924c53a1e434a293108692652c831c291841c56a326a820d232a6474889590ea14e4c90949c2dd2f)
(k 8 32 0x21a4c92923a4642f91f4ec9986d2a641c54a1e49c848494990452dc9a93723a2048f889212504cd0cd4c44e88395e1d40f64c92723e2bc950952b4204a88890548a715a2bc9592730e6bcce9452623d89c90f2dd072b20a743cc187f52c9a892a3e19a84866a6e2328682747b4446097a1821b43a88112a49c8e88c912133534a92ee24c9885e93a438a6919087a7683853aa64749391f1829682f4b74541b4214a713a204988752962f407d264633345781c4991772f44493131e344bc91121a12629c99a421a22f49510f2bc7b1820fa254ad086868c998455544a92d24a9d94532e4a4a919a3042f49d2624391548c70843454a464a4ac94128a334969532620368a93352312a838c122a2dc439aa4192f))))
(br 110
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 131
(k 1 0 0x0)
(br 82
(k 1 0 0x0)
(br 69
(k 5 13 0x1624ec988c11261c2918b9123454538c0a122146692f)
(br 151
(k 2 2 0xc0915)
(br 145
(k 7 25 0x1551721e4c092d43c23a544988b121c3c8af9724f4a28851c2344514a70b943d1111d1f44ed3911152c29e8789d10f5849c9512521943c9311a2464538b13341225c8ad10a52c688c60871268894b1fc6084397a2228a8af)
(k 8 27 0xe11272965146a9651ca988852564e48e874952244588ad1725cc9f8c14448496b2b610e2a4929732b20a94fc8312a24ca58bd13f33420c0d95f29615c4992512a578e115b12663caf8892e456ca703d97262c2e56908321c3187097a2325690916258c6f02355b29e3d96905e0cc224572761263b89d95b03652c5e8ad21c4fc499372b24ec4b08757cb186f0b6bb821c7098b2ce5ec7b2b611d2349daee63c112748d510a18c3ead268cc18d12d619a419092c652caf8af14e358554af11e21c42982878a5a2a11a1c211ead83c8a647c9592543c4c4378794643350922a272224425311c23048a94f20c15e3d90924e5dc8a86f08491e3582f08647cad94b0ae5058f0af16cb187f126a994d))))))))))))))
(br 91
(br 102
(br 139
(k 2 2 0x5a8d1)
(br 92
(k 5 18 0x8e9292be1121e458a9a878a30be22c4d531155454b28d528a19422a4b4228bd26d0712b18ca193f)
(br 131
(k 8 30 0x1f41cc594b423a6488a0fa9282cb3215e4a4bd16322c4948498543c494588da17a59c9996a16a5193609887d54cc28a9a9e23cb398f2be0e69d9ab2b60b64ed3908d4b49b99304311a086b1b060e62785893b43c2c63990f1ac6548b15e05b25a354459064f4a8a661065193608726ca68c911e274494bd27e94a320a72661d49b87158c5c4c925643c464912862664785aa72514ac9151312e28e82ca4a0de5e91229a1c48e95217a2c44686f0c60b4458990ca4ac8e933112244d1)
(k 8 33 0xe22ca58416a2d8648e61bc9b9331c49494103251954cb284526e5045889f16a17d4d11926a534a089f4548e838a1e0f2bb8469464d86511956c9292d04c4b513906f24218c9987925a1c4bca9a274328ad9215848e88d43c5185aa2a4d8912242aa26a3242c89315e4a53121e848589150da0c9424851092d454a9a21ebb92511f0730109152b25949b0a096526c348992865aac62c2959371265dc4f8af23a849251221e4649123542485f25a1944790634409d3245348c82248d1d44285ea4a13b5e4d788d19d26a9e91d3164ccc911d1940ec8343c519360c926d671192ca1463888911e9889aa2a14b3252f2863d80a24183185908911d4f50f08a1ec731aa25a4c86d2aa2741091cd191e41882b8822c424239a4a153282398ca11e20cd10448e64243291a21e3444489e28c9b22a50c5794a1064ac4d49d85913a23d1928229427ca09152e218451912474649432ee1ec4991616a4753f))))
(br 85
(br 132
(k 8 29 0x2b9532824a46e93f31ab990f2622844780b02f97227a434294b91223985c866454988b511e16a2449493f24c508dd26ea185c8ea0f22b49b0751ac52c4a4989350d64f4388930da39aaa13d0851e4388a112245c498dd1cc4c88b4ac15a244578e61222d88f04524c2456507510a2242789d11e26cbd1163182b4891ba26c3d88f20c2b48f86b11e15ab0ab214a45c948af0434d4868b8a3e1749e83a9ba2f44c8851065192105855328422c5709b4f45184597223e6e85ca1a14623c45aaa08a43818d0f1360e6958a31063747b0a304521c28ca1244c10a117204897209e3aa965bc4192112158c2b8b4a1e3988b14e3742c84895a1ba518932345bd1d0870309531d4a110a0d49e84d8871c427e9095a0ad5c43687517a6e8a08612d214449838a622bc4886d1e4c9)
(br 134
(k 8 28 0x4686490f1e44e8751421aa3061924c46b26c304a722e09b4c5592b653d4b131174355210c13941366aa3a22c23e5789b21c2bca5a860af13a6488b1829c84d8af23c474a991916a4dca189327e5684ed5911d15e3993f2620e649a8a1aa3944991d2141cc5797a07326c1e4832b64649b8a5a864fc9c8324a5a86464870cba3ab981123c99249850cc12145e820c9b2bc910509264449c9532964f45e88b0e61b4a910f0b895329e1ac368af28a2854d159244468a2ab64dc609311cc112304ada8654c2e89e8461161991915e9c83599b06d26e9e81cd4b15e57d592ca3189a9372724989a8d528a5551d05b1120cc3687b1551cc8c9520da7297213124452d392aa8a8464b92aa296a791716a394a3)
(br 136
(k 7 26 0x9d82e49d8864854307354c958330b91dc224a18d623c2b6a993617a3189d9a227a52cac9652f28b8564a55a42e53f1690ad354830909a22e49f88f0c6578448b924c224a692d2ca56c4786312627647cad93f4f51914f17260a1e28ca2931)
(br 81
(k 6 25 0x3d97223a8a81124747537457925232509211522f42248b16a1e44e88513217a4188e94a142468d52a624468917)
(br 185
(k 5 21 0xa10875043896d26a3546888918217c528912b24644d8488af2e4474791164e490925)
(br 135
(k 8 25 0x2b617a54ca793630447468854a425292b16314a9289290e142c1853c56d633064f44d88f0c63595e0d54851f068a422146488bab65845e8529824fcb49652aa060a429e9695045355318156421c0e68e93b3444288f0e254857a7215f4753515f2b660c9a91724456525296a18112a98948a1294a68aca86398c127e5c81accb94f14e1dc488398af13634483066a58630895e4478528d51722bc6888f4f427620ca5484958318831ec2bd5b27e8c88e84f45ca3a4ec9c96113b484489192245688e94255493)
(k 8 34 0x286454448410ee0c921d3d1433441cc6315b13c20c1cd5f14355c375550af4fc50d1f14b18c9b94f1ac1ac98a5615e4a42788a8a727e23cb39973563588723e70c9b94f086bb894a7627a2f8688891aa528459151122a45797222a474988a12a22349493b1063446a8c926e498272325434f425ab192927ea089ea9a23a318750a0ac65d55b22a4dc0d658c2b8d552cadabe2869db662444d8968c92fa286a593b1422445293f2aa57c57c50c8aa3a0ee4188d276354bb90e10e4d92b26e1ad93057931474a59151920d14745c92b2625142891f27e63c94a82354a8937276d189489d16a4dc968c929a58ca88d50f65058324a2764f4c483326a534508d12522bc58d4111a1ec6a89146423247c9a93158c2f8770ae1ec6a92509e22d6b2b21e4a989c91d22a1e4a89591263246a95324a4dc234a9a5a8b921)))))))
(br 81
(br 104
(k 5 19 0x83841d1914118c5e89926a534b592f0f245d3127213e0ecaf1554741f42d1311422828e89229a5c89b)
(br 70
(k 5 20 0x8a8dd13c4a484a6a1369693d3041e86710645c888b52321aa8691d1ca27c548a7)
(br 106
(k 5 21 0x1154c45887d4349b15e27c9289d1525045c88c9424acb189114a5148b92d)
(k 8 36 0x13c5c8611322c48a8b7a3a04f0dd2e49288a4d40aaa12a0b0a1cc9491d25e66492818a5a1829a9631d4a108e9ba1989783314a2644d97a11c1d46f1151421941745e8891ba3aa320848c62f52b0449ba2f48c91d1163a8932d414e5a90a2620bd25e5d43d8651d4109413826b4b294513a1191d48fa6a2144c85396a2c4dd0dd0cc4d51d2e611c37a721722aa1144bd2b08a88a5c8853749283aa32136264bd0a111c374b50de1e808ab893524a135424b92845e91d14a2149c9220b630a1f4399422f48e88e9830b62f44e52f0f61423a8458890f21ec5289907c399ba2d42e44719c5d42e94d2de2aaa593e10703a89f8c26e87b18224553091504bd1161ba949251122842f53523a27c8311910a7285c81d54125a4749c8dd1ca1ad072d65549e89f1162644286e94e494418a51125486ea420b915e96a2e18288810e245311725e848a122ea4484d98245c244a11ca4750d))))
(br 153
(k 8 24 0x14d1670c116a589871722f5392d28687328221a9e89d8afa9e27c568e510a5b5211394dc2153525215e4d51509e99256d2f0c9564262869211312649793b2e6564a89291a2294a0a3a2324ec4e94108b324578731454f4428a0a5e26aac83593d10e608649060c93052112f10e5e83c86f26e57c305212b2284438ad162474b5424968448d117a19253d5f0bd4bcdd09d90726a494a6ab207b2e4344891929e85c8da2b2474b49090dab589d94d2c41531ccb913a4dca517a1626083996f1624743448924a4355f0bd06d2e4870731922d44eb4a2765648e93d4e413b2e49286f0d62343e8a11ec9b95f0791b45bc8b2722446748920e2f4294d113c4246898b2b63243046892526a4e4b59692be56d1f2150f)
(br 73
(k 8 29 0x5c85c90910721a4446a92123472a321945689904b5715644e8911623949a92f2421ec4481f0da19c1e5090b9434a110d2d42c4a98b94e43543dae60f2394388890aa2b4488c213a6e88e88d2141bac395f0862bcb984490e2440f84f2f43548a87b0e21f45685125658ca98911325044692d1622841e458a0e4246e86120c2841ecc98f25ccb193910a2345a86d2422250f139139212af804f4bc5b20e98897a7a3989c8734ecab816d072ce2c4978bd10e55d6311d18413c431212bc4e5c30bd60c5bc4ed3d26a434b38b12722f44392f4dc41c830f609eb983589d0f24848494d26a2d50f1371211cc878ce0b21ec8e94d0c62744c8bd0ca1f45692f10e27a1e43888720e288912142a64bd0d1314dc1989095e4b4485250e2504b0890a321844188520e2845049083328a4c53d07927c5e89e90d19343cc086310a35887224c908a9ba4bcd1)
(br 65
(k 8 32 0x6090d105210f6554a9864865091354b1153182484a88ad0da53caa8af0f6424b18f20f294864a821620f66a8910c64a51903ca124291d0792a64749d96302b2c4949195a45282963c8e60e65a86a8c916c504571164dc57919162838648892564d4469552a65a49487b0f215e6a8158992c4a091923a295730469623244287316b48494a720c1112648c207960c64a5a0f26e83690d23e42442535454145434a992b0b2504b1909305110a118228a4ec8494f34664cb79372c62b48e96a3243b833a721823090e23205e6e9a210d24a428bb8e51422d68692513b10c688a52bea58aa9251a2308cf94b54c4ec8920e1ec3389d95e47439a1e11f2d4bd)
(br 57
(br 185
(k 7 25 0x7901d47b1a23c8b50c63245ea1e58c54c9da3a0f2c18adabe2642245f09d14f1aa2f44c937444a092516a474a50ae14a10f2953b4841728f95e13b435451211724d49294126e4646a8af30654c448b521a3686493730447d2f12f1922243e88f9821822b86d0b92945ea120c952cdd)
(k 8 26 0x9ea4212f0cc55cc92764945791d172354688d607c1128492f1e4424305211bc4251125a5dc276c18acb0e2ee16c9b8d615c6cd5b15e1b4b789d9ca838b481584314e47cca94d24a62c2b92113218c4295f2de528c90a741c2e55b06b1b45ea1e19243409e6490d14a32e3a91f22a55c1f87715ea5830486a964f80b23a4443250f0ce14b09f1ac2b45a94e0e24486109d0fa48992063324ad9292aa1445a8ad5041848d1754645081ad1d354225110b947c2325ca2a15f20e5c8a110a1f4308992b252804d0d304688f20891e52d14b2566e88793d14b65c8f8671a22b82c93506743436833a7271c568a522a0ce5a91d0c1554ad8dd03e10c8f8c0833b1a17a9591d086ab830435b0e4f8abac62328892d4bd5303a88ca3e43c96a962346889eab637429c6f04f4745786d17a15c7b))
(k 8 29 0x5147b1451f43b89114b26246443921212162a98c202dac6a58862b2294a28ca2b6888564c9434338890878d5182504ad8fa2e45e8b78ca2943886d0de224478672221223089e29697833a27a0e15943d0d1a22e44c483a3221e21ea5ae61aa88832487aa6848b78ce212978a5a6e2764c484861224791192a6184849372e6c18588890d64bcac8839aa3445e9111828a864884a2a458185074b43044ad152d41928791916a21c3384f25e2f468847d533548513b043419c5b54c879190e2588bd10a22cc922a0d65a88390e4bc9091f26e2e539027a5e57cdd))))))))
(br 85
(br 96
(k 8 25 0x27a1772854b07923c4f5231252128b830a621368882850913c43c4a49b93552c988a9a1247cb914b2b24dc630a10894252117722e9c8a58acaaa54c8892327a224b1917272398aa9532d6324a893522e514889232c64e43c92d24a4c5270438a65bc41927262284318b7a42b386a96214f16a14f1d4a1424479672424b49196327a4e44191724a224a30bb9725044d94d25a4dc418a126a48c8b85d0f259c589632724951512713622a5089394354c8f9110634dc4483bb2e116af88f12709ba466a9620c19aa65cada4e454b09392be47cc2ace2a6cd852d53162ab848d2714257ca30b130a52c8708f10f604a896126253ca589b1aa48c3985086e11e448b90b14e53b0630630e60d4791462c443c8f08f32441a2e2461cd214344a4849313a428244939143584cb9772ae26c1d47722e2c4749ba2964d4aa8790834949884f25a514398a322a49cd1)
(br 100
(k 7 19 0x6d262328a107954c4c51723c2c847843a721e4b791211e548b129621e54c9b0a11cc4344d9aa03586308f2c43c92155c5727e56c419830610fe65c87a763d88688748c1362c5532765ac5cc9f95330652caca1221a508369aa16291a4e08f21c588a9136114dd)
(br 106
(k 7 24 0x1622643c8510ad92327258c9b86d2224740be3fa7e8683b91147c4449194526a5343504891d2720f50d22e5a4508652c49492d2822961b44a8b1252194aa94125a4648b96f14247d310a20731fc4b49c9552864f55b27e10eb395723e65c8c93743c246939265c849c58d3729a48c329724a4969252825148ea2a26e418a5)
(br 76
(k 1 1 0x11d)
(br 43
(k 5 17 0x2744989b10f1b4318b79270e65343586d1e41549109f8a64a8a50914540c6478ea27c47cd12f450923)
(k 8 24 0x1121d28890922a1acbd04f9272f43f8931221d44687911259c9b2424340893a5172463849d90d0d649c9516a0fc3448490d16a474a30a31d26e93708ba1a17a3b89103d97a2d91102708eb383baae5e44353721216a8792111a4748f0519622e23d8892aa43c2c48490d1221749308a1fc4f90e21e50822e2969388b93d16286a460ccab9090a5a2ea9853c8743c7b010e488d613c7b0be55c4a96f04ea196307523a10e878dd24c4ed1f059c7524c0703589f17a5ccac9572861b4c189b11723c532de06c0387f0dc4f42244990e9b83a88f12a24c1b813a1252c4f80718c5042051d27a54c47022a3d8d62c4468950be22c5300e21e178358c647c3f8731dc0871d4dd17a0c4918d12a62c45088112a2442f848d312be2c48a9192724750d14b2ae2c5110938eacb83b91d5dc296aa83bb0612c5893d18527ccd8aa9261cc2382ea3a8484489522a194508b52525bc4992d23a8b94621e22a438dd3a4b9))))))
(br 77
(br 145
(br 104
(k 4 10 0x4f492911126126988a723245451937)
(br 131
(k 8 29 0xa081020be1fa962c4138f61cc278408f26488d15a0f65184690d27c1ecb904e8f6a285189913e5d45496326e56ca796724e474469451723a8a58b10f26343249f252264469aa0831124744082c8d51022a4c911927c494451ec4ed0f07b23246896ab60f65c83d93214e51817c278a34ccc18371325084f8ce668869293042e495013a98963334338bd09c6e8998e611aad8669323045685e9460b89923349d9670ea17da70cd63c7909889e868588cd1923086e8cd0c24a8a121e2660813243a91d0b219ccd21a19a5e90f1333045c95b0fc4c496a9619209d06a669a712a2f43f27229c278519ba17c288771ac5bc35a6e1ba27a53a4e26e514508530be0fc3546b27c6306493e0da6a96f112304518a70a22344349917a5a85885a9aa1aa1f44f9270b1164549390f6224c90b10f65e8750bd1aa4948687d1024a8a896117a4c8928951ba2345ca522b493)
(k 8 29 0xc924a1cc0c2868b9135264549250ea28c19c448dd2f5670bd1c226449857192568589aa1920e65396a2ce1c286a2a0e123a2642b8d559d1104c53d2c228c631122e44097f0f653c5691128a5049492d2721ccc10539621e4a5a1e17a1ec7704ec7b29caf8a111a5ac708b510d264948a89410c2464790dd1d42e51d0a5a1a1b83d9aa58c5683b94621a3848e96345428d1121ebb8374bd11a2c41b85713235437477254172868571020f23d8931624b42651d2824a4419390a316a2b43d97a21a182589924552710f027a1a0c2878a322230415ace2a52114124e2641dc9131a4944485c8f62f4434939922668a93e10f2b63389087b29c99931146454cd060a4e4c4648891522f4a091d2c22e45686a92a1829286b50d26a504a29614848c91519a4e537)))
(br 79
(k 8 23 0x1321dcb99371074cc5c89306e1328a8398da20c2962d5070ce17c455372d64a4d505a9325e83c91214b09c3345a8ce2991108921e7485085ea2a444749212b40b399aa993509355c5e97743c6a9730b952c41c41837324908f63442aa3b883aee59c9b95921e6049c83ba4a0eea285093712222440a2a1062a85a9920ee4dc8d0b520e4dc9c95a20e6a98221e224868ad0cd0d4688c9035aae609330be4dc2b2234c11a221e668a59aa224b38930ce2b443ce957c570465091092d430441877434224c912919a56c35a0ea992d0ce4dd27)
(br 104
(k 4 7 0x1320d65e8b11464dc88883)
(br 73
(k 8 32 0x339124a4969091221d46a83323a11e4746a9094c456aa641c1532f4848ce0b1325070c22a6af88499a41855c5646763cbf97b33e65c1e4b589ca9a334bdace19a6fd6314d5cc19cdf93525a65c398cd64c07e83a6619a53823d5357c2e57743c2822b5530951628392d2223545ca4e17c9b82f45c82d4c90fa1d45ea1e16c5485e90613c2e49534e2b5071d248441c1f9571ec5dc6d22217a484270830bba4e20c35a0e6a86048312d5bd3118f11e0b8418d524e2f4a7086a623a45497715a3555f14d5cc194448e921e5dccd04497a4c4574ec2a60b92cea98a994e3385f43c9881704e31e57c2b4a716c57d7306649cab93756c172aa88490d464425410bd29c9690726e355150a715320cdd)
(k 8 32 0xdd1460fe749412f429cc90991b42f85c9122044ec8d1350f65889d98217a5a8370399ba57c672424942c4518990ea2d51d13b0c929c49c2b9ba065374770dd1d4374950c91ba33820cc12d50901acc929c99857172868588c10ea20c4c82d97a434b194d4542963da221ba3040bf8831ed4b4ecad9332ca6483d8a3182d383247b63c4a8a99721062d8b52c68380e6649212e620c928f62f49a89516a55c2b87743c0328a5a4a464c787517223c5094541c3996f2820cd3b2ae15329d270d601faaa839932ce4950f1ec4c4572c65cc5191f0ee57c8a95b334052d0723e20ed79923d98f1334b42f86d2d23053b2ae0cc939410ee2e45a8570b65ccaf9152226a937)))))
(br 106
(k 6 24 0xad81ed5b13e5c8a52ae29c93899a2e5a4a693124630424650a1a2225685c96210649852d0d15a48ca086d21e2945093b2d4434588c1122284a291d19a5051525a4dc64907)
(br 81
(br 104
(k 5 15 0xc6588a7a3212c9982712a2941e49f48c0ca285234a42844fa2e0b44c893)
(br 102
(k 6 20 0x8327d2322e4cc5887b41c2c45e94e50428458a3a4d4b591f2be13e8482d50924c45c8f0b53a417c4487b22e41cb9)
(br 80
(k 5 15 0x48a524349688691513a4b46523a4844085692d4d48492516a4644a8e1)
(br 96
(k 7 20 0x22a4245e8812224844186eabe16a8693127a4944346e843a222049a92122a1c2929332629186b048906454949412d6444a98630831ec4490929c21c07f1e50d21257cad0fa1d44880d90d56c99a2e1ba9688b8a73a408a5a9292720c4408a720e4b49a8890f648c288910fa1946e97206645c8f)
(k 8 23 0x272a9884aaa22c4885f23a2a60ea2044596a0f28392927c10954cb5122288568f62a64743d8ca0b66e88c81620e0f85a86ea724549a88122212286a460b627c11d231234348712732a57c5a909252a584d411465374b10b0926968e1027c39a32444848ad1d23c92d0324e423cb521a0a25389c86a14a3a4918911622043388f14e1448308114a2e44790e0a70eea984547d0c25842493d26a588ad115244848992526e843841a0e928568910ee1f49c89393120c4f8e91ecbd0a1a0e23ca98b109f0be29c43a1a3a43e86512206a4184794a04517c2d88714e8884e4b524a1f44888314441c890c620e3d90923a8b88d)))))
(br 104
(k 1 0 0x0)
(br 131
(k 1 0 0x0)
(br 73
(k 7 28 0x1d24c56729a4fc11274aae56435847aa6434174ad24248c3248709f95a23c879394dc3248793708a1a4a685e8ad4342f87b25a48c4c52123a8b8505194242544490923a484aa85f27e48c868ad2d41e48d024a47aae59d531d253c439430d6474939092aa27c9b83390928257cb09372aa46443ab62c29893b10648ccd1311f424e5a9392625387496209543cb29452464f48c96310e16c9b92d08a194aa8a716a474849724542e4dd)
(k 8 31 0xa706516a8789913a4c454891083234e910913c3a515052c4ed0f15a4fce913216ca08912f42f51711a88820cad132908538469090f24ecad22c21e6090e17a2b47d08c9d256caf9090ee454ab93310f45c8e88b11a4848f0c11066e88494208345cc9020c8f1428b8c143445c988b527e294609ab11e60c99a8610e13549c2b46717a3047b16a1e523083083294968dd14e15c224b522a48c4392a08f46446826a608612224b49ca7a5a89523e374929151423188b8d622e30491a6e1d22548a8990d627c918a111622a494c12c41124f8a590e26a8795512742443d3b0ee29c21d1f0c616a9e89a9ba2a63f83da5a50c1946b23207b4e52326e5c83988b9332ce18c4f87d019c179d2ad8f61dc2428f95b4fc27a5043e86311e57ca989f1cd572768784e9721d22b93129a0f69183d8d649c4244791626a8c91526e29ccd)))))))))))))))
(br 145
(br 89
(br 135
(br 157
(br 115
(k 1 0 0x0)
(br 116
(k 5 12 0x2e452c43896a0e6686f0b92f4458c114929e5bc9e8ad13222cb18b114e244c7)
(br 111
(k 5 18 0x9710a1d4398890c72948b9651aa264a18ad0b923e5594f1422445e91d)
(br 131
(k 8 25 0x354a888717215e4ba222868e85b2662ea428a08e62a42f52d25204aa52648638550fa2a4b289710a1743588721a378830c71262951d087304434b503992a5c8588c90932bc398953542bc50d1d14a51c5e92926631a7a05e92a474a4aea9c82852d12e2d42e99919b1aa57ca7aea1f44e86f10a1c4448b930a50ca494d2c62c4b291d33432aa48b90c1584638d519a5049ca9617a26ccb8b1356354bf83d8e60f68e96314918c4a53311d5045254b0695345052d1293349c8b493a0d52bd110972724742792d2664985cc4d92618c1eccd31c4f486a861aa544a685450d604a59490af6b4545652722664988909544458941584bf)
(br 161
(k 6 19 0x8883549531c4e86b96267cb78638a8a7a8e9171420c25c8c28ad5d42bd0d11d5249a823a639aa52421c5295a45c6ba4213d484aa99a2425842ad1d4e4604c1)
(k 8 30 0x6084f4af3545354f10e5a453c5c8d52422945a96929a4fc5f86344458cbd99f26662c9f96f504354aaa3a3065bc1bd7b47c47ccd05c9aa47c86a5229aa48889211629c8508d50674a42524d95516252cc12820289aa504a498e534378874842385494e17e8886a9292aa528d38a545c4449113d2aa6685289e9aa3052d1112f652c969ae15a9c817e2953d2aaba8a119a21c6b9491354e51d08f8de474578c11aa2c2588cd2e47b04449319c2c64a53d242534a084284e52ca714a1220b9c71361aa8f94f0851bc29c88932126db83395a14e5585853d23e1cd7706f0b126cc111123a4a4868992ca2c45048696529a2148e8b119a52cb78ad1a48711116f29634e668bd14a1bc4c8c129c498ad1ec3043f090a7a8b8bb91d252a489091135c4a42e51119a2fc908908cd2248b92d4e57f))))))
(br 69
(k 7 38 0x12255a86639772c611c309332b43887f11225c3e8a71524b4418a10928ad0fad395b32431c5f95e18e4985f90d5fc4e81d47d3544d84e94a1565a84e4871bc50c8f9491362c4b90b910e24d0715f0a9554a19d21726f8e74746094b)
(br 142
(k 8 25 0xc941c4e4a894110e2c46486498e4d92109b3a43a49eab615b16220490871316294aa97329e39c508e91ec4849b26418e589212b63a4bf95a172334b503a9d214a2d53d13a54c6b8851324fc3e8ad24a1723da2218e868a098b2424e4ad9112fc2c42fe9e95156c53ce922218c1ad5f20e0d6b19aa13d56cae96f2ea192869110a14947495515b2e42952d15127431c830874fc1ecbf16a39d430c713a4b42b4648b114a24c54871132929110a49212722a8888622a44f87f0e24b44ea860ad1ccbf14224a8684396a18e2d8a187b0e65c89292d58c4f4d509d25a7495619a3a4df)
(br 161
(k 6 26 0x21a3049291526a484db8ab2ce1070fc5c94a07e41c9d2aa4fc63a965cc2e42bd0719a61dab14b15a6b94712639d4f2f64e4a495b)
(br 111
(k 3 5 0x339292726697b)
(br 107
(k 7 19 0x4d8ab2521562b427ab49924b4aa9652c60ad2f439a823022c44e8ab52426d1107b2ee63a4a1125a8af99a13a324a890d18e4a431d8117b5dc888d39562d56117f56c5fc3d869c7b17a14c7329613a31ca985b22a14ca58e7156b1854c9995f69c2f57f15652d7b1633354d14b0f61292c23d8533246685e93a0e6af9a705e89915625d7754c5a91115b31c998674e41ecb9)
(br 156
(k 1 0 0x0)
(br 61
(k 8 28 0xba8b91fc2e55b26620e5782b0af21caa852caf1533349a9421722852d0e9244266578b90de2c44c92115a3a48895b26c14d1cd5b24a3a43f9552ce45c5391112641cd58ce0c92bd3f0af14b3244d98213c2444d89d1324445c8999aa5549f89331c09a35456d4d26a5791132e4fc9e95514b3569297e26629cd582e49f8de41d4b09e20e6386a95e5284391718e418a58ad97a3244a4a7047304338838b924a4d44c98e19a4895527e2d866b4e05645cab1cea797b)
(k 8 26 0xe92b615f3353d0c75240de92b4e24a4883544e99a494a50bf9a73343f23e25a83856ccd2bc334b921a54488ac60b615e12e21a838d656c2d96f13d29d4b27e0d65283b09765cb385390733416cc714b45c1ac6728e69c41c748999111bc278a08e916c4281fccd972214ad93e13e3994b15a20e6089917f3245f83f95e31c9b05b066cb915e59c638ce4d845d5b5fcaa93f24c05b19a8396f060a0e438c732ea59a70ce51c8b80f926d58e753c09b3a4929072a6264568c12a23546391121a4fd635ec6acab)))))))))
(br 111
(k 8 26 0x992fc3548b162204538ab0204ab0ab22cb10ca254514bd1464bc7497207325cbda0e17e4c47b0bd0f64183d85145697e35454a3a29c2d88113e2447d0bf13f25c839250e61722da9e0b92f49a8850aa4943a88b0f62648f9630fa41c6a8ab17e45d4b08baee1d28e95b0ce58c9287515a1ec838bf1063782325591726a194378d513547483855a7a1ecb915a1f474a760f62e42fc4a9162acc70ab1d25283d8e926213e83917276264498a50ea20c5694212e09724c8b04e1cc578370c61bc52845a0e1ec5f8838972f420e45a960d54655b14d07b252418b917a538518358972bc9f0d51422e49e828493194464bd16329422a499061cc3190713e29e29c7b1631bc5f8ce1293545f98e1aa8f8285190b61ec9e89745c2822846aa3241c8e93d4ec284408852c24f44894f13e58c3d87d06258820c9510222c52ca523a2e45893b154cd)
(br 134
(br 138
(k 7 26 0x1ce4fc559472e2554b592f162a785a8bd35c4886a8912e43026a97115633c4894213f1aeb19872de4cc558c72965e44886bac20c4b896926e2bd7d063a5ea284d8bf4942bd43132172292a2982142304c39ab12252c555430aa4fc928569ae6b4c89752f65ac558b94a4458e1)
(br 153
(br 131
(k 7 20 0x1462a204d53d4952caf05a8c94ec9507b136574348cf27a21c8c97e1464ec3788517eb18b109f2e4594a8953162a2855549172458296a4a764657b0a8972cb88cad612513d584c90c952c28c2bcc91824f860b2e274a888b13d2762fd6313d14b2a2274458d518e2fc975ac2c6328c914258827c972e4296cc9511725ecc8857ad258cb796551d310a38c09361aab797e28c5c94f4a45ad2f)
(br 106
(k 7 24 0xa91421bc4f8ad2aa3d82769488127e5754712a2a44989d8c6152c0850aaa2d4af0a358c26c970ba8c760ccf95b14f4849e9692628e8129654671164d8c130e33c9f89f5ac51c51ca58a9126574c093523e58c8e95ebf81c87b2e4262b5a6e18e2fc09b16233a76254929630de28cba94b13ea3b5e1362e52f13119258d17)
(k 8 27 0x399c217a25e7089da962d44f89d99ea38242a695a20cba98e07097a4ecad12620c388c714627c9726216a16a909492a269c70d5d2522deaa99718e1923e827c5190e4ec58b0208a5fc4f92e2ba2c4e10974bc2bd353042b463ad621413652cc91512f4a293b26220c4846535c2ca0cea895526a61454ac24a45789315a35c4a4e12324884180a64393e5789b1522529d96b12615c359a70a12c4324950c935c378b594f0674ec8f96f27e2bc458c11464b8cf0a59ae296989293121bc5798e28a28e989b712e1365ac58a765f8438a39627084894f4bd250b51ae1423d9720a1464cb9892ea5c4285510c935c4655b2fe18eb58af1724ed1d0b12a25345f93d2429b8264af262244649191ae4a517)))
(k 8 30 0x3544d94d4eca598104f982a289714728cb584b8318d52bd311754740e66094b12a214498b11563554314b12e5dcba9a72fe4fc33b2e13f3553705091d35419487126514518ab0de2c44a88513e5386491d28a97853c3553b2d48e9910f62ad110c938473845826ea19652e253460b8a58cd78672bc3d92f0a5ac26ecb894d2a25ec8c95d386524b18ab26e50c94857a8a53c97a8e23a9899712f26c4745794612e708e72fc50c7089b1ce6784d89f9924dc4b92f35c15a26cb189d1468e89729a4445f52f1912ac2b54b12f35c2ad870673041ae42a7e1ae8c8e10ae9aa264ba94d1525781ec4d93f14e20c458971263042e8ab0d22a4589aa1aa4a83aa8a33c33d2f324c7)))
(br 131
(br 114
(k 8 23 0x19e19e5fa4a1923da6217e8e8679162962bc9509b15e3048e94128418d2d15a0bd25cc097214220ca51310c94753d0a51922965c86317a8c852d450cf23a2e45887b284648bf0dc4c40ba5a8c12e49b87b18e26e2e53966c494544a594d32e5bc528912824bc9e9654c4ae9530a54645c8aea3a172cd8a5a7226299ac626231e5ec5ea4a4644c5530932744c5370cf22c528284af4b42749cb36aa85454927a162928a9296214608c72662646791914a3256b)
(br 150
(br 115
(k 1 0 0x0)
(br 165
(k 8 19 0x4c43d86f09d1365e9391822444c8578579824f84c98e1554c43189f0578f6534af917354c90d533c2aa1aab087d332d6826d5531cbe86aa8a50474a761aa1165f89d86f25c26cc70c95dc24463946cb81d4bd13e0af51481122438118539aa0464f8a88ea2f45447b0c924458d3b0109612f6d085130a31c9e96f09f5f5310d551c1ed7116109f524b2a8a1aa28a4b89d906748b089d1d22d43888707b3253933416a2689704b21ca786a8c622c9d87b0ca2445e8cf2e40cd3544383f8a333c832e2554298bd0891ec4f817a929064e844887264354458bd2543e8578b899a5083297231ca5)
(br 99
(k 7 22 0xaa89daa24743554506e25c4c89316318ca781ec749221aa0a74ecc9334518c10912653109913b24c4cc631125788eb8613b2626487529e194a291d15f12c3f8bdaee1224b94914966c9791114633c9b04cc9519e57c378972821c53b30e5245ed454a45c8a5)
(k 8 20 0x832ba09894aa28cf5bca78a296a16a6a8b902947b2bca10a118c2d5bb11d32421c54a7614ed583553109d131354a79711252aa4c54533433445b361aa1aa58ccbac2494ba99b4ec574b28912e25f4a284ed513353d03553126ca7945524204334cf10e27c544bf17a15e2a4489924f4a29716942a45a93d15e18cb913d1924c541098b1666c4a8cd0a5274354cf0af2e43254f5bd330b909d89d99aaa98532a1c43e8b91460dea296f14f525331d29480d52847b33661c6486b10653c3185093e579ab2763f8358832f62c62e4af2769c89d8244649360e2438990cd12c2bc931729998708753c8b86f2be19a978d294632e8e84d91627c97))))
(br 153
(br 140
(br 92
(k 5 12 0x167122b297518e2c49e8cd12e17152c9f06716a9c929)
(br 152
(k 7 24 0xa38a88a116a17451ace5bc3597114a28ece8aa8f621471565030969354a09532e26656118b2f6c38b08af52c35451ccd14a458a996f574595370a09aa664648912ba5c56b0555a72d6b398310a324c39914a45e8aa851b061065e8931164ec678b514a2142f5391395942bc5d1652449d)
(k 8 38 0xd79aa668a30ce2764584f95e21c4ec7303899a48831d3b53c4ed2905199a528b193b21453d6f13b13e9c89ea82066a9eaa8a7b5218e9e85553b24aca8a0b3e2742fc8b2a661c3557b2de4e4518f611653cb5aba0b14ec5296325e1220f65ac4293b3244392930e5a458d390971bc27c9d1161aa5a99a3064ecbf282c584e4db8a528e9daca05556317a5ec3d97d6546789d2d267cc79ad15a244b89392a20de2fcd3a8e9d9ab13e21c5186693b53c5ed891874bca08aa89f292354b89415d42aa53cd513e4e4b7a7a27a06ea7b2215ea98a9aba2c651c3355513b53cae92f1465059b0b3a76b583553b4a5811670a953c589972d618c4f86394a14f5542fd472826a84eade54d4b)))
(br 146
(k 8 19 0x2fd812c2284678c914b53c3885f8c90a14a4408bd122142324af18e18ea78b0a7a9d89c962094a9eed9450d5274c39c514958c4b8a793b0a935420c7160c204bd0832c40de419162524899a083604292a289d1226696f16231c5494a2522444e4514b118e10e57a7617f52cb789153cc10bf34a10e534519ab2f64dca388b29e2a6948cf3349c94b5443242fc2fcc916228cb593627c2d8e707b28413ea589514621c639631161bc428b120c304738cf17a488645452943223d8438bd26c13e57867aa2a582da7617ad68a48aa1aa4599a1aa52c5e89d1463246b4c394954c5ed6b0e081abf8c70c74e56713704e28c3989d60c58c13c57a8e5549c8c104aaa2648555815bc6056b10e122a2854c9d14a27c3889110e324bd1d531)
(k 7 27 0xa38ae97e54cb59b718e25c8b98726e2bab396f0a3a76c08b90d52a60c72bcbf15d27c62d474c415aaaa8a2c21922843e9aa5f42854512e0f6458bd122624192508ba0aa428b93342de98a9a28e244254af1062945c8e713e5d4569461920cd554b88ad2fe2f53b122614c38c13321cebe94d28a28d4f4a431c4a93733e2d4b294928a9c96325e2c4a593d)))
(k 8 31 0x8c89312e2829d8498b127aa28928f60872bd1126e2e44ec15e524a9a4a4ec54d31122594978b15142bc9f1310ec2f4490ae13e2a9511320760bd4943f9062fc6084b9364e89d8cd1cc1069299e22e204c90af2d42f43d99510e2a6988c910233d1906f2622f4b952c19e9d88c99a3049b8b922c26458c679464ed1d0c911616222c262a89451eccd0ea2041629d87547429c7f09124c6089295e12a5c83a89d8ca25c518b928a4749b0b14444948887330e5eca58b1122122418a325e23a538a592e1bc9913d1463a433841af6444335192820cec586f1362e4cf31c316578cda76948e7))))
(k 8 38 0x999252ee58c3f9312a2514b594d1ca048b023944193d262544909c22bcb196f15a4a4a68cd1ae39c4f8cf2a651460946040a32504488a9162304678bd2a6518cd2424949b8ab07326e2acad1ae4ecbb8c4a8a4a53911719e2e46b8cd2ba4c4a29251468f8991634b44857f10a3547494318e52c8a833cd709914525c418518fa2542a4cf28629420c26ca54c433cb5131156608989a715628c3e8cf12654c9f9372d650c568bd2fce503d9d29085aa7612a25e678a528a61c449312324945e9c23541ec58d2d2e41c29f94b53c14531ce912e294a58d517a2fc608af45511062c6390618e4fcb58872c651ca7956156398638b62fc3e95b44419e558d628a2ac9b8b126c31d531422d4578d52762e4668c92de4cd1d)))))
(br 85
(br 111
(br 116
(k 1 0 0x0)
(br 92
(k 8 26 0x2c45544f45895151445c8893d4ec509292445444455527c2c28b8950958794449c8954f48c852d1949cd526a29451424e4887f116464d514a5182c4950ba5a4354650d547c4e5912e20f4296588962ba5f55308c9aa21ca304aa325e85ea8a2949aa62145554244a29aa6bc4658b33a284bc8a526a5dca1aea28a4f48c9913064fcaf9272ea28eaa95a2724c4548952fc1aa208ad0ca2242985d0f26b4359630e627c968bf13b4f4c49532ee2844f5292f2878aa9192228a84c412e9593b21e5cca19692623687b2c41e49f0d52444091911221c5497108a5443282f9462aa544ad0ad2951d)
(k 7 26 0x938ba9250954c48b947296134a884c8ca184b097e31c8f83a94a232c18938e25144945f89529c25457a7a14324e4a4a511d282aa8992b449c5790f0c2204b091f2764f4c91271193249590f15a27c9d8a528423a32426a8e95a5848728a232509621171d44f8b128a324a58550e22248e8a735449c929552621949e8d514247491)))
(br 107
(br 116
(k 5 20 0x9fa2a29ea28b936212a68943262888d29154b44855112123a3c839a3e2d45e91927245c4e94b)
(br 136
(br 161
(k 6 23 0x1511ab04360cad8915f4475533165845ec2d9394ec968ad8c759c2c5270912e439a1e04aa5a5389337a6ac5694723e214c18b16441a28787310a9082443da1e56c5c9472bca284296a4c4678a3)
(br 103
(k 4 9 0x2d456828d2722e24cb58952ca15d0d)
(br 90
(k 2 2 0x4fc0fd0f)
(br 139
(k 4 10 0x1728785b2f6514b1899139344908a3)
(k 8 25 0x4ec7b2327287327a4543885c8b09550941052513f4f4a88b0ac60f68e84294a1394f45113d22415a4b92612638a1e09f4652709e9252a6624b396324e8796534e27c8ea5a21e549211324344740aec98750f220425c24ec9a1a58b0a2ca448930908b164c154931ca554990991852c5a705689b122494408e50da46585112c483d94a27a39444872a324c43893912649d5308ab0a3948d1254b423e53c70b0a4a8429525046141ec92a1e1ca568890b38ae8689cac621a2893127ab584ac7b2324c458c8683da42b3898a5a2aaa988d04c87b43c86a7a0f25e88792721a4ec9516b2a45ad410fcc70b127a27c86883089264908b9152254af0c712727a4a44758d0d656caa9312c64944aa1a29431d530c70b4434af1250854349c9152c448458ac214a234a925a5044f91f28c27a9693b13d15a2883ca4249cd396316211d1e56b15e264484a98733064e4710b12a4d1)))))
(br 146
(k 8 33 0x9b09b21c2b4c18e50ad53cb186b14e20c329221220f6429392542f42d13a32e24c55093122648a103c95a5285694918532450a3a0611e44e9a212a14c9e9322d621c0ac9514a3449e9411425480515dc9114a5e91d1523244c963126bfa1e16329e15a15a2886b306c082d142274af9530aa2a44c8c943c8f89f13d4744993128a3985284885e8f64dcb094908eb0a638a507b252a89451c2568429922a44c89f25c24caf15110f604a997f122384244a88951c2568af1324c4a2a1a4b4126878ad14a4549d93128a4b5170a88872fa4543453914a1e44a94917a8794b03d8b62bca493962ca391f2ee4ec9894525a45d430b128c8c8cf)
(k 8 32 0x26a8c8552962648f93132a394a295527649c4b8af1a250c94a7243c0da9ca422424282e4a5a86344a6a2a2426488f91910a5a9850519191729c99e0c92651717a434484a999326a624b289f1622d45c9451294e4b089314621e3245e8c74340bd24d39454244868b0a2a484a2a2e3622f4488b596a10ac28a310d454434cf1a230a63a4e21e69cbe9372c2234a4842a6a6549d8b52a2384a291710f24449d392ca5dc454a313a47ca989f252a185a94522a4e4308d105a5842e44694124c4352110f2944c8911c24b84991722a5444e87921a484648d116a31c52a3227a2aa484d299313e2ba689270e64e4a28909512ba2757510f34e3449b9512a664c93ace51d4319e2e421ea196a10e8a89712618e5191921a8e95a05c9ba4c45086ea3a2d44e8cf0ea52cb088d2a2518791a22f46492712e2bc9089ea1e45d2d))))
(br 103
(k 7 29 0x474dd11523a5691717e15513922a474454ad31c9f8373742b47f1155846886b17e45ca384714225ca314132425cb911d44431d251113041368e96517247c469432321c48a8ae54c0b93042b5211324752712144459ca32fe38492a1a21a2e44b92b2825849c9251164c4488a327c1e418e18eb5a1a4948c8970952e4989364fc9697f27247c4851528a45c458b594a244a585094650cd5)
(br 99
(br 112
(k 1 0 0x0)
(br 134
(br 146
(k 4 8 0xad2c51d43c18287b2a51498891)
(br 106
(k 7 27 0x2c6b589b9110f256ca48a30b184895a484518755ac5f91d5446482c4913044c47328e9388b12126e5785796b262418b58a4a3ac491f30e24229cb5a7e14e8785785314626243d472aa22456ac215e07b2bd215d449c4853110a2a45884ab022b4aa93f21ea68389290ee5841788317e4d4a6921112524989471921228e91f50c24515)
(k 8 32 0x11f2156b16514749c9b29632a4a9754449a88893f05ac4d8c114e604ae9732d288a9e222569912f252cad93d49c49d8d11158c37575292a28608ad5844f4614a691d49c6091f1262fc4a96128c0a324ea397e24c9a89529a58caf02fc9b23a59c5896b14e3024a8c097a8893d554356938830e24ecbd93510a15c458c112647c2692912a51c13a304a792929a20db728eaa841a962965553f051a4e56c9d97b13261c9a94b1551d4af1ba23a178a750c24c51d43127534b089926a1463aa622aa27e27660a864d43a9750c21c439897116264228af23a61450d611262a4c91430ad305150329552b44691d2d259c98821d6523a615110a1962428891512542865958332e4f4ad9291124644a88528c9a8751ba26c8a8930b12a4ba9222ce4f49f8972964d449c9aa924544a9212ea64c6049b0a397e57856a9a122c28a91264a50f)))
(br 152
(k 6 28 0x2bc3549b2fa61426d2527a534b29410af54c9b94f25688888b4e2228e9872c250c4e52d089232528a5ac65ac8f89caa225c90927)
(br 116
(k 5 16 0x878ad94f4f44b54328a2d28a887ae20c295a87a824dc59487a424ac24c7726a5249c919)
(br 81
(k 6 23 0x15523a2249e94d2322724649e92d35a534ca8a508a61ca2896a522868ea3e11c4756307353c938d524a444908d1)
(br 140
(k 3 5 0x8894d24a3547b)
(br 35
(k 5 22 0x1390a1982344408712c24a4a89632ce274968991265342f97e22a4a8a537492911)
(br 162
(k 5 24 0x143304a09371a24585f0e22fa948792ea47c9e8b10ad484a6875276544968d522262c5ad25)
(br 135
(br 82
(k 8 31 0x6888e83093b0f2254b294b50c8f88894b62ca995a5dc1649b16b58c498a1a5a15a2485f4a99692b4c789d2c64b44daea12a2b4c99993764fc909632a25944eac210e8a88e9430d4455492520872426145489325a4a4a989b544cc89d2c69384ecad5344eca194d13a4548e82ca426a89d85d4c09612d253ca694b2a6a19272b4444d50ad62c4d84e9a244854d1122a4846a91d2644444ecd10a18b29091525a354c10d10872b5250aa9aa1aa9288723e1eca491d087304af)
(k 8 30 0x454d108c116634870c610e9293f2b44985694e1224a8892c25ac222524728a90c916f2b454a4a116244888a94551d12a1c4a683448a95a2552708a9226088e9aa2c82a95125a15a09b2864b4baa3a2c96318225414b50c388b24888ea7a4ad1126a046a4893a52222b094d0594e42865d4ad4942b41649a98f0e252d433544c8a4892a3a1aaaa04d4928852b46493f2762f42b4831821542454f08c548d513224d4302451d12e568771262649588314c538488e2254b184452726c449bb2d6c0856c0ad4f27620c350b228e132274d11ec9388d11d13224c4d8413524482c9221326a8a18991224a95e0b3a7a1225896b1060b38f6264d14446a8a70e610ea48969368e822256883136438730ad2444c8af29a3046a92d2523c871058a224a84da9658d1f))
(k 6 30 0x1411024ac9b9472a6574aa9274743882a9821e4588952c61ba9693d2d22ee9495124253c5288fa9a282b093b1aa44426d25))))))))))
(br 87
(br 104
(k 7 25 0x13e2448724e20c98813eb39821b410849cc152cbb89d17a13e4a4969722829d8572c61322991f43c43d1d0a8888a961165f8a7a924e48fa1e24443c9911f47447d6f28a4c47b0408ee26c418bd172284a29621624a82944c8c11541e8250ba5749a89508a58c9693724e4c4a296b4f43045884b94a4d44451d27a254238a126e51498a425348c8a3)
(br 106
(k 8 32 0x2d96925252caa9725fc90a4e11d484bf4342e5632ea172a693505ca1a4845fa2e5049691f0914549c9612d609525a4f453d2900e4e459d2723a143085551474fc4f494a1a0ee8f97229ec68909060aa4342e486a8664c5ad6314f5fcb384a50d1729382aa7a0ee9f97e878268b11424d4b094b12a1ec529552d64b49c91f07297e294b09212d68ba622224e4968912c253c8a8a527a4fca181dc4e97e474488a512e87a4a22a2c4328a927a254908834644f4434888f25a813d172aa5044891113e2c4122869722c68a858a3a2745a8a523e5188782e8265310f2304499812fc588b54344b850d0d20c43d6b12264844464a1a47416226e16c4ea224f52764c509752c24949696b2fe47c8a93926c23545)
(br 96
(k 8 30 0x2986b1722c54f12225cd885943c9b93d14f2245194308797293836811a5f8a349c5453d1122529f8b126a2a2a7a8658c2fc8aac24945ea1a286528a892917ea28e108aa9e28cb99372c63849e9252765154116526a3944b96b2c29884c50d2c243c7088794a908449154e42962fc2c9724942d50d16288843c444e52fc5e93621a43d1f0bf10f2ce4f4b92762948f94526252c908a34b44b426d255bc2fc8b8b1a6e2c44d92702f5bc988a1a1a47cdd)
(k 8 29 0x2e43b91726e6e8e52421b4468a904f8ea21a2c85d34647cb093d23a4b49ca2227451c11a3d93727a2c4474992828897526a21a8a8dd2324b4b79630dd22a9c8549ca5f8a50434bd1225849089928c435111522947093b0ae2345892a00fd272fc0785112e56c8c91f27a24cb792d272232729a72fe4dc8a895444b096326c2e44894728412716225c4d827c551121945889727e61c48a9e2aa49cc391712e6141a8652f48f8991ecb288313a394b1a22294a490d12a2850f04c97e4349d91528a384989390bd3944889f0b217e5888789f2543851914a9284950f3242e42e4dd24221a8890f136324b5))))
(br 112
(k 6 13 0x14e514649472ee4342b9530a727654c9692b29e51c7f0e614d434cc9512ee1b4548c10f24b49aa4e11a54ce5)
(br 81
(k 5 19 0x43443517242444354182868d524245c8896f28e5054d09620c24c3ba862648e95b27293925)
(br 135
(k 8 27 0x1111a21810d149c3fa22434551420aa56860aee22c13521a53c2c4889152de1dd432b4524711922729e90e2045086b06a1b42b48915211a68a3a15ab182a82a94eb082a8454ad22cb183709e326398be354474a491525643421d4f13b5341391fc7b07f3552711d07b53c3593906a5ac9589eace8885682f47329c6a87712a16293893a960ac49c6106e0aa458b3a7e116368a8a2e0fe49cc150c1ac509112862044d96b10e276459611824e43f05e895554a92e429c1b93204e90a439390e626525)
(br 159
(k 5 19 0x11d15a43856a9a354b19470ad3250d2a620c7f2c24e49289909e14c4748b)
(br 69
(k 5 17 0x8b9152c259cb58370fe5342f8a11aa4343948a87106e4b4434c11a2474b922226492931)
(k 8 34 0x21421c3f9952b50d26a1726a84450d4c416b594544ad1513550d27a524a09351ca8e82a221421421cad28e324509311fd0d1ca4d4a092949c6a84d89ea2810e938fe1cc21cad09221a2a4b58a645c68919262908568355472e2504a989b2b63998d10d324aa8e51271aa1b84d89ea69750d54b4b088c8b92862a53906a93652c2f8a110e50d6f0e20a9a1a082aa8544732aa344a993537669cc994751421ca88fe4f43249a8b12aa988324875ac3452109f20ca0a4e0a893e86a2213c0e6444438171425fc64a4e4d975042a1a50cd52c24e49696f3040ac990a91aa304a888949410ea194d34e1c43691d13235451cad4540c12723993113650496a4e474ba96122a26492821c2f94113e29c3588349d6b58c0c1434468570e20dc359a72ea4c4b09391aa4440932e52710ec9856a3a124509150f63985f2de13c4d89924a5ac3f)))))))))))
(br 111
(k 8 31 0x2fc7b1163549793d1520f6538a2a3a2b421cc70de52c958b10791aa2543d97201a9724944488b23a8c93e064d3127c6386f26a5dcbe91522e47c8e8ad0bd2c42b45e8be5c88724a20c3a85c97e4b82c453d1524a28e4a87513a21c7928a45c9388914e1942548313224c9111123a13e4744987d13a58ca38914c4ad92515a504938af11222ca194a0b11f4488af12a468e9012cb920e26446a562b4a107505547b20cbd112474458af1422c423e9f8871221bcb188b0aa2bc939072e42349f09745c7482a4938f610aa58af1160eca288923a12e6a865119234474a293d24a1f4930d60fa9483aa2e1aa5c8a12fccd28c6493b)
(br 115
(k 1 0 0x0)
(br 81
(br 102
(br 138
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 159
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 162
(k 7 20 0x12511a62cb292728e272ad93d1720fa2e468a5254415e928cf11a6bcad93d172998928929395ec95a622d42349594219e62c5292f0cf2343a894ab626658d490cf27c8e8b197524a50d2b14949d2d03ea725c4468b517228424a2c4834c49e87524e50d4b41c74935)
(br 106
(k 1 0 0x0)
(br 131
(br 149
(k 6 26 0x29d4b4c48d1221a44087531c31cbd0c61ccba9250a71612fd6311d2a45289f12e0954c4b94b4264a116a54c58929)
(k 8 26 0x12509b4cc2d89f09614c3595f25e58c438b18b78b11421d44893a31c9784fa7a664bea9615e2c62845f88d2741d9731251ad9b1331364584d863a4a2d45099e26618e4890218e2bc21c63a6227c58c8d16a3a5770af12552d4f28626229c2d8aa91a17e52d631422d431c4e8ca22cbb881286c582453956c116928bf2ea2d474a3a0b52fcb905789b2722447486b19e22c508a999b2fc548b92ea99a5218e2bc4bd5b09b1bc2322f5551422fc7b0c7214345650a121c4f84194a1064745f95133c19e63a960a52bcb116a2ca5ca4e07528e3394f08d47469d491123a417eb187b19e49c5494f0c251c4092a23aba89892217e9280f64cc4d8d12645498e2aa67853b360a752d4f09b474be833c8d6b48307b262584af0a721c5849f0c72942fc2ca9894f0ca2544e86319e21cb1aaa294488e91a256c4b8679024bc4f97a13a5080ce4f97e1d4b90939a205f8f626d27254748b91165d5290812d52d))
(k 1 0 0x0)))))))))
(br 107
(k 8 28 0x129175454a889d2624949392d24210ca39330f22524c8928dd13a29c4bc7b2e629a56a1a1ca4549093925a18c5483dad688852cb11224e4319152c6254968a92564b86e94a3841211eca70dd2a4930a38f65aca58950c65786e8978999ba4e454a962f64983d92e1ba2989c96a24eb989a8b54ac748a5a864c452c949512629691d14a21a888a59420c64cc728950f6544a297725a50c58481222709720488939152e50d2524b9312824745a8af25a50c9c886a224ac4348d142ad80caad8a713e14c508832324e45b22a50c52d2b33c2e44e51145c0b95250d2a20b943470a322944351d25248421a5a91f0ee4ac3292d10d374a48a545438467ac20ea2e51110d2648b8454b93a44188691a222579251ac24e4450d1ca4e4969212a249454888906133474dd1111628c8234c727437458a2a18e5288692e2845a9360588973948c873252454968a715e49c678b92a68886b1114acd1)
(br 103
(br 142
(k 7 29 0x41d551aa25c44921264378932864948c883a564443a8631d213926c18c92a1a354284e509b12c434a912609e4c9332fc1071424d9111aa4e43484e9ca6ac3995b0962a4bf2f6245ad27e27c1f45493914e284bd861122458ad8bf34426c8709791120e4d86f1a21369c89313e4fcad0538509162b49a9411ba47c4490e1ba9c8bf1060d44347325650ca98d52d42a4868d523225c26d2722261c9f97b1223584acdd2942d515)
(br 138
(k 5 19 0x2648b136155534a48ad2964646a8e92864fca086725a9389113e4ac888a5)
(br 139
(k 4 11 0x14b41ca511a354538a917e4342d8b5)
(br 143
(k 2 2 0x46459d2d)
(br 149
(k 6 27 0x58cb28b799b076124a18bf4c4af8b515a1ba24a4d8968be1a4378470f23a4c70c7444c5a0e27ca39531aa4d4979291313944b93f24253c4c519)
(k 8 31 0x17a17e2c615a58d111512f499953075234509611aa49417a419214c50d25a282729362222fc909671424cc9793511a25ea494127a50c6a84c9410f22244e88d1aa484a18bf1424d4aaa6219c9f92d1ca4e43a9822d430472916116d589f1112442628ca9622252852c52cbd92921a6ac26d534c4c484d8c113a344244a728621aa997349c830a0a966e852cdd1823586eb1606521a4d8e52842852f0bd27c304106638748de17c9b2324e43389f0ea2143050d1ca2548d0a99632fe12caf96714225a1bd3126c3f86b16751c7292f0ce27c499ab2fc24e5f9520748c260826cc1106a58a92720fe17cbf13e3948b060a524442224d90d20c8c84352709e11c338dd0de639ab1265cca18bf24a568529272324c43990d2d5070638868bd26c60a4e2d42d48694222c29c9ca622fd5b))))))
(br 99
(br 112
(k 1 0 0x0)
(br 110
(k 7 20 0xa1a3a58c568a2a52126388aaa9630450c60a2a53453c4bd0708a24c47442916454468474a550414141c4eaaa94896a9a20eb18fa3021545694d14a4ccb18aaa5ab089494b4f40fa4e452c9917a54c97a0e2349fa562969a8234a713a29422d154642329c92b2d6304a194529a4cc96a6225a1c423a52d394544bd312320965e89ca5210ea081ec45a5a52a3e2c2312a897122a3050d)
(br 131
(br 55
(k 6 14 0x29c1f458875474728a515a4cc4cc9521a07b0954ac972e41265c97e14a1ecad8adae663c4987549c26429c8d0ee2544594b0972f45b)
(k 8 28 0x2b64b94315e0728fa5551d222464239290755143458b12a3a4868a50c595e9984d98f49c8d12708d0f61dc4c8a526cd589328a978a295b096af815a3d85f13649c7492e1d4a197207749c2d897a5a2bc9ca9605053318ca795323a16d8b14e26462c978f62c4d594309ca96af8531269881a2538c10be2b45289312a4b48d09b1849982b1722bc3d91619b0ce29c92846a3a2e47b09607949d0d04e2a6989430672bc2345b07925e8c96729622caf9635ec0b923aafa5a3952b05b07b0fa26c5291a2561e4458e524e4983285b2a252c9685e14c15e468be1dd7705053926c398a912a2e4dd99b0271ec0f696a566acc98ad15b23a72855457a8a5e84c84c95ebd8b3a6623a4cc4983b3323049682f13a12cb1a4e24e8683da965f85dd2b2865ccb385344e95e244a88b11326eccf99723a16cb983d95349c2bd432ce1cc95af624ea796307b15ea595f04b22c83))
(br 149
(k 1 1 0x111)
(br 82
(k 1 1 0x11d)
(br 136
(k 7 26 0x4744d810d271551474c449d4517a28e9e9366ac28e5545548c8f693a9623a45851d4b1bd0d12725c5ac489260aaa8e8696127a5cca18731220bcb794b0de25c4988b5ec4f4245313a405954725e25ccb96f49cd5987434a59771ec2d94305e0a395a938d13562f45790e2969f84722a4b43789353c1265f9722622bd1f)
(k 8 27 0x1624389d49ca196124a1366a84d922136a791527e5689911d11d28a304a692522a4d94e0973045383549b4853112726245483031a8626c6a94d24a20c4495e07520c49c9995e1cc4b8a592726c388124af3048c84d8c11623554d0af0c21c4588f215e9282b51d4bc25e5680c4ad4745892515e438514428750e2a89252442344b8a70af1821c42896b24a4bc4b9368a81326a936534b589724a50c26cb8a3a988f62621ec8a82b11223a8c9161222920b68e92924a5696111637829c569431ec950a711a498474970972c4b908d07526426d4b04d8af3549784526250c2bd2909b49c9282bc4d12a2b49fa9a28ea28a191d12ab882bcc15547b14b28a28693a2a2ca26cbd1432e4474930b91bcbf4341628e91528e4b4949412724c51f)))))))
(br 87
(br 104
(k 6 24 0x9514214513913110e11c4f84382b274bd52c6088b41c16298a3248441d290a51cc939353164191d1721ca19cbf1395ac4d915)
(br 94
(k 7 20 0x6e91f25a51c609252224348382d86309510720cbb96737441d1110753ca28839430ca2542f9472225c91f08311d4b04449f2825a8e128aad849c9f45c374870dd0d62744c8950c624cad94e0b60e6418dd2b418c2293603e9360440f96b0d64c41948a94e418e10e60b42489d0e12e47b0a086718c18cad2b61dc419650d60839024e49882f20c7b1155dc1ac9908345c4e83287d13a2644084714e1ac93111394bf)
(br 96
(k 7 32 0x22d454b49c9272a628a888b51061dc9e8bf41c538488ad26c358e10872944488124a2c49a92107d1c23d8949ba10e1ec318a529a56ca79251024451511527c1e44397127a444a393f0ca3943e89114226c9a92d2e44e4d51270988c64894508d1223d8830ee1ac234419623846e84882854753c318830b61ac999aa0632224888358c2343284f24a568468dd27c13e41c538772b4419168681ecad1454348b9312b65cc9e89b25a4451f)
(k 8 29 0x1274347095323a4c43588387b0fe1e43b87d0d64489d17725422cdd0ce52c0bf41c9322e27cb087b21a52c4348715b29627c8696a0f61c89392216156c6522a47c5dca681dd714e422ca720e6e9721ba0f60f63e8309ba3a9632ca4745a8950c6a1a4d49c8d228e9089d26441851c4f1c20ca318a18a0a224549f9332b42656316b474418e5094a0e2253908b2d44089d23445c8c95320e5048a94b29e47525049c8114e23a3d8672645c8e51062d48f8771222b49b09689d0962e43588b15a4344084ea4e4fcbf2324d48a8e114b4842fce5063494b5856a9a2d44189110e508136938812c609149c5697224c4683196a57d0d23e1274342e47b116464b5915474bb851c8e8ad2fd4f04cd0d1ed1710616a49c9f0a217ea29aa0d50fa1950d1ca27c6e89c9224449288d106588a5))))
(br 112
(k 6 19 0x12f29a9988d11629a53c535194fcb889398250c545212ee4b48888ca721391d5171394ac235631170948f65e9393944a541)
(br 106
(k 6 23 0x45c4cc284a383392a2f2aa97b1334c428e3a8992c2534bdac62aaa58c11064d89327e45c4f8bf95523a5e4b188e9364c4b90b94541ecad11d22d0d13156ca292b)
(br 138
(k 5 15 0xcea18b92c62424e52f2c22329983049915a5154d1414749f9252b64ac88893)
(br 92
(k 7 21 0x1160f64f8b18962621d872af23750707b50c22d1726a22ea5955142296358131544ba9632de22d4b13a4fa1a18250c6e84b2ee5849c8a71cab581fc53a5a4643b9470ce3949794f22e9589b09b25e09f49c0ea98936838b0a2e21a5689896f2c211ca187b1361acaa9352a24348c94f12c7297a2d69f841d4514b17a2f28386713a26d2727e58511)
(k 8 32 0xc7aaa2968688b1060fa9c96b12f1814e51914b21aa28ad12d132958a59334c4282938264dd0dd49c7d07d41c3783947d4ac20e3e8e64951d09f1a439493ab621a22c56a2206f41ca59712ea58c988c128e48410a0a751c992ea584a29512525c449d552de13c3f33652c49d070a6a4e4189897a26292a1a4ac1bc1fa5a11907e504dd1a22549887b0c6494a39214e44b8495331472f4b088133e4ac9c858d3117b2520c2a38731523392b09d25613a37a5a56c0e646a3a205070fe5dc1ec970979329094b63c23a90925182b985349884328a274469070d63328e8d125a4e5274442628e9ca4d82aa868dd1a23e95b01f5631ca4e51d2a6494889192625848682b47d22c99a0e4a4930afa1a4bc9294123251c9c86f2569f917))))))))))
(br 99
(br 77
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 87
(k 1 0 0x0)
(br 82
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 149
(k 5 26 0x6ba22748a692e514ae95127a52c5e92f19a4c472939107274608ad2421e4648dd23258c878a7)
(br 69
(k 7 32 0x5c94943c6a9390b12446793328a14d1d12621e4b8aab36076525632e652ce911d2222143e8d516341ca58974ec29225cad13a4192d0b19493a42e5070e61946894e23a928749121724a88a9321d26089992d242988c90e9464668dd)
(br 65
(k 7 28 0x3350f0969552666643c90727a5d50f0b2a3a5396726e2c49fa7621e4b8c126a19a94853a4a25a98829d0724a484608ad16216d4b11d46421d1517a35c35c21caa8792ea5449f89f9ae12253a7625ca584b94b4544ed3117a888e1)
(br 29
(k 8 29 0xa743c8391d28a58c6b9311a212c568548b64bc3851910f52c2962b62e4308cd0fa29e548710962643b8bd94e52d0f2624642e5071ae7485ca5e3048d043d7b26a39438921126304378cd234979452c614c3c90729616cb10ad14e3f96b0538b11a2484968498fa4fd1d1aa5149a92508d4c421ccd1c21c46b84c87b126274608a920e15a3288e9620e62d8569a217c388d544410e568234e92a44e8c10ca2f4688b922412633c8389d3a438887aca21e328c11112c42d8749072a46a8860b93a4688c117a35424cb10be1946b8ad12c21c7f4ec15b2b41eca728a748cd11935c6085697a0f64e883972454a58c63246e897)
(k 8 28 0x4a8430f25447311d24c8c91129e2964fcb194349cc58870952c49896b0cd4ec608e105e09315a3446482b14cb588918252c9d84727425cbd09d92943c8e822287aaa5a4999072923295d27a2229896510751420e8ea72222a58e526a0f614d1525a464b91ba1624545e88913a58c9992129643c548ad0ad1ccd708e9151ec5c8b120e5aca58a917c24e8789320e52c3995b1dc3a40ad1ece925c454d71822225e8c91ba2e47f013a469d2354a397b2ce4f44a8ad17a2c4979211ec2989319235c9f96312205e8de0f6469252224d4e912a23a90849ad61d23185307b4bc6b8651ba3244b19a16ca7)))))))))))
(br 135
(k 1 0 0x0)
(br 138
(k 2 2 0x4fccf)
(br 159
(k 8 35 0x29a17e8696326e568a51522745a8004ad22c1ecc913229c3f8c108c88ca5e3d97b2c65052728626650c29cc12c6634d693524a4644586b1625ac4359f2bc2de5f9470ca4f49788119215e6ba723a42fc4b89129e35cb58e524e29c9c99e064a8a4f4b89512c6504a48d7384508990592c40f6324e12143059528e4e4434cf1ca4d45a9612ca4ac688a54844e51f1aa4b430417e54d552865dcb19852ca5143f93d29e5c9610bf2649489d14a0af1ae9697a4dc3722d49b9c2908b11a225e514908d729e4eca099e3542b50d1ca49d1123a20c6694b)
(br 165
(k 2 2 0x96911)
(br 139
(k 7 42 0x242264b08e924a3d97b04a44ea4e5ccdf9673161fcb497511a4d4aea8657ca79312924dc9d96129a4942e56f24c9582b4bf22c49cb10e554c49d190d71ac2fd630749824aca6a5a272294588d11ae49c5ca2215e2f45f9272c64ac68906434b28d513e41c67933)
(br 149
(k 1 1 0xad)
(br 142
(k 2 2 0x88907)
(br 143
(k 3 6 0x15e2e53921a57519)
(br 144
(k 5 24 0xf649c429332925693928e28ab18649ae39452935282594508b116a5844f867a32354688cd)
(k 8 35 0x4e4b92a64d44294726e5840ea24eaa93526e2324995a504528b517a214a7a6652413922cad24e97886a5254451d4502bd814349b9772a254ca2a4a15114d554af50c14d1324e41ec672b4cc98714a2d4a288525e1e44ea4e51c4888b24a538cd0569612a25f8a728e6089791924a1c4429752f621cb094505ea4a998b52864e4d71d20c14347292f1aeb18d50648a91825149d9652a6354a089119a2f45a8a52d69992733c29a439431625145a939116264748cf19a3945f906067a3210d4bc9c93b172594a097a3445a8a51621ec5f8c10b117e578b793210d1325fce134e65ca093915a4582550d17e9489ea6e998e519a3545392726c3049294516a2bc9c8d51ca9889f049cc12ea544a288329a33453a521fc9c8a92c62f50713b1161cd2d0970bf27257c58da71ae4dc4e5872f6254af13e3546890709b2766792f21a39511))))))))))))))))
(br 89
(br 153
(br 131
(br 115
(k 1 0 0x0)
(br 157
(br 140
(br 135
(k 7 21 0x1022c5551421974f454d75544b886a9715cc5453925a2aa3354914927acd860cb99263241b8b710e296aa8aa9aa2c452c488bd2949694908718e3246a83f5ec35a3d89b10e67ccd0a14a54f0c0aaa1535545a8972d2ba8aaa1a2e2968baaa2524cda7e31e2dc498b112921c54d392ca52cb09092fc21c554529854f4a48c5ada2fcb89b71be5949c94b2c2a08b09a71695b49c8aa96213952d651724b547)
(br 111
(k 1 1 0x97)
(br 75
(k 8 21 0xaf59c9e9631aa2d44a8c713d29e5043090e15a9f8a985aaaa848848de1622445e86f0ea54c54d39334ab8b18cd45c19c2c4ad0ad2dc2fc66ac64e42049697a55c21c9304a97a52c911391bc1aa588ad212254c75c415a2449c84b2a62d5550ad58c408569621225e8258ce184a093d21245c49a5e0d234e8b85ba822a6978b10731626a82590e05b2dca90af18421a978951624b46a88715259c408632ae4d8499090cd4fcc70979096bcab84f2622bc6a8b723cc90910b1254b9)
(br 99
(k 7 22 0x272418418b112a194b185496e6684195e1222595725e26c20c5893f10a0fc244b705526c9886312608359c9f97e31e5cc6a95e6481125f86332e53c9f86510222c2389313a2c47b19e244848ce07b192669310ce22ca096325e2dc2c4bf12637864d092b45c8a5)
(k 8 30 0x5a99a106508a5a6210e5285b3545e86497e4bc0a921a4f44795e6a8811121065284193a4bc324bf1292f44a8f60bf16a57926083334cf0de15e23c4e8b52c6848b105f99a5b84187b16238823caf0d52a4670a399a4281ecbd12621c8687110a2dc6792f1622d53908b0a5504214a11622f4678712b42dc6a8a110a3349e81f0c952cd385716233c4385f8de2b49788f06f2d4a793617a19a4584e953192a592213922c4bc752e433c22e51cbf19e16cd52522c24a48489d35e6b4d3864b2e554284ad54c478a390e15ea785f96e12a14266ae619267c6bc4f11e2c2b99090cd21c554ad1029783397212f324910b92945a4294af10a23c348a799e63c378b706e2fca986720c554b889e97e2bca996350473)))))
(br 135
(k 7 27 0x15d584bf8a529e0c70a1334cf843972304a396d0b92dd610fa2d4448810af434d5159424354354a1594568a7a7a1422b4ac965544434544aab1e4fc5854f1823342f48697212a5685696ea985c8c0aa6335491651aaa685fd530585531ed752a23053915d1532fc96963504a58b1)
(k 8 27 0xa11aa54c1d4a98cd0b693a5b8c707524c1d42bc9b1ec6083d8a90e6354378cf19d250948ea9790927a1644e5170929aa304ad021c8f06a99a4c55525e0af5549788f26c4e4850acaaa23d7515515ebe89c8873045d42bccd2ae51c408579aa28e988cf52c4c497a7e9295113d42426c27225c439366accc9731aa9286a9821b4429313022aa66857a7e54466d092ba949922e452855c97a964c4b504b94b11e3045287b1be2a4669a149448858c9f98514a9287b125325611021922626698e336c88b08c94bc4c50916154419292a7a2e6335711732aaa28b91614a52d066a4a4344d97d1255cca28494c92a212d4b0f6284494aa9450fa1ec6714a2e46f88b2c455541)))
(br 165
(br 135
(k 5 16 0x2e21715645095e5742bd3951ccd2a2504a493d21a2c255451d41424cf94f)
(br 139
(k 7 16 0x2322322925c87b17eb88baa722725c4488cd45451c5c8df11625c608cd2a22452d0b956442452545284232849393244b484a7a06b5454249f19228acb864a7a5ac3d88b122464a893943412cc595315e3544e8a6992464a896d1224e4ad)
(k 8 30 0x28e04ba5e9298713a39456858a925c460ada2b29c93710613e5082fc6497114266b021393344f8c92bc3359f17f5345b4a51514b49e94121a2d45c42f46a8354588c92aa8c90e22c5b89b282a397d06f2844c82dd8b10631cb58af2ba1ad830b8a8e4946399e25cac94d0bd15e31c678cd2fc395db1192b2232c599b2ba584639414b44359f4c432492a9e09d1554345c9370e3a8ea98973b618527caf0714b451d2f17167c72a322e2a493d29e564a6a120ac97e395250a14bc5c9712125045aa8a15954c0cd51c5a95e102518b727c2d46f0a162c041a325785b4518964e43486a89e2a44d96a18c5b58b25a16eac8579b70aa26cc59451162f47b51c4b90e0418c24389f2fc424458a52d64b45088496a6782e4cf67ca78869532ba31c459251cf51caa9394bd15)))
(br 139
(k 7 22 0x2524342bc5648b097116214b78c90962b50904b1164e45799a15e22cb78ad28e12ceb8b610e5c93d4dc3d99f09107b09719cb28d528e5bc2d48b10926266864962106528b69520b622c855ac568459724e51916b0cd46464ae62326f8a307b1cc2452d)
(br 77
(br 181
(k 6 26 0x3242629293725e2aa849412dcb886715a16e8692e252638668f6142678329263944946a8cd17a55c3185f99e1ec64a8e28e425450cd2944f88c95e0e5464b91be2aa3346085b95a31ca38af12633c4fa2a11921cb5)
(br 162
(k 6 16 0x14712f2124c4569c3554d785b95325e53c258b919e244569394a41424bd1515a63c9ca8225e498c596a43433d37)
(br 189
(k 7 19 0x18f0bf0e616f2fc1b51c5a98705fa8e97867a9e08b464b909f16a2d837851c7b2fc1cc6735e66cc901199b3349c92e09e12925a59d0921c5f8a7967334335551294950f033ac63043994f19e27c21cc912e2fc9ea6e1634543388f14a2e45a93d1624bc334848b12de4c51906717e265470b519e5189492f25c6f83782449f16a144408a112e6689921a2c49ea1e25227c3354d1be2646387b21e23c5891927a28c25d2f09d2952554c334af)
(br 205
(k 7 19 0x4bc5a9251921ec5f90f2de19a4395705ba1e16a668bf25e19a968c951c244668df27c4e54121a0e52dc5a89f1535043d9292ae3246f8974c416e8792524c19a2fca311e2945c8c90bf22c6399e0bf51c2fd291260f4465831473242c443cc954c21cb50cf334324a4a5e13e29287a5a15319c4889f0b68a89792925d0909f1922fcaf)
(k 8 34 0x4b0849922fc02e948073346f83999e4f819a94aa659cb796303612cb712945417e4644793e37c638a316e394b19672de53ce191560c5888aaca21c9684a88496325a53cb3a1e5bc2b887a4a354254aca6255c5297f1623942dcb906e23c43c5b8de2bc458a301f97e0dc5088b1466785549f21e224b294d193434519392c62c496b5e0e617e5190f4541ec3190e12a28c66896a385f96a2324248792e17e498aa853c6492e67ca38671514251904392e9288b11931c22ca521a24d2f09f21228c5e8a916a2b4c78951474bc2b44599e25eac850972212588398c71ec28ca504aa528789890e21e968930932bd41)))))
(br 181
(k 7 21 0x5090e0b625e5a8e533e678c716e15a4dc9711920c12e66a4a25e5349497e458c905b04399a304549451192fcb189551c49850a2a07c5c93716a10c638972bc4644244b84b962534acaa610e948bf037d2927c1b99a67c978d611522c6395312e4a44652f24a5150d)
(br 53
(k 4 8 0xa98d58962bc9b9630e6bd893)
(br 73
(k 3 4 0x17e25c438b7)
(br 45
(k 7 31 0x19a28d290734bcdb99727e59ce19af2865bcb989490625ed3857b565149892d05b8af43c3288b0af28441945146584e19af2624bd4706733c16e4bd7b10a5f8648af25ecd99f1ec5556306f0dc4645a82e484b169787313e54c1ccc9153116988af26e04a8cd27e61cb785d336dd93d02e13c7b33e58d0f12c4254105b94f15e28c5f8f60e66a857b9615ecd8cf33e4bca08372c6c7863)
(br 103
(k 6 20 0x978c5a8e8c9595ec5090d0460dc7b28a2945c94126e58c5a88a871cb531661d7b25267ca78a388e324c18961091cc4599b28218ca98372c65f925)
(br 49
(k 1 0 0x0)
(br 160
(k 3 5 0x4392f14d66cac90f)
(k 8 24 0xd516e1ec4550f162264a290921a2845544e5194bc3352508c863884a9aa788a8cd25e2fc6aa8e0a11ccb909fa3227cb098b2ca534ac89f9722949290e25aa28a78a997e9882c953109464af0b967c7b26e05fa8a23c5a8c91aa62c1ecaf1914dc53d0d07b1ca8c85f93e0f65184598b10627c239370ac2bd53086a384952d2325145a93f17e17e43a5e0d8a3897a3243d630cd16a1191bd2f18e1326488317a60c4f85196e192ac88caa625c13222c53c8490e2f4608b551ccf93d2c687896bd82585f8849924c45c83714a71c134af0ca20c7b04c96a28cc18bf10920c2fc8c8c94bc1ed8f21c3b097ab22de22c0f99b0cd07b21d0f1be28c418c712ebd8a7a6221ee3812a4f8b935628e438ad17a3d99b38e20c988c714625d0903248721a2b46092d17205921ca118e07c2389712abd8a32bc2123d8c912e464989532dca28354578f62543789d146116978570760e64f95306e5f83559b4dd29)))))))))))))
(br 135
(br 115
(k 1 0 0x0)
(br 157
(br 111
(k 5 12 0xb114923e5b8229ae1625e9392525042c49eab60f64a5b725a12e334d5)
(br 107
(k 4 11 0x30265d4d14d54c2dd1914a504335290b14749f92d)
(br 106
(k 8 28 0xbf4647b52c29eb095f2c654cca97d2b6594ae857aaa2048b8a133422c9f99317e5b89cafe30452c52d692b6a88b2a8227e2dd1f14b0933064a4a3b2656c9f9a711e2dc58a1a19a8e851d2913f3245a88f2aa13c5b8c2a3a5a45899914a334334334c71172bc5289faa218ea98584cd69c2946696216e334b94644644b8b918256c5a8a147c16ec29bd0b7584a58952524e460969505751395642dc0cab89514645f9172fe51c609414b456cc08cd17e2323d865d7164c5a8d3ad2232b68b8a3e32e968b7ac23044b5b71852de52cae8a936e6bc6095b50430a8eafe9e89e8b916e2946695928231d4d)
(k 7 23 0x11705048736e65cb685d2dc5883d8cd17a5b5170b94e54d0ad2d433458aaa149425470ba8c72aa60c5fa9a564668694d42d284aca53c5d51d0b11162b4324912822f4a88af4645341628b8c71723d8b5161594a995116150456d393044742fc5ba3260ca78b919a5649e95527e424529260973052d02641ecad324508690de4245eb362e44b8b723a24c5291919a50529))))
(br 139
(k 7 20 0x18150c2b42b54922a4355b1092442586b14a0d556c589722b64a83588b1726b85b8df3342b68ea3210d5245a89535a294425292ba3349c9350c0a124e56d22a4646a8df52c2b250ca68d711e1ac5ca122545293519a4b46f9391aa33eb69190b74753d)
(br 163
(k 8 28 0x50c92992304a684b17252d7b2722942d8309064d47b2c254c3780c212ca789d14a16c609715ec5e94d1ecb107b2545a8a797e073065286c591929a4e4a79610b727452caf1eccd2c62924342842dc529812c4b09514944756912552c4a8e509623a5c8b515e23a5684388f0de214a58b124a6093623a19a64c968e535e928afac618b494338b510a8a93f09b5345789915a304a18c610e1aa2c45a5390c750c57889474568c111e2542dcbf296458b48b89812c2a69492866b4b29411624fc4591d2a646509)
(br 132
(k 5 20 0x23e4d88f99a5b9a92ca5245796312653c9695b5345689516262c8c91d)
(k 8 23 0x4d8b915b1ac6f89729619a19a53d5b1354f4e597b2c625a17221c7293d5341265c9631aea08ad14f4a4a1ab20b12b650dc52522c626c9f84d92e4884d8915c48a96d15b50426c6b94f13a31c6a8b924c5b44f4d51222723294321c418a19428e85ed5923270ca79cb2da1361366393f3962851d14f56c2b6668c6136cf8ad806106564d704b23e398d60a512ca78b69aea5812cac96d0d747d4b2c6c196e1251aa2749f12e1ccdd97f15b59cc381f86f31cb184f95a30413e4b96734e5fcb18c72e4334df06f0488b126c494431520864491909b2749f99a0de18c4c93d4742e4a50b12844188e98f27e5f86687b3162449f8c114a58d6d1751be29ea68baa521ed5b0a4a9a4a48c896a821253356361cb70494cd10a31c4a9360d64a43785b89924c5693f316648b510637c4b9ae1930f65684f44a95956c4b9aa3348f92508f31c9a84789f26c6b8c13165785b4a696e37c578614b0ab29b96752d53))))))
(br 115
(k 1 0 0x0)
(br 134
(br 139
(k 8 19 0x3541ad090ada322445d48c9494252f0875149884bcd711e3553d13d12a4249896a2a216e21c8b2fc27a5144d51d1aa6489d1512d40243e97e2f43247357c2c49e8a12e45848494515b2545f95e2e61626a85ca5e2b45e8cf12a2729896112f4242f48303710e424a496125e5f8d706a97e57a761161aa28a849920af22cbf16a2e4c108713935c479530e65144bc5f9451aeb18af28c182324a986092e0e64f8438d635d092722761aca185b2ca5b44595e09a99225c5699528a67c9da129784b8c12e417e848d70af464a305b1166aa960a14248e8830af1742fcbd0ad304358b106e5bc438672622445c8579465147b)
(br 151
(br 112
(k 6 13 0xaa85190e15c27e4ecbd25c28ac5a8e2ae3889d1472aa5c89298211628c5c89d12227c608f61292b52108733c48499)
(br 72
(k 6 23 0x27613227e4d46b96e594928e512a6488ea9e284a2842a1218e3184b8d627c3247b0d70ea2849289922a154358e513a254428ad1462d84b84ca125e88cb0e192264ad91524a5154b08f22a5c8c1)
(k 8 25 0x10911d033d3b4e49b27e6dcc394710927c439451395a4bf12927251d55053d39554b904a4a127a1743d88f2725c8508c0a528e840aae23ad88ab87e16e8495d08eb026785197a212b094709b102c889d98e10933d2146412a518852b652c1d92936227c3e8c724a2dc498b935c26c4ec5e88e97e4551924253ca29871824242fd4713e23a5185fa963946b9622a62ea3325886aa522645a8b2a428e9871ca2329e88e99e1934748129227a848136c097b28653d9b3524e4ab9471ca61cae95535e58d61094a12a588fa9a109604ae9492c24853f10923aa2894961102354a493924ab4857d2116a27c4b8baa962642552926a54ca28a59024f44a569129102aa9251626b88f8a492907e1843d85d10e4fc26cc72fe9d921304c9)))
(k 8 26 0x2543843253b1224d44b98117a3046ba4a2144796b1464e48c91d09ca3a26cb71aa50c0d53253913d52c6b98527e5a46795326a2e413b25c31caf3542dc9b2ba54cab85b9ae27a6788e9462724f86bac68c864a1212e212648e52c62e42c4d71aa12e9c95f53415f2bc8496326e494c91ae6b4354baa326244fa42139324604b8a3a50ca48cf2a628c9aa8a8f83548ea3e28c304518952963548c93e23aa884fa6223e908932d4284378c92ae214ae93926e1929091d16a50c418d5276a38534a5a3e2125b92129e4c449947454384b694f16e4645c9091ae5ac9d897142355291313b667cb198b3024dca294f0679632aa4c4a4a4a71c589974ec24a70a422142bd3916e464b58b58b72a662c5a87b139464648b14746a94322a424bf)))
(br 132
(br 151
(k 8 24 0x13d2d44b465cc096b35d1f17e27ab18a48b92fe5944a95b17eb685281ccc945cca9812921425a94b2ca292b68bf16750d6928e39452d350508c927e2b5611ca4d4b2a420c92ce515611ae1ae5c8e52c651c5fa8225a6386645089517a2b4a3ac231c31cbf26a8a8528b0a9651c9d8c927aa7864cc0a8617e8a99514a52cd493b1ca9482b4c947433c8e84794b27c5854716224c3d8679421425685c89717a33c9f89d2dc728ad847aca2d49694126a52c9f84799e394569920c62ea25d3b31c274638c909d5f4bf11723a284248ad29519)
(k 7 25 0xc906b2c610a6496e13e51825ccf8ad54c27c9b30433444895106378a690e1923d84491629aad850af61129d82b4c11725a8aaa3a8f828d4d33c2d64ba3227aa18bf26a4a44994702f412a2595ea58b1146244ad11e55c4748b0f633c8c8cd1721ac9d93125a1533244e84e97e4dc4384ea3a4a431264a8612e5886ec8b23c3d8a19460cd464b92dc28421c9f0d24ec27d3d2620ad2fc7b2a612e5885696328c27cb930517))
(k 8 30 0x9ca2e2925f97b27626ca788ea3e56c2fcad27e5a425d552622f42fd2511651ca085451704bcb927a4ba7652c4d93709735c9894f0850a14743949d12235c9a94112522e9493711e5b85f8f614b45c8310e22e4f8a511654ca383365d4a385d1222b4a315549428c5c8e222c2587b0ad2fc72a5e1552c29789131e5bca095f0964953909f54c4993b2627083549709f45c5c85ca3a2c65b96f10e22e9b9870df2bc6b9351254a42a92d13a22ca994733519016111653ce128d2f2822bc6b8bd23a4c46686f2de5ac9d89326e214478d5464b503856d2d656c9d9370de2fc508a91723348e93129e26c458b71aa28d1933c6384e44a525162244b18cd26e8c8d729e2046394529a50c9889916e23c6a92d23a648c105c9292824d51912f2fc2a9530df4dcc38af10e2b68b8c118e33ca388b2964b45aa2a22e45521))))))
(br 66
(k 7 33 0x12c2829094915b27694890a9629eba89ba2e12a2a89493a14a9e85aa724941125088727a20c5a93e668a8a3224a5e8388bd13a2845a95123284a1e5149892f09893728a494bd10f3544f51d25c284911361aa458839461224fca395733261ca59632a222c908952524c45689d13253c9a92525e514c70bd44447515049a3a4e49495f26a504a394b28a4c44d9562126b89f99e09a43c4fd212724a49d94522a31cc1)
(br 138
(k 8 49 0x5785523a9484343c608df14625c4592508ea1e9f892a8658c5a89fa424244fc51c6aa1e4444a95314642451cc71822dc558d7172969452624649a883a5e066a1eac89f33e24ab196d26220ea691116a50c9093528a04b25d2f21221e8c87313635c438ab52c4fc28e66c589652e2444a999723a55c5397d43c2d89f8de2dcb98c712d4e409a96ad221eaf96353c60896a86286aa863a9615e5a866a4227e4b8a31c24646b90928a4d498ab65ac5e89799e1532ca23d4912a5b43354710f58c172ada3a2d4928b124228cb59072721d2252668b133e354b68872c64849687352c978d72122525593505ca1e41d430ab4c4354ad28a21e888df45c868e717e5049b91f)
(br 162
(k 8 41 0x9c92111662c5f96b0bf19e4f4a98e525a2dc4faae5944e54f0c4a2e5dcb092d1d22dd3729a22ea39291174bc3589b2e65ec6f8c7043939102434ab92926a4bc7289d17a534e10b947cb484096a26c988d718e334528569922dc67a964fcaa82942752d52cb996b31624abd94f17227a9c89796a27aad88ba621464195512f2729b82b51729e26c5294754c6b84849ea2e54c9c85697e294aa9472bc728df18e1728f86dd2d17e53c6f8d715e20caf96b2b64dd3f21a8889f91f2ac2fc5e89e99a4d4948a523e2b4a485fa42594558a5a1a0f6334830cf1d25a8869925ec1d290a7e31c6fa763545894121247410e8e92d25e5eca59472768387d11728473943)
(br 157
(br 111
(k 1 0 0x0)
(br 99
(k 7 39 0x28249aaa2650f16221e908879292546b87d15b2b48c8de4d46a8a52624944742ca8eaf6264848c10ea0d543c6691d12a59c60a5a21e388879432125acac95d224a7887a6e23a14729a74a725743a8c1306564a8b26086908244e94a49a82d9191aab784c8a919a9e84f4875243e93110f2b4928bd95d4444646b8871072754b02621e4593f2c6418731922fc558e712e4349791f)
(br 135
(k 8 30 0x9652890810c8304b0fe4383f93a6a89ba8254c10c4f07b23c4d8438a52d49c850a1215e48441926668991622a25e91105ea8e58c5488720e8c894894a6e4648889909e17c5ea9620e13c41c7f4742bc1ec4795b0d6668931622644889b16c0fe1d4b50b50c61a4d38d6ab8a0883a3a1ac3d85e93a2a44654713254c6f03494a2643891116254c3787b1022448e9290bd4e4a70d516a2448489317a2c4889510a12524e88e95e5c85489d04f334b7052a42264388810f62c44889b2124448e86125a1bc1bc9b94b2de29d2916e4584e52d16e484c1)
(k 8 39 0x4b42fc4f52d13a4bd252d24d45a8b91424dc8f8ab19257c9f81cc324af22e15c9c9c22c44b886a6e0525f96115651c8f8b710e3346b8a125a908d512d2947395528212f04e895384589654e4418ab2ee4796f15a17715a9f96114a909632ce21c7394713f47c6b856a2e12e5e8a90af1cc51cbf10d52c4fcb91aa2dc9ba3225a4bcc08d512a294739552824fc8caa24a425e2724b84bd3955c4bca712f244c293d1067084b8e608b4bd7712f26c17e9c95e1c29288716e51c6b85f93d15a5851712d58c52855a422ae48497a6e07b4e51f0ad434589411aa8897b0af222839430a5a3248466a1213f4b51d))))
(br 134
(k 5 14 0x25e19229d3f2de55c4bccf14624c418af1565c4b1911)
(br 161
(k 7 25 0x4fc0a5284cd3022f4b695929e3045c93d08b2d50f2961214248387b2ae8b84254b4bc23a87a7225e9a86a845ccd52c9f97d2a62f52508495e21ca598e4c42bd290af142b58639174442e4c093d16a53c3052d0b627443c9104f294242878d51523f92526a4e4a59291ae4c4ab)
(br 181
(k 7 31 0x2964dcb09291063545e8c117e3248f8e716e9c862d2f1ca5dc6a9530e54a48f96329e9f872a4a11f26e708971aa3252111f2bc33ccd2de35c4590904f49096919e6149a94d2329ba964c4ab8d51574949487b1922fc1728c9292de126928b717a33ca68708b94c46255f1aa1c29b82e51121c38491153324bb85199a35c3588b4e47381828492152cab0970be97884ab68b8988ac92e83883a3a20e638df)
(br 165
(br 115
(k 1 0 0x0)
(br 107
(k 3 7 0x25a2d49a89525e4dd17)
(br 152
(k 5 15 0x1114bc2d53730a5bc9492523e3946a8a117e32455921)
(br 85
(k 4 13 0x1092521ec6a94118e4fc9a92d2424948c94f)
(k 8 38 0x22e969830962c4ab89927a4d4928bf09754ca68948b25dcaa88b92222e5e97f27e0508ea5195717e25c2b8a707b1643184b1322f49295326e30448894a2e978112519772e22c44a84b0c64d49b95345c830991828f8a98c12b42f4e53844bc9496128e46452a4216a53d0f14f41c32e2bc8797a2e4458b125e554c093f14a485090b917e304bb89ba8e4d8909372a6648c70973544f4508c935a534a49472824649f95924a2946a9352a64a47290f25a37c3190757c2524596e12f38414e979110509322e4e11362dc6a91631cb194f146678204908b716253caa89125c4f8a7a5251c398638f622c8388796a4b429e8489d1aa26e29507181494398b92528b88b9074bc10f4946a88b2a22d4a4ada5642b89d0be1945b9092aa4dc969290e658ca790633c4389b17e32443ca09372aa4bc3e92d1724a4648bf4e44dca089b1062fc6495525243d3523e464cd)))))
(br 85
(k 7 30 0x8ea6e969392226044b4a99631625245f8a112a54884a7a1d2a69470da1aa2d84e51d302218254e94a49a82a50f49498887a421223543693f4641729b9161530de51c2f89f43c4787b24aab9170555091922fc6393917233d632a63f88b92123a2f42e4d525221ea98569224d4929571c21c28c95f26239c6b89b29e4b9730e627e8f8df)
(br 155
(k 8 41 0x3544a92e8786334e4d49892927e194a395323ead9171ae33c5a9773162d9830e6193304af0af5ecab8aba5e0ea5b81aa2d83350f4b4d39832ee57c9a92128e33c8b95526247c4387325e55c57ab65083548b95329a51c94a1e4e57310612e4584842851d16e124a69252525848489d1022448886a8b522225cb097217725cc9aa63050f1061fc978d62726486aa322fc43d0709316e06689d12a4fca994d1724a4928d68788f15a09943c5b0fe4b95710644456d7325e57ca38cf09741c3991f1922fcbd98e15e4d8df)
(br 99
(k 6 21 0x25a5e354528630d621ca795309356c3d8264bdab65dc56c5b316244579252c622d0f0d5212244578d714a4c48e88b51c56cb719e21e418c917e39c4d91f)
(br 111
(k 1 0 0x0)
(br 183
(k 7 28 0x12e608c919e11f4e4ad98b1aa578b915325a5dc4e95b29e6694d1ae2b6848a6a0e5545f8e711743ca38a387f07b4249c8af16a464648bf24224c5b8cf1ce1cc6b89714647cadaf614f43c8fa8224246531066a724b4a792129a3545f8e72aa4f4a098b21243c83ac620e2e48493d2722d44b9191922fc908cf1ae39c3988b1462bc9891f26c9a8a496514a554af91927a4d4909392ae28c4b88b4744253f)
(br 61
(k 7 25 0xa795715e8b9312aa5048f8cf16e51c978a386aa5a4d49291915a2dc9892f1ca4246092123e508728a9a72484608d512f2e4ac94f1ae2bcc194723a42453d0f16e9f817233a8e4d8830294a743c2a6948d512d29c2bd25232444334472e626c9093151cbb89490e22c6b8a35ec43c43ca999a4e48893d1062f48c9172624bca08a31368389c8e60e64845799219e5f8e7)
(br 106
(k 4 12 0x29e5049093f2f65cca39250b64648392f)
(k 8 34 0x9ca220b912a9c94d2921c29e8ab9391165846110262c255250e12a423270b0235c66866a3e1390b154ce123e324af94d27a334a792e0913846b8cd12a53454c668b98bf2ea24c929610b653d6319e2be8fa7218ca3b2627a32e33c459614e48fb0e19a272888d72b24c4a68a117e4949d14a24a9a84443e8cd4b44a85dd57494508bf26a32452919544335211ce8b91d0d625a84819a96a9e4f49f8bd2324950f08b23e53c7386b28ebd9070378c111e878b517e464888bea3a25c5c9211161cc9a93123e33c738a326c0394a321d3f1922b44e8b0a221cca79510b90648de8c94f55cc991f3062329295313e272204488bd19e29464a2e708ab8a33346b84449726c909631194243597d23a41d2f17507f294aa94126a49414a6693951c418e11ae2f46795f2324fc648bf1ce4c45182e67094f0d65444d95b2ae8c92123a45d2f0cf47c5ec8c89725e4fc96a0e42529)))))))))))))))))
(br 149
(br 115
(k 1 0 0x0)
(br 111
(br 151
(k 1 0 0x0)
(br 131
(k 1 0 0x0)
(br 85
(br 116
(k 1 0 0x0)
(br 81
(k 7 29 0x2588b947112524259352be112b2a961d4928594bd2ea8c89f90623e5087f11e119594ad2822344f81e4509724654d03a8b913a2649a9ae2f4aa92514225c4fd091065b857cb914735ca1a620b9514d50aa9ae4641e94514b4c42592515a20cc716b0a55d44887f22e49c4fd414742e51504b9725889f9152a2444a09312de1acbf)
(k 8 30 0x1ae4d48b8e631c5692528223ea685c9450c729a1448b8e616129a2a49a86112247c529726b9414f414a4f50f282a18a18af9729889884b98323e22c2f85c9ae51c9286ba7a7344c54915a174538a6514ada960e62865c8d64fc5544ec5293113115f4f55315350cb90a51cc11f35c9a9452e4a494322eba8a5a8243c928a995a318a587346417247d3d142464a587513e2442453128a6a8639172a60732f56328a2b4478a11aa2624d90627a1cc4f53f3248e85c86a95313f4dc3889728e45c630b950ca090f0b956c17cad24a324508c72c42765c826d094c42388889ea6256c9f9ae0e65386b1061aa8c92511f2b45091d2dc5148e93116e20c399194544645c82844d8bd12c1fc7510651d3124a43c8b88a9172b64c54507315a84857d434fcbf)))
(k 1 0 0x0))))
(br 153
(br 95
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 79
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 61
(k 5 27 0x2850908a95b2ca748950c72f4ba93933e55c92873142294688cd1722a46aa3226ca69071ba5ac8b8b7)
(br 107
(k 7 34 0xb718128cb089113a3028494b2ba334a289a92e2144a85b95213a8f89b24e3445a8a2a2a16a8c84dd0923e464b114a27e4648f97a1192c4c70b94a4e90848a1252748b508a45c1ccb723e584ab91922a1c4ad1411ba33d432c62122dc8e91f22a2c5211175349c925)
(br 177
(k 1 0 0x0)
(br 167
(k 5 19 0x19e8ca120c74549f8b12b22e4b70b14743a5370b72d43a5271ba4a46a94d24a48441897)
(br 81
(k 6 27 0x1ba2e4528cd13a8e8bd16a464639d212d2be6bccb98716251ca58b53a58f15a3046a94327219e94816c58a3a4245e8ad16a56c6a93918247c9b33e49c9290705a96e16a838cf23224c6a91d33e8a870a9a19e90917)
(br 144
(k 5 20 0x10918e50c204c1252574b696123e3349c8a9232564a69251a235458915)
(k 8 38 0x9d23e4d4aa8992c2214529511021bc4894724e41cdd2827486e9522546888e95a11d3748b8b91dc13a2a4428832a25849e93926a55483927102244dd132294a58bd1a22b44a92971c2dca119a23c25d0924a19e8c9150ba883474c487323e16e849250c74543a51904e9071cc8f08a8e649c83aca354a9b662325885b90927254c8f9412322c46a8951724c48e96a30a24e24e22c548b5172254668d5464cf0b526e8b93905096e968528d625a8388c8cf182354a096f13245c508b52b2475310c13749f94d11d19a949250b747c4242a4971a2284b98bd15a2c4224568951725a84ba3249c9ba2a16d8b04192ecf81ba5c8a914a464939d255c5888f0972b4b08732864e48b94d20e23a94925109454504b50dd67c6a95324c1552825b89d14a454a39191a216e5e8a93a42dcad272212609271aa22a8388a96a5349291f2964dc9b)))))))))))
(br 85
(br 107
(br 135
(k 8 25 0x12e1b5252b23845a8bd1122e416ea996518e2863da2207952d1907b48464d370534a54d04854318e5ac4ba824a4a599322e14d4449291912552c47aa659431c5c9212be45c4c8b71ac2dca191a24abb8638b9254a505b96b444af95756c25cada7206350c2f51726a534a588b1724a4908c711a14cbb9830632dd150b193718c949774fc0da4548c98e10c5386f11914c4948f0be56c5289d1421225689707911e5c88aa2e12eab85c916162224c90116928975acc7264242b18a115a2e44f42b9164a42e593075504a996e4985d4d392a50cab92511924a60448909286a583c943564564a587930664c2987b4540c753429a221268b93524e4b484939040a9abba7a25a16aa69772525549a9152962a68c835ac227a9c8ad95713c4f5251151b41e5432125b8a6941484494ad94d1722d48496311a454a089325c73)
(br 132
(k 8 32 0x5b89093d4c44fc9095a1464e89f94212d4fc749722ea25c56a3e0b9262889212d44fc85252028d292dd311473a49a8430da25d4b22e28e15a74a320ba94b1224a4b727e519172d622e4d4968a13a450d6303d96e28cad14b1d28c87492e1d2888a398e8a86388c9d25885c84a84aa7e52c5a8b73a4ab8638da45ca3a6e0e6214b78b516f4f4b194b0a32dc4f9ba302554b7874b264d425a7498e13a2b49a88f22251cbb88516a1b44f9152f69b874aa22840f6749624a44fc8b29645ca98dd2c6ad84b9110c658c5686d2b61d29f92923e45ca19151ba2dcbd0a1306146968a9a6e45c8c94b49c4642b4dd32404499d10a53c258531652d4af89927a1ac3c9112dc479461223192926eab96f3062e417288ac61724989f8b616a4b84ba4e10c648519532b4cf)
(k 7 43 0x1464849ba9a1ac3c95911e544b595708b4444b82ea1ecdf84317547d191a2518a72b625cd39912625644a89919e5acd995132623c499572764849e97322250d39031d312de62ca899515a56d112ae2d44898110a2948f8b927252c9a9d226a2d4648631421e4b113f4949485a8c745455d5311f1d2a2825a8886b0f623c538a115a2e48a8631264653f19e2d46489d2a24951d14b45c72927)))
(br 112
(k 6 25 0x1b50f0c62a62b8cf2fcc594910f22d4d28629498867a7e49c2868796324e60854d0f0f61cc9911123c2987294620c2fd5f0a351c8f937)
(br 103
(k 8 36 0x2ae0a52dc1743195a2642189314b11a194b59212a69888896a18e2f83899237450a1225414b424b193d24e47557132524b58550d620c5a8dd1a2254479460939468e93122e4a5430518b717c8897e1430b723e4c5574f43d91722a54c444a1a965644a9722963945493f172454888bf2762549098324e20d1914323ea6849d434e44443d9412a658455d290bf45c2fd7312147c2fc8b0bf4542aa5844b8a52443286b0e24a4a893d0f21fc459411025ac4c883112484a488f2224c46889f16a2fca329a4e4a198225a6a925)
(br 99
(br 132
(k 8 37 0x29c09e94a1fc468912a22dca39550b64d5410b1a4253ca39872f6bb85292128e939931552c5432f24fc1655b12e3249b91513755c304c09152fc1921ecc122a4dc832b43049b095252474dd12d1823746b16125a1ba245432821e45895312a988a092729214150cad95324e568a1b52544c985ccafa864a48f9413742865fa2a25cab8b728c2944c86d22a25c538b124c12a968b72821ec3883d0a33022dca187b07a49d3112e1644888309894a5389e97a274588529612da164a3953162568a9b2612a9b8909822621ccbf0265370ad2fc8f92a17e988b723a2c5154444551911109913a44829e3983b56cad0ee20c60896955454505812d64fce9)
(k 7 27 0xb1868d1f25250ca31a3564ad8931275ccc9893a8e24ec196b2ee26c9094f27654cbc925047c6b4ecaf94f07322227214d4d2523d96b1872c613b2b4ba86d3125954d292264a98a6a5a4e49a8d150c5bc29426d5917eb589686f29d2505320c1e441852a865dcaf925252608a693910624cb727e8782092d51444531040a861529695f27654c9b8d1136464ab8d524a2dd1d02ba228a8e9))
(br 91
(br 135
(br 73
(k 6 15 0x13b0aa2b4648bd17956c4793f11625c928d530650c1192247912e15925c3b93d2821cc46aaa27a5488a9362441e4a10b2424b9)
(k 8 23 0x22222a2aa398d622a4b4a0a3e4fca6939035912292a99522929483d9820f2458b1a862844782b4d104b4971ccb908928458daf1394a49f82a6aaa5a4a4a507346425c398a548415c318a523c48458c908f226d1f11f22c30a6a8b92ca54c4e85c9822fc3052d2724d5434ec11e25c4e8851322b48c9250964555314208d25c7307350c9f8b608a94326a3997711e544508d11774a49293f182acb162a660c278770f65dc25c529370da57cc195129a58c548bf1ca3981a91623c3305b2221044e9191364944c92129258ca5829c4d8972e454ca509752c2e4a124a4847314308d4f0a68e622c5493f0c22f4609390ba1ec534bf20c50c88871192174608c285c97727a2d44e899192299591ac508568c60c69f8832422fd0901cd2d2e49c9190b9444a594324a42418d3f15945429ca507920c91))
(k 8 27 0xc18728b92a6354a49392b24f4a18e90be57c9ba2e47c3945052d3063a4ab9471831ec2b8911aa50ca9a9623a9f88ba8a05f45d2924a4848882ae4b8e91824c42d97a1c43b89b91111e2242d98312612e1853d1d24d4609720c1222464970b61dc5685f27e2ae4997b0e6279430c28e90e94fcb28e50f61b41193b1825c85d22c4181cc429165385688f2b264839a4208b0e21648c8ad26ea593f0be5f8a98b9182a78a116f3740735dc8c8550f617ca7a8e32e3591f27e2f423e60822aaa4f4b293f23a1829a88b2e4728b50890d65285c92e09e304dd10a51a122a603a87491a6145ea961b4499725641ac5c94223c538ad2d68486096a12e9b8b1a323442ae5193f0ae5f8d50b91d28e9214542a61e4b29212ee4ec2792e5ac9c91922a1ecb997b23a4947481150ea47c748852323592e4a4b79210971143d89899229ca3a125dc8e97355c6a8bf10624c9b))
(k 8 33 0x9391703f898b7210a9388328220412149d8b2b258c9a9610f24a4c294b1165141fc3da2ea191d26e54434ea1a7611d29cc397526e45cdd424a98e62124d8ada1e21e4c54d23206e15c0e6224554ad28256cb0a8e22c4991727a4dca893b2d643d092328880b293a1e50d390174946a81cc2b87f1163d894aee4748c8a92c624c51850c568e621e388631260fcc19771524dc50d5f28e22e519450ad49c2b51d454164a195f2c622d3910f1ac445310939466e86d08b11a49c4f8a311745445d0f12754c889820c149c52d0f2840ee3991526e15ca495f28e4c41cd172d6474318a3354b9000d5f50d3f))))))
(br 99
(k 8 36 0x3994b25ca284ba424e57708b41c3347f10920e499bf07e12e24c568de61424d5b0975341624b98205b4246089d17a4941b85f0d62a4425272a62348399e4eca39154dc21213213a5e81d5112a49292e15235c4989d244e908351c21244916262484489a221241c45a761d216e8489333c2a4951153045ca5a08391e24c6b8791822f48491f24251c458b74b47b1094bc12e24e25cb14245bc8b11253cab95b0571cc3e858a2a26a56c7929a4b41628496e52c909391c2354688a919a2e51900fa839524243c88b29a3045e8b94b54314a29c0951352dca69d22a42250712616e444d110951c24cd714a29c5ca5a07d424a693925a17a988e114e2a4ba91d19a2e45b8a52924fd190e12322b4538d752c212484e914a4c46b92924a534bc89323a4454128647cb592f28cb18dd1922fc8789b)
(br 65
(k 7 34 0x9727e5e97b28a67c4e8b54246093b19a47c14a5ba3a19a4648f91d28a9388d0732849c839a2a45c4fc3988d25283893845cbd52cdd3a41ba5e8cd254222969a224e498938bd1ba53caf9870ce344b09290e64dc458a913e2d4a59362fc588d519258c878a7)
(br 131
(k 5 9 0x26e4449f85e9174b4a292922a07326e45d4b15a5a8dd)
(br 138
(k 5 23 0xe94449f92f1625a89b03588f30651c5c85b1260e6a282f424b71a22f4678812523548c96326e29c5f90f)
(br 91
(k 7 27 0xcf14b4449888c94a4d46693b0d71942751d09d29690884af62425054511e14122c2222948b045a124b97b29612e4e94d5dc9d8910ee1bc15a9b91a17ca795b28e9f84794226a5c92523e07352c9892d45c9484c54b37445d39)
(br 142
(k 6 28 0x33d2728426e5acc3a4e604ba9452622c4bd85ca2257c4593f2ca2143a92525c3f8939462a46a917232484968d1)
(br 143
(k 2 2 0x444d7)
(br 144
(k 4 12 0x137099334b18a31ba4646490f17e514588d5)
(br 148
(k 5 13 0x3945249c89fa7627d0f1820a32fc9ca2e2226794519a25cab909)
(k 8 30 0x16a2fc508a719a3446085f92d12f4fc24d092e4a282d51126e4c46690914e304a2a4e324425350bf1ca1d29385fa7e3449b8c912725c848cd46409f204bf14a324b994d2224dc4e8974942fc7292d212a188492728a4d89d855cbf444928c122e878d51090d72129893b25e1fc498a70a743c64810f2324b49c94f6844c94b2fcc595f27a514979c249d4d1ba304adaa6146146848a52722ca4d428d4b27226d1924a234508a919a354a2825d3712a4bc9e9752be52c9695328a4e48c89b2e46e94316b2d4538c922e2fccf1312224d4a092529a4fc6087f21e54c9d8cf58c302464caac25b4ac87d122294988ad21e14e58c9f8911422542726b9461c233896a86146498a593615c5290f0ee5c874870a5a4d44d8ad0b94643991e34414626487a722148893a3240bf21eb08d73852526e35428c98a8a3344b8e50a0a2246460a122c48b))))))))))))))
(br 85
(br 138
(k 7 43 0x4446a808d2724fca69725791d2864b44b4c743c304ad10a1226a816c63a52a585c9621823f8a353c2229492d3025c4508ad13630430549162ac86094a2222c5250954642e5631434845a8e126a5144b50921a37c738444b71362b47390d2aa4649290f35c9888785ba724d4c196925a50c4a9192e62b45a91128a374aa90d21228c738df1ae31ca5a3e504678d117e2f49b927)
(br 157
(k 7 26 0xe643468527282584948930c14e4b997e21e2bd112a629421e6092e1729b8b50ad2f42725f9214b4445310ad2229282fd111530f65697312225d1902ba86444a993910f2e44591e11e11e969270bd4642a61595a2742788b0b14e44e4c92864841ec9935c54d1f05ea4a2843987116a17a8889915a41825d2125a444cf)
(br 161
(k 8 38 0x5344f2fc888c12ae24a4e47309c95eaf93d2a6584e12ee4d43056910f2425bcc197714e2fd3f1471ae4592906094d43c385111a222d3705050f384a50e151449cb91412dc2d8e70e131c2fc938e72ee96852a2e0d590e62ca99371aa6fcaf95722e24a5b96f13e1dc2b89314229ca7a1e21e5c88b0489452dca51ae5dd1d2961810954b49f91d22e294a5a1e2e4a288b8c74dc4b43296d2ba594a293d14a4fcbd14b35c4293542424a87857a424d49491d1a25149b8fe0b92ea5051d10a3545a92126a4a43d8c10fe5149691747c53cdd1291d245d310af28c678df)
(br 185
(k 7 30 0x22e212609d22dc9294f222968e5272182418608dd16224ca7a424749b93f11f3445c8630e64342bd271aa324494bf0304e94b47293529e4e49b85b0fe1cc5f90d24ea98595092ee4645e89f2a6222969812aa4a4588d11aa504a29252724fd4b1ce33c638df)
(br 165
(k 7 25 0x4d45aa1226a5c8dd45c424c109a17a9c98114a5044b5292aa0af4a44189f0ca594428951122c4b18b517a444a091943c9f8424c127a46442895222908d51a223263837687ad251c5386b1063445889729a4b49093749498945)
(br 169
(k 8 43 0x24a60b2e24c5293f35660cb78e50f62dca3847a125046a8c91a22fc9a95e252272708890e117e92894ada2729a85f93f0b629c9b8b72da8c8708b916e3d8578c145c3848c93d26a4944884f0de1ec2b8432ae70c9f98b0b626cd58330e629cb79170c624c970448a12aa29c2a89b4b50905ba6e2fcc293d1aa5349f86d0af4949aac60af2f45c94a878ae94726e868928e14c405343d931325ecb193d1d21cc528e510f4b4448b510f4649894716e424425171a26b857835ac65185c94f1063f85b85c94a2246b89d1621d42752924a5049c85ba7e1ec9a88526235451a3a33c73804c8af09a4a9d29691d14f5ac53cd511d4fc5b93d09ba1256874a523449a823a489d234456893494368c11ae878a51362fc5198e5142bc589ab0861c2b685caae5bc2d84f10a5749a91905292e274429350f635458a3a33c6b87f1ce4c4638a322e434a290947c6f927)
(br 143
(k 6 41 0x1a205b94a4fcb485d0a28e89f13d17c4491924a2c44287b1c220c9098f1ae1a2af8578d52de554298d760ca38b517a4d460a1e45c518878b71312f4688d722228d390af4b44952719233c318e718e37c86909)
(br 193
(k 7 28 0x1631825189315e182c08a910d57451c4f060a4ea295b12e22c9f8e5049d2513e4348c8c116318c58cd71161ed6b43c4fd5f0e6092a9e4dd0f2dc4b5090b74842a4a79270e63445f9060a08c128e968b2a424fc688832d64a49a8a51ae878631464349398e33c7385c9aa1a253ca09112f64a4ae8595634fc5c8299161fc518af04b98e5bcae8d15ac56c752ae21418e9fa1210a909252924d45293128a8e8df)
(br 177
(k 8 45 0x1174648e8568448a78a794156cc095d2aa5241ad3f31c2447113e1fc478a116229d1d2ae112a394d03998e578b5109041494bd08926c5c8e106893f3a4a685716a354a092d1725286d1213044251726a879311461d26b8bf055d4743c631be24a05e8da9289929e5549e93515eb589d1824e49893749c10a3183f8a35aca288d2ee8688794127a5dc6a9452724746e824d0f4fc3a49b26227e9b851897136638bf21a1cc6f86357c45c2248484941d51d2de214e915a29c4d98e2d45c86d0e92944f5211a21a24dc5e89f1c242458ab645c6f8d743c9c82bce91a259c9e91d2822c531182262518631aa49d11043d6b2bc5e906222678e7)
(k 8 38 0xc983850f09ba1e294928a729e4d49e9192424c4498851aa27458a3a28ca289ba2e4456b28e4b4014287a7e1e443d172dcaa9312824644e8b14749689510a4d4a29d2354474968e5242214b58b517a4e4498d51623051117e146a39c3116ad84648b93d26a4c451ad68484fd6b14645c830fe33c738a38ae92d1ca13c9c92512625d4f2de48443c9aa1225a9888ba3a28e4194505255b43ca78c929a4848487f24a51c888bf1061acb793131646449a7e4dcaf047412e10e354892ee1ed1d0e223a9094d56c928570ee20ccb893096254a3851cad912424ae87b2bc539d226c528d743cab98e08890913707918e8e88516a18e5789f0b91ed0f04fa9e6a84b4c71524e4ab8d52424d49893751c609453a4518749ae57c678bf386ad8831cc4dc9a9451821cc4194719e8688685f9463248789f49c6f863))))))))))
(br 111
(k 1 0 0x0)
(br 99
(br 77
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 81
(k 7 36 0x8d08889689619a838d752ccd92121220e27a534a096719a1d4498894249094b19e4444b93914a24424cd71722b47b1111ac4651d2b69395f116116114568d51824e4c7884a0e1c4a692724a3169084b553126354928ad2724749094114d41d1515352ca3a660cf5ccb793f12e5dcb188f12657ca595b21c2664491110e2bca38b92dcb58dd17e39c97943)
(br 82
(k 1 0 0x0)
(br 153
(br 69
(k 7 30 0x15a2dc428d71c24749a8931325649b9212b65344ed2924a29a8a887182242b58b91291624949689d09d4744288712e56c8a88e8ea1d2608d112622a3844797235d0f04e94d1c28788522a51450d09262304968cd1ae2e44b9372b61cc43abe232274cf08ca1297947192374738bf)
(br 65
(k 7 30 0x1090748ad1ae344668954ec3a46788f126344668850e23d88389615e5486b1aa58c9fa32494a688ca422125b8972d62124848ca6e15ea58569074544248c8af16223c2324eca196f2cebda0e20e9c8a6a4a13b4b53f07b4a421cc113b62c21c6b12e03b4ed6b09f8f68a8a693b28e50494a962964ecb70af13d4fcae9433164549b8b71695ad1d1c235d0f19239c6e8bf)
(br 95
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 135
(k 8 36 0x1a2a58a78504478910e91dc344cd1aa4d4ac92721217c8d0d11e44a85697252c8709524c8386f0061c4a985692e15224d4d0e93043a4549152522444a8992f47b2c608d0a922458d0712a0f2344b48d511456cc794706c1584b0e20f2a685497a15256d3f0d1304254aa97268ce91ae25d3b06888917a1d25c8d51ec608ad27429a344388f60554744c959212354a18c129a4549294711e35c8715b15a60c6b84b24a51c632964d43c86f2c44ec4796e20eb587489723a1dc3287d0ad9193a42f94329624c8729a0973a443927454c1884ad60548f62549390e2dc4b9a212e928d507712652cac96b26a1f46a92512a5343a49716e11c2893a1d22dc7909d9d249c9a90923a2e4890e91724748a8811aa41cc397b2ce62c2f88724a54c8496316e3785898235c578d61264ecb58d10c658c478d708617c9f8c115a21c4e89715e52d5f)
(k 6 21 0x849d222a4b8d71a22c45c8ad0238b10ce3942b49123a224b98f624c6a8cd15e52c52cb71412a46b8d11728c96b))))))))
(br 157
(br 193
(k 1 0 0x0)
(br 69
(k 7 29 0x20e1aa2c51910e2dc5690926e20e50c4994912a4640ea8ea1220e888498ad1321ac7293d2d235529093224a388eade4dc4dd4d26a23a3852113926e4a49a96920ea58872b613a2b45396326a6086a8b70ad0f11d214668c91ba2fc73897)
(br 75
(k 1 0 0x0)
(br 65
(br 177
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 135
(k 8 33 0x20e2252d29249ca18d50a74743a4a916235c688ad11e23a49c3288f0e263ca194f1a22b44e8a215e2443994b2dc356544e92da5aca49193165cc3997b0a253ca99276f429c9f89310a50ca794b23249c728ad6844fc9395931a4f4a194f64c1ac9f89315a29ca7b0a1269b96f28e16220e54883a322f4938af2e635c5696f28ebb8b988ca3a424a19272aa3943e83a4af2546b8d10a723c24d371552dc9fad211e9083d8be10710a334e90e9224728d516e5948e8da2864f4ae9512725245692123249c3a95516243824c5792a2142c4d513f2b4838748d510a334a727a53c4c8b71aea69350a712a4d4a78d110e35c5e8a92d22b5290e916e2bcc1)
(k 7 29 0x5786527a2646b94719e4dc848b73a5550ea54c4389328a469351ca2546a94d1822f492a5a1111112f48482f55541c494d119a1c2588a6952595270ce5d45ed391555441e4a890a20e989351aa126584988d719e1f4af9732121d2b291d10e354b895326a59c66a5a24e9b8b727e8c921)))))))
(br 95
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 135
(br 159
(k 4 14 0x51cad95525a3d8c134654c8393516e29c8c963)
(br 96
(k 3 6 0x3a4214ad1a22dc4786f)
(br 68
(k 6 18 0x2d215e24c538ad1723449e92a2dc4b5070931ac23539029ce96152705baca2b4548a7474474850a935472935)
(br 144
(k 5 17 0x8d0ecd50d6749192965cc4e8951261c2548d11ae53c588b7)
(br 154
(k 1 0 0x0)
(br 173
(k 7 21 0x3445747918f23a838651930f63445388727420eb4a120f2b7857b3254429ca8b5674829ce90e92e4d19c315e1cc6b1292dc705432c608f4753729a11e11a4a8710e91945e86f13a2dc6b8d11ca1d2aa8871729682aa5495e21c538469aa3441ecbd1392c45c8b719a8c927)
(br 67
(k 1 0 0x0)
(br 49
(k 3 6 0x23c354a70de2dc688d7)
(br 180
(k 5 22 0x29a254e92825249e88508d35458874a7217c328b91ae3443e83995a28e9b86aa3a20e162498d60ca5b929)
(k 8 31 0x838a6885079254728d529caf94705610724c5b08c8f657c8f0b99d23445c8b13162a44b0a729a524a58d12321d4424bd26e2a4948ad23a6aca38e509368c589631bc08d24d73074a9a344569272525047314f2bec583c83a91a2183da3a08495529c2da0e3789686aa0e2354313924e6ac9e9372524745347354dd90e90e9151554b2a4e34441caaa322d68e883ac611949c9493723a3442195ee585cc8f1940951e4e91370e949cc594323c1951d1ae15e49cad0e9144689292a6de841d552dc19a838d124e52462c368d719a8c91d07b0a741cae98d2a24a555165194554b71cad087091d0e6424948d51722dc578d627a4a4a796507b1268c8b70ca0ae8e94364c0933a4951aa23c5886504aa3250cac9731a22b43553d19a195270e11262c46b8b915e3588396e4dd8514d17c0b124d0715a2bcc58d70b61bd77))))))))))
(k 7 25 0x444e919a1c43e89518242443888895135424a9a4e4845b8bd24a2e52d084893aaa7493524a354ba884a5a54488820e939d23549a92528e334af86b26e21caf29a2f441c22241cbd23a234928cf0af354ada4e20e3588726e262978d1242334588f22e441cb09412425485894b29a33c9392125e2246b8cd1524949a8d510e2f45c8ad2a24453916e4fd19))))))))))
(br 161
(k 8 31 0x152839d2254a395f11624ca99371ae4844fd0911e344609250d12dc5e8b94b42dc4995b10e494a685395b10e112499591e41ec5b90610e5ecd38d6172a584e52d15a2549e89c962544b089cae22a69b83a52d27a8895929a14e54d2717b23a614c588b494608ada4229aa594163c1ec84896a3a212444609152c2ec8d111e10e9f92131618c9b8438d62124599312752d830b71214e48488f14125422d372c2554688418934944dcb929e35c30624cb78ad20d270f6b586691d07495e9c8d11722c69693d29608ca78d70e621d5f084857a4e3d82b2b2334b1849c7b2de584cd90e2dc4b5370a49092824f49c93733654c5b9935ecadb8614e318d12d60b69088f23a22d4726a8792f1923745f8e7)
(br 165
(br 115
(k 1 0 0x0)
(br 67
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 103
(k 4 8 0xa70f63849116e2e4908cd)
(br 69
(k 2 3 0x4fc9b90f)
(br 177
(k 5 19 0x2b67489525a4dc318c11cc6887f04b41c6b8b910f1062445c89513a2c4318af1ac25ca725e5ac9f86f)
(k 8 32 0x8d232494b598f25a57c3f93524251c5348888d10a4949a92122a12222a132449071825789713a878448a71ad271274dc2e44196e5141472344dca90832dc4a4b943c9a9310fe4b4cd04ba5a978d71c20228a0a9e5787112e5242bd3f1ae5149a92f12f53423497a423d93111941c3f825d0724a484a3a5a0ccb595726e2dc2549f87f2ae41c11a5789149c9888397235c97897897a4e514bb93127e334a712c43d5f14f16b49ca095926a304a293f26e4b45c8e12ee1bc3f92f12e4c46b95f14e2d8668d6d981ac9482e4888f65383599a16c14e93a8e878d726a4bcab887ad651498839a6e0fc5b85ba4225e8395f0a6c985052725e33449d0f26a10f3a498887a6e4fd291ae20e43c90947262344a48ad26e8a88790746431b0668c24e83894a1e12e9b96f16e2de4f49a8d120e454539193343f8445251c24fc6693d26ea38d728a4b553)))))))))
(br 169
(k 8 30 0x15b1722b48486f23a35c9a8c143c6a90728a5bca792f2ae4948893f24e10f28e2e46093d262232839451ae11a43c8393d42421e524a092d28a4c4a399324a5dca70caa78465094bd7b17b28e5dc9394f23262d3f02195e68c3186f1064748399b3162d822a57a1e25a84887a3a18cb79450ea5449f8a390923c46497a0e4d49892756c0e9274688d5152474668b927e8c92533c3f810d2719e5d4b38cd1624f4ad84b1ae424a792f25c648dd16e3d9630cf21e2b45c8af16e35cb18c91ba56c97ad62fc73893)
(br 173
(k 8 37 0xad1522c45c8af0be334a88d52aa2dd1909ca6e564988a9109554ba94930a3549aa3a06b4bc318b760c7284bd195cca2883a2a0f6a3849a423246e8bf0af2b2126848b123a16e4b89ba521074dcad14e4544dc3d86b2e4708d7051c870f62f4588568d50f25782828e8fa244a70732dc4a49c97225a849d220e9b821ce92824f49c97f20e4dc688bf3561ac2d89716ebb8d7242a78a791d5ac4f55f43c0e91a2254ac8990c6468b115a474298438f23547b0de29c4b8c12d61ac8393525e4c4af8c919e3745f8b726e464b1a7e39c9388b)
(br 57
(k 2 2 0x9b907)
(br 177
(k 6 24 0x4bc53b165bcb592522226e908b590715e15c53b3626e42487af62f6c08b59074fc4748512f33414e97aae16e679162a49388788b10f3069f844a4e55c538cf0b14bc5e8bf15e5ec6b29e20ca38e7)
(k 8 33 0x60af62f69690722a494c7853a1235d0f12d4fc454a091119a2c44b99b17b4fc5f96725237463d071aa595273065dc4252f0548ad5eccf2ae3d93524257c5b86308ca5e51c8b1ceb984fc458e121251c3197b0b64e4b98d726a878dd17e39c3d92f24eb5849c838458459723045e8ad0c62a46694711d1525cc4990616ca79271ae878c917eb58cf25e2bc739152f69b828e49c948a3a2a63c7b2a2484a29351164244b9772ae4fc678632be41c979375cc1d2162878d11723044c88b21235c568af22a9b9730f651c97ad60a393d2da4246b95d2a2bd98b26a4e4cd9772ae25c679450c641d7309c92e26e8787b28eb595f27e4bd55043a1e5b80cf49d371ae18ca392f0f6b5b063245f8dd1ce14d93))))))))))))))
(br 115
(k 1 0 0x0)
(br 153
(br 138
(br 95
(k 1 0 0x0)
(br 79
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 155
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 92
(k 7 35 0x16a0f22ba488a915928e23caf94d1025ac2387d0e616ead85690e0ca6a8211551541ec7909724c5a95e09726c6b27e23e2844695515950c8b08114a6083d8b72ce51c3c88112a2354b0524a12bc41ca38872044b8711221ac9f89533462c6a8b12d62d46088749c708d743c988cf1464248c92d)
(k 8 31 0x7925a4d8693343344896d2d24681c4ad99aaa95f14a484508234cd2aa1dc4b8ad9820731363543d8450d52a49a826caca1e3699a304af8a516e50891242578848d522c29e20e6a86b11628c849912422a660942a581522dd59322594b788b2da5750f27216e4b4912aa48451a3a0a79364a4a596e679d21692c25f4af9652b22443695d2e222c4991d14a2852d16a45d310c11aa4c4a49212c228c838b74940a99612be494a38e64c4358652bc459891062a42c89701427495e2a42c84954c9087110e22c4791a1bc488751262943d99a4a8608b52b44247088f46427256c4198f0f6114cd91729a21c8e8d511615b4244596321e2a46a91d4b416d270cd294bd8b092d1aa53c948712422454b3a48c8b52042045b96216a30e5b97d23a43cd70e916e4d4489291022a4a490911e2c45687b23a1f46a92511a28545)))))))))))
(br 144
(k 7 35 0x27e5787514d182978a910a56d0d12f2c4304a32b227e6b93116a2749b9471425845292d16e16e1829ba125044785a9611174dc519471424949793913e324548b12fa4a45f99a19a8c8dd1a20c088b4343c89492e20c5c4c1272708609020c1384b194d29e4e8cd26a564989611ba4b4a5941142424a393711e08f4244e86524a284b709ba12529271462d48b99e47c8e8d5)
(br 150
(k 8 45 0x15512e53c43cd12dc4194b1164a49891f2321ec6088b9ae3843444ea3a0448ea5ba1223a4248783450f22e8388e92e1ec609321611752f49488123e748c10e935c8e8dd1a24d835c948cf23241c8f93b116594228d13a4668a90c143ca108c96e4746890f4d417a504469492ba5bce925e204478d12ca30445d072522a48f9461baa29251ca19e4a8282584cd10f3046b8a30b74645651f3a4a28810d73744a93123a5a8d5060aa6204468b7142254be93728a504948304e91528788b9aa4948f91d0276749651361dd6129a63cc1943126524a99672be51c5b8bd2e25049b8a9a7a1f49aa1e29a8b9510e947c2549489b31e60c4591f16e4f4a995f2e21f4a38a122e2c883a621aa928a08d528a8e8751ae464cd08f1173346095f26a4fca698b2fa5149294123a4a48f8d528c6e8d12bc304a517e16f3049f1922864ecb9)
(br 152
(k 7 38 0x10908394a5b883ad61ae9c867a4e2144985e909584be96f0a54dd1929a4a46e84ca3a5147286792a1091ae2c4b745c37425d1d2e44dcd1054d072ca5045295d11628c4995f22e4245b88d464488751ca514a69291324dc688d723a5788499a3544f9251254344a4c11250f655c4993b27e394a09551724a4938a39465f865ca99291264ec57883494a110d3248f8b5)
(br 81
(k 7 42 0x8917a2443a87111956c5348131e3944c89d10e5452f28e21a9f8d119e2344fcb52c62c452943282354609072d6282a98b728a56466833c5e86b0ca25443a3257cb58a993a23cad87b15a2c4458cd1825145ca1217257ca994d21a2dd390b74748f847cb711a284488ad16a5442dcb117a304b09490f652c839273743346ba2e14d28e21c528b119a70a4a02da128c9452522dc4488d14235c668b923a1066e8d11aa27c9290d23e2fcaf)
(br 77
(k 8 39 0x7e07514a94951122594b70f62149e8893a4688a9155304305271624dc5e85b858aa69283d93e4d50f21a21ea58569921826784389da1e5f82340e64e492a52534b71922fcd788924e5a44f93543c8693723aa382dd1d42458c49d0727a4d45b91d26e3245fa820bf494a897f272564b18a519a2e49391d21224a64a5e125434848cd30a2dcad8a523a21a949ae1125fcc586f13a2a6878ad1825149b8c92b62949c88713e2fc8e8b72d40a994a749352128790d26e8f82bc678a11022a4c3a3a35c609ba01d45b09e1dc3396e22cc083120e1142a865424429392ba3844a92721e56c408a915e2d408f2bc2bcb529e7484e9261d256c730de1d26b87494a12e67870a5e21cbd13e4a4be84a99234433cb926e434668bf46449cd5)
(br 73
(k 8 31 0x12e2945086b9625eca78af4742950f3a4a6884a2e1173a47b2a615b475350e91ba5249e93514a54d41276252505070cf1ae93833d0922e4fc4ba321352767491712a4e441c465092b245cbe93f29a4dcaf28a54c6e9292f44649f021e7495e8c861102284a29590d254c4589f23a33c8b96a22e16f3a50f19e5f4a295312a29e9496126a2c4508d713e464cd1a215a648282578b141cab95f12e1bc4495928a474669351424dcd50cf4bc4646797e1ae8685f90f2c653ca29392b217e4f8d514d33c35d1912234433ccd24e15e529852d24bcb591d20e2dd25)
(br 69
(k 8 32 0x9c86b852a128e9d22645488b96a2125884dc5893945d0710930412e8e9412ca2144a8892722d4948e11ae56c8393543c4f4d508491d2bc5ba764343a51928e2725f88693e32404d2fd1916e2445895b16a534478d52c6564a28cd14a41c8b90923a3052f048a3a41c6a94925227c8689517e2d48b8b933c0de33c3c94b09915aa6856b0220c4a94925213e60842a3215a5893914a7095912221a5790f1ae2749b88f1aa3345b91d20e9288791d3440b943c3d88512a284a494d26a749451ae5048b94b25e334648b52c24348489f15e4651f)
(br 53
(k 6 32 0x2be23a252529692be52ca29352122f48c94111d2a46b8ad9722c44e8c11ba0ee224609420a54751f16b494b717e1bc6a92f10f1ec2fd270bf434284af03d9824f97b)
(br 107
(k 6 22 0x2322d9452a62649793907621c4792905e88c96e53ca29391a23344c92725232443a964191d2762123191f24a4348789f)
(br 134
(k 6 20 0x43c438552ce2bcad12f4fcbf2b62769385785795a60839a8625e494a187908642859c6092e678b0aae5c412e5f8c927e8c8f615eaf947)
(br 79
(k 5 17 0x11925e5249e9370be1b4448a524e57ca391f24a304a18cf)
(br 103
(k 5 15 0x2553b0a52f519252474474dd1192a4668839822525f870a4a3245a917)
(br 146
(k 5 17 0x948bd2c22c4378871aa58ca791d15a32460a1e41c688bf)
(br 29
(k 7 26 0xa08448a5474334a0a7e16a838bd141304a689e94d32e514ab9071625846a91729e9d9470748669aa8789928a394528bd21245d290d520e9c82343d91d3a5350c13749b8c91a22fc4e49707493a1d48e87d14a2144888d142354688b919a3243a48727e25d190e947c3792f)
(k 8 32 0xa991d13b424a684f20e4fc608b90a6a1e4748c9074a4b595f1270748d543c831123445c9452be4e49a8b527a1068e86aa3e2128b89dab61d28c85c88328e45d631ba4dcaf04495e62c671922582c4838a91422b49b84511a355190cd1aa264549852d24252918215e8b85719234405cab619a5b8bd43c84a521bc5a8c10d545c68857a7a2246482bc849d28c8e61068f93f02bc9727e878b94744a4dd16c11d2b650d0f2922b4a59472ae584a29070d545c8f8bd08f20e4fc469752ae2846a8ad19a8c88e88f2742f5390b94d45b95e21ea68c1053c0caac99a1643a4b90b099a6a8528fa2dcaf0ea2147293543c8b9191522f484a5223a6e8951a2324b58f64bc2e421d39182204a294329a264bf))))))))))))))))
(br 81
(br 134
(k 5 13 0x2b4a38670938993563594727cba89295e25e6b8a19262c44395f)
(br 138
(k 6 32 0x54cb08a993524a51cc110e5144248392512220c4586b0ea478d72bc5289314e2b4548839722c44b89899e3445e89496e20e54d11232354a08dd23e4bc5f943)
(br 77
(k 6 23 0x838bd13933c234c10cf25cb09451274a46a92523a57c5c92123e23e2bca98d51822e5110c120e47c5c8d52624743796a12e6e8b72b62fca592f)
(br 161
(k 6 22 0x2bc484394711ccb188715b2b45883d9312e4514b50c11724085c91228ab4872ac211a4789d14a8b8d719a5bc9693f)
(br 143
(k 3 6 0x5ec609452220d65a92d)
(br 87
(k 8 30 0x9690723229c9e88f28a93849c53a968884fa7228ab5898a6a21c6a866a5228e9289316e56caf8bf11620e4c49a9610ea244568a5252296258d716e3445c8d528a1094b49a925252444c11092224646a9571ec4246088f11a2845b8d71aa344830cd1aa51c5c9160c14b498abe2fc7287492508b4c4a3977112534a99074e517094a4e55c45860a9627432919212504a38b11422d4b08d116e3552112714a8e85c93924e358969ba21226a51ca12b63549492524224e889771095ac458dd2be29c358bf1264653f)
(k 8 38 0x17e96a4e9789d34223c2fd172ae5f4b08931d2304ba8a3a8a20c4c95f1195ac2d4568831263a4438c129cb79631aa31645cb78931ba49ca39732b65146a9291129c8272a58812be20c4c8bd1265344789d10e708a52de58c93a2213e728cf12754c2585ea0e14e3045ca121632961ecb98d11425ad4503a9822543c8d114240941316464b79290ca2746a8cd2a641c58a4a05f91127a2644996b2ae4944785f9021f44aa2e534e129e62c2fd292de294509471ba5048c8cd212584688d51629088c90726a21228e83a5a5149296e13905fa969785faae24ce119a4246e8b120e2dc8b10947425e6b95b14e244568e511a344608bd19a2dc2fd270b74944452130658c4c9092a620c8381acb71424843d8ad162444849274744988499e3553f)))))))
(br 77
(br 157
(br 134
(k 3 3 0x2a65cc4c493)
(br 193
(k 3 5 0x55d2d4445f8e5)
(br 107
(k 5 16 0xa691910f444b18cf2f63446692f23e49c47cb516e22ca591d)
(br 65
(k 7 29 0x2dc6690921e1bc1d26091108a1c45489917a9484645a9d24e88120e1122b857ae610c1a47f0274e9242474af21e4a4b981308615ca986f24c3048b03982b18218caf1261fc2185b116538aa90e25ca585e99e21e6893719258c6a8bf)
(br 33
(k 4 9 0x12522251c9788b15a21431963)
(br 69
(k 5 17 0x5c852a3e5b8ae8af41c929191423746893725e3245f897296296678d5)
(br 177
(k 6 25 0x10749c0da5c8a511d50420e7497a4243a52d16f4842dc908a523e2b45891114e17d611a23049aa1e0e921e18c308a90ea204358792423445c8cd12657a321824389399e4bc378971924dc5f94b)
(k 8 37 0x1b4448a6a32244358a71ca2b4a3939252494908632b64c48e90723e5786f10e10706691e02f2f484aa623e468792dc4851d24e21c948a110a17c548b13a45684e94a1392525b9821822148893524e1ac8c89527a484a091d1322c4468cd0c616c438651531cca70c120420e3048e9d2334a68952122d4938e526a464968891625c8528c13450f0b13740bd56c4654d1024d4529212523445bc9a8853042745c9291393046f0be878dd09949c9280da0e23c3f8d555c648326608a529a87857a2218c8e846a0e42420e5794255c648dd0de3d93711121e5f92f01e4e943c438b126a4245a889232474929212de16e6685c8560f62357b0fe29a9393711954c6a8d10de29a648a1044a22264bf0e521241d3125e3745292624e3748c99e07505621454caf23e33c7b2426ac2d86f25c2a635e9ca22132878c910a3941ccad12247c9b94711933d4b))))))))
(br 95
(k 3 3 0xa9a8e13925d2f)
(br 163
(k 8 41 0x24e115094ab65ba9e4249e9652b2224529111622d45e92714f20e5948a88a96e24e5a83d8b94f4888b114a38449cbd54c68852a4a15e9093543c8e8af8b74646b835e24a878991624a4529d241c60aa612c688651ae18c378871aa15c830c114520e5e8a51aa3445c8730de1ec7f060a4ec186090f29a4a46a8a52b629e554b726a14a92893a4250449d1912744443c9095523221cad97b4548e8735cc21822274a5a59ca89252822946093527256c909192624743050915b41cb09451aa20c37ac60892bc3c93120e0ccad9570c658c2187f0ca1cc378d12423046a8cd0a79725b85b29c5345b893a224844e48d282514c1852aa6222b48528b729c6093110f0b52e49892d28a5051508614c24e578b720c2bc5e88314a3445c86f2a63f8d510f1ecaa870a3247484a3e24e6789f26e4bc6e88b192222a590d)
(br 91
(k 7 26 0x29e23a5c5151822a63042928a97327a1e4b5a9e544aaa5223aa08334d14944949d14f1a24a51111d4650f0a9a7a41c4795d2c25449cac62d4848dd01cd1f1224e55313a35c9491123a464b29092aa21e8a9074b42e49e9160b5334a0a424c49a945)
(br 173
(k 6 24 0xcf282ab819d1f2222843052d11f16cb984692e25a5e9512ca2829093d2324246a9452624d46b95e21caa8dd)
(br 73
(k 5 23 0x22a0ce87887a0e4941989390621eab9311ae5786f10f29c2bd5f31660c508c90d754c43d371aa4bc688cf)
(br 49
(k 7 28 0x222939090f61091094b4949d23349e925272a98c90c59d22c45c9251aa24e2bd1146419c9f0b515e47c649191ba304c58a716caf84b5092be8a82ae57d1f35657a1e24e43847ccf1822d45389f08491914e939573264e4af09f43cd78c396b584af92d0d6b38b591619e1728c8dd22a444b585b4bc2196f11152cc19370ad15e22cb19373061eca58d520c86907)
(br 33
(k 3 6 0x6788b23e2bc87919)
(br 67
(k 3 7 0x25c9791f26e43ca588b)
(br 75
(k 7 29 0xcd2221270cd5dc8d0f687931232384172878cd28a4d413931232b18669212624d4a291957caf1064943a8d1093a324b433885272494bd91121e1ec43d6304649295e7493d0e921e5d4b38d127a9693919a42407aa614caf92922a5e88f88f16258c878de2942f4888b9242304af99e17a304199090cf49c8e9152d658d2f11152ca793721a41c6a8c9)
(k 8 35 0xb185eaa65cc3d92915a55c9091d21a4548783050f1734247086e97a20c43c3f0c12040e658c88a4e474a293524a2249892d2322045ea9e1d411a4799a21e4c849c2b89f24a3348696b2ae35d731ec0878ae19d271ba03c374333a41f8a789620c569771822d853cb184f2ce1ec468b949d070508b514124e29a968b11325cc9e93528a4c51f1ba7486ea720e943c9c90d222494c110f53c3a449c84963504a894914f4d4a291d22a4f49c8c12624356f10f41c3f86b54c18241b065789388896a4348a97716258c878de13e6a821e748b91321cc1f8d72bc478a51aa1bc8388790d2124548397aaf8d11921731823743845ac8d3261ec35a1e29c8389396235c3a88797a3446a95e324378a61829b8304bf87b2bd4b06095e3446490729645866a5e0cd49ca58c917a4dccf)))))))))))
(br 73
(br 151
(k 3 4 0x19e56c9d907)
(br 157
(br 106
(k 4 14 0x15e2825aa0e334b795714e2b45893111249450937)
(br 107
(k 5 22 0x54d0d2b48c88b272274508a910f4445c8569622647485e99e474159631a23345b97b)
(br 69
(k 6 27 0xad242494bf0ce274348e914a33c0ea9691708d4e4729210ad494385310fa2443388714a8888788a1ca2b82fd19222515410bf2c450d0d19a4248e9072c62dc9b8d1)
(k 8 33 0x15a5f8bd2624fc5c8254b90b943cb99832a24b421855ce930654c4393722e1fc4b93f24a5ea3232650c5e9254a42ea5c8a2a720e14b42fd392621bcaf8a51ca244678e60bf272398d221c0bd4b4e128a3949c89d1522d45c8872ce2d8a988612943c4a8e910e1fc729395dc2a65ea6e5045884190f49d1106e95e49c2b05c8cf49cab95f26e28498a0e27e444878b148420c87af60b92bcb78dd26e284a293524a4856305788911a4b44a9070de50c409572c6564ae94926a5549b87321e285272624850911112d43c9a8cf24a484b70b947403d9d25784dce92250f2a64fc928cf14e2aa8c9452522845c93112e2fc43d17162668d104497e5a49b8910da1c4a193122e21467899324232a6853a4a4c40c92b4af4844fccf10a4450d))))
(br 159
(k 6 20 0xb29572be252c098b28a19abb92d119534ac93d14d43467aa64c49080a65f95954caf85fb465ccb388727a4851115350c45927)
(br 147
(k 5 23 0x2f4d707b2e4514868ad192204b495b13a2e4948e90e94648a94d2124b5172c60d6888d507b33c83953)
(br 103
(k 5 16 0x245170e14449491508257c1591d21a42435907286ab963)
(br 107
(k 6 19 0x22e2e4ab93122a0ac3f93704e8e945c9b9092421126493914a4545886b2bc4dc7495f1724b88b2c63445b8cd)
(k 8 26 0xaf132494479c2344648cd28658ca6a2e2dc8e8a7845921222464948912dc5c88892529a24a5f94105795a2ee92aa60b945d3938411e4b4cd172b18224b74750f0c91725544f8e91aa58c3591d17e2dd3107919a3949092d16a1f4358b123a3546894a37409713524a44a2e294a6887384b189f0da4745b8dd29e53853c4a53925a2245691916a4947096311e3545e93543ca09452a64dd150b905b0972dd0f42445c748ad139394c19512423446a8bf22a5ccb191d0d627ca190916ec582b5171320bd5a44b54d16b4c45287499a37426a8bab65785fa4210f2b6708cd22c4447488f2ae4849f14366c2725f8cd29a374a1b16172bd8334af2c48e88b8bf17a25ca99574542e50916e29e6a8d11923d857c5f9172b48896f27a4c4a2a1a00e6949724245e95911e4dc5286f43c588b522e1ac4b9451a255d5b16b22d07)))))))
(br 69
(br 157
(k 8 39 0x1292341f43a45f91a274379414444c88726e10f3a48b89947c9788f20e2940ea2b4839372829488928a5945a9352624b4b71621112526090f1424dcb08dd4841ec5fa4a22e6489b9a21622bc5c8bf1524fd1912142406b17b2e4a52725942888543c848b12d24842f87b2624b4449451424bd1d0a5262494b79aa22e41c8499a070a721fcb391706e47c9b88716a51c488c90ea3954b0dd2dc9f91d11e6785cccf22e43c24a3992f11a2c44294e0f65686f1ca4b8878c91224fca391714e868a18e9242494978871322149f94b19223e5b8d119a4748689735c25a3d90f1724a48689d23e464a58cf0dec182d4b710f4fc4a8ad09b88f0fe19c9f8331021144e8dd1422d46b9d268c4294509e2b4c994112a3949694a1a2589431072bc2bcd52122526690d19245c4b9832c62fc83)
(br 161
(k 8 36 0x524e124a285210e14e4c5870ac22c44e90f21a5a45a8b929a2dd171ba4548490710f4b41572bcb1a2e9883748a9728e8969392964849a9252624a4a290d1ba18cad8c917eb786e86b1ae9b80f6608c90d68b91e0b943d1f11f0b71ba579090c14b49b85b96a29c6b98b2b623c648bf4fc2229f93126e71ccf98b0fe394b189114a47c6b91d22a41c8b9094bc6a88b91d13e4949489d1722c46488f26e56c8f92f14e25e6b8bf33405743cb727e68810d0f51c296305212d257c5c9112aa294508bba5a23ca08831ba2d4b78e516e4dc8e90723e454cf)
(br 159
(k 7 26 0x5ca0e43c43d831a265c0b92b25ba1e2d48c90947c41c5b99a18243c4e9371322c4689062125ac8f93721e2e4588fe1bc5ac57abe23e3d8d70b93542dd2f10933c4443f868a1e4bc3788709733c8fa96324a398b14e434ad8bf)
(br 87
(k 6 24 0x569112aa3444c8ab8e94b44788896e1723196b23a394908ab91d43c2625386b0fe47cb796319a3445f94145446487a12296204831291728388ba8a1726a81fab651c86937)
(k 8 33 0x444b747c668c91624943d8bf25c2fc1cccf2b66cc4891d1925ac6ea2e27c23225a888b11aa4dca692924a294909b330656c6489f2624745b96b25cb1a5e2d684897a2aab94721a0239722b48a9112324849287311230a6892d27a5b88f93e0aed98a70b945c5ad9b0b760c5ad090f614a45ca69375ec3185f28e56c6ba1e02125b8b94dc589393a46a94545c949731372125043d9292e63245c8cd1aa8c95524a444bf9a326256c384889a32b65343851926e334989092c69791521a25227c6a8d11924d45fa1e12f2fd4723e0445394bc4c83f1d2272bf9a32423948a9831cc848d52d62dc9b99ea584246e8c916223c8b88896e08cad86b8f62fd5730616e1ae33c5ca1208c318d524a4441f91f17e0c13845f8d51a2294988cd162324c18b70c64247b2d6a58538b745433c5321a51d931171724a498812c570d68e8a719e51417d5725e455070cf28a4741b85f1c216e6b8d51923348f9472c62fc83)))))
(br 65
(br 95
(k 1 0 0x0)
(br 91
(k 7 26 0x39a4227e8e852a5219a4fd2d052a764a4b492534460a1e02599a87857a76252bd88eade2aa848b527a4d56b26217a2bc4ba32454a284b81d52d0ca4fcae8a516a4e4a89091825153b306454a58bd0974c425a68897464474a719e2a6b7a0e03352923a5289716a16d0f2324d48a8d726251496a3e0bd43c8e8d722a33d1114b26e35d17)
(br 104
(k 3 3 0x13e33c23d07)
(br 106
(k 6 26 0xaf04b44ed61147484b389743c929411612824549e9492a2b696f26a5789da3a14a8f99a22420e5a94e1072bd1928a4c4488ad1624dc35917)
(br 102
(k 7 32 0x12d2aa2748d2a257ca089724208f08f1212247b294a083daca0ec5a8a192a316cb89da5a10e2d893a2a2a68e89490713a4548e8511fd0f1412aa5449a8732625e9453a408d2044b9512822d48e9213a539087aa661c6b9392c649ca795f0c64744e92128a584cb82f20e11ea3a4a12d4248a9290c62f56f04a4a689d3a48e9252a652d0f21218d1f0408864a48387f28a57c5a91f27c9b86b2bc27ccf1922c453919)
(br 107
(k 7 35 0x1d21093a40f625c9e9312d61ace92964a47296549d190bd2442c4951321532f49694a111276424a2a4ea08749520cf15e889174dc49d6327222ea19210bd47c8e91521a2346e893a7e2841274441cd090ae50c9f8630de264438cf2f49a9150a59d28b9312424748f963272434b511743c494c9)
(br 100
(k 5 19 0x909829d94126a1dc3383f2c25ac9c96326e57c8f9692bc43917)
(br 177
(k 2 3 0x484878cf)
(br 90
(k 5 24 0x12a43ca286083c91e5144e85ea1e9d896a724d48f9152427489f11a1d49b88110e2848683195a1ac6791d)
(br 88
(k 5 17 0xfe1d24a86b28e4e43a4a713e5846e88721a4dca293522a1d2608a1)
(br 161
(k 6 22 0x912bc24e5697a51c3e87104093a454e910a1d25483da3e1d2a0899021d172bc9a8572822145494713e478a5a0e13e9b8950af28414223cc121e46896a7e3748e87f)
(k 8 38 0x4348b82b49709e3d825c0f643ca52249c8650fa24e98869153424b284505392e39884ac22b4bd23a4d4a292922a2442f44e8e515a1844884f272708750ad21c9b95e15e4685e93202245d2724548693715a258872bc951312524fc8e89922e6e8399420748890f22843e89d21a5695e4f8424bd04ece928e5e84ea1e4349b863119374468872bc508b614b1821ec4e94522a1cc4395e4a48e82329d94949ca391527e43ca291d2942bca113215e4f93741c4248b9073163749f97b1194ec4e90f1ac2224348b86321e1bd3b27e1ac6e81ba9390f22e9d8851224fc378710b65387092e0c64e81542d931464218e119e3745ed0f0e24fc908951ec2f45723a21c2bc8d1322844f91e049c8906d23cb09515eccd98b0c25ace908a0a53a454d0f4ec3989f1ba2b49b92927a4343487522a21ca9))))))))))))
(br 181
(k 6 15 0x13e8795728a4fcd598310e49c908298e5010cc117e444af1724c433a8635d1723e09da1ea184f12e444ab88f4341532bc4c911182a590d19a2fc4793b0cc25ccf)
(br 61
(br 91
(k 1 0 0x0)
(br 159
(k 8 31 0xa54248a91d1a22f48892123e5784bc531628c86f04bc679ae2b45791f1ca454849272f6a98d123a2848392e4342bc83a8609d8b6959335472ee748b10c63041dd4b0d662c51c848792b61fca793b2ce55d730e92f42f6a992e20e4eda70a5a8e25cab86b3165ec5728635c378d143c504222749550ea4f49a84ec430a61aa478509725dc9a99a02618c7943c2843308d3042f651cac93b0d64f4929770a6878330e923c8885b172968ad92e1153a4b121a33c9798b1a22f48c94b1ae438a1992286538444ab8cf11949469d0f13212d533161bcbb85f10e2bca292121a49cbf)
(br 95
(k 7 22 0x324a71622a65789492123211a5792529a2844484b2b44f97706608d4e4a6887a2e4f4448c113b49425d450ad3942853111109711a39450a769688b929484730ad92e1fc54c63066c182f4731ca218a190e28643ca79673064d4429552c246455d5322e5a49891143450c928970da62cab92d21e2e450c3687512a2150d26a504a691949c45c8692710e4c49089f2641822b4731323428889694f54c8ca5e1532b4cf)
(br 49
(k 7 26 0x10925e21c9d845ccf2e41c2679472224ecc121a294688bd52c0cd4b4af232435271152c456c868d119a64c579ae1aeb785e8b124e4349091f29645c668c1132ab825a49c3385710e24e8393d18f28e15c9387d4eccd27224449c970a65790d12a296568890a127c27cc11623450f14b37464983)
(br 135
(k 8 29 0x4ed4301cc8492e7492128621c4f90d28e2444e86b13b0e927cb90608a58c1454ba91923e4b44e96514a474e92424684388a9d2484bd91e23a4f40864891513e1043094d08a19529354274438929093a4409211325844686b1724484748a88d182748a52c24643e8d521a4849a8792c4056d4f455292862744c8b10b94ec2e5092ca22a529d2182968ad21a4649088926a494a1041d3b2ce55c8e89e94a45428274a9e1d2939351075543a4839150ea4d5492343a54b0ad9724b85c8891e411a2e45e89929e594a5a7a2a6449351624ed1708f49417c9f0e950c8c856ce914f5845d4a5a52252909190a7886928354838372c2a388394b23248493ab625d7314710e1644f8fe1433551d12529a474849592522da2e5491124651702185552d56c5290922a748bdb56306939072321fd5300ecd50d5194e915260c8c8594ec24a53c449533a45726a5086b13929ccd12535caf02987319a21c9c95e648d1)
(br 100
(k 4 11 0x17314d16524aa19312a64a44c95e21c8f8cf)
(br 107
(k 6 23 0xb98e68b8e527215e49c4394b1d29682f651d532524e4979432f4b99574449091523a0bd4650911a0a749c8891d2122bcb91a23342965c85799a4549d95715a344a11274348f8dd)
(k 8 27 0x1211ca1f4c194729e3983997a3546895e474668b11425ec284608b914a848708cd2424748a9094bc4854103995e2b4a38e5173484588a12f621cc191d2129d90d0354af13e424a088f2c22449891d2761d49794512a3452d41c1ca4e4e12824548886f07289f10e444e119e092ab83325c508b12f64748690947c4b441c19a4ece92a61f48f8b924a968c122a1acaf157276534979472da59ca793122a424bd95345c88860a1a04b9250ca7493d0d64bc488873061bc4a92921a5e8cd1728c8b12b69385542e55304497a2e4e908b90723c3a89f172668d52bc5882bce124a304528b12422e688893a1a4243c949132474a391525e5687092a344232578b929c4b46f14c25a52c5887526a5ecb79571ca1d2a9894a422943c8748b1296aa91528e4248e8d520e05cc6aa0e164a288911e2949a92124a96942668d123e57815e50a0e45488a82a184f9172b6474dd))))))))
(br 107
(k 5 19 0x16525c504b52f45095528a2b44685a9722aa9b89395b33c2f47f4244388f16e47c4dd11)
(br 63
(k 6 21 0x238529aa0768392914e22e4949484e96a51498a96504455192222f4608dd2bc1544489d2520ec870570af16a9db3622e4f93712e1ba3586f)
(br 103
(k 5 22 0x3ea5e4e44a8d52b25bc489452f64a48889b91922214ca192149c4692514147c4391d22a334838b9)
(br 147
(k 6 19 0xb531630494895286a589d23a28452c8d059354438609721123748b90712e53c0d8b60539aa2745ca1e37460b4608c4f987)
(br 87
(k 8 30 0x6ed4702f53c5e95516e4646e8b51826acdb9a709e21ccf96f016d174b4a08a4a424f49494f16a2b45389297a21260896a2229e5c8dd28a4d49888493120e51d1952c27a43c5c94127251cc091914a554b18d525256451d0728a11a988c5a4aa5b5e29ed188b93524a15c0a399a178b6879291baa188a91747c0cd294508891029089d27253c2252d23a54c0cd5725217c23a6a95316e4e41d8178b6544a0a0e2b45388e8952e4a589697a49441c84a324c46e84691f44460a7605e85692e354608dd1722242344f33e4ed5b34e23c03185e3544689f09e8b88f56c9d87604ea19c736e5ec238870ee2d9570aecd8838879a72a63045a91124253ca3841d2d45c9a93110e10e4445a89747c6e91910f2f55b16e1dd87)
(k 7 23 0xd68491528a2e42b94124a4741191f1154441a28e868a42504a89550e229c5083782583594a4782b0a9284568a72a29d83c84799abd8ad83b99a2d866a961124e82d97a09e8790fa888d61d4838912720ea2d97215a2a44f85b0aa9a22e48f91a29c224a10ec1543c89f14a54ca889d15a53c509112325a8444a59724b51508f14e45c8c8b931647483a1209d1ad2543c16cc1))))))))))))))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 93) (hq (94, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 141) (hq (142, 1) (by decide)))) (blueAt (p := 153) (hq (154, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2 (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2.result
