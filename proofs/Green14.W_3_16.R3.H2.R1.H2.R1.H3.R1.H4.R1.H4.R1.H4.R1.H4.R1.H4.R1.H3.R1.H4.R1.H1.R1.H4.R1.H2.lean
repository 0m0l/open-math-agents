import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 1 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2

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
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 113)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 97))) :=
(br 132
(br 109
(br 131
(br 99
(br 92
(k 8 26 0x6f25a20d3b494832422ae898590b7184a482dc5b49c1f9732be1062643da06b182829690622650b3615257d4303893e2643d94309a5cc2d8ea28a8d824c3787306644c9f2ca2769283f09a5f4b994904f86f58c9d92519e9691b19c17c678ee5bc15b58c830ee46ca2850965574b7841a06314b8afe09357481a3e0a916f50c4dae21dc268810aa2849e95f06f58c2655312144c1ecafa4e4884891f48c2940a2a18f64b44887715f29c1ec7524a2be5191314325a94851a762b63388fa7e2be4f89d89da3e2682693b0ee918388a50c2274548b528a50976246524a193b2d21029284096a5341e8493224846252d0a7284204509228e8e5)
(br 82
(k 8 22 0x2d43189b09949c0642442f2a44745b18a11427cb71ca0c64a49d8970d61dc968c516e5d93902e93e46c93894a7e2344746311d1fc9d9570ea0fe4c91f05d23c1554114e39423c91284244728a311e4e8919272be54c47d290a15742ecafa1a0762593b06594e3a93d15d246514515632642de47c4e93d2ec868995044ecb1902286264911451f44fd2508f24c2824ecbb132494b082f2a4728c21392ed5f2b246cbc855252252868930c244827d5d2ae5085d89611e2c81e4b74b42ec4fa7a0892ec810bb22646c27d392521f49195217157c9e89ea520bc25927102165250632444e49905dac20c2b88ea39471)
(k 9 31 0x16e28a349270b2af89f0e20aaa6894848cc52ec8e893a9a3983e87318c1a53b2842243909f5b43383b81f4a127249cb728c27c27cc51064d88e8c533cab85b8f614517619ca892127a6292d29a0d45185513620c9d0a11d44986289f1064c84f92213a32814d1f4550d24eca188f146274ab9270e2594a111a584a885f1362444c9020911422ecb8aca4741fd5509d2344d9452a217ca71ca24213a2649b0e62ec328932ae18a46a4a09125caf87d14d11c1f52914d47c2d83e9062a258c3509f1942452314d6c458d9d145114514991215843888d8654e45e57124e17127c4684f8ce2741847d2aa4b4c08418aa13e1e99107348493a4a23e11c3385b073136498aba4a1eca18a0a26184509211295cc8d95324e48cc508f23e1a4488489274b4388408308e62244888314e18c3f9612721c4a103993e6289c93a5d95212313c5d82d11625c4089d14e0fc2445f0ea4ec9f8b493e1bc16ccf0ee12647c4d89732c4c84891b11b5341f87519e24c9f8489022643b87309144c26c6b0771363391f09920c32c7d1fc2a44f8691025042649b24213229ccf0cb1d426d4310455c548691225084d89713e1a42ed510cf2a44c93917511b23a50d39136484a124a6283e83d84ca824883f0824844a51d09933c25d3b11d1d426ca149c12e204a10a120c28499292252bc82789a106a89430793141cc908ee242114a191225a4e89caa613e3e89b1ca12d2851d09f942514a09132425c4b99510a92de494408e532c32d531214b454d1f2862754d2dcb5)))
(br 114
(k 0 0 0x0)
(br 93
(br 67
(k 9 33 0x244538b70d45b8a51220dca58ab12e0e43386311a184850aa0528b9214a70f206a9686714627c4b8fe12725a5492a0b2b384687943428c4702447f50c938550f211c868951942146b0278a950c9c8b711a1ac0fc4894a4944f89721a3884892709e25c1b86714e16d3b07129e28c2689f12e19c57d6f03f2545b8a70b24348903886a34819ca920c252484a782ea3648d9f04513c4ec8d0372144b4671215bc8f09f2aa23c7705c95f2924e44493e20c3b9510b6514aa87b12e17c4b43194e2be519131434a453c9512d2dc2dcb293b1125244f90314647925344045242b093d2a2242a092d1a2478811221224f83c8810d62e4851211944b4950ea146529650c649c9d0cf92708f16d3b3142443449514f2a44ec890e220c4e8b92ce13c16c3f98a13e61477093b7e5246b242bf85c941143274479470f24ec918890710d149c910a1b3e0fc1ec5b10652823c9127c5b4a096e0791fcc506914b67c494612a42a45292964c2142549101ec892944a8c21522147110232255848c7b6045c46502927c244690b913e2dcd10952964ed6904784f16c2683d0d24eaf60c548c259272d2c681dc16c1f2ac418372ce51caf993065214a30a5a9a504ae862aaa4952109d9224846283bb1a0d24e890ad228d1b15f16f2865582db362f62385ecab634b38b9906282c9823a36286cf85dc6733ea38518ab5a42a52140d1f)
(br 91
(k 8 27 0xb1b063f82106a508b5106274468a91022c2388ab03914e20c850be2724f43898d28a3b818c715c44a4b8a3e0f608c8e93d06129c318c1af66345494509ea880fe9394265c4e93d2922342d51f2a21ec31943102a08428a38ee51852ca14b53f0f65cc8d959152494a286118a13e5188f13a2244680e43f21457ca594548c48c93a922aa10a5a88d13a14c46d4509394227c7708f5c44f4c51442944f8921520fe508c607f4e45194b36e484919252f614b1fd2713a14c535490a32d6274a69274b49e8a5a7e8f8e612d0c229692af24f49c85a93a18a288afa362c2a28a2a822d216c4296124a46c688e21123457115f63c5152108509257c4496916a48ca28a4ac22829e93924a5585589516a8e84b4c2abe484b295524a47563143195141614bca5a286aa896a7a1dc57d1f0852c26756b0d12c6248c795f46c4e52311f494344a0a8a10a9096d4a4690a52be2e69493d12727e51ca694159513)
(k 9 39 0x34952274282478951a207f4744b8530a947c899232441a52713a5587323648c308972260e4268584a12e21a9210921423c91e11c418811124941a4650aa1524e83fac62be5345f097524244d110a49c7b014247c690be5342690310a244a908e25c8f3065c49d88910612cbf8d10ea49c5d0a127e09e4e8c611f244a303a91e0409525bc8f1422d8199461242be4948f1fc1a56d12249c8d04691e3b81ec7f2d4156494278250925a4938d10ea11e4a8d21ec3b82a96a1fc518ce2e40d20891647f1ec479030ee2541fca107b1d49d84a8a118c1521fc8119c12e2847f2ac278408a128e5049082f0c208cc79730f24ec2a48f13a254104492345185c89d15223c23cab24423d0d29c1031ec952761dcaa92908f2044284895618c1fc2149129c25c548772d5510508ab1735149289d20625c8f11a11e9d85588d5c4248b508f28c23c6709d91ea886308f1d423c8508f484c504b4a70b5284c790328e3d9512f62344884b89d12217c6308314c184448a107e2e8ab276102102538911124284a94607f1c4519510961cc9d9230be2785389113a16cc78c505e13c67c9d9470b6244710f63b8a923e5284ec268468e228c234771035444e9721a41cc8513923c1fc5a88d25450c3988d0aa484479421424348f8a1a461dc2144b14e2d439838abe2462e48d0b51441c49d1510e290850a26488688be10a2c60712855f2a25c47f11a514488244711d44949d29424447c47d032e4174a113d172398558d61a42264891e27a494a72a45942ad0316947c9d85f0b91241cca30a144c2c25ca4a2c651d21103142528973149f)))
(br 91
(k 8 28 0xd102c89f1365a9614fca48610e248450850a8223a6786794e23625c8309ca365aa822ac3c84a872474528770a095f0a94a48d95920c46d3925c4d8870678e61444b11d08c5384191d214898afa4627a4f96f32c106a788ea8657c4b8871ec2be27c15332d2925d3f0c621c679232362782243c8950f629c409212a650c5923a13e3e88319e26c4394614d14648c9091b13253c8f82799e5a94913621d4714d2d2564ae96d24a1a229c8d96d0f64944d8ab1322156508323a4b84191d28c345610ee544c793d1515249094111d16525a9c98f2922344389b27a678314a596a8fa4e19e4e8b9)
(k 9 27 0x1849088129a504968629961cc4d94703f9961ac9f02d1f4469430b62544788711625cab28e11f40c10e498732065182299626c47c7f2de44c9f8970cb04c90a9484b92928452caea3e0cb28d3b07f44c47d0317d20632ca295514b4ed2527c40c51490a964a427cab07d16c27c438fe25c3d31428c174b94b4a9019e5554d32a2344595621c478952a4910cb48c14623e2e443a8e32cb295f246234c52e2204258910ea2851b0a319e4184b8b94740fe5c9a212e18a67a4e1220cb2069d83f11648c9f2aa4b49391d13612c3a883102284438d12940a11f49186f2ca2943a91d27e26c3f8592e4a71632861a43c8689391368e88e9025044c93b051097474c509f2a413e9f8690ee1fc5492d14e19ca0a4208124257ccb0971fc8312d276868af8d14942064f862a428982a49f1025bca790314a4b453a8e48c3143988331e53c3496f0930e61f4408a532c17d4346c44c4d90d13252caf84ca3651c9189f2864885494f47c2522844094927c5592323e20c9694d0734744d8912de46c429032e429c14e96a3a14e9c85d2422a44d8990f6505270911390a347448a4e07d15251a360f6a2893a261521f41f44713a284658774ec3125488fa72474930b951c1ec5194e1521524850327c16446d3b0de2aca987d25249c24c50a3a24e5c875242494c533cb5)))))
(br 143
(br 101
(k 9 32 0x7f19c46d6920c990a12a4a993d07f254d9aaa62c898a68be2242a4a507d2acbf83091b4e457ccf86b14a48ca6a662563d83f8ce27cb70ea2ae4889282a49f19c5289908d88d9891fc950da55cbc830a9a13e4487333e48412a148ab0420e4cf8891322943483d06b12c8d90a13eae93109f4945a4b52dc1fc910ea5784e49509e1cc4287911224446c57aae16e508550ca174409330de1ec498990b72946287513e4782a55717727d0309f15e4581c462aae5183985aa0615714666cbd96b06e1ec5b94b19c9d85f0e65489d9263445089915746c2d4339162ce958548730d628c45875132494af33c27c2bcc48812dc45a3a0a123611b0d64286d1122aa4a828d394b4592764840e21ad393449e850a9a14a2549193e0a14e5b50214291659f18919c1ac4e47f2441225287d29a1b4338451a22dd5d06b47410a2c86d12a1f4458791d44e455cb74c42dc98ada1a29295e42ca190e13d10b2949f12627a4388911631431452932276518a109f2bc554578ea2d257cb50c516c15e548ce14257c9dafe0bf2946106294a398af89f0d21545088b14615c3a8d298a21c1849e97e4183989f0562bca68b50ce153554a92dc12d564710934ec179410488835fc8716a30e2d830b362a22453d0b55344f4bf2469c85282794224451a3a638e5)
(br 141
(br 99
(k 8 21 0x152aa9031424c4489325c45549495113a574c6a9a1032e4490990be5a8af0aea7651ca5094aba5c4a684c95e2d4478ea05a8ceaa95f2e240c999490ea2523d8ba1a5242a38c217e5345aa4e1520a6a389d11a2d4528af147484628a3a164ec819274942e29294d266654c296d2a2284ba94114a40c06919452a824956515f4c471020d4707e284349412a44c8aa98a2d4938a315e274998a52865b82449da8e5550d0a10a90be62c348af16e53c938b55042baa08e20e2b88528ca16a3a862a6215e2fc3f82f1061945a9220bf2d44186109628c3888f0f621c49c7553451c94a4a9c84384387e10357ca51021d44954d0a526623c7f16a22c1983d8872742825288e09d134830ce14a14c4687f17220cb59331dc0fc3b96e2723484794214157ca694727e2849393328c244518694ecbb)
(k 9 33 0x6acb715e11a959332a44589114d24a1ccc687f49c2bc9d32a5a43787702e92512b26449caf2fc535550991cc5496a06920cc69330be164ca9690e61bc468770fe2447100b76ac830e2548912fc22481116654b487731a1648f094a564ec3397e234235472a486892a9a2442448b2ca24a939952d21dc494408912743290e17555420c5d0af264938610e205b2a5471814945749d0b516423d0d1165288694208d2bc9308d356274929652be654b48771422d49395d0f68197f0184a914a2dc144b530e10657d2714d4c451c2a94d0a6a4e5a9552762542a48f244bf077284499332fe9c80f6938870e2234ae8c505711e11e3392b2a44852516e5f8488af0cc19c6f1425985b8549062bc4858711a22c16a4c9221472fc9593a132499031422ccb912121457c285690875542045a8a151c6550d1294941ecb30b52a416d284469872ce11c3b88b11e184248672e2544388871663985a952a681bcb72742844294310e4ac62843a8e4a459a4229a0e63d8694cc0fcb90a5244079284548a50925b9470ce1424293108f244908a68de2fc9295e1721225f8a54ecbb0438224bb11a15f1cc4286f284998398be50c4a89d1322947f2ae2829590b28e10e338af2dc4987d1724ecc38532062444794628e0950b61cc671022843f8690af2ec9596e22c4985796616e5c85791e1264888d13a42c9d9a22be3447519b13b24a1a24296d2aa1ac458871429c89109c96a5984e8910de614bf8a12aa2647d1391d42bc8d0a124c478458932fc15e2dc991262fc3d9872e417e5aa1610e49c214b514628e10a16a5054715e2dd5526610ab985a881aaa9c89ca4a282938ce090922a38ca57ca9043951282aa90d12716e9c8a10a928c4844b0455748198a16e2a42795f0a92fc554af0ea2444e85494652cd99274accf))
(br 146
(k 9 27 0x5d87f26628c3b85caae1431522ed470874e42e8a52762762949f0a317620c4f31c2ec2e42e47331c3b84790e474650311d428eababe18e27c5c99734a40cc491d0ea2ecaf1ca16e27c85099952678a198960c4cc639030ea20c8e8e52342a49f94f0ea16e5d91d10a33c2fa6393e29e44cbd97733e1b4c688b1734fc42a8e206c185bad22b254c6792923a1cc9c93328c9d8e531409f50cc742c2d45b9333661462d55509917ca588d07d40c3a87319d2065c87f0b72ac31c5b97616a3484f8a38b72ec4192929419cb3099165194bf0b74741dc5d90a08d2a4308bb10a2ac5987716e33c3f91d0ea478e5204264858cc8c513260c28c7d2dc27cb312613216a458a51551fcca89311a5c49d8bb2fc2be2ac5f9761dc22d571462944391e27281820cb72aa4b45fa8e4e5552722d8bf32a4cc3b91e2344e47f11624c5285494d27e4cc9d99519c2349f0ea13e5a84183f91e5d867d711264cc3b90b2765189390b40cc70ab8b715727c5f90331c938bb3062ccaf0af96a2bc21cab8c72a451cb714b49c4190315542ccf13f0a30ce0f44c88131c2782dc9f2bc42c75054ae2308ab93f14948ccd8fe18a31d330b752c938639762ae27d032e472a6227640c31c0ce638b622c628852a42e4b50b749c31c7f041a165349e87b27639833cb518e3a84f85b9066644287f11628ca585499e4ec3a91e13e5986909f19e5582dd4713e5785a85b9272064cc5a8f613a3194b0ea5dc558a18ca14321cc70b99465c93b08198e278af2ec14723ca68652a421cbb14d1cc2a50b0c71ec9d8b916a49c5797e3952109d0b52dcbd84e89f2244382d4a310a5c91d0721d421cb304395e678bb0a31942dc7b0cf23a8188f0b750c49851a16234d1)
(br 91
(k 9 40 0xa38a923a05b25407116d7b18e57ca51755a42a25298a2e24e8a383d94a508af89e927505332425d821c3f28c174b5034976294519332964fc55854b32428638671f41272ea409292e2624624c5061224bb0ce4842ec8709528c599470fa958639320b523a3f97e12d2d48e9290692acc487114621cd10c723a5c849c890be08c688352d25443b89f2042e97f23a5cca38ab2e21f41c96a2cc4783991a1c4308b98ce21c49c0c2579761549507b3064282d4969432da52cb48a12ec0b64392a1f49d1320852ec578711730b64a8b30fa5482351d33c51cbf11d2e54d0811422544fd551322e2678bf0f62e4830a316a1522d4688ce16a3988f0b527c274c50330c516a1144385957c5985b11e2ac4c89d1fc256548aa14b24e5794f13a2cc2d85513221c5584b25410a184af0ab2d41e89d132528688ab2e429e679062460832d443844c8307f624555541cc2b0c551c579270c2294c714d0b52569397eab82844a8624ae9713665795124e2ac8988f17615e509a231c98a9a10a3d9230aa50c9584ac5a99e2625d93a2fc224388d20c72464e98a18a31c9993d13218eab8bf1a24749495516a284a51290b667c4cc6312928c274c715f2d431c388b510a3485295617131d8307313d544c18ab2a45f8cf0a916a51c5112327a988429555341fc4789394a6884cc5a8c49462ac3b87933e2b24a4a528e6895d1512a44e86899e2b25088f0b55b4284c726257b4a073534209b50da23c3087107f254ae8c505d97d25243471294184508d2a0814a8e9272ca1cc8983c9062a4c714619c5592b2960a50fe449765543685d8a3154428cf0851125781c4a08fe4a83397e14a176228a124e50c128550f21b4d121c0be339669c8e5)
(k 9 33 0x2822ec4108195d09a1b42d95213e5d86f1c42a4628a224c3088197e1caa68368c6176468910870a916ccf85482989e932474c50a3294d288e8871768184f8835542ec751ca9c82d8fa14a4f4690772fc2654d0a312632952474728332465544f86d13a0e43e8750aa0e25d922234c70c5176908549022060e22fc8194d264488550c667813e629465583b83998a204338e521428c729660cf28c2ecc728414616616cc50c531ca189d4e45d8bf0c64844087d2d414d1324a44893f2663948e98eb888193e5dc5594b0de214b909905249f12617c348850c223c574c74e4c504493e274552421565089116a18e44c8192d26652c959532b247448885176cf89e97e29628d4d0d62045984f9723f82fc18e2ccbf8a308e224a514c990565b48e89f0ce17e5a84c83897e4a4a69991564743396d23c5084510a33c72875176578a18a51722d4ab85a85995e3f9a205b31d0b044ca395f2fc5185a9426d4d28ab11333c28c751512144a84a4a0afa57cc50a34cc59851a7650d391722ea68863a5a1592829ca562665d8e52d252d27)))))
(br 147
(br 91
(k 9 29 0xbb0c729a1a49489c96a4741e895034a922ed4746c0fe8da964b44b5532665fc21c4c4a52c61562f92929a53c52a462343d85f136638285233142ec4b132246339491491424757f12d0629568e9212d226ca69634fc4fd8f17209b4744b96928e688bf50c1a28ea5606910a1f4b54942564a4a094314a2551b14216a4ac9496729e8684f2fe5749693955c1421dc958fe2643e8cf10e2e42d8c704e5184b45097657cc697f2c612c1786709e5845c95719e4ac5f94d24a548919250fa0cf46c92a3a59c46d57092a36a582eca5a1aa6892a7e564949532664b49094114729a2ed312bc9e82544e93f534224a51322ca5a89b14120c61451068a9a51ca0a360b5092b286d13a4cccf94f0a21a44ca721f4494302a693d4e4a38830a112ccf0a103f95e5286d242142534b50de26c4c83793a1f4770a1017cbb2c621d4d24a4ad5f30e1b4908970fa4c4a9083272ab8b90bb3145f855c830a390662850ad22945d92515e638ab85c8a399e578c517e504548ce17631caf94f27e91a262ae34433d251492fc3457f2ba4f45c8c518e858e5)
(k 9 35 0x4e8cf12e234408a531628d250f62444a8a92ae428b50fa59c628b314e31c5f93112b02c97e5788512254c948b318a5a45193242c3452d0bc9312c285a92063a262bd7d25a5093b0c713110a254c39130cf314928638912a5391391d472850a3a23ab48578a72ec29c4c5631ca5c82bcbb18a3382eca334428c0a11222a53928ccf1021c45c89298e474b194f4b44e49897e81855d6529a53c5d93b1664b5410bf52c0a6ad24e48e8c518e92a0627e5193b2962fd43092a3a55cae8672de2a44c8b0925103125204cf51c344b0a7e18e62833d4729628e579420b551d510819065f85f92228e57cb098730219e8e9031222a49d8d12ca9c85f892a8e15e8e8e215e5a49f94b27631c5f95f2ec94859458cb51662bcda98d32a4954d29629a5da621755345f93b31e5bc9f93923aa189485aa72244418bf0428bb51d0d15f4c4c3a2615e51caf8a88474b51524299e264688c52862fc989394ac131264c70c7314c793f0b533c28d6d15e2be5d94f2fe51c95a820be8854346387f12a2e5490b54942951d14910aa692904a45dabe3b9394c431c92a0610d0eea48b90e242c948a6a3a40c92ad210333ca314950c5248194f0b533c34a822564342d4bb1221cc5289518a1dc278872844ac508c7139494a91ed1b11b2862a462834a1a474bf8b30ce25455831d5d0ce254af15f1325a8af976214728b925a34523))
(br 103
(br 81
(k 7 22 0x236a391d2aa27caf86f1a2578b51031fc2a873141242284a498a1251f4478212b64b49093914719ca92162162aa8d975272534aba6225640c5792125a5cc4193117c46c959221452dc4789598a27c3a88323a344a69292725cc2bd3b1664b4ad93121c51d3d0b7256b389b)
(br 167
(k 8 26 0x2a2284628bf25c32ca913a24c2be31497214238530548fe1064b88d13a2e44d8af2dc4384e4b731c4e4a6a7630e495211632de32cb99215ac10d2a28e8af2825a8b913a57c988712da23a51c751512445385b4752340ca4c8850f65485a8508961ec9c96a18cb717e2cc438b90cb3142bc9d11a1965485a9222ca53894b0223aa48164972825542d56f0976bc2bd812bea38754ad1b0a28cdaaa959410c51d55708b13f2924c4970ea5348991b0972561ec4189b13e2e42b8712ba2cc4588713a52c898992450b1732761d4b78a8a66494a49312964b48e9574f446c9289d91316546ca9113544b684392542c52c62967282a2892a66262a484b9254f444c3a9310af494438c74841ec46c9951c4c43d94727e41854a5a475030912364e4428c508e2066394714e2cc2c8b71061d48e8d10831221d4558cb2848f)
(k 9 33 0x5a52b0b2a9625c625252bc5f95f11a2562c8a2922302494a69290aa504a289155416a4cd2b5242d4a2a564cc538770965b9490b516c5995d17e868908a93142d5870c515257d3b16d1d4494a48f61521323a98e40d1b0a923c968929494e44d95b27a0aa91d2bc538bf4ac3a84ba0612546da710361c57d7912516e628389222364e8458928e22366294917212c4f8a70a961ca684b96e20c5f92d2725ccb1a8e1554ad3318e18e4795b27a26d3f09742c2162caaa92511b1c44189f2c656d3f2a62169089fa5a50457d3321a4a45b8b5a561eca6a620cb4a56700f4b50cb2a45092e26c32c590ea3144f88f1722565596106295246c25c4c89f2d41c4af172234428ce25631d2521615c4949589c9565b89285096e4185b895a3649441abe13125c494a911a3144e8ab1724ac4f97e16d46c484999520a29522243a93218c6392e12c508910994e410a5496a05c9528d8f606b25c9f07b26c0774cc6393f2bc534a109614c4d96e16a27e5b90617312e5489ca064ec4d87510657c4891e18a2a4bf51d1300b62aad7a8e9594d27616a869410914c41984b8ee2be3a88f14740c51cc712561c4ac6245b52c494bf0915cc51ca59252e64cc22d5f15f524bd895aa21fc489415fc23c732c68d89f12520c9690b27a4e557)))
(br 104
(k 0 0 0x0)
(br 66
(k 0 0 0x0)
(br 159
(k 9 33 0x45081845264ca8a70721442b8630a29032646912b2044f55509f1543984891a256578478cb254264ab07106588a46d2b27251c4f96e54828e4892b46cb488d27a12e8586313a2aca489325a48c3f88d95f0ae4b5030b229c40d4313e474a504e41a54716e8d88b0e62bcb1840a5650c9689f13b40ca923a9284e4cb05b9964c49924a484495291294742dd1305b99642c6311b226a689588b4b432c932762bc265032d4276818b511a4849e94316e42c9192b0315248e893314bf05a97e5c84846927a254a192b2061043a8551025349c87f2664b42f87316a2945c8912ec508a31471292aa484a39534c4554a49812425744c52942d5d2aa1fca28b51022a4508b911a1a44189f3162ec259672ae53cd487331a2bca38e548c50caa9691ca524ad9592a632c46d2124a4984b8aaa362a4999472ba2ec3993915ea689181852332c9496915e4cd1d04e8a92baa195b0e6196489a931a20c9c89ca4a51ca494f23a2ec99a5a2c22aa48d5726611b2aab8a62484a4823d1b234594690714b44854523a5344d95b2a29d8b094d15e5244197325a1d4c495d2de2ec4c93928e474af9254f449424c19d392a4c99410992bc5a8b91392dc0ea9c9422a648832afe1632dd212661470d2285550655c49c86296a2e45289c8912bc554b707f1d51b0c50aa4949c93e1222a22a29c93d24a2846289e8eabb85081e2bc4d89c87e29a37890a162664c4b091b28a4942c8c563c5546705497e2bc48cc527c53425c9f2dccb047a3660cbb44cc7)
(k 8 35 0x18a2a49d9a50e228c992a23828689f1575fc5fd4f2c634a9997b2be50c3d9491ca13e9e9032aa1312525ec40ae61ecc39692aa57d4d11a2668e881a424b48582bcab9972929195f0991dc5f89b13e204a187b2c6484498628579268984fa1614f48d2d05b28d2505489dafe11ac78bf23c11a548aa5a43d85298a11e5d8b5172129132478ee1262949d8e20bf294cd94316a2ec5c8a957c23416ca913b3148987117c24c9d95f28c2a49295f1222948e8751722d4af08f1220d25d8712262e4244a90a924c5a846a8a1f451942292272bf8a0a4247457a0624a85a3615e23a2bc5a9832524b53919f494c797f0bb1caaf89692553c53c8312e58ca6819d6914620ca28b924a0ee2887d2ae24a578a946c264b194d12e20c9f27a13311e4f4b29312365094f17614c9185f2e263c55caf44c27d0b2dcc751c958cb))))))))
(br 103
(br 137
(br 105
(k 9 33 0xe21065c89109931410a3da664c45ca962a4368a311e0fa6392124e56c8585918a27c3a89b1562445a9421522ac5b0a1052d4729e1c53911e25c4683d95242c9396e26c3a8ab18a2445f8d224e14b272b58d62aca784f936484af04c4b7122544a0aca16c3894b14695853ca28b395d51c994ecc795f03eac2264554610910914ac9c89f0a22ca3887709f62c2dd790b71ad710854343d8a311e1465f84793b2d453cb298a0a3245a10a30ea2158105acaf11a21c2d98d28a28c5f88f51c5b8c71334ec8695d4c42a49da429285a96b18e28e2d45f8ab28257c9393b2645c92122e2050315516b13e5792b1222045f8b928a63c9da6e26e272508aab02204245650774ec21d031396845049b9454ac4aca6881252c789dade3069382156512240c9d8c511e2762524ec8f24a6385ba721522643496a0a29426394610a5449085b122146c792509940d2b1361423a814c3e98a534928691720ec5b86b12e10a4c8aa82b07616c92a561bc28cb502e9292ba21c2c93b284770852a42a44c9220de4d84890318caf054a4ab78bf51d1b16b0f24a4af88328e15507d4e4a12dc4384798a1d4284c7875122314a30c55c44d8a39720ba31e9985b16b5f451d9b147594c18b59334f451c5a8c55049380ee8da8e9488d94606618cbd99b4e420cb70a31474cc54927564af09ca060de579651724a45b9271465581dc5a8b92849b92531e28c819390b91222c88190e2065485a8ce31426c7558d07)
(br 99
(k 9 23 0xa8a8e26e5693f22e09ca62a6a760b54e43aac227e3f89da420ea4681da661751024ed4d0ee24c6294526c4f4949632de4cc9c8c1b0250456d511511dc81899aca1521534a4c52bc4a45ecaf136b682b58f206206358a1485071550a88b51229c8550c51c446a768f85c8a3848a760af4ed3f29e2e68384889e1325cc9b10765c4f9525f52512529a4e42bc5693640c4b85691e11e5a86b26e47d2708393924e51d4107218a28aa098326e49c1e8770b241c5aae628ab28b1a3e23ec588fa4a08c278672dc0a128c911022642989d0af26c2d8c50992e424415251a8e3383588f1463a89d8de2d40b29c8971465b82a8652061030ca359525744a5251271d45445aa7626cad10e478b51722449f87f2a22dc4d86f0b6a8e4cc9f89116e164970b72bc25d7324e10e1dc3f97128a9b8aa84726e514938652b6c1850a0e2ba4fc81881a8e142b29271554dc8385a8ee19492aee1362bc7518c24419cc50c52bc4686b09128c2647f10e0c528c7d0912e41d49b06d0aa2343a854922262329250b2388548439514e43f88d0ca1bc3e89b0ea4783153712e204689612a2594308a9067534b89452424c4928551474fcb724d1b11f27e61c9b82454d49d0b)
(br 90
(br 146
(k 8 31 0x812163454f2724849893b15e51c9716347c15b27ebeac64ccd096356c689cb0d2704d690d242274ce9b729a68cc786b0aa47c8d83951c1ac99ab213154c4c9474e451c3e90d27248481a5626285a4e10b2047712741c4982bc971961dc1a4930a24ac9485d1461cc478958fa514b2894a6215e2525692b0ee68939131264b7055aaa5649393111e17c5b8565212bc3e9390d241c4f98a09120424c970ee09a224629292e66054708f09728c3d94f27c27c4893941c266988811321b4205071610e449cc519c112a58c5484a9)
(br 133
(k 6 21 0x4baa26359d12215a5595b0fe1dc47ccb0a128c4c5b314b5ac2b53714b1d4555591175fca28b1aca2aab985193e4ed4d)
(br 134
(k 7 23 0xbda9a2acce8511c529a4a4a888a29ac08754e4ad84e98a16c408555811fc4785b9464ec5485785851b5349493127220c0b69cab615e9da8e05b0a29c8d126245cac92924e4ec7309314646c3fac62c62a52b08f8b75446293125212e8b95f32c2649f)
(br 166
(k 8 21 0x11b11b11e5485489993e0fe9f95a13c57c4cd3732c4fd530cb63c4dc214a913e47c3d94711e20c77046c5b575196bb95253c418ce0659524bace11b4dd7b17345c27c49a0e1964dcb598f0ce0ce41c9c8992a4a38a128c2ca24c204ac97b224a928e5e42c8830ea2750309bafa41cb590331e53c4995e0b1a82818a115e5642ac818acb023453911751c392a3a9627258d072ca93818d4b0bd8d232c12e448723384f0970ce9a2142a0850a629c824ca117451d4b069214590be0890ee9c85d1cc23620c970fe4088f08928a47c2994607d344348812ac2bc9d1271062848d92913a0c4a3932196284ba8ab242548999271a228c28c93236259331ad1b24e4c425d1f2b2174838af2841fc730722364e88d93324e51c9f8af11e27498a42242a8832c7f17c5444eb3a2ac112508448b24c4548830692142e8a89021391a439855262174a3ada1411a4390972ac4104ba5220c9f8ab0724e4d12b4b7)
(k 9 30 0x2fa29eb296f3020ba132256c7aca2ca998b09020e46cd510b599646d291292caa38a085d272838658a98ba9085686965424c518a58735ac5ed1b0720e6448b6a8e20ea888a548018a0840a36296949592669b801aca282258178ce45c2b54708120c112a089faf6282a794b2d241c999890998e68b95128e228568998972a212e5791b32c5188f33a51c428834842d69993f1465b58f2dc46c4f8bda425457917d0b734a28d39164a10a25b45489f0ba6244b95117b13e3989c8f22c627c3d9172521e45f11e2823e8850994c408a9c88d89910a5089f22e2368397919c5c88d94151c2145c84548427ca09066285489ca964dc245731292bc519030ee5bc2dd5927641c19c48a2e22e2769b93e2361cd3f057a364e5471390c618a4f91727e32c9b87e20e20eb193f20d4516b018c934e44b9420c4c794710a10a9093113e1444c5891d4129554a794b206b592b34a2c65158f15516e4a51b28e13e8397913aaf927)))))
(br 84
(br 86
(k 8 27 0x8a234a8aaa1a4409370454a4389851361b40f4911461e426c5b0aaa424488f10312107a21c4488d082136508910b630e5caaa2aaad8a315410450ada16e5f86505f89719628c3995955432c8115e29a3888f0412dc1056d0872845313a11b1422bc851211543889e8da29a4893f12e28e5198d5740578d62e8da32c2753123e31a4884894613d62c4e9270ba4c4c6a429283f8a59372043898508559c4784294216e604988715ec4f4a8aea11e3286588f16c2845f9466844cc55498a6eb5892ab25059503892949499)
(k 9 27 0x9714d24a5f84d2ca1fc3882a8ba49c5154713224c10251d6319445c8511a0a35fca12dcb38cb5942d91726e654408558ee25862a0616e40c8d97e4ec1fc489031464988d06525d2b0b727261c9b85b0d25343b88f2e64ec4b8bf20647c8703326c2dc2445b8bf24e26c4ba365c843881126264a68851cc2361f49924e32caf0870fe49c4085092626429a5589332c47873146838495991034f4ca9650f65b452d2b139434272a091727e15ea3a8a15e4ac0d54123428ca094f1255149caba1410c528d4731a654b895d25628e4956564416e95999282266a68bf0e62acb9092883972a38731942bc0dc90a4a10a5c90b2820ab0dc650bf2824c9220c62bcc18518af24c3d9171470f69d862af628ea68850772ac858ac99626632c8592520eb588196b2fc5ed1b14518928e928931324882fd4719451c8111b15624e838972e42668b96b24a4fcb6812d4b51cc194106a5bae625231a2249e933322484a8890a0615e94a8e236b297b051a8eb689da7216eb38b589334e61c399960b74e4a3a8224a27e9cab22060fe99a2e2665ed4d13316b46c9088141c858b39770be45ca389315e41c4c922aa8ce3123149c925062a96a39410f614c2bd5f15923c1cc550c525c4c44390b0fe504a3092a8e2588d14d0d22bc4695618ad084d8a326428c3d97e14b6249893905d4cc41c57a4a57426429657a0ea382450315418a658af25c45c4b97e1963c865847ccb28e484c50f2234234ab28d6b04cc7d32c4c90204092e28c2e9965143d88511e314b39170390ba839471942bc928971420dc658811222349307b2e49f))
(k 9 27 0x264c52761744985511a504a696728e21c1e47f1a20f221449c49c8390a5b42144492911a569420ea2b55f2a2112c288d88d12b5644d8750e42449309b514284288ab1261f44d8832dc4cc8d8912da41c7700ce5b8c623406c6d2762ac2d89b1552724182886728e5b45b94d28c0ecad284499851142a695850ada25693871136092a081d46b10aa38932a22449902dc49a3641c4da8e5ec4c85591f2664c49e95504da364992229a5688d8b211b1b5290b75043a8a09451061065babe10a9388198f4acb90a127c594518ab0e241ca882362ac672dcafa8a2564989b036a8ab699513e29a5685b93912628c3e88961449c391390ba4f4569226880f53705d0de42828aa22a2ba91f06f41c122a893f2aa0d4228ab14226c6307f0d2594b728a15a2dc9932c1411d53928a28aa3883ada28eaf88d1321565b82ca8da8e2642e49330a4f4a68a32b22725585b2762344190719c28c9108527c4ad9511f2b49d02e8a349c4f89711a09c0c657d1b2564a4aa89b2b46584ccad0fa20c32d2b2d25143f8ab1465b893a0e09e3442b59724c27c27d2b165244990ab0834aca398310716e8d84189126ca596b12b4ec4989f275251644b83b0b61cca287d15641c1ac790851252348396d1c4234a30ab1844d8aa90632c9c8691751554949485112132cd893708a4e4494712240ba6582ea0e0729c8519261a43e93e0690ea272ae9b121a32c9e85133a36a820a2a5647c939372be4ed1b0714e45152108927c27c44a4a4e81d49589f196274632729884e43485111acd87506712e2e93b059564b782e9830fe4ed0716b2de3789593916c2565b95626c53c4391b1394dc5ad5f0755d49f82ea0e0b2b799613d60c8395f28a234a9b621392744b82d8da2143d14716e4182e93e5098a5784f8c52fc2b481)))))
(br 131
(br 144
(k 9 32 0xea518448ce1a4c49852bc9388b10e1ec4f86f0aa0209271d44d8a39422da3895e54412c55155174ad0850adab24f4b589b0f61bca111627c910ad24c1a65088a15a40842b2a24e51d250ad1be65846a8a0a11a6aa8af15d5144296e08116e624ad2da4946f88b24e8f85794524a5582b4af24a2dc9d04984998e2a85690a0a59461dc508af554a088b47c29c3913d14e21c938d3252504a39020af2b4518a118e1ec5388b0bc31c3d08565411a2a8a711621c938af5d40a71a4850fe5b88d82bd892a64ccbea3e0f4aa8a596e49c554d30cb0d4244a749426cab05519623e4289d08559c214ad0932845393e54837c4f5252b4538ab13a51c6516d1672148d92732a54c8b856a525049b8ab2962b65ac55893a3e9285796723623e9388faa628ea093722e4a44113e15e28e81a8a0ea4a44e8a088a2143792728463cb38568b74b41d4d3474b916715511208aa09262e4969a118e4945395a27cbc89294554c268114ad172175290912aca907b34c41869a3a1463a85389994129a0943b84d1a6104a91a428c4b0de09115a544a913e28d470a39a65781a5290961fc8e8750de2bca113a0852961cc8d9122ac5bca591b14231c4092611224ca904f274b715b2964dc8ea4e5a85a88d1420d20ba4895226631c698a72a6284a29772dc46ca323a49c214870a90d32d547063a5a4d85a9562748f13318928e4cc3895e544b694518955c55d630aba4a3383a92540c15e40c4287b11e26c51a8e18929e4dd472a46384fac64cc55a7a1455551b0584af137514a8a8e1cc30257aee5c4ac8b91568e89991d12654c5a86f32c13e9ea3e1728b82d8d32661ccb69871574dc4d8cb3022ac46d1d2a6515290a113d2bcb719d49c1a62a575504c5)
(br 81
(k 9 28 0x1262525a91d0625048d8a725a0a92b45a92d2b252c4a52523a6582b52718a29c478671064742f95928e1c421ccb16c2b55312523a46cb71160812361c44489932c5b93618424a2d92723a1842994513229c4944d95222c9991b31c2522dc9d9591cc65871236274468c728e68822c369533149d8c726632c4187516a5084cc22d2715152c928929512ce498a9a5246c21a40a765a88d94e234ac899050a3a638a291d314284a907f0b5314cb0811264f8fa24a24a5693d2ca1d43e85b28a59c4789913a284a392723a4883782a8e62044995914e1225046851b2a449d5111652c474938fe13e24c7107131446ccb10e51d0306590215248840a4e43454cb715a4a4ab09c8ce20424a3e93e1d49391d106214488610e221c6884196e2346f85485331c2dc558852742d4a11710ea2049388d18e5682d5390b52b454cc71262f64695928e0e662a068f862a4e8eab25544593310347c1b51b01e2344d83684a2dc3e94230aa889315118f2d4285550793142153d28a22c5106106147d7109391b2d48188d13a1845549c9425154105911d2726288e9163886289311a274a288331c29640c9993b23e1bc3f9422dc214ab95b49cb8a5a07122449ca12b44b46293e13a9286388b28a13634ca12442ac59c932761bc2dc8324a27c49cad0c214424c9d0b551c514710a1564474913444ec284b3a8e47c9391d13e5cc9992515a3445b91b4a4af)
(br 67
(k 8 31 0x27a15d51c8d96530211624aa38d24b4a483fb0657c515531795c45c51f0359422a44089d5ec23e62854a4a4fa9627a3d91d2bd1b1a25c4a4a8e544d9851d3d5f45ed830de204c795f2a623a19c3f9632922755928227a9687b21aad8a591f23a46d3b0234548b752caf2b42825788b15a58cb291f1022dd2912d25247c4ed572de58c3d87f59c2b44888b21a1f42444187b1165083a93a154328508b73143145b9522048d96349c28aa587b06f1069d95523e2728d893a4a24e4e8812be2ce4e446d1f24e57ca08552b254a060ce46c8f11b23a4d8554911322a43d96313623caf8d329627cdf13d15b37c698650f626c2a49297246ca70df12218a4eca10de5bcb191b13229c8189b10224ccb)
(k 9 32 0x9d94b26e4b48b86926649c2bd891890aa6385792216e8f9420499a65091f18e23c5b86524a1fc24e508853142493319618a45b2223e2dc9287f12222c811031222c23894b09f22c658af26649c40862a4a2dca90cb075284ad1270c547caaaa23226f89b87b2061bc4182295a122558650af1d44685086f2142accb0692dc2bc54aa2103494939321524585489d9226f8819022d624e638b734ca915a27c4188f30222cb48851412d4688a12e257c5c4911565eca882b434952494a39712be8f8554af28a4f4b702a5476dc259830e657cb79452769685793623424aa394127a4b4d31612e29b8b097110a32c3391b20623c4f8732da57c469510af3144580fa3a9a61426296a16a68a3a23a46cac8fe0c634c2bc5d1022a52712537d4b1ac4e824423a428752bd3d28a2041d51b16a2fa1c46f8c713e274af8ad2ce2fa8f95536649d3911d2dc2052d0c79511421ec2bc914742bd2d0812a4b189c9a62e28d8df51c46c142388ad16e31d1d1526753708faaa514a392d24e9990d0910852c254a2e18531c24cc509313d0a14e4c50d25c4468a913e2b41c4b4aea2442b4d111f55447d330854b4af09d081214b70d798a54454a8a069315170a889e95a6388b12237c550c5195590d113a18e508a91962dc8d8b529c13cb688d13e34c538a29522b46f8654a479))))
(br 129
(br 146
(k 9 30 0x34cac8bf1964acc487f484568991a22743888711a12d0bf53c3d94d2365149c92e4ec46cc790e29c5dd2b16b2b2699520a9a624e5971ac2b4359772f21d43f95e16b514a9843a564ed5f09d8bf216438d312c4ec5c87f1a22b44e8810d323e8595355c47c8598e4cc0bf19656ca59a110248abe0c76450b0a6aae53ca595d2b65a4579334842cd3b09134c5392b2c29e812e5aa1634c6f17f2664b4634970de2b24397732e4c48e93928c2ae5f89923a344569a10a92d457869ad64f4378c72a64cd6f16b05f922664958be896548ad077234ab8af97d2e234498b0631e5385f9721529e83595e1bd3f0534ad2769e98334231e958b0972604274b51ad58c2fa4089127e5f856a6210210218cd699710a2e4ab92b5f5210ad2a69c84393d17e1f4c088d13a2a4345610b34ac409212f258d5949c23e565890ee23cb78a718e55c11ec4959132152a58b316aa787f1464745f92605d1a642c3592e09c9e84f1460d65ccc70974fc2766992b39e704d99a5216475610a32421dc1f49323a564388690e44cc9d896296b78132548b915612c358af14647c7157c47c909550aaa9646c9992b5ac565652fa13c3588594654caf8bea7eab8479211324fcc08612629389e8bf1bcc5)
(br 101
(k 8 21 0x8142d2118a28c5785fa3a2ee4747716357c59c871555245855916b52c5655710b574a98bea9a4e442d2d14d4cc4fcaf8a313f2bc43a7a0ab8e619caf87128c3183c9312821221cca32a425caf0af03f097314399410ca548811a29e8558174972d4518630971c4378af12b315211651022d42a55f0e62b4558710c61bcbf0ad12e152628579561525f8578a959468aa215a684c790e8f89f94125a4749c85f8650ba1e43984c4bf159484ad9412664f8b512131416a2e84b2b4a90bf52517)
(k 9 27 0x3a88d12e2a449d3115642d75122085a429e98910e5e4b691d554a888913a2d44c54b1275242d4bf27e12e55c9887b31e24c599471412621ecb4ada4cc638c69334840a31d5754f41d46517521c4e85a90a1c4c485aa4e14b2d4ab0735451f15f2a22349395e0851313143f8ae9411a25355928c5f84c9522b4ad8b28b317e614c58932fa2aca593f09d146629332a69e84e8ad0a9314551592824c4cd8630de3444caaa514264a3927191474569490fe56ca296a0b515e52c5587f2aa524a3126968518a68bba8e504a909929a5aad64ec1323589304f9526287b0bf5b4a489d27627a9384c98e5651713d29a2b2534534a930a31ca0a3e18a8e8bf2aaa88b297d2e62aca09512b657c4292729651c3a9a69c84b4598b549caa97712655cb58d318a2be9d94f28a2b52b0af0af24233e2c2a586f13253d4551c51d6f0b5296a085198a146b69510976cca7a8e1524085aa8228e379650a35ad5507654510e484a0955166a59a62aaaf8c1a922aa524a094514e9f93115542c9d890aba31aa6856a2e14b60d390479222b49c86f1262e44e949029ab59970f28b93f28a29c478972565e5312d44eca32ba3148e95f2fc18a2fcb2afa51c4398f2ba938ba93115e52c2825496a216428bba7e16a2a4bf098922574bf9715942352b054987296284bf97913a624638b529a90a8e1462354914957c2d4a38a88c72ba2fc934e451cc18bf16a938bb95f2721e4b297317e52cc547d1b)))
(br 133
(br 149
(k 7 23 0xab10224e13e9ba4a5488d13f0fe49cbf1421bc0faa2aae47c9683d1024c4a084392e5488324a10a938428b2314b7026e53d572de5d49396e4ecd317e5c8d10671324e8494a793b142ab8cb14e5049895f0ca2cc5f8a32b42ac4092524e284378d11721d44e9222c61e42a42dc5192e0fac0aae2ae24855c692b425d6f12149c32d7513216e4fc4b97e0a355c909a624e5c96a1521a22b29b90a1dc8b)
(br 86
(k 9 26 0xaaa3628c26451a96166938a5a7e26e52c132a692d2929f8a7a4a14b17ea6a4e24eac84ed311e4b50b317e2d427a9f99650496a420d113728d251423a80a14f49d881132aa87f0ca4c45a9526151705aa9a5743a93d1214945193a13708f16d251212aeaa89ba3616e9f89096a638c38b5494892d49e8830b549cb70f216a494bf0a916a4883490224a4f4bf8ca21416e6384b8732d44887a17e25c1295d1661523989090e12e4fd4b46c49427c6927ec78751171bc2e216c3c98e15724a5a8910de4b8a6b1a5fc55c2693d28254442952ac8358ba892b4253c5995d10a4c441a4246c55cb3937166a58a5a7e0a946c7913f2fd6b0552ea5344c86504b94b10aa698f1024945989f16349c4855903d8d25b88d8f25a8398a931c6712510a09096e1bc972d43a85f10e658638b50872fc418730ea4e8658b528c2d45049f837b0e20c939312769085a97e10e27c1c88d1662fc3794626eae82a2ab9412a64ed553b669455ca098b64cbd99527e27493a7a0a324e5a93d31e3a81ccb518e1bcc7a3618e2f8398972362244c8d10c60e6518349661469383497e928a60a325c5b9568f89295517249c564c715327a5b8378ca196be85189b13eb5898a5250449c96921262264a58439023a847d594fcdf)
(k 9 31 0x928851be45c46c989212b228c28d2d2522fa6f84dd1b2ae37c43996594244a5a922362649686f2ae5944e8c72928bae213b17155d2524231ca491731413e928df20c508b70c58b71a65d4b2a9a1e4439211326844598f4c43a9610a5a4a5c95d27a2a5272361526f8770834fc4c4a799624e628c714518e52c5f92d16a5245653b27c484a6a2eb1849c2148b16e2c65f88f17146d25157634b68d191b1562cc6389f054a3652c4188523c20d7f0de27e4c4558992dd4d08f0912fcab87b1a2314508b71565fc1cc8310e658790b507d18e4dc9388719620d250de2dc8d94624e0ca27d650aa13f29646c9713222c5184b96e27e938792d41a4a11273442445191b2744384852523621c4e90a122598a59692925ccc518e3384b56326e32c6397f17224a8d87910e3a82442524096b26e52cbfa4a5488308b2143a86f16eae80cb146c39522cc418ab1a29286f16e9e825cb937d1f0bf24a4ec2ae9298109f63ca68c5142544a09491494c5370cb4844dc6f2ce19696827698a3663c4f9572ce8b8a592156446cc70a5a4a6f89d90622e5b89f9172e65945093b26227d3d11712555c9da522c60bf52ca98cb16328c5996722e13e9b8abaee29641ad612528cb3a76058cb528c628b317212cd998d24253d2563c17eaca7e21c55cc709490227c3c8ab29e52c2d45f94127a4fc1cca310a5488d8962344388d9662846889298a2e428cc75f446c46ca31bc2424b9a52965b89689118e1d4df47d55)))
(br 139
(k 9 36 0x13306f1271d49c87931cad2ca34ca284d92b3142a4ab0ad60c24e53c3986f28e24c9d95b14e25d3d59c23e549722d447c13b2449f96a17c39927062a624dc2fa8e18447a721c4328aa87f15434c6293727a1b42fa8a0fe3e8b915656c4697e23e29a51c2fc484732d44290d2ceb593705f4f45ed330ad2ac2ad1d09e9a624e5aa562ae27a95a8a2562ac4c8a91f41412d4bf0bf25c998a4a4e4fca98ab18e9c89e93609b4f4c52dc242534b52664ac3888b1552f215a4495226c4b5270a113653ca48c759455d4509ca56698650c73144e4638d34345348691e1524887514510a1d46288129a4ecad8d10e65053d5645648695d116194a28a2a7a3144f88305497e4c87511a2e44b89113631ca682d54d32a2a4629454849d0628b3272524478890fa114388792ae348910da194538b92644e4ad09e1841554dcb5262399810915744585b93a234475272425f89b0c097e534b993f11e434a793926e2b4a9181284554ba89d2ca2d424539139434468671362b493a7618a55cc717518e3a85490a8d81551b09715223e9085f9225a85f85fa36328398971e44ed3d07313f46c470ad16ab7824ca71321bc8692b11e4757b09115a3882b4a92144ec8d92b6944ed6712b2423869dab21291cc4f11b27a338988c61554859705694e264418a115627d3313d0f24d87518a0912fc8d96f14254c9987924229c3789b22ccb)
(br 143
(br 95
(k 8 21 0x10220c4088325cb713a24c52c9d8ad2dc9d95f46c3d8e613c3b8b318a0e6144a307d14c2e25b86d0ee13c484c50d23c82b53f2be5ec9587b1064743c99627c16e338971464c8b90812563146305b8e612c62839a7e0ce1d9670b518c95829847a362447b07e13216c5b88f10e4ac7707b13c65819c990a2154488cb0ba23c4683e902518398b18a64f89f85555709116e348a31541f42089109a224b509e8d29581a4b506714c3190213e0d2489390b52dc9588713ab284884896a0e4408a305d09f204cb0cb4ac650b508116c0fa5a9251ec2649f04f8fa298928c61e84f873314972a413e19c4795224a0d28d9510ee488939461523989b89732c378930c61312d49285524225c3888f0e628cc50259321bc318931224e82451b21c27aba91a0f65c9160659462e4670ae4dc4e48b0ee2dcab)
(br 81
(k 9 23 0x4e9be1a26580e614c592dc628a69560a2a082891d2642dd210930a617c5988b09e484938ab19c20c928cb126214559020410a639855a4e3a96a21c3889f03d91b1164ed3909961caa91d13e20c4898e0b516e2ac388c514ca10df23414c125272a3822aba46cc50732d4890c50a64944f87113a184930531bc14c990629215c4308ea09d21c3a93716e938224a58cb5c4378b9a660e24c92761c2dc8d13923632c9584b2841120ce9c98a2d44f9560929125b87114749cd106b0e228411cab0592dc51c5b90618a8e85596a0b2688439662ae4f90a09d2ac509225782147d0b1922408811f4b287111217c3982587349410a1c98a0a6a393e28414c5107d1144382585331c31c9f94d29632c5a89f12210a558439424988d09308e2e82445b26e204b30531565b80ce5b8fa32c3886512246c2ad0d0ba2d4468b327a9595224a0e22a21749387513e2058513b30e1be9b89f266504af93f2ae25c6382396a5ad5912719c968a612610a1744784712e2982990e17ca90852345586f855244ad)
(br 111
(k 7 20 0x2cc244439211bc49887122194ad4ec24d8b15322c24d4b09123c4183a92e0e627a488750a91a25784fd3b08754c2e9290762049729a1a2b288b11e6584ec7510622c498b331c2bc569321664e83d81dc6952cb715503d52c0f425d4b21c9e8553665c82ce9d90e4859d17712e2dc1984b9591ac554af24e157245631515949c8568ea274ab)
(br 99
(k 7 22 0x56ab2439530a64ccab98b16e5ac2aa568712dca8955236604d28aaaa6b583492d3165049b88d1ec999891254ec2b4650ea16e628418c516a2cc5b91e15a93a420b55657b0a90872dc8d9254e42d6a697b27231421c56a4a544a9a7a2365349285d08715a9d9321374848b)
(br 90
(k 9 26 0x2da49ca486309709997f2a4aa85d5342a5474843c83391628e5786dd5529660c29a90aea1a4938990b8a9a5acd08af2ea2649894913a4a4a3ada1d51b14129a9685351b5948691d14d2625543497b30e9c86f17d236928b18a92621042bd2d0f24ac55c66c1a43992e1dc9893746cb188f08120ca9aaa2a29989d24e0af2b4a398b29e58c2a92708d9711ac3c93324e5945589d1a4535410a8aaa95a964341791ac20a429288d9412622844e93329e58c4b92b4e420c3c8fa2568e96e06b2ca2b4d08391125e4690ea544c384b8890ea9686895613c4089d57c33a32ca988da4a1ccb38995540b924aaa9314857529257cb2939276474a090d3142bc1ea421dc509392825941ccd10ab0d64084d0fa15e3c96e2423d81a25ba968e8751662741cc8f1160f24e42bd253144f8dd9220d25443c89f2660911cc348c5484a9034a4e0b4a4e9297525a9087912155449d1d09f5b41cd5f0735441e4535211963184e95107213c5989f276244af2b559)
(k 9 23 0x2965b85b89c92e4948d8428b74844ad3b1475344ac9d8930dc1a5331331cc6712b29a034aaa959536ccb884846346c1159d2b41acab1220a7a428d87318a0d69283589659c4cd590a591643846d4b2dc4941ecad16e21c8d92b49c494ab2cc2144c93327c15a126429751163143d156236958730a99672ea5684e27cb90398a5a4a21436eaa8a696e17cba8654841ec5b2b46288f06927c4ecab06722c52c7d32d3b2a64cc4b85b2561c4229471332561144b14b04293e1571755524a27a5499647455d4713a6286292610e24cad05d0c523a2448554464caba4e23449cc485323a4ecbf9712d60cb2b55115f554b689d91aa68998910ea0d1215250a906f0da27c9898a494cb0874ed3904b0b492120caf82157152d5717b18c2153312b54c0d25088523a2a4cb090996a68a994b494b708505495a32c5ba420441390d0ad4942b4910b72e222c9587a4e43aa360379664381d92622c2d8428a632c3a93218a13e928911721d44e9272ac1525682d1a22e43e8930a92dc06e568a8a362b29393d093116224690c2152298349a2428aa8692ac2e43e8a22841564954b0f210a2ad3d26452c494ab0a924a49c2b4b72569082a5251a44aca5932038ae2429410ab2842daca2e21a567114564751acaf))))))
(br 144
(k 8 32 0x296b0a562445c96915a2143999f2de62ca59632665c424c2b45ba8e1bc3a8d32966acc697d2bc94aaa5b432cb514716163d4f04dc62b025dd553622fc4e8a929e31cb0a7e31ea8849870d6113a31cc698327e5ecbe8910ce25ca89712da62cbc9872c623d8f51428a578752965bca398150415e4758131eba8aaad602bc5485b554514d351c545331775bcb494b26e9594f147624ca9852daab8628ab95aae94d095824c69aae2965f453cd34ac34d9b0de61c5f88f65c4d8998ea18a515a50b08b34ad3710211e48862b12a38cb1792aa56a4a3422f29b86f31a28a495612f64a41729298557456856aa22bac8892ad25d4a694127e9d852d4f26e988df)
(br 95
(k 8 23 0x32ca08132505472a49393f19c2c87315a4741fc5393f17b27e9892b0de2e4911370872b45c8771141a63b88f31429d490ad24e2dc244568c509213d4726e2343987f0de5980a21c465aae3b8672f623c3f93f29e49c9c88d1024582441cc811161fc2447b11a21ca906d1a451c452724742c82e95a49c5b94918a4b83393a1474942649894115a2aa9594b172a48a69961495345254101b32c929274dc1ec4fccb4a428e4895126e2745389295a4342cd3919612551d2718a9d8a39272824a4959370ad4ec6f09284c9a64dc9118a2dd1d2d40d22ca820b71cc8112251c3c8a79a60d234c6d12b4a44596a4ec1a49898a18a2444c8fa2a28e82b4892762644892529c438184990ad26e5a8b71165c85b8e208e5984b91a4980734e53f15a5a854851ca92443791d15a2d43983f11a57d3b11618f4fc4c9960b524d2b14749ca3)
(k 9 25 0x16a504959370ba12c3a8b53143983393a5ac568a3932578494af2446884895205a93f54438b06314688751222b45490a2823062987f252408288a918319c4e87d0852644881515b1d42bc8d1371ec22ca70c72b4264b504b07d14d3f13725640830a578c52ee21c4b91d24ec18fe2cca105048123ac199614719c468d310a32caf8de2561395141415ac69b063f850b5a28acf95e0fe428a0b224a48e96e51c7f2dd2b1a223c4e8cb18e1f4ae9650a94949f892a761cca686392213a3a862a3a1554fcad1371550da525411391fc409911a615a548a111655cb513f10e25d0d2524982346995118a5945056b13f3425dd3b2ae152c795f2c6c18a6a4e67c598508de26e5b89fa564a53115513716ea697928e63cae8b8aae0b0a3a5786705ba6e5aa8a0b52de6c4c3963474989715244744dd4511228e9c9572f2524d32a25049495f1be23a9388e9452764fc3a8ad24e5b4ab95d2fe58cb58812be5d4aa94153cb282bc6b2aa2cc63d4f1270fe4b95b2ae21c2bd450b712655c2cd4534c5fca313a2ca554c89a5146604b09512be548c7a6e1261af32eaba8a2ccd396916a6444fd1d1a22b42aeb096563c28d812a2a38604a4965196be8b917724cb88bba8a4e49889d16e2a5830c2b1ea08814ac4dc3085c8af15a2d5471574ec4dcb707a72460c7f0811ac252c7a620c29c82bcb94744ed9119f0af152518ad0d62c6988772d22c2ab8b29024ec711a12fa594a685aa8e4888e82bd6129a3394f25257c5a83d122a283193b28e13f1ac933441a2a38afa7e53d6b4954b)))))))))
(br 91
(br 104
(br 74
(br 111
(k 5 17 0x15e8f88d0ab4f4ab93f11f49c56896b2a57c2bd4d0fa20c4f891a6e26c2b43489b0fa85945)
(br 105
(k 8 20 0x8da724a415eaaa6e54c52d6f13948caf9430674acb292d0674f44dca19552f228e969292664ac9193d47419d0b15312d1968e9231bc27a3f89986112c2f8930ee1a45a88515f2726048307f21c1a48e93912e3385d4612ca0e4838a527ab7a2e12d2bc48d130be5d4a594922e47413351caf29e9c8232a60d21fd4303590e95853a7a5d8a48a110a4e49985797655ca392325a45c85896a56252898428b495e9ea4e28652c52d272d2554969492b213c50d5f2a611b252839530f6594aca8e25249d2327a55c8591e0b1a8625295a2e1eca495107d44ca58890be4f44f50b15e23c9f)
(br 93
(k 9 29 0x16f1fca89292f63369689f15622e9f9472d620cc388f91d2525ec9594757c57823e3f90e51c9c8af54c58d7303516b2be8f84f306a585794f48c1dc6751f2d458c5bc5255550c96894a9a286b394711f27c2588fa7e2528383489e8790c25cc5585511a12c9fa3e358af296b48919532c64d8a307b11d25612c2a93d12b50c2ac7b04b45c9ca3e5445389b25220e91a6602d90e2bc1296907a2d43ca3e584309512925b42788514e60c948a327a4ac4d8be04b51f4cc54c3d28e25aa295935e0aa8b8792921c8c6ada0d29e81a47b5a450c8b9390be52c658af13c47c21d7b48c5b47f16a21410a1e5172721fca723c41c4f51f27e4e42796d25648c514af44c2c6948610f2624518251655349587f10a2568f93928429c5787b23e48c5a89b0fe20c2f99130652ca4883a722be45d3f11f2da8988fa5628d1b09ca2641ca186932a48c8f91d33e2462ee83889a9a2dab4af60fe5a52b17b23a48c968a10f24ac5358d59450c9b024a9a998899460d62141789b14223c9588f97917cb5023d2350c5187729d27)
(k 9 25 0x2883f92320e9395528a0a21c89390723e8d89391212b0962890723a20c49c811420944494629a8e8a593e25699969664b088fb0623a8d84f2da51414247d1d15628c23a8f8969b88f94d2c2524b28cb28aac832d3744c14b27c9391d26667cb9a3e5b53d13755c18c958892ca4b44f86b27a0b44acc494b14f48c1ac9f12351cba8b5a9a28e8da3e28e3491d11d2465d4ac9651124b49e94d5b40dea389f08da8a9b9232568981428da6e28ca488715610cba86b2b214249d1327a6444489e338a392320c15652d2b12b48cb983f2665848d88da9a29a46d1d28a11b23abb894a469b95312b57c48d1313d20d3f0b29a125a4fc9992729a1440ac8909fa7248c9b9474a4b78722140f44f89e1064a4ac9132ad0706905a5543681b2a21e423c1e46b2464b4aa9070fe318545070fc1b4839510fe4e4872b4af0851134a40fa418725444d83d0822841a4378390f223e4f93d0c628e4388f91e0ce42865aa613e8389392b14227c9e90657841c5aa3a49c3392b12b46c4f87b1369c808a8f8d620e5a833a3626ca187f2b40923894a13e408a311a4b84a47d0d20fa8d88307a13d0b08512e26c338b391349c19c5b0690941b51b0695d517))))
(br 90
(k 9 23 0x18c23e41d2d5e44985128a63cb185b2160e615e2155f0be29c24c690a25154325a4c4929232722bc5c53720e4f88b89f23e6348d8c60c64dcc195528a214538450a724d51049a6e29c890b28d927206950c9cac649d592a2224b391b20eba8f22f24b850c49c8ba46296154692624949991b1372c65c56d0f62b2858f24d84749293947c4d9454a42bc3e89b2ac13941c3906334c9285b2c64a4ab92b2165289c8d911249430ed69021fc0488f9422145c457c9892d4ac9284f09c83947c9f04e094a369ca0e236594ac896256938858ce2ec5103fa3e49c2995321620c47cbb0fc2040fc8910a5284987715312e4fc958a52244190b09e2ecab11b2560fc94a8a24e4d9468d87b2244f8e60d4248a108a0fe409590a62b24b84091f2eca28d68832ac2362ec3d8af1fca389f2148581247d08128c5088f15a2144495707f13e23c508852a22251f18f2ac1265189f0591743488f94251c5684a2ae57d592165154b0a38ab2722ec9994631c4f0af0ba0d640aea26e4d8408b389b14b23626c418e60dc1f44b11f4341cd2511f42c0fa1ccd949c5594610a2f81c95e0a21284d1071a45688245d4d1071454e459463296544272a295646c514aba5649c4acafb1e5e48f8c79454a42e88f8831294e5252160fe1066054707728a9c9532fe13c1eca329616b2bc3e95f12e10a348b4a4e0fea58d61261cccb08342c29e49d3912c4fc9393726220cab0850851a42e936a689c96927e48c3d8a110a45c52c4b03d94d5ac4d11726c5952b17542c51ca293924652c959372169493e142204ba9a11b21b43c9592a24e4ad05f15f30eb294b2465cc9593f0695145b5270a12b4514d914d47c5e50d14622e284928f21751a44d92b24e49410a348fe17c8691f146448ab2ed13)
(br 82
(br 108
(k 8 20 0x15710623e559294aca329e31c46d3707a18c10631a0e25610651ace0fe28c27869216ac8408a583f1ac4293e0d6474958ab1469e88d94b51c0d283a461061069e9371855151311323a4ac1648d88320e25a94946b881652324e4c49e97518e0b28f9372c244ca38852ae42c8704f8aba56226659b14f48e88e90e41c8da2e2be9296328e14cc397123a2ac2c82511a4dd4b0850a198e22650ca794726e4b8d2256a5889a4e2bd3d0620852855d00d64ad171a44191d4f4168ab3124a4c09512ba5244908520e55c8d90b27eaa83f88521cad)
(k 9 22 0x23a10e8988f8ab88f84c45921d2b52c52d0709ba9625c1e8ab13c10eaea2657889863ad21cc9f0c707650c1e8ab2aa23c2d94b2b42b4a290d156494958620a144c5514545c44c57861c4754531c9724a52c5585798347c08fabe50d6b29e4dc2d98e13c258ab1fc4752707f42c2de43a569e850c6b06595a439072ea5543194711210e92ab228a12e4a443a561fc8381ad3d25241cad13e4288388717307d55d1312748c57d5915f4f42d83120c1ec47411d20e438b2308312bc8d89b12e2044689f15720c4a43f90a50cac84f8aa42ca305912d45c515070b64dc2a8c71171fc10e2c84a52412d1d2b223a2bd3d06b0aa16c4e47f2164184b86220e20c8b91d0cb1ac6dd2323642c53ca89432de4f4a48af0d628aac9572969585786111e475271cc2ae418a285921c4ac3f89e0d6a386916514b20d070b62269390a2264f4949370f645c9e8b914e429471422bc9babe0faa785b18e1063f8898c22044a48b912296478a5a3a1e8968439131644190b28c18c65899a2e42c9f34c27a6388b89e98e3083107f1240d91b07f6744a43094610eac8638af14b41c8f9230fc4a40fd3d22e22e278d214631c9581f95e4948b95906b13632c2585928e0f4519391a62bd3d0c2c188592323e41c8b88733a428184af08534c47c3d24a5657108f15e1684f4a59a61c43092b0c71cc9389b19650c9191b18c0fe2494b1a64f4b88d293d2141e8428af4945686144c5d))
(br 178
(k 8 38 0xb241c0293911e4fc4e49395e08a8f8df0510c65d90e4a44499127a5648585924652cb998509a364338e608a0a82113609ca262889b15f49ca592314614d2bd1f1bec485d12b1be5c83f8d324642c0e8971b237c109871364f951214139251171c4088530a304186728c890c645c4d897145284214212723689c85790a42c6f92723e1cc790971462481be2e48522e10e838fe1241092304e14c3caaa10e2e42d10722e47c939752b24f46c8bb2aa4e4ab06d0774943902ec4f9511be1b42d8710d629c3188f12625c852b20bc4398d0be3f8270ce4743e8830a61243c8890ba40869)
(br 186
(k 9 40 0x8708fa7a23e26658ca98d251d3d24a6c94b21646cac92729241cae93925a2bc2690a17650810a5d8c71be2bd3d2ba4743f892ab24e4968f256842b3a10a5348b9590f422e10a8f92d1a61b46c90b14631d3d04e4748107910e0884ad2520e61c6f90b07a0140a98333a1341a97929a45c5d0df216c685845993128e56410a4a1645084a09291d1fd3d2e434c2345ca3e41d51031a3e31c6f90b20e2985c9175c44cc4b8d329622e959591466342b245d1f12e4e44d94b2560692568f94b2ec408af2b4284df12d2668394d047cbb2565853d15e34c519492b24349c92520e4b42e90a67445ca6a165c48d861c5520e2049caa211f4f4b955410a474b90174871364948d94b0c60f43f8215544090b226654388b312e2145518452c61c872b2054b89952165348b8210d244c4948d2241723643c86112e5c46f94d23445c8551408d3649c8af12628d1f1be5442b50b0469b28388ea4e15abc8610ad1c440945055224b894d22e1c80d947d3d2b2aa8a129618444844a0e44c3888127249c11a8f8d314641c4485d9be9294d1362bcab)
(br 68
(k 8 24 0x12528a04aa588a494be91f29a544b690d44c3e98515525253428c85174174590854e48e89f05d2ec1810944294513e5c91d22e4e5c91451e4215910b09422523f850b664e41e85d9561e41fc850d25142851322e474550b088528e48c8eaaa1551fcb911b514ce822a9a28a8b97108d44c34ace0c0a4a214509466744ac4f8429422047f0d229aa28af8f217255851c9c87f1762e85921c8e82a91ad282a8a111a5149b92722e6143c8876545f41f4578591144686c8c62ac1684284221c4086908517559)
(br 92
(k 7 20 0x3b828d1f37c29cd306a2aa0729291d29a9683e89a24c29c6f82128e0ba5194508a26c6449715a428408ad11f1dd134f44991f246474128492aa184518958ba0d4108511362ac1689f0725781e96322e5c428842a520e426887092184a28428fa47585)
(br 81
(k 6 20 0x37a0e2ec8e93927a4ac859271be47c4dd5f534852349c92730a1642b8af0ce4742bc4507314d4a50d0df1ec4984ac85216474369023f89485a0fa558948ba23e214958df24e17487)
(k 9 37 0x1f8d26749c8df12e1fd5515e24a0971fc5343065da7a29c8d93329634894aae0d2278a121411721c6931c2ec110452166f84284a0438aa23c279394f4a591b24e24c3f8af174ad01764b88b8ab90e37c9b91b21648c938d22ae478a713e26c851421745784284a0971ac37c9313e2842e89eb0e0d2558388862364d8250852ec1acaf2daa595a6c8228ad2c69e9332924940e99d0821c44d97104242856a5a574c692900a054188490aa26821c3888a2ec5389f11e31c5789b54424a23c2695137a19cae8df15e364ad0b44f4418721710d22ac5383906444521c974942a91709b0571a4c70690ba248439be0d65082d1b421c2a8a227a18e10e348d915e6745d0da30810e1a4579274f4d084d1746c80e645c4283491f2ec18c5d2a2aa9272361c931cae94b27e4e49893725641c8d92725a1b4a892e2a8251be2bc30e26c1e80513e0fc9589eb066c89715927a2cc9f92b23642c5790a635250c18871548d88f22e544578fe674ad08723a6743f8af32a229710a23c82eca989e95a24c5389713e26c8504e06388561d551740aa2e8ee2b2ce86f8a627a928ab09ea4a368612040d22ec23c5d89b284598af9b211e3585090a1426f83488a10e538ab1262bc92aaa1a89e81769195a1dc21cc195747c41ca491727a1a62eca116624c4f90a1b28d89e9be0872149709717c28421c851141b2568df26c47c6989b31a41c1c9490621843694d23637c499510f22e9255541e456455d1729214445c5d90b0da48c3090eaa89333a534b898e46825c0d61ec318d224c1fcaf2141a46d06913c1683906b17447c490692ac1c4250f224a2a83513e4c4ce85798e26cb38a12b4ae8810c72349596d21a34d1302e88d1020d43484288aaa9131f408a26e9ca2616f45c9194f28e4fd2b2862c20a22bc9990a23463ab21172154d08d12919626c8690a28e6c88321c4dd1b296083176428792720d453a0e0351762a8d237d45)))))))))
(br 105
(br 92
(k 8 31 0x5f93d45c44c3d87730a54c9997555c5292529616c8d8c715e21693831d372920e29292946caf2ea1ec9e86f28610a8b92d0aa5bc46d4b06f57c938a491761c525230932fc45c9192714c5290b12537d471562aa2be12e9b94f0a52fc62cbb91b2a6b798109351c9094b55cba92713749445c5fa8628e48cca8632e24dcaf92915e6fa562f615e8da0e1255245788393d52c2852117e48c96a3a14323a9e88ea9644c2154714b0c449d6312d6046388da0e10aa8895a8a20c514578c74c457c490a290a4c45486718e518419be2fc9297128222e11d1bc44c7f2144188395e15e338990ba1065482e98e2fc7105484a288284af12615642827a2e27a378b594630ea5849a0e27a8e8df0772fc4509ea2e474c092d2864cc9182ca160c4898451465c4a88bf28231c92aaab28e5)
(br 90
(br 87
(k 6 16 0x968a591b0b6a380672848925254496a6e2266389ba9a20e41a7227228e89a4e131544ab26ea09712be4846c9290965948692d10649498a5623625283a3a12148c9f)
(br 52
(k 8 24 0x2961089f12618c1a86b22652c728bb204929390a7214484ab13214b27c42841a4e102448bb0c4224550851022ac4c86b11252824c671761644289f1ca4a8988a5a6e204898392422ec938ab09c94e4944c86b1562148908152441024c354c44f84f12a252408412a40e424ca91342543f94f362674ac97502ed5353c1cc771741a8992960fe53c9593123644d391076344a43196d34a3948691d216265a1094a0ebc81fca5a525149091d2b29b85b4969075957f09527252cac9373425e56f1132720963595322442d27284254254670d622e494bf09917e1e86d10a27c514790891640944494b10a5d97908931c2852115214f28427ca392a5149694b24a1e4908854a45b5071ca13451)
(k 9 32 0x1cc815844184924a5342e8991564b44986d10a1dc0191e47f094942a58d629642c8f1292c257ca2927302534869251568984787f0be1885342e9423e8564811561328988210752c728b094d24a51cc8a26288a312a14b24e54c7293312736485a9e2eca391326e4ac929a12fe28c4a8ab4842649088994a28c4a8de0fab8841c9b86f1ac2728b98f2564dc93a264b41fca31261134a49392326e2269594321a17cac94b0b65249689353c3645d8ab146225210e55bc4aa820820e61742784488f0b65286d2843c89a14a48c958a30f226445c81242434a58a591312a2568ba6e09b8e562491942524a385f1063649688f0ee2644d09931c9293e13e272534909651f44ac4f93945c3c83e95222e41896a4e294478951325f8204559b218c8691b2265141889514d5845482506322426e39a521144a450850a262541c8ba226c885585fa529085d9211441123eae20891f5255e424c519712be07314490a8a0c68e965041912a68ab09f11d1f46d07725442c958ab12a49c8508a2261449914a1061cc41c93a3a2ec9589f12110b27d370bb2564dc890ab5e4728114d943481052a4e4dca2933272a4aa20e60ee70493a2624c5389394653c908498992fc57ca795328e28d37044d2b45ca595129a19c9c88f14a28c4194f18e2a4408e524e3e89495617e53c4b5271ca088af94d29642c44d370a51144c96f13531)))
(br 82
(br 80
(k 9 36 0x6e16c4694b21644c558250308712ed1706a52c3187d25621c53d23254468311122cc18c8121644c4c8fe0550d618c7f25c2ec2c9b214e2364ac898fe9b81fc4f4128b21a43e88907e25c4c88d53c308e613d474c718955c27a3c89509ca2e55c6c8fe31ca590b2464f82ae27c790b646d391761cc4385d20c1541cc52d1b33e20e918310d25744b90b2263644083197655c448fe2722c81ac6320c0f29c98e166108438ba2161fc5d92b296196898c72464f84a8891021a4418792643d11712e50c9186c92322618c8d92b21627c3589e31c4ca8e3941063f8cb12b53c9990d11244c9698307f5ac9497729648c2ec72a0e0fe4cc43913256af90b11d46c3955728e20e45c204318e51fc4485d0d927c1023f889117364a5a560f28591b09f44c53d470f40d65ed1d25613d45c4b30213eb398304f1648591b08752c89a6e1451742519d27257496889252434c39232961968987291314e4a42ca0e5a4ab94764421cb991333e4b4b583faae69ca390b2de52c8d84fa6e9890a09e9292364e43d0370e62ca0e20c8991e11e23a8d93916731c7290b2ae20c5da4e06ca0ea582ca3657cab94f13949c1d81fc6320c1655911d2524a894a7a25628e41a2627a1849497623a6389b93e5784a4b787d2922ac4a92342cdf)
(k 9 29 0x630af1c41e425a9386597e3887f20c22e41a1608b8e241ac61122785792a15e9b8b312515d0cb45c42d2d11751c928e24f88589ea2e6382bc8d48c6f846caf41c27c95aaa0a2ace4b42797b25654c1ad470de28a4b4a09590de54d0d03c8de8b86593e22eb48468b608732c57a621fc712923646f8a72ec1e82b80ae3c95e45c5d8e22722184a47945c9b8432f26445450d1c4aa9960f29293d14e0e4269812925041e8551253641c46925a224591ca33a10a869372f250c8b8b311e2fc7285509a1a46592d474107266a19b221448ccb08e90e25493a2e0bb112838cb12aa890b0cb44c4744a8cb46c30283a5a19698849d591175d4a591314f4342147f1b24f496a5655c5183486f1311e48986b28e1c44c8a307a4184a51d1b21528d9312ae42c898cb23c20c4b48ea4e2345197e07a6385846ca3a9b89486937c22eab87b19652c5249894742c898df27c7290215e1e441c9e94322e1f51d1022969685191244c2bd5721625a5f80be2fc579961e45913d474102ab912296999250af28d2b11d2266388e92b49c6f85751b2462fc478df18e15e83847a3a45c8587b102a382c84f0f22048508d11e504898951122046912d2a444c494a08b231c4790707a6c82f9692622142d84a8fe27a1fc448de13353d130892bc928224d949c224710ab2a46f97639461))
(br 114
(k 0 0 0x0)
(br 80
(br 79
(k 7 19 0x368a6aba2612e4a8d90551e40d8a713228a2864aca7a7a4284a86e2521e54711308d10225c892864c49691d30a3e894889a166382249e90b1745546586912a89ab215544c99a9627a6f852c548d25d46c93d0e637d2104490b45caca564f4c39491025fc9892d26648d4f28e254a582d06e31c34aca123214af)
(k 9 32 0x1fc1fc5d8770d4558590c2468450424e42ec5d0474af226574d92aa1ecb188925657c419390fe10641cbc8b328e13c8e8fa2ec41c1f4af2a411a5788327a1fc95822a2e2ec8e9611342ec1447f1cc1fd2951410239b2a04ad552262791a0ee5d8c72ae20ca3aea05d0a61344193928aa78350fa2bc3c8d210e1062ec1093905d5142d8cb1562a82a8b2226ab8af21647823c550fe1c441caf13228a3e8da1a151c20d171394ac8e8bb59493853d4d19654ca4b1a0ec2a879184a290d2860ba9486710758c4c8872ae4dc49c5648995e2648692d2be48c438918ce9c849c5da0e2724b49e95f2bca49571964344c87f2c64189b947146564ba9270cb4f44f56f2668e8938ab8812966055528a474b79472869588e8b1a4ebc8282aaa5260c5191329655c555372de26ea3883aea5b4959491334744757928a4351b1071134a49192b28e24e1e4250feb282aaa691d0ba309451f409e33a160f208a23421d1d2f22643c86d1fc19ca91062ec1e56545c950448953062ecaf9791541553d2921cc8692915e5949b9be06d1560ce6849894525a5649ea6e0fe2883b8ba23446ca312912caf21658c1c51709c894a4646c98a6e204b19792ca3649394721c272554871b21349488d1022a89684395515e9c84e51751421c8d2ea5944087928e49c2e82ac8714e1541fc7d13d4f0144898fe5942e8b21e410812d2b53c3e8a28ce26e52c6d07f42c938e615927ad09292be53c1f9c10896442785d2661c50707f23c14f13c47a0e51c3e9690ce20e9384b2560c21f5170af4cc5183e88393d2b24383b15e26e518fe1b21fcd092946d1d0115072bc1fc7d07645c1b23e87a0e6b183e8aa24e9587b216418938632a64f49894323651caf94f07636441d132562268b81b14e16c478552ec21c3992337c85))
(k 9 28 0x49c8983705f8fa2595122e1cc2158f1515fc27c8babe1265454f0855542146113d0d44dc4f8fe26e12caf11721c47817e8ba62418a5a8223627c6598e2e28e92b4347727a53c98aae50c268166ab97e928aba6e17e4b5390bf1254acb199610e0c48508324c4b45f92713c106468931ccb7844c832bc28e48c9ea564b432c95a2e28ea193909192a2d87054746c4f439a160af07951c9511a655271291320da4397e2c2484989234941b8a319c0bf32c610419964b89ba4a4c45183391a2141068b9262a8154929066385551b23c25242c3daae24ca581f4554844a4929960faa8842aca11e9e844c852bc5193e12a4cc44c9095e5d95237c1140e21849e85d88a5c45591e2344f55113228c539410aa1762520c21dd332a64349392325a4dc52d3d2bc3e92a29e49827893296b185d94524e60c919172a6094638551264f451a720832365649692327a44c9b86d0ba4944c95e65863abe548928961645c51d41c1f44184297619c2bc9f0712fc1f517121154a98a30730faa083e8c209624c9507d264121494a90e2524578952340d64ac2550d11a1dc1acbf2a419d430671f4478235452ec2c90e0be0952a49287d137094af0bb13e2654f05da0e26437a8e1325f8838aa0ba1524698e2ae27c4182109e4b4b28cb45c6f8855542146922413e1123e8c711e20c8384786a11e5daaa1064999d156594214451322542c91d0498bb2ca5491d21c81))))))
(br 99
(br 162
(k 9 33 0xce9b8e2899232b237d4720e18a5d8cb2de5944dd8312350c2edb12aa1b24f83151314a50c4fa5231e20e94ace5243069bb4214726e4f9291be858948ab91b44c919591292ec4396f1be5d5511ca14326e3948689b91349451d1b1c4d08b52929c81c46c8c55c4a197532a27eac8534d918caf95307b4a4d095115948c4c9494cc14683a5a24614d27227d131c4ab95f19d5642e2ac88750c53d6521a52496a2e21a4e48b94f25242c45ca98a7a462469f88b8d631e4e53316b51c3649c9331768d89b92342d131531134cccd9832ee55caf95910e42d670a34b54116128e45d3d033a8e2262bc4794927e26c858cb30e50c9c93e54c28e26d1320c2d4a197621cb78899254ccaf88ba5a286a7851a3613e6f8a3a46395310af4742a42bc9189b25a5545a90625c6c84d8e65bc234154a927c11a4f94d2e62a50b11715d46cb798f21628e2d8498f60948ba2aa5a25a4d97211a23648cd596f2bc8393a1b22d51d1ca15212e6c89d2ec02e9128b98a6e4c185515e20c4f97d1632a49e834b2a394174450d94a45c52529a0d226c578e510e3890b32d21089a2e09f22eab97332ca3851d8314720c8ba36146af89888354c4d84dcba91b10e4e49896345ca6a862c69680bb50c57a42118992d657c438832364e523131117146336899765a49b8899212624f862aaa28e2292d0899764c49b9492ca57cab88728e918989174e448c45d132ce41ada3948e933051d1b19c45cbb2b21769092d0bb4cc4f49f13d47426e8da462fe57c9996f2ce53c518a7a7aa189e9212465cc9488ba264ccb39632366583389f55c7289e15927a44c9f29a4a48d8a310e8585193117648432c45d391632aea38a39832528da2616a5ac2a8d925a48c9f11b22e5fcb7aea2f64fd6711b57c26e5349f42c72a822166f89e8919632264e4a98a1a6647517106226b58a09214a44c8a0a3609e518e541ca1)
(br 114
(k 0 0 0x0)
(br 98
(br 184
(k 7 20 0xba82e846aba1dc5782e49f55d2115d48c5856515759c0fe5d86a09f216aba2652450c28c9f264264908872922d4cb1130cb484831833222a6989432da584baa721234e446841c79554349495652107e44c3b8932664fc9b94915e2266589b15941c55d2909e10e85889a46265250448e22944692313e15950ca0913196524999761a45a8449b228e4c9314341841e8791b247d1d)
(k 9 32 0x4b9330c248d3924e1769887b13242ca19490bb175604438e48e62ea4f929099594938ab836a824c4529490a168444d81089594248359532d42849d0e29c8b591b24e868a088f9332461dd3924e4f424851564690504b594242c69139564c08516c451ca99432be48c938aaaeaa888997b21651ca19232de58cb4b1209ca464cc9bab2b085d841a52518919594942523e8af10e9084fd132425a4cd95f15548c9388f8f642c4caba117155485b324628c4391b24a2651d0a389bace8d8a1ab210e07a5da4642c4184393931258c3881b4871743ca3e1768384395523e20d651061cc9393323e4a43896516a42c5d88d0fa3644ea822da9085b5911e4d89a1051d412166555560442c9944c50451ca12b22d44c8505131a50d0a12422641f53929257c9f1472be4fc9995932a47c8396b11b45c3d87d1591a4948250872e44689916a8e95114626626658d212925ec86845ca12a218c5ca262aa918991172b2438a309f25248d0b14c5cd2567426e2d69495924a898ab8af88332d1f083236919070a147425241a4209908a4742e88f32c9084614a46d1711349c2d44e44e8b22782c8671ec2b24f4898710a147ca5089484658448ee10e174730a2142348831130f24784496a5d89c87b286226839250ba47c3e8890a132c8e92305d11a9089927c7f0a13065049985109ea7e28212c9f95f28e604d99494ccab86589b48432d5d306316ba8abac68b89face20e55cae845cbb1e4579810a254499883a42948ae88b90e485230bb0bb51c4f95513d4ccb194f26e4a4b3a6210e45d0d15f4944a451c872be60d1b0bb09c97658d1723612ea38508af10e418a3aae26292a2613e57c8d94611727a1cc9f42d87))
(br 146
(k 8 20 0x2ae13ab5aae2b4528b50c649c5d8c090eac90708732c4d80e2b890e69c9f93310b534839290ad644318996642bea38812168d9311711392c25dd571574c491843976624948b0a0e11b55c21cbb51c1bcc49471761184f24e26c51d0b44c0f21b2438b5302ac8f60611372a45a8d913a8f84f15e16b47cc394329e37c9baae10627c5109d6542aeb5a262a6938899360bb65c9393f41c55d770872ea5350b48411ea695710e2cca192723e51c4850b13257d3d)
(br 184
(k 7 23 0x2ec0c432cbb44c11a1e43d9762643b8af28c2ec4d8cb0f64f86559d2f2584c290d5644c4ad167474a529a1834a49893f28e55d132943d9410b6364b69551265248e94d2368b8aa88f8d20eea697904f2a42a4a6a5a4c44ea4206285858521104246164711132ec5c94925a21c2ec3129a14aaa83521619c4191d5941129090b236624b090d26226451)
(br 90
(k 9 31 0x8926e274ab95125c4e88f1361f4ac95111205d32d531261364f8aa8f22bcab86328e06b2b4ba9412a229a18c3b91b1762e8948e62bd1f14748c48c4f083aaa654c49234dc2a68fa4e1425348d9772662bcb792728e18c91a3a29a49d0b0b78d22a43f88f0a9a524084d8be0e454c7d0bb1e44b5a12d212c1765093a49c096b599b2ae32c858e68ba4209a14a4495157c13e2244d87d16d15224c4f8d22bd212924e45113231e2525b45fcbd9534e48d94251c2c2bdb4a18d4e5892f22821f55102e9474a4810a396b4a55709912945ca3a160895044e42825856b33a359422641883590207f2a51b0a98d607cc485f0fa27ca885d25c2728b89e28e9380d63f8772b251c4cc4f2844e89f11e2a40d84b0be0c4289512ec1cc1cd290a21dca887d12627d0b0419392844f936a6854c54d172369c9332da264408732163c8938449272aa4fcb0906282ba8449554cc9b83934229aa897911f27447c418fa2bd2144c0a12a5552c60ee5d8972721f427c5128e23e938cf89e176bc881091acea88a693f54c1f49d19548496a621170a0a7246c11957216898810ba5248e8daa42aa89c84c889a2e4496132a524989a10bab6844abe0e444c4daa220827c09a3ba7245cac97916b4a46584daa248c9892744c3d8449764750d)
(br 82
(k 9 26 0x3e88715245d3928242c4f93d02990e0e61e49495a4f44f90208716d1f1124084b1722641349f1b223c6051d2365843e87715e3f827c1ac814f404889272264c08d208d8aa3f806f1c47f0ee21c4094704235a7a4749c8ad09618c3591b1fc8e87d1324e40c61fd3d1a460c450b23c84f52d1be4e4999270ad10e8f91b5d40e221c8d92321a2ab322b209f1fca3a7a1f44c835272a084b41a53d2723c89f19650427c890fa47455d1b0532643d0c48d9292234b59332161c559236664a0869674a10ad059a2e0bb45c7f136056858af90e2653d11f6cc9b91b0bb48ccea621b20fe5090b0714b43109e9761764f47f16760c47db32ae26424646ca981104e54498917176438b242c4f48e89b21655d4718456427d3d09f0a0a7a224b392311a49c9c95a4745d85d8c246ca114113e3f84f4bb15aa88968622e86582ca3615d32c508611029493d05793e3f9591570a932d1713124e4dc94a161b24d89f90723e5d848cad21c2b4a992727e4c4555172ca48c8693d21651c5487f0f226c9944c6cc858bb28c4749693707b1432ec1e43988145c2851d03f8b345d334f4a888ba820f24c846a4616f45c5d89b2c62bc6f94f2ce0fe9b90e24621d0d03c93338e8ba621324c423d1728e1764d92944c53c549472ea50c6f91729257d1b07f1be5bc4f95905613c8da1620e46c8589928d87)
(k 9 31 0x17521622e4a44187726ca484faae1368d843b121761fc6cac21ec1be474949131fc338b312625c4d8d61062087909211a16b1ac919132360cb45c4f2160ac3394206f08a3647309e46c41142898d923a46c919812924b43d85f10e5d844aa214227a8b87b2ae4b48da622be6f84393606e54843821c8928e16c4d96b484a890b08d1046c88b97612122642ca11961ecab92d4f46f813c692a4a4b0e1361ac0dc830f64c4188d908427a5f4a10fe55cc091d23e52425d2d0a16346c8892a237c792b401a2a4bb106474610ad01b8f21368982d0691cc8e94236837c7f1f409f0a43787725a524308fe5c84a41cc44c8706b23c418250ee5083104fac249853d2122432cbb1b241c690820ce4085f0c213e3e8568fe15a5c8a615a32c3b87d2c226cc893d12652408722622e9e89e42c8f96d07f0e69095a5089087d2921154105d887284348df3640c47b56427c298bb28c1cca388717628ca88b90f20843e84914409e2ae13c690692ec13c8704f1cc3787d05d8d228c3187d10e096c38932d648c2ec6b04b42c418a6508d99be0872b44089484f83497627825aae1120a64fb0646ca10be1f4338298820d21895214409e5d88323a55c8f94918409e09f13c8910e2f2ab8792ce44c10e34b1a50844952c08948ad54414cb906104d95a1f430889172909590a228c468f60530d227ca106920c3d88f97610e1f8508620732849306946c28837c9f11f2ec49902050976348c228e3b8c097210e48d4911f545410bb1fc5d04788910e20c378d21ecc09490a60442b445c398890360fc318830a609e4a48990e46c6f9422e81b89a1121885f0949423e817587104174511290aba361ac3d90b484a48b3102308252c696102216c3787b30ea688708208430eba91330a6045cc188508d2564c0b1a087284611743e94950444c569b210b0cb0872244502a1f43395d0f214cba8df2848e8410c22042e8fe13e2048d8832e43d))))))))
(br 101
(br 131
(k 9 31 0x4a81c8451fc1145f0732b420c1331a489504899512d24b90d0ba208549321e42d83f90212e15a20c991cc44c512d42042b44b9529284a9451291061641a41f2661ec399692d48d8a72844fc4b8a11294dc8f92d24657c46d171328e850454ca116428879314242418a5913056a7e1f48b91b246908a5a72144b50f615222e4ba66214551810fa2642883fa724743c8950b62582b47312e4d84a88996a5285288527c4389e820ca0a3eaa9392e64344393731e5dc6ad132364949485454b11b504628b51424dd2312d5bc48ca984605910e9c8a913c66cac8962962d49f8a524a5e4a49772aa44c5093926e4b42d4a0a4646c4f5292b45ac4a48f94b27aa98770a527c5058f071132d2855af6282118a998a2a291a66038872a591b2ee4f450a3a5784a4afa7e27e9e9872f62a6565332465bc5042d43952c3088f8e613c4391713f46c898b887f15e2944c84293329a348711214f45ad251251212d4412a20daa095a07d26ea5850a5a2969091b24a13f54d290a5b329e89f94e1ed1d364728a692d2a253c4b49527a0c6a08a0a72514869733062c292892a361e45ec8715f4a452c57d1f5dc57c9ea2636e5043f89f167254898b525253d2312d23e2846292514d5149e88f9235048991b31e21d211411674a4bda662364fc4fd3316f48c8fa2e12a1123b8509021ac3d88305e1fc1fc850be10a53ca90c527c46c99913246114b695d1364fcb28d918d2ba6295e136438e5144bb)
(br 139
(k 9 29 0xf29995709766c5157f0bf15ab884f0ba48428a4c93306146c3d81f8bf28229c4c8892b42e84289eaa84b92a12e26e2551b0974c420c46c89484b501cc5a4b511254c972b5131b30998734f4408612d24b8c512146c6713303914e8da3a0ab92e4ccad10219c2a646cad4843c88d9423148995d14a6c8a289b96a2a49983f0a717e1dc418de0378e6afa7a2aebf8b48ce2665651f2de10619c954ac10c2648512a2d25293e12146c4b93623ca78ad14e1cc692ca1242a4510b21346c8610ee18c2548311215a4088993107309753c259390c69f88f2d408f2d4590b5204309792ca1c44187727a3784795f0af8d25099f10627a538ad24625c25cb788319b5ec2595f25a46d4f0b51bc448ba11223c388810731025093614e1bc8501e521266504478691422149b2561ec4cc4b0e21648989731420c9f8970de48c9988f09744c2265a4690c614c429390f6508c50968f84488110a0a6548d927c2bea19612522869896b13d4ac67d1f095af6b384089548c4f44b07304b4f5330d62661ec57d7b23e898388a2892504448a91130c44f4811b24f91b294bb0bd91b27a5349c87d10aa784b2be1cc33987106057d1b2721a529c7964ca523a6bc9195922620c4d9210ce2ac4a8971bc27a5285d91f21416c952721b24b95a17c36852aae264478a117e438e5)
(br 93
(k 8 26 0x2d607b1042b481272184988710a2106548d21122f9251ca2622548509531459c4b025952494728850de25c6c8b523c25c988aa12a2241d85692e364870484a69521543884b254af83d902102b48e524a314378d90be2d4630891524f83c84290e2562d8409b248c50531131094184371122a4224b51534cca509510a1e41e44188518c728a58fe2b42e98d23a524ba93d0b52a4988555343c91b15e48c5b55f096252958c51ca348a18b5294a108103b27e548590f62be5c48da5618c18431912102438e68f983)
(br 114
(k 0 0 0x0)
(br 143
(k 9 30 0x25c25c1fc4a8bf262ab8550955b4319410f64181493309525d2b07312eba88586146c2ae1cc710c22568d94a02d0c64cc3f8951323495a2624e4bc93d2ca174448a51292b5250284694f44293e1524acaa8990410a90a2448991529e92934a5a436885242434b89952ca48c968e22362b479292272c892a1529885907127214d1148684f44511295895a424282d1911390870f29590ab2895899134164aa86a10a3e8308d22aa2e8958831b425cdaa821314ac348a0aaa2245596d5d4569420958ad55c3786e0b38b248c612b20ec5b09587116434892142418898622d21e4630832a4a506712e2aa448868c4aaa0c63c92910a5084a83d11e1fc368ae9125249b8675c499895a62272554998962ea44c90a36628aba4a0a1254b48a5282224998a0932152a68564a1314485252464f95e0aa20c5291b2042b41564b88f041264ac8a0a262544fc792a2a98548590d42aa90a5646c39895ad213f0a92b2a995a214b290d2561e49991b0970e6b488d92a4b43e942106528958a59292b41d8732620a14ac630da256558094ad264af05791b284998971332241fca915633844ca14e4284a997f14411b24c4a86a1ec508ab11e2945485b2fe2244ac97204b50af2564f45f8a99022564287b4742845a82fcb51421541a8611641fcc50971cc2584194a14a4a45fa560b28d85087f0f63183695d2e258c3084b27a1f4628a510a4ac9908514a4789e8760e20ba50a3a14a6cc44ca10d212e559251130e65a90217f15e495212264f4318c52b247443923102338429210f2154528bf27cd9)
(k 9 35 0xa946c9c92309e0f4319210e22044988f1561326c846cb19552a4449691263647d04c9254ad130aa2364a81528586d1b2419392264b8898e62aa18c5595d25a49460d5f226364918712b446c4c94a27257cbf97b504a2979554a4833a7a236a695d26225c96929242494a18acad65bc314b5a162be22685aae2165289b24654c438aa853d8948c988b5a424948d95d25a5349e89914a57ca995e09c8d5a9a155832b23644b96930a4cca993d44c90899ad615e9495d04395e46d2309195e4a8318d92949692507f2ae26c5292527a2828da165682bd4d03195e1cca78bf2ee50ca496f2f24f49995a4b4a295924a60d4b0a08afa364c490887252aa844cb5aaa59cb794f2a69989fa8a5749692558d370ad0214e4398a50c227e2bca89211392b4ae8d92864c49492525a5344c897056b3a12955c64cc097f4cc2d53955453531129574bca262424e495a3612a2662725acaf2a6256af8a68ce1ec49a262bec089591346c4cc8d87b2ae54c970514844e55d0ad42c15eab90e2aa4ac6c89729250c9994529ab792d59c2aa55c8da2654c9695d24ab189495d1790eeb592d24a60d4b01855f46c2d497216514528872ba4b4bf4dc254529062c85ac9189186b262528528ee27a6295e2664c54d0964b4928bda161366c96315f2fc9f0cd94d4dc4c939252594a89911265d40c2204b08bf4dc9988729e594a8a46246a58bb8e64f51d))))))
(br 108
(br 98
(k 9 26 0x15f5ad5725d17136554a590b1471134ac9b94f11e67451d430734352712b4dc8693d0f62ac528bf0ee4c49988755ca394616351ca09372621a499834a7a16b27c7f08349c2d8439562b21a4b48a098350ca59274ac292aba1a8f84acb192128a554a593755c998a358412b2aa214359462168b8fa4cc3187f03ea16265130b62ac3489b24e9f8a38c499d2925c49f9214ac3593710e514b09552bc0ce2585908321c1c49f0d226c21c98a161565784b97e585750aa91355c5f88fa96594ae9752c221c8b9470b649d2308714928623ea5893a8e988af2fe13e51c34aaa2529f8578c64cc5545910b4dc49d6110b13c4852b13148d251ca1425149492126253c4789b2ce52c4852514348c519270528a29421a43583927e59cc193350c8b8b223e3b84f2825848997613350c5d8a8a4e01ca2e2eca58892a2a1ad6604b68b514a0f65089925611a2649e9692aa6a4a49c13222acd89a130213e508a50722bc34a3e8e8af9372c21a49898323e48c8586d28228252c2653721648c2788fa7eaa88e96623a4acb292318c4ac9fa1a1670f4a892529650446921146a385251d45c296a39175145548e82ca8e14a8b9768d88d81848514b6244f07214646d9d2d609e18c284771469096d24a26457c48431a9648c4a47f0a34fc8b83d93f14a4b93e145485410732364d8a89412c210e939331611e448d8306349426c50c8716a2344fae244c518438af48418c27d21226504518774a41dc508388af27c349411362889f93304690a2d49993f28e949170725043485094a494592ec1ac274af22e1f4348da39507)
(br 85
(k 7 35 0x4492ea6a4220c9e88f0aa294bb1a453c4f02121c288610e223421ca69021172ec288710c219ca78815ac18c5287111a5556114611f2ec9084f2c24ad250ad44c49c771172849b8af2ae2cc368569be42c1a49d09d2647289b)
(k 9 28 0x1f41fd272d4368df12e0f4a88710c21474c45aa4a4c88f1251be538348791cc25c4f0672cc2d45994614d0a26247d2ea2c800e87d20c970a61dc47a4e29c1f4a32d41a4450b528e8d82d4970d2aa87f2040e24342291725a4f4b89512824c4a2a5624a28e3394b31657c512424e89084e96a5d4aa8b32fa174a688f0ce2a85c442c9713245ca393f29e17c2596a2243892304a4f812e264bb96a4ac2f90248c2a9a1322514909172e28e88589d0975143d8730fe1548704844994d096112a096a27c47849531264692d24f44845530a112a889d1310fe4a49089913e388318971662748709912eba8929be5682a91a39429c838452a20712143c8fe0c42a96109e23c4d94103f90a508284852340f25082247f252409470ad5041fc5d11b4c4d986ed832c6c383c881127584a884f24a084999314f4224839461850815647f30e8981ac8121ca50408fe2b4129470610f41e49fa2607f20456a3e1043885290a4842941bb49c96ab2af8a328415544ca51a59d050ca5226948a60a320e4285d1442624283f94219d41c3b9411142789f2a647c1a4550ad61c214a30ad14c52d65534534aa95d0a4ac25285113e5957112b24614cb886913e26cac8ad37c252a09a12da60ca99712c252441d232664349e9512624948992b5141232849887113323a154388734f44789489e93f18cad07927c29c69242a19130610448c244d413226044785109e94a44c9189e8b6508c88e20eeb88b087110e34822a42838908875351708f9024842049896125c2784b8c650c0c64084928244845d212825689193e3364789f82084d1fc3784b15f13c1749f12128631842889ac2228ad2841171cc318ad12e908895c406b1fc8129e2b434823e34a424485093e1122585089f15447a9a10a28c2e89f27e23c3c8490a317c0d29094d12728c9f94e2884f84f91b1a49b2d4bb)))
(br 95
(k 9 28 0xe62528d9490f23b84d27214e2892d07f24c1448da4623e1f9471291ec46c5b089173028a728d8e60531cd131254c49683103b8e6408498be2942d89ca8e5183983d18c28c24d2313c29aa592914d28d0b09b87f2563993125251c1e92125a47cc090b09e8b809a2085107a5bcb495110228d1b26426429ca392b0b62565189514d27411f1a49d12a46c9491d262584a888f2b41fc9920429a8d90b2964949888113221a958a21324e49287910b29c9885b09a314a887d14620885a429382823496149cbf95114a28c9887d0b61ec9688d90b22e654aa88f88947445d7f2d25444c89d13e4084c9264b845c949234ac3d8432962460ce9590b29a2544092116a24e92a5a26245ca190b5544b5731230fc49c5a95a0fe25642d2d2ee434a594324a2d810695aae42c9292e09a0fe9193953c4b4a3086aaa4ad1b049d1b2565549caae45c46c872ee58ca793127a29a858ad03f25ca1833a26a384ad1727c42c57c9191b55d370ab8fe28c369712421721721dd712a2504ae94715d46c7105b2041e8408721eca51552342a8234250aa24a228da0faa68ba9270da90816c9910215c2a9510f623c218892262943996a0f60fc2ce528ee154a320c0634947d0d211a28c450891744e8134b52642747104eae21fc9597216a4c43c8890961b49192927a494288610e22ac4e8874e4670671910e22d86906e29a9083b96a0e21dc7f06129420ca325416a1c46916621c8b9412565541a4951252345c95a0b88d61f97b2de4fc3192b09a0f43d86903d8a62a85a8ce4fa3e54816d472462341849911229a2a847d5142caa88f92a134a28ca8d214a274258419524dd572ca06210e9194d4b44c44115f1329383bac204a9528f94d2529088f8552be4a44c8a52b41dc52852a9255541052a46514b09252829c8449266f8e5)
(br 114
(k 0 0 0x0)
(br 93
(k 9 27 0x870872725d42e95e54c348578c4ae254ca392722646c349254ac5455f0a2883ae663caf60c4a4af85114a1a58104294541c9f9332864ad61047c515454917124a18d3103fac22d41882589b12e4cc5a959062104632421c51704e94a25caf86f0e623c268691ec4f411a9095e4c45a89e2666041c43f2564a428c870462bd3911a2d651c5a93346d1f24214441c2881f83f90e8f8a31362e8b996d5144e44f1210e21884aca9a429289f0578721cc8d87b214282528c60baaa2308851514ad4904a8762143190709e60cb389f29626d431212e22ac949632a614741c43a4618ca18a4a56b08429410ee8b81854523a1c43192925650c5051716a49421d1f1a42ba4e51f0a25d4c088713a50410e1ba8a20e236999531461a49c9432924ad610a528a8b82896a495652242243028b83b8f21845644f27a25c478a293a48d3923652c22647c3d88f2969c88d0c25ac1a95624e0f2ac8ab246b08a312b02d8461544f53316a0dc25a2e2ac1a42952b28246c94a3e23e0b68b91e1413022753915657d13254908510830ee22e3f86f0f22243593f2423188f88da5218c730630a24288d89c87f47c2d9212bc52c908a1a7a44ca09360d21c41a4890e62344b8850a0aca3f8b984e91e25c4292715609c3b87f1ec45c9f834a728f81e47f26607f12ca28372541e54b226528a3893a8257a0e27a0ba4288fa2612a5a94b07f18c2152127ca1)
(k 9 34 0x8f82653919ca597521612a91a824a4a48850625843c83988f87314489a5649c23e95833a8e9888993e23e44c3686324654d2515720c23eaa94513e49c16a4209924c8f92724a4a428a0e0f68e848c6b0960d61ec1a9310ba2aa39a2627e46c8f9460ba1a45513627c44c959395145ac2654b41c44c4d8732c231848c31932ba84751b28a41c4f92a27228cabab21c523a39a4220e2968d94712a20c46d1324e12c4e418d4713e8689b12e26e47ca289528e49c86946c194257cb783d1262943c94b2ce624a2a365cc306a3a92654b88ab25259449c9caba272ba89ba62272868a3ab20b24dd5316b28a29e9c94727eab84acaaaae14522646caa97528e52cb28b252498a7291851cc796d2468d89babe69cca93f1565c4a9929292574ba9592ca23686ac22a65ad3d0a32424a49e88313144d25013d3727e8d92b09b92321d4b147484559292b24f51d05c92305652c9eaae12c8e92527c4a415355da115751c4e5811570ee5bd312841e41e529484246aa95354427255aba2522eaa5ae226e4f80d55d50427221c2e94705d4844ac97092aa91228e15957c998a8a8e5048995d4e44a49f29286824d2b05d4f49b9213626744f9132e44c428c9092b09557c9b8692d627489871296272aea821722825549c92111a49c950a2282ae9b3146a3a362520ab4c4a9959554b8a4a0b55b51d47c1848e96b17227c4d89e983142318b8ada0b23c88d8631ac48c5756b05946c50a522b205958d54cbd8714e4a291252c5c933242664b596d2ad072bc0fe349270770fe5ac4d91b03fa728995515524e1e88512e5089387d48517)))))))))
(br 85
(br 111
(br 101
(k 9 29 0x90975554beaa620c9ca3e594ad8b189b34663cbb94352c21c528815ecb58dab1e2c61d843aee8f88fade2f6d19392ae9d83fa5a11f61c529831025ac2b99707e4949ba5614a5350d28223e9486311f4fc4f8a72be0910a5214db89f14e2fc8703f8a72b46d0439392442292a14257886841a9612c8f8a10c21b4969310ae688438d64fc2fd3701695a4dd2148c4944195f0c627c9592d25248c9088517d087564209312824b49592324218cad09f1ac5643717e4fc284951210ea4f4a293f17e1224a8d21f44d828c8715a528508a314a2ba16048d3b29669ccba3e34cad90e29c48d3f17b4dc524578830be26d6b13727c6709f1375dcc593d17747cb185f13642ca90a506d2b428c4b4950a990e2a6bb9292b45284a9022a454caf47c4a5391ca15a4f89b11f4dc9703e90d24448ca927e272528ad2524849e8b889f887554388830ad4f49092925a4e4ab92347c276b593f2824a4909231ac7284855506b2a44a93e2aa48c3e8a51ca9b8485532ea594a493d2764a48f83495a514528e528507)
(k 9 34 0x728a110a1a2959025acb906707290e6989d27e13c5393724e9185c94a56448c950d12bc34821c9693b292af8ac9232628f94d2820b65190d25211f4b4869650de4e4988a30b9494afa4e5acbb024e37a3e564d12a655c9f94b26e1a2968a52be50494a7a16924e62cbb9632b628498a3e50cb895536e0dc9d98b2fe61c2baa65d88f8d629c4f8a5abe14eb784eca9a3eba8ac95e15531a5c4a89412765db062769e893a5655cb589727e4dc859b212e49817c4395111650ca084395a5ec599372de4fcc597717723e3386c94e2ec938e548c1ca254af0c2364b88a710e4f4910872aa50c9284c9b21cabb8a725a28693aca28247c2bd2510e49c5c52d1caac94d09890e4b43093724e24a4896329a5055f0938de22c36493a4618c1893f31e29c52a1624e216ac951256504c792d17255c2593715e26eb5a9227e24e8f8b624615748cad14e394932fc23e0e4950ea2e4428e524a90828452d1f15e63cba94906957ca68a589f4ec5c9a250421ca526e28c9e929242142a993f0de24d07))
(br 131
(br 101
(k 9 28 0x18948c48cc50ea5793d0aa28c28c489021524c84b0c509628c948e20912bca112634425c4887b0ea20c4294a2823785648f94f27e4b4a693724a4a425894a265786f2be318284a347426652c9e8e254caa9491555e42a54d0b612a9184ed332aa898918c51dc9b8264af0d12451d0a34a55104f8aa90248c22952254518a1484142554af12e1dc2b8930be1d48e86f21a10a2644b8753149b13913619c418d11221225496a1532d44d8208913121d41bca1132344af0b557c0d64f8971461211024f953122ac8932a415e508811264753d1fc049294d110a5b43a86d0aa254aa89f0812840c24498a45c4d90e29c21c495131394a49095b296068a2e48a46122bd812ea7a2e5acc395b2968e8630971dc5193711d0710b65e49b9a73463464384384e67cc7a460ec9693d1464a45752113944c2957b206578dd84890e484a70a110e2468e87e296244408d125a4a4cf8358c6474242a9a9e19c21d6f1291d41dd3d13328caf91316b5ec5ad031fcd31ca15525245c918a50862544dabe18c4f83f8d6394ad)
(br 98
(k 8 27 0x544438a5049c69ab22586f0da094a084286f5bc4e4a527cac87d126164aa9410a22841fc368771162422c90a21c12c612244e58915713e1bc672bc1463f86707e254c785f1365cc9d93f23e1bc550850ce3485283793e5c8aa95112a6244f8692d41fc4f8f6059214a885514610a3e89b1721ec3386111a294970b5123144508d326425c18c898a515e48c308ea19c4c83b90e16a2585791623a1c4b095107e484458552e21244289716a4a89f23c13b28c9f12e4f4438a10ce2d49d0999132524949e8a32d64f9211265483888511e12a3b8458824fc3f9130f60691ac9f1332829084e8448712bc390458e2c480ad2112344d5d0af09195e5cd4b5f40e42244b1542bd3d0a08390ee1d43395e2f8485232e4254271812764384792e0611c4188370aa22c3f8972942e4549465d8e5)
(k 9 29 0x10e8e92112a0eea5a460ec4894f2f62948188128622c2987b0a5152af9760872e497042a462a448c8755463490aa610e3789911d28c264aa9032d410e5c8a116a44d170909720fe5d84390a5385d9252664a4908772e248c389590811a4204a91322965285a8a52bc458579464f44386323c15ed295726653ca993705a95ea58712ba4f45089710e0fe8b8358de28d391ca04796a0b23f94621c184d306990e258a702729395d28d532d6184349230e25783d0b52441ac7512322e3387b097122898578a327c48c488751021bc4f91304a104348b90f61c4438aa2842723f93a16b0eaa59392aa2849191313a294ad2b20ca28c5787510331e2d43388b0ee29c5787f49cbe8568409222748708734c9489f93b44c1fc8994345c2bca886528a34c52c8f15a5545aa465d88f89385d9a6918acaaa60ca6848aea1224083b8af19c1160e2578772ec2bd6b14e27caa8962b424e47c3a8b52aa5d91d0aa2b2918ad2523491307b2843e85d94615e48c6f12924c5292a06995e22c4b8451c42a87f0ce284be86d0fa274408a715a1bc4988f14a3188f9031424ecb593f0ee0fe4789f1021b48982a88125c23e48946274498a5234d1)))
(br 101
(br 139
(k 8 26 0x81a2612d25c95a1612c9d97b0be2269f84988e12e9083593e16a2043596b0960dc3087514a2143b8c62429984b8e22ee2d4948750de3443089314e2b4508ce0a944cc50a715a1d44188f0ce0cc20619c972d212c418ad5644f9360975648584ba4244c5293318a29cd909113e5549591d1a220c508ad0ea214628488a92542444b2421bc5389b4f440c8703794a1ac950fa4e41984111224c4c89c8d24b8628a12143b8429362a42f86886291224425c992aa48c278259420ae0e44a861122548aa9020be5282646f1ac2a47744c53c4f86d0ee2646c8c50be24c214a1474286529592ba5bc96852a7227cbd8c50a53641b24b89144c2d84f89510a315570955342446d081284870910a52543e9570da2642789709f2842f94e2aa534948d909225421cc54842044296a6985281c4419520d6aa8a710c3186f1021dc1dc7d13e0de2046d09e44c4391d15a5f8e5)
(k 9 30 0x549230e21a4c786f2fc535871dc4f8d11422b448a7e0919525f8272965ec4f84953f40d5721615ca18870b592b25a494a189292122681833a460fe6c89d8858af1b2958ee21c4fc8195a4747297e34450a6e2145a8c51a64cc4b81c4b787f2f69b94b02041c4d15642bc6f27c970c62fa1132a457ab22b41c4d907f345030af23c36454b1e15e5f84880ea629b22a2688ad25c2a8630af2a419c5792b15a3643095d2064a44b0af95e13112ca91a418a5781a49f12c8f0a91b23454307d1121d44c8951b2344569020af18a9994b28658c2bcd90a91b24b82549109c44d8f0c65ec554814dc12a23c9f85193e0ae4c87d15f365572fd6b10327e4dc258bf146388892bc238831022144dca91371542a46315123c2a5430b6364a51261572566acaf48c18a3644489113e344af10358c28d431592b457c8112609110a16d392942bcbf21c2a415e2a5872966dccb8a88d94dc259390c521c9193e0a928d2b09f0a928d3f09150c478bf17b18d3b1571061acb504088910e1243f8990ea254688a12d24f8ad0ad36436455ca912e4892314a24c5aa168f812e21d1f0e22668692125a4a4929231061d40ea8f98a15747ca895f2460fc3191332653c3792526e958b29554fc122b5925474af15a5849c8d328642c3baa61ca5389b))
(br 139
(k 8 40 0x2823f94a5348e82c8e248d4325a2869c8448c65b490929116254244d92fc294970a51d4234852ec2fc9d2b4b7809e94a5d94923aa192925a5344597e1d43b88521a5952710342c999570fa28462847c10681a624a4c895d12a5f9270831dc9d881aea4cc42867126548a786296b2fa1bcac8874e43d8671262846c885216898e507f34c0c50fa4c88f4e44b87512a42c468510aa17ca18911a6484508d9072564408871764f89b86f26c2062b44e8c50fe2844f95910e9c96609550c3647513655c5289f344159254d10a22a44088f0fa294488d318a5a8528b51ca214b9)
(br 105
(k 6 21 0x18f2bc6887e48421d430ce4c429d5349cab937146928629131522846884b16654d3921648c408932d61ec3f89f)
(br 146
(k 9 26 0x264276242ac8961bca30c52d51f0c548cb089110216a1461dcbb3449f14a24c2424c44988314a25c8e9391762ae478671528f9612562446895e23e5986895a26c1212bcc526224463cd11762cc1c87b2162b440a4e17653853452a0647411e81b02684314af2624842bc8f1b24c55724e4a42bd3b16b4745c89e93a1225d8aba4210e49cad1268f89da560ad55d230418d91dc488c48ce47495833af6132a18bb15a29a93a7e0bb1168f8f60ac95a58d2742c15a9192729c0914fc33a4658ca190b14d49c2169493b52c36456a0613940d3d2b24843da6e39419c2d85484c9222748f8b940c0ad49c812c64a48e91f29419d3f10b2b21bc4f8ae206898ab9035ac2be8196126244cbb1ca0bb0e25289d09f1f46286f1ca3b88f8e524e564af11f24e42cd910b24ca32fc1521a45793e5945ad7147c15e8f87d2248e88f9721575ad8111f25c9f82bd1f1bc4683888324c4c92b31428c610af2629381c4af5845289110229c85)
(k 9 37 0xaf2ae21c10e4fab22e41bc7713329449a3e54c5650b28c5696109c83e94a19cc787b21648cc549c5988112253413914a1bc3f8c50ad22d1f5ac9d80a54e51f5ac4695f2569f88724e15d27a51498932d089c84a4a6a3e44c579215aca291d5f45ac56a8610e498628ad24e0e449c3398f25a4848ea061bc4391e42c255590f62044f53d25a4754311d204bc89eb0653449d7d24219c4999731e5dcb894513e15caa9312d62769b82bd3713715e3391d0af1dc4e53b09d83f2062389510619c5c8812ae5352747c40c3b9292b64acb19270a54fd13093a8619cad10342c49c11cad364a305484c8e22cd3913e15e478811721324887b09e21c51457916918e52fc08747c6c96112649c478af31497051a725a88191f0ce1dc498810ca23c4b8551422548589110e23428cad344037a869d82042f9214ec4ec6f2261fca3152206389610a32e4be88b159534c7a4e15c33893a4615a478a11b25ac1c47713b14a48c9c87f1721dc4e8a918a438970d927c1dcd12a62bcbb09184a89194a274bf2b47286896a26c294b916642ca701b251a3e23e57839314938ad13624c5c9212c22445288129a29c85)))))))
(br 82
(br 139
(br 131
(k 9 30 0x11d0cb06e509292f60e24398a9c90e3f94129247496aea2822d9330710840c24ba865d89308726c167514a08d90712ec2ec612aea78458bb1fc2f9a60d35648513227428a3895209c98a1fc8e9426388f065ab25381c4c70c42c2ac83510e1b234c4e8c729c3888f1324084a8830de24c4f8308851a61dc109b106a6c8a70e232c4789924424458ca198e32c4687115926c364952b429e47cbb2e453c12208f47c8ea866382dafa6cd91016d7b31c4f97d12ed088326e15728a5d45052d2724745053731c32c4f89727e4086594eaf89d12923e4cc969373642b49502b97629c29ccb34c50cc88cb13655c548a121c4e4594be89caaa3c93b2ea4cca08469b21424789d1372a4c5099943504bd94723a4e45045d87113a2a46c98a30834c872e4214628991722743b8cb1b22a4e389ca525244393731e13e9d9470bb20c4ed1d5853d1a22d43220ea34a5d9471e4c511e26431cad092234428bc95210a5c89d1a53644f46116a18e4089d8639965cc438d9172b08a2abe1964884b8585451391fc918a953c4885f26631c378b534c364b290336e61ca993f2ae31c4888f2b64ec91933152a0832c6295b2c61fcb28d928e20d4510e34c5d863a52645970d334513)
(br 101
(br 133
(k 7 21 0x143244c70b097e9896f1423440e25f8832eabf8aaa5a1a6538af88faaaab8988c22b23a8184ab8ea20cc519d2c218a249572864b52b13f0ea55c2a4c516c2fcbaa360ea3984b9b22144ac2fd432ea46c9696a1572c2554bd9132b216c1584b8e6206378a715d4fc4d88189727cc715d46cb789510a4acad)
(br 105
(k 9 27 0xf24e41e44f95f0c222c4085d4f4205131c4318731160dc418890792d2438439222d2286a2af2122538439613641bc5b0a289ec784fad609f4c4aa88b14511c508811bb5ac4d8270ca14c4181ec710ae14c5144714e20c3292e9e9760a7a7a22c4888913d4dc4193e5481c453d1313c51567266050afe0f93e0deb5889a6210e4cc4587913620c2d8492823644c8378c21953d314314bf9691162a43caae10d122224388831bd1b063abe358c78870ba0c2628314794e4408d105493e3892b10a2f82481c49132e4dc4087927c27c831361143e84394e1843585b1161cc378d11262645492a29e394689292824749690d26244cb507b07309916c4f8c723a4385d58f037abe0a64089c93231c4a84356526255c2a8655242aab29124742657121c9104b089b564349132a5adbb05b0c42724888106a5a4ca842064204450591129b847491302bc84897517616c2a87921a47454829175644ac8892f26049682117446d2904c83913e5744b8a92059d0731295a44c8971525742044aa7a5149c81f5847283c8bb1312441548915d26424409a489414e49590d164bc8e50892a461098a8a2ec1ac2ae81a624dd3d13d5fc5fc7d11b5c45d4390219321065489a12a12a488c2122122a2af23944c49597112a4dc3ea5a0b8a864886b47425c8115716c2ec891c4bf)
(k 9 31 0xbf09e97e4f93910a36431cb523a2b4229530b621c5386f1870ad8f65f8a70de21c8e9760812ed2b031c7111cc79d70d62540f85b14e998b5a061ca31d7305ac4f93f2fc4a9332a47290609f2a53709b98e2ec8f933256244b595722c28a4fcbf0bf40cb49572f21acb78850923649988b09b1221769e95731c2fc8989b1ca2ec970e52b412e54a6e1ca3783b83184498e5044887704b1ac8687d0864dc31cad94f13c958970bb44c45952124568951b24f853d3921c4f4ad90d12e48c5a8d129d5f05a88710a2b4488d957c63a3609713d2664f837142224bb1322464d95715a24c9f152224bf83c9422044c89307a164184498592ca4cca49291322b5710ea10e5fc55049a7a4c49b21a136aa89ea3a638bd85497e12e4d9370bb40c2d95715ab381bc5493e4283c8a90c721c8b12934418e5f98f2ce1d44395510a4784f43093f23a46c4289710e524568812ec2fe17e9c8aea8217e4f5451c49b90d2aa21c8e98e344459220bb2364b93710e344498568870c24888b0bb26c3793f2ae23c9509b8f221ca71ca36417ed293921a4749b8c7ab25a82fc3c87b14e2be03e5f90e10e2285f8b648cbb09f22c4789c881aba2fcb895b1690f41ad3f2e629e57d3113b5142648e95f4a49198e28a5a44f8871221bc4788b2545fc9599b2e648c4793f161262bc9b210e5a42fd3d0de29e57d3111629ca28bca3a0f2959235d45ec3c863a7e40d3711d03740d671ca23e4dc5f88f2d41764aa3631a8612e13e6c82b22ec4d89e0d4349421ac3e8990f60792ec9f87d1123881a83107a154259261428e88193e6384f4c7083364ab91f13e1ac2f9160c721ca9b0218eb88508d95044ac1e48311640c5d95211d25c5491e13f2ec0871e421d710fa9c89c92e26c4589c91227ea08a904b27c4e49931c47898abe36457d5744c1b227d332de55cbd85b10eb391b05097627cab86f10e23c514d9254c5)))
(br 104
(k 5 22 0x1392865ec4d8ba94940cab93b31c9689c94e1364ec95a4e2e4859134f48d95a184b388513a34c5a895)
(br 66
(k 3 2 0x1665d9a613d1b)
(br 108
(k 6 29 0x2ec974f4d284dc914744f93f053142a489311e29d43149112b09290c74c428631ace15f4f55708e8bb50c47966276858951ca4b4ad0c244c408b51a62364c8c5)
(br 156
(k 9 34 0x9a20c5993f1454ad652641c821c9128a29c6109e10e3989da8e12b2ca4c92e132448a29762063f84495a2064c53d25212296854a3e04c4914f43c85b2643f92614946c7714320658c4992d0aa0ec278b330a4fc5952755c2449e87725a2769391e5f86942b48fa629e93b0fa5c4c0838ac21224c494a365042869391204ca864f43597e3088b13d24c14349caa94525a4a48693727a5f88b34c0712449690323a1cc378632fc8f1271430bb40d3d1a646c2d90e0f21434ec915645249890326c2aa4f4ae8730c62ec968932b2224912a4c70b294726e2a43e90d2ae4a49e8549325f87f25a12e8f87714140c4d88f2540712b42b44f3320968e221d3d1661849d965244a294114e15a4c8d331c09b564c7074b38950f6154a104797e1425d88b18e03184ed2b0874f4712a49b91d0c20ec2497e2c26381c4328251121dc611640f2508ea2064d85f91d2cc2a4952640f6388aa564c513b13b34c2fd2b24e18e458569360c24785f8f60a95ed1f05f93240c4a88914222c910ee17e498939768981c4a093220c2fc9114e4b4ac89b1764e8e50132bf9a66943a89d16613c3c8a118e54c5392249c8e92d2b25a8448898c1a7a2fc32872aae4ac598a71e49f)
(k 9 34 0x4a84b94108120c9884ac34c912625ec8584a8912824a5271ec184570991c4690911322343992b21620c598fe09d976474c09612521cc448951662d44689d1a46f0d31524384dc99574bf05486991d21c418b911626c59932674a38751763142657540c0832fc959a61a43195f11627425cb52de2cc5d84f0bb2549f94e047c714f4a49a12f2a18313222ae9885d2e2474704c89273422768e95d29248c9b971262634449224a4898ae856d030d212728e554ac9a12e65744ca769e85da3e27e49d1d044922b8a8614146d0b13d236989292fc7295a13d2ca4a4a296f2ba2a4c08612064c48998e314ab898881a3a1224c4b28c51522629d83d9611843890d46cae88eb024a45a51f06955cbf5ac388c7302184a490d25618e2e8309321fcb08632fc4d89507918e1ed0327e5bc8f88b166274ac91327a394244b518a2a44f9266449d8992921224485b3025843a96521a4a49897128a1595551d50c40cb5126184458710a197e548951360624f89d14e152629131ca4784fc2a491256434ab9492be164398a4a4e474524bb2fc4d8a71dc968049d7f14f0dc4393b4f4b18d2aaa2768e8d0a921764495a0ad53cb304ec8fa7a27cad34a2cc4494926212822c2d8998d64c41e4bb0e6569552c62cca487523a1e851c938734f4d2829a6258c478e2434a2a86594948e50c22e45a8a718a44cc716734ca1)))))))
(br 133
(br 111
(k 8 26 0x3c92d2b4a298e53c92892ab2604a89230970c61bc4789347ca08519521466c8830a34ac16c4b415c8114259ccb0fe102918930792245382da8e20c6c89928a2a48707113c5c853c53a5669826242972364ac8751741725193d18410e5389710248851897254a585245924663c4198124e4943e92d11e08332c568afa9263cc08b90b6989731735944a49309151c4aca38622924ac9903fac617d4a52b12a48cac89313151c3498114f28e1898347cbf)
(br 99
(k 9 31 0xbf48c18346c912ae2aabfa6e564b789191e4f4968ab828260c914ed1b09d97e28d431655fce399f0e22aa9e8488710c62fcafa5a62d1f07f58461c9ba261464f42fc9686453b0c22342fda71b2a38a32b65149e9953624dc28c899a223e819222deb08988ac9025bc3f9911a2c0a4a08d97e5648f9472ae4f5552d658455d130e29f8aa9252be44c5394111f4f44fc9e825c1ea4a4c447d6b0fe1a4ad96715146c9f84f0cb40ca297e27eab84ca26504688a10ea29c911254b5630a324a94898865a863149b99f1424a44b4712c25bc2fa544b792958c9dabe14647d7f18d23e9f82fd1f23c4fd2309297f47c9ba2612d1263652551c9f04c9225049887f13b262504bf2a260cb391327e4dc2453d15958494a4e30e21d3d2820e23c8b929212e5f8a330654c948a3b3e2525e4c09832a65646c94964cbb9372ce4c5431915fcbd8635852b256c3f89eac652425d2d1435fc4793b28eab8acade196b084386f17e4ecb092944c50c2b1870bf4c4b091f3023441a2b19312aa3984b9375bc47d130d10e65655b4940e644c5194747c9d9612be4c494a7e2261cc6594748c2fcbf92924a544a088d17217451a361252865544da7a6444f5830bf4ec57c8f9460de9889ea8e137574a389b2a65ac2587b0e6614b79572824f4968cb59d0315911f54496892a6244c9e8928abab248ca8929226689412c225a5749f92913259ca89413645086949cad)
(k 8 26 0x3b9463444284913a4f8910fe40c3187510e13b2d43f9670c61e44a95d10e4b4d92c234c2d4699662e44c828c49cbc90214949d3128692881a9e5ac2440de51851a0650d2547c0ee4c9960cb2644ba7e05aa864c92716412d6114b2064fca193e1631261849394649427d4b4a416c6310e29649cb38a72c24fc9b8fe256494a386593127c4ad272c61649488334c494938d325227c8f2fc10e4888f29650c9f9372a45549708f1fcd899f1515a44ec5931a51c29e2829d96324a4a55524e5a85a93a5f815d032cc2064894b2ea494b087125258d451a236436e51cbf9852fa514ba9610e2494b29292fcd30ea8d855cd914258cb794f28e52c9f89723616c478910fe0365f88b172264ad)))
(br 145
(br 111
(k 8 21 0xf22bc51c4dd2b12c3d8551c4448e51760d221c912fc3949f0bf2f2244c092a0892bc8f90e254868bf2441c4350b29223b82fc915e42a23c8620f2949810af122989960bf2b220c2bcad1c45dac20cb544b987b1264c41969587f077244728489765f85f8bb584610cb2ea47c598852be494254ad2621963c89d2522643e90212d5d42cd4b28408910603550c952449684a90210e8f97624c188988f2284584ac95e4a43e8b31326c85783d87107721cbb8af1965f9371262447288113e5481bc8f8ee2964287b27616c508b313e5c83c8b311e24c1e4398a90fe1a44789cb1651c4e8932fc8389f1161d450481142264c7)
(br 131
(k 9 34 0x398579264cc3b94113e1841e85513a49c458a905094f11657d452f61331c49f0698e227ca488b2544197624421c628773641c43b89f24e364458a914c4d8850911b24dc8988509c9452821542f98a2de4890e2c25454f14215c3149f13b0c654843b2e1ec27d5f06c8bb0621dc9489f3144a95922c2bd331260c553c9b0508bb0bb51448835272122af99f0af55c871671ec22c5708b26c498a934ccb091184d326e28a2789f2bc34d132524ec4a53332c5086291620c4988d2be50c4d9270e63944e87b1bc254318af13e394548851fc21c8f97b2be5bc4883b28649c4e87f1524c86996a13e1a6658992041962a64898f07e4a44a8658ea2968e94713e578831265ec4587313a1ecaf94311a6885d8969432ae4cc4d83526e49c228992a624c379b2394ad0d323e2745a8d1126394b905798a27c4089115a3443949323c03f8e2ac9510508c64889b3020e2b081b0ad204244cb0911d4308f215a4f88f2522644e433e9cab6244ab97706f4dca093b0d312c4d8b792728ac78938ae12622c9f1ca2f65da2663821c7b18e34c12214c8714f0de55c4987d26e2044f8ad254cb13a3444c88f16a2e4a7)
(br 101
(k 8 32 0x2de4e44a98a24418c5780b65782da72439950d24884f1021549297e474c723e2b5370be10e359330638872bca291b2561394dc911bc11f4e45698e3d83890615e4780f454d3905657cc725620c4888f12a4582ba6287b31ca888315a4749591b12a6c89c96a0638f2245370ea3645685b25654c4595929ea18851390bf50cbb048aba3142a9252662146c8b51164ac8e8ee0bb31ca905790e3654b0c70c72c2a888b10a3645a92523655c2fc639520772fc950bf50ca5a7e0bf34c459912a61dcba9590b65381e45d94314e63c478ad4fc9b0698c71c41e925042344508ad10218e47ca79670fc9984914e2446c86b04b2bc2a43b91f29e36499a762543a85d90e5bc6ac8fa72214a588b27c2bc15eaba3e4fc4786994e16c9991b1361dd7f)
(k 9 31 0x2240e223d3b05f8fe5793220408f31c99106548494af10e95854a860ea4d8494c722c2a45f93e4cc1474acbf11623c4d8751024b43789f0899322d9a611331c5f89b27693847c912a234d4726e1ac4385fa4e1cc2d93226c6287525620c4f8951164cc4e8f617e4ac3d88d0b622c4d8812b22cca71ca2ec1245449383111a5785513111a094a4a54ca893b57d1f08d0912fc5447924a24e388bca5a4a498a8624a5791331c498e52b41fc6385f8a591e356699534942fd510d32bc50c6f13e5045389b24e2ecb508982a89c93b1e44589b2b47283c97618ab598e2d43d94201e55908d24e439412de2b25d89314ea191331c4a94b0c22045a8d318a6c80e2569312fc4e8c50c2284b9125214544234c7286514998929b220c4987b0ee286478a193e26c4e8b51a629c4a9a203da6e2a4418bb08357c5252713a26e579652ba1268694f1370c712726ecf9222a4568832644748f0994fc555290932aa51457aea5f863456d4721a639712ae5541265789b15261cb797f12a9b8a71a20612ba2a4871061cc5d83f2ea2d48e85d8f623cb2848a8e4ec4754325253c5c50d2fc31c5a8b915a0fc3a824c398bb2fc6f25218d3f59c21c9893f52c15e34c3b83f8f620c5497e2e44d8bb18a122478a71b2345250872151b))))
(br 157
(br 67
(k 9 32 0xb09225da4a1d4c398322626461d1d15a286818a4ad28d93d15f6444f4a131c4948191d1c4b994b51c51d3114e146262af8a70a791d0715ec4e8892645697e262628b913e4a413a574c094b2b227cbf15a9293d4dc4952d0a398e46c8693113e2fcab94b2aa504538b325a9c92b10a0ad11e5f8d328257c24a81a722845797f2c231418eb98852ae5a4af8af11d4dc6c8a309552c31ca58914951b49c262819432fe53c4d87b10627c4286396634c958a73440712fd1b2fe29cb092910627c5696523a26e4d863a924f4ba851a8617e9595921a4b49293910a2eccb09c8952448e82fccb1750910991c4270ad0941f85507a16c0c62ed8723a408659420e29c98e2d24a85c4c746d430a484e6888513a1222ec508610ba4744288f2362ccd907111ca58e508daba394d78852565a4af0398972fc498869661ec5d8b927a0fc7292b13e214a9057996564aa93124a20c2394930252c6c8d123a5185fc32cbb0ea0aa4f91d1426394b0cb2bc494d925624a5189531413a6389118a2a423c611422145191a0bb15a5f8af10a28d2713924e43411a4897e2844b89f23a2046893d24a0bf46c5988524e5494314d1f0a898a13c4c95715a0d9314af0af49c728a913e18a394548a289f1225d92d1c4185030a32043145685b11a50c969031bc126629421965385d97223c68a0e09714612c604b89470c21ed6947ca095f1674b43b89b14e2929587d11e4c447d271322e4284c715234cdf)
(br 79
(k 9 31 0x628c72825f8950ee388e51252ec5c81916a8f91d16617e315510c54dc18e518ad1ca4348e94516a314598bb262a186395e2866c8a7136584ab828c4fca92f62cca194f0f6364478a71364f457a4a8185f8af4b431c4944fcc52c21dc578c728c5694113613aa88b50324dd1304e4a347cab90329e1469b8b514e2bd2b1a618e4e457831c628af2ba12c0c8e20532fcc697b27e10cb7933176146638af058c7118e2ed6b4f4a9013d564bb1c5870fa15cbbaa22bc448690c60f49bad6248ad0379220e25485190212d430a34e45fca596312e254ca969102b38a19b28f8998c555c4fc7714e6588f8e517634c628a71722d45994213924a8f94334447c2a24b9964281c412e38a3e4a48e844a5a1641522143a8d92524948e9964b40d89b11cbb14250c4686f13a4dc47c6589d26623c868a91361710a52523a11d2b4869421528988f92923aa884e94e14e4898e14644c7d18715210a244418750c61bca084b146284cb1b2578568af3444f41c4a32265c8b507315e1464cc3e86b2ae584a29252524dc24d1d0775c471315070838c3942514b894f24a52d290fa5244a8d311e2cc5c931256244df)
(k 9 37 0x5192e2d2a3a3e264504a1a4e0ec9286311a2cc968518ee28ea7872a6e0e6478d306915d2ce49cc199f47c2a42a55116c2b9450ae9529b8488570b22b426af63024c4bd94525216cd346c59c20d252864e4a792b15ab0820d1b55cbf13629c428a1206364494a08912aa568611320c249d392ca24e8e84087a272868771254c42b53725a5f88f8ba1bc35933146584ab9450a39370691224dca0a4e122549312a21224689c891514bf1b28d8364518a947c479612ae51496ab256c13717ca340c50c4780ae568bb23a51caf83d50c2fd911468f9372629e98e2be132302077224bb46c9888d11f20c8e9572fc3593326e1a43788f27a3648188fab227a4a92b14262847c8195a214958b511e6880af92e5da3e5f8478ae8e215f61c4783f4f41524dc92a3e98838a9e12e949490ae11e99838a1a0f48e8a098a56ca292d31c378d31361dcab8a732c46cbd89d13634cb39570bf4dd130e50ac95f1e44886f132638c528218415a2443798e18447cc51365842ec5f1ca2a53d0fa1dc0ad122505031b247d5f2c256c4085b10a5186283b9764a8659421760be51972196418638611ca2ec6594e1032b4d10a32d425ca7a260a931c8f41c176638a71224949593126e1f44d88f1662e4728d337c27201b26e2651b29255c9490d0c65f846a3a344ac96113941c9e89e94e1465c84899620c5a89b1ca36551023e489292ae2728d97e6384b14123c3a8ad14e56440d0712a26c5a8e50e515a2ccd9262a1883a5a09e93950cc72b228c418ad0c740c5a94b27e2bc83a4a2064dc57a5617e51ca290d2ae4f4aa85f91a584838a11a21d4418b925632c728d924a2d51311f16654828cc704e4c744c8187728e28c4a8ea4745989d08f8b25f8af1062a49598a11e09714731cbf1521bc6585f09e5bc4786327220c3a89546c4292d21a6984a90737c93)))
(br 163
(k 9 32 0x1460a90f6b198e8f87512218ca48a127e3445795b25626c9989285494689851a062066c90710713128c5f84d98e6288508d8e23945685528a2863d9372aa5145793f0564c4992524348e9131162364695b25a638b513618e6886891b1465bca593f14e2bc9591349428cd920e09c8f241caf07b13e13c4791d31c3a83d0753645098a0e231c5791b10a244419071325492626628c638a712a244508628ea2fc6c8b3136214bb08f16a27c4c92d12e46c5c8a71662ec9884dd1b31c9584dd1b2ee58c4093d26223c969252fcaf9332266985d8c737c9385f81345d89913d22d1f1022843786b31c688a192e27ca58d30a32bc47d5328a0ad05b2ecc71721bcb785193e146408a106f2cc3588b1393449b8af1a68188fa260e250caa8d91a63149b8b917ead85791f21415a3147b2962fc31d1323c31c0cc5f92266cc08971a62861c4bb10a13152c8995e1754c55b0c734452c9ea6e515250afa0625c5c97f15220c6290d13e4dc94913176494a586f26c24a27d5b17e314a491d2864dd6114e08f927244bf1460e26287528a1ec56847c9128a5d8852061266c8b90bb20447c5f949286574479752262825d86ca5211a574ad2ca33a5f45051326e59d39151282514b2957434176aeb022868e84891349423c2fc7b1b244c5489915ab085487d0bb2fc56902638a1913172314a10bf29d1b0a303a98a55c46d71206154968e51c428c5b0921466c88513223e184b913618a3646f09b2841b25d94910a24c9690317c3648106123c2ec9f061244284a708d2b410a699a28383146987b46cab8531462142bc92a4e4c45092d13e24ea19031a29585f8950bf244b094110254ca18530e22bca289b2b623e4b4388a915a50457a0e15a4289315331c868a137c87)
(k 9 39 0x4099617696ae2388b92f258cc898121a55428c8d1ca5248ea8614626e38a4a1294945514118c5a8d90a188731cd109e8af282b584f13a394a589296a40c6c8a91432ec7f03b946628a09575442eaac90d23a594458bb0c660c33abaa825542ed250711dc6286913a1964f4a916a395391634c422c22c6594b0f65694210e05332cc71b24c43b8bf0fe2d4689228f96127e0949961ec4e88729e2d44897e0e25043b8e513a2344587f16a2e45d83a9222ae2ed3147c688a144c10e5792917634c9f90a075252ab91d3320a932cb087b504a7863922214458a115a364688b513634c5391e0298e25d8a31b22145382f09ea5256ca790323a658a2a9614b2eca18e527e234478851b229c519221224e89ea6e296564b089ea6e9285196a18e6881968f84ba3a6388b1b25049b89e95d1b22152912a52c538e51a2568a190e12931c5197218e86817628c1eccb2a4514a123a594818e23641ec8b07a2742498a25289a0e18a09c9571d51332c4787113a364a58850c528c29c6589b2960fe5a84a4cb2ae52c4389d1466290d226495070b5244224a9106394394ad1660e5544988ad2aa4748f8a92bc13950c52caf41cb791d10669847d434b55305d8cb41c5c51f12a5643d84f95218e868af1a62645c8b317e6f81290f62bc6293e6589d1ca2341464b87b0fe16c3089115e5484b9b23445a8b916613128cbf025c9f23a1ec448a110250ccb16a1fc468b3172364851591223b84f8c68f96109f44c5393f0578e511a8f8bf1662ec9f95a264928df4ac8d927))))))
(br 76
(br 99
(br 137
(k 9 29 0xaaa6e62832912584c888196a1d4ba8ad24e59486854a7e4f49993108733619448a4a236c58a693ea3824c6292511225c5f89d0a090e4185909315e518751ca2a65a8a115a2824fa8e5553917b1a44e51f26e1cc2fc9124c468a10932e42a4af16a1d44088f93d18a9289c8910be5fc5188326c7287295a1472b49f0931522fc398a3102126a39252ae28e9b851c9326c468ad5ac3145c5253425a45a8a327a4c4999391255aca093734d3b024d5111aa38e516a49451c5a98a5ec3f8810e617e938d322c12953d3b31e1269293324e8384893b0ea2b4578bf0ae13e2e8871ca6588d93916a41ca985b2da0ca314930ad32c928458b934c3f9271bc0a346c5c88d92624e4d8c509f2d4494ad51c838cb1cabe849892ade5444fca09475546ed1f1020ea6594f2ae0ae838bb92228ec789285f09b2bc458cb0b22343a8e217b4949d0cb2fc20c579930ca22c6590e1260ee339072841534e4b51bc5550d1071a64dc8f93f2a2314ca83a9964e55d131136314b913920e1529295a24a284494cb2724f89c86f49c72a461031392ca9d83199627ca90bf34c4086f1123645087503185f0832a4398d34e44a49f0de5a86293a0c51425ed7f102364499ab2d24f4ae87110e2743089b0e645840c9f1fcad83a95d27a1c4ad1ca0652b47291a0a915a9ca4e1a65ca2e1312765144da4a5a4a8941142584a689f0a3a46ab85aa52196b38488ad4dc27d1709f3142d47517215a49427d8f18f2d4378b8b4256c918e623e0a1575312a258c4c5172fe28aabade0de5843a8ad4fc27613ea3a4a51851c48a4a4a4918a126e308a38ad49d0b)
(br 90
(k 7 20 0x4745b44151c8b89da6e24a2396f10b47c4e92214724444a4e24e2923f8be13a4083493e24e07b2b50b11b45c3384b0771bc4f9720b324a24c4e87f2163ba462364749398a03504a104268d2096328c50655443685d1025497e1234e49395e26c398a1)
(br 114
(k 0 0 0x0)
(br 95
(k 9 27 0x2464dd4709116316b27e9daca48c37c4ed432461a43b93d26e4c54719612227654a7211f4e49f0b2a8e1be939b2328ab88355420d290a8a368e8594b58cb1950315a0a910ea388d35a40c48c1ec870de29c8187f11a418194a927c1f48905127427d751261525791d0650989b22bc2d8e20c44485f20627c5389d216204ad04389d0de40c4984194e50c5990b67c5786a13a2cc578c22ae9eac6534a496f2ba28ca190b1263221911dcd59528f88db5a09a9b88d02518447c309b211f2a43f86f1024749189311aba84092e2164ed0312313e9f89d898a169386c87b29a5c44e88104b48cb495a0de51c9f90b2d21fd3d0c893a1fc8f81513128a40c4f87f2fe6cb42488af8970c246c4dd0310649c8e89f16b24627cd08890c65a48e8ad2c25140955511aba93d2e52502442688d0ba534b916628a6c83095227c8f8bf9964f43651d194b08812aa2b517028a8d95b0fa4f49890e418d302a08316c7b0675aca18a391b2b623c3b96628c2e8b285d42c3790311b45c24a8583da7240cbe91724622ca093e24c21c4f87d0a212459127474c5)
(k 9 30 0x19637d1f06988f12e24494a8e18a8f88fa621fc6fa362b493845c99883a4a28485ac21645689f0a70e62bc5c8ad13a1c43d9251d40b31e56123a41c4f8b910e42c6598a0c517423c3f89f02a094999270792b45c8af2842857d0a121c9282e4c540c20c5090b15a474aa8751159110b18a8f862aa218a32818747c93a4a2e48e8ad20641cb497d11e45d9108fa4a41c8b8ca382a28352aa488a387515a56cb192936a654aa88398aa08498598658a724d1728642ca688f9be2e41d4ad11727c93818a81850aca47c45a724ec9490b29a5546fa8e055314f42e40732847508f4949386914121ca29512621423ca7a13d194b308b2bc494c51bc1e41b4554790e25348383d24e569510ad6143389308a2cc488d91721be4387d13a2a442c81a4a4082a51f062a3e4384ed1f24cad95313f1528580fca927c27d330a94f4244cb13b41d1f2be2846c99526627cd290331a6148395510e4dc9e89d53407d2a55d10263436a5213f46c9e89320ea288d85f29c29c4dc751bc27c8fa1a2be47c21d0347412cb306537c21c6995e0c523a1d43ea8e2069d8af49c07e0ba5487d3422345c5031661712aa5487d276c889d47c5386f15e2ea1e52726e4a43150727e929460c54e4aa8ad12746d23)))))
(br 101
(k 8 28 0x12e09124ca095a4ac9990354c308512621c4a185a8950c626d1712510e4f84fa461dc698a304c43587f2464ec9f2a43d8a3028c9f2a4388961cc3086f12611727c3086f25c5098a12e47821d230129524f8b514254c2446f12e246a893b47c48da12820e29587757c1fc4f8a88a94dca7877096318a0a0646cc78d31362d623a2545a84b366284c489f10a5b45485495a91854afa152bda0e13e2d683a7e578728a313e4083e8ad22e2d491a1615a41ca70418d345c3d9230fe25c9b8ad1162444086f1263648e8b593b09142c29ab591d40c40ca6afa18c5dd2313f52c0fe40c4b0821b41383f0b622c1446323615c9d8972a4216b4a3e1261fc5f1025a84994612228c17491952538208971a622c204a323a48c379551b24c49f08110b0f655d1f0de18c6997d10b23e4989d9132ee2b46ca4617c4dc48848a469fa4a23a0ca5683512a43815a2d5370c22a52304a90e8f9032bcbf)
(br 105
(k 9 33 0x13b1ec4986306e12c4497709121c538b39722729883195e0ce6c89ca060914ec2594658c5249f149296958315230a946cb48971235742166c95752c2d49309f6049c84895e58c42c91a5612681a4a19f48c4996327228ca6967296948a5a3a4f4bf0af13625c5093d17228ca695f2162044ad4744ca9a6e0898ae8519b285a4aa38950b921446d1d2a62844acaf0a94e417292865286c787509548c7281525fa8e28c9c83f12e40c428570e626c508b931e6282fc8d90e2464790314654d7d08da164e4518af2d411b2465f9662e4398a315255c2fc8da762364089710a2848198f2a626c7b49c2588d2faab86b28e959524dca18592f65a48e8ab93e152338b48c21b42e69c9222064d89ca921cc4289311316504e4b1aaa44ca2aca489a11394dc4e44f98a29aa196924e2ae9488923a5f8670e65a86293129a24c8d86d0a698f2fc8585b10a4882da265743087310e37846ca925c2a4810913644ec4982cab58631945a922214b911318a5081392d5654c49b9332564a4448752461c4408d92de5743088512a1cc8988714225c4f8fe1720d2364bf29c10e5fa7a8b8139254898b2474af08e2042b8832860fe1bc870931f44589e94e136af8aa9b210e5085794610a4947292e0e640c939132be15c48891a8e4784d8b931424c7b09196a54a0e10b27a2fca6835a92246aa8670a14c4b92861a45793926e3944a87b20e24cdf)
(br 169
(k 3 5 0x8b8a910626c728d9)
(br 95
(br 111
(k 6 17 0x95050c9536438a462e4a693d26214660caf26e52cb387b114b19391221bc48c9327a15e4aa8a12a93893a920b942c5785915a24459523091246ba9952aa4c51f)
(br 141
(k 9 33 0x1b226e12a599492aa29c4b84687f13149caf0ca438a387f20c29d3f0af26e1dc53897272498578a9514494b909c9265a85491d31459ca38a92aeb5819ca90b616a488139b226e3f85a92e24e3788117224c7b03881849511a1dc5989713a124094911b21946290ea385990224c24d6b17224e5a87f47c51c4886f1b22bca302e95127e505470772045c8b1a921bc918c78a792e5bc930b531424cb314e11651c4b9372b431e488a7274116549460912cc9f8a302b2b4d9053a4a9389f9451252455d42c47c12a4395e1945194514b3645aa5621616710e5350b2ca2ce5bc4495b2ca47c3b9a11065acc19572a229c935c447d6315215a408c52fe16a2bc468a92ce55caf93f5549392b272474bea060ee2628189cab655ca797f2c24fc2f92327651c4b969172152959455944490d24e4744096a09a568328e21269486111a16a262a69272ba434a39812c2504c188d0e22049d09116a6c85486521c2a481854a56164ae91d12e6285484196a31e8185923a204950549061642a4911f517)
(k 9 27 0x13a85842c5b0458a32061751f26e5f412e9fa2e5d46527c3d89da4e18c51c8709da4e28c9508b27e91a7210e568812a41525188a5245c88592605d2a4a38c512654429656a864a44c5270f64742860d64f92728e1ec9d85b12e8b89324411ca3149052cad5049892753494a160aa922504898672769ca462860b224e9c8a30d2a68c525248c8e842122188a68a32ae45c47d2713a1722f8a90ee40850c6291d0a924e45c911469ca1a5a85a91d18a5743089da4e1031a51722648c22c870a3194d9025d571264dcad9432e6524a593b4e4949511b24fc8591d246a282887128a4f42554d2060941a86f0671849889114626e49cb52bc40c4388588fa461eca48b913a1bc9d9222e25784892e2864989f98a29c2bc4fc578a3244a18c511f1224b88912652547123087244b48b90f629c3789328ea78859b205d15e25c174d904e296918a3a7e1bc49a3e2768194314e988b890315ad084397b0de1ec5190309742c6c89311f50c21cc5103684958c209f2a42a48704f98a6c95b0d928c3789306542c21d030f650c53b022464c4538898c224d610af23e15e3187b09f28c2454b172684378930c5364858890aba46b093d062a561b2988b910e58c5f57115e2a49ca069b821a524a590e1524892b0914ec538a32be2b6be81392e27637a8e2e44c4af0fe40d2713b23e684c08151661bc5387b1261942a47d033a165187f2464fc4e89f02e9524890227658caf82441d47ca39131464ac3d848aae122c88c50be0d26442247b2063143f9390be9388f93b4fc1fd6109f916918af2d525)))
(k 7 30 0x12620e0de4b89b266a3850a7e4ac9288f8e210e2e57d0c22ccb59460fc9896f29e42c9187f08184e8d91c44283ba825190d147494b592b2164c4096a08b31b221c8389c90320e25c9e92b51c51c5994355c2e48b14b42c28d251251746c937092274468750ca1c45987f172519030de4f53104e8f9231424f88f24e6291715a37c538af))))))
(br 111
(k 8 31 0x3a95a204cb0a224cb489284b1a421d2d2ce1969085d0e63943b83491a1654949d9632a2524a69392621bcb39762be31c9089e8ea50883840a4a595290cb08742ca3092996242328a31ca27a489521b218e8587f122344929361961ecb594528e52c518639369b82965d8731429190b14626c95052d2326231cd10ee1b44193d29255c9f89326e42c568691b24e8908fa0871dca69471424a490972054a0e5ac3b93928253494873196524b386f2ec4da1a09511a4890d34c1d4b59452822344e8a91424dc34495123484a38b92ce34c5650d2924f49894d0ad1a62e52912657859ccb27a2344e8731221745d4bb28e1f4549370d64841dcd317d1a2578659469586988d06b344b3)
(br 131
(br 99
(k 9 28 0xaa9760a44d87d1541c96508127a9288f9252442589d11629a8e8930de29c1365d89d1d41430c6235590be5d8692664a4509a228211a1bc28c7524a1c47305527a104388d2136408a08ca568a898944c1d4af0bb08d09b495591422a49ca4627e28c949452262269282e8898ea22c3e9655ac4f57d15148cb91450ea55d210af9162bc9990326e1b449850a764e448d1312e0f624cb915f2742bc5c9461462bc5309d91324a9e95913a22490869146548af8361525f4b591304b48c8e8fa07b1c46f12505d57c9192112140c624bb121284a099d0bb1244ed610de2898a3942e2918919765a4bf8791ca4e44b95f2d42b215a408ea1f44489d1595142449305515a2584e96a102548208bb2e42062243e9632761e4a911629c688b90ea2664743c97127e4e4b193b3664dcaca860ea388548154a94f46c8aaa862e453971282a285c96a12c1521ac9c84d25229c408522063a8bb1722244896510622c3e85c96a4d8ba03eaa96332a194ba93327220c1c94112919c4095222c6889d1762d4b484b0a92b44786f44c2a426d3d12e2c22d6909722721984b9760725055f0b51bcc51130a948523137142204378932861ac2482498a23c5692314557c1743788118a44c4987d12e24468aaa15a3c83a94e14519ca923517)
(br 101
(k 8 21 0xad4ec1c4314d90448a29197b0f22422b4a685d10e18c3f90a141314a1123266484a924a5784b8a315a1464386f0961444dabe0d21ec438752d21442b523266458910d914b27e3f9a20fa4950300948b12e07c4847d2ae48c489528b8549025654b61c52c6909228c2a4911366844398f1a29d97d2da2043f89e9412762844e53f22612292848a5a2a2409170c526c2441481b25228c0f952af826ca918a2843144b2da24523133067c6ca7aaf9231743a8a12d22048b0811220521dc8b8ba1a4972ec284a7)
(br 86
(k 1 0 0xd1)
(br 98
(k 9 27 0xad84991f049a8254a7622c439211b22343a80ec49844d4712a224248b91743a8459422b24392e214564a32f62a2ad88189626c4f4928a1242564bb94f27226c8e85558324a8193f1554cd372bc47c9288d0ea4749088b0962763593b0ea654439a113d5f44fd592da594b890d0a14e4a8b06276a091313b4cc2e46ca3a1715a48b2bd4b08f91d40c428d9282af84854715e26cb584911d4ec3483a92923a5c9390732849296a09313b564710e6112929392821165484997217252c99a420324d8b505d09650a4645c4749ea3a0ba9c8a91c4c0852c3fa3a5088e9394fc4f59b09d8ba94851d1d4345f5130c08fe3651713b4cc56525081a8e4fc9493b266b08ac852d594749992922e5ac1b17107104717424abe4584e8178ba5a84e8179421389985d2c245c94a8208e99f2822e82ea4aac814ad62d411d1761c5049e92548421c4484912a1545c88508514c508b525c4ec3942a903224364a095f25228c5304b8a6908a093b2425acb90d910e485171212a45a87209d2148f85510e02785f52c7104f4cc3480d24a504d930e2d44cc7b11f23c728348ee2a407107c998a108f61d9715e5853b133242494b948cbb0b914109e36435838ada28c5c83893a57899a4645c6f)
(k 8 33 0x16a22c3d8871425ad7d12e4cc499591fc3888d344364b389530e47cb493950cba8ca92d0ee5a5592c62469993f14644c929a22463a86c866504948319425343f9171232d44b407f0e251d2d27229e9189625ab487711a688a696a2b2929291634f42349d16544c2f88f97224a4a48991f16a1dc5c9462c2a089caa2af81d44a8b5474a090d15e2869188d27a09557d2922640c9091f172b68488468b486b0f2174518e20f2508b511f2e421d130be2bcd111c61c5a891a424d8143255af0d92345a450d5f24a4cc5a4a595514348d5118745c9f881244544b9123714579a214334491b0611a5394116a28611a688af226394998b52844da760a310a688670519222e48988d28a4942a8e510a22c710d12bc21c9d2422842e92e5d8a9)))))
(br 101
(br 59
(k 6 25 0x1260da4889b2a440c628fa574a58a31212043c89fa4a07b2fc9f8a32521e42e9130de1c43492e2424292122634cb68892564fcaf9490d62043c85345c2f86f12e5d89194e1d46c89510e1a6246869313443f8af)
(br 139
(k 9 30 0x3286d0e223c9f86926c484930292244189e91313c44d2310227a24c40916116358328f25489992e1d4b4891013ca90d624c8e9394f455529145284505650204652aa5488f1428986f1160d203728498952144378391021c4b89392ca3c84094e5a42b4348ea2aa4485089134426c9e98a63848c8195a594a28c521c10a42cad3642065692a30e1bc18a4d8388910a126c698b0a9a504248ba484328348a70c51c4908812561949c9130d6548489b29e89ca460ba484328f2226b484290e09b2264b4c493906b226ba9952449187910e224a28408ca688359230cb9a6508a098a1e4204971364a85089592d2725848fa7a194448c51521ac2c22e8c544c4089f92d26c2443909b142b481c8f20ca2a44da4205ac915e4b091318a22c3c88127217b422269180e4d101f364b48332c222c4094d1364381ecd30d61e42546713312a4d8c72064fc3784286731434c8712d7f2ec206548852721a66392e194be91f1061a4a94842c8491225943c8314899332564354504a388855fc378930a22041122e94259c3a8d91a221c4a9691f41222823487113115428839131554244810654841749c8712ca3681095a5481c5650a20e42b5556546c8872d2254bf)
(k 9 34 0x1a628c8691d2965d4928594a944c2464dca955429c251761132a50310e3644dc2aa9fa1618a988bf0a9244368a71292b42b55f2de434968898ca2ec9c81f42e8aa2b4b88c52729191d04a53718a91a9e0911a29b96f29e928518ea1a2b4824a5493918a91a662be8198e2ca24448525054a6e2a8bb1b221d2b12a2145645d8af98e4845f8204c758ca78792766cc2b4af24a534102508551223f8d90af25431d870c74c4116579a2af8b192613711634b1e29a3384c4c72fc57c348c52725d857c959570d2b5ace9e8ac85494115a3442bd134f44a92b2ce52c31d3b1260ae5f89e8cec18568a90893146394615226e4ec959672bc5daee18e2b22b2ab9672d619c6395e1555104898e2ec9088512a3143797726e1a251a8615e55c1e4a918a11c2bcc713f44d230c715a1d431cc512648c378d12ee4845f031cbf4f4ca97f10622414ca329e1fc2f8d910318e568952de2143a8c51a28582b5550a9284379512ca17c578851b215e688428fe0d6928568c719457ca18ea17e518c525c05684b3455f2962242b4a35648183f9760fe4088306c8ba628578bb2542c625cb783d0921b456957276af8ab8a315e314d931e40d771432fc1741d50310a5bc4a8c542c364579420bb31d2321c2a43144886d0f22c64085504b8a61e53b0fe1bc4994614431c6310b18abf9230e2146428a110e1d46c8d112a122578fa0b5aee69c9094b09561cbd8672da5d9672ae096638a30fa2bc2b55106924a628578690ea124489430aa10e3f90318e494908bb0fa1e43921624a5f8935a51f)))
(br 105
(k 5 18 0x27a1620c4587329e6391e054a4a9b8c728c899031023445d8951422bc8b89690310a45d39)
(br 86
(k 9 28 0x1b251a6e11c9194710e4fc3496f11613cae9a225c8b8204b50aa1c42343985c92e818449250e22044d0b924c1945a8d20e24e83892a14312a318818e212e858a32466c81486514b2542048b21cbf0d91d428c4690a15f40c5194724645c998a10fe2cd3905a97e206858951a221c3a8850fe23ca71ca0b5172504908a12da2a51f2bc4d8af850a8211f5ac58c9b8d11364f50b23a4ec57d7d2a25855513b0751ec4589093636e2423aa160ea9889da5220c50cbf51c42c8112128607e4096a24214d0eaaf97b2ce4851f2529982a8831463445f89d0e220455c5aa6e258b68a0a162049489b0ae20cbd9332a28984dd3d13d1412e4b5aaa3443888710212e3a8aca6ea18ba27aca89ead2055152aa89723425d1307520c174358872b23443888108344cc995d12c252408712fd170750408a39723a8632f2a18d10aa1b43888d0d2274258a92a23284cd432ce28c42c5a89e8d628c258a92a28f84097e4c49b92910344c391750508e61e46894f15422e3496a286a38a30b51942d5132a22aa6c87115e3780a142d2123aa68aba2e4a49d82d4858a35351f1b22bc1cc29d551d4aea7e2aa2aeac87125259cad93b17e136545131469c8069485435545542a97e5742b22e43d81f30a2d5432ba3a91348c10e0a69e88b1728f96126256c0d65fa060b94eca324244c554988268d92064842389097d25c988689310e51f0de0732352342c44c1346c84b21c189611a2204999230a956c46a8e0a947d3f0d904740c9b054aae57a4a394c7)
(br 139
(k 0 0 0x0)
(br 66
(k 7 35 0x43851494a30e2054ae8932469897f1ca54943092434a485923a4f44a838838b2a908a3aa22344c469112628791020b30fa15c5d94707f4e443843a7625c4488d28cd103894b5c42a5312565444b8b50f22345d9212bc176174d10ee4ac3a91d15e2d4858892ae4e4908510fa254910a189309619c2395112e17c4689d96651c488630ea44c439a240c579210b51a4448832722a54d47c508a7)
(k 9 28 0x24245891039a3e4b4484872ecbf26626c24654823e9d95222c3d89a56c8982698a26cc70bf24c23e3885124255c4d8751ca3484ecbf3640b557c9124224c98a060ee23e6389313640c3a8e51b24084384893d47c6c84b2ae17c3489b0e616a9188b0ee20ca794b42c4f4639a21a22ecb307d1ca5381c53705502a912234c51221fc4a89d1031c472a3e1ca3a89bac212a5d4b395728a9684b90e07e299030f21c51f2ba055555212624744689110d27496847d5f2a2524c195527a23a9d9292625856509ba063a9451ca638242629472522ec18a8f8e6394bf36427a1d4a598711a2e43f8d92aa2aa40c5547c4a9451caa682a50b054926364c709667c9b93325612d42d0323a2ecbba7e05c43898a1fd1f13b40c5d9522443c85111309d829ac65488906553451c510de8f8932fc728950bb18a3949d0ea475390314a5a3e4dd430fe2343648110e23e5c96602a45c92d175430922744a87910253498a3e0548fa2745c87912a40c57c8147c23e4b93742c8985f09c95242d472fc286628fe5a81d44a8e21745a87f2bc09726e1ec9d88957c438b31222e4248c728e8f87114b2ba4c495a16514d109490301107140cac8b4a421723aae22423787f47c469610859592441f8b94ec4097d29623c5d9652d6474a6a065248981685110325c4ecb5aae4b4a392126e22c94a7e07d13b176298550e2244a917222ca59872065ec15214d630a26ccbda168f83885a97142c4694d24cbf028ac655c3b90e1521524cca693d40c05358c899522162047315f4ec4688747c3a88f825c9342c57c9ba065c840c4697e3149d0730512e44882d10e3888b14d15f28e11c2a9452b65dc9989d27e1f97663813a3e9550f655cbb93f25225c2e8790e609118a1cc9d02a3948e8970ba4a4710812d4bf1766c817631d5f2761c51f07f3644981ccb518e8593f3442e28f8c70f22d49d8911a25784ed0310b2aa3153721a50d2b494a3))))))))))))))
(br 137
(br 129
(br 101
(br 103
(k 9 33 0x9290e1af27213918d4723e69c9f85696d59ce189cb0e378a2a8266ca58a094626a928771a2264af0851a452c9f0428a113e52c68a72474a09250b62347d0c557c1331871bc532bc485250c20f23a87b12521c1e499139344408690fe4b8a3a3223c41c15e8390a5dc4b8811a22b4ab0a2895242594aa899282a891908d2c45152511e27c28a2ac8d2841c5392448b89a93f2da1a4c392b0c254c3e95910213924a4d4a790114f12c9798706741c7d1325594712512218aa78630fe15c195410861dc1f4b12660fe9784047d41cba87915a1562f92127c12a15a22a820ce54ca691b25e4f483a9e28aac84c8ba20e9284c922156908928fe12e2ad3312527251c6307d0ce398d58c214251cdb08f9b651c2eace14119c9290161caf0c513f122558ad0ba484baa2e1470cec895f12e0fa5593d232484a098724a24a308730c8a721624cd3f242514baa2e13e51c8d23c13ea084e44532e338a091e20e3f83e8be28e3091927a4842984fcab4940c55307d4042b8ad0e65195207d10c214ae91f2664949c89c98a1325487f07941c4e57512548461d3f15f15ca31071a43d83c8a923c515170e65e8b495f0f24bc8d9012da4649897b1695941f5352a22545188f1015d44fd450b1952558488fe0ce1fc3bb2e57412e48a421225e836c972b44397e06f1022143d85d1423444c99b1354ac178ad13f24447c4093f2a44fc3ea024d48e83f2b257c37ac6534c49612565f4569332625142285d1325d490a8e4b82a54730e3144fc7f23c2f858c970972aa51c8f92f57c9097523618c6904092b27248480987132244972fc08f0e65497d09e1bc3b9970a925d3f45c1b12453f46423c45c731e418a65c548450ba4844c92e17c3c97528c28d0707f18a1542385d2620973141ac55282508d10a12c41fc991072022856708ea0e4643a95f28c25cad1212441dc632bcb5)
(br 109
(k 8 24 0x4fca394f2be4949a94508fa722d44689995221caf87b4dc1649f87d11e65c97092952bb8688fe11b4dd191391dc4d85589b89b2d4245510e208e4295f0ae47c478579521ecbb87f4bc25c2b95112a2c4528771561d443aae0a953c8c93d2a257c808670b52b4c7854a7e474b792f1628382bd2f0ce5dc2a44296b29e2343f9752ba26ea89772428f899aae2fc5288395f4944e46f0ee21c4fc5685923a1bc3d933262284a392e4f847c9b93e4749c87914a1ccc503894a4642fd3926a2043e88916c264bf1364dc16c970974cc468ad24a19c0d9521331325287d32a4655d09797e25c5293e2661f8655511441f4929334842646f09b93e2144b9210452344085517e28a928a28c221c37a9a08f2a44089110a1e4528871325083f8ea0a51325489b3142144c8489521224d8c52d4c7)
(br 139
(br 82
(k 8 22 0xd30c524a0f29c95d25c5156f09755c34d3723e18a9884da5e1314e4379752d654c318ab2fc234770bb4640f24b9521165a97e43922474b596f28e26c5688d0973148f8bb0aa2d46c8a92326384e45489123a5051f2de65c3b91910157d330459525743a845a322c44388d18a2446c91e15f09b2d4244d30912a48f94725c23c630970fc25cbb26606cc18478969f82d8bf0de25ca29972be26c2ac37a664e4e50c72ea2b42347118a5048e92509157c8c84e4bb2144389c84b957112a297932a234b58428791761ed2f06f0bc474912324942444b8bb2ea439a627e1526988e9335e42a57513721456ad20a290a699330b126e548ad22c9f)
(k 9 28 0x534629210ce1c46882d4111a616a6292e1e44584889b31e1e44594205f244d90698f619c4b8b556434c6c9752044789514f394ab11607d2425ac4593e29a7298a102c784884e54825cd30b53949084c94222c3c84c9b24657d04d83e8be5592f1a23b805f204970de558b531e09c2588b41c18a728911a6364688a107ea38b595918a3445085489928e1bcba89b1164f91a0950d622c910f225c379760be1e49b81eca90bb26d450de394688771b22d45d08f0ba9392a4be8b4ad62649983e8f22041f446881266214cca425743793e63829e5592f2426989f0f222c2e94718e438728b509f2a45595a09093e13e929451326842445d2ea254564bb16b404c78e52a411cb52fa2b4bf02e8bf242314468952a4ae8489020fc2b8ab0c511a574a391e27e37851cab93e28ea288133657cc884f88157427d1909f18b4748c93d2421acb3ad26982be1cab251c4090e15210e699b21ab27cb98ab0de3641bcd341c2ba698a918a51c4db0e11e5a96211e204cd95515a2d45087b1363943384b08731c4b97d1cc1f4154911421d49c8951321224282f8fa2b2ca83791a0be2b93e2c4359a62ac39827c8c82726241c9786f09f484d321cc3827c7923c2fe57cca9ab18a2342f89b2e651cab93326e4f9834fc0d327c6288d1eca982715a458244ab0f217c5692539417cba94726e57cc391f0f24fc2d88b15663c3986388b23c7295209b1bc838732d427c1e5592a657c9f88f1ca63c2d86115a2a4398b111611e5a97e12212107d3569c96f0ccaae4e450a62464af89ca5e4f8b50d669848b0e1a623c4f43793e458732ea08f244e55acbd))
(br 85
(k 9 27 0x6f16f53c41caf27a928aaa562326283f94215f4d44d89130e5543ea0224a478a7a721224e4568c0a6a5045088f2a2405532ce3949926a1794d53f0fa16941d250af0b525caaa960e54f58716b364494b5a721ca53c570e519c27e4045896a3b8a78929ca4385a96b23c58d6716b34453d2b47407f15e2294d15a19c1fc4891941c9c9572de50447ad626d3314f0af54c1bc9110e67c2b56f2ce4ccaba420972723f92512255ca693f0e54cca592b0ee5042faee29e15e9991d27e26c4384b2ee244a095727a4649c9250de4f85094d4c41fc4d4ae919262728af0ce4844397e0a55acab85786d31408d2ae114908952be2156b24a59cc38a52c63e93d132184a92a60a919cbf15121c244d90552d49fa3e17e27a2d4a28ad3942d53909ca62ac94d1195dc4e54f2562324f8d126647d3709ca6e13f28c234272489a626c3f89f1425046295e18a36857a4a15e54a0e14a152428ee03e93e83a6a36e61c9f8961524084dc9f47c1f55715723c0fe27c3092527223c8089115e5497e26e202838839012c64ac569314d4258a51022a4bb95723e5a8154913652f)
(br 79
(k 9 27 0x4dc9a80bd244c71bc9a9832be47cb18548852642153f09134c34c34ca926c43a8e26a10a1229c8a69452da5543195f2a54710e4dc9589aa622a29f8a3aba262698fa1352bcaf91f12a34c3796329e4fc9b95d2564c49c8755042e29996309ca6a4c51f232654a79071e41bc4748e90a2a5452de1d4c198e2e62b8a088e1dccd95f08e98ebb88eaea47c9b95726221c5055d1512c62d2ae9411460d31bc4d9351e410a6385718a4d45489988e504af07d55c4cc770a3ae64f4315333164d4c1a0e18e8f8874e41a61fca91422b4519751624fc1625495e15228848a0226e8f840abe0f20ca4d4c7085244809072be2b55105e9228e9329783e8af0544854cd9917a25c52d1f14f58c348aa92229e4389aaea6242f51913d34c60c5ea829089093328215e9a84f0fe24221c9716b55c51d8f15f53c2bd1d1461572d2a3857a420ea4883e8ce1bc5d88731e8f88fa6e1464dd770792be9f8315390fec18d322c0fa5489a89c98e2944a96f0c71542a58d09928c9f84caae5d414a9c93f5752f09a8fa1bc9f86710e0de9c9b707d65c4ba8a2ec459212fc4bc57c244c725652c4f4bf28260c41d3f5144b8511020c6bb91f27248525)
(k 9 31 0x34c31c2a24c57111a528a108e2ec3987710228a5545e8ad086194990752c4929222a21f4388750e61dc5d88112a2848506397a3f8244af26eaf84298a4d44e49b0a332a6c813331c912f48f0a50af2be314991768f87b1bc5e48f94f0e54dcaf88d0794d42d22948daf255cb08bb26a8c88f96131e234458e511e55c5d8bd4c44f49ca8217a958528d30d117a5043eaa22041e42f9252be4c89513947c5084a81c4910bb2344294a2843687f2bc15a4293610a2bc8f26a9784c8699a5244c795928a1543e8951872bc369250fe2049a97e08b132132a095d08b344ad11e2ec3e9250a534c3f9b20a2a0e254afa5e1b28e86ca4a23c2351f0d92de9a89b2325890e14f2f48c93512e23c4588395e9084dcaf20265cb397714612cb69591022945d88f06991e2f4b193315a2ec5798e1352bc4d9621626295706f1362b48083318a1fc5d88130612caf8bd41cb51312724943a8b198a08d2ba3793918aa38578fe0af294771516549a8264c7364264b51222f4688370f61b4dc8d91bc428b510223aca9b732e32ab388911a12cbb8951426985184c95e23c318ae0b52bcb118747cc195f1b928a1d5072aeb58a9))))))
(br 131
(br 98
(k 9 30 0x409025c93327a152a28732a64e4c885494a9293723649c27c558bb4bc2044bd3913a2ec72a9a07928c4099e14a4f45c96f2be4bc67812e8b85f29a9292f2ec6113351c1f55507d0b52e472a6a16a494728bb46425c638bb1562e4428cf1ca8e86383d96a634349451b2288bc8a39354cc8d92725e1024bc3c9474745b46f1b22326988d09f24c638559b613e5d84f8bb2941c49992f0fe36c5da720650f64f8c70b213cb695d0962143791d1a667aa214a0e63944f88114a554a391922e548610a54745e8750cf2d45d91e09f2a46c95d11623a5c8e50de2945e8a30ea2ec928b522e4d83384e52528e4d47123649c9e827a664643a91d08e8f22e43a89f1565181bd5139424a8e9511ca1d44f89b17646c939330ba464850ab13e45899b022d4af04c9b2079176528a7a3a27c59c518aa322348671522d44ec732b6079295732969c8979915e46355f09922e2d43497b17b4cc429792e257d551391521a4b597932a5d45a94553428c0fe5593629a548bb5a413e2645589d1b69cb0228a5c84d85d93e28c698999562953519e26613c458b52bca107d19e16a33caf15627227c9708b5c4a8851caf07d36cab8558929b62bc4989c8a66841a93e06d27c57a3227a0fa3387a0fa5a9520de36c679630af1e43384c92e5451d12511e2d4468990929391124641e8710ce5447d28a1ec3989927c4e4751360e64b9460672bcd309b15e7282e97215e28ca52c41f45589b15b2d4518548b551cb795304f9b646c8b84f9163a8d911734c26c3e98e16227cbd03e92e31cb78b213e2ac8b8852de54cb909311e28c2d92723266cc386f22e2aca395333c4d42acd328e30634d3922e28c6ca3a13e36cbb09319e2969b96b2c61729e8a3a3a46c698b59332ac0cf4d56b2c6564ad9375b424c5907d60c93827ccf4942baa394f4e42729284d96a1f4ad88b2d66644f56d28ea98bb2bd21)
(br 99
(k 9 29 0x931d4389634645489d92f1c4b58a124e34cbd0bd60c4b89b8bf84b4ec0d88513b2d42993e17a2329d87614b11e4984b25e1d49389b28c4ec4d8ce06f1369795a15126c548b55ec13e5753b2665449387f03e0fcb994b1a65ac9a8a50dead8999252e64dca590123a12c378a8a321266c87524234d710bd08309b4ec9f0761bc27c2844ed39202474aa98b4bcad94b04e0d626c3f09223c2995e2d627cad06f3444ec6718c1e427ca917210c338752e61bc698ae0790792d4a886713a498b626e2f44e54f46c0ce23d3b2a626c5686320424c1364991926a27d3b0b38f22a423d510862b418caf24e5ed5309313e518c382bc930969d9272e634ca591b56c52c8dad62322769794b12e28c2f876126509322ea12e4989904991e2e4508ad2f625c12c990bec389d0498f24ec1985312e4f88c97f24a5bcc397312e4bc54ac614a158aa8762763589e9255ac4ec6f1a68b88b92523217a498a89722a44ec9b8a927c9a89d0af11e4743793315a27c9a91b4848d0569221f4a88d10af2e44c93910a2f24e81d96a0d624ca106b23c938464929262045a87f336264ad82ee449268d8b911e07c28cad2a42329d8a927a5545097b08618c5787310654447b0e0b5a96358b907645c4c89d0fe152979a629616a9d93e0d15448d91904f2745456d0b9284b985309f18c378508d628c494bd24e34c4b024c8f24a548590ce1d48d8d11062f450819c7d28c264b903991e264b513a2d99e38627cbb09d27a1840f8890be61cba8a527259c6791b0fe2b44e43084fa424744ed1923c9385154114a07c9b07d25c4e44f8ad0fa264aa96514a9288e84f8fa5c84e4612844943087d14aae8529761322f2549351272149096d13a1548c96a2365cc408a526e10a2949f17361c5d45514f25c5d8ad5442d4489191bcdb)
(br 103
(br 90
(k 8 27 0x2d2929210688812c24044051b4ec535252ba484a092746446d392aa554a68b10de296bc9121463c87f1020fe4783f9322e6ad82a9420f23e82b47916c6d827c731ec4e45688f142514b791d0f62b6b9899025a963fa3609f1f451c810f2264568a12741643e97227228d274d449c36d3961cb183d81f47b122ad88528a5bcbb9170d6272485471063360d87f2ce58ca58aa9252ce2148b96328eb58b1a5e204259a62f24bc8093b28e0e6474ba9694d42744f0488e628d27056a4ec384e87d34c348b907d58d5f15f1274044f91d1b624c1bc2bc590f6474408d34d423a4489d0b64c81991e2e4568498b95d4ab01ec8f17a2650114258c5b4930d251c5049c927276488db07f2424f8b90d32aca9)
(k 9 30 0x4888d9521e4b199d0462743c88d0e214c319670ee1ec6448f19caf84f94b24a39846c7d09d1bc358810e21e45e80623eaa24f43c8bd2025485591e272c383da42518bc83e946438494712a2b28b388f1d423c952c41f47f09393a19c2f8850aa1cc559550fe50483093a726882c48e89f10a2ad4513a4d49094217a1469c95126a2ac3995a1520aa1fc9110a498a293524a2acb90ab0ab0f65048d95528e2a4438851024889513a1dc3f89a9721cc419a625e12f2ac49a7217424d470a94f44e455a3a2e693824cab494568688552965ac22469a4a24a8c9271ac3a8404a918b4e45154b0ea474a988328e1e42e93b13b5ec1e4a32ea2f2b482b1720d65695b4d455434c2e64e9564f4aaa72464590a9b1249ca78590762745c9670ab6d4cf94715a14c9997b2b69080ce0e4550d6282519892acad89aa7626aa38d10a62b42e8992845643786b1a22969290a06f037a42a3a822423986b2324742e8a310a10a4c89aafe0d353d391452326897314f276928c1ade49d1b2bc236142a38db4e4bc9552964f44f9172664bc404ab057a4e928b92be2ca8c850a6a2761471268da6a4944084b13e1ec494ab15a156b395f1474646d93a146478504bd11e24a568a094224a938810f22ac2bc9d0af53c9989f4855d))
(br 109
(k 7 30 0x8f0fe228a54944889530e5bc1e4479164fc3387707925c14f4944891e4fc9d08f2c411e549270ee25c5886e0fe5e4d10d159c2a52f0a527c2a4a10830fe2981f89f28e4fc9793b06a5545084726a5bc5496a12527cb92ec378990e61f44989b)
(br 105
(k 8 37 0x14f14f0871643e9511a224e0e25795127212cab1024d421c3e97229e554ba9450deb3a5e26a4c88b05f25c25c25c3595e3448d9675ac52c9093923a4d457b1617623a3f91b2724844b9421763b84e44c937296214ab1724d48c9210c65ad7704e490957122284af85b0965e87b25e294870a92ec176439a229e4b88b27e0d6a58772d6a3862c4b83f1b2ac89d05097617a3f9371564649f8b91a2274a50b9264548558be19c2e4770bb20425cb10bd1363794713d5ad1713d11a364548e520220c3c8531762d62e94726a22c4089d1421844c91e2455523a404b39392c64849393727e55cc597b1a752c4087708656c1d91b0b614c5d89292f28a344a09632024dc42abe1565c8730af2c44188b14217423c2e9362d6a397709645cb5)
(k 9 34 0x6b0470995ac2593f23a56c9d8488908e5514549568c92f2720a95044d87925e4848e91b2bc728790af53c548e22b41f48b5b43165144655d0c20fc7283e9321215147293b2145695e24a2b49093912a4bca324c1260c65592f0fe2a58b14528c59d7512a2b44291a09128c5b4a923a4955504f07d3948dabe36408a978532ec2ac5545593e2ec7b09f1251ca4f44f4951065c5192024e4590729565084642bc729632aa929012725ac5092127d7b14f0214ab1bc809211162b44c85d2bd272f410aaf8a945c3388b93b0558ad2a43787d0ad28a234aa8852bc2ad5f06b0fa7283e93e2324c8529172de63c4955f5ec4bc808e50f625e4e4a79762642ea4e10a4d83582aa5e6c97a127294499192d214a9c8e513227c458812422c8a113a1012364748c97a2bc9d8a09560fe2ec97abe1b222c7288913a2b4579392422052515507f1f49f28c14511d494af1161543289f1762547297a284408a522e5890e0be3b8438be81bd27152ac88d28e1569086913618c3d8872ea27621cd922e0a628e4e5172425d49285f0531a45597d32a6ac4692708a21cbb0d92322844389f1525282ed3b46c4cce50a95ac1223e88b0a52a4af2f445c3789f1161f45284495e1e43f092a32394589411b245c509262643989d23c0f68b92e16b0e52ba5149c87926e1845094a09f294a317b5f428d470a924c2acaf04792132a57890946504485011ca2ed19024c9da32579321ca156be97714a9397a2e43b8972d41ed511270bb058a6e579272ea10a5a858a4a8c8488bb1192d492a820a2922558b115eb488c85c92e4685585595e4bc4bc8754425e1ecb52a24951d12f1762f4929b21621565649b96934e6cc9294d1322c4ad977176938932f645c9d9474e42b29c94268935))))))
(br 141
(br 61
(k 8 32 0xa116248893848abe2728091d242464b51272c65549d91d26a3989d84b9225689289e24e2b89383992e4e8db1221ccb524215c4283f0e21dc4e9732de13c5e91d65c11e2d8c29222b427a5e25e15d28d4719c06f24451a4e3f85886115a25c4d48f21c2441b8a126a204208550b52a4278570ee21c2586734e65c5887f34c1f4aa92b28e2841d48f3141a506e9396a2b46985309e05c3f8672e21dc438be23212e548ad0a92f4338871a43144b89129e284398a915a1fc339260ad0992442b4b52be16a9581c93a26a8e92e4bcb933c5293711626c21cbb)
(br 103
(br 81
(k 8 25 0x2b96b2764bcbd15a274a38c2895a325784eaea17e4c83a858a8a284ba8994042755f1771fc468c52aa27e4bc12d274c42451d13928e31c438ad4d457c9f8afa3e9284c8b692b09a95ea08910ea23c5f93a3444a8bd1452146295508d47426a9c93b336474b59454946d12f24e28aa387f09111e8c8a2abe2724ad35091474790a088731cc388524a23e5895f12e15c3f89304723e4484c8be322478b58e625424a3398a13549cbf1392b4a905e8c24952115b2be474aa89309312e4743f89c96949c408b10ea272ae8a3a5e3e83ea3e07623c9786b5ac1cc9898a1271521d47d17c49c8e89515a1d43987f2bcb5)
(k 9 35 0x28e14c6f24a344af3369c9792a25cc9793149c9090a0ec218812324d410a938fe23449c9c8710d25049a8bd0ea11e2350124250831c8f2a41fc46b2e056c397706da4e464a891f26a234408a929e0ec9705a8d62584089716c2d41d4af2746286d85d0b612c408a92e406b2425789d2146d88926a2042183b09616ca080db1f50123ca90812e4870910938d65a96227234c4b9632aa69ccb9771722a4578e60b923a1ccb511e1f4515512da4649a94108f2746885e8de1dc4a8a107d21c9308924e2e44b88d2aa5b4699011274948e9212324d4214c52822c449406da5ea094f31c3988d23c61cb112e548ce1262449d9250ce5ac4086f2e21d48e8929b634cbf01fc6b2141e4b118e16c31ca397225e49892a324d41b611c2f9410ee254328730fe3e89c94729e4949588092e0ce298c72bc4989117a5486987323a2f46398a0912724045b0e624ca097517a1643a91d23c10e5492b23a314aa85f0d257c9f87723e25c404db0fe2e4bf09890a1d4af91911e4949a8c557410a699421a61d4a2835a3a4042f857a4e12e4047309624449848a3225416cbf09747c49c9a94d2aa4743b8c728e4784a95211d1ccc52d451416468a721e45f8652562c434d7b0b92d42a2499221222d45c89c8ea3993a4c84c88523a0c663857a621a206f254988a790a23d5117e57c548990b648869093a722fc3a8b11269285497214f15225caf90e1a43f8a111f142578494af14223c9127467c23e579552dab48371221bc731971222bc31c7f0be2043484b9725ec1d415e378790d25bc2f88f18c3f8b91324045488149cb50a88c71bcc38bf2962a44d4b5484ad))
(br 109
(k 8 29 0x9c8972fc2844885f9520fc318a549ca385a4a94dca28610fa3449785d88d0fe55c488ea204588a69392a210c8088921c1f92f0de1fc3c94d34a194ab8989392d653caa8b90b2a283708e1dc16c9394f2aa0fc970a92721f4ab8751224e97e574990aa852a6247c1f86f0ea644b08810ee2bc2bc472321f4398b12fca391d1765a89b98725e21c2b8772ee19ca38b123e55c9309910e4749a93912e2bc8c8852ce4784c98a1372ae51d1f16a908a695d29e4e4574a7a8e132979572da654c3897ad628e4789b92f55413229a938c50d25ecb6a721f51f08f06526535027535264aa87d1222d4528551771fcc794f07f07f265010bb55c4dc9ca4e2a24085691a4ec4dc9da3229a2b52150424c8f9270e269c9c96b2ee28a2d4d386f31a4049b9414bd310b547417b53d41494c7)
(k 9 32 0x14f0c48548264a794124d514e45698e2e44585496a1329b8a310656cc196d29a68cc399f31cbfa322a28e824c993069a92b18749c2bd6f16b24e23c970be2962ba12623c518ad4d4a78a7a4e234c724214a458a08de2726ca3e28253cbb057a72484408a526a17c4b92b31428c24caf2c42d2a78b915b09960ccd95511e20caf1365bc5889717669821c5b58f31c8c84cafe5ac23cb51355542f84992e67c629af26e2c4b78bb4ec31c8c9a24fd47028cc38d32653712e31cc595518f55ccf9af2fe26a5a88324a3143649c8b915e2749a86f15a1dd3f13f53c264b12d623c5d97e17623a3654757c47417a6986312a4382d9521cc50821caf2d2568418ce23a6c89b9394d434c5f96a1dc5c89385f4a38870d62948e96b1bcaf91f2f45487f17212ca308d0af2944747f16a47c21d390993645486724c2f49b0af2ec2722d4bd17224c5454f2d65e44e8a920226c058bb2be17c8509915e1265a8d91a62ec8f0bf3142142854f16a5146290113916a2a260c5e95e26c5485e8af0d255c9318a2e4991021460b2388912e65a46c8a928a27250881155404ca9871762025a97929449cb09352e228cc39951725b4549012b42aa2aa529394d4294912021012649a8a12765c4b68bb5142d4b905d94a6c84385d14a5482a45aa6a4081842a4a355460d451725e869951535410ad2ba2ec8d17d11a17e5d44797908734d4f26a1225a843b0e16a23d6d0b53151d05e92615123e5e4b88a527228c935ac23cd338660c23a504932aa5c45685724e5f8c194161c438bba762f2d38379635cc2a24994d55c18a5aa6e9898e1a61a62d48e97e26c4d51f0872ec518c514f364b10ae8b1048932a29952ea5343a83795a1625a95e1372d2579872e62b433877202204468b92be428bb3452f))))
(br 146
(br 71
(k 9 27 0x4bc57ccf0d62d43f88b1362bcbd91918a4d49f8628bb0e626c2e93514a2fc970bf3361569798b1393146982c4811163146995f0ba62d8d12e2be67856ab663cbd89b1ca93834c4399e2f47b05795633d6b0af24c33d3b01ca3e9565f91917634c4888724e1ec4baae25e2be43939276033a7662d5717647d3f1364846793e0e527e09cbd0333144e89915b09609f20c8113f2ac2ac8b0e51a4644af97b5ac1fc5d0c631422c7293f24e1cad58872f656c5a89d1f41f44587e5f8938b21562443588b13a1641f8ad0be18c971270be1a45e8ad2ea5f4628aa902678564bb1ca468ad92f27e57c7289d2f609c3f86b1326843d97d11d46422d271cc2fc9f9a123a5f962164a083f15a2643887b13f27c2f86318a1f44b88c99e2341ca8c8e6378628cf1191cc930970f21767289d31e4bc9b13b1562b44d8b8a3252a2e12e55cbd95f15f33c4d9350ee4648e8439766d8c487117e2343284f93a2042a94110e1172a57b0c528c33c8e93b2aa9a8ba96a0a936cbb0b51524d84d92213693824cc524e5e84e93513622eaa9870b26242d91d2962b4a505fa5e24caf12714f4ecd30911bd27c8e8af26a4cca58db464c7)
(br 86
(k 8 30 0x5c433c5f12f12f33c6bd171172aca5863aae13ebd893abe12e49c6395e0be3948d1ac5f849d9313f28c2d52f15b4cc5057b0a94ec1729389f17a2ec7b1270f62ec5e8ab0be294d089f1268b897ad60c72a5572969882f89726c1525549c89313e36cd09352c218e25c3889d3426bcb897218e5286393624e908b10c73446b17ebf94f1412a657c3993a5c43a88d2664fc3c88529aab83395e1bc49cb51623443d92f17a28c4b82ae638bd0f64f81ac9734e5dcc399e18e97ad61692a49a9712661bcc79532fe1ecb591d16257c25c9f1b2458938a926a28c4b8b10f65d8978fe19e48833c9724c12eafa9624227c4c8631a22346c89106733cab06f1020bf5c4a69a11562c4908d15ac49a2e2951f)
(br 66
(k 8 22 0x8fad68ba6257ca992f0a910e294b49a617a514729690ce20c9116a0fa3b86292e2625c84ba4e05aa2e25d315844c44b8c22764bcb5867176274528c50bb27c3b86292e5789384fa2e908359021762f4d90bd1266882ecaf36c26c438909b64e4998bb0be4ec4b862aee1b64bd4f06d97693890ab665c49d7b16f1a6154bd89329e18755d3b13a2aead84f8a61a62e46709f5ac8fa2e2764846897123a63cbb9331b62bd192966389392f2be2a40ba5793f2d44bc690af19c25c55a2e1563b8b08931841c4308c52d249c7d12136c5849d0b5264438485631a62ee49d2b0d3474b9054895972388992aa14421c498ab11a184378a324434cbd0a94857109713b0a9314ada2e2bc9f98f0ee21c4985a94524234c8e97227293a6224e5848106b344cf)
(k 9 28 0x31c9394f0c729e25657857a722944086b0af2ac4c4d12ae4e86389f0c725d1709c9a631c459272f434c9598a0d12bc52831d392f42c4c51b63c86293524e28a6993913b56c5788b15652c4e52b04b33c1a6be88126a24ca58ab1b69f8bc862a72b497e0c71229caaa26a0a54e4c70f68f8a088304e98e4fc4589711a4f4558250d222e47cc50ee4f83d93618e4881f49f0ee4d44d9a60fa20c4997a04fae64bc7d0d222c504db036c7d51531145244bf016c8323e15c3b96b27652c5597e31ca50b11063152b06725624c4f8a52bc1f4369025484f83999e17ebb8db09f2f44991f09118c34cc70c75ec26a5f87b156528af0a799e13e5f92e097a6a988579621ac44b4a2f28c89589c94d0f633cdb22e4bd270c70e6548bc93603d18e4b89f22e2fcc52d42ac8b86b23e1749397d26a1cc3d89318a18a5289b1a21a631c1e89318a4ac5487b2f45a9b20fe2be579ca18a629311722be9f97e232314498de1725884f96a29424caf019cb59565f88e0ca9a8628f62d63f862a5e26c4fc972a61ca4385f4b533c56caf9750be6cc398af15f2de5cc5c97f2ae2f4ab10e5e49887b25e37e4fcadaa6938978ab2aa394294a913e3b8294c508e2ac3086f09149ca68b11361ec5e8872ec33d2112f24e4d44d8a51622ec439b212b49cd10a293e474999530de2746795b29626c578912424e4c716b14d2aca08bf3124d4379bb17654c578558ee4fc57d4b31e0ee4992f10e364688a592f31cd58bb8629562ea2445793531ccf15f102484488a531e504c38d90ee344498872a6624678f60de21c578c75ec2ed2747ca3))))
(br 151
(br 86
(k 8 26 0x2a45a8d912716b1b65a8930f64ac5d8ab0a919c58831c678bf0f25a5952aa51c4caa20b531d3710e1326ca6a1424289d9332942d29e96d2446888093704d96a1cc6893a16ac689114a23418e4caa213a338851520de2d44c9b29885a89b2be16a6c8a52d28b85ac9a98e3448b93f15e33c4f89a96a8e8549b62d4b68cf13e6385b12628c4393b2560db18c4d52b2fc33c638fe1ec5584d4bf0e628c5287b3642fcb132e15119ed98ab2d651cbd0c726a5b45a9360bd4cc5a94f0872fc3d8b12ec5442ecc73442a45f97d45c31c9a8a79332946d8d116a2c43d8ab18516a5f8cf49d39)
(br 76
(k 9 28 0x1529c93523a2d4a38a31720471224e8a79392d62449d85594a5484dca31e43491709112647caf8c511e27c8096b1465a84893530e49c430a32e445cd30a31a68e97e9d8b51522442b867162284478a30e624cb38b923a27cb59472bc2aa9c96923a23caf8af31e254428a921c214d113931e2022d97a1a62d4db9a732e6ac9a8a931621c9393713e3141a2579564ec8b8d618a1a68b8b51ec16a1d44f85e9a65786727616a6288114a4d427cb90ee28c478871b64d86d8bd08719c5f93b0fa2e4448a50ea61c4ec4e531163514c509b1525789c90a4742ce2593b13b474d30a92ae6544e53b0d34756b06da8a2fc518d11422f45aa021a136c9d90110e2049113911d624555311454ec244812d228aa0828c9b4d5510578db4e44189f26a1225f84d97a2e42d84d9350af36cb557414727aa0a6a2ae628912764e89a84da621bc43a4e6385186289b0fe19c2d90131c5096b0d345c26ca916257c9a9271562d48f86b0f66c89c9452822740de579a64f42ce57a022045445a8d14c44c4a3a6a2aa4c4a29523141dcd94ac1f42ac9593b0ee5785587b1024d4399a620c34c3b96a0ee2f48f0a92fc19c174d328247440a2e1472a48b88507d274508931722d4c511d26aaf8959471264384f4db1a621c3d88f28e4052703398a6243f85f1261cc5e8af10e2fcaf93524e2045a94616b4e46d85aa825cc8e92731ccf)
(k 9 25 0x26a5589f1932f45083b9522c4468b798aaeaa26295f26a62c2d52b1625acab86e0ee8f817e4e88d1223e8ce29a2bcaf8ae2724048eace17a4ad470afa82314aea4e0910de51d412ec28e57a660488a911a5e9371ac4994d07613e2585b139139554bc96f2d25149ea762a28e9890bb4d42f52731c2aa2c48e87f0ae5e9360de176638a921c4d4a09372ba49c8f95f0fe2d45592b1366c812a558b52bc49c339365aca392b176156438bea3a15e8f95f11a6887b02e91a2ba9a86890a57c214c5152276106a3a662b24cd2709d95e2a49994131c61c9389595e5a83e97e67893814a24caf2ac159472d64ecbd0d616c3087b0c52d4378db22e17a21c3789d096204184db2ec6c89c86718a1414e53b2be2b293852a021b24e86c8de2becd8af0ab15f2c4bb03e956b591d031a765a8a09b65f82fd274d42ec16cbf34c2fc314548b50e6358af10e13134c529360834ec5b0a52a28092702993e16c378874d42b2378471066e4ca95734e5343e98b30e2bcc18bf29e21c8b85b64c27c4383f03e1a43091730e2342d8bf2ec2a4998b896d5049d86f36cc716d0a6ab2315172ba274be8a31312342c5512be34c23416ca931c4048717520453480a4e09145d3d13918e9a85a87d16217c3484b2ea28c33a8e22e4ed1d0308808fa548c510657c3b95d1422fcdb33c8f)))
(br 156
(br 86
(k 8 23 0x13209927c5ed172da1d4c712628c3d88b0fe10e5d8a895611f31c28263aa24eca993f2da6d84d962031891534a997b36c9891d2ba24c728498fe4ec27d170ea294bf05510e10a578c72da1d4cf0a382ce3895e678e51b228e63863a6e23d511bc27c534cf0f21fc9f9371462746c83c97e2bc5d91d156574b5051a8e32e5dc0de9091f132638730fe23e5487b25667853ccf23e9985f9622ac1e4a513636431cbb1160ce9fa6a08f94727654c9887f2bc5895726ea88b518e6886db3660cc72ee54c5287f1b228c4b89b25622c5d9170f626a588529563941ec4c88b1524d46d8d90db31c4d8bb2d428c638a7a2e33cbd05295626418c8b16a4ac6d8a0a3e11e6786da6a5f86d8af4dd27)
(br 77
(k 6 23 0x22e23cb38a3264ada8e4c4cf8af26a5645295308f15e4993f1b61b6938870672ac31cd10cf93e61ca094f2f656c6c9530ee21c689271ec4b8bb)
(br 76
(k 9 26 0x15729e2c4c1aa22d4a98a7a3a4ac99838a8e34415e3e88f2ce2844a8852aa6245f8b50a34ac9899e28e394aa8cf2f40af53ccf5ec47c47c9896731224c47a8e21c31ca52a611e5ec9a8cf0d60ecdb0832d44c53f07d2ac404950c73642ac9888f9b65f8a096b4aca907d0db544a9a6e17e2ac33c9318e8b855c9897e284678678ce1f4478a308f1462d4a38872f631d531b2156688578d619ead85a9352fe28cad88f10a1ac398a114a4584597a17e8b85e8b50ee21ce093123e25c6d97f1b23d84d5414ad2715b11627c5585148ba625a4abad629421cc711d11d33d3b2aa50424e678c74d49b85789724e9583e91726221c33893aae23c579372fcd3071296294ad852aa24ec6f4528b129a6d49ea6626a294a288226695852b821ca2c51d14514a3492b2744f8cf27a0f4498750f622c2491d082214590a52246458135255428c3d86729a33c31d6b14d47c1f51d0a54ec55c9f0a6ad628d4705499e19c558ad93e22d330792c5310388fa1a64ad711ca2146c85f0d20b66393711755ca6852912604aa9a953c5a85f8ab18429a8f98723a4ac989770cf4fc9395726e294730a513e4fc9388b2ba214558bf16219e5a9b60d922e214c7284c5)
(k 8 28 0xa5a665b4cba3e4d4bbad656c958a511655c13512d3336652cb10cf2f4498d914224445867a3e624574a5ada5042da2447d2665045288097a5784194526a25c2663e98733ca95ac4cca8a7627643a8e0b115e1dd1f25621c6c8a517a558504cf28e9f8379675ec5fc678d90e621c7f0ab26656cb998712e5fc478af14a22c3da4e4dc18e9381f467a4e5042ac7b0962944389318e5ecb593b28e55d5d0cf2a4bf91d54c12e23e51c5e85f0f21fc5524e6792b11619e49c49c550ea4ac3f95e1ec49c5795628eab8a3a6e1dc6c8a52d421c8f97619b49c51ccf2565ecab93711f5ac9d89717631cd11350245272f656cc4955574908d918a2a44c4a554c8e92b2d60912ad1f15d19e4f89f8b54ecbf))))
(k 7 19 0xa95d4a881955124e5b5654c42a56918955427ea89171368e84c55113645cb49273444749887532a5d4a79172aa43849c8baba24c4d8b113e22e6785d90a10e548692be2549d1172629e8a11bca587b091234548ba90207b33c9f11721c4585a97616a4984e9560b55b5550c726c554bd16290816aa795e22c1cd1f27e15e5553310e0bf545950d24dc655690499312743d91f574558b107b2ec31c9b4d427c4c8b5131244e5)))))))
(br 114
(br 101
(br 85
(k 9 25 0x1122d92e1ac4d48f0f61fc2bd8f0b50a525c3907b2041fc910b09571dc278ae8fe262928a112207f26c810af0fe318a98f6af8af8a3272214ae84f0a323c9286712c23c5347f24c1f426a2295e13c4d52530e53d3b1452be58c163295534fc18aa9a9a2ba2bc5089130e66d9313f0ee928a7a5629e9c83ba763789f91d23241c262a9aae52c53d3913f4949d8a9a5619d7714b0f60ee9d86f136276b38c523253cbf9390ce4acbb88f4cc54cc793515e68cc388f0ae4e44e4abaee4aced9c30c4a42474a89573b670d4f18f64c338b18ee27e9293b60c549511fc909452ae4ec9c94b0ae0dc5b41dc390119b2958b52bc4ad6f058d775fd5307f19c1bc544b512b1fc970afa662ae578a9a325bd5d13b2ee52cafa4a1222c63e8a50262a46289b0ce15cafa9e2ba0fa4b8a5296184315190a10642848d0fc5dc1dd6723c26ea58c98ee53490890a5624c3783718d6b0c7aba2944845e8ad083a72509252ee52cab95111a26d4f27624a4899312528c4787721c16a2625b45b3862a4b3ae65ac9d92b2a655c9988d0aba7e1a49e96b25654c92a32272b785851964c16c998be80992e8c92218a18a378229523e816cc511a26c8713365c18a27abe8b85283e83e8962545193514a5486f1b22b4bf)
(k 8 27 0xa2a2e22e2029892e8ba3224425c2f163544af96a16c4293915a4dc3894a1352fc7d0632841bc2947711e4643a88126c22c45c7b2ec2b4a30a317e1324b9330bf23c56867176548af8568bf45c3187d0990fa548ae2bc05288ea38a12bc95856a9e1323e818ca52aa4c43e8791022444a94f22c1c4a31191541c89b037a9e5d85289124c08e52a2e4948711b0e645c3084b0c65ac3b8c727e0ac4789315d15e28c2497e4cc428a91172eca685d8bf11e2843e8a912626c7b24a4685498a2a215d0de6387917623e518770f69d863ad62ba9f88f11611e8c84883788f07a5292b2421e44656b0a32345684d9424fd4711911a5f856a4a2765a84948f2a414f2ec4590eaf89d8a3232494b58a93149984ec9b2ae28aa392b11d5b4c3850a7a2329988ea7214a26d3f08f2a421c45abe10e8f8488a52fc47c9094d24a57c8c98a8b97a17a21c7f))
(br 131
(k 9 31 0x4589911e1c4a3893202484518af02ed2551c4c9012ce594af953464b68278611b21e45c8a1146246af8bb4f40ab494afa764fc509522768d852d1d119404908a68e2234518a92aa9b89d90129a4f4a78a10fe23cbb92115699854a72272584a79590b54849e94d2ee57c928919764cd272f4a89350ab0478855ad210af5442bcb10852644b842a7613ea385d05493e284a895d2ae5a41ad3330653c2d8e22ae2aca308c93eaf85a9252ec176919331323985189f05f4ec4d838abe162558bb0b153c53d511b22844c90e15653c2f85d0e21a46c9470379562c4388a32bc4c85192e1565a93b54c51c9d9230ce5bc2788f0de5444b83f09a136508b50851f42d8690e610e5d8d91ec10a559192ae1f4a3855a764941cd2107d2d4468d91624098a30e378a126a0ec4e8ad06652c1bc3f0af23c5a88312626c258bb48ca68c7a761fc2b8b99670854eca593e15ebf891aae1694ed3f1532ae2ec9ba7246c18442939484464629572724d44f93f49463d3312553cc7)
(br 141
(k 7 24 0x1ec7d12e364bb88515a23c6384d46396a21c930bf1468c94d0a92329283e98a14647c5493249c17a2d44292715217c6293712e2c43d93b51cb59360bd21cbb059cbd18a1cc4da7613c1ecbb57c24c8b05a97a31933090ada23cbd95f16a49c4b8c517ea78628bb18e5c87f)
(k 9 31 0x3e8a50af1fc4f97a4c9570ce20c4a849a6a26e18e388c1a6a2748b07f1544b85e93610e27e4c9512d6a394b10614c3e9530fe1acc70ae1bc4b89f23c2bc4d90a1ec23a47c9b97a4fc4f93528c2a65196227628e9a95908e364a789b0fe998a39572564ec519330f654cc494f2aa5485086745c9385289d97a2741c445c4f9524d4ad14f49c3097e18e21cae935146099a7659c9f29e052aa91f08b54c988b12b426595024c8b2b4bf0c71842647b09f57cbc85b5390f625cbd89d97221c429271368ba9a04cc9f24254d3b26e4aca324653c8b8b595e26cc5099136284298510ce4c43089d12e314548af0fa2c4022c3ead65449898a57a7221c9f8a511a2fc4b89923257ca310217e48893972558398692624d45195f2462049d8ab32a61c4b87715e2e42b4a508d146638c52f21844f9761365a81cc9d85887d2a4a297b0771ec3f85b1b25f85692209f2b43d8ab2ae5148d0ad24c23d1905897e5781f49f2322e4b510e26c4c824c264af464b58d917645c9d84c9366386ca4e18e4285786852b2ac4782623893e4844088d08126428cb108715e47aae17610a5589e23e2624f89b0e428c5d8b11563d85589b2d651c9587b0fa1cc388bf1462bcd931427e548afae22be2b4b107b11e4d84798a66447c5c933574958aca7a2be3f827e9d9235c4589a1157664a587d1c45ecc0a5206f1562eca5a7e1f4b59590f64ac94b120f208f1cc5d9621a43e89109ea28bf85592293834a4791f15a65cb10fa14493a7213d2be55c912564fc13545252314d095d46451c428aca320ac1e94d09e1cccb857a4e24c23c9c93d07b1764d8b91625551715a136bd851a769085e45e4714642fd170c71fc5596b1622962e4c099729a49c3d8ab126564a92760e2bd83e8a22f6aa851abeb08638bb15608d484c524e2a4612f525))))
(br 108
(br 141
(br 181
(k 9 31 0x31c4d423c5187b314468638c22a42f8579060af264630bf22c4d9a3256a38850e619c5896f0ee34c3f95f23e27215eb3890a028095ea084b1454d43b94b15a6fc8f8a28d319c514aa8932fd371475d459c3711f28e4ac689015b4db98709967c5ec38a5259486819da32be2b52514115a51d5712508d1062663452913a2724c9712bc0bd114548352bc6296521a3483e91e0fa5289b9214045ec8690a63857cbc8c72ce47c5e93110a55ca5a6e2b58f1552c66acc698f2ca52c30257a8e23c948bf24a5dca8a3a03095f2ce554a5a6e4a5af2ee1dcc783736e12c1399f30e56c4288f1064d85e53718e604485472ca49410a639253561c52916943431d1d0836dc5054b13763c51d6732aa796e13b18e19c3992622c5897b16a3443b8d32be0a5a3aa295510a2a4b095124a23a4dd4f15a0fe2bd4118f4cc3185787751c51492abe5b82a4b718a1a29b8a52962c46986328e22c498be0418a1122a292126e4286711626e399332763796f41c18e3445a8aaa1a274b70b724c4d8ad27647c9b8b88d5aa215ea395b2825a461ca2aaa58c6e4aa9ab4dc4c43e97147c306554b728e47c5a87312258d0d0988d12bd2b4e434c5cc474d32bc59d8721a4d49d91f11e5895f09c8af34c9bb6e16d4dc698aa97a26c31c9126a2545686991e0bd2dd5f16205e5a8178bd15a244479462728f9521372629c94131e4349a8d31526281d46113511d15a5a4ca88111a214698371512f23fb3660c9483b87f19c1796e23c1cc7b18940415a404b757c1bc911a526e5e44dc9c9471a657c80a8a16e8683782f0855e49b8b3abe1c4468c54740deaaa3e3e834c569292be4ac5e96e5482bc19cb74e4428ad1524049b64c4dd6f09c84787d2a44c96e1414ac9315e28e1269c8de1394d4c72fd2f)
(br 91
(br 151
(k 8 24 0x5f4aa869acec199736247ca8a7256c2f53312753c544ad95724e31c49caaa02a08959415dc2cea2895a82af85057913a5a4be8bb17a5b4b18716540a5145265015049c84c90a314871312f24e53f163137584a78d33125a499b1e2821410c66ad010b21c4a882ed012c6ba9895144cd395c42147145daaa2663894124e2aa9c85d90e2aa4e5714a424c4a4672e2544b0957256404bc894aaa4dc1f4bf18aa38ca96925256818d3925658c378bf0bb854ae6a099517e4c8a0a3e256af8438711525d82ed954cc33643af218334c5f9332eea3a6a29e2642a469aaa174be8bca6a2721395cd453444e45f8591a6314871276542fc378c51a64d52b0872ec5144e4d12f45142fd014c424e5a94f26a5e55f43434c5142d55113256c9597310e42842a6e2a25e5310bc8c69f83d8d353c4dd3514729e9c84c9392b64fc5e95124c5f817a37a024c4588a10c24a4bb17d2e218c4c9373451d)
(br 95
(k 6 30 0xa0925322584b996d30661c9b88d0c252cad9792ae1dcc688f28a939011321f4c7893a9e2f6948bda3e4744753f060d3f0ee4183b0a932c198438f610c28c4f12b53c28cb50871a4478ad13aa3893)
(br 187
(k 7 22 0x26aaf8a3aaa34ca59572ca61c5052b12b28e47d3f0a0aaa5e8932721ccd79275046294723e24e958afada61c4acd12669b8939672569489ba9e41c4944948093924e6754115567c26d3525263883ab62425a5710478ad27e9292b17658ccd9012e24dc8fb1e15f2aa5b4c7a6e58c4395b0bd51c9495112126e4954f17641c615391371cc95a3a08e93210e63d472ae638732e210e8f8c3b0657d0d)
(k 9 26 0x21d3524a93894b1a5d893af6262544ad2662828f8632e213547cb3aaa14558c7d1554dc868c098f0ee6dcc39b12ea634b49252522ec5a4b8a8a56ca894b47417c6885aace4dc5093121a1f4a59872e256c9994f252474aa9574ac4ac64d373622a4869354fc05f49ca797510aa295515228299899a626dc5d9672564350107d136c78cb2ce29e5d8773061ec49863a020eeaf857cbb41c176638830f624c5484f19c31d3712728c9586309cb722a4184bd0772ec58d2910149cab892abe60caf069983264b488e97a57c57cc19692fa938bb4fc0fa428b514a49c58d250d124ae2842aea1634949593752c59c59d8521a52cb298b24a1dcc1a7215e294bb165450c70de1063b85794621c51527183252478308a91764e460d2734c49c20d2523a554b392b2c64ccc1971252af8af92b2aa4745693f38a4954b0578930fd371252aa4dc57849a56a7849c49a52c38528af0fa2241a6529870be23c6390616a218ce96214a3d93713f24a4e89c8938f65189288f26a53c9315a2c8aa9712a257c1f54129e6a4b496d155435910f426a1e89a94a4951f13f2be47c939bf15f26c60c6711a20c5d84186e0c6c3863a9e09b31c8f0959763784186f1522ec658370862741bc670c718c958960c24cc639370961f4688670bb1bc3b89e11e077274af19613c2194f0de12c529210c22349b8bb10e69831c8326e4984e85d94a26c7b1a418ea79250761dc5a8b286989e53caa87750418c6f25649c4349294157c4aca309959c4d49c8b51462ec5e84d89ca4e28cbaa4a2ce688639265c53f56d47))))
(br 61
(k 6 25 0x11e0870c222c8716c62a8e1e4264a3126116af8bb15a53c4bd2b2f613cbf0af9765282792f34c398a79364cc49cb518f4ec3f8d1)
(br 187
(k 7 22 0xbd1dcb38632fe1fcbb27256c9f9b328214abc93331e25e2b4a5a6a26a53d650bd26a8688b0ad34492854a0e0712665e88095a1dc4682b087184c093f0a534a434bc8d126a4989d0ad2842441329294f14211e5e880a1a4385727e4cca9176a398e25e494b792949c09cb513729e5ec939332c4af91f)
(k 9 31 0x8113924a26c4284f1762a48085f0bd23caf987294b7814b61ca5554af95126e2c51f17e11e2025e88b2f228228223c8097a2344a89d0af23a41c9911d26c215691f42944e4c732c196529422a2568b3976051504a28af1421c451551242628544b49574a434abfa4a22ca59795542944e49915a29e8e9674dc24a83ade1572de839012764dcb89552ceaf84c92516d5051f12512531c53cb48c511646a1a282282aa90d04b11a49cb789553c2a48f13a2b4062932639552724357f2de57c9091f0c232d251765f86591f07749cb293926e58a8e18e28cbc93121a47441d251422b428ea797e29e5043999615e688b508e95e5280e25ea720f44c4a514217a2948b1794dcc7850b0619c2825789e2144aca916a1ccc512a1e42788d31e20c9295e5ec3996f0672a44e8a118a61cc187710e1524785299617c378ad1622d4689364984e4af14a4ecd58772ce4dcc0859152234b787315a2c44dc31c418238b12fc478c51760ea2ec408b123e528ad0b1165472ce438a3a526544ecd10992ce49d5f16a4cd350fe20224c6585e8cb28e9c8a08cb6542f50d1394743157926a23a0a559d3934a49c518630a526e23c5e8cb2ea34c2c8670ca1d4629395044e4474934c461c514bd26286833a6a63849cc72b4998a385cc9395ea089faaa4dc34d672be26e3999509917a6548e97521a64c2586395a27449a9e2724d48f15561c1f44990a5bc4d449af2378699732be49c6288f15a19cab8c9a6e5a82822843bb3612cb99b126a57c3396f1bcab92726628c1bc8f30e2d46997624e28c9f92b0ae3141a64ac6f2f4c78ad0c528a498ca92b16a2b5351522ec21c7323a5f84988704397e32c5d8bd07728caf2662b4b10a3a824d41bcad16210ebc8b517e2ec99a3e04994a0de5899309318c5e9951291dc5454109117a4d527093184ab88ea6e24eaf95e2145d91f3452f)))))
(br 144
(br 91
(br 131
(k 8 23 0x1fca590e22e2b450a9e4dca3843843a823086f08720ccf9331b14fc24cb516b2162d45e88f0f626c28cb11963144e8fa17a26d3f554b89171395b4d28652fa5149396b0a927e9b89ca4632a4e8ad30a2aaba88ba7a80853cc516a10e6995b2962f43d85e9462ed1d0aa8aa9255049b90113d2b44e8d5a7210ea5927266a78770c6398504106b5a4a4dc299391ac8e95b00d52511a5e8cb11e2c4509360aa808b5a662729481264d82111e1748097a5a88e98a14114120d452aa1b4ba8ad266b88999252ecaf)
(k 9 30 0x34c53c5e84b14656c5d927574c88852e2274aa96b146a9b5e35eb6869a6a5dc0ee5156326a07d4ac559350de1ec419a62ed7f0c523c49c5da8e2fa2f49a97e24e2fd9f0b552c48c2ad354fcba8a293f47449d3d14104514160c5ea8a4f452d351472ecba95510a4fcc701fd6313a9383e9a631ccf83fad61cc478bf27e8b8b58b58fa45c5ed7527e2bca5a3e0b21472c612e5f906a296d12717e339010d32ec48dc515a22e398a385daa62b4b596d2bc51458d172da52d95041a82544b0885252564ca96d15e31cbb96b32261ca592353c6551f02d53947d550174bb28ea08ad2da404aaaea4ac23e2f4a5ad654c2d480a562b53714729e4e4ba84ba165045da7e12e5053d55c27a674348ab47c4d9612fe51c8e8a3a9e4fcca8abaaa4d53304e4a293528e1bcb0a9e9b85f0bd8ce8f83e92618e3183795a23c9f8b11560c76649193f1a68b88b9761764d83e8ad0c62ac1088f12e2a4a585a86f11e2c93f05e29e808bb2bc28a2bc9496a3144685d27a0de9a8aa96d2ba6c4a584907a0d47d256a0857834a8e2d4ba8a3a3a4fc9a8ab4cc2d49f9172fccb08588f976a99610ad52cb591714b56c0975fcc095516a2bd4155c5548b8692f42ec56a7a15e6347d15717628c4e96b2962bd4526615e16a5d89d2ac5dc9393d0bf54c2f54b26a4ccada720ac90b505171a610e574b08d30e62723ea4e554b598716352c42c9d09724c9997753c2c610e5f91f25c4784b9a62bc9986313a0b22ed4b12615e51a8e1532bc31463a9e4d8558aa94109b2bc698ad07a5e865a2e2ed3f1274ad25))
(k 9 29 0x2ec458732465549b8812fc3e9072765d44d4a92a24cc4693f05d962578a109d92327e2ac9296245c9985591e1fc4b9960cb2fcb50870af32cc510a19625d0b08b26c32c9290b18a1fc3387b1522144d91710725c9304e4c51355ac9d9012a22346591d0ba2b4af1522045d97713651c3e87b21625c839460af2fc438ab18a2245089d12326c47883a4e1fc519a631c15e28c56a4a554a094f23a5443145686287923a28ab692611e85837ad65ec2bc3f96b34c4048e94f0d22b4a098e8384796a4ac99831ca293d25649863a4a2b42b46f23a5dc348d34fc0a316a1bd5341d3714708f27261c3487f15e4fc95a4a938514712f214c2e92b23a24ca896b1a61dca09550c531c4293f16a918569251462bc4797607d4953b042d471625f52516a1fc3788d12a5ad1f023d0b1261265192b27e9293703548cbf0bb11e4ecb59330ad31d1702c4752022eca786d1522344495e42c9191710a1392bc8e90b10a48c8b8e25585d8ad1364ec9989315647c518f608b22e9292723a24c9b9231ccbd))
(br 147
(br 131
(k 8 22 0x992722ee4bda516e14a918644a566d39352266ca8c295a2a25853d16f27ec585dabe2aebd8a0b0210eacaba15130a9496f14f56c2ed7f27e63c5055f11a4f44c8675140de2f46296516a2ba68a72505531451324885ea1614f4f448cafab2176a084d92a25e50463a8a136a982dd4510e5fc3a8ad0ba53caf8a542c2dc9c885a8a5aa022da57c9f9532465884f52352c2c418e5b97b0635dca98d62442ec8f2722824bcc50488bd11ea0a1610631c9c8c51f525)
(br 146
(br 91
(k 8 26 0x1461a617e8b92e23e1d86f42c5185f8ee2f6a588b94f12c4790622e278630672ac358688fe25e4d817eb185193634c834fc28aa598e1364e82f49b0bd2ac4789d1324bcaf09f90631c58c9b09b51c2ac4d95e1563389fa2e34c4ea7207757c9c917216514578bf25e18c3d8e60358d130e1ec3f959504b08bd18aaf86289d19d13a25c7d0f21122746895e6157f07d1dc3154f0a3b1653c689454fc2f42bcd118a868399021025046297e21a57cb10c521a18a4351719d2b03d94b58c4198709e18c0ec3c94a0861e4732b626c4c48f15618e4e8c5a7e27e3384d9532724cc979472b647caf0d14acad0af09b0acac62d4a52f4478971a64fc0bc4b8c52628b8670cd9812245188f2a458c29517204504418ad27e6044b8d30ce3444088f2ac2944b86114623c3149b16361453d171311e45fcc08651411544d88f10a574ac9612043385e9a62622f4d121c0ce53c8711e2bc8f93f2c4bb)
(k 9 27 0x4388312e4789d0fe504448578bf0ce559630993143187d0630ab2bd4b0a39323d80c61fc992fc258590ea1543c98d42c2c47300ce4387515f56cab94b2fcc5a8e4fc9798f2b22ec559a60e62acb50af29442c265311761cc5785f91e1ac278528b262c10e5f84f31e564ab16a568489410f2564568b508f0634bcaf0ea4e4398439762acbd0b11474bcd10d31612fc57a561561f4628bb11e4d8a0842c990a92ac3997e2ae448a510b34c2fcc515b3442f4b104ca16d184195363c5697b10d1221ac1f86733612c3c87b0e65dc3e94727e204344994ac2fc6899f23e204978ad6541c497889072174a599b09621c5287d1021ec858fe26c18a5791e2ec4b94625e5fc314c08ad0d36cc2c8569a756c5cc912ba15b2b57d51c5057b12f1ac11269d4727a5949a9412a6a5897b2a5142decab1a21627e56a2e05b52ca086f1364188f8a329651426c4bcad2f4bb08f95ab484c9170ea2ec8108f15e26d3931c2661466984482a9224e46987d294b48d10da20cc725626c4091f0ce2742a4990bb3143d8529562d485))
(br 151
(k 9 26 0x2461bc254751121ac5287f11a62c2c9010590ea5e8294bd2442f4ad18b15c14a2aca297a1ac870870ce4c4c505d16a4785e8612ec0b5344ab11e4cc1392ac3b0a22c8a90a527a12c4f4bd4042ac670fa51c2bc5592327a1944e88528a4d8730ae94a5a4a294742c09d5044da72628294a293f0ab2d5392166989c93f32a32a988690be16a4d8b3a522bc478b3840a2e54c5a98a29e2be5a9390a94a49981984e1428b84c55348c23cd30894fd450af8a91420dc59d9b5042b45128e4e4478528a653c545530774cc2acb54d41362bcbd0b54d48b92918a869765b81e49916e48c2dc6d08e2442944a4a98bd262435950a1514918d12ec62d3f13a26a5783783794626450931314988a513628cad08e262918591221463a9291522ba5e85b5015e44e47d1014345b8852662ec2ecc556c33e5289d15a8b84d9a62a2514c697d2de5744785b4be9734d4ad2b255c2453f1451f4265470994342dc5910a1d45e856a2e31494a1663812a439324a4a293d21a34c9c94f22e2445188089a9322b4ab0812ec132a294f2c4264b707517619c9f8a331445c731391f42649c8bb2d4bf)
(k 9 28 0x51c69821421c791412bd453121c49997622e5584054542c9b82bc710689764390d2164dd290d32742949495a15128a86a5615b08f2ec9586745c689372822566995115b2bca58b29569e83988714a1f4ae94f2fe204a08a3a522164ac99937674c50d1156b18569530bb48c48c9b04397e5582b6918c658cab93f3565ec9997729e1fc5d8c512e23c670990b52ed171174ac45ca38d31ec48c1324b8d345c85034421cbd1625ec3455b1321f4948c72bd531362ec4b87b17e4cca323e0bf18abd88f2a6bf8fa314af14625c9487b10a1dc2f88711e4d91f1534fc6986393a10ebb84d8af23e358b195b62c258578a913f13f306b1b560fe8b858caf2f45fd9b0b395e5189f9a64cc2bc8f33e2c68f8a0a9e10e4049d0af0bf95e919332c653d5b0c52fcab0af0c628ccf9232a219c9f88f12e47c5f92922e62c69a8e0a11dcb18294af1522844787126a5443b8852ca6945aaa62c6bb8a7a2e22e2bc868511465ecad88f17a26d3f13f0e6cf89a93f1a253ca0a3e5d8138528bd2625b45f8d32aca2a6e16314529eb4aa65dc9e95127e4352b2dd39))))
(br 156
(br 91
(br 67
(k 8 25 0xa517a5143b95e1ec4d95b18e52c28e6897b474474670b12ec4dc53cc75dc4e86ad4f34c344a0865a6e52c63a4609195e9baae1a6478a397711e21aa7a4a24a9a851d374c41bc53c94967132699752621a691869a8e1dca983ea6e1a64e834ccb31c47a2e22e15425c6734e60c52caf2aa15e918579ab55c52d512ee28c4ea3e11d2ec658528a2a3a23c449a628aab869aaa11e8389d0da0610a2474389691622b4bb06d32c9e90d1a254caf0cb0a52ecc5037ac62465da6a14a1563287b0e22144e9460578b26590116245c5e82f0262a44e86732628c7d045d1d32c9909b98e1bc9b4bc0f6699532b632cbf)
(br 155
(k 8 28 0x1532d49e85d0c64a4518404b52644d95e1325e81a5451363149d1622a43147103d15419c650672664285a8892b431c9f89634c9593345caa99b30a544579010d20fe638bd1961642f84b93628c328688ee274628b11520b25b4b28aa95e1428e93f13a544ae9610ab2b45489b12314218c569570964ac51a024494a0bd18a5793113a2145f87122e1dc9303589ea5618c4c9310af3142246f13ab595137e5dc2c6628ad0ce2743184c98e9789592e1a24283592f34c4ac4b16745c2d65e89b1dc4bd9f26615a8f82b4990b512c264890851dc4991732c34cbf04c95e4cc4e95117e4ad4b1cc60c12c9925223aa795727e29eaa8c51292d426c9492f23e69cb89072a6a08510592a234cbd11d1ac184428b12c25b45089913a19cc18a29a652c9f8d14ac15e5556b4cc26cac96d26254c4985117a132358a55742ba4ac9893329eb58ae92f26c68a022564bc8f8bf29e54c25d3f45c7d)
(br 177
(k 9 26 0x1a328e52c52d6713a0de0de578cb17647c1bdaf0bd0ccab83d9a61a6c182edaf4a4154528b24048e95e14a6284c8d224c4289d0c519c184d31365585784e141151114529ab29eaaa562524f4c18770932bc19c992e2474a9842976b4859d8929e34ca096d5cc196344699532ac3497338e0de5d9470ab5dc4d8730f69a85e9672e2314698429732ae284b88c513a1cc698f699a5e2e626a2945050123e214c093123a5588312e27a6992b2ca494cb94b29e9f855d6b2e22ed7b1af0519365ac3f85e8d620d9b12e60c948d304c8851bc4b8d32e26595713124a53c4d9410cb4bd3f06f5ec1064dab60af51cbb9312d6a582f52f13224c419572b626ca5afe1762d6a583992f32d1f31c13f14a2589b12e25e5795309760ccb1061ec346949760b52ecbd0d356c54d4b14728234462a4a23a17a94af604b31d3312f33634c5d94b5dd0709f8b10e619cbd89d1f417a979834ac9491f07632c504971565f8b383b94a29e3e9310a547c33a698c54bc224bf0e0a4a4c48f9692e66245596d25e4ad5703595634ca39892f660d3f12f4cc16b5fc6b31d17)
(k 9 31 0x6983ea5e25c3694720e19c5681fd5712b11d15709e4ccb394a2a433819da528c274694bcbd9230ee25e838b3a8e6993f11454c2245e8809552e61e8ad4bcbd83e4c4918b124a2a43693d2a61dc4989915a4e9470d318a5049493f2662246705e25cd78832bc17a3b99b2b65d4c39172a632c9194735659c4b9072f64fd9f0d323c24c55a9e2fe1a65443391730e4d44ca5e1a64e88311e53c9f95b31c2e22f4a793328e23d071564fc9592952c294a88b114619c638512ec15e274418a10a22a43389728260c3487d16b3363d8991148b8c72f62e2274aa8bd0d2358449962ecba93f47c4c46982a8d115e2c44986707e20c26424ca327a34c5112e2744bd171141962ed2f25220d0729e23c7309712b0e62597e18e28e1a24cc4ea5e28cbf97b29625c5d9071061ec4515617a4c88f29e4a49b09b09595728e48cd30c71a662c9987b1962ec5e88910a2ad2f11e2742745e8a9142175755149f813a69ac241c3997b1a2928329252fc45c8389d29ec281547347c25e5e91d156a884786528e52c9293f5944bc9f89d17e2ad350c720e2641e92b18324a0ba5d83d2ae32c95b4a2ac368ad17b47c0fa928aa5d452d3513a18e4bc4c9712ea5953f2bc2ae3585ea962a26584e8f6096448449562ec264a131471))))
(br 131
(k 9 36 0xea2c43984f0b24a4d332cb68550d125409ca10ba56c5d95e4cc2bc8b13a04b2c4a31512b426d3b12f1ec265530688a32661ecb15ec9f83a8851fc0f65892e1768b8a3869a461f4c193b17612c8b96a23c2ec438cb2a434cbe95b11626ca88a3276214c704d932494508ad16a1626592610e1f4c5028e4389e0f6459a648ca994b26628c53c508de4ec21d511224042ecb109790e4d8630c52a42ba514b694f2f64ec8e9511224f4cb087494589330cb22c4985d1064045d8a92bc52c770c54fc1ec1ec459763f818ccb26445c8509b2b44e8b50bd90e2742e8850f656c459450ee4fc9295313245c9d89315a2d4d115b06f32c2b8a89261a62643b9161162589b8931ac1bca309326c16c3aa7618a4e88509b2b45d98e18e45c284c523ca507f0bb2021c49d95314514a2142a95215e6890e4cc22cc727e13d152474a588b2bc929230ee4985484391e2bc9993f18e51813d24c69a5e4ccd595326c3f14712c24c570919362b44284b026d2f23a4949b97706c2588f28c9d98b09b5eca993318e22c6f06895729eb388b2664ec3795312628c7b16d12a2c449a2e17657416541314bd)
(br 99
(k 9 36 0x15e9a8bf26e1d44949aa8221424c6513127a5682b535152514488479362148715112f4d49d151296ab84d87d2aa4a48e8af0ea5448fada23e1369a9460ea0ad4d44595e37854848c7524a4c41385d2fa5ac4795e10ea588b1362461295729e0ea9b86510a6981bc43833a8a5795704a5b44988528425e5488f0ea2143787f12622c50a2e13b1364ccab93723e0c4a589713a4fc5192f51c448850fe48cb58339261bc6588b0e65f412c7523a62897821c8b27e658d2a762742652526e504a793f0894bccb0d24a49d8730be1ac9e8164448fa4cc1085f0d61a44e98a2824588ea6a03a9964387d28418d592bc3155109d25c3b8978fe1464d8164508459964f44e98a4c4a88611364989f87f40421ca90544699469791f13a1dc9f88b2022588e8a12824fca88a912f4043793307547c4591e05b05f2de458a909e659010e6694979630fe1744e88f45c12c2bccb14622c9115514725e9a89b22e5683151708b21cbb0439222ec3788b15a4294a14a10e5488f1512b415ac98fe21447d6b05b0852b447a5e1a68b80e64bca91c4c508316b48c9b0912a226c5284ca021dc930a5923264498af12f1764d8c20d62f62764c4259a6438214c524c2153316b4dc5d8499161168f89b28cbd)
(br 95
(k 8 22 0x55d1721c978551761fc1bccb16a0992a49295e1d42c93509a9324ec9f96b25e2ec378911968f8979171cc34c22d1723c2c6264b111734c7b12f28c2ec5787f1352645191d2fa1d42649d15a1bcab09a9322bcc50990fe2469f9252f645c34c8311e1ec3989f92e2d46288b07728c7d12f15645c9b8870ee13c3d8cb0c528c3f8910e6498ba89faca55455cb50b5154475351231163984a96512b4dc388fa13262aa20ee1843a93b0ae26e0e26295e1a425491045a466989195211634c7b0a31cc2c48705715d21cad0cea3e1fc5587712692848cb5932564be8ad1262d45587345cbd)
(k 9 33 0x34c28c8713602790e4f48e9a60de4d99626e959530808ab26c7723e5ec10e1543993b2d64cc4d94f59ca993f09b1dc45a6a26a3384c91e494072264ab13b21c3688b0ee5ec518a12a651ca893525c0992f4af2a40a9056d6721c5599334c4d93f4bc4b95e19c345350974942653318c2bc4d88f24c3d89d0439594bc564a12bc2bc7105928ca89961968e93115d18c3988b91615150523136274548458872f40fa518a1262498998ba20c2585783a946338a09811522748ba4a0c215e4bcab23c1a6528f607534c993140658de594a28772b222caf1a2194ab0724d45189513a15e5484b0ba25e528438911061d4628572ae22c4d8ab2a65e84a89b9465ec259350ce22c4d8cb24c1c48f16b52c45d250f63f81bc26c4c8559a64d46284c8952ae65a5e20c9d86587519c2649f8c517a26cdd87d1062743389318c9289791e25caf0f65a8314cb16a4282948710a24c459230fe19c2953714652c2569797a1324d9330674fc24c8f0f62d45595a22e4fc69883112244808770fe2145595126a0628de2aca54bc2bc8f06f2f42aca913628cbb068a5e0d129e5543689916a1d49593f0e69789b0ee5ec339961961a24a93325626c9f8b513a9a88b10625e5d8979522f42d48f0a924c26c488d30ae23ca98a510e22c34d350d124ca315749434c970f62b4b1)))))
(k 9 32 0xd313f2ae3143188b1a220c3b8bd17606f12941cd32022b4478772a257c59c55a6a0c25495706f2ec39a5e5782c48f1ec3157726e0ab05d90731434cbc9562b43194a1f4398b51624b8bd45c04c95e5e9351762052f13a0c515e0ea9aa5e2749b9072624049294a26a5695715226cc71590d35145d98f2ee4a4338ad2c62bc9a951282554505572b61731c4a91149a9412c65555f0de398ab1462be2253d2ce54450a3a2a2b092921a1569a82f0ab2ae2148b8e25d88e8af2b41565d95b0b255c8b90d5741ac558ce085404548fa27445c8e9671462744c85d90a69a5e04ea585792f0ce2b525069a022ec5e92926a56c47d4113a544aa94b0ce28ccd97715ebd88b85689d4944749720231834c32208a2b4892ac6995f37623cbb0a932c8695d4bc4b91f2ae5ec2adb3040a5e928518631c44e87d4fc5dc928b3abe41859d2f26a2649487d097b566595f2c252cbd92553c0d68e9011764d49f9291295cc4b94f2f649425d1f08f45c2aeb59062745054b0bb56cc708095110acd95f15d18cb592924a6143e86395f0c61ec5e89625eb389795f53c33821480a5e2394b12e2ac419361365c4ab8d31325ac12c6995d176658cd85d98e299170bb57c4fc970c720c0de8b8f62d620c4b8d32be2bca304b2aea58978c6a38a39572829585ecae9452f24f44295917a2f6988d32c24056b0cb27a4755f14753c3199b15f45cbb93f4dc4a49799710a52c2c24bca593732aa089d0e22145e86f0af34d452b25d4b283891e17692897a9e3144bca7aee28a67cbfaf62829e8928834fc4a51741cb7)))))
(br 105
(br 141
(br 103
(br 94
(k 8 24 0x37863892a0e28ca589caca146959515ac4389590721a5bc5ab1e29e938a698f2569f8a68ad8bac18a098f1374ad5f0594a429ab598f1070deae92727e48486a022aa244b5a5e2d69d883a3a15212a494514992764cc1d8c50b65787931c1794115205c1389508e0ec2792b28c244404a926c5048c90163c4ac1f4910472a4254630a926c2c8771c4634a2a0e146315210a31523d81f4a32fc1bc0de4889931c8f04394623a6388f1325084285491e2c4508a6aaa0964c86909511423d2120e1ec9b96aa381f4992ba23c3984c8b216a1f50117e4842642bcb52424342a54512a448548f62342723e8af0954042c8b50761eca308728e4a49091d0b5404a10a92e4b7)
(k 9 29 0x33a8e5ac4d81f45b0912144d84ca026384390d2521ec4d9012840fa50a6a4aca913a0752848387f1322744d831d4710a48848ae61428e92b17e5c84ec4b1251ecc797b25e53c5189b8ae17c9386713921c838270c6146958bf2c426c5f87f24e41c9c8a311e31c6f1010e21b43f88f12e1449988123a0ae8808c6428791734742553312e0d65188ea6a12e1dc6713f08731c1b0a30ec2f625d4523a3d8fa1645746d0852e4a111d272a88b114d1425d4a295d31e5cc5193a1811394d4368fa26ab491d31e2646107d1cc2a5250de484b704296e2241683924211428cb10771541f4810a131c2dc9d0b71fc2685b0ea4ec1ac1eca905d2845191e10a398399322ca2544e8d21462dc5f0732fc5c96a31e04e90a4e43081e8613023584f1bc504264958de5183793609e0ee5a8a918e19c270b518c48418d2510a474948ad98a284aa93941d4717904ca72112308de2145490d18a2844d83187257c6752b0fe52c39a9e14507d13a929390c5a76bc921152505470ae9f883ae61326058307310a4b813223a8e434989292e64e451a4e4bc2d5370aa99d21a428b120e151594d0a3a24a2d441d392442ca41d1d1e42f2a39274a429ab5ae627e9784bd6b28c15c2d8a38ee1cc8697b4ec12a5a9610b21d48694d63c514710850e24c419c3993254831ca314b63c3989726e4fca7a422e88911a4c43e89b10e4c8ad98e254369732961cc484c78838eeb585193a1471dca910716407541c378ce278d192e5ec1d45aa6e09eaf92725e13a4dcaa9412626042e95128a4845488ea729f8468c60a92652b4d40988b25a91d16b4e46b0870c60d8b906b2d65485a87648451c9d12b28c1bc5946392b0de53c5185f32e4c56b0760ccbd97324e338b58e60cf8cea39372bec182fa5e0d64643c97110a4cc9492526a4840cd1d0e63169590d29e2758f2dcaf))
(br 157
(k 6 27 0x18f0a527226ea784883ea72274b58b94bc9082f48f2a42bc408b919c2f98e17a5a8bb51c2d92115214c5d89511e274518572fe28ee59370e65acb795f35e55cbf0760bd31c7704f1ecbd8b11554fc21c97)
(br 91
(br 151
(k 8 25 0x27e0872bc4cca7ace49c59cc72bc1793716921c0ec7b09615e51a720fa28454a7e142bc81bcaf2ec0de57b1eb98b38bb0bb4fcd19333665ad571352ae26a8c93f0c64e54704f06325257a3a25228aab8632ea4e4cda561734e44c4b88c255cc793728e5043445fa521b42d49c8b90fa434509752a42ed1907d474bd13f0b52143d8ae92917d5342a54126e5e85aa322e28e9355442ec8e8258761f4ae8bf0429322d4508b115e4fc999474e42ec4391d1b43448d15265863c5903795e5d8c70c61ec9d)
(br 187
(k 8 22 0x2d412e318b514749c8f12757c9893513510a3f92b10127431d390a79392a252cae9a30e659c4b1464d416a508852ce4c42c8410d628c9a9830ec3b98f4dc57c9bb3e03fa6e3e81f4632025e86f04b31c4b88307d28c5d8404bd31e4847308ea422ec6d1390b5474b891928e63c8512b27407d4749896a0fa475391370eec1aca26e1425a89917623cba81f4b529e605391a44acb918f2a53f08926e3e92b0ce4cd390de025a6e3f8893563987932a14221cc728e16a41c771622944689711e2ec5499607d4dc46865a0e1dc4a8d11622742d5272422f84cd3f15f49d57)
(k 9 29 0x26228a15ea08a1404db86d24a24a9590d01bd9b2bd350a128caba4e5549985ecb99652ce63c95a0260cc994f26a9b84044ea6eb88284589352521cc6892530e53d4532652c5d99b47430a949252022025485489f96a508554b54d44d49d11d5450706bc1d93924a5546bd9b2bc29a31c5c84f76cc39274fc1b01b32c23c5d9811bccf80dabe55c59d652561dc15e6393317621ca59670de56caf91d07741c5c92b09e1980c749cb097963cafb3659c838c789e32d4f0379011cb20d3f05e2a43384192b53cab8960ee27e28c8094f1965e97e30612d370a292160499899b3e32c8e8578851325949484c8de67c6893324a6388091d25659441b161725e847b0e106af80fa4ca7e0bd2a44091e22416a3e93a0ee508b90ce67d2709c93f6049591d0ce31c97065ad2594928bd282554db99b34657c958b3a0ea78164cb2ca2e49584b2942be57818e11a9e4ad690af484e38248ee32c8714f33e57d3718c06153c4292524e1e45a98b2ce17a37b1e68c2f45289d23c319571ed470c78272720ac8f0ee26656d252ba3445a89aaca0d16046b2024cc4ea8e4c4a09370b391d2823594b63c28e35946202138c7a5625c25428e638b48c64183313a25c9ba9e26e595391670634dc63d2b1cc59c95abe578318f602651d2141acb52421cd372b652c419512ca25c4798727253c7f0bd25619c3d8a31066dcc396708331ca89211524e4b994712c19353c53caa96951d452a25049a89d2624ccc38a0b1e4e4af8732563780a30bd472b65787f0be4ad571572fd6b)))
(k 9 33 0x10a2a2638950238ce31c479511066ac991bc2649d1761fc31e6393524e5bcb997ecd88114a2ce31c5d87f0ce2749f95b0c715e5f92b0cc0bd5f4269293421d49a85f2bc6588918a07d1961e4958891723796f0e620c3f94a25404633962274408c62a4c193714255c05d2a4af18e9282ea9e0ba3366395e68c3b9672564dc2bc6312a284484388b914628448aba26c2a49900d91e28cb39392a226c9b82509cbd0cb0cc4e88104795218e428b910617a838bb13628c5081e47d32c12263aae528838995bc274198950ee5bc2f46317218e25485057a726592114128c4048f1362ec6f14f12b2bc970330549392644092112e244218202479321944b8331022984897255c0587703c94a6588d0ce1c4c72562ecbf08f10a27217a6391d10228c4dae63066580d97e2ec32d2b15d55c5858f055c9951c9a83094a5484754f65420c579691020c606b244c71061f46294a2e45189b1422ec2786d5043143e8bf0992a4428bb2de49d870c714623c9d0358a094a1325495e285794bc07d0d620ca097a978a32d22e4bd92b0ee25e4d897b1e2829385f2422a42022844d9072f46591e25cb78bb5dc17a23c5f8a325ea38f609120e28e24a9c9964dc5295e26c5183f10217c4dcbf0f65dcb121c49c4bc9910626c042aba43a7252cab90117e20c4084195210e4898e0c6478439620febb9211461ec2fd3f12e41c5714f2ae2f25545c85b07e0f23e88521c3487724219c358a316a274ab98e0ec58893a56a38a10978cb1066392113a1dc4f02654f196a394b0ee3189b0be2ec9f87f20e258b38638638e25e97913a63c5493714255d6b0978bf21c32c7720e17e12c198632665acbd0bea5e274c096531e1dcc396b1a24cc9bace17e4b8b52f64fd5f))))
(br 144
(br 101
(k 9 38 0x24a5484f27e1c4328692024a44048d11228a9c8929765e89702f8fa5588127cc781f45593e63cac9472ea2054f0b21ac22c8708a1cc07a19c3893e07d2a49a8aa22446829902114458770d61cc4b86131c2244889b0be154228611024a44394612e22e4cc5e86124a1ac5591d1f44396e13e1f8928fe0fe4a862c9991d1f44587f0da1841fc4f92e14f1547309f0fe4385492226622c5489f254518549562eca10cb89b2ae4f41f4c71162849f0c74fc1e92b0b22ec4a89704b8fa5588d14721c3c8a305e0fc3987f3142344888912a13e5d8870fe2044b8ab1bc1251520ee488ac86726c4953f13f4cc22cc527c2449531e8b9621021dc4dc7f11742ca393b15622c4889b2d42a45553316e21c628970e64783382d4559312b248c672ba514319350b74744382849196e2a45a8fa18e51c58863235370b540431d3f0a90c71544b93e4ec488a3a4a1bc628bb2bc2bc2bc459350da1e4a593316a1dcb59620f439850aba156548bb14642c2bc7f12e13c9f8c714f15e1dc534970448fa5482f11a0fa259250732ec284870b11bc4cc9c89712a60c5d93f24a3f96e0592bc4586d0f22d4278a30961fc398c72162ecc50950a7936438ab27e2d6859472f5070771122541768e8408da12c3196b26a23a918a921615c2a4b72c422d3f0fe23c638a30aa92511e1229895209123a8b96222e438aa83218e9a88b92a116278549760a911abc9312a2254475552524f4a09354dc9f06516e50447895252494971232bcbf)
(br 131
(k 9 36 0xfe16e679750735ac4b89b0552aca2875604184c52460fe5d84893323c33cc708a29a23cb50e22345884058126e164338910e62c56b3066dcd295d0c61d42789727221c6b06716ca78c0a4e62c16e4943a9415aca79b7346a585ba461224042d4b71461c4548a2a4e4941d91d1234e4ab0b72e619e4daf615626c4790116e4744b94729618c8d092a8e4ccbb2bc13c4793d0ea2442d4cf156858bf91619e1565349996e2723382dc5d87518a50581174a392311a2c49e87145c22c4e4270ba2042ed5527a5342f92507e15c4b83b2f61428b8a321631ca3aae29656c638b085d42c4d8a312218eab8af0de9f8a7887054ae64743a88d10e5789108b1bc2ad1708342c1ed2307b1fc6784784396e508b99720f65881f83099e4d8578cf26651855880a169f828c8319e4043a8910b72ac4583f97604b33c9b09b31c184af27e10b4fca78cf2464748f60426c808951761c42e4438af514254910471940c2ba93f2b21b4aa8791d44581c4611bc4f4a693f09558d270cf1462ec3e88b90e3d821cbb1466281f4459615549394515d1bc328c512a16e5d91e28e06a4893f13f2dc55462ac62ac5747524e92853cbb4758f03ba4633c5587f18e2bc28c20ca10f25b82dca11a453d172d42ac21cbb1065cccf96b28e1dc2d448cab23c9f85714642c42cc755cbd)
(k 9 30 0x5b1161acc717e07d18a5542444fa4a1524d8952f45a94609999e5eace25c21ca10c753c4946717204893ea3a160634947b028d2508f2724397a6ac51d7314755c4686926a25d2709b19e59c4a88d13a2ec5c8a112527c77027627cc708e1dca30ae2764389715249c1986351c33d3f2ae53cc18bb17e57827e57a8e5dc5489b0be21c4f8b90fa22c8587712e55cb10bfa8e9b828ccf2d64dcb98bd2ae5588124645c2d64fc7d14d31c5352726e2e41cd2909f9171f4ab035810c9f24e1fc832664743d8419762ad171175d40f62ed1715615c99a7217652c55973216278a291e2565c82ae8ba7e23c4513f4d416a49d4b31c4ccaba6e2aa4d4cf2843781f49f17e4fd250a919e474ae8b928a4d4588790da1bc3e92513a2fc8714f15d2f261ca79c7372674a095b51cc1895a4a0ce55867a6e25256ca3a4613351c9289d0da48cdb97125658c6b2f661cc795d2b256ca7b0219e5589ba3a29ed5ad629a2acc788d266808d793736670cdb98f24a6eccd8972ba0ecd598330e49cb199f27e1ccbd95b29eb984cc2b8772ce564a089529eb592b24e28ec795b2f64fd5713e2464acbb2bc25233e33c612a4558af2025449e871041a4a5c9370c72841c43e8874e427a9293f15628c5d927246564388a126e634ae9510f24059523a0419425d45581a4ad88728e2a8af19e5491d176aa9512ba49c38a9a13e0e6478a30fa08a508af2822ac5055125615637837976474a6a8a25627c27e35857ace5341ac23aaa5490109f23c5091213e1f41cc8f2724043089c91213e928a30792bc5596a22e2aa9c92728a4f4ba8bb0bb2bc952f4b7)))
(br 153
(br 156
(br 87
(k 8 27 0x13d4bc9f0cc558adace62c3b93112e52c9b81964f8a311ea381964cace9b81b13e2f42f91d26a56c67afe5b85b95609b19e1ac3195b2aa2ad734bc4bc5593755d6b06b0ab5acdd94d2b669c4f8bb2fa1dcb298131652c4b93772c06732cce95711ea38a3156d786adb353c27c3785198e17c29863906146ab8a512f2ac33d2517618e6588f12f18c4b8774ec53cc594b1760be5593768c4bc53c4da8e75c9e8b5b8e61ccb98b12f56c33c7711e52c2d8ab26225c5db3625e1bc658c5b6655cad84f18e83856cab19e4dcdd9812ca62cd98c749c14a18d6b5ec2dd2b)
(br 82
(k 8 22 0x4f99613ead99b28e6ec4da5e4dc1fd650bd5ac4889d614aa8c521a494dc965252504d393135e5fca388b55cb78bb2ae1ad7f5ac989372dccb897ae66ac2d92b11626cd796f01ec2584a09e2f93e18427d2f07117f125970ab93e0985b20e2445a99606f2ae22c4dafe4ca2e2e64bc458458de56c4d827cbd16e4f4839370be45c4d88b32ca785ac9f55c2dc9d31c13cd58215a513a244d98951528b92b1464dca79071165584bc8b9312dc4594717626c9b96512e9386585496e2d42d89d26247828c3144e93e53c3193131c5d9ab15616d3b)
(k 9 30 0xcf1524d4ac88b0339522acbd9591628b8588f249c4b8d10db96f0f24f8a31164c43f94f26a6585893a033857264a931c27cbb0bb1bc0ce6388f2d420e53c9b8630c21bc3f92f24e1ac9597a14c23c929072d459c5095622c689571960b132c258aa85921a2543597a17432c8b10627a6885e94227427c7f16a8b8344cb25c458710fe12c4189b0ee184939070b24dca29310d62a4bd14213e0be548971361848509f18c27c991070832143799e262328d11251961dc8386b0c65a89d31c0de51c3f92f45cbb2445b82fe6593e0628ce2f43197d25613d7f1161965587712c1466386728261cb489d2e63780724c49f45c4589513a4dc5f09922e2e897a9e2fe9282f49f2623f93520e1172a49724e2d41166393112e4782645916a5345488323a25e5088f11755c958770d5a5e4f85e871163284548b50a290aa6865aa228eabafe173117674bbafe544aba6e2a22855904293e1346d47f2aa5449293520e49c5dd4f60419655cb5afe22e5e8b52b25dd010ae8fe1ec3789f25e13eb885913223c9d067517514a68ceb0a4d4a09572aa4948395b24eb29312dc12c9784fab218e2f5470bd1ec32cab04498e5a44d8551bc28c2e8990ea478610bd1e445c7708a16c31c9d16a2a2a792526a15228c974ec2d44a8990ee22e3789d0b61964886b0b526c32cab0c222c518c526a49c9290726258812c8e8612dc3c8892a22742c89f0a14acc29251221d416e16e3d94227c9288f2a25a863a761561d89b0c705d23a5f44487b0c24294116a628478c516c2ac518de0339423d89f13b2645196209f12c4d99d0ae6cc3b86391e08c1750d1075ec51c5b2821bc938ac85b56c28d2b11729e564379251469d8428a928e4acb72f4162274bd8c71324ac4f94220e2d8c51475453533c7d)))
(br 90
(k 9 25 0x5b89595e29408f495272ac2d8bb11626c19e2dcc727c2f5772ce13e8b83f82599e56c4789f27e2eca10cf5ac4a8ab29ea695b1162eca89750fe2945c89b2ce49c7b02dccf0f626c52a4a5ac2dc4da8e5dc5091726429645c20cbb2b65b8c71475ac2dc9916b2bc4894f172ab80be9396e23cb985fcb728223d8f0f656cbb97b1164fc3b96b2ce55c5c89b28c534678a516216c5d8ab0f628d3b05e93e2a4308af0962e42d93b16733c27cab1675bc9f8910b745c8e84fa8e13e4d8a3a4e10645cab97622e26c2653b2b61364789da324d455d5124e63a5e18e45ca58a92562eca786716212c224408950965dcaf87b15211e3e87f29e4bc9594b02f2ecb732c0a586110ac79315acb08b0a022325496e0b732d770af18c29a5b94f51c32d1724e09667a6e03666c8088f0638fa1062a2514a095716252c13a02578b912f2444d88b5ac404638962ae3d81f47b1562e48c99e3162feb594b19ea388091919e8b85e92907f654b48670ee5345c89b2ed07)
(br 84
(k 9 25 0x52c5e8988bd4dc13eaf94123228e4fc3587731c2953729e16e579960c712945ccb106254358c514a4c89494d6ac4783399e027ccf262d29972321ed4730e19e5b95f29e25c559ab4942ec9296521a405271170af5ac5acab16b32ca78cf41c2e25b8a3832ae2bc8c533a4a4b396114a2524c8a15cda510d2eca7858b66162d08b09635044a55f24e2e69e85084f8bb2c5354bc4bc0ce6598e41c32c20c658962be5593515b4bc4ad3f04b31c27c958c61764bd9b05ea5e5345592b20217d6b06b1064f45c97741cb709f1321dc4d85e8fa2142d8f620e4bccf12f4ec45aa20638be5e94729616c26ccf21a24ab285b91e19e338970832844586792f4ec244cb0b713c09e5b97608f18c2b8bb0aa16c4d93b035244628a52bc0be5b89789e25cab15f28e264c297515e1072bc258c711628cb7ad61944089b2768087d2fe594a695728252cc715e2ec5086399625c3d9370ee1312022945884f27a2024095526e51c9484ca326583945c2f451ccb15e0e4370810f62ac8f0af14d2ca0e25288f32c5082b90a27a9294b07d1966385e9321769f96e0c7494488cb12e23c338ab0ee5183148122c9f08395e49458829a579552522e452857aea1a8991731dc2ad252dc23ccf12f28c9d96503393e4bc3d833a0e2ec9288b32d35574494b58b599e24a28a2bc67a762e4588b70d60a12dc7b4bc2c4ab1470c69385585b99e9584780cccd95e51c3d9772dcbb14d4dc458ab94d2768b8978cf16c19e9288314226c488559572e45d8c71464ec770b58670b72344895e33caba0e0ab2bc2d6aba2e51c488c71464ed01097063a764a49f0bb41c9f88b0ba93e1675150115f5942dc9faaa2c45153d2328b88c92f26426c8b87d20e4f4278914dc19c8f32d69)
(k 9 32 0xceaba42a5e2ec938c789fa4a52ccf96f30e57c3c96727627e31c15d14a8b93b1225bc2243444327a5e90a4f85ba4a23ca587f32c2dca312515662810a4f9961acaf29e16e4ad270224912f48e863ade5a42153d2522e24d82dc8b89b276429a213e558c50b729a16c658ab1711a218d472bcd09352a249ca0a5e22e49cb113125e584b388d17a15ca786730e0a54bcb70b74942dc7f08523c58976a282e616e9898f3022248094f27a0fe8c90a13eb784f98a0bea585b9462c42145e8a5156579275153700f85d99623c3685d8f21dc5189b15e06f244ab16249c9284c98aa292e04ac8e96e23cac85312231428cbd214c08970639229281dc992c54533c4bc93aae2321a2464a593d2a216e3444d981196254378c71562ca3e8a38bb1362344c8ab2bc338b8922429552822c4214cf0bb3144a5010af122294a0942a295726a8388c86784bc91342584689411626045193b2bc9a83596e4c42157b0f62942bc5b97b19e16e9894f17b0f62c84895610a8e97aa284292f45c2dcbf96f27e53c9595f252504aa93d23a4d49d9255940fa474b72b22949e93b26a4bca112f184ab9721071565793b1252e44087b18a4dc5088f14a24a638a3a4e27c20c156b19735742bc9f0c75c44ed0d4bc27d570ab2ec51d170cf25ea883882647d15e4f8611022c4508b90d61dcb709aabe45c9f85092513e244cf4ac55c8b96b11a2ac3485f2c2264ba86f11e5444f82ba9a9692ea1e4a0a0e51c4f9312dd6b2566bca793f2b613c4b95f2de49c588752963442d95e26c9d8bb4049d))))
(br 94
(k 9 24 0x929792a23448527a53cb292924616e3444d8b11420dca088b2ec4c4bf09141d4511958c09131c57a8e29445854463a8e5f8ab06b2165b8a2a520a52dc94b1a24a184bb0471225185d92541c2ec94a4609897e53cb70b72bd2b2a425e45cafa8a33c9494d11631c47a1a10a41d010ea106264588a11560be4bc5f94a26c5785d91e25e15e479572462ac5d92208f51c559291763a84189b14222c5da0e16e132919372fa56ca794b10a0e62bd574045144d9011565d42acaf14a518a6885a4a2445f88b14228d2b0a297658c958d0a4a868464b70a52ec42c9125643480aa25a8ab89185aa8a53d730b5504a894d24616eaba5e26455d5b59c928d1a8e12f56d3f1162bd2325e20c4d92539658ca684d88b34658cbf93f6ec2b9410961acbe84d9462dcc715d2ca28cb39632ae4a4a694114d2de55891a7e494b9b1627e31c31d8b45c1dc3d88b22e5f813d7d0638c6ad9ab0de61ca091716e62ccf05095745c3189111628ca08bb1562bd2b0a34dd39)
(k 9 31 0x45c858ab05f2ec8385b89d22e344a68b910e274b725223ca316929440895aae1d420cc712241c2e64acb740462845d6529e9c85c9162024d89c8cf0672a433c911362565c89c98a5582a4b724a172558d122e26cbb2140fa07d1a222c3d8b21d45594a2244d90a2446783598e31441c9f8cf26a5c8a925c0c720e34445aca2943b90a53c918bb05590a15c3488318a2ec8f22e2d89597e17e17e959672a2184458d114a16c488a318e3148391a17e4ac5591721659cb111729641c858ab25631c244b50b513914d4fc3382f15753c5a96e2ae4acb90b72a44e4c50b50d12c23155d152515252149906396e42c4889928e23d2f0ab08306b4e415c9fa561ec07ea6a9e0fac784c90e106af8b914a156b98a69765b89f9391362945d92e1763143489b1164785b0da0632d4548b731c1cc8594715648c5048755c4889c85a88333c4d404f42d452be5b8ab1628094d0b94f4294912ae16e5d8a0885a6a4e53f41c2a455c5b9b734631c8ba7226c4886796a63c858479769794227a2ac2ac6789f8cf19b504a798127a4c49926e9c8559462b21bd8f06f31e31e559810ab595631a70ab1bc9f9732c663d8b15d13f4bc8f0838ab4e4b18cf1461ac87139156ab88c837a724d54d0b3b1e18c831070761dcbb13925e9282848088d1066394d07633ce59a331e2143589b51c41d4b05aa4a544529574ac15d2ac51a4a2145d94519e28aa395711e404a892357c1ac548bb0419521525d8da25637892935184152358369292ec790d1256464869350ce504b18528c22c44c8688f2248504bb0de2643e93a12b125010a0a8a316b48559a24ad3904ac9566c20c630f24949883094a55c199393060892ad2308908919c9912b04ea7255a02256508958e62724783593f4bcb5055d2b15b4e4ab28c18cc72dcaf)))))
(br 99
(br 141
(br 109
(br 72
(k 8 24 0x4088c9325488c85a55460c4ca6210a568a10812322883199e29a3789d08c9470534e4b511e15c4585a97e2ec41cb90812b44e49d5442bca38a1232132428cf49c1544290e26e51c478970af21c5f94a049a9a29aa395211e8c8690a921cbe97113733c37a4211f2d49993111e14d464990a91a4568bb119204464a513955437a760a932c4794a1ac1a8851722855d19e4041c8371191bc458550d21743e9211c4132938a54342ec5ca3a26e41c750a914a2b4938710ad2144c86513a1d48d)
(k 9 34 0xfa10e8087f0ca1ac4489304387f1122144993f2a49a95e1525b84c844a029b82144792f2bcd790d12619416c7f16ea784dc7d4cc23c11e4ea025d43290d26a308578c3a8e92855d011f4308710d24d4328472661ac6587f272494a912c9384391a0994046588d1264843297e13721c929312c655c5b8bf27e4bc9987f11a6280fa21cb72743f85b11a24c5f95516410a5b8de20224c9709d86147c988412ca5dcb38a3aae49c87069132498988e20fa2a83496e194b19012a421c9711241c3787710a4188b1652662642aa1148693920c4840d618d4d0ba0fa41a8a2524c5652ea33a5d44e8d280851485264b711629e20d270394d420cc51265081bc284830962749896e1449d8cf15213255c4188b10a2a4671265a84289916a3a82d457945284328bf2a22344983e98a8e89a89a8d24948e9311975c41e59d0ca0d242842a0261c33c45a420de5a82a88516e10e3487115250847a5e1323a81bc87234ad026a4a1dc4297627247c9f94f27664c4385b0ea494459352322349395d0472ec28e9f92e196498c298a1942dc8f0a11122647109b96e25c8c93524a1c49395d0ea3e83087d2024e82647120232cbf0bb27240531071099404989290aa2348c92526a554ae8b2a4e2ed410991165680f47f0fa4dc4b893101464a8821d4108432c4b0cb10e49d3123e2d49295d26a4ec3895252816c12c8311f134a9202152468791161dc499270a92845681e8ad2742a4a50a91964dcb190124e1bc468b711625c3b93b17c3f87507714a5d85b96a24a24a9090a16a3491d20415223e17847d550e21443289d1574bc7f1631bc2790623e9b8a397e11628e939352e23a821ca92ec2eca508316e24c3a93519e4dc9d86741c26a494ab927116a38bf2bc2749a86910a1c4b39551022344c8830992d44945a9525689d965474b9))
(br 103
(br 49
(k 8 22 0x5c8a089310e34419c2c83b86f10e5082c97a9c88d12e2e42dc9b5cc2bc5349310e52c379a11022744b8a1282488b99071d410a9ba8e2729a8b989ca4a2a49989b1a225c5a95a15a1012f430952296508438de2744b91e0fa2442e2a597b2e65b82e91e24a0ce3e90e1724b8688872b4214478ea12e9aa3e535510964a46288112e0ce5083396e5b4838489390a6235410ca0a608e5b95220e9a8338ea0752841bd5513625c8f95a13321492907282434629291421642147516e14cbd04887d2a44b87515a4785b868868a9e4290715a1943aa02c084cd8125e24c23cb529653c4b96d0bd3149a9831a28e83e8a395e332428504ad29e1948713960c2851d1452f428425d312821c43792612e3a83e87515a4d8214a11361d42a45797a0fac189715a8084284b92609d51c3a91d1bc8c922122274a298323a4950706f0ea1744d8690fa102404988912ea474a28a121cc185323d65)
(k 9 26 0x8080a8869292624c90a4945797d1022dc5c85b8b94749a83c98a274264d79312b41849c89d0fa3a83e9a216e4b812c7d1522f4478ad132508298a90e24dc4d84889295e4287907f3442246f10e1dc2147d08096a4d423e42aa21845449b0f215e2453909121c3685c8e2091404aa8770a647ca926410a5c81596a4b82d5512da4d48c85798a21c3b89b24a25d210a90c52d4a10a90ce1549087d23a1d4429250de2d48f0750e22722446709129e5c84896a1225093a04044b0fe1dc870cc265370d211c4dc808fa0ac5c89093624a4e51d0851726882e8af2d413c972dc9317a19c4c9252a45157d06728499840ad625c3a866d271bc152808972665ecb587523a49c9b1a22822a4ad13a2da9083e89928256ca28979452444e8d15442f5190a923a6284ecad4d45045487523a1643288f0c54944e8891a24985aca91a25f4bb97b26611c8c8c520e2349a86f24e15a2453b17c21413c9789d28a258811a22243389713615c2f84395248419d1f2dc5b441c3793b25e4059b1262643a84695a0f25e81f4378d1154928752724884e43b5ac1b42d93626e9395e518498912022044d8972ca47c244a30912142982dc438fa19c2e881242314a107d2343145923a1d42446f04487510a1744388f2024891d16e484bd0b723a244a09722e21bc2995a08d244d104685e90a204baaba0fa6293513b514214b90b24746889a95a28a90aa21523144685917a4743a8ad1223c8448ce6743486f0f20bc2c89124c9a9190ba1fc938a90ea14c4087703e84b2dc3494223c4044892e12249cad0a10c524cb92d46b))
(br 91
(br 187
(k 8 22 0x20e23a14d57451c851f42ed4115a04e4d9194fd392625c4808712f22042d5692d6344c08d214a4e4a893728e5c4b488d53c28c4d8da27e16a5ea4210124c9d09090652c9395129eab84fc808bd1f44182f15a106478971265488e88091d24a4e465a9e0dc1f87724e438b98309525c85e94f26a50429a5e96a16a478671062b49088d1462e44e8de10a2821763c9312d43888d15a204688428b52a432d350b531420d7501dc892d4408a911a2b45d88510e26c5194a26e3f8b983e8b520d5715715a4e8ae9722aea8a5e27e51c93965052a82ae83ea9a146594a088d10149d3114d4a413680aea2724385aa9e13ac084e5290b5504a698113610e2944c88323d6909fada1bc5b469262908c78bd0ba594908a330221c2f47910a8e8555832525353514f13a5c81064bc632522f4568bb0a23f8872a4a1)
(br 151
(k 8 25 0xa2955214b896d14f1910a953c852da948a28ca28a528c52ea2ba988554b4a52a893715d4642a53314532c9a865a3a2b4214bb01bc4c90a10aae9350358fa404c18bd1e424d631315349bae62baa8851d4f202544cb1514cd3913909aaaa1329c8fa2e4528a78b24342a4ad1764cd1f02285520c575371454e4ba8651732945b58708324e2948c9372f4658419762b54103783797313cab91f26e429412325b48e9353445cc5a44d9271122b44c88f20c4081f57310a4c48e89330e2f4a10fe15e6583e88f08f63c658de0bd2523794a54424e24c8c8ad694c3aae1061069ca3e0b20bd214af4dc5548094f11d5442f48eb262b4a09372324d5ab05790628e318c391f25258d390bd1bc4e4511274c4654ad1022955d101106548bb2d40d628442a6e2944d8378790631ac0d8331464fcaf0a355c4e49f92628e4658706f2ec9d)
(k 9 28 0x20c50952604b291f12e19c2d4aa94552c9989d068a824cc4c8a50de568282c7955404528c52ca28298a6e08094b5043ca9e4785b499a0e544c09653061949890d13326e8face0594af2144ba6e52c94951474c3841ab613312e6cc4990d30252c9ba3e5b4bd89b955504505291312e2a88575415142bc8f14aab89b8a0a3e9a8a6a3e2f4aa9352da132348548ee11ea28c507d284498d120c47c33121132378a7aa22d410e2e4358a311a4cca90b223e26a5c8c52ae61c8c88d28a4cc47a421e45a8cb0de4b83393a242214494a9266344a88b52b44d83b85486f0ee17c831960de5189b0418fa26c6889907e4983309325c56a7e16a514a509f8a107e23c8526a13c4854b2da27e4ba3a18a1b44c94f23232c8ea6e0fa10e3081f485141284478871250bd2ca5454f0bd11421d3510a548ab8bd1e44845e86e418a515a0fa4e8a78509062b46f0a790699819c9d10a4c8949a21835042a4991a224c9994f17a9b82a8c7a822aeaa9192da434938cb17a232b284dd4515252a0206129ea289324a3444c8a12da8e85095d137112594288d10e4a09011b32b694824c8355c20cb5b065a95ea3825858d4124a61c998b566c6898327e5d85c51f019569183504b5a3e51432c6f18161cad8b489e29e0fab491e0b4a3e41b3e26ca585c56d31660c8f94d2ce9f8b4a3aa3860d691fc5945e9af29e2b6ce907094ada4d4928bd47c4dcc511f26a20c8399f27e494a31db04c53747d6b60c53c658992ca3780eea68a324a4d51f266eb8cd95b49caf16907d4fc518bb09660cb592920e2e21a45da3e2a49394f10e528309370de4cc50571202544c189b28a61cad9295cd39)))
(br 151
(k 9 28 0x7d17e5ac066264a909308f2bc9d95d16c32cbf294294a11a22e4418ad26627613b544868a1172514911bc0fa5488524e10a15249d39122ae933133434688f210e10e428bf17228456843a4ea681522956d0fa26ea88a124c938b915a4d82a4aeae655c9d86929a20c5c8419222bc5f81bc9c91f0aa498fe2b4265272d4284555390de244388ea10124c2a48724e408528a696a1472646f2024ec43a32093544a387534a2b4869010a794534a6245187524c4282457f0b6b3a49aba4ec2fe5aae616ac3a7210a2a22a28096a1945c84a4932944a44c9b317e5cc9b85d14aa289ca1a16a448a38fa2b4a919b2c2262a090149d4116a1fc4788314261cad8752fa5cc49ca0a526acc79011675545150d2763782a4b50ae93221c3486d2762245c8a30f237a3205f8a2b4aa892616a1942a8a517228ca39522b43a8baa02152868528a8ac651cc987515aa0854b1e1529bad62321fd332f417d5b49b47447c498cb0ca5ac518a391d0a924cbd1721325085c96a1323a83a9020b2529333141d42a4b49391461e4bc8232a21943e8b90a9106438a0996282379ab15a17e9393247535029493574a293515d18c9d89a8832b62144d46f4e4294c509964c4d84c9521329384c9022762945188120255c4d43791e2842a24c8c51022843a945122464930d626c870872b49d0229522944289b126464628a29310bf1bc2959334a49d5126a26a4e862a3a1d45691a06594a4ecab91f544c397308729e55c5ea8a24e508c526a1464e8b91522d46889b19b10e1e4629190ae60c5489b20cbb)
(br 70
(k 7 23 0x10a4949323a2ec56821c910de214a51024d4998d11322bc41a8a26c21cb93022845691908723c62848a7e122c68548a2a4a2844949126e1128c8c52f40a224d451361d4418a10ce2b48b15123231430a424cc6883083a9263e8378ad0a92649a8c51461269097e132314a8890a8212293935266345750529222b46294126a10d21ca9242b4a8e0a32649d)
(k 9 27 0x31e27224423ca910a1d45691d0de26ca294a4640fa1047115215c458548ad15e554244548ad2aa318a11122e499151534244391751548e8750d3a4e2b4ad9712ae1e52514f13256cc388f23a24e9290a14a0ce5486d314314146308b915a1dc348af1224c8812021bc5093a48470c624b690d11f4948e95152c1f5370c561c1e4651421394dd4f0af16c1f41f48323c2a43147d23a2b52108518f1c46f0910a528254a02091504be88f15e4ec2d9372aa6cc244a509122cbf2f44840b64795211e528b6b060fc4589d26c2f42756531a314c085e8891465c4b39372765492902ea8a429a7125644535691275445749299618a2fd214654705328a56c3488f8da1bc928a10992bc65851c9911232c928f21fc90a6a020c8f28228c50952132568bb17212923cc791d0c25044897a0fc31437a4211923cb8aa2a3890a6e1fd7704f23e26426c6710e1bc5f85c49923ea8810e389225289f8ea15241d8f0694d45553704da965444389130225c378a31072bc5fa3a4640e22d8bd0a54e4808872425dc711421dca7a6e6042782d51f14216c8086905e26416c3391e1325795214b2643886614a2744285e8e22d45505b4992ca544c78a515226eb5a9632ca79360bd6242c87d28a2642d44c92523c8eb0e15208511e5497a1544d87720c1c4971af26e28414a3894653c4785296a13c5148530e25cc098f1bc26a122529250fa484712fc19c1525eaa226a4c972122264c389718f4dc9d837a4a594244cb13f20c1f4bf0b51324793505919d1951c2624c88f8a916a4dc9895b544165391512bc26219ca90aa2d5410b528417241a420e25285a8bd0da3a98a1fc93))))))
(br 144
(br 91
(br 101
(k 8 20 0x2e25145487f15e4a424c5d8f2136438548a615e26d3907a1643785d91d25c5e85e88f15e5144389312e808998a297a28aae83ead25049288d27a3144089b27c2244f8971365689498728a4fc1c93d18a2663c8a292926a4e42291d04fa6e61d9518741c18cc51534fc214510855354f0875d42a46297a50414151c5e929514988a7a7a0e6c4855129474515012660deaa90b184a109f8fa26c548bb09b19c4a58f15a2bc19c9981ea8e2ec2591d15a0c68086d9021474a4a68fa5085089b20e574408511261fc4792532a4fc790399420d24d97a0bb1cc284af47cb503ea7e2eab99b72d66844fd570673148f8ad07d27c4fd1d2a60e65d84793f4cd17)
(br 171
(k 8 32 0x24a9c95527a504a88c528a2744f86931eb583ea6e24a5d4a088f0fe4646297f386998d62d6299870a125cbb92727e21ca783149d15a2f43995513126628aa08464af3565552531e5dc6b08361ca78bb24ea582ec4e93d0d22b54b26e2e49f8af306dd9230c3a961cc5793329e4fcb592356c2bc9992529a25c4187707d145404ba8bb061314a136c2e4a392729a0faa28554db56c1f51f1762b49ea520d22c64dca89755acc791928a49cbb93f17661c49d232a606b58d470c38f2a586dab62d60fa6d8ad11e1046293f17a2886d82b44f8c52a2514a7ad654d4d11e56c808bd1265796a1991ac27ab5a3e4ccb19d73861fcc39232fe53cdd88727e56d17045c62a3e4b839a9649c9f88f2ea12e8088f9170ee5749e9750ce23c3988e27e6d9870b548d0b)
(br 131
(k 7 25 0xaf63d372a60ac2599f2a2274a792727e61cad92312e52c2aa3588593e0e61ad010a12746284f902c0842c928e6568a590b0ec214569722b69c835a3a09f0e620ca101f9122848511a10638850b3a13e3c83e98a5444b89d1812b40508aa418c22d6284b518a2e49285ca462745695e2049b0972964fcbb099a824d4d799f30e5149393729e4fcad85444e94d27e4f8a895a58d4b1530d69c923176b984d87d16a29e4f93f2e211e53ca6ae633cdb)
(k 9 26 0xbd0b552ca086713a4a4b51814ccaa93516360cae89ba9e2e61d811b7221c9189999e5785e88915a388184bd45c5053f14549c5549a9b307666c438c527a8f8c1b3a0f222e8f97623e274db13d2522746d850547604938939552ba51cc9b0628e5d85a97a1832d53f14133c604b198727e4a49e89d09b5cd170b52524f46293547c11e4d86f29649c6791f21ca105796a1e45e8c3a9e5545053f13a4f4285352ba1b620d270a35ac99ab60b510a1e56307d2d6228439752464dcbd24e56c52d3f07323e6d86d86726645d8713a145114af2a40af4cd472a616a9f9830de0b48dec09b61365d86da1627ebb84dace5ac13d1716316b52cd588f14b2bc49c432a2674378bb14b4fc8597a0ad1b62bd4110a51c314579552d6b4a9e0962a25ad4b24c18a5a8852045d417aa395b58c50499a7e3062bcad96b2ba1dcdb216266a5ae610605f26c5d88f23228cbd2a227e57826d1756c8594b14b1dc66c930bd59c470ad1764fc2d4c087f2666d8b917352c6056b12742ca892e0b6b0a654a89751724f4aa8c526ab585554b54c9f92730616aa3862a1653c17235a2e18a5d8299710fe6da3ea68314a5a3e714ae88d15e60428e2748587312e4489f5042bc65d1f09f26c52c4b1b642cb911f0ca3c8418af0af27c429172a44fc85aaa28e28ea589e1b6938198831dc1ac2bcdb1362e23e9174e42749c8af15227c24c792d416a52caf27a0ca4e95b2b420c2bc1e46054b13d58d6b1ac6798729e1124d8a5aee45c52d270af13ead84184f93d52c9c8359526ad3f14b42c2e4989552b43797a0f20f28f83113e4fc5d4732624ccad8db0795dc3389d2ed25))))
(br 109
(k 8 30 0x5c82a4c4b0e56a3e0a622c7309d1e4235410560fd2512e2849986114f1bc28447d252d419c5f0b51354953b08fa4a21c21692aae22c8f02fd4d2b41cc852c64e43789728eb58479572763e85c8ee17223c930871a427d3705a95a4d82048524427c5fc870722444687f0e210e2343aada23c312929524dc15b21cad49c53492aae46455c932bc4e4ae857957494b585c92553c9bac20ce0e610a509391122742d4a927c2147f0a11bc4b85491e10b27c378972b4274770be16a16a4986315a4882149f13a1dc214b918a19c7d0ad26c2d4cf41c5b40bf8ba2349f1f4408632725486f10b26a114a08a92b4152a6a4a0e62449313923a14d24c4b9792445696a09b47458c9f3141161943486b282568910612848714515a244408bf18a5fc8e88e96a12ea38874eccb)
(br 103
(k 8 21 0x30a821cc488a915e9a8870e61a48f93b11a5445493313b45c518bd2b4282519362ea2d43795528a3143090a3024ec45d7d26e63c8c94b0c2515610a6ab62d4530bd13547d0b05b2822963591909f16a3153b08f232488a593b42c26d270a590a184c4847a320869390b2f41aca5851ca926620c9a8c54ecb18b9205250b52d627c2b65796b5b4508beb124cc4952715b1bc8c95126a24ec58bea1652c28c5a89b11e0ea1cc5ca2e18a24c6708527c24c530732b42bc6f050a8285b0220507)
(br 79
(k 9 29 0x17209e5789351d351361528b87f0b52144685498a10a2d551176464152ba88542c18a5184297a47c4f4314a32a48b85497617a5d4ad9170d61cc458bb23c3f8548c510a4686284897a2a49b054aea296b188b5ac2a45e97227a5685189315a5049da6a29614b28c4e84490a18a47a8e12e8b8470de2de9da169286296d4dcae98a52c5f87907a5142fd4f10e464a08a10d226c2e64fd7513f4cd170912a2464af0bf15252c3ea4a28e458208bf23a5d41049110e5f44586f08d0964f4bd15e3188c91714226cb58c524c494ba83e98a26c3491715e5b59b06f0c51f44593763c53443a6a11722cb5845ac6c189a95a06f70c1f4bf2ae0fa6299b29621c4fc3795e4dc1f4a2aa227e5d8ad4ec0fa4b8530b79525f8ad0de26d0b32c1351042b86f04124422caf23a1172a4859192f42a4c517628ea593932d2304954127e45d0b10b1462165092e0cccd84d9060bd5ad370cdb125cd4f14b4d45b5770cf8fa4d49b93927a9182f450a7e4dc6f0791765449a94113f2a4cd8bfad622e928a30de2b4c196332c1ab5548c89d08b5c5231722a4cd8832ee53c519732c64d4a6925176c786054b1965785acc54cd07)
(k 8 27 0x8f9462e8a917620cac94f0fe17e3151708715261c4491e116318518de1468ca4a4dc23c8b84388f2a53908f26c21d3b0852aa2a82e45490b0a62ed174fc0ea569422ba53ca089291e4dcaf0628b58a65dc5189b4942a48f26e11e8b96d14211e8591d20249824d192165a82bc3087911645cb594f24cb68a109b15e548ad24e08f5045f53f42c24c428ad1bc5d84749326e15ca341c0b608324ca912212c3c9930ad12626c5091615eb5862a960fecb91914142c5da0e9195113f054a7e8594b0fe58c519392820aa2186515a18c2b88b8f209321654a4a20213c2f8bf0fe0fc9c8792d43785691610e5d8a083f94507e5a9010de21c2b84295a4dd5126609326c5355147416a2ec91b1615c8093734241d19087314cb)))))
(br 156
(k 9 35 0x8389193233c284a885095ea796508f5a4274d108711e2a45a87f29a59c5a5652b42e69a94728c51cacb021322625ea4aae8b52664942dc9928e5fcbb87707e28c4789d0ea504e59c30a316c23c56cb748c58d370831fc16c9189997a9785e83c942438b995317b48dbb12326e274a517325c25cb9a2e0979424dcb72a256c3f86904f604329250af2f45488f0b72b42bc910af1d450432a6a17a28234450a5e4d4df9812ca12c3f99f15d5bd231011525943f8ad2944bc53cb711e8b8082508831e458cbd21c0d24bcad96e20c4881c8ea2949d0b710a544c566c9b15320e4949994129e5349b9630af14c2b95b13a12ca3856d7f21c56c9b1464583c84d92e5444e81f0ee2bc2384591715eb294d0a29361d53710116c23c4b0ae116438830de358b2845ca50ea20c9287717e2441c45697a4d45787f08f48c56d0722c518b719e4bd8b020c9917e4bca69592fa54c358b721cc59a32822d49293329e17e8b93755c0f25083892f0cda5e5b81e54f302a98adaca2c6a097a14f6cd5717d5342d4a0b06153594c095719b58ca0a2e11e45897a4622e4e8a684d96e22ca79250b725e62d174fc5f97608b0c65b4ae8bd29ac58cf47c27e1fc678a913215ab794214114f51cae9312643a88516a22d1f04c96a3b8514853461a42754116a0fcd39530ee3789889e95a2ca3789baba302d388b2a655c4d9472bc13253d9b11655c2dc7728e47d3319b15e5852508f8ad53cae9252c256c989372fe5f855c98aba69c1bd6f48c2bc3f8b74bcdb)
(br 90
(k 8 23 0x9b0b714b2844c8b924626c2fd2f15e4188f0a0a4a4a4a508b9324bc6d9220c60d61424d96e096489230de5e826ca58db20c528ba92214a92b1a2c614c4792f0b72bc8599e25e36c919450db4a48693523e22c85aa229a14d634b70cf12e26cbf8ea55c45c4ca4a262428ae8aea5e36c98a5216e10aa68915442bc2788528222c47865122378488b9204ad13658c4e8abaea5452f17316c26d8f3021d4b08bd0de2e6569652f62046795d29622d0101dd4d05e17c284850bd26c9284d92e2a44e96e2fc1cca689b23c4951f08f1d41425b95a5d84d88525e48c4b8a51762bc4fc1e45052558ca693513a54448caf2dc33c9108b0a1122858de1764d4db0db55d07)
(k 9 22 0x4bc136306ababa45c679070af40423ca112f2dc2dc528bf11e5d83f8929312145789292224ab48a15943493a33a5e82a85b9761f4438ba92225e9f8ab8bd29417a48a4a17a4582ecb717a16e5190b10e234688f22ae2949d0319172dd0114f13a4fd6504196e28e3588b2bc25e1bc2d89751c9289d125244bd90b33c494419b615727e5442ca8e16c978af0da22c534912f625e4050b0b736c5093225c9b90b3365fca08992965b92518a2e4469232ae36ca68bd41d450c589110a204b38b094248ca0aba45c8085f95124645c5445b90a51c80a6210e33c8b9254bc4682d9322025289897a1a49495a04c52514758d5d06b2dc21cbb0d24ea3e08a20c2ec2ec9f96e5d4a897a14a3085b88f25e4c821c9911e3b8438a610e24a2a24c9064dc858cf58c20c4c84196e5181544bd632f4678532ca232a88db2444bc23c979763481ad4719e36c4c86da5e5785ea0e17a2148b94b1325bc9f8bf19e28c4d9351072bc2aea2a5e8083f85ba022ec33ca311a16e6d8911072f46294215d4bc24aa596e59c4b8a32464dc8389289955c214530d222e5095a0992b4868bb24a8f81f45051f2dc4d8631252b42b4af0b728c4d5510bb4bc5148689991e28ca10509b68386d92223e2dca512523e67897a160fa4cc4bd4519e2b5010850214bb20c4b96e495175a4a9)))))
(k 9 26 0x21c2a44584397f494b783717228422c1a44747c41d3f08525c25c9c93f23e2043d83713a938494971fc41c5292715a4e43d8a613b23c2b4af10a1d4912662be978568de1069085096a6d85a96211f04e3d88b15e15c9f89724e046a8e929a732e49c24a578732e663c9da3e0e63482b9021272b4b90af4bc1572444b8f64645487f08e19cb50ad1bcdb0a92ae12a9493f08a25c1f8af13a5286dc958f6518d19730de24254436ca918a4d4244a512a1fd1f0b16dc61d8f12518a2e49887715e55c9089d12e474a28d24bc9590e5f84bc5f8de3144b88b24a24a838a110a2a45a9961671bc3d92b11623c2bd2516a5e851caf11a68866c57a9a5cca59352826c45e9770ee0c514536d4d29e0eea385ea824d46152b57c36c6711e1655349aa7e17a4e5010afa9a4e4a38af05e4d42bc47a821dcb985f2a409b1bca08bd32c0d83795e6dcc792b1521ec2d4c513309e2669f92b0cc17ac294104488131e5aa023145494a0c2ab8508af29e2a49989b20c13c61d8333612c468a30f66880cc68ae623c145410a12d415eb98de6da5e25e1fc4b8a313625456854a4a314408628f22c46583721c1bc10a3795e1b692892aca10126a4e4db13628caba7e0e65a8772e24e9211a30bd0f657d67266106494294534a12d420c8715e11e4e8b887f48453c9999b11c20c238ce6d84e86d96a494370289422143c9330ca614588e66d85095e1425694708712c3387b11e28c66ca512e336658de2e629457a7e3364e44b89530268a3e2be0ee14a9f96a2be9a93915f494bb82a4a136c2d43715f3444fd3341cb7))))))
(br 142
(br 114
(br 129
(k 9 34 0x2f65a44893322e57c3f89b1562bc5988f13228ca524a262214a39511221f4a98932be1fc8d92f26645c4d8992e449c4e55f11a53c565250a521c63d170478a35652f0a52a6d08969391074ecaf9175b41fd1f0378e2294588912e61ad6b14f30e5ac9991725e49d4710746c26c3892524c2352b1170ab09b41c8b94714728c914642649c9332e651c2652b2b653cbc919544bd0af97a46c83893a5e25c538b30b10e42e85e92652c4ac8d0ab26c4f5470912945a881262284be9b21464bc8386d94a2844d9331b22648da6a2be9f89924a58c6ca0e0c2b8842a5e0c25a85f0d210a3787909960441ca10a617427a558f64e4988179621723994d17a1c4544388b10db2e44c450956162a6855a725181f49f1562e4b30409564bc4f9391b2284518790e217c2883c97a2ccb889929a1cc494b10d24784f8ab16a5d85197e0ab41c20c5ac8928c3084d1761a4988a112f23c11e588c61f42acb92bc36d1b0409364eca39332364e45fa2e628122af98925a3f87711e29ca991915e5b49588d23647c4cc9591f2362d4a51194c44387b13f51c0af284488fe63cd08950ba51c478db2622952f13113d295350a511a22c244a7262a882855f17a28861453cbd4bc60cdb1361ec7113316a1ec8f88b14617c8d9472624bc3f8710e621c4d9252c2284a69020fa2ac5285eaa215e2891916a4c88c8a116a1569287125e1424691f45c0aa1fc4889930a558a691a26c3394722e1f4389b207f24a28cab0fa2bc8d97e0a5224508a314e2d49297615e1f4a885a87d26630840a2e1a42ad310ab28ca387b11636426c990db17c26cbd07d1c4398bb314cb)
(br 131
(br 146
(k 8 25 0x184122639321b22445852719616e308488a224ece89d8aca4651c5b8cb5ec564245472461045b90e57c5397a16e8f86c90217657c6d96223e5c8b089913632c399b123e36426a439621a4288b593b2b660caf0db16232c3891f1b21cd4b11f1b24085b8b146c60d3f1730e22045bcaf23e2c4b905e95e144348cb10a6646cab2628bd1564bcb79952760c4209ad0b9614be9350af49c2885e8e25a4604990af635611272441c5390bd4fc6c8a5ab247c7d)
(br 167
(k 8 24 0x2646325e4fc8d94b276658b907213c2949118e1564989d9b213258852cab2a64ecbd0ab22c156264972be31c3f94d2d457c31d511374d4a716b5bc3065793b0852f44d96716a5bc4789351c2f24d45c9562949b92d29a63c4d963236364a595f49c2d4bb04f4509321f4bd12e2e217a50996254214a71612d4365510b514a09e509020de29646c9697a5c8b091f5342f4ab14714b4bc8d91f1612f45453f16f284c50658bd0f2b98af13631c6c91b15b4b5210b52c42d4bb2dc2e4528a130624c32c478a12ac5bca70a72ec314711222c42dca68a70fe64c2983509249cb78c70a22e43c8bb2d4db)
(k 9 30 0x27e56c9b93b0af5145087b16216e4fcc896907a4645095f1621f4bd06043e95e5845087b2f5270ce2ac31c31d3b0a5142428bd2de2bc5b89da5e07d485270bd23c2849094929a544a983e9b223c438ab15e2444ab2a2c46945589b1425c94e16f2dc409270852ac5898a091a6e57c32d472ea5a42792d5e49091f0bd49c8b08f0db5e4499230fa56ca38bc8fe22d1b0578b696e4b49089109a658b10c52ac5c8db25c17a3e8db16225c9b91b18e26d3929611e2f44f86b13664cb391f28e48c27cc52961c44a8539422c411e9189f09b4b43998329a4d49d8c728e4bcaf07f14e6d84fcbd2ac29c29c7d14259c8f8c52966585587325c3024d45287b31c2854b0afa8a5e8ab0ab4642bc7118a17a588970bd2964ec2149b0e2464539722768d932081314194c7292284588bd09793226c9187b17a6c86595e1729091b25a5bad625e23c6286286b2964f96712347c2985f1232bc439764d86910223c4594724624c3c8a1122126529750ba1264c84891f2de6d8a30a32e45349f14e12627c9a8a5136638578cb13c524d916b23215e3089907a5e8558129322f49694d2dc2ea9f84b92323e4b56b2364bc278fe17a1325b9231b63644089149c2944d87b11f13e2544787917a2c45087b26a49c672ec4fc9d87d13f1514d48126e2768d92d0c549c348d6942276d085084964432cd914d132578284992c2b884c83f9560649191909e23c4f8b90725bc9114d1272642487d1765846c97a2764dc968b70ba20c4089114a588b08ab48579062a4e0b2918db13e25a478a690224ea88479494bc03cba85128431cb90b724c2ac5e8b91b225c408912464b43a8a88923e8a5a3e24e27c4c8c54ec514b895113e24cb696929a4b52161cb5)))
(br 139
(k 8 20 0x2f40bd4955f31c5889cafa25c5d85ca6213696862a565cc17a4789925a2e4ab13947c26c711692be2ac495272fc2f4242a69395cc5a8b298e60457d1f11f11f31d7d09997ab482f56349431c930c52e68d85e531236968989254ac2ac5e91f13156cb59252364ac589b21b20fa5852b24a2f4558a6a3e5f96e25e12f25a26c538bb28e2dd912ca684c09452f51908f265af284b71252d42d48912a1424689691b1cc388498b51322ac9998114f3152b0b52668f84ccc5464214284d912e2d44d91929c458bf09e942584458b530247c968aca5e4c42151b09b4e45f87129429e9593d0a54fc9c94d2765141248d09b314bb09e9761ac8d8851695cc2887d16a2be9292d23e234c09192f417927a5096e2d4468bf1122f5210c097a1849891b18e2fc2789729a26c6c92114d12e5a8a1244cb)
(k 9 30 0x8f82f49919652c9395925a2ed2f0ab0cb14b2f52f16a49c5446118a998978b932a1345a8897144bcb8b1212f204b727a2ac959962ec5f88933a59cb98b316e5949a84bccb24e25c559652e625e5daa25157517512d4cc5f8c50ea2f43c9c5362625a10c5922c08a48479963145eac20e64cc3d88f0ba624a592d18e32cc08bb0912145102cc6b27e3265192d24e32c2f4850c2978db2ce2ec5f8e20ce23c9b09122c43899899ac22a2a593727e4b45ac999224d47d0850e2144c59450c5264478a312632c4f93f17e27a2c2b497a67446852c999752b61ed3d3026d44585e93225c5f83999617a9394531a1849109909332cb50389723147d17318a40a4a2c260c4bc4893257c5d8628ea18a5c8a4a3e08a0af19697932a884791f4a43144c90e1764945117e25e047a4aa38a523e5c4b58a30e611e659220a45b97a0fa24a15e32c4f8bb4bc52d71127624bd1c4b3b0e11e59c658b317a538a293d12e1849a82aca8a661c45b92523e2644998917621ccb0ada8e5656108149d7909793315e26cb51722444bc9f93329d31))))
(br 129
(br 108
(br 131
(k 9 22 0x9783449d92521c698d32449f88f27622ca708749c3a88f92e26cb10fe0ce2b48b8a72a24f95510a2aa2b43e98e09e47c4ec8f24a4bc4f84fad622422ca113629c429550be1a4bb05193b142554469a21fc228550ea1363e9261a65a853826d4708da8ea189921c28c9f0a32d451c6324a18f2f627ca31bc344928fe14e2b45a8990de1f4b9a2e0fa1bc9293b31c29c5a8b128a52c519260a9ad246c6f49c3444c8b534c18e488ad14eb597a16a13e5e98a28e1e423c5e86994e2ed2f0bd28c4189712f1d44f8b131c5d87d16228c58c6134a13e5a91b28e18c228d109b54c4cabe13228c46ae615f4fc658b19a62be58c698afa4aa281a29788b162a2b4a2cab989e8b14e42345d8932ce56c4b96327e2d8b8847a5e6291b45c2ed2704098e1022d52f17a2ec6884b8c729c2ecb12369d85882292616d4b0be8fe2344789310652ca889713629c6884b9961964bc494bb34c45d1b24e2369d88b8bd10226c5192723e2843e8991624947921ca5)
(br 99
(k 9 30 0x46d2f28e56c2cd4b23e2869393508e2342f8730fe18c4187b07524a4d8a1264448cb04787f23e234378a121c5f87306a2243a89f2d645cad2b205990e27c9920407513e224991f4569460b32644d9210f6234398d1142498aa8698de45cb49592422245188d0f62b4938d129c0544531bcbf2649386b0ae28c2586323e26c5687b09b2cc515472961664388d0539324295903f97e2cc930aa284910a72ec1bc4c89c9460a28fa2649f10e12256a5e2628d8ac848abe8b8519261364843c96b17e45c3794e1464c4a29273029297a13930e1bc99ace27249c8b93b1461e4a8a7a27a46d312b213d1962b51726623c8d8a32ea928a191726a55492a3e19607b2346f26649451837a6a142938c50cb1ac49ca8a7622e21c928439a21f44c88f07f2cc58d2716b24e5e8a8a763155f0a8917234998c51464e58709109650c3c84c8f61ac3f88734c196439250873445d8a726c112262a78fe28c4d88d18a4d4659391a661d1b09d89934c26453d3b0a6224790ba28c1751b24d2f0d124a40446859a8625ec39532d615c3189297a1326293d07f47c99a961a60de47832c6f2b451897a4a25c57d1f05552c5a53927ca5)
(k 9 29 0x12f2f49594e146b595324a24e5985da864d42ecd30a517634cb50d35f451d552961765dd5f15b34421c51c4732c27c3ea7e0a151cc504894e1a647c68867146438b518a32cab0ab0a3314588d12a64ec6992110e4b829c2e8558d627e5a4b113f18c9099614f13d2de5391f2ce4bc3b94a48450cb12ec32c2f88b0e61ec418d12428d859ccb26429c46c1bc9934cb30bb14e1cc5984b9a2478550b11660de558e210a2b43395911e14e69871112264508599a21cc908fe1620de698790aa1acaf8992d427632ca714f2c4af967242154478630e22348f8d11f42cc5ac9903ba4a14aba92f0da4cca28a72fa5a44289732c9083e8851664ecb187925e244a10b323c21cab0bb1fc18cad0a50fa4686996a4f84f82149f2b20e247a4a51c2a96d24223429cad16949c8d97a13d32cc494d0e22044287f16a2f49298124214a4791b15662a2e09f17a5a8c524c0915ac4bc378671961292b0ea4f9a640427c8108a1225685992615a3195101b49113130227c228634948088134ca726427d1f07d1fc0ca4c9591022ea3a9561562448d0ab1222a873145049a2e104259591021dc9fa4a5b42a88d09f32c5d897049858d17166928be90e27629897ade1961dd1b12e154d312f19cb688f24412c22c8f1cc674b2aa22ea8f84395a58829c4ca5e46c4ba6a22e27cc513b03e8ee979592a62049a88b14e1fc2a84b0e62b45594613e5a821c488de56421c8b0c60aa5643793e15a5585448724c564a716a14e5197a125236be892a5e102264a7856a2e1d42290e1565387d09956c3f86325625c68453a762fa3984391a564264a318a2d45ea4e5f8238b10871f49b)))
(br 90
(br 144
(k 8 24 0xc731c3fb3629c932725cc4b94b1021966d8c550c5788b9562865d49f0cb5ec2024d95a56d4325a58c39977306404b784b8fe59cb093327607a978a395a6785793332a4ec8d8ab27250d350cf0568a733c9d96b17645c2ac7f18aa18af13e5c86789798a25ca194628627267a4e14331c658af27256c4b8c514649c8b97e0b93142de25ca3a8606b12e639366d86d95a18abd86291e30631d3509f2bc3362e47f11e51c4bcc533c31c478af2e629a67a4e26a46c23caf24e25c5392d22e28e678912c436c2ad351353149c9811766582bd2d09328e1e45796d4bc50c7f12f5ac9c97a838a38cf17e56c998a38c527627cb6a9e28693a5619e095142564cf27229c9117927c23d311962ac2c2559023141225f94b2b64ec499270ee33c4f962162578559724acd3)
(br 150
(k 9 36 0x2fca316b09326c9386d8bb17226cac85889b525351354e447d634bcad9312564642e427c5e94731c36cc784527212ab193533c174b109395a5f8af9711f40be678b31312fc4d84528c49cb894b1624fc9c89713629ca38db15652a862f203933d7912a1a431cd12e21fcb594b12647c3a89f102568b10912f42b4bf0ad1cc5bc7d50cb49590ad57c5952b05f25e26cac9690026244f8ad29247ca312b2bc674a4a724c419e18a32a680b92c65bcad97350c5899e2bd792725a4b298329659cb58a51362f45d893a5e286af81ec49a5e49c29e428a52be23d4317a4e4204ad31c4046787f2fc29e67a562beb88c7a624d51b093a022fc5589f27e4e49589797129a57c9f94717a2fc4f93917252c2fccf50cac8b134c2b68d92f45c31c5788f8c714733d1929e1f41226794717620caf91f1352bc2865298e2563b8c60af1123188a2724bca694358c4bc8f8af1fc14e2fca98a32c633d432f43441f4a7316204c395617a25c9b0ab34c62c8f89b14d19e98a2e658af81e55f14326c8b92731c23cab09315627c238c0936204db1912022249508f2c41ec29a479566885d95a27218f23cbd28e36c4989f0e65181bd271265782852f1560b66d84ba4e5c8244154489b69397115e57ca399e312204bd8cf22e1426d9962ce2ca6c4b887d0ea22432c5248f2c54d0db624624a515f5d40e4b90ab276524af16d2ce2e4c19492b657c27cba95e518a69472d6a58534db0b652c7f05e9624046593611432c5e8351722bca58c758c296489490ea5e4308b919636c8b94521519065857ad62545da5e29c5c8810952acc099117533cb29010cf11ea585098b24e22ca595f2b663ca189319e589a61462ec1f4cf15632c448659020fa2d8ad1362e4a59394d507)
(br 186
(k 9 27 0x4c834c9314e18c072979423446d99e19e8f92713e4644b8a29351a683868946142ac827c9392b262978938d326224c808bd2144bd6d12f15441c6d8d326246d4326a4641ec9712f0f61548f8830d61dc4b95f1162accb031cd332d5904c49331d4b0b32642d21962a91b2720644fca71792ac4f85596626444a5e4648f1170a732c699621a22049a879112264659465294d0d115a2e42386b14227c5e94b1b6262262569012362f4658d131c0ea6596207924a639321968c85d94606394246c588ab4bc9f863a4e28c3c91e12f31c29cb10a136c4bccb08534c5d8b906149416c7926a83824a9798e5645e8a312a59936049865a2e63c2e8a712e58823c80a2ec08691722024c8c08fe30269831ae22023c85ca621a626249ac627c264b312709727ca31b652893ac224e5694d2fc41c5f93333c8d893107284aa88928a29468af219e9d8528de2645e82c57934c4948093e1670646996128a558a398e20241d2f01799b5e40bd0117e938528cf1b62ac5e4951122643c8bf26252c7f27225e24a2fc7704480657cc709329c284971252b2939670cf47c49cd10990cb51c4bd272c45851912f10134d0758c17a126568cb13223c8c8a320e019361624c44c8568c7344958cf2be46436d1f16949c464bf53428e53c4952733c528971362024f91f09513e5684c97a19e688bf11e136499192ccaf)
(br 156
(k 9 21 0x10718e33c9883151719e18aa389f93613683851a5e2d898a9a14d13b51d871a2514b096b17e494be95e20ea7862892a2e18c5f96129eb48928a1a2e3069794f1fc5cc5a4a525e5f4a39ab05b1732d2589072360b6508d125e51cd58be88ad28af29e9389390725e51cb596129e9a8a385f93128a5dd832962d22296d2d612f4c5590d124aad8beac22b2a194f07316d8328a56cb594d26a51c4a92720e564a785fa8629aa5ae66985596b29632c3f8a10cf1b6488a532e5ec53d43131114245ab052d4d314b996b1b62b44c8bd1225ec6895e33253c57a6a8f89f47c47cc52e2524558d32b624e314a491b1a656c6f13653cb2943107294a29612fa4d492abe107286b289db0e46c41cd12ce5644952714b57cb5898a2e53c9784b89f15e25e488db14a3824d8c72ca49cac8afa925a445d4526aa38838bd90a19e659672da1ecac9172d21b6938a597e13f52d5b1312b44955f12514731483a9227e9ab0618a2946896d15a15458862a8611665852a4e4d51f58c1e451867a3e45c4a8b297e2be978678a58c25649291f0ee28d31099314b3)
(br 180
(k 9 27 0x13514529658d2f0fa2e4458db16746c8f88d8af08526a264a11729d84d87d4fc33c7922e83857862a0e29412850932c8833c9994f19629d6124e294c8a562aa51499949256b88285072b417a49c9a97909a8ea19e4294212426cad13e1b6408308bb0ec55897a2e18ac89810855c507266d088393514d205190c55940c5104b917a0824c8a50e0916ac89b25e25e6997901272436caf0991023c862b225c52513f46d17494d318e51c8f8c68d341c4646314d15434c391195e45684fc8c97e3f8639364cc34c3a96d312978a58929a6d08c8a4e1794bc9594b2aa6043c91959c27eb28b95642f44bc392b24a9451a1181342a58c214d41c499590f247c5694225e4fc2153b26647cdb24429e4cc3999e1a6978930932644b89f11e0994bcbf34a45cbc8938534af314b193512e29c26a3e96f22e314a699e232a48bb1a615e25c9907d29a65a0e1564bca794912625c249171322d827c658cf4645f97f09265cac8772564bc9992712e4d51f0478a31b64bd4d1964ccac93505e16c9b14a19e2bc5ccbd23e2ec5f8cb12e12e488628a591e2bc3188c99626c0ac7b2365ac4b84da9223628c931595ed4d14a30649c8d8394d43c89390723c938494fcc38530cf46c8b88117e25c5d8a519624e4887b1274ac4d89f8a513649d2f0bc0fa539a617e2d64f8970f21b46791f2fa1965793526432c4d8c7a5e2648b862a3e14e9389709b46c5d85f94a5656308f25e204ac8db0f25ec8b89307914a5646d89312e14cc9a3231446c7b0cf18a519630cb34c4c89b16d252c41fc2ce3799e2ac498bd09b2c441c3d9a619634c8116155449d5915525ec486392746501)
(k 8 24 0x18332c2be6258345cdd89315611924a18491136254991171ec2fcaf06599e2449d96f0ee6d8850a1a4a4fcb18af2024d495ab22364ad671172766381f48d92533c558b91365188d8c1834a362148c96733c9d8be92536c57d611195349a851ab215e55a4e2325f4af89f2d64ec8ba8e12b51c9293b52c5f52729210c2c4d322e31cc4b62162d084c8f252c265350c722e16231cd35c4578b8abe0f22bcbb831d7950cc51430af585330a715e34c639a21251dd2b16151c5e41fc992c20fe5796314e13e4d8550cf28ca3857a4e808528cf2565545ad5f46d2f0a1a5e49c4989798a17aa58a51726643d8a717625e16f4bd4324e4644b91b31c31d3516332c52449d6129632cd109fabe25e5bcc549450c9d867a6a18e4d89da4e26ab98b88b93144fcb79566d8978379622f26796523245cc090134d07))))))
(br 144
(br 139
(k 7 24 0x41c66d6d1565f42ec2a855a0e5d44084f8912c4498498ab0de458658e617a3c8770bd1fc24d1b34c5981123788132c9c91b16624c5587f0e25f89c97d33c20c851472d62fc3f8bb2b22243a89311e41d5514e4e43292d10a5e8b331c2c48392e0d341cb90ab06f2fa5a49698e18e4086792e5ac498b92b42b4638cf49c31c5d8cf1621f4c5)
(k 9 29 0x12a28a5e8cb08755449858a0e26c5589393527612b28ea78a7a6a28c53d3b2662a2a69270a14e4cf15617a131202469471b6284c497353ca29790bd26c9a92714b41c558b32669795e05383796216d53d070ee5787b1b62cca1a5e4cd6b07d13649c1f50726a4f46d9332865acb90678aa92f4cc8388397a23c9a93b10724caf23650c25c99857a7a4e4988730f650c6d88f0fa26c8b12f49cc515132c9a8370a65ecad93d2962cc5c9332561e46da9e4ec4b8cf28623c41c5e9161dc51c6790e29c9f03795a28c3b88f0912c4629270ad36c4b89f19e5f85ccad15e0de10a1bc3d94e1fcbd3361222bcab1274d4518979554cc2bc9712a08b2ac4888d12f2c4a694512a46cbf0a70ab2bc5894207549c598a128e2bc9e9450e22c430850a0e28c2bc8526625cb90bf32c41cc50bd26c156bb9470ab29c4796f2564ec518bf27cbb0ad06d922538af26a2864d8448de5143e8468a7102634a106d95b17632c9c92f2b48709b10a4982441bca3a9e33c3091b554a59392761515543ca62194a297a12f2845a4cf16629c1ec7d1552045183d93611e28c934041f436d3331414f50cad27652c498cb4f451ca19012f293815a5392226c4bcbd15e2e44e51b3360fa4b94b18a838214154912844381bc554c394b53c32a5e5146293d2f49d88313128c4b8bf03ca9e568cf1724f98e10e2bc5587b11e2e4bb856ccb031853ad646c4d9625542f47912e14e508389722ed4f0f614e47a0e4ec2fc9f04f8bf14ea78b91266388384794f2c663c9795310e4ec2d92b29c6287b33c2ac25c2accf1362ec3f8b30cb29c4793153c4f92b17e45853d2f49cd3))
(br 150
(br 54
(k 9 26 0x1a22c5650cf2243a95510a284214910fa2549a8a7a6a8395f17914229e58a361964d4711351fc2b49b0d1464a98979b64e49895e07f32c8103f8bd2bc538979624d493053897262a38d11621a26d9352e42e443832d3526224c8c92b2bc539562869984647124e25432ca38ba9a24ac4bcdb1265793347c41c67833c9995f2bc45a8e1dc4e49723229ca193e11f2721d4659352be08b1566587727c2c4db0bd46caf0bd2e42bc97286b58a78a70af122568972fc12f1565ea4e47c2e87b17225c4088b0ad2024c44791f36c588a394509108717b194539a251429cb91422c4db15e10e5e9550af1fd070a396229ca19961b62545c8a325e4f8658a115e9a89a94513e1c4518b92fc20e5e93615a29d332ec1fc36c29c2bd2f20cc395f1262f4358970912fc518895e44cc550cf06f27c4989158c284450b9344345190bd13e4d86d8b628a3449c87510a4d44091913627c5c90e0912f49c8a11f4c70589192ec5f855a5e2544992745c102ba83d85a4c0aea62c508913b2714a487d0ab0e233db141cb13121264289f18e0b141c21c710fa5c42e88529245c638cf13e9788385e9a2478539752fcd3)
(br 60
(k 8 21 0x15e4bc8384bc1264aa0e5e88128e4bd070ba25459891194d108b29428e5e9532764d54f11f1ec4d88393e36c4b85d45e9a24e442893a9e1b61fc254c395e554ad08518c2bc9726a6788f91b14657c28d2f10233c4f8b10fa5f917053a4e4d4239190e21fc10e839a21a2a285a5075ac36d1f14522c22c5397e14a4c51709114a2bcb11071b64f85889f0aa2445e94626cbb147143145244578439391425a4a49012948f93153c2b48507f45c8c8a192f26c2fc3f95f30e26c8b88bad64d51b047aa22942a8bf16624441ca11f4114d11871a25198e18e07f31c319354bc6886394e2c463ccf0b61c42f54727645d33)
(k 9 33 0xa52966387d07d26c4f0c22ac388638510c22accb1662ed2f07128c2e8529b618e4382f4af2544cc8b12733c1022ad2719e2565789b0a31021893928428420507202698938d310e8b8508a34c429c5d8972b252c8f9913622b44088b06d94e518c71792e2508a1a661428b88da625c8a384388fa5e3893912657c9891b1b6578552aa688ad13e28aa7846d2f1fc50883a861165888f9661a263c8c8a3162678a89470ee33d33055a0e27c5893319e4b8464cf29c0e453d0726c33c2945394f13b46cac8439565789b0ad15e4785e91625c146678ab15a5987b10236c14cb149c28c838a72e415a4ec498a32bc5387d12e50c479192fc8b80c6a1855a322865e85314a27c4fca18a52721743591b31e11ca391623258a0e54c29c2ac569a29784586d94e5f88fa662b2294b5a2e22e4cc6894715e1672b268a0eaf850ca28a514228c4b83f94e6d8bf11e20e5e8b10f645d2708393e4d97615a1b621ca58c629e21c569392f48f8a52322fc36c532d645c2860de3d89f16621c8b89b1269788ba0e33c26cdb0509b6538fe1191025386d8a53062f45f8b32be1f44795b1361ecac91753c51a4e05527219623cb59071121ec5387723631917294a683d92626ca29a263821d312024aca18cf24e08117a344344bb4bc2547d11625e0fe53a2e1162e84392625c284cf0872e420c2c86b2c50716b28e2145c98528a554508d114a20ec1a361a221c8393931c5ac9798f32a46c3b9532767145993918e51c5c98916227c458cf10aa589889caa619cad9012964aca193b24e24e978cf1262e4bf34c91)))
(br 92
(k 9 28 0x27a1ac51c4091f17327645c9fa0e1ac912621a64b8488bf2ce4bc529351554c46d96146c12f24e52d071322c5452623881221ac8d9a614438a8a2c46d89f14e3d8a291606d9228393123e2cc4d86712e2fc528b113e28a3897608731cad06395a9984292715a41cb087f35a6149a95523631429cbb30e294a30d318e464a19990925945e8892a233d751511326885182a2be94b2be45c244959735c45188bac229628d6b16146445cbb214998b15142651f1a24c43ab1a12f244419262ac2447d1424288b296584ba84530e25eb5825e488cf232a29310a29228d8512c21c41a97518a27c5d1455645f8db09910e27ca31454cc24cad1623443a9352bc4bc5ad3d18e2f28396117646ca588b97e28c24cc509109141c5f8c713e258359970ba5548d8bf146314208bb13ed085f88395e56451962122248449a210e528db49428c24c50c929352326384bc63967244cf51454448935236938639420fe8f8b1a2e0cf29657c4b8c50f645c55a8a28c4093514a5ad0717b4c4688a297624a5882ac438af1a233d4526a314389b634c61)
(br 156
(br 60
(k 9 23 0x28e4ec68899a4e4d44987712e36cb58ad0bd2fc5284fa4a19e2d82c4d128e2b46d95112e29462a0e13b28e61c6d9a24385e87f29c4d828cc508b0d6678871a22b63f8a708b41c29d3514f49c60d1b11b2fc4d53b061cc523e4992713e92849468a4e2945396326a6d8978cf4c427a9790713e4d95e45c2d215e6d90e28c1066da3e4fca9829d274bc57c7f0a514623ca18de25eb5897a662a228c9f14349441d351074ec2c452827d5f21cbea2e0b121c25ca50a529ca889514627cbf0970f628c478bf3143449b2ec2c42eaa3a0e544489830be1fc5789f0b133c9888b90709933c5784397627cb5a7a28e4ec6793f35a64441d691221fd1b04397a2846290a27a33c5392523c46c9d89728ea585d89319e23c4d85e9a25ac538af27e49c5989f262ac83450726213e5d95127646d2f13b13e1894f4515252c2315170ce33c979312fcd30afa9e45cbe8c3b7621c5984391751cb584887d47cb285ea6613614a1225da2e5843d8d32b6122b584c98a14e5184387b2b6584578de19e99857d4f52d3d09127652c6d89f19e2f42d8870fa114a786d26a31442aa22925845104d95a3225289f1b69289e88b89f25e54cac8db5f4678bd0ee18a1e88f23609b5f4a30da2863a9254c42442456b366166a387d0ca1bc519272a222428559344c7)
(k 9 31 0x839251b6578b31465ac224a51a619e8b85e94e146438264c525c21c166438c54c4c70af2b461c2d66999650c28cb193b2eca686996616649c41c8b9a61f445d3123e09e29d4331c49c699431d434ca18a3266184b087d57c5f422e9e91f24ed0834cbb26c45c3910e2fa598cf0fad28a291215e534c528434c5696b2861a6a2893166264639c934a4c4929650892f4510b2ad62d65994f10e6942f47115a41c5cca75444bc9383449510a0aa1c5251b624ccf15127c32d070b114ab48a70d5852af656c344db2364ed270bf17a33d5116524a2549789914e36cc29491425f485262097ab2938a141c2943f94f20e614cb2bc17e5f4ac8c5b3236cb48ada369382fd2750ca396b22e58d4509797a4c465850a0e45c9b27aa19492b253c3098d28e514978af2d228c99852a4a2243a87b13e57c1632954332c159494b891b2caaf9813425aca38611424c4bd1070a513e5fae617e156a193b14646c5294712e32c6d96b2664c44f8af2c436c2b28397a68812a688da4bc36c5e90a154a7aa20de1dcad8a311649c6884ba0e29c9b2ec47cb294319e514a49310c623e3f86da0e136a798514313692a962fa2360f646cadac60bc45cad2623f852ada12758c9b16530aa68678931b650c8394752c53498883a361d4a192518c19456d4319c2bc5284729ac38b28568a54cc4bcd1544c70bf16b08713d0972ac5e8a727e524cba86494cb0ce27a3d893b062ec294b345c9d82f49f214a58a111e24e9789e95e0bd4f4c19510fa2bc4989f14249c4c8a729e624ad94b276344c712f33c14332ca508f5144f56512a604a894b162a38c892f2968d8af8bd0fa52c378a708f06b1a2ac9562bca8868aca1564c85e94361c2e85799e17a63833d172c41ac930cb18e2ec8d95b29e52c9f8a715e23d2541c27e658d115e51c6c52f18e2cc5094b2362f42a8b10af494bd94f12533d3134c91))
(br 72
(br 162
(k 9 25 0x12749427c679332f43b8870678952f4448773442865892e09533cc485d06a1946d89714a3c89285546cb586594e26c57c678bd0d64cc27a32c3faf257c4059d25620e8c94b126688a785d5542f42f54f21446457c8c99625c3c8b119e4c89e893b0652c97a4a1961565e91e5782569795e5ac528a70a741ca122e22d070b620c155251251bcb98772ce1e4a8841d252bc27a4f91e15e8d88b92e15e1e445a6620e93841cab344284a710711e6d82a8bd28cbb12f24e46ca79252760872bca52d624c4b91715659849c710aa464a196b17a25c5c5251162ec5383399e0e28b84c88f2325887f2fc1ac49485057942a795117e29a24e508aa1428b89716629c4c88d89929a688928439251bcb593314e11ebc89711b45c25c2f14752c838bc879142154bd08f2642be4396610e45cbf2940b346ca513e24c6d96908e20c3394b17e1a24c9631362146531c46c3454706b1a246ccb89931c4b8ab0cb0d631cac8bd1660b14f4d09bb12560cac9892fc32d2f12f2144bca112f5349d94716946c46d0145c22e9794b28e465771471a21dca193b1564944ba5622e60c97868a4a9382c4550a125c51c6598e46c7b14b11e4940de5893267854d3d1325dc4f55f0bd2545651919e07d494b1151162284398a729e978294b588f1422ed2f5cc50d4b23629e27abca8e1514bc359a225e4f52741cd3)
(k 9 33 0x678a3a0e5798d0cf1a26383f8f65642148129a69431c57a6623251831ca18bb20e6896915e4ccaf853312205953b22a8611161b43b91a1f436cbf1362cc53c4d87b2de1f4af93f23ec78b3236aa96514721c6888b13d08d4bccf14753427aa191f2a660ca5b4215e5f9592f45940fe28cbd2ce25c59aaa41d6b04bc852f44592617e19e688bd2ac2bc4bd4727c214558af13e24c2348c99e5382bca32642d610a31c492f45390726212aaa856966044168458aa25c04695a29c5589333a26431aaa679a210a2ad7d17e12818e28c5395a6941662b45504699e2ac5ea5e1f4499a22b699aaa0723459d3621c43445faca634a68996d415a19e6393b2d6b289311a32c5d82ecbf132558ca10a2545f88b14e32c839a63820b32643d8cb594bc93315a19e5192f0ad154b1050d790876943097f2d641c4c98e24c558b316246441c9f04329c41c3d0e22d623c04a21da506b4bccb07a2cc58865976578839431461c4a78bb13328642aca2764bc558639b62c4a7a4e14614731c3896b2b4938d12ca22c31ccb2f40cb2649d8ab1665783d2aa2345d8c711e47ca78552fc26618e4c8cb4bca78a5a0e22c3085510734441c7f6341a2978712f24ec4690724e8d831c31d4706890e1c45e8ab2d69885390a9780e297947695070cb594458a3a4e0c74bc939b553c4bd1b34ca5))
(k 8 23 0x3e85782f4991852f12b067a565e46146c4b8578612ec53c870890c746ca5062a5e928938628cf4ac47857a7a25c8c9431c42f44c83894a2eccb0bd18e2951706395f1272ecb488d28e20cb994b4bc4989f27a4fc9593b1561c44bcdb4042bc6292f13e21cbd92719624a3795e388970872ec5587b2a20e2528a7a021062ac990a51562f5170ab1940f28089d9b6264558cf12a28cb094e83822c528e227c4c90107145c6592514e69841caf15f2eca69430871e450cdb0bb4ec2bccf1bb2cc53c8ba3615e958678c74cc25434d2f20e224b987b2662ec558579b69384fccf1962ec5ad5f28c29e4ccaf314a1))))))))
(br 108
(br 131
(br 141
(k 9 24 0x6592712626c8753c5dace60c628d31460499224392318a92987057926688928a39465a8aa94d17628d2102f45dc9328ea595e2ec42ad61462f4b3abe24228c7b0a7a4621c4c94e1231e4c793f11e4e43592717657c538a30a31ecc7096893ace5dc3453926e68d4b16b4fc9498f09b0bd2bd2106893f29217cc887313612c9b9463784e4d12be535750a351c1bc3e827a964e45289924e57d4f03d93724251af213628cbb89929c17a2854b15a15e3199511a5d44d86f14e2724ca4615f53c2ce27a8e12c53c5e96f3622ceca9a326e4e4a2a4618cba877146438b494d2724a5252dc2942f4a2a424fc4c8c51a2242508d316317a5a843b06196488c745c1232bcbd14626e4e4a78a3ade52c0eca31254fcb59a610e1f4a596727e2d49dabe0e24e5510871cc2de5e91a14e1a65287134421cbb0bb50c3442ecaf13647827e538b534c5d88f45c2d468a4e0bd29c478f616a10e6987d0a52ec1f45a95e13291834d4f176908aaa6e26e2d690a7e17921c9b94d2522643e9494942bd270993464fcaf94352c16a5784f17648c438990bb45d6709314a1a24c89b10e2eca32dcb1)
(br 147
(k 9 29 0xa29734bcca8ad14e494087294bd2bc368670e617a3193d4ec24acdab228abd84bcbd52c14a2d89b32a698378f625c24a4397625e21c5d0a515114d244968f64849b94b31c2942a90214e0ee92afa12f176928ea0ad1ec61d3b12f2f48509e94ab28264d112205d2bc3c8d32943d8538bd1943a8a59671025443f87b1364f5651456541e5872420bd29c8509792156c4da9e0992bc969420a5136b28912c4284bc94f2ce26c2f4af2ed2314f142494c5048c3d8a526c6f03d97a538a11a208f2f4528d10ee1fc3989915e50cbd94625c5d8c52965a86895123e2142965441e5590a54bcd1125534344810e217a808a592f27a23491b2a2142044c92f24abc84bcd3284908b64a421c92885346af848c294bd2522964c98f12e2d95f53c29ea598a125252528f605b2b24bc9288116212c21cd156ca703e90117a2d87b05b0fc1d857a421a434c9918f1cc4b85798a5a8514d131e1a2a989928648c428c51250376549496a4bcbc86f1ac1212d4bd29e2644844f50131c928b126c1fc4bd4324634421d0d0d11ac4bd2518a16a4785e8b147c494af2ecb7)
(br 144
(k 8 24 0xaa29c5910211e1a64096e1eca1840a5226cb524628a4385a8da27e4285a97616e29c8d0c610e458588a696a16a9188d0de28c5393e08532c5a95a16e214c70b510a5b4ba88b0b532c2d4b12de2ec56a2e22e1392c4d30e25d44788717622c448ad18e328698579163a86582d453caf32c4dd1714656c5549b2465bca58632dce284f94216ac18918f6296438d30b522c2d48b976628538498870f61f43a84b28e2c44bc9f0bda465da8613e6285d94f52c3156d0b187f0fa5396e14f31c6f0bb0f22dcd31460bb11e458b70ce29c3798114f4e45183a95a5782ec5b96f2a61dc478930de1ec3e9361263f8a30892bc3a96d0211764fd3906934c6a4b10f25a8538c745cbd)
(br 156
(k 9 24 0x50a5e13e2f49da2e50c698b1b620fa22e97b265ec458bd88b14f2ed590b689e1a653b0e10e4c93f08b8b7284c395f2ea14e2641c51715e24450c932b256d710dc98a9b897a469e89d89f17a6145d97552c2b254c7f33a23c8689b49417a2bc5689b16e314876041dc8b94318a25c458af06b27cb50458af2461849b2a64bc1764d90e24c2bc770f62643984591e25c5344b8b695e5b8a1a2e29c2942f86f1222645092f30e196194a70914fc45c5b92e16e22cb50a121a579a6588a38af8b727e21a9788f2ce47cb12761fca18c5091136508a99161226389f28c6945a84bc9d8630aa684ac92361cda96231c228870e25d462aa214a0ad1323f8a557c8b93738a2c4a392302d92352c2b62b44fb129795f2965e91f29e4dc2d92f12c4ddc514b31c4bd511af32c2963592e29628c730cb0ca54cad96212f31c438cb0e653cc39172463d8438ad1422f4bb08729cb70528bd1fc910e6ad91715b5149f84996a2b2b28a7aea2a6478589162ec56d4b0d794a5148ba6e29e45d8b15b1dc10e3e8a128e52ca298528c35858a922fe53cb193722e92854d4f12f56ca5a1a6982dc58d3f2ce1c4c19770d351c51c75356ad9852ea5244bd870ad94b2925fd2f362594c297b1fca791705b8fa51cac9170e22643998512221d0d1171ac9bada4ec52c2be5199b2a653c3d96e14654c8b17613e4893b24651c21d1750cd1)
(k 8 27 0x28c970b109734c5eca315f31d630b148cad93b25e2f413e9188f13660c978978e22d41c47708728c3e8a8a9a25ec489196b57c9d868a8e19129a68ab2096276bfa9e14a14a688b528aa485b94d1a648c9d9471854b14e12e1ec3097529a51ca78a72ce4ec458b517a32cad92f45c2a2978770c658ca18b659c9193f0a327ec598315b5ecd12be2c63d824caf11e56433ad62ce2947316b0f658852cd12ce4dc5685b25c25e698af14625cc18b12be5aca70918a72f44389726c24c538750a55fcc708753c52ca796351c162699ab14528c8b0b717132a62cd345cb4ade0ba9a226cb88895141a8a11692b4408aa96e5942e8588ea16528c488ca1a68b84894e13e5a82e88b25e1621fd171175644048706986a0c2a188129c27ca3294bb)))))
(br 139
(br 67
(k 9 28 0x8f5f44294d1430b758c458658b30b32ec5f8bd162484d314347c244284d316617e3f9210bf2ec5e98e1a697834d871530fe45a6e16607f294a11a21dc459210ea27c588911762b45f84f99655a7213717d565432ce53c2dd6925e534a9ada2864dc8d17b0bf32c5595314e92993332654ba9c131265cd29812da5a4b29870be58cb731e67c1a56f0cb4bd730162d09a62e6b79ab2c623c568bb4e53b0528b1aca5d4b716347c9d94d0ea9682dc14aa98529a22cc5e85e97658c17cb12de4dcc1865a5e6984f4d356454c978bf31c196a18ac95a2f64c9161420a114e698b11165289911e2185b9372ca9685b94327aa3a7263c46abe1561965282ad392ec4853b33224ab194d2ce4bc5f88f0b1a725ccb70f26284bcc725a5345289924a5a55b159181242a196d2524042dd0d1635244bd690554e42ed3d0ab5cc2b53b04296e16e5d9a628a2fc31d7b26412e9290d1320fe5ed432763389e96325e30e2b54356c286c88d12425ecac8ad2b615f495635346643385cc7950c3593b18a284a693914a2ac8f25a9385f8d31471e4338730fe2944292f0bf2ccc7881025a8629c930a70bf34ccb14206f17a538b7abe1c46994711e61c9698f2ec1fcba94f0bd514a69a128e5eca18930a534cc71451a69085d8bf3144c4ba9732d24a4969390e22cc9b89313253c514ad94f2ea4e438893131264ca90d26e97947102176c08ba8a6a625e81dcbd15a32d6514524e5f812c9931418a3f8670e621a6986f2842b45e8a698a90850c529a649c5d90d2c4322514b10b156d252dd1b)
(br 82
(k 9 33 0x939750b74fd4302f9a69996f0e65e4a987717662d5f15347c959990b315f31c698ba0b734c7f2b628a0971ad430ee54cb78bb2b61fd3f13311634ca70c99669289993f5a460d4f27617350c9593b49c49447d712625a4791334dd3d13959c34c34c7b2b64ec3b85b976234458911262cc538a78b732cb105d08b4cc12ca793b4fc929272ce47860cbaae632c5d898af261ca29252be2cc9b88b46c5d434d390bc8bc96e58c69a662f24783d9964949ba863143f93e0a12dc2a88b11e47c4f9b115a4dc3c9274b419634d1b06f05d176399630b62ac46c7f029c8546cb193311b204d32dc2dc991330989a68d8772cc2ed430809432143e8891661fcb993b1562441bd1b49c2722249593109e5d8d30be176398991ac1125d85da3656846cb72c42722344496e244d1127068a025a51b23c5a49393327e4e4598ab322514264d10852ec698931225e89984e5632ec2eccb11e4dc9f05ba726285d8b149469458d392022625d93f2b6564b793d0e654c99853d1b27231469a4e4ec4e51f0cb2b6a1868a4a638638489761229b8d34b52f)
(k 9 26 0xf231c4051b30a25c5084f813927c932d4c59a632c2f51b11e14546cb18d10d69f83689992d1022c690897a36698908fe0b42289c9a250834ca12cc24269b0a0a10a11969b90d106404688650f6a288111e63831c9f31423c958c516634527050d21272a98658c217cc59670e65a49392b25c16a204a70cb25cbf13f2da4ac998350e646c699692621144bd4d1a22f43284b97e29c8d2dc10113e1c45fa5e1cc9c96717a60449cd1514948970ea3144086d0bf4c49902728da62644ac92d16a224bf24e204508999a232d650d2a62264bc94d2de5a49388910a184a2879494272184611cc2dc5b4e4b488da4a4b4b511614c1cc5d10649865abe16e3448f88316650839a661162046716f2724f84f8e20ba494790250ee1e49905b96a2f45f8710aa2cca286549c16e4985914e1c42a89f0ce4788d0ea5884f832c3a8552fc3896f1762ca2ec9f34c29d270a18e24785391a1fc5144bc753440a72642fcb31a29c92d1764b80f2a28cb0f60b334cbf13e4f4990a723c3f85391a5645d92d31c12620c5d0c647c5587f2ce4286988d2c620ca38770de1cc4592d0fe49c4b87912646c5989794e508a1858a365e84b8bb16229c8f8c711e49cb498506a1fc9694d25e154468d10bb2f4ad0a72fc9c8588a61ac3c96f0c21324b83d0991a41ecb309924e9e8ab34c2c4659762145f4ad027e5f8796449918d46cad9451c446c4788b2fa67ca28cb2625d44986710a4f4388aa27249c46cb318c27c568fe09928a6986b1760e4ad85515a18c3f98e31e9789e93913e6881c4bf1023444f89318e32d5949491)))
(br 155
(k 7 34 0x48cbd31e57c5984f28a5e4a78c72dc468969a28d9812a618e48c5f95329a214b594559c46d432764d4bd88b0a760c6993f2665649e82e24cd1b30622ca7aaa4f49a94527690821d1b11b29c3597b1364846893329e4f4a98a349c2de8d85ba5e4d493a5625e558a193e25e2362b4b729e5a49597b29a1c44694530610e9393f2664846995927a2fc9a95e18ea5897)
(br 128
(k 9 33 0x53cac8cca7a1ac5988b16a52caa9752be27c5e4a5294551a21b44989f25a52c468ab08d2bc488568b32ed5127e4c44d5592e20f62ecb50ad1d46255512716a5e85ab1a1530b69998727a694a185daa215a9f856b1e132a585390eba8ba8bb1c42ec6545e92707d5449e8a74cc488870870f24c87f29642a5e13514e26a2acad4bcbd88b29621c9398504497a52c4188114222c4996a34d2106897622c2ed210528ab4bd330b72146999330265819548ca4a8657c53d4535a644688b527e52d2705ea46909312d614e10a2a25394d0de1364c96d07f10e5d98e0e6265450af344294be96d2d258c3a88117652cda88729e655270af1322ecb50751c449c5e91a15a2d4cb14f0a790e5286393214a938176528c6204c79630b253c5187d15e5a84c9a227e524939a32da58cad97314927eaf87d26628c468995bc1ac1849b0992bc2782793361c688690851f42aa27a9e29e438a892329e5a443a4e092968ad0e25e84346390a32c1f59305e9365d96d10e2b468a9a5ba5e05294529c69a924b4989852ca534a195524252c2bc8724624ca7a768d848d93048d1b30e564b48872dcb596327a08530e624bd5bca297328652c9aa5e296af82aa538d115e1d4a79931325152f296a68485236049d851856d1b2d29793528a1a2a592127a57ca793349c5bc9f14b2425acaf8cb29e5649e89f34d4712e14516a234aa85746c5594b30e5ac2d49311b1cc29d4d13e2dc1cc46ca79451662ac3aa4e438bb0b732c4b8919165f829c908318990b52d25e8bf156344b711a514a19354bd2b)
(k 9 35 0xfa0b7494578b70da154a99693021fd2521caa83496a2844088d0b524a628b18f61a26389291616e49c9287111a3e92305b96ab58629252142721a292a8e63c5a862afa20457cb72a65ac918ab264284688f28f847cb718e05c4bd2bce2a3e6bc638651a64c4ada9624ea787b2ce50c4947928e9984394e16e3022d4289652d2234a695149cb597114e28c9897e14717a4c44989f4944693f162154a885d4be893ab26649894d49427d332a2a186390a05897e8f8ca554b28a114e4882ad2726c26a1d44e4911394fcb49712a25544088d1391f44284394b2846284ccb72d491a3e0bf2dc7313629ccb1595140bb2da58c3e9592bc488cb2868f8999462ce3f9471331432444998e0284af47cb718a24ca193552c5c49b0d121c1f4a71a62aa9f81f57115632d4509916f285271272fc98a5e2862e232cba9430a35549a9292625b8932b22fc5394524a4bd2b0b71322f45e4d10ea5345185896951c2bc43b061ec32ca29272aa1cc2648505896a5d98317921c4c4688af2d2554518b8b1251ca48b12f414d2dc3c8499462cc3d8990fe29c409691765a88711ab68688ea2e615ea59472d648ca49552d29a8958318851665ac4088d16f554a486528a5e49a96e26cd305e93262a5e2de53c1d8a32f2494c182bcd113316a10eb79792dc3aa5e2464bc599363364bcc50a2296c2862a8e2665e4cb286af82649a92512563c4094d1424e43da4e24cb595529e51d3b021ca324a5e8a713224c5087b1964884e4d129e4c42f86924a54421c21c5b47d4bca8897b2625e2e83e8a74fc15932166309811221a228c4bd7924a3143da4e2e2132688a8a6a4c49287504a19c629812bc284bb09125e2964bd3110e604939712f4c705b89314f234b10ce13c478b30fe31c4588914614e5441ecb10d22245997a10e2dc5190218e29caf0a30fe21c588a896e4bc4685b88a4c44c4a8a962aab88b5264204c52fd1b)))))
(br 105
(br 131
(br 144
(k 9 24 0x4e4309435e49c92324e5894e23c5589197a52c4b84898e14e5d82c4a720426c6598a08b2c429cab18a2f4b905ea9e2442f4b11e47917a22cc784f0fe5ec675472a66045187727e14ebc8c711e1ec4b85e8cb12e314ab1f40951f4aa94d53c588730b14e41f58117a52c5d96e0ab06d2f445ae65f491857b1e5549682e462a9e2ac970cf6044e44b99637806f2dcb10919626288f0b116e508c729aa79a514e0cb2c58108b2f429cbb5ac17a438cb0978a1255390556043b85b94e142228398ca10e3a8489560a76045d8fe2e6628c098e04a8c24f44696e1e4638a71562ec2c4c525c18a9c87333c5ca2e06b31c5393f1465cc3e84991e2f2404b706116c244690b149c2f4790bd5840c23e94b29e1a480979252314cb03696e48c3a87b18e1fc478cf1cc25e5884d92633c8d848ca9935126589560ce348314ab29a51c96869122a58a596e0f24795e1225d84fc5797919ec083da4e53c4591b05d5ac4051710209633c48a962723a8578d216e2bc7318a16e9484e4bd29649c9b176508509732e4b5)
(br 141
(k 8 21 0x9698e2dc9f9a25acbc9430b710e5095f0b548c2d4689232448b8730a326c46aea314408b90a31763145c88516a2dc6394a2a24c821d3925a2aa5a9872d62be8b93f05f24c5d92711725cbcab625ca790d17950c9f82d57949418d270bc96a5b8bcac224ab885a8f254449d4d08b90e9c8b292d1c57514716a244a794322e57ca496127e0e69292909153433d270b51e415e5a8a39229c8438e2c88489790cb1a2968af96a50c4b58f26e53d232c45fc6392d1a25ccbb85b8871dc4989299e24a5a95f24e524a193513509b4e43194716249c2dda324a21cb592d69416a6387629e5344f13928e9f868d4714f33ca19770b729e5acc74dd4b)
(k 9 24 0x2844bc48972314588b70ac93d396a29560912acbb014e3cab62aca103b94e62c9e95127e26c4b90a22c284b10a72ec5a4c514631c91a720c090a2c545654122ad9451762acd11591623122b248cd14e424668b022b2b486106889927a9c96e1b4bd0b10b10b12449e8c509133d392c6928558b2a9e4bca492552c2941023446b20215c338771430ec47a962e44887b246296458bb13629614a2e4a314e33c34867a6e26e5894d0a522c1165297a558478af1426cc344b49612ea5444094314926d5324658ca582dd490f612c418910fa1143594b2c6638bb29a63d2f2d4294378930a72dca18810a7a5e5c8428f622c29cbb06334449c554a197927eba87725e33c4b8b71725581224390a33d1708514f2aaac842af22dc3452f1361a2b58488fa13c5c9172f42466892f09745c678b71ac19653424a9e50c1f56b0b929c53d392c415f53c4d8b592334468d4710a174978408fa33c9117219e588b752c2041ac8b8972144598e28638917254348a726a55422c4a9432aa4d434aea15e3a88113612a508388b12446382e8af33c52c7d0438ca5c855848a5ec485c8ab2964284587d1424bc15e28447891514710af214bd1b422c1a94d12e0955d42e49115925e5585d29a6885099e214a30a50948bb2943aa5e5ec3b88b19e19e5180ee6794232c808512a229c498a52bc3441054d15e4044297a17a0d622cc587b0ee499222de8b8938bb2969186782854b2f65b86f0f616e91867b2231a979172a24a44087325450c9383b2a209cd182453f56c458773160b69194f22e5584985098e2ac5395122e4d8578578a52864dc5585b92a1d4408914fc15ea394e48c50c3bb1e2ec3d88b22e0f652c4899e36a284a59432be2ac9191726cb10a30a51743b88b1762445794d22e2acb92d52d)))
(br 139
(br 144
(k 7 23 0x5d8b304b9960c229e4e4950f62aca296e2ec4d94228a254451021942f45d8ea0dc9109e1769f8a10e214e3e89b0ba19c67830a7226e9789f12e12e1cc4f96e1d4b10cb12e9885097311626c678a717619c228751221c49d89513e3c85b9721960b727e58a721cc3026591b0fe33c488ba27ea692f05d53f0ba2043d9a13264bccb19ec18750bf2ec948b92d432c678c713e62927)
(br 150
(k 7 20 0xb10bf2543a8c796a524ac83a8610e6a68678398611792fccb2de49c9113b2a658c95848ab25bd3717e4ec67a365d446d472e65bca489f24e58c9f95329e565830ba9962dc2a9a5292614b186116325494a7212e13f32cbf24e5bcc18b34642b2a691b27242846c46cb9ae26c42fc9115f60c33c9b1564a4a993b1969b85bb222526893324e2ed2f)
(br 95
(k 8 32 0x50c2d5490d6234a794a272589252d65a428e4c966434aaa364642c493af22be49c7127a24e959221224583eac22dc2444c84a8939732643f96921a4dcbe95927a9c89f03b962498c59554fc53d7107b25c4344c92527a4ad2f0bd2dc7904393b524b094d16e554a79292f22353111b13c122529760c726218ec19294e45d84f32c162096528bb24e0c4244b30ba104288692c21c42c4792621dc6788d09125c1dca70794a42d4b746c46d2b0b15e49e9631cc16a2643487116e8da0207503712e3065a96231431cb32f28d9630934fc46c710b52dc4f8aa0fa2646589f09e6048101ec93922a284f2c227c4b8b7262204388da093244529310e225cb9)
(k 9 23 0x4b867897a4e4885c49126e404a3a7e27c4bcb72522569e8b289109e96e3584892e46c2652728e1964a8b10852f533099a5eb7846cb16042c432c46c912de9794f27a27d8307b1322be25c2793f26e60ccb0cb13e97825e8d9221cc5599e1221472449f2f44bc3598e25e254931311272929e96e309a12624a42dcb126e60c3b8930b133c2cc9b0b1344638528b116e2453d2dc2f86f28e2549d8bb1266044bc9f1a21dc588cf2f4294c189528a3e8f214a07f2944f4cf13d4bc9912a27c6598a15f2c654c46d6f4bca385293730617c3387b1965889713e4f4874e43061452449910e122538a51961543892f2c45b88518e27c3f93d4941e41d49ea725349797718a3445884e44a93e4bc639220bb2bea2a4e17a5c88724a16ea48935642dc3449398316631c7d0d64bd332f65dc9593b0b72ec5994f0b133c39942162488932921acba94d0ba126678a696e25494894a7e314a7a5e202a28b481f439ae650ca39652925d4b72c51b11610a17a8da4a10649c4587518a1dc588b315633c99014a8da724a4b787324e978b11561dc3785892a2ec9b0bb25e2c49f1272e4b506b0b29226787112a14e658bb07127c1622e49125c214495274f426446c971e42ac32cb121c514524b92dc6d))))
(k 9 31 0x14b48c1871623445d4bb98330e344bd46c21d25434b49392b24f4a695328e26455a4e17a1021274346396a11ea48a148c32c7b0c724c62434458a3624c62a8a14216a3cad203789316aa794a3149a93f1a21465896b17d1ed3908ca92558a393e9789713324a28c9f9594347d0d229c63897a725e4949311621b4408990c223226646d511424e45188d89390632c4c89f126588988c2594b19292d41c42849c90a2c42a9791324a4988d10c21b48714551c5c93d2dc4e42845ba9e61c21cb113659416aa7aa226aa28588da2625a5950b560cbc92533c90843842a4e0b52bc538870c78b70b52bd273224a453d4b181484484b333c4853114b09b24e5a98e16eb5863a4624e31c5996b1962dc518990d21c45097a09192a9394b27616a2f25999e1f44b83c94e16ab594d10e0732d5210e2205511753451b09194b24e639454cd0108087b16232c9c8a30b52dc3884ed2712e4c82bcb551d1b0a716e9089f04c8b12d453871242494cf1452ea21c6388f1462f4b488d9225c49896b18a236a792525297848a322e4bf02640fa264589212d45399e48c2645a96e8d85ba4e10aa689097a22c2d4d111b4cd014dc20232a14533d0d2625549a95e51cc39811a25ac49ca717e8d833cb753446c678404cf26216aaf95328eba96b1a24f4acaca28a9b8408a148428e8da922026588da4a19e9992f2764652b0a3aea5b96a48c4088717b29d1b0a72cca98a3b4614e51867b2a15e498ab14f15e2c4bd07d4ac2dc90a9a22c46cd113e4cc24e8d98e15eb58a3890a9ea5824e5aa361a43894f2fd0111b32c2fd3f2724bd2d)))
(br 99
(br 141
(br 128
(k 9 26 0x7d0bb4cc294d29932da5ac508932965ea5e2fc5185f91612d48ca38a3126538970a350c2b426ca733c32a33c294a750cdb01bca511228c1f865214a68cf08521c5b4a117a5b82f43da5e10ebc9952fa14ac78de25c2245096e0de2dc791364dc3e94b0488a12924fcb0875252b3aca22c294bf53c678a349c2da10a57d452d64cca50da28c6589b14233c5b8bd264059abe2fcba9772c624cc794a2dd2f45c2dc3a8a315e5b417a5e5551664b4c496b29e29c57845296214a115510e5d8a196d0915e4ad08561450ca7a8a10232826c853065344398f1b633c578972964b43c945102a8a421271329787909133c5d87516e6884d8b70a51269691714b16e1bc8b82645b94b4bc1785d28e5e49b96349c2da5852f24d490a4a5e25e4986f33c4bc5b82cd2f25a0d129e5d52f294408228f69394759c48d650930b71accb0b725a584a59272f410a3d84d96e4fc8b85b99623cb28b397a17cbb03c96e2ec5b4a110252d2106b25c224488a593232c498ad15e5f826cb70f259ca39492be33c5689912e5944892750cb5)
(k 9 31 0xc396b24a53c1429cb422722dc629b663cb2828443a7236db70a564c514bb13b52cbc862899975514499435454726216b4e4a292529e5e4379234fc146489a2147244bf09b0c4a72a79952d613957d3311a2725b9a11a54c4bc8d126a978498792861425b8a19b616e628528579b6a88bf07d12216e5e8f60c22762152f12e2dcbc8c51124c89799e5a857d7132224cb68bd1a2584988568a1176908a48308bd2d6af97b2c62649f8b729a53ca385ea86344ba833d214cd3913725e9d89f93b25c2d44097e2724944b88d2ea16ea297910e3685aaca14227e5b85b99e2cc26ca71025a4af8d113229436b0211a4e48686447f3025d44ecbc93117e5345d94f1022d52150c4e498975196af89b8a4a7263cd097924233c49a5e5ec9145c14a52c478a8a9233cba85112f29a5e828aca2dc684a12766444bcd10991225a4c88b765453cafa72272c08a494529a51c689753025945b8bd45d0d0a51b63148b96517e21ac88b7172345251024dd2712112125c429274b42f4a784947919e30891181284378830d25b4468792d25f5172a24d45a84e59d116244c095e34a968c1a962ec4b85b9960f217aa7a460fe48c5794e9081849b20424c3c9354ec33c4e4a5881494a30b70b728c3196b0ea1ec4092311a45cd10a722e53c5199311725c5a8bb2e44945aca79251e4689171021464893215f2d42d53b29e29c52d251a22443d9790de45ca506312e0fe19ca719624e56894ad624c5148d0914844fd350ad33c29c9f83f2fe5ac4993519e32ca109128c4fc2945093953cb70b531429c3e91e2765952536d07))
(br 147
(k 9 26 0x1494bca5a8a25e8c93b1635a4344a496130222d4d2ce2c25f88695f4e42669c98f2769e822e5aa5e9693713925a16ea187b17e8f89694612f17a5a93b14643467851afe6245e54d12f17a28d7514e3149a9450d14e4a7aa21434e4ad043a5a2dc4c86b02b52d1332f42f49131e21c5244d4b39852ea9688695e4cd4f09129c2d4d103c96a4c84b4d152d234bc5256919e25ea28a34042fc2048523e4f42449da8a344519372962bd2502669194f2f4949352c2515010515012845d8855f49b88b2724f4a694b1464ed210a7a3e4944b8a72c24bc908ad25a6d85382043d8ad4b4b08a793b544db0db0db5445799e0ad29c29ca513c62867945142468c0a4214e5145286d25a5e82142f5211f4568bb14a4f4b70d6408b929a14aa884107b1d45d4612c229a4884d8a225a9185b8db12d534379532461443a8509225852f0a547c4b425cdb4ec1acbd0db11667850961122544288751164ec9190119ea585086b12e2b45c9511023026794b4841365b95e5a8488b9169204ac93d4941026d95111e47caf87515e4845e8b719e51820cb5097244990db27a1634b569101524ac8bd0a48aab0836d2d25c624510b549414e969011324085ab0212f58d5116324a16a678db1464885ea423c8a486da5a604a88c896156ca19212464ed390b727622c4b94b1721d41e4990b520452d2312f294468bb34507)
(k 9 31 0x2aa5e827c478b72154303025e9422244b8bf122aa8b315414e65afa1942f5690ea09b1124d90a5b8a124c598971cc5f85d0f629c4888b0f21d44085e93e1fc2dc5e91e33cb514f19623c9f98350cd09690bb4bc4496a564988492de3022d54d1292343a93d5b433a4284d9962d4ad0625372dd2d09b2661e4409890fa0988794bc850ba5a8750bd2b45bc870ad4dc4bd6148c25eb695e05b8cb51cbd10e2042f4ad5442d432ca11452f49ea7215a2dd35065a6e27c3c8b305e84f604998cb30650826cbd4bcc513d25e10aa18971762d4b914608527c2dc36c48cb88c4a5e4d8b71129696a16a36e5b8a125e5dca9a5218c4a40e56b0a248c3a89114218caf05796a9a8284850568a326c26cb936ca98af29c2b65a89133c468678b925e1f4918971022dcc503786799530a564a295552c5bc851ab2d25d94d16e1069485c92e9688d18aa782522049725e1b64d9352d4288bb1462bc3149f24618c2d4ad0ad142488308b529ccb02d4a126c5b96d09b2b45c88d0b732ca9a2e18926c1420849b0822965b8bb0f20d69c96a23452c9ca9e22eac85b90a0fa9185b8cb0962444687b0615ac918850a15d45db3e0c2628468c50912844d9161225684596b1391f4428de06126c4694e22e2b4b91465ea0e26e4b53b)))
(k 9 30 0x53c2546d8b12d42149125217aaf891a5a16a5685b91e2e69c853a7610a4b4a887128a524348d625a284d12dc4088d12216a5684045296e658808af2c41bcb305296e2d44ed2726a6d82025a96e478344b729e2cc478af0bd1e46d8912664d5391510855152b09b0a75449ca6297824e8096e4ec6888f1ec5bc2bd2f0da23c214538a324a5e8b121c1462c50d16e4b8938b73141bc9a93903b8b32944b8951162343492514e2b45794325693848a7e16a2b49294310e4b4db0e2314bf0a110e16e5e8610cb5142dcb511625c589434845c82441a416a2cc4a90d272939431eca51965f86114224e368630bf234234bd13617a4285fa420bf25a5888d23c23cd118a090aea514c0895674c797d06cd2128e4cc9c95f26c4b89532c2f463d2f21c214409912aa2d56505392b4bc5ea920a6996484b52c42143c858a42b4826c43a624852d2dc4842c52d2e51702424b4a4a465a49c8a12f54f2d64ec484a716e59c16e5785b8f21ecd1020cbd14e25c9089e27265a2e17a2bc8514616222c5f17207921c299691164ec3d8b91025445198a12522e5e85f14e2c4a88a299628ca50b705f294b50a78872d652c5b8452f445d250a61845387315e15e688a311a4785391730617a52d211462c49d8b915e3453f0428ad142a785196a07f53c4b9772d64a4a699f26a58ca393b10611a9f94e1dc21cb70a70a72841725389a3143b89e0a72449f9a223c53d2536d07))))))
(br 147
(br 82
(br 133
(br 111
(k 7 24 0xafac6064a397e2ac504b70bf74cb29bd0cf97e969072ae26c9d8d908717e2244589112a568850ad262b080831dd312fc9d88508222c4d9726142820ea9895a1a4869850fa13c3b8b70762a4558951224ac810d90f222c4a8ab1224aca10b91225880ea4c8892ca5f88f10a2045889113655c948ab276284b5)
(br 108
(k 8 35 0x25e1bcad2b626c9b96126a18e8d93129e12f31d250fa45c5489289908f10e4b4d11311e420e689350f215a92906073495172dca282650708712d344d389d1452a44b55f4bcc38a092f1a28d897a624eca78a097a2148b8794044948391b0fa45c4e892a5a20c750a2854cad28a2752522e23645d0131ca788d856a4a18e809a248825a5b4989354bca29b90f2574af98e1462f9030de4ec8f94f22ea388392d2c62044d91711e274a99491172b6a3856a76929233365449f93731a1368388b96e1f4c71172a4a2863a6a26a34501106ac89290115a2742795625423eb18d10de2ccac91725e26a8096a16e58812f0be40c910821f5251251d4870ae13c379172a24fc5a8b128a4a49a94f1252dc285312362ac9b9a6099159494a287d31c5488ba0220c588951564b8564b71461468d97f12531c9793720e6286284947f28c9893f12a47d2b)
(br 149
(k 5 12 0xac8b134c5f90d0a297e5186998a9287f27e47c3d8ad)
(br 129
(k 7 28 0x5dd354bc989172ee0fe132988de282388ad96625a9a8a789918c26a97afe15f1324b4b19529e8979773222249a92d2d2438c895625d0108f27ac482d5754941fd5d0912b4bf10a55c6888b9312d2564a28a48a894514527aaf87d2c697897a2e56501131594a993b1454dcad848a3e18d27a488d149423ca291f0ea57456aae1414045aa6a6389288d98e5145889917e2b44b94e1512b4b918a09917e9293525a5d4ab9a623634eb995f2b647d47)
(k 9 34 0x12d16328c25a5148ba5e488970b755c2dc20c97a2e2c4478c51562cc518a3845d2d2445397e92829c5f86114220c42a5a4a4a78ea146869370bd16e55d0709796e11c278a711628c8388f1071d43185f93128e1cc4597a11e9d8ab12f4a451d571074349b96a09897e3d8850a2a1a28a0ee5a8bd0f21642d88509134e4ed4b1490ea978409b6928a4ad2a38428a291b11a575470ae36c58c992d2434a926e0b1a4a48a7a0a297e2cc1844c9524889890a3442d9461412d25aa6a12f4c55112f2b449456a0e4a40f6488b1a62149604af96528a2626da4a28e8b8b1ad215ab39290bf88f072488b90f21d4332bf90236d5919509891656aa217e45c23d2517f565a127a029a8e62cb991f2445a87915252cc69636442a22b4914bc1d457c379172ba29c5682fca592f51d1b034a3654563245411630a595a45c97a3625ea39420ad2a229c8b8bd21a28e5a8852444f4a126eab845857c851223229d8a928a92837a522f43e94609114223c3492f31a568a7172684a08450a61f44e8b5152838428988a0a36489a113a23c1b62f44495d32292a8e0a42295126e41c3e8e207f4943886f05992255cb4979116544851421645c89b14e4fc2c69ea5e22415a9791e0c68389796a25e9485a93a68a5a0eab0821cd12dc5144e8bd14527a28541054a369688697e22c3c8868912e6284aca2e29c1ac948d132a1e45e9171325bc9f90d26a564b50a48ba479510fa4fc5f87909b29d2d0b51eca39592624d45b8712c22525488713526455c2dd492b20c62ae4c8712b221cb0b2aa28688992c221c5b90d1344d4688d21351325a9420910ba2245f94b2be2752d161515410869491421c443a5a29cbd16917e56cb98bd2ea4a498a2e14e2dc8b8a91512643ca7a0d14b45e89928d2f0b52b65442154b28a4d4274991a229cac853a7a1e50702688b2443a9611322f45093126a45c10e96aae504ad404c7)))))
(br 139
(br 114
(k 7 27 0x14113217e548892f44e89727656c458539360592f4ab05ba725048198d5b4364610851162244b92b322568a0a8a2045081bcb72ec488b104c96146cce9592d40ab23ca1a7a1f4d09911622d494a5e1a12f55d13d4b42065f86b2de214978ab4c450cb908525e184409312065ecba8bb28a24519)
(br 99
(k 9 31 0x1769290368c9997310353cd585ba920c6bf85d9362a6a285ba322c68681fd7f28ea182ec50891214d18b92de136b9847246634b1ab624a9d8a18b74fc2be9691e0d1494494698a115aa18a18ea1a24c4a28a91a62750326615a286ba92516e29e98881ae65bc478a193a0c69f8d11a61a296a720a1976265393165bcdb98f2e623c28a9ca8e21cd594f336464ada4603c95a244a39454953b4f40f2a184cca790a2654505083c90a9e89fa92176488b329e1324388f1b29c85995227a26c8193a2be282a296517a5cc91ac217a4596314327ead8b51234350123605ea029c9852f255cb096129229e5b8851668089130a342ba99517a2fe8698f2ee15f4e5691695e44054106b55d450912feae8b68ea2aeb192d04fc4ca7a8097507b57cae92d24aad95315b0d14b4ad04290116ca295f1011632668693d4e45493609d27e58c8dae625a58d2509150c4e41f2329d8b78ad3ae2846f4b313629c0dd1b06f4ec1ecb905d0351bc868b307929c8c850a5a428214b795a0fe508c506e2e42853b0c51c42b4b316a16e4d84c48d8de464969411022dc7b1042920deaf8a0a4a5bc9f8a4a364ed7f2624343989b1acbb0b0a724c4a991924a6aca19a697808750d1b244c887320611b179494979032324895b23c1d45b0cfa3640c5c896ac69883488da8e40821c388f6b084e47518c0c64e4691521c44384c88f2c20bc8c9812f24c43893f2ea56cbd4041a4bb02729d90e1ec9107158440d012b4bf)
(br 108
(k 8 27 0x2cc418ab28a25e9682b0bd0e43d9472024ac4b53d0834fc3189d0aa234548b50d617a4a818d2f12e20cab8978a91fc4bc4b8f6184808351022844a8a292f46c214b302c95a359760b310e2744a9a22d43591e09f95a3186b0aa2a44e92f0f61cc8d8b32c473214b30ca4fca08a11a2234408890fa1d49588316a14eac86b12a1ec278a91564b45e8b134c6282144395653ca99430d3174bd89d2b625a3c88f27e24ab1869a8e08d2566895a2628d829ea2841a566988f0f6588558d3236978ab84c55949458d290438c29c92d1430d64e4a1092a5a4e4a193f5041bd1b092ac66ac4c59907f4fc9e8810b52ac999390b50de6991b25a9783788d13f20c4bc811251dc549625d84f49f97d2925d91b13d61c4c843a7220cb992315627a4fc5b2f22cc2d443a8258c4e8bd404b7)
(br 86
(k 5 14 0xde8d97e2c4c89612024a42cd250924cc458b719120255c2987b07e5845e9331163c8a1)
(br 71
(k 5 18 0x8da7660c8094f2622ac9e8a1266214538d14e4ad9470f622c6289b)
(br 141
(k 8 37 0x4d0550e25e4598ee204988a9244438548922e4cf8239672cc910de4a4398610fe194b08b9102224d28832d42297e29c1c43f2065d89509115213c2f86f31e1c4438f222c2d8851ec4d8a10952dc4bc29c818a14c4a09430ea1765a90128e4ac4a925116244bd09684d2ec2787306e2d44d88b17216c508a72c44e8248b282858317e9c898a520e24e83d9625054525a16e2fd2505f8a74e44d8b32d42fd571251622dd470851d410eb38b12ae17ca09b312a67d2b05983090e3062f90313a2147b0961412fc5987921a59c712de4fc978630ae29c5092b244d30a38b54942f87f2c626c538a12d205957534c34d4933e4bc5055f2c65b4a79612fc9589b14229cb7a7216e028a69b7e67cb69855f4958b32ae53cb993b2feb28812b65e49197e58d6712a4a48090d2642dcd1)
(k 9 42 0x9d97e1434944b9310969451472624b4bd4ac4099f2dcb790314209e42809a9597f2c628481ad2af892a7e10e9781c44ad412fc408d11423145e8b11761cc5996f27e4342792d0be9d84c91626cd304ed3929e17c5d826aa65e49494127a25c8329267cc796f2fe21aaf9632e650ca789889660c918a110a5b87534c5985f8e622c2795b55c2dc2152b1522ec808832ac13292af61561522fa660598831021e4bf27e2742f95b10a1cc458d12649105f9a650c978b31165a85a8bb15c1061761452152b25a2544089e9065b9a613a58821c469a617e4c89511226c3a88b2f62d45b0b725e2ed3314208734cd120212e4884c98a37825e488a11522048184f33e63c9696f2be53c4d8ab34c5b8438b512e5d85b93a17e6285f2024ac7b04ec4b97e56c5995d0e651c3d88b1362e4689323b825a10a4096e17e3482c89696e2fd2f14f344588a12062869d89514f09ca765f8b1a5e2549912f256998a285aa725584c936699010b3102344968ab0be0b25d8b509e254318b12442ec9711616a5e87b29c1065743a8950f21ec4589b1722f4539323447f)))))))
(br 131
(br 114
(k 6 22 0xb0896b020c4568a113b1422ecc092d08f25ea292306150539296578852762a45588914215a48853916282bc8ba96a54c5da020892bc9788f1763897a644409511624d42c22acb5143514db)
(br 128
(k 8 24 0x12d1392ec0ee9e83d98e2f45788f29c25eca8fa1bc16e5daf60f24c8a188751425abc93d2062ed5b1b916e11e2bcbd2529987b4b48910207e4289d2a21e43a8af31c6c9612f6264b296a2b218e979a212d31cc09192ea4ccac85712e5145a8a3176a589e91617a57cab1390bb25a264b096d3642f5950bb206b297b27e25a40d450ee1329188193625c55a761b229659c429872f22743c9290be2d4bb14631d1b05b98e264558b513b40d530a493329628c9d1522b43a9652ae28431c5495e09e174b089715e29c5d9371465a851a5221c5593b4d44ecb1)
(br 156
(k 9 31 0x2d4a0812e949b64d4452464fc3886d9524ec4e8910a93142f44595f06f53c9a9830fa0f25385b8c217aa993b16a50423c488a11761fc2b43f94e2e69a93d2fa26c918b19a50f62a44e95116324438a5a0f25ea5e2a2264488a88990bd4cc8f8f65844594632227a5ba4a0428fe5089ba8226456ca7aae524504afa7615f574b194f4bc574a085096e8f89795f48c1c4a0a4a6d98e0fe29c519670428fe2f90e276244c097b2c2544be897a466bc9b93d1162a48d83192a21caf0630fe58c4bca33442dcb105d95e4f4c389b0f657c9684394525ea0857b0218e5085d84c95e918264915445885896a2b69b89d12307d33e5445094310a2744791f25e9d87f12331c9289716a6893f12346c58c2ec610593443452509690e5085da8a0aa9e8b3a3617626cb10594dc4e96e6c8ab0a32763442a52f13a1e4a884791f0de5ccc712a1454bcd90bd1569e8979624d431cc526e18e4b85d8a928a594ad93d1160a92ecb514e50c5745aa3e4dcc38c524a2c4689b6156564bd88b1761672f53b26656c9b95123e1f4508b118a4f4be93518e57a060d928a604928b528628c2dcd112e5045915f62c28c9783b0e61ec2e87914258c592d45248717318c4b94f59c59d3d12a2a40de17c4786b16c2587b08f2d45497a1a51b25fcaf9632dc3790615e25e2b253c978b526e558830be5e8c58c64f44b8a7244164c50c52c4344ae94f16a28c2794146c0791bc518b756cc593d11e15caf8ad8f62444b84b0d6504c70ab10e4584388f18e25c9b1a306115eb397617a66c9e8bb18a544b188b1623064d98b28646cada061562eac586c92a4f4344559532fa504c39034bc9ba7e698b08589230de2749f953364df)
(br 111
(k 4 9 0xb38af18e1e45886f2a62d4558b9)
(br 93
(k 9 29 0x96a9653c48c590638be2366d92326640c56a8217957c910db50c4b5670db07f48c7121a1b62524292328436ca78a0a52c78698d915a40c5388b2bc1b68187f2ac23640d4118e18ec09672862853b10d15e36cb107f14b684504b713628c9493b0b72f44183f8f62ac6285f10e0a74b42452510a6c850d0334c4ccb11032bd2f09d0d90d94b46295923217a9289d2dc18e9794e07931c970ea2a281856453abe61cd798f14250c8196712e9d89695e0d94b4574a89194bc4e92921c29c5787f46c45831d412864f4818508ea0feac862a4a5dc4a58f0a74bc18a29c5f04e5dcc79af10e9d81f93a6d8a792f43424a439a6b18638d92925649285a88c94e34d5f29e22c81853a76434578bd4fc4ec46c2824a52d31cd2b364cc61d5d02754117a4a49d87b66cb514327abb8b108b5442d50312d2ad1f09495240c282978d62e41a9811857929e11c52d1f2a22c4b39230a93144a53311629c488a11452522c228458a5e86831d252a225c5790d2463066c85327e29c8da7608d96a9494127e0f64bd2514e244db0438b74945855d17a53c6dade0bc90a3642dd8929cba94107f2b45187104ec590d94bd7949425eaf8929b62bc919512524349d8d602851b36d4147c494b12ce0821d43c8a31222825085b97a4ec58897a525aa5a28248c9294b16a28c6d830a7612540cb387716a36c519294bc8f87f2ac15a18e458d94b4a09610e24ccaeab2c6858cc736e63c4189d1424cc57818e5aa5a4cc8693501e10d31ca90c71414b52506121c6296e11f4945a88305e14cc393312521c57a7618eb781852d48c31c578b729c0774948714e8d8628978b71251fcc715e16e8f967246ac8638bd12f57d030538c624a5b9a62969f86988522c61426a8f95228a4285493b2444e93d13540c5393f091142ac8aca1a2822c48da4a2762be81a5e6d86989710e1dc5b87f23e28c29cdb2ad7f)
(k 8 34 0xa7244c70418ad14e1fcc5a5eb181226387f4bc91afe26ca583c91625c14623c3e98e3d891a361841129d90e1672dc9192f27e15a31c31d2f11e26c6146b344348770ea1fc3c8c716e1f4d08611365ea5a0a3106244a5a825853d03b12f4b447d592c21222b5790fa92831cad0a32447b3642bc244ac94114148cad11617a8d8615d4048d3b1bc4591b2ca52c948d12b44a88714696aa227a4e82dcbd2a431c6896a2ac252494a08712fe264ad15620c5b8a936c25ab19621024bc9291f206344b904c98e34519097a96674508972ae4cc948a70de24420c9f8b610e4d88b3166984ed2f1b61325aa1a4d462945))))))
(br 111
(k 2 1 0x2bd23)
(br 108
(k 7 31 0x12226c53941514bb0a614e47a021d45053b0fa27253d6512d2d4a38a094609797648d452c65953113225e654a193b3121d4428992c225ea094f26268848d433945885da961ca9b92b1a647c6280ba5152f1832be5245154b504515310f28093b10150c5153723e63a36051a36638d12c254c4b8af16e48d352ba2ac94925)
(br 129
(k 9 38 0x55c3a8a095127e1c4bb2028c93512554c438312ac28d390c61e47294f2fc4b8d316a3442e8b198e14c2ac4f4a0a72578ad0504bf0912b45a8b918a2ecbfa3e2724295307115a2ec42a4a58c9d8971ca6d84e4db51c10e2e4519470fa176998951422c45a87730e5cc5992b47c9d86f0753144589b1062864b86da9e1fc698ab1ec214a702bcbf95757d1f26a274698c518e39447d4723c9788082f54f2ae5f4bb4b54933e2b4b187d27259cc797d57c4c85ab06234bb96512f51cc72b64acae9431474646544bcbd29c8f89792a14131c5493b28a59ca187d30e29c418a0a6e4bcdb09f87d36c5490112a2bc9716725a4bcb90b9a024e436cc197357466ca32324b4b298726e25d311621764bce51470cd8972ec3e89936c9d92b26e9a818e53d3921c29cbb09551c589a63142c44e49d9832de55ca396315a5752f12d5044a9a22ba5a43a8bb2be4b425e2455d30e4dcaf8a92f24b44b54121c405651392d4265190874d425e31c991524643e8731764b4db07328c7297e020c995048f9b60af36ca311e2145682fd832444ed7f07b2c46892b4951b)
(br 105
(k 8 35 0xaead2a3a36514b28953222c4b39590bb2dc2bc41a1a4dc9e9330b75d42bd53016657a8e1cd1926653c1d8832feab94311626c1d42dc215230ba4ccab88d90e2651929c46c7b0af28c1bc21c8f31c51d2b0bd14526a2f4c094325ac19514e451c9706f15e9284e4a299b2fe594a8a3656c9a92913622cc89332b2494a595357c02ccbd21cca8a712e60c398b51464a42ccb39231bd1946c17a598c730e2dca08f62ecc6863052d472becd87b27e4184bc7b4e4bf00f65f8712ae244478c726a5fcb297932a86843a8e0c751d251252646894146c9b93d2569d8868952acb18e5)
(br 85
(k 3 3 0x12d3948090d)
(br 86
(k 5 16 0xbd25e29cc728e394948b70ea18e3c85e87b14e52c5190a1ac9d8b34b43946391629668899)
(br 114
(k 6 21 0xbc9012a25b4a792b26e5d42868ca822a246d1b29e57d4128a5649f93717e54d650bdac2438af1454f414e3125f92f2825751b10a9685ea3e2be9885ea760e25c83fa7225a6d935)
(br 95
(k 8 31 0x59c808a710e574a0829c7b5d49b8808e24d44e93911e17653c549b73365fca2863a1a1f45388caba4e44ea462024c8bd167292264a08bd2524d4a895d2724056325601c4bb2468c94f2020d24cb3e28c67cbd12ea3847a96132439224d4228489764b42f26396a1f49f92b14e0f63c89d04654731c8687913a18e5a8991ac2d4830a2a765749a88f2be4b8a089e1763f87307728c21d2560c2ec504638992d45487113a4ecdb1312022da3654c2ec1d4202b0a1a4a4989512ba58c51c988a72828c9351014e40a65a86f14e53c4344d2ec9fa36132a585194125a5d44c95d1061629c87311e16d3b0aea324349c94528654c9d93d2961ccbd07b1761f4399b64952f05e90d1764c496a3628c929772a68f81344487f46c5184c91e4944651f0fa29c36cb51064acaf119132318b7)
(br 98
(k 5 14 0x2bd0d1844351f25e48c509292ec4588c8de24a4187d1322623a88f)
(br 92
(k 5 18 0x2131c948604c72144b94b0ba23e5195111f274388b70ea2c51b1323445e92b)
(k 9 32 0x2dc791312d40851fc9788329c45853919204928a129e4fc9c9b65043884a8bd2a410a448a940443498925202254509412bc21a5b86f47c2bc9d10d16a2f49107b2c42f494887282404a30969192524d49c89b0c617c408952025392515250ca091f0e228d3b0214db29648c2ea3653c389330de2840b2a3a7204f2da34523146246ab97514e4cca087b2c25a48c94516a4e4359352a68095927a03da325444d8870ba53c508710a12151b2721329881ec1ec5d86f0e209e4da9e2cc5145783c96a4c8319a21a251a3629e174bc9191a25cc4d95329c4c45794914258d412668082ed0d36c46d352864f52f0284b50c24ccbb0fa5041e8811a217a4c93712d04da9e50421c579121325086b0f28d91908da5e6882744287b2462644d81f02e53c2e8508771fd1b2d453c9c8b559448d4312d4d4a99332b28097f04bd4f4b4ae8449012d563028d1b08d8fa12c3598526a979752f62ed010852ccae93316a5646d94b2a49e96e0b52dca999b28e2f49893d27616a8688b0298b258c999732769c93747c14b5845e9352625051b3225d46893d25e265250404214b52ba968c19012ea4a4b2a728d86d97628ca99591474d4a088da6228ea188da76146284a08d121c9b8a3a4a2368f93d1d425e1463d81dd1b21a2328f90e59c10e97a5a286ac93d2cc0fe3d8d636c16a6d86310e3448911b2724049e94e10e50821c5d8790d11ac5393b1461cc1c47b2869793d1bc504869594949131c2ec28e27e1fc5793128217458871132255190869765b87d36c8f86f10e8d8a32563448083e95254c9709c90e0acc887b0afa1a21a919434bcba9592a61a25b8a88b616a4d85142154b21c1741d4c1aa2514d29392c21c4174a12ea2cd5f12916c2dcaf296252c783daae15e1bc8713216a2644297a8d9434bc504a32b225e9a9332a68088b0a32729d8a5a4a2964651f1014f48f))))))))))))))
(br 92
(br 114
(k 8 32 0x10a1c45f97a4849586b136174a191b28e2321acb716220e9d93b5849e9592da59ca6933252122a192b232514b292d1625051708b4c44e85692e15a4eca39432362dc4e89726237c53a922641321645b9512c265c958ad1161aca69532f4a393b1624c49495e286598a105ea328f88d95940c40cbb10728a2d45394d28646c3785f27e284589b60ab14341ca894b206504bd0992dc2c8b10992cc4191b1424c44ea5e20e47c388a112245c998970fe2965b8df1362648108105aa8227e839174945884297a22e9e89f8b729a2045a9971624bc4ba4228454c1b93b28e4bc8ba0620e8f8464b746c5785747d16a4cca7917121514a192f1422c4a689a1b63885b92517a22c439511621c45793d29a54c97997246598a684e8ab0ce839761432364bc4e99727a4cca28b51521dc458bb162495174c4c5)
(br 111
(k 8 25 0x12519e2dc2dc1f9610f62ac854f498897a5206b42ca9a4a0ca29c5b8ab21c4c57d0b728d6313151c244b103489927611628d1f152858771662bc50a6a27a918c6a4213a3f89b13566cb995f20e50c9884f10629c458a32b49792328e284c7047cd1594c28b12ea2dc838b518e8c82bd195145949a92527a23e289432962cc57a562562bc10e838b728a4d4cf19c2464d49286523e174429a22d4bb0265351564dc48a624b4af98511a644b284951f2c4a29211312d44b52f0ce5845d8af24655cbf)
(br 129
(k 9 35 0x9aa6215e16a4bcae9321216043198f25a2fcb499f31ebc95f25a53c4853123e4bcbf88511a1323d84c94e26c2344c95e6d92b1562f45895a17e8c82b4db3440dc4acd15644ac36cd128c1b68f8cf4fd2513d131265470274ad30657d571362442995914e25a5193b0ae46431855a5e2c4958558c525ebf8225252344648f8f623e5789728e5d84bc5f97d2ca5b49e8871252a48113a4b45895928a51d17055819ea095a2829d855aa66d9174842e8c50c728c5a56505fa42314b28cf2a2588a9a3e51496854d254645e836d2526417e45cbb5646842b4cf4ac33c2b49713234c6292f51d4309a93213a29c418670e221c20cc709d4b415a638f6234508c692215a5489d856a6abf8639911424285a8574c74d5470c717e4ec96a320ad4d4a09571a224462aa26d82b52d59c2bcb10084db57c4c87f15e5182d4cf4ac36c41895a6aa281ed5f0ad2bc57c8115d23416a6d8ba08d494bf14f5144b9a131e14949458a6a59c23e639464c4bb12545c2ed2f0a325e5ea360db29cc18af12e28c1b61ecaf99e43856a5e314a2811f4955f16a544a28a108769c6294330e4fc979b629c4b8af2ec28c21d2f1622bc6293f11a9d8514af9b6bf85645d2f436c990538992a64ecdb16723eaf93f15e2f467a3213b12d116ac8a725e50c508c52ec678af2ac2ae5fd1f0db2849d93f15e1b6628d32a61f44c8cf4d507)
(br 149
(k 7 25 0x42aca2a44ea2e614999252dc33d4b1ad4f44659716514146c9914d5d416e928991424c44893d42c10a5b94b2765d4859a2236a885f96a16e46ca30b74849f8629252bc29ca3836ca0a3231477142564a993b2422bcbb1254d48f8ad)
(br 105
(k 8 21 0x12229c4bd4716a53d0b12f2a25745a9322cc21c9b07b464a182648545c264a388525c45c670a32ac4bc4287b2ec16229c5094341d230bb0ab48caf86b13251c4d85727628c20c6f2bc244c59652c64ec968672ae4845d94312545cbf04a4830ce4bc629490832149b94327e4c4a391758c5645786710a45c31a4a083216b188128a2a49095911725e5649086328a4893763458d352326780771a285a4a24a9e8a10588fa28490a0e4184950b0854f4a487b1324cc299371ac41c9294926657457a6a22ea29432462b68c89d1565b8232338910ea232968b2a92296428628a72da6752f06329628c5392d2d45d97551ca790b0990bf4b45d91910a28cb4817e8c8cf51d4b4949b93126a41d1b)
(k 9 30 0x870a759c1b68c96350cbb858a7610a379250d6234164770b52cc48ca10db4c4c78cda6a06f234d118a11924a4fc989292ee4ecae8452fe4d4db1a21bc5aa3e03494e514629b62cd470969b697897025a6d95a614d18d110a3151b15225a8f8772764dd0b0ea5fc508851a2584b506d8a3a622829497f27a5a4b192f42c2648c9a2a693329e12f51c47cdb5742324c91a236464bd16d27a4c5450db15a4bc3f8bd342464b09692ba236a288591a3442d42b4aca5a4f46895d28a47ccf27e9285484ba4a5b842d2519e14c3e86f14e2d49494512511f2b54d1422dcae93329e90813a47d4727e2fc53892a5a4bc2643196a8d897ab654c4945e92925e9d8a38d216e688cf26641851c8517e33c2689d27a4fca292f282a185191f13129ca888d1224bc349212665d829628a5f9511425e4b2a36164ba87529e2b49693d51c9aa461590a71325689111625c274a30990fd631764d45442d45683d84294626c244752ce10650a5a2529eac615abf8c088f95a908ab91a07b2d51918a4d42422c8770fa3144da4a13a2be2751f12f2b49484594228c1eca712514e46859c7b10250d830834ecbb0a112224a4e9326d821490ac642c4888b2f453d2307d0db11a568a91362849a8c51325b857c7b246a2a0e63816c16d2541c5f86b11651c4c88728a28e28c568b746c46cc511b16e919350bf2d42645a92536c588ab2bc15a22c2144953d4b450d3f0a190a4e89ea8a25a2744844599e2c8214bd25a3a8908bd25a14c9112508558c59841936978a117646cc705b93b0d21dc9186f10256445892a7a21c8313a2cc549430ea19cc506b2d44c9670a298e17a3287513a4843b8b716a5f8ab1452c517))))))
(br 87
(br 131
(br 103
(k 9 26 0x928ad92d5659b1a25044c93505d1ac9e83155b40c5658718b6ac0d15d5532ee5f45893730e4857b00e5835649a94f27a5589ea529c94b18b2962acb504488d1425689b2dc4b49ca3617b5741fc9b24a534d990d25a136c194114b084688969cf56c22ca696a27a9489ca36b18266b997d0adace674ab92d564a092110e4f42ca7258c1f48b17b47c3598b37c26c58d4b0bd4843e92521a1363589518a51456d3926a61c55a5e2b256c56c9983c83a8b7604ae92954c56d350ab1364d43194124ac18a995b0ba61d770ab12c2ac6b4e42ac48b1625aa58bea0629e8d9a60c712a4d92518a544b98b50d637c8191b08b62ca2935156c7869825ab669cd986f1352dc5595912f2b2818cd8a7a065cd7b1773365ed290c728218c9b1592cec783795958c58c8b14146d01056a0624aac94927a1e44b50d23218e5496512a0f24b4ad90d2c2495391594042149c9752964f49698924a434b985d5144b52916707d1251875153926eac98b37c31cc510315a37cb50df15640c4197518e70c9e9372969a8818df46d3b)
(br 91
(k 9 27 0x17756ca084284a9768d9690bb2022528da8a24646d7b23e202c78919564fc2466acb9937106698518ab56ca789723e5ed33068a46a58a59452ed7d56cb98793064dca58ad9a221456d5925214b1dcdba46bb8dba5a4fcbdafe12a1e456c9d2f62c5530ab17646d2513931427e2ec56459cbb56ca59a6404928c54bc2ce54c3583b97662cd310146d630a9b4a514cd923322504ba89d25a5b412a2c45e9372463b99109e4fd0129a58c97825a96296638c52d417a23c468b62240b525220d534e44bca9a6658ca689f92f52c9185d97a2fe48d0134c6accd8b563cbd91f18a9084c8429a20d65a9290994f4494bd1294844b86f10e254ad0a10612643790d0fa564448a30a120c4a8b118a4d84194b09b16312552c258c253c68d331253441d97b0c625cbb1252728d828cbd07613c3c94b27e0fcb513926658c8d8634a418a5db1e24a0a320c4392f0d69caa612917aa289496a9189914125e808478b514b18c9789293646c5d96d25248cad3641bc4688f2964bc2598f14b54c4b8b11421cc418479562ece5)
(k 9 30 0xd90b10391a60ba4ecbd29e1d4d12ba504174a910a37e26e9d94f2444e4530bd29c4945395aac825a022962ed2102597a468df13246c4584045b4714ec338851222b42d8c727a5f4908df1a610324a206494428d69d8809390d64d96512f5d44ed4514548463cb504e494936cd88534c282c798e2b24344b0ac9b2d097a0b197a2b5592ea5146faf646c458de1b212d13b514bb35a1392ec75344d385da022444e4c7101214ca97504e47d1121c43c87536428a2247d34c214a908716710a3184a93705921ca49193449085d8ea48a8a26ca49572ea52c8d99d1065e42e94117619c2143bb7e3581ac8707d4048d91e14e0c668a1a2cea984391610121418c7521a594c706ca7a4c97a1391065e86b18e2648688b1be5a8514d91a6544a987d13a2845888b18e4681d4bd025a4a97a2eca8921142235673646f8b52b52302ba504a594926e4ec3b86f18c2588915a2ecbd31e0bd5046f90e9189d8994bc25e5eb1659c8f8a116a72837c6987d146284979a257418cc72a62d418c48cdf0b507d3449908757448d1b2429c89703798e569030bb234418e54d42f4918bb1594ecc788b18e40c484e506f2142ec8d0e54d4c505a83e9466984297a284548910ce16a8082b669a722a4bf8db8ce24442a422029e97b0b552c23d8f0872ec0ee91863d2362c2ed5b2e628c9f9032f652d8316727e0de495030d31d434d8d17a5249698f12248c8094b4bc13a62c918671229c97b296684274bb132688970d309789934c23c4c8ea4dc968a913921c34c6731e206bb8714d4809572962725e89166c080a06cd95b27e48ca994b18a978a915b0aeb36a994124a4fc56d332069c97b0a622d5904ccbd2f62755926a4185fc4a97619c3086d1422a45a8969254e4629351592144ca7610e55ca094510628c488bb12a6f82de5748c93d272628a923c3145d9164949d8a12821f41c89104e1bc6f899394ab)))
(br 129
(k 9 28 0x2d41b62cac997d34e22cad0952d4638c508b2fc2a4bd534bd9632b22ac728b105f9b626e3026788e10e4ac6f57c4187527e5cc598c50fa2fc6383328c17ec197b29e2cc628ce2b25e8254564b50ea214c59733425f4a30a33149a8bd15266c5f9560a30ce0ccd988312e58cb994f33667a8e9c86d97628e4948f0689564946288f26a66ca386391abf804397ec98b50a333cad3422f4acb1a3945d94754c4f4a79532764c436c4d53117658ca7a9a2ac2fa5194f10a8092b28a19e23e6d95316214169cab0ab28c95a4a0a7a7255ae620217a2b52506f26c6d93b4bc1b65586f11a2c49a8a306f2b4b395b12f404a392b23ebf8558db4dd2113b15928c6785591e36ca9a3206d9310db2d4a887d2c6c992b0db244d38d147cae95b0534a3b06504a89332c66d8b317a4acad89b19c1a256aa6394a2961020a9a66cc795328e0ab4e46895328e3e96128a404a307e23c9d92f26426a3c84e932af86f0995d4488971522cc17c8b14e6794f0b12762cc63a4a27642808e1fc6f28ccb89112e5a86789a2e6628d30a39012625187524a5cc4b9a22ec13a1a2968a90a9264598c516a5f4469190f2ba8bb0a92c45d53b25415a2649daea4d45e8c613914725a3029c8b50ad5b4b1abe1fccf09931c3387d15f244a289291a28e8c833cd125c31c4b94f2322a44695128a98842843952244bb0a3152244b11311314e44a97f26a2d53736c2d24d4638950692642b4b512211a3a8b128a1f4db1465f8a386b23c26229e969452fa57c8c9b6344628bd59c404574ad27257cb492d12a3149a9474bd1b)
(br 86
(k 6 22 0x51cd118e5e86390e22d1b2662645a97d043b2a254be96d087594a08992dc46a02564485352564f47294d2a636c9291f)
(br 103
(k 7 27 0x27212d2b663a9647ca788090ea38671476cc52d2b17525452d7d04e93258831c599a69c813f51ca312aba89594763d0d10118c0c74e4868c512a47d4724a344a092b60c404274b12822568c8a0b063449496e0b121a4643198309fa9a5b92934c1a6a3a961222e96a3365cc2e91918a1ac3a8a3296132698470be9784acd34d416c9c9b68d95914b0c70c725a4c47514740494a1a1465b89795225e4893f0ce4ad6324220c244df)
(br 111
(k 5 19 0x9197e51c2fc51db128e918ea2464a8a9147265190bb4bc9b8851662d4284b71194ac92891a423949c89b)
(br 128
(k 9 27 0x968624b5524989412729789511a2c45f86b0bd364458bb09ca5e2f410a1e54f16a969410755742f4ad9a60f2b2817a9189d214292b296e6142a88b28229c8704796a29c9c9413640aba9e11ea098e16a4e4ad9371a6c195d2525b9472ca52d4503c88f18e1d52f3440b70fa9694526e0b71bc3089d5d45994b10e1d4538af947264d325e4a9b2429a223c3c9450d14a4448a12ca52cc189d0a39a62b85aafa2e62822ca8c96e5f49b94b2642d47528c2ba2d4a09292621a43f8a93064c822a8a145654bc94f4bc968a291e5f821c918a33221d4d30d94348d02549c8d9344988a111a5b4869652dc4e84e8de574a58bf2ec0992544642dd292d4d315d5d48685b9474b44b4948aa16a3a8a2b2a1325e88f25e12334c4787528e689628d93d03652f31c5d92d16234ca89812f622d3505d8a30bf21d1b11a5148c8a288da1a4e49927a5649aa7612f584ab099394157574a398712a9c98b2f62ecc79632565449f94b0ea2149e863a9e2fc458a728a4ec0d948d354bd21)
(br 88
(k 7 30 0x3a8bd24a52cab8a30d620c6988b2a62ec9585341f41f942419a21b22e89d12e23428ea2a4a246a784e90e2724a8959528d9332520ce4c96e56448c1a6959312664bcb72be54caca3224416a8d91e17ab184bc990bb21cbf0d31233649795b27a4dc959594ec61c364952662d48ca3e0990d128c9887d12a51497a1a5584a9b6314908e5)
(k 9 28 0x6323c2ae46c4d52f10a1ac1e4b520c46c438a913a214bb12a5b93b1472629286100da5b9768d91f1235644388d98e274d117e11b49447922060cb72ec538872be2fc5aa36254489b624a17e338a11a21645b86b0b536c990b506393236c628d146c4c52512547c750b717a1614946886f2b2234c395d2766c88f1b64a4a9933262518348d194f2ba2ec6d8a290e25c5f85d92a314284751511b247cd58b712e25499091494314a79455cc36d3b0bb18a2fc9d8751b69aa3661c999534e40519b62f4910439b69c83796a3151b08720c46d252522369a9592a604390a3149288d2b65b45aa361466c959262a3ac612f2f4378689390a694f0d93443089d0963144a9351221d5394bc9293b14e2351b13658cd30379b63640bb91f364b71a6a6987116234a793352c2dc988d1594364428a30d21bc98a8e24412c990ea2fc2dc6d98317e28c8712d54cac93b4ac1812245488d36447ca1122254494bf0a34ac4c9312c22142a52f1b6558068a36a2a462442dd2d2565d93b17e2746285d24a1d45a8c71320c0941132438b731c468751792ecd39692528d9312a2a59590de18e2ba0c7574b546cc59732b6254929692524c52f1c53129693d51c2ed2109118e494db0870b32643792b11626c5d89d2ea2fc6d9ca23610a24a8d8c72f49d8929320bb46cdb2b24846995358c4ac978a38c72f4a315f25e1ca5e8711a63443392b2ae28c5b95616e16a638a31b68f80d11525b93b2ec3445e9ad18a274c89511795b44a88d0ea24430a979324ec5184397ea385ba560a92ecdb46c908ab53519))))))))
(br 67
(br 111
(k 8 30 0x51d0b0bf504688a113628c2b451c0ecad344a08a913a61caf8bf2c217e2b4c88d128255cc395f25a634caa620f62b45916548c214952dc51c91a320ad23e5f9561a216e8f9761412fc2b4952442544c89d12225a5682753118b504bf29657c9d9194ac2325d8ad1d40b62f24f4ac9314d4ab8910ee8598516e2544c4d917626a918a12ca58829a98a8e2846893d2fe4eca1858a5613a5d463a32162464ab292a29391ca1d916558c731a18cbf8590bf1d4a192d0fa23c4183194e1dc4288113628c2b21d4b49410ee2450b18e6884c4588672dc55891102214a92764e47292b0912ec8ca4a0ad28e4ec518a147d21031d2527a20c9a85ba3e2549d8a30ea25a2d8b142c6344298f276338a71162449093923267848c5653b2721c4c688559c5385d2f60ec319992462be459762464789caa619cd11321b25187912542c2c56315226c4b4cf10639507)
(br 114
(k 8 25 0x1ac484448b10d648c5b95f0de2641365b9b25041c4a90fe0d630854882272508839161b22143c88b2a240c2dca11f4bd26208f3645092b0a122c4949b11a1f42ec8912525c205190e21e44ca9a6048396527a2f49789911e0d945ca98b2a6220d5b13548c1e4bb29628295919145524b70d911e2f49a95224a2144b89912a1422649b2924dc9593527641c3b88b1528d8a7853ca09c32465e4a596e56c9e88b2762a4a124a524db0b72c4c506d9210a12f50725640c9d89daf62b45888b11e8f8479190c245c3d88b2464888d90315618a6d8b72cc1b20ab3659709a284a091927a4a44481f45096e51ca912f20e4884c91e2ecbd0ab1761f49889d1b45892126a51501)
(br 108
(br 91
(br 128
(k 8 28 0x28621a0afa1a9896926e654850d32362ed451455044e53d59ca3848d1b12e20c1285f28e57d5715d1362ed070d116545cab89b56409946d451565f81fd0728c262868b297e584bf8d120e5050b10d21623c3283297e234a18a120e3452f13d0d31172fc9e95916142c3c8419762cc4d8a31a2a28aa13959ca095321a6449e94325e5252d25a4dca78d32b22fc4b8a307a514b089d42c379b904a2a41a28588f264d387b15620caf95d14e2ec9ca6a1171044793d14f20d21)
(k 9 32 0x1392b21f4a38ae8f254c18a3ca6226207f4c4bb25eb1825cc527a9086299515419c1fc3ca86a28ad8ab274176988b1242614c197314f50cb186d28e2fc4c9a602ab062f454899346584b69632e6314a796f1671525d8ad4c51b0ad272564a084d0fa19c448a91026145149e9292d2504ca94f2e658cce9892fe134ac88130a56ca4abe2849794d4b41e4224569762a44b896aa623669856d5d58c2a4468bf1545157f20c1e49694530250c4c4d11661f4408c39620f242820c252a46981e4a18b30fe194bf46c29c9691b162478344968299524787f1544bc558ce0f62acc50b108318a23ca18971a64e4bf2a62149e93205123c90833a724ea4a0de0b21ec5ea7247c3f8ad0929392b44e563344494550973143144285497b14e1e4db92d4943155b29e23c5883face5d89195314c54459cad8b29788d94b2b6344db94312d5ec2ed2f18a63ca9a8a839350bd88317e28d250bf2968d8acaae166ad81d84c834ca90ee1743989a22e34c790dfa2e2f906b182f90a16227820c5fa8e2ac6f046cbf0b22ac4d89d1466bd252962149a95716654cb384f0dc2f62f52522eb784191f17ebf8419a21fc4952f20e1323c97e26d310b22ccbf95913a6352532a1144bc850d213a2a8a0b0a2c450897959292164b38a10aa47cd12a25b4164264c71422a41645314134422a6a22e90892a5a1a28395a06b31c398771661c44488116226c508611522143e89918a2ac278d320e4785f88f95a41c9798d4a45244c883a4a9b8628928672fc518c72ae4bcc5a8a858418a294730e1fd5b0979174e4a78c546c51d1f08326c5582c51711753c5491f14e34450d072ec3145cd2f42c0e6bd8a3a36164c694518a5a442c812fe5f820c928a325e2849a95118a4a4aea722044d8d120e2b6a99592fe2ad5f0a317647c559d70d61fc978d310a3445dd0729ea585d85da9e0bb4bc6f0fe4d46294b2be2fc2c89d48d0d))
(br 94
(k 8 30 0xad2543e84a86515a4c8ab15215a4c4809632a22b496ace2024a9410a92fc2593b46c6888f0bb51c2b4b112d4f49094e1855958f09095a19d59131139514c794727a48503145202434308791661ec548aa2ca4bc751470699321523e90615a2ec46c7f0bf51c9d92d1a2538589211a2478ab08512d2b55913613219c69922206c787549411723654a8e6288b8a2811a4a4c8552b22ec378591252144685691e1d446cc508d4841fc9b0a943424a3144d96746c3286f0f21d4428c21328084c9011f4c7047a16404a1847a42344378ab2721fc25e5390b46ca316318e6544286398a50c9c89296228c5586f1762b251d031a28f85d84349da4a11a6887d5644c85912f1bc5648306f24434d010c514e9185393b12c4a469aa61596649688fac648c628f20de0f24955913259458d7d2b459d1b0a342d07)
(k 9 38 0x2cca188f25e8b9030fe52c8582c50326a37863152264ac97f12a29cad0ad174408645412f24eca795d29257ca894d2c64b447a8e55c9e9430b14e42764b85d28a10c25c9945ca58255171ec264488fe0a72b44891728a468489630f261c9694f22e485010791624f4a292d27245d230338b32644ba1a22e3997e26c262808b18652cc1343280a25fa624e885886216a68b2a7a0cab395a22e4188b8fa13a478a8a1a2c65098e27a0a093252c4785525a1d4434b10e6216c6a4a4e42ad032ae5f89d99550c468a5afe24a68a3e08582cc3286d2766341f845302574ab97ea3a4a23c508a72064a49e8812864c9392464043a89b242434559a61a22766394b2b24843a89523e234478ad13a4282a49498e518a58569661fcc184ca5e15246863a2e1d44a96f23e0ad31c8f03d88345cd090d045d0d286a39620b15f4a08ce2c68187f05d1ac398338d3152254818730fe0e4b30ea15a274238890e657c9784ca7243535059932408505352524688b89921a918434a94044044187b1022349187f0e6254a72fc194599250ce1d44188d26c31ca346c0a695733250c699625f40dd6328a8b856aca2fa8d8558e24d43391f0ba156869230f61622289703d962469012fc688434d129c29c8514631cbb01749184b18e0fa48c8686b1022cc2e8952868b9521e49e92f0e61fc9913a4845089b11a1d4428a31766283b818cbb1394bc489a2274a987f14234c3e96511a174be94f21648c4d9012ba504428a918a29d07)))
(br 105
(br 91
(k 9 26 0x4d49589d25a5887112a234408959421ec9483c90631d1709d0e21814ac774642729687110252c2847941c0b24e9072641072845b0f62ac3e89718e51c8c925132124308791a420c4b51734428416224a958da2852d11e858688ce08394223c8b8f225e4c9410c21469286b2a2464a590b156254bd1072b64ac41c4a88f42c3ba420954b425a8b943236464e986a17aab87925204f45ca111e12a2849288f25226427a989ad302584948052c6504bd59424a6b4830c612850a1a12d4ac868c0a162f4478aa262055604519c312d2549082f4ac5096f09e23c770859424a43692510d4b44795f1329a8928b283b9064bc558950ab19d1711e4d490a720be09247a0e548142279811a255cb282c99e1bd3929611710d5943086d2b65448594b53c67868a4a28caba562562a4538d129641c5f0a2a0e47833a32428a28236a29571a22ca7231c85a4614e434a788392f2a495854a320ee2749c9532564c446a821528b81b88f2f417d2109d14e1b46f09510a6884e8a92c4bb0cf0ba08a17c2e89907923cab8cf18e428859461a23b84c90b0aa37842aa2204448b491a2fc434b115d2625048683b83190a51ca08b388f2845f8469625d5450fa07723c990bb09446cc71464e851c951452622743e8c714642883282968688412621f4b68c215711e20ca705225a14e4a96d052248228c220e3e84786e11713ca115b31c1423e8aa08a208990ab94125a8591b28e464cf1172c441ca30772fca90991525e823c83a8a90856c1e50b28453d2d2c258c5d92318e25a292a0aae4ac6890d4d501)
(k 9 36 0xa392f2762049a923032a469c97e41c9913614e6885f25a24a5d857cbb0a94bc859672a655845c83a064ec3d92e13b12b4e4bf12a24a4e94f1364bc4686d1562ec4b98a04a8ee2062544092909ca8ea492f2164049d8a2a464d49907709a96827499202254628712345d97e41d1b1034842923792f28c29ca106886f20228c8692d236254629662ec5485da0e4280ee5f8b307ea393926a4045086f31c1a2839472562142c4a713c0a798ea3881a722743b86b29226c538d11424c87525a2149090d0912ec4e4a92fa434c693930656cc7abe1748d85b2ee06e9188d03626c508730f2214d18530fa1bc5388313a13c31953216838a323c2a448c54cab41c378a32c62cc5d92b08d9525e44a94f27a534a19392425f88084a97e8583142e87d142838852424ac4c91928e2fc8b0418672322c4a18851362cc37a8e18ed08591561d4959391769281f52343425a919212a64644189925e5348694b2365149d9252561165d94763c31e31c6f1764ac3d854a8e2150316712511b464959630ca404819322cc4a9211762844d8ab08b41c41c6f09e2145189609289b2ba50454a721f4418a10f252c4bcbb0ab22d072324eca392b0aea0e808bf564159244bb1065fc808a12c642c2e89910a28cd10a90be88312240c8c8452521621392f2fc244b32d21942c9324043a89b09e17c3792d176284558950ce5649088545cbd0378a741cae8992825349792528e2449d883a32274a584084044ca8a5241f52d0b11946387551c264790756343785f93a4dc9890721a15f18ea392f21a9c85998f29a57c9894120e40d2510731431d3546c28c83083aba2b69293b296505210a3083a4256cbd1594b49d82e8f620e40841a1a51c9aac60b141c9794f11e1224c81bd4546d0b0bf14518f495192764b4a986324253c4590b21a958405430ea22c92886a7258c565070de274628a58a724a4a547214cf))
(br 129
(br 99
(k 8 26 0x1b44e8b491a5488f2ba4b4908cf0aa1120a936c51c99272988a0ada0de2a8692b41bc8d8bf2440634c4a08810db2441c8cf2421543f88d2b46506d8912a5450a3282544ba94f06f14f1851b1220deb29452ec11e488a945c28aa092122e594a78a2a36164359431768084483c99e4e4388911763a8908489b62648546ca794d06a574928550ca50c8c8a305e4b49089722e20c4e88911a2ec3a93613d1214945d517136568610fa5144c88d83991e2b48095211751d2d092952ac83c8a92f22144e52528cbd0810ad4d4a38770fa2142a92d11a484ac8751761bcb315b11b1f4a992127626c8588da2e29e6d83c8ad264a109928a20c4d8bb272564d1)
(br 93
(k 8 31 0x4b4ad36c36c6f01d5210fe4c4db0d21dc4d8b32724d4a798d2e64c466cb131e569632561a43b8b347c8b1351849794512f096962928952024784aa320ea4949a87f1121744a8b3136234a286111e8d85f85f84796248497a4a63d3b02c4454949d8612f408e6d8792a25949689510218c4d84894d2a46345d31e4bc8387f17d2f48c95928a53847c20c9136c9d8cfa5e5143088d1621e4244bd02a2489562742ea0e0f25e91e54c379a22e624247a8e2624945684b2fa0912b4ad88d2c629d430e21522e9450ab344a385ea3619d170839b61bc2ac6d87511a5144e8270de51cd125c0bd0be1fcd15646d8839021123a88ca8e11eb293512e2868f88c8de5182a51f2865cc4a8a707f234a988f0a74bc4894722e2c4558971ec5349d883a9e5f40188f25e11e2e8b98962741e46f0a722ca988da2e2ac1744b89d2041bc8f88f51c85)
(k 9 30 0x19e514b124a19e9582f4a74e433c92a420f2484c39952562b44897528460416c7d19c4945506f22c24a204cf0bd18541085216216928ad344162276688de2723c8215992ea5444dab2205070790b1485350850a74844491a0fe42c1e44897a28e688812646d92f4ad1b1254e4a182d8ce24449437169272568568c61b6968552fc46c7b1461794d4b12b228aa388914e1e5252e64dc978832024acac9470ba1f43d945162908678bf0a7494bd05fa364a8909252364288d90b0811394d4bf10a24a5e95908551c518514bd15a244a723c50c408db1451542fc47a4a8c85892f2f25044689510a6346d8808ba58c56a0e20211e519365484e44192b46c9686324223c8c86d8aa5644aca30ca27268851a0e10280851a8e1a2508494ad29c28c7b12a1d44289b27417a1a2ac97d3565444e90110236d0717e55808936c9698f2b4b1a4a2143a92b1422c49a88f1a205f95a1ec838a311e2853524215a4083c8de214688a0b1e12b1bcbd12b5644e4db106678838d12ac5344e5252a658c858bf156488858c695a58c3d959146344429071564e82cd811061e4268631a222ca788d91e66c6da8e1b603497e679324aa3e28a4ec8587d1252f44e92d0ce20c2a88d1622ac2fd5928e2151702162087136c308b10ba9297e28c1c8810bf4acac8910bf5142b4b32a4838a11a219e32868a0251c265171362543a87b10a2ac97)))
(br 95
(k 8 37 0x4888b91e5448693529e5887908e1fc5148d2828d88b93a0c24b8458ce1742c47125e16c349762f40309312f52525e42c20c6b16650d470bd4e46d8bb23e236264ac95117686892962026a8e5a4a887d11e4c92f08114c574712b22ec8309d94145ca889d0ee104aca721744498e36c3989713147c3f88b2162c4c512525e2c5350b125436d2b0db19ca90db09298e548bd09d1944886d8aa21634863ad21d49c8b112a5685e8950bb5249da0211f2b52114e33c558b7)
(br 88
(k 0 0 0x0)
(br 85
(k 0 0 0x0)
(br 89
(k 7 27 0x2a49688f1428086f2149a94129e22c2b69c9a21949288d854a1622cad08b236504214d129e4949d9392c6194cf05e4a0a8a2a440a021423e951276194928d11842b43b92215216e42a321321dc5b91a2023a8bb31c25a674679192c64345d98e4ac3aa3e16e90895147176628a71b611a4c4bd)
(br 99
(k 9 30 0x51851d4b494a294f1064049c81225e9792820f23aa0223405490ab2a024ec5094d2645fd39145214989952925f50108a1bc3288b1221d49ca1a2961472f50d4942b49d46c8b817a54a2e07510a8b92d2b4a8a7a17d42c4c9022020d24049295a9a85243c9372c21a45095a10a5e9512024e491ab214659cb195910a2843788b0ea24a8b90b31415b494caa2e1fca28cf2a24046289713a28d210ad2b217a2659d0d252c4188d10d3143fa3e05492d0d9a5a928911792149095a1dc4d8690fa1fca28c542cdb04051b0d21dc494992a428e8dafa0e4ba87f23e122b188510217a9186502a51f24645d472625642e98a1bc47cdb1a28c81bc8f1121949088d28a4649a8ac89b242205250c24346285f15f28c4951f12e3444e97611724428c8b8f22144d8bb02ea2e494a88852162848093505ea02314990bb4eca90bd24a45d2d12323645c4891a34422e3363c97a4b4a38812a252c918531a222e859351325685d8ad2752f0a914114911e11e70cc590b4b53113158456c858970d2688428d16044c892ad22244b52926a544284bd2b42864da72106628a385951425e8593946c20c2ae8b95a524a78db29659c9a95125e46c9ba4615b15a1fc3789713a3c88ba169087717f12f46d1908f1352649091b28e50c5094f0c21f4428d12723151f0a108d8a90d63e86518a2248b86f20c4c54324613946c8b92313652c990a222e3688bafe272688a693a42d0d056d2d2e622ea988ba861949c9492964783fac617c4b46f1364d46284092e28c0c2478a90d64d46286511217c9d0ee18a45d1b0a91311e50d06f54417a8b89b12e2b521042a6250cd123e5d83789c8ab899053c5d5148b84546c2a90a22e568832844089c91254448c8588d8a145c214992a45152119510a4e852545194574a7a6a12f46c4e949504194bd04c90a4b4d1404b7)
(k 7 23 0x14147c4646926228c468a890a4343b9b626c0c51851f27417cad07f2f436d670a74bc2a50103f97a14329ca91022751704e9b62b45385397a1b84c4569b64888392d2921344e877262434628a597a4044d91722c13a5b8538891225e89b1bc1c48092f15a254518910de29c4091e08531497)))))))))))
(br 72
(br 109
(k 9 35 0x2a45a87b15a025c992d4830f6484a18cf24642c468750851523e93b25e50c869390c65a85d2fe4fc6788d1021949893b0b5214919472424d84294e0f65d8278cf10728e4c9312164849d03d9524cd1f0e20f628618c6796a20e9e883ace25a9893b13223441d2123e568568992664343a9460ea1bc539426383a9a21024a8b31562c41321320ee3a8194649b89d0ba48cb516629c54854a1633c5593b15a19c3886512a16c9097e1952422acac97f50c1640c64292e5d83da8a23433cb10ce1a23889b17e27a4c84da6e0b55949c9b52a254cac89b1564f4d29471a25153106796a51d0b0154b51525fa3e0851a2838994642ac5d8730ea2c43b87f1312fc3393d28a42c4689b0e21ec9d0b297620ea29462362165686f27a0d4328770fa26c5193314e09e95a968852040f6b2b020dea88ae8b52649089688619115a4ec679a14b4c09212622364c4611125449e9330e228c5511a2423a8a38bb14e2344c92126ea28684b5132484388f202787518c4d8a30fe5391f0772ec3893a272194bf04296a5098e818e5)
(br 103
(br 111
(k 5 13 0x6958c978850ba1e45389895a28c909470b54644d8b3)
(br 105
(k 8 27 0x2161462c42c61e5592f4214b51592ad0725e46c46d7d051a169583c92f45c075574bd13a29c55a0e2544b9310d22d4ab847ae66ad5910740c9598b2924ec41c85097a2e8d813d2f507565014e420e968a312a236429172421469891913a4f4a698d1034bc9590224a2722568b93d23223680afa1d44089ea762724296729628c4c50b1173422148093d146b188ba5e1028393209584ba365f9411175149912d28c1d4a111e22e23c952b652c494968b11460b346cbd0751c42759d12a2364b54d4642364a93124a4295912b4f446d0325e48547)
(k 9 27 0x125272ac899045afa2e8a1aca236564a388508526446c2cd470b34ac42a8a146162479561b4272be92d34246c4797e5487511b162214950a328a508929a2166096b28830b14945f8d115629c9d12513256845cad032962184ab87928c4c51b1320caa88a3aba162d28a39a211e2a854a5e17e4b85fa022743a85f92a40849499a560aa1648da72204c784ca0215a46d4705f1d4464950f2344508851bc2546652112547c8585894746c28d8d13917e57c5892523651c5994f0fe9588da5e2b263cbea0258c2a4908992b4bd05f82c5392ba8d89ca4a28640afa27297856a5625658ca29794848c85751b2728085691b2841015f48155c4c4d29792ce2c4c888da0220c9294113955c4b92b23e5f92f5f485919264404c4925058a369c91f12a485a10b296211e90a8e14746c8512f2ce4e45fa5a15b27e6343c9492be5ec8c8a12165348f28eac96a16348410258d251421a45e83e8f64bc2b4b5132858102b1afa1bd1b12150c46c518ea10b46da102f5634944589925a1e4979a12368b89085a93a2164495130a23c81885a7a296b285a8eaac842c978a31324c4508bd2fa1d51b2ce4f49095322e5650110b236a285651724228c8191b27656d3911b464484819512362369691928a22e928929035cc1668b96a57c40c8d97524a8f8514bd27a214908ad52c46d2f51cc71852ca51428ca095d1a29c8a71011025a840b565442149c8404a713652c3ea5a2f45447907522c4e5251331a21f4458a924a2a8aca8a25e5a98e20216240a360ea1625693a20613a0f25eab2146484810a359ca592f27a102268d10a717a26cad0bd46c5889558d07)))
(br 94
(k 9 28 0x4941a81ed2546c8b87f11b166236132858f64b430e4f547282154388a925e9c837a560cc494a30b1434d30ce96a4e523056d1b2324ca021b21b23d8ea11e9082e8b3a0281845d0315248c8fab22065688192322e42c588b308f2d49512103e91e1dc9f94b27a0f64ca8e0e4919590c60961749190b21480842ca94cc8189e4787307b11c3b9174bc4184b0820e65f85707b08f42d2512f58c3c88d8a3a16216a59325a85f87b0d65648b0b50c212c4d86327a52c3c88b2ec40423c9f90127a47c909432724649790326625e4189951cac9460ae11b4eca31124f4908de02d4919212ec9c8470c622c6f2ca47c2589792346c8591e508a38429212362361e5030aa4dc6f21647c4c8a191648cad31c494495032ea544a2895a3219c869210c20ea458a921648c3d95625e2368b88b95a2324c8928de40c2b81fd190978de0fa3392345c1fc7b14215a809564ec57c23c919564d91f39416a5d86f0d328c0a309527e1acd31629cab22a6282918a139423c4b101146494689532e6c7812a0cc5b1622729094d2ae4796a246bf8969232d250c2f95d2725044a9031a2568359762b28f9561ca2ec770bb46c494d904d9462ec5d08f25e2b4bf8d90ab63c8f91921a4944b4bb15218c8d8b52461844ca761361541bcb51321e48d8ad0d615c5185647b16a28291a766385a9451b218e3f89542d07)
(br 85
(k 8 34 0x3f8da20459a4a2343893b2ea1ec5495125a1d4a2815a92a2e22e9c87d0e21ec5397513aac90108126433856a4211e8c84645da4a0ca908750996844a8a995a4bc809460ce28d0d11748c24a40c98923202569ca5f8a11a22fa1a2ac92337c1251be378569024bcbf2461be4a811c2b55937cd089916628cab92325aba8570ad45ca290106f92f1012548b8b32b48f14e8585d85d9bec78850ad23e4845992e1172ecd301a2a691e544a29250ae18c4197622c4684b0d30d63887b1234843e86894e2744c8ad1522466f8671591fc428e50de8386f8698479764e4568e50f647c534df2540ce394a72ba45c2084f23e4c49c9590fe4946faca1be3a89903362d91e4e4af90b101214a586fa768384f0ce11e8f84d0d21a6a6885ab21be3f9171ac27281a4211ebe88392e2c4b5)
(br 80
(k 0 0 0x0)
(br 133
(k 8 27 0x51d2511e22d1b20624a5697e202ba84789747c34c7531e48c539570b537c4d8a320e0989b2a496a928494d92a44fd4d0a347c5393d12e5f957296a398f0d948c81810328aae97e52c9793b1b28d8a2a1a2149e9574042b851817e34c4b2cc5189714e24a4bc6f0751a481854a022154710d2624941ec6f0e625c4291f0fe5a8549250f22d43f8ae1990f6164989634942bea3aba15c46c4587310a8f8750a363c2e93727a131595012040eea486926e2a44295727a51421aa494527a3ca4663869a561a65948b9a211e2d44188b0ce1fc08ec7a0625c5d42d8de29c9195a092ac6404c741c1453645a859116134bf1464344795720e47c809032c448c5a96515a26c9e88537c9904b15a5d4ab9071beac85944bd4723e45c568972064f4a69070d62c49912a4849582cc9925e6997d2b237c63)
(k 9 35 0x3d8c714e34c9082b4409232b65d4a589b2652f10a3944a85d95208531cb31be1170e22343f94325e2465983f95a6c8df1172a48c84c8bb08f3649286c8ad0fa13c2e86d12a20c458d311a0aa03a8aa22c46959112269851a62a4a2a4a0553648114548c6148692a4642ed2f1ec272494d312e56c979191524ca2e4841ec9895324650ca78419b2524258a73946f9620c729c690b147c0154bb45c90899232478e52c4568a312a8197e11e0ee36440901242254468d345c6f90708b8c70fe50c3385b20622eb3840ca74bc9e8494bf1e46f1020de568730d61344588f20e37c8f93211b2fc1c8d32ca54cac85524223c6f90723e254568bb28c7289b05198e2ecb32741ec274a386b1061342d86723e464918ad9191251511234051b1ec5252f11740c959a65f89b08141ca5845d4d2fa6dcb397b1164ac3c87326e0bc45c3a8de0ea2f8370ba19c4ca362367297e26c2365fa0628e8f9072c431cad0408a911647c8388f40c7294b09a1dc7f06b1ca2643e87f0de5f45698f1362cc8392e12545c72ab221448cdf14e5a81e49da5e22cd103788b85b232494a38ad27648d2f1161dca586b1624c84f0a91fc25e63a0e1324b82cc992d44791f05198e4ac2a8850fe2a47b12a39441c2897637c5705149e9751745489d0ce4aca587f11616c348770a298e4786389d0e214e8187f1e4359321233648c88d0ee4b42185b0ce2466984f0fe5985510a1624b87b2422547281e4c720626c4a92125a25c538d12d46f91f2b22ec63)))))))
(br 114
(k 8 29 0x2149c9428b95f26a5349289716218c948db25a5b847a061c49d82dc9995619c3f85590a2a4478790c617a2788b41c2f483a420589566283f9b62049d8a127a4e4948851164c89c8a929640ca794125245ca394327648445a0222e2dc4c94e202464b3098942204429012521d42b86327641c818b12ec2ec3d8ab16e5683e8bd1172ec3f85e9622642dd4f0b718c2657f07f29c9da362024ec5592524217706f57cb741cd91230d91328391b0e22b4589212024b4948631252325e898a2e1b69d88b94e2f8df)
(br 109
(k 7 24 0x4c45a94e41c504b524a48c4593111a56825d034843e85a94251441c7f05a9328685684689e1fc9193128e418568508851125a9330c21dc3e94521a5b98e2ac588b30b504c8ea6398a054a0e1bc3a93116e2344a8ab16241a3219c264d1)
(br 111
(k 6 21 0x15a6387b2fe2d44c4ad2ca5b9450f61d44c8b51b22ac4a8ba93128e2dcb10c741c3448342c15685a1a19e9c867a422cc8c8bb)
(br 99
(br 103
(k 7 22 0x8b84e9061065e89796e2a48593145c228d115263c3a89892d24aac937163594a19071320da2b2928ba2b29c95a0a922e2dc8117d4bc9d9a146c16e4198a27620c4ed6326230290a6a27a242ad94b1464bd4704ea72a291905b8a2a2e63c2dc990fe34c850f61b4538650852ba548bd11b15b52c8691925ea385b8bd5f41a49787f1d4214a2ab220e2b53512f48501)
(k 9 31 0x1845d1ac9887123c2b83f0d24dca10ca10a4b89d01f93a284810ee1ec3e852c8f2242b4d900da5d91e2243e8970b51ad1721a4cc3287703f18c2d5190453144a50713d14258ca78ad0fa4dc8392521aaf87b1e42d43e90b29e57c4bd1710460c9287b07c4942ecb510a2923090b0f61748b8be07917c434a10f62040f8891b241c830315170b541ca126e4943e8770be4640bc834840fca30d11021eccd89726e544a584e51728445d2324246c6c89e27a3645751728a46427411e979425748c93d57c4bc4349c9192ba5a9352824cc688810d23654915908d8f22d48ca2eb289c8a296a9484d43442b87b0ee514b503e20d2f09496a41cae8f25d42f83f4b441c41d2926690842946808524b535216a509030a91f4c085484bc8f12f4c4a182526e568a108a0d9194610ad52c174408b32142b47f0a71424ec6c822ada34c2f12f302928c509191b4049985d29e4dc8c96120e4eca193908f1ec8b827047a0217cb718a34c9296a2622169a93959c0b542d2f1664ec4094b1a627a8b8a71a2284751e414e1d4afa162dca30869172dc8187d14234c5387b0fe41932252494538a32c6544a39810ee5cc869190f642c18a5b9b216e4193b20615a2f84f0ea4684490b0850894045149288523c3e87f11a1423aa5e0c22a47b07f12c51454a7a0a948c9d9170964fc178a116e17c831030d242c5094b116568101184b71ac5692314e25e929b213f48c1d51727609e47883a0620656856a1616a80a420834bc2f87f1522d49903f1322a4b795334263c839452064ecbe95f1060ea2f8ad1760bcac88f28cbd))
(k 9 33 0x85464808852d49296e1c4bb20e22c5193b46cac8a92425e8991022745987b10729e2cc9d94102751c86840a6610a8b84293226a4784c94e4bc9299e1010e241c9e87b2f4549371022343c89d1664844ca4619e55841ccf1662749d89515619c918b5176176538699021623b859942264750fe22e41c5b8b525c0b524611e8b92517a22d1b12e1bc9d8752ec4c8369021ec5592116222e41ccf1521fcc50b72b408f2465748694714e174928a2b02246b989794224a3c88689538a174d098f28e0fc928972969683b94621a2f9351021d4bb05b96a8b9690be28c809190e25d9250ae2049a87d12a1d45685b17a58858a768d85191a2740790b527658a36494bb0ea1c43e91910222c9e8a313a254468de2ac3f8cf1326890b0808a394641cb18ad26e57c3f8519372be20c7b142083a5e45ca70c61a4388891163797a2341387718a2049a89d12e34c25829cd30673148596310212e8b8d115a5584d4a92642b4b30ad18a4642593510241c4297681843490907013cb529c6f07b28c928572f4a98539a631459848ca688da8e146af86b3364050d0d228a2643c84e4bd14657d0d336274bf85ea8e146a684c96216aa18c52524952f15f5649e81ac2f50d18a2f95b29e202519530de8385d8b10bb1ac8f13311b404838c513c18a2f8808de19c1795358c2ec808a8a9a2cc3389d28e20e31a4216a25e5e8d12b4b70ea09693f41cb19512f4629251022b49a9471a22468d8d31664853b0b50f6344408c50964d4598bb10681818cb725c2421acb70868d12dc90a0217a2645f0f20b662825d471bc2369f90720c16a5b8830ca1ec819452c4af85e86718a4787512a8584c8a32163f84bc6293d09620c434d12dc3a88f2acd9))))))))))
(br 92
(br 157
(br 111
(k 9 29 0x1672625b4b094927a5644695f0814949f92125a131344339212ad0309f4d4484a596727a2cc9888d26a58c9592515a5ad370b28d107a2344089f4649a96212b40d2f266554379291310990a71472c41653d34c928ab4acb9869a961565693f1254b42ad2104b4a451c9b09d16a28c9f09893e08949442947204908a8a6a4fcaa98e8584f92516a2146396b0ce4a4569350b22848593d41c087245191625542ac589292425cc4ba162aa468af1ca19d1f053c2c5074949f2d64a48f88fa8e11442cb50859229088589ea4a4284894918e59c98aaa1362a64fd250ca2d452d212d651cad1292421dca2a6a171464a489b1664c4aa8ad11f4f5331254dc28a2c692ab255442d7715955c9b8672d697855cb88b32624f96b28e25e5a827d254844bc851252b41149296b166a28a1a6a2865256312f55429c5596741d0333c1744f9031623944bc4383f2ba51cc397326e25c5894e18e5189295a1dc27c7b23e2cc5594a0d128e2bd1908a18e438ad1a64ac908b526a394aa8a548c20e48c41cb124a6886b2a6162598c72624a4959212aa4bc4282e94a284bb)
(br 114
(k 7 21 0x14e0c7494988bb2562a51715e18e4944d8afa4624a5794927a4cc9f92f41c126245172fc26683a3e0ab24647c4f8a360c578b09562ae4c83897a2c23e8408a232e1b6c08a92d2a08c0ab214658a0e4c5251174ac4948fa3613ea198a15a15a63a4220ea8929)
(br 129
(br 131
(k 7 17 0x62ca18fa50c5911b2ec15e68ace14e5085194f2a44f88c8a32d436cc504ea3253c244b52648b8465174f42326d9175041764fd1915e28e678b514253c56a660cf27e8d94f16a2bca089f2925649993d574978464488b19195047d2ba5844d93517608127c5e8af3144b4b115a34525)
(k 9 28 0x5a92d12115d25a569612c631458a2e59c24a204858a52b5370485432ba5696f28aab82965495aba9510cf34c518bb09d0630aa9b94f0ad4b452945216152ba87d1a6544bf26625a2fd2b0baa422d2286908c51a60eaaa890a8a2ba0fa3448598e2c44e9229282a4a727c24a5489314a1544897e10b2b53108592d2f29285d4ad48420d452924c450c9d18a5a825aaa8d142ca303392d2fc4f8d32ec48451a560cf485514bc5ec5189295a5781744c493216294ba8a596b27434c672569289f1172b4408a32a236c5793224a04d2b43194f0c21f4998bb48535063ab22aac79492865844bd4515a55ca795157c25a33cb59492d259caf96d2ea28c95a5e5646d8af26a2aaae9514fc1c43398d09a2bc319612c64fca08929324cc6896b25662c2d4cf1664c4b385fa2e2ed1930a67a6a28cad0c6564988b12a22ec2b8db26e42cb28a52921843e8c51a234caa95f1324ac8ca8e09913134c5e8672da234bf0c636ca893525a4845495f0a710624c2186712e26c2786316228c5295a13a1325a9751524b4908aa9462f4b39571a25ac36ca8a9e0ea5288331c14f4dc871b6484538a32de20c851762421554c4ad25a2c41c4bf12d42c4c4870c52644b5170ad50459caea921a65d86da8a97831d312425149296f2be4d431cbd1ec28c6042692d2c65bc318d12b445d552ee0fc5d95f50c2625f9552ee59ca88b129657c4283f21618a978634fc14f36cc7312584a89832ea3444b94b1462423d9350af264b793f162525470c794731d191510ad07d494bf286152494db0a95fc275171254842656328a2aa29e569634b4314368f64d425a2696d132594a894922e344aa95f51c1ec4c89d2c4122a89754bc5ad1933d1b))
(k 9 37 0x29c52a2e5c45a89713d33c558db214aa9512962fc0d30298d114e28c850de2fc914b52527e8585350b26a56812f19e2746d8971662fc518d331d2516a4d4ba92d14e25a18d0b09a4a4a7a425ec17a85ade18145d5710b5440ce8ba8a555431174ac34cbb06998e9188ca6641c08521c3b92d0d255c3a9b62346286b2de4843386f25e2fc4b4928538a326e19c8f98f26a2cc4e89b11f1a249a3220e4852317e1292fcae84d2d61d44d8f60bf51c9990713629c1e93f29636c494870b224c9b94a1225049a86f2f23445aa160bd214db8d110e5b43d90b14a9785da9e6385f85f952284978a517653c468a734c24a6385a8eaaa82d4a79764b82952509798e17621c9f94a245310bf2c69090745c077126698a117a315172be4dc1e9191374bc9f91f1b62cc538a32c45145a44644889993534c5a8f61b4b186998a4a49fa4218e8585492d5540c2489622aa465750932fc122a390e52c6d90733c5445286917a4d4678a88cf42c2949711727419e85a420bd31c529330de8f89291719e294bf0a60f65a8b112656a36034451d61162505191192fc8b95d5144950723e4bc34c62a621b65d43994b23e4bca0842ae25bc5295d2aaa8883a5222e3a93509d2b424c910b6284268890ea50c3d96f0bf4bcd32a24a49a867147464b185f0d636c62885098a326786314b47c599070e62b44b89b2d51b2564c842cb513a4d49b919122574a292513529c268a11764cc9193e17124a5bc9996b24621c5989085a92233c6896b51c9a87509124a5f8a5a5e2c4988c546c12548c2996b2823445f8872f4679062ec838ad1565544f92b06d9410ea314588bd262484379252ba5551b47caf))))
(br 152
(br 111
(k 9 33 0x4d4a992f29e5cc5252526e4cc9185a8ba6b4ca95d27a22c5b895a6a2cc991021326889b95639492a3e216af88f8c71342fc52d4926a4f4918e528e26d2905b94524a6890a10a9084b44fc9942cd312124a4f452d552b64a4a29352a65bca794329257c42d2f26e4cca399e1162923285d1a60ba96896b2a4bc338aaa562aa4c8558b715233c90a6a29e4bc67a8a394870494cf47c9a9450ce394b11761294ac9a8b523e2c4a1034a4a4bc94885a7e2843452310b4ac9b9331764f8728d116a33c4295e10a1325a89d27a2c49789f19e3945daae23e2b4908b110a5149a88592d09f2ae29cad98f26625c9f826ab254c29c8755455575159274168450ca096204b50b12b41dc53ac651455caaa6a6785681c90b27c9b98e0d61623d8871a228cd385b11656c4d8bd98e42ca2a8e0f610a3585d1222d4588d12645148f88592f13a2c44f9352fa4ca5615547c69cbba6a4842ad252fc28a67a32818554509492be85896a56574a795710b4bc175210a494f42c650d321423e2450b28e524cf022d551228596219e3394313e17542c428672be53cc71765149b9331caa685f85f4af843a5a9589589947c92891895a92204589431522152909e90e4a4a10632b44d82498e10655a162064f9711ca2eca5)
(br 114
(k 8 33 0x856055f2de1cc3094b2ea4cc2b95131ca99470971428d8ad90663c5352b05612c3984e97e4fd170a150424d4b0a14cc25cb309d2362851f0bf10e284a509d4942841428b98e48c3793609746c2d86b2b24fca395324656ca594326655c438b314249424c9b4b44cca09460fe548a72dc314af1232964bc6292516a1dc9b91f14e22c9f12f15e46cdb0508af2dc978a32ac28255d1924a5d88d89d2c4a48438c52b254c3194711f27c5f91715681846c4d88b25625c538b113f24d171222ac8f94b176604548db252544ad)
(br 129
(br 140
(k 4 9 0x1372457125658c5051f2ae45ca3885)
(br 141
(k 8 20 0xc736c498a0a9661c6988310a28c245370cf58cb38b12560671461d45695e1b65145a86b31c1064c8a721c5152b11f0b520c488b110e4ac7b06292b1225a8578d354414e544912ee31c5c54f514cf04395e31c5c4db0a733c69a429789a92e0b533c5689131c3996d2c62b45388d19e1326da5e2f42b4870cf2a42e256a424b4bf034d4133c554a90db4b45196710ab28a88544cf16b17ea28c72442f5410a7a8a56d6518a16b515251255d4528484a0a5e53c9b9651d42b49b98b13629ca089b90e968258cf4fc30e5396327e25c830c71324fca28b54d50b0db23e26c3f8d327e21c2c4bf0e25dc2fca32ca2bc4b92d10a5d8488cf30e5ccc896512e60434ca297e05f9224993a14a548ad0a28bf55456ad617e5d85fa5a25a4082e8cf05497a25cb88bb215210d32c517)
(k 9 30 0x15a45d21175042204750baa6a538b118a19c5547d484a09b1055aaa3087115d2146884e9322ba50d170b54fc69a5e092b2833d214f42749e9652a445c2b40c26d86b063a165faea25e8b85d2d463418a36c312d49f16218e3881b64c96a3d8ae9a626a42ca31172ec19e2ecad15e26c1c95517a1842142b54331c1565f8c728c45cb110b63416a6784995e1c45d98a34d210b50e22b4a949428c4f467a8634c3151f2da6344c90b27e5949991751c2c65482a52531c275951162bc9f892a3e136c68d32ca62434c694932644845798d2ca2fc6996a2aab68a1a7a51c91048436cb547c538c730e634b895b12150ca5a4a23ea08912662429b84ea2e2ea549531a751d810bd89b9552925050b0a32fc5395b29e2b2908908bf45c31d3312150c58a4a5b45788b9a610a5d88ba7e51d2d02fcaa8851a2314a391f2d469a1652cab8b110e5842ac85a4295814603f9228f89b2bc8517e27c47c29d214d4214bb0a331469a5e23e528859212a49696554442c21454a2e4dcb293505f9a6554678c70a3484544a904e8611564dd0b09a45cb50a316a1547b4bc156518bf2bc2f43197b2c61eca78cf10625e8b93f25a594a08ce09916a9788513e2bc31ccf0cf2c663c5890b2aea9973296504968518499321261851715e22e4f85fa7e9280cf5c4aa90a9289d27a2c4a08725942fd2b1b64888b97651d45)))
(k 9 32 0x63a2e2ecac95324653c5093f1552322844e8ab14648c5a90a4f42f4aa89789793258c14331cbd484b38b10bf4642428b8b1204554a526a0ee2149f8872ec2424894f32259c97a461226da361b651aba17a24d4f5543685893a21455d2f45c2145d8ba17e25256d4f0e61622e9655ac10e4bc9110a2f45494e22e4bccf08b9a6534b9a424d42ca20c5d8672fc97a461222ecb546c6d93d146a2845cc71252f25149a8c50a11b49e885484a48a32465b812e2fcada2e5b88b12350c34ca126a2d45d8db25ea382e697a364fc5da960638cf46c4998d2ca4f4559452862dd572e6ba897aa2085236236588b3a8e0b734d2119e4f51729609323652c45937246698911762ac5287513a5f834cb715656c5d93d4fc31a8b96a5d4a18a34b40bf095451454bcb794b27a274ba845d1b11b12124cba92f1422149e849aca4888d96e2745ccc093d2ea4d46299358cb785198124a58ca78b752cd313712f31ca694354411b292638a2a2e2849128628cb512f51c0b14dc43a362aca58db14629491848a8e19e5b9752869688d836d1b5542fd650e2292b593527a584b194725a2dca1a7e24a46c4852f26e4fcbd9650e63aa1614622c5a8a122e48c9f053caf9492aa071194b79552fca08a52b6969a64bc45d292c251cba9510bf42c42d212962369f88d96a25e3d88b93227c4b4a4a4650d2b08d94748445c5bcb72be58ca39a62d45d89f2ea52c558db0c748ca79254cc0d346d2f16e4fc9e93514d4ac3a92d17651caf0db14b0c216a08b16a4851b1a22649ea164892328e55c1b68d8ce09d4949f29e2364184c96e16e8b846d0b29e55cc3aa225e5d98e2369f852cc74cc2fd2b47c47ca893514a2c4ab89288514626cd28a729e574bd95126a50cab84f96a2ac58a4222eb282f46d92116a5d4ab89f28e50ca888594a4f4c712153c9f92b4b44848b8d12dc485331262bcad))))
(br 167
(br 111
(k 8 29 0x2e95509127e50c9b90709107b106aa94e26c72820e9699ea38b7484a485690716251c92a521431652b0b116e3e826d2125e4acaf0cf1366889493221c5a925152678991624bc949352c661c3f94713a22c15a264970af51cb192f40c278e525619e83a3e206494a512101da524852b1ca26c3d8512de19c9693326e50c4894212133cb311f2ec23e2bcb115a244a58991065549f8b725614297921166918206908b533c928a597b2d65cc40d8b306534db8992be4cc8392950c42ca189728a5542a8b52664dc908fa242578908662cc278a51422ec95896a464f815a8f90726e8195f2a64a45d85da4656c4c8a527e22c5b98e2b210b4d45287b47c3496106d4840fe8f86d2dc40c43aca48c9b811690a3ea395715e4b4bf)
(br 114
(k 8 27 0x15b4f4ab45cbd2a224a58d570b728422e4caee17aaf883aa61422f45495112ea385ea6e286b2824d212bc24ac09531562149e95d27e4dc5b2922862bc949372a631d2d0bd4ac274bf09f97a4a4ab92b25a56ca495126e5694b13d19324250d25296524a88b34bc495331170c749455cbf1668f845cc70932fc9984ba564dc4945b94e14d12e949452ca2849093323e4b5430b707d31ca593712e4388bada22e2fca912517a22e4298a2cc97a3617e41cbb12518a56c999530214ab4944b91f2868b8ad2562ec8d8bf2a28189294d0852062b45a945116c194b25e57c9e94907f20621ca98911268f8839324dc4849b0c526e4b4ab166242538af8a710a5342ed2d1324dc5992f46c579332564a4db)
(br 129
(br 146
(k 8 25 0x6383a99e2c22f4832362a49698e14e5589b8c64fc9e8870db274528d10539a2698908e218e4b8639170409522acae93f1a61f4cf0b525c91214588bf0d31f45aac616aaa88d26a16aba93d18a19c5985a8ba26c558a716308746cc710b4ac2366390a25e6d8679624c89f8db12e2749f09799e4f4588bf15627c9f9351711b650462a3e57810a8f9b62ac5793517e2c44f97622e05496b27a18ca992b156a08b8a5e678d127e2428ba8617a31d7b0bf62413a67a6a02e99e45cb296a8588b9760931b629442917114968ab1171764598113211b1766396a1524d50b1a214a0ba908871762ac6893525d1f04592112e8f867a6a57855d4314a36c9a9625686d8c094112e52caca3e4842c65d92f314588af1452a65649689d6244b4628b115e484750c507d26e5ad214d42c49b0bb34c13c6986992f1744398912626c9112f2425045d9352b507)
(k 9 31 0x41c2949eb2247caf8ab2143a88d96a514ba845c87344514b116b6c461583087654a58bf0d103f9a28f9171422c446d9111b34ca1a5e2a234ce2883b62b285d418eba867aca8d8bd22e2d5470a55a46e5c52924dcc199536252c5fb022caac88faa616a9a88da5696811b21d0726c4388934e1d4c727e54c5e98311f11b51d2f10729c4b8ab063a0e4f8a8ace2da59d1711f56447c41d474f52d11f2fc9b9710ad4acaaa8214e2aa9b8428b31762d44d8c512f2bc4b84298733c5f8b10a8aaa2c42d4a92b51b1452822fc998e20c52d442af626e51d1711f54c17e8fa6a18e6993d0b50cf29c31c539b621c4d92b11614736d1b162654558bd22e16a31c2d40f65a8db33c4589997a5685390e6542b49ea2e52c52d350552ad551352ea3882ac8b95a2c44f8850db31cbb1b734c6294550cac89789a8998d6aea70d2f27c5fd5904fa8a8b8a095912f5149a93316a45cbb0ab1064295302a4671364bc388af0fa2744b8ba92f2c4d313519e6286790a10a5a84f97612f29c679b6a3810a6795358c4f9592e210a5d8a9a7a34cb69220db50c4d49988333c5596722e22c588bd2b50748423645c9aa5a13547c5a517071174294a915a314a2a0e236428b511f4acd09711a2c485aca3851d552d25dcb591711625ca989d2da515430aa95a9a8d31472ee4bca59952da33cb5a3620c4d4bb0a599e95a424fcbe95f2b2594a49415842ee41c5e97128a2145552f02f51f26e36d552fe8d883a2e2669ea4226a959652b2ab803a95a6791750c46d2f13a2f43893d28e3152127e5249b8d328a8582d51f11f50c99))
(br 154
(k 6 17 0xa39765b9a62ecd32bc19c6d9420ce27c308ba52c31d2517f13a2bc308e20b751c9314706293e284c72d52121647d072aa2b44c92b)
(br 66
(k 7 27 0x8d82ed2d23e2ac31d291425384f1261c4488d111a31421d470de2dcdb30656421d4b0db495070db33c52d370a8a0e9e892a7e4cc48c2aa69a2e584b893315a36ca891f4bc52c2c653458c5489b36cbf91741c5e8a8a8a15a91997123554a38a191f30a5d4b70b721c17a9b94329636ca889731455c3a9766386795e0c511b50cb793d1766395b1972a4ac9332964bc6d8af4945597b48424a25e8d9630715144889912e33c5a9a69590b)
(k 9 29 0x12f14305482aa54a4a26c8313e27521156162958ad2be5ba2e1a622e85a7e12e041a424fcb721656c958ab13e8b9752ca1d4628da22c488992925445a8bb0554928f65c41ecaa858a162d5213224a405f31ca90a925a6785e92218e5f8a513a0f65888b07b25c2fcb551c4b4ad1375249596f12b25ab38978a12ec4a49945c1d5751b68d81169095a2dc529652ea5444ca3e27ea58af266050c5497a5ecc48c52a257ca593d31d630f629c4685398e14e3f8a50b6284bb2fe524244931366d850d2133c484a98db4fc29a54c16d2f484af15f29259c57a8e0cf4853312e2ac5888d88b9471c4249610b15d4ac93d05da8a91831a961750e246cbd84551c284ab4842f45d85da5a2e85791b49448428a8b890a4aa38b3a5e24251d2912d2ec18e8b94a544a5841a16b185d8ab4fc31633d4712d544bda6604ba8a4bd471214cc5150b2964fc51d170714940f51b163594558bb2440d99365e9430a125ca890b19e54c49a425949e89d1764fcc534c2ba4bd2516252c1b6175194d35146055d27a0d4194bb07b0ce9281524d8bb12e42c5589324652cc395734cb698a2da8fa420929a63146d94b2b290a7eb885ac4091f2a23d84889625ca58bb11613a6d92527c03fa3648cbb18e494498cf1ec2e89715e4cc48827c2a4b88930972442d8831ec508af0db26c3157f12954433c3dac26397b2160ba69885a4a9084b43da4236d4727e29455891a965a8b3854832a5a6983094248c49490a521a6ba9331635948f89f13a126628a52dc2d499026c6d93729646c2d95326648cae89912133cb511b494b298e21ca48d11262f4528b12b507))))))
(br 172
(br 111
(k 9 32 0x21629c4b9372ac92a3e574a596f2b64fc2b44d8a710e4d4c6a4223e9795f28a2aa3b897a920d42d46911f58c3393326e51ccf0928771a28584bd255549f8aba6a2ccb394326e4cc9f12327a56c538a315225c4e89b11221c469632bc47cbb0ab19e69819e90a4a4f44d56714648c464b382bccf1a22ed2526a24ab28ad2c4a485d8c747c4942a8bb05b28c4d94927a21c908d331a5588fa8683855d0b0ab41c9194711472824490856a4a4bc579490ce204cf171514a382ad1f1a696892a6e242998419a2464918e51072ec85055a1621c5793711f15e928e516a524bf0429a628e0ee43a165c47289f29427c0d468a4a4ccc691f2420aa27d5509f5c44646896a1564181290e13e9a84509f51c4289095d10e22c258aeafa5a4af95b09f25ea58aba664fc47c9fa5a5445c54517141c47d47125151155191554d450ca390b0915c4b10a192f494558a72ce23e83841d254b49fac66785383b922164bf11f2950311f27a52c2c57513e0d44e9492ae57ca39852ca56c10e9aa4626c5785250b13e2b49a93d2be2bc4e8b149442d451234cc529370ce394b7)
(br 114
(k 8 24 0x302929411225c4a28b11424845ea4228440d2f2da4fcba95f2ba48ca59450b755ca093d14a36cb2a86544a493714607d2c2a08a91120c4428429810c52dc812d25c413351c4d94309a4288119d544c69852ea16ea289713a5b52107312509e2ac418a72144e96510225cba8db2442ac544a096e4845797e25a13e2ad2528248c8b9768c86d93314126e2dd2525e0c4494c72da2c2a28932922c29e89192f2664dd2d05953450cbd2e224a40c398851b648828cc516e50cb113314725e36c4989996e5ed250bd50cb68ab9760fa9696707d25aa0a4228507)
(br 90
(k 7 29 0x45c31c6792d0ba26c529350ab27ca28532c213e5249a851142204548910a34b52f2822425c4bf095a6e8c845a2e51d032a21368b92f13a24ca28c509626c528c728e819372a25048c92b26a27c5fa1613e24867a9a04b89698e3152114a144a08429a251c2a91913a9292b13e2fc7b1434fc3382164f88b29636d1f10a244408af2b413e4651f2ec22e528ab286464b08812a25049a8af17e4fc9992134c2b523)
(br 129
(k 9 29 0x18e20c699612325e85492111f2445388fa6e574485432325d4b095728c2451714322e624688d311a594b08c533c42a8629c4591f2ae57450d632da5ec9694927a45c698bf2824d48c8ea25e14e1126788d2b652c8c92236c998af26e28cb2a8a12245c9d1190b12745fca2a5a102b09410bd2d64586d91914c5793e22e22e18e6da3e2fc5889f2ec244a2a7e14348450d1f12e5d4b09451164fc57a8e14a244b28a1a8a4f4c49352aea881f44648b51c5397b14710e3d83da4a27ec583dad626c28cab26a23e10aa398a13e4b85493a16b14e2457f10a574db13f19e6984bd4b12f36c9b89b31c52cad97928250c9b92f13a688a38c71368b84846997a3144b94314a27c27cc723e11f484cf27e28a5842d8d10d152d2f0c736c25e1754110e2c4244b5a422424b4a5b025242c51f1a2928458a0a4a9eac623e26a9088525a10a9f8a30a625c5785d25e31c18a8f9832b692855a6612d31d1714524a29c4292214a274d308f9b6688578d11b65897612201c9523e95f136bc8a11765b42a45149f314515670a947c47d3f185176a184282ca4aa4890ad21454844d1450854b58d0972c44cca18c51d425a4b892aba614b39b53665b4a18488a923e284b39b530a584b69431c53d1751525146896d27aa38c292d5443145d52d24a8cae28389795111947c9f92d0f633d2b0968a70b89222143191717133cc714a60417cbf0a5274958b14942fd410a3344a3833c9134c2fd351355450b)
(k 9 23 0x968a123e66c5156b29636c568c5a6a25a51425a33c4e95a112488c506327c3b89349450858c8b2a24fc9a9450de2845354725e29ca342c25e16eb59a52245798d2da28ca88752964fcba88b98a5e851c5696d1422749f92d0b727d1726a9b8b5a6628613a4f897119574419512da2a25b89293729650c419191462dcada8a09a628a5a6a12224a429b606524ab89670fa2842a84d13a10ac68451713149a8af2a416e8594314333cc68c093a11434e4890a112135191251060babc97a28aa885498a17a5185343f0cf55cdb0910aeaeaa18ea0b247c5e9672a256ac68384290b18a6f4598970bd1b647c8914225a5184496e5b44f935042a2e244498bd0ce20c628a12a447c4d15eaa8c28c52aa25ea390b25a4d52302ac4b4cf30222e538a349442d4b2c22045090a2bc9a95127e4845f833c9b8af2be4cd2d12b2665f8870f642cb5ad25742fd6329224ac08a3a7e124535551628b96108ba5a152858732ee2bd2f10b4d419e5491717a4d49993724616457a425b895a8610a33c92812c7d07d16c28c851165ac4d94b27a10a509061672142ea4e8428a54b5470e63a84590b27a54421c4948514b2bd471641528c896a2e484929750a5674588a15c41ec4b48562c1bc3985e8ab13a2c82aca31f41362e8a34cc4853f0af06f25cb104ea8a50922048a42ba8b12be4dcb69492a245c5293d0ab514b292350c19e5489d27e6293541cd30911524fc48c9f0c729c929410ba2b50710e25ca994726620e27d2f0de45c95a420a65783594a13a588bf09f28cbb)))))
(br 131
(br 114
(k 7 21 0x45b161c52310351cc508b1bc3145b2924fc4985ea8605eb0252ca894916cb70c536c51d3d1434b436d2f12525a5d80ce16eb798a3123e8bb4944896d2a254c21c314bd48448d2d17150d790c52422444c95613231ca992159c22c9709b16e50855cc71192f45090312e24c5d92126637d1b)
(k 9 30 0x22e4fd6303e9125e8350b24d42dc194b129662c5581f4892f49a84494a0faad84482e9060da3982a8cf24420ca9171296c593509119e32a4228e2ce8baca2ca1a845d2d0aa4d417547284d30a3859c509062445592d19e909352ea698a3a6e2429e834d2d5c451d4b1b6bd890848a8e918b889089734c8b9651a24654317f29a0fcc08299522866782a97a2849a92927c33c33c4f86789f2b62e88b15e5bd6b3021a46727e4a4428a68d35741f53512e1142bd47156908511a228c4c8a52d431c5784bcab14a57c3f8db4b425ca588d27c2ad3f1465d85e89f16a19e578a30b236c36c9d14728431c8d10a2ac5b83890e2c4c51211630a70f610e4944ea922844697618e9686f19e122499b6121244bd16e2ce33caf0bb091484d30b70af59c5957937616e688a5165132a585399e0a59a628cb393f19cc50d32d4b185f1b6a3827e9291714e2dc628cf34cb18db2c419e18aaf9b617b51caf9a610a5e9710b559c2ed435d51b17124651cb38b718e1ec4f47f15633c4a52f12d52c31cb502e2bd923112bc8b518a698d14944fa6600f63e97a9089b1163445a8972bea389915624210696a2e0b14653f0579a69b98b18a4cc4848ba7a2d636c4d93d15221caf8d149459c25a165470f657c3f97a2c43452f02dace4bccf1560cf049a428d95e1ecaf91709925c5388b156b589091936c9114716a16a9693f25e1cc998c528410e4bcd3294284998b51464bc90a6a22e314a89410a307d2a451d170b29086296a0b545ca107d2429a83e92f17a2849127c13eb1a8625e1254f55f0a228c558871b656ca897b14155c36d432ca4cc45d190c52429a86da3623636c8ba8e5da062ce0678962a96926e5893d0d34a4d78a533a54c9a9752e22965d57912350c34ca31c12848589ea4a0a31424f95331cdf))
(br 111
(k 7 23 0x15728e1f5231ca58ca49552e22845294d2a627c978c71a6604c39572ca5f42c452a5a9594b15725a20cb9a460bf0e25a4a49294ac52a4a17e4889b15650c4f8a892331d0b0b713e6881622e87d2ce4fc9e96b2ca5849695142c5b86733c2845992933a5e46797f1a2525351234cc51c8189f4dc48cbb)
(br 114
(k 7 21 0x8c85b8a317a524c527a544494711194a4508a8a421462dd4325a36d2316622e5b824c7f46caa943061244a493d2e254450892a42296968399466389597e23624a8b88b13621c559372922645092e1565d845d2514746d0305b98e978a18b72ca4ac5f8971764b54d)
(br 129
(k 8 29 0x48537137574b58d113745ca093f19e4cc58d1913220c9e85f82d426c911124c8ba52c578b9a4224212c8d16b2c42bc870af2ac162678f61222749f012d6b14e979460c22c5370b598e29c5a93f2c22244e89711a4dc689410f62c45581b93e1c82649f1a26d8469762b64fc5794b14621c9ba362164bc28c832941c42c40d32168ba5e5ec5fae21549106748433ca915e1068c89b94b1b622e5fa3613252c97a820af4bca313e49a4a2d642c19f4845fa4a72c8d8a53120995053527a3452f0ab1ed2b09095e2c48c92d1a217c5aa6e29409931caf36c5d95b1064ad1b12e55c58c3399e26e19e574698db484bd957554264638af10a294968d121cb7852d1957c4ad3f0bd27c8593327a45d47)
(k 9 34 0x548d61ed213162448318a9294315613c2f29088333c1229082444dc854851b24616312ebc96e294c71215bcb2892a922424383d97e04f1ecb113759c5553d183264485290b29a68ca2e52c12925a52d1b2f419e8d89b25a5b8d10a09191665ac378bf4844852d3068b85e8cf55419d7b16f2be9b853ace294ba8539b65cc5088c8b75942c8dea7a106484aa8872ce5849b89b0c713f4949b9752ee52c4b4cf46c918428bf244d30852962366d96a0b32aaab88c94b34c9a93717a2d4509324bd4705bcb759c3997728e50c4b492899282244bf16a1775054b2ea2ea9f92311b48497a5617e2ae418930b729c528d12d61cc3f8b52565184b8a317e2349f8db0539470971524fd172dcaf96f24652c2564f4b74bc4bc9108531c2be92a6e69867a861a65a8990b515f0bf31cba8db4944dccf2c615733d212524d459c9ba3226ea18a39554fc29d2f16e8da1609296e85841a2e1345089127c1fcb189f2be45c97a6622e5242d87f1b6214a69732ca4d49e9432de10a9f82c4a0953246929434b44f93325e284559760224268bf2a25ea364d4468418a6a42544b7252242968a716a264599871a21b69993d51c2a4cf016ea38bf59c0d59d1663151b2662c451ccf2ea54c9e92115658cd313e2ecaf)))))))))
(br 87
(br 152
(br 129
(br 143
(k 9 33 0x13310a549350d24dc588a51321d4ae8e532c08cb517615a5f8d10265514ac688de2568c84dcb50db2a4528e52442b45491921c2b433d3513c544bd0b10cb33c908c71352a4a88e51762fc5286717a21d6d08d1222f436c9923c244689260678992a4ae90a266528d10ea3945aa721464cc51caa8a127cae9352a623cc505aa9a19e5484f9465b420d5313921c344772324d4ab0bb8c508c2a462a6e18a638e517613e2ac3e8991ca4886d89e9282acb599615532c4987d0e220c12e6596a2a49289d0972accf16b4d44d52b0cf26459854cab1322d49597e28e5285589e6f84dc92ae22ec574b5aaa4e45e94f12e58c418c1a568d8658c729a4e44c89115536c1f44c8df5444d4ab15526a9589a96729253ca98a110651c9e8a311e27c6d9732c41fcaa9a21a25d8b98a396a6786796d2ba2ec1f57315d4dc4c98312238833c4f922284c1871214294aaa9619e1555f4ac86b24c5599b2a612254c63162534689472f414aa7890a6a14a4294b26e46813d351a236ca58bb17a31d250c70a114d2c4b513a2ec9298a10a4d44d4df176314244a894a49437c588c52a24d5212da54832cdb3952f0e511b2d44ad351351c46894724a4cc968a38e52a541)
(br 140
(k 7 27 0x5a8ea6794b4fc548d11465f49588d17a23c4accb10a4f46295310e2946d96509f92b5051b26a534266514cb27626c4c82d4df1964f93d26e16ab289d1522144693511e2cc628db14a2f44ec9351c17146c628bd4dc5293b31c5d8e5)
(br 150
(k 6 19 0x14727628e6f8658ea5147289daca266a993902a58953c6997b2b2928bf05192651c6fa6e294a78d32ca1d4419391962ecb887714666cc18bf46c870cb23637d2b0df2aca093f)
(k 9 34 0x33d5132c314538cf1b62ac5d9730b5624bc94d0d218c388a14bc5149113719ea7853862a5e31ca914f18a4d8aa85ea5e568978b50c62445d8871b62345394f1362a499b2e16f07924caa98334a1bc6da5e4cc51a4a1515545196f35e4f4ca8ab29612b534a7a665757b09ba8a574b39390b55d42d52b0b5534548628e22b49e95b116b689285516a4ac439a619636c5593d29a5d445855a4a2d46297e10e24c2f29299133652c9c93734a554ae84998960ca39514bc9993d12f53451cd354c26e2d4c724a3145889b2b62ac5f8978e222c4bc4bc8729a25c458b519e658978c734c5da6a0a924c21d250872ac5688b14b1264945d8bf3062444b8ab10e6d91e0c5494998a71252b4808a7aba5eca892b17634c9c94726a5d49ea7619e51c4995327a19e55855a664dc9d9be1a611e5ec9b8ad146a088516d534c481a69fa769c84996a2da908a78fe0ba26e4998a17a4d833c5185f98f2de9b8bb2429d8baaf22c44ecd111626e538c52ce515510b50ad485350870961ac5d84897e23c658d10bd1e42f4ca90e5bc3e88325665c6549d11e2cca5087704d30912c4294a30ee145145544a51c418e69989163554cf0a50a52022f54f19e2643e91a0de9085145d14f29429cbc88324c5895211a28c4387d5b40fea89b628a404e08ad146a084e46799f146484545012daaa8a8863afa32c5f94b2e6504bc90126ea28809b610a5688a0854e42ba69a8a28a6884eb2a14aba89c8da2f290853952d284c8a28d1214a096d2e64d86894f17916f5448512236d4d0438d118e5843489c8f2684d2901554c78db29a1a2c496d142202588710c726c2f467aea2a23443896d2de60c4e88f1461dca51525045508d1d40c22d6c69a65e43b89d0cf264518752c64ac808db15a5a8aa8aa95a162908c1a562ecbca6a12662a5e37d1b))))
(br 98
(k 5 11 0x2423ea362aa4788c9464e45a808346cc71e4b71393644ccb126e19672925)
(br 146
(k 5 26 0x968a3a5e28eb991b48c979972fca593b11a36c51899162364b193327e868cf15a5547293724247c43539)
(br 141
(k 9 34 0x31c6f2ea174ab8a916324cb2897a561765b8499b60c75752f4bd5f1164cc519b716a574d799b2fa694398972962c54527610a5da0208534a4a4b293310e534c7176aa8af94516a2b4aa8a948c20263b0229a17d27e2645e96d34cda9712be514bdaba2e6b58afa9628a6d85250d29a9d85994d554919652669c8498549b62742e8b10a28cb404c48698c75e46782950d1012ed3910173c94a5e3129f8a28b510a13c2e87914a21cb39915ed4f0a79232d6808a30872ecbc93312f4ec31c6798112e28c5e8a9514689652ba2c49494d54417a9789798e53cbc848a46594a882652f0ea594a28ad2ba8088095218e48c7112f2c404e86b4bc2a9390ee63a0222c378ad1261c4438b111a2d4db2fc0baab655c6d963244b793b25214a5d9514bc2a897a561a6679810ea594a2a3202a5514046793b2f21d42dd6d29a2b4588d30d35752f48436c58a5a0b70aa67c4394f2464cc598549ad054a8ab29230f2638b514a2465f94b242809631492722c44e9791a5514b695d4bc3064bd455042653b1a22aa0c709b16621cbd2662d446a022846890a202378710ba0aaabea289d1a25b4ae94a66c33ca5ac62cab8851a5a14a28c979334e425a8ca762c4284db24414a6394532c26c750a32424b45295a9b81225f55d12658cab96b12e59d7127e5dccd8a096e4ec9585da9a8f8a0853ca6aaa16ec99510fa4e4544a729616e1f4a904e9325356d34a0fa2cca794b0ee4fcca9450da1245089d15a5aa5e0de26c75068a5e20252ca68832725a85d11a25e3a88b14e25e5f54f26686868c3196a5e4998a91062445d9620a58a50e24350115a4e4d296d1a620253a5e2fc4587521c9482d65452f34a65446a024845f87116234cbd94515a91848d0129ab292d23e6c85d452cd91452ecaea5e31c9193b16f33cc09212a247c9b8ad2aa9a8df)
(k 9 44 0x2d49987d2f61dca59472ce28295863394b088b14e1bc394871a625ea78930f24b44e8b312f3644bc999191221d4c71474342321e4d337c25e868791525d8294a086f8fa2343888b29e1e4a58cb2aa59c5394716a19c96a4631c909012fc37c8c8b325e36450865a02196969290df4ac484b527c5749994715553c5f90d25a6d86f8bb2be58c9994716e54c6c8d3252434b105da5e4aca39352ca294aa8c72964b4d108ca5e5e855c9a8cb4648692f4ec6793f0e50cf28e6f8bf05f9ca5285b93e13e5d8bab1236c2466f8ae96a4ac37d9525a4d4b10ba9be2ec969a25945ea3e0529712764cc9e88537c5a94723e26c6d96548c5e8c719652c9f96112f18ea29632aa4049905f8e519e29c689452c22f469a3223e6390128c484a39352c22c2a28d905499637ce51195f439565171624969554dc17112b2ae504ae9ab48cb18a313333c968bb26e51cdf04f9be9e9ad1522345e97d464529350cb31caa9452ca2aa6cad60b592d2422589f0fa284e88679326f9532b652cb293529e4dcaa9452662de80a9a2664bcad10129e0eaaa92d27e4ac678d11be59539)))))
(br 157
(br 129
(br 140
(k 9 36 0x8381ac63a965644197527e2745b4b114e344122688a72022ac9f8a92942c47512abc921092901122345792b24849b8c72d4296a394d2cc14a6389f2026bcaf88728e5d4908ab27e4288386041a2a39894b4538b10aa50451c8097116a9985646b14a29c96858b221652541c28cc712abc8515074f490858a362cca897a18f1ad2d0688d6558a9282604a297507e5441accf09f31c2246895b18e33ca89411644049d07d66c33d1b0b125d0712561c908870b5a9a296a2935242bb96f2be20c59b160678d12c229a5ea0e57d452b22ac10e2c46789741cb68752be4fc5988396a62433a5a4f4ba849a6e29ca092159c10e4fc9b9211068d9a61a221c548a396a4f44c9410d7a96594baa3629c4b98724a5bc9a97f1a64842b8b32be478838b511e6281265188f16ab8961167404548770ce31caf86311b21cbf16527e95843859ccf24421d2b16719c33c3593e2be59892952126479be095344344872ec244a39211414dc0e4b51621d44049b94662c5049f1a22ecdb)
(k 9 40 0x13d5a46395911e839590e65bca799130e214538c719e164468b49661f45a8970de0bd15283af64fc5d85a5070890f23896f1074bc3b8830bd1bc9f84991e25cc517e2d269a4a29aa388394b28e4ad3514736c4ad9b29225e2ec5fa020c517b107314378a31665ea4a2f2b68a2aa215a5f85f9b64d46984f9be51c80a6e19118924cae88d0ea6845a8bb2d64897518a1bc9aaaa57c5444dc92a5e4fc728b52f62a4af8d31551a66f86792e5748093350428c17a242499522745e4cf1662d4378db146505251a62ce6f9472024acaf89b97e2425d9354b4504c48c52942c4d1038b122ac4f94116a2346886f19e4d49909312e2ba3444d85f8992aa2150116217e908b524a166698a118a9b8a094f2f628caf8a116663c43839096174b199b0ee34c6296f25e6784c8aa94d1763152f24abb84052f132b389f8a2a5e59caf92d5ac50467a921214dc4ca6a16a34d470871210992b46994509b2445c4a510a344a092f0a312617d2d0a8aee59cbd4dca488331c2146992515a594a49a72ce2fca29470915445557b2da4d4518c513631d391670a74bc8f0a912514e1f4a085e936254519265449a8b507531426c6f12e3445445492518a4d4c199b16225aa398f33c5da0e37d1b))
(br 131
(br 114
(k 7 23 0x4b46f88312a2b5232722344e96116265cc492f16a0632f42349f0de21c4e8b51625052514223e9a848aa217a504b689527a5444693530a16c508a31365641c4b10a1214c508d26a0b68f94a24a314a097626a494cb1250a92f4ab)
(br 85
(k 6 19 0x9286d2d61a28c8a91262944e5350752d45d89995514221c9a93e24a968488cb2ba55cc788f16a285230a14a4df0464cb09f48c498a524a6f8872ae1dc478832022ed3d25e52c628bd)
(k 9 35 0xb6865b121dc26454976346929692ba53d1b07613cb18a327a28a3645092927a53c5898a0d9132548cb16223567063564871411324d814e5d9451468d93d09e4a55106ca3651ca88a724aab85492d27a5649295118a29d8f12d4bc2955311b24a6ac918de11a2a28d98e4d42ec6dc870fa5ac519671328c81bd2361c5b452c24a6c95228c4a88d98a2149e862a465e86294a404315511672c4625530b161c29c8d26a47c8c92607d31421a62a4a5444d9230a8a1a32a919c127a5a451a5a24a4c8bb11a4f831c9a91928e40456a36254659590ee0e25d95325e2f44389f3444b48c93514663c4d53915a6782646391b26e2ed2313a23c428a30ba28a030a4a0d4d90aa31cb49012f43c95327a2144a952544364a512d0e26582f4a39591769c93d2a22c4c511b3444691919e4d57b11b18a4645192f09e1dc5289f26a5a82465889d15a5045389908a31ca982a52505b0712964f4c78c715a1e49b13a5445da46bd84f9a217a5a82b49f294979b21a53649283086ca465e8abaa22d45898a0c69a85da3233d3314b08d8bd1a261cae897296499b25ac999591764bc139564b584b11a6ca3e40424d2d2f61392965ac529b22f6968b534a235250a34d48ca7e11909f0de29caba462244885d90e0ec21d1f2c446891a7a2942d9292a626c0f22544692d26a6dcd796d3060f2ab98714e9187d10e4a48c82249f13312326e928a512a4892914e26c39887232588bd98712e8f9960cb21d671232d423e588870e64cc26c358de1e44a96b3362e28c9672520d6a388f9834d425a92a6e67826a05333cb8ab2aa98b10e4f5250b559c9488f01bcc389e4a44e99e4fc25a3e15a468a10cb36421ca528c06621c918971524f52523e19e4f84fa3216c4d8631b229493048a7223e9993714a4d46c923264df)))
(br 103
(k 7 32 0xb38a8a8e6f8990df28c5492f2661cc8694118a4d4a5a3231c60c9918e21ca084ca02a58b0aba2f2a48a68c7484358a118a14b6053514736caa97510128e86863a5e53c4d51f1011cc4b8df46c1014349492118a8d8df2142aa3a90158c13225a4898f21a09146454ae258c8f94f46c6f8db27a56497a4a236236a38b318a4d49492525a514ba86998e23e9793324254cc39672ae36caca722662d4cb15a27c4192b)
(k 9 39 0x4fc5a8952ea358df2aca996728227d1f2c255c6986fa561be59837d1f264a586594728a90859cdf2ec37ca31b62945e8c521a8c88c98e2329a817137c37d5727e8c8610df2a4a09810b5634418bb25621c6d94b48d251232fc37d2f2aa574a784aa5a25a6c8e5091a424cc9790d4044bcad11916737ca098f0975ac539790df4f4b095b2925545ad2b26a494a78ad302574ab92d266404a2a9a17f16a28c9283449aa3e5754711f24a4c96b2824cc5289336447d2b29e4bcb49530ee29cab89b10a2b4968e51be4853901f4df4646892d18e9b86981c421d3934c688bd31e2a4b195f16a26c62852d5714a808439069784345495d252978b51224c8404c7a5e0d34bd67196314670ee0244a72021ac47895136284548c532c68a5e53cbb12e0994bd370a6a5e126968c52ca5144bd372c68c89ca6a0a74bc9989736c1768c94f14b36cae85e8b89912965d9011a226c8ca1a1f44983196a3144c9372140a2a7e28c932aa4b4ae93915213c3b8b334c868bb37e68ca78cb51c25ea695a1194fc6589915a36c5da4a2524e49094525a4943e86c8d343435886a6a1cc628a906b2f43889f8ce21a48496925152314af8b328ea795705da024645487315c574871b623d2313709bae24a4969412ae6fcaf92552c378b1b024ccb5935246694ae87529e296aa9390b884c892951294112bc96a6dd190de554999492d653c2655d09b4e4912c21321324686d90a5549b8cb1571b61acae96a28c6c8c519c296b88691d4232499a208d36ca10914841650de8c8bf494538b0a721d4a896b2ba53cbd048430926929332ba53c4348720d470db0aaaba4cc5e55f2c636ca5136694294a918a2828c886b1e0de418a6aa225a9b8bca424a4b5a5e2b4c714f0db2d4aa9292721d49996b0db5745c525142122688574612722a4ba96916a5549492526a529211412ecbb85e9b21765889714d4dc2824650d12e4dc498b51bc56a3e37d1b))))
(br 167
(br 131
(br 145
(k 9 26 0x31e18f4cc5ad934ccc488533e5c4a3981133282b7ace26663896bae61c5b4c4a9610eab9a61b2468a385e97118c5b8c51065b54506992a5a8589162ae4f829499ace22c4c8b10b72b44a49f19d5044f4c72ea2d4b88c51292344053521a51c5bd4554416d68c378ad13e4a42a5b31562dd2d26abf8808b76ac2962d49f2664049987d16a2749f12224c3a98e2f41264d9a60d915234c9b1cc40499b0227a1a64696218e2d4ad28e09b2dd6f16d28a1d44894712a21cc493526655c31cd331e3145b0b8a9621c21cc530213e549470c25bc478bd22c18c18d5d2ac32cb783194712269afe2e24f44690a0ea2dc5e96d26a2ac319672ed21058831976d18c51a228a4b4699252666dc278852ba4dcbd25208d544d905d492945196294d31222b422cbb13c23b1e0c64c8689261a63446f0bd24ad58b716a0ad17a4cc2454525a6252131c4cc9689990d234a5ace8d86989a85eade9088710664c6258754c66c2c4d107d12a29421ca113517f26a3e9452c44cccaaaa0c68f9960f221d3d0b109f32c5291f04e55c9098f0bb364d3ad610e02889132ca0916234b584b27c9998f11e1cd8b0bb0a522d5b06316c22c52aa616223852827976698b5126264df)
(br 141
(k 8 25 0x544c998b2fa4ccc485a4635ec34da321a5d49293700c2968b534d0112e4949b83b5ac25280aca0b15ad8f063504b18ad04195133e66c508791845889f9a2242c49332ca5d84f05aa522149281cad6624a698e29a17b5a48717a18a2ba5b86f155234258a09555142b4914842dc3781f096235910bd0bd18ca88629965b45d44b5fc2ec1dad60bd196698df176eb89b91624217a3443eb1e31493018d6934cb18484d32a22349318a0d324d3712e8189c92d2944a49909c99f06595134ca490d11a37c5db26344b88755a4628314d3076122b68a506132c6f8bb30ab48a29b2294628b52ca47c869a12f2584a49211325bb3672c12a574d313647c8199318a484a89262aac5869a665ad6751c484282554d306f484b599f18a495032521550671321f49981706c3a89134c1596b33e11c659735ec4d8508b602643f8910cc3b16e5cc62af65a8a3a6e22c6f84e52929a6399e16d33d4b)
(br 144
(br 103
(k 7 29 0xa5a6a2449b8b72a227c6398f08a1a4a294d25254cac8698b65045696d16b1bc16ca70c714b16c8f837a064cc4296a16a314c195914ed98538c7a66bd8418330d3142ad89f12662ccda8e13552ca09370de21c5a95311f32cbd94722c31c184b715a29c4a8b10de51c9b15311a21c12cad1265ac4f88b20656c5a9be2660551bc2252508a5044589c8e2818b711f27c5a9012ba4dcab)
(k 9 34 0x1621b23789c8a5a5e122314174a12662144a84f0f25044392510e52d2f0961849c97130e5a44d53727a26a8f8a3a6612f5cc9e94d30e5a55312f494629628192908509f5544a9be3941bc4684fa5e52cd916d2b4cb033936498378ea4fc37c4788099627ca58750d25a85b4126339a65ac4784f9523363096f3162d6a589794718c34d3f2664d8851035ec8f8872f416f56c8f0a9936978e529625e52d5513f18434c6318a4cc5b04f98a4fcb68ad2665445a8b5a0628e728df11e32ca591628e1845396d2a266c6f88b14747c9986292e4d427cb12d652c9f9761224bc4989ca6a1224794b0a94045545a8751262745acbd1421c4a88c512f2da9c89caf60b5404aa88b52c4bcac8d323c23d3340c1734bc6f1514cc4693d0cb17c4388b27c4d42588198a25c8f93f2ec1bc8509baa64bce52ac2aa17f1749f13a28427cc52e62aa6983307623c428ad0c51bc258468c19969a86289b9522745695954456ca58b69788b31c20ca582ba52d6360cc49352a2698bd1565bc9e820cd31769997b1636bc5ed370bb0634cd471630c1a7e1f4d327a1a699841a8e23c9b96f17aa9834ca11764cc948b517a2ac42af22968f818ccb27c2245093617734cb5a02030a8e30a2d5390766989b30e28ebc9372962d64f93d17912c5584a9332ec34c43a02ad83c88d1122a44294b2b454cc503694230634ca915a504b689d2b608932cb513605d534ad89b31c52c8089f01a89e2b49b2d647cbd0890c224a2297624a2ec308872724f4a69552822b29f9470bbb36999533142ba3145d8a217694aa26c8504a11361b2ad8ab1764cc314b1394b7))
(k 9 32 0x26a979632f62c4b28ca9424cca888b3021692a224c72ac652c624a38e516a1bc3a94d2b29688b1715ec46897897b369e96508b4345c5331335dc1ca5b88b5ac5acc18d111651d3547c1d49b0b112a59cc396f2c64f43f93325e27c4595712226c40cb98b108e34cad9be31ca599e1474d55318926aa28c595525a345392ba4f4c689333cd58a52fe5c44399b09ca3ea59452b62065d8b71ca22cc78972d654cab1391be39456854a065ac6293d0ad2969a8970e52dc6c9535048089984997d1762dc99936272d598b10e544bd94723e2b66388b1964d458d3d2ae136678a99be25e55897ad65152926e16222c37ccf21a1ca9a95523e1168184da6619e28e9a8d30cf56c4c8c532c55c4d5336ac54cab09a99e4f8bb0ab2a6364b71375ac28e5895717a2aa4893d2ee31c628710688b712ea38030364d4999761624d899ac225a458c18df27c54cab1575ac54d035ec56c9a92d21a3148f98b0b6394558adaba978999411caa58c18df16e5bc9e98d12f394b884b52f58c52d4926a34427a4d4cf4e49489c8df54c39561097a7aa28b58645531cabda8e0b15ccdc9872d2514628d12c2574478ab29640cc592f56d894941a71a64d45b9331569296d54c2c50d1252d6c78a992a59ca58bb13e14d4952d2a237d3f))))
(br 158
(k 8 33 0xc68f861d2f36c4589294d60c60c9331e36e4855307295129a4cc9093547c4f97623e558639511564cccf0ce30e29aaf92e2424b49995118a22c9a963176d3897ace29ca397f1ab1524cc4bd510bd394bd89798a29c5ed4715f494699534e42cd370aa99e62cdf1362665355b2965b4968a551c3f89129a20cd78470ce23c47cc712f2fc598c51a24945e95b0b3a5e5d82b9be14718a2f4d396718e20d1f24c4954b12127222c6895f17633ce394d36e69c528bd26a52c9295634c53ad62962b255a7e818b728a4a431d23)
(br 129
(br 143
(k 9 29 0x14d0a9544ae94b15a51c999892f61d45a85656708db0a2a54716a2a25059511b0db5a45696515f534a09471a26385aca3aa22a4610a925c57c8d95125eeb8a895f15a1d45a8c75b436ce515f2ba2bea6aa610a0ce6599e9689916309765c5ad47116264958e51762fc4bcb98ab17e5dca98bb1ca2ea9096f27ea08b14d413e658852561969994913a1968d93f1ca62819ea398a2ac4f8a51b621c4c82a4871fc5a45555f75c56456497952315ab15501424a996a698a5746886314a2fc588871262649705889130ab489d1a22d52d1ab08b2a4688b52b415a548c531c25eaa8aa8c525a678c715d564ebaa2484cf0ce4aceb8932d6294ac8c51561162d4bb92e69cb989909667c979330fe15a638bb17e23d3518326672a7204297a2c42f497a569086298d5344e8c707923ca58ba8cb2361d45e94b2d22b5410852444d5331ca5242749927e4682c48724254c6282f52131c8d85887125c1525a55f0a931c9789089d4d45a43f9214b425cb51caa085483f8a91ca156a990e33c90893236488484c72f6684629772aa564c09711ca4e44b8a9a7e4d5891a2928ac88326a5dc4584cc3199e2fc9708354c22d6b2e624cdf)
(k 9 35 0x15554422ca933c3a9a726a36c36c0fe639832ce2c45cca719e6594b4bc4bcb50c726c5985554730e628318b6951155314bd92d26a56c6bd8327225ccb0ea2cd3708924c5ccbb09ba5e6986d91e2822543e95932a26c4587518a2d4a297a2ce13210a4049931cb492d5544e4ad12d59c504a129a10abc83452d2cc4dcb509b97ab684297615d2949699605ead2554a0aa25b45a8bb19675cd1a8e2beb584e4995244e4d31014ac5148d18a10a0854dd514841964d8a52a24b45489318a5743396297834d4d2ca1f4a08908a74ac2549725e31cb9842a9614b21446a9209528e4bd3911a594ae9322c44b4809966786585298e4785687109091a294cb0ad24c4e4b393712e2345093225e08e3191e2023985391619e5884e4a0a02a48a89a22d45d9b68d831ccb54c5542024680a532c49aa29b8a729236c4784c8b39962c50146c5a8478992a423cd330697847a6a54c6297e0a6aaa4d43a88f2f259cd19731364bd472b65dcac89317e54cb58cf37c1429b8bb17a314699b32f6624958cf2ea2d4c194126a5349c96b2a625c458932ee558c489992b1833152f1b629a8d846cdb23c23cab1215ec25e908ab18e25cb296f34c484a08992ca2aca69532f64d56b0cf57d2512b0cf4953f))
(br 134
(k 9 34 0x5d8b705f8b712f2ec9485d9a29189593214ab397b1266f88b1362665589695752c1a26fa723144bcc704f04396e2651f2c60b752cbf95b25a2e897aa625e95855d1f2544cd4d28a11ea38931254fc544bf12f16e6f9b20991392dca29b22d447d4718a588db03369c8bf14e184c72e236c4c93324675c9286dafe26c5aa8e504628d10db52c698952562c4524d994715f1a6a6941296366698d10ea404a39cb12ab4a7210edb863b46312c792b1472cc34c5b945152968d9bae12256d970529a65a8528bd2c6404958755b45243a8bd14a4ac489012340d12dc69ad21845a9d711a155625710a52cccb92b24c5e4b104d8d34e4a584698e2cc2f4a936457c5e96d292404968d114e4ac6c859b2e152a382f44c98e498b10bd2d57f10129a5d4a58d92c2274a49451552d457d710a92c468868ac60c65152b063922aeb2a2be2148089c96e24cdb08713224cbf1413152f052a5e36c3444384d97a2945dd2512a5b8539523144b55111f2fcbb0aa9412ee59c5d8b748d3f1be8d84e416a56c8fa72314a3a5e4cc34ca38ea1bc928970b325416e25c3c95125a63d754ad1b2a637c46d3f0a92c4c19672b22accf)
(br 143
(k 0 0 0x0)
(br 146
(k 0 0 0x0)
(br 98
(k 0 0 0x0)
(br 89
(k 0 0 0x0)
(br 169
(k 0 0 0x0)
(br 149
(k 6 17 0x1412528d97d2ae61ca593717aa294127e808b499e214c38c2abe236d78b526ea69230a39234052d2920b726e80aca4d4ce955)
(k 9 32 0x27e5d42dc2742ed4112221c2155714e2d25b89312a2c45914216ed585b91ab38470bd16e5480d4850b75143086f1261d47d0c498ea58a695a9788b2f605452131d5528a9fa360cf46cd32b209f91b485232822ac4b96a01f4a08d12dc3aa5e2b4b28b52de8d94b2b2254559b20c74bc9900de2dc5290a08e5e8d10a52b51b0a51642365b99634cc716216e4a8368852ec4fc678973022942496a14b2ce4bd450ea2f4468b11a2254990d32fd290ad98e514388b117e5444a92316a5acb08aaa5e12631d7b11b36431cad30e1524c8638bf246c98af9891a622c678992a22b45a95912a152979872f64283192e236b7897a821b246a8e06c95546c55a4252cbd95f12a60c58959282155242e49b713e36c5a8ab296978a59a21792f64fcb295f2828d9a62fc4c9294dc2dce50c70cb52c9b8d314b56ca396319e5353502dd2f14a1525e8b534657428e5b8ad14e5dcae9a31b64389524222cbd98127e12f31d3716216a0ea4994735e6046992112a2c45249696b1265557b07536c568cb1166786597e1af33c5fbae25e5aca28b512e4dca39490bd12a2c45f9410e22b52d5fc18521cb72d6264458bf2964849f9b22ee36c97b560591bc544db2825fc5e8971a222cbb46c9aa7214714a1d43f88505557c4d8d317a2dc2dd671471e4d59951512be21d2331c294b512a564588bb05892316e18e4289913936413c7304e25a3182a8bd246364658b117e264a946cc1846cc756c4e4b530e9781514bd1b32e5ec569452be3643a98e2d44d8972ca2345d8d32baa5836cc74d4728ab23c48c968969812ba63c9b8d957cb89572b25346588d2f62642be4bc46a36948d316717129a2d4ae8a6a5a28ebc8990bb26eaf8ae91a25ea28af9471a694a362a2c5863a7226ebd8e52dc5449f1232ac48d354cd01)))))))))))
(br 131
(br 145
(k 9 35 0x5b4282b88c4b2a5acbb9572ca24d4b46c5d57b2a22f6ac83fade17ac78c70bd46446d351652ea9c9371954bca9848a7a09117b1144a97a4f4588419162746286294116e5da4218e2ca5e9321763189126e1763b91b0b632c538c707e26c2f44b02f5392365244caca4344492a236122428de17a3444f09c8de5898f34c10a6991a16e4e834cbb0de31d95058a36548b898a25aa88830bb4649aa6618a4f82c82dc9c8590f25e8a5282284c521a3469685299524441821cbb19c0925e9360d32f4a91610694631a2d19a65544189118e22c3789346c4949c8a218e2449908b15524a6053907f4b4434d12660952f59d12146c52c995ec485510a52425ac1f53916e34486925132c49b202c96e12c4586c86734c485192f44f89792113e25e9295118a24a9984c92a18e96935091654510339a646c4788326a22c628cb2c4b50a995d36a2c41ac344548c6234914cc5d8871394842d58931e558ab8c72e24f4364b528e4b4c089508527a5d9511b150446cb10bb272698d1132464a49252669482c4318a50b121ccb087162688554b11445c4228b13644949e86210e9a86ca5224c4c9be0e2504a895d25a4649a85a9351424949912526a9c8b89761324845095617a2644792237ce5)
(br 141
(k 9 29 0x5d9254fc378852ba29a2d4ae9712425556714658c4b81796333a9993914d24a4b57529666c5353526e0c61a65e88690e284296499222e2dc90112514e63c6f9761763b82143097a908b28b52724343e8a11bc34c3648728c4949b97b12e34cb295d14a4d49f9792d64cc818b53142c4909960d117a498630931849f9b918a5ecb2877176288494872064d49904997a9485a92917a21c24d030874e45fc4c9293025949aad63146f8bb266b382f45d91218c658851522745082248720c534910bd0c4244470ba4344dca51252648091a1765b47712a25c428a926a4843e92520cdf85e83ba5a674484d9196308b3a9a59420cb52ba12d26a2749095d1dc1dcb5282494df87d15224cd30b8a724cc9a92d2cab4869af61332ec4f0a321c2d49993724a17612c7763c0d159cbb126624929392d29484187723434c3e85a4836bcb28a34fc4c8a68b11322d4b29412724dc34d21404b751c594a68968b0a82494c788b0d31bc2a45b125314868d151c1a6a3a021bf1a6a0a722aa68d3304ca065349c8c516e63c459352665a848a6e2965dc9089a90d122495390914dc4e55531c6f8699014a4cf)
(br 140
(k 8 31 0x167282809650f2634bf8bd5ad330d34b44882ec2ec5b9a632c2e8795ad5910127c34d4b18e0e67285b13337c5047294b58c37c5ea7a2b2928a09262029081ac6f8e5132b58b5b3a58d3705b8bb2acb39bf36666cc79652a21745196324256d4d2ae24229a81aa6296404cf10e09940c20cb72a64f432cdf26629c4681ac90a6a4cc1744847129a265671334b4484cb14b34459d592b662c9e8999be2f29b899a4a678e502996e27cbb1b91a24849e899ace2c8206658d6528909412662dc5a8e53143144c8e527a234a98a5266478ce88514b494bd95b0a59a22c4449a1242494548a74b42d83e9162424cd8b10323c40c4797624a62896b6e242244e50e526448481a7e2423953d0ae8e552c24d5b09168c53933133504588499a63443442d8b25ac678b74dcbd21aa38b18bb28e684c0941167404628b518e54d29)
(br 144
(k 9 32 0x52c1a65b89f12ca88b58d61a6ce85b8d32ec34c27c3eb3abd85e8d31bcb7824d893941f4cb202a38928bd8adb021526997a2448085e93e0b75ac8087331c65a7e24a0b752c13cd331e5ec9f85b9525bc4283e98e28e728bb2f44dc428732f632cb795d1ca2ec80ad65455904f83589110a2ecbd1ca5454721c9a834cb992d56cb7a4a6142c9612965443946998a284b385aa6a4fc80a8e31c9c96d28254cc3a9a05048354d3f2025dc9a8870b72d59515b28e2a49c8870d3574aa93d1769482ba494e896b2de54cc516aa393f09f2a44d8830fe4044896d26a3948b02d4d312c3789b2725bcc588b18a1cc3589f14727252cb6ac654c52cb7151214bd8cb33c26a3149e8d786055d314b58cb1224f95115250423cd314b21c27cbb51cca92540c27eb588b29a4a44189f2a62ec7295619e0c711e4a4aa96d18a575792024fca38852a24e45b56f1ca12552c52c7d34c2d4b58a903f9a612d25202545031ac206544b68d6a08a88d359c1523654b173504c3b1607140cb78de0fa274588588de3644a8850a58ce214a38a32d49a8b5aa209f1421e4259392aab18d311e28ca98b13144e46c96e25a5b52919e4049b14b1392f42c9471223944386f2a2152928d316c21c2c4aea06386a68cf2a21a65a858c7d4a4808e532c0ee59c9f8c224a8195126a4a4bb15d2aa61ca6885272494b79011764a49f8e52ad2f0cf0fa284978850b219e2064e4ae8a918e3952f32c2153f11e2eca7)
(k 9 31 0x1711a60bb9be678bb1a65ec4ccd985ea6e25ab632c2ec6319d5ed4717b1a6dc8458c51a64989994719eb58b5847a8e33c62a7a1ca4c841b2a0b75647289b9be4f8728912ac25aa397532a1fc4c93d139684d89811a2ab867a0619e2642b234c7288f2ae2459712c558c52926c4b090332a28e28e6989115640d6b52c2244ccd931e5e44e8a919e09e3646796221c5c4c72062e25cc689be296dd85898a1629eaa61a624c638b51365dcb589f1372dca589d32a1be32ca599e2ac629035052505044349131ca385897154c54cab0cb59cd31334f463cbb1372a652cb18b18bb26e6cca595519721c245415e45c53d0915742ed611a24cd0305497a4f840cbd3949ca5e07292f1523029c97a1bc395630264e5584b73962c667897b2a0e52c5b116925ab88729561be6886faa60bb34c439375c52f0c52945854b2924e44f8ba99e5a4be858ca9962ac8362a9a5e5ac72ade2d69e897b426046895b40d252aec485e9715b45b469aca0d306893e1a65da6622cc4869b1e5dc364c518f21c498ab18e18a17a5b9b13027286989f12f5e49995b2f68185acd321a4bccf17154c39541494ba96d2ce4e54d01534cc8197d1791222c44c8d15ac555b34bc3445594625e206a9aea604d317525e6c85bd035044cc24d031a24fa4a37c4a9672b24dd3f15754437d3520205d87134c55a5e37d29)))))
(br 129
(k 9 35 0x1392424d4968d10e264cac96b2562144ca0226c4ad352da57cb98b5a5a59c4055537e5e428cc715b2944e4db0a32f4628639a25742022a4a5a365e42952d26a5346288b1a22c4c992b4dc5da8e27c5442c4c517e2946388daf228e33caa9672645ac851373442f4588e50e296821ca52d65446796d26a80827220d1b24c9b10118e4f81328d96351c9a95f2de3955d141146624a695d1214d4968b5136344db17697829ca08b513634caf95d1324e5472ce4dc5f8d114a136484504a514262cae86daf2554544990991fc468a92d631457c4699e978979372422a4ac843a5a5ac4d8c5106234c709ca3633c80a6a18e5049f32c25ea09732be4dd3f06784f8831372f4b98bb12e5acc508734c70d4d23656d212825ec4c95f27e9286d95f1a22d46984852f0f22442e88311a6396f2b22425895b12f4fc6293517a479331be19f10e27c528bd11e25a908c52b2585470564cb14e1f4cf4d431d332ce1a24ccdf024c6d95f24267d1b26652c62a8e5345884393e9b831c9f49432c8094b0fa4945a97e2ec294629ca0cf5ac9f88517e4dc598df2ce95a320c52da60d2f12b5aca89413866045d94d11626e8c892a7e3364852d0cf57c4fd3519740432d3311e25e9c89b9be2ee4386793712e57c688992664fc6f8a51b6b395612b4bc2e9712c622c4c93915f27260c6997329625c179632f2b588c96711a5accb10e5bcbb89f156594ae9592b64cc9f8df24aa486f8c72c260c9c92b25e59cb5829d4725e37ccf4f419e489551762acbb9352b626433d3f2be3949c94d1be52553)
(br 111
(k 6 18 0x86a565285155c53824d0d51c2fd2f27a2c42fe4f90d1ca2ed5f0ab2324c83ea6e13e1a64c9661a2434b70d92852329a162948cf)
(br 155
(k 8 34 0x31e464aa867a026da72af8b517a272b59791012542fa80a96272589710bd67c295830b720228d21121504485252aa296464d118a23259c99a560b309334d192d65c4c19411b6484ce95518a5fa8e12265a364f44f8ab0a38db4644b92b26648caa8a1162574a59ca2464047293d27236d5708c8a310e2d4a598924a2f44f96f31c38a809a62fc65a5a0e56545194b2e233c9c95f256ac82dd1b28e11272a6a0b5a9618c9c9512e28d8a13864fc16b28e5b99f0de29ccd96531e2445fa32b39810b74b44b583119344a0846d2b4d418e2fd1b19eaf95904e49d0932a44d89511a4d5011622ccad92b17e344db14732c5e52515627c99a9a09316e9c92d29a4cc559b216b2ce6ad3925a6c4589b732a242a899711a2fc6d92b2de346548ab2964d52f)
(br 156
(k 7 28 0x5e89994636c908bd18a5345dcb3abe998b3ac610d344afb0624294831aa0a1aa390d3123149a8a710e24c5f9b2d585f85d8be96eb9ad633a18ab9aba9788099e2d62ed4b302282b284d90d0452dc2d88731a5c45e98926a31499a922d213359dab32631cbf899a6a10ea094b16651c3b8cf1325acd310133a59cc096b0ba5d45949517e2c4908bb56c2dd2b1ca55c9289f15654c9e923)
(br 166
(k 7 26 0xc759c62989362654af9732820c7435012561ccae9514bc544809a65ac4bd3325225257c95ab60b1404b09411474ad191194842325dcbe8db091152908b12be60cc0a8e5c5251332b62329a9411b632e928971292fcaf96b256b185b81a25b8bf4bc6995118a2a45ea1a21cb593514e4a490919116594ad9252ed1b2a60cf464909952a661c9994124a4fd2d)
(k 9 35 0x1552e226453863aae2d45b49332e488b10d319cc48c526a36c2666994117a5ba360674bc434bf2d228c4299d2be6bccb97f2b65acc088c8604bd1065acbca96928b8aea31eb384691936cb288c8a090e2f4c097f4b436c979234ccc71194d51b51c28e13d250e628c6d89726a4b4629511967282a4a892d312a396b14b55c3c8d1162948948a32ae4f8047a4a8da8e4b4bd32a90809795221c5194a4a457c8530214abd8584a965412f2144894a2a4c088b0de21c28a5a574c702dc3795b17e21d5f0c2504389b11415842954b2ba6388a2544646999526628c2dd5f12a1cc4b96a25e908b8aca23458a365649a89f1332ad010c783450d59c9985117a14e478379a621a5988695f36c435352a627c55851d1b25a564b795315661caba4697865a524844595b24a464bb0e54f4404224bd1462a4428d11a64348d8504688b32aa564b798918a5449e9291a6484a4a5e51cd198725a22c999252325d8bf4ac32c92933018cbb0bb5044054b0bd2825485da460bb2dcb394925a2f46285d0e252c8746c4349109128d2f12f5642dd5312f2662644595b25655ca893e1471694acae95128229443a5e27c2895b4d44ccab1ca4f49492136440425e52ca90588d119c808c524266c1f4db46452c4f08c8ce30897a1aa38ba8de152b986996157c2549292f244274970e621a52cc09612f25749492129225c9992b24a428cb33c12f2f2869972a225eba8c1ace2aa998978de57cb59651b64840c6364498b54bc6bcc72d65ec504429552baaf94923234cb2a021414052910d4949a89746c28d5b04190117a4bc9196506f4344ba362ba6c8638bf2b256c6d8c6146404b792f2dc494979291b2908bb51c34d2d12f2ac24234caea02678bf9552ae4b49f04299e4bc519332b22426c92d4ac4cd5327a58d3f))))))))))
(br 152
(br 82
(br 114
(br 101
(k 9 28 0x999573065d495a7e5588726e0b5124db08551c4dc910244854cd5f08f22c2acbf23e0a95749493d122978ae97527a714109b10c247c819330ba9022444b302515410a911625e488871741bc548e28c9010fa4eca78979892da2ca515412964b45bc978a1abe8c8bca3e4dc184809452aa55c5089126e21c25d4f25e31cdb0b540c14e53cdb1d44bc4689b26a21c9327616e5fa3628e4045f87b07e2525b8ab2b426680a7237c1c44b95f0b52a407118ecf97957c4b88f1022d454da319f1acb7097abe468559a326c55c8db1e143594aea8216e56d2d039ab6b784cc452365dcc097512253d551391b255c5a93316c12e3896f11e244968ab17e0dc359795142fd3b0b511a5d4c795b0d91528188d9364e467d2b2f227e0dcbc9d150c9dada17622c4288d1395bcd189734a176a994714f56c9d92b20647c55c8111e244870548be17e29e2f96e16a1b82f90e5b42a59f26647c2350308d4ec53c1a89991e4d85b9530e226c9d8de2a651caca86bd862d3f16a07123445b3e16c17c3990226c0e84f5572144fc2592b47c1acb68a7136db89fb0618e18e38abe17e24c910a2b3ad189e9472ea4ac8f97b2e626c99b1e23e438afade09118e9f96d2562d52f46517)
(k 9 36 0x2ec48c23438a2e18c4385f96e23d1b26626c428c09230aea363162caa792d2aa564a994727a4288562cd19731421c4ad85b29e2d5570d629e5d82dd2327c2ed3f0a724c56c568e62fcb7a2e52c2fd3b26e6389db120fe2dc599b60d909b2149688d8b6136438638e20c750ca793f1fc2fdbb2a655c2fd3b35666c558b104598e27cbb45c45d332564dd3913918e8f86c49e87727e50d1717b47c558931164cc6c9525449a84ac8d95b13626642847d5745cb714e11f1e4ab88b28e23ca097516a27cb30b72ec25a639b609ac486d92217e3b8ab1268c823236429ca12822d45d9592a2af837a7e5bc4f85687b29e55d3306622e2d94b0ee638b32762a4588ab2562fc46c9308c98e4a42b89327202a5094b1522cc41887156478db26eb08808ae8a7a2e5149a86b252544a19232de1cc45cbb23e36ca593b31c548b115697811a2a5172326244b89b0c6214bb88716636d1b2724bd0304d96e46c9d8ad25e2ac9c8a9a061166d8d9162518df))
(br 111
(k 9 35 0xa710e9598710a284bb86592222c244b329e15669a4631c4ac9f0bf2dc51d2512331a1dc969515649993f26e5d4b3855d23256978a31624f4b18ad0a58bf21c2fcab1662d44bc9314731d1f0b13649d8af923142634a785d21a25a0f2af8772fcb393f0ad47c51c51d1f2c64c847cbf28a4fd2f15f24a5a85f95213d1965686393e9d89696f27e584cc94117e495950a727a0cb21c0f243a5a40c2454518727e4c8a3a3e5f9a310a29e4f82b52d4ec459974ac1dc65892abe4ec50857c21d2d0c648c2d8430f61cc3e96317e29ca78b527e2a4cb26a4bc8194514222c4e8974acb102b48747c4994f2be19457c8f0fa20c4f856a561dc27d2f0c748c4d8991526c8538bf2ac24412228c9e9450e6658b50d24fc29c9910a28421d3b08197e1fd8705f90e57d6f08727c2fc9732e95853a4a10e5588b34c4b43493d2e64bc9f8ab23e2a43b84398e3644f96e8584ac5aa1618e2ad6725e2c4598b709734c0930c4308ab132be9452ba1d442d4b162504bf11f196929572e203c93e8695115a9193326e296a3a5234a3469792b2b25bc6989f24a2dca995f27651491a721962fcbb)
(br 129
(br 139
(br 95
(k 9 33 0x1390a70732448710215220c6593d16624c4ea721fc0f2b2ad60441098113913d32c9b821232a284118a69841aea20499054a729681624e4a954c408c749432c751650914f49f0b58cb2166996333a27c928c50ea2c4ba85513913e494ba95b0aa3c92d1745744c89c93a2c46296d2ea27c10e4bc549432ae658ab18a42cad9192824ed3d1634941629c9454b43a8e227a0552a4a09375144e93b40413924a14c4084b34c9123218c3487527e5d421c7914e5d8b584c9390e65489724a2749d8ee0b232c8084c8ee58c3a8971768d842ca92ea404aeb2a27a46818313265a726990b23258c3f834c991c42e90118a08712e2ac3e87f0e6a29521a64e93b18425a0e221c18a720e64893b23642ca911a13f0e21742b89d11a24458a8a4ed010a913a54cab93f07e4ec6288d24a1d4968c20912a4ab8752824ec31c9d50c8c88caba4784784785d26e54c4b89d2c612f1262750b0c24ca022c448981075494ab8b1a864ec554b885557432d2d15527c5eca19ab13e1548f8774e41fc4f84e906698bb2325a89689d9392f26390116255cad)
(k 9 33 0x15a0d303c9762b44693e63c85a9e4dc3093313712e42cd923e0592ed670ad17c1163c98a0f21c43588d2a410e1e49f1dccb0baae64b42d9451224dc629252a62343096210e5585648511a598568d31fc4e85489112e478659a21965a81a6628ad4f4990cb46c459431762049995703e164508391223644b99627c4fca782de4397658c4da5e0b25896d1061764f9a616a3b84d8269a69e83094314c19643956196162699a21a25687b08d89b13e58caeafa25e4f54126e2ac279552b23445892523421434cbb1fc286429661b25e88f05a89b29e67ccb2c63443f87b11e22c4b8bd15a8589917128e8c82d4d1274a70bb09f42c24ab890128e4ccb599650c4053911a0a15146c91b2a626450c858990d3554b692228a29ea1a020de5d8aa9534e52f05d86b13e2a45a90132c970d3069a9e2021d4a71766583154f31e4b83cb5e5048c865b0e2728f8428aa13e16ca90872742a52d11f1ad3d0aa8b625e21c6f23c29e4b4978b99b29e92521646c4b4552b4c7))
(br 156
(k 6 23 0x23e2449d96d14e55cbf15234c6c8b514f2ba1c12651f2da2d4698a731c47cd11369789712f1524f854a8a5941bc68a8e2769f86d9474b44ed2506f13255953)
(k 9 40 0x6c89b89d8ae96a234ca98e53c538a95542fd4511627428c831454ac8095113b4b431cad0c723c0c653cc717a30e479712f60c6b68a290e17a538979b256c0a92647f04c8cb0c61c45188d1a62924048734e5b52f12f2d66d89bae26392216ab792525a16f42ccfaca0638a9244bf24a2d42fd2d1b25d462a760b517e23d552de21c5399b2c6364750a799b2f25ac4988525a22c6896f2eea895a16a9a85a90606f2fc2e8872ec29d2b46c28a54432c2793b30e1f58d202214baaaa28cbe9c314f2a44e9b11b25c4b785d0e602d4996550129e4ac5d89b2c62f4428710bd17439842b8a19627971514d3a3610ea0a5e17eb28a8a7a17e9695959c59c6399f2965dc9a9010b198e85a860912fc5a9351a63446592513a3643a92d0fe214568b118a1bc971372ac4ec85a320530c5aaa58d2f13a4050b12e202a1846a9e22ca89332ee4ac9f04bd4519605e9521d469a5e4ec5197e3444586996a1a620c8c88f29c21d6d2ca11a20cb2aba8d88da6a10e5d8ad0d315a6c89d92e25e58c468bb2de32c568a31ec9989da8628a92851a564f4ac8ab13eab8555372aea984b4cfa86a389684cac61b217a23c51933132364910c65b49a87111a3142d4a9099274c709936c55c830aa97e1dcd399526aba8b688da5a36571007292a5a4f4a79332ae4bcc726a568b98bf2ec42d2b15d0b51465e43893313aba96317a2145692d12d12d2c653c46a4a1bc4e92b42c9f14f25e11e5aa8e04893269c3e89f31c9a8a93362749592d2ca25e654d39772ca4dc319750cb2b4458d12568595915711e66d5328e2ed510aa95113e1325aa165d46c8b118a4ac6897117655ca392e15253c519568f8658ab8398ee25625eaaa162f4318cb2c62aabb8bb2a636c4f8ab09f2568c88c92b50c1324f4a99a62ec4f8ab29c50c34ca74b42166591b4dc46d1f09d96a9285395a5f8851b251d3f)))
(br 108
(br 153
(k 7 22 0x15a32c32c548c50e62644ea564e48091f1432ecb70cf91a18c6994e4ed3d09ea725d45d9621bb4f44f48b13a4781542e8792ae399631564ed670cb1232be2f89ea7e31ec594126e1432dcbb9372724f9635140e634d5732e4ec3184895296813a4ed3d5c49c9a506b514a39652c64b44789931c176afa368b8a3252554a5925)
(k 9 33 0x42c2ca8093232c5a8c515634c468ad2d622c1bcbb06329cb093f2a651cac8972860c74b52512f4e49492b10b05b432cb529e17a13c3c8e6808a90fe23421cbb4bc8f8ca95a4b4b288346c698972564d4ae953252494b727a16e09a0c554c97967574574d34e44b4770b76542b5b92d623432c31c54c8b1a647ca397319f50c34c9f29e4ac27d6b4e44e48f13a08f1ac991754bd3d0214214bb21c919bb043ac6cf8cf9162cc4ac9913a1324bcc74e457d6105ba722656b13923c25e5b53912e23cba95b28250cb3aaea28274978b71ac9da7e05daae5b8f22d659496a6e2ea1012dcad9772c64a4ab92d0beabe5d457d672f2132b684930e55c5d5412c24dc0d6808d34e495a5e2be234b08832ae23c3b85bb3edc8a7ad62be9fa8a0deb28ad46c1ac5d83c8fe22c32cd328625cb295d2d427254c968970ca2dc3e84921c2c8990972ba3c86128a4fd2545c2ec34c10a5d8d305953c9c97634c4193d2ae5b869ade16ea085ba46a296515a16e1425d91b15224d2d1010ad2dd37032cb71a6604a196f514791453148f8968ad0f24f896a7e22c4b4cf88756421c5e91e33a1a69c8a927e23c4c87711a27e6292e16e4b44189911e5944589712f34cb545c4b50b048ab23142a8b512d1e48598d0c25149f89f4949a8ba16e1372364b4b092529c32d4f28e47cb193f0ea2b42a8b317606f25cca95b19627a398bb27e2b43c91b2dc2dc8f0bb1063b84795215a4e43b93e2368585d91a8b96212f31c2643a88312e27c27c9ba4a1fc55846d37514cd89ba0211e97868b4a18e564b386127e5ad4742c9a88faba18e948bb2564e49e94625e24a634aa88faea26c4793b1a640431d1b09d98e9796129e2369f8c542c6593927a4ad4b))
(br 150
(k 9 34 0xde4dcb59510ea60c6d9222b49e87f2ce15f46d5531cc78a393e2ac5b9192ea4fc4197117655c9193329e4ac2c404f9522c4174970c2ba95334cd88ad32c3b87f09e88727653cad8ab2321dc3a87d12e26ccb0fe6743d94e2ce3c82b4b10e22f43f8c7494181244b39791621743898d16a4ac5d9630d321c2447746c0b59a66645a9791621844084927e464910ea1dd750489a692848b621e45699617631c1eca92a64b97e2744ac0871645da56ba8389061dc4d8c717a32c32c9f1a22842ec5d0bb1e45696e05f0874f4b728e2449f87513e05f4f41ad6b2361e4cb11b2742dd9d362072928ad16a428b891e8b82dc2ed1b2664ac85963296698772a60b117e6987927e2146d94b2ce5442ed6b36242cb199623c5198928e86818421c9b85896e13c2e86b0de1423f83f93a6942a658a4a2769f86597e0baade30a3626c13a4893b2925d44d89f31cd302c47b34c558852d43ba2e23c569511469c829651ac62d44988f16e69cca98d33653c419392565c51f0d350c21d01)
(br 141
(br 143
(k 5 18 0x152df9a510e5450b048a326d8ba932ae88711a4cc458aea4a488bb29e1f4c758c5b88326a2b495939)
(br 99
(k 9 30 0x17109ca5e9d85f8872824cd0111a189184bb830952284b28851371455ac388a726650432c1ac8517a5a84f4042a25150127e4ed4b13a3b25d5710b5b829c852c9c88509e1f4518c510eaa8ea4949a84890132a4946290b2465949a9411522722be488afa165949a9232b62f545266604a8a1a25806e808992824d4aea5e2aa4e4752862a425e9d92215d3565c4a8a5e4056711a122258548b7099404a312f63c5545150127222c9290e2766d8aa8aab16274cf9712025f85f6dc07f065a5e548964cc2a4db36e5950112e6049b85f2765755705152f4049496527e36c4b880b024944bd752765744693953c1015049492327229ca188b5145a9652aa2ccae92526a234bb0a0842cbd1012a45b946284688b503f26c214a718a4d52f0be25e3f8e08a72ec4bc7517a63caf8874bc998971766e44359d065ae6ba885a764949a949302594ae880a72216404b58d124a1f49c897266604c78bb292594a310b1d42f87f1dc2ec9b91a0c3a5e5e46896b5146288d0be25cb29253025d43a935276ab94f58c18440411e26d012a545080a8a5f93b24a2ca132aaaba25e5d58d065a021248710125c0962a5452c2204244cb6040c2ae85a8f22ba4297b2861c46299f09e21cc08ea36a36aa2ac618a50ca296110157d3914f17e284659761766044b84899623c5491a8b81c4574914bc9d98126e594a2a32101544ad)
(k 8 29 0x20d0b2521d43b9192e24049c8db0b9949166aa93b2ae1c4b88a31510a314e26cb52ec5148590a2ba4e8ab8d34d42eca290114529c68891132868a78318711664ed011422a4ae87d18a26468a7297859d0b4dc56821c2dc2ecb52ca26cd30b71dc2dc7f1e42046b1260772eca10b7264628bc9a22b40c221cd32441394dc5a99f2161c495896d589c87118462929176114599a61325b84f0912043b8ad2fc4a429c5f976468498870a61d44087d10629cca9250921744d8d118a05a9a6ba9391026587115a1dcb109c84897e20c4d88710210a5d9a61dc628b11a21ec9d1162ba0832145e8610ee4dc4ca8a1324893316a0389251a6204a19764dcbf18a2342fc5b10a3d82dccb0ee2d4998991cc0ee9d9665bc20c4f0fe22c4d8932a5170871552dc8f02fcbb16b2451726e0f2588a308342c244a916a36c97)))
(k 6 21 0x32c17ccb2bea29390b35bc4e47f0b727467cb7aae13a5153f2769e82dd5d2d42dcb145c948c8a1a28aa394b11e28c9294f)))))))
(br 72
(br 114
(k 6 28 0x11a2d5172a240c8086d17e2342051b28e2322e925242658d90db2062c4ad11712646c8c9361569187113a2146f86594622e8f880966232638a115120647c8c89d1b22c45991721c45c4d8df1662c44ec558db2749f)
(br 111
(k 9 32 0x8f8b1464a194f27e4cc518cf2be4ec4b89b14e51c4ed1f16623e979512be126ab84b26e2daa392b14e26c5d84b8a726e55a325a8ca9a6524508d908f8b50ce4fcb126e51c868439a22843e8ad29e65891833ca3a325a8d91a62b41d4bb10e54c5193d19446467833a33cb3ae20c43f8d31368c8458b12ac274bb0ab1957514e4dca393914d1544352b02c4b517e8c8ba2845686a0ee4f48693e132be8868baafaa288f90d21427c4ea4a5540de5649f9732fcb584c97710e33c59cab24a2d6a5a3e2b29d8439022565189b13b2e21fc329450d25245f90d2564b8a590a27c1dcd105896a5389d9a62840a221ca785906229c2790d2fc93021cd9574cb8a7a9651429d732562145089f1a69182c54f0b147c9589293e0fe5589f8cf59c214588b55445aca6a8a29e61c4991f13e9199617e14f5dc538a993f2d4b10ca29aa28a110a27c5682ca4a50c68a8e8582e66984ec2a85629ea699614443809653c87276204aea4a369620c43a8830fe1364ecab17d2b43285590a14f15a8f85aa7e52c5f48511f4bccf05651f2d45f9474649b869899a3eab85a9662845da4212532ca089f27627e1e445892ac62425395113a0ce548650b1a965994133c25c9089d5b42754703ab4a8c89db5a232a68b697112133c2c5191495342d4b309d194688a134c2cc6990b232428498b52b423e5a8750d35b49b95d0aa214a09192a25359527a232a286589093e3449ea560d1494d908f92f14f42d251520a25a94d2824ac2d56b0ba464bf03b8755349d9530bf4bc858ad11f654438a327a4ac688d926419e598a714616a5688728251c9d867a1627c47d3f14d0ce28c569320cb2aca106716654832caca3e6c890a561564584f43a9562d4bf0a1156484d355503)
(br 129
(br 103
(br 90
(k 9 32 0x45d8962c6257129a2fa46c638932645c5472ce36c46c2ba4848d99162cb394528e2c51750cab8ae8db5044591b4e4c796f25a56ccb96710a1ec55953126204909412b2494a3aaa242a588b9251329988b95728e4853b16515750d2b14514d057514a9276504ae88ba5a20c6d94b256b68162ae92550cab95526636ca593b256d28be8db2a6564b394b28251c4292b25a9f86592529a316b2a3e2ba534ab8a6a425144854713e4ed1901eca927eb684e51b2de152b1b12312c687515a152a68b1aba494a391f0f22752f08b97d28254ca694f34a50cae9670f60b345d2f18e2c49911e2c6408a72565640c29790a51c8c92d34c5c49091b34a0fe2421d49732c32ca111b15c2fc1bd7120269c34d670f214515c5d1064785749794f27eb59890ba4ac8f9a51412048c89716252c9912f12e6d81025f8791424bc9295509a175172b446c3c89f11e0cc278970de5646d98e0e612e4792b15d4ec484ad16336c4845c54553c4fca110a5389291b25652c408db2ce50c6591f4b50b)
(k 9 29 0x13316215a0350d2a791f24258c56a36548639a215718e25ca786f2a659cac93d29aa89212f651c25c52c9098e8f8ab065aaa2acac94f25e4f4969212a44acb288d31e25c1c93314e4b4a784f10e17a2e95312651d450ab242a190a24c909cd2ca32cd89332a6564a39524fc5e8ad0c65743086f0fe344a1a720db5149c9972a222c419a51457149095d12128c53c8fb1229a328ae90a236a193311b17e378ad03399b28e1f55128a1249c9a22a846c9c86597e4cc38952264688b10be8970cb2fc4c95220c559411261bd450328552a4409590de25ca38b12e6a195d0ca95256a2e25e2024ac6529a4b49c8a6957594a38bca4214d5544695d2920ca32ca48d116258ca089328ea288345d6d14512f0a725e8d94618c3f8ad22e4e49d14312d42c750555172a29797d0a7a8a4fc979b513a6540bd174855551b2ba21646c4b116132378932b251c46d2128210a969a614610b4bc2cd1714e25c99afa2ac9f8cb08bafa25c3a97e0de132be95919623c3a96315a5891f0ad52c2f54111710b31d2d0a31544b4d10ad296318638ad1fc484699a52664fc8faaa0b145c909771a256c5693323e28d390b131a12f0bf45d7d14552c5d15a0d345c9da725045ad650d2a72ac8c690213b5c52d17924c999520ba2a42fa58a4224cd089f97a27c3a8c71a21464e8ad2352506594d5148b91f12d46d19))
(br 99
(k 9 30 0x4ec8d85545a951484554bd1b2102ae84f9a60de3080d49f5143b93d4bc264264bf0bf13a5193d25a1ecbe9211660e4508a90a35644f4ad13721c5ea162168c85f82f49f0ca4e53d24a102a984fb0629a54d590991022f46c89b15255c9c95913a0deb1a5e46c16a4c8c28b813e65ad623e23cb388526e1fc5acb51022a4b189d8a5a4a196b193e2d696a16242ab82aaa214647c65ada0cb1171ec3186f5acb39330f252c5193711f42cbd1172424dc3a96d4e417e6587b29659c9d8772a61324186b26e6984090e26c8c8b590b32e2148f95710b23c3d897aa22ec264872da1329b87523226c554a89028d832ca589b26e554bd2da42c979330de1945989d142344494b52a24643aab22584f4cb16513e25c598a71423444090a13e518ad1322aa3a89c96a1dd4703d93a216259471b24f4a891923e2da2165154d0a3214928992f4ac812d551d42f49285193a2145089b14e2ec8f890a8e4649f0a92048d0d345cb595528a6b4c195129616a8f91914e2a4991175bc17e8d93b2324b4a294f59c3389b0d6234279210b527c3d82aab24f40fa8f89b89297a4e4bf10e514b591915255c689460b3494318a71421325a838a362a45544189f534555011256245556d09f54428d3927a16a4944286327207d28c9293d0d2aa85e93d1e42148d13959ca6a8a14e68a5e51c9311b12f13e42c478a32a61fc4d92d18951d4511a6941355527a1242d51f04ca363a84e8b528438847cb52b453cb795728a32c9989b2c6575650a69321951909d544db)
(br 104
(k 4 12 0xab234bb23e24c5a94b28e42c8d8851172cc6d8bd)
(br 109
(k 7 26 0x8da5e8588fa6e4849d8ab27255c4687b2a215c338870e226c5088f0ab1326543887b16223cb285717621ca928e16a1543888d1765444d8ab2864b465a7e1325549705fae2144a693b1561b44687d13615c338710f61944788728e2ec53a3209c96a5f8ea1764e8a3)
(br 95
(br 162
(k 8 25 0x53d1b31258c5597724a1261bc132a78264b55dc43a1623c5d8ab4bc9c885a9a25e4f95725a54c29a378a31529089fa3213a2aa5358b42c9c89d2ae50c2496a2165984c91e4f43896d0d32a4468551761964942649d17a2d4ab93e13a558b125a4651700ce6993d27e5bcae98b2c650ca59514bca989f26424d570a72ac4b94d0ab93e13e478570e229c4689727e58c8d89318328658c4989f25e594ad869a024f48589d2645f49289d2ac4f52d1632c5171174656b)
(k 9 32 0x15723c27e6990b364c795745cca91b08713a598ab91a5543f8929562f4991175644952d2a24ac908258d91548c8aaa3e24a4b8bb1022720991f43692d17a2585eab21961c84c85ea4a5444b87723629d7d05d4dc45caca761252ac698990ca29c8d9514bc07f1743693224a5e85e8724b4691252340942a90e25e1329285d23615c810cb03e8da26446a4a1024bd3d1251c49f2a426412563cd92da4e46f17a5644b91b14e4b4908812323a86984f84c8de2ac47858d7329625c9b88f42c40a4a1a69693d0a923423c469761d48c9620ee10b1064c84e4a6b16694d30ba2cc5da2e1172648f2ae25c5392107527c5489ba320ab95d196535172649587523247c5dd0b2422ae5e8a712e13e40832c97abaca84fc978a92c68b8a729655ca792154d6b0bd564968bb86591945c1bd2f15350c4fca712d23625825aae0969b8970d315c34c5514f17411e9695225a2a5392c4b50ab087132194558975f4538b5045c992a22f47f1b21b46f0a1a2e484aa83920421c5da7a0ca5886c865234ad0b5a2e4bc2024c89b9572d647ca9aca4e422e69afa2f55d0164350d24bc4085d34c2f89715a2cc5389f1564ac8faaa1d403a8583b80ea1650c39a2e25c34c5d25647c2987d0ea21c328b31563f93d04dc97a161fc5e89f49495869a36004d907206cad61643b94134a65d170f255c8d8bd25627c8f8e22362c4552da1a6a892d24216a8c88d24c5544f84e89f0ba5345dd6b17a5642f4a915a154a8a161590de9288115a1945394d10662d2105717a0ee3652514e25c5685524c26e2aa4941b8ce5057725a67c61ca893f2429d956464a3))
(k 8 32 0x10b28c2985d0de51c3d8710ea0d64c94328a34c9e815545c5528e4f869a4a02e84b0d64b440a2e29c5193e51ca915b1dc3a84f0fe6584f90e20c1522a91f28414e558a32aa51c4948f9625442c4d31364ac499b210e51443843a5e4acab91928e504909250d629c11c770a9594b993e52445cb12a61fccb14620c5597603aaaa6594514626409e8b92f0f21c5250fe19628d0b145146594b108524252c53a3234c8f13a28a1d45d84c90a2844e8a915624a698811265991b15a0a7952264ab176214508d31661765889325c1b25d8ca02c41bd7112e4cca732ca3855142116d29571524643b87f0962cc5d89345c1623785f0fe24c4f92d0d64848d9a652cb5))))))
(br 108
(k 9 34 0x21a1626582fca33065643794b2f54758cdb98316234c1f54b16322cca8d116626c9f0fe2ac28c870a38bd31c8f4941d49742c17e9295a21a808858ca53cab9394b44b5231324bc5385d463a5e59c9f85052f2ca0d49fa0224a868639163440c21cc688ea1fc4788728a5941d53f2644fc4345149b8512a25f4b688f2de4ec3a90d25a59423d0142cbf1a22b45d8ca2aa63c9282a98e8f89f92f29d1b029ca32b251c8f88fa4a63853926216688a109932c494ad17624a3585d2564f44b8ab2144353305d0ca8da17427c2ad392c4b1a4a1d4688a113a1943c87f1661964b93327a0ab21c8503f86f2ec5890b2b432c8d12513d4ccc708f0bf13f23d392f40ca0e234c2ca548c39a692845a7a2acbf0bf2aeb385e91f2142147f0b31d41ad334e43c93204f9324ac9d9a655c5693f4bc4946545145d96212c12c5d9520994947110b1d42a4a691a274bf15a0ea3f8b58b123c5b45487111e1ec5999513a2b4978bb31c31c8546d17)
(br 105
(br 141
(k 9 30 0x26e0fa1bd0b04fc9903ba16534830e613f24cb12725f89b0be0c59325f8630ce2cc7f2d425e5f91e21c21c4652f2142c4969750fe484ab86f11e4e52525632a264a6aba4acb294509616a9c89c84b0d217c398ee2e24685a89214c16a1f440aaa234bc8b12a41ac2c88317412c7f03b96a1844086927421c5e85b2fa274b32fc338928e25bc5089b10a8b8428185172d4478a32ca13b17443a1622e21d250b314621c2d4932a20e4bf17505a90155c9b8c72964841c83b91e21c4d97d554b28a32043785f85996a4e80ee5a94f2665bc508670851fc638509664851711e28c43a7216626c4c840a2e2d44385b0de5f4b10b510a9589f92b464cf09fa2e5d81175c4cb09617c9f9622742c5390252343f89d98e22e6792f16610b4bc8523223c19e8588728c2d4589021968684ca02242958bb29c2c45f8cb10e31c598499526ccd08810b11262a8a125c31c3792b051932498872a209b33cb105a8a333c2d4b10fe8086392e1629c897a4627648c5894f25e55c4088d13f0592ba8b90d3360792c5010a34bc45d2b11733c4087311a4983110114e3484c8ba14c338808e20ee47833d3b2a49697e2ec65)
(k 8 36 0x5fa8e23cb895531a1463084d4944586f27e5044bd4f147594494970a9194598a117521468a1655c2fca717612509f0184bf2a5550de1ccbd1a229cb28852e217e5d9962cc3289d45c24285890a2e29c4089d2d411751cb1a42a18658972a642cb588f29e50c5f94b43406d32c45c9f8690fe2eca697a1c4ce9892769090d10a274539370ca808214a28b50d629d174cc5c4249232860ae86125e8b9892e258c438929232eccb0e6034108a70a712412636a6e9084849288d45c9b92f174ce94d043a422aa2fcc99592324b51729a2cc2fd370bf5bc39a1615545c5aa0222e8694b1014cc328972c417a439212c62ec598650fe55829e21485a2e6745654d0fe9694b2a2484978654ac42c4848ba4a678990534be87b13e2642c4bd17d494cb0c20f29e89713a1942e8850d613d2ca2c52d21c514c389da025c4389832ca1744e8652fc3fa2e10a6792f11e28d39))
(br 81
(k 7 23 0x25e16b5348128a21c4bc9304b264378309162ca6da1610a688a2a8212633d3b12f09342c42c771b63445d8ca13228a2f4b68754bc96a1a8d8ae8990ea4fc9e92d16522c568d10725646da3e08528a50c4591f1a25951b2aa9c89ba662161b68f92f2b233d1910b51c26e31e49a3e2b44094513650c3792f176564ab94727e4e499a4a092a162024f48c8825ccac97a2ec9d9371b61bc9993e6392b)
(br 139
(k 8 28 0x5a97a26ca2a0221cbc83a84d96a49925102b990128a22c3a9232ba13e8585726e2848d85088f236aa8a684989f0debe885a4a15524c9b04b28e27c3a97e236919372f49f0d4b528a6842b95311b33c0688d2f21242ec7107528432ada18b32d190928612025e84e49d94d2f56d12e29c8348421d6505a97a594bc8cb0ea29c2a48726411e2784997e4e81428d99e1325e8f20992fcaa8409a52aa90995072234ad0214a90bf2d44e84eada90867aa65ecaf91915a4e4b2a5a06112617a4f8cf1424296d13a1d4aaa7a16a2b53331c48c6589b17a588d1)
(k 9 31 0xb51b627437943246234a08a72fc9f8310ba1343886915a2846888517a53c4b82d42742f4a589b11f23cb55d44b85a86f2150b2ae0caa5e1fd4d0d555057214679010cb51c6552d42c6558912f55cb511b1965388d9169085e54d10a2cc3e8a72821944e93d4642166daca036d1b42c5e95d4bc96a8a1014bcaa91924251c4916528222c71007930e47ae258c80a5e22caba42a182f44fa5e9c8b189b0de21c53a1a296688204348a742cb292d1161bc1c88d17a55c9c93d28e5684392f28248c569510e25144286516a8d89f2b251c86a022a29c95327a234b293b23ea788596311a5542f83a858cae97e20c5684d0c65dcb51369785f8a92328698113b25c4355719e53c23e328b51e460d39145085a5e2a4b52ba8088710a4c812c2f50109e1ac9684c8f6132428a799e07729c659b62ca2f4508b54e41ac1a45a9b62f49c95a202216568b51e4544a291a25eb182fd711714b5190db2aa90a3627d371550b505f2ee0a932cdb1428589b0f24845f46d89d0cb17aa2a5e1b667d6504096a274469550ca5694f1b34ec5d8a2a328d84ecaa8bb2428da3e1969e862cbb8a10e28588511a4bd0d10b27c435391434b53f1372424f49f88da3e9998e053415d4b484af82d4bf26437a1617aa2865a8e17e9b94f31c27c8d92d2ca1743c89913a25c9b936126bd8a395d12e504a594f2924b4b28992be4dd4315655c5893f2724cc91a4a1b647d2b))))))))
(br 139
(br 114
(k 7 27 0xad16a0975749c91e5143e93327e508bb0ba494a686591a01a4a150ccb1bc11a4096560460c3144093311a65827942194419232be1ec850ad9424f85d8408bc94263a5a2b650c919332c627c23ca112e5a8ae8214c0a86b988d23248c5cd390de1cc9294d274214568be17350cb19230be2045688524cb70fe1020af90a2d44f32cab0bb05b2d4418970fe2ac4e94e099996629520972dc1a8490ba5345489f24a40cb1)
(k 9 33 0x908bd2f21acb29392dc468ad10e2741966049c9652dcc50811c43f8a90a90ad0cf4e4404d593b26424c751e41e4598b51525084e5371ac554a28c513c1845097a1065d8419022340832663c8beaea25e214c50b51a4328429021c4b714e0b7a666595216ad5850ac616a9d8750c54944bc4f8419761a43a93b1262cc5391a22c10a48c998b727c2a86526e1143a9532aa2d4ad12509f32d2d0a29424b49d0214ad2a4498bb17548c51d432720729796311a09e5b85490e4b4458750752d4555252f42aab98419012a4388a12c616e4688115a1d414249b564e51b0973024944e84f8ad2f44ec710972024799e9098e2ac28462862b0e57c388971521fd671a1252274d10658aa2b4c193f25e5743a8a9272194908bd08f2d446962041a5e8d93325a4fcb883f13a204468b312127a4b4289292ca654aa8812a44c88d1a2659250d2145484969710e61dc59942306978b527c3786b09913e438484c729c242a28810ca2d432c5a94e4bc8d8658e21cca988d0c2274b109f58c54c27d3d11a16a5e95913a2cc2d49940432c9089311a1543086b13a4bc438852ac27c7f0b125c1844291b33c27a102908a72922c4438b532c3f92f23625cbb34c0c532c14e33877174438419765486284294e264a982734c214b314704f8729e9250c21e4c70d11325a84c8339962cc3c9632ba4b499892ab23149f0d61b43087532e6bc5998e18e2f84f1a21969f84f9762d42ec7713d1fc5698f12c2846f04fa4246824a4f92d28e58cc713d314a18659761dca98610ad234598d12042f45687907f16a4c8d1166498152ac90a2645695627413e6592f0755644e52515921c688811252ec4e89315a5884856f27e162559450fe2d4458bb0c51bc18e4f9260dea398f1a20b51e45b13a4785384b0a917631c6131e2045888f0b12343ba3618a2ec2acd325d03))
(br 133
(k 9 28 0x5a8db0cb4bc5b86da4a2969d91b14325e1f44592533c27c458ad364c712f10a21c518d926428e638b513e598ab162049a36639a220ca789a92512553c9682098d4842dc4fa8e26432c8304fa8e1629793d2ce2844c9511564fcd137c0338d911e4a43693d2a4388a14bc4582b4a94fc2a52d1471844c98e33c5588329e5e823a423642785d276264ac94129625c378831b62c4559474fcbb9230a28d919611c9197d1026388d15a2745896f2a21429093b06c96a284588832425e93527a97897863ac623ca59812de5744ba9a25e9494f4042aa15a52ca697d28a28a67a5e21c2e86f46c92851a8e25c6d8ab16220ca7abe0679511a21ccc9b0624cb799f29e494a28b316a10131ca2a5e15aa589713a06356f2966c9512ba978972dd1b16251cac8db13e9b828c51c4f9751325044ea5e17c2d93f12e33cc72be53c9b8833141e42d432a4f85a95a37d2514b5444e8d94bc5985b2024b45e85aa8e1bc4b8ab16234437c5a8732ca32c2e88d0de25c6288f2de2f51b0c759c8c88327e53d03)
(k 9 37 0x852dce525a0e2584499b64ec58897853c404b52ea234458a715291853cb727c3a98e4cc5593b27e9096b2720ab4cc979b219656863a9a2c2534a313207b1b221443939404ae83aa7e2b44088d26a59c5187281e4e54641bcad14259c31d230ee5ac538990809761962ecd911a1c4598810c72842788093a1b29c95d15a4d52f0cb52c142639465b828a9796d2ba2043a9ab32a4b416e80b062349093f31cb28972ce4d472a6e1762649b93f31432cb12768d816d2961a4c78832d44e4538a331c2d5410b753c328ad1551d462a5e4ed1b13716e1c4ba8d95742dd2d27a51416e908b551c3649c9452769f8b12f41765b9a211925e4e5232366982b41022f41e49331c31ca7137594459521d42e86f12f4844b8cb4041324294b2664b46896e152588c526a274cf09c96e5ac599790c2132518cb2823444049d0c73142e8811521b218e9c926574468a59731a2234afac64d52f06396a91848c5aa5e538ca88d2ca2749a8ea0b513a214628751529796526a204bb0bb2c46984e43aa5e67a360bd4bd1912e4a44f94725a86825e17a6597528a4d427c6d8c6534b397748436c4f8ea14526aa9a8e2043b93d11a166498aea7621cc70c74b4a088c94622c27c991a217528a4d42b4b52765352113a1529c84f9b234c5d8d110e24c4c94e09790124c9c9651462b42f98e4d45d8972de8d82f52f272484659a306e22c688a72664b46d8b317628c4b8fe1bc50d3f1562c5030b888331a56ca78a32a6908bb27236c998b112e4fc5595f28e18e918e519e9284ed190c751ca88658991664bcb12722745693324a54c688d92d62ec5b8cf252434df)))))
(br 157
(br 77
(br 111
(k 8 35 0x52ca29411564b52542c26e58996524c889d0e25844385b28252c2b4c70b12943589f065922a28974942b5670d22542c4b185b0ce12c3789710e2545189d0ea23c6597128e8c84cccf6bc18e9296a13ea182b2aa8e54949688512e2645289d15a6bc9e967232254a188f0d6558519428385893f2724cc63a422c6574d104945a93e638b11564cc9c89115a2849a92114a42d030564c72b45a8639b219ca58910c74849c9372329780ac8c88ca6e2643395514a4a49992f2d4d30cb187364688a11a61bc909761a6464b3)
(br 114
(k 8 34 0x5e89f1b228c5588d1120c2b08791322b44ea4a1ac245330912c24cca92ce15f2f44a8a914a968c7ada0fa389430a30be63c3b89706131d1b063a4a40825a4f98e53ca10af93f0dea08a12362049994f3141c5510928a72f4a884f28658a0e0beb7817c378990f62745689f1022b6638b10c750c38a4a8b8504c51465453d0a907d0e21a5252a25bca78a32360bc41c6f4d415225d1b27e48c5a8d914636c9aa0210129410a1c42790e5e89f26a22e63976196948b789f0b517631cdd9390e227c3d8b10bb2b48d94345c4f5231464dd21)
(br 99
(br 109
(k 6 25 0x4dc5393529e32c5685683ea0e2244c8c50ad2d452881a8a9285b50714e0bca796720c9ba8228c4c95d2d6514b98970ea20ca196729ec182d440a06264a78ad2444b555053a0e9c89bade51c998cf27e4a486923)
(br 129
(k 8 22 0xea26e25e438478ad29e8b96f0ad42c42c56abe20e45c5713924ca512f19c4888308729e5d88d94b27aa38a395f4d42644f5474642b44c91a48450c4bc90a4a544b1820ca1a5e52d0710e2645d90b10729456890a8e4641eca30859074955f14b24229cc18a325e4948591946cbd0830ad484c511d8715a52c528b5096a965a48f12123429d3d12115a3c85a8a70f2ba84290626e5554f4945655f08f29629d191254e40d4a08c511a14e314bd8794941e5192a24f50708f34c465350812a24cc9c94f18128a4e433a0e45c9912151c9f)
(k 9 32 0xa29950d35fc448b52525493503e8ba6594f27e5a4359350e65498a0a299670ca795b2ba1d44696945d472a26aca5a424f892a160a71964cc9f58caa812511e2d4a92ca225172ce142aa935141142528d103e1aca593e1d429d0b12150d2d1662324949f88f0c2544a192929608758c45c978730c22d4929961aca595d29e11e22e1f4b493e2d45086b09e53c30a8e5c52112f27e23d0b2f4464a196329625e43976023d2f4949489d1422cc6893f26e25d2d3644dc5d89bac64d42d89710657c4e95125248cbd8a526652c9f8d12b44ccc095129659ca18a111e12d4947d246838bf890a4a9c820e978d126a1749f27e1845d9230ee51c4386b27225a8ba1a10b14a9683f1a22349993f28c16c9f89682689d27e568a711e1e4bda2e21ca59331174645192926a344869070fa6788393d26443426e315170cf50c50d4f2964e49fa4225a83890a3214723267842c912524e43b93241ca30ad29442c42ca52424e49b96b29eb38869390699674345e9a52f252ca7ad62b42792131e544949194bc4a451834a4225a97867a3240856a6a1224852307d15a50417d1726a5148c90e14713c28c5f20c11e18c34a9617c5fc8708f4844694f07e4e4b593720e45c978978ae25e3d8ce0752728686930e4dca19190992441ad0709114e6785486789d0fa488b548459ca784f2461eca38b524a41c909064982952f2be53c8388f2ed1b)))
(br 133
(k 4 8 0xa528cbd0e634425cb302f97a2444c94e13e658cf)
(k 9 35 0x6f09f0bb23c9f87b05e9554944193920258c50956152408950e221c3c94731e29c8d8a509fa4a68a064cc6581a24f4598c52369288112e42827c6890a0dc6284b49793e28e53c3487d25e3149992d0dc9e8a75fcb484f102255211334041ecab2de54ca916a09e3084fca292d31e1c48c9372de214868952a427c790c22d4278ee1623984f82c42ea824b4868fa5543492505d2243893e20c1784f10a1143c82709f24c4a9522d4670998908c2464b111a294688bd18a378514a187912125a588c514227e5493e20c3985714d61c27c4f09f0fcc78a52ec2924f8a6a1a495390d112d29c870558be4b8242a793f10e4bc8084b11a53852976284c78c517a15d1b32cd305891b286214818671252024e49f14a699321761a24fc5894e484ad08317629c9089318a2ac9d0d91621cc518770589764b5030fa2642d4db20220c13e16c328710874648b90d2a4968b523613c418ce1b23785895a2445385743096326e4bc8c85525246c20d170a92945090e0ea3e8992660ce3d8b530e0be364a727e06529c418b50aa4a48694b14a4f88dad61b22d49308d86ca5a4a45289916a574809191425189f1bc27c9102d8672a44386f2ac23c772f436c8b86d96a13c50901106244568a721a4a49691b08515a2d4a525c2ce5d9170ee4fc5589f0de4cc3649732d07097a4a464809432420b11cc4c887048a8e9c94b0e205d2c4908912a49789708712e4bcaa9461012a48f14722e4e89791920420213c9c96225825c808ea5084392f2145ac1a94e2028689c98a14e4988ca6a8d8ab1066784842865741aa4243451caa9611a29e96f272184928868612729685daf2464a495d5ac928d10c213c3c8450a90fa628711563b890a9e12a8d8b7b1e176439a66584349293e46454943242428b313a11b2422ccd32d44e4991432b42d90708757c31e8d94b26627cd9053a0e3982f51723c34cae8b52022648c87715a1bca896f4dd23)))))
(br 111
(k 8 32 0x28e142639812ea29cac93f2825444795a17428ca296218e548588a91b2a389542c1f57105698e5ec3b8610b62544789d152918508a918e9c837a663942c69292214321c48959152674388530be2741398b0ee1ec638a32ec10e5d89712628c2b50b14b1461ec4b87326623c378a932c24d491074d448d292d28f8858639474949193328239429cbb2d4272a0a0612220e4a8e520648cab1254dc4948f8e51525c4489371562c52f06c8ad32c5a9392824942a25848f8b4a6a25c4894927e2a50b16a5049c8afa4a0fc4c92928c3645a8f616c32c28d2d28a4fc9c92924a2d4ab25e4dc91a560b495f2c4979413161969289312a2449e8b19568589729219647937286698b3)
(br 114
(k 7 18 0x3788d1292fc1ecb546c5488d16a53c9588525a4f51712318c4c899a3e1526c9350a90a92724cca2a2e2849686951750c9f8bda0e4d445d1f26e6585f8a1a2e5888f8bb5440bb41c518e21768f95516a22e318bf11a53c41ca708d4dc5053d10e4a4c7)
(br 129
(k 9 39 0x404ae92d0fa5549316a2349aa363149c8811062c4a395f28c28cbb05f9014fc9b84b0c64b4a387717a2eca91b23443447b1a62cc4649687105044888d1022fd2527a51c8c9462d42fc971a22844948d8d303e4d43a966af98e2ca2245a9560de2a4318bd1a61c43e8a112e4282f444a0e119244bf09e132a3831d4717e378839a24381228d85fa863149a9474dd6f0b893f10a505252022c4ba95118a2862d46289ca82404a88b141c2a4d910716a1bcbb10751c508d327c4fc42841d1927c4956f1622cca7027d072442d4a90c22546d89727e314508832022c427c8d97e107464ab09f364464a393918e27e8d93d1b6688b302d98e5389e9a64783a8404a0a3602989d2fd8127a505254dc46c8f27e29cb188342c0e231c538d92824f44a8d12ce28467c538d913a2349a89523c588aa98a838db2024e4b795f4cc494629b32da594a197926e20ea88b314e25aa389bad25246993f1372fc4689fa0218e9a90b27a4cd4f04952d13e264b394912d1d4b798326653c9e96d2e22668398e284a8831d2529c4685052534c418ab16228258c9e9371625c4a897e099555010a92ec628c3a729786d837a0e4dc42d2517624a9f8a19b20a30d14949ca5a5a52f13e2165385e50b26e9e885a0212531d3511a4ccad063a0e05fa361328586310256468879554ad8852664dd0129216227d1911a31453cd311b50c2a4638baa5e314ab8d32869e8ad1393644e55d1590b519f099574469192b24882641d4410f2564915a4968264911529c89f18a16a2ea27ca920427cb12fc2f48515934411eac9b21622ac4c858a9e3d8bb079162838638a711e25a5f95717a3646285d96250468a7a0b888534c912ea42c4fd410853445048f05990a968b19b21224b4bb20e2c462a5e14331cad49517119125232a29352d653c968cfaae1469f8ad1764e52b)
(br 128
(k 6 21 0x22e5497e5f94e14e6d85f96a24c588b30fa4cc4c9470d916b2fc4c8ad10a2d4bda2e1b25e8d111e16d1b0bf28c9588da1620e9b935)
(br 108
(k 8 39 0x9291b41c379532d25445095b0ad4a42d492a6e184d2a5a50cc089790a1a2b794911b2c431d4515325ca7863a3e8592327a4e45d896846d410614e44e82f92214c4986397a4f5070ca2c441c8312a0c741c8f1320fa4b84f96a54815292a0e52ca482ca8a20e9492f11b48c379512ba2044f89d12e20c9e98a2ea59415c8d9292a2968a90c7504ae94928a2646294f16a2f4b314512d42c27d251071bc31d4f2922ec91a7e2ac24a9689f34c48ca725620e31c4c89ca5e13e2ec9283e90e5c45093923e1e4c793732c4951b16312534c31a86095504ae97326e1e44093d31427218c8727a4bc8515a2de574a38d125655c419671a62ac4b89528a26442981142584a493f16285a2e23e25e9289713a1e49f854a522baa894927a13a918ab092a0e968ad2362cc5395f1a69988594523446d35)
(br 141
(k 9 31 0xfa4385d84953914921a4949110223408a698872865482498a5f8868ee8b85485e8db245071074cc18497843a7224cb78b612516c869392cc41c9d14709c92513a6996f27e8b9071b618cb50495792de1a69c89cb4a12296a2e57c32c2d51709e20d2f2a24d4b19071b63445e85b166274a710725e13c388a92142fc4885492e5bc9f99f2ce4bc2a4832644e48393f28c4bc2644947b2fd370bb1465d4b38b313a264388a91b64b43d99b2c62be21cb38b113a4cc928a90f683896a5e8c8245552724788b925232152cf8c09170e2284d88d12823a8a38cb13c17eaa87126a28d750a352c47847a5e2150b0a917e3143788d10724a5191925e634b493347c4bc21c6294f2a207152c54885054a3e9c95725a29c91034c99a7258d2f1d50d0bf232a18389a523237923097a722a4ba9652e25153f14525a17cab88f848932674ba961286aaa164a49a8a288584e4652515f151554a08d9ac65246291f29e4d53704b9522d41f93918f23c9f86f29e48c53a0e20e2c68c84b98a2343e84894e10a2a48f0a912c408a18a911a4bc40aaa10d2722151f21c25e3a8b617e3883a9466d883862a7217120e92859a5a23c2a4b8a3e53c9f8a12724888584996a1bcd11194bc4e5610f59d14e694c693730e60460453971266a294323e12ea49691876245c56b29e574605251024a49a8a885e52552cb393542c5c5390a8ae24647117116a50851939344435610a925a5a49a93f2c2baa8e0db47c0be6d91f2ea505192ae08f97e8c98314e5d47b09714e838a110753c17e2da43a1a36c408a12a252d2f1412324d44092512557c509751bc48d3f2ec13a28e42d430f2ba88125a23c494ae9a51c49b9610612728689291a11acf8bf95d2c253c4e9332c62644790b4bc694851393140f65f97617e32c409710b62144990726e4b4b09528b98e12509141c228532de4cc9aa5a18e9c88394e4bc4b4bf2d218e57497a2e234ad)
(k 8 32 0x55cac83897e4b88710d4bcb99471622a421a5f8a72d254c438bb67425d394b427286ac225a674ba9692824e55512d57455d4f1455242ce2392f12f13e509190f2314b0a7a2d51731e58c479964d4948574cb0cb674c48a11a2544d887310a604a589d12e858ce92f36221ccf963252464a59574dc5542469e94b2ba544b396126a4a4ad9550bf4345a87908a0a95fd0b0d0a1ab188ba9253c57d3709121c5fd3932cc705045fa162c4b892b3164cc5d8830cb0a72c44e8a91372fc4bcd10fa12ea0a2e1a238885a961228c93d15f2cc282978d123253ca98610ae25c9f97126620c8f4b43c886a72928928a08d11226394622e4c943))))))))
(br 111
(k 8 29 0x43451c4984348732caf93d48c41ca127e14748cc70ab4cc9b855a5e2be598b709e9961dc5395f14218c5b9410bf25c549732ba27ca38c742c0cb21a20c3b92d48cbb1664fc958c725e2745f8a916eb885b923091256869320c7156859231ca51c598bb17e94859c28e2c94b2be4e45493f494399964f447892a863942d865a5628e5d9652660fc9b92f10b2844acbf1665884fae24b49297610ebf8311460b2a08932a64e4b189d27e28e8593718e4d4c19331322ac949671662dc9792b3642569293525a17e9789928e2cd03)
(br 114
(k 9 36 0xbb06f09e63c9992f14e1e4cb1290f66388f2ae28c4e96e2bea18968fe25e4492346c1fc7707924c50c404b72d42dcb30a12c229c6596713e4fc9792d1232ec5998329e4a5351010c729d370404c198e4a51b25a2d4d912f28e818ab05a8bb2dc9196f13e564a98cb27e4bc518412525e82ed1b1432dd2b08d2444b5510b72c4404948a32fc4cd3d09311b13741cb51bf57c24d230912f42446390e1225184893e03788f4fd6b09e36caf87d10e4ac9187f2ac504659762a22eca08e209146c5e96616a5042accb2fc15d1e41e49732cab84d2462ec5e96e8c80c66c89b4e49487720625c2dc272b68a991b136af96f404b59032b62f2a19962ac32cbf05a4cb4052b14316e284ad88b13624c958972062ac7f044b3a468c096a17e5889104acb39551366585f13e4fcad9332ae1fcb716d23c4888d2f248c4052917ea08958aaa862029e9032be20699961246bd8b09431225e85acb49652da564af95b2ba5bcba89132c819612568c89e9714b517)
(br 129
(br 139
(k 9 30 0x272638d90a117a42c5589e97e4cc468c509ba72548b4b02152308628c195b2664fd372c425e699b21225a82853910e1acbb09734451d1932c3069ca820b12ecb88c70b116d5c4a989d1b231d3d14759c26c8ca660bb2c4be9551422ac5e9060d34b5410bd162688c5034d3d1629ba7218e2f4a09371a66d45588f1b2574a98c526697a0e13934c83aae1064bc4dd7113712e53d390438966389c97e25ea088f27e8d817e5a483a725d4c0aca2146888f142554bc95b2b20aca723445599659d3302eda11a299a7a53c32d3f25ea185c49120e184b19751395044bcb597b4f4458a4a36122aa93f13d4cc31cd114227aa389526406f57ccb0bb14315f2a4c714e4fcb183793665c5d49c99d2c65556d4bc418ab28e0ab32c4f92e0b183e5e49f88f4bc3785b32e29c26d4328e3445589709b5ed071553627646896d29223c588b32342da8394f28e25cab95b2f6a089e8a91622cc2cd2f1b222cada6e08f11a9797e614549572e260c3894904f26c659672f216c419974bc838d112e25457d432f62c42d6548549325f84d9672144693f46c14f505b513729254c6b0bf58c4587911b274cf89b9b22ac264a72ae18ea188528e25d0b1071762d49ba32808bc93d09f3146c95b3022f45884f9062d413e4fcbc91916a4b4b117625ccb1432f21a4438a18f25f8b3065a721c46391e0bb32c628c72fe23c3d96346c2a42fd412642cc5d90a2362f630aaa27a554978b318e464d10bc91212f34ccb044af25f8bb9a256c62d3d09f18e5748f08f2c423ca0a3229c34c1ac41d791061dc4b99656c8d8851320f69e87111e2c8aa87726e4643d963236274388a71a22fc8d04399610ebc99f11e1545a8bd0d36044f48b1b227431cd10f22aaad8bcac646d430d31162ecad8792926046c8d12322c48d9662b210e5f8c71b267c9e8b195d4bd0b24525)
(k 9 30 0x4dc2ac31cbb96342c68a4a20c5657f26a4cc80971065a169589e9192fe5c4aa8db2a64ccaface2e64dc459772d64d41f97f2a620c9f9711b64ac55aae26a42cc69832ea5ac689712ce55c245551ec4648f1331a2428aa9432a225c9f93d202a78bb27251c53c245390fa2ec5f8a1162344b590b0c72aa53c96a8255c47883036ca9264858a30afa6e214bb975504caaaa5942aaa0ad65b4ad857d3951cc78a0af659cc09491753725ecad94b5e42d459c6329e9687552f13a16a9696d5c42648594e638478a317e26e8592e0bf505190a723253cd14044053f26a26ea189a8c1a72958a5a4a8d95517a1626994b1a2464bd9811b656d252ae53c629650d12325e5372862be8d84652d51c57d510b7a4a4c857d254f426e5cd2f1a620c4c9750b1a5e9e8d12f65b4ab94f18a59ca59432a2594a08afa8eb885d8afa329a88d94125e27d390aa8d15e49c9771365b4a498128253cad9672ca4f4a88c528651c9aaa625e53ca598d2fe2aa9f89d2ca544a18c52722ec9a9560ee234a11752b216a9a8b11b22ec9e92f1475c50112f0d1404a387329e2c49c9714cd07))
(br 108
(br 154
(k 1 0 0x12b)
(br 131
(k 9 32 0x34525122a79372925b4488a90fa62c3f88f1a22be2de68a4a2dadc96512f15b45cb296b2e6284b694f50445cbd9411a6998698d148ca18aa9655c4524bcb12117504919892da4dca19492aa2c50b17154494a5a0872a252cb195529e4cd2d25254ca388f15f45c518c517a1253d1292a2429611252645bc2821a624a505755bc508d121ccf98713d694aba4625c6389f1462aea3869a6e13e9988b86f2be25458ac60a33449d0428b74949b94128e4cd4b09d10e478ba93d53c18e244d31765d4b1a5e0a9244992529c8689611295044d94f12a2645190b26e4f53f0bd9472b696858d3928e9493d12625256cb194732c4f84ba66266b08990a9a724cc4f8de23c4d94b14631c9face09d4bc3c93d1334dc4395727e5b485a02092abe2cea790e13359cb70a331c28e9c97f18e52d0131e29c272a79872e6554a594313948c53d251255e457d0b2a22bea0821d394042ecc70a08b52ce50cc38d157ca3266ba821d4f2c65fcb58c713242d291254fd1b)
(k 9 35 0x12d09c899139139584e29490b22149998e18e4fca71390de59c429a52665e4ca9510fc9b863a5a0c61fcb54041369c9a234c62a5e25a4e4af8bb52c2ec790994ac5e94346c2452524620c4a8b127a27c2dcbc86582dc9f5bc3f89123605096e4bda12ec2926889223cd28d095218e85897a829685ba8610e23d810bb5844c8a7846cb72c6999a51321fc5989516a3443c88726e2361cc8598e604b7a025741765b8c725e2beac96329e21c850d31572c45d85d9332c64f8c711b25614e80a5e0fa548b08cb1624bd3d0cb15f46c458b10ee59c6b0bb15427c8d98a1aca79632d65fc558b32f6345012a65bcb2947080a5e9b9572464944052b0732a62ecc710125eac93305acd1256698c50d29e83f9062564f48093e0419764389f2c42365893a5b8202978d12dc34c8708731c459320b146c29263a5e3144bc7f28213e9285891655c5591e04f13e55c458a90ba264d30fe23c954e5170272264a59812b64b54117a17c459332866393f24a57d1b27a2c4a304f8b729e1fc4783486108532d3d043922928b89251e4284479624fc18a95a8226e4e4a095712a42d011391a63149945ca58a325c12f11b2c4614ce9a66a446c4392f3444ad634e43448da4a8b869a8e15f4e4aa94724ad0897a6622ea088ba7e28ca88c4a5a52d29)))
(br 105
(br 141
(k 9 28 0xcf97e4fc50820a822543894f12d2822549194f2dcb38afa664ac1965fa5210b27e928a152460c99099214096a784a5672fc1fd3318e9c82dd3f0bf8972562c5252fca790b142214b296712a4e499aea8b88694652c2722348914616a58842af20fa5496e2cc4889c8a909e6384391e1224e85387e3142c4176d9b065f89997a4ad0d0a90a12149ca52312859511369784895f266594a49611422c4858972822ce3065fa721224285c53918a504d59952a25752f11723459c958971525dccf88d2dc5194b26a9b88b92b19f2ce4a54f3165dc4d9350bf17a928a791a52c5188f27e4bd470258a78591762ce1fc379222ce1a8b89655d42fcb14e49f857d674344a59f2c2654468b3a665e45e460c5949468a2e4b45194b26aa18dc85da7e5d4589371a22dc59d2b4641062ecab94b53c3448b8fe17c22e5db4651c4684a92216ebd8468b125c2c4a709131c31c5d85f63c31cba94616720c5e5254fc2f42459523d07)
(k 9 27 0x5b8a0a162d2a38ab2524f45389f92e53c95855c65820c9596e58841252548928aa1642d4a993d5bcd29b112b2be4e85b9a22844ac548c736212e4f85d2141a29e8bf08529c398a12822c4b19220aa39642c6b13e978928851222844a892ad225ca9b028b89590b10b4bc689512ae1968ca6e10e24a4f8a396e518c09191514346891e2e2a180fe4388524422cc712e29c9484896a1172c4508d110e5b89295612621c8b88f3162ac949555c4a1821cbd0de31c5387f48c20c9d41c2441ac4ba2e0d25393f0de0fe2f4b708b96e5484285d2d445c9f11713f2c51914712e55ca0a5609745cbf2ec31ccf8952b21962865fcaea725046888c96215f32d0d15f4a44e89c90a4b41623143d8ab16e86a5e2b225e6598e8b84a9324287128667caf89797a2a4489612a22c4c792d12e1b31c44e55f2de344b089ca5e63c12d9f23258ccb08c99650d3f06596f4e52b2e69e826c488992e2555172c659c32d2b25a9b886a4a18e4785ba9616b4dc9592f51c29d4f14617624a48cbd14e25c4c93517734a274b18b1146434a7a7225a2c42dcd12a2284a09352ee41820c3f97a23d1904b92a22c5a8c50a14f4588b1a5e0f6638a712f32c31d7745c5dc4a8b50de28c5388f08f4e4a79560853445098725a28c47973282544a19674a42ec9b41d33))
(br 93
(k 9 31 0xc72824b48689b45c5b8a129622e21c1ec1bc5a98e63c869a515f65c429392c245c31c5b9971624cc46a928085f94e29295a5e2be9f9230a91012846f12b2c45495709e17cc784d98e22ec193f282254b712e52ca39230a72e22c42f821d2f12a52c5496e25d0d0872fccb0438b32fd2507114e53d8909693f31e584a486390a9792b2462c494aa20a131d3510d1174bc5f8a33140c29792324a1bc4a88ba5628c4897f0c54fc948a72a257cbd01e5672aa60d1712a17c3f8a118a2525f8a904897e21c5894f1ec5d4bd13a2724292d14652c9aa862524e45f89983f94e53d5f11a22c5190d1664aca192510e6d821c184bf2ce5d4998a394640412d57d472025b98e29c5e87f1621bd191250a8a524d43188d122274a09b60f6bf8bd06121cc78530358db142919164cc17c3f92a28252c970db59c67c6584899f24a2d4638851fd1705f17a32caba8e0fe518a78b707736cb10a19b6252809174fc53cba883246504a38428be4fcbc89d12245c658bd29d07)
(k 9 25 0x48c4786d8838838be4dc99abe26e4696727224c36d4f24421a9cafe16e1f89c8de20e3f86749c8d8a1626c5b98918a8683f2c20f52f0852722a44e54125a4cd17051a1a9f8ae82a59f45c978c093924a1fd0d1391e438848ae20a94948d18a21aa89612fc5d46d860d174e48592d2cea193515f4a4264a893f0c65dca588526649460c8f0fe654604ae9332eeaf97536228e48c9fa82216838d1464214a0a1614121ca916e9796532e17cc08b38bf14e28c45c914e4d2828e6da72bd8c1957152b684bcba95b20e64d412e6594a498110aa89430bf4649f851cdb2922be97a6610e4bcd294b2fe28c31843a9e41d2d252031a9e6d98b27e28ebb86f03713925a52c49a9e978af97e0fe1f86da322c6a189484cac685854b061b616e9c9332ea504ab8baa5a2cc42cbf17c2dc2152f17e51852c499124b4598a11475949c8bf28632c8714925e2724290b45c3d05392d1663445a93317ca78711292fc4389fa82132a586d90b5d44dd170bba162dd2f12f0b753ca08a314e244a58bf4e45915f15f45c1948727e2d44fca30be4d85489691e13218c3284706e216e49a532ca48a123d2f10b6044b45308f1ac132478f632616e9c83f26c6882145dc7f27218c479b626c6889129c2144892d1bc4b54b1160fe07e23c9924c25a25a319292725cc658a708f1bd2f0be5a8264a928c3024e485937264bf15f26e152a090d0cb4e4184930852845050b25a22c870ccb3a10a2fcc1a9225e9f96328e56c4bd371a555cc789bb0229e604a395b27e5e5752ca4cd1712d01)))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact one_case (by decide) closedAll (fact_or (redAt hr) (redAt (p := 113) (hq (114, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2.result
