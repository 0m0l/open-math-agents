import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H3`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 6 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3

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
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 139)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 103)) (Nat.shiftLeft 1 95)) (Nat.shiftLeft 1 91)) (Nat.shiftLeft 1 107))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 116)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 103)) (Nat.shiftLeft 1 95)) (Nat.shiftLeft 1 139))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 133)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 139)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 136)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 139))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 142)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 139)) (Nat.shiftLeft 1 136))) :=
⟨(br 87
(br 109
(k 9 43 0x182224b0a424ea9e499352da55cb194d2b225a9c92f23259ca18a72561bc439411125a85ca3a44cad93f11d2ac2248d13229458853911172305270b92424b498a66156658b3026c6588b0b61dc4895726a57c21a22938732da58c5987f26624cad96f23e4c42ca3849f93d0a6326989a61a6d497d06d494438a91564bc46888a42184444b12725a4ab8911165c91d45449cc912951c6a829d4f13a5648c9690ba4444c8a511a4d49c88929a594a59430a61dc598c919656ca391d1824cd0d12b21a8d88f97a18213326a4fc9884911659c8f8bd2264a4c11422144c89514a558c91661668d8e129e434538d513a8088f05ca2a4649292d09123c398968b92143c86d10125a5e88a9a61962c44947f0a656c368d314e28eb09152a44b44e5250fe51c13265a2a4e852d2d22227a8aade13a2b264a661962e44396322a29c4449d2d42724ea4e046a3e4f4a389a9222a4969271a626d4f12d11e8c933172454d51470a191a6486f152464cb93d23e4cc5692f0a749c5e87300ccc94c44d9412e4448b514134c888a19aa13151c558d50eeb196f4842d253cab0a61dcb7959282262588bd131464969212b649cc112d13924229e9294e4543b8d51828da0614e0a7a264855f26a16c44d0d47cad86311f35447d2b11f22429c589522d45992523234c8888fa2a4a434c9b13a23ceb)
(br 117
(br 131
(k 8 29 0x354aa88fa6a4bcbd0a72d49689aaca18c4488f9824644b49ca522748a8d913511259c8c8bd2b64ac819150c62c45089a91661827c9a8774a49b0948d50ba4d4958952964fc6c8ee26c378ab03665c8691f0c65bc5287f126274588a934c0b6458378925293513621496a72144295590a54bc2945d1655c4ad84d43b92f226564aaaba9f89c9261162e69697d0c2174958913545884d9c12f4b085754f14f4d451cb14540fe4ac8b30e1169f863126584b892f2b62f54d06108b4a54111f15d5949796b2b256c6a9294644649a83ba5aa58a395b1b226cc097923e594529592722f4a094d59c56c2c25e9472b22245894f4b5031552a4c5)
(k 9 32 0x5297a12125a4e4bd12d24c5294d2aa4943189591f24a6288f0d91dc2f49b0a517a51cb313e898b785ca3e1fcb69490fa26c4a8a54d429e6a93a23a608890aa8fe2346093911f474a08d511e3145496224a9f96d222898bd29a2243549d12655ca085ea5e52c8d8564c54b411a5853157c444b1125296504af91151c47d1d2924d460aca0e2314b504e54d12a2743b89f222898d5132474ac862a5a18a979311524d490a3224a5388f8474c14d4c695f2a617a95844cbd4b45c95d0bd46c17aa79660652f4b12962d48c92511e26c4ea1a16a0ab2949789c895234ac89c8c6604ca98a50424d4714e47c4f845a5a11ab687726246c9f9492424d52909aa228a88c827c6c90d1322228c92b0c61c4be94a1665a88b066354364bd11916c558c14d44d55f08d454b9931162314c307709a91a5344d8534ad8a9a7e156b197a24c2145d16351cd28a9a5a62a6247c598952da27c49a6a534388913426345495310a2b45a95925a8c88caf223e4484c4c527447c991391352962246196713e5e4ac8a90eea789d2a65289f9470ab26c3b8ad11e5044eaaa23ea484d9192c42828fa4244408b11a224488a115255a3e2cc2cd1914b29c4e85cc5398a4194d12e54c3543f88330a5e44b9552625346f0b329618c309692a61944b92d2622244fab61aa4d89317250488899495030364568ee5342f85b35621cb789d23e958a718a26c5594f1aa294498b112a2a4d3))
(br 105
(br 129
(k 8 23 0x588589aa14ea9b164bc9f94710718a47c26cd516226a265012c207b315310d5162484b914ebd8c30a12641b93f2a6404cd13131488866a861474849516224c2c44c91f2d4528911522e4ab0cd22251c455352f64e44891920259c9292116a30d4b08f8d52e48318b49c41c51cab29eb58809250b14c41b87926a1624885722245447c6d1013349092708896220228e8896a2de8a84ca3e27c454ab15d2949084699a4e85342449094a4049d22a4d57d0529226285a93523e10e0ae4ea4a24a9689a92d2d28a815d01484bb9aa14a464809112fa0fc4d86f2c215c9a88d0994c454d211225399614e1aa2c4b51864c4528a39723344191126a4851b)
(br 134
(k 6 16 0x692844893311547c4cd7b14b29e95986162498618b127c454b923a29e8d8a909d12947c9590122a46c4d88da3a66861911126474be91a09d334cb13315227ca5)
(br 128
(k 8 27 0x2148e88904e8794549f12213e284d912115518a4549093a9386c9151b45684e83b9564c85752926249d3304398a8d84489f2aa22aa792123a22a9a8bda0e0eeac9430d922a4443c8ad12255cc594314e1b49988347cc30c322a314428cb13a47c2749f18c22a3b8d90fe2b43793f10a23a66888a363982896a0c31568a91d2ca2d4b118726a46ce10c1890865a4e29e8da8e1fc244a70fa58c4e4391152648391f08a98a618538be474315350612844acad1dc5ecb111527232c4c93f2364846f06f2d4999aa22a49a0e4ac2ad1b29e5641dd4111227c938498909565643f92726c3348508d4541e56126a0853148f88fa426a81e4c520c52c6294e18648846d2119a1fc8a91d2d627cac942122334ad0cd3844c8b119526a2ac7096a1566c8a08e11aa27c6c92122a0925893a4a84d46684751553c4a95658c9889b16220c938a71c211a8d88d98a24ca9)
(k 9 33 0x9082c4498a71212252912227413a90996708632660f68383b95613e1c2264468a52724949093a1b4384892fa5bc4999a13e26c4988891a2445298a13a4cc3993f18a2949a93911149490a621321cc4e8c513e6c8668b12aa21c4693924a4a4b90668b118a27c5a94b11a2945c92b19629c318934a54f09f20e4a465a3213230cb6827cd912926456a6652c9e93f2aa4948f8ad2ba50c4193a4845086191f10651c9f96d2865bc3d8fe2244fd631312561dc9b0c30fe8384c94e888a596a0da29cb911f1864d54f1261314cc9f98d29650c6c8c3a0e23452d290fe17426d4f2e2256618b5126588e1454454559690b64843f9aa1071b226d1518a2442e5390a74849f8630ae1fc558948c5334b78a51264cc65a3a19a384b28d91621728e8c51aa4649295208a8999470ba35e58885136a985331e5f4c18a729231461a221864c5290732e41cd1913e3b8b9a7e06d4a49591526a4f56f152222a1894a9e4bc6aa4e0a716222a619471524e430d2d0ab26c29d6d0ab1126693f242494772e6294a791d1268d823e2d5291265b4488c52ac5896305a91f1cc4e9c21c24d92b0ab2968c8a5ac219a30d1d0cd1c20b52acc323a19a628a78e1275151b20ad2d49aa3649c484cb26235495))))
(br 101
(br 106
(k 7 34 0x1840da0de1c4549412028f85724ea796905723e5a921019a4eb795b1276244b8629862aa5996132659c2c97d2825c4489490e2574b294d404618c5152454a589551c2be908b146424438a6a23e24a62851cb146461941242968aa9014cc2c41dc9d18a20d7740c5392921a47498913)
(br 114
(k 9 27 0x4285494f0831526c8610773142a4592342624692a2e212e9485125a254209212da564890892745a83048d2664a4ac86f25a6684ba7a112928a688d28e2549e92d22a21c90931182274911420a3a32948244c14d48e8b519a28413a23d29114690afaa626a52d29094a4293890837a628c844d215bc1446cb261292257d1195844c4a909d06e26a5f51d12149c989223342c24844d09122420916112244a70d90aa5094a0a144c29430a3a8684d44891e2a63890d1252744d529044ae240cae92525a58499927464244ab12918449c92849c412dabe9572661bc6683654f4a4b492d1334345651d26aa09320a74c4a68830fa252388a11194842a894892194464b68e6232ac839ade57c18d6117d2ac234978a12de9a84889e935464c51192621f45095d26aa08a98c54b44f454c9ea422423696112f262948a5a6614d54c912be14f464949215bc4cd2b49d2935247ccb99f1221c4329592f6584b494f2ae52c54d432564d412e948aa62496846929464af84798a2ad1315f434c9)
(br 134
(k 1 0 0x101)
(br 129
(k 8 27 0x24e4bc929431364549a8571922649729c54cb104796241847b36047906588ca1532c58714347c20cc514722aa7862a020ba1192722a4a1ac2aca960b10b130c3488d584be92157c23ccd0a78538890e26044595930c3145394a2e630cb109e8a75cd2715913553c9699b30e4644392124e888da8e6242444831364789f192b785f4132be86618ab0a9e2e6648a7a7e5bccd9870b152c808649061a32de4b44d99f23e27c914542549708d1364652109e91f232494a793f0929894a16245452a662325bcaa9312722aa3148c94d14ebe8b0852a429e8889732f253cb78c5232a9858a4a24a5344fa5a938b9911052a429394f10e4c4cd2744cc528de1192c49a9150ee18299859cc52d22449a9430be988a7ade47cbe8a10911332c4a911f4942545494f26a134aa92f0c24c48f9252d26689a849404274244b127c23466861484ab)
(br 108
(k 9 31 0x484ab51c14a2a4ab2a65a45bd650ba4aca192f24e22c3791a12a51cb11215ec98a8e53c6092b2f62d4ac9530a549c979312820de62919286494b28469192c5290a7a8e21813931252ab8618b128657cbd84360c4e4aba3e26a4853f11f2528e8296588ba5049c93f18a4d52d09a9412869493130647c549471274949f93224250430496a5228e9f896932595610a51162b644cb295923e14a98846a7a5d492aa612a9a89a96650c16c49c9aa964f49286f4a453c0a29396d52c2356f11250c4884a5891355bc9514b1551508f0c34cc8c86f2be14a9398a13d65c8f97b2d2504af9432264cd3f04aa4e4c49593d266116b78872b6464489610de3152d0b094a0ee2943795b2be66a420ee18aac862a6253c2fa468552d21a45288929a4f4a0a7e0beaf9252422de898b6a5a2668c8912ac24a9387126627a8a88aac260c5383127e1b4454a692927e2a61228ca5a4a847abe2664548b18950cb144409512d5bc4c89710e29d272da1ec9e97d1568884b2ca0d28c8c511a1254440ee939315749f9572965bca50cd94a90818ca54e4494a92742da468990a553410ca38a71dca095926227aab86d26613a938a088f2cc17d2ac7730c4f48b0559334d4a696f11522d1123a8084c94d2822941c88a8668412b2559250c62445889d23209d314a1a4e2944649eb568883b8954844451f2ae1569c850d3f24e15d3123a60c9f)
(k 9 40 0x22a1c227cac96526a18c5989526647d291153248c92d12754c6284a4628ab4543696d226294b509727447847c52847c9a9852be18c54943484ae87727c9f96944cabaaa49cb395f2a653cc69853025d4ac969286574a69495e42de89b064c424261a8e2644ad11129184b295b11313a26ca5a4a1554853d1272529689a8da11e5a8888aba5260cad99f31a4fc5a91f0da16a4798a13a2653308993a55888870a42594ac85d0de63494862a664d4548b52ae2251511318a8e80ee11aca87116622c5494a2ac1443934a6144d93110a9085705518462975147574a086f16a594224c286d282575592221568a8939154745bce1404cd12929c4444891f2922ba4f44395322cb88c92725a43696d262474469570ee2a48089f2c42424d44a86323259458a525a4488c511529e5586d0a99292d248515122154444a72724b4b691914a44cb5090a5256c3693314e4043b88b2322a4468912da4c48e8c91844448f11127561))))))
(br 114
(k 0 0 0x0)
(br 97
(br 108
(k 9 25 0xc998b2f65048c92f28625227257492a425844a52715f5bd4b2ca4c48f82aca555c2c255a7e2f21354e56f08647c318c523257d1d0b29294e52b05592aad89084a94329e08d1329aa96559310771ecc18b7a3e2965bd5b1295944e53f1354744a52b0e424aa591d5641275652931e4acb49252329689291912752c4953f25a474ad91f54c0712f41c5212ac948cd182244508949622644a52715c4fd4f25a2544b535242a591b1154c499841a4e26624e9689aad25044c89f29a9588992b12b52d8704d51352c52d1b23414f44c8f12920d6d03148f26aa582b07618c9886287f2cc9992713e19849d4b33e4f4989872a65b44ad6f2b639820cb089507659c8f25622c9e95b2665f519093a9623c25825ab64b8958972528f84d4a3a2658c9294d2625049e893a7e4548f93314b46c5b1af14b0fe5994707356c9591f11244d4311518a53423d3529e11ea59250fe22a9484794a143454ad8bd2d2534bd9414fc3884f57d484584c2a260c544c9493d26227c48a5a11e47c89a322568d956888419192c65bcd788ca4e24a2f42583e106cd89707b4c44a83da8647c1994e12d16c4595326620c50d3f2ae2b6b79150b994322cadb162ae95812511315071390ee4f48393111a4bc8f93316313917a294cf9692828f99330e5cc3f88308ea56a584198b03a0dc3b9614cc52c1453350c51c529612965bd2104d56f4e5132ac0832343f956484898b096653c8385b56c53c839132620ee958990ab444a182f56f18a8eaf655c474b692f0e24844496127211e9ea362de46c46ca549d01)
(k 9 33 0x4447f11e5b4af8d51421dd1511b0fe5382448fb3e5a4bd9332349e9070c148445490a3a4c43885e8156b191a3551520e23c8891d1115644ac7111548453a0214e708a389589591b404b526659ca195349c8c88088b44c1744589f2721e4c50538690aa4540aa80b7a47c44d072ee14ea792b30260820c7f14eac91d2623842ad6d232069444c50e11825b51b4a452812a1cd5b2244d54b0710fe18c4695322c328ab2224ac7089aa4e2cc11e948ab08d41ca99270c657d1505a45a8a14d52d14a4450d23611e22650d4b22a57c454ab2b64cc44d2b12b19256c9991146c4a43ba0e11a2223f89714a598889c2435010478ab4449c87f2b25340b64aa5a2228a87908d8ab25a4554726a4c44b5114a41072ac8d88711e8896a47446c2d94a10e708890a0a5289825a889154a49c85d2e24c44590127cc53341434448f855a022342d51b24a31e86a2a324384a70c12228384547087120cb394f23e41c6291d11a14c3b8a71223246d17a44c8c8a52c43148093308c8c21dc086b98fe0fe2b9a704c4bd222478a52aacc9cb08f5bc9f8af96d2aa444beb362b29988face2621c48898a2c6dd8b1aa65585316622aa58202a591e4c4a9ac218a31622c7f20e59cd509a831a2a6249e91913d25a8c9564c4309150ab4d41d9012de6bc318b48be60d1f10158429b162cc23cb090122a0c92b2c6a3e4445a99f3141c4314b31ec47d0711918aa994753c2025585bd0113968c4e50714b14cb98b0a3254d4f5ec11611f174a39312ac3098f2c2156838c5a2229458c9717352c255a323c2984791a5882e60fa962ce0592120e2948f931266538464b0a9e1212d24f4388c110a2d44894116251c808890ca24259a964cc8f89715f54c7b26241c0d83b56c29c969392424949892f27e66cc393316254c2f8772ce2c28c8a9a3e2b2558c5a0e68c1d8e629e4449695b14f25e8a93d24a2da9a89713d66c4f5311568d851d1b49d03))
(k 9 35 0x1a427c4451b36449aca2d49c89ea9e184508a924e5a43f853d29274444d909325613e989592aa4e4978a14544a54d05724e1268d9692fa9a8529270fe564bb96d0e2284429810c5236be9472be5a4a08ba2569299a2524544d88d9b2b7853c4452727a1844695d27234ac20ae22a9491b54c2621b246d273153f1290b093a1c453d1b11e21c3095310a628a14b44e44051532432480a1a13a22a234b08550d91c430969122564a692f2821746489b24c9f8a927249cb902da24cca8b54049fa524b4af8712fa494a08a926a54c494d91726688b19226c5384e9292725cd152364c52112913533657c968772d254cc48cd27e12953c6493925e124968fe2a4bb901434a094d242464ac83da4e364c112724221a22a3496d27a2949393546ca792d27254c2e8651728e85286098a25c5489d1554843b84990e14a218628c124218a8e93f11e4bc989252aa4d4ac8ae2429496912218a3f866845a52968808a549c4756109099a32846c932e44f8c914e70899098a2247453d271012ca2d49094125653c3292d26a608b921a5e85083ca4e6a8ae8b931a324b48a904596553c494d54546096d1152226689e8c91324452d0aca2a9784f5433064bc9f89d2ca56c3fa621310c2629691923051903555b1ec96a8e22a3046aa422622750103548b1928085c98a27ca389d49c57c2726489aa22628a909d3543250104e9aa504888930992f4b50c930411a498a533490a3611519a66c6f14f2624e8912b223c5c936818a589484450149c9a96525a314484ab93f11aad8a58c554c54d4712130a5a4ab9530ee49c9f9b2668870933042029c927182959610a59b221cab92b24e1dc9f88b2e412a294ad92b364bd13219a6484da1a35513)))))))
(br 83
(br 117
(br 131
(k 8 37 0x4d52d23229451c61a0654ca588f26e0fe30d2921618647cb595b15a5b48c9532964dc94a422524d85e91f16a1bca59374cc25c2188f58c57c9aa2a3023c8216a79864885344b94a6c83f88d2324e85948f8c12ac4e94113545425a23c46947272558952c43546f1262143c8d91222d453c204c11412745a837a662664a8d90f258d290da1165e848a6e6284f9350de47c4e88b07226c5e8c52e45484d4a3a5a2042a87d2c25240b90b066464c12aca9896a964dc4a53915f1b44a54d085454304a986d0f25348a96d1444b4d510e22a468968c12924e4aa9622324885594229e5289a952264524b913344453c2951f22a1b4aa87f25a2050d1552b4094a5a2f93553c9c98608f8814a4b58a50f254cc510a21c8691529236442c93152234314b11322b45092a12a47c3b881484d3)
(k 9 44 0x7f53c12e619128689f05ea1a8f82be86a3e6d85987713e488619114644e82c51f1724dc3f96115a27ca79472e669869886a6a8a8a794749c2724d4ad9592c64849192731655c9697f2e6534a794957c9b0b32a426a6192315a4848a95928e2f4a094f10a6c851c6994f23e888a3a4e5ec58d1913a24e8a8db23a26c54a4a16626c6c96a23253c59a524c46a8c514f09a8771725754f0a52ba699692a624ea39371825548da9253424ea49475fc9994124224c5e99f0b34742ca9babe2b222a4748126a1652154715f2a6585210d518a3788d9260ce4f83545e98153c398ad2f626d270bd15699a6216553cb089b22a27c57c47a668684a44294113a3045e91b53d571350c51dc99a322ba8fa162c61665e87f4c4b89591425a4ab94b24e4dc9c9472823644e4a553c428970bd14c4c46f0bd0f6b08a91252742f52d1362b45044d98217353c790a523c438628bd2de4985ea4217a4c8b11254444481dd351b22144b8910f22a4ad93712627453cab93912254c3a86b294998ad222265190c52225a8504c111f2f49f08d0912924c48115a1dc27826a279222ba3f8b124e564a093928e1228887b53c4dd7f13524a9684485e1373643f17a1221129a8da17a284228c517c14a3c8911564f86c9251cc1ec2992e18a428a79826189685ea6230c2752515227c4c91155422c4b51f36d03))
(br 114
(k 7 22 0x54cc53165949a90b1322d491121474474b097a2be11aa792f16a5589e9191812ad7d1531568a8a99411f49283d8c95bc2ac242939224e8a786329662c2f89928642c938c14a422c4e94f14f266558732de4d898894860a3a8c8a12164944e89b2de264468c524e22c5a90e1824bd0d0c914a2f51f)
(br 105
(br 112
(k 7 29 0x27a90858ca5a429b926204438409861dc3c8892ba1549aa520ee47c8508155c4a56111a23e4a840942264528484c12744a4cb021cb54a52712d2a42b2608930ee30c979372c28584d4c335425e9e90b15232c949270ee9284b4c1222a3861a020b51829689ba4a2a44a8a52ae25a6a96224247cb9)
(br 97
(k 9 32 0x41d0722a4649297d2ca27c4b47f4a49893d122314a397f2022ca9997314a134939431252024b4be92f3264cca3a9229e29e8a9210ae1cd0312f21a9b84bd3736429e2f9012ae1e4488d924249cb797320627ca110d242b385bc7f24259d1123e22a4049288a902474ab896a0e23e50d110851b241d331554e441c8188711219c50a424bc4cd0d0aaa424cc9a8251b2434429472541fc40c8521a4749c83faaa4849f06c91d0b1454be90259440d3518140453d471034c4c113526628ea790116348498a5222224a4844d21a4e48092d24420636442ad24cc8892f2ae1824cd291151fc4cc8189540486899922ac82045352140c949332be474979072724948694a5584dca392914229e40903404b39271272824749492d24a4cc4f1314849782051543440ca526a20c88a3610a4541b4b9921060ace9391d28410a49c6d56455ca4a0e1595a4838ee5945a44053124e4942052140c2049aa6e1151b547097ace5249ba660b153c5f492a92264ab8830d64cc7f1211aa404b292527a5b4a094f2b24748687926e21494a3e2423542c47f26a4889491f2664649e93120e3548e87f2950b)
(br 134
(k 6 21 0x2c232c4d8792524bc8f8a90e62e4838870b953c1b51506d5644a4ac8c129a5055d13a22a5a9111332944f92d)
(br 92
(k 8 31 0xee2ad1f2ca4d4a59390de9987310e53cbd86b0c226cb483643789b1024cd072aa1e45cc43a628a82493a222488998d52725a8999393040b14e4a493126a5ac378a5364359332969492514922247c3c957122364359710de2d4608da19f0de4d4b2a2a29e1b5690f2274498b526e244ab91f42c47494a5e18d57c4e95d2825545a8730772be6a92906f4544386ca5e1b488a4205353c888672de2169b89b46c06f26aa49312668a96927a2449795d097a16908d92de304a1a4e047d332868a94d2c65c4488c09562364e90726e485111154bca79b6052a9e47c8aa4a1d4b08978368eaac898a6a1b24292713a14a5a8c12ae162488a78a523455485a4226a53c811355c42d54104e89e4c91140c2ca2be53d4916a859573025749c8d918225e9091f20636ca9)
(k 9 33 0x13a2ae2524cd1526e29a9c888a5a629210cb10a254d9099a025487308b206364245010e64a4b104d07c222b28731034f49988525227a9c94a13e17c9c86f25a4844291926a454a09822423049704e81cc874444d465a524f87252933a2344487d1b22844e876062a584b0d6608cb0b52c45485898a0a49364855554c8a84b0fa1029a8589221968889091a16a2449d12963c1e44eafe1aca5a0206709e629320be8d821cb1091314d512536c274889391aa262a794a0b5444a682450128e6592d2422549293d0cb25a4f4929532c41d4c157c1226288716a12c4c8d510336c358de9384493d22a97827446a0651caf8d52d218a9c92d1032c499915143444979211fc3641a4998811561569b98a36c54ca90b14b45ec730ee29e809211aa3049491547c196454354b510116a4ea4e22ab085aaae27aa588aa522e64a4a096929657cc102454f49d1b266464094a4e6093e908628c14dc40d1f06a922274629561023fa1641c1cc1cc21c8122a608c516f3649784bd211b28391f08a84398a55a5a1073653710b27a20e90860a6e1626592205f32c4049123e5bc979654cc23e42d152424b4d50731212ac31a72107454939331321d4968d51333149b0a103b90e7049b9631622652d14f3646589f24e48453d0b29647c99a5229e29e608ab07d42c548d50921822928596229e5088a9364d46d92f46c52925474136454c126623a8589f2de49c24e1e442875126609294045291f073444ad)))))
(br 142
(k 8 29 0x952fe4bc49d5514a908859222164597517558424d6f26e3545593318a53c86810b30cc08fe57c589332d624c378d93046296f2ea4bd1b11e47c08d902618b11260fe50cb293526230c9103f9664f8490ee364c1045a166286f1aa216659332de4bc4791f4541fc6088d8558418f64dca58732866c9594544088f11a2943c8e121626c2a91b25c45493a6a1824a5570c12f4c31272aeba84b92647c2443b93723e26c8aa6614a4286088722c6a84b82f4c111e53c73116434cb40442c8fa0e20e9c883a5a24e2a63844888f2c2659992c646c9c92d1aa41c869250fe548db)
(br 108
(k 9 31 0x22262891888a4e8186f26e2145497509652c909270ce275272943799624e3f9630f60f6ad89aa3624e90852a96236498b10812365e84b0bd22cb31271669488d90e2062a41068198a5c81fc19c52cb922246c19d632de1fcc509e2c4bd865a4e18c58ca90cb46449c8740c44a4a1661669392e2060bd1725289d2cc10129442a060d22e42a96f09e185113142589126621cab09106732d2d07724e25c488fa10e232558e60ac90281927152404508105312444a85d16225c6588d09e1fc3987d1122b51512712e24c558ad1122a43f8730fa2f45896a16752c6584b8a68d4a324f49a8a124a6acaf92f2a6a58671635ed271114dc25cb904b96f52d5b097014d1f31e5bca194b4449689f58cac94f18a154ab13703fa6eb68632664a44f55b242202b1894a5a59c9a92f1424943992746c5d48d824a888b1282534154a50a54d47f076464658b091b09f4dc790c52444d498aae0f232d7353c4945cc929412d24e4ab9152f62f6244a698b26a17c39956a786b14f4bccd8ce1a331656c9a84c996a7811d752363386b0c627824a558fe455591332965bc9ab560b91e49716114f1222144480b10e23e8c87b3561dc2f91b14f0ecab0da236398c58d618c4d47905984d46b2729b8a78f61668d9610b9a9e4689ba323f8732cea58464ab1664b816f494a69152ee27ca398f1fd4b03fa6a9b89756c0431fcab23218c3987912e03fae6a79a32424642f91b1eca999b2fe56d7b58c4d44b87b49d0330c1968c8ab236186245352be50c458b92b24b44d51518a1fc949820c527a4bd5b1424b48c85f28627c2795729e57d07)
(k 9 29 0x9111e4dc9488897262849c8f32c14d2448d8b540c9a98a13ca08bd2a4a59572664a52d10321c0b31362f4468550f652c3485f40c8f90726e628fe1964b86587f25a4dc439292369090d14b1cc2e4d5040d2736c4c93a324708c308a92d0c656cac84b2329794f21a4a43d8488fe20240cb109b2362442368089892a12a948a7a2a50d2f03aa2a3f88d88aa6a3b810294a164288097b2862048584db02134bd12f4b440d1912125a4d4a788110b4555f11b26e4544295b25a4856f0a9abe2b28193741c59415546c99ac6a48a117a08426899a522663396f434c30b91624582450310e4049692921a1b45a9261bc4a4938bd31e42cbf95f38413540c52d371362be1d8bd1061023f9862c43d8e121a22c9f03fa16324a790d2523851f0c913142c8f848a9e2c42054b1275bc30c4da0224e564968c54d412e4e94f45427c8aa522524f4e10c32424f4ac94b2d6554b79291c29b90d32cc104b88589483fa1a29e8aa362848f9864646288da5a564838cb13e202172908c51214d45a82692281826cac897a2a618913021bc8c95f18a1fc4bd1b4cc4356b30412c8b1b65583785895332ca5))))))
(br 109
(k 8 37 0x25a3f95613f3049e9672fe4349195726e6989912251c568a51aa274818c90751fcb792b1061ac498951222a51513a2649b9472664c42b4e12224348d8d514a24e2868196a2626492e22a59893a2604ea7e44cad9365c88f1d62f44fc1425589b9a66048aa4222a978d50ab2f4af890996274ae9392da1a698869ab2157484b30c152c2ac699412be3249b86b4cc1fc97a0646c4785e94a3850102629f9364dc8884d8b33ac3ad1d09b34c2d4a512d41c479131c24b8b91965882ac69a2a264899111622f4528e129640c5a98a05092f474658b31aa3245e92e4b434d1b13a2fe8994b206314938e114a2e4478eb1dc4a54f13f11e24d1f)
(br 79
(br 105
(br 112
(k 6 29 0x1062044287106095a3985aa3e1f423856a7e58c298498be1263b88d13221c488b798642c4a84194a25a4d86191209b4b5390b549c1fca10a51825884d952404294cb)
(br 101
(k 7 25 0x2322443652910a528912329392d0874441f51f125222328570a9404a585299a252464c110128449866a2a02ba4e45449a024449b1013540ca4545099a19ab483716222442c808fa26c6c8572ae55825c49cc127e85983136244a591f1aa14a669371264b51d1311032c4474ab4e42ac93889152294355314844550d)
(k 9 36 0x90a0218a2b4364ab0cd304bd8750b68192922a354284910e52d43651d0c11868685a8c325a9586192144414a30c948908c32ad8b27e2f65bc6293f14cd19532564750b0a114a3d84896215608f8fe22ab49111014acab1120a62b89596942c15c6d10b4845dc1598367c8699a12b4440f9353564348083b13742c338970da1e4c30ad18c08c4303795a4980e562d0b2565684549695321a4e4cd53c4ac3b0fa1426c8e611f21a6192d1024fc989370da48447d0330410d4ad152064846196d0baa56dd88f93f5cc5b10b244244568f611d26e629623b866822cad12a224868911620dcd18c50a11ec54817d2142c42c9910b15615255ccd1f51f0c52943345591150c22c8932e2941c9293463143982f30e18c2793f0b666cb987f08e1352ac94a1650c88a3e454b797b30c342564455112462944448b29e0be81855a1a1ec48a3e156178489620ee42c8a96f05e50cbe9233043f8a614a116618d92d4b5862a96b188596149c2564049c9153149f90e10b29425647d1124259c9c8cb98349cc30a54c43149d153304294b10811112748192d242364619292f65b442d3130643830d1d354869062225746c8b10ca5349a8d524a5545292922a75831501186334958808fe1dc4984fc22a30c3a97127a534d79554a48098b65c5288918a2c42ba866acab8912a6286938eb444978565550d50843c8a523a24c75ade24e222a192f1523ac61939242b385aa1a15a314528b11223ac2149396aa78b7880a92214b38c51266088895524e534a78d523a4a52d098866a9e4d4d596f11a54cab05e584394b11120be2b8c107f27e618931153545284054324260d2740c9b)))
(br 101
(br 129
(k 9 33 0x9fa6a2741b922558850f222c1225591e15c23c48a4e13247cad8a125c2741594a24e10e5283711e1743788d0da4f48a8852ea3042f8a10f22326188b54c11126254ca509e4d4b08993641224e88d2cc1b848892454368619162142b92d1626282949d1f44d4938ca27a444378951322c48c9432824d4b088b1822224d43053d0d923449c230b317ca195b232488a9a421822748723e24e4b84b8fa11a5088ca62119304ab1274b4811812f423c4e8628859012aa4d4a525a9388d17a304908ab22a284a90b11592626198335656c30d1f0753042b6a7a7e5bc4653d13d26a888564c552c969214dc4d45491126e4644298d0c310a49d7508f152b495508b222ae86194218690887080a9a588bd0ae1b2558488a945496ada090a02938a130656c608790ea4d82450b0ab16c2392d0c62a44489b09d1521522d88890149cbb89b2a6214c54fcb78572ea5b4af89914211cbd87523e2ac9388d22a54c4d90b20207c4498622242c808572a6454428895a421d570b31b40b66189d2ee26c448f213f0ae94b27e4dc81274c510e11a5584891226c494850f212a36885ad2284494a90a94b4ab855a2a2220c3a6e4c48a8ab444928472be1e49128215c429570c649c9689b1121d4809863388889b85b10a55ca51362243687913c57c2f8871864b44d8a94841123643298a5749389b0da55c23887242274969150ae264a08a122c45490982668d5)
(k 8 30 0xe1274939011c247c8c91d1224092e1746186f26a0b312a49c6692e23c4e86f2468a8991aa28421655a2a4e4a786522648c4d8cd12a1147089d26e204c12240ea6194b30654cad93723e528609160296909664b99a5ec4794f13649880880a4e0b6858890c63584c4970b349d11020224a404672942448f0ae304cd49cb09531aa4dc5598a246588bd05bcc53348a8b11c25484589717a2c46d045897334334a94b444442d29094ac222a448cd0ee27e9888aa5647c929191274445492e2ee0c5585274042ac88a9617912e5bc42921182614548a0a4a4f43150149ca58ab27448c49c974b429493a722229b86183723c3148c8a922cd90264cd4550d))
(br 117
(k 8 31 0x19a0a5364469424c46c89d42c28485a9213a44d1108994a4d4af95b12a35897132244444b92cc42c7507f0ea36442cb947c23e2f50b43442cb505ca162044193925a4a456a0e2a4364930b313136561050a3e26a2543a91d42c919611261dcc1052a16364b1066a262f44292d1324d4488b921a2d4889251944e459a320a510b49c5886311a6c90d1524648391e0c1156264528b12061d50b12203440c792421ac5c93925a22c4993615a4484d494919444868b11822e52b0b145416a8f9aa11a4a436436447a62534a09571072045294b0a7a2a4fc97852852a0e948bd182a488a9291fc4fca495b26290a164e48e92d14f24e4b49ca322164d441d192249281b259a62294465252be5e45cd2725e1669c96f14b4844650708f22496a0607723c16aa7a3227e839152928889391914a5bcc19290ce22c6095f1129585e915434c3)
(br 114
(k 0 0 0x0)
(br 84
(k 0 0 0x0)
(br 97
(br 108
(k 9 31 0x90a225bc60893890a869f94f0314948633562342f83f9069f9074444a5272de222a997b1422e41d87318220e4591d45424a4f4559754444b8c129a95894825d595844a4b096f19a574a593548448483ae61ac4482f956106988b0840a0e2948b16749c9291913124a4643f87314a3b8949732ea58cb78b927e16c398ab53c5249384b8c12e52b0a6a7e8fa16127204a694f28256c49d4b12719c55a0221653c809271664788889a8ab4fcae95f2324c537022d4b22a8093513f55d3903c91e4c4b88a10e262c809212329a8bd11e5983c8d650488977137564a996d1370b989b8ee524af90b2dea58d622442d192fe4c56302b8970e29f87713f42c399560ab2642e63f8b3314174bd0b7b16888730fa2242cca13562e467018a3b9012048c8492629b873088a6e07c8f29458d7b0314a516a9b88a88f1121c48c9212225044f44780b1125253f0e62348117a0d614cb913f54d5b0b3102504ac8a11121663893f0c6234c110110b1c43389e8c611c8b0ab9121165653d2022c62c61acab4642ad5308f56c58c530ee0ee494ad9724fc0d69a88b29e1fd1547c4dc4591f41c53d2740c52c2b69b92535622cbb9592625ec83a7e4e4a9895ade23c4d5150e64646ad2730647d2d)
(k 9 26 0x35a2a4743887311a4643050b02e4c11611ac3f88aa6281847d6308f29685a423848991d21a9a88a90a0c140d2d09b21662ca090726e9a84549b264389311121828ca064347091d56445486a520e1252354c08774548196728644c9688949c27e8594a081a4e3c88f927272194418559124ac4d95722a4348e929305010e12026282ac59a06166338832a649c1f48f1422e4868730708fe948708f25a449d0123e48511070a2a08542c83aae26a8f84853122a5549388d1368188a9724088a9212c24646090723a4c48990d2ba4b46a88193513711521626d031032ac8996a22a8e90d1aa2345d08aa6a6289692b29e47c909132328883f94f4a44449588f20659c8988949c4543a9022021fca522c44c26d5320e56c858670359973064543b8889664e497889adea589396322a8588597b4fc66c9f98b35e42c3384726c21693b0e56c8392b4a48f82cc858a552d3709695b4fd0d10b2865fc4c87d2724dc4291325a22c1fd1f2020d2144a09010b50c44a885272628a10b65585984d88122a56c5bc4895b08d62c2ac9e95b2de9b9662ae8398a1562b4508c147c4d475055a2a908314b51822b4319212bea9927098a2249d0106b137405410ad2240ca5bc8084089223c428b54dc979352fa18c9083baa61e422d1f13649cbd94a1414dc9a9631554849f8bea2a1122844a98727e4d4a542d0301ad3f25a8f9012ae5ec3188a87f1d447885a964ac73334042a164055707519aa49370c1434334950ae19a969660fe3e83b9060ea8f8a99372844c8d50ab2f45c85090b12717a174c126e3848989499a2ae838388be464b50304968ea9b8810ab4c4b18770fa41c5c85324e22d0305d48590d2529a97d22a4ac708cd30418285942142419271aa4484a4558fe4051112729497))
(k 9 32 0x4848a890a162443b9230a652c4dd771154a43789d2c619aa7821cab1368885b1374b405d2021049c86e1444a8c11226686f0b64744d98a1212ae66a26050a221e4cd26e2026c85b13a5a96111511a44489a1a2263148594a38442c18266a52274b185b2464644a44e8c11428091325a2525848c8872be8889b0358434546c97218219a6c8b524616c8886b23226d2109113a1112444392b0de5bc428690761243649d0ca6289b24a44c709974046b25e9494d28648c178a788e06c1d95f0472be4049892542c1ad8b1575fc57c7b25a25a8983292d0d22843b98b08e1b92b12b5bc364969111bc16c9b3341c4348609363649a92b1223845296a3f8668811b24795349c4982e85305f156040a4e6c8a6102a589326e2e43a9821bc4ad110531ac1d4b513a10b1821582224a527242174498561acad8a60d656d3f0535dc9b88595606b10c871112d44dc7513f1bc142275272565fcb795b10b55c9f9371014459333424e66a7224e18c608b61531ac234ab2c2465630ab99a8684052121659443a2626a21c9393127a2c43891923a19a89a5a2644b4e125c2942e5272f42e456410e20cc14c4479252ea1e43788513a5044c8a50c119d0b10b1ec19cadaee182b185c8d60218915cd0b0ce93829260ab62d8408fe12e5e86285c9824643d8a517a16cb50559822e49b05c83fa2a42c1fc9f8c516f494ab0c51b249c3f8752622da6a29453c9d0c507742c3299727a1d456a6e1b242c172b9a4e2429b89b262a092d13f0ab27a624c09492863145694d4dc9195724e4848a88f4042b62d94327e0ee558ad15b1263288f1372345085aa2a1e48083f93a18a21c6b0ab2e43144090126c93a2266a0611549cd5)))))))
(br 75
(br 105
(br 101
(k 6 26 0x66a668e95510e52c1d53f10a4946a854a2a1224a8d911f27e4f4a52720cd4cd0d25a0ee8882f8a540c2a44a936224729560808a66683e94a1d46a88b1320dcb791109914a35443a7e0ee0dc5f07e3649d1c21b4938a1)
(br 92
(k 9 29 0x3b84cd3f42c6a8a5272435370e11832665897f1332946a93541c1ddab2e659c266484939671063484726e41c4c8cd4449a8c10589064dcd922c5584350c2c42be8a95d41c709311823349389b2364081f88151c2e64749ca7e49c9a95524a1ac4fd372ceb784fd3740c1428a90d10327417a5e23a0da22a4e8730ba244609391d61849a88117c949471150d62ac30d330e63ac9382f94a51cd94ac08e91615a1dc8d27aaf9030770b441d430721840ee1955f2c42e92914a2f8231c22642383b9061551074545f19a5bc098470f22444c8850c120c8124c05e8581b85d11a4989b26620e6c9520e12c4b288a9d64fca686b26213d45422c932824dcb788129a244ab96512b3029984ea7e88836a3a1d6274791154349484e8eb29441c8a93127e1ac70952131294444990c2384a493f15630c9491d1022442486d214474455310d6524399412ae5342952127e4a42e9352723acd913f29a5049589d1322c4ac9291c2474868852ca8585951513122a4fc9ba6a8182e92122a22c669110462063991d1155942385f1c243462c558770be475391d6928454b13551f05f0349312424590b04614d8b2361745589904e8be3b88706b49c6a8ae9c20994ac5285325e42ceb00fc9317cb3907046245430772042746d136378e5)
(k 9 46 0x7d47445426a454458912b43c88525e499530731bc15c750921948d871101224728a914a4344a87d3343347b0ad234408d50908fa55cb793d26658d1d2b2074138310b21bca69412521070be669430e63a84f102266859822748883e8a61ac4c8908e227e868d91224bc818e51522245284892a558830569821828f9010be7082f837147384b106c88513229450a3a3842c53121c252708d515293842807f2c51d304b19670f63b83f08b4c4708a914240c939111aa2949b1113ac1d43344cc4ad0b364a52224545586120251c41c2ad0b2024542ac7d25a0812ac8c8653043082fa6e3551f0c108fa1652c559272942c89fa22494308a61422b83aa1a1211b22f8912e68184a88305e1646090d1fc1568093604095920e5587f0b21e4428be5b4759271c24444888319a18c8908323e4c81fc5082ac9a8be1fc8d9271c24485590a194c121627e4a89589e2026a91106119a4c8830c126c2344c9b22441f8ee1b44ac42c7588ea562f8430ae4649890125207b2521dc4090b1b457ceb08610262c959014cc4553909513c1dcc112221615f4545f2e659cb29251334bca19b2ac810d4b4328beac8912241dc1429588b20c270949372ba6c94a0ee4b44cc8109e4049b17351c1dc9b834a863f83fa0627e2b28389f93688800345492965122ac8890ae2e8831812043283908b4342693f1154449484594a42d1f2c4c3)))
(br 101
(br 112
(k 4 8 0x6093f2743086b12647c5e961)
(br 102
(k 8 25 0x23c244750752d4298772a6154468a10b324c3589908a9668684fcc3042cc34fc3c88b3643590d1ca24ca508b2245cc4c95211d24c24d0d2a6608479360899661f427875132498a52742529fa264944c53f0ca4745a891484ba8b3a2a27ea1840ae62422184688a8be59844cb993123a23d2111f17344d3f19c2148a98210244c3791111e47c2344d48124c3a8b51541dc2350109e47cbd95f2669c90d12127e454a59752664a84e9154ac444365134b4244e512f22a0e6a587d2424cc9f86c93f1bc3588f2a40ee8a82f88f0de408e526cab)
(k 9 25 0x22a504465272422048892921a1320aa224b50f22cd2710e2749795b40c8f8691568089393721a4cc4d9211aa47c278591524886f23a44c2f42fa8e956464af9591132744088a8475212269fa164dc55d1f0c24b48688591526a2344d88113a818558de6082448a85725a5591923e22c5e9291523544c95f11e444325134c4264818549223585a83546b42c4e94a24244c4896f1524b49b91114a4349304c85583d94a22c4a9528989096a22643854a2a1154750b07b44425a8e93123e44447a3227a2cc6097340c0bba7e558c142c819110721c4458a14cc12a44ca510e3042949d22240c8a8912be2643c83f0de23c3688b23412242c5f07e13c2c8772a64644a8a90f619c4e9331822342647349c2d47d09288e464294b52920ac2248c8be3042cd2f28625a8f8899420e28e9150608e28084a91d23226452956252664ba89f8b227e3b89123a4948a86d1272cc448b09821324fd030951c42044794225e5a88ea6e0da8fa1614a2543c85285f1dc45847a022ea8889122a2643691a619b21b116a72c21a9f9324ac9c94b44c3c88d22a4bc245272822845bc9318212223c608a10ab16c459430e2234939921928f83783a94a244a9827afe4941f89791e59c4988b23e49c50a3a050a269091f16a5e81ccb497a1025289310e16a9488d0392748693117c23a434af8731163049492d09e8995b2864ac295272621164e8911524d844c8e95f25e47c0e871122324a11b4e5)))
(br 97
(br 117
(k 6 18 0x46d3742c7f16a1d4838a126613c5288390b2321b25991e0ee94883a2a10742c830d915b0f28591524e1fc8191b4bc51c464b122446483a5616655ca99630a656cb685f21a59c448ada0e46511)
(br 108
(k 9 29 0x17d11356235430cd2945aa424a4b69ab2f6474ac9312861668aa6a23a494a997b16d4dd3914b22c4c53d4fc99888844ab62da8a9330c626a9c9bb14362c3c92d27a8f89991f4644fc23ea19190860fc1791310615c8b2c24b49b88f41c20e8f8f605b44cbf96728693889927266958b6827227e9695622d352a68988fac626a3d95720e11123d3310745427e8990630a5992b24eb784cc8d15b50c8f8b325a4d49387f2ae25a5594b4bc2965bc7f28654cc192f262112ad8b914b4943289aa320f693897a562de4596523e41c9b96327245499abe12157c3187914a58c3e8830ca41cab855a2a1cc62d1f14211aa989991e2969b8a595349d010632661fc2be9b83191251ca092f05e4fc5c85b0fe0feb08a592f09f9256fd372fe2328f88b5cc4656758c1188f98b0c64bca385e8fe11c08c5f0b69888fb4627e2982cd3526257c46ab62c63d88ca0e25ebd92740c2263b8a595f1664fca6ac22ba3287316a2240a54753f41c41c9a95d31699899a56296b28a69294642ba899190ca1dcb397325e4acab0b349422ca58a595b2cc2055f0e62242862f9312b655859a5e24a5247712f5cc2c49391e8a82e53f2268f8a1a6e0fe4c46143ba3e4cc9393f0b0a62404929630e62255b1612ba9b91940d0b)
(k 9 34 0x9683aa6a4ac9290d2d44057f0d24449f896919262474408834f4405390ee1e44296f0cd49c05896a3553f0f21dc408c926ca591d11a3849892b28649c2c50b2b2ad95524a4f4a592b2862348e8d52fa324b888126260c859034bc429110b50ee80a2a1112024e4b509a96a968772162152913f10a05a8ea8aa5a4443b96726e1368191925620c93a662c649c8597a10b1625cc9293d27e4a486881a724cc889132d4c496f10a4ac838530ee20c15470a2a1e51f04044fd0b082252598859364f42944d11f16c5a99a19a42823c8b40c8c8ea5d45e9110f24b521056ccd5242d48526e294968b12225845e88a90b40c3352b09e8d88a9030969631614446a91b1c28a86a8aa4dc58c6aa0259886a3e2063e89583e95626c7709490d1366692a2523c88891f2264ac3e883236528478b526426cbd04d91e0be4a9623f820eb194309690326ab19430ce2c6889362b245485a3e33441c2f48f2fa335210669368d84da5621a41881a4e44cb50ba3244087722420642cb096a354b693925641c9f9111024a48694308f034a864ac3e90317c3350b0ee47c4085545422a4446a93d252254b516615c408a54842b64d8cd30214c418772568d89aa26474708478cd49c16619a258e120e44cb524e4841c9110c22546487717a2943f2845c89488698519215f2cc58aaa2164288696a28e474998b51c24a5650894d51b2320a142c998890ee1cc1cc9b97a63cb989396a0448ea2145a9332f441c9e93f23aa495621617a5995510a40a4219a4d45e8b321a464af9270b146d2d0459072661568590112a908a147c2ad5908595621620e55927204668a488b2b658cbf9530b6404979660ee8d859a5a07f3348fa1a20242c8692d10d2cda92fa10d1fc8509fa524342249b0572cc8f9420458ea948b123e384b54542be4488d26a5543185b1421ec5994b2664bc29898a7e56cbd88f93f42c2ac9b10146c93a062e4c1)))
(k 9 35 0x26c4bd0b12f3643797a13666871252494444b52364545485e9aa4b44e85689b1224945292922a3648585891f5d4378990e22a44789d1fc1f44bc9b11e4a48a8b91b2355352320bd22a216938439621b2b28992e42c5390a958c468751652748c92d0fe46c8089b19210149c49cb12c62523b9651492021d4ab1212f44049305889342d5913a24e6c91925a13f4046c89d2be465030af9564b4b79352364a48ca7213a12681972608808c12d446c8589538408b1c45585c8de2b25a8990fe18cd94448689092b081115043a2a4d55713546c548772ac24d4b03710e254b10ab2e48c88589660897ac61024d86097a2d28688f06ca164d4379211529389927212a7092d47407f21d2110b2e4468b124e24e5e8a912b4bc4e89b0b117a808484c14b44c8e11928988594d0b92364351d0ea2d49489e8de18b50498a42859352e65249593725a26a4fd6f27a1028093931e2028684753f4a40ea5aac62168d95628613d2ac24d1b42c9589b21c4844990d1134b44a5151354fd7f1150a5a3a8093d0ab2b2534a5a162ae42c8da529789489e83f95f1a4ab172204bb863282434a991b05726c46d0144416a14c459b24542a83a9360fe5492923c4542f8378ea5749b84da3623c9794d24a4d415a4ac9491b26ac89260ba3f89a9492364fc14d632ee5048991143443449a5a2ee9e82e50d4e4c904f45f24c378608fe26c4785588a9260ee8d82a8d621c4d8954044bc3fac622a9c82155744c3a91a10b27a46cb3aae5249f8a117250c479132229388d8932424b4e111521646c4089b1412341fd6329a44c4bd2110121670840a4e3644793a6684044388aace184478a913227496919256384948b92d4d5081a162ac8c8ba8952361a44088711a2ac2365e90a3f895a6a2164c86f13a1b22c4669112e49288896a0fe9488f13116240cd50b9454eb2cc2a489))))
(br 89
(k 0 0 0x0)
(br 105
(k 8 34 0x8e8914b43586509a22c4a84a88e947314919621e4474a9045a5a668a38930da244278b11dc25a3ac499564e822cab06659c4e8cd11506b334810921b44890a0eb304448911061a4868498ee2544e83f09e1b4750eb2341569f8b0a2a6a8234cd44422a254ab07f24c6a8911022a4a10b12646c87594a097a2a2ac4892611c298832561ec3693f09226cb90b912612a3fa421568188889509e58c4e8d51622643688312226c5296a136708808d90e12d44c84a89e0ae4d88585f0ae2169f95612d1b4b1103444a38508c13564445586b28e1594fc2787e3b8364b909530455891204c341c8715a57c8f8cb)
(br 141
(k 0 0 0x0)
(br 63
(k 7 48 0x3ac9694922221448899112284818d526614c418770eb53c999232aa4bca393f2fa5bcb091327a2349495b09922a669252025248898a484568731222846c9371aa42c8f23a27449821ceb18a444228d51164d94b0c61b44a8a917a58cab9311c249c648b5)
(br 69
(k 8 31 0x4d5132524f49394b0ea254488938bd2d4999231062745745e86b21620c4d92921a529572562343b84d8913148f93113136432ccd2be324a18ad1622e4266ac8ab13327e2064798a53d370b657c1589faa613c3188d33423899a1620c8e94322629e57c4685b08e50c9fac60314675cc8c84723ca996330e62c4fc830b650d7b10b18f4cc772561352825ec2998b226479370d60b1232998c50c353c549392422356f14f58ccf97f06b2164855f08d0419868589d0a5314898a94fca992b17a7589f8eb30410b0c523ceb2a64aca195613f54c58d5f2d614ca1a06282c38af8ce1569988323a48c70a3e0beab85ad3f29e5045495314942c8a933106378bd9332064d94b41c32c93)
(br 77
(k 7 34 0x11e2fa2a4b09132ac3a8a110e2d42d5271135bc27e5aa5211d55cb492933424e5a8da14a3c82a4ab2862844688111224c9153c628910f21c43286d0a62a4318570ce1ec499871060dc938a10ea2345a93a27e55c5a92b28631e9985aab2868214548439024e45e96f14240c908b5122234999566084186f18a4c4668911822f9962b4588b909510b30423ccd41c2665ec2f99640c3696316a4bc1babe17a2acb78e611e6183f)
(k 9 39 0x7519210b44c9d1060cc21c379224945a8c52ce49c2324ca724f49a95528e52c9f96f2e22744497d132534a522a434495270b54a4a08989260ab244c90e6478478ab24a5083b8294d91521842ad4121486897ac21c49089594249c3682ac5fd772264786714249c4399f11a24c3990d244c7a3a18a4944e88d15227a9892b25211e86855ada10ecf83b8e61568988e94249ccd0ab13f11a4396f16a49cc11131312ce3349990d12252abe042932124b08931124c42649493a36444d1914207d42cc10734d44d48d0bda3a18a6691e5586d077244464b519208123a8c9352da0aa488630e2528488a549c2964c4a09132ac2accd13a0d92ac2b89d24e5045295726423c8d04f1cc55cc116a54898abea785587313d23ca086914154c9296f13249c5085296a5e84a4b524a4349888d126324628cd1821f8284a916a8f8508991222143988123a42c468c918a27449c8321a3349895f1822f9962b4588b928617325e42c0ce56d192de14a4683daf616aaf87586e26a368e106c9d68581d65289526a384808cd22a2b4912048f047a068f89f8cd0813ac2d4732ac0ce2d48f023cb50ce3d92b216122758a52ae1ac470662787588196a2d98615d2ac9694d1aa1ac9a85aa0613c318d91622642d4911c24743c8574d92943698a1221d6478b520c09d21cc512d3346f1030b526a4ac3d86728638441820c8f1cc750f2314588d50de3344e8479025c8c90558c53ac5c91d29e60866a9622a304a90b50d953cac9012f40be609690c22345a8b90de2f45487724d07)))))))))))),
(br 107
(br 102
(br 129
(br 100
(k 8 26 0x46d152bca0aa249c8b26654caf9434044356108b1ac4894508b1d42bc930fe08b26c2349395e11a8f8930b21fca193a4dc47c8a90213647c1f86f254266a08932c24dc9894f09d54c3d95a2028881fd0d26422c47ca7845a2a499530f6222468a789e4fc4e88a8d62642bd0d24e5c84cd0d296047d4f24c8b25652c3d97246c9b86b1024552510d13a48c4a86b0ea4dc4c91124a24ca513115514a908570ce13c9391b2224048692542c0ca53c1949b9a12964ec57931292544a693f25a9591649c42d4110d44491842d5d4840de4849393f1d480880a8214c584af26a8d853cafa164dd250a092524e19c5f1462bc9f9472e4b3)
(br 82
(k 8 28 0x498868d92922a44444c5372420ca434a2821c2b5450b16546c4c488a7e9296623c9981d95e2242ee99a0247c1d44344f45bc43a1692892a364041ad2710d484b31a60f65188f040a164f840a662242028895e15e8f91624a3643648128e54c9991f112404479960932bc8588926442c42d011752ba888a11535c4aa885a6a23e9094d08593632c518888fe0f6478908b22a44f9b25a8908908d2ac9a132252d0b2762bcb308a2b253c8110b32cbc9312e21529193f10b46ca9a4a51c83933022ab2624a991b24651cb89210de86898a3e26680890afa2649d)
(br 76
(k 8 33 0x27e4ac9ba4a2452524e1f54105a41c4952327c269471461e4a494523e1368689f8c219c42d1b2a22166989291e24a9688695e20447c919112ae28c3d8d92164dc4088687929620c918d32864dc508d92164a92611b11e48c4fa2221647d3708f24c969451022353d08696a3648f88f1a65545188d1d44d49f92b24e23c8d98d2a24b42b88136a5d4aa94510a5648f8a324a988434af27415113a5186110a46ca1a3e262494af1111a428c6b09d4f4a992727e13c15c750f62344f89a84f4959371acc28814948685f29e1412224f8ea46c4e86110a8588f2e426648d0d2244948d89516a24a858811b2548136928af2464b4b511e1dc5489f1024c44e88fa1a42ccb)
(br 87
(k 5 24 0x28e5c9332d250469883444a692d27e41c939210f62d42686121a1bca98892025148d89d)
(br 153
(k 5 19 0x10d1d4b926e534928791421b42b9430ba14c4e88b152060946a0879286408a08fe42c37869)
(k 9 29 0x9896312122c3e92511118c1a45aa8224450849c9a88e4c49588b2e42a21b2929692ae4f4aa94b2e426a5c84590290829e889725d43c8a112a555610fe2bea289a98129655cae8a69352c293888a620e4aaa6e8585a8b90754d5230812426982ae5442e972858391a62146594d1421bc519230fe4682452529250ca088b1422144a8ad0fe1169b88128a23c469314fc50c3e9512b22e4494ac87d0ea2e50b27424a1743c93f16a544b915a548888b928a56454a0e2421972d43e9070ee0ea6995d27e53c9292b4d4b288d0f232d1f0812166088fa5a1511510d6889211668589d27e48c4d87925a28c608a943412a409122620908c61447509142c988a108b1b2408312e46585c979304304891662c23785ca1a1023f86ca8a0a35844689d83a88b0d64ad3515f524989212465c8b08de2cc3fa224944ea2a1e52d2862444b5372ae52c2d52720e22c519512165743489d2aa5148a94d1124849891f1962a46085491a8083a90d11228425458c5997529634c81262a088fa9e23c4849d2024b417240a2a1660fe4589f1a41429a86325a34c204a356407327c3f9312425044e8d91124590108b194479520ad22a4090125a0fc59a7614f2052314110a2164d432967242454ac9669289a8c0966a384583fb021e44892d0ee48c4188512a07f15ac092d22a4d4c38c093e20c2169bb365989b95710a254419752c64b43cade15415a9b9a60c24d85c9461723196728e23d11137145494519472ae4049692123e23d4d0b30ad21a888de29a0de4dcab93515234c39a1619c4948a8cf98329659c9a86353c4e888a9a34c8b1b21168f8890eb26c808a32340ea2968a86f22c4354f0b9564b28be9372429892d121534809821461220dc3985d2464843191f11f28ca383f15d1b2a88850e23044d45511f34cb90de2544d87911e5343f89d1f493))))))
(br 134
(br 128
(k 8 23 0x952522ae3ac4d8452164fcb71125c46085b90b24c978af1521d64851d0ab2544d9770a60ea5a8890652a41e45d28e114b70b71a4488af09b0d26088ea5e9988f83c96a4549094527252c5492f23a42c9f12904fd33554b715216ec29453125f4b2899ad6544a7857a364e48894a1d6ac85b85b92a2cc3f89990252cb289b2da4e49f896a222a4a28b55742747591b0552a496896a225945a9290ba30a348af5042fa3a88892a694a28452ca454428949122525785d1822a4ac8fa07d2e24a4a0822a4225c9d0ab1c43194b11f42c4cc4a9821568d8579121b426c8a87b28c2aca51412ccc9)
(br 133
(k 8 24 0xab28a5649d8a91bc929651224742055d25ca88c10fe2dc9b9352d6126a78a50a90be26a274a0869aca4aca891d04f53cab16e2565ec6583b0c657c4d8fe16e2a4c10934ed331151410b74cc5c94529eab8a79215cc29e34c771fc2953720e458475211121fca895929e594850a592112134d3b07532cb50d315f0fe9995922616ea392526a53c9ba222264eca895336a694b196f24a51464a3e28e514090916ab9471fd4b2764dcb30a09663243583f0c08812ad1f0b35842ac8f8c214a3b85995247447c5f1820a64745997214a44a3608b2d4b085f1522824484f16f2e499)
(br 138
(k 7 22 0x133075244b08c15944488112e1a4585891334bd35049a524e83245589d4ccaf16a08134c9f05589511223d331162cc5a8af26c24c3789995e544488b51fc054a912912b23e5842a5352420ee358a7a66458b50b948ca384f8de09d4a565051544324712dc2e45ac2b8b50d227c998389225c535094972408948b93044a52f0ba2a4578fa2a216648853c9f20453cc928e62413e488893025c4a396a4bd590b8a421843e9810ba27c698a92a224525)
(k 9 46 0x8b13312908f31e5049ba664ad6f2b65ed9527257cb727e6d4d29852ea08aa285902292d2dcc912d6241f4228fe094a665a4229452dd652b24e83fa8e2524b86089493a1162c8ab28c4cc32c9311e1fc610ab0de1844792f12e274711294942747913507708a22c274eb2dc9904e84ca525142a8652dc1d64c95d09e4fc2c953114908c15442649c9211d626c4b92f18c28ca88da12a3044d93926a2649293e0de2648517724416e998c90fe52812a295291025644996e3243d8750c64742dca30e20d22947f26a14aa895b28e16e3e8610eb2644d92f12e2142649f2248d890811212a5b46934a6249f87f2dd212ca1263089b4a4ac94524a2529a87910a12951c99089174324711820952244292f1a68e89086144424c9494a2424f813aab92f2721fc9514a898948a50da34c9c8c15448d95e12b4cc2989993a4d457808f24d3334c7709d544ad85ba8e41c4c8eb2361b44f9722a208b484b726a598288af051294b505e51d2d215c659392921441286b28a0d43faaa25492852a6a15e449652a24b424c992a62d48d95216e13222c9510e0d2484a525e25c25c9f12216e608909524742649a99203a9462bc6483992a58c69a5a2a23097725e1e43498110a3044086d1222a2548a0a3a2529c89f14a4442564a94515e2145289f25e2a52104195e474971212ea4e4ac8c92522645785513e2a49a894a4a5c84c88123a2944f8cb3ac930484b75049296924651c9789713e32cc48611223ac8d92d121324504af09996e2a9390e25645c89905b8a508a1845c8eb594908c10aaa882086996f30e58d214a45493a24213a4444086495e264ada8213a348578b608128c4c8d625c264b51212941335452d09912b2bc32a8256c4289712d1d452891222b284089932c2045284196a1e49a899121544488c127c282519294e43051d09912a474928b514a548eb1fd1f))))
(br 128
(k 9 37 0x4c48d845a4e8e93929a4b4ae8b284f88f0a91d6b595d11f5044b9371463642752d0a945422a49cb725a4dca589731e89885142152579110d915e5591b22d3f1490ab22c4d9590a21d422ca51024a48892a8892d32a5f4c49292e22148d85914625c444910b62bcb38cb09f3641e4512b22525092f12a42c3d8ab2821c4308892ba5a8c913f14625c4a98505f22c2366489b956a981168da7e4d85ba3a27eb585586484da4ea09135bc4741dd13272254428871fc154af1492944449496a252204a493e0de12714a4fd1b22c5a9112be2dca187f13e9e8146cb9472f656cb89672724f54112926e4e44e8fe918968c916a97846cb54542c21dcbf96b13651c9e8de8596616e4b4429ad15e114d297d32a5c4ae9392525340a24a8752a258ca588d1a64548daca30464812a9f902a28fa23a169474a098b28e4dca992311547cb714d2bc5047d0394b43795d20e2828d88a98249c858b54cc4448f9260692540551128e83f8ea1441968e91f2da57481081114d29ad15d5dc9e96e24416e58450893112114989372764f48da3a5342f6a6b2a544b68e292761423c4087f0b65444e91f2b62bca924651c6148391f2ac46d7729428e684af4bc2765ba1612a2ae4fc8f9a530a49c8b3253309504522cc10ab1332bc8504512aa284ccb71a625c1369995628c4293f25e32c578a91f4204474b745417326e5249695d05215c1084510e17455916ca9452d42dc9f15d2cd21)
(br 131
(k 9 27 0x8118226a2aca986511e514a4881254ae95111f2228596e4f4454d907d3242a47594a069224508a923e5246491112e2e45595127a4c8ad18240895142294a883ea5a2441ecb911e2ac3985c8ab11e2843587328a5a81d48b52c2d4a30811221166089511552c8902d4a89165ec4ba4e2e4b493d23a23c558910e628ca59320fe9c83995e3ac49c1fc96a3e2b44b9150d915f0d68a91325a284a588522c2dc969121152dc3f8a61d62b4a508b0fe578408753041b21fc32a22104478429d62849c92f08f2944553528a2e44896a172304c0971272116a7894a5a22a88a3a2ad3f07d10b23e2844895122c4c8ab2ba2d4529524f885849c8a91111e5b94510b2645292323e0ad1d4ab094a164b55d2ee4bc4a5531b24aa661392d49196b04f9d65dc6988d26a2dc579272162e4b292d444648891560b722c5a8d90d627e9486115e16e4484f8fe09f156b594b0f62548111f514978c945427ca9040a2a5845c84b8e6116a992d252116698ab4752b04f9330fa9489914a4b49186f1924e81fc9685c94b1d442c510d92962394511e5a89b0ad2041fcc111118c91845485a663644f87d02c95b0751fd292d41d4710813044ccb92dc29a5a9122aa27c9d09b08f13f4a45c93e304428a110e5145d0891222844a4af12a1d43b82d15a5549a84909f9b24788125e12924e544a18af3648592325e47d330b5216124288a11220c41c95127e1d44788927c11f4cc439472461c4bc8af2dc9d29413a4cc4794a284969152a412e3aca292f1024fc5ca5223e5a88fa2a16a8888893e0fa579712ac25a3787d096a665593f0c21b45b8b91462945799247521)
(br 133
(br 144
(k 9 29 0x2864cc9a9292ce584aa98f2becb9670d6474de9412e69e8a196626c8b14b13e444ad89b0b619c7d14b61c95aae664a884f0de58c2ba4cc5051316a66422d532760fc3798b23eab84f262bf94724a16a4cca3ade4bc27c4bd3311312928234945060916408458ea27a8e83054157c4a48999216a1523ea8e16a5152b08b15a324a515f102274b1a661821dc5ca5eab8998a5a8e9292e16e13e274474ad192458458c11ec658b788b2cc988408b31929289493528a204928a925c2745b8ce2621069293d2c25e458ca92fa62c649112522b48e94a2564c4a995f4cc4f42dc4a4a52be51c959252223296a0754d49594728a5549e8770c22a49d8851223645089d262174205251924ccb909714a97a4e027cb54a455839aba2745c8a91026145054547cb384fa9628a1f45b8b549c2ba5049ea3e2ad4713525297895aaa1025555f0ad16a1d4498ab13a5284ad614cc5749aa6213a928aba3a698a084a85a916558a92ce5849886d26626c5995524a16d54cab9673025dc449612664ec4d8b328e5556f2964751b)
(k 9 31 0x1251bc9d9472624a4548b711153c29e5449885f0de1023f93b2de4448b2f25a44ecb51a6584899470698ea1ec3585b1292544d8970972cc4a4c908b166324a5040aea568599222525a8529521666c8598891823243389b2a6244b48d3152a8894a8a26e15a2dc88a52304659411529889e898a528a84f81342045b27c1f51f2821a42649729e458d303f2343b8611152a4648a11b25ca4e12a998aba5e09e93e67c99a4e1fc614d92de26c499294944cc6986b14b1424f93722647c9295617952c998a1ad2544aa91125e5049891326e47c928e69a8584558b92de4953522657c9b9112aeb88a288893e15a3a8690ee324508a922c278b51660fc92827d1116626e5b89ba4a1666589299226e5a8fe3052709f22224c24c888892a251c9e92516a3f85b996304439a61663042dc670b527c4389209f22c9e92514221c6587b1b22cc4d97354c1514dcb31924e853c9994128a4945a8330261852719224c598d32e42dc699561723045a92515224a0ad27c59a2223a528c949ca382e4608490aa5144a9470ea3252714a9a89d1564b84d8489562547317527a4d48ea6218730232c2f89e67c4b94114f5dd291291720abad64f87f49c1f89d0a78d32225ba660b555c4e83f09e4cc9702dd5531e6044897d1424443395126a24caf87d53cab099aae27c5f11151c51d250b79160a122d332e64ecc94542641163a93e2d45095d152364448c90fe2944a94513a32d1f14f4bd2b037a9e4f4a583f28e0ab47d3522a4bd1b))
(br 136
(br 108
(k 9 29 0x11f15e0b926a7585c94129e9384daa622c4a89395a1965795b2c20f29894304fc51a3e56cc29670f61f4b924a48d151294b44b5370af1cc4793e1368d8378cb0b65cc4187b26e25c5a87344c54d3304b4a791f2bcb98b524a2449ba6a1042993d1722b415e999365445b9232ac49427e4fa4e3ac998ab22646c811870e254c9a9290ea504952ac156459772825a85596e48c0ee3892e2363e84a90a2442643195a2de46c948eb12e51c5b0b712a9b8468eb1fc3ac7b0a3136264578b716a4dca513749c234568850d20c43682b08a1f43c85f12225c3d8632e41f41ecb923649c3f90215f4cc3d8a51021f4cc9372a24a43f8eb24ea682549496a2e4a188d14a1245b85c90222a3989395e4b42045ca6e2ac9f4ac27c135454b92bcbe87f2521bc4791305ca569b88aac648c4aceb24c0ad4d4ab2ee4749287f14a0de5c86d2a20834fc2f8eb0de23c4d86d0fe5b88e8b5366544368710ae21c239410fa1411465b85aaa65c8850b726a5685b8fe14a4983888125c4d46109325457c9b99616e4d91608f29423c931361c45c95e16a3d9270958772a25055d08b24a55c9b8772e4b691d22a4b49a87f12b2542f252a7a2145581a48f96a5689b2464fa420a53acb08751271bca39650ca15c19c7b10654c4a83a92e504438ad0e22e44acab123244102528b50e2518558c224a498949272bc2d51b0a8a5628ca087b2a64ec8d93707f2dc378af0ae21c60c9b22cb3)
(k 9 33 0x26a9b83187f19620cb48911464f89396e2844a87311e15747cab12b23e5a4398cb11e2546b14f24e4f42f93b2cc4b91648d1512b13e5783a9a63ac2ac2cd4f46c4ac9fa5a0b70b914f28c750812ac8d8a14547d24226e29a9394f0fe2b42e8512fa2bc968958f226c59a5228c508711221162e4658731a620cad87b16625c5187110e48c6b27a24e4784595651c2921b4318ea8f91b4543089492a2944c96a2462cc9ba4a08b3ac625275742dc568af1922054103885588f1365245196e0ea4689116a2845784897211e254c92522929191b4544c8a526e5053312b0ad11f34ca08eb28e1d4429850ab2944a49515d2524dd570f64752122a22a2a29595929a1fc4796126258cad92913650c6996724a574a39375ac4c92d0af2ce12b24258c5692a8f8971720ab0e22946496115e959670de0be47d2119623e484b90f24585c8c62ae3685a4b595f47cb38ee15648436977172a38408b71fc4948f12b4a44749e94d2da1b45b92d4dd330558b92fa5ccb185792a8a86f0da1fc9e95d1154a49b88f53c27c4a8eb1729189d8af282584989232ce346a393725a26495a261374a4a796649953))
(k 9 28 0x459021cc5b8cb5049d8eb2362bc5c8ab040aae5e4b793b15e254934849889094a5944691d09f11224c204254b7197504558409660ca608af1352e42885d11f05ba4e2945589312d5b49d26a26ab08d22ae8e8348af0ba2846087d22449cc909524e3a81d54154465543485290eb24266ca68cb12e51c9187d09f25420cc915e61c5c8909562953f00af1461ec8922d2116627d292d4224a68a50ba4b4d297723a5d44a96511a2d4a911d24e5445049391b16a574a8a7e4c95e49ca889131a5a4b0973276514a58eb23656cb89852f659ca39312be55c5489d5ac1211dc614c9172146b28990771fc27d1d2528f92f26a2d459a4a1122de4bd511d69585482442bd412625489596e24c97a4a224b088ea421ec494690991b4135065514be8a52dc8e8851429091b2c225c8104791d08b46ca92aeb589a8988992a492a5a1215147d11d0992a4ad0499892be1f4938484650d224c958af2dc4e885286a08a0aba5a49c8ad2ca544b09312e416e295214a4484485292fa5043687b2d44e43798925e5f4b893132e4b44951d09d15224d411252624b49aaba26a2dc57a5205d25e8e8959023081dca9286204328a52522dc7595609322cae8692b44a4a0ac20a54a4b52cc135504a39794849585190250c319270fe1ec3687910a25c498890812744883f9292d64bc488772625285b9321f475129054a82264389434748d1272561bc498a52be50c488b30e24fc22d212f22043e89492711a265411524a9b212122c4795f12a24264890a3e0a6548909024bc4a4a29572aa50c3d92128e13e5a92325e93855a7e27e4857115f47515)))))))
(br 129
(br 143
(br 101
(br 140
(k 8 22 0xd54cc1acb510236c3a83f9311821d4bd07f324204d903095e454528b51021223a9621b26185048b1b61642f8672a2354468810f216a618eb18248c6490e53c242274af18617c1b4b514a0e66d88104b9825e8a88c115e548528991372f4579051023044e8c90c2459125a8d50aa2144086911607322cbd18617a6090522a22a3a8c911a3645ac549620612d49103c95e22c5a84b1024e84e89f12e5284c87914a438e20f617a4489110e2641125a96245434d4510d27c514791024142d4469b26042d4a98d32942bc9d03797a21c4f8a9897204a39230970f2869373022444e98213a54c4388928a2f4588752462049b9920735643048130ca7)
(k 9 29 0x34c4b9212023548a858ad207c2590511a13a13a4f8570b151c2a47f04736c8a93520a57858a660b134c750972543782b87f20a234b291513a458a994112a4548288d13a6c8828419626085147f132698828ba5ac4c49f26a1a6469330d318413a3f89f2a6514db0ca8fe194548de578274af2941cc8b0b12541bd870389624546a8a92164d43a8afa4e0fe6c96a1a6608548b516c91a9e03196a0ca529051aac28350961849195111a284758c121c18c298b50de2bca706f0459421150ca54caf1bc19a9e29485832901262454969050c25045096248c3a86b12a21c4b88114e6482d44b92510d2a44a8a10d51fd850c22c41fc58a8a4c4538929024149097a1620950fa17c990b62c47f0af1ec5288109d07d2c49f2463048586089d3644389a8c91b24b89690528425c11caf20a6a84f8b49623a8548b12f52b04ca025348a9252422946a8752a22c43588d102162608b794227c539864dc09d1b258a4a5c44086ca9a0fe20c870f22141b4b50c34d430c970c31b229c8b08b36c4683286d0e657892a7209d26a52a4230453d310538c115cb58630619423984e9621063289894a13a6d83c902828b490545426a4142a94221c5286b2161d4408828eb2c4619aa0d52d49397d2d21d4a79452b22424592d16248c4693114a27c4dd052f53d0c78db152909351862544e8c130a13a5792b1453249f96b0811861cd970bd4e4a7875132234ac8b12ca2468a88a9aa09927464860a6e5145289b97a2c46aa0a15212e30c6d8e65644fd451455fcc084f93a2942f5211351354b4a0873186ad8548b12045947901cd3554c2649d65c51466d2d30e20c54c972427054313529a34c3998712e4b43486111a275390973548a92340489))
(br 97
(br 108
(k 8 23 0x1cc27c6b0814ac2d4872622f4589191211dc5085713d242256ac93926251cb914f49428d5314514615c9293124220a5c85c9021fc4691911913e2e42e8812f49f88c8650954048294a45829519282232a2852a0a4ac9892514d1dc438a11821822a2a092b28a4c49b9472e4564b790526e588528b94850b14e3360ca4849714e464458f613510e8289295325cc3939262464a68a70971bc8087f5ac2564e460a6a1943e88914e2545a85d0de51cb887f2325ac51cb145456c859450811824e44ca6a2d6928b51621628c88c97a0ee42ca5093b0e519422f44a9451722c4b593516a2944c88905612c318771461ec45aa6242a38ab92b27e34c9894f0fe2d451a2a4051b)
(k 9 41 0xa0a6a434970de4484b8fe32a49c9f12154c2249092a1aa438b88970ea4f44f9321325683a97212e5082948b0fe0ca4b84b830a164487b23626a22c870892642243292a8089389b8a797285a4a15a2844a8b945421c4a93f2c412a178448fe2e44d4508970b63548717d1ac25c508ea05b25c5f0a117a3783f94aa38485450a516a3f89502a0dcab83f0962b57309e56c3305117c5087715f08c1c89f864a1a2c47101706c22d6f14e2be0583a876102514588d621a2c42d47f11c1fc7b0b123428e3c88d2d6244ac96d26a042992af8a114a2045508aabe4948c9211429698b07612c8093f3541014d4a0839262484828792fa29c22d1911c58b0e12b3547309aabea98af8a708e5c89a9511952424048291912251c890892c4468a712128e244ad07f4fc9ea6e1731150631d55b2422d45ac6b4d44687915b09e1ac2f8c211a5889988b4641e47b16c2e42395f25a1cc3f8811191aa4d44096f242958a726e54d270bb95f4ac9889116a294588a111a49c388770f64041e53707f06ca98b914e4b82ae16c2f96f68d832d62563d8a2ab62b6b68c3a0a28ee188b15b2aec58464970ee17cb694f14ed788c82324e4fc9e89a95a9b81dd871621d84483b8fe2c48294a54d1b28c564c596f2822169092d2a60e25045892154451d6d2be11616a858b14643248d07919451c58b2e2a646cac90245446d350a393525612ec594946c4097313e57d6b08922a9f88a8952325444f88294e2a29a84f91613542cb54341dc29c989590e24349085b16b42c9b8974d4b93044348c82f0be2544287d0512b4988572822044c8770c21b49283f92e2c44d4c120215a8a83994214a2c51b10d0da1e41e48111a2544c8851422b446d3911b454a712b28215a9aa5a0a54d4608ad3025c43c90d03a922a6a420992564f87f14a46c5896a1351d41f4a70f22045293916a0fa9097228e2a646d5b1ecd3))
(br 100
(k 9 36 0x1820828da40aba9b94d3044150d4645cd3529c3885392a0bc959071aa12a328608ee10628c29cb11261ec9c95d2a21b46a92e232a2849845aa25c8388951e42e648ca709616c9582391614e4983c92a07e19c3d927162af943216a78b2a820b12448aa4a119216828870f61241c93512e298154a30da1828a88b12a4943c8970ee3545c91a15328229c44946604a6a420da414498772824947f11910d5acbd0b924a22ca991b2022245894311a42c29829a6e1fc5e94209321a829352ca1dc3287111a22c4a8de13128a8a8518934844b94325a2426a8458a61aa5144386911a1d49694329a6b4b59852ca2549f9315043795a26a14e8c8fa08d28c24cb920242c2986f0fa2f48516520a2c4be8a10be2543b82a95a0ee9289ba1614c2348b0c121c1844689524c3e88a8de216a184183925c2c44695f1fc5bcb90f24e84e88b2944d49908d06324a1dc8310a28c8082c4835044859b2660fa2943b9011424583f9322b44345692545422c15c22c7f2b651c4187705a198198f64cc4c91204651b2d61143c92520c4929c15a1983d8ee5c80f68d8469b6b98572664949d08b14e0f80dc8ca8e4fc9998b2d6c3823445b0e46c470db24c4352b02f44689922d0d17210a2e46314a28a4342394620a2585c95a2842e44692b2020c63b9150ae244d50c103e589530652244ac9d1060ee3dabe0fe11a539472b64d4528ad0c620c70ca98ca0f61221d9c30ca22c528792561dd0d07914a448938a0a9e51d6b093086b5a6d85a12229c509051241fc515270f24cc9283f92670c8c895ad611a5285927448424cad1221c4528770db0da4e849ab20f69588d9066a8de0538f68d95f18b4ac29cb11121391ec9d04e8f63b88dad6494998bb87b2a64048c86f1124348b25caf)
(br 96
(br 94
(k 7 23 0x58c3985d14e2347d2de1062b83e8de1a454caf1194156b24636c25c7b07d1634342823ea362a44d05492e1d4349022322344b9271e42bc1cc4686f1022c465c7b0f24148092e2a8538cb8be49822d6d06b1bc9589312329c9f1412725a4a89232369f8968a9202485311650a7414918b52665349a9412da36cada6e2d63644a8b114e6b49f95b0d65ec6d88125624d59)
(k 9 31 0xb4a162628ca0a10b414439951d646c26a408852ca2542bc24d351722548d5748b1190a304f9025389721611955cb799f142544969272c6a9a6a27436c5ca0a1164e4a99492b651cd49812ee5749192b25a8681264691657851a36b5a624b4414a72be4342b99309648c2d91b02f2e4548469421b63b8670a721c36c9a8f621a2e55110d1812e45392609d2a64f90523612c5c8950988b927c3489522c338770a721c4157709a93e3d8920f62341bc932bc4349a8c212657c6d86128e48ca353c28c22c2a8d312e2bc36c4941413e2ae49a0a5c9391054c44348290e1a6538d91051d411a49851a0a2bc5388713e3651925a4845d4224db2924d44b8a90aa2de498a9a624dc8691b0bbaea9089092a40a820291356bc5692d0ba49c3b89a90611a36c8712a28436ca908293e9b9162bc4b8d328e48d3f08715e604ae86b13a20234a42c3486d14e154ae92d2468693722a2749304992a4d54d14113424c790814fc428fa11a21a4d54d24621453811ab5a1a4846c8a70ea4b4989373024fd410af14e37849a2a54d3305187122c5c8d30ba544858971521028a90126e274348af142134c094d09307527c4489515e216c08530de27a2e4a6915284a882554126a4c4a796b54c604b5a321024e83909f34c36c871374fd055642b21a44893e4843e8a726e2e48a96a1462668688727a5742a86d1022468a8951a64144b8ba91508128e829712ca2a4a70548fa49c699054fc2864084a8664641f47710e2bc54a8220a1d4539151240ea3696a165232204a79461d49989115a50c5495112a6d85a90d2322048a9050a734c29d231524f86d93724cb1))
(br 94
(br 87
(k 8 31 0x14521a2349986d24c2a9733562943493133640421aa286607f1322543687911a08e3894d57c2b987262404db0499012d6af83312c1fc8318756c4489aa361b68288daa630e07f5e55f2e6a388d8908af88e49905262958194449161168693e2365ac9287d11a54c8683f8a9a36418d68ae1266a8988f228a5ad5b11b4041f4499211122b4db1bc24c3f82a92124e37837a8a4c4ac8892a64145c837a363983f88310a1b40594132e16a198990e615c4985524a1f45c86311a3d8be947095504a799b2e6594ac90526a5ac2e4a98418e64149aaf2242434a51475345cd012c6538318b51261ec5348320a58845857d4107b54c4d51b0729084b1434042424990128e0193f0a756c1794d04594eb58a9a6629a9585396a1164ac891792c497)
(k 9 28 0x1c88910a4189f11b10c0fe4b8db11b20c7d1592644844491615442c42c8d92d4049b923092564928db07322cb583b0ae508398e20a12023192a1122c54504fad6174458952e21f45aca115326e9284491b2149087b0630e642c8d92510a12480896a1a48dad08b514a709f2b62849194728a36c4051b2569f83289f28a1248c8a10e25284049f14527c6a8b52248096d2622154106319c1ac9909f1bc124449590da0dc57044b2e9987129e1062824584f9322d41cd3329e2047f08d9065884483788b25c309260c21cca283a12642c468810c2224ad14108b24cb911b29e2b450519162204ad90b2622e420545145484a71210fa27c5c9422d66b4db03794e48c3583590614a4b881242285252a42d452853ca927a152b885aa9a4b49296b12a294a712125c40892a6216a308be8ea24a13ea68a124c25ca99aa13129e2349c96913155cb89250fe224528b90fa2d4a90e2b289e92548c828f2172151144388812d620ab89164ac465310174beb1611c9887f12a458a729a316d69511451bc3285489604f916c58a70fe52a422a60e65cab62b61d9471ad092ab665cb91ec27c484971021fcad84b94a0fe9285c9061061d83f8ca12cb5af613528a5c49715350422cb91194c425c9929e12e92841ade858204a095d2b24143893124a2e48b2a24fc149472b69b81e50b1974d4ac84b0f6172b58b59024fc9594715c26e29c4fa6a6b4ae93f2d6808d292124a5049b8d2b5a5ac8290146cd9))
(br 92
(k 9 43 0x568d92da41c3b9310c21b44095f0e2458551d4488eb23619ca88a3484b593f0758ea0ea6ca4a5153510a1454d4a90a75949c81b69a9d64689d1a626a4b8548538929b20f619c958770d66449c8ad152459510d93ac6996512128c365312662343887d4d428c9d2941d64e8a713e6b4a38610ea244cc86d1025749a9320a70b51b23189a88142c38885a9e19c2948593a0b542cd306c94a54a4a2629c97320e4ad590bca824d44195e14603a8aa2a54126258ca2a6a0ea2e89f062574a796b2ca10234c4b8a51529285491a2c65782a88148c5048519724a4c84c92556428a29525216484ae8a10c24e8579210ea2a24687b10b1345749f125214a29812445044c4a54e4145505212d653d471391e4930958ad26e5649e8910614d4a7879246234859261d428a9288510e2943588a15e4c9330da27c494b5354246928a30c249c3a9ad332524408a704ba4a54cd90d942c42ca9922354a39621260aa2a45785194e11a698490da1a424c610931d45752116b4cccb93f4d4354519620711f49d24a08a654c497d0aa19c428a30f225c6991b0c24cc3e947364354b545414a4e8d30a3aa20e22c54112334d4f046a9e4f88d8772a434d3516a0a3116a7a2a0a927d0b14125c3ac518d60ae1eca986927e4cca088122a1c425c8d16a2645783596211669890a1668d9714128a1549c8a28a7a2a9a8b508d2a49082e8b542c24ca78af34d2b09d2ca12246838935264234b109d1d49083aa2a126548b541c1c4245351524dcb98b516242cd514e86825c3088d08529cd915a1a68a84909f14e4888a92624a54c3652728c2c4a28e222a22c468611aa29c588db126508508a70d922c49a8228a1624895e12728c990a09a628c6c99922a4941a64c9224e822d454c505)
(k 9 38 0xe66c94729a45415b13c4c86124651c8d906154b10b128c0fa6d9232361548594714228c9d0a317c02a8fa4e95e264428de24e5a485aba4dca492b27248c2d8790b23d93d0ea67ca391b1b228c2a9010c62642a642d5d246404a388087e46c2a8a320ca507516220c918992441ec1ec0fa4f4b593eae99f0aa0ec27c630ea0f65285d24651c1424193f13a214319466a8106518732ba214349aa1ec5903514328e6d9691463888c9324dc2850b0a14ac3551b1fc27427c1ec5893a6a815cd548c20c690a21743785f0d51d4858851422646d09f0e609c2e86f05d18c3890e07d5ec5b51b21649441ca103a0f6a48318620d20f64189e0fa5188d90b22a4642f8654f44552b1d64b8154d507b1321aa4f8db0a31f43886d1fc3a8d94d415c4f86f0fa4649590103a13e5095204e93e8c8db1220af93e4188c9b65049a91b2561ec7f09f49c2748717127a5050b1b219525c4889d10e36c6903f93e3ac958a323651c4390b0ba074249271b64fcb10969aa548d60832c43592d2464d43494111b5cc3e91915d27cad8a910a274a707514a2843285293a458368a710e2444d49729a09c508184d54543787b03ca326d88a95214414128cd54b436c4c8d216d2b28c9410e2244b49352023a8519012941d45887f07548c3d81390e1bc5296912d29ac98db4345792111644814290915087244d513213e34827c319aa578a71165685044488b4049691521a29c95)))))))
(br 159
(br 128
(k 9 38 0x10d1272665a4369ad0ea2544295d2a26249e9712ca534888a12f44e89a8950fa27cde94126a0b0aa65fd352d2b697a2844389908b2444444c8a1a4e69a5a2869e89aa722224eca7a6627417a4da0e5c432d652d451849c28a2241c2f4991a61114b49f13a24e3495e132162b696620e2825aab2282408939820bd41c8d0af36c2bc6092729a204ac951324445370bd04b4b1584b52a215c3c87312a214598bf8cb434434c10a38fa4686108f16619c9e8790e65443e93216a5085886596a2144a951142444599223641625a93a17a6d85a90e09b434434cb34c3648112728c304c90c14dd2309196f2f44b8a315e2749988d16232ca50324cb0869329a9492869693d26e36cb895929a20452a8a09ea46246aa9b52ba5a4a99452de4cc4396a50ca88af2b64dc8689705722cd50d94c436c4a89113a28c588a51aa2d44d856d5d2aaa392316d4f44c94507d324554b5931192294c78c10b35149ea4e16d2d2a09312f25acb88a32922cca29521b288851d412e24dc989550d248c3a897102234889a68d8bf8589594ccbc812d3b11aae89707d28c5654f14521a4f81969194b11ab683fa6a57ca89aa0d51d4b30d51843548b102146276609333243649988144515)
(br 108
(k 9 28 0x27248ca08812de50caf9530d493d46ca7a6a5e4ae8b529a19620432c4b8a311e2041793b2a65486593615cb785ea4e136618618cb34ca18759634d45255b15105455f2724eca9986528a124650440834a6a24e5c847a9217a4d89d286122246589a6828699514c5250a0a36a38a8a665642343f89b01a4b94d4409864eca492b14b46c284d328a2a4568989622ba30c7d0c3256a38cb08d9625a8a7a464cc5bd254544942cc928c332ca389b1252a630c8109ba4e4d49f0ae13730cd312b28c1a695827a9aa6e9296a07d1326194a9287f28215c3487712223424aaf96228ca396112a5648f1371662d54307d24a2d4468571469185a8c32764dd3308f45424e619352e656c9188327626c95a361592cc4ecb11432044f51b26a14f4d44b93b106564919772be50c9394a08b4dc9f2f41669b91b2b227c588619a649d310bd2b414f495511064d41b4afab625648ceb12511c30d3b13546c8a8a88455634d53d0c30b54d45504ba6a9884594f15b2cd430971162d4d32e51112729e614508a915a2d41b48f172544b2895a665246089d28a4e507)
(br 138
(k 9 33 0x652449996329e9a95f2b24344787108f284bb85d10d1a46d8cb0ada7a52410e9a8a12d46492b0e26a8262524c930c4192b2041225a93e16a2349994912a27c9881d551262514ad4ec1aab0a8616a888324d521a46ca28b50c94449d95e26a2d44086910e36c4f98722220c8d8971963588889a91b2d45794534c32c2b49f0e234cc89712a22346491148c244389512622044f9431a64e86193d2be48cc395d2560b6698810b09866a94313a8282d4285233541fcc91860ea9d851a0a444358812cc16a91a4a13516a51c568519864cc28d5f13a3a9430a22223484fa0a2046a89711a2bc699721020cfa0e619650d258cab93b11a4c41d4612866c45795d16a13e6da6a4e427c9d1924b49184e8c346c2250d1591f430d3330413e5a87d24a544359311822e4a912d1595b4186ac9392de5b58530e5fcb89732ce1746d88128a5845dca2963524a78be85253b594b9a361aa9e8a4a4a2fa9882d4cb1a61a6a789f2a221a608b91669184ed1b2be1cc418970e2354a78b9246274b68af32448ca48a3a5a998519511860fe1f4d316a4b5110959864c430cd341434ca28b550cb1)
(k 9 39 0x25a494b895921a3242e541152282a884dd1117a2e4518c32362ea6989b9252923acb48ae92228ca68c918696892a8a53c5247d0d35044e89e89e93a30d050e222224a5aa6624a4682be929054f4bb94d2b2504a78c34e42ba9982eeb08eb256af9452b25fcc4a5a5cc4cd4d3966c4be96313348c115a52924e49b92529e46d0d03989b12b30c30c8d09b15e6987f244a0812528c5ca2248a660af494cb049511244a694120a4f8db03f9a691864966282658a348cc785512e584a996b26651c8d8db02b2cccc886aba4e49b93d0cb5c4228d5123324a697d15a49c325052745eaa228e5dcb194f24646c6990524e27c9e98225628e24a919573021549b9492763ac518b32a636c5294d08aa88494a994d276a89aa53c5a8869494cc5451b2d212a60892a7221a699271452b25a49c94d16653c9b9611a649c60a5a5496229215e28a4cc48d410a2a46a895d1414b49c89cab64dc244529592e66185bc9c959544ada9e58a1a4f445ada048aa2889331374b4444968b51fca2a8614129a2a2a29432664f49c856cb6a8e28ca28c32c253c57d2b14234c9e89f286969272c4a9a0e15f20a544a988d28626e9394120e2046a9451824e44151b2c45482e8bd05ea8e969371022948d90529a1469184b4b5354459691514e4888529a616264a1a4488d89ba2298935))))
(br 167
(br 55
(br 108
(k 8 23 0x22c246464b32a629c9a9013046988096a1429284c91e0cb2d4a504c996548a991a1825691b1b108096a0ae54a362325684d2d629422c790664dc23c18295a6e4f85691b2342143c88f1331cca7038aa22cc2cc9914a2541984911a22c4f8f626e0fea285714e1821d88b1664985483491e1346507909b1fc4595911a154a287d1412a46090520446c494495990ad304ba936a997a1968a895a366095924a4d43487511b254839312324048a91109524e4544d9192d446c46ca126a1fd6b0a12040fe5b4a888d46c255372be4644f9072f41a6b58ca2b21f4698552621a48288111a2443381c94e4783e8b52e25249893512a4544890130aa283c8ae8fe4cc46c5a93634c1e5450451024055f04090b46d49069a324944d88d2224784d91b0ac46507294c3)
(br 128
(k 8 33 0xa746c5784f1321f43c8632764d83192a14e9b96a236529511022344cc6a9920f63249d91511b354918710c656c852d621c46c3c91e1422d84392205a95e5e88d1024c49d88522a136648579121dc4558311e1d4489162366d84b5232866584d89d86a8da5ac3885912a2944f94d2bc9d10d22a3549301f51b21a969572725a4998770cb2342fa8da4e5348394513a2048a9523ac2d48d9a611b2d46589f2224c469a161152361cc219372222f69388892a57c1d47f0f22224388d94a11610ccc86110e18c5089542c6996a234a885a90722a4f93114e6182d45ea462fa8d8939922744354d0c34cc46d3913323659c2488b12230ca98c915e275310c91e44d55915341c2744cd3545446c9a96b42cc1)
(k 9 38 0x2ba8ca8e57aca26a568a12e256440949262294a6a6615e8d8a3a864dc15d2b14749c4649da0a1192a222c4387525a609334f406095151caf4348d9052341ec4ea4614551c3183724622c2da8223c75811a6b5190661149592324e46cc49412f45295214a24c5492321a22c649661922f46090532c2bc49951142414c487516646ca0a4a13a4dc9f0434c126c4792527a5045985293e36c9a88b10e13d1cc6d996264b505aa6646c9a8a921a5445e9051966a84653311b26c939860b50a524a464c329c4c92d1522bc4990d196698304274c9465070b489f1532ca2449a8c94b49396d11a50ca894e204758c31168888691b07728a35a2564649aa8e868a11452b4399052362ae6199213a3a85390209d3049f13548c305591311826988f1961865a88c8cb13e46cb0846c918fe23c3688b13e5a8930cb5444ad0511930c409aa10e24c3048d2a488a2a2360a726213e5bd272365ad0512b5044ad152662828680aca721c4648d3043f8a5105081245450f62324c4a195b11a524a091521a1ec4e92b3249283489123c464619852865bc3d87d0ee1943f89528a23c9592532c2ba528c3236454b50c91022744f95f25649c3985b1162b41b95511e4943f87511a2949b14124e4ac998a511e4944089d0fe5082188b12a4545a86094e4d4b586713a5541b92528a1fc5296622a294a90b52642564c5052aa4d49987711a1828a8a10ca2645288f28a49454926199454494869815a465905199464c38b48ea5743384d93a184ba893192204b09513541e48688914e46c8a88f4450b)))
(br 39
(br 105
(k 8 26 0xc11d4428650e22242d87b0fe4943e899514858c120a54c6587f096123102538c613418c6512313686848c4d274b110d16a455550ee09f3044c95a26a2d4659162a61625a95e0409822d49f15e3c821cb50fe2549a93110229c828af29426c538a509b3054704d46c42c4f8a515a41c8d90d10a1e48a95126218434905102478458b122a274b90b91324685a8ac8872c429ca50f215a195470b114e808589022161365a4829622d4c10a71351b42587b15a2d42d92b0ee2644597228a262529530a546c2c48128e22a808b9364c3)
(br 145
(k 8 28 0x3e80dc0d23e91918c3b84d24e588792aa2b48298227c9a853166264528430fe4941fd3307f15b3648d86702f30419d3b29636c1fc1b0864ccbd14724e4cc218670f24543087529625a518ad13a46c6d88d2a2478589150b311e205bf17a16a9995113e3ac4d4c132c12d28c928c24d48085317a32c4c87d324c68a309b49c26cd92ae21c5849f26a4dc21c3b304155144c12b43c8850fe26413e6097a13b324b311b5145284d96a11946d4b11e07d4dc5a88c91e6586482049b3049d05e96a6d88d0733aca7)
(br 155
(k 8 36 0x2f4958a522c464a72da4c493895292264d911914a2a885ab21192f4858ce116a896316f2b4504545114f45f49889531e2b42cd1146c46d3909f2243d8db1461462d4b111b2164e85ca8e1125852d09d3541728596311a2248d92d17d2f50d10b1b22c45ca6624a4446c8939621668287f11a4b48c8a524429c518b11222748692d236808eb0be97a302588488f228c46c9e858a324085991a54428d4711920a6d93509f554c1060846962274c594b2b6254aa93324e5389924a1f4298929661c43d88b20228a9a822d8142c4047f0a71e4528853244647583ca164c440853a664e4a884c9b236c6481ec910f25285e90a0bd24e5a8d51925444c8b322c3648592a16a2cc9d111414464448d9162608478c127ccb)
(k 9 30 0xb125611a1b2619721f44d53907d28c365271154b442c3d87d29224e1168c90b15c6da361b22c44ea4a0db46c4ea02091444b510b16a2f461963202216146a89491664d4aa90122a55cbda764942f443a361e50d0519152026187d196494458ee23618222ca19515dc29cb91021728a8bb8ea18629d6f053a3226ca894324e4d4a990b36421826d0d0ea454a18b951c2c4b50b922a1b4318464345c83a8d21ec3e88b2866084d8b61b22684590b244428648f21724c8958b110c2245896a438809aa10e6d86c90113b1aa434a989b0e65892511636c770192a388b434630ee584b79272862243992b2a62e4af0b1060543364588632f6166539724048685393616a3283cab64b46d8a30b14ac6a8af27c4702f0b5136859010d946c1864fab641c6d94a0af1628686d97222c8582d96a1924e857aa615e6a8bd19616a1925794e0fd3309d93e2e46591e1722742746ca4e216808a320e222404b8a3610b5055b12d4341725ed43454514c310b14526c479431663ac6da8e0bd127365192ca6fc6192d1274f4a49012ee24ea3865a2a3169c8a9a3623651c64ccb4c45bc8a9462366d88c9d6216868a392741c5455b0cd7309c9714646c89da022769292d22a2a20dc8a8a511eb688d84657729cb88714144655907b5ec302a08fe32c4652b14150c14e8c88f0fc0a769c608c916650c958ae30ca09072029a82c447a0a26a1fc9587911e8c847a1a4048393e236ad89d8aaa6a434ac87f0e226a959010f616c8db1e26a2044684894a28a4c93d1252869889521a4044485c9625843649d0b546430cd514e3246089293b14e8d93342d4b))))
(br 87
(k 9 34 0xa720a214929510a8a5660864a2a0e65c89991621a4c8b316a1625e85ea0216220a1c8db3541dc9f135151494bd9111b64b48c8732022aa99926354a2838a2a445330b11b4508492a62444342395328a5e89f0ce1dc4445891e22a28a2568a8ad2a6998670ee5c81624d4b924c4689b2f24b46a91909b184a6946064a8e534548911422b44595b0854453320a28e8a9431fc1268a90528e4b48c8a129a1dd3d04da661928a86128623c9e93a1ec2743f94728659806a8c64d8fa1fca28eb27a50c354db2c4599351161ec5c89d2d44345884cc9aa664b4b497d2b6a395929a1625192612a3b9412860f8ad31227c5a93d2a61ec829821624cc8888f32c45422299a1a59ccf9430f632d0107f11a2326d90526a22c808b3058a8656c9d97a32cc186608e24c5a88b33e2b48291527a62ca988f0f650c11d4513a32c8957c4ec99a0e16214757ca9a324cc5c8658db2a224495a222244cc8c8661ec4596f14e41d272362862720a951d271d622c9a86596f4540f6b7a3622a5c89391b4c45455b306116454a712d2b686866b989295d2aa57ca28529394f49882d5154d430465a0224a9685e8c91d65eca488ca5a1929a846a020eb14d3114613a454b31354953b11b17a2945890526a8689d96f41c74ccb9352ee9585897760c5455b0ae9aa13b574cfa2a26a929314cd4b04a8912b2534549312a228a659622b2294a3845274348ae97124a2e50516f4ac4148d2b60c627c8d8b911a23d151274d42363f9270ce1dc3988f2625343493513e2350107b41c4550d0b124cd3)
(br 79
(br 133
(k 9 28 0x5eb1234261a4a584589011022b4b98b4b0e2963689290a55cae90516344428a389752222c440a3217a9883f85e8ea2b4828891622cc2d4b949c4342e49315aa88619452e6204829192ba404498892622c4a898724426a1fc869451625aa2a2742e48289d08e57ca690d14b24ca98bd26e1668c96916922455d411693025452716224e26a35e8289b1264589522a5389b90d2d44d50130410c9287b14e0f23f89d10e444cb0c12de514a988d26216640811ca524a1a42b891102284530fa4ac3882722c058b30a91dc0eab78f65c823a4e04d41f2e4b093718156d4b0b917a3058b1512329584591a54c56d1105349c254230ee0861f89b1cc26e0f92723c1520f258cbd07a2347315a2243882b1820270e654c46a6e4584988e24e26a54c959163d8b31362963b8c58b30ee11dc3137182b986e12623c5cc4791626c3b9272964ed5f0b916a4e85e88896a3f8298c31621dccb0c30d0b021242b88f28a11e5ea4a2b4284b5105274a6813a5ca4a5889b1315cc2f424c8f4642b692a9216a6090109a96f24a1dcb90e65144d92b0fe4642e4c34544dccb16cd90488ad13a8c89b9821b45895b2be5242d44656922a95877115234204a909d2645bd050c349c4dc619454c45042d4b11868085a93d15a26a6088d0eea583d8478a611a8682e9622a42c4a58e60f662d2708f232d185aa561943ba4a26e2ba928a126a23c5399624cd3)
(k 9 34 0x92a7a0aea324e49689d09255c9a9825444787f28a2cc9294e56c2329e88b276494eb0eb4ac304a90fa43451807e58a3229c464c11424d45695d2d42625e8869824983ad3d16a2a44592b21a5c85a95b2a64d4868b941c29c75a2230c4d45484d4d51165a8890d5274828a708b08b52cb995f16a48c4e8b13043049b09d1fc2c4d315d32c1426a966123355250b515716a28cb9895a9629c1d45b4d46598616a1fc498b124632ca889b44461d0745409690d48cb534ca89530ee28cb492702608f48c6097a22c2f4c327251430d0711a57430d1514a24616a8a9aa1234b45e9960d54554310217a9881ecb510a17a459431024c46595122a88a021512f4b91c535132254528ad16a504a184588d2ea5045b1660e42f65c89915a29c244eb11c3f93d136888b10b91d64ec5a8861362a4cb1110218814452b24e4f44689b2924ecc328a2a29c82e4a1b0e4943f8a30f626c398ad1662c457c7928a32d1509aa2a604b588f14a2cc5a8b10f22f4549512824dc9da9626e8089b85497250ca8a62046a6a29c569726082d5275cc4e84e88aa76698608811622cc2c5250a52d44787d1862962964797a07d2f4528d30a932c4e88f1262caa593b1813041a4238790fa1fca74dd1913d2328386984314624c9d8b51721252e45882299649c5b07f29c49c7b0a73045e86093614629ceb48cd9))
(br 63
(k 9 33 0x2a224a549392561d6968929661252c5310d540424692a2a1365089b94e1223d8d332c458a326a2944384e824a9b95923cb112d0f69185d28e26c3689d2fa478990d21d442c9ba026a82c5250ea2c82aa6a0961d48b0b12942365190e0a526c8d9a613a10e6594e0473545186988f2c50d0cb2541d4184528a71b24b4288f6244439412ccb508f13a2948091b21a4d4518d51164682cc8a96218c3c8852b24d42e88b12229451a0a0ce3646990d2024ac8a8792364cc518a513a22c4c9021150c629ca68612d4ad14103a96a8593908d11e1dc23c951a626cb10ad1343c822c8d96a5288590a0d2116528529622343b8ad2445982c50d11e32cb98b329c214a695920417411e8591b2e2464a50da24a56481127254295351591329885896a51c5650122a6c84cd151274043b851a362cc4a9aa6180d90c649d7508b404368850b22cca888d08f29cb6a6e26e4898657411d2d2be12d14a254c295d24ac49bd2de11c838b32c416c5295f2864089b90b4342d5231422b432d150b33ad1108691914e46cb5222404479b624c264404a114a236538690ca24a404a90a7184195510b51cc4045490a03f48c29a5aac222c2a4650e611c9b14d20429ca8925216a284948896a4e47911b2cc4648592641424c2a8ad24e4646188d1372945489593214a24d510469862951b0e61865382392526c30c5b12511b2c4a29352ca5049b86548c48d073642a40ea4b4928692d49c95126c4591b06652c494c30f2254568b320a24cd50538331165a896ad22949b94510a4949589291928a4450b1334e4a88931661e446a1a5e8589232e61592a2919450a146c22d73454236538b14dc5283553321421a2c52d22a80833879274c9)
(k 9 32 0x8596a5394a4e43c88525a4548083d93a0fc758670ee16c259330e61b24548892614e548498ae0a09b249c3d9162ca2d83d926296998428d214e49c8895d28a4c4929510d23642190542c52c9b9871ccbd01ec3729c6c99702651ca489d20e56cc385288614e4c96f26607c39aa613324a514868d920a444b597b09b4641f55121662c9b94b13217509c7320e5e8932c405e6986717245458abe10734c4886d06619c9b89921c2945e91a2363acdb099a466a83087d26a2944648a9012a642c371aa5a42c4811320992c4730da15212492891a021528a9392a60e64e96a22a0e65494e17a3c85a8a70a92948505b10e2045289914e49c455192021a4a99510f219c4e90b244162185190ce4c43c90122a6c9050b517a40449c631691b28589b0b557c4dd2309b454468672a288829cb524e2a4988811aa4144e91522c49c4088d1524c44b53724a7581cd0b2020fca593925a454af92334c2c4919b6658184711aa2823a8d913a49c0ec758db2c424696831a2a1c4809350b63645391b2225a88d28c26e5a85a9622b68a851a960cc19c5a91211510d0b08a96a57458ade0754549b051a029385c8b116a07c2a84091b28c574368a621612d4b06722c3d8ad9360432940386d0fcd90b985e52c3b8530f61722b48523424e2a8a306642c4694e08da169b8b916f1c4a888d31e31e938ad14e2224286713728c19c331a722c7308b08611b29c3188b0d91d43b0f651c9c8b512a06942ca110b2368084095a2369683b9362364ed1534cc3))))))
(br 131
(br 87
(k 8 28 0x2924ccb29621ecc795917128a5a8c1145504b19431334f44cd6f1475345f47f46451d5310d2744ed3511922c4cd5b1894ac325510b116a888369a6135434b904b86f13a498a50933249595131e51cb194513e2d5210b5064a76555332424f4ac9392562e42e6a3a862a4a8830a6a26a458a38fe192888890b11353249095916a608589a68a88c88b27623299899a429385e84547f05aa824ed273543989f141274b2864ab2276498892721925894d25a1626985ea2230501)
(k 9 36 0xa90971865296526a24c4893916a2e2564a090116a186b78871261fc650e617a136938670b5294b183791263c2f94b1524649d9513544ccad061a0269857cbd48c404c11454ac17a49a5a2fe0f66d8871a6116528931325645488d27449cb916f4340972e46187f3649690144404d8ea6a8732664045096a3648886712634c958632a221c4e9620793545488b2565644988117215a88827a964e41aab7893172235330c34ec58a2a0c31b22f95315221c468c1102404998b109e51854c2aa9a94527a5349db1e6fc438d62022b8430fe3ac5a8d52d64ec2b92d1064442d4332ce10d2732e2ba2d5190c334c4044b8831a63ac6d942af9651275442f4ad0758a9222364cb95149cb78832c45186c9721aa4e90d2b616a2c441a2a24c1723d9a30b92322741b4b51462a43585ea6a4b856c6192e4d85a8fe6bc26c378832beb788c93250430c4bad609d4b55911536c9da8e12e0831ecc586a8d65a99b0ae61c219730b617a63c5095911a16c54ab60d22048688711a2a4529a613649d6f01f28c4589d12618f56c9a972cf85a8bd48c2422025e9592b64349a9152de4ed4713b2e4c388b246a5824e4595b404bd95925a4448691915a1868a8a31275aca389d1262e4588eb2969991e1b222a5c88a89b4849c89908b4d49690d1ab2224b44b95b22a809192962742b68099722a60c958a12a224c528b935426a5c9520b522a6a96204f2d48890d25a2244990148c21a464aea7667ca192d24249c40553246274235410b9364c11152024d47f0b115922c8c823c8b3646087921a5e93e0a3454998808de2c4c9))
(br 147
(br 87
(k 9 27 0x3f2e62ccbd1ec6d92e2822a51b1aa2242e477146a38a3ade14ecd83d8a397a2344f4a511609c449a720c17a9092b192354a9949336224acb0627c05ea362353d13a324a71bc09d2369eae62b8a691b2561731064ea8e3f83254114a5ac9d9531af51c989594cc624aa85bcbf9695545c88d4ccac8a1aba41587121192264469532924cd35090a8e2e51111129a3249a94513a9689e91b0a72e4649872a627c2b8649aa92882851c6d9aa23cbc933484a988ca822e496abe05a92129a8c8b94f4d304cd2529a5145a97d14d1aaa389d8562beb18a292d4f42faa288d12e4949d1532442825a9a68c84b94726250ca88911a68889517d1aa274988450fe29c8d94a2e446492a0a1054940745746d4642c911292504c908c8ca6096206551c46859cbfa363253b0e623c4f96316229432e484972ce4ecd52864cc2c28d8a526250d1109f222c388dad62620fe2245393113e90a6a2366989a9475cc25c4593328e28eb98992d6504b3abe282282a3a8a56501)
(br 79
(k 9 25 0x1aa32c928b91190264cb465510eb44448cd31191d634c43083304b106b24a9885052512d2d44593167c13a2325a88b2d29e85e4d4494698b51724d5830d54842d43ac98925146274b126a4447f0b51823ac3e9432c22a4568a297a4c4ac8488d315223c928a50b114a6586097a8c852aa60a9ab28ca5a1214d4ac972444a70a095d4f49285c9468286998612b1ac9e9051360d623c4d88130ca083d96b1fc5a89e99626e50c570a90fe4955f13d25626cb5b0667c6985a98216a4e88897aa89532762a4568b32be274408a695132c6989e9820a95458d13767c5a888a828c8c38a8ad62d52304e9622ae54c1682b33e124bd17230c67c5717f0cb29cd315360cb183e8c31325fc9a92557c50cc12920996ac464a703a0bc569493069baf22221d6618830f62b53b1365ac61c5d1e45894107334c2c4cb0889a6ac835ac62a25286190224a414b91590831a68c93a15a2e45e8a928a2d5350408d22e448982b79b207923c32cc312e34c5684dd3d3044152b2861051b25390217a458651aa20a4e912045a7654cac96a2dea88ae9a632c1e52316626e26aa995d3043f88113a2c42465a95d35426a918c32862c45e86aaba9e84d4a996a2ccb589d2b23045893760c2c46c86b30625c3f8a327a2cc9c8a913a222a8a8226e222b093915350ca8931292222a087f27a2752d0d55150114d2922821729a93b18b514a98d317f2565a8a88f21b240a4a2fab9892890b2e988a28d34f4b08b78d912b34d3706905a9a65b4589252a25cd371222a2598970bd54c658504d91994acb909a97254d2106b15a2cc4b95f16254465a9219923d5d1594c41e481444137365591212d4a08952622045696127428a504d90d34ac9e93111627a2e49d41427a2c69aa0a2745e8b129a27a408a6aba26ab795316a5ac989491526085d4c317a294a29312c210c548d9043186a88cb1112c4598605373042a4811311e42949d4050b)
(br 71
(br 191
(k 8 28 0x28e8d96a66cb398b26657cb588b2762a475829d190d2418b527a4644c93110a5e99b30617a999251b22bea88790b146c4596f15a274349360a95ccaf89d06685813b16d472e657c859362b8c487716a5345490134e15c4d9a617a3ac6991a1472665488c9b24049086ca161e4428971a622c584202909aa4dca28992b22c4535111474b43265899b1163651909b524b509d234cb07917246482946216274888811b21ec7585e8eb25c828830d22346f09b9874046c888ae627627ab79a65849883b97220a5685a962396b587306f5ec57ccb0b526e4b84ed37464415450d321625ca711926e5189e9014b426c26c6f46cc3)
(k 9 28 0x6e4b82f35e4eccd9232f64044e8532d6cb9671462320f65a8b10de0f64185329c2324c9a61b234cad053a4a5c8a38d90d329c519861631ac53b461a62a4518d91d65acb388b2aa2324e91b2224d5730d927a14c568d517234c618a30762542585b0a359c3d853a0214e458eb2369b854c5652518635817a35b168097329a3acbd844482b2ea39a307b59c1ad3760c1b424a369372d45c8ad0b917a9e8b101940f25c698b911229c618ad1364c89eae60079326c93d4144946593d17229caa93b20c26a8096151d0b06ca6e4b458959216444066a3a3268c62d01195147464b098b216bd836a4a2f29185b29a2364196b1fc246c593d02c58b12542cb525c20c430ce0d5b1642cbd2926c8368951aa19c9d05309b2f5af0b52b44f48b1753324b4b09862c2202589731854942d54715a30da30b53ac14a65890986698618d5132624ac93527622c484b52223ac365050ea2749197228e2e63f9464cc34c2f4d91614045c880a221463b86c95a0d54849d15113a588ac8d517a2a4b98a31362b4a69122029c8ba84d98622d190b548c1b46c92316282ace20a1968893d26a4b49c8a910b494445212461862c5190ad2e63d8a32763ad3757c090a165492d0f6658a10548aa26444454a5a46cb50bd21439830916152364398a11164885a9d61624e82f4b520237822cbd0fe2a43985329c0cc9b9720bd3542704596a53451ca920a234409a60f64a83d8b52b42e4a310b16a01e6580b0764b48d84308114c398408de03e4d8ad1220ce1cd6732e0d649426d0115a69c9696b2be2949e9412b2534a290534c4046c92a15a45822c39a6e57ca328e61ade23212e30d0b29a48c9e94714540531))
(br 133
(k 8 38 0x49445a22112b494d26e05a4c8ad142618d90c3574a9861a8a0fe4a84d8e60fc15497073504b50f612e4084daa21164e83548b06f0d5294308a110a2444b88926c3d9532c21164e9112822052111a4c48288298226a648254b52c42f8649061363541fc971021cc26cad1825e84b8ae837aea61cb50792042d4851734449896107f1324f49888328a25d1b1012742be13a378370ae2e6279aa4d4c388312e204b08bd2225049da420ca4888d192202608608be5982e89915a4f4b90c312e254278672a21dc4084c96104e5ccc385705e5fc278c326e2d4b311a3245e81b96254c6099614a354a493711a0ce6589d1622cc5c8c12a42944189734c4dca7)
(k 9 31 0x60901192538a513234c2955f2b24cc26cd51195344685f50146c304809451162348c95f1213246a8b919634d410bd26e9c880a5a4c44f5250c913d0a73248096b24a4c4ac8990c9464698de14e5288d1522e44844648d93b2a2204468de2e4539664e8649010d61ec1bd190ae2e4698cb0fc3246a9460a083ca7680ade1ac9c93312e5ac9593124a4b48c98616f0d346c408de3ac518c917232c59a222c41d6a88af8d551c418b309b32c4584d0f20eb32d210b12a222c569251862f5330bd29c9886257332e8085aca38811b6a091932e6043c92d13a24452a3611b2aa1e4b595f24a5356f16625c518eb4444045899228e5445391b26e22c5993320226e889211d629a5f4929431469088b3125cc5686f2d64044c88126e4b4a88a92b246cd511a2c49d0b120264afe16a5149b9492564c4548ad0ad3249692517a46d351fc09d304aa93731e0fc9891124a25c518b92725395f1628280fe2c2af89910a4cc928a92041fc4da364e425d372f41eca509b1825144b96a182a9846cbd23454425d3730e1424dca290258c204c1015c3fafe3793746c46c4d95d266484a292b16a304af84333661d3b0a754cc3054c46c1084d1862d4a71bc4685b2d6b78b10bd0fc2f8e613b2a659ca295f18250c1f99707f5fc408790be25cbd11a0c6589061371fc8d88128c4e85bcc334c30c444b1166294a9996312234b936428c648bd1821f44d8d908634c658b10b51012f4404a9101224568294b52024c4408a91322c49d09b3642f48326e5ac5e4a70b52cc2ccc911a3f86ab0e50523)))))
(br 155
(br 79
(k 9 31 0x11903a9822e4508db222ac87f1124e46a92b0a228a26a5a8ad1422045989d196304468b927a414119294c310530440895132274304b3142584548b9564204658b49a627450854aa216a5c96111a2b26094927a2ba82a5617a30c60a6208caea5aa2216a244609432aab6a1609e96a9288d2ae58cb69432be25654895aa22246090515a5849c931222ad88c8574b490d6049a8858c6554c12b6494699450fe2cc3e91124c3052d06308696a2b29284495216a8889ea5a698928d62b49888f10236c49897049aa25e8a89aa2cc604c1172414b10c117a26a24cd34840b12d45c8bd2da2349a95124224c67d791825053d0fa2a52313529a48c9d8968d328ab089da7a12d2d5112b2504988db2168089a95f11a464498ad1662a4484c113a2e4a304d4af8a1494274cb1724ec494d311a9e9a330e5748596913d514415572960b91454945655112a6ad0b1612ae88977296958929514e45048894b2720a6bcae603e34c8f11122458cad111082988c11234041169a8d31821f4a08b318611e2a44087930252cafac21a94d456d112822cc61961554658ad94b1a644465953246604d2977262b9869a5626a57ca089aafea28348b514a2148089d1725153d09e8a22e43e8712862a49897727692a420e2429611211f4828b506a54c22c6f2562628897a48c9a8750a9234218a30bd2941b4ad2ea15a0ae889a6204489511512c423c2b99614a5986593a28629c5a8d0b024c4c1464d9)
(br 71
(k 9 38 0x3e8a54d4329471021a44893912a5055f48430d111b63ac549730c32921e4b09964343ac618d92c25888d26203b3651b2462be584cf94b21a61c9691b28c32c828973540a50b52c454abe15ccb2961cc6a87b0cb51c4c4990da36c8d93b0b53ac30ca346425c3647f14c145264b514a6983f8b10de5444683095236c8093a0c34f4408db1aa2f44c89720a46ca88732722345890d0e22a4989232e42e46c95a15f44416a6c4b115a62ccd94b1868c86ca42404204a88a515a2e4eb2629985a88c8b696a6189516d25c5d4b10cb2745c8a905aa32ac93142c2165c92602ea5a2244a9652668892511a32c5891916a2a43ae544a3b661ec3993328a4b4bd0a341454446547434908698331fc16a5e8de5382a614e318712f48b1b657c758a30b5152588759aa1724e89aa020d51d65a89d1b23288d8a31fc2f45aa162222d4d308b2de1fcdd8a320a4349899b2761ec968c5a1616322c5454b1474ec5c5352625843653315a5bca28afa5a354445011ac4f42587b1168d84592e2164c4a290521a58cb78970f64b4588a35ccc306997222428c6995a464930d31b242c2c42c4bd1aa2a44c945216152a88331162742a57d1a63ad191454c4364c320a1632f52132d7f0d921646c869232224144089d11a21c1aa5a91b20a4349192513a21c2a4a52321965883191a1fd7504b97a2e42f51913a13a5a93b264514b093928e54cad92d26a414338b9222484a882bab6916514d92464ed5f0b136c758889252b22248692d232534438ba8992d4d313b2b2808464969212162c4a70a94949307f26a518698404894ecac90d0fe4948d88d2322d43425aa1627a415450d319942d5f10b2ea588184a28ce14c9e99f3061b4a9947089236b79870fe5cc5d45d4aea4254c659872b65cd6d2b26c8858d92322b25a88b1461e4970d92322b53130d8f)
(k 9 34 0x34c2164456527295859a4658434d0d0b34849685749313a8c8508fa2244850107b2d4204858d308b4049686ca322b4c328e0b90e2498a50f654c469462322b24352b0a650ca2923202445330b9182758db0c10259668c84596a34c365111464b442c5c9252729984ea1a12b5048895328e30d211214046d85c9d64b83053d11a594a394929a204d930c8892125a2368094515a50c8c85090135442cc91010d92ccbd0404b52cc4494a36c42c7b2662322d46d94e26a23242c888732426c92616a1c46093a1827583995216a3644650b20a20a958b698244451d2d0a73accb022d0b0858ae32cd90c127422c7b11a598659524cc0b542c42ca51aa4587521a40422d2d15a6182954515214a6c8bd1262b26085991a1e48092e196354eb57c30c20a619b236c2246197a4b4648c1276404758c6378b103c8d51212949685293a2044896616654892962166468992224cc2f4448991b222c1988d15a2c44888713a538eb0b134c294a30d92ba216bb859aa251ca2895a1a2b415cb10d34044ad331354b44d4a309e9b2434b9961266b685689a94a909860a52cc9304142b9862244a9b2264509112422b44e44a88915a284658b12f4969012464cc868d50f60f258c44869266264528d098632c68461a165b45896a1212cc42d950b24144a8811522345893a21a4844b4b134c22c549260509625a9463ad5f16516f2562c5332026484a89e88c916204a50b5224404a310b16a58868c5187321a4cc5992530c8d06c9864b45a8732642a26191925c5085a95a16aa18809231626a8930ad0f2434909920791664f4d51264e8194568d646c2585b0e615c3d8a113a50c4b89334c2165e95226610d29c4596a5742c4d90d930c204869a6658eb5fc7f)))
(br 146
(k 0 0 0x0)
(br 179
(k 9 35 0x2f220c4e46d1795b4ac8a5a7624c539553460da20c85a1a36c4c82324e9512825855928a272514355151961825186ab9e22aba8a2aa29994908aa569e9011594442024ba4217d4acd312b3ac9dabe12e554a8857d452768c8c120a5349e8d324250c759772b2bf8bf8bd11930c4c9414c457d51122a29712c254c9888f1525a4698b52c650c4e54d166304889492aa1711452d453a3256caa9492c64c488a2a0aea322d5332641625aa7a14513a998a91664f4a1895292554b1a8225622a2742725151932495a66266889634344ec9591509282828a5ea66bc8988992be2d4a08d32e68085049987d2026a8d318221a2d45dd332564c4a297a15510d18d3320264a420a923254429c80b122ba8aa424ac98b1e27209152c388419628c88d12e232ae98922214e9095529214e5489ea025eca8863d39242264d314b27a95a3657806d354be96a5e498961132478c917a2e449879236304b195110e2cca08a748d470bda6630c8294d149242534a2ada2322fa6096929a4545c8c92b2514484d5162594619492b6404514bd95927a62c61a6641420d5d4ec27652c83312312bc94d18646c710a4a66469970464aab5e9989d8c14850b2a21452da8c90520258d411c314acd8a2ae60ab8d54845790665cca85b3ae52cb194d20a42d430b52164548c8a928641455c859435749981bdaf286a094b4ac13a304a99432a2504aa8de5148589311e2c48094d21a454d19a661d6f)
(br 163
(br 87
(k 9 28 0x4d90114b28634c9a9550fe17a3e85a9aa0d54ec9d0349aa29c608b912634d3d13b1bd2130e5a94b1965544490d2c21229e8510ba5c4ac9394544ec968bd2724f5652a60c91aa52ca89431a65153b2c45748d0b10a72356b1432d626d3115126429d0511513d3543553924254c9889ea8a2cc4e41eca71264f45993a1aab989d9a632e608cf85f2b26595d4643ac9a92d2c25b4ac90120a4c46aa8217a5dc5c88d2ca504a997b1624c48a8eb196888b68bfa5a13a36cac96f2c22ee589510cb5145189313526c2b26aa762ca6084d97a8c8b092d4044d4a8a922a6aa94d0bfa7617b5fc9b4842c28c9114c4484a293b1bc2be41893136a18b69612a6514b294d17255424c9a9412ea594a69bb28a5545452d434ac931041a768a83b142a5a661722b28694526a4c424ca6a322d415f18cb128c162648ee2be2c43199600fa96998fe2be8283fae62323d826cb125c52cd31662ee908a691124237890a7a0f61f44684ccb924c648a91668a8318ca87622a4e92163d2b0a287f2424e50116a464608348c125a444828571b61bc4c88d2f2242544bd992282548d7ade53826c4788d4eca495b12e32e9c8a116f324548bfaa21dc1ec29c831f42d43313227252d412c417a284be95117f4eca294e9a8a08832fe324b59791b628c8a91216b5dd2b095a322a44d96d1192cc9d0b113516d5246d94e2a45a97213a31e25413c63152274b134d1b)
(br 71
(k 9 27 0x17ab1a7a126574ca8a942ca2a6a67c4e94d2a224280b1e216c08b697d4e4275331352be968969415541fc03e52d9728a5ec8d96a28ca08b91a69188584b87f2722e4619214348db461861a64189913d48c6d891abe186538afaf25aca0ab6096a7a5049cabe4cd5912325a505492760c34ec10c485332fa21a9d89d346af8d30d352448cb92a62c68d97309710614daf61c27a574d193925a4ecba96a5448d8991852026995910b0da8c8db146278364c34c44c44295927648cc39210a72a45e85e92e2428083da5a172444910a935429c5c93215230c5396212d4cc919012424543c89112e4f4ae8c332c242988ae91b18526a61a32524ac9150c32e49e9b21721724c85f4a914625c8d93b27a5893a1194b44650d12d30c8d88c94e34c4658121625aac8a29362b456496a7a236a4834cc31528a8ba8565194b49711b10d0fe534c0a5a8883558930e9096abf8454c305e8de4d829cb51b61ec832162e44344cd19222544a492127a6589a841a3669890ae617b5fd5912158d6f)
(br 141
(k 6 21 0x9a90d2321aab2a5a204a490511a2946d85e88c82330cae95b4d434c4d4b526430d811193247f1af2ca524829692d69d8444b548d7f1554ac5b4c08873065aca998d2c2554909a361ca0963)
(br 63
(k 8 26 0x266b683552324242c9b1d65144856f1262f2ad85749e9352aa4b499a4220cacabe6a9513864154314321c15f4854326a1aa8084f59548c50d6b20a2de8687711a24c589661662f5110b328c5cca709693d0b21dc378b32724d4b590b1524ccba9aa544408931b28a85a9a62de56c888d32a24b46c8a330c9886a90d26a5bcae82f51916a5d4c094d1262c29190122a44448d2110d524aa93107920475a6616a1025ea7a12d3548ca8634c32c8a96b23234c3b90d20a204468932622a45893a0ac92d11550cd52d4a893118659afe14b4cc4b4868bda2a4845987b2b2bf8db3245ac3c9af302274469491465742d55f2ee16a698c90810b14346c98130c565331d64c52b)
(k 9 35 0x4648a93d25a1829593327657c3d8835bc2160ea3050d10c26501099204b31261663249d2a61522d4a709913a6c86a895a165249e8d92024449a886a5a484971213ac32cd30b517f57c10e16c4d96b2724b5732fe25cb314e24c5e8bfa763254512d30e3ac61d6d28aad8ad94524230cb79533764348c8564810c91824e9874ac484eb0d35fd9f09b48c98803e92630c6c9461dc3790107c24c370a620c6d90b28632c4148a81020f9828c8659aa4044052d14d5142d51124258c970f61aa364659d608d28c5712b21630c219660c367c3b0d91d610d6f57c538be55c499330a642c3d8b34ecc988306636c6598333e51412b26c26c5aa7620c5496b34616d26c4188732d6f1bc67c772a652c09d9460faae434298db0f642c658b365c32c2cc6f3ac00c2da8c8833465845089b07ca69112165f4c994927a48417ceb2564b89d89334c2562fa4618613a4353b61c1aca99ab2d626c7594e07625c25c1f0fc4ac9a9111424e48c92d2461d4bf97914e61d7312328aad9772c64c5af01aa2d93620c6f1260de758c300e2565197f095b2a2041f9353022e4908991d6514b192e0d928c2d82f30e2382d90e1a6a98a763c1aa2424349aa8a1d44196a3045389d92d5fcb685aa6650c4d45a97a3ac4f)))))
(br 79
(k 9 32 0x27a232909152b62e4b095505a46c9026084d97a16a88839ab62425c8a58b52d21fcbd95b2228a8b30b6116b189b1225c4c59452b22cc8c8c14d4b08930fe5444d4a72822650b1b6135304cb163232514498d32a24e4988a5195431312c41862f52122a5150116b242232619792b62844c8a916a2f427a85972172514652ca5443653120a4e4589012aa13124261c6187d2e480955162465154ec4e4234c1162414808b922a4e89d89d1265543f941162264829aa1aa54c889410ee1e49e9af162544b78c3a62a481825553b2d656c4d56d2222ccaca162e65c8992922749c8608bd404658b1434262b58609862d45289d17a4844854d0a888b2e5111152c44449909916a86832a5aa8a48413ca69b228a5c8698b92aa9d8274a69495655f0bd544514a91822cac3a161a533e4c48b08b28ca692131e1724e8d515d34ca58b116649a561820794545c9491b25a89d14d2c45853113b2644c55116b514232404b52b663d3913b2d6e182be35a2a1bc98961292684e989311556ca8a5623229ccf89da022657919750523)
(k 9 32 0x2d65953d2fa2daa989da323544ec9d15213b30c659a62fa58486ab22b6a694916132262c8691513a56ce192b4cc1a69e90521a354a99c326a404b0949346a09551333ac4843551920a554a99415142b25452b27a5b57310b1aa504469332ca54c828ad2324ac4ad7350c34c909452ee5248a8d92d628c50d411335348289a97d1b2515232722669883791901e48469a564445444e94516617722226458a665a92b19234ca09632728685891120a564648d529a504b690e05ea6a5a8a713a2a4438b119234c0a54d56d30c3c9812f25acbb92b2824c51b1fc1acb798515a2d5152d2274bc96128a2a29ea764cc4c8a517a1aa1c4be95d0ee32c418c913a24d211435044555910d534c19531412a6514364bd1414346a8a51328586c8ad12b28d050609262cc6c89d14a0c1274cb093324454c315960c4eca093342d191331152669a8c1404434908b5196584a9945106404a194126a698998b348c42c1aa8cab25949c886ada4d46c885a8a1b282899a4618642ca0a021614d5150b0a66a88658c334c2d4a194158c7f0529b23ac9d9231664644491512b28ca99011621022e4b79012a22c4919532f46d89b1928889a93329a5044ccd52722761ac618649434cc9a8932d65cd1913d58462c9d94d28242c3c961404aa949135414888bf864a2a6bcd187f29232cb989743432c6a8c917a364758498eb234484c34ac5cc1fcb348c5cd831bd5f)))))))))))
(br 108
(br 94
(br 128
(br 141
(k 8 20 0x1565b5411329f98f26e116858a88de08126cb3055a1623c4d8c154c22c22cab59c4447d1372a642c9c9a54cc2cca0a4e0fe53cc313d12a5a82044fc7f26c598ab18659c8588b29429ea485293122c3e8af0732645ec6528e5842a6baa825445a9392fa548a08c796554c88a5a23a554939050834f423454aa21163f82949c92d2c62ac409472a6a49365b4dd84c966224a713d28e1ec9c91f0b8ada979a126e6949d94b0a948c13699a3a2da2d4be9372624e47117d254c488ea164b521)
(k 9 36 0x9d8b70ea4d9471321bc0d9833565fc8398b0765ec398a72ce1ec0de8e9210f659ca8939106ad87f029a4244439ac614f2925795b0e61bd6b13b28e4fcb5a2624e4ecc316312e4cc6b0bda4e8588e92152c4f82d91e4bc158570ca13cbe9692e6184a19572ba4d87f0d65ac9d9392b253ca089aa5a25a30d13097a6a4f49695913e59cab8e610723c7b20a0a51663044fa421fd0b2922b225e4fd212824ec4d51113b0de62c408ce24252c73052ac68589f9215441fca59052164fc29ca90fa2d4a88aa2229683984792e2bc9093f44c60a4e24e91ac247c1511cc23cb52b25f483936186a590503aa7e544a512727c27e479062421d835a260e61542784320e44d1116f5ac8f84184c93e8585a91f2ca5d4bf95b2c653cb716613625e41c8891d08e2348f92d25c25c8129e3d84449f23e1bc3588fad64b4279392262945993f55c9daa627e2a62fe4795d08f53c54d0711a444a4852a3e102a094310742d3322608f4742b89515e48473047a66a88abafa040a0e90890aaea58aaa6222653c3f90731629c4f86f2965aca195709747c49a5a0ae41d3922c16149c9e91352c126a59162d69994f13356c4cc3049f12622c59a162662244794f2b625d3f0c34ed3712d13913525ab788512e8f8898e608f2bd2f1471bc2a51d12d52c22c44a422424d8c314e4f491847c22d3f474614a9abe12a96852a5e58422d2128e48c53d3712d29e48c429374f44fc8f95928e4dcb092125c2bc1d59304e48c1d87728e5449b4cc8282d49a8a507226c498972625744aa66214469134444dc9092f42cab))
(br 130
(k 9 23 0x282958e623c588610a591e8388ca6e2ac5c94924a24a5043f8c126a5f49ba7e584a88a395312a2949b8ae91e4d49785b8c214a8e89a9510a2378a085c96292a2648c1c43c88114a58c9288d1320ca9b84d91e1025384196e27e4f8a2850c7b1824089b9861023e8bd94e4e44788913e4b8358bd88e42cb908f06b27a9f89b2561e44ecc113e12e538218810de2d90a25614a9f8b09362a84b83f94a29c2d85713e54c918564972cc3d9673164ed51042d871ec1e52b10614e60885ac654429c4ba6e2565b861a7e26a478479363384b84c89b0e263cb188d14a3282789923c264b317b29caf09f09f5042887104b2c4888b5aa226e5385b86094e408538951544bd630710fa5c84d89f2142e479037a5e27c8f86b26e296a88a5ad613e858c3a9e4ac2564f97b2a229cb5adea98589352b2504b091123c7349c52449435aa24e4545652160de3991f1721665381d94907154450461a6a306c0857a5614a9f857962254b28a4a160b614e45966cd8448a5132132a588d12a23c544b29160b61bc730a530c5c89a95724e5385283895e8fb0a51caf49ca5aa24644488d2b622c2bc8f16b30cb18851532225293723e42c408b905888a1044494e3e8ab08590248c4fd512220e29c84db0e10b525410af47c9591911f49c29c5795b2ce4ec45a6a338524a722251c5ad351722c45286b10626a24e4c95113522cb308b12b2cd1908b0664782c86912a2344d461083204589250e2474ab055a8229453c9942c1fc4d4ab14e2cc2084d4ab1c411a9aa164ac254c11412c4c35bd1b)
(br 131
(k 9 29 0x25cc34845889f90b18652c9396b0ce4ec204b515e0fe4d955484484c32d25242d53f5f447d330a55343056525a564102a096b1868e8998c360449c9916729e5ac9591328648c8f90b0762649d9335c42160c69c8ca4cca093f2d64b4ac91623a4b457962a28052aba4ba421fc918992046086115e4e4b292d2b250458ac21530f25287f4441451fc9b08122c5702954515e554a6a42474919492d64cc4c94f1364b48885724c2664fc8b1212c65bcb288116a48c3c96b0de53c9c82bc8b27e5290b0af4cc56a8a26426d2711a2668896e27c4748c837aa61eca382d458a329c95b0a523aa589303795f12e4fd530e2458ae8fe2a6a48b193342c5748ea5e23249d130ae91d1f4ac87528a5244aa5a0ad15e459830ea2149794528e62c4b8579cd26c2d8950af1ec4cd2712f42c4984cc9b12642c6713f15e2a55b11d0692bc7f14b27c29642c2dd3d2ba4595b1360f44fc7f0af49c4287509b1ec4a85487d25e4b86f127216618935bd2123c15230c9fa42504568b10a527c484b70a93125b44793f24e578750c35ac29511246116a7891a66594b9)
(br 133
(k 9 29 0x15d2921860ce5593b574a487912a23c338b6a78478950fc4982059b26c418a7abe2ba2f9214ccd58c115361c4f828a2f95313e28a9a916ab8574a498724299ac61569787f28e47c48426690890a4a0f2a48994bc58c9f14322c2d51f05ca5e55c8fa8260427c97a8a2325889798232a1847f12544c23c8fa221454cc4655717947c4951111f54ca4abe2669889089f28a5a4a596b1324643c93124a23ca4a3a2ce9b92e0e623ca78908c78e653c9aaa20fe4084b8731022b44c8f22262a8c38bea4a3393708f121494ae94f13212130d492d24dc58b322428e83e8610732d49b982292b083e8a88b90c4a786116a21425c790972044945b09b15426c672664ec54d374441e40e4672c20ce9b8b914566c4cc5512554460a629384641b48f0fe1849395b26e9a89911926e9288f92f2429889396653ca58ab2ca58c9993528e928352d614f1369295b2d662c3f9312c6d08a5a4e136cb9452da584418ad2e655c9b92f5241fca792f554232458b5186b885154f26e49c53cab1665dc26d354744c43f88c9362cc4294f44424a4c4ab1664d41dd1f29651cabaa68d849c59a6e4842a84309f2e4a993107947427d7b05f51c4751f13720449c4b8b53045589baea23a4588f9272d2304459870fe4d49b8991515ac1a5332caab8339512ae2e49b8c11265d45588b53c0d299a324bd2b)
(br 164
(k 0 0 0x0)
(br 136
(br 147
(k 8 30 0x810632bca393110a27c988850aa0dc998a70aea98b70be2ccaf86f08613c408d60e69089bb160d62584da7e16c4944fc9b1fc204204a3af63d83d9250850974942b8550de13cc59610e64d88312144c4fcb59412622d93723c27c29c9715e2b4b909b1723381fc4f8af5bc2186b16f2dc2bd3314a15e1f4528852e4af85ca3e4fca389f9020fe598409369580f629c8f2bca89232da2b4449732c25549593728647c4fa76256504a38b323e29c8c88fa6e25a3c8851354fc989231354751b)
(k 9 29 0x5bc11230aae89a3a5349e95d2624943e8790c658c7328e326278b7a3e26a5c889b025782beab93f172959632264b82ad3f23c25c8f90227e15e51d132be64c4089b2c619c958614ec25c8fa6e08eade57a320e226c8511a07117c12e9f919204479a513551cae8b78baa7ec88408b08c2a7827897494204bf92529e5eda70b11b422c8508b2e4504ac95b2761dc958630e264cd29632321b4a884babe8f823cab62c22c4645d4dc25c25c8c9862c4b50ab0ab47c46451c8f26e56c4dcab2565649713725447c558b515c2acac87e29e5b93154c1164085591219cb08b91754dc4d45d08b2d41c48f1bc25c50ca710226e5b95b25615a2d8af97219c498f22de5844945a93662c25c278b116a1bcb19562421c4ca8b524a58c61095302498928a512ec989a9725784acab08d1342d4af0de2dca092116b4d42bcb5ac25dc3c8630418765bc464ab32210a2887d175504928a0ab20f24752d0632f620d872622a29baa61161564651f0f24dc5890209724a8f94f2e426cb591e39a6615b4fcab8469574aca191f29e62c23c810f626c7f2460b32144ac6727e10a28833a3a6c49884298118453c9b9310712356d04a0e68c87d14f1369693507f1574d44ad4713f44c1fd3707d2d4116558e61514ac9ba9e26a26e4ad5147c4d4a0a3227e51c8f846aee2ae0e2a795b23e378a7ae608ec796330ea98b189aa420de5788f29e1fca75bd1b))
(k 8 25 0x578a2893a8ea889725e1e445893a7e09aa96a8a369289c88b5c41dc6109397d2becb943126254479454c49b8459315cc2c44fc9792312623d254b44e4891822042d6a294b32e5f49a892a3658c65c3984f11a2543788f2b647c968b354c918892e22f2ab893a622aeb99372baa08968a5a624bc9f95a5845bcbf87711a654a392325e1472bd5d1351472bcb50af57c22d7108f1868e8bc9630d660c9b89325e5fd4108da8e928a091b25693a323125bc4b8a92e24dd1f27e2de9d89f8d615ead84ba56a98ab93f52c12e55a8e26a4652508f15c4dc7f12648c14716e58c6089551458c815cc1945c9262cc2e4ad13f23c47c4d4af2ac51451caf4642bc9fa5611647c7313f4dd4108b11e25c7b13f32e8e8654a50ee2ac4b92b12d464c31190a9a6a30d6f0fa2824d5511472a44d445a4a2b68ea362961cc52c378b72a24dc7f256256a392349d21)))))))
(br 89
(br 128
(k 7 21 0x1233ac9e96112e5742483f8ae08125cae92d0f6a089513f2752715d44c12e2749914a15c32ceb2d63b83f89730c4b42ac772624548e86f2e64f48b07514a518af04ca4e2449c9150aa2144a89d1522945cc4f27a16c49c674bc42c4e96a0c349c9b09f1862d4c103f9572e251c2f9671374bc5a941222264c30c34851b)
(br 130
(k 9 31 0xb70cea08bfa6a51c3c9392524449f84c8c32521e41fd3f2a6b789f8b6282a895b08ea4e51c2da86256a5893a5e27e4e53d0afa824eca19510994d4a98771022ac9491d094986474c9a5e2bea5a261868c89491123257923060a4e2568e89d2ba4a4b895107f1829a93d29624e8c92f15648ca9a9e07f29e9f9130b127e26e5b8a50a530c2563f8b90f620c4d8ce2829a858aa29384b932172264af4940990fe26d2710e5b8c114a5185784c88593e959712a6256a397f2be4a49789b27a15e8c861a7e28c9188ca9ea28172938a31361fc5ba4a24a4c88893727e25460a6a27e918ab1272a625d1328ab182c4972462ac5794e2be544a793526e4748b08b1562561271fc4392f13e9f8970d22ac2ac850a12c42e49112b444c308b204a38a71272bc51a2a27e2043794714e4bca894124a58c4c90b26ea48a79352724ac4e94724a3044fd270c60fc16d2f1465448c89b0fe2de2de45860ab604f22d0b14e14a3f81c53f2c4524952a6618b792708e4dc979322bd1b)
(br 133
(k 8 27 0x9a92112f1291252444d8950b15042b8fe106378ad15208113e30c7f0ca5b8619322522049707f2822643393a1864dcb50c310a254b38831221865885692e2ce9589b11d22ac986197d226bd826cc348427c3b061a523284f96e2424e98293853d6f22c5589491d26e4ac589650ea2948889a93e13e52cbf96525e928b529e5c85252b2864dcaf85743c9866544ea4e24e1fd3515f52c3044e861a52464a49750c31e49d93e0ae8fe61afe0ce0975249a9152564dc8c986978959352525fd871215e425c9391328a4649aa824548109222c4889b12621c3b9672765448892b04319c9797530e2aca191913a2e54f14926a4caae13e252ac8651022641d85128624eaf97f1275bc3d85728e0fc438ab14a2dd53009ea4a3a454aa92724a5c4179412fa464b58b51020fc609370cea781021754926e618a507a21421453ca119c5252115249c6f28e2825884da5e2651b)
(k 9 30 0x544495152420934acb914e1bc2e4b51562a255c3a8ad12a26c5892e22a4b4c312d4d43ad53090a7e9b89fac614f2dc4d88516227c264cb16a1724b8528fe1291fcc31152622e41fd4324a0ec25d530958fe9b895b0628c505234fd2704b95124a618b91d64845689396e4f4ab93b2a622d7f0528a728254c8e8a349c5589b1271365883fada0ce4c91946c22c3780de438452049493a55d8513f0fe296b0916284b70f623622cab037a4ab785492716e2544b85e0de4983f9620de308b787f5ac27e27e3f8a12dcb788890a1ec4a89112e2a24d4ab0eb24d2b08b1d62942363797249d9725e2a61a4a08972521ec4396a1411fc938b114a495190830de2ac509610f21849589317c56c4fceb0ce60c4999705e1049493216f26a14a4a8fe2c45c887111244294771562844c83f09a95d44446ca096247413cb908b284294b708b2653f1110ab46c6f0674bc4bc9f96f2b62c22d88b1564b8204971168c89793f54cc307f137122494b114a24c558990710fe2a48e92e0fe2d82dd3f22217c8b07f13a4a45589e1862d43f058b0a5844c9d61bc4942d4eb1355bcab92109e1d637832a3a454558a8a52958909111624d475a3227e4ad2f0b0a7e57c8c9971024acc19272522de7596328e27e1f92f54ccb14108b14a3f95a898968444994ac9e9252862529091d08b2a41849112e20c4f8a3a5e226ad8a713a23a4989b2324543f91b2bc1629f9570ea46493921121504568a1119474a98b912124c4e861a5226a5a824c972569786190e18622c3fa360754bc4f14610230c5c8a113a5b89495e60949))))
(br 144
(br 136
(k 9 32 0xb78eb14e19c4b8b08fe16e2c84fa6e0fa29c9593d1360c327d5d4a430d7b07f1361bc3e93b24a4dc8f0ea11e328b78c326a60c858a712e47caf93722c22c5d09f48c30c518d322412e26c4495d30c918d332c11229c8b196558cc90a25641c9a8651022245392a24e5785395a5284589546c14a9e94d2464d4ae8459252ee1845597512eaf87315e4549690b10a998238ad1561cc4b8a310a48c4489518629c871331b40aaaa95d10e1954107314e15a4ac1162baee1ec4189b2f226ea98c0a825746a53b10a4f89709722420e3891e04ec9f2dc6193328e4f52910a225950690e629c550ca46c11230c1d86b11e174568478e2b195613630ccb0c20b40e64d44d8a311e6187f2be11685861a4e1961686192726e57d932fa18625a8d94d0ca9d92a0159331a4449252aa0ec3f89f15e534c09165744795f23611e4292307a49ca52d44fc9295126648c3295d15a1d43e91f1125fcaf84cceb18619c388610da1f4449152dc2ac5692a0a52dcaf07534c4b54108b1cc54c852363b8398af0e21bc478a312e1e4a39250fa2ac428951024983c85524a0f40e91b10a12e85855c134d325c298ae9464542948515d2b41ec8f09729c2b9161a64383e8721d43884b847c959a64545bc8a91d1d4859161463888f93f2142048f0329022f62682515a1545a8620e22b4408ee5584288f10b25d27041c8b15f25c9b84ba4e20c25cb527e2864286b14342ca50721d41f4770b521c630a3055c6f5bc41c8f17747c348a726e4586990e5b823e569550be1c4ab1021f44b8a71cc22c5286f26e1cc9313517421c4293f11e6445a8ad1b424c3e95e1269184fc9d93d6dc9b97533a24c539410ea3acaa8ce89eb6e9289daae14e22c9ea6a36e49d0b27cb9)
(br 128
(k 9 38 0xa58859351532a4a893f0fe4dc8d94a2a63297d08f102554a512e28ca588f25a4553328a5f4c491b0ae1ec9b8731424584d4c31525386190e14a42c388a12ac49852830ca525c9f8eb08149c3987f32c194d30c30f21cc3f8a32364b42ae9988714e458652fe4fc4983ad3324e28c899231262ac9b9070e626649caa87727a5143992d1861e4d0861224b704594a4fc5587f15250899b2a18629cd313323624d2f4742942948aa6630c3c89a8a92922946188b29a4e41c92d284474650ea2e83e8da2ea4d45493128a1f455c10251897272c38a92949f86d27c4281869a8852ea4ccaaa6e26a39982152578508559125843087113f1042a83295215c5b4731874dc145452e21b4b51350939632966184da6648c9c8cb0ba4dc8d8ab09a529151332a447c651272a64b48a93565c1dc4b81dc8108b26ca51261f4be8d30ca4b4a88ea15214c9f0528cab0897a0e214578b5182bc84fc1366183d25c50c9a9d64e44f94b13f49c4d47f15e46ca522a2146907585591647c3f8af2dc9d03a8a30a523c8392d236618c12542dd5d)
(br 131
(k 9 31 0x455144ad952962964789b13e4f45096e6cc34c22c7586f24e4fc5183e91f322a988909d2d4b70b52664b869b1216a22c9f0691022a47f29449c698811ec554ca8853042de1fc479a523e4ac5a85aa962e493a9a25c6091525a3a82d49994a9785290b27a5bc4493317528481272272458528aa554ce8735346091509f2143684596a17b09722c2a8791122d45b9390e6a68966185dd3307d30cde86514569c8a8851411d45045492d10a4544b93322452cc10da4e45aa8e07f2952302d4b708634c338a10ae16e54a9a1e4328850e625c27cb927a454968c117429a4fc6992f2461bc309021b43b8b515b13e22c8a8b5136548a09d61a48704f9722dc3086f2664989381898613a2dcb50a52165c92d0b751422c12cc318c22c5b8ee1862a85a8da116a085b8ca24e34c618b91d427e5aa2a1861fc9f89f25a50445049cb72d4510971271d4c108f1534fd330a516e43852926256919470a289f0fa28c8a98626c398c127a2baaa85c8da1fc4986189f0e622cb70aa19429a378b927e9985b8b95045141f4a5274919020a527c4ccb71271a64f450a822ea520754a4a08c08b914a4547594b10a5149f2f256849c9f0949165295e01fd3f2043792356c28c30c8b13e25c285954ac0d6958ee172c585c86994a24e5087f22656ca1a1614124e858d32464fc3f8a355c102618a513e1fc9b12727e548699262b63045ca9616f1d42a9bd2524b4549450d2568af4741d41824084f83c90b11e2aa69a525c4b79330aa22ca50de4e4bd8890ba15c399862d44e8ad15e2a495)
(k 9 33 0x1432764ac4d434c9718226a5b88547cb388f01869385d282a495b0d224ca1a524ac9d92f07d04794a5a9a60d25a97257439919112274988931562b4698cb2823049705c89d294464b511442849949454b88a58c324e14b50cb92ba224479452629a8529275e49f07d14511e52ca496a5481729394a24c5591908f94a699414944d4548d311f30d1b0d0a5e29a9398718230cb89412529985b85cb1e67c9a893286294bc893afe26a4ac8b2364cc4793147413e2d4998d0952a68528ea5e4ae87f15a08f916a688914212c5a9330da19c3f9865046097131eaf85591b0ca1f43fa8e28215527c9294251cb792f2be5d42a4a19250ca4184b0f6184448871264cc4d84bcd32ac23a9389392f26a4648f8ce2248a9750f21b432943126184a992e14a474939295fc2ac8512b0d325c5141f4975248f9350a49a64d48f85b2941e49f1352829297208ea4e618850c250c498cb15225c7f11f17226c2e4c32662faaf87f11e4948b0890ab2e48fa362aa28a9388b2be4bca188512e46c495332744a44d85b972274c12042522046597f26a1ec3b88f29619c458652365297128224ca986115a26a5a8569822a49514127e47cc492501d494885504619562842be6189ca6a22430cab13f47c5694a24c14a9f99614a4e8bc9520d21d4c10ab96e4fcaf0528ee929162523684585c847c8b4fc4487f13f23c36851942454938730de3acb710a1161fc3791d10a6587923623a4b88c845aba5296111b4a41560ce50d354fc49c6f23e2863f82e8f22561fd2923246cc30495450de22cd682d1415f45296e4e847cc30e61fc298cb10a17c4e9820fe3ac5588f24c8113f15f186529970de2bc2bd5709d1fcad82369aaa62b51f33616ebb89a8f60eaa08948da2968592328e49cb50284948ee46c349864ac3289d1262d4548ad25513))))
(br 149
(br 84
(k 7 26 0x29e8a86f14a4942dcb9136275272961a6af92f1461625788b0b091653452aae12e8f8454b72ba838474b712a25c5189b2c25245690726449d191452a62e4b51252829f88a91d4c42bc8e8b93ac63c5a92512527e4bc9d0a54d49b8b913e53c8f93129a9c89f91d12532c9b9350b1464a394f13e47c8a94d4b43021dcaa82944689d2e48c8991bc1f89b1352a2156294218992a23791511a6584d96216e5685896a8593f23e4b457a6614a2351b)
(br 79
(k 9 34 0x49c2a25c8e6294498810fe584ba8ab1e54f2bc5a9751462144488114a4fc4c89506f2b453cb10b51fc4d8ab0b534d1114f4a449c9f87b12a2b44c9153ac1d626a50c71122214528ad075a7e214488ab12655d5133a42cb4a22264238a11121fc4d9371a64588a8c351410b2e4228b11d62bcb89491365144a8d32ba8a8a54c42ac56895262224488a315e2c449a5a1a63ad231271353ac5595728a24a8a8970de22c508c310a294cb0cb2741429392911512e5c88b3041cc132398771261fc9895734cbd9752c247c5c95128222c1cc302cca4e2949f85c95e1462bc8599d2d24b43f8d31122d458927455110a50ba2654513b2741a688a525b94b2720675153051d0b6244b887f14a2c45795d2821274745c8e62d449d11115584a89391154a44e92325a52c75a0e24e2dc24d3722a51494881112234488cb14a3ac9c94b13a305190af19629493825c5794215e48857d4f4444557507d28c50d3f2e416e514af1965889f935264514949a60b09950ee2649e9292dc4987b2c45c4cb12a48c9d0b786b2161fc2888908e4a4468a50f216c508cb12626c9296e1ec4a89110a25c10cb920411a8889126e4742386324a30c3f9192162146989b19614b4a4659392845289922c0cb49c9d17254c9491d26a4442de93a4a2849b94d2162544fcc3116215410a4972274578c32ac0e652c8ca6e54cb295b23e514499151462c457857861a964e43189727a24ea0893a8a28cb91a61164e809c2e9729f8a79072322c48f98b1024743689d2829492330505)
(br 69
(k 9 39 0xa78aba924ec9e9451bc2b9772be528ad16a544aa94d2a615f2aa8e9251225446f06f222698aa84455757c5f029e8e8de69d0b16e2aeaf98614d53caaa622bab094906f4f4445410475575bcb0a6a2be6583795f3044e85545b94d1820ac3989323a32d4f28610b4dd573224c4a0a5214f0a530c608971261c46f0ae57ca894111d4dc928a793a26e65a321292e44b89112a50c5a8c12920de5a5114545acaca8a1192dc699670b7292559451725bce39ab12625c60885a6e16acf8cb282bba6625255c35b1e0e20572ac5ba2a2be9b89bb0626c948a8a9a9f82a65b85b9569986b1366ac30c9715d34c8a8b7abe24d2d05c56f4fcab827a6e534b593b08669cc78968d654cc18932be51826d3f3ac9c94b096a7e1bc42d151d6898898a8a9e65cc186b1825dc9f85746c5a42e429e5caae1ec4d889454a08eb1334b49c94b28a2545084c8b795626c928630861ecb51114642e89994a22a2ac948a54fc15c9991532c8d8c12bc30c408a50ad2dc13cb51822529c86182f28a57c408a14542dc5b2825344e90b1fc55c2ad332a24ec5793f132196759531515342ad41292222455311112a68c875a5222a8d93925a5144ea3e0fa1a68f9ab3061ac3889714f2244986f0fe24408d126a78550fa47c2dc6098712e55d6b4543685d2f61fc8c88924a504af13622a2bca10aea2a34c408c333247ca989b57c16e5c8a142c284cb29a24a4e81c434d8f0fe8a84091226caf85592212e5094d4fc50c9a90b1a657c4e92a2969b85ca3609b46ca5135265051291d64f4a69572a6544a08c38eb22a9994513a22a2dd390eb2ae8985bd4542c3ac8aabe52c26c2e49c96e22a5091315742c8894b102534a989d14a264a0a0a4b424c5c8a12f667c4d93f23e1422ae949862948894d2a652c4c94147507)
(k 8 35 0x618eb1624fd4f2ee50c26a534cb59cb9a2220426657a8e1ec3ac7f27255ca584da4e5149791f0af4a407349c4d8850fe6593f23e204949154149b84550526626c30c5ed3f4449711115644c98939296454264eb57c454d311327434d231112268d82c49f97522a4b43d98657c469a50b627457a0e2524d43f8a10971a68f87511a48c8a8698be2221f81fa261865595f13a2bca315a057c3aa0a5188a962534c315a2265a8af1151f43793313a46c9698211519c9487911534c30d050f61a63f8ad08a9864c49992930434caf93115a1dc3d89b29e97882a3e8583785f282264978a515e44c969111563ac93))))
(br 137
(k 9 31 0x23cb74544690123a4d419c9689f8eb474588852649891b08e932ca893ad646412f46c30d3f22a14a4896303296a938730ce14a46c1d87314223c7f1529a82ac52a6a5787d1262c4838ad2542dc2d5351262c85b846cc311a4e45295f22a24c474b7065952b19194d4568eb0b7276474b591b20a4a48887b1262d4af2ae41c8b07311632c6f0b526a49c9795913f26249c4e91b232564774943ac8a9052224649486f18646c929022624fc4d51d16a5c811e9391f23a4dca92fa1d6b08eb0b123c1fcaf0ea234cb10e10ead93b0b61d6558ad05b9d655c5099339665c9d94b22c4284c92e5f53f12d28c474b908d0a94fc8286f4e44748c86f5c432c93025a9a9321bc9c9524942d90b13a4dc8c8690ea444948b92d449cc30a946d4123a44482a7e1ec4b8690f21d42088310a28c488c31270a08a8a5e2353508a254ac95225a418549021562091b26422c5b91220a46ca89310c34a42526188a4445785323a1044489396e1965a94a1168c845a0e11a5685b88b1461d4428790be2bc468ad25e47cb791b12225c28cc31842364a8de1323e84693a135474b9052972474479272b247c5a90b0ee45497a4a27832c6508e1064796e549230de59c4e45b0a925c4fca315a1454fcc30939963987b27611a4e94b07b56c4bd1b12523a5c8494a92822d4b38732fa62c8d95b2ba1ec61b2e20a4048887511a0ec5091f0e623c568a90deb785c8eb24616ca595b2761bc3487b2de4bc8d8971864083acb72c25888a96342c49af60992a45b92523630c6d11d18512d4753f0af49cb0865927404294b511f28c3789f90e11d4e48d0991521bcba87913a1f49688b1421965a893a024a882a3641c4b51911d2b414a9288ea725c84751b1864086596216e16e3b8b916a2c4439d6a9830c9c8b52a65192d23649c6584092e1748588d10e4bc578ad282284c1)
(br 154
(br 141
(k 5 19 0x2d43292d2525148a94925e4144d881137304568af23a4c44c4b927a4642e525)
(br 145
(k 6 18 0x5b9372664fcbaa3a26c369612a44888298229e9494509b95229c8294a22a5aa4e28c8096527e4cc468692625044c8a515247c951724948c8ad)
(br 79
(k 9 41 0x14f5ec518ad08b5acad877112254508af0a6222378b515232d1f2c234c5388f2024a447c34c1fcb712a2d43d87715a29c5c8a34a4b4869a2a0b512a1dc449a6244538a914630d5328a26c1862d473404bd8539114ec30d1d01cc10c7f30e0fe8f8974a4a2898ad62a680863112859691364ec5195f2825545398209b4a4a791d2f65a48a8a918225ca2a7e136404af0a112e1ccb18618d61ec4c8a314e5ec5793f11226cb39612aa828248af102244549010812dccb00a63a96e292454b534c5185ba0a32c8f1050cb16a8aa7a93825c9e972a180a34449e9728f96712a284578cb14e0b947cc32ac2b24c44097d2da2445482996b2e48b2f25a43b89715949c5aa2a1828295d156262ba971149544a989893224ea288942c2d50128229c36223cb892742c529414745793d2be4fd4b13d1725044c9490b94c48e8ad15e47c5a9512a6978858b79111462a42e88120a3987f12e4fc2e4368a90fe3b888a3a2bc9ea4a1024a45a91f46449c468772c24544089b112254a293125252c4c91d23232c404b725e7584550114a9c8a7875a3e224b986195632c9f99716f454aa9612964ec4448f28627e978c115a4a48ca5a0398432c616c888a314a23aa598662c42d250b732c0866593219653842c432a41749694523e5a858c7323a28cc5885ae6414b905b14e32c3050b16a4945ca762621bc468892824749f8a32b5271054f45588b2324bd37)
(k 8 44 0x8b02be80a3a04c955404af88d53ca5969272544ac9410da5241568aaae202a38631011dcb28a7aa65b952998c316a25a888b794530a658892da5452d0a9284d286d0d21d43d88d10e29c4887f1460ee578a994a574c3844ae62762545287b2b25a8c30a928a4b97d1d61d6888a2a72045956244408691865145a87b405152168f8859494a42a485a621d69b83b8a51d65449f8af23a23a3ac8a88714e24c6188127e4b46999697869831247453d7f15516ac29572725b96112a54885a62564154659372b228ca10d229e2d45394a52c4d89112e23a5787b0ea1b5010a730c9485a93f15e8882be5a4449a647c339592965b8970d24b43a8b52524fc888af2622451549c9e8454a92b44bc98927312564a28b09024dc5291f2825c45a9512e41592655123a4c44d88712222c5088149428a9994b23a1fc4b89124a504988b546424e85894a2a60825c4589112728c9c86914a618af0a544505))))
(br 140
(k 0 0 0x0)
(br 74
(k 5 18 0x6183ea222d4328ad28c6087d1324148894b1d62bc69a0e4c43088b2661a68091b4fc4550b)
(br 54
(k 7 28 0x1d620a2449f23a4b4b69592929f8c31824c49494727a2752729624e9c8889164bc9985ba162922d49297119647c979330ca1cc8588b1028a89390525254c458c30ca214568b513a51c9b93925a4bc9990b182ae816a4596e1543288512255c4a4c129627422d050eb0ca414990ce1cc22caf12e34c4993305789d2d44989720a30c409628388393d0ba554ae86f10221c4b93923a4bc4694b29e34c3987b14e30c5893311542cb923622230501)
(k 9 36 0x54c52cac91553c8091f42ca09371272824c4c393b25e4dc58a3a14a5788592f162454a0ae624a4d88a90a14a28a2ac309624dcb50b75844744553b28e214ae94d2864bca0a0e2ca47539080a3a9688a8992b423a454b748c20ea79252a2584919412e42d51b026445029e5046547c9da8a1154052715a284baa3a144454b12dc9b93915623432caf94b20e5a4ba9373225c4be9472c2244a88d32b25745894a14a98883aaa282978aaa4616eb288517222228c8a8459054549ea3e252b295514f5142e8a52e430d5b1152a430d410af26c2e4ab13a23e568939623ac27a8e92913a47c58979152574b28ab2aa20e584bca2a5ad3907f081514758971522ac4293224e23e8889b2726988a99620e9788a8452ba244588a913a5bc8f8d31962ac97a5a25a9893709d1521151d65b92d2ca4c54511a25c489050b72845184594a13a57855a222b69b92f10a8082dd270b08b922caa94529654c93a0e2c4a092d2624bc5690110a23e9b83913a608554a58a522a5b8b915a514428ab1829193e1020aa9025b9812728e8ab0b75f4a39372ba4c44c92f2465941028e92f32c6104505d49cb494b28216e7595513a1d6a28389564041f48096d28a1752d05ba5249ca18d30fe2149e95f172504a6899156a48558b956447c8a95225a404618ab22a2c85c92d0ca23c8a8c62222225192d30651ca48670fe274a285948c4545490124e5ac558632b248d3926e1869796a0d352c48ceb2d626c658af1862223ad6f13d2a254c3f96f28a4a4408eb196c183fa2a1869d9ab28e56c5a88b05c9d64b49c8bea2a2846586547c4453725e52525053cb59692c67148aa8a55483a02584a89492622024692f107504428b928e2b4588b52ca494aca6646d3f))))))))))
(br 105
(br 134
(br 96
(k 9 32 0x2a44a8b90fa17c2292929e4989b27e1fd1d06927c4486522a24429cb51332745184e94d2ca27c1a97f17224c9a87d0a7952094418790fa2e42692d0ca454448ba12a228512dc3d85382e8370b61fc4589b1464988a9861345c8b58fa07a3689493a1265485b8a94fc2529093e27e4cc29c9d93f0da55c65a6aa28908ca1524285051f3ac28c3ea36244254aa8c330a16ea28871333ac9f91b26a27d1d2043ac554a90934542e447c930ca4bc3ea6a0fa4a91d0c20ee438911390890be2dc329010ae9989d1064fc5ad1525208c1f44d1225187593e2020fe999860821f4cb0549512ee1944aa664b88e90a26c8d91a091594b691d13a23232812a969195948e97d5d4594918971d6a690b13f122a889695129aae8a69021341952907d11b6554118110212ab586909a02aca2dc9584a8b648c5191909e4749c95125e1349482514923a5849684f23248c858812a2ba8410d20aa3647c958c32fa404da8412325449792934a24434939102474ba86a2461b84cca48fa1a4254c0b2a28c448812a214661939082228999291b447ca70a96144bc53aaa123282594618a792a5bcb594d23ac08238fe19429e3e8c319659c6312d24647d5f09313a32c5483694e1ec4189112e5ac8e89a4bc5944096b2a24cd3f1010a74cd5551447c969650ee554308a60b28934ecb38831dcc488718626caa8630c32544ccb08734fc4b8b28fe24653d2914f41c53d0b0c35f447ca71552525f52f15d14e4cca945426c194448310e60fc12c9b2543d84d14e28c208b58d25344896a21648c5187727cb10b10b129d05)
(br 92
(k 9 30 0x9f8a68eb22a16a9a8af05329c30c912461514a46d2824148e91b11528a24c8109d24a48c318ab14a4e49989314e244b153c09d62c9f90510228cb711f1ac1d45895613a47c438de22a4ec8f003ea78eb02c8289721616365c9091549494a3e23cb594b276614b39262fe11837899a3e3ac9d94b0be4fc2b88f18b2dc2ac5314f42c358762664189c849a2a484b591d5cc1d44186f11e21c23d0b46c1d45898609993a5b95e3b88584290b53c4991f4dc2742748aa9e48454a5e0b7946504bd8eb28a2a53f16a2444690b12630c4b9330931bc15f1bc8ea660be588b555c55d7313b2164fd3703e9269789a92109d294588b2a8a4145649aa2a42c5a8589868f85ad33216454851331d646d1104548d2dc4995e95aca99a561846194d2d62669a9492a653c2795b11e52ca293f0da0518eaa8a2a22a5890b25e474918a4a5212926a8a90228a908998eb2944145895e1264d44850b22a1842987d23a13a5b95209d47c888a92d507)
(br 90
(k 9 27 0x13344497888956152162ca91150427cc309f6244cc4cd6126a2a44e8da1164d5712fa1162254d1355a42c488a160b74cd4506915e23c3d8ab29a4fc4f88b52c4cd3910729a2669589131242cbe92a1532c45488b564839611560c4319414b4d08611161334b56b2fa1629185126a0d24d5390692bab882a94b4041a49f12f0e222cc093f26a47c51ab225a2ba9f9672164ac9b91f4443ca520562a4888b12940c316e888ab1625342c4a94cc9a95915e27c47d2b12d4ec4dd4b058a824cd4f0511529f822258a5a295290a91169c852a8aa881a55d0fe2243a92d27e4e49b94b088aba55c9c83d26e4fc978754cc9184444f86f13a574a98578963481c48893e19ca51530f42942d036896b684fa729486119b11f2dc95065a165482dc692221524fa823724e5452029085385ba3e26c3587b15630c859073124fc978a90a324642c8f92f09d01f65439139405590d69624a828cbf9625cc6590110ab582762bc4a8cb2a24e4a4ab24fc1b4a32c44cd6b09541c918549564044b0b748448c611951bc1a5350752424596945414e8883f92a4bc4291f1512bc4784a9561bc9a87513b2951b)
(br 101
(k 8 24 0x52993204254998c2404be8752a24b48a89f2ac37852a4a0812749294114e1bc3e8491d618c4a91a1fc458948a522c418670a2514294814cc4f8932022ae8587312147c0774cc9d4e43ac295211e44844154125496899a2a5b86d13314127416e8e9612464850113627c06b2ad4d2ca4d4ac94a14429493133184404af25a4545395210b2564fc3a94a274458872022348889f24429426c2551f4cc4cc3707d2dc4387593e22a3990b12d26697827d2b2329b83f88a16e21c4995511a4142a461504102308920ababa2a5330c25bc9b91f25e2ba4f852d452045290501f8b710e9f89f25e1943f82f2549d11f28a45455c4aa662948295e12b1f48a92f1154b49193f232444469552a25f43a91d20a368468a58834cc2485492218c564ae92b4b426c6115d222228ae93e07e3b847d2d6244cc958524e42a43b91d1ac4cd3720a9281d52d15227c1a91524a4145289529cb1)
(k 9 35 0x1b440a9e41c8593309e4fc94a2a594aa8650ee414454a8a4a0a71b45911a112248530a885310218127ea28b290b5641fd5135a3e89991a4a4b11122662a81261ccb11dc858310820d42a9011022c83e9252ae554b28590aa2343486d0e624c7508d0ea564499452ca3883b8eb5344a4a720a4e89487120a4784ec9d23e455391252523c8564539112524743a9051b454441a4a124299390ee319210299d65289984cc552340a3594b12b22749688926a3e8448e20d61f51d0a32942243711520e1469990623a2743e91e23e538932a42c4538870e21444087507d1fc3c93520e4143484507d2945192911524254ca6933216554478792524e8830ca2242749325425212f266968a5a161155651f1495c49d8998b646cbe90523a3684d14a589112424e4c302a49491d0ce294b711e998af1461cc3d887044a3e1547d03e93a3482343a96e4a52512e26c2a44e92a13a5392d126444308b12ac13f274a895729e57c9089b4ec498a725e5242dc90a3e24a2c4af1011a428a5488d4740fa494a895d0d25b8c644428a99a6a1623a9050474408751261fd332d253c448a72dc95022869092224498fa0b42e8350ea4842a9354b4205290c2a081e4408999522669d84e8d24440fa4149288f0ea4e88310e2249c88d1dc918730a9a667589c90718c6542285d2564d52d11f0ea1dc34a2a26a2664e8da5b92f12637823e908998fe23eb78348e652c274a514f13c0de998f2266479651d61b4b70a709a4a43b88d5242668f92612911a47c6187f2dd1508f87122a94a5a4448b09996252c3d9370ea4b4ac94f0ba0ee518870e229c979351120d2564951162224d88fa0223e5588f0de1629c92124413a2243a9251d64b44951513b01294d1f43685b4acab92333e4e4b988111242c248eb2c416c1b4b125447cb092d0eb48ccf94e25a47d3720a30cb71564bc4893e1114cc85)))))
(br 144
(br 136
(k 8 27 0x1a411c3597224c4d8a30f61bc2e43e8a32dc1e45110e0f217ca70b923c3e8a32dc4b84f0a715a6184b8de26c4385b8ca17255824ca7554a084d8931841745687d29a194a095f0c213c4b9124083aa4a1564549386f10e2fe35847abe5a8ab92926e46c9591f0ca16e8e8550ba2845a8fe0ba24c8f8b510b172284c32441cc23c58cab102458a6a8226c43897172474489254fc0f21fc8b27a2d42d48f10e2ac3d89b08b30c518859222ba0f4918b20bf9169390b0b529c891910ea4b844a7e0f24994a26a11e5a82d52721625c4994a2ac3b99622a23e4d493a5242c1f5530b528c098890b52944b849aba2c2554a188926e57c9e822d3b2168f894a2a23ead9231363aca710b23e3d81d4b52ac1b49f941122194cb27c1fcaf)
(br 128
(k 7 28 0xab2ba29c51840a1649c839371265cc4f92d2ae1cc558a30fe47c9fa6a1e4b71864a4348205350791d43084f4a709f1e45198626a1848d89b1a41d4aa93314e6084d4b732c41c61916116559422661a49fa2a03b9828e8ab07728c1f4812c21944489b1521bc5392a142488109292d41425b85092d2924f42c9470aa68c9986d2d46591d2362ac9888a9865141b481144154349332742dcaf)
(k 9 27 0x5b85a84e8d22b68f92b0de4ccb70f63046192a55456c8f0821752928a16a2443192f12e2b46194a4541a42948b28423d4905b9125784e97211613a528fe0a52521442e94b0fe15c8b1292dc5792605f24c2b4890d626c518b70b95042dcc12e60ad2246f11f07c2786191e12a455490a11fc24d4d14a1452e61a4aa94d5049e8a52ae48c3d92f22a2529993a4085b84091255ca492d10e24c454b916a5489f87d0de63cbf92f0f22b4608692ae4b4578a914a1fc35a3a08b2be1e44b8a086595246d1f0b7274329150b963c8112226a3488712a2921962dd1f09323c5757912a12a4894a13a3f80e65c94b0ce25c1395d22a49c5044f2044a8632761b52f09d2621e4348950cb0b65289127c26a1b48a902254529420a712222c4ba6a27c1285114226aa089d9332be4bca48a1122194a92b40b725654891294b89414944d42e49a94b0f2274752366082945097b0fe3045687711e9a89a95722c555492be0a547c97941534304a093e13b4d48f8455c45045130c1d432c4187b10e284890c6184348a718615c3f873172274069574a993a4542b8ab0e62a49f09f504a486d2365c44a96a24e2ba53427d5747c63d492c25dc8d8289854ac2e68f9261454ac4fb3e15747d410b956c295530c7a4eb3863d2728256c60a962564d55505296e2d4a091e0a531eab8932963f814a618a22cec289341c1428f8ab196304aa94b0ee30c6726620e24e59c99b461cc4e98f29627cca915156172958999962d52f4a4186c799f1725fc559450d654caa97b0a4a82a58a099629649865b162bed195b2ee282839870fe46c282afa562fe999314750b)))
(br 92
(k 8 29 0x52533037a6a4bc309890fa2d4ac925454a98458d655c9b9270ba22a2751f2464fc21622a498de4fc41c2b567266b297316a0931bc850ad2169d93f0be8a899a4a29eaf883a722843585a51d55c9b89f88e8de4c5111153ac5048e93b12228c9f85aa224f4838a149c8b09d15d26a48c3587514230d1516a5c4a8898a22216a093d08b3ac322af9312d2999392528f88587e4bc57a5603b85f06f30d0b07e13c4394b27e41c948a325e2bd2b1b42664994e14a8d8b1)
(br 149
(k 9 42 0x2244cc8aa3e51c9b89396224c275152621cc49d1d31a5b9532ca16e5089109d2d4a883053b5148c8b0a5224a9b8851562521ac348772a259c4893730c5253312767c49d57115266af86092e2be2ae4f8be0c32148a8c11421124f93b22c2445585a93e888a28a796e26e5a85b93a10a608fe16225261a5e2a62745894f16a8f82524594533e8a95f29a4749784e8de182ab93712e214a09251152a4888911322945591f24d0b0be97326e5444b93d29a264928a52629482c9561dc489691622053f1d652c9c8588ab4b40b728a948971362a45887d15657d150ee214ab98f27e2528f855a5a53452896a3a27e1569684aa52595410a92644a4b512d1568888e837a162645288a96251ca895d28255c455270a2a3a9f8d2a665344b51111154c9c88e93923e9498616226c498eb4bd0712d05b8934a51511a474274a92bc27422a8587f0e62ac4388a93a55c9f94726252c949623ac9c92d1152543782a4934cc4549706f2944d85595e266a0827c3f98f3125ccd7a1617c9b95728e1bc8f8af2be52c9f93925a5b89998210b27c5490210e5a8998a522ccb23623e2fa09d27c2754127651c8ea8a5b8970d226c888938b88c123a5744a8a795d564988971361a48b08b5243e91145413e6090e2344544ec454770c124cad9472dca0ac213a578575152c427d5315d2ac0fa454b593a25cb48a09165f4a986f0f22ac609960a79828a90a24447c1dcb11561a48889f0ea1fc2255330c276a78c7a926343050728e4bc5599f15e32c888b14a441c2c453cc120e5b9572922141f4af232244a98ab2464f4ae9414e42752510b2a61a4888791861964c48893534226c449612a66ac218c332e42c9f0c21d44294712a4c86191f46c13a8f865a161d43f89315656ca392929505)
(br 154
(k 9 34 0x4052721615a1125b8a307549c4797314e4fc9d850a028a84fc858974549895615657811d4cc205151842896e1652768a9592ae4dc8908f2b41265b8d616e53855a62548458d20a91822b4ae979454a2951282142514ab98f0b21943f8750d230c2883a98222494a0212a9b8af4b449ca92ae2bc9f93b2a258c4387526e2843f86d2dca393d2624a444893a164c82a430d2d41d2f0c141411d4cc9d9652f655cc793f14e4bca91614dca293115a4a48293d48c4cd250c10ae9150de4b4b725e4dcc3880a8213f2ac4188b1464b44b8af4cca914e494618458c314e948368d21825684fd011026b4b19370fe4c45092525230c9915742c2dc8a8ab14e18d0547c2b482a3610b23c5791f25a4bd190c124423254885a522bcb505a9525291f49c4a86d2f6234b489126224c7593725e48c5a93912e26c5291909f949404b792f12225c5294f14f47ca1897a3224cb388e91626c36a6628292854942047a8a55c9695126e549252de17c9191f13646497887272244528ab29c5793d2522161522029991a5a4a291f25e1ec3488716a4a51508b23e6087f0ea414cb2220b542c32d4513107707b284c10d2182659110fa2bc2849124a26452842ca795d2d247d5327a5148a96a1115cc4c9b511214ac49292ba4944093115a1dc8e9450b6414518508b98ea618cb23d2711f1fc49c808a116a91885880a4e5483e8a5a164445792620a9c8ab127075304eb09496a2e688897126304a2880a3a2a4569194b41a44449110225c5193123a30424444a0211123a52d2715a968a915656c24e4583d2b652c8e8a9102142544aa9822aca7101574659450fe24c919194dc2849c8cb4bc9f)
(k 9 38 0x2ac948850da19c3d89b28a53c3988712e23c2b86b112184498a70ee2043788b26609f11d29c27d151261fc3aa9257cab95128e47c559430aaa169b93d2464a45752d2dc9c89d1153044a45595e23e13e0a6a8a58a3e4e414945571204558850de5488b11e4dcbe9270b10b113323e4dccb9732dcbe86f10e22a4f88f94e5944295224c4dd231275840de5b85ba6627c3a8a72ad1d05b91f28e15491a7e4e541099a2a51419451d1f1225549396224c428692bc4744cab20b11140ca5b93e234aa93a1494cc93ace2ca94865a2226e514a89972961ccbe96529a2acb0a168092f12707d4fc979230394b42823e96222a2828f9234cc5555d08f13a4c8454b71941165b8931324bc91ace21452a0e16241c2fe48d1123e56c4b5451612a49c93711f4cc21c8909632ca58610331ac50447a0e23e4588f9111fc4ea7e4bc858a52d416a2c44ea4e12d127514aba3e5d4d688f92710e2743295741c23a9fad65444748d1472145258f11d684104a732a20ec493911f4c447d7d107534928aa88ea8a4dcb08ad1565449894d42c2c565099564a90a929447d2915e25a65cad8eb44497aa608f88512e48ca084f4fc53a021bc408a111e2b4579251328d9190ab15a23e4949e8b129e26d2741413709fa3a2b4328892344996e46cac89d05b8fa589521bc26ca70a732c0b1404b70c21e45387f1124dc5690b0e62844291b2643487510221652849c13e58a5a9f87b25e5343490b2d4949052542228a88291547cc3))))))
(br 117
(br 101
(k 9 36 0x27e4749496b2ba09f2bd110a61523782c5155244446d0ee2264583fa4a2229087507d2042c53d0549625a89489f2dc4acc10589321bcaf94d27e4e49093124a22cb091123a4f4495152762d4b30589492cc5b8a924c4ac9b97f11e4ec9192f15257c5b94f1652c48f93d2428c84448ca3e23e5452b1362d4535392422328e8b30ea22c46422d2b16a4e859a6e2dc13e47c6508a1544a92b0ee3044286f16a26d2324a16a8aa1a06523cad94913622caa95726e54c9e93909d494969432624648e8c10de49ca792f09347c948971124848a8d514299847d0d2f659ca497327a2cca99611124549388693e53ca70a91322d4408892522522645492a1d48a92123a2cc9793d1aa9a85b9272264c49188d4fca92ae1b44d8378aa1e448889a8e29c9685496625c3a83a8b127444c8514213e4348998226257889aba282224b52520992a43a8a114e2042249f0893051f089a8e27c8f9262829e84fca953c2a24cc988670f24f48d0d22745091d2b28a85a93515e97848cb10969628691f52423a998a748501)
(br 96
(k 8 26 0xa094726a504a48a0a8a2750d1192045a93f0d28f84f89526a1bc348b34a409f47d451294e4aa89aaa2458898694bc4353311327e544aa8852822d55912926a9384d5291294cd2d097a2616e9a9191d46042c51311a594a786f26a4cd4d11f29c51447d4129a5949786f11a2545153525a11a4f9390ea56494a4612a4a45a91926a1d45c86946c2be45a621b60a74cc635392964fd0d11f6845b91b10d2c43a92947427e4f92d4f405512a5ba6627c3a8b111b29cbe94917153c4684688b2662668e83a94e5243e8af4d44357913526246c348b8962ae85ad1d29a2c56508e9b64d5590a2a660ea9a92714e5e4ae92322646d29058a4e5980fc752d501)
(k 9 38 0x2322849a83584ec771214048a93a2c4274990c221a5a95f14e24c0ee24d012724849293e1263f8869164f4a18548ad1164f4928a71629b93112149c5089f89326250c4d8ad0a949c509732b61fc9e8b14741325650d2424d48ea5a16a242275334a410d2c52313e5545cd2725a24e0b64587350c29d2512313e9e843a8e24d1106da2205a9695d2922224a9530b54d4458a908e5bc9d81dd0d27c1fca11564c49091d29624c4053728c0b54453326e0ea4991527a21a4f8ad28629e3b92725a4851915e1b62823a9451122544045894a1b65a8ad1232a42ac9f94223a2c4931414848a92544c4b4484a2890ae69493b2ca294888a30a92229a8405352d44b4b293b4f414a4d50152424e2a53f2525891913314a5249c8811525349a921434514949111628aa0e5b91b11922a25c9e9354bc4a4899232724d4929194ac1dc5093b2424649294f2921468890d10a2bc49829cb74549e91b2565988392b26a46492a3e08b24d5d14e5fcc8949246214b69792ae2d49394329e5949295923615e2d43d86d94e41c244a1aba1b65592124a2ba3b895a9e8a95329a11a11a24c9286f20e23c3a9164ad3312529e2bc27ca72dd1109aa3e4ad411432cc24c9993729654c9795528a48c4f91b26429d470c22a49f9391212564dca193916654c9f86129a26513125274234518b707d4fc52897166274a29072725884d4998a8a8a5249c86b27e53c1544949d504174a947c41cb72424dc53d1b14f61424c1dd331669584994f14c4d46105329c2345a89f14e8a8234752c50d11508d9152345a82ba8f89336ca485e51f154478792aa59ca991b29a4586313548427d07046aba4952b0a72c4a3a221625993f13a49d3d14d4c4b9)))
(br 96
(br 138
(br 130
(k 9 28 0x29c4d49593b13625cbc96b1b632c4282548b13e57830c771712bc41cad0c9244408418e62144b8fe1865981466192a1743889125e2cc194854044ec65a1616b204599260e6588a75140ee5186f13625c28c3b87f12e5684d06215a254af21611a65827c7f28415a27c7f1462857108b59c12a578a10ee4bca393f276ae83b9b611649824d4f2041465793b0af32422cb70d213e5084588e85725e619471dc4986185a186398349b629e409122c453832c9d92f16258c91a9e4fc6d8a72cd2911f1864ac4289b08d2bc36c8132a2d6bc845aba192a786494212a8084889f9271fc519450d62046d90128e5985994e25658a3625653c8f8a32dc388a1246b281d062164408910a315c3d90b0d22b4978b10ad2564f8cb06f2cc22d1b0b325c5393a09d0d22844888508e16e244248a109a46c9393f0d626a4b91f2342b47522c6184e8621162c86308f94625c810b742c0f25843b8a127a244750a35e4379450a31acae84089a23e2b822c814c49c8a795e2ba41c9d07513530d3f13525c6d93e1262bc2498d0ea28c4896629cb9)
(br 100
(k 8 24 0x22607f4d4919452762148fa36226328a2a562369f8af15f28c49c9e8a3484484a793f256398588ee09391b514978a1254538b32468084d9b628a36c95a660a79161669391b42c1fd21266266978a328e4b43b8db15e4fd290cb0a347c3986592e112968255451dc208204c312e4a58107f1623484689a28c9529e5244885312e55c6589b0d259c978aa27685857ca585b30c3488716632c399571944a45190b22c1dc4d89d91f2464b44484d28cb708d92a2dc6f0a79662c42f9261961a45984d08b24ca70770411164686525e4d41dc5516613624ccf8890ba6341fc792422dcc48d20caa28a78978458ee4fd332445395e8684ad2928a28a17ca390b06f1fc539231621168f92f0a725d0d11f62422c9ca7e2429385b8b112e28c4682d0ea4fd0108b46c57d591592526d842c8b5f48993a09998625d0d1422744346f13b14c1fd4b12949c5b44ea42186be84495e36d07)
(br 88
(k 9 38 0x2529987715f44ca79232360a79868d8499492464ec6586196e0c24d8a5a160fe59d5f4cc2366189e09e25d1f09709323e998a612d46c9db1211a091866b29512be4d86704a8fe5b8a892e0fa348811229f827e3b891a3e1fc4983b8b218c2f8fa13a16c30a6616e2048d8590c62529987e2e2469460b728c65873123196ab89312e2057d0ae8dd96e5cca4945236136a395123212ad2849b1e1647d2bc4a45142d2d50d1b12d64cc85ab20ca126149654af4342bd1f0931cc95848a262fe9f91b27a147654ac92b1334ec4093f28c16c971ad0fa9388993318455cb895f2262e87514b0fa4681f5810b712657c4189744c9885a897564ea90133abe84695f15d14b464a89291f44b95516a4fcacaca09d4a50709f8fe4a48984f10605b434b725e919b601798621d2b29e15c8d83714614d1d099ae22668d92d2864641c53115f5745149d2a249c4ec808b72f61cd0d2ae32ca29711061ac4e8fa14b4ed5d2be1454cd6113b4646d83ea5a474a1939262b2818d4724695896b1226697886afa204ac84fd3341c56480aaa32a89899a165484b94f1512bc9894327647c918409461528093d24e1528d88729c4ec9c9572be4bc8992324e1dc8e89d9492049483f8cb15a254469450ca4bc9da162740b68d93f13a5650112628cb313f23e48c9d90129e28c858a91664ac29c4aa1a474658930ee2049f)
(br 128
(k 7 25 0x8e8b715f2bc909772c2998a11661229a8692c2469712ee594508af166b588509119426a4cc5e4af1352a438951272468a12423e89a90e1ec4f85b9470a21a4af92f2422ccc32ba2d45382a48dae257c448490a229d452b211a3a89d)
(br 142
(k 7 23 0x7f11a166859450ba26c42c0ea938972e42e53f15e28c30d1306f2241d5212464f89493e55c338610fa284a78ea0ea5195f0be1168f8a928a11a3783b8a125a47c9a8571662a47f15e5b844cc314622c1fd0b14f1862542e4a34ec1fc8514547c8109a93e2dc9089730e4c4a70a923e5ecaa855d2b2e24d44a87f09f20451ad62cc9192f13544c28c7324229c931652969984fcb089b2561f4379270fe2cc518af23eb59b62924d51b)
(k 9 35 0x2042050711228c2e51332e2e62262265b89b07d19b22c278b328c5783fb2e2968591a6250d0434af10244c459263188594e266978ab87f5143d88590e28a9f85b8b312e29c7516a28a28c318372262d416a898a493b0ee28d2720e5c8348a490228c8999f12a2d50d0691bc55c4087525c53caf0469161945aaba4f85ac7728a2668694b06b42c435130ab91a2d4598ad12a23ea2893a169d8a58771722164d8b521a25c310b91461d43f04b90253852d0d32c1d4a125a61814d4723e65c839312b249c9f9132ba1eca28b536c0de1fcc325a47ca49331362bc2bd0d11f204358a914e8d83485aa6a27c5b8ea398fe508a7b1a1e452d210fa24d490a7a922d95b0b309f25d431350fabe84d44ba86c38a78c612e4a83f9964c48ca1607527cdb0aea269594502eaae08b29e26c4481530e5f48c9133168588324c3e86f2561dc810858972ca20cbb96355c6186f1352d4659812da4b50d09f2c62962b44d98b25653d574ec24e24c40a2636c9693b29229ca7a8e0fe9186d90d11a4aca7a5e2929f83f853c8b08d1fc26d3f28e18c22ca725e2545aa1a0d26d9274cc1732d44489d1a40fe1943895913a4f87d1124352d12a51442d3310207d1a4a48891871442e89509f1dc8592b2c6204909452fa464b70a790b10249c8b2c670ccd8872e64ac978950ee51456a7612b2b44e91a07327cb90b926626c9305b8fe2e44e95b0ee4ec9585b08925c458931554cca141c2766da3629e5ac20e6187725a4f8898c216eae8a792648c53c3f05b1725a8a126615752ca389b16e1ec908b518646c9393f16636c418810751dc969231fc539460aa20e328ad041c8b24c7d14216a3d886a6611343444c9989512b1554cca599f2268684f86e2925cc631136341f44587b1fc930631944645728e2ae9791b24e13c41d3f1121163b897966468a72bd29))))))
(br 141
(br 128
(k 9 26 0x5b42f68695214e9c8b509b42c29d3127a0ee4b457a3a5886187715e598690ea27e9388b0c323e1dc3093d11a22c9f85d4142bc415472fa47c5aca9a622fa22c7f15d2a4574278972de2548fa1631a0fe9ca1a28e9689690d48c15e29c9990b166b59271860e49b8972a64bd1d2f4224538b50ea14254c574574a141442862527254266579394344e49693d2d45744d95329c25cb29525e834a1621c6f09b2e29792d10a4f4ab93123a44caa97a4dc9f89d23e28e4747f1472a4349850ea21ca2a4209186f26c9984d94e0f618c7f0868fa4488b0852a42d49986325cbd0508aa224b29053121c8458c32fa48c8687d2ca5248d12d1d4488aaa6251443aa20de4844d88d29e47c57a522922f44288d13710b5bc8b0bd2624a95312147c525791211f451457a1a2a64352f13d2921424a88528aa78829292624853f1512160f43087510a9999227a4745948e84323e51d4f30e5e4a28a919211a998bd12a2a22a4971052741f4b12522ccdb)
(br 130
(k 8 24 0x1fc2bc64a3e4e4b39532ba51c3a82851f1464593514247cbd12e24447cc317223e868508ea2142b44d92a48c3365e85e8a21d43490217aa38428c921ca705797a2cc8d11f0c92cd290490ca4484483fa4e184ad8750d625c5989b4ac47c4a43b27415e106288870ea2e4568852ba8f81d93a1ac4b94736c12222c2f47f31e21c3a8c31469e87127e4ac4689515736c4345743495e1462a8124891464885697a1ac538810ea2562449512e2e51f05e94e2544088d51c47430cbd15a85825cdb1661a45c90b14e4eade08323e5388698625c4d85396648cb1)
(k 9 29 0x954a54912929c44d4527251c9684a894a8a5ac4853516a21c205130ee49d1f2aa4dca784ba7e4ac25cdb034a52578408c928c28a9093610b2f4a90b52164e89a91a26a2a49689d4c45253314559447cb79390a716a1f4998c3102184bc93d10eae86f2762160a742c31a6a4ec4d8a928a90845a9e09a9312ca51ca297a5386f26617c468871664bc61aa628c4e9290ee4b4958af1b68c84bc8997a48c649490a936c44c950ea17a9e9391534b4b893f2ca588598254bd0fa5dc468a12461bc42c871463f8b10bd2a49995325636c5792f27e8e85ea3e51c5a9232fa2442f53529cbc8b30ee2e45183d92a0fe3885e8d20920fe9993b08b2bc4197918759453d230da4d825cbd1340763091f12e244268a317240826cc921c192519b607f4d48d06f16529c208970662342a9521352ae524b094f29ca0854afa134b288d066ad89a89711f5144d93f30218646861ad614e52c451535f4438469b648d510a8897a8a53c25cb316d5bcc097a1664689107f16c5c83196a17c378870d20fa224468912761946189793616c349920ba51c5a9452d61a44386f11a42a160c947c9d0276a08c22546194b063465450826940a94cd4557451d71064a8a8f96f0ae9362baa888915109a17c3893a0db5956f29632a4683f92f0ba08409caf0e62744088d10e47c519523e8b58bd42c2d64a94e2a2232a284da9225cb792212d0faa384da46244504db2d448ca489525663497897122be8da864a8a9c8b68998af0db5444b8a951581054939292a295155452426d411a4b1061a164d44593f2ae2a44d8b593531e48cbd1461dc578db4750d)))
(br 128
(k 9 28 0x1262dc54c49c4989b8e60dea9a3a23a36d2f2164eca3a661ec4389f10d694c485e87330c17a618510babe8ba8ca82aaaa86a9a0fa4cc4b92727e4f42a9552d4215851272964cc5a93d26e21d5316e27c618a313755c4f47730a41c54d1f1cc4dc8387615726e32c8993f12239ac22bc52c7f1269a81fca11466548f92f15e4fc27827cbe93d49c284a707d52c6d8920db1d49727206a32c518af1361f4474950aa26a6d8e612a8684f96a9484dd352fa214578a929a4a44887b14636c4389f0d23285b9372661fc8f81b5354a4af89888a0fabe85ea9a28c5790d5741a45393a166215450c329611f30e948aea6e6252712906421c6514b26a9988fa1a0f424e5b8bd19624c598c321a378a290a0a12744a8bd16628c9702547f49c574349632ee4dc5e9551861e49894514e44c91aae52c5183f1cc30c5b8bd14629c448be31257849d5528a4d442a5e2ee9f9922ba5d4c295526a2aa2f49b97d0ca0d28698d10aca84a5354b4434948948ea1245488690a6a4baada2ba1549d12251579)
(br 133
(k 8 22 0x47431aa093d5143a89526214527d2909f4d4648c7b0a474d699519254c359511121924e90a194a685e89d1d44a8630caa822aeaf95315750cb792b44c2a64aa520d21d4b50b694514e54d292de324252ab86f65c5e94725e4749884fa269a92e342134a994d25e254a38c90950ea3c8b526a18c282499354a451cb72622be9da6623a10754c64b2e27a318ae8f228a5b8514a92de1f4658a10ea898aeac21411a4b904090a29c3e87961423e408b311611629d354a44a4af8c94cc2844a4cb23a22c4283e97a1924e89f25447c538a5a5214147c899124bcaf8408de12aa485e90a2823a8655352be214a3a7a2be99af213e2f4338cb13625c3e8910692e422ca114123a4283a8ad2562249530c1cc1e51f2564f43486f296a596e348ad0ce2241cc9b0f625c3e8cb28a5f5290652cc2841cc69166618910892540ea949720de4e9472d527)
(k 9 32 0x6d8c313e2f42547f16e16e2929995f3361ecad97d1b69788516eb6897a9622c4a5772f6aa851c7f13e9184aa7e25e9d8978abaaad28a68bd27e5e5751334dc2144a5551869586155f47c3284e88f94e13e17a999472d24d853abe23ebd8a31222e42f5632fa5a88f8b55441c52f53f13a63c6d8c92aa48ca597123aa285a89d9860fa0fa2244997a65c3485e98608b505a9089186568a28ad935504af95121ac2849cc3254224349852142f456849cbd224b506921a284488732de4dc498b51451f1352ae63421a449862d4c286909f4a41c8ba16a2044b89b92927636d351262e4a58852aa51c750b70a596a1963d85a93e2044989528a9493f27412624e45a3e1ccb79752aa2143185b93a52cc9030cb72c25b4b7aae8ea2614d28a5450d26e274be9750ea18c434814649e854caea8230a868b8aaa5440de4e9710a69e8b8ac25f4504b907d0de4d447c8b15d2dc504db25626a4cd79172948378a0845a7e5dc9795f28658c5797b2568f95127a52d450a30ee5ec9388514226c958bd30c12e06936cb703f9351a49f146948af266252618508a21b68685d12a2f4488b9065514a596a09325a50d4147507)))))
(br 106
(k 9 29 0xe28993d28a9a95e494bb93b27e15a509330ea47c97889a8e48d212ce09f2328992529e4f44d86f23e4e89094e1165c827c7f0ea1c4568872364d4db0db1162b41fd212161d49e94f2442ac8910b1294846d94b13e47c9f9334ac13e2847f03942c53952152584458af0db27c3a8590da26c3884f8db0ea26c54a4229c9e8a226a2ae958a7916b88438b33324ac90a9224a4ac6d84a49f2bc2bc691424f4b8865a9258861d2b06f28e56497a4e2da8d93b2c652c4ac9e8ab4d5510fe26cb897d2d263cbf95f0e2464db2961646194f11e27c27ca123e1b649d2f09d2bc2445084b0c21a48988f10e36d350b113e2849795227e2ac948db22417427cdb28e19c54a7611612eab94f2764bca394b42c2ac30c8b4cd071231452ccb390729e47c99959091ab251cc49212e221c458ab4fc52c28427c9149c9f9232660628f84b06b1b451a6a27e1429a93d2762bc598b4ada0b451d450b21c8358918fe47c368af0e229ca793318c654d09472da5943695926653c9c96927a4d52f0c225e5888940407125c29c5895e0af2e2574b146c80b2a4d4a893f0750fa6049d86049715e6d84b99642c611861642424b96609b654910db09622411c2c8c25585791e0de13f6ac4b22c0b41d491302b48b48af27c2c4309952424ec29ccb23e5485449f29e12c3a91b23222c358871962a223e18c27a3227c459351224b84f9861961a44594e12e4045891f2762446d9120ca598aca1612e27c9d88b09a4cc4fccb2a57f15123e56416cb107f6044fc9b2c21365786d86121447d210ac8b65494623e1169d8a326a41c348af2e50d)
(br 92
(k 7 17 0x1220db22ca70da2225183912e23c5084a4ab1c442c30d110e24fc428a111e2bc5706da3642c6186314e25c870459460ea5ec4456111e3a86927e28d3522693891a960e61c83a8a31c45789727c0c66d8c22a24d49991b11e29c4889711b47c57a1a13e4e8a9)
(br 101
(k 8 26 0x15e5449f9232fe8691911142c51c979525884d8f61bc4381cc99a1a44c6190b13a21a3486f2962acb70ea0b112544c9d92f0de5787510d4cc439b62564b8274db09d42ca485112e30c3aa4e08f254899011421fc2c8630da51454825a1a9a839a42156444b311122c55a564b42c9190c65cca59212765fc9191312e4bcca84aa4e22c1a46f0f61d4438958ab891a8e898195274441fc88a662263784644aa1a49d2f36c2c455a160951a43a94b21a2c4c30af51529)
(k 9 31 0x13543425d332ae4ec938da28c5687907509628c7d0e2578919364188906313e8f85190e588ad0a329c15e18aca07f05a5f4b295d10e5c4b108a4e886a162263084fa6a10d2c5012dc42857885a4e5081b62264f98124634a529082965249f97312e348a8a5a9490110a2848b0a10b62bc9091e0fa8d84f84f8588a12460a21b49a93e554b711e2668586d94e16e1a45393328e574a495530236d210419621684f88a9484595728653caf92305220e594db0db14e53c458fe2525684594647c9593328e3a841236888949710b25249093521629c808972b21424591117436c1625b85b8db11634848c99a86ac8a30889b69390b4a447894a9211e228478db1742c4731290af5644596914686894a4209692310e25c3d89f14e34b522848087f4d42b28685d2424d5bd0b146c9500c24a95e3490b13a13a4586b2021163a857a1a28c228349860be5889f2ac1d48d897156284428952022362e96625244c2fa0b69d9ad1b646c1b65b91b312968be95e27e309625a4564948616550d0a3226b281d4b748412d41c919272269491b29228c478a72164ec8f894a429a84a8ba4042741d4711232c49790b27647cb484927a162518970b22ac4793e10b27c3494209096127a5b91f1a4509160c2284b310ab684444a9011121451b07f22c47d5913e13e478592ba2222acb0a422c48692210d0822d8732a423e15e6550d2565b8899815f4ce8958db5942dd0709f4a4a492f24642d45))))))))))
(br 131
(br 109
(br 129
(k 9 30 0x6a85191e4fcae90d28220c5684797a4bc2ec176a2854c910d32d44694e8c93f11f4bc5352112113a434629aa25e4b85491e26ab584647913a9095327a6049d89b0bb2ac9f8855145189e8a6a4225cb515a23c388a12a2ae8b88204bb29c508a918a5e823cc526414e5ac29cab106554a593727a2654512e8094a04d52127aa28951522ac484d52ecac8710c2284484ad14f40448c810d21d44c88d2824fc9690e28a1625aa2a25e274c90b52ba504c110d1928886993d11f12e27c539351511f4ac8951421594f4a889d25e1aa9a8a1294484539922429c97627a13a8f98213d204468d5192628b08914b44f4bd0608974f49b048976275110888a5544a093f25e26c8f89d2c5271350585352ac4c89d30228c29cc91628a869ac626aa785193628a2452328222a5a84e8d3444454a79411622f49193b4e409d9764bc714549c8a516253ca089d2464444c8a728a4f84891a13e2d4ac98209b354a9123047a4651cb48c12ba50c549392ed370630bb23c4d4a71361768a93d0a72f44ea4218b17c9794b28e2743989b13205b4544e84b0e66997727258c5753b16a48c5493718253cc508f8bd1465388b2be4fc4f94f1aa3044f44391f11f29c9797626c589892725644c8c549cb9)
(br 105
(br 147
(k 9 30 0x9fac2524488992d45188908c96a8884319d36623448899146524a297225a5487714a0b54b42987d0ee2a482889172a788ca7a2842de4eaae136278c885291f415912c25549b93914261c44aa652cbf8a995a4f447d3512310e4a5490691393155f0e14541128aa2215d314314d54b43543a842aa22843e8a507547c7089112a52cbf95f2225a84095326e3551908faa648ca091d11f4f48892910e9094e0b547c455490813144455f2c4214508890ee524a784e9766084095f11f5745251511231450c9b15f4843b96326e28c9a8c5a9659c958c119c4fc588772222944887d2fe14aaf8a71522648a92e11f0d25383b93a67c888a7a3a2d427428c8883e916539552d6b78b5afe13a4753f11f4f42e44393f2844fc3e93d0ee358a093d22447c53cb92c410e2f97614270870870a2a414a78891762d55f11f16a242508811462a42d89d2942de5386b13f17ca793d13c1a41149d23a15c3994b2be5dc5893d23e5452d2dc2645394f121296a495324616d2f)
(k 9 27 0x2e41724797729c37847b0e1f45a8ab47c44a8a14e17c5d85aa926dc5254b30e2a43994a4fc47cbb9112dc17647ac61765743094b55c1295144e8930f65287711a3f851cb926c23c8890e172609010978b28be4e47085c8965e42d8690b71cc1728890e03697288936146a4ab22222dc3b87d1364e4aa94b2be4f4b491958c908b50a497217252481081414949651625acb9849ac613a4c814e8f8bb2e44b0931c25a8498e116c12623cb921c2d470936a287f45416a354a988328e4f43d8a31124fc47a8a1f4379010ee26c6086a972488bd8ac9462ac568bb2d258c5aa3e3543d8890fa2549c8a915a5c45a9510a226cb290118aa28c125e4643f90a2841355244297733e444bf84d91e52c509570ee48c9b9162c46292f23e4e40da47cb91621fc51847a6e48c4289118725e5d890a9655ca713f5051d29e2422442dc5d92b0be124870a11d43d8930ca18a5182dca751426e53aca15211e62a3e3040ba808c50ea102608628aa10e50853c851a453c4b0b747c2f880a424bc2549112112a5395623e568558b714211e3e8e616e254328c51565882acc10a929c9b08f8a9116489210ee2b4588a135450c5387d45422a4385d92a2dc8f92f077314568b14a52d01843ea8229c52a3a2445686f1362c42ed5d13238497))
(br 167
(k 0 0 0x0)
(br 156
(k 6 23 0x1510e109744cc12b24144691d12e2ec27d2725e9488d16e384c09012921c22e51f484384a0a961829687091f0ee4745c96227e384468b123a1fcc51211c25188a8bb2a4478474c5152384a70c1324528bd)
(k 9 35 0x55d2949c49ce115610e51855a6a52cb18948b92844b85d8b95245548d0b95cc6492d17a1c24994703f8fa17c3a8b913e0691f45ca5224e5aa2626a2ec648972440a149c70a523245e94926c2ed0105c88712e0cc238ab2ec808930fe2543145584f9725448292716e8988d1522e52d3143c85f11a0fa2385cb2e2a46a8ad1061cc18a11ca28732924b4bb5ac4293e08e498b990e2d62546a89d1062c45b92e1dc10616c8687327cb988713a8f8899292a627eb597729624c4b956156b784a8b10b1304498fe45841427d112e4b287f11a25c4194613e25c27c514b71a4498a326c08b574b915624c4b8c59461454a4828a326c978de26416421c1c4b90fa47c3548505da4e3f93e1764e810e4f88e5685d95210e4489508997624493089a7e2524b9492ee47c8c94b2ac10e948bb33657ca38ab1522b44a977296594b70910fa354a491f2c43045898a13e1aa9392916e5944b8932642e44c9462761aa27c588b749c90955112464654949652144c821ca8a52628b914624c9b13f5c41163142ec9d0ea24c519732e44189a92e2dc378cf9362523f8ab444b51923851511f09f84fa7658ca592f2425c8c95742ac8712e4b48f03549f09f144308950ba1e4444813143a86323216a3f84291f2a43149b1262644685d9562763788306a9224b8939622dc24e489650ba4843687b0d2464448970fe4b44a99211e214499460de438e129c0b798210a2425d8b995649c9d9114fc10e4fafe1dc2eca112767c379130892024d9160a99824598b24e8f88f91e09122c4b8bb22247c5588f18a5889f9aa17611115644c4197f1362dcb49168a8b12b647c3b88f2e56b0bb24e0de9fa8212a2b45485497210ea48bdb1e4844b94e08b27e4b4c123e5185d97a8e8a5)))))
(br 105
(br 114
(k 0 0 0x0)
(br 129
(br 87
(k 8 20 0x5da3261897a1a28a8a92d17227446499061334172a2a820fe8886190d2322c44e89212635457461a8a9085892b49c2e46288d1452c4489111150274d4a09272324044493213528e214bb1564442ed3f2561aa4c8b130c77244568a513a2ac4c855ad65bc30d5b10626ca081b1261fc6f0a529c5a85a880a3e4649a89798a334468a524218a6a823cc34341741752121a1865291514e334bb0a28a547c8a899142434434cd4ac4d44e94d25e54c9689914a4652725429aa786f2d6334969272b24d4958b92422346a8b4a8229ca904652714713a8a8a5aa65886f05d9868889791f16a5c8958c310a554a589b23203a978b50de172bea1a162498618b94d417630c5a8a88f626c30d2b4545454107b124aa861a5a1262f89aa3216a939aa2220cc8089d11f49c9a85f27a544b68a91422e5210b908f30c8d13521a2243495512a514444993346d)
(br 63
(k 6 24 0xbb16a12f484a7272564b89510e22545684b0f633545222528459111361643686913a2544c8a121c444528a73142ac57121354468931620fa4b941)
(br 83
(k 8 28 0x558435651425642d4869654d4a51512423a8a998a28a8a84d8ae16a28e8a9624049688f92f26a62c968572029385d927242a085948a9724683152726418a528de2f6a295911a294a68b109e3648117b4040d86d2820acab96324e1733064bd352b2584ab96b08f49c51d412025d849c8f25e092bdade25ebf897a1a2c68f8294a98b10be176b78990da54493a8a60c5344396558c282939190be5fca2ad61763bb5624e54d9b0b988f27a54d1f1354542ed632f6c582f94712f1628a91921a4d83585894147c46848848ab255d350be9410ae25c46a3e1f82e4bb29e19c630a2a3e9089b05e23e37ab66185d88b15b1b25ad592ee10eb1893156454ab97f1361634b49aa8e48ca18b516252d11)
(br 67
(k 8 24 0x3544e8a912a454c3202284b59191522d4a0854a4e3644e856c9b2649191e16a49893982294588968a92725049b8b911122a9595d15928a55cb489129a5049c937151434bb1411324e8a52021352a68094d11a294668c11864e49ea4e3653f2ee09b30c1765884452d30c869454fc4c8a51212e4918b7926b185d9352ca5b4ac92b16226432a6684097218c364a113a2a42e5630b9264468619972c4aaa2a68c434a52462a293830d2115650c3d96f2ca2344c9bb2b24ac9e8b15052f0ab13629426a8a8c30c22d4bb1125a44c8932aa5044553905da5e5895727e4dc2e49ea462a65352712729a2a49f86f18254cac8992824bc2c4c336451c22cab1aa284a6941152264a292313a24d2d09b15b30d0101725daf6554c69652d22851516a2a44e92314a534939013354f)
(k 9 30 0x2221169094a464969150851365586b25e1aa4a9010ea2244888d12122211f25e0bc508552b24d4a527e2142950d22212a8a8389565d8559220ae4484aa02618534a095322c5587511a4e8469520bb49cad159202454939821111631634bd1514a23e488670a3a2a80886982618c1ad62229386c89114a8c9622c61864353f13547c498589aa308314449562d42828f8732964bc3a89126e48c3588913a6a84d4b94848092d15346447c4e9530bb404ac8811b23142451925e53c9696b49c49d110a7a6a454888a7ad626c5a9630e649ccd07d2345b426e90a0226e9a8c51722d6a783aa32294484d928204ba6ac796f2820fca69110ae57c62aa628a45862ab22da4d53f21a2022242ac5c9aa3145a89f94a28eb185291a20253d411413651f0ad16a5646a8c51562948fa5e06b222b58ad25e0ec2187b23e2e527090902515212325696529a3644289a922242669010cd444ac90d27222a9f89789799f58cc396f27e8f844569122354ab11f1734dc8b09109ab3e9092a135514b19391b22243a92e13d1b43087910a58c9c8911b2604d594222253ca289a9aa3648f880ac64bc9ca4e2fa2042b4d50aa404a79192b25146c8ab2224e5410d50ad22c4a8ab136334a296a5d98629e5143092647830c56d1f26a1f4628459562a5151b22744bc971012442d53708898625c3d95925e274668b11729383b92609e9584794a19a9185a8a51525fcb789d1261dc58a324c88088f851440947454a685b4d49790d0cd4848c880a8248c51d1106698aac88d1522224c8548c527e4bc468cd242444a51452426c815a359861165a87b08647d2712e47862897274564c110624c6f)))))
(br 134
(br 142
(k 5 13 0x142a09b52d62dc6687f42c6085da529f8a716b282bf92f0a0a7e5e4af)
(br 117
(k 7 30 0x26a51440959122254508a532a1fc4e94d2c65e4a994b11f4fcb592d2ba14e9c8909451525ac9a8951024fc4487f29e2829695321616e58852a9a9989699a26627e859864dc2942752d46428253829d412a65897d3044649690e0a525c58a5623e5781dd3510e464578a92b227490840a564b515)
(br 138
(k 9 26 0x14228d3f2044fcb997225a9986189b2bc3f84596a948619aa2663ba5a654c397d23227eb99690feb5894a4215930c99a162b2a589690b4ac31ea792b5c435495a3e2a64ad5f03f8a32669487d296186958aca3e29e96aca0619622e4aa87f15226cb49652725755908115e1fd29242304558b54bc0a35444d97d4a4ac97118210a40857a3e3782b258921182618ba17d2be6197325e4e42e86f25647c6091a1c92725a458461169644c30564c32844b8ab0fa22d510a32341b5710c34cc184b49712a229c4a86d26c3c85d8a70d2608a91332bc3f8b88a70a22a43e96a1422bc5c9aa05a8a730c858a953c6a8a49721ac3f8755b53504782ac8726628d2d061976508a912d2dc812ca1812dc508c32922e469040a5a4b850840a522e85189b58c30caf08147c1429497d1525a99a0b12aa544a49392162042ba57a521aa1dd7353c9592616218223e5898621c564af05a96249895aa215e389210c31444d88f99a21545)
(k 9 25 0x578bb03899a5b8912a22528894112f2c4b182b6205352ec5889aaf66342c5790ee4ac47d630cd10ab29110811562b2102b19952846684f0b51bc4b82d87b2bc5651f11f16a0b46694616a97a522de2b69b96308b50cbd92b544c302d45194f17c279510a123c544b1116618a90de1dc9192b0fe27453caf26c30c2bc4b8811525d9aa0c613c5789d2962d4608b12d6504889370ee48c5b8ab1165385885b8619355051f2a248d450a725e49882853ad625a949392324bc26a508ab0c30ea3549511a27452cb10853042dc8b0d51828296e23c5086d2a2694429852ea4d4488d516a29ab492f2965c8cfa46a782f89698254c45861a3e2dc1f84f11e52c4b87f13a4084884a8852ca444c3055986a894b25648ca5025c63d81304114b913a8f87929626c1625b95e5ac24c2451f29426ab4a5e0a52c41a4912c2305390a5524162274a8972918464a52d42d64acc324624c48ca090b256544b912a2743f85295e2d48505b9862d49aa5aa285d8284c32043484da224ac4a4a511114a8f8479714bc5b5530a506914a5b92f1024e823d292222745d92358c26e9491f0d22bc95850a2215e5287f25c25d0b051102a299a082a9a28a979392d28f957216284469ad32a5ac2e457a6a334334579362466a83793524626d412564b4a94cc29a4fc978469725e4534968a12e2294810d5122294508b51d5631121fc4e8ab0de0ab176979770ee63c4585d2d619a9f86f16d2742947f14e0bb334af0c32e46aa5208947ca590b2e6a292315124c58c6186695523c5389d15e57c5c8934441121768f89d3349594b2165f4b587d12629cb89232be234a696e0c158c654a115e2d4ab9110de2ac918b712647c4e8a950521))))
(br 84
(br 144
(k 8 26 0x9382848f97526a5b91a274c593728a3644889b17615e6dc9993509a0af4cccd294524eb04096b0ee234508af0c2a68409565c89a94e2aa4d4a291f15a55c578bb05b9025c89b5049683b8539d64981762e87311a1b285a829f86522a57c1424794e5b8911262b44d8538932825c8558a22826085d94a1566689f95e4bd1d0ab26a26c998bb10e3066c9372ae5245c96a23a0a147c4988d24626c4594e4b412a234a72ce2848f95e1ac5285da660bb23c4d92d2d44e8eb35416e24ea08771821ec4096b09a17249a8a234438b50b75544bd5d23a4dce1)
(br 149
(k 7 30 0x5b891a3ea29372c216e5584ca2a8e88d1122744995d0a149c918a3112535012b251c8a9052ae26c4990e4e46a9331332945689106c8a527245443a0a24c9a86ca3a5c85044396e4e44d93314a5884048ea5a6289a91d33422a5b811458a4e5249a8912fa54d051412e45051d1052946682e5052022ac8d191354af1411150ba4e42e54113693893aeeaf8498b72d42e52f0993ac47ce1)
(br 159
(k 8 33 0xb7504468a331e204b18a510625c35959022a826c9632fa584528a0aba4d4a19532dc4294b18a304508a796293882a921274053912714a4585ba6e16296851505162214568ab26a4cc579321766a84d52d26c4d4eb19a3841aa5d82498a49c5150b172334b885581f97663ca188d13242c4d95319a2166294b4044057b0870952dcc10af18d08b1362ec608c515e2c44896d4052d21655c4bad6143176a28af12226c4588d2a6214528c51725ec509713641626c92d4e51d08f2d45052f0cd09c9711b2a796b4748592d25e16e10e6c92e16eae89b0b72e42ecd50871325a8a791f1b258866a6615941453cb11333542ecd913652c0d9084b7264a895e38515)
(k 9 31 0x18a969332ce20a44857a5e25c5394312f56c4b45b8eb12d2ed1911d2ce498939420bb14e8e8a797228a578a31d6102264808c1142938a7a0a1d64689696e19a63d331c28a8474708992ae5783da0a24e8094b1454b4a68932323b826413d01474498771d625ca99574dc53c16b514bd89b25a8a90e16e758b519a52ca69372f2504528e112f4ccaba8e1015ec5a9450ee544998d52ae49d2314f14f16e4148f23a55c9987342c24c53cbf9332ec60953133116938b50a1122534b89410fa49c5a9721aa3589392e16e448b894a3842dccd0b914a4b42ed2719a6285b85da3a08d454b92a62945a8cd1c2d28628a5132504608af3ac23a5b97b2a22645d8d51223ac578e129c2945c9270b7474608cd1015445aa168f822a27a9e49c468ab23e25c2ed2f2722b4998af16715e6a86f0b388515e47c9393945450855976244a886126e4bc918d92ba534a09723ac53ca51c226417664d1f16221cbe91d20254491846a7282823c5c885a8a2543648d2de18d4f2868e82e50b0c4c886b176938472f60ada3e5cc9394d2d652ca19414752d1274cc4b4999270993645d95e1322888aa0a20a47c93a7208f8fa1cca6a9e414998af2c449c47a4606e47c9383b9762c44c86b57c4e4514aaa4e51c829432d64cc968ab0d62bc6f0b5a3a528939d6384b710125a4e4978bb14e2c428893156534528d51725a853d1d33549))))
(br 144
(br 64
(br 91
(k 8 24 0x1ac2946694517612e6c91e28cd907e21c4587314d1a425d7119a28a49c66ae654c254eb0fa5e430c58d152aa3ad114fc554ba9454b44dca19531822e49f83085da7e939454d4129266294a5a7eb18889d62345189d2fe1fca10ad025c518a5364398bb22210c28c771694b53f30c58c7f14e52c29d7f08e48d1d0a11b25749695528a4f4948a728627475a8211e708709260be1b2284a496730c4d4619d61d61bd411272965752b2f60c34dc8a9450de1f46690113a2e4a592b1563ad3f17b1fc28a4486c9112ba235150d9174bd90112645852ca72c6918e157c60c4a4bb28628aad87d13a216a98a197217256d9b0a6986958ab08b14ebd87f13d2524d4529c230a112a2a821763345150b1912949583e9722745597b4fc504709634cd1f)
(k 9 32 0xeb0ab05dac6608950ea3ac97956364970f62f83f03f4cc4446f0ae1843592304b956448254cd24441855821cb91561cd3f24e04b97615c3588b17c1f0bb1dc30c511d60ec3e86f122186809362344449d04749717c508eb24c30c364808de22c4e923112234499462f6031304a334e2342ec5d0e648c4489d13c1222e4bb35417c21651c970c323a1c8aea3e5ac3ad330310369f9b22445582f91f1d42ec3f0c31cc47c508ae8ce0ec418473340a64b8de274359231125284b8fe1822e4e115a061a4e2848892d1262ac9e9d317669cb186225a4486c91125a24c4f157474364514894dcad85ca8e52c17d2314514942c4991d15652c2ac6f4bc17c4a44b51d14358c4b54921697981024976574bf88b29658d730d91dc51c1f13d55c50ca15ec4d4eb097982708504b91c219306b254aba8a1d42ecd50d518428a4d494957286d198f49c1f4e10e154cc30e124c3848b0bb1162744894a176244ab1450954a46a8c15ec24c708ab1223043f1d68f869cd90c24543687525a21c888a10ba4cca08891821dc6a8fe5381fc4a4cd5dc5152d23e4fc28a8fb3e23a4a85da4e0ab2e43d84725c2d8998ee292518a9a2219a4d85d94219a438d911221629c8e94a19a468eb0b938428466828ca105a3ac8091f4544b83691a1763c87d0a11541a4a702299a25cbb8510ce3acb19810fa5240a9952ea4546105248f8da5d43e976184b90b919aa289108f91d2b43b8670aa2343c89b0a725c509aa1723a83c85d0d649c2a8a30bb1aa2b43112212e8a8c88cd47c9508b11a2ec539b21463641144587912a5682b4752e4404910b93544711138407525c3126e2849488b28e47c9e86cb06142448539223343594a6185c8e124c8f))
(br 69
(br 143
(k 7 26 0x1865b8d22e4be84b93513a5fc668b517b23ca50a50bb30c5d05299a2d4568c11722748897f1d430cb182ecc325c7b04b9862948d0a561c2dc7f1534cc3045c87f142275410c31724882e4b1943514b89110ae664468612824a4a74d4a693d29217c9487331667cc387f2f625c9993f2ae58ca98750ce42c4687b38429ca29432c62942e67092e1fc9309518619a528ad142304444b51222165388d172504ab0b922a4d4eb)
(k 9 28 0x4cc9a89b0d9294274691334b48f11a25c6085703091d23c29a479b24d40ea4797b2964ac9194316a8888d282252222939d65b87590e0ad5242b88d0b62744399f16a6a83ac8f10e59ca994b25650c4b87311d444619561631aa534bd95323a4b48f08f0cd252998ab07e54d7712e15c4685b10e4aca194b24e1dc5f08088913a14c4d8952462d4348a323c5d86194a16a53875956234438572843545daae11d2222acc588913a3ac8f2463649692b10e50cab8de09e88f2ed1d09e2244e92d08f334348558ea1764444ac9ea16938a192b45449c6f0cd4042aceb05f3044dc25c859aa4ac44875069524258a530c2ac4e90118230c8d12725a454759972dc26e5d8c116a444d58770f648c858a70a52345b86f3644d422a53a3a1eca58b525642ca09111363547f57c11e508948d5112528508ae54c30c4d8870e61d4bb294489150ee5c88893a1765685d98228c26c4e8a52a628cb51730bb30ca48a116a2d688956186c38a28b5a523554117d0309865d95328a61c6b0ab186468438354c32959708591e24e4acd988d13a3345cad63045592d10e3789c8cd14a3f81f8aa99a4d45c9a522a5043f86f4cc332478b91362b43f9d616a454938c3115182505292921149a83bada0fc8e8584a51e42748d10b13a5cccb9725142e88588896a1dc8a88d1725cc4a94509511e25c378eb2823045c8570fe2ad49133404690571763ac15cb91972743acad2aa1865553316a6c96e9f8a585294e1ac238892464ac488b52ee1bc758b72661cc4392613f4444797f26624ce1))
(k 9 29 0xa11aa25e23d5714e51c6a976135284ab15f26cc3079234284a31c20f2244a510b16c4d48091d1d61f4468872dc1811d4ae97111a61933454278518de0a72847f08e942bf8890eb24c27e55c6a9450de948e127423461982186304488a50b63349788f16e568a38528f20a530c9c94e1aa489230de1423091510e14a5b8ab09fa52a087f1d62721cc8d061a7e4bc5288a96e244bf95f0fe5f4cd0ad11a48c30cb70fe5141bcd5075294bf92f19a8e82498223a498999c2a48a5a8aa1a522ac3193f2721aa9994b23a5d95325e16d4d4468eb28aad8354612a611c7594551c30ca513326a4743e94517426a9493311a8a86f08712914a398ab08a454378651d64482dc6aa524d4438895042dc528fe2664e85b92607312217c1dca10f25f4449861765289d2a61bc4689329626ca70948872824e8332fa1fc8e85d26a4fc5292f11a1cc478c314e7095e15e1491564d4c090e334ab8ad85b9c2334938c32025787b2fa29c3f88f0e117450a525a815e26a5d95b354469390692244d45d14611a5b87512754cc31261290e62445195f11e6194a26a99854c94986654a087d266b685b9c228a6086508586f2821ec61a525a84a44485130c3087508954caf9690de1fc328b5266384cd07095b534109472be464b495d2fa66c858752a616a4993325e2443d8d52742946a8808b50c229cc30971d49988d2ac30d151d68f88e9330b58a6850a6a4797628c1cc5b11f1ec1d4891364acc313f50432851c8f9761bc579413541ccb503e9330f6534538c3122174c6941142354a3976404958892ac4fc9d12607727e1bc1b4891aa1fc4989d14e948c11222528e87d28256cbf8a351475a5a25203c94214ea29b1336185292be1c45187712723c3a92d182174c310e1422948d1295049b8ad0ca24c1ccb513a3acd9)))
(br 149
(br 112
(k 1 0 0x127)
(br 117
(k 5 14 0x1112e49a92927e4bc408c51820de619410ee28c3f8af)
(br 92
(k 7 26 0x42c8f93f09d09d27e2346194926a184b757491861a7221c4e488a821b32c4828852ae5146a89914a21c4d8ab37e4d4524b724665d6b16a12e16e6c8a310e2d44f11f24c75c5dc9f96e4e53302dcd926a5744cc9b5946286131667c499774a49311a5acaf8d52825fc0d93527e42c2689fb662d49191109730c25d1d05e13a438750c20ec2dd2718a20c6f)
(k 9 28 0x127041962a287511a2049b90b0b121c6a8731412b44d8910af156628a524615a0fe668a51622451d062a3a244c10af8ad4041568a89b14a304a696214a3788a9010da10c3790e20245442a1606d4546b03b9563a84291519a2448101b5152c4668a10f205f2046b0ea0be3096e0b15144c8cd14a244408a31366293714515e6a98616e21c63cb113a3146684fd333042353932a1fc978a524647ca09574a422a1140732bd27414a0894a16204c326e4b48087f15a274499b21823142046109b4549786291515a2640e8a116e354af06914a64c568993645052d069274498488fe21666aba0949474549a81d092584af0b11fc2c4871825049694d21626a22a58a4e334918912d43348f95d14a3145a866a662441cc2dc972524cca515a354518ab18a379872ae16e54d4d0ae0974cd0b2be4dc57ca690b14a5ec0b93317c1ac8730c17db317b23e20c4c8d513a314ae8ad28a4cc518912462d45287367c1bc9b14508f91130c6685312a5b85b93a23a444a509d0de51841ac228a15c471220d64385f18a26c9b8d549c2724b8a52661125b89b26e52c186588b749c4f16b12e28c4d81f8b515a28c6283b136618588c31ac30d330ab47c07c33421c9d0b626430cad1462d5272663645588908e5b86185f15a26c6f0c6ad62d6938c52f64e4a08d91322ac5a81f89e55c968aca6610e2b46f09726c475736cc1ac9113324e23e1aa9998628d9f1330874448e89118a52a7e0a29868f8a511f4748892939e67cc395709e26d7711d1863341b85b122264a29331361bc498a318a2d46705684b27e12a3e8d90bba665296e11c474ab12614a2f88eb3e2444d8fe0939325b87f18212a5585f0b72521fc559621bc2ac870892746a89b92913a354518ab0fe5081fd8b2b41f4930c326c488c51dc8b))))
(k 9 33 0x11f26e5bcc189b2f615eb594312654cb29471454a45851929625a9f8a69272c29997128211d24e56cb794b2721fc9788b23e53897304474b497b0fe23c2d8692964e4998a315e5b8248518c12f622c58494976574c310250849cc1234202969561012b4990618af244d0971282284999292326a829a35533244a502666aa02414308752525742d88d1465045b89949cb49652322941cca142c116294558d255c9f92f0b61273143c91e2244b48110e1fc4889b09328c4b9490452bc4c8539827586093728a1e49c8ab2524cc4d8990912952312938409947494ac222452828d61204488c7a3e0fe60971127284a3825d29142858e13340ab1a43d92f1265156121647c4053306909250971282304488e12d430c948ab0c798609916cb71126685b8bb404a288098a31e398eb0c512652c5d855a023ac4c95e26c0b65cd0125a24c4d95a0992bc3e89b1425a88e8c31532521cc5788a2a6758b515a26ca70a10fa334971932fa22c28a618972dc568a111a1fc6689316a60816c3faf62867596928a0d2284b50a11d6405530bda9e4a48e9051d6a490e2e64742884cca149cb694515a304628cd1d623a49a1638515)))))))
(br 117
(br 97
(br 129
(k 8 33 0x155011e5272f660449d6f2d255cae941272594a2880a7a10116a93aea4ec2428096f10e56c99a5613517a9388e08f49c2f92b13527c4696510e4584698258c15549ca6a029688088094e628a293517223c628992c64b46a9412b6388b58458ab16a9a95b1aa5946291251c27cbb27e25e5785388f28a2145a8b91425344c8a52be22495a1a159292285272822e45697129a11c9e88d28e2bcb28bb1aa3155108f08f4b4538938a753c9f8a525651c579622da1b29393f16a4f49d96515e26a9689396224e95a22052a722c69b98f0f22145a9ab30625c938d51324cc2c51108d4d48f0c517c3b84ed5f2ec53cab2fe26e29e938a7b1e5386c89d94a4f88715b2bd19)
(k 9 33 0x87025e8591e5293f08f23414647a224b42953522a11123c978d922450cbb08f12e2224596e0b7146508da0d9294b91111124b42053f2b423423c4586b0e22e4a38bb16e528ad22a2243697110a4b55f0b95042945d9aa146244458d921d2129e1b20f22ed0b1824d43b8b996e35442a7e2d6938508b54f41ad450cc91105a9a91227aa99554a42dc594b9454454335294b41b2888bb22ad98938b922222c4385b12e2ac419af11c56ca296729e4ec4b9632a657c969274bc4d53911126a4fc4553d29a574a09391154b494a5612706b1dc6092d2ca2642ba6a56c5d8a122a808468cc84a5992e262c9588d0e25ccb595d5344a44712b56c5d889294a09111990ea429150a13549a92d4849f1623144b411e99947286354368b926e13e50877484a709d9452be4dca1a6a15c308752a24f4a991516a2b45393318a2c42691110a365190bb25656c979190bb0864bc958911324f48a8b54d42694305ba6ab789a8c213250d01162314a38a72bc14a6c95d26a28c9b8572da54ca188b0864ac0d630427a8588e2426c93e1ed2704ba5e50c9a88b51427c484d91bc1ec55080a5e30893a2227a4457f127216b789aa9e1b20b4b28b527a9f85b5212bc15e09e469271421dd2113e3049b96529e5388896214e162318c186349d2d03b92e1e44c9112564fc458c14cc42c9a86b14622cac87b1022944c8ab12d2844048886f0ae20c672de1422349b8810f62ac51a7a10c269470ee2e49983e8c238857c42d2f25c5797624e6297a04713314256d3753c2d8ab1061bc9095328625c5056f03091e9f89fafe2a24855f12d27ea388c90e2324844785929c2ec514b111142c6d10b12d444a893e0771324b450a76162b884ecb15642a88d10a485150a71762c4af09f25a2ecbd15f1594549a8554ad0d))
(br 93
(k 9 27 0x25a4845045b52111e282408c5184504b7097206594950d5294254588a54e4254aa9454a40614853323e8884bc948c2a789092f11e89888a320ee8a85e83352112e1212dc0aa478c20c24b87b25447d6716714a3386687b2824fc52a060c26a9514cc26cc117228d3509512e274528b91222244987b162304a891931e5fc8a899a3e24247a1a2065046a9212a43545892121c274af13e29e4841191648f25e47d0329218c548a515e26a4f9010af1b228c498b11423044e9632a25e44cc5891e94826a4f95f25e51c25bae6ac5ca7e13528aa797a44c4ccba9792e22a28f9491354a48c9211262944ba2226a4b49c93727609ca39711261ec8c94d16215647a1a21c1268f92121a12c4b88f08697a2a44f90221c4d51111212d21cc11722744d4d50bd31494a8214f13e9a94921a2bc6ca2a21612e2f4578972f46082709e26c690febd8931115045ec9a9291264eca891322a6a8478ae18c1aabd8bd15e464498631ec0d2bd94a15e3553f0a51214d4519291729c84e8408d5254529151422e451a9e2223544990e14a54842c9094128a52c9792d14226cbd13b4444bc9a89b4a4295792a2274898949aa2428c8b922a4f8668d51cc86aba3e8d509e51ca59370da1e4a88b914a3053527a524a685289526e21c559391121b43c8af14240d2109c9632662bcaf8858629096529e2be4d9372f45649995113521690a02242548b285ea425b8908bd5042ac6aa2a1410f65e90b2921ccb2a2212e16e504a19511222744da5a4844388f94a5bc5791922a23d0d0bd0663648c8d529a26c9f0558b713e28c95222154308790a513e908a11125444e8c14a4a7043a7e09f4a53520626c47d2f26e23e9988595f2964dc9790123c2f50d0bd29c4fcb7088ac68c88c9aa26a47c5c8b721a27ca92261513551513a314b5)
(br 91
(k 9 35 0x9995d11e4dcac95528a4e4ad96525a2422aa4e90b096916274a69392c65154f0c8a1661c9b4a4a884aa8e09d4453d08b40427d4909d93349c2698212d4cd0d04493ea08869622be498a295d044a7e4f84592123c309b22223046c90d2d449c9095a2844d48594e2bc242889471424ec5794f1412d653c559472ba9f89094e4e4308930da564588992ca4d4b90669294851313b24e2d4c515216b2164fc8b2f25343693d296574184348950fe45a025c427ca70724f4568459722842346d4841164f4a693331a1b49ca4ea784cc8b58c28d2d08b24c42c4b54f0934cc378f256c48547085a6a4ec9997128e5743c8811266089996b0f224c2f87f25c554a91212bc4cc9f87f31224c4f94f28e5649d90b27a1168992d11a6c88093213e554405351524e4608af25aa08154d905529c548992662949c89526aa28a0aca24214cac94527252c9d9350be284af94f2b651c378c107228c548af09a2650d09a92d49c49cd93142024d44a9165a97a09313e4e4a994329628c9d8b515e25c9508d4345495115a2749e94d2222646c9211622951913511a1142e9952fa564c087f142594968752222644f90d24220515)
(br 85
(k 9 48 0x8113e9c8a50e61643795b0ee55c4983928e25c2045513e2348894e11a4a89b09b2aa25488a5a28ea985e8e223e5894b0a718254ca69392aa51c4d90b53c4482948b1024445889b2844b55107d2169f8459462444e89095208112125a51c47d330b254c970de24c4e4a129e26c3884d9825e89f1124fc518910c12a43044fc752c44e9512ba86847d0d11a27c5890121c4d427c459512ca21c4b8551220fa468a392a2842549347c47c892b2294a6953222274af05ea3e484a887313628c4389d1222949f8972b448414a8f95e4fca78b14bc42c4e8ad11229ca294b2a24cc5489b2d45049694f14a4e43795313a21ca88b51394bd1308fa6a4bd190a916a42c578b11222244e9190bd4cc4395135435a11ab597a184cb83714a1c44d8a90bd2bc9793f2262c4a897227a4788184382951f0e254ca193f18b0b65c438a065442950122c464a90a742c2943d15d28c234c116a9a89796213f4b4bd2aa2329e896a9a17a4b541022cbd4fd133144d49912121a4bc4693516a3049c92d1393148099a25a126314d545423e9a91122a23c9788511a14f28651c6914a444498850aa2744092a0cd15e5f4b68a30ea9a87129a454a88850fe274448c11f4a08cfa660fea48610b51122345294e2844c84596228e27cd512e48529)
(k 8 29 0x544a18b908d27c4d91315234a21d3510d2d43d94d12b444908a51472822828f8a295d4e4a78b111f564b288fa7611a978b2a5a2da4b452a2223e484a989f25e9a81ec4f93f13522c4aa4256458965282214aa9131414ac9d896a5e8083896a26a2024a979121514185411622565a84aaca25c5388521a4d89089b08d4d4958b525e2c53d2f48a85a9294644ac50d2d25e23e8095311f434469352a24548c9292640e29089b15244c4acb52326a821d730a1aca544d785d30e234b189327a8c84722c9da065044ecbd08f926979470334a440c9d94710e518b9a7e2864d85752d44c1268f8d52c6534a99792b655ca894116a51c9f9131361ec5b1391264d4438a50ba4a45748b1122d458a562322f4a907b25629d4b12b16a25629cd5454c5)))))
(br 97
(br 129
(br 140
(br 87
(k 8 25 0x2d60891623046487d25c5f4ab05daf65ac4485f27a2b4e99151dd470ac95653d330bb2c64845a8ad2b6254611150b12ac7b0e2999392c24549088729a5144682b0c658c2389722c51c5e8a51161e49a89123e324ad9633144cc238a2a8e2f63d823a9e14cad96354c5cc8fa4e156398b993366c08e9991f61c0892ac2388b24e8f9151bc0b125c8f0e653886837ab621ce99a331614c0597d0660bc0d93d0561eca296132e51ce18bb4ec12a2ad472ee5b4b896129e32445890a66564a99270715043793b1322d4d5)
(br 79
(k 7 20 0x11f0b54b422ca88a8a224b44098a1454dc4ed270b525a9e90a0712d42ec9113c25a4294107c2042ed512223c8504bb4e42f49d9411463389a89126e908448b51272548895325c44427a35a7611e5d852a8a11611e3ea3e2221e43a97510a254a09026c8338d52b28a814a4b5372ec0e43197a5044689b0de13c398ad132538894d44087315a1dc909390de1745589ba7a54c538aca3e144a88d924e234c1)
(k 9 34 0x16b5142c4449631925acbb0e64cc1768f8752665384d455a8a26c3f02c4518890de2954711a264b5a3e5049a89aa6626c33851a9e22d0d1632d457cab93329e23e1675eca096b0d64cd4729ea28be26a4ccc10af9463643c85f30e26c9c83da9e22c5a963336a984d88f92e938cf84e4c125a2344c8b115a0c12ac4c8b12fa2e28ab3e5143c9211220dc29c4f05b58c2ad9b0b12d51f11f36423ea79451bc2ed2721c21c26661d4f28e37ac227a4b45e95b28249c5586116a54c8a88b2663145694f35414e8a87917a214b59c328e5844593d2a2264568a518a2c42d8d516a2ecaf8d94ec306c587b27654c358ab94e14e378ad98a4cc5899b4dc1bc969221ecb8873175444cb85f2826c4568870ea1bc249350952642c46116b1642d658b360b252851cbd0de21c4b8572664d45285f1f449c2f52d2246a96a0223395d09106f1365a8970c28a84896529a5049c91111a4b551089214514b1a421323145e8f21022444d84713d49c67c6289b9aa122e783a96a17a3395112d26e22ca89712b2454b597d2c44ed2757c19d110a8a8a4dcc59564cc24e2b8b526a504b995f29a6bcdfb0e14516a35497135564439a733e6dca093329e61c2d52747c2b44387515618440851cb52c4ac8c504726a1c4629220c212c4287916a4a8b5a4e2d6a885889712d244559514458f2ec1594d41e4bd2225d95111a18c9d86f29c5e4ca89baba2045e8aea4e6c451d21266276a085288898a5acca94128e2d493a7a33653d6514745451c9b8a3a825ac999272a224252a8a2722229d933282c284cd4527266c9388d14a5ad1f3648f)))
(br 134
(k 9 24 0x5789792b2c4908b513904715b176a392f4b45589696a12e9989fa220c7976a393348425e4ba5617635816cbb16a4449f0de4d89c8910b9a8a5349096325a4545c899162a88b547c2225d8a53340c94542f6b1a8e5449986f08f28c559364ac3551f11557c484cd09b12a1b4958a123e2c4488cd1461cc4090e13e468ea0c11bc0de51a2a4442f99b13e23c578b1a420cc3596b1762ac8f93729c0fc912a20ab244710911426685b07150421c9c98210e0fc6f2fa2b6af84fd5925c22c9f0a101d9225d94118d1f14529c9b8514cbae6354a99832be4bc514a79565ac3396f2f64cd4727626c3345083887b0ee2d4438a788b2b24ccab0b64dc4f97613e47c578c622207e3aaa219b16c9b0d89764b85da8a27651cb495123e2f44c84786d12e518ab28a53a5a28a3352b0950a12ecb682eca10872442099a2643346105d99a104308991743482d92e35412eb89920bb204c116a0aa5c44fd513621366085d96a4cd4f0692bc3044d8551322aca7089515150a72aa4dc9793328223c4589715e5a49591123535)
(br 136
(k 9 33 0xa71221566686f16a5dc56c9f15e102a689b94d58c2545889909e18c9f96b2b62043787714ea3a5a5f4c52821374b55104dcb69511626152d33e55cc527e2d4cb97b0b62bcbea7611ea98b909b847314408ab4ac4389714f13e3146685511a574bd9572664fca99465f53b0961463d8bd1165ac29e5ec3b83f10e5fd2d09216c3195713727c9f9332fa5d8a50732bc0bb51d4f2d255c359332ac3325d9720baa7667cbd9732de60cb59651565b48a8a796d19299a5a29eab8a79720de5785f53b54c4ec8d62c18a9689917a4044396a26e404b0a5625d3509baa20a327c3085b1321bc4885f08f2d42f4790ee26e4386516f2ac195631352bd2d06d2042de4dc4c9812ee58cac93d4b4b6817cab3142d86f102294cd0b52c44b97d11a2e4a98e235e29c358c51122c45c8409762145a95128e25c958669564d822c9f2da54cb997d2de21c539412c653c4acb93644dc23c4fac69089b8b597f19a4b44582997611c4d93e12b4dd3f15353c5245b4a89554dcb38b5ac254c3346f06caa69d8a796f3365185d93f25c25c9b0809765bd7b23c25c4f09b93b4b4a09572a634a504ca9b219a489212045449a9722c24d4a08b58bb2f64ad6f4cc23c2eda32bd27)
(br 138
(k 9 25 0x9712f25a5bc4f8a710e162408c926ca28588609925599b09b1563785ec5653d4bca495b624b985652f28e3244babe13f54d1f0874ac2e45a9332b215a2a8a12a221c2b86111213e3195325647c579aa15e2d45185a95f2c4cd822caf1022544c9560851226a8692724ac4684527c2acc90c929c11a6a8de1aa2d98a25e5149c93348426c9f2be1424b8a4ae61bc812de1760c66691e2a630447060ab22e82a8af9361cc908d20c6568608973240cd285591224043089f1825585c93213e23c8d0a30bb334c5022c9b244d516a0c9314448992bc20460afa19a2e60552ac8f28cb588b08f2c21465597631423c9108f18c4bd8717b2c25acad93e2e6ab8ad89b25a9f83795e1365a85848f4cd4f03197617662819c815a41897d08128c2245c8c217690867d994041365d8d51a427c6293f2d41aa4d92e0c65785d881155450199615ccc387b0bb2ac0ab2ec3596d2b6c5992156a989f2de5f42ac6f09726c62890a8a264468af29c1bc1425c8ad202af8d530e2be0b64893f2fa254509761325a85c9822d21bcaf19227e53c870af29c6d52d4ed35)
(br 144
(k 9 34 0x14a3340c6a28ab0bc8af95129a4bc712ba5ac12238972a28318c22a2b0955097156578adaae6843a89ba7a5d8a2b2a3362aa6a27a3543a8c12a22bead8a53163241f9412ae27cc19360a55155305284a9aa2acb58890d51c45a86a936335450ea2f464a0209f26d77052a024685ec9e96d13ea291f26e544d917b60429a354b79492c25cca8a8e244608cd155182574969492c22d49c93d029a9eabea3af64d92e16cb797308e66c3d96b2ec4bd5316d21c459572b611a9b8136979764f84693947c3545c96b0d61ecad8ad14a54c669390e64dcc903d91a57ac604b9024f46c9515141364b8c12822bcc39732de0cca491f2a2978b914723e1acaa91a26a9b8570e62aca70af08f2ed3309b4ac26a8f8d915350451822c6691e304518675bc53826a2391e102cc8632c62946095114e5d89a80ecbb47c5197b16a4cca98d917a5c89995e2d615e4794111646857d3528254c2788706f4044f81b16f29c3593617668c358672820f261c4389f1825048108f14e4d8b92a29784d4bb2a219a2ec8b15315157c9b15c2825d86f324376bd8e61332052b0a8a6a294539771412f44693319254d3714501b54499880ad654c3a899a9213e9b8b3a9a0d22bc4f84f0de2153d0b19732ec999412a68f92b35527)
(k 9 36 0x1531aa2e86f2be5a8912924dc408be93663cb88c92ca5445288d25a1cc2185a96f22c439573329383511a1dc2646119b28c1b4a708b23e4b8518ce122a88a891f2bc50418aa2a5aad8a2848a4e5ec53aa61169b8c186aa3e32e9b98b2b657c4ba562a658496a729a84e5455342bc9592d11a4e5470b596a2bca294d1922349b94758c4e428a9a94949c5389aa6e2044d96928eac85794125a2049c9452b25f53d05706a94525a2987b1161dc4d99f06a95114a2055f28a4dc6b2ec1dca309f13c27ca710e16a378af4ec4d461d41276114b88c928e5643385b29a1dc5395126e12e96a6624e2bc1229384395e04ba3e408c927616d2d03e544bb0b54aca99374bc49c16a93847c8151466ca31452940d232a722b6578bc94f62c2f2a2a5e272a38a2a662c29d95519b2769b88f933272959514d46488fac65c44d53d1e40eabc97127251c4695f2e629c2386b2565acbb9593025a4ba85daa228e6295615f17a234998b52d2604969391622bd3b25626c5bcb49332ea2d4a49532acc104497a4dc2953d2de654c48872d624e54ca897526ea0893a9213d554811414ac4f54528e5c4b294d3644f4cd))))))
(br 108
(br 94
(k 9 30 0x2ba4841212ec9d9023148291925a525450810ce53ca49635844ec830ae28aa99390204a725a68426d6b0ea28d2109540417d1908125a8f80f16a414a291325e25e939492aa4f48e95323206c2391f16a9090120a528409052021d44596b0be3285896711617c80ab20ae888a28a2a165249591f0ea54c8989f9722c6a184091a404b695951c194608a7202294889210fc2e4608bea429c828c5393622c195190ba1365c88d16a3792e0652ec8584ba4e5fc4c85d93b116204a329e4bd370938952161b43a8b90ce464aea6e2244682b8de54cbd8a52c626c4185c90b14a4b85c90b22c9f0aa919256b3897a8a0fc8f8978ea6fc4588c8ae4ec49c49ca728a2d49d8de146a789fa6e9985ad272fa5645651f07151c8e92d18a294af054d8712a1ec9d9390bb47d270a627eb08b08d256cb293d12751412e9f8af2da4dd7120251c47d1914502795926ea9a7a554a69392022ed3311d20a2ed2f09fa72898629414b444449c3392f50445888a5a26625a93a3217625c978814dc4651307116f2a64dc89a029c827d272729f84094a272504b90b1a3249cb0959102a2aba23a4e4a28b11014bc9e88b26624e96905524444474b091110651c9791f2ca9f9012e2524ba88b2328589e82b8a70d6cc89388e1462181c82627e1ad5b0ea07d28c951130a510a859012ba4e49b91627249d1906914e1744449f23a12a3a9761163d85d9272bc0a51d5632225c5334848f)
(br 144
(br 64
(k 9 33 0x852520752e49f08e1cc4193725a21610e9f87925a5083049f19c2ec4d94e51c07d27c4dca12ec3d8a750c8c85d93708e22a3985da8a174af91f11e5b88a8a32242845c84488f23e5191a25a4dd3304f90a05a6084725a5d447c1847510a51a8216e11228a5c93e47c2848d19923c6cd410691849987b22c116a289f0c25d49695d2662ec6cc5c8eaa68b088509b29c51a220cc96e02f6653f2ec4687311211a3388309b29c29c850a36cc4dd3315711c2148f13315409f1ad9928a067664a723e17919c4703d4442a85191e5752704f9765bc8f92923257423d0110a458538bb1eca51671f4ad87911654c958a716e51c4d94310aa2849d45654469371825844fd3d0471d450d5523e04b2bea18a28fa4a4b989f9430ce5282157d2849b8a98ca896aa8a99291d40ce515794045145c9492b658c3d8a711e0b69b92f61d1d0b989f1f55d08b0ea1e4c397526614a9f85d04d234aa861112a683a8db94a5544688511d60c654a12ea0beb1856d1d54c474ce937112b89010c122ca6ade252174448a524e8989e83529a2948988926e574aaa2210a5d49e8610f623c5394d2ba234a28b95046552d25c49c2952912929ca085510a05529cc107d23e51826ca725a4fc468890f62143a84729a2946f14144c8882ba9394a2849b99525a54c3054114e119294a32224f85d90e23c295012542ec8a95d30a5342285b97114226c458690aa1144f94d25e4687528a10a4fc358514bb08ecc8a30e60674748919923c19c2d1631162a87b2941f4528bb44411a58ca30b61ec418892861cc4d82ec888864dcaa8852be5bca18a51364b92a14623c4f95f23a2dd2d14521ccd)
(k 9 32 0x6b11e5284923221c1cc8592e1743795311e1542bc392944a46110e1c49689390b2d4af9191364a8174b508a1dc3c8da0d20621366692a1b45a8ea0e6254850528578e64645d8491461c44d95f2161743a9161b49388712e4484d849c23d7d1164fc378752543889b27a51d2925a1b4438b72840d24aa821426081ec478870da26c389410f222c6092a174448b188894a2ee5188f1cc9e829410caf254af9712845b91a047a4e4b4a8a525145b88728e1744495f15c2862ed2928249c9fa2611e11e42c5d94a0e646a3a11d23c50c9514212a9495f25e9b85d8af8570f61bc3891d16b14aa292e21c55c8d0a5284519332e40f22bcaf89b294a707325622c49ca317624e9b85721608d18242d991765349c92d14273423c4747422caf09383994d0c45d89b294ce8cd22a254448850ae30438a8a0bb1464fc8e8b98b64ac9e94a1cc29c5daaa51449c6f04a97628d0b12726c9682ec1068589256c9e8510af1464693f13623c4583e90a529115f4445150e210a60811ca52d4444388ae14d27e528ea0af1765288b2a64ac5f53f1b70f4234350e21b49b92d0b994a1b4168d2554ce9150a5334608470ea5ba5216a2dca285d222a0819c3b89b11e1d4c3ac6234959a526e1874a44697326e4748887549c2959501a4a52ec5a92b5d46647314614a4585ab3a2922fa94a2a03e94a26db7514235412e49f))
(br 140
(k 0 0 0x0)
(br 83
(k 0 0 0x0)
(br 149
(k 9 30 0x9391129a9393b23e1148097b0de39831a5251caf18a12e1bc7121615c4087b13620a21694894a229f8949050ee334bf82e42dd294fd1516f4e444c6b08296e5449c9412164a51f16f13325c6697b22642c470b75cc2c4286a2a0a4a4899412bc4ccab88d0ee3142bd8713615c5c8812f642c89aee22a9d89493d2aa5cca09512268891606b1bd370730de08e4594128e42c4d8571552042e23796e0625c826c6f1acb993728c1bc578770d647d1d08094122c8896127644c25d2722a968858ce05c92e4590526e294a39530ce404bb94d2824ec939511154b55f0b9216114a68770a285742c4a5112262349d91d2724b422894a9a9f8458e60eba864ba3e4dc3382949728aa884691d2022645a8a557c2522949728a1dc9693923e2e4a895f28c5b8be216978468294608e615c4a84716a938a10a28893069395106b4fcaf8c528c16b2946089549c5a9552ca5d449d5119755cae851873414a2835ab69b8829154e44e58b11f22a42ca288119928a8e9112a25c89383996b2828f860a2a2e4ad97554c4d82e51513f2045291132e62ca99412a267ca68711454b49b91618749c6294332e60ccc91505e6bcc596125a57825c2dd3f455290b08ac8915150b2865349e84bab61c496840a02294a8885a2265c5785ba524e4c589b5ec9f)
(k 9 32 0xae89511a204b49492f225252a4e20caf93716142c2d51f185214ac8b48a685b8912052d23e2e6c08b4aa25c4605412be214c525e08125449cb511a304338851372956d11f30a9e82529398a8e84ecb522c23c5348123aaa862a725d4264ae85d0ea284609412c24e56510b04b96e444ce94f0de15c4c8b194620c4d8874a442d371163322449d9492e28e95b4142c235212a205610bb604c19914a42551f15d5045056d2f2332615510955240b539185674d9840aaa2ba2ecc10c14f5272e21994a51d16129250cb295527a346bd83b4bc5948b2b6be80bb4748118220c378b510b28c34a4e10a2e89494a1828285da6e56c45a8a30a49d5310511131a574948b52ea33aa285f11e5d8bf90b28c4f5b32ca2d626c6f0bb28a59437a5e14549d3710623a4588eab65c8153564811428e8750c12e44888d2c208b14625c2e879112234668b51321649d95d2aabe8aaaa68897311f16e21c228691324442ea0a23a1685a92a33247ca490b2c2b89651594bc2dd391114b412a8896b0ea1e4458cd16a1f44688893612eac8be8a32e44e4a105f2dc53c5c8b712e2d4b699328a55cb588b0d6172a195b61c2348f16b11e14c3595b2923785b9062162544694928626c5b86910a12a828b52e660a528a8468a528a534629051761dcaf))))))
(br 102
(br 144
(br 93
(k 8 29 0x7116e144428870ab44432425c238961dc6486126621c9c91e5b8711564bc252348474442891d08b4dc5a88925423c252324954fc5704716a2ac38a8a27e23c9b11116e23c730971730b655497947266304b488b25a15c952be3184594a0be23c19c5babe1dc1363e84da5a2944285283e96e26d4311e49c3381d4951c41d45d25c12a4a42b48f6444d92f28a0f8224b74dc444439561cc8108f88b0a64b951115192578a30ee23c4fc0f8472a223c9b11f2aa2d4a388894a5b82d4b74dcbb8ab28a868514432664f4519572a21564596913615c3390d097081444998a10ab21c2850d4fc2855504a956af87342c094ac64fc579111124a88b2dc2bca510a27e5a8911421cc868ab25e55c1164fc4fcab2a23057d25e19919c3bae65a415688ac227e2b84fc491220788eabe27e398b708e28686a1616e478a884486914215c9788b10a0d252a521cc3587d2be318af8852224a48683326c9f)
(k 9 23 0x11f0954a4304949164bc8e82ad1f2043246711f1cc868e108b25e2ae26a57845a7e49c4d88507351424e3496a0e62bca54a42945a91e16e28a654a3073294aa90214a47c57aa216e9b847cb743426e51489a52a380ae47d274a4ad94725a50c8689b09b3243988d15514625c96a3a5084d51f28e2d4a184fa5223e1ac9f94719256c43aae2345b8733021925785ba1a26c70a2a448254ab12910e11f2249f28c1dd730ab22c9784b89f2841923a90a16a308c7a8a4d4ad8952a23049f08b1469f8b50e650c47d6f1271a4428ab28e3582fa9f89527c529472e68888f945146584609692e61a4aa96e1554fc88a1a858b684b55725e6045588d14a9497714d5a4324af29221a8f844a4e30e49d150b4912b891126e9980731a4952bc508ad09a3243a8b513312e529370954bc2bcab08113322c8f08947442c4795111a1125097123a2bca305b9162b847cb895726e51c859514cc6b2be16f31e324bb835936a495f26e55c1dc5725e42c95852a3e9389386b2163328f89b15e544968b727d01))
(br 138
(k 9 25 0x2224085d2e61568e8128d61423697915a1464684498a2d4348b9828cc52ac9907710247c5a8ea28a4885251d57c565550b716a3144da5a04c916628558ea2245689489b5843990247ca2879216092be83ca3a57c6c4c911122c2dc451611d4bb08f12e2244c82128c25a2d91f12712e5197305b2b4c111108f2dc5a8a30b716c611c211e0aa40942089584b8828d614fca889116a2845cc28c8906931447a52252398ab085902102bd9694b4124b98f25f49c94512218cba8b60c63988f08e2264fc444b52ac2ad5102d92a6084a8c50d20645a95112210250abe5d811c50cb71365cc3188d584be93b06912d55c408913048f8411d41d449c5b14523c559832f625cad87354c9f0468c218a888991c2324af4d413f584b726619c5092f15e15e384ab0af0641150109f22424e1149f15ea2857a5228a4a45196f25e4cc55a1616e42c5a8af142244808430ae4449492e2d625c4585721649c5bcc50ce6ac5183a88118aca84b49f142bd86b25e438978ab3252b0518814d42843189788726cbb10618228ca78b61228f82d247ca32058904089b2ed430a1a7eaf8478c211e3582846086128a9a8912ac3495109b2645a80ee0fc4588f27e4a9761821dc890d22645a9512dc25c21d7d0a15ccaf9452a22643aa160ba264284810bb26cb493e0608aa9a8b72bd0d)
(k 9 34 0x9f88b0f2628692ba5144b93934205a94f2ae2bd5d0bb185614a4ac89c98238417623c43a525088e8ea0792ae534ac8a30d66c4cc92f2866341f4a18af12e1a4b54a4488545872c69b8a689b902ba95f0a1a6eb48b49515b457555040ac28e89b92954c584c6937252a28508912a22bc2891217647cb496108d112858912a26082e69a94526e94a721024dc1a5291d40c14753515e544c295d4f49f20213723e15947d450a35846293f474a882a265c9f4dc999531065744ba224e457a561462ec489851ab0910f20e44d97618cbc9854441165a96a4f87b0c65a43b89b2ec2e8a309f26447a222b63889128a18a28d1d1112b4028d6127c978b65641b94511d24426976264bc88b2044a42e87d15a1a4459273042e64f9421422d4a2a3e2520ce0be51873304478c516a14630871122284894d42521cc8f8c128a2b44791d132325351125781c9295444a49f9570ea5a49c8a11824ec9b9451120d257a8e13b4fc09d94728d4f25e2ad7b06e28417c971220fc1148f13f47c12e51c4796f26cb991f26eb188b11127e4f888aa25d844a8a12a444b51352645145a8952a2264af4349e8a79292d22bc9d9551321d4a285a8b712f0be16c5596f2224ec2554f26e1022dc8f2ec25c6f08947c53d5108919257850932868c798a1224a4ba9692aa25c3a88928aa69594cc21a204654608ad22622caa86515e214ab93f2ca2d421c6924e949791352222849794327223cb49790fa1944293f1112d44893e2528f93d2be26a6295104887d11e13430a1a6497627e4caba111133204c54ac4444748fa4e325014b412927c12930430a1a49c1d56109f244af88fa9a2f28e894a7e3421c93d4b44b45650d17443464b025c4a88938d226e888514952de2b49994a14a9c9012ec4684f9532b2444998b52ca1cc9c94d25e2bc559294ad49)))
(br 138
(br 96
(k 9 32 0x4d4144871451841cc5d0a295eb0949087192a987d2548e8e10d2252468959222d42563994212a3a83994515c2dc948730892bca312b04b14649c198312662b4488732e65d91f11a42c3386910a2248108d2ac11212247cbb194378832c29aa0a05b0ee9a90228a42844aa626a338a115a2d44d44086f28c4a42053f2c647c428a124e414465570822d4488ea1464684a53f2c655c4882053f26c4685b8c68e81dd87045a7e418e6232558b297328a28c5145186b25e5853f0a149c4a43aa92072b1a1614655c338a110a2241cc451512c247c469834fc42c9116a14694a5611249c1953f25618ca491d0e6578e127c0732bc51b1e42c5584590e5886482c495216a28ab09e18c428bb0559122347089527c27e3849f15c27c3851f20427e2ad352a251cb18c94b41d4a10a11570349429a88d27c28d2b0895c458c771451c24acaf0954bc58a5212a5f4428b52ca414708c911a1cc55953256ae83a9332e259446947087162948b9aa626c474bb2be176bc90b08b2acb18c95249715312e04b8ee4089110e4ccbb07309220434a5213e858831565385585083a89f2be4a84aa6a464468ab09f1022382d55c4fc11640abe1a4a3a9208154cc926629222c2dc6b14e2ac9aade4bc2345395e2b64acbb87511a5ac979472e258c55a3e3852105da4224e55c3797d2c62841c85f1021dc0e40cc812ec5a83a9464f82052125c2344887d10a4a4828971346642ec9f2ca538611c24ccb904397628c4884310a4bc5586f1422762ecaf13f15caf8589161343084683b95e1465b88b13f0dc3391216e2150b13310e3589d95f0ee2bca70a715ebb8970870630772c49709514e5788b17312e29c8109757d630870b125c5792b14eb785788ca3e4e49592125e214465732aaa284fca327d0d)
(br 90
(k 8 32 0x1270a285b92a104509325b44887d4d41cd710953142bcab176156156889392921b45d9794fc25439aca1355150b09923c5c89993543411e458ea58c08e2550b16e435210af08921a859aa1622429aa3212a434348971792bca285b886a9e61c4b9452e65e53f2c62c2938868b78d235497a424652908886a9124592f12a26a3a84f16e12a26a4ac978d22846a9194a44d4a30950ea23c99086a165893613546411d290b142c378459aa31459075142349765c4af9692aa4e49e834b2a1642849912954426a34a920fabe894a422e62896d1221351763a8912225c88995615680894a8a10a26a9d8a13541d519088a7e1b43e8445351a44285d202628289012c64442e64ed3525e4644da4e354c195b54c23e6a92d12e1aa9f9132b65ec2190b1274452b1110c5132289460b71362e451a7e8684895e4f8e1)
(k 9 30 0x42a5247c3c850a3a28c474b9204564910c64e42e9052a20da0da5c97305b2145189116123d1102d9111b4b708f98a5149c92d2c228c6a8b92ac146368408ae27c5b2e620a4788f946102af96903362c0da3eafa08119cb915e13e3994212a628408a10f2448478a72ac25427cc5244314348972ca2bc205615140ea5089154406d12a4083689523c48887584c59452a22e812d245b52ca134189990faac9a12324a4b89610721743c9aa036abeb09570ee2bc2389710e1e45c9450951a41a4550b92ac3a8d522c4cc559451aa80a6a25226a14f4d56134e414328732761432e670c9d90b2844fd0515e6c4c69554a45193e2164284f95651c8f8b0a662a2a28a89aaa484fd0520227e409292b409f25cb911e1aa4d42eabe4bc8f83a94617228c5b0d52442e44787217255827cd511c5b8af112051444af8c5893b3240840a5e47c5cc5c91e1ec5783c89a8d2444951221cc5594246416e8e93525255c5397323e2bc888ab2b5210a108123e4bcb99771124e43986a91e554b69132325445b929484238af055242559922c41364b84bc91324b989996e42c9084d09120426c5b03b9629485789107d2dc9489f0ba0fa409420322b227e64922515350a8a3e27c4793f136594a48be8ee4cc325692e44ec9697315e6a86489996e25e4d84085d23e2bca1a7e2e29a848a322c624451ae6514604b903a94211d6111f172a88aa081284604c90a142c909451625582d85092e5a4a28910ba2ac8c9212150d)))
(k 9 22 0x13eab84fa6a11d274a50b1c2514aea3e51c25c42902324868508b52542844a8b55240e61bc4093749c2d86719251c558d61163b81dd351c2474aa86727a1d45a850a165182547506913e4482d94226c224a32be1dcb709f84594627c97a529684748f90d224b18770892049b8a32f45bc94893b3e51c9696307347c648bd2be4bca28ab40452425d3f0ae1ac9a897a3e12e379774cc4a4398af93e2d68f835aa64b428c9b10b146a3850a5e0de50c978672f45acb7a6e3320e64f97223e5bd331334341d4999565389a8708ab13e4d4a492d0c62dd2927a11a808349161565e8c92bc156408be875254c796f2be5c4cc84b99910125442c26c9f1371dc8113d12d27d45097156b782ac5d0fc4b44f17d4bd1d11928a8f89487551c1d48f8a10b42048585d1a416b57d57266504b791f21a2384295e28a47429c4a9022165584b85a1c427c470ab2bcbd02f4971364049993717c4fc9694913f504b993318ca891924e1028f89f90e1a410a40ae223e0e49f15eba89484a4b99614fcb895f07e2248f92a434578692dc1d44bc9f97521a47c8992a554558af0d26484a84089f23a17c771160fc9796f11d080a3a5b44583f23e4a4954b48981c89b8974a4898251561d45c8471a42449b96f23e2e45687d075254a10692bc47cc909fac227c17d3725e2bc1691f28a5e9334d4bb)))))
(br 91
(br 114
(br 142
(k 9 30 0xa711f09717617c2d8792f4468951262a43f8a327e408ac96108b2f4498a314e1a45793223e2bc9f8652c418aac8650e62e41889e9235c48c92d0c25249c9b213b61c498bd30422c5e857ac25e4ab0cd14b1b21fc938a912e254358a51813349f8a29363024549f8de2ed6b0c21f4609391c43045d8af1364ac398d928427eb8838a8a5f447cad89b14a2849e89d90249cb90fa0549029393b22a5949c99f5845c49699a145204499190da4f49f9391b267c610c5296264b105189b2e49a94524e61c3f88d12a24c5d96123257c1f54b30427a6088b2ad4f01b29592726a234a9ad65c44a9163052107d13228c0c24d9760c257825146a288f2725e840ad2634146408730c447c5e88127220ca489710428da10722969e82eca311e094751692342a63088b2c64ec9508b2c422c204a312423c558fe1022e4a116f04d4fca59520bd4fca994518a2545145190227ee48a714552c1fda10612c49e9273040ea5e97d0fe182a593911a264a28951623683e8a494508628a55847a5a48cbd2fa0e44aa4210228c9f8459320fa1724092e1744844c8ea23c2e4398c514620c088212bc54c8d0b914b204a91421165885e8fe123256b791f15e1743f8bd1622346149f08729c9f9826ca821262c4b295909f98253d1f2424e50d)
(k 9 43 0x59d532b615e8f94327a1e44aa8a5a4b08a0aaa2748a8a0ada1d42ac3aa6a9086dc8151c4d42c24da4e57c8f88713a5a9511435c44695d18a594668bea9e22a968525270d24c8a792d07d49c8586b32456c5591528e9c82aa1f54113a585212a651cc49712ba5944c94f19a47d630af52c9985a89393d5049c92d2ba4cc4c96519a4d52b0a191a0bd5154113a282314498ad12a20c388d227c52c9e9392422048a9891825145e98b25a9380e25e8ab13e21c398ad1522743095e5a4518b52ec3655f2168c89a8a313a49c4d88b2e29d85949a92d2c28a8af0b92843348b14e4cc5d8d90cd304a089397a1729cab2145127504b915a2bc9a8ab0e64ccb68b531a5444a89d10e2342ecc925aa684c8c92c417a14e938b5266908a125653cac93511a594a88b1276334a504ccb9324276649332d21cc35a3e544a288b0c9334334811512822c52d1332821e43f8971162d44092d2c2544750589824688fa9a1165d8999364644cca52428688c8ac97a294509651265241bcb926647c9d8cd25a2ad23))
(br 108
(br 94
(k 9 36 0x9f80c24d9610fe2a48927a90857a3224c6294f20a524ae8771945687914e2654511d11311d26e9095b2b252c959612ce594918592165754111d4e4a789919438a8a0d4888898651d446585057a8a5a88e86531453c8ea0a3e8a493f4ec0a2a290b031474829652b24ec8894f13252844c4da72484474750e21e4578831522944c8a29212d45394605e541414858c10d21c4969192920af5049fa426140fa264b092d514b51054043a8c514a4441fd4f11a32a4e27e08b18b16314d4113253c9ca8a1d4514c516b1361a4ca94a05aa42a2a7a5644fc484af23e264a78c52b24ed712c22ba8088ca96594888caa98a281f4608792164dd45276604b69a120a5c5192924fc8f92325a404889214cc49c2aa9395f24652458d0526c555530be12b5043564b49b18a1a4b091927a1e52751429e93a6624e1548594a2820ca2eca5a8a1bc22ca511a24c548a32aa49c5393348448c2fe4594a8f8938fe40888825d2d1168e8a58a527a51c11c4749707d2eca585f11a9f8348da16d210aaa22ac826cbb53c53c4dd4b464222b09452a64653b04d84754b4848b1544fd1f111097295330a29361a4378ad1322a4998a714a938430971e4474930b518a414a38552325bc8f94f0e22343c8a70a2a7e5289908e8770aa1c44c8a50c63ea4e1ac498fe0fa1160d25d93348462862a025944986291a1164051d0c54442949909b28a4e5050448d23881996a578528750aa5849c8a72ba4cc5a9652821012bd4f1614ec47d055248f14f11a27e829812161634152712b58449d1124624c50491939524444c894f27224c8996557425c1948b23e23c3793f06a15444cb896f1366441a89f08a48ca188d0da5749e89723a28a47cae93d15e32a82246938a52669089c84f1454849386d29cb9)
(br 144
(k 9 32 0xe64dc4a48124642cb795f28e4745c8a330e1944793f294568aa92e11ca591f2be27c9b85710226c3087111e14a2bcb90812254514561c8b0a51bc27e42ca527422c474813044a4408aa14e4686087d15f49c4a4af11e27e4a49596127249c5195d2e450947454116aea2627e174328892aa0ca1132ec812b623ca994a4e43792d142bc8528b926e4751107d0329724595223a304a689d1363a82a8ad13a47c288a924e1523282e41953f055305450de0aa5389f9360552460c47d49c3689f87f1765344b92d1d45089d204578a289f8fa23c368a115a2749497527c1d45c91a445410514bb4a44e95324e09b2ec9f15e5a8478c14cc2d49484e89fa524dc2255315a2e46548d22c204a91951142349495f26e42c6f0b562426c56a5a089152cab022da6557109494a8e84791d09b584a38b9614133554be98726e1dc4f92d4a4569a50da1c45c84530a52c548b55741024691d172574328c22522d51311f16a938aaaf213f1362d65794a2e44e89fa1647c518bb15a2d42a47151416a0ea4f8630da1543b89b13a235291f42662d48b1361bc3086d0e24b458c7d15a1164692713a2e48ea221162662049395f11d1729f89fa9622452ca9176b587d22251c4a4b5454cd)
(k 9 35 0x5150508d12d1f44ed152722651d1152e44e49992725a5545a942544415411415840548fa51456a825d86f27623e28a8e9065849e8294bb15e4eca19654a4258418a511253c4385c9465550b0a51768885d98a0432a46b08e9724dc258872f2458b0936102444cd11d504af88d2a49d86931251cb88832b2534b28752c226c528a127a2b449c6f1273142951140420a9396130656c4197128e1bc9d8b944c47c5c90508b17d4a4ae8ad16224e22894a7210626c518a91425c8ad95e2fa8f93e11a30a2a13e4a4314549130da5045289b4745786526405d154c4a0225c5789b2ba0941a9591321d48a88a98a2269b88ea52252509650751124dd1111d13626e3a9621415145688313232a5a13617694847828a52604b89390e26696f12947c334529615142950110e2bc329132d422aa29014cd3f10b0812ba104368832b22c42e875276514449162d480857a5a4dcc1028c7d27c5c8b518213e9c9132664e85851520210222a2f24f4a598733449d3928c454af0cd2d428a8f94b2d642c9493d26e45a7e23a504c109497b2c24593620239933232a984d8265014b45a8cd13715e2948996f127335111414e44dd051712a414527d412925448889b0af4e4a395b12652cb9085a4e44c3e92d2a65bc8098227694852c828891023154528e2348889fa3a42c4fd131292aa9d83ea4e2a44a4990b90e64a4cd4542ca42c1cc6f1691651368294b2aa4dd592024b48b1592a64dc859293342b2cd98728e4049694129a2748588126e44577022a225282bd052029385f4cd2b)))
(br 102
(br 138
(k 9 22 0x27e3f92e948af584a31292e44a56b08f634b484ca8a1324a5530b630ab2888a3e4e40fa9493d27247ca296a216b893e25a136578469821a43a89915a3094f10245852c1a53f2049f2162d25257123e4cd4f12e28c4096914b49c4fc94af221c0f2bea162e5110a792a5e44399b18a2b42224a94542cc48892ec52c42c9524e88933226b09711112ac8f84128a224548af2d45142da4e48995928a4a9561cca98b91c42963055316a5141f52925a23c558bb545350ab1331bca78bb3247085847095215e4f8490da52c2a41fd3527654cb491325242c3851f1292d2585270af6356b04c952518584479111562e46289a92a4089b07f13549c5595a2bd4f1351565da3a0708995bc5a95e18c3b84692e2d65148894916a9395f09e17c3049f0af51c0fe47ca994b0ee52488a4e4084b56b2be51c85911192554a5a7e12d2d4a31530fe13a579652fe4fc5dd452522a4468c9216385334ac116388a4a522928e894982274444ad12960422cb908d2245485a8af2d69a8809112041a45ac349392c6524af94522d1f11132470a4211633ea794513b18251c9ca964ac544b514f16a2d851ade296b88b09392d21d53313f47c2c2409390822e4a98b52a2c08999291894b4c903e9821d45a9512a61a549022932304af1294850d)
(br 134
(k 7 26 0x25247c579892be51c0ae0d2a7af699aca4e985444c49212aa17428888a6a5448f94504aaca554a2812a6a6089989d2641a44a90223e5a8a908125247c608831364fa5a23e24222d292a22645289b2962ec8912d4e4654be949296444b8aa62528591d)
(k 9 30 0x8e8c5088ac25d48f9591128594503c87f0ea2ea9b88f28626c5d95911f2741766547d36294a222228085da92222c6880ad61015ad450991354a4b527c314711c213e4a44e95d0c2554b79011690694d4a48de1f4c104ca2250c328c12762bc4e89a94d28ca48519725a4aa88fa8aa8829e2d49f4a53909ba3a58480a7a222998a482549d5744dd351062bc5c95528a1169e84051f4749ca561450bb2d4ab12e51c229690f228c1a45791e15c3f8c913f264409271272246091f0c126a224a789b1112ecb5822c3e8d616c254bb1fc2741fd4f124564408992c652c9ea8a1022ba80a9212a0d21e53512e5a4808a324e4f44055d2c61649191f28a524b5111176a893e5dc2642d280a4e24eae88096a9580d29a8791463244c97b08a4fcae9692b258c9d94526e2248f8c13024a9774cd2d0968b594522c1c87d2fa8095b2e25644c939053d274051f1c223e9a95d16a52ca894713a4cca908d1722b4a589d0ca4b45d985015ebbb2a4dc3f8e10de4d49c84e93e0facd88faa628a85885a960fac2aba474950ea5549f889051455a3e11a94a6a1725246513a02ba938d24ac9b94327e94889246b98450bb4749509513a4dc9194b2162a85788961c5444d4951d411f5ac952966d48593d34a5e42e881604286a28b0a6a57c5854d16f4ac918a32965449ea5a12d28ab588123e4f5850b58fe08f15ab59012a2204bb13a42d55129112b8852d0b0fe8884e9353848b0550a6a222aa2249190b4a4950512a42bd7127a2229a89aa3e26e968aa9c29984045788921628a28abe9492c657d1f1c210b5751122ca887093a1c4554a984527e4dc5d94b13a3848890b23e9994a0ae4fa5257c9594b2de21c418a31362aca383492a1849e95126654c578a512942c2d88f027c8b0ea2ad2914623c5295f2d25f43091147c216458e2404548e12d521)))
(br 82
(k 0 0 0x0)
(br 134
(k 7 27 0x54c5151526e48c9592d2165ac13b29e414b494112e4d9825148891f25a2a45e85e91d2524b4a793b162274af4fc4557b04d54f2bc64a9629c4d4b913211aa788b36a574a98b92bc3a94d2822d48890516226440858a8a1b44e84f0c13241294fc578b912a8a88b31e5bc465451561b4918bd26c4b8a911e99959)
(k 9 32 0x22cb1029e5ac9b2553f16a1a4af9332de25c3f8a125a2a48f8a296258ca5854c8d08d4142a44a96257854d4b16a25c589272c61fcc0a266084393212a88827a5792729658ccfad659ca993908127ea783e9466544a9294742ac1829a88712e2ac9528e414509332ba42c949772ca444568a29620d25a89d2ec1cc2525a87f14b2bc22d450952c45398215e4b8609461b42c47d04547416c8107123c4a45885b12e2842c54f16a5d88993a2a49f08b23e1dc998af08b24c4d43108b204274a914e5c8e106f2d21e43687f30244c4c8691c264826e27e8589b13a4b4c796b2a227c3995544c5790122a15e5cd290b990144cb793d0e65444e9151452bc5d93f2021fcaf22a1ac2d89d0ee4ac8585112a23440a521122de3e9264582bc8b17a3785d84b48b2a61565e9635ac508932962044fd0b08163c4047302597642d5b1354f48aa3a1560ca2aca595327a5048a95e2ec2b89d0e61564d92d07f2055d0558fe28c4e87312627c4394e2525c857a6628a14e5c92d2ba252bb89508d2bc8a85796a0af4fd7101ab504894fd451265e8579762a63a82bd4558c4d53347c29c898af1364b4c90caa3e4f4499332a652caf894a3a48ce1304c091148408f94e90941192564b48499c21369988faea0ea4f88a91a2bc07d4a5272d42bcb11214045085ec4da3a554a394b12e202439152b25745a8e12662bc8f8708af27c9c92a11549c809372ca22a48c3ea8a32813ea2a7e9d829d2113e57c589592f248ca39410e6194998b51922bd2d14516b47452caf4d411f2051d1c2558b58b5a425742a86d266242948e1282194b905c93e4b4aea9e02047d1068e8b107d29d150da1944a9372661024ccb92ba504709521021d4bd30549))))))
(br 90
(br 114
(k 5 20 0x654d51314a908a129a594a897108f5045394f25e47c4e93b17221c5890d)
(br 102
(k 8 39 0x474844853725a349490b95448187f1361044884891e172a2890a1a4042e56149cb994b33262cc097717353cb18952b61acb28d92065d49b9691352521b25ca9a22a9e85453544c3651f2461221b21e4474b41d44543c8a112a5352723c4fc9a93610b4eca595129a4dd7104da7e5ccad93d28640c4794b216ae826a2391f2ba5cc8089520693a921421a47f09b8954b4731352521d50d0859350e621ca49725742f8510d64b442c5727a0fa2853712a26c2450d11e90a220a1434328908e65293e09707d2a29391529240c9193e1ac5190d15a2543f855112104308711222c84850b0871734543f86b0be4f855013e4a87553c18a225443f98a0d2308314952164841892f2263883a88a0ea47885929164bb83fa8a294ab)
(k 9 31 0x2a46c84fa4e574509512962e429a529292a2664b893e5c97526e5042186511e0b927a24c278a70d23c8972da505030d51352e48b13a9086c93b53c1724f49f2764643f91f2521cc278b14444842e4d51264d494a6624253c328731521d44ecd526a368908a290302c8b6a425cca5b0a1b4ae8949425544a53d49c24e6c83eaf6594aa95d136514509411c440c9ca761b23f93e51c9a8a94fc11cb18a92441352ae58cb49552862749786aa462baa0a4e27a5749a97114ea796512624249c2193f2c64bc4e84da8229cb2a8a819112724a454a022ba2a48187b24624c9a9214b45584b48f8a2881a9e5c9891514ec4ed012526a86a94e1fcb89652221511442e9a12324e4da89aa52664b19810d55842e50314226a909710d242c24e9f89b242888ab13a26a47c5c9812065848c9212e21aa9489d216a293e126364b14546244d42451f26640c90a2a29422c692e2534a08611421365880d95143f92f49cb58691264d49f4a49c803ca6a93a0648491941354858ab2522a50125a4454912904d8b90349724a515156214b889d27d112ba514a08a931404d93b4fc499232324e4508d2244288430f25249f15227412288a064845592a1720b92a45587f14e5845894b4544b9214340b12e2585190f24fc9791f242819112de06928a4fc96852a325bc6c9330f647d030f219c1f51149c14a404509110f2818fe28e2950d09f4dc294a71565e89089d92128e55c4aa2a48c9c86ca4e1b2b38809214fca689fa82242948690d92c4484a5050521252454969b22c48892e31513)))
(br 83
(k 9 37 0x23c4892d0da18ca887d13a2243487510e27645823a9094113a4649488723e4b4c11351526a86a9360e48893e1729b8809292f2918489420812e4971924cc04d93e4d48e94b2be25c4e891304b787d48427c8911e14527d1f09b4ec9691109f284204ad09f08f9aa409230ba0e48291111e154b904da2a21c319372464ec968ad12e28413647c9d92d304c922223c3488b2544847b01f09f2443c98a04893e0ee4d87d10e18d1520a47c3d8a12a52704388f92125a255152222843b9871aa5bd1d0c2274ae8552324ccab09d9922143551f1821fcaa9452424a44391926e48c1dd1d2224b50d0ab0be4f4bc9472ba4cc8f89f2f41522f5210a1434af14a2c64b41e97126625e0b596f474339952ba4642ea8a4544a891a9a23a888aea5224e5092d085304811791cc24eb9a3e0f243933282908d18ae12a17a429012ba4148897f23e4f406a91a9a2f52125e57cb291120a5c42f249d211294dc88a3a08534a5d445a42d89a332a09ba5221c458fe26ccd95b2864f4b2905222ae83fa960e69c9872942f4570b0a428c92d18a1368a95927c1fc3d8c50d25c4a091113e22c9c92d136a78a491e05152410e8e96128e54496895484a909ba924cc968874ec4749115d12a2a2948871525781752109b294459652722142a91520a144998972e4d90c513b088a7a5c92f121404574b88852b28c94a594a08a92721522e5350814b429475024690a8a1f45085728225c9d911204b092d2722a44f97a04444298a938a927c8f1190f24e8908bd23e5bcb29013044d51513b13e4450d03492e57827497a424449184e8aa3146089aa724b424697ade4542e42e4335648c93b04892e8686092d2224653708126e3f992182222629192ad030408a0a425c87b26a21655c0408ee214c121c9f12e4851d1192bc484a514624228a1024bc2f8c112490a3a2bc2ac252d21b451840a3e5e81989726ce5)
(br 62
(br 174
(k 9 36 0x668812ac9c8a113690804e484694d44e9511224044d430e4a93f06a28c5c8714a4811151344293e10126a53c3989d2543f88f32432485a924643249091909a534a2885434156948c502893e6a94913540427d0d2325785152910b254b295924e1562e49d87329e4e4b2a6a60857ca59592e2172a88870fe16c4b8550821b48094914626c2889d182255150439824093929a28464926192a080d22045192a214a895f1362ea5598526643427d650852441364349715e6485533427ca59132864eca393f2665dca09652e449a220c527d0508a9025488097a2941724089485b12ebe8690c61dc8c94b102938a928e57c9b8651725c48994a5d4809111113349693b29e314ac96520a0a51732044151131214aaf85c8ae12a4792f2965049b8650a5314a796f1295145150149c4a450a5a22cb284b28e44d3f1214cc20a30490a8a18a4149c87f584b586312a24c24caf1130f65189c94a27c295370a547c5bd112f413f2e52929244c608a9454d91370c92f65341721c93e9389aab21026296529e4e4314a0a320474854708fa8a9786aa1a0af324c105790d3252d1271aa9d8529b221a26a9099a0952acaf84fa4e24c2a8a50a521c4b8d92824651101c4b90712444e9aa26a564812924849992d232365150af24e40455937192204294d92b23042bd2d1424449d97a818609610d2184d083913a5446288f99249c2a22da5e2a244ca0a5a454e5)
(br 160
(k 9 36 0x1132964bc5c9b728628a549ad30a1d4a88b130491830440a428c88f2b227ca793b048cd522652c9d91d252a290b49c26c90a9a2069988f92923a96857aca1368088591f2862a4ad947246544ba88f29e4ec4f9192ca4cc8094d5c42d68e92f24e47c4e8b113e4cca88592024e4a39c50e64a4a69652b29f88e90329aa4911123126534c293f0ba1d4b08810f617a5187325221c5c84d93e28a2264a96212aa489faca14549d0309f2ea40ca104f95928e44d4513f2c4579611725245090112a549b2040a8a26c8f9332ae5bc398951aa9086124e0f45088f13e1b42a94f2b2142808369722ea8e9114d42ea5e873142544a289f25224d050a295e444518772a221c474484af3049d85e91e17a4f89d4342bc4751115241497893ab251c5f5392523049998a09093a584808c12b2434b288525a2ad0309d2e45e93b11e44cc909b04b1022ad1d2762544749f10e24c508b90b91022ac6298208f47455a5a5446489d1455942bc4d91d434e5)
(br 75
(k 7 22 0x22c7113e0e447ad6244474812a22743a89799a19a2a90509a9712025243b8895144890d1024744a9aa1425e80a6458c106e1dd6b1ca12cc592f23e23c5e8d542c4d83687720642cc90d9266394a50c917a3f822cd519a26c4787f25e36464899a0623a5e9491ca93913)
(br 53
(k 6 32 0x66a2a5091f0d21fc439030ca1244e88898a1b25291d0e23944dcbd03a99a8693e21460ad609221c3890d03e1cc4a95f10a3044e8be1b221cb10913543b9161ec648ab0ce44c9784f)
(k 9 35 0x4d40aca8e4a4cd2544088913a9984f90d26e48c4787f232514998770f6488a30c526c498819aa04093eb59292844ccb104e8af43415623c2391652c52d3b16257c9c92f28e8a972294334479920c94ccc109f47489826a0fe949191aa0fe8a91d13526c2387722c4a8555ac588a52723246094949c2944082e96254840c8aad62a4a48819624649491d364204e5088a5a2845291f10252c9189988ea5a514608ab0a13946a90d5ac8997a11d246608d919a2464f8b29232fe5c4a490d4dc7286c936438048a2a2724bcc50aa9a9012324a8852921fc448a10d52e44e95626c8e9270172098ab14624447a22b984d8a31350da6287120411c3fa92122868a28911741354b48a8ab2324888a8772e4388691423a8205355341226290226cb1a2a2bc5c96529a524869232325444908f0923c8435112142ac3aa7210a5851d0813544441c48121a1b43c9392464e93e21a44c4d89d14211c931731565488696216222c11d454ab21c4a81fc774e411d7f0d22e43a93324e608a50bda1a23cc905cc8592d4a4a890128a50cb394b25e0334fd1d11d57c4a5372461cc8c93e4cc5842522e4b289b27c27d732ea5145284f9023043284b4fc2a4871114dc4dd5f246464b11266c84b48f2f40952ac590fe2844e89b14a2ee648a918a26a60843a32182364a296237e938bd05922a6a82888a9b22ac6a85caee4345e85946c93b4448a92311e11ca299a1024d93e08e3642a85f28e10255a861592a25fd7303052d2ad190da5f49f99f2722e41aa5599f4542adaf1474cc0ee274bfae68085ea2233ec392727657a061161564a8579362a455d8113a102478a31391c4474a10a12944d5513954f0af0d91362f4b984d8fe2744989f8cd2324d4548772e6438a595e2ee0e24f91e2960cd0b08f11c514ab0870ee2f4c105ccb9454d50871568f93322c89947147325210294a917a49d3309f4d505)))))
(br 69
(br 174
(k 8 28 0x4f8930c5122484a489313a2525094d15a1724d84f9b21b2a090210127c8ca0613527c2e4632061fc358472ca1dc4785513a55456893444444af12118a42ca094527618c8c89b24e4546c92a20636426e949351560f4249270872443c8b92069091913a13e6294a4d4409850f6949452025943b8ad25a2aca493313540c19a4f85592a49c4da42464a084092130413e5c8ad12a8a85c8c124c478a20873144d8851421dc5794929a364a09522327284a48593e21ca087f28a2544d8af1264644794d22a8685496f29a5048c92914225c9b94513a04898a9a97728260933096254b2939292444868a541418a4846c93327e47c9ea8a06912c6c91e2be409370a129444d052761568897a17109f2444d8514d4438629561723689d10a090a4e4cc4b8ab1590a25c92d4d44049510a2750313522a1fc8989d1a440c4e8ad13625c811015245e85ca825348584aa1a41448529127294d5)
(br 160
(k 8 31 0x474859492964fc50885a8a594a889d15247c8090511d4b4479391622f447489936232a79331194ec48d5914f4442bc4fc4a8af22625c9b0a296513e5f53f23e4dc9097a50c859330af0fe57ca79262268c85ca066c84f85ca0644ca7a6a0af4842bc3497a46491834a521048e87322626a5c85c9131422f481151272ac90522220296a4e0b9a4225c4387715a53c999590fe28482982354ab0af2ee27c438b90b9242a891116228410a9493329e4ec969822750d09f3140ab2bcbd0bd514e5)
(br 181
(br 102
(k 9 28 0x9d2421fc4d93e18ca491524e5159b2ce18a34855aa218cb78ad23e9a92320211e2ac27c81031a6a3a96710e2b503088936154388872de4dd0d09ba2255c6c91f28a11d0b1111dc9981a4408ab13a3649f2ca194358ad0ee23c2a8711364b82ac9f2bc2ca888c503f93e4084f88e1542049b21a0da13e9087721a2b4750853642e64ba164cd29088a1a28a445212b20fe5596f216bb89a8ab13a5dc808c50aa1949995528a26a314a28d92ee2b499a521dc5786109f59443a9a26e2ce4893d2025244d8af0b942c6c8850409724dc5796525a404a123e2422052914548c10a90877142172b99490aa5590d15a8e83186b0fe184b3879136514a68650b9142408368d23642e5030aa0a63a8869121c427c872661121ac3f8609024cca68650812143a87110e9087715a28838891266154918872524a85446d3941124d49f142204438ad12a2ac28a4fa065944845087712a85850a1a0d2284868af0aa11c3b86b2ca5644f87913a4b8b2a66394a5)
(k 9 29 0x1554a4b494d2a258c889232be2952150c3149188f2022845791120a474948bd49c27c9b15742cab17a5ccaf9692c242ca8965162354a69052b22948894f4fc40d1f09752c1fd3706a8812da61ca589720a93919222474cb8ab8c14f4b2855a3e4dc2bd2912926c52d0b4d42bd33048d7f2a2554bb9b72221dcab88727e359c335e5a49994330e59457a760c12528e85510e25c5683489a8772bcd506905595e8e95f26647c47a4224e52cb991f11e2586a8af1444e84f92120427c4287715e4d88f8ea27e82855a221564a84b8ab40c2bc26cc123e24c889628a857cb7a3a2bc1a4578b135422a6a94f2be499372464448f88e95615e9989094a2f54911543440c498a115e2fa9489b13a2a4a894d2b2594a788f21a4ec6a893474b99692a253cac84fcaf4d44d50d14259417d292762e61a44e93e1215149da0605093e1dd3549d151032c42bc90a664dc5152312147c8281986920a4cca69712524dc918753148884b94a5c815e9f93e2f48c91111d26c27c8704493e4b92304b90b22a52c1a94d0e64dc94a8a2e44aa4212e2f44392614b14557cb99370871fc918a295e2a499a425648f8952322f4a793b2944442e4a540cd908f29e0bd1562851d2425791f22a434e5))
(k 9 40 0x2062223542395e316cf85ca0a58c9d8818ea2069b9230d62069389b08f2c4608238ad33e414a485f24c528889b202a4348188aa7e6249b881a720cd4d427c8a89b44412c1d51140d2d0969452964f8ab48c48d9f0a8a2a5481fc579035cc5cca11362e862903048a6a1fc4d94910348c4551921a2768f8d52521249f2042053310314b0cd2443f88f0ca1c4a288923e298794d41d8408be59ca487313626a54888a062526a866a4611c9f09d15414caf09d0812841b811ccd222488a962440c7712a9382e44741b4c517c174a10ab4a42e47513526c9f0ab1fc918470ee6082e44d9022bc1aa40c530ee4dc50ae61aa9191133e5882324550325248cd519a5684f8354af40c2bd730e619c27d132be48c9b87724c18a42ca59671265243f91925a4f89b2be48c3d8ad13f2a427e2049f13657c918a923244c569621944a9b20b9a4e2748896527657cb89231724f9351aa464bb89d8af24e6ed0321a1dca553c17c818cd26a19a2e4ab2461453649b13b35440d0d0ab9562b51521c474629ca11113b15681893abe44c26ce5246a78a507f2049b90509f4346097a11e10255a4216740c9091103f3348588697269c97))))
(k 9 28 0x5488c9010b1096a42549aa1626c864a2281821d034ec13a808d52164a490a7e2ac53c6aa1a0853544e94f15a2a42d85489d1125585592a52c9d95e10221a2ac4293b24e3543b95e284bd1211cc6284353b15e1d43f89720a4b49486917a514c102be909266c8af0872c46a89526a4351d043a3a4fc2bcbe92f2464b49aa8a4649089d18a23c2e4c93944dc408552323044e8b910e17a5492722248c628b11aa3249aa26103254818c513a1d945232504859432ac498b115211930e579013543587318b4ecb182bd0349c3349b0b13042bc5c9293642048193728e504859772c64fc55a4207b1262e50326a4b4a390b2ca4148884f1624fc948c121a2acb192e28a364bd11f0a904d952498b10921d44e8a112e478c92961cc4bca515610240d2118212e324cd165364972c61549691518215c4e89091f3243549109f99a5586aa9e24e3a8731452c449d3b1262a4950a509749c2c8c5152304498528ee3f862cab1921d48c87f14224c5894f09727e4d8d50da4ec25d031523050d09a9562a48688a96215236825c773244849313f35428e4b94508a1440f85f1262941989529e4ec668a940caf0af19a4fc8291f26a314608a892f1121fca59aa2968688c8d91121fc9685f22a5887527653c25cc909b2a49b8c613b5749f90323e4849b8ab1425e8a69989f))))))))))
(br 143
(br 91
(br 114
(k 8 32 0xbea56196a7973181514478970b14b4455210834a41a4bb0a316528220c5895329a4a4a4a5629c2e8652e46c84798a58c9e92717a15e5a53524a0a74343157d12e66c9682c56925250435a565cc6c8bd24a4cd1d00d232d412ba4c8650f2254b6a1a234478869252ae4fcb19272664b4a195d11a28a6488ea521bc9a94d20407123c29a1a2a4c885153c3093d0832666099a192578a71461ccad831176484608b515229e508648821942e89f066a8a176a79025444ec6491a129544a495f0f22a4518651424c895895a76658524c12be194b9a3a868bd1534d4938fa13a4545d91d0ea144308a0aca4b49e9211023646292725258c5e93546457419a9da9e98856cb948c5c45093b29e528ad)
(br 108
(br 94
(k 9 27 0x5149b8b90b920a53ca28612822ec988528b926e26e6950507a282a2a3a4846082d2a994a414a492126a5046088d2ba808a993728234a661314451904789702290520ca09164842f645abe2ceb595b4cc158a307628a5d84ba025ccaf2d28ea7e2e462d2b2924dc5049f94927a49559242998a08a0a7e1e88e97663453d5d16a544a2812e1dc9095e9995d15c514a7a3212e2ec2a98d2ba464a88a916a5155315326e504ae8d22661d46292528a465312ac2ec9f92b2824650b0a7857a0a20a222a79721d40b4a3a888e64dc9f8bb3225248c8a92ba1a4a51634c4908529534053316a5142d50b55c5141468594f06611439847ac612e4f93d29495852aa628a5c84051d1a453c5db321062a2a295e26e2a2a2a7629a574419212d64aca2a3220260a4e11e4dca78a92ba49c9a8ab4b411a5592726e27d39052aa612d28a578398c528aab882a7e16a3e8a093215e2729f91d294891535742a4b9090a4a2a69a88d2e25b48291d2b255c12ea28b915627e514a92be404d89372165644e557504b584c5572823148288d2b24449a92527623ca893f2c6ae89909916a4945743ea8296ae612114a1acd188954c8594727648c3a95932a4fc8e890a82568469452ae54d850aba5aa78a9841a1611211e4b976366c283995a1465c85ca9e08a1ccaf49d13)
(br 84
(k 9 29 0x5157127e898a713f504274bc8a131659cc09372fa574aca4a234b78d317210613f1a69a89d42d272a211a9c8b513523a5285599a2ec6995713e4ec9393717d5041dcb9175172b78b7b0a9a92d0898895054518d28a3e81096a2b48a8a7484494938b999a284a19312f25c4ac9411724fcb494f26e2b45051d534474a295127e25c5593732e2b549090a829593311d1a90a7a7e57c558732ec438a72e24c4bea8a5740892ed2d34a5f4ba9890ca4ccae9512e24c53509fa66578998af2264fc3e9322b44cc9a91a11a23a5247d34c34c969752ba4ec295271534d52b09994a9084cd4d14928e714a684188a1f4ae8352622b4be921514cd1414e429ca79452664849c93b2622645798928e6441f495abe132be89a92b3225a44393f5c411e4c85d28e55857aba23a899234542e25296a8088a853d2732e5ccad939266455252c417429e574659793025047d2e62244790b14ea284ac57a8a58cd699714a42c659252a2c58ce9454d44acb782049988a5254522a5c869899972224564a52e65455b0af1fc2bca29732ec4ac1152727422c4689703895e5749284529222c408730ca6989d12b32c5d8a52ac2bc2c5692b25257d05da4e9b89a93744c2243b87f14e14c4b88322a43a0a08ea6651493a0a4e49695326221d19)
(br 79
(k 9 28 0x13527e828c1204528991051a63e8cd2a21028088095a21662a8a172538a293529e9e8b50bb0b91cc3691e28a404690cd15a2e4658af2864ec95a2228a42c6685798a284588b9182294a08b554c1723053513551531060a022bc7f0c31052e41f4ae8bb2bea293f09a93d54c8296b16a284515015f42645ca62575053525c4b19972f229c5a96b30a224989012fac88458bb2be4782e5112d62d4a488f334256a98af16a2b4a48b114255c5c850a02b48b5a468a849d3f085a4ea98aca3a2c45084794a56ca487f15e2e4a2a4a26a5e43e93128226a5a8c115a2bd2d0888990d30c32044b9632224fc9687d1013344056b5cc30ccb089182a989aa7a938519721cccb85295a5c42e5494dc20a4949d95f12d28a69a4e196be9370cd42c2d8c51722b41a6938ee24a32d5313f1ac172828c52463988896a23c5388b2740831dcd79864dc24e4fcc319a4c45c87d2b65ac5791d28254d7332e13256842d85524414a711602d42cb513f4f49292b4a412747449d4d12e5c4415412d62d49a88b2529591526e8c89e85a95f3345c57d18232ccc856cb930c15a52a8a14a5052910b186574a68a52760b4a08a71275fc47ae62ba504889a609a902529451423049e9760bb5353113508130c2d48f40426a30c6089d302bc8ad2ba4c4a089299a1f45c9492525aca2a6e2822e4be88d0ee2ec44973262174a28a52bc0ee4acb8a2226aa99454549685f4a52de8ca422b21cca0846a6a4dd39)
(k 9 27 0x2824149888d29e145414af15a2c45148294a12ea98515051dc514a9aae2662bc54ca544425c888d60af54c30d452765183f8a315a64cab94d0c22acd3077156292468970731ac568a50ab14a9897229e5a5510c11052ac454c49572625cc9194d2825454522232d3f11d19a2bca78cb4b4172989992742753925242c54c29d452ba28a2ecce87f0ea5c4b9a1613f1765cd3544c0694d5134dc5ccc10732166189993a2e642cb90a51534d49593d29a4fc9299b2662d4bb851986578a684fd134d4538c32564cc9eb3222619a468c226657c5751317330cbe87513f2c64dd250b52e6a692b039ae29d8568c288842db12ae2743e90110b30c958a72664f5310a9a2650c44d371115dc4e93d1864acab8d32664ec1d52950488ae2a98a222cc32944f4970cd5045047d0cb5bca485c5535344948f1632261cc5d8d32ea5dc44956156c28668ea14aa285292729c53465855a7a614a293a26a2ecc10a518544ca2a5228250c2e5252842943b8ae8ca514294891822ac5cd4116b2744d4751492ea9289a8a528425ca19728585284ea82284a493d2ae57c99a5626a5ac295332564dc4d49d94249c899492ba2750120409732e6a49b95d2c6335131734a4998a72049283496a08b26a89b0a4f4334ad15e51ca692b2625bd2d15b156116be977095a225c888b12494989392922fab899128a8aa4208b18690882a3a14a146908ee14a1e8479760e6a893910e18c3691525a49d19))))
(br 105
(br 138
(k 9 27 0x1815141dd3f2c44aca2a6228a5d88f1b62625586114f544af14e5e45bcad12b30c2625bcaf4d427c589821624086d89895229c5251d2ba4d4618b12e45a436c4cd5d14232c5393a22ca48b4a6a4144084487710247899a3a19a91866956266414be87d15d0ab22d2b10229c9293d2e429c5d8b930d1111d15a2c4af2bc9f932106c582eade1332bc8f11a176bd8a786e0e6b484914f28ca90b11a4538b513911e618514c329249c9f9111620fa398692ce458a196f32659c2bc6188929e28d3b08f4fc609832f627ead92327c1f44ccad36c17d514c31521869687127e36cb4aa60a914f23c538db132564c29690f28e8950c3256508ad2041568e94511e5e42354928e48cc497d2ca59c4487d1862d4cd04ecaf2d22d4999514ac348589b61d44685a93f4444ed3925a48c458812a64ea021452665891911e2243f92d16a1e43785d05215418f2c48c8b511412a588b60bb1b416d350ee27c4b965284bc98616230c73058abe5c8a49012ba1c44ed5913a408af9335ec30d690b148c66a1a13b19a494998b50fa1a45c55f25649c548c112a6555315f2e42e99105ca22254751564649894521a908e1)
(br 144
(k 9 29 0x30c938cd6144d55d15d534a39530ce4c573097234e38a912628a3e87313a2e65599b1292a61845489d1562543996a1854a4a996d0fa2ac539751522742845a85a8e622c478bc8972a622c49156196668ae9522ba4e94a13a98afa13524ca68a52e428a528c31729284083e91a54c5a89d152b884081a4954a45589d1292e4205a1292172ba8ab9292764689da7a0ba11e3a96a11a92a8213b1b349c2887527c4e85a8a993e4d4949852fa668ab13d1561569297224a1f4cf93328e2e4b1866a6e26e938c32522aca506199a26a9d9332ee49c33494a9a1f41c8892ba19a308ba93a19a329852042242bcad13a6d85d89d15a1765a8c32762e4669c2888ca8ae82d469504a887530a494af8398a50ea5448d2ea5253b0cd053294538890cd30c4ba2213a4fd4d0889290d6b997215d29466a8a28a28aae9412ea2355705a99a99a1a0fa334c297514e1422b4308285355f4cb985256334b885508930a65450840a5611a579712663049b92a1452b57521a6189496a8089a8972ba434a08610da2749992715e30519)
(br 150
(k 8 32 0x266305350ea4ace29a50e226a4499a1cc3289a8cd2d430450b6a1413347d13554414661b0a266588bcaea12a2c4a495116a5649ba8a14534a5895e252918949455940952caa08af2be668a10b1574369852ea48c2bd3316a29c9d43453c61a4a21a334a90732ba2eca386b14e22c4186115a304548751026d94d2c62649892723a29e0ca1cc9b839837a1a22c810fa1642546106122427c510ba0359022744483521a255452925499a574508af02bc7d514348a324e204a98730924dc3a96223ab28a711d0d6274309511161a43a93213e12a4ea5223a574c1040a562c4c30534b12821fc288a7112184ae8c31f4ca84099a4a43a8aa0bca8a55cd89952664e4a895d2a65043092b0a21a4448fa4349487512930d35061a4e53cb18a919a5a88e83e88126e144a38695149a95d0be29c56875252264609b626a0caa28690e20fa4c9751422c43f87516a27c2b94d01ba564e92938501)
(br 153
(k 9 36 0x2825c9270da1e423d3f24e2e46d95f2bc4993114e264264504549751628293a2b257d430b122c40a8a1452a4418b962c3a84053117620a589272b2a484e88d4e4151414a928a264458751029a84a8d230c9183a96a28a708a08b554c05f2e52b2821b45a87526a204558a7142614349492721f4a988292a6081bca929412b5145aa822827099a0514cd4fc3e9571861d4aca0262c1564a8558548d6a2849a0a5946d87f1422952b0da30454d310c127e5b4b194336e48cab9594d4304b92728e8708db4dc1826d8bb15d2bc368792a25249a8c34f4292c596f49424e6d8ab11e18c20a4949e941274a49712e42a66690225c9a92317613a9ba2225650458895a3a3042f86918654c9c9371114d5190a915f3225455d32a1a453d250bb2946093529229a9c832d05186a08828afa9e5c85da464dc272a69252a25c4a9ad225c19625c5c985246464ca962174274a51391e4294b526a282408c109f982119254bb14e23c5c8a530c11230da94dd451011862c49c9252f22f2594ba9192d2404a9054976578588ca1623685494a1d51d04752b504a797526a4945a8652ca544529111851962ecc889532e9d84a94948c102a091223a505373350d)
(k 9 29 0x12950444951334508a52622528887d09f4dc4accb0e62565a88f1728585a96229c4445752b274a389f9111454d43e8651c22bc3988f1422e4538b113a3b9390cd0991164e4468a727c4acb526e5244e4c31c21e4889291390e1515350708cd2a66348888d2744093f1a42d4750a2a524fc4e8733043042a640a5657cb195726a8e89a8b55b5011372529e84a805661982a2889132172ae85314e32c2f87d04aaba578958c213e2544c8f22b428a9faa22048e8a7951112264bc9292625288f41427485a4a0994fc708b12ae4d4a69490e14e412b4149a95e29ca49634c426a4c44d5410ba5793929267cc68fa2344089a9491624acac9394744fd3709da7e13a9599a12b1f4539893022c4a48732a24c5531820cd5144a89d2ba4c48287342c2c48294615d14e82857a8a5c85750526e54c9c89d26a5286345326a475251012d4a90a28b94acc293d1162545388917660ca18691622043a9291c24d45291d26e4e4a98b524a6d8254548a52a254c61a5620c6086b26e4a44787517629c9e93923a2d519)))))
(br 102
(br 144
(br 134
(k 7 23 0x55c0d2a09972a651d5726eca9392a2524608b94a425c40a22222928ab8a561414155cb59372de30ca39496549d98515e64915069192224b78c32a61dc8ab2611316a51ca894927256d5736a6142ed2522a24a5294613a176578890ba2e45489538a2d452a8a18128217c3596925a5ad6f4ac5445a8a52722242d529192454505452929f888957286694a88a524a61533)
(br 128
(k 7 25 0x18208b2922ecc315e15ca4a5220495182186af8ab13aa695104592a6497b24e12a09522c5788d324a88c10e2274548a290230ac485557429429aa29862a464ada14ab48529511d49f8a9a6615d14a5ad735e4515370ca8a2a524a8a295e12a3293f1526a49593315a6152d061afa8a8b5)
(br 153
(k 5 14 0x27a6147084aa821462887313d2de55845a8627a9b92b1721412a288926224968a9)
(br 137
(k 9 27 0x9b8b18832543851514a494948514408931524e4b496d34ad48c30aa1d44a96b2c628214354d3f4d44fd3709d2fa22d270752d4204a2a2a28a1c2a0a4a448ab049464a9aa284093a254ae8835143798d1165445485d26a2bd4114d1d457d6b17d6645a82ec8130c6e5691b92344e4e1222c28929720ee15e2048894d14a5e45492d0ae4942bd3b0bb2ad3f13f4dc5155f3420af4ec830ab2a6274bb89334e4dc419a167c1dcb906d4a42525d87f0a569c4e82995e65c514db95d25258c7717228c41af613e32a0c2a28ab2c629857a5a59c22c830ee57c2c64ba16444a39311392f65145d8b509f56c88946151514b69a52b69f8949392be4459906b0a62544196b2162342d4751451dc98840a8e29454aa60da9b8948812e55704a96b54cbd8a9aa258c9493928e55c4dc9a95116a2955d13a2165c98506c4694a45295f1922e45f49d06918c518858d6a2870952102112a28c11522bc478b927e41a4eb98968a1a8228aab89d09d4fc4f8a199d49c4d5310b92bc50c4494a081274574953321d585152454ad)
(k 8 30 0xc149c6ad7d1412ec528550ce12ea883a85356f32ea08770896141d53d1452a44d48d14a9f8569a158c1169481249730c3b89317619492992106176d0956224c699532e4949e9812da545411163243a9631862d4514a52d6cd84f93529a4f4a19451020972f64c49d84a5275dc218a522c309060d62d43092512715c6708124c22c770515292ba93925262534ad94328e604499511fc204bb156b984a9270a918654492935176a28b5083294b1845877224a31731122d452963196544649851261dc4d4aeafa4f5691411274944fd452e44fc9d42c9b92d2be52457822c1965d902359b734226a2b89298613a478af0cb1b4204c288d1dc8a8529c23243882ac7f10241827477176664559372924a4be96d30a4d43f8c91f4274b91252822ec5792b0ca498a08ea12e2bc5585d95a204a49410722823a8651356949f84ed732744dca52562f2c291525458c938a4a6e2ac308e12d511)))))
(br 138
(k 8 27 0x989469f94622cab2de5b49e8b524a54436855a9207e23455a6a2be33a4f9722a62ac730952bc2662052b13a1b4a487924c22c7f08e85f49554ca889727a9a9760ab2be4a86524e5bc929592a220c5c89d0e61fc4b93d15a478a792b48d111825142d22ea22c8113a5945f4658a3186a78458e61165593f0fa958b511e48c70a020a489f54c4749527e48c5a9471325649aa5696826615e49c9d93f5acba94312727ebc840a8a326be9891c28e9230fa51c5a89d404a90c30ab2f2262938894d45c99516a4944d54f13a3851313f05159453d770995a42649f02b2ec579251866849c9910d23126494908130422c5954f2fa8089a9394cd0d)
(br 150
(k 9 37 0x4a4952665649c8618ea9a965065d3f1974cc5d8190626142542493a08a5783aaca1446b5390652d494a1a1691d4449531764e45d1b11a40fa2288697620c998510ba614579752ca1a46298249d4129a08126aa08ab2c64e49b96b2ca4a51d04c9654341544a8b52729f9520ee305491450754fcba8b52ae4e52b094a1a0a0a8a314ba9232ca8994729e524b595d27256494a7e4cc958b52c6c08408a913a1945a95d1840990e28684eaa6314a6a825252513507d26632c6188b0452bcae89596a21a2989f11225c62932282928bb29a304a496324ea881464cc9515e0923042687915e9a81548109f8de0969992ab489f8bb2662bc448fa27e2bc53d3330c255a102bc894d53908949428a1a09588a0e23a95304a57430a822749914f52426a594579a113230d5727e184a2a52544c91c2153495310cb13e56d3f3224c4c09d118257d1d37248cd696b3426243e8c313a654a395d0b4a8a1c42e96d15213a434b69b127230d850c213a4494d2a2144ae94916f28a64a82094224a39412c6534548695945143510d154146649272663047508e895186574815d41332ac4983085b1265183c9164a8c105048312a1f5452a43256521a23a578a9aae9581fc518812da869454a41024f98a13a594e10712d50100d69f81524e5acba9021943a8510d2664dc99511d30c9896d09f624ae965404d0895849c81514254c92ba524b2a825644ad812a228a708ab1322d4948bb26a5693d)
(k 8 26 0xcd898ae62bc6093316a614568e111e11d1468584fd2930c42d4f0b64ec504cb1512643e8b9a622d4af93e29eb49390aeae62ea3b93b18a5a4314810792c685ae62bca8a6a26a4189ab5218a0ea9ab0a102568a99291941762b45a92a478a799629e5c85693a8885d8b52524448ea0222626a2043387d2d20ed0b19108113f4a4a291d15e2b25693eb98cb1291dc23ab99792ba4a435875352544ac8bb15a4785050b2a24485697212e4e9391730b228d0114516f182514189594d4255412a2222a6880aba4e44eb0a458418a7a6a2b5490caa223844c8a52de116202ba8a68a52749f8c12045a84fd4128e55ca495d13a3243253129e2d44c94d18233270951514385390c14d442cb94ac23a4fc9893e9e84a83297d5043e8954fc25d49266144c495926aa28991492945c89d2261c29896d0cb534a893916a574a90cb040aa6282a293123a16c5c9592be4f90b26a2e64fca9a6e4f525))))
(br 82
(k 0 0 0x0)
(br 138
(k 9 34 0x9930c8c830c9c95728a53caf26628cb143426686abe274b28db15313a889231132ac444a398a18612a12a57a56196868afac61162e92d0cb1d49f923404157404c30734444b8a10ea4349189d0e236c44cb127c0715145187313e9a9af0ad444444b5171284266479621624e85a92e4644752305793e65857d0132428a6d8c32664d50505518a4145089d2ac0da618b50cb186588ab1452bc4d4a9aae4644d455a668697621a0bea1a2bea29921f45585793a2b45a9760b5444db0be992434418ab18665857a6246446a42065a0a54c415131420fa4084491921caf84f93a48411e579625d96f21a264469523845c85893330c379b526a1accf8a70fe2ec3249731221c969472ae5ec30d3f434b1861a264c444cab13314e6251d145256ac84b8ea49c28444d590ea4844f96510d2bc404c32e24eca288d1cc1862ac50d6b44ca792b27a1bc998a7292464811272741571f5131b627cbd8b514e4cc2256f25691857c9993d65c5392b2e42ac0d6459721569a8b116f27c3f85f0558ee1725487f16227caf12a13317615cc08ab2bc8e86b2262746d8b951453819441a8a25c2d8328ee26a5d8a71621cc3a8a111a61a0a384c1)
(k 9 31 0x21a08943425486a522ae4093311a202b1986274514651412f442d7510b1d44045148916d1d4468c915e1ccaf9691294dc404a289d102dd8578ca4cc2bc4f9371021cd5d17a28aa6a4e0c30f249d4513a5acb492d266958194891924a45049b89f1522843b88d17a5349593f49cb58a088d252404c32c64cda910d0af4a48581a52930c5396a12740457a6212a1161147707e27c0c8a10892f43a8a9b2e5b4bb1062a62ec3592e17665c5f1452f69c84b8aa26a54c459451cc0bd2ec4e9291063e8c928c1125d99313a4e40fa5d8ee20c4f8a10e634a820ab03bae6a2a82578a9ac6152254ba8832c64d49c89f1422a65e84e8e62bc12e4a91aae89a84b8bb15e4a985145434c316b04526e6accd86b14220c5150b2d6a088d17a2a2648176619410ca28c30c97106b98a2a1658c5155d0e69a8db29a938282449162344e96b142d485cc1a8a32f45cc2faa65744e8348db4a44f8c305e92e4e4938592b61b4518c31b627c5085d27617caf12a5aa262e622ca29532d29e89e89394521ab992914e574579330ee09742d132e426e96929384204276324af43519)))))))
(br 87
(br 109
(br 83
(k 9 29 0x9d1bc5e90d4142b85da022e6284528e1122bc8b9a021bd770a2929191452b286837a722e6b3a063844653b28e0deab882a4e6485044e88d3245e92761c4b45cd0523c8e84ea522e66a8282a289d4155f1732be2344d4331c24a48e83ba725c811eb9850d4526a06698919324464bb14521449daf14a43503252385211214444149a93123210e0c4448438ba0aa274c92721522026a83f91e22c4a88e17332503119434bb126232468e14542a24c42884512a4142e8572de4649aae629e49ca28de2f454a9a12258846c6f10e5a84690d0889050fa5c94512a0dc369191122363c92921a2942b4d524c3f89090d2a64746a92920a5d83383791a258a28b523a4a48a90120a4442b86d0d216a338a611a1e43e8bb23c2e48294610d24a4448a8a32d44498125249c9685a8ce234368a92c44e84987d264514588492ae4842592d0da4a43f88912a2142984c9463b9a608a0f21a4bd1261dc5689a9722642546f11d2340ee5ea1a23a4a4a08932222e49e88d0648c8568a521c8a8b113a34c5a8d53ac354cb)
(br 147
(k 8 22 0x898732c46a91d20a22c708a914607d1949593d15a2249f145145414c111a264304c9454948a117a0690c1244a2823b360de54845a2a828b109144411d251132744c88996a21c2da364e93b26650c528b530e5144443b90514c518a90bb2b42ec950ce15c254d50b52c44689934c4ac6a93523a1054ad1527a141415452722a42752113d11c46d4f0bb44c274ad16a5c844846982444829961160f62665147704611cbb1320de11c3b9922d4224bd0471cc22cb90369aac38378ae05d9314146f0c94845c895274172af962112a184e905176176a18470912c4d303d8ce18c2b85f11621c399962be3242d4658b110e0de649aa0f65e8570cb274399431fd03)
(br 163
(k 9 25 0x890b644c1b43f85b24c3d8be17a3b881a42404988eb0852e457c648d50f6234988b113a16c8091323c2249889d2020cc219930c62c43d85b21a44cab98732c40c5d8af8898773ac3464987740c5487590e54c3aca311c14a2447f0913243048d2422743892b0611228c8959131463ac38943214549561560ee758a916c5042425591911a61c948a7a1a4ec899571353ac5e8ee0fe9fae61623048ca2a17a324488a927613aa7a0a08e26a3b97217a4149f8499468a8a911a14cd597b1465583314a2444e8819724048993b1921132ec9d98b46c2d91e2060aea79963e80fa23d0329e5d8a30fe2c45093b07d24c4692914a404d302be64d132d64ecbb46c9f8a325a5ec828529350be4546a9d64f465a4a03e8fe56cc383fa02224498b117a2a4389430c915f11c338be11e988829a68185b10e2f253ccb27655c898eb264196818bd252544ab91527e3ac2c41fcb4a2a3ad130d55cc3ac63023a0618c3d8ad27632d1917234cb5)
(br 171
(k 8 22 0x10a3acbd8bb14a57c545411325148d2f2b991b4042ecb110d57c4c933222274a68c90ae913304988ad13e2344e911266908ee116a185d8eb03091a899111922743f89921c4a49e93f2663542ed351263244ea0a12f26a474888459922b4770775444e8eb2863544ca2a1d6304a29050ab4d45897208d4842c5150c161c5695f29e1bc4c89d1d6548a68c929e474828b132c32c8a96a38425a4849a8e11dc948890fe4742ed1b0ce2026a88d13229446d051262d4d3)
(br 179
(k 9 36 0x1030a945440cd51032c4318731a61762f86f13e2340b11848a91e4a89914624451423cbb2f423ceb0bb274508ad0439aa4a48e9152221bc4f89911a3ac5e8c916234c8997208912a27c4386f28244c948eb1723398209d40c2f8eb15c45858a4a4cc9e87110a2b47b14228c9d84e86d2643c89115653413e8c9824d49c92914a3540e25044288740c8c90526230443498a2a0e29784fa762369a81d90d4cc40ca52525d89991b29a40c4392914a22c544698e2265011331729591d03e9624d44553b2722649288523a34c8d0c12f44d45e8d51322e43550322a5b48c8d33ac5445891b1d65a44a935232225110bb0d52d2388eb11a8988c88ca624944697b2562328292913a11a8091127644c9a9923847710513140c2ad4f32c1843284ca565344e86f0bb21c5e83392a0ce4494f0fa23664843a060611d644c8186f19cc108f2b416c3b0d31d62b88b24c0932262443c87117c3e88991221ca689d19c6597315a40cb5)
(k 9 35 0x5149d97b29e21a9c91d3165acb9886a5a2b4454d514a4d48c85d982324282afae6a08fe5344689122abb8a7b4e2bec196b20a4f45689ea324d4a98afb2e25a6982c4d34c41b4198912d65649795f1312acc105148695953cbfba65aca09314cd031dc1243f84728a658a29775bc9480fe234978a92b650d0322a40450987276bb93326a4a4888d32de32d2113522a4b453cd50a64a4609312564849e97315a4ec8e9052229f822a5cc9086327621c7714a5ec9288b132234708a92325acad8930ae5bc588cb27ebb91e1762565cc4844ca1a0eea28ad29e28a9983b88e10a2f94d27a08d13a28c909452862a5032224f52510d475771261a640c649430be24d051825c8bd1032d420a47515132494649410de2e44e94f2f62ec304cb44c4ec304a189d15a294ac92b1324945a90e3545e8331a656c3795f26217ceb055840d4f13a3549885da02a08992561829996b27a262a98a2a0a08d57d3b10d22a1326a82acbb50427505242234d307b34621c4692b2424f5111dc4148193326217c8a8a5132444498671aa32469a322d41dc5e9d62a51b))))))
(br 117
(k 9 34 0x3b82b511574979412ca2a42a5451aa2ba988b39350a9365250d526a438be95f4f4485771729a8a50aa1fc439431525649d92f28e5146a929262a885e9214e42829a888aba4e4a28cb1524c55713f4b43645d8cb47417a9e92529c1164444d53d2f51b12d2225883f9435242542f53510a4752b09f17a29c4a8931aa4e4a29252d4484a893515229c3b9471112ac4ad590b1524b292f1264746aa2a27e474c10498fa4d46588d093214b291511607d51c4b9622945a89593a1165080c695aba4d44e92a0fa5d8469124942f43f97711351c4e8a153c1470de5e8a65388f15111e244348991062344b8a724a5745091513a224770b12e50d12916227c4d4a524243451c1bc3b8834d44989730a564b28a50b1a6a458ad12129c4348507d4bcbd0a7474214b2a820c617a3896a23c51c2346f32c1ec4552b08b4d4594b114a2544d4a316a2ac994041968686f07f4d4a39210f62ac6a89314a254d302c6a7a6a21cbb8b125e8089aad661426aa394e2baa089aa2a1966944e8a54ac1528092b51410695a5207d14e4bc8aaba2a49f8d50ba4a45293546c44c9a85b13a21cac97f2524546aa5a2d44493d24a628868a922a2b43b9671262946085750d2c46996b1aa31490a320b112a2824688912e6583d9322ac1bc6a8ab1125486a93e24c3b8494d53140ab494418974bc869211325285894e2826088b10d1aa294b51720b520c22c4a9262945d8a398a1fc53c571472c6538a914714120c458b52ba2acaf897286a297a46432eb18a73a228e24caf9852324945da4223c264cb0712d4448450a514e628770bb21c29cc14d503)
(br 105
(br 129
(br 163
(k 8 25 0x4693120a2c4298831320f22d4479631b49f8951065e4318470ce1bc52996335450992a69386a8b10f656c404ab126274a98b508ea787707707b156294498cd1f4418b53142c44c84ca0a504b909916a49c2948f19a40462a36c191a9593125a5648a94116a214508970c258c3d95311218c58c990775e4528b10da12ead98623624249c6190120a2a579262564b194d07f11b2949d29c1628285d25a56c8a8c31964844845c8850962444e94f1622c6938a935430c8284e163484988cd112285350a294f0ce11c939aa2ac4491b2b63783e94a50c2749a94e24cbb)
(k 9 29 0x7712f56453c12e2e986828830c232c2846706aace92861a9a1861f49583729e2243f8c509732ca50449860c320a285591dc3386119625830c5089d565410770618973544485f0ce07720a54c8c9155f43549d10a56c658893141dd311060ce314a98c313a20ca559c4f8de18a1965291a03693a4b9321062649c92f1225044acbd92f26253ca0857cc34346a8992b62ad5913a32c529621764c5350bb20a2742748a9622a23088d2424d4b902288f59c4c87d24c21a1622746327a659210a530c56446c4518a58ca692106c4bc175590ac294659211bc4853510606312146c4e885294bb0992362b8b48b12dec3827498a5e0c6a99432b615c86963242468b914529e4994e122126434419624d4448ad1721b4b504848d2564b44ea9a504a986d13e1fc618b508e2649a99a14d14e30c4689929e2c5050ac976af830d7313e5da8a5a41194d1425249894311a26417c8d94a68441aa629a5e42b86114212cb489d0a7a9a528a71622658b2720d5564bc94d1062b45093127229c46899162a0862a561252ec9595d2e41aa489454d46681aa5dab29689a8cd4040baa096a05d8de69c2b8650e64944798b172be8cd1061a4448a716a14e224c39790e620c6188f16a52a4226a414b1892b1a37ea98a9ad2464224990954844846117729c494514a513e14e368a6a424e857442941132318950ba4d4b51a714f58c8f32d27))
(br 134
(k 8 21 0x2424cc33494ace3542a4b922a2342ecb10de338c307f26a0d288861a422344e8619622768a858977564770484c31dc8e8d528a4d417ca52b24541aa9093e2986692b2ae6582ae51477256ac8cd32e19c9989324a32d2d11916223c3e83b94519a5cc479760c3564909351521f4998cd11a444891594ac4d51d0a946c354b908324c4cc9092d2361bc5488d13a2244992b1963092e13e0ce6a84f8cb1225888f15630c5289a92a5a85a8b1042b0a23c3b28a53cc30a65ec37959126272454444b128a564379052253b0960c65d89094a12a658a9172274a7)
(br 92
(k 4 12 0x20c3e935414928772a24fc24cab1b249c9c921)
(br 140
(k 6 17 0x9586c92a2628a83e96224c8889997618647861a3629c99a562448d8b112b1f4a08c32ba29c4556328a6295116a4e496921)
(br 84
(k 8 24 0x53ca48a7112534cb11e5045045da6a2ac1bc95a3620a498a1062a365148aa4a093415330988b12e25257d28251c8d88f0772ac9988d13225d3f062afa8e93919a1052645589d23a26a9f94d12622a62849a664e48d88d9c228e668a396280895882a6a2449f8d923a2626284fa824942c51b1054ccd08cd54c1aa8293309d1f44789895624c5386c9322828e855a4a176a48a119a2c49cab211b1221c5051622ec9582c5055141b89719a4749c94a1014d52d08d1aa454979530cd29521)
(k 9 40 0x1050c34045880de61a0a2840614ad273542249923669c2ed211c226a6684e9623b8245052942d42390524c1764fc6294d0fe1ccd3a6a1744550525255c4e880a422c45289361c1b23785590511a334958ad4d4528b108e4b849c2fa4148aab23ba5624c384cd1214ec18c828ce4b44ad292b620a8e8404c093f22a4157d46c3c8bb14abb8564c32762946c91524256c2d8e10ce24c508a99353345a89d16241846d0522a9780bb30c508892b61a501484588908d912744452a564f42c455c9d54c4442698a242929632769099734e5dcc192f28664cb797b29e494c095b2a64ac339511322c46294110a3652919d28a3548087b15a2245885747727494a0a17624a3852125c14290889132668405351322c51d0971050a093a4444acd510a4f4928b5252276a298a1b25889701dd056eca793d0a658c9d8d92ec4051d099335271115ecad9574fc444929560732ee49d530770cd5a49d06e2ce2385592e26aa28708ab484498708991620de8294904e24c9091140416a2c44987b17c62854cb50fa30c9295b25e28c0b87b08e418ab5bc2c44c88899a338508ad13a4942b46f13224cd5454025cbb3553527e20c95a022243488d0d5314558cd1214a45a8d924a174588a523a9c8939972ee274558d52a6174909594b49f09384acd51422b4b297b2363b88527e4b4559151b22244e84699a27646c8aa9e2764c905404498b114a2ec5aa8e15a1b22d449880a7616ca99411c220a98880a524b42d5210bb25c978cd4d469d1d32e20ab98a512146c8f1050388950ba334488b12641ecd927c33861093a222029a84f9b21747d24a2d42344b8de12b41419aae22a365391354cc9684e9292029084e84ea0a52858a8e6582763b8ad096474479430a6619a3176564bd8991c224c5a8b114a32ca98a0a0a274a7))))))
(br 101
(br 114
(k 6 16 0xc92650d10d294b5862a6a26a969291292fa8993111321a28448a4a12e44c8914514a9e832852a2690823c5394f33655c3f9926bc9d86f0e627686a2a0a54648a8551b2224948b524a4c4831451224cc609312824551d)
(br 129
(k 9 32 0x572a44688531a28abc94d1815ec60830a422445a8588ada8a484bd91957c12a2b98a2d25658703f92ad78a290d18c5d86ad5f27461c8cac60472ac37a622324184883783e983192274418fe4354714761c53c49141232908aca6607d51c478da11a928ce28a0de339632244589f095047262c38b39352ac4489d0ab32659c4788b514514a193505151c8321c2324188911a58ca994f0ae2ec19c239452fe54cb18333543f88b0dc69c868a530e23ca70549561bc4483f8872644f84394a6684394729e242a28a71563544fa7a0929524c45a8912421e49fa8a1bc808a710e2546189f28653430c6909515246840448a8a13a9894a14e9a85588961c50cbb04ea8a64868c9d256232419250be1f4b69b72c62445096730e4d44686512a4f4d50b1912cb92e11e20a3183e88b30253ced9ab3162343c96b12a15c0a22143689118c3d89e8ae08e9682f0a507d2c4330a54845650104ead6a3880a6a4783363d84e324a797618126a22c7b4ac15c8914f11222cc48c315d2a65645289d1949f16b08e23c7f06a8928c60fa4f94d0cc6487f2c64ac6757c1452424b49c94929a5041ed9b26a224c584e75c61abe13a3387f28e6edaf14e12b3242c45321c20a1c8e60a2224429211921924845293a27c504a283928e314998670fa184464a38615f49a88d25a2d4908438aa324650894044153d18911a22c4f95f266958254a51162566489f08eb787f20c1524e81c8a39522b2809321a4468449865342784492a22c9a8ac93e2665d85d0999522549294a1325384ea7a12b354c925d27)
(k 9 32 0x28a2825a53528e4344344f8c104490d2eca90bb53c53c4b9aa20cb78ab45445495086a2a9988a90122649ca292913235464a5a1294052b22216212a26a86a5622244886a5a162898ab29a1a46a92914a504af96a29a13e2426191515251c439124c496844d3547424e8998926221d4f1152744b55d26652438434844a424b50121a2524344e893a6a8884694126625ca989d26a4c49c94d24218a27c9fa2249c528a39124a52b33422a2d46189714e4445289d23a86a3222211690a7a1132561cc539821865588f2d218cc597d0da5246a89d4142648cac65297128e5655310e4c4444992825f4908bb254c395f27e12b4449f13f24212a669592ae2b2268a5282222999512ac037aa63992a27c6312b1765c5450c31114ac909191b424e27d1128e5145388b2c49c92d135242414a2a5209219c438a72324e4969270c61943687328a8e84a4829571534549f95f0c151496931105294953522c44ea262421861863282914f264a68970ce56453a224c4488a10c21f4458b123c1944794f13a8084f84fa562564aa9226a2b251c4ccab14929453a0a20a53c95abe256448a2a6224e9288a892aa68988088d2929c89a9152b2534a9a5a2029f8b887d24a504308b12a62d6958a72928e841458a564e855a421274d42953924229c9289d27e2c57d0b14644149f2a4d9)))
(br 93
(br 114
(k 6 24 0x13950ca293b2a228a939492624f49694d0d21411c493a524d4434c113e192588a92be4946284791314e5e89aa3a27649c9aa4213b06f54c9087b11623cae93532515)
(br 129
(br 83
(k 8 25 0xbd21a464828691220de4e886b0e06d244c509d18a1c8378a20922e8c390517a4c49381f0d29a8314770a22849094a0f6548950648c30fa4883789250c229410d219c548ad17a2543d87f18c0a69385e8428a50fa248a093a5cd471215dc30d2f09d50c2750510d5642753125c5dc8b03fa365e91904e144249590ba294890aa3144898713a1dc46cc31522541fc6490d08a504c38690a51dc3387d1522f44a8c622c3b02489d0ba1ecc921c0d26185d33620ad39870c22844889d1162a44391e2821dcb9)
(br 59
(br 185
(k 8 28 0x2545c86a90d13a334a50b3a326486aa6a12ecb8a39a761c3257701bd4527e5ddbb2624649c95f27a4d5270c328e4952f0970d5464508ad11e2542547103ea0848aa24e4cb9872f6114369352324b4bb9273546088901aa3794d27e5dd4f08ab392711251c3e93a2548d8b911e62849cd519222c8689d11243818a489aa5483543e92e2e49f10d18a3248d8b95a425a368c9119454488c11525885449129a5046092f2c64545c96928a2ce314c332e51cbba0a1862c47f14526a26a90829458ace0c24e8c12d28c8094528765485144918211e6a98a0b10962a4af8d55dc4f8fe2420fa2a49a8c55144bc7f07f12c6709f95328e57cbd8961ed9718b61cab)
(k 9 29 0xbd851d7b0fa22ccd843ad6484ab0a916b3146f06f14da314128e2949086d12266d1b03894d68ca7a6618c0deb394f17258ca39452366bc0b93349c979530d51c321a5ac9f87b11e2e4c996303e4cd8712766cb38871162ac354404c50c94b48293326230ea79411776bc22ca90d521c5acae81bcd561d2706095658876dd85280a66a8470c62e4328a3a364049988b6ed2725c10a4fc4790d19a3549e91b32e27c2eb76376628fe14f04903e9aa9091b0fe5584716214c14c9720a65c4f88b33614d66d270d561c1bd3368ca9a320a79412026fd7b0d55ac51c8f1726dc4592520a27c51d3f26666c1bd27236d1827afe65c979534d45ec2ce484c2a32a293d20a0de939991674cc478929521fc414c526a3057b2c633414cc317775c4f8378c3096b58648b120a1ecb968c6ad2f04f54c8dabe055af646cbe91521aa886913e11e6a93d20a2b429e4b57b23627cc5105464a68929052d24844fad6097ab2414b297d1aa66cc389f02cbd96b65cb182ce46d5f46446597131414db97725c48453cc2aee464cd86303b57c2ceaf80f30c4f99711925d5312f12157c7f13310509d324528a115a2248d8971161946f0462820b84b15f2665dc534a502c18cb149c58caf97b17227cae96b2620de49c1709e2ac6694534e53d350908e26bc8c86d1221165486321d8b))
(k 8 26 0x3544f8330fe5dc5582984f25e24c308ce30c4589986a83549f49c531452fa0e43e8610de22ca089350c2b52f19225e9a88ca1a0a530c648ad17a4c40589307d1860f89151c224ab0bb92718c558462e49712713e53c5691905608c2a8449275dc6287b0fe0b82be1540e9251164ccbb87162c3494725e54c2e84725c6286359c1262754712a1fca29262448296f33662c5089d23654c5c97757c2993324a2940388b09114a938c325e1d8244528ae84727c4583189d46c56a4e0764984e8ce2848684f97228e558c309c224498d50f61bc5683548dabe4bc1382b2a60cc3d89114218ca3ace5dc238b918a2ce19c3b0fe1b85889324e19c55821d730964bc1b443a8e24c55867336156a08494ab2a42b636b0e24e9988c86d1564b9aa334076938c328e04b1a4970971ec2249e94f28a564b3a4a262c38238e224c588a90259525597a0484bd5cccb98717253c668ab0762c55f22c8f)))
(br 108
(k 9 34 0x55d1129e49c3389714e61c47a6a5343297325e564a29412545489091311e9096327e534be95911b254d78ee222cd9692665dc54ca292127e18ca187349c1124794e14ec3812523cac8a512a0cc1f57c484ab0de14d730ab19c49c9725e5e822c4d47733625c9897a9c8548952c411e938970c61fc508911165cc439670ca5f4a283ba728e89a9274b44845486f14e194a291d4541dc4b93e13e2ac568a70d25c9490a70772ba2c6238a712e1bc46c452f44d47303fa6a558bba7e28a2d94d14521c2f42394d27e5041dcab23a21c509521332a4a2962163236c2a92152524608690a21ec524b1454504938b14f454c5493e27a13eb9972828909111824fc50830d3528246d051052e4568b12929484854509397727e505452544e4bd09519c1c49706921c294a701dc690c29a85b12e3343c87d122284568a90a24844391e0a55151d0ab4448d8298ad12e30c4784d4a55142892152425c9f4042664a8c329e4743d859d5f179514558afa365e89ab4a26a9785e8de1c42d94d10e27c9c92d22a48519)
(k 9 32 0xcb854d731a4a38559921452f50d12a2b49e832a3224e29c4aad62e47084a88508ca1a29442a421aa44c790d5494255290972c40e245895304434b98fe1865149d9732ba5244d46d0c68284aabe21a8084589544470888a4e1826284347f26a4ec978630661bc4b95f12d384629311474641c52707f29c4b46490d40428a1a4c1226404a088f292829110ab12e24c478a9ace051384c31411bc97870ada14a9887d12a51c8c93b08c90a8687f18226a28e3fa2621a53838a029097a8d822cc904ba1a354968ad0a21a48888b20a5cc498b910d304558b11351162acaf992112939011c28d84398a27c9110d2742364a8b90a51274d4c291b28a19430c8909d2544452907f5cd2109f05693d44492a4221cc39452d25cc49c8d97d156594ac9292953f050d4d484a09114041455451b2864cc2422ea228680fe34a4247890a5a11e1422149391325e9089d236648449c21274048691110d4d51d33451470832a6a05349c338632321632823da1a5e83d85e5948084b0a51c4288979c21b4bc87f03e956194529620f6568631722844a8910a50a2628929aa274770c51824384d4a397a0e2868a396217a9396b2023844988723c4348294e8d91d0b65484f84449f0c34149989111613e4b95618727c27cab1cc18688a360ce5c88893a12e3d85689113a1a43790e20a1332262e8ee5482ac4385b0fe1c4288a913a3349523c9284f85f24c1a455a4215311cc91c2082a7e51cc118644cb1054ae65acc395107d4d41952107d5249689720a2424793327a464568c3354254348e10c922ca706d1260771b4c90b9266214d508b0e23548f0a11aa23c458aa28e5447f06d0ee334508631721f44f8950ba9a84ccd52a42d29a919172304a888b0f62a4a743515))))
(br 129
(k 9 32 0x1b423c1e52b32e1ccc28ad14a809190c52f4564a28792362343090125cbd05f1b4648a51464486301da8e4ac7b13e05f0de46c9f9632a612c8926245832e2645f25e0be3886f2241704492e13824251431a562f8fe1011164b84ba561b82389756c57da70c561c12e3148294f2b62bae612e0b1abea393114a8d8630e60ec3d8c50c51bccd97330e27cd38a615646c0e65a92e5888d90e09f25c8d88b11a18c3f83b29e2b46287b5dc25a8c93511a33412d0de9a8872ce11a5291228e5885746c0ed5907126a3245288d22c264514b15f418c8c8ca11614a8d8651fc0de234cb9874ac46d773142bec58dd8a6a984bc97236398a2812c9746c8f025cafa8e334bb9312028d8c52b21fcc39735ac2561bcc50fe4d42bea2a8e4fcb595332e2560ed4f3160ccc38872c625cd503148909a3788711e28a4b9312c654c7b03e838828921294a0905224850922541535dcb3821266a89630e21749789f11e1a4a693520a2944a88d31449462915334315871772842348aa0221c2249708293522458c8d304174608712fa1fc4b88aa8e142514c9092589563b83552b06aa566283312e494478b10a093510e524989392fa51c968ee0ee245011414645e8829623251b0378809aa4949081b1dc5a94f13e69ca98332de2257312b1fd270970e613526259c32527135694828bd1415444b8de14ab68572ee4bc4d52110e58c1cc3d86325a324cd85727a4041b46c6297330e0cca7)
(br 108
(k 9 29 0x4ac4c8c50fa1335a49c96d30e4b48c94507108a828bbb2e5cc4155f27e142be888a2658c770ab0e64644692e226478870ee25d5328e50ca295907749c28a58c46d2715353d350fa50d051451594d53311b25616c4d45f5bc53c8f2b628e4cc40545135564ab1620eea682229aa36a081354143b14acd8970fa50c5894d25e4c493a320c29061d85b1164c42f94f2324ac515474ec28a59c9595323651c609312d29a97d29a49ca0a9226a2b222a7226a96816946d274d4999152b250ca28b4ae6266a69492724c496a7e2865144ad114841561dcc596b27659c0954713f2221c59724e0c134ac28712b621ca29312424e496a369aa264a8a687124208898a2657d2ac4853b0ab62cad88b2024b49c8ab927073414b192127ea293e13b202484a18972e656d352225383787b2b60ee29d1b28a5741cc20c514c106f10627d510952c4a0a4e2362a293aae4fc49d634144ad871055cc969390b1abe5bcc387b2ba524ad88b29a4cc4452125a4e49f89dae6478a291b51c46d0113f2de5343996334a46c99880aba26688919133414ab08f09c91a44c829560e63195925a2569394525cbd093a225ccc892523a54c255052824b4dd93d055a265cd2123220a95890a9a1052556313552529)
(k 8 26 0x2323289aa0208d27c3e9560fe869471632c41422350d20249cc91c227682a6a12e5e9450d24fca49391054549887d25a51c1f45e88292e12eb783b14745496a1a28e4150104b13f51c8a9132c4708af84190d22c809928d8969194a446c5e836a1a5388d8872ce1c47095724e4642562b258a2a226938150a22ac378bd1c24a83f86f22c3849f11317a4645d14a5a826a3f844a521124348d09e202398a390a2769393d2324542344550d324434a71c2608612fa23c528d54845a45888f0be3851108f1c2628a28bba1a54c9f886a26077434535210da3884348946c1b4a188b12e318e1096a364748a9310c24845596714a2342a21929091215c9891d25250cc391525a5bc55a2618caba6a12921a3fa220b191b4d4a88994344790111a2367090e0b658c3195b27622ca18970ae4f83b88092d22a384952262224f98a23614510e8092a44c4052111b2024786308b12944c438491fc4449f49ccd))))))))
(br 83
(br 117
(br 129
(k 8 33 0xbd51c9a84712e4dc3e89115623c9194113a5d97f1460bb4d4a892510a2446289d4f40aa5e96a1024f85e95249c12e2091a1562944e94116a24454aca21c1765e9820c54f4b110b2c60aa529570e612a5d97913e4844387f0f24dc938971462144889d0451766c86d1528c826a6090b2ac529120b148ccd97b2862a49398909146448c8c96313a63cbb96924e66d5935e23243839123504c388c91211a3784693d27c4b84f46912221c47a6a65828e5290b13a6285710e27ca0855982284548ee16b2f42f4bb14a5685a8c526a2248c89511a22c4b88f1224984d4a39572ca54491956294a7890b4a63cbc9372162b4938a92b24c48689d1822c4b90d92641149a93d1022349089aa824644388913d49c2f4ad1352e4428a788910a254b28b924a548990952c44885e96a274db)
(k 9 35 0x13d0162ec5189917288a6a1149b97a14a5689a9b629242c4f92a1512ed310ab2141025d9aa17ab284844097a4d4a88792ae265452722229486da4a4b42169aa3a1768a82f53d32c2ba5e96210b1962b5112d41048d91d3049385d85d97a50c4193724e6284389f2a4484858db1322348d8b11aa4489186da7a1a44c8d508b29436c410ad2c4c88732725ec9498529e1aa4a8530d52a46589f13d3044491d34c0d329e3543a95f26e50c3f8852544f8a913a4450b1b22348e8c11322b49193319649c9693d272544589151b68c80f2064bd2a2304b18304774d54f2424dc4d48710623c2948910a17a5188592e2444e89a9721564985591a1256045283cb0a698990a2912588a795217a2ecb51962a25149c95726a59c3b87929e2ac594a512e46cae90b13a1764d4c10b134c9089925a8c82f442cbb624658811354649c95d27d0d09695d2f41fcbb0f208a0ee62a6a2441dd0d0952729b83f94218a4389d13217a588b18db1040772ec9aa9e4f8559822a2176a2a1623a5685e90b4840ce5289d132504468ad2422c46c91249c36c2ecbd2a44a4609a9386504568b130236c9090d11e6985d96a1522c42ecbd32d01))
(br 105
(br 114
(k 0 0 0x0)
(br 112
(k 6 18 0x4b8a526e30c304ad1112042b49513d2745c87d4844847710a4744948e8b520254856a5a2a69984cd1136c36d39)
(br 97
(br 129
(k 8 25 0x2b4204829b23168a83788f0be3145087f25411e5590a09956c378762324b8268359b208c4283b1dc1ac2823ab022549a98222a1b8489492a62845c857082318408f224a368448813649692712e494a884893e4e444937006454204c14d4494809420912050d0912e41bc190a115a2149c8c1114204412ec4dc3646b20a62c428ab21a5281bc9f0e60bac09470da0dc359370c60630d69a8ea1e45888d132158a0893a6e076a988d1455b4d286f16511497886a6a29ec589a9534c42c422a0a8d81bc9107d4d44bc1d90d294369411822323048117f51c30486b8e29a4bcb48772fa594a0a4a28a314988b11022844dcc10812e427aa28c11023690d0c12faa7ab2145414ad12520ac289a8c14050b0939ab18f62c858b98d64649ea6a0faa0846b0a26a928a3a2a26ab895b1350fa9889a94a26a2948a9191b215c9ea8a434174b90a546d21)
(k 9 32 0x2e62ac4a842d015144a442cd52046d3542e827cd52442b925282444770a12342383c8e61aaad89494a0810f21cca114625c30912122558888d54545ca42122176514ab87911e4dc94a429c80814a49f4d4c106aa423048aa360a24a428cd513b2441743f2a2444a996522a66c205432de5640892044f89a9aa2fa398558ea2ba46a4213e1f9652d2187485152a21aa8d94122280848a3a568888a112128a4bca197726e354ac9532765bc8e93922a4fa7a080976a29412861fc5189131656c5593b29aa7828c4ca162c431495135304ac9432a254c9393922a8c82293d29e60cb991b11b42c5c9154142ba2de4fa025d4b49411154c4ab89daa22e49292914a4744ed110bb53449c4b316222ad93d0d6182295210c110149c948b9162294ad93d5144851b2324e4d910a176156534929392a24c452941316909432b64dc9e91920a99855cb194f24e4cc3584128e1563ba6a968938c104f8808e690969121544ad24a4744851112728a5bd3d094a42475bd11b15f40515101594428d90814cc42c8ab222429c89a8ad4b459cab9272164ec9995b53c46d055242e44888d8812c42c5450816144053524227c6849a86d0892323789f0a61a494840a425449c91b22a2c4c110b172ac88ca2229e204589291a14b49a89d9214dc26a48a224746a55912113e12e1f93322230587284276524858852442551b2950d))
(br 92
(k 8 32 0x8b2163544986f236206206a093526626a8a86f08e206ac93b1824e4988991414146cb0218c938a3a361e4504db13928aa683c8db1563544ca6a24636cb1b461324e842a163b83790b56c4d46a976302a1a9e1271dc9ca3a28a9489893b24e9088d89da428883394a23c2d22ac48b022744694103aa6a122a884ca8a2c4ab84953513a6c86c90210510515093a0aa3a064ec40d3114128a90824d05276514939330de534a491530422c2c51b1b6484379331822d46d09d2429491d08e9b688890a729e88582091523a2342363b9aa20a6d8bb13aa788f2a44cc3044cc85090902548791b25454513a28a988b289d1b25454d0d558c5a95d0ea2944c8b11352422c5151212de50c5aa22182116908b549c2e68192722a274a19632a25749a8a529a4cd4f09da429485751118258c528d92525148588124eac899915474ad)
(br 82
(k 9 31 0x2ed7f28a2ed7f4644ca065c49d84857f4cc2d490a3621a49d4f29209f40c532721332ec9ab660a62d20d4429392d44708923249ca48472664ed5911a122224d50a28894344693924ab284bc9194723253c3c899514469351029e88c9530534953104793513a9093721a5944c94f1aa46cac88513d1312426141b9491044791b1124dc9797f0e649c9a8684b529a9296512120c8689940d0b0429392cabe91b2e6948484db2b40495fd2115a4c4469652925645593d2328881b613e858815149a951176818d515616510b4655d2e25a46c93a04890b0aaae96f1aa684c3971464a88ab1442ba10254c9140c238d51044d4a888d08a614938811b2354a4a364e49d933252444c510d06caea8c8c88d93426049d933314b88484bb4e4498a12524a80dc811162543f84e8a28b9a9a274bb2445454f1032b65249491b13a22c999b228a9884cc8918a46c4694f2ac534ad222828b890d2922069287511a2245fc8b14d49c9989526229a408d52524445689720a588888a2a1a8e85a52124a53c428d916a22c55840849c912621d4244790923648297125e1229a98a12214d25127614514892422845a8628359762b24d48297120450855a421165a8371044f54915128ab2a0605da7690a2213e8e845a6628a868248d921a588a79192664749493b4e4cb)
(k 8 39 0x1010a91021d44988d09a264608ee2023c85db0223c8685150d464285850c541425d3910d2c4888d908f10209f2165d95218a8c93b26646c27c3b9792b24ec8e985515012324946c8a11271743a93d2a212a82880a5a4e49991b4d43c88d8810ea214931812344d48e93b30a63c54d1b1034dc9e9272322d217462893aa282880af2284db03193e4d449d3b23615d2364ea0a4c8ac9352c65e44e94525a4e4a491d26646cc104e9763544c50521655842c6050318136c4151b2326296223626e1b6969192362749e90242c405030f224c468991625686d8d52d454c4ea2229e2c4a6a1a48808116715a98989404bc95130a604549471b6ae91b24a4b4508753549e9190ad4448190d12623460a420be2748d8db0de3545a91215227a404398589352644689d15624c9d91d26624e29ea29375244f5211121126a9112448a90521a65929))))))
(br 112
(k 2 1 0xc320545)
(br 109
(k 9 32 0x48a7a5451523a6287d28a2f4a08a126a27a2628da220e42388d90a122c288d95a23a3f89891b2a44484494317b2b42b54529a5045ed3106609157d3d0891f451537042a2a54854a4a4a41bd1d49c46c5587d0fe3144496a27aa7820a61d1b28e5ecaf94d2529391d29e2d519115484284a527214a2329b97729e2749087f2f656491943434bb25a1520a9a362724e89698a93973141122a7824a6a0fe0f8a988e48cbb0649272f24549088713a488ae1353148d0a9264324a108913e2449a9152b421c8f21a2f431e072569524e411cc527a3244889b8bb48449c9d1b343448d151390631924382454526250c9c8ad53c4f51511ab985493d20cb90910fe2744295616b4644790d24a1a45e9621225a890846c631210ee21cab0632e44852712561c2852305331449c9d11b13a8285c94f15148c4ea1a5d88311a5284e88f32d0305292120a4a48893523a4b464976264508ad0914544554311b4ec244d513a23453c14a5744c51b156505732ec5492d11b6148e8853142a4b117a32d01)
(br 101
(k 9 32 0xe614540ca50352865a430c5316a504589b223c448bd1828186311a20a8584c50322cafa9e44422d2110325c9d829e4c503272414889210e6528d525a5d827c24503116274438c12162f4588d5252449490912d48881f22a11c52a4e26a2d4459330ba88b2c619c58c7f28a9b9210a52eca793112e12f2a65c5372fa5149096516253c9892208d4dc9d0619b24c490956142484b50a548d032724b41566c8b52468a86ca7626e30d114f445430c8924e3045a90b2be4a8938a28ab25a4cc3389712a4ec628b104fa062548292325aa78969764a448493a222be459b210330d0b1032d415625d35162324909231163045d8d513a8a88297ac289388d24254849c549b24145e90b2723051d11523a7290d027c588c94c43985f066514b794d08d1bc3145d9452b224e489331351225a88d13216a7294a504127294c193d1625e5372865bc14a9ba8a2344c90e0939352b6488b5266504a19794dc20469092266a296f0be10e3789711c1ca2d4a51523041fc9f2821b4314990b51cc9d0a294aa78204a2922918608ae10536460956818729034343653b06489d25e4ec5892241491a2a0c50a541449db110a4e4589b214d314911372f42452d12d28a9093b2861b2204ac9511032f4a1a662063f8ab90345440d0b1aa4a48698644519)
(br 93
(br 97
(br 129
(k 9 23 0x14a13e6291b1753045690111b48481159544242408791d421d2d085156b29150a4aca5350d05523c4944ccb888ca629b97908a48410aa8a821511fd2f0790204c512a5d4908f247941156a68628aa242508558c208e2ad0b0a09b28084486129e8684cd190da5d44646b304bd12710d42cb909b8ab3148594120223290862b0a266a888c9820de3c8628938c546c6d08ca5a18a8a9390c52543146d14a284204c12a20fd7314f2e45248c92d0da8699228a28415a24e5091e2ad5126218c8a84898a0892144387214546cc903b266608a284fa4e324b908ca8a86a0a24a4842450b2624b46091b2b62ae2f5450aba3627c5084714ca988f0772e4414ad17318c4a9052246491b0ee4c4528b913e3040eeb9a160ea41452a7a524569654dc11cba94717a324529391050746084148946c404770772e4a48ad25a9389794f4cc11eb98ab1274f48292d23651cc298a09b9925f4cd9412d64145c8bd14a4e455b525249998522a8689886295623c5c8ad10b53c159284b594912a2e4b68da25e53cd996f2d64dd8b2ea4cd0d10149d8703b26227ca78ba8ea51c4847d30a4cc4b95946535)
(k 9 32 0x14a868552e24044b959089304bd0d923c5458f0fe5245686329a21c5c8c9262828a12863145744950d0c68583692210d0c6858d92044652d10d4e428a868c510549c509312b25349694915a4a48e98510529a50c8e90d2162b49b9450da1e448a025cc950649aa28515058d2754c8d89715613ca187f21a454a4a2222a22a0c64549d942564a29192022550d096a1a6a88c94a474628b90f2504988be90153c4346111b1026c8828369054349b8691b26082ad0111e1d44087d23a494a09311425143c91921a5e88088125ab98b981b2a79028080b1016a52708d839aa6224951151dc465372a2435110c530a6a50b0af8ab454b390b2a24b4ad1332169ea6a12723c4087f1aa4a44549e91926e5c43f9294444285c98218a558405275143652d1275bc3653903ba02454b18ab0822146095b2864e49ba924348593e02ac8946cb984b8c650c4f8608814f446d3b42c50c3f9b20ee6a831a665bc544858d549c96849d351355143694312242c948a2982236648411aa808a986311b404ad0b9a221fc6a8c9266304b4a2a0c64546147f4342e68a83f8e64e49e84725a988af96313e5cca190d11b104ab92d2664546c92746521))
(br 92
(k 7 24 0x1312a24cc5589e8b529e514a88c93144d53929a206a088194a18a4145a93b27249cad943262a4824a6290e5c493a7a5050315253c9d96309f2c64ec9994f302304a8b525349c9313644d4828819564ec28664a9e4e4415312a21563a92745451464a161528e929077444294888a19929084c4c92824a428c63394324858ab434294ad17320a10d1dc8288f2a4d5)
(k 9 36 0x6d0791041ed0524211c4789f2924545697516a314187484c51a5271bc9c85d2ee1fc4bc9724611d031314dc224a3127524625651353044793b11502049d0fe81a0a48ca79450f22d45089a88e4ec3185d2724b49093e0814d4d903788740ca494f0825944498527a4ed1b24409512566cae8939454144392211c508ad12e05f08e25c4594f10e48982214a088f40c5a92130a19ca1a16119244464c107f22447818d03314828d922a3e88194129a4d4c285315a23c6c84898a808939211cc26e6091b4a44544848a89f244829aa24245446503292364ab09d049c950ee9a8c513e4f44e8b52448c8ad2b2888bd04442f4812a225d5307250c3f88703497a9b8ab25e6c89aa8a32424eaf8ab4849485e89101f2145aa162ca36488891252324a186ca6aa485e84aa222ac9490b28a629391532424d45590b10a5944cc938ab18a5dcb290b16a215452528089d12f05518a1222895603a4e84512a082b88938622a28082acc506e25c439270aa9a88c94d2ba51c649712b24d5390d9059244491311390b24e9351b22ac44a4a2d449cbe91b34a644b493728e46446da10bd5d49aa4208553cc29430c649c9b8ad18aa48be90526a508a784954d1634648d971514145312160c442891a0a4840f29092306253cbd0852b40de46cd926a4148591221c8140c3643c83b0c642c249512622840de4e9222023988516a13a9c8a6a424a49d8bd12744461d5f08e4f8d529409d4149f292314859af22a1bc49c9089f04940c911274042747d0f62f4a90549b2284998ad0a93045289686926a5e85ea224642a5052523549c90b12a8e85291523a5349487317a7282765e89d1032444089f1aa50c909a12b2474a52162a4968e522a3050d)))
(k 9 34 0x11e2d63793708d96711ec395735e5bcd596b2a264da316b5646c4514ac87d064a6ea8915464b781ed592255b18761456c331671ad262ad88f2d64b88588d83b4dc3d8331dc1456145684135e4c415a164549c92d11a1023583b18ac584d53735e9e82323188d18a1544488156d7304b5872ae5ac47885122ad90b53c342414648d69372865149896f0fa9a8b91e40aa9aa2a0f24552d2924741634d4b694124e81a4229a4d5010854341460aa0768c8b11cc41a3612c4dc6b05ea32558b91350ab464810c5a064b82a89729e1b4b788ca064750d11b29e58c20d1920228c9b91d1034350b286b584148088d86f07642cb9a062e48e93b1e4518ab21a2782543aa824549c9452e2594ac8ab2a220c4148691528a2a95f2764045894d098883414a294d2ca2150b23a50ca4b022e64b48c905102435293042823c95b514a694f2b249c8e90520245446c632c6206c582b09e206859872be70cb98d511e4a488946146b589109620c48421681a6e23c258d50c14558f1212ac7f06f15620ca19393164a48095b23a2e4a288506f2b649c1fc4f42c42d0d1034541d93b27c24e448379574649b9310d65ccae95928608511223c51a22514608a98321191cd372ae20a3369ba3613746d630a3524bd1851469088d86b1fc96939060a76112518772368084287f1224e4909561021cc8c93e1874d4ab87f11928c8da2a1051828c90125c151464468892de5584283e1b42ac514be93711a0d6288861563b855a321560f87d0ab5bc298fe18a238630ab175464ac8c50ab544318370ab1cc368aa0ab4d5871461e426aac94130a1cc1bc61c471ec61c8909b89110a5cc6299b464298762e55b16f28e5dcb590106f6149789ea8254c588a0a0a10561d4f1568d82f4224554d45650530260853c5f45bd356ec518764c44dc1b1350ac3e88d957272574a49312ce58da30d635ea3901242534ac83312e5cd2740cd9)))))))
(br 163
(k 0 0 0x0)
(br 105
(br 92
(k 0 0 0x0)
(br 79
(br 112
(k 7 40 0x2625cc199762a5270e65dcb798326e53cb195b2f65c49793b282564498852923544c895142594485252a64b49a852a2236c9589390b1b625449893a425a89390126a444528972b428a9498213549cbd8db12e8e8ac9621aa51539)
(br 101
(k 8 26 0x8198a2c49488f2224ec8a8b3a424948898a2224448b2948f0bb1f44a88d14214a274b10a9222408588ae94a494670a28fab785bd2b0e22844a88327a4642c45d91623892840aa68e89092520a6a92949c31449d192764444490d1629b8818489624c89b8a7a625582aca950429e22490a02454468a524a14a8890d1572ac4dc993342946a90d25a45455cc5222234668de24a2ac588ae1413343353d111294bb9191322a49592e252202459190ae4348e93724e4545890530416253c948851aa2548ca560ce8692126a4c49e92512e1bceb)
(br 47
(k 9 34 0x2742946519a1dc8a90115d444575050cd4f49483b90d3546c8710a5093a0aa7849453232938d5244968e523c428cd0378ca8091522224a3b85909294a204710cd0d520a9387110a1766c92d22a394469111f4c50929b2444948cd0175251aa5e4bb8cd11655c910d92049b97644827636c9149c6c91521a394b10a5048a064fc7293925a40436915242434bb0829226d8a788a074179790ca2246692a19a224830529111625d9290ae3542050d127364449151065086749a8950de939464ac49c3393709d444968c286710a4a4968d224e8c8529061aa8089518a25a588399b2454b503e895204448c5121444468a3256a084548101bd4118a409111aa5d8750ae2d4829192562246c8b12ac42c2ed3f2ae5ec9d9252225dc2b8ab26e4644b4db1274549c8e521a4ad1d015d62c6c8931f46a8b127a5d9251225dc770cd2242248b04a976529191461cc4192b25c53c49ca3101121204cd22a474334a121a2ac284731622d44198212b2421169497b16a4b42751115d2948e83a956454cd1b61ec9d8b12b409521a409754849896524a1824dcaf9312a650c9d94f2565bc5693f4d425c8d08d4e45a8cb9b2314112908972725bcbc8d925653ca090d4042ecd512d47458c9fab2135435191370770a61562ec9705607914560d5742ccb85d9aa53c2796f62c54c45aee08c2ac4ba562a63789588e1822ba062ee12e3555928a8284b90b23228c5a85b07650c42d2b2724ec9484ba1a4748294a07715623c5a9768889586092b25c9d85b26a8a98608b304eb)
(br 117
(k 4 9 0x1672648e93521a1f4928a511e444cd)
(br 71
(k 9 43 0x13a13a14a2ba8884a8ba5249149c498a7903364445290f24548096a14a5ccbd95b14224c9492d232454869aa1aa82892a62224468811451a42551d017511262574a79762044845a8834a48e88d334484db0989374746a88291219c2b89313a394468a52a41a44490336a404ae8590a24f48c90b0e2414988d91023544685d90511a15c498892a44ea8219a4c81252621c4a508a2749e9810da2150b2a22042a44e9690ba1b44288122c2a48e8911f49c929232938a699a216a097b2b624a42c8e93b2829b97725a19a47501222454728db04594f1bb40d272ee4dc20a93a16334969190ce2ee8e915252444335412ec1cc3883b93b25a4895b23222c6d932132334889150ba4a46c96a628144c51b21c42951d0ae36c3c8811112443b94614f3349b96f0ce5580ea6689d0325748b13266c0d91513756c9897b05a1dc3491d2324146d87b29e2ac8595a2162c654c138812721bca094d10a474a290b0f25fc45b7618ab39492be53c315530e608cd5858c532be28a379532323545a86e93888a1a0e603840db762cbb02e18c42c5710604310b09d274ec0ae4f4b530ec989a89e10120a564a494f27a5daee2061630ccb99769f81d82991127e5dab611149c2552125a56c379462ce42c20242c8891520a215271150461bb760ba6c88d039a6a14c8a97725a214c509b90b0dcbb93962c1aa5da7e0910ec8585da429d8991dc0dc24e3aa165688589e840c270ca1c4988a127a2b44492142d271465dc22448a220ea86890ab64e4668852943369f8225032324148692100e4542786f22259c572acc3)
(br 157
(k 8 26 0x59d0b2522d42d42d5291b2315010c508e364a31b693866a221ca4849d232414588549211462026295d0c3244a792520a02458b2056720a4fcbb0bb2423991917115a889391ca28a3351512b0ad504518a90825c44a9050cd3143e91911a53c9d0912225888a927304770bb0ad0762ec908a12322149b9865ec5492516a6a8a086192523a9393f2ec9c8db1dc609770cd454204672464dc30d1108e53c445190c54142d4238762c4690c110a242186809113343d88b29e4941dc7d1775ec2a4911b20ee588489762d45303052126e3b91d15213cb78671162c45a94f1ca8683556729e504608c326e4a4588e51b2988575271b211c408c50b9a1654c3a98628a928a92ee4c48e919145414589391aa434a5)
(br 59
(k 9 31 0x204a90ea15214949c8595326a1354f1269584e54f23a414bb1271d42ed372224888d12d2749498a13a53c6904e98a44888af2152a083a92a1023949090322a444349292ba50883127202474c19391265ec8191514204aa424449a97618c2b91d2522841bd0d504b1888929494204730729032424549291121a0dc4a8de2d82985d8a08fa64cc1963222284a983f2042ec67574468831324accd0cd28c454908810c523a23a8a9232224844b8fa2ce378212525584844c87f002858311425ec969772c61cc8e9152564444995a08915666886a3a6085596727e58c6a8c524e4dcab993055c3b28cb193f54c3058b356464455050c54444d4889421462d82da0613f2ad0b1630c549c54dab26e56466ae658c1d4c121a524e99193169a88539620a3045087325220a8098b1154e48e89ba1a1aa908245032423048684ba2a58caf881921354816ec4849b87d0ba24240c811224148e95942c4153f0d504882a3548e90252462881a0a0b84090522a42c3291d1aa0d54d40b8a9a06628de1bb4dc9486d1563643f97727e55c42a225d883051a162ac3f8851324748c9052224546a92d2b458c40d7717d28a3349c8d50f25045192d23a4a48091155c2ad670ab2844d5371056ac1b85b24e64c330508a33649a93925a45442ccd10a43493855a7e244368430fe2b42ac40d3f15a2d82d9061e58330c44415340c9aa4e0ec338e50ea444c521a3023949693922a0ed1d11211420495282242348a114624e608991064a4568ab1ec1f485853222454a0849c911b25ec969151069f8730939112452b252434728451822acb107d03a8fa818a7a0a44492915282434948ab15a264db)
(k 8 23 0x4230d570b52024149887d1053142a51d10d3044b8a98970ca464868a52226191663d3529a50413a93a224a49c839a2a0ba8c8a90b540c609051aa4341424592e1868e88889d1522d46a90d2952b01d52718a1fc4989f9214a44fc90911274cd1b206ca4e9487f18a05cad84f2be4bc9f9861123144588514610c4b8ae95204e5a86195a5284ba1a08149caba0685812e668b523abb90b5ec06549c4094a5047b04c4568472952736c10b2d4568e508e4148e94a204988d521a2642b897182504b1))))))))
(k 0 0 0x0)))
(br 86
(k 8 36 0x28c7f216115256464b52164842191349c2b21321fc518794d48c9290be384b522220c4090e2164dc3a8ab27e2e455d151dc454891212524fc558e115742cd087725242d3527a594a68ab23a16c70ad604ab191925a2a62029b8b911520a1e45d1022250313f5641dc9b9270471ac3f881226519821274044548583f9460e4c12ee1c29b88087f4ac448ae0e13042b9152324748288294a2d48890a0ea28d6708125a22626a4083590b28d211324748894314545421c6311e106b3888865040a524742052142c969492064048a841a560caa988f49c5144848123a27e1c86325a44c48515098ab29a8ae6682e53f2ba53ca28a525a49c5a8e136c4e85c890a2653c478a316a384a91410b5334eb10324c7293e0e136cb12361166c88192e1825d86188586195646c2a9453041cc6922241430d130c353c8e8a517214c478931b22a43089912e2ec708db2f4998c9)
(br 158
(br 63
(k 7 28 0x559112422d48593925a156818e511128c588176819111622d4d917a20c948652943653113a3ac2d4529b6061922448bd0e62745a88335427e5d9192821bc4c9290ce1ec4591113a2ac968db1823945a98a18643824e5d93740c40cc3106474888609d62f4859964f94d3021cc988cb1424f9410bb4a4558751772349989925a06530ca315131449c9709b99688885a3a1568a8a793a3ac2ac5d98232420cb5334478e1)
(br 94
(k 6 25 0x90a8a22c35a4e5d9310d924228d5716a284224c12560ae55a06182194529312b24b8414d92e41ad1d0b94445bca29062a6968a6a721b23b98639422ceb0909862d47599646c708db)
(br 149
(k 6 30 0x1869a9725f49196518a818e129a2944990b19a24e8e93927c22a284af89327c5c93119a3255d0b9504a989d08b2c45a845a2222a6a92d2520b92ba28c818b513a4f8d5126454649111c29088a9b63ac8d933)
(br 144
(k 8 26 0xab0159272522e50b04744442c888e2196988eb28a24e8a845a3229442cb512516a6a976196468758721460a29388d5bd0312765cb38078a50a26053716354c3052922a21688860a7e2162e497060a1669c938892de454a9a865dc11d3b151146234d528a1aa515191354c49698612e2ba3544e91909d535272ee4c44689319a4fc9d92913712e23450d3f4444a432d0342ca28eb18c3549897b14a50c658ab16a464b995327e5dc9d9451d66d85a9c24f8c9)
(k 9 33 0x1761862ae5bd112765a46aa2a334a085086931a8588aa4a1564c89d0bba2a5a85d882982a88228dd8de4546a95116a2ae559775ec176504d912e62c588a50e22344e83b93f42c42c831462645a91159c176414ab8832d65a5155243057110b0ab2164c4588d52ee49c8ea7e454eb1152525bc828b10c5252264338cd1622d44e88b3646a8389565c4a48a618618a888cd27659cb8aa61b209d42d271d654ccb0c34bc45475a8a3842ae61a324e496822cb10bb2722c6464b2a8a4d455d3110623ca5142145116b197201955d34211eb4a4e55cbb28a53c98a0a023a4e6594f14248c9a9312ae2346a88321c49d2d0bb172a085c8a11274644188d25a24e589820de24e4892d2623646094613f354b50b908b4dcab0b94544148c89d2623046586a96a42c5183911a2ac4192e264398232545372ae25c911024e42d57128228402e55149471102c584735614c5294124e2343596b2326c84091932c0de4d50505a1a415d6d0f253c938b90721449f96b102608608a116a3369aa2a2326a893aa228d5929e5d4ae9570d25145a4d90a21948c93910a2944148c9aa216b885092e14a1e45c88b1c4a086a90206b414c1157454bb0812b22b28a8c10d925d311534b4c304ca4a29442d810c61d428c8d0915946052d342304988234c355ccd0ab96a2625d9d6818454bb11516a514409411052ecc508e1764544e90e15149d4f11a045a4e2d42996d11a5345896b29e4643ba0660853d054c4b385cd5d5dc94848a5a4ec1725da2247449cbb9d632c709b628a09f13a668b94548c93316a294488992523ace5)))))
(br 79
(br 109
(k 8 24 0xb989f9829397621c4c8ca8a88a9121062b93744c305011c21768e8a5045a265c80fe92a262447088d1422945590d2ae3144c8ee22a5194f0629724c44686294a24e2e6294214711dca18938d60ee3f9762a43145094111e11c418ab614202629321bc2944c93712d354b50bb18a1dcab93711a298938b93043544c89394a2acb987f11a3148940c4052b1770fa2a41f4871162c440d270c12d49589a8c1282204af8b1434304b90b92344c9d62a62de29a93a6e5ecc388d29e504bb92910623c4c85888f26a11e5298a14a6a848a2a59c9d91d1030ce75a320eb2ee1728a8c511614cbb0ae59c9ba2201fc9892220c4ea4e818459152e440d4504898a4c8a79561761f53b0a2aba49c2ed852622251323a176528544a94950510309296220c9a8c52524148889949c348ab29e4ac2f9672764542b91d1c221ccb)
(br 117
(k 8 27 0x2f4499961fc589161ac478951220b132c4895224e378a78a936453cd50958fa438892e64643b8a314a49403b88a5289d49453c21c53cd91dc448b113a3e83baae282142379520fa8c9761351dcb392b2ae22c9399a22a2225d97219649c418871722ec32d570bb1dc5191312a6083595710e5cc8c8950873642f4d511e19c448771463345c9321132ec5e8cd18220c2b92b24e5a81f475ce19af2c65cc19a339510fe224ab1731121e4b192e2428983eb2e4ec771514644797622c2ec872d63045a85c93249d0b)
(br 101
(k 9 33 0xe10e13048291111a30c38425cc324a4489509f9114549d0c15248692b13222a5088697a132384a914a24e2248989398a25c44cab1215243153502ec81252295212624750b0a515695895a1a25688845a2a1524c84b497065294c30549161125d8c3304cd0c31111013053f26a22a1bcaf9760ce455130ae42c828bd53c2ec82a3213a0fe588c30c308925cab092a4e5d88f2524644848b05d9022ac91a5a12e2ad393641163645d9252224488591351444c6689324a2ed2d1214e45886197a574295052924353709b91632a4a1fc859392024b44783910224a82844a6a9384726248cbb25616210e5da9e17650826a6a80811eca797b262dda4e528a10911f41a8834948c92b24615ca913729e15c2385b10661c574d955c274970628329162d87d09111c4b8571251126a92b29e48c86ad612123c2ed452f4204419351424ac8ca8214a37824a5494f244991372ac2ac5e91a0914c44e98212e284614438408bd564a787d12a284ab256434479451aa10a53c990972943189398a1fcc308597657c1b88324611c2b92b152314608909250de55893a5a1d42ad150814342949088d4dc2ac9933503)
(br 93
(br 114
(k 5 16 0x26a4752510e18ca996b232274948b92822d426a8999a454868c1)
(br 129
(k 9 34 0x1251aa11e1bc1c84510a504388a50fa929522c4a78414d50c4294790b14045ac478970f29686aa320faae88c92d2d42a44793a11914a3e92a9388b0672f42f447a6228460882829a4a2745a9233144942483526214c5589d14219c1b84718253c1ac9118a3485a4372321fc1aca306288b0bd1fc60b765dc389ab0c62e629861d632321e44586b28a504bb88e2c6af90b17330e57c1bad62e69f8a349c0d6a980e102ab8171050359226a9490c12048708753c5289730c08f2041ba4e11ccd0319aa27408e4897130a404c5092a4e3289396a0a6a4e628ab11e14a6aa32112a083648c88749c6aa0a11660844895142314bd0970970712326145354ca4831ada13c9f9a32de2b223d0b1535ac4657f1375141184b9462321383e86a3164386b13711c21d77163314a798610d224558168ca2841a8a31372943588f1353143199a0d9294828bd19a5acd78c3246494bb8971192ad3117c2e629e2090e15253d2712e5c84048122a0912052504c4392047d0c6464239231520928c35cc81314b2854861893aba628932462850505cd3529a939493164b44b87d2eeb584d5532be48d4f07514a8689a88298620a1e4a524a214238a92463286c84099a55849d350d2514988cd0cea08254ab053314358970ea4e8565190e260821a3a8310ca316544c51569a8a9127274205570d21743c89387d13f03ea4e4ea4a30c3146521a528a092e13a60848893102214548a52f643449c9d22a4bca28c128248d051bc0a68869386725a224829153143c86b10a0fa102404912544d4871452a213a9088709d2244a8852722428090d29410a52a3214a1bca90c317349ca98232be5dc14c4753c30d41354244284a52c40ea1e535141414484a50ce12e358b1126274608d504dd5349c47040a4a1f4c507d125204589214c420ab993545411ca92e477)
(br 108
(k 9 31 0x4711e2988b2ea9aa2257c9184786e2acb384153cbb88aaae2f44b9370fe4842046b0c614126a25d2725e4c4a69510102a988f08f1029b8b990e938673143ca221863980ecb91622a6298a511c4fc6b0c562c444631111fc4fcab1354a44dca092f1825d49891526a295212460f2304bd1dc29e9f8a551422a8e89a922294a914526a2941dd275240dea793f15f25e2a41d45c8495445e8a48c2a529f89fa3a06f2045e96351451461aea24e23c928ce1cc55854494ae69b8ee24e29e5c8950fa4fc2556908e26ac395f17a2e69b8b51e4609431168589a89b8c312e1f51d1352f4918b54b42c615227e6289524293862a2240852aea202359511821e45e824a888bd23a4043c8a149c6691e22c9684fd4519a4b49289298a8a9122ba42d190b928a4ec8c9772ce19c5491d08f1410da0de30d351b35443c84ab0a0dec589f9412a2948c1135514770c314254c548870ce1fc4a9451822943e87922418a6197a1868c8a98e69388b0c3525050a512723d39)
(k 9 35 0x950ee2022164090d224c3075244988b90ca28a7084941a47712a51408a254772045047562c5a84494a0de0ee88890a52544198ab4d41dc4707d19414a20a024fc1049fa720690de174a28470ea3b86330a0ea5c881049224328da081444239390ea5345c82e44ea162946193108e1949c94d1dca29015d42541564d5112b2294618ee50c4483c8951fc1f46509094aa2901272af85c88912a194949014744fc49d112864a549044a6a544a19272a627ea489d4b41d44a48593b08116aca9250c6908a5292514b29752725648e83fa6a8699a0a29291822e45152513f30c7707710229823866274a495f49ca19772ae4e449c3b8fe0fe86a9e252564928a9a22254608b923a11ceb93935e21c5cd8719b42cbb9570cba4e494dd9432b622c5a8472269b8939122ac918968b924619c575371314a4a294130a2246095108e4e4398ab4d4c5101077061a22628349721e44495d08911625481142274a292d1114a41a501081195271294848691e41447430c2e57d112115112b222c91925111174b6939292574c511150c1c5a708e8ab5644b8a31425b4ae94920449c750fe2a496862a26172172204c5414315454fc49c05316c911132e4ab98a2a6448a994219c11ca92462ae5585c8f210e1869394533423ca78a298a24e4487f1562a4388de2222e61796a16a2043f8ab25c414b88a9a022d4a88a10eab3a6a0bea22ac93a0fe13a3187115290861a1a3845883393f1c265cbb8892c655c5483853f13f49c808b10f2274565631674e4aba2615286847a4211e2ae869492425c80dea787f44c4fca4951162929011c21c2574c51863b85a90d25c0de61a0a6a8668c30c34143996b13a48453cb91c2434589828a88586190d45519))))
(br 129
(k 9 32 0x57d730b654cb18390c66accd80709e4fc3f81b0460bcbb95712e3040a31dc3547f17228431031334488871193044689b88622cab05607f1dc2b2b988d17aa89354dcb19872ae5042e5211576144852b0ab11e80858d45464b79b253c484cd1574fc1dc871163050b0a8915242494868ee4fcb783bb0e1e49686caee13f25a23ca68a51dd310ab58c5dcab99a0eea984b92d18242cb185e0ac45ad61194dcb51531120975ac8d0d96046044f14a23cb784ba7e4b4138570f204b9822d4ab04e1dc7106e294469411022845e8b92422a266b165accb8c126253c204159562a2dd825d5758c2793f16f68d0b13727e1bcbb8c60ae25c1c446a56458518390da2040986311631621895866438458b508b2acc508aad62d8be01dcb95cc1e4a32ea4acb18cd27e2d445a16354158c12a69385585152b1dc868970d4a6e434c117a18c17c431422ae458d516a2e4479932a658c4704dc3faa21942b90d27e11c5acc110e8584796a354a992d14c2ac9687105618cd78a5256464af85591914a21c1e5450e20ac3f96f04710c19451972355571571565a85091611621628c2d939564478858f228a6693125a4fc318ae0e2278b58558892d6ab85ca561e4528632ee464478d561c4ac6a8a298728c5083891e4146c83c9720aea98968d51722d8a2a3217260a4e11630410c5cc772ba524a086d0ca4348c8c098226a435970b9a6a2845296a8583faee1129f81fc7708e55c9392133424e6c92d2ee334aba620eeb18cbaa69b8d60859465146696306e9b87f1b2614138870a631426e8595714216c6296a1194dcbd17230e9594f14a25d5b)
(k 9 27 0x22a13544c8e90520255851a52242868808e612e16c831511c24655913f1462f48b14205e8aeb592d29a42c2994f2564748c90528a63cac86549c4544547086d23a449020ea414b91010238630ea4595b1563045187f0410a21ac3c92d1721d46a8a11829f823a4238515093a22b188aa1a26a85860a3259c9b96a294085a524a9462425a8630772344c84594a2844785288d2c64dc4b9592860d62947f272284891211214fd2513747427e86a2a13f4b4c508aa7e1162944c97710655c7f1421e51111118a2d244a7e4ecb183b0895ccc292518a8587910b3044192d0a322c5089696a13f4a48e8c125a50c45a8a454a994908ea8a9588991e938484a325a1e4508531822d454d1526e23c5590d404cd1212520b612e8583b2a656d3f11e1ac9d84483b8d611e8a94630a504828e622a4589f9214ac1fd4f1214641dcaf8b92564643f84b96f28c8a890b4e30ec79592eea28a293f14660857d21404494aba6e0d61469589d92b5442984f2be222418958fe6ac2a253d6b4a44451d07f45424235ac63364a4a0937464544970733044ec238830fe25d050418fe4ad3f0a30ee4645b0c38c38d6518972de1729b83b14f28a5049b86f1cc9d83983997211c11ca34ac204218a616b1cc3f81592e608204a32241fc39ac60e61bc8f42d271374e454c4dca328a56c5594d4b4d9))))))
(k 8 30 0x49c668a790d242529410a52e6a189aa061162d4a0927464294a910d1fc4ac819453044a4a09b20ee588549721c5192a21843c9432d65a43688110a274a08b925a4846689126a1fc60933132284c90c92265188d0cb23a4648d88d1721dc5198a1970ca2c45495d13224d1328a28c48d8512146cb994f2765a4a4941145474958a2a322e4bd05887d12323c8c8c50b8a624e97629e6081bcbb1262d84095231a4b9211220fa5185da3a2344c87f24a8a8eb)))))))))
(br 147
(br 91
(br 128
(br 144
(k 9 25 0xa10c33345388f0e611e2d8cb04faaa0eb5bca10c11d65397f04fa92458478649866584f8c38c1142694c29632c248d6f26e5fd3b15509f304698598fe44c554cb0952ec3348f574226a28fa94894985624285750658c11dc348a1454554918650ea2aaa493b15a998575292d25545289d2ee4cca38a92be4acaf0a52d45545a8eb11e1a43e93d2662bcbd03c8409b2324c317a22c8a97515227a17a539d615cc12f642c2f8608d2194648609662a45eaae12930c2953728429c73064ace4dc858bb0ee22cba90e14e30c7d0bd14a324cb0a52d436452afe2525786597f4cc1d6658a726c18251caf1961d45288117a1022f4d944d3506911e4dca293b2d21f42ec3acbd0a917a538c114519a3053b067625610a70a734c6086555c13e53aa630e5bc5da921751125e8cb6bc20c2d89515a5245089726e36429cd30459763e8698de14eb784489b12e20c6c95727a524b187d11e32cbd182c7855ccd1a61e4b79872922845acc10fa948ab9491761421d6cc8f22b4668d32c61422948f27611e3089d91619a658508cc8ee6081fc5193e25c4589b16623c9530c4d429c658eb0fa302a2ad626ea495306ca6e2545696122a54c6997b2ce25c7588b1360fe6598630429ca493b61d5f061c67204458732ea34cbf8bd1829589b96711e2844d837a561826c8abaee2c29d9430cb1d63047f13d68432c418c11369a8aaa5299822d2908d30c4795e8e84f51d0b52fe1d69ba6a2ea648b7a2a0b54d48ea8a42c4d5472925553f)
(br 94
(k 8 29 0x1372aa294b495a304999352922a4a7a3a4f43ac9aa5a2242a48e9021d654c9710611d3aca49330c216c4193f2ce5189f8de4e44dcb50eb282205131c21f427a4589b9825445498d2624e4968c516a554a4a464acae9052222bc5d88f10b08f1fc53853c8f1a44fc5515d1143083f96a5f43329b96725616a89aa60d27588e8758fe9680c55d1064c44092d2ce5bca482a88320a8e9531363e8408450452ba398408d88d2a98388451662a45387d0a34b455039a6a5686707f26ebe89ba9226eb188e85a93647b0e2de2ecaf083304d9)
(br 89
(k 8 23 0x13f12b12d1a48107f1dcb3889b0622aa395d21617b07927c8144413e1dc8154c1875244f93f2053b196b78cb0ee63cb393f30651c9c92316715c8895d216948a2889a5a124aa8cb12b1fc2d92327a4549d16f27e256309491962f99a2645393502649f1e4518530d22b45484c92e13a4d84c8be1964385accd1861847f1820a14d4438572a6539b2116116b391513229c5483b9963844389b23c2feb993f1414dc1dd671522044a93127a26a315490cd2b44d91513f50c5ac65a264e4eb)
(br 149
(k 9 30 0x7f29e4a91115c22c5b196668a28d22849d86f27e6244ccc10c12c422aa491a13630cb598316a4f89914a3841023149d2920c62d9452662d54116f4dc4ec989371314450b09f4f42d53508b41411615a1a43589f1123289b03b94a2544b86111126c8104da9ea984093f1822345294608b27d3b334508409968e84f8e60c11944a8a528e2641c28a9352d44e95e0b0a8a27ca494f474d089511a21c4e9131422bc399891624d4474c113228a709052a410e548ab99a3045085f0cb5bc5a9111672de17c8309d89ea3840840a162749509687e2842f911132384619ab2a655c178d613a29266a660e11dc96840a3a30c3991112e378152589114543789f1861524c88d1c24d43094123a579a614202730c7f2ba0441e88596a0e6348398a625c609331a617c26e4f94f32a4b4b497728e50460485a0a186614969912d261c4094129e4cd1d5140c34d4aca163049693f28e57c6688aa225045786558442cb7861182295530b52224e8afa2626cd9)
(k 9 30 0x1731572824dc7598353cc488d2ea2e6aa8b9a8615e454b116120c364a528e48c6093316a137292a08cb2e64e4af8af14a4ec9492d42cd5869a6e356668751373140fa6585f25a5055310b254948c122a1d60d32ecb688922a55452952478b5953085a6e54c60a9e254a497b0ae1adbf066ae61acaf936152a1853ccd09f364518af2923acb397b18a304b98b5a864ed6f16720d1d13b0c5264b528e08f4743053730651c94a469f81b2a28830f2614468a12aa14c56a3a254608b116a538668953846484d94108734d05025ccb1765d462937146415411422bc32cd916a304504951622946495922a8984a51d11620c474cb20a2653d066826cd92763049f1a641450d154fcd08e132a5f4948c95743ac2921f51d03ba164fc8a86b0eb22a52496821cd953c8f10617642c8a996698658fe548758d211e32ca10cb2bc514e114f1d6528514e12b4454c30e109542c6596a4f42ec7593623a60808742d452a446a0a0991c2548af2fa4dc5689b1163144686925230d1309b0e61c42986b0fe20c4588912e28cbf8bb26e28442ca515a14253c53ca28890d619c2487f11628cbaa162e64d88319625c29ceb0bfa16b398622a4a83f8b511642c5198a0e6548a98eb26e6082d4d31f44b5131c223a44caf27c2ecc94d42d44fc57420452a7e366479b227ea48a309aa6e3f829aa61869889f89d9866983348125426e9693a17642d130cb2bc55d2927d11)))))
(br 130
(k 9 34 0x1964cc6188727a4ec458953022e41ac812b2959412ae1e43a9612a24a455ca711e10b4549e9252825bcbb27217255cdb08701628a9526988927253c9295128227caf16f17c379230549962e50b0d644c4d8a711e1fcbd93a1a64d42752b28e53d11088a5628e9d8c918a282858a3ae64a4a89392f61fc4d91329e9f82bc4f93f2761acd311520c51d112e630c9495112b4e4628c92265185394202b8c326a26d4545450c9585f2beab84f8af2e44e881099a5648c4d8db53c4ad3b2820ee53973304284b326e2f430e514ae94126e2fe2fe9da1631aa785c95e4f860cb923a5a427ca789b2c220d0b2d64e4888b0a82216899254fc2ec958ca5e427c928a510e2bc2f9232d64eca189b106a882e48a8a114a95a8e0c130e34ca093f35e358872f659c418af0aea7e2241f45c95254460a8a09f4ad4313753c4ac698c117c1374ac9f1b45dade0a92ec4b8af27626c2991323c2825d8b92fa06d264cb34245453c958509110a5545370b95049189915d5b48a82ea8a4f8508bb18430cc10c14f53512b0af5149ba6614a15127d2527a53815e4f45193e1dc62a56232368a111a18a4085c8de3041962f9a61968988726623c5389b274182408570ca3324c89b1060ba284494379021d4970971b41bca9021c50a9e494a88de2648c83798a5184ac8128a3f89294e09f196529132725146094114e25c5c93a26a1fc5c91e598ae94113e2de27ca0945172858ccaf614e598671874ec294bb09f4ac4ad1908f1548e8a29362ba4acb09112bc07d1953707d2045c9450b948c5153d0a31768581f54122628e4d94322230a7e1455049991d08a1bc3c88d2de27c9b9825e8858608b927a50cb317652c4dc4ec4b9665ecc28bb1365149e85991e454c310b5544dccb09744c23a9b94f282514418fa2865786115129c999194a4d9)
(br 136
(br 108
(k 9 35 0x899465b4a089726e27e928a095d2742e59d17f55457c758c31fc44c8f0cd0d22949b052a6e5389589b4544fc53a8613542c9a90b22ab195f1bf5fc918a53464ecc5833ae6332b381ad35112494579675bccb1355ecc2892aba2e4568989362d432c4d53754c4a483065ade4c49191d2b254c5ca860cb4fc6195d2a6d58a1b6646464c0c31cca786f27e3b85b42c42c531731acaf89f8a8a6a464bb93b28655caf95d1122b42e45f2ce53c29ade07d1465c90607330c4dcc513a1d42985f6acaa89b96a1728a8a888aac2a58a7862adea98ae9154c44d8658890832e4af4ac3145c8cd1064644d8cb0d62747591e1a62d452c7f1d65381dca5066a6e56496875216504b087f0fa6589b2a24544b86d16a14a9483491e2c46655d3662bc25d3104d902a18732325d8618a8a4a23c5d89294e26c4496d23a38a575150cb0da5b48e88322a3f88a91a13ace84ea6e1723a84ac7f0a529d550d32b41d43989d14a144b509d09d5bc3a8b55041966185294e2e456a6a9093e0a609f1865290220c4fc870c21d61d625c1792b10661c9b9864c8aa83292e4dc8f07713e25c5c88f1324e80c4c30da5881a4eb29c1bc4e8a70b120c1723792d27e4a48a8b136629c8113251896a32146274478519326284d49f94a29c294eb13f3144389724632c4949d23226e958611fc569662de04fa968c86126257d530aa12d232a990230e9f84084d91e61c0fa478892da4c4528634649097623ad9892afa19c2945849b2fa474270a51fc14aa796724257c9f89f0c64ec5e4bb2de1ac5a94112d23a3e8b30a529c4ad1911d4cc0ee398b30da4b5254dc2269f9d61330de4d4a589727e4ec9884328651c4651354caf03787a1f41f49729e2b4478929362349a8a72e4bd)
(br 94
(k 5 15 0x14942ceb0eb28c28d1d26e1d64b9252ba4b44791915e224628bb)
(k 9 32 0x53c3153509f32c5395524a21c0ea1ccb691d12aa1a420c54d4588794c432d8b12159c31490a5604a99652caf8974ac2d52111a4c49d14f26a4845898b0aa4082a6658c395e52c3795f13e5a84cc6b31432c830ee16a9284385313220c6287f13e1dc7311a2b49888123a6d86296728c26c50d213245c81465c8a54fc18623d1527c5395728e4cc22a2ed5f25221c9f89b98622a42d4909497f1a4a713723c2944dc9f17292829c6950d2105d8b130d2d05893e4cc8594722a4b4485250a74d4d49850da2b44384fa5632cb50989964acaf12b12b2e48e93124a2ec999b32be1dc9b89f0892bcdb34c5980fe89976362102bd9571294c50b1060fa47894b22454b484dd0b32c9d86b1372d432d6f15712928cac94114a6ac5a9372520eaa6a1655c5a86528216a96a262a65856915a26ec689b09fa525a496a622ea4e840a4a1294dd6f11e16a0cb11e9a8b530a20c4d95d2264c8bb14a19551129136a184d53128613a6590b45426c519132e49f169102a38a78a19292f22e4b794d0a5574b4853d3514a54caeaa22a29b93e22ac1865a8ea483582749a8458a3314348950ea4f8a8aae8589f95d0815bd4f02fa9ec195f15e092a169b89708126e6586304faa25749692544c2f8831fc53462a8e2c22e4a789d13618c65a2a2165aa5614a2542185709a18c2164a83593a3f85f1062bc948bb0de48c5c88f4cc42c14a5ed9527442cb91061768a9352a21024cc95892a166149a9152a26585d91523c2bab08ad28659d29029996474469250fe2e4b392b5249b89ba462164dcb54844a4ae8c30c3544928971590c319c1fc9b9164845d53f08b14662854ca54941e4b90ae96944d8542c32c2544d89f53c928968c20fe568658d608d27ea793a8a9666682752b46423c1968a9661963b8929122aa4f8ad0cb53c494531362d46689293f44c524a193f21651c950d3172335351b6464eb)))
(br 133
(br 159
(k 8 24 0xe5604485492c2a0850986356478a8b0e5e45a8a4b1e17aa795d053cb9524b39872ee29ebe96b454a988a8c10b31d65094530e9485085e9d69b89ba6a2524ac9087596661c3ad6b4c413e525151d64d430d210eb2f44e8c919a3b8a08bd28a898a68bd13aa0915332325452ba5fcb08a093258c9a8a091e22a9895317d2fe94866ad20612d53d12b2ce6182a4cd4dc4551332c09730cb322abe95928a1362cd352d24dd4f09f2b453c9b9691026589b89b1f452c8ab0a13e28a94a822628983e95222aaa88915526a584a99152d629498a422fe15d314a594532294a9a13227cb517f3942d44d97a1b7484a795d3325a49ba5613e3265a54114d294b697d2ee52cb19530a2a56b58958c8a92a78b4a6a2de72895a2a1cd5ac6a57f1361a95ad695e40615154148452458d4f4a51d3641415144c8c91a66c5672a25b4b19592aa242d19152f2312ae95329623c948a2ac24d53b)
(br 167
(k 9 31 0x2fa28a0e55145b504ac93503954914a27c3f95d26ab9ade30cb487726e2e66695304c89f14675875aa65745892b13a2ed310e528432c256928cb5242f8811ca6982d5491ca3781af524a906f3943957309b1462ecbd09f1ca4e95309b17a54c534b79472ba95b0e2b2504b78871765acb997d11e9b8ae9532922f6b98e530e5984792b0d21d42f8e534d2511a574be8b9494b596328e5bcc296d3124cc1522f45a9132ce574ac91e24a62495983226555372faa8979125524a08812c2234a28e54d4d91822545740da758b519a292544d92f24cd351ca2744cd452265854b14526e3346989f4f46495706712b34c5a46c99a58c26a6991e1b228cc10cd26c2a4a70b326a524b19611631fc9e9960ee458658d311e2cc9505093e1a61dca932229c6093327a22cbb09b2f44ac3649ea8232c32d452661fc32d613951d0524568b12821351fd312ccd90d95142d8a12a605c8de142618a712a598b111a2249987d3043993d136145304284d913d334eb11e1372cc4a85b26654ccb08f19a5d84fac62d45149d0d905b32ce50534693ac8b0988529b2394254eb30e3045ca6a4f4d30cb1421f4a08731822745d8b52e627c75963116534c095744d290a913e23c4ad5923a4a44584d5872aa4ac2f9512ea274ac8c912a22c275af14e23c6f0d934c4d49488d13232c95953192475491590f2554b08a4a524742d9672ba494be96b0b30a66c91352c554759ca19627ca48b360515)
(br 79
(k 9 30 0x32c52c5086f44cac8d30cd4942ccd90bd68c3658b0bd1663655703056719623cb33162c45489517a9d8485674741b2928cb0569b259a6e047a6e9aa523943942b53525223ab094933a3045145316a1fc3e88913726a2645d8c11d64a4669252ae654bd9932c65acd4985364c31ca5844dcbd2ba22ca6b322ce4ddb311d5045847352b48416b664d92c6274458c517a394a992110647834d2b17a3ac9512b0b66649b04dd256643289d0674eca288f19934c3e8b0b6624aa085d936254cb5bc2843ac5d97a34c294cb26e538b38958b512b4956f14e4a48ea2a1dc2966049897319a26d250a134c4698b27a394494bd12523c898c112a19a44d15092a6a4ad2106999694850862a565a82f56722c4ac6996f2c652cae8a52ce262515250814844d91330c262584cd06d1323145696d28a584ae9b22ecbe8c12922f53709b1a64a45c8eb1ca588958eb0cca566c9490a326e69875aa624a2f88a8fa1a6478bd08326c949631ca1a69081fcc31a66588b47452c4547588b33661c4a4d316626d670d3166928830a532c9b94ec78928a085049a94954440a4a2e6948ad0b3584d92ea58c4948b15524a6989b0ab9728a83e8d32a4132949961a64789488f0e64f4458c122a26c5e97604e5a83654d2824e86989d29c898b39d629629ce507d24a256b78899165842755d1134a4584d311e2d4538cb4857f)
(k 9 24 0x4e84b9b21d6618950b63245d8d30e62245a84d4d30fe2545893316a5747295229c474bd22a1523ad211252841a69b8fa1a618434d21133394648951664c48a9961d60fa494e526c0f26c8bd16620cba9371163ad131293645a83f8fa4cc45a42296ab93b087186a48ab9123944849b0161066592b08a9291fc5c8c32ce22c5b03f9662944d85b2662645a8a59ca66c95a7a0a92ae4ecb33364ccc389b0b64ad1d0b98831fc9993b2ce4ac6f09513a698608a30e634c448ad1362e42f86f2ce0e64594e19a1962246c8eb4744e87316a9b85445995510634c999472c65ec7292130a6c9670d22e49d94913644d255fc06f22a30ca10d31453047295d1694544e9b2172bf859a6e0a15a4a0a6a0e61fc9baa21b234c5b0b532d2b17a5b4a688f02745182b2ccd91521cc4ac518734dc2cc9597a1512f4b512b16a19d3b1361965d88b1214546985986f05f364e54941661fc8aa56284ad06ca6a4749b88b17a32c9d88f29ab087289585d92523d410e55643ac7f04cab28a8729150b62b4959622941ca4d97a09b32cb0a9a0e5494a0a6a282484304e547422a358e534c1753752407f1caa48532aa6589b2f62a6186b387f2cc182334b3136644d49852421cc5a83f22c568894a56f))))
(br 153
(k 0 0 0x0)
(br 137
(br 163
(k 8 24 0x2bca08fa504528c90ce908b32545c84a4cb2045fcc795f55c3345798a0c1454b50bb50c5882bd154ac1573052b5644842ec4694110265952123304579294645cc32d154941829593f6045e8338cd16611a58c579520cb2a4990608a929ea988d02723ea42a294f2da2ccb0931504bd00fa90a825e82ecbd29ea98672c221c618b322a8c892854a8a1f4a50959525894304da7e54c54cbd56426ca79720994948c88f15e4c4468b92722d4588a52741fc90a526c84a470a2a0ac2194f17a282494bb36c4941991529a48c4b95f125484eb)
(k 9 28 0x2ec6aca32a499504618692561d49c98d1764dcbe96111a13f0fe4089aaa21a4ae87d0a35145d8af94a26a578b5484d90690c5196408db2ba2545d93a2e69889a94514a26496a4607f494618951b66349193f564a68e11921924d4c11211768c87582cca9a82304579672ba4c4918bb2324acd92c41b29088f095166264a782ec9f1663146588d0d24c4908599b29a99a1162822cc12a3e93e62c4198314a1066199a1bca18d92b22646292d55c11e6c9422425a8db0db24275809a92a5344687f0aa20ca18ad1a422ca513666a423146489916a53c2244689b1922d4c11b62c4af4a42a41b211627c4a87d2045aac210250840a424c4a8890a8a102be8988a11524c8a79729a84d44794f2564c49932c36475b0219636577183234234af15355c4d422c4b4b527c6c8af04b49f30e3488f2a250c3a97618912e2b42f8d26bc4a88111e3f82bd432a2d6848c9f53c27c544cd2641169091a5dc4d4a798613230c32c75a9e5986d9354c5290b31b61614fd2d1292bc508c30af32c959621574846096b2462649494f256648e14542bca980972bd452ec598a310624a0af5f4a1857514419361764947f1835ac51454539574544578af9762a6928b99822b4c294f2c29a8a99374ac504993644d48d13e08ca826c89f48c5444c97711a1a4528552da5543c9a127260c9f9352462e4c5177564364565254c4514eb1791d696811e90a8a5d45a94f25a2245d9311415743ad591923858d17f11e4fc928b9534bd))
(k 7 27 0x9494315323d7b1929684d15123a324cb054996cf8a8afa57c5456f1312741f4a10a10da5c82694e4ec3252124a3ac708ae9312d64b49298109a6a4b08ad16a30c4491925653c658a727c0de484589792ba1f43f88324a7289f26a4fc5489d1b65a45a8a32bca28772ae36515)))))))
(br 87
(br 101
(br 106
(k 8 32 0x5649589b29e5bd011921dc4885d11a524588a91a68a8c50aca2a2646193e2a45295112e5bcbb0e20e42686919251c5985711a2846189927a2d53529a5049991912b16227d0512a36c4ccac83093a2c461899414274710b22d4b79690bb1a62d45f4b15142a5610a96645149514753519142244504928af9194ccb780e56f5cd21049533485550258c913e4e97d10e174528470a8962a38914ac514248b54b457410ea38bb2665052108e4bc96a7a2824cd490c94d42d49993d1164d4b48c30c33125149e95f1764cc3188b185011191622449694528e62a060b3454898db11a27c5489513a26c9888a96253c3b8c50908a945497976534a08a48c357c08eaf98725e52d19097a9e65cbf88728666c89987296828fe0912425da3a0b54846d9192aa5049e93f2924744b8952029489a8b51b6484a7)
(br 148
(k 8 28 0x2545d8b54849f82d6908951a48095d2924fc9f0c229c4d4c513a13a0d25aa223844c8b114a1660c328a9a81751516f11644a42504308b544c4e8a190e13a9f93d06916a5748889d0ae4b43e94f28256499861a8e808808c514f4549694526a50430a9212a4c99a04f99a8095947411a9aa0a22630cb987b37e21c1454b44c528c292d2baa38bb14e9a93328209530d210c350c1dc19471286164b987b11a0a50ae8992f0ba1ec539332829089b25c2cd3f0a9a865cca093f27c222a18b520c5891d27a524d90ae89f3651904c9512624e49d87f2e65249e9455742356b25e3364c54f2f2304538832665048e9213940fe25c31244a223044d92f4542194f2624cca38c914229ca089f14a474829b620a444d3)
(br 78
(k 8 31 0x13313327a5bc4146d264628910594cc9282948554c51c2c55d624164a70a52d4544a3a9a0da2829991a166b7a328184c9b20b21c84c8a544c668a09313945352d22a09909729c5892b2ae4949993b4648993d22a6488a9192fa4a8325134fc45501018ca5064a8eb993d04b25c419012668196f145202369131662d45489522a9088c8d90ae1fc468452822648091524244c9f12520a4f4cd94f2564b4588bfabe52c899b605aaba4c45750112225cb697d29a5545d92540cb485bc44a4a6c85bd2548451c8094e2a627c5295f35a16c2646d1064843f8bb2cc1b29299a0a528ecc8c920a6285d8cd166244a793128e1845387d16a8a84b92114a54d3307d28e1068189f1663349089714e4a8aa94b0b14ac4f93b2825344690522653c9885933257c909b6888e1)
(k 9 29 0x7d025cd9264294588fa548c10c24f4a69191862fa30c4893f2b2534968bb23a4a85893f5045a845452a0a5985d90122c305490b120a6d836499494304c90a5334264e5159133324a390516a6243e84525e30ca08db13214a544a0961272314d88112664bc229621629694927a4fc9a90140c2a244cbb22a4f48091d1b62d46ca4238436440d191a62663641c8a70ba4f4b125a2568a80fa6c8874ac8192a09296f15c9911a295130d91fc2c49e96a14a56481a02324162a998224a5d89aa922a69f840cc939414229ce52064ec9e90128290811695a2a16f36553103404c313518629422a54a0a464414954744ac2dec989704e21c989130ee10ea79b25e45094b14e524819511034849f82c4b529e458bb1a6888e102d51320a8a9112061fc529b63989090308b224194a90d92542954f11518629ca493d282b98819362ec29e819622226986c89e8952c48a9134646486484ba2a294e51251524048c969414294818a893524a888b510334c508829524fca489899a1327292123a23226288a2a119394a499220a5d89b092a06264729121734645a95529616c9f91d22a29e889620c52cc364a509a15c50921176186285151110721ca5993224244853c9919257c7713622a484829522c51354c1fc4c42a5013644d8d314e4948c93d26640ca689a9012944494910148444cc5045a028e8bb0b332424a898aca327285491320a58a8a0a2184aa8d21f49987911614a5a899444365410a54049e8a103ba6a9089b1121010ba54c229330fa484458511429a9412a444d191a64745d88c9ca186a68618b518a8189c8b5292554a293d0b652c8e97322a44cb109e9662ec81a0a23264ac23848f))))
(br 109
(k 9 35 0xb088b4549683f88a9412ed2944c4149f29a4d420a2c5154c4908e111a2948e80691f5132865a456aba5acc0a2a5d941242234a691d2762951911b226504969350bb6641f521324192234b386f28e27d6b1135749b13220a9284ea6620a1f52b2921922a289a2209f14e8a85d2a251c11cb126617643889a8622a9088d1323244d92b2e42ec929212361328889b0ca1cc3d92b10524a4449d14a27c05344498929272474b9136514b1112172ce89525e464969a60aa94511a2659b14a52c6994746c4a9492621fc549252b25349a94325626c8e9052661a658a9e09d1222548a89710e8d89f2422949288d13259889844c732a22844489b276534a49252c4a986f0ae4cc17511172274538b78e10fe51c8709b264598a52d4244244d30a389b2522ec26437ac22b4ab87744c4b8d305aa42598a712520a9894b26a8a8cd8b14b406d0a6548912ed510d324a4ad3b11332429d332926a844c2ecb32222a51b23a50c9589b1722d49997a1a62768d94f0d34948c882992176454b31362f45894925a2d490a7a0de25c2392d1822f42749987b0d3484468992922942ec9728a2429e92d1622d45e8a7a3614311d4729c32488abe14e34c6aa321922d4608bd0864cc328731aa57c3f94717d03)
(br 105
(k 8 29 0x4d8354951332c4568a513a2644f93d4ac2c456a8a17c494bb4149488f08d93117627d051aa4f49492d23a51c4da6a20a5394919a2d40b113aa38a3a0a186aca561bcc192908628a3845891d09b0ae6a92927c27ccd11b2a447454a6612a2c4829672ec1aa9a91e1c22a4a740413b15f2ec66ace16c3da0226c958b528e1745291915290809b09c3e8792eeb789710e17c4e84319a2252b13f1dc15d2144450c2ec9f26d1907612c8d9470c61a43b9670b11ec4388d2d60c652899073276618cd1472d49a853a221aa18688a020b54ec5390617644521062a360b146c829972825544694d26c6a8889190de414488691aa27c2b88d29e2649d1bb1dc5144319a13a908528be07661a56030d3b2a2ddace57cb195335660ccb9472fe14cb998b19a354b58b50a72ec4189b23d030a9222152929352664748a8d9252484b9)
(br 97
(br 129
(k 7 18 0x6aa564ec2451920a4949e9971dcb7880853c7f2de202a396757cc39112cc54480b36256588464b329e40573065d474ac9788911e90812d0ed1b28e54c88b5e2362cc7b24223cc397f29c28e8d9211125ac8292523254c54ca725c5ac95a660bd91e54ca295f53c53d732661944b9051aa484bb)
(br 106
(k 4 7 0x264509668a9051211dc4f8bd)
(br 141
(k 8 28 0x12e18a3b8a3846a2a554508c10d94149c93127647457ca13646286c8925f44886c9461bc5a89710e28e60851c4385e418608491fc1148b4ac65caa9055e415cbcace161365290708c14042d9632f259c949155241f41d8c532e2b48f2540ee6c8c104c9b23282be6ca26444aa9572762b86c99a202988b0aa60fe929190c114a2645088b08d1c24e5510d9404364510509b2668850419b2aaa5622a9e84ad470fe22c668770f61b25288d11e628899474a418280a9222254c37880adeb38972cc44412482982324b38d92c43644153529c4a4365490b35ac4a5130b354ca088f25e57c4a488a8e24a53a9e1661741fc57d6f26260c95852a021bc23c529065248c895a7a6c859856a02444ae94e25644c419252024f49d8a72c6a389d8628835448e96f11e5249893d09528e598a894e25c709391e42245991927a5149294f1825a8852f437644ca58b192e294bd10e18c538538de14cbb)
(k 9 30 0x1c21614acbe87b2a24ec9e933099454989b251c9685ea4a20a16ca19411c2809490b30ee4584a962314384cd08b4740cd44c3da2a1120f6a7919072414cb9ab2d65e93307b29c27a539054ec2021d8a590522244ca997b03e20c7b06698a222404d9036258809160cd22c7f11351c4048894e5991e26616f286888a192b11123a418a9a965e97f14553c28515292404d90b61ec17a889014849f8a29162224cc8096a03b3648f1cc14a12a07b44c1d91e4f48e88884b0b619c53a9e404378a52f42994924228453c378e66c882a2a18c22647916121444cd15312a4046685327e44d432ec1763845989919a2d4454c514aa2854c833649f04442d501485431622de6c9470ae414a787711e29e5387b08519a234bb8fe59c9795330aa59451161b2bd86c88629ea39212de29c29d3b15a5cc9e8c105693d6bc979390fe4b44c97f14a29c9aa0247414b50c529b25ec478852ba4d4989011161163fa0a59832515015c8f22c2487b2ba3148899a0fe3282fea596614ccd96b07623cd925e2c51301dc568894d4329152b25f41a5470ab89252a265245393f27a14e27d4306ca6a828e123a32458976226414b588b46529))))
(br 89
(br 106
(k 8 30 0x80a8a9083fa6a46ca494d1354e4529252d4454691155440512d41fc394848d85b12e0a23785a8d2564a5a7a28ea085a91610c548909922e41724e49d8bd152254429012b261ca3a0620251c56a8244c4e88093e2268a9760bb46c8998a116988989034b42061bd4127a1e4348c925a2f49583150322c9795316a24a8aa320c096a584b49552262545494125a494610d22945e8b926210c8c93228e2a2264459732b24bc9a8a111927aa08b540c9894b53c2d4a094f27e5252923a2322822a51b2f64acb09692024c48a85b1462844ca0a0a52ec309212823245c89914253ca7)
(k 9 26 0xde2d44da22256bb92f06505a99a94a260de8e93d12541453d1928240c8082224f8874a45a9253140cd1bc691111050c54445da4a5283914f4a45c86296a4e83651325224a828a7a224051b09509140c21c62a363949088516a538888898de19a52853a36454548e5234444414d914e4044283b8870ca404899221c48f0c220240c2449c8cd46c908851423945a91603494e2769c961172564a693540c89828931364365411191032152d0bb4743086c8a787929c4f9431164943088544440c9c91913e11e328612a64ac2e51323a9083684d9112c24b42b9193649e96a2d651c9888f22612a888a52b24d446d1d09515c46d7d0d95844692113e8082951314e2d4a29ca5e816a6c85a90512a8d91d0c22d68097a3145c9151132029484f91a21cc10a511e087404cd38482aa2899433020323894925a2369e96126211e44d0123a11e60c4f91d14e889191162145c8a99ca234bd1222a48a92913a4c83142e48c97629e59ca093546c95a06242888484b950c465591114b4414c11114a438515090a0617288929334176828a719a9e8928b7a3262ca094928633490899256a983689499a244929211413048a88d2d64ac4ca26066a82294a28bb46c3c89920a29c608c8a2a3849a860a428082320f64592513919491091174228cd2ec1a4850b2524335210bb504808bd0c60c25688091a2944c91e2d617d28e4ac91454a68a508f2343f97725e57481941394c9))
(k 9 34 0x4446aad255c968912ce514929192ba4bca994708f1bc69354628614649989509b4044951112e28460905172274488530ee819290d511e2028d9112c42c4a986f1254145c9290a66c82be4d97a3545c89d2521dca491d2361eca58be1b29a8cd145394354809252d647488a421ca8a86a90e0654846a857cbd46c46d3f2520de4e88f04ea06668809822c48a87b10e24a82813328aa1a062c4aa94918a3349e92926c8d915202b38428b22063b86d26a394c914a09d059d251434648893a17444847236173236a387f116282809510f64bd4f3246089511e818d923a2a42368886ca0a5ec46d450970de4cc295252220cd031115343651d11d222a4943111484bd1030de2a46090e29e46c4049097a4953509d39431a72a2a143404d529c404e111113f2e4729031624141ca4d97a1520e42d8670ee5ac988b112a2149485d2026a84d9051b221c7294b1ccb38a513a4f84d44d4628b913a2144489b25a4c44b94114a9488f28e6691b1b20fa0891bc3887926a2b44b9b24443d8ae91e26aa784b94a4042a2a08a512e59cab8a8aba4051b13e5e882a2a0ad1633144a9812ae4b48289d2721a55d2de654c39472821365e9aa1b207d3641bd2125a5e90113e45436a59c8c95720a4bca3a2a6a8a12a4282908809514141c85d1aa534969190d94445c89d11e4a4668c217a22c2225e8d514a1a44e8a11164b43d8c11f4b390129a564949150ba588588bd242294e50a0823c5d0de4849a8790c211e4b97a294489b214a8888b1420ba728b913a3344f915147355250a513e184728c511606f1dcd512e43858825d1920a404bd2ae1e4668a10bd28e21d2122a17a928728b6274b489132513))))))
(br 105
(br 149
(k 0 0 0x0)
(br 159
(k 0 0 0x0)
(br 83
(br 114
(k 0 0 0x0)
(br 129
(k 9 30 0x14d2de08922c2d4532e61222fe9a94d2321a49e941246102529762fe6193e0ae1d8458d613d0e596a30c628bb31622c9f63c989cf2825349d85710e6fcbb95742c32661a362322366189908f1450992253d276828979821225a8c7a7225e9885aa42186485410b54445044152f48c30c30c8f4044bcdb1052c45257759c4653d216c792527252442d310aea7a46885a424444f488ade22c242379364dc44448d2f21cc5820c90a5e5bcc58332e6bf88296236cbb83f2024d5af09d8c32224056f2d646c8597f1822d45886311636cbb93108b0a60bcb16059731012f22193e0d9445770762e63588087e4b44ed6f1832a64ed1923636d3713d26c0a60fd8f16a21cb925ecf822c224528204a52ba2987318b3144394127c8da6e0ec828b909e94a9788d13d1ac27cad10b3044d84d88293124a23c43976444809410463046f17c2941b25291113d21c9284091131434846aa20a62b86c8fa54c14a4e8c60be244c9a164f88889d4044f4808b12ce4148c9252a24d8991211cc4645d91e31e4bcb532c29497a8e0d905cc914dd111362a25bd531695143649d092a0a9e93e4bc0b88896916a13a9e9451822352112f51c46436c4d93e4c84f8b52fe4dc4695916251c9e9454045ca860d92baa688cab25449c93128e4b48d9490cb0de4c98b0b518231461a024bc1222fa162345ac8593928a30461a6a0b1464db08f13a54c1bd192363165ac8d982514568a9986236a38588c128a4f50b04893a6da0a24a2a40588128264c4151b2d622c919591622ec2f8db2e54f)
(br 167
(k 8 26 0xa2a2a13e42d1d2daa495529a5749692314a64c2f92f2724a48293d032d156bc5a8c12ba544059862648a8ad25202c6096b0862d45d8cb404c98549d60a90e642c9c93d4746a929081454758a2b262d49f0910c118a2b4548b535e808b90ea3ac8b09f2ae918608a2996828548a12c259ca9826cb18a33145093d2623051515a23448ccb1223ac5a9291726c88e94a36d3501dd7d2a4a895d326294979050ea1a46c8a10be23c94a3614942c5a91d13a46c8a8eb1362ec528c30d23644f92d494a1919)
(br 161
(k 7 18 0x8288e848a0a129484691322b46293e2c45c8809964b4232308628908d24648093e266d7890afe234204991372c4568cb1862465ca2202ea5280923304174bb2463046288d16a2c44e94d2b2354928db2324f844a0a5492f)
(br 109
(k 6 21 0xb5262889490a622459d3d2de5455f242474445192ae51c13a8887727c4ecbb1112841f92d09e0bb27c9991d27a9b92f)
(k 9 35 0x47848b1e9687d1529b9312be3547589b27c1a56728a304d797f26651c525150c14f430d254d40e12a50b1364e49992930a4551d24606927c929114148d84f8c128e12d2722a4be83495f47417c530c15148291511548c4b5291d64f84f8c313c1d4b50692346a8e14d44da0224a4c4a4a5e08095228492834a224a43acc126e9a81c25d85327c448d511a2c49489d14a21d0b16a658408889292626bc9297f2be3144f4b522a26c5692d0ee2226588593d50491814c911365cc758a510e4545687724a44499a3a14a8286291a9a8b909f354224e11624584f94504050b0bb10c42d112a228a949052aa20aaf8cfa2a216988a8a4a3ac9f4d4d792f54c05d93e8095f15230535262614a989d27226a918b12ba4cc5a88925246ca38851b214257c9d96d2aa5749994d2722146c92359c4d51519626c978988732364bd052543547084a4888d922a3547592323a4049f10e9a8530b39863044d8b52545252f1674f4968de1022226188082b50127a524a68b9116445672464e55f11121c2551d0ee0731023b88d0ea42cb09250892945ccad03b20c6c8eb1294444448b27a13514a1d49295128a4f4bb15a2988593a26c9f04fa162b4c286f172474c39455fc4dca904f8d25349e94512a13e8596a2528a82747738427c225112924c452498ac24548e93d13608a8082949f14cc389509e234cb0348732521f44d8a91b232d0113a2e4409311c260823cad13a5fc404479410de1cc619252ae4749b88714a5d8254bb27c5089e9722028a8a909f2d4d516726a5dca09292c652c9d86d2ae254be8ad34248ca38b0b1e364a992523a14c4a4894bd21056a3a1521169b89b1aa2e4948ad1022a2a49472664546094527a48c8e830c9d856a229b90511a2643584f1463ac4d8889962d4999450b5454284d52c654c37a0220a4aa6a24697854a36b7919))))))
(k 0 0 0x0))))
(br 83
(br 109
(k 8 31 0x13d28e464998a5122a786f1060b92a62754f11a66cb38488de51cbb883102294c540c5989f0ae98a19c52a8625c26c408b916a4b4a494110e4745e95217a9095f1192ce54c4449190e27c4a85f272285052fe2a2628b906f3244ba060fed784fa4a67c9494714913540c918244c94649ea9e09d2453307710a2ba54d1112e6bd1504fa221fc948b348453c8aabe2f40fe8188ca9e5289b943474bb0b3a3627cd51231152d4a994b27a4a44f9372be6585551127a4945995f13e4a48d91922a474eb04d8a516a819352c64e4a292d29e3549491d23246d2f)
(br 101
(br 114
(k 6 18 0xa289d244224c929a5045e8a50a54a44747b10b4844743f09d5bc1cd191d626c1b24c8a526e4386489b14a25c5bd3725a5349aa06102564908c92a65255f)
(br 117
(k 7 29 0x5053d28e968b52ce5bc8889ea02274438991aa50d23296554132918c527a21cb394726652d352522ccbd8a694528e4d452cbd1aa20291a421324d525080a6a2a430d2145427c9094b54c0965e92e1352823552157c2024589e9822c4bc8d909f454968212861349488f24a8e83fa6e14f30e52c5497b26e588992523548e84b2be45519)
(k 9 29 0x10b4c4a488b0bd10214c3b8892aa4f4c12a650ca796f29648c968599211525044b8c311a264588b514a2045ea022fe202324a0a024e83ca92176a193d0560dc3fa5e15148d4f09d13c2029193e1cc2f4b508116a23848ca523c1352025249b484a90b54b50305a9662a44f9aa10327c40cbd1529b838448ca5a0230c58873266254408b53044794f26e4b5290a90a506625c9689f2a227464a0609b94a5046493325e818bd13625a2f45292e1cc25cd52de3842397652c8ea4a04b94f13748cc128649427ca940c22c7f1aa2469488f11530c4e8a541429a14a5885d2821fc408bd07f3244684713211e548238811223149994717a324c107913e13aa79361224b8c340c94860a2a52c97a32052aea1b45d89f12a574219511034b43491e20617c9d0bb19c4cc7310226e2d52108e17a3f8a9a961769485e92e8883c8f21fcc50aa1f427d291122548a88d2a22846184f87f1868285708293e23c908850ae4543f8829423386289e0814148a9213045a89d0a511e454828e60a54049710503c8fe889320c125a2d44e9150e6a9a3211e27c464464a520a08d2051110a6283149d1fc2747d0c51ec3184e93615c4383c963081244a694725e284bd96b10a4849988889b11c8c84ca8a54cc30a50b323c970c30c523c978e618a48c5094112e15cbb16a08113a2443493120226c9f24260a0623a2cc4d9520912468187f08d444304b515252c9692923a454b10a9a5a644b18c12a24c4a694111a494b0873141484589372525bc8aa926c9352024849686d09214a8887d12e05e4788911a0b34bca1182264589b2058d0120a4dc2794a304d91862c44c8c911a2424b8ee0811822142f9511421f4589b23f896a9218a2cc8e947254102808b31c24dca91212745e8a484e9611c29ea162228c88b16a3555f)))
(br 97
(br 117
(k 7 19 0x9a83fa3a2be27d0b24a2ce8888097a16629a88a9e222a892d05ea6a6081ac9f54c57c6f1492ea4449299912e4b4a88a326654d150b329e2b44494b18259d43111216bf853d0b46c1dc5e94f4dc8c94f2224649e99b1372c25154d2fe51cbb96b111216b98f226651c30e489472ea8597719cd589b925232534a999b544444a7ace2ce4b8809824b503)
(br 108
(k 9 27 0x13505d90258c4dc7311e9089aaa229e96840aba13e8a8b18bd50c27c4787f2cc5749aab226aa080a69a88d17219c5d88929e2149f1372f42f44b13561453c1ac7925a4ec9509f17a25c3392d50c242be92d24a4ed5d0f62c24a4a994f12e5984287b59d110a517a1fc488a128e5fca195d25e53c4c95928228a8aa7a1372ec2ec8897a2a2b597b25230e5c94f1660fe258599512ce9d8551373044449b92a8282f41bd1153c4193d12e414a185e972176909360bb14a2ce4dc8ea2217699852a722a6a794506b1745ac11ea9a22258a98f62cebd9470a9a9e4093d2f44d92922a485190aface0a64048f3225ec9294f25e4648aa3629e176076438d18164cc17a6e6fc2ed470562c2bb84787e26e598a7af61ec2796b1368d89112a5443157b26e284534a5187262545472b24d4828c110511b3269b8b312a24a628c111b404a39ab2421bb4dcc39254ed6f2d626acd89d8cca66232a78c10b35bcd597b24a29e1cd512d62324db1e2363f8de133484405874bc1ec9b96b2760ccb39bf2ee63c97b2e1672322246f29e5ac3188f33610c1bcbb0e6bf84d92e2824d48f26e47889444bb9470a1114b58a0ace18c4397606f2ec1987626c59dab2c626453c9b8fe13c60882af64bc1ec978a111a294a391128a90ae610514c2f4318862944087f13602995354497b76629ab1195ecb593b0e62645993e07303b93b0a68888d08d4843151927c9c9334dcd787f0f66acb592f13635a060a50ce58c8d83f8972cc2f4c117345423c5287925426c9e94526e584c4a4212ea090340453d2529a4a549)
(k 9 32 0x206007681982b790146cbd97618c3b90b13e4c44dd8f0bb5cc0d24d42686320452d010c111e047b1e5d89510a2346490114a4e49999f4dd031aa9088dafe041a42384ac95320a5fc1028d89528a5fc99ade608e612a40c26c9f13c2064f96623616660860ade4b840d0109f4846a88f0bb41446cb31fc0468181122ec6087b26632503485371035cc4d91d0ee57c8d8b7a0a5184048291d3048d80ed1b23a4d44a9312e62e4908810a9a0246c5c9331c2206829591214d44849a93d20a8e9822022065cc4a9212ec3f0973545cc8f08127d674bc46d2d05989533e1344097f10a2c2102cf93126e859053024b4c14a45cc1fc6291b21652cbd9492a64bc46c4857359caf89b2665d91d0bb4e4a38b325a9285fc4b49f18254c8e895266484bb25251c9795f1668c85bc27c6d17a28c1ed8f08a5fc248a51725249085933ea88630ee1a43f88112a12d2aa81a024cc399292ec59a6e59d1106094517223c8882d288947216dd92f2a65049994d18210264880a8a10235e64af6122528889725d939085982829891229696d366574a297d262444588a510a4e49e8c3a3264c9790524a1828595146c54d6b40ccd85188114a214888202d789b3465d899af62666090540cb589ba1617619851cbb27a404828b92f642d732f45ecb59352ea12c3d9512de55ca29532924b4a388123a4a44f9661824748c905166af94b53c14509f2144a9664b45095d17628c3991b2a6414c10a58a12224cc4d87f11e355011012449e859a0a46c2cd0b10a28c19a9e46492a2a1c235409f0c68094d28251c27a422ec4d8bea3a1fcc784d2fe2e44092d10a53c8c98241543)))
(br 89
(br 112
(k 1 0 0xbd)
(br 117
(k 7 33 0x27a0665e90223425a165649c8871424b4a891d25218222c2588728a4dcb0a02244514b115227453c9907f294484d912a2d44051b0a60be2d4d511e2521165e8afa0240c4186f16a1fcc512113246cb924a0c542d150b90824943ba2218a36519)
(k 9 33 0x5148121415d4649085d90a27c2144fa024095109546c13e8e91b27aa483d83c8a7a365da0620c2ba524818ce4c84a4818f24448d98a6c82384913c2328d96a2224042994f29640c3d9511622648f12116a8589c992206458909ca1ecbb2321d40a87710a484a984f1924b41025293e42c3251507b15c4146c92d28a54ca491d0812169090109f4548d821a9e2923f98225e4188d9ca1b22148891d2821a43b84b0a64b48a90b09e314608de0ae1823f962162214269161924781d445982508284c90a1204a30a5234304a90bb0d2304b50c5264870928a899281882a6220685834a32234324b10d90ce4f92d0d923ca89490f222ca391b10e20cae8b140c518a499218c4696721657d1111b4741dc18a6c8a642c4689908228c445674d440c474519353144784911a2c450a0225e644970858b15251509f11132441806664976b987708f404a18a10bb4dc468b113228c27aa609a9b28288a9924b43251909204f26e82814c810814644293e4b424a062163f85749f404c10c90c92de40a42162548284c90967286096a48809f2044892f40ca89570c22068090b10a4b48892922a234458a9314518e52422d4609412742045a88899228ca288526e2f49082942984fa0a214479762869084f1052f44e8a312e2c4d906730472818a888774541c8552de294a292f17a36490a9224626a8a8b52ae4a4a49214f4494314bb89d1328893d07222ca3888b121b2a0872962276278918aa46c1b292a5e20a314428b52940bc8718220a648648bd4850304899211522c528e510a5d8971461caa88b996a20660898860a062649ba6a1ca5e92142c468a92e42ec1152045288525247497a924ec4a90116a4dd0b06913e5093916f2be4744fa424b44e91920a2f4d5)))
(br 112
(k 1 0 0x149)
(br 179
(k 8 31 0x2fa4789f25e54490a6a4f4b08ad16a2745c92928603908e1543e8751a44d982534a0925042cc10fa50d154745048504fa024bcab94f35457c9895526e494a789a202242405492a427ca107d2f422a40494a162f51b02f5574d505105294332908a92a223a5e84dd23414245252c62928d827c1dc2a91b294a0a0217a5693127a50c48c9b12e4952f1452e420a489632c246c568b923c29446cbd53c9484d479454d904094a48c9b91d1822468da3214d0be8584e848460a16534438670f650c999922f42951b0c940421664a822e6aca5e13d1bca6a32312504ac87b2fa2e44f5052fe9186488e13121637837901324238b907c2a65148d8de4bcaa8b915350c25e52a7a524808648bd122544458430661ec5c8a948423ade17a9b84845e94f09d4952f12546c3d93d33e4644382f9235bc3250126e2b88f40c0ee0be5e8909920fc4792910a8591b16a40ce5)
(br 106
(k 5 16 0x26d2554d152724854927663cb792f11e5ecab92d23227ca1905)
(br 155
(k 9 27 0x408de485030c65444594a03c3994125215c17a1fcd92fe504b197525a22c3d89d0ae5251103647f2950511e17940c8094a4d426a52a220f25e88f079244d903c8fe9e9750d94b42448b14908f3148c95d0b21e4908bd282225511354a45a8a893a4f862a1629207f40ca546c2a64851d1632365bc9e98f24a4143d93323254cba88b2ba4e4a88b52944e90b57c10249482a061543187b262524999292162b48e91b2425c81e4828584792948c8890a553c408a311e314568950de1549691b3648716b17a3143d95d2f25449994d252274a08751020afa6a55ca095d27d0510542c40c8594d2821fcaf9332924a49690123a1cc3d8de206a78246828bd27d190fa46cc1042d252464648888da5a2e49c84e95d26a514378929224b49c953545031395dc40d2111e57c40d0517a6484845d11e5049c89d2060a8a6a5bc9890117a4f9532be5742a8732ea1e44e8ad1828288297217a8593314946ca910b18246496921252324e5)
(k 9 35 0x2aa5749693b2b24d44f8a094324a2844295116a32445853cd912d4d4459332a2325532928889d1ca0266529472de63cbc8c954d4f0a51b24094317a3249885e912a982954f1f49d9416bc5847f1bc2945ea460e55049190e153294330a1851cc91149e9310d25acac8330861fc1924e8b7a8e4f43f94a379230875849aae61362757f04e8bd066a78ae13a2666484097a5fc2b8f666cbb83649ea9e4d4908bd08e66c9f12e8182f48d8c525a0cc5b43f8c11ca4e49699217a9187d2b24d5032329784e8236d79611bca896b30e52caf99b13ea792f0c948c608e50e617aa093517d48545111024a22528c518246c8ca522060be48ca59290dea78c11ca57cb9026cc51bc4a9490e62e45494b13e4d44384d9824a4af8e542c2226c8c12162a4144c923627413e8890e09f4449794b0ea565430a799272a2a13e2165c8750d940c8c91b17a3948f0509821452424f9b242c4a53d04f9b22b44a8c129625c948b954c3a84fa224948d823ca998f2ea534999392c251485a9e5e9191ca8e8648c514d0a39892162e4979924f4808d90c510c9a89aa468195f2962a627d150c92324382664f46f1b25444950b0fe4bc80a061cca553c54827d3547411d27c8ca9e608818c113e2752124454c27c6493a1fc3652f23a2a49492322a52d05)))))))))
(br 117
(k 0 0 0x0)
(br 141
(k 6 23 0x59962858a39323043f89726a3343e853d4126a4d859ac22949c92b02ccbd504609534644651326217a3789194132444c92a5a1b232529059a169782cca79925f48e89b0a12c2464990fa67c959251824ed15)
(k 9 37 0x4ca0627c44cbd141204568730c527417a3251354d191723344f4c12622065288c9b2234364b11422a6172598c1484978908ac9211725d89d2a62b45ad6125661cae88d29e48c9b93327a5049c931182334648d95340b511253c568c11525643f8d914a5e89911a4c496a269a86ca525249d85a8898aca8a4bc9aa4a26a3e859a6e4cc5654f0a79622f43e87315a5744d94526654d490de24a4089a8bd264468a505e9729e889ac2062897142929661725e8812c24f49f86f0fe1f44f88d26aa08928874ac295290136a4966948611224ac9987d11a6088999a2824ac5889d12261c899372f22649995d29e564c92768585982e4910da4c88d03691e574a113527c92823c64a925f4508810e62744b89b13e5887f2423049d87d4540d904b302488a12c24850b12a4bc9492d2cc9188d0fe2042ccbd0de1523e85c94a276668c12664651d0b323c99a3a51cb789d0fe26c514b52aa5f4898a10e2544475411023045d8a9a3210b5acbe94b2864ecc79472da554ae93d2925448c88cab20e25297a0a142ca98a52c2464458afa3a2545989126e275211370994f4aa95d17651cb789d28a2d48c897116bf88e91a2329c84792529e4dcbc9512b2504468532924f49ca9a1b20fcbd89134e54ca292110b132bf89084d89942cc8b1e5542648d10652caf84cc8f2be52a6a4c44952d04d932948a88912622043e94113a28428a9485330e0fc8c88b0d21d4a696a1fc9088312e3045d90e08f5ac9e94726a544a69552fa54cb796113a13a5a84dc994a48984c92a5742f5252964c496a7e12d464464a52ba5043f89d1132ecc904d891176285252ee17cbf94931651c26443ade282b09530bd204468c9153294aa8528c917a584245530fa2d57d1534b49c8a0a625349a93f40c42c949531924b4a19312320a542c8f24297819221c5487f1424c8bb23a47929454cb)))))))
(br 91
(br 155
(br 117
(k 9 39 0x4fd3309aa46594618a724236c7716a524ae951272514a788f2462988b2ce64cd196b31e594112ab8d662c1dc6254f29c1dd532960ee4e85da4a0ee4982054f524a1849ab611e3293b17f32c24c479620c140573091a9ea385389d24a514ad89f97690a1a03ba469f8b529e5445395d29254c6d95a17a4756118a2664853d1613524f45689928e594a78c532a56492a5a2aa5149a94f4c41b6998d33124d5290cb0cb2669193525a8c8b312d02f4994fc44a3a4c42629f88127223c4e94514a5055d2ce1b25885746b36c1fc930cb2024750d06f2ec4045d8cb2aa2cc9c8aea9aa785998a0de8c8b513151c54d2911d31e67c4e9630d665ca98bca824fca3a4289827e6185acd94d4498bd09944c5fd9513f61ca981dd45276a089f8de8e8b788f4645144fd652964f49d8a134e30d5d13f0ee584a591955c4643654521aa789a96a0ad4fca999511e51cb5977155594b09592824f4cf96f2625144994f13f364b398b286575330b313f44d510b3142539490439b25045a88f1164ec2d54907726aa8859926284899334a50b)
(br 108
(br 133
(k 7 24 0x11d1dcbd04589e17c6982e4a91764789324a2986b1530d65bc732ce172474338c128a5bd8b19a50c659290ab0a907533462a9e278cb0b934cc59cb04e2f4c985f13f19c17ca51dc0f85185e25c5146b2de9582e439a9e10c668a312e1ac2f98b1bc29453d45524334c3)
(k 9 34 0x35861a426044b95d2825445c94b24a0d6828ee6944b0de08f25a8084599aa796714b17c618958e611e4fcd2a42242538acada0ea699652868e95d12b494a4a6632c9a8969662421cc528b913f53c27e18aa78ad15612c5c44ad3f1763b88f22cb195f0be50c47466ada12b53ca195f2da14a31423d4f1768e93f16a5ea6624a2ec9094e2b2116a78a51fc53cb30c34d51101ad1120aaba760cd4745e9472825349687d18a444928c32ba594a48cb4c425630d112da58c9893b2e24745385f0fe23ca49352429484749988d1a632c8894a2cca789994f1669f8b91333352313f2222d43b94110134c5c93b21c266888c32da58c4392311e2cc9892126a575190a91865643785f2fa294a195128e4ecb294126a57c8288f16621c5c95d2964c492895a32a285250524a4acc788f29e4ccae8959864b429519262334a99214e42565ad4f063d2b2ee5acaea5a1428e93120a4a425a45966a5895b462564b8aeae260c0b34d52d58ca39670474bb4b4a7aa62a64ad5f1792965c422296aca1529a854b562ec4b4bd3464c45a95d2465042bacb8c5414415514fc1fc1169aac659caf93f28ea28ba82fac65143e857d4127e13f22cb50fa4b4d593b13557579026a528a35e495a7e4ec3689f966618514aa92d2a66ac55a7e4ecb595d2c6c385fcc797114aba895abe5acc39a125ac689f96b40455c9f9cb37654c9d9ab3424c4c693915750c30da513f2c6a295515a4ad1d08f14630d2928e2ba2d46191d28a5e54b4851304d51d28c29e668b5346505111a648c5395d13b2ec948baac64c49c9051114948c8b4a8a2225c8968a7ab24d45a9812522945c93928a464aea9623c9f))
(br 130
(k 0 0 0x0)
(br 105
(k 9 34 0x21a4749483051d2228094717629c19a96957142574a493112642c9498b2de23a0b299a8e94b1dc5a95125a12d4754513f2e4a48a511d04721a3b88944470a5621a668b94a4af95928e5d468c949652168e845aa21c227886a8a54c4354914a4f4435252622d41dd2d1b656d4f24628a153474c116a5382524750d5dca799614a2225a8b913a47870ac69982567088914248c4aa0243427e9995914e524a095d2a248c658cd21a3e8b510d4944b492a6221a5c895a76162398a52a43044ad2d2e259ca98db15258c4354f13a1cc6593b26229e52a321c22563fa6a1764a46089d19a4f88e95d26222ca29652c24f4b989f27e464ab850a5648c65a720619c21c22d4384ad27c3e8a110e2e4398cd28288888a465149885d8a71525151d0bb5fc9f8478c30cd21a2f9432b627ac78891114fc4449d13f4a4569312563853308f51c5ac0ee4fd1d0ad30c989494cc5d47311d21c27cb993d15a30ca72ba23a9d94516a4d50111d14a3849999646521)
(k 9 29 0x1572c614c49a825ac9493b2be17661a265bc37855d011865152b1132d430d5b17f51c2eca717510130d330c305d93f16a6188b4a45393e1865989a9332e44a4e127a061b3e63d290948c12c25a51309f544a29574d4ba84fa0257c19280a7e13e8e845862a525996f2b651c08153c61939161695012a2574708ac9512649a9474ac4ad3d129028a1ab296f1864745d48ea0211253c8f28a0e662894b822caae880aaa998408205114cd2509593312a2d4aea022cc868992a443495a922224a418613b4d4a08b5734968a52aa9493f28e0c9182a8abe89855c8911d58456a66067c774349f88d4ccb191315a4949894728a5cc9d9232744a48985a93e494968e113a57d2b05450d2ed493a64b4919472ba2343595128656cbb94908f4a53316627c898999862d6b98ad11d4ac11d22ca52a2555a51135145aa02195153495632da3844451d26a554a2a7a9099a07d57cad8b325a5bc9e8b526a1bc4387f14e8c90b)))))
(br 152
(k 5 8 0x7f196584bd9351368c91a65851a6a2c4b4859992a7894a7e1963252d)
(br 145
(k 5 13 0x265655448e83f09a1a4c88a891618a58971242284608eb)
(br 133
(br 117
(k 0 0 0x0)
(br 140
(k 6 14 0x14f4d4a552cbd19651c53d2b11d2ccac8a78bd14f294998bb11e4d84cd4114a4846916150c2563e93324c1965289321c4749f)
(k 9 33 0x162609712ca24cac8182c38348d9146378ad10650d3b2aa9495b1162645e8c918a0bb1bc53c5845854f4a4a5152658b313b29c1bd252fe0fc286608c527e56c928bd15254c568971664f94b09d8a08813644995113e58d2928e284a08de284499772da63cbf9472c656d210fa25653c5f1620de53d2515252c1e4508a928e17c4b88321a304959212cc26c2826ca5650ca58b112e2a53f1292944c82d8d93141f4a797a17a304a72e45cc14e949724844b88314b3145294727e18a378a79922766589f90e4ad3d14f25299819326c6bccb4a4b4a7649535064a9e18a4d49092516c3489f1968a859d4f1162640f82f2825cc1f9252de56cb494b129095a524cc1783f0da1645489553c468970be2529f84caa20de4184d9735fc2651512b1c4cb07d12e2b44589a10224a504b0a865446093e05e2fe658d625607d1325bc0f93319611d2905b4344584da4a17c4b86b13ca592624a4fcb33340504bd252294a696522cb913a2a43995d15aa786513326ca9822cbd4f45088727e3242e52121a2ec8a9351964784ac4082f0be2943794721a4fc205351164cc32d2515a2fe358bf96d20ccd16227c608c91b22845e8a711e4847f08f02799a32cc483ca921f43789d9522ec4ec9994b11e8691553ccf89712b29e23cb49351414a4564b68bd2ae53cb48cb19a2ec4796326c5a4992a61414ec908b143421aa0af21329e86bc65a82282a289aad22fa9e8658d62cca997f5ac1f4a0a9614f435334fc0ab334548a31166d46c86f0d620cb598112e4852b61c25223d4f5cc32c1322a54f52d251292764545488b2a655cb086c93f09e5dcab92529e18261c9a92928a5ccb092526d2b2960a12424a4d923c09e6092605323c9f97a29e528a49764344eccd5bc4945993e29626614152cb0a9e17cbd0fe56c868cb29d1d)))
(k 9 39 0x5144a8a295e9594911a5349c84ea52196b7866a762563345f29e2942e62bccd11a4d84ec4e87526cb914f57c5649d9452c24e4a688d1461ad412d6624a89b34ac758949362e4a494f4fc53c8f07504acb9a821a4cd264ac8eb4b44749589d17213aa78de12b474a107f2cc5885089fa8a51c9d89d2665c4a49390b927635859a52584514cb2da57c4794f32413a4c8750a54a4b514e07d133514a388ea760fabf88119a1ac5ca561bc56d3f2be0934ac5aa9e23a508b329229cc115729e2765a9332b21fcdf97f2da5142d4b10589332bc1e94f19a6486b14a2cccf93f1d629cafa861324a4a889d8545410f26b49f99b2924ec991520b4af88f2e22528e99a28a5a98911d2845448d16629c58a4a2ec22c4d97f12932c3f857a3a0fe668658b28cb4a43353508b3241bd1d1295545944eccb162474530cb17d4f08b2cc3349715d52c4ec4c8c920c2c4b4a4a8a84c95a0811424c95129630492a7a0c153c529590499333051d11e1a4b18eb083324628bb1b22f5190a8a562d44b8a513a09d2bccb0959825e445a3a4544e56d14e57c8c8d91762f4479631d69089f)))))
(br 136
(k 0 0 0x0)
(br 151
(br 105
(br 133
(k 0 0 0x0)
(br 155
(k 0 0 0x0)
(br 145
(k 0 0 0x0)
(br 64
(k 0 0 0x0)
(br 87
(br 129
(k 8 23 0x8d8611422443894d0a2a364e88d97629d1b2a652c6d93b2ee20c5c92b28ea8892a6a58c545432b22a2988cd16a28e4d46688316a9089094727a65890a5a13a2844489b1720fe4a825c2aa8a274b10cd1bc136a288f0b929c9309287f176a29560fe4f85c9b61624683f853d454c5351250fe094a389912e184509aa03e962b39770a61964c84994e1bc4684ca0a14e3f8db095a9ea384ba6a11a4d41889914214e58c4e88d2e45d879071414a8aba36818ca392b1422c54f30c25458823a8e1aa478478b217c4d89f1b61429a8a72d4196a28a2a565b46695511e29c61931485151450b14e43f96911a1bc284612424d50d)
(k 9 29 0xd926630c9d8b910a274a59512528289a92e13ea288aaee22a51c668b51722742b99d1b2504ac93b252368eb27e20a8e8959450ae5742292927e1b557082a5656c9888f46c4152504ac95415490b229c96853c9293912e2b40c8b929a32cac91d524b095b28627c9888da563ac29e95a2a24a4553f12b464968cd2a452c8d9330a72d44985b0f62ac5289d11b3345c8a90a72ec23d730ae162184a08a11224d49c899ab64145c85895926a4145d8589aa5387b11a2aca985d92e3349b026d3b19a4753355c1592c4974fc2c4254a532c1261792c55915b5dccb97f28a5394314525c55ccb26a9682c5152ae32c9f0ac94f28ab38c32c210c489410fe95a1a0c797d14232ca6a76334a28b943422a9d89112e6a8508b9474354a292522a5d85d8cb28a2d44e9252942d519066a1a21a8e9152a49a9511b251d2108c9152a44152b1054fc3651d2a250c6595b27a16494832c6c93f4149f24a14e22a959630a62ec2548f0921fcbd89127e32ca095728a2a50d0b4a1a464a786692655c3794926a46c4c91d28e968eb03fa1a234298a910d29c6a89fa2a4748d88f26a5446c947484870ad9152324d8588b396a2850d4cc8a83b10d514a986f13a2644694e4848e8b3b1221ab98ad2622ca8d890a56029d3b4543f96a2248c91b15a3ac9891d11a2b88a8a729e2c43d8ad2622448e87d1322ec8d97223c4b95127a51cdb))
(k 0 0 0x0))))))
(br 153
(k 9 33 0x11510330d39454ae8b92b29a93d24a314af9772a2206a4a9e68c494dd85da1a504a4ace4fc59c2ec3469a9694b4ad8a5172354a69414347095136c1152ec9c8b932230ca0a1a5eca894924a40462a5222a8e8618bb2028d84fd012824d49c85da1a40c2f8868f25749297a22a1366d8d509530ca091d46422a4d96a2366c82ed1d2b2504ae9472b64348c92510d4546c8cd2a422a2a50d1b214e5d9251c2334a3903484324c793f22a52c8685da6a40ccd89712651c299a315682816236c3554540c80a2a136968e12e25049491d0c11c29088a98621aa4829d152425a88aa32544455051452526c8cd50c2da6691b24222a8e93f2b22ac9d88f0ee418e52bc474528819472ee36ca28c32b22da24a8193545436d3b0a956c948e512a414122649712b6534348db1aa294589250cd45419a4da764a48288a9861823948d0a71ca8ea1a5788191d0a916d40c3b8c512a8a9531023549490522425abd8c330a54421a5790325ab690518a56caca922da474a888117a504af9054f42426fc404a12b25790314a1d4a884b99a414434c30bd99a61cd792520a29ccba8ea184d50123a4946a9532ba4f4af880903414a488117a4a46da9e1514950b13b13b3244988126a26ca78a517a36c3a9252a2364ac90b20a8c9231c2658eb)
(br 87
(br 109
(k 9 41 0xee13b2d48daca4b44e8892e657c1999723625c3795707611246c470a61826585896761c17d3b0ae898898c12cc478772622351502d4931321dc988b1454b91293242c52517a08aa364b4299872ae4e5132be2a451d43131494b795b2ec5145d94e22a1326594529a2946489d29e5042ba8a93b4a4988b3a4a3545e84d5134e4c79490c117a354479450fe524929474b4bb8a7544bd8a38bb25250cac9251525248c94126253ca8a9616a234928472d218258456aa250cbb88a92e1724c94d1594b4a485da6a4e4a09294fc51c948a74848e93d0192539130ee8d9672b625c9a9432eca39871964544ca020a70fe0ee192539962e51528e32e479490a18cb4549288d434c394125a0c94545295932e234c3a0228a4853b16a13a2c53d147354454c10a38c13254f02143c9254b4909672768697a1434343b94f2ec1922ecb38b51724349093529d1b40c4545149495d22a4645a8339aa57c26d2d18f66c464970bd2645c85da4a8992123a40ceb)
(br 117
(k 7 22 0x13e14140495126262be98f2f428a9895227e2e8a2a8e12d26553151454454b514a12a948a6a3217a504a19192ce57d4f44c6185482354f2ce2ac4d8bb1dd3502f44398680a3a1526144689b2562e4658992524544b8b525a92854a920ee90903)
(br 101
(k 9 28 0xb31132728e929364a594904314a3545d85719221d21064a42ad977124898890ae50ca49532561f44e8b51aa2c44c95d29e2ec55a8e1b24a8a70c90d2294469351622750d27a1134b52505a9252826c8a72528c850c12aa385d1591b4b12962342751924a8685598a54419a8684c9b253c62a6a1220864c9661868e8618b33542d4a709295d21a184628ae9511423153544c608929622241dd4f13a3545395210d3044489d1623649f0549aa4a424a869625d837a4217614e24a5da1a6482c655c3e93230cd914e26a608b52422748688689d2a2ac8bb0b526a30c4f9aa08d5e53f1472c42ccc94051506c84a9312a2324508c50e65a459a6a8a91914514a4c44b95247453d530c1252474a70fa11529cbb135504a492521a82851432501484b298b2be65cc39772da5643352d11a5445753116d14e544a486511221aa29972ee4acac93130c8292518a26aa793d14f0470a598658d471fc53c3328631ab988733620c5cc6f0a9aa2c3851c7f284545790bba9e4c52508f28666cb988d0662748694e10d1b5350a7a8e1fce19632964c42f9252ee4345385393a66c418ab2441bc868d514f2445588359c2844c48d1522749712513130d2109728629c558b12d42ac29ea8a8e6cc82853cb9a8eb6862b8620ccd94314321c538414a730651d4b0951924b81dcd5afa63cb78bb09929c2ad472a44ac6dca7afa9aa8a0cbab22d4bc9432644389f30e3048086118a59c6189d176484cd4550305647f2aea08ab2721512a4b08cd0c21a46087118a8a8648de1564386491a4d429d3108f514a691d09ca2a55d290252a89324d43496953c249252824751913b4844348c94a2d4e5)
(br 93
(k 9 26 0xa9889a0a5244e51d29650cd91aa274868a082f51323a4ec5894914e50cae9b2a288699a2022421dc8c9b2354a390d30c4753d11317263cb2957296274a48d528aa883550d4a415d4e480847956514d92625fc6092927a50c3350d4fc2cc8691d1c23549a8bd14e186505212ba0de8ca5a19a314a0837935276a49290c61f45254f14f1924fca99352f4404c311326a4a91911917a5149e93f192524d3aba05d2cd770a894132e5e46485f166898c341425c9a91904bace5e94e2ae2ce9a95d2ee24c428a51865846a9550fa2545cca72329082ba828c31725147714b23cc583e936554948a72b63349692127a524a7a8e2da2949a9470be1474d51314f1dca99671865748c84b94e66c4d453c77242464ab4351b1211c218c538a92324145e91d4944142ae6197730e4f88f28e5549e901152226a79290a92c464826cb115218664a1a05f1f44b8c350c12e6aa4a52c0369923794b1822550d0fe18c34905152474a705387924a6490127e10e4f9660c9435214540fe61c548de25c318a798a0c9455351aa8a92132e404bb93512e4f4a386306724ca1890931182314a694927a4046926c484a297a2c424a57d2150461ca797322a21a668b14b451492a0a23c2e65394f13e28a62866125354ab04d8de0deaf89717350455a3608f53c86986818464a716621aa08ab1622f4e5)
(k 9 26 0x1f47f27653cbba1a464b195704341447a2a286455210b519a26a1fc3b8c10e22350d252474b394907728e90a024f42c6868a12a24ec6486712b1dcb108099a6288a94e1154ac22a89a6a29c378e11aa474a893d2524842be86a02324254a510d4151b053a02242464a294f2864c54727a414ac97a1452aa5344c94b1354550127a464ae8a713511b2f5051054742ae89a5a1392565ea9213520a8991d4fc92889a5211e90890a8627cd91450e2314b697b25a494a9814e868ee4f4a89532e63554f14b23c9d82195618b12e5b54b11e14eb39351568d8b50a75bc156959252a25b4318330561bc3d8870ab23c7f0558fe46cb3abe112454a096d26a5cd2140c11a808e126a19426446c60860936498a90d51fc15c8d23a3251512b2f4404770c13143faaa46986534405130ae22a4f93523a18aa795d24a2d4404e11012945244a50d26a314b395d0308d25a92666844c6f0c226c8e8e11323545e8c325c23694886a2a538186869530d229c98a2a4945488f1322a26a8c52422f48e8a546454c8d921129434709191133544c8a727430c669312525e4a78b918a29c5e92d2a65248e8c12ba4948ca7a28221a2f46494e315051152521528d8a38b524c46c8f11b5044f88d9322e615c1bd4f30e25ca194e14e14e8d89928ea592509713f55d2d1951864d446cb998a61c6092b4044044951d3342d5210cd1264e8a09572964fc2a4a724a2f4908b52e4d90668c94341eca723a364628a508aa9e5645093515218c429250f64749917a2d4e512104b4049d86525626cac94f18a4f428a6a81eca712e5144d93f18a404c914b29e9a8b399b1425b4aa96126229c3d93b1bc3549d0fe1721fcb519a30425caa88f30d150c118625c53ca71351435150114f2344ad3b15226c454cd13b4944ea1a2624ac6189ea0a274628538922f2a386296a28e3f8cd10150486857d1553c968958a74851b40cb3)))))
(k 9 37 0x1293244791d24a4fc318a912627c1dcc117a4d44a4649230c61c49691529257c8e89326a6685ec774c419a3b8bd29419a8691540c49452a86282358314a756c90823c4b89f32a61c43a162ba668d91223145e88d0b10bd53c5495d19a06c96285ab221c25c9927e58c46a4a4e429c216a79923043f88d4549a817240cc924a8aa6216340c5e9351324acbb8b9b0e52ca195b23612b494628c92b646c8748c0c2a0a5a21a528a09314840914545d8bd14a24d4f19a8e9661264a4439514a4bb8972c64fc478a129252cb48911524e496885a4a14f4a51512d57c62896ada55892a6a4ec4a4bb1354744d44894e1512ba94935294434949511821e43188f112244389392864745d92d26a4ec538a55142822b292875112594a699a644b096d12253ca19492a22349a93d2724b4608b31254544b8bb14e818869924841734743088d0fa57c9f87f2ac4b92113a0c5324a728a4dca6929102574a08a54c4294bd32c12e948b927e574b893d21a1fca086913e4b49a8b124646c608c517a40cb5064a624b46c89d15a5445e89f1562d4ae94124a8c8eb))))
(br 117
(k 0 0 0x0)
(br 101
(br 129
(k 7 26 0x25a29e4d498a5621c4d85584c9452a6274a7a8a234968a2a8e54c98997091134c90c915365d331765787507526d1914f23c4d44ca7e011325370a2a564cc9f96d2e21d4b193926e8689a94142c46442c434a2a825593149413542c4c93f28e4b44b953192558c117629c8c90209126a5796327255ca589991e514cd9892ee17c9594328e988998ea132a88a8a165f4116a7ae28c8cd1424fca508d26aa68bd)
(br 152
(k 6 22 0x256584a78959164b444d192be1844091d1134fc58457d1324a3794d12951ca2892a860af53cc915322a9d93724229ca0933)
(br 137
(k 9 30 0x8f1292bc2045092d22a10ea9834a52578328a550c4a53b1291c49b88105511e5e84d5674743189b13a17a5485e98ab5814ab595eab8a889e1022f84b9261b2bb91611e5589488b0a61bc9a91d1fc13a4dc8e8a522d5f27e28a4ec2b91d2a6604958c516613a578548912ac31464a5a1569f93908b54422c8d03795e2988e8a89563e84a4c9116388948ab0fa4985489b3040de4d86118223a458a91562ccbd04491e2cc3e8379561565794215e13955cab28e192368b09224d5150ab17a0ab3041229a93f284b895f19a5ec458c511e0dea289515e2351d13a0ab305291663fa9e2862848c87d156564564b68a530e2ae8a87f2323241443b9572ad5117147453d450af11e09e5592217353cac8d923a2b248b021711423896919257cac8ab23a4641c4a565428ea883faba274508c207f244ae99513a5142cc668c22848691d5845ecab86b0c21166c93b21a274474712a42ba378668fe25c9d88b14217c2b88721a408ac84e922204c51512f40912cc8f10e1565486c9510c22e2ab854c715a45c54508d2444a53b091274af0af28aaf88e843aa21bc388a12163f85587f20454c558459666285487f2f44a44a47f4356b143296474c895d1531374654514f2966052d11d2844dcb0a7e25aa889d13551c4753b0c24343344093514a15e38a52142184a29512f57926428a304b0a6a5346542ac4ba6a9082bc6929e0aa4b87f23226c14a578e2184608754a4132a8aee10d0e24a4990c22849094d4b44aca79432964fca993b26e5dc4c8a52f40fa38823c7b2449d84c8a64ac498450d21044e94d0c24fc5e8a1594b50485352ac102a295127e1029a87910a4ecac93621cbb8b31512648e85589a9325148e9212442f41165e91e25ca18791322cd7111d33423c23d6f234122b795217a57c21647ade4eca114327651ca6a1a23a234b892d27250c9d8559424848695e29a10b5349c8a12ac9d08ea8a50c5cd514a525)
(k 9 35 0x13325221c629562bc2829ba4a5344684dc1dcc5abe5588731e0ee528bb06f2bc57c93136224c48c547431e4ccae85f16a4b50d15e26ca894128e8c89997b29a4a4a3951232909351193244cc9089b26a24c92899a3a224b98874ec9e833533232a196f29e2d62b25754f060a9e9489716629e4d8751294345653f266156a08a5a322d4a288114a14128a6692614aa688a8a91295049993526e4646294f4742bc0a92646f0ea204a689d26e3049fa1a2953b13b2a2244498970fa4cca29411664d46293f324294234af23a4cd214ac5e811ca71590a8a9e9493f2c22524cc478854845094a2be14a9fa1a2a4242464c39333265286115253c9107e5fc3f84f5332924dc9d8b314221c3087d054a9e5a48c9952e661c8695331e5ac5995f3044cca717a2940fec9ac217a5d85db2214ea282a53f25c26e9f92b126644b997d2c2534d19952c6514af84ca7661d8114948423c56cab8b31765ac4c94929a54cb19354fc9d89316b57c7254f17d29ea2a828e89d84091d29c558a915f1fc438972ba5452512b2768a8095a66498fe4fc9b87d1fcbb96d2c6574b89690ae59ca99551264f4a8afa51c4fca3a1a0faac83ea6a25225299b1e14c5049292908d1474fc3e85b204a88ee0a7a7e5ec92a3a4cc4d98f252434b38771bc0ee92abe24a8a95617c2863094726a454b31412be4b8a197627a434a894a1470771bca983789e5dc4885722a084ab2be2944b8a10be21c9933413725625c5ea8a284a528258c8a89b99a63cb3866a4a2cc4a49da7e232478294874844855f1152522a43f5bd0b))))
(br 153
(k 0 0 0x0)
(br 89
(br 137
(k 8 29 0x4587f2b24e55710ea788f26448848a6a254568a914a1fc9c89d1725784898a252428594245533244d4cd21a48ca69294b4184bb05ac1ad1926451d4f14f194c90fe2d64a4cd12943551053c51544bd054c8b434a10328b0942459192b24e414f3349c916308bb2525bc5c85095e3144385d89123d1d0c911e0fe5e96218a2f53f2620995442c5152524c55d08f172908308b10b92449a92d1392f448d191422169087f26209b4a55d27e6c82c4b92420b95443c91b2b213622c4b9620f29097a162184870d94c42f4a10bd11e5d86c9220af234cd06c96296a4a17a21c4e8b90af614909610ba0fc4984c93625c508bb14a334988ad27c1565e8a50a22a44889a98a14a5d8a121a5a82ac6913f1d4c1)
(br 94
(k 6 23 0x1321e4428a114625cb28a78854f453d3714a5b49a84993514b13c52a3a4ac5049aa7e14a3f85292146426c9f42cb19590b948c968af)
(k 9 38 0x91474a098aa4a9658cae95713e2162e9532a226c156b989b48c4953f27223a9a8a28b651ca182e55711d244aa9652a658cae89d2a24e4a194724642828a8e9352965749c951524b29571362744b85f2469582151d46c4748592328e4d419227c772621743253528624642c9aa064888e8750d25744d88b2144c48e8e2099474588c918448c1dd315944c5254541c5290859234544794524c17ca1046d1d2f24f4ae89f28e4fca1929454455254b429d21042a6e4c4a59450b651ca19231261928d8a7a062b44e92924a8c81163fa322844393911e2149093f262528458b92a6534a488f2524849684792e21c46a1a051d0b26a21450a9e48496923324455311361929f92523a27cbb06299f1422a45694d08b252a193d26a51d4f1294c45387b11e27421a818b9514529211362ec9291d13e5783f8958648931dc8b03fa3a50855d4112b5146493d2a651c4190e1425449489d2944758f10d126b789708b1925789babe23a9c824c869164ac6495f2728d8545412344783250d4fc0d24984688da3a52d0b27e9282993e23aa48a092540c2d65947f3726acb398f2de56ca988329640ca391b28625c4f8af27e524478aba829a85584548c4349491d122968a7a6224a0934749490b2861163f8af2064d4cf8ad28ea788f08b48c9f89f454cd0b99610ab126274494588692a21c43a88d8a903c4f0be12625947146a78c50b126c4dd3f28627e51d2b2421364f8a794a8595d17110e4c830a6a4b4539192621fc5792336404b14a24ca391b2862ec9e90313629c958972e50b0c2104489352da58c919192c22849690d2425a829cb9020c870ee498972be02f8750fe4d50b53cb590d0f653a3a4c48195d0872340ae3651d2c41d4b524619a648868c928e5146c87726a40cac85f1224c49192122a2c53f05f16a40c9f00b68e9263093528e50cac8cd11a40c8c9232424549889f26c0a7a565150d22a308a72bcc1)))
(k 9 37 0x9f89b0da5a4c4894a7a2049d915272a797b2da57ca4819a3b8930e29499206691d1dccb98928e5ecb693909b46c8a8b153c8709b99a9a8a90cd4b422a8d9822164b86b04ec9487d26a859922149694e14e9093108f56c42d2509ba168c83043895128e2042fa9e4649c9252624b49d89b3140ec24a314a095f2323b88f2424b435a6e26cad9311622949f05392518a454bf95f2961ec5293729e3250b2324c45886b27e26e4ba8613e2943a95f2925849f95125a55cb294d2623146088d9922628c86489b45458a06145023d1b10226aa593753d1d1451632f659cb5a3a61d8b08f67c5444793b2aeb983eade2bea181dd5f4844b97f13714a4f8a7a7e85852ab60fc359590de4b4bd08194117a4645291d26d231152324d44389b24a23c5e95e18a4dc9f93b272184a696913525a0c89020fd612ca46cb9852a6e55cbba3a1429f9692762ee9c8408af4554f1192ba4d5510a92c4868a995716242cbba522a24f93111d10b3249f9530d250c629310f62ac4f8bd8ad4d40b62bd4f294cd0cd25c1268e88593a4645492d2a2284a38751625f4ac8a28811622a22487510a1f43c9391521848d8a12f447457b1a4d52503e8479422b4498508f2136428379021ec1f83e93e5e83e92e29e529292620e6648b916251851caf93515e4ed6f12626a4ecbb8712a246c7d25a29aa1a421262f42bd1d146484338ab3043243d95311626a3794d23a1ac4d88e93e182ae8b114a4848744c2f454428a23cb996d2aa5848d98965455925484288a12b22c44854d14a5944ea2640c4392921a2e4b5)))))))))))),
(br 105
(br 107
(k 8 26 0x4dd250bd32c4c8c314a2b432c951722742129795b3044a52712b4ccc194f12f4ec564564872764cd53097a125654d0872221dc3d89313a2645c8c115a30d2d08498235888aea17a9891d0a92c4173514cb25a62c4ad7d17221c3d89791e182b18568c34ec172304a716a1fc3a8871621ec3b8bd56c4ec4ecb94c44bc5ea4a2760f6a4a2214d19c659261822a44acad54c1a11265cca9a9aa2949276a7a420ee25e5694910a2649593b29e5ac9b96145c2a45a95312a51501)
(br 103
(k 7 38 0x888a72d43b8832c254c4e9451aa428910c2234448888e21bc214a52de1745d9570a722c354a909f04293e2749d9774ac8f85aa6255ca28a72a62a479019c873264f9321ec2ecb93061764bd7512f1ac568b119a45c3351d12f1aa4a8b393712a274a98892c24bc3394514a2a419c5495a17c8090936c27c514bc909117276949532622129284a95225e5d83b8fe14a888548bb2e4ad11621c2b47b1c652521)
(br 79
(k 9 35 0x5251d2c221c5289d25236c568568e628e5d8952ba59cac92f12f04e9825388b12223c3b88114a548570cb1e4278db0fe24cba91f16a30c254499752765c4518572f5451450c14bd2d12960413f25e11a9393132c9691f256a295509e2c45a9764742ec2245152949c9d86194526256c6da5e196518a2b02a685d8930f62f48f9872ce45c588d13161dc7314d18207712265865aaa4752715245d7d06921c2b5530a71272242b8710ee2b224c8f2561f44886098621c6d85e94a11e5a8c69312f223cad1461d458a4a38d2105da421494bcbd1b6344344a30c12b4514a914a55424c2f49504f2a45ad2114d29c3456132c30453527152554b51550ad4bcb08a92563445d8e61521265a85197a152438ae8fe29c2f4bb15d32c514b387348428cad49471a1226e3042a51d14630a23a6195d15aa393f1a2146146a397a16a3b8448db1493049594d28a9385252f29c4bcbb0bb2e653c5393f0a14ac6890e17a146a493f32c304568bd11e24c9522e4c47189d2141964295909e2ec4a4b10ea1e48487310e2d44a8c340421459c53937083604498138ce1263d8ac91e5a8b2ac211e518890871732149d12b0e21422d65390a28ca99611125a5931370db0ce6195a102574a51a515a6086d823c734dc2f93b2a6b78b0a8e16a25a2d48533213a4a55d2d21cc3c84394a6042d5011551d436d1d112688574870871469b9473326044bc73167404a98932625e864d3f2924ed21056aba65829c3055929a3c94912f12d27e6aca899f2f69b9b734e43865a8e14c4a5212ed11)
(k 9 32 0x2b54514a1864ec9592a604514cd2625244bc4389d2d4588ab94945ca9856a4a22c71a422646a831e93a425846aa3a5144e9312b2a694722e5acb09372ea5b46a9650ea4b4588990b624c92890a3a54c6698212a354ba9611324b4928cb1163048b90a013a5692ac994916228cc09172a638d2109e4c45a88b1825846a89910a5753f0849aa5d4aa9490cb45d01129090b02458c12d64bcb093719a32c61a220ba494608931422746a89910a10a48511121474b90790a49822b49892d14530cba9252222d452a422142347708b21c45cd508d334bb14519a51c9996126e28c5153b24e20c4589391a4aca989d098902608719321e44ec9b9620e62345892a182b283990a0de564ae93f3540e6908c12ec2ec6a90e11d494908e32d410e909721452924b4aaa42102518c12ca2129296b0e6146438849aa4cc304991212c4425474bca91370bd5244c96117629c5c8baaa22b44e9290f222c9d94f2aa47c9f9310c31570bd4fc2387734624cbb0ad17219c5a87717a518344a322c5391f44415d4bd09196548978cb23e49c569315142ea5e8ac9a22a50113f222a98568c31aa4c49515330412f424bd23e60c8895953428e2f6a4953425250689462b45d92728e5ec438a747429cad85c8bb18619cad28a5ac5492f12f152a48a98c3146ae82f52f1c6988549821766585da9e25e54d250bb0ea0c65383b996274618b92b238ca7a4e9080ce6190a0dc4a8991371cc4b48713a51498993087574a390914a11d4dca3a4a23a5484284ea2280861a5e10e9087736c8f))))
(br 113
(k 0 0 0x0)
(br 93
(br 128
(k 8 28 0x19614359c5b4ad0ca1a216d28cce97132aa48a911e53435d6b26e97897a4e9684bc9f8652a531094a5a6282446f1263245296111625a9f9512a645c56aea32e23c5844f9312ea518a49865ccae865b06252958a4aae196a686795a54c45a8a1294bd4b12b1a245d591573322f4ac8910a3294b108bb4210a1c428c5d12f23d6b09625eab975162294be8932a6564ae96a0cb45cb991f126244ba95929a54424c8b17a6aa86574d99a31865ccc193316a4ac5697d2a657ca795104b9462b4548518713065cc5697529e5744b996a2896a4e47c4bd29068946ac894949554a5850c4a53f3665e91f2de584a997d28a22cac8ba996a684bc4b5432aa4dca5a7e5d4b991f2a622c790bd2566aa1205653f4a55d2a22a2a692d0b525a4fd2f44445ccd)
(br 132
(br 102
(k 3 2 0x6892e4e925)
(br 144
(k 8 26 0x478ad0a64446185692657ca492515323c494712e21bcac98550cd712b62c2b54f14f65ca5847a5e25654d771114fc13f5dd111aebe82cea9a4a3142e9820a550ccb0cb28c0ee4b43887f204204cb18625c628c914a1963c8318cb27c1dc35cad18a524278c124c2044919714e4b48b060a5a4ac1ae60a924e822cad21c26c3289f0ee2a45392f09121c204ad14a324bd0b9ace1432f4ad1671525bc4199625e3f8770a65dc6796b0e214e4f8e62ce32c4b8a933a5dc6747328c22ca98d70ee2745489f29e4784948f32e4fc9596747d4508f49c11628d4d2a6694ca87516a314439692ba474aa8d72fe4bc9f88fa5a49d29)
(k 9 30 0x26e1864bca30f24748f92524e0c14dc5952f4ac9f15a17425e6088d13e0a3524cb1062566194e29e2aa8884cd2b23e53d6715a29a6597736617493a5212e30454853a220a727ccb0ba2b59112b25e6a83889798a2866a90e02b21c4cd2f15a6b813e9691f1aa9fb460a70d524d2b18232ca79475cc3544ac6a90ea984884f862a529fa9614e53c9393731e5cc568c11aa18a35493a5a35c88b0609f4dcd191f2e654c9291d1061749391e5d4ae89725260ca794649c99896a561464f85687a15a3486486613c4ad7f1491742e2b5aa60d50fcd7087053a56518891aa3c82b4a314c2525192b4444a452ca9a6e1dcb892725a5248f0630328a994e244548a32ba438890f22e64dace29688896b1e1462794f05194e63c8895f292958958a32224f8a591e4ccb7a8630424eb394932c2224389694657c9992b4fc37619652a8a28c6143264daba5ece9a6e26ed48ae9aa33a568a498f70c62c770d560c65d331491aab984dc8897327e5b55d4a40f228d450a7354295374ad2f2f421c9b9771ae25c218a99331ae25c6311130c4199e25260cb685d16a4cc5256529e25a9586513f5dc8f89b9471d428c4e94b55450ccb12f2669383882152f08cc484918618cba8750ca54c4d87359c21c4dd2f33c5d44448f2b460caa9592662b4a39732a613ea192b23e1e45aaa22964bc5194f2864ac939333542224f92919635456953474d10d712b095a866a90e14e9f86ba2207e568710fe14c6788f1432524cc9f927292a5821d433064f83c9a23048b)))
(br 136
(k 8 24 0x15d12f0d52a297a525d48f93713f252a496a164568891925e8a8a5614f2d55912f09f4acc104bd512f56923a2b230a4ad872de5444a4bd2e650c50d2f0d29685a44fa864b45bcbd22c1574ad590872f55309793728e55c609512aa4cca69772869f9832a64e8274ba8c696a26e5c8a9a529697328657ca782b4872524cd5d096a6ec18ac89ba5eab83544293733250c5aa5a54cb094f23ea384389d52c5dc28eae9655d4b49595245d51d3440065389d12e24a5c84598247cb594f2961169f8565430c6624bc91f29e52c9f8770d2174ad19613f2f48f1460532f4968771ae9488e95f27c5bc29cb965c4a44f93f172978428a626c3a92e09e628870970da4789f14e2b4554968d212e528968fe15550cd703c90a608969774bc4bc5c8a5a86314c69810cca9a96a4a177544a792b14aae8a492914e67cc584f36a53c3a87916a4e91d20423ca593f2864744f9a2908cd)
(br 144
(br 101
(k 6 19 0x4bcb9a8a29aa487325a28a5393134664c8b8a70de2344e8ae90633cab85692ea288f31e27c45d4f1a2a18195435f48f8a182a59f1cc55d4f4fc28a5389f14f25e9494613a4bc5ec8f13e20d27)
(br 96
(k 8 26 0xa6898aa212f13e4fd4905728ca995718659c478a3524569972622ceb98ab92632ece8d9a5aa18a495753c29d1f5145884584293e13c3688114514e2288f16228c9d098a8625d1d0834ac0852564094d0caa28bd15222c3188349c08f24d450ca126c99572fe4bc2a49692f2925e85eaea2c4d702e93652c938a308527c468a4a5e4ac6b84094e6282b4a1a5a4bc5e8ea28a11e4984995211234845a4e18624c5193e24e204514c91264bc54d4929a5e86188509754c6b8b924e28d8b15929a6a45ca5a25a23c4986497a28c588a90bd49c22d2b5dc2e628cbd24e2c45692d4c414c418969868fa4a28a29aa489315a4ac3297f1ae1b424c8b23a45c518a68934b45489597a1d529)
(k 9 29 0x15712e4b44994911214c59d4f053c81214629310da5d4b91a267453c9f0970368a926c8f08925a4f8648a32f45246512d08f574d108f1a24fca88ee17b5449fa621572f52b4bc4b5731160bd1e44986938a6cc5294d2b252ca4825dbb11e968544852e45ac4794d2b22945c8860c4a8ab595906a23c648a52041a59909322c27c4ac969750a645c4983c93ea284792d22c3b849ae62f4478cd18a32422d1726cd398314e0c55145a9865cc588b98ee2945d1310c323d8b0791972f59914908522cb998b3325cb4210213e4783c97a22ca592b1c413e498d7186278478cf0e221c248570de1dca592b0e622c528c33321165c88120c19a9684d97a2e4ba81893e24ca583b8bd4aca349424c478c347c081494b9b565d44953124e66422c50d1735230c6887712649cb991e1723891f23a5ac94868a7ebe827c8ba5a29c1925194d10218c528a92e650c850d233c6b89729e47c9d0530cfae64acac896b266cd4315162c8b91f29a2e64ac5c97d2b2324bc9515dc06531aa49950e296b526f445d99296a98ce82a4bd22cc792925e1a45c91f11f4fc2864594a043902cc8932a622c6b8bd0d247454ca912f62c29d292de35247847a3e17a4b861a2e2d6988a6a7e9683448b1592ba4c52d27e5357508b25a2a41526b99d564448a8b063344b51729e11693821a7e0a94b4690c31fca58928aa88697aae0409ae234678590a31b44b8b12e43b8d117a1725286217208a449a9262554205990ea29a9491f274ad)))
(k 7 30 0x153252b3aa2664449a930a5ec5c9712c21c45ad1721d25182060a8a22c6496715a928a2a8655ca397152cb482ca60a2e9b88ba5a1a928e50c4a54b2e25a4c294f26e585533546585e9851515846094f28c4946a88b29a51c3c96b322938299572a24b4b589492d21ca18a360c998a69254c42c44c4bca2eba85252d0ea13e488ab99e15a28cb534445ccd)))))
(br 102
(k 8 26 0x24229c528b125a1e429cc31920a51cca929c408830fe658b518631464a424c4b486da02a286d94d23ab084cca18950fe1e51d192565371324ac27e6d86d29a2548e9251362045a92b09730d0912515aa984e84d9b64386d8b52a61e4648a5256888102b09b61b6112408c54844e8c91324ac5a453a22030d61204b595d0c62943b8ad18a0e43d8a712a4b89d2568494604492a3244e8b5484b496120224a84890a2212a628990909012225688898a274db0992c4194909430ad4748f9010812d458952678d1)
(br 96
(br 107
(k 9 27 0x9909b2b44489536c5e86186daa64b96914d5b4a489594e1b65c854c8312929c631743c959205451722523486f1273142d4430631ac3f89d07f14929c8f0811d4564b10bd4b42f4969312524449592f36c2a42a4bd16a12e3d8b90ea298548a713a4a4c906f07f13610a5388913a4085b0569024a8751621a4514bd0a4a9a4ad291574b4c34844ac22c4e847897102174ad1b62f425c9595215231a422422e49587a152152538971aa9685ca2e222948b10c249818ca71524c46d8a6aea4b429c9492d31e5ecca9851065e89d94929e8b8b10ea4cc62845c8f2665246da4a15a9b96132c0bd2562ae97b2e0714ad6b11ea2850ca5a4a6055312b3542f53712b49cb4895ac2242314b08d55d4485290950a71454a4928b54854d0bd25e9684292d222204479272b629a1a49711216c53ccb126152958978b52f4db42412a4bd452866b4c08a5aa61b62b89d12523c28a95a52296a792712f292a68534958d50ea23c5396a255111252b44ac9792517a50c53a5a25a988458db1e48baca1022b429229c214b94ecb697b2ce654a78c50c32d4a5861a4e12694a4215a988a1a2e4cc1ad25117172b08b384337660c2985d1721acb08ad14512a495172669b8478b52c42f44a97b266494a596724e4dc989172c2ba84d8972a65cc2053319620c6284096a15a32c5708111e4a8674548ce1fc458b124c5c9b615329cb08793551d)
(br 109
(k 9 20 0x1865684d9462229692108e861a6e254a989123e56ca795a4285b1250ea20c2244449b0b653ca32a61944f09b1125e8990a4a3a22c328a32c428c26c8b2a430c328b1146658a58bd252264428a942451415c1368e9869b856ae60ad18d2108620c224484ad13649452d1129a2c52906b25299856926106a98588a325a314ba95310a24d610931062c43b019d45122494a30d224a4989916a54c9688518a40894841a4226462889162584650c30c34446593a24254c1aca78c512632c24ca351449d5b0a95cc53c4dac21864948f090a5a4ea124b8a38948ce13a99854a4e28e224a30b528aa7833a5623c2ce3394b2a44086595a18a96a4e06e2d8418d216715c9318323c2a57114d2e416d5316b10a2a49384f51c15c12a9494629a5689125d1d065a4e4dc33a3e25a494ac9471374c44b93f29227432aea051996494328b92964acb1a4e1968f88f1264fca992d2e6908224a310697936194194971371ecc597d2ea12e4e83d90a24495862ada2ea8e8ad95910628d2d0a313c24d530c323c28c6197214f4dd874449f)
(k 9 26 0x2b45184252f2f4358a4a3e49c614a29524c44bd250409528e894a2e1e4c18479752c429a94884a5e4c4929270f22c55914308ba8a28a4e9270fe419930ae10c51493054ac69482749f25a2f43292724a2444095a24a58823d2709309527c468bd25c49d8718f55ca308893e628535290a35141e89718a2142249329d2108f12609b1129090228a4941d4bd28c4846d1321aa4a823ca342432961121274484ad0971bc32c8111e1d442a4218c424bd14d4a40f226cbd4dc5ac47a3e2529889089097a968279174942965e8810c25688b8970d54949b84f49c28a9f8ca292c096129c0974845192625e4b49094e14e378538d62746a96544425429c29d270ce25e474525591264c4b992d0c64942992e24e3682555724a8ba421847f12122e254519274ac5149482f54922227e9492a4acc08af8d61494456f13f28c9882152b494254958f22929391d1612868b85389504b45729c4ba8a12eba84eb2a12e5a84094329e52d170891461ac490ea0e215d2511712e5c84d8a323c13a4892b129724568bd32a475274849f30ca988b)))
(br 81
(k 8 31 0x27c27c4856d2b4ab86d92e2845e98620c6282485710e274ab9371dc6a88b14e025c4a9271293544f95a53c6d996554485250775245aa1221c588b92a4252658b52224c50102b52132c6d88b0629b62f4929851964f8d54744842226d93324e2849da9e244ab88f1310cc8db2d4d796d28a4dc56a9e404489334fcc78aba5e2429286197a354458c90ee13e658a604903fa526d8771221e45692e3143588b1622e44089d19229c9b0db58427c8909f0a796a1dc9893728e474b09012ae6d9a204c8794445c88530ca28a929242493861a4a5a88309ba22688930be4f89ba762228083f0b6284588772c250c5e9571923552b)
(br 79
(k 9 28 0x25c25c106428964ec20c4f06e4dccf0ce24c16719c93893a9e10e4d89092e45d2912b4dc444650979314449d0ad4041fc36d2513f1b6a69554a4b89512422749d92f28e888974244248894b50c4ac33c851e449484a922121369b94b2de45c8e93204f12125d111264ac9397261836d1134420c278871a219c20d171621fcc993326e49c498f61265e8484b50938c66594b10e36c4484b8b524c4184e9a22f45c8b12a44843f88524e274a994b12a21c588c517220c4d8c322253849426494a222225685324e24a44445d991325b40874442727e6bc2b9174ac2648887f10a25cd7ade61832888a5633c3b93320c59c30d4550c2641dccf2daa982b4679b645c959334dc2ce9094914226e9592722e24e8f91d0f25c85ad6709d4dc2794334419c9303c99e24247cb1a22678a914a439970cf19c14d2b12e49c8b8569322844992f1ec3149092f26c1944a89095a5396a19e5889297a126648e60d12562648b87932e0e6538db1264ec9394f1362b4588bd2d48b02564c9862c44a9331261dc52c9b09ba226d825cdb54c4ac7b0852f44754f1a25a8a299629c32d6124430c1cd1125e5cc9389d29e5844248b95a29413cb90ee344448c90b629c324cb16222c8f)
(k 9 32 0x4fca189324e4942f48f29220c33c972aa2d4a93065d4a58ae93a54c16d2b18a8489b1162564fcc322e4c40635bcaa9960aba76524a79962ae50d590cf5ac9788f51458d2909720c9388b2a603191e19c7f22e0a6358cf0f60c32b52507b1949584a94e15758c770c31d461458ca722c5cc444cf3144955306b12a4988b94a0971163d95212e5e96a09530c9b4842d45248b89b18614e9892b4bc2f4d508f4444b49d29a80853c5e96a24e32cad0cb2523149b96117226c998831865397512545c6a89089554c4448b0cf1e51d0494b389d20430ccf09e1865c856a2e3540bcbd0ad19e398a78cf1042528b8ca54c2552b0f622c3b84a8ad2565384b88b2a44d96a438958bd132588574569332a62743d89b2222f445a126884a48e957292424618a11361d4a78205112749726612e6286793211130cbf85325e1ed370cf54c266678628e647c9592728e53c9b95314a2b4298871dc0f6679162225e84c92634412e1fc438b5424448cf092584a395325e45c4c89d20249c9b8ad2a4588b936c0ca2a425e4394f1d447453a9622429c9303194e24c7905d2b4618cb2f44a5172b2022d091065494e53c4488729a1d43d83ca225f462897853a221ecb905a91122c6599e17a17a20c378cf2a49b08108f2b48b89b30c28a5e9260ea5285251125e102618a5192314498cb4a5211292224cca4937132242a98a914224c528d51963245e92a17a3549b89529e4bc5296217a0974944949929e444988678c34a43d819cc330a33c99a6e2524dcbd2d42f49311e0ca29ea29962945883f9726d86d89692914251455d092de10e9794324e6187722e2945e88b0ad29c05397a8898b0da13c6d89112a2b44c8e63d85399e28a4cc338a712a53caa92d29250c5a88917254826453a4a4986193329a4c49789335458a5615a2e4589171aa24c2e4db1332926593a222574a28cf2c22746294d22e354648cb404d7)))))))),
(br 113
(k 0 0 0x0)
(br 128
(br 134
(k 8 23 0x1a54bd492a4c28c51c5554488caaea1c4c08992b24d41592845295315246cb725e35c618ba957274b3854992126a5897922186628618a713560cad8d30831dccb91b1264c42785d32c0ba978d2943594698c31262a634c618932864387136632413150d2f4d408360ccb14224c64b2a25e32d711831a630d590214a914a9788b0a917450c9d0cb27c698c31265b9761964bcdb51429e36d4529e4da921424988daba1c42bdc536228e34d431865b89314e23c214a11622a56509b63c49d731431534bd571490f22845491b14e24cc2996065aea97a7e068a86a28388852e64fd2f122314d295d30255c588a94ec49c6d8548754bc2e93b302c482ca24a921652bc498572ee23c8d89d0652c47936a6942d2b28cb25e68461a8a2ea648a28ba162165891529882954538a2a4c49650b75cca795755454c515590ba16453999186124488c5162284349a91922a52b3344fc52ca925e948d5)
(br 154
(br 156
(k 9 28 0x1b623cc313e29c6b8c50c32d45d81ae9d99d0a65ccc388724ec19750d340c65cba98631453cbb14e33a5a96d0af1dc4198b1362d44f86312e344619621745285b90e206568619b620660cdea7651c8f14f29250ca399b18721d675841261762066749d30ec18ad33e1cd610cb59c678b52ca5484f8af1b640d4b0699972d6348c51ae3445a92a0afab2bd8abae65e4678abb064ad2f04e8872d45d94b25e25e6b82d58330a2844d94912615e8187f28e53c27d2b1a629c59cbb12f2dc6b9861862dcc514933c292619031615944994f09e66c699960f229e4acc320635c458a5196314679b61ae1ae978db0d333c51cb72a54514f37e0cb53dad27e0490b71e4b113e1b5590ad52c5951133616e25416eac95e34cde8b109d32c5d9861a637ac09452b24fca39b694832c55cd31dc43806ea78a7a4e50cb698b14f25c6b8b5aaa5d97328e1ec4c8c09a62f6618c519e8192b0d317640d110569832ec818d752c0b52c4539a61a6a192f0a6508a78771962649f8b12e66880a6ba96e4a81e45a86d18a23c4bb0630c52d034ecd5)
(k 8 33 0x10313a186a48b72ca3142541869b99e4c8a191e0843b98318a2b22a97327e978a708f2dc2649d1593445e8b98b735cb5352206bc844aba28a21cc9057a5e21c2e8b51a22f45895216e4c4b0afa0ad40cdb0bc8ab9525b9a60a2aea32b0225e14310625c618a18ad52c9894f5146d9730ae0db515971435f426252d4515736c2a4c9352c195e13c2e8549620ba408931a62c22b55932c2c2152b2893206a295d0bd0ee2bcbd8ad16e25e57557192ac8a1ace13ec081ad610c60f2a19312ce2c2b294f2ba564398a592634ccb0689575d4274cb0d22242e92b2962b4a496210ebe97632e684a387b12e5e44896525e264574d31122ecc08b29994dd111450a58d72aa16c628a7664992761a6658bd0ae94b1424e8ad30229c6912a224d50b529e52c52c664c396a8885a8c24fca28589523065157f161222c08b7322057a224ac5b86b0fe61c679372be5fcb599b27e51cc096528aae9b656529))
(br 162
(br 148
(k 7 24 0x60425697857a9621c619762a6398629aa6ac46c98a5e6449f88b594aa95b29610eb385d0872b4344731476ac594d53765a8628b711e324ac8c324c236419393564fcb6873262272a78c332c25e59cbb1a235cac8cb1861245aa9258c1491accb2a63544a87927416a438a71363444e8a91862b45b9a61a64bcdb)
(k 9 29 0x12f2d27049588d0952843354914a2742c86915a19a34ca90bb18634d5703ba5e4c897b3225e649470a95f42929789d0f221cab9bb1ae2ec6189b40c34c819b629e274399750a9334498c31a65f430d4932c6a852895961152109530a5344478ad12f2dc33c5b8d534c2dc34c2124c2dddb19630c18a10a8e34e0e6194d32066d8578b521c52c575a512b36cba88d8f250c52843a622ea344a58e21b66285bb5ec682dcd30ae1ec23cc3142234548cf14a36c629472f20e2664bc94746c6599a30cafaea574b694925667cb087918a19a67898a8e326a596719626e694db04aad636c66b1a19a15eb5a5e1b62bc8708d16b1dc369761d8578549b61b6698d517614a36c870698ee66866a8e12a628de1b64dc979531a630cb495d12a4c4d705b98661caf96b2ae5fcaa9672ba3266f4c397511640c6b8d31765fc428a3aba2dc0bb59caf2761dc819a21612dc568c31ae575270bb1165fc8f594c28568ba0f24686192b4bc6649797554c1cc6ed2732d5913a1a60571361ec1a4cf3356511a3069d95918a23c4c84999616534c594bb28edf85793e2ca2548309940c15a66a962866b8af90336c56455d472ca2ca8d8b71655244ad3b19637a6298616721cba9aa2362aeb295f2aa40c6baa6be84eccd0c31b65b97537e24eb394b0c34bc4bcbb04e96e628cf054a5e4c4cb0c335c5755904515e66cb58bb15a4bc54a6e25e30d1b16b08759c6b8958ad52c478bb0972968d8a38c51bc6655914b32c50c629492c25b833d034bc31434ca936c10e9589595a18aa199ab285644588d9a69594f30a51d5314b065a06979bf15a66c33cdb10e3146686292a25e6b83c88d9ae33d5329434c5e46baa61a62d90326e12a61897a761c45d08b0ee35c5b89f12f32c4dccf1862542d45b9a66ab429c84c9972d232e548ba9962ea3247125635571))
(k 9 30 0x4784bd3104452f5249b29e49c27557091615750a632cbc8a92765a4688891474a4b09431110d35cc488d59762d4a19532ea57c4c93f19a55c8181e4bb1371371cccf1b615e2d4c30d134c1cc479620bb4bccb0b10b5164490a1a6e66ab22a69d9490a9ae64eca919718619a6988f29225e81897853ac24c8b9a76152a1a4e1294bd6d14f26e0b1275972e612a4dcc31732f62f641ade1522e83b858ae639a629c8b484bca4ad2549020b71372d4468c30992c4be84c9223145d8cd2922a452d6f1969cb020c1a6e106a78588bb49c3065da5e16e618698c51a22944b8624c45d4954e4b888117a224d511b0959755bc25575274268cf1ae2ed7d312584b384e90a2ae2144a91e5b411a59d4946c3344299629e2a6ba88f27627d112ca2a6ac85b8cf1a635ccf91b13a2a4a49034dc4acdb4e4ca83b94f2765b4398932ce36ca99115544080d2be93a3243243495e2ec5c4b10659113345d8f22aa548b78e64ac4e53b163594334850b12d49f89c8b550c126a18b732a324b8977276136a495517a9b86585d45094f4e4a48b13342c459479352124b513a5c4bb8a48851a45e85a952152c89690cd3245d59546c2ca5d89d1b630c4f8a732a1d45e8a916a408bd9832e622c9f9631a62bc398cb0bd50c64ab2988254a99372743c9611222143a8b51b62c4b28c1a366282842d460c772364fca993729e588a7b124acbe8850b5976b38b3a225b49da72644449aa2caa58b388da965944a8d516e0af53d390cb33c2dd5914b2b2888ac84b8ac96e27c5389318a3542c55b1dc35423c771fc3149515333c21cad0569aaa582dd3929646cc18d54ac16e6b91b26cb50b702552b2d4aaa223242bcbd0ea16a4785b96213eb089c94b28e4c45e961162568c5095354659860aa95e5953917332ca38c917a314db4a55d))))
(br 148
(br 136
(br 150
(k 8 24 0x618bd2aa5ac5653f4dc564db0d15b4674e487f25c59cbb93a34a9a91b2e622cae862897172344df8aa86d8b71fcb5112186ce857ab20b530d6732e0d2b78309aea789b8db116ad84e8ad955322b196d2ce2aa6199e17b4dcb7a5e0579b63454f2d64bc9f8b71162946a8aa98a54c564d719e9c86199612626ea998133a6144195d0aa861a6e624ad8b6aa6326b49594841e53953c60d912360d11aa2d44d8c52aa634c396f54cd996b106224ca95d2ee978b28d110a68c5396932a614658d526a4e46295d3529f8ac8d126a25ebb981584bb0cf10ea381fc909551934bc484298cb19e6057b1551ac2f6aab6e3029c96f0cf36d372e65749a91b27e236a39a629e061b4212ee098936e6a5372e6aa8aaa720b4a427049c9814dcd6b3a51cc1)
(br 146
(k 7 23 0x3ac6796a2ec5e4c119656c27d5515aa58c08eb204595910ee2ba459470ba5846049f9b62969b858c6d98b0ca2e46296a2ec60a92392988a59812aab7833cbb8a752ca38389865fc6b9372a632cb792f59c03d30cd697712e294439932c25cd810b298295987262524979552a6ac85755925e5bcd3)
(k 9 31 0x1823ac4ac5a475982176bb8cf16a25ed5862d95274498ac953524458c52c2a5868b0e14b4856312b6245bd5f0a59694bda501cd6334a908376a5868b2a694c3a422ecc28ad17a6182756954cb084ea566dd370619634dd6d05e98660c9596b36222c6156310659cb9a9e16f2da6dd3734c5b45a9652b6352b79bb2f22ecb598719e34cbf96718a624b092b36236cb996331a5657b05cb0a30a6894b05690a4858717b25c0f2c28db296c58b593a0921a2389ad2f26145389313e22ca59a32a61e56912a09360cb697d2be5bcb594b3862d2a9a9e5cc5bcac8d32d22425c83b94e354c112130613a304956841591144a96f614388c2a425a8529213ac242bd8a730e274de98a9c8b794f4c4254a5a8e2625cc13e3ad5514a2545dccb1921d66a88b17aa583ba7213f29656c67985126578bd36c1b6a58c919656c53d3959c4bd530eb51c2ca15f34c870da36d3912a61c9f88931e58cca94b28e5e4988bd5643ac184d32ce32c508c917a2e45544a9861a6369592c26154905789f30c4996110e60c4b89596e23c4c4a595a06930cbb1aa2a62dc8b038ab23b8b194e12e4d8ad97a12a758538bb35c524aa9a616e64c4d8c32961dcc19532723ad2f08b18624c1ccaf1a626c26c971ae4e45e9b65a8979732f665c3b8ad2ce30aa79832a611b53cc38d314f6153914b58c53d5b4855d06195d58ca7a965b49b8a735657c30d6334e5acb09652bc2d52b0af24c186314b29ab53cb092b604d18658cf64cc391b1812c2b985759d0e6764e69c136a6a4bf9912e66149b96d66453c2d4c32aa9c86ad4b2d664c539811aa302cc96519d4ac57d391ae61c8d9612ec17658d5530a4acb699b1aa594c09732c257c555395a45549599116a61cb595f12a1765e9d62ba584b495f14e9f89594f4c42dc9b939302698b3a8e52535)))
(br 134
(k 8 28 0x16116b2e64fca39bd196695612c62f4588d51061b66199912aa59892fe4c4a498208527e51c4a9493046d19714b5846498957434c2aa52ccb5849a93a1a6438a795d2b654c176a795359cc485dd615245253f28e968699615641530d54fd6d4b4c1869ade6ac5b56916925ace89faee63c34ccb23a49c2f4bba9610a419310d308f54d4912d12d2b6555610f26c4cc9311a662438832caf31e9f854b3a355730b98c930c41961332634628d327e4c4ad9493052f0c12a615e0b71020932c4c317a0db30d4919660b0219636d730e654caca9627e305991495542bd3126a51d25)
(br 142
(br 151
(k 8 35 0x25a25a5b9450ee5e4538c5af620ccf96f1865d83bb1a1829082ed375a4a5825ab0986186c290a1614b4a496a0f250aa60d53125dcce95f2ecd594b1825945495b24a1ed930b72f457c30cad9bb17a17c3d96754c5395e2da29da31531532de4dcad8a9a962a4b709b15e29ca598d0f65b56b35c2f6514bb3722f46b8af296674929ab60c2c2a499228a30c6a8bd15225c730d51867584dd2d09692154d4933c30c968c932c186a995f2f2594b69610c34b4ad8a919e1ccb59255cc17a3ad4b1962dc5792d26e26c64b1e15520c6f12d14b5cc909b64c41762a46148554c6a8cb0e62d4c796d1b69c8539891826344d9613065e4bb95530e2344a927065ac2b4896ae61bc5944da8a28aaf853a4a30e9c8cf1b64c4d3)
(k 9 29 0xc19621529b851c658579a65884b8c114e2bcc79812e62c4afa423ac304d71552dc51460a92b58a4b5a16951c699652da5859103058329256c419932e649ca398d0ca5b56128a1cc699b628a51c499530854dcc396f0f258c368b525428ab08db0da2f4259771362e447973161524933045b8c0aa633c7596316a0a1306b596335413e498b52c6514af0e609f1966b468a6e61860916a586d845996bf85ad852da69436c5d9991a22a424db50f21524a86598a3054f18d2d2588a9841ace6a8584af352254d596f1a2664628b0a9ea5865abe176a285acc12a65b469aca9c8659614c42cea299915e5ec58432c584c16144d8578c30ca20ccc8b116a4dc3043c8a1356664388591169cb02a5858af2142b7857d395cc2f443aa658c18660c328c2ac21cca998915aa581c4d4a9627cde857b121b6d5860b821dcc38b99169c95f594515552622961b6c28772c26a4b98c796251d491472a669854c5690a2d4bf98f19661cb78792f22a6a397b2d65cc989652c234c58b229285781e4608951962a5452a658c2ed6514f35cc797305792aa4a962965a8a581262d4bd0ad30c2799951426ca92ec4a97b2c615ec187b2e63ac870d7a962ec438711aa344569b10ca6643c98332253c5a9792d2588a4ac25b42bc589452ca32c60a5a2a624cb28b511e29e6b87b1d63445b8c325a5ccb68954e452c9285aa72678a49a61963145a8cf1861762926198212ad7849b0668c5256314f1a22d5530c134c5f471069a5a56869ae60d35145887115a6d4a997a0a79764299d5b42dc64a72272b4a424c51b))
(br 176
(k 0 0 0x0)
(br 144
(k 9 40 0x13e2bcd3306254aaa9e59cc78732d2564ae9731621866741fcc6b062a4759a12beaa8c52d666cae98732e5bc538c15cc5ad8f13531e318554cb20c2bc7313516916a5bd591d65acaf96710663d4b3120c18cb5543d98642865afa2b257d450c3312564b78b52d2c085b96b302a98bd9732ba514b79555b434254c5a8eb2da614c998111a29d7315d32cd199730e29eb78ac8578eb5554b2ce0c31d45d9822a6b597d312296a298f24d390cb2d65157f020cb78c55145895553cbd038b12968312a7926a482ec9ca9e5f4bb873296564b48c32a69f8304cb0c196b32c75aaa4d4bf8a5ab268cbb9534dc5645246a4c48b7a5a4d9871a10b7524548a53444b4ad1d6a99852ee5a454d5f09696930a2b454ab25dcb6ae61864b5930855741764794508f30c7331e0af30c678a91766585249399b326a29693126985dcc11272de64d4559c5745ac54d552ee96856a9625a609ab0af63c6596f4dc63c274628439a6b99a332614ea98eb28a9c93f00baaa95d674d586310a67c5a8c15acb48eb24e5dcaf9732a61b334a65cae9a92d25ccbbaaa968c960c5dd7b4bc33a5cce298519657cc78c12b25dd2f306624bf94929e51434ac4926ad96312f149186604cb9a933ac4877149124d88ad0c09864bd2d1495e44a9a305da5aa98a536a4fc0c318257da111e5d99716a5acad86495a17654820cbb1865786f05ad8911e1dcbb1926c44b89d16a714cc8ad1821ec930af2942f56315b2a667815a35cae8b90fe274bc8c5192a99c33663054f1a2614c39630bd1a4d19ab19e65c529bf0d14bc6196e2f259cbf996a285ac49b3a294df92f16a63cd68b11d61a2a9b060b50ba2b4524d72f6a798531e4fc514cb0ea2949785d98233cd314518659c568a52ee2f4c18d35f4524698eb36a5f49fae60cb515392d24d51b)
(k 7 22 0x14510a0c12dd491164fc4784595e29cd598109d102142449861365e86ab1e24a29c5787717a5fd6309f15e10cb19911aa22c4d8952fe5ad730c31cd352aa4c4b695d28a2d44286b32225ca488713a2bc4587712a5fc5e92617629c398c35644bd1b))))))
(br 149
(k 8 33 0x4445553906d868aaa9c860d39172ac866a762768688892a54ccf2be2d24bccc8b5182605430bb52c59452ca18bd19288a4a53c0cd1a652ccf2b288a9206da923351123622c5d89312f16c64ade2c6bf8af0e22b46a83769c949186b78c92e6ab8a912f50ca993733c5bc869551764dca79494b427267b06272b3887139564a58444cf4955d04c557061883132679534bc5ea1a304928ad1aa4e5450679811761cc40969112668b51114b4c889ca5e0c65696705d99e6a9612ba514548a28994c42dd5924a9a888813a1dc6b96b2de6149b99e9c99110a62469833d395545a8b795d4c45495f24a3056516f4b49d88896910d5942e5392962c6a1ab21692b24ecb39631815bcc694b18286a8a53d970ac931286494a794b2aa4d448a1a304b1)
(br 103
(br 134
(k 9 30 0x65832c992369696219c2c4ae8ae9a65b85b89e1c42c45d061a5ab389690a0a9595690d351432cb4af2162b7826a58ab228624ccb13a5d850c2dca9883514618c52149a8b0945494345750bb1652dc4f8c50ce30cc18af4b46485286996e50c338831864e85d84196ead82244b84f2dc25cb117256c7b09714a2a49914ab496b102324bc95711a10c508c516268c5b89f0c65d4968832ba176c18a71865bccb4bc5cc51469854ab2474575492aeb2861ade6ecd492a1966ccbd981306494a293716e58c4b49289d34cdb0b151c4b45dc5645da4a2dc9d98112555d6f16350c2653f16d2ca4fc97a360aca4a979752ca324bc8952c6d089294365c46caba6a4744bd4505ccd4ade4fc5b91d2f23252f28665c5bd456344bc515252a64fcab9bb1c416e55d6528ac18565250c32b29693523a515470612ce58c525252762ec3895d28a51cd88792cab8836caf19723a5ccb728e5e5690baa3658c1dd5727e4ec524215254b4475690e265c50d4519416e0ee5793b27eb9892a86ad84bc9f96224c4286993b2dc2c5430b708d87b594499575cc5387724a36caf1636ec26cbb058a86a38c34c45944282c94251d8533450c594d312a51cd5)
(br 136
(k 9 27 0x1690b52869b896ac22faccab62624dccd15560c5758918612d5845aa5e2ba58490b1626e9a8da98b28669448496aaa31662896a6228e484a5b32242be9352e44d5390908c912d0a493e90972ad86d92120450d891594bc2e5730b55d4618cd4944dcaa8d133240c669470cd244d29950af3141cd7512a2b6b686509bab64bccb89b2e630cd399934a65462961274989355e428e969352964bd1b0cd15730cd315d25a6a89a83c9aa2d452c69a6e2048d99931a5a4ca96309f92a4bcab94728659ca5aba2242929895b2aa5e49baee0b55558106b96318651d371aa9684dd2d292b081cc664814b450d39292574448655640b52645d8894dd2511b2ba1329b9571354fc5cca1a5e29650d3905a49b3025b49c8490ee575352cecb8ad13707b5cc5913156c3489ba5a2daac8968db4941e4653356506d9a64b4909a314930cc18652b22769b8c52ce2ec5c8b72da604d333e35cc589316b55cb38acb0630c90aaa2aa4dd7b0b50d35542d55958c4dc6195713222c329592545d4b1a4a12d2b29d92f26ead8989493025b4b49671a61266d89540c2e49ba8e1374ec5755705ba6e574b9a8e668698ae8954e4d51632e656c8193b25e52466a9625e55ca594746d6f)
(k 9 31 0x4dc5952f0f22d454ca28b928e554b18b52dc2ca2b6b0a8aa18b199a4bc388c519622c489472ae2b4578990a624c771a21e4c18a929630cba9431655144aa36097ac2a28b5286928a484c92d12a525372f22aeb48b94c428a5494716a6a82d44ed8f1cc26e16c8198d2f230c730792bc5d8c524c3358311b1242ecb103b19aa383793715c2bc3995732452ca39722e69789b9b615e36c819961720763197935a4ec6d92f14e55c4196f2dc4dc589aa9c82c6aaa6e20cb398f2f626ea488da5e236494b19772fa2368e9450bb6043896715aa98b1897a36a581368daa62b5390aca6e55d3b18326e65813aa293b19697a0630658c23a5dc4e9761769684e94511a2c4bb93b23a5a4aa85731616e5c86054546c969492bcab8a28b920c1cd2f2244ecb511b25a4bcb78b126e13e298b91b6254408928489962c473065274c98a2b165dc50d3b0499763b8498db3341065bac60b72e4928cd1222c44a8f616355c979431725ab0a2aa26e4fc9da8a64cb185da364b4bb92f0c62365a9a225e25e6892554c09150caf0d155c5d8a511d55463d2516227c27d770af56417663c4e93b1cccb08e9269683da5e09794a9695524aa98c192f286318db0af12d2e48306d9722dc319a931246c5489d2d4ad05e4ba8b51762e4ad18a5c4b49492b2664aa88550d0356d21052ca396d14eb28891922443293b2ce58cab9692aa19aa488da624851d0a13545c9032b25745e49096116560c488cd30a2e46a93151446cb0a5a2044ea6a05f5250de4d4b693b25e4c5392aa09354c5953752454c3295751c4bc58d3135451cba92f5144dc4e51b2c6354b494510a5bd61155147494db0aaade1e4c88bb3062c4b92428e95913a224d3)))
(br 163
(br 136
(k 8 24 0x6690a2b4648c508713a5b8bd2b65389529625c5d4264cd0cd254568d117a1e4b495d2b22ae699861a6334ae8d512e8184a91e0bc8cd296618b92922624a88b1aa538669a62624e94f3042c29a9d60d3494b091b2ba274a493512a3ac890cd23d5330ccd5945289d0d22245c8c513155c6aa5a11e2986699626234d6b0a99854b53f12d11259460aaa584565430b906d54c9b8ac8894b46a8eb2c2325250cd2a6a4856466a4aa58a7a3625a4c45e49c8a71121dd811d653c8189f4d4bb)
(k 9 35 0x186b08498a15c4a496726246c4a8b114909c8cd29cc32c222c4e4b09b62f45c8d50b723c25c870cd40c26e6d91b15a3545c88f13e56cb5043969594a495717a4b452424a524ab8a728a9c9a554ccd19624a2988d8318c32d656cb71aa32c6b161272418a5a4e1273354312d0f25246092726a27c65a065d85244189b20653cb49272ec668db2a424c928832e658c4c94316e32c5c8d5065255310c12722f4334439992ea5d93112a46ceb060953153334a71b626e2b94910246c4f8b92c2644d305489513732cab8d5304355790bb1824883549ba9e17c4d8ee1823f84890e2dc11e9c8a92d4328a91161c53918a5ccb29552764c44989b1321aa4f82c9822dc5e8f2186c596313118696820cbb20626460cd52ceb7832cc129c63c9b9732c62442b92530650c2d49912d306cf86aaf210e5482a4d532c254c1aae186138b0b226986a92d1612d44889c9821a64a88906bd392eca914f5a45e95b2aaa98618d32d253c23ccb0d34b45e95b46c30c16cbb20634c5aa921761764985d91e32c1dca49a640ccd0a727230ceb0c126e19a5b96b19640c5a8d336c12e9697258a3a24a09b9764949a91d1528d96327656cb996b2d22baa1a921e460d570833544a8608b129c194cb0a996230c629695844c5450bb52c2a65b8b294e2e453ca11655acd98bd27655c2dd730a620cb189b9832eceb0ab89324e344b112525a24c2a8530ce6195d10a244438bd1422946485b9962e4a296936d0d016e5d99a19a6586692a176ae9451492a44d4eb0b11d6b0860a962c255cdb434568d31aa4e49d15d0515530a6244cc9972ec2dcc32865ccb1a4a5a47589288928a40c339632764fc9895206897632d0d28a4fc9393b0bb50cb1903186ab8a19321966d886ac23049c8b515a34d59))
(br 98
(k 9 26 0xa992516151428a49d1d162cc8a48b0a8a1c43c93f14ab889baea2745dc9f94324a25e62492893162b08579d61869d875a6e17352460a3a145304b18c326e28a8d9ae0c15249943425e869b60b528a2c692a924fca79574d414ea491d29e0f25254509330c2ed35206658494cd132aa88694f5743044dd2f19636c92a5a0c1434d512a4d4c596d34664c9793f2a68d937038aa6514770da16a4f8c313736c23aa48956a4818a18655ccae9550654b46a89d4e41854e5371390ee58ca79814d44dd6105da9e2c253cbca6e4bcab8853123057524a09f1824c8969810825844f96e29caa8d712a4bc5d8693125e48112d2241769a94346c6aa220eb494524d719653c9d8bc89da928e8a290d49c52c4756150c50c8ea5e1766496d0a9ac225ea497329e36d5d0a1a92324a2a3628a5e555058d1d1624bcb3975524cc8cb14940cb2a5a2e212f26e50d2528a4b50d1c4304759aa04f1b66b86699640c5a9322ba276085235452bec497714318b2ee4ed890c96645cb2e6e4625ad08d849a6e5792f0e22d51d1492f246c5c98230ab6850d79292aa8c1b52286b186593740c6055309b9835ac8da9e27eb98524a9a3a32c555252ba664c187926e4fcba93b0834bcb6a5a19d25e4492d2ea50c6486529eb8a421962ec6099513a3341ae40aca524bb91b25e25a9d96d0b9194a78c94455b)
(k 9 29 0x12d2be53c5dd2731e294ca97d35a59c8e8d52da59486840a5e1792cea2ab25c4b48295452e2354c796521a474b49594c42dca591b2d25748e96225e4c5550a792d55c6b95526e59c4393f2b232e8694b1592ae4c4658909ae5944dd932de30a21d0d0cd3ad250c9a42242a7b6611d2ba5a54f11228ac283354f4344b5772ae242a58988968af64c5895d2e2595371214fd1b14529e2628689fab252464ac24981574c4c09673364b48e8cd5143189f1aa434b296960cb884fa6e126b08a59622aea486ba7ed183b844896a6e4fc8f13f4c44084795a2bc47457a3615eab89f1cc1262ca9ba9e2429f84996a68ca584dd4b49453c631aa30252d5509f1cc4952f1a2525110edaaaac89d3262b2b289695a9f8eb1825bcb38b132a2dc8e91b1930a524a25ac291112d5d5491d697896ada574bb8b49255146150d1aa25a111564bc8c91d646d3f5844744b5212f25c4b29832b25845951153c4b435e90a225dc49995312242ac844a4a13a5e5cd30a2226154f12d5945551d06aa5a3028eac21814855d1594353754c11249cbc9532d26683c86890e5e49f8cd5144e82757528a988b52ba08911e5793136649c24e2d65785eabec48c493e192438c2b7e1275acac8872dc27c5b857a6e8e9575146055d0c795e9784bc9754c4bcb94842ea654af2e2594b496d21a4c51b11d0aea42c29ae514ce94926e2e48d98f2be5ecab9712aa9098d27e4bca996521a102668a4b022b2b49313046a82eaac8b52624948e92706b85ba4e65a8a2e48da422aab4953142594ab95a0c92d298959159524565455842b454cc096d5544e9573325946695d1aa46cca8aaa924c4b0a22a1865d2d30a6244689699a54ca496724e51406589f49d6b514af9bf35a2d4aa96d1725c4a9937175444609491114b44444b55353cbba42286588525272d24c51d0cb286ab84b5111112caaca7e2ca50ca49272ba2b4a2ac235503)))))))),
(br 109
(br 128
(k 9 37 0x13114d254c497d34a114b68812921a4cd274a993b2dc4f8910ad47c448991a25844e58525e0478393344593313e26c3f8a32dc249751861643c89d12296854d394d42144ea5215a1b43988d122a88574b711a22c2f8930de16e4f9950fe21cb389ca6e20416e3ca5219a0fe9688b5944b8952842b4c909889aa5a61a0635c0ae4d4569a66785699627214d214a7a5252cc495931a5c4a4896aa225aca88930215a4885093229eba84b4cf1d430c2249d1324a8d713932c4684e84bd350da30ca493233cca88d1124aca59855844a41a5855a425a369292c257ca78cb2b252c2b54d2e2254a488911ab283f867a522524e95f296564a48890ea254d119204d94f30a164b08770f640d3710a3c9490c32845685dc954cc9698b0b4b0a3489b9925b4cc99a25a14d29e4cc68a6a32c498350aa1d4c497727e55cad93a09d30c508d31a26143a8da52434c8512b33c53cc912b54425d31122234669755743361920ae574c316752cbb9311965d49b8972069a98915d5a49d11a12a1a4cd2cabe95e26e15e53c4b9752ae4fc9b89b2e64bcb7857a061dcb095114f47c9d0812142bc8d1372441226589c95d34c688852064fd2d04ea5aa98cf5541025b98a11234c4bd2d102574be9532de2846b9031922dcbd)
(br 103
(br 98
(k 7 28 0x712645c85f1422543e8510732142e8398ea0e22b8328d22e64382649f1acc282b8c6276418b2b0625e8183492613e2984f9552a260cb79612ae4949b90925e58d070670864cc3187f4acb51960d24cc6585b0a62664b8951162244c84090615c5c96e1728e89b)
(br 90
(k 9 25 0x7212f25c9d0ae35c1e48710341c07718c68879424b70ba2de2fa4c49d1c40792749f1cc3448512a2b440caf0aa89d0a89024d52d5843283989125a5689a95e254990849491d4a68795640f68489715a214bc89910e498c58ad14d4ed3904bc9992b5249f91f0e22b49693a12d27509272272424968d71a220c730ca4844c9251a48e84288112e12e21d391492444c85093e2664a8999ae0e6498348791f44fc3486312611426495272344c2935312484ad4dc6041956714212e849070654ec2993725612e1dc9d9370d25793110762c4e4d709f2624dc958498d24381cc7b1ae27c3b93b1161ac839af256285630b1ad64accd8330ae22c978c62c62663d86b26a4ec4595f2dc58c9885f1ae47cb58690654ec9790615a56c8f93f1634dc398691374ec4ec8313b4bccd8670ad24c2750711669a5226e41c24c2788b20658c418f612641c3d90e1322291d04986e5091f0fe9a93125a4cc9f95b2724ec9584f2c61ac58c8311f21c299032de4dc9f07b23a14c4196308a4dd571071a620c99a5e0735cc9b9573061ec428d309f40c5707b35cb9)
(k 9 33 0x292b29850851e44d867085154418ba90e4a416e968da20e458ba9260989725bc4993aaa83d8bb88b2dd3509b26a3984e8ca09b30a5c8670521644995a1729283e8c207926a4e9490e6164ac8a124a20cbe99a0552dc9a86522419a10e5693a66c458a12644d44e85725c2dc9b91d25456c949512aa2144596f12e908429222668485ca0632c2aa9684d8bb8928e65683492a32e6043ca3a2ce9784eb1225a3283b8b2242ac89f88726650a6e2661a54905725e19ccdb164242748905713a5744b8951374cc910730ad2744a869a6a62caa86712619a254692644dc4e4a496b33262cc998124a6989213f274aa8d3132564c285949a955274ad312194928b4a3a13ab0afa26e051575333441262ca9993a624c28d3112194594698b1834aca2244e4a8aaa429212b4272c28951594b49893b12d58ca58970d2154a109893a9a9254a45849693940c55c1323a90a47c3455507253466d290aa2b440d211122aa4e84e88a25a534651c725a60c949392061128ea6a31a485252e4af1372ca08525a5b99a48415d550d31542dd2512a12a26c69206172498b29162446590209927226e90993206284c595e5744e5292c25bc16719c43957126578b28d25bc3e8a11164e84992a26e4890932425e52c33826d331cc95819c57051274d316126ebb8398ca2e44ac9b9262f624c448a110a5f4b192e1a6848a5a425785790e112489731060af1dc658b90be5bd0310241c9f)))
(br 98
(br 94
(k 0 0 0x0)
(br 96
(k 7 17 0x132274971392e4518b913c2e599272172b6883a5626e9489cace12d19d331072ce3289c92913a224770a320c20c3290a0724a42c805112424b692e4f84ac4293e244329570fe54c475072ca32c1ac9d0ee25c8d0990c612f28cc99735542998124a08114d5312b242256b194d2664e84c89d2aa4dc31a5a08b1351f0a489a18c908ca0b94cc3709910a2544b86309a4181c8a990625a2989992a1b49784e94d18c4b4a316f29aa49894a4b7)
(k 9 33 0x11d544c325e1862784f812ac0a7254537107264c18aa89da7225cb79892f22729693a06224c4dd492f21b5611b106953c9295125e15c1498123a1847f0c30c315cd70754843324fc9d9511b49a89504912a0e44b49d4e4a485d1511446649d8e63323a83492616e90a5212b08393a5bc9c9330eacc8991164f86b12b0fe40d6714220c2649b10a60cab9725a84d4908730a24cc9d24a4742c8830ea24ca98a120e2b65a85b8ae47c468690852d64bc928610da4844a859272474c084d27e2344989b1422d47f3342649c91d25a59cab8730ee544b58d73024844b86187332e47cad9332aa1a44c8b94dc45953252b681369b89ca0e5a95710756c4484b8671161d4770de13e3f81ccc3116234d719a4884e4398990ce4841c89493a5241a48faee1324a56309ca6e8e81449f06741c3887d10a26cb92d44840c69a99a214a896d1066048e8972dc8702d64bcb79572b6b09290ce214c496a4e4b89854b44fd1f19222424d791354744d4310b223e9085ba925a4b68b885aa9223e9a91d2061ae27d210b25e4b488d19222458d2953465256a892f23e594468951264ec1c85925213e248494b523e2344a8550da4cc94b3253c2564f89511a5f4b29556042649d1161c40129489519a13b334991725b8052a68394a49b98d2764bc1fd250b212446a421255445b89d29e508912da1a425c2dc9f1166e44e8992565b4ab827e4b8630d22de9498519a5ab32252554c192b2da55d8912618448a5a0c6535691212a28e866a0609a6589b1124082c215b1b4714b44a4bc92a2449097d29254452c39a4a25a27c4b4b7292508a78c2a5252c4a951292484929572fa4b8a489d2642144c8ca5a9752da47509)))
(br 143
(br 78
(k 8 22 0x7b13908932e6096e20c668a494f151144b8869aea5786984089530c648cd1063e84dcaf24c2dc69a0e0ee5246191e15e2b4479222e25d52109316e30c3047f07d34c41c7309f3440865b849a6e578698c993e27aaa09555440830caf24c3e8b91532e61dcd11924384ed4d19222c3f8872ae41c479832ca2dc318cd1063399a2bc5b87d29e2a6908438e63369493b2621449b88905799a5cc9988b3444cca99922d24e4a107d2e42dc9f05799a33830c9d8672ca2dd3926e4c4b50b7545350af26641c9a94f1552dccb)
(k 9 42 0xfa18641933304304d30af1322564cc9f93554c1784091617cb50b913e4cd9708e12a3384f90e1a64a4a594223427c41957102b380f6439572bc730c30612bd871092525bc3184d4b730c399870ce4784387329e34d0704196a5cc54cc11a69085c99211e4884ccb708f2bc4899a25265823ccd0304532d2494572425449a8b51a60ae648cd1321d452d2907b0b49d8bfaee5ad370952664a46713e2e44595e20439883069caf1595dc1f86f4dc988b90af4e434c4f0b627c334732764795a2ae3f833ae60ce9594f1291722d44289141c34c14f694851372cea595e4245a9351225e823cd328415a3344c8732bc9084f0c61643c85791e0e25e82143695a64c3f99226e4897310220c3e85e9722844590e0ae1824f90716ab781251b49487913e4787120e698bd12a22c3f8c910e53c7709f32c9308509f27624c9f9870ad41c43a524cc0a68a62b8670ee1865b8a5aa21b4af181121214b8a4a1864383099629a9989f0c134c6886097a9b83089920415e2921264a89f4dc838770c2608d30b72643f8870f418253d2910e5f4bab260b714b204c11a28486094f2121a661ade15e5081b4254bd092578752120ca609071965bc4f8c92564cc5092226e18352c32973326b49573165f4b7863106284a89252668e8948770fe2789989293e34c6191d10e5c8618909929a8428d117a424458cb2de2544c8911cc89))
(br 148
(br 68
(k 8 30 0x16360c3e8bd2b6908d115a2542783d31a6dcc9890a564bc9d95d17b0428ce2193aaa96112126e54caa94b5344ac0c360c3595b55460d634dc9f93306092e4853b2fab482765b87b26652c8512a2566094d424095274c316e2926149787d109534c109e0c152c4ad5d1923aaca0c34249b9071ae23c4386096e28c9d9211a63084e857a121dc658c914225c56884aca28c7310919429a26e60b0a5f4c89672c2c08b185e94d2c255459d332a22050917209f3045b93710e1cc4b8ad2c2c085b90930a674c39612aa2e4978cb0b2c6825cc128c4fd5d14b284649494940caa9871cc319c498d330a0da5187d09e25cb28574af0a125c9593366d3505a5372922f4c48b4af226e1a95554f6143297d304c09332761b4509091555756f)
(k 9 33 0x16f4dc0e223caa92525a0ecb295a4ec1e90a6195b0ea1e45c89b1372aa4943389516a16a9589b2f4af1160ad34cb09592b65b4a793b0b622d0708f0532ca2d42f8750b52544ec8f2bcad9460d2af86989520e2f46f08f20e3f81ccad13620c4787f1a61c42d4952b622c3c93e13627c5183392a22c3e87142434c7708325c2544789693e4c4a485cb4a0c6bc86113727e54caa9492a292817a30d3715c408b92424c4a487d53419c7f08f08f555071212124b89d94d57cc10bd0b512e6194204d87114634cad1bc5c94b10254cc38951422d43b8278d32be4243888b1424e45787312e1949f11e41c7b15d1722f49a87724a4244a87d14241cc909f0812b4cb0530da26c519a51860f24a9252121f44089710e284d704cd4915312e61d4f25656d5d15b4b4574b704baba4b59d057986b081f52115a4bc0c85783e9a238aaa1556a4b099d54424c53d2d336b4860d6711e1dc30d0716b4dc5b96f26656d3901ed2d5945548398684851963212a68144498670fe57895a124bc790730584c360c4f92f15e4acb511e16130c6509f1d43ba7612a23c3f86112d2ca999551461cccb04710624c9793315e29e8394d0ea2144793b16e5c825e909391a40b7255790ca674418ad16a5445e56331a1c81927612436890a9229a5c85aa5a6084b8b514632c5c8870574bfb064ec32986524ad9371724cc6596e9884a8450810d2bc87d322524b09310da184554710af32c24d5d0c12423a81919b1e45552d1a21a22a6424c319460c9d95f2a626cb487329a5249889525666c499374d407a9a83492a1d45b89b0ee344a1042a425cada09ca9e5796334a654278732de21421d5d2764c45750925e41c4a9921374b48395f15529ab68ad907316a992116326ea49b10a264c9c896a6a2aa4989b93921c41d3f04796e2d53b0931829899b34c9d))
(k 8 25 0xe1a721ec9524a1d496a6e1822149c9722844890903694925628d372d40c123a5792d142525370af2e45a9092de5e97309516a424488ca2a24256101d89f4dc5e95d0de6982a65c9ae3f828c9f1722445e8612042047705e9464b81e57f13f11c4b8d30fa2845184d2de1fc3b96133435c669960492d4424670fe40c6482880ca425612a65a56526a9692b12a1464989f9353244dc6709ca62be89689f2d4af0b51a24d4ae9a62924dcb909725a6084c4a695326e2bc658645654b4978675a41a6aea92292a884d0ad2d45bc34af2175335390968fa60896a122e4b72742de3049d26e5643a89717a5d48e9250ca2045c84ea0642489))))))
(br 129
(br 103
(k 9 27 0xcd5345a92d274ad95514959c5756d2f22ba648aeb160c9575350c55a40bb93a264398af27697ac2315510cd2aa14eb793558c25d8116126a69c3c97919a5cc838c933262cb195b29aba85944c85d9753249d25a624aa9692929889684b49d3343352f194292335610995d4649812a2224b48a526aa5817c870a494d26a4e99a59d7d12d2aaac8b6a721123345aa424742564749896a4bc1314bc5bc95897484a58872725a93f112ae8ac8b7a424fd2d1752b65d8968a4a5e52c52d1d34a315330a5a5e57d351391394d4aa96d2b216aae897a5a605470931761ec2bc8b15525c2ed1d1354b427599085314b788154451cad897a424ac98861a6a4e48e9a65c827c25e9694a5d85daa24ccb193b09f47421c9312f25c2b4c3296040ab243843aaa62cc086915a4ec999a50e252cb185ca3a4d4555792d44e44991d59c6281d5592c22728e85ca5a134a896911232c629421792d45449c97656c6293a6a816aa49311a43c89c93b26a534418911a256caf052324b49590b22644495114a47495)
(br 61
(k 7 30 0x9788f1225a4a68cd0a34b4334a71495845952b13134c23caf30d0114a1866892111209daba59497986648538952ca1b43289711e25e57aa216a08f30ca58d10ba164448a7116578cd2425686197a57c25e6188f1ae4ed5304049d25a4c4459592bc6997d26e6586993727c4055b1823545c8eb)
(br 144
(k 7 31 0x27464b06234c48794dc9594650c314c105e4bb4dca190a524ae9630d747410ac191e1ae568aeab22922eccb09aaee564ae87f2ce52ccc84e8cb2c65b4a48792b22b4479865794d09a8c115e9b8b94ec30c43ad62dead9a72be3ac4dcd32fa26e0c531a294a6a5a4e46b95534e55cbb2de52c9d9a518626e979351d6a98524c196b2e6194838ad11e56c4486ba8652c2753b2c62bcac94d12aa88619963ac6995d0c54d4a7)
(br 128
(k 8 28 0x9a826a4ea5e534c32ca2f496aa215529261ad212f1a24e89792d3062ec3b8d117a325372bcac8628c92b24289a96a169176b0aba29a9c89684a95e50c9f92f3344b53301e5752d21466684aaba4b49a98698827d2b25a5549a9a61394bd5f13519a6044095d2a226e5a46984098a3352d0c334428cc9151584528bd266a38b7866828c9f2962057731629d2f2be5649893932c2d49a860d2b2ba25c4a967274a184ed354dc4d5652aa26a5d4aa9652b23444aa7232c9995f5f44c460c9da6e6b86189aa5e25453d39276574499331aea9895a6a9c94f2c6674d09952c26a4b889cb325f4b29911395d4c69812ce5a4348893125644995d1ae34cd5)
(br 98
(k 8 31 0x15525a334ca99f2ae4cd373325bcc598129e32c32826d2f2049594d23a2543997d0518de6a93b1723066b95f09554c2fa5845e95e1aa2ce4882da31aa24e94723a2e45e9466444e57509d29ab788e96a06ba6e2f43f92b0de1cca32a65bc5385193a2045aa5a23a4ac9694f26e669860a32c22aa5a93b4bc2da97867122194c10a311c5bccca9e23abc897a660bb4bc7712f16a8385d94e17225e6595e2729582dabb8af1af30c594b68554dc2bd3b4bc30c9529e1868385acaf194cc85c97a2da9589794ea894d27c1511125cca987f4bcb094f30c14728d2f4e44bc852c63345451d1160a730d4d04bd5117a26cbca6e59c8396b2be4eca996112e50c8e8b92bc6093352c35c4a89f19659d5b)
(br 149
(k 6 26 0x2aa55c6a9614bd352725a4bd9731322244997f2b253cb188b60ccd8eb2bea88b533e6444a967296334bb93b)
(br 157
(k 6 27 0x47423a619532862bcac8a530a2d4a7296554ad95d2de5443487923a2d44e94e6249f9633265dcb597f28653cc59532c2354ad8af272968478b934c7592f)
(br 175
(k 5 24 0x23aa896916a2749997624cae94d2de254a98cd2964fca484bcbb5dc51ceb0bb50c69899ab641cb38d7)
(br 93
(k 9 24 0x2b63345393913e27eb59c93426346594313a28d2d0564b51595557526a21c668baac22ca408669921a44d4b90bd0ad2245a8a11361aa224478519021ac9705e986b7843aa632c554224a313662421c519356d42996b1024f860c4d0f234cb909f2741865194e14e668b68d250d2d15b29a26cbc96504d564b595d2a64d49995728652539051a5a69c564cd1964fcab844aea50c4b53326a274bc949192534b0b2216155466b3ea38554568c113a2e44f8751064cca30bd2b22e4d52b650d511394d45e8a116a55ca88d113627cb094d33e5e42e4b48c117a205310d22b69c9332a612625c4f94d09121cb095b1354cc5e8669025eca98cb53ca189aa923254747414e66cc293f2aea495318750c4b4448b9272524649594dc1461bd772a62aa3ba6a0892c26648eaf25a4ac8619826145c9aa2ee1729b95a09726c448c914a15c2b48716a544544aaaee1025c82deb5a923346653532eae8ba8a316a654cc8a50ae6a8eb1555649c8689552ca564d99951065ac1bd4313a2da9c88916d32ebba5a25a25a538448a4b5215c3491e2e44b4b50b490e6a8a9a72272544a999b306614a1b5e1aacb8c94741824ddbb1a94b4366b997755467d6b09bb32298b2b5e13759597135584274c912d35e14c8ea8626e5849aa624fa8e10235426cbb93e998ac88709f1864b8a897a5546889b8a893a23c7715129c988a52bd2f)
(k 8 28 0x13a16f08519a2f42748386525426e668aa5749f8a9a7226e9a84eac2618b510622c0d290a2629a9861861b95714215c528b54bc2d42648393a1643b88121c23c5a8ad182668cb34c10730cab89ba62604c123a21c4996114a244458b50ee2f821c619025c93329c2669785ca3a4d4b091209889b304a7296234279532ba4d48e8b9142294568d10d621c4f96125c4a93726623a609310915844b4932722ea428c91161dc4d86189792a4e49688b1321dc4493311a1549d0c92f4a71721d4528b52ee27ca79463554715e12a6b8eb))))))))))
(br 104
(br 93
(br 154
(k 7 26 0x1694b4af8c926650ca591f29e4c4949490d64e863d6d25a9c835447b065a89c95a13f13a16a4093119253d47266518272c196a4a44496e16d4e496a5627212f30c9d2bc292272969331375d49d23e4a4524b50792844493e0792f25ab0217351c9b9a62ea4b4bd03a8b51122757713e4dc4387930247427d6d32e0feab8cf25e50d21043822986478b5256164658ad15e2dc47ca1a724cccd)
(br 170
(k 8 20 0x42986256274cf20223cc31a650ca9a5e474a385b5532e29684fc9c92b0d6224a793a6a867a1209d25e4fc770c64ac469460a3aba4e52f14752c448550b94acc090927c4bcb718d1125e828d2f00d54ccb89b9a6224112428792f42a628d29306b785684f90a8f8a98e610a5c896857a5e4fcc316b55c30c25d2908550ccf4844848482dc9718623c2b4d308133c4f90a51c6a85e8448b913e0946790a26c214ad2ca5c495a5a405591372b64bc4bd472960d327d291292925e85e8c224252d431060612f4949461a68083b8bd60c23cad12117a4745c94914928c4593f25c3063b93a12e6784e58316e1cca78cf55cb5)
(k 9 27 0x16d26e55c5b99556c2244dc4f87316121d65262ac8424ac96a50d710892f45c43544fa8e4cc4d94f16e518b88ad9714bc6f13f26e5c4c308510650ccf153272c280b2184b4aca5c43791e2043c8a10e646c2a89d3341744497226654c51a5613a2d50112f030c8554c872726b4ca94f15329e4e49999d146aca520a493a979432561b4a78978f22b4988a7a525e90111a4cc989391722745d40d2ca1722b4c29a64ac2b69794f55c15b21d2f2bc5d4a38a9aca1bc4f92e12e2ca1426996e4ac518d64282eab08690966545194f3165f55b2a62ca969011421cc2dd1b2564cccd09ca5a29e9492b262618619290e64cca199e0b2a924e867a1250ca3a9610a25e4e4712c25244092d1492b2c784f972027a52bb93a2723c823cb725e27d311530c24b49c83a93a092b084e972439812d428c28d432b21465652912954c4e50126612930c4acb753c16e5ec6788b2a650c8d93360cba8cf9432ee5852f51c0974bd2d1c417a988b720253ca192b2da69cab9750f251caca966aaba29250c4e58313e4fc574574a4a524fc9c96a29e5257516d4dc33c4523e908ba8698978979494e4a5a8e1cc8f897a662c29698313910e1253119e5a85691a16a5e8c909c8ea524969722245c44e52d3541723553931a2245192d61417556cb54851d)))
(br 142
(k 7 24 0xcb14954c1d4b92d4509090a1a5e6a85aa3603a96a908e607b15a604648d55e49512132c2d48b13226c1724e4b51425842a8cb1362b44c90926aa5822caf094b284d11216a19620d3921232461186678a999a15e59490a5a16e698a3)
(br 105
(k 8 23 0x55494957286194b796520215e3d88f99a26a19a80852912284b758cbb93b1161ec5a9012924e4ad861a5a5549488954c33447c94986a38808cd59c2de224429312765749d2a62dc30d1f33e4249f0a3a5a2642dc9c9812aa214b790147caeaea08117a2344587b47c4f8f213a2eaa383d99a41cb391f4cc294969392a61cc5c8652924c43a85196a4844e4b7a3e335590ae8c310264c468890bd16a2dc850fe5644dd094a4b69752621e44ed2113b4e4669354bc2342144bcb54a42b2948ea0af4047f112264508b714a1125e84e9724c487)
(k 9 29 0x27d2d0b952caa88520c274970c2124d49992ca62451cba95525a9c89988507b4b4ab8e625a4d5831072aaa485c8751a44e45541cd654dc1743a9721062184ea662aa3591b2025784bcd52b24844a8891320972d5371725b85952d1354cc9b1330c6272274a59212924189b4242848d89f1362244c9211022746485a92d2e49989522ccf12d027d5512b4249996558c9696d12a664b493933cc184cccb4bd2905547315518d631968f88f9013340a64f87311e46c378b70f24844e42044e5591e44cc1e4832e44ad211c92421fcd9858d4b25c2998725e4fd290a18d64ad1b09725e22ca18978924e43b9330f24e8948612de46c4e9332b24844acb92ae528a193309f20c73039a521844084e906594c18792542c228690ab60f64bd4b27e31699899a5655c10e4eb0640413a438795942749513315c2663da365785c89d32446ccb097a364a4b293667894a123345eaba1aa27c408b913a4242dd2915747c9092f1922b43540d26a91b1334a42daba1352d47f2aa12e4e87311a2644e49495a2946483597219e8485ba5a2aa8f9211ec5e88911e26d732a609512d4dc0512744ad0917a4b55d08a1549a84493b2965643992f1a54dc3593f2562f4a4a429484e91e2baba81d95347c10c25c6c44393a94847d355942249f0b21a4655092752b254c19852864bc2752d0b21242247b11e55c850895842b45d1322525e859496979092154478bd4dc2e9611e5550cf1122751b09d334af0a794316e4e48499d2ea4c4c28bd4b4a58ca51cb784486692a5544d42b48732a25447947274468bd4046a8b930c2844c88f2723341921122543d94b4a46688518321c3b8992bc21c4f87f1025684a465aaa1e44c88d192424b28854bc9d09d57cb795b1354cc404b728e2f45c8a51aa2d4a3))))
(br 94
(br 93
(br 151
(k 9 32 0x11229694aaa46c6096f1551bc225432622b2ba90904290e2d4b48c92425d46996d15326e2d4c5a921e4508892ee2aa4f91b2b2a882a26aa861aa699572366544ad6d14326c24a9f84fa865d45a95525655d53262ae826ea988f15e0ec8708614c4a559053aa6398538b513c3c96f10627c2da84a8646d2d08d86f524cb9370a9b76a18a9b0a3243c93147409b2155311d50cad8cb1aa62829d37056a6e4947325624aa48972ba46c8e839e438634dc5a8a13060fc2191b10629c4b9772ae65cae94956c2996f2621bc7713f286314ba91d2122529292d2dab988e9552364aca4a6a04290eb48b50ba6749a8cb236354c18ad08623c3785a8848892524f9a61b50c64389f29c27c5308709e2b43c8891aa4c5430973ad4708309bad26752914b18ca194726a28e2524248760c29ca199b366284399352ee4fca489b12b1364d4a487718d5106f46c4a4b699b30620c8f0ad3aca315125a8088488726c2983b89e1544a52d0b21c46484d98212926c428c114250c479061351b48488522420caf09b3ad5313706c544331531e48d813c44a86b793115326e50cbb93160c212438851122529087726a46c9895a1535744a5834ac25aa994964c2845794715a6984d8d328635d7315118352c9a9572e6236a383b81e08c4b84f2de27ccd8eb28c21c2083314e2944f8c915e5244289b8ad2929084f8f226ecb8b52e626e518eb56c525012dc05f51cc3ae635c578b714926c5256f0af60c2b5531252364fc5789b2decba6621207aae895ab22565a93f2d22928e98f0e2212475750baaa2b68c289b50c0daaeae64c40fa9593f0f25e4174892e61c4a9aaa24a25246c4d90a6284388918f10a4ac9f8af29c3888f2b45646ecc2a524fd2d04914e1555cd2933a0a66a84d82e92e28c2788326e479970632b44dd1b51c4b5010792a22b49892b4d4c3)
(br 144
(k 9 34 0x16e23c8d9571ae0c226c6296e9a97524a224608250ea1ae4289291617c1126b8c123c14ca50b73243257108b0ae4fca494356c424b51222be2dc2b8498e25789593709335c7708f1494dc9712d26e228b98330aaa6e4ac9294326a544b71e427e49aae2e615e5b8b512262c3194f12e8f89b94f2344a4ad8c115150c1f8d310e0ee4b87327c2b44acd7112124468850e623c2e85b98253aa611f04d54f23e675290d721c929712b2424648479813269b9265bc8d8a7ab655d531371143780ae949b334656444af609e1e4ae9792964d46097154c25a948875cc6995f2ae0ae8d8a6ade0ad4dd5b0892e63252509f47c54c5a52d114b719d26ea485ccbc95523e4944a49f2ae46d530de5253f0aaa965bcab91b24a5749693f4ac5fc06ba52a99373366ad4f2dca89251b352c4a54914b634cb844af216eb786bb4e2aa95835cb760c3985b9a6017a525b90e1d6518bfa7e47c6301d4932520826295d54c4391abb825c0fc4a4d993e2044b84798246d7754cb884baae28c5386f5ac2d420c929821c42148f10e2aa4a4d706d2bace815d251464257113711b47d7504a49b13e2bc5390a1c4c505315535c539572e22b4a1a6a61815a9b94d16a524afab65e51d)
(k 9 26 0x1aa2a63aca783d27c24caf053097224a382b9426184f8de1069584ac9f57c30ca7040a5a2b2a899d04493e848971362942a6c395a04e428a992d2fe2a65ad3f23a4c4ab91b56c8712d0a525249857a56404999312be6b8ae814b495594dc6291b20247c99aa624aa183c8a792d286a9a8e2a64ad4d08f07a4f9310ada5aaa88492b2a656caa9752621b55f23a5b89492b4dcd71e4a393f29616e2985088a2444c4331aa2141e47114f212208508a9a9e50c4f13117480ab20ee21ca183309e174aa88312e53ca58d714ebc81ae298f24acc307126c8e96a1124a464a6a2a24a48094308a56cae9471a65d48d84d90a23d4914d2aa15c2989595e2dc24a4b4ba895a6e4fca691232c1b4a689a20c3e84494eac91d30413e354531351aa3b91b1061cc1dc3e93728652c8715926c2a2bb92552428e49a7e2b4202bb86f0e617c508d18c620c228034ac0d560cac94b1825242285329e27ccd94351c4d91e0ee5d464a3a34660c5693f2ae13e4986628e0eec193f0e626cac92b5ac26c51d4f2563048d1351aa4fc9588d15a53818c4092926c568710f221c4a54f16b0aa31442a560e21224793e2564b50130ca3)))
(br 117
(k 6 21 0x296a596f12ea98a4a7e51c9d8771962424ac9f050a764d49096e29a2429d94b56d292ea59ca794314746c5c8aa8a747c8e92f)
(br 101
(k 6 18 0x4dc5252916e1a69786d4bc8f93b16e29430a42474484aaaba1a6968a4853ade2dc369812baa38910914cc398849aa1268d8a8a020e69a8c5)
(br 143
(k 7 26 0x5544784a49715e27c248ca47aa64a4a39492562b44ed210895bd4d236608aab2a1b40492144188f2565784f102488a590e2a26a88d890a525a85a88912239829c9527e60ca39591594a490854d3720e9d89b9295bd0909f9852ce27c1e88314e1c42248516a2b4af09e51c484c12629286a89b94f28e54575172494988a9ace8e82bc974d44dc8d98a16a8084f92134c214b7)
(k 9 32 0x58d5311e27c9f86714928c5712a4d45c8712b629492851ab257c508d528e23c2bc20c5549a8d530c970c3574254579465386087a15e3684a89304aaaa2429a81e94a1b492852a122a62e95e44825c8912a2349090e11e2bc4b88711a1c411e25ca493b10251c53aaa498aaaba4942bc9684334a484a3a1226c5c8969463548509508925c484af25e23c5187126a4b44393e9481864955312658c51937286538892e2252a497524256c3a89e15529227d5336664c9292f1214d4528498ea58c518e60298c225d532c64948489b09e20c398d522c2789f0ba2944d88b1461264b8950561cc2843d09330424c190ac8790ca4985202724c6089b05622c5283d13412e618a318410e3c95e27e5648d9632be4eca792b2a284832a5e9484d8ea0e624897ab61c4b5061126256538872dc6544b460aea126928d512e4d45a84f4cc48883861c4a9864bc518a992929abc8a72145c95b0952dc9998a0c10c1494518b92de50cae9352564c49094e08315a2d4a792b2ba28c59caf554225350b396ae485ab5e42424cce89f95330427a4a1533054709f9826a8c50931c52911b2454b06b8388a715d28c5b8751424bd290c35d4b510a1862c889192808023c7951d092561ec5793326e4fc56d2d2fa27635cb19372a24ac2e88b14a2bd552925352910e4d4892ea2444b4a312d2d42ba21c9694d4a4489756049084ec4b4b70ee20c61a5226c609512de51c998d52ea2d4488750b728c6112d09b9554842843096a4946a8c390a2aacea5223648826c871294b5010ad8a35744952b28664c9691d2425d4a4a1225254c4acb50c2b78999091591e4908b95c4184c124c12626a6b88b16a27c808ad91e25ab7856caf21d291ccd3)))))
(br 144
(br 64
(br 143
(k 8 28 0x14f0bb32652c41c2aea4976a6a562b421ca50aa9834accf14f25c534d30c53349d9b50aa8a49862d65da525b43698b19a46c56b0a151182a994b2d61cc23c87116314085314cb8c15343a86d2fa2b4bb14a236554cf0d35e454ccd05a8c10ce22c6988f19a29456907535851534ed3f1d609f57cc18cf276658268290da4fd2913a1bc2895a33c5e479179254208498e20ee41c390922942c85b45da525c85d8ea172da856aa20d214c838670ee5a45b8411222944a87925c1763898a13a2b46291232c244cd1d69a8c097916b0d316aa98870c533cbb8bb5545656d09d3349d8654dc15a27c838a715526e6088930c628a5163106314ac99e19eaf8ac96e26e658cd2923ad25)
(br 148
(k 9 33 0xd316a2ec4da6e1ec3b8932b222c4689f38a2d65398f2baaa9730bb1824dc4e9091d660c62a5e2f65a4182b4ade2eeae85ba9e2345259b33230ac49812a234e4bd8332295833c2d46789d18a9786529e2dd4957c25e14e608a31ae574a799155412aaa93e292af8aa99613e6984bd555442eccf30ab682d45d8a4aeeaaab62568d85388912a30cbb9691d653c4996d1962dc4e88d02d6b53b0a49760e6256ae9a653c628eb2942d29b8a78ea18246895097174554a50bb34ca88b6a763ad5302a8eb13a25e2ecae9632ce5fc69aaaa495132a19456b1a0bb524aa8ad13a6d4ca96716b2f69b98117b58c554bd97756c16a9d93754464d6d2d21948dafa1835544b8a73aa654b18a312a2d4b38870f65f42ce6095931224c448ad2fa5ac29d530d696a1688d0b5314c32be4ec4bdc50bba56678eb52c9f830cb4a5629c468a52fe63c4b9c52be0a557c5a867ac630ad69a50b76fc4685392b17633c4e95d2da5ece298d30c2d4b198a5bd4918529eda85acc32e62945ba3616a33c60ace60c5255317b55416a186b993f2fe958a30cf59ce698112e424af8cb1823ad4b15f56d4d0a79812ba1ac209692b226c449860b553c4f8a52b234cbb146544b68a70c316a54c5ba6e2aa6785d9961a63144498d34a32cb489d2da2953b09f16e32c6198214d2953f4b45dcb68d739a5fccb8b718a61430d730c50c32dc3b8cc97622c4f8a9ada6bc3287b146a78618d359c274cb05aaaa678bb98712a2da628a719eaf91b14d26e9f85dcb6aa6544459732be25cb38a304eb06a78cb41c5753b15d3ad35)
(k 9 31 0xc55dcbb26a50c50ca894918a5d88311e6ccac9a313764cd71833342f85193a17625828cd71cc2ecac9993161cc418ad2364249b2e627e4dcd313716e314cb1d697856cbb25629c9a92627e26e928c52ba46c8e92d29a4d44b4a6ab218a4488eafa16a6989530c2ec4acc318f1b42a8790629864d862a7e18a498d314a06b95a5cc628d30ea29c83865544528692565a84acbb57c30d6716e22cb90538c130cc58470ce21cc39670ee41caf88f14356c668619a65f4659370d23ad6b0f626a0979864d4bb2d65cc838ad52c3152b0ca34c1869795f31a2dc3a8a518a2743490913534d990c58c50ce9797d11658c4995f15a20c4794e2542387b1d64f85ca765445684d31a5e43a93b2da5c89b0b925c5289b8f21244a8910d2624b48aa89596a4e8428b50d22546297946c524cd16f2a2574248a512a1e496ab22241a44dcbb286604268a518a5244b8610b2124488cd1129286689d057d792b4a48d70e24b4b514a8483c8a89722b48484d14e32c5287531a2244d89d58c0725a87513a3144a89112b5f44b896a12334a693b20c18658cb513641c9da6a172172a882493a1ecc085a92d46c8386705d1c4669a66782ee4acaca4a35cbe94f1774b4c896d1a5474bb15a18a2b44996a236ae87b14b2ee4fcc68a735258c9d9690b52928497d23a534969672da18a2487911241cc312a294668bc9a625e4dca494320eaa8554bb1a6254669492741ae5da6a3ad53)))
(br 79
(br 143
(k 8 27 0x3c95519325c33ca71724ac4294f20e5a96d1071a6578c998a2ecb788f1822dc4fc479a72764dc958ad0f659c8386b54cc485dae60c6648c98cc8af4fcb68388c92da2ec2486b1062248716752c5553915a5bc41cb90bb23c182a68c529c5dca696e18a2bd3b1a64dcc31d60a730c9d9961735344ecd3296af84ec34c732d4a78cb0772ec249370b254416a618b70ea5443d8652a61cc970cb294614cf05a9865c81c4c31961245288b0a26042c8bb31429c890bb2e66482787311e4e4911d69a82e4c311e14e8495918211e1dc4b8532ec2e55f2de2dc658eb1a652525)
(k 9 42 0x1120968d2554a895956cb52b43185912a20c25c790b919c4589b12213a4284e9121722d4710b92eac69a713762c214c30931061e42095113a22c488c325615a3bade272604a585c93758cd398b26a64d07163186186bc9511228483394a2b62e45a9766782142d47133c5d98a19e2a29b8bb3242ed730a786191256cb18b50e64acc396720e20d510ee57c3d8ad2765180d22e42f8f65bc730ad20c2c8890925cc488c91861124294e09d30caf9821374ec4197d18657c20c5d99e658eb1670710c32ed3734c5dcad8c30c34dc8f06088926a534b992b30ca18b92be32c7588314334c4dd7d0f6176539932c64ec3296e08f13f5dc112d49392d25244b8752aa2749aa6e332a785b8db89eb78a510a14f2dd6d0892e6389761942ec6094e4acd39872ce41c3d8ad1d6a98b582fa9598634d5513763c5ad390bb234325730ea1a6ad99b15519e34cadabe1865ac3299938a32ad79392bea593f029d5530c294d30a5982b98eb4bc2753b05c99e0d22b8d30154ae99e4fc97973272348c32764e8bb14623c3e8bc8f22dc2b47514a12f2ee57cb994b554ad8753224fc9d8e2194a78699825a834c53aaa5ec4a85a986a98959732a2524e28952c64e44b8c11962126198a2ba18a5d8af98212aa488394e19e5684e9721765b8c904e92a658650956142bca51d6079294d30698c55549c8ea1d69dada08a0c3114a995e34c1d47b03ea6e4fd951722d4cc8698bb29e52a5a05b98629ea9a9265c83883a7e176438619462deb186194e0c14ad4b10959c5255b0c132c58cb39550e622cb690912e52c4e4a495e56ccf061a9e32d2d0c33ac2d49f85a93f25a2b4ad94a69a9a16d2ec5dcb515d16b0af5b45c88938a619af0f6a789bb1e15e6595f13729e838b6a762aa2ec4d8952761dc4995f3ac554d34d529))
(br 74
(k 9 28 0x15d038a52bb8a492e2524185733c9797314d50c3f88f13654c4a421c4b99e19e4997512211f1a49d0d71e4ac8ab8cf2ce1a42b4b71ae15947c9711f5d5791355444a4a89750ba8498619e5386789311e29ca195311a0a603b12623c4a56718429e8d937106428a70ab8aea59432b483811a3895a5745b469089564a18ab8721e47311b036a524e4a985a8e256848b2a25253a5625c22424d5511e0e2838830cda52224bc8b52126d4ad1515d433c970a592f0e625b2a272538912864e98619e24d5b0a995a50cd72bc2f25a9692928e8678cb294648324b792f2f2ca86491f15e8d85b4c32f253d351354dc528b516f684274849492b2a999a0af093224c311a324528cb28c20c2a62dcaf35c2aa3888511f0890854a49d891286a6838a0e5791d30c15c6793614d30c9d04e95e5382b94a0e22aa2dc8d87514a274af27616a8e88d28c2248d92932c25626c518a52ee8d89ca6e54ccd0b70c2274528930520674a4498e23342bccb25e47535192628618c28f2424c78892c65dd5527e23430d1b16a94853a5650c30c2bca98b74a446a6e0a61dc5395323caf861a5e22c3a8499ae5d42366b86f0b74bcc523a0d715c9487b2d64fc6489d23ead93b0ca608eb)
(k 8 26 0x9482bc570bb0fe1dcc396720e9495b14ea98d313a12e8f85396a4988f24c613141d87918225c3288f1770931362365792554c569121ae538579430ca29c6904d8d225c499511825a88e94617754c329a60692ec2aa9492d2ea5e4ae9355dcad93931258c5193a2a60da629722ba34c4a53529a1148e89d4ec2ec56c92a5a4ac9d9391a6cd895812d35276698c510e4945c9393128f96e18a4ec26a2244d8a72ec5c8ad2dc2865d9350ce194399251224ec528ad11e318a4946474c904ea762ec4186314624c6f11d32c53c959490ee59c158b91464e48f94b12e304af10a2d52913a13a16e8f9a629c439432363d8eb09d0f218c5d94320e1cc9496312b34c2758909d9121dc3c89d25c274a706926c2bc1dd1b1a62d51d0a7244474a198a0ee41ca533c2565d87f20e3ac8d))))
(br 149
(br 79
(k 9 29 0x2ce20e664b559c4a4b92c25accf30e29c4589116e2ec2d4d50bb324cd8d32deae867819e9494910e5b4b896f5dc33d6352c8f93333653ca195f1a6848ae8c2b02404a494d0bdace314cb9070ee4cc33c952de29c6aada4c4a78b71769c816a58c8712a5bc398a597209d21ca68d30ce61ace324c385ac43ace34cbe95e4dccd8bb16ea88539372ba34e18a64d372ba6bc4289523e5b8770f641d531550b998618aa98950f641c8fa9666caf8d32d66084a4c32d664ca18b92de3143054b07d2ecc887f0f666c999461767593b02ecb75dc4896b2a619c24a53432885304508ee2645685d96a13754c398fe1aa35849a76286b38b917727254cb198f276424489861268385a97721c2dca98d52ce41d1f05bae2304a71532662666095120e47cafa961827582245a8c10ee57d292541092bd2909e2045396f17214d1ec4e5550b5a52ae8a72865a84392922c29692ac22442d421d253541e4a495f2965cc499332a250c6a9766785acb52a616a4a9952da584a88d52e226452a02ac82ec16a5d89b96f34ca1a129293b13a5dc4a8caada5a49882d4c315e59c538b73664ecb785b0a4a522bc56853aa22dcb39a6252c98619920bb33cb90c3907545432a6ae86a9291862bc4e95326e9c86a8355512ec3d89515e4889f85daa2554c114305f0ce21caf84720e65cb38b50bb1fd293361ec9d8c915e15c274d3132518369551026144a85daca2d4b98c12724ecc51292a65bc2b9d62ba9a9014bc5dc1fca88690a650c5c96f202679331821765b899aa64ed2d)
(br 105
(k 6 18 0x4244c97733c35531102948710b52844c8730aa8f25c89988a22446ab216ecd8c117728c5bd3b0a72ce1a44689d4048f8ad)
(br 117
(k 1 0 0x14d)
(br 74
(k 9 28 0x4e4177274ad15d272524b7149204508a503b2bc27465334948832a222c5dc910a4965574a193b32260cb78cd1324e43359b2d41261ec3193b534b186689e9b8534bb8f6ac8a1a5e04e87f15cb506e26e10a2446696b23ec08bba6eae96a296a896b60c27e9b99a0f29da9a0b74e49fb360574dd6728626e9785b4aeaa24e466aa628624c47d532b2ab95e13ab781841447f2bc1855d11225218a2965ba724992f05196e3148f8c9292252314b6a9618a6693a5bc21a360851fc8102b8812925a91b13c4e4ae94909d336614a498109d24caf2b223e6696f41c2724a4ad1290cd0fe4e53709b99a244449512b24a497842ace2c62190e174af11b2642d44c8791ec0692d52920c4d850c4e95e46c3d94209eb799e14614b2864bcac90a28c3f89b9221e446889132174af09e15ea982b8a30852755123e5bc4094e61828cb71022d42dd8f3040a34e4c31b11265ac30cc50ce4ecaf8b72922529793a5dc4c830661a5259c6a49893b2924bd3914e252ac8992d44689caa62942dc949822b24e58155409fa526296a1ec488812663243a85a8c3286678891262728d8d294d272609ae18a1674a4ae8a11220d294b2bcaeaaa1149d28666ca486330210ab788109d3040e29489e6192f2364cc328c919a84829ab485954d59c47d9f27e2caa48b4b222246b9864c41eca1a965640b5aca9c986aa8578d72b2a88a89974bc2bc6ba1203b47c808890d64251b2de2a6ae82728f8a6ab252cae87511a5787b2be4ecb78a74a44589b14a4cc648e60d74a4d5)
(k 8 26 0x1592ca3549c87715a53ca19765448091f14e58c4c88315e41c2585d9261ec60c20c2f85297626c7912609316e5a8498ce16a3c8610da1c42ec850932642d4910a64b42b89b21c2e49495e0f20ce4989915eb385785790e15e498f62ce50cb193a678a69291365cc84961132244b79250e63059b1432029d86289c8c116a9489990216ec899f23621cb39461aa468ac85fc870d66bc448ad18257c9996f2ae26c4a4998992fe524a595756409d1f016252604ae8d529e4b45653326abb8832dca185d8ba41c3d93b2ce40553)))))
(br 154
(br 74
(k 9 35 0x1849c93b2d61ed291391943149712255cb181c84b8aeae873062a9634894a92264ba91b23a27297851c4fa522dd1f2d4448a7047caa856aee4c4b1a525748e9913062648d8c2899272ba841a5e5a8591126784dcc35a452827d3932c50c0d24b97510e1fcab94914f2025245ad2913914ca895e50c8d8a715d224979860ca2b43888b12e50c9887711f2364c4ba85329220c3b95e224338a714332c9799e20247cba84fa5229c3d89b0c622c2796e25215e1c95f25e18c3a8811221dca384f0f646c998b728c25c4e4b52a246c4088714e0d4338b73149d0c3056986348992621868d87b04991b0fa1ec4e49b27641c9928e274cf04999e1326190226e23e8d96e15a2c8838b191b2dc4189b98653c7903927e29cb48790d29999a0a730c509330e6294498a33240722645784ca3e3343f8a70e22528398650cc1852c669572ea244c328c8e92f09f2dc334b992f16e8d82d52923a46cb990712247d7b11f3245288b0ee47826eb383498a474978992365a9ae0ab82d57315e2b4c28b9af2524a799a59c2b56347c6644b949306a89430794044752f049a3aa5889272272292a8a52574c30c523e334ae8c946c2d53354c6a82dd29129354eb)
(k 9 31 0xcf52c0f259c52c7b0d2948992ea19e9896a2944a4a3027a4a62894ad2202b6862862932488618b6ace9c833cb51aa8e821c51ccc8a58ca619912622bc10752d475d450c7b2d4b69724cc5c4a713918b20e50c9ba966582d4a73ac18c61a3e0a599633c9c9432a647c9d056244c91d628ca397924a4dc2989b1722845698111625d290eb2d4579691924e4a193123a13a6293320247cb704716e2523c89729e0e24393313a4c46589f89baa24e4c890113a4a4a308929cbb1631472021222bd6711e618cb16e29c9982454f2d2584bb27654ca1a5a03d0b521cc9894a72b391f1766985a84e95e2864dc28cc915acc89990616a32829225abbb325d85d95e0bb5454b30c2e6a5b5e16a4cc7b061aee5b84b4bb32c4dc96b261764b4a703ba8eb689b8dd91254c538a315a264999a60bb099a0e679555dc5784ea861866583c9a62da6487f10722451d5314e5955d0c316b544a588919250ca9a02176202aa8b54e41725aa623ad2f))
(k 9 28 0x54d1f25e6144b4ba8a528654c6a8b9564a493111232ca9977262584ad9492be3142d44f25ea588525a92851c6b554809330b896a1862d47910a3544e89c89b4bcaa99e013cc352c1144087f1721d47912918c629433044a48b2661cc4bccf29c12926e41cc311e32c1cc3b885182224c790118a5795f276a686092250c2eaa6aa612e998619364c4978d525425212930c30d4728654c24cb92d42bd3311e404848a5116cc8a70cf35464897996ae819c18a2a224a3399e5a84f29e23e368790d5274aeb321592549128e06513a8fa0e1ab2bd2f03292f3145f06513a4498623c4b49795926256c80a860ca4d8a721c14d3052925a16a29e4dd2924a304c327615d2752f26226ead89da662e44490128c0a59129489294e2d4c31364ec5652d28622c9882124c462a4aa588b24c14e92a5e2964bc9d09d0a6ad6186a39a72b662ca493129e41d4b14929eac93b1168f80f427986ae89792d28c50d3920225e99b5e1364dccb8518ae0be26c5086b1692123242d49b18a388c119610e4791f0c5136238438c11dc13a5c877192314508a50a30725a8c1302bab321372a213a3b8c114308e4db32118a985189ea7825e278518ae53c36b322146089b2e61463b8a628e26c892aa2a652c5dc9d08e25c40433297a126a93915326c4b58112d564be851a6e53c524aca3e4886a86a8c50565d4b89495845cc7711e26c2783c9821ac998cb29cbb09c90e2ec658a68f20c299eac8a71761a42b2ae8f25a8949392b45649115b2744c4578cb12d28d7514d5442d496a4a16a2eca18cf2a699865a3e29a4c45198216156c9d949161332988bb89d18215a98a522ba928a34bcd301ac5ad7315e23d252ee5c4a494f2be54c8395b52c35461a5e254b393927647ceb)))))))),
(br 103
(br 105
(k 9 35 0xcd12a604498991362e46184a9625f4aa8bb116a482a5552921576d4a69450aba8a838276b69452d59705528a2c45c949176c2855c97a6e50ca6aaa1432dc498e2ad8c28ea28641d5102769c4d894b1a12a5146f0979523188391638d211452624ec9688b16e264b08d524a594a891f266214b792f176c889082c49892a5793b10721c618bb1162144c9251aa4bd83056a424a9692c2554c994556ca893b09e494989730c62849691f266594d292f10a5bc6688b176ba8175070cd1525b93b29a1169288d1061f42c4c30cd16e428bb17212a2a52f05490a2c4a11093550d03b8de2425ba261252aa2ec459915244aa8e053aae18c3b91f20e5686693209550cb098328e9c85ca5e4c47190d1aa44c4bcbb40c28ea18e30ee64c3d91315e2ec399091525c49493724a434a492127c0f6ba81cc791c69c9252aa0f64892d11b2a44b49c84a95224c619aa13e3186a8ce16a568b91392dc40cb295128a1d44187f145244398b52ea64c9ca5e15a27c5b9761422ec9c8548bb46c869030a92e51303b0e628ea49132aa4dcb090d2622a68f8b0a0621a2b8e33344ed214d419c2729b94517226c4dc650b9534515250b951c2bc378a110619c49a525688714d26e21cb08a12721f4929570329525c96e2ae11a08a1b48525220c5a95a2522b4b71162c44889f10e2b8a885b99a8689b82b89b1264358124222cb29031255149a9831295cc2e45fd532ee51caba3e14926d2f41cdb)
(br 102
(k 8 29 0x25407657a6e6d90305796e50d6304aa6a36c732622a619c2dd3748426d2d0a99b64ccaa8c32420934dc4388313525c228591862c64d8498c60c653857963254730ca2429895a09b09295e4bc5a8e65692d1452dc17439a922844a824d7916219c2e8b7092634928aa4c42b5391031e4a90418129522aa4e43c8ad2547313544c2a53109a4c82a45a88318a25c618e62b50909a8c616118c225492a45247715b2921b81b85baa65784a9216b44d44d0f229654cb0a260a9525471474cc2b4c346c5d8a98c913203d91229a124cc8d96528a1c44c87724a26c9309b10c265132dc44c7505519231854a6206b1ed030452844184c90a097ac23b8a120e46c2c88915e50cc50b736c5d44c4750c2262428c511241cc095528a4a85398615e5d4605491474d4554988ea284b11450855548d93148425c58976868e3)
(br 87
(br 113
(k 0 0 0x0)
(br 109
(k 8 29 0x24a92a6e4cc4483b15221c3b8f60e4b689106560c2e6584aa95a56c5325a2fecd8c09371515157701371ed3954c9095a5cc6c555056a4aa294969c0532b4b9a4a24d1f0c195a3386ba7626e0e62a63d89ca662663389507325c4695a2452f0c19532b4b9856a3e23e33aae0f628a99ac60652b40ad24c852e4468c9332424a48a12665c4588951221e54d08906f1162543a9090ae2d44d8a610c5094b10a25c1d9630ce5b8604588790769c891212272948b71c4868d884956323e544554b89352f6545331734e4a9336152968b28b155cc18998862e25cd091454845149121a6582ce998e62e49a95325a4ec98898a5e43503)
(k 9 31 0x2a42b45c9854e4b483c961544b685ca4a15c545550872a2968910a5aa230cb195725a5a4b0a360f29881ac8d98d52c5b8420dc299521d4988a118a2d4968b914b2c42144d1515e43b93b0bb4bcb285c94325a4bc5baaa122c8a920ee25424ca98c35244d44a8ca4cc969311532c4494428de3245b89a99615ca6a3e28a25e2a49289315a5d44894b4d4ad93321226a989394dc5f452c9325e14d290b50b10b6a0e5447325e1722a4ad0ad4b41accb2629a84a8de0de368979222924cca194b17556c97a3626a5149983b8de9b82e41391b0462d44383b086a982196222c46d9129620cb706f16e8481ed2f296174998732ce2cebe909186948a287311222c2a9332ea10c438910794e42e9926882ca3d97b18a55cad9252aa524585351094a4234cb0b72ec25c430975d45954310630c50c854bc4584c945254988b1092ace5d4a18855450d0bea721534e54b1654ec1cd2f12f32c968b085a92d1cc9ca6a14b52497b2260c4e45149c8f24b4a88a11a25f57513b1922642b53513924cb90b90b515230c48a0e5885a8b910a5f4570b54c44d46f0999312a25489a962534be8932ea86a060c290a3244a8ad46c9d84ed431432e4b711b0a987656a7212a2a52f0538b518a3249787b1552a43b4dc11654c9896e5e50d03d97d2d2544aa95756ca692f59c2869d92f27252c8d85326e6589b93e25e4dc8d8ee0e64b49bac6054d43196ad95a69cbe8d12625243b90d1534bd0311b4d42a628663c54a72434cd9772a25355b25e32c46d4929668c218832c640c56d451554d50708daa65a45389f10659c659391532728390d2aa272524c494b1969b8bca7619297a5225212a8d90730d21)))
(br 90
(k 9 29 0x2923d91f25c25cd510649409e2a454ca492125c3451f1a422c908ee5b85488b0d547c9c9250e65248d8770964386a92207350ca92520da55d1b29222d210f225a4394b172634b99252ce354b0926065584978951061d46a8ad2144842a29092651cc197525e1d458a0e0baa722ec2dc8daa61aa9b98925242415d4920e2a618c4a4830f22444908359c459a22e4499420ee4c835850c33926214a68b715341d213061e42b5292c618c928b1ae64cc9788390610a24d6128e354a709330c0aa56890a0e254b996110e1e45887125e3542866a93b0ce5244b4ad0c62ecd11075c44c93e2c241c0d26888512a41d470d12e4b789ca665c427245afa5944e54d1792b451d63175554286a3a5a27625a49a420f658d491634c5031131391611452541f51b21c5c93713e4985489c9269d82a249a269689c9622266892f0930a91aa5c4a4854a961c84f9722ec5b89909f1b452c8b0e213e264b10d11d422c58a3e5944a8bca6e314a11070632a4499130f619c568b70d116241d1b1322364a89ca920c20f24aa8a2ea9b8ee33251c6a93b2922e48fa620d54e41161e47359451ca28a74cc8f8952e252cb195510752498a061725e5214d41945c81ec8510e1d44194d12210e5c89c92514d1941d94724c53563142568949161262a692aae12615a328ee1e415c399a21390ca276949350fe498452420f62525690e0e6242a98a62a621849b0610a15a3da060f29b81fc7358c2542e49f20c1ccb105f2842145741c14b41c819331720ec9887b1065bc9087d27c25cad1c410a1523988b15a25c3393e55c424a49222c4490969570675146514215c2153307d41c22c530a10ec25245a3e0ca3b96e6d8e3)
(br 93
(k 9 32 0x85514a1049a420cb4844b5132145843ea6a1924daae4d49983128e47c989612ca2144851321256864a5e1263c8498772361f49998b2c20891951325e284b71794e41cc8714311f1cc898690ad5945089b1964cc9488a54890aea08d126244ba996424a68710f2aa89709310d11b4848523e5c85b9621721a846caa9521992a4b731a3244887f106234388851164a4ba94b16225c5510d1d44b43e9572922842dc848ea32c2c48b1452241e53519212e5c85691a2a644c5c8732aa23446cad1365483291306a1d497887244d1021a44c3b2dc24952234458b10b12442dd392ea2e44b89b0e21652624a50d2fa4244894b12f3243697527225c8515a928548449722c43888b0ae1e450a0613544c499032a64244dd211094344587912e30c4d87317221c9f15109f11211327ccb0a622c3888326ea385715118c4d49ca3e2aa5852d04b49f51c8f97211f2c43b8631353449712d30c40c6915525a3a82244391b2a49c8730e21f44188b1862e89992d26e1c43e88311321cba94d08312e9c8b928a37896a524c4344544a90689229c9132622e57d0870b125e44c34871086819750439222e4d11864c4948752b432d090194a94b49899f3225d4a594527222c848390ea1c43e96d2ae20c4e4ad23e5b889903296534389372624a4ba90912e27c9309f21423655ca92ce32c4294d2624bcba897434d5)
(k 8 25 0x10a498a8a9650c89ac23444a87712d226569aa2ce8383c92d0aa254a70d52649086f023135354459961454ec96939266849292361aa4ccb724a03d4d52f099a8a524b293126a254a889ab0644cb489890a4950d16709aa06a5865a7226aab9530d550c299132625248692525e18c9b9292362dd470b915124c2e4ad12e1544c49526e4a4928b736c4d8a292f2c65a43f8492624a45149790909a47c9d931135484948932266584d50341c196818d12920e6459212269c8a2a6e28a4d84a4db20e2b5250838f23446584d22626c929372644851b1212dcc9))))))
(br 113
(k 0 0 0x0)
(br 93
(br 97
(br 148
(k 7 22 0xb58d72045ac8f2ca1b42a8b52b4578524319872f48995f2628d84989e27c59ca890926e92811290890a8a23642ad610292857d4d24a4998229216a9684f16246c214c115e5b8499aa4e4b08b5965212554408a2a4227cd11215f45244d8a71422bcc90c116216221d531022b459d1f1262142e6979252364e4a69312c26acc0a961ac8986056728c5ba8e182102508b988494644cbd15e3443686aa62212b28b112f4846044bd215250d)
(k 9 27 0x10921452427c9f306508912261b45888d99a093325751aa126608b9434524b4a6214228d3915a2e62b42887d28628c5b91b3441a29c9452d2204609096042844e4b393e9684f94e292aba8e0a191b32e35426cc1153344494ad13e848b129e1aa23c8951c14551cb4aa628c7926a35cb89312265e83064796b09b0a712eb09391492d4488c517a344a285c8d1102968a1262978498a73345885a4368b4a9e2f4791a2334c09311350531e4538d14e45844f8a722496840887524a305ca622c42f5552265689c992a38d740c214af24209394210a44c40a4a3545c8c10b94c50d2722269692f16a55c2e451897829a5a4f86321a9089090d29c13e4348514221a9a8484b708a2849a9391462e4c513513c5a9362c421a4d4892bc4d46a8b51623284c4850b62245b8d72b428a4bca592154cd498f2aa49c514112929972da84a1a21a3796929e1129689785335249c14cc129e4b5491690b5525352625e8a484bcd5424aa8c90ba584ab92115a2dc4bcaf1435943e85ca5a46c22464a6a4c43544c4af4e4d11210a391e2922c56115a10a5c95314744c32a5e0912b460a721132254d05c95aa28568eb0ca9a8c508f3542eaa384ba5e24cbe896b1e29e9a8ad14e4846083aa625342250d0d54e43145956f21a51493a9224e53d5f0a39821f44888d0aa534428c517a25c9f0c133611c6889f44c35ea79ae518a299281aa21723544f8c109ca6a8994526e1aa9890929224aa5856967344354b70d13351f))
(br 91
(br 144
(k 9 32 0xc50a19a35ad452ea2d6ab8cb16f5cc50d8f096aa68d96914555454d77093286a78a1ae228aaf847a96212a683189f5f454d1318f43435c54c9ca9e34c28654b1e5a4bc9892e228c53ca998f4dc5ad7d14f55c53577139292649132960ee0d355ca68a328632da31165eca4a4e18a49ca288157c554ba99730a27c6985e96a55c54d732961ae50c6883328c29cc94bd5b06b8d133220438aae3342d8ad17a4b4578cb2923041c8490b521446cba8d25341e56916b2929c8b793755450d0d0bd325311735343e92d1526bcb688b2f25bc46cb9aa62f2e395115369cb4a9e14f2de5ad912f25f4bd8c130a5a4b68a7312ad869ceba9e29c519b320c46d4b0c51ae4b4b48a763c5bda30b513e6980ca22c5ad2d46cd18d1514c28389a66a4be94b292332bc8cc9825b43a9695dc26c6b8a28b554c538834bc5cc1dc5332668cbd95f12f28c498c2a9e34ca89455542925e94f2f62bd271734e46143055543416a224c29551a65b54d29657d1312f12f54d370a78579a65ecc79692da4349b8ca13e4291332d2911b2ae54d35)
(br 134
(k 9 24 0x226949611a25e4c395b2e653c5495129246ca19250d52c49a89b99a2ea699570873052755cb2ad215144cbd33e6442a2b49315d43a8549575e4544c51a2182224cd066926588a115b32c33549135131304a68a118a6486a9852de29ccf8b124a2a5290932865b49b92914d29e5e949425471612662a68494326e4d4b8951292a285454b2f6146a394f2ae28e9b8d1ab624a14728c7711e25d7315127c2129b99154c4c46096219a9a89893524a548b293764c29e5e9372ca32c329492da24ec0a5225269ad6137226b496f1625c48d95719a494b09491134d4938d30bd2964953309aad2304b2a620a94945e91b31e5aca6824d13304a9860b2210ea489a9a655d511535145349295529249c3585e90e584cc8d34245142f53326a4dc988d113e1d4508b108719234c50a12baaee129042a526086d19ab497126a26a44d31085524304c914d16956d1b16225210a6698a50c54ca189f2bc51cb0a6611e4a49b94d28655c688b134c305750bdad225cba99610a508b089f10aa283054d26e494a29af04294ea99990cb13c6888908710624ea184da6629a5197a1524ccaf15318a5bc635435244ccd34252f)
(br 104
(k 8 30 0xa285452f2de57c9394750d492f2324948a4b462c23c8ad0e22f69c89392f6cc4bd93046d494bcd699f23eb988da6612933234cb52f2224998c915ac88544b525a4dcaa83ba8e2f50913916aba834c57a9266851c9488b286a492d212c28a599b1028985a826d392922a29aa36614aa96512f2e64785a90214626c409493342d50928a2d68f8bd5c42e244c32d3328e548ba9312f45455714761451d1f15a4a4d50d54a4a889b4b49c91333e5bcc099130a5d425a9caca5e4848751435144a54b26a26a51484a92272648a106913644c4784dc39284589752d451c57937286ab82047729e99884913296524bd0508ad13e55ca39330c61c4588b50fa204d784b05e979a60974e44493528a424409570b151c25cad3344dca492947d53)
(k 9 38 0x1952f28a4387118246cab92526c448af12f25c26c318a61bc4793129e10ead826d491bb2a6a899729e61543010a0f90ea993115e23c770a4a5a4259306583191214228c770ca53d490296978c64e4968652ae514a7a92ad8af06b08928c6a8a629228d930460bd54c3315323ca9043aa65346595724e4e49895b15e57cbd94368c272a9916047a5e554a490e53c4d8c114228c54c771166cc2e90611e20c11618cb694f2e6438a9a6e56ca197a3049893904a17493014a5e1c4498a10ca3248d97b1854dcb697912f51cab8aaa4a6044bd5121250ca78f208f2f4d315125a56d750ad92f15a154ce8498ca284bca521d4d19551aa494ab8a926e52c49547286324baa260b54bc29256d2f2f4498a328a4c4b094f1162c29c9752264dd71025e4b51314e4dc545712865a4849490c65e94f2c24e435aa65ac2f4d31464f826c870f20af2154b29e27c27d13079284214a32e26282a2514bb8772de53cb892d2ea15a849792ae525532f51f0498ca2d46996225e9985e8b11492d49c89c8bd44c56854492af22a2c08b131e16c938a310e2e65e8af25a29c2264b56115e2f5552da1474bc458af4c4b595729e50c545491514e41aa4c49291b5454b14b4dc5454512f3ac4e5932a444d1f1392f24c4308ad0790e22b4b55d4055544a294b2721fc44c8b0c621c3b89314e28ca914226c389751126485a98a9a8cd))))
(br 151
(br 55
(br 181
(k 8 28 0x4dc2eab3aa227c9297b1aa09b484b49392c26290d149306a38d295525a4c4b49392a26a4cb8ad0eeb289b9454a41092f4a313e6449b84d0d21465086752750c5556523610e49cbd8834b425ccb096524bb89b15e6883ad512ee5a4578538ad28e28ca288f20ca49394d430a26d291452929492eb38ad11e67c3f80f0963ac0b83710e56c1d95f2f62bccb9351ae2b6abb2618a51cd29212e24c4a48cd2be28ac999701b6345253910d424ba91b31e56c578d72ae0ed730ada865dc8d88f047aa25dd2124e1464f8a4a52286869573264d4730a709b27cd30cb1462b424e12eb0aaa3ac8f149194554852da2aac29752e62a25846ed272e26a829d5559c292b09455942c29399f50c49c485553143046298d2425d50d1672bd03)
(br 49
(k 7 22 0x145584949370c143449cd327221a668155452a45147110d5d42b651a421826b840c9712211a518408c21cc63cd73141464f8910e62046b90a0bd152538ca14217a21a51a8e32ca88d34942664b8509061fd1b0a7102438ba9032b41121dcb08ad25a4e4a1b1e2c2a89aa26217a92858573554a293728648451d491213141e4711674e5350d5252424968890fe5ec3285d10e14256856a061c48d8cb10634cd1)
(k 9 27 0x146a385250349c5684b1361cc579330bd94e23d291ae57ca88660966984e49f2f68991b0ee3ac35c81b262e6a184f83cace2c4278a72264b8cf91318a1cc9b9271b71dc1492c2514c998b23c4b15e57c6496f40c28c898d34a440c50caf4cc08717d031921985143555140c5c93731646cb79931521cc949132aeb3821c810ad10c21a0d8ee538948998772a4a49ae0e628aa195726a28c8d90348451c25d431ae44c998c913c0ee948d70662bc0185326e57cab95104f34c3251317340c545431094ccbd66c34c4cd730b99436cc2191326e55c4cd6712c524bd1462f623cd12c2242568898eead8b084d49f1dc20c9aa4e23690821c6aac25dcb38c140c286939a22ee2144799626a68421c9391e568518ad03c9f2ee34447842a4e56cb2881a5a1465e80f1031a24382fae21a620d210a724e21d3518b13c9b8a3a261375ecad0cc32440c9f1fc1aa568cb0a64dcc98538eec788990328a3346090925228c40d2125c0ca019d60ee2b4868c50e2006608872520666881993e2524348526e56caf089b1e15e485351426dcd7040d2727c4ccaf26e50c4385197a28e424a711e056902aa92510327d5113524e688595032e665c9b96f286989391472a20ee818d10fe3344195715a21d131d626a23c4b8a135c28c2bc831a646c9895f25a4e4a894526e44d291a126a46c8693720624eb9a420d8658d50819aa4f8899a2192a184f9721965485490e0915d50d17525a428d721229c32c8195e36e8d810c7709e0bc3f8a728625c50c4130450d2105f14e64cd312d83)))
(br 79
(k 9 25 0x171aa8192114956c5c9371a22ce9483306b14c478628e626e6984c451853a865ecb89252cea8828d6b5244a4d121a18aa59931992f25bcd9ae61463ad5b0c14cc3147304b44c4cc8984890e6984d8332261cc4392512159d53060a423145a8a1152214928429463326a8849a217340c796848107926e56cba9511d608f5254318212c6097a4b4d98c504e50c5c8811d60cc478d11aa21d53065ace8986884b286998b28478a328660d091aa2845a4cb1991823545c8cb5d489a1a1829883056910a10a9c9aa524899cd2f654c3294d544a28b5047982b28a898a5d46bca1a5a0662a20a90e072305311512f40be608cb06e13c4394e0bd23c9b40c08214323c4f0f22443907618c588cb0fe204259131aa14c689a62d2424949392a2a5a8e1391e45492d155226a88b0a9213325a5896a162b282a8d12845d46aa4a044a4aa89492665e8a88d10a65e4318b11964ccd309ca5a6289995e10351c869369a82090310305f1a251a4e13c258172661ac3f85e8e626c60c518c510a26c908818a11ac399491dc226c18a34dc51c370c110a40c3996754c1e4af0a89462149094915e424d887d02e4dc23d530a3304a1ad61851465e9492064388493329cc9)
(k 9 25 0x25a55c569214d4b988d96517aa482a50925a484a885c9361c4242c19730fe518cd15b2b444c929490d3585350a325c810a90d70ca224928ad11e6845c90244c23cd31aa94823c4d87114e6b8d512e33423d2112c145205990c25944d9a926a13669a0615220656894b0a17a6143c94e26cb9881a720eeb086aa6208f2a50d01552c43565047a1a848a9a36286a48868e211328c5694b20618c8507925a66816c8193669a8e17a5785e92112e46ca38b526a1c4578a38bd28cc528e308690ee206b094526e19440d0d0a1aa24c4849aa2f43885a94526e434388750ca354268bd2f6cc8bda5209eb384a4a363c2f54b026d532d43a96726e0cc32929306b28bd96731e11e13ab619a16ab08449aa1c41984bab64a4a990211a31851d3934263cad9672424d4a58bd0d22e4408b2a52424ad0548b540c89871136258a195b21a4a45898f2ce514b2897096579a215e28ca18410aa2242bc6531e59c0aa2f4a32922bca986529c0d50318a344c9)))
(br 79
(br 163
(k 9 38 0x2aa26e9a88b25a4a4a29132aa4c4b10915d4948b90ea22c3c95314e1f426a8991e5145a816d3950c969373546289a9920b54e44529a16916a56cd52624a46498928a5e844d352522e4a28899aa9289b08f0a9354948a642423c4a5132722eab0909136594545251915ac6594518a608a189b9964244d92959c3046a89a8ee4dc5a90211e2a42095518a5449896511225c929292ce4dc8508998249c999031425a424ccb12515132c9998f28649c4596726e548b918a3242d6548b49826a94521286822665a722d4b594521223cd10d9a265948f8648a90d2624939452526590909626aa9865a7211ed389a9734cc47c6b18318c1964b9371aa3ac53927306b58899a2a582d2286a88b528a03b91e589512da9ca06204989aa22cb28c9136424a58d10c61626990e10d304968b510a344848531a6a48ba81bcb14d4548c92ca2143194d2ce162534a184111a214899870855d4cb18a0ee5e8409375245b421c910c6234998b50d52525e9133443325d4649371729aa4a0891f45c8c9292314688cb1515150d0552724b4549852ca514929670912f462862a92224c11392865250905c86a8fa23c2b9261825e8d113c40c478c296111250c4093712d4d4665511354c54f0b69963058b06319953cb99852b64dd77103112438b48969524e5670969aa68869443a06534c098f10254486979192494a18d149c434988c50e256c9b98518240c648d12f40be6588697a9483c8c13ac1f49693942583053cbc99f2723249897760d031754d4929371355945894b1270ae65896ace2067584492d21c848b3a92122134d10cca3)
(k 8 27 0xa48949969391f2a6af9251265dc2c260ca9abe53d3511f4c457ca4a9a34c4d47925a14f5444291f25a23e2e4b131224c8488fa9a49423e9aa720eeb78b3a5226a989aa098a9a589821624b8a711f4dc49c4a55f2aa14c578d3162434cb88f12e3b8872de4dcbb92d206a797514d27252496ab62d4989354840a2a52bb91f54c3053714e32c5192752c40c28ccb1822be6a9310a31ac538974cc2d652cd38cb4948194f1a24c4cb92d26a4cc938544873549b8a3242a184c54d0cb2b652ca690d584b394310e4e451843a4a25d13))
(br 163
(k 9 33 0x6915228a4995b1a64798f04197ab38498de0a925a1d41884529a2f4d50899525d47917234ca28c510a324b3a062063881528989331e5ec872ce56c819272044a4848c91722a4c10b13441dccb05cc8725a4e48d93328644c1f9b30de138c387a2e4a2814caba724d43894d1023c92d1962f414f60c87196535510874c44d5131133045389b23d03296206b39292125188182c48710244cba8410a61c49b97b296146689673548d94d24a3046586612521c60a921a22064099a11e162498b08932522c48498723644cd9965266524a30b1304c785eace151354628c9172514a69332923045893140c424588e211328ca294b2ce334628b928624c8508214c13730442aa64ccb38a32064d86a9a2152508cb43410ea99730260ec3b93531e524998d30d6182669030a61626883b8de32c1dc4e44991e2e4a498f2860cc2085315a2060cca19a24ccd994b0de5182c4c11464d4328ad122594658a10de21a66a2628640d6715c17a26a0ee24c5c87140c8696226c34945212136434c10bd524298a1093206668a723c44c4d8d323637808e608532ae5849c91ea58cb0da344b38960ee44c9988334e28cc79670de0ee434988891921bc69a0632c21c899672a42c5492363447f08190e458a48ad2c21942e9392063146688b1a63185886a8891825e8b50d217a8485e90a2e4538a10875244d8a18c118c30471044946214c505192626c538b1182668868c10a6bd8499131723048b10925255c3480f04e3042986f26628c899312b454c2e5432c2524d12720811452e48701b96228c408032d269c2585897260c2c56b18355c3e85896a10e2b86f09310222c5f0a31dc359aa26a4343c8b1174354710bd2143185c98a146608518ad44c44c5e8a68188699623c97)
(k 8 30 0x10e16d2aa5d48522d2110623c2ea9692526e304bd2665849c83885d2b4af0871042f5130bd2d423ca113602a95a26c9287916a5e8872fa3248689e0ad46c608c615a23c7f09095a21c648792ce22ca490d0c3a528d96126617a9290215a9a846c568610ca5e85d1a61fc9986311609c609521828189a85ea9a5249b93923e304929870c159c648c52663b8a889716a6a8089534bd152968b90c1524a590d08f4dc354a8a72484172a8a6a4cc699620b150c494a91024dc23d292924344344a4bd30622d4b1435b4434818ba14c50d130c9ab64a52112134c4e496aae1aa9a8484c1314999ae26e4349a8c526625ccd))))))
(br 98
(br 109
(k 9 27 0x13710920e3984a99909da4266449946584bd8a14a41dc9a89212928ca7a921621863a9ae12a3c84f8bda0e4844889525a4092d1fc45897146584c698114226eb88450f22544dd451455e44dca2ac60d620c458a31361844a879081266b683baf2114a283bb324e5511454d4184408b103927c4a4a348454c27a125b8868519624b49ca0618621412720e4f96a2243089b10a5186f2e44944dc449292c44884488196247cb0851a9229e2c93e16227c9b090a52968a4b1a0915254509f0a32248d049a92348499030ee2443a87f25e1e44d87d25ac482449f09724d09075122234a2a7221414640c3c89715cab89110724cb50c1a8e0d22d44989e47cb985181a2723784f9060ce4d84487218447c7f1554b43c87d2ae214b9093842a0e4f87711a55c25d491225a44a82f0f22244d90244d0d2520b43785b28a58c248419720d22986326617213ca30570c23b8a996a2ae58855c776641343494b24e19c3f85b0aa2d44290212e2148982989e28c5888927c2151f10d0b61064cc8390a2269c82d03947c55c7d254b73041620ea2c48191315cab90d0c21a42c47f2da13e4887d11a608c310a194408a116e1cccb0928c12ae32d0d26654c848651364b455c9d8cb0c108919c8504f4244dcb126647c4dd2d2dc4dcb51492125081124b89b2dc509021a428ab08811423c842465142304518770fe9c85a8b11cccd04096a35c349072a216c28c7711a1464991f12a0b5214b19510e616c4492e0f22e4968b728428c9289ca528489c922438bd)
(k 9 38 0x40c354950588a34a425c5793316250c32a1a47c6a93e0949463541c87d28613c3291327c5892d1062b8588ba0de4585a4a28854354710d28421a2544fa5e5388699a0ee4bc810a393e10d29d0318c4dc27c1dca74343291b1aa2043f94f0e65dc5092629210646caf23e4a4849332dc2bc2bc9f1aa2048d89da5a12a5b9214d45e84a90d0f257c9d94b25e494ab8428838389652bc6a93e1124b9630af1e44dd5728c41d1b04fa421e57b07904992a42aa612647c8708395e508651511aa2784a4a48a31292369095e5e820ea891b272578651aa54c2796f23e308a38c608917a5795314218c8da5a0e64c85196226c184b909c90a5b88109523e1e457815d4f13941c208499729089ca064dc252a794752440c631514944851b10720628c4c85e20e20c3f8871621e49b91b252214650932064d89c8b2a061744396f1621e494971584b504985197a4e4af0821e4978428d6174648c28fe2dc10a9b90728a4ec46d432ae24441cb52929096f23e13c3189b28e8482e88196128c24d0929659c9686510227c4d94e09552441d3514e5848f865065a9281921334c30a993610d4eca310d29c349332262844c8b114b26650caf2aea998f3265bc255391362645082a94666c2ae1cc9b8a352d7714b6445891305360c4842965795726e3541f89b2262648531e01c2bc1936a9d84e5211aa60c898b10761cd7b24c4844993932422c898de29612a26cc198914e46c39a425e85b86113946cd6890b3e324379272662f4399831dc1462bcaa8bd1421cc5a8ee97844c8b0a31dc5e98313c4346589b1922e4458a114e28c5aace107089a1a608a324c970c922628c4a8b15f452c898a316a4ec52c5196eb589c8cb1421133048512625c6a8650e62f46304d96e2845e9022424cc9689317a9a84a90e12a618868b91072bca294324e1824349094928a4b4458b916d2bc538bd0ca9d8434933243088126a2d43046f40cd7))
(br 143
(br 117
(k 5 15 0xb4a8e4c49b9452964e43b9732e2494ab8b519a21c32d3b)
(br 109
(k 9 34 0x29e2a6838c327c2d827cc12c49b88d1521dc508c92ae34c5e8949130c2182a588f2662049384a87f2a424e588fa13e272588612ae424750478a9a523f88130c24e699422f41fcb926e5b82a48494b0c24b48f0b909f2a43893717a55cc11922c4930b71fc3399720e1c4b52ce6142d52515210c268610d61d42487311a16e508b911e4dc648bd11642841c9c93e8182a4498772ea5a4b78b109e056c188f05b41ca487b2ae608850ca28428a5497a30c3990326a3248909f182488a2953112324468a10ea1cc52491126424cd0c32ee0242b8304c329640c5495b54c9a8c91161a612941c9c8a9a4a49cc113940c2e45a8ea4c49f1393344885ac9f2c45b95a1372ce1eca288124e55cb88a79272665488b20e5243f9821942a4bd1865f43989119a2845b935206658534b705b93b524a898634c819330754e423c930b765c3453117361c2d44f93b5f4b38224c12e459c54cb74a42a6262ab9030b94d4b393b24c5b8772b440c9d9332721fc56a4e1262ce5c9370ea4d4989035dc19c3b8bd1cc2ae4dc5ad9b122618672ee4cccb17718634c3a8b11262e65455726652c225831515ac56d392622a659d2924e1570de4cca293529a5558316e5dca988f2529ba4a57830c448852725b41186726e23cb717a2e4488ad1260cd30a9290929e24a9c92d26216e4e449a520e6b392712d1254e4988771a29b95e18c41840a2620e818618d127c87)
(k 9 30 0x44a9651cab92d1575444c94f20e67c4a5911aaa99862a629ac88c952430c7f051c279822ea838c90ca5cc3d8870ce1cc9a97a2bca718f204272ba96e13e549330255531622969485b0fe618812e24cc5484fa72c18588c61394d4cd1375ec5248b0ee19a5bca98618da5c45c9292a213eba8578f209f14241cc30c62b4bd8bd42430c7b1160c6548d516a4ccd10c12725c513052cc31822963c8c91729c96f0b549c4485aa6a131305132664b4304b114515a6697714954c54a06186494495351a24e49d819a2d4952de344b892d1828197727663cbd816d3919a9a953212ba89ba2626a44c848c13545c9291512064c4458af2d21ccb79490b754c6883998616e5c9292c454c16ea996915a304818cb0d22bc928b95d4898d120e524bd34c0869496b24e14ea486aa5a4dc6593315344c0b55144389915a5d4ab94730c9b8d52664a8a2a721963f8630ee0c11961ccc316a4f86149698654cd111614530ca999a30654c58857a6e4945e8b91aa22d351492a567)))
(br 148
(br 68
(k 9 28 0xaa6b841cad9814845e92d0ca4ccbd96524a4dcb095532c2b4ad10e57ca493331e2d69793b2f44583396e1743b84a99658432ca99332a430c5493e2844850d0851966484290921a9286584ba4a21c3b84312a53421ca9a8a2d2c28a11620e66496115335c242c198617a23c5b85129e142658952aa2e63999b424212a68a924cdb0b708d1266b8c91454948689f14e5c95e0a494f2bc8d90728e18c2792d14e68c4fa8a242658752c22845896524a0cb1265791b12e21c5c8d71624b44094759c15a2c44a8b736cc30af434a309513e428952762f52112130aa9830c9f14e47830d55204555b50a726c29d0d23658425e5f4a48c930c1284f08a4b435aca18625cb117230e1d44184f28c2c4518cb49412e8696e0b382ba6e4986f30c9685d19221a5b8771165788686d242204b59b523609425484aaa21a3e8228ea2aa9686349522cd70a987641cb787716f35c4595b2765f43389304992a1142789f1961e4978c928e5e85789f17228c4584a13e35e61953276624b78aa1865b83ca4aa28408538f64cc4994715e54c5c90d16e254a906181143e8aa6595115b5241d56f09724c8496124aaa8409496345a49509528e54d811554ec1d4a48951026043092734a2b5650578460e4a799312a5a4b792720e4bc9d9211b424c1144a9966042796527625ea481ca0e5bc9286d5141895354520e0345343d08f1b4254931961f458841d81494bd06d0fa174a487b35e2dc4989297a17a54c20d7b35e8389d9722f6b2822ac2254a909b8970ea1a4318832265bca384796e41c6597a16e20c618c908a4d87f13e07f0ec7b13b2e425c4f81d88f12a32c908a6b0a4ecb595e2e4a396f20ec184b8fa0c620c6589f2a48536cc10498bd05e91327c3187b1722dcc314e4bc2dc6f304968a11966a832caf06595eaa8c4986594968750da25ab08d53442dceb)
(br 117
(k 5 12 0x30a9b98324e4c4a392f2364ecbd0bd2c461824d2114651c9d92f0fe2bc77)
(br 73
(br 109
(k 8 23 0x139292648a79250ea2543c8b52f4af0d763c4f85a94b13e65c6b98616a61a722c4d296f2d22845e8c924215e4b490946525370af08f3024b4b2a722844a8a32a44950927611ea38770b525c13e1bc23d4714c4844795a13eb38a3ae61622089285791e10cc99451722d49b09516a51c2a9451374942b4bd05695e3d9730bfaf64859709b95eb387f08208f1532bd370864d99315c23c770830722b4970ad0aa0ee26c952aa2e4b08928ea21a4b84a9525b4d730419451cad0c126e4f87b31e0aa23dbb0ad2bc4e4770c128c869210fe1bc1dc87326698608a8a9235c25c429021ec4ec21c50a8a5e8929921825485a8ca10a5c83f82da9247823c4da8e10ea49a61cc42434d475bc1829ca6e1622e45089f12e868a48b99a635c649832a25a45898f0851525e9814850708f0b117a1ae848ad12e2a414c850ea0ee47982284cb)
(k 9 27 0xcb2360f44595b31e2a4928a6abe5e84e54f2765fc8398232cc39390ca23c578b793741c3046f5ac59c5257b2de1cc898cba96af8c390746c4ed5b13b63c3189d8ee2764589d952909771aa0af4ecd705256b27251427cb548453d912360c1484839614ec4ec6195e242bb96e28a2e4b48ad13b272524cb13741ca69611aa49463d1b1391aa4944a9816b46059911668cc086528a5245cad65943a84f29a6b4cf9611aa4948db0a0a90b54e43a89b14e90af6196398908736444e4c32de214d32661131621869b86a9ae1628397a2dc12a618ad20e554c08a79552e659c69a8a2a446cc0ab644c538b4a6e0ca6b97f2769085e8609aea585497313721c6998d226928278af10e24a5499258414f5e4c696e30cbd9a92264dc649691829caa614d1a65e816cbd20e18c3b9671164c45c98f312534519823245b96127232d470324cb26e34c4396929a51d0906a94b1924dcd717a1aea69492ce29c4d96514b2a69290728e27c52c9b97b3025a414c8397b2ce2c5472ca634cb09f214c1092aa622c4f88712a1d4bd8852d2534af09520e59c578970392f41fcd50e62a2424850b210a5c8a110e2c4c30952d2544aa93b4850d))
(k 9 31 0x6f4340ca869a654c41c3297328a4249992d1365ba5e1aea58978cb2f426622c5b8bd32c418a32a63d841c328d54bca596713e2f45790e25e5946496717a2844b88d0822bc324304bd2543c8a32925149698617a41cb50425330f63544588d0c634c5b9963b8618b72b49c89689d92a524468a29720de5e834c6517223c518af2d42f44bc690492a4810b72923b8698514bd305070b75f42bc6199215a19d15a524b734c6494b17a25c3e83198223457839946107204c332c2924088d0b24ec5ac9511621c84861afa63c5b89f16a28c328771060e65490a9081bd2125a22c658a924a15e5b8a313e14615e5e85798632cb489f12a674494a936c30c968cb5841526d93b20e27c92afa24230c8394f13620c538b511621c5bca1236196968a313e9c890a1a17aa38aa9722b416b1e4bd31e5f43b8790ee52c8f34a2bc5189b16a5349c9611066d87509522c36c578d21464f85ea3611e1a43088d17a20c5188b2364b49c87532c554c29611164b4189491210af5a44688b12e5448d9312c23a892153292254db062292b389f2fab285a8791b417a1b6a4b024e525036d4926c20c9f12e254b71a512a1e49d8af30a29c9395512e0f490a1a05ea4a6d89f07a4cc9686d106549820d8a5a5442c25b8a34e4a48750fa2f4b51521b61ec5e9491424a88723630c569a206f304d50db15327c938595610ea604a68609b6a488d14e1071945a9522aa4a8548c15a415e4b4db4e436c5b8f22ca2a692a1a29224e1e45494f17a2d5552a230a9d8aaa5a30a9ca42151434d534cb1))))
(br 88
(br 153
(k 8 28 0x434329525bc3e89b146284b70b71e44344d8ad2ce29c932760ca4f854d0d58c34c5792226a9685b96a0a92dc2a4a72a6284388b5262344449aa25c5e4434d32726b86a98209f2a4498d505496f2dc5389f1833549d98f1254e4d312e13e34cc116a21a6bb521963994d15321a9b82a57926e5e85e9535a40ee51c53996304688cd16a25c9893b2de54d0306996e5c815e668c11a635c255691520af1cccb0af194194b717a2c296a6e4bca8896972434db)
(br 168
(k 9 29 0x890b546cd4a4a5d43c94d1355e4bd11b1dc838ad24e2dc24c990af4e421c4848d9825485bac216e1864ecb1982484a39750c12443aa1a10d30c254ba98281857854a3618641cb51cc20618c479861365e9390ee2a42a4b728c4589f0c124a23c5794f15a2249c8570c31948d881a5e2dc49881a5a18223c25e47a062b45b0b0a06398a497a5342bc86a426585e82f4d715a2449a89f25e53c83a06182868a716e6a8434819962063c96f0da54c568350ea27c6a8b53440ea8197203096e35c6089105796e5489317521ca6a362f44590324e1a2b7860ca94342b45494e0ea5c89793b24e524be8939724b4a68b50b94352112d152aa85e85ba1a2b42b4c34941822869297529a868d115a4f8869392a641cb489518228e2d4979521968189797a2b45c9aa6984496321a46c4b94318f2dcba84ca0621c2257927254ca68449822866a8b51362b45e9d61391e46984d5392bc5852d2922a64884ed214344b56516132ca684492a14923cc11492c25e42a8b91a6aa89c927172928a9925182554b09522d4db)
(k 8 26 0x9b849d35179344a699a634335490570db23d2d0549a64f88b12a0c31523445aac232d030d10d134c5a98d29a5d44589546c2063c89114e2dca59aa0aa2549291b16a1b6c09670db54c968711a63540ae6043c8cb0da58ca58a924a6d92d186264538954dcba982031a26344c192f29a56c9290726e524d30cd30cb385b9b61b63349736c4995b0c325c3485b0ee32c308a923609e5189114e2546a89f23c2d48b0389b653416a2b8990de49465a6e29c8d9820c130c698a186092d32c4b89b20e5245393e36d034e456caa85f16a0bca69672a64dc4389719a30c2dca93ac13611e164c33041259d15227c438b7a4a34c6890326a1c4568d52f25d43c97a0f226ea488b13e04a91ebd89b8955244dd7d24a2d4db06da6e5484bd4934c2a53510308b36c5a92527263c60ac234a6aa621b625c9684996e5c81d4928770f21bc4399a161334db13e2dc5d51b116254758d51722a50d)))
(br 144
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 129
(k 8 30 0x21a224b09861043192d2664c4c108f2b4a18770c9194a286097210e41861a7222c5485096a1824e4eb0eb2f4584869492ae58c4393b26a21a668b09422a434c650cd5145684296a25e5c843906272a18bd11652d0751c3d857826261a8e6094925a21c2a47592e23ca290726a2669c8479a650c9310d1021822aa2b8a951c25dc310d6b43058114b5ac3044117a22c186488c628e3ac9f09e1864349507b1cc30c5799a0c322496931272479961a623c7588729e224a88db0a725caf90756c0ad1122e4c328a292a88792721dc4589f0f65395b12e2846490716a2a4578eb2be36c7f1aa1aa5dcbc85ca720fc3184a8de28a36cc90af14e2b4bc945272a6829d512f4d38cb2862d4d7)
(k 9 28 0xf21ae05196e18d4b3042785f1531fcc786f0ee2442dc9f0a360c2a5474349c8548a796e9a851ace0698a997a5b92d2765c49a9ae27c5193923659c3995e16e5a80ee4c4b7434cd03f9964dc4d96728e31a4fa261826646a9371421e4bc93916a2e45790916e54c9701ae609314dcad14f0815c4a30c14249d98f2a626c3f8a10cb2a42a4731a617a304b514504d2625853707325c60439ae2578214d70ea13c3d88117a34c19cb527244ca382a53927cb90b50c917a4292d2625a4658579a62c24c43f9470ee6697119417292a6a2c25e4182578651368489528e2e49b93114232c66a1a6d8659632a64eca693126e59c21c5c88f0be5498b1aa5148493318625c3ba5e5d43c8cd1531725844393919ab38eb0c784a89b4bcc087718622c4e57514949c6045493e12ac89a609f32ceb0eb59c1864792d1121dccd08f3253551c28e112758b54d48494320e584c688b292a5820e25ea994b2ea4e4989613043b8911162e4648b519aa38d35bc34ca19372ce52d71034c8388912622cbe895276a496332260cba94b2cea38eb56c4d4af0930b54d43793735c34c32c424c92ce1e4ab8698af12a54cb59571dc6b861136548d51422f4448b9186212a48578d354425e5792261429284a0e15e32c9796504d04d1dc2a492912b08585692ae9884d9a60ee32c6199a0cb28eb0ab63122e456c9291234c659270eea8865b0a186584648b92ae8388492f0aa5ac3b98d2a255d49304304668cb8ee2f4eb434a7)))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 95) (hq (96, 1) (by decide)))) (blueAt (p := 91) (hq (92, 1) (by decide)))) (blueAt (p := 107) (hq (108, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 95) (hq (96, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (redAt (p := 136) (hq (137, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (redAt (p := 142) (hq (143, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3.result
