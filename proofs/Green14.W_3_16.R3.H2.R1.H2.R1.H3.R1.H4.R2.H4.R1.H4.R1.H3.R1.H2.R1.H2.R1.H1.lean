import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 5 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 183)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 174))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 192)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 201)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 192))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 219)) (Nat.shiftLeft 1 115)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 192)) (Nat.shiftLeft 1 201))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 219)) (Nat.shiftLeft 1 144)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 192)) (Nat.shiftLeft 1 201)) (Nat.shiftLeft 1 115))) :=
⟨(br 135
(br 69
(br 113
(k 1 0 0x0)
(br 109
(k 5 21 0xc195b12a1ecbf91925e27c678a117a1dcaa86315621cd190709b48ca988f)
(k 8 34 0x474a78314bd1924a49090b23211f2e4e911953c9a8a5256354868cb0b94bcb71a233c32c9291926a4bc8892319ea1850cb723e4346291136618c4391d1ba54c919734ec23c2e4d525646432cc919e18c6288716247491a620c932d1301654f2e49a92f2622949186311a254b395926e4ec898cf2ac088adaa1a164dcbc97b13666cc58bb8b92ccaf885a9e5acad91f12b4ec2f4c512b5cc8691d2a6344829070cf32c899ae0a9a564ecb90c633c438dd2463a51710b27c32c829171aa2c4a7049a2641459849a3a48c468c51ae26c3189f19e2868897e2761434451f13b5ac32c7b11f264ac8a19ae26233d2f1312dc4948111132450c9da462865989d92324a35c5998a20a494b922e2764bd1d1aa0d253ca189523e3444d91d1ae3148b9251668688f9432b259cbf8d72d644491aa629e13aa193714f474475732765c41f9231aa2dd0b06b96648cab0711361ae8ea26618e7)))
(br 177
(k 8 37 0x25e17a24c60a561828c8498fa6b8990993144195342ca38dd1d2434838434cf44c2528996647c4f897a3a48c3a48389eab64ac8f9432dc48d310cf0f6504bf09b0959561c45689920a33ca98d529a51c4f8e91728585c9662dc8e844d2b2fcb51192224748690733651c5f86b90526a4dc8f90d23a374838bf5ac89a9e136136599a21ae5384150b4ec42c2da888d525e9d8b3a8613e9b84c94343418a85b46246599861aa33c8390d26227a1052949ea7635c42c470e22346285ba6a29c488aca4a2764d852a9e1568c90d1214c52b0ab0ec53cb310b232648858b330c11a68cbba520ec6291f29e50c5452b2328989593b10b35c538d113b33ca68e913b4348c96728e3248f931186c789883ba864ecc7a226586294f1868b8e712f27648c50511066654bc8cf26e2b4a9891a2e18c45cc117a2644dcc30c32ccb09072326d8e3)
(br 189
(br 113
(k 1 0 0x0)
(br 109
(k 4 13 0x13b1861dc8c96726e4bc3d97f24654c47907)
(br 115
(k 1 0 0x0)
(br 101
(k 7 38 0x948a78a6b02674c79732da2dc9798b2920be4c95f14f51d2512f4149e93b2861c4688828a69863550d14f18a4a46a96b4d4186858b32862646aa6e276468c919e2165288bab60b50ed110b947c7490705ca1a44430d17166988869252d656c3d8ab1665648290b1dc50c5ca320b31724ed0b2224144c93d20e1dc8680ed372ee414af8cf27a4c4ab23e216958a50b32868c9732b620c479ae0d730c9593626e4acaf91f29e50c6292519246513)
(k 8 39 0x2ce928b526ce92522949aa46374869191261ec9b92b0979d28582cc6084997a126d38a52aa5e50b2d64148691d2ce234af91111e1ec9e9072b63148f89b10654cd72861569d8d12621668989f1431ba1bc648bd23a5045a9371ae4ac8585a9262accf06e91d2dd4f0d729c33c599052465f826e9d8314b6a761da221a25284c53b2fc4dc2727a0f6978a720a48c5b891a522e40d150c6b87632462a1a123495130a38f6b38589132cc4bc20c9294f25a3144e9ae4a50b04e841a6e4f46791d35c8691325248cb593216653c9d9231365586893e08ea1a41494a76a98d530c4ad17)))))
(br 57
(br 113
(k 1 0 0x0)
(br 21
(k 7 32 0xcf2462cca78c306b88f1424c8ad0b92dc888932b2354528cf1d23750b1a22fc20c538bf2b648c358a515a374898ab4ec8b85b90b4ac53c9d92b2b657c6896d28622e6a8618e222e9888912a29c5587519e2166b91126a21635c9593b2646488898a1023b85b91a10511a4d49895b4ac7494a1728c867a2665848c658ee2cc9b1ce24630cdb)
(br 186
(k 7 26 0x3b1ae33c5f8e70c90e253c5b868a621726a8d718a444cb12b12f2dcd99472e657d8f12b1263d865a2e2864f8679232562fd530cb30c21a9590526e1ac5f92929a29c678619a24446285b93e54c5591d24639c6e9134ec32c5992b1ce4d850cc3226318928e70cf35cb386312518a61897a521bcb589bb1e27c5051d0e751c91953052b2648c4bd774ac4ad3b14f3748b8e942c444a78cb2a656cdb)
(br 51
(k 7 18 0x5c92b16744c8e86597e16e474b30cb256988899ae39c32cc306ba4a24c649590ab53c5846b98633c738678c914226c5b9962946e8d51d285850d2b21627c8f92325e39c678dd22254c89a7618617a629b62566ccaf86316221ca990b1863a48e8a71ba39d17)
(br 216
(br 24
(br 198
(k 6 16 0x34495874a2653c9283b0d522635ccb12345c50cc309ea2e2fcaf94315654c3552b24644d3b07716639c9b15320e24c9591318c4749b837a3229a5dccb2b248c738cf11d2f49d87b14a37474a1616e26cdb)
(k 8 24 0x15b16e5ac294cb11d4642cca70d1234628ab12b196a0895a2e12b2e489a9e20e32cd70ab1664ac9b1ce2866185f8cb2269d8898c318c32c494b71252b45e96b0de2ce6186313e3544dc990f654c8b9230b94ac9d8dd1d28589d91124a26c958ab1aa0ee4accb1433a44ad191251d232473a261962dc618630de27ca9865a2e26e4c92b0c51ae5e93b0f63546e8e942c4ac6a8c343569117246166619b60e225e658e71661965b89f1194ac48d1707130c50c434cb22244d3b0ab25632cc507716639c9b14324644c630cb2e6294b594f1252e48e91727654c4c8c31ba48c74a1625629a989b6a8892849a562cc918d11ce14a44ccb089996a791714330c2fc659134ec2ac958b31ce4d8978d520e24c4d92322645c6312b18650ca99232fa2949d91d1663a46e86ba328589191736d21))
(br 18
(k 7 28 0x5e96635c6783b1ce2562e43b8b307744c628a532c17e598cb1ae6cc8c95f63c35c898f62e648d1713e16e48c9583b10724d53065a8661855856d2b32c6e9134ec1dc598e726c48c4ecc322631850cb72c24143793529a4dc9795915a264888599ae2c49189f19233c528e70d71966193b14f3746a8e942c54c8b94f1862ccdb)
(br 9
(br 78
(k 6 29 0x2dd251d2374868d111e1ec8391f22e29c6785c9965ac559310ee2fc2cd2b1ce18632c679ae0762cd1307725639c599361563186189f15626c6e9732269d8618b71d241c418d154c17230c509962fc839260ad4ecdb)
(k 8 24 0x20e276658ab13628648d2b14e2765f89596639c30cd712323a3a473a26129232658bd1324148e9111aa1ec6e8e942c26cdb14326235c4acab19221c529131ba5349d91d13e2cc7389d9861ae24a6589926a4dc6793b1ba39c618e942c44c5693b43430cdb10b15636c898e948c2e4414d71d22948386b99e234989130d148c444bf0d72cc738529b619636c5590b11a2f4c30e91ce35c85a3a19e39c6a9291b62c456a1a3752112b12b42cc186315616733d1314e2fcc786b9664744f88ea2e2947388598625642c55a4613e42c559134ec42c444d71062fc61aa6246196619b6c08a78d10ab35c8985294f216534c789932c2dd1d11318c23265a2e27c44ca710b48c444bf10b2cc35489a1a39c21cdb0db2d632c558d72166185657714953c898d70ea44448d1d14239d2566461))
(k 6 15 0x14316744c5994f1860d72cc678931863750b10b1dc30cbf10b156958e70d50ee414628a5132324888d71862cccb15b0e242c4198f1ba48c898ab1361ce31a761862829d9b621a106958e91b629d17))))
(k 8 27 0x65897a5648c5382dd1119662c978d734659c5598610654c89a8618627c318ab24c4acb5a320ee4ac9b11d1865983152b1ba4647491142c2dc598c32324448e90722639d4f0a7a76196619b60958ab414cb13635c5e9351a22644ed11262464648cf24639c30cdb12b1b648d2f11f1ce4bc6d91e23e4651d0cb0cb47cd50cb41c474e95042fc42cc30c335c9886587744c42d2b10b0c332cb31ce9289d92b0762328586b2a636c91865956324588bd10d30c3b89f1ce33c3191d2be29d17))))))
(br 201
(br 72
(k 1 0 0x0)
(br 207
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 21
(br 12
(br 66
(k 8 24 0xc31a22fca18b30d742c898689d22268688ca5620a41c8c94d2623a4cb0c31ae50c989232569286790b0d72cc9892b0b32e46a8c926a3144f8b724629c44cbf0d727644c8687b1a250c4d9861724a46a8e921a1dccb6943a46b8a71a225213698885a0a61889a1a21a9585b50526a47c8c8e932c4748993539a524bf8c52864644a9314957512b058a566b877136132344b30bd24a1d8558c60eeb589f0b32fc918858d12dc4ec9591329c54c9891d24a4344a51324642cc3484354a191d24a53443895a7626c8887753c2dc678c30c621c8e92345c738db)
(k 8 26 0x304d712b2cc35ccb14a2265c8659a25ac5f88893619e9182651d2dc2ac92a620dd2653b12b2264744395353c276658d517e538e71131962868593b2d648c4f95330c30cdb09d97230c4388f1b648c8e8e745c47426cd712b5044bd3d32a3149a94d2be54c8f9470cb50c35d6b04d95333c3189f4ec9885997e1d2918a193b31e2cc2ac7b16142ca99861964ec95a9e19642c749311ba48cb713b36c32c9588723a36c91a2e39c4f08e8c342cbb93123e44c35d2b0ee19630c8f9111664d8e713e256a9885a5e21631895ad61863d8958cb24c4dc898c312654cab08e98623ea989f14a4ac858e72269d86193b2162ad2312b2262fc8294d10e1569d8e753c53c529b60b932c6188723a39c6d92345c6d))
(br 222
(br 150
(k 8 27 0x10b464b89351aa4c4ac91d22621691891a521ae8886bb1e45ca98b7092a16958899d24ec2cc6593b15630d050b51ae44c65891911166a186ba5604b32c6192622674888a7621632c558c34144ac749231865b89e196196b398f0c65ac4f9172a62ac5648c95322e5046ea161aa9593b11d1a2828da24a30ca193516e54c949232763444d8c52224c48e9071ba44c4ac85a3210e35c4c91d1864a4918dd24c1a4e91e42c26b92b23e54c9a9292464449891d1ba44c749191250cb50d4f12b2622e49196b0f668888a7622632c3e93b16e30c599362163a48e92345c3d07b25644c4da1a39c30cdb)
(br 186
(br 109
(k 1 0 0x0)
(br 139
(k 3 4 0xa730c8e8e7)
(br 54
(k 6 13 0x8286ba523a48e9112822e62e24d53756432c95a6221624c61a5e256a986191f16e354568cb25644d3b1432762acac92b21654d231472264ed4f)
(br 66
(k 6 27 0xd68a511e534a393b20a4a4a99432264649a89d9962264c96b11a1ae628a193619626c889a21665f92310b1565b889a9e1ae2fc8994e39c44cb69432763546291113e2dc2ad5312542cc3)
(k 8 27 0x11319e324658b92622dc42c4d8875049d9230b32fc44c8895353c35c5f91329c7384d8ab13132c889531aa61839cc2a624a49a93d20a26aa48a1b463a450d1911d22650c988e7494494a491922239d4f10b1ce3548891d11f2569d96b2a648c838e950433c7390522254c569a25a86191d22650c8f9232a65ac9593b10b414464a19051aa5ad0d0c34442ac65a6a1662ac6310b27c5f8e712b17e5b88898a1864ac9b12b10b35c63ccb18a2dc4d8bf13e39c286ca8d115a4648687d29e324619131ce5984a12932c598e71dcc10ac96626c558c31d244c8c86b86f1868e89591353c4948c92b4c432c8991d1aa48c32d112764ac74868a0a5a88e90b2864bca994f1aa48c9d9052225345e8d115a18c838dd11a186136599ae1665f8c5304534a192b1963150d1ce2564ec319a318653c918dd2dc4f)))))
(br 198
(k 8 23 0x89a3a27ca996b16e4ac24d0b17e39c4a52315629a494cb1d20fa8882794931444c8e8b91ae39d1912b24a4c48c91d24639d171131ae2265991d24628642cc30cb4d45c8444c331432cbf0bf23e5b86192b1664d8e708ca26474918a1a2224ac79172a61a29d86aa563a434505065a323150d0c31d223c918dd2dc7389e5a8989b62563a48c84ca3a256929312462fc8986591923a54d4f10531e4acb395329c7388e9232164449d8d513e54cc30c336c494858e921a474738db24623d171e41962d449a165ac5ac928e744c4dcd112f30ca19111490e944da328220e50d4f10b21a32c95a76186a985b8cb25627d3110b2522ad230c31d223c5591923a39c91a2e12326cdb1b450c858e92322a68e8959434949892317e24a29464a2627644d4f0d717e44ca71ce24624a5994327627c5b855aa61ae8598614a30ca688723a48c73a2e36c85)
(br 204
(k 6 22 0x1ae8588ea5e5049a8b722e47ca792b2862268689590b41488889a6223aa984d865a5644d3b14323e918899232fc26c9d865b1e1365987b0d72c285865a2e54cc31ce12326cdb)
(br 66
(k 6 25 0x5044789925232c414b923a44cb586b98a4d432ca507d26c494bf0b11ae2e4d11254c432d3b246132344b713b22654d4f13b25644ca71ce0ab4744950b24627c27d3b1431ec2ad5330c4ec958e922221c8e9231ce8b8db)
(k 8 23 0x51c6183da2648c4f91f2a61cea188992923e6589b16b2463b88686aa4a95832d131ce4454f11f25627d3b12b2164ecca96b17e24a8986593248c264b71ce23a4eca98b70f642c9198615644c658e753c4f0a789e1f4738ad20a23c868dd34432c32cd717229c1d8872a626c918b70c619642ca998627c27c4d97e39c54c3a51328639c959660b350c898e92224ec8e9532462461728f91330c23a898cb43430c7488f246374b71ce2796a24a50c979192ee44444d1d26251c8f889a7653c4f8858b30c65b88eaa648c44c9197e39c26c35d0b2463549d90d1964a4a99861e8a792b14e39d170c30c348cdb11325650c738c79861ac50461a16216978898898a6ad8858c6256b586193e1863d8958cb23a51c9310b54c4bc6595618642c55a4626e4349892925642c6e8e724644d3b0cb136414738ab2224ed4f05c99630c4391d1ce48d170c336c6d))))))
(k 8 30 0x15635c8995b32a5dcb595f26a1ae97865a8e27c8f95316e21a4652b11353c42d0514344444d310859969d8a1a461262ccbf1ce2861a29d98f16e2b25850b1431ecb5868aa661824d2b21630c4391d24639d170c336c04f47ca99861ac4d96704f32c2dd2b09b19686895a321dc2fc3d8c639c4acb319b2ce56c6586b2565ac9d8e744c4142ac599ae2565296726a4744d4870be4ec35cc32a648d0b10b276444868c310e474918e745c4ecdb634474b690b2264a48c9311ae2169594f10b50c42c55a0a1569d8859051962dcc30d71864c4919071d28886592b226868e714f36d2d0b311d26e898d71192568591f10b50c4ad3112b16142c89a7648c44c9197e17e29c8687b09654c6b92533662c4d98f24644cd18cb16642cc31ce1866d865a2e19645ca98db53d21)))
(br 12
(br 139
(k 4 10 0x1569d89d98623c918db14e21c8e8e7)
(br 48
(k 8 28 0x30c898cb23242c538992b24147494911929a47468a5226e4d49d94713eb58319671562cca992321646474a821ae5052b0a199644d0d113222474ac9352462fc988e749447442d2925e344ad8cb27a4c4918c7a7625e4dc9a93b13eb584f95334659c8395b16648c859191d2a089889e9969584a4cb2268688e8bb91d35c8994318a4d45f8d526239d256942cc528b935a23c949531a25ac5b9952b2474738bf10630c918598e921c4ad7712b32c48c8e93544c48c959134c432c619132a69da5a1254ac899531862cc73a9e0c353cdb13b2862cc4f8899564bca99230d74ac4aca70b30c344cdd97324654da312b346ad8618dd23a4dc8995b15f33c9a8e75ac276618b326a54c918e950439d190959ae3a50b10b10b5649891349444c618b323239d4f0c336d21)
(br 51
(k 6 21 0x10b14128644c6889b35c5c91d13e2165989297723a51c6896b2a62e5bf11d2dc44d310534ec9185997e13244c5991d2b621ca9a9e0ab32c5f94e39c43431492a1648c898d530c48cdb)
(br 54
(k 7 27 0x484485252d2192415492522164c88996221640890a6a5349e87390b5e444d7110b54c4ac6a894a4a42d61113125465430d717239ca99a21269186b8cb20a39ca7113216354c306bada8886189b1cea089586ba5e504a695317e27c62d475dc3548e9111ce48d3110d12b32c6b8c51ba39c6889f24644d3b11911a2dc6195308e3147389b53c4ecdb)
(k 8 23 0xb592b18a5349a92312357c5b8738c6232a788998627c32cada86186a985e91120a4d4948b72b24746e8d51d248d0b04c98632c6a9134ec53cdb0cb0b34ac9a8bf31e314918e716e1ce3188998627c59c9595b50c30d530c331e20a659134ec68c2cc5324a39c9484990218c3796b0d754c918c342c30cdb6942ac5989aa2648c3d8e71131aa444c30c324644d1d0c320c4946192320e498899961964ac91a622524148e8e71364454f0cb22254c4f8dd2269d8619b6968658ab16e20a598e718627c30c32cb342c30ca389f1ecc78618c61294ac8312b48c48c618e75ac30c859134ec4ec55aa61724649d935262474619231ba39c931b69085252b0e942c49897a7a314af95329a4d48f9470d7226a18659134ec9889891d27618cb724628e50c9d95325e2dc6a98616e30cad88723a18689a9e24644c598a72a65f8e70c336c4f)))))
(br 54
(k 7 20 0x58858a265c442d2f14e47c4d52b12b1aa42d6110b30c5b54311d5044ac899a23468886592b4c42ac85a4604f30c4c9732b6584a189f1a248c89a761351329d86ba16a98828c323a23a898e753c256a79b616e32c618a710e47517)
(br 51
(br 139
(k 3 5 0x9585c99636c618a7)
(br 109
(k 1 0 0x0)
(br 78
(k 8 20 0x22628eb38d531e4445991d13e5ac738c30ab48c23e6592b4ec4ad5314912532c6291922248c6e8e942c464929431864149186194325e3a491a161968688c90514142c6aa562b288855aa618627ca991f24644c88a76cc85c838a2635ca18c517e3544d9111664744f8e7186156918498c32569d95306ba3a41488888a3254c918a51ba3a50b634464af9372b650c978e923e53c828d523a39c619110ab48c23e6592b4eca984954123a4148888ea3248c6e8e942d75)
(k 8 24 0x19614c418a72264ec4b4992a627c918bf09914e5986f0b92dc32c898cf2a648cd10b324a4644d91d22254d4f1ce14342c8993b2a6354c33620cb3468992f22263c3189f2d65046192309296630c2b8d51ba3a491a1620a42c6aa5624644d3110b54c4aca989f23e44d3b66419e68d131865ac918928cb18a3747492342c35c6ea762524652b0cb43430d530678b31ce8986318648c464658c51ba3a491a1624a95865a1a216a986b92b23e43489a76cc895865a864dcb88992224c48e88598624a898958de24aa38929135cc4ac899a2186495bf1135ac44c95a3e2569d85592948c4ec8692523239c88a9e216a9a5a3c8958d722633c918bf08898a2dc6a9862822949490d1d2464689311854448999639cb5))))
(br 39
(k 8 26 0x20c598c324644c32ce90c323a4c4898d124692865a6a2324748893b13e54c4692b1aa48c32ce90c3415990b3a264ec9592305c9ae3750b0c354c30d354b41a2618c619662865852a5648c748dd1865b85585699641c919131662dc6e91914e23a44ce91071ba8289493711e2e4828b334432c989532562568990524629c29c3e9662224146e88d246688495111322dcc3664494658c326248c838dd226226748989254652d0b718644d4f0f430ca18991663445c8dd22619e5688f1aa41c918688dd20e5b85b9d25a8414cb22247491867a2616e7486b9432562e4a9a321d235c919432763750b27449442d2b286324a992f0cb444479071aa19674861a76196196688dd20e8292312b1d221c918c31ba5b84a24644c598a72a65f8a99131964650d1ce1866d8958db18642ca395f24629d17)
(k 8 25 0x26ca18cb0f659cc79230d726e4646291d1aa2dc6e92342c3753b125434494a093123295885aa62763a48688711e4747392345c30cdb0991aa3245e8b70cb4ec4d86f11d33c504829113442e5230b32fc44c6591153c32c8994e39c50c63c65a7644c859861866d8a793b1b65347388718629c8ea2ecc88992b1562cc8e9111ce63c5ac930c62226189f0ab48c30c959612861864fa76286a98ac9052324748886318a3746a8e9246858529b612923a8989318a48c738b70e718c44cc313e2224acada8613e4ad3b16b54c53432d2525e2b4888c51ba48c6a8e9162858619b6d28928d72e232c8893123a1bc4191310b30c30c8990718c42c9f14325644cd110b48c4ac8994d28e39c6189f5ac4344fa7621630d5312920a47473911276a78619b696853cb91ce21c6191d2be29d170f4c6975)))))))))
(br 113
(k 1 0 0x0)
(br 192
(br 66
(k 6 27 0x2264d48f92f12535c2cd2b0ab4c42653b0be2943e941172354648c513e48c42cb70b353c5389d89b2fc8b85b895a0a3246a8e921a26c899962764348e9232522e48291719605a858d530c738db)
(br 60
(k 7 24 0x1661dc5595b29e47c7384d9861ce628b725e1863189f2461863d98f11914344c61aa645c3553b1294ac4ed0507d10e24a6b9112a64d48c88d1862f49d91d0b319630c5096b25e4ecc51ba3a491a161061968992543430cdb)
(k 8 23 0x2d6679362dc5f9232761d2558d71ce2fe50c559862762ac7b0254ac1726b87b14224c9b8599d23750b0c10b72165c94321a2528993115a658a192325644c858ad1a2374748e723442c8e91110b2ac7398a1865b49190514e57cad88d1662ac628b72560b74950b1d239c2821c4b918a26c5b8a198644ccb2d42dc6e88e96653c538bf1ae414494559311a22e46a90530c2b52b117136868e710b1ae294ac8c3226658321866d8678d72563245294329e45c2ad3104b2dc42cb921a39c6da321d230c3589b1662268688898a2da8286ba32252958e714f1ae44c628b71866589d9231563d8948d72ee4acaf95328e45ca092f2b24148e835cab172628659d24ec6e92342c30cdb0f426c9d874a2650c8290d0b746462892a5639c2cc888d520a65850cc32563189d8ab1ec2866b9372564148e93b24637474a1636c32c9588f45c67)))
(br 12
(br 150
(k 6 15 0x16e3a4a189b2524d49d9051134349586b931226658559251ba858929112624748b87d1722fc5ba3239c4c4db)
(br 180
(k 7 23 0x4ac598d710e2224d8e725e09c1d8c31562569196b0c627c30c7b14f2b64ad5306b96632cb58b098637474a1625663d3b1b625623d1710b11147c559131aa41c7485b8ab26223c4d85598659849a56226868e710b1ae2946191332c53ca193122639d190c336c4f10524644c748b312542c44d2b0b931435c89931464868e70a518644ccb0e922239c9b11936c6d)
(br 109
(k 1 1 0xc3)
(br 210
(k 8 23 0xcb0d749491865a262e4a08a3a3a4ec44d6b08113248cab0d72a648c5b89f1bc1968591353c2cc5f94e2a618a8591324626cc312b11e8b87486ba162dc4f52b286414919410d753c889311430d742cc30e920e3d8268d714a26c5691311330ccb094a2686856861a1a374a09234ec32c6193b2465f89e136172598b70d722655867a824c42653b12b156a78a713b1365f9171051ae34445ca513644ccb11303b4ec858859661ec6888599626c8b9864286593123a5aca992312630c3d885a761ac32d1307b56c44d2b0cb4341ec631113141868e88f20a4a4b311318a5585c8d729e2ac98a3219e3a488936368e7)
(k 8 32 0x35c26d131962e42cd3110b4744754110b12626d4f2761ec44d6b14d23a55885838aa618c918b713e378598bf29c73854d3b1362dc9190b1aa6186588f45c3447489f1724f4a090714e28e5988f1923545b91723e4bca794320a44491931125216618749071ec42c9591315a45c6199611130c89a7622e2266589b43430c5b8c522248c8c97e39c4f0c311a11a868c51364447489aa3a226949191ce2765b83e893196294439231861c46a9612e22c4888e91ba8590a1434ec359232262228592b26e23c2e47496616ead88c9132ac4ed0d1ce14a30c899960c34a4888e726c6d)))))
(br 222
(br 150
(k 7 22 0x2946b8a192b44cc789f166172af849aa62dc4ad230d504a618918f621a44d3b0d72265584ecc315631450cb30934ac35c899960ee4ac9b0f4414958ab2763a4899350e91968888698a3c85588f986294688b90e245c538d7256252414888a516e658629662224749b2d44ac898c62c24950b07d1ae2e49294f17e2f45ba3239c30cdb)
(br 180
(k 8 27 0x18b2d626ead8b726a2ac8c8d72560ce3a4829112823750b0d14ec44cbf1ce2524648685d20a2345691132c32c958a745c2dc558e731450c3b92b0fa2fc438b71ce4bcc785ba462866196b0c627c2ad530c31ec35c628931965ac314c31ba3a50b12b2a69d89588f45c42c559110ae2045c8c52261ec304bf11e2b45b8dd0ab2268c9071aa19e74861a1a29e30c6b94326244ccb1ce2784a12624a598439563444d885a562eea0867a622269d859a9e2263e86b94e24a5f9171412624a48991132c738a78a3a264ec8888128654c6a90d30c3d0988d732ca98630f6474619232d62ac47d3b12923239d131290b91ae32c32982644409712821ec959052222f45888c98a3a46ea1622620aa1a1a3c8858c30c34ec8992b0d72cc44c6b8cf56c628678c322e354a095639c5cc47d432564c48999609e50c5987725639c9b1b44c4db)
(br 109
(k 1 1 0xc3)
(br 186
(k 8 22 0xd723a3a4af95b2a650c42d0517231432c9b10b4449188592328e4bcb713d1a250c8998623a9d8898c3276868318b3136474629192fc738918599d2344495131ba2fc62898a862269584c48999e3243e93d16e8c8a693d22245c9891315a658659132524650d1ce2789290d1294ec8892315624a898ac9d21868e9191ce0c34ecb7094972474b587b19e3a4659171862f49d92329a3750b21424661894a262267494320a4644ed2b1ce18635c6289b22244ccb1432462ac7b0510e224a588d5102444a6923149314748dd42c6d)
(k 8 23 0x12511d3a4888868b914a2ccc32562ac5f8e70a525220a85911226658858e921a30cb7094a2635c9891d1ce8c83392b11e8b865891a3a62832d2b276226559111261861566b9532762948292b42c918e90cb2fc1c43e8931022e51912b1965b8958b326c73844c918bf30c2acb30d62dc95835d2542c4444950b26244ccb1133a444c888ad22e4745b8811728c8e713cb50e916635ca1931276444a992b20a2164ac8992645c35ca713b2fc2dd0d10b1ae4c4bb8a3a2626c889962762046a8ab2264348b94120a618e70f42cc26ce919650c9590d11d3542ad0516e2569d91105c8d74949592f2d645c6793b1d248c6ea1639c4345ad1328639c35d0b2fe4bc8b84a50b32c47d051aa6190a1362266592f29e0ec438b30871ac4f91711324c24c631135ac24d5312930c738b70c34ec30c7b1252ac494bb941232474738cf1411a335cc31d23750b0c3216204748ab48c6d)))))
(k 7 20 0x4ac898d52524c48891d16e2ac21d230f6286564a09231ba85889a762464ec8598639c53cdb1350c532c5c8649662fc6b91120a2dc5591d1135ac21d230f60d753c9792b19e17c439591d248c6ea162262ad3b0d72862868f91321a5ac47d53136618e713b36d99))))))))))
(br 144
(br 81
(br 57
(br 60
(k 7 29 0x1412dc689071922f45691f1ba4dc478bf26221c33cb38950ea2049491d18a2e4858c917a4ac3ea2606a96e5ca4a2463b89914e0b74748996619e8b84c917172658194cf16e5581f44ac6f32c228b71d2374a51170a710525a15c448a747ccb1d248c6298624a45c8294138c7384c8c318a6d8828ab25638cd7)
(br 30
(k 8 32 0x588950cb2622949b8c91624748688911e41c5691a2f433c7b04e196958e309298638cc50ee17e4ac8689325e1bc3b88f10e4c48e9171ba41c898cf18c44c5fa3225623a718c32dc19e898e923a3745c8c51aa47c3e8a72562dc6590726c23e6187b1c64f8618e312b1ec4d9ae39c16e959661ae2345b95612320a2e4d122e2dc5f8e30ee1a24949f14e35c598e71563584d92b2324348392314219e568c918a18c588bd23a27c0fc9293b0424a44c9172dc598e91863750b1070cb30cdb)
(k 8 30 0x13724622e8c92f23e1ec3e92b0ad42c5b8b91aa2f48385b9d216e628a10cb3242dd1d14e23a598898c91721366589f1665f8a09c611f4ac2e4cb15648c678e31328282fc3d86598a8f8e91924f49891d21a1dc415170962ac8592330c30c33d131c626c8c9ae3747388f848cbf44c748770d622e8e8b931627682867a1a13630d0b0899a23a4ad062986538858e94ac44cab14123a53c988a7226838dd034972434988b110e324899662566b84692d27a4dc868cf26241c958c911744c30cab113464264d70c3314314648ab11e3b8619aa26c5999622637429d5511e718e70c40fa5289b0cb30cdb)))
(br 60
(br 162
(k 7 20 0x5c89286f53c2dc9914f21ca08a794a1a29d8958b912b44ccb0b92ac2fca71111966b85b89f15621c6e9c614a48c71a2e24a1723146a9962c48e83e88d1624b4a191311e8390d24626432cad166324748dd42c6d8e71352823148e92317a3446b8b71363546d87b1d220a234a711d2fcc3)
(br 177
(k 8 23 0x26c5c8c31d236c98886a3a19e32d1311338c44cbf0c32ac434c912318636c528c617e30c719ae1c645ca190d1b6628989134642e49286799644c618e942c6e8e70cb17235c6491918a2768586896e25e988899c62828e85e8b72641f44c94a19e8b88b87b29c6d89d92320a36c8591d27a2fcc31ba39c1f065a5644c6893b1ae38c5592326232442c3ea821d28e86b871a3a2349909929433d171171ae26ca71052163a4919861866d8e71ba1885092526e434688ab0cb3548b8cf14e3a433c65a2638c26c629ae1ae8c9311921aa4749197e36c42cbe87d14e2045e91d27a2fcc31ba39c3d)
(br 192
(k 8 24 0x354474bf19632448d0521a16e558a708723a26cb3083972464899231928584d9c614e6d8a092317e444828d123a3a4c30e317e464629ae3747389b86797e48c8b9051922941aa5c89da9a2f5411414744749914e36c42c898db2462fc6891d1d26183e8a71b653c68966136718a18e318a6b8dd1ce0f85b8c322e48c9590517a4647490721a42c474988c914e5986187720e24c5992b32c678db0ad1863a4a50c51366b8dd1ce2262dc8690716642c829192622265585f9c621a648354b91364accb0c333c6d8618ad1d25286289b35c6e8e704c2dc618619361ec6a90d14e17a1d86b1561363246a8b320e4accb11d38c678db11f15a3a4a50c51366b8dd1ce0f8ce22232c6a8d11d241c5b86aa1a226718659ae14262867a3224a4650b12336c23c4dd132222646b956196465170d123232c4c89511a33c6d8e323a35d050b915a41c6b91d1321f47494a12a294c91ce3743d)
(k 8 24 0x1362825c8b30dd4ec98885a460fa8e89914f294538ab0b335c8b84accf1921f46a8a71666588e8d7136718e70a536c1dc2e46322e15c5b874a160f6a989f20a14e6d89b98a0de559862262c45e8d51c6324558c51ba23aa08678c61c65b8e70e34144ac89a322223a5230a736c2dc7187b24633c6d8a545c26c2c4b91ae39cd10c512b32c4f88f1562cc7491319e3750b11d1022e48890b1aa3a48f8db13e414a98ab1ae6185621626295923226264678e91ba20a718599132329288997e2eea084c9ae2762e46b931344196898d71621ec9889b29c738529b625225e65892a164446a8e90a72f447d051b6618620b72267189b0c51562b48391313e858e91ba1c65389d89b2622ac1bd130fa4944c8d714e65883a460fa29cb311314e5f86b8b926a1ec659a239c26cdb0aa9022e4858119564c48e8d51d235c828db30c3d))))
(br 51
(br 162
(k 8 27 0xc31aa47c358cf15617a5f94114248c959070c92cc18633d1132c48cb72321a248c434c341448c649050e930d0b12b1ae30c9a9732262fc9b85f96e47d4f14124641468a2e22626ce311936c738dd11719e3145e868a4635c8e8e91172dc444d51174645c83593b19633ca691916e47d0d13b4bc4652b0bd41c6e89b92b2865349190722e47c6ea0a09f414648cb2cc738839131ba45ce30a519e30c748dd42c45cdb0c4172618e315a2fc5e8d519e284558619922dc6e8e709916e828658b325e27c73a3e1c6172899231ce8b87391118a3548e8bd1664ac828dd20e318918e71d28c8528d71723143d85b93630c739a20f629c678619624649589f16e2cc73a1a14a33c618e91ba8588b9b61e88b85fa2630c30ce91ae4745c8195110f686861a5e4ac256918cb22e47c5e8a7414294678c31d2858dd0bf41c324b309b1ba41ce31ce36cb5)
(k 8 23 0xd7216216619231d24649886b8c31668689e86521a23c4d8b123a3248c8b944c6e89d94f16647ca992b2162168e9231d21ae8391910d4c430c8fa2e19e5549b8b116645c6491944c6e80e0ab4ec5c867a8648cac92b2161668e8959ae27a2548695b1ae2ac5891d19246459a263741f0bf1722dc44d2303ea3a5989908f3443553110b45c3747b1132ac196528dd1a22fccf14322232cd711315f4345c8d5156414858e930c3d1ce07d44c6e8d738c6d8558a517e3a4918dd1a244c494528d133c4c8a70b71964c4b311d252414599111966b86b913136374e31b639c17e32c8ba76554558d707b44c6d8e724642c5e8e930c19))
(br 109
(k 4 11 0x29e9b8c320a45c559191ce48c83979)
(br 115
(k 1 0 0x0)
(br 30
(k 8 34 0x10b20a5c85ca464bc599371324948f9590f64a4478ad222344414cf2760b32dc6887b4341625687497a2344089923e17c838930fa2e452a2628a6a8c910d172628dd26224647489925192354bf0d529c55843433cd14449287d29e29cb091f1ba504a692f20e26c8c9051666b9170829724b49293510b0ca5686a90b26c414d122e4c444c5aa322643888c8ad172494d70cf2fc4b49291719e4149893527a4dc4c8d72ac5984398a29a648a732c4ec276b69550a723431a1a4d45b84b10d17a4d93d1374c425a8895514e234c595f44c12c4d9722268e83d98a0b72e5171432822f50b0bd1a21eca0a462164b4e90c51d235cab30c2ac8b9131ba414e3)
(k 8 23 0x246474618d711e3545589b9d246498895a1a0530de5c8e9186858989230c932c59919061a2232cbf21a4946ba2617e2b46b8e920e4345b8ab1373142dcb314232c172869aa45c8c8619922a623291a0a21a32c9191323232448cc342d810cf2822649891714e53ca184d9861a243495a76226558838c321a354cb125196464648e91868586191314e26cd758c2e44150b16633c5e92313b23a4c46a91715647cb7192222354678c913e5f815c9b23a4bc899050f62aca98cb22e324918e921661832136718dd)))))))
(br 69
(br 115
(k 1 0 0x0)
(br 109
(k 3 6 0x32c4151724626c71907)
(br 113
(k 5 16 0x388ad29e889130ad4d4b09071aa2264d88999662c92888a864ac35d05)
(br 133
(k 8 35 0x7d2e413616e4785f2e41848395e2cc50ca688707e17c852f4515350c556428a414b92744489525223424a1ae4ad192f4ad0b7474314838950e22e43788d12620cb522e18a41c418711124ac8293212935c82a7614f2e49d8b51324950d0bd27c414569620bd16e838af1265285c8c51554945589b12a224c30a18b928a4ecac8b125a26495a4a45cb586f29e89861913044d2d2f4838ab35c8e86b93627c264a51121864a85a8b711e54c3295f29e868b144418650c4952b15e54cc197257c4a8ab28a6a8598b923a2ac619d21ae508464b73240712dc568b3132a29672b25dc5591311257c4a8a10ee17c4fa461852c2a191d11230c4389b29e1cc578ab1622dc649050b546486917246678dd)
(k 8 31 0xbb95b16e1ec9196d28e5eccd98b10d4bcc311e2b46a95925647448d0710e0b741ce9099186528ab1ba28a2ad191234c48b84149b9862869a8b6a1a2646792914a2e48e8d525e4c48b8531261ac508a715a37491a7611d204559050994344982f5434d44d97f0a62cc5691920e23cd704bd0d4dc30c4ec4ecb71128f92f56c414a512f14c498e90ada0a95886972172434958532a624cd711f26e6288688688d2f6224568bf1363149a9434ec9692512633c6a9732b24f4749475345b4869710be21c4d8b926a47c9798546431416e9da5a414af8cf2328b847d0525e35cb310d4c48399617a2b62e25f9231232bc2b868a5217eb0896a3a57c9b9864c4528a11722cc4ac579d22b417a5fa0e29c30ccb0c31962cc9899237448d191251d23748ca2e2ac1ec8e8a515a50c314bd20e2cc6591935d13)))))
(br 177
(br 66
(br 109
(k 1 1 0x99)
(br 115
(k 1 0 0x0)
(br 48
(k 8 24 0x5589b9d248c8393124a53424c658c3414294a10cb2b48c889a7a18618658a1a19e8e8658c3324314649c619230c71966172276889172262cc44cd71174942dc648ad4649e85b8c3474314e30b31868684988c95648c9d8c311a172868d11c68280e37424c5b92307b30c9a8d720e4ec3589b166494bf12511130c7490716638c48d050c31ae31883a56166868dd0e31364ec710c920a8c8829072263245b8c523265865858a4a41c679171922b486913246474748c31ba8583e1ae4649b8d522e3a46893113744c5388c96e23217282996534649231232fc2e4b31c61c69e859a1a19e38d1d05ca3e136868e322e42c9198637419)
(br 30
(k 7 18 0x464504b92223a4898b306f16e828dd11948c5f8498829666884c86b95648d3b0d729c2169587723e4dc42d191194144186ba0e29c41cd51134345993132c48d1702cd0d4142f4444394dc414bf14e4749e8c926254c749172466186b9131ba414e3)
(k 8 24 0x2164ac689232263a48e91120e276718979664342cc618bd15638d0512521a5f85c85299642c748e324641c98865a262265582dcc32fc4452513b29c3251713b09b4746191714a3a54113b0e94dc9190726244c5986199226e718868e34142dc618ab1c68e86589d9865f8323682e5051621563181923e1369b8b326a14e388e306d314898bf35c6e865842cab1b45988d0a53444f8a727a2fc5b9231924c48b90d4642325588c9410ee4142ac3b32c35c7b09920c35c9293620a3547d13e1365986599225e9891d0b309342cb71ba16633d230cb29c2cc918d527627c3d97e2468b882855a6e32c5850b17e2cc6493122e3a49198626e2ac828dd38c2b)))))
(br 60
(br 96
(k 7 25 0xe9132314688b924a29c504e30b92fc48d310cb1663443e8bf1c627c629ae1c68b88b9b623a2345e8e92164f4c31ce37436c8385d11a2b49e8bd1d21366b91d18a1567189b8e344c5f89e831912648658db4346e8e70db1ae44c988e74644642acb90a535c5b8e91863750b0ac44c6b8b11321f46a8c916648cac8ab24a3144ecb70cf474324a71132fc48d3122e282718db12523e2ac989231924f4c31ce3743d)
(br 201
(k 7 24 0x16d28633c8ea2244c688e318a48c5b9070cf14a30cc91171c6508649660c538cd715923a54c9a94727648c558e34145f85f89b18a868839b63747386b9171ce36d190b713b29a14d4115a48c8e8cf12526c748c31ba45d0b)
(br 216
(k 7 20 0x50c44ce91432268890d22e23a8293113538c32cdb0d52e4494529175044ac8391d1d236c41c88a4645c718bf2dc26c889ae2622548699220a30c8b8932461866d8d50d72ac630a69b644c7190d3146e8e7091a0a39c6da320cb17217a5ba8233c868ad26a2648e91319248c618e922e3750b)
(k 8 25 0x468bf1362b45e8a119254c5594111318c26d2b24645c32cdb16d2e454c95865a763a46d8bf1925b88e941246628dd1ce20a39c6da3215635c414b918a33c5696b22e30c748dd42c4ac85841ca532c6489b26229c5588ca263743a5230cb38c42d3b1411ae465250b919e27c3d94314e2c4629a220e44c44ce30ab33c5293b216b58928e31965f871a2e1966d8718d723e45c988c51b648c858bf30c73b6e16e35c26d2b14148c898dd11316668895a762824dc504b924a3444d919226324989961965386597e45c3744d9411ae718829b61ae4ec929172623146d9232162fcc31cec68898e920e4346d91731229e8288292b2e436c3a4c350c45c61a820b73a51d11d1362b4e30cb20e5f8889ae18636caa98a374738828e71b68c85586a972464898cf15a48cb591723a3a4618dd42d81))))
(br 54
(br 186
(k 7 27 0x59d131ba5048291f20e56c73865a5e38c32c889071ae1c4718dd0c341473a7e63c25eb69354ec5547193554c32c719560964f88696625e6d89d90515636c838c626a41c6da4620e5052b1071d238c4743ea0a39c6e96e20a36c738e31ba8b844d1114138c919431b62e46e8e731435c988e746426c186aa92512b504cb15a48c495190ab1866b86b94f1868291d1d23750b)
(br 201
(k 7 26 0x55a6e0c932c6b8e323e898bf2824bc44d2310763c5ac9f0e354c48d17107226ad865a5637438d0508999656d4315325633ca193d1724c48e89f22e3753b09b27632c8284da26126598c918a27c6ea1a1054ec559172564dc2651320e504498dd246318494d712b32c4150d1422b44985694a324838659352c241c6b8b92d65cca3a262565b91d24645c2d4e91ba8584d50b24645c9890d2828c8e70e712330cdb)
(br 216
(k 7 36 0x8284699659c4f84d8cb4ec328bd11e29c508ad17e32430cd510d24c5994f0b74ac2cd532822e49891d1d216e32d070c33146e882a3226230d2322e1864acab1ce14334433cbf1ae222658711923146e91909345c73a2620a44ca08dd38c4acac8ada9e684c293f14a3242222b4948b92c2aa91913289865926282a693b09796a618678d723230cce89943419686a0a48c50c648b72464bd070c33a43a51d1ba8585e8d519641cdb)
(br 198
(k 6 18 0xd732c8e8cf12b2fc4c8b7156132919311054ec8b8e713136c53ca091d1ba5ac8b8e914f44d0b11710b4ec5f931226928a09551ba414659c61054ec6d8bf23a48c738c916e45c719412163a4c3)
(k 8 27 0x9318626c8e861a163a49593b10b48c5b861a8216e16e5f8cb41c30d3112345c192659561962cc4989b1134dc9d9ae2aa44ca09c61866d830ccb1b638c5f90729e4d42e88f1aa2f4be8b723a828dd0389ae3a4539411362dc8b8db2628c8e7065a2615526d112464ac434c52da4c48e90710d2cc41ce31235043a47196e36c48d1714d21a4ac8ea0a0c54dcd70d72b22949891d20e4348995b2561666d8c618648c899172e457c435952da33c2e94726a4c48b8db246388dd1ce20a36c8b8e746433c659071422c4b587d17a4148b89915530c6492316e4ec30d411d24746ea16e4882865a6e45c839231d237459c988b923a3146e95b0ee27d0d0cb4ac444748d725649465a2622e2e498a3239c35c618b711a1a44d9c620a1c4b090d1624446a95f18a264bc865a32324b591716e4eca08a19862b25692323a3a46ea1618a2f46591936d99)))))
(br 57
(br 115
(k 1 0 0x0)
(br 96
(k 6 22 0xd14ec9198629e6d93d1362f4568c523a42c678e90b31b6838858c335c26c558b344c45c6d9c620a14a3b89b2324ac568a11562cc6d99616132c8c93123a434538e319e45c434c332432c599251a25f8dd)
(br 186
(br 110
(k 1 0 0x0)
(k 8 24 0x32c4dd431921969d9531664aca08b71c645c6d90b0e928245d2313d21a2b49b8db2842dc30d0d0cb3444c8959662849a8ab22e48c6d8e34145b46d93d1d22b486a3209b1ae898bf2764aca08b714f2828588396638c8b8db0db18645d230a120e35c30d4d0b1434598bd15648c6d9171c64750510522e1f45f93d1b64bc6b90d4641914323e2be8591320e2dc508bf23217214a6590b0ca4ac508ab17a8288292b2cc7192312b1072348c9231862f47493d1c6a0874a2e26e30cdb0b721623471a3a188868659323548e90b19244cbe8c52aa29c3249ba223a442d072462163a46193b246a08888bf49442c8292f26a1c453885a4a8c8949a245c444e310536c9d17d15b5b4899410ab35c748cf29a4c444ce316648c59ca992b0ee2cc7193122635d071232b43451708d1ae26a568b346419289a7a26e14a8c92327a284718bf1664d84c8c322e6d865861a164ac989131362cc6d9194343a4718cf47461))
(br 201
(k 6 25 0x26e414a388f0ee5546b865a864ac4150b12b26c9185650b41c50cb322e53c719310c336c53c6ba322562cc559231ae8986192322e33ca0a3a10b32c5b8cf14a45c8c992374464958a71aa41c9191315a494bf)
(br 21
(br 30
(k 6 18 0xc30ab16e6594110542c7493119238c29e9b8d71c62cc85a261d29188f8859961ec988e31ae8385b8b91ae8c89d8e319e48d1712322e6d89b8cf2464649b1ba14e196618d120e494bf)
(br 78
(k 6 19 0x13e54c649072462d629d130cb1c44d85ba5617232d190a135c44cbf0bf19e2dc6316626e718558c318529a659110d7265050e31d28b89594f22e6d8dd)
(br 24
(k 6 20 0xcb44c7490714238c8f87197e0b34dd0d0e317e5b874a162164d5190b7172434688cf1861966b8bf166474918bd2322ac71a0a14e29a6584d15330cc911919248d1707d22e6d8dd)
(k 8 28 0xcb1c61ec4d8a116744cd186331e2dc5f92325642ca98b30cb1c61ec508a52162ac91a0a18a38c8999221629e659131ae18c3b89196626c71a0e14e48c3790526243468a3223232491a2e20e5e48b9b618626e899232624748689197e2dc5991f1c61aa3249b92341c48d1711736c5b49794d2d641c535410d74448e8e322e8282e8ad22e494538711d2435190cb25e136889071622aca98b32562846a91d192314718748e3166a087196e2c23a50b0bf1d230d2314145c45cdb0bd18620e8588d1262ac6d9171c64449aa0a14e2b48b9250e23a486a32e489b90b0e948c618d719226e7187193e2265f86596626e8f8628bf43448d1711736c434618a50d12345e91d4144bc988e917e35c8b8db4658d0e91354dc2f4508d14149e8db22e186919310e347441c6d98a222555430db43438c67a2614f4ac719352262245e91713229cc914f1ae36d190a71072cc928c31c65fb020c8dd))))
(br 110
(k 1 0 0x0)
(br 48
(k 6 24 0x21632c6892926a4dc9d8bd19e44432d131d230c8b91f1ae38c4dd250e34f4324bf0c3196868619b621635c4348f9962ac6d8e34143a49297d27a43519)
(k 8 26 0x5249e92517247450d0d2564c47188898a26c9191906596638d071192ac4dc8e8e9222324be9732b64ac3a5232aa4948ca2629a4648993b23a434678ad13b494918c31d28588c8c92468b834465a263245e8b710b4ec988b923a38c38cc31661c66b89297e2228f85f8a19868685e8c94643544bcb718635c6792315615e4686917a2948e8e34144646492345c3111726e534839b620a20a868b928215692897a6e286678ad13b2fc50cb314a4747486ba3225e988889c613238c92a261d2276889a22323446189b48c2168e92526e50c42d4f22635c5f8b31c63450713721a4648994e24a22642ccb1d247c8c89197e2566b89f16638c47cc313b22642c508b34342e43e8994142510d29e2cc1c5050fa29c5b8bf1051434348598616e50874a461c642c9e8951d2a088894121692853925464196678bf18a2848c9a2188718e945c53c6191736c9d))))))))
(br 30
(br 96
(k 7 29 0x89a461726190b20a41c434b31434ac8c8c50c323a5b8928b119e5aca48a51a24749893d15a2848b92b16e31491a761ae478d51132ac648dd0d729c47c9589ba7e0a730d0d08d1dc5551320e11a648c50c94645993132c4ac6597e39c4dc439c61c645cdb)
(br 201
(k 7 28 0x1ae314ab1ba4643e88f9362cc648d50e92dc42d5307b0dd2dc931131264ad430b33441566ba7616e9194f22e20c5393117e1054eca089b26e45c8e8e921648cc30c914328e35d0b1114dc42d4117e4648293b2a61ae23289a5641c4fc9590d20e44c8c8c52e45993132c2aca08dd20a718e70e723233cdb)
(br 192
(k 7 30 0xcb13744c3d98f25e4ec498658ee27ca98899562845f91d09b41c648631664ac445230c345c53cdb0db196828dd1ce19648c748db1ce374b70c338c22638d1122e5546d8b91ba39cc512b1d232c6da3210527616a6b99630c6287b1252ac918e923a3750b)
(k 8 27 0x41c598748f62266b94f0b34ac1f4930b33443544d90650c42d3b10b1bc4149588291355457d1924a4dca18b31d26586a8d729c4ac33ccb2465f891a2e1ae3749d8cb0e2414e31b628647c9b8b31c645c9895313736c918e930c7389b98b13744cb59072a62845f89a91148c48d3b13b19682865956286958e312336c415170839d2a086199220e474899172aa48c6d98a1662e43450522e36cb71432224348992b2b636c631ba39c2cc7488299636c73a3220a2dc6785e98628a748a78cf44c5053b23a14a64889a4645c6ea16e4833d131ba2e48f8c50b94ac9187d1663242cca78dd2dc42d3b12f19e4d4378710a546446889932344628b714d4ec1dc530fa276ad9311666589d8d729c2868989f24a5f891a2e23e4dc858cb22e54c598e9246618389071ba5545b88d38c7389191736d99))))
(br 186
(k 7 27 0x11a2e6a193b31e4bca99071422fc1c4299071064d50509b2ac4f8b315538c38d410d51662344d8c620a958db08393691865907324345170d120a41c598db1c61d28e8ad1052fc6496e156226719172462b4a18db172628e71ba22e44c9e8db21a39d190b922613e5b8869ae3145e865956196a688c9252562645e95a18c465231133a48b86b81d99661874a3a3750b)
(k 8 29 0xd50cb50cad96d312324839052762fc4bd8f24659c4f95322e36c6e8e706dabe5986d9c61173a46793b1b639c5f8dd4d426c46a5620a2f4598e327a1c65a8e911a4c48e8c915a48c414bf1ce374b713b23a17a898b929a45c918bf1664346d8dd1ce628988d71ce36c86a3227635c5e8ad19e30c628c90c91ae8989596e474749232323748ba1611325eaa846a6e2fc618568e24745994d25623a7189a8c348c30cdb05a9d236cbd068a0a47491b1232448c468e950411d1711f2224ec8e9311b645c718c92dc14e468bf20e44c8e8c61c63546b93b18636d3d16d06491a6592b1b63550d1131c635c6592b21a36cc51ce20a14a5690d27a8c86786f2ee4d4588a517a26c2daa79192dc434d71192b4319230d530c464e907496e8ea16375b1)))))))
(br 57
(br 109
(k 4 6 0x9d862a5626e2cd2f08f3548389b)
(br 113
(k 5 14 0x11109f5aca1a761dc1dccb15145c5998b20e2dc48d2b1ba1861c505)
(br 115
(k 1 0 0x0)
(br 101
(k 8 31 0x28a216ad8931362acb28872be4f437885a8e4a49a9931ae4dc56d1117e0ad42ccf09299e1323250b2322fd130a29aa3a45391128664c6baa626e5042ad0b21a4645150516635cc1085a4a434c3064892982859111aa30c67ab212b51442cd723250d2f082b1a43421695a5a2824d8bf25257c9e882a6e21a888959a22168993515324a4bccf1412a642d934ec4344bc7731e54c6493517e344a793d1d2a688685996e1bc4348d26a29454d1113635c629192268f9310898b74b49a8a511a26a8c92f0fa57c508d12a64141869da3e3a444d310c5a3264a2e1725b4c19b90934ac598bf10e47c9b9111924c44ad131ae26d07)
(k 8 30 0x7d4341561728c88f1365e93b1730d72acc5106474528cf0cf43426d1342c6a91f08596e7485b8969728384b50b1aa44c2dcb92844ac838a541435d3719210b41d231ba12333c3790d29e4c46e94126e264a989327663c628b911e47c8390513e4ac6b9a209918253c8e90d20e6b82dd2520e474b92463449b91f15e4c4649132cc35ca70cf2223243e8c52322f44790528227c6a8b72fc3751708295327a5ccaa8c526e4b4a788925e0f653a3e20c47cb909f62c6b89dad61dc5989792d2762f44494142c4bd3110b2ac235171d248cc3)))))
(br 201
(br 207
(k 8 26 0x64996226618a39662b645d4f1aa216374930d721c29e8992b38c38c858c32d61868988f20e45c538d518c42c44cbb9864686b93d2ac374978cb1c6ac885a321c69185b51325e48c439171ba6784b4d732a46474889a7a5f4c29351ba535d116e06930c538304c31f49789f22e414858b72a624c558dd4ec45c6a90725e48d3112336c29c9d8630d730c6891f0d111e216678d744c498e91ba528a692325638c979071aa3a4a08cf14a3751d12d16e2ac9b91f2aa37482885a3245c4d8d528648c5f8749192561dca194f1364c48391f2262cc5f9965c8e7)
(br 12
(br 189
(br 48
(k 7 20 0x618bf1ae46430cdb1262cc7385291332c44d2b0b91ae55895913246192598c31d237435d0742c50c888cb38c21a618cf13221c8e8ab1133a46e9070dd38c7391a1ae434558b3232374919311725345f92520e13e21ce315a39c6d98a14a4c4618e9177474718dd1ce5b80ad1a51117a3a51320e2dcad8719ae29c928dd2822cc559191b639c9b)
(br 54
(k 8 35 0x9293b25e3a48f89f0cf45cad8889ae186629530cf504508629924ac8386196e37482889a3204b32c678c30362dc6e90520e54c54c5313e8586ba3a0c325e23c4fa1647c41cb726a3148c9371365988e8c914a45c5388f19e2646a9072a647c5b92b18c33c8b92f2564746a8ad1722dca98b313e3586a8dd23249832d1320e2e459a861aa5f85f8c348c26e6588f1724a45b893256374568b323a3666a94d20e56ca9a9e16630c928d54c42cc32c931864c46e9232ac7388c92f20e6d86b92b0c344c9194d111474e3)
(br 51
(k 7 19 0x1372ac35cb315932c5f89b16e1a25c865913192539311c61aa42c71941232928a08e9474494a98e926242c6e8ab0c624cbb91d2462a671a2e13632c598932a638c8ead60bf14a35c468dd29a82925136444ad8718b326e8990d0bd46483a9e39c26cdb04089618344c868c51ce9d8e31b648c29c829411aa2dc918bf1c626c7b09d98a55889a163a4c3)
(k 8 37 0x9d89b8811aa414868dd33c1197328654c418628a618c919770b517a5f8b72825644f8b310d4744dcab11349432c9591335c32c598ab29c54c748ab45c2ccb589b20a4acbf9252b651c8e8ab2a65348394353c4a488905111434a692f24a17a85885a822ac6a9532462dc7498611e2ac6e90d20e4745992f1ae988e70a51866d8658d71864946a93d10b2048b9112623749317d226374a688d0d22648e90520e36ce30f4414414d7125464a793728626e898659922265f85fa464c453c9d9231565b86b90538c4149193b1170a4be89b23a234a090b0a74342fcc91d2618db1ba39c2b))))
(br 21
(br 115
(k 1 0 0x0)
(br 54
(k 7 23 0xcb44c32c4d4d52224bc918d11d227cc32b6196598ab0ad1423245a8b10d22ac9a88d38c6d85287496a29c4788117a41c6b9311422ac918619c62fc598db1ba4d826cc319635c558632e445c4accb1d248c718ab1ba5b827ce310223c5b95b25e22e5588b8dd26e41c97ada222868659722cc2f4db3142cc9286199654c559170f620e499431922944fc678b09861ecb990744c918e91ba8588592320a1f45b8d71a253c5c94117e36d19)
(br 66
(k 6 19 0x1262ac2ad1d0cf564a793510b44c44c318bd0be4685598a26e5049b0cb32444cbf0bf48c988474b326257c318ab2465b84d8b713e71822468a0a26e8990b2ca45c8693111332444d230828f6718e930c6d8dd)
(k 8 30 0x6b89ba7650c3d8ab08f156374658a542c2ad1326216632c479313442e42e5131d25dc6e91d45c47d6b1530cb44c6b89916624ca1a9e27644c5886325e50c3d92b2d6539230cb2fc1968990726a48ca189b38c6d829d131a226c6487b1aa33c4f8bf1ae414a98e32462f44bcdb0b92ac749862160d626c6e99e4c48e8d718a504c78858cb19259867ad653c4ec32cab45c2cc9f09b23429e3e8b511a2045586f13245c9d96e21622e2ac530d6a98748c51ec2a6558c619642c8e8e911a374930d72262c44694e1962946b91d19218c538b31623144f9062262cc4f8a726253d430cf48c33c8987b2465f82cd0b26a4144b51f2fa0a6aa95f2d610e558b711a2f49e86b8f62224d88290d34447c8297e28642d4111f3a442d2f0e954c44d2330c2dca1861ad61ec8e92b1ae718918a536c4f))))
(br 30
(k 7 20 0x10b1321d26785996e226a19530ab1ba3191715353c538832622765f92306b9324bc4091d1912dc528b90bf3544dce926248cc314f08fa2e63c20d732a64d4b68a54ec5989491114a17c5993d0cf2b4a490744c9899621645c928d117e5645993123a48c6e8929864986591d15630c6b9c639c29453cc313641cdb)
(br 51
(k 7 25 0x5e8cb16e1ae5c8298d71ba9d899192256264a51bf47435c6f0cb1d24944199e15a2e51326234662c379bf262196ad9a227614c419190c650c1b088a2654c8ead61961729d8632165dc4f91d45c23e8b8b328644c5e8dd26e4654f143256354a708348c44c5997e19621c4d8d738c738539b6222494979551ce4149b8559962245288997254c918bd1aa1966d8899d238cc3)
(br 54
(k 8 32 0x44cc31d227c3e88317a2b46b8898869862045e8d726c30cc51722846493109f38c5f8dd0bf48c498628e32ac2fd1d11f24638d050c541c0ab44c529962e4478e919e37471a2e2cc21c8f93b13145c9192f15638c6e96e0694b4628bd2a64a43e8d514a5ac5c8b720a4741bc44cab1262cc4f96a2268b85299217a564bb91d11260ca0986226749231ba8585c8619aa5b48b88d13b2dc4353114216e3a51d0cb38c30d2317e0fa475051ba3887490b24a434839771a2314318832a624c5e90516617a6b92f2465045b93117e8c8e70d525e41cdb)
(k 8 27 0x1ae42c2ccb709933c8f8630f6232a99430994ec4ec5992645ca78a726220c918bf03147b17e408571564c45c8d516e3a4c314f10d4ac8b96d13f5641a44c8cf15619e584c944c4ec8995a41c3153712d4644ac898b32866b93132c30c6589b24a51ca192b1ae718529b639c09b444cf11130c4fce914f354a08dd08d414988931434bc598e724638c24c718e920a375350e34746d8468e919e39c718b945c26d2b0db41c414898b327a36c868c946415a6d8b916641c5589b11a2f4888e31071c68e8dd2dc444898d724a4ac8386b17a1c64d8ab2922b4979190c3434598db1ce374c50929ae0fc918678ad44c598b90d717c379070e22266191d1193a44ecb713b24a8b832d3b3544f8dd42c61))))))
(br 21
(br 115
(k 1 0 0x0)
(br 142
(k 5 12 0x1662dc4c8ab29e534978d50b33a444c2f5231d242ca99861c68b8dd)
(br 152
(k 4 11 0xe30e32268b8b311736c6b8bf26e4346e919)
(br 109
(k 1 0 0x0)
(br 92
(k 6 22 0x4ac4fd131ba48c9b88f23e27c418a71131c44d8bf1234142584d96641c32d4f09b23e434a78dd1563a4b70c31964dcc52321262ac618b3226314d7)
(br 82
(k 5 15 0x1d24ac498748d130c24cd729e5349e91720a1363a5190c641c5b8dd)
(br 62
(k 7 28 0xac8b517e38c919d116e3548f95b2a64149492f24a21a48d3b06ba76d494f1ba18626c6ba6e21a554568d125641ca992f12627c828d717a38ce892550c1ae61a822262b29da920c32228992f1ae3a5650a19863a49191729e38c6eaee4f444c32d372b64ac5f8d71361947189d96e1c6a988b91eb6919)
(k 8 32 0x618388559051044690b20e4344795b5b4a792b16638c9186b93618622233cab16a51caf9852e25cc104c1216082aa86299256c83894861a16598ac97e23c3045389b9662c45f8be3745552313735c374e344c4ec6e96e06f35d1913b2864f4a991f1d2464919072523544786b8c314e50d0d22e53c4b0c317132c6b855a162b444d8b3667445e53d2d63526895b10d594a994d0ab2169d93513238ca085a89a9562264d90720a62c958c59263249e8e35b447d17071ada4f82ac609ae264869171a23544790718c1ae32d1322e414838dd21c44c649352cc26c8586ba56374918e922e4f5770dd2dc44461894a1a4ec6eab219e2ee55a3219e20c4993b19621c6b8c92322dc598d553c69))))))))
(br 30
(k 8 36 0x5e4931063746887d2b65cc7491f14a5aca98c327a45c9b8bf26a2dc6585cab206ba169593718a3749e91726a54c8fa762764689b0c350c838b6a3248c19233cb51321a2298b11722fc9291704618c418a70609a21969e88898a2e42e5251d24348598619229c6b16535c23cb344c4ac749132465ac6190d2be3249b94122e3751d06799614ca192b20e2dc598b12ee4745594d2b654d4f092a2650c83889a4627c558d7166988e711736c3549192b20a41c6594311a36ce3)
(br 60
(k 8 22 0x16633c9b8ab23a50c918899ae2dc718658e32ee565410d71ba2fc9b91f0c944c419532469d9310531c62ac8c88316641cad95329aa78e717936c4ec7491319e48c44ce31ba36c73a2e2262c4598e72466883d8889963545b8e32ee12c4f86f1564146d88993624a858e930c35c35c9924a32c5c9310bf1c6534af8c529c48cd10e350c1564ace32e656d4f0531112c46e8c50d63247188314e4645e8d71668989a90b2262ac6289f0c650ca99234ec7384d9b61434fc9b92316e474558cf0de27c979051b61c66a90b1d2618620c309b3a49293b44c20d430cb41426d1f08323a35c5c86343435c658c320a38c5390d1c432c6b0e32ac38c9aa2e2cc26d070cb16630c748dd42c738679b62d64749d8c317a3a4648bf2221726890b1ba5b8718c922645ca68dd17e49448cab2862b4868db1ce6288994f16639c6d93146461)
(br 107
(k 6 19 0xc313b2264748f8f63045688f20e1ac958b311932c474c52a62ac0c2498cb16a41cc195318623c89a1626c54ce3)
(br 54
(k 8 33 0x32c38c868e930c2589aa62186468658c329432cbf1b653c226618bf0c348c8f8ab16638c6d93626241c4ed1328253d4312f1861f4710599d23751d0a5464166858dd1621aca1923156162388bf0c6464b91ce1362cc5590b1c6256748dd2dc3a45591920e38c4c865a260fa5f85c9661c62cc9794e1c6988e717936c444444cb15636c4d94d16e42c7498623e38c618e91ba39c6da2e2ee4c4719132322845f8b31ce9285c8c313613632c3586344c598e7344250cb067a264d92f0c627c558bf06909b1f4e31260e9474989661960be7489315638c870cf1563a4a0905294494498b91ba54c8e9234ec7388b9b607b444a389f2be534948b12a6434988b325e3247191d17e22e5b92313235432ca70962ac738a1a822f4828db11342c474e930c31)
(k 8 24 0x11d29e48c59826ccf1968986b12338c48d53123262a18678cb42c2ccac91d13e33c91896143262658be16e50c6789f2a618c91a7617244ca693523a3743194a36c73850d1116e51c8b84b2465344f8d525e13e6d9532b642c748ab30c4742fd131c654c9b9432e24bc8c8872461d2678658b32324986e956196528e71b619644c6da7614a196598b72768586595322e2e47189196e534978d51b626c5590b1d26184a22e32c9189184699e2cd1311338c48d5323219e3547194d2a6a789193150c44c534cb19e85833ccb4ec1366594a39c45cdb13b0b332c3d9311c626a6a8b71b62ac858bd2823a4c30c43a44ace31664348c89929e1ac5394317e39c4accb1431662f8a51b61b69d8658cf0a638c8e8dd23218c418e7166898464cb16e2649d91742c41415d1113d38ca69532b63546d92f15622620ca72162f4a08e930c44c9791723239d2500461))))))))
(br 66
(br 109
(k 1 1 0x123)
(br 115
(k 1 0 0x0)
(br 192
(br 48
(k 6 15 0x13744c9191719222ea087495643432c678c923a85865a0a196554918ab2164145e9411d26185ca320c332c6894a25e42c659252fe41ca18e327a6b8dd)
(br 30
(k 6 13 0x2226b91319e32420c5996e29c29c9297e45c2dc1644153b2e46288d1364c48988999250ccb0dd1ae71838d371562228992322e42c4f4c920a3a4c3)
(k 8 23 0xb309b2fc838c516e2e4858659562468b8444c33243550d0d118682889a322323a4a51372324148397f17e50c719ae37435c3751319e32442c558dd2dc5386787b2fc44d1714f27635c9b9192622fc898c9286658899432a62269190b10d414648d51d26186291d0fa26c6e9c6158688b317a3149196b2263245f89f0bf33c558898de22633c5f90753c2ad170cb1ae2fc8994e1172e48e8dd2465b8598c916e7188992f24645c7490b192414c309b17e2ac9189f166264648630ad33c4685f8b31962644f9a21968b86598a19635c5f91329c26c648bf1ba48cb712f26e3245c9052463547498620e414918dd38c1f0cb1ae18c858cf226374918c918a2fc48c5990d10644c9b09316618c9196e13635ce313722648c8b8e921632482986158958c92464645991d1d241c464d70b91ae474a68c3414534889072fc3a4d51054341968994313e2ac959254dc41489955246718dd06467)))
(br 207
(br 30
(k 6 22 0x21c5293227c42cb719e1bc35cab14e24a5f91711920a434aa90717e4dcaf8c92261c46a9430b32dc45c7711a3144d93132c1374451316e42c928ab1d2618899551ba414e3)
(br 48
(k 6 15 0x1562cc6e9191aa1665f88d1923148b8b709322635c568c516e4c4838b332c32c5f8c92262646793712a4644f8d720c4dc48d131d26189892320a374e3)
(k 8 24 0x24c678d71c644c9b8dd0ab4645f85b86ba4a2864c91f29e4c4898d117e598689411564949b113136354468b718a4bc928ab1d2618434b311d2dc718a715a5044149b94a1929885b8c32e44d8504b91ae4c4898c92844f4ab1131965f8dd1311ae4344da3210233c4789f16e38c538ad28220a4dca51172aa5c89b08f21a4dc718d715a5089895622632cbf1ba13635c98a320c8da0de33c4785ca2641ca18e31ae1722f8528d71f444c9b13e1965f85e89923a344b30bf2329284d8d717e44c7194e1234dc718bd282494749862163a48691120e4dc4bcc322657c8c86199221630d0510524c3a4ab1134c46e8678b71869189b913246414478dd38c1f0cf1d23445c9432aa444868710b31268293126e44c6e83e99248c628bf0a51564d88690b2dc1f46e91310e35c539c622214e7192521a3a4c306467)))
(br 12
(k 8 24 0x35c7490742c8685ca324dc6a89b2224c433d1311332432c8997e17e918678e92268b84ad4123a45c9296e22635ce30cb16e1c6538bf15642c5e9251055047498637432c4dd1321645c8c8b30b33242cd0513b2ac2dd1d0b994142c899111366b89190524a71889889a6e26e8288d28242c50d0d0c5324749863742b10d10b4648e9430e22325c86311a4c46491326e374918c517e1962cc9b10521a54c648bf1ba48cb7088a6e434a090b0d1414649231d261888861aaa4146e9c6338588b714e2945686198a2cc2dc8e8fa18a5c8829ae0b3414618cb11a388928c326c444ab0d7282294568b924649474a160b92cc6789516238c6b8ad28435c5c9314646e8618cb24a5f8da16641c5f91d2222dc5590d2321968282e4cb226434918cf42c46424cab16626cd710d2264c46a8b71d2618dd0bea6e44c828dd38c61)
(br 48
(k 8 17 0x6b8cb0a142c529231364c448d13105464314c910d12344c719311aa2dc528e930c24a8590521a21aa189b11e464b90a517a4743d90d18627c648d50e23e8dd11116632c9297e12544c4dcb31921665b86f1131f45385c97e45c35c354b914a564868ad1362349899626e222899172462ac988751aa2dc7498615648c828dd38c0710b2262cc6485596e2263d8a70b32fc33d1713b1ae44c5293132c42c5f5132762643a8d51563a45b9860b34dc828dd38c1f)
(k 8 20 0x4d8ab1664946e8c909896648cb70cf45c538bf13b2b24145f93707650c3b8b311a44c6493132c44c6b8dd38c4ec4d83911a1f4628b720a42c749861d24149b8e323a29c324b310b35c48c8e8b74ac3246b0b719e4d8658b72e438ca090b192508859172ac41c828d724a5f8dd0a50bd35c9890d1368c8da1ae44c6e92324a324166959252dc44d3b14e1a21f45397e45c35cac9311054eca19130ab324cb089ad632c8292f22e48c8594124a2aca98e930c4946191714e2348289b1ba7185609935c898dd246494648418ab2dc37489a7629c3449297e45c24a4197312650c5993122614a648679366582fc9b0c18764c53b2162ac3d95322e282918c91d26188991d2aa5346e90538c3d)))))))
(br 60
(br 162
(br 96
(k 7 22 0x2ac4d8cf1d23145b8c90d72fc9185f9c62824649b90517e27c378be27a494692620fa5c84d8b7344414678e317a8b8db068a22504649051d2618659232823a433d1924a2266890517e14a2ac598bf2e432c858ab1d238c691174c444c33ccb1c629c6889f35c6d836d372465045e8a71d26183e1663a46b9312264dc6485997e45c284828ab0fa2fc6492532c2dc6b9c636c4446492320a3a4c30ac738dd)
(br 51
(k 7 23 0x30620e85849a4a2e4648a099e2fc319bf2a650c32d132461962e46b86b9666888583622611e35d0b1ba47c8393753c4ac6591313e33c5593b2462656b10b22648d1706499618c5f94e18a474838d538c738db06492d45c345111833544b4b71ce504918bd2163a4c3)
(br 21
(k 7 24 0x17342ca08e32765e49289b0a519224c4f90650c919130cb3a4494b307b22e3a4bd14f24a5f83e8bf24a26c5287b1561bd6b0ad22e374748bf106678e71b61c632c528e915639c2dcc91b64c8658e320e36c748e729c246678bf16e35c598c51ce6888888998a2e46893717e41432cdb0b9354739411172dc5052307b2f42f50b12d3a4c3)
(br 48
(k 7 23 0x12d1d2434988a520a10e718cf0c535c1f4bf2be26c6e9191ce25642c71a8209932c718bf17226c6e94d4ec44c2dd0b1c64dc9890d1aa2fc8c8e74945048ca461663a4659a236c4c48e8a51ba39c6da2e132172388b729a2f4859111aa3a4c3)
(k 8 26 0xe315f35c5292f0e92dc4d93117237429cbf0a533c7389590b1c6a08859132f29d8859132222fc8c8e74942652312f36c2dc898899c633c6e8e71b68b8898889964146b8b318a39cd11110f638c8e8ab20a26e6d89b14142c749861961962dd2d19e4dc539311c626c42cd711357c649191ba14e5f8e70e91c6a08264cb1c62fc5c89b1ba5353b10b22235c988e32824dc73a4a132918db11311f2e4528dd1ce36d170cf0b932c598c51ce6887186a9b626c265131434442e50b1112fc749861886a8bf0bf33c6b8b320a16e718529923146e84da461c6a08749562262ad170e914a375350e91668c86b897a0e4349291319e3a46ea1639c45cdb1130f638c444cf24619e53d1725e1bc8289b9b624a8586893e2225f8e930c3d)))))
(br 192
(br 21
(k 6 17 0x1961b6988d124a47c958e918a47445c9d91d18a71895a1a18611e41cb117a29c718a10c62e4648c544c32c8391d22630c7492342c2fc98a322164649594323e44c718bf35c6e8e7)
(br 51
(k 7 19 0x26c838859ae216928b92264c432c828d71052ccd11192264c45c8dd27a434a69251aa41d4f11313627c4c8ab1664756b0b315618c5f92529c2e4898e91ba48d17125132474838d538c738839b622638c3451115636c858e920a39cc3)
(br 216
(k 8 21 0x474a193b26239c678bf0a536c36c9b15321c888929c61966b8628871ae4643d89b1ce8986486b996444a68ab24a44c918cf1d2858899371c636c8b90b19239c828e930c6e8658b31aa4c4918e323a1963783191918a6b8659321d2528598bf18a4d8a08a0a76494b70d7232504749311ba2fccf1ce36c2165c8e923a39c6ea2e17232c5b8b318a264739a22aa5049b8e720a354858e930c1f071a2630c629170c34146d8a50b31b62ac9292b1c6318d70db0b74448e8c329a48c9b0c31ae47462a8239c36c82a3219644c6b91919e3a461a1637461)
(k 8 20 0x1569b9790c5504828a7a3220e5b93117237438cbf1591ae38c989134947384ca4636c48c9d8a719e2ac6d8dd1ce8b8898cb1724146b8b318a39cd10cb22e2ac4d8db12342c739051d26183a50b2264dc988dd19245c29c528b315a6586498a1d22fc828c91ba5b87494122e918a98b3246558e70d71ba71892865a6e4c4718d516e39c828e930c45c9b8cf36c3d1192aa4dc538d713638c6e88c9051c6a088c9112ac4644c96628238c8ca4a39c5048ca4621a2cc659a236c172658cf14a374738db45c27a658bd2164446a8e930c61))))
(br 207
(br 96
(k 7 23 0xd110d44c6b94120a0fa61886a3221a5c82e51321a4c46b96d4f43a43297a2b25b45c90b26217a8c95a26e414558e92828e8e71ba17244c5384d9ae2fc6786f22e17e11a828c918a494cb0e92ac48ce31b639c2cc38c6320a45c5b90b14e3a4c307c5046190b29a1d42e8ad22e39c2051920a0c65e8748e347430c5e8e749418c9911d1d24ecb70b719636c6ba1a0d24c48e87517a2943907520a6883a91d3146e84d87d28230c5e8e92343d)
(k 8 24 0x18614a9194d1724f4928bf0cf44c6b8c90db43443446aaa1722fcad2322225348ea822262cc618e91c636c648d223e494838e92f40be658c316638c4d91f11e3e8e71ba18a48c718b720a1969d86197e1965c8718c3156318659131c430cdb095a0a8589b891a26434558db26c32c8f8e923aa0889a3220a464899110cb50c4d8e335c6e8e707c26c958ab1d24348993114e374504bf10521659883a4638c4dc71919494738db1131b61965c8dd1ce8b85c8d71ba39cd107b0d1264494cb136226858cf1aa3a4c309435c54d052463749b888a821569d8a71112fc8b845cb917e20e4d913192464989961ba414e31ce22e6d8a68b724a2f46a8bf1134446790b1d26186219635c5c8c90e33144f8bd0cb2dc16e658cf1ae1965289320c35cbf1771ae24c8f8871964c4b3089a2238ca08d7156464434d526c738db0c2a263544f84d96e494a091117a0de3d88997e33c858e930c67))
(br 96
(k 8 22 0x599411624349b955222354828c914e2fc33c52846a0a3249299616e26c6b9c623a558e70a536c44c888ab19239c8290b30c6e8414859663243d8bf1aa33c4c91704094a324929961d2464ab1131ae718e71b62462262f53720a3a4738ab14e6183e10b2cc4c86f24a45c5393b0a50cf4146492532c35c7b0e92ac32c5997e16e26ce31b639c2d69b91115629c649051d239cc30ac2cc414cb16e374504c92461965f9251aa1d2344cf08f17233d170e92ac73850cd738c6d8898718b348c538c920a2f4748e730c3d)
(br 21
(k 7 23 0x2cc294cb1ae33c2286e92616e3796b10b2265c87b13b2ac33d2314f2fc1f4a09c62265049b0cb4c47387490725e39ca71131721c66b93717e354988e74946d88f9131d233c918e31ba39c6da2e17e32c5b8d7166314739a217e294538b32d648c4d889a523545e86a97217e5b862956226a9892a163a4c3)
(br 216
(k 8 24 0x9b8c9246414be95918a674445550b95349a8ac98623445d311374f44c5191370fa2f46491944c35c4da1a18638c6b8e92828e8e71ba18a324588659722f4504b717e1c635cb310721a3755905ca824649ba4a1c69889da460cf32c5387b44c738db0e927633c718db1ba39d17058a262cc628991ce688659171252dc4c8db1ce1c6828d52163a4c307c2fc264cb12b504988a71c637438d050e31d2558ac8a727647489b2a0fa42c538d72cc35c8591349473843913232918919b613b32c989131c636c6e8e745c32c4d9230d627c7393b3444ec4bcdb29a4948e91117a56c38c7b16218a5586593642c6a8e930c2512b0cf44c8c8dd1434142dd172a61369188895622e53d0b13749423a85a821962dc858ab4ec53ca08dd20a718e711736c1969b9231aa39ca0892a222f4858e930c31)
(br 30
(k 6 17 0x598bf19e504468c927645c29c5286b95a324988b332c628a09731d24acaf95520a3246e96e1722649d91748c49488917262558e711d1ae7184d9b613232c38d171723545b90511736c4f85ba163a4c3)
(k 8 23 0x3a4658d717e4c4738838d738c32c6b9561ae1324396625653c6593112c20c7194117c2dc6e91917e18c690a729e5c88f8ab2824d84d8969722b2899412624d44d51926e39d2514d1d2918db10b1d238c4f8dd24633c558e71b68b8598cb17239cd1125125444378b12ee12c5590514336c4d90b1d26186284d96e504538b112614e5e86b9312ac32cb90e32fc7385b8899322fc738c9136598ac8d522238c9a94126e39d25089932918db0b91d238c678dd1ce36c91a2e0b932c598c51ce6884c865a2e2e46a8b720a16e6d90b1d2618621ae18a5c8529924bc4f8bd0b923a5b853b2a4c435ccf11368c6e9191ce1962ccbf11911942c71a8221635c719411aa4c49a91926e39d2510b226465230b336c2dc6591319e2946e8e71b68b8598cb34441427c5d12f2dca68bd1aa444858e930c61))))))))
(br 51
(br 162
(k 8 30 0x2161923151325e5b45096115a5249b81b37e4f4988dd1134645c838aca96a4acb6a1a0e9196898d7166688858b90b144d251411ba53468979414196528829724646290b1364746ead62d64146e93123a4346b9730ab4449294d28647c9ba9e19644ca70871a22e48e8dd0c647c918a745c21629a4e96a414868a4a3a13a5885397a294274b303f1962b92910b2ac2168696e4f45c842d2545c1dccf09ba264bc869a23544b4e90b327c5f9312466188e86a99635d07082a2e6d8e711318a45c8e843a0e50c959051ba36ce3)
(br 192
(k 7 25 0x2cc838859ae374869190b3494464b92264c435c8590725e4c48e8631564dc499430c913535d132463465f88e8d717e4c4b32d426a898b11666888f865a265348397f1562cc9594353c0cb33d131052cc4c92514a2268595323ab586b8bf22653854d3b0a744c8591d2468b88887b2a650c9b91308599656ca9937286aa8cf1374a48e89296e4f4988d51722828b8d113148c828e930c738739370cb45cdb137226226d091720e48c828db23a374e3)
(k 8 36 0x136684b895b0d75b46e91920a5cc9e965292534a08ab14f45c5b50b20e4dcaf8498b3286979470a094335d2b0d718638d5907498635c718d126e439231130e330c6ea761362466190b25625e6b8d12a61968b8bf0c31dc4bcb311e1864eca48ad1665951313e3e8ca89ba9e282bb93b2b241c9a8dd29ae888b90d25e2ac8c9071923553108f36c15a659191363449b92f13e29c918b717a2ac6d8689863a46e94a11732c4d90713e18c5990d28616e828d71563148c9721114348392f13e354678b71d25046ea3a39c282434aa93717e26c8c9054ac659251192e4a19230cf44c98832d131ae2ccd10b710b32c8889b17e474898a19132a66794d20ea7865867a262645b923216136688b323ab5820ccb0cb42c918e945c21a6b8bf2265384d84ca26474a190720a35ce31ce2626d82587193b4b4a693d23a434ad8899365045e8991b64bc9186283aa1a2dc5289b1ec27662956226858e930c19)))
(br 54
(br 21
(k 8 28 0x2dc3a4a532c44c9323a2262c4868b7192504c313e11a538898d61266b862a6e16e3182dd2d282192658c526a2843593126e47cb30d71864dd050d714a414958b921a4c483a861d232c8f8b725641ca09311422cc9b1ba196534929072fc44c748c348c15c136869862045b90b1ec24a619312ac41c8294325e494388e94647386592f20e6d8618d70d224c2988109f18c3785f11e1d4a186d91f2da2dc9b0d5234e309b21a3748f8d70b313f30c6b82323e8989293e1dc8b895876376a9861a8624a30cbf061a262dc859591ec17e618b711a45c7488714a3749305e9866288890b53c1aa1ae4c8b730d3b13713744c858b31ba23c6304fa1635861a622264dc528cf21a1dc9595913f4bc45d4d2b641c6b8869662fc35d0512f4c4cb0dd21655841d1316d35c569250e24c44d8e946473845cc31366d84d8d72861aa2644d8b730c2dd1d38ddb)
(br 216
(br 87
(br 18
(k 6 23 0x4148c8d718a26cbb91d26225671841a1626e898630d124c32c419922fc6e871a4617e324b31ce2f26d8749130c63747392312636d170e32a6172919560b21965b87b11a2245e8b102d26455444c8d20a9a83d9923a4c3)
(k 8 26 0x24a3549488f1c65b48e8e90cb43441ca51232e438d3114335c38c6197e36c6e8e71051928c86586b10e2cc6da6e21644c9d874a3a4346b9190cb414988dd27a2c271a5618654c54ce32ac53c3429aa264dc958dd17235c234931562262cc8893622630d431132fc9183e9c6172354468dd4ec23c4c8d51c6318174cb1ae33c498b31c420c9190728624c718c32dc4bcdb0e322e36c868dd232988618b31c63a4558dd4747383e17e30c7488d20e3148e8b911326c6e84bcc31ae59859a6222e1a4ac882a9a29ead90717235c9891932c30c9195639c5b46a8d718632c829c625e45cdb0c45549a88894356cb992f11357c33d412761969b8bf10b414465231234f42fd4d14f22642d0712b23e3a57710532a718979b61c636c8b9194c46e84bd0b0934ec898db17e2e48c8dd43430c598e31d22ac6ea3a39c13))
(br 237
(br 18
(k 6 15 0x658b91ae1425b905156374918bf11323a35c9896639c35c4d8dd38c294db0479ae2e435d131ba48d0b0b708d32c389051aa5dc6d89a93217e588469562264d889a163a4c3)
(k 8 30 0xb47b0d639c718628b71662b48f9965c42dc6913112c8c8db11319624ca50c32ac3a49d90b1ba2ad1d091a163749b8bf2762ac739192e420e5b919156414468cf1c69588290b1ba464d70b90b91f4b694120a39c988e31b6a18a185ba4633c4690d14238c5f9411563748c8db1ce4d88e8618e920e54c32ccf1664945548f1a28991f0c34c44757713f25633c9791d5b448d1712b50433d4f13735c42c4dd1343430c9592341427e414cb17a494a08b94ec434828d72fc30c9895637445c9a8c926232c829414647387386925e464db0cb0ab26c4394129a35c5f90511e374e307c4dc538a19ae26e9d89f2a624c3d889a4645c6492b17e196838869115546e8a1a0a2464748296616e2cc6a8c611a2e44da3223a44c678d6256558e712314f44ca094d1ba414e314f1866d8598cf16e4ec8e89aa324146194114a324558dd42c31))
(k 8 29 0x1863a4899071ba1869186588e216958859ae216628e70950d2718770bf27c3545b88f20e39c6310d216598648b346430c5291d16e23c6e9561ce6d8898d72561ac5c9311c636d4312317e4dc558e321a2cc6d9411ba4647393613719e4751316e4bc30d232b24c46488ea562fc4ace323e26e868ab22e50435d051b62224147192315644c6da7617e1726591319e2cc6d8e2256504748a524644d0b1ba2822ac4d8db2623a5191ce0f88e8269862945b8d123e19638d370e94a4478bf0a55542466190b44c4dc719ae16e1ae718c30f6294558c617ea08718c31b62dca08b9314738dd0db20a504748c94641bcac86a97e554988a111e33c558db23e4646b9411ce3749b0c418a6586596e2ac6e92317e16e2e44393124a26cb31ce2464146e9c622e6d8628b71ae374918cf156858828d721a42c4d51324a39ca08e930c25)))
(br 87
(k 7 22 0xe915a2fc1da2642c6e8d726e47c4789b1ce1d21ac4d9661868b86791725e5046a8830fa2e43b8adab253c33d2b0a56146b90516622e9899622e48cdb153246558598cb26e44c918bf41c32c899251aa4c4a391d20e534e3)
(br 12
(k 7 30 0x24c25a658889366195517a172748d723a2844351909318c44c6b2822764c51f0c33244445689f31432d2b1ba48c32cbf20a0b12e48296639c2e4618e91ba2ccb71172b6374a99232ac2e45991d22648c294cf089b06618dd1133a50b0d71963545b91d2628386591129a3545388f20e2dc958ab1074745550538c41c29c9b18a464db)
(br 30
(k 7 37 0x13f0cf4dc5c91d29a554bb9311aa324a09471114bca791f2563748c89f0678f68b8888961134646b2a62cc82820c3d9869d89d888a263186598a196494bf0e91134448ba4639c276658b32dc30c9195619e30ca091929a35c5294723a4aca99231ba3a50b0b31ae4bc8f95926229c5fa0e26a186628cb0d22dc8e907286414469c627645cdb)
(br 24
(k 8 23 0x1c617e388cb1722f4348a51ce0e91ec659052226187396613e33c61a160c6258349b60c6558989130ab4446a94d20e36c8e8e31ba4685994d24a4446585c90e294618e920e5b85a8b7107172858e91ba1965f8748cb1325986b0b30d22fd290e917e1ac25aee1ba9a84994e1aa2e44f8cf262a18688b320e3184e9c62ac2e4951b60d212c528db1c621c8386523a1ac8d0e4654b686b9c62f4598ab21636c838b931433c6288d20a504738c92628c89b896a265dcaf92312d33c558bf1ba5048f9191ce36c9b)
(k 8 22 0xc31c632c558631662f26d89d94a4ac2946e9112dc32cb90c535c444918b356c166628e944c43430d1329a5045b8e92a62ac918dd42c414978ad1d28c83487d14e464468a51b68385c8cb1ae4349b8d52622fc718e7494434348e70fa2e43191913e414259071661ac718619b64ad430899d22dc838952864c4a78cb1c65c46b8ab17e3744754123e464738a19b64d89d92b28644c6b8dd1924145f86491d2cc2cd5312b2ac2fc7494122e918e711d13650c6b9c629e6d8898d7113324829411ba33c2ccab1134ec91a160cb4445b89b21a2cc738990962ac828a69b60ee858e930c25)))))))
(br 231
(br 30
(br 192
(k 7 32 0x4fd372aa35c5c8a52b651c54c9d97150ca093129a47c445231d221a6a8234cb4bc44d2b14147432d0711d2cc55864a2e19e6d8dd1ce1b61ae61a0a2263a46b8db1ce8c89294338c38c4f9412be2828b90d20e3748c8db17239cc50cb1863a48b94f1c636c738dd2dc4aca09070bd464504e90d7434294cf0cb30c32d170c317a2c4948d744c5053b23a0fa30cc92463750b)
(br 162
(k 8 32 0x24c2aa8990b1134b49590d2323168285ca76494988d732c6e8659921265e86b96227c1726597e314318658b717e4c46b9661aa226678dd1072dc9b91d29e35c5991926c4ac748dd26ea088591345c196898d71665386490522e4ec33c931ba4c49b9532ac2ac678e92765048b90b48c276a096d29a26e978b32522f46490d14e474828345131ec414b910b2dc4bce92e21d26a93d12545c50c9f13d2fc9193130c738658a0a2245c478d71ba4748290738c45cdb)
(k 8 34 0xbf2760c944ccb2561966b86ba4a14a4c837513172b586e8a550457c6289f45c196528c9226534628bd1622fd4f0959965b88b8bf136bb8b68b9a764445b4cf25e276a18dd29aca8898dd564325310b70b7414b30a79668e89289b18a4146e93726254cab0bf1d25048ba4615560c858b718a5cc97896a1a5046488897e1965585c97a17a9b89794e21a829231d2618e711122650c4c88d23a414838cb38c45ca790736c24c6e8a71ae41c9885f8b914a4649b9552825cc119051aa50c2585c91353c3245307120c294b720e56c4bd3111935ccb09f4742fd5311d16e2fc9a8d726e4c4b30c9166628988678dd44c6b8b32324d8628e92a65585f8cf1d25048ba461112d689865a164bcbb888a3a534a08859134944a53d26224a8b8929562626a89d96e226918e930c7383199522e6d865889a224746a94d24a35ca190720a36c21c8d38ddb)))
(k 8 33 0x2fc6e94129e4bc9b91f20a45c838e709656c1ec8698636c598388e946430c471134ac47c8c91322e4ec989592da1a44386f1025f4af8c9113294a09961ce1c5250e92ac226584cb12f30c9188f16647432d072824947494d0979863180e5252325587497a3750b0cb1aa7184450d1d241c8e85f8ca29c41d4f24a284718ab12336ca091f1ba39c8c93610d44c434c314a3444789b0ae2649194d0cb41c30ce90e92ac8e8dd1b639c2fc6a9c621630c6d97a46844cc30a635cb092b1065fc2f9432465342ad2f0ea47c5f8bb9230ea26ca695e29c598a117223c71871a0e5244f889a4a1325e8ad1b639cc50499963a45991d2be1968b9771a24c46d8e70db4143a4c317e26c6e88392338c38c8ea221662a67193b47cb7))
(br 30
(br 21
(br 162
(br 192
(k 7 28 0x24630c33ccb1d247c4f8a723a2cc52865a0e20e6a8618c619e5088899225e6b888a6a2ac48d1712b4146d8dd1ce1963a46b8db1ce8c8469c619238c6d8bf2e654caa9191723747398a23e4ac748e31b639c6e96e21a2d49595528227c6b9190cb33c464e910748c3d8749563750b)
(k 8 29 0x56c5691729a434978a132c26cbf17241c32cb7282374445231561ba8e8898c61925985c8cb314494659ae2568286286a9965ac7492527633c33d1311945c648dd0c648c3d8ab42c4bc9b8aaa265044dd2527a5dc8b9532464c46a8e930c314b690716e374e31ce22e6d85b8ab1664c48986f0fa24c54c33d1335c44c498b3156b5889a7629c1ecbf22e19e2dc6a8b91661665050b21a3248c8c1a0a5348393111345ccb07b14a2826788ea5e3a485882a9a4f4bb9172464c4c31ce22e6d889838a22474828d720e36c6a94311a71bb61661a25c86894a20c9b9312261566b84782999e2ac9bad6166318918d650c9d8898cf24c538538b32fc8b82cd0b0e933c4692f20e20ea68959364c4a19962ee33c9794d22e48c988d51d26188b9b61864b4be8b711a3748e9c639db7))
(k 8 23 0x33c33c9b10b2cc4f8d519231455874a46076494748dd0f62aca396e4c444d3b14e1664943d97e45c14a4ecb526e2b4324b317e5041c4b90b9414414d71561926282953b2dc44c889366580cf50c7b2be32d132ee1969794d0c14c432d17113494434d51562d6858b72823a4c31ce28645cdb0c52222b46a88f08f35ca190520e36c6588e96e234e30a193642c558b324a16644cd713b21616e598ab5ac5385983e8f65f9170b519e2fc8c93714d41435d5b20e50c41c529aa22e988b30c5324cb06baaa3546750d25e42c4954129a1aa98889aa63445051713b414918e930c7389b91729e6d8674c51ae2b48e8dd38d81))
(k 8 21 0x2dc1f4b309b33c42c990de2ac928a70a719e5f91709914a5043e94f1ae4c4498469924145c8ab18a494cb1ce22635ce31b626e5545394122e3245b8ab1b639c9190b17a3a4c30598e92dc678859322269d86f156494538538b31725f9171132aa4148c96d0a535c4d8b91564c46299626e35ce31ce29e6d8888a099e1669791724639c4bd050ab27c44d0b1b635471986ed8498c30b92cc8c89b0e9186918a98f64c4508c911e35430d371ba14e33cbf0a518616a898bf19246430c4d9ae4c4629961d2558e711d2467188b89b36d9f))
(k 7 35 0xbeaaa5249b8a52da314978ab16e354a093b23e41c50489ab22fa2e8aa86597e2cd250ad1d242ca0a6a282718db0b91d238cc30db4c41f4d715532448d17088ada2344c85d41444c558db1862647485f9591866a9292f4282859051b630c71a9a39c5f4749254643548b8db1ce4653d061a16186589771422865f89d99218c8f9370a126c598db18a4c48c8e74340a2748d71c64f49891710741441d0d1ce8e8dd))))))))))))
(br 150
(br 81
(br 60
(k 7 22 0x264265131133442fd2324a3541f448cd14ec41d411721ba13e9288f1aa2b49493722246489a1616e53d1712b29c42c949190c94442e4d532c256a093511a1148889914e345050e915a314988b72ac41c464cb29419e888cb35c49488907136718e70ad18a6d84d5111d21d28e8b92864944945ca161365b89f09b35c4450511d1aa2dcbf18a36cc3)
(br 57
(br 109
(k 3 4 0xb713b3145e8c3)
(br 72
(k 8 22 0x38c9592329e3448685392b1ae2cc688e744c4bc8f9861aa2226188f2561bc6789b32c2f4af8b916e1ed171560c522e888e91ba9a8918c31c64445590d41422e658b71ae2cc4f92f1ce8c856877172264628379862dc2dd0713e232598dd1ce8584d85f8ee10e598e70b32dc42c8d0f60f631861896226444619232163a55311f2261ecb398f26e18c598e768c5048e858a1a216828e91ae958929c618611a678b71c639d170771a2264598a71ce358658d72ac48c358ab1664646290b27c310b9276294898ad1ba1726885289b32c718c917a16e628629861865385e883a4a344618658ee5f8619232164f8828cb216598678bf16614c718d619e4ac359561624ac6289b16627c719ae39c1f)
(k 8 26 0x22e3743451120e16e7484ca1a24a7183194e31444cd713722e47c6b98617e8c88995619238c618ee39c4146490d20e4945c9132323147189b32c444748e32322ac9f09b11d4ac658e72cc29445cb922621a6186199e21a6e8e742c53c8b89910e2b4494cb17229c588711531174ecc306b09c7188e88709638c6196e20a4348b83894e41c8c91313233c7b0bf22633c6316719648c9b0b71ba32c95863186858628e31863b85b91f17e30c7187b27c22e4143b99630cab0bd22629c9896639c32c898e319e6b84a19606f30d110bf44c474d72561968b888a6a1869184699e3a42f465a3222220c5f96e19e32c9198f26c0ee88a0e28630c9f0a198633c438d722e474ac92b1564ed0509f24659843426c89a4a658dd23a464838b11420e2568b342c7385b88d38c3d)))
(br 51
(br 72
(k 7 23 0x22230c588c91722645e8444c33144452309a996464464cf45c2fc6787b11d26c8f92f2562f44f888a462583d8cf18c4946b8cb1724ac4c8691c432d070d7414196618cf24628483a1617242c7494f2dc4146590b2cc1a25f8cb192264628a71ae3588384138c738988659866d8658b912a23cab)
(br 90
(k 6 19 0x2263143d8e930c4790714313544ccb0810f66486186296e858618b72ac5383e88990e2dc6e8c933c2e432cd11ba3544c92329419e8890523a47c9790735c2f4b31ce136718db)
(k 8 28 0x186222898b117a3a48e9070c335c30d4106a9964ad170cb4145585fa3225644c9299e13e598e714136c186628db2642ac6d8dd1ce47c5f89b25641c494b31aa318a18c31b65b8658bf38c21c6b8a518626c739a223a1a2888e920a41c6da46186354958bd11a50c44d2319632447cb715617a7488b94333c286898b91aa2f4888d122e294630c313e2643592b17a32c254ab31432d070d10d130c65a0a0cf44c6592f13e325191ce25626c738cb1ae598658b738c2f4539b6188898c50e23244c8bd16e2848e9071622cc6e8e742c0c92223550d24a618bf13e3748f91d2562f42fd2308d33c47cb70c33a432d071ce19239cb308d1322dcab11f21a0ae618cb23a8282ad1124a5043589b23e474838b70c32345e92b166284658ad1726282fccf17a2dc4f92f1ae39d190c316e474898cf1422c48386595a2cc6e8e742c35ce308f36c3d)))
(br 90
(k 1 0 0x0)
(br 30
(br 162
(k 7 34 0x2dc344b918a4349b93122623c6e94f19235441ce90a532c4447495a24a344bf07d29c44c32ccf35c494628629ae2dcab0b10658d119e27c2d0f629c649322f45294d09f2045593d0c5504ac9310b148c314bf17212f162889ae196135351aa28682886a3e4a48e8899d2618e70b913229c859251965988e8d738c464db)
(k 8 30 0x1232b25c93122614a354cb132474748dd0b72f46485c98a177494bf07d29c31442c6f17e48c6a92913e29c8b92f2ee4d48f88fa0a2268e8e930c32c9b87129a54c588b710e196a1a9e24a33c5b95623a2fc659312cc738444c325e1726591d256494434c513e41c4d9191666b8a08b738c4ec619b6256374354648b932c284bf0cb3442e52314f1a4528e90b94142e48f8e92622fd1d07d29c2e43e9312cc494888869966b8e711d1ae718888a736c444324c514e2f4c595f0ca4a45c8b7032a7648d2f1aa39c8e9351131968b84da3e286a08559d223e828928c542c48cdb30dbd0c317a324a094d26a3141f49290d2b2888a18b95b45b92f11345c82889a3e41c958ab1ba19e45c8f90729a414958ab1aa324cb0c33a4444838cb294598e71c62466d84d88994a39d191111d230c9b94f27638ca48d525e8e86d8cb22645c928d116638c73a6213e2c4534c319e2ac4d91935d9f))
(k 7 35 0x6499618c8589b2c25349286193223c4992b1422766a86296e25291885a0e27c8c830cc52f42fc3550d2321c4a68c520e0ba5e97214e568a50bd2c432c5691933c6e8869a2192598618b33a41326588f2ac53c9188f8a730c558cf2228289789b0cf32c949052562ccd71ce0e22dc4d9c618a18a988cb186294db))))))
(br 69
(br 51
(br 115
(k 1 0 0x0)
(br 98
(k 6 24 0x1ae0cb30c8c8570e635c8e87b44c978a117226c5694305a986858a786f2dc2ac8f1b617a8391f13e2265f8b3)
(br 48
(k 6 22 0x4f8e31ba23c8f9071964bc5691d1722f4558b322e17a494959131ba3250b12533c2868f8dd2dc474618bd20e748af8d717242c42cb3136868568a114a35c5c90746430cdb)
(k 8 30 0x44ccb1862644d8619d25042fc9f061a0a444b711109b41d25056a2241497a1a15a1963a4b71ba27c71a2e11a26ca708d2ac32ccf04d9c644c4c8dd18c434db06199644c838e335c20ea191310e4bc6da321862b46e8811aa45d0b10b24a2045092926227c5891723e374648631a248c898cf0c938c0f692986354294cb0c33a416229d111d247c719360b130c5989f21635d0d1131d22b45c90b46432cdb12b22e30ca192f12942c345231d2374558db2dc191111c61362cc4f8bf172618e919e2226584d8dd2dc475050bd22641d0b0991962dc838b320a1868592f19e35d0d08399635c5c94a1962dc5f8bd1024345c93146432cdb1b442c868c319638c9191f16e45c6e9071d20d24f431a0a15a264918b326a42c319071d28988294a2e43744c8d52228e826a65a2623c978b31ba27c354e914e42c4d4d71c44c48991d2162cc508b946433c829a236cb5))))
(br 201
(br 115
(k 1 0 0x0)
(br 48
(k 7 26 0x21a33c5c857a0a35c4f8bd162474318ab0628ad2644d87111e41c8b90d1aa324589531ba8588326a2564745596e1aa9188997e1064dc9889b1132944f8cf2162f46b8ab2a645c9191f11f4745c94d02d35447cb730c2dc8696618633c599073a44749891325e2e4858d7464444928d538c41cdb)
(br 60
(br 39
(k 6 17 0x568c51c62fc6792923e45c6e8e921a186474868e919228513056a224148b90732c33c85a320fa21c2e5531262946e8632463a46196e2766d86b8c322648cd1)
(br 21
(k 8 24 0x6486b93241c2fcad1aa33c74856996222688658e91c63544793622238c9792320e504558839661aa858cf2520e27483e87117226ca70a1172828889a2de87190b45c30cc515923a444748ab2dc4ec6591313235d0d10b22650c689254646d82e4cb24a4746a8b718a464559071c654c6da9e0e2264958cb24a48c898b10cb2fc35ce30c51d238c5f9862222c4a08e32263a5170ad0c9144448c50822544d8fa22630c829a217e38c589421c64748c9131865285591323a38c4d8c5232988618b710e44c5596636c1969591320e38c628db53c73)
(br 18
(k 8 27 0x20a24a8591124633c6e9310cb38c50c628b321626c5b98627a948e90d7256868888bf23a45c9e9591d2435130d721633c8ea3236c38c33d432b62cc559131b6a784450b1c6414688dd20e36c26c598d7434434598cb156314b91292164348393544c7485c8bd16e36c98a321c64bc8892b1ba35474941475bd0c323a4acc591723e48c6e8959563a4688a114e32c4ad4f0a72569d9312261865f85e92b2262acb308d38c2dc558cf18638ca50d716e41c718cf18c294db0590c617c6b8270763145984508214c9b1cc4742e4cb11130c928659361424949511d4bc29c528b911e2b4d7149216598ab11d3a442c4451d0e22e4508d14646d86d8b34c430c658bf38d9f)
(k 7 27 0x27c52855ac254c948dd12338c5c8b319e4ac82892a3e0e68b88f11f2dc5b51d0c34bc2b45b8a11663750b12b1c66a88990b41c474e91130d532c678d74344448591323e2cc42cc306d14c7193620e494c514317a42c678d14644bcdb))))
(br 54
(k 8 25 0xdd22649445ce325e19630d0512f3440f62bcc314e3544995324638c4f9351d233c978b744432c7195b25e838ab12b2524945c9132cc12a2e45f98638c838b71aa31830c67a4a4746a90720a2dc8b9411ba858928cb1922fc598a123e48ca98b91a22dc4790731435c618d12c247c8b93d262314659430cb17e3749884b25629cb58b94eca78888cb1ae4ac6e8a117229c478bf16632456a2616641c6a88f19644c508ad26d0d081222314388a11922cc5392b1d234465889a9e226988bf4644bcdb)
(br 90
(k 7 30 0x18624a4342b1622846788127a24a478a71723545f9311254ac5691716e48c30d1f20e3747484ad4f12516b4353b0c335c9890732c4144d9c623e45c9190b1722646e94a0870ac47834a6e4f4a48b30e248c48cbf26a654b693117232432c6b8b32162fc2988f15a868a513b474508b144c32c8b8a196e2fc8e97125e35c35d0b19e2845ca3226244c5c8d7166688db)
(br 18
(br 98
(k 5 17 0x8981949935c8389b17223c658b316e32432d1911134450850a622da868db)
(br 57
(k 7 24 0xcf564898659134ec5295320a4ac9a89b12b2dc9191f1134746e8899d2246718859131ae8388691d2265346e93524a33c85a2e22e4ec618e31361868691353c1c4898391362dc8688f1a29884d90725647c719232262dc558c622e42c678c923a5c4509314644bcdb)
(br 21
(k 8 26 0x558b91863448f9311c637433ccb0cb17e8986e8e345c2dc599d211142c919171aa33c6591f1c6928618e91c64d8588c30ca2cc5f8b70c31aa9d89b43424a4446587131641cd723a4c48b8389c637430c8591d44c1865b9d22264d8618cb14e2fc6890522219e6ba1a0c885911136204388a119232c8b93119e2fd1912f36c2549d91722654c9a8532b62ac8c8b71191c650cad8b315654c89bb641c6da9e0d144c8b8ad1ba2e430cbf0c34ec44c530c35c4ad92f20e24c434b30c341417e618c6186918ab21621633c658832622fc598d10e247c4d9ae1963a4558dd2dc2a6619c636caf11122625e748d711e33c294b59c626a44cb30e32ac41c8993622645c5e90749444c32d2b2862cd0d1131ae2e47195b23e4ac8388f16e3746314f36c50c9591d25e36d1905e8c335c568dd42dbd)
(k 6 18 0x1861ec478dd21a24c2e50714e36c568e90e915a2849896635430cbf0d538c44c97992135354498cf1b60e26489932c4ac858ab1864bc918db1d2374b7))))
(br 57
(k 7 29 0x20ab58c52224dcb38cf14142c94885aa657c5652f29a2e647547113344474c310b18637535111226a188391348c4d49790b2263748e9231569d8a19c618647c71913156318978d71d222292a320c532c598e329c14e9d8a523a44c718dd17a33d1712b1c6374868b318a41c8c8ab226a787191322e23c618d14c44ecdb10d21644c718d716636c9b)
(k 8 22 0x4c8e916e4ec678dd14e28442c8388f35c48c898ab216888618d511e2dc5392318c4ac6e8a123e9a8bb91316e6284d91320e264498c918a2dccb10b23a2dd1913b1562cc32d1323a17a344659ae1963a4cf5b4246898b32fc32c8e9172462cd3113b36c4448b9251362aca68d520e36d4f0d718618c649c610542c8892316e47c988599563745f8928d738c05a4c8d522e38c5b93513147cc30b30ab2dce90c320e2e44792b26c20c32cc326226c598619ae868bd8d124a2b48b96726a5249195b1660cb444bf23a4ac838659d24f51305e9ae2dc508d122e32c9886899e8c8619131aa264478ad14e35c498b316e2ac4ace320e54d4f14f36c2b))))))))
(br 21
(br 115
(k 1 0 0x0)
(br 60
(k 8 22 0x1111c6222929230e345c628d123e37442c6ba0e1c64d888a523a428665a1a21a6d81bd111964d4689171863a51310b1562dc6d93119e4d51914d1d230c6b8d525e4eca78e347441c858899ae2cc50871192314494bf1c62264946291932c44d311131d233c4f8ab1c68b84993b1564bc8b89b1965385985311738c5591353c414679a236c204929291722ac7185c9aa3a4c36f42dc5f8619a241c898a716625e858dd13633c5588e9d220e6284bccb2263150d0c336c474598cf2621c4508db4642b4958a10e24946588f1c641c4d9ae398414b911135c2c4c32a6142719490b94749a88e98a4f438d1714147c6e8494e34c4344928c319689888a5222624a858cb1a2285190c323a748828b119233d0d0c336d45)
(br 90
(k 7 27 0x9293b1774348b9864c4cb88f14a344ad82225dc4a9964c45887b2924d4c344c32c531ba2a69586591324c30ccf1132ac494b311341c0e2898d111a354839593a41ae898b347444ca18b120a45c678a12b624c918d11ba47c4792b16e31851d432561c45089f25e35c3a51714333c5ca320bd083444559132566b94120e2b449923166324408711aa25e618b7162858929170c6718db)
(br 54
(k 7 22 0x22641c6a889a5218686897a2e186829110bf27c5385f99e20a14e8892514a6584d8b88e2718444cb1d223c718cf20a4a85b92b226ad8618711c62e4d71561a247c718dd1722fc6a90716e3185e8d516e264838c916620458917282284678dd42c15a6b8a120e2dc5f89b166434c510d36c17a6b8bf1a22dc9894f19e36d19)
(br 12
(k 8 27 0x2a650c958e923248c8e84bcb92762644a8c51424dca18dd42c55865a260208b32645c91d21a8592b20e5848289b262294658a110b33c6887135c4c4898b92d65349791f18a4744f8bd16248c6e90b1563a5170cb29c4ec4952b226a78588cb2564348e90703651c6294d20a26c678bd16e2cc3189f2fc31432c9912a35c5e8659665045586b8f62e46a8b71133a444c9b1291724c4558b145c18a4c91116e1050b14a6189291714d414839c620e48cdb)
(k 8 30 0x4a4bf20a35444c7190522e4dc8f92f1d26182c9962244f8899421a2439350cb2642fcd70c31965286e97a17a6d88b8db1426786588f26a284868e31ba648388991ae56c8f92b22e48c494839c636c6e88f18c32cb908d1aa3a4ab14322635c558db4644348392b18648c648db1565b88391d2264945590d2322f4b311924a25423c810e233c6186f04c97a4346a8b12b48b8a11ba8585b8991ae2243245917207d30c5c8a71ae388bf0c326c5986589f4c4444d114236cc5))))))
(br 54
(br 12
(k 7 25 0x24a16238c6484d98a888bd0ba4d45f88f19e2ac738569aa26444d070e72cc234e908d41411a61a3a1964ac8f8889d241c918b310d4145596e25e35c738cf17e23c9192b1c6354838c621a6d845d2b1ce36c74a3218a14a888b71664742dd07142354494ad1ba39d0b)
(k 8 32 0x44c4bc988e923a618d71ba4ac44d1907b29c464bf1131ae4a4a983153b30d0d08d4143145b95639c48cdb1132464ac6a8db16e318618c9196718658e31b683841d1d192414868e72cc5644ecb719e2948c8b323a44c2cd071ba39d0b01f47111a6186e9924a46a8bd1722fc6788f15639c5986588f314314658e713635459a1a22645c438e7464434db1490c31c48ea0a10530c8b8b31565b84d91325638c6a8c628630c918b316e19e9d91d226172528dd1ce858988bf1ae53c658e31b683b3e25e2dc4d8ad11332c8f94110b33c478d50d216e5c92b1135248c9291263a444d1d17e374738679ae1d239c8e96626a42c61a0a29e35c898bf41c44c6591f15a504a690711a2948c8d526e2e44791d1ce2cd311111aa31444d5348c4bc6a8b72ac48ce312336caf))
(br 109
(k 2 3 0x27688919)
(br 48
(k 7 21 0x2dca1892a6212350d0523a41c6e8618e917e898688b922e4ac538bf19e374838ad1aa13262a1a23a3144d9ae1863545b90718c292618b725635474874a2e375351432262e498a3239c4348391924a39cb30d721a23c534b90c517a8388b95a15a58861a26354508dd1ce8589291720a41ce3)
(k 8 31 0x16e0e2578d714330c4684d8d72ee41c988c91ba2b4508d117229c498a517a2351323a48c234ab19e25644c5c8a14642e4678dd42c4ac8997e39c30c4d8618e2324b30d11323545b8dd18c41c4d9c6196222718c32524d4478748e32528b87188f9868286593616e26d0d10d2223a492a262ac13635cc31c641c6311d25644c988bf0c626d190d717223c83a1639c1625b8cb082344568e910b264144388d1224414858e7584509661288885b99623e6195b12f4943a4388b945c4953b11f1c64d86489b0c33a51307118644d0d0e92ac4ac35c7189b30c918ab1ba3189591331218c3488d13e4bc8e8bf1362ac5c90717a8c86a8509ae23c83a1639c4345a9191d22f45c8ad0b91f44d8951120e2208a12cc1905ba1623e618b32561866588899212f32c5f8d720e2b44489b166868899a222248c568ab4c45085e97239cc5)))))))
(br 57
(br 51
(k 8 27 0x4ec264d71ba24c47a16132898e920e47c3a5230e94ac2dc8999622630c628e91ce6881dccb1ce4d88890738c38c659b60ab48c658e912330c4ad0b0bd36d4112f19e2f5191671ae44c478cf24638c57cb31371c65f88890b27c5c8e70618b742d2f23e16638d0711146525056a1a5348c8d119229c588ab2164ac4391f2462e45e92f11e4746e8e913e14a618e31ce8b847d2b0a51ae51c4d8bd464598e318a39c8e90d0cf1ae2dc4d8e326e8889d98641d4f)
(br 201
(k 8 29 0x1860c34dcca97711e54cd717e4f46e91326229c8f889a563a4838839371d24ac9793147430d231c625e4ac9188285ba3a4450b12b3a541083a821ce8f9232564dc9b0d71ce8c8678d71864c4739a226e434408bf1c62b26191324615a5c8859aa39c21686a5e47c26c6aa0e2228ca4a089a56434cb1ba33c8e8e718627c97a7608d32c256434cb4ec928e325e48c4f8a722616e5586317a4646786593525e57c529291564745c9250c642c918e330c73a2e2a64644ed1112b50c44cbf18a3464d8dd1174945991d21a35c7389293730c4dd4d14338c83a9e25e41cdb)
(br 21
(k 8 32 0x4ac47ca18618b71424945652b434494b91d224a8c93114a276434a1a222ce9b8c532c3d9230e92ac4ac8f13e07632cbf1361963b822265a866b89d8c641c738a694321a598928e907b3441791d0fa29cbc9171193245e90713735c276658e24ac628b912b2fc41c6316639d130b395332c6186b8c54bcb589a966196958b914a1863e886a2e16632d291112f41326ba0a14a478558f60cb494a68b122248ca98992d62945996e17235ca992312531452929292a086ba3a24a44c6b857a0a47507125464264dd1ce8585b9172464944d91d16641ce310d22230cdb)
(k 8 33 0x13725647c47c869370de21cac91712f20a5a45f9370762953b2522769285299e2569a8ac9d235c5cd3132c30ca998a1d28e854ccb21a8c89db1e1ae59c9d92b09c2fd2313e0e932c829231ae5589193602d30cca94d17a5045888f3163549494f1ce27c8f92b1dc18a8696611133c8b94f0e248c6e9251532fc478659322e4628bd23a35c32d2b10619e748b31ce898598cb10e53d071132224ec738c31aa318868b324a2dc4d89285ba1a4883298a14735d9912541c528b98c32e449513048a4ac18928619ae5e861a4605f30c6baee19627d3b10d54c41c7b02acd5276928d717a4d52b16b14330d050c34a430d1d0b913b14a4144992f2926592913e6cca18c319e35c8e953504434a9865a268b86b9534646e8e742c4c4a188ba0a374a4895a4a26c8e8b320e7189790d24630cdb))))
(br 189
(br 109
(k 3 6 0x9792320e29c86919)
(br 113
(k 5 18 0x91a22234928af1ae4dca18dd26a62c9594d23e28682882a922228e907)
(br 115
(k 1 0 0x0)
(br 101
(k 8 43 0x97965346624ac8992ee2fcc31425c4a496113f45c5392b2522e49b97f088b26b58a50cf4f4a094f09bb264ac97a0a534514959a214d42c9b95528e53ca4951256264169611a20b25b88327e68c22e61aee928b096b2ce4dc9db660834ac4953725e2766894914a4a44687160c4449b8d54c428a85a3211960d350bb9864ad5b1252d61649a8ab256464a793110d35cb311154c1370b4c317220ca08d52524c4a781da761aa95a860d14446793622e74850d0547c444234c926a093444e90af46433cbf08f2cc5088695a1921bd3116b56430c9b11911133ca5099102132324a4a1a284598ad232628b58ac96b14a284b516654c95861ada8586888b9863a5610c5216928b923e898a788596644d07)
(k 8 35 0xb724a53c9d9191ba4340469622049489114254c5299e264d10d641c8e8bd12618c3892509b17a2354f16a2e4628c944c20e474568b514a2bc9d96b2dc499532524446e91926e44d0b14e0934948e91f0f654c888d128624a4345c888a864ac9b91d20e8988f18a26cd706896254c5e92315a53c3592b14e5049b91f13e324a68b71aa41cbf02dd2b25e42cb341448c898e945c21644d252464a42fc388a19a25cca782fc6497928251c7b14a33c9f94d2a656cac91710d1dc9195529e5888907b2266289f92515e85a2224a2fcb710b16e15c6492919e48c35c8998a29c6f13b2a25546b95325253d35058a264dc3a8bd14a17e6b8cf14e2cc9b1134745588b840a8a2cc979d222e5c84d850d134ec8b95913b2869286ba3a12c678a5282534918b9156988265370f68285f90b354c3)))))
(br 201
(br 21
(br 87
(k 7 40 0x6b0f64dc8f88f29e504988a114e414588d517a314b391d0cb2b46e8b91ae344c789f096256a98898c650c1c43193103d314949531624bc8f9050f64746a8e930c8389d8e922641c5c88f1ae4186b92625223a8586b1ae59833ccb09b99e475130cb2ac599361869189d8cb1665f8e70bd19653cdb13b25642c318c324627c9791f29e36cb71233164ace3)
(br 222
(br 30
(k 7 21 0x10b2822164d432d3744c98865a7654ca1889a560de4d88985ba762e49789f26268885a462465f86592b2862cd4f10521a4649794e15633ca99231068b86585b87e1ae4f8bf19e2ac9192614a35ce31ce36c18a2dd112a61ec4dd2f16648ca691f282132928868e223e9888f9aa286718899d236cc3)
(br 60
(k 7 19 0x196196898e92625ac918bf24a262598e30cb1c66b89283795654c918cf2d624a59a1620a2b25c92926238c7493550421a2268ba224946a94d20ea7844cd71d22cc628e317e8e8e709936c42c494888a714a659530f64749a88d1aa47c7188893631438cb71d236cc3)
(br 54
(k 7 30 0xd71c6345111663a4ad92b1114142e4988dd47473844d1120e65832cc31ce628929291723748f92b20a474748cf1c639d17091a0e4bc618e92c2444b70c331e59c2768891744cad8a113e2b45c9532562cc5f8e712f2dc2cd611435250d0679172be899492b654ca192925e39d19027ab21c4648651aa5c49a88f2922c45c8bd25624c5292920a22e35d190c9284a09070d71ec5b91d0a10b72c45e92b11e5048e96637473a1613630cdb)
(br 39
(k 8 23 0x30c314d723e32c5291d0714ac4d88393b5c430c5995620e918619d219635c868e92522cca4a2619635d1908999650c418710fa2fc5b8931662e5610cb11942c5994216614a6184d9ae23c5c9a216232c8c8659922f45c86318a17235c6e96b13e2cd0b059a3a4ec3d86314a5b9231230b732cbf0659ae564a78c523e1ec5893513b2dc5291d11d3a4c30644ec95888a2648c59a621ae17235cc31412cc33cd1102186b89311421869d8a70e91865b86197e23a44c52a4616630c4793b20c5dc44cab19e294ad9192e210b504509ae282598899a2192989965a8e713123a5249290713635ce31072564bcdb)
(k 8 24 0xc30c34447484da4a47483882a821666d86d93215636c498b90bf48c6308d13639cd111121a36c6196e22632c4d92520ea785b85c99657cc78cf19239d1704d4c3444388d11425845992b29236c7398a0cf44c97953286284738db46441c6d9c618626a598cb22e5043d86b92639c32cb71ba858414cb16622632c32cb30e226cd7262354648c50d52e44ac7486325e5b9230cb2fc4d45b9c639c38cdb08898a2643d8b116e282858bd1134d46d8e30cb354749860c85c8d725e21c8e838966166618658c345cb586792627c44c618e923a468898d73144ad530cb11730c4f8d74ec20c8992b126319230cb2fc30c748631a24bc918ab2dc2468390d11e3448893639c41c829c636cb5)))))
(br 12
(k 8 35 0x20c4445391f20e4d8618b932c8c8959ae186b398f0cf1dc4f8618c62265988c92923a30c6a92f20a374ab12f11e32cc5065a762acb706a9d2a98558931663545b8b92a6172b58658d52c24345b9861ed0b10b1362cc838cb172a18344cf11135c828d523a2dc6189f29446432c889862dc958b34c44746a97e12530c5b8bf1722ad23056a3226c6e8d114e504a6889a4a53c988b119248c494558952a66192b23e474252618e22cc32c9d855a4a1ecb591d1ba8b865a0a1965c88896e23248c3da5e0b342c8f0c323e6a842ccb22629c4192341c30c558a716641c959371aa7484d83b88317226ccb2b616e9586b0c620a598598cb11e6b87b4344f1ce26230c4d90715635c919c627630cdb0658ad1668991d0b31964146891d20e434d7113314988b9041a563a43192f2dc9186597e23a35ce31ce26a6d8858d10ca2f46295325e5ac44ca18f626c5b9230c51362cc379562e49a8d511d3a4718db30c67)
(k 7 31 0x33c11e2042ba26324bb94109641498943106658d50e92f432ca71722162e49d8531ae234b998f20a5586a86a9722ac6794326a1c49310b18c4f885aa61372f48290711e4345c85599653c649312cc42c6598a0dd42ca394f1964c45293b0c65b8a9a461362cc8394713e48cbf11318a27e858b329a2945c865ab2286bb89fa622268b8889362228e9350cb47c4456b13b2dc2e52310d2866a89f9173a45ad5330c222a1907246718e71311864d4db))))
(br 87
(k 7 33 0x9b99642c3149a863252558831622f426a618a11ec32ccf11e4bc6a8ad0cb47c68cb39362765b88997224a9589323a37430c899d22228388591721a41c748c517a2e45b9771261d28e865a6229c97a3221a42cb30c32262cc4997e26e44426c628cb42c978b323e474838b911e6b85b859a164ec318859862ad0507b156918e712338c48cdb)
(br 72
(k 7 23 0x2e42f45c9412ac6e8b71d231433cd10ab54c4954f0e945c9188314e1665f8598b111735442cb72a64bc918d126a47c8e8ab0b33a4c30b724a14114e2c95622e5c8c91aa14e24c6ba1a20c33c14d0b26c26c5f11e1065f85b82e2568f833d191a29a84fd0b2cc44d070b73a4cb14324630c6e925136718e709da5641cdb)
(br 12
(br 48
(k 7 25 0x688cb11130c718d525e3748f88f1d209b44d251314747389a9661622226189f16639c978d543483816a2accf44c988b91ce1d268a3217a30cdb0619354448e9231b639cc508328648c978c316627ca9888a7636c36d190e3222464748dd25e8b96e2224944c8a517a2c4a08632a62764dc529472822cca19ae4bc918930cb2226186787e1bc30cb920e4742e4d51192dc4349f1ba39d0b)
(br 51
(k 7 18 0x32c32d111ba186748958cb38c38c62a4a22238c9b088956294568b11722fc8e8e919e39d1312523a598628cb1368382644d8619628992b16641c7392f434294648b717a4bc8e8d71ce8c862852a264748c90712f1866b86b8c323a678618de27c6e8e742c504db)
(br 39
(k 7 38 0x32c558c91062c4494559861749a94927a15c988712562b4498a525254c6e91f08886919e89863286344508810e224d190cb2e46a895a0a20a5986ba3a19647861a5e19630c6a9d22a6918988e925e374b712b1ae32c4192341c4c4648d11aa1965c8c51422644f8ad10b2c430cb70b720a1c4b30c354d0d064a2618c468b113e29ca98c32465f86592b2d648ce31ce24641cdb)
(k 8 35 0x1f4cb17a2e4a08b70ab24a5986594e09b14d3b0531bc4fc2992b1664149789f34433d170cb54c2ac631352564c45891323a27c539060de1922f92f16633c4f8dd24c32c689252fc3a5231ce16e32ce309936c264558cb16e42c32c6514e12a9288697254c5052317a19647cd51c623a748db30c4341ec378cb13642c5c8d523e4d45298627c5692b2e6464478a08c30b532c469352323245e99e1ba30cb713b4bc18a61b0613b4355312524c8e853cb393f44ca68c531e18c8b92b1aa54c9788f13e4745b8931ba558869252cc4a42cd3711e354e910b0d532c378d71068388e97e39c276868a510241c8e8ab4144ec558e948c50c889072467189190736c6d))))
(k 8 27 0x9d8d1a2650c8f96712654c9192f1664ac6e8b91ce38c828749aa0e911357d1132c2228993b25647d2511313b31e54c4fa2224c50d0525e4ac73a1a21a6d86da0e2563a4919532221969d8c31b619630c6da1a5b8898559863a48e9251ba312718b91ce8b84c838a26434a992f0ca2e4478ad1960cb44d171ba47c959070c32fc4ad231665246d8e731427e658b31724c44acd725e39c6da322b22d4438ab1594946e9070928822c45696b1112d4ca90744c2b2868fa19e34834ae21866a8a5172196444568d54a441d1d0839ae4a417ccb1c441c315111622946e91d20435c929422864acb70d725230d050710b532c5ba320c626a89a2e28637483a8239d0b)))))
(br 162
(br 109
(k 1 1 0x10d)
(br 140
(k 5 19 0x16b0d74945b94f0be5e49e86b8a222634917172324598a511762c42ca10e2222988e7)
(br 60
(k 6 16 0x888e324645c8f8b30c922e4a4a493523a3a473a261c644c8e91a22e9588f92b1c6828918cb1c621c89a0e1961ce89a1a22e262928e720e6282224a84725e1ed2523a41450507125434505172523750b)
(br 39
(k 7 30 0x2645398653c9b8ad1ba47c388831aa41c498b70c32fcad86b1364ac534569252cc16e8890723e748e710b1422dc6b95329e3545c92f22e4d4529051a222238885a824a444ce90cf4c4cb092a264ec588a12b620c599412465dc868591ba5848f93111150c186888e226c948889294144ed6d1114d44dd1d11314322685a9221650c83a562267496a1862dc4d91d26a374e3)
(k 8 28 0x44c2e4cb0d71c432cc52861269186b0f61ae5047396616e14e928cb1aa61815a658cf44ca185f17a1a43e91723a2945b8bf26e41c9189f44430c658b734430c658e71aa41c9b0c316e748588dd38c44c8592528629c6287b13638c689420ab1bca08c32e2344ad92321a2cc435770a12c46e91f2524d444d610c5196a1859a561ceb68618ab2dc32c5c8c3156a48959d21427188691126e354738e320e4d96a0b6a2633d111c647c73a621ae2ac498a722e2fc444cb09b33c8f92b2522cc4bd1d1ce35448cb709aa2674850cc3156828828cb2268384952b0c519633c7390744d970c309344c598c60d730c5b8e70889866587b1662c25ad4911345c6e92942c35c618dd38c3d)))))
(br 12
(k 8 23 0xcb0c31968691d1d221a928839c65044bc6306793f26a8989f25e38c8392344447c8391121a5b85b92b246234749311a2196388a745c32c61864a1a4d4598e7314444568a98c332c2c94112a186588b923a5246e89496618639c7112523a508b8a2e8583188d0d71ec9786b1aa20c44c9b23e226ad92b055986234e90e341450d0d0e92cc44c2dd1120a4bc8b9961861866592b24639cc509b29e35c9791341c1aeac8b092544cca9292d645ca093b1ce05a2dc8e8b31064d4c31ba8589e216444568bd20e29c648e922e3143e8b911d2dc5f8509661c433d311ce8c8988c336c464588bd1723145f89f0c61d21ae659051724bcab1252dc3a45fa461ec2ad3b0d719e32d0b1ce17e2dce311136c4345588119627c6888914a2f45c8d50ab1ec32cb71134d44d88e9d24146d8e330c67)
(br 222
(br 30
(k 6 17 0x12513235c8b94f0fa28642c958a11d25045b9961962dcd111329c2ad230b92fc2fc2acd71d226c9891d2cc738a18b7196718db13b2861968992514e504988d526a23a74816a0a38c25289a3e2864ec5993636cc3)
(br 60
(k 6 17 0x1562566b8e91922264d87d24629c6286a9c624a5f86b9a215a494539311c626c7496639c44c2e50b20a2cc388bf1923146a86896e38ccb14f36c204264899562e4444b70f6354748e320a36cc3)
(br 54
(k 7 18 0x30c3550524644c435251d21d28e81ecc31963a4c78e324627c9aa2223e4448390d2dc30c7192b1963a43553145c434db0cb12522e47c918bd26a618db1ce1965b8ad2922e4c50a524a1f46b90d22e2e4988e71b68c8618cf26e4ac8e9071ce2dc5c8a999611e24a6587b25641c8e9022cc5849294220ea0895a2e1862dc888811aa41ca09623750b)
(k 8 24 0x10524644c618e924a27644c92a1a1ae14aa18c32da4d5110ab1863548f8e318c32c2dd6d2be39c71a2e19230c598cb25245ca08dd42c494558b721a39cc50ab1234ec7488320e1acad8b925626c868434c342c17292886986598678c317e8984d8e924a4ec95ac222639c9193b18668842d1313653cad8d716e658858cb1c62949191328444c618cb4c424630d111424347398a2789b94f2f2474a997119224a858b30e24c4508e74642866592b1ba47c838831072cc4996d1d22469289a9712225045989f14a3750b1ce18632c6892f1565b8469c61ce4746a8e322247c8393622630c749072462fc30ce319239c4444792f20a434839492dc44c748bf56c35c738e226a598829072224bc8b94332c30c919431ce628a08d719e2dc9d8e71662e6618b11ba8589e26232c4d91d29e3245c8bf16e8c96a26230cdb))))
(k 8 24 0x286658b3a262269d88e8ee5acc789f0c354c4ec6313b1ec4ed2325639c414838cb38c50c8290724657cb310519638c919562466d8889371b638ca491d2561427485288e226b088eab2222a08888c63553511f20e444868db2765b829cc30b732caf87126239c9492314d38d17061a2622e658db1ce0b32ad233142fc658659ae47c959250f627c9797722e20e9890d16e2e4738db4640cf2d5132462cc5c87d1ce2dc4445b9862f2958499ba5045050715929a41c68d7724657c3da4a0a54451912b45d0b)))))))))
(br 159
(br 81
(br 115
(k 1 0 0x0)
(br 109
(k 2 3 0x4c48b923)
(br 51
(k 7 26 0x42c6e89b0c92cc8293726241c414b911f06c1d894aa60dd53c9799524a47c9b9071723454317e17e91842cb74ec44c528f62163449293b1052cd6b10b1bc345171562224ecd70d729c4dc9788e8bd48ca08d52522268b868a0a3a48598618645c9e9251364dcb594d2b64a44a48ca1660c9d96d28247c5c8529aa2769590732c45c82892a2641ce3)
(br 24
(br 30
(k 7 24 0x2761d22cc42cdd2463446a9171925b9312262ac4ac7492321a4ec6494129a2f46e91714a474cf14e21a276888dd35c2e4688d71563750501f4650f6678bd20a27c5c9071252dc6b8a7166324bf05b8f635c07148cbf2c2534c196d14e35c9b07b414ad92f262324444cb13118aa088991f31656c32d0d2da415370918c90c932c2ba768b85c95621a858e930c35c89907196294e3)
(br 72
(k 8 28 0x1862aa8592b1a25049d8ab1d238c44d171112269186188d21645ca09350c33450512b0cb4c46b888a262b455a321c66e83d8b59861aa9d865a1626e9592f156344748e322e1a21d28e888a269184a9411a229c568d52842dc47d2321638c88a0a21644c8b8d114e27c918d746444cdd6344448986293245c6890728218a9d88b99216e868dd11324a32c598c92fc32ca711135c4748b837a1637453a0a24a45c868918b942c2fcb7125504688d71564147498624a71ad219648c958a113e1365f85f97a2e4568d5162246678868569968c88f9231232fc978d52dc6885ba0e1325588e90b2cc1f48b8a713234429cc326a44455a0a15a5288890b2564752910b3a443495a6219e21a828b335c4948e9c61c66ea8a0c326c8585c96e32c508c916615a748d50c31628690513729c4743288f21a354538d120a41cbf092a3a18a61a821965589b90535c474e311d37551)
(k 7 23 0xbf4449b888a3a4f45c8b0a1a524948e90b94642dc61956324474a50d121a29c5291f1868283e9232162fc658c92cc44d3114f37430c8296d166374d711d24a71a8a6c448c494bf16e3a45c8899ba4646b84395629c324b310b4148b89186ba0a42cc30cb20e71865888a4a4348c8b92924bc444d51d24a448d170b7186558c91112942e461a0a17a2fc658c92cc4ad310ab11944c9d8c535c414839c610b53cdd5158d)))
(br 60
(br 162
(k 8 31 0x15511148c8b94925e4aca084452328644d2510b3a49a88b8cf1968c85f91941c354838e929430c8ba622223a529041cb72e4558a719e82853ccf3744149b89f1ba41c415191666b88e92526e718689132924bc6590d2164ac8b8e9111216a085fa0e4d4345051052226b88ba621d26e8919172163752909196e344344cb0a144c598bf1ae226928a746445c8e8dd38c251110e22349a91d1424f48288f15638c8b8b916632c6492f11111f48d4111f4ac44cc529226e415070ab3a42b492a6224645d290c9196868719ba22e4ac89a3220e43421cb7166374618e942c2b08898621c989371424bc948ad16b45c6290b20e43444ccb1353546486594a3a42dcdd08696e34461a0a10744ca71131965588e92517a2fc658c92cc2c46e90535c494a08d738c3d)
(br 192
(k 8 23 0x8684d9962cc74895a622ac2b432ccf16624a5f8e914e3445889b1728986594a2226b8539ba1a242d0509b9434447490b20a6188b8dd20a71841cb71663a46590d13145ca788c95621a4ec8e8e91ba6782f94e196374d71230b742d0507d11a4745c8c511d45c7490b20a6188b9410fa4dce307c2f4679130d532c959071d2276868c911326e32491a1637421c5c89b2cc33cd71231a245c4789526e57c3893511a264a987b276374538ab1ae8284dca189b444858e920a6185691d1ba7185623e50c4951323a1d2858c514a41c5c891a2e25686889a32216598475114c4136888c335c30cc90a73744ec2dd0b1868286e8b738c3d)
(br 198
(k 8 19 0x2e50b19654c529132464ec648dd14e19e2e44f8c92fc33cd710b41449474891a2e42c8298614a26c6b8bf38c4ec8c8859962ac8391324624a5f8659ae19259891a0a1965391714320a42cc314122e71ac60cf474a7917226226918992763246e8a70b922641c6497e1626b891a0a24a3a448d17216414c312520e7185c8e9196344898ab29e49441cbf11135c434b31232168289d94e45c2dc35d052166186590738d630ab17e24a658cf26250c41ce30ad2942acd70e326444c3255f1569d88c94e21a6e8d10d11c68285f91315691844d1d20a3a4c32441f)
(k 8 23 0x16e62cb68ab29e32c9891310b2cc4c93b192374538888b91a25f8589ae0b942d050988d14447490b20a618a087138c42c678e90b34349d8c90993745385c97e1ba6b891a0a286156889291aa3a48590530c4948e90538c2513b1ae414899193064ac988829195b444ce31d220a2829192b216284678559d245c718d54742fc8398b2aa23c3e8ad2c2314b68b12b25e8859ba2162cc89a1a1588584a8d12049193b2c2524388ab1aa3a4718688712e45649a8991aa2b4a11252222b5290c92c444c8ba622166e88389b2164acb68e326a2f541088a1644c53a1a1e85f8cb132314648a526229c588ab1311d22fc5596e2226b8dd1c630638d0511d2a64dc6a9292b291826c62a4a4147498622235c494e320a30c8594111124a9d8e91135644ed2f082a16948a78991d24948691910534453a5613b2e49b9292b23552311d22e4ec958b34c438cdd09491))))
(br 72
(k 1 0 0x0)
(br 30
(br 162
(k 7 23 0x508d111332c9786794a2644f8c520e2164748696e2465c8689622166a8c91252ac50ca69ba19e2f4e914324645c4c88911e254678d52224346ea0a226538918bd111474b69411554348b8a71412e445ccb1114d4978d52520f682889a6217255886a163a4c311d1422b44a8890ee4dc4785d0ea4d4989131922f45f8cb24a598618aaa264a46e865a32534838b335c4946a94329a35ce3)
(br 168
(k 8 21 0x67a322165b8d711d374918b317e344828a088ea2648c858bd25e60cc31d22265388b91314a718a189aa2648c83a4a232216434b71562fc598679a2252748a70cf2462ccc794d26e4c52508699e2fc589ae4141729d90d26e12c558cb11342c9892f1d2618a091714e294e370c55444d232164ec35d0525629444ce919225e6e8658529ae8c86192320a33c858dd474434929074c44748b8a538db70678d23245296d2b2504948b72762162fd1d11d2cc988749ba196226889ae2265390511f22648c5e92f14e2aa929831963244dd4111d42c7498622671b26226156888d1166354629410cb2e45b9592764743a4dd14e13b4446e9ae2321366590d166344838c91725f90515528648c8b8d120a16a858b91d2618528d738d81)
(k 8 20 0x8e923276222678559d218aac888a5216e868678cb55434465a621666488e9ba29c4ac33d131626b88c91d2468285c89b22635c5e8d51925f84744754144444c65a1a22ec1886a0a21a858bd1d2618828a528635ce311d2464ec678559d25b42dd5910b4a4465311ba1ba32d0d14e0b1444868dd35c4d45885ca468286787d1ae2f46a8c92fc2c28992f19660c5396d1aa2e486917282226859051d26186b8a538dbd0b71a235448cb91372cc6588ea762264ad310b332433cdd14e27650c868899ba6b827cb30b948c558a71ba8284951116e414598a717a2e46497e13544c50d3712948c9796d22e13b4954113b4144a50b1d2618528d738d81)))
(br 168
(k 7 18 0x35c444c32162dc8392b0d720e9785f9aa232658e913738c32c899191c653889917246464a69074941ae889191aa32c959071d223a4650d1234143a46793b19241461a1626e7185394f375b7088a26172919171922dc8c92b1d241c324b311932c48d050cb15a3a483a1622e7185394f3759310525623a918e923221a598d72860bf4449b91944c4649ba6238c30cc90e937581)
(k 8 19 0x2221d2919431964348c8688d7414648869ba22648cbf0b917a23c869661927188c8bd16635c828dd24615648cb714e1132169b923192618919132b64ac839191663246597e19271b7a0c548c4451320a56c7492b1135b444d4319638c44c718cb41c30cc91133743251910d23a2e46e8c342c190cf1921a25f92f1964648b88995629c2ac9196e22232cd7095136314978d717254c8b85c95632c7490b30c3249b9c617226c529051321f48e85c8ab2dc5383e89b2cc444659ae2264ec3150d22e414558a19963a4859861924dce3064324354cb17e414918b70b742c5391711126e23e919172166188290d24a5986493738d6363433c64841d252fc978cb0c94648b86595629c2cc918ab22e2466896e22232cd716b2f64ec9191719232c74905216618648dd38d81)))))))))
(br 177
(br 115
(k 1 0 0x0)
(br 162
(br 60
(k 7 20 0x53ca09071423545f8e325245c8690b10d32432d190ab4146e88c8c90a12dc5f8bd16630c444d71d222e718598c341432c8e90d17e3a47189ba0e2168c8598c3415b71ba1284ac71913216222918e910b46430c55a0a374256acc685048c8d124a658e92462cc868dd10b2468288697e29c32cd722e26e50c8290b30c41c828dd17e50ce30ac464db)
(br 48
(k 7 20 0x11d2dc6891924a3a43a4b321a45c5f8a71ae0ab4443d88e96e3547498610b4649b8bf32c44c8b91d1ba50ce31050b72ac6b8dd1062cc868a717e2764347493d262618838b31ae8c888895a164a4b88a127a4dc6a8e917e6589291d26a354e35d44c4db050d11262565551255048e9352762fc91889a2e4a43a50b10b4646d8658e321a4444399221a42c6da0a374c1)
(k 8 26 0x2dc858bf20e29c948d12322ac898cf1d22266b889919216434a694120e658dd1251362346e9c624645ca1883a562328591319e3a430cd7085a264947490d32c6e89291d38d7510526e324918ab1664d48c8c50b91a25b8e90c51d28e86597e38c6e9822462dc59849a162fc538d712326e264af96d2e24a49e91714e2e4858589a22865b8b317e4c46a9861362ac619d220e42d1914326a5ccb89311114dca09491d22fc9491932c4948e94338c4dc8990d2321966485b9ba2cc42d050cf48c48cbf0cf0bf32c8c9051ae2e4598c534444ca722e0cb4ec7494321a45c8598624a474a19c61587a07a464db)))
(br 109
(k 1 1 0x137)
(br 186
(k 8 17 0x1562dc414bf26253c8593b22e29c6b8435050b948c858ab1d26188693719e42c5b8e91424645594d15a2fccb11323a494e30ab21a2168c8c91ae3748292317e23a246828c92cc32ca70dd45c50c74917216324c30dd38c850b911d3a46b8dd10629c5990d17e25257ca09231d242cc310b1ae8c89b850a1a504858bf2323249d99620e4146e9c630847ce92264c4958a0a762cc3a44ad414748b8598a698a9188e8a9a268c8889ae1566e88e92320e5f850cc324642d051552263748f90538c6d)
(br 192
(br 48
(k 8 20 0x958c326224a8992912f43442d190cf0cf4dcd71414ec434dd11d24a4c4e30e32fc47c958e34142fc7491348c48c869661d24146e9231ae21a495131922265388996621648d190c32fc4dc8990b0b33249d9410c95345f9960fa17e6288d286374e30344c44d5131414ec6b8dd0934748b8a70c930c44495a0a262494e310d2cc30c74a4624632c8997e4285b88ea6e4a47494118a354719172162168c8719922824ad3b0e92325c88997e276828dd0e917e9189190d2ccc1)
(br 72
(k 6 20 0x10723235c688b324644c4c4cf23a3a4868dd1072fc30c324cb20e2cc9191319e4747490d1ba2265f84a22234442cc31ae33c8e8e921a374354bf3043045b9c613630cc51e406819)
(br 21
(k 7 19 0x4dd1323242c8e8e921a2cc6e9050cf48c41c899232fc4448c905166314d111329c8b87492325221a82917216618528d718620e5b90538c2dc494cb166434828dd0e948c4ac67ad617244cbf14e2266b889a2e24621aa18e922e42cc313524a7190a0c1a224ec929963a4918b321a374434bf14e2226b891a0a2268b8a19052166188989b23a234a18dd38c79)
(br 15
(k 7 24 0x2ee44c7493b25642c41d1d2462e435d290c32cc2cca111326e8689197e20e434c915f45c2dcdd13521648d0510b1968c8619111d24346e92320a1865b889a3221a6586589923a30c8ba16428a0931131234e30f4d886591322237491832d192463750b10b4148b86b905216618989c60c344444d231d250c628bf21a3748c855a0a10d32c4d8c31d28588f90520e474e36c479)
(k 8 22 0x2e49190b2dc8b90d22616e4187b0838d10be5b9132223545687b14a498599ae4c49d8a717e26244c8893b1ae6586594320a26c8593d21a618899051ba504aa94d38c22257c5591916e354618e30e314e648898e948c48c869192fc2ac85a0a3742530406832c9d8bd444858b71d23742ad1d23223a5988ca0a1d291849a2e29c23a8997e26e5549195f13b4148b90b30c18a9886196e414e30b70b72cc6590d1ba2468c892a622265f8659ae1aa53874a2e1d248c5f89da0a45c859861252dce321450c6791d1d23145c8d521626e9485ba324ec8b8619922cc2cc67a463742ccbf11d38c1ac434c32162ad053043d)))))
(br 54
(k 6 17 0x17e0f66188892321641c33c5fa264d859a56186988d71ba0f68289890b24c45ca09232d637495a760c3444a68d524655841cb31ae8c8a193112f464a093d2564dca48b31d22fccb0cb24a41ce3)
(k 8 26 0x8599644c5990d1ba4143a5230b35ac32cbf14e11144cd713145c5548f89ea4632c7490b30c3246e9c628232c9b8b31924146e9232762325588997e29c32cd722e20a48c5f8c52166186a90738c20e858b31961a274885a0a4948b86b9052166188392538c42c8f90d27632c6492312544c4451914a53c444d71ba2168288397e19653867a2e26e50c8290b30c41c6a9c6d883e2aa222688e925653c9e861a3a4a4928b321a22e5c8618d14146e86594e19644cd71232fc32c839c6c98c108899e1ba8584d9662ac9288994f1324eccb12b1ba4ed6b0cb2fc538899ae11e8b89b94320a42cc312520e474e30ac7911d22248c859131aa3a46e8bf21a111494868c5232658b59c62460b74acb32164ec5591714e35c21a828ada8642c558e930c4dc7491929e4949d94129a2fccb08296e7186221491)))))))
(br 189
(br 115
(k 1 0 0x0)
(br 162
(br 60
(br 96
(k 7 22 0x11f22643465859a6241c5f85f923494558e90bf1ae28265a321964645fa5220e7183e2822ac8e92f24a26c918c516e4342dcc917e35432d071d215630d050cb2322fd2910738c251111132fc6b8cb1d229c6a8e311941c4dd0d11d3242ad050d723a38c948e920a6185622e6d8dd)
(br 21
(k 6 19 0x143464929071d227c8e8bd16e48c6e85c97e1d21428e89b2cc44c659ae22653891a0a0bf22635c5e8389324751129242c7490530c4c48991d20e718db)
(k 8 31 0x47c7486499648c719130d74348c85397e2324dc918e349442ccf1b61962267191919e3746da2e282444828d7166464629a226a44c719052b24a44d90b1d2618324b30ab32c748e30b348c29cbf23228248c9b91949432c7499e36c4ec558e329a4bc6e8db45c4345b8e9232162598c53444944ed172824149490b1d26186212344c8f92f26a5b49893d17231459959256474a48919d22848b9070bd464648dd12341444c8e9071ae718748dd2329485f88c996868898b71863a4838dd42c6d87a25642c8992320e2fc8284c9864d445d311133a46e867a321d22fc6e8c34a444c8e90738c464db1841a2618cb1924bc629051664ac55897a9242c8388eab24f441535111286988648cb17e33d0d2523a46e82accb16626d1911736c50c9290738c67)))
(br 48
(k 8 28 0x17d2462ac6a8cf2c253c8717a2b6c794d1924bd112164ac988a192f43435cdd0d741c48ca49312869b855a0a28642c8e90524a41c33cd746445cdb11d22636ca190738c44450d2323e4aca48e92824d494917113374445050dd2ac375310b720e4a49890d22e9285fa3210b2d48990d1924645588c95a2fc30d3720e6588e91328641ce309b36dcf1111434dc8690b25e45c748a69c64a46d82b4748ab4445990b48c838718db21641d050cf17e35c6da3222e42c869ba06847ccb26e4749d9232563145b8b329a3a42dd25252354558dd20a22633c618e91ba858839c636cc1)
(br 51
(k 7 25 0x6482fd1f09b1d2918bd26a4a48e94d22e18a648a189b23e50531444558b325e2528592b1ba1ba2dc658b91ae26c4455517e86865a0e2264344f91f26241ca1a6e12b50c9190b41444444d0b14e1f4838b917a2fc4f91d1ae2ac4d9252468c88b9b622e474828db28641ce3)
(br 109
(k 2 2 0x8b919)
(br 30
(k 8 26 0x6885fa464d86896624a3d8d52521ac444ab22e4ec538d7045d131d241c97a22464948d7166658659111262ac74a161662fd050b0a262f44c8d726a5b4589311722768690b25e5048b93d19221a829591254a46a8e930c474898d720e7186785a8c926e6592f1ba2cc3a5231115045053b14e2225f88f9aa11332d171234a43a49595611332c598e942c20e598bf41444c9d937216584b891711732cac92f2824a4988d51d26186191d2262946b94320e71b9e1a232c9491d17a2ac4352517241c32d1913e1725f8a712514e344b30bf1966b82dcb317e82850d2322e4bc8290d12f4c4445592822229a892a522228e90b16e3547498624a474828a51ae2c4a190738c2b)
(k 7 20 0x2162526591919233c4c8d115622674865a1a16642d050cb29c44cd710d27644c4c8d7262354558e930c6e88e9251ba718478979962cc5592b2164146a885a0e3748e86190b2dc48c8f9134ec7488885c96e32c928ad1363748c8bf4343446593d23a3a52910523a374e373c4bc8890b1662e46a8c3125504445a12b2264a48889054a4558e90e947441ce318a374c1))))))
(br 109
(k 2 2 0xa1923)
(br 192
(br 48
(k 6 15 0x21a4d91d2162cc5592520a29c6b8949052aa48ca092f16e3a4c310b4640ad44486a265f857d112324a4ac96d2825344453b32c1f48e94d286374e3)
(br 60
(k 6 18 0x10d0cf44432d311922cc74874a3a262a0886a2e216474869261d2558dd0559962fd1914e1ba4bca08cb35c42c91a0a0558bf274648bd11a2648ea225247490b20a618918dd20a41ce3)
(k 8 34 0x17a35c2f4958d74948e95311e2dc978ab17247c6a8cb1233a48592914f45c509071ba2764dc858dd434314c912321625e61a0a20a374a190738c32c6ba320c544ca897d16e344a0925286524948bd29a22e324c32465649e8e90a7474444d71172ac9790b1554ac598dd14311d44c8f92b1115546ea1a1962fd0711321641ca1a6e24630d0514d24a50c839c61134448291d1ae4ac598ab24642d1919c434a692f20e47c6499526a18c4f91917e494a088396619e498898d61666b8898de222a78a70b74a4b58d515645c9d84448ca2622ea08bf2aa4dc959071666589a90d10d2dc74a1621648c5fa0a16144ca993123a2dc5c8d51554348b8629924bc35d4115542c4bd5913b4a45585a9d2414c313111d44c8390538c3d)))
(br 168
(br 72
(k 7 20 0x8c885a3a4c46b88b9c62329188f90d4ec32c9291d21a41c748e344c3a4dd10b11d48c9b8e30b32162ad0512b262aa89b923494494958e350438cdd11326247468a323389b85997e27c5b8cf1962945c9311262ac7491d105324474e310d3744948f8cb50432d1921444c858e9142434b995b17e2464d871a6e2469587190b1ac434cb0d72ac47c91aaa17e9288e93b504474dd0cb1ae4148e9314646d)
(br 237
(k 8 26 0x13523e2229190b25e3748e86ea8219683885a2e18664891a0a21648d3713123a41ce3064a264745c89b46444c8b92f2563745c8bf16e4a46b9232762ac59889a3a22224c598e942c828859552463248e94120a5ac5b92f1d26188291d20e7187a2261a29192f22e47c958b315642c658e91c62d6344dd0bf41c2cc858ab1ba828aa89ba1a42ca08a09ba2265386e9a22268f90722e15630cc910722e7189190b2b64bc6ea0a158aa89ba1a42ca084d9ba2265386e9a22268f90710b45c2cc6199220e45ce305b9c642c6ea0a1e865a32428918b31d2474538d525e344989291374348394f1c645c4754113b4143589294d2824dccb13121a9588295626e41455955246858978e937441c8297e10b44c8e9314646d)
(br 201
(k 8 21 0x475131962ac718b320e42c7485fa1a1c624c55a0a21a474dd12520e29c6892f22e24c599411564a4858e915f43438c85a0a1d2264dd0f418a888a71c6374858b310b32c444bf13717e86864a0e18638c498dd156828928d71c6354858dd252344748b310b32c5090711143438c498ab2da3750510d2225f8562823749b90b0d7444838bf15f1ba8687190b4143d2142468994f20a35c44d371375b4a08a09292e442c6b8e34744dd310e93746d11324642d19)
(br 231
(k 8 20 0x2cd2326e3245592b20e3a48288991d42c26cdd105262474839c611335c3e8b91368c8659312d6344a088b99e374918a516e4ec2cd1d1111966b90510b22648c648e930c4148e90738c3d0c30bf4348290b1963a4718558e33743245fa0e2465051711d1134446a9291a22cc6592526e42c374e920e2225f8888bf43430c718931ba56c55a0a1588991115638c838b325242c474dd1962be3750d1253a442c718932da37455a0a1e865a32428648cb1c641c5f90d0e34141ae6189620a2dc930bd196598898931722cc6310d2224d88295620a504ac9552463a50b0e937444c8e9314646d)
(k 8 20 0x8985ba1a2849790722e42c564e92323241ad1d11124c6e849a0a0cb444ac91d2523a482925092a4642c749863541946a8658fa2948c86b2e4c11312565588291320e718718d71ba2cc748d124a23e5f86ea0a17e838aa90543427c91a6e1ae44c5c89b464670cb16e30c5f90511348c4153b19220a718919131c642d1d0bf1929884d9ba2564c4ab0d70711f4689254646d123282344748dd10741430d0d1051ba718649960cb30c91a6e0bd23a5351114e344988dd1372222fd0d20e1968b8498c332448d0513d23a7187a1d238c8892517e43453d3726207d38c88992256558978e93746d0d746485)))))
(br 237
(k 1 0 0x0)
(br 198
(br 72
(br 54
(k 5 15 0x9b91d24a4444752319e35c5f885a0a3a444caaa6222e234e30e32ac38cdd0d719e47519)
(k 8 23 0x2cd0d0c34446b85f90226c414b91aa23e6588ea923a49888f885a564c4a4a8223c4749189f26250d3710b1d2558dd10716e718539170fa27c4d92524647468a3224646432cb317229c5f93b2822264ad3111135c6e85b9234144149b8c928644c918ab1d26189290738c31123262474828e320e374948e911317e35d0d0bd23a27d190558ad2468890529238c83883a16196948dd1d225e2fc6ba1a17a4744fa320989193123a41471885a0e374948e90b717e35d0d0bf17a4744fa3222e3749594320a48c858e31d21ae53d071a253442c419195044348ca9221a4447493226e4148c8cf24629c618bf4a42dc749231c6444a091947432c92919315b1113141414888bf25232c7486a8c349427d191192ac718dd3041f0b715633c918e90cb2fc1f4b31a21924dc658cf264444d714e37434485a0a2223a44690530c41ce30c479))
(br 12
(k 7 23 0x4da266192f2b61ec35cab2163545091f1d22cc659070b313730c6ea1a1ba648958c3216828829071ba29ce30d74644ac8b891a2642c67907196111495410cb2ac30ce91554c46e8828dd35c474b69312869b89191320a41ce30d70d744c4da3233850ccb0cb22e89889a4627c5392b19e524948b3216474838919d226e6b885a0a196558559ba20a5f8928b720e354a69c616116133d132822e44d9254646d)
(br 54
(k 8 24 0x136226598ab1962267485b9c61d24686588d45c45cc520e0e9504aa92318a85883a622863a4dd11324642d3711314111144c919864ac67949252474599071233a448ca113735c828678e918a48c65a16374414bf10b2465589191320a41ce304c43492888a3a24a718889553a4c588697e584b6897a922be948aaa9e2aa5c88ea822221c66190b22632d3b0d7362988858e937453c898e326241d3710d1252cc748d515a29c30d3719635c284e31374c435c719562825c88297e1d26e90a0f88291323a494a08919d226e988869722ac2acd70ab374414bf12519641ce30ac35c9791d24a4c519)
(br 51
(k 8 29 0x15648c3d86514e5b49e8bd1922cc8e8b918a4bc48d17256414a490710742c474e90d713671874a522163249ba1a1d26e8749072864a4858dd18923a868a089eae28288386197e2ac7491d17a888508dd0e248cd110b22e374898e33149d0919134446a92b19638c8390b0cb3a442c88a1a1d26e88f8959ae4749d8dd41424613689a22354958cb1c641c858659d2222868689ba12b35c8e93b1ba8283e25648c748e312326e2544d95b44c44cc914741c554c513724641483a161d26e8564288584aa2650c9d8ab1d23742fd230ab414504988d11425986189b38c22e8988ea1650c558e91ba1d291855a0a1d232c5f8bd2cc1f44d90738c0712b2162544992f16e5049d8ab1d23743a5230ab41416e2085138c32c619660f86191319641cd72d45846b8b920a59c9189b20e49519)
(k 7 30 0x44c988d723a2e46a92f14e2dc8f8ab1664ac65832a1a42c509592925048b889992216748e313741c2e468943216235050e937435d1913b0a515a658b713e2ac82844ccb42c47492931136598659ae1965382dc68a2242c7490530c494839c6262444558e324a50444cbf21632c948e913743438cdd232428658e92324145592524627c2e4bf11d24a4c44d9662266b86594e11319635d1129242c7490530c5845052520e718563c8b5)))))
(br 72
(br 54
(k 5 15 0x2dc444c32462ac5992917e4146b8dd10b474474cf1d2226474e30cf20a47519)
(k 8 24 0x14121644c6489914a2e4379371a2222678e915637432d190d529c444d70b32162fd0508ea1648c688d725e45c828ab1d26188390538c44c8b8979922528588fa3a226918d120e33c444d71d21ae3a4ab1ba15642c61a0a20a41ce30cf22e29c68a323388b91f2264147191d18a42c838dd1d220a42c8ea322262fc6ba1a24622648c98a22474629072161c634461a0a216948dd1d20ab33c8591d4642dc5fa1a098a691725e3545e92b1662ac828e323a41c858dd1d220a2fc6ba1a1962f48591d4641565691d1c65047485b88d2868287491142c94852a3224630cbd0e337442c6aa1ad888591326e30c4d87b2822b4919191d23745f8528c91864ec92996232558839c6608869193141f10b226464888559ae11e5f8d51d215642d050bf1963550d11728648c9d8c3136948679ba20e414e309433c6191d16e1965f88b9aa3247488c9074144ac6aa1a24a4645fa52374414e30c479))
(br 222
(k 8 27 0x888c51ae2fc648b326e166919170b318c20e8e96e4ec24688956196948aa8c92463750b0a146441c85a0a113444a19232164147498622e4148e94d1ae2b4839c62563a49292321a2265f8b313741c4ad290dd26e48d0b0a14644ad0511128648c8290b1d261892971125584588ad20e7185610b4348f94324a44c568d520e10d4a4cb11d1ba7484953b22641c8e90b1d25642b53121a8888e9251aa41ce30cb2162f51919c60c898d723a2cc5f93d20a4ac44ce32925b46e86e9d223a4f49aa2e26e5c85bab216e21d071112b2868434c34a44ec899172823745592309b1ae30ce318c2e4748cb1ba858929112926286188999650c95a6223a42c829072628c8da222232568b717a42c558a51d241433c55a3a20a226658bf26226cb30cb35c32ca70c18c913b505112163a4829861134948e90738c79)
(br 51
(k 6 19 0x11312548c9591d1662ac4750b1aa2e444d0d11d09549497a762be4348ea52374374d720e24644cb69072869b8a19231868288e90520e7188590520e49519)
(k 8 25 0x1252b24c45650d20e4acb68b32161868292914a22e414e30d52e4748858d520e494888e9474474919412164146e95927a2267490d16d23aa48869721964ac9da621864ad290bf2465046e871a0a26e558b3216226ac86e9d21d25c859a1a21a2828e89b24aa486190b4a430c5f8ab4c5ab0ac22292897a1a47474865a82254b8865a3e26e6b8ab17e37444ce30d52223750511d1364149b8bf41c434658e31ba8b8988dd4a42dc618bf25241c828b31d268b9e17e32c8590520e49498a32222564529312da4f4478d517216e8e8b89c641c958b315623a7488991f2624f4a496d26c345291293748c88389e9c630d0512b2264448ba1a2322cc558dd1863a50b0c90d6996888b31d24749d848d112ac32d2911121a32d0b0bf1968c88c90b414196899232522e46a889a1a45c5b90b20a3a4c311720a41ce373c3d)))))))))))
(br 213
(br 21
(br 115
(k 1 0 0x0)
(br 109
(k 1 1 0x123)
(br 162
(k 8 21 0x42cc31962945c89b25245c494ab20e3a42fc658a51369b89b9ae1d2434dd123186828619131ae26c839c60cb44c5987b20e5ac8587d17e26d1912322231432cc926e226599311722222e5190ab2765048f9362226b8888b71965f851cbf232838dd0c32468289591d22650c839c618a42c9591916e4ed0d13c48c48cb721644c48cc525e4f4ac96d26a4a448d1726220e4ac8988599633c538d71368c88899224630d0510b37447482907136374e310b19626c5b87b276868f22222ac8691917a2165b8c91ae11335cdd14e48c41c4997e41432c568e9262494b311120a166919432d626c858e930c32c5b8a51ae2c4a190738c3d)
(k 8 27 0x2cca18b91364ac838d122653c378919262463e87b2764c42e4bf11335c8b8a714f2164bcac91728235ccb1971962468996d21a42caf94325e35c4bd051aa3a4c308ba4a414e307491344486886a564ec47c6311331444c8692942c4dcd70d717e8386b90d37442c61a0a226414839c619635c899314643146a92f2be4949d8cb16e52418d3d0c35ac445312521baa18888e91ec9586e91f41437474a1620a494b911f26c216a78d722647d070c926e42c979051ba86853d0b24644d1913c494ac883a3a23a9b8c90c3434949050cb1d252889a6225e6b88390538c44c9b0b71d26e88291320e32cbf12b0cf44c3896d166284689314646d06454c23a8999e23a5f8b314f324434dd11150432d172d62dc44d232761174749d8dd21a8589190b41447c918aa91732c50d6b0c517248d0b11f26c4f5051ae0a67498623a41c6e90538d81))))
(k 1 0 0x0))
(br 21
(br 115
(k 1 0 0x0)
(br 109
(k 1 1 0xb3)
(br 168
(k 8 20 0x32ca19230bf21a4648e8630f635c59a264ec474899170c61eca19552463750b10b2763745595324649905086a3e4dcaa92511d48cc595325e50c858e913b5acc312b2a648ce30cf26e5049d889a164749185997e37432cd720a1254448596b21a414c30cb38c4448e8c32465649493b16643430d051132a650c919071d28589ba6216e6e832c869862cc8388f1725f88e8c31ba498b592b2467189e2264d4928e9222434829191132fc41444d1d2cc38c919112dc4747491120a2b46ea162264ec8690516632ca992f28642c748899c66190a22623a918c920a41c7493110535c44c6590b46435cdd0b920a48cbf11328648ce31b419)
(br 186
(br 12
(k 8 19 0x1130c342c9591f16e5049d864a2e3a43a4dd12b216828445132162e44da321d2918659c626e4ac648b712630ca093b12b4144ed5313b2263a483a16232a18868b73742dd23053a261aa9190d20a41c5c97e1364ac5596b20a7189e16644ca190d0cb2fc8b8c91ba4648292310b23a3745295f2221bc319232dc4444453b12330448cb725e354659432163a4c30dd246494e321430c5291d18a4145b8a11372e44d89795635c415430c51869185b8e937442c5291d1ae48c5ca3223a3549297e2264146e92338c6d)
(br 222
(k 8 20 0x8fa264dca192b1423a46e861a0a25642d190e948c14a4651310d474a99432762e441d051ba48c2cc658d120e5f86591335c9d09aad67189a89798a56c6593b0dd1c64d92b25224641cb712b1868686592346448c8c92950c44c959071d23750b1131c635c6e94325e4944f937186988898b318a53c5b8c920a29c988649863749189a9130c61ac599051725f8618cb35c50c959c64e89e1963a4a1865a26434648dd2324149185991d27618c9196e20a24a8994319642c234e91926186e92324a7190a2f24742850d1ba594a493d0e94a49a886ac22264ecd12da23a44cb6a4a23a4447128621a6283e8d717242d1913b24a5b49491921a26c958b3286988648dd17e35c8292338c6d)
(k 7 20 0xca88c94a4745b8b329262cbb96d08ea82ac9290cb35c44c95a9e24a9d8659254c43246a89b1ae27c3d8dd22e54d0d0ac96648c31a0a05f9669593b19635c6e8ab2a648c9312326a4348589525e45c828889ae22e9889d913324a9898a866189190526a374e3)))
(k 8 21 0x4ad191724ec6e86323a35ca9874a46196a186587b2fc324b30cb22e37491a1617e5390512b15942c8b93b1ba2ac9192619b444a493128241448d6b2161567498624a54c919c60fa2dc8b8dd1562fc828899a226e4c9230d11ba3a4868bf33c4ad310cb22648c4d89f0f6378a70cb35c26c3150b27654c7492f20a5ac919861365ace315f24638cb08b71664acb689a9d214244d2513b2564a45b889abe3146e9361c644c9b8d741c4ed0d13b23a41c898dd42c3548290b2463754318b2464ac858d14644f0d717e4448990d22e17a8c8c912b4ec988dd20a17e918598cb2465b88892313b45c8690519654ca18e906542cc312b2467190a1d21665b8c31924146e8a726a20a5f8ab1ae2226589a913494564c514f50c4948e84da82a486e9374c44ac6590b1a24c519092a2648ce31b419)))))
(br 115
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 168
(br 72
(k 7 18 0x1d246486a264ec8289591321641d1d1171aa9886190535c6e8659c62224348c8cf16e2fca09232763a42fd05111186414d711338c4ec83861a2642c558cf1c68e8749ba1886b9132162dca08c920a48c4ad1d1052465f886885a0a9d8af9192aa9888991d38c3a4dd1b44dc5f8a192330c33cd7276232a08b30c341444ce31171d22fc4d9232dc4648988729e35d0714118654ca19552463a50b0e93744f)
(k 8 21 0x859131ba20c49953113216a193b0b73242e5230b32fc8288b93b28248c858e930c32ce30cf16635c9d95322e1ec648a720a48c4193117e20a23e919132163a4c30ad232324a096d29a35ccb13b2561bc6e90524630c9312325644ce30f43245990b276564828b714a41c5c8e9105474988959ae19642c829234642acdd1052465f86b8c31ba498958cb136718da12344441cb719e32c44ce91134346e8a98b31ae41491a3219233c658b914e35c6b0d70c930c918c625630c9190618644c9197e0bf4746e8c324c48c8b91338c4f))
(br 186
(br 72
(k 6 24 0x1412cc9894329e54c5591124a56c3593b0c633c918832262fc538d712f10b354889252462ac898e930c52444d3126e256ac94f2822569d8d72aa2fccb0b721630c8b8dd2464984d85bad632ce3)
(br 12
(k 8 25 0x50ccb2163a4928a116e33c29c5c8cf464444bf11135c50488a761566e8838ab2168285fa46256718869071965b49a95311a4ec42cc914218c3886198a1866b94310b23a5b85b9ba0b34ac85a0a22250c85a3216e9188883ea46222658b32fc4aca996b2467189e25e4dc7490b25224a59846a3a28432cc914e2526b889a862225b86190b41444c8e9052ac2dc67a4625e3a4dd0930a732c918b92168c8839052fc62c358cb136718da0e94746589b18a5b42dd1912b53c30d5315f4c46b889a8628628e8993149432d3b1132fc6e84ecc32168286189348c4acb592338c61)
(k 8 23 0xaa91d2825cc958b92da22642d1915b53c44d3114135c44cbf2d654c31488a76216a18749ba0d12dc61a0a17e91844ccb38c27642d4124a374918b32862568686789d44c3750505f93a504919051d26189891346427444d1923e8b88291313b30ca193753c44c6194329c008898cf2a630ca185ca1647459874a8219e50892a7637433d050dd2224148391923a5b9230c3246222658b32fcb518b2565ac919c616a2dc4f8c516224c5c8d7166414414c33444f074ab2292899552da4645b9531ae50c4ad4f1134c423247513286b98354e95044953b13b2fc6e88890b4142fc7489348c4acb592338c6113721a44caa94f1414ec6b96d17e37444485a0a1d2918ac911314a18658679ae2e51915f0c944c4d4c32862fd3112b0d71ac6589b38c6d)))
(br 72
(k 8 21 0x8c9964dc6489f11742c4c90515637444cbf0e91bc2ad2314e1966b89289da0a42c9b92315644c74986188928cb2262ac4c8cf10d4ec4ad051ba1d29184f8a61665f86f0cb29c32c899ae21a47442d0529a4d4aa9311ae33c5592517e504918e930c6713716622e6594f1424c4828b71ae21633c5ea32256a08618cb4ec41c8297e3744ed2311d18635c5f9231ba18c93088a32534979291ae4144689f2a648c6e9563688c94322642c648659864ec2dd4110554c6e85ba461ae33c6e92318c48c898b318a418898c326e27c9197e20e232858ab12530ca19231ba4989e25626ce3)
(br 12
(k 8 35 0x18a2ac5c8b31ba4c44c8958cb1363a4b7113166688659ae4143788294e48c26cbf065a2642c504e9246618618c4ad6718929232e223c4c91d29e5644993d316524a095329a38c57d3b2d6584b68d525e2cc4d4e909b41c33d0d25241495888905246374b713120a445430cb16e21a618e92463750b0b72564149190b4644f11f1d223a3a4b31262ac6e8d71962764d8859114344d46b8b92da9289298a2b642d43086a6e29ea0a922824dd3116b2563544d9c616632c9190b4646d)
(k 8 29 0x1968b94f14e3449288990b14229c83925464829230cb2fc3a4a1874a1645c9190530c33c648c516e3446e90510d42c4c9230de29c26cbf0b924a2dc4c8d530c30c959554c432c899ae4e8558bf1ae54c8b8aa8d71662e4a08e922e48cc311933c30c9313d24a46498917172294749965a86a8cb20e718658c32c2524a08d525e4a444ce92764345c96d20e3746b8b32a638c8292b0e32463a46e96e0c34746e92322e44d0b1051ba48c85a8613626a50d1123a45c748c509b41c4148893b2da5249796e1d24450b0e94a442cdd06b99653c89a1a3c86192f1964ec958dd16641430d0b0659865b861a4619618c9a8d114e2fc9188d166498929d22565ace32d4226959232168c89e23e4ac598c32464ec558cb29e35c3a5130e94d444d6d107226282b6a4a2926288890b226a18959372da50d3112b16632c85a322563149a89b38c6d))))))))))))
(br 168
(br 57
(br 115
(k 1 0 0x0)
(br 110
(k 3 6 0x8593519e474828e9)
(br 140
(k 7 29 0xb0885a4a5dc679ae294ad86f2f48f9051922dc628a71a241c8b8a292b22e4945386d32c33c42ccb1654ac4acab166a7865a7a2568e8629071662ac74a4624a41cbf0cf26e42c378ab0cf35c2b4cb0ab54c21cb318a284234d10cb1a2528b594e14e32c9b9924f432c9ea2e8986591724a5049189f26e5b49e9131664bc6b91f16b474838bf2e45948b91d4c425635d0b434514db)
(k 8 37 0x1dccf17a5f8b718642c29e44d0b17208a294518b92fa5242f98668c30c8b12527cb18a71a2252a1868a761965f8569d231463caf8bf2268fa6e23ea985590d2cc444a0a5e2da24a6ba564f44eca1a622265046792f2168e90711d284504aa9aa26e30ce30b90c3314be9632521869d82e492997316bc93b47422d1315622659885a5615a718899324d49e93119e226688839d291830d2336c48c719132163a46da2e2461171022245895314e3053b1c658c38d2316653c9b83e8d5112284588e32da3889191a8f8bd0e34742469e8e311a2f5350c322e2f49a8cf2b658c8ea5e4a48881aa658b313e1dd1f19e56483a1a26e858869111c66b8ab08f36d051110e31aa8e9491564bc4acb71964c44ac8ea2e23a508bd2164a4c9))))
(br 81
(br 51
(k 7 20 0x21a8589d97e44c16a5f8e910e294cf0dd1bc464949a241c4344ed2345c538ab0dd2a62ac8f9352764748894d2824dc9790735c48d05092a22474445231aa3a49790522e42cc312926e45c6494120e22e8f92525621a62814a568b247c3b89b17229c4090527a4351911714a688b332c5ac8891723a374e312b2462ac8c88f1326d8e7)
(br 66
(k 8 23 0x4dc2c4cf1ae4148e8c50b920e2f4678d5156314b726214a648678bd1aa29c6b8d113e324bf088a4a1aa868a71114746884b1965045592f22e1961ec5592341432cc910d42c749862163a4dd0a722e718598d71963242648899e19e689050cf42c222528de1962e5170b91aa4342950b1ba2acb70bf21a2ac659051111c45b88f93617e4f90b30c45ce310d0ab44c3b86aa464ac5990b0d532c68891a2e41c7485e94f22632c6b8a746430c85a0a38c32c529921d26eb022862d67192310e35c1ecc30b712c434978ab28638d3b1134ac1acb31071c644ccb0dd18620a65a162461dc5993b26d630cb1ae1965c8b317a3144c4858c5156434b71c632429c29d1120e324828d72fc224628b90962fc558cb0cb1c44f8b71363a48598628253c749ba0c85639c0acdb)
(k 8 34 0x918771724c4a998a16744d1d11e2b46a92f0f61ac21ccb11333c4f889a5634448ce916641c3a4658cf2822dd0b11d10b354a10c519630d171133241728591311333c6893119245c538cb46432cab13b21a6b82acc323a2848c90716629c50c7b2168285693138c30c5293136c4348e9ba2262265f88c96e284438b125e24a6a9410b7314838c91663a44c8838e92943a4d10749724351709b29c55825256a3219e8893524a29c26cbf18a1dc434b90a52ac464c91666588391d414294db1372464a448c4087d2525f89f2a657c54ccf10d344a093527a4bc48d1714e21a4a43195341418c8b9aa2269885e97222e43489a3a09796a4dccb42c48cdb081324748299566188982e94a718829250a54444648fa1a3141c4899621ac4f88f17224a55882a3a41c2fce313b26c33d2b1666b82fd431d238c829ba1e8e7)))
(br 69
(br 115
(k 1 0 0x0)
(br 54
(br 87
(k 8 27 0xb90bd35c9893b23a2ac9b865a26126598d108899664885a0a37441d230cb2fc6d8928951374346d9050ae4a4858b323a2fc6a8e9156618888cb2563744d94d23a7183884353b226658ad17e41c4993116626c6792b2163a444c85a321866d85f90b29a444ac90d2824bc9b8db23c29d1d1372324348291d21617a5989790b16e478618b31d2948619b6ba8828b319e6b8479562464aca69c6107204658d51622fcb90e9374191050cb4dc2b50b0c548c5f9072564c4748619b61962fd13123256534e30d72ac42c749723241ae858c92fa47c9e90722e414868b925e48c988db4642dc6b91318638d1d0e937425)
(k 8 31 0x8fa1a49430d1113715a4bc528a12828595322e4ac7490709490d4dcb90e948c6d891a621ae8e86a9c624a3a46590d1c68986b91324a2b4598b911342c5b95617a35491865a262b4719072fc4745093132444c9a89ba464ec5c8d11424c4869071b6628949371255b45c8e90d4a524ad0d20e4f452885a6a4c46d86ba0a2564c52f1252223549789f1b62dc6790548d550e93742dc35c4988925e47c9b8a711144c918e92f4468a789314e47c449135b44a8ad27a1c4838c522e32c508d11922fc828a18cb33c4750d1b64c519))
(br 51
(br 90
(k 8 33 0x286858cb22e4ec42d1d0cb41432cb922648c1566b9660994bc4dccb117314898e913e61830d131665f84689b38c4ac2b50b2623449191f1ba21683814d1120e898ac9d223a7185e891a260228589325e45c8388891d464568954944ec8f86ba16374958ab1663a442d1924624642c8c8dd23e8e8888e923a41c56a2619644c59a6223a7180e0c342c47d3b25637474885a3248c4ec858b723e3751d10d15a374b691d17e898e30cb1c62cd310959f0ca8ad11e4bd0b16227c5589312a2cc648a11aa29c5b8bf08732c6291f246344749071724c42e47490b45c474dd13723a32c8b91919241c748dd15a8984689b38d810d711d30c5f88898a3448285720e47c44ce90a512530c6b9964c41949b08990b35c598bf23c3a4d50e92e444c988b725633d0d11f22642c91a2e23a6e86a9c6a28db)
(br 66
(k 8 20 0x16644c5050b2462e47490512b22641c6a90d2168e85b8d723a528898d732c64842d1321a50c91a321662dc5f88322633d4f11d23241d310e93744149b92338c2e4ac8619ae226948cf10b474475050ab534474e319523a16e8f90b1564bc4f86f19e9187490523a5286585f98642c55a7619253c9795524a345310b737430c434d72262dc44cbf1924748288e9c618644c748e348c32c858ab4ec4449e8b723a5285b9ba19227c35cbd1722dd1911329e4bcaa9251a23753101d9f13b05b9862b50b19647c918e920e4c45c8618cb1d28b85991917e3244d8b944c3a4dd0cb18a71b021ae44c35d0b0cf4346891f1aa45c838e90c341445c828c515a35c8399632444c42cd721a2fc5c89f2468c86791724641d310c918a718749ba0c8db)
(k 8 25 0x1414948b90d2ee41c8f89b0c348cc58bf1171c698861aaa26e156618bf44c1f48294224a41c869721c6648898ab26236c5c8bd46448c898d520e42c678e34744ac7189b21a42c8985b97e41d4f10b1d26e8898588a530c36d3b0c32fc44c528fa16e55892a8225e8287497a1862fc8291f35c4c48294220e434b90a532435c8988720a36c35d0b46433c6b8bf21638d1d0e93759f0bd2462169d862a3a294828d128222242c7491322e4bc5598614a5085291332445c8697217e44c6594f1724146da3215a30c6593122647c719071726b8749bac086b92b0b342c74865a261967189ba1a16e27c6797e14a6d88891323a434828db1c642c6a8e930c3a4dd5142e444ce921a38c42d1d1a21c653871a0a27c3a4cf0c516632c868b935c2dc4f8cf2fc4c4db1112462f45b8b114a3445c8d519645c718979d2324c30e937419)))
(br 12
(k 8 26 0x1963a48694f035cbd4946a90519285917050882a1a8fa7610b4955912f4d42849d93525e45d1d26222e718619b637438c839311724948b883a163a52305b8cb10a5ecc594d28235482a863245f91d27647c5893122e48c514e911f3446ea5219615e6d90b1d22c47191d0cb33c18a9b8cb20a434d71232fc224c90af17e2ac6a8b119238c748a530d111170b917a4ecac9350e22846a93742c678b11a228a7490d10b374648bf1c69581864f48ea4645c65a4a17e26e48cbd19232c588e344442d0d0929ae26c598cb23c838919d237513)
(br 109
(k 3 6 0x6292318638c86931)
(br 39
(br 90
(k 8 23 0x6317237435cab0ee20c9889313647c898c92462165990514e2fc2e46b8c51663248391332c444869052160fc2e8ab1724c45b8d51d26188e89b0c67189291125e4146489f1262cc569072463145b8e917229c5f845d0d20a314838b319244ccb07d1367189490d18a2ac988b91aa38c5b8e930d810bf09530c5b8e91a233c26e868b32fa324a693505a17444d190b72b44d99622642c6311113748c5690731444cdd0c538c33c8586a98638c7491a5788c8749134448e90527635c5348e9052626192b0cf20a868464cb14e43482a2e2223a4979071aa3245b92342c434dd0cb38d45)
(br 66
(k 7 18 0x1ae1725350b27630c91841d2b2464ed1d2621964648ea1a1862ac91a2618a32cc9032a4644c5692b192354478b92fc3a4dd1071aa4446e9c628630c688e918a186718c91ba2624ac558599865b89197e19230c9e93121a42c6e8d1172284598990bd186929071d2898598bf23235c6490515a1929d85d32d81)
(k 8 19 0x12b26e1868291713644c7481ed0b1d227a658cf46444c6ba0e22698833ccb20a30d0d0cb19e508899921ae2dc569071aa23c5c97e1d26e8838d51967186e8cf0d52fc688b719245c988c527613238c6a8b71a23a4c31431aa374748c317e5c85589915a41c74a261aa33c5b8c918635c82996c086b88fa7630c5f88c93744c464898e94ac464c9083a269189a9c620e43471a6222642c749720b942c618b319e38d1d0e9374af065a3e42c838e9065a222b462a6e222468a127a1868693122e32420e858859ae32c224b326217a6785b8e2344508c94644449792924a4f486aaa1062cc35d0b186828749ba0cb444838dd38d45)))
(br 21
(br 90
(k 8 28 0x11121a41c5885f13e47c918ad26245c4d9131d2314648d510b33c828b914e1724ec828d732c44cbf11713b4348986aa4654c4bcb316e1ae8586b9562e44bce930c26c5890523a71824a444bd35c5b88ea764144d9231d222626d0d0b32fc4444451f23a2dc9192f22e41435d0b1d26189490d2325c88e9ba25650c919c6c088984451332c538e91ba56c5c91d089986599050899964345f8a71723753b0d518c144409262ac4accf10535c226748d719e20458a161aa41ce3113344af0c324a2267488f19e5b49e8b919241c6a92f26a4c482888a764ac4ac61a1a11330d1d0e9186558659132468b8978c31d2434838ad16e284408b142c474dd0cb38d45)
(br 66
(k 7 32 0x2264443888113e2846293b246564948d122e29c8f89b162324838cb19e3549890d1d21ae8285b9ba20a42c678dd4742b4658d52fc2ac8289da1a3a45c874a1644c44d550e9294555310cb45c6498614a2ac6b89b1ba7182f51913b2869b8b720e2846a88c99633c688e90cf43432d0511311330c6791d48c15a899071964146488f28615a918d51725f8a683e992414e30b737581)
(k 8 29 0x15a20e5b9131663a4628c91132766588ca1a2264d8749ba24a2cd3110522232c6797e26e32c5b95317235474886a6245c35cab1926188287d14a3748e89b38c48c9893b1d22168e91113644c2f46a8679965f8899c62328284c9250b332c6a8a516e42c748ab30c0a25e94d26232c6790d1a2284828e320e6b8749bac088685053b4443d9732d62b49191711e4ac5c9071261965b95b10d2cc7485ca321868e8679362ac32cd711119e1725b8c31d28585f92310e23c8b89b99627a648ad20e3a5130c31965345392b38c3a4dd2bc19617e89a2219683883a164d4558a18d520e44c658c526a3444da6e1564745b99126a4aca48d119e42c6a91a2849e93122e2266489ba1a17241c6b8cf22e2fc2b4cb27a435190cb0d130c8590d156828749ba20e4444d8dd38d45)))
(k 1 0 0x0))))))))
(br 177
(br 54
(k 7 27 0x2224dd1f252504ac893166494479071d22e4a78dd2324c44ecb389f1262cc839192a68686190545c48d1d25623248cab1ce2222b44dcd711e3445389916654c7490719245c658e744c50435d1920e45c51d1326a3a48695929a48c8e93b1924146e8e742c44c8388fa224148e8dd38c4dc9592323241cdb)
(br 66
(k 7 20 0x22220e658dd19246432d050ab27c494b30cf48c48c9d96e16e2ad1d0d729c0cb495131aa29cbf11945c4349b886a2245c858ab1d26189e88ba0a374e313121a21a6b89310b4645b8c91ba4143a52314e20a59859a3a0fa1042f86b2b626c24ccb13e4ec6b97e45c32c12d6b13654c8b90b1564c4749862264448b91d1ba7185639c0acdb)
(br 30
(br 96
(k 6 17 0x12522638c8e8c920e2cc7484453743444c7197e1566e8e708ba1a828324bf1ae39d1904da32374678c315a3a473a1623230cdb12523247c9794d0ab54c6190521a25638c4d98f26e9d8829664c46d885972314cb)
(br 201
(k 7 31 0x44450d0b19d4ac978b92ca4f462849a1a354a98e923e41ca68c91114648b8a796e4ec6e885865a76828929661728e88ca4621a554979371663a48b92330c41c6ba6218632c568619aa5f8534cb0cb41c6a91138c7389592320e434db)
(br 21
(k 8 33 0x8593714a56c5091723e26c628a9a2648c5c8a71924645b8619a2354958b30b3186748648d741c30d3110d3742cc61a3a20e2b46a97e31e24a3b8c927a4648694d27654c828c31666583d92b2d62ac8e9c623245ca78e336c44c8f91710d4dc9d8c90cf4149188997e22e718b316e36c4ec6790b1d21f4918db22e38cc311129a36c868bf27a504838d726c4f4b6a3224a4acb089b25247c9a93d10b41c598db53c464959172463a4948e329423457d0d22e36c8ca6221a4a4748a527a5048c97218638c898cf2168e8749bad289a91319e50ca695528254c4d4a0a164bc598839d23245049da3a36c4ac64a2e22641c6d9111d2918688b71c641c32cd726a47485a0a17e22ea78d721a4c46da321d26eb322264dc9789f1d263c598e325654c9d8a114129a5f49d95f2524bd0b12b32438d1d12b45c494618b31564dc9491148c48cdb13710b434918e31b6828648bf11d2dc6b90d1b68c8749bac08e7)
(k 7 24 0x554859230cf2ac5b8b320a2224ec9894d27a4d46491d2be414598ab2a648c6890b30c2dcdd0859864a4e908ea1641474a322320ee8593b03b47c9786aa564c41dc6a94127a534af9194945999639c45c8891d17e374829c620e17a528a71ce464db))))
(k 8 24 0x61a2244c858ab1c632450462a3a23a5f8889d22228689d8e31b642d050bd16632c558a71a236d191131ae464598e914a41442cc32564c430c85a1a16e54c9592f4ec2fd1d12b262718529b622638d1761c41c6589da461c6898db12345c354a121632438c62a3a1c65f89da1a24645c8e90d22242d0502b4b92dc5f90d20a35c6da32db82b444d232fa889311c63249e90b1a24a45c8e91421c633d1d0e32fc30d0d0e315636c479112168286591d17735c9890d22e36d1967c44c30d111d22849d89da1a2ac35488a0a20a718829b61d244c71a2e246858898989c6444c90c529a564719351425f42e93d2762348ea820c95548291d17a2fc5c8d71b6435196c4494a08649c6474918b916634444cd711d2fc74888a1a36c354718db11e44485a0a216252658bf24a2f4868d71b68cb2639c3a4dd))))
(br 201
(br 189
(br 66
(br 115
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 30
(k 8 19 0x1ba414a99ae2dc9892317e50c658e322e09b2fc6b8b31c64dd130ab1969d8929112464148e9411d2226718c930c2768290d23a4448388324a2cc5595b53c4a442d252464ec988a50ab474839171d21862cd051113244746196e3744745f8c946435c8c91d2623746192623a414838dd2221ace306435c5290723e45c7191317e32482892a4620a9d8535252e44344ace31ae33c5588f4743a43a4c32823245e94d23a2dd290bf192988a08d13744745f8c94659f)
(br 51
(k 8 21 0x4ecab1663244f8cf17e19e91859a622dc6e865a0a19e2e45b9234744948991121a4145b8d51923a4c30911354448394329a26c4f88f1ba718618619ae3548e8b713e33c5f88fa0a20a4ad5913738c44c71a6221a44d3b0d13742fc8893b23a4bc8294d21646483a46cf8658479562cc6489f19e2fc6e867a4621a5b865a0a1ae42c5b923474444444bf1374348591d192414749862562468b89f11e374e30d716630c5b8bf2ee4744988ea0a1ae558828e956447c89a762269888e93738c344dd1432165c4978ab1d241c8ca46cf80e1254dcc590729e26a8291923a4c4898bf0c335427d430bf33c3a4dd11920e374c90c32165b85c8bf16e2ad2312326e27c558d71ba718561261ae558474ab30c5f8d522e17e6786199222e8289a9252522b4868cf1922fccb10b1865b8618ab1d29188392b24627c478dd38c19)
(k 7 22 0x14d38c2dd1d1131a26189ba4a23a9786293e33c748719ba2163750d10523a53430d2522211e5588ea5e27c678dd1113a4354858dd43419085a0a444929ae20a5f835d251c645c9791f16e41c538d1252192658cf14224a5f8e90bf19e868a78d137438c9190b14a41c6ea0a22626e928e91923742dc44cc91ba7186b8c932c494a11112fc30c6ea1a2162165989315638c6ea0a0c8560d72a685859a26344828a722e53c6493117e48d19)))))
(br 54
(k 7 20 0x27644c8592b24a3745f92f1134a49184bd3717e3249d92922e48c8295330c4dca091f20a598618dd3a44dc858932a64bc9192921a2e5190c329e5dc9193b20a23c5b953252374ab117232988a08959ae3751d1ce20e4d48291d1ba534e312f24641cdb)
(br 51
(k 8 23 0x17725e4ec828dd23e2cc838e30e345c38d2318b4646d8528ad32a5b4ac8e3172375131071ba22e868db2329888c90524627c718dd474554a18e32564dc558b320e56d4f13b2164ac91865a7a41c7491914e1c6898b921a1ae47489a4a4c44ec628e921a41471a2e1d2414599a222638c9590d23a4946a95b20ea78db12329e21a9b8db1c627c678e92262765f891a62252649860c89b91313742c508c91562fc6e88fa0a38c565350c348c2ad190dd20a9d86b840a2630ca692b26a2dc748dd29441c868dd2325c8b09b62261c64d8ab25e4a48c8db24a98889895a1641c718d52463751d67c50442d25226264918b719e4142dd1d11d38c4653112519e3a4869051c68b820d131362ccd1113276434ad8dd20a41d4f1b629e24a6b8e326244c748db22e32467986488e7)
(br 30
(br 207
(k 6 17 0x5652528647cbb8b592b4ec918dd1d246430c68d3719e4eca48dd27a35c5996d44c4ac4acb31564651d09b196494a18932562ac8388716656d4f0659aa9888291320e4446586b29e21ce31ce2464c4db)
(k 8 20 0xd74944ad3b1ba47c414b316d4648391724627614a6586b19246448c4a54326e4d8949ba26a9e8d716689826d131ba41c828d72b62cd4f1131924146e8d52468e89491d232988e714d2862266588ea5621c54cab38c45c8c9b622623e8891d2164bc958e911d41c26d0d0d7464988658b31262ac738e329c2e45ba4626244c8e8899ae39d251b618a44c5c92f19e3a46d8e745c32c748e720a48cd104449b14c44ccb23a2dc3d92f11321a85886aa623a598868d51c61f8859052ac4bd171131ae3a4cf1312164f8869b6618321174ac4650b12530c4d8ab2a63a44ed1f15941c6d86da46246718aa93527a4ec42d1926e5644f49b17e48c5c8b31c6898868e31b6988869ba12b38c5c9191ae53ca091724a35467a3a39caf))
(k 6 16 0x26e464a789ba765645f8c9117414718db11f24a918868e31b69886789b1863a47190d44c4347192515646467a3a39c3a4dd)))))
(br 207
(k 1 0 0x0)
(br 21
(br 115
(k 1 0 0x0)
(br 87
(k 8 25 0x35c898bba3253c8e8931664c464864986186829230e92465b882a7614e30ce309b26e2cd0d0d137433c659371062f458893142414598c511330c18a888d520e649230cb38c464829552465b85b8c31c635d310d13742510d0cf32c8286295624c5988e98623a959230ab38c988718e9172524b70b32840fa65992374c10659862f468865a163a4719051131c6a7861a1a2169b88e99e19618686a761c66e86597221a2ac598bd35cb50cf1865349d8c90b741449865a1617a5991d11e2e43a4ab0679962acd71131669b856a463744ac899c61885acc31c623c6597e23248cdb0d513b30c719071420d14ed050cb56c648dd16b48c3d89d8cb2fc1ec618e920a48ccf0e31ac4ac619261c644c6190d20a48c9d88e07b30d430719962e4558e91ba5b865913262474b59231268c8959661560d6658b31862c49a9771d2858a68839961dc918b326c4649189b36c3d)
(br 12
(k 8 31 0x47414c379ae264648dd20a2162286e96e48c4153b17e4c432c828b3344126658c917e538659c619638c8295b26e4ec8388753c32c5291319e8b8db0b913744c6890d20a3a47186ba763246d9862a65349e93523e41c8b95f1964dc869590d7474a78b71c61c644cbf10b28438cc908ea1682867a4617235ca78be23a2e4688d74c4196898cf23a4146b94f21c45c8291d13e24d3b1111962e41ed1715611a98865a163a44750d25e618619b621638c559ba2786793723e2849a90d13253c6a93b13e2cc5894118a4c46491d1ba41442c42cdd192414b72460fa26c6b9c60d532c7194e12632c7197e2766d891891a4a414978710f619638cd513621a888e91b6618da1aa4dc2f5191d24348893b2623246e82cd0b2dc32d050e948c24c5997e23a44c888cb0a7434bf9592ca2ce3d93112345c48d531923a4c31072224146e9c636c85)
(k 8 27 0x598898e9564b592b2b650ca9861a764bc2d4a092f35c6e8caa0a38c5657717325e4ad6d12f41c35c7192b0d656c918c51361ae659131664d483a3e24a35c9da9e1c624689a2e0d12da898b329e5dc5f88121a3245b9174642ee4dc5f92320a6188296624c4789f09b3546494f16e2526e84da3238c7d0d711925e558919c630cac94d0ab3a45b93b1ba528619b627a22e7190d1ae4ec6e8db4c449489865a3241c4c50d22e2dca793b1ba2fcb912308f44c8391720a20e23d0b113282678959c63751d))))
(br 87
(k 8 26 0x1314ac4651325e26e9d8931922cc7490511936c5c86da4617230c749561668e85b8cb38c30c6890720a5f8749ba18a15a8588699623c9588f9923a483874972166aa8dd0cf4643a46e90526e55895a9e16630d311670cb4ac4d8ab16645c9d9311293249e91d17e3751307b12641d2311325648ce312322e6d87a1131c498919276284648bf08f4742fc8d119276474cf09b4dc6e830d1f41456c8585fa764ac979311baa19230e91865586a8cf18c48c6598a10b32c4c84695627c9788f1662f4389ae20e32c858d118648cb70c32466d88e92b2267189e2a626e465131721966b86310b24c50c9b90b30c6489d8c34148e88688598635c5c8c511e598dd0d520a5f83da462da2f49d91d17223c2290529a4bc6a89d9862dca98931ba5589592338c30cdb0cb11338ca19232763746da62368e7)
(br 72
(k 8 30 0x1965dc5b96b11e354529170934ec558e31d236c95861a4641c5086da6223e4ec6897e13b4a4b912b17242d551313242f45ca3213630c599291c63a486a2618a1ec2647d0de45c9292f17235467a3a39c3a4dd10b0d74946d92311e38c7493112341c494b913743448c658e31725f8a793146432c2ad1120e234598e926e4f47190d44c4ec2dd410b730c8b89925e35467a3a1d26e8e713c4442b459a16414529231b63a4718c923e41c435310e32628b8869722628c8958e353c42c918c917e38c86a2616644c7190721633d1d0e9374738ce2aa4642b4a68cb4949e93521a3549d93128241c8b8b714225264885a0a1728e8898cb2fc42cdd0c327691833d132822cc6193b24627c8e9051ba5586590522226ce31ce12345c8891936c6d)
(k 8 26 0x5c8cf0d72f45884996e24ac78629062263185c8cf21a415170b748c4f83e94138c324b308296618c918349563a4718dd264738718cb2fc264db0cb22639c718db29c33c598e91ce688494990d74bc6a4cb14a2e432cd511f2dc988e31b63a47398612f35c8e94f2b257c9a93b11328498889a6e1ae6e8831921965f88e8649962fc6b966196829230bf23a3749315321a12a948d51722ac988899923a4c30a722e30c4d9c61366d8e713c3748988e9722f4378d70dd1263a4cf0e326c2f49b93118a48d250d71724c4b31ce22638cbf11736c32c718db11744c7394e1d22cc739052466886a93717a2e49291718a4c45f92315644c538c928221a315110cb38c6d8e91ce618da10b2f4678d118a2dc869311134ec3a4dd0cb32435d0510b48c26c5997e1ae21c6e8c912a718db12f24a48c6890d1622dc7184c9aa4c45c8cb14a3247498639c67))))))
(br 54
(k 7 31 0x4a5232a647cb693729a2dca38d52821aaa78d72624ac8e92f0b341c4751719237433c6b88e9664348b93146448c30d1d4ec1ba678d641473889925276434ad94d1ae30c1266ba5e2325c907262658889232ac22eb294d2b226e889551254d48292912b43435d1d16d5042cc4bcc311e54c919592ac4dca0a76292748dd1ce8588f898a3a45ca093d17e4d46e84aa0a23a959c62462468b8b323241cdb)
(br 51
(k 7 19 0x8890b1561566b9131aa2224345599e41c47d171924dc4dd0514e0f65f8a1889a463547492f2764c48e8c920a45cc30a1a8242c47d052aa41c57c5fa2622264844492876414419434dc234528b527a4944d8b920a8c8aa850c3299e4348f93d24a8c93716e354ad08f19e50c9589b1aa41c828ee20a57c8f966658e711922e6d88e91116e45c988608c323e2fd23256374e3)
(br 66
(k 8 20 0x9b84c9ba156678b12464146a8c51921662acb70b3226a78a70a724a5f82fa2e21a4647490532c4dc88885a464148b91d08d2ac648e930c7388e9112262b4528d71ba718869191d24445593b10747453c9b9c62168285c89d9564346789b1c66b88983da1a4148e88ba82324718e930c4148691d37435c6593719e314648b70b32fc534dd1111ba4d865a0a1a22fc74a461923748b8a738c216869051c64c48e94122e27c648e930dcf0dd1a221a598d726e24a8c86ba0a1ae538598a71725f91714326244c4c8c90762949d8d720a658899250cf4348595320a45c45d411923a4c313d14f4dc8294923a23c6e9c6ed85992315644c74889a3221a8286b94e24a29c5c97e45c4944f5191d2414cb137113494978d7262474558c91d2618a68a6992374829c6c08e70ac48cdb)
(br 30
(br 96
(k 7 24 0x868b32562ac7391111f22e464a792b262494839962468e89198a26e48c63094a22294b68bd1924ac9196b2c245ca493127a4648e9071d249473a2620a1669b91922623c5e8a11aa1966492320e2dc558e91ba39d0b1350e245c8e9c625e45cdb)
(br 21
(k 7 21 0xbd2262dc6e8d122e3146a8868d71ba42c5599e1669b85599220e4945997e4141dc8989ea5641c42d17166434988d727654c44cc91371668289b89325ea199615f26e8988d29a434aa93d10d4745c8d120a21a4ecd511354c494b70b53a49898639c48c8b90736c48c4c88f9aa41c478b71b632c958388b745ce3)
(k 8 25 0x345251d2374839191664347388b91f2b64948c81da861dc4652b16626c8399622235483925246318528b112630c928e90b91c430c67a1a1868b93d16647432cc91ba41c73a26196444558b30cf4344ac7d25e1968b8930cb354ac93b20a19e8e8630b92dc32cc91ba39c4dc9288296e4bc748c930c41d2342c48c5351d22e5049e9351ba292829c629e4448c9b626e2226794d25e2cca09071923548b86b8888f62cc8b8b91a23a44c8c930c41c5996e166359051ce19e0ee8885b8cf2861d92f28245c2b4868b914e53c9293d464464c91170ee829071666588e8e71ba4145995626e4bc4dd2505a9962e51920a5348e87488cafaa092319203930cbd0e910535cab08f19e318e712b282324828b31ce48cb70993750b11326e47c9a92b2623748e83da0e7189191714e41c8c8b336dcf)))
(k 8 26 0x10b0bd30c6a93d0d741c30d1d19e264508ab2622466d8a711f45c6488e91129a26c589c63441969291d4a4444e90bf18636d0d0c31c636c888d741435c2f4cf1562e48393121a4146d91d46424c6188897e24a658a119e2ac988889b629c47d170cb3244448b91d38c44c65a52166748898db1628688390d34435c618e31b682885865a2e29c8290724a36c7493121a4751973c73862874a2214f4dd0d256554a492526221a494345054f44dc7190d13736c5595a23e44cbd09ea7656498ada21a414a111124a8e83151111d38cc911114d494829ae24a5b49e8bd18a2348ea8239c4949493720a17a9e93123a435196c43a4dd))))))))))
(br 81
(br 57
(k 8 32 0x4446793526e1dc59d1310e2261dc9b16211d27d3b1424bc5380d117d114ec1ecbf30c30cd51722a67498b1562321acd725623a4650d0c332444c474e937426d070d11352fc3448b8c328253cb71561d4478a11ae37467a0a12f30c9b92b26a26e2268c92b21a468770c3314444d524a26c8399612b2e4838d719659844ccb256354648991061dc628b117a4744346591730c4d9070b922e434618272a633cb711d28433ce90cb22e4788e9ba18c20c9f0b924a59a160ee4dc5b89f1ba45ce31ce22e4646290d13630cdb)
(br 51
(k 7 30 0x8d03298a57c948572922e49a9862225692b27a2228e862a2e47c5e8d520e2cc7482e4d11663a4b711d3244bcdd14323e23e6b91d18637483a0a0de4744d8bf16e23c6e9c6097a224ecc320a1ac4f8b711132c679171ba4ac59a1a26e414db1ce11d16e5f8e914e3145989b14a2e45584d51335c2343a92532c24a8992b2465690d1ce36d190899222c4a08a51862f4af9370c61dc8e85f25e3a44bcb713e196598869ba1968292320e39d0b)
(br 60
(k 7 30 0xad13623c528b927a234838d726a4bc558929962cc958d50bd8c348c2fd1326a2351d11324a9488998a28416e9291d45c444c914316e23e838d7222828749ba26a4448e90720a374e30cf2861925f84689b32d0d088a6e6d8e70bf1d250ca786f1962266885b9724340e25ca0a29c6b8db1ce8c8978c50c52ac95862a3a2564944196e232598e911e27c2b4cf0b7434434c910721a534918c323a8288e9ba39d0b)
(br 30
(k 8 24 0x718c324644c374e92c21d238d07092a526888e91a252cb883ada20e9886aa8632c7388e895a4630c6e8d71c68288b92b28626c4a473a2616e599311aa20a838c61320fa689131920ae4686498a2f426ce90679ae5686b9560e22b4328ab32c35c6591e1966a8a691d38d1114324a54ca391d27627c8b90516e5545384bcc3564a48b325637473a1a22226e619b607d2fc528b9095a3a5b85e9132cc33d3106535c868e71b68c88c84aca099626ccf0b2474748c917a3145885b4978ee3a4c320e0b926c4391718620c1f96e0e230c168a11aa2b4748be1361bc6311d19e3a4ab0cb14a4789f07d24a32cb31ba39d0b)
(k 7 33 0x8883ba1a504ad9672a64c44452317e4a4262929610bf44442ccb44cc310b21a5b82e4bd41c56832cc51664ac8394e26a4f8a51621966a88899e3442dc30c653a434486a2e0d12fc659070be47c2986f1912dca08bd18a4c45988e93e1026490d0bd2e453a3221633c6a94213b32cab0c317e4a48391915644cd70b90d70f66193519e2ac41d0b414414dd1ce22e2344d8dd38c45c9591919630cdb)))))
(br 69
(br 51
(br 115
(k 1 0 0x0)
(br 90
(k 7 28 0x898bf18626c3150b20e37441ce904138c30c718c920a588719421ba6781ed2520e32c569ae2324945b8b126241c56a1a26e324a089920a57c5b8b117a23c35d0b13e33c5cd2f2322ac30ce912629c5290717e17e918ad1aa8885291317227c6b8cf166688db)
(br 48
(k 6 24 0x30d3714a2165e8b92464bc688b71b62226586d8cb41c948cf13e16e1868997e1d28f871a2e11144cc90ad1c6508678bf1b642d0d05b97238c588bd15642c6da0a25642c325131d241c868db4643a4dd)
(k 8 27 0x3444c9862468587b1d22945c94111917e828c91422266e8ad1aa17e8389f0ad192414464b914241c6a88f19e658859130de23c6789f1ba8b85994e0ee29cab04ca8241c658d11422b4d70c51aa41ce30cb1922948885f11e27c589071aa33c748dd2261966b8558b71ba2b4434cf16241c6a90513e2cc9191319285832cb71ae2ccd10d7196324388b11aa5385b86799644d1712b1665f89487b1a24f49190d0b344c5b9311962268b8d51d2618628d520e32ce3064444db0294cb414678e91ba44c414659ae26e46454cab12641c868dd0e23a48988299e27c918a11662c46a8c942c1965b8d716668844cd721a2c46a94e16e47c6791345c2ccbf0b32265045b8e91aa32c9e885a1a4148b8c930c3145f8d520e32ce309b36c25))))
(br 21
(br 115
(k 1 0 0x0)
(br 60
(k 7 20 0x2aca514e1c45f89f16635c688329321aa5085f8e32262ccb111924a5c88c93d3a429430c8d0b72ac6289b17e42c1f5251422629e8508d14656d0b917e32c6d8d72b45043a4b923e29c8984498633c648bf0c32cc33d171625e85f84797a24a4c8c5162284828c925e3544686a83ea4a3a44189911a324a48b12dd1d0cb1ae2e44d8db4343a4dd)
(br 90
(k 7 33 0x8282e8329ae2345b94f17e8886b0ee26c2995b126464598a514229c5c8d11ba23c568d51d241c958ca955282344ac97929e5244793d2b62cc419290b7494749191054ac50892a6224c5c89894a3544150732c47c91a2e11104f0ba4f4b69355a4c3256344538b117e17e9191d0f62e45591917a56c6e8b311e41c568659d22851314117a222618599d2354408b715a19e508dd162858a18d520e718db)
(br 78
(k 6 17 0x1051172465b82c4b942c6b9130b716232c6b966172628c90d737442c9f0e916e5586594e1662266597e17e23e82859a5e45c64941246246414b709942c204bd0f6354c30289323548288f20e718db)
(k 8 27 0x648474d721a494444cb4dc9e93111d4ac444bf1362cc9486491d2164f4ac92b252495131aa222504e90b741c4d4a111128641c5589f38c32471a2e1866d844442d072dc444bf10738c5285caaa4f4508a6a624d444d291aa2b4688e919e9188590d11a48c2651115636c7186ba6a2925ea0a2c22f432ce914e2ac32cd70ab33c15e659a21c42bcc910e26c898b30cb28444d311132fc1ccdb4643a4dd10b11130ca993d162344958cf16e32442d0d0c944ca493120e4a444c618cb2fc6a84dcc33a441c6189f38c32c62a2e36c2f4588a52562e483888a262b4558b3216316978e919e918948d12821868e917246564a68e30e335430c86a222ac6da0a0cb2e46b89195650c749131232fc598678e934438867a6236d190e937419)))))
(br 186
(br 48
(k 7 23 0x829962da88894a26474568d51d2494598ab0a150444ca190d41c35488935142324828cf48c534469c61c68b88f8bea2623c9590d12538ca18b720e65ca48ad314414888c51c62346a862a2e26c8390d18c3a4dd11736c738869430c944c558d716639c6da322322b4898d720e3a4315771252329185299e226648d51ba39d0b)
(br 39
(k 8 25 0x44c4452325641c6a8b314d38c435431364a47485b9414742348ea6a11a2565b88fa8648d050e93746d8e71232862cc4691319236c73a321661625b8c51d235467917186324918dd1ce85882846a22474568e915f16e9291712f141494508ad172628a490750c30c5991315a868749ba36c738558b913633c438d711a44c738db464232a09110b33144a8e916230c64889a46354678dd1ce858320a5264414b71c62c4568dd19e19e748a717e14e294414b9186658679421863a43891923e232869311425987188f1963a4388ad142898898cf1ba30cd11ce36c9d083a5612685885906216b8886a865244d88c8e24c4599230d52fc2cca18d55842fc98a262262dc658d530c33c899423a432ce30e32163a45096221630c324cb10d4ec5f9231373a46aa2239c33c8290d2262cc739a236cb5)
(k 8 26 0x5891115a314b72462ac528659d233c2f4d71923745f8e711f21a45c858b11aa6186b8cb20e1c5130a519e39c6e9a220e444e31250b712523d0b11726a2c52f13d5c44948cac2172838ad1aa2324344d9962163888b9c60814654311916e748b8a9219689847cc323239c74925344294899231d242c6b8e31aa8883210b20a54d410b726c4152f2862cca48918f62324952b0b72ac4150715a35441c559d2286494a08e922eb088390d10550ccb0e920e8986e90d20e6886185799619e2dd0b22641c588a514e3444dce91aa888829412227184a13638c4150715a4946a94225638c889134c445cdb)))
(br 6
(br 48
(k 7 24 0x65867a5e1668e93d24a2e44791315a3547189ba0e0714dce9143226988989b61d25b8a0a5221a38c6a97e19638d1711d07144441ce327a45c294b92520fa6889295a354748cf48c30c2dccb11147c8e88d2462ac719351b6828494b719641c748658a517e2ccad21a36d191ce2863a4dd)
(br 18
(k 7 23 0x12330c71a220e926d1d12562426d7d0cb2dc5090d0cb324444ab0e350438c91a2e23e44d290408e24a44453116e3448d1111d2324a09171c69a8a19491c64d4468a4a1a828749ba36c738958cb19e4348b88d2263246d8e746417a9b905126162598e90ab30c2dd231aa324508cf1ba39d0b)
(k 8 26 0x2ac748629c62269d93119e35c314889862223a5350e345c1aa7190720ab68618d519e41c5b92b246318749ba24a31441cb718637474a1618638c5f90b1423749b10b1232f4748cf1922fd1911709916e8588f15a44d0d1ce14a14a5b8c918a29c8c8649662b49a99620e1dc8f9111aa284418ad11e35c8985c9d229c7186a97e3444745c8d7156598e705fa2245c858e32261ec6a98620a3546789310530c6486198a41ccb2744ac50cc316632426a8f93734241c175531aa535052b651c43488a761964985ba3a232558c50c320e9189192b234738618889923749191d1262fc688a11ce8988c93512620c91a2e16e17e618b11423446e8e71aa318318c538c30c5c8711113a42f4b7192354464cf292284588dd1ce8596a276464db)))
(br 48
(k 7 27 0x10b1622e4bb94d27a494868869922cca48d51d244c838959c625644d311411c68b8619b61925b85c5112fc32529092a162fc948d1222222618839c64f49885b95a3549a8e919e45d2308d25223e658d51c61ae8593510b2dc558db4143068593527a47c9b93113e33c1ed2321a344648bf286192898529b62cc74a321d26e8e7)
(br 9
(k 8 34 0x1d25b8d716627c5093109b33c898b10b731435c5995619e918e308714a6486b89f13633cbf1b624a5344c85d11a3547186527a2f42fc7b1d2618749ba11926a5785bae62b4498e90f22c45e88697241c4150b0a548c6e86598a27c898e311918a538719431ba2c44f95b24633d31156196598839131665f84449192921a8f891a4a45c50ce317a354858e930c2166188596e354748ab07d2cc2fca119e8e8a19371965ccad91f25644c7188f20e6b83d83da1a2e4478cb2263a430d3119e2165285f9ba29c2e4898d11d22b450a3214e2ccab1c61662fc658e31d244c538dd1c4264978ad20e6b93a16e2fc898e311e42c630b710742c8994f1ae2cc7193622e4ecdb1cc738b5)
(br 39
(br 115
(k 1 0 0x0)
(br 60
(k 6 19 0x26c659050bd35c558829861d2919310b71966786196618633cd10ad2c433ca10c53244446590711e5f8859ba22245c919071ba7182cca9a1644c4f8d743430cdb)
(br 90
(k 7 27 0x618aa9434449189f14a2c45e9071362b46a82e4c341444d2b0cb33c478530c32cc264631112dc3745b9073a42cc898e915a2344fa3214244c5986316233c6188d24c44c748a72462ccab0c511330c464cf172354498e9166524508b11ba8586a907246718db)
(k 8 20 0x12f0bf44489888996166a6885a862b46a9070b32847489b90738c4344acc545c6d8718d515a226838e916626c5b859a164d48ba4620e50c888d51562346d8e326a27a5ea0a16e2e46b8b3262344898c917e0ba6588b95a36d190e9374166828cf0bd35c919171aa16648cc51a21668985b99229c4644d93514e3145699616e32c8997e24a4445b8bf1964145c8ab1aa3a4c30c524a41c659c61866d83222217e8989189b30c648889c645c35cab0cf2464d4a490d22e3250b10d1d25b85b8d523432c5f8a71ae8385b8cb18618c558e311a4d5050cf1c64146b9421d26e85b8931d233c538bf1ae19e35d431662851911119e30cd10c336c9d))))
(br 90
(k 1 0 0x0)
(br 60
(k 7 20 0x1a22e4345052462b4748e30712cc2b4a115619641c7198a186354678b709f19e558c612638c658d51ae27c5b8b919e23a6197e39c172528b322619e558871ce8c8748d527633c7393620e444db0e337433c598d713e39c6da1a20e136628c3222354568e91662c4508cf1ba39d0b)
(k 8 29 0x17e32cb70c52347191315a47444c9322e3a492829ce31d235c678a118a20a658ad22e388749ba2268685f88e96e33c628d713e8c8e71191962dc898e72cc3a44bcc516e5585f89916e41c7188f18c4a4898e316639c9b1110c34dc8c9071aa48c7485599e3246e8a11ce8588c9b60b74649193728627c53857a2e33c8f885a1a1446e8ca9d217a6b9131c61aa38cbf0b72ac7385b8cb2cc41c568d523e38c74ae21d245c4090d30c2e45f8b30e930c9a8e71c6588678e916630cd10d111932c588b8a1648c748ab22629c286619132fc314e30e329448cad0c321648c7190e1c66aa2223244c6790d12f226888e71ba9889d91736c25))))))))))
(br 177
(br 96
(br 48
(k 7 20 0x1dc61846aa64ac718b3111324918dd1ce20e8e8a192326a44455a0a1864f9171312222cc558e911a374b70b322e3747398a1362ac5993b18639c828c622e6d84accb15645c2fd131b635c73a321ae0fa628bd10532ca690d19e2b46e8e918639d0b)
(br 60
(k 8 24 0x21a23438d5513630c5b8ab28245c628db14142c4948e91148c36c8694226a2346d90b2521c45ea0a1662ac6589326235c868bf1b68c8e70e937447c8c885a2241c7488ca26186918c50c31d2314b714d11a2b4d10c345c868619923742cc6597e27a474e31ce2326d85990b0ab464838e911944c30d2318a1863a46296e0fa2349a8ad34430d1721a2326d8559c621a38cc91291aa33cbf0bf37473b6e20a2ac3a4b714e2c46b8d522e38c6d8c306f48c45c5691d33c42c8b93e1b6868618e332435c679171b6478898cb2fc30c838e927645cbd10b37473b5629250c388e913615a8896d1114c49588b9c62da41c8ba4a4343747398a2862cc558dd18a1ac631b62262e46b89b1ce36d1912b11d2646491324a48c6791718639d0b6342b)
(k 7 24 0x42c95882a864645e91314248c6a8e918a232414b71661d233d1d0cb10d42c5b99216632c6b90d41c30d170ab3744ac6597e39c4dc649c62326d8322163a4444c310b41435c9311923a5c8898b323c30ccb1052845f8d521a0cb30c4c9922268b85b8e9186558dd1ce20a17230d0b24641c628ab1d21865985c8e94742cca11922166e8898c92fc4343243b2fa14a9e87d24a33c3254d1662b46299639c7311124a7186291936c31)))
(br 186
(k 8 22 0x4951121a3749a8e91912828e85fb121aa38d051ce186918559111c63a4be88d15a45c7396e22248c868e731445cdb0ad1961f49e90d1ae45c6d8e7464474475191924146e8e91ce85882897a224a4599411c6374568e91111c64bd251ce47430c9aa2e20e44523088a3e48c5991d1d22b48b8e711f374b70919131c6888b320e434a18dd15a39cc511736c3245b90522e36c73a3217216a928a0a324a456883a4630aa6895a1a1d28e9171ba30c73a163082b082a3e4dc435431ba4c44349291d252958b595b2cc4d892a460d14ac65a0e2568b8678bf2323246e8e744c45c8e8dd13650c929c629e256a0883a4a18a918929863a46e9171ce8588c91736c73)
(br 21
(br 60
(k 7 20 0x4342ad11226196648e322e2fca08dd1d248c4d46ea3a16630c558c624630ca1a4a14a6d85852b2223a4719171b6374b70c922e4346d8dd3147384acb71ae4c4629171b639c5fa321d221a414cb19e44c4c8c91ba48cb591718639d0b)
(br 30
(br 77
(k 4 9 0x13722616e658b30b348c33d2b1aa1866d8e7)
(br 213
(k 7 18 0x11f276222718a9a263a44d51d13536c18cdd11148c928829111b645c8e8e91ba38cb711326e48c688bf20e2cc868dd1b6628a08a12ee434889311062946b89f22e1ec6da321ae1412843b97122254ccb22e20a6191d2262466287b1232ac54ce91ba858e7)
(k 8 24 0x9a8b3a864c4ad90722e50495888a262ac7388b9c62cc32cdb2463a44d51d113494324ad9171ce36d1909b9c6464918bf1ba2b4838db1ce6285f8cb2562aca78a1166256718959b65b88c8a091932cb890522e1968691d18a2c4314c31ba3a473a1626e4c49490720a5b489871a2e1569186593b2d645d5f11326a38c770c54ac41cb30b318645c888e91ba22e7196e1660ee6592b13e45c73a320ee27c629192ce39c9d8e350c30c8291725644c8388f1aa1acad8c628233c559191aa5dc8b85a98a2e43151d186252465852e21aa5088699253444d231ba39d0b12b2224dcdb7241c655871871a6e9d92b26244cad8db0d71d22b4cf14362436ca110d32438cdd12b48c38c6197e32e5b4749660ab38c5988318623e9d8db2dc1c47193722626ea797920e3a4928c516e2cc6d9962c25045093121a4448b8db46449435c931112325c4cb1863a46ea1639db7)))
(br 24
(k 8 31 0x858e312b32c32cab14e1ae32c3b10b30c0ec6b87123241c4faa60e25989590712542c9891114a1ec618e91ba2ac7196e1c644c4791f2b68b88c88d25654caf89f22e56c559230ab2cc32c719172462acc30cb1052cc719171862acb70a790d32c5c8ad23a48c6e917123494558c31d285b922864ac4148ca165dca69310d644c648a71ae3745f89f16648c7188889f25e1dd6b0b356c42d1711f30c42c718c31ec48c748b318629cab6ac1c49588290d42c649132463748c8498c32fc8b89a9c610e5988592b1d238c2fc82967166658ab2dd8d07117e19265856a1a3744950b1569d8a190b20e44c5988f18c30c8990b232186558ad11e344868dd31444c958678ee4d88891922e6d8e7)
(br 78
(k 6 18 0x8893b19241c50864a1624a3a49aa4624a8f88fa1a13532c5b89e9322cc718ab2468288e90d22629cbf11f1661ec558c62464348893615644c658b320a2fc528d11921bc53a3216e42c8ca2e20a45cdb10521a6e8e7)
(br 12
(k 7 28 0x2dd1f1d24c4b99552be494a190d19e3249b86191a314718dd1ce2ac3a52311126c2ac9183b99e37433d671d239d131532462fc9b87741c2dc9a8dd1ce8b82fd3b2262cc478c622e6d8598cb14a2ac4d8d722e36c73a3208f4645344ca0a3249196b16730c4f9171ba39d0b)
(k 8 29 0x4945f8c30c354c30d350dd2cea78a994e2cc718539254ac216838e326e4c54109929e494918bf1c630c5988e15630c4c8c6142494889531c63a46e96e0cb494538bf0fa2cca793146444c444829962c46e9a21962a6958e32be50c6e8899562be8592f10b15692833ccb2fc4ac7193129a3745fa8216633c74a462261ae558e323e3d855892a163a4988e330db710d1862f28f92315638c6ea7618638c648dd45c42c1f4508c919e4345687732caf865a6e18c4f8d71ba2fc27cb324638c38c5b86f11e51c978a71ae2fd6b0b356c42d1710530c42cad8f622242c9b9234ec44c6b8dd22e29c9d8b716655b5619633c7193b21a4d8e711123245cdb))))))
(br 48
(k 7 32 0x9892f29a47cbb90728e56cc789f1663549d8e91564942ac8991a504a98e310d4ac8b8dd1ce48c48d1d1111c63249491d2922cc74a6a186196838e91c645c2acdd1ce5b8a19231c623c9e8b91114748391316635c4dd0d17e1c66e8e731426c9b92b36c22e5b8b91ae4146d8e74642e48692923a464465250b748c48cad22e25e618e91ba39d0b)
(br 15
(k 7 22 0x4dc64a2241454cc31660e2748929c650426d07113222319230e947457d1711736c18cdd1ce1c609a6588f22e3445f90715a36c6e8e731424641ca1a224f4508e31925245f88f9ba23a598e71071c6375051b65b8324b32ce54c4f90521a4ac6d8e722e8c804c9590d24a4bccb0cf26c1385b9262f43b85a9412ac4c8c909b48c3189f0e930c44d171ba39d0b)
(k 8 24 0x444898e325648c4f51d1d216d26c89a4a0ab414748e322e39cb70e736c36c828bf1ce868444b716632ca48db1ba39cc50c50d72f46490521a45c6d8e74642ac508d522633c498cb21a30c648dd1d239d0b12913b0f6286659131922f51128245c6e8bf16639c9184d9d220e3a51d1432aa50424d0d20e45c6aa4a22223a4695538c234db17723a4c444ce322e48c688bf20e2b46d8dd1ce6289293b0cb41c71871a2e15a9a89b1d239c47cdd1b65b854d232263243d90d25636c73917464232a08a0a224d44650509d4a44c8499922224648d12925e264b88b12b4a6883a4645c5046b98625e868838e94746e8e742c3d))))))
(br 57
(br 133
(k 8 25 0x25617a828658fa2648e8a0ae65348889f3660de32d3711950c4dccf05699694888a5e12b504659d24ec1f44c93b20e3a513058a568682accb0471432563092f2dc4dcd705344c44c7499e25632c6b8b325e24d8f053524474a393712a2b4464bd1325845895529a5658b12b1ec4acdf95e19e438628cb1ae50867a1a35525055972314829112e24d44a98f0c627c4187726e44c2e4b348c0273a43792f4dca193529225e6493b20a4a4919861964349a925106256a98d529a4bc61a2e2f26e8e7)
(k 8 27 0x5346a8bd1ba2b4989130ee4689b47c8e8e91ce2627184da4a0ee2344da4613544c4953728223e9d88fb124744dc8fabe63c4c52f09b48c4ece344444c7192510e838434c327c30cb302e53b21a50d1f1054ac6e89b11d2ac5e85f93e2569186594d2c226c558bf132324978c31ce4d4a09312cc48d2512338c25e658e341cb7089a224f42dd0d1422e48e9250b738c538ad1ba39d170d51c6136af953172434b68d714e51c50c9310e27c9791719e56c558e714330c3547191322e5044c92517212c4d8dd25e2ac73a760dd21ab58c309626c8895b2762f45596e31882841a2e6d832c2fc9b9234ec30d6b15a8884b17235c358bd0b738c4d8ab0e344c958899ba2cc838db1ce6283045f8bd0fa17c3192b156324539252ce8991f1113165849297713e504c18a114e20c8e91f17a48d171721566b86496622e869071432c2444838cf246828e710736d19))
(br 189
(br 60
(br 96
(k 8 21 0x659a21ce8992b11146432d1f0dd47474861a522567188c91118a4f4989431c641c6e91f1cea786b88ea5648c748e350426c4dcc3156284948d517e38c8990d23239d251b622630c3191d2462e4868c51c627c5b91f1b637473a2e0f89891309f50c5b8e923e41c59889a1a23e8282b48d32c44c5f90d26c3a4ab18a36c73833ca520a1966b8b315648c5f8db24a39d1911337432c2e4c319e284568ab16e314748e71ba8584a16623a3e8e91a24448c89f0f61bc55883a4a29c2cc5397e45c2b4648ab0fa3a48692532c4949e85f11a718e71b6216324898cf156414748e730c2b)
(br 21
(k 7 21 0x39cb3162354414cb0cb20432d190f626c559231d212a3a45ba2238c465310cb23e4448c8e917e4c471a821ae16e2e491a1629c8983d97e20e44ce30d72849890d1ce928db05599638c898cf1ba39c6da2e2462fc5b8b320a35c628e73444948891317e2a6658b916e38c8b8899921c66a89ba0a196948e91b639cc3)
(br 51
(k 6 17 0x8690b1561266b9130ab33c4946ba9e29c1ecbf22e1a22646b8b71d23246a98622e0cf414831262fc648c326e1361d93111717e32488a2622647cb30d541ccb08d23a264628b320e374e31ce25e45cdb)
(br 48
(k 6 25 0x12344c9e91f18a2e4958c923a5342fd0d16641c6a891a2e504444e90cf4646e8e713b4144146595616615a6590d29a48c20ccf1ce30c748dd42c5b44c53d23a41c598dd38c464db)
(k 8 21 0x11f2a637489919262434748748bf1ce53882a0e38c3a4868ad13241c6a8e317e888738e948c38c8588ca261c69890d1ce928db11920a62caf95b14e4744ece322648c6e8e71b68b85f8b129a27c5c9051ae2cc628e7344494658e316e1969883da86354828db1363a4c30cb21a1964c8a19292cc558e91c61c6898719ba1968c8e717e20a39c648e329c39c71a4610738c9b8cb14242c8c8e7494444db0a523a27671913246374738db45c33c5b8b31d2464628e734432c4dd0b20a36c3d8b722e27c444ab19239c444bf1d26186211916e2fccb17a2c46288e85e9ae3a45f9312cc0ee658b326c3a459905216294a091748c35c748c52ac20a658bf142538e70ab1ba4746b9c622e6d89789924a2dc6d885905192658719aa19e8b88593e16e5f8e930c3d)))))
(br 51
(k 8 37 0xd11ba20c3787d0be4944791d17211e7488696627c4d91f18a4dc83897943059a164991335c3751714e0f65f835d1118a62cbf96714e294ac94f2b654caa94113244c9493d1924c4a189f19e48c5c8b712317e68886a0a2ac8b8d51d26188c8b5a565cc20d432224dca68e924a4342169291730c4d9311370cf53ca191f0c94445c8c31d218692867a562fd1314f25647cb30d541ccb11736c29a2646f08741c6d8b32862224f88f17e414315170cb2dc44d2b1ba718e7)
(br 48
(br 96
(k 6 20 0xa1882a5645caf93523a26e434c316e314918e91ba39c5f9071072cc4c46491717a4648e96120e232749251ba39c62a2615a43488935252474a68bba4a48c838c50c52dc504e91ba39d0b15507d4949a9c626e464db)
(k 8 26 0x232434a7a8627a50c354a10fa504af996226b38568e94d4464b327618c73832c9da22564259412be3a46a91d30c3a48895638c464db0c313132c4bd5f11348c3192b0d652448cab29a23c6a8889c61962b91d20e2326d91a16638d25091856a2638c30ccb1131dd1116623c838a09d239c6d93623a48c748dd23e4ec4bcc316636c7396e20e12338c8991f11e039234a99962265fa222828b8ad292196868a09b6374325191ce628929231665242d4e929a41c30d0d10d2846491726a39c282678e917248c7390746441c65a0a1862dc839351aa3a51d1ba858928a9a865cc4d8bd14a4749189318623e7488ca6237430c958e74348388696616632c4946197e3747485fa32196649071ce898414cb2d62cc588bd26a4746b8c311e6245dd2f1774949186596e24aa68d511941c504e91ce3750b0cb2624945b8a12564f4a18d512341c475051ba7188c91736c0d))
(br 30
(br 21
(k 8 32 0x7620e9582713e20a5988ea1a2862229798623ea98618c61863d8e70931ac4dcab0bf1362cc748e748c19e9598b2fe1ec4796b0c639cad92323e30d1704da2232c9d9612da29c9589913b1f4838e924a6ecbc8b311947432d3727a1861d24097a222318658c317a4748d061a6e48cc5088a6e86865a2e1d26e85f49b95f17e6595b14a2c49191d102284538dd1664a4c91ce8989b8589862cc869b32a6324899550c95dc4753520a1968b858a0e26a91841a320ad444cf0f60d730c599560b54944f8ab3a4464978a9aaa4149d8c92465c4a48b14a46e8e742c45cdb04798a2648293d13532c6a8dd29a50c838929232dce3)
(br 231
(k 8 34 0x13b2463748691d25e47c839371722f441cbf14e56cbc92529e50435d2b166314648d520a45c4ec4ec7b25e3a46a98611733c6b1ce2923a48396e19212b44d1926e57c419050c920aa191f282192b08b4a76262628949362565b8d51533a44446a9372329289d92f5dc4ad5b1052cc8399618648c4ad0522e54c599562c21968689ba5e5f4468bba3a2f46e8ad2e241c4bcb10cb3545654d1d21ae2aa6588f2a63a5411291134dc559192ce1dc64897b7e48c478d520e3a51142c4948991716d4c49a93d23a4146e94d286226839c623245cdb)
(k 8 32 0x13717e584a49352624bc3594f14e2e4598d723a4f49588f15a354a98e912541c6e919088a768691f041a3e23e889312b62868c9531d216e928a11253548399612b1aa2f4be91d25e3744793123ec19532468b89891917e262618a72564ecb096d27a2f44c8b911e41c8e8b59d223259874af212617a4da4a17a30c8e91a23a4ed0d0cb45c3a4dd12323232cc51112fa4ec258951022f4478b5162264538a121a474598bf32473a260c34945991d0bd2da2c4b521a2b4a994919244c5dd5514145c9188ea6a39c435050aa9962f48ea520a133d191253544445ba0e12f504e91ba8589a96d27a5342c9251312c4bb862ac226a9589ba864146e9c623245cdb)))
(k 8 24 0x89894a225642dd1d1d215642c74a324c42cca9a8228232c4d8a72529d88e9c61d239c5f905232918628cb13221a978b71aa3a4c311f2324345c8e734432ca092320e26c8f89ba1a44c2f5191c634473a4a26e6d83248c9962b4918ab1b638c738dd45c42c4f4cb0e744c748889c643438d1d25e1c69d8718629925046e8e91ce4c8748e748c21a888cb1ae38c7498621a414739a22222fc5b861a261668386b19638c5090d23239d2506336c4f48686498a344828b923233c569231ba39c6da2ee78658e324a26c53cab2be2be2263298648c4646d8e319242d17055a3230c8d0ab1b629d050e32943a465a5211e48c7492914a5b8718a75541f46a8a72fc44c524d71c62ac8c8cf1b6318658e32be20c8e94d17aa08469321d2414869a2216628e70bf374c1)))))
(br 115
(k 1 0 0x0)
(br 60
(k 7 21 0x162898bf09933caf8c90cb4342dcd125e256a08d511345c6e8958a52224748b96b4142cc2f88748c3d867a7624a4448b91326a50c44c9b1ba71824d6129a41c5353710d50c2dd3b25e1aa4645ba4a15691849ad618c57c5b8a7a3a35c9a89f24659a1636c2fc5b8cb1c62f45c8b322e2348e89798a2264bd0b2be35c35d051d236cc3)
(br 51
(k 7 24 0x444658e927a5045990d1c641c558929135b4958dd0e94d44ad050c34bc2cc65a3e2564d5170e9474444868c314a374af92f1564ec7496e15344c4ad412aa50c6e92f23e2cc8398a22e6d8a78cf0764448b9250a618c5f8bd0fa2cc24cd713e1d235cab0f6226b585e93636d1908b94a30c5994d23a2b44ed0d11d31430d4117a1ec958559d218a9787493e1865b82ad5520a4649d8c91421ec7499e196838869ba48d0b)
(br 30
(k 8 19 0x6596e2ac718929234ec4d89ba262768688b90d2263748e9231663a4389374ac4ec27d370ee4ac97871a2e4346e8618e348c59871a0e6288991f1054ecb393713e56c598889d24ac6e8e315b41c1dc59936a1882889a223a4a08a116638c918b092f4c53511736c324749052c25048b86b9174442fc4dad62ca9e81d4cb4c45087b1b68c817cb313e4ec32caf14130c23cab0a13543d85995a2928985686f33c4dc8c9ae13e196678d520e3885c8889ae2b4b112b2324943d92f3a4222ce8b8afa5048e8c920a53491a523750b)
(k 8 35 0x21a51c33d370e25ac4bd2931257c468c923a6cca98bf27656c9e8d123e24a8b8dd10b19683883a4626c24692a264c42f48697114a3548391f50c12b585255b454c6191f22e4349d9430c348c558dd414414658dd29a354569312269a84355524a56c5593b0c944ca08a1a6e57c5b5050cb2dc8b88f8d120e918899368881f495a162169b8a713647c30d1324641c6e9d224a50c23d1320a27a315171ba7188b9b618a2267490b0ab26e42c8699623aa090723e156a7867a2e2e49e8958932dc32c6494e14a9187d0cb07d2dc6b9312cc2dc6597e36d19))))))))))))))),
(br 144
(br 109
(k 6 21 0x13b53c5195328a4c4958bd1194bcaa850917414539431c60a72f537166276628e717948c2864c9231ce32c5b865a0a43c26e539aa13a868e330c51507)
(br 113
(k 6 25 0x5e4aa89b94f0c521c498aa9860f29297d13714629cc9444554b525218a274aaa8226a6a8a12624fca6821cc541c2828396e18626c9498b1264ed4310748c3152b1410c95b4328892c25f45088d23a8b88e8b711a828dd)
(br 133
(br 110
(k 1 0 0x0)
(br 116
(k 5 14 0x14d0592d4cb17a2aa898b315a1665c9291453548e8a111933c26d0f)
(br 107
(k 7 25 0x1160c226cbd11227c628cb0bd2ac5084599e4743890d1412c44152915b30c9a897a762525849a8c52a65e4588c317a50d0f14148c4bc8393b1624d49195a21a888678c3232898a7862a8230c8895f20e414991351721024e8bea82172a489aada514664be94516aa68710b512633c8c99617a275070bd093464ad069264505110ab13a264a0ab220e32cb695918a2745789f0de24c4290f1322b45c8fa2da2f4a6ac21322c4a114d43525)
(br 103
(k 6 19 0x15e4bd1925204f0ccc31194944c892a8221aa684949d26c4952b0b5226524a68ab13659c9f8a1252264ad0a14ec2b50f0a12944351d32c9188b)
(k 8 33 0x1190a32824d4a6a4a20c09297aa09492fa165192b24d44196e1c430c7d0ab4444bc890c52d42ac7510f2649488991a2c45550d10d3542ccc91551865285c95a2825085852514146453cc93165f46a92926a25641c4798b2e235464a8a282ac85ba1a57c898444712cc5095e1454953b0c3058c7d1aa5b92f2524ac4797913e20e534c293b2b2a08b51562bc8b972828434c547457c57d1114d504434712c229a9a9490c921413c6491229a5c92910d192468558b9252958a693241c20e62a3a256568aa89926a24c899611722b48695f284504a505591a2842acb70c315a5299313610e898b320e4945c90d4645345095b13a54ca38ad29e41c3d89922e4a49a8a5276474d514d14d21a2da3e8b72e46a8c918614a30ca6a762644351d0b34a44bd1726a8289d8929052e46186a8fa2348c93f2524750f32c20e19f41d452e48e8991421dc9588915644d23)))))
(br 137
(k 8 28 0x2fc0e4932d656c57abe555111664a4508990bf17a9190f0bf2765ec9aa3a1bc4748719626e558b90bf15e64827665a2241c878b9136628dd0c94642e46581f47b28c4c8c510e2bc5591d1d23751702149d464588c91322f4b99492221594fc8f9a517e5b45e9352be54cc591955418aaa9671d262c649492be5642acbd9712be62d3f30a9b89a8c94c49d93d0c2a6e5249893d474464b9062a22868afa5215f2aaa1a4643cc311110d30c222ac96128e2229a8bdaca5245e88d4dc2ac7527a4c41469a93d2a61ac958ab0ea9183ba4a2864fc9b94f2f64c49e90d1375b44453525654c46aaa16250865992252878a1a2e1962849188f17a2b46ba324746e84c8ad14619c509d2678e7)
(br 145
(k 6 25 0xad23a2f4648a513733c2f53d0b72044e90f2522bc5c88b2762347386b9864c46a8838b90cf444e91112ac41461a321a29a8688e90a346517)
(br 115
(k 1 0 0x0)
(br 131
(k 5 17 0x20a166a29372861662e4bd09796e528a999227c8c8c5162196888872623546b94f)
(br 149
(k 7 26 0xcb5348c98b1122844e91f2624f44bd0d0fa4a45c8dd17e2c45e8434b30a0ac62cccb2324c4284a5163474b99531054a4415a50b328c9e8579053245e8dd2dc15314667a326b88e93d2645544652f2b4928e9094a1aa18c5)
(br 110
(k 1 0 0x0)
(br 89
(k 5 21 0x629354dca785a94147ca69291294340e46308b324c30d623e4d8b72be414878871568891d)
(br 140
(k 5 20 0x28a4c5432fa28cb18bf0fa2f450c4f54525e494be9630c5a86b09865b44396545c558b913635c86905)
(br 107
(k 6 18 0xfe4d4a18a32829d84ec8699e474294474cf16223d114dc475310a08732aa57cc326e5b4978868fa4a4328b90c32749e8ad47c2764c97a26e33c9889315a4bcab)
(br 116
(k 5 15 0x294a389b23e2b4a28d117a30c28255a2e50c2dca117226e5a955)
(br 101
(k 8 23 0x2da2848b8618b91425ed2526a43c468a092526e6285052521e34497a7e26e5589a95a186649491412ce58c9b9534f49484d99e10f30d3123a28a54cb98b720a5843551f1534bc43d4d0b91e426d2926223a35eb991f4fc1869b98a20a45a1a2aa2c218a8894530ca48a115a23e9e93f10f1865b88799e222ac89d83b98686846a6211f2bc5b9a2016a9a8f95928e4c49b0aa95f28a16a67892a7e43cc330a4c44c53515a9b84dc87ab64c44449915f2828b830d0d22e4c4c927a186aa85716726c7d11121a498688c911f45ca50a090f28a56498a2e344aa93721a5c8869414a543)
(k 7 21 0x20a22221a2544350510d5b4aa97e8f93509d97e9285f9124f41a21a2a189917a54c53a224d49f91f2be4a46aa6e02550d4145e98324a9d96d2e410f20a5c8cf19286a5e4c447c03b97e2349a8c92bea1a3ea093121e415170a997e45c8795f29209f56c47d5528e53cac94d2a62a6a095f31623e87a862225e9311724f48698a1371926290f2ac1fd1d)))))))))))))))
(br 135
(br 159
(br 113
(k 1 0 0x0)
(br 109
(k 2 2 0x9d917)
(br 189
(k 7 23 0x13641c8f91921a50c5c8dd18a3445652b0e948c8985592b2266b855a7625633c9310b53c8b8869252521ae9d913216354c310d2322cc8292923a44ca703da4a2e4829373164a4919132565f8494e91434c4b08a6a1a12630d3b0d12869e88ea3e21a4a48f98f62c475072320c313150c478ab2b6869921866b86aa6e1725986191d42c4952b226658e7)
(br 177
(k 6 17 0x4ec445251564ac869491d239c3549b8c51861865ba3a21a3a5290618ab1a225246a229a8b68b726a2cd05055a5257c2ad8b1aa3a523088a76a989b8ab2a639d1913111d3a48691929e8986191d1ce3a50b)
(br 201
(k 8 31 0x8f92b09b44c2565b966264a987b1ae1ae9188889b4eca791714e20c5f845d0d25212c4c8d52fe59c928ab2a64f4cd8a71664dc8c91328642cc30c323a5cc5991724a3a430d131434648592b32c738928cb12544ca1895b4654c918919561569d89d92b2464d5410d15ac4ed0b1ce11f534889652b24bc928d718a4f45e96d2fe59c9a83d9aa21aa186b9562cca993723221a8990b30c4ec32d431d239c3187b2462fcb595345c16e32c58a3e5dc8b8a115a2946486b15654c9e8dd20e4dc929191ce56c5992b226a789281bcc3444979052321ec358831ce56c5992b2265385605b98a4349298644cad8831664ac2cd0b10b4642cd431611724dc8b8cf156262524ac91f2aa56c9ba1a4f4838b323242c7492525644ccb1ce21820e8e9292566594f22e59c8591914f2cc929350ae30c30c8b90b50c4448e8a725e45c9291928630d732a648c93)
(k 8 28 0x14126c2dcab11348c2dd2b0f64ec8594f1132fc8b8a718b1592e42e54f23a35c8999616b4ec8697327a4948c94310d12c3d8b31362ac4751316d42cc31ce09b474bb8d728662c4152b0531323251319b6fc2dc6f0ab23ab58898f615644c930ab4ec4650b29e45c538bf1530a6a7658488a3e26c8997f26e262a19192166185690d282264648cf1564a48589b125474a79772561492ac8693d11e53caa9672e2594ac97f172584a192b44c6b99616e26c8892920a4bcaf8c526a464c58d71261569185ba561ec9d855a1653c8b8a717e1824448c92f24a182464629ae0ab4751328629e858d530c434ac8ab1292e430d0b25619e898d732dab1ce2d843))))))
(br 168
(br 177
(br 66
(k 8 25 0x6894117253c4f89596635c9d81f4a519214ccb0b31442cc990c293633cab1aa19648c318de24a2f4264cf16e374930d729c8b8538cb1922e46a9172865f8e707b16e32cc585b8b926c918d513e54c5588ba1661865867a262dc5588713e2cc4953129e25642c88919262434d710d15635c5989b2e432ca722e0a724a899431aa45c5c97e39c4149491d24a45c9198b23e2764f9190bd42c434b32a6618561563a44a50d23245c6b8c30d744432d1d1ce1ae2e435d1923a444be9171aa54c6e8e942c48d051232222dc5f8d12b62b45c8dd20e4ac85a762d84a4cf0e92ac6a90d14e3144f8b314a4646491d04da26474bf22e4ec8888c90d22e3445f8b32fe444c311f41430c5f91120a475231ce24642c658dd20e2ccb710c6d8e3)
(br 96
(k 8 28 0x5ea4a4749b8ab0cf44c4dd430ad2e4598899d22564750d1ce41421a6b8cf13e45c858ab16e3145f8b920e4ad3b12b27654cdb0bf2522e474a461b642cd51c6374166286859864ac628dd1d2276829230cf44c2cc33ccb1266b835cc31263d8678a19660ec9b0b92265f8e70c336c718fe24419e869191864bc8b8b30b3474838559d244415a6b91d27650c6e88f42c30cb711921a5549e97239c4348fa0a3541aa988c336c3a4618ab1b6918e310c4744ad4929e344a093d2625fc8b97d26e24ab08b931254ca690728639c344e908ca16888d511343448d0513136c21a6b9111b62e46e91d17e41c85a7638c5b)
(br 21
(br 90
(k 7 24 0x29e59c59d0b34663c2952b12a3445b9962cc2c45997e1962f88590e29e619050bf186918858cb28620c5990735c30c919130ee4ac9b1ce0b730c35d0b2563446e91320e3a4828618d721648d3b1ce19e166a187731e2dc959050c34ec534bea162325c8989aa6587a1d232c618619662165c8618b325645cbf0cb35c32c958c30ee4d8e71fc718db)
(br 30
(k 6 18 0x6590b25644c8c8e926243425435ccb1d241c8990d1661aa8e8c549432c749a21961967494e45c4149592317227c6a94322e5f8e70d521a18a5b85c9962644c5170cb2ac4956713b54c2dd0b166618a994f22e6d8e3)
(br 63
(k 1 0 0x0)
(br 12
(k 8 26 0x1d2899190d74446890d0cb4748b9051ce13232cc30ab28623c14ccb186504be89922e354a990523a3a46ea161a24349590b4ec4ec619b619e44c748c917254ca094f16e474689052762263a48e8d548c2ad6b1254ac53d0d0d51ae5391708e8c944cbf1ce1a30ec8b89f17e42c599862a653c8b89936c431c6286262ad8b39965acb8883a5e4f44a54914f4d430d3723a68c59d1312526a39c3794f14e20c8e83b186c58659662d642d5308595624c7b1254ac828a1a1a21a2ac65a7615e4c4619b618632c6d98a20a2e49d9131ae33c7393638c73)
(k 8 27 0x5549a92b22646435d111a24342fd1d22e4147386598617232c6190523a37474a162224349590b4ec4c4619b638c2bc598c50bd35c4387d26217a528299aa11464814ccb15667835ad60fa354b914326c434829a21963546b94e45c23a325132fc738a989d9ae42c5990d30c30c919b638c43082ace4749786313e54c3d92315b2cc44d6b15639c4c4b70ab30c8693518a4ac1bc54cc336c5c486907256344658db4ec30c6da2e23224a53c9599630c74a1620a36c688e917239c9b1ba38c73)))))
(k 8 30 0x6b89ea4a1ae558b3262474899071aa3742cce90c343448d050c32224348592b4ec7385690d1aa42c649111862cc8e90501d9269d99638c30c7193b36c3d12209335c8c8b31434445391d0b32fc8689191130c42d051111ae4ac91a7639c42ca18e923224a9e88d31e4749d889a5619e6189493b4346890532c4349d91736c718861964348c8c923a264a791722239c32cc30ab26a4a49191123a54c8b8991d23750b0619ae4f49b91f2624ac838a5107444628e710748c898e90e73446e885a3a226444990cb226538858e923a8b8599434341910741432c869191663248e89929e45c888e70991aa54c558cb30c15a2f5252464446a91d2a645c4c8dd1d285891a0a1e85f8d721a2e46e8ad20e4ac85a7629e6d88589299e44c8e8a71aa2da534b911d264494e922e3448290d27639c4c4db04fa7635c688b324636c6590b30c6e92238c5b))))
(br 189
(k 7 22 0x17a4f4e9155246619190b34ac9d8dd061a868686aa6a39c4ecaf96b2b650c979111d22568c88c9ae2cc4ecc932c4348392312335d1d060a524949b97927a4d48e90729e32473a2610d30c8ba0a0b32da929772b25f45652f0b924c30d171375cc6a82cccb4a49d8a3a3a222919531ba41474a1638c4bca992323238cdb)
(br 69
(br 90
(br 109
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 51
(k 6 17 0x2162868c92518a4ac5c8d520e344829231ba3a435c9588f20e494a18b315a868558e915a41c58a2639c23e4753b25644cbf)
(br 39
(k 7 15 0x324cb16e4ec888ab19e2266b88692330c8286b9191d2858678b714a48c598c94ac50c4950b2462b45c8d51d237468ca98ab286868658e920e3251310b22e2cc64a56ba8e705b8d523a6592310d166314a689b23261865a0a18648ccf0d724a3750b0d71d23745693b2e432c4c8ad20e48c598c94ac4ac8997e39db7)
(k 8 23 0x6b91d22618c598872a61aa444c313742c558e910d15682868a462522946a97214d30c889252862dc559532463a4435051371d2858618a51aa5cb6e18611d4eccb226344748dd0d541c44d3110b4141a25ba46cf865a5639c44c918ad1aa2e4bf13b26e47c42d431d241c6e9312b61d235d1320a172355231232fc2b49290b20e958678c312a56c558a754c738478ab172434828e72cdcf10b25e37435d2b17e35491907226166748e710d23e4dcb38c522e53ca390724a276418b30c944c4d91925e56c959962a6435435d44946a94324641c49456a2221a4c48986b14229c6888f18c32d1916e16e7485b8cf54c435050b924a3a46ea1614a33c648bd4ac73832d3b13654c5b92f2464aca18d11ba2b483855943246295110d524a374958c62868c8e90cb4142cc618dd42c1029284fa1a5c8e76dc2b)))))
(br 66
(k 8 25 0x6ea163a44a4cb23a4ec6a9350cf434434d10e92ac42d1117e39c4ec5590d1aa44cc312519e39d2b0c3196828899071d29189188992b1ae928d125e2946a8dd15a41c315110ab3a44746b9111868c8c1a0a1ae3750b1232323747497239c41c45cb92263a46785c88f1566b89b1115846a8dd0cb414464d10cf2268689585b9665f88f90d10d0e45c91924a62c5996b1aa48c8990b30c73b6e1589191325633c5690b1a222e5c8dd20e226748e70a51726585387112642c558b91423748112b1962fc7391e35454c898e715a22ea1a1a3388f90b21a2ac53867a4a4ac599131a2374838e911f4144148e92548c7386a8e926a41430d1723a658b621a494898ad1ba41c74874a221ae2ac6318a226325191234141ae8c8e942c4348ba5639c4ec918cf26e324978d51ba2b483862a2246432ce90cb4141ae8c8e942c4348ba5639db713c6d8e3)
(br 12
(br 207
(k 8 25 0x14353cc597d252354868b92a644cbb93b10b4744ec8994321a988859ba1aa839051131d2918a99b61724c4a78bf14f2dc6193b11318686885a0a172355230c336c558e718f1434ac8990720a6b85588991e4c46492b17239c869052cc44c858e719e30c5592310b2e4838d51134ec294e90d74142dca192b4344c4db10b3740d09b276414a789da5639c439230d530c5e8db2a619239d1312910744d1d2162764c4b910b1862ac6290535c4acdd5d4430559ae474a991f26262c9193b19641c6a85e9b627686898ada29c39d131133a436c42d252d65b4ac8d72a63448995a19239d2b0c321a4c49191317a3a46d87398a1ce9590b1252325c8a793b226568558cb25644cd75d442cdd1cc32c858c324647441d3b1073546d89d8e71a25686b9192e43a473a262166e8569131aa30c6da1a338e3)
(br 219
(br 113
(k 1 0 0x0)
(br 21
(k 6 15 0x931174ac1a45ca1644c5892319e2b27488e9ba25644d0d067a562ccbf08ba764748891321648cc310d20a2b4d11ce1aa2acc185711e2f4db)
(k 8 22 0x3545b92325644c508a7192374748688e933c8b86197e39c6d8958c33141d24693d20a4346d91723a658b992b22626261889a76222a18dd11328686861aa64144a4558d548c2dc6197e39c474858b91ce324829663062623d9b6218979171b622ea795b24a48c54cb32f25ac1925fa261962dce90cb29ca086e8e942c2f4928c335c36c5b9231d24ecab12320a39cd11251ce958e628629a618b9276354838e910b41442d1d0d11d2918738c91d2898859ba1aa50d0d0b324a44c648e74ac30cdb0344dc748cb23e4ec8292b1134343a52322e39c30c4a5231aa5f8858dd1863a48692319245c5f8618e944c738af94729e4dcb592f2b64ac56996218a99b62324ac898dd11f3a4648979053448b8e717e22665874a4636c5b1251722fc898cb2763a4828dd09b22649459a1a2a66d8868e74ac7312b1ce444c510d50d75)))
(k 8 28 0xc325642c7484792b35c35d3718a50c4449b0d52163a4b91ba1ce474748c944c4ec5b9432164145c8991ba2b46a9070a51727486193b1d2888861961ce9594343442c748d71723748e90722223a9d9052861662ad231aa2262cc738c34344ac858e71ae2e46e91d20e4449d9051071d2918d50b322630d0d16521aa18862e62cc68886a864ac8290b1d22f46e874a2639c44c8890719630ca19ae398959131ce62aea38c196618e336c32c619231a24ac5c8d520e3a46e8648e944c22e9591315a868e71b619236c6191320e2847398a38c6713b0d130c5c8bd29a54c6a91311e26c6e9071133a426cc513b2dc4a5230d54d441c86a562322e68eab639c4747390d2462e4b30c32463a5110d719e39c619562468289b8ab16e30c494b91d23750b1c614253c8291936dcf)))
(br 110
(k 1 1 0xe9)
(br 113
(k 1 0 0x0)
(br 92
(k 3 6 0x4a4464bd21a41c898e9)
(br 207
(k 7 24 0x14f18629ea19532265dc8e90712948c474d511f4ec4ac8989329e24aa193b4c435d0513b23a39c82a1a19653c24d3b23a2c45e84b17e54c41d1312f30c4d840a461929588715639c50c9596642c4946592b22641c829ae2188391719e3447392f2a621aa189d98648c748899661ce958ab12f23a39c8891746430c898c62266b87398a17a3a50b1cc2ac598cb0ab30c7490524620e8e883a76286868648e744c670b995e30cdb)
(k 8 22 0x988659ae4746186a9074ec4d86491d1ce89885a0a2264ac61a1a2a644c7491120a53453d0b2762268e89b1134346a8870cb0be2fc598d524a44cc31051aa838408ab48c431312864ec8991d1ae21c828e71292a62acc30d742c6a89591341c2fd23085a560ba6591d1861d2918748c91ce8989eac22b46a88e9131868689e26250c869131ce3a45584d8b72cc354ad17a31485842cbd1866b8e6ba8314c336c2944453b18654c30d4f0c3474858618cf35c5dc4d9231623a4bd11d1b630d0d0e91ce898ce23e25e6d9131134749185b8cb1d29486d9232263a5530c335c316899531565986b91f24a435430c91ce958898e721a36c4353123a8c85e93b1863a50b73c4aca789b27a3148f94313d564988d127639c838e920a2e654cdb13147420ea9a4618641c749aa1923a473a2615a31433d2b1b6344898e7435b7))))))))
(br 57
(br 72
(k 7 27 0xbb9852a6354a39170d75349489ba9e24aac93d1a23a48391f15b4c44a5130a6a4a9a865a3a1ae42c4951320e3a468a4620e27c89a7614f42c73a5627641d0510522e3446b89b11e2b48392516644ca18e74347188c93122e6d8dd)
(br 30
(k 8 32 0x49435cc31a22ac9d8c521a3545f8a72fe41c2ad131d2216958b69772624ec898e9256658558c31ec2ac869131a239c5b8e920e4ac47ad624a30cdb1ba1566143e8bf16e2cc958e727636c9b1c619e42c9589b16e56cca92f2861ec32c9797924c2dc1b0c61372643e9660a255892b1e21632cb39861ce414d11291723552312f2524449a92b1ce41491b4638c53cdb0c312b36d3b15b17d48ca69472762cebb94f1ba38d6b1370c611d59c3b25639c5b8db18638c6f074a6e4a48591d2fa38d4108320e2cc558e32164f85f8b720e2cc9195b1564ac4650b1b6a986a8e91c64148e8e729c32c4c53b2562ac5388f24636c748e345dcf0d7172354628c909b2fc3794f14e33c738c30c331e27c7b10b24c50c598c322227ab386aa3a3448299620e44d3b0cb2162ac748a745c46473a5625650c898e74347185289b36c67)
(br 12
(br 51
(k 6 23 0x6592510b2c45e8b918a1ec4d8bf0c64ec4f8b71254ac738558cb13e618ad832cd742c959132cc42c264ab12630c95aa601e1bcaf92f186538564cb23a4ec5e88f14e8b845d4322639d0d1c622e4c4db)
(br 186
(k 8 24 0x44c8692f2522cc7391120a2b68e88ea162163a461afa1d244c6797a18642c74aee1d24346b93b53432c95a0e22223a9290520e2e4a9a461115344c47d23a44cad85b9662269e84a47d26c5649495a26e6188ba7627a39d2b20a25644d0d1112a650c568b92925346a8b720a3147497ae1897865a4a4eca194d1194448f9071aa142748c51ce1d232c598992765b8494bd0fa2b49b0e73448289591343429a8594321a2f46a986db83e838a3a464354a12563244a8b110b534535350d52ac1754303da4a5e8a68d52b4444858e725618c5993641450c95a1a23a232a192317a2b47490d2dc6286590b2a630ca19232263a48d67c7186193136c4acdd)
(k 8 27 0x1174ac898e70cb306618ab12b1569189d92b18623c630b93a41ac958e95042ac498f624a30a948cf2764bc9a8b12465dc6a8e942c2ac35cc320e3a4738b711e4ad6b0cb1ce628658b325639c9b06aa6253cdb10b3747188591d2fa3548f9312da1569593d2a64ec83883a261ae2e459a4618a284db1c62b2748918e90e21ae859051c636d4d11d22e30d0d06b99636c748e321a4ec444a50db46432cbf0a52e4629132b43a415a65a16414869071ce2dca989f22e36c618e31bc2cc3188114a5348281d8fa4ac738771b638c869361564aca99171ce30c7194e20a1f4869a21d26e88888888132ca988f15a21c6a89b28248c749130e93444f8e3235cf)))
(br 110
(k 1 1 0xe9)
(br 109
(k 3 5 0x13b29e4948c917)
(br 113
(k 1 0 0x0)
(br 225
(k 7 20 0x21639c354cb0cb4f4558ac9d24d435d1120a4ec45d0d16b30c47d5313b47439c8ea2627630c85a9a1964ad070b923e344898e925645d2315527a4948896d20a20a8694d23a12b32d3b065a1a2acc30c3256318c50d718b32c5c8d51d2858899251d25eaea12535c8b8872462e48e89b14344c738899d21ae48d110cb1aa1eca99862269d883a0a2864148e8e743467)
(k 8 27 0x4a4a79350f65845352b26247c689071ce35460cab27a54c74894a264344353b20a20e4ed1d0ab2a64ac689072263a523097a3a39cc512320a2cc958e726c45c45d1d2223a44a5251255545b4a10e73448289591343442c748e717ea08a188599623e9193b21a354c35d4286a787397233c9488598629ebb8d512b4c48293b09d9868687491f54c4ed1d13b2862cc739360ad2cc6191d2a63148693b2ac56c73892a3a8986592b41c2fc6b92b20e45c688b927a54c82a46e78b39172a62264989d8d730c1c51d16b48c4f89d8c61968c8bd07756c958a9864a56598959561a24ec89a6a14a1326b8b91aa28474a160d51c49590b2fa2848695a1963a4868d120a29c73936222474c511f19644c689052324ac858e92359f))))))))
(br 225
(k 7 23 0x11d0c347c3a52317e374a790723220ca18b322656c50ca792319e5642e88d2764148e94d2d62dc8b8e91ba8589491d43444c928b322e41d2b1ce30653c598c327a464749072264348e91f27621a4448c96724a4a43b8831664dd8f0cf2863252b11f20e8299618631635486a626d8e3)
(br 113
(k 1 0 0x0)
(br 207
(k 6 20 0x2165643a54123a1bc464ab2622fca79170b34ac538599a223a868898cf25642c8b9964142ad3b1ce286614bb88fa7633c918599672a68998624654cdb)
(br 231
(k 6 17 0x16624a7486ea5235c73911092a868588596b30c9a861a1a54c8e88e90d22e344558dd20e4ad3b0679251ba9491d20e32473a2627654d051112fa44c7488328641c30cb922e35523061aa648cdb)
(br 66
(k 6 23 0x156928e90de374528599a2504628d51922e4474b71254c49d94f22e2fc252928d113241437996226538e713b13b35c599132464a49789b9962e435d0b1aa618db)
(br 96
(k 6 15 0x19e32c50cc31aa4c455873a2654c74854d2943462cb5a3a1724a47491d2a63552320a2626d8444c31b62e46e90722642d3b)
(br 6
(k 8 22 0xe9232504504d1192354869052224743793b12b24c2946e93b2644aca70d145c7385b98b1aa29a8591d17a1ec91913132618a190b22239c83883a46354504e911347442d5311329c4c48ea2e2264449911934482889943434444868d51723748392b2269d8322464ecdb0d712526c688d517e1ae65894a260ee2cd4f1251ec2286f0c8a4a504ab11d2264c93b1131324986594e1d28b8e710d29a42cbe91d2a62f43d923226264c30cb36c3d091a3a344a18c311d354b094f1ae1aa9d86aa620c332c8394f16626c749134dc5f49190b2763a5290d51d239cb91ba28644c73a1a21682830d3136c91)
(k 8 24 0x2862cd2522e1669588e936216a088994e2269d8a09173a468885a0a226868e71b628624a859191a25ccb595317e2cc4d92322636cc311d1ae1f4a987b1325044f8c90dd1ae44ccf0d75ac4985c96e2321f53111d45c41d3b08596d32d4f1171665f86594e39c42c4ed7719e4c49191330c2cc619b60c8418e90de24a4c8930d7444688b311347482895a761563a48592b22e9189192b20a50c9b14e22e2ccbf1ce286262658992a62dc918b0a26618a78c336c3d))))))))))))
(br 177
(br 109
(k 4 8 0xa691114f56c91895a762948b8e3)
(br 113
(k 1 0 0x0)
(br 133
(k 7 27 0xa794d14d2b4678a6aee29eaf9850d715aa48a7ab612b2f56712b25e628a7906282a386a96750c314634944f9172a629253ca394328254d190659ae2528891718a354a191a252749050cb4745f49798b2e65248891d186284a38832a6354ad8b748c9d8dd)
(k 8 31 0x1660cf1d241ccb29a8896127a63ca48658d71dc5c84da521968c91f21a24a26d2b1ce1968284d8cf0954147391118a30c6a9564742f6474398831ce41c6b91f1dc474b357c2cc26259a8620c1d92b0b94145f8d71cead86885fa8633c958e71ae318a18b327c314a681946aa22989412922f4648bf2523748385852b11a3545e8ad2623749496e262344508a52b220ca493d16e32495886a5229c5f8ad1722f40ecd520e3748f89f5ec26ccf10d13e8ea761614ac8c92537e56ccd8d522257c30d471cea781252fc5b9412224bca388f172bda8621a9d95b15653c958e745c62caf91125e18c5b90720a1669493511a3542ccbf22e16e68a462761eca39172825244794d25e5fca798b1ba41cb58e90ad4ac5ed1954c346474cf09b3a44691911d3246889ea1a252a78c528639d13))))
(br 189
(k 7 20 0x22258424d0b22629c2dcb32761162cd3712326e9585b8e92e450485a0a3549488997e24a44d0d1ce10229e6a89ba16474444558d54ec3a48597214f42ca6a5219e89885992252958a19292268688690b414cb1312766d8e313b26224a554b29594447392920a44c2269da3a3546d8829292a63552313b2ac53cb996726a4dc8e9472464ec6aa1638cc3)
(br 201
(br 57
(k 8 33 0x1374946188317245caf93d26247ca78989191cea18a395618697859afa4a42e52312544c4648895a17e48c61aa62229d9071aa1964aca19531aa4ec838dd24c32c899171367489b9252aa4645b52f28e56ca98d127a47c5652b14d53c30c65a864c4494b905ba3e32c5c8ab2529d892a261268388895a26e54ce914d27a2b474ac21d26a8949ba1283a49286344c2dd5b0b750c4f8b31860f62c2658b711d2646a8e91ba85827cc34ec47c918e954c4c47493b1ba2ad171191ce9586589ea5650c9891d1aa54c9d9071ba4987a15632c494c32462e44789e96e246a9835d254742168891d17239c9b12544c4453b0cb41c6a84c4cb136748f214d2b256d0b15651c35d6127a1729891f29e17e919290cf17e32473a2618648cadaa62a644d3b0d719239d2b1251d26a8dd2445ac8f9072163548e9352223750508b9964bc568d524a34461a1a38c4eca792b23245cdb)
(br 33
(k 7 22 0x4bc9d9230dd42d1d26226c8c89d9a24a44bc9b94323e9287494e0cf56489a561aaa78959191562e4439231ba3a51708899633c6a97e21641c9a91d1ba8286b867a263545ba1a39c354db1c629a23a9d92513b44c18d6b0f62dc59d2311f27c4ed170ab54c868d51b638cc3)
(br 21
(br 60
(k 6 22 0x32c32cc318a35c6e9070cb44c5c9230d754c2e4659d22221926594e18632cbf0cb216828e715516d17a5c9352624f48e8ad2cc4bc618a3a2653ca9889a762169195613632c5591e1963a4d511328634492a1a2626d8e3)
(br 30
(k 7 20 0x1d248c4ca824d49793125229c6891929e4ac32c858ab1ba82847d3b0c118c918a9a8642c9789913e2dc5c9051aa618979434347189192f36c5344bd371854749a94926244c4dd7d11e584a78e710b20e6a8619b623a86a4a2624ec4ed0b24636c748871ba38d17)
(br 51
(k 7 23 0x810cb24c898c52a616e8596b1ce27642c4f95330cad86189bace39c3b93615a3d85c83297a5986591e18a23c4d8b112a2e4749132622b49195620e6a83254343445cdb0641ae598ab1aa314648cb091956a084516e25626d310ab4ec32cbf17216e32c7d11327654d4f0cb1ae2fc8994e23a4ec6e88f10e8b8e70a4a6e4648994327626ea990d1aa6188b9b6128e3)
(k 8 24 0x9292b1966fc2987d12548c3789929e45c32c5998635432c59a8622232d3b13b166a987398a0ae4ec6a8ab0f6498618d71723a46ea162626d8e31290c31968593b24621a5b8d520e3a43a51908158426c5ca262b4598a1873a5648c9d9134c442c658c918a2fc749611aa8889190b1ba3a4b10cb16629c7394215a4dc6e90d3441ae61855a4644cb68e917225682839d2b4644645ea6e196628888e7246a18475370d74948c9170f63a46ea161ce32c5591e1963a4d50d12868683223a1474749a95944c7389596e256a98bf22e156918d50a998644c55a762262ac7b13b256498c512522239c9190d1aaa18ac89b9ae32c9d92b2461ec1ac9311a3a46ea16608989b638c4f))))
(br 30
(k 7 19 0xa19130e72165989295657c63d6b2761bc2ad530b748c44c830559ae2e4738b31ba2fc9306b95621665b7e1262ac748dd10e39d170d536c414af91911150c898db1cea7835d2b17e44c628e729c718bb90b29e57c27d6b16e2649496713b44c4a47b246276a989290b24654cab12943442cd51b638cc3)
(br 63
(k 6 21 0x1362ac4f8c917a2cc6a8b910e2942cc44c7930c4acd724639c4ac9196e1ce6288caa61962cc9da860f233c738b722e2346a8e91ba30d0b06aa626d8e3)
(br 51
(k 8 31 0x10516e2948e86b1063244f8e719e45c9d8c32225ac3185710225220a5c8ad26e659531290cb15ca986b24c2b4658f62529186595318611a899231d22dc62ca78872768b95620e6a82e4cb23a414689071aa2b50d1c62766d8b5861a7650c8587725656c298b30d70c530c499071d22946e90526430c9b0c31722cc478fa18650c9d92b32c48c9b8dd11a68868a1a15630c5f90b54c50c73911276a789591329c2e4588bd23a56c9d92311e21a558e91ba29d171c62766d84a1864ec898e91ce25249464996172474b310b4144a52311915a4443d9130c63a43a4b72ac4ac658bf1ce478839aa15644c92a1a1866d8e31e42048c91723a4ec838e711d3a442d110c3216828558d11d2918558c3166192899072c250c738e910b196889230e9186a98a09721ba8284a3542cc8991d186868e301736cc1)
(k 8 24 0x42ca99071961ce9589591e23a8988cac23a498854cc30d742c8c92b2263a4a7a6e17a4f48e89f16e4ec988ad1729482f4b94143a4d50c336c718858e337444c538e723a36c928d51a286856891a224bc498d520e3a47384d92920a2cc499171aa2e4cb12b22639c61a32256126658b310e51c619232dc32cc506598644c738d52464ed430cf12335c658b09861968b9530ae1129d882972354748dd42c2fc2cd2b1ce33c8e8d710630c2acafa76186a98898ab18c2fd231231865b85b8c32265c8c51250814447392350c2ac314811864ec5087d0ae29a5c88d22e3a46ea16354c114916e50cb58ab2a63550d0b11aa42c8e9232263241d48c8828fa3548e9860725e8dd0ab234304658ab126374618e91aa6788b8d11863188e98a19e868619132a648cbf1ce0a532c4c93b10e30c8e92311942cb71e430c9d9b638c4f)))))))
(br 69
(br 60
(br 231
(k 8 22 0x2222569294325e1ec284d722641c748929052326588b8e723c30c5591354c3a4d50e92b426cdb11325242c6b8c31374ec2c288a8616e3a4958a5216a988ea4627a828479b624644c618b32223a4ab087354354928ad1d25c84a2322043e88d23a2ac9195309944c838ad13736c474e90c33542fc748c52f444c738db1964788c9071aa102658e91ae2b4b90ac718749ba196414858a116229c568d51ba41c898659d22ac628e71051ce444a18b71d25987488118a1c4688a11725851909b36c7188616e41c928ad1aa36d0d)
(br 21
(k 7 25 0x3a45b8d51962fcb086a95a2269b8b08fa26c32d290ab35c4146a9252623a4b90a51862e46b9592f42cc898e71b62f48f10b37433c898ab1b6868e30990f64ac659251022ac918b72a623c568d520e0ad4945e9723a44f44aa0a36c2045c93619239d1311122648c748d547442cdd0b72262ac6da1a38db7)
(k 8 26 0x344b711e26c50ccb22623a8396115a226748749aa24a5c8949ba17a3750513136c7186188114235c328870b72b4388469361ae4788e9aa20a2325e9722166e86d90b31471b560d14449892b1b623c658bd2261b6929071d226c44d610db1ce568619aa1aa3a4929722166e8e367c2b4528bd1361945c8a11c63447d0b71a24ac6d91326e2266585ea0e156748898cb15c44d610fa1ae294ad0c33541f46b8ab23c36c4093623242c8b8e92e41ae858e927641c659370c35b48986ba862863285090215a44485a6a0fa2dc8f1073544747398a36c2b4958e71b629cb69362521aa929171d25cb3e2166e8e310c1d2929112c217e948478ab4643a4b91131d29b8d51112322b4cb13524642c8ea0a2626d8859ba38c4f0e923a2b4b084c8e916e5588e9aa1b69b85b8fa15a4d83e89b16e4785692918a464b910b3747182616e22e33ccb1aa36d0d)))
(br 12
(br 134
(k 4 9 0x61a2e44c739052a62ac6d8d1)
(br 231
(k 7 22 0x992564a453d5315950c9193b27a41c4eccb1aa17a6d89da621ce898e910527a524aa8a12324c5610d72522528c8e92264c4b914f2564ec6d8b31562f46b9135b4444bc895a9e4ec6b9131ce5682cd0b2463a46a86299621694a3a38c3a4dd)
(br 207
(k 7 24 0x1ae29ea193727611a98867a562cc4c89291e2ac838ad1ce1668e855a461966a84d9d219239d131074142765b89b11e2548b94318a4c48c91315a3a4b913736c42cdd1c622250ca99612563a4829310d148c65885a5223e9d8648e744c4ec6b9312e4568839aa2626d8859ba38c67)
(br 213
(k 8 28 0x5c92927a4c49786ba4a29c9589b2c225e478991ba2b4899070b93a42e49496616e2644790715a44c65092a1648c628e92ac09e858e94dc47c83a0a3545aca193722633c648c50c32345691d2b624c6a99617e2266584098656c5b92b2462cc3a4ab0cb23c26cb90e91564ac6312b31444d3b12b41419e959131ba9486b862a222dc5c8d51d23750b0ac3144d9b616e226106859021944a8a118a2b4464748c52e42e45e96621644c918e92ac42c658e94dc42c6492f25645c6591e20e6a8619b6338e3)
(k 8 22 0x17a1568c89915a354838b319239c74855a0a3744446598a1ae2ccad85b47435455a461d239c64a261ae444948b11ba3a46aa1611e4dcdb1112564949896125230c9d9131112b42ad2320e3543544d8a53a43446ea0a1866d89e24a4f4898ad1ba3a4b913707d216494918a54448293d1aa1366d9131d22222f51907d31a9889591327642d2910b22239c6d91e24a4f4898e92e44944454f27644c6b8e72b44ec8992322e2045f8e91aa22665885a528e8859ba158e3)))))
(br 207
(k 8 27 0x42d111d244cad92b13d07292889b16222658872462825c89a9aa2261ae858dd4a444c94a7619641c6ea0a27a508958b30ca374949131264ed310cb16e35461a1a2766d8e31372864a4a991f2564f456855a464ec32d311d21ce89833d251ce41c7d14d2523545591a2466d8918db2168289b840a263a4988749aa20e5892347442cdd13122636c61a1a38c431191a24dc9588899644c929071aa3a49889b11958425665a524144c4db0db1662ac898d72b448c4ed532da36c689491964ac898aaac241c748ad11d4c49e8889aa29e36c9594324644d250d141444c6593b4a5cf0712323a4569722166e8658db2262b50d1c6398c596b0f629c5f91f2462ac9593127623c898e91362269490712932c29447c7d2e4444b68e71322c45594d58441cd50e72b42b4db10b374192a19071b62b46aa1a38c67)
(br 213
(k 8 23 0x12916650c88885aa641c658b91d22768e86b91310229c9d9561d232c438bf2269b8749aa21639c2fcc324632c6a8a99133a41f4b90b7196264568d52469481a21644c618e727648c6a8899d224a3545688ca22948858e92e5b110b0e2345050c336c30c9489911e27655888a6e48c6891311d41c568529d22162f4749723542e49b9132524accb0cb20e828989b62782054d24a4f43890715a354748b90c90ad494738fa1ae5e85b90710b4dc748710e935498889a522c51d0711a2828619b616e32c898e71b6478562c248c6a8cb1d236c95864a261ae32c6d8d523c36d310859ae32c6da6e11e4d8598bf19645ca0a5222e4148c972338749ba25644c6d8c523a868e3)
(k 8 34 0x17d4d4928b90fa4ac4655330a276d69492c24a42f5052ca3a25849288111e354949055344ac5992326a50c629134f442c749251aa4c4589292768e8749ba38c53cb68ad29250ca99472766b45250511a594345351355542dc478811aa4a4749055343545699d4c4172ac8d729e44c9d8ad1b63153d0cb2a644c918e90e935498885a522c51d0e93747181a23e464958d716639c858ab24a41c6a9851b644c2b8738db2b42b46508d33c4a4559414f47489b1021b6478b692515a26c898d51d2268b91252da4f4508c91ce3e89e88d4143a4444d72f423e9b9132463a441cd51624c442d2947442cdd1c6158898b71423148e9251a241c568d51b68686585ca4a23a9d9231aa222a9892a564141729192925639cb308d16e4ec8886314224aa192613650ce911d25244c688c343453c33d2b2262e4738bd46435c589111d248cab09b18648cdb1c616e2226b91911e2c43d8e9246354508dd42dcf)))))
(br 57
(br 207
(br 51
(k 6 18 0x25642c9189197e44c6b86b93239c6782c4b330c30c59ccb1ec30c5b85299e4987490b23253c4d92b2ac1dc1d8659662fc6194e15630c65a7638c30cdb13119e30c8e8b1222264918e926a4ec6e8e71c636d17)
(br 216
(k 8 27 0xb9943256166ad8990cb35c2f43920e1268e898abe44c32c8d0c60d732c7b12b5ac9a88e98a1962cc8992b20c4ac264b312668cab0930f62ad23059a1632cc30c323a9d8598b714a39c559361aa23a928a1a7a44442c7d1d22b442c8e9114644acbd10b1ce474c512520e32c6a91111d3a44a8ad13523a8c84797a11d32cc516c1ae4ec898b316c1c4cf1ce4d85b8ab18644c748d52346e8598c32168288c88ba868692238c4ec989b6286494869292e62cc54d23232192898ab25609912a658bf15a3446e91a2da618919b618636ca1a762762ac89a6a25639c6d98a30654c91895a864bcac8a11aa3a49d8dd42c7188c8db21a39c8294d14e41c718e926c25)
(k 7 26 0x1423a4628dd42c5b88393e5ac32c770cb4c4a9885a52246828470c34ec32d2b0c3434315130b70b74c4db12b166216a19131b68c8858c31264ec630bf196354748d72ce0e950c7715a4ac30cdb22613b30c8596227c8d1531864ec918e92262dcab1c625632c5b8919662ac71892a2629e6d93629e4ac6b9131c639ca7)))
(br 231
(br 83
(k 4 8 0xcb28635c8988b9862cc718e7)
(br 72
(k 8 25 0xad89aa1618c0d859b7e2163b94f14f44cb5873a561960cb09d671bc4ac658c30c644c2fc658918fa30da314f24a4ac899231ce59859b7e12b2169288589916e3142707628ea796b136256a091314c2cc678bf0fa39c7704d99639c18ccf16e378321ce48c829a20323a4a18b10ee4745e8dd17e23d170989962e4628b317e2168e892a2639c53cb710b156918659a22ce2ac115a329e14c3d88d21a414688e726c4dcb9986218859612263542f4a5172216508b117e12a558a796e2f245c7b07b2163183187716651cb885329e3449b1191ce9586190b4141aa658c3434250c31ce47c988b3252474325132462b4838d50b73a42ac318b32b61dc8b8990fa8886890b41450c6a8c34345b10b1864f8558b3186a98658c32229d8e313114a45cdb)
(br 60
(k 6 16 0x5e8564b92dc648d514133c2ccd113153c2dd172761265f8e71732162b2a18d727644ccb0cb24a2e49187b27654c6a98638c4ecdb)
(k 8 35 0xcf14a2b41d8a129e3548f9071ba1566b8b11922f43189f0cb2cc629530d52fc32d3b0b34ac42d051ce2562ac5f8958b332cb70ab2162347491748c0ec4952b29e1dcc79050632cca497126c3a4828b322635c738dd246688464494d742c3153b13b54c6a98607b32c898c31a2868978a092542c2dd2315a534838839aa4ec42d5322609b1c48c8ad5841c494926196474619191ae44c81081081264ab1130b7474e90b315630c858d11ba3547496227a464a111d29a54caa8ad23e5b4ac9bf10e5c4919072624ec528e91a2888929131a28684a1d220c568930fa2e4ac91f0cf44c828c920e374628b117a0fa32cd70ad22647c8c90517a2c46e88a4ec3195313e2cc4ecbf0cf3062fd171ce15632c474b32dc42c898e922e918318a0a562c4a787707d2cc9b13b25648c899a229a4749891f0f64f447d3b10b48cb686297a0c6b589daa6354c31131a245d0d0f47184954f14a45cdb))))
(br 21
(br 113
(k 1 0 0x0)
(br 60
(k 6 22 0x6b8e90a28588111132c91873a5615a38895ac21d28988992b2c43a4558f617e3146594211132cd10cb2264ad3112914f42cb58d12824ac6b8d623a4947393618642d05089aa645c958dd4ec32c4a51343430cdb)
(k 8 27 0x32c74853a3214c8885855b4c442d7307627c3a55325614a4d88890b2cc42c8ca9e1d2a082250b1bc2dc858cb1f442c6b98618644d3b13d15a374a10dd41430ca99b61962b46e9411d2688929131562b46894317241c6a8e948c4ac495131b63450d0cb28635c32c9315618c4f92b17e2865c865906286598e70cb0cb4acb71350e261835d1d2322329497d2a6354748dd42c44c558c31ec27c32cb31562fc868d12d64ac898e73142dc858cb2a64ac89a761562cc958e72764d8a78c322e57c8c9b60c86a8c32d62ac45d3b11354c4dca1a822269491911d2d654c5c9172324a44093b2825dca78b11ba8588e8b73a439d2b11119635483a0a0ee32c959051ce2dc5993b26c494619b611750c6d8d14343d)))
(k 8 25 0x529431d244c7388ea5e216948a98de156918898e915a53c6b93229e35d4112534448cb996b30c49473a5613542ca398314d50c898632d617947499107286a08a7135344106859861864c48ea2e20e44c74aa61ae39d2b16c42cdd12507d2e45295326a4449890719247442d231aa33c3251310b196748e712f22e68c9891f2fe5846a87b2a65acc31e40ba9293d17a2b44bc95a324c439d131113a44d45c8a52c2614a491727a4ac738e91aa4c4898ad5b426a8c9311d24689295f0ab5046a91f2a629c619172528e8859ba1284accb12b41c6ea0a20a3248e9131ce33c6a8c3434718a78c336c47c36ccb20e4ac5e8b9282474859292263753b))))
(br 45
(br 113
(k 1 0 0x0)
(br 109
(k 2 3 0x53c8b8c3)
(br 72
(k 6 13 0x1660b930c599962ac4d92b1792324347394f44c3a49191114e22661aa615644d3b1111568285c96126e4748b8d52a6414748dd42c42c9d94d2264148e8b324643529)
(br 30
(k 6 25 0x42c42ccb2262dc4f95b25663c3d8ab16647cbb95f14e23a97894a8e10644c5990553c5f51710b256a98858b71662ac931134ec42c5b8e922e918e715314d4ec8e8a1a16286b6894a461725e897a1a354c3)
(br 96
(k 6 16 0x20c4a4c342c8991d2a6186558bf11d2cc7388b9d210b32d111134ec4ac85a0a0b335c8390b2263a46aa4628644c618b9282354314ab16639c344e90cb4448286588c8dd42d291112169d8949532263a48b8d548c25)
(k 8 20 0xa18b32a60de5b859a5648c434a9986256498c515623e9d8928a729e324618e744c26418d4314f30c559232a624c588e91423750b1430d532c9493b25624a3a4ac89b2564ec948e744c30c898e918c4948e9a11d24ec6e9052a68588594f27630cb70cf1862ac7490b22e9181c4cb0e948c5b91d23254c9b92926a12695861a9e3144453b13521a4649d94f25239d1314f18650c919530f624c588a11d23750b0ac2e43793b15644cb589f17e264504cf1ce24a33c3e9ae19644c7392f3442dc7487d21639c6aa4627642ca18b921a54c6a92f30c4ac8994e1963a44393b1ba2f51719c42c898e72562dc5f8418ab32c2c28598611d32c32d1325641d8b0e9126a985c96617214d35d0b4a442c564e91ce478859aa2169d89590b414166a1a1a1a241c898e921645d2303419))))))
(br 113
(k 1 0 0x0)
(br 60
(k 6 18 0x5589196e35c958928931d24645c94142c42c450992942dc59a9e0b72cc7d0d729c8b82cd2b2fc2cc6b90521a286ac91332c7385589288942c9d91d2a61ce47446a261325e8d530c30cdb)
(br 30
(k 7 20 0x16633c5b83b14326c738b391330c2ac2713e1563184d906222a78619052269d873a5645c39c958c31664989e90d23e56ca69052ee4aca791d2264a4cb08fa7626cc79670d72ac3590725656c7b0cb0ab35c618b6a9e1aeac88e9d24ec6ea1622e30cdb)
(br 63
(k 6 24 0x2dcb31ae254508a511a414588c913e126378451aa2ac4c91714e1365f87b1051ae4bca78c9172658e702e8ca474a988d0fa4345e8d530c30cdb)
(br 18
(k 7 22 0xcb2264ac2cc9925e39c4f843a1621631859a4616632c932d61ec294ab1134ec2ac2accb0f63444d8b71ce27c6f0d70d532c5f94e10d50c9d90b30c2268e8b914a1966192f2d61ec9d88e93639c7d0659721f4618871ba23c739232768b850ccb1661f49788d22e3144f8871562a6354c31ce29e5b8839114ec2cc558e948c30c9d8f61aa4a4b588122e30c5c9a329e584a08b12764ac468e91423750b13c4ecdb)
(k 8 25 0x2565c91d24639c6b88d0cb24c318599561ec50cc30e731430d6b27616630c264ab17e2e45889b14e18c9593b1ce898558bd1622943887b11e4bc5b93b1aa3a46ea1622e6d8618a79724ac7389596e35c8e88d0f654c9183dad617232cab0c34ec39cc512528641c748b91ce898658b315648cb58c322e464c588f0fa54cbe8598cb2dc264bd0c523435d2f1aa23a7493b1ba858619b62786591d0cb0cb30c49a1656c3589b1ce2d645ce911d4443d88ea7616642d050b348c44c659231d24ecab1aa22650d0d0c336cc1))))))))))))))
(br 159
(br 81
(br 115
(k 1 0 0x0)
(br 109
(k 2 2 0x8b931)
(br 113
(k 4 8 0x83883a3a03dabe3ea2e20ea688ea0a2b444cdd)
(br 101
(k 7 20 0x98a2610e648d5444204d090d2be1aa9887d1068b86491e2e44c85694a0fe45c8c95617944c44d2523e8e85c89b262a082866187d2a221d0d1365045451713233c558d724a475291430c522653ca091d44537064a1a4ec68955282264528c54ac24428a86a6e2524751916144c2849929e0d0986488994444a430cc960c4655512f222a08b342c47507)
(br 97
(k 7 30 0x23e5f94d3164a45e96d29222256d0514e9d87729e4742593d232222a193109a9413444ed7b25248d1710d10d29a4a48e8532e65ec8ca2250cd709da220ca91a5e29a21a4645b2e42229d92507b434c195b2c66cc2fd6d23a4f4bd93514e4c4a18bd2be4649b09188ea224da6e2764748698a0c535cab11d020471286e89312b65554513d5844646890e1a22b84a956088a8a3298a4342fcc91114dc2f4b944c44c465110b943497a160ee26ce9)
(k 8 33 0x9182529d88e8d54151f2da57c9a89323254c5e9592fc528c920e56c628464b942c3149909da3e8b859a8620ea78ad0d116a7488e9ba4c40931f48110e23c6e8c517242c378d11622651305ba5610e5a89f1aa3450d11d1252221a2b09372163a464a2622e529050e93744343d89b2764bc9492b16e3545294f4c4cf0cf1d21dcab088a464dc8c8918f65044792913e294464ab11a56c48d6b0b126c3454d16b2fc4d52f0409a24ecad96d11e374a490d142584d18b116a82889a8641c5985597253c629ae11126e2e45989b44ca7))))))
(br 177
(k 8 33 0xaaa26564c591d07b1aeaf8b725e354648c51723748392b113464a79171132465f85c8d74142226b9070b34ac8b94f0f62fd6b1252c2354979171d29488892b50c4645990612b2dc748dd42c50c558dd2323145c8629ae2cc8589f1aa8682dd2b24a47c5f8869ae48c83a762a65388895f29e564949432820c528688a4a69c9886a96d18a4c4b09832824953709ba22bd8a1a5e2768b86890526e47ca493d3164655b1170d748cab10d25e5acc58b329e4f49b8c5232a989d91747445ce909aa868598609e9924750d26223a9595311d4ec678991a24943548588111e344598cf15630c949195042768397e0d541c4d9475cc3251f10b55450d3729e2165c861a6a35c50d131d22e641c4d91f11e156648afa1a4d4a788f93144c4d50b12f1868c92926e2aa57c8992914a465430c51d24c57108f9375548c91335d1132c7389895f13647caa93b20e1928e8ad2862349b935256374829c61254c4db)
(br 189
(br 113
(k 5 16 0x4ed2522648cbe97f125474b594311a2bea688991d4d44954125237435505)
(br 109
(k 3 4 0x1191254c49d8cb)
(br 115
(k 1 0 0x0)
(br 101
(k 8 29 0x26e5150b26210e4ed070c94ac499730d750c2749b84ea0e5fca193d1728984c94218644ca71372565f8a6a9e2765f4b295328e564af94919e5349e9372565e49a94f5544c4619a222241cafa4a2564dcab1534bc2d256c5093d29e264c195118a4d48f99247444d0b1562945c8d124a8b88f9172a64c49491d2fe2e45995b2924dcb694d256a08a091724a748a28b895f2c29a88f142544a493727a26229caf88719e9486895a0c34c50d10b5b45451d28e5048f8b09734bc50c8ea4a23a5156b11d29e4c55b0a54ac44452936222474d71292e444453d373165dcb689b1724c46b97314e5fc8b96b10b5849295641d19)
(k 8 35 0xc13a4628d11052e4948cf26e4349884d9ba1ec4dc6e8c51922e5130d146444c678b72fc0ab48c4c97a1ec628d123e11117e1ed2326c9894f2b620ca18cf21a44cd702fca791f15a35c9b20e314a98b72168892b4ec2ad170688dd4ac899170f626ab092513b16a33c8b8d113e5ac9794120a3245985f29e2945ba22256858d524c414a717d24a13a9196d27a51c649410c5474af95929230444ca19ae22ec586ba622be868a1aa62464d49895314e5153b09da4aa68869312dc21a888c5292534af8c9182b08a1ad60d71ed2f057d2544ca38b71132d2495312aa5055b09b2ac45cb909b4a42468892929a2dc5c92f42c494689320b935cada0a2624649494f10b5846795f14e4744754d0c549450cd71a2246828a493254cada6e17e50cd51413a4c3)))))
(br 201
(br 33
(k 8 25 0x1362ac0b74748687d42cb324612533d1326216620a919ae15637895a9e1568b89597e1ae53844c10a62a168898b25e22243464a764142ac990d70c54ed61059a1a5b8869232fc4ed291232e41ae979352be464b598b29a2dc59aa61724ec889aa0be7498624a23a354c79492b2534b595b2862dc94a1a2864ed1f25624c24d0715650457c65c83a3a26e749132862b4528b92564d4aaa162522e45f92545c4344a430cb54744689b14e2945c8ad1562dd1932c45c45ccb2564146b9c62766d8e7)
(br 21
(k 8 32 0x2650b067a4a2c43ea264c442cb70993242dc8c8ab5ac4448696b13249431a7621a6e814ccf27642c5c8ab48c2269285ca464acb587d35c50505113276324948dd20aa788593b23e344918b71d23748288f45c44ca71432761ec918a722e2e46597e13121a45ccb0cb29e4c46a972494678a71ae2fc6e8ab246498658306d58af88d62d13136295191722c2cd92929a47c3d8be99226456455a462dc748749aa286474aaa1a33643448cd134653d370d721aa986ba824144148cad6156978629512c22f4b691d2a64145c8d734e62cac929292105544948c52e64950d12321a898b0a6211348d5f25e9d8b088911d2ee8c8e925e48d0b30c2468b865a264ac6e90538c6d8e7)
(br 115
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 30
(k 8 29 0x8c90d44c6148993525217cc5a6e54c2ccb71aa2aaac8b929e2165053b15f50c32d310659611568999218c528569ba14154ca191320c53833d130cb4ec9597e0cb44c44cab2a66b85990b1ae82874a462be17e839191661bc9a9251a229c9794319e35c6e92324c464ac99b1192fc6494d03b47cc595316e2e4584c19550ae2e54320a4a44c8c591357c26c538cb22e2f49e95935445cab0d15048e8a9a6e4bc47d231232c253c9e95326e4656b1113a44a44dd1d0cb4649192f1d28598618644c959231ae414e3)
(br 48
(k 8 26 0x44c474b31ae37435c85a321ae3d9051aa1d29195310b50c156899534ec20e858b324c4dc6b9071aa54d4f22e2224188582f486a268888116e33ca98991ae4ec4dce91195045c874a2e1562524750b324464d111d48c4f46ba0a156978d530c4d48291724a5388990524a434608d52462b4479070d656c5997e28257c6791d10d3249b85b9d24ac57d2912913644c6492b2ee5550b11f45c4c45b97e20e4acb091725226e9290d2624f51932c44c8390529a374e3)
(br 63
(k 7 24 0x4451311d32c858e91422e43a48591d3544ecac8d54345052b14128694830d0b41420d1714e23a1a28999e226474a08b928645d730cb2262cd3709da3a4ac5293118a2ccc90533744ec41ccb0d64dc8989b1664acbf246136196899c618632c7188ca2641cb98dd0ab4dd4f0cb24644c7188f20e2ccd7)
(br 51
(k 8 27 0x4643791726222e64899095966a084accb4dc2cc5329e256a184399e21662c869172be5646a9292824747b14a18c44cd7064aaa9d84eccb54c6e841ccb16645c95906166828898e948c5384d8b713e48cbf02268c93a9a95521a54c4c9492b22e47494d26e156324a99374744dc3d8ab4a46a8a1a5e18a9d84da82156919052d618a44c4dd1926a534aa8bd2824145b8d51d24bc91a166188b883a164ac8292304f10b232a193b30c50c9599e1a29a88393e1bc6e92622641c358d720a26ce3)
(k 8 31 0x4442751930c5594d14a344464cf2925646b8b925247444d371175044ec930ab2cc97855a46222b589da0a26c4652b1131968589590b41c6e84d8dd216748838dd13a26c5590538c45c959192524bc828d523a42c5992529e868c593723e56c318530f650c4d8b519e44cdf86f24a4ec444d72a60f691859926166a791714e2765f88303da764bc9192913a5b4af9351a2314a18a7166182858b916e2161a29d886a262265f93612a3148595613b2fcd510b26444ce930c30c8992b1535aca7895a8247c74857d1155447c38a2e23a4448990722e928959352c2149475131722866b85ba9e13aaa9531134f456a326586195324650c6589b38c4f)))))))))
(br 45
(br 213
(k 8 28 0x3744a50b12f5545984389b4dc42c930b34649d8559ae32482833d1116e4ac8290b1d2918498f623e8b8a70b72fc44c8c95f0f662c62d172a6504a684948b97e5844d8a72269d89da5211944cab11d26423259917276504c111948c48c9d9ae19246491ad62e448c88a0a09485ba828f97e6a8a194d23a858649234bc494e930c106a18a79312a6434b588ca2256450d5504d54f4650b1561d2a09864dc23285972232444a28b95cc42cc5a3a2869586492b2cc5cc9b9552a64acc590b2b25fc2b261a863a4b094911d2651310b226838898a19866b99624a57c3d8a1a2e2fc9b8dd2464ac829c62626d8e7)
(k 8 31 0x4ac858b91562562cc41ce92224d48f9252462326885aa625b86e9312824dcad97323e494889072a6a789291921a374648b944c2ac89a761ec5fc2ad6b10626cad88f16b4ac9794f28641c829ae1d28b84994e2564eca09052fc44c2dd3b12513123ea1a2e5349a8ab15b2be5045598b26c4c8889822862dca09192cc44ccf01ca2256c55a6e1a2918a19235ac2fd2911f22e6a8b909196b23a54cbf8d547d05055a324a486a161669788b9131172d4949d22764bca18bfa266b98619215f51457d5b0a6524a397f27a5c430d6b464b689b2aa50450d370afa1a55559165292534a39672fe5dc9790d33662cb5a3a2325551f1312325c82be989772da624b895529a44543172b98888ab23a2648c966216a78a09194ac50cd714f24a28e2b4a497d2c28c8a3aaa43445d0b25626e4c8b944c2cd0732c226928a0a2e374829c62626d8e7))
(k 8 26 0x11d21a2349a8c526250c8985ba162264acd70ab33c2dcd10b353c20a68867a264d85b8de1ae3d86ba7624a504af92f1aa294a185ca1620a4c8dd1a23243587b24c8b8a18b72465f89d94e19e294508ab1661f45f855a262322f88590e21653c5299224a6b9961a30ec2592921a5cc475193164143d9531113064ecc593d2da474a68d51d21ec949052ac4652309da3e29d6b2be23297845cc58b90ea0ec5991f32cb392350c324918b916b5848b9290c94348291d1aa5349793b1d28585585e97e4d986143494899351ba23a829c62466d8e7))))))
(br 168
(br 177
(k 8 36 0x1861ae9b882818a8f94d2f26ba1a2c2688bf2925ac6a8c928e57c1055e48397d30e654afaa656ca19732aa658ab0cb2229788899e5053b11f3a413730c868a19968890720a54d190d52e4988ad92516e51ca08ab2a666c6495f20a5ac9da2e11f0c34bc5b8c929a23c83953444c78bf27a57c5c935156414b313720e9584352b53c61cca97f2d651c8892516645c61895a828e8dd1ce13d41441c952aa464569351564a49285e8b72d65f4949532ca5348ea2224a8b93110722e688b91173a5231af13d3245f95524647c6e874a6e1ba8694f1a224a2fc57d2323a374264e91a26784ad192468b8e744c5c4bd9852ce6b4ac9132924ac53d2914948ca0853d655f4649531474749d8ad985282a68a0892aaa9a88ca1a0fa5249a90d252828dd1ce8588f8c31074c44ec88a3a4a4a090522e7188891909b966464c187b11a5b4a693b29e50c4d8cb0ae45c539864c4838e321a39cdb)
(br 189
(br 109
(k 3 5 0x48c53d111234148c8e7)
(br 113
(k 5 16 0x16a5696b29250c959412da5f49a891a3a374a692912345c55505)
(br 133
(k 7 24 0x4a54f29a5049a94708329e9b8d527623c508ad20e4bc8292b10511d25e9290d14746430d131254dc4949b897a324154f32c4f8958cb0ad25e1f51920a5648e88b246678162598ca0ca569490e2224418a11252e4204204c31552e4a493b2b23e8929192a66589788ca224689292b47430d0d11e15e4ed131372562229197726a4bcac99e23248d0510d41cd7092a8e57c979593a4738dd)
(k 8 33 0x5b8a510d33c5f97d2e621cac91f1aa5344d9371ae55453c4a47492f282a290d2aa56455a224d4434aa9314ec23e9dabe1aa83830c8695520e27c438b70ae2ac9a91f444b30a2a2e594b68b320e4ac9b8d52be564aa9352765345e9920c932c619414743a4dd0d526e4a48693513e4bc5594d1294446895911f45c5f8b7306554498dd414046a32889250652f4c494d19215cbc96b25e2dc9e89ba0a52445c32a3e4d54511756495816e51a8a2bd071491869d93108890241d1d056a325588f9054a447cd51d223e464b948c7384948fa4622228686a5223e8e833cbf2228b8a11113244789297241c748514469652fa33d5f0815dc839672c223a988a991e19e9584ada34dc50c5152953c2f4b946435c8e9ba39d13))))
(br 201
(br 109
(k 2 3 0x45c828e7)
(br 115
(k 1 0 0x0)
(br 113
(k 4 8 0x14d4d49892925645c828dd)
(br 101
(k 7 31 0xa982aa5aa3e6196526a62cb989329251ca79591722645090704ed1f21688a6e24a41c4587712633ca394d172564859aa21a8e88ea7a294474ab0af11d33d2b2620b542c619414a4444a092b29e584a694326e554859922824ec5051145c4f4949d21d2584a188fafa4f4868a1a224dc2b48ea4a222a78859115545c9074640a492a12a5ad0d2aa22c408991a2284534c923a2944da3e41c5b98311d24c30d352169d96716646505)
(k 8 32 0x45d110a996e918e924a16e5c85ca5223a6a8dd05b9ba8685a85aa1a3449794114a3743551d10d45c45893156678679171563754f12523a4348f88731e20c8895b28254c4f8bd1164ec4989b9562265994d14328251c9b93b1ba54cb6850d25534b2892a3a2aa4950d1255ac2f45796628e4ec6e94324d0b12522297886a0e182989ae15322222cb388f35cb08a72b653c868dd20e2cd0511f25e45caf95326a3a49496b1114645ad231294745ad0513d1722345f9351a25847493718a5345b89b2a635497b160c157d0d14726a5245b9312824648292f0a6354c593d2d6a78628609371265650d16e5ac5b5430c126e2946a96d2d43049496b29ec696517a57ca694119e21a8e88ea7a5246493515644c41486a2e1ae9189ba5e13547c8992316e6888ba622e53b1370b399e57cb59432ca6b8b9146232978b71aa45c7493542cc3)))))
(br 195
(br 81
(br 57
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0xe9)
(br 109
(k 2 2 0x8c8c3)
(k 8 30 0x2f46493129a4bc6a8a718a26c6b8538d514a2e4cb1564ac27d3b20e3a45989b8c911d464c314138c47c928e326a4f55507d1a2465050c327627c5f8d516e4ac55a1a19233c474cb26e534a089f25e47c588d12463a4838b31aa2326b88b9c62325c85596e1962dc7194a26e48cc31551534448b8d117248d3b0e920e4d89189d9a238d0511725219e899071724c46b8b313e3545b92b1568683216e4348988c90d15a658630b72f47488c93e2842dcb323a8584dcc308f9865f8a71a245c1dce90e92845285fa3a21a494919562cc44cc90bf19630c42d1d0bf4ac4d898abe2e4839231661a230c8b96e23a9781f4a1a1633d4f0c32868fa3219e68cc78772c25348f9071664ac658c335c42c8e868a462cd0514122e7187a2261868b8899ae3449592f23e294588c520e2ac6a8a69d226e45c89a1a2165988c892a6e44c26cbf2562643b8d5166658659422562c28c85d3242dce310b0d148c598e341491))))
(br 15
(k 8 36 0xcf1d2434839052162ac11330d5320e47c4c87732c9591717a1d25b8c91aa26e5f85e8b71925980ae5f8f61ac529670ee26c918e91ae27c1d98b20e2ac9588396e136598839961ae32d0507d1322dc618e942c8506591330c858ad1a23a4838619721ec558474cb21c41d0513e48c958b314a0b144c2a69b99641c5992b35c4ac5993614a5b96a1ae6e8898c1129214889c63f81907b15651c8e93b10d54ca097f29e47c9790b04e63c4f8772562cc748b718a344464b90d71363445c90b14e3a44f98635448c5ba2e1866484d47b0d663cb389f16641c5b92b22e2269d97e1d26e82ad2321623241cd114e37459a0a24a21a9d94f1ae41c8f8678c923a89864953286b392b166658899292222dc829c61e8314c336c73891)
(k 8 39 0x32c4dd131924bc8f8989aa2946890725627c304e31623a4628bd0cb0bd44cbf0e32dc38ca70a519e2dcab0cb12b2945b93b53c33c6a91348c59842ca696e26c8f93727a4ec9890d1562c4918cb10d3547497236c22e86886a324a44d93523a3446d86da0a2265589da1621a5c9231d261828667a264744952329e1868f85893e2a682865a0e2e42ace31664acd71ce14d4ac749ba1e8435292ee2845c96d2625349a9491325aca393d2be32c44d2523a4bc68917282172918a094d3143544ec9e92f2465dc98986a189b97a4ac494e916612b3a48696e2168385f941186294c90c314312645c3ea8a17a408651ae5549e92f13d4944a53111720e33c9189f2168e861a1a1862b4869728c88f92910d33c15d3b16e2fc6a88f15653c59a0a22e314478bf16e7186194f36c38c749ba39c5b)))
(br 9
(br 6
(k 8 26 0x888d518638c858e90bf43444c618e916641c71a6e21a5093d10b1c68e844d2521a55883871a226484c51d45c44caa8e35f42cc658811ae4745f49b11143468c6512f2e5190d72168285b8e937433c598c30be4bca18b725647c71a46186196bb86194a4c48e89b1aa1aa9d89f17224c538ab2161866b8749ba2768288389b0c6718cf0b719e918618b717e354354ad19e4bc689230b741c44ce911d22e354679961d26e85592341432c5589b38c2506187e2fc4784b1ae24c558b7172599162464ec8c9b639c5b)
(br 57
(br 96
(k 8 29 0x2861729292b27a4c49d89b929434898d11d22228f865a3a41c508d50d118682844cd71d29189786f13e44c8f88c99e1968292311e8b86588d20e648618e91662f48e8c911e5b8c511d38c22e578c317a6d82bcc31562945893b2262b4538bd1aa284474c90cb4ac838d116e3a442c618b926244cb30cb41444c9294325e41c958b723a3a52318a18a7189d8659866d87a16630c658c92624f4838b722e3448e8c50c32e435ca11aa22655856a763a44dc59a1a1ae42d0515538c4644d91736c910cb1c62cc4f8d119e29cbf1ce17e3a4dd)
(br 110
(k 1 1 0xe9)
(br 115
(k 1 0 0x0)
(br 231
(k 8 31 0x2164a4979492a64ac6890711f44c71871a2e29a445231254f44953510d17e988a09d21c629c658c51132fd1d1132226485690d28429c515171a25046196d19d4945c91f17d5dcaa92f12953c9e93121a18a8e8144c941d1912309942c6b8a71c6828919130bd2c28588cafa5544bd6d10b4ac464e9083a325c93d1192268b891a6a246718628e91c64d4c30d11c6828629071c69d88993d4c423244ccb18638c85a3a1861d2858ab22e2be5f8d120aa6833c508951945b96d2568683224a35c959492fa54c9e93523e434528b92524749888397e354af8e91c644c1868e9921c6434a71a21922ad171071a232c8b8931862faa193d0cb43430cd70c32cd190e32168285998f16e33c6a8e91c69187a2562cc508cb18a26cdb11924a23e97889ada54c9a94d27a23e8e93110722e9588b8ad4ec41ce91372328688b91338c2ac598c31aa3a49d8e323a9186b8e32168284d91736c91)
(k 7 20 0x25642c6b865a2626c558d512f444618a0a764142652311124a414588ab2cc5f48f9d2216464ad14326e4acb695520a8684a9c60cb20e92911091a3a8c885a6e38ca688c9d2222aa90514234430a38d412aa4dcb391332e5256d11d24a41d3d1292325689d8ab0ad42c8992b434251190bd42c889172da5348e8bf1194ac9d8469d223244c749554c457c445194342b4e30e32168292226e48cdb)))))
(br 45
(br 115
(k 1 0 0x0)
(br 69
(k 8 25 0xb909b3a4838cb22e314598d11422228690512336c48ce30e32fc4348e905142264978d14ec2e45590723a4348893b0d52fc5990512b38c53cdb0db1d238d230641965f9071d22b44691914e344508719328984ac899964a4558d51c664845d4324641c8894f1c64146785fa7642c4aca19ae21a5c80e51129248c568e91c641d131b65a8478e919e19e658d118a41c464838cb2dc3151723a2468280e5111364146296619e2b4869131324d46294216e4bc4789f19e414ab0c30c66d8659c616e44c718d532430c658b719e2e4598e32fc4dc858e923e5dc2ccbf26244c7195f0b741c434a127a1568e846a2e36c3445b8cf48c38cad923216828929132be554919052f4444408a13242f430d1316626c678e92162b441c8f12b4341c4b91b68c83211130c7486a97e2ac6284fa3a18c838839c6196438b920a0e92cd230bf4ec30c9b0ab1d25b856a161961c45688f1066b88599e36cb573c3a4dd)
(br 96
(k 6 25 0x8ba3244d0b27a2f48898b156196958932861d230ca696e41c6a88c92b47432c515193244a430d112cc3a424d0b2b62ad2314f1a2828618d71362ac6292b4ec6e86597e22e30cdb11f252474e3)
(k 8 28 0x1ae5ac858859964ac4a4619253a44652f20e2224348597728e53cb70e91968b855a0a22241c4f90529a5f89492b38c32c748e33542dcb592f20e20c71a761aa2fc5993b1c6a187493b21641c9312910b494888e912645c8e97d1922da4748693d12a2b5190e924a4a45b94317e354465170c31ec42d5f2b216e9d91d08f32442c930cb2326b84a04a4746a9422823a4ab0c915b444b30cb1a2828448ad38c30c898c913229c6891728250c42c930a13a442c89955494464aa93714e26c5f8d74ac444b315615a718858e3414910859863a4928cf0c335c32d130d723e4ed771134c44354312f41c0e2859130ee4d861926222599050ad23a7196a1d26e89d8859ae30c9a90522e38c8e8cf48d7512520a464db))))
(k 1 0 0x0))))
(br 69
(br 45
(br 115
(k 1 0 0x0)
(br 66
(k 6 16 0xc30c32e4558e914e20a6593108f45c32c91a26222474c50c321a284829661562ccc90e9374314659c6162286618cb19e41c828d51725f8db)
(br 90
(k 6 23 0x9291326241c86898a6e2e4ad98b1aa26c918ab10738c434dd15315630c918e34748286a8ad16e2e4688dd25e41c91a761d2858444c308f50cd70cb246678388b913612c55907126598db)
(br 12
(k 8 24 0x74888a1a44c8391714247444d5f1c636c44c6d8e348c474868d141414f23c9b94a314568b946445c898e33244dc858e923e5dc33cbf26241c7188393124a4d485a2621a5093d1b62768b82c51357c57c55a3a1d24446d8e323a9189d8db1c642d051251b633c9491d1ae2fcbb8b120a5e8898e322264835d772b648c9891d20e10252864a2622e33c8f05736c1c4b9465cf10b14a3a44d93d22e216464b926219e8688b97e2469d8859234742f44451913248c83a2610223c6a99227642d050c5262718db0343a4dd)
(k 8 24 0x11123e17e8992b22e42c42cc91112cc4dce911138c42d070c9282508db0e922236c7191d48c35c6d8e32168281946b17a1448390505130caa96d12b22635c8f12943441cb92624746da3219218aaf9492462c4528ad27a26e988a4a5226c858d11d22e435d250b12842dcbea1a2161f48691d2262fc47889a2e41c6d8b94642ac6d90b1c6828be90d2822fc6299d26a4f4828c9172aa81a1d26e84bd37252494a08e914257c718db0bf45c8e8748db1c6918508d141444cc91112da434828db22625e6493123a2b5190e937575)))))
(br 39
(br 115
(k 1 0 0x0)
(br 137
(k 5 12 0x5949a8cb27a474919251233a44c4b693d24a2b51f0c3434838dd)
(br 66
(k 5 15 0xd715621a61883ab24ec8e89d97e2565086190d4c4314c910b37447d050e948c4446e905252718db)
(k 8 24 0xcf0a64144989b15636c9191d21635c35cb31074c4648659c623a2ccbf14d2461625b8d51c6264748ab30c47c9298526a4f4959311c6aa886838a323a4569722464ec6791d14e17c6b8b3262314959170cb0cf42c871c611e648418e32fc32ca68588c94445e8991aa3a4c30a694a6d81a1d26e88c92b26e32c9e91f1aa19e8b91d2be1725f85f96624a465550cf284345052461866d89592338c38cc911d375750ab0e942c868bf1c621682871ab22169d8578e91c6888579b62225346593d1aa38c5e8991d2618619251964ac719ae17532c858e32468e874874a1641c5086aa1a19e559590a14ecaf88fa0a4c43a5230c51968e8c911d11f30cbf11720a71848cc336c0d0e93741910d15a47c628d120e186598e90c32fc5f45690d10d4ec8e8c925641c4d8c520a658435252322b4b910b37441c569c636cb5))))
(k 8 25 0x7187197e33c294cb0ab4ec48d1d20a0ad32c8e90b1662fc5b8c3464434b90db20a2c4598bf2846885c97a2864ac719ae1962fc8ca262322fc42cb91aa33c958d1119262748ab15336c48ce30e92f441ca18e335c2cc9191944c1908e9964d49b92925e4ac558c3246414858e31122f4c90bd1863246d98a19e29c7182356d27a658d710b2e42350d1aa22244c658e32fc2f46d98a1663a471a461ae32c5b8d51114646d9232b438c6590523242c91a3a123414d10db20a35c588b318a2fca10a114a1365f8a725644c748e31a222238cc50d110b464ad0a515a475230ad21a464b90e91c6a68599132ac6d8618e92264146d97a24a286888cb19e41cd70644648e9352464a497844a222f4a68d520a42cc973c738749ba398b5)))
(br 57
(br 96
(k 8 35 0x24633c5085897e30c688c520e2e46a8b71561862fc4d8ad256598e90c30b3464508d543457c3797f0f64bc8f8a52624ac6491720e344324cb16e29c5c8c327618a8e897aaa1ae508d51563a42cc88a1a1965f83e1864343d89b10d42d0515538c2cc6588f20e4ac4d90d22e6d88e882a7a4d4388b11aa4a45f88c8ba534318619ae27a598a49252f432cab11320a4d85f8bd2b432ce91432322fc9589b196868a19770c610b18cb315a2ac1c8b12761bc8f93544432c6188908a4ac5e8b113248c4f90b15a20a6886897e2ac6a8e92342325c8bf1d22f4b718a23a71848cb31c63144d92515a434db0644d435d251b61865589aac22c4718d51194a4495730bd1d24f54114124aaf88c94f23444d5517d2525c86ba9a24638d3b119284464c91254c432c8c8899ae31471a3a25226e858ab2268686b8cb09b42c6da0a25645c678e31aa2dc599052fc3d1ce20a3a4dd)
(br 110
(k 1 1 0xe9)
(br 186
(k 8 24 0x1f432d19222474434b111d4d4a68869071c63186a93623239cc50c51c626c858631bc29c5991e27a4348b94d23a38cb717a17a748a69052da4f48e9320b719645d3b2322ac6b90528648c858589c63a48d10d20a688949192b44a4a091118a41c868bf1662847395549454c919b6232324a08bd2463a49488e9865545593712b4344dc91a762cc73891a0a25220ea09231aa5347491719239c8291d42c6285389497a126748c52764351109538c514a992336c19113216464528b929a3548e8c517e30c50d171a21868f88fa7629a4652b08d3a4474898e92aa988af888a32868569c639c344858e34145147392336c91)
(br 115
(k 1 0 0x0)
(br 30
(k 7 23 0x949112da4ec469310d52629a96508d5344dd7d11f30c2f4be8a12523a54127a22638d170d522e44c5ea3a1c6444c90c343432c4794d16e3548392b19238cbf19d1452f4b690d24a2468e84da0e28a74864a7a2b46da3220e434d11231b638c6b8bd2168284352523e4ac7193112544c68aaa14f2ac5f8b31864bca7)
(k 8 28 0x32c8995a2e47486310b4ac9a9410d75349e8c92764742dcc51a221635d0710727c3446197e1863a4898b1156495171192263a5310c32cc4c4a49c626e4650d12522641c889412aa5f44956d10b4747188997e23a6485dd251294aca091d1968c874874a16a68958ab25e53842c74985464c30d54f44dc5392b24a868839a224a1968c94d1d248c6888ca1a38d171192161628691313226c559231d23448d0642cc344190b342c658e34142320c859a4626c869250cb45cdb16d2fa5949a91107497a5f45ca8228242c658c54743143154116655857d0b2d64f4ad12b1662fca18cf1ae44c3d8cb1d21c44c4ad46442c11e4aa82a6841c718cb4749e8bd32430c9b9251b63543ea1a15624ca197725e434a708e9864646d9171c615a918d5136286a08e923445c868d51d24d46d8c51ae29ca110721a688b592923245c8f89325e38d0508d11f4449793d1aa2b4bc9411d221a928d155425))))))
(k 8 34 0x2262265588c89342c9585c96e47ca685ba0e4c49e8d51923146e8d110b0b335d0d0b74ec314498dd4742dd1714e1665f8889231d24bc9b8b5afe26c2fcb730c5ac5b90b4141565688332e4bc6193114145ca497d27a1869a88999223e4ad1d0ad2cc8299624a4148c9b605f45c8991d2465f46e9c639c123444ab0d742c51ce913254c6889ba1a53c1ed4310b4ac648d50a7a165c4be8cf1aa324ac94d2ee4f4af93511e2cc889472465b92f23e17235d070a11363751d1234ec3151714e2224749291f1ba2e48693713e23c5690716e56c3589b282354bf06aa86554a09230c10d74a491a322644a4e925e4d42d68c885a1a5547492f444c309d8bf30c85a0a28644c9892f23e25ec792b0869868b94912f5f49e86aa6a10744d1d12f26a5990532c73830d23232494739b62624443154120a48c8e8dd38ddb)))))
(br 219
(br 81
(k 8 26 0xb3935089a768f885a8254c688e31134ac7485fa1a4f42fc8f93b2165052911d21a98851d250d194f30c85a2226c528e9060a223a51310b6bc83889a624f447ca99314bc495351a238d3714121650c948b924a3442269292b2fc9e8e919e4351712536c2262fc5b93125641c8e8a122e928619b61ae5588891d3544c4e912915a4bc8397220e6890b48c22e6143ea162465dcada8629eb69530a541c9e891a3a4c44949497727a65c41d7f067a52a78a292959c53d372622cd13094a3a54c44d4534653c62d651722dc4d955282958a18cf35c4ac88a1a28a6da32186161534b694729e688d511e2ac9490d0ca9ae2ac9b9412f2a991d14242c6786ba3236c45c8c88f2fe60caf94e2fc4bd6b16638d0514d1d26e8e7)
(br 69
(br 115
(k 1 0 0x0)
(br 90
(br 109
(k 1 0 0x0)
(br 51
(k 6 21 0x4bc528a686ba1a2650b262474315171921ae828d515a344918e913e1ae838859ba1965f861955246344538d717e47c478b1216324558dd44c2344d9c621a464b9)
(br 21
(k 6 20 0x45c748c3276474838a190d24a464ad8cf2d62ac4391d14a48c74a2222221a658e926256c8388f08f2c464a2628632c978ad2622948386199e6b8464c34141c44949911e3a4838ad1aa2dc648cf42c474dd0d520e414e3)
(br 45
(k 6 25 0x32c9789310e5ad1114145c838bba264d49898b25622264861a3a48c6e8ab06323a4d4e320a1d2858aa85eb121ac838931a2284288b92cc4ac8599e11e17a30d4320a41c569ae23a25e6b90726229c6e8d122645d3b)
(k 8 27 0x16e5f9864dc6a90514241c474b32163a4528d114e4ec286618bd35c2946a97217e4bc558c511e4c4298932562945c8bd1921864c8b715a354688688b73a42cc6ba0ee785988c9d234430cbf0bf1d241d131924dc8293b10b14330c959aeba88e9ba1866789e88c9374349a8afa3a26ea686aa0e306828ad32c3548390538c3446e8859ae44c5f84f9c62cc2dc9b246256678348a52ac2dc6790e25e32c9b97f2d62cc5f9312323168992516e354858e31d2618948a51aa5c86192f20e2dc678d11d229c5cc26513256294ad90711324c8282f32c325430d511330cbf11d2161c4868bd192414b311d374354839c6e78c19431923148b8ab13621a6192315a344748889ae29448d0517219e25e618b71d22c50b06521a4649b8c59963245c8ad1d241d130ad38c474dd5d443)))))
(br 66
(k 7 22 0x12521a4dc6a91d26232c74865a0a19e889130899564dc6793123e27c838a120a6b86799217232c4d9232fc534628bf2a64d46591f23a4349d905246344988aa8cb2468985590d1ae3148e8cf29a17e918a5444748869aa618749ba20e3748291138c45cdb)
(k 8 25 0x42c2e4888cb1d24f49a91326247c838e311131468a6e21a5082f4c319e354bf1b61d238c89a2e2226486592b474444749351b633c444718e945c44cd1216918c1861a4642c6d8e341415a5c8c5192226558bf19e24a6189b2c241c072859133a42ca9591d10d50c5699629e6da321d26e86495b2d62846a92f2765346792b12b38ca0892956172858e914141c4ac19e92a1641c7493111144c2fd1f19220e718c514e345371b623e41c254e31b611a5e92f1d233c6890b48c32c6a8951422ac5f96b27a2cc8398321638c888db4142e45e99d0d74449e93723e4744f8d119245c9188599e2fc4bc2e98628698889ac241c344989d22223249e90523a2b4cb14f36d190e937419))))
(br 57
(br 72
(br 109
(k 3 5 0x13126e45c73899)
(k 8 32 0x21633c49467a4622e64891932226538d114f1965b8648bd11a474c327622e48c8fa561967486b92325e47cd195314e5b4a79072763a4899311a29b84945995a2165c88c9964c4629071aa186464c90ab29c5f865a2e4ec3248ea56142748d116c42c30cb11aa2dd0d13b13242c478d520e26d411430f626c33c599961ae2e4c31aa1261ac5698920e45c4f8a116e3545ca1619619e89956232232648bd2aa95862a763a432c4dd0b14235c8989b9623550d304464898b6a4a26a8e895142524a6889a7a1968b8c51a22468f88c85ea4a47ca688e96e95889ac220e6a88ca8628223a8c8ad29a948859192e41f4469d22229d88c91d2aa9889586ba6e3550d5d42cc30cab1264344185f11e26c4f93127647c5391d0d744c628b71723448b8d51d223257c4791f27644c539551aa1f46899621a354a10cf2166486ba0e24644cbf19c25448cad38c474dd1ce1661869189922e2fc6a8a71ba38d05))
(br 30
(br 96
(k 7 19 0xa687d16d27a2f54f0ad2da1aa9e8bd1b6928b5a76226988718992264c47491a41444cd111116d4645c9252524d4ce85d0f62f4748e3262618315531862ac7390517e4a471a3a1a26e89b94f23e4ac9d9250f644c6e8bf1a28688c8c31aa314838bf1c62cc7394e11932c8e9051192e45f9231563a4738bd1b638d17)
(k 8 25 0x91a1629a495111112fc8396d27a1d28b8c911120e8e89289b9868689291317e38c7490d5ac42c5091d17ebc87194e20e2165b8cb1d224a5688e90d15a5393d1b68c83157d17a354988ad3125fc4bd2b28622ea688bada3a48d0c32321f45b52521a4f453aaa1d2464d10d71a24ec6d8e314e828749ba39c46445ce91a2474629071ba414738e30e34ec9ea820b917a2c461a162844648399231430d3b1362ac22e8ca2624a5046499e0cf4dce90cb222868619b62da718d10d11b638c85a0a2565acad89b20a2cc6197e18638c5c91916e1a2ad92b15f42c4d86b9561c66a8db16b1ae6783e8991869785b9d2918749ba39c2b0cb17e20a689411ae1664c8b90bf33c738748cb30c42c6192615a2cc4a89b1ba2e48995616e7182f90b25e23c5e89f19e1d2618e71c68b88b8e31723753b0c314a45cdb0719322f4619251423446d8b91ce628558a79862fc718b329c67))
(br 12
(k 8 25 0x57ca711141ca79351794c4978a7a6e37456d1f1ce22238c5ca8229a56c7498634456c55a0a1864dc2ad2b1ce868618cb22638c958829a253d3b03e85e9868c9070d728432d051aa28a7494d12917a5c83e89916e354588a12761eca68e92464d4ad1374346ea16246464db0b721615a2f5851864c448d1d12b63c475492c22164dc6b27a5345c98920e3545b5550c318a2fc68a6a21647442d6d10b534838d527a255410d528442c95a1a2466d8e74942fc204508952562646a9961ec689412762164d5050b748c32cab1413a4414db1ce38d17)
(br 109
(k 3 5 0x12520a4648b8e7)
(br 21
(k 7 26 0xca44d2517e29c4951716e3546497d23e38c888b918a41c74862a1a3440a6659071113a46b8c30c91c4868c50c32e468a32216464a110d23224668a0a1d26e86190b24a5f49a8e32565e49e8829a2375551ce1a24445f88f1aa41c4d92b1c63745346e9d24f541)
(k 8 26 0x11126e48caa93d10b1554dc8b913172928e91370e28684083ea2215a3885ea7a4c48691d464464929351ae5088693d232828e70e93744d45350521a39c6e9a222e2866190d13235c5e94d136132568a69a23747491a22223c6a8e91ba2168e89b11d41c8293b15538c9ea8223a464978b31a230c739231320f64ad2920a1ba2b48e9c63064ac30cb117a26c4c8e926a3750b08e90532c868b11a22f4748e71c68b8688e923a3245e8a127a2325c8dd22e39c5f8e35044649186ba824448390d14239caaa4aba8718ad11d4448c8e724a344c505697a554bf91f18a23c529311ba434748b920e2fc2fd13105186688e706b0f6162898bf33c504e31371866585b8cf19630d3b15b19e2166582c4cf44c8f8d520a63c988e32764ac6ea9e11932caf92321644c5586f25e23c4f8c30cb33c738e345c0c69d92b2262cc5f8e329c67))))))
(br 45
(br 115
(k 1 0 0x0)
(br 237
(k 8 38 0x123494599411424c4529532b250c4189315e1f4378478cf26c978929d22265c86ba9e1d253cb70b72648f8d51923144949591d1ae838dd0b52aa2a69b925166868869a218a8b8a716b1665f885a0a22e1aa889492fa4344453728e1554453b23a34650da70c92aabf89da6a226c5929068a4633cbb9475ac4652f10d2d65248c92f4142d66b8e930a2dca190d15e45d0b30c44c9b86aa4a2e2aa97715f47c2b54d27a2aa978b597729e4f49592f132598bf1922269a93111921a4d4a693d45c2fa89a3a2268390532c4444453522e41c8291d1ba71830d1120a464db)
(k 8 35 0x57c9d9612fe4bc479472561561bc4797a54ca19371062864d84bcd72cc2cd4f23e2dc0fa859721664c8d51923142e48994f1ae838dd1251ba50c9ba1a21a68862a2e216828a717e26226e97886a4a25e3d892ad647cbf89196e5344c8e91920b742cb590d25e8c8aa9aa2768b85b87b22e628bf30c23e8889ba524bca48aaa861434dcd512f5341ecbf27a4c4838899922269a8a793528a4f5171132568e897a0a6588292315330c9d9b614f5f444cad2da20e8e92b286374e3)))
(k 8 29 0x4957723a5cca395f26e33d0b2622325c8dd23e3148986150b256126679d22763745ba1a28233c9d859a86b58b9888a864ecc79472d657c9a93118a3748f8d52262dd4f10d3443a51710b4145389197e2160fa9785ba764c48695312f20a3d8a990b2768989d97228e48cab0b9354bf8859d26189792b13744c4dd0d129524a188caee21a55828a9a0f64ac6a97e4f4435310d541c44c948d53244dd35086a324d49ea2e21a9d895a3a25e4ec8f8b3414cb10713b4449591723a414558dd38c4ac919312326d8e7)))))
(br 81
(k 8 24 0xb38b313b54c4750b2864ac748b59c64a432c74892a522cc9a8e325623c9794f1112fc44c869ae3453710b2563a48996b2624ec508c921a38d17061a226d85e91d0a295356cb5979444504e916e36c36c5ca0e18644cd10b342d231450cb29e85855a3a23ac58a282f5a54a4858ab1965b48e8a1a7a252a78d1a6e2cd1316d2fa5546892f27a47432c85a2e52865a620a523a4bca78b92dd0716111133ca19ae15a4bc928b90fa2f4599551ae9588ea1a28a6da3209f18f3448b83daa636d232c24a44788fa1a13e36da31562a6858b31c6828958b71d26e8e7)
(br 57
(br 96
(br 110
(k 2 2 0x85913)
(br 115
(k 1 0 0x0)
(br 72
(k 8 27 0x13d29c9287d19e36c6a8618ba19e30d231375345589ea2e4144c845d1947435c5997a18645c2f4868ad4643288c8a62643e87113631436c8e8e918a2f4b71192fc4f4c891d0541949b9915e448c6187118a4ad550451362fd051191c62fc8294e0c88292521a688d1861a3229a4d4898bd4946a8379b64742566ba462ac32d170b30fa5f83293216635d050d71c62fc8294e26a264d110c4944c8bd19e21648cc31b641430ca71132fc38882a7617a4f8c513b2dc4f48294a1aa5c9311054745588e8ab20a33c52882a7a2b42dcbd21a4ac6da320f8928928c32528c8ad088a32149312f24d40a83e8ca2524c93d0b32324950d06f2ac434a71a221a4f51729a19e8e88690b1b6828718cb2fc5b0618b71f4a68bd1c66482687d17226c6286526a0746b8d51b62b48694207d2569284da320b49d8d12aa5f44653d20a23a30ca68b91745e8c550430c2b4bd16e414648bf2262c4558d51c63a48d)
(k 8 22 0x2fc1c45292b2626585d0cb464475350cf09a6b8ab092966414bd0713a435c8e8654442e43895a38c444db06f0fa23e3d8632562045e8b31b63449b0c30c3156328db2568682cd071864346d8e91c62f4b70db31432c4a8b113227c8689315a3445b86597e2ac6288b9c63547491a17242c8687d27a216928318a21865b86a8b72fc9883ea3a1aa3885e8b319630c718ab1944346d8a728436cc5088a9e5648e9312263143e94122e2fc8d1072226489192512f4749e93111e5848395521a1929585b97236d1910d34420e68895252464b695929e42c8e8994143d))))
(br 51
(br 98
(k 4 8 0xe313e2dc5e8db1a239c56cc3)
(br 72
(k 7 20 0x8e9964345c8711a24d430c528d12622e5371c61a25f85593623245c858ab25e5b8354b728444c6189315638c979353247386192322e47c71a0a1ae2b44785f14a4ec8b8b923a5e88b9b637438c5b94122e3444c8db0bf27c5592f1d23748d)
(k 8 26 0x18cb31924f4988ab14e344504e90cf4645c8d50b121a388869422324a85c8c32942cc5f93619e32c5f95a38c738dd0870fa2948e85d192264568b925e2f46e8e32dc2dc4c8c90e92c45e8e309b0e42891d28245c618ab0b72044484a8d21c64f8568d11d25291a24a45c569b619232c528ad25608e5e90523e20a688d520e142748b90cf16630c710659865f8e71c636c2165e8ab1c636c528e70be4d86590b22636c958e74346e89d8c321633c558e917a27c6d88fa5e3747196e0e24ac2b46517a5044c8dd0cb34432d131193a48d06449411c530e22644985b89912c265350b917a8c8359a22163193b04f8964ec5c98621630c498f62165586794325642caf9131ce8b8e309517a2b4db05696e2546f0b71661dc6b9131ce36c4494f1564d8a18bf1ae44c718b329c0e45b9413164bca185d11e354a48689322f46d8e92343d)))
(br 186
(k 8 26 0x12335ca08e31552c4568e911326c838a0a163448685052521a294748db26241c5f8d14dc4350512924a5c8828db28447c7198a1c6474c906594a5f44692b131474868d710d2e4628ad1b68c8e70e937444c719071b642c48c58a6e2ac474c911a3444ec8e8d1414554e90c927a4a4b09432fa1744a88d1d22b46da3209b11a5f4a6a464646d93b4441625390b2da44c6d92b43436c9d8e3314738749ba0c8978929ae2b45f852a864f4a691f0bf45c32cb71aa2165c8c51a219642d0713d11a748ad8cb2aa53474a5614d4453b11729e494749554c430c30d3722645d0d0d1216828569c626e4c4db1ce37491)
(br 72
(k 7 31 0x222344598ab17e05942c4a8b32863546891f32c2cc6596e0c641d3b0649969589b9d213223c628d119e32c5c9552563249e91f20e26c6a8b71254d474894a62156a687494a4ec314649192468e84a23223a6593d18a3449d8aa9192ce6151f1d26188c8b11aa2dd0d0c320e45ce31ba39c434918d720e24c7189b1ba8288890d26245cdb)
(br 30
(k 7 25 0x1173221722b52329a18a6185ba82284504cb11a2ac4757d1a224674889ada1d244d3d0e94c42dc65a1a226648d696b20e42c979492e25f432d1d27a34430c74a2e16e86874a568c88f93723217a85a0a24631445d3138c2229192f2564d4298a7262464838d120a4f486aaa24a17a6187b21a23c8b9b639c3a4dd)
(k 8 26 0x13d0494d718c9911e3546d8c51c620a658828e24c432c9291114954c4f97d25223c6a9071c68e85097d3a45cc5988598620e918d11563a49888b9b638cb70b91a24ac6d8bd2163a46289eafa564988c95340fa8891922e474a692b1c64146dada0498b24f47d1124c46a86a9422c4348950db1aa388979561d229848d0b2644646f119222be84ed115544948c94e344ad1432162c48996d1b64ad0d052a323248b9352921625f91d12a38c9890529a43438cc50e33542b4d11d2468e70e937447c9499523a5ac9192520e0d54950b1115e46888890b1d23445ca822fa24a5f8d12624bc8591d45c444a499222e4753d1291aa2c50d16d123444ce9072e25f49e88fa2e2228694f26224a8e85e9b634519056a163a4868db18a35c9a94225e464989251a248c9a93d55441c6d90b12346429d0d1c6828e70e937425))))))
(br 69
(br 51
(br 90
(k 8 28 0x5994317e2f45888f96e2ac478ad21627c979231a241c5c8d5256374464889d218a26ce310d08f44c978b922e47c4f86aa9e41c988951ae9288890b18a3a4838bf0bf2cc42cd70e91868b88e9ba2569884351120e3a456a2611a26ce310d1d25c80e1963a43550d2162166b897afe2b6a786aa621964788997e23a6e90720a186918659c627c5b12f1721566b92b23a3744f8bf0d538c2fd2312926e2b48594f0a63745093d26a8988b90723e27c9792b21637455a761aa38c4f8b325e35d3109442c658dd33c738db)
(k 7 19 0x20a50c4752325644c2b50b1921a235ccf0d738c4f85989b1725f8db0ab0be4bc598b11d2156678599121d24dc9913e618e70e937413b2dc48cb347c7188f0de2ac4752f10b1a22e4659ae19635ccf13e1ae26c5c97e36c42c5653724644c9e94d05147444d172762e44f8e321a618e70e9374190c31564348b9290c332c8e9230d74c448d050d738c43430c5f0fa8985b88698644c9b10713644c9790b1869d88c90d2e42dcdd1b639c85))
(br 45
(br 115
(k 1 0 0x0)
(br 66
(k 6 21 0x2b64ac948cb23a35464874a2e1ae2b50b0ab38c3149f11934432cb719e41430d3b0cb21a50c958c911e41c6a97e24a4a48c91d1c6918a18b31d241ca68cb2623545f97216e6e8db)
(br 90
(k 6 23 0x61917064a8a45ccb17253c9884f4c344c9a98b2462ac958839c621a6e8619231c68e90511f15a354979072569d86ea1615642ccf03d986222a19ae0822ac4c8a10d614483893172598db)
(br 12
(k 8 23 0x26e4bcaf8ab1ae44c858e328241c508cf1313a42fd1d11132432c64a2e1131d29293b23a45c71a4610219e3292511e2f42fd5527a4744f9070c32e435cab31628686a3223e38c85a0a2222fc8b8e91562e48290d05e9728588390e4ac2fccf14e22617e8b90720a658618bd19e414d70c512a7181a16e32c5151918a6d824a85a6e5047490726228444d1d1c636c2b433ce91b638d2303e942435050e33242da4f44094a254628b915a36d195d43a4dd)
(k 8 22 0x2224dc6a90b1d24c48991d19238c2fc64a2e21683820ea0a4a4ec8e8c922e38d230c52165088592f1455f4b68bf12f45caa93d20e53c8693123a8c86190b1c64650508ca162c4438b3192474898e30e32ac5389f0cb33c38d052760bd44ca18e335c26c678b71aa2e4bf0b5a224ec688cf2462e46a8659c642c4dce930c0d0a50d52bc839532322ac478e336c3a4dd10d14d444748b726a5f46791d0bf5042fd1720e38c508db0e922636c71a461a236d05113324294be91d0ba434628b915a36d190e937575)))))
(br 33
(br 115
(k 1 0 0x0)
(br 66
(k 6 23 0xbd35ca69351a22229b9311aa4348b88c99647c294c911138c38c9f1432dc679050e922641c8ea4619e23c5b90720a48c5c8d52fc32c868b91564dc83a7616e6e8db)
(br 90
(k 7 25 0x2b64dc9186595b16223d1308f2f432cc910d192a1865a561964accf0cb41430d0b10b3745588990d20e2e4989052cc4148391738c0e226c8299638c9184b13e33c558b310b1d2438898cb19b4ec918e913e38cc30811aa5c81a0cb22ea294f2b64ac5c888a763248295324642c558b317e1aa4ec749862569885f8bb9963a48393144c204e3119256344cf11d375750c313732c9789f1324146e90715a6b8db)
(br 12
(k 8 24 0x2fc62a22474508c922e20ea08b71114ec558a09d236c3a46ba162164acb6955434284838d716642c718db41444c6b894aee5b49792320a4f48b8bf21a4c44951d29e41c6da321962cc4d8e326223c679130be1f426ca713e0d51f4a109b2b45585688d29a474a51052163448392528633cd712915633c6a92320a232928bf2f45542f5192e44ac898d71868685589b36c0d1371453a48e8a126234442d0d1b638c0fa508a9a1a8282b4bf26e898719920d11d2528c917e434628b915a36d195d43a4dd)
(k 8 21 0xcb12544c9b8db15624a858e910b18a494a08a51d28888ba7a15a5089490b43400c3585111e2dc568db1d241d1911f0a148c858e34142b4494c31aa3a4b911f2464649593124a4d44153d5543245b8bf14a38c4d9230e32ac42ccf2b24ec42d0510b156414388c520e38cd70bd14a42d1d10b19e38c8711936c44c858b911332c6d82b9d22ac444e30e9354c30344dc85857a462fc9888714a32415e32a262823e8c891d1c4314474a515a8c87190b06333cd70db2322946b94226e464a094d26c4648684398a2b46a8d11d22ac7191a1a248c6d8bd1c68285e90d1d25c86a92b15a434bc93d262495555d43a4dd)))))
(k 1 0 0x0))))
(br 45
(k 8 34 0x1a32ce14d4310633cd71564c4a991f0d744c6293b1922e46a9071321065b88590719e3549b9313a46885b8ab16686885a9e1d28b8a71172fc42d0511d252504689172464642e54d1234943452f1115ac2dc97a162d67498622645caf955222252be8ad113344a49372b62329788697d42c44d1d11d21a1ae859132be226a782e54149454d3716429a8b92f2564a83e91d2cc42d07153414cb1133164ec959051ba7188293b2464c4db1ce08588f2f4d710b2044f8572a63a435cb918a3246a8a799e4c49d8194b347442c898a499e4f49d9312ac6e8d11132568685ba2e29c1ec5996b2fc42d0512315b44c2a68997e264a68b71133145dd0d1414ec688ab25e45c35c5594921a8284f8632228588590d2e41172fd1f3544a4ac9d261829ea19132628b94931e41cad9671674dc2ac678c94ac50c97aaa186474b30c3414cb11f13b41c9491720a374e3061a224148c9b639ddb)
(k 7 31 0xb3126324465232b25349a9370de33c41ce923a3750b10b26e3a5110ab4344ad4f10b1ae898d112b25e2dc55ab628233c868dd5ac48d050ab4ec5aca70ab45c2ccbf04fa162a63d96b17217e8e94d1d2354558c51a22328293d21a45c2dd3b11347cc30b594f45c9595531e22eaf9670c32cc5253711735426e8999225e8e93b20a658b59131234445592925645c828dd38c494919312326d8e7))))))))))
(br 189
(br 109
(k 4 13 0xb88cf29ea194d2be51c9d9952a645c828e7)
(br 133
(k 8 37 0x46a2e65a32644cd97d2ca27c9b9852b623c6e8e72aa57c4c8b72e65c432d5923a41ca39531614ec45d4d082a9a4654116b1165692325221a48ca0a5e16b1850a330c65a324d4cda6e5dca984d5192b6534c49532e663cafa8e654df9711854ec35d2f24641caa8aa96e4a51112335459c979d216614125e659492c2564c584e9562f4c316228e748b9a3a4ec17229a562be51d550615292b68ca264342be6198521a2bcc58b111e9b89b877354464ad0b10b72bca111348c16e5ca0e04753cbb94d2be564919492aa2462f8618de60c5b49f1994641c4608cb12630848c932bc15e9192f41c24c7b07b20c478918c32c2899ae39d25)
(br 113
(k 6 19 0x222274bc98913123a9296113b53413a88a862844ec92a0e1135249bafa2624956d05aa4a4c44956d55444c8ea6a22e9588ba522aa4c54110741450cdd)
(br 137
(k 7 22 0x9899652431450d231654dcaf8d196b4ec5a56d312888bd0518b30c326d5f13213b48d1732e4ac6596d2ce53c62a4a12548c6194f27a4acbc9495545645a4c92aab085ea0e3a4474dd11122e374918afac29a8a78b4a5229e56c2f58949448d531234f49888b96126aa184a4cf1ac6252b14359448d1d11165c57d5506199e186a7864a2eb38d19234dc8388b9728c8e7)
(br 145
(k 7 24 0x5b92f18255440a0a46410230cd723a0bf205190c1132345070d72942c51f0c315c648234a32dc1666b95a1ae5544599e0b72cc535374c44c46191920e4749d44449450d19316474444d72764f49594924c2948e9d22325c4ac93124a5c88895f28249529107354444af8991823549592f16e3a4ab04957d3446489d17a5ac2fd4d19e4ac458ab20a284738d545c5fd35)
(k 8 35 0x47ca9865a3a828bd1ba4c48c9430cb3a4928494b99a347c4f92f1264c4ad91929e2cc3254344432cd706a94332d3705a937444828dd33c09f5345288d2fa62c9e9712ca3249a91d16b46498a6e554af9952f25645554114e2fc5c8d520a54ca79292b63a4c311f25628cbe92924a344088986658cf0fa294b382b9462844d4d10c331447888a1a4942fcbd01d4ac8fa8627c43a322568e8829311463149292b2dc5c8628b7232a08dd2be8b8e710d23a314414cf0c62565b9291374449289b1ce1854ecc31aa23230d1712556c4acb312f54cab))))))
(br 195
(br 81
(br 109
(k 3 5 0x9591720e49426d3b)
(br 45
(k 8 32 0x6b96d17e57c5ad3544447844c9da22494cf1373a4978b3256226648b90d741c3a4b70b72ac6a85586bb36564838d517e33c59a0a07d4ec5f8d73365aca795f19251c478ab2a64749893d182524568b316e4948392b3144c49193b2d6414949252564bc55a2e20a6e8e70bf1ba26ce3027d3b444ac93d24a4c4a992f23245c8292b1ba2fc4d8b716633c73a1a2e64d450d1927a474929551174bc9b95b2822cc28437a56354828679362e4839961434944653523a48c4352f1414ac948378cf2dc748630e927c27d071ba39d0b)
(br 57
(br 30
(k 6 25 0x4dccb2524342950b24a2f43d92b0bd14a314b71aa3a450c91a0e19e8989195a1aa5086194e2cc2e41ecc320e19e8997e0c332c4acbf1666488988d18a30c748b72ac2866190535c3a4dd1ce18a2dce3)
(br 18
(k 7 22 0x44c658c91861968f89da8235c6a92f18f48c32d2b16e2cc838dd1ce16e276618b34142346e9c626a3145b9562564946a8b117a18c838b30b32dc8e8e918637473a160ee2cc41cb717e324738dd1ae2ac8687b1c64f8659052822f48c92b14248c588b916e2ac1bd0b1c639d17)
(br 12
(k 7 25 0x1232dc9891d18a4dc33ce913b1aa6592f0ee2ac33cd70cf24a26491a26226478858b74ac8f89590b1192dc6ba9e26e718468e332420e5b8cb1925986b9ba0cf4ec928c91aa27c5b8e32fc7386582f90529e2e49e98b1ce57cb094947c9884b2525ac919190ee2ac5e8434cb42c6b8e930c4643254325626c588d520a35c718b31ce1aca7)
(k 8 27 0xcb26e41441cb71d247c27cb30b728445cc90cb30c2dc8c8c324a2cc6890513e41cbf0c335c234e31051a23a492932374738504cb1ae558324cb0ad33c5b9052463a46e83e96635c2cc678bf13232c6ba4a19644c5c8d7166434d10cf1ec494ab1c60c633c6888f26a47c6a93616e38c6f1ce22213e9d8e916e2ac85986098658e31862cc7394e22e43432d052564945589f0ab2dc5e8c51d2136598679ae24a4c867a3a26e7184f5173246e89d8c916638c8f90713e5f8e71112763a44650b16e6188c89b1624148685f14241c628b91564949488c96e48c7485b96647427ce31ba19626e8991f2561c45b8b313e41cbf0cf18a1f4929ae39c1ec9d90b30c130cb1c630c598e729c79))))
(br 60
(k 8 26 0x4453b07b3445349b1724945b86b2562ac6286ba0e2265986a9d214e33d0d12f0c545c9295323241495907166658464cb21a4ac9292920e2dc598499d24750b11d02d5b4e30e9374738888688d718a4a4a48b94ec35d252321ac4d90716e4ac26ce91ba16e26ce30c3172464958dd4147384d8e71922f4b311719e39c5b8739368689a93120a1c48c8ad21a3145999626a3145b95623244c8691114a41c41c9f2520fa7491d1ba39d0b09444c3453b24a10e8c88f17226c9583e9d22cc30ccb1aa3247389195f2323550511d3146e85e862986284a48b71ba5046489b1724ac829251ceb68678d71968686585891a4d4738b72ac414b68dd38c20e44c8697230c7487493e23432cad23a2cc6e8e742c3d)
(k 8 34 0x10b22624a91907156434414a1a3245c958bd1d217a598a11aa196648dd0d52fc44c2c4d714a374538b322e2fc5c89d9861862cc5c8dd42c30c7b12b1865596a0ab2264ac3e8b9166494b53142d4918bf1665b85a9771ba71842c869071661d4948a559c7194723e48c438b11aa4ac3b8c326c738b691f0d130c52886a9a21a8e90511e2845392525e0b133cad1563747490710d2e433cbd0cf1ac8b92b1aa3245984753b1aa45c828ad0cf494359072fc0e26188f1723744d9311565fcb094915a4ac9790724a2ccc513123e2328e84351923a8b94924a29c4dd411174148388ca563545999639c41420d172224348e8c51ba51c5f84b1565b8af8cf21a4ac588a11aa1725b92325e25eac89f10517a8386595a2cc748a6a5237473a1614a35c6e9c61e891)))))
(br 69
(br 186
(br 48
(k 6 19 0x5b9251c62b4748c5061a76624a09053662944ecb71aa38c91a220e24346493d474475351b639c4446590713550c6d90d1d22b5190e9374294588c31d22ac828d519248c978cf1ce3750b)
(br 57
(k 8 36 0x10b0c3464918ab17a29c748cf1072866b89d97e1968b855a26196648dd1ce2163147393114e35c5f8ab16619e65883a2623a41489925132314710b74a444c8f10b2b46a86e9d22525c54910b186414529191663a4918d54441910b1024a4be91126e47c4a87b29a232658659d21d26793d0ba1968e88d1322b448cd514e2f45585598a10715a859ae23e4acbf0bf45c1025ea2611144c828991622f432d1d186294918d5324738749ba1288889da0a374898e734450c44d1138c1928c8631363147392324a508db)
(br 39
(k 8 29 0xbd172434a6832a8639c195192aa4f4324858711f436ca10868b91ce8c92a0e2354478e926c464ad0e93744ac618bf24639c1f4c90b32ac32d1717a2166e96e12b35c6593b226232619170e919e559430c348c32cc91c636c738598c31aa38cbf0e93743545289927a4742e8b117a51c558ad24639c648859ba5b83220a4bca1886a4a54cca9311864a4a393d2762322e83e92929a47c82afa1968e874a461d25e88f8e91ae3187495608f4648596d1ce898a6a6a2b4434dd1c636cb50b3106344838e923e29c5f8d713b30c918e71052764d4cb11115a48c838e944c41c89861a1a3a54310b0c34445289b0e25249a94329a3556d1c61366d93a232504b68bd27a534648e321a4dc6d8e73144bc3885fa2244c918e315a3548d)
(k 8 31 0x5ca161bc9786b11e374618411d233c494d70a229c5688c8e244c5f8e70c35242c4b311320e3246a9174c44bc73905344414678d511345ccb0b138c4dc3a50b15632444cb325e414659231c6355111131c65088b91320e414679231ce1325988999638c30c898e320a468a691d24a33c738d5186cb85993b226234a18e35b446483a7a2b43a4dd0c325650c838ad43435c35cc329e4bc678dd1ce8583212330c33d0b10b41c4c8ad11e35474861a2628444cc914e18635cab09b10e44c6b8bf19e25e61996374738889c64e8524b71d22e48e8a715a1866b8dd16233c7386a97e28250ccb0289862f4648dd13639d1312f1962cca192320e42c6e8ad172354711c619e38c6a94228644c599a25a8db))))
(br 6
(br 48
(k 7 20 0x1050c34444dd1324628274844d6d38c2352921a25e33c919071364ac9e8a119226e868e31d2a18658e32464f48687120a8b8899054d42b4db065a2e2226d8ad24644c74a3239c3a4dd11910e13e748ab14f14c41d2f2be16e91971113324869051aa284294cf1ba39d0b)
(br 39
(k 8 33 0x19e2fc6492921a45c6291d24616e2585f29e35c438b926a17211e648bd14e285131ce1868285ba7635430c30d131aa33c86936196498dd0b72ac30c5f8d720a2ac8d0c32263a46a8a717e24c6792318c41414c4395f4646a93719248c508cf1ce3750b10517e1724188898618a8589314e2325983a5194c442ca10c325647cd710b32430c6b9562166e874a4607b30c658e944c7393a1361966288d38c4649b8c919e4f42985d29a4149d92512629c918b91a23744d92b11e41c568d51193a430c748d12dc3548997e39c4448993527626c8e99724a33c628931112324d44ca8641c6a996136234e32d44649b8e736c23ea186190d4645385ba5624c50849a0a2344acab136196838619052cc2e45991d106264af8d526e284aa8a19ae3a467a16166648859ba26a0bd30c4d8b350c9597e11130c7488f15a3744d8a71422e4648bd20e898e70e922639d231431367189b91736c19)
(k 8 25 0x619022b46e90d1233a4678d72262fc538e710720a2268b9962263a4ab1192c24347396638c4341c4ad23a2f46e88d1c6354b10e920a374568c51ce48ca19a20e23a45b91d14e16e628a519e0a66588992321c32cc920a2265f8d51c68888990b1c65085b8bf21a2844788c972494838cf1aa2b444ce90cf17e8e85b8cf2ac30c870e93745385290715a6b8e711318641c8691720a33ccb0c51367183224a20ea19b619e2cc6b8bf25623c6a8e90b11d28986b8bf19e6886a9423245388e8d520e45c5b8b920a2fc679961d26e8e70c310e35cab1110a2718929b64e86a85696e2bc898929d237430cd70c34142dd2314e192444828c52cc2fc9319e39c464648d520e4ac8e90519e45ccb09916e23c748d5246318978b72ac26ce30959962dc4d8b125e3548d1310ad464828cb1ba9a8658b31ce414679a236cb5)))
(br 48
(k 7 26 0x88a8222233ca1885a82524989131aa3a42cd071c69b864abe22647cbf1111c64f4a1a2e23a4d88b9134d445d291b61ae474718db2825086496e15f44c838e32164d52311123e4ac918e31b68286592b0b742c4454320e49441cdb0b72b474a3239c3a4dd)
(br 45
(k 8 29 0x8589b25e41c6188994332c918b31aa38c7487395a20a38c858cf166374868ad2843a48e8a511a4142b50d1ba354719622e235c2042b8ab21c82874a462fc478d51c68886189919633c478e924a2b4738dd34430cdb1112862ac9590b10d564928932924a41868894944c30d3119e354838859422cc47ce908398a26ce316126245c68a6a36c30c8890b1922844693522e38d2313b15642c918db1c68284a513172434958ad11142c9290726e4148f92319e3a445c6791e36d191ce1d26e84a0bf27c528b71963a45688c8bf2cc508a719e2e433cd71114146e844cc323a33c8ba4620e3146b8cf15a3750b0c310e35cab1ce256718929b64e8be8b725e4944d9071132645988f15a35430ce90b72163a46786314e234930d538c7382051114a49421d1712b2646a90520e2dc6799636cb5)
(br 9
(k 7 27 0x624578c31c6344748db17242c528d70b31ae38cab0cb28689838c95aee264558b11a22b42c91a26c44cb4a6a22e32529071192508648399868f85fa0e09da3e33d1123a4949594926223c838d511f3a4718db4dc4a48f93b12930cc18e31b6828678c321645c9a91d1c6918749ba2562b49b8e92fe4c49185f11e16e8390d23e62c62d051921d267861ab6186899170c32fc5cca191326e4f4568b920e658db464738b5)
(br 39
(br 60
(k 6 17 0x232234828db24a35c95861a7a2e436c32cb915648d170e9474234e30991922ac568e744c30c748b12f438cdd12b2862c4738db4344dc8c8cf1d24341687b22e48c6488d1ce3750b)
(k 8 23 0x1972262269a93710d4ac30c86a861d241d231230c944c959411d2c48749ba39c26ce30c322e3549b8a71262fc6794324638c6308f1d241c6596117d50c4d8b925641486a3217e4ec958e328633c6a8e712b45c4ac65a5eb68628e921a35c508cf1ce3750b1371ce6d8889230cb38c9e90d26e26c948e932e36c3a46b90d42c42d3511f2164a4918db1c68283249191f11e2fd111424349e92544c564889411c642c918e94742165b8cb20e50c6792311e3a4568db464738749ba128618a19961865f8ad26e136748889a22845385c9372cc2842dd2b10e9882fcc344c2b4839ae21644cc910b37430c438d72ac41c89a4639c41c479c626e6d93a19542c4645d08c9863a46e9311c442c9311f26c465610858e22cc7728e1322c464a561a22224a4749863251315625e2646a8e9111434630bf1ae2b48d02fa224bc5690724a4acc509b2163a4838c5262584a38ab2dc3a461a4639c50c469c636cb5))
(k 8 28 0x2825348e91922623c38897a8616ea49291192b4718d51193a441c718b323e434508cf21639d25091a2e41c7188ba263149aa622864dc8f8cb16e4d48b91310b5c4df89ba5e50441d230cb4ec828bf1aa26271a221234448c8b91ae54c4d895a0a4346294727644c739a22a66d88c92519e48c478d51d229c8f87498645c5f9131ce2cc35ca112520e414388ad1d265841d1925e2b450a1a1427189a94321a234629195242329588ba1647c738e3584464869352261968ba622e2262232858b7246618e919e41c4649b88714e294569964144ecbf1aa38d1110505f30ccb8d719e44c6e8e73444ecdb094444748b115a2dc9191305f2cc4f8858a535c868869921ae8e84994e0de5583e9c61866d8e70b715a3548397e16e32c6d8d51d26781f4b71364446a9351ae39c679431b6478749ba3c8b5)))))))
(br 57
(br 96
(br 109
(k 2 2 0x4dc4ad19)
(br 48
(k 7 30 0x9591220c3189513b29430cb913e1563b86791e2845389b95a2fc324b0a262c450cb6a3e232434949661a29a88690526c44d2317a2da74859a0e2b642c8686b2561669289b2c223c8395517e414658a135c6288c8d120e3a4478c917e2f4b71ce29218a8e96d38c3a4dd)
(br 12
(k 7 18 0x47d190c348c45d132761a22c47499e20a4349f0d718c32c64a5616229cbf09f24621cb31ce1ba558c50c538c2526790517e354719362224148b8c32764345e8dd2dc4dc9d94714757c5989ba2648c318c513e2c24c92b0b94bc8b8e91ba39d0b)
(k 8 32 0x1172224ec568710ea14a6792b0d72c41c8b324a35448cab14d41444d3d0c32f44650d142196294c91ba19e32cbf1ce1962e4959292323a46893d24a13e5e858a0e1c46a865a2e4342ccc91421ae4ed050cb1d244cab1ba1965f8e704c2cc07e8587b2866b8c622e33c6b9132be23286849a4a5045586b81998691842ccb0cb45c8390d1aa0e86aaaa1c44ad0509317c2e53b14223a1f4c91ba2325f84f8c317e598e716c30c5c90722e3545287b2762ac498e917a2fc8e96e19e30c658ab23439cc50cf16e32c3b90d20a2cc6893616e284e30928a7156345130ab4341628993641c6a865986374738a9923232828c50cb19e1f49585f25e45c618e919237473a162da234e313716248caa94916e2e46293d25e45c839051234c45593b098a5e958e90cb4344dd130cb23c32c59a3e14e31474a3a28442cc91ba354738678cb2fc26ce304c79))))
(br 186
(br 109
(k 3 4 0x1ce38c61953)
(br 12
(k 7 24 0x1312862564ecaf9051265b8b108d2ac5e8a717235c4d92315a3a4415071ba39c41c829662226285e86599e2ac6e8e91422e4838e744c254508dd38c48c1dc50d67494a997126a41448d4d21a1868e8a6a5614a8b862888986978d51d23750b)
(br 48
(k 7 27 0x11326a5dc5993129a554a09532464ac9788f92b434a189b11e2b47490716e3544ec8c91328648d171ce21a6e89a92312626c6e95320e46441d2b414294435192b24a43d92523a29a4c88997a24a464ad1aa24a8b88c9d23750b14d23a374e3)
(br 78
(br 113
(k 2 2 0x6e8a1)
(br 15
(k 7 18 0xb31ae45c7386a98621aa18619a20f69d88c821c41444408a723e3544450518614a689961962dc478bf1a23746a92323444c8e8dd1ce48c9287b292464858e216215a659130de2ac748dd24c2e64d4869430c653d0b2262fc538d10ee374739051052cc9b0c91aa44ca1)
(k 8 31 0x82996208e92322fc5c92928630c32c538e9156234828dd20447c2293d5843a5710e92c432d310451564652b0ab1ae41c5c8bf14432c8315a19630cd10c313e3885694211932c9b8bf14227c588bd1ae39c918ad04445c44494a764ac5f06a956a4832d2b28617a919131423447396619642c929230cb47c838e74bc2e4658a12222f4688e918633c738dd17e498928a6a82354688bf1ba39c829360e94dc648c513e144948d523e2f4838b90a52dc45d1920a374538d71ce2fc598888e948c3148c98613544cd1058986226648d520e39c59a8623e20ca19134ec1ae2b50b27630c559260ca4643188d1561dc6a8a71a2374739051664d85b9132845b0aca4a44ca192f22e4a46492327a524988a11552da50c959172be2850d095a165984ad0d23e828839d239c434dd12502f996858b320a4dc6791f0cf44c8892320e39c748ad46425)))
(k 8 30 0x444929611621a29a93127647c9794d1563544651d1194ac2b4e90c92be8685b51121a355551ce1a235c8ca0a24a4647490521a39c9b06598635c8f89b16224a4c88c95a2845c88598a186538d51d216e434bf119246a08e71232324ed0510534416e57ccb17a2c4918e72268b82621a21a888e720a4f45e865a3a25e9d92315a17e6a8e91052223a49910b2621728991727a4345f8e7142928b6216414658bf1ae44d0711d38c3a4dd064a324a4b595323a23a958ad1d24bcb99551055047393716d26a8885b95626c6e888a4627650c9f1431564bc6b92318c415070ab0e748cb30cb2866288c8c523e4aca19312464a44d8b917a29c6b8ad1d2284838e744c2844c8b915a2c45587118a2cc73a4a23a5346e9c61322566589f1362c4838d51d22b4b094f26a21a9789b9232324bc4f9590de2c4569612aa43473a4a24a8b8dd42c25)))))
(k 8 32 0x20a48c649472324c49e9352be50c4ad6b26e33c979291ae53c5584c9661414644dc9a9830fe59c9d95f4749788ca5233c91a1623a6e8bca3e0e923a5b4992c24f4989192f238d1311343448c8c8e915e26c9d885a2647c42ca0a5631424c7496e3468687492319617a6b9722468389591928448d491aa38d251ce14a4ecdb12b1922f49489f1c644c9a93719e5f8678b714a5f49491d2825349289f12a24a718b117a1965c84a9563549791f246374738db45c14f23e9b8659920728ca225649488596e5344c8db12f23a2cc4c92954c42d410bf1ec918a18b135c48ce30b91c66a8bd12f3a4c308b9962c44dcc30cb2fc509231ae2dc45d2b20e23e828c511114330cb310526c6e8e734432c898ab2564142acd71c639ca7)))
(br 213
(br 96
(k 7 33 0x2625249e92522e57c4989eb1227c978a712f2b4aa88ea7615a558619a23145c865a821069585596e23a74865a0e354474be93d29a45c568c94a426cbf0c3156314af89b16e4f4a092b23e4a4b30e937442c4ecc34147384997d2be1ec61859ab62849293b22e35455a4611d60c948a138c464db)
(k 8 25 0x3a465891a2e196868959264a45588ea7626c4a48b91d2a65545995b27648c8394344c6e8e70c30b74ed0518520a2ce9492f12930c4dd1d12b45c9a8c1a4a22e4dc33d8544c2dc61a46106bb8dd42c2748996d29a4746e9c619648c7491d27a5249498b1364ac2cd0712b41441c7b12b4342464d4c345c1ac9592622e5086595625e16d445434ec2228b93b26e48c9592927a2228e92517a2224c868ccb25648cc911923c838e91554342b49b1ba39d1312511333c4d48ca9e4ecaf8631ae27c6191725e1063d8869372ac9486ba0a282498959195dc4ec95992232918dd1ce8588b97d22641c8291d1ba7181a14a4ecdb))
(br 237
(br 109
(k 2 3 0x4649b925)
(br 96
(k 7 23 0x6488890b25e1ec9d986314558cf15a3745f4e91112643a51d0cf1669288f8cf0631ec4d88f93e4ac5994f0bd41cbf88f35c6a867a2e0c930caf89b2265386788ea1610264941119624af8b92aa4948290732c73844cc919e32cbf1231255b4e3)
(k 8 24 0x25617e33c4c8599d2898b6a7645c869050be59c13750d112d657c4c93d2462acc589b0a64bc749862842cc57cab20e2e46a8c5494192959432b259caf9372aa3545c90720a658e710512b48c838bf19653ca39172765b89b94318357c9792916736e89892a46226a792b12f45c2dd531ba39d0b12927650c919c616e2761868f92f21a2dc49a2226c56882a5623c6a8619d24944ec8c88f24a24688a2e2b65545c91d10d4ac8299624632d071252322b4658b91662327488ea0e19e5589ba1a2844c446aaa17e33cc91ba39d1308314f2dc4f8931d21d24bc4d98611932c7491733c6e8e742c276b69432467181a12330c30ce91ce2cc4650d11131445ccb15b262535431051968388c855a6e48c9592917a4f48e9251193a448d0715f4343245eaaa37473a261774948c95f25e3542d4ad0d747444d291d23362763e9532b229ec291733c6e8e742c3746294338d75)))
(br 96
(k 7 24 0x9492319e2c28988f10b4bc3d89314e1565685b9d247453d071ba314216498b312330cd712b45c46457cd726e2645393d22e3254311f1194ac2ad352b24745052f10b4dc5c92520a41ccb1aa16632cbf1ce12544483893142718598c51c62b4db)
(k 8 26 0xb90ad35c479131d24dc6a91f166324628dd12516686885a0a20a2dc679a2166a791714e22245cbf07b2464bc6a8e930c54ca192b24a57c68d1f27a5048e88891d4bc4ad370d52e45990712b414cb1ce25650cdb0b72be4ac919431ba71874859a0e44c56ccf1ba47c2b48c9110e2344d710b41442d0d049a1644d4f0dd0c544c7b22e29c2cc588c916e354bf1191d24bc2dd0d27a354c310b2263a49e90d23a31e8c8bf10b4ac50d1715525647c0e91d25e648a196641c4ad0532c7384ecc319e32cdb1071962dc629431ba7181a126186918e912543448d1718a25645ccb11750c2cc4f8930be53cad93b41c2348f8bf11748c9596d26e4d4a188398a37473a2631626e678871aa5c49198f1864bc4f827cb924c33c6312b3a44ac2390754c30ca98932268b8dd1ce858b69072fa5348e8dd38c294618af36d75)))))))
(br 207
(br 81
(k 8 32 0x49426c628c926e2cc4f92f11e47c2fcb74444ad0d1aa21c2c5070b742c2cce909297e9485b94a16e2fcb911d3743448391725617a898c50cf09b23a9192b26e4a44797e16a6490d091a165ca322ac494589a308892344cbb94d23ab594125e16a558c51722944f8b329e41cd70ada4657c8c94134645c9d8dd21682848cd11ba3a44f8c526e1dc6f09297e53851c44d530de1fc8c94f26a8899b2d62ac44cd713763c44c7727a33c748b90bf172948d5035d1d1aa2e4a6b6e4ec5b93531e9185b91941450c9f13520a9789d94345c33d0b30c4c48e94d2b64bc4752b31e21c42d3b2a631659d5f1112ac4ac93159434344990c31224f444d0d13b57ca0835a6218a4399223e4953711123a45c958ee18633c5693d1564649892b5548388e8c327641d0512b28642c9e98b2ce444b894a2866a885966658e715f20e45c828dd38c286295371ce4ecdb)
(br 69
(br 51
(br 48
(k 7 18 0x828bf0de4bc264749861866b865a2e18a718e70c336c2fcb711916e2845599e22244c739431c636c8f0e327c19250c418b332c898d71ce8f8749ba22630c9792515a39c6d9074343a49790511e3246a8a12462dc678dd13e39d0b)
(br 90
(k 8 22 0xa532c6789315642c1426b8d114e21c898c6102618b10cb2fc414b911f142598e71c61aa30c108a116238c8991f1a239c9b1431d21ba858bf1565b86b8cf17e30c5b91f1aa41c5c8e3144324678d11ce1866b8ad1435b4538dd2622cc838e9172388465112162b4988619ae45c4f90725638c4d8d11422e47398a12932c598d72624749a8e720a45c2ccab1261863186b8749864d45c89b12639d131c611730c7191a19647c839130c64bc959351ba9d8a185fa2626c4f90725638c7398a08735c4bccf0de3747389f42c0706b8749862e447a861868593b12f2dc6e861a4627c3446e99e1665f8618bf1622645588f21657cad9231d22e46e8a120e8988f91315a41c598d54c4738589c62d8db)
(br 18
(k 7 21 0x45d4332c32c5891d1362fcc30b73a46e897a1a1d25582f85f9861bc478ad13647c6ea2621a44c5c91f20e6b8e709f26a41ca192338c2dc828cf18645c9589f2464bc6e8ab4ec68c8c8529d22b45886b956144868a11aa2dc35d05276324919071ba27c73a1618639cdb)
(k 8 24 0xe90b92cc618c926a29c5f8e704135c136208b732c414888c323a4d4210b10c66883e8b71123a4810b11922ac748e744c18c85942136718658d11ba4688289798632c4989f13242c678d71ba39c7107d0e321c6b913136224988711a2524568a117239cc513b20a2cc5c8c310543432d170c353c17d0b11e26e3789f12f1d242ccf1ba1662fd130b329c30c6e8872ac47c4790715a6b89192b38c7380e21648c678d715a45c23ccb14e1965b865a3e3246e89f17e1369d8598d72ac444648ab1d241d1309b38c738b620a6d85f8a1a4620e4f88f25e33ca0905048d1344482abe28674888864a869486490547c2fc688c525e5b88f8a098a38d1713736c738749ba0654dcb692b1ba39c6d9074342f4918a50de23c6b91d19e23aa992b2263a42f5071ce4146da321262944148c986324478e91aa48c5b8a119e3744f8e742c19))))
(br 186
(br 48
(k 6 25 0xd126235c569252568f90721a2cc898d512950c7491d15623a9a86198a20a718629111aa2dcc91b639c2348e92327a41c5c905256434568db4643a4dd0c525e4948388ca46354568dd1d239d0b)
(br 45
(k 8 26 0x2dac588b9235aca78e720a4dc7184654322641c719962bea3886a5e196464748ad18a39d2b0cb20e35482b2e22638d350b71d22b46a8e32ac444838cb2863146a8ad1cead847cb726e4bc6e8cf25648c838ab4ec2dcb091d20a534558389ae2c4568d51d233c6e8e742c5dc8c88ba46232ad8cf2624d44d54d0bd286355070cb246828e30c32264147191a24644c7388f28635461b2e22e44c9788d16e39c6a93d28638d6d15a16e6e8899111722dc838ad43441c478389ae2b4648b12223a4678dd1ce8583215650c8588f25644c2e4e91ae2b46a8b114e33c688a11c6324434dd1111aa50c719131722b4bf1ce19e324898991aa17c438c332c9d1112762544d9232262e4568d512629c5988c9d2344958b119e374738444c31aa5f889a6223a44c838d522e444cb1c619e38c6a9425a8db)
(br 33
(k 8 19 0x1410bd2fc48d4d1354749e8ad13d28438cc90c94345f46aaaa21a42c948bf16e38c9191d2922646a8ad234434858db1c648c9491d41443448d110cf32c958ab1d241c6d8ad464738749ba27632c918e323a2b4748a68d14142dca191315a868db1ce2461ce898e92da4ac868ad1b68c8749ba16620e6b971246354568cf1ba3a473a160c84448b89332ca18e91ba2ac4acd720e26c35c6593144c738388c51ce50cb31311627188385e88735c5c8d51d248ca48b11ba2b473a1636cb5)
(k 8 38 0x2164dca98e915a3749e92f2c22c4469671074ec2468c8e25248685fa2e13646482996276688528e74ac256a08a9a0a534888d527ab6895a6215f45c8590d1363a46a8d11baa18658e915a1c4688e744c3448e9051ba0ca61a6a1862f4648e7314444e31131c641c569251aa508409411124d4b08b1262474599112da2765f86590b20e2bc4a8b31944146491712a2c49a86f0c61188f0951ec32d2b0b726c42cc512327c4c89594a44c538bd15a3545589792333c54c9b9d215a30c9790728633cd70b138c2c4718d52844ac829a239c3a4dd09456cdb))))
(br 6
(br 48
(k 6 19 0x11311330c6593109b38c44d6d25622264864a5216e7490d06195f26e888e910738c9ea8628238d350b720e4ac71a0a36c32c6492b16e494838db1562b474a3239c3a4dd123142464678c31924dc898dd1d239d0b)
(br 33
(k 8 23 0x15f0c943471955282284858db1560c34ec748d717e38c6da6e1b642c9b085a263a4718ab48c2c46890d1232846d8e326a828c58c916e1726590d18b4aca99230b72b42dd0707d3a4558a99b68c8e70e937435c658cf1232dc738899864ac6e8658c323a468898c6414374e31131c639cc511319630c5b93624638cab11319630d5b0cf0c532ca1a760c932c61a1a26e11e16ea1a32354828b924645c648a119e37473a1623250c9d9311434ac898e31aa9a8a195321a6d8321865345582e8d54443251326a4145357d06198a2dc91a3a0fa7189e90515a4d84091915638c6a91a1aa2327497a0a138c8c95b13239c5b8e915ab68749ba18611e628b71ba39c8291920e2b50d1051863a4468b72462b46e9491422c473a1636cb5)
(k 8 27 0x1231924142e4c31aa33c749171ba1569586bac21d2898a70ad2fc7385896620e44c4391732c32c7490d11a988589c607130c6b881081104859310d223eb887d14a21c82874a4627c6788997e35471a222462b4b688f27a33c828e71ba6888990b1c65089189786f13e42cc30ab3a4989290e92e43a5551aa28430c6ba0a3242e46a88f2fc2dd170bf3742dc618c9434538918e9156678e70649662fc538ad16e45ccb0c5136718320c34dc9d9b61864448685ca0a47448ce90c335c48d2b061a8635d371aa1ae679171ba284648629c618621c6b95629c41c62cb715a3545c97e39c26c6b8a515530c5c90710e6585b9b64e85b91109d9868b90b10e5c4508858a6286478659321ce20d2b0991968988e96616e498ad0ad16e5585c8e748c6a8898b32468382acc3196354e9113196354838b74c40be989c636cb5)))
(br 48
(k 7 19 0xbf143222898e91114342cd1f20e4d46d86ba1626c5fc978cb1aa41c748e31b62fd370bf2dc3248e9311862ac679351d238d2311f111434838e31b682832c678bf234529611422e49e88f20e2dc5692510736c74a3239c3a4dd)
(br 45
(k 8 35 0x718c922e374738478e717e8c8cf0e348c4f891a5e2e44ac71a0a1569d87496e18a2fc919131d2374508b914e35c598e747c32c2f89317e38c6a8a727627d071132224ec568e720e2dd0d1192821ec648e914233c6e9171ce858a99b60874448e8a117a3745c8e915a27c32cbf1aa41c958d714e2325990519e1869a8e711f2dc44d171192ac30c5fa761323548391716e3a4738dd1564988293b1aa494b890d1ce4d8a99b638c45c888bd16629c5c88f1562b45b89f1b639cc512522244c918e911e354438959c6318498c31d22dc828d5246324508cf22e37473a161284789ba223a46b8b0a0a18a9d858a563548b8a11c63246e84f8dd1ae558a70e91ae678838ad11f2dc6a8b92fc738598a715a2dc5c99616e6d93a11944c5f88f1722b43150b20e38c6a92f1a24ac6e84d8b723e4ace9059986868a712f15a41cd71ce17e6789488ba3257c9b88ba5e5545c89b0c3434828cf20e21c5b99636cb5)
(br 33
(k 8 23 0x17e1aa7188f25e33c558e716630c74891a0e47448c7496e19630c5ba1a36c50421c4ca2250c8b8db1ce6286591324623e618db1d28c88c88caca4145c9372463246e9171ce858898b30cf32c618e3136374738a1a3e13682871a6a3547486ea3a17e838db08699636c558b32dc4dc718db20e45ca08e73144ac45d131d2284438e716e1862ad2323e4148389b9b623a86a322322dc4393720a22244cb309b33c6a8a119248c6e8e742c250c91d241c898b11421968288f08f42c30c8e99e23a44d0d0bf27c538658bf1262dcb30a72ac3145990519630c899ae136314e310536c3a4dd1ce3c86b8e92760ca2044793144c8f88ca5665cb68e720a1869a9070ab24c7182c4c310e39c569361d26e88b9131c630c6a91a15a50c8893b0ca8688e90512639c719662a630c598e910d2e4a48ad192354918dd1422c473a1636cb5)
(br 90
(k 1 0 0x0)
(br 60
(k 7 22 0x1a2286658919663a46b88ca2665c50d6d0d72ac958e711941432ca48ab1324148e91a22244d350c31ce6285f8a71ae4ac899071d23188c91326c474e31191ce6d8658e716e36d0d0bd0b12fa9b90521a474d989f246284524cf05a45c648e742c3a4dd)
(k 8 30 0x119494569971a2222a193120e17e8986f1194ac4d88f21616e7485b93e2568684994e1a22326599e1362fc6791716eb68858c34d42fcdd11318627c839ae39c42c4695638c50c5f85f9c633c918dd19239c30cb70d72ac630c32162dc558e31ce6289d9b624a1369b865a0e3548285ea56234688929055343a4ad27a1868b8db1c644c4947488d16e4ec71a3a1a233c5ba6a09b32ca10ab18633c71a46186172a08bd15a524988d720e2cc9589b22638cbf09da224145e93529a4bc6a8b721638cc91112564ec858ad20e2dc6da1a1ae2fc6a90716e23c41d0b1d2318e70e93742fc414cb16630c7189b19e4bc7386aa6a2dc6dada1862acaa88899223c5b90717e4c4088e31423446d8e731425)))))))))
(br 57
(br 96
(br 134
(k 5 16 0x226648c513642cb09251ae33ca485997e27a8c8dd20a262958db)
(br 48
(k 6 24 0x50c254c293b23a15662a221ce538d52c223a838be9a25e49890509b2269e88e93d1aa4bcb0a2e0c547c9493153442cad1052f42acdd12914e748629c616e44c1c8bf2223148b8cb14246473a4a2be464db)
(k 8 29 0x1420f81d92b1926582fa262b407ccf0b934433c8f9d21ae838c501f2dc50c07d192162ac589351422dc8ea2e2166e8e709183e718858cb1c64784941f0cf32cbf10b10b30c5593e1ae3442fd2b2b630c9d8e7105232234cb0bf4d435853956216418469c61c6628688630ee4ac559362186b8c31251362ac8c8a10e2658618a118c11a619a2216748dd0cb1625f8c51ce1ba216b396e17e7183187725641453a0e1961f4469191561968e8dd1c62f51713b2162645591727c190a19964ac8990b1362ac568bd1aa48c5889f1262845c86ba0a14a689070d12dc344e9065a225f8c51ce0fa284e311d374910929354dc8c89f23e1ac958a11924f45789b20a29c15d131562dc5c8c50cb344414bf0b741c29d311ce38cb3097a22414db)))
(br 51
(k 7 20 0x18a378ab32c2accf1621ae5e842ccb2dc434899232d64ec4992f0c6a98658bd4ac4f85b85ba5e32c4796639c2dcdb1c623a3444c8d52462e48f92f13e4ac718dd17a39c6da2e22e25e33c629171922dd0b1723548390d1c619e898e753c44c5b8cb1c633ca797e2162ac1d85299636c2cc6596e1bc678d10f635427ce317e3a4c303b25644c4651716638ca7)
(br 109
(k 2 3 0x41cad93b)
(br 186
(br 78
(k 6 21 0x15326a45c4d50b2262ac958c4a0a2aab893d0c4a4a948aca8620aa49311923a4738dd1371965548292b15a4c46e8e74344dc32d2523e4c4b090514239c9a8b096e26288855a4616e83894a923a456a3224a444e3)
(br 72
(k 6 20 0x42c235191a24ac2f48b8b317244d2526a4146a8859592b4415071114c44454d1174f42dc958a0a7642c589354742b4e91252224c44d91925644c6b8ab15a868469c639c3a4dd)
(k 8 24 0x11e869230cb50c5e8d51d22cc568948c923a8984353b2be44c91a2219644d0711d4d43a4dd0cb0cb2dca092b11e264918d517a2ac568dd23432c434c31ce628494b11374448c941246192898318cb13e67820a2e23214a8e88d29a434810b941c748e71ba858828dd246224509c61134447489aa561c498874a9a2265986892b4143a53d15a1668389d98a1d26e835c61a4a0fa8c8e91ce0b12e5051ba45d0b10b2523a46e8c950c13550d1926e48c959051ce17a5993d1ba4d8a189b1664ac22913156524838ad4342c4509c60c82f5131d250c718a115f41c5693d21a32457d29092a223a4719292f25051d15f1961c691a2e39c38cdd12319638d0510721a958658899a22845c90d15a8c8a192b2762b53512f2263747398a2c22329294917241432d0d15a2324954f0a545c748e71ba858a690d0ea254328a11672349e8dd07b1ce15c4692b1663e85b92b166434ad08296e2ad4f26c61)))
(k 8 26 0x18688889a463a49891d1ba41c6b8af9564ac9a861a0a1aa4ace31230d13a5191ce0c31c45688f15641cb308fa2238c738ad20e628ad93532e5dcbf9192e624caf9071052765ad2328e4bc3d88f29e38c5584b2dc0ab14a8c8af45c8f889aaa56c9d92f1674dc4652b15a4744dd5f13b07d474c50d52e432445d1925ec489796e2324954111927682895a0e20a599961ae2642948c8ab32c478ad20e35427ce926a1d25b888a5e23267830d11232868b0886a328b88b90d252465050b31862dd231ce3750b0d116e32c678ab1ce38c344e90cb1c635c1dccf1424dc868bf1ce9283e9aa22639c6b8b724663c828e31bc256558e729c9b)))))
(br 45
(br 213
(k 8 33 0x2b64accb9352ee2c4438c528627c8589323e20e47cb72be4bc509171aa374868be91f20e4bd551134dc6493b09b2fc3165245b4be8a13249591d2aa47d1325e50c4c9411662dc434b92be4dc528d502e50b4acd18d520c8399615342d0511310b35c6786b8e92ac9d87b22e9182745ea4a0a6889852ee564a68c923e47453cab0cb54c44d5b2e221c45d3d21a2be9d9350c4a7632d410b7232aa850d171ec5049915535442ce91251115552f15b23e4d50511122645c85a46618e71292462ac959131255349a8a1262474a4895a0a374e30b32e654cdb)
(br 237
(k 8 27 0x12f32c8f9a129a4dc9a89b93626ead8932822d6a98cf23a51c558aaa56374738ad95f2fa5e4b29472824a4c498f2a6464b894925e4d4c592b2d6918888d519654d0512319683859d1f2a64a49a88fa0a4dc3188713e20a5c8932be4bc528ad1ba41c6792b4ec2f430c8ea462fc435311113244eccf25645c48d291ba1662ac8e8b0a2e53c9b9112ce4c48382fb0a8c88e86199633c918ad234464a1a6a39d1315f13e17c8385ca461ec358619063a4678ab1962869591311323c59d4f09f2dc33c6186317a2c44f8d50c32ac5ba2e1d2a98dd1ce858889051ba48ce30c323239cdb)
(k 8 25 0x5b9132cc26ccf09f35cc58678b72a66fcbba161d24c848d6b28e44c678b724c48c5b8de2d63d8598899ae2dcab1131134ad4f1134ec8b8a71172fc504bb9732be33c8c98b2b648c949052d653ca98829115348b92f1d21a335c35c9f42c444d530c54c083464af50c7490d17e0d698887136222aa93723a35c6186a9722cc4649892531657caa89926e4751320e16642c469072fa59c5b8c3414cb1ce25622ea1897a766d88993b0f62ac658db256374e3)))
(k 8 31 0xb923a59a1633c6e89291d2524645294719e1ac3d89f2a64ac558930ab48c6291f106344d722e24a4ac67a1a23242c6ba2621650c898b723e1dc4f847966ad8419071a29d85997e21a1374952f0f644cad84d96b1722fc5b94d48c5fd1f22e54c4d45591f1364a44fa76354c308c93145cc18b5a5e504b386aa6e11345c9b97226e8e85dd1947cad8b391f2824dd3b10b63c1869d8b32328288b8c90c950caa9051662ac89a5616e8399639c45c83834a8644c418b316e5b45592b1554146e9c625613b30d371ce54cdb)))))
(br 219
(br 81
(br 109
(k 4 7 0x1862228c8b31422ac988e7)
(br 115
(k 1 0 0x0)
(br 113
(k 4 11 0x2448e9252da27c3b8b320e414be8dd)
(k 8 32 0x232af94f23e2c43f89196e0cf48c9b0d641c13288ada3144453525e2324d52b2862266485851318a17ead91f25e60cc795f0f6504bb8871622dd170cf42c6a8858d51d25c87489597e33d2910b2268689b9234ec29a2327492b2524748596e2e4a510d374314748772ac2ac92859cb1444a185693e29444d6d20e2e46289b1666b8c48a4a6a1aeaf891a32504a79a32da20e8590d156375050b329c246898d12a63245b9412624d4b094d25e11f26e48d5b16d21a48c9a8c923a9d99b1bf51c48d8f29e0f64752f4444ed29016d2329e4bc9a87b3451717235443444d1962c13723e6889b4ec8ca0a22648cab1133a426c8c8c923a2dc3f9052464ec9a9292263a46791742cc3085a324ac08d464c92b28996715635c4c94d1894744a48eae64bcaf84accf49457cb5a7611d26a50cc78d125e9da6e2e447c9892f25622267aaa22230c8e94a41c23295895a165f4838a110b33d05088a4a4ec8b9aa2cccb))))
(br 69
(br 115
(k 1 0 0x0)
(br 133
(k 6 27 0x5ba9e2ac474af25e1ec2e45591e57c4949915a5242d50d2265c42f53711d2944bce90e22c42e48ca0a0b326e388949723a44955f1ae26e4c89f20a618618b710d2244d99e21a1326299220e918918cf354508dd)
(k 8 42 0x4bca182d4648b12266fc2998929e8f92310e45c48cbf1554c42e265abe5044ed350a529c0a23896627c434d716d414678ab09d2645ea2221a959291ba155444e30710c2a22918e349438ca189b23c4448b9aa246354ad111246748a18d519641471a0e13644c9a94d24a3a49e90747426e44d3b0de534ad8869ae4944d8530f62228e8a72622e4508ab13e26e5e88f2924aca08a09c61868b8bf20e2b4c509d88899233c949962aa5f8b3068a22919491294142cd1d1231692e686a5624627688a82256415071563a46e96e26e30cdb0618ada3ec68a72da14e3066596d45c5c9411432942957d0b74f44451d0cb4dc478bd20e286614e90b72ac474d711733c3a52b050a568288995a20e6d86491143519)))
(br 57
(br 109
(k 3 6 0x9591926e4947393b)
(br 113
(k 4 8 0x26c898aaa7648cc785fa562c2828dd)
(k 8 36 0xcaa3e5ac5593d0cb45c22e65a564a43454126224a918889534646a829e95996498ad11d20a5f891ae617e494cf13b26c23e8c9d2232324b586bcafb1a234cd99d3222645696d29a4ec47c64ad25c46a92b1421dc3250d2ce5ccaa99621a97897a6e3a40ee61a4626d430cf374222919191966b832d1941c738504b59492f24f52323a16e8c9290b1494a78a713231465856d8529e63c3a97d2ce524b898b28e5049791d2526188c99221c8688895639cb308e936234499371072fc5586b0f659c2ad5313753c958a71ba1268b93b1922fe53c45ccf1662ac475372be2e4aa91f20e658e744c4ac4dd070609862dc659292562b483a3214d4dccf11944c504e91074bc30c8e93b43432c59c89a9e57c3187b14727c5787490e5242e467a4629e95835c5ea469789b82bd5b2be33ca3a4641ca79bf63c2dc659422225a4a1a1a3552511911d26461a0a24a17233c8688f465171ba39d0b)))
(br 45
(br 213
(k 8 33 0xe91a28c8cf21a1d26e8d712962c62cb312b21aaa92f10b57c20c59a6e23235c509531aa4bca08dd16e33d6b1920bd2cc9590b48c44485a0a28644d3b0d716a254a98c9282264628b91ba2165b8e91aa5585b8f61a28b8a712b16e5f856d1924654c13e3143b31e15cbf9312b654d110c129caf94122e119444a19a2246a685fd232644a4c9125232558918f624a868859722328280e289a2250c29ac21ae4ed2f1aa2267489497e618898555672568593523e2d28b8b32924a47486b9172864945084e97e4f4868a1a22614af95526e2e5191192be8e88ca0e22e60d0532c4dc8c9b624654c6d92b1364ec26d431ba718e7)
(br 237
(k 8 37 0xc595f34e65ca799b172a194d0c62cc4d96b25e554b3888a6e5f44457319e51ca092b1ba39c3751d1561431d24755b17251cc499b13665c979492e24d49598b48c30c8ca0a222224c795f1aa4bc8b8b399e2845393d15a1ac6e92b4ec414b99231864eca391724c57c629191d21869194f17e21c6eaa62324bca192329e4ed0709183fad64dc9890d2a6af8c911124a5acc511e4acb694f11d2fc48d290c345c4c5350d737459ca397f15657c56d2311721c2f45592622246894a9e09132c619928c8e744c29e659051622f4498c915629e5b86ba461263190d2a6264a088722e4749d8a7a2627c35c4f8af9d22dcbb91707f32c45d2f226618dd1133064ac9189f2764bc6e9531d2678e742c30c8c8e736c44ca18dd27648ce3)
(br 96
(k 7 22 0x859d24349d93715a444918cf10b28623c3d91f19e53c959ae3441f4444d11ae8985993229c4742f97d1724944dca191f464aa90520e65833d892864749295f1561444f93b28248c5b8dd45c1ec4692f131434648ab20a4d448d4d10d32c4651d09b29c344b70cb2cc1f4bd1d2618324cb2fc7389291d38c2cc7189915a4f49891f26e27c7398a24a45cdb)
(br 51
(k 7 30 0x1371d22c4569410be4bc9d9230cf24a898bd13e13e628dd17217a2acd70b50fa59865a0e1964748392f1664950d12b24642ca7a0a16a2cc9307496e4c85985c99633c628931ae6882f88727648c898ab1ba8b86594e16e4ec678cb25e25ea785993e618959131865f8e709b0cb4ac9d9c626239cdb)
(k 8 28 0x11a11a6189b1ba3147192b1111c64ecb71ce1c65ad231114a444d171111c69a88f91717e2cc8392b1c6474949351ba828aa92b20a38ccb0e32524347393550c50c739b616132c889431d241c73861a0a0fa6d89495a26e86a3215e26ec58a1a9e57c4386322626e8397125e48c6a86b92621a2dc8c99e24a4644f95a1ae2b4b11373a434665a2e37473a161073a45595b26e47c464839723243a4cf0b54346282dcb33445fcc595f21656d130e9126378314ab4ec2ac478d135c216a191353c346898f618a8b8a70b32fc4447490b22635c3d8a9a5e24c1c45b92f4343451717f2fc6a98611f68cb592b2ee08a8b9ad2fa4f4eb8d52be23e9793711749442cb929a1ac748464c90d65345c9370b92050d1134748388b953414cb1ce15e4ecdb0cb2564eca18dd38c0d)))))
(br 213
(br 115
(k 1 0 0x0)
(br 60
(k 7 23 0x3a46e8a79ae2b46288f26e47c9286b95621a5fc6288f262504a796626c4acd10859aea1885a761661d267a2645c5388897e25e464838989a24942951122629c8b8bf286324cb12522e1962aca988d276295110c12f435d1d132276a09610b953432d3125e2766488fa0a3547498618a136898a523a4a46b8b320e142828dd38c30cdb)
(br 63
(k 8 29 0x14327638c5b86b09b2cc5c8618b31f426cd709b0ec44cbf126166414539171c64bd2b11923a4448390517265826cc31a233c6b8f60ee29c4190728628644ccb0d64ac2cc618fa1965c89597e14332cd70c31ec4c4e309d9862f45583b1aa1dc5f8e326cb510d20a4444c46b99630c3d8749561569d91709325648cb08b30c666cb88992b24eca99971622ac4393718a4d4a191723e375130d72262ac6e8c338c3d067a324acac96129a4bc44d432be294588c92463a45c94111941435d07088a2625682ada2563a4b71aa1268b8dd0b71965f80691720e718718b7314c10af9862be6594725644c9d87b0c32ac5b8af93e0cb35ccf22e504495070c34bc504e91ba858db)
(br 51
(k 7 28 0xcf16621c4f92f11f2dc9186595653c8b96b0d719653c5c89b16629c8fa261965f87b27614a35c4391d0d5654df9231375f4bc8a10ab0fa92892a765ac35d2f09345d0b092955292344a695353c678658cf44c3789f172504829232764345f87b25e4c44d8991aa3a4c306088d1f44d8dd38c30cdb)
(br 30
(k 7 18 0x9ba2638c95864a2e1c6af8e91ba23a9e89d8cb25657d0d15f4a438c4f47196e82871859abe3a4839130e24c52309d8d715532d111373a4958e320e26c38cdd50c2625851120a9a8619b619e3a4888899361f45c8d720a1960e28b98610248cb714236d190d708f12c4f887276474898c30b713e1dc318a0a6a3a49b84c9ae2848b95e2322b47494133c1143187724624c618de3750b)
(k 8 35 0x4946aaaa5fca696b20e6cc4995b27a4dca9886a3a21a648bf15f45c6e91f0c348c42c8d1362569a892a2624a94892ac22562cc5593b28230cb089b4144ac8fada24a216aca8609b9ae8592310d50cc78d51235c4a991717e195554cb0c321632d2f2522269aa220f61aa6592b4c441c89911246374e9028a4a4a49a92b29216e5e4b094926a60931111234588a120a374e30c336c49450ccb2c22f4568e90ab1962a6aa89f0cb45c91a221962f93d0bd41c508b721a4142cc4a49328641c57d2330a33d0b11747c2465b8e92863252b0b719e2fc8b8cb17250d5b0c336d19))))))
(br 96
(k 7 31 0x2469294d2c25ac5691f25e2e48b8a789b42c3588f20e2ac5b8c51061ae44caa91f16e598858b350c4346ba5635442c839d23246e86191111942c5988d2524f46e92b4145f88e90b1d24149492522e44c41467aaa31447c9ba322bead88891950c15c6797e41ccb1ce24645ca190738c4c46195f2764bcdb)
(br 51
(k 7 22 0x26c4bcc30c348c718ad89b1ec4989d90d1864bcab12b23e4dc8399618648dbf1792264349d92f62c4bcdb0b718638c438dd14344c6da2e31e2cca391f196282b395525e5249590d1194dc30c6320e13e2f4c51c636d25065a86354829532b630d4f0c31c650c6788714a3748c9530e348d6b0c514f30c5b88322623c748dd08f346658658e913b30ccf10d23a3756b0c319637847a2e858e7)
(br 6
(k 7 23 0x48c5b89f14a15c678859d2222464ab11343433d3712b1366285b8e92fe4f48f93114a24c949723548b8869ba32442c599234142ccbf04d8b32dc45d2f07b48ca989b9320f6898e91aa618b696b32e1928592b3222cc4dd4310d216d18678d62fc59d131055f45dd730a1a1644c5dd851728c8928a12ceaf89d89da5e2229293d2564c48caaa41ccb11d24a24ab697d1ba718e70c322e39cdb)
(br 18
(k 7 20 0x24c8991725248c2f535286374568e71663a4374e306336c4351d15f4944445f94115641ca99312463a4a78b31ba38c6d96e26e36c2fd171c63747398a24a50c888b71b641c748ad4645f448d1123a2ac829291d21868c87489297a32c5690d20a5f47d0cb32411c41a2e39c464928991ce3a4a096e3750b)
(br 90
(k 7 19 0x719230764346b85e8d7192898e719e4bc44cc312f1362dc71a7624c4948c923222558718719868b8a795f26e4ec4ad052aa38c4dc95ab616e8399621a186598cb1ce4149493523229a39c930c32c441d2310d2e4748dd15a1622f5491aa858db)
(k 8 22 0x4690d0d55b47491d1ba4d430d05156136598e708d38c4bc7492528641c6e8c619e6d8324c31c636c568b91ba39cc51052463a4718dd1b639cb70cb0db444a196120e3a44a4ad21a8c837979186614a989325256cbb8c2a9e1268c94309914a2f45c8ad1f44bd171aa3a4a4a1622224a5e8d514e2ac3793521a26464823d191568b8869a222e4445e94d11a325290ab166a088e9ba2a648d051ce1ba718db13b16e0b94dccb23244c98953246123494991252f46a8e91c636cc324426c4c53509b32ca18e315a3547490711736c4d51d09b2da36c73a4a2463a4568dd1c636cb71130cb45c718db15a3747398a19623a8894320e5847489495a435190cb1134943d9472ee2b49794d20a1ae919431aa246838a09d239c4747390720a30c918cf1d25b8dd42c61)))))))))))
(br 81
(k 8 33 0x12544448c9d91f44c4645b9d219416e88a8623c4453125e354648a1a2e192948b921a37424a899ae2564643a93b1328289195b2a645d5f12f2c24453518a2625245c94120a4340ec5dc8b9672c24948294317557c86a3e31691a7628644d190d518a3b89dad623a4d848d5b12c35d2f09b3a4c311909b47c4794f1ba41c9b86b09b44c47c8995f14262c8386b26e4146a97e4aca70bf2864ac5c9131ae5985090526e57c9a8d52464ec6291325e18a4349d9231d218c9789f31e618cf1252b46488e9ba45d0b035d1127a5849792921a4d51f1111ae8c8d1b161ac2fcc514220c45ca715a08fa468ba4a1ae5288ba623a448d071234ac4d8cf0e942c6e8f611335c94905246504379171d22e46e8b72ac47c17c50a320c94457d29a57c92892aaa2649b94131e4744a489a561868288594a1864348992b2e442c989aa216838b332c7388b8a51ae4144d88ba26374e31311ce4ecdb)
(br 69
(br 115
(k 1 0 0x0)
(br 60
(br 21
(k 6 21 0x1a241c2cce915629c2f4d70bd33c9a89798a2328b9130ad1669b8c90c31aa5f88c8c51a2468898c326c42cdd10b19235c67a1a232284528a70c32dc628ad32c26c6e91d38c4dcdb)
(k 8 23 0xca1664942e8d52c48e8892322843e8858c33142fc6b95a1d2464508ab216528085051aa2fc89881162494318c52e435ca08c526a44c5897a1ae32c6789f4344dcdb113186354c912320e1867491713738c5c871a0a1d238d410b918638cbf12b1c62e4478ad35c38cab1054ec8689b9b629e1865f90d23a47c43a262321066b92f18648c8691319e858529130e330cc91844dc5589b10748c5c92923e2fc535171920ba828628e920a45cbd10b44c4953d12523e27c5592f20e1ec8b8b71728685b95f246354748e31364151d11726e4144d8db5b44c489844a3a2f53508f1d2144988cf13632c35c658572944a90d1a22c25c8711112b4508db464250b71963a4478ab1ae17a89865a6a3146d8a792925e54c9a93b22e4aca69052462c46491342c7185e8839aa1341a9311d2534b912b19644c6d8e327ab684c8b71a244c3891a1d236c6b9232b4474898b920a36d0d13c3a4dd))
(br 48
(k 8 25 0x234a68e325644c8390527a2827487193720a44c9193514a8e8839132fa50c74a3211f4446491926e65ca48e927a1c682ada11e2768891320e8683a51125245c649052f44dc74886a32414588a51aa2842ccc911a48d0b10b1132fc8c8e921a568749ba1a211a8c8ab1424dc6492915a4f48e90d14e33c6e89b8dd2566b8749aa18a8b8838e944c222618ad1aa5f8868b6a0a44c8e85296e2b4414b91aa4448399625650c919c6ba89d9b6286172858b71862565f8889c626e74864a5236c564b58d124a24c8b8c30bd2fd130e31a23a49a8a1a2641c85a4616e2ac658e326a36d0514305f444b088f24a41c568ab1b63a5190e93740d1232564ec928b927a2f4748e30cb44c2943e91e1c64f8598cb4742dc648bf16627c9da3e4bc17a8291317e2e48f9ae22642cad0e937442c748cb33c44c6b8b913630d0d13736c67)
(br 90
(br 109
(k 1 0 0x0)
(br 51
(k 6 21 0xcb1725554320e4ac9b88f1c6474a382cd4f16932d1313715544c718b91aa41d7f27648c4f8658c32322f45997e22230c6591335c50c5ba5e29e4ec9191317e35c59a3e11142c558dd246344cf)
(br 45
(k 7 31 0x8e8e923e4bc6492b0a1a325549793d2be4ac868a12623548b94d2ee41ccb282374524499c641421c71a6e1864f86594e2266b871a4621a67844ccb1d22646288f2cc35c718cf16e558618b711732c568d520e41455ab619218a5b8a114e33c978b91a23749b8d515a48c8392b4ec44c204c320e1aa5697116257c748a11ba33d0b)
(k 8 26 0x5f8b3226186414b896126233ccb15621644c8f1c635442c8c8c5284314a48dd20a4c8ad1d21c637474962216232618619962ac598990ab3a435c8d10b4d450cc515a355111432262ccd10452fa2ac314991122465b8dd12a2844985ba5626c538d11722225988891e166838ad1aa1622bc5b9d21aa7184391308725e4959d1ae4f44650d1255f4b690513641c6a8b723a38c56996e786e8bf16e24a6190722638c2dc6791711d44c719962b46a8e9097a166149491f2c24d498889a3216e9183e9d2355110cb2862cc899a2ba8324cb0b93a46e92f12f434838d50e95b41928c91145c30ccf0b32266b88c88ca264687491124630cb70b356c3a4ab097a1acb8889174d4464b59071323548895f1365b461a0a1863a4478d518c50c464c913241c9b94125662845d1319627c6aa3a18a1868890d11144c688ad1ba41c6a92b4ec222748c50e215a5b8d7172204678a11ba2c50b09b26a57ca192338c2b))))
(br 78
(k 7 29 0x49430d0b14d27a255051054bc50c91a2223c9b87b13233c6a8ad1d220e528889a20d530d310b721c2fc8290711f48d3b0918bf30d131311026b86794232442cdd0b329c2cc6b8ad16e5588391725648ce31550c34448b88720a2e46a92f26e3442dccf0cf2842e54120e658db)
(k 8 35 0x13123a64889aaa5046a8e90c538c32d2f0b72ac4c5350cf2844d8db0c942c2fd0708ea1644c928b921a3448f8b120e2fc6a8929d238c6da6e2be11a688bfa2665c2dd071c64d485a4624654c9d90b20e4446d8e341422e658e920e414b08838cf1ae3a50b1663244685e8c923e45cad88118622e918cb14a88846ada11a98888a1a0824a85b88d1c44ac869a20fa5084a50b17a568db4642dc749ba1612e48287526e1749e88921a2344a8991aa3245891115a3a46e8a123e4c48e83a4b92cc2ccd10ab0ab2f467871262374689ae45c35d1314e2865f86891121a4944489526217c3b8b317a2646b91325e23e748d530c2fc5291316635c828869132e45682952b4748399618a26c5094d1ba48ce313736c19))))))
(br 57
(k 8 41 0xbf21a0c945cad95f11269ca495313e5f4b392530a0a6888bd1728ca8651cb9886a565549794123a2be5048e8c35ac1dc5c8bf48c4449b26e246838619ae06b48ca798b28e21c4d92b20e5988c95618f0533144489514e50c67a225acb095f1724f45590d15a284a493525e4a49b89b20e4ac64a76147192232a79962e48395b1365cc9d8b11674dc958bd0d135caa8558d748c2acb30b147c62a262566e8e71830a68d125e9d90d1ae4ad1f16641c5589b1ba465051410cb27653483a6e23250d4f13763c4c8958c622650c4c9551d2434af93b54c23a434529968b88ba5e2324dc9d91741432c32d2b22e6486b93e23235c4f88f2262bc14cc92cc6e82c52517241ca989f2f244ca08cf48c738af92517232c9788c956324829171434347493b30d0b10522e39c9d9b61864ec8e90525244c2dd17117374e3)
(br 45
(br 113
(k 4 11 0x12526e48c5b9410a54ac9493520a2be8e8dd)
(k 8 29 0x11916e196838632ee29c4144d9662565f89f10e24c3a56b25e48c20e919ae39c4bc9196b30c41d8b12f23a868bf8d198b2be48cb385313e39d4325e18c6e88f0d65ac958933068b89295610518914354cb39352da29cdfa2233caf8c11ae12559c919352ee3151728e22ed38672d64bc1aa82972264c31ba4dc8392b4ec4d48e8ce9554c47492526e2f4678dd25248c0ca2980194303a24c959852b64a43585120e2e49d1836ec45cbf08f1d2304bd12562c4d48eaf23165988ea7a18a28e6599219e9b86791748c324a146473a2610653c20d2b2264d43a46b8a799630c9aa3228e8e8a7a52106af93b18f25653c839374bc555430d727c16a959471565048e93b25e27cb712b29e59c4f9292766485358325e41d051192523a49daa625e50cc79531063a46318f2229185c92915a414918a0a5e3544c85c96a324558e924c31231486a328b8dd1ce8588c92522e4ecdb))
(br 60
(k 8 28 0x3069591d246464504e91ba5ac6281f4b72cc2cce3089a32264ab0e316633c9b04bd4f42c888e335c2dd0d1ce226474bf0c91c644c4ecbf1662e47394e1623a46288114247c6a94f0d22dc9b8614b394d256859725042cc8727626c9888fa2625644cbf0b32267190d1ce9285e8cf16e2945c9190fa434838bf1264ec9f0e736c29432d1315614a7187b19e374738db45c26c8887d10e2e48293b1ae3143d8e734445c898b91564f48e8c513e554a693b0cb504678d10ab4c4978bf0cb47c50c7b1921ae828919aa13a48ce3065a264d8e91b639cc3)
(br 63
(k 8 26 0xb70b7232928d11722946b8a7a0a26e4c84c9ba3242166b8cf1329184c9561722f45b8ab1bc1566594e22618c5c8a72fc2fd17143226196558b916e4ec3d8d10cb2fc47cd5038a264d9861422764c4b5a22718658b70fa21a5c8a50a199612f32d0b17e504919051d26185c8749861ec528a10be33c30ca19968c8618aa9962e4529ae2ce35c6193b0ee2fc9b09b14a30ce32d4172418c918a0fa6b86b9362ac1625b9661ae162899a22162dc6f0ab1ec5384997e13744c504b91664ac42c2596e3246b99617e8b86591322e18c2b95313212c4d8ab1111ec6a8599d2618898d70cb30c6e9c61e84389b14a1134649789b30c5889599257ca09231d22e4465050d719683882911226b68d515f22271868a2e23232c9b89ba1a4ac4793b0cb33c2d5130cf1965687b0cb4bc2cd070b53a48ba1631430c5991d12538c628e92dc2acdd11d1c644cbf3046d8e7)
(br 51
(k 7 24 0xa18a192544c9b8e313726c6e8a19d21d29792b20a0dd44c38d054d435c5989f0f68f8718b32be8391d1ce1ce6d88b90528e57cb583da4630c5592f27636cb711711744c45cc325e41c6e8b91b639cc502d54345cb996b0f648c2acd70fa26c26d3709b47c444a527a2842f5072562e473865a0a43430cdb46415f4654328e524a68870c350457ce9256414868d0a264746e90713e11332d370c348c35c67a7639c30c598dd13e5b8438a54bd0b)
(br 30
(k 8 29 0x22e21a1868f929262888bd27a494ad8af9364dc4ecab28211f4449b9415b495864966374738928d538c48c71a0a36c44465888a0a36c718dd4d4444e910d47450c5f95f1968388891720a48c374e318657c3d8ab25e1869d90d1b65b84ec9782caaa4dc5e94144495871a2e3746d8e731411750ca3996474b589b0cb4dc4f889aa63168f93d0bd41c444b728217e91844d254ac508e720a1ec4dcdb0c3435191191194948392f0a54ac6288e9422526488f08344c314630f60f67489592531e57cb3105192558495472764bc9aa821d24354d06a90732d370ad16e918e705315623c3b97717a504958e90cb22e27c4b0c61ec5099e3750b)
(k 8 30 0x23c3b95626cd70d220435c6b0b31442cc7d28224c64821d071362be5996e3544dc6ba8612b2dc6f0d720c35c7b10b2269d84649291d1ae8987b25e4348290b1ba2845b99e1562cc359431a247cad8d5226a786b94e1a28b8648b31aa1ec8286b2fc48c59d1129e3248c96b07b2ac4ed530d74bc5c8a19aa31448cb71133a4435051431324ec5c8a78d720a4744190d2766092331e2dc6a8e919e4bc8ba16618868a9a1657c8b88598647c13a8c94f29a4354310e24a6b89b12b28659c3e8bf2fe2acb990d19226c8292f68c989371050fa30ca18d52b63442ad1723e2827493127a2568697225e1aa4452512b464a991f262aa8ad12f4743584dd0b166838c19671794dc8c9172fe41d1332c4ac9b9b62461bf59d1320e2dc9592920a1864c5171ba718e7))))))))))))))))),
(br 144
(br 177
(br 115
(k 1 0 0x0)
(br 109
(k 4 7 0x12512330c718ab14e1c682919)
(br 113
(k 5 17 0x19624ab58b51422b4948bf27a4fcc592b20e0fa828b6a3a4c4898dd)
(br 101
(k 7 30 0x26a8787491d15a2e46b93114e494a0a6e0ec5989310f50c222a19862226a91f18a23a5b8bf11f262474c911f21e50d5b0d523e9d8dba3212950c9ba0a2be21a414b58c54dcc597f2ce51ca795516e2cc8c94d262a989d90563c60cb691319e63ca08a191935c8e89f9d2286949052a62a69da162164348f94f24a4f45c93126e4150714110b474a897f19e2166b887a7e50c86882a7661c2dd1f08e96e8389dae614a64894a264f4475372324c52b)
(br 97
(k 7 34 0x12f031a0a27ca494d47d3b2aa224b5850d1f26c27c23e9da7e8793d13b33ca798f2ce3249891d07b45c2587713721a474bf11762c4dd231232ac50cb096527a5b49296b4642941dc9f9352464ec9b156136ad96b25e24a4fd0d1322dc94a16141444558c923259ca70a8a1a5ac8e92924a4bc9a91128248c5590b3540ec829352be2dc6a8ab17e65caa96b26245cc584b2ce53c8caa62ee444b313711945ce9)
(k 8 35 0xd726e2345a92b3449791909b42c8291d2822f4988c51723242324d96e27c2625b8fa1446a86797e54c08ea16a096e3a46e85a97e2266893124a24656c8295f35ca311121633d3b0899ae2dc8e93217ea78518bf45c25e1cc9d8b910b54c5e8a528e4fcaf8a327a4dc4dd2335c9a91929e1ae828b594f182898c92624748b8b71aa3a46e9562524c4959611324d4689371923548289f25e53c5f9171724ed431071112568992522e4ec8309f23a0b096e82a565982f452891a0e464508ad1125ad0b10b474414b316a20a688bf1923548688ea9e45c4189599e4c4748dd24c2fca7))))))
(br 159
(br 207
(k 8 35 0xd70b28aaa22304a88889023147498614a6788f32a524ad90d09b5b45c92b12335d131112cc54c6b1231d245c6ea3a20eb58888959d25588991915a3a46e90742c3a4b70b722e4bc4b52528247c829232563753b0cb25644d4f11116b42c918a19864eca09171baac843ccb1664744d9352be44c6e91926e2c46b8a717e4953110b0650b94ad0d2aa45c4393d2864c46b935246374930a1a2e374829c61964c4db065a26136464b72864ec918898ab2a621ca199e10e9885ca4a1964c85293b1923e833d132fc32c5c8b71bc16e6a8cf17a2c44f8bf10e18cac96b2a648c55a2e16644c5595353c2aca712b19644cd70859722dc6e9171a24449787b19e294928d710e54c9192623e4149791321a5645596d18342c8e93d1d229e9b9192462266b9862464148990738c4ecb09b6218e7)
(br 12
(br 81
(k 8 26 0x44c9d9232563a45988b9962dc838a11114344ec4ed1f246828619922a641444d234644348c8ad20e3a50b1ba23e3a46e9192863446b874a462222f48e8990fa324af8dd23248d131132322e46e8b3246ca88e93b1bab58888cb2265f89d867a268b86e8d715641c8291916e2cc8ba9e1665385c8d725e2ac62a4a1923753104147b18a9d89b19660c5851328248c8584d97a3a43146b8cb2acc30f43740f4d738c2945c89b10b2dc828dd0cf48c3e85c97e136928658b74c44acab08699e474558c5232414d70b329c32c12d1323254c828b7166a789d90d2265846a92326e2aca98e930c44c6b9c62186592315544c6e8c923241426465a161a2232a09051ba4dc838991bc464659231a2b588c91317e2dc59a9e196538898cf45c26e8891715f4ec9194117a42c74986136374e319c6d8e7)
(br 33
(k 7 32 0x18a2f50b16e5dca792b0cb33c2cc6793616e26c67ad611332c6ea7627c42cab0b916ea9874a46192538918b32fc4449191335c1964650b2864946b95310e48c9309d913434688571ae45c978b92a64d4a68d520a60c4b51f26207b434b717a21e92885aaa24aa08b0a7a226748bf0d54dc4dd23125464c312320a44c839c62466d8e7)
(br 189
(br 48
(k 7 28 0x44cc511a3a4918dd20a4dcb584699e2dc8f9071132fc32d2b08d156b686291316e3748f90718c0ec534c3156718658c30c344d5b0b71c6358434c311144c7192317a4ad430c3464464718d11ae3748892639c2e4898bf1ae4647396608732c6191723241ca086596e3a46ea1636c4441ed0d12b4a46e9310c33a44459512b504434b323e29c9291920e4146d8e711338c9b)
(br 54
(k 7 25 0x4dccb10b30c44c7b0cb29432d251175cc32c679591864d8a71132fc44cd71772621868b92f2564a54305b97750d532825ac3a52310d19630c899171ae3751d11711e20c4d89f24635832d2b2ac5445b8cf25623485888a1a26c47d532524bc8282395637491a7624a44c6e91120a504949372561725988f90d54c8c8619565acad90753c2348c8b72523446e92639c4c4db1411aa494a68d72e6234a18db13648ce3)
(br 51
(k 7 24 0x33ccb2824bca994303625655905111226599bf24638c2cc5593222638ca707d1c61bd1d1231255053b1ce2766d86591315638c6d8e745c2cc9d8e35ac434a091920e858959172262f47190520e3749b85b97e22e8c95b1cea785acb929a4449b89b8d2584a985c9a22dc8290b11325e29c5593d21686886a5214a6a8899c63a4c3)
(k 8 26 0x18611d44c9a861a76388a52b22863a48d0cb5b49183d92b24c50c8990520e718658c328615c328531064ec4989f17233c6b8960cb44c6b08d1865585e84444513e61891a5e5245685f1721acc5055a5648c718c31d2374b71131968c8e711120a50c898e72cc4b4918931d250432c598931d25a8c323245c6ea1636c222898899d2186a186194e226598889ae1aa9283e99628644c6597f53c4156d0d54c4415071ce36c9b0f4354558e918a19e9b9552822fc3545f9372e45390524610642c9196e15632cd711d1ae7188691326e38c2ccc92d64bc4dd2316e42ca08e930c4ac649232168c8db1ba39c2b))))
(br 21
(br 66
(k 6 22 0x6589b252354a989aa3a2e4a19050bf48c8c8658ab35c4ac930d54c42e4c50cb22e4650b0cb16618c9196e1964ace30a72222045c91315648c2349913b2dc48cd50a732c2ccc910538c47d4111942c7498636c6e8e7)
(k 8 36 0xb32dc6786f2d653c8b8a717e13b4349292f232226c596b21650c6a8e930c2cd1f10d2764aca7830d0d26e2e5130e954c30d430c34646b9962324ac8586f13e344838dd24c738a99b607d4ac839232862ac4d8d71b671855865a264949891729e29c26cc33161865f861a4619647c8394f54c26c8895111f4143548d16e54c9792b2463753b11327648cd7089a224acc51132468c8959261d245c8c90d2d62766190742c2b26598313e4bc918bd1aa194479532da56c6793725635c5c93150c1f4a18c31365ace313b36c7389e27633caa92526e4d4378991364648587b28619e8985311a3146e9051921d25e8b10e948c3189f1ae24c46432d1324a35c6e95619635c929411a2598a70931052ccbf1ce2a66d84f89b1ae3546d8b138c62ca98989aa4345c92923a504b58e70b741444d3713b4bc5052316b38c858e930c6d))
(k 8 27 0x4d85b96635c35d230d749435d3110b1ba9d8928929d237859a8616644d4f2a610b2cc9322e1364185997e1ae5389b88293b4344c94d117494c58a51564c44451d13716e948558ae2865c92f13b12a2e4559aa50454ce910d5ac44d230b91568c88685ca263a50b30c65c8e89da1a4445289b28615913c8e9352a65043d8a0a3e3447493730c4949318b41c13655861a1a43c478b926e89862cc32266b8b0a326586b95324650c318ab0cb30c4d9c61366d8e7)))))
(br 222
(br 81
(br 90
(k 7 20 0x8288c99e1565b85ba1629c2f4b30d72fc1623d94117a3a44d9860c350c629132e4474528dd22617a5f8a715617e348a0972172598504cf2322ac8390535c44d2515b2764ac6e90516e2cd4f0c94c444c6596d25e26c8891d11f4ec919412163a45e9861e88e8dd0cf44c5f8b90b92cc2be8992318a464d70d7226928958d71192ac59a9e2269888e92f26e54c8c91724642c5e8e930c4309b38c738db)
(k 8 24 0x9196e35c648ab14e32c858cf0de15633d171291722ac3e8d530c226678bf22e29c8890b1961d26185ca4a00656cd396e17e2b885aa624a3753b1251ec47cd511d1662dc85a1a16e35c438c32ac43065a262dc9590520e4346e8b317e34444c9b0d135c45d310d52229286588ba2641c628dd2324145b8b353c32ca711716d44c9198b25e4148e8d71d242cc30ac738989b611d1aa5c88993232c6287497a16e5593111323a3a5170bd2fc32c888d720a41c5ba9e19e2f52509da3e56435d372624742e4d516144c5592f2465048585c8ab2f44dce930c2dc3e8992cc22e6190516644ca71ce2626d87a13635ce3))
(br 189
(k 7 22 0x2cc4d85b97244ca19230b335c48c8397719e47d6b0d74c49d8a08d52a6a79250b32fc8b8a703d943444a092309b4dc43cb71724c4858e92523548c9862da4344d8b92b25548e861a164ac4454f2a62b2a1898a0e4dc2044691d192434ce97121e2e49ba2614a42d190a9a766b9960c34348e93d12f262a18ab14a23a6b919246374931ce0cb4ecdb0c30c344c6e90523a504b594d1aa48ce3)
(br 33
(br 90
(k 7 28 0x32c8e92b1ae173434858c50ca284c18a715a344558dd25618692a762166786ba4625632c83a9e4644ac8ba622465f88890b0c33a49891d18a494838b910b46513111216a9833ccb16ea188585f9862946e9262261f44d94338c738db)
(br 60
(k 6 17 0x2821969d874a4644c7189b0fa46432c7191329c264db12357c32c6da8617a4c46b8b91ce9287484da3a8588591325221c748db1ba39c71a2e1ae2e44d8e720a48cd10d123e44c7190522222674889a16464c3)
(k 8 24 0x6d9132a61c48286d91a38cca8658db50c918738e35ac2fc628c61969a891a822828c873abe12a2ac8c8d725e2e473a4a2624ecb70e942c42c899291ba3a4718871ce36d1709b2262548c92f13e29c628d71622cc828e72a648cd10b70f612c4d9291562e49b865a1638c445130ab3a48c9862762e4858990f621c8989b1661172e52509314a3e92307d0cb2e4bf0cb29c2ac659ae2764bc9291f0e944c0a662c6aa1a858b906ba1a8286aaa61965f94109b4dc9191930c7386596b38c294db0f4276658bf16654c32cb71c639c9185991724638cb68dd1ce628749131ba38c8292f4d439c658e34ac35c8995b1ce4154313b1ce6d86590715a8c84442cccb434559232825349794319e4648392b16e3a4568dd42c61)))
(br 21
(br 109
(k 1 1 0x131)
(br 115
(k 1 0 0x0)
(br 30
(k 7 20 0xcb27615a898b10992ac44d2511353c8c8632a6226a186597e5ac50c8e9052cc44c91a1611932c7490b20a48ca18bd0f62c46e8bf45c32ca714f1662946b8ab1ba48c930d738c44450d3713d2044d4d51722aca98d72524344451d20a38c4956b08942c918a1a5e29e4ecb71133a4c3)
(br 54
(k 7 28 0x11d44c4acb30992dc494ab11342ca791714e2fc4449b98b2162cc5c8ab25e4942fcd513225a748d72466186191723a2948888111729c4e886925354aa8651d221ec188991e56c4193710b4ac4748b9722164ed4110754c2a68890b50c45cbf11135c8c99617e50c50cd714a4d48c8ab246374930c312544c959051ae48ce3)
(br 60
(k 6 16 0x1962e45b832d132165589f2a650c9183d97e18c42c344b923a598658ab35c32ca711d2164ec559231ba4986b89b2d67186b888a3e2228991d26e4c45b96b20a48c414e31133a43a50b0cb464c3)
(k 8 23 0x1325b8cf29e42c8b8a717e25e48c74943216464c309d9062cc8585298654ca18619ae464cb0d11ae2945c8ab2463749314325635ce304795626c418932a648c474b30e92166191912b4c44652516b53c2b4688dd1869d86194e11144c9197e123464d70cb0cb53c89861a1648c9593150c48c8992b20a5ace313c4d4af8339922e4989051ba2268c861ad6172918988c32465b9250cb53c41d530899963753b18b276434949051ba2b4838b92d656c5992b25e5389d91335c42c958b911930c918dd24c4dc8c90529e354ad96d262a188b88320e35c19d131661dc4f8631261ac9588ba3a5f8b592b38c32c988d50f648c9d91314a33c8b8ab1321968e8558de29c32cd712b38c44c859312322dc9192f1aa38cc31fc9d))))))
(k 7 24 0xb7256166b59bf31614c6b86ba461ba9d85992616ea78c509350c8b88314e2765f9530a496e4942dd432624dcc58b90bf3545552f09ba267496b246464c316b1134ace3087a765648b88ba623a45c91d25638c1d2494629432ce53c47a5a45c868b6aaa62c878e326e3251311d2864a4d70b741c2951932c26cdb1ce1110e248c5ca260cb2762cc8e9056bc5e56d1432dc4486525633d0d0b32b48b94123223a838899d23750b)))))
(br 189
(k 8 28 0x1a21ba564c599e51c979770d12e4a08bc8e92328586789b156ca8bbaa650c33ca1a462265f89191335c3553111349444ca708e966166658cf17e47d6b10b28620c55a2e21e2ad3b11323a54c9d90b10b226b0859a5e29c8b92312f2f4a696b0c1464a08a193b49430445ccb4c4434435432dc4ecd512f16a749862e632a9588ea1626a9885ea4a1ae5589594a256a08d10a545c4c51912b5ac2866baa624a439231ba4988992b28237482937177554b9889ab641c32cd72a6a78db1ce2a61eca189b1b648ce3)
(k 8 34 0x1362cd132523549789f0c65dca18a51ae5043152331654c2650b0b72fc26c7b0992ac47459ad610644c59972222928a1a621963a46e9232d65dc5fa2e17e538c19171774acc796b2a656d4f1132e62fc418d72469d832d2b22e46432d0b20e62c4f8a710e294679431ae2aca99230f649874826e89b068890d0a62dcc794717322647d3b1431ecbb8a1b164bc47d6b2824142f52312f46425265977336196b98ab45c21a5b5611d25ac8ca16276a998619650c9195338c294db1ce09ba3a598c91aa68cc587b2464c4688ab19e44c928828b335c44c6f0fa45c4ad4f27629c5f842d1131645ca991f1414949e9312322dc918bf1234dc5c8d505f3a4c306191d42c9d9431370c9584478b944c44c9b8d15547492523e16ea793117e50444c858692862fca0a2e19e4eca09ae1ae8391932c6d8e714325648ca98db38c43)))))
(br 168
(br 57
(br 30
(k 8 28 0x3245b889917282464cf10d564628dd12f1d29182f5131965f889a4a226114ab14120e8e823cb71132b4928d12b22ac918e913e4c8a08cb25627c5c85c8569622f50b0cf3443e9ae1967188b8e326e3749191920e434558d724a9888b8c517e5045c8d11ae2824d851ab649426c65a1619e26c6e95629838c991a244c929661963545c90d26e2dc958b30cb1dc6b8e312616d1668995641c97a9e1ae44c838b917e38c6292f1665385293136c738af82950527a2e4969550964c51f19233cac8e723a48c6b8bd2325ac978ab11942c47cd510b4946d86d9c63a4c3)
(br 54
(k 7 32 0x44c9593717254c979352762949891d23e354b58a710b4648291728248c838d11373a4628dd1922fc4448588596e2fc8b8d519248c749862222a659c59a0a24c9883453b45c5595921633c749191924ac8e86791926e2cc628bf23e89885a0e22633cd732c7388e9131965ac959c62562f4db)
(br 24
(k 7 25 0x232858e91a22dc5286b98641483861a3a4c48691705ca16658a192b5fc4948397757c34495a7639c7189590722e29c7189d9862b49297e1a24d49792922e284568d714a1365b91925641c5c8b326238c73a3e1324ec33d172321ae918d113b4dc2ac9499223a958e31ce8986490d26e2cc958c30cf2ac8c90531656c44482a7639d4f12b07d26c7388f19e6d8dd)
(k 8 28 0xcf888a5e2866b92b13657c738cb12f17756437886abe8586d85ea1647823d0b25e1ae91a3a2224bd3b12f26e48c748db33c50c9d8db13e474918e945c50c6d8e71aebf832d3b2565f88894338c32c6289d96e4ac838b3136464444d71c639d1f13b0b922e8f8db18a2acb589b26e4ac45ce320ea784644c95a2fc4d8d11d23145086594a2e45e8858e335c42cb31ce898dd0a49864f48688f19e48c5c8d70bf23e9892525e2ac434988b92cc25e92a162947492b1ba2628c8858b941c1ae8393d21a38c9a8dd26245c9da3a21633c42cd723a324958dd0bd46445c8ea6238d6d1251a247c9b8e92562fc6e91918a24a5e8c91c617e5386595f2328b855966898899370cf43471941172354498b726235c958dd232414978c331641c33d5b09310e30c9892f19e45c6ea76a78e713b18633c868bd36c19))))
(br 207
(br 69
(br 115
(k 1 0 0x0)
(br 33
(k 8 24 0x1969d88fa8636c978a71562cc3792b24623c6790b13e2fc718a192b1c641c8f9ae18632c5f8e30de35c8697f11e898dd12b24641ca090526a3751d0499962dc8592325e27c44c658e313e5f8cf10b1a227c388e324a41cd711f15644d3b11116e2fc5c8e31aa5648e8e921a6189d92b1c644d4f0a536c1910b2264144ad4722e50c5b84799648c7188b91347c474cf1131865f8959131c6a7817cc315a48c8592f19e27c55a7636c6e90a0d21969d8ab1ba2cc4a90712b53c1a4718b944c26c4aa6212a21c4d8e915a24c4789f2162cc7d12316e2ac530c322641c2f88713e42d5b25e2622dc748dd29444d190cb1c626ca70bf1ba678888c319641c569ae36cb5)
(br 51
(k 8 28 0x32c474b717e41c2f89f12621c6e92321633c08e868a1913494749861962fc6e9234c42ac349c61c633c8592a20a1868590723e44c719ae1ae2dc4f8cf1d2374a50d7226435191171d244c6589b8de4ac8588f31e5fc1bcb724637430c8599e1ae2cd1f13e2262cc3d97e0d230ce30b319638d312d430cdb10712b35c858dd0e32468e86ba3e23e9d8658c343430c8f9231924dc6ea262626d895852a264c51915b1c635c5588f26233c9591925e41d4f06432c8f8c91422e4258c51364d4318a71322c45e8b72162cc9192f11e27c374cf0e31665f86590d1c63a4c312336c2ca89a3222647c9b92f20a314838e335c25)
(k 8 29 0xcb222354958e920e42c50896931226b08db15617942c619ae1967184a52d2565b50d0d524a38c9e8bf1724c4868d124622683a6e1ae1a2434c323a38c97a0a14a3546b9071c64c46890d20a5046daaa0ab44c5299237457c9791f25623c8e8d513e2846793116e504918d11d21aa42d0712922630d0d08698648d0508f36c35c678b72ac45c9d9232265f8658c338c2e4618e32623448f90d20a36d55095142314979923741911720a32cb29231b6504649314646d))))
(br 33
(k 7 24 0xb30a533c2c45e90510644c598d135c5b837541474495310cb2562dd3b0d748c21637488a82558838b723a44c32c599ae2269d89f0b948c494a188321624c4399e5a8658d7226538659192565648e905067a262ac5ba7648d6b0b311333c5591926e21c97a9e17244c748c510e2ac8ea2e22648c6789f2a65f88e9131ae374e31172466d8828c50c52045c93d15638c91917216464a692f1aa2b642d0d12d49448cdb1d2618e7)
(br 30
(k 7 23 0x25a4ac918dd2324a4748c32824f49a91f26e45c4dc6e91f4ec22e6595950c30d2513529247c6b8b319e4f445d432da23cbf92b1074dcad92544c4341bc899822dc6795b1ae41c4389325e2ac95a9e1964749b94325e564918d74c47388c92320e6d8a99431564ac51d6b1ba36ce3)
(br 51
(br 115
(k 1 0 0x0)
(br 12
(k 6 20 0x276658c923a264978b71ae27c5e50b09b48c6788692f2ac19e65a2e2563a46e92622e7188b8b724624c719535ac32c9595b226a78db13710b14e8993b2b24348e8e313e3a4c3)
(br 24
(k 6 16 0x52891a164ec6e91f12b2cc8c90722e19e1026192b21a35c59a2619e45c9d92b20ea786e93d38c584db0cb1b638c598d72264653112b20a44c919411ba8e8899172462dc5f9551ba464b9)
(k 8 24 0x464598cf18a5fc4f91712b4748f94f26244c9b93b1921365f82991f11e4945386f17e6588f96e2464dce31ba1561ae618bf24632c4f861a3a50444d1716e23a2e48b8dd56447c4f92f1ba9d8658c313e2dc30cab10e45ccf05989b44c9590753c44c5590d1ba4dc8c8d71669888b899186374e31b448c6593b13e16d44cc316e2cc35c61a3a102354868ab10e3749792333c27686ab224a3747492611913623d1325641d4f0919562cd310c31ba7196a1366d86b89aa9e65444d6709b5dc3755916d5ac4bd0b14f57c50d4711311330d3710b54c46487071a265652310b10d5653b08d23220a4d90715624c5b8e91ba5288394f17e2dc868d71665c8aa9b616e2cc6d8d71c69888991121a45c918c31c6414a08dd47425))))
(k 8 25 0x4ec24c7d22e13644ce30b72cc2f88c90e1ba528bf1b627636c5587b22e5ac8592f16e4a4688a51d26188590d2325549b8dd24641cb91ce188070321864ec44ccb12d64446861aaa21c44c9193629ea0889a6e136558db20a39c6e86e8c33242cc658db4c439c659111ba8e88986598641c5f8dd2464c4598e725444c8e93113e718739314643145b8bf0cb14c32d0b0cb54c2fc6316229c9789f1312cc55855a4624c6d8e706f17e276978cf26e4344f8e930c41c869111ce3751d08713630ce306432c8986e9c641432c71a3a42c9786592623a4c4649052cc1a4cf065a263a49b8ab2946d8e70cb125444869531aa36c918b71c63a4c30c46d1072864dc9e94f2564c4378b2ac229cca953031534a08d123e32a3452f12f494d7)))))
(br 12
(k 8 27 0x11d2dc8293728645c9d874a82464918918b92fc45d131132ac2cc9924a0d121a4149b23223c4c91710254c6a8e911624c5594123a374cf125159504948dd26e33c9891f27626e8984ca462fc2f4c520a20a689ae15644c33cd122ea7835d0b0b723282867a1a2cc5c91723a4c442d0711728653ca391f1923144a537232899960c944c588499ae2e49792b1aa5388b89da0a4940d29d94719e5550d23248c48d3113147445c4351123a2229188ca4a898a195f25e22416e9697248c4f94142c33c8f9d26188b9952b25049191d20a374e31ce25e30c4f9732b241c7188f2aa464919311ce434db)
(k 8 34 0x25e858dd23262c9b9231112fc2fd131134ec116599561664c889a2e49426e226919a22fc2588b1262acbb91d1ba67844c8e99e54ca692f2da2e4629190961ac4f87d0cf264a08ab136116494a19531363050b11320c46442d2524c2fd070bf182828889132cc33cd12626b84ecbf29c494689431ae374a091925e41c8291753c1d25c9252324148890b10b35c678b6a562ccc591d26241c2ac949371193243e8c3a1618a8e88597247c5fa266582051f11f32c414d71563246a99514a2e4414a1a165544951927a1aa8b86ba463a448c8ca6247457ca3859a3e46457d551922e45f95b1114348591d08fa6e57d3b12948d1330c23e61898aa64ac9191d20a374e31ce12b2949189798639cdb))))
(br 150
(br 189
(br 207
(k 7 25 0x24c958b31d220c8c89b26a4f45b9310d748c54d1723e2fc4ad1326e26e42ca99134ec2528992b53c4ac8993b13e4bc9892350c32c8393b22e53c8f93710648c871131134ec8595910d35c4350526a4749e91715654c8c8b71d248cc31ce11e2ac869b622e2e6a192529a4ace3)
(br 12
(k 7 30 0x1a22b26596d26248c478bd13e284568a525624c5591f23241c748dd0ab2cc30cdb1ce286718468e947439c32cc32e430c719ae13221e658ad1aa33c919531134648e90713e3750b04aa762ac329432464ac3d88f12335c8f8a717a2845689f0c32fc5c8db1ce6289d8678b895a56d1329a4ac598dd2324c4749070c348c30cdb0c324650c479ae47c738e326c32c3a51d08f22e26d3112b264688db0e31a23a4c30cb0d14aca1a7639cb7)
(br 222
(k 8 31 0x2568e8e31ba2228684d97e256599172321961963e89b26e2c48e8b32864c491a261ba8588c8ab23a374a50829b534e4dcc58ad2c23148f8b14ac5e8dd20e27c598bf216464929170cb44c978a72e448c979b639c4949b885a56276898c510654c8c94325e48c719ae26e0e4bb98f09933c9a85997a4f45394128e14a1f5290f612944d0f2624647382fc8145c4c4b714742c45d5310d2769784a8a321a4644ec992ac4954d10d36c4a52311d0d144c918ab2e4444e31431c64d45e8992522948e9aa3a4c3)
(k 8 23 0x678a1a62374838678711964ac32ca52322b686a26156598659b639c30ce308d1353a51d091a8639c414bf2e448c718b325e30c868ab23a57cd713b2be4bc918b32a627cc791d20e3750b12b1964d48993712350c57cb3111286a786197226e50c6a8cb16623c839252fc8f8e71b638c9b1611315b45dc86a764ac4ac1b10d3448f8832a62daa19230bd2e46d8e731426c749072be47c4c8b5aee4f43554f21a21c889172e238ca98afa4636c978a195b1d261883a160ab32cb892f4ecb7))))
(br 195
(br 57
(k 7 23 0x11108d4dca193b28e63c4f89891f30c50d5325e48c32d071432cc738919b62468b8738bf1d245c828db1ba9a850ccb4ac5b4e30cb0a348c748cf1ba38ca392f14f36c619172dc2cc898dd20e4946d91f1ce628978db1ce8c844d5f27631e679232a6464d792f1ba4ad0b)
(br 81
(k 8 27 0x3a4869111964148b8958cb4ec8392f14122e49461a1619e918658c321a3a4ab1ce0ca434628ab35c50ce30c336c2f5190c313e33c5694d2223a4928a716e41c979170c347c9588f9132563744f90716e5f8989662264ac928b72ac41c67a4639c32c889071664948c9ae286718db1072262cc978e71b6a783b88f90d22627cc3196246b39072322aa4948c90742c44c7497a19644d170ab4ac3446194f22e5b86191322e5f86b9132cc738a19c61866db7a1e8b5)
(br 9
(br 12
(k 8 25 0x13244c688c310b564978d51772263746599e256928628cb2325c865b2a246988678c29868e865865a56a78748dd186464b714d13e33c978dd4ec44c9da2e39c2e45986318629cbf0c336c50ce30f426c3189f1622f432cab1663745c8d72323149788892f13647c9a8d51d261865a0e19e918db1ce286494838b32fc5b4e313b256434979071ba5b89d91d1722dc35c9f1ba2cc9792b186858da10d4ec678a19963a46e8a7a322266b86ba461ae32cab256286494888e925eb684d966136838e709b38c4148b91920e374b714327630c4f92f23a37495a162262fc9a8c323e3744d8e731430cdb1842b4618e91723545392f20e20e5b9370a999e4dccb0cb23c32d1725625650c6a92f47c37457ccb20e44c8ca9e2e62b68992b20e27c5689316654cbf1ce12f30cdb0c3136554b596d38c4f)
(br 30
(k 7 21 0xa50ab3146a8bd19234444cc331e4bc91885913246678839592dc44c61a9e11135c568cb25e3753b0c323a4bc3192326237441aa627644d17095a265cc4f9531665f8958a190b32c598659564d4948dd24c7384bcc336c50ce3)
(k 8 28 0x13b14135c314749864c44dcd10cb2e4958959072dc4aca196725e464c7a9e21a4c46e91925ea986b8b925e3552513b2268b82e4c329c1868997e23e30c4f8b916e2fc9896625e4dc958cb12b47ca782cd0b26e41c9192b13e4c497a860cf32ca114f25630c8c9311ba5b8688cb1ba9d86592b18648c8e9311baa98a991f45c4449d94d24a41c6a9532fc4f1ce2862dc4d88b38c13c658bd12f30cdb0a79372b6504a391d4447491f12654c9594d0c350c6a92f0e948c30c91a0a23e3a4918cf26a8b897a3225e48d071c639c2e48291920e374b70cf1965346a91d1722dc4f90725e37495a161866d8c20a1a264596722e4bcb58889171ba53497a76186c786293e4ac2e48890d2cc44ca19252fc4bc748bf25631886aa626a2349312f41c3a5230cb18a48c9a8dd2ac4bd1916d36c7384d9c62764ac8692f20e374b71590cf4eca991918a63c5b89f24641c8e8b325e2e46e92b42c6d)))
(k 7 23 0x32c679072ee12c2dcab13e5648f9130b12cc44c44d3b1964648f8e930c196a19132322b4479072562f8659131d24146e90e18644c558dd19e5287493b24a65ca18b34c4294a7111196494678c323241cd711f0cb44c958b320e3548b97e39c6d88990748c54ce3))))
(br 60
(br 140
(k 2 2 0x858d7)
(br 57
(k 8 22 0xb310b32c6b8d10be27c5588f2d633c44d170c516e378628b329c27c688a72fc4c47498639c2ac32d6d18a27661883a4657c9a85392515631465a261866b86193b22648c9593150c738629131ce5986592518633c6e91312545d0b0c44ace30311866d8678b70b72e49791724630c9891d1d237430c3192b35c738959661866d84c86da5e50c569251ce32c5e98a38c2e4658cf1863750b0ac2626589a9d21722fd13166166958e715f35c21e658b719e30c6ea161866d835d0b18648c738db3147188623a2fc4d4c326248c749071ba2e42c45c9364ac59865882a5648c748dd2dc7389a9b61b6264388ad24a39c658bd314444918c535c718958d724a30c678dd42c13)
(br 207
(k 6 20 0x3748388e9d244c6891f2da10b24a6ba562f2344a0a861d29a89a9432fc4ac8e91722630c9292f53c50d310811aa918858cb24630c8992515a628e716521a6d8959c62186d)
(br 222
(br 39
(k 7 22 0x9b32c388bd2622e4919130b31d24146b9861d235ca710b45c2f46198a23e46874a6a1963545997e39c5045c8c322e5b8658d515a3748392525e45c73a9e26230cdb1172261625c93711a68865862a162ac44c989860bf23e899312cc2dc618cb18a354b914a15a4442e87124a6b8618d516e33c8e8dd60c474928c323e48c9912b24a53497907286a7874a6a39c41cdb22c54ce3)
(k 8 24 0x474988dd20e32c33c61a262542f4618fa1ba528619562865c8618b11566b8e71c636c31447d132864c49a88b92b186b686594a25650ccf1531023548689b1565b86192522645d0b1432e4738a99c614e6d8260e91864ec9794319624a8586b9254444aca191e23a838568e93546883891318a1aa6197241439c44ccb21649462a1a1962cc4f8e722e41c5b88f0c64d46290617247c9590b54c35455a462567184d97936c131b45ac57d593666248f889a924145256d1254ac8b94129a28e4bc9d96e12b32c8990753c32cb692f22ead8898cb43448d530c536c36c8f8e92825653508699644433d131b648c6a9311cea18959c62d62769286ba1a44c9a8dd42c2b10b19630c4c465a7639c5f8b326a0e92b6afa2620eb385b5254ac57c95a3e20e4ac8ba9e22633c588b717e4ac7393150c42d530d71aa2ad2313538c33cdb07d17a23aa69070e22b49288d31443))
(br 33
(k 6 19 0x6189ba262e45289b17e54c6e91f29e216959311ce24a30c8997f2e629c6891f26e53ca99ae27653c8989924a3443e8c926239d431291ae2fc558d548c48ce30cb36c4c48e87d1ce2845b8b924a2b4c5)
(k 8 32 0xad8cf16e2fc9a8e716647cce97125e1aa9184d9ae1ce41485907262a181bd2b1ae27cab1c61866d8658a50c64d44690515648c3a4c310724a85833ccb18642c9b0c323a888db1c6278688e71863a49192b2fe45c92a261562fc498b32a61c45b91d286354839251ce38c978db53c26c174b916229c5e89a8cb2fc26cb313b2ac4ec630c354c3a52f2461a237444cc311a6789d9ae2da958e70dd0694ac9196e1866d89791724636c7398a23a1569d94311744c97ab62567182f90d24654c4792b31e43c6289f23a41c978dd42c2b08291123a41c539a32b26ec9a98b19b44cad96b25e4ec35d8f13b27c354748c61aea98a1a563146d865511494475411352268b8748dd2dc3744749924a45c61a161d235455a4622e2cca98ab1b641c9492f53c54ce30ac6d))))))
(br 54
(br 57
(k 8 27 0x5c9861926593523245c35c1f5252328586594a41c17a568d720e89885a3a3a46e8748c523250d310d71864d45e9191d2374930ab1ae44ca70c916e44c539311865988e9051862ccbf1ce132494db10706335c6889f0e21f432cb717a4c48e88e84fa864c4c30b73a46e89488f98644c988d12cc474678c329445c44d0b12f4746b9721728c8a193b1869a85b8cb1864c4c51ce25644c929432fc4ac9d9b60c823c89a1653c6a93b10526c5294d2562765b8e920e3742da8ba622163a46ea3a25632c8e9131ae5c8588c30d62f45b8a726a464748dd24c2b26192b23a4c48996611e344898b32fc7389593b36c2b1c620e44c6d8e31a23a52313123a5648994f0b94dc6b92f18613e19e8993150c4946192b1ba27d3b12b10d4ec989172163a46eaa61564ec9891d26a3a46e91924c2169591d26244cb31ce23a30c8b8b32fc4ac7489b156918e30c336c31)
(br 69
(k 6 18 0x61a0a45c978e911d226888ab1ba35c30cc50e948c738db0cb1b68388e8afa2223a828c9156314739661367186e88998633d0b13517232519)
(br 207
(k 1 0 0x0)
(br 21
(k 8 31 0x9a84dd1144c748dd20e11a8e88e94a4c45c8e70b935c41cdb0cb1ce36cc51251d239d1711318a36d2b05397a8c8474cb0f624c9796b0cb68c9d91713e1965989daa64ac4dc4098a0e26a8598c318c435191b61ce4ac6d92f23c4748b8e72e422e8892f2824646a9252ac35c21ccb16627c55ab6ed835830cb31964d9671ae354c793b13e2b244c6319245c32c8d13b196a984456d1c4959351b64c432c6d98a1ba8e86ba3228635cb91ce1262cc6197ede88290727645c3d92f15647cb70e91aa2ad2312b26a7186b89da265dc569532b24acb594122e4645291d1ba41d0b)
(k 8 23 0x5986a8cb50c8896b15924a5050b12b2168e898a2e1864346592b15a14a4993d262474739291ba9d864a320ba2fe8891724a41c74a2617232c9591311e1726a90720c1ae8693125645c6e935216a986b8d5156918b693538c4bc618e324a6d8a791d12917750d1325e2fc32d3b1ae1ac7389d956186c789f1b61b6265350e7196958618e71b6628b68c545c54c558db22e9184d9c60d2374659712464ec264ab25e5b82f92f1ae24a8789f0a9996678dd22e8585c8c946419)))))
(br 12
(br 69
(k 8 26 0xc31131866b93b1963a48e9310fa2045085b94a3246e8988d7186464d10c348c738898c32465f8558889ae474899371ce628559b638c41c6586b98647c749190e944c44d252621965389d91323e4c4479a2186918748b719e8b8e70b70c332c6a8b32465f8db0cb19e24c618e716e2ac6da9e136718562164ec8e9171d241c4d931162374538db10748c374c922639c1365b9132325f889905216598e31cc42c479371ba3a46889f25e48ca991f0cb41c41cd520a2263444d8d51861aa92a1a17a8c8658b320a4bca70e924642d170cb226494629191ce45c83a9e2da718db19c35c1f5252563a46e91920e1864951326220e43489afe1924151f0e916e33d171ce07d32c619172324d49197e36c44c41d4322e2345593518a464738979b6a78e313c32c9591310742c8c8d71662f4b9)
(br 57
(k 7 19 0x264474b71623745686e94a286898b92621962e46b9a22263a4978b113e37491a2e17226cbf141196344929312cc136658c52322cc9794e39c4149793123a45c4650b2463a4c30cb0cf44c8694316641c8c92f24a276618e753c4ace30e32f2494db)
(br 51
(k 8 20 0xbf1133149188996633c44cd72560cf32d431ce24a6d8e30629ae306618bd20e27c5291d1ba8589aa3217a0fa658c31d24649a8dd0d52fc738e31b617e162618e71c64d84d8c32cc30c30d43256494898ad1b639cc50bf1862c47104c324628cf13216244c749861864983e92b12618c4396618a32c3789319e30cd71ce1866d8e31250d21f48b89f192374b58bd05330d0b0e71928c85628639c6a9192e42568e8b927618cad9791321ba5284c95645c8c9311ce5b8738c30568d22b88f12632c4a923172464d1)
(k 8 32 0x7d2e49186313e23c588bd1ae4bc889072be2b4748dd0cb05717261966186648a7a321d29a85890b45c1326198a1864686194f2624ec6e96e14a194478b9344314af94323253888856a8641ca092329a3549297e39c2cc6b9311623245c8930c644c3148991d2462949786326a61874a2e4644688986196632d0b0a522630c7491d1ba6786493b15a3554f0cb18a2c45f8b314e9589d9231863a46e96e39c4ac8993711e2e48c9a21586e96d26a718a78c31364c49a9b62264446a92f2a64946e8439d220c8388396e1966b883a461965f8e70cb2cc49473a562568c832ccf13e48c73a8625650c4392f24630c9310d1566d8b69c6282494868b31362e46e8bb9864648991742c43))))
(br 57
(k 7 23 0x2dc5f8a51623744d84d8a534498889a4a24632cd711324a5c8898992ac5ac6e925172344468a524c1f46b8b9262294a712b1ae564989132cc738b693124a5049a8d711a2f48e91922e2944950b23e3a4918e730c2869598919233c868d51364a489889a3a3149a8ad22e4647392525e41d4f1c61c6494db)
(k 8 31 0xb919e35c28d4313563c59ccb1ce286598559b626a7185c8cf11a95850d1124636c7398a276314b08dd19e38c92a2e2b650c9193b1b65b85c8c946449451cc325e23ca095322e3745989f42c474658d52161ae61861a262266886194a2f2d486197218692864a621968b86592b56430c8e91329221cac99e1964ad4f10b22e18c9892f13e3753b1ce21a6d8e315327648ca18e31b65bb3e2186b9532d62349b9310fa29c388b922630c4d91926a1866289d96e13b32d1711934442c9f1ce11d44cbf0cb2565046b90547c1262e4d71922fc73931136a18408d5156918858a19134ecbc838ab65ac8b9190a54d430c4c8ad17e6285591a39c45cb71230cf44c929361ae1f492a5620e374474e9186495410ad16e4343288d2b64d46293711e464d113c584958679251922ad132a639d4f16d38c2e6618a9a9e38c929b615813)))))))
(br 189
(br 207
(br 115
(k 1 0 0x0)
(br 142
(k 5 18 0x52860a9a4449b92f16e3548395b1234ac2269da1625244db916b5dc9a9171d2256a08dd)
(k 8 30 0xd70dd196ac9432264d49e86597e4dc32d5325235444ce316e45c4d49b90f28e54c9e9172be414979291aa2acad91915942c7498627a35c41d0b21c32c32d2b22e42c43a761c69184d94310526e57cb588993656ca985a9c648c4f94117a3a4c32561ac30d0b0c321c558829232165949793d1c66b850d4f2268c856d1311e5946a94d25e5dc8f9072164ac719591d23748d16e19630c53d131ba9d8d221a35c6e9231c61ae38c9493b50c4148693b15932cbf0aca8632d550d74f430c71a9e23235c25e61a1638c9e88f2cc5548893d21a5b4b28e344c7d09ea9e2ca9d8409ae2c45e8ad12623c978d515642c8395929a2dc748dd2942768792336c14a658e310f36c898c921a3748c8d74c444c2cc6194126e54c899ae48c5b93129e24a9d886a8618620d1709b2166a86a8b72fc43442cd514a47c8b9190a544c628b720e16e988e932cb9)))
(br 222
(br 109
(k 3 6 0xa14ed0f23224a988e7)
(br 115
(k 1 0 0x0)
(br 113
(k 4 9 0x18613691861a2647c1f51729a4ac6e905)
(k 8 29 0x107131434858919d24dc8c86899e3749289d8b92fc4d433cc11d24dc8392527a4749887d1728995311110b166979372624f442d4d08f29aa0842cb32ce44c2cd471a25849e9312762fc8f8c510628c9ba4a232a78889366b85f94e1ae42c21e95886abe65d3b14754c0a557d3b2a64746b8b34dc2dc9593124a2ac6a8b923241d4f10f26e47c5f83153b3248c9172162e51332c32c8292920e434568c50434cf44cd10b126433d6d29e24c928bd14e2268b92f0fa19e6a8918629965c89f047d3b32cb70b72cc3553150c2269b90f1ae62ca493d21a57c4352f23a21a858a711132435d0510f54c2cc898a74a45c84dcd72ac2be89a4614344d1910d4c41361c8b92be45c9796121621a3d9532522f44ec8ea8229c6885726a216598ab11a60826ca30f64345c97e1554dc4345f96d44c9294717263c8b88ba32286a9855a6227a5349a9312822951d2b619e859960d143cb711d26a414859aa3a4c3))))
(br 12
(k 8 34 0x438cb0f610d2fc718cb31e4bc9b95f29e4744f9410d160c5e8e930c4c47d031b526b84dcd71ba2586587d19eb686194a0d532c6b0444c34345288f2461941026199e24c748d509f38c6e91a12950c89a561aa48c6592b2e42e435c5c91d1c4b30c326a3745c8d72ac30cdb1052c22ac4951120e3a448cdb11e4a46e89d8609864c46d92522241d0d1c611117a9b85fa4641c748b314e494b08a116a1945c88f1c6375130d547c9b1ce11350c5b4979ae48c30d311b639d1913b226186918990c328c5e89b14e2265986197256c3587199617a3285e91e27650c8892f3242f464a56286868494659862567195636c7398a2564ec91841a1e4448b87d16621c838e9186142194db1c61b6354918e329e9889891d23c6e8e72dc49435d2b1252cc4ed1322e54c919352823a46e889a3241d0b)
(k 8 27 0x42c8f8d12a648c48ce91ba4649b89199e1569d91724a1725f8b096514f4d48e9252b65543587b1164c49ea2629c56c5e4ab28222c838831112cca7888a4a2fc2cc9b35c25e5fc989ae474af85c96e53c678dd22e2fc93087a5651c2946295f2aa4f46ba9e21c5f90712b2cc4ad1f26229ead855ae610f4ec438d722e4188f09a91d4ed3708ca62c586b93623a564464c922e554858b944ccb0d514a46432cc12b641cc5865a6248c414d72fe4dc4d8b08cda263548699e27cbb92f0b72cc35d5350c2ce4dd432f2554a095b2d64d49e89b8b949443d17087a2e4353116b4744d8aaa16262918a190b464554928b3a86584888bf2b645d131473a4c30ab22e17e6191d2264ac6e90538c738878c324626c4792523239cdb))))
(br 57
(k 8 29 0x6189289d9964bd0d14a14311a828ad17a2fd1f0a544457cab1434ac749070af91133c5092b22e0a3234c944c33c898bd2564147488997e41c9b061a0a286899ae19626cb310738c6e86b8e31d2918e70bd1ce6d88f88ba2644430d0510536c918e923a38ca08dd4d426a9d9252864ac838e310d1c68989b26236c6e8b91ce628749432be1728693119e45c414c30e92ac888e30e348c4acdb0631434ac3289f2a61a2948a330e5cc345411052849e9352622f44351119e23e8b8ad25e31491a760a1a1a619923747396e26250c9188b98635c8290d2a61865c8a7a8239c6da3219635ca691d18a62c9a882895a82b69771924ec3250d19e21e434c322e22e898e92323750b)
(br 207
(br 33
(k 7 29 0xb393713766c9295b2624eca4a26192418933162ac9791f1134ac2355311335c26cb31131ae2f45895b2ee2cc5692520e4dc9895313e4bd431c61d2918db1ce2463a4528db20a4ec718dd4d42a68f8e320e444ad8db17a3a436d0d1ba5b8618959c644c478dd21a2465c8b32922b46d8e731454ca794120a4346d8e71928c8564b523a20a8696b1864d47491910f4946e8a192523241d4112b32a3a54d14345d0b)
(br 115
(k 1 0 0x0)
(br 109
(k 1 1 0xbd)
(br 48
(k 6 20 0x9d9591564348c8599a235c41c8ca163749186597e44c44c6e91945c2cc5f92f29c4749d91325e3748c92314a33d6b13711d44c8c95921a2dc6a8e930c2225f91949432c9591320e2cd4f0b71ba4953112b1ba414e3)
(br 51
(k 8 19 0x9594322242c8989f24637444cbf13538c21435d0b24644c5b8e930c324aa93731445c294d128233c9296b1868c86594310e5ac35d0b10d30ca98e324616e4d51d0cb11e47c718bf44c9d0aa94917e8995925e54c35c30d1350c468b710b47450ce315948c32c598e34c4b508ba2638d4f15f1864bc858ab16e27c678dd4ec1bca387191e5fc3746ba3e48c35d2f13e1ba678718b32fc26e6590b1ba48d3b0e91c648c8c91321a618ad86aa5644c7185597a29d4f0644144152b12542c889171d21ae83888aaa2fc648e31ba2ee8c9230b31c69885b90b1ae3751d0c91ba4dc4dd552865248fa261964648e9171723542c48d12621c558c515538c4d8b753c25)
(k 7 20 0x5991322e2fc6294324623c2fc8f94f28627c978d741c50892a162ac718a48d14142ac8591319e30d0d0cb16e3149799237420e5f8cb1ae33c508ada2238c38c68a0a16e30c5fa1a1ae8586a92f2ac38c658b73246e84a22635c5c8ab4646d))))))
(br 12
(k 8 32 0x23423ea19170d54d4979252223a4c311321c21a468e926a67886ada0c34351d1ba186918b308d38c1869d87b0ee23c0ecd11421865389aad618625861a3a41c4996d2461ba438e31663188985a91a3586191311333c6e94a0c6354b90cf20a6b88e8b31ae48c71a5611a4ac829491122cc868469863745c8d724a558e70e736c2865dc598ab43429ac78b347c50c61a2628e7493125648c4449293135c48d0709da0ab68919c636c738dd26c48c45d4f2822cc6b90521a2e46d8e746448c898c124a53441d8b1ba2b454ccb1375b432c6512350c4792b166246374959c61923756121a1866d8b91ce62894859cc3414679352da24c518c925e2cc98887a3a13655886a22314838e9246262718a7a323744c4db1ce5b8648aca4a4a49a92b153504918a523a1ae838b71ba3a48c89488f44c48ca18ac986504a999510e29435d1923a354748dd33c44c8ca2e2924ec6b9072be28e9796b24645c6193563d0b)
(br 222
(br 81
(k 8 25 0x618811722a6658d72c22328691707d25244430d2314242c868434814648b96110c1869788c90d33c4f8b30be1025b88cac220a5c88b90547c670cf23c434529923546e8689172fc7385c8659863a46e8c516e39c4795627a2f45690d4944ec1ecc306baa644c8e9961dc5986b2562944789d91d42c30cb90cb0ee5583b8cb10e2cc9b1ba16225632ccf17e354868c513e2dc35c6593b1d26185faa613e598618d716e558c593b13b44c6e91942c30c5f91323a8b88639c31462c9b27650c9590b12b21630ccf0b922642c6b10b2464f8a9a9e18a8b8a7067a563549b87732c32c6b95603ba5e6186199e29c8386b07732c44d4f23e2fc42d530634ec5b88c8e918a8b8374cf19647c5f8a729e3152b10727c0708391335c748dd14e2fc0f68990513e54c8b90b1d26183b9411363148887121629ccb04c2f4b31ce3396a16a718db)
(br 69
(br 54
(k 8 27 0xcb11330c308b328616e858e914e23c508ab20e48c53ce310727c19caa8c347c3a4cf11321a5f8628e313642cd70cb16d30c528891a22cc9a90b24638d051ba20a1ae528c911a2dc5c94146430cdb1ce1074dca1888a766249792b0b52dc509350e920aa0865a2e0de44c82a161ae55861847996474898b92fc3a52312326a718aa9372462e485865142628859131c6264509923742ac41cd716e5045ca3239c39cdb04c30c5250514211e898919072da4ac67a6e20a8888891731448c829172ac444898cb11f2fd0d07d26a2dcc91ba39c35c739232822e5190e736c504434c319e3a46ea16128678d70f624c9789f216284568c51922c45b8bf22e19642c8ea0a50435c658b72e444cab0cb26a4c49291718a5545f888a822e46a8b72163a4c30e948c50c6b9c637442c6b8b92828c8e70e736c2b)
(br 90
(k 8 25 0x74840a225cc978ab0ab48c2ad5b11e2e46a889a0e414a98a39c61c633d2b0d718a186898e743444c868ad4644ec8b8e3226a188998f12f30c5b8e91363750b1b621a2dc4d4cb18a3448c8ab2463a46e90714345c23cb306f13b32d130b91ba4646bafe1ae3748c8b147c2229288ba8624c9792b13241c588d515a2ac5b8c553c30c959132465f88b9131ae344929074c45046e9c639c6d8562262866190b0d14bc6788d26a3246283888d18a9b8dd1134649186191d1ba41cb711727630c929072264446e8c553c47418d3b22648cbf12b0cb4346e8d11ae49483a62186718e71b62784389315f30c7189f18a2545586e9232dc32cbf8dd56c2fc8f13b2262648289547c9785599e136598678c32262cc710b32866b8898b719e41c748dd42c226619312168c86b9131ba4648386191750c444c512b38d4f1ce36c67)
(br 78
(k 8 22 0x26a4746b8389722846d8ab24644c44d3714f2268c88e8a12329887190b1d22ac6d8c614e2fc8d1371ae4c45c9193142fc7199219630c528ad1ae42d3b1ba39c2945c8a71563a4898dd0e948c4ec898632465f85e8b31562b4629ae38c6d8a18828e242c2829e839264c592317a1ec6a98639c2b0b91864dcbc9253125b455861a8221a9d8d718a42c35c5e51d27638c9a91741444cc91ba26a5b498a3219630c4c8ab15a2dc498b32a63548386191750c628e353c738ce18633c6e8c51ce50cd1)
(k 8 23 0x5c9072a648c4dce91c64d488865a1a36c4350b0619961725fa26186434899231562b485a76222494568cb20e36c5090b31444c468b7216648619311d2494678ad21636d1914318a24a8591927a38c569ae39c6e88b861a4617a8989908221a8e86d90e26e48c1513714444cab0c329438d410cb22645ca0a7619644cb921629e16e5c91d26a25e858db1c68282fc9b1b633ca10a50a544c314e332432c8590521a4c4648db4644744950b232284568e318a444d71ce37425))))
(br 33
(br 90
(k 7 21 0xc31369d9231d2374538bf20e4644192b08ea265986e99e50c738828dd38c48c748b720e50c739261362226b88b9671661dcaa8d718a464c311a2b49891d20e25228e3b92b2da4648b865172898e332c57c48d2f25650c5b91d20e374749190c944c2946199e1aea9874a2e858db)
(k 8 24 0x5f8cb1922c46a87499e2ac4c8c51ce2dc71871a4613635d0b07512a59c3b8b30fa46442c8891944c47ce910b2e4498a0a462925e89daa6354719860e9464688c51ce23c6a8bf1c62f46ea2e172434568bd49432c618658618c62845691d1ae45c6e8e74ecb39192561834ec830c52cc1965287b17a4344d8dd17e4446488309b2cc8e8d71ce8989792327621c618d724c4ec9a8dd20e4642ad2b54c2cc6a917226494979231cea18889411ba414e30d710f4948c95324644c4354319619695861a7628ebc83e85c9862658f0e945d0b09430c30c2524639cdb09d986256748cb24638c9287191350c838db0c30e22be889230b141c568e71b64d49b0db15a4f46490d46432c2353b1d236c7194317a375170cb0c329c4d8b322639c6e8a11722b4c508ba9a41cce9192da4f45e8b915a374b70b704f226619171d2464928dd42c61))
(br 21
(br 54
(k 7 19 0xb30d744c828d522e48c44cab2864ec5f84c8c51aa2acaa8a51722cc475132463a4c313710d4eca992b16d4144154320e16e3a517117314cb12b0d750c918c30a54ec3d8ab24c7388b90520e44ce30cf11335c5c8e7464264739b61ae286af93b06b9869789d93e294a091d2f225eb5874a2e2264784791d2dc6e848cab1864746e8e933d0b)
(br 63
(k 8 27 0xc329e4ac6885699e204348a522e4c49190716e3a43a51d18a1966b89891e35430c6a90523a5c8dd1132fc504e313b0cb35c6a9311924748992f1ba1ae9186e96e25644c97a9e45c24c959232fc26ce30cb22242c8292325e5ac3d93116e464718d530c9d0cb0cb0ab4ec858e930c32d1d2561ec6e86597e19642c9597222614c32d3b18a4649195b2562944787b35c54c9593b0ee44c4f88f16645c1d90622635c5c8a51ac44c30d8f2ce48c958619ae186528b126c4146e9c65a8e70e313a39cdb)
(br 39
(k 8 31 0xa716653c6192320a2828c8a12522325695323e14a688b718a26e8388c91d20a5c84d91e35432c8993119e4948ea1a3742cc658c335c32cbf05e888a4a6b9130b91ae4bcd126247432c568dd4ec44d170ab48c48c43ad626245c6e9231325b8898d729c314498d516e234b5a9e08144c4687b23a48cbf0b911343c8f9430d1414a992f11348c27a65a32232859861286791914a4c43792b1aa41c569231622f4748d112f2e435c9f0d12269a86598a2344148c96e1664786b8d52328f86a94214a29cc91ba226126658b70c64ac5986b2465f93a1560f6858b720e47ca18a72561ac4d8931662fc50c8593517e4944691922e4bc4ecd516e3144c8e930c43c9591320e1c4a191911345c628b390f20e4750b32cb51132565ace31ce26239cdb)
(k 8 27 0xcb1d21ecc31362823b89f2a61ae379230c526430c4fa7623e4646e8c545c5b865ab616e32d2b0b31964444d9053442266191f20eb589e8bd15a435250b30cb44ca18cf1aa232558c516ea78e70cb2fc30ce30b31ae33ca79530e25ac9d88d18a50c5f85f8888f626c5b8d11aa3a4c311d15630c6e92639c30ce309b16e1f45c8871ae1c443cc324a1d28b8b311731445d191172b4cb12922630c6a94d21a3a48e8dd42c250cf22e32c6886b8fa2cc23c9b2622e44dd2509b5ac314a192b24a2b4588b3132a786597e16632c9794e2322fc4ed1111942c5592317a1ec42cb70de27c6a98639c374e32741ae32c224c342c44d190c353c2f88587219644c6a89f2b23e865a76374464b90cb21635cc50c54c48e87487d0c64746191a26a2da618b314e48c588e21965f88e8c31ba47cb712322632ca791f0ee50c9d936186718e72d44c4db))))
(br 54
(k 8 30 0x538d10c34445e90713e23a7486b95a186388a19722765888b9421ae82830c8babe558af9432cc41cc91ba22650c5997e27620c63c9b15624c6316b2763589da4638c3a4889172864eca99231132fc719051ba9a8468e34ac7385e93536c21e6592b2462cc718ad17236c7398a15b33c7492528239c6da321964c46196b2a6474b992310e13e53c919532569d8dd0dd1367196e24624a6b93b2a627c5dc8e9664d49588c96e16630d2f11115f32c6a92f16e5584d8cb24630c9ab1e11332c6191714a4746e8e933d0b)
(br 48
(k 7 21 0x17235c44cb32a6414918d522e29c2b4c509b2fca1883147276414a98d52862dc4ed2f246464c305599e2cc6192639c2ac9589b38c4342651311a59495895a9a4c46494118a4f4415171112dc2dd0711f27a2e882a322b43a44da3a6588c8e736c1ae678c31964d4b09291aa2dc8e8e912f2e450c979663750b)
(br 109
(k 2 3 0x43c8c8e7)
(br 63
(k 7 23 0x8994e13a6788f126294988d52462f4294ad1d247421c5296e41c6e844513262474b310b23a1865b8c52e4534a18d114e4945689920e4746292311e444d70c323a45c9185ea265f8a192b1ae554e30b719e2945c8d70c10a647c628bf25e1ec4c8d516e3a4c309b20c374e309b23a4ec5c9530e92b2475350cf35c2dd070c347c989965a8e7)
(br 39
(k 8 34 0x13b18653c8991926218c8e93517a234344b70bd41c568a09d217244c978d54dc918dd12517a20a5389919e4ec26c6b11248c319ae27645ca792b2164949b91d0a51928988ea0e2268c89b9d2172434649370fa989231ba0fa4f4869132521c46e92315a474889ae128879111924dc5b8dd2462e4c514d1662ac9e92b21a4c43d91d26e27c5e91124641c748ad1622843a4d509b186464cf071344226658b34d46e832d0b3242ac630c32226287491a0c329e868c522e3a4918dd20e5b93a16730c9884b17263c4f92b23a186a98d72e61ac499230c32ccbf14309b35c6795f26a1363b8930dd474c79170d754ca79310dd4ec4648313e166539230c61c46288d11d1ba5b8678b32fc44c858cb2a64bc8f93127645c5f89298a48c4d462a2221a4c88f9aa3a4c32d432c959050d6718e7)
(br 90
(k 7 20 0x4ad132324147186b25e50c678e70e324cc7871a4627c8b861aa631e24ca9a76182444678ad1aa3a46e84d9c639c5b95635e232b6871135504538651663a44d8e3113136464388c51aa9599621e4ac4d52f19e354498cb14a3a46e90713e4750b)
(k 8 23 0x6b88d26a54c5c91d27627c318710de2dc45d0b1321ae32d250d748c0fa658b311a2f4294d11d22e46a9861965f8e70cb1ce35cc512338c4ac4c54710b30c4a430d0d50c8e8990c32869b8a392b23a65464a2624a8f86b8c31324755309948c35c494cb156374919131264a53b0949963545586f13e23c5392f24633d1712b0c344c838ad2862f46a86e99e1965ba9e10f44c9d8ad17248c838dd5ac738619432564145c8e71ba6889591f17e374e309438c958b310639c678930f62266198f13e2b68b9532462221ed3b0c5222354748b72ac324828b728256ca991727650c9588f17e33c294d124a22662996136166618632265ac8b89f14a3a48e8dd42c9d)))))))))))
(br 81
(br 109
(k 2 2 0xc4c3)
(br 113
(k 2 2 0x828dd)
(br 115
(k 1 0 0x0)
(br 33
(k 8 21 0x26c8891d09b30caa8c516e5048c90b0d11862f48c8a74146e8628c348c23a678d718a2f48c931226374648b709948c15c48c3b1023a45c89f30c310311a230c9297e19e2861889310e4bca98b116ea78628658623a45fa2e186434838b32261868586b8d61022dc7b25650c4747490d1ba6786b92618648cbf1370ee4949893b23e2cc8399610532d4f08f45c8512b1d242c919aa19e59c618b70c535cab0d50b3186828c911348c32cab123232cb8ac91e20a434be91d4dc23ecaa5237442c95aaa28e2928588716e4ec979351625dc9191f1d23748cad620e5b442d3b2b23a46ea8219e2c45b8b93442f49e90d49432c558d718a26c438b7166a789d91314e2f47491d45cb5)
(k 8 22 0x294cf1ba1ec538cb17e16a2cc6597225e2d48b9a713e54cc303196a2769189913e30c599ae19e32c618871664d83b95619616a678d514a5645f8b724a23a294a9a761aa9886a9720f6538958b71bc4ac598b72a6a78658b313e4c4589a219e8b86595621626c26d3719662ca98ab25e47c4f986188474cb18a41c8893512945c8c96b0d71ec23cb3865a2e558658ee1864f847855986a98618a6996388325131ac32c9592f13ead8344cf24630c4393613e5984d92b2dc4347490724a4646e8b342c85)))))
(br 69
(br 48
(k 7 22 0x618b331623e718db0db172a18718db20e21cb591d232658b5a9e16e41ca191918a39c71a5625630cb9ab61c6192659191ba48c32c6197e50c73a261964f4508a719253c4992526244c8b92b2464bc558cf0cb4746e8e74ec50c4d8e318a2cc5691d0c5444d70c32322dc678e92263750b)
(br 39
(k 8 25 0xcb16630c9e91124a2ac7491f22e48c8c88ca264c47187191925e6484691928627c629234dc6e8898c30c348c9d97e16e3545e8c522238c6e91953c4ec2e45ea0a23e618bf1c648c48d3119226233d190c32b2465171ba1d242c9790724630c7193122e3751d0bf2324dc918dd44c32c719732be2846493710644c5f8dd232232a9a9e1284453b24638c5590b1ae17242c6191d0fa8288e93b26e4c50d08d246898679421c632c979923742946494119e43482a3228644c418e31ba4654f27435cb695910b3144d91d26a46442d13262196648dd09b2322c44f92f18a9b86191a48c42c559231d25b86ba9e27644c9197e1867196a2466d8e7)
(br 33
(k 8 20 0x5045c8c31054ec4aca18c51729b882a3e4c48b861a26324718978cf48c6e8618d721a8c86785b9723a4719131ba46447432c4f89b142a08e335c45d310d71c65382e5132764bc918e313e61832d3b2264c46e9a2128658cf186314889892be2866a8b316e33a8c8918c34d42597e13b42cac89e9863a44bd1f13b45c599231c64c46e9070d724642c718dd4744c5190e915a434478cb13232471a265a85b8930d550c958873164345992f15638ca9a9e39c50cdb)
(k 8 27 0x11314732c678e71665b4cd94f2a626a718918a635c9792b06e91a23c6b9561baad89190522245c618dd10e5b8a78d71ce54ca08b94646d8618d720e47ca79231b62e489a860a532cb089f17a284538ad15635c5c8c522648c6e8e74ec44c6b8b71d23750b0b710d35c4bcc326a4f42e5251422ac5f91714a3a4838e31363246e84a5430634ec958c54dc918af90d1ba98846861a163a4918e326a45c6ea3a26250d190bf2864dc9d88f1ba48c8f95b292898658d51722fcc596b18a38c6b8b116e4bc59953156a78619b639c2b))))
(br 33
(k 7 25 0x8985596d1432cc9292310644cd72b65ac6a85996e4c42dc679a2216ac91706ba56a784186aa569d86b94e19e5f89d91f14e4644bd0b2262dc748b312326c26c7499e1a28b8859aa2fcc306791744c8291d14342c5f94f31e22e42d3b15f41c2344d867a164646291f4accb1ce20e48c6e90538c39cdb)
(br 109
(k 2 2 0x618e7)
(br 54
(k 7 17 0x41c8b88ba8647c30cd725e5ac91859892986858619432163d88e8cb10e30c3d96b24c2ccab11f19230c51ccf22e464958dd2461362ccbf44c4dc958b32622e46a94331656ca9a9e0f62a61d8ab2162e6958bf13e45c899231ba9d8e712b24644ce3)
(br 66
(k 7 18 0xd71562cc5f850d0d2222228989b9d23144bd2310545c6491930c35c4d8d619246486859a0a26c6296725641ccb14327654c978c31ba48c3d891956498599530cb4ec6196e39c48c6293538c45c32d071d230c899252323750b)
(k 8 25 0x4d897a162cc6591f13146432d3b10b2824c8658e2282468a998a48cb58748b92623748c9232dc44d4f046a261ec9d88f23e27c5892f34432c8f92345c35c898b3262a184d8b313e1ec9197e2a62cca18e916e3149191914332c0fa258ab25e345171472328598626244c8e8dd38c738888e921a3148b90b11d4148c93107d294918659ae1ae4786196e35448c828ad0a1474b90b332432cbf0c338c6e87493b17235c3d93114a20a85865a263246e92306f2ac32ca722e1362ccbf0dd38c5aca193b216464919530f635c42c9197226c71986188598d72164645c93113744c918d51ba324628658992dc8b84d8b32fc26ce309dabe4bc928d116e4645f89b1c6354c3274226658b717e464a186597229432cd70cb2761ec858e930c0ee8992331e4ac529361ba7196a39c7f))))))))))))))))
(br 150
(br 168
(br 109
(k 2 2 0x8392f)
(br 113
(k 3 6 0x4744155322e534958dd)
(br 115
(k 1 0 0x0)
(br 101
(k 8 28 0x444b58c527a30c649490fe4948c95f13621c598e91ae554a18c39252a660caf8e9232524be89911e3445c9312563253726a4a44751f20a1064745c9371462cc8f8c941c2869d91d26e2929582e4b54642f69d8c3a6e618af8bda76aa94115949415e3991e858bc861ae24c4ac9a32fe654479650c39a311a2cd112ca5fd0d2ee2fc5eca1a9e2e4294ac8c96244a44453b58430d5f10b4d453cafad619e46517256061ad6a7a3a23a8f9071293a426e679a249513)
(k 8 37 0x2325aca392b1625249e87111e2e435d2529e1134449d95328686885a8219e508a718a3746888897e3245b8a0a0e4d49891f12548c3245b9232a64a4528d11728b883a3a1ba1a295a9a11324a4750b2cc4948c93723e53ca991723a21667a5e22241c559aa12344ce902dd0d0b94950b22237474926246828b592f1a21eca991f22e53c9d88ba4624a8993116e14344d1923a09550cca98f2b251cbb8264c519f17e24c538e251c398ab2529d8a7a2e2ee45c4995928e3d889a3226e979250899ae5ac97a164744348caa62945b9234442fc4354335447c4dd133a4c3)))))
(br 159
(br 81
(br 113
(k 1 1 0xd7)
(br 109
(k 1 1 0x153)
(br 115
(k 1 0 0x0)
(br 72
(k 6 18 0x1130c911a8b9371ba47c8391d0354c34350b1132ac9a88f96e2169589a8ab216828959132cc41488a461862cc559253a4494a18d729e5ac9796d23a4ad19)
(br 152
(k 4 8 0x11111130c354e91661aa95889a3254c35543)
(br 222
(k 8 24 0x8621a8989b1114dc6e93520e474a09230c33a495862a4a292b684694a08682889a3222648c8b9721d24d48c8b7172314ab11d2265988c9131323749594142c4ac659612164448b93b2264a46e885913222869251132164ac8ea320d274841ce92164ad411e442c585132564d4979171135242e51d2e23748f89e90b4a44452311149441c92a82166748959112168c96a21641c5f94325648c3451314222642d4911149420e8592350444cb31110c3474929d220e4449299622e42c9591d4643d)
(k 8 28 0x5c8dd28644c33c658d125e41c4c85f1922c432c898f235427cb915621c538862165b8868868862c4a092914e2e4828d123e474c30b718674845d3b282554bb84da565349793d10e50c918b723e44c6e8899d225644c8e8dd19221ccf0c42e45b50d25647c30d1325e534b08871ba2227486193619647d2909441ca191324623a748748bf1ac4352b0c329c30cab1072226587a21644cb313b107474a50b72c222688a321114ed250ab25629289a9e2464948290d23a4bc838b30d632cd7)))))))
(br 189
(k 8 42 0x2564ec1963a44453722e678c9292898c517a1d25b864a16216a992313e29c3a4ab0ab11d3a4538d124a414869661aa4aca78a9a764649b9434c44c48c97313641c5f89d9064949794324644c5397222632c4f92f35c2b24ed0d14a29cbe94729e5ccaf8b72da4f4b898b262524a093511346453d3711156c4948c956216948b097224abf82dccb354b591d1ae414a692f0bba2632c94a8622e4bd531133a4919860b0a1a859111114649e92525e50c988d10cb45c6e92324c738b09b625648ce3)
(br 33
(k 8 35 0x226af8c53125b4a493d31623c5c8dd23e5aca692f113494918d520e4a45b95303e9962dc839d211732c4191324a41ca480e5134450d1231368286189b21a54c5596619e958bc8b310d1131564dd612e22e48e8d52d62c48294125e6194d2a637491a1617218644d3724a41c569470c32f4868ab1062dc9495325e8c88c9112b648cbf06799622685a861072e48292f11a45c948ab065986868ad14e4f49288714a34441d1913b33c9a9431ba2fc30cd72a648c9316b25648ce31ce1c6204db)
(br 21
(br 222
(br 109
(k 1 1 0xe3)
(br 30
(k 6 19 0x2be658e918a2465b88997e54c8692b1255b482889a32246a188e9132864bca996621a44c4c8dd286858e707116132ca192515326e4a45f8d721a888bd1173a4294749aa17a22665972618ac8649964ac8994e18635ce3)
(br 60
(k 6 15 0xcb27635c928294ab0fa8882ad115644448ca6220e4451d0cb35448c9daa621632c9d923156276619311ba49861935136748659292162fd0d1ce28648ce3)
(br 54
(k 7 23 0x7b1363166593523e23c9b9231722da2e49e8b726a4dc6e9561d2344929352da898b6a561961969d98b0d7196558a70cb2fd970a513b32c9590523a39d5b0832464a46b13b15656c5088f26e41c3592b18c48c95865abe4d4930ab256414978b91ce4a4b310d54c48ce30c329a24c9593519e48ca48e320e39c97905252a18618b6a2623a4c8dd1ce45d0b11319641ca18e72a642d19)
(k 8 25 0x4ec958b323254ca19230cf17e2cc918b944c32d0b1412622ee4c8b11a22e44d8b72465346a8e930c2e42acb70e248c318659ae24a6289912b24ca991928629c5f88994325e54c64966196858204a713e2ac858a50ca2f45c8b72465046a8e930c191ce20e50c9a9c61861867491124a35ca7886a7626e435131554642328987b216b089194218644c73a62276434598b926e23cd10cb246a98658bf19e39c6b83b16618c8c88f1724189593b18654c918dd25e4949311311129e2dcab2e25844450b14e1aaa08a0a562165886590b2825c49590220a50855a4615526c358d711e42c948f60c344c9492311e6884d8c311e32c5c8e720c4655309b21630c9a91d1ce2dca992325235d3b0509724a4558dd1aa4949306448ce30658b930c7196d26218c4f89316639c9795b1612f285a862787f)))))
(k 8 27 0x2762dc958e324612526d130d529c5e8919ae1c45c8898cb50c7384d8e32fc4748994325e39ca99661c66d8658e71ae36cc511325636c8ba322563743191922650c73a1626a4648e92325235482889a162225ad0d10b1964c5431592625b45b90b26a9d89daa638cc3083a26252748888e926cb592b172414918e713b2561bc9796b0f614c319230ce24c559531664d4b71c619638d4f0e3226a18658e329c33c918b925e5b4738e322e928719b616e32c918db3142ac445131b645d190cf22e504a18e742c5848c8bd25262cb58b10f6494918b915f3545b89d8b0a268592f1312162e46a92f0f6a189daa6226748e330c19))
(br 72
(k 7 32 0x8e8ab1aa3a4979252224eca99290ab48ca090b22e29c41850d1126a2766a8b72d64bc26ce910d42c2dd1930c2ac479532d64340b85913635456856a2e2dc8f94d1113a4a08628ad4942ccd11132fc4ec8992528445ca703329444c1750d2e441886a561aa838529ae6581847f15a2341392915645c828a7a1a4649a86f14e50c42cc30d2494a98d119e35c6e92f246498a192338c6d8e7)
(k 8 39 0x57c2beb89772e659ca79652f2554a489b3120d44193b3165851325e4a49e8b0a3e37448c2e51349444d0708999630d0d10d4ac276619135b4435051ce26a0d72ad1120a4bc739292cc2dc839230cb57c6193524c2acdb10d1b6a98959c62222228992929238c7392f2f248c6da862b622e65897a8639c8e8db46441c445af2da59cc189324650cb598b2a64dc41d1d10d2dc9590525223a8c889a2e20ea08dd1ce85832c749362e4618932a62229a92920a4ac7388b9c648c4a45dd112da56c988e313e54c7392f246a185e9b61314443e889a3a2cca496b25648c4dd2513b2fc5c88f13b4bc838ad1b639cc508ea1e414869112e230c8b87b10e48c374749232ac32d3b25e2226d96e13644c6592b23a36d190cb06530cc18bd2922845290523a186628b90c32dc5dcb6a324ac4a51711110e5846790d2ee26d6b1075046e8e742c19))))))
(br 180
(br 87
(br 30
(k 7 27 0x74865a5650c8292921a35c9283792526c2d6a9865a8631486a1620c8c84c8c925220c4d8b118a2e49ba260cb44c958bd25ea785592548c504588b734432ca71191d24c4ac92521a3742dcd117342c9486322648d171262162f4b307b2262ccbf1ce1566d86a8a096e718879171111834ec599652be39c8e91727a56caca262229188c8be2264c889a1a2225589329a18a9289d91d2b285868a5e35444ce91b638cc3)
(br 54
(k 8 28 0x32c3a48890f1aea992f13649420a4752b4ec868b093b23a49445d0d44c44d290c324c32c8988ba1a18c6189b13b4949792942c30c324c523e3746b90d23268c959291364bc5f88f15a9b88690b23a3a4d50e927c226658bf0cb42c978d741c216659192564a44990d18a39c4d96610220c318b322627c5e8e72e442ca788ca264bc9d89f17e4a45c92b1362f4598d51ce3586a8ad17254d2306591945c4f8bd1ba2fc6b89316611f4dc749864bc30d2520e17a5c8409531922c45289b17223c41cb742c738838e935435c445134a44f468a0a22219644cb992512627c85a861a297907142868a990b20e91916088a32898c52562444a98329a276a994126213132cc30c626c204b911e39c314b710b35497862a462c4498dd2ac30c919c61422f4db)
(br 57
(k 8 26 0x44c958cf12f3a46b94324630c9286587d14e3449b25223e34483a0a2224ad0d14322621d191ce1864986192b2cc24a6b8a113744c9790721a45c22cb90b130c30c5c8a14ec6aa160c544c91841d135c426c211231044d55b14f65c48d2b3222269889a9621563a48694f2dc315731051d24948893725eb689591120a65c6e90d54c20495a3224a44c8c9492821a45c9310c648c958e713ea186192616e3a4a11132565984c9411922dc958bd0f626c4a8a516216e5c8a091345c5048f11d26e43492a0e16e508619aa8588692523215a8891318a26a9189b16639cd1064064e30e317a284db)
(br 39
(k 8 31 0x2ac898c511e2b4748a7172344408712622cca78c917e1aa314344991d26184c9411a24c44dca118a41c828c91313544d8a18954345c8ad32c4146786e9562cca78811923545c93117e28644ca795322e4bc8f8531564ec4449d91f1ec4c8e930c50c45c9595342c648aca6a1428e9192622e4528a19aa2b44d9965a86b89914229c4d90718a23c568e91021c4988b91a22cca78c917e1064349d8bf1aa3a4539860ea314859410ab2646789b1aa18a4a8a517221a494a10c3344569961284d8431a23245e82d0e20e26a8570c94345c8dd0c30f66288f0531865584d8c624c30cb313b4bc30d2320e232749050991962cc899ae1ae4685e8c91aa344838b12fc911ce24632ca18c31265b8919b62d648ce3)
(br 33
(k 8 39 0x2cc6491720a1745086b2a629c3d94d24a47c41893136584a192b15a23c868cf1d2354838ab1ba25e494899ae1134a46aa462865c8898b32fc738b08b721a42c3151d20a50c9484691d2628c85b9720a6598679ae1865599611a4449d8838619412cc5095322e858888889863a5131410cb30c469531d22b44784ecc31c4299191062388c91329c4ec6b9311ce9289d88313e2b43252b22639cc50b11064d88596e20a495430b91aa44d2313713b30c918932ac20c898b31864bc73a9e16232c5b84da0a2e44988f16639cd106419e6593b2462320ee6590523e54c918e930c3a4a092521a35c6e8f611e358658c32ac2ac679361d244c9d8dd45c30c659070d65f8e713b1263a45589b2dc44c618b325e39d4f0cf1ce414d12444a4678cb0cf44c444ab22e2e46e8bf1262cc7388c85992544c9195317e354c31d223e2e5050cb11342c958a14342dc599a25a8b09b622248ce3)
(k 7 23 0x29e444a19131620e26486318a2ac2650b0868e22646a8c51623443d95325e3a4559862e453c8596e22630ca39431ae9883144d8b72a642d112624746a90722e4bc538dd06535c559054ec30d2311326e1ac5c85331623c569072b64ac598cb1365f86189b38c738db))))))
(br 72
(k 8 33 0x2c2a0a0e4dc2f4628d54941aa83a3a4a44751f1ba24a868659d246416e88a621323145ca2617268844d250992c4468b723a4148c8d11ba2f4cf1251563546492f23e2f4588b320a1328e88a1964945991d2265f86590d24a584688a52624449191f19e37442d1325e3a51713728e2649e9491264c4a992b286504a69251253545892923e232688c517a3748390d25e41450cb31aea78889131d23448291918a4bca71ce12535ce310d2766d89a86151122e928d117a464528b116e47c1cd1d10b15c8284c9254344a43890d26c42cb924654c32ce30e318a294868f60812e48987b1c64d44489b2ac216598d11122e453a5e21643408ce33544448c8b13a425e5b9b62924ec3195322e48c48d4315647c4452f1aa25e45d0d07719e4bd0b0bf27c444b709f3a4828db28cc3)
(br 57
(br 12
(k 8 20 0x8d0ab31474907226284314cb1c616235c9b8e326c4448e94a26229c710c51865c8619351aa26c838c50b144cbf064a262b45c8d72561365f8469264bc4453520a38d6d1ce0c350c4d8e72cc1c4989b614132c6d898a463a44c51113141c718284e31aa54c9795f2528e88392b1b69d8a78e91b648cab1431c636c9d8a525e39d6d2dc33c5b8b91662f4294c31ce36d1911124a2c4389292e22dc868aaa263742951907d0932e42f8b716227c978dd2044649294227632d070a53550b)
(br 54
(k 7 23 0x889251373a48290709b36c315712ce23a4ed1329227626e39c8289f614918db0d554ca692f31e226a486596e45d5f08e96e65c6d8c51ce958898e922241535092a26868928db1ce30cb316d38c4dc9d8e313b494868e724622232cada261864ec9f20e19627c73966a1821cb71722cc738bd1b68c85588e96e32462913276504434929860e22844f92f20e5049588f16e598dd1ce1962946b8dd33d0b)
(br 60
(k 7 23 0x1ce22632c44cd7246494719171134d5111114bc44d1d0cb3543748896e24638c97943172838619d21a2264448950e22345394922e4742c4d726a33c558c31c644505073a2649497889a22868529b623a41c928db26a39c5698a28633c5e8e71a230c6da320d7444589051aa4a49d91d20e2947386296e33c86845a263748c8494b916e30c810b72842766591345d0b)
(br 30
(k 7 28 0x12328c6797322e53c9b8a71ce56c56cc30b95b4cb8cb0cf22e1dd131531a344c8b9051022dcab1532764f89ba1a22253d6710d1175b4748e718a4952b1131d2226889054d41ce89a3226a47c8992f0634ec828e71051869184f92624a95a8611d4ac898e72cc2dc5586b91930c4a8690bd2246e865a2e2e4144a508999633c8111118645c4c96221a6aa162d6718898cb0d520e8e91924a344749422764ac918e314241cdb)
(k 8 22 0x28cbf19e222618d513b32c30d3516e2da2dce90ab1d232d2b25216e246af93518682865a1a2a644d191ce2d67183547129a324718e71864dc3186bab627c1a2619291964ac828e74ed431051ae44c7192f1ce59858925153504ac8b912530c8292912b434495131ba19650861a32252254508d525e4351742c32c988b0a263a42dccf13b30c3552525214a19e89a3226244c9198b16e2e44d8d520e3748f92b1134654311322e2ac95a1a31247c28d2326a4bc88907186828e70d723a7186b8cb15639c719132cc24a2aa889ae41c5650d14a44c5049299625e6e8888c31662945c9231f4295191411628b89d85b97230c811192850b09444443d3b25e2849188b20e38cdb)))))
(br 12
(br 133
(k 7 22 0xb5137286618868b35aca68b124a0b730c8ca5e584444978b74ec18d2b1255044a47b09b23a478a08cb54c2dd2304a4b099e5c4599962e45888f159495130d71964a4930889ae33c4a88f125504408a117227c6e91623a32d070a53544649595321a23d17)
(k 8 24 0x6b8e31aa2c41312d51114e3a42fd5f20a45c719861962c4719921aa5087194a1ae568658711ae2fc16a8891d14a619251ce8986b97a2564c4b68e924a39c6e8e32ac35c2623891d1922f45884b15638cc32cc256a78d723a5c430c67a864c473a32232414738d52e4444db088a7651c9591f14a2e4c589aa324a432d0520e39c3a4d51b62268684ec929862c5371c626e44c444cb1424d4a490523e4ac7192317219e568bd11e36c48d070c32cc73a864d830c8e8b322648c30a61afa27c4d9610c32f51121a23c3250713136c568b91ce6284c4b913657c888872862f66199d0b948c50d710d214330c9f0cb1ac30ce30c31d2444b31311d238cab0b319638d070c34bc54ca1ab62524ac558dd25e9d8618e736cb7))
(br 81
(k 8 28 0x24a44c948cf11135c628899174649594d23a246978659922325b8e71661867484da0e2da3a49293b1ce315611070f626c4dd1127648c55889996222465290e92dc738fe13632c598b72a64ac9788f19e37473a161361726592325246432d0b0812524bc9e92517e678b312b2164788c9561a2464558bf10e4bc95a2e39c30ce910c2d64ec8e94944c9292f31e172918e923e27c959071132cc5b859a161d2a98898cf45c73867889a2e2268592b1924c48391f32c6704dd3b30c2e5232162dc6792b2520cf50c85a3239c4dce90e71d22dc27cd72ac494748c925e3447391e1e8a19072164a45595941442cd5085a22186ac8e720a28642d291ae8686b9c626230cdb)
(br 69
(br 92
(k 5 13 0xb720e1aa859371ba4c4929172263144751915a1aa4ad0d)
(br 33
(k 8 22 0x314898e719619e6b86b97a1628e85988726426cb71071c636c9791353c0ee4c88113638c658e91aa618948dd10e38c858e72d68b84dccb0bd2b4978d52942ac2fc7b1324c4868dd1aa3488c91317e434989071ae23c739a219633c6b89f0d738c858e709b2dc444ab09b36c2ac6587b16e3a46a9860f61944a8d51ba1f4690b715a4445e8e31aa528f22524148c9110fa3449195316626e618958c32ac3450d14235435c899231662ac6a8d238c21c8e8dd1a2408978d12324446a94a25650c8993518a465610b719635473a6236cb5)
(br 18
(k 8 29 0x35c8986f23e24c9589b09b42c478d51ba2267490713e29c5689b9132fc344a51ce22223c42d712cc2948e88132c35cb89c617e2dc6792f24a23c9b89f23e374838e31f46a4528ab23235c35cd48e2224408d558435c528cf276314a11131aa2fc5b97113e39c6b9234c46d85f8b31ae4bc4f93b1aa33c919290d72ac628870cf1ba44c52a1639c35ce31b616227c4d8c51c62ac5f8d519616e2646a94a3a4c31b444c5990522242c7191d1ce19e2f4d70d72ac48c5993723e32c7190e36c264928b713632c6a8e930c35c6e88112b32c718d529479)
(k 8 23 0x598cb0e304d1a47498665c4786194335c034375711c45045893623a23d6d0bf19e35ca11ce232374a514321a284479070cf494718fa14a14a26ccb13730d611a236c4448e87d24645c948c9196344528e744c4445b9231aa39c6da6218a2cc6e8e914e4ac30cd119638c4a9610711622ac88a261662ac5e88935c314ad0870d21ec2b8111f430c3e90b23a27c8391910e38c810991022c4a11112264bc6a94a10d23a6586917e27c918ab1ae46473a6236c26c8986916621c6b92f13e48c434cf0cf27644c52a162169486b95639c35ce31b60722dca09290e21b642c528b15b45e87b1563547191d1d26181a36879))))
(br 33
(k 7 23 0xb90a64c43e9251a233c19e65849a462cc314ab19554c689ae19e3451308f09332ca993724a344898b71bc35c57ccb29c4746587d17244c67ad605f4ac5391345c4ac8e8b7226a78a7888a864943d8832525dc5395f25e63c9189f15618ca98dd4ec4948b8b312654cbf1ce2c226e585111ae2e4a085ca4a1aea68b71561ec8f855a46216869531aa2267498625648ce3161156434db)
(br 30
(k 6 21 0x9da9e8991f2464f44192b166232a194d20e1567486591d1563a48f05ca0e47d050ab36c2e52511318639c858db43444c859292924749895b25620ca9a6e25641c749aa1ae474e3)
(br 51
(k 7 23 0x959231d22b4418932864d4588c514e27c4d8bf13723e2fc9a88f13650c899662dc474928bf4ec50c919132e47388893523a39c5c90515651c8b92f14942c9d886ab238a919411aa2dc44ce913e618db059a263a46d94f256465310d7186354e3)
(br 54
(k 7 27 0x44d11143222948bd2821d24355312b2ac2acb111d06f32c6e91f34623c8392b10626c9a8bf29a5c4a49294dc474d516d0d730c89ac21862f45591d23223a8988e96242c81141085a1a888812d6534959250b341c6a8d223a2c4e307d1ae26c918e3166508658c325e24c738b71c6354a5065a82102478ad0e24a45b8d121a2e28c8a12c25c8838659d24ac868bf1ae4653107d24629cdb)
(k 8 23 0x1131d24346596d2324ac68889a6e226ad891aa628224c2e4cb256a18558b7136598528812222c5610cb0992cc8890d1023750b14124a6285f88898639c6b9191d23889d8e928646491a621d2434a10d723a718618c536c42c388cb2a644424d3b2464d44d865906276a18d11492222cd130d516e444c31353a42ac444d14642545c8dd132314749020a532c598e928448c74925226988a192338c2ac919b61886b8cb1a22e48b85c96e2fca793114a50c9181d4ab30c24c618ab4ec2cd13083996418a18ab226358348c497e35c6e8e91ec48c3887498663ca688716641c8f9362e2718e709b36c7f)))))))))))
(br 189
(br 109
(k 4 12 0x54c918c30c31662f49a9772ce464a1953584868e3)
(br 113
(k 5 11 0x959232861968e8a1a222229b88ea3e222928a793641c30cd7)
(br 133
(k 7 20 0x21e6589b8d524a5353b246276958a49475aca9865a0a2568e8a49532aa8c859a5e41c6e844d370cf4ec528b91474644954911147444434a9a2768285ea0e23c5ad5335c4444accb504738598ada0e59c61961252374a096e29a4eca09291aa4bd17)
(k 8 36 0x2624449491923a21c74874aa61aa5c89ba4a658d725e2629182a686ac22568e91113648c9292f1ba3a4ab058487a625b53b2fa1ae528d52d6222a0965131564af8cf1922e44c51d16e5249e9290b5a764bc5b925292584388c92f2869192ee4d4355230435310434953b2fe59caf86323a2949491926a8b95b0a73a4c315321a4648792347c10665a0e2825648e93121e4acb31ce0c30cf295370bf11a3144c9025dcb88aaa5247cb292b111564314bd24a4746e8e920e48c988618bc99e34e9d9770c319e86925246a1894867a1a9e8222bb98645c918e2286ad85ad1d1d2435490d71964dc8f0bd12330cb910d19e56cac96114a2c4508a72921ec479352322228e9291ba41c8f8832466484a4b59652ce5fcaf9492622da8e9864f4ac87f0c62fc3595b23e4ac5c88f2cc73a2616626c534869614ecce9712b650c3451110d2bc978a0a3e33c48cd72a617248d1d12b4dc2046b90d2ac434c313b4a505))))
(br 195
(br 81
(br 109
(k 1 1 0xc3)
(br 113
(k 2 2 0x39943)
(br 57
(k 7 25 0x2626586597220a6886331e1dc9591f25e27c2dd0712b48c748dd192132628a797a19621a8587b1d26184eccb2261969590709b4945b89f2fc30c30ccb29c1bc2e47f18a18c9581b24627c978e91ba18a298b7186558659132562acd70cb226598e7)
(br 30
(k 7 19 0x3a45b8d71134d5111ba4bc32d0708d47c538958919ae44483a0a15a2acc50cb14344c958dd25e41d0d0d718a928a39432564345c92f464738958cb2cc33c4f8b716639c659172a64ad0b09ba76226618559d22dc63c9b11732ca784fa8629ab39531174ac246958c341444c8b91f1ba4bc838b7256868a191325e4a45ca3239c4ac659661964dc838b316e4749785699e3747392b42dbd)
(k 8 22 0x30ca3889a4a4f4aa86592552448d5320e25268885a0a24a95889a9e216264ab10b186344958e74344ac828dd20ea086189320e4145992f1ce5383189f24a2fc978cf1ce32d3b12b2ee47c2f8871ce4a456d1345c2fc61889a765b4738b725625659840a4610265832d4324a45cb912331420e9b92f1ce4a5190c91962cc7390723c15930ca09294ec4d88f2564947489da0a39c5985b8cf1ae2fc6b119222658621966a84c8c51862dc319252ac0fa679311ba41c5b8b324a4bc73a1a15f32ca992923a1965c94120e2dc978b31ba4ac73a163c87f)))))
(br 69
(br 57
(k 8 27 0x6e92318620e748d71ce2fc658e311f0d730c68a8618f4dc9590b28241c6e92f4ec15a858dd2323a4658d10c34c430d3b0cb4344acab1ce23e4c473966196374265111c62b46a8e913b23a38c6ba0e1962cc9591f20a6886590b1ae39d0d18442c8e93b132344558dd1ce32c618e923e20e918e31112624354312f11e39c838ad31432473a32368262764ac918d121623a3746596e20e74885943464738958e72cc2ccab0afa22434839ae0c82dd0b1ba2cc748cf1ce2fc658e30e350c21a6192b23a4bc6e8e72469d85995622233ca089920e32cd709432c838e944c44c8c8c515642c73a4a2762fc628b125e2ac598e71c6538979b61964ac559131ce38c6da9e27648ca99192be2ac898e32164bd17)
(br 54
(br 12
(k 7 20 0xb9886a264aca189b0b3414928e725e48c2646a8b1282286888e916e618ab12f16e4ac748cf2463188e9c62263a48290d2562e4598ab1ce4bc71ada0b74ac9a95f22638d1708396e4bc958a119e39c6ea161861ae658bd26a26c8f88f20e534568b924a6289591325e42c6b8e746441cdb)
(br 87
(k 6 24 0x196234bb96b14e4d5110cf414978631ba41c9186593624c24cb31533a4928919131662b45f8d731435c948cf16e8589591325e42c6ba3239c6d8e3)
(k 8 23 0x678e922e2dc6e8cb1aa2e4738bf1131ae4c4958e7196868658bf1ae8389d8ab2168288891317e23c6e8d525e2268385b9d220e3a4a3936226918838e747c47c8993d19e2fd17067a169289491325e4ac8f90750c47c6191d41450c65931226374b091f29e26ca4898aa64ad0d0341ae858ab19e20c918858b11564d45b8b930c1f4e924a39c16ea190b2cc32c8991f1ce30c749360d7444838bd1422b45c9253142508d2162dc9190509919642c5b9864d4738468b72ac2dc8596625e4dce90c31ae0fc3588f15629c898c918c32c498b320a1baa992f24a2ac32ccf1132164bd4324639c2dc8989aa2227c9791f30c45c8990b26a47c6e92320e2dc6309aa6e4bce904c44c444d716e2be868bf25e47c4d93529223c5c8e731426c65859a2627ca089297e29c2fd2b09f2aca4868a5233c918e70d522e0be8889f25e47cc308fabe7484ade88e91325e35c858cf1ce8c88888d38c41cdb)))
(k 8 32 0xd11d22e4858dd20e1628982f9661d24748f0e935432c898cf4343a4ab14e4942b45e8c5196344679ae39c30c30ccb1665246a97e1866d88b888a7623c6e8ad13e29c5594d1d241c9789d99e0af44c6590525ea18978ab19e85889a4618615e26c5324618c7488391e2ac6e96e13e1ae67a4a0c344c8c953256186499252fc48cdb1ce2262ac5b90728e2e49589b23e25e82889a1639cb313c2342792325626ce31070cb4ac8c89b15342c4f86328629c5f865a264a4918a992909923e3a44d92f4dc5b90b1aa2e4c30cf2ac47c83a0a0898725c51114223c5689b13e47c538b924a4a46a9051ba41c9789d99e18c9591915642d0d1132ee1c46192b1ba26c478cb14a47c24d0523a4644150735c738858c51622fc9487111e2dc5c91f13639cb310736c30c6589b38c61)))
(br 57
(k 8 35 0x1132562f4628b914e4c5b72822dcbb865a9e45c32c95ace68c5cd8f20e1aa8f86317351c4f92f24616e6188b89599648c8391325e9d89d88ba5657c6e92354c324b091310d30c678d520a4948389f2fc4944451335c4ecb391325641c9192f13ea188e8e91ae4948c9292be4bc91943186498e712b2265989b9472da50c8993b1ba4ac8392f16e286828a0a3a282948e713b1ae6189ba3219e4ec9295f13e35497a2e8582dd2b28626ce3086a5641cdb)
(br 87
(k 7 23 0x19618359d1325e4ec4ad2311342c2e4958c6246c789b93e2522b4749261ae32c74aa625641865855a5647c8392f126a78a71a22264148592f29a29c8f8d51d2618a38cb2164ec949132b254c9789345c32c8992b20e5f832d0b2d64ac478b9136598919c639c4ecdb)
(br 72
(k 7 27 0x166276899314448e90714e4bc9192b1d22565b8a3a323444ad0511353c216a193b14a35c5c9292fe2c48e86f29a33c689050f64bc5b92323e3a4c30cb2764ac9491345c464889131364748390513e2ccbf1ce16e32c8389b38c30cdb)
(br 12
(br 39
(k 7 33 0x2260b28596a2b44686f2561c44789b1aa47c979070c63747484c9a215a628bd1432c44f89594e2e4498858859ae5989d8b92164bc6e8a52dc35d2310b14f286899532464ec688b916e26c4bc5b8f65346a8899d26188991720e63c4f9531262ccbf1ce1866d8558cb13636ce3)
(k 8 25 0x8f888ace495130c626ea194716e2cc73888a0a63c8389f11345c9785592b48c32c2e4bf0c327c8389b25653c97a760a61969d94304530c9792354c474918b324a464930c336c50c658db38c33c618bd1423748394125646433d250b34bd0b0e90c54449e94d136222a194724a39c8295325e2264ad230ab1074acc78cf13e4bd3b12b136718619b615b57c8693b2da4949e92f26a19689a2e11744ca192f12926c738db46433c6e8b31ae39c619290b12b4584711aa13b44c6185f2a64743792f4450b1b43a46a8cf22259c4455f0c651c44d4331e24c7388fa4627c97861a0a17e32d0712f24626c4f96e20a50c91aa613e186a194105f49459d4d1252cca992f256858958c324644c838cb25e9d88690b2562fc94865a2639c97a2e19626ce30c336c61))
(k 7 25 0x8992b21626aa190723e2dc6a92f2762224986594a2868288990b25e5c86e82d52b32cc790b47435c5993e2268b8bf9612d657c8b88f14e50c97aa607b35c67a462264ac919062c22ce9b92f2d654c4bd3b13626ea687b16e48c6a91f1d21962b68f93d25e54d1730c30ca1865a261ac4991d1ae20a599072fc7388894324a41c4d9c610e30cdb)))))))
(br 109
(k 4 10 0x5848894d24a8793123248c838e3)
(br 113
(k 3 5 0x5b92322e24aaf935)
(br 133
(k 7 22 0x2f254d372b25dc86888b2a6b8a123229428432cc547432c8e9192dc2d4b914337424650d1144c5645356b4147388985dccb464a38990cb11350c444d7172868b124610d34688a5e23ab594d16e354c318932a4bc919433422844c98b2be5845b5851724acbe94929a9288e92b50451c8994124a46517)
(k 8 34 0x23a56c6b9252e259c9a8988a395331e21c9789f34665cb595f23a4d5374444a5232562a64a48892545c3a487925246374ab12b1ce8686b8d5098a6e4945c8d521a594a097750cd98bd1922acc486196e53c32d1724625e9499725639c4451d10f25e4455f26a3753b03444c5431022acc325e5dd1127a504928bd19253c9a92b23e2764944c88d10223c5e91f1a2475171ba23e919491ce6289789b3165ac9a8b72b247ca78e71564ac32c95a1e598a195b1565ac8b937256475190cb23a1aa9592341c50c286af9a3177565110d14642fa88a6a1962fc2e8bd15a59886a7a276a7865a9223cad91f25627a8b9230cb474838e71493a450d2544c222435372ee5045b861a1e09b43d2b25e16d4ad1708d41c4448f96b2cc4acab12b4d430d1d10748d05)))))))))
(br 135
(br 159
(br 113
(k 1 0 0x0)
(br 109
(k 2 2 0x50531)
(br 115
(k 1 0 0x0)
(br 186
(br 73
(k 5 18 0x4a4619552825249e90b25e46445d4310b41432d0714354c9a88ea4a444918dd)
(br 177
(k 6 21 0x48ccb95b22e62ca78bf1ae3149a88eada1569d91321a4ac828a994d292434af93516672c979af27a5fcb398b2d653c9b98646430c65a860cb4650b)
(br 72
(k 7 20 0x6589b27630c8990b15346433d4325621630d0508e9864bc95913106644be8b320a554a694913b4a49296b2a64650d0cf11d20e658d70e948c5851316642c6e8a9a322fca1892a5618642d0515f28644c5b8c5292464a992543443)
(br 207
(k 7 19 0x9d92f27a48c929372da4d46295b2562cca191311346450c9583da2652497a621d24dd0b0cb2224ec898c326e50c869492561d24ad291134644ad050dd1d2858c203b4ec978899362cc958ab1ae42c42d190b350c29e6190b25635ca191332c43)
(br 12
(br 33
(k 6 19 0x4446a9372b6494898e920e2fc4192b12b2cc3a50b10b46442d4310d2aa53c8f91d26a56c9e9071924dc9291916650c85894a5644ccb)
(br 189
(k 7 21 0x1d242c678dd23235ca192b20a43435d2529e45c538bf14322648c8598618642c95913286494cb1844449192b1ba44c7483548d16e3150d12b42c42d190ac47c65861a7644c57d0d1663144c5430d54ac2ac61a0a25e4ad1913b186858ce27621a8989525e4a4a986b16656c56489a8621a55894a561862ad0511d4643749d8c342c6d)
(k 8 21 0x4d8c32261a29a92318a166958a993b2465b9190ac99644c91a861d23750b0532262b6d199b0de5aca98d50b350c2ad3b29e45c5388317e2224348994321661820d3b256294a191332c6112b12335c858c91aa2fc8b8cf12328642cc313b10d50c8592b226658ce20e32c1a261a7644c57d0d10d4ac30d0512b2cc45c92a862568588990b2228c8da29e47c9a89da3a23a8992b20a48c628444c526a9291916b186858858a745c4c48c90550c30c8992b2465f88691122647432d0b10b4a42fd3523222e42c9196e2764c4928b315635c8c89dabe314a19132166190a24635c6791729e29c50c9d93d29a354859862268692b0c329e4ec4d8d7226658a18b32265f8ce23a16e8693527a4dc6e9072b649441d131d2186828a99664ac32c898e920ab688b92550c4ad0b113216445191b42b)))
(br 33
(k 6 15 0x12325244c7490b232232a189d88ea263a48591910550c4eca191332c251054ac4c48e949252464a9a1a26e41c928e922642c8c9432561a28285b91311330d0d13b226284ac9531aa4345b8ad1a221c6e8bf33cb5)
(br 189
(k 7 21 0x2d642c6e93720e414c594f10a4ac9d9432a648c5f8c322625642c92a32098ab25346d10a524949192a68684d92322641c5accb35c44c7493719d4344ed2912a4bc358899662acb595b18a166959530b350c43495a0a1928c89d8c342c67)
(br 39
(k 8 17 0x5ac5b53b21629c9592312335c42d190b35cc42d53131232415430ab186318958a7a763a46e95324632e8596e31650c898b320c4ec474cb2922b49e93720e4948c8b91ae2cc8992b2465f8898e92224144ed35246314958aca864a44ad0b10b46418c9196e25642c918b31862b2a18a0ada53c43483a7644c2cca114325644d3113b2564145c8dd2266884a053106659132462da749052562864ac5c88f15659895a1616e42d191b41369891d2b64dc6b8b916644c959232fc2b)
(k 8 28 0x5c8bf15617e5996b29e1bc2cc319232dc538ac93123a24a899432166190a2b25249294125244444d231d225eb6861a0a4ac4acb313150c4ad0b1432168c8da2be48c629432322cc829072226b82dcc322617232ce913b54c494c52da1311b497a1a25295868a0a25630cb30c3136415431372568588990b4641313b11d57ca090723e62ca492926e4bc2ad2326a5acad861aa64944ecc520a2cc2dd2b12f25644d6d161262a1895a1622642d191130d62cc5f91714322642cc30c3246b58cf13b11750c7492b2266596a24622e749252da50c8c92b22628441c6ea0a232444829a22764ac619134c4474619134342510b20a4348b8cb09b47442d290a54d48c88e90b2465b88994d28648c6a90b30c50c9190b25644c44c8ba1a19242d1912516e4446a90b30c250c319644c74897ada4145995325622662892a862568586490b4646d0ac67)))))))))
(br 207
(k 6 15 0x1b51d24a2929d9351662ac4751321a4149586591350c50d1911942c136618cf246494959192861ba8591311f11a7489d9232b22dc838bf28635d111432764d4958d74c443)
(br 177
(k 7 20 0x27632c629172b6474958ab24624a8989daa62328583e8993a432d0d041867a26658bf1ae2cc9590511f30ca99190cb226a188ca163f8622142e41f4689d224a8990d25641448c828d526e32c869531566189791750c4ad1911d1d28585616b32c1968f9314ec8994f2b62fc494d716143430d051664ac8c889a861d2858862c22624753b11d44c558d72a64a45990525619e8685251327645d5f23219644d430e942c6d)
(br 12
(br 33
(k 6 13 0x1362ac598d716b4aca786f22e29c5f86891121a5ac8990b30c35c47488a764648592b2266589594324642c93)
(br 189
(k 7 21 0xc514332c9591324621a558e912b42c4ac898ab4642226191311348c358cf10d2ac50cb32d656ca994125216e74898a561868288892b464464619232a64988c8e942c67098a8644c9a91d0c3444444a4a46504b59292a619641c8f9232269d82dccf1ac4ecab1314ac21a61a0a256858859134646d)
(k 8 18 0x4d9051134d4918c525625648c749351ba5b889a321964c495913246a188c8dd42c50c8991d29e45c4750b2765aca992310d26e60ca98ab25e474b58d722648c8598623250c919531ba42c9319c41c9d8b09962ac898b5a1a2529585fa0a25659853ccb22648d430e942c42c89a323684d92318644c629052561134ed0d12b42c44d19107232374930c316642d430cb11d3a48892324a4d46291323253c48c8596e29c44c959232fc4ec5b90d2be32ca993d26e4649294322642cc32142cc45c3ea3a4ec89889a9e5ac9189197e29c32c899ae1964ac6a95317e414b910b2464988b9112d6192a1923216618ce22243483849a864949189daa6246b585ba52336748a19661d2434a992f56c48d050b34ac4ad0b113216345191b42b)))
(br 33
(k 7 16 0xcf14a464628ab10e22632cd70d126cb594f0b92465b8a71132fc1aa4bd0d24a44c598b926e4648598622244c918ab25641444cb32a6232858bb9133a432d0d1e448c6591320e56c419112a62cc858899d22168c8898b350c50c898ad1a221c6e8bf33c50c9190b24cb5)
(br 21
(k 7 21 0x8899644c9d91d2461966a855ad628644d5b0c354c4650b0ab1962cce90cb2268689d92b24644c8c8c52d642c2e51729e10648c8596e29c4ac899232fc4a48e9112464949b91922642cc321448c868ab26e2945c8dd0d623c5695b1964ac4351310541c45d610c32468889b9d22568588990b4646d)
(br 51
(k 8 25 0x474888d527648c9496b2a64ac30d0512b23285889a1a26e47c318ab11d4348992311a5ac48d292b654c5985b9d25b449489a6a4ac50c89a321868289d8c342c9d12f2224749a9372d656ca99291924146e91f20e2fc599130ab48c858929173a444c85a323689590b1662fc8b86b92321644cc30d733c30c9309298642c7492b2266596a0984453b2b248c8994920e4bca096b2b654c9489a9562cc4a45b9d217235898a56186828a19134644ec61a1623a4446a93b2464a4b59532561868289591942c44d0d06313644c9188d2d656c599290b73a4b689d9134d4445192a623295891a0a27630d0b2742ac26465a862cc89855a4642c45ce91132168c8da22642c598bf09b16631426c711726186199e1864986190b1d22e49591332cb504c07)
(k 6 25 0x6188e91126e24c8397314e56ccb29a4bc9184d5234945983c9a322e44c599d211f4ed531252624d4a0ada276628ac8cb1594454310d19e9586190d25682874a1628644c85a3209885)))))))))))
(br 180
(br 97
(k 7 30 0x12a888d11ae48d3b31659c5997b22e5649e8ab0992869285ba620688d74ec55a224953713b4a427494a0a2e426462a162228c85ba1a2528981f4d114a59ca988c91d2da244259ae2865384f03b0fa5c85c9562868b8889662b220a5ca16156869820ab5642e48e92914a5fc2797727a5acaf94f35c98898a7647c24a1451d44c44d0d20a232b19960bf47c8593e2a66d84dd0b1b66a8e3)
(k 8 35 0x32c7488f8cb21624c47cd70cb41d1d10b2cc9a9431ba1d268865a321928992b0568cf172918cb2da2b261537059a9a5048393d0d748d2b12b4649a91f137162a1855937584688af92b44c988859aa9289d8899d25389591353c53c50d3127658ca98b91ba48c74a2e08f2c265913132344aa94d2d626c9b92515f4a48f92f232524a994f16619e6b8b5a3a86886911117324928cf23a54c899232fc0d14ed2b11a2c4ac8932d65345e8a710e2ac4acc10b72fc6a82da9da8253ca195f41c6b89f19e51ca98504cb42c2e46896145c2cd2f11f4442ad3523a196869231ba828e7056a761aa98895232284628b32a66d8e3))
(br 113
(k 1 0 0x0)
(br 186
(k 7 25 0x73923282314a48b72522569a8ac93720e56c5590d16682865a2220a584565371ba5f4568d520e51c9792327a26a94873a1a57c8e9174ec624b68c526a3a491aa62a6192958e74644ec9892523245c659131cea1831a4e99d0d25b49a94719650cad97d4946a89f29a4eca9865a0a45c8891d1ba3a50b09589aa626a92321a54cdb)
(br 198
(br 33
(k 6 28 0x734ec6ba56524a394f26224a4ad2323a47c4f847aa6246444d111f2dc2dd071ba16e748af8c543442c95a3214e8b88317e39c26c8e966256524989191ce27c8ba8625668c5989b1ce8986192f29e45cdb)
(br 21
(k 8 25 0x11d1ae4ac9a89f22e2fc628b72463545c93b1ce0c66181dccb11730cb38b30e9252584988e744c4ad192d44c4db12b0c64bcb387b15648c6a8b922e4ec738c30c327c5049d92320c32c9d887156498989b6188958619b6a9855845c5589b30d3b1964ac598989b625636d5b0db46432c598a71ce2ad131b448c9d8cb2263149b88291129e1dcb3917166b6889a56246928ac8bf18659c9b09b36c44c6d9254344dc6a8cb25244d350cb25636d191e427caf93b25e53ca992b18a45c9189d91f19654cc313b2465f8e706322e4acb714f2568c8958cb276ad8db21414d32d050b73a48e8a721a494628e71ae57c9194f0978b74ec5f8cb1ae618618450b2314db0db27639caf92326c4746da322cc41c74a263988891f25e27c9590d2924643d95b22e44c73a862524943d9353162466191d28e3546e8ab2a63a50b)
(br 24
(k 8 33 0x12522244c2dce92b65b4658b32561964ad1913516630d0502cccb30c4f91722639ca4a8622e494619191d285865a1a2564348e88e9d2166829110d71969d861aa622e4ad190cb2764d4439231864989d92b13627c73917226a18498299960a64d8c32a637474a163f85989b0b34ac5c8e72924a4ad91323a2da57ca395b63c4f9170c354c4ad230d72265583d85993645ce90cb25639d1906b986474918e91ba4984745ca4a464a98dd14123c74a1618641c659251aa26c94a1a3682dc6a87d28e3a4898c92224343d91d32cb392f19e494af8c522e27ca99231ae39c2a65cd3b30c2dc830e72cc1966187b2b644c73a8628614a9591724630c4f9530c64986592518627ca98dd1d2858678632562f49d90d166474538e729e2fc9b1cc32c8b9492324949a861a9e4c4db)
(br 3
(k 7 18 0xaf8e92da4448e86ba461ae4bc9b96719645cc321a53c92868891a4a44497a6a2565989aa262765049b86b20e56c868cb25644c9298a29e4ad1913723e4949791922e44c73a862561ae2e4be9351aa5b48ea4a24a318958de2ce4c89f22e54c6e8e942c2846a8ab21a54c628b3262214db)
(br 0
(k 1 0 0x0)
(br 6
(k 6 20 0x1311625585b996156af88894d25e1066590d2924a48e90722e27c91a76256598a78a52626d85652b1b665d5b11d1b68c84d8e91662ac73a261964ec5c90d292464898e713e45d4312b0cb1ae585251d24650b)
(br 12
(k 7 19 0xe716e5585b99623e32c6b90d20e5b4af89aaa627c91a762cc4ec629b616e20c598db56c36d190ab1d232c958e744c22e262659865247391350c4944951120a2e48e8dd232858899a30b74ac7392f16619e39c89a8627ca99230d50e918a4c9560ab32c5f8e729c2269593122239c4f8de45c2acc310d16e5b4a493118a48c5ad1d25e444838dd1ce9d8a192b20a474a09170cb1ac4791913e54c6e8e912526d0b0af26a30c9888f36c73)
(k 8 25 0x284989110fa43427c558772ce8e89589d48c32d350c5494af9192861bc47424a32d2b35c8c9111ba3a50b06e932494618bf1ae39da30bf45c32c830630cf4949b09d2cc59c8b9b60f222e6d96b1ce54d4f14325639c91865a76688958cb1865389291d24639c74a262564d45b95f24639c618318b70d620a659412e641c4d8d122e27c91a762cc53c838b336c2da658db56c36d190e923a48c558e744c4c48289b2b64ec3191713e39c89a86129282585251ba464a98e942c6d))))))))
(k 8 26 0x4a45954723a41488898a9a57c8f92f29e39c26d2318519e39c8291129a4bcc79231494ac4c4d511316eac889b361aaa79562924d49e8cb2625e4a399b2be4448e92324a498b593e256a08c31412468b89e9352fa5cca391f21a39c94831a3a2da9785ba0e57c4f9234ec4ac57d3b54c1969291f23227c8b92f22639d4306a9414aca392914d4bc4a52326a4144a53b1254746e8e942c2c29d93125e256928b0a0e54c32cc31666d8598b6a2657c8f8b729e51c1d84da4639c33c628b91aa5048291125e4c4749231ce35cab13720a4749195f5644149197e2462cc9f16730c4ac91a2e23e26ad18e72525e4af86590d23ab5831a222229190722e9d84352b24a464af8b325e51c918c31ce498958d714d30c91aa61112cca492b2ce27c8695b23245c898e750c494c79472fa54c4ad2312b4a4bb894a5e29a82895a2e47432d3512f4ec6e8e942c45c988c52822c24d88b89353c598c336da5))))))
(br 115
(k 1 0 0x0)
(br 168
(br 109
(k 5 21 0x15a8b8a71969d99d2ce6a9492aa62c929612224646195311e38c9890d)
(br 113
(k 6 16 0x12313154c4c49ea0e584b6955286444a0891a6e18a4c4a69532462b53511326e94832d63156234ca9072b22bc45d1d11d48caa92926a8288b9234ac50cdd)
(br 101
(br 130
(k 7 26 0x21a2dcbd85b91750c5291d29a5fcb888bad627aa488ba820e64355b0d5252af96716629eb18d71614d44786a91732a474be89911e5aca09351a22955347c858b09112ce51cc58c91aa61cad93519e2cca195929e9b88e9632a6344a096728e444ac8b326e838bb96d20e45d19)
(k 8 29 0x8e97223e33d371414a4494d526a286508b597e30aaf91316d324b08649535246884950b2b410b4ec8f947474a495f1ae294568d12c244c9ba0e20e4ad650a084286a99245d3b29a5cc599254746288f15633c6893f22626c9a8d71865849b9434f44ac325074c4137494b0986594608a114a5249e92b2622e4505293a404dc8f9436a529444b29612b44a57d11f5b45289d96319250455929102234a393514a284a49aa23e8388597222674894a564f498aaa2d6344c389929a2449e9790aca6e27e5ca4a13730ca195347cbb833d552fc44caa93b17eb689da3a256474b72622fa5c4b288b14e3448f9312848ba1a286524a9894855a4a8e89f9864c44fd6d11d252a08a390b1311434a4bca2e4fc8891a47c4aca1a1a2829b89fa7a061a528591327a47c9893708d50cb099241d19))
(br 97
(br 116
(k 4 11 0x58c89911137464a092f23e23e8b855a7a172a98d5)
(br 106
(k 6 25 0xc388116e5c460a7620aa195b28217c3b8a70b945c27686a224d45293147cbd85fa4a20a4592913742c5592f)
(k 8 34 0x16b43416d47ca985b4c520a3043d8b50fa869952b229464a7618a9197b09fa1ab5a22276246629320ac90d50d292826888696e2229a886817e9d95510d2d464a3e888c128e4d4528d119eb0845868a3e978869355241cc4ed0d17a504b68b318a4d4a79591023246792f4f4314a18c927a304978a52b24d491a2e29e5acad86b8c5a865b57746416d26c9493522e4fcbb94f0e65ad11137434b0a4a2325c844491a6e55891a6221a414949312328e855411443a4656c5f53f2f41f56511a4ec2fd0d2622762f4b09594dc4dd6d0bd4f44a5351292464c888929324252a496730e5b4bc97122e2646287b1474fcc495b23e4c49197d26a4ec6490d475130b0a4a1668c94713e0995650d10d22458ca191326c5184f90d2e48e89495f4ec8b8a194d1669f9351432bc2924dcd74bc1826ba0a2dd0b)))
(k 8 25 0x232859171362f489a3a4dca68918b7444464e91aa1174c48ea5223a6e84a4e91326884d85ca264c44c8ab10e2bc948d14944646e8a71a247c9295f26e44d0d056a4a22e3a56126e54c6a84da1a16a8588b126226558a52822866e85fa3a6789591d26a4f49892916a21c499411923146a8d11114dc9788696e47c6e94316641d4f1471364ec44c9d95b1ba5593d28224a44d3717d534a789292315695858a3e13733c6e8bf23286891aa62464ed431234bc2ac9311322c44cb30a327c564a097722623c505192da5849d95316d19e464b094927644d371ba5f4528505252224ecb0892a6e3744448d14aaa856aca0b549488a1a22623d1d032a52474a696d0e6434b09531324bc2269b9662e46e9828589290d41c989ae21633cad94d16e2acb696126e5646a8bf22e26e34455a76434538dd29e44505)))))
(br 109
(k 2 2 0x98923)
(br 186
(br 113
(k 4 7 0x14117b57c8396b25637428505)
(br 101
(k 7 27 0x2e29d8aa9252e2594b591f2a6535112b2222ad8a998a24a6793d26a4dc44c5a9d221a9594925217d434a488915a59cb09650be4acbb96327641c9a9132aa8588e9291d2495171312aaa189a8b098f142344679371ae4e94f2225ccaa92515a4f4b69492b647ca092b11147457d6b14154c44cb910b41d19)
(k 8 30 0x8290b5045691115926247c889d248ca188fa7621a4c8959ba2168b85252321a4c4bf1313449284dcbf22e4348c90b44c11d2cd2b53c42c4ac949d24449791720a48c44d1910e294498ab1a26788b94e09b8fa434a323e50c5e833d1123a898931662328289594e344a790735c44cb096527a62ca49412525645651d20a4c46891f2c65b4a6847d0529a4c5431aa56c74862a1a24a2ac6a94125244474a2e286a98a790d23a3a448d112dc5656b1434bc44c504b098a524a68ada0a4744a48ea1a282989352be2aa3252f4ec5647497728e5944a96129250cad8a4a2658c9d8c52aa48c9791742cc3)))
(br 177
(br 54
(k 7 33 0xd724633cb297117253cb693d17e474af9432822768b90529256432d371554c43589325e1ae55867a5623a858619663744dc6e90b3a413132c958e91668e91f14e4bc928d729e8389296121a4dc6e93129e8988394d22e3544d9c610b192658d724649519)
(br 33
(k 6 22 0x32e62c8690512925e4c4868ad106354a48dd19e9d94f0ab4ac4ed5f0c332c2e5071232fc414839660cf32c598a717e45d131171864ac6591338c4a41f5191d244c4650722e8586590b1ba41543)
(br 24
(k 8 26 0x91892a263a45b92b2864a43a50b0c335c48c4750b2562fc89a32226648dd0d52161ae91a0a19642c8c8d718a32498a1a2d635c6a92538c4dca09a31aa4646490514a16a748859ba3442a66591f20a2ad3b22e1d29184d94320e2dcbf05b8871d23751d14ab58a711353c26cb30cb17e5c889851a466b8888c94c4232658d10cb4ec8f9231ae4dc45ce92a6618958cb1362ac899c63f89d92b21648c8991717e17e4945990514a584678d12762e48bad619648cd7065a324dc918dd17e44c530e92ac42c648ab18a414588bd1ba2e46f0b7226a788994e2764344a5231962328588c9562b69e93126e54c7498610732c4d8ab38c91)
(k 8 24 0x1c626e8988ba463a448d0521a16e9589198a37430c89a3219630d430c31075046e9172268588e92926e2ac8890d1ba41430c89a321c6a9865a860cf44c6b91128635482ab619648c629074ec196619132e432c678c342c011370cb4ec9588b8c942c4dd130cf48c828dd0cb2265f89190535c1ac4d8ab1427193a22e26e8889aa822fc6296116e5b4959432522468584750b25644d191133246e850cc32761aa9590b1ba8288f91322e2ac828d538c35c26ccf1ba4c48ca1a3c81913718632cbc8c51c647cc494f1234ac3a5131652b28b89bac219686874ada24a17e86a92282988828e3312948749231c64153515b24a4ad190cb11130d430c92323748892322e44d0b2142b))))
(br 72
(br 81
(k 8 21 0x5b9668e8d70d748c748a51a2192988b9226196a788c8ab19e8b8dd0cf226324598b72fc44ca711111945c4750b25e1ec9d94119248ca98e91371364650d11f21a3a4d510b414254ab10d13e5b9862267186222223a928dd0bf4348c9050cf344294b726244c2dc5f8ab27621c8292345c50c33ccb53c2e432cab16e23c6f0cb29c44c949251d235c9793b24641448c749aa21aa98b71566184d9c62183e919262374355251d2434a7858a2634433d0509b19653c899250f6264838de2265388993b24a414918cf45c3a4868829134dc5b8919190f68b8474c542c35d2f13e2acc30b738c67)
(br 189
(k 8 22 0x27642c9595920e44c6e8d11233a42928594f1a28684ecd549432ca71131966b832d1924644c4ed2513b54ca688b92350c2ac7b13b35442cb71d26189890725644c6a9c61882985f9662ac5b86f22e29c9d84d90b25e1ec5587129a2e45b8d51d26185f90b16649891a8629a594b69492ee4c4aa98b28617c5f898ab222ea78619ae5044ac64a7641ccb11322e3548396d16e718861822aca18c51622f46e8d113e2fc8289911f19657c7496e48c5389190535c45c898dd20a678658d724642c9311925e44c928afa4650c3789b1a22fc434899171a2554888a532c45cb710d3544949f19e3a4c310716e718ce0cb474538b912f26e2346294d2aa48cc31d238c6b8a190518a35d3d17e2269a84dd114c44748890b50445c919130c62852510b246234719561c66e88591714e344949254646d)
(br 33
(k 7 19 0x858e92646891322e2fc44d4f0931bc5386292f111226598d1172166748b71aa2fcc30869862268b91f30656c5596b2765048382ac7496130c8398b276294899430e92c24c91715a534aaa16282314aa9194accb12b2d62dce3)
(br 54
(k 6 17 0x9f22e464678c912b24ca084ca1629445c648991a24a53b1ae374829231052162dc378cf2462346e9562824445993d26e5246b9432b22aa988afa262c2858e930c26ce3)
(k 8 26 0xd116e324a08d528654c9d8a08a6414538d71ba1aa5f88599e1d2918858858ab1fc174c920a2fca09230534ec2fc7b0ca1961ec7105713e2ac538b114a1d86891a172628598bf2dcc30c50d72ac6e8c627632ca09071664dc958dd2464185f90515f50c559230cb2822850b1ba498622d653c478530c61dc8f86f24a1ac3d93b24645c898cf10635c538bf0b308d1c4558419322dc6a8e914e61830d1924a4dc494628991925988c9a2284324a714a18a2ac42cb91a229c5089514a5341d10b5541925b8a71723e86b95a26229c2dcb91865f9962788994d24a48ce31192be63ca696b1564ec44d37256504838dd20a23244c748dd20e4ad0b1c64d8659410a648c26d0b0b144c57c829231d23751711925642c319231d23741b0931a223a599235ac41465865a26a786f14e19644cbf11715f4349785ba1633c8e96b2761ae828434b31062b94117e28691886aa6136688899723547498638c67)))))
(br 207
(br 54
(k 1 0 0x0)
(br 51
(k 8 21 0xbf474264d724a1ae598d11724c435d130b91bca78a722e2462468993722e5ac858e930c1911d1132fc6e9071d22e4598a71530cf2ac6289b1666b83549b25e4345596b2762e48b90b1d2619312d43c8898e909b2fc5982052335c19e6b95619e378a722e53c44cb9117276434b68d525e56ca99432163a4c312b4c4311132325049588c8619928595520e65855886a1654c8f8b70d748c6188f9d221a9293512328642d1710d44c50c8990713656c85a322b62c28991928635c9196b09b90d1d241d1d2268587494a888464b71924ac6e8bf4c4430c324654ce3)
(k 8 23 0x30c929131ba2168c85591335c4648995948c374a51d21192e44652b1ae4ec6e88398a2163888594217235c6b0d71ed1d0b71ba4948c8d74c444ce315f20a41c859432b24acb68a51ba3a43a513086a52a48348b9464564b3113246414d70d517e2dc918b11d21965985b9721ba528358cb35c4dc859861aa3d8898cf1d23745b9568e8898cb4c444ce31fc3110a1a232c47d2b24626e45ce914d3144354313b4d45052511d52432c4ad0b1d253c92a0e23a8986791312330c5e90716e2ac97a3211d2a6409292b235c4dd130c3354558ac90b2868686894a888659171924ac6e8d74c45849595338c43)))
(br 12
(br 33
(k 7 23 0x33d1911a374a190b0d12262ac9b17a41c5b8689d221a629311aa32444cb904da265f88994e22244c2dd0b2cc42c5f8d52624985a89d9362828e8bf26e50c6b86793744c988349926584dd2307d58448d292d62e46a85a9d2222a9862a1a1ae4ed0512f2c22dc8c8e92824150b30c54c929072464ace3)
(br 54
(k 8 23 0xb332ca18c5172232474b714a276648d71ba19e4dc5c8bd16226c598d744c8292309320a2dc8594f13e33c8b8b12821bc4c8dd172294a995620a538829172465f818a4c5112d49b92923a45c265231232dc5f8869111124a44c99223a8286ba5e20a434d51373a4c31071863149a89b38c42c558678b117a8993127635c3a4dd0b7324828748d748c464649052165988294e1722ccbf0918a51564d5111354748288696e276978afad642c7498624a5346a89b2467185623a22294891a925544454d1294d445d411612824353112f37448c5a9d22fc2fa8894f2da3548e8629564349b9071429288992520e354e3067a2642c5e92925e414839254657b)
(br 51
(k 8 24 0x35ccb22632435d371321569189590724c828829132cc45ca08ab6fc32c67865a2e8589590b246b58598cb226a786f0cb29c1ec4d97e23258444d5f23a54ca692f26e48cb589b936262a084c9613068584c97a3544dce930c5ac9a8ab18626ce31130cb324a096b13635418d3b1ba4149186597e1d22946e96e2765046e9052465ad0b10d23244c6e8bf20a5c8a1859a5642c930b08afa2e8c93717e1ec4c95320a2be9d8b71aa2329192f2d6262a086591342c464bd1d26189a883aa648ce30ac3245994325e4dc4f90b1ba2ac82864905286374b7137264918a70b31966b88c8e91ba2fc8299e15632c8595324c1ec5298314e4ec1ed231195044c8b71aa4bc5588c9412268586b97a3a4c3123226354839c6bd84bd1926e33c538c92463742f44ed232fc4945b95622619e889ae22e42d051131965c84d8bf1134dc6490513748c55865b0624aa090b17a3a4c311338ca3)
(br 39
(k 8 28 0x42c588bd0a618c4d8a519e2b25b88891d232899311ae53c9d865aa616e6a9170cb16e53c8ba8618a1f4538b732435cdd0b3256419050d748c32c2e5190c62346e8a72464986589b2564149197e22e4d4aa93123e4bc2ad231354ec3048ca1621657c8c9430d548c7112326442ce910523248cb730c35c828c311a4d44d9c618a2dc444619d24345992b1591721ec7493111e4ac6593731653cb090d44c4ec899191ae83891a0a18646432d4122e3a46ea161962cc2949b24624c3189f0f641c9792b12342c6ea8613654c5592338c2b)
(k 8 23 0xb91ba2fc2e45f9662566b9311074ec48d130bd16e2049b05899e2fc598b718a464d10929ae558678bf45c11e678b923e41c6e8de1a21ae9189f0de45c528dd1064c49309b256a788994e2824dc8696129a29c928899d235ccb159232534528b911135c949051aa20aa7889a621968e8659252ac5654125e17e5b865aa6222564a493117262cb08d514145c9490d20a4bd3b12325e4f4ac93723254d6b08ea322549d8b1282858859d26183d92320a374e3)))))
(br 33
(k 8 21 0x1ae464a18cb0cb4348390516e23a3750b16624a5c8b0a2620a444898dd18a464d10a5232374829230f62ac43a2e19632489a62232374828bf16654d4f10519653848d371374345b9291373a4434d51135845c89b91912344c9da1620aa998614e54c9594d38c4346e91920a2fc599432a606535d2313b42c4dd130871052e46e8bf45c49465a9e19653855865a6e4a45c8d52a642c44ce930c494839c63c8828ab1132fc5b8c922e43450d0b14e2762aca996b216374cf10b24c988888c5156216598952a658448d2f16e2fc5c8d51d261842c9b07f44c95943086a526749293d12a3e8a503f99e6b9171113a44748592b464cb0c920e354a690538cb5)
(br 21
(br 66
(k 7 23 0x6a867a1a4446e88e8d748c8c891a0a28233d0b08ea26a78658c917e375170cb2562cc889232dc44ca702f51326c8b94d17224a55855b565b448d2f13222e6594f23a54c5548f9232825b48292f4ec4648696e246b58b0a1612a6a8949d2618899071aa494e3)
(k 8 21 0x3749291920a42ca994315648c8986a97e24a6b826d131962cc829a2226a789d8a52263748294319e8b8658b329c1669590b1aa2949312926e264504cb23a5345b92f17219648ca095621a6a888ad62c2858859d2618a692520e354e30e90b73446b8ab22e2225f85fa4a20a42c89966172294418dd26249889a9e226538ac9312763245389914a35ccb1110a520450d172a6414948659722dc4450b1aa1567498624a2a6839c63c844ccf1923745b9230cb2fc2f4b320a23285821cab17e415170bf29c32c528d71ba2ac9192623214d5cc4c97126a595111374743d9411131ae91865aa64bc8285f96e1966a891ad623a4650b30c2dc838d538c9d))
(br 9
(br 54
(k 7 24 0x11d0bd2cc5c8b7131464538d717e18c2cc44ccb50c22223a8ca263545b8f61969d89daa623a4ac6b8b122629c4f92920c196898a53243a4dd0929652925b4b888f2c229c8b94f44c6a9564141ed231431324d48e8a71922ccaf9370c51c42ccb717e2e4978d512532c4354926223ea088291d42c2e4e930c35c30d4324642c528dd24c5848394d1aa48ce3)
(br 39
(k 8 22 0xc9286464858dd2464148988c8dd20a48c89a2e26e37889a9e29c1294448fa325343d9252d654c9d85ba462e46b89293241435d2f1aa6186586593b282888d520a1ac5992b2465f88b913246718a193b1924148591d24621a558558de44c44d4f0ab16e37458a2e29c32c4d92b2465f85591927642c898c90d14147498615341c9292338c79113222222618e920a2866b88591346432c86ada18635c6e953246348509721969889191323a524b092b21a41c6aa4a23a324829231a23a46e8ea23214c419832e6166a18631ae4149792b14e48c4f8be28257c838ad0c6234829231ae3753b0c31d248c8296e196196888ad11e41c9b8bd1722cc4d8d5162414959232fc42c9d92b16229c918d114a2b46e92622630c4d92338cb5)
(k 8 24 0x5048e865a4a246689130e911332d170ab19648d6b0de29c32c89a9e26e464958dd4c41aa4d97e20a35ca18a71ba44ca98bf2e42ac979250c532c5288997254c8290b1322dc6a8e930c1f4618d71367186b8859662ac318c917a3142946e9231365b86f14e1365f8b695f0cb42caa93b282534828689322dc9792311335c6a98625626ce327433c44c32d1135c8388e9aa2644f893262324628bd1432dc529051ba3a454ca70cb1ae5989185b9365f86a8c52325c8889172165c4b68b12824bc1c5231aa2e45e8949d26186189b38cb5)))
(k 7 21 0x14113e5ac2acb72a648c4c90b0d733c3e86f29e45c538bf0c9106262b88950cf464559370b954c6b94332c14e32cd713e2946e90b24c32cb096b29a262929232162f4a08b10beb065649d9232c209b48d412162b65e95344428644d832165b4711374145b8d51173a4c3089a4a354839c613c67))))))))))))))),
(k 1 0 0x0),
(br 81
(br 109
(k 4 12 0x4da764bc658a50994145b8e3246284598ab)
(br 113
(k 3 6 0x35c5551313621c8b8dd)
(br 97
(k 7 33 0x34505434528b904a893072828868ba2943aa864d45b86310523420a9b93631447c869552d427e8897e0a9a0a8f8f61ae26e4bc3b8872fa26d11504434811372ac23e6588115664886886a0a6a8a189da1a57c9aa4a33c4d4468b51021746497324a50462a2e2924fd1d1174c447cbd13148c8581c8868f61ae6090b0ae2e49a8bd0bf21a9288699629c6484dd11475131d22b60e6a18c524615c2e49b03e9728586595643519)
(k 8 28 0x2824644d8d12c25346491127a0fa7491f1aa2d4b71ba2863446e8bf4343453105ba169282952345c24c1ed1719221c688b10d642c52a262c20bd44c8b87b4445b8d529a2267492f11342c959052824746e99e0b942c8c84d0be494528c90f62545688f22e3449b91f09b3a43b8dd262378434cf07d1d221cb7264374628899a29d848cb92ac494a190706899e5dc4c8a528623c8f93f24a56c918bf4444f94115619e8c94f16626c2947d18a6b86b8bf29c294438cf2324f49891d26e4d41f4d194311914a33c3b96a19459a0a4448f885a0e216465250a5286688434cf27a4743e8d144c41467a2e0a144c990cf2fc2546285f14a6489490515a2949e89b23a2229287d156314a19ae29ccb))))
(br 57
(br 186
(k 8 31 0x314558d713256ca193727a2b4868bd085a1e465251923546791f0b720e748a50e9172314859191921f4494d744c4d53111918a1412dc52a0a24a5e8c923e4446791353c33c5b8b334431485a7645c5388b8b31924144f9232fc27624a5394d3448e9112aa23ea090b1aa222748c510d2ac46420a85a1a58ca691d2a64c49b91f1a229cb310b2f442ca09ae0d129c7b097a1a4dcc90d52fc2dc3da466188b93d262594749252521669b9550a74348f82c68ca166841187b23e4c4a9a5e4746a853d0b4441474a5132162629a98f23e19e97a1e21e42d4d13529e2944d842d2f4649b91d4143245b92920a33cbf0a194941456ca12265cc3550f21a2fc8c85594e4c4294d124a958c28344c34345593518a524568adafa2a6af8a127a5cc4151d12b3246a91314f42c3450f095a0a52468a9a226678b3a6220a8b9254ec34489a0e6588394122e414e30af18626c879052e648c71882aa66d8dd)
(br 162
(br 96
(br 110
(k 1 0 0x0)
(br 60
(k 8 25 0x8591926a1b64d8ab2820e28e85d05d18c1ac718b32dc24cbd0a51864748d09f19e5f8828c326e2ac6a8cf16e3a44ac858cb2cc32ca112b5542c5131c61c632cbf0ab18633c978e917e38c9da461866d83e18633c858990fa4a48e8d522245c898898b31d22dd2329e49432cbf12538c2b48694214e2cc749561866d85381bcd753ca08d10a744c29cbf11349444d171554c42dc5596d2e44144490b1d238cc314311a20489875352284928db4658d0d71964ac748b32aa1866d9131c609b35c7491716e9189b9190ea414868ad28433c8b97eb18561361ac8290b28245cb987b2aa2fc3a461a4614a3552b0d5284164868e92ac20c6b8b325623c679131961869b86891a4d444cbf0a70fa4db3e16e44c7494117e2cc2fd2b11742c354a10e92ac41c82828ace2043a9a914249519634126858e922620c4d8ab14332c2ad171664ac354bf58c53c2dcbf38c464619b62188598a1c632cc9)
(k 8 31 0x16e344538990d72165988585699e3245999614e2647495638c344888bd14e3251311323247c71a2e22e5045090b2325352508d0bd42c8695326248c748e330c48c8588592330c748a70c34dc8b87495620a3d88fa7629e958a11922fc42c8c8bf192658919c625632c558e3186468c514d18a48c468d117e474748bd1c65bb3e20a264588a716618ca39732a63548e8cf12942c33d1328220a958618f64ec1726b8b348c5084150b2ac234c90469965f8469c612533c8f88f17e4d8c503e972344748cf11e2fc7196ec389188fa0a50c92941087246888a989f42c23c678e927624c63068a0a958a11aa23264865a0e3142e4628e91a2474b70d145c44c6597e2aa71ac619620a8686591a10e8c8bd23a26ca08a09d22b4629070c335c32d550bd1ae898829072224dc3b9172264bc3a4cf1ae4ed231c61c62dca10953244ac718cb2fc21a6189b14e344658c92262fc928e32cc3108d23226cdb)))
(br 195
(k 1 0 0x0)
(br 21
(br 177
(k 6 19 0x918cf12342c9b91910624a658659662846a84c8b33244645994e25241cbf10b2864a48e8d51d21ec988bf2a648cc311338c38c618ab45c33cdb11f15538cad8bba1633c6d9232320fa36c68a0e828dd)
(br 198
(k 8 32 0x26e53c859252aa3143b91932c828c91ae2c45e85b97e2763189f11f5042d64c92519244c68966276538928b322627c538992ac29ca79c62162fa2ad1323a38d1713b16633c53d0b2464c4718e914a61842d4f24a344a19370f62c4628e3226464649231d22f43a5410e318c3a49f1172ac2ac8b94e25638ca197e24a344a08a72cc48c828e310e3246293221a32c899071d245d1d08ca8618a9d8d12464c47192914a3a4c31432164ac89907111494719ae1888b8599865cc7190713b26cdb10518a1ae5e8b599e3546488e92f23e5b859a624ec538e309f1c65f8a514f20a2cc928ab17e3248c8d713265852855a2647471a2e1960f69d90b1d24c47198613630cdb1e46e867895a161ae9189311a35498868a0e47c8b8599363a43142f4bf44c25282855aaa2fc898e932c4ece326a276644aa92b21644d6d141162344a10cb226648a18e924a2b5191b63749d)
(k 8 27 0x12542c42c92a2622664892a0e20e8c9052461234449588d23268895a8238c226658d124641471a761c6474838ad1d221c5291325e1566788f5ac4c43891911e504918b71c68b8898cb1aa2cc5b8c32fc2dc6a8ce9864945e90d22623c568e92e433c529372323a4628c917a2cc464b720a19eb585b9c60cf44cbf0e91ae918658b334438c52a761c62cc92a82216494a08b31a229c628bf2e438c6aa6222e38c1c50b2462945c8b72324c4a98d523e3a4c30f435c658cf2562c46a8c917e17c62874a3a14e5093b1c61c632d351354c411ca511a0fa24c558a519638cb711f2622868c8891d2314719863c853d2b2a66d8495130cb4ec5093528635cc795517e464918b325641448d411c636c9b1ba19244430d0510d2ac599231d235c2a6658e924a898889252ee18a4c86f26a354568e942c41449941166838959c62260f65394124a38c9b1b63749d)))
(br 109
(k 1 1 0x9b)
(br 139
(k 4 8 0x1250d547c898e328242c6e923)
(br 198
(br 78
(k 7 20 0x1862ac4d91f0c36b44953b19619ea78618c638c2fd2b1071bc30c30d550c62ac378e320e538678331964786e8e94a45046194a14e8989589b1626884ec9f11e4bc678a51bab586b91920e47c748dd19620e688928c34347185b8cb1c633d3b0cf28638c61a9e22249467a261560ec598c329c1f)
(k 8 23 0x23a444678cb1d241c5f91f232324988b91ba1862650510516630cd1092a1650c61a1a38c4447492544c4aca991323e57ca194e1ba27c6791f2269d82dccb2460fa8585993224c718588c944c26c5991319238c43a9e1965044c89f1ec38c1b1231622f45c8de126678408992ac5044c8599a22f46e8b924ab58a98ab29c4dc42d2f2462fc3d92914a344719862562be658e31ba47c89a76188498bf1860bc678ab0cf264598e30be19e478658631bc4ec5590b27c30c718b315644ca712f1d224c9b8ab13647c1bd2b0ab68cb58dd15332c33c839113444ac618bf19ea78e30dd1c69d8678cb43449467a26186126958b31565383e11e4bc888cf23e234528e923a374989071721962ac9b1c61963753b0d725633d0d0cf0fa47c53a262186284d9662ac5c8cb0c94c471892a761965286787d44c2dc658e31921bc5e92f1262ac678995ac314718bf166538749051a22fc648e30f64c4c30c479))
(k 7 22 0x25e4dc6b92b1d241c8f88592b2ac6e8e317948c56d3110b246438658c329430cb907d1ae4d89588296630cd10ab28647ca70b31622fc648e314e2e513083a1638caf91d25e3748fa8210b35c5f8d12d633c33ccb1c625e4147185f30c30c678e316e27c6f10725e465a31532865384152b1c64c48c8cf23aa788394723a4ad0d0cb47c2cc5f91f1ba464628b915632453a26cf85b89299630c9189f1c63753b)))))))
(br 168
(br 96
(k 7 22 0x1ae132494cb0b12cc3e8b71a235486868a0a16e344bf11d38c38c414cb4ec2ac464cb20a47471a2e1263543d8ab17a2944d8d729c4c4db10521a42c2ac8d17a3a46d8e3192474c30868bd23a829111564942dd1f22e20aa08e9123222898689414ac48c82a162462cc9b8d72264748290d28448ce312b16e38c85992166414718cb2fc36cc514f26e20a6b91324a43498a320c8dd)
(br 51
(k 7 18 0x2b45e8c516e2e42e49b10b2cc2ccbf125172658658b334441c6e8d124a4645cad617a2fc1d8b329c33c478e923a8b8858e90f6434c30cb25650c619c622e324718b320e4ac868dd2329888f8e32465344f92f1ba33d3b0bd12f4ecdb)
(br 216
(br 110
(k 1 0 0x0)
(br 54
(k 7 25 0x24641c958a50d7196859051a2196748918fa354648c510b2e414c4c9660bd2e4b7085a9ea0835ca121a8e8475132465f868a6229e27a4c9c629e27c8f8b926250468a762c61969d9b61131ec838bf1c62cca713b1d233c9e9432324144f8b117a4a4498ab14e504918bf1b647471a2e2224b42950524638c6d86297a2fc6489da822acb5886a163a4c3)
(br 109
(k 4 11 0x276a79311664dc958691c626c83925)
(k 8 27 0x688344cb30c4a50b23a48ca089b10753c26c6587d17a3248583b29e8984c8c3282558a1b161961bc4991929e2c45c98f1924c46a90720a62ca710d0765848c94349444c48cc311332da30ab2263a432cc325e63d6b0632fc5b4e30d10c32e4748d5246324588d71422b4628748462fc1f46518f29c2c4e31dc3466599522620a688c921653cb594124626c71a7613235c4ecb728253c988a717e34471a5623244c74925153232988659aa2265f874a461d2558e323a8b841d0b1563a45f93b1c64f84781f4b92dc58886a4a2ac2651326232432ca71c626c68966196216678e920e284628c914a19e6891917e2dc2b53114f35413285a0a16e3a5230d750442c928d52e44bc4ca3a12b2ac8c90529c56cac91319e2ac8ea2e22e44c958a71363245c8b117a18c4f9232162aca0a7614a4448c8c918a2644654108d354918bd1373a44351d0f66186a9432224acb090538c25))))
(br 177
(k 8 19 0x21624a6792323225642d410ab19eb586a94e38c344539252fc48c8291921a5ac688a5262474719861d250c4793123e4ec71a2e1a21d24c90521626e928a70e9504718898e3232504bf04fa164ec9891d17e1ec7198622650c4793123e4ec71a2e128a692529e45cdb11f19e2fc8988991932c42d2b0bf41c5986191f41471842d132464c48690725638c479ae28241486a3a14a45cdb0db2864ec9592326c3d059a0a35c5c91910b4ac9891d0e916630d231c625638c6797e22e48c858b3196465130ad36c4ac918a1232414a18e327636c9b1b422e44d2319650c5093b25638c4bc8b9b61b68686ba161323445b5952b22f452a0a22e414a092521a8c8919050a741d1d064196838e321630c5288ba32648dd)
(br 198
(k 8 25 0x286344cb14a4a4748dd23a24a838a1aaa23c33c8387d1a28984c88f15a494689ae20e09c7b16728648c9b12338c24a8594f1ae44c71a5616e30c718e91bab581ed13256504688c32fc2643d8e916e23c4ace31ba3188c925126344748e327c464264d723a4c46490724a44c538d11c65986b8d124a2dcca8a50cb2b2898b909947448d31086a16354378d719ea78a785799e374a1ad622242c450b716627c2297e1662fc5594e1969d89d9130b94c4bb92319e2945591d45c26265868a7642c928e930c5ac9192b1ba35ce30644ac4353b26245cdb08b94f2dc498bf2d62f4628b113e38c1f51d0e3504928659561c6344d70cb1c63545c8a529c4942f47d14e598528b317a3247493227622e98886a1648c718e930c2b4db11329e4d49b8d720a47c5594327648c718db26c6d)
(br 204
(k 8 20 0x1770d144c9891d0de38c156d398f0de38ca710d42c38c6b8d14ac38c9595326e4bd3b1b629a4445597317e4dc9a9912aa465250c31591a2658e31563a46d91d45c38c618cb19e45c9d895a6e57c4acdb12b5545090b232a785588ca1638d411ba0ad24c6a8c52b61ba558b90b92cc21c6e96e1669886b90628671871a761265283e9311722dc1490b0a621c928990b935c8e9961a22fc9594316e48c9d93636c48cbb94f276294988989c61c66d91d1d26187a0b12b46585b94a2765c8958d14c445d1d1c61962ac378a125638c3e9ae12638c630ab1c64f871a8217a2dcb30e319e20c6e8d111432c718a529c126b58b92b65f86b93b0cb3449290d2163a4c30ad36c4ac8894323e414a08b71c648c9d8db26c6d)
(k 8 30 0xd144c858e917235c588c51922f2558a78de504265230ab29c14a6590b30c44c74ad612535453a560ee5f886861a3a5dca789b1565b861a760ee71850ccb2b642c9d8e323a2ac74a2e1863547493b16e23c4ace318c2646191d2624ec7193e1862564c91110b4949891314e344719661ae25650c898c914a1f4354b932c5887b17a314b58d114f2dc2ad231133a43a5410cb17a2dc989660fa2cc4f8452fc4ac898bf16653865a7614e21a8593b1d26188f98f1ae4ace30644c4a78c336c6e8988b6986564838afa4623e9d8619b62fc4d49d8db26c48c95a3a24621a4950b1564acd714323e71832ccf17a2fc228929ae29c689071c63a5131ba1e8494cb22e3445b88ba6248c1bc870d11148e8ca8d114a4745b8e92642cca72825ac32d3b0d738c2dc718cb1725f832c74a26294a08d123a678659531564ec6890d2163a4c30ad36c6e83451314e56c6a8bf1ae4145594327648c718db26c6d)))))))
(br 177
(br 96
(br 110
(k 1 0 0x0)
(br 95
(k 4 8 0x22632c718b913e354828d1)
(br 60
(k 7 18 0x9191120e4c49e91d22e22e898d506f15a474a113747c7190d0a51362348e8bd41436c4d91d20e26265886a3e1b68c88e93d15a354868c52e445c8fa2629e718858c513633c4f9ae1e8658b31b64786b8b313636c294a118a1664a4b71aa16630c859721b642c6f09f19e5588693705e26e678db32c4dce30cb23c4306199629cc9)
(k 8 25 0x8695b30c4652312942c7492b0cf44c2ccab089264434a71114942e517142314344748bd2dc6a86b8cb41c47ce30c324653c8b95536c29c618e326a648314b71321bc68867a2619eaa8a710b35c554cb1c628642c8886591a38cc30db1561b65e8d54942ac6ba9a19e36d0d0d121a0f66194123a2645e8db22e8283a8a5132474858d720a2dc8694207242c598b71c645c5e9920c850d1917a474748b115a41c464b71422166b8adaaa33c30d230b72cc47c65a5631445cdb14f38c3a48b8c516e42cab0b70be33c6d93615933c8c91123e8986a8cf16636c8f0a718638c8b8cf3243d))))
(k 8 28 0x23a38c5c8d53125cc6192f1b657caa857d3750c5053b09f47c5b8bd29a4ac44cbf14145c3a48890728230c8ba461ae44c9a94322e32caf8bea4a85844c8399633c9d8c31c66485b494a6e1c4678db31231485a1a1862fc4ecd129e4a430d771364dc474b319e48c4ed5f1234d44ecdb1075048b8b09c6828b6864ac25c4a3891a925048693d2628c8dd091a264448394f11150448d0b0bd4646a9170ab1665c86d8de166314a10b334453c688db0fa494cb1c60cb53c6896b13e2f432cab16650c9191719e38c6da0a25653c2c50b0cb2ac719311b644d551ba1c62765b8dd19e24cc90d51c62cca70e30b74ac5e95b19e26c318b32465f81ed3b282324c59191d2106858d72462fcb58e313723e2ac9f0cb2cc2ccdb30c2b))
(br 195
(k 8 23 0x136658c31d2374538710b135c5b4e31722cc41c719432464ec978ab2dc48cc512f0d7434898dd25630d0b085a6a8c8918b90d730c748dd1a219e898a70b91865991711123250c748772562cc30d0b25e262a6885a0e2da9299624a50cbf1250d524aa48b6ab2554a690b282246a386e8e947444c5f0b92622fc9492f16e42d430cb2ce4954f10b126374918b31362e4988a52841bc7487b1422944c8ea1ba30d3b16c53ce31b45dc8f93124a23a748d725626c6e895a464648385392b2cc24c4d8e924a45c38919166898a19c60a61bc3e86293245c6192f1ba8584a0b319635d130e23a4619051ba2468392b1c61074ac719292a6294988e926a374b7107222628898c51864c50d0a0b5e59caf90725e45c618dd42c44d1918442c558e91ba2cc5c91714e156294688b91364945391f1ae6588e865a7644d4f0cf26242c7492330c22e33d132fc50ce30c44bcdb)
(br 51
(k 6 16 0x28230c30c85a3a20e918a519634433d1311349432c4da6238c37430ccf13e4bd3b0dd19644c839251c64654f0e31d22f46e90b45c45c3552b2265c8db)
(br 21
(k 8 29 0x30c528c920e2c45c91317e2cc26461a461d28b8a189b1ac32c868832262ad3b0e911357c9199e19695864a3238c474918c30d14ec5593523253c7196e13b30c95923314276869252321968b87b10d2ac4f8a523e41caa8632d648c4789b0ee2fc6b8b30d124a464a19070c62cc74a2620a44c59a562da718320324ec929b61864ec2e4cb2b62ac2e49b1c64ac598748e30a548caf8dd26a5b8618ab35c3246198a24a30cdb2323c826d3b2564d42dce917a4c46e9130c335c2dc8d23218664886b1e1963b8539622565f86198a13b30c6313e2265989295638c4ec618d51c62ad2313136c6d089a4a30c8b9191ba41d0b)
(br 54
(k 8 22 0xb913245ccb18a2cc618d70c342c19e688a717e2cc6b0b726c3754111349433c95a9e08e96e9591725e558958ab2162e4618b725e27c988dd22e9d8899071d230d2312b1ae4147495f23221aa791720e1ae8989794a2268f8978e921a32ccf1ba14a988988dd18644474a3a24a20aa197e0d144c838e91869186216e7189d8312626d8659132864446b87126a4148c865a2e26a53cc305c9869d8c513b36c3448b8c348c7186b8c32823748c91742c5b)
(k 8 24 0x19e2926593120e5049287d132474af8d72862f45c8b30cb31426cdb08d18a4c46d96b30c5b4e31072224144c97125e45c5286598648c3d8e315636cb7083a5e33c568bd2563750b0bb97a8c86590d0d750c918bd23e4ac748dd17e256598e311d4d46d86594a17e32c8592516689836d6d23a2dc989411a244c5c9250e26289aa322188b8cb1ae42c6e844d5933c54d230cb2943448696d26a50c648dd17a1f438a7628624a4353b16648cb70c94c441ce30b31964c8959352164ec718dd0e944d1d17729e0fa9d91d26245c8f9231c63a4c312536c31)))))))))
(br 177
(br 66
(k 8 35 0x16e4c43445fa2626437849a2e16ea789f0f62265586794a09b2e4439131d28585f94e4ec20a5c94320e44c254cf1d219e868ad0d12fc559311054642052514e6583151d38c20e829352f220c5052326e2fcb094319e132658b324a246889131a229c719ae07550c8c94928e594b594d26a5f4a08bf1aa10b464b7111314928cf22e4a423482a7629a6888c95622e5384153710b464c28bf27e534599962763d88c9373a43448c90d13b4dd53062a3e42cc907b48c48d3109b474444e330c6d8dd)
(br 96
(br 110
(k 1 0 0x0)
(br 60
(k 8 20 0x2cc928cb19245c8e94109b2ac3783e94a14a4c85f94e2827185e8b319638c688c535c45cdb10b11a3a45e91d30c2cc4351324a1f44f8b916e35464867a3a1ae264a50cb29c8b86597e26e718a29b62162543a88d1d24745e9861585c8658de2cc5586ba4a1068b8a70b91f4435311aa1966488997e282718db08d1291f47185d1aa2f48e9861e84d87d282464264a5246414354bf1a21562cc6597217244c658e335c45cdb07d29a3a4988b31b63547191d30c43)
(br 63
(k 8 31 0x678659862267484f9725046890714a2dc628618899966b8ac8d70ee29c5c8cb1562541d8d526c32c8990b1722ac498ad2463446a90722e3a45b8c510d17a1f4559662d86599211a1ae8693d15a8c86597e36c22e748ad18a41c82850c4327e658a19312cc26d2b09b9968985888155430d230ab2dc32c3b11e0ae2166194a29a4345e87d11e6b8869b622635c3a4cf1b645c5b8ca1b66a830d431a244c568e922e29c5b82f4d741c6288590519e658d51b62d88589b2462ac599070ca4ac9e8b723a32c898ad2e432c1f50d32432cbf00430c9591322e554e305988d25620c5889b0f649449859a468986f2165045393b09b2ac32c7d2324c48b8e31aa1d25287196e32432c4a8d110d35c5e9171d21f4718d52466186789b2fc48c6b8c317e44cb911936c31)
(br 33
(k 7 22 0x35c618e918a29c598ab19645c508bf1070954a4c909b1862fc598ab1964946294329e47d8b0cb226479611aa1aa6d86b8bf38c2fc888db2162be64a1a28638c868c320e21a6d8b30db1563188887d1aa2228690723e36ca1936315370d111a2fc4accf0d10ee35cc316e41c558b31b61a29184d8ca26abc8a6a8245c5ea0a2162ac8b85997a41c898bf11e17a6b8b906591a82861a1a4c519)
(k 8 19 0x4441d2918d744c628628c31d285917192192658d51b622e5f85a91738c2fc888c927636c6290b43421a658538e241c6d8b322215671888a4a1aea08a19131c641c8f8bf26c62a6e2160f6619350c62dc919410b31862948f923282a68d10cb23430cdb10b2648b8bd41442c6d88f11345c1f4ad0af17a1f4650bd35c30cb90c341430c64a1a4c5191231562945c85ba3a2cc2e4bf14e4ec33c3790b28624c529190a1324aa8a724a2fc3e99612625e42ccb1661f4d714138c53cdb04d8b14340e4d716e354a08b922e2cc538db23a38c5e8e930c3d)))))
(br 186
(br 54
(k 7 27 0x1369b820d374ec9586baaa226a18c517d0ea4ecb3a162165b8a113721635d070c94642569d8ab0cb16e8591d4142325b8e95046e85b85a9ae3a49d93148c32c33d132465f859955232504588bd1722fc6b94e17e3a5170cb25e314588a52aa42c5c8b316e60c9a81ca4a5346b8bd1352fc8e89d94e25e9891728248c74986256374a192922e414e31192464c4db)
(br 48
(k 7 28 0x2aa4ac5c8a718a1365cc889862dc2ad250cb41c688a11664f49a8839d24c42aa5a8a12e24ac9893d28e4d4948d744c50d1f23a0fa434a98c30cf4ec3152b286354989074dc354bf1c626a6d889a2e1ae444748cf17e36c6191748c21a276a6996282889070b92dc2245d05d5f424cab0bf2f48e82dcc318c918509b638d050b31b630c5589a95a1928693d1d28c8dd)
(br 63
(br 109
(k 1 1 0x123)
(br 78
(k 8 23 0x30c30cd716e41c7484d9663542ac3b1923745f85f8d628644c4189318a41c5b8ab11342c648bf232186828772562e4598679ae6582d4cb156464748b30fa2946e8c918a196374b70d11965c86f0cb29c8b8659132fc4944dc9d95323e6592f16e3545992330c2b0cb08d44c558b316e2e4648a50de29c4a4829ae45c2e48997e1964dc5587b25e54c8f8d516648cc31ba1882c432cb533c5b9191924146e94113e14a2dcab0de1568b8a717e1361f4559664ec26442ccb16e354a992330c5b12b1ba5f4e3)
(k 8 28 0x13b1d2414688c528248c4c89f1622f46b8bf22e33c648a516e13f32ca08e9262464a99230f66186588311e56c5090710e4c4568a70cb44c6793b14a34444cb90b91865f8659ae2760ec9589da4663c3b9361589593b10e29ca093518a4948c9231ae2cc47d111d21968392f16e29403a659190ea41c5b8e942c30cbf0c34c42fc67a261864745ea2e218858b31373a4568d1226186678b914e18632cd705eaaa2b43e93d49430cb70e91a22348e8a72943548997e2d8e31ba19616a67867aaa2fc628b92162dc2dc4c8cf1a2829170b7464648e3074a3aa08a50bf0b532c598e32326b821d050a717a9b9412163a450d1923a48c7198637431)))
(br 33
(k 8 34 0x9b8cf2be264928bd0c54446d888a6a38c28468a260e3234c916e20ea0892a162828b87496b18645d230c31a22845f88316653cbc95317a16ea190b1b641c41d4124645c7191d4143a45693d19218686a3222244ca18c928226c5b8c512542c44ce30ab45c6d8a08e92d630c8ba461b62b66594d09934448d1116e1b683885a8245c7191d4144944d4ad27a36c8290d4641908328654cb98632624d4a095524620a6b91927a29c5e925192196888d11663a45f8b723a196838c51c619233c51d432322e46289b1c68983550d12333c5b9071722948989310d30c8e89297a3a50b0c315629c2e8e323a2f5171b65a835cb507d32c5286595615e599130b7324988b923a4ec8f8c30d11364ac898e918a41d371132fc44ce30c336c8b8839131b63a5230af14a5345f841d0b2e4688b30be284be93516e36c5e8e323a828468ad0c94f486a32188dd)
(br 12
(k 7 20 0x9b8cb2764ac2355520e6244354312b5046485a8cf1961d49d8992823a50b10b156628618e915a4f4988cb23e2fcb711345c718db0cf1ae36c6191748c2cc5585d07d2e42cc61a1a2f432cdb26a2347191d41436c2e50b1ae30c749312268c8dd)
(k 8 29 0x1131362846a9072764bcaa9431924ac62862a8238c5b8db125196858a0a2e2823a46191748c26435cd11864d45e8db0c620ea086591a474919171c68284683eafa4945693d192435190ab1b638c4d93518a6545090712b5043a4b723e1968588397e1b641c988b11ae38c5c9132165f45fa4a1928b86b8e918645d2314d0db03930ccb1c641c6a9114144448990722e2fcd112321623c6593d1d22b51927432ca193b20e2fcaa92b12b5045b8c50cb42c71871a2e26a6d8838c322e91853cb718645ca08d126a2f48e88d1c68288b9412fa2e48287d2464349e8db1d28c86237415a32d0b25e1a28291910b50c4f8b110b3a49185597a29c464b30cb31416e6599227a48c749aa16e8e8558830c6314a092524627c6b97245c2dc931134c435d3b11f172286659830ee33ca69312a626e748d70f62f49198637432c8997e282414aa9c636cb5))))))
(br 21
(k 8 29 0xb1156262598b924a42c42d4f0dd1ec648c510524646485a5615624a4dd1316626cd710b20c3a4d50d726e3248289f50c8b8a1889a465f8558929ae3785f94e4ec1368f9732a633c4098b2d62aca08a72ce2769b91723a4c45c8b32464647494f0d742c3a4d50d52fcc30749863549d91f0ee4a4b293d0cf4345989ba5e4c4a6897aaa21a958b705a92f286164495352f2aa8c321a3a50b1132fc4ac74a3a2e28387492514e4ad1909792629a85849a86474294c31668299626e2f4a688720e30c9191736c27e6182d95e20a8f91723a4f48393110735c5f86ba26374e3)
(br 142
(k 5 14 0x959131d216e2fa74a8220e988658de29c88865a1a1d26193b10738c8b8dd)
(br 110
(k 1 0 0x0)
(br 92
(k 6 17 0x12541c6191f27635c5688290727e2b4929964a447cd51d216e41c2dccb2329588292b29a5986597e44c9e88589b1664bc6189ba7650c8c8c52265b50d)
(br 152
(k 3 7 0x3548b8e327636c86919)
(br 82
(k 5 13 0x12f36c6b96d2262268888fa9a26e46483913252a186aa1650435cbd1134f442ce9)
(k 8 25 0x68a76464748ad14353c68d2b20e26a8988b93b194414db0630a619e8993f0c924c8c865a0e2cc2f859a0a11a719171072dca18bf0cf2163a48b8bf29a38cc30b40e2828b712b4656105715a2f45588596e464af86f19e6146d9360af32c5f91719e4acb58b10961bc2fc9b16636c5b91e22642c658a726e246689431623545b8929864ec6496112921650c5985a9ae30c6a87b14e3150d0c32fca089590d10d30c5ba0a45c35d071c6ac8928c31b610b495132862648b8a998b1535354f28215a7185e8c33545f5291254ec4944954d252505d113505d464928a79aa4ec948e3654256aaaca15a15a9b92320a505ad1412aa2aa898c356432c44513186688b29d234885886a6e2fa8f92b22638c7486193b1c644d250d741c8c86190d2165f47192325630a9db5221613f6552b17a5cc9b9292be50456a9e20a6d815d1113f414a08d7276194718aaa4a2f46dada3e88990d13b36d3d))))))))))
(br 189
(br 113
(k 6 16 0x8293725647c8e91312330426ca9a0e20a438d717f50c4ec898932862dc5f92323e27c3da2226e4ed2504da2235c82a8223a8b8aa92d31e20a32c8994314e9b8b70f616e5f8af14148cc3)
(br 109
(k 5 15 0xcb0ad94332cb9a2e46491862a6e2cc4d8bd09b19623c9ba9e11e32c6513b29c29507)
(br 101
(k 8 35 0xf60b56bc5294926a6188d33cb28b5a3a1869788302d5116bc8792f42c5b8d528e2927492527a25a554c798728e4dc558b71aa20c49a5615a5989bae619e5f91f10b19e3548f911142554b093d26a2dc629922164ec3451154c2346bc9799e2fc539251668c867867a328b833c95a1a60d0528611942c4152f23e29c87874a2e2568e8a19593444954f56c57ca892929223a8788eaca19eac955061a22a78469923145b8869aa21a0de958c11d2858b98e951c60d1f041a56ad8969471a74dc6a90f50c44c9d91f2868b886887a8647c8b8a1a56828949372864144a4b2a5647cb316546585129216172958d114a2164bd451592cc34492a9e24a50cd7129324678c394f474495110d154c9e9172be3a54d09da5e3a450c898b093b43c9688c9724751716621e95895a1a55531059a5644d07)
(k 8 27 0x48c48d4518a2568693720a41c2bc99232182898a526237448c450a51726885784b2b2314828dd232294a393723e24c8593e11134444d0d1ba6784d8ab1bc24c85892966374689312263547d08fa5641c929191ba34489a9e0b544c6e8c520e47ca192311342c7b055a222465ba7620e2b6216a79234bc9a8710fe3144bc83aa619e898558f6232bf93b09f50c418599a223c4449b35c47d170b322e214a09050cf3443e88f29a41c928c90d627c6a8b72fc2fca709b94325e9d9732b62046492919e4649188ca16246558c522e21a4c8bf0b313562cbe8d114e2fc4d87b2c24dc8693b4942fc91864ac289833d3b0bf14a564b994d1aea189f09d95b44d4f20a51c2cd2f16e2268b90f1435044350b0b30f654c4489b2ac4bd231132a618a6b9292165ea222864b4559d213656c8892f22e48c85931354c3))))
(br 45
(br 237
(br 186
(k 8 25 0x3a45c91d20a2566b8d105ba0a5f44f95f2cc9891f2224dc2ac928b344c42d3b19237417a6b98b2d6264ac8ac8d52e49e8bca3a4ec989131d233d2312345c33c44c932fc53847c415431922345e98245c8892314324645c8f9a72228986491729c44c991231a23d83d9133142cc2766889b47c9196e2225f85f90b35444ca09d26181929fa1620a958cf26a60c50d1927a3a4928bf14547c4351104d51930c85a2e286a79731354c48391d082a869b8858bf13f3249491727a11130cb594f0ae28494a6e216444cf13546442d2b15f13d3258913f2cc3253118b2565ccbea3a41d1332c5048892320a374e311929e30cb99231c621cdb)
(br 159
(k 8 27 0x2562aa898dd232414bb861a161bc44d2311362c30c991074745654116d49449456d131866b868a2e1ae42c9311d1bab5889a9e1724aca717329e5649896d1353249e94d12b35c8e91932c50c55923216a986b95323a4acbf0cb38c2d4be9051925046e9114ec43462cc1996474598b72861725f85f10e1135ccad9552824149491929a50ca98d516e4bcc312f286444d70e948c4757713528644d310cb24630c74ad62221ba8592b246ac8898cf4ec4ec659c615633c658c929e2dc48d0b1aa1063a5170b31964c8a71132fc44c858dd24c9d8558b71ae71865943222504978b71d25ac4349dab242c8c9864284389b10d0b944c7498620e4981d92333c379590a54ac2dd3129e1866b895a7607b30c991134946a88fa2e1861eca717e11330c4d90b16a3148884199222e8c8bf2aa658aa9c660b3e1b153cdb)
(br 162
(br 96
(br 110
(k 1 0 0x0)
(br 195
(k 6 25 0xc199e32433d0b16e3549794320a54c41d2313e24c3e8a717e172598a789aa2698891aee2262f93b0bf23a7184ad0b19638cd70830ae204559231aa524354b910d1f4be80e4cb2344dd1d1492f4748e330c4dcdb)
(br 198
(k 7 21 0x5e43450523245c8594118a2dc504e90a71ae838689191868689190b3246a8db11138c4c46b97e0fa474628652324f4868ad2e4434b690b2322b4a6a4a11e1d22b8ab18a29c6b89290245c464cb14223286888aaa1a229e8694d23a828469923546d89b9c626235c4f97e14d4148990d15a5c8321961868991922e42ca08b718a2827484da0e1624150d1aa36c504e30871c66484d97e21a2fcaa8c52322b4b91431c627a6a94d49431)
(k 8 34 0x1412326b8c51d20a2688a0a521ae47888a1a45c464cb135284aa8a690d1424ec8ea0a22248c6188d28218a5591711932c8686890d414414869420faaa84a21a0fe6590b23264865937216504aa92926218c4f9532464ac508a51662ac9d9071d22b45384092916642cd70ca31421a6194f1ae4d86896e1ae474a98b31562dc8f2d46a85291936c30c6b91d38c2563e97e28242c8991d27a434569720c9172658cf0cf25624cb99531722ac535431d25048389f2945389296e19e9186590e4ec26c919c621632c719ae19626c558d70f644c948cf26a4648b897ada534859412461665e91d1d238cc311936d9f))))
(br 207
(k 1 0 0x0)
(br 109
(k 3 4 0x10630ca18cb)
(br 21
(br 198
(k 8 23 0xb71aa45ca089f0cb284628dd1ae1ec5889307d2cc354c90e92f45386b89b38c1ec598e328627c6a97e1664c8b59131d2344345291aa2fc9884d94a38cc310b0ad494538d12324c4b907d0dd2dc8b8cb2262cc162598cb3443753b05b9965f8658831362ac688b353c32ca70cb27626ce30b31c64c88886799645ca08d516e2f47491920a42c9187b1c66183214332c8990b192464315230de2265590513229c2ad1718b27650445d132462dc858d50f6618dd13b38c9d)
(k 8 21 0xa7865a2619e8b8dd17e1265993b1724944d8d70b320a4ec6588d3442dc678ab0de45c85ad6256a086594e21a264414cb22e29ca08b717a3547487b216618618dd38c21c528e91ba2e42985ca4a26c6b86b865a8648c439170b144c9d8c511a6886594e216a08898cb1aa3a4345112a62fc3d90b30c32c5f9c61288989b14a2e4538d70b13444652510b50419662d4319e5ac2653b2462dc6a87b216618dd13b38c9d0a52b6534958e91661f433d2312347447d3b2ee1d230cb714f166838a70cb2565f8dd0b3256988918b308930cd70b123a3748c9052824d4439230ee4d86189b38cb5))
(br 195
(k 6 18 0x568cf0932a6888e90d72cc6a9071074bc8f88593e2a6a7859a8645c41cbf14e1724bc7489799e314538d717e62c6a98616729e8994322e23e8c9731314ac4455510b63c444b3143414839962a62869589b2464ece3)
(br 198
(k 8 19 0xcb14a2f4588e308ba1648c9d96e1ba6487196614a3248b8e34c435c4d9111aa5f86289b8a650474a3a1aa414859721c614a2cccb2642ac868cb15f314528571a220a5c868a522fc7185c9aa618828a9a1653ca18e32262a6538748c29964bc6ead627c2dc4f97e4ec42ccf0cf48c44c6e8a545c1425b8b9166314a193b1132c4d10b307d2dc9909914332c5b93124644c7489292f2ac26cd522e31432cbf1c66183224a35ca78e322632c354a724614a37491a2e19e2c4d10b7264444494cb23a48c9d87b1aa2dc858e330c9d)
(br 78
(k 6 15 0x6e8930ab3a4598479ae1ae688a9a9e354a19170cf16e5f8a712f16e48c988d7232354c30a51854dc5f92b2e6554599071434144ad3132c44ce3)
(k 8 30 0x889051ae25a4150b1ba3244acbf089ad660ccf0ab17ea982cc9924a45cb70d14ec45cb5a46246a088e8d72767184a51f1d227c599312ee48c41485a5e1a28b8749aa35c32cbf197314719861aa2ac42cd710b4145e8dd1922565f89589922e6785faa6132344598cb10e45cb70d14ec2cc8ba46246a089d9130e929a43443abe33c6b98b132344628918ae1965f98625224c2c4bf38c2510d24a2b48f8ab1233a4aa8dd232324828bf11e5046a8858dd17e5b868a0e16e3a45293225653889a9e1ba22668a2e25629e8985fa8617cd092516647c97885a0e4c4cb0a1a5626c9193b38c6115f11d222375512da4d482941232494bb90b22e23413eaf91f50c21d4f0e9262374838cf4bc35c74a461323a46a8ea0c310e474cb1665dc4693615f30c9789f28253c4392317c196a18b328418c959232dc2cc61aa61aa44d3b0b31864986594e0c332c598b72fc3744d88f38cb5))))))))
(br 168
(br 66
(k 7 17 0x14f1f460c919ae44c2dccf0de3542266b95619e4c81bcab4ec8b85c8932fc23ca71350d545c5c90b1ae4148e99612926a48d132622e46a91d11f10d35c8996b14e3553b1431436149493b1d285986117584888d7186718db)
(br 96
(k 7 21 0x2e46885b9664dc8983e8b535c344cf2761bc9285a8e92ac2cc991aa1568b8498e91ec5388595910b44c8c92f23a11d1f4d713b2ac468bd0d11ec749861665f889917222554a78c920e21e858a69724745f8b2a322b2829961561f448cad23221c838cb18a6d8b693d2b2474e3)
(br 216
(br 157
(k 4 9 0x14f1b638c9b92f1ae444898dd)
(br 109
(k 2 2 0x528af)
(br 90
(k 6 21 0x2ac929852da584ada2641c5c8d51134348c891a0a374bb8898c34c44a4868d51ba8e8a19c61aa474bb8dd23248c47d051c616e3549895a4d833c74a263748c86aa6238d53057a8653c9792320e354a98931d23750b)
(k 8 24 0x15b15b4c448d9b21a72c9498b1265ac8e94f15638c1dc678a1ad656cb086320e0ee74925068a525f51713723e53c8e9668982e4c327c354a09a92b24c45c9671ae614b697914e494719194ac12d3a483a26374bb88e9174c471aa625e226a19232a645c9494f2823a46ea1622e56c35d4312b5645588ba4657c37447ccb316156ad888962252958a744c44c61891a6a4349e98b2ca5b46a90525e504a68dd5ac435770cb2562cc82a9e22e19eb597726229c6194f2864984451321a3751d0888969d28984b1ba5dc57c8ba6221d530a199621a6b91d2ee53c748dd42c32c3192938c250c31ae4749b874a462ac71848cc309b4dc2654f17e11e538d124a18a48d170b1284aa8839923748ca260b348c5593e29a4a48e8899924346e94123295841c74a26374bb8529174c471aa618633c6b94123a53c748dd42c6d))))
(br 21
(br 198
(k 8 23 0xa088594353c6b9252264c454ca70ad4ec42c748dd14e2fd6b0bd36c2aca98d51c647494a2e16611a659a21aa1aa659110e22e44c9251c642c749861a245c898d729e196a185b97e2cc0a6888cf0fa5dc8b8d51a29286594e2864c8889c622638c6e8d14ec53467977246464988b71c63a4859861862f4529b60c84d5251a241450c85986534a08dd2ee4c453d1d1311a28b86a9071142a63a50b2ee5b86b92b29e378990d51862645ba761962266194e0cf32c6197e18635c4c4b748c41ce30c536c6d)
(br 204
(k 8 27 0x45c65a2624a85864a8622632c9911321c9188ba3a196344b90d135c22655a7616e2ccbf0cb29c42d410a728245ce30d70d54ec8591322238c3d8e930c4c4a79b605b9a2658ab1ae2f442d411661aa4c46b9171a2928529321ae9d85992b2fc2fc4950b11432ca709b1322ac6a8cb2624645b8e9216618839431867186193136c3d0b72b62266590b2fe2169784c93e47ca788f885ace4bca792911e27d4315b29c50d4108f2b62cc631431d2315170ab1863d85590b54c136618cf1ba45c5387b156b586589b2fc196689252822cc4ca561964ace30c51ae2dc71a762766d8da18618647c9788720e658b72ee1f4ad8478959966b865a2e256988599a21ba30c930c34ec32cb917325645d1d0b3186a088b84799e2dd4f05599e30d6b18b2565f85f8d71863d88990738c08a8988728248c9a9050ee50c7193636cb5)
(br 90
(k 6 20 0x2ad3725254d1311e53c6a93123a1023552b129434565050c34ec22630ccb1d285847cd51d241cb910738c6e844d672562ccbb8a71ae50c5f8771c64d8db)
(k 8 27 0x7492523e4bc33d4f1ba5dc9893b09335c5f87b1251aa50c4393629c2dcab14f36c53c6f0cf54c3a5410e948c474e313114a53c898e323a4a5170899962cc5c9a21b629a65865a2223a4c9250d54bc50ce32163a4c30678c921644455a265644d5311ae1bc2297728245c5051d09aa26314598b70ab3a499113256a7855a7616e2ccbf0cb29c1728990d23a534919312322dc44ce92166189598b2527189894f26a6d83219e2ac588b716629e5c855a824ec344d70b91ae5dc8ba4a2261568588a2562ccbf0cb29c4945994323e534919312322dc44ce9216618a08c338c30c9d9b61e89593712b4949789aab647437977216246a382ccc310e4c88ea8229c444b9a9e16632c6b88f252504b590b29ea18839432fc4a45588f45c21c59855986a989192b38c44c628e325e3753b13136c6d))))
(br 198
(k 8 20 0x45c33ce91962fca78b30991aea186ba46256718b58e34ec38c92a260fa6d8898b32e438c83871132494888d529c11a658b31322e49d94334436c48d131ae474988e31d2618928cb1aa29c3a5172a65042288b9250c65b88999e20e718a98e31bc918658e314a4c8b08e924a4145894d13250cd10d712650c68a7611e4c4db0e323e4945285ea2635c8e9311d26183208332c8988998a2f41f4bf26233c53d2516617e5c8748e350453c929232264d8859ae1c62be6594e2626d8898cb2822e49d9a2222434434d519636c988b716138c7490b30c6d)
(br 195
(k 6 17 0x748dd11335c9288e9323442dcb310b5642cc92a6253c8b85997e29c2dcc797729a48caf8cf13b354979191d26189b8cf25e4c48b92b1aa2e48e90732c4ec619b628e50c9891d20e48ce3)
(br 204
(k 8 25 0x2b6494a78d728248c504e31aa24a6793b11d1d237465ad60de9886a91d2e4494bf1532be5386593127621c7191d45c53c599133442fa8993b1175b43448d14e0ee8894117a4746b87b1c63a4c309305335c3e865a2e53c5b93b1252e42cd230dd1aea084c91738c45cbf1531c650ca70b31966884ed4314a2e42995925e226658b71aa474988e31d26187a22e286a78b09864948c90736c4948997912645c558452a613232d0b12b38c4945393622e3784bd2565c33d3b14f36c9182651329e3748c92f27648c531255544ad2909296e3a46e8a7196b587190b50432c899411724ecd113125e2b26591323a2268894d282226b588ba4a1966d90b1d2618da21a35cb692326241c8b85992322e8e8a19c61d23169b94324a554648dd2321d29190744c44c71943216a78979111aa2dc68a7636cb5)
(br 90
(k 6 16 0x2aa4dd131aa37444d31141474bb88b94338c3547193748c48cac8dd2324c471aa6226a78748d71ba4350b0ad1aa504749072e44bc888b71ba9d8db)
(k 8 31 0x11d33c5997716e4c4a78b99ae2fca98ab0de2a6538989b61ba9d874a821d29188e9c61d22ee9893b2464a48e8e345c226658a713e314588d71662e4a19a213256c918db1aa4c45b93b1232e44650b14338c749860cb44c9b92f12650c4a4e92ee374628b717220ea793108a2e66b8bf0ab29c33d5312550424c6f14f4ec2dd230cb38c2fc204cb1c64a5170b717e2544f8c51ae2c4598b92866889d9b616e21a9891d21646438d1325e35c50c869963a4c306442c928cf26244c5388995614a8b8678a526435c8ba4619e2648b94f1bc32c5990516e2e4a19a2196718718d726e4c48f9434ec2268685c9ae5648e9311c63a4c314f36c3d0e924a314bb898ab22dc2654f17e1aa4a48ea2e35c37867aa61965388ba7629e6d88ba4618a3a541117282718659132822e4d10e313b44457ccb2b65048b8ab1135ac4349324a1a29790514336c858e930c6d)))))))))
(br 207
(k 1 0 0x0)
(br 109
(k 2 3 0x262578c3)
(br 195
(k 6 21 0x13725642cc1943061a86af8cf0834ec4f94f0b34bc32c59a3e1d24ecb712b2269189192f29e44d071131d229c6e8c324c42d1911f45c33c8b92b2fc216869131d24746eaa62525b4e3)
(k 8 24 0x56456cd71372944954d22e47c838dd2462262266193b33c2945e8fa0c335c9f13b2dc48c46a622262648b8dd47444d4f10b0b914a618cf19645c44d2314e53c830b918a2865b94f1ba42d5306489344c919192cc2cc6197e13632c6b8a72762ac898c523242c92a5611744cbb95919e0fa8592b2464ec8e86f1431d2a0841d1d2644dcac8bea2647ca08e923a4c449986186538958b31865f85249aa26234c58cb25619630d431235dc8c86589b26e9888e9232dc132618d519e2dd3b08999630d0b0ac53444ccb286a783208898656d1311345c26d0b14e4ac4749911d1baa082c4d7494344539134ec276618ada26374ab0c31d2918898b753c21a618e9262204858dd24c32c858d724615a749171ba6789588ea2645cbf1b441ce3))))))))
(br 162
(br 96
(k 7 29 0x38c6a8468d144450891b1232c32d6d25e4d4a187496e45c3a4ab1b642c3446586191a35cbe91d17a82888845246174948631052f4be93d22e354678e31b61b6414b726a0e22546d8d12344150b07d1d21665e88d50448c82a3a5a86d98a2be4348395552438c7493d19e59cb094f2da5ccaf911262434aa9051b64985a88d18a36c8b95a1c632cbf0c317e2aa659920ca1ae408859924d45696526e216478a097224650d05105286868619b68c8dd)
(br 109
(k 3 3 0x22e15e828c3)
(br 186
(k 7 28 0xb31564dc6a8c920a4343e89917720c678dd04da166b8838b362c20e918de1ec2d49312b2469d85a89a9ae898898cf3442dc4950b2ee62c918871ba4ec9bad62324146b9371923746898b16633d4f22e19e24cbf14e1324bc5b8b32464c48c8859d218a8b8bf316354c31530b750c868e915547c56cbf1174c44fd7325e232959671134dc256ad94341422e8291328441486a9a16e8392532c48caa93d23a374e3)
(br 95
(k 3 5 0x5ba5627c678c3)
(br 181
(k 3 6 0x5990b18648c6e907)
(br 198
(k 7 17 0x14121648c619191d24c448d131c649411a658919ae4bc9d8e34dc25e6199219629d070989864749792545c30c8c93123e3a4839171c61869d861a2629e17ccb24a0c332c6b92f27638d3712f2222cca69920c8dd06a9863a4628cb065a1a828679420c3414b90c5324216618a50f62b4918b910e5b8479c63749d)
(k 8 20 0x6589791f414888e90cb41c9d89da1a44c26c959051965053711f2266486790b18645c5691d2221d2558859424ec8691309798632d3711323e6487a26e23ce31ba10e2cc57cc30f635c4992f0de42c30c6b99e23e648268c325244c53863166558658b323c2cc6193e29e718dd27433c4d83f18648cc592911a24a30d0b18a1869d97711316630c919ae29c434688cb1ba27cb709b12647c4f93b17244d430d118637443a2e186374e32d410e658b73364144f837a166fc9d8931130a61bc439561071962b4b51a224c48c6f35c42c1b13b11e7186588596e33c71a9e28218a32d1116e354749191c6618658e32864eca717f1aa444a692f24a5046e91f45d9f)))))))
(br 159
(br 216
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 207
(k 8 19 0x48c9591f1d2222628dd11346483855a2e24c37461a162867189b95b2565f485973232554cb13b1052e46e907286b583d89f16e5f88b91926e374ad93b4c456433cab1432dc6b8aa93732c4c46f1591ae918599321968b86e94f1961ec67ad629c45c5997e21649897a7622647c978cb24a3547498627632ce35d42dc6794f20a38c649251ba246a0891a320fa5050b08396e294559321c62fc65a2e24a44c8c89d96e4bc6b8cb1c61ec749864285f8cf13e1ec4689ba3a21c9a86318a42c5b8aca461966b8859264ec226688d721a4dc42ccb1d2354c313738cc1)
(k 8 26 0x3248c91720a2ac6e849a8248c5985ca4a1a26b86594e1964c88290b2263a4c312538c48c9d93d17a53c5c931256474868c916e37448d050c316e8b8e309b41c48d19058a2635d431131d24947193b26a50c8cada1864448b8e31ba318618cb1c62e4958bd20e27c6e91931431430ccb1d22b50b19c12645ccf1564146e8bf1661729292311f4ec538659ae20e718598e326424a898a0a1648c5e8d71c63a4c33041d2678ab1662be6b86b94148c4c8918de16e8b88595f2aa2e49b91d1ae6585b86b9963d853cb9196b58a71171665f85ba7623248c9315b19648c858e912546432d2f30c41c6e8c338d75))))
(br 109
(k 3 3 0x1861172bd31)
(br 186
(k 8 24 0x20d0b1bf44c689bb2561ba35c438b316e29859b162560d86f0d71ec2d49310b23ab585ba9e2648b8a717e12f4146b931232264888c923a4dccb0ab4ec4bc2e51f05f44c4652329a3545f87b11332c74986186414919c616620a9184d8931d241d0b2622642765a85a9ae898598d753c2dc679a21ba8b83a51d2763756b0932fc5388c8ab1354146491d1974dc50d2f1132fccb0c914742c475130f645ca08be90d47c98885a9a1ae918d51d22624351930c4ac828dd2467183225235c35cab0ab33c508989d22648b8c91a23749b8b314e21a3a46290b30c30cbf08c9924f49895530a27a9493712f44433cd713747416a95a9a2ce4ad0511341c45cbf1666589193b38caf)
(br 87
(k 7 19 0x8584da2646453d413165dcac889a6e47441d051ba19e30c89a4625671844d6d2fa4f46a90d113474918b690d564354b910d53435c91aee0cb4ac4da623747196a24638c898c34ec1869b91723242c3a4ab10b2e4a693d20e35450c9d91943444d1d10b1962acaca0a23241cc917e20e314619c6374c1)
(br 216
(k 1 0 0x0)
(br 207
(k 7 19 0x2166b91d2465dca78e310b50ca98a395f2464dc9294f23242c688a72a689854cc325627d3b13b216475171372264348e8dd23298855937196324828dd0cf16e1ed230cb21c24cbf0cb2162cc559362269d88b9c61722228990b19638c7498642844450d2f32c598b91aa27c498658cf2ac5b8658d729e858598cb49442c9909329c475172762264ec859171963a4c312338cc1)
(k 8 21 0x8890728245c8691920a16e20a658e942c2ccc910d2164dc6a8cb2263a4c310728245c8691920a19e32c74a161666489193b0f62f4538d519644c74986c68479c622233c748d520e20e464b719643442c65a0a18644cc90c325642c9da9e23e71b0e3744946194312645cbf08391935c6291f27623c8693117244c658658c34dc33c8f9073244ec9f1ba0cf44cbf117186718558c31aa3a46285090241c8693111e2e46586588698653d3711326241cc913b27c6e8658c32fc41ce3634670868cb17e2e48ca26474475411c64142cc718679966b8719134ec35c8990b1963a46a8e330c6e8688b717e4146b9411562cc1f486a4a156538919c610e4c8719131a29d88688c9022ac5c8e91aa38cc31bac688e8d71a2374919051aa1bc494ab13e45c5f88b8d132c474990cb29c35c688cb2263a46a98618a2b4e361cc1)))))))))
(br 162
(br 186
(k 7 33 0x978b5992554434648a1aaa654ce8a50ba594b512f47c9a89297a2b49e94d25221695864afa21a8e88691d172344599311d24ec8f96e0e92d49ba821966a86b8cb41c44ca109290d554a09561864acbf11338c44d170c516e1ae618e32d645c5594d1d29188f92f3225049b95520e2fcbc9171555ac32d4318b4ac4acd512b2ac35d2314238d0511736c192434cb2c241c618db0fa504748ad24a8c8dd)
(br 96
(br 110
(k 1 0 0x0)
(br 198
(k 8 21 0x65831a0a2ccbe91316e07b30d230cb11c4350b10d2ac6285b9c618a6d86882928242c8390d0ca36c9b0d52164146d942226434c906197a45c658ab15a4349e8db4644f4be91915a535250499ae3449889b226464505250a545c32c7d1aa3244344748c9022ac748d530c30cdb1c60cf35cbf0a50ca1f46a8ad2e4191130d748c30d0514355445c828be232234688990e43a4558c61174650b0e9276a08529921965f8c50b92463a45f96e15a4743e94236c1f4629c628227a6a94d494310cb2164648b9131921ae9185997e1ae7189b0d716e688db11d21644c749111b6354719860d54dc8c8ad49479)
(k 8 23 0x8c96e35c5991f21a2269b93b1414144695513721a464989552263a4469862165088699229a1328691d0fa2b49297d0a64f4414a11661423895518a6588c93728248c468869362ac8391f1662c4648d54ac554528d536c4ec9188d38c38c6597e2161666b8cf0d72262e47488d16e61861a2e19e958bf1713164dc8c91724a5f42993d1422cc388bf2aa314cb11d38c6d96a18650430c9da6e4a4918651ae08d32c5b8c52046a85b91e1d2254688ad21a2dccf0ad21a5088699238c2464d97e23a1f46286527a5b4568bf0d2354b91e44ec44c8d0cf4145991d1424d46a8959922fca086196e1d29189d93e2d68b8748c625620a24d0d24a2b474a16105434ab0beaaa7188598a29a6d86592528645c9e9071b617e8290d4659f)))
(br 198
(k 7 20 0x33c6b92b15626c7189b996156538a0a4a4ec38c52ad623a8b8678c91c6988659132e4314db0e921a2e45287d0812346a92317a618dd10b0f656c498859362ac7189b996156538a0a4a14e9d85f8a55ac2951709b4c445c868bf2265c8629b629a2828e9190812346a94f19e2fc7192317a618dd06424c6589b156314648bf0ab29c5b8e31414949d8718a55ac4751709b14a3253109b25644cb90c536c4dc8e8e916e464468810ba38c5e98637479)
(k 8 20 0xa516e2e46e90717e2ccbb88724638c38cd71191d238ca79862b6464a18c916212c3d93b44c47c899552563748c8ad17a41cc50ab18638c8f8dd18c46432d0d29a504918c523a27c839131d23750b10d15a6d8618bba8638c5f9232264ec6d91f26c50c9192b1a233c8982f996256718678859962dc559371c6a78718b32fc32c7191f2463786595b1c624a9d94e19650c9290d20e33ca98931722cd6b11d2261963e8bd24a5046e91f45c42c748e319e438db088a2616a928bd1aa3a442d1929a27c5f8e312f36c4eccf30d9f))))
(br 159
(br 109
(k 1 1 0x131)
(br 207
(k 8 20 0x8887b2a645c85a262266b874a462dc719772d621a3747192525e9d8658bf18648c8997226e4bc838e919638c5b8dd47445c8c9371ba54c9da6216a1021dcb91364944c95b12335c44d3b0b91bc8b87d14e2fc42c8e93b19235c45d132aa4649b9961663a48711f086a22898b72324bc928d51d26186a8d718671aea2764ac8991721655444cc92324146e874a821ae91865a4a1ae718918d719638c9293622e2ccbf0e31965382ad3b226494718e930c85)
(k 8 18 0x2ac4d91d2264ac9187d11335c538bf1132be35c8c99622632d3b0a9a264749896d3165ac9b90521a0ee8598620e32ce30b113635c5f8b31921928c8990d7314114630cb2dc1d28b89942c4ec4150d24a464859131d26186e8a738c1c69192b20e4348c95b2a650c4385994f14e45c718c918a26d130e91964644da161962fc8997221a4dc4dd1d11a4bca68bd1d2618ce0c83750b23a232599230ab35c3755926256c4ad3b0fa29c5f88f9232263a49b9860a696a8592f2e62fc9591f23a4648b90732c4146e8c338c20c9189896644c44cd71aa45c42c930dd1bc3e8a717e1724749d95f0cf44c294c934e2769493723235ccb0558a74ecb38bf26e2765b91f13744c918bd24a3a4c30d51ae30ce306575)))
(br 186
(br 109
(k 2 2 0xa9923)
(br 12
(k 7 20 0x2ac7489910d23241d0b24a44c9893b0e90ab35c5996a1722dc55ab61ba3a56b0ab136172599371ba44d4f0b719e688598fa1568b8a717e1ae4343b8b323212f4350b17e2f48e84da261726a89b9d2618b593b23e50ca790b25e2dc8b8ab13b2be53d8f16b22e6a8c1897a8644c9286f156958a794326247c8893727a599961564ac2354120a374e3)
(br 87
(br 48
(k 6 23 0x10529ea191d15654c6284148d30c418bf1ba33c599191ae4d44989b2462863148c93527656c418b30d648c50c93136495130d538c30c71893246374630cf18a3062cccb16e41c8e8e922651c1dcc30e945d0b)
(k 8 30 0x6193132c928a126a50432d3715a464a99071d20e2b08dd1ae18615c6e8c631442cb711e19e2dc9b0b72e430d2317e35426c4795617e718678b72aa3145e9110cb42c8e93b0d618c498d713609350d0509354c44d370bd2cc2ccc917e37435d410e912655855a46276494a98d1166464445132463a4559862464eca39c6128bc82253b30c4d5190711aca09252b648c6b88316638c234ab0e307d444c50cf18a4651709927630c558e32dc30c748e31ba3186591922641c929171d2858418e316629c9b10d1624444d8dd15a6886227630c5991f26e4ac3589b1ae18a35c6e8b92ac42ca693115f43450d2f0c3174be8ad10b20c5c8679ae25e45c9ba7629e30c9e97f2be4d58f0c34748384c9666586e90538cb5))
(k 8 29 0x24c918e918a26c35cb324a2e4ac8d50b350c53cb70b30a644c9189956c2e4748dd5ac35c5b9a215644d3b0fa29c5f88994f1ae59c4bd3b1555348e8558b71ae5989aa6220a8398f32c2949891d1ba8b88287b22e4bc6489ba26554a096b0962ac2250b13648c435191532fcc3113246374828cb1867186b92b18a4c4648a51aa50c4187b3161bc898898e933c9188992621627cb71a21112cc898ab56c26c4ad1d5ac4353b0fa29c5f824d1d2262fc558b923226c628b716635c4ad0b31e494cb11923e2fc4a51324642c5b88745c56c829492b235c68d371134944150b0f654caa94111348cb694d1d21564351930c50c9190538d9f))))
(br 87
(k 8 32 0x1432165f4af91f1262cc618e920a4342cd3712b47441cc917e20a8c88e90726e3248ca2615630d230cb252354a994726a4744993b11d26c43d2b14f2aca68b31921d2a0859a6e23e2cd0517e1569189d88ca1644cb58e930c311ba0d532c8686323a54c4d8b326e4a457d4d1265dc32c3d99e2e454cab17e1569186590d226314748b330c6e96a1962dcad8c32761ac4a8931362cc6b9194c45e4619b61ba2da9e91d20a718204468a1a1a6588314e284234ad1d2374919071ae1968c8631661ac4a44150d42c32c8f09299e4d88596e1025c8d50cb2fc354db0e921a474498d71662c44d8bd22230caa90521626ea08c910d464478b71723546e86597e16e30d230d536c1362163a52921a658d70c324c3586e8811ec5988f17e354354b90c32dc554db67c2510d0ca18c6a8db23223241c8111e1b62c45e9361a25b8dd10d15a3a46e91a1aa5c83213632c6195627a254e30e3314c1)
(br 207
(k 8 24 0x24632cbb8b71863a48c92523e45c4ad4f1c6216a18a195527a4949a85f93656d130838e335c38d131363747b14324644c9a8e32b6988618cf21a2dc6ea760d71866589b1c6324628dd20a56c38c61a46256c78b5aa620a8c85c8c345c4f8618e91c64d4ab12521a3a46e90722623d0b11f1c626ca18a71969d86b8e317e33c6188ea164ec6e8c627630c4650d2da2f48e8dd1c65b90a19e2ac6b8b30cf4948b8990fa29c9d8bf11714a20a9d91d1722cc6b9961ae33ca791721c32c8992521618c5b8b31d2618919c6608134c314e4ecdb)
(br 12
(br 198
(k 8 19 0xcf32c618c51921965b89b20a37430c4da46256434ab1132624ad1913b27c30c6892b2463746311724a30c5c91921a21a4c8e91ba8588292b1ba7188e8659ae44c8c8b71ba16e918918b72264d86597e2323745f89b2e44bc495132462f4749861aa4446e8b31562dce319c30c989b61ba32c9294114f33c3186b88a14a4c88d18a1965f89296e26e9188e91338c2825c91d45c6d88e9112162dcb592f1aa54c918db1c63a4c3052a262cc618b9344c1)
(k 8 23 0x59c958c52222cc91891936414415190d750c4f8618c6166498618e92ac5b86a90711a534569191d24346e92542c29c6b8cb0c653ca0a762c24f4a692523a3a51708f1ba564e314326e54c378c92461d24c48ea5e23c5f8a7a26196d786bb1e5fc4f889a3e1ae2fd2b0659ae30ccf1a329e5aca091713e9d8dd0ab22e264619c63389893b36c2fc748d718a23a719250b91c629c9b13b1c626c598b91ae494cb1b621e41460d132aa4dc539410f62345e95324636c748e330c44c8b8c320e434829a2374c1))
(k 8 22 0x13644c8b8b716648c859191922ac8e8e311d414a08294cb0cb2ac5993120e44c538d11c66b88990524a5849796b1563a48c8b91c6618989b63742b6898b92624648e90713623a8690506f0fa4bd0b13b38c246558b3226344719ae0cf42c7190e36c444648ab232494858b917e38c8996b1d2618dd09422626ccb10e2dca691d28248c6791920a19e2ac5990735c2ac868d51725349296b1d2618dd10523a718db2d41968995b0cb4648286596e196aa8e311326c44cbf28237438d231251aa226868e31ba3d87193b2ac246838dd2329586595f19e30c9793b1193246ea1636c850619025ac2dd3b2561947186b11e42c30c719363546e8619132168686e9561962b49e90d17e35c6e9721866d88b8db2324346ea6225648c8991118a45c718dd474c1))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 75) (hq (76, 0) (by decide)))) (redAt (p := 183) (hq (184, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 75) (hq (76, 0) (by decide)))) (redAt (p := 192) (hq (193, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 75) (hq (76, 0) (by decide)))) (redAt (p := 201) (hq (202, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) (blueAt (p := 192) (hq (193, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 75) (hq (76, 0) (by decide)))) (redAt (p := 219) (hq (220, 0) (by decide)))) (redAt (p := 115) (hq (116, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) (blueAt (p := 192) (hq (193, 1) (by decide)))) (blueAt (p := 201) (hq (202, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 75) (hq (76, 0) (by decide)))) (redAt (p := 219) (hq (220, 0) (by decide)))) (redAt (p := 144) (hq (145, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) (blueAt (p := 192) (hq (193, 1) (by decide)))) (blueAt (p := 201) (hq (202, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1.result
