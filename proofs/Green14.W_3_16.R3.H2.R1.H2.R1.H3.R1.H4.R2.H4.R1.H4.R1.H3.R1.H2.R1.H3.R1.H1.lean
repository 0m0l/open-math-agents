import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H1`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 3 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 183)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 30)) (Nat.shiftLeft 1 39))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 66)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 201)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 66))) :=
⟨(br 69
(br 135
(br 98
(k 6 22 0x1862764c4b717a44c3c8e30908b9474419662265682dd1f2562645691d1963a47191921a44c8d11d2266483a54d2625383a4bd11d444718bf41c4a81b53b20e6d8539ae1c6508e70b71c61725849896630cab)
(k 8 28 0x14a234c317e27c5c8649421626a89915a2ac748569b62628384349491a958dd0cb1b6298b31c62861d29d8e348c35c30d431c632c234e916639d130b91aa9289791e2222f46e92b0cb33c508619072c42866788f2522f42856d186598e31ce2466d8888cf0c348cbf0bb9861b65e8e921a374294cf24a20e588e312315a3a49296639c27c9297e0c346c928bd22223c748ad11132c50d2b1b638c73a42bd9360bba362fc7b1a223c46cad29a48c2848993224a958d51ba36c71a6a19e294558c91ce36d1908d9360da5c888a0e45c828b31ce1d25e8931922365f8c70b34ac4ec2b45c936294649071666584d94323c41cd511b0e90de5caa615a2946595336c324588b91320d2658db10550c3d8b325e474c30e92ac50cdd2dc12a284cf2a6354588b911e27c474c71265342b25c9d215620c4c89330a33cb70d729435c23cb9464918e71863750b))
(br 115
(k 1 0 0x0)
(br 141
(br 150
(k 7 22 0x16e36c978bd1561b65c92310d2fc9a855a26324838dd0dd1d29489da0a16e8e88e8b923e5985c91d42c2f4e30d116e2942fccb19e14a3d8951aa18a4c88996618a5590b1d261833d4f0a544d1910517211a9885ca162ac9e92b21a2b45990710520c9488fa2637441d19099494d7)
(br 210
(k 7 18 0x26e23a648e915a344aa8cb0c524698850a2619e2dd1909b20e5f88ea0a2ac6d86d84da4616e8c8cb1072845e90d1662fc8991d2e418a8888299648c648989c64744c45291d1368986295633c7498618620a8591115a2ac98885a4a0a533d1921a20c899ae2fa414dd)
(br 60
(br 144
(k 8 22 0x598ad16e30c5e8ab24a3249e96d17e1724750d1071c632462a26172534988c953c42c598a529a53c91907262aa89b9ae0c6246858db15638c9aa0a13617e618c910e2e45092322e222a08a52162165045fa0e1566b85fa1a23a1a25b90b415811112764742fd131b62dc9a8ab0e942c8b84499217e8688685c96e2f45891d156828aa23a1d25c8c91862ac5f84f4bf44c44d250db4342fd6d0a135c2cc648e32923145b8cf28248c838d755436c618659ae474558e326a8289ba62cf8468ad21a8c8dd)
(k 8 30 0x2f45288d16d30c9d8c92fa5349e89da0a17a2649291135c2ca9b91944c4944692318a3244f8e947436c8991d1368686b9053745f4889052da4d44146ba7a27a98888a9a3a444c6ba4a1b6444444bf2b433c6d8c922641d0d0928e942c5b8c54744a4dd1411054f48c8ad22620aaa931061a269a888a9a21644c718d749444c6d8d720e868468629922ac74a3a20a6e8022824f462882a3226c465132621d244c71a6a5344645f8e31ae928898e326249474a3a17e44c8e8d7434414dd0959f089a622aca48db22e354508c92fa4ec5689894a2629a9412164a444d191722f47493d0e3172828959111c6ac85c9072261ec988e34944142b51924a4f4d70c514a41c718b113d3245090547435c829ba17e35c8e89b43581))
(br 195
(br 144
(k 8 21 0xc923a30c538b713b2fc988a19354dc504444bf5b43254f1131d242cab11135c44c38d431ae4d4cb8b720e42c98aaa2b22dc5c91d1ae4d485a0a0e34746190d2262765f8c8a622864d53714117eb6885a9e1c62fc4f92f19e4c4cb907216aa8898e92165585093735c2dc9d8b923a2ac6b9352168283218a284568b324a2e4988bf086a869b8afa2622642d350bf5b43254f1350a73245b90b13641c6793127a295551131d242cab0ab17e6b85b87b15624c918e341581071a2648c4f53114f534524c90bf4342b4444bf5b43251d1ae14a41c8690b1b624c918e323a8288b8d71d248c8290b2ac5514f1ae8c8dd)
(k 8 23 0x831564746491f20e53cb69311421c689864aaa2be3a49b11d35c5048397e13630c5fa1a1ae19e98a3223e36c558a199654c2989324638c9a9194141065b8e93742ac3294119247ca189b1424c436d070599566b888ada216aa864a262224d48397e2222fd0d01f48d30c4350b0a624c918e326a828498cf1d26e8898d7465bd11117e494aa9291d21668686d90d2843251d1132ac42cd70d72628c88f8d723a264719194146e92226e4948e92318636c5b830d4d16e2e4869071365f86191d2469a8718d122629a869251d24f5550444bf44c7495615644c858a135c44c33d311ae8c86185b94a42c8391d0a636c559231c6828988d71d26eb02142314a192318636c324b7071a222dc8393717226cbf11322e9a864a1624a44c7495615642c5f9ae2264c467a3207126a42cc316e4a49591912641c299231c6475050b737575))
(br 140
(k 4 8 0x19e2e49892315a42c5b8db)
(br 144
(k 6 17 0x35c35cc516e2944189a94220aaf882a16276434c90a52342fc9b0e348c2ac618e91362dc918e347435c658bf15656d1315f17a44c868b31061866493d20e1c6a685f95a48d5513721a4bc6d92322e988dd)
(k 8 25 0x16616e618c523e23c2f94329e2b4494b92622625f85fa26161324710c31d28589292928244c9893d0b3474d70bf23a35c648b321a41c830b921a1f446942171474868929424d8678e93742ca8890b2822ac7482b4ab35c345070c9554898a694126a41cbf0bf4342945c91d1624ec918e326a8286b905375bd0d1246192528b915a2ac2ac469ae1569889e942554898679ba29a35c6e93d1725f850d0517e868748bf1ba4d8898a14959f08d0b92fc5692523a2cc4188595621650cd70e924a9a87110726c42d4f0bf17226ca112544c444828e33242845f90d1b6628dd24445c5592514232448d0b10b23a8382b4ab35c30d130bd2261eca08890fa48c598cf2ca35c5c93d20e5f8568bf23a8689d8d723a2e43453521641c918e34144746b905375810db19e32c48cc312320e5095516e11f26a9897e2228988e99219e2fd0d14126a2165c9290d74ec299231c647505038d0748c9b0b737575)))))))
(br 144
(br 110
(k 1 0 0x0)
(br 145
(k 7 24 0x89a8a35438d110b32e44ece909911d31559050c9313e4bc68ad63a4558cf16e51c828e3172aa94d03147144c9d9051124bc6887b132136719860ad44c2944da0e9e8898e920a9a874a82113314618509723445992f19e27d0b107226415190c34c42bd17)
(k 8 29 0xd50d70c938c4d4c3444568afa7a1c6a08aaaee18a50864a9a26e868b9252294598cf1351c68e82ccc915697846a5617e4d88f96e14a4ed1713b36c324748d722685844d371b64ac688b718645d310cf17e50c9b913196444718db29a5b4628bd16e838858c925e2268b9311312b49e90d1b68c8858628cb41c618e923e4c48b8a693b36c2c5130db18a4bd190a523c143234989961965b8c3354474e30cb25647c898b3216534719921b65c8859ae0c54448c85ca4a2dc5894d1aa3a4718db2ac4446192920e20e869192565fa5a19619e11caf8592224344191f18e6b86487930c42ca191a11a53827d432fc276618a717a2e4c095929e474378872569b8619b6286718ab10b4d415e838a523a4ec618838d147c958ab2dc4ac9790d46505)))
(br 150
(k 8 37 0x33c464a19052524bc8f94d14a2868893717224caf17e4c4444d723a1ae55874a4623e52488846a1a4c435cbf1922ac8e92330c21a194a094f15e29c5688f24a2948c8cb4449b0e937448c8ca0e19e48c8f93517e2ac618c917a4a4b30618d115a1bc9b9290ea1dc2886d10e1aa6594f4444789917a2e4252588d52e22f49e8871323245ca4611a5286aa0e2846e9171d224a598ab0c31d23445098a0ab56c509591ba48d352921d22e51d0af97e374838cb35c41cada328986893b11a2b44f8c5156324509530ab2cc948a2a324dc474889252a6464628d135c35c59a1a45c35c8898617a30c4d8b120e28468a263750b14311a4d45092b23e26a919071ba45ce313b1372948393111143471923156464db)
(br 162
(br 60
(k 8 27 0x24a899311562e4598b718a17e83856a2e5349a8db0d742c44d1f1252849e8559d217e29a928e94a4294b69131ae4f5190b70bd42c618db29a48c588d11c68288899210b494678c51192cc6196b29a4bc464e911345c524e319235438c74a228e82fcb11b6868749ba14e2c4528b319e2e4494ab16e4bc6d892a162267492b23e1112fd070db2844dd3d0e345c33c36cb926235c9ea320c336c8592925648c71a0a222648748d7186204888cf14a2c4508e30c526a5e89791a27a64a3a2264746ba1a1d26e8560d148c9b90726a4c450855a324446b8cf0c51ae44c838e92222c51d11130c4448997e2222268cada22e9e8888d119641c979712925047488118aaa8858e923a33cbd0d11072fc8c8cf1aa32c8d0cb2462dc558c31a2828899920bf2c50d0e937430c494c526a374e310536d57)
(br 195
(br 36
(k 7 22 0x1ae5048986792344438d890e31c448c9b1962468389196e2d62854310b24a284a4abe22694888a3e22638d170a108d2dc6d91346430c9b91327a47c3eaaa1b6868558cf11138c598b72526484c4c319626c5994125638cbf0c310b33c41c930a636ca689497e2ac918e34143a4dd)
(k 8 24 0x23a21a928e322654c38cc911147c5f889a5617e9489b92b27a4348fa6219628271a2e216142a096d16e36d070e31922e4ac8a127a4c4568b71663446792926a3a5230b719e2cc648d71962568693d17e36d190cf1864d4ac92923224c8590724636c558919c6828749ba2163a423a64a2236c7189ba264a447c9b90d2fc087445131362dc8fa6217e42ca091141c42c7191345c314928a51624c4a689b23e41c568b916e2cc688cf2524d474a46216324598b923a27c678951ae294508889b644c5fa320f64bc9b8db20e33c3550b17e48c558a19c6828749ba0688892f12b43438d172524744d8b71b650c3250b0bd47c2fd07071a224745b93525233c598e948c324658ad1a22e4988cf1ae294508bf22636d191432224748392919e4644986aa1626e6d8ab24638d050e937575))
(k 8 35 0x5f8c515a50c68861aa62e4478a713e17e6b8b31964ec6792f1d24ac2351d0c320c5b93528236c30c8ea1614e24a629411663a45b94929e4ac9e844cb342cab061a2236d1f03890b44d291231c68b85f8db2168688e8e3141444c90cf1ae18a838679422fc2ccc922e2e42b4cb27a2a66d865a1a8c82e52b16e684a685b98623e6d8930db41c19e6ba1638c30c7194d13291a0a1d26e82ad251aa50c9a8e319621aa4864a2236c7489ba260db4dd310c94a44451f1a22262769290d2522dc8f97e21a18a71a2e17e14a858e318a2f46d8b70a247ca0a0e0af16e62883142354648b91111c65f85999e1c661888a3e222948889a24d444c889d2918858559664c44a8a51ae33c5f93d0cf324508839962226d850a1a8c89b94325e504679292564646a8509b62ac2fc930db41c8e8e31551c69184bc4c9ae2dc6aa16828a68e937401)))
(br 210
(k 8 23 0x68a4a2cca990d15a13630c858b323a56d1323e3245b856a5e25e7489b99618a50ce31b611d42c748c921a9586491d22628271a2e25644c658951ae3145e9611c65b4a194d2aa47c42d251b644498a0e23e41c5b8db1113a46788f8af2cc9493514d3447189d9252b44448994d26a5f8ce8c32d6aa8c948c172284528c942c889610b8a3ab2885aaa1929a93d196142838958cf4c43250d4642e49d94308f94a6b8c31b648c35d1d2222ac71a0a1293a4dd)
(br 186
(k 8 24 0x1232ca5345b88d24a4a4559351234442fa8897e22665d551375b448c8ea161b63550d1171c6474c91131d24bc688cb0bf35c839230ab4c4868b946424c8c895a9e17d32c8391d17e56c889ae48c558c31b638d050e9374113494ab1132468e96526223aa692b08d47c23438d4145c495cd098a46c885ba7a5542b4a10a15b4474c914d0c933d0d094a7648c5b8b31964f4a18ad13b434bf1431422fd070e915a0fa8892f26235c8b8cb27a17e8390d4645346795b14d24c6191120e48c5f8ab1b638d050e937401)
(br 204
(br 0
(k 7 19 0x30c254e316e2346d8cf1a232c5349e92f22e7483c84aa822e4bf0db13642d070b34342fc558e921ac8897889a464d55511324a48c64942216444898e314232c869ae14a26c598e917e32c6b90719e435190859ae256658c31c650c888db4143a4dd)
(k 8 24 0x13e6184494a2b45c89517e1922fd130d120a8588995617e9884c8ab24a32c869ae26c494868bf246414a10a51722b4ad9072624f4869134643a4dd1111c641c3e894aca2e49d9132aa2f49e8349d21ae32c888db1c648ca693516e4ed050bd1aa38d2513117e464648d74342cc5c8b718635c989111d28e8749ba038ac93124a5e4e69492c2644aa88ea8214a8c96d0b92b44653d1552263e8595131364645c97e1722948ca0e2226488ca1a23a344558c31b64d471a0a21a1aa929192624d4a10e9375bd12323a2ac629550b9464264264569566b8b691d26c0bc2f84d23a314868ad20c4648fa2615633d4f0b10d74148f10710d2c4568c51725f8478711aa504929231d2264a11111c6474c90e937581))
(k 8 26 0x1d235c2acb322629c56874874956234504d731c2ad4d0d73149e8b90c735435cbd0749565b8898e945c354cb1111563149a8b71664ac8f88d2325f88c8859aa86883931226718db1231292fc5b8cb1d2618918b316e21a658a51c66486b90730630c6d85fa462ac8e8e34143a4dd0cb1112524c4658c91d2166868db226222718ada3e26ca1a6e65468889a2e1ae4943e8b91963a5410c322654c5993d2565548f90d16e2526597e24a474989531b651c8f911282838898a0a3a5949a8d118623a9899110b55464a4611222632cc9142254528b915a27a6b852a0e4351908d14d42c618db0bf48c8e8ab1c6828749ba0089e895a7638c629291663a4559251352842b49b11f2fc6485ba322da2225e93111e2b49e9ae2865948c93d44c19e4c8a114a2f4588c920a3551d1051923148c8db1ae8684a4e937479))))))))))
(br 99
(br 177
(br 54
(br 87
(k 1 0 0x0)
(br 186
(k 8 20 0x3451313228e8593b10d20a4c4cb06591a324858e712c42d230cf49429c6f10b1964c46e8f61964188890523a314ab43c43d171372ce66c8b94f16626cc595b2aa504648e724650c8598638c11e878631866d85044751920a344a493d11d22692888a6224647c97aa6232504989114d442c9e91d29a3a52912b1968689d8d721650cc322e38c53c619b687824d0b226142928858de29ca7859a564ec44c988d523a2dc6e9560b326c630ab20c47d170e91ae48c859862264c48690527a2e4508bf32c3144d9c61562e4db70c37)
(k 8 26 0x94ad64ac4148899654c4353b09b2269189489942c42cbe91d17aa089891316e4746295612b3246e8c513639c8288d0de26488892a1611aa093b1061ae23a8995617244c9888ca166586e2168b8829351125dca698b19e39c8b91d33654c918991662ac6a90b30c7185c898a9e30cdb0c311313630cc122e4bc26d231064c426d5b07380e598ada32314a98918468d53052b0c310535c6e8c522e48c5f95b2569d86b862a2655839c9b2761ae498dd23a30d0b0c117235c8993d21a14a8299638c304a78c336da543cd89bd)))
(br 135
(br 27
(k 7 22 0x474b58989964149295b1662acb38618ab48c50d0d10523a4945f8ab18a37535131464414304cb4ac4ec958c354c4ac5589b2d623ca18cb44c1ae4987397248c9d91d1ba30d0b07496e26c558c31ae44c50c9da6a31485885a323752112b1963a45589b13216632d0d0cb4444452308d1ae48c8598622242d251190b313639d1321635c9888329e4ac6e90521a21a44c6b8b91666586898648aea2568b8e3095a9e30cdb)
(br 186
(k 6 22 0x44c748e720a2ac4c9112461562fd250ab1664186f0b334411a829962864346b98622242c4c892a3a1ac3793b29a2265394f282232958dd20a434444858d71666586b98648895a2e38c262a78c336c07)
(br 210
(k 7 23 0x504354a1216324828dd1ce1963786b91120a4747489f10e5588c8a520a494d111121a464ad8d120a39c830b3136474a98830d621c73a9e24a26a918cb1232343793b2821ae85885a3216632c7d1ad4ac5b4d127a4146e859a1ad886b98615626c85891ab64ec3788994e53c3552b20a20a6584c8cb43442c868d730cc112b45c7188b8b936c07)
(br 60
(k 8 24 0x2cc898d71361ae6195311348c32ca1a561ce628619b60ab44c978d71361ae619312a637444d232b619650d2b0e731430cdb04c718a08cb42c42c40a3224632c4689b15614ab68a1a262869a86b9861ce628658c329a4c45292322637448d35111494ad87398a098619b638c04c91a162168cb6218250c959292be4ec829110d713629ccb12b4d48c84152b50441c658de2324746e94d42c4f4a0a4607d354859110f616e4d8d71664c52514136c7186b9111b638cc3105162494d10cb2264d4a094311942c958658fa1965985c89b1ae928558de1ae2cc4d88310e39d4f10534442c444d130c718619b61964dc9d94128616e6192f2a63749189189b1863d889ab616644c8c89b18a958318d71ba48c61a1638c30cdb04d936644ac6d8c31c68b8444234d130c48d5b0c31ac558c512924a959190ab10626c959311ce48d13088a7611a6a90532c30cdb0db2568b8e309b3621825c93b23a48c6e8c342d81)
(k 8 31 0x30c4684693642c5f88ca5631416e9d906136ad8529961d2314ab0c925639cb30439562fc868b319239c6e89591a2564186f09b166688599431f442ccb11121a35cc366430d171c62626d848c65a262e47399b26a4bcb886f32a54cb59412162646b88ea7627a68864a5641439d0d22e1ae618e31171726d8dd0e921a24a8991d246414949350c9196598898cb1f49588ea162168c848d4d0a12ac59a820de4ac358871cea78678a53448b86b98638c53c619b6cc92203921)))))
(br 210
(k 1 0 0x0)
(br 60
(br 201
(k 6 20 0xa11569b883a824c4869251a245c505191192344654f18627630c8688d17a4750517e27a648dd1ce2262e4528869364646b9311c636c6186588f13e2ac618db1c6828bf13d3246e8e704d21)
(br 192
(k 7 23 0x21644c2551121a464528db18639c2e46da0a35c6e89b9c62222945c8db21a35ccb1132764c48b8a517235c61891a223a430d051ba464738898e92ac42ccb12538c2e4db3042dc4f4991054dc6188d2562f430cab1d250c5391724a3148c89e8bd11a475410b91864742e5371ae314a188d2321128988ca621722648c93117a2946191748c370d515618691836cb9414898d714150c45cc523227a4745e88d15a2cca504c5f8c91ce37521)
(k 8 26 0xcf2464fc8991f27627c61852a0a13e6b88c8be1ae478568e31bc2cc748e320a8e85283a9425c82ac8ca26294598e32622e46d8691860c32e46da0a23a1c65288d1561569789f1a2156349311861a28286d9052e44648291ede85e91935c4ac32c55a0a2848b8db1c644c3a45587b1862cd2367c42c5591313636c598e310b30c47c9789f1d291b0e1b86d88298632c598ab20c5f87199239c6ea8a11d0c52868990b17a2e441d4123e4ec888d718645c8691905094a47442cd7414474719311ae18a50d1322e47c868db2164642e48e8c310b35c71a0a18a2848f91913e2b4559061b8bf10d324738dd485b108e8ab14a21a4d91926235c718db1861b630c7185ca3a35d0517e324738dd48413)))
(br 87
(br 115
(k 1 0 0x0)
(br 144
(k 8 24 0x838468a121648c749320deaa87d0c3196688508ad10b3446196e29e6289180d20ca1882a3223e8b8bf1191532fca710d232928628cb1ae4645993d11a3a471a8222653c45d410a5464284a721a34448cbf18611a42c57c9324638c61a0aba89b92310530c5594f18a46447d1717e136464a70bf232928838e924646471a8211a142a08ab2164d441852a32142868bd29a2fc41c558db18638d0503445c8c8db21648c558bd29a4345f88f94f1ae30c71a0a2464145595f2168eaea12342caf8ad2da11a198830ba2aca68bd21a4645f8858c31c62ac6da0a26a4646d8ab4f5b10db13b5045fa86e1867852a0a4dc9593116630c414e31b605344c8c9071329188fabe162465430e32fc0c68586894a33c4651329a2fc988b310538c618689111aa5352322e11e224db03442c5b8710fa53c4692310b3443449b18a50c41868a3221a9286d94e45c2cc6588311a3a4619171c6a087197e24b0e17e648dd)
(k 7 22 0x23a2164d462a46156b68a0aaa45c2940d4a14642ad4d0e92f44dd0d17e1560c6658c319e36c71a0a1422fd43055a0a2849b88ca26434598bf0bf38c8b8db18622642c8b89918691aea1566e8b69191b644cd684d27a2b42e4568b348c45d4d17a4345f88585299636d051ba0c64649d8931d238c5f91f1062cc6885f91944c464a722e434618b58c316615689a461566d8559ba06b0e1562ccc9)))
(br 144
(k 1 0 0x0)
(br 204
(k 1 0 0x0)
(br 192
(k 5 15 0x26e44c8c8bd12b4144dcc30d52fc284e31b626ea18598b717e38cc90c327644d230bf314738dd)
(br 96
(k 6 17 0x2b430d0526e284598c917e3747389d9061aa42c5ba5617e374ab09b8ab414cb12538c464db0dc514559551064dc20d3b3624c48686f1b62e46b8bf1ba39cc5)
(br 195
(k 6 20 0x42c5b88d0e226c5f54118a142b693d2861b62351913d232aa88f9071d2a68bd21a2fc2dc4c88f232445050e33246e8e7)
(k 8 27 0x2ac3a48ea3230c8287108d2f4414415194f44ec9b11d504284c52861aa5f84448d08d2b45fada23a23e8288d286a6861a1a1c6648dd1ce12344c8c94117235c618bf049a0e2648888f4142fc8ca6229e30c4c917282444c91ba39c4449b9192161c6828db18623e2cc5f91348c30d0d10b20a4649588318644c33c61a6e36c2fc5991348c130b320e38c4c91722250c859921566e8e770c48c8c9172da106a08712863148595511a444a68bd21a2fc2fc5c88f1a28289183ea3242c3284d2da0ca9e9550ba5044691129a2f4868bf0b914234447a0a17ea18285191291f4a68bd282234868bf0ab1b638c47a0a20a48c558e9475bd08d1b65045e9051865545f85f9c61d244c61a4620a8585fa8617e48cc56ac131410a146424d052be20c8b90d11136c598bf0bf38c42c689862fa4f44c8d522e534618e948c370bf324738dd51575)))))))))))
(br 159
(br 54
(k 1 0 0x0)
(br 96
(k 5 16 0x648bf13632c718ab20e4148c8db0a5186858f23383c9ba39d7b)
(br 225
(k 7 22 0xbf28247c9b89b1664ac868c90b741c6e88fa0a166a184d9c60a1504cb0b324632d1912315544c869052323745ca161962e46190b19244c42c6ba322324dc59a6220e2dc6a9112a62349d8ab1d28e85f8e318a918dd2446d82639d93)
(br 115
(k 1 0 0x0)
(br 51
(br 144
(k 6 20 0xc315648c719311ae4dc8994317e17e628508a510e6485f9361051f456a320ab4742a8c31c632c6294302b44c14289aaa16e41cc912326c4d5191374c41f4bf0a10b74145f9721861568890511e6bb26008dd)
(k 8 25 0x4d8b917a294469051b630c4acab0ab4642fc479ae17e868c91ba13744c868d723a38c35cab0e341483867a3226c4c4db11318641d0b1ba12af61962e4618db1c620a6b9132862fc2dc679431b61f5190e33242fc74919256434598cb16e41c828e31b619630c8ea16c08558cb1c642c6d8c61562fc718db3142ac5f93613136c618c51a23a46b8829c62cc9590b0db216838a18a12322fd130cb19e30d0d10717e64af623a6e9750d7226414618c917e2325c9431c617e38d230b936c4645f9362325048593b20a30c918e31b62e46b85f92350c2fc5093617e628719073249105395647c4789f0be5546b8a12464ec6188e8d74142b444d3b21a4746f0e33245f882923196166648bf1b63e8919051b65c88e8a51562e49d8d720a38c6d8829861c636c9b11123a4ec74a46de8508db232988562626eb260085c9051ae30c4d8e31b62324dc4d8c344c4348e8c342c284a091d11a2fd31192375b1))
(k 8 26 0x5ec6d92921a44c9590b17b2624a4888c91c627c6d8bf4dc192bd90b2268b8bd88d19642cb690d27a4749790724a2dd1912f20e38c8888f1aa828bd91d1c645c528b90833a46d8b3186918859ba2264948e8b714245c7194320e4348c8db0ab42c2ac718d11b68289a91926e30c598db4c438c8e9412766482cc749112322466d88c9562824d48ca3a1925e8918bf3142ad0b0e920e42c8d0c3162868558db20e38d05326bd88e92527624a8991713146438d6b18635c2e4868db4142fc9b8c33444645f93753c41c71992ba82846d9190e92ac9d8bf0e335c61841ca51ae828748db53426e56a6217e284829720b936c618e91ae2fc958e31372328988c96620a47461a16c08c9113196869935ec79092038978ad374013561c62e4898c311a434474618d14145f8d70bf26c35d190db4c4648dd4841b82b))))))
(br 189
(br 135
(br 21
(k 8 22 0x42c9192b26244c9d9172d626c44c6890d30c2cc4950b1ce48c6a8e91134c48291122e222264689863685992323e4ac61a821ae3a49d95624a35c9891321a658475131134344d91122e3a45592520a4643552b19631621c558cb27630c6ea16608e314f36c46435d0b22620a959172d626c2dc6a87b14e618598e712542ca68d51d2414889170d52222ccc31b41265c8d71366586192b22654ca18e72465346a9070c341453ce922232cc10d72763a4ab07d12326e858e911332c32cd10f6156b588ca5626c3a4bd0c920a4744d94e226618dd0cb18639c56a1a25644c42d1924a39c9193120a3a48887495620a6598214e4ac65a2e2a8e312336da508e9d2494839431434348284d8c34444ec89a6a19631865a322224ec3dad62465588998a1669586b95324637461a161434348e8b30f6314749111564642cd2b1961561ae478cb2a648c61a16608e313136d81)
(br 109
(k 3 4 0xa797229a98917)
(br 113
(k 1 0 0x0)
(br 3
(k 6 12 0x14f11116e48cc3156314ad92b2321434c4528d720e2cccb12520e3a46a8a70e924c658c344c5648e8479ae4eca99231863750b)
(br 192
(k 7 15 0xc321635cb588ca2625442d5b0b33149588993614a42c7491920a658928599963a4618c52ac30c30d3b1963a430d0d13b3142cd2b12b46430cb592b13632d1313b1ae54c619292463750b0944ec234e91863748692b0cb46424c9589b1968982ccd72a630c949231ba8586b8dd2223448f9074145513b08d3a4618d71ba1868290d0cb4ac4ad19094ad64ac4d8cb44c5348e9531864a4918dd42c19)
(br 210
(k 8 21 0x8582580232c3b8bf14e17212c4390b24c32c5b887256b589f24626e4ac9d913106234990e726c1965289f10e2dc6e9231bc32c4d8b31ec4ac42cd7276558444cb27650424d0b2461ba4c89f1411ec16e658de196b58899362a6464749564884889b14a4449b93527a39c829a21260cb4ec8323a57ca395311e48c43a2e20a4348889113e2aca690b132354c313b0cb3a4618d70c34146e8a4a1a16662882a562568c85989b18639c8e8c51968988e85e92630c9194d1ba858321ae1ae859130b34ac18c6f0b95ac4d89790b2463448889916e6189d8e921a464cb12b18642d1710b41454c4153b23a33c918c32ac55)
(k 7 20 0x30d111963a482861a1a4d462886a562568c89589b196354628e744c4ac9d8cb29a54c619231ba85844d2b15648c6889b20a444a088c9251a2859170a51aa414858b332c44ca1923132354c367c32c7491d1ae4346e8e71924d43590b17e19242c73966216888739362f48289593b23a5588990d30c91)))))))
(br 162
(br 115
(k 1 0 0x0)
(br 110
(k 2 3 0x2dc3c92f)
(br 60
(k 8 24 0x1268993719629c4186295636c7193b1722fc42c8c9ae1b64d88998610e2f44a92f1321c4859351aa444a690711a8283a8d50fa2b44d8e32845e42e49ea0a344aa94f17e1722b51905f91948d2508d17a4646291d1d2a088e86a8fa2b4a10c433d0d0e332435c888db1c62345f9130bf53c2fca7111344475170a52168c8c30e311135c8e9074142c50d11112520ca090b11a29c4acab0bf53c444d122e14a42d191861321748e8bd4142fc6da1ade85089e9ae4644d91317e55454d5f11348c41452a9a11aa089790718a2dc749174742c50d0e920a2fc839132f5810bf20a4646d8e92e42fcc911d0a144c889552da2465693d17a2343e8a717e17e8385fa9e2226888ea2e22e36c85a321b62fc8c97230c29c498c31c63546794d1b68285f8db4342fcc973c07)
(k 8 24 0x48c929130fa2228e94125e47c9a90b0e92ac38d1727a20e42c898bf27a8c8c88ab2f442c558e341424d0d1b6159252928bf1d223415a92a221565394f0ab4646d8cf0831564c8529a217e235410b3156a68a78ab2f48688998617e38c6d9071a282b9e21648c7187d20e47c20d13123284284d114e53c8b90d0cf15642c6da3219638cbf0ab30c30c6d90b1c62f45fa0a1622845f9052e46705093646448cab0ab2dc2ad0b0e25b4a087191a14a18a918ba1d2a689197a43441c918e319e36d050cb1565f8858bf196246558a722e33c74867a3243450cdb1a230c41ca68e319e36d0573c22e558e9142464718cf0e341c464a70a519e1ed2921a2866d8d118618641ca68e319e36d050ac2fc2ad1915341444c55a4630c48ce321a36d570bf21a5995e1112fcc9))))
(br 115
(k 1 0 0x0)
(br 60
(k 8 22 0xab20a32c7190d1ae28448cb92862fc898918e23142e46b913464434c90749861566b8710ad4c45c8919422468994314f26244c8ea323142e4bf005bd10519642c8c8c515a2cc6d8618599ae5591311e0e94748687d2842e4bf11323a284558d717e2e4628718bf18a3a5410b922635d190d71863884a27a434c960436c9b062111474988a51ae2162ad411a217ea7889a2e17e5c855a5215633d1918617a1f4718cf1aa5348e90741426c6da1a23a284444d729e44c2ad1911d33c32c8d0cb4ec44cc31190992dca690d19e4446a9074145048c91e1aa5f89b9052b248caa91f2622fc8691908f0652645b8d51d28e88ca2619ea783e92320a4344d935285996f4ed82950513130c5589b1422fc8c88c8ad27a30cd713d44c19e4c88f18a2dc748d54743a4828bf20e44cbd0db16286b0214a434c901c44cdd)
(br 210
(k 8 21 0x27644c648c320a32c2e44d905284414bf11117e464d71312462fc929c636c4949d95620a1aa5288f16e2cc6288917a20a5f84693217e41cc915a17e5c8658e91c64c44d8db28442c6593b2adbd12323a4642ccc911a42c61885a0a2264ece309da0a658264a524a2dc4d94223a4348c97211a42c618e908335c48d4117e186898c50bf26c3248289b4642fc8c996488ad92336c1b435d0b2463a4678c52ac071821963245f8db1c61868988988997e2ac718c948c45c53d1314e5045c8d12624946ba3215632c718c31b68295e1112ac8b9231b638caa90722625642d1911330c8687190732423e419192e44447197e09332c688c31c636d0519c2acdd)
(br 192
(k 8 21 0x8f98328648c749071312cc2cd0d131554618829c62765f88ca2613b38c619432329b8db0c31b64d85f9052e444c5f9073244ac5050b22623a9b96d17e344618898b31c69285597a2b24c4ce91d48c2ad4d0db17e868858e31862ac6da0a2262fcc92bc48c618ab0e34145f88294e262aa88f8bf53c4c5190bf20a5c85091944c5f48293229a23e38d0519e8b8838e332448c749250a1464648bf13138c2fcd718618638d051b61ae4ac918e92ac2dc6d93617e414b919c28448d132322ac9d8b91ae30ca786589318638d050d51565f8618bf324af0ab1ae4645f90519238d4100444cdd)
(k 7 24 0x3446588d2462cc7494318a2fc4d91f14224683882a1a20aaa94f1921ae8c8918e914a30c8294147424c8591913630d130bf20a5c88988894a35c618618e34146d8528979ae558bf0c31b64d89d86b0ad42c498e306f2be3d841cc912c6584f97e1864d8db10b1963a4ab2442045f85ba0a5c8ce15627a9b89ea3211a5088595a534aa885ada43432c718c31b68286a8ab2fc26c5f91944c41cc92bc44cdd)))))))
(br 237
(br 135
(k 8 25 0x48c194c1a766189909668ca098b2b62cc5591909b1669292b09911e30d0b1132762ac4d8b753c4ad1710532c24cb583d9861d25588e96619644cc50cb2dc44c65a321964d889a561ae2ac6e8cb18623d0b19c24c474b31962ac32c9b2561968685b9350d726c5590b30c2f4738ab49435c44d3b16630cb59532461665b8739360e730c65a861362cd2b12518a3446593b18648c6ea163388e9131aa41c918e909b2868688599624642c65b46196a7865a2e2162cd2b123216828678a11ce9288c90b2463145b9563688592310b494a08d122e53c2f87d1720ec3585c8b34ac4d8869131a261885850a4a464bc90523a5c43d88ea4644442d412622169d85b8991a2618738d553c4ad170991aa2dcab1b44c46b91321a26ccb043a2613b50c9191330c8b94108e2ac2acc531656c494b323226c4352b05f1ae30d0b10532cc16ad991c62466d921)
(k 7 24 0x688e923e2b4868db1c632ca189da9e1c4285311132ac628989ae2fc4449b1131ae24c5b89b4644145f9192e453c4651319645c8690b1b638c5c8c31ae18638c6d8cb41438c50cd52fc4dc718b71564644ad052be42c6d883a461566188ca4a2464145591950448c55a2e90842cb3324af10d37429459889a464a46890717247c4d8cb22e4345f88e9ba30c30c85a0a166648558cb1264348e89b1ae4c45ca3220a2fc919c62a66da8ad58e7))
(br 201
(br 186
(k 1 0 0x0)
(br 21
(br 210
(br 144
(k 7 19 0x4d4a09231a256c26ca722e24649855ad6166af8c528612625e44cb31ba45d0b10711a26d4f0b71aa3a4c311d11342c6b93b1261ae9594f1361d29194d0d516e3a4589861364ac829722269889289b0d7504a7a0e3745511338c2949d8529562dc9894f23e23c6a8bf32c2acdb)
(k 8 27 0x5591314e2646894326a2268c9251ae4ac6a93121a39c8291111920a4449b91d24a2ad0b08d26a48c5b8b315642cc312b45c414cb05589b44c6b92b0ab23a48cac93b1ba3450b06f1ae26ccb0cb16642c4a96b1a24947389f20a3e88290d1aa444c30cb15621c918c345c6711318639c8b92329a2767490510532c494748f628648c828c9444494918c516e5582989317a534558dd2464ec61a161964d447d23226226628629661928c8658c350c26c59a561ae2ac6594d276374918c342c67085a323a48990522232c5589b0b343417242d3b15626cc30d517a35c588e7196929820c85c8889ae2fc8394d23e44c6a82e996196568448cf25e27ce910b1aa2e467a4a26e464918d11362cc5b88d19e35474852a0e1f435cc31191a28286197214a5048c91f26a4c44d9422266488297e3683e8d74344bc4152b2764dca188ca2630c6488897e1a22b462a4626a48c8c8bf494af1ba39d5707b38c284db))
(k 8 22 0x2dc5085ca0a324718c31b612542c899562265f86d9361564ec858d11b64ad230452461422ad0b1232fcb995f11d276a695517353c3a48f90e246898918e20cf464b30bd20a30c7188f4dc2ccc92bc44cdd1ceab8898c31ae31486855a3216e648bf262186414b913639c6e8a192b23a232858990dd21c50d132d61ce4d92310b19626cd11052562cd4f0bd0f629c899860e94ec558d728656c8c8c512542c2cd2b0b714a354cb1550f13b22648c748e7192375170cb38c4c4db4846086d))
(br 144
(br 42
(k 7 25 0x2cc8593b09b41c448cf1261ec32c4d8179666b874a9a39c6e895a621d29186b8b313e48c528d11626186793b186554919071ae1424d9172161d23154117e20e64865a6239c32c55a0a3741f49ea32008659c61ce6d8619051b63747386f1125c85585cab253c419371b638c9a89e9862fc2b49b14217a3e885a0a2769188d1174c44f46290b2da2fd1319239c4f4294ad46444c739311ae8684c88d18a38c4d90b29a4446aa3a37479)
(k 8 20 0x858cb2861ce5996b1564c48e8830cb1d23545394344c42d530d148c26c8587b14e44cc314f45c718528cb18635c838c50e726c2564189b56c598e314f2b64ec659a30cb45c9585598a1bc538c344c32c5289324630d530e32464ad430d72864ec899231a245c6496b1863744fa16e18989b618615a6b90d222216a691917214a8b86b89341c30ccf2622769186b9c62626d85f53527a3245394316626c8b91918a42c5fa26166314528b916e38d1d1ce375a50e9196294838b316e4745f8a197216e628d71c616e4d8989b639c6e8828c915a8c835cb322648c4983f0de30c4f8dd42c01))
(br 216
(k 7 20 0x29c44ca5172196838475132cc2b48911d20a464679591f42f53d0e74c43a52311330c42d4d1ba22632c56a1a2162ac439231868b855862a464dc598cf20e24641ca6a0a24a50867a1a186988bf19239c6e8838930ab20e44ca51134c44d8cf0e930c29cc91ce1552448ea4618611d33d0b1564bc5f8e72cc42c748c515a224ad8c924a5e89da9a0aa6e8589130cf2cc73a1ad2aae196718829231ce2acdb)
(br 228
(k 6 13 0xa532c4ecc323250c4d8b3105156958918c354c354738cf1d229c61a261ae54c4994d1ba48c61a1638c4c4db)
(br 109
(k 3 5 0x618b90b741473919)
(br 113
(k 1 1 0xbf)
(br 135
(k 7 17 0x32c9a855a4650c5984d8b31ae958a18c318c48c61aa61d232c4d8e714e30d1306b96632c628d11ba48c61a161252868591f1964c424d3b07b18c354830cb1d250c4d8e714e89885ad6216a9874a4621a44c689862622946792318637517155a5)
(br 210
(k 8 22 0x4447488b99647ca189b20e374868739661865b46e9191ce8989292f0b32b494855a2227c688b90fa45c618b71aa32d0b13711a4647494322648c8889197a2b4a69350871662e441cb14944453121a2fc648e71ba2a8658b31d247ca18832224c42351318632444cbf0e91562fd230b943442c9b1ba39c1d250461923474aa8ad2da5349a8c917e19233d0d1ba1ba32c5c8c34142cc588d519e2e5251cede8264a11063542e86795a5343e8bd11a30c648bf09327633d050c31562fd230c94346e8e7154671232324f47488d2aa2f4a693521a1866488c97e20e2ad050ab1962cd251ba39c91)
(k 7 17 0x17e4744dcc922e554a0849a4630c284e90a52623145f90d17235d190ab186828dd1ce1ae276828558b711e2fc67a32324a08829861a2918929192e43246aa1a2266e8e70cb17e156828a11d220a2ac5f8cf4642650d107324474a693d11aa08dd1ce488618e919647c39d1328626c32d0711d2cc6e865a1a1324445692513e2dc8b8c31aa32d0b1e5bd))))))))))
(br 96
(k 8 22 0x18636c558b31d238c4d5130d7226628918e91ba38d1d2161ae4c519094a1a3a48291114a27638c74a3a22632c958db1ba98894894a624147111316638cd70ab1963a4718db1431663447194130c1911d10521a618ab1963a4718db154858bc8d72628cb4a22623a7492b21a444628db1c650c858898d72628caea0b31963a4558db1c6252898718d11b632cbc94118c23d171292623890b0d72628c8898ab1963a46d8e328642c2946b89b465750ddb10c513630c888db1c64aca188e8db4342dd1725218636c599131c69a90b11d2628cb0223a35c898cf494294619171964148689b1b63745f972878e7)
(br 210
(br 135
(k 8 20 0x5386ba164ac4f885926172a0885a765ac32c918e92ac39c9b10716632d4f10d226344c310b22621a44cc32323444d92b1961964ec7489b186a08898d717a33c598bf1232ac4d8e74942ac65a9e1b86594f45c41c434c31665cc4d8cb1350c950c6289b1ce30d130b715626c52a321669586b8dd19630c47a16c08858e91ba2fc898d71a253c2dc6b1722266189b0b34ac42c6a8b732c294678dd24630d1715426c498831664ac9193b20a4444950b10753c8b86a8b7166618898991aa2dcab0ada26226b58a0a164ec1eca70d54ac869052224c4354888b330c1ec4c8b72ac2cd4f22e1b89891332c6d1c617230cdb)
(k 8 23 0xcb15648c418d129e464a088f0be1f44d88297e0fa648888e916e26c859862e441c718cf23a3a46d89b2842ac9191916617c4189b17e3242fc7d1a250426c43a621d22dca189b216618b90a51ae38c9889b1b650b7a286166858c31b632c4353b0c34c444cab0e32166b8829721426285c97e17e4d8a093d0fa35c4da323385f90723e4dc5089b16632c7485c8ad27a29ca7a321c6af858a1a36c6191709318648c71a0a10b41cc92bc30cac8cb1563444d5132aa49447461a8214aa188994326aa78508d54c43888297231441cd70b92fc2fc9b0811922b51910b19648c8c8b31b638c5c8c31ae12630c918e341444c718b31965f85999257a422266e8e7))
(br 54
(k 6 17 0x4c4928b3216166a087393653c8b85b8991a26186a89916e5585b8d716626c739052221ba8585b9111a26184da9e45c3544c8b72ad750b9226658e30c336c37)
(br 51
(br 109
(k 2 3 0x464878e7)
(br 113
(k 2 2 0x5089b)
(k 8 24 0x1ba558b318632c74861a0a1722fc6ea7627656c65a1a10b414918c917a2e46e8ea2324d52510b19630c5c8619a23748f8b313b3a4a186b8cb1868689a90b495750b32dc42c435190934146e8bf4accc82cc7d23221c2e5051863245f86b92f17e30cab1ba9085e8ab1ba628618dd26c7386590b23a132498ab2822569d8538ab5ac344bb8d746439c9b10d226344c30b315632d4f06b19626c498990f64d4559bf24623aa08658de2269d89d8ab196a7855ad61964650b131226344c30a719642ca084990e4ec4c8ab1412765285cad61ce4d8989131a2618558cb53c3706b0f6226618b31962dc2cd230cb1d230c3d9561ce8c8c50b34ac3748ca162aa422164945c92b19629c6b9130cb0fa5048d0ab5ac14a599a221632c711252ee35d190e726c434898d130c2ac65a9eba86594f45c2cc6196b13632c529070c63743d8b70b348c32c7495620e32cc50cb192295190b34ac35c6e8cb18623d0b6050f)))
(k 8 25 0x494509312564f44d51320e222a186b8b342c235551575b4514ad0ad17242c528a127a36d1910726ea689197a01c9429ba1a11a38c6590728626c8c97e20e29c5f94f2764dc8686b19e32c298db23e48c618e34142ac4d52316638c5087d14e344af8e90ad23a29ca793d4643550d1b630c20e858cb1b630c71a0acc8859231424648e8cf0a12cc464e912338c464a70cf344868db186196534838e319e36d0560426a4bca115648c1ecc512357c8f85fa1a2dc3450b0a54646d8c3083a1630c6d8cb1c682a4215644c5386f0be23d1710716642c559921566e8e7))))))))))
(br 159
(br 54
(k 8 27 0x2261ba7185f15f1f4528aa936226cd886a56464828498cb42c23c8c8c920a05845ce31ba44c4399b0cc42c588a722627c5590625628e38d1320a33c8e8dd1bc9b867a460cb4348f8e314a414488a71a22ac9198621a464659251422c45e8dd2e44dc50d051c63748c9ae20a38c659072fc738918bf14a4c46b9432b632c948c31ce5987393136d7503489b2b21f4528c50c342c44c6a93b32c5b94f26238c495410e34746e86ba3213642c8c94323a5c81ae5aa26324958911663a48f93b28226e35c98a0e2842cc64a3a38c434bf14145c30ca490723a8289591720a30c85a4623a38cdd0bf16e4c465a32ba8e758c244989b6d892d)
(br 186
(br 21
(k 1 0 0x0)
(br 201
(k 6 17 0x2328b9071aa156828c31d21d24651129a1ae4bc30d051424650d0cf1d28e8dd1312867182acbf1ba38d230b936c474599372622e4538bf1ae2263a4528931725b4a994316e45c9198622242c7492532c4ace31b65a8e7)
(k 8 24 0x9893b22e38c89864917226af8d723225e959051ba20c2dc8c8c922633c528dd42c534898ad27a4748b8e91c61ae828719ba5588292b2321369d9130ab57ccd8830b7122859370cc19e498b91362165591d27620c198e309d9064745c90519257cb704693d26e6590e27c6f10b48c414858d7262444a9941156474749171c648cc311324641cb30cb20a38c8c9072fc4c49d91322e3248c8d720a2fc4dc8591730c5f49ea4637430d1d04c96e7185050b26e30c748b722e41c8c8619ae2525f861a0a27a5f5230bd38c6e8718cf475c3088a261968690b23232430ce922e29435c55a0a38c6e85c907475bd1112162168993b28245c8391914335c345051132fc2f4e323a23a6e8748dd48d8111d20e5988591d21a2cc4c9231a23a46e86ba0a2863446b8e930c2dce30a1246465250c31c68b922008e70b922245cdb)))
(br 27
(br 72
(k 5 16 0x44c8591719e4f461862a3a2cc5f8e915523286835cc34146e8649c62626d8e7)
(br 51
(k 7 19 0x1d2276898b914a2be6b8dd0ab38c30c7483ea262e4988a51ae3752118a18642c264e91a24ac2dd2522e53c30d6b0b738d2d0c31722946b94332c4345593620e2944d8c3504314858cb0d626d370b31366d8678d70fa26c6da323c8e7)
(br 21
(br 115
(k 1 0 0x0)
(br 60
(br 213
(k 8 20 0x246414ab1c61f45985b97e41c4150b0651051f4830d5284314c905f91a27a5ba3216633c6184d9d232471a3a10b1b62cd192b457c64a1a14e6e88b88898638c6b90711129498850d1144c26e8391720a3551d12320a2950b0498fa4f48f9352c226c6da322261f44c48d23a2cc4f4a520a36c7188292330c6485a132246928e922e294618e32525e8859191b64d49d852936568678bf27657d0d0a7375810e922250c958db2d6256718718b922692892a461c62e4438a545c35c4449b3442466d9172b24c4af93520a38d4114122e3750b11126223e749051c661a5a09b4b49891d10b2cc648a51ae4146d8bf0b713671852a461964bc888d51d2344c30a118a45c92a822824149188924a17c9b89b17e5c882a3237521)
(k 8 18 0x9191711d3245090721a2fc8291911919e3a4af89f1868588293516e718db1112322b4868db27a988539ba21644c9b9431d2324868bf20e28442d050933744745e8dd17e50ce311736c26c898c31d24346b85b90b4ac3a48c8a117e6589291d1ba50c5f9c622e6db7aa2856c65a264ac828d718a2945048293741c224c91134344ecdb0cb1d257c4f8c342c4d51913723a465310c92be5048b90b232186828bf09b23a718a69b60cf44c5f8c327691b0237521))
(k 1 0 0x0)))
(br 109
(k 3 6 0x918e723250488917)
(br 115
(k 1 0 0x0)
(br 144
(k 6 17 0x9d8568ab33c48c5996e2fc648c320a20a718a50ab18a6b88ba3226e988dd0b90d52162fd1319e26e6193127a25e86864a321866b8a190b4142cc83a3a20a718dd2d5b1)
(br 162
(k 7 20 0x20e2ac8585596e3545c8e920a29c5f835d111aa2e4748b330c444869372324a45f99623a2dce310715642c2acb71aa2e47490514e2fc4bc7490b30c444869192524dc5f99613671b862b2434588d12c24d4598e92522946b8929232824ec8e8d714a4c51108896e8c8559ba2fc30d050c538dab09193642c444c317a3548b8a51d238c186889ae21a4a4b914122e30c678e347438c889371964645fa0e3744ec55a0a609c9)
(k 8 25 0x1113a48396d26a50c3a51325629444cdd14e24a4acd70b543444cc91232fc2d53b12b4648285c91d1d237486a16088a265a93119e2646b8a114a3249d8bf32c3a4a189ba1a57c3a50b1a24c49191730c4948991d20a4d4a18dd38c1ba474b535e5acaf91f22e19e9186ba6a3141367496e226cd855a762465f895a324142d45593b1ba4348c91342c2d4748ab14e2cc6b92f30c2ac44c618b9252464b50ab32444d3713228442ca51ae4ec5f99624a44c8e90526a50c6e9c60f86590b0b544c2dcb924626e6191d1133a42dd070c335c6e885a0a2265f89291d38c48c6496660801))))))))
(br 189
(br 96
(k 7 22 0x30c718bf1562cc838e92524143a489a1617a33c9a95a1865250d07d14221cc910537442c898b323a2e44d8d74647382d467a261c6918bf25e2ac958b32163a49e89b95543432c5f8e94a45549ba0e2168283e8a510e648539ba10b2946b87d17226d191cec08db)
(br 90
(k 8 31 0x10510d4a48e9712824c4928e915927654c4f861a2e41c9792315633c5b93521620e8e8a544430c4d9c61860a5445131563746b8ad25e5348388596616e3552511324a7486189b38dbd04d8c31ae7145b8bd2822ad112524746e92f29a41c44ce91171aa928989c6252494b31545349290d20e2fcaa86590b28248c5e8e944430c6ba6e2168283e89b20e226619c6c08658c310e27c41cb315635c35d2b04c986374c50cb1865b86191d20e718b9061a263a47192b17a41c6e93620e474528e92822b4918d11ba8584d4918cf14e5b51325647c8e84da0e226628b71234ec8b874a822ac8288290738c44caf9231a24150b1bac0a42222324a495b27a4a4b594d2864dc8e8ab24a48c5992f17a4ac6e9070cb42c2dce910b1963250d172414196868d72862f4a09231564bc7489f16e6184d91320e226619c6a2832ccf2da4bc5685f18a29c8391720a3243e89f17e4945c89b464738db)
(br 216
(k 6 19 0x24a4747190522e41c4750b11d2224ac8596e4a46e8e90c917e374c50d717e86874859a264dc468d720a374354e311117a5f94d0bf19644c598bd494415070c31ba6489b90543479086a5644c64865a168c83c9b6c08e7)
(br 115
(k 1 0 0x0)
(br 60
(k 7 27 0x1aa4dc9289918a3246e8ab256524828e3166474a692f10b41c948b09113a433c6ba1a1232263a464a2242c6e90511d38c35c5f8a741c3752913131433c6ba1adea5a72444c8e9251132cc688e91722ac958a51ae38c38d050bf4c44145fa0e26e4150d0e3375810c311345c979231564a4719052563a438cdd0a716e35d1f12f41c494b30cb43433c23ccb1563a461a16a28558ad20a8c85c89b18a33cdb)
(k 8 23 0xcb1c63a4838919364ac5988b9b63143a50b0bf24a8987199219e474568db4642c48c8a117e868749ba19633c858b31324bc688d710b2dc8e8c31d238c6d87490b4a42fd071191b642c61a0a17e30d0d0e33741f1171c6474749250a523a2f51118a1d2858444bf44c2dc9195a15a444b693d20e3148e92546423a8c8e329a4bcc912f19635d0d0e3375c30cf26e186828db25e2ac8e95f14d2bebc871a2e23e918dd0dd18633c64932172375411a22462fc71935156928648bf21a35c5c8db1ba628678ad21636d1911323a38c688db2163a42e48e8db464464d708ea32222a0a621922fc68a0e27630c8e90b4a430c528d720e42d050c30c33550d0e93741f60430c284e91563448290b1ba41c4748596622e44c8590714e2cc5c91f142324cb14316e7188ea520c32cc468d717e868528bf1568c88c93b36d2d))))))
(br 60
(k 8 24 0x5f8b719e2266193114a18a6b8dd07d1ae30ce360433c688cb28241c828e32621865f8a19ae20a5c88b98a14e6ea8a2262fc598c31564d85c8cf1ae1f44da322262fc5396b1ae38c4da6e1362ccdb6ac7385670c4648e8659d22f4444d116e35c979231722cc958dd23e41435d071112625f86592b13e2e4828d525e8688b8d549450c959c639c39cdb088a263a48e90717e4a4828dd21a49430ce30cb2be6b89d92b2e450c5b8dd26a3449b0c31963a4868bf31433d190b936c7388c8b321630c829070a52321f49899619e27c6aa1a2227485e8d549445c9a8b738c444464cb1aa534978dd20e2cc474e90cb1d22e44da822264ecbf0cf13e3550d1171aa928a192b38dbd1b639d930ad2d)
(k 8 34 0xb71662fc4acd71924dca78cb0d75542e49d8bf26eac9230d74642faac9952da29c8b92315a2e45293d23a35c8ca264c46e8918dd20a41ce31b616e1566590b25e41c478d50de2cc9b92917e48c2cce91111923550d1724144448689f2922cc444e916e24c9792330c26c6e9c620e4745f8cf25e29cb58d725647c948b720a2cca99231c622656c9792b246a18678b714e38d170e91ba38c8ea6a166166658c342c314b90cb1928c8aa142464628e91622f4464d725648c5c8c90ab29a3145b89b2564dc8f97e23e828dd1252cc2fc6ba0e07b30c5990b2328685b9c6488a09b6968e704d933b6514c08c1))))))
(br 87
(br 177
(k 8 31 0x414659853162fca095b2d625e9b92b12b4648e8619565344653112626c738dd12548c4acb30b30cf4ac434cb41c11a628c345c4dc9493523a3248c92317e45c6e8e744c50450850a0a1568c8b6906534464ad0c54744651310543418c62992056a565b89912a2c43189f31e5c49a8b948c315171863a473a1622657c4dd111ba414e311122e2b4a78e71c630cdb056d432ce4dc4352b32c748d712626c4dcab17e186a093123a4648b8e724637432cb312b24618a6594f41c32c4d8c520e56c9593123a2fc8c92322e37473a260c656c9a9412fa4bcbb9470a54eca6850482a8a8394f17a4745689f0cf3441984d8a51252acd71d224a53c4c8d113651cad9351ae898ada322565548c92f28e50c5e8872e6264a68a506627cb70b50ab35caf90d2263247492618a2e48ca461926191742c2262dcab0b541c829891ba7185c92322e29c8c8e736d21)
(br 189
(br 115
(k 1 0 0x0)
(br 144
(k 8 28 0x3a4978ca23c409111722266b8bf13e24a5884d49335448c8d18a166648b72823748c8ab0b30cf3a44994d0d741c2ccc911348d0b0d71364646e94d14e23c928d50b32fd0d1194142dd170c5132354234e92622dc559861863a4a78afa264949e9470cf4445f9372322768b9730630b2528dcaa61922162c9661666289da9a2264d8216a28bf27a8995326e46497a0e21a44d430cf2a630d0513b0a545c83a3e2329899616a504918bf04e2cc4f92d2562ac6e90538c28450d1f24645cdb)
(br 150
(k 8 30 0x23a464868631133749b8ab25e47c6b855a164943752314e12326c9590d1ba5348f9192fc19e2845c88f28e48c5f9364dd070d716e5346891f20e2fc8cace15a41c6a8ee1d24f8858992862a68992324a142748bf2cc2465b8e945c8289890d26a45c859492824a4678a523a534538b31aa25e748c916e414559862262169593727a5244dd2917235ca792f27610d2848d18a252415431612866180d56b29e4ec688b210656864a3e2865b8869aa534355250b322ea0852a6226c534e908c9372ce314688b7282534a38de2264dca78b722e6188f2be2ac5055311720c4d8899171dcbb95b25e106a190517e1aa83a226586589ba2241ce312f23e48cdb)
(br 162
(k 8 26 0xab24633c618b327a1568e9171312846489b8bf4342845fa0e3a421a568c51722fc5289e9922ad1909b99630c33cd720e828568e93744ac558a120a374e309ba8630cdb0c92f24745092510b5044ace30a0a1655892a2e2826d85f8e311130c4c8d122e9181f4cf1425b4658ad11a45c1aca511e3145c8679922ac9e90d17e29c928db46418665885b425349191f20e36c71a0a1d238cdd07c38c8991d2fa1929491f11357ca0925050a4a444ab1a224a8b8558559c65346890b23e2cd230e317e8381f4cf1a215a508a724a2ac6491727a434918bf1b68c88693727a4d49491d23247c838539b624c918c31c6828718e9375c309b0cf2cc5b8b90993a433d0d1aa3246e88897e2268b9051111d26185b90b28614c42c959061dc434c322e2cc43492ae6256415410c91aa2c89b1d215a43492a326589b90720a27c599c636cb5)
(k 8 24 0x65885a3244c6b8bf2762768288ca4a5645548ca62216465410bf26e50482a861662dd231131d2618899ba20e11a50888956374e312336c41c868bf28236c42cab10d45c4749288d1c636c558c948c284b292326a216a091719244c5f8a724a8c8958b915636c718c341444c719ba0f86b92b2c22c48f8d522e50c4989b16e48c748dd0b344c2c4bf20a2be26e859192263a44a48fa0a20a44d4332c474c3125226718db2d40cf2cd4f1ae68c9d8858b324c4354310b41c4ed531362527486ba2230c6d8e31171b68f86d8ac9c69188c92b1c648c6da6217e48c9b88d2624f48b8869925b43251944c2c4559131252dc618d520e15674a3a22638cdd69457cbc885a4a4d4434b30b34744d8c31d238c344748ad97e26c71a2236c4acc18c32a64f4988e32ac50465a2e0ab2fc6d8e323a918858cb14227c838a527a48c9888f0d72ac5c9131922fc92a3227646435d2b2a648c8e9071c6828718e937581)))))
(br 237
(k 8 24 0x1d24445f8918d14149e89a94220e648a1a2623a35c988cf4642fcad0d519e2c50d10b24629e659732262fd3716b22e344dd0b711f30c8e8cf0cf4dc41cd711326c6e82fc9343430d05059a9e45c619132624bccb0c511a18ce32d44acdb0d719619633cc917e36c718c311348c3248c93d276475410b71864645f9a21aa2dc53cdb196186a18858cb41d050ab232246649051b68b88f8e926241c6594f23a2566b8599af33630c74907246858a190b1ae48cc4917232314648bf1868986290538c6d96a375211ce1431ae1d24952b15342c23cb30d50c92cd370932568688897e2262ad2311f45c42d050e922626a8b889a162ac5b98622e53c5990d2ee47ca695b10b35c5c885a0e4142ccc31174ec50d3132c1ba284b738c48cdb4b4739b12eac981f)
(br 213
(br 115
(k 1 0 0x0)
(br 144
(k 8 27 0xc953ca192f23a42c988899865048f8e910b192838718bf29c2e49b9a21562fd2512357c3145fa1a1866d89e8c915a43519065a1638c6d87192330c648a197e2ac33d1941432c6783b95644c64a2e0a132c2f4ab17e38c9290710b25e47cac8c31c64445f8ab50430d231233446d88693d4642ac8c8c945c32ca78ab18636c71a0ad284352b0762945c93122e4ec3585b8c630cb58bf0f624c559231072cc4d91d12b35c35c8c8cb28626c5f93b2565cc62a2629a2cc1bc5599e474649190ea11e5b9050b324c33d2314f30c9da1618a414e31b65a8dd)
(br 162
(k 7 28 0x1564c4569292564f430d2321a2cc2aca126a26e48d1d12341c748658b90fa28420cad2620fa918bf21a8c8a98c328648c8f9074143a4dd1350bf444828dd38c19e5992316e41c44cd114229c628839aa204478b917e1d29d89da1a166ad8749563249b8559ba28644cd711326c30d051252824648390d092b46888a190b41444d1732c3146e95f20a2cce32d430cdb)
(k 8 21 0x5f9111564f4468c913616e8e8c31133a42fc8ca1a15630d051133744449a8b738c4647491124630c4dc8c8bd44c47489a1a0c62e42cd4f2264348e8b72461ec498c342c44cdd12516e18ce32d43a4888bf1231a28293d1423242fd1315a15a4746b93119e8c86b8cf162868838cb21a414af92f24647c9a89b4dc45c689ba22630c748b91132ac33d3710735c3250d11126c6e861a0a27a1928691f16e4bc618e924a504a699616e18ce32d57512336c46492859a1a3a4888bf29a56c8b8db18624a718b912b41c36d1f0db48c32c7190d1b64653106296d5549e91723232486a260b742c618b31d28e8898e3375a5))))
(k 8 25 0x649962fc54cab0ab48c498899862cc6e8e91052263743b9c627a44c8591d1724c5190b916616e42ccb13624c5f8c31d21ae47c83a0a24a564a79772b64c46186ba76a085f8c348c6e88988d0c67196a094a56679112263749889f1628684dc42cd72cc558c92622fc918d511f2dc47d170bf37442d050c517e3a4829862324343e8cf15a56c5054d1295c48f889a0e4c4cb111226374e369448cdb0b5a264ec4f95325e47c498d71134ac54d0b0e92cc354324b34dc20c6a92b434444bf1131132ad2311f45c29455a0a0f63443151711342c558b730c4449b888a6256c868d5282534749250a541430c2f8530d621c3b94311720caf93733c44d07099192294b332c4d4ad92b38c48cdb4b473975)))))
(br 27
(br 141
(br 96
(br 192
(k 7 27 0x2d66b8d11112fca992b10e41c868b31962e46a8e305e895444c30c3286174a992b24624c568b30c334471a6a2ac4749a9252222fc5c87d27a50c86a2623a38c898c33246e8e70b71968286194336c2dc4195f45c2dc598e31962e46b90d1b639cc50bd23a3a4688cb2222924dcab20e4146490d1ba39d0b12510d26c33ca509f35c5c8e716636d19)
(k 8 29 0xa09370e72be555310d120a434b2ada524388838e31ae8e8a0b4611d234270e31561ae8e9231ce3b88691d2cc444468e91721dc59b122da4352f0b52869e888a521ae33d250dd192958226618ab23e28456a1e2fc748e71c641488a6a131444598ab1c65b89e9b61a238c6595f45c45c47d111c632c6b90d1ce36cc511322219e6b8b91ce36d1911d186444568d125223a2e46b8cb494474348d129e2e492961434a98e71ba23a7486ba3225e8ba1611d21a4d8e925262465833cb52564f45c92550c33cbf0cf2847184c4a0937474b30e335432d2f11123a5589499219e838a1a463747386b90d41430c8892515a226599051a2294558bf10e374748e71c69a8648b91ae39d190e31ce6289aa2e24a33c498ab1a22cc658949d241c6490522223a2e4599252c2868dd0b346432d171ce8584c8c336c42c688631192cc619051192ac30cdb17a1566e8e32dda5))
(br 90
(k 8 35 0x6589a95313e1568c87115342c8285592a2a69d8692be284868d133c5f9430be19e4986790e1ae4c49b0892e42e54d09b41c8b8224cf18a8e88c92517a4ac8391d2dc26233c9313657c4c87b2762625b8afa3e41c8e94a16e224499ba23a4649d93717242c6e8bf48c23a8795f11d1bc234cf10e24c4c49f20a1965f8ada3e35444465a9a063254678ab13224ca185f13ebb86a97208935ca50992dc8b8e9246618e71130fa41c829c62262f4688a524642c318e31963246189b05e29c12a6b93e3141294d43499e50c8592318a26c584c31d2344658a51c68785293123c474b90c32fc50d0d23e598db)
(br 72
(br 150
(k 7 29 0x222474868e756c6d8cf11d30c25655b1219e4985b8cf306b888fa5e186528988d114c449071ba17e5985b9891b6918989c61664ec6e8d120e4c456d1127a89844cd11b63487490d24a284284db17e3747398a1962b4b692a1866249292920a26cd70e319636c828b90c335c59871a464a4689251ba39d43105222222898b32463a48b8dd4d44c4948d71724bc6d8e724a8c8b093b20a444a990d16645c9491923a3750b)
(br 186
(k 8 23 0x22e156a08bf21a5f46489b8cb132898a7aaa21a858988c946441c859ae17e6888ea0a1a22ac718c91d220a869172466185688297e112558a11665c84754f186136a08ab14157c505951535ac324b7132344928649352768b9072160de2ac6488d1d24ec8ba4615a41c8592319236c86a3221a344558db1c68283e2522cca18a10c94d42354114a2e45591d0bf22e324b714126c85871871a3a4ec8ba462226b8a09291ae42c5c8db14a4f5190b91ae2ac6d88f1c682b0e37473833d1d1aa434828829ae444748e71c632c30c889530832cc558cb2dc48c619b61864ac9aa2e173444419231d22626d90d20e324898e73146e89a92f2223247393d1b68c88c85999e30c5e91d1d248ca68dd42d0f)
(br 204
(k 8 22 0x1252262268c8c923a3a4284e321a2626d8559191426b8688d741426e828e323a3a44150d22e6185684754120a558bf1425c83a5231071a25b93d19212a6294326a2b45f8618bf43421a989421426b89b8bf44c4dd6d067a262cc53d3119236c868b94642fc6b8d120e38c8ca0a0f87190d1b635c559291d22829291d11326caa90712542c41c748db25e32471a4621645c5f5115b44a4888d721636c5c93d46429c3d86b1262ac7188f23282b0e17e6e8e70c31294d48684ca0a444748e71c6286658db0b31ce444828db1564ac9a96e15b2dc5592b26a8b84488e9662fc659131d236c738d73145045b4d71d2858899311ce3246d907172435190a73750f)
(k 8 28 0x2ac4a5190bf554af88d27626a508d114a48c2fc869862468e8918512644344c8a132438c688994144348c8c914a234558db11d4144750729c4ac91a2e17e2f4949052e4494475792da5f4979292d61869a9890c957c3797311a42c918991552ac5b54f1a245c4346d9071ae38d0509e8b9262a78d124a36c86a320f856856a6a4348e85391a1f42fcc515f5ac37889a4a26c5b85fa0e53c35d0b0e90ca4c8d122e1b63a4718c948c434294db21647471a0a2521ae8890b1724146d90d4658710716d46492865a2e38c4445c97a2643151d5042fcdd1ce2164742ad111d235c4c9050f641c918e719e26a50c9886a942534aa8659ae2e48c90d25639d2513d20a688e30b936c32c7192b45c4c4ac90d2924f48290b13d4d438d1d1112f42e5291326188389298a4448c8b90cb3549d9051861923d86293238d410a73750f))))
(k 8 33 0x26e504b10d12925049e95f1126191d1424bc918e924a25a2fc5692f434475070a7414528d50ad2f46e85f8d716248c599252ac434c90c938c0ad3451123a23a748c92824ac92869246414718a51ba9a8618d72e4738508ab16d2b4648b9166658469b61724c441ca511a2b44d8bf17a192598e31411328e898a4a374b705999e2fc4c4b720a494918e71b68c85b89f11e53c4193b23a2e4918dd1ce1dcafa2e1ae19e8c92520e23c418871723545e8c923a23a26cb71071664988ea4645c7486b8cb30c738dd42c2dc4d8a0986344509170c33a4718cb11d18635c8f8e31ba9089297e464868e708d36cc5))))
(br 90
(br 109
(k 1 0 0x0)
(br 177
(br 135
(k 6 23 0x19e2ac464558d709323c8989b32c13695a761ae5386b90609c44cbf10e2565985fa4614a5b8598bf1ae4445baa61d24f91d1ce11f4ec8689f16648c4355330c8b8e3)
(br 144
(k 8 26 0x858ad9ae284689071d23745986ba2629c5f83a4c32262fc3b93621626d2b08f1562563788327647c33d1326e2fc988b332c3744d9c614a434558889364c4838b323a45c4d46b94318a32d1309b38c4942acd716e30c4fa163743a48b8bf15a4344da32d588890b2563a48c8b920e4c48b91d17e2cc56c234cf2624748b8bf44c33c9d8c326245c8ea463743744d9c6c08ac90b11335c599230d74ec48d310ab3144689b22e11e5b86794d2822949193127a45cc31134746e84d8dd18671b3239c246888d720e2cc6e91d23207b50d0d0dd1362cd2b22e17e33c8e8c511135c6e91922e39d130dd13671827d552865cc4195f23241c498872ee51ca693b28217a4d8a517248c8e8b71863750b6c441495861a1a314989191ce48c6e91d20e1ce474b322e17e26a678d71ba4644d9171ce8985b9c622656c838b9136294bb92316e30c8e8dd42d75)
(k 8 27 0x246888ab1d241c989192564948289597e39c4448693115a44c839961ce3248696624a26ce309b10d32c6794916230cb88ad1ba39d0b0cf0932943e93b23e3742f87b10629c2c4858dd17a41ca188335c4f88997e48c5b88893614e8e91713721648c4ed531d26188e90d232324b311d26a26ce30cb1664bc3b8dd28247482855a4627c8b8618e94ec1ac9193b54c1d26190d19e45c7b08d1964bc628b71369583e8c31367188986592630c748b11ba85b561962ac33d130be29c8f86591335c9b92313e20c5b889936216354b90cb2325f84da3a45c4ec8f92322e3a4c311d232434b312526a26ce3724738560c3444898d11d24746e8a71192fc738869072262dc4d91118a6588e8c319239cb30b738c4148c94d21a2f4a48c31d25c45691d1ba39d0b5d42e42e48f226156678e921a1ba8e88f93e20c434a722e35c43450ccb21654c74986226464bf11d21a598e713538cc1)))
(br 115
(k 1 0 0x0)
(br 135
(k 6 19 0x6a90b30c4f8cf1231864346e8f61ae35867ad6156478a70c32dc1566b8a716e318859131dc5f86b89f1a23a46ea7645c2cc2cd0b4ac2e46b88ba9e18a9891316e658e3)
(k 8 25 0x26e1ae44d251253448283da3e196838b09662224f4b08ad4646e84f9361662dc8c9d2226374e310b16626d0d0e90bf44c598cb0cb4144449b1ba13632d070b34343d8898b738c35c8e9592ee48c5b93b22637461a1611314ab08d116e4a44d93123a48d2b6644a48986ba3a2cc4c43e8b9464618599d226c1d2618cf17e8885b9c617235c6e89b43575055a223545f87b1662c4a693d1922f442ca523a2dc4d8e91ba0a532c6b8ab4142ac748dd4ec26c65a1a1234ec899311d26186190529a374648b338d450d11ae4946a9111132fc5b8889862564d8619d21862cd0d0c34145dc628b91861d2a687d23223250ca516e26c50d3117e6589293513671a5a10732c6186199e57c414ab22e38c3a4658c32dc26cd711d21a5981566b8871363449d923192899051ba9a889892a2241c5690d17235c6e98a2262ac599772462945b8b398627c748dd42c42c678bf2462dc748ad46521)))))
(br 21
(br 60
(br 177
(br 210
(k 1 0 0x0)
(br 144
(k 7 23 0x2764c4748db09b186235230bd4dc284710e94748b895a1a2fc7184da263245849d855a5e38c569251966285c94d23a828949ae21e4bc958b3252166649051c61865f8db18aa18e71ba21e47c8991d24a3a4888e720a38c6ea6a11a2b486a3214a24c6b87d35a4344f91d1ba30d0b)
(k 8 23 0xb30ab48ca19712ce2229a850ccb5b432d0521a4644152b0b317e26c678cb1ce898a79b645c7185588f16e48c9a93b1ba4744389f186858c284f98632c50d670ee2d6a9865ada4349a9190d72529585f8d713623a678d119639d1314f1866d9171c61722326b8bd1ba4744389f18685b3223a4bc958c50cf44c35d0b20e45c3e8679423249e8ad17e2be8689ba8615632c6d8e323a8285588d15a35c598db27a4345fa322163a4dd13b22648c6188292320e2950b11921695861a2e1d2598bf0bf434434c910b3742f44d93d1ba718718c336dc91230a54145c87d1921a29e86da0e0fa294a10c518633c74a3a2fc36c5285d11a475190598bf2dc6288d2f42946d8bf1365686d9132764650d0cb156294678c924630d0b10b1d26eb5639d45)))
(br 144
(k 7 25 0x56d1310e1f43d8b923a434528dd1ae222b68c4a564142b4598872a65cc418bf32c44cab16d45c2fce31ce2be6d86d92331230c7483a4b91868e8e31ba5b8598b71862f4718a51ce37464a6a13221c4d8c311e32c8994324a2b47398a0fa2b4a09351ce8c8294ab0be1ec3189f1061723a46490713e4348c96b1a2599231ba30d0b)
(br 135
(k 7 21 0x12315650c2cce924a1dc8c8cb21a59c8b94f0659ae9586293523226c678c31ce898b6905252534be92f26a2f49191d10e5dc7493b1ba30d0b0b929e264db08893118a619252da4d48c8cb0ee434b391729e2864652b0dd2da434949191a239d130b319e3a47386b99637461a1615a434db664276619192ce32c8b94f25620e354354cf1d230c65a2616e39c658dd186858a79b6968e3)
(k 8 25 0xdb1374eca790713635c859131314a4568dd1d22da44c989230ea2049aa3221630c3a51114233c948b11114c46a8dd47432c898db1ba4650d13116e2fc7189b49432c42cb315648c438c313644c748568d12328886a9422325f88e8b71ae4d49889b49442ca18c523226d0d07d38c48cdb0933759904aa221968f8db18a2cc7186da5618638c5ca6229a94894a7a3a442c89a4a2264d8888810d52e45890607d354a10c53244f4b68d707d2943284689a2ac62a3216e38c9b8b31d227c828d70ab1d28c8618e933d1d0bf11114a2349a89b464ad11719236d0d10b1c66ea8a11932c44cab16e26c44cc30c320e8e9230d73146e86189f2fc474b30b70b335c6a93113692889889a2e2cc8c9072561f4e906ea262cc4da1a14a374374c912a4dc598bd38c294619b6968e7))))
(br 135
(br 213
(k 8 21 0x918cb1d2186869191564948b94f1054ac35ca789918639c658d144c4746b8cf11d3a49d8dd1ce30d0b0b31866d81ac62a2626c44c4d8cb2cea184c4a49869d87493e1ae3a47b22e1664652b0ab1ce32c748dd186858618cb2263150d0b329e264db6642dc434c319e1724d8a1ace232858b3a4a53c478a191335c35c770b32fc8b8838b34ac7386b8c326244ccb0b329e264db60450c739352463145f8772b62cc5591924a32c8b94f12920a9587490d24a39c62a2624a4648e94d1d248c738dd186858619b6ba8e3)
(k 7 21 0x186434898e717e2cc55873a32166a785ea824ac4348c8c532c3548e8cb16e2cd250c336c8b8e30b71ce35c61a160bf414355131d246459cab09b4349191d16e156a988593e192598e70cb27642ca998645c718a78c336da512523a25e658e920a464738a19864442e47391d1ae27c61a1613e2fca18cb23e4ad3b22e38c30cdb5d4126a98ab13e30c868678ee59c9585597e18656c9596639c314859672564145999645c7186191736d81))
(k 1 0 0x0)))
(br 144
(k 7 20 0x7d29a41c4d8c51c64acb68a69b629a8888fa2e42c1b6a69111a223c6a8e92344f5191ae19e32c628b727a284a68db1aa2e48b93114a2fcad10b16e4ec9a8a518638cbd089a86314859311ce4650d0679d230c7190d1ce8e8dd)
(br 162
(k 8 25 0x11d222324628e921a24a8591f1b645c42c558db1964346b8bf4642fc718d711e44468a0a24a534988d514247c888bf1863a48ba462823a4dd1ce1b642c8691122e2324448f9171c634505129232898838e31d28e88e9131c62c4c90b317e30c7491748c504dd1cee187490523e26e88907262354678a122e2fc465130bf4342325b8e9474284e30bd2cc47cc309f0b72ac6186899e2fd231112320fa8991d22e648898e93747388c9b6608838c921a4dc8f8bf26a3a48885c8bf0c3315231b61962e44f8a127a324598db21a35c5fa3217241c6b8e30fa44468a0a1d26e8e707c42c6192518a2b48e8a11d220e718b32262fc4150d10536c1b6509232262fc8303b956294919130be27c868b317e36d1914927a648e70e937479)
(k 8 24 0x8e9564d4b39532321674749b14a2b6859431191ba41d2b0ab4ec869310418b34948c93120e6b83c97e11d2cc6b88d1d21368695b2863143251944c7385c8771ae444869190d70ec9886a88699e5354312923e4c5670d72cc8999622213e689a31961ec6b8ab0d11aea996716642cc3055a568b8e314f05b9223149aa8245cb593725e17c26c7719e23c718b313730c8c9b6252252749191ce41433c65a4a21a619110a0a4a474a69231d2374738c342c35c5f95321650c8f8a0a562ad3b22e38c4c421cc336c39c9586a99635c4f8889861862ac95a76186434598ab2463186a9231dc4ac9daa61922fc868d719639d131232b64ac529b62568b8e314d14335c9d8e71ba30d0b24575))))))
(br 141
(br 90
(br 42
(k 8 31 0x6191309b294ac82702773430cb713727a65ca1ab610e234738a61ce688988e24d44c4689135b41c441d711a2df868a1620a5c92f156226434d716d2928e8bc93117e3251913b1434c4898bd19221c434c31724bc6a9471ba3a4a6898a3aca84c91123a5346d8dd31432c718bf1861664391919e2dc444bd119162408679a21863ba9e17e2dc738cf12621a5994d20e37441d23111344718db5ac39c5c9131ae464b0a4a2a642c598931b630c719291d2375410d115644c5b8b117e354648a524641c8c93d17a3745c8e904999e868558cf16e3445fa0a39c414e31b62460f6a693d252504719351623a4c369424a4c8a514241c8f9231622348289f1a23545389b17a1f4418c516e3a46e8b909b106354bf13b17244c4d8b724a4c4cb1ce20a718db15f25e43c5b8e702d2fc5e92319e1bc5589f26a504718e916261a4219630c6e8e72462e517)
(br 207
(br 210
(br 0
(k 7 20 0x18653430c52a7629a988beb2a186a7882ab60fa5c8989355c439c61a1a20a30c6dada24a3a4bd0e719e1745c92a1d25585c95a2162ac4d95524a434569112626b83a9051728c8988ad27a43473a261ae2cc678b71c64a4738b94744c4dd)
(k 8 28 0x2f46a8e919645c8894d26241c5f8598c321a41ccd9731962aca190b33c42cc910748c6e841c67893156bd8cb0e927c3b9530ab29c8e91757c30c8890d23a35c9898a15a435190a515630d051311ba474418c32dc7386189b38c6d835ccf1862948f8d11562b4898d517245c3d88ea0e2225f9231ba3a44345ca320f623a598d517e32c8b8c54c44649891d1723a4418dd0f627c918bf1869486590b1862acb709309333c3d8bf18648c83a0a39c26c619c636c1f0870a55345b89903a0d4435250591f45351f0c31ce4d88ea6a5845548690b16e36d110d72f430ce910524a4745e9351d22e873a7a2da16e8e9311b639cc517211e2dc678991ae26c35c7b10639c9186796625e718ab17a3183e9310a72348e8b920e36c7111321a8c89a8d522239cad11d37431))
(k 8 25 0x1052be4348e8271b635c5586b92920a38c56a6a16638d2f10d2624f57109b23a8886e8ab18638c6d96e17232c6792a1364ec9890725e36c6b8b91ce374c5092a1a504bb92320e474948dd1d24450b13115a1f49e90d464234444c30c326c9a8ab1ba2cc748558b3474738619c636c374558c31c636cb70d721a14a9d95324630c7490723a3750b17219e27c5b8db22243464a3216645c509131a2444988dd1b639cc56644348884a95630c918659064a411e2acd717247d0509315630c8714e1c44f8bf0cb1864d8e910b49432c6b8b946448c418dd23a54c6196e39c35c8e9311192945c8d12cc32c61a2e136718db4b444c4449b113464a78b314f24a5650b16d1c4a690724619633c91a7621a8e8598ab3146e8679191aa988748b6a264c48e91a24a464859111ba5b865a2e39c26c899c636d21))
(br 222
(br 150
(k 7 19 0x2261066189f1564d4748e31b62625989d93521c928528559ae8c83e8d7186ac89aa3a13732c35cb31863750b1192e42ac618b326239c6d8dd31430c718db2164948c96e26216632d1316e494718e910b4644450d23e39c9b)
(k 8 22 0x5044686da624449192917a4d432c38a7a11a568dd0c353435d250a54644d4598e347426e658b31861f4748d11ba858739722c2344508db17239c6e98a18642c6d8e31ba464b714d16647c9b90721659c5592313e4642c50d1192265f92b1ba39c9b0d709930c5584f8e91b638c558bd23445c9a90e286a7873a261b630d3d08d2b46e86e8b34745c87491d20e2b4868dd1ce4d88291d11d38c739551ba494b7064a2241c6d9172aa3747398a0de5045892f2ee4d4949111d23750b09b14a20a5c9131928cb320e2162468559ae39ca08dd10d4f435d2514a1ce374869361ce5c89a8dd1368e84d91d0fa8886191d136344718dd24a5b883898a6e36c8b8b91ba39cc506b9662946792320e3a46ea16282174949112622b46490d46575))
(br 150
(br 219
(k 6 22 0xbf11135c6e8e719e2225b94f2825b4558e924a19630d051c62cc6d86da0e1d230c71a2e1ce5c86b8899864c4738b31b63748398a19e4a4978db4642cc6e91d1ce30d0b)
(k 8 27 0x33c30c8e91a35c559251ce2cc7186891d1ba3a4a690724a32c718e726c33c9896d4643745591d2a630c7196e36c30c718e927a4945ca2e13130c8e8c91663745c8e71b641cc51591ae4948394114a4a48c8dd42c1a26b8e717e234498b717732c3885850d30c748558cb1669887397238c42c2f4619ae2dc658e317e39c9b0cf1ae27ca392f2be2dc839314642266194d1ba4c4739073146db562a64342c5491a2204535112ca1364d5591d222694894b22284292a1ac221a47488ad62c2c486e895142a0886a9e2829284d91115630c7196e36c30c718e927a495170e72e44c49290d1ce36c8398a2223245b8db1728c8b693b30654c918c31ba85b3208d232679071922fc444cb2462f46a8e90c3414928e71c60c63748e8ab18638cb70c31c63a45c88f10e4949ea2e1665649891921a494838e731435c6194126a5dc889292324ec6ea1636d93))
(k 8 21 0x22647486868a0a23a57d2525e1d29e8719131ba9a89a905286948db13545c4d48e8cb44432c8f8d11c63749296e14d444869071b62e4738dd314294599251ce33c919071ba3a50b07d2624f46490d46453421a98a224a473861a0a2866b8bd14d5046e8868db4f438c5049b474475171411ae475250931292cc224c313e45c648d51d238d3511f1a2374718db2dc39cb905f941444928ad21a45c5c9071ba35c6d8e73142a66b93b14a30c949111d23750b10515a444868c946599)))))
(br 60
(br 192
(k 7 22 0x1a21f4618e90d11747389192b1c641c74aaa2aaac81f5111ce8984684aa9a2692916d46482850a4a16e314b91232262cc4d8c31d226473a7a2224649e92535c2cc35d131362e46d8e72b41326b8c313e2dc719352f42e46a8c922639d0d10f19e314224e919241c509230a138c8289e96e29473a3a1363a4dd)
(br 207
(k 8 21 0x11d19e2ac3451917e29a475111d223224c6ea0a17e2165989b43432d171ce136718989b62b644ca48bd23a1bc2f8892aa27c948b324633c718e929a618598c32462e49289b18a0fa509551112fc64888a3218615630d0524a6b86493d15a8986b8bf226868748c924638c8287196e8e8829ba39da5059a3a2fc55855a2226c949251d219682867a322764746e96e1968b8e71c636c2649a8b11361ec888d513e2dc718e930d2d083a1612a468ad156294294a70e31b65b8678e717a2dc718dd18c30d4114f45c32c688e74c44c46e8892e42ccd71052828c88890b1ba4c4a78e313d30c4194920e264739362621626b8b922e39d250c323a35c719191b62fc738dd31521)
(br 204
(k 7 28 0xc31c639c6788115636c30c4d966324658d517a2242e8ad0b315630c6909b11a2386a8bd1f42fca108d186528468619c639c4d8d519636c558c615f4743897217e4c4618e31364746e96e17e2b44c8711aa1345588d25423430d4324a6b841d1d21a36c5f8dd1ce6285290d1ce33c9195320e3a46ea160d133c33d1317248c4f8b71ce36d19)
(k 8 21 0x8e9111a24148390b1ba2fc44d1921a172928e714338c1628993125653c5c8dd21a41c718e726c44c4d973252276a190d18a464929ae1866d8738cf0b30a52ac7185329c4c8475131d22f4829861c626d411431a265c378cf0d2a7871a5e1ce9289d93123a3749296e0c332c718e921a23d170c31366b8738dd11a4a8868c91424d45e8dd17e39c8398a2a639c678b71868582dd11252315196dc2ac67889a221268291713e1ae2c4d10cb2fc314e90d7136868898d7494738e31b6136234af89916e3146a9351c62f4c490b1d261b261ae4346a9411ce3a4828889351ce8c8434991ce2dc6587d42c42c738d549426c6b8e73447184c9b619642c71a2e2c22628894d2be3545589918a624858e930dc9))))
(br 150
(k 7 21 0x2fc444b70b33143145c9362f2315a30db222a18ac8d223ab68538a614e9a8b58fa20a6b850c62ac2234378b11723545b9351563a4c310721a5ad0b0cb25439c869313442cc5c8c92628c8a99310cb2942f89b21a4ac8296729a41c3b8dd13138c4647490d2cd4f0ab12a2c44d88d14a264649352162846291d1ba4a5410d717244c73a4a21a3149a87b2464746e8e31d239d17)
(br 186
(k 8 21 0x21635c5b8718a7414414b90d750c4346b97e1ae474988e22822fc9b10521a5085f98a1ae33c98a3215a4f48691d44c276868a523a2c45599216e2fcc48c913753c5291d0bf5b49a90b1111d25586185597e898509ae0cf44c888d71728c8558e31ae41c6da0a0f8dd1ce2864d46190d11a4146592922214225492a8214a2ac21cc353c2fc6b8b31c632ca792529c4d56b13520a2ccd10cb2be8b8db04b10e30c9d91d2dc3246d8dd16641cc514f26a4748291118648ca68dd42c2266790b1ce3246d90d4650f)
(br 204
(k 8 21 0xd71d24c42fc628ab1d2888b927a3442fd0712345c89892aaa26a444c912528414e619172624446b8db17e868858568c544c5c90d4641ec6d8e326a42c8ca0a1425f4618bf21a53c6495521629438d1d0cf1922fc5295618a0c664a261426b888856a262e5190c31ae474a19352164650507c4c4dd1ce2aa2229a9290a7464465411a24f435d050ad1aa928829722da39c5c90519235c7d0a0a6253c828d71c621c42cb31922e45d0d11aa4f473a2616636c6491712638cbd0d11c644cc30cb1b630c59a1a19e314748e720e38d1d1053750f)
(k 8 33 0x16d554a094d17a5f44d52511224c598a12565247192f17241c9e8db1d247444c88992344505171414a42cc5c9072163a48b8d148c32c888d71b62fd0d1292822046289f1b62945b8c907d35c5c90d4642326b8b924647471a0a1412846d90b19230c4a4bf13717e8685f9232ac324a786f24a4a468a261426b88994f1921066b8b946438c8e8b91ae8283e39c2843148d33a5ac618d127a4144c8c935a5f4a7874a761c6ac89ea262324f4d716209a414b697224a44c8586ba222e4738db2b42cc6d91712630c7197a1b626c8c8c543444c748e720e38d1d43c474dd))))))
(br 189
(br 96
(br 135
(k 8 23 0x21a2866190b20a39c26ca192532c2dce911323a42c6b8b31ce8c84d8c34444647495638c45cdb10b1961626b86594a33c4f8bf1ce16e558598ab21c4a4ac91130c4c4db1c61d24646d9412564949b1130c9464889051561ba958828b3434355251ce2264348589b222618db10b2568b8e307c44c858e916e2ac4f52b21a2cc7388990d30c39d251c62626d892cf8898cf10b3a4868cb18a1264691911e27c528bf13639c4148689b30c2cc618e717e32c32d0d1362522e4e90c34141909b0cb67c61a2213b67c3a51d13648c6195638c30cdb0a719633c4dcc30ee39c5f89f0bd1725985891e35433c61a1a1d248c9d8c311a264ab09596e30c7392345c7185c91736c55694132538950c319649849ace45c32d2b0619ae2dc9b09b1dc30c9f17e39c39c8696622639c8f1aa2164c49d8c3222558e30c336d81)
(br 109
(k 2 2 0x4f8c3)
(br 134
(k 4 8 0x1430c332c5989b18a464958d5)
(k 8 21 0x252474839131ce374374e91361962e4898e71364c5190bd23a5b4a68b718a888618cf17e39c828ab1962aa374e90b91ae39c9e90546432d310749262acaa8b322626d2b10b1865348ea222a8619c6d286184796626c83905156374738949962167484dcd722639c98a322321ae498c31d23748f88c91d44c4d85b8d7172534738c32cc4f5072c22e2554b694d4c42f46a85596e9286191323a3451166430ce36f44448c8c917e2e48f8a4a0e45c5e861a7a186898ad123554a68858d719650d2511d3747386592b186828619c6c0895856a32474838c51662dc5f89b13b2ac5e94d1413a4414dd10b1ae32d251ce17e32c678a52462166189b1562f4504e929a23e414dd1134c448c2acbf196928e707c19e658b3186374738e90931868285291d1ae30c6ea165a8438d70fa45c5b8c320e7188e89316642c524c311132c30d310cb4a442ce90529968c8c91ba39c2e461a0a14a3147192f1863a4ab1e545))))
(br 90
(br 109
(k 1 0 0x0)
(br 135
(br 113
(k 1 0 0x0)
(br 192
(k 5 13 0x4ec8c85f9722cc738599ae30c26ca1a1a1d25e8dd0b347435c678cb18639d130ab1964a46a8e91ba30d0b)
(k 8 20 0x286619251ce3a482874a222ac44d190d71962ac748dd24630d0b14f45c354869251263144da560b916641d1d2864348b8cb0c34445592b1d22264744d8d746447ca48b722241d0512521a2f4a690b23a3744c8e94a5a510b16633c498c91aa262374872762e45f84989b2263545c99639c44c8698619630d174b442c598d726e4ac2cd411724ec5f8a18d72264c4cb07717e35d4f09b1723748591d5ac44c8698639c30d1748448c444e91861aa869351251d239c618d544c2c52b093186828898c946435c558cb1863a46ea162264448c92523a19642cd7172156828e70bf1aa4445b98696bb627626c438e91a23742acd717227c5f88698639c53c748d71ce2f49891d2cc4c45c91d24630c6ea2e1ae252598bf16e226619071d239c2e44d8c31ae6586191d20e2e468a0ad285c8659ae30c599592464c4738dd23a4d450c838e924a39d130dd1d285885a3219630d1748455)))
(br 144
(k 8 25 0x1562cc6b86baa650c2ad3b1722fc44c5c8d728647c5f93116e26ccb0cb4dc2166b89316e26c830d72764dc918b722e4382650d136444748b713e618e711313641c619c6136246618a726a3244f92b26233c6a91d22e14a30c4c8e923a4684f98a23a5b8ab1ba282325191ce27648c6894d1324748393541432c5691129a4948e8e920e48c1f87d16e3744fa16136374e31542fc6593116635c5e8c915618a8e88e96e13132d1711321a3a45b89f30c4346a97239c35c5c90717e30d051ba23a26c838c338d810978a542ca192317e2e49a89b1d2136618618d74dc4ec59a3e4c4196678969664f48e8d7186434508b915a2166a8acab61aa9293144c1aa658b7172196859231868b8dd1ce23a2264d8dd38d45)
(k 8 27 0xfa22e9e88d1663a48c88c95a25644c599072523551d0e92f46e88f90b2222cc5e8e91252628c8558cf16e8e8899192b46e86b89d9962cc32cb92262fc4d8c31d218644cb08bd23e41c74a22ccb7a76c4dc6b9191922dc6787b2b245ca993b1262046593120a2164dc959231d25586197220a474d5123262474a68e94a46eb022262e46e867966868e711338c45c918c327a4ac8e8c9172464869071ba23a59886888986324958a72da294748d526a4645691d1ae1366ea2639c24c918b918641c8c91d41435c41859a2630c4988c94a39c5b89f1ba85889889936374e351450c6892b14343448d251d22626e91f20e1ce3a4b312b464132618599d232c838c9172222528a114e35c26d1d15a4946a8e744c4346194d132474839114145c42cccf15630c588d128239c5b89f1ba8584d8dd38d2d))))
(br 60
(br 162
(k 7 20 0x5f8e314247432d0516614e5590d0b71d24dd0b0873242fc719ba0dd3449d89957c29c6b89f23a226688b91363151910b1d2918e713b36c354464cb22236ca99231d238d410cb1ae2fc9d93117238c869191ce92829c5595f32c718dd1ce36d1710509938c444c911a2ac738bf2163a4c3)
(br 144
(k 8 20 0x4645b8e91ba4c45f84bd2b35c295430b344c918e70b71662e4828ad196688738d749444c598ab23a39d6b12510e718af8dd1c64648690729220c4c8c51ce4d8989b61c62946e8770cb33c6d8e745c2e46a8ab13638c588d10b91a25b9111d26186587b14a36c474898ab1b69d86591311ca78658db1c450482a3219636c739361ce44cc50cb19e314988bf4ac2fc8e9c620e16289a161530992cd0b2262fc4d8e327a6b8468d51622ac4d8b71c62f4a69052164447498637581)
(br 135
(k 8 23 0x22635c858bf10b14135c4d8a5172598a188297226c6491332c2dc65a2e39c32c888d530c2e45b8b117e21c4f8830b72ac9a8b318a42c42d1911349432c6b92b1664d865a2e39c44cc367c33c658b70b321c5591110b2944d8949113a42ad050d711733d191ce1964446a98611332c9289b23a3a42ad191a24442dd3b0cb4c435ca08cb14a1f4cf0cb45c73889986cfb3238c4b44dd3b36c26e858d124644c6e85986596e33c859d214aa193517e1368692b10b41432c53d0b1728c8e71b638c444828db17a42c7192930d81)
(br 171
(k 8 25 0x1aa494628a72c223c6b8ab26e32c4452919237430c49a0a1565f85588f9ae374e30cf1ae868658e915a4444d91317e8c8db1ce19e2226b8dd1961969886b9a22fc9288ea3222e48cb90b350c1925991d0fa2946ba2639c39cdb1c61ae32c5b8e31aa3a4c34b42646792324a2fc3e8cb0d0a0a5382e4cb1ba8b8839c617e354648c544c4448c90527a4dc929a221638d411ce27639cdb1111ae44c718e717e33c74986cc82ac41cb31ae8e92517e32c42d0d0ab4141ae85a32196a187491923a4448b89914a1626ba2639c4c4db1c61a235c658b71c635474986ed8ac88ea824c49a8e325244c648bf1363745686889523e41c71a223a433c6ba1a1ae44c8890517e2e5191b639cedb62136262658d71ba44c504b31a21969285597e20a374e309b17e38c97a6e19e35c4d8dd4342b45c8cf1a24d48889b2262fd191b639c474948cb16e354718e930d81)
(k 7 21 0x15642c5f88e8bf1d22dc5c9661568b85c91320e14a5989b262658e713136c2f4888c91aa718628ab19239c828e317e42cc30b111d2ac3e89f13648c5b8dd1922265f8a51412e42cc6b89b43424d050b311d42d191ce17a444648d538c4c4db13b1b638ca19291aa3a459874a26156678bf21661b7a20a30c7491921a374838659232cc2224d8b31863a48c8e744c2564dcd717a30c4f8e716e8588b9251867188893136d9f)))))
(br 135
(k 7 19 0x748cf17e35c888c31ba43495864a32414738a18c317235c8999619e42c748bd18648cab1c626226e9d9b60e92cc6b91117e30c6e895a1a4147388b8a52222b45990b1ae658959311d24ec619232ac718918632b66db4a0b92cc5f8d711130c958dd0c3434828e706aa4a444858d7186434839961ae33c9893b23a30c9195638c30cdb60419e598d72222fc619050b34347389891321635c6190d32c3a4858c3246558e313b36d2d)
(br 150
(k 6 18 0x11112f464284e90b94ec3a4ab23e37441cbf11335c3a52b0b11aa9287496e0c94446e90725e868e720a1863248c94124a4145b91d1ba39d0b0c32862dce316b21a47c5e88f1ce464db)
(k 8 22 0x2fc558c911a18a8e88ea2617e5688ba7a1922fd2914d3a432c988b923a8c8858e3414474dd05597e4146191d16e29a7488c99619642c89a4a1327188e9ba22e1ae85913192474444c314d3a42b446942186828dd1a138c1f664374354cb4340c64190536c45c35d0b22226c8e8c314d3a442c55a0a3742dc468dd38c2fd0d0b920a6db4a39c4c471841d2527a6b8c326a474628d123e2463444789922e33d1312517e4148ea521c6648dd0dd3a417e61a1a36c20c8e87d20a2fc868c51928c88991f20e45c8e8b721616e42c8e8e34946886192531444d351d20ab1412cccf1928c861a1a36c36c71907216345050e93741f1ce12329e8899122e3a46d91d15642c474859111aea087199217e8682cccf1923144f89b23a35c6d90d1728c87189922241c68a0a1d26e8e770d45))))))
(br 90
(br 109
(k 1 0 0x0)
(br 150
(br 201
(k 8 22 0x4dca192b24637450cb30cb41c50c91a3e22250cad91f2564747392309b4ec8b886a7a898958c31325348e90741426c619c615a1bc618b71aa32c4f8dd1ce858598749862fc6b8b71ce38c4a48688f1c64645c8e726c1866b8498ea2545c86e94a1ba38c469025588991f1c63a49d88326e4ac838c532c434898c31364746a89316e27c6e8e742c5509b24650c869070ee2cc2cd2b0b91568286594325648c630989968c853ccf26e30c8f9312462569d861a2e2329e859a8639d1308d136718a98b323a2dc918931ce30a618dd42c12685835d0b32c5f8b91491d24348c8a50fa2e48ea2622632d310bf48c534888c525e3a45b98611a26ce31cede8898d717226c9a94313e48c5b87b17e29a6186b8c333c355310b916e30c930e9374738858d725e2fc4f91f13623c8e93117239cb309b186718aa1599f)
(k 8 30 0x35c888829262dc4f8e923a39c5f8859352cc42c658e21d24bc6a8811562fcc30c338c32cb911d22227c618e31ce4d8648d71362e45ba3218623a5993117237473907314226ac8e916e2948291d16d4c426ce31722263a4c311f1ae374b08b91368686790b16e3249891d4642fc6188e90d11e2e4b31c430c474b32623745c90731473b7a22635c678859563a46e87126a3144d8b70b74745c89f17e1963a4c31ce2262e4988bd2523a47391d2cc474619c614a4443e89f17e2e44da322a8678ab106474af93525e2b4858dd16e3a44bcd70cb2842ad2317227c3a45c9862fc534838e92cc32c5589f2462cc748ea25e2e5250dd38c56c4752b26c2cc658b720a45c5ca3e11d2cc988b917e3748398a12630cb89292822dc6e8e91c69d85990b25e4744d8d513e2fc71a6e39d45))
(br 225
(k 7 25 0x22633c294b31262e49891d23e51c21d3b0b32fc18cb72d61968b895aa627c2fd230a4a1a6182ccd724a19e5690716e3a42ccbf09b14a30c8393d26e6588991e23a294d50c52865c8dd0d516e98a4239c32c6189b28671856d3b19e48c5291723a196838a192b17e3545293d23a4dc9d917246898618ab41430ce31ba21a4f5190c52865c86a8dd2864348ca6239dc937a2a975)
(br 21
(br 171
(k 8 30 0xc316e354b29351a2134889612aa234a68e9172674b68ad13d0cf475190d723a30d050b74c43a4bd1ba19233d0d1ce1ba7185288291117a6b89f23a2dc5f8c30b317e35c61a26226475231134c46e86e9c639d210ab19644c5c8c326a2327489d8c31568288897e1862ac74a4637432c598c9434374e307111d174be9112c24d4b68ad17a53474889aaa22642d250bf1d2918dd0cf13e3250d0dd38d991cede88e8678cb16234443a162fc9d89b2462e4748c30bf1862945993122e4644a53d23a8986791d1362e45ba4a25642c618d1414474dd0bf16626c4fa1a1ba718e76acc08444898c31d23548e88c9723245f85c8811968385291d1ae3244da6e15630c9d8a14146e84d9191d247445cc312b2dca0889a7623a445371112464749792529245c958b12e285850ccb2168288e9baa286e9c617e2cc4d89f276868e76addb)
(br 213
(k 8 23 0x2264dc71afa5042694d17245c45d3d0a717e2cc4d8c541c474c909b1725683e97a1862e46b89b18a868618ab1c6828dd105282325191132da4d4628899862dc8e8d71661364c49d91d1ae9b861a0a18626ce31052be3150d059a2635c4f8a5246858dd105282325196042ac465131661ae5e8919920fa8b8b911330c57d0d0cf2be41c9a8b72765348c94123a27c5292342c434dd11114a4746b90d1369b8498d71864ec918ab1a28283e89b1ba71a8a39c19623a898c526a13735c6ea162463585590b5ac4f88990d30c1ce899361ae29c5b93717e53c8f89b4ec5539223e59ca98b725e5043d89f24623a48c6ea16226a7885ad622661859a1a13e3a455a76cc9750b318633cb58d7196196318e716e23a3426b97729e37461a160c624c748dd4ed810b319629c4f8bf1ce3b865a2e0cb29450cb31062e44da5638d0f)
(k 8 21 0x1364c45b9531721366b865a1a16e8e89f2462fc414868c5196618e711d18635c5288f17239cb30cb1ce48c61a2e38c35c598e325e30c4995313e18638c164ab1d25352315b50c434899231d237473a7622626e528cf20e4c49e9291663a4cb0b9262354918d723a44c628e34ac44c6b8b323a48c5b8c31ba85a4276cba8a98ab29e47cd19172b6286658a1ace4d48c87716614a4152b13b474b58349590fa2e452931186474478e71aa898658ab0f627c5994d0ee2b45e9231ba30d0b1c6cc9bd)))
(k 8 24 0x1722ac5b8cf1ba4c432d130b74744f92317e21a618e711d18635c528b911e39cb304994a47443923186375171c610624c598c51ce2dc7186b8b316e38c739361d28c88c89915a354468b71d2374ab0d717230c4d8e901094a24d6d09b5645993132c44c2cc9511a2844490721a24c1f91d2e61bc1bc9b1ba48c374b713e85a421062cc4996b2562dc7185f8e3186534988a51722dc6e9361668c8e70e324a2b46a88d16e3a46e95613d5549593720e464414d71174c45999618633c8388e96624c1f8b71ba32c4fa16e49bd154cc975)))))
(br 135
(br 72
(k 1 0 0x0)
(br 225
(k 1 0 0x0)
(br 21
(br 60
(k 8 23 0x1ae4749891313e13e918538f61961d82713130c30d3b09f5ac186658d51663185f8cb13639ca08ee2a64ec918e92ac32d170cb22639d4f11324633c8c94f23a17226cb30b722e4396d1ae13632c8ba564d42948e8dd1d223d0b1ce22661b320dd29c5290b10b2c4568328721965084d90e27c30c7b0c317e9185c8c32cc32d0d0bf10626d370b710e27c570e723c3a4619aa1ae32c7489b18648cab6044ec619b638c53c68d4311130c4f8b70ab48ca996b27619644c598c62468b859a5611e2ac658c32463750b12336c7189294314330c50d232a65ac30d3b15319648c498b318c29d1709320a2cd2b13712632c619231d23750b08fa766d8e366593)
(br 213
(k 8 24 0x8c9d248caf94f2622349a8d70d74eca18bf20a44435c6e8e922e27c47a1639c0648998612632c6189b434718619b62824dca19612524c43151123232c8b92b1d21866d86590b11a828e310b37432c898c51b68688686193619e658b33442f46a8b71ce92b321d21ae8c86b13756c4d885a2223a44d251961ce48c7707d27a2345e8dd18c4a50d0c30c62fc5594f4ec23d170e92462fc7b0931962cd2b1c636d75042d5313e1725997310b62c4455b0762263590d136226b3b322162cccb11d25e48c738ee1ce27c8f8bf15626d3b08f45c44c658b3136958e309936db111d0b93a4738bf186156889050cf1ce928618c61ae3745f8f617e27d3b0b3186414cb08f45c39c4d9170f648c7714343419e658b34ac718234c336d81)
(k 7 20 0xab11346474885a2247444c4f4d130c27c8fa7616632d4f08f45c9584a513166868678d51ce928858ab10b464749591324d435d111114c444c85a3a19633d250ab5ac738b38b32a642c4f9862a62ac2ad671661664d89f0c311e8585396732c19626d131ce3b84d8b34ac5508f14e4ad17694718619b625642c899231d224688885a3a17a33d2510b5ac32d171ce16e48ca18ab216504c31c636d75)))
(k 1 0 0x0))))
(br 237
(k 8 29 0x19e256828e915630c1f46e9c64c444cbf0e32869286e93617e32c469351c63449889b4dc2646789f43445cdb0d714a2045c89b1b64351911d0d74646490721a36c5f8dd315451ce17a2c4538ad1662dc2dd2b0b343432c5b87b1663186b9561ae30ce30cb36c39c8297222635c5c8e71b68c88c90b1ce2dd250d717e2ac9b91d17236c738c326c2ac6d9191423745f8e73152d027688a261c47495325e47c8292b1c61868e9410cb41c44c749431ce2fc959362be50d250cb08d5b471a2e1ba38c888b32dc39c46a1a19e39cdb0ab21a36c508bf1ce628658b71ce36d19068a260de478930b330c4f92316e39d0b4b59336219636ca18c926233c5f8e31861868890b0c944c6b8b58ab28623c4c8b72fe4bca68c31aa4ac8d0d72262e44d8db2b4294748c32f42ac494e323e2cc678d51d227d1d0c91b6868718e937473b023c81f)
(br 201
(br 144
(k 1 0 0x0)
(br 186
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 9
(br 222
(k 8 27 0x19e2e46188c9062fc388c5105234414a121a1864ec978ab32430d230bf3747188e8e920a4445989b2164ecb711319623a6190b132186688e90bf2329289da8217e30d230cb4346e85b9c6d29b110b26e3a49188c9a241c474a11963246e82e4ab1868288997e2d62ace30d717e4444da1a17e464718cb4942328e8bf26e3249e9551ba53474856942222688658c31c64f4a693b4144f4b08bd13253450a8217e216598c513e26d0d0d521634498a4acc8f20f26d8e70c3111414478991112b49a8d50cb3a4474828d1136444b709b49439cb30e711a868739b641c524868db17e39cc50bf1172dc738db46434445ccf24627c5b8c31ce8588c86f1194945891f1922f4689071364c45c89f17e41461867a3a21630cb71ba1869185591120e374e90c320e2cc8c8dd43426ca19c61866d8e72452d)
(k 8 27 0x2162ac618d523e2527493b11d2228986499619e3548ea4a1968685f9ba11a7188988e98632c8589929a186688e90bf2329288593b5042fc61a463742dce30bf0d532d0d694324529312b25349a941276264588bd1aa2268e8bf246414618598c316e748678bf16e54c9191d18627c628e94442fc619071664646ea1a28671a5a11e4b4558cf36ce48294678b311a3249a9312822265f94d0c31d29185fab632c33c5f8d52462e49891d49441ce311122e27c6490526a9d8989bad285f8cb4346db6239c91))
(k 8 29 0x17e1365589f16630c748e710738c39cdb23a1b635474a6a15632c738e345c4742e5051b62fc689111665b8988db1a22fc738a131419e658b71ce36d190cf15615a659171a21f49b8559864d49189f16e37473a1613b22e47c83a2233cad8dd2824bc959052463a4928e716611a718658c316638c73a8620a2acdb0619368e8898e920a4746e8a51ce2cc6da6a23e2466d8e919e38c5091d1ba3245996e23a2944acb720a39c6da3222638c7491921a36c688e731421a59913196414648d108e4dc618930cb23c2cc7d0c327c6e9231192dc73a16d29b110512d444868b31d238c27c599051c639d431431ce928a188d36c3a51d11322e4445e8dd1d29a80bcdb1d233c7191d1423246e8b32dc4c42651d21a36c7398a14a35c8e93128248c928e71b68c89291718a414648d108e4dc21cc306f24c32c8f0c327c4acb71ba1a2918e742d99)))))
(k 8 22 0x858b32dc24c598ab33c4ac5ba9e166988558b91362dca09052626585c9b613671833d0b2264bcb58d113617a719ae1c644c978e930c38c2fcb72162cc4385999e2b442c9f156156528ab8d129e4945b95f20a5043499636c48c598d517e4c46d9722164948992f2d61367187d1a26b871913182354978e930da536222e30c7492528626c8890721617e414d70ad4644ed3d06aa7a5b48b925232898748a118a2246a8e32628e8678d713e26c6da1a3758105f9c61365995f19628626c9aa222be4d4ab16e27c38d050b343432c71a2e1961c6558cf16e47c8b89f1722cd6d0dd11a35ca19351369584690519e8c88993b2464d4a186b25e17c4f87b1363745994a1c66d8304ab18a2b46a8b117a4143a4931921f45b8dd24627d0b11720a50c3452316e4bc6d90b1d261a8a3c8e7)))))))))))),
(br 192
(br 141
(br 171
(br 115
(k 1 0 0x0)
(br 110
(k 4 14 0xa08bf13624c8f94f27648c899611a242ca18e9)
(br 107
(k 8 35 0xb691f25e2fc5b4aaa6a18aa687112a564a19770ab56c608890d148c2348cafa2763e98629a5982699e19e568c6891a325ea222fa0ca1f45992311288a3a25e9e92b04da3a83826e628d123229c3e91f1662b51113533c2388327a5182350f28411d2622c50f5ec4f4a6a6a11c43c7110f5543c86f14320c9b89f28e4ecb68c51464652503e865172564a191f232494c332c4450d09b94d56426d1d30a26ebc9532e62eeaa9711850f633cb896b2b254cb194f2861565e8a7aaa304908b929a314b984e9a2a09652c229420d1114151c156889254ec1823145c94d17aa0a0e4bc18abb9351436149b96d18241d190c323232c504a795633ca18ad2344dd0d42c43c838629191a2494bb93d29254ca1a628982843393632c5583d9461c4a99770c347c4a8b9111136868618fa1475dc4d53d17a8c829267936ad89a9972e65348e8a12b2242524d148c2fd070419354dc305192a62329190742d05)
(br 97
(k 8 29 0x2ccaf93113148d2514a2346a8baa2259427492aaa5b4444bea1e4bc2461445596517298943216564af86898a4bc909491aa9b87d0909029e8c910f10f17ea687d28653ca48b92be4f49292f1968f88f917262445290bf2be5dc294cb41456c91848cd142c5c891b3a17e4490f2da304c280d2a0b1a304b08c928618c3a8a52525d4af97929e674a9a622ee9ea3220a10b46482a9e45cac97a123444aa87514a2e43e8cb27a2869292f15543caf8d51924a48289ba169d888888a622da9da262b618a4f4a395324a4ecada262dc2c4648c54c443d3510f42c3148d0bf444919054744745fc6791f24251c8e93b2528895922e44ce912520a534e3)
(br 137
(k 5 15 0x59a622625f94f0e917e9495b28e1bc2cc990f641c474cb24a276718d1)
(br 142
(k 7 22 0x2ad4142c588bd06797e2c50714122c41c992ee4a42f4588b729c17a32c868b149467a2e2fa8884348399633c8890e1314dce90bd15620e5f867a1a2dc2f48898a19e2dd0b05b96641c870b754c29c489d28786388792f2764dc498bd33c6a93516e2ac888bf48c1628690f1364685993134656cb397b2d64f4448c532421a5388399633c9792325245d0513122e5ac6594a21a294838e924a4d52b)
(k 8 28 0x1fc5890d0a227c33c48c345112564f48f97e32c9b22e2f452823c67a1e318db03c8a54c48b97d28e564a49291314949791f28238c6d96e21a43843531090a62529421d2276528bd17e1c4c48de22e4bc959212aa4dc9191114a3a4ab1370cb26c71a0a05f90d26e889366285386d96e21a8294313641ca0841a3e2cc41d230cb4a4748484b721a688c51412469297222e1a2888bd2b2494719054d44845055913b304aa96d08297233d4f2ee4bc9190f2524d4888e942c31468855a1a4d4658810c1414838bd1312fcbc96b0b749491a3200b4d126c5591914a9888726e2c4949492424ac658cf22e2f47490b1b638c43c4d8d524242c8c9551b633ca4a1a414ac8992342948b8e313141cbe8bd2d6264c9)))))))
(br 144
(br 110
(k 1 0 0x0)
(br 97
(k 8 31 0x2cc434b74146b9352862349e887a3a286679311aa4a435d230e2a826744a949126292919610f62049a88d28e4f4a198511243c98a3210f464bb9852524ec9a94316348c3794d19e8591711749423a5998a2a64a4518b924a47c9d86f11a56caa9372623551310d10f2226290b28211a8c9290594144ed251722329185ca2e2546a95638c57c9a93129a2c4a794323e2548889aaaa19ea0889ab613b2550510514d33c3a93d262688b924a0cf0fa9290f45c2e52905c9ae91827541464bf14d20a4f49b8898fa22698919246106718b1282294c9117232748e7)
(br 107
(k 7 22 0x538a1119262254509562e49d8630c2a8285885a3a2164c8989620a12ac5ca4a2a642c8313d222918588508fa23c4a8790de2fc4e90d15a2e49d88b34447513105123464a310b232474538ad32c1628591914626c65a8625e21a8884da0a2ac898a193232c26d4f14342c5e86f24a6785e85f93756cc5)
(k 8 34 0x4c4a51b633c749071c616e598b117a3144149897e20e91853cdb1365ac1d50d1a2224858e918a2fc839232625c85292320a42cb395b18a2fc719351d28b85890b4942f4bc8a10fa594aa94318a4a49b93b24a5f49e93525e2766888d17e2ac26c7b256172ac92322245c678e95041055d54f12f674569892e22049290d17e5f49e88d2464d5191ce262648828839324345386799627aa989ea9a2d6978e927642c9482cc61c6297326e5c4d697d14a5d4538d527a508b117e838ab0b33a48890550459d950cb20e9891726a38d1d08797a2fc9d93516255417e989073547184c99653c2fd1109b1d22544e93121a2b4aa8bd17e6786293d19e21ca7992344928b923239d13))))
(br 177
(br 97
(k 8 37 0xa7953246262bfa222ac499472e256c4eca7a86584a489aa1663caf92f2b21a226a6ba4a11a678d5053a4a8b8495232e448c4dc9198529e232989952e233d1117a2e48b95959435c4c50f53456c275311ae5f85999213143cb598f2e22e2a695b2ce2aac287d29e4bcaf8b92922fc92a3e17e9481f431a162fcb395327647c9b8d532c24a6b8994f4738918524b390b2aa5fcc7b2632a918156b389a6e5531234bd1911932c25e9bab62aa56ca99833422344f4c125e4ed1f11f5dc1f4cf1972be53c978b95346a91717f56505051d0f4949d953292234918c922241485a3a11d444e313b16d414565372fa554628d510223a9796113b4444dc56d3d4644ed1710f50c858e7434564af93723e45ce9)
(br 104
(k 7 25 0x10f20a0cf2fc5086f10626a9190f262614838c52862b4d724a42c16e9284d1ae5848f94325e4dcaa8ad26243cb91d220a8c88295f18a50c8f99530a674c6923216584ac97d0d7464989171d22747d0d71722b45394917e182678b729e494a18c52629e882a1a44c6e8e7)
(br 139
(k 4 12 0x12505f98a57d1d21a36c828dd19248c738e3)
(br 146
(k 7 28 0x282a38a113533cbe90b30a59d1d2c22c294894894b16af973262226a191f256252a795514109b50cd70a4abe4d4558ac9ae4a5230bd17e41ca197220e9d832d0b16e48c958c71664c4898bf20c2b2c28bd2765ec7196129e35c5c9434dc4749da1a2168c8db)
(k 8 31 0x2528c9612564dc5895525e33ca68a4a1a234988e31d226c1f51113736c21c379ae0cb23216e839732b65fca78b328e33c464aa9594dc4652f1192345c55f4146a9291924c49184647d44426ce91293754119b0fa44c6b8e72b25348698a0c396d2dc1aaa4abe56c298c541cc488d1593a4888dd4742523e9372764346da861235044753b2528581414f5072dc2cce912a27a62867a56234739952ca534b59610a092b13e534b596141c6da0a38c8f91109ba922f29e8e744c978718e94a4144dd10742ca1889a9e0fa42cd726414a33c6a8bd21648d4108999e4c51d29a38c56a6a065abe24ca6a3a4ec5b95b286234bb92f2522264ecbd2aa47ca78b311344414a599d22e459c949ba2628c8e30ac9566b89b9b639ca7)))))
(br 186
(br 110
(k 2 3 0x31c5b91d)
(br 142
(k 6 17 0x1374348d1252e2a0953252564c491326a2be8b8af95b2a653474a16142276868e92ce54c9a9252168789290f15f41c948e311aa389e91732473905)
(br 107
(k 7 19 0x9d1192828292322259453c8893513a48c4aa9a232988a6b0a10b4444151943421a9b9072264ac918a1282445590ab21651c2f9491672fc8c8b91422748395b3145045054921a314888fa2325688997a4f44d44d54121a41cb687118a4645f8a12629286196d2ca51c9d93d26233c5095929a2f543)
(k 8 38 0xa7821e12282ab2618bd2ca585373122dcbb96d17e26c8b94711750443d430f620a838e31594ac5648d10528441d1f2464f4564e912b28648c4694a39c64861a5208fa82554509722fc4a971156584979850f6494619772864f48b8aa94a22e434cf2464a4748c91c69d85553b22e54cb89672b648cac90b0fa6246495f2ca5847494725e276a0a222da5f4ce8bd2564f53505994118654cb0a5e50c9b85c98f5245696527a41c3d9252524d4c29234645c4b69291ce3543e96726a324b096519638cce8ad1553a4a488ca7a0fa928a688895f53cb999121e50c16287a2e4f4a48d514328473a1a2465c891a0e9885084a50f4948c88cada50c6a88caca2624d5ad1194dc4653d21a39d13))))
(br 139
(k 7 23 0x1051250c1434cb2224a462d2b0d124aa085b98b1a247865a1629a415350a31b61a26198a1965b4bb89f11e5c46792b0b74c4b08a32524446da8621a57cad92b16153c6786295f26aac82daa0986889052525f8888bf48c718a091132424a658b91c6438879d239c414dd)
(br 146
(k 7 28 0x156a7a16a0865a3a2825889aa7a26c508a709e8892da55450ab651ca78a0972748e30ada1e20c628ad1365dcb58a32ce4f4d725641c1ae1628e9231725cc9a95f5053716750cb08a0a522161932acb9943196254518a71062844d89f27a614bba8248c94a320c1504bb8a71c626c9a94317a4a4b0a762469888ca2647c35cbf0c34346d8e7)
(br 167
(k 7 30 0x1a2a68bd1c61f44dd6d14d42c4994728633c6a8cb2b22849792b2923a48384454d2c2554ac9494345551917244c9e8879b62269489e88ca822fa4f5491aa2ee6d9a12225642954d13d232838cf0472aa5249e859a325648391f12a6b82dc6b8cf64c41a5617a948c91c68284646895514d4c4568b1444ac867a922324988696e20a8786b97a32435d3d2864a49584da3e2e46a9132fc4a4dd)
(br 181
(k 7 21 0x5f90f28e4a48c92326e39c6e95f10d107474948e9113192718b90cf4f45f88391d1d2918ac90d23a48c8f90714e6b89e8c334441491a323754904593b4dc35d0f13733c35d7d33e24c918e7192374bb95920e57ca98e3252a683754d2b24d4a995f18a43c8f8d525242c4dd111d246541)
(br 160
(k 7 30 0x13b25e5dcb895f14e618b119e4697d2ca2da18a9b9472e25cc9793b16d2a68589914233cd72922dc64864a3e08c986688b723e524be8a71ae2849d095354658464b2ada554ad95f13a5dd050a4a0a48ca697211135cbd0cf276534b98b718a50cad8c924635498a7a186749290989ae5fcafa3a1354148c8c517e2e43788316e24c748c92524c4b9a562523a4dd11d106524b990f22242d59)
(k 8 32 0x1111114c4c58db20e57d552b642c9795325651c4c5651d25649493d14e1a2828dd21a14330cb08e72166fc50d5323e4bca396d14e2b49590521a4dc9ea3227a4146893227651d1d0caa3a51c8f92b25e5b4aa93d1b63548390b1d24345f9290d723a54caf91f20e82897a323754903f8ab12a35c5f8c133a1c661905524ad9430b6a6a88888aaa2e4b08aca7a27674887a561a243d311352b44c49b91111e2fc8f92b43473854ca3a6a50c82a3213157c8f95b26e554a19191b64ac7394ebc802335ca48cb17236c6a96514e9b97323a4c45baf20c34350f111264a9898abe4f4ac9bf1054ac648829c60db29c68a0e5dc979291ce3754d))))))))))
(br 144
(br 110
(k 1 0 0x0)
(br 97
(k 8 28 0xa097e23e8b96118e17e4ec46a6e17a1ccbb8c909da3ea6a1e21e658a5092a86679491534c443cb925222e9e88890f35443d1d0cb2ac2fc8788916613a679252aa4448fa1a21e35d230c52222fc2353129e584585171314d4445430d54f445d77051abe9486aab61664fc9a90d172524ad8cb27a4c4afaaa1aa25426cb911235c598991922ac88a462da554588d12c257c648b920c55c6a94f2a6554bb8cf1a248c5c89517a2c4b09432528785f55521a57d2544c2c25f53511a2949e8c717250444d5b26e0a32d62ad3d17aa9863ada524aa96521a8c86b91f03da1a5b8689961965283555f54c9a8978bf464598cf41410e4e89f11a20c53d0517a144378889565342e48911931c9d95912535c2f51319e48c6a92923a20a33d0d0c715648c5291d3250b0649234dc829c61311125591126e33c8f8d112a748e7)
(br 137
(k 8 29 0x930b321c4dc399564a4678e929217e9889aa862b633c9f9491424c56d0679922fc5f08b1a43549b9361d2524991431363e850a7a29e85871ae60bf57c8390b2621c6438cf1d28e8b90af97e33c8593516b2ca3a4c715a2e4989551c691864a322f241c889ae1374d49e8bf1232c4d105fa7a3248c95911e1aa9a8b299647c9d94f07d4fc4485890e5cc8e8cf1c68b8344cf10e2e4638d71962d68e8c52168686955f1621f4b990733a2846294917226a8c9ad21a4f4988994942cc538c707f2f4a1850a6a19646855a6219e4a8839621aa5f91918a2e45acad14353c2346599219e6890d24a878e7)
(br 107
(k 7 34 0x4144148c89794d504be8d113e2c45e8832f2858a304654129a2644388f13e1cc3895b4bca98a318a20c8793f19e83867a862568e9350cb4f49891f067a569b88e97e19e4144c91d17a4ec9e8ab26a4c49ba4619e4dc8c8a68bf26e41d4f2b410b41d054340599565e89d0bd33c3ea1628c8693717e928859532c24ec3e8bf23a4149b90d4444146594e0ab2f4e3)
(k 8 39 0x25642c042ca15252b1f44d98b0a157cbe9291aa21629d0d1121929e886a1e4dd1d086a16688159264cb26c5986f1162b4979561074f4688ad17a354aa94a2165ec4f49b26e294469892be4d49794312a2acaa8ad48c2ac5e8ad18e554e905299e5349a91d1aa3246590d4c40d142ca526a5549e8b117a324628b321a33d4f10724688874a2e05fa0a5044395326e658a32aa4344f8ad112444628b119241c59a3e2169288b8c94647386a92319e29c5e88f26e314aa91918e2ccdb06592921a95806f4fd0519654c979472765f50b0ca5044e96e284434ab2be50c9184bc2dd590ce1f4a9a0a2844d94128648d0726e1966a86595a4f44145993f20e2c51f0b329c2ad251124c449482a2e29e5e8e90d514f41c5295526e50c919b61aa48cbf14131417aaa9612924f49294117e50cbe923464739721254dcaa9051074c4e3)))))
(br 159
(br 81
(br 115
(k 1 0 0x0)
(br 109
(k 2 2 0x5c919)
(br 110
(k 2 2 0xa18e9)
(br 60
(k 7 21 0x14111748c648918bf4747192b20e1d29b88394142c9e892aaa15f2aa2551310e13530c989a235c568a515641c858e94442fcaf90b4342dc4442dca191d45c85986246558ad25e32c44888861a869889f10b2948390d16635c95a322324746b91f12f2cc5ac9da461669491719e186888ab1aa38d05)
(br 45
(k 8 31 0x13713144d112be2228e88311d2844452920e2dc262494688b144ca896b29217e838a117253433cd516e0fc4189295656494a764ac5549493b16e4d43e8d142c4348d25e16617e88a822be47492a2e226748e314108349426ce917a2ac9e94926a1868b8d52162e4948c948c14a6486525e29c6888f18e2625b94124a5b45e87d10e2224d8ad0de20c509071662ac45d1d25613a32c8e8c92c24ac1ecbd15a15a858d120e2cd130d148c48c8e9ae2165ca3211948c868a0a0e584ac94f26a4a48b8a6a3e2468889199e1869b84a95620e5f85f9aa38d05)
(br 30
(k 8 30 0x11724a1d22dc649712829188d2b22b49794d25250c959612ca2829a8e320e0e9474619352865aca78d129a4a492a6e1962dc748a52c22b45c94f22e344a69351928593d12555409b44cbf2be2642464e9294ecac8871aa294598b11ae12a5584d95a18a5e9ad23a246a0889a621562cce911342c83889992888262a1a6e17e8994f1255545b8d122e4bc85a1a11308997e4e881155234b698629c204cb11e31c4450d2821bc8586290e41c598ad0c33442cca525621a6b8618fa2e4328830c92851908696e4746793d1862fc8f93720e29e5985452335c4649ba2217e6a86b95638d05)
(br 15
(k 8 33 0x7b09d1921d46790d10e2c45e8d144c528d709617e3585f96620c569072be1bd11113474858a094f27a5845c9312765552b0c94bc2225fa5224a57cab14124a8b8559d238c1369295f2e2264528b11665943795915a53431c830f65ac558e911347464855a9224a8b95327a4d46a8b92564a485a461131132ad112864a417e9291158ca096d15b53cb58a12162265c84e8c932c4f86194a22e6892b10b4345688ea5e41c5988e88ea165b8898619962e4a095521a2ac95a622226ba3225e1868c91712347c5385b96621a4a4ac8b3444a793712321a6a86ba0e38d05)
(br 42
(k 6 22 0x48c44cc51a2234978a11374c4478d517222e658b311d42c44d2b088a6e16e8ea1a41c22e8e8bd1964ac83992196948e30c3166284e911714a20e8885ca16344418a11924c51910712f2cc46523186246888479aa38d05)
(k 8 26 0x928b12845c92917a2ac42d1914a1a25b87492b11a2853b058a226b8e310b434224628d10be1ac8f89b14e554c31112761868c8e34c483830d3709d11a8b96b28247cad861a4613a9286297a2b450888850a1a6a89d96135c354890c327c30c4a8d51022f4568a12ac48cb705f2e45985ea5641cbf1230b3464888a721a56448d2b26e41cad897863a0e858869aa38d05043a261ac4c8951621dc4188f1422266590b20a2f49590714a2cc719921862f426c558bd191494bf16e47c6a8ad1722cc6592925623a858639d211d33c8b8b72aa508e320e11144c958e31666488e89ba221ec4989f29a47c838b322e2c46a8cb2565f45b95525e42d0d08997e22e2cccb1062945b892a562263e888a1a2b497864a0e16e226194c350c22ea191116e53ca092f2569888b94235d1905f11f4ecac92b09b42c5391d19e2cc9b88ea0e22e33d4f10d354284e341437)))))))))
(br 177
(br 99
(k 8 29 0x24a136958889252625b8c526a19243d193361bc494bf1aa1664646b8fa1ce86891a3e1064644dab623a8388caa6256a19171251d2434325111534644651720e2b6a1a2621a3748f9074ec3448c895a822ac6e92921a45d0b11329c2648593d2e65546894f26a50c9b92513744c2e4e923235ccb0d7119444bf92f2a65b4b091f2622324944ed112da4c4d12b22229a92921a53c539430d145c4eccf11956c50d0b1aa474748e71926188b90538c53cdb)
(br 63
(br 115
(k 1 0 0x0)
(br 30
(k 7 21 0x4c48c92926c828899721f48392f0b92dc2e50b11321c42d3b1d214e4944a8c515a234aa850a1a344978c91d24645c996136888678e929448c889ae232276929111ae4349892f19619685888aa625e5595926e2226a8e930c30c45d3138c53cdb)
(br 45
(k 7 26 0x8c8e925e41c3e8589a25042da67a5621c529230612625b8474b7222434688cf29eb586a97217ea985ba864ec10724cb721a37474a161263786893229c504539192561324951321a344a78859726588291135c43c4ed6b2462e42fd0513256c4ecd51561728592f0ab32c4dce930c4146e92538c29cdb)
(br 135
(k 6 22 0xcb1311aa898dd29e344a18475134349588ea3245c8584d8b33a42cd111252e44345b90e1563a4a510b414444659ae23e4648694322235c9b9252a64f49198624a6d8e3)
(k 8 28 0x2d69ba3a57caa8d129e1a28c88ea4a4a4528b911348c315170a13a433d111ba16e48d050cb2466b84956b27626c6a84b15642c6592f1d26185685b9ba414929c61564ec658a12462464651312333c2dc8988699e45c9197e35c2fc498479662ad050c51966486b9ba23a1869892538c2b13719e48c5b9051721aa434cb11924a22e8690520e2b4bf057156648829ae26e414e3094a2e6e8aa226252658e92225548c88ca161666485fa4624a5c8a51ba1ba6b895a0a22e4149192f1aa42c658e930c4146e89524a718c20bf474a09312863546492f2224ec9490511748c748dd18a27c5b855a16216494b913b29c3544a4c917e44c9b8b932c3a4a51131966b88c91109b50c50d0d16e276ad90b0b732c32d2f2a63a4c31051ba494e307c48cdb)))))
(br 45
(k 8 22 0x232898db29e3747389a92f42c918659d22763750512b43442c4c8dd26a1d28e8e74a429c73a622563a49d94f246374978b91ae23aa68e712b2fcb293510b4146aa8238c48c6093126e32c4649d17e4a4869072c24ac5b93b17238c6da4a0e32ac6e9232163a46d8e745c4448291714e1725b90b19616e8c93b1ba2fc739a20aa93aa18e72624bc5f5230bf4a42228ba1a2e44345ca0a24a2868ca6e21a6a89a92942c444b5aa621a474598d714e33c9b9252a6658859d238cc3)
(br 27
(k 8 26 0x11d1a253c6a8dd0612acb726224a898958a611f2dc870b31dc48c9f05ba563785b8f616e44d170dd26442c6ea7615b1232ac9590b44c2fd3b16e324529051ba6784d891a4a504a790d2a650c9d9ae11d4aca706512920ea09612aa25298889a4a53c3a4b90b93546890d0b729c6b99622e5848c887a862768695b149232828869aa16e4ed530bf18a8e88e92932c4342ad352464150b053a225e89492320a9e8315111aa9b89b9d2618829131ba494e31372466d8e7)
(k 8 26 0x11148c9590b20e3a46288699650c32c59883262494508a746448c61a2e13620a9597e11747486925232898e30e9374196859072a64dc5b9052463a4988b314e50c89847d2309b44c958cb20e5f8be9054ec48c30d052562fcd70cf12b42c4ed0521a29c929171ae5085b9ba1ba7183e09132c678bf22e48c898a511930c6e8e332453c4153b36c7385f90725e50c9d9292222dc6788ca162cc7490d11323219e928ad1a229c3450d29e35ccb1234147389d9110cb434a788fa462fc5993730c4dcdb1c68786787b13e42c558bf2324ec4449b11335c3791714e2dc4948c8a51ae324cb0b91ae828888d1172314858d51963a4c31ce20a374e30b936c79)))))
(br 189
(br 33
(br 60
(k 6 17 0xc50c53a45b93517e464738cb1114345385c9b61ae32c9891944c29ce30e313644c5c8a11b643473a4a0fa38c678dd0ab2fc3d8db10e39d1710b0d7444828e72326888c93721e172898cb1c6414978d52163a4c3)
(k 8 31 0x10b26e20a8691f20e37430ce31232825b835cab32c48cbf0c314e2225f94f1ba89832ca5186374c9061a16374898cb1d2284d10ad20e324828cb21a8c8748dd1c62e45693d0c344c8394f1071ba8286186ba0a38c314cb1f447c6e94e256414859132863a4569421866888997e22e22e618dd1372fcaaa1a10b32c898d717e50c5690520e8c83e2766d8e70cf21a4f46893520a4443588713e4dc5389b17e56ca98d716650c9190b25623a355130bf1ae8c8e7094a1a53c738c92aa59c8293d1324649b95316e2cc5f91124644cc31b638d0f0e90559866b8749962dc738bf16619683895a1a25e32ca70b3196a18619c61d24445c8ad1ba4f48691929e47c91a261ae44c988b911e4645f8cb1ba39cd114f36c1566591324638c6e8e91132fc738db45c5b08325209b35d232862fc9590721a21a898869425849b8db1ce38d25))
(br 63
(br 115
(k 1 0 0x0)
(br 30
(k 7 29 0x314b7226156748dd1132fc48c4bcb32e424a898e91ba42c2948e8b91565998e24a344d70b329c2845394f11a44c5f8ab24a3245c8d72326584949887b2762549491718a5f85f9622f4a090f19623a5385891a11a4f8a50bf2dc9788ca0a21e4c8929561966a8c91d261841d1d26a414929c613b53cdb)
(br 135
(k 6 22 0x929111aa2848f92f13b47448cb319256c95861a0a21a94886956166838dd216252748474899868c8688a70859868c89b2263a430d2515a2e46b99624a6d8e3)
(br 45
(k 6 17 0x44c918ab1ba2e4869072321ba648a712522e2ccbf1411a253c5c9252326584c8b7216828a1913196344d710b232232919432b217e0f68c88c91a2651308ba262dc5592f0cb50d310bf3242cce930c41c828dd38c4ecdb)
(br 15
(k 7 19 0x30d4326e35c8e95f055a5682826d111114dd2312347c4ece920e232658488b910d16119265a322642cd0714a2b45f4e92a645c91a1620a7185f89b04e986598e91c635c6588c9722b4464d10bf29c4646f1aa17e5085099e27686a261564345b8e9374414db)
(k 8 30 0xe31ba344748749661d295859a1a1d24dc47a162225f86499620a2fd070bf24645c92a2628642c9791d1ae48c5291313e8c86190d0618bd26ca78d12a64d43447b13229c30d19256898510c31bca085088890d25647c5397e534979074ec1865fa2e142858599111864ed050bf142468dd10527648c8c95620a3745e92538c2cc55885a326586e8c313232cc90ac414558c32621d2a08bf28648c444869ae17a50c858952628c8858c325229491992246414e30ad17e4645c90d44c29cdd1544342265fa222768e91f1aa48c5b8c9142264718899d2232325070e337429a889a216e2fc718dd1a2828a18e31ba47c5991329c2dc718bd49444c9291f21a12c688e91ba42d171844ecdb))))))
(br 99
(k 8 33 0x53c528c5286464b31923747395f17e35c9b8ab0ab1bc4c93524a47c888888a52862dc6a8ad2523a4ac8b91ba918c194356c35c6ea7620a47c9d93754c19259a0e45c1d28e85fa224346e91922e8988c8dd21a1665b84f9a223c3d96115a41c9786f1aa5ac8ba160bd1aa4994e16e504868d125653c2dd2514142caa89b26e2fc8c8d732c48c50c899362f49d88791a33cb58a71722328b92909d9064449b913434ad83ca161ae4dc85a0a0f629c6f10d2dc648e70235232326b9563547498623a41c928cb29a2b4629c6246414db)
(br 45
(k 8 27 0x9294348c1722ad0f10e47ce92561bc4690d13728443d071aa3246e8898b32fc44c958a115a41c869612a62e49889f14a344a79294648b88696e1ba354a711342c14a649372823a486853ce92ac6a8bf15a2dc538b91a222e928d732c41c3448696e4449d8d522e54c85a0a21a0f68b88ca46414948a7972182444b31234f44c9371962324750b12f56c4440bf2cc5ea225644c93a17e4090d21e32c468c9172898a189b35442ce930c738ac93b36c41c41d05246374e3)
(k 8 27 0x17e27c2cccf2521ae23a929563142ccb72b623e41c628b754c495431254eca790b0be95329e294aa9132cc5c889a465e43e8d111a2846a8dd3a42226890b24a868898bf1bc4148e9252a650c6a94e14e8b828687a2e172a08d129e4946b99608e99265923226123494d71a227d1910f10d17e9d8979ae23291891a6e1623150b027d0b44491887a4a32c528c119e2fc5c95621eac88c9432aa26c5395927a2e46b95324a2fd5b0b311d274b090d19e23a8788897e3242b8b944c2fcd512f3a4c31372464146e9c62466d8e7)))))
(br 45
(br 213
(k 8 32 0x4ec8995926a50cb092927a2e49793121a53c8c8a7aaa2d66e874a56414375230659d24a4498bf2ee53c3a53b2462e46e90514ea08a793b36c264e30a4a1e4a48893511348c9590d276246a08ad9614644750717250c718db494122898e31ba48c294e91b68b8829230cf44c658e90b7464d1088a261a28596d1ae47c8696513d4749d95929a28e1f49899d27a5b48694d17e594bb87b2a64ec6595929257c678b75546a92f143196286988a7a1644c5c8d52b24a50f0a6a2245d7312517e2e46a935262a083d8bf13b3050510b3a4414e317f2be564b29531aa4a471a46618e7)
(k 8 40 0x33c53cc71ae5343e95914a2269889d11a584a99370b31d24c93b14e29a68874a821234953510f4bc494a0a5647c23a5fcd74641ae89a0e4a434488a1a1268b85997219e6e8639aa22664830467a2614c538bc9aa41ca994f1a25aca19411724a4bf05c9665b8689191ae41c8b94f4144ac8691919e4746e89b9d2858e7094a1e42c52887a562e43a54f20e22e316928a1a324342aca7172898d732c4d4889251314dc8f90f1ae50435d231ce2ac82857d23232414ad91721a32d1d18b05fd112a231d252868c874a62222ad99d2da2e42fd0d27a23a6a91f1191192ac888bd45c3045e953336254498b911a564648b12e626ca1a1e48d1310f172414414d125e2226b8b395617e9295f24617e898b5a6a17e44cc91d29d8628a6a3a4342dd591d24ed0b30c494554c920a374e314f0a54ecdb))
(br 101
(k 8 23 0x22e282858648862569b93d2aa2b450c9b0432e441cbf137434474858e927a2b4868b311d4dc5ca261924745992f08f17226d0b15a284958c996e36d1911335c44c53c94a3257c434a713249423ac997e17e6884d51d25e5f46895f5642fc6484194a8b88c91323a1f44c925172344468a132266da327623232495a8225e6b8020ab16e54caa92f2d636d351aa5348394111942cac89ba1a13545c6a97e21a9d8c91ae3c81f0c90d5434898e91c636c36d3b13110d4ed2921635c2cc559191865ac499071ae18686835cab44c13624cb5b26928a71c68ea1e1724d44391714a30c8990b12f434434431932fc3a5411292829d85988590f2ac5f84093a0ab64d0d04335442ca52d641c2fd17107216494b714e38d1d12521a2fc8594155460c1252865859344cc32aa5aca78b72b64ac6da3221625610d1920e142898910b321c21661ad653cc913b14744c9a94335ddb)
(br 33
(k 7 31 0x48c89949162314508ad25e21ab58ab2b654c4992b0c32cc83891a8621a858619d224a5553112326e22e509051aaa088399237420a61a321d294861883a165b88b905226374e30479662ac5c92921a37435d052321bc8b8a708ca2242c978d510b3a4949861661569190d216498918ab2dc4dc649c63c891891a766d8e71532b64aca19190cf42cb58859860c34444accf4ec30c8990b1d23d86190b2464983d90b2dc7388b9b638d0f)
(br 213
(br 60
(k 8 27 0x1a23a45c8b71ae2464aca088993620a5c8a514335cb311d17e35d1914e26a2a68791917f44c948b91aa414979172163a4c311322e374e31b639c1565f9611ae314ad9070ab44c41d0b19e1569b86b94a15623a899362264792b17223241c6ba0a20e6a82fcc34a46e8619d22161aa89a1a22e4146e9c636c7389e18a21e958dd1924149186ba324d44acb729e1662dd0b0cf1aeb591714e2461314448ea2650c979171723548592920a3a4c30d71ba30ce31b639c67)
(k 8 25 0x13118e44ca78dd20a29c68882a1a2469286e8e91494149294217a44c559ae0c55dc6b9132864c44ac6f1368c8838c532448c898b72be4ec8b8ab1725f8988b89614649e94922e17e5b91d2b2276a089daa62e49485593b434af891a0a27644cd50d74bc74986192414898dd38c1326e889a224345f9052522268c91711948c2cd5f08ba2650c4da6a1665b88e88e96633c558dd1d28588e94e22242c628aca462c289941113464445430b91132fc9b088a866a86ba5e3a4c313720e374829c61e88b9191c66d8e70ad96624a6193b0c34c49b9071ba24a52474a2623a44d0d2522da828e704d92347cb70e746439c919434ac30c8e94d11e4149d8dd42c4dc929b638d0f))
(br 135
(k 8 27 0xee35c44c8599e2dc1665ba56354a185990b24c379170ab2fc5389791d13b47c92855a464a48c95328642cc3067a4a504504b722e3542f87d04da265f85b9232e442c530de1d24c8599ae29c4ec948b0a1a23a898d52a62cc97943216618fe0b92cca993b20a50c949231ae4645b859a5624c2cd0b0b71bcb591714e29e44c91943216618ce39c4ecb68991ba59c5f93711e2b4978d524a3a48990712350c628559666ec3155b0c32dc8c8828e7246958474b31868598e2326d8e3)
(br 115
(k 1 0 0x0)
(br 109
(k 1 1 0x13b)
(br 60
(k 7 19 0x13615642ccf1d2464928559ae15644c74a4629c2942fcab1114ec5b8c125e32444d0b2d654c5c8d520a4a47498623a30c6b8dd38c35c5991919233c2ccb726a50c2dd0b12b29c8b84443a9365aca68b918a2268b90525e50c44d0b2522dc6a8e930c35ca192b38c67)
(br 30
(k 7 24 0x23caf88317e5986b8b7262434ab0bf1bc33c930cf45c4aca7088a6e50444d2323229c5c92920a246b58b722e166858d51923a4c312b38c1143787d11d2fc5b8a50b32e426c9914e4c444cd708e9aa23e6446b8d12d6888991134dc8289d96e504948b5a323243555319b21aa192f2163a4c30d73743245e8c338c7f11f24635c8c8ad18a41c5088c92344cad92b10742c4dca190b226444b317e1aa48c859291d22dcab0b3186648859ba38cc7)
(k 8 24 0xc90b335c3a46b99e0a12ccd11aa50c1f46b859a5627c5c97e17e3785fa2e1722ac930b729c1ec4d8c51724a422655a3222ea086f2a64bc358c91235ac4ed050b342cc30d71ba30ce30c50b32fc6484399e4d444d1911e27c2ccb72861568585f8de1a22ac930bf29c8b826d1926e232345231724a4868b7216414a986ba5e11a4bc64a862266a8e930c30c6e92b38c6708997e2225986f19245c858a50fa4c44c4b70b72e41725b92622650ca09172a62ac8284d943464919291aa2e42ccb70d542c4c92f1413a4c31ba24a45c62cc338c276464ac87d0966189b20a56ca992914a50cb592f20e2cc958e31ba53871889a2248c5688d1ba6b8fe2263545096b0d7276558c51d22265988caa6166a1889a62226ad92913b43483867a5610d2ad0b11f1562cc3793717e1368394f1aa8285f91332420a4d9c6374c7)))))))))))))
(br 171
(br 81
(br 115
(k 1 0 0x0)
(br 109
(k 2 2 0x43447d05)
(br 110
(k 2 3 0x474a18e9)
(br 130
(k 6 19 0x4bc6890b0b92b2234648d723a2fcc89962325b8bba523544651107b434444cf14e22235c6893b1966188e8619ae5848696d27a41c6594129e8f8e3)
(br 140
(k 7 24 0xa98a9a2e2f4ce9864a48e8a51564bc50cb90b942c56885a9e11274863ada0c948d0705b9291922e5230c742cb305f9372a66191d20e658544a39232862e5170cb29442d4f4ac252a187b2d62dc5593725e2953d0aa93d4c456c7f1650bf30ca495510e284568d148c2fd070bd31c48c4b11e53c59a2611d44cd714f1ae32d0d)
(k 8 39 0x226111534226344928ad17259c639531964a53b142644a3977286186af89f23e2268ba625f90d1622dc5e835d3721a678559171aa2e4a992923e1026ba8217230c898b742c3543144689d10e344c32524344f94d19e4bc858ad1ec2fd0714a0c5196899921074749b9951622b45c8d129e35c8f9a13125c4b097d2b226caa9411374445e8b727a33ca68a52d656c8692f5cc1925050b2cc23a678d71924a48f8a526245d2b0a13a45ac3e9172aa29ce30a890715a474638a116626c689374942be9299e1568588d1924bc7482c4cf09b31c6b8ab09d18e33c6b9291a25f88b9928886896e20e16e50d312ea4a489aa62226a82ad1321641cb90d14d523))))))
(br 69
(br 115
(k 1 0 0x0)
(br 109
(k 2 3 0x26a52925)
(br 113
(k 3 6 0x44444c929173149a8dd)
(br 137
(k 7 33 0xc305f12343c9890e1bc2b4cb2b629c30c6590735c4784793731c35c88a3e059af65ac409292ee524ad91709d2b69193b27a1ec4488d18b276564a493d0ea2049488d2acc320e2c42c4d10ab2324a8889ae23c6a8a70892e4508ad1965f86aa1a17e6e82224e92b22e5249e88f1422ccbf09932cc9)
(k 8 32 0xc717a2b48f92514f2dc3a4b91423442f4bf0b926c474c91aa12318e2f45888d1568e8409d26784ad1d4341662dc4746548c8b92f26a53cb69590de21c9d90d18a2346490f0e92ad11067a566b84d8a517235d0509191918a2dc8fb1a584ce97d17a4f44098b29e5b45c8444be94d1025fa2e56448c9911f29e948ab2d62460c73446ba6245c5c93d2529d82ac4998b1624a4bf22e35d1d0c94bc2dc5296b2a61bc598cf32c6a88b9d2276829862466e824a619192cc464a526a5343149292b474468a118e1d29d87b0b333c3a5290cf16e8684f94f19e8389592941430c166878b915a4ac1797312654cab28620c31c5f0ab23c43c6f13e2324685599e26e8690714223a829ae15a475231923750b)))))
(br 177
(br 99
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0x113)
(br 100
(k 4 7 0xc145c7194111130c8290b)
(br 63
(k 7 20 0x4644653124638c5c8a195a1f42348e9062629e90d12353444c718ad1624ad1f1131425986a9051622f43794f16683841d2320a6786a97e186284558d50b732c48c559d22328688997e2462ac6590729e33d051c60f8658a12162ac898e325253441c4c9171869188ca1a2e4354bf11d24632c558cf1c68287a36c4dc24d1714248c858b920e4a45987499619e8688997e23e0fa6b8cb15633d051c636c55)
(br 15
(k 8 27 0x2468891f2924f4948c52563a46d8e328642c8394f117284868ad8832624351910b1662c48b8e91868e891a26216284628db20a38c4c85688d48c3e90e19614e618e316644c6d8ca107414528b32e42c46a97e22229ca18858e9464598cb1c641c8f90d26e44c47889a9e4ec36c86913156464a111d2fc1ae6190b19653c678e31b6828418a117e434b91544ac858c30b348c4188ca3e4f48390d08d4dc42d3b10733c2ad4f06aa0e4346d919284434b92261b6478618ad907344658ab29e33c6d8e3414414bf18442c314ab22e2322686ba9a2323e88c9722b4b693720e22e464a127a43431474a3a26e4348e8e31d2469130db23c3449d87b20e23ca78e31b633c8ea0a2fc79)
(br 30
(k 6 15 0x8e855a222528588d22e4348f86190b1962dcbf91f1068c829d374ec4454f037a163a4868db2e448d130cb23c53c5897e0c3344464859ae2566594f23a2fc558db19e38d05)
(br 48
(k 7 27 0x4bc9590b12f1bc4195f20e0de658658be5fc32d1f29e232a18e31b615617c9b12b24638c85a760de2848697244c2848291e26230c7499e28242c918b32ce1f48397f13617c6188319e36c719430cb47c45c8c8db28418a9ba76186a785097244c36c8f0a514f2e44686594233c6d8e315682b4a21648c6b8e317230c2b48e9070fa4f486a321ae4ad4f1374ec4648f93713b32c958ab1c636c6791d414898828db262478f217a414bf)
(k 8 23 0x36c475230ab46438d0505f4ec2ad410ab27c48c7491f1c6468c30a11563146f11e142a7836d2323235c830cb2fc48c5f8ab44c20a378a117e434b911d27633c9b85988d48c6b89787e2162f97f08347c5c91311e53c4748c91328441d4d1134f44650d0d52fc30c8f8ab19653c8e8cf1b638d056942f4be8c515a4a444d0b1594942c5610e215a4649799d256135550bd50c47cb70bd5b4475351075342ad3d0e91a24688ca1a13642c8390d15633c718db23a828bf1e455))))))))
(br 63
(k 8 29 0xa197217e918879ae4bc4a5112a61869d888a6e4f4508c90c116e4ed051252b421e919663544c44da0e1064152b10b19230cab0838cf2f64ec4ca4622e9590b14e8e830d1725e43c6b8ad18241cc51ba14f2ac8891f22e42c9d88d08b95642cc33a433c5fa1a24a45c8889890d24a558d72168988e84bd0b276928e910f47c68892a1a186354a712b2cc41485a0e216a784d95a1564346a97221a41c4bd0b21c2ac6aa2619e6b99613a2f49292b29a5f49491720a374e30a721a6d8e7)
(br 27
(k 8 32 0x12504d9ae0d7494ab1062645354f27621ea1a162466793d1114dc648d522e41c9493123e3747485ca1a2168e885a2629c43460d192260ac244b715a1566a9072865f88392b0ab3a4898a71a253c33cd711e19e868b92cc4948c86ba161192626ba462e497917091a325f85ca0a0a1a224ea3e2d64ed5311910b4952927a18a8e8d511726e7498621633ca990d11a354a089d0712cc2acc515a2525c8a52aa0ee50c958a74642168e96e47c33cbf10b41c44ca09920ee6188588e94f4ac678c323e4350532c22e44cc51ba7189e90f24a6d8e7)
(k 7 30 0x4344f85e90d08e15ca98872825591f2524749885ea463a46e8106559ae628c91aa24a5c96b0869565f86889b44c2fc6b94e0bf26a5590b2268b89d9192dc4ec8e92508ca568588d0a51dc3e83d98a4c4838d51922b45b8bf1661aea1864a2615a42d0d0ab16e464a732c13e3143b1373445c84694e24a464932b245c3e9291252fc8e82dd0b2b647c5f8a70ee6593d1373a46a8b330c186649051ba718538929726d8e7))))
(br 189
(br 99
(k 7 43 0x12b2c2554b695f2fe5cca98cb35c1669285f12a29456a6e3144189296e4ec4d8b90fa29c688bf9864c48388f28653c678d527a1968b91f15f23e718e91114a48988b898a2264835c9da222f4bf03166babe3a465a3a1868b897a561ae4f89b28623ca789e97211a48d130ab226418474a52848f8bf20e17e64a32216464354bf43435c294cb07b2acbb95b08c996a99231232764749e98641c6791f1c6828859ba2466d8e7)
(br 63
(k 8 24 0xb32fc5f4e91a24346e8b914f23a4448f88121a4646e88d13e50c4789914e4ec5f9ae1ae0889265897e3546e89944c1a295a0a1054ac3553b11d42c3450d23e102928498b326e1ec6793121c2650711954c414d728644ccb088a2e4dc3b84b1ae4749489b06f44c978cb21604fa224e858972216878572a62169d89916e2fc659060cb4646291a0b917f474678a542c9191714e2649e953222314ab0cb3246a8979d213735d0530c29a50cc322e5946b93525647ca48a120e29c659292264146e9c62466d8e7)
(br 33
(k 8 33 0x24623242c5c8a484aa4617a8c8b90fa618a119e23a53c92a626b8629061ae478a727a23248d2b05691918212c4d8c313e5596b1252e46895327a4c44796632442d072523548f83c89f0ee234378d524620c8f92b14e33ce922e3744449e8d123e41ca99251863546297e1724c46a9530fa45d0d286186136538bf2223544648796617e8691f11e37464a2611753c6196e0a74748c8d10e945c5088316650c958570ee44c5c92923e23c23cc90ab2dc2dcbf15a21e679611aa22e464354a71a2869070930c34ec2e52b20e2fc8c91f414cb0889563248288f1ba7188f92525e6d8e7)
(k 8 45 0x91a225589d1022644490719e54c4688f14a4ec4f89514220c4d8c127a4c4a191f1612d64ecac9312469588598a23a74859919344948b91aa3245b86b9ba2328681566ba225f8a70b945c3a4a79432d647c464a70fa344a692511d2dc678d50cf1aa868298d51669b88c9922fc8399611d42c3052b19e5dcad92320e47c6e8d14142cc8b8a724a2646ba261122aa494a49ae2163e94d12f2742944c89328e53444a3a23aaf8448de5644dc8ca464f42ad3112354c11288a7621e94891859a1e4444649d0de2c51310b27c48c3593b1564f4658b72fc05f45c60a4a5c8d51371966488586ba46828979d233cc30c913e23c6e9c621e6d8e7))))
(br 33
(br 225
(k 8 33 0x9192b19e2e4a993127a41c6494326e3549491f14137474885a1a10d33c7d09b1ae2e46e93134423d171232fc5385fa2615943417a6b8ad21a4a44753718a5ad0b0bd44c2f4b911e1a25b8c92cc1366b8d12568286291d30a5643b9370a51e4919531254ec4a88ca625346887d0ae17a5c93d22e2328292923e0a71e51311323444cc91232d65f8d510b1567498623215685855a762ce9b841a5626e5988e8d123e5b83b9922fca1859a2623a478948e92e430d610e935442c2dc244ab45c68a1a2762e45392b41c24c42cc320e56cb9a0a21e5699619245c9b9051ba7189592f2466d8e7)
(br 115
(k 1 0 0x0)
(br 109
(k 2 2 0x52905)
(br 135
(k 7 40 0xc3474c18dd1a25545692f2929b9972ca234af9472b620c498d52c253c83861a62166898599d26244ed3d10b4148f8535254ac4ac74a52262918bf0d550c1ae6189329e4a4539611722fcd195322650c958c946442c51cc327648c95a6a19642c9d91d25e3146a91117e48c748871ba8b86193b2465b895943226868e3)
(k 8 28 0x2ac2cc2ccab2c2294889352d63450b13744c6a8b911d434468c90bf4646e8558d71bc4342ad0b24c5386ea0a1ba8b84c4ab10b3145f8c923244c468d51d2618618c920a45c6a91f17244c8688297e50c748508a521a58456a3265865865a164644f8b124644c8890d15a375290cb2165b8568c91ba414e304d9111d26188e9112cc30d0510532c2e46491d29a37444cb34a444d0d123186678678b350c4742ad251964a47491321a4146e9652325545652f12f654a9895a8e1564948c88d192294b29052aa2f4a68d11962e49792350414d430cf15630d3b0cb19e8ba161054ec6791d4d432c9190b2dc44c6b8dd38c79)))))
(br 115
(k 1 0 0x0)
(br 109
(k 2 2 0x2e42e505)
(br 99
(k 7 27 0x558e30ab2cc658e91252268c889b2a186aa889ad6142688a50a11a2468688fa1368388c94e232a783a4ab25e5ccbb87d1962944d93d29e50c8f93120e3442ad3b106a08558a511a8b855a1a2525c8598bd2fc35c658ab1aa4348394f2b633c71a0a22224a2644d8a729e4f4988c32ac53d1320e354718e911d45c2f4474b746438d291194345c86a8b12fc4a4a992323e56c48d2b15633c71a0a1e8a08bf1c6648dd)
(br 63
(k 8 33 0x9295626e226598812fc5c88912627ca988f1324bcad8d511148c958ad1d241c474cb16e1664650b12528447c9592332448d050b70a13a4a50d111d41c7499e23a16e5c8ab43430c658c938c38cdd1131c642c8285699629e868dd35c61446888ace2844dd1d16d5f4a492f27a23e9a92b11e54c5c8d50cf43448d171233a43a4234a150433ca0a5217e32c2ccbd16e42c50a3226e4d4a69c61864ec658ab1c6828749ba21632c718a51ba6487a2161869d92b1962168e89da52354918ab08ea4a898dd0cb3a447489a1a38d0f)
(br 39
(k 8 28 0x91849a164f46591726247c958b720e584315531921f4474d510b23c324e30d11925289b858a4a508568e34a45c89e9d20d732d0d05f936254528651062e48388f1922dc9590b21a285190cb19e48c4ecc31c656d0510b1d26e84dc474e927a434899350f65585997e4ac32c6b8bf46442d050b11969886590b2dc47c899921563a494a4615650c91891a2e42ca99291962dc5c8d514a11929ce9123414648cf30c42cdd0a51ae30c5e8dd38c790898b911e324af9292e654cb319e13e9d94d11930c9292326a276465431354145b86b9531d2344a188297230c9d9231ba858499254ac50c89a1a38d0f)
(k 8 33 0x559ae32c5393129e50c9591f2aa1f46889b10641c8891316e284918b91aa16e6790d0b32265f85299219642c9191f17e828599050d742ca99230b3494b39170ab33c4949f16e3547498620a718718e937448c598929962dc748bf29e19698885a1a20a5388c9a220a5c88e929232495130b90cb16e5291345c44c9195319e4bc538b925245c6590b1921728289293e2dc6a8e930c414899c61c63a4dd0f442c8c9072264a45c8dd0b93a442d0d0b110b2f52514e2168291713121a4144485ba3e33c648bf24a658898b322e4bc8290b13e33cc30c31ae718f20c316e41449a165845c94f2b654c9e93120e32c35d3b1ba47c495131054ac4146e953222948658b33a44954308ea1614a618c915a2f45f8b71724ad190cf25650c59a1a38d0f)))))))))))
(br 168
(br 110
(k 4 13 0x50c2e65051d286959231c623a4c91f20a344898e9)
(br 142
(k 8 27 0x2ea658d72d620e5996d0b325e32c5398e19e62c539734ac5e91729a4c435cc319d2044c4ab0cb464888156918bda2232cc72e656d2510f2b245cc50bf20e4785b4ad88f2ce5fc8f93129254cc12f227c628b119e2cc88925232868295194a431cc392b2be0ab4ac98a8e3165088f22e234648c592b19626453a525f44951f21a4eca9907135445130a52464342949b29a5fc9792926a4442850f28e1969884591126245cc91566a84ac57cd7196929290d754c5050722e4eca68d521a85898911252234958a4a46718e7)
(br 134
(k 6 22 0x116678d50cf1aa2249895b39a618d10b2a7632cb39592d62acad9532be8b88ba5629e85888a4a22e22ea1b222524c51912b24aaa88b9424f416216e608a11aa24c55a764a4ac8cf20e46459a0a1726d8e7)
(br 94
(k 7 25 0x1232220c316617e6b8ad48cb094f0ce97e67937222222b6a4a2dc44cc1088a4aa6887a5e22646891a761652e4db1aa2aa718495110ab2828c8cf3a429e29e9292301d9aeb19131aa55892a6a24aa685ca524ec4c87d42c1ae8ca0a119444c9)
(k 8 31 0x20a48d1917e6346498935a3e87510226436d1f256524588e31aa3a4ce959031d4d5052527614623e619492e259cad95929e2cc18691a5e2768b8ab1374945c8c50c750c33d2b12322e6d8e914f464738619193253d1232da42c6485d20a45c7192f29e564558db07198a5553b14a3a492a221c65b531123165444565251c62ac5c8b144c0c33368f94122e9e88918a4ac4bcaa9b62469294f2622468990b1aa44471a6a2264eca493126a39c829254a424697885986232a189aa766b44d54d33a2dabe882a9244c5346da2220a948a09aa4c47180a529142354d699d13130a2c46a91f27633d6d3a48d063a4a564a693b2525f48f88d20e2944a4929231232b241d0b4444a4e904528465889a324c46287d16e09792335c5f8d6a6e1f4c89312864a52533a5b4be96519641c9d89b14a5344699e24a35cd11292e49e89d9b639cad)))))
(br 109
(k 2 2 0x54c4f53b)
(br 113
(k 1 0 0x0)
(br 133
(k 5 18 0x30c0c52ac614bd2c253d250c1464d70ad32c29aa09721355855315b4742f5051aa15a94894a76172748dd)
(k 8 33 0x2824c49287d29a56d1114226e8e9071923745688f17e18e6589796624a5c8e70c345c27639ca68bf1966191d2dc2dcd51115842347391123a5588e917156828a694f1ce2c4a49191664150d032c9b3a4868dd29a45c6184da9e9488b8929111ce3554311e2b48e8ab2529a826c558a097253c9793532c568b117a20a678b328629c989170cf4948c8e74ac2cca68ad25e2dc47c739724746e9291d21365046b86b1a2204b587f41c4952b0b30b92dd5b2762344c4828c323a4ec3f8b72522e49595620e6a91748c47ca48d525e59ca78931564dc83882a564646e88c9d211a86aa61360ab17e5f54720e23c5c96721a584bd9552b647ca792b2da928d51d21424d4468d52aa988d128611d2f5190d53246b8e744c474618b91ba41cb094d26a5ac8b93b0c3276988d709b166638c91962dc5f92b21a39cc5)))))))))
(br 210
(br 153
(br 110
(k 7 29 0x558348bf1993142347112b26c535711752844a89d11d3245952946d3120a2468f891a5e554a4937014531534ab92917a7189192234438d6101a53138d432161a2584378c72be43cbe89522e2448e8a12b616e478c52625243b89f26e47c5f8a71ae4150d13144c568e9)
(br 115
(k 1 0 0x0)
(br 142
(br 116
(k 5 16 0x13145c4c8a72be6646a9370e231c564c50ab30c858a0a6a19667923)
(br 113
(k 5 18 0x9b82ad372a232c6498a29cad93d06f44c2f90525e4a4959351374942f48f)
(br 101
(k 8 23 0x464142ab88f26a5f82e5312ee33cad8b991e8b898a3626444c46ab208f2dd6b047aa24d4ac95f42c22e5fa422ee56c8f89d18a484465312b20e65992919e46cc905ba2e47d2f08d17e3254d09ba625f4d50c91564a442c8f31e2fc4c862a3635c678329aa5ad410c523e1475ad190c3494898d519e43444c468a6a1a4946a9194c44f44351714d3546791321619e928c926a19297aa28785b9190a096e8f92f12630c6a8c912f3125d46a8528a2a88bba16264ce859a1a234b28a88e20e24488f90d534172a6a4227a11a2aca5564434cf10d4a505)
(br 107
(k 7 23 0x9b93109aa1e2fd512fa928ac91a5c442d2125e464191614679312422b2bd9711948f91317e54c4488d1310bf2fa59487a6e23cbb94f12511aa69510c347c539133144dc62a1a19e9a82fd3117a4d5190224114c4a54442ae51ccf14a26e5c92f3224844089f1461c44697118a46446d31284294564b38bf2d6629512be5dc4787d1192cc4e891a9a56c508cf27a264518b12562e541)
(br 151
(k 3 6 0x4f4444c52b229464923)
(br 95
(k 8 25 0x5583365589b30d112a24d426ccf05f234508b9088a6e5e826cb59665b887a760c54dc5e9592424a4a887d1422e49eb16093186989aa2266489da8222615630a899771365aca884d24a4d511172284444a31314351905448b4444987b3465fc519630be5345445b9364ec545251624f45c87d1aa918a6ab64ac2dc9591945c33c598d541426c2cd59126222a796b16e51ca9814a9a5f44350f10d4944c52911356c614c927a2be8b890a56162829352465051b)
(k 8 30 0x13b444879471465048f89b362544ce97511e24c26d254c48b92b16e1ec6490b0b899d111131131494ac98a2428d95626ead9861114647908314e2f843cc32645188f0ab90d30a56c9e9532b25ac8d95f2e41568798a5b89a9621562dd4108347c10f30d13324b30c8937156594bc8990fa2e4ad93d3148d8a39514952305c88f2cc8f88b96e5285b91f21e4dc89925284236878a516e4d4b890b0f254c90957222504918c933c22e21e8685ea4a484ac98a2e4a090b2561e4648cf534264534588a123e4f4a896e4dcac94141426cd5)))))))
(br 137
(k 8 27 0x5f55f30a274ca8a51725645e9250e21566296d23219e2620d526c62a1a41cac97e1c4928bd14a131595190ab2344648719288833d6528e5645ac678bd18e13a618c914a8890729249851d5f2b256c838b914a53ca18c51925b45e91943c1aaaf8cf18e59cbd97d2a253cad90714a5645e8b929219e92a760bf33d551421112f46a9ad1422fa4ea6a17e33c9d90f26a284aa9192b41432fa86a525544949d10d2345c8ad14a5b4628a11214d48cb3a1651125e4b089d17a34446a22484ac97720e4d492856aaa0c923c65a32858a190d10d44452a2e242434928cf1314653d)
(br 107
(k 8 28 0xb126a0ad5646282426298617e4d84d8f25dca9a9a19eb286285d4c458862aa21a213113746c4ca9a23caf98a2b45291a0b32f4588ca28605113b48cca921534b098a29459865504495354444452f17d2da48d190488d14953d12341c0b14c4b1a6e29c144ab15a4bc4c93b12641caf8cf434494a10bd13a23c469550fa50c9e93538c958cb02b51b13230cbc8914dc629350678ac9660f23b94f1a227c4786890630c4a8a697221e49962032a1e30d5924625462935264344a88d22b24081663299913e1e56d18a1565346795a4d5110fa2fa444bd20e928a6a822945dd2112321e50429454cbd5dc9a8a10ad0fa3785591e1564f98520e8c89b91a14d24a4bcafada58c9d97720e24c3e8b94350b)
(br 97
(br 116
(k 2 3 0x56cce93d)
(br 113
(k 3 4 0xa68cb13d4142f511)
(br 134
(k 7 25 0x9f1560951322750553c6282c46aa9e1942452922e18cbf05887b5344e98506d2448d137216aa8245291aa5250f10513a42c629292229d84c8cf14e4bc3789d1f4354858a793b252829252e4414344b756c2e456d4f28e42cb69612aa45cc28814642fc5954f2ce4f422d530bf1bc499492a22cec78b72c2534464b2a362c40ecb98ab57c9289b91133c16e8ba1e56c43d3b08d18a26c598950de644cb17235531)
(k 8 33 0x55ca7a322a65957714a16e9a89d2a2534588b3a821bc58c8d1568284654f5b44148d9925842468da6e33c4c9311234946281233062c53116e5dc879410c65f9630aa688234a198a32429a4d96b286544bf47c0c558d1f5f45e828956262344c295111265448a32136678a6a6a11a52868a0a8881e50524a9781729ea322ac4c88112251cb09412523144693124a658d5050d6d4145ea421651921948d8b11aa6b53133a1b4af88d18a5f48295117a2329a88ca522ca90862c6591b14a3545590f1724a53153467a2e062a9a9b91733a21e4dd7d17a57ca09652aa1f45c85b4be95526e68a424f46a8c920a4d5590b69354648286f13e534658cf28256429aa7a6e32446a162da0b6a228fb0a1f4bc98b29e59c909712ca4d42fd4927a3545c88fa464bc558b5ab6294679552164a53b))))
(br 103
(k 6 31 0x4344099528627c9088d2b248cb693d18e2b45e8a51664d94f2820794c4a08a54444c49110e28443d0b1924bc8b92b26a26274905)
(br 100
(k 4 7 0x1c62948c898ada414be8bd)
(br 89
(k 6 29 0x1564a4b953ca68ad27a5044145953d2525f44889d15a2c55918a0534415492dc5090f27a4c4a895726e554a9a9e5ca1a21a9289910b2f42ad632461292e55f23e27c5f8488a518a22c9285b9a2889351c620a6d92f)
(k 8 32 0xcb09897e41c8789e9424d44792925649456936252688e902fc5e9254449b31426c9190e20a48cdb1621292dc5e8909965286d8d555432c4f4db11e54ca68951072fc4894326a484628ab1622429197d2524ac688e950443488a6e05290726c41cbf414b88912c25549793110e50c589351564dc948ad18a3443448f9432fa4d4869054447492525610f4349a8bd20a3a5171b66382c2274918bf252b290d20e314aa96e8c882a160b715659438a0a344b09491aa554a88ad23e16e9d9291624c42248b929262868bd1233a443d2514113653c8f8792421943793711f48c8688924a282a19b617a2466d98a20a27a9892946416d484564bd142275052fa58c9e90f23e2369d89d90b2864f50d0534ac6295126e242918e90d0a0a8c925262839720b748c31d3b17a314e3))))))))))
(br 171
(br 115
(k 1 0 0x0)
(br 110
(k 5 20 0x8985b51b1ae544a391f26e4bc568a34c4475232864ec859550b916e8688da0a16e688e9)
(br 107
(br 130
(k 8 26 0x24624613550d772b26194707d33c48d2f13230447d4d16b19ea788dada1828e85c96129a59cc991d2b6284a895919e9e891a5616230c5384bc91a368c95b29a2545c83b2a2558518ab1a2544418b92322c48f11b2469d88c94d17a47d11123256498918bf1822f44992b41c26c8ca1a21e47cb58a32a631c4788128e4bc4646f25626430ca71262565594d1435242ac6199e2348690732c232a789b9721569589b9325044a867a1a12668831c931628388c94115611a274c317a4d8688b910624ca192b23241c8b42c30ce3)
(br 133
(br 134
(k 4 10 0x5452519e4aca396b1a22e43e893)
(br 70
(k 3 5 0x888ad0c334450935)
(br 140
(k 6 22 0x43cbd2824743f85ea9e23c1e4b913e13e918918b920c494910d895662827cbd1b448c5294f25e4d4488651842ccad0bd29e11c418fa13a6885289f21e6084f8919562b46f0a528450d07)
(k 8 36 0x87850a6a0b3274274c28932ac2ccb9504564990fa5b448c2ac61b0a1e4479a929e5dcb694d0cf4eca38599364ad1d030aada3a4ed413325fca39632ee6a44799d31a50c9596d15abc83c8d16c42e4589822364ec5094729a24c9a8d115a4bc959432ee2ea5e5632dad38a494362c0d15657d57c5b4a695f246a882c541584544275415542ac43d1d13e4ecb697715a544478cf1821f4a197a11d5051109195627c5e8c111e63a4a54c31c5c89d13e2445e87d2e2166b69492d623c5289529a3144484450f14a608494ab2b49792b0aca1e68887a865942ac4194d2ca4eca99432e22253502cd934956114f1115b55114f24a4acc29612822745c9490faaa86586151d0f25546892f13e1b4b32b654c3e8c1102294569429b8554c188f2ac5348328e2949d95f286236b69530f25cc9191d48420ca1a0e25630d13))))
(br 80
(k 5 16 0x9a8a311e204aa99e494a389f10f5446294323e44caf919)
(br 136
(k 8 35 0x10f494bd08d4c44985f0de22ca790723e44c3f9350e250c60824c55a4a5885892a16626c639072a6224990b33444d44da322ce44c8c94329c2c46895a24617e44cab10641c598d10b131ca314326e21e9db160ab26e26cda8ad0fe5549d8629552f52320e4f89189195644ca504f8b11261864d85ea329188b2ee29c518d129e3048f93514a186a19072044ec9186897e2b4cf13524a15a9dac209526e5f8d10be2243686f28e4bc54ca70fe29aa78991025dc678c71822cc9a8a5098a6a5896108d2b41235953150c2c4528a325e8f8629232f44ed130bd4651b11319e478a68bd38c4ed0d)
(k 7 35 0x13518a54caa9473324849893748c1828e94f2ca584a695126a58c459554ec4952f0c346424c8f02ad7b11e4dc388a52262829aa1e166689711354c4aa9892da51c4f89b9622b23796109b322534aa9314848f855a5e4651b1462b44eca08832be4c4aa9192268382366191318a56c5191f2a641d1d32c23a678ab4ac44c618f21352aa8789b20e4acb291950c46c44c8398a4685593538c46d0d)))))
(br 97
(br 113
(k 5 16 0xa697b2fe44ca3a224f4af93125205ea225588327a57c7f12345c5b9431374d42dd05)
(br 116
(k 6 24 0xa084751111d304988d14dcb99212524bc3687d27a07f2525588c8f21f46887118a1b42fa2e0b342d550c11322245c88b1664843687d2aa5fccb14126c20d430c52349d853d1944c46d1f085a6eaf8cf)
(br 137
(k 8 33 0x24611922ea192518a54c3d9512b65ac558cb2365f85f5255242fd9f0c51bc4458f0bda5262cb091b57c262889174ec2fca199d18e63ca49314844654f17f42c4656d00ea5f8ab5958d2ea674b69612a208a8d93b1321f4b590b196564a797d2926146095f2429b88889896d0fa294659172b221ca490b2be4e9920aa923444bf13257ca78cb2b6294609492344951f09d11924a53c4c95945d3d05f91914a29c468cb4a50f15535418a29428a622ccbe89932611a658125564499532768d8b94c49e929326264658ca24446cc293b13228c8f8a52c4859511312a628c9b94931214ab88bd29e8c84dcc532a5d44d8bd0f65fcb39732f65ac8594f2fa4848f95124a51d1108935443c20d193042ac274c51192fc888d518e6482e5312ca31ca98b2a6e5652312356d1d)
(br 157
(k 5 18 0x48d412624843c91b31450d550892f4589352162e46088599e4bcaf929)
(br 140
(k 7 30 0x2525287b1123049092526a10e65841a7a20a4f94707d4bc40853ca545c46cbd0bd1948798509e9069888f8de0b942cab13114a6488b89d21e46caa96b30a4dc9296d1665f865aa616662845cb724a4bca18b318a91826246cb6aca2045e93a4946495337a5d4828952fa1544890b16d53c5298518288848c67cab30628c59cc10f231c829535045b9712a218c4496d2ca4d42cccb14151ca78a50c14a49e9310bf47c53d1725e29d1d)
(k 8 30 0x18a5551b0c61ac4d8b2a864a4978cb2b61f49e875059a4629caa93708b444b595b1431172c63144d9212b2a0894a1e4d4b59731122ccaa93716b1590f28b88da1e2e43ea4613146d1d2fc09f2fd172465b45e93723a444cf09924632c5e91119429c6f25e16623a5c8c11021945887919628c5ea1613732c2042e51d25e58418d172eea08bd1625ac565111b148c504a712322e474bf05dd5b505470c521e9888ba5222e9e84ca6a55a4a29a306aa95f1961acb994725e674678c72b6594445232345944452354c64905026cafa469b995092ac69a9772c24bc9e897a9e1aa46d4314d62c5055b15b27a4bc608b31a24754918b0954455311d5b4306324b997f2ee31cb6a9a3548e88d935292304b99612da3550f2a257c3e93d17256c92a6220a54cb58b3262474af92f32c236a793d1065f49b9732be56ca98a1aee9089894345d1f))))))
(br 137
(k 8 27 0xab08e97e5e9432c21569888ea5223a25263a4a17aaa82b8f617e5888e88f1824685f9251561e49b0bf24a644b08c116250c9895522e5c8444b12aa53c4789d18a22c8c89b0fa29c830bf43457c9911918e8586394214e14e4985397251c4394307d45c2ad4f2b6262918992163a4d514f0932fc3795524a878918889665288e8b34f422c2fd4f3241828c8a70c92cc53d0b2864ec3250f10b4dc14e8c93721e9884897e252474d50d52768386aa1a494cb0ab246324e30e9232444d1)
(br 142
(br 116
(k 7 30 0x29c6081fcb30cb09b21c908aca6e56c408a52d659d0f2aca993b25617c9791f10b14e418a310b27c43ccf032966838264ab2323c85591a18229e5591f13e28c838bd28221c6f0a0a1e918a09311624843189d14a1e49a8cf44418a658fa20e464c7053cc113a54c388650f220c62a3228c4f9212b247c3e95f0cb504588bd1721b517)
(br 143
(k 5 14 0xb197e9184d96e2c4528b920a2846a94f14e45c414cb)
(br 101
(k 8 29 0x23c306509632a65cc628932be41c9090d2f28596b0fa1566a89597e22c53867a2e14e4684d49ea1e5b88394d2a24bc9e9291173050512b24a35a83a6216606790624c59a4a2dd0b0b331433d3d0cf4c4518bf2a6234828d55045048288d0c628c4151719e354988a0a0e438678379722cc5b92f22e4d48794a2564dc9a8a79172d62dca08b328e13542d77136558c196321c21647aa6252b882ac518b342c829422b65f93d25e41c98a322524ac8d87d14154c838c516e2be5988d92943cc9)
(k 8 22 0x18a43c18a63a1623242c479564d49493d10728418a929074ac5050525e12942ca093725e41d4f11126e868a79aa06f20a858a796e20a2dc9e9254351b1071925449a94725656c5b92f22248c4189d04da364350f25223c5599e2821252dcc54ec3148291905ca3295a2e082a564a49b89f17a50492a32282838838fa2466790f092a469d8c91623544150d09b05c8fa23d4107d53c65d250de2ac435171894ac9493546cbf17b0b746cac95126a5cc9892517a294a095f0bf41c45cc525e14c5990f0bf444a7))))
(br 100
(k 4 11 0x5292b20a658be94d38cb59491322fc6290b)
(br 92
(k 7 27 0x5b8c7344a08a729e57c9b882a522ac8b95517d35450c8da3e196928bd10731453ce912b23686843d2b24a5049b9b621e41523092a3632c44882a0e2c4bf057c5b9b68d86917a4dca8882a5654c41cc717e35436d1721648c928b118a24a558224db43418285a523a53b0748d114a51cb1a1e434918db2cc3543550d1293a531065a164f4bb82e285aee4c49b8c717e714b1a86224839472a648d19)
(k 8 28 0x1423549791713e29c29429cdb25e5b9291352fca0827ca514e8d8b117a26e56843ca0a7a8386da2249416d4150d2225586d98a12926e60caa94132c8690742c21a658db21c1964d88d97e4948586f13e4bc8b8ab28c41d5310538c18a495071b64147191748c26ce90234d1444748468e94a421e23ca68890f28d8c715632ca5048c9b2dd1f1231d22fcb1125282314a19612a632cb2a0e2829e8748fa2846a843d171aa49483a421234852b02b5172be3144597928e50d0f24a54c688a30f227c8d88710f2845893715f444444cf43448ce34c414a1a51720e43431a4351b4445092b17e48d19)))))))))
(br 168
(br 177
(k 8 35 0x3529b95f4342c294a1e4bc4c49a8bd282958be93d3a44c5191192944645cd0f4741726588ea5683818a9d8a311e56c638ab23e46498a3a45c534c33242764a45e8c916e5246795b14a57cc796730c8c92f26a54c5089928245ca78ab20e5650506593525e8292b35c4948689d98a2cc648ad20e475111ce23a6e88e8c91ae46441c97a0a4dc535290a34ec1ae92a223165ac628a0a9a26e8895b22e618d50b93a4264dd48c24ac693133a5b44dd110ab46448cbf03e99e45d0d1194ac444d727a37445cc910d0c51ba6397d1494a49891914e54c8b8c92228e8838474991a26789b9d24648f99639d1309913d414325172aa29ce3063d2b20ea094f186554be99d2e657cb89851aa5845352f29229a9191707d3445f54314d2b42b5351250d75b51111a3a420e91a262326486ba0a2824ad3b129434434dd1ce85822e9d96143c4ed2321a4148891929e39cdb)
(br 201
(br 115
(k 1 0 0x0)
(br 110
(k 3 5 0x14d216474828e9)
(br 130
(k 7 25 0x4dc13b35cc311e8f8b119e196529070bf28c9492f13d48c1bc52a1611a434d11073241968e91f27a504978d12842469b95619619661a6a14a50cb6a321422fc8688920e2ac6796753c50c8e94f2cc34483ab20cb4f4419591362ac4694d28e6549b935252294b09c618248cdb)
(br 140
(k 6 22 0x2da4f4be88112b15aa191117a2562e451ccb2924f4989074742f4d70c3156858a38598c30f6224529210de61d6b2864f4bb9072ce56c5ad232e228e8591126e898db)
(k 8 28 0xa6a825949a892a3a5aca795f18a444b988d16d36c24a6b8e92d65949e91d22e618d11c628250c6a8cf1a22244d8d72e64dc5997e2222225f90b286898858889952d642ca191f2da4f492a263443e8a114f5049daaa17e988354748d728e4bc9ba822c4569732ca50c859252aa2346d8e32268388f9532da354ac92f2f22644754f1534eca192b2162f22769ea820ab555113243244691d4a4344156678a531e27caf92f31ca694110247c345292a647471892a6223e5c8d516e16b44c8e95326e354718b725e234c30c335c2b42ad252b2594a691d2fa29474a221726d857d2525254c4f96b1aa2244a94d0fa2dca19071a2858838aaa2242cc948c42c5c4b296b21657d13060a225ac8395531256c3e8cb172594a692b2529d977125474988b722e36d0d)))))
(br 135
(br 109
(k 4 10 0x8316129483ae648c97a7624c598e3)
(br 113
(k 1 0 0x0)
(br 57
(k 8 29 0xa51532cd2317229c494ab13258494937098a3e4453b13b14e2ac4ca1a10d29cd510d24c156929364642a68b8d51ce35c4da5623c48cad0c715648ce90b32568389292b27647c2845689b4349a8528c3414648a792946433ca6a3a14a29c4d93d28261495a0e286598d732c17a8e8991a23145389b172594529372a65f49d88f11a24a838cb2c22525b4a98cf3a456c9daaa2528691914232473a263745045693529a29e56521092b42888a52524148e91912f26abb88e97748c9d8d51ba3a50b)
(br 237
(br 45
(k 8 29 0xd714312548c688cf1aa464c30de21ca38b9a6e1665b87720e16ead88f0b34ac8b8a70b72565f8ad92b32c32c95a9e2462fc558e91ba498e7094a4a29c5f8c320e3245b5432565844ed6b10d59c73a2623a53cac93b1ba39c74a1614f2e46e8559ae2cc325311322168e85886795624a6b8bd1924ec4788b29e899170b3226474bf11329c4345c8d13162766292315645c85860a3254cac854d2944c5f8d530c30c5992b22620e8e89497e50c8b9051aa5dccb1cedb86883296615a5591d0d7504a7849a762e46284191e20e438c913e3542ac568b32fc8b8a716e26e1829d9130bf4949785faee354ac98624a4a4749172ee44c86883a3a414cb1cecf86793b0b31d241d130d742c8688f2862e46484d96e16e48c64a563548b89291d2fc5389d90d16e3445989b0d148c8c89ba16264a992f2b244cc31252562cc7491323a4348299639d87)
(br 115
(k 1 0 0x0)
(br 39
(k 7 19 0x5593123a598bd11a2b4588c52462762e4b70e944c44cc909b1662ac6b8ad2225f89d8d722642cc30b319644d070b31ae2f46588d15a2c46292310b2762e4b70bd44c44cc91232262ac6b9112fc54c21d1327633c4650b1aa534c36dc47c9d8e924a3545590d2b64ac5f8989361d2a985f50b35c898a690b20e4bd1d0d119e3a52361c2dcdd)
(br 42
(k 6 25 0x32c7493517a3148f92521a4642e4b31364448e87d20a3248989f1131362ccbf0e92ac15a5e8b922632cd710b1d2438444a52464746790d2ee2dc6a95930c2cc6591341c2dcdd)
(br 27
(k 8 22 0x23a2165b92b17e20e8989f0e92ac60c899ae2324ac8990d20abc89594e1ae26c528b915a6582954f45c2ac5b90e2be42c9d8b728e32c5ad132a64bc6a9861a23746288723a4dc478d717e41c8f97322617220a6b91d0c944c8696617e4f8b590b24c44ca70ad2564ec4d91d1ae44ccb13b1ae44c858d530dc30d71661665c88997e1624c89f12b29c2fcc51aa45c6485f8d720a4bc629a24ec50cb70b727626c8e8d722665845d430bf4ec9191330d9f06505f13621cb91ba28430d130d71dc2dc9f14e434478a79254ac44c2dcc32fc2dc810c33541ae8688f17256c9591315a658444d71864bc678b72ad87)
(k 8 23 0x4d91d15635c345232564642ad1321637456889a0e19e748528cb1d233c2dd1d11d1a4494ab0b721c49432d3b22642cc30d51ba294508d10823e84ed0d1ba8286189aa4a41c6591d18a44cd71b415a858cf0c33145f8a72b253c74a2216642c6b8ad0c62f44691d1ba324898468dd20a284a70d73142dcb124627c24c5997e1723a46b95616644c4f8b726c44c6b8b721a45c8713b19635c50d0b246344a99192b22d6899862163a43a5132c24ec6e90717e50c4a52b1133243754d2aa1ae9a8d50e944442d0512b226868ac91d2a64ec868d519644cc36dc2b))))))
(br 207
(k 7 19 0xcf23e9d9592da4c48c8459d253c6e90714f1234c48e90d2cc2cd2b08e9164355b1ce22e1226a846a3a17e6789d9322b42e52b1562cc50cc913b30c30c9b2b613b22c83a0a658618ab246414d70949d24946589499e1968e90d08b30c6491915639d131190c34945e892a3a30a888b0a9a2b2918a3aee4ec6e8d51d24150b)
(br 219
(k 8 28 0x8b94723e4dca98b114a4bc8693b1aa30c6b93d26a324838cf11f15688898a4644c23e9d94f2b62cca990b2324f4838cf17e44d1d1653a46e885a0a39c2464589798635cad86ba5611c738958a51a224c6e90723e5b82ad2308b2dc4790727a4dc9593612322c988d70c626c4952b21a5984acb3464534828d714a5548691729e5b46e8458c32ccad88f2d64ac73a86043192e18a5252474619352562866b8528b74144149b32c494838ab091916618e911d464648e744c16654ca18b11862f44690535c5c93b08d32c4951d0d748ca688e9ba35474a160c86a84948b48c8393713b3a4a79190ab1ce958958c335c4148892325639d431ba252474958c91aa39c8ba62052a5e4f44ed291324646488647422cc30b6116ad9352561564d8679ae1824f4a69772b65641585b2f245c68a0a6586092323a41c568e91ce8989a92f26e2e69593b16b276c1845ab650c235852a62328892329a3746a8e942c55)
(br 231
(br 12
(k 8 21 0xc30c347c22cd70ee23c838a70934ac18645830c8b29e9d9071264184714f2762fcb716b2462dca3ae6116388a6898a4651c839372564d8a992323a51ca78c321a5988691d1aead8648e74644f49294f20a464868dd1ae56c958e750c4a422d3b26a1068e8599862329586793625e6b86194314e24c599774145699626250c9e93519617a929191252b64eca98cf1828e90d2c241c648e744c2b48c91120a4742544748b4944449297a24a7492329a3750b)
(br 42
(k 7 20 0x4ac9d8569ae53cbf891a2215639d2508fa461169587b2fe4185248b24649860888a464949b061a4a5848893b2d623ca7ae621a19e92ab61166a8599d23742cd0708b1ae116598930f653c8c8dd21a56c958e750c0d1234a52522e4828c912246422d0d08b35c24d1d08b30a618ad32c116749252da54c9e97d26a32c678dd23a41c70cc921a39d13094a4a4dc3e86b93b17256cad17761435cbd0b93a49194d1ba4150b)
(k 8 25 0x10b1a23246294d1ba47c899071aa50c9d9111d24148689d90b23254c5391f19218a468bf226618e712523a4345b892a162b4cb09db1e65cc19172fe59c9b873a562569787494d57c4dc959ae246bb8dd20e2562624749495326ec5966246a38738c1916a78458b356c2b2928d719241422cb3232434ad94f25637473a8622e33c484d5091434294c908b26c2ad1d1c330c50cd7045a7630c68a0a6586193115b1968e8dd0a133cb090d15a27aa190708b32473a261961166b82b0b654c618929723443547d0c32f49194d1d237482a161b83d)))
(br 21
(k 1 0 0x0)
(br 12
(k 8 23 0xa690d24a24a39d2b0e723c39d7f08b3544752f13134454d1912611633ce91ba23a838ac861a7653c958dd1cea1848c8b23a39d5b12b0619169d9192866b8354b908b29422d1d10526c4745b0a719e618528c326431c5c9ae2b45584148b2cc4bc598d54accb13b2a64ac9b94727a4d46589499e17a8e8c52863744f51915a434b090719239d130bd29a56470c959591264bc2ac430fa534b99532863864dccf162234829ae2fa464c31292328e86ba761ae918929d23750b)
(br 42
(k 7 24 0x18a928619252221829da3e24a688a6a1a17a8c8918459866b89d92b24c22cd510d2b253c9892b50c2cce91ba1668388388b9431aa868ad15660c5c95913b4c4a385b26e20e978529d21269a91924a1869488696625e2cc4ecd54accb0aa9d232c6793d26a5b49290d232474648c31ce89822cad11a534889052321725e84a5254742cce92463750b)
(k 8 22 0xde5646e90726244c2ad4f1aa216498d12d645c5382e50b2dc9d8e920a43424a6b90d18a3448c91330c0c624c9a92f26e50c8392b19e9d90b2263a4475191293245688e9132942765592b142354568772e442cd732c738458d10bf434928459d24bc8c8dd20e4ac7384aca993762cb308b0619169d9ae166a3873859916a7848c8b1ae39d5b074ab230c868d723253c958e71baa187485c9aa434488ab26a4945984599e16c295190a532422d1d136116618a19ae28222c5293d25e33cbb95920e3450532c2f46b8bf27a4d4658cf24a2c48691905e9168e8c909930c73a262ce31632cb996153c415372d6182a98d525e1aea184dcd74ec4643452530c4954d08b3a4918dd42c37)))))))))))
(br 195
(br 115
(k 1 0 0x0)
(br 81
(br 30
(k 7 26 0x196324918b30cb30c5b87d13629c4d4d105999e5049d92b2c229c478c513632c831aa4a42cce912336c2ace31251565c8888b31c632c9592535c27a5c9131ae50883917125444bf0b915642c2fd1355444c8592923a45d0d0b91132fc2fcc30ca2049b90d0b72846d8d746420e6589da1a48c858e31b62cc5ea0a14e3a4dd)
(br 42
(k 7 19 0x10b11347492885a2224a5f91f26235430d172e6282749290c938c2ac4851711a2f435d111aa1567492f23e18a64a46186534afa1a17e2522f4c91428c82253b0f633ca995923a41c9190b16638d050a71d26e8a78a119e23c4f9592fe4449292f1c6464db)
(br 45
(k 7 24 0x17a898d72624ac838989074742ad0b1112b44747d11d234324a11074bc6a892a2e26eb98839d2192718a09070cf3a4958b323a2e48f8889ae1a2978c948c554355372162350d0b717e23a45cc9222434568bd0de2846ba321354eca7923166284858e34142fc538e9374464db)
(k 8 21 0xa119e2fc6a91729a2946b91109b31e918a092b2ac1bc4190b57c30cc91c61ae48c32d0b16638d051291562fcaa9071232e445c41abe26e868618a1464284558bf1668285f8a53244dce310d2264ac648e34c59f0e93742e4648bf11d4645b8ab11d33c1569d8c915a3454d04da0e91883ab22cc3448e9372aa57d3112b2226b8598c723e2f4558c919629c8c867917117324bf1ae898978e9374324e31231662ac48c598bd33c44cbf1ae166828554bf2324dccb10523e48c558e923227c8598617e2cc899921d26e86e9c60f8e610d0e6276a783e6d8418ab216216648cb1aa22e5f885aaa20e9b891891a4a54c5290b4447185e9d21172fc859131f42268e91728442c8995a0d54443d8b72b641c958b923a45c85a1a1922cc4a4bf05b9062cc7d21a2b45e8a11ae8c8868a52323446b8ab09538c9188d0cb42c598a14142e4538e93742469d90536c37))))
(br 57
(k 8 28 0xb72568e8b926a4945f8a0a2e0b12e50b252226aa8c5113344b989da6e47c15a858a135c4946291f20e32444d374441968f98622232ce911338c2226b90723a4f4a493b22e4ac33c4694322289871a3e22647ce925e9186792523a2263a51714e53c61a6224a23ca68d5136222a195b19641c4a50b16e4ac8ba1a083a16b688591147453861a1a262aa88ea4a2269e85c92626c2dcad14327c30cbd0c335d1916b0b135a868cf20e27c4d8932c246452850a1623c948659a248cac84a86f1ae584e316626e55a0a21a48ca790b2263a4dd1052464dc598e323253cdb)
(br 69
(br 42
(k 6 15 0xe92162ac5550d24a1a294868a0a18664861a3238c26c61883996464869292168e84954327623c6592b26238cd70c31562fc8e91914211a6490d44c3a4dd1232824dc438931c6464db)
(br 27
(k 6 17 0xc315645c50cbf1962842049b21619634455a0a1294c5190ab2322fc9892b35c414e305ba62648a993110748c9590d1054642950b47417a5f888992186918a144c3a4dd10713b4dcdb)
(br 110
(k 1 1 0xe9)
(br 39
(k 6 17 0x718a1ab244c4448993b32444d6d11353c38c89a6241c36ca113b11a9b8899371c62cc9b0db2e42acd71172225f8658bf2be8685c8bf17a196648a11b68c89d8859ae4749188f1b638d05)
(k 8 22 0xd513b36c6583ba162dc3288711a2f4475051c633c234c311323a6481bd0535c30c658d5166414bf1231b630c48d131c62dcab13b2464c447d130ab1aa29c65abe14aa796d2821565c85b9371f44849b9421b6928658c91c68e8679362166b86a8b320e33cbf0ab0cf2fcafa1a10217e3248f21a2e43792f14236d190e327633ca78db2168285c8db0cb474598e311f30c48c61a26142235310b31962dcc910b12344c9b0c335c45c8889b19e5f85f8cf2be8685b85299230c4d88721627c6b86f25e2846da3218635c9d92314e36c71a0a0c844d231863143151d0e22dc92889a621a2859070b71f44848991d28442c48d1326c23c36d1f2e42acd70b322e41c4d8cf2fc17e9b8db43430c294c923a27c6b86f25e2846da3229e1ae858e327636d0567c5b)))))
(k 7 27 0x2be56c9889b16e50c8e8d12aa26e858c923e26e8389b99622259888a5e2226a8a99412768b894ae6242444e913738c33c47cd717241c6a8e91252cc978c91c69184dcab0bf30c5991723a86886861a16196648bf0a545c4f93d15a29c888d717a8c84d8c320e1c68e8bf13532c4f55929e8288e96b14e414dd09da6e48cdb)))))
(br 110
(k 5 24 0xb5827a9797f2c2284458a533651c9929e9587d32a21aa1897a0a4dc8f9312262166884c9c6256538e9)
(br 115
(k 1 0 0x0)
(br 219
(br 81
(k 8 26 0x55a2622e658d526e5345b92f0bf50c30d411d238c4ecdb1371d28588591d1b6294a691141c32c8889529a41ca08e33240ca6389a91a4ec4dcc312b1313a44acbf45c31cd713d2042fcb913d29aa98619114746a8db2161ae44c948b91aa42c7495612a47cc948c494959291aa36c9891d22e868528c90c332c9189292929247c9b94113e32c5696d29e2dc6497e2ccc288ea6241c5048311d0c34a47d1114342dca11b635d190c31aa1bca694122e26c3e9070c334435cb319e2dc538bd17e20eac86b9c636d05)
(br 57
(k 8 34 0x20e8988992b4dc5b91f25e2e4748d51c636c25ea791f30c2825fa2e1564449492f294142a0a7622242d1d0aa8c52925591327a50c4992b23e34433c831d22dc8388e97e1d2529290831f442c838e923e20c528d11bc6a88997238c6d826e8997e354688831d238c6d91618a3a53b18b2ee2349d98623e2fc9da2e9189292929a2dc3550723a38c48cc34c42aa899352624a445883a5638c3151128230cc90bf29a4f49d85fa4a2846a91d22e4c495a1a1861568e90d2a648cc290712320e6b89197e4f445c61a862da4753108b24a15a444988cb0cb5cd77216345131b68c89e8d705e9ae8c8a713d38c464952522168688e94a2846d89791f1c630c5590b2464a53b13d23a2855913723c53c29cd734505)
(br 69
(br 42
(k 6 16 0x42c42d37494659551aa36c354e32624a44a4e911d41c44c619311a24943e8b91112fc64888a3a22685a4621625288a1a23a2528992317235cc293120e36d190d52765346790711d48cac8db09538d05)
(br 207
(k 8 21 0x264ac892a3a44c5c8a108f1425286f1561d29a86490e24a2fc8291126c2b4688e924644d0b125226b68718bf19e4acaa9ae20a2f44f8d717e32426cb730a36d190d519238d310c917a264529291a22848290b1c63a48d0b91c61c66b88ca6243426c2acd742c444858e34742ac499171ae30c85a2636c3a4558c92269d849471a22354689070bf26c658db0c942c2ace90e92844ad0d0bf24635c9889f29e41c6da3227a1b69d8d711d38cb6a0a0c8ce1b638c558c51722dc858d113141c3247d13728444d2508d1424d8719ae113444bf15f43442c45d312262fc44cb315b53c838db46450c719232b24ec6da0a2d86a9130ca1864d86f10529441830cbf2e42fcab12b32444c2ad2330a41d1911323228464a6229e2acdb0a52264c4e305f96644ca18e335c43)
(k 8 27 0x1191562c45e8872a624c4f8e921a29c9b91116623446491a3a33c9886d9962468985c9132a64d48897e27682885913324474e313712544c8b90b196344a08e920a38c44d1930c494868ad13b444828cb2264c4838e335c23a55823cab2e42dd3b0fa216354a119e226988cb11d22654c9a9112fc2dc439922768288b93138c26c5c94f36c57c8c91d25e3543d889a4a4d44355507b53460d0511d232a088c885a4a5e8989c63a4c30830ab4946591318546433cbf2622b4838e335c19)))
(br 45
(br 237
(k 7 20 0xac888a2626e5f8c91074ec8f8659724c46a93d15f1968b8559252568e8899d226e6d89b9c61564bc2accf1d21f444cb911a1d2688b70b341c8b86f1aa36c648e348c30c4dccf23a4c4bb95b20e2dc6a92b29a36d0d08b8cb2ac4dcc32621922ac8e91e1065c8bf0a713730ca7a2636d1910b13730c41d3b2462cc50ce32b236d05)
(k 8 24 0x6389b11333c8e8b30ab2e424d3113b1aa504830cf3244746784c9922accb13b36c7184d9171725f86590b1a236c5fa0a10b4dc6591314e5f4989611134ac48cb910541c44d0d1c66b88890d08d3148987d1aa2e45f8859963a42fd3110520c57ce30650725044694d0f6649860a1504c88ab13b5548393713b36c7189d9171a23a46d9411ae30c8f8b924a9185092b43430c6b91330a434bb93d2861865c86ba46192988db46435c9194f2864747193b1b682b3e28242c6d8c319253c98913156444b08a0aaa62cb99291c614236d371415f41d2898c30ad23430cd70b31f468868a622e5231174342f45291d1121f4508c917e48c599071724c46da321865345e8bf14e4f48f92316650c718db4145511311122e5f90711d3244a54114120c2fd3711a23a5085f95f434748898a0a4a41caa898a7a2cc2cd0d222226c28d72468c86190b41448cdb11738c91))
(k 7 22 0x859191565346a8e923e2328388c9862329488d2761ae3a5231234444653112344c2dd0d1131964ac9186b1565f89d86898623a858859ae54c5986b91e20455a0a20a7183554122e2d65c8b31c65e49291936c2ac598e311e33c298bf2562643795520e504c9)))))
(br 81
(k 7 22 0x8ea1623e6d8e317e4c4538c31d234442c4ad13494474748e317e8b844555172344a499d2fa4d49494d22e3a45dd250834f4495311114743450b10b3252308e9172fc95894aaa8685f91d22e21c5291f25e31c4f9072da2ac6584fa1653c988a7894a3a5b894a1a14a6b8db4641ae6191914241c8588593b32c2fcb30a79866886194e2325e86191d5b4ac86b9c636d05)
(br 57
(k 8 26 0x8391315654c9585b96142c9a8d111747caa83051320e2ac5291f4442fcd718613642d370ab3a445ce31132162ac9a8e325e50c6a8ad17247c378aaa223446184187b49442d2914345c554838e34ec26ce948c2fc8990718b494ad8a71172ac9ba6225633c659372168688e89b92f42c2ad2b13617a6b8bf10722ebb9852861929885985e94f2fc92a268c84353b28626c2cd2326a5046193713d0c34ed1f12323a8c88384ed1d3222ace698d5acd684d2824d446b2a13742c90ada21a9485e91e196474a50a19866895906f192294e34144dc71941142464db)
(br 69
(k 7 21 0x11326e22638c67a2242c688e924a2265f82e54129a8b874a6214242c6d91d41c23e6386a97e4ec888db16e14a5598f0e921c26c9f1134c42dcc925e22e4eccf216216444988d54752315f0d54dc6d90b4345dc23d1311d4c444d3d0b343444d5b10b53c445071b68c88e93b20e42c6b89e9c636d05)
(k 8 25 0x748d72324c49491d19e24c6183a50b2ac898618e948c4650d12344426c50ccb2562ac5997e13721a6b91d26a47c2dd3b2462465f89bab282855929232126988c32266488b83e8c34149b8ad38c5ac8296526a494aa9192da6d88b9551aa2946892f2822cc44d2b28642c42cb91073a441cd7155234495311b638c2846da6e25e36c6b90b17244c7484ca0e4952313b2864ac6a93711a36c8ba1a2a65dc4f92f1172fc20cd723a18235d2b0c94c45055b0d748c6da3229e50c8686ba464ec838b308f38c6da0a0c34dc85889a3a3549588ea524c46889ba4a2624ed171213a44dce312523a4448b8e90b941c6a8c91c6918678cb14330c8ba1a2da1968e8d711d30c4acbf05f98653d1346448c7189b8619966b89da822466895929e8289d93723248cdb76c5b)))))))))))
(br 144
(br 110
(k 1 0 0x0)
(br 189
(br 42
(k 8 40 0x2da4d93d13e294a98b123e2f4294d525e4d4889170b6a1e4dcdb2b60db2e4a9aee21e15a95ab221a8588898a2cc838871d249436d230b15542dcd10b716633c9293713631486a622b24ec3d93710e1949293d13e554288a12622647d0d150443c7489b99e29a225050ab48c32cc512b5048ba3a0b9434839112464c4589351665f84797f24a718b59172825b4b095523e2fc7188918a6489a90521a2f443a3229e1663249895514a2b49b99e15c628bf17217e6a8678bf34433c88a1a49423a5996219271a2639c414b2859a3a5b44c87911a4f4589352865548891717e0f2628e7192504435190c55642e4bd0cb33c5292301a8ae2c415ca521a2165c92314e8985e9aa3a4719861564ac5f8c313733c7190724644c09f42cbd464418a108d9115b50507f11e29489935232344534c51744149b93b19e6a50d14120a284b68fa2269e8679052261328390b2e226ea096d12657c30d2f2224d51d0d14c4d7)
(br 207
(br 69
(br 115
(k 1 0 0x0)
(br 33
(k 7 22 0x33c5b8cb2625549a8c50ad2343e91311330c2e4bf0c310e648868c32ac30c92a6e0a530c5f89f1928c89d8cf20e354a19132564c49b0b717e30c558e948c2ac8f9c629a2e4db08c852a165551b12647c9e86193625e9594d19650cac91314333c8e8c52621a283885a4a38cd7)
(br 45
(k 7 21 0x29a43453d5b1174c48e88ca26194838e90b717e2b44f8f61965385b926226232828a723a3245087b2cc2dc8c9561969588e9072563a4cf0c9186858554e916e9185c9b638c4f456d3710750c4991f2624ac30cb31072168c861a2638cd7)
(br 48
(k 8 23 0x5b90726254c4d8e910f4ec8f91722243432ca9a0a2869b8e30ab16e38d230b936c38c6b93744c2f459888a264d4588ab1ae5f8899921ae414918e30b34345b8e930c35c8290d2462b498a3217236c858b319e48c434c31c62ac45d3109b0b9564a10db4644445f50523242c5550d26a2b49e9ae32425245cbf26e48d130d719e27c988d526a3a4718b74740706f17e30c4386915a194558a12ee1565288d17d186ac95524626a9885c8a52165656d19221a30c7194126a3a51d09309322e4ec869312fc4790b44c4c430d1327a8c8959430a126c388ad98a1868c885a26494988e335c19)
(k 8 23 0x44d2308353ca68a507d284378c915a2ac46856ab243432d1d0a517247455893246324b70e921a44c4fa162224f45c98a29a2945c8db5b42dc718bf26e48c68a6210b19e878c31372ac6295f2aa2fcd70cb1ae4346da3226230c45d1d0d75045c91f11e3248c91326e19223445d190cf2846b84753c48c8c9051424dc648db0de978918cf1862ac6b8db192af8619132764c46b8cf2fc0cf30c8311a16e4c89f12a3145688996238c6d8479660d532c6285899e5086b92b23238c6d8e916e558718a50fa254c90c31ae3248992521a444b693115a5f83233879)))))
(br 63
(br 115
(k 1 0 0x0)
(br 30
(k 7 23 0x6193b14a3148391f26a4f450885a824947495526e464534959770f647c8395b2fc91864923156435310ad1665b48e8a526e2648c8a71962851310710741464923564474619c62466d88d93728e47c628bd25644c918a117e23c4c8e324a24c8888595a32cd7)
(br 45
(k 7 28 0x7d13b534b99352521445e9231a2172af88f10e4dc504a504d21a30c949af26e56cc293517a41c92a9e17ec88a6aaa2aa328ada3221a50886a7a2b44dc599432e657c24d1124638cd71232329886191a0fa48c2688cada17486861a6e24646a263242ac8988d25635c889071d245c628c916e38d1d)
(k 8 26 0x8e868a0a20e5c85c90623a328b6aaa1721951326216620cd70d721c474a10692b4505190ab20a4348d0b30c520c478d1232284568fa18664828505156324a50928bf504294c915636c494c3123142898469c61422fd3713743430ca78d721a36d1912b13621a9d94126a4dc8f89b93535c9486b94a1ae918918c34645b4504a6986688b6ab236c584e34141f082a76156a09d908e4dc949250c31bc4141bca12e42847d06f65c284650b920c65c8d0c31965f8839921b65288f1051866895510723a45d310cb1868c88d8cf21657c3d89b24630c3792510538c659ae0b11665f89b14e4ec5093744c43))))
(br 51
(k 7 26 0x1961aa24a5b8ad2564bc9a8b10cf2cd0f1563145e90d22221e858558b748c4745c8b3414718718a54dc44d1911d22664844427ca71a24949b2fc276ac891a9a5b4db1ce14a2e4558bd28644c478859960c66787124a2fc504a710b3144149b1c66b88e91310546426c5f21a314589252161564c855a5e23a5b9170ab21c378aa913246498cf1ce1aa0c28691a3244f8559c63a4c3)
(br 45
(k 7 25 0x4946a8b325e4348891722633c2dc598e9156554a513e1964388ba3223a565410b329c9d8a09311725f93714310d2dc2e53b23e46443a0a20e3a523046a766d8e704bd1b3448588597a2ac53d1d12f29c3791324a6b8e311b1ce444bb8d722e42c919430bb9ae4f8bf11b1a2678a790b2865649da5e28642c4d88717e33ccb10d216ad8898f615b434b70879113047395b49445c9e90b11a17e82a9a1362fcd51d238cc3)
(k 8 23 0x2948e90722629e679312aa4dc8c92307d3a44c4e30e92268b85397e22626cd111d50438d251292824f4958ab0c626c3a50b2ee20a8e865a7616e62887a6255489937246464b903153b4343d9772460a726d13095464464a51134743448d282324748e32b26185c9232da1f44eca722e6d89788da6e0a55b49ea3241c8f9312b20f6958859262464448f92b20e5f8ac93125653c408b911e4bc498cb50c2da6195920e1944795515a4f45e92323a4347d13718689846d0518a50ca70a1186928829c66b8e7)))))
(br 12
(br 81
(k 8 24 0xa71232e44a8e916638c629250a62fc29c9b09b2642e4d11920f623a988e930c2fc9183b15a3147188f0ca3e88e9371412e4a11054644644f4bf0a53249187d0cb354284b921a38d130832322845f8ab35c2e4838c314a38c9195910d246988c90a527a41c7493522e38d1d1054642fc6a937232314464cb162252649250d51926190d1c68985f8679422ac629191c66b8560a52e4678e316641c509230d156441d3119220e3144a4b71863a48b9351c68e86d8869868c82fcc319e19e648a51661aa9190d1c6898504cf13630c6290d2326b8b62462fc4d8cb1663145b91910d4c48e8c91c62768289b9b62ac31491919162294689411d24146498619e2fc588c314a21a5591935c5048e9131862ac5f9310db23a9b889a461626b972218e7)
(br 69
(k 7 23 0xb90cb294688bd0bd2fc18ca120e4c491826cd525254c83ab23145885295620e8585b93119e48c5f9592cc718858d1183262868e31d2618c9023d0f2dc619411d24d4918c91c68e86d8c32168c8618ad0c3192598a711e172126618b10b1324bf1c68988c90727614aa191121a44c568c526216d414a10c5474718294a9a1e1566186f11e33c4150718a44c4fa16222142829366b8e7)
(br 51
(k 8 32 0x26c43ca511d2cc568c513e2c45e91114133c988c920e4649189909b3a446474a2e20e2b4648c52622648b955246ac85ca4a34450cb98d12225dca98b119233c599252fc4ec379b639c26ce30c919615a4789b26e2fc928a71c639d13119132232a08869a22e45889babe0c6a18710ab314344bf10d26c4bc478fa232538858cb49433d131c66b823244c928891728790645c989230f633c3890d10e1dc294ab11729c5e92f11a25e6285c90d2cc29c9193617a2c45f0c51622e4414a72fc2c45f9922624f8e31d239cc3)
(br 33
(k 8 21 0x11a11a618b69314342653d0ab2f443cad1052842b4509311f44ec6d8e9294315410c321a8586588696e2945e8e916536c53cc32aa41c989230c6314b919211b2ac5990b2b224c3e8e92824ac4aca519248c8b9351c68e85e92527a435190ad0a730c4d8b307d2fc888c92164644a5170a548c30c598a12e471a261864341c655a4a2fc8c84148ca16a788294e10b4954110b20c9e8828bf1f442c26cc30cf2cc329a21064654309b11e29c378831c42c49e8e3284414a0a3a29a474b69312864643e8b919620c5098a6b8e7)
(k 8 24 0x29e2cc564d114e494a090d17e1668891911345c53c3791719e27cac8871368284d88997e9d85b9130ee2c44a89925e27c9193b42c33c21ccb24a3a4ab0cf2863a4559192162dc9309d9726d8e70cb16619424c539561561f4bf12b1bc8992535c7183d8598c525e45ca70b344c8c846a4632426cb71174947383d89523a53c6289b14e6b8538d72bec7843ca70ae1ec2dc6f1321063144d85e654928721360724a97e2324f891891a7a534948d511aa084d94133c2dc8e882a1a858378378bf4dc928d5216234bd1c63a4c3)))))
(br 33
(k 7 24 0x21a216618a526a47c434b711a2b44acc50b9344748c912b41c4ac6793626e6d87493b48c564e30c32465f85caaa18647486a621722fc61a321294dc8c92b27642c354c91174f426d1d1170d530c68a4624671871a4a2aa86a2615342c9a9232821f4a188324a2865093d23e2468386197e20a7193111117e898b684085289a85a326b8e7)
(br 45
(k 7 22 0x6891718a20c3e86a94223e648b714e36c9284d91311333cbb8b729e21c8593b1b687889aaa23e71874a8222626d191492768284d97e0cb4ac4ad4727650c748db0db48c32d1f26e44c8c88297e4c4b91ce192226919191ce1028b8a099e21a9785f9aa21a5588991d32c43d0511942c464e91c66184bca1a6e4ac6788f10538c6590d11d44c4351909798685892943284146a09250a238c7d0c32fcd7)
(br 81
(k 8 27 0x19626c354bf166234888c912f4746789298619245d3123214a6d8e30cb1862e4539071663449290d1c689826d051c6434588ab2326b8859232264dc3788d2321326585c95632448ca08e923226c4f89da0a324c310538c2e4db040942194d71fc44ca79311062844689921a4748c8c799e27c438a51561aa41c8691f1a24945391932c628a096214a41c345232dc44cc915f25e2ac678c921a4144f9252824647498629e6d84d9c622232c345232862e4958e335c2b0cb11f2dc9d91713244c749310b92cc928a70cb46417c6897e17232c5f8fa29e6d8929c62160d557c67a264bc4f925282464749861434145f8a1156494719ae1e8e7)
(br 69
(k 8 22 0x43c6788796648c558c920a4345f8629ae1ae3a4c30c31d28886197f38c4ac2cd4353c48cdb0b310f30c5289b9963246b8e311e898e710d14a2b51910d05135c9d8c3226858af86194a22e98898a1a42caa883a9e10e172ac94246430c20d0b26238cd719222e42c314c923223c91a26123314858b714e0fc4d89f1c63a447a3a39c070e916645c85865a0e31432d0d05c96eaa93710b2ac9185b93134443d1304da264445597e2266485c4b11662944f8cf1564bc749861724dc4090521a8c8a19b623e718619051564344d91317e464719ae39c2b)
(k 8 24 0x12a20a4d88298620a2893111e3446b91311d0ba4185eaaa18a2e44d0d710e4f486942156434494b92624f4bf0b12b44c4719132345051909518a106508ad1f430cc911311a36c648ab2942e45b8870b94ec4d94311a216529530e948c9b91911d32448c4d97e13633c33d3723248d1311338c33c8990b10b2f4928b11c66b85c85397e216418e91ae2cc4f8419361666592f052ab6558c91c6618929b60f8878829964946289d96e276a0865886a165c8439135542ac6aa6e464474c90b92fc9185e86591e264868a713e6b867a2e24647ce31432261448b8bf1022ac4150b2464644f8558ae2822e4749aa1969786891a324719862466d85623a14e658e91a250c32c82917112294b915525698862ab22349191919222e5f86793722245c9190b2328985c846a1a204434d515642c4ed0517a5048c8e9192618619c620a48cdb10b12641c928e314226c659ae1e8e7))))))))
(br 207
(br 57
(k 8 35 0x216434b28bd2be2c2948d12aa4f49b93519e4c49292f222276749231052164949791141c20c9896623e8b8b6a323247385c9b638c236254a991f26e614adada5c45399d22e3549494726a50c9e9772765f453d6511253432c7b125564234bd24638c648e930c2369b8cf24641c9290d27a282958328fa2da8c8a126238cd713d29e5946491917d27a17a649552944f4bf29249432491a6233a5545e91a222868a4b2a4dcb68e744c21e39c9195946ca388da0e4dc8292928254c4349ea764448b89893d44c4f5350c335c5b50b1314ac2dce316d3a51d)
(br 141
(k 7 28 0x45c749892163149194f276276a093717a43421a6454d4142e456523252444629171665f8828b717a1ec9e89913e234678db22e4449790b5b42fc86afa2168c8e719214f6a48c9b33a2594ca8b91aa4d43d97714a4a46792527a45c918e72b2324718e930c2165656d2561934652f2aa1368888598a28291841a4a4d49e93135c2f4629ad2924c48c86795a4f48696d1ce898868cb20e38c6b886abe48c7494115f20e5c8c91ce10d57c5ba0a42d1d)
(br 69
(k 7 23 0x21a2dcbb93525e3246790b10d4ec42d2523e45c32d311ce48c2aa879d229a42c91a2216642ca7a0e2866d8e31051052cc6785299627c619111c66b88c93d172554568c511a4949886aa1a292ca8e72da898539072262245e8b925635c9a8e32223a51d)
(br 45
(k 7 24 0x28644c32c4d97e4ec9b8e31b642c35c468e917238d2313743444c9197d2da2b5190c310b35c35d2b24621a8e82e50d4ec6d8ce9c6828e713b1d2494509432fa23497898a2e2269b865a0e2be2cc8892f276504c91074ac5b8c51c636c858838839ae3a45693122e324718b948c50c958cb1b61569790b2aa868505171b65c444d7d1021d486a321ae14d26e6ba864749189190b5642fd3b1b614271a0a39ddb)
(k 8 30 0x4c47492523e41c719371532265090d2e616e26c678a510b35c629251a24c4aa91310d28444c8d0b153c2ad110b93542dc2f4d71365388590e45c35c7d0cb21648cc31c636d0f0cb25648cbf10d0ab4ac33c504d742c4691d0ab30c918db19d38c9aa0a18644cc91ce2fa30c2fd6d21a39c6da3210b0c52acd70959ae47ca195b12cc597717e5ac33d130d729c5b86b9c62da42c870cf24a2dd3b0b3344345311050cb35c4391153c564839251d247c988659ae2fc9d9132463148c9721d247489a2e19235c5f90d1aa3e88690b2261965f96d2b2172928c91c63a4c31b639d93)))))
(br 57
(k 8 36 0x14f0b912a2c44488708d29494a764bc9a8524cb504aa85f9434dc5e8ad22e4f422ccf0b9494599110b93142dcd11d210553d071b638c41d231171aa2fc718b924643531086a9e8c8e713132443453cd110d414598d51724a44ed1118a0b34350b1174642ad591ce14a6492311f38c74986222286b68c515a24a5044194d42c42d0d27a20a2f52b0fa07f4dcb91c628291891a6227a8c8a135c50c859352fa20c465250cf4f44f49913d3241c45e91a2be8b8be90f6544a50d0cf4c4354444bf232538aaada34473a261ce3544ed4d3122649493d2b216d4352b11b2da8388d8c31425655316d1964a498a2620a4ad4114148c57cd722225653c86a1627a43d350d545c7189a90b3a51d)
(br 27
(br 141
(br 195
(k 7 27 0x21a135565132fa1444dcac8e34742f8838fa14e418691131bc4ec7494a1c69184da4a45c564d113b23a44d4f107196a084d9352fc444948bf5548c90512b27a51c8590d1d247c928b691d15a53494965564898c523220a6d9312e42f48e992132314314bf0de2b2588a52fa2628f89517221a82941192464749231c6618879110ab30c828bf2a61f4a1898a462da474a114344caa891a326b8e7)
(k 8 23 0x41c88855a264ec3487d14a48c8588ea0a494a09190ab08326e4650527a4348f8db2262fc919312e421c8e9921d28b85f88d28253482882a3e5dca395525e27a649192466185994321a42c8c9072464c48992535c738a18ac97222ea79050db2f49e97d0b94340b4529312b238c97a761a2352869591d238cc310b18a2644a9172524bc4bd3b1f44c46193b48c505190c310550c9d93516d464979112464f4989ae20e648e712921a5f4b693d286324629191ce898ad9971475e4b59412524f4718d731227a9a9171d242d1d70c4749a88ea7a50c9492f09b4ecbe95f14a29e9885fa4a29e33d411133449191913b4142dc4151d1962f4ac93d1aa2fc899291a220e858db2464c4929721d28b8b393113d4349291f282414748e323248cc31052e6654aa8bd29e43c30d4310d42c5f8c523248c929ae39dab))
(br 135
(br 94
(k 4 10 0x44c9192525642c748db1110c3494898e92ac648e3)
(br 62
(k 5 14 0x3a49d8c52263541bc5991912a2849e97214e2e4430d52fc48cd715a434738db)
(br 69
(k 8 29 0x528ad21636c918c30c35343689b3162dab085d33a26ebe8ad8d72621353d13d204479131aa38c9489e8c90c95b44a89ea3242ca68b10e2348898d72e44ac948e71b6868368b91aa2c464935246674468ab2265f4568db216ac84d93516e4447490b1c68e8a1865a7625e4a52b2ee2ac9185d2fa30c5b5131114945689da1622242cd71b638c4ec948e71b6868558b915a30cbb91309a1749a93129a36c918e356432c869131c63a485a3ae184f53129e44c4452515a36c7189591328636d0d1352762957d12f22238cd70a5276858958b6a865f49194d1b629a858e356444c748e32168eb5617e47c43474a864ac5984da9e20aad865afa21c5c9591ae27a4351d15a1ae5b4a691d42c3547395b44c44c65a0e20e3a5231b638d87)
(k 8 22 0x4ac6891f29442cb30c621c89871232324588c517e21618cb70bf48c25e558811721c48c8c52222c4d71ce0e71ae9d90b30c718db09d9ae28e98898a9a18639d0d15a2566595329e1aa4a5131c636c5b49da1622e30c8599d2fa2345b4a1a564c42e898a9a48c6d8e356448c7493516e38c85a3a20a2528992b1aa2c4628c90d72b69d8678e95ac31d4f1192dc5f86ba4645c7386788597235c9291732c20c59cab1ce3245f8c511a4bc888b719617e6a90b30c6d8e30adab))))
(br 33
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 213
(k 8 23 0x32c628d70ab444928d116e38c6d92b23e0c344cbf2862468382ad4142c554528c332420e9b95f2823246d9422be8688b97d2da2b519095a9e2dc5097d2ee26e8e86ba762ac919191b638d0512f17e4d45b89ba225048b8c33125cc4c4c918a57c718db0c942c2cc35c8311a38c628b948c45cbe96d15a8c841cb912b3448692f26e47c559231864646d93b1c6828b6131284618bf13643428513091a26aa8af92321a36cb92161c66485f9ae1ae2629a94146429e85894a3a29aac8872ee2ac619231b638c9da0a458af90529e5545049592927a5f4919552e42fd3115a14a172828fa2623289894220a8c88399220e5047492f22232c8b8e34742629a85fa4642c6491944c20c5f9111c648c8c87d35ca3)
(k 8 26 0xd117e30ca094f24a534c49732565b4aa92f2222dc3251718a38c6d874a1622635c7190725e9185f91d434434b693d4642cca18c3246464508db1c64ed0515f0e345c8888fa262dc44c8b9112fc4dca1a1a23a36c8b8c55cc44c6d8bf5543a50b0cb1c6648aa8d729e8c86b90b23a30cac8db2464ec71a0a4582acc31172fc4ed050fa15620c6d8bf2e42e4651315542625c94221a8c88890d15a1f4d71073242f4678c92fa1922e88d09a2b48696d232898a08a09d24c49a85ea7a3245b8e3474a3))))))
(br 237
(br 141
(k 7 27 0x4348595f05599e2948397d2e656cca8528fa898a7a62262aa8719313244bcd124a45c53d4111d4148c85b92b2862b4a68ab0a3abe6590d23e3449e93b252194aa91310742c628db24610b1b6a7a324c49297217e19e4694120a17e8f8a094a20abb846a62262aa92f1924649198614f50c5b51926a44c6282c50521a8592514318a44c9a9426b8e7)
(br 225
(br 33
(k 7 23 0x1b641c33c9297d44c619552462ac2be5fa2e1c65b850a8227635c4d93516e256a791d4144ec9492b1255047491342c294619921ae4345f50b22636d1906a97e13544c9793d4dcb98832aa4a4718b6a2236c558b70b3156a088e91135c48d0b21a2762860de858e32466b8a0a3a1a29489b90723a38d5926a8285f8e320e6488290d22653c6da32c98e7)
(k 8 22 0xa241c889912aa35455943192156a08c51c636c3251712542c2fd7d0d71923a45c8e348c324be8810ea435191472e61aea195324645c618db0d74ec674e34145b1ce0bf2da4f44f46d0368324454106d5cc2fd9d0612b486888a6e5341851d13523a4bc588c514145c8c8db28444c7189f1d236c67a462765342f4d721a38c4ec6b8da0da35d1d061156a7a0a15622e6590b26e2168c8db1c64c48989d9172565f88c90716e36c9d8cf1d22952312f16e2f458893222a789e216464528e33248b0c5061222554ab0fa2e45090d2e60c28c8344611561f48c8a11068285997e0c2648a391728630c8592319e8998e39d93))
(br 201
(k 8 28 0x4f20a27609e5f92330c47c5f86f2e429c278ca09e2e4a108e89e38c8591f2464c49b04f216aa830d432164c4719ae1561969d8a515a344328629ae1f44d84d8d72844148f1051563149d90b2e4172acb5e1aebf89aa3e554988674cb2465f8c24587f0d713b23e6188ba3a55448d3114128448cb90ab17e4750d0ab42c4ec6196b2224bc564bd0bd13b1f4d716b5f44ed0d11a2da4351d1595349a9174142b08325647c4ed0d2164946286b8868a2559910ca1055649b13b1ae5089197e0d7415070c3234534ac93511ac591713b2f251c2853d2224bc4150d22e38d1d1595544bc91a62218b68a4a0a8c89d91d3242dc8e92527a4c4aa94718a57c8f89da1a50c9a92f22e36c88a9e22223a6a888992624959430d545c2f47116d23c45cc521627a8c87491d594186af8444bf5ad230c927a292918ad11d53c6891733c9284dd552628686aa3e898e7)
(br 195
(k 8 25 0x30c414509722fcc58ada2648c4344344f1074f4748e34742848990b2464d889aaa20e22e5f93b1374947191d56433c4dd1d2469886193d16e38cc911310550c6290b2be6b84f5131055b45690d1b68c8ac93b23a504858559ae4c48b891a2647c8c8618cb1561f46d9231c68288c93755432c7199219e41c98832a2e5f8c219e5b49898918a1968e8b722e16e8c95f2165049d9051131d2344928c52162168c91f1665c85b8afa3a4bc9490516642c7d11910b294c90e926247482887172918829b638c4449b9232822e497862a1a4145b90b1a2464748e330c444859431062848c9231c66b8b617235c4ed2322e30c469312322b22844d88d27635d0512320a3e84c5375542866197e3244dc50855abe6b4bf96d21a494b995511e464a791f44c44c509232222be869172164144792f1928e89d8a11ae414558c31072344c46597e2462fc8ca2632432c6a9072223a4b692f1c68e8fe518e7)
(br 219
(br 115
(k 1 0 0x0)
(br 81
(k 8 19 0x2824645089b1b638c6b8918b926232c6b92b2fc2e45f93b1ae2847188d4146489b90528248c6b853a0e4448b8e32fa3a51d0ab1064ec5f91111a45c48cc326221a50882a3220a434718a135c294c90ad11a2f4b990b172314aa87d2da4349291944c4447490d20e42c5e4a0a0a1d28b8c94742b0599720de5292f2462648b88d1864c4415191431c648cd70bd1422946b8c31f430c9597e14a648629352fa2b46887d2da4349291944c33c598cb1c635c5387d10d41445cbf25e8e8b612330c6b8b31c650c4185b91f1b635ca192518a5c8651362865f8618cf2463444ca2621a20d31137087434838c522e2dc6d9421866482f96724a2846d8fa1ae0ca3e90d46443)
(k 8 31 0x44c838cb2be3a4688db1c64ec36cb912335c8f8a191120e5f85f95f4344346b9134645dc57d0b2762ac918db1c682889855a3219e5088999657c4dd0d1232224948c97e17e8b86199236c7186b886a761428e937246464559591b633a71a0a3f8918e91b638c5c995256344928c32824c43e891a2e50c8f88994241c8597323223a4ec918db1c6828719921622ac4f8c92fcc70bf16b33c5cd8516b5f4d09772b65344dd531111c4378830d12346495518a1114dd3b1374ac4ad2f1c636c5b86da3e41c41d41094a268b86ba161b6166618cf16e41ca092f19238c5ca46192594a08d71865f44087521a8c85b90b0d750c6193526e48c5b51914f4ec6d8e34145b)))
(br 115
(k 1 0 0x0)
(br 81
(k 7 21 0x629131922cc718a71a223ca788394247c48cb909920c3e8d71432fc33c9b0bf1374750d0ab2e24bcbe99d26a0fa6b95911a30c8ea0a21a48c3e8ad1b61d5190a7a26504648e31a22466b88b95a47c838619171ae5f88b91d28257c859071f42dc9b1410d54dc6d9422da57d0d052a7a204868ad46450c9d8c323236c9192926a196ac8e34142b)
(br 69
(k 8 20 0x3a4828a14748f93b11e1865f8c52260bf44c4f92f55438cc910526c41c9b90d1a2988508bf35c3248288121a5051911d11d0649a88d0be30c9d8a797e1866285c91d26c64855a2614324a53c5296d44c9790721aaa88988ba46988508ab17e38c8995535c1866b90d2b648c98a3230844c719564dc30cbf1132e44d888a1a246838978db137434a094242c38cc91ae2ca4d4a0a3229e4742fd3b1564d49b8db246564719194142b11d21a4c4619131362264acbf12314344c6d97242c38cc91ae1925b49a9414644344dd4f16e1ae9d9352322348ea0a2d88694f26245c20d0b11a324558e31b648c42c748e347441c9191929e4d48fa261d22dc678bf4ec4f)
(k 8 21 0x8993124630c689252824ec36cb912335c8f89191122e30cbf16d2be8689e8c92fa5b456a322864749d86196e234508d1232564918db1c633a9aa0a17e4dc918d71a232c958b91b638ca1891a0e1354dc979412842569ba1a42c41cc910d1ae44d1911d10d4ec6b9171a24d49b9232325646d8ce9c6828fe29e3443e8a11134ec6b8c321645c9294117246441c6b90d1562f446a0a1c66488292322e324bf0b721a57c9a8e922245c85a3a638325171074742ad0d22238c6d8558cf17e6549291744c858899171c650483a462464bca799d10236cb890d13d324b694146450c9d84f92b232858ab16648c8b88697d3444aca118f5646d8e34145b)))))))))
(br 81
(br 115
(k 1 0 0x0)
(br 45
(k 8 20 0x26e2fc6b84c9061866482fd431f44dc8e8d72822fca10bf26c2dc6b93517a36c468c323a38d0510521a4f5190ab0a533c95923232504648474b74143a53b1c636c44c2f4bf2323a446923192618504cf18638c8e9aedb8688a720a464528ab19248c474aca824949d8e31b623a8b86290521626c8c8e911a324919860ab30c679ae0fa644469432aa21a4d8c914a2aca09170b919630c8e8e32523446b9354144150b1071d29183e90d27a8cb861175048289b1ae55447483972106529310c33243250b0bf1563251307d15a8c8838d710691b568d8628cb1862fc36cb916617283883a6217eaa8558c342c4186199223a294618fa20e91886a3215618a26c9497e1928c88894e17e8f8b30c348c71a260c32fc558a135d87)
(k 8 19 0x1565c8c314a36c718619925549888e97e1d2918b6a3217a30c5089523242c6492921a38d131192462843e8ab1863148e9ae0b72e46188e97e2946d8c91c61d291882a3203193656c6596d2565f91f2162946488f23238d130bf1422ac8c8c535db70a78bf2e4aa8a1262262414528e92466184790b14a4a49a92b1c68e86199220a8c89a84ca6e4946891944c414a18a71864646292535d1b09b20a1565c8a5232142988c91112fc2fd2312519e8b85f88e96632c6289da163e8e31b61132fc828e923227c649860ab30c678e335c42c9d8c3136294ac93119248c30d191b638c17a678c910b48c9285fa323448f8e344c4d4658b10ab30c719aed588e88ea1a41c97867a562dc629110ab42c528c91b638c3a52313146457c2f55527a20c599291725b429c8f24a3443251923e43471a2620a284558c3232474d764c2b)))
(br 69
(br 195
(k 8 24 0x2364c446d0726a47c1753b24a166748598cb4ac628828e942c918a7a3218a648858e92ac6d8e30ab1352fc598c523241c859231c6898859050fa4349e8ad23a6b8e70559721726b9050d226c5284d0631bc4186291a17e9e8469421ae2e49b95a20a4a4528fa19638cc911348c30c5693d4c47386490527a8c88286a97236c988e72328686b8cb16e39c648e3474610bf0cb2dca08d126e21c628b12222cc44cc92322323250b0b748c508ab09b33c2f5051b639c7185e90b1c632c8c91d35c46c628b30bf3546587117226c5b9412224d4858e930c6d)
(k 8 30 0x5b44ed4d26235c5c8e7192172558879664642fc9b93d2522c4468c517247c988e71921728c8d51254442e50713b5f46d0a50a535c9e8c52522e4738d520e444414678c342c4f57d0b4162d48b92624a473a1a29e262b68d727a314738fa20e9188595a36c414e31313a42dc5593d1ce4c4468bf1423a49a8d719238d1d0bf1863a42fd1d1ae23c528505251d2234ab25238c6497a15a1aa46c928ad2225f8a50c523247cb30bf41c858e310b135474d71ce8988591911a45c2f89f262534838b11aa2325b88ca4638c6d8cb19e34433c8c9421b68f8618269720be3e86193e21a2e8a796233c5e88d23a8283e9051ae44c8e85597255444d2310546444d352fc42c5f8c513e33c9791129a2f47199239d93))
(br 45
(br 141
(k 8 22 0x3a4a78859723449882e505222539231191d25654124a45c9d8e31b639c2cc50d051061bc5f9ae27635c928e32264c4468c517a2beaa86ba4642c738c907d4647498625e4746d9112aa3248b97d28223a8390b0c91d29188696d27a8c8558c31ae2dc9197d2564bc858b6a322344351d26a4a5051cee188989929e4744395514e2dc9191920a4ec718db1ce20a39c8e9192fc475410539362ac8c8d124a4c4918c511942c738db2e429c929ae12f24a4f45c94e2265e98321623ea090519248c718e710d464464e930dab0ab12926c439192463a4588c521638c738db0a51365985b8b31963448c92518a246858e71b65c84d8b31a229c9288335c2f48990f26a2dc468ab18a48c8b8e31ce3248588290d4642ace930d87)
(k 7 30 0x11a45c55935282324628b71c636c8585fafa1ae324748b91c6918a78db2da43456a3221632c868c323a2d69d8db0a138d051ce17a504928a713e2344c8b12fa4d4979291923548891714f474c59590a54ec678558cb19e6b84990e26e474a18c52164648ba2620e45d231ce20a718db086a0a14e8989d97e324a08e710d4645343e91d42c35d231252f4748e330dab))
(br 51
(br 141
(k 7 17 0x17a53c4747d0e9294aa925232314738a799e23aa08d114120e4c4658d523a494628db1ce5c85f8cf1c650c8c8e744c4d4928d11962e4a18bf0e226c9191d226444629ae20a60c5589e8f62fc5e9171c64944349e937554918c91ce50441486a323a4c3)
(br 33
(k 8 28 0x2766592b0cb434504a989f166619230c319e39d3d08d42c41c7497a19643483a9a17a9288595a2522e49890d23a314738d51f424a8585f98648c9e89323e3a498891a26246838629132844dc8592520e33ccb07d21a8c88399239db710538c6d88c8e71c648c688e91b68b85b541252174be90d0bd30c2e56510d5245044d1a22dab088297d5645f4a52624d44c47490b26a8e88e882986324918d11ce5548c89aaface84d8b72863148c94e2169285e91d1ce8b86591f21a48c61a9a156568598c317e32c8691d15a314738fa20a718db13b1ae17a389192d641c8692b18a26c718db4f593)
(k 7 25 0x1562c2658b71364dc6a8a11131d22866b99e156475050cb226648a0a4619648cbf0991aa4ec8e8b71ae4347d09b10d2dc8c8d11624946297238c4ecc19372a650c5f94124642c42cbd0bf3244349f1c63a4c31ce36c29435cab23a4c4a18a091a14a568711aa2f49d87d11d27c294a71051ae4d8b109b31427c918cf2fc5b8a08a1a9e3445892518a5c8e71b638c25ea184fa1645c33d132462f4748e330dab)))
(br 141
(k 8 21 0xc519644c918e917e3448c93106f14a2cc2cca7196344b90d519648c9d8c51923e9251c645c6d84693b2b2494be91d17a44ca08e32463248c8e930c3148591927a24656809cbd1f44154311949441ca123a6b8e709322626c749190fa344918c922e38c6d8e711d1ce4149a94d2465f84d8e7494495411432321bc3192518a16e8593b26248c6d8e72e417a2acb322648c5c87118a4445f8a71a22c4d70af9052345e9252822ac9e8a0a6a55435d232163244f5191d239cc370c41c8691314e3448c8bf26216e2ac4d8c52323448597224632c6493b1f4929171c636c344868b718a414858c91c648c435191d2618629190fa4f45cc6f10b32c9891328616241897942474929ae39d93)
(k 8 22 0x2da14a468c316632432cc513638c6d8a0a1617ebe8b711d1922347493127a53456a460fa36c5f84d1861945588121a2b519065a7635c8b99514a5043247d20e4d4ac85597a23435d1d2464646d8e34147389d91f1d246426d131a21a298855a9e2fc44d2510b25e4746292322229c5f8d12266b89d8d726227c8e91918a3247d22e39c4ec5b93527a344928e717e3248c89da2642cc31c636d0f0e90e94ec89843a9e344538c5232414649311132fc9185990b21a5b889a2e20a718e713d21a0de92911262474538d129e1c4898c523238cd713b17e48c4f8d72623146491d21a39c7d1b604d9ae494988c54ec899230b92fc4351919238c748e730d93))))))))))))
(br 141
(br 177
(br 97
(k 8 25 0x24aa0887888a9a53d3119e2229a8930fa1aea195f14126a24cac95f222828829114a44ec558d129c4f48f99623e978d50cb17e8e8a193b2ce53c8782c52533a9887d2ca29e8e905252235170b5a3a24c4c5971024f4629431a2162829172c2444aa97d434494505230aca4a658bd2865c49788d2224150b1411821ec538c51565b4598bf27a1722825e83094a0ba609230b6a8268a0a14a409310692da4c511068a0a4c50d4644649888d1054f4c910538c5249e89ba32748e7)
(br 104
(k 6 30 0x26e828bf2866144e87d15a554cf1114bc628832be32c5b9292460b3414aa8bf1964a51917224c8392512942c4a5131133a441491a2e374868e7)
(br 139
(k 4 12 0x9da8214a6d8e92224a4648e326a48c738dd)
(br 146
(k 6 23 0xc890b0e907494266cdca822825f9352568e8a6ac222653d5510f4c48f88591d5cc41d3b09b1566b8a085f9823c8988e920e9189d82895648cc89312262fc83091abe4d45e9614dc4c50d10b46443cdb)
(k 8 34 0x11a26c614b7524629651568e913312584ac94d0db0c127a2ee83913474628c926e5cd2b14150c1f4e91ba39caa8af8e9105505290b30c22b4ce93d0db41cbe9852ee324bc91346407d0bd50d4123259cb887116254d0511a314aa94d35c4dc2ad054344f51f14123a9786e51d48c36c57d1d246534bb98914950ca98c525e5546b97b2523a53b02be3e94f5045c92b474558559d24bc9191f18a554a192921a4646b8e722698850d3b25e43453d1942c474464858bd35d3511d1360c26ba2219e36c03247d50507107284448ab2be5c46aa3a1e4a18db32ca69232164bc41d4f12a23a8696b26a1562f4628cf35c21aa48c944c44c86a22226718508c73a41928ea5223a6e8e726410e6589b8a53a45e88e96e38c226434be90f474bf0bf21e445410c535c4f46ba322766d8749ba39ca7)))))
(br 189
(br 42
(k 8 29 0x1071963a46d8ab256434928b309938c1f42cce913633c869070e93544683e94932c21a658aca0e8288396220a7187197a1423a4a547441c529922da494869a214e3a49291110d2cc33d371c6898988ab2b24ac3e8bd20e44c9191724a5f8b594f464282828a9850a82314afa761a2949252162ac7493113b262868a093117a434bf10d27a494b29294648997221a474b29592e24bc5c8d52aa4d49482050f2b26589295934458868a6e23a898bd11a444828a51c63242528292f21a49491a3229e749861722b65343051d21a9b8a0a5e17a2ad3d2ee14141420d651674f4a19554644153511d2fe5dc5fa4613d4143e9492aa4344bcbd47c464378a521e958474ab2da4d4b59772ce704689912c228c4d94317e46486a4a17a8388696115a4f48399e143445310b314256c9291944cd71ce0654744752920a3a4dd)
(br 207
(br 115
(k 1 0 0x0)
(br 142
(k 7 17 0x13757c25e6b8cb43c838e90fa2be6483e9c62e44d52307490e1f4718bd1ae21a6191314262852997172828b59ba1ba9488690515941c988c924629ea088f22238c948a51ba5b85054f0c29ae9b8a520e4d4948e91923750b)
(k 8 26 0x21a9d95926210d4c48fa220a54ecdb25e17e9a89da5227a18c868cf4ac29ce30a53a42825893b0b748c869552da4dc4f8991c636c5e8bf2fa4d52504ed1749420d0b2ca5c4678d5156414469552221a29793525232c528e31d26188293d2525f44a5252aa43430d1128641cc289f2ee4d4918db4644649d99214f4645f9792da4dca493d24a4351312f17a2344c95b2e25344149e84bd0530c518bf2fa534a9a8241c4dd0d1492c4c29430c88a5535111835542ac3798721e30cb997d2a6594b8955216444cf1114c4222a1a6a2224dca48993169183c9352fa61cb286f2aa5cc418b113e2ac989531864bc8592356456c30d4f11e47caa93d25651c8690713628ca193117e285252266b8dd)))
(br 12
(br 81
(k 8 26 0x2cc628bf28636c258b719211f4149b14a46426e62919276474748c930c44430cd115a2946d8e920a918254c32ac15a5f8a110d2ac8c9ae23a4148593712a26c6b8c50c31b68c85f95648cb911d37413a988ad18a2f4958e9282324528929051923a52310d1944156d09898a2dc959560bf2dc8309b0d52fc7d0ab14a85861a3222232458a2626e4945595525e2fca09191365086188ea0a20c558a124a464d710517e2848b93115617e919722c24c4dd0f4136508e911e21c588e3252554688bf18a2545684d8e948c5286295617e898c923217e17e6291d19633c588a511a44c648bd1d2618588a123e554988ad21a3148990724a464d71051072845592317e5c8989ba2d8e7)
(br 69
(k 8 23 0x10f3a43a4b920e32c4750513617294865a3e18a888889a20b3474828b943429442cb716624c5e8cf1f443ca9a2619664847cb918a6d88e91338c2e48896b1662c46495322e1bc3d92512644c5597e14a36c24d134642fc8786891933a2543e8b927a9892523a32c6a8cf037a4a85917088a621f42e51d4344749ea0a20a718e930c2328891d13752427d5b19e26ea1859a7a232979351555dc4652b2a613e8f8a4a0e256ac89a9114c430c5989b2324c467a1a26a2fc509072864c4c1a4a186899ae2626e8e7)
(br 99
(k 7 27 0x1961c648c678d526c5386f1b62c45986d97210f3449b89f14e474868e31d26186d8c34645f48c8e329442c8688313638c8c8db28421c4d8a525227c8c8e92ac4344351d1861b68c93514f4ac53d1f1c68285c8d52265f85048890d26221e8c95647ca788f13e5643888e9061864684192326c464688b90de828879051f418ccb08294a5648e92520e17c4789f0de20c989421365f848d0b31443ca7a8644cd711317e142719922266e8e7)
(br 51
(k 8 27 0x5597e17e9181d92b1052e46e8872b21bcb70ab47457d6b0d717ea985593249435d0b13e1566791312626a33c5b8c51a21565f9130b91ae4188e8b71069286b8a519e2dc94a162626496627651cac935252494958b72be47c5f85f11241c988d510533c868d12262826499610d2e4628d11ba3a46492345c27ce31ce10f4ecdb0bf11d11a2fc588e311d1aa86871a2287886a0a14e8c844972232528af90f27a435550988f646471a46232648c295f13134444d191c626c2749295b2fc2fccf11927d83171232444bd13729a6549e9052762dc42d252b22e28e885abe1568b89f19ea088c9d239cc3)
(br 33
(k 7 21 0x3790e1d24c8a714a105294cb13138c2ad2510b0cb20c828fa22668889a3220e6483451124a414bf0a50fa33c5f8cb45c20a598ad2aa4dc55923126294588bd09b2fc898e9105464b909d9726d86289297e26c8887708725291905131464445130ab33c5286893e17e17e32966232648829c63a4c30ac956156618b307634427c6797e1f433ca105596629e5f9594142accb11d44c2cc5887120c0bd4149b166a19ae1d26e8e7)
(k 8 30 0x2fcd10b3246564a78b74149587b10e24c839190bf2e4748c91ba14e8686e9321072dd1d0de1321666b8dd1d2558688d717e4646ea260ab2f5250ab14a8b86ba162622a68e8b31ae50c8999614e23ce31ce0a513e1f53b36c21c718388ee35c1f83d8de234738bf082a1a2fc71925226554559191ce53829c5f0ae23429d0f10e0bc5293614e2dc409110c61c42b8e70a70fc3b86f1622944d83891a2fc390710ca6788c93e16e2cc3e9291262945388d093474474ab17e32468505232a085f9050de2c4ac9172222347197a3a4c3))))))
(br 107
(k 8 28 0x10b1861868c9531620ec5fd2325e156ac858a622624688899e4f4958444be92527a584ab2922c50d23e41c14a4d4448ad2763050b0ab4446896b1365cc91931085a9e4c44dd6b0a54ec9e9232a66185691a2a69789a92f2c4234cf11d4350f0879192ca564b397728e27cbf89d17a4f4328cf24a61a861063e85890d17a4644589f23e4aca495919e4d49e9251721f48397e10b4d4838bf23213542c41a6e508474c344c6e8688a78a3b2660c5b54d2ee20cad92f28647ca9a822c45344e9752fa6d4ce9071ba5dd7107d434d499531648c5053b0b6a9a88935059a56ac83395947505)
(k 8 29 0x125107131374929371c64bc21d2325624674a3a24a9e96d1a250c4947d17e39c4f50516b14e3449296d17e5546d9610d245c6a8e74344c5111131928c8a49711aa50caa87d23e584b69591054f49493124a3a429c6aa2624a444bf09199e688749313748c8e726c33c345111ce32c8b9051c63a53504949b4ec26ce91a24642dd0b5041b6a086d8c14f49491123a3a4689191ce374a50a1a9e494aa8870ab42c9b8bf2e248c4d9311aa21e4150708ba4a474b10d547c6289b931434504bd15f2b654ca39552866e9130ab14142ce909ba16b0885a322466d8e72e44d42c4434b726a2f49d97e32c8e91314f2cc32c8d1314dc378879aa554474cf14d226435110954bc3150b14105ca3a3550f17e1364bd112ac22e43d2548c5c50514a20a14a9492f30a4d491888a628c86290f2225348288297e648418c938c4649e9d239cc3)))))
(br 110
(k 5 27 0x29ecb99b34635cad98325644c9e91f2463148595327651ca19891022f44c96b1a255482949)
(br 142
(k 7 29 0x53d5f4c4ac95b16e54ca392f1325f4959892464942fc9886f11a32ca792b15f284619891565c54126a4f4504e92520cb505170ac9ae41cb39532ca534c48892525c4888e921a858ac95b2464dc3192f2a62c4a3846a9a4f44d881083996a084d97a282c4935052ada54c4690d3225c4c49ae262898e31592827489894d1c494826ec29735650b2228788892b32e38cc490b324738a085bada43505)
(k 8 35 0x4d89d8a126a9286f14e534a790533a136869191a20e3156a697926a4945084eb3a2b42885d1aa2223550d20e1f49ea622c46488c9111ce414a516d17a2ac68991142194aa85ea4a674568a7a1a29e284aa92536c9e8a08db464988e72e4136868e3192294598b11a24c87193b45c41c8691129e56c598e31d22c4528d1232be8a6867937434be95328e5044c95924a2f41a34351123e224b08bd2fa6295b1592cc9e892a6a1f465887a5e52450d291493545c8504ab42c5284a4b94144bc98905464465231c629a4f4c91193a473986191282888a12ca56cbc9072c24ac9a8aaa325245c89a8cf4c44452308d0da4c48ca9e1112da989196144ac555115645044c51950c14aa08fa2165693d1112f417a8592b2924ecc893123241c9e90d14221e5fa4a6b89491926e3445e9111195b45693d21a39d13)))))
(br 109
(k 4 11 0x10d09da56a093726a4bc2f52529e44471919)
(br 113
(k 1 0 0x0)
(br 133
(k 6 24 0x639431235f4d09612b615b5852f06ba6a5e4b296d0fa234648bd4ac494a4a9e24a8b8a52e226a2f4ad9714644655309196135ca98a544428260a0a3545352909a92351c32d2947432ca4a76156748dd)
(br 137
(k 6 35 0x26a524568d11626246397f33c959712ca47c9b95b21a234bd96b2aa54c528a729e24a5e8d51d224a2f56d11d314a1886ac220e4c5190993246b8e7)
(k 8 30 0x15f08d504a394d1ba2e4388bf18a29a61a3a584aa9591ce23a828988a5142554b09591ce5046793620a59830c6ba762649795f28e2b4838ab444554a49371ba584a69471ce43482a9e1a7474888b31ba2acb710521a444d111129247ca188329a51c868bf1ae5849b8b94942cc4453123a494558ad4d42dcbd94125e3446e92515662cbf8b326e4d4a7a522fa444aa8d10de1f45f8a52d630c5c8d72924d4a38b719239d1915b068986534b595b21aa1a2e0a51562fd051072e432cd10a535c4ed3525e2824eccf0cb50c628bd14e4c48b867a4a464648d51ce9585f8a49ae47c9a8618889ae6393b2b64ac26c5f4c52ac3246191f1ce4ad31088a3e51ca08a517224c3e93b1324ad2915b18a748558c34143a4d522e9189a86ea3a464b092916e23e9d91116715f35cc315f43553))))))))))
(br 144
(br 177
(br 99
(br 81
(k 8 28 0x13b23a33c42d1326230c6b85e8d523c4749193b57c42c5593e20a4dc61a3e1aa5f89b800a464148e86297a29c8c85082f50724636d051125c8319ae1ae32c7495610541c3e8d123e224598d72942acc31131565f85085093618a5586da9e4bc2f4b91ae30c284cf04d99e464830ad1364691f13e2322f48f0a529e474618d71b638d051072fc791240689a8ab0ad48c9e8bd2aa4c4a79171134645392529a504234c30c317a828898fa20a284d70ab16e19e4d85595a41820e5e8db18620c52a0a5c8284b31132ac718e947419e598b72822545e8690ad20c558a71ae30c30ca0a3247c4f88681a9422c45ea0a186264a5059a0a2f4a791f142434b90cb1b642c8991e3c88986b9565f8aa23a44c8b91f24a43448cb72763a42f51916653c5f9311aa38c2fccb1b622633c5295635c2168c9861a22162ad2b2464d48c8cf16635c6d8e34143d0e33246e8e7)
(br 57
(k 8 30 0x2164ec918e920e4ac6594f22e2168985b91e2268f88997e20a598c91ce37450c659351ce1aa5591922e30caf9230d119630c5e96e29a26430d2542c42c7398a3750f03e8794145e8749564949e94f12322467874a3a45c2c50d12344c45d310a71028c84490715a2e458931284344414cb2324f48894d17a2aca506f10d2646191a0bd44cbf1052cc2fcc91ce07d2dc898ab23245c50cc313b57c9186b8cb232858688cb29a2f485a6a21639cc543c6e89211f21a829192262b4988144d72ac464a70b93a48e8288bd31415a858d741c4eca393722647ccb0ab2265f88e8c32cc61cc91ce37444432cb711134432d3523245c619232be22239c8ba861ae3448ca1621639c6e98a878aa0ab1668994320a2e46b89b18a3747389aa462dc30d190b30fa2ac539251aa65ca1a561254ed5f09b24c3545290723214a4650517e6588e90519e29a8793b21a30c8c9172263246ea161e84d90538c2e4db)
(br 63
(k 8 25 0x11a30c658db11920c3288c9052161949b1132164ec4686d959414918469862488694f20a1969d8c31d2558598c32763a4a693d5043549791122e36c8594117a57c9193b186534828828869425c89291314a558aa10b41c33d132464c4748c322e38d1d0b11aa5f8598c31c620c888cb2466b858871a0a2fc8b9230a1264258510992ac4148b8d21723788f8a11b638c870b3156528588bd1c66b88d08311a2acc30650fa20c379551a242c9d92513730c8b892a8217a8c88e88d2945c8d70d52fc2644d89f14a2845588d23a828aa1362947184997230c6b88306da0e3a5231174c41ac8596d136899431051b6205190d52fc610044744d8db22242c28541137282559252aa2e4469170de30c20c52a322226b86b97e0c346c6a8bd17e45c37859996234528ab1b638d050f4282598e33246e8e7)
(br 115
(k 1 0 0x0)
(br 30
(k 7 19 0x6b862a2624a4d88c94142c13231a762e4216928991664988992553c2e4539062169588599548c4f4678499ae2945f8dd2626883149b1d23751d0dd17228420cb315a354538c524a45c898fa1563745c8de21e2568290d28611e6a9132324c46b91f17e658829c61066d82c4830a526c558829662dc6788d12327c45ca71371bc8e8e91c6324c3)
(br 60
(k 8 30 0x1ae494688931ba4c4529170bd14a5c833cb31aa35c8b8be16626c558a51a48e86f0c50a22cc6a8fa1562dc448bf262354cb1c61724149892308117a8c90b1aa2dc558e923a38c6488d30c41c898e31d23146b93b2322fc558b129a24a268bd11a2b4495a926229c8b8588bd1365c8868d71a444c5c8de20a136678b1344264539172942e4a68d127a38c8e8e919e618dd15426c2ccb926245c5585c91227c3787190e2266788ea761443d84d8b917a314469192622f8a793b22e4c48e94a18a42c5690d27a6b885853a3238c5991d2222344c8d51d233cc31ba308db)
(br 135
(k 8 27 0x6b9252624a48b88b94a48cb591304999626c8b91153c48c6b90b264294898d72624448b8dd34426c898e91ba42d1d0b71564648b8331bc718db0d721a464858538de324468e330c20e5991319642c749190bd35c33cab35237435d251254c42ac6f06f1ba528a79252e42344a51326235c6e8bf1626885fa2e38c6d86891f23235c5b92319238cc315418c5b49b20a2dc3452f12a156af8710d226a9d9550b32e4434c309a942c489a8a21863786d8bd11d144c50b311d32c74a8218a6b88991150c47c6591d1863a47191a17247461a161b6235190d52fc2fc7199237461)
(k 8 25 0x246474344d722e504619310bd4642cc8c8ab1ae52867a9e1a232d3b0a12e426cbf0bf0bf32c378cf16648c468c30a12ac8b8db1c682844c9b22e1622f92f0ab30c30d5511723426d3113e47c4785ea32186378a09171862b46894a1aa4747d11919ea7891a761860fa6b91d22e2847188f414294378832e445c6a97e2a8618929564d44d5231723143446192542c196858ab26a4f492a8222e9885996d156898508d11c625e9196e50c2dc3e8db0a54f5190d52fc6110717e648dd))))))))
(br 81
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 60
(k 8 30 0x1171aa48c5b8c32aa4eca091121a38c6d8a08ab42c42c9d8c31b638d050bf18a6b85c8679ae2b4628bd1862fc98861a6e38c898a511aa18a190525644c8593d21a36d190cb13744c414c308d2ac45d190cb4ac6288896e25644c8891d27a41c74a4638c50c8c9b624a24a8391315a3a43b91942c2b12317a4ac858d51c6216619111b626e9d850a822264949d9112da2dc858872824dcab0c32465285fa1a19e828589192462fc629ae10530c9e9292624dca788924a284558b31d2434898cb14e2168b8db1ae13642c8f17e3146a97218a30c898bf21a38d1d0f42fc204cf0b135c5b8c30d54ec3d8cb2220cb2e50b0d519e3144189f1624c46b91e4a433d0d0871862fc6b95638c29cdb10c29e898629866488988ea0e3a46594d2624946193b2aa38c6d85ba1616e8888e8c33243a46494a2226b90d0b91b635c8e8c34144148b94f1b635c8693146455)
(br 195
(k 8 23 0xb919e4144f8b118a0894148b98628459859a5610533d0b246166344948ab2dc718db1232226b845d1311724a6793b21a41c979290c348c958b711342c53491865a0ea08b31c635c2aca79414442e42e4d11861564686197e53c8b8b31c6828919b61e8918ab16e4646190d14320e5f8b31c635c38c89a2213e48c6188d12b2fc32cab29e256599171c68289d9b6248618a9996186688ad17a23a354bf0c331422483972196958918c342c2fd3110620e5b8979052cc718509b62a823e8298633c918b316e38cc9)
(k 8 27 0x2261365f8b916635c6291116e30ca193b0ab42c2cc6199238c868a19131ae32c9585ba16435191b61964345990b14a2e4559230d141c8e88394d1a2a0830d434642ad4f14f45c6d8e341432c26cbf1721425991918a4ec868559862dc6b88391344426447cc332471889919192858db07b11f30c858a528221a559230d141c42d1922e53c6d8e34142b12b0cf246899311ae314888b718622ea193b087324718db061a4685861a1a1862f4648db1ae8c8378c90f62ac678b324641c5285091a2325e883a3a45c6d8e3414550598a725647c4f9592863453717e142a09250cf48c9788992345c2ad1112330c9d8618cb19285853d072dc7189791135c30c858558bf33d0d0c926230c6b90d4644345f8d7106524a689b9962cc3449da562168e9230d141c2da6ba8214a56c85a3216641c61a9e29e8b8e3414414918a136c3d)))))
(br 63
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 109
(k 3 6 0x17250882a9e4948c88d)
(br 135
(k 7 29 0x4d9d242c8c93512a3145691111a2c48983d9aa3446492314a166294898ab33c136659321d24384193e4c426c8894e45c14f5051d15a27c3d89914e4ac9d93115645c919192dc44d2509b25642c6591329e29cd702354d2b29d9292aa18a9b84ed0528ea194126a3249e8869353545b4ab25e4c48b92506f42c32d19246618e3)
(br 195
(br 42
(k 6 17 0x979561174d4bf0e950432d192524acaa90b2462465b86196617e6b874a2223a648e306b8fa13e2ccbd21a2645595910d3445286191a0fa8e91724638d05)
(k 8 24 0xb118620c5385397e17e658588a519e3a462a3a2cc27c6a8a5166264628b126245ca109ba1a4ac9e8a724a4c48b92310b2e4529562862cc5f92b18a42c8c8d744c4dce311d0c517e344c317245c928e914a19683850a622aa8984a89b1943a48d10e17e102509ae22e30d230d716e8c8e31b40fa308bf059a3e0c271986294c90e61672aca98c517a226354bf22e2dc95883a8246428455a1619e9189896635c2cc5b8d728288832d1d32444ce30c305a4742fc7d17242ca08470a213a468658de27c528c91372ac2dc6b93248c8b8e34143d1170a51072fd0524644c33c5f90526c32cd713e4ac186829661668886b8cb42c4c48991d172234868d524a2044c8b118a1665f91728426e8992314a4c48b8e9186558e30bd1622ac509070ab2fc478a532449))
(br 30
(k 7 32 0x15f262314568b12b2234aa95b2522943e8d122e11333ca125e4ec4990724624a61861a8220e5b82accb42c2acb30bf35c15661a220fa4449891f22e294c90c32b229a5f997312142a89432564a46b90b43430c8591316643519135226718658b30d72325344f90d19e4fcb286597e1ac3d92f19242cc305c9862944c93629e41c4c86197e8e85c9561869185ca2e38d05)
(k 8 24 0x2aca08a1117464aa92312342c4387491a1565286896e35c8888d88d97e284468cb13b2ac32d1d2468283e8a10d12fc5286f09623435883246838528c31722ac89911262598528cb2326488b90538c26c3289b91932c2b4cf11920c4653111a18691832a2618632c859ae1363a4628b91ae5086a8ab23624a8b91324623a83846a6a2466b97e0d133c8e87d1861864191115629cb3082a3e282838a522e6485590538c2b04dd1d44c6892f27630c2fd0d22e1968c9311724a445d230c355432d0b1232dc32cd70e916e88824c61a3a6489b9131ae718498319962cc2e8bd2164acac8589ae29aa09070d7264528d10c323430d1d0c348c2ad171c6828aa1362845f9050ab17e6185f9ae38c16e83a4623a2fc91a260bf44c91b5232248d310814642cc6b8c329424c2dccb05f30c528529562ccb90c30c332c8c93b32461)))))))
(br 33
(br 115
(k 1 0 0x0)
(br 135
(k 7 29 0x1561aea086f1923543e89f166132679190e942c9a86b90d56419e6b94f0d2284a391f10627c9a92f4949882e4b71d2314528d525e4a49b87b3124d49d8cf15642c9890d1ba8e88d90b19e3a4568dd2324956b0d71965385ba2e1ae2463e92522e5f8678d71662fc4f8c51624c48b9a22362fc9a8b718a4c48b8b3a4a1ae858c911b464919861ae19e4388314e26c91a2638c33cdb)
(k 8 24 0x22648c33c7494326a35d4110b3442b55509b942a78bd0de282a687498629c8b8899352fa53471992085956a08c322244d250ab13641cbf0b7091a2635c9888f14e508bf276344618ab4f42cc568a724a3449594325e2e4659290e23146d90b4343245b8c31b6435190d7186324378ab0c91728593516e17e4688f94a2da30d950c350416658a0e1865e8294d717a2dd190b31362e45ba3a45c6d8e34142cc32c64a2617e4d95527635c618ab22217e868649c636c2e48e8c324a44c5ba1620e256859131b645d2309b1ae132868d10fa36c8b88f9862347189da6a8285e8c315645c35d0b16e4c4898ad1b64f486a323c8dd)))
(br 135
(k 7 26 0x859ae3145e8b32525ac32c598d744c2cc89a3a1325293b26220a5c8598fa19647865a9e27c4ec5c9310de48c569191ba5b8354cb1665389294326a2ac8992329e29cbf0bf45c2fc2fccb1722cc6b8c526245cd10889a20de868d718a49485919246618e71c624a45cdb)
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 5 14 0x4bc4988711e25455865a3220e9889f07d2fc6784ca2617e8b93b)
(br 60
(k 8 25 0x35c918bf12330c8585691a46438c2fd232322cd130b31562fc86a3a0ab30c5b88f27626c8e8689622f50514d16623c658598c314e35cc10c12fc6d86095617a4488e98a5c8928c316e15a8c84fa6e3145088388921a1dc6b91f1664dca186591e36c629722fc4f5350d723242c6593b18a2846d8bf5b44682ad2323238d130ad11e2dc538ab13e2fc3485326c2845590517e4351d0ac57c8c9250fa2846b89b2aa4dc8e91320e435310ab11d4144c8bd142314988bf0b318a2fc5688f1b64d83e871a3a5b84c89b234414508b721c53457d231b62f4538ab17e20a44937262314b909b14e1665693d21a254508db1028c89217e32c6d8e91c641c3147190b15630c748b122e8e85f91724689859a3223248c679131c6434a18a117e18a9b93d35c1aa868a722e1f45f8ad17a5c85ba622a88c92321644c498ab10e26c1786f2622b46789f1d229c3a5171b6234a5)
(br 30
(k 7 20 0x16e8388f14e35c2ad252624dc494748b744442d190c345c8f8b319e22233c33d231aa47d1311d2163550d1c61964ac918931863148c8d71362cc9d90721a5f88c9b61722cc8585ca821626b8bd1561ae4c850cb316e24c4c8a51123442951913e1565e94130c41c868c347448d171b638d05)
(k 8 23 0xaf92f28427cab1a24ec988a719e30c49511055a4689855a9e16e33c718a515a3a4988c32348b88f21a10b2dc418db4644651f119226504bf0369a21bcac85b93245c6d8e311930c19eb68b317a5286595613230c4fa1a232468528b113e264558c31c68ea0a1234dc35c9b1424c433d1329e1b645d190c34bc2be8591718636cb90d51b64785b8cb1c68e91f11b23a41c8697e16e1bc9d8c30c30db434690b91742e4bd0b75642fc4dad61c69484f8c32942948d0b94750506430c33cd113b434719070ab44c4786197e20a8b89b94e4944154f28214e8c83e89ba1a2f48c8a71422b49e9ae09b4342dd0b15a45c9e8db0fa1665e9721c63546ba62142142829312be44c9191747455)))))))))))
(br 57
(br 153
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 5 22 0x354ab11332caa89325242c554cf28248c9b88e98a226959052224bc33d0713e5344bce30e32dc444c3)
(br 60
(k 7 24 0x2264ec988c357c688db1c64ac748d70bf2ac628a5113284a08a0a0e18a9b89aa4a20e44d5509b93651c3887d2622e49795525232c628db16e868918e942c2f48994f4644ec6a88717a4dc469590ab32c6188914a48c234db19e1628393523238d05)
(br 195
(k 7 26 0x1110a118a444bf0a14d46d92911b45c142234bf2564a49a8a513636d510d12222e49589b21a60cbb88f14a4a54313d5cc5b89baaa2b2a0889a0e42c978858db4644f49a8b71d24949892925e534528db2e645c85a7629e4ac3e95b11e5dc4495532a21c434b914a50c9a853cc318e8f852a3242c2e4db19e0fa5993720e2daac8e34144c4c78cf27657d23)
(k 8 27 0xc32562b6a497f2224bcb39431c641d051d235c9281b68fa7686883a6e0b95dc57d6728e4f49b91122e48c7192f1ae8e8919471c63a49e9411ae4dd910ab1b643448d0b5540c35b4a89374149e8bd15a4d4508828cf3549796118a4946b861a2238c83a9e20e35d1911d246465311111aa3147192922e6444390b2aa465130ab2464744453721a2469891f232156a78558cf44c9d8a191f18644447d1711e1aa988d11ae4949192b20e5548c97e1864743e89525e5544348d282524ca8871724dc2fc5ca3e1b6958a50a6a3a859350c325e8c9110c350c17e9d90b2464acd12b2292838e34143d))))))
(br 60
(k 1 0 0x0)
(br 186
(br 110
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 100
(k 6 22 0x44ccb45c4f92926e5549790522243c9187f12f4ac858cf18a2dc7188c96d09e61895a8229e38c9192b2165ad07)
(br 135
(k 7 26 0xa5414ada764a4589312a63549292f10e45c4acb319e48c748c51b638c33c6290d0c54ec5c8a526248c7198627631455a161324ec4a55f22e4d4859311d28e91912320a26c8e95f1a20ca5050b15323c5091935c17e6a89a99e5b4a18c523249513)
(br 195
(k 8 24 0x1ae2945398926a5b48593b1412ac49511226226a791f11357c68871a2e30c9890d16d29e50519086a3644c8b93120e4ac8c97e1ae1b62fc3797230c35ccf16b48c4dc94a3a17e23eb6a9a1965588d1c68286b874a2227685865a2e21a47891a2626e598e31b615a48c6b99e2328f8898d52622dc839732a64ac86898a6e2e46b95523226cbf0d70bf2e44f95f0ba21c2e4c30d75fc4ed1f11a6542926b8e32f447ca510d33c9789d9372da8ea0a0c8505070d742c8b898a322fe8993b29e4344655514f0d724688a6e23236c8f0ab123196344cb9434dc2aca533c4651f0539073544ed1122e2c45c8af9865548c92b2fc2e42e5070f627c4ad3b25e47c598d726a33c5ac2acb942c4391712f0f66185083797252886a3248c6d8e34144f)
(k 8 22 0x9b8b5a46344b985fa2e19622e55a8226e8689291342c44ca0a320a6972858bd17e47c9b8ab068a766192314f4648b8db1c68285c897942216558b313e47c8993721a444718db12333c4d4919172325f86b93710e2fe5c90b13e23e618cf2ee48c35d0713b2da8e9171b638d0506435c5b88323e41ca794327632c30d231172848990d26e26e888e31b633c2468992b2fc25e4750b2762948f8bf0d130c91883a3245c6d8e3414430bf15544c2fd2529a30c9e891b52282b685fa9e20e52861ae61072fd1d10b2e44ec89a6218a4190d13529e5051915f2762aca785596647c4188598645c35d1924636c71a0a20a48c898952624bc8c8b14dc4f))))))
(k 8 22 0xa194123253c929371374d45953b1234c4284a08db4f448d4d21a13148c50a3a27650c44483a464ac8e90d26e464bf1371ae26e42c9a8b325e35c8c98648c32cdb20e38c8ea0a2b253cb691710b2ac8c89493d1968989aa6e1d250489a221aa98861885a828e888a1a38c6d89191315f45c868b31424ac8c97e2762fa434b69552922cc6ba3e48c4bca0a162f48c8e31b68287a22219e594aca465dc5c92f2be55447883a824644448ca9e156444859ae222226b59414743551f11329a33c30d3b26e2cc9597e065a766195913641c8c8d724638c6d91d4158713b28255444d4f2224148c959262222465170a121c4dcc511d38c464c3324738dd))))
(br 42
(br 110
(k 1 0 0x0)
(br 189
(br 115
(k 1 0 0x0)
(br 81
(k 8 23 0x17e4dc44cc324a5f4b690b19250444d1912b53448d070d522e988618e91668e8888c335c2ace30bf1565c8628b92328680de2f8db17a2ac599072e46b8d10a22c42e4a114a1746488d0a11aa8e8e341448c48cbf23235c2e48ca2623a8385e9192aab0855a5238c47491919123444b594124a254988e34dc44c9b91943432c4ed231ae30c858db1c6475050e3186294c970c4145f8db1ae44471882a161a2918559231b6ac85590e18a29e9b8a517a45ca090b1ae3a49193d30c26c918e914a2ac8d0d71868c8c91371aa594508cb15a2c46792924a4f4868830a135c598a519238d130c9246504748e320a8e8558c91c62c4688d74c43d0bf2221c66494115642c868830bf1f45288b88898636c4c4d11d22ad230b72762ac718cb19e21c5251d1868286d8a52628c826ccf07d4148c8e335c79)
(br 69
(k 8 23 0x9d874a824749b91f11e44c4dc718bf2842fc3297223a2aca0a9e2822fd6d14135c2fc6b923554434898bd4642f44d90d19e21c3789f1ae2544c8d10a22c44eca10ba2943448d09f4750511327620e4ec89a465b46b8918a124a38c869414dc30c6b90d1668c8598c31ae2b283861a46276b283e8ba45c3d8a514d234678db1c64750570c1f48e8bd0de534558379c627c6a92f16e33cc90bf1aa2b4588b713e534718ab1ae17e86a620b32e43a5231861ec4391d1c610e2fd0711f246aa86195544c2e42e53b23a38d370bf4c430cc9057196204948d50d22ac748b92942265293146430c2b51914233c5589313e1bc538bf35c79)
(br 63
(k 8 21 0x618b928248cac871885a465085f8a15b442d551234c48c85f88c9426b8499230a221a618d70de27c4a8991620fa508a50b11128e84a8ba828838e92344142cc718e924a344a123223a4ec5290b16e5590e17e30c8e91912a2b4588bd1c689832d1d1c66486a85fa26474649170d15045050b11338c6d8a09ae14a2646b94120e36c74a4614a2f4648db4641f42e49b0c32644f895099344648b114a2348ea0a1e8528b3141474898cb10d2643788695627c474b710b1a22cc918d52e453d311311ae3548994e22626c4f91119242ca988714a12667ad62169288284da262cc9b84c956314a08bf2221aa9188d2164944f8c92326185f892a868b8e311736d0f)
(br 51
(br 135
(k 6 19 0x5c86a9050a54eccb2223245051d0cb23c4f85c97e1d24392319e24633d1321618217c448a521648c648cb17e44c4391919e27cc31b638c2f4444c329e4c45c8a51a21c45392f16233caf925216464d7)
(k 8 28 0x38c8390d23a0d14349791d1c633d0513547c4146d87723ab686193e13b414838b328248c9a97e089415910bf44c478618bf172aa8958bf2362245294323e2b44193d18a2f46790726a45c929111c644d4f1130c530cc90bf2462ad311131c64c49588319623c48ca51722ac9786a8a397e86a6e1b622e324919864c5191191410e230d0526e38ca18832221862ad230c32fc2fc9b35c4ec6b92b1c64dc8994d17a2b42dc5597e1b62ac8b9131862fc6494d48c4dd0d1172162f4868db4642565b89b12b2fc4f8cf0ba5f48b8cb23e41ca984da6e4d435d432461ae8c83e8bf2f45289d91a2564bc9188714a5048ba9a36c35ce3415c3082a761828e94117a2c44a8ad18a186354919072fc50817e294b71561bd05282314b90b918638d370e332432c5f8e34c44c45fa322464dc5f8c52524445889515a2647185090e33c64a2628626c2051917e2b45090b1412ac2fcc535c3d))
(br 135
(k 7 25 0x33c264d73522943b8d517e1f44781b0d72e44a5131134944f84f94147426c8c82951b226444d717e48c4f9861862ac678e90d74ac4791f20e3443b89f2263788993b17e23ca98ad13e4756b10d15f35c6188723241c8987753c47461859a3e5b8618619724646292b28644c5f8d729c47464a6238c494db052a625343e8bd18a1ec9297710e30c85852ab24ec6d91d19e38d17)
(k 8 27 0x12323a30ca0891a7a5542acbd15a14948c8e91a20e4ac92ab21c64148712b246528598c310535d370bd23a3e88285296e2544988f26e2ac628e31b62b4830c312b53cbf0bf1b632c618ab1ae314a083ba1623c30d372e448c5f94f22e30c9290b0bf345130bf246988a792510b2266185591a48ca09311b68c8a08c30c344cc909f0b91bc36ca70ee2dc478bf08309f2ac5f87711e3446d92526c35ca786ba7632c6d93723a1bc5f0bf1f435c8e90e20a2ac7494a23a414414d12344942fd0d27a48c2ace311a3a4c30bf1962cc52a2622616e919172822828583e9c636ca11231c69888b91314a30cc90c310e4345994f20a17a6b8db4643d0cb20e2b4588b317a0fcaa86d8d12e43e86f11e3143b8cf0db48c33d370a521c618e317e24a23c3795f2464dc718830c33142ad0d0c32fcd70bf0ee2cc538bd11e2348588744c38d310a518664852868a0a41c658bf11345c5687491a434988db46479)))))))
(br 153
(br 115
(k 1 0 0x0)
(br 81
(k 8 36 0x4749b9410db21619e6185d23a4d455a0a2944dd1310d1564685288d554314c9105192438af8b920e224aa8db26a324a10b906f2846490620a45c64a3220e9184d8b11866b88690719638c689350a22644a8b114a2ac438e924a2b49e9cd12557c629371075046b82e55955420a618b31b635d4f0b91b645ca09236443a48691a27648c6b94229e8c8c910d26a234aa9191928989b9412463247190525e8e87a22e4dc9e8b724a534aa90710748c869191ae9885c8871116448c8a51352ac6485ca9a2324dcaa90b1664bc948e31563257d0afa1a8e94113119e3253b13b0652e44690710e1ec598cf23a38d052461562848c95535d870c52da2ac649251d24dc9197d1c641c41cbd14a1d24685f95a29a9893d1054644d49e85ea324dd1309b9d28e89d8b915623a5f91943450c8691935c79)
(br 69
(k 8 23 0x30c414b923a314a088f97e1663e8d713b42c47c4753727636c718c32aa35c4194115a4d859a26186524aa99217e8385c9051ae8c817a9d8c319e38d050a611c8e841cb910d4748b97e2764a8afa264bc414ab0bf35c4148394d5044745b94325642c468cf14a6485e91329e8cb8620e4752308e97e2945588d1132b48c8b7286494b694d1ae4353108897e14a649411ae2268e86ba622268b883a1617e4c50d15b29e4c51914119e2be64a7625e41d230890bf2cc528b2ab236c558cf1c64750561c30c42c8696641491889a7621a5c8524c91724444a8ad2243a4cf0bd22621d07113172988828ab1923a4a5082a9e8c8444bf0bd464868a735c79)
(br 99
(k 8 20 0x12320e1569b8a126223c8f91929e23a828ac8c31065c8a18d70d74dcb688d23e4c48c94f0bd21a475050f44c44c50726e43435d1923e33ca78b690d17a475051e421aaf9234ec4c49192f0d74648f8cf29e29e2945593510e4642851d4144153b13c08e20c2851d4144dc5111d504568619ae29e29ee1a320d770c8ea461d24748d1192469882ad3710d2849891911953c5c883886a32475050f414a659414ec6711d11d4dc1bd05050ab2aa87126a47c4dc5c8db1ae3154f11f234a193110d2628c8cd8a12469d85619e2346590b1aa8986188ea26648658ab0c5474988b319244c568b111135cbf)
(br 51
(k 8 25 0xd7107324445372aa27a9894f0ab44c48c57c9aa265545c97e17e30d0d1310b944ca7a321722fc2e4b70fa50c5e8cf11e2942e8b6a5621cca85ca3e21a8c8d111d564838e3414284889231b6226619410e942c505170c518613e8e99226e26e6aa1a14a2168994f4641362dc618b94342888691248c53d3732a29446d1928621c2e51f0c33445e8cf2b241c6d8e3415c31051c63143285f93623a9b84d8bd27a734629b91b65f48b97221c5094124617a2365c8db14a4749a8a115a4f46790b18a494749412469d8434468b70fa82aaa3248387190d4c44c45fa321724dc4dcc327a5548ca2619e2fc5050b2863148c8a735c3d)
(br 33
(k 8 25 0xb90db20e33c4a84c8b94348f8d11c62b62acc3414439410bf35c5688ea461ae47462a6e1a21a25f91a0d1196828e924a36c678d72469d81bc68a0a21a5f82dc618ab4148e90726a7346da9e0b94346d90b5542ac870c348c2fc919ae2465286ba8221a0fa6b9421864dc8d0831962948b8db2162f48e8a115a21c6293d24a3a4678d72469d87a23a648828a519214a5c92322e36c2ad0b4642ac8c8e321a98857c5c97e4dc868951322b4588b31921864395511942c6b9112764a471a2628248c8b90b20a23a5b9350c321a36c97935222314c88d723aa789e91d1ae1c4a1a6e1d24682dd0d1b648d3b10d4c44448588722e898a48c53242f4a791346479)
(k 7 30 0xbf1861ec378cf16611c558991052da868ac9061742fdb92fa1725293d0bf4745688294223a9b88711a23a918c90e321a9888ea820c30f62950521633c559251d24c491a76262415190c90a132c53955232264324509aa2b4929070ab1868888f1c689888923106284898e3196464d7)))))))
(br 81
(br 115
(k 1 0 0x0)
(br 159
(k 8 33 0xb1137284929952822f44ec899562b4474d70511f435435ca11564182acad2942fc509721561725fada26ea784689197eaa88588f97e41c4dcb315648c8b8e31b68293114910e6485e90b28235c98a3217e27688883a8218a6486590b1d238ca793b23e8b8a50c31a23a52307d2aa9882c51335c4dd0d0c921636c97a3225635c8592322e464838e31b682b862225348e96b29e4ec688d71622dc4dccf2a617e869291663a42fd5523e4bc958a50ab504719071b642c444618899a235cb58e948c30c688b32b235c41d0b24636c7191d41430cc91231925046ba3225653c649194c43d09da1620a618e91b64dc7192312317e2469e85faca53cce96d21a49464a2614a276a094f22e30c71a3a26e3253113112544d1912318a464718cb35c79)
(k 8 20 0x989131aa0fa658b72165045983a4a54644144150b1062845588397e3545b90d1122ccb9046996648659071d2678e30b92466d89b850d2344c5390523e3a4c3105123444618ab2324bc719ae1d24ac9d8678c744c658db0d14a47186aac22bebe8949232b241c928d54dc4750b1374342c49190b1b638c8e8a517a82838c873244145e90d1928c889937192534858aa8cf27a35cb592f2b24c4be94d48c42c8b8e32228e85fa1a2ca50464a32276276868d716638c8ea0ae184d9131422fc9b844d232829a85fada08d3447494a13744d550a532450491a3a15641c6592b35c35ca6a1a14a325190c31ae276859231b62cc7191d415871070c3414918b31d220e958e310536c4ed0b0c33244acb6aaa4645545f84698635c8e93d1c64345987d14e495130d51c6435310f551)))
(br 141
(k 1 0 0x0)
(br 159
(br 33
(k 8 26 0xc344c5990b1233a42fd07105216868859260ad4dccb113186648618cb15a8c85588997e50c9589321a41c82861a1626e17282966099474cb113186648658c34643d0c321632c989072dc3a46894118a2f43e90511a44c3789f24a4c46496b29e29c44ca19532fc2cc8596e1a247491a2e1562dc9a92321661a1e15630c5990b17a48c30cbf0fa2165c86a95553c32c5e98a19ea19051430c3314659ae21a5b9310c32266488392515a8c8f239c24a29c739726d85e8ad16e494e3)
(k 8 28 0x1231ae56c0bce92d64943d92b1c61ac8f8cb21a41c6d843a1612b4dd4f0bd46442cb91134ec47c598b9a564dc918ab2223546d8e34142ad310c332444c598cb2fc2fc918b11aa45c5e90516e47c7488e9134ac2fccb10538c48c4d4d12d6494a094217e838db1052468585094920e504c90ab1929885691326236d1919c47c32caf93613689849a6a3145988ba8629e2868b91125e4155b16d5ac47cb70c328653d532460b92dc65a561366d9191c60b94ad0b43c7388990b20a4a4a988d20e49430ce911733c8688597215a8c88c9ae22630d4316e16e9884787b14e35d2b14f24632c619261ae44ce30e921a1329b8d528262c9192b20e414988d711e2dc2dce314d31441d6d2324d88b9b639c79))
(br 168
(br 115
(k 1 0 0x0)
(br 21
(k 7 25 0x30c55859a1a4744152910529c9294119246483894a161568b86b92921c3247d12965417c4f92929444c9289b0fa3445b91e1562dc810e923a6a8db0d738c29c1bcab17a2dc5f9721a220a3a4919861134dca091f25636c468e9264434a10db1ae44ca714149448c828a121c2645089518a2b4478d71b63e8868db2e42ac82a2e292648a7913464670d10cb354718d724a43531)
(k 8 25 0x8d0c332c568e332255433d1316613644ca11562fc41491885a1a4f4ca8e335c20a9d91320c5e42ad234742fd3110b25649474a822b24749894d11a648868c32268c8a092310b35c5b8bf2e42165592317a2c4528e915a20a418869a21f4474a1262246898618d12fc4346d9072265392511317e8b835cab20a23474a8218644c598e332430c89a32141162508bf15642cb90f4186a0883a0a42c958db1c61862e48ea4620a36c9292f256b6882aaa2462f4bea2622638cc911319220e6ba32256474898bf0fa5cc5c94d1795644759124a5b4aa8c5a9e2be4188b90b324868d71711ae8c88e8c321a36d0570c41c8c92321a98844482a7648c958b920e2228986199238c4d5314dc48c9893722657c26246a322229288c8fa246a690d0a698626cac8d720e828af941474294a68bd16e2348c9920cb30c898ad22e2e4bf61c8b)))
(br 69
(k 8 25 0x9193b2862b6689171ae30c9e92532227a3a54110b1b64f46192522eb68a0aaa2828f891a260d544c8f91732448c52a320e948c5f8c327a20a8e8872e635c56474a822564bd6d1412564191f1776442fd1314155438c8f99214a4f51970c2868295522638c6491d1664eca09071b6a786489aa4646486a62246196618b6ab64c4505850b9314324b315a226868829561aa9e891a3249446474a6a28671a6e18648c4bd1d1ae5fcb699117222e9888f2aa53caf9130bd4644651f113256444bf11f186464499070a62ac918db1c68288f8e31662dc85919325871350a54448e92b1ae24689889a8667445d3d141246838af9232aa5049492f29a4d45bb2e222b688991d42c2850d0bea264c5190b921a2544c8b10ba294468e317a4750508918a254719923c8e7)
(br 33
(k 8 21 0x1862aca18918ab42c504b313732c5b8e311323a4acc921a1862f4468bf1928c886886972534ca8a523e2345e91d20e38d0512312b42c748a096645c8f94f0c54345b82e52b29e20a9d99623e64885a3238c30c354a12324a4648e344c32c9294f1a29887a2562e424a8591135c4f88717e44c91885a524c42945f9aa16642c919862dc2ac5994f24a3446aa1a38d0f12327657c929b639c26c6296d14942c9785fa824d45054f286226216658e94ec48c85aaa186828858cf1861566289197e44ca18bd0fa294414618bd2e4d70b92dc9888b8c332426cdb1ce1ae42c8b91326239d1913d38c79)
(k 8 24 0x5b8c316654c6b8475131d248c5b94d19e5585546520e3e830d1320e20497ab219644c8f1174c44c48887d1864f464881226b090d0e910e30cd511d15a35c588bd0ab2fc23ccf21a21a5b8c30e917e1ec619021a248ca6a524c4142528b11322f4d50f4738558749860f2918cf08ea262b4cb11d4aca1862a1639c5b85b8bf2344954d0cb2163a4618e754c15a8991f1d29483c8bf1663e8988d71ce4789594316644c858e71022f56111d20a444a793122639d0d0c31d21f4d513c44ce30a536c2942acd71062349295910530c414918fa6a436c508c35b441491aaa22e9888fa262264c459a32186648598d724a5f8e731c4144191f25e4c42acd716e112328528de24683852a8236c9b88397e10b43c6d9372cc4c49e94217a628e70a0a1639c61925464b9))))))))))
(br 207
(br 69
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 60
(br 198
(k 1 0 0x0)
(br 153
(k 7 22 0x41c3795f256494558e915a4f47194126e4746b8a7a321c6989131112464c4aa9192fc2e49b9191628683e9921b62cc918a518635c9885ea3220a30c8c8db53c4451310723a3148990d2329b86d9234ec42c5288711a6488620e20e38d0521a36c6b86da322328989d94122e5f88690533c16e9e992232988838e348c61)
(br 189
(k 8 22 0x8288723a2ac9a93b10530c628ad0c323426cbf2261a238c558e91b69185c8bd1422b4748ab2942fd310a71564bc5f94f1b64c51907d32448c4d8a71232e44757f25e20a5291f0ab554478bf1052162fcd712344c1968290b246434558db4642fd3112511d35c659311c6315370288fa254c910c17a30d0516224c3d8479560fc35c9f0cb1bc4694d26238c46523091a0e5b8219b613635c6199e1860865c8d72625f841d0515627c3788d29a4c471897a4636c41ca096e24630ccf0c317235c9897e008528c532461)
(k 7 23 0x4146d8b716630c718ab10520e858a194f55498855a2631444c749352622dc6d8e329a918898d726a53c86a321860ae5291d18a4681bcb91532fc8e8b318a2dc204bd1061742fc8f15a234948ab10743453c89a324c47186b81698632c988e318a9b88609b2e4a692315a1c49e8bd2aa44c50c5997e26ea78618e34d49886b8b347444cab0a51362648d0ab1426289896e21a35c8993d4646111f12a38cc9))))
(br 0
(br 51
(br 171
(k 6 17 0x20a2dc3a4c31062945086ba1a45c4150b107464464c911d48c32c86a6238c4649194707e56cb597f21611248cbf11e47d131b61b644c9194124a3a53b)
(br 153
(k 6 16 0x6d8c328229e8c91f13e23a988cf11d3244145f0831922846d8b31f44149b03da0a9d883a461722ac6193515a4ac929191ae5f82fcc326e46513)
(br 168
(k 7 20 0x5e8ad0d22348993d10519eb68949051f433c8994228220c5f9722262e531061a6e4650d11332444c829231c68e89792b28620ca789f0de4ec67861a4644c648658b71ae8f89d9b62624745392b38c44c558d723c48ca691f19623c6a9072565f80e1131865593107e2e43e89b0be55450889a4611a67891a3a47c44c7199223a4f89592320e32cbf0c31c61c66b91d4140d)
(k 8 21 0x5f92323a2ac6293511a2469890b0c32628c830d2f2be4446790b23a20cd71231352fc4d51944c23a4ad051b638c8f88ea464d48588d2622625b51911917e6b88ca2622244c4391d1ae41423a6e038508d70c348c558b718a23489886a6227a435191231ae444928ad27a4c49a97e3085f8d722245c418a123a38c6d855a162348986191348c48d3114f2264c4348751024d445d3d21a8c83214214a828ab1d248d3b11314a38cc90ab18626e2f86f1ae1b68c9312260de4186ba3e2624786a8529ae38ca11051ae3a4cf1131c66489293b1ae324898d520e33c988ad2fd7b))))
(br 48
(k 8 23 0x282919ad24a4648593533a5f42fcad0ab1742dd1d11123a2b53710b5344650d06b97e465550ad0a12fc749412164743490d2342f45c83e94a41c498cf15948c2e88d12947471a0a2821c68e86d91d18638d052aa2166b88f0a119638d370cb4c48983e90d46430c9d8b922648c48d3d0a12349a8ad2625faf62464ec36c678ab18638d050c320c6888291e2566b89a90d2229b8508fa23ad484d90b26a47ca78b70a2234a50ab0b9194598831424f56d14f554989131051028c86191329e2cc988d72fd570db16e30ca086da3229e8f9131110c34148b97e1864685f8a54ec2fc8ca621ae5047499e1724ec8ea46998898a523a38cc9)
(k 7 21 0x11720a1c66b9130d72261ec589232fc50c4d9860ca8e8918d122635d0b04f97e1bd410a54d442c899561862e45596e172284c505989f2761948e8b11d236c4388914e2b47110542c9a8a222642c5b99217a226558c917e45c918db46438c44d190e24944d8bf20e35c68850a1a9882dca50b726caa8cf1b65f4ac92518611e8c852a6a22ea688c8cf5b48688b8ab1d238d1d1ae418988c323a44c5592f07b294294c92821a48d)))
(k 8 28 0xab06515614a418db1c64d50503357c3b89b13b27c504cf10517c47c678e91c6438504a50be28818ca51bc42c419ae1ae2dc9a8c52a2aa84d8ab1ae38c7492530c1a25287b14241c748c515638c8d10711c4349d95b0c34749a8d70f645c9e90724a20a958ab2fc414528c52864d4948d522238c83a6e17e56d130e30c544c9590b14a6486889b12b4ec7191315f30d2306b8cb18682846ab661417d0b0ab5dc648bf22e48c6da320bf32c5989b9c63248c8b721a35d31)))))
(br 99
(br 63
(k 7 21 0x4dc61862a824345c8d724a3448c8838d11b632c508e34142ac8ca26156354bf061a464c49b91127647c85855a1a49468852a3226e35467a2635c2acbf0b314a4dc504c31ae48c30d2f21651c9493527645d0519c2944d91122636c9a8ab10e2e46b90b11a30c8c84d8c31a25646b8db2ee51c859292764d471917414490bf3246e8e7)
(k 8 24 0x41c5f9351ae4dc47d1121a44c8587199214a8c8618651922ac3789911a4ec8e9351c645d0512314a65c9496b19e4749b9251a21ae8c88f23e53c9d8688931864744693527638d0511944c136888d52fc30c71992308dd13b0e330c9891d2261a29a85b88d15a4ac979172946b8dd0d10fa2645398a1a226c8e88d1d22544c47121a2b426cb90fa35c1565e98a1b656c978ab10e30c6296e374610888cf26c288a51314d43788d1ae1662ac378e330c2351d11f26236c9786f10e2ac618c52dc44cc91ba06919216878e708d24618c978db1c644c618b30fa14c0aab3a878d256ca090625444d190cb166474d71051362cc718ad19e508618d726a3149d91313648c4f8cf2ac648918d52fc6e89185ca0a35c8b8879861bc30c8d08d47430c8ea6a1662ac6186f1ae528629431aa2fd130bf3242cc5290726a4c4649231b68c88691942c6e81a39c67))
(br 63
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 189
(k 8 18 0x9b9231c62cc5283318614e32c498de2464ac19d0d11e21c7195626e36c9186f24a38c414c3316aa8538991a245c9d88ba46494a10c31ae32d191374c448d1305ba464648b8ab11d4346d9061865b4444b311e254538318fa2b43449316e186558319962462246b9131825c84ea6a2469897e23a41c529921560d25b4ac92b17241c9897e1114dcc91b642ca085ea4a1928b838d1320e3a46da461922f46b94f16636d190a0a361ae9b9070f64ac1bd0b10d2ac2cc6b92b474919170d747c2ca86a760fa6d8e34143d)
(k 8 26 0x9b92b27617e899592aa48c30ccf16e1868c8a79b638c4148e9232226b84150d24a41c649231663a46d8e32da5548991912335c35c6197e125284378ad0fa3448997215a26c528c516e2e46d906a889589ba2645ca994315622e858b70e94ec918e30a532445d1913b36c56c5090535d3f0a71c632468a622187a1243088b90523a23a558472e619456ca08ab1665c98b2ee48c5688ba761a2be88e9421721bc6191d1564382e44997e36cbb9232fa1bc5093b1f44348d1072464dca50b314230cd70a50bf45c6d9061ae295190bf2329884c55f2aa4eca49432528984c51d32575))))
(br 33
(br 115
(k 1 0 0x0)
(br 135
(k 8 29 0x8d1361bc50ccb0d7292858a72be3148c9350d11665048c96e20a35d4f17726a444918cb23a5f824d412764d46288725e27ca98b7246b584348d18a2fc6b9232163248c98622242c618a149418c4dcc31291dc26c9f1896541c95f0c353c32cb325e23ea09530de1a230c8f8bd2823a46e91a1362fc6b9431664bca70889290d129443a361bc978ab186374b70c316632c418a731448c618e9226374508618b329c8e9311c43148fa6a4649288ca161614ec97923216494a7a562ce4ec958bf28e4745b91f1ba41c979535ad7b05ba765649a8931ae54c2346298648c32d430b31969590b23224644c5694f1965f897a4a9f832d252323a5171c624a53cdb)
(br 110
(k 1 0 0x0)
(br 60
(k 8 25 0xfa5549183ea3a3246184d88f44c53c8f8bf2e44ec618db29c928928c31c629d3711f2563a54111721636c29d052628c88c90b28623286823a0e20c9e8e326e4c489885a3a1368892523e21a5f9ae2b21562ccd722245c465131922fc44d23141474469350e94ec9888f90b2dc718465130d52fc928e923e38c6798636d5713d22250c858a529e5b49287d1235549b85ea324d4a688ca1a1ae1aa83a8221a1864346d8cf5b5050c523436c869234ec6484d93723226e59a2624644c719412224bc74a3a9998d0c322244c6585fa6a2348e88398a2865b830d0546443482a1615632c858c322eac8345054ec988658c316e2acc911720a7185393b36d3f)
(br 225
(br 168
(k 6 19 0x61861a46294858e31b62ac3444dccb0f623c5e8cf16641c6d8ab17e82871907226434859ae20a4185586b9074151d08d11f4ec8e8ab1d2a087191314a4c4c917718644d190a120e434948ab0ab42c4748f2aa36cb9)
(k 8 27 0x45c23d1924642c42c749562328f90d22238c6d8918ab33c4c4a18afa6e464959232fc4dc86837a5e2e4949410a51f4be8afaee2165e8a0a9a4d45b8ac91a21a8e8658b74ec42c8daca2763d92322e36c71a0a08f32c5589f1861d230d23123554598b723e4644ad4f10d4c448d130d722630c5997e186718db55c4c48e91332430c2ccb388731262cca9772862768f92b20e2942e44d8c35645650b08d4749a8e341441c6191d5042fcd7041a9e5dc52a322329884d8cf232898ac91d262918a79292b24744786193e21c918d71c650d374cc5549b89b22e294a090711348c505192162824dc91ab22469d8e30c31c62dc8c9921862ac748cf21c4dc9191935c6d85588698647c6b94327638c4ecdb4153f))
(br 171
(k 6 16 0x26e196828e328236c30d231054d430c658b742c36ca794216e48c6d8ab4ec3a49b90d20a674aa8bf2da53c8d14f2168c8c90bf0a730c5988f21a89853d2b26e41c898c322e3a49a8b7474232658c91c635d31)
(k 8 34 0xcf15a29c748c51964649b8772ee36c5986794226e8f8e30ca2263e889ada2da438c91232acbf861a5e1862955913e216478498c31564448691924a2847191335c434718d71421f45291747432c8c8c94c42844648313629c4786f13730c5592318a5c8898cf20a4ac9e93124645c4acab12b32c4dd252fc434345051235543e8bf16d44c434a11922ca3a45590d20a5646da761c6256a09052528e8918829ae2b45b8748ab4ec5f9131924746912319245d3109b18644d190ab20e4346d9191a217e6190b2e5510bf26a4f46492923a2ac41d231c62229b925107226aa85f89bada4c50d05fa2653d1912b19e27c478632164d4be8b717a5dcca85ca3a1f4529432b21368f90710e36c719194153318b10d47435d2316e53cb695912345c44d07117464858838d729e465410b70c3464a086f156444a51c636c48d3b0b714f30c2251d1ae4bc5f53b0b936c71a0a26e38d310c313e2dc528873253f)))))))
(br 141
(br 115
(k 1 0 0x0)
(br 109
(k 2 2 0x354b9)
(br 153
(k 8 32 0x5ba1a11c319252523a47191131245c8397718a44c9d88e9132762e44490719e5f9310d0a0a8c94113148c1f46191932455459cc32323a4ca91721a48c838e329223a9891a26253c5995f1564388290756426c629ae26253c6b91350c25e6b91d42c4749b911192554839232322328587490750438d1711d1864ec8f90715546471a0a0088885b935474ac8d72aa5049191920e19246459a161c68b85988924633c839772b247471a0a1e8618d723e23c4f88f96e4c430ce30c333c48d3b2262224349a97e17a17e8894124641c8585c8c34144c489a32038898a5186648e09250de2f4c28872ee4ec6b8892221669b8a519e284a091911d42c465231255644150722e23a718a49921c69887a3c8dd)
(br 189
(k 8 24 0x414718e922e48c5f9070b943454cd71173143a46b9072942fd310d729e8c89191942c4651307d186648dd09909b216344419ae4ec8989d8d729c4ec5f8d719e44d4f13d2dc7182fd0d1234644688327a44c3d8c91d227c719862be3453111949449471a2e37401065a0a4a45891113221a618bb9ae29e238d519213e21c6191a47430c438d7226678988dd25e2aca989f2dc30c6e98a1d28b865a4a17e30d3521646471a1e17e2cc5b8d519244c3753b13e1568e86b8d633c3785991332c414658d711e41c628b320c44c55ad645c928868b32324dc4492319e3a46489f24a45cc314f11732c6ba6223a35c83a160cf4349593119248c9311338c3d)
(k 7 21 0x888598c341454d3b24638c838919ae1d28e8aca6a2226293113145c26caf86b98a1aa9886f0e323430d6b1434ec9482acc327631898a6a11a8e88e9312dd0f0b71ae33c9a8c323a4448b8aa9d25286296d26e56c989552924eca1a2622630cc90ab06799611a618e943c918d718a38c444b710f4344dc9a9232fc26c5b8b09864ec6b8e341444cc900435c8e93b24a858dd061ada44cb295b15b634ce8ad21a2249293d20e4d4988c924642d19)))))
(br 115
(k 1 0 0x0)
(br 109
(k 3 3 0x20a2469d90f)
(br 153
(br 30
(k 6 16 0x6a8a10ab2fc4f95911d2cc71871a2232445d190a533c8589a8e321633d1309a9552fc9b85ba32324689231c64947495930c1bc6595b25624c5587198a6b8dd)
(br 60
(k 6 17 0x10b23253c618e321a4444ac8ea0a20a48d3b0d544c4349b9232fc45c8592320e2f444cbf24a5343451113118646891aaa26e8688b9c617230c8ca0a03830d1314a648dd)
(k 8 31 0x8b8e92564948c88ba621968985fac218646489aaa226948414b910526ca18c523241c6b9132628685fa4613b1865046788714a829352b250c6b93d22e2768f8e924a41c648caa324c446486a2615647888ac22264145faaa1a22b4a18e92265052910748c1905f9052326198b13e48c95a6e2aa414919c626a2ac9191922e23aa088c8bf41c4650b0c3226294c90cf23a44c344c32342e44d93b18646471a0a2464645f94f2762f42ac61a0a0e34155909ea625088399221a4a48ba261d24c48d1052464dc5f92f13e8e86b93114a2e4ad0bd0c13248c92b21626e2e4a12463e80e19e17e8890724645c8588399217e4dc2acc319e8988691355442c8b8ad17a8c88e8c30b94ac8391f1c6828321922b46a94123a48c4753717a2fc5f464a22246a686190b22641c8d1c6226aa89891943432cac91d1c6828c2008dd)))
(br 30
(k 7 20 0xd70be9ae598b926e20ca986ea464c45f8a70cb50c24c67a7616233c859191ba3251313527642c979532462656b0cb1568b88f96e1ae928a78dd1ae7188e8cf27642c5f90524627648d3710d1726a86290b2ac648929c63a4c3)
(br 135
(k 8 20 0xa193518635c6291921621692889ad62868b86ba62286a78558c34ec47cb709b24a3a46e8d718a2465b95b2321ae4650b0e945c42c4793729e44ca18859ae26ccb01c32c038ad2762649294f11e4c4898d54ac2ac658c31aa4d45991124a5f8508d718a45c6a8cf11a4645b86ba16216958839923744146a8c32521a25b90b113166678619362166b99628644c91935166494bf03432c858d722650c8b92309f33c8e88989b10e4685fa6a1ae6286590b2dc53c3551323242c919860c8e3)
(br 0
(k 8 22 0x28245c6e91926e1bc5c8d712b53c264531052764c46b9072263249b9960cf4148c8dd3441bc6597e1964746e9192a638d6b04ea3248ca691121a3545b8e31d26184784d97e1bc9b8c50e22162f861a464644f84fa0e3747d0bd0bf465250ab12b42c4193b22617c1aa659421869186193615a468b706f38c1c682a3e1962dcc913b1564f8649411c6478918e921a2b45b9172822accf1132764d46a96d2622e4bf1ba06850d052463145b8e31062fc4dd310cf2168688b91a17e898529921922f485a3207d2fc679231d22645b89f4ec48c295192162cc438b71362fc6489313e38cc31ba0c85c90b22619e91855a3a17a6288e91a18a6489f12538c32c8395310645c9a8c5166324a08e324aac848ccf1569d871a6214a4c4b70ab1964ac5997e37461)
(k 6 16 0xc328219e55861a462f442c6590723a4ed05089a325c88285c9864d85098a19e30c8d26220a718869232dc29c50cb31562dc8c90d1965f83e8a5186648dd))))))))))))
(br 12
(br 110
(k 1 0 0x0)
(br 81
(br 115
(k 1 0 0x0)
(br 21
(k 7 19 0x2f4568629071d2918a50c53243288397216e418898c316e3e84688897e23c9b0872622e43e94217e26c629ae172868294bd13d324868ad4644741028697235cb68b10bf132a688d0991a436c61ab21ae2e84f8c3254528c90d72ac5e8a7a3238d05)
(br 30
(k 7 25 0x710c33147485394238c6892b17241c2647d0ab2946d85f9361925b8558c942c28633aaa9070fa17e6aa2627c9793110747431ce929a918508bf1566b84dcbf172868348a5172584a989325e5043e8b71b6434655311ae8c84191f14e27c9188919633c5f8db186216588950b135c30cab26a21a3483e94a14a2cc418ab17eac88397a3244348d1c619636c4a8c946505)
(br 33
(k 8 22 0x23c9b8b90d227630d050c31bc414870e325636c9b94218a26c598e325627c6d91d0de298919715042fc950c54bc344a50a51862fcab1431c62e45891d156314d714f22642c6da3217e2dc37887089a466189896620c2fc598b116e23cb90cb29430c5f90d464444619ae2766d8e311910e30c5f9231ae55af61c623e6199210226e48d132764a48689d94236c71856956156162508bf1b65c89d90d41450491913474414678b11114348e9aea88aa92309621c9b85c94250448c5fa3a10e558a520a226a78868db19633c4f9252269d88294121a474918c535c2fc828db226b689ba6214a6485e94f1ae8ca7e22632c26ccf0b92cc5b92f1b6252618e31112ac528558bf35c30cc91374342e46b94f46435c658ab1864646d8e341557)
(br 195
(k 8 18 0x14a2e4618e911d41caa8b31b638c988619921d291852a32156234648c52165cc8c88e97247c918e344c21a8291123a464d70a51722226b9312464bc4f8cf0e91566188b97e32457c4d4cf29e47c928bf21a89888917216414868e3475510ab226196828b31a220c2cc4d89515a5f85299217e44c8c8c91b62cca105291241c598831422c4a097248c2fc509192aa6ba661594148e88ea823145f8b31c630c2ad3115f2864ad230c532436d5523226e4644d9292b64ac9d8ab21653c91a261062845f8ab35d57)
(br 225
(k 8 25 0x18610e658db15635c2848321629c5b9190589424788ca3e27c4448b93711a554599192fc2e4918c313b5646b91d0bd23471a0a23a294c905ca0a2fc2fd13186204628ad11a0de2fd0d06f584479291c617e282678c31c61bd370b916e25462906106528918bf2ac2fc618ab18a6b86194f1ae8c852992bd85b84ca46196618b91062ac41d4112342c48ca50a532448d1d0bf2226b90d11326253c5fa3221a35c7191d415510bf24657caa9431d238c9e9591ae4349b882ada29e838aca1629e8c88ca623244dc8c9230a13448f8bf2da43492a26246172a086ba0a2fc8b8e31928ea7e2262fcb5891a2217e8b868a1630c5588e8ab504528529922226b85fa1a19235ca78bf464172858659a230c8b91929e2ac6d8e341557)
(k 7 22 0x14219e5f94d23a1bc9a86a90e30c2fc512fa5042f51114a2ac1f50b09532448c6d95f15630c7196e20e48c6191714a42c7494123433c475110fa6b846a1a1171d26396126e54c658b725e36c868ad2824c46ba321c61368597d1660dea68589865b42e85f97a2942dcab1924d435d1908723505)))))))
(br 99
(br 3
(k 7 24 0x294618d71422e44791f55c654558c52865056d1571c6a7852aaa2ae988aba2620a8c8c222635c9a91d2fc44cc9004c695109214e2ac9d8559ae47c2354f0d71f448d550d72844dd3111e2628c8748de276232558a12941844c4a12e447433d071114dc8691929e4ec4ec8687d2b2474838e34143d08c8028987191910e41cc905e90526c5c91315a2cc588c911135cbf4cc878e7)
(br 69
(k 8 23 0x838e94749d9251c630c5590d0c35cc70cd70afb868c841d0527620d6d10b29e20d5513b4c4898618a1aaa4949e8ab26a1568882848d474284c54dc4dc8c90524636c718c30c52ac4746191a29e8988f13718635c5c94f2be1ae3a5410db5b453d5514f47c4353114f46453d1311923c6161c0fa658b32fc554988c31ae49448d4d27a4344a47d23a20e48c6d8e341420a008a0a3a47c314d714155447895a9e0d72951926244c2ac434d71864c48391927a4953719c30c91891a3a1566b861a3e5549888f22626235d190ac204b90b11aa5faa220e4dc8e8ab28235c2caa7a324ec98871a461568984f8bd1565fa661c6648e7)
(k 8 37 0x30c21c82a3a2466b9a908294248ca50d75b453d5526221a4c51908920e1022f97229e8f91311e20e648648d52225f89191325e41cb995f24a5b4bf94f1234dc38cc911e47c324bf0ad18a2fd110bf4343245ea3229a14a9d89da1a4745e8db1c682aa20098d11d22e2c45e8ad0a26a44d97314a29cca94d21a57c4756b1a230caa94124a53cb686ba322329888999219626cbf0a12e447c8e8d729e38c6da0a2624ec354cb2262aca99231d22226b85e98a38c6d91912b42d0f4fc7385670c1e845c8c81e83f2ac2ad1311953c38c8e99211d435050a11929d8988d723a20c9d8ab48c1365b8bd06f30c898db2e407a5589f1ae2b4898b11922e45997e3383153711d2849888f23e17a8c8b920a20a30c2e51953c41491a7623a4c448d3723241430c55882a32a789891a1721566b91d2624382e5054ec2b0a1088a7e55a261c64648399210526c5c91326a2c42f4d72fc011ce99987)))
(br 115
(k 1 0 0x0)
(br 69
(br 195
(br 100
(k 4 9 0x898b111a464c319633c5b8a5)
(br 54
(k 6 13 0x5b855972196678db1c62cc2349198611aaa891a6244c44c9a8cf20a26cbf0b691123a9b86f35c414858db28243519)
(k 8 21 0x22e2be919371ae26aa190d18a42c44ca0a3229a2fd550b31b633c628d72842245987b14a2842948d1b648c5591723a38d050cb1b62ac718c32aa35c8988f29e26253d190c347c44c8b92b2fc30c35d0b25648c6d8ab1c682aae23a3148c90b09b26e4645894219e4388593723a5047191a2829d852959136475051051425046b91d0de42c6d8ab166314b90e348d331072461968b91122642c86919059a2645cbf0bd15a17a3190b16e2888697d17a5b48e86910e42c7191a21a35c838e323a82aa216e18a4445b9862945c8d70bf50c4d9070cf1c64dc6d942434858a79414642f4b6861a9a14c4990719e36c918e323a828979071b64ac5f9231c630c8f94f11e186aa85cada17e8984d8c514330c598ab26a9b8868bf4c44c4b70d72628caae19e2ac5091d0de20c62874907156a089d9172fc2fd130d113b4153512b42c35d191194c438d234cc61)))
(br 225
(br 171
(k 6 17 0x4bc868d723e4947486ba0e2cc4aca7a3236c718444bf44c32c828cf1c62fc2f4c3166465370c3226918858e314a464c908d18a42c888e926a2dc948c947423a5f92f23e5b45b8c921a46531)
(k 8 22 0x35c22255a8248c718db19617c4f8cf0de4dc44c4748d3225548c97e1aa36c5589b28235c8c9232842cc528b11561ae5c90b1b630c468588c31666891d2ca19e53cb886f1565b93514f2da8c88ca2e38d051591ae1ae8c9131414ec4653129a17e868498ab16e33c4f8e91b638d230ab4742fc30d232524947190d2824653712f23a50c9b95326a2349d9231262ac6d853d0d156294a995926a48ca098645c5f465a3223e71a0abd89185ea0a44c5f482a3a21ab699110535c48d5523217e928899191c64ad4f0ab21641474919246a0848d1d2762fc47c86a0a5b4505550bf44c29519113256a78e319c45c8ca6218a44c618b917e4c471a6ea882dcc897e5544c51911935c2fd4d21a17e8e8899232329b828507156465410a12462fc67889a1641c4650d1c64688c99517a16e56cb90f61865992312f474679591c641d054cc48c628e30c63546790b16e444c9))
(br 51
(k 6 14 0x34438d3722611a5f8a093619648ca11411425c84d8a515636c619291a238d0510b11330c91aaa17e48c8ba6217e38cc90bf19636c8693d2628c85f90510d42c2f5190c326cd7)
(br 100
(k 4 7 0x1961328f90b23238c468a5)
(br 48
(k 8 21 0x15912344ca793514214252889ada35c2e51d21a2862fc9a8ab1113153712542c5b435cbd1261748690719e48c7188d23a8284d91d0cf4147185c94e0de5b8919061d24ec9f0db5b430d5523e1566b88f0d7246a091313b1ae30c569172264949e9352fd7b11d1864ec6d8e31ae2cc418cf22650430c6b91322e5f89da469983a52328226c5f8d732229432c718d717e36c859420a13154f0ab16e30c6d8e326a8285350521a48d5510516642c6dadaab8838a12aa5b486a6215a43519)
(k 7 19 0x2463282f5591232e4bf0a217e8984c8715b45c4a509f47423c498de2269a8ab0ab3142fc5c8631622ac6294219e35c2ad4142c2ac53cbd22645c918db4645542fca1232435310a117e2ac718a51d25048d0619132fc2e53b23a21c528d70bf314868629412ac2dd7d09b18a204589231b650855a162262f46b8db4642f45590d1322542886f2460ae4d85f8951f45281c51d1ae508224bf256a688e9c68285f991232988619051961265f8e32342b))))))
(br 195
(k 1 0 0x0)
(br 33
(br 135
(k 8 30 0x22627c588c91aa54c918c521624c5e8e90b729c599252621965c8538fa19ea0889a3a20aa785b89b19e5f9171c636c14a4685c97e31455919216324918e330c414858d12861f45f8c514d20c50891a7a4348c91d35c4ec9894d1aa44c8e8c525e56ca991111b41c8b9251263a444c9897e0cf26d2b09315630d230b909b4ec89a864644750b09936c71832c930d148caf91d25e314504c324a256858af94e2563791935d7b13b1ae4742cc4acab42c4f83d90e1664786ba9e2fc898a9a4623a4eca78cf4a49886585c97e6a88f96e1ae44c4950b246618828cf43448caa9b638d570bd12b4a4be95311e42c6193717e50c919130ab20a868628b117a42c8c9170e224c4a9250d2408958b720e2c45f9aa18a2dc528b32464746b90b2325c89d9b638d3f)
(br 30
(br 171
(k 6 22 0x1928b8ab28241445d4f11d24ca99770d24bc4f88e96e2fa9d9232b221c4347499e20a6d8e311306f4f45e88d1564c48e98623e42c9290d0ab2fca19070ab2cc414e32261068c89e8e3284d7)
(k 8 29 0x23a36c7189190530c36d6d10619e17c9b23e13b45ca111e0d12dc918ab2e42e4538ca18648c7d0e32766484dcc35545f88e9174c430c6da321922fc918ac8bd21a474c31c689852905132216508d10e217a5f84d9062462fc7192f50c5385c8cb11e27c6f1051868c9ae1ae276658c314142c899291b638c4dc558e91aa2dc6d8e348c86836d3b0bf30c1354d0ba324468bd10e2948ea0a2464c489a321aa42c8c8db2524dc918c32e55105c91d4145e93524a3a4718870d236c8b91111d2fc8387d2165644dd310a532430d7d10d46429c8b8c923238d132821062dc468a115a4746293d24a3a49891310e33c64a7623241c71a462464dc5050b226464d74cc444475370bf434978e31d229c9285fa9e47c1ad071375b4a089194145c2fc55a621428585ba3236c48c89a761864ec41d0b25635c919191c636d05050a3a1a4528873253f))
(k 7 19 0xbf14a44427cc326e20e30cb312626e4d83ea1638c6d85ba762163a4ab1071b645c5f8c326218689898a9a9188587198a44c468b732435c61a1a1962268b8a9a164346da3213630c5c90b0cb41c9a8618bf4646d86b99e11f4ec6196e17a324871a92b24ec438648fa3482e50b0b92dc9a91917435c9d855d4f2766192321641c6d86bab2bb8a68a11922aca50c30cf2948d09f19e2dc618a526e1c51d11d38d05)))
(br 135
(k 8 23 0xcb25644c9290b1794ec42d6b11d45c32d4f11921648c899291aa61867a1a36c7184d84da764d4628930cb50c30d532d62dc9186aa5642c8c8db1c69f856196414678d72323148890b26232442d1d10b2dc32c5ba9e5ac2cc8997e1d2919170d111750ca98c516e48c8c90b30c6d8e313b10529c748d12324446290b23a264474cf24a45c718db07b1a24bc628cb24a5045e8e3232618828cf216474d746d7509d89b2dc599310e94742f8648ee27c2e4bf24621c294cf12319e8988ea162263548289915633c378c914a42c4991913e618db1c62462ac5691125e474508cf24a2568585f98a29c3791935d7b)
(br 30
(k 8 20 0x44c4753711338ca192913e47c978b7137444a08db0c942c44d170db22e42d230b91ae26c98a1a22653c86a3218636c6589da3e1328e9591c641d05064a261aa5f8ab0ab5043a489a2e2565b8db1412568589891320e38c748db48c26e618db17a8c84684d97e86832cb923a21a6189913b2826b85c84d97e32cb713e1ae8f8db1c682af62624745888e94a2dc718db0bd23248c648ab2823a44992f30c50c8591923e6b81bd0520e44c6b8bf141464a18db2e438caf86498644caa8d717250c418b70e22fc4749d8e91ae918898d74642fc8690711e4d8528379262644a89f0ca256558618d714a27c9b26a14a8e8c9119235055ed1b)
(br 225
(k 8 20 0x8e9d23249591326e2fc44c558e948c444558c326c6d8919c616e8686490b17a4346da3219615642d3b0ab56433c8ea560b34ac8322e47c33d4312638c6da0a10b2acb094f262324325131aa4745f85fa2219294883a4617e3550d1b616e718a6865a1a45c5992b13e33c8584c8b9474ac8db1c641d050bd2b64349e91323a62c659432d64acb689f4dd3311929e4bc4f85f08d48c4348c9422328f91319e26a48cbf0d715626cac93b28e6542e97d13b1ae5e88d1374747191741430c899921ae15682882a3a2346d93b24638c9889897e44c2cd3711d22664835d0523233c748e32263245f89f30c31e6181da764c48388ca262944f85f9ae23c9b5ec32c6294f2622cc559191921928984f9234dc13e4d97e4140de4682f9361564c8a519e42c4991713e618b688296e464528ab11e45c6286f28636cb94cd1b)
(br 141
(k 8 24 0x10521a2ac3788324a5549e8ad18a17aa085c8c32fc9a89da161d246883a4621a42c9a8e31ae8e8508cf1ae1bc9193d2aa4d47188318abb88ba6219e898719922464c48990d4641c6a793b10550c4154110629e8c89da6a1aeaa8c526224638d3711d32438c8d17e19e8989791919248c5f8cf13e3a4c30c326227c919071ae44c8c89d95629447936bd84f9370c947c2f92f19e5048c8d712323e4190512319244d3b09b1a244ca195f2aa35c4187718a14a8c8c953c4646d93723c4148e91326a23a5c88f2fd33)
(br 153
(k 6 20 0x918ab14e23cb686532226c6b847aaa23a4f5370c9504325070e34c4504b90ab2468b88e89b20e5f85f82591a8686b91329e434568bd46417e8696d2fa27c678598b94746d9591c641d05)
(k 8 23 0x48c5299120e2468e8aca2653caa8b912350c2865c91d4142fc82ada1562fcd713731441450d132be3449294220a8585fa6222630cc90b72264c46da3226a2ac4d91124635c95867a86314718db16e1368691721626e32c5f8a10de17e6188595645c8f92326a36c71a0a22e33c5f8e33244d46485d156204828ad21a8caea27644c5990b1d24748385fa1a23c4eccf0a514229c558ad2324349299638c6d86289b23242c478e335d57088a6e48c688e92824ac5b92523e36c324e30cb192838888c32fc26d0d14f0d75045ea321964348391723e38c6da0aa88958e32262269b91115a2225f8619172162ac748db0c338c64a462162268b8db17a8c8468bf4344dc8c94323a1664752b0c348c464930bf5346d88e9c61a24748d4157b)))))))))))))
(br 33
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 60
(k 8 28 0x24632c618e927633c9591f1254c45b90d0b9186475050bf55430c8391f11a2dcc91134642ac5291310ea789d9b638c2944d8c315f2ac5f882a3244c08e4097a186628e335c3244dd131112fc8b874a8243430d0b0858c344c748db1c69185f93120e54c438e353c47432c6d97230d0513113744d1910b28632c8888320e4f49890d2261569294f10b28448ce317e6baf62462fc5692511a2cc8894d1565dc4451d1ae2dc8696d2821968390b2622828c89494353c2ad3b0c32464aca7a0a22630c5b8ab32445c829c620a6da7e0c3414868c530a4949a8ad27a6448e88897e09b43482a6e17256433c5fa3a418618bf1f44143893527a41c46931554564679075f41368e9422be53c3893724627c4a89915a624628831424f49a88d2622f8aca8226229d3b0bf32411a8292b1d25291911d22e142679192aa42c948e344c42c42d19222434418b135d33)
(br 225
(k 8 26 0x3ea3a5f8be9864a4979171b62ac17e61aaa17e2f84b14326e6b86b9132fac882268b97e5c899aee4ec8586788396e35c619290fa444749375044dc9a85fa26534aaa621aa33c748e31264448b8db1864388991d22e42ca50bd27a41c33d1d16e45c718e91b62166b8ab0c31aebb89785fa2e98868a9a11a9da46196226618e324650431865a0e18a5f86196e64865855a2e42ca0817d0b35ca790d1b68c82fc9b1ae23632d0d0d75444386b95130c2e8438d710d4ed0b0a1106174be94a21a2ee5c8c91b66a435d6d4649a89d89da1a4d4a092f23214a32d4f1865b88d8b31564d435d0b1b61ae618b689da1650c8c8a14345b89dab23682dd4f0a54ec9592310e36c67a9a10d4ec8d04ca1a33c6b83f20e4bc4f88718623455c9597e4dc918bd92310b4fc979515251d11d38d05)
(br 159
(k 6 26 0x17e898b91112268e888a462f4b594d16e3a49288ea561969492f23e38c4dd0711345c6d889a162465643550722ea086d8ab4ec23a2e5332764ac6b92323e1aa6d8e34141aa5f9174c436c989134644148c91314a21cc9)
(br 153
(k 7 28 0x26e23c6788da6a4a48f8bd1065cc4989f2a62dc55862a2241c4dd5525e4ec4454111345c3250b15a53457c41cbf26e38d230ab11d1665f8d72628689891329e8c84354f17e17c9494126a254529550d14eca1937246524839590bf2a647d2b0b936c678871c646505)
(k 8 20 0x17e22e4eccb19e21c5b84ed2530c6491f23212330c6895524a988354cb2761aa6192521a4ac859292468982ad2b2825cc8890722621c97a9e38c136829b620a2fc619412462169d88e98a216a18919064c489885942256a78e335c1969b8d52822fca98c315636c5050b25238c35c4d8ab17e24c5b8db0d130c71a461aa5545b5374c42ac5fa1a1364746787d0d730c5f88714a45c8f8db1c68288293721a8c8828b715645c9b8c322636c918959132fc36c5ea3218662972bd86b8cb1862828589ba2636c948e310712b44c948e91b638d2321a1ae30caa86ba1a186ac94f23a8285e88f13154c86a321962266190d20e0be858db2e551)))))))
(br 39
(br 153
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 60
(k 6 27 0x1492b241c8b90b2765c9890721c44193718a234718cf17e4d4494c319248c2cc5c8e94742e48590d55445d311314643245f90b1aa2e48c8a715a49483855a224ec475171c68985f937246464d7)
(k 8 27 0xc915527a38d1326e2da5c99d13726a5f88ca1a13732438cab232be94d12b21a47c9b8e317e5dca39191a22c44a8511322844f8c90ba2350508d1729d883a82186918918919564645f9ae27a4dcac8c90cb314469350d54c4a688296e26e888e31ae504918919d24bd1d0af9924dc3192f16e41c6451115542c41d410af9928b871a9a2b4ce89893b23a2229ba4621641c6b92f23a38c569111a249491afa23a2ac5894729a35c5c92f2aa4a46d90b262868988858c344ca7a3211d196354588cf2862350d13b42c2e4db11d30c9190710e4dc9a84da3e38c8ca0ae18235371924d46292f137444a6826c6197e869070c32e46b89ba8621a5b85faaa5042fc1ed132fa8b883a1617e45c8890b48c32442d1329e8c88385c9661726592319e254688db2a24d446886a7623a6193713547c719194143d))))
(br 141
(k 8 24 0x2165048b91121a23a41d37053cab1429b85c9aa898aa889a0e30c8691723220e5c97e226166838bf18a30c7199219626e8e8a10ab4345389922e3166891f0ba1f45b4859ae4ec35d2311a4d461886a3238d051232162346b9192622329b867a262328f8af93522248caa9192fc4dc9599725e6245b4d727642c9a855a320e21f45c9422764689b90d4748ba0a26230c9d91723242cc970c2c25653712350cb9852ada30cc495f10722e23a6190d2fc4bca0aaa14a2dc9a992192858a190b0de6b86d90b464166a78a0a3a4bc949351534ec2cd3724638d0561c6e8e7)
(br 69
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 168
(k 7 22 0x5086b8e22cc558b90e942c628b7322186468bbb162b24d885aaa2168c89ba2621645c7191325e8e88e859a261f4858b7232564c911d13b44c8392b2fc30c718e916e36d230ada2e3449296d29a2e46b91d0a546486a6221a32c4153b14235c9b8a09725542853122647c4c5190cb2764acbf11325638c85992c388988b9c64ec978d725636d4f)
(br 171
(k 8 22 0x5b48b9892be2f4378db1861449a9410c34644650b16e1c6344869131b64dc8d23e1ae32c918db18638d050cb0d530c678b32fc2ac918c33165dcb693129e57c8988f0a14641569baaa1868f8678c31662dca992b2fc32c6b8db24630c71a0ac389591320a42c32d1916e33cc90bf246534529172822268e94f1175b46b85f92326aaa8b721a11e8585b8cb1b638c61a0a26e9886b89ba264c5190b711a42cc91e450c9586ba165dc494c31b638c2fd131775542cc85a3221638c8c9922268f87496523250c9a95529a918465172464dc928d14c44ac45d131c65dc8389b53dc3)
(k 8 24 0x8e93b4bc35d671055dc4d97f10b57c35d1f13b20c468a195f26a51c8897e17e8b820aac9724749793d11a5550712b1423a48f90729457d311052628c88c8b323e294438d72565244795544c196679472624bc4f8ab232315370d516e41c718db1d29188b859a56314979111c626c6da9e2462be5f8cf11e47cb994f2a6464c59552c24a4558d70bf4446d8e312b4344650b1471954ecac91d15636c918e341432ca18c52324bc91a6ec385f91925e38cc9)))))
(br 135
(k 7 20 0x14118a4ac898d51925aca791716e2fc42c55a462224bc6a9532322dcc315f286494a79172323145b88ca1653442d2b11d43445cad20e658e704da8220e8e9131562fc32cd70d74949885f8cb2222dc6b9a217eb58a1a2e1965384eccb53c4948f9132464648598639d3f13b36c7198d)
(br 115
(k 1 0 0x0)
(br 109
(k 4 12 0x22e18c8392f26a554ba8b31c6234a8923)
(br 60
(k 7 25 0x56c2fd2326235c678e925641c658a10a0956858b721a2621668994f464156858c341429461992226718dd09b1864a4978932a65ac445231d21ac6594116e4ac858a120e4342f45b92b2168c86b8ab18653d050a50c530c4699237430c899251ae2ac6e9c69f98d)
(k 8 22 0x89889a6e2229190713515a8c88c90e2623294d13b5043a4918bf474444d711942c2948e8bf13e2ac618c5324718859192e448c718a724a5084a53743432c498b59862be858ab23248c71a0a23a41420a858cf17a444a6ab248c32c559ae24a618c922e47c48c325174c45b491a32196a785291d1924dc4c8a120e48c689250b353d131c6ab89189ba26156a085ba321668288f9373464649892514e23ccb11332432c898cf45c474958b326a48cbf12b226a78a09051922fc5985fa861aa91867a52246a992f30c30ce35442ac8e85fa865ac9595316e32485889a3217e8285ba4615632d3b0cb2266b865a9e1054ac858ab2a648c9313b1ae554645132162168c92f2a6216a192330c20a619c69f8dd))))))))
(br 81
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 36
(br 168
(k 8 21 0x474989130c32ac6b892a6e1425c88eafa186aa883a820db1ae30d235dc8c88ea0a17e23a829312aa2848cada2261425f94129a41494ab223a6485591311a444828b3192528b692310d5642853111a1562fcc30e95f44c5551924642845f8c911e464aa92544c41c8b8e322241486a3ae1899894a262e46a931256314649190b32dc6da9e21a4dc41d7d282284649051052be8e9552321422e441d1d15a344b691924a2cc9e85fa1a1f471a2626e434568e31722ac539ae1e8869591564146b8868ca4d43899118a234508ac93621a98898aaa46436d4f19226e4649a92527a43491a261964444457d25e23c6a92920a20e868e347587)
(br 153
(k 7 16 0x4651305c8de82862a3a5049d8598c322e5f88991d2324c44c8db26c204468991625f4aa91926e2ac4394226241d230a09425649b8c31372ac9184d9231865548c97e1722ccca9ad33a5f49a85cab22766191d1c68287a23a2e46294117e2b2598a526248c4c50712f23a8588ba321363148ca263c85288732448c1566198a464d7)
(br 171
(k 6 19 0x20a48c748cb15621c988b723e53c8c8b30bf0f64c4659191668985f99e38c2e4db0a53242ac57c91a264647491f29a414c311113629c2390d17e44c568b31962ac6288ca5e38cd7)
(br 189
(k 8 20 0x2e48e8db0ab33c7188f0e30c548cd70872343a49198647c186679071665f842cb9186aa886a62186648434c34642cc564bf19e3248f97f1a245cad92544c45c5f8a71a226cb5925282276528ab13724633c74a3a2268c85f90518a464d71051562fcc308711330cc970c44c5f917286504aa8931ae4bc558c52323245b8db2a6a78678b717e2f4a0887186294858619311ae8c8658c31ae2fc868db1aa5c84c5191d22fc8d083a465347190d5642866b91922e41c8f89f1b642c8e8e3414648f217e20a5c8c51132c45b8899662268c858a62324558918cf474718919b617e5648e8afa2633c7492f30c0a5464498510ca38d051422fc538ab35c3d)
(k 8 22 0x2dc20d231665347190726a234559311b6226494558e914e5346898620e528598db2e44bc8894d35c4749ba1a20e8585099222653c294c928235d190b923a35c9a907282294508e32321426888ea2e26e36c9d93553d050caa262225f9071a22dc9a97322e142a085fa1a42c4d46ba3211944d4f141276434688c31c61866b935232166a7a0a22621cc970c48ca182dd1d282af85fa4a53457c919565ccb693513511326d370a12be388c89233141d2898bf28246855aaa19e86855a1618a648a08a51ae53d190b924642c5f89b1862946b8a11922ac4348d26a1b68c8e341587)))))
(br 30
(k 8 27 0xb10b32e4474bf16e2462e53b105534a788919633c20a5c91f11a53c9d8e922652865a3222e988e312336c2942dcb92ac10e8e9922be4649190b0de62c639292a6232cd84b0bf33c4f92f14e3a48f90530c2ee918b315a4949894f226474888bf1563145092f1c66b89188390d2dc8585b93b33c468cb10529444cc90bf464294ab123192988919b638c4948c9132be42c6a90d1564142589f1d24bcc30419190ca8286797e284928e31566baf624644c6594d28242caa8b3113464988c911321a8e9051c636c2265591711348ca689199242ca0886a322328291d30c3142b4bf1422e4558e335d5106d9364949e95526a18cac90b0a220c558c511a4dc6193113b48c41d7d2824642fc559ae26e5046b9421866488b8ab17229494935192314aa919216898828cf0cb4dca691125e5047492347533)
(br 60
(k 7 23 0x9aa46354344cf1d229c418cb16e28432d0d0c323a828898c316e8585f96622648d5523225644c88a9e186648db1c62463148c92523e2fc9791135c1ec44cb319e234aa9371964c448cc319216e324a50cb2ac22661a320bf26c629191922dd4f09b36c26ce30a518626c9294f1564ac8c8e335d7b13b18a26c6793511a4446193120e20a85895a823248c83e8a526e4448ca2616644c7192f47430c5891935d33)
(br 168
(k 6 18 0x15616e948d51b62cc5090b2a62566486bafa17e8385cac223c718888988b944c5287d2fa5b49e8d54dc4750d0ab1724c46b90d4645b42651d29e564528bd1b638d05)
(k 8 23 0xbf22236c44c8e8c348c48d171234d44386195620e20ca50b31b65c85f89b2866b89b8cf43441d0b13114a64830d352ca53c6ba3214e5ac618d123e38c2e4508ab35c9a91717746451ca193b26aa7a0a13748c7490723e2cc5b8cb12545ca090b08732441c6894a36c718919372ac2fc8387d29a6b867a1a2462fca790d25e5046d8d746430c6b90b0d748cbb89ba762942951922e47c6d8e34157b1072864f4b69252fe42c868839234dc45d192aa1c632d1311923c35c9f11953c44c6b98647c44c5c88898641c6788393635cbf0c3226232529921a241ca08bd29a2168691929e45c8f8db1c682aae1924741acc311a4142ad3b0be1942949b8c528636caa91f166194b911920c4749b8fa23a4d85c8cb15630c6497e23241d2309197241c8989525e2ac43919192508868c523a2943191935d33)))))))
(br 99
(br 21
(br 198
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 159
(k 7 22 0xab4149b1d21d29a87491a2fc918b7256186a185f99615a32c749251ae4bc8f94120a508af8bf41c23450cc313648c5b867a5617e3a4630ab35d0f0bd31441cc91ba2b616e828cb4642cc9d91311330c8c8dd42c26c6596b38c414db)
(k 8 21 0x18a45c444bf08d18a48d13286262aa85fa0e1d2314689251724bc6d8bf1ae5085f8cb25650caa92918a36c97a1a1425b889a1622638cc90ab0de32440a3216626c2fcb918647ca98db09323457c858db17e31883a460fa2ad1926a38d0512323a44c345410bd4644654f10b5b450491a7617230c6d8e341441cc90cb1665f8828929422fc658ab29e6baae13e4746b94120a23ca191f19e4644654f1054ec33d1311d1c66484d9131962cc6b97e9984d92314a166898b924a3448b93111330c44d190a71b630c558e3414264c90d10fa5f8418cb1422ac4d94323e2fca79ae15f4dcbf8cf25e47c8c94f27609b2e4328a7a76474558e3414465131131c66489188295632c648b32fd330f46e90f))))
(br 30
(k 6 19 0xac91d26e5b46795523e4c48c94f2761b642c5989ba3a564838e341435513059a26648474bd26a2c4648b32265f8dd1ce99987)
(br 36
(br 135
(k 1 0 0x0)
(br 63
(k 6 17 0x13624636cb9186136558c526a23452891a1646429420cc335c1a29a91944c47450d132822fc5c8d72162346189aa322be46430d3728e4bc9493527648c8b8e3415870e33246e8e7)
(br 153
(k 6 16 0x6b93123a1a2a090d1174642ac67a260a5284b90a153c9d89d94f23a38d050b33244746b8830be2c4649131665f88e891a0e4dc8691929e4ec5b49d91d1c68286aa2617a5f8c91e46e8e7)
(k 8 31 0x1073546d96d19e30c8b91117a4948e8510de5349a8ab0bf14a33c719112823146191a1728689196e22685852a3223235c5593b26a30c468cf23a38d0511d0cf41c898bf0c544448cb721a42c2342dca54645dc35cc316633c9191d1c6828558b12162dc6790d20a36c618e35658708d1362946b8ab11329e205190fa2e42e44186f14a1366b91926a23455a0a1ae26cbf70c2ccc90cb0b72be918ab21629e8c88691928238c8d23e25641c918cf1b638d0514f44c294508cf1b6478c90cb1665faae3747389191718a35c4dd1112f4349a84d8c32e6315130ab2dc8585099214a8c853d1911a2dca390b2524d49d88ca4633c719174146e8e701c41c7184d94250c8995508e1bc858ab17e2922b48d26231430c9d91348c6488990716e36c8b8892628c8dd1cec693f))))
(k 8 26 0x1372b24c44791f0a5464a793b11d4142848e87d15a1a4408651122f4b910726e35cb688d23e4c48c94f27625641c36d4f23a38d051e451c8ca2622235c6a8b12fc38c5f9929980e39c6e90f01a70cc385c8a128253c3a51d27635c4dd232861aeaa9310d746442d1312f18626e6b8b70d726c25e859721864ec5f0d7156bf89b91e47c4154f11d21625e9d8d72e665c33c8394d57c4acb713723c8f882a9e03891a8625e4ec6d9435b430c9baaa4c447d1314f26a4151922c4141365597a354bf0bf11638cc91ce375570fe14a26c988b918635c4c51908f44c8f8a98c319620c918cf1b638d051921ae26cbf0918e947438c869862beaa8509724c44d51911d0d130c9b9231ae2e6418cf1c68282953717a354a394318647d1306ba22354bf0bf1c664a3626e30c8288f23e2469d95529e50c8c8c510b44c38cc909b2fc2ac5f91914a2b4509ae0be4343788905e2b45e8bf2e5331ce37575))))
(br 153
(k 1 0 0x0)
(br 69
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 48
(br 186
(k 8 19 0x17a2dc588ad166314494ab0932346d8e311f21a61885a324c44651311126a464838ad21a4f4929172624acbf061a265044f8e31d236c67a461252aa5f8832324d42fcad0ab1742b45f91a19e464a129a43457c50a3a09b2fc568b31ae222628cb2329b85f8db0ba232618d70fa38c5088d23a8280216e24611a898b730c528b911335c47d4313641c44c718ad18a36ca121a1568588986194a8c86b8bf12632c5095315636c918e3415870cb23238cc9)
(br 189
(k 8 17 0x29a20e8592b1192ccaa865a9e196a19312262264ec958932a65f8db0ab38c17e898ab1d236c71a4619627635c618ab41438d3723244c1868297e0cb1c62fd055644ec898ab17e38d230bf23253531124216a0889a462846789197e2aa468898bf24a5549896d15ad6891b3a1c62851d1231c646455a6e5342ac8ca1a19630c8c90706b42c8f8db11d38d0500421c6188f14a42c8c92f19e1965b99217e45c44d231352beac94d2da16e4451d0e950441cd70bf43435c50a1616e32c6d8e30d730d0511717e9885693d21a8c87193d32479)
(k 8 21 0x15320a3545e8ab17e48c4acb71b638c47cc30d524698891a262aa48cc511d1864147192315a4949e9354dc57c8b9412464143151d0c323a9a88f96e22621a82a1626e4d46da9e26e414a191717236c4786d98a4d485ada17e48c44d6d26a2dca690d5544345f8b74c4010bf28645ca08e924636c718c323e20a50d4f105554898234a51364d4628e31ae9b8898bf4c5870b71864d48589b1ae5342ac4f8b11321750527a15a508588bf4344685b8cf1ae8e85b8a11aa2aca50a117e9884d97718653c4351d11d35c48c4a8d217a2847d12344c48cbf11d4d44d45f94d6a4284828ab29444c9590b1b6b685c8bf246aa85b8bf4c40110b2463a4958db18638c8988e95f21a2fc9293d26a9b8898bf29e504bb8b726aaa8718bf4c42b1e41866b93121a8c86187d14a474c9)))
(br 36
(br 168
(k 7 21 0x25e2ac30c89a461d2a0833ca121c21c6199227682833ccb17e2ac978e32528e8414bf1426b8868c346457c9492f11e294475230c34dc35cd113744c48d911372e450c918e91ae2dd7d1231a2aa88ba4a1662ac6b90550444c9594132444cb2a32e186889aa2623c7193721a465310d715656448d1d0d75fc4bcb911d23c4151f2aa2be9891313146446471913216504679922264ac888b32fd8713d21a4448e96b2b64ec898829c636d4f)
(br 186
(k 8 21 0x4d850cbf0de2dd0514f464295130e94c45682fc9b18a4653710527642c4493114a11c628831f44c489a462621968286f26a42c6285ca1a494978ab282ac82dcb926242c868e94742ac50cb91662b4588c52842fc44d231d2434829411c6468898a7a322929188ba622469b88c8bf5540c65fa762464d46d8bf232314a10a51962765f907292534a08cf1c64685b89b26a196a192b166464858ab22e36c918e34144149b91d262554539230c530cca8b5ae245c978ab1c65f492941565c30bf1562f45890516e4ac8588f13e4bca68cf14a38cc91232c22764755f2925342ad4109b53c48ca097235c4d4a7a3217eaa8598db17e3146b9421861944494d14a1bc468cb27642c3d8b6a3a36c5592322e38d0511726232caa92320a36c718a72162daa0ab217e4649190b25e38c4f8cf32587)
(k 8 18 0x276474748b318647c6d8ab1c617e8985f89b2864949e8c508e4d471a6e22648d5513524645d310e311a2dc8592b3242466185394a53c86a3228620a8890b25e20a8c9311c66b88e94d14d4ecaa8bf24a19e3a459a8245c4ed1305fa263a5231052fa5b4a68ab1c643492955282ac844d234c41868990d1b68c85c8829ae42c6d8c31564644653111944c444bf11317e36c5592f0ee38d2311731e2fc539252fe4bc47941565c311910536c4dc55a5644c71a9e17248c8e8c31c655442cd71232fc48d1311317a29c4f88d15a494558e321a445370cb1ae284568e915629ca511717e988618a19ae4c5191e41c6618cb16e2946792f3257b)))
(br 21
(br 60
(k 7 19 0x1964ac918e91b630c8f8a0a9e20aaa891a2638c2fc9190515618c628e311d4d5370ab17e988919131ae8c82cd1322242cc911d1ae48c5f943196216b685baaa256a788394a1566d8c30d738c2cc48d5544c2ac678c312f35c628e34dc2845fa6218635c98a322222244a92f3257b)
(k 8 21 0x48ca091911929441cb714147433c2f4bf26c17e618ab14a4688c90e17e2dc52871232344449291b63e8628bf23236ca10bf23a30c6d9192e45050b15b1661aea787b14a4642fc37a0e36c53ccf10d29a8e88ca4645c71a0a17e5043a52321a4645586188723a33d171c62466d8869412dc8586188697e2ac6d8e323424c858ab15930c919191b61ae71a0abd85f89f16e33ca092b17a4745291f1c66482fd3b12544c4d9050bf2e4479772fe2b697874a8247c41489a9e22653c6191725e3a4a0a3a2464dc5094f1c623d31089a464146d90b282aa85b8c312627c978cf15642c719922164c491a3228642c8c885a5e38cd755c2e45586898632489887113464464d71371c444c478a725e38c6d89f1aeaa86ba160651c69193619e434858c51b6464a10c31b65045f8c91c646868883a1648c718db41551))
(k 8 20 0x918e31b630c378b70c52ac315350c317e2ac7191a42c4ec434c34143a47190521c21a8290b35c35c5ca3210611a5e8919722244c8951422c45688294e2262dc9597e17e598db1c61ae3149a8b72ad570c320a48c6d8b31c621a38d1d10d4c4aa913113464414d70932864acbf5441134c48e87d30c508a532453c559192624ec8989194329e45c678d124a47c598a121a464bf0ab1c6438d70cf2464448ca6e0d12944a8a116253c2851d2322f5050e30fa464508a519e2fcc90bf2822ac7198b2da44cb990d11321a9b99111d4144149190e1562fcd70d746438c83913232a788993717e36c9194155444c3e919142294c955dc3))))))
(br 141
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 195
(k 8 23 0x5592323245c6d8e31ae30c4749b9352fc35c5991d18682882874a3a35c9285b9062fc344b911d644d495506da0a38d4f05ca0aca8b68bf62c35c9d94f1565b577123216444a692b0cf415412322324353113b105156618d711e3443291724a2765f8a9b2262c5655506da0a38d4f0d727653c5596d5dc2fd311171072fc82a822628c8022324745588897e898c219e41c51cab28248c859171b638c6b88e94122e29ca19192fc4ac24d4f23a4bc9493514d4ec919171c682892186294c9)
(k 8 28 0x899352aa4bd372462468b8b70bf5042fd070bf434858a093546430c529921b618c618498c34749d92313b3448b8e341433c5e8e32da30c889910a15546b97d346654928b718a17ea085fa0e624a18db0bf45c5048ba4642c5049aa320b95644dd4f23a534bb92926a17230d410533449d850a4645c71a0a13d41c8c8e314a6485615f17e45c719862948386d97242c8c8418bf35c32c618299ae4ec919171b638d05119196314a494315a2e49493b17a2fd130a532461))))
(br 195
(k 1 0 0x0)
(br 186
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 48
(k 7 28 0x2fd7b11a69c438d757cc588f14a2e46592923a5f42bea39591d235c689252c22f6a79492823144d95b2869b85faa64bc44d2b09791d285070bf554718db0cb42c1aa898619c62945c8d72823a4838ad29a91838d1d324204528c94642ac6d8a71a232c2e88d04b27661865a3a33c474e30588ca2fc5091d35d05)
(k 8 30 0x1591d19e2245c90d16e56c568932a62760ac5c89b11d32c5988ba8624ca997e22657c478b72a658456afa4bc8392b2aa1353545ec74a3a654689251ae2c45b95525e45ca11c636c4ad0b02acbf1ae38d1303daaa888ad17242ca092b29a2dc978e920e36d230a0a3a45cc9030ca516e42d3519254c4d8d728253c6d90d46433c2b2688a713e2644694f4342cca122e13653d0712b294504870c347c2dd191432e2584a68498c3124888a135c4652311921a558159b614271a0a08995632ca78cf0ca26c3e95b2869b855a8254c2fd2316e3442fcd71722468388997d434222618cb55417e679232842fc91a56186718db216135294a0a321aa1f44f86f22e2649d87b11930c5292317a5344688695636c71a0a256464718a53240d))))
(br 189
(br 115
(k 1 0 0x0)
(br 109
(k 4 11 0x21e2868b90711a4f49a8b325e38c8c923)
(br 135
(k 8 28 0x18644c6789313e2ccb988297e2dc50cd711356c415790c348ca792522e2ac32c59a5654c1962cd2b232858678b713632c2989911a3246e86f13e20a53889ad649444cbf13b2aca9874a4617e8b84d8b315654d4f07b2d612c928cb2262264d9171053442b8ab246464858c930c2b0cb1aa2fc8892f11a3245889f14a21c44ccf22e48c32c898d530c1a29d96e276a98659134ac4650b0a51864c82e4cb2226b8688c32223246e86e99e53430d410c3474a99230a51864c861a2e2322cd0b1072226b802196256558b32a635d4f1131ae928c21561a2898b326229cac96b16e42c4649317e2d650c89a9e17a929530e948c42d1710d0b344ca693122e494919192162ac649861e88591326226c658ab1724ec4f94f14e1966a8c918a23a42cb71052fca992310b45c4348b9130d71bcc8923282414469192162ac64986248e3)
(k 8 28 0x26e48c6194116e1443186f2761ac8c89322e17e3d84b13532c9488c9561564650b0a5186468508bf16e868919c616635c8f907099196959371361ae4ecbb94f20ea192322e38d050c51866486790511330c2fd17105464a9830c6f42c4dc4dcc32341862fd1320a4c48b90716e918829191d253cab0ab20a718528c33242b10d21665430d2310e50430d0510729444ca78a555441c5f8c315a5c891a6217e4146590b35c2ad250b715638c858cf45c53c6ba3220e4ecc91846e8858d52223147491f286105474cb107284928bf11d44c2dd230cf45c8c88e93b22254c33d1322ea788ba622467185291a16621cc906b246554af92923a42c4c84c4bf23a44485851282234d519618a55886a0a4645b8e913b1732ad2f11338c649863743d))))
(br 115
(k 1 0 0x0)
(br 198
(k 6 18 0x24645c558a11d241c45cb91ae2268e89499638c8588399226e868db0bd46435c4d8a523a2f4718db29a828dd)
(br 109
(k 4 9 0x13b2865444d92323238c2888d)
(br 159
(k 8 28 0x1964942ac8d0fa1ad132b626cb594f1a217e8b8bea764bc8f84daaa09914e8994f24a4bc5b9422aa9589ba821968390b10714a64844d234644dce311f20e50c4dd2b24638d0510b15f44c9585597e5542ad0524629e8c8659ae22e988839921112fc538d72522549791f22e1ec2586b13654ca189da0a42ca085c8c548c32d191926188b90538c3d1ba19626c4983e96644c44cab26249432cd70b71bcb59530d748c8b88994e226a78d393724a54c6b9132464648598638d0f)
(k 8 20 0x2e48991d22e50444d231174645050b0cb2342168e99215632d05089a6e1aa474bf19e53444d2323e32482986246344568a71324948890d35c45ce30e922632c33d0d13b42c44d191174c4294c90a715682845cbf26e48c6491920a6188890515a494858a121a6b8899c61e8dd0cf196354bb893246172a091d2265ac8b85c9132fc44d2511321648cc30cb53c42c6589924a444619ae38d0f0ab0bf44c3a5231a243492891a3242c4446b88e9864ed4111319b30c8e93b45c30c47d3b0bf48d050a511f30cc90c338c1ae658b317e1f4ac8c51aa2dc42cb91921075051d1254c444d4f0bf45c66c26d432164bcb598f27654ca688ca4621648c7493e324c307d12a7187a37551))))))))))))))))))))
(br 168
(br 115
(k 1 0 0x0)
(br 195
(br 57
(br 109
(k 3 4 0x13b14d47c8890d)
(br 42
(k 7 21 0xaa92f23e888aaa4a1862f51927a24a9a82351153c4453b12528431455865a4a4651d123322465310ac92542c3d92b2622e4af91723a2dc6aa1a2264dcaa91916e4ac6a93120e2ccbf0d70d72645e8b113e24c6792314242c2fc9b089294ac9071c62d64f48694d25e48c718b12528e8ac96616655a0a0d50e341c8990b2228e89d97a5349499223a22c4152f1d2344dd)
(br 39
(k 8 26 0xb322623c5b8d11aa4bc8f92b28624a44c589290fa294498d5256345230b342c48ce911d45c658858b316e5c855a7622e3a53111941c41c479312264dca792f14e234628d123e2b4aa8b32325086b94f23223c8f95f22e4c46a8c34345ace31191332328694f1ae2cc5e9252222be8986baaa41c9b97e1a20fa658a5136224678932b242c32d072c24a4979231c62168c8859ae2329b86b95626659a0a1072564644a88f2aa58471937262294cb17a4bc629112462cc464c30c553433d0b25264844cc12163a4dd)
(br 36
(k 7 27 0x19e8592314a584988b71aa4bc948951d2558e31a21d25688e94215a48d0704196e30d190c52224bc749371aa33c948ad0c538c8d061a22a68929131c64dd3d0c343430c89889a2e2268c89b1723544653111d4acaa9072fc2944a88713e5342fcc319e186589231c62f44749e9ae09930cb31568288c8cb1564d4438a51664ec4651118a4142fcc3252534c912b1c63a4dd)
(k 8 30 0x35d254dc9e94327647c9595311e32c978b71a224a8b8444834648385b942232b08659aa186989290c325233ce906595614e61a1a38c4349290706b44430d192565cc4455511950cbf06f2524bc4dcd7246564438bd12326c30ca515617e4f46b92347456c8ea9e29271a0a10b2948991917e2ac6788c8a512a48c4f8b12762ac978b330ca69293244348291d25e3a4dd1191d24f48888388ca2235494a3a5345353726a2169288caaa13e5588c907142a78888b743430c858ab1c645d2f10d24a24c6a87d26a4ec658a525e57c8e93d1a23a483917095504cf0d71423548f06a9862ac479351a21868c91316649457ccf1194ac4d55511d5cc51d3711341c4d97e0951a28f89320e5b48e8cb08929429485942232538919362869485b8cf2cc2ccab25e38d0511319633c918b720a38c4f8b126a2ac5987191d4448592932444c5352b1c61c6b08e937419)))))
(br 81
(br 109
(k 2 2 0x5c923)
(br 42
(k 7 16 0x23a44ca195526e29a918989c642c748898589ae3145b8a711d246618e32163a51111125235c9895f1134748ba1a17a2ccaa8c314a35c5c93d26e20c5092521a8c88c8354c347c869070d148c718bd29a2cd0508b2ae3a4dd)
(br 72
(k 1 0 0x0)
(k 8 20 0x20e5f85fa22284918b711a3a448d290c53244dce31370c5444aa9ae2224750d0bd1232dc5f92b21a42c658d74644ec868d116e2fc598e34144bc749ba17a11a8593526e4444dcc3262354718e91174342ad2911132444c7492f1134448390d2d626c858cb1ae8c8658bf1622f45590b11d48c598e34143a4dd064172918e907d28448d1d0b71428c86b90b30c868839132fc30c6b8cb1662fc7194f4142fc528b320e6485b8e9375631231ae3447486b9422dc598e30a141c9888b8c3324474bf0b71862fd550c322e8685f9612224dc9490d1ae8c88e90b2461ae6895916638ca7a0a25e3a4dd0cb1ae156618b716638c2850726210e444c911115f4ecbf1132162225faaa1864750d0a71662dc858cb1ae435190559ae41c538b717e38c598bd29e8288592f1d26e83217232c6b8659864a4988d51d226e8685096638c474bf0619ae32c598951c62fc5ea0a0d530c9492b20e2cc7199214e3a4dd58c3d))))
(br 177
(k 8 24 0xde2aca18b3282494508cb20e54c95892a1638c2cc4c8c332445d130e917235c618b748c4146488d16e32c8692324a45d190e31d26e824d1d09b2ac4391926229442cc920a256918a71ba1966b8868cb1aa2dc538e91566182ad051ba444539c619638c8992b2cc3d08c9422ac354bf18653444d3d1234d4495370bf4344bc859231aa828829ae20a48c74a221664a45299220e22e829c61d26e89222642c888c32522568689b99614a2f51910d2cc156658b332445ce310d10d4ec5f8b714241c47ccb21646491a0a14e344dd1542465c9b63f819)
(br 63
(k 1 0 0x0)
(br 36
(k 8 28 0x2ca2acaa90d11d57c9e92f11d4d445d310cf48c2f5290b710d30c858b31428c86194d2162cc5592341430c8994d19e4a485992129414919c61d26e85b94f27635c678d50a24744948e942162888468ca2f430d351132ac35d371234f448d4d13126e2da88aaa186868aa91319626c5997e1366548e90b0d72cc4dd592462ac71a0a222474679231aa4a44f8b115642c718953242ac749ba0c88e855a22322718e921a1068c86792b1962ccbf1191c62dc859292aa648598b129a2f46a8379c64445b8ab2465650511d15a4348594d19e48c718e92342ac749ba2a85c9b645807)
(br 69
(k 8 20 0xb310d2845b8cb0cb4141668698633c32c82a3a20a30c9892b11e6b88b8539962b48997e15a71844d112464146a92f17238ca08b72ac144588b72224a4859921d26e8db0d719e3246e8829a23a430ce310529c6585590d2844ac8297e20a3a5350cb17e48d250b71ae42c9792346444c8c9052822845f9661aa2fc5990b186324918cf1ae16e6e8919132164bc948dd47433c6a92f16e374ab15922653c8e8e91aa888828dd0ab324e306457c4651314a2cca694119e50c83833ccb41423a6792f42c4148594219e9186592338c4bc294e307e2345b8d525242cc90e93744f05384f2e4db76c4f444d1123a57c658e30a147c98892b221428388b9112fc2fc46a1a1c6434bb9952861f49891f20e4945faaa28226e8899213d2945e8c94641aa618bd14e2ac718d716e44491a0a2163a4dd10d36c55)
(k 7 21 0x6491126e4c4839552822e4444e91112524750d0a51722cc5e8c91428c88c88fa764a46792316638cac9374143a4dd10d2262e44795f23e4ec749071352fc8b8a11920c932c898e347442d4109b1962fc898c91664bc85a3229a47c7195920e17e8ea0a1d26e92227648c238ab36c4f)))))))
(br 30
(br 57
(k 8 30 0x5645f5234dc9792b11e524a996526a2949e888a3a30a55492a2645c4748b93764448ca495526e4682c50b284444444bf58441c8890b156554d51134a44dd311c61567488e8c32526449e94d2c250caa8b719617e929311aa4ac8ba1a1331c64ac9190b4746192917e648988c323a4ac5e93724614a2b44da22434444b311d42c32d1313d35d1903d8cb1661ac85929434478891466543e8b5a4641c47c8e94a52432d190658bf276b692a1ae4385f8b726c464bd09538c45c8e8e3252648978bf2ad050b712f474718e937454c828419722ccdb)
(br 81
(k 7 31 0x17d4443e89b2fc658b725e50c4192b111584a9907216234648558bf1929b88e91e23a6a844d1d4c432d291a2156718379d216e3549a8b31922b49b93114e344aa8e928417232c6892b2fc8995525222285a1a11d26e23a8692930c56cb72561f42f4b921623c328b30a7284418d74640de234c317e3245988e91e196948d509b2f4558e341455c979051c63a4dd11920a48cdb)
(br 63
(br 177
(k 6 15 0x48c9b8598ab5042fd0d1d221a888888bd46432cc90a54146e85f8d54c444c6592535c35c8b90d19642c928ab0ab3a4c313722e22e828dd38c5348688d20a2ccdb)
(k 8 28 0x448bf12a4748388f12617c5b9190c32cc569131110ca29c9b0d74c426c6a94225632c83083156354a508110d0b43491a13130ce311917e414618fa1563547190e21620c8985b9422b4b90c31c6294c90e31d26e8658e31564945f8d725226e8989194234474820cc32222b48588d17a32450a321862fd0d0c31ae32c598ac9c653c4d8ab41438c749ba22248c8c8e912b2ac508c91ba23235c918dd1432cd051190cb4a4b90c319624c4f8ab1ba45d1d0e91ae98856d1d1ae29c959131ba7188c8bd4959f1111c62ac859170c3494948b914e504688e90b917e2f464a321862fd0d0b116e29c5e85b98621a888ab25e355050e91a26e8aabd8a09191421c4228b336c32c8c8d717a15a468b314e3448b90d0b319648cbf0ab1968293110538c2945f99226e1729193b25e324719131130b3494978e92ac4948999626e3250b0d117e469861c63a4dd13b36c2b))
(br 51
(br 109
(k 3 3 0xb948c48d05)
(br 42
(k 8 26 0x558c51425542849b434919370c34648f8ad14a4ac689591d222e5c907137119444919071726b88399210d2fc5388f21626e8c9551728986b91d38c1d25590d12621a4f87711729c32c570c32dc43465a52156678558c922247c8592b20e34491aa61565288690b17a284588cf35c2fc8c95323e4ac838bd136585951131963448f0991923e829cc32043a4619aa24a434b90ad1ae718562321966a8e324a35d311071c64f49b95514e504475252523445c8919d21722fc5e8c91428c8558d522e2fd0d02b98635c718bd1620ae528d515682af616e3a438c5314e414dd)
(br 207
(k 8 22 0x4d88c98623c558e925647430d0d0c335441cb910529c988868a710e27c828cf45c20a8c9a22323246891f22648c748871729485e8a14944748292f37435c618dd38c42c464cb13e2cc828ab21a1ae9b858a2610526c6b9232fc988528873242ac6a8e92b2344989251023d89292b21a498899291a22fc8c8b914e0be8b85f9aa24c6792f0ab3a44f92324a324c312320a4ace31131563a438d2f375331551354dca086ba624a45c8831a23a4234b09370cb325191231865f8559422524650d08317e9286b9772b253c558aca76224718954144147492f3757b)
(br 12
(k 8 24 0x464559964449289f19e48c7488ca1a15682882882936344538d72465f84689197e216528a711945c2ad410ab33c4c89325e1328288693e1566498615a3144a92b38c474828e337420c4d91f22e30c629131923545b8a70c932c838cf1a224a5f8659421867488586191a8685c88d15a17a598bf1428c861886a3a4a491919119294ca94912a24668894ab238d0510b21a38c8f8d120a6eaf61054dc5f86ba3a1d291886a32162b0885a262b2949951174c4508c90c921a3e8659021021d25594a186204468b719e4a48711d1ae33c5f8d123c2fc618e93542dc5f9191022f45597215642c749ba15a3144a8dd38c43)
(k 7 18 0x1962ac5f9351a24a450525083a4a9b88e8c94c42b46191a1ae2ace31251115b45293112338c5c93d554494e90e91aa45c5695526e42ca10558bf1969b8d519e8685385c94a22242ca196114e5b89519223c568bd0a527a6ba3219635c8b88ea3253c838870fa1ae4a88eb2a47c204a51c6564564d14140992acb71c63a4dd)))))
(k 8 27 0xa090717e26e8892514222232c9ba26216aa8e910b1aa30c8b892a3a8686186b94a2fc658b30ca3242dca146434432d0d26e38ca795920e828718e937447c35d3722e4c48388ea825545c8e91112521868ea1a11a2b4538b31428c86588ea3241c9b8e32b22f5050b71d26e8aa1234ecdb0b089b32c27cbf0ca2b49182fd134dc408c517a2c45386790e21a5b8d511338c16e4c86f24638c978e922e5545393711d21cab1290ab414989111d29d86590d29a4d46791d2622048b91118a44c474bf0bf2ac56468a1621a4c4d525e26e42d251d220a71891889156324a530c41458c2ad0b14e53d370bf4644187b10b21a9d96123e23c2accb10b50c98885a5611e8391314128450ce335c3543545b8559868e8d11372c48988c94a1565e88c8c34a4b90c125e25e858e937423e4153b0b948c9791936c43)))))
(br 0
(br 51
(br 109
(k 4 7 0x15a464718b310e14448cab)
(br 69
(br 42
(k 6 19 0x1191364148890b1aa3a48690710b1962ac6190d4ec30cb70cb21aa687499e20a474478ab1d22f4a50d51d2495310c31367181050b20a444898e31964c4d711921a41c5b9721563a4dd)
(k 8 24 0x1ae2ac958cf1922fc918d523e3a423ccb11d1868b8598d741c4648397213b45d3111922241c868bf156a78749ba0bf30c6488f1ae2b435d0b1ba898919051ba7182ad1105ca468982ad1d1aa2dc4a8cf2fc748a111d43444c838bf1262dd310e345c4a47199219230c444ab17e4345686494225e859074642846188d1921bc5590b2b2344918e341442c749ba0c88291914a156284d71062347491f0cf4ac30c9b22e41c45cb90d7186aa9230bf1863a455a7622e988918c332442cdd0c920a374e305f0c62fc6186f1ae23c858dd44c4948390d1ba1667488ca221ba34442cd74146489586b9562b4839552fc45c6ea6226e4348c8b326241c569961564f45690d216375130c920a374e301c2168e882a221ae8691720e17c32d3b0bf26c46488844a1a4949d8e930c4752311d20e5c88ba62196648749ba0bf30c648ad216375130c920a374e30659f))
(br 153
(k 7 19 0x12a718bf0c5444a09551a23a46452511d28430cbe85fa224a45c9912aa24c8ba1a08e98a3051116d19248c8892b45c8382ad1124a344b290711e32cb588e97e89832c4795685888957504284889ae16e5688890b2f51908e84a99686859a3e23c9b8d120e38caca0a0992ac538cf17e1565b8e31d2414dd)
(br 21
(k 8 23 0x2ac2ad1916e2166e90d1132169b8c90889565f84991920e2dc418d121a23a5f99609332c42cb341423c5392523e2b45b87b13e33c9592345c14a304474b32ac5f89313e33c4c92f1194145b9311d23544750d0a745c1568c90519e2fccb1191568584c992618918dd22e41c829c625e156918e914237426492a3a1664449314132442c4951d1724c5190e945c42cb706b966828918ab1112344d8979721566289297e2dc2cd0b1aa3247498614247c9494322616e1bd1911e4ac4d4bf1d219e42d2532c564618dd38c19)
(k 8 19 0x858e91423745b885a1a1ae15685a322266486ba0a20a44cbf0899054747488588e94a8c92517e658294ab0a548c688cf13e24a5f85fa262344449916e354648e930c2e48990d1ba29c74864a3210b2cd0510b2ac4442fcbd49448c898b35ac32c1ecab0c641c418931bc464649052264ec91a2e11a204558cf1d22fc435130ab2e42acc91aa6180e1562462ad1122e4a45c85e9d21172ac3e856a162845fa3216e9889b90b2328684d84d95627c5390717e24c474b32b253d0506598624c559920fa6e8aa21619e748599922846e86ea1a24a5f849a0a0bf4144993128644c7492532c2f48e91719617c6889b17e1a2828a71924c45c9134644645f852a464442fcb316e3544ed2f12521a558558cb1668586599217e6789f1d261832246112828dd14e45ce3)))))
(br 39
(br 109
(k 3 4 0x1aa2e486919)
(br 72
(k 6 15 0x4dc4452310d5f4aa8a1065a1a44c5c95b25642c7197d47442c8899215623a5285596629c5690721a2e4444d70b917a8583e90b285190e321a4748ca0a2324146b95920e0fa889375043a4dd)
(br 42
(k 7 20 0x23a1d2a095526e4a4989071a22e42ad2514226e4a48ea1a102104348510fa224388d11724c4508bf1928c8658ab18623a8c8e32b24dd050c51663a4688509961862ac74a7617ea785f97229c2fc8f05598643865a6e0bd42c2951117e2b4839ae26e2ac918bf44c3553112f1aa6488688f1722ac8b92b2dc2ac8b91d20a719161163a4dd)
(k 8 26 0x44cac92925e2e49899111332448d1d22e19ead9071114ec2cd410e34ac4a45599624a858558e314a42c948ad1a2468619113a454c929421424dc85a1a26e12322e61937129325132b654c47865a864ac838b721a1264750b1428c85f89d99642c559372a641c688b311d564a78e341433c689ba2761563151d1d24dc958891191d25290b1361425c86196612542c958bf35c32c4753b13635d0711917e48c50a2610532c418d717ea788e8bf1233545b8a120e9885291332444c838cb23a45ce30e93748b0e32be44442d4126e3449288e9425547489897d23a868899112aa1f49892510b54c9b9291724342dc24cb917a4bc928c547442ca1464434538d11c621a6195920e828718e937533))))
(br 42
(br 81
(k 7 42 0x26e494aa94911220ca18a692a33c4d8a715a2226b8b116e4bc52867a0e4f4a992b26a2268b8811a22cc479311aa4a4474cb11d38c44c8d1172845c8919b623a858569113a45349b90b23a8686188897e32c4488e9ae1f48393116633a6490d1a220c508db464222234c30b72fc6a8c91622ac3450d10d42c59886a9a2765e8db1c6828458e321a3a4dd)
(br 110
(k 3 5 0x1f51d14e21a458e9)
(br 69
(k 7 20 0x28871861a322f4748b719e5588c8ab4dc5c89b11928420d550a117235cad117246a685b8fa2328688891925623c508b919e1868b90d262354659352fc42c888e329a648688ab1d235c5091d192468658c316e564858d720e1968c94d11e2ac30cd5159444918db11d38d05)
(k 8 23 0x474828d71364dc2f91f19e1f435c688890fa50c71986186a788f10555435c8287d0be26c6794f0de23c688ca15630c2ad3720c32c6b9422462acaa8d70fa988314ab44c24a30cd71a245c2ad131361f4a189323e23ca78619064c46da321c66485990517a2c4928d50ab32cbf0bf2e44c431d191414749d871a0a21a50833d071866588b972142494a08d122e2f4568e914a8588e8c956420c558829424d847d052226b84646b98633c508b921641c74a4610d30c9892b1c648ca08e91924686190d2222ccbf10d36c2e49b841a32434438a12162f471a2610d30c5f8cf1a22c46a8930ab3a45b8919ae41c2fccb11d232354a10ab2822850b11920e598658b332445ce306f11f35c5f8ab1661ae918e3414434db58c7f))))
(br 21
(br 69
(k 8 25 0x23e6190b24a3a45f897a56216474a1a3217e42c8ba462162d69d8d741c48c45c6197e1bc8388f44c50c8292b226a785f917123354978a111e2dc83a6213e2fca98cf1022dc6a992246414e30a31d26e81a4bd1121342e8919322542fcb11191d2224a5062a32648264c30ba254b68a717c294b707124a3445285598a3a48711916e22ea192b226868ad08317e224b90bf1aa4a48688f1ae4142085e8ca2e4688891f42cc2fd191622e4868ad18a35ca113b14a2328e9592521bcbb92322630c64a160be28427cbf21a4a4a68ad26c444aa9050c3434534d1252614288a515a38c7491a1622fcaa856a322546a8c9142988519131c63a4dd0644ecdb)
(br 130
(k 6 19 0x1963442c45388697e18232c951a261a3e45c85858cc34641ae8594a22242d070d72cc48c464cb2162665992f0cb41d1d11d129435591372661962945b92f16258c839465acad8ab0d72cd4f0a3374718db)
(k 8 23 0x2845c8c517a2aa468b712645c6a84bd2313e294538c33a4718b319642c14a618b71264bc4788117a42d190cb08f3147199211a0fa648998e914e5093724a3450709b1372850d0a712626c508cb26a4ac0c89f03da462dc6a93513e32435433d0d2c22265c96330c48cd728c4dc8e9665f8b593d25226c5f94f14e4c4898e31d2344dd09198e0c328cbf0b92f4a0891a6e1468392b1233542dccf0bf35c294cb0b717e32c6788745c4743a51110e434930d142c17e8e91926235ca109307d32cc91c6378919b628249444d3714142c4dc94a1a27645c88afa2828e86a94210e6488890d16656c2986ba1627e44498a2623a5e8a725e4dc2f44fd1d1423052511717144d3d1b68c82fcc322e2842fcc119233c5b8d525e38c748db216918978e9374ab)))
(br 69
(br 70
(k 5 17 0x4752310e354828629322c4434a126a4a45689ba62142648a52823742ace9)
(k 8 25 0x558528ac9865e90b2522b45b53b12315a2fc8c9065342fd0d055a76828598499562b45f8b935c26c898d728444c8c992256172918d521a414859291c68e88b856a324a492891a9a43445ca11233446ba621d26e88e84a8fa2cc2c4a11ae27a899590b74141f46a91124a5545997e17e294828ba1aa1423ea6e0fa1425288ca3a3156d0a214a2c44f89916e3788e9055342842544d8c52fc2e51922636d0d0b92261446b85a1663147199216e33c5f4c31722cc52956059294ad0bf0d21f45b8a70ab44c478448de0de438cf19226c5c853905294bd0b111d464648d1142988858e31d26e83213145c30d1129a2b47188714a4d4688679422327492909f1869288c91d43444c8ea1617a4649b0bf13b32c5090b24616e8e95920e23c558e341444c888bf19633c838ad21a1869293135c294718ad1a244c868618e231438c869362264348388f0ea5c8d720c14c558a71a23a4dd10d36d9f))
(br 81
(k 8 24 0xb31621148e86a9723145b91711929c4a4d10ad1723782886791a618618ba2465e86aa1a1722847d11d21a444898b326e5f85585097e2f4688db16638d050ab1421425c83291a0be8b82f8de11d2848c90e29c6885c8a11f411a8e98622229a868a115a4f4688cf20e4ac41d131964949b8b32fc4341f4d10d71865f8db16638d050642ac898e914149448d552625b4a78d70e34dc9a855a2243435c50a320ab474c314121a4644493124a4dc599072fc35c354bf1622dc5e8db16638d0567c41432d1d1a2246898c30c31364345985ea265f830d0517e9b865858a2617a828e31bc23c3a4c32ac0fa235051422fcd70b715a26c6a8b11c636c8305f1122c45e8b32e5630b31c61566299215a2328b905192444718e911a5285588ea5e38ca79131d229cdd)
(k 8 21 0x17a898c329a4f4a790521a20a3e88c94208328491a3a0ca2ac5396b24a46461883113284a788f35c2ac658b32322341f4d11d2a08719922325c8828b30d532cbf12324a474b68d129e44432d411ae1428989197e5f43a5290c323a32c859071b68c85fa1a18648c9791723e2cc718db41430cc906f123284618d4a6e45c5c9251d220ab6855a620e22cd1308f14220c6da3215653841519106688689191ae44474a8214e222598ab1965f85288e98664b3e0ab3a43a51117e4ec959071962568688e91928415665a0a20a26c659ae12632c558ad1723a489a161560fa899311722fcb304c8c5474c911720a718db58c7f0e907f2acdd)))))))
(br 110
(k 5 15 0x5ac2ad2b13348caa88e9c650c9893711f504a78a71a244c828e9)
(br 130
(k 7 28 0x284474c31ae09f14e4fc998c71422444d8bd4ec5886596e1173046494a23a9191107d4bc304658a32fe6ba3e0c92dd070d72ac30c6b8d122e48c4350742c13642d0d23e29cca8a5282554b08d126a4dc889292cc48ce311d2524455915723e59c8b9752ee4fca39232524dc4752f2c24451908f99622c588a31262948c8619a22ee5986595641ca38cf25e45c71a9e19635c71941252465430a726a32cdb)
(br 140
(k 8 26 0xe918229c9795317535c9b8951461ae528ad2f68884fcab42c42d2b10d28453c6190b45c23a17e618a12e2344da8ad30a999492825b465895a16294aa93d26ead94309b9ae9185ba0e18248c9590b2da5846590714a50c4a95532450c9990d19230c9193d2f2554b69074c417e6188ba9e0baa49070be9952ea41d1d2da9f87d28628e9886b94348c3a4d10654ab51cc696d4941865590b5842ac929720529668e87120c4953d0ab2844742ad1128648c8b93d0a13148399224a1968e90b11a29c8f26e898db)
(k 8 29 0x5591d0b923a5dca79250fa23a509431868b8d114147cc59612fa12527a314a4a3a6446b91f11a2b4a193329e5b46da0e282aa8e31d217e888af8afa4a898ac8bf4dc5b450471a7a50c55d132c22268893712a23e38d552166484f48e9a934e684cc98b15a35cc28d128e5949a92f24a4ec9babe23a899532864ac38d551d29886493722694828233c5698b2ad2511d172524b5965282c8842d8b2842ad5327a234565371aa45c9a8d118b36c2ace911138c38c859652865549a94d5f43a5290e31d2475311172222fc9b9929183544c8b128e226619a920e35cac9a329e444c58d124aaf8b32f65ac196afa7656ca199111f554958db25242d0d))))))))
(br 186
(br 135
(br 141
(br 57
(k 8 29 0x2fd1108e96e4d4889372568292f1622ac8c9291193246a9231d23744346f0b344c8b92521625217e928e922e414888dd33c42c5e92f1374449e91d262434378832326b8b393522e14a9492526223a468a728620a598ad11723a8689da923144950b1413248c99639c2229893517250c504aaa4a4f435d1d11d32c39d0d0e75845ad491354a4644948cb2c23457d19229a828a78e7464262139170c63247389924642c498318e244892905246434688a531624c8baee17e2f4588a533c4d4928d712542c9489b90644452886a622226285fa32324b330c718db)
(br 63
(br 109
(k 1 1 0x159)
(br 113
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 72
(k 8 30 0x2cc42ccb1d22b4678991a21966b85f8a65ac8b85e8c51322c4408a519e48cc305f1665c8748cb13230c930b71662ac9588d26a44c52931192584325292162648b8c31a21666b8c50c5444474618a51929e8858c946442cad0cb18aa68629d220a30c9797918a5848c861a2e868c221a4bc689250bf45c345292463148891915a196858a50c53a4166619ae1a227c9583b0ee1f4498991062b49b1071362cc6890b21a464958770be5c8862762e49894d17a4445589898a32c8c93d2262b4748b0861a2e868838b713230c8997126a5348b95321644486a3a278dd)
(br 177
(k 7 23 0x5645642b02b50441561312314889232164d44444c42b29e4f46a8cb21a8f84ed0d26a4c54908f8569485ca563740ace90618b30ac5ca3214a25e4a4c30d14448c8b319e48c4351d216374748c223e4348c868a2221a8b865936474918cf256374858e910c156678c8a622e4a190b10e46450a4a20e16e689050c3474958dd131434494ab0c3464858e910721aac87493b23a948920d12cc658bf44c4449290b232434d7)
(k 8 20 0xdd33c8c91311d2fc1bcb90b314a6b8568b71aa2348c8c932c2928692314a4a46891f2222b2828d7232324c30e915a45ca7931192314688b71ba29c2ccbf0b72e42f4d70d723a15a929191926588e897a1a44c9891718a444444d714a4646492330c2b0dd1922dc4c4b30b72e4444529ae1362dc6a8c932c2928693122e44c9291d08318c09c6f1321a24f89891a102558a514f4646492330c490988cb2cc2983e99e0de53c658a735c136828831ba234d10d75ac35c5b8dd2a64c8598b70fa4991711d1a229c5b9171725f8929310d14441c50d2aa42c529191924149792330c4f))))))
(br 99
(br 21
(k 7 21 0x1a2619351c632c558bf15a0be53895097ada2acd70a11561868290d30a2f4568a08d133ca18dd0ab2fc7393619630c4a8ab1c637833c9b1ce2f48b8cb1c636c4709b21a0e2928fa2b24c4589292e420e8e905186444978db15621c6e96e1322f4888a71a22e43e98a2821569ba162223246d8e720e2b519)
(br 39
(k 8 30 0x26c26ca117e294738dd113324378869561864142709b0d130c5290724621c6e8e91c6468988bf14e2cc470cb17e2c4c39711132ad1d0b32524347d14319629255ab620a5c85892525438d2f0cb13236c5591d22e1bc918c310e374b71052226b8889352262844c8d11721f4c50d70ab4dd0b0d7216324868db1ce41d1914f14a30c2ad4d17a232ad8a6a6a17c448cf08e48caf9431ba41c478a39112865988c891a869282e4c30ec3a4618960d6388cb1c636c4dc478b323a1dd0b0b31066285985594222498911232254538c519e344568b91ba4d84d85596630c918db12632c378872dc91)
(br 51
(k 8 33 0x6194909b4a42b5191ae444929410c915a9e88c8ba21a53488929282174a192527a4644a4ad67c4345697224a5350b19f11a284889291d24f51d0bf1a29a8558e716636cc50c30d632c5991d2dc2e49d8d718638c7497a12a0ae508c917e39c7d1ba27633c739472924f48692f25257c388b716647491886ad61bc8988e9111d24a49907b166474948fa16e6594321636c718b08b328233ca192322238cc305ca824a49894322632c8593d1ce6884394114e30d3508317e39c8ca4a18a4449491d26a2dc8589f10e38d170bd20a2343553106d1342e94315a4a49e892a6a11241c599313142cc658d12dc4446d8e72528c8a48d51b639c8ca1a1922f45689b1323e8a088d2162645891116e434718e94746e922069bd)
(br 48
(k 7 24 0x4ec44d7115635c958dd14f57c4ad6d2b625657d0d14d292b3895aa616ea385ba461c6978bda6e2629e94324a24a8587390d15a4f5190bf1c69a8898d70be4ec5c90d22e39c3e8db3141a257d312924f4a192525217e38c43a6a11a5c4978c326a50c74a822224a8829ae24a39c868db314858b293515a4f49490d46563)
(k 8 26 0x86886a9211a8893d24a0b34c51d25213618a3e92f13230d410b71bc38c628ad4d450492a3221a4648892911a50c6e8e717e688534b68e92b29894927a50c2c5250692be6244a8bf1d2314a1a824a444c505251c69a8648e71b656ca1a32b1839d252328586b91918650c4c87d17242c1c525072262d685c91e32e8e88ea5239c8985256d5ac38d350990c6688408a119e44c498e317e29c888d10fa50c6e90d23239c9b0dd1962fc858e345c0bc1f86f13e23c3d8871ba5b8194c29362f4a49251ae2845c87d3142ac5389b28646439c8c91d1f48584d8e7166929290b32166587490b45c6d8e30d72764d49492519e48c719861364146188b90639c5f8dd3459f14d1314ac9194f33a624a392f1414dc4bd0d29228ead93d12b4a4a192509b222298658e34d43248892a20a6b88693d24a4d4c506f19236c73a322464650b58c49)))))
(br 51
(br 72
(k 6 19 0x11d23e186928d115a48c6790712618a748dd0c3262868618cf14e354a690d32c33c688c5222284748dd18c4445c9252323146590d35c738e31b60c3444828d115a39c6a8db11942c5e8b90c31968e92319e21cb7)
(br 207
(k 6 26 0x8293727633c648d522e3149786ba2232e3253124621a30d4327a4942dc86a3a18a3453511d44c2828291d26a4449311142c738889d222235c858e74642e49892329a42c8c8e94a4718db)
(br 12
(k 7 18 0xd718644c98846a1a444738e908d4a471868852a223a46e93d21a4ac928ad1ce4d86b8bd17e4943e9291c630d1d06593639cb913110d4744154926a324a092922221c6e96e1c63a45c9132761566b9251ce434c51b626e4148e8e91ce3246ea16186324858a127a2b4838b91ce36d19)
(br 33
(k 7 19 0x32c6186196650c718db1ce1865f89a9620c6648738c32e438d2f0738a726c434ab1b645c618871ba5b8950ab1862cca992f16233c869ae0c6294438e70de2e46e8c91f4186888d726a4349e9251726289b91123a39c748c911a3750b0c319242c738db21a41d19)
(br 39
(k 7 20 0xa54d45f85f93620c738a08a12ac6e86e88698639c7191a0a617e2cc6911c26ca19491ce17a55ab626a648168a12e42ad2f0b914f30c1ac4b25e2929d8cf24621c6e96e136444950bd286444d7061a224349e9251726285e8c51a24a44690523a3a4738c916e3750b0c319242c9e90d15a2845c8e71b641d19)
(k 8 24 0x44ca51c63a46e85992a2842f8619ae11e3247d06326427ca71192b418c599a226a6a86888e1ba4d4bd1192fc344508b11563a45691910e2f48e88ca1639c30cc91c64688c97218627c598ab1422b4464b91961963b92b1c639c9b0a394f30c4453b25e2acad85997221c918cf23a374b7074ada4649a8e72264f4869251a22e4c50bd0c6186658e91ba39c6d8e317e286444d70bd1f44a83a4bd2222846893112a2b4718cb25639c9b0db17e2cc4717f2621c44a8a12e441c719921362cc53cab14a36c67923186324438dd2dc4344449b1ce3a49e92517a35c6e8b93142826b8e916e3750b0c326253c7390d27a36c838ad4642b))))))
(br 33
(k 7 30 0xb923a4d88e9ae254978ad1322c46a91726a156858c50d7444528e92524646e8374b717e988c908296e374868b134426d1310d1ae50c9a8a514344c5c8a71064646288e96e17e9888e9925988392b22e4f49a90d0d54c4948ad18a42c285252263248c99639c47cac8ab2ca41426cd7149434435172164d46593d1174942cd1d0bf5ac898679134a435c8294a2228c85b99239c35d2330c718db)
(k 8 31 0x61a0a2f46e891a4a3a4888e71c636c414cb0e924a8e82fcc31662ac7196217a2829292b22638c43a6a26a32c5f99228211c9491d1ba2549897229e4ec26d3127a4d49491111720e8e8871ba5b833d412226b8888c326a4347493d24a2e4c50524d72ac828e91ce3246ea161863248594317239c6d9074642cc4d8c311a50c95923105504928d113b33cc491f26a21c6488ea2637450cd718a18a0fa98a2215a235291d239c4346a9252aa5242dccf32c4a473897a7a2b5190b717223c3b8870d639c378cb22e29c6a8831c4718db09d9ae464748dd42c91))))))
(br 109
(k 2 2 0x4bc54d05)
(br 113
(k 1 0 0x0)
(br 153
(br 57
(k 8 33 0xb593b11932c9a90514a41c6492f1ba186678618e239c1c46790e1ae3b8659551ba41c8c97e1964788c88e1963d85b4cb26a4641d91117a4d835cab48c232a988c8d1346584ac91f32c8396e18639c6788696e21c4d8dd2461963b83b2a666d5f0c318c30c9f12521a1a2888c5142414569071ce4bcb3055a3a26c6b8c515f16e65ab6196584978d52224d474a2e2d63a4928e719e4eca988c96e374838632464d44f99b24c4c4929191ce9588c90516639d4311912b0952ccd71ce4149193b1ba8588691d1aa39d13)
(br 99
(br 72
(k 8 21 0x1170cb474748b91ce30c475110ab2f432d4d21a186828dd0c30d7464688b920e44c8e8cb1424346a88c9d21aa5f88399239c2e468a0a3740d0ad12926a928c92822dc8294d13241c2dccb0bf35435c6e90725244d591193a4464838e923a8888c88c96e33c8993d18623a888749aa1f41bcbd0d52fc2fcc91255544454d21a39c2ad051ba3080e2164d48c9071963547491120a534868828929864d88597a2b46e8568d520e3a48d09f16630c6a8cb14e3884f8e73142ac6590b25648c889072dc4f)
(k 8 23 0xb71921865992b1ce37426c8d26a31439c378c91ba858a1143166898828e956c42d230871ae44c468ada5e1ec828d516e3a4ab10b0ab4148b8d51ae44ccb01c4349a849a164ac19e9290d14229c828e72cc26c5287122635ccb0a51ae2e4898e746426c85a4617235c898dd1ce688608830de18c4a92f162464858a517a4d45b8419721ec2354322639c44cc91aa618560b91ce598d711a5ac9d92326a26a1a2888b71aa618828a12622ac8b8d51ae6584951d20e32d130cb136a188e9112ee5248292519e48c9d8dd42c4f))
(br 51
(br 115
(k 1 0 0x0)
(br 72
(k 6 18 0x13e21a5b9130d62fc2ac6b929172434479662169186b90d0d75ac9a8d10f650c978c511942cac93b0bf44c6a986055a2e98886a3a5644091326e3a4679250ab23c5c8771192fc2cc5599235ccb)
(br 207
(k 6 16 0x8f106256558d51723747490d2264a4828828569562e4bf0a6a3a2c29290d29e44c829292b24ecc308f14f4648285f0e21f44349b19e50c858c30d544c474d718a494cb)
(br 12
(k 7 17 0x27624a558c912533c5c90520e3543d8dd1d223286867a2613644c6a9232fc4648894f23a5ac85892ab223a5e897a7644c6a98622e232988bf27644c1d8b9093156232528b920e564858e924a44d3f0bf26c2e52b0a719e42c7710b23a59842d1935ccb)
(k 8 28 0x558c51a22e46a87b1ba3a42cd0d22607d2cc9197e0a5204444ab21a45ca192f0de2e4828c91aa6185c8b711e23a528a727626a628c912a1365086aa2614a568928fa2166b99616e1568587b20e26c748dd0cf44c3a48692526244c42cd717226ccb0b923a375050a11ae44c6e9a220a4748c9252465f859853932314888ac9a215c4088c97e1ae5e84194a2625c85f99244c6a90530c2b1412aa37450905252434658b91aa3249894319e2349a885a3227c4c45c96e0b342c6291126a464ad89b13e2f86790b21c14a8e8e94ec41d230b32224d49197e1562945e86f1113145887121626432c8d16e3445cd2f1aa4146498619626c53a262185e88e9661566787b1aa17242cd111d5ac9d86ba4632433d1309293644c6a9232fc0a292850511464978b72d64eca190b226354c30b70a730c41d050e2224498a112a2b4678c92263543e94313b42c628d732c4f)))))
(br 33
(k 8 31 0x8f1d247c5ba3a2322f4d70f627c5f8469362226792b20a374474a49194343a4949172169d835cab48c2fc4354d2c249427c7d1294149e8bd1aa4bc649860ca4f4a095514245c468a523247c5b9311923548394f1ba2167488ba564d42cc6ba1a17242d050b923a4d46b97e12926c6b90b4ec26c85a461962fc32d1f2324443d88894e354599591a2222828379ae156978c930dbd08e9961362f4d719e3748f95929e26274867a561ae2852526a23a375050ab48c414598d726a48cbf0d70d653c32cab25e1ecac9860a74346e9071d29db3e196252678d116e47c8b8c90d74c46a9070c53a445d2b1ba0d532c6ba1a14e828558cb29235c9a91116e4646297e11d26c6e89f10e3d8658ab17e14e358658b71a23d92f30c25e8690519227c628dd26a444858d74ec2166b90748c911490a14948c90714e898e7)
(k 7 16 0xd71254ac8982988899e41c868b92264c45396616e2cc508bf22645cd10d7216918aa96b16b23ea68d526a5046490507b4644950b25e50cc31ce20a1d28e92521a1c49888ba322b2a188ea9e17e8989d91317d4746a94d4d442cc510b35ccb0c916e2fc8289f0d611d2ac294d711e2e48290d2cc42d23119119494434b71a24bca190b30c2dc618b914a5546a88ca16314a084651d3246b99639c91)))))
(br 177
(br 99
(k 8 22 0x1232161f44951316b2642fd171a21ba48c598f6226a1889a9e1664186f06f2223545b98621a4947491932c44c8c92f1262349d8cb1aa5644653512b54c4ad170c548c32d5f0ab2dc3446b98619630d430d70ab494738c91ba858c21cc0716d232232898c522248caf93b0b730c2be8299619630d43125232264689171863750b0cb20a1a4a692f28648c629111869a8494cb22253442cc30cb50c9e8b32263a444442ca51922cc898e74642f4c5105524474749134a444c8c8c513639d0d0b31a23148894d24630d351cc49)
(br 63
(br 36
(k 6 27 0x748d114a2c45c8678ee2f4438d712659c478a718a2462acc30ab27c4455b22e2da5f8e70cb1565b8899662228c826cc3196a182dc5591930d530cb2524d49193123249448d1322e39d2b0cb232474748c91ce3750b)
(k 8 28 0xd1444b5861a0a474559192163a432d0d29e2cc2cc868cb4ac4748c8e744c4dc4d8cb2164aca192f14d2ac568d520e2cc33c4d9d23744bc558b34344648e8e744c4148e91312b42c4a4e90e916e9891124645c464bf10d2326b8e703d8b14ec4c84b2464644f98b19626c5590b1666181a308a788e9624acb690b15a4c4608b918a0de5e91712330c2854311d22e5f9194943981d8ab226494918d718a1568889f0ab45c44d5b0ab3a4284b312925e474a796722e56c6e8b321a82888a322b632d4309da625b891aa61ae3a50b0bd1924948c91724642d2b1ce1588689f0ee24c9296723220c958ad2a645c6290714a26c7494f1ba48c3a4618dd33c32cd7131186324b317e16629c5fa2612542c89a8639c43))
(k 7 31 0x186256658e912b4646e8d714123a256659191d25346ea1625619e8592311746432ce91ba24820d1116e32c5598a27632c959234d44ac8ca8624a4748c97e1964ad0d11f2622b45e8c917248cad91d2525246789327a374838469d24944bd0b135464a79170cb0d74144a4cf26a4c52b1052be868749352166a89897e11f4154310c738a186ba5639cb30e92e24349484c956464378d714e39d13)))
(br 189
(br 99
(k 8 20 0x1244352b246494a19131d21ce325190e9216888959130fa4943587b0de5ac498b71961962650b10d23244cc318430c4ad0529c2fc53a2e1864ac62935226464a1895a4a1bcb586193742c44ca7055a4644c9286b12629c4ecc312b3443156b16e26e8581a1ae344a18c4a4647c748f61aa14a8599601a29d1719c30c919131d24a444d350c34646588f8cb2dc4650b1ba18a26c918cb1d2276948918e92d64dc6e90718c48d35232232495130cb1668581a15a23c4c96b2a64ec9190b22632c6a865a0e3a4474a6a221564945649907624c858829a22225f9430b732c538838e935432c898fa1a24648998619650c858a745c6101c9109588ea261bc5588d13254c858cb07d3544ac4c86f24c48c898d52166186a94e17e29d17125bd0cf09b2dc478e709b21c5f89f0a52acb587b0ab1bc494659231ba498a18bf45c44ca713b28644c6a90b30c2b)
(br 63
(k 8 19 0x24630c8593721a4bc8991914e20a39d2b091a264ac73a4a0cb24ca98c35ac4acbc96b13644c92923156444858679d22168c8e70ac2fc53a2e2b246465a861964147491324a474378990e92ac5391710d24c8c8e70b31ae44c978cb1aa44485986248898e91aa434a694320a4dca9882a5642c648dd10b4647388e98b0e94a4a99371862466b91310b232494739721ce868659072223a4d51ba28630c6a90b17a2fc9592311d2dc528cf1ce2466b88c92544c6e8023086591d11d44c748b32b654ca18c91ba41485892a562168c8e710c91)
(k 8 22 0x9892514e3446e91f20e32c42ce91314348c85f8b344c48c85a6a2624447498a276136618b72562cc538959a256c495131234d430d6b2a646456c9b92b42c4ac898e93142b0b70869969d96b12648c888712a623a4c4c315356c9a892a264644dc688c342c1911d2324446b90725e33c344e90b1494738688cb1865b8598cb1d239c919110e254c32cc32b64d4495132322b64dc95a16038a0873a5624cb59232221c4a989498656c9a892a26464524a08c342c190ab28226492855a46344389530cb30cad93512544c4dc95a162268c81a488918c321a00e6b89d94e4a457c9a99e24c44cb316e42c8c80388297e958e710b2764ac6190d2264945f8d714e658598e9226474678cb2522269a8e710d2dc8c88e8d11868583224644c748c521a39c2acb723211e2cd0b0359f1311d242c9b865a1a262a78658e71aa9586594e4d489889a3217e2468992b494430cb16e48c8595b45c434a491920a39d43)))
(k 8 32 0x9888391321a9d8b32862b4929490cb4ac948e922221a4447492b19262855a3239c14a3f8871a211c4f8a110624c5689b27a6ccce88f1ba2ac8392f17e56ca19191665b86e8e91ce30d0b0d526a494829492523a48884ecab1d25846e8a1256324c50ab4647388f8cb20e2fcad9432322ccb70b91ce37461a160c8918d725644c658e90e91962cc47a3a4647388f8cb23241cad8b317e5b8959231ba498498b716639c61a1611d30c8992520a4a444d3512654c918ad8cb50c30c6596e46439c65a5614f30d6b11d1ba30d0b19c3a44ed1126a564a096d2922be5b50d16d41494847c948c923a2fc4f8bd1622b4508cf4ec3d8a51ba6ccce90725e56c4d8ab2dc32c98926252598ad8cb50c48c8694354c8c8498a71969588e8b91ba30d0b6f42b)))))))
(br 115
(k 1 0 0x0)
(br 141
(br 195
(br 39
(br 110
(k 5 16 0x1312da5c4378bd1a26246295523e44c858cf1d2584504d7)
(br 72
(k 6 15 0x48c57d1d1c644c9b8d10ab3a45048ba4a26eaa891a5226e22e9895529236c97a1a24a156a0a161c623a8391326a64842c869863249e8db15a8c8a692b1725c4b0868a6a21a8c85c97a444948db1c647505)
(k 8 21 0x618658b325e50c948d157c48c9b10d2e420c9194a17e6b89d9434dc4953515929251cc494318626e9aa262468585594d27a41c868db17eaa857d1d32442c8990d1b68c85052b2762da6b90b1554645051d22230c9a868a5248c71a0a22228457d132da36c3245fa6a6244ad170bf50c2ac6ba164a44947191d2523a52311126e2e49e9491b64bc85a1a2fa434838a117242c6d8ad4642e44d8d714a59ca99710d7444af90b13346424c9ba5e38c2dc8ca5648c4ed35252475056f42dc5585053113149494abe3144688698648c48cd70a0a3a315730bf55435d370e350c4953514125e48c74a161663143553544c20c5b8db4644ac9b90b13b5644dcd724644436ca4a321ae5e92910d4749aa0a2220cb4d51d292464949052164ec4f4c332473)))
(br 69
(br 110
(k 3 3 0x262584504b7)
(br 48
(k 8 19 0x13717742ca18710a126c9a85b88d30c444c510720c2ad310a51ae8c8195050de1725085ba6216e8e88288f25e27cab10521a4dd3b01c4948e8e32323a5230d71365042b48d11d2842dd311064d462850a3218a3a48c8e348c0105598626c5c85694935c4354f09b17c3a5291a226e478868d746426e88929232aa86b8db47c30c6b8b914248c6d8ab1c6475050642843a4c317217c4789b29e35c4346ba321b68f8378559ae14c498cf10d474474a124638d0576c8987191923a648828b920e33c6a88f19244c8c93d22e494bf)
(br 100
(k 3 7 0x44c8e8e322e4149d90b)
(br 36
(k 8 30 0x2622949a8918ca2cca08529421868c88693621aa689190e232898869114dc3145b95618a6b86792342c29ea48d0ab235cca85d2ca344b89111414645591726a4a47191d41423a5f94324a2ac9a84698a42c262b2a321ae4dc8ca7a53445c8ca1a2822fc9e94d1b6aa848d0721a36ca116d2765042e52b25e45c8e9592464d4948e3415db1191d24ac9e92f17a354659352524947196d20e36c679130b74749b841a462325285c9422264648711917e4d8628b72ac464d711942c11c6d90b19e30c688b896e1ec8886ba325948b93523a4a471a0a0c84d85e97e1bc6184d9662869b88713129441d0b26a2ac62898a321314448c91d35c2fc8ca261b62ac678a148c73)
(k 7 17 0x26c98852a2e30c8890d21623a8288290e44c44489a32292464d713522e0b3435051424745689d94a21c50cd70c33144bd0b0a11b6494418e92524c41ccbf18a5c861862892a166b8a52be23c5c8b72524d47495617e17e36a2619e494748e348c30c528a796e48c858db46419)))))
(br 48
(k 8 25 0x9911e24c4a8ad0fa29448c830b914a508508be1c64698b10524643886a3223232cd70ab21a4649a8bd0ab42c9b0ab0b316e36cb91ae144688a711a45c234559861423e8868d74642b4468ab2944910d2aa51ca191d25247cafa261354c48c90520e2cc9297e0d74448b8bf21a42c4346ba3217eaa8a6891aee21aac94f19e21a8e8e34144745fa260084f88696229c5085093623259882a9a2b426cbd1232342e4508db16645c870832222847d10511a38c8e94a21a314929231d245c529562324348ea2614e2ac659131364f46a8b924a5fb7a17e4142c4ab14a2848c93d15a2f42f8858cb35c20a508651062649b10d232898868e947416e8390b1562c46d8b32e44345350526a15a8c92927a2329289aa3a14235d2310526447491a2e1112fc8291950401244474c91fc23a42c678a717e47d411d2584dd)
(k 8 23 0x1f41f49b14a35c4389911a1ae538d122e2aa6186a91144c30c6a97e2764645095923a828fe0cb474c911d375db032068868c50cb95f3151110d2dc5c8a09ae16e388628b90fa294508cb24a9b9070e31ae91871a8626c56c4f8e90de48d0b0b344c2fc5b8db464504a688b9494ec8c88894a48c95871a5e4a44351d26a828888e327a4a42851d22e264c910b19e4f4b09ba3980106488f97e4f4928a123a41c5c855a161424d8d71111c64d49e9291b62ac74a461ae17e8ea1a23a1665fa262221868690717242c6da322825c42e52b25e44430c6da3248c5051d26a4a471a0a3f81912526220c5f82ccd723e4751117241c50891a2e17e4450d0ab14252867a261862545c8ad17e2851909313630c8891914a1728e92926a8285b8bf18654c4d4cb2162ac435172269d8718bd27a534619923989886b86f14e5852b37449))))
(br 110
(k 5 23 0x1ae2e4498bf4c4a994727616e9e85b9322626486b99e624689612aa50c5e8c523e44c858e9)
(br 0
(br 51
(br 12
(k 7 26 0x17e47c748ad1724747192b29250c9e88ea0e2849289291d44c4448e8a145c2ac6ba1624694871992166111234aa97e2848b8db19e26c5ba1a11117e618b7216434568db4640b12fd4f1322f4468870f6186979772be284958979721bc8388c94a2666789f0d747c52483a7648c94886a3a4d505)
(br 72
(k 8 22 0x1569b9190cf23a324828d11114654f13d1924c88cb2a232918be88ea0a2fc688c510d2844d5130c520e648d72321b62fc9b95a23a35cbd4cc5246489e9ae4645291311a4d44c92906517e68883a3ab582e8b317a29c568d11323e88990d2169288e8c945c27c6288312a4644c4ab19248c678d71622954110d20e48c8c8c511236cb908897e4649486ba461f44c9250c5232a09431a241c38ca11194d44348ca162828b8598d70d730c9d92311233c52886a3a2f48f9171b638d0510721a4dc919191b64189a8cf2328985985fa3238cc913c1444d4bf13b48c8c84694a2aa5c85ca3a2323e88693214e2ac6789914a38c6ba0a20a35cd110b17e928929190d5434a10a517e1726a91944c30d1710b20a4449892914a3148c91d11aa088c8e332461)
(br 207
(k 8 25 0x6491911d21c328d10a5284a18b72163145356d2b22164d86491a192475410e9186918464c313544cbf061ada2f4468871425dcaca0a21a4644dcbf1424f49192510644c8e93135c654314c3262474528e94ec504448d11062fc9891323248c838c51b65c820c6917e1643884188e1944c85299208207226871284324891f446444c9897e13a648870bf1f4918ad0e94ec2fd251421b65c883a7a1925e85f9194344bcd711347435cbba1626238c7490d23435c6186ba3223e5b90b2ee20e9d8838d72f42848d2464a49a91d414071050de1c4ce97d112254688e91924ec9a9291424945691922620e9e8829592328686b8b92262949e8c916e8e8508b30b720c4d8db1862f4328fa14248c8b9412322b46ba6229a4448c93127a4d4569252fc61)
(br 222
(br 100
(k 4 9 0x2944451917a5048590720a25448ce3)
(br 3
(k 7 22 0x15930c6b91d1415dc3e89b3165fc67862a262829d85f2aa48c4648313e47ca788c9552824f44a8ad0fa2e450925141354448bd20e33c919352865f82fd1115638c5550d1d2524949412342843e858a1a19e6b91f0e34bc8588d2461728e92926a4ed05)
(k 8 28 0x276a091d216172475371861563455f10b5543885b8de4d44ed4318a0f698856a3223226c8310516e38c8c94225e38caf8cf48c30ca7a2618a162618bd1aa1f48c92320e32c568b92fc0bd2fc9b14a46426e5f97f2ce50ca997714a17ea78cf2be5046a9231322f48591725e618919115f42fcb910e0c34c4314d723a2623288d09656cbb898a762323d8cf2460d25f888a2614a4083487b14a438919622825c95610e4dc8c90d284564aa9711ae1868c8a50d74445e85091a1728f8a4a7648c9a92923a8285626e20a6b85f0f641c1995511211c2246f1a2254528688ab2e42953b0b74c49e87d15a15a8c83d91920c4348c9421c636c748d719e535231052625045e8b91aa48c478ad27a4949a97e1864646a8bf44c61)))
(k 7 16 0x1110bf41ca6861511504a18db11d2229189ba6a2dc52491a161868b891a522823144c4e332427a6188897e8684c49d1115b48390b21a2b45c8db4641b62ccb9292234858b690d474618e311d35c91861a224a432452a324d505)))))
(br 39
(k 8 27 0x48c505110e92229b92b1c647c6890711d28435d190e323a8b8559191aa8682b2559312329b9650f64a4a185c9aa30d13141141494505112865249891326a34447955111464bf05ba3a2fc62898a3230c7199228221626cab0e248c6887d0de4441f52917e0d72e51d149234648a113b4d435d194144d498941112524528b920e36c2e51d16d3a45087d15a4f436d253121868b94311d1928592911d1c636c61861a2e42c948e948c44c8888ba622be618d743444c83889172284858db15a8c88882d1421f44399514a5042e886a321ae4ecbd2464a442cafa3a4d5056f41d298959226232648a0a3a11d2fc4c4c912a3a48c8fa5344650b0e32345b48988ca169b8d70e30c52fc6491326a4a4748a52324751111117e26e989172328689a99123a1a2a09292224646d8e341491)
(br 63
(br 100
(k 4 8 0x658a08bd2923150714338c8b899)
(br 48
(k 6 14 0x107474888bf05e97e6189ba6a4a48c88c9ae1b65c85591942c11a9885fa22464508db4342fc328cb14d26c2dca11192ac564db1c68288e8c8a6246513)
(br 21
(k 8 28 0xa126e41c30d192762326b84d8a14344ec8ea1645c4744c87d2aa4a4928711a250c50a262324c48393b26a48c8b97e0a614a9b8a0a765c4505111421728e92f2464a41f51926a38d050a122226235d190c32ac5c892a162b2284498b716236c6ba1a1c68b8888bca3a8989b87d14e494508b72864ac9e9491121aa9883ea2e4d48c92320e5f830d3713b4348c91723e6542cd2f2ee1ae464bba5648c9a92917947471a0ade85c93b29a4ac4c89f15a2f4629170c32fc5585f9aa494918e920e42c2cc9899617e4689b8bf26a4f48b94112a2b49488711a4ac839231d2678434ab11a2fcb599132e4a4888e94744c48e94219e465131c636c4645f90b24a2844192335d63)
(k 7 20 0x17a8886aa8228430c8d13224a5592f31250c9a8db2520d75044c8c31b63a523088aaa68855a1611120c6b8c515a2e43d87510221c978ab2462845b90b1b68c850d410e348d1706f1370de26cc327627c478d1132294264a11192ac91868a6a2348b858a3a4a505))))
(br 69
(br 48
(k 6 14 0x1861c6445232161566b898a3223a8b846a2626a09aa692320e33c929172fc2845f8c5232868ac8b91a2294b082e5075045351126a4a491852a3238d0512b232474c9)
(br 21
(k 8 22 0x61a3235c30cbf27617c38d230d721c2fcc50bf1ae3e88590d2e42fc9b061a3289891891a32aa81691113621c5291a11d41c5f8db23250835cc327614aa191916d2cc4ec9306f4ac719232524d48ea0a17e414558598fa294438505052525c84db222469886590547433d0b1311868c8558c897e20c8e9ae2328981ecbf19d48c8c92f11e36c4989513e294378ad16218c85aaa17e2c46b8bd10e294628ad1c63a48d12f2464149a9191b65083215625235d1918a42c2fc9b087232918a094f6544658b11d5f4465771416e418c9b868906315590bf2469d88ca26222015444a09192fd550591d22b4388b11a24a4a091a20e2fc8c8db28436c6b91918613a529110ba1ae3d92310d4ec2e4bd0d12346756513b4d4948bca3a45c71a0ade844cc323a38cc9)
(k 7 22 0x1252fc5084fa3a246a097d0a218c20c8896e246528918de4bc438ab26a0de898889922460c66191d2522949a86f1922ad0515528254c928892522845c8ada0a6749e90d20e48c6d8ad4643249d91d42c45c888c925248c55888a0a3a4a091a136234558c50c650c2fcd1262166509130de20cd7)))
(k 8 20 0x57c9b8438de8288d10626e26c6ba461ae5584188d2823a45393e0b94148f0ab23a67855a2615629c27c7d1725f85999214a0e2828c51360de418828be2543287d13728430d1f11e4644651311d32426cbf10b232156828831422fcd7047a0a30c3791f17e5c8c217226c2e4bf142314314d716e42c2fcc90ab44c3145fa1a192444858db17e8c8838d71562b2618a6a7648c9493519e21a8ea0a13e20eaf891a6e33c6884a8d728453d190d718a34471a5e2e44749aa2623c8f88e859a225f8888a52e25644dd191075045e9291794749aa0a2822fcc96f42b)))))
(br 39
(k 8 24 0x14f1ae8c9170e9474379431721568593b21a41c474a10a14dc4bc9b8ab1c691853d1944c2348e99111e5f4aa8b92325f84dc979ae4cca68504b92c24dca395b22e38c868a553c8f8c322216e5353b1552fc9192910d26e8e89da6a82829471a224142be838e3474859921864748586b90b4648f94f2761c636ca111d45c8686795544c26c8889898641c9e8d7246494b08a7a322e4a497e29e35c5f88d112282509953165dc688a7949464b8899a222225053b2464a4434b8a3a2769aa0a27a25246513131474c96f4554525050ab5049193d0bf23430cd110b4642dc4f8991b6628448d72f4464ad10d2624948c94220a35c9d9111d22b45e94a29a4344a5191b62fcb90ab1724349490b2463a488883a0a38d1d14f21a4751311323238c5e93d3241868c90d27641cb98471424bc5049f0de21c3591319638c6da3e2824446293529a2b49e8832623a48c8d10bd49426d0d4dc91)
(br 33
(k 7 26 0x4945695622e9888891a4742352310b4ec5c88b8de19e83846a6e19e38c6d9421628688ca2615f4448991929248c4795524a41c8b97e2762cc588a115621aa493314a4bcc68618b317e8f89da2233c718a09070e21b4d733a2c2be85c8d74642fd2b13b1ae5e9232522564351d13b4d505131226474a09072324ecc9)
(br 51
(k 8 26 0x48c6b88331641c4c51919e1968e85f13e47c3e88ca9e2329b93b0de1c6508b91194344651306b8c34445e90719e50ca49232fc4445642e52b504be90d23e5dc9994d14d4ec919291414749aa0a26241c2b45e9ae4ec8e9370de4f43e88324a284475171724344dd130c31ae44c2f8b920e4946791d2465f89d90d13b30cb29170f65dc95897859a6e6b8a199e48c9493517147471a0acf81b6a0ada5f49b86f15a2fc4d4b2a4617e5e85d0bf1f436d3d12353417e91a3a11944ca112345c2fc8ca1a1863442aca09ae21a5c92317a4a47185ca3a4d505244474a79071c645ca690517a4ecc90aaa621d2558a124a11a4c45ba1a4a44dd131114d4314748db222344868e345c4ed0b06190d4c4898cb15a2e4508db46426e8c853d2f2eea094723e4cca686bab215635c88a7648c948b8a3a4d5050bf11944c838bd1325048b90b32419)
(br 100
(k 5 11 0x98898a3a45c16e45d1d0349d87198a2644448c90517a4f49d846a3a2dc10e8998a42c8b)
(br 63
(k 8 21 0xfa4c4528b30a126c8593518a53432cab0c34f42acbd15a46420c509ae24a45c55a461422ac4c4e92464747191a232898bc93720a5245c93d23248c48d252fc16636ca126a4a48890d0ab42c53c690ab12cc5898a3221c4dd1312335c6188e9192fc35c8ea0a28242c4c51910e35c5048d14e1bc9b86a9063442951718644c48c8b97e1864d48c8871ae4750567c6d0a0a3a2825585fa4626c6b8c52da4dc4750d06197e48c8d26a42c2fd1314124642c6da3229e4dc978a09ae4ecbb92317120e8e92926a8286b93b29e1c6919070db28448d171194344dc8e92544c2628891323a4948c9492fc256a093725e2647194d1a25c44bd1112f46420d7722e48c5051d26a4a5056f42848b8bf2da17e8685f861a6e888558a11ae4693521644c53c9190b1b68c86d92f1861ec4c8d10a0a0e9d89b9ae33cbb92310b4748b92926a38d0567c49)
(k 7 20 0x8d4444ecb085989b106a0886a9a1ae388bf11a2826882cd0d444948aca6a8284693514157c928e92ac2fd3110d11a23e30c859072ee1a29d9491c635d0527a4a4929315541722ad052924f49293109b4348b82e50550c35c6f26a36c62942282494859172224bc6d8c31563a52309314a4441f42f93724a2749ea824d4839232522ee858db4642aa2ac8c97e28e4791f2864a513)))))))))
(br 153
(br 195
(br 72
(k 7 25 0x2623244792f23e6ccc48b718a28442d232be18a434bf2862be9a89191d45c42d4111d18629c598b921635c89a322322768691d25638d050e937453cdb13c5182ac534cb1312ccac8a51d220a5c89b20e42c504828c94ec3a4cf062a224348c8a744c324e31192166b86b9312762ad230c5374731b60c80d)
(br 57
(k 8 24 0x2fc8e8d708d4dc928b913619e8995520e1564950b2520b74450d2864d414a6191721644c6da3228230c8e8a4a3242c9a9432b238d051311d26e8af88e846a628c8a517227c48c718d7284859551115b4434ab2b24bc30c8699e222a793b0ab44c4744c4a689aafa8892b131464a494120e2e44d9552fc4ec8891d25256471a0a23a3a48290d3746d8321ae5649791f0ab32c444c311d4144153b086a623146b89b2322b4bf10d20a2ccb910517e838e315f26e42c6a91944c11a619051d22ad230e31d26e88290d1ba48c629352322cc9294229e6d89e0c544c85859a322944f8e324633c978dd20a23226e989862229d889a0e4a4c9)
(br 12
(k 8 27 0xb30bf444898cb1c636c195732162be558a094a17e4d84d8c348c2dc9190e17eaa8868cf16636c5894218653c8ea0a19620e5f8b30ca20c558c522642cb906f17e23c6792f16e648749ba15648cac8d72be11a20d1925e232aa841a9e4ec2c45c8e321636c55a0a44c4d4888cf1ae494415192fc3a4dd0bf13e33c978dd3246111d29e2ac23455a764c45c88f0b92625088ea3244c6b88292523241c678b32fc2cc5f92f19e27c5b895162648dd1b423250c5b8b118a9889895f17a3e8cf14226c8290b1661665c88c8c50e2284890bf5344148991141c4748c90613e528928e92ac4c443992186918e30e93746d8658c52324ac6e94335ca3)
(k 8 21 0x9795f0be47c4f91d19e53c57c8c9421b630c8e8e3222828828cb1429d86d8e326e9186193116635c5c95919e4948b97e14a648dd22c23a1868c8a517235c4d95524638c6d85b9561ae8585694d1d2524ac95520e48c858ab25238c8d1491494ecac929156172688e34144ec71992458dd09b887234828378ab2e49d89d90523a5f8688bf2623e83ba4623a21ca112323a43492929262464688a513123c9b0a51364645c90614a648979ba29a4448c8cb2866b946248306afa8e56c6385853553c565732321aa9e886849554569491822324a54320e17e928dd44c2dc6495f17e4dcb6888a4a50c9a8988d723a918af89ba2286826d1d11744c8689515a2845c8d71b68c8a68b92822529d90716633cac9231c6828718e93744f))))
(br 0
(br 51
(k 7 29 0x14d4c43a51d11d1d28b8b914244caa87199241c6444190b4942cc8e8a09862e4919252862b49e92b196222839492aa5f8c1885a3a1f45c96523e4ac899071964ec9298913250c9e929292554b092f22e2dc6a8db4345ac4fc68a2250c3792518a1a24754f23e23c53d2f11f3a44445b90d2fc9190711d2be85891843a226b8a995a2525c8db46421a8e8a0a3253ca48d12225646d8e34141c635caaa9a47c6296128242ca18e920a434dd)
(br 39
(k 8 21 0x11d45c30cbf1ae5f4a78b919144c5088884da4a9b9550b11112fcaaa1a19e48d0728626e4948692342c474c907d27a3a44f4c51a22fc5b90d12328445cad1ae2e46da3227623e8e8c323238d050e921a38cdd16514a35c6191d17244c495372aa2da839430b088d4dd0b0bd29a5243e92b20e4dca090b2525548e9921374450d12525e41c5b51121a21a8588e9722b46da322aa524529412762345e95911941c71a0a23a3a4dd6f44dc888beaca5349e90710b554644afa1a50c57d3511d1928b88890750444c8890d24a3a46890714142c5c8d715a8c85f907119474ac8e34142b4749ba36c91)
(br 21
(br 99
(k 7 24 0xd708d4748697d2b650cbb95920e1f45081f91d0ab1bc8f92f11e8c88887d0be41c30cd71a233c47906262aa86da9e23a82883883a0a9d850437a0a5c86790b44c474719922264148c9170fa3245c97e2626e838cc310b35c4c5ad1234a42f8559361563a48e90d2344348cada23c6888c94a1ae508acaaa156a78508fa1a282820eaca0a5c848d111074153b055a168987199224644c6291926a2cc8b8b91922c4bf11d375bd)
(br 69
(k 8 23 0x558a7a322dcc312a2645696d1372325288ca261869d86890e35c30c4c5191ae36cc51051432fc5587118a5c85f90555435c899432aa4ed0b12311d4c4948a51a22b4718e92344648990d1b65084786f13e4bc678951c6648858e937408130c5f10d33c4f88f09f38c6b9131b621a6e93617a232619231c636c50ccb12333c2622cc91a6e2ac9a96111e354bf11919e27c871192823446d972232aa8aa855a1a256ac91127641c71a0a2321aa898c521a36ca108c97e4bc7189f19e648988e9375bd)
(k 8 27 0x18a26c8b8bf24a4d4be8a11252228985faaa1132348ba1a50c32d0b0c332423a618b724641c598b91ae36d1912918647471919414196528b71a231432c828a730c5088ca2614a648678c916e598db1c62b2504988c51924ac6791322e49460d111665849a97e286444504c52326b84148883b2fc2dccf1ae0be4388296620a9587711e36c9b06447c7187d1d25249593d2524949a8a517241c32861a2e4745089ba2617eaa89485fa228694308d42c30cc90c313642c438a51562dc508e918a2cc30cb92da1566b8ad1b68c88c93b222564838e3415bd10d23a3a4dd)))
(br 48
(k 8 19 0x21635c47519186504314748d71864344d8cf2ac4c55503f11e47caa8a144c2854f27617a5f88e8e33242448ea0a0de2fc6d8832e4414dd07498635c8e874a1626286888a261422623e8ad21a35d190bf11d4646da9e2322fc85aaa22220e9190b4ec30c29d3b23a48c6d8e32168289591923a234c90e937445c918a126e234839131252fc3148ca1a28220e91a762325045f9722322fd550d70a23a45b8d12aa2928ca162764749190b1b638d0508f25638cc90e937419091986464558b312338c6d8979ae1961aa988d728448ccf22617a434829252fc38c8e9921314345693d1924948e8e94ec3a4dd67c8b)
(k 8 30 0xa123225e5586b87e23a4388f19e1bc528858ab28246885a7653c47505037a0a5c8509191865cca1961292564988ad29a434aa96d11d20e20c86a6e1423e885a7653c3449da0a0de36c41972de855a261c6648598cb2265f8568319192fc5c88ea0a16e3788708f0de5288e9312845054311917e30c464392ac30c71a6a24a48ca694322e38d5910516e4a45590d4ec2fcd708f44c4746650522619e869432469b8509193144148691922635d5511323235c68a160e22228c8b129a5045e8cf2562dcc911111d48c9a8c92aa23a828e9282469160b722c749ba131534288a50fa2b4a492b2523a45c86527a474839252fa2842fd172aa17e4450d13714233cb09492524944449b44ca193511342c38cc90224c333a5f8a5166314314ab19221c568a117235c6da3224629e6191d2b236c5585ca56464598e3414434978e9374a3)))))
(br 39
(br 110
(k 3 4 0x23a3a47190d)
(br 72
(k 7 21 0x11112530c4453129a36c6a95525e54c719292762328685fab22b253c8ca0a1d22fc829110c944cd090d16238d1d11935c41c719351b642c5fa4623a4c48c8d75044144151920e3145e92508e1bc30cbf1b65c8568829664c45c91310e53d37)
(k 8 27 0x11d0ab4444c49297e5544450d12341ca1855a1616631c958cb18a29cce93d1112268b96d20e4344746ba162225b8ad10b2e4a78a11b68c8aa8c325e4a485888a463a4718de23a4344ed29232276889231c68289885ca0a48c8c86b4dc23a8c88e93135c7186f20e28436cb91614344757d11d62c475731231d262ca39612fa2f45694332a5348394a1f44ac8393524aac835cc32ee4188caaa2b2b688ca6e24a44450a261194454f1354ec2626195926e4946b888a4641ca49552fc32c4a4c323a2aa8c8e3415bd15f0a11568e94d2b255435caf8ab48c2ac6f08d27c2853708d23c67855a9e4ec4344951911e35c9b9552fc42c8692909b4449a91928638d051911425548ca26398b6888a3a2645b9552b25248585b9c63544c5290d54ac5e88ba9a4bc4450720a4ecc9)))
(br 99
(k 8 27 0x2dc2dc61a3248c4748d14a5ccaa95915f28248cada6226a9d94f17221a4649d94f1aa41c88a0a15689826cd513e2f4bf05b8c31b68c9370d125e828829724ec2dc568a11c62ad2308323c4ec9f10733c4651305995648c8c97e4888b05e9ae26c618cf29e1f4ac86f17202d2e468a0a4ec2e49893b48c898629192865f86190523a20a5c898a0e35c718db0ab4ec898829192aa2e4bf0ab11a33ca68d142c42c718a11b62fc55a463989217e20e248e33242ac979433740ad156232244d710623c6789f14111a4dc6f2aa156ac88e8e321a50883a9e26a9d8b90b918636c71a0a2328985e9052fc670d516e4ac8393b32442cdd0342c4568bd1665348390d2165b4aa92f11935c61898a4623c678aca9e1f49d8b911d1864ec718d1414898c90b91365f8dd6f461)
(br 33
(k 7 22 0xcba6e222919551424ac659072161a2828858aca0a1c49e8c52e4445612922224dc4ed05256868859ba23a444a494318a42c8b8dd44c30ce90e920a948959133244fc9797d26a222b6843a3a284478889922226b85f20e16e858b905f44c5250515a8c88e91332225e6e9492aa4ac9492520a718db)
(br 57
(k 8 21 0x13711148cc89412aa50c2ad0b0d14142fd0713512a2b5190b7156234748cf2942ac5b8c31322f46890e23a4342acc310d42cb90cb20e48c9e9191d22cc6b92521a508c88a12aa465130a11c62cc5e8cf18a30cc91311d2504dd119059986504ab0be23e4189f11e33c16646491a222e4a497e11a8388c8bf5543a42dcbf0bf2346f0d521a5089490723a464aca0a0de4dc679552328988c888a262cc9192925e33c6189f3243a4869ba142374829c60c8db)
(br 51
(k 8 30 0x186434d714e1f45046f10e26c8f88f2aa27cac94f2764dc8388e90d284464b908c986898cf1c60b326e888ad0be50c838cf29248caa97e23a2e48c94326a344ac8e34141968c83151957c9295b29a5548394f2624dc828bd065a3a4c4b719e1563a52308ca9e5649892308e26c838d7286314b911f2469d89a92544c414e30b6a2249441d592924c4aa9232fd9f11d26e2225f8930bf48c7488ca0e23a828828b3284166829072e426a6a91944c42c2f8bf28241ccb1c64888997d11d32c719072764a48294d17a294c911d1d2414869ba12524641c4450d2fc508e922e142a0865a522626485b84750d30c30d171ae41c2ad0b12a11a18655a2616e304a50869564785289197e32cc915a10d2dca123e2e5190b917e4748c8d12b28287490d37450c9a9c60c8db)
(br 137
(k 4 12 0xcb1191eca49370a650c479072aa42c8f8dd)
(br 36
(k 8 24 0x11d11d1ae8c888a6e27c6786f0a548c9d85b95913635ca494d2aa50cbf11123250c9b88714229c958cb23a3a46b8cf10d41c41d591c64688c9922b22829d90716638d0510510b434838b31ae36cb90b71d26e85b93113e5fc8f92f11e33c5c8748e321a8e88b91d23248cbf11921a42cd70c33243a4dd6f44645b89f19e0ccac8afa3a22e5f85fa6e23a4386f27626e2fd231232622465f88f26c1aa839172844c46baaa1c6648869ba23e4748c8b31ba36c71a0acf8aa888a1a4f46e8e924a41ca486b8b317e50d1917d5854f)
(k 7 20 0x8e8dd0dd4345ad1110d414414870dd2aa46874a521728c82acc31d238c6311d1c63a4618b92943748c93135c4c46b8b91ba6888e92314227c479072aa38c5c88ca1a53c35c8c97e21a6e85fa4a16e374c908ca3a375050bf20a48c6e8ab25232485a76308db1351195041851d1112fc378a0aaa0c2504d70d720e30d591194dc30c98a4611d33c718db28455491a7616e3a4dd0889c6374c9086a764746e8e314f464185070c3444a193541419))))))))))
(br 0
(br 51
(k 8 32 0x26e444445052462826e8829a220a3e8a727a47c48d2511f45c3784452320c838598e928430d431111ba89874996226648988d72be222899231722465590d2562b5190dd22641c929c624a4dc958a711e3046a91f16650c569071965f889826d113a48385fa1a45c44cdd10d4a448cc90c94642cd0512b24c24d530b3196a188c8dd22634491a1613b2aa8989b29251ca698b25250ca0889972232919052d654c358b725e232598c51a226e6586891942c19265a2e27a749862764142fcc32463246e9190ab2322944687d0c326c5c88f13d354568aaa1a3751308d136136919072b64ac659ae19e414918dd17ea18648dd23241491a160c8558cb1113a45b96b2a6344978a0a2e41c5092b2524343a4dd2861928c86ba0a1054746e8d12468589d8ab22e17a919531324bc828b7123354b58e908d42c44c5f99261b7a20a374929c6158db)
(br 99
(br 48
(k 8 23 0x4ec7490d18648c628ad27a1b642d6d10535c47485a6e186aa91911920a36c71a9e24a4748c9421421423f91944c4ec8c90510535c48c9d8c3113464869551a21a28280e156a78418fa20a4dca10a513257c838a12462f4828e3475630d712544c8c90519124a4f43e92922e2c4a088ca4638c82a3a2824ac6ba9e0ab41489a762b244c8c86aa0a2b44194d0d22322845e8891d28e85090515636d4f050a0a44d3b0a11f5bd0ac234959414c41b6828c32e4414958cb1665f8a08bf324434dd)
(k 8 26 0x41491874a3a20a6b88397220a20a03aaa21a5088ea6e1b6415190e32324dc6d94353c4948890d232898829112fc2fc8ca6222635c8c91d1c642c6d885a760d130c5991d41426c418c528629c988529425c8828a123a2f45586d8b31d24388d0a1156474a510b1425c8828a135c7f11320a5fac60c32ccc91192462c45e92f0d22ac2c4d714a30c23c718d11668288c9231865349e925262284b90ab2fc30cc928c1ae91886a265dc30d1922e1bc568a711d284b98d106d9423e95511923a30c2894a23a4656d11d23235d4f1194c442c89a7623a648688d71925f84197220e1ae9592326a4648b94f1c636d0512310d30ca090b0d746448d5522e1bc688919421421a444c59956438508fa26e2228c941294444bf0bf2e44ec6b85c9864bc6a91d4142fcc96f42b131131434dd))
(br 21
(k 7 24 0x42c898d721a24cab25623a6492f23e41c6891727650c45d251415544749892529a50c8b9490c3504b58af92526ead9072565f8e306a8d726e2dcb2a225647491327a4d48e9291c6524958b92169185282fcab2524bc6588985fa868b8b90fa5ac8598620e5b8ad21a4ac50a321862868c8a49ae42c8e93b13750428c85ac210b2e4d513b44435d071c6828719051d26e8db)
(k 8 29 0x2225f90529250446907256246858859662265592910d32c494a11232827484dcab06aa265fa6216e4ac898ad20e32c85a3221641cc910538c6d85b89293623a508ab111314a193d26a1424388e9ae27a5288d1c62e432d0b20e26e86871a522462468e92b21636d190c321a2e4688bd2561a2858ab20e2cc6d8e34141472fc5c8d126a2951326e41c978b32522c45b941046a829d94325638d3108c986649462864bc748d13740384f1240685044ad051964dc5f9231ba1966b86ea8614a30d1910d11942c30d0514a1868f88e99e444918619ae41c30cb31233a46eac619e4452513721a3746191944c4c49190538c7f1b601c61))))
(br 39
(k 8 25 0x6623cc92461865f89896e196508bb90b17c2ac871192464744c936232a793b085a7648c68a822325c8889ae17e3248c88726253c6b9114dc42c4bcc322248d05143246494e30e337441c9b9231a23a48290d1ae37430c4f97317223c3188316641c359052d654c5597e18a4152b0ab1724ad191232dc23a5586199233c828b72463750b11920e48c9311920a4dc9197924aa188292338ddb13b1ae4dcad8c91ba48c628bf1054ac4ad191052cc2fc29ccb15a374ad9071d24aca496d0c34651312354c48cb71072324ac3251327648c748dd42c2326592324c374829372465e492a86226374649c6de8db)
(br 99
(k 8 22 0xd74148b885986464284a50a14c4718db09b14a30cab0a1232898dd14120a36c2e50b15f1444148711d2344ecc305c9868c821659a3a32d3706720e464509ae11930c6594312636c7194a2329889d90b2464ac989170d7294ab050a461068ca2615624cdd76c246338db1664ac8591326e41c868418ab1b68c85990b232444918b922e47c6a8e31b68286b90d1a24dca78c520e2848c8558b31d28e8829722829888ca2612b4148c9431b638c3a49da4622248cd711944c7f184264dd2442842e50526e24a918a722e232898889ae0de528468b90de29c898e930c98848d131965588290b22e2342851d2224a49793b1131729189511d46448cd70d12949884698610e35c61956de8a79ba518718dd3244945194f22e344bf)
(br 81
(k 8 28 0xc924a32c6e8c517a2b45c89196e17a5f88c91119e4dc8294353c444a711d1d23151703498a5646a92f22e57c8290b196113555192525b4a49411712e42e4b11923a4c31191424145b8cb216688829c6189246aa94927a594a68a12864348e92f088a468b96d16e4d432d410ab42c2ad2920e18a648619371362e45296d3065aca092925e54c2dd0b2464ac598d74644bc30c85a324a4ac91120e38d051412626e83226e48c888889564646487d1ba166828688dd42c44c315232163749907d24a5846888d1925f88894e14a4747490d19e8b8aa9252324dc4c4cb17219e3896b20a222919492a64a44154111942c42d4d16220a464859a21ae978e930c414e36f44ec8e89a92f414958e915f11a5551311719e5089b94132c415430a99868c89196e17e414b311920a838658c32464650b06797e4145591913e3145b90622e196619922626e8649c6218db)
(br 109
(k 1 0 0x0)
(br 113
(k 4 10 0x30c98864a26534a18d724a41c538dd)
(k 8 25 0x11130c5593118a48c6e8619ae50c2846ea2632c41cc90c30c32ac5c90515a2948392f28645c53a321134c4b693d2323245e8b915a4145b94923e2cca194d25623c838cb2fc19e9591f16641c2cd3729e22e9885b9ba12330cd72861423751314132c32c8399218644c9189314a344928d720a3045690725e29c8ba3207b30c678ab14e53c8b8b70d647c959431052cc479071965fbb622248c6594925242c828869563a42ac85a3223a41cc91ba488445231d224c9a94926220c8b95323e4f48382cd0521645c929911424c46ea1a50c1568b90721a658658c34dc2fc2852315a29c8b90b14a37513088a26648888648a511a8992517229c4152b15a41ca1a32338918e92861d285907142216868dd10b4144145f9a21923a5290cb17e42c4389f1bc32519091a165b86594e1924ec9190b2264bc43a2e232156919431664982dd3b13d48c928cb1d22468c853919166898c930c43)))))))))))
(br 204
(br 153
(br 115
(k 1 0 0x0)
(br 195
(br 72
(k 6 23 0x2347191f24a34444494a2618a649492c2644509072aa0b14dd0d11323a8b86291d50444442cd7262434508b923a8c85c8ad90d4ec67a0a10b4746290d3742e4db13c5180d)
(br 57
(k 8 28 0x2cc354bf17a29c589371321446b8829861bc468ad0b72ac4c43c87d1725546d98a2be45c588b720e50482a464d441c5592542c2e46b8d10e24388290d2842da9ba9e156414918e32942865f91721689888861a3a44c6b92311342c839051b68c89d91d252444c90e923a434dd092a2238ca493d0c54dc4950b2863a49591f22e4bc4788e97e41caa89a8db2849489b8c32164a49d95543422241d3753c26caa8c5216898b591113156c48d1b25626c8390b22636d1911120e47cac8e32864d48ca0a11944c828e3162524949111666488d92b1c654c748a0a166e87a1862ac4a51913623283886942294464b926a232aa8aca162aa9d8989771424d54113b23e464a0a0a2224dca090b2323a44486295f48c2c5051c68e8564bf2164c4aa9371c63451309ea2647471905162284c912b226262b68e92166e88c89b36c4f)
(br 39
(k 7 17 0x4c4af889a3a2229b9072163a4aa94925228442c509354942166287196e1d2af93548c23aaf9374345246d8869864a4598b910756471a0a22647430d3125e22e4990713648c6b86194e17a598afa16284828db4644c44a51b15a3a4dd)
(k 8 24 0x6288ea32252af8918ab4c4a18929422824646da7a1194454f11143430d3514d2164bc6d91719e4d46bada282465550014ec21a9d8719864748ca0a05f4648fa260e2131444a091a26c9a9252325f8828e93744ac8388ea324c4918cf156374b7052a32474948dd2b22227199217214a9d91d26220c30c8d09b2849b882a8617ea78d716d2ac45cc50c31c43a48398948c45d130b732446c749ba20e44c6b8dd2563a50b0ad16e44ce08bd112494919071312cc6b90b25e4146da3224a2328991d19e3a5351248b1051425b44ecbf2b224a5c8ab14a53c22e61a3227685898919252564748e32468e8438a53242fc9b8c919e3544d8ab1621929a8a120e42d130e937450c919192aa2846e9ae0c71568e88ea0a2dca78b319e44c7182e513156444bf0a13244145f9234ec48c9b9552324144490b1922626589194a33c558e930c50c6289b21a464aa92b35c2dc749ba23e53cdb0f4a3))))
(br 57
(br 60
(k 7 30 0x15f282a69732925949e9291c62ac74888a1a4dc1c646d1135c928a089b172495432aa4d46286b90d2564944754142c21691a0e0ab48c8712521a5082be5fa22a782b4e32824aca515510b4749293544c2945c90716617c9797f2864dc9492b11e33c7191d4144c4be96129e35c445352522e4858a7a2625e92885a92262ce9551134f48384690b434828db4642fc988e31d2434dd1052222c4c9)
(br 30
(k 7 29 0x9b858a621f45c90b15926a53498a3a4ac9494927a594718e9137494aa891a0e136494a114d14d4dc8595b2ca4eca495543410b5345f9314dcb094322e32c5292b20e4ecb996527a3a46d92f26a524aaada11111a9b92926a41d4f04d97e4d49292910e1bc6290b44c444c911d11148c5288317224644452a624bc5090710d35c51d131b68c8a48d111d2e46d8cf17e2cc4ec9498616d41d591c650c9a9194142dc629052861568690b15a3a4dd)
(k 8 26 0x284529230bf5f42854111717e41c8690b4644c4a6852a9e564838e31424ec474d72824689194117e565550bf19641c8c895ab238d051112328988991d22264871868a52504dd08d11d4dcb094926a4bc9591f28222291855a163a4949071421352fc6588ea2e35c418a120e4ac85a3214142d5510b1d26e88899212b564978dd41430c658c92469d88c8dd14235d13113142414a78dd38c43088a4626eaf8bea1a42c83883a824a41662825594f444958cb10623c448ada2e222528b920e28485a3220e4dc5f94155442c868afa761c68f9194145549b85fa328985851911944c97907276648a18e920a434dd13c2e4db)))
(br 72
(br 81
(k 1 0 0x0)
(br 110
(k 4 8 0x1411821368292f2c23a48590d)
(br 0
(br 51
(k 8 23 0x20a4746b8c324a2e2868e914222e9897d2c223a4d4b688ea623442f8db20a8c88ca522328988c905324414e30889362c45387719232c2f86b0964ac3190b10e1bc8fa6e17e3244d90d20a42c8f12921a1928893b1c6a786191d2164c46b8688a117e9188ea6a0e25c8e695520e6454f13744c474918cb2dc4dcc51111c6648558c914a1bc4a87d14e43456885942344828db4644f14f2261c44d8a119250c444bf1554d42848ea0a27630c6896e08d2fcc50ab16e42c648db20a8c8508831563545997230855871a4611a978a10c32169b88f13e166828cf11d32436c918d74ec57c2b51944c2cc32c8315624c2849b11aa788888ea3248c2f95911233c9888f1a22b4838cb2fc0d11d27641c529292622ac689192fa35d41)
(k 7 21 0x48c5591929e1746b8ad21a2f448c858ab26a53c8d20a1569d91311316632cbf11d1c66485f8a12e417e4685fa1a34448d1720e294be8d70d142caa84ecc323a828829371ae50841d052e44dc5290753c57c859112aa285131111c66485990b0a5444c88b914f56c838d724614a445311a2216509051b68c89e232474948a51b630c4148e8c32524c48c89e232be82c44f35c4748c992a080d))
(k 8 27 0x5542945b88388326c2f8470e21946da3225e27c6796b1265246dae617a2dc5129a21c465372861bc3188e98a42c464558749862226b91a14a508889492aa4a48392329a38cc90a3a3a17ea78d714252430c8ea4620e3782ad191b6598bea9a20eac8831195544650b10d142465370589172fd130bf14d44471992218888432264a48588e9922846da76222324929291ae2842dc5e85b94a4bc8587b0be12632cc910b2342cd851422624d4bf0b347c44498ab641c6da322223788eab217e4d53b13b1254448b8db1c6918888c922638c86a6e278838868b11a2a49112524642fd1d1c68288c91f25e2848289da0e4a4688db11f30c4753119e35d41))))
(br 222
(br 30
(br 81
(k 7 21 0x26c528b924623a8f8918cf1f44156d0e34c4504a113114a8c88ea9e196898529922763448c8b71425848691725653c33d131aa4c46589f1922acbf13723218a9195521a1a24492f2160e267929162222a088ca0a20a5382f9052e42e4a51373a4c311126e2fc95895a1a284659132326b8509412623a4dd)
(br 39
(k 7 22 0xc51112fc6d8e323e42c74907111324a495525228442d25074a3635cc4892a1641c6da4623a57c9486aa6286829c9b1a2294a186897230c9a8e341432c8385f2361b43d88d166186418d70c32fc31468a462829588915356c4453111729c509051b68c89791b15a3a4dd)
(br 99
(k 8 31 0x97855a462e44d8988be2624f8a10d723c2328eafe23ac591f19e1869d898ada0c347486852a7641c71a0a26a4748390d53c1868ca261c6648388d5142314598b111135c6497e31e434dd12515f48cb2935286584a493d16b194bf82f1195041f8a11721424798b12323a8f95511913eb68cf11f4ec4652f04da7630c2e51d2322ad05111156a788ca261c66485588991d354588c91ae5f88e9ba1588295f10b4dca18c506ba5e8c86297226c4ec26d192462f88cafe2841ae8c91e18648d3113123a4f86a8cb1b638d1f09aa3241d4f2261c6648a09053742ac44cd517a2e4659491623248c8b32fc67)
(k 8 39 0xab21623c4085d23647c3ea4a2628694927a41caa8b71622e45e8d51b6654979172761c635c98a4627abb8a98bf53c5288ba2659444535053a6e949410e33244449488d15a4348f86b97a2229892f29e2dc6da3221a4a44093725621c5c9191b638cbf8cf25e23c5fa0a2325c4c8959111182354bf0a548c1e44693e2b2be8889322b28286299226248cb105ca0aa0a3a26226c26d052c2434749ba0a529e658b31a2554b695927627c6788e9921f45088ca2648c988829110c64ac5991d2321ec5b8a70d21bc8987d1a22c4648cf2fc4c4e31b610d444474a690d4c49e888a6a1969493b1aa42c8b8c925e5546792320a262a08e30a73a4c30c306f2ac444bf246524434cf0a15048f88ca5e6b88e8ab20a38c568e937467))))
(br 60
(br 39
(k 6 14 0x18645c83898a8226a8c90d13b16e2950526e1728586199211129ab89591c6324589052828e88c85ea224748688ea4a222688d544c58488844ada33c838b118a2b4a18a11c632cd71131d2414dd)
(br 33
(k 6 18 0x2ac2ad3717e41cb68c9088a6e898a18929566b855a9e22219e9ba1a2ca4d4a08a09ae524839172625549e8528cb106344a7a264346da3216e30d0511f25248c6a8c929e9d89d92511944c568d72625088e8e92da414dd)
(br 51
(k 8 25 0x464445232165dc6788897e6e43e8a52aa564465071312845c8b6a2e41448c6ba7620a4648ea8216e2fd4f10b0c3465131493245fc6194f23e4bc4f8cf1111665f888a462322ac89aee21a9d88ca8232447d050ab25e26c5f89f13248c718a6a0a3242fd4114135474a3a038038e31d26e8039b615644c468899372fc5085fa1a45c5c8a51d22264445b54f21a2dc98a322be9d898a8232447d051891722dc9a92320a46444d6519217ea08a09aa232628e947438c749ba36c2b)
(br 21
(k 7 21 0x888d712526e61891a2e2325290b1294ec464a11720d72fd0d162262a08c90c341418a8c8b324a38c978c920a35474a3a0f642cdd14f36c4644bcd717e45c868b11172e4838a11aa26e858929115644c52310d4ec4654119218682874898a3248c888a51623248294147438c749ba36c8b)
(k 8 26 0xad4646b8a120a2acac8508ab20a36c5693e1aebf88fa6e23a4148f11d33c4446d8cf53c53d130d52fc3145f9110b72f42cd430fa2b41f498925464464749234d444c558bf216aa8a10e91c62cc6b8d119e9e88e91943433c444a52622c44c9410d24686191d4148b0c53243a4dd0ab0c34145c8388822229887d1591114c48e97e23a528bb931284156889ae11147492935252898444bf53c4c44451324641c8690b16635c828db464648989ba5189e8888e34744688ea6a1f4464a115a222a69551195b44454f21a4ec465130d52fc47c8ea0a2221565e8979864346d8d519e3445886192627ca786a92a2264c88c91d23426cad0ad23232c859ae24a4348c94212324a5fa7614e17a5586f19e2c44188f12a1f42f49f11926c688599321625688e8ab23435c5687d284010468de2329792314227c6794a1964346788f09b47c8e9194148b08918a648458e937461)))))
(br 0
(br 39
(k 7 21 0x918a693d2da9b9292923a4444859130fa929551424ec8385594316e988b909b1861f45c961292284645252aa5f8528bf45c42c8ea820c322635cbf2aa8685292319647462847a2e4c4569070c32e4474619ae28444d0b1114346da3219623a8f85cab241c719194144a49890521a3a4dd)
(br 51
(k 8 20 0xa1186222564bf1722aa2685f99215623a8295521c414a526209b2fcd70ab2b423a9e834a1a414b68ad10236d191050c314a254749562fc538b11744648293b1924a4bd1592620ca8e86f26a42c6488d276a08889191c64148b9072763a46d88399e9184bd1d15f4147190b1d26e8888b318633c378c918a3746d8fa0c914d48cb2a2226e89888a163a418a55a4a55448d0708fa9a494959491962e49a9072fc494a1131137534929892526149e87d172554b0a1a0d744430cbf20e4bc5550d15a2844750b0c947c478b697a36d190bf20e36cb89352224a4558e31a223a868c32328285591b21638c749ba158558d71912fc208be94a1f4aa852992284474558bf44c2fcb911d504474314c31b63251910d37413e558bf1232c45c929282374568a11aa988a49112b2474858db1c64d48ca0a20a2ac509551c63246792317e1c66e90b2dc61)
(br 48
(k 7 21 0x13718635c2951929e23caa86b9421f48986a97e23a38cc91111929d88c91d50420cb91232323449887d0ad20c2f891a3e55435ca119e2229d88fa261425c88f1112fc464838bf3242b11d37421a41d3b17233c6e88f4142849193128225e35d191311f456935123534aa846ada156a7891a762168989a941232194509551aa5f888888a328689a889a324745892932446c749ba0db1864a48591d4ec5c8dd4148b)
(br 21
(k 8 32 0xc325e62c5acd713715a3449f1312328f855ada1f42aca52aa284478b911d1728285599e14a41c918509ae9d84988c906a7855a261866489d93111e18c6897722e4ac6591326a2cc588c91ae5f8869ba29a47caf9852fa33c6a9171962e4a48651924a471864a3a5949e92b0c926a8990b24a216aa8929423a4445070d50bf4450d0889664bc23ca50be2246495b24641c50889a1636d1911d14a41c2dcb926a30c7191941446c748d13748b091936474328ab10e30ca190b1421626b892a26143444858c94dc35c5f91d26a33c839492525046491a1374450d0b697e324528b90c92f48588591e4bc508d71b68c8ca87d16b5b45c92b1075647191941444c978e9374a3)
(k 8 41 0x5b8ab2322323788391a21c47c459ae1d2528919194bc22c5f08b23c344cf08b1f4294a11250c74746b9721722c45089e91e1969da0a2222845588d53c17a458c31aa47d1311d166504838b11c66485e898986564558cf10541c26ccb25646422d130c318a26c678b116e8e94f0c717a6b86392349430ca09311ae2845694927a554b32fc2da828e923a6e85f9411c64ac8f8410d221c3788311e2947496112a6d43e8ad2924a44758532a674be8b916d45cb286527a26e89846a0e4d44950b129554648a11112aa8689891d0c92948388ea462cc8592f14235c6da3221a1422fd3b172828988a1374a3)))))
(k 8 25 0x234444bf28242cb694f2260a29b8888953248386b9420a157c678db1aa5549790b2524750d05ba3a204b293517a1668984c4bf4449488ba5e2228392312f42c42ca111f23a4bcc91b68c85f8b71b642c598b911d27630d5915638c8ca0a0ab5049896d21a42cdd13d262464a096526a29444442d192565051d0a514d4758b10b55448c55a76232b682acada7642ca19071724a4959191c623c1bcafa3a5fc978cf17e82865c68a22a786186197e35c509430bf4c4568619729b861844a3a6485f51d1d2434859ba2164644448b9552fc6888327617e6ea26218559171112fc295372aa41c41d0b25222264888a861b64d4a09422be4dd0d089ada1115b571171474a0830d1d17298820cc317e688649422224c45090b2dc6da3223e41c8687d1c64445b92926e4aca190b23a2865b4b9232828509311a25047490d3744f))))
(br 225
(k 8 26 0x11319e4ac868a0a6e564688cb2fa4bc8390b2924a4509551c63a4928629072be594aa9291c64f49a91748c4d48592b21a38d0507196e33c6b9412166e84748f25e53c8383f12f48c9b8618b347c41847a0a32417d1311d1ae44c478b920a5fa3236c35c5f8d125623a899251c624a839551423a44449ba1a23e2e44ec5fab238d0515f18f46c5690b1d26e82dd0d16d2e250452a3a4ac658b913145c8385595f42c42ca11922be2be6194720e899054644ecdb13c49448d372aa2e4a0855a2e41c8589a942186868af93b26a2348585fa3a30c86a0a17ea78aa91d44c2dc718a112a524949922463a47188ea166e89891d1535b4a085f292554ce92b19626e8588591e23a6493d17d45c5c842cab0a530d130bd41c828db46467)
(br 60
(br 81
(k 8 23 0x46898a3217c978cf2aa1c6ac86f0ab4ec11d1311123245c6590721a2224d9492aa354bf1111f42dc5f8d51b6a786b89b232418678d7284475050b10d14144091d1aa5c8c914f2262cc6b8e31122b4888e90d74c45889f1925284092b1426e89286ba462e4869171d218635c98a32262a08c90b721a8289890b0f66e85e5412b2494a68c51c63547484d9ba8e8919b61586191d15f48c235370ab4c44145f10526c4746197e20a5082ad1135c26caaa2653c47498892a2641c8590d16635c828db464648b09ba2484d85fa6e21c5284b2521ac4748990d46430c8d0d54acaa861a16216919050c314a44d3b0c5324414e30e317e6e8438c32ac48c628ab2322c4619ae36c43)
(br 99
(k 8 23 0xd74648289b0d127cac89d93128426c831170bc27cab143282524ad95513e5649da5e186678828db19e4784189f11f48c27d8f2fe474198ab0de23a20e8c9054bc30d370c31ae18a55843a0a1a416e828fa1865c97f14226c14e618db1d22cc5f0c34dc3d1050de4dc8f13b33c0708c8be0be03803942262ac88c8a71364680395626235c8e8e31bc4649891e14101c3d8ad1c636c9f11d33c47c2e4074ec172038c323a33c8ca0a3085c91926e4bc464d723e2321426bada26e478cf1354ec2e48e9194144f0bd2322dc6d8cf53c2ad130e33243248897e22642cdd)
(k 8 22 0x1254dc9893d2525547485fa1a26ea78b910b226444868b72628c89190b2524d54114d1314448d0ab4ec6484791f41429a888b12ca4ac978d521a53c679292b244c748e311941464a3a16e3a4858e337453cdb1290b74c49292320e3249e9551423a42fc98a1a2468b888a822da41c8ea0a1363a4858e33742a68e94f061a228999d2aa35c838afa1617286905464464db13c26c4dd0b1862fc4453522e26e44c3ea522945c8859650c344ca7a3226aa08c910d414414749ba2ca4a457d3d28259cb896d14f11135c718cf1d227d5314f17144c6e8b1282aca3a36c67)))
(br 30
(br 81
(k 6 18 0x6491126e38c8384451d2fca49291d2344aa8a110b4945649294d2ca5549e93512541c6d90b48c4dc9489ba6286861888a62166438a517220c508b71ae36d190a51861a2ac90725e50c8889b4141c4a0961226284dd)
(br 39
(k 7 22 0x6b93110b4449a88d25e23a648a11c641cb2949252344aa8e910b4942dc5f93b18638c6ba4617e2345853143429454c649662e4568a71232dc858a11b68c88394123a2c4b69490d126ca193523244505055a824bc868e30e220a688a12c24c4568409263a4dd)
(br 99
(k 8 23 0x4692316e4745583d8ab27c35c8f0a5284464ac97233c2ad3b1072764348ca0a1568986ba9e1866488e8b92264ec6288d1a22c4444d72fc26c868a6a3a6e8988d709f4dc4d871a461aac79590a74bc3e88c94a11a4786b9421b623cb919e23e9d85c91d1c62349a91941436d4f11944c44c719921aa44c5c8b11922cc6b97e23642cdd0ac25e5593110663c8397f2b222e8f85393e2845c88fa76142478cf11f10d4748ca0a222a79130ab3242ac4d9053742ac44cd517a4ec5c8b11922cc659192fc67)
(k 8 23 0x23c414afa3a20a97883a7623a3285ca3e23e41853a622825087d11f2624d84388f5fc414918a133c1bc5392f15a2851913715f48c5091935c36c55a9e232314ac9922221868ca2622e2624951126a222919072925548297e1ae2dc948e30e26e84650b22e4c4958d5226194444ab12f3a48f9251421862dd0d12527c53ce31b633c32c618e319e534a49921a216e5c8c323226d0505ba3256432a88a622229295517224a91891a0e32c4d5492fc42c35c9b21a3a4b08e337467))))
(br 51
(k 7 26 0x8b8c913538c858d11d20c52ad2509b1aea784c55f44caa891a0e1922dc6594319e3543888912a584918d115a4f49a9252922e4aa9072fc4dca1111216624be9492525842fd91434294444c311353c5686197223c474bd14f35c8388ba46282858a791d4bc294649421963251f1b68c85b88d2165349a92922230c8f865a3a434719194145ec9790b143414569611c63a4dd)
(br 39
(k 7 22 0x24630c6b91328222264892ada2225f8b910b0bf57d0d0bd11330c5c89316e4c4868db4644f49d93523242c2aca541435c66ce31622dc6a92f2b2224659251d22e452888abe45c82882a1a19653ccb8b9464504af9194a453c5997144d1d07196e31e8d90b15a3a4dd)
(k 8 26 0x6b8b1156246979190871bc2aca511d5b448d5911f4dc48c5f1421425c85091e33c48c8395525e9d850a9e0c28988e8e33241368891726a2cc5897e23a30c30d3b21a38c9a91941442c4a4568a796e4d9ba0d723a0bcab0d75fc6885f0fa26c4185590d1b638c8387d14a63c9f11947caa8869421425c88f11d13e8285599e0c347c42cd714e9d88c8db53c2851311d1c6648838d520a44c4dc7d1922cc9a8b92fc53450d1b2166e85626211aa693d24a5f46451312341ca1892a164d44a5550c5324494a10bf22286830d312461d2528890be2cc978a11ae36d1910d29a25e4d485a7682853cc509b48c494bf0c65b49a9550bf284a18a0a161c6648508c31ae4745f8c923422e98a1a0c34c43a4a510b48c5985c8be4bc508d71b68c823c2dd3b2e4618e3232828562e2284b08e328644c538e9374a3)))))))))))
(br 195
(br 48
(k 8 26 0x5251d2529194d1a22b4b099124a35ca087d1421b69e9651115b4156928e926a2348faaa1865f842d3743430c9e8b723a43450a3219630c6792326a4a45b91115636c57ce325e82830d351aa5245b91d25e4a4c90b7374738162828329861ec9286f10617265882a3a186598e315928248cb58a52525586291944c414414c3232494bf0e937430c718a11ba648558e316e5049b96d0e3374748b6a4a24a5089b94150c2cd3516d22e4c4958ad27a44c8ea3223e2946e9922325f89b865a0a4646ea1aab89d89da826d8e71fd63)
(br 6
(k 8 26 0x26c61861a3244ca68bf1911625051d1ae23a2b25c8bd14a26446a0a232294508ab324414dd0bf0c34142fc82a8617e2acb70e92349a91110d42c8c89291944c38c8c90e1594f4959252621bc419ae186648749ba3689286d21636c558e91ba4a5231fc2764148e93711932c8f92b2262cc558559d2216929291421362ad0d1c60c3464528a121664838cab3747f07f36c2642dd190d717282897a9e4945388590522e6188b90b13230c5b95616644c9d97e1964145f8b72462346192914e3788e8a532442cdd1b65182848b88e9922fc688dd1114dc4ad4f10d31453885a821374145fa862462845ca4a3f8658e920a9a8638b719244c5f9174641fcdb1b5571ceb188b)
(br 171
(br 72
(k 1 0 0x0)
(br 69
(k 7 20 0x5f88fa0a57c8592925e1c65585fa3a156a785fa261562848898a17e3884d898abe33c7194348c42cc91ba25632c6d8c32dc474929612da4bcad91120a4c48688ea164f5190db1863a485a6a2322f49b8b1142354858cf09b17235d0513b5044145f94d19e42c9792916eaf8899922166e874a461ae226889232aa4a4828cf1d26188994320a718919b6278e7)
(br 39
(k 1 0 0x0)
(br 54
(k 6 20 0x4d442d2523a314539171132fc618b31d220a2ad110e94a43550d1c6186648419ba16e2765f8c320a20a958aca1620e30d410cf2224bc6a8b71d2918e30c33243a4dd0f4504919b639c7f)
(k 8 27 0x97a324749192b226444598a09564a4474e910b4943a42acc515a2848d0d5434718618a51c6648719ba1234649793d26e41c464cb23e4ac898b31561567485ea4a21650874a5220a4650d1c62324ec958b114242cc90719566e87a0b32e4db1fc73879119256232858a1111414868829961d2558c916611d4acbf11153c4ac50cc319e2ccd71c611d4c4b293d24a32450d0b1424351313526e2328e881162344c894928249442c898d748c56855a9a2168393d0c326eaa88c97e1ae5088ca1a16223e6192326a4a4888ab1c682848cc33256309937426ca79b614a2e421a5cab24a459961262444618e911f21c26c8596d0fa2ccada32222a782ad4121a5849889da226b8e313124a5549b88ca7a23a6490d44c2ac48c46a222847193d2265545f90d10b2263a4538b31ae32c508bf46422e618619622045e8ab1192dc5f9111c682871852986284c958c264dd05ea466d87a39ca3)))))
(k 8 29 0xb69231422329e93123a45c4651315a534868899072fc2644989e9a230c8684aa324a4889171b638c55a0a3f85888f1aa2f4568c52b241c418a113b2b253c749724c4464a71564946d8e317f2166b86b93121a234a793726c414cf08c9862564d97e14a41c718c51d28e8558bf2be465130559ae36c61a463988e8c329a2c4718951426485593516e57c498bf1aa41ca090b1b645c41c85a4628236c618e31ae20e859112524d48ca0a22630c8b9921722842e5190ab30c3791329a2fc534989112828e85f9ae2be35d2313b186444a09071b62645592b22e1628e9350a219646a0a18638c508ab3247f00e1e88e93d20a6e8e7))))
(br 115
(k 1 0 0x0)
(br 60
(br 110
(k 3 5 0x1631d242c718d1)
(br 171
(br 177
(br 99
(k 8 23 0x11f2320be688a112345c5392511950457c8310b5fc38c9f31e26ea78ab0919724c4618a71bc3446199e44c4648f105186136af95915b27c42cab0d728438c6592b4c450c8691726a9d835d2363c8989ba9e246256978a729e44c6f05b9564dc2f883a4620c658db1365fc30c718cb47c4bc82a76246c791311953c32c9794f226378c226e25e8291e2766780e07b48caf90b12b1bc6d8afa7663c55835d0527c50d4f02f9365086191d33c8988c91e2be0be85898a3e38c959371b62829d885b1e13e178918de1d255895852972434598e91c636d2f22619656cb58db282a788c91e23a6780e2485197e17e38cc9)
(k 7 22 0x9a885a224c49491d1d22cc719131072fc4d4a10bf43430c5f95b2262245288f20e32c444d71668c847488a4656c6a8e916623289861a4a4a48688691332c718678c32268585620a48c4ed1d123444898e90c3494414cb25228444d0d1c619e30d0b0cb19e38c5f8b71ae5587a112648919b620a42c8c8e91962468f94f22e23a4788ba8623a32d2b082a7a508749aa2cc7186199226e48d1312b20e5f86591322e38d291052565548ca1a36c43))
(br 81
(k 8 32 0x2fc2dd232321c66b85ba0a1328e8438de0de55843a2e1a25048b97d2c254c4084b0f6534978ab17a35c828b114e2244dcc51aa1a2858cb2523a4679862c2474448b12622cc6d8ab1422046a97223a44c6b8e91c62cc448ad0b31d2888b113e5285589297e44cc8892a862fa628928fa2b435c8fa9a17eb69550bf41c4bd0b27a1b650871a5216e868559231232fc5b90d21623c658d74642dc32d3b25642c6d91d1c68285622629a6884da4a4d46595521636c71871a523a42fd0714223a868918a1a264c49e86196e5b45992f2564345b50b11e32c6ba3208d2326b8db23a38d051242dc445230cb494858db1d2554508e31234a42dd0d0c32464bc9590b11e32c6ba3220e2866b91d1b638d0510c314c9)
(br 69
(k 6 19 0x11d26e1565f8d713744c4a85c936262aa87494a2ca2cc7d1175b41c53d07d2845052910b2b44dd0d0b914a4a48e92328245c4495b262216aa93d0a541c868569968c86190b2b233c9191d15636c71a0a19638cc9)
(br 33
(k 6 21 0x1d226a888bf20e32c948e3192166216554c327a23c658c924a2f471a261192dd0d0b9186828538b74ec4746199e36c1192f4ab15a2c48f88c9722843894f21a2fc418c520e1425985ea262224654326238cd7)
(br 21
(k 7 19 0x32c29d1323a264294cf1a24c4504658a71a226c4c9ae2824649190b45c42c65a4a23250c444bf2464bc858e913e33cc30c338c414db1052164749a93b2523a49885ba2214257d131132fc294c9098a3247494a461ae44c65a4a22671848d113162645990b2a64a45c8cb14a2dc6a8e912338c6798636c4f)
(br 48
(k 7 25 0x464979052462bec78831434dc3e8839722328f83794226c32c9b8be13ebf86199e44c4654f11923c354bf058a0a2948e92512f4dc4185f0e226c4149f1252844dcb91255548f800a622468988f088a465f855a9e24a2f48591d29a235410bf31429c4688f12a59c5096d09a1f48692515a8c8ce112314c9)
(k 8 23 0x889562346792b23a4f4aa92929e47c748e30d141c898c51252265f8a121a22642c5c95328648c498918f620c4a86193614abf88897e47c4792b15a285191232325e48b99516e256ac91d13627c8f8db1c68286299212548c978e9222624b68c517e10b17c3e94325632c8f88f17e8c88e96e1862ac5689b14a2fc8d11943430c9791f23a33d051111362845f8838a511d57c988ab2fe2fc8f88f27a8c8528c34d420c8e8ab2dc3a4918bf18a4688ca1a15630c6d8e34144911902f14e6b85f12326c8f88fa8623c4f85599e2322ac8890515a468898a19665f8658e92169a85593731448c858c32dc30ce31b63386288932407)))))))
(k 8 25 0x7711333c9189293135ca18598be29c11a6892b1c629cb709f20c26d4f0e23142dc2f94f1b68c84a53d1111f49294d21a234898d547c35c568d51c636c869421662c4568c510d35c17ab68b718a4344490712a8c8618fa22e9886788e1564189d8d715a5089591926245c748e32944351d0679ae315232260d74148c90b2465c8862f21bc4f9172aa29c9293111a23e8c94115648c2164c8572be474449351c6979131171b6a786193b16629cbf91f29e35c35ca111a4c451d1323a0de5586b93e1ae9187a26e57c8b92b2524c49288fa325048e8ab2460de2dc4f935216979131171b6a78c2186166558a133cc708ea0a434a78a722e36c8991e20e4348b8d52fc18a8e8e332563)))
(br 171
(br 177
(br 30
(k 8 28 0x8f90524626c558d51d26192b0ab32c6e895a1a1561aa828a11294ec8b92f16e3246ea161962fd131251ba414e30c50d74946584ca1a234a78ad1d211a68861a321f4464a109341c32c830ab32453861a2e2dc42cdd1172fc5986590b50c53c928a722e898468dd192718861231fcdb1231254dcc78a1a824143e85593625e328a10c325e5c86185f20c4dd7f0cb1868f9130a12e6a789b86da0a4786199e186648598ab2fc44c44d371232844ac858a14645c90d0378c342c718ab414354bf0e33246d8fe27a6e98e08d1568891327a4a4aa943135284648e31d22fc2fd0d0c31362fc898a11064ac6590d1ae8c83288c93d23a4348f94910e3546b972204648bd1192dc55891a221a25f8e34142acdd0b936ca3)
(br 109
(k 2 2 0x2e505)
(br 21
(k 6 18 0x1d2414839190a32324942fd171d241d230a350c26d8b2b620e9589596611f28c8c9962aa324658d51ae8984d9052221966aa1a186414e308995657cb9895a464bc64a162162dcdd)
(br 6
(k 6 17 0x2264644446b9863a4aa90714243420ccb0cf4ac4d4a0a162224688c94114a34491a5218632c4ad070c348c8889941444ce30cb2164ec958e314a284c91292823a4dd)
(k 8 26 0x66d192466188c9ae1128287d0d72848689287f26c1bd411310d230c3e8ca1231fc509720e94dc504cb2568e8af8e311748c831371231563a4658b30ab38c86891a0e3fafe0c348c958b31c68f88b855a6e48d1310b23c1d2559131c650caa8a112b2dca0a9e0cb4145590d1d26785b8cf0cf2ac45cc31665f88591120e38cac93d14244c529921861aa6586197235c948b31c63a43e8a719123226c3e9432aa9286a91d2e25f8588bf3444d4a111943430c8592326a4ec48d2922238d0528c42c4a4ab3744ac9197f28647c4149194225e5c84bd054ec48d8f0d710e2ac9d87d1723444d8ca44c2ac1568892f4dc2949e8ad464689072aa24a5090d10b0c32ac7185111a828fe0fe44c719432822322fa9e2260fe8591e24a48c558c333c2e4658d517a33c42cd713b30c898de26232c618ad2262826a97e1962cc959131c64f4508b13244a4a08e937461)))))
(br 72
(br 225
(k 8 30 0x13b14a35c6588929a56c6792b20e24c869430992cc4ecc911944c434dd0bd4946713138c4ecdb04ca5e5cc26d372fe59c4f90729e2dc8f95b25623c6794315923a434839372cc89862855996648dd1c61d244432cab1c643430c718d741444471919324504dd11944c7f0a12466d8c228d7b09e23a4c46891f1194442ad2520e2b4628559d243430c5592b21a41c6a9960ab5048696638c30c235191ae2cc6590d1c69b86283e99638cc90c91c6898719ba2466d88620e414558db21a38c8981a51325629c3e8d12a62944790723e1ec4994328210c5b9051ae495191ba4184452318646444d4911365c26e6190d12544ca795f23a9d95511122e9886192623ca18869662324d4cb105344bf)
(k 8 28 0x10742c35c8390b13627c7f0e22cc9297915f50456d8f0618fe4bc598e328661537119246418598cb17c4a49892321a22e48d1d07f1c6af84385e18e2f92b316bf88c91e1c632d1f11d1d267850a261561068c8e353c30c5989195632cbf065a3a38cc90e9374464658e91ae41c598558d742c2b4628e9234494a10b321686888852a3220cd695523e23c948d11d228432d250cb4346106ba46414748b919e47c83855966216868c510d2dc15a8c99620a50888868a465f81a08346450a2616225482911324434dd1c6338919b628d7b))
(br 30
(br 81
(k 7 20 0x26a8896529a68c9e95512342c83855a8229c29a889a218aa78509131568b90d08d2b64ac8686f0fa2e4328b319644c858834644444452323a44c6a94920e4343547d0c335c509552fc464438a12526486193b156434858cb141474505711b638d0513d11353cdd)
(br 189
(k 8 24 0x4144dd1d0a7464469311aa2326490716650c8f88ca263a4414dd1422dc2b46e97d38c262889352fc4bc9b9112164646ea1a0c317e5594f25e3448f90d20e44ca18832322825e8e34946d824d2b20e2fc8f94311d26c599111ba48c748988d746429c6b8b344c1ae85a4a12544c4655f25e27c464c910b414748cf30c44c619c636c670ab0e330c5550b2822845c9131921aa5f90d0c31928c832d0b18636c7195b19e828899ba10b2ac2acc314241c8b913107324494bf21a1862f464a3214a2ac6191f1b638cad8cf41444cdd0ac4946885f0fa53c4d8c311d5045090d0a517a8c8b912344c4648f14f5fc30ccf17e1961a28591118636c71a0a17e38cc910b3746731c1a26192b1ae246718e90bf44c6590b20e5045086191111a2fc5ea3226e4650d0d7156444618e34142b26199225e3a4dd10536c7f)
(k 8 26 0x494ab22e50c9a93d2c21944953117e57ca095525238c748c914219e8685e8c317e325191070cb42c5f95b23e5b4958ab26a38d05143374284445191132ac5f8bd24a24a8584391a3243a4dd14e25642d050cb10e23c5c89f17e2dc6b8de15614a29c5b8ad32c67a2e1ae2e43446f25627c6e92324c4445592f05f45c6a8cf21618a6486ba0a24a4f8e930c4ace319c24abe93d23a194a08c91414d438d292aa1568585591a172588889173a46884d94222686832cc317a325191590c342c9192b15644471a0a10b4bc749ba3f8829b62162842e45f95653c3e91308e9ae5995f0ab32c8c8c90994141ba85885a4a4648894f504414a70b90cf17e8e91310e3751706ea165b8859111ae4148f96117e3546485ca2654cc30c3196226959c636c43)))
(br 0
(br 21
(k 8 27 0x11d0a5444d191330a45cb09292ca50c9a96d1795549e92521a11d45c47d7910e35c8592517a205191111422b45e96d21647430c6b8d125238cad96d14e2b48d16636c8693e18f4448e95f504478a18a11c65ac678db2762354f0d74bc24a8c90b2461945c8d50c3204465611195045049f11e2dc44ccb088a269484d99e2c45088e91a26e8689b9c655830d111712da4acafa7647432d0d16d4644785892544c5095526a5f84651322238cc90b92325045053b23a2c4465291194442e4db1c6828978e32863a4dd)
(br 39
(k 6 19 0x4c49a8598ab2b654c95a321192fd4313641c18c91a8215a2fd5511d2dc2fc8ca1a22630c6ba161861865f8c92824686b8b89964ac618e34144c48c8ad24a4d4a10e93744ecdb)
(br 48
(k 8 23 0x14a35c4f9410954143e8829362462f95514220a5c82ad2f46427d7f11e23a8f91329e20a354bf0e317e648899ba2264444150d2163744f56511158430d490dd504748408d722250498a321d29a8498659562643754116e1628f86b9071963787493e8e885a4a36c67055919474b08ad29a6449e87d2aa186748a1119434554dd13729c4454114123a35c6191f25237471a0a2169289b883a0a374929a236c7f1311721444c8950ca2c448d41123234234bd3222843e89e95a2224956d123534465551231aa5f89ba1a2324745893b156354949111b638d0511923a4bc9493d28238cc90e93748b)
(br 36
(k 8 25 0x4144d87495633c598ad14e1568c87d11e2225f86f14214220cb910711a284a50bf53c2fc91a261422ac5f844cc348c53c55afa2fa285590ab23243891850afa9d8389114742646191d4141968e94f2b236d410c32342226190b20a32c719ae3f88991d3242223454d20e584a18a1a4a5944957d17d44c4dd6d08b91a3293d2aa0fa9493508d42c314c91252844750d08598648c528389723a4598ad21a17e4d8a70b91f4444d71a22851910719642c8c91125636c71a0a5181ae379562843e97f0a117c41c688db1c65fc5ba4626c1449f13b33c48c464ab5042ac8c91e2262851f0d10ca36c508ab1c68285b8bd19e27c588ab10523a33c6a98635c5042891944444cb32fc26c508e921a2fc6b886a0a53ca091a23a44471992458748711a2284dd)
(k 7 21 0x286828bf9562cc618e315f44c30c8fa6e1ae4349593123e29c749350e22dc68a5e19630c558cf28238c8d14123c38c918e927c4654f0b315638cc909922e344dd1232262cc958cb26a5f86590515635c5e92f12f42c4789f19e48c35c4d89f2fc4dc2fd13246224af8b919e45c658d51d242c8298611144cc913538c3a4dd22c2e4db)))))
(br 33
(k 7 24 0x558bf0959ae32d0b20e20c42d5f1a22948996132223cb982b4cf2229b8e92aa2467189ba5223a444c913743429ea09492c22b45096d1ae44c419312aa4f48388e94132442d0d4642325c8689ae30cca94126a4ec475291234446d8e341448c898e31d2434dd)
(br 51
(k 6 18 0x558bd16e2c46a86f12b21682859a821ae4689f0d133c4ecc910b374375230349564d45997e10b2268c8bf2a648c8298626a718db)
(k 8 23 0x1052fe23a8c89db1e47c9796d2aa256a78528c3142468838cb1662b49288335c898618bd26238c538b34dc30c4ad1316632cbf0bf052956888830bf4dc29c56883a622c48d1192844dd0d0c322236d41123186828948811594c448d4120a172588994744144188d15a5b4978ab2320fa888c5142434d728c2525190b1c64f45091314a64853d311a2504dd09e248838e324a4acbf8a11561869888f19e47cc58989192225051d2da256a791310522253c898a7a3a2ac2628b90530c44cb32fc444a192b10542c719ae13b2f46b8cf24a20c538b311953c659311c644c4448992b2fc86a6e11d3145f8619c6504c90e93742ac5f8e30e344c8c8b908ca2648c9796b1c6414c311935c4acb70bf25633c4d8b728241c508e32cc48d5312b2264655b1771192ac918a11923750b10516642c718cf1baa18db13c8b)))))))
(br 177
(br 30
(k 8 24 0x23221a888c920e38c434bf0bf45c4644acbf44c41d23059a226b84f4a68689625049a9862224d8bf10221a54d3b0c34748b8ab1c6828829ba1726d86b8a51a21ae3792522e21c504a70b31f42dca10d721636d230a510e46888a9e1ae8c8718d74c44c4829172fc2ccc910522250464886a3245c5f8d125222e918a095321a4c462aaa1ae8585f8d723e29c718de618678bf44c2acdd10c4448c8b32b238c6d89b14e27a6b8cf24a53c35c8692b2ac5081f5051365c4839112b250c9da6e1c641c9290d4744dc8390b1b63a52311124628471a62105434345172325f84184c95689883834a2630c8b99223a6e8e625e48c3894318a1f44d85593e25e8c88f19e53c508a1a2614a5c91f1172fc4741bcb91861a24691717e38c6b852a324d5050bf1c6648be8c31062325e94d27a1aeb691d1194345c91711944c45cbf0c31ae38c4d90b2322948b8bf1564d5050c33247f113374c7)
(k 8 23 0x13721a4a4989412321666b8a093e47c2e4688b31ae30c508ab19e45d050d726247894a9e086a5e48cab19e17c379550fa2e435ca10d74648f88f85093e4bc8b8e319e4d5050d726247894a9e308354a115689848c689252324d8b32264d48b97e16644c7199223a6e86291d1c63a4568b9107344508a726223289925061a0a5f88ea2e232474618d11925f49894d22245c46935504464558bf28236c325170bf44c44c6d91720e4388c8db21a508a08c321a4684685f96627c299170fa264648a114a1bc464ab1b638d050b323a20a658bf24a26c868db226b9856232186869171a241caa89b1421b626c658cf1c6828838e332447513061a0a2e48c9252fc610a0a0e9185f8a123220c9892518a48cd711d3744649290d15a4bc748dd42c7f))
(br 72
(br 110
(k 2 3 0x13682931)
(br 0
(k 8 21 0x718ab0ab5049188d10635c988a10a14942ad4f0b90b335cbf13d20e53c86aaa2628c85f8ab23c3a52910729a6886d91d156444a09192942fd130e3186464c91051a220c6193128216e918c510d46420cd70d71424646da5e1426785093e2328988c8e3324344628e915a2848d1131ae4dc8f0c920a8f8b693d29a4c46594f15a4948697e14a2326195f23a554465231232648988c9921923e8a112345c4645c9174144149b94e14a414d10bd17230ca793129a4754118467)
(k 7 23 0x2ac6b89da0a4dcaf94f232232988ad33a20a4650d11120ab68869231d23151d10547c1868890d24a5f8ce2464dc56d2f25632c5994319e196a08d729e20c9a8c523223a2848f0a147c4648293514e494bf14117d2629191911135c4454d1194348e8618d723a20d051fc610c322e20c948829a25e4988bf24a53c36c82a8208d26c5089897e4bc55a4646420c5f8a119e53c9292f35c431111114651311314a4a44a8a117e4448f8c323238cc9)))
(br 30
(k 8 24 0x8687d41489882986222648bf232232988988c31c69188291d45c17e6189b4941a26191d19ea085f8ab24a30c8e8a710e17c8f91311e18c9786f12346462855a16284d70ab2324145f9232265c8749ba25635c2ad3713e4a4af8e31a23a4838c923e26a5f91314225e86829cc31b62fc64a3208f9ae1bd411593445656d2e24444348d2524d48ca0a1d26e8ce1ae5b42ad3b29e1ae5090d0ca2fc2fd130ab17e44d590b117e5c85594147447c6792f2be2824690b1414749491926a8288c8bf1ae2326186b8c348c4644d8d74c42ac1f4bf25244d590859425c8559414742fc4391f15917e2329b9ae2e46791d26a8285615635c8c94f1195043287d106284bf88f23e33c5c86b91d4148988297e3385f8e33246e98e1864c4a09191ae44c568bf0ab4445b46b91a1c6a685f9374342225594147427abb9792925f4868b123a5c44ed1126a46447529414474c90e93747f)
(br 0
(br 110
(k 2 2 0x988e9)
(br 51
(k 7 21 0xb3a4a9196b2f262c2e492a3a2c29b91f13b186af88e9234c448ca1aee2464749795f2628b84f8cf23e2fcaf8d15045cc5595f2461365f88fa8623a6b8a0a162463893518a20a50898a6e24618a5f90522e4a44f9251c66180e246554a090d2fa47c5088f1ae5dc5053720c1a2829111565656d1552628c88894117e4654f11117e89853d191c647cc9)
(br 48
(k 7 22 0x9b1862228e87490e25e6b87d15f20c32d1713b2845c89489f4c492827cd75044151f11e1ae30d1902b08d5054f226136166888d52fc20a6194f2322b4c584791a1725088292335c41c8691126c414294a11f4434654aca0a4644793524a354bf0838e34145591921c465131fc30c8991d3244148e855a6e4c43e88324a554508b697247c4794f2821868c8619191566b91310510735c6a91717223c3891326a4649297e22638c5891f3248b)
(br 21
(k 7 19 0x689230e94ec9888314220a5c8870a11566b882a3e23c3446b97e17e2852513125e23c6da3208d5045f8b753c2fd131412da2945351126a1d2be9190bf35caa86d90b2842ad1d119434474564ab10723e9d84d8bf35c464a141417e618d71a25048d088a32898fe1c630cc90b92322ac5297d08997e1f45c90b4dcaa85f942232bb861a4621a29a91887226ac8628ab4742e461883a7647d051312863145091923a494859ae13b44c8e91f3248b)
(k 8 21 0x8ea0a1bc5c8c31062845592511e2fc53861a2e2622cc6788d2463454111720e38ca51314644645fa9e11930c918bf22e4748289911908335c5291d50430c588328a629c509721114148c8a53441f41687494a35c828a214a2e48391f1ae38c6f0c31ae4686194f2622348892915a45c539251d238c871fc4749d87491d5c4988ad08f2e414ca10b9254ad92f0a52ac17282ada17ea78508ab21c8c85f8a111a3144192f2622ac8c92523a42cd722c4445fa2623a44cc9)))))
(k 8 20 0x5044c51920a23250c4191123e4c4929ae2828e871a4623e234988a11d24749290d29e46447936232898869112325848993122e494bf11d37444c8e8dd3245042e46b86b9a245c61a0a4c42845f8ab48c38c7494a2628c88ca9e11d27c598cf21632c718a74dc2fd130e93743748e9923f8af861a0a21aaa85faf220a259412ee2be48c97a762468585f8e21725556d14121c2ad4f10517e4c53723209b0ca8289ba16584889310ab4944654308fa0a5088335c474c911919230d1312937443))))))))))
(br 159
(br 0
(br 36
(br 21
(k 8 24 0x17919618a4c8a508ca4642c718b30e24446dad628236c738dd20a434948ab4ec32d310628e3474538de14e5345093d2623743e87121a5c9130e9232414719131ce36d4f1231c632c899ae0ab33c5f8c51c62e43e8db23239d250cb226294918dd24a3a448cbf15f38c888db1ce8b8898a51ae2e48290b232374739a214d2fa5ac98961316888d52524bc235171ce26e828a1aa650428c6894117e524444bd13e4bc5f4b72523552305f0ca20c51068a26858829c60fe588594a089548c528892922e40c92f1624c4949531aa38c7495611a43c8581914a2aca98c928238ccb1111232fc6495321e2e46a92921a39c2e5050d52548592f4ecc3)
(k 8 37 0x6187d14a2b4a986912932c9192b216564838b71d226e32d1d10b20e294b90ab4143448c9260a7156618b119e2b45b8a51d221a4448ca260be41c449722a82f53b2862c4a986191256430c930c333c5592b08f42c29c8715a53c284589723a432d070e92942ac5f92344d630c32762dc8c907226186658c91424ad31131196434678ab20a4ac85888a261565c8a72cc106888b320a234569072562468e9131966b8b89c620a2464d9b639c29c718831a26e83148c9772aa9193b29e1568b91326a284535712ca4f44dda907d5844656d14a23c464b91131254654910756447485aa62c24dc4396d16232c528d71662b49e88f20e2e4979531374753110b4ac30ce911335427665a5238c2766189da2e28485a1a0a1464688d70a5444ac92916641c71a0a1424c4dd05ca766d8e728c0384f))
(br 51
(br 21
(k 8 28 0x1aa262888689d23241bc1bd5f4748285ea321a248cb70b95ac35c990991a28585c8b714e44d1704dd1144c2ad232860e25892914132c8b8275312da4f46588d0fa538a517a24aa6888aa61569785899226e8286596e1aeb588ca162e46a8e930c4148b8dd38c20a5985597e1bc6783e96e19e8b85b94e256498558bf20a2dc95a761d2a99430879232ac4748c90617c6789f05e95627cbf11154c2ad2f0ab1bc2ccc912309b4dc8d13d232b585f9aa2dc7498624a30c6e9c60c5136878e316e3248c864a860fa5f90732c44c282658a14749d90d1ba48c82a160c89d85c8326d8e7)
(br 42
(k 6 17 0x3a4598ab0cf434889051ba20a5f87497222632cd70d7464928e707b26e2529d85ca261328592f0a514e37886aca39c3448d0ab3244bc8596e17e6a8e930c5549b92338c4ecdb)
(k 8 26 0xd522225274895a0a48c8f90b20e44c35c9894325653d371921ae6e8919132fc43c5592311e254538ad1352c4958a149430c26d132164ad190858cf4746a8b71923a49290717e6582cd11216234528e915a2e4689310bf41c508a710753c32d1719e23a4648890d16242d130cb1666486890d2dc6e92222e3748290738c13a9d9b639c35c23a87a1a1566e86ba6e23c889350889869891f11144c444ad1aa41c21e618b71566589a94120a48cbf11d0b34448b86f14218638a4a0a132c284b33a44948b8dd20e7185589d17e2165e8a115a2e4958a746448c5c9b639c190d72321869185c8bd2fc53883a0a20a30c749aa1d267832cbf19e2644f8a520e3a4628de24642c628c32dc1bc5392528432c838b3324434dd0dd20a718919b639c0d)))
(br 3
(k 1 0 0x0)
(br 39
(k 7 26 0x14924a32ca792f20e374a08928dd2c22ad3b0cb3a44d5311314a430cd710d5b4828144c34641865590d2cc738599312dc414629194ac1ce958c324c32c91aa60bf21e619531622946b8a120a3749792325639d430b909f3444c9412ee4ec6e8e742c45c9a92510530c6b9c62a639cdb)
(br 63
(k 8 29 0x47c47d4324653c6b94126e56c4985599621e95895a0e2b2445130ab20a8588d09929229ca1262246284e90ab38c22e718b31564a4c915920e5e4b894d1ae20ab091f2925045f93524a2168888d11d28435d232623a441ce3050a3a444858a711a4d498a261c664af60a71366192314253c958c92628c8db08fa0a47489888a1a4ac418a120e25e5988ea1615a468e9262106948cb1051728c8658bf14a21cab10b12a294c912538c6d94624a4443e8e91a23145e9611234a4988b922e2465b86ba323242e5050b317244c74a1607d44c9891f34e1569192921a4145c8d525e1192fc3290550c444988cda269b83d93b54c44ccb1115ac47d4107b2344650b0cb3242cce930c45c829c62a626292891a2235c838509d22aa4450d07498a46898a522765b891a0a16e4152b11738c2ac9199213644c8292b464226af91750c4347491922e48c89a16b18829b6158718991434ac5390b1a26e8e7)
(k 8 29 0x12310d2c24c48b96d2fc5e8b90bd31455935232324414b70b91d28585f8c91aa6585f93b16e4bc8c91720a222b588113732c948d51d220a5c88e92925e2c4b08cb1aa86891aa612a2e4449560fa3a50b30c35ce311913b2fca493714e50c4751710d564a792b2da2cc2fd310c32e4ad8e920e09b2fc538cf18a2cc464d11423544a8ad1722f4444b11928988e9072ca534ad9532824d49593b2aa354cb0cf07d5044c8c3192858e3074956324a50642226191d1722fc8b94d276354978e91662bea195b20e32c4ec65a1a26248cb70b724644d2b0d738c2dc678ab24685ac61588e9251412ac5b9592923545c8628b72c2868b30bf32c4352b10d42c44486aaa21a5085091a4c42ace90e94a444cc90c941c30c8890d23a42c6493146416eb196d29e2e42e55f11a4ec3452b14d42c5e8cf23a23a59907414494e315429c4c9ba2326d8e7))))))
(br 135
(br 109
(k 3 4 0x1612820fa5c925)
(br 113
(k 1 0 0x0)
(br 33
(k 6 16 0xe91664ec8986aa1a4ac57d291134d42cd4320a46488874a161962e48596e39c534534cb2924f49b89da2223a89855a4a276979190b342cc3)
(br 177
(k 8 23 0x1ae1ce59862a4644c9a8b698621aaf8ada8642c39c89a321aa658da16e1ce958ab14e45cb59431322866195310d4ec6584652b42c490b31254ac6590b232132a188ca2616e32c4da9e276434a190b30c444a70bf45c5501ec2b4749796122247c8b8c311348c0ad6b1234a448d051ce1965b9530618618568f8d3a0e5cc8b95b4ec30d190ab16644d2b12b136256658c342c1869d9532322cc5c94324642c42c67a5624a29d131ce20a444d71244ec658ab0ab4ac30d2322642c74861a321969888291135c7388e8c320a324b31547f)
(br 207
(k 1 0 0x0)
(br 21
(k 8 26 0x4ed2924a314ad9532162ac7488596624a8985ba1a1968c86592321639d4312920a49473a5616624a899430f64ec4f90b13254c9189313b2ac2dc6f11329cb58678a745c7388c91324a4449195316e354b590b30c670d107d32c42cb713250ca99230cf14cb58a70ab1725f8659ae2168b89590b24c7388691108150c898d71963545c8c7a6e4bcb590b30c7f11324620a9585295618c6fc7b27626465855a2e5aca988c8ab42c4ac919110e253c9311329c26c8892322635485986638a192b20a354a993b24626455868a16226538678b720e27c6f2d619e29d1710d1aa14a6591324642cc31ce186494738c91aa2b45e93717e3748396d2b6314898e921a32c4449196e18682873a321ce32d2b0d11862650b31c19062a4a4143451115a23c6a93d2b243448d2926e3748395b12932c858828d7196958a490744c31c599d227623a8992b4c426c8895b17a42c958e746455)
(br 51
(k 7 21 0x129123474a98c328634482891ae222eb0891a8219646891a2242c2e4599d221650d191ce19644c6789f1ce23a4c90b2a606c918659261325584ca7621632c5c8b7226378558cb5ac32ca190b45c4148994e23a4c4888b913e4dc5589dac23248c84694e414a992917a504b590b30c1912b19644c9294113242ca989f2461324984c9562229d86588319e44c6f13b246b588c93b22642c5289f30c44c30d0529c42ca794345c55)
(k 8 23 0x32c9591912b42ca992322e2fca185c96635c465130d529c928e7098a86564bf96729e4148e9291ae24a919131724dc658d52a65ac5590b30c50c9d91318a18644c6f13242c958cb1aa2fc464a190b16e39c6e81d20a2fc629a221a354a09251f4538558a717e8b839d2b10526c4c44d9865ac44d3b21612526c8c8ad18a5585597e32c3a4d510529c32ca18a745c32c6a92522254c9189910e30c5c8dd24c1931c2dc4d8cb24a35432c992d62fc9189f0a52ac32c558de1324949312524644c6a90b30c264a09251ae14a6184996227c30cab0c32dc186658a619695895a1639c3a46494320a2fc559252cc27c5592b126378fe20a30c738d529c32ca185398621c8588f45c55))))))))
(br 115
(k 1 0 0x0)
(br 60
(br 177
(k 8 20 0xc324638c89874a3a136628629ae23a4956d1114c4a18344c32224c42f4ad16e4a48e8cb4642b45094a186154949192864dc5e9721965f85999236c57c48d050c32868891d1aa4a42cd0d14a3a4838cb1c636c46461a160cb30cc912324a35c538d144c0be379131aa32c618891b62949b8bf1565c94618648c2ccab1d232c9293117e19e8b91308893686830cbf35435474a521963a4a510d0c3464828d717e5c8a090532445c899c61726d88614f28cdd)
(br 42
(k 8 24 0x858e930c679050b335c42d4310b2dc3553b11920e498cb0cb4a44a43ea1a22e1f4619c62466d8860ab2fc6b9070d756c30d0b19e4144953b28611e958931961969486aa1a21a20a5c8c32dc5649d8959ae3a45289ba26354494b90c94c448cb7196196948828d7434430b70c33149a9c61726d856107414468619563a48687d0a524c658c917e20a2fcb90cb38c6d98e20e0be2185598e234568a704698617d191194342350510b0fa47830d1d11a5f8558a71323445086d8fa2941d0c3113444678cb20e38c858db1aa1f44d26c2ac30d05162314468bf11717e5687497a2824447d05f86f24a8e90d15a5086b8c31a223a888db464444c90e927a5288c9374c4414a69311262f4388ab162204528bf2e4a30e322e344dd)
(br 110
(k 3 4 0x23a45c68905)
(br 222
(br 33
(k 6 13 0x276172829431054ac748988b125e8687494a22e7185c90536c4ed0b0c33244948688891a465130d5172166748b719e20a6b90d25254c9d92b12538d1d)
(br 21
(k 8 22 0x6ba46344658599d241c4152b1054344dc61a1620e718db11913130c658ad111554ac96d1361f4528c91723544d4e321a898888d5117474a08ada324aca99051191d28588596e2626584ad194a432c8990b43454cdb1c62e23444c94122e42c529291d236d230c51c62943e9922788888891911a222558cf1d261859a0a2b21a49b1130d24084e8bf17a3e88294a21636c929721ae36d531311b64948f111354718719194a433c6b913434294c91251aa2c45e8b720a54c86941246226628a51724ac8390b1d22cc494e3474a3)
(k 7 22 0x9d8589ae494598ad14e45c6889d8c353c3447d1422fc24a8c8bf17a8985694a20a2fcb90ab1c62226b8c30e21f4508b90c350c30d0b18a11730d1911d1c69b8d11232322e458a2620a41c30d1953c6711726e465311131c66480e20a2226b88ca264c444cbf1c620a9d81f5112b23547492948c4945b8b113254ca0861a464145c92b21641c748e34746d83486f0822dc628b92ac49444d1913b48c4ecdb0f62ac87111246528619925184f)))
(k 7 22 0x1252623248e90725632c474831c63a4474a10a136c30cab11d20e444748c622e30c538a515a46871a5223ab685ba1a17236c9596d17a4a48e88d1c6435050b91a248c6191342c44c828a11122ac8890716623a5b9311b68c8a192522254c529412162dc658919d20b94752914324630d59113256988559052469d88b88ba267185c88d36c43)))))
(br 81
(k 8 40 0x30c898a50421c44094f12545c6888f10531c415612fe14e5e8a11623246789d96e4a45c96b15a246a688f9aa20a97891aa6252958dd0dd2467490711326e4ac509294342fc989051ba324538b916e22eada86226598839131aa6589292b38c5042ad191d244464868a463750b11703597e6190b1964bc838ab1ba3a448c658ab4644348e92f20e32cd711917e48d250d5196538988c31d29484dd1d2824448c8c920a5989196e18648c958dd226324324cb4ec494959c62188f89a8c32fc4d9071234147185fa562dc156434c331444c65a8620a858828bf5b42fc3550553c2fcaf90520c5247496127a2b4868d124629c6b92528447c839111c66488292324a41c97943464414858ab17e5c89b9194c4434539ba2a841c828994ecdb)
(br 33
(k 7 19 0x23a3a45f885a0a4c4889250b74644ecc91ba48c264828c917e4c48c85fa46558434cb21621c4f8b71bc32ca70649962fc43a2e2321ae9194316649891891a3e25e858cb11119289888aa63a42fc91a4a618a790520e5349a8dd38c24a9d92313b45cdb)
(br 51
(k 7 28 0x2642ccc32462b45e89f14a50c588b719e3a48388391129a50d050ab4c4434dd12529a7186b8979864dc9186191a34448c9b10b24c3e8a71312dc30c831071bc8b9430b732c32d1f0c32328987493e2324788990533c414e30e320a24cdd0644aca092522256c9191f14252483861a324dc3a50b1071d2ac8618b91bca18839c6186465130ab4c429c689173744dccb1541868c8c516e24c5590511738c918dd32424a4ecc325629c838cb2fc414db)
(k 8 25 0xb34148c8c91ba2fc3189324645c32cab0dd17e4648292314c2ac9911729c2fd251251964344c45295926a48d132162dc828d525e3a4c308138c1569d9b62c24748894d17e1965592f22e3545c848d1d564a988ea52226a789191f2822846d92f25632c9490b4ec838e31194341a28990b31632c7194d25253d37095ac24f48b91d2464bc8890723e38ca69431b68288b9372329884989b216344dd1071ba38c6791117e30cc915448c2ad191a2284839371172fc678d51d24a4718509194344ec6191d1c6828528c33243a4dd13b36c6d))))))))
(br 171
(br 135
(br 33
(k 8 30 0xd71965b4689592323a46e90723e286918b71434f49a891a6223aa7865a262265f9531072269d85ea561ae4ac8f8dd22248d051ce0a6a16928a52624a4a788ea7639c8291723e252978b7246354a99862821ae23a61a6e3748393d1964c4958bea921267486b8e71061ec8393128624c95a3219289824d0524a5c89d95922648c648a519e4c433ce916e3752917d15a4f42e8ab2263756110723a3a4d515448ca986ba163a4838b399625ed191729e2329588e96639c30cbf10b256a188e9112526a87392514e89ac614a26ca18dd17263c8f9130ab25e32cd734654c41d2313e2265f84fa764ac24c5f8cf4142946e88745c2cc8596e39c2045e85391a314648b91ce276494ab0ab59c5f89f22e48c6a95330c190cf0b34ac9891929239d0d09922e6d8e3)
(br 39
(k 7 25 0x42c3793b2262dca98711628e8a71a24d4829431054ac2cc949192922c50d24a0ab35d110ab17e2dd231ce19650c899232a6354c30e914119644c9da3a414a19530d54ac32c949192922c50d24a166888558bf16e918e70c522642c8291928654c6a986de885867a4a2dc738d50cf232748678c91ce2dc6b8d62629d85590b4443a4859532764445b9262168285588990b2cc5b8d519e294c314343444c829251ce958aa2a66d8e3)
(br 51
(br 113
(k 1 0 0x0)
(br 109
(k 2 2 0x658b3)
(br 21
(k 8 17 0x2328592b1aa24a5c865a9e54c898889d219635d3b1231962766190b0cb1dc5988f1374942951311353c8ba3a0b74c48c9492a62cd0d1ce14e35c858b712b21624a5591311e434b322e0b74745c94313644ccb1ce0ab2cc35d3b22648ca98b91aa61b7a22642c5b8538ab0c54945c88f21a599170ab17e2cc4085312629c6891324a26ccb1ce24a1969d9232524648989f1aa6183210b494a189ba22564958d525247c838dd12b4344a5130cb3a444c7492b24a39d310c917a30c6888121a2e4958e746455)
(k 8 22 0x26e9890b25646450d4f2a644c444e926a1962a66ba7613b30c898e920e23c4d89f1ba48c41ccf22e2dd1d0b927644d0d1ce18637492891a62314325192a644c444e911753c4acb710713135d3b0859ae26c9186f11e27c41ccf22e2dd1d0d727644d0d1ce0388e8588ab494838e922e1bc4789f14e354648bf19e15630d050dd2dc474559371ae2048b9772a64a49d8d544435c9d91343473b7a22249430d230dd42c4c5591314f430d53226232444e91594d44ac839132629d8418559ae44c4986591e45c9189f19e4d45ba3a2862cc89a1a39c19052996474464c32263a42e5251ce2522e4b30c319639c528a717e5ac5c93b1064c4ad9532463a4ab0cb1ce2ac8f10522230cd506590650c898e743455))))
(k 8 24 0x4ac918ab1ce30c4ac9a92f22e4a50b095a6e4a53b10b23c3a4d512525239d130b354c32c6a9291d23749312b15659c8b8870c648c5f9130cb35c4f8e706b1565dca698f24645c859862223a4b30b3216a989221629a6191d2764c4918d523e41c6e8e90d744c7388e8e92cc5511325639d0d11124a4146e9071aa47c918ab2561a29494921a24a39d130c354c4346a9292a648c528dd24c32ce90bf19239d190ab16e42ca992322e29c5f8b30cb44c32c599ae4947388b91d1314ec739292d648ca991320a354c312432c9188c98644c928ab2563a47388c8e723c5048c92522639ca4ac22561728593b22654c918dd4a444c749aa19633c5f9171ae39c59a1a2aaf60ad0ad4950b16e4ec839531aa13642d110d748c48cab11d24a898558cb3a447489a1a39c2b1231726d8e3))))
(br 115
(k 1 0 0x0)
(br 109
(k 2 3 0x1424153b)
(br 60
(br 33
(k 7 25 0x17e4742e505222324a085fa464bc8f88ea32136988870cb3a44eca50c917e21c588d144c928899c62824648890d22621648d2529e344988e335c42c9198f2a645cb395b27a31435c8ca6e222749592625fc4f8d10cb1ae8f94f11929e29d131920fa718658b92fc35ccf30c44c718d118235cdd)
(br 39
(k 7 20 0x2dc1bcd71362fc2ad2322653c538599d21568285f8ab2323a46499621692898826cb344ca690b1022fa69c55a46262b0889972354a98a5192414679862be4d4e30b30bd4647490519619e9493510b49426c538b90be2cc528cf30c415590cf4343253110d2dc344dd15f26a234e315427c558b311e29c958859ae33c3150d16e4a4748598c317250c838710fa3442dca712626c4aa3232c2c448cd528435c658c32468289a9c613538cc90e93748b)
(br 51
(k 7 16 0x232598ab2761f4a794322629c8b8749190a63245f8cf1ae1f4cb0cb4940be9291115618a9790b16e3a43789f19e6189a9c60b342c559131d229c8291703797244c298d126a4c43e8c917e6586ba4a1134443452329e414978b721627c748cf30c30c9a9c61599f)
(br 21
(k 7 35 0x6197e9199d12a4bc3d9612b623ca98a515a284559071723146a8619ae33c858b316e4ac86898996156748679234a426a4a4c322e2e49590b16e56c5e9071668c8a6883a164ac91a0a12544c8895319e3a4494a10d741c4748f0bd5843a4d51964a444d0d0bd1562fc5b88f316584948a19722042e4d121a25450a3211d33c52907246829161162868999218618a6b9c615a3a4dd)
(br 42
(k 7 23 0x2529292f2325fca792b16633c74855a1a1aa6588892347c414e314f44c4149b91e12a648648bd2fc3a4678c51a250c504d719620a9d96d22220eac888a622dc4148d10b48c48cbf10b23214a9d9231d22c4ac9861ae718c91432564a4a791f26e4f49888c91e34486a264586285fa4a2dc9a8e30a13a438c2b4bf1925351112322e30c649411325248e8e923435467a1a11e2fc658629862e4988a11ae8c86190b232474839231c6829461463a4dd)
(br 81
(k 8 25 0x9d92319217e988cf0694145c88b99641c528d5256524ac8b31d24a432d0d12919e4446492323230d0b10715f42c8893b19e2326b86ba0a23286929474718919190a54c4508b11923443245fa2228e42cb321a89882885a224c48e8b31d24a4719130a532441cbf0bf43430c6891d1ae4344c4c51422b4898b917a41c59a32b184c52305ba468889525e35c598ab19232c948e30cf3a44948394219e868618d11c62e50514f25e66c5f90716645c98a32cf8dd)
(k 7 20 0x444718e920a4348c852a9e1ae5086f0c52163a51d1052e44644fafe18638d1f11f44c4148f11d33c648889232fc32c8e89b16e2ac678bf166256464888d129e23c8f93121a2fc418cb35c42c52868a7648cac931252354658e930c414e319223a1365f88f23e45c9284191f48c6890d44c41441d192224c44c4cb0c34945f8c911d1d29189191d564415290c538c32d0d11923a434858d124a4f49888f44c33c658ab1864bc42d254ed9f22c3a4dd)))))))
(br 36
(k 8 27 0x2b226a9188ca623444751115a2f4929911175842322e4835944753d0ab53438c6190b232aa88ca1a2626542c5252b254c5694927a4ac4c51d0bd41c6794f0ca1868b8a11aa434354cb1725f8918b11112322ac5c8b130c6a8cb14a33c48d350c32dc8586790b24a50867a1a378475590ba6445889195520e988cf1c62947492915a468889610bf4dc5288f2b20464c34449d4c4294b90d754c6a855a5241c48ce911aa08918ab2c2504a78cb27650c8991917a2649e8b112a2848590719e2cc948a53245649e88ea564d49d923119444948e34142dc7194315a3a4dd)
(br 51
(br 69
(k 7 36 0x1ec8c8711625844d97f25250c5c94f2624ac4191322e5548f88f13e3546885f16e1868288919e22691882a0e0559352865243288111257c4da6e27cb095316e354c317233c9586ba0a41cbf0cf25641c628b315a44ccb11d2623a48c94214a222898d5216648749ba20a4644d8dd43444ce3)
(br 21
(k 8 20 0x5f853a2642c5b8a09191422fc64966282344868a724a658464cb45c172659114145fc14e8997e17e91858abe2466792f11942c464c9119414c31131ba7182ad1d22226c5290d14e162898a09a2226a785ba6221a5c8899921d26e88c8c921633d1705592626c88a0a226464554b308d50c918d72a63a48588ca0a162649861ae71b7a172143464c321a2946e91f0c344c47cd520e156156619d21322cc868ad20e53cd706f1923a45090d10746420c5f10d20a5f88f32c2ac89923136285250c338c19)
(k 8 27 0x2ac718d512a2b49289f11e1bc538b91a21926594f10b28474864a0e06f2ac648cb2fe41ca791f1a223c50a321d267859a1a2a648ca185598638d0509922e44cdd1192be0ab35d0b2260bc5085596626c3a49f23e246414b710521647c5993124a2ac8990721a6585b99226a7188c8e323c4349599e1566e83227635c2ad0b28617c4d8a129a294989070a6a9e9588e90b1425988291a1668f9130ab48c2ccc90cb23c4f8e30c924638c6196e1d2434cf0e31a26e8aa11942c464829863a48391f0c344c35ca70c32cc30c30d2f28635537061a0a45ca491f28633ca08e910b464899961ae4448b8419622845389f172928598ab246374c912318a374e30342dc898dd27a26e928d523e32c4450d11331483889966524bf)))
(br 69
(br 42
(k 6 21 0x558d72261428c9230c33245b8cb1132528b8445372fc54c33d3725e4ac8bb1617a4656105f97a838658e9354478749721d25048c9234c44c49a9c622e4650d0bf1a25048c8a09ae44471a0a15a3a4dd)
(br 207
(k 1 0 0x0)
(br 21
(k 8 28 0x464d711e53c8f92b1623546895516e16e918cf0d728435d0708d32c31465992123186888b116e45cb28b0a4a2ac6a88f26a2e4bf107123464889594143a4859ba19633c6b8dd434354648ab25e2dc959050cf42c918dd0ab1ba464d70b14944444d8cb17235c558b326a5f8599130b924644cb097e35c5b9531aa1668588ca0a2946788c9d261b7a18a4d4e311323a49443850d371124a4af85fa4654c4c94f25e23e4f9171722dc6a90530c5290b1d224a678a190b0a54445e8b915a23cd712523244c528ad1422cccb062a3a5842f5191aa4ac9888f24a8388e8e93743149a9c61961f46b8dd43419)
(k 7 23 0xd72f2554689050cf4ec5c92514e53c988afa263748b8d512b2dc2dc5099619e648678e948c56c3e89b1ba48c599352fc2ac899112862fcb087d0e923448d531aa414c310720a7188e8c90c32cc5c9070c342c30d4d0d12242dc7494a25e32c5b8a113e4388399e186718898a50cb47486a7620a4448990715a32c719ae1d26e86e8cf1ae2fc899250b914a618b326dbd))))
(br 42
(k 8 27 0x1112263a471891992192415070749564145ca322469d8be9052326587487d1ae5350b0d10fa4944c94215633c9889f16635d0d10d22e0d28c8bf2b42fc828d10cb3a48d059a4a1a2828e326241c33c829422225f8829722462fd130a1a0a4dc9891143438cc911d0ab30c6b8b91132cc869072628caf61113145588f15a3545c8889ae33c948d116e32c958e9119434494a10c92cc28467919192858aa91d2342fc678cb19217e33c571ae43447a0e2164744bcc329a1725b9411ae17a88a0a20a7194601c2786887d09e35cdd)
(br 21
(br 110
(k 3 4 0x2462b4a18e9)
(br 63
(k 8 30 0x11128245cb294d23e4d49e8cb2563448390b11162c6a94914211330c9794f1a223c508b722e988a0aa617a3556113738c48c859414a4474c9113434246254c309297e898a110e42c8694f172224838bd1ae8c842d0714a53435d2b24638d050c906b2fc3d8628c92f253ca493d2c22c4148a515a2e4ab1075042ac899364a4ad86499620e9589a8b71942ad0b08998a2048d0ab3a4444d113524a5088ba1a11d30c8b95b2562049188997a2dc858a119235d1911911920e85868a5648c71a0ade830cab24a1d2a09231072fc5b8889ae22e7190d0b318620c5f91716e4ac6b90d4644ec618cf29a4ac918e341563)
(k 8 27 0x30c8995524656c3e8ad136354534958e92f4418b916225e6b8b70d733c2fcb30b141c47c8e8cb2764ac838bd11d44c948d519e3a48d14238c45c8ca1a15633c919131868585652332a4ac858b91c68282cd133242b45c8ad9a23a43e8c929442c8993b2865549793d26a4c448d291313245b92b0d738c47492942156444e90bf22e8682dc9b15a2e48690b11e254648a146429a658c31c6828899250cb504948e322e2dc4950b10b18a4c45b96d17a554568ca1aa2dc568bf1c64688e925284504e91172628684792321624c538a129e50c95a323225c4a091118638d056f44f)))
(k 1 0 0x0))))))))))
(br 60
(br 39
(k 1 0 0x0)
(br 51
(k 1 0 0x0)
(br 81
(k 1 0 0x0)
(br 42
(br 141
(k 8 29 0x10d20a4ec6a9111922fc558cb0de20a5c9352624a474898a321d252868a26494494e31b620a44c8c88d17a564888e31d2618828db2524dc8c93517e4c4898c329c14a4c4b91a230c438e91c648c64a2e39c414618ab18a20c434a123e23c3e89297e3242fd1323214a32c598e34c44148c8bf2626b84954123236c5f97239c8b10b1a221e6b88ea0a1d24686595623a3e86b8e21a2a78830ab464648bf0cf186898618d750c38c2aca52dc21e8e88f14e2b48f8bf1b62f48c85f226628618cf16e2345091920a29c558931aa2fc9b10522244c6ba1a39c4a45289ea0a4345e85ea824dc448bf1ce5c98e05989920a2ac52a8238d1d2224349482dd4153c504b90e746438d350db1ce5388c9792229885396d286564b89112f24c49aa2617223a858db494494748e328642d1713b22635c5c8e71626884a48d0fa2c4a694117e314a48d4a4a474858a722e444ac8e31d261ac61363a4dd)
(k 6 18 0x41488882a5644c928e90ab24a628cb1134a426c95a32292444b092954c4ac6e9112dc282829112765249291750c292464d713e5649491d1ce2dc658cf14a37474a1619e39c6aa1a38c2e4db))
(k 8 30 0x1492824acb68e926238c92a3a4bc2dcdb31250c9a8928e942c46850473324688c30e921a2fd1725221a3248991f1a28884d8bf1ae9188b8d123e38c888c31ae5b45e87121a1c68e8a091a42c9aa0a1266e8a19952be48c4d94f11e10530cb926241c2f5131b62fd191ce20a44c1c51124a11b2cc2ccc30f656ca492327621c4188d18c444ab10511a6588d91d1ce4ec9191724a238e914943435c8992b1a23a4868a724a26a918bf1ce4d8434cb4a47189d9b623632c8e8889b645c538539864a46e96e0b323e8e9072263248b93b2864acb08e71c632c7490d1b6628ac91d2c2554b89492524446e8e942c474a191b25642c6b8e71b68ca1eb188b)))))
(br 177
(br 81
(k 1 0 0x0)
(br 63
(br 115
(k 1 0 0x0)
(br 135
(k 8 26 0x262494a090509ea0a688dd22e4344ec8d96117254ca188d2aa3454911b4a4434ab0cb1ae4952b11d44c35d0b0b33a435c648b746432c474b32762ac898a723245c9190b0cf494474e90b34442cc898b91369886589b2466b84351b1a232c5288d23e5ac9792911f21a9d8d519254c829230b335c1668da3242cc30ac414528bf12a2046a931172324628bd0d12c43149910b27c33cab0cb17e538658ab1bc8b8858cb2dc13e35c62a362ac928bf0cb09c47c8d1922228c92f1aa48c8591730c33c5f8a7136898862224748989b2323741f4e921a45c48c8b97e11d33c5fa4a1962fca70cf1662c45e8c5262464d70bf13b344868cb16654c9190506f35c469191921965590b30c4912509b344478a717a2344987d19237420a4d9132fc29d530cf1bc08a4d8b90a529c8895310e5589f22e1662acb708b94e2c44f92f0d626c628b323a54cb58cf14a11f4a53b1ae1ae8592330c551c62f22e4db)
(k 7 30 0xcb2624d8538ab1052fc8e8e930c414508ab1125c83d8ab2163788c90721c4148d1313243a4a50c538c4448ca26059a0a29c17cbf2a66189f1192ac4351716e21c928e9061a32354cb0cb42c42d070bf1f442c5c8d5284222618e933c2ac8d11932441ca50bf232898829c61586a90720a24a869291d217e41d1911942c4151119227630ca50bf4c44148390b15645cb711720a718aa20e918a192312342cd70e937429cdb)))
(k 8 34 0x16e35ca095b27639c5f8cf095a0a464cb11d2265986591a38c6d837a1617a36c8590d22239c9b11d4d4a18414b88db1d2445412ce0e94754929a0c686852a9e276435292162769a8e72642a63a51121a38c7394e1ae5b46790d26a4a4748cb10650c568a716144c1ec9f16d2fca78859724c46da4a0ab31c5f8b711942c2e4db28e50c71a2e16e35caf9472a653c438dd13e41c8f8b116644c9194924a3a4888889352864353123245c739a2135444c897d28257ca395319e4a4a79491724f48e8bf11f4145850d1434bc35cab1aa464c592519617119b4d48c9834449e92f1724a4af9472a6524a792521a4746a8c91ce23ebb86b99e19e4948c9312fc344868e70c62dc94a2e292c78399968d8a19472324a4cb9551ce5dc4d55319eb389492f42c35c5b8bd14a27c8b90b48c53cc794712954c978c91ce598e330d0f)))
(br 135
(br 42
(br 99
(k 8 30 0x26cd11862cc478871d244c6b8bf0c32c430d4d2ca23a6286894a1ae3a46f10d29a5c88694d25433c8894f2b42ac6197a18635c5f8d112a44c530b91d24948c8d729c6e86a8e91423448c8bf1b639c6e9611f42fc6e99238c3749590d1b63a471a2e2324748989b1ae3743e8a721a495310919362fc5e8b128221c528530fa24c659171564946d8e31252cc38c528c512a344990a51665048c8e330c4146d90d1ce464b90c326a4947491929c45c61a5e1861f4469432326b86b93742c070bd0812522c488a3a30c7386189a25430cc911d132508b0a26142528738c334429c928d12b441c67a1a24a26c6ba6211241c59972374284a09192522f41c8590e24c45c8d11f467)
(k 8 26 0x1364745c8dd1ae4c433d111052225f8869561ba4986f2d644c858e910b1928c865a4a39c2e45582f10e4145388d1ce2dc3795313e618a68cb18a48ca18a5262324888dd1d242d171c625e6d8868d7156264678e922232c32d170cb494738db1c6132224494b122e1ec4688124633c5291113e38cc308d18632c5c84d12a1f46e94915a49486919344670d720e4a4558dd21a524989112d644c858e910b1928c9251ce136504648cf0a2204689110b324c5889909918c9d8b711a16653886aa62949792313e618618e91ce42d171c636c7f))
(br 12
(br 99
(k 8 21 0x20448d4125224c74873a320c9144388a14c457cb10e94449a8748e721a4148c9a21868b824d0532c718db07d1a229c868a11ce4946d98a2ca4f49894d23a1bc9293518330c57ca194e1ce8c83a4991864384d87118636cb90c31723a48e8c950450c618e31564d51705b9a229c5598a1562f4629432326b8da2324dc5995942c4a4868a723214e9888c8c320a39c6e90d1966886288d4744148ca7a1ae5649887d2524648e8e95040fa858db1ce928b58d116630cb713d2da57c628e921a4948f9191b650d4f05ca862fc6e8c51d223c6d90b25638d170ac4a4868a72321f429d311421ae39c7491921a32cd10e31864d51d0829863253d1372b24c43e92923247474a8221636c73a4a0c350c958e32168b83795f2d645c6194725e5b8628b720a4a4718e924a50c8c91f53c67)
(k 7 23 0x529411ae829112d63748990b1263a429d1917e16e166828b91ba4348594923268865a4a39c21c8989b14a33c378931ce29c828a796e54c4f98618624c648871d237485a2e38c6d86b92b17233c8b8dd21a4c42b5112d648c8990b1263a453d190cb494738e31b613a4d4868b71322944988d13639c6492920a44471885a3254c4f9861ae30c98861a4a39c658e921a2228c94934467))
(br 99
(k 8 26 0x16b105504aa94d2c24a48994318a4d4988858de2ac748a70e714e8c83e8e221639d252221964943190d28642d171b638c2ac738a513e2e4378a71c66181bc4d8b70d2618b91421f4868a520a374738bf3442e4375050de26447c6196e136868648fa50c36c88a322824444696d25e4acaf90d5ac50461a6a16b264c511d42c738598c321a39c7494923242c659a217742c6d8e74942e4618631ba3245f8e30dd172628872168b8562820fa6b8828d5192a786308f4744a499107256528c794d21650d1710724a1f49891d32e324678995e424d6b0d7286918494b318a3a46e91721c718a7a262824c45890b2262348c88119238cc31ce1ae186928cf2263a43e8e71ba4346591934467)
(br 33
(k 6 32 0x27a6b92f1262343e96125232c568c5172374b294d2924d48684fa6214118c94a3a2823796b22642c4a4e90c92228c8498ab21621d170cb494738db1c626248c4dc6ba3a5ac528d12261365f89ba0a4448c8c91ce38cc3)
(k 8 25 0x8c89b1261f4898a71d2282888bf0bf45c5c4888e921a464d124a39c5345346316644c344cf2b243450ca7a620c5534a794745c2fd2318f26c3449f25e54cc30cf1052cc8891d0de44c858ab0993a444c6ba321d224c86ad62168b92513111d434aa8a52222226b86ba0a2344451919227cc31ce158e313b36c5042ac6596e44c6286f21621a388599d24d4989612322323e8b58bf4442dc65a2e196928e71b638c4c4aa885a4a474468c920a314b69410b34643151113e2f4719861364c49b94f2162ccad86ba7a3a4928b913d29e5656d0c314c35d492261f46e8ad12a32c5650d232688a494f105256a09171494349a87d262584888e90a746432d251b638c2f45c8c522232c8c8c925244c528e330c738918599861c46b98f1ce5ac8589aaa64dcd10ac67)))))
(br 115
(k 1 0 0x0)
(br 0
(br 110
(k 2 2 0x58450d29)
(br 51
(br 72
(k 7 23 0x1963a4718db24631432c5f0e32dc53d312320fe6b85386514245d2f0868d7196558a115f1bca688920e1ae918e31b615657cb70344bc5385f1ae31453c830ee0c85593e26e35c8f0ab33c30c658bd1a23148d2261c644cc90b319636c6b8e347c2e4618cb19244c9884fa22494bf)
(br 42
(k 6 17 0x15642c658d11722229b8a113741c8c86a8fa1865f88ca2620e1f4c90bf232324bd0d11d253c8991d1312845f8c92342fc8ca1a09935c48d191b638c8393521a47505)
(k 8 30 0x57c2ac6197e2e49491d14a5fc2fd2314e24c4386323e41c8b88ca5e1564f88f1b633c2fc8c8931c45049ba160fa3a48e8cb15a12c2aca510e284a78b91c6378558a129e57c8696e2625044c51d25645c9a94f1c63a49491a1292e45e96d11a35c97911142474868a7a324d4224868c34ed0513b1c647c5290719653ca09173244dc8390b0cb5046b88f19e47c4c46197e4a44c50d1314644654f10d2e436c71a2e25647c7196d1a223e6b8c325e4348891926a1424f486a768285f91944c5045ad1317e41c4c91729e6485618a4946586f10626c688e326e1566b8cf2aa41c53ca11921928991f11313124a6194729253c4493d17241c678d52fc5f50d0d718653c898a71b62e51914f0e2186ac8b72224bc859290bd4644ed0d0a14749a88d41419)))
(br 63
(k 8 20 0x3488b94f232564bf11948c508509ae2468e8564b90d236c8ea0a065414871052941d26189b14a558618ab1d22fc6b8e31bc474618d723430cc909e94241447cc90d7534414bf13120a868618e91ae38c6f0db21a8c89191924a194ad0b91b638c8e8c515a3a4bd10b1d236c6191a29257ca09232522829591919e23c748a52ac550d10b7264418bf14e1f448c9298622e4dd310bf20a36c858e950457c5f97209ea0a868e911e5589290b1563a48f8d71c63789890506335d190c33242b1191112fd130ac9230a135c5f88290d30c5045f97217e35d190a14c44c48c92511e4a4748a52ac262508e91a230ca691a23a30cc91542225f91944c0d)
(k 8 19 0x1d24646d956156918b706ba2245c868d51725f8918a11112fc438cf26c36c4c5371c632c5f91a2b2172a091d14a1bc5590b14f4649a868a52235050cb0a14dc35c8313e33c288748cf2ac2945091e0d5284978ab11e238558b913730c6b8e31bc3a4829412342326b8829864348b92515a2e4499492fc191370e9474a088897e5b4aa85f94135c8697723226e4654f1231c635c5fab20d71722be68a824d48e8e3252465050979862845585590e1f4478379412e430c82a161868c866d050de20c559ae0e348c345051d2468414c319e2c46a93521a45c5c88f24a5f8321580d0ab17e2e42fca11ae18685898a321ae4388c91d21a4d88e8ab17e468508ab17eac85645ea7a174469112521868c97d25e4d48691d414550a79866482fc378b110e618951ae4745288f13b28513))))
(br 33
(k 7 19 0x6d9231ae45c9491118643430c8e8d11730fe4dd3d29a4d4948e341424a42d4121a48c958871d25588897e12953d1909b92b25247c32a0a24c618ab13d4342848f2322fcb90bf0cb23a8b9070c34653109da0a38c888db17e30c8c91a0cf4dc8ca262624ec8b9133244c4dd)
(br 51
(k 8 22 0x858d720e4645f85f9194444c8859a22e4a788ca1a2468b8a08d129a4d48c8599724a48e8e34140b753c8f92f414719310b94646d8a791925e61886861a32534ab10b26e478688b31564f88e99e2224d48c97e2764c4978ab23250c6ba462764c49288fa1a0be2fd4f01e2e4838a510727c479360c841d0521a35c53d191414c43a48388f47420a6188290e9b85593e0ca678989352fc41c718bf11d434988475641428e8c30a135c5594d48c30c918bf1724c4a08d71bc21c32cd71864dc858cf20e38c74882a3a5348d1544651310523e29e8994121641c8b9921d24c4dd)
(br 6
(k 8 22 0x8e8b91662dc8b92929e4c4558c31ae44c3a4dd26a4345f8618ab1662dc6b91d17e2f46e9354144c46da321c6374558bf2b22948c9920b1284748dd10742c868db14f38c5391908d26e6188c8dd1ae5585c88c94248c6e87111c156888932924344797e17e928528b320e2dc8c96526241871919324294a08e91c63246e9232168b89d852986375131541071c647d05282276134a115a20a8685f8fa23a3447491a2824ec8e911216bb98b0ab21c41c61a4617e414d71051ae8c8889174c453c8ca261263a4dd1544c48e8e31864f48b8dd3247f)
(k 8 23 0x29a8290b20e2cc678e31251066b87190e1f420c9b1861868c88ca620e366c66d1d30a50c9d9314dc444869191ae5249297e20e4c4928ab1d21dc7191925e918749ba2323751309b1861444453713146427a829ae2523e84c5112325f8718d71565284c87d1862fc8b8e348c465130c318a3a44c8d72343a4dd0cb17e234508b71c62ac6e8de17e2764746891f414344a11054345685f8fa24ac585090e142988414c346423a828bf35c284558bf22e38d230d118638c658bf2321866b91d23438c5c8c31d2434929312461725f94110b35c6f11917e898498e9374551fc44c4c54f1325048584c4c313247c5e9411fc8b8dd3244349b9412321066b82ad111b642d3b23a06b9069e88d17a36ca691d1c68288ca26226474928e923236c5c8951c635c9894229e4c46192928245cc914137491))))))))))))))))),
(br 153
(br 115
(k 1 0 0x0)
(br 109
(k 7 16 0x2362bc38c2bccb14216e5ca9e45c4154108691a564a994722e9885088f9052944385092529a988c14ec29aa7afe1424b45c8c72b22cd2f13b27c53c2cd0523c16e5c86a9114c44c8329862f4444535592365ac979531c62f48d1313143145b8284af32c5e88910e1963292f4ec8ca1e14f29a224af18e29e3b82988d13b4b4629532a2988579322326089f16622c9795620a2348c8ab2a628523)
(br 142
(br 168
(k 8 30 0x15621644c8f8994445888f96e27c1b48f0ab2cc4d94f1192262f49093b3125d44f88f18e5cc8b85eabe2c4bf1724f44b49ea9a0a532c5c8bc98a6449e88f16233c9490b50445ca6a56222979310ab17e4d44f89916292852a4638c1825f8a5052ad62ac2ad1919e6592917a53c7192f4141961968292b21a48d6b18a35c8989f162494a106596e4346089f18e28c6794f12623e6189b0cb4148592f222494919aa18a316a988f1aa4148583798627c918cf18e4a49794d1c64c4c912b22638cdd)
(br 144
(k 6 21 0x2be8d89eab651cac92d22222232c9898a172324c88a33061ecad899534222af9ae42c5352b22e29e0a797232cbfa9a51ca98c314d42c5087d4350510b504918829c6172978859d229e9a8dd)
(br 150
(k 7 30 0x2a674868c658a525e33c388e954c4da322844791b1ba3545b52b0dd27cc48444ad92f36a53cbf89f54c4c99d2f246c6a9592e29a8b911947c8288c91f1313a4c48c32be3746793545c4445ac62a32858b3a52087a3e3a4b718a3749a95f20a44485a822221654451914d4ac588a12825f435d1b2524bc6aa8e19671865a262624a53b)
(br 180
(k 8 34 0xe94f4918c32fe2cc62882a362d68c97d0e913627cdd0dd4dc564d70d757c97874a2220a71857d112d68f898a7611b5651311b43443c8ca4a4a44f43546ea62464434898c317a5dd1110f3a44352f2761ba94833c9b17e434c293b25e9283748691f16265c89aee95a9e0cb50474a1622635ca79651422e442d5927645c958d5252226c493510d4647196b25ea383143ca2218c4985b94a2c4648cf13525e5589913e5d4478d51355ac2bc879d2232508989ae2e48d90b2564144c5171195949488c92f17e46cb5a1a2364445c8b132233c6b8cb23e414cc92f1d22f48796d53c4dc6b91720a4c5591314ec46cdd54c3a4bf95f2e63146b88921e4dc282879053168f8748d74443a47110553c5b4cb84fabe42d0d24a24a948e31373754d)
(br 186
(br 135
(k 6 18 0x1365ba6216ea091911944447ce926a56426cdd1c644c465370e942c928b6898a1a614a9888a6a32289959276a78414cb25e3547185b9d217e494748e34444950b31c44c868e32162dd47)
(k 8 30 0x534b98dd2fa354979231533a46b92917e5c4718a6a62434625653161baa795b0b59ba4455909b44c4c4918dd1423a4898a0a329b87490d4ec57d4710d232374465111d2858aca4a11953cac874a8238cc497127651d350648e94648994d1ba9e8444af8bf5049796527a222a790d2b649471913137282748b2a5248c29e888b722e54c829355644949890d51c196649052e24dc3a5415343a4a689f37457c8691124a48c8c8e91193246ea16058abe32c5b8dd4c4c49291d25f4509050a15049a91ad281865f8ab4446a91b13144c97947071534ac9250cb14d444978991aa4950d0989aa46c9292f28443492a1621626e868dd14244c8c9ae21646435d4125e5c898888a325ac918dd2b25b88f8afa3244cac91113e4bc6794a136226989252324bc8f0d7232948a092308d4dc858dd3a43246e90538d87))
(br 210
(k 8 30 0x2dc5c9131d21323a4a115f4a48f90d0e93743a48d1291c42168987111a5946e8e921a38c5b91f2c42b274ae21ae44c9292b23e5f48690f31453c9e9254649d85f86b4cb1ae2cd0f14a23c519372b247c958e31ba18a2dce914748c37443ce926c324d524a44c2fea994f4653106e9422c53516b04c8d7166a6a6e0bf23ec28b728e59d2308d0ca879793125f414642cd75643545f8b719e4c4cb10d5945289892544c71865855a6e47c3c9233a4134899920af29e5cc868c517e62d310c61e4a391319e42c5e96b4642ca598e924a9aa220e91964ec4f98f2e223c6793d5b4ca85d1721963a54d0e956c5352b1851d26f44789f19e4ec9e92b17256d791714a43e97d3120e94dd5911151c534b6abe2842846793217e8d846d2b3544c44790b35d41)
(k 8 27 0x889131322c4478e31aa2249593b2f2315352524f4749672364c4859712d6061ada8c9232fa5c4478d717d5048b8891722e274874a7a4bc8d88ca5630a858a0a0a2e2948dd54c2cabca8e0795b52513124662c2f5371b92462628fabe2e49e862a822be5051724a24a4350b15f3246e92b1c612564498a9e26e749650c5ad6948a0b1217282a9a11a1d2494c511142c4bd5f2ca38c42d2b15f5cc54db9098b0a59d2314f2dc4dcaf8dd18a9e885891b0aa398926a2624454104c941314c90dd41559)))))))
(br 137
(br 110
(k 1 1 0xc1)
(br 113
(k 2 2 0x45cc9)
(br 135
(k 5 29 0x26c8c96525a5244188f10e29c5c4b3162284688b917e2f44493726253c64846a1a5b49e93b2b641c62943)
(br 136
(k 7 22 0xdea883188b2f241cbb9514ec545730c953c628832ce12d2ce6588697e4c45986313124a2b45295951c17e3d98a5585790e16733d0b18e067956a888d35c4b4a898b2ea32cb5833d5120e2c4528c52b25850b4dc51cad9511928b8b48a30d142ccd8a78bf2cc6289b12d4dc9288350c22e4c55f47c216558b294316611cd684e97e494a899e20c4682cd29324ba8af8caaa2be9311255b457c33d514dc59c59ab61474d4b495153d19)
(k 8 28 0x5550b0c90949961568b8c90de234cf0cb4f445d6d0679968d8c51728c82b4a1aca838559950fa5b52515556433c9917a47c32c558a115a2345c9592fc58845c92abe5b4b996914a21c838b929242ca392935448531057c94a162fcc922e29c688b92622c45691b24a56c9e94f18a26ca88d543421a42d5f22e9d832c434ab2d646c2cc471463443799e29c628b90cb1a2564588ad2bc928a110610d33c588af14e22cd52762f45f91f2b62323244691f14e2fc3893527656c588bd45c98859a0e9689285588b1664c441a522f4d708d0de294cf8bd2a251cb694f10e584989212b24f45f91b15641d37)))))
(br 152
(br 140
(k 8 27 0x14a0af32c86a2223c4352916717f595430af33646c4d89d21e9b8888a55b430c8d8d137231c4d96111e5f91f0b4b0a5945c8871472a62ac61a5a2849089b26eaf811a5b8b9186968c713647c8782bd114355b0c30c92d22952d32a0c11a25b8c917226c83a1a4854f04a5434357508b87d13662ca3aca4355124604887113a4a48696e31c5f87d1462bc4d8d714f21e47c608c71ae6b4874449b9512ea19662ccd97717223c8f8a30e94ad17096a22a182dd532be2e46b8b326e2fd6d0b724c2dd232b42ca3a43791f17e545172469e891a821d24a555)
(br 110
(k 2 2 0x3050d)
(br 100
(k 6 22 0x8f38c16e869111822aca085511a4ec629964a41562fc9119650c4790f2824f4b30b704d32cad91b2824ecaf91721e2345f87930c45c87048ada8385a52917e504838c54ac38ca52a2484aa923)
(k 8 31 0x3451117209b1221445791f0b393658a2214d1e4619563544797e16e958af9ae19630d7514a29271896aa227638d231973a417e6892319629c6a92b1d22cc718ab1ae26d2112d2da21aa8a0e1565448f9230a9a9a5d4599612e64848d907292544afada9b857ca393b2dc2c4d11864ac35d2310d354478a526e3a4a491f27a5456911109b48d2504b49b1462bc618cb03a96e68a2235c638b92564947188f14a4848385f9aa1869ba8611f08d3446b8e3196194a79752ca49426d0d18229c598af0b72fc26e5f8c619730cab4444787927a6289ba5214d24635c3e90719638c52a2217e26ca192b36248c629072c247c47a5a3549b8ab1724a49e8e95042369193b2daaa846830d4d12645c5584e96e8882b4cb4a42e44da5a22e95868a4635c53d071c622253c968b929251ce92aa21a9e92511120e4b432cd51c61869292b50d0f10d162344aa93712626c5292328235c838c524a2cca1))))
(br 107
(k 8 32 0x23248a8e54c304c514757c4452f126374838878ab23218c6295f2d654d9513e0bd4648d8cb21e41ccf2165049182b491894a4a858a99214444954d13e0d2588e3085a1e95896a0e15686883866486a524851921e2329796129a23243d250d15244458333c2f48c94d504508618a319e5f8dd0a7a1e2a617a888a718619e658a311e8c88915330443d4d2822228f9071c615695885a1a3749109799e30c86a7abb854456a1629c4188f21e3043e8891a254c315490b153c4f829a87a16618bd1112fc43d430bd234b294111141c43d2b08d25a5086395f2a24a48d9712a62352f11138c4953d1baac84dca690d06f1268c8a121e8591f14f17a254ad8711534dca689f14618c868a6932132618830b32fc0c64498a29a688b8856aa6879410d115b495430bf47c15a55856a16234b10bf11a60a2237443432d1141d6d05989f2ac448a318241c5088317e53cb9)
(br 157
(k 8 33 0x3442fcaa88d962284a785b54d34444a1a57c9a89083298660868ad216d2fd410d12942dc869725650517a242648689492b62b4498c915645caca1e20a1361965b88b9868f94f2b64d4b88bd2ea584ac8c92429e88695f10d2fc569712d25846490f2b2504528689054d5110b94bc0cb1b50f31453488a460551863d92f4b4196888bd12d30d250a9a2274865847c8b04b4b726d1b09b27c5dcc72a68292525e8384448d9af41c4f9252be858dd14f1d29486590f2b6484c592f29e5644892310d41c9a93d10d246928a522e374cf)
(br 133
(k 6 19 0x35430d0f11e344cb14a504888659d22b262874a0e1d241c9190f2fe4bcb7041ca494325e5b8c916632d5918657c928ab2463a52121a24a67919)
(br 146
(k 6 24 0x9b82ac5a5192523043d95b31e5ac638b0a4217e46537444c30cb35443c9b25638c8f91b10f4345c8a10c548c44507)
(k 8 36 0xc8868a925c4a695141457d4110538c4f92f0dd4a432c8c8b943c0b932ca69411c68294a29a8b88c9d222e0b732c46d070cb34432c8d2524d451a0a4bcaf8e32a2315590ac9724346a91f2322346293514f0c627c58a0e45c648e348425a4a4af94d2ce50c8f996434628bf1c617e68a2208691b1564aca195926a5454f26e47cb595308341c6086317a3244c89f4148885c8b732c7187b17e59826e6599b0cb54cad8b11aa2348da9e3a43d92f15643cac92122e2fc4899e1075648fa46067a6a304cd88caa65a4a8921236324cb9373062d2a689aa3e294a493d2aa43caf85b4d1122294a49551554649e9510b1236b28a8a6e31c2f4a98d611154d35414ac832d351a2564a495529aa386590d26e21a828d517a5352902f96e28c6594d2c22fc879592a24dca39720b30b922c5388d26a545054bc32c4695f21e2649e94d25e2e46a9562324b4e910d16662a9e48c524e30f645cc3))))))))))
(br 150
(br 168
(br 81
(k 7 29 0x1962768591118a2f46488699e3a447c83a3a2628c865a0a1194ad4f10d0cb4ec5392323e3a4c312b20a6b88596619659c8392b14256c9887b1061143e845ccf2fc538b917a48c5894314f2d65991f0bf34433cd71d22b292a26256434dd11738c2f4568b31c62e44c4a11866d8e7)
(br 87
(k 7 29 0x354538ad43432d114ec9293117a3143151d0833a442c419662e43a49d90516e4ac8c865a1a2c462937284464589ae2164648291f57c42c68a462224748694f0cb4ec5e8b726229497919246314749562324444652521a23c838b32fc45c828b1222314c9085a224748c88f1061f4459432b64c45386597e2f4589231d2262628659ae26e838aca4a3445c850966898aa90738c21a469b61d26e8e7)
(br 69
(k 7 24 0x13110d30c6792516220e8589d9b6262748e316618636d1911e14a2c51d0b31061bc6289f35c35ca711d1ae5e86d8c528430c50cb7166354b911119e4649d8e914a36c919561968988291d166276898e30c31132ac71a461c632d370cb20e44c8ca565f8749ba1172846a92318638c678b720a42c978c51ba648e7)
(br 109
(k 3 7 0x2448892323e4c4928e7)
(br 115
(k 1 0 0x0)
(br 72
(k 7 27 0x22e6a8a726a4a48889914a6585ba3244c44c9d9532865043e8b724a6789f0b7344918e91132c42b4494b1262464508d10fa53c958a735c628899192f435c44ccf16e4749896614e2dca08b3132314c9088a3235c689250ab48c8690713e2ccbf0d7414434a190524653c9d886a62474649863744ac8e8d7222374e3)
(k 8 23 0x2ce898a709b0d26b8b32623542ad3b131276658b90b145c374599051f46488596e166374a510b09f4ec918e91234c48c86894a324c30cb21648c42d131ae2cc828224991aa204468b717a4144a88722e678dd2623242cc6e94a1122fca987b10d4ec6b9230c94c4529861886b923262374e30ab09930c1a48d1174c430ca51922fc6e86e9c621a2e5070b31562fd130898d71bc538450fa294598c517a38c688bf1ba4d89d9231c623c52a0a368618619ae2cca78619d21868c8c91ba2465f89d86a97235c598c932c35ce3107196464868b34c419e4d8558cf17e658d7166898aa17e19e4d8b313e20e2fc4188f15a44cd7126156658d50d54c432c55a761965c82e50b2dc648598dd2944142ad0b1d2464599231234c4528c930c35c6e92f2227189214d3748c88c91332c44d1120e3551d)))))))
(br 180
(br 133
(k 7 25 0x992b29b8b5a0e4bc689550c32cebb89ba4a292b68b99675045352322e23a535530b9322354838b11a29593513720aa18bb90d10f445610d74a446c35d1119641c50917464141525072a62ac9197f3164d4a696d2224a4979612aa172868d12865b84754124a444a992919e9d820ea4932142929171a22ac9da262866e8e7)
(br 140
(k 6 27 0xb28558bd54c5788114a57cb6837a5e2628697108695f14a8d8c3aa65c45790f17e2ad770a54a49e91f20e29e30ccf0cf252899490a545c508b911347444d2b1434d46d8e7)
(br 154
(k 4 12 0xb8832c62a762dd1128230c8f8dd1114a471905)
(br 161
(k 6 24 0x13115f46c46d4f14f1ae5e57717a504a693b27a21a928a1172354a490525248c48d1f0d738c6e8598a31c68382fc678d524688a2627638c9290d166958e7)
(k 8 31 0x4acb92465848f8af276c49291ce17a2b4bb92b1421f4599b64c4435171ba3a465c86a2225636d5b12b38c4ac748e31893751d19725641c8892324a186868889235544ecdb1ce628988e724656492a262362e4739a222e54c648cf05f91321e33d114ec738dd03f996748b91136246157f0e947c838a7a1a2763a4ca98917aaa8a7ace23a978898c317a24c86a9222e6a855a0a20a39d2b15b21ab08e30c518641c5c8cf36c41c30d611314447392f1ba3a430ca09b62b2868ad9c621a38cc92dc4ad2514f25656c38999226564749371c636c9896721a2264dd492aa4d8b38aca764947494925e45c989134f56d09ba9e2fc86889a92222ad89ea2e2465b8e71372cc8f851a5e22e61888a8e54ca68898a495b28e8e882ab26249d8e72524bc39d371495344ec89a228d88392528e47c3454925e45c6e8c514635cb395350429e5c843a7639cdb09b92546c6b91f25e2348392338d5f)))))
(br 195
(br 133
(k 7 29 0x1561ae9288d0f628c618d52ee26c51d0d22e1869786ba8248d5926a50c50d070cb4ec5052b0bd4644ec57d4344c35c588b326a4eca114112b4ecc90d12764ac4f94a2225048b96b2c259c9a94329a21a6792f21e48c8c8b32dc48c35d0726e44c678c34746e8e7)
(br 140
(k 6 22 0x2a6a794746c5853727a524b596d13616633d2926a41c8f92f23a4ac5c9170cf2525ac9588b14e4948ba2639c2e4db)
(br 98
(k 6 19 0x28232c898d72864bc838c314e2cc688ad2c20e930c2acd72465accb8ad0e92dc5e9131922cc9789ba0e8886196111144c6592f20e2b49594943448d2505e9726d8e7)
(br 91
(k 8 24 0x32e1666d9051ba45c434878e71ba2cc829614ac4a54714f38c36c8b97d23a6a4ca98b29221eb588bac25e4b3947186ad86d91d41c30c94aee22eac8558db4bc4745ac8ea5621a6d8e91ce3747192f10510d4ec888b31c629e6d871a5e262b08b5ab621c7388e99e3751b13b2b621ab0a2eb686e91d1c651cac9311d25dc83a461434149d91d1b64a4738829c610d46cbf8db44450d230e3246435171baaf8909292224344ed1b0cb2ccac8e323a33c7485cd4f2864ec95a0e21a46cdd0e31d259ca994348c3a486a2ec48474cb1a23746a9292b23a535)
(k 8 33 0x44c445312825fcb0867a0e374484658c33a44153d24a47c9788d93b0d14c446d0523e4f4949472461726b8dd13b24635d2525eaf84988f9863a4838dd2462366b8e2262186af8cf2924f48f94725e4a46ea1a14a57c919730e933c30c919734ec57cab1232bc2fd9727c0bf4ec4796723e3a4a691a8b88b91d19e43c978dd27a21a32cc3246a986193124a51c8896611f57c918c338c26e57d112fe23c568b915e6bca78591365249089313143c5e8d510d33c9e88d9c64a44c52325e19e38d0712321a92848d7725e5b4408a547c2fc91845a7689a8639c30ca988d0cb172434a9a762cc919b61b62da8395328e45c6e94d2464c4718b31ce958554a7937484948b328e54ca694129248c958a795e474738829861966d92f0898cf1325694312627c979472a645ca094d18647468a2229e44ce90e737535)))))
(br 72
(k 8 32 0x9f444a48bd23e19e2765f94d2925049795323e2946b888a460d52e51d08b28468abe4c46e86599215a54c9492323e33caa8d123474820e8d91f2fd0511b11a5e4c495527a5249891124a4ec74986166958949070d1434a492522613630c831054ac2fca111332c6e88d50c30c41cd7262718e70e911344482a6a12930c41d1d25e39c45d2310d2ac45ccb12319ea48bc9174442465353138c445351293a4b713b10d46c5e91f26a44ca492b1423a43a5231723747398a22e3a4628c3166444a188ba1a226838569ae2849289a9a22c25c8e74641fc5595b08b41ca4935256464978529322a6918e736c2ce83882a1a33c9192514224aa48a50c547441cc90d74a4554a18d122e4d49ba322d6495131ba39d0b)
(br 60
(k 8 28 0xcf17e162345230cf2cc2b4bd1111f44386794a2266488f92530c44d170d719645c5284698647ca788f4c46e8e91132524146b92f22e3250d0648bd1ba5fa3a28630cb908d262718e70c31726d832c9914e36c5992529a24a9188b22e2f4648c326255853c59937186284738db484828555134449791d1133a471a6a20a2e45e9530fa5348f88725e28c528868b936c989172463246e8458d117a324679663a426c86a2238c2e4528b130c4ac74a6a1c654cb58a99ba3a45593b1728e96e1b64c44751320e584748dd21a39cc514f12a2dc838b317219e6b91d262284738db4642b22aca69492566b8286589a2909290b943433d4116e0cb41d3b10729429a5ca3a1a28c88c986196166618d549449465a262268b8b59ba39d0b)
(br 87
(br 54
(k 7 26 0xe92562846191f25219682861a1a4645e8c90c33149186197e17e4986588ba1a4a4979192ac2f4b91ba276838e70ab35c32cb312316233c2954f1422ca988679a235c598e744c35c54c8799e2f46287d1922dc435590d74148e85b97215a498508c92cc618e742c5ac959c626a494af9191ce48cdb)
(br 42
(k 7 19 0x35c495111ce37443c5b9d2196869050b713635c9199e2528c8658c320a2e44150d25639c6ea861a252833ccb41c30cb313527a4a49b8d72b24c44eca72922328b9430cf53c33cd116639d130ac9a25ac5c91d282246928b31921a28988686599e8b89298639d0b09b16e25ead9c61ce434db)
(k 8 29 0x918ab1964a45e8929865249a8b91423249592f08d474738dd0cb47c4d4e913538c47c958e3222828979111ce3750d10511a38c91a0e0a156c959b622650c958c312a2e4738db1a249519092a7648c5f91316635c688e73142348c9311ba30c7392345c45c4752b18a48c32cdb25e3a46a83d8a523c444e30e33745c86a8e341cb709b16e32c9d867a0a2ac869131134944649316632444d170d52e44ecc31ce85819e89a2232c4694925e2628b86892b2dc4ad050cb54c48c89a5239c4986893b30c2f4678c33a420e8892f2524c46ea1a2cc57c919c62be4c4739b622626e888a1162504528b32a634471868a0a9a8928a523e414a792917235c6e90711124a8993525652473a86226196a192b24a3444a8a11b68c86b8951422dc284d11622f4569230d11a4a686894a47432cc50a10fa5c864966166618e742c49)))
(br 81
(k 8 37 0x19e48c3ea261928b889996196b388713e54ca6889a5620a6b8dd1132cc44c4d8c54c44ecb70dd16e5288997219e2dc898d142c2fc6788c9ae2dc528dd2ac3543e8a0a0e4bc889311173a453d190b135d1d11d24a7188f88fa0a4947490d1924648598622617e678cb14a35c35c899622f4374b71132cc4ad0515f2768b86597219644c6e92324a8582fd1314a374748d72ac374838b92be4ec41d4f1962cc8283791744c44c67a1629e8ca3a2462629d8cb14333c47ca526a3248c90b30c4748b9c6188b59191d221ca38632864dc8f8d114a4bc829070ee5344f9532564c45c85596e1622e45b8a118a5350b1ba1d29186a8a1162928748b91baa085c8d135c2fc6594e1921ae828832cc32c990bf22e3a4528dd1622cc838d74744dc4353b12548c858a530c494e31547383e8991ce48cdb)
(br 63
(br 42
(k 7 23 0x1112fc9b0d117a2fc888a72266b86796614e828929aa19e4c4cb0c78bd26c9594d10e4c43195318a9d86597214e8b8c90b916632c918e9222234438d12dc2e48394a1ae71833cd722e234648b717a4c85f8d725247c678959d244c6e87489b17e3e8e314a2cd1d1ce172494db0c51922c4718bf0cb2cc5e86923a2342ac9f0b12dc5c88e94a17e32c931251c66a8448bd11a2945893518aac8a79d239cc3)
(br 54
(k 7 31 0xdd1ae33c6a8c511d32c5f86591d21c8b8ab0ab19689853a7634438ca50ab23a294b30a11965c8a68d51c62e5251132463a46e8a717e2245089904e6a49586e97a15a6585e8fa3142ac9f2621962fc47a3a2cc5286597238c9b1ce196264db0d5262144ac86923a1dc8f87d1022f45c88910648c6286b22232c5589f0b12dc1ec930d129471871a6a1966d886a161a22ac739323a4c3)
(k 8 29 0x2c45e85d11e2343e8e914e21c568c51ae2e46e8b30bd42c3449f1590fa2545e99e14e8b8c90932625b8558a797e1025b88f22e27c6ba3a23a2dc9a9c62262ac7194a17a196678b71923745293239c39c4c9b61ce4144c8ab11a42c918b70bf16e4984997216e1a24c93e26247ca510538c32c718bf35445ce90b336cc306aa2641c4690512642c349230cb1bc44d171a221c4f8990bd08326cd70bf1f41f4b7262374648568811d23748c88911a2f44389f12a324598b733c2cc6e94a1ae718588628e92dc5c8658b92ac45c3e97e196898a50a138c59a3a39c32c1323e93129c5883e8ca234558559d21325b8659721624985b94a39cc30c31c62cc5092536c31)))
(br 115
(k 1 0 0x0)
(br 54
(k 6 23 0x8d20a4346d8e91c63145e8d715a29c30c4acd72ac14e9d8c327c33d190fa2323a51d0b72e42ad1310523c314588b328421a35d0522645c8e8b929a494629192fc3a4dd12323216e868e318a374c9)
(br 42
(k 7 24 0x658444a52dc6d94d17a2cc30c7b112162508e304f9866b86d8c333c62861a321b6918b694318a465310b114241452a3a1968986787b14e2cc959232263a4529561c62dc6b91923c494918628cb41c8691915a54c3d91712644c618408b107b30cab10716e5984d972162988e32fc44c599052164bc4f8cf0cb434234e32822645b99216e3a4dd)
(k 8 22 0x16e42c618b308d21c8c8ab0cb44c32c1a49913e2b4839ae22642c8b87d1263544f8e31b632c618ada762dc7b08d27635c234bd0fa21ccf0bf226918468b122245c50913172988839132323a4988b920a1ae508e319e1423a4719628e8468b72462ac6794a18632c598b719e21c528e3324474749ba15a23e619251d22624d90d0b742c718569b617a6b8a7061a1a5984aa3214e2dcb92261962e4628d728417a33cd71062b45b8d522e4ac919131d22946d9560de478889230a135c444c30c3314a785e96e20e5c888a3a52451d1908d4c435488a6a15630c5c88f45c234e32fc254508a711e3549181ecab44c678e3282294a68993244343a51d37419))))))))))))
(br 144
(br 168
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 195
(k 8 25 0x15526e47c6891921a41c25655a161aa42c438cb284598e30cb1866b835cc313744c859234441865f91d0cb4ec30d2316638d050a1216216559132c22fcaa891a6e4342944688597a8c8929550869869b90b282294748d74444ace30234c34ec858d723a48c71a0a3f89192f2326d88593b10b30c4dd132c253427ce31626488c9231862ac888cf18a434598db058d1f4ecca92f19e2dc5e9171665648592320e82882a3a19e2e465058a6e898e3141246284d711326a41c9792325638c4f8b71862ccc909da264ac8b8d12324145c97e6088c8cf24627caf8bfa6219e57d3b09b956a788c91e47c51c55a0a21648c8991f2566b8899414742e48e8e34bc2cc7199209b32c8997e638859171174c454d191ae44c4ec509234dc4c54d1374344ec33ccb10b35d051132828e82b4ab18632c5b9071aa4acbf1131c648c4f8cf25e2dc6190b3248b)
(br 30
(k 8 20 0x2464dc48c8999e464988679ae2cc718db13e23a38c5b99219235cc311947c44c91865a2e4348388ba3a4645992b1c65f88f8b320e5346d8d71c6474648bd232828918b9186464989131112cc41d1d0a135c4ec94a1a1a22be8b89ba7648c9597e24671856c3553b1368f84aa4642c8c8e3414186829b62164ac619923f86893d24a41c8b8a12564c46a8e31b642c5649d8ab50413291a3a2264dc469412462dcc90c930c2fd0d06194a166648bd17e435190c31922945f8ab11a16d4353b2462f46d91d414c1)
(br 225
(br 96
(k 8 21 0x9d9411a245c5292515f26e5c85c91e1d24746b93e1062acc30cb1b68f9552622628c88c90553c48d1311d18644cc90c91c6474828d12465f88b8bf0cf41c888679962cc5e8d511d38c53d2b1b624a3a489a162824ec899921926188ea1a2625f51916d23236c6b92f20e4750506442c898b91ae24a5f95511353c2fd310e320c868888cf4dc5051911930c23e8690b2c24bc598bf24641c8c97d29a2f4a78d723a8288987d17a534a08e3186648aa27647c8e90d12336c718829ae21aa79552324c48988c865a2638c4f923186648898e325648cbf10d28648c4d8b3226494958e34dc6d)
(k 8 22 0xb58db1861968b94120e2262fd1d0bf35c4750b0bf43414a658d723a38d0512b2164c489aaa26e226929071422aca08db12345c4dd0d11342c4348e8d717a38d0511313d4dc839172e650448d1d2aa20e6b88ea1a2b2858a093720c4ec6d91d1ae38c5ea0a0c8679411a22e48b8a50d72ac929551174c4898828d12fc474a08db23438c9b94e2462fc538d730c4911f08d4ec6b8b910b2844197f2aa246988ab25644c474958c322638cbf13720a4785591d1ae30d2f154a30bd1135946b90521a8c88b9112864ec529070d55049b92920a4bc7189d90530d4f11d0a323a898c320e6488390b24a2fc8893713744caa895895956a78988a0a46284d718621620e899924345f46b9311b643519091a0e4ec6d8e3414c7))
(br 54
(k 7 18 0xa7a0a48c988db1c61426b91315f26e33c828d520e4349597e17e20ea09054742fc91aaa18619617a9da0a2ac2fd2b143444aa93122638c3a461a4617e38c688e945c2acdb1fc35c2f5132628c84750723238c898c332450c508414a14eca0882a461864dcab0fa2e42ac650cb18a3448d2aa22e98898a321866482ad1714e2c46b8d124a38c8fa262625249190d1c62e51d11909b1c6899531ae27c5c8b32fcc1)
(br 42
(k 7 27 0x26a5f4ac94d2e650c9e8b32b654c9892f25230c7193b0e32764c51720e4ac6d874a162264c4a696d282648889414744745ad1322e534ac93127636c30d0b113325230d51134dd0d0bd192205190d727613b5b50d29a48c6d95923a38d05)
(br 12
(k 8 20 0x748c318a41c599591b644c718898e32fc53d5512b20a284d70d746421a6a8812325c86d90d23244d310b6a824149a8e318a8e8508b92765046b96d2aa1ae8c89591953c8e8afa2611a8f86d8d11ae29c918e31428286d91e11144c598c31c635c8286aa9e54c9d90d1131c68e86aa565f91620e5048b9291564647186096e25e6199218611a899192824ec5053d29a23286850a3a2b24ed0512325620ca191311e284d70b31c6648898e315a494838d50d532c598d11725f98e28641c9b93d1922628c96d29a43444d551234749288ea8228253caa9132322f49b97223a828828e32566b8468ab23e35c649860a744c5e8b71664ac465231c635c48c4d53b30c44cd12fca3)
(k 7 22 0x16b48c2f4ab16e3549d8e923e47448d071132845992b11738c4dd0d1b62268586a86b93242c50886a3a2945ea0a20a8c85ad23276284444cb1112ac958899c626e8690b0bd4646d848d3b12335c8e8e34147f09e94344c838c33242fc918a1a2e38c838a12822828e89dabe4ac6d88ea1630c44cc90cf4343251913721a4ec6d8e3414c7)))))))))
(br 177
(br 135
(br 99
(k 6 19 0x658931062ac6b8c50e753c32c9a96629c9286592b13e29c7392526c8c91710d30c45c958e7226a186594357c24a6b86ba462949d88722e33c8e8dd1864650b14f1866d8e3)
(br 78
(k 8 25 0x5e4a084c99e17a6b82f4d74945283897216635ca70994ec495310b72a644c6b925222a78829252fc2fd171ce2766d8e30cb1111664c51f24a35c8c96b24642c6d8e330c2cc5f91126225248c85986464628b91ce688568b321a53c46d0722648c988539ae3745886f09933c5c86b8cb26a3144f8b3222928829252fc375170cb1664c45c8d73447388f8cb1ae4349892516e23e6a91912542c9198638c4c4619b612832c74a3a4d45691921a1968989b1ba35c5888e8de2826785397217a33c599114943545397e2328b8658bf1ae688e70ab09899635c5fa362f44151f16e4446a9250cb5ac8c923216618e30c322e6d86227635c5889f2b21ae504cf06f2dc29cb92621aa35c5991149429c9297e1ae2cc5f9a21662ac9d9131d24c485a3a17e8b8e70b92626d8e306b81c9965045e8bf46c4151f1aa494888b718a464b5892a1636c918e330c3d)
(k 8 26 0x19e2fc599192862945c88d8cf1923743796b2762344c84b0f62fc859231561326596e1728b85f8cb10e2949310b24615a678c51664c49b15b24657ca98c517220c5391316632cd715f2864445b93518a3446b8a526245c9291921648cc31ce07d2e4619b638c2dc958b91662f45f8cf13b3a46e9311ce35c136afa2617e2dcc30c31ce48c4d98a38c30cdb24a166444618e326235c898e750c48c748e31b68b8618d11ce226678bf18a474918db1ba38d350db1ce8c83d92311245c678c324a3a48e8dd42c79)))
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 60
(k 7 25 0x4d4469251ae50c958e92822265f91f20e226508e30bf1c4285890e917e5b85b8c93146882ad1319e47c71a2e1d22fcc31b611e324284d722e434898cb18633d0b0cf1ae4ac8992f29a4d47493b26230c6d85fa2e9184c835c9b34435cc719636c9d8a51c619e42cc30e34744389789928230c7196e2f44ec6891a1c68b861a6a828828cb1565fc9592325e2e45689b20e23c8589ba2622e5f8828ab26a44c9b9530934ad4f1134c44d4db27a43519)
(br 30
(br 78
(k 7 17 0x7f32c598e318a1566b886855a6e619430a72dc30d190fa22e5549191911d41c9d90d2fc44c658c314e2947199217a5c82ac4186a97e6188ca2e50429e86a3a162468a093617e9a8e341426232cd51d24346288d1620ea5c8e31122ac6b8d116636ca1)
(br 99
(k 6 20 0x9e91d2764c45388d12f4ac445370ab44c4454f1861569291723e1ae44c41a322464454d1114343548e8e32fc29e8390d23e4646188592b35c5f84a95625e5993517a36c71a0a2864ac9193b2162acc9)
(k 8 22 0x19223a5f8b71c630c918db0c944426461956226858afa4a2868b82e5071d238d410c535c4f46185e9724dc6b90d46435c5b8589a22e4528cb16636c6785ca0e17242c5ba3a38d0508b97e4747494120e48c5b92b1c635c28455a164ec2fcc30b31354dd110ab17e29c3d92b2168685b89b98642cb09351c645cc911721644c5990d4646d84a8599723543547d112256528ab0bf2342e45250d47432c8c9921862dc991192f44d52312345c4ecdb1c6828fe216354929552624dc918c321a45c598e305f36c45ccf08d156554a78a123229c598cb44c2dc8f0a135c8f88e92321a45c8c97e286434344618da1064c8ab28235432c9d91a19e3286897e5648b85ca3a2f50511123a4ec5088d1134d48592316e2fc71917324c1)))
(k 8 26 0xa194249441d592924f46b91126e4d5410be33c3149a895a1691848ccf44c45c8e91357c45d31055a6e61861913216aa8c294120e57ca1a9e18653c898d717a4351908ba3236c8f23e0ab45c4989f16e56ca994d2e64dca091d2324ac6193b0d541c868b31c635cbf06b92326c4350b2b247c3e8cb1aa2cc9d8bd1c62da6d85990e196528ac93b2ac41c9d96e1ae2cc6da3245c5048c8b71c636c8589930c30c32d1f25648c838db1c64685c8a0a0e4346193747430c658a69a29aa0a23a19e8996b2822dc5f895a7638c9189b96d27632c9a9292824c4444e324642cc311945cc9))))))
(br 192
(br 60
(k 8 29 0x35d4328210d26e56d114ec9593d09b4a49791702b28ba9aa18b32b638cc310e2942ccb90d52be4bc5990d2846d88d9132564f49d8db48c31c588d717a8289e9131d22fc9b84ca0a48c6b95622e5944d95f1b69888990d14e294c90d522244c718e947450430ca6a3e4ac414db1c647474895a8612341d3d15f2ac4bd0d0b31b64bc95911246624a188f97e3a4678a6ab241c2fd1d06da9e868bd43c564988db5546496e22641c6d8b9286628678a1a4654ca78871234dc33d0f0d2186a691f0c34c4528618cb36c6285f9c62768292f19250444d1d4d4738342aaa0a17a9a91306a504529611133a4928ad21a36c73a3214209b43c8e98e1f49188d20a224b58b71aa32c494b90b13444ad3b11d2946788e9d243464913067a268c86591345c2b292986858dd)
(br 135
(br 63
(br 48
(k 8 24 0x11329e4446d867a824142888714a2346486f13216e8e85fa2e226538e71c61c632c599ae0a629c38895196264558d52d648c5e8db1c642cc30528812524148c90d2e48e8cf1623146485997e23433c6892344c738599ae1d236c5f8d720a234bd1c62222ac6a87b192264b58a523248c5e8db1c642cc30ac36c6593d16632457cc313d18641cb70e926a469050b72aa56474a9a2862be9da1a1322b45989b2262e56d1131ce628c88ad27a434688e74c439c89a321d23147197a186858568bd21a6b8618cb16626c558e921638c8ba3a1e86794117e2dc658ab09b29c27cc30a728259859a9e20e52873a6222635c9ea4a24a4c4958a51d24754d1c618639c678c915a8686192536c42c618db1c64ec8ea2e2a8dd)
(k 8 28 0xab16e2e4084a504d2042e4bf1122c44943795a07d2b4651ce32429c3e87520a2c4648d71325086590527a42cd10a10b32e4838cf18a22456a1a17e5348995b14a4c47191a0a2194468bf20a36c628e31925e85b8a71d22fc71a2e24626c558cb2225349a93127644c8b8e31d242d1d1ba1a253c86865a0a5b44d8650a5162988a11294f44398926a1a24c8bd0e33148c90b10b2b442c3d8cf0d12945e9231d29d8618cf16648c2c50b1426b8948e319e2464d8b344c7388693b1c6648738cb17e264568db22638c7491a37439c618d70cb2dc5f95316645c7190b4743d))
(k 8 22 0x12b16e44c62935246226a195f14d24a85859a9e13b2945c8d72264c48399625e4446a9861923546b8e72162166185c88f94a44d3b17727630c7b0c31ce9888990b4743a4568d1186918dd0942dc4689b2e650c5289316657c34492a16166a788587b2624746b91320e6588592330c3d06588fa764bcb71ae29c929232862766185b956286898a192324a30d350829962ad5f0cb3144944eccb2828587390b464550cb1d2434838d711d44c598389074ac6291928639c6e855a462861a261a6a28648d5f16b13250c92a163088c90b2463a5171c629e30cdb))
(br 110
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 195
(br 130
(k 5 18 0xb6835d1f30c6d8a0a0e54c4ad0b22e2cc6792328e4bc71867a6e16648ca096d1b632d190e34a453d35)
(br 78
(k 8 25 0x13b42c8992316e11aa186dabe29e8c91f0d516638c6b8db28442cb908999e4dc8e889a2e464958e32fc16e508ab2462764f889a3e4bc48c8c8d2226378508fa26a5051d0b72e4226658c31c62e48c8d71365f85589aa46594a69555643a48c94a22e464898e316643531094474688cf1ae4349b853a262828c88f29e47c4c5550d72464dc6d9422e45049d8a12625cc47888aaa4dc4d8ad96e2e46b9191c64acbf13c4dc628b30ab35caf90d24a29c688869861668c87d14325626c9b88d23a35cb997e1354945893d2a65348f9072561f49790b11a344a08a511353c6b8db5542fcb90d11aa4ec6b8b928422e6190d14222e6aa621e88988ba624bc44ccf29a4ac7192310b41c32ca50d52c4c9)
(br 81
(k 6 14 0x6752313b4f4a691914d4c45e94f12330c8686294f14e30cc91411864ac91a3a18621a6493d13646491891a6a9b8989191134d44d93b26e41c8e8b31c64acbf)
(k 8 24 0x1c62ac67888a6e35caf90d1314644ad5522647c2ad4f11e16632c6890d162464918db2844dc8d9652ee54c9d94929a4f48e9171174c438d1f256286868b717226c8c9072fc50c6185f9962cc9a92321633c5b91914a64826cac941186464284d70ab21648c7190d22e8e86591d1862ac5c91914e26cbf11726a30c919191669887a17e45c6792520e0fa5ccaa87a48c5c92b1b615636ca50db26c5650b11d2aa8681ea3217e07b2ac3d22e4ac5c8c516642c8c8e3246898889232324a4d704c48c6b8bf18a2f4598e31865342dc618bf45c29c65a2236c45c65867a222cc858a51865589b9194345511d1964645092b11e3544c90726a294c91fc4d49b92b1b630c858bd12f48c44ccf2be16e30c98a3223230c988e92344454d21a18648c748cf47438c619921b68f8659132fcc7))))
(br 30
(br 81
(k 7 24 0x989551b64dc918e91c64ac83874a1643433d1915524617e6788d29e22494937132344748b918a42c838b11c62cc86a261132645385fa2e38ca694110b30cc90c31962ac959ae123142a092f0b31f48b93117e30c7190d4743448594f19629a5c92319e2cc838d71c647505)
(k 8 24 0x5650b35c434c316e1568e8d11721564199710d216b694318a20a8c855a62186264628d123433c91a2622e4444449b1112cc9d92317229c839311ae38c95886a3a5f845d312762249b9231c61aa538db1ae2e4a10659864d4918bd19e2fc55865a2638c50855962648618cb10d2dc32c6a94214259886a32246988e31b62466b889889a4a45ca990d09b4ec4686aa62284c89731ae29a8e9071c648c5c88ba324acbf07d24645c618a513b51c5b53705cadaa08bd10d234505190c34bc4ed350bf47505088a1a41c858a126e23c6a8cb14a4c4a791725614a8c9923f8958e321a16633c64a262e46d8c30c923a8585b9a21d22fd1710b19e4dcaf91711311aa18c917e9186d8bd0c94c46b90d46453425652a7636c678e32462f46a91d414c7))
(br 78
(k 8 22 0x20a4d438c8d13665cb68d12863145dd1912f4c45c88ca2620a8f86d8b72845cc828db23c414a18e3226a78658cf16e48cc909b24645c3287d2622dc5389f2a620e6a905172276618d725638c4351d2fc2946291920e26c6b9290d64144f8e31132ac958db20c2468b9112aa4ac2853716e142a085ba0e22e48c71a862264dcc50a135c4dd0d1231d244d0b0e318a4f4a19352764c48999217e2269a8d7464156888e325e45c9591953c53c22d0729a1bc508a4a5e1f4478991aa47488a0a1285e8c527645c434cf1a230c5dd191234c43a4a51052e438d3710523241891a2621a4c4619131c6648918e318647c988d715a41c8c86891744c5c97e1c62dc8f89f1b62946191a25644c9b92f1c635c598c353c4f)
(br 81
(k 7 22 0x5f889a464ac2fd0717236c61861956222a0844d2345c86861a1629444c6199212b41c868e92268e8859230a1474619351b638d0509b35c2f43e8b926235d1909909519ebe85f8952846489198627c4791f0c953c50d9114f55426d4125e1925285b9351964acab0d124a45c6da622461aa5f8ab1125c85089b35c2fc649311ae8c89d90d0bf474619351b638c8c8d741455)
(br 69
(k 7 19 0x8593b10748c748db1c61c66184fafe0de4784ad0547c30c4153b53c4344ad055544acd714f46448c50a6244c4c46a93b2aa4144f8e319e30c354618e348cbf12320a20a9a8c518646438d2527a18686a6e21a1aa898bd14e4ac5b92f232294c9)
(k 8 19 0x1772624ec9b91911944c5051f0a52e448d1d1552be4648e9232fc38c8399215644c9792b23230d4f1592762342954d17a3548891d41432ca192b1c61922ad0b1b6192898c30a12164bc6198f2be45c648bf48c2fc584c91ae8c85591325e4ac8c8c353c23e6590725e38c5c8979ae1869a919222828321b624685917276444468bf0a14dc6189197344c50c838e924a8c88ca1a19635c4ed0d26e47c6d8e314f4643451126a82889882a563a4929352625349e92328222646aaa2163545b899324550c32b22ac38c9b25620e5285291e47c4ad4f0e35ccaa891a6229e89889a3210614a5097224645c4d97e11e44c888bd1c6464618cb35c4ec528c332461))))))))))
(br 135
(br 99
(k 8 24 0x6586594a3a46b86aa5626c6792320e3146e8739662863147391944c5649d8dd42c44c9590b4945cc4c8b6a564bc35cab14e44ca1865a2e48c50c89a6a1a2618838e923e45c5387113626a898c31bab588898a2b6136a18b357c5649d8dd42c2b456cbd282445250942e44c8a518629c9795326a2ac6b9190ab4ac3886593631439cb31072863147391944c1aaa192357c4acac8dd42c44c9590b4944906aa565cc5991311350c29489b1221c3a51d1ae54c2e4b698648c50c91abe1a29a8c512b17250c92a16374611c629e30cdb)
(br 63
(br 78
(k 8 31 0x4c86f17a314588c913e2dc5f9171ba2944c4db1ce19e598e313525e4448b9972524ec738a52d648c858e31b66185b8a7166294388a11d22b45c9131ae36c6e8fa17e314568a11622e4739a20d22ac3e8a50ca26c4d51d06f2e453c5bb221d2858a19ae3141942acc3276534b08ad1725256d0919ae42d551231aa55492a262aa295310d119638c4991a39c2ac3e86f16e2e468942186648dd0c9464310c326245c678b726e2ac9291921a4bcad88718a4ac9190712344c748db13b2e45650b0b713230c859350de45d1d0d52b4232618a524c2fc204cb2622846d936374738e30cf21630c9291935c4f)
(br 54
(k 7 27 0x2ac6185254d4eca396724635ca795b0ab19e8986793e31e44c8894124a4bc6e9071ae53cad92356447c9daa60ec2828d92925e62c658ad24a4449a9662ce27ca98a51052cd43232232858558cb19e2cc8591913e3749b0cf0a72ac6e8a125e48c5989f17e3b8858c519250c658bf4ac2ad171ce38c2e4db0bf09b32c4688714a35c558db0cb30c649171ba38c93)
(br 48
(k 8 26 0x678b918a444a991713e21c598c914a2dc6d8e71c60a68bd0de8f91919e8d89924638c6d8ab30c4ed0b07111e32c678ad35c4146d913166276a191918a39d0d0cb16e3a4a98d722e4d47190b4742c45984198648c958619b6186468e31ce28e48cbf14d09932c679231d236c558ad2dc23474a16186648988c94642348e8a54d42b45992317229473a2613629c4c8ad13e294598ab11a38c6497a0d7444738db3142b11113d4ec9892321644c30cd517a38c748d710d26432c6a8e32345686796d14a4c49a97915a4f4d10c91322954d082a7638c9aa9e26a445250cb1862e43e8a520e48c71ad61d25345089927a3545288d50430cdb05f8e313261a2e19644c9198916e3a48b8e32164d51d0c435c658ab2764c45c8a197e2348c93518a2dc648a51ce38c6d84f8a523248ca98658c638c598ab21636cc30a120a434988e710e4f4d10bf1c63a468a2e248dd)
(k 7 22 0x15926244c628c91ae3743445289f15624ccf1252fc918bb8cf29e19e6ba8224632c8993220e2fc6b8cf47442d171ce36c718539111aa32c4c86894a196b58bd1ae4945591924636c7190b30c2224d90b0b344c6a89f11a2b2558558cf4ec35d4f14a20e2ccb71354c46482cccb2828e852a2e39c7185c9b621a4c4738c52223544dcab0b333c33d6b1ae4948c9231b638c8598637431))))
(br 24
(k 6 29 0x10d1922c45699710e494a795f17217e6193125e2ac26d2b0c32625991312f276a18d71ce24a4c4474bf4d42fcc50ab1d230d231c61866d830d43131234718b745c35c92a1637432519)
(br 39
(k 7 27 0xbf19660ca18d710e48c4f9531352862dc9196b30c2dc6f0652225987b1054ac718db0e9136504919314ec1bd0b06f16e4942891710e2641c8c32ac30c558652625548c8c623250d1310b26a464c90b90fa4c438cc9314738a08a70e22b48b9251a2508dd093222344748dd1ce38c8d)
(k 8 25 0x29c988d11325044f86894a2e48e94f0cb24c53c5c9791ba5b86292b1bc4bc9497312542c9d89f2223549198627626c8c891a264746ead61ba4647494345c738e30c336c26a51d1306330cb994325e226ad9230cf0cb30c6eabe136598a19ae4ac738a192f1662ac4c52b2463a46e96e0de30c688cf29e37473a760e92ac5f8d70e2a98e30b736c38c6d93b1ba39c5c98a0cb50c5b8dd1c68b8be9351928c86b9252328582619e2b4588bf1664bca18b924615650c8692330c14e658d119e37430d531d29d85e92535c958e709f1664ac569232a626c7486f25e2ac6e96e38c2e4db0dd2223243e8e71726283254311a2dc6e8e345c44c738d746435c7491942c25)))))
(br 195
(k 8 29 0x2225549897d31229e9a823abe36c3a4af98638c2be3f8e313653883ae61c430cb724a3441c66492f1b6628b923e11d285411ae26e35c4dd1d2622be8f95528241ca98b6a5650c7197e0ada2646d5f19623cd798f2d653450d1f25e4ecb995319e2dc6d8e910e38c8ea2e22e24a35c74a828584c8db0cf142a08c326245c748e31929184d4918a744cb294f1ae4351904e96d35c558ca85fa866186ba162765b86b8ba2924386b97a2942cc838a7a5636c859232763045f45d1565c863ca7a7648c8b95f2824bc8f8e35344342649b2824a4688498d21f4ce8872aa23c919071c62f48d10d28e5645e5412528e8b0941464465354146e8e7)
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 210
(br 54
(k 7 21 0xdb16e20e44c598c319e5f92f1ae1ae36cab0d54348585b8d11862f45291d4144d45c9051028c8588cb16630c5b8899422945c86795635c628db0c544457d0d2161a2505190b11422942091923a828fe11a17e3f88998a42c678b710e4645290732423a6788e97e45ca194117227c958b316e3142e50b1c636c42cc31ae21645c839131329189891346453c508412b23445291d414c1)
(br 48
(k 7 18 0x5c86d8fe1728591108d1d223e888b92166185fa1a28248c870948fe3e8868e947448c354598cf12a3445c97e89919119226528658e32e655457d132323148693716636ca10bf2462ac8c9ae0bf44c8e9111c645ca08a520e464c910b24635c8e9311862e435ca10e31362e4bf13718636c85a1a26244d190c31c641cc931c504618a791925e264889072fa5283e92311a9d8bd1c6222434d706194a2dc6b8cf2464bc948e347505)
(br 12
(k 8 21 0x45c918e320e36c658cf0cf4649d8d115f26e508afa260a54648f0db47c2e4b6855a3a35c5e8d10c32342853b414204448b111a27a4a8e318a18a88871a4a32c6888e835162494a10d52b4bf07b14148c468a114f46448d171a214132cc311947c504a70ab27c4ac4351d1ae4ed0511923c2328b8b92463146b8b31a223a8390d24a4447197e51832c918d5132314858b31c6898b112f1c642c9d8a72b26194111d294839921aa474588bd13532445ca50cb5045b52b1662dc5c8d7186314718db11d2e6858718e91ae2fc6287d25e325230a794a2b486a3211d2945e88d414c1)
(k 8 23 0x2fc869551173246190b28235c35ca08c31722b52313126a8c8528bd11a828a085b93230c8b8e31d28e89b8af94212a9183547d2fc6299d0e92f42e4150d517e48c4a9171942f51114153438c5d1172465689b8bf2463443eaaa1964746191a1422ad0d21612f246618873241d5190d514a17e5e8752fa18646886a3a36c71a0a3f8629352be1aa5f9232162268b8618d110b35d4123220e4346b91926a5346a88d4144346a92f222504838e9474c705090b26e45c67a26192aa8b693730c3a4a529a26ebe89b90e29ea08a08fa1566b8b914122e30d2309e9928c81f4869721a41688726a1d45e8d711a828a791320e11a4c8e924645c45d41474a3))))
(k 7 21 0x3549b8c923e41caa9432524bc444c32562be55874a82314718db14124a5ad0b0711568b8748db21645c9891327691861965131324a78d721a36d1913b3125dcaf856cc347c2b295a0e45c9789592f18653c8f92935c32c8591719ea18a792b4dc9a9230d70d730d191b638d05)))))))))
(br 141
(br 180
(br 98
(k 7 20 0x10b0d72645b89b99641c474c922637444485a3211d2dc8c8d71ba3e88e8a724a5f8e31112466d88792317a0f65f90b0511e4264b723221e35c5b8992461ec2f8bd1c626a4188891917a5f93a0be2225fa761d25c8888bf0f22225594e137434a095527648c9a9592166498622238c444d721a17a2dc859234644453b0e92e4508919b61b68391313b21a21a6192f28242c919924588891f1d22b49e91920e4344d85ba161f46b8a1226688e7)
(br 133
(k 7 29 0x1425acb39ae56cac95f2a650cbb9632ca2945b9551a223a838e720a4d46e8e92324a43a433c6aab2534b092911d5248693523239d251414bc0e22ac528c11329b92313e23482859a323247498618f33c748c31ce54c45a7624a50d17)
(br 140
(k 7 21 0x5b8cb14f12957ca996d1ae29e35d2f2b651cc314f1165b4a493533c9b8a19352da35cad95f17e4dc5692f44425e6195f0ea5849b88d2928685dcd726c29e5b8c3286346c696d14343caf92f26e2e49ea620c34152324a41c4f4aa96525635c5c88711629c92a261866d8e7)
(br 91
(k 7 30 0x6a85595f474538ad29a4bc65d2b28e6244d84ca824ec528b699710753caf8a51862b453d3132c434cf131374aa86aa4650cb0895a524d46891f1ce256174a68c11a245cb387d0b11828e8b30e257cb89232522ac50d0d25e47c4f4a0852996618ada6a302504dd4142be29e6189b09b29e5950f4c4244a528226a4a43e94141443848956564a392f23a48d1108393a27c5688f0a12cc5588b2466d8e3)
(br 115
(k 1 0 0x0)
(br 154
(k 6 30 0x24a658b1186af9772ce5544950f11151ca9861a3e4dc344b30cb21c4449b11e17e4f86894a166226444ab33c9584f51736a27ca69612aa33cc925e23e949231c62f416d30c588a52824bc71a3e4ad050c33a44c4dd)
(k 8 33 0x19e20e44c67867a7651c9babe2345e8c31c68e9611a247c7489b9311869196512536c57d170c344426d5509b2bea68678e94f46e8344a497929a1c4aca76474479552225c48b96719e2ac5995b28e38c6e9234142cc748e34bc17e11e6789b9968e91317223a6a9172aa47cc49050c311a978db27a868ad88d087abe618839921963888b9721868297322626e4bc599c61664d8dd2464f44dc6490522e54c9192f226678c60cf4dca997729e156979131423749e90524a6b8828989962824d92f1b695853d131a238c8f9052463246ea5220a4a405fae28f831a626189b17a5051112633c6a891a4a4ac29c648cf17e2c44f832d0d4445e90514a4ac56a2e1ae83894a2622e508889c637543)))))))
(br 186
(br 135
(br 78
(k 7 26 0xb716633c748d526a3746286b82acb116667a4a20c64886885a4a53cb88a72566584a46a9962cd31059a3e88826c7d12b32c8c8ab2fc16e868dd45c32c2950724a42c8c8e91ba1bc931ce38c244db15311153ca08cf17257ca49472864f42ce8fa6e4146d90b25e35c26e86a3a48c9285896b1064c86591f0f6948d51c639cc307b19e26c598a11ba4f47490d17239cd1)
(br 72
(k 7 27 0x32e23a869612b25546d8e717a4149192f1076244355b2a61ce4bd2b13149445c8e9534f44748288ea6257c35d2f037a3e39c9b11d53c505252b61369e8c55b4312a0a8e15f0a55b51f1c63a5110c519e32c6190d28e9b8718d11d24aca493d24a9485051f20a474958ad2269a8a09251a229a32d0d1c644c73a862626e86792f22236c5c8e721a8c8494d72b24148e93b1d23750b)
(br 54
(k 6 20 0x6e93b21a4d8d514a21c898e90e9524948658dd2dc2c4d713724a8586ba3211942cb91ce12a32c4c91126a42c628b90a72dc4384693e24c6a98638c30cdb)
(br 48
(k 8 29 0x2544c8b130c4d86894a1f494846a322e48988ba7a35c7488591126a4a50515a0fa9286b87b125314898e315a294748c92f430c8b8db1ae39d0d0cb16e42c889351c63a51d08d12953436d3d1d229a315110c51c69a89ea2619e4d8d71410d72350515a0fa928619592763a4948e314a44cbd16122e36c6b8e743430c738d719e20e5b90b22e4449a8e31d28e85623a30c2854125242c748cf17e444588538ba5f46489912a50c9e9190ab16e1f48b89f14a38c8d0d723236c7398a2524f4d10cf0fa928ad15f1b650c628e72328685f9051562345b8ad1d2324bd0619a238c67a6a1888291118a5f49490b33a2842851926a4f44f51315a0fa9285893b19e2e47393622636c748e32f44ac9293115a4f4d712f2863148c8e74344c435d4122e42c9493522238c74a3a248dd)
(k 7 18 0x928d11d24646483ea221325286587d14a54c4fa3a19233c6f0b91565b88e89b4348b8678bf24c7384a899156106468b914a2dc264870e224c2dc9f10d354c30b71d2324598929132fc2dc859721360de5e9ae31e2dc6a967256324cb1ce1721724a89f1325ac4952312639c414a50cb354c30c47183e841986294db)))))
(br 115
(k 1 0 0x0)
(br 110
(k 4 15 0x20a5f8bd18a29c67953276554a191f22642c74961)
(br 195
(br 72
(k 7 27 0xc927645d5f2ca475312fa29e50464aaa2da959492a651cc4871a5e1429b88ba7a2269a867935494474a093726c23e8890d1b662892a862aa5348394325e57c2ad4142c9488e9251d238c97a4616e4a453cc31b62e4918d72168c8619590a697e284af9234ec6b9290d74648889da6a2945b51d1b638d05)
(br 78
(k 7 29 0xcf17a5249e8ad0f62cc498b72561aa8388714a494554ab1c63a4978db17245c36c5589b19e3a5230ab42c94898865a3a30cc911d35c26e5f90b22e4bc5091f2c24ac9e9491b68685f8c3111434838b92168c8a49191615048892926a47505)
(br 63
(k 8 30 0x478474bf26c8c90518620a4f8951322322fc8d11d2262945c94217e45c6188ea0a20c479291a22944c5190ab44c38c829422788e8e326e91813c718b330c839372164ac6292926a464c912523229c648ad2464386a87b13223c568871964f44992320e42c2fcb916e14a8c89b99e26c959291d217292861a2e20a718838c31d238d1d1191aa898559b6308a190b0b1234568b30c346433cbf24a284d70a0a3a22291883a6e5345b53d25217e868a0a6a2468b886a8642c474529922625b4568b9464264434b914a48c9a97d2522f48ea0a18857cc31724a4438a518a48c6b8b6a6e21aa18509364d48588e92b1d24a4528a72ac2ad130a522641c5c90b1b68c82e52b2b22929d92f0b9474919110d74649493541449)
(k 8 22 0x21a5589f2be25e8c861a3e1b635ca10cb4ec36c8f12333c8985047193730c8e8b91365248c9072fc504a6844a3a48c8892910d4649aa0a1561ae888a1232222988b911915636c8312345c2ad0d2260934446b91317226c8c9072fc30ca188d1074ec2dd0d0a55646789b9ae4a48ea0a0c841cbf16e1f4598a715a20a52853aee17e9888293b554438949721c636ca10a135c1bc629351722dcab1314642fd131b42ac1566297e33c6a8d115a1865889b9321c69185f9360de4388c90b35c3a51d0cb07d2e45385e9623450510723e38c9883922650c4d8688ad234a511d1c63146d8d7166508c21d21c6889191ae23c838a10e345c8684ed1122e5f8a1850a762dc9592f22214a8c9232524d48e8ab4142fd131242cc718ab17a10e89852a761628e8b719e42cc9))))
(br 78
(k 6 17 0x598cf09b2fc314c31a24a45589190e2e46b89b9071963a50b1372225550d0ab1d252898898986648648bf19e524718d72864a459a262a653c8690717242c6b8a14642be50d0d14d5048c92926a47505)
(br 100
(k 5 18 0x131232524a193525218685898a2656471861a0a2644a5172465041f52b13d41c38ca5)
(br 137
(k 4 6 0x27622c8c84451d4dc988d1)
(k 8 22 0x9789da461ae4686f19626c314a11a22628c86da3e1b64786199e2162ac5088d1a24a48c9354142628894126a2f4838a11aa1f4929231724649e8ad22e5f84690d2be45c569432da4749a9070ab42c2cc7d0b321c2aca511126c445191190bd2fcd70e31b65086b93b149434be85d17a4a44351d26a8283216d414328ad1665545b838a3a16e918828c621c434b91421c6435430a135c4150b10d16e558829174d44445f8a13142b498a32368354cb1c610e6d8cf11a3142342ad19246106718b330c29c568a111e4ac8b8b3276564bf0cf2762e49b05ea0a234509ae1561d2889190db2848b90d0ab11a32c718cf17a8289886b9362e49d8772fc1d4858cf1a25545f90508a186468a527a1725e8ad2321748b8de158918db1861d2559190a135c5c90b1194341114349b10d232618d115a2e4bf08d14a2e4948bd23a828620d731471895a6e41c45ca11a21865f888a1a29235c8691d41435d191b47f))))))))
(br 210
(br 109
(k 5 11 0xb907f07f2e46186191a8789da0a276b09251073148c923)
(br 78
(k 8 24 0x48d1921617e292558d5494464a52764ac2e473a3e3744948ca0e45c719131d22823549290b25245c718e92268e82fcd52463146b91716e38c649192263a53108e9924650d11f1312860ec9b8830e21dc438bd1262b5192265648b94d1c648c678e944443430c5993211a37859ace27c0de89a6a24c738e30c31c65b86ba1624a30c630830bf1bc9b0c32163a4738ab45cb10b90d54743d8e322635c6e8b31d239ca10c30d748c598cb22611a678bf1ba39cd1)
(br 96
(k 7 30 0x4acb38652921f49b8b323e5c8c315a554988d721623e888c514e45c928ab1d2262868e30a0a0e2cca6955286314a78d11c647c919311ae4948b93521a5f8658cf44c17e2be65a3a45c618e3246648dd12917a1f48685297244c9290b1ae8c8e7)
(k 8 29 0x5b8989662ac9a91114a14a7189299e464162598a19a232c918b90cb29c47c771aa45c718e91172fc32c9330c30c718332e648c9286f19e2ac748dd19624c870a50cb30c82919172132378af9923749190722e318658e3232958a190742c2cc33ccb17e4ac718dd44c2645391124a4d4af90b1262b430cc51d263c8b8cf17e9d8658bf20a20c528b90de27c7193b2564d88289e97e20c508dd246464959ae39c4f438d292463a4aa8ad0d541c888a0a3a314468ab2165344652f1191d29a82dd0523e9d85591949415688888a329888ca1a19e8985291318648cc91ba20e4948c90d2fc20e5b8ab19638c5fa562623a48292321a375171ce3c88891927a13e828cf1d24ac39c6594a37430d0d0e74ec2dc8c8e72e429c619ae1232764bc7f1ce3745995931459d0b0b32168383f9071864bcb890b252564b393d18a43c9a9232223a46ea3a15f4346890b2321ec918cf0cb41c6e8e724d53))))
(br 192
(br 109
(k 3 7 0x4945c93b19e41491917)
(br 169
(k 7 21 0x11f2524f49d88ea62504748b924639c6e8d70b3a224a417e4e8c11422ac6888f4146484794a26a988a4a1e39d190a79961ce8f96e26a2dc8f8d717251ca48a12764f4ac8bf17a3a46e8e7314262a796745c4350b1412324f48292341c4748c90f22e39d2b)
(br 135
(k 8 30 0x3f8b31963549192907757c3a44d52533c888629ae222a1888a3239c28283882a562764c8a7222374b71251564644989b1d24445c4a70e927c958a0a0a4342cd4f0bf1ae48d671ce23a5046b943262354889051d24348c89496b3365b4afa9e2764948694e20a4448e96e39c25049a4a4a4979231063748f96b14e26c18cab1d24444c5191ae5c48294f14f24ab3882a1a25e958e710c911c610d32c599250762e44384697e2da6b85f93e11d5349e92f21a628e30712528c86585f9665b9862224c49293d111464958dd21a39cd109298639c748e345c33c63ccb1ae48d0b)
(br 60
(k 7 25 0x46446468a0a2e4918a7a0e4d46a90b0ab494628e91194344144651f11e53c4196726e6583788f13e1626b89b2461d91d11d44c1dce309f3246e84f91919e2ac8697e13632c718bf4ac4749b8ab21a1dc438a199e41c8988285e47c4780d8af9864186197e5988291d2463a4868dd19e8b8e7)
(br 115
(k 1 0 0x0)
(br 30
(k 8 23 0x859231552fc30c85a322166b88891943430c4a90d23a4f49a8bf1c645d051110c538c6790b1422acc90bf2324ad131ba21a35c9e91126a4a41f45b89314e41c52a324c4504ab1d2216928928e92468e8658d728471830cb31964a49d88f14a2646792b20e48cc911944c33c82847a2e48c838d10c335c9d9132fc414dd1fc1664d8c322238c659970a12dcb38771314ac2fd431ae4d42ad130b737453c9891325e434a492b4643748891931435d0b0c91ae30c4988d24a48c558cb1ba318a18e316e8b83b85593e50c648a523a45c748b733cc1)
(br 78
(k 6 16 0x45d4115f44c8593725248c8c8e905ba328888ca1a23238c6788f22653c9592912b47438d171326486595913641ca790d1c62648e90b2561866b93522e828dd)
(br 96
(k 7 29 0x20a2c4a187d13229c4d8a11564a45b9171d23548390b2b2494678e31312fc4348ca2648c464588bf35c35cbd0a117e4a4658829569d8494bf10b32c414cf13245c618e32468e830d1110d464b09592825244696724642c9a8cf17e44c9592917a4748b8e33242fcdd)
(k 8 23 0x1051ae16e658cf0e92ac4bd2b0ab2cc465130933748b8629c60c345c958b32fc2844ecc314a4dc9491118a16e294ab2864d4415192162ce4ac599192624ec9b1051564388891944c918508cb16620cd7105374550629862fc858b310e4ac949171c623a988dd3241aa5f8d722e42c5b90724638c35ccf1051c648c9b8e918a464c30e31d252848d3121a444a395931235c6290b10b50c9a891a5244c2dc61a3215648ca504c1428c86aa822b4749170d74948991109e98644d291294d444483a1a24a4354d1132322849e90d4c441432d192942510b222414948b74ec38c2fd251862645e8c52468e81bd1d29a4149d9432162fc628bba1a5acb089926a44ca786a96245cc911d37491)))))))))
(br 198
(br 60
(k 7 29 0x172354598bf19233c919972861f49d85092b1724151d222374898bc94e3a426ca7a1a1d2505350e921a628868e942c38c67a2e17a2dca7a3213648c6589a9563148c90b1c645c530cf1312dc5c90d2263745f91929245c749a21ae32c718b3246928e716529a4ec8289910535c4c52935e53c4652f2be2ac918c91ce354a48bf24a24a8b8e323a1ce6284fa1633c749862824ec9589da0a4349292323233cdb)
(k 8 24 0x11114a4a441d1d17a3248b9051174ac6e8e9149434445190bf19e8985f8b32764ac9b1ce246464a19ae1562344d89f1314447490d20a4a433d5f0bf464414d71ce0c630c568bf172374a78ab2dc39c6589b4ac2dc29cab17e284b311d2223a486aa611a39c74a2e2920b94149aa82584738c911a45c6e858a1a24a6285ba623a439d190539963a51108d2524647490d1ce6889289316626c74942098b888ea824c46b9612522e45e8b716639c888e90e72228c837529222828624e8e31411434d49492f2765c48b95320a564888a51ba3a48ca1614238ca79170c32e4db))
(br 60
(k 7 21 0x2621c63a51d2ca55482882a5226e95871a5e37441d2311d50433c5f9311864753d09b49438c8890524645c678e91ba9a8e70415412529e9310cb324508bd2462fc6e8ab2dc38c618a716e4347398a21a1ae928e7186374888e925e45d0b1231ae222538a11362cc4453115a53c8990d17e39d19131292504db)
(br 135
(k 7 23 0x4ac988a51ba47c749112322325f868898a1a5649292314a464c312522e48c6795925637452a6a1962fd1306796632c9b1ce38c30c2dca52be4948c9b618a33c919ae19e494538d12865843450521a35cb69111d215f3553114f04a94864a321a24ec989112325b9171ce0862528f8b722223a6296b1a248c678a5062a228c88c94335c4d51730c7189e94923230cdb244494a09292224746e8ada323a50b)
(br 115
(k 1 0 0x0)
(br 30
(k 7 27 0x10526a2b44d92b2522942dd3b0fa45cac92529e29c508b6a622ac20a5989b1422ad3710523c414a0a3a1a230ccf0cf0c535d2308293635c629352624645397e17e8984651318638cc91413744646d8619191b64ec8ea0a29c3451711f41c36ca119e20a719230ab1422b4538d12fc5848c9412764a45099221a41d0b08299620a5f92b2764d848cb116623c48c9f14e284d708319e2fd131053747f)
(k 8 22 0xa52dc2e4db11a31423e2cd0530c254cf0b947419e09a461427183d8cb166464509ae0de284598831c629c9593611f4145c858a3a4d49d9172fc20a869171325ac2244da5648c948a51d25588291d2224645391721638c438a13244644653117235c2850712b474478d122e4344648b97e2325285e8d516e16e618a0a7654c4992b22e2ac6d8a523a2aa7186ba228285590723235c91886a6e23248d110b723a0ba5c9611ae42c8c91126a8288c90d22245c91906135464918d717e55531094232474c3142504478a714a45c889291c6649222566e89d8c311944427c558d54343452924a36c7185599e26e9188296d232284d712b16e30c838e347420a5b8cf1564c4869171c6464bf111232474479291c6284c91ba6086584d99e38c6b85397e37513))))))))))
(br 168
(br 115
(k 1 0 0x0)
(br 195
(br 110
(k 4 10 0x1162d695a3a3444790d27644cb08e9)
(br 130
(k 7 20 0x16b2b64dc4f9071662944da3e4a44650b0d148c4a4e303dac635c345232c2324ac8ab16654c858e353438c4353b126594ac98319e2ac85ada13b2fc6797f2ce57ca39612a623cac8e32168b85045b99648c8b8c31560cb4354d2ea23cbf9472324a485a3a29e504db05351f29e54c94a769a92f)
(k 8 37 0xcb5048b937494ab2fa20c469531aa5849782826ba4a8881aa8ea82839492864ec688e91b623ab288e8d747c48d5f0a313b36c5394317a314688b31ae9e82166b9569488ea6a2d67187186ba2261883a9e2221ae5588d11e584a78e916632c7196d2fe8982552910b22692aaa1233a4619551424753108d1134ac51d2311e47ca490722e54c978153294b75953124a17a35d1d1172845ac6595b30c32c8ea7a14241cb912b36c9ba321ae51cb094320e5ac5b9772924f49d94f22647c8b9311aa4746d95f2568684ed1322e2765649895350c7186a9554ac47c8694753447d37088996838b32fc53c1825d4558bf4ec6a88b28e4bc889231c68e955216232539311861c6234a38c3216254919432c24651711753422289a6a4a4c9)))
(br 180
(k 8 27 0x20e929651411234945895345c4ac91a3a2cc50d19050a3a4ec61a16117464ad0b944caa8e32c22329b88597a27aa6827661a46494b291d25e5045949baa6584718d54441429293120e44ca69552222769bada1d2505350d722651c978d52c24dc9a94d24a2e49d9411c69484bd1725225285891a262529b89ba9a26e9e9351251ae4dc5e8e927a5ad41137226628978e94c4464889b62829d95608d42c928a119e2528b94f23a57caa8d51b644d0d0e32862464ad2511958445d4d21a18648d5f0e32469b89b96d2a62ac588c129e32c568a11725049e92b22e524688cf4ec29c89a0e2869889588ea0e38cd52fc13d2829d8c719e35ccb25e18e918d51554a432cb317a122719111294644bc529111a2b688ca1656441c7188947453d0d15623e6da0a01bd0718a45ccb24627a8983e9c64c51d186584a69430559232ce57cbf8c34750b26e25e474254e34449499212f4aca69431d242cdd)
(br 30
(br 96
(k 7 28 0x1171a231444ce911943426d4f1920de55889a622644bc749ba0d148d2512529c42c588832562f4898a09ba6b8689132cc2ac858dd29e29c8b88ca1a4984a4c912b4645c96126e47c7490d10b494538d132c47c858cf2462fc5b8ab166375051a329a1aea091132a51c5294f2b24f49a9170fa1dc8e92f08f9968c850d052cc0f69d94e4c45c8ab0ab4944dce9192618888c938c20c5088d0cb414db)
(br 87
(k 7 30 0x16e24a2344192f27a2949d8b729e41c8c88695a2327499e1565c8d5111314354a119224a354bf0a3344538859660c928c8891319e43474a2e216324558dd24c2166b94f16e8282fc3153b28c6a8b714a3444c90b1663a4c308321a216928bf19211d444378c90a6344838b94644c48590d1a2a68838d12ce33c598c923253c8592926a35d050b72b4cb12b38c3545588c942434db)
(k 8 29 0x20e37485886a562cc374d71aa23441c6b9260d52ac5b996196374c90c913b4449197e16642c68a0a2463a5170991a22e46292f24a4645ad232622ac27ce912513b17e8fa1a17e8e83b8b342c29cc930c20a9791120e50cad8cb38c30c4691314e2dc6594d12f4749e8b92562468b94111342c32ca516624a988d10bf41c45ce30c33a416e8594222e5549892923a86844ca0a3a6483893721a4f432d1d2c22b4418e924a192508d74642344c8c917a1566b89b216294598e34142dca194f0de3a4dd28c21a618519722cc4d851a621c6828cf1232acdb)))
(br 225
(br 110
(k 3 6 0x22c5051d1a250c828e9)
(k 8 33 0x9d96ea096d474a119e30c5e94d1172ac568c52c252445d3d14d36c36d2f286234749551c620e8988f8e311f44c85a22226988618e94dc42c95895a2641c9b8929423546793b26a4c4748ac93b36c45ce30ab30c20e9d8a4a3a4d4899171d24c48d1a2918559110d722692a522be4dc8592923a4ad0d14d2261c644c8896d474a08ab26a2462ccc29652da584a797326e4c4aaa5630c9490b3242928591d11d4ac4ad6d1062fc1729589b2f2614c595f2e656caa96d4c49b93d12b43453c8690b1aea18a3895aca25250d250bf5246496d0c74f45c8a72624dd131b68c88e85ad5f0c11b62542fcaf0de2c4528659425cc36d0747c5f49e9351266886d93618636d2328e17557cb695b30651cb98c917e2f53710d4a447494a162ad3b0cb35c2ad2f12323a7188686ba464bc8b8a5166246aca8625e48c9b95b1b650d1912913d2824d4c191126e5cc9499633cb38d72322ac5994353d05))
(br 109
(k 5 13 0x24645c8f85ca3262c555310b930c828ad9412466388fac223c868e3)
(br 110
(k 3 5 0x9491323a286828e9)
(br 130
(k 7 19 0x28608f32c45d0b43452885a322222dc4d89948ca4845d4334432d4f1173549a88ca5e2d64f48f88f22235c6894326e4bc8c92341c47ca190d15654ca088f1a24646b90b26a4bca104a89f2868f9191564bc6894e29e2ac5f91d2cc4a55912f13d47c8b9592524d4e3)
(k 8 29 0x445230c711118233cbd11e41c5c95b4945057d26a584598b0891a2254c9791757c44ccb0cb20e6a82ac6593b2c28898618e494b09990fa3549792b27aaa84954142c48c5553b1912aa6b94926a5f48994f25e4f53711d12b354979372e657c9a96118a50c689652aa4f4898ad28444c6a90b11330a918a125e4d48b8d1256468a19134c44bc98889a224dce30ab19634488a5212b41c91888a2626a7196115f4c444d4f2aa30c8592912a6488b891a2642c839d22765349b8d70fa2e49e9312564a485892a3a8688b8e927a48c2f5252822268891f25e246839370ab256445530a52522f4a7a861564dc979531a24acb311325633c659ae0cb45cb91313164746598619658cad97920e5ac55a1a092a3a959131634bc949772e650c9b90d42d19)))))))))
(br 180
(br 109
(k 5 13 0x7d105047a628b88ba5e48cb713647c9285e98a1722bc718b330c4eca090d2a62944d8e323453d19)
(k 8 39 0x11f13112a624338a72862dcbe91d15648d1117a3248b9294ec9292f1aa23c568cf1264648395b1362a62762596b2ce65ca39372b22e49188ea6229e4d92f2321365591716b4943d88e99e344e91ba4ac4a4354b9136868e709b2566b8959071ce598494ab2863144788c9d23246b8b31ce8985790513b2b21c44488d1565552b29251c0f6a1a3228e748959aa2224d52526e29e1d29d9832d63549893718a4649a95f28e14c3e97320a8e88e96633c6484dd1113b2aa524c595f2b25ad351724742dd4d19e26e928889660c66a9671566185991118646529049a825246894f12251c9b92523220a5ca0e0b72b2a1a1a2866b89594f13533c9d89a99250d1332c2229b92914926a4a4a988f4649585b88941417d5042554d2921f4a183c8992f4d713e1125c93514226e8e8e74944ac564cb45c2866592925e4453b1aa09f4dce91ba858e3))
(br 186
(br 78
(k 8 30 0x1a331e57c958c525e48c32cbf2321965b85fa2e256a98a092b22e9d8e705fa766186193e1ce598659131aa26c8c8e750c156928e7186354748dd42c718988479062ac4c9b61050d74a49129e3a4d08b116156442c838b324653474a8223a35531161322464988e207d32c898e924a508868a75c45c4b38b30de888989b638c2229d94d1ae4948c865a1648c599531b638cc31292223a4739a221a36c858d12223a46e8e345c1907b135222658c51ae346af8712321965b86592b1569d895a2e39c22e9d96b196618558d711f30c91aa60d130c9f0cf2a639cb314924a464738d5262a187389299e48ca68e91ba858e31172620ca619b612832c6312635ccd94124a2ac9191328e62cb393729e4bc4ec2722e21a47c978d724a61891aa622ead865a3210532c738d529a4952b0689864f87396622e4348c8e713635498a8624a3a48ca1638c4946191736c31)
(br 99
(k 7 22 0x24a44c4352b23239c4d54723e4bc4d5230cb1054ac9b12b1ce4bca392324c32cd108299656c7490d23a1f45385593648c97a762562fd170d7246a9834453a76af86898626a2565593d25e554319470b748caf9532323142ac831866d8958e72cc45c8c8e750c7189a88ea4a464a19171863750b)
(br 87
(k 7 20 0x196282375052221d29885ba322cc4951321a11f32c899672a62e4498b32463751d06a99650c89887166a791712529e45cbf1ce25644c7394e24632ca190b1666188292919e45c858bf16239c6e93d34456c9a9052466d8e3)
(br 72
(k 8 23 0x246444858e922e3446e8d713b4345f888a0a39c53cdb1c619648c858e321a36cc30a713e2845f90d0de9288b8d716633c5b8e728e4bc918658b31ce628898cb57c05f18ccb4ec4ecc31111663a49f0e71ae2cc918c354c26aa78419866d8618cb50c718928e913e39c6ea160c8344cb1363a45590b1ba35c8c92b11943454cbf1ce2562e4db0cb28236c8591729eaf8739662524348c8a71ce8988691922e39d431c621832c55a762c2958a0a92292868a0abe44c4c54f14f51c5b44da6e2da2628ea7a246928af93b3129489d92b0c336c898dd4d439c45d2b1b630d1912b196a18e31252323a4738dd42c250cb2262cc5f8cf1ce1ce9785fa2e51c9188c9234d444c65abe0c63a4688dd1064144392322e2fc434ab1ce33d3b06330c1a26193e18632c8ba8611a464918c354c4947491942c718528b936c31)
(k 8 29 0x6b91f2322046a90704aa8265865a1a19650865a2622e2c4711132cc42c658ad4a44948390d344464679d228627661865a2648c9589b1ae39c59a621a23a4a79071962cca6a220cf44c9792b2462565b9170cb2d6294c30cf54c738619ae18648c9f16623e39c8c92522ea186b9251d24650b0c4718528ab136264db10d17e36c39d2b07632c30c6f2b257c2fd350db2cc32c59a8625691874a1629a2cca992321636c74afa4944ec5c8db26c30cbd0b92b442c959ae38c3a4869191ce898dd0cb1d2374a98e718642c8b8e347461018cc319e41c4da7645ca78b915654c9792523a374ad8db2461965f9190cb1b6958e71ae19656d0b0c32cc41c8691926239d431c610732c6b8e3166464958e744c6d)))))
(br 192
(br 72
(k 8 29 0x28e9293d2825b49793714e4ac314bd12b23432c74a9a2163e8558e954c494b310b23239d4311d4ec82873a1a1d28b8a191310e39c8ba9e22e6d8e30cb24636c678e3216618dd0c523239c4950b22224a2ad1d13e19e21691a8217e3a51710b2464f46291f20ea988e96626a4647391750c42d0511d1d24153b0cb43445cdb1c616e32c20cdb15642c719862166e8321d24647390b10b35c468b720a4342dc6e96b1668e89aa22256495310dd11129d3b0d71964ec8391950432c8589f1ce26d430cb2164648698628642c8692b22639c6e98a38c30c4c9b61b64347491d1ba38d170941325250b10b32c8c8e90b753c8b8a71861d29d8bf12b43430cc50c31366d832d1d1b6838dd0e72cc32c7490d1ce898e310b1ce444869171c64ed4310c32c4d8b71d2414d1)
(br 60
(k 7 39 0x2650b20a4f44193528e2949893b29e4dc8f87d2263544789f21a3a44d8a70e92dc628c90c741c6e8a099e2265f8e70a49294ec8f94f26235c6491319e6584ad0b17e23c5388354c33c7396622626c869191cea185c92536c42c6d8e921a3748ea2e38c4446586596e29c6789f1aa2cc6d8e330c2dc858e924a2cc8990d1ce374d1)
(br 99
(br 104
(k 4 12 0x9ea0a3a4888d713126c898b321a2fc738dd)
(br 30
(k 7 26 0x7d1561562888e9424348290729e4c442d8519e1d242cd514e324738dd0cb2fc2fd1714f1ae54c9791724a46488892a1648c868dd24c44c6590615e564db14124a5988888699624c73a86256276858d520e33c918dd10644c628de38c50c9d8db16e354c3)
(k 8 28 0xc486590b2647487124a3141f5310cb4442985e87d26c86865a6a4648b87392550c19695a9e246418739052cc48c4c91d1ce8986591329c42c3186596e4d4468dd246378598a19ae618a783ea8223a48d2518a44ca189494120a375350cb16e2ac568dd18a53c6f22e29c61858a1a1662b483a3223a2ace910b1d248d1106f2764ac3e8b31ce26c8b8c34c4250ad10b35c5295b19e15a91959276374899071aa099414cb0c53a43550d0e91ce26c8691324a988658e921648d1110725e3543894315a4c48c90d2162169294f14e39c8b8919d2374a11547189a8b6a6230cdb0cb29e3a46a91f22263c9797130a54c8692512944c538b30cb50c61883a462d648d5f0a09722866b8dd1868582f48916639c6e98a1aa53c4c8a514e4a48291127630c6ea6a38c4d4988c336c36c7491d21a3745f8e345c61)))
(k 8 32 0x23e9d89b9963a455919216196958dd065986868b30cf1664ac53a262560ee678b326c738568b319644cd709f11d1d24449907650c23a4c8ac8de27d2514106f4d4d517e1d2474419111ce354918fa0fa32d8512b10e2dc948e753c2ad170c91d239c5f9261ce25e9596620e44cb986b31620c8f93707650cd189b99622659873a56166a786590b4442cc4d8ee27c55067a2639c4f93b22248c530cb16639ca70b31966886b8ab19e39c4accb12b5e444d9b076226d18d517e0ca2858513d30a3547d0cb29c4f4d129e1d28b87396619642d431071d29d8c225241c8f92f26e53c6b8dd1254ac738cf10b50c4f855a46256598748b31ce2ad131372524bc4f8b325642c42cd717e45c918ee0c8b092f29a33c839171ba57c5991141432c6291731e2cc8c98623a4dcad94325639c498c3246b389590b1a230d531132864bc8b8e713b30d0d2bc7184c49d95e46411e8b9722cc628494ab2f4234c31171ecdb))))
(br 198
(k 7 30 0x4c9292224dcac94d2be29a928a795613691891ad6246a0865a6a4bc4454315b45c4dc6a986246a9858494a3e39c438bf08f9963f8cf11d41c5c48311f27c1bc9b0a62549b89311f4146e84da1a346524cb93719ead91715648c979534ec2cc8394d22e564cb9432263149194924a464988e74ac29aa08628c728e4d4b68d128627c6aa4a30c494cf1d23748ca1638c4349789dad64c42e51724a30c71883a46464db)
(br 210
(k 8 30 0x32c5595931e2da315372521ec5ad230e92dc8f891a5e246418a387626e68c8690531e47ca392f56c2dc505072e64d48fa760e92346b90521a20c9aaa61564ecc31370b71d208930cc526a2fca08dd14156c56c7b4eca38772a614a5592318c1ac30c86a764bc4c87714e1ecb388eab623c2588327c3a5170a0a762ac6b8d118648ca692f29e27ca991757c474749111ae2fc8284f93528e53c918c71565b90d1ce4d86596b0a0a3a9d9260e919624cab20e8c89893b21a62cad89b23239c9791750c32c8e96617921a828d12b22b46b8bd32e50c979312523148992324a4648b8e74ac4a40d74ac979563548ea4a46432cc32763a46ea1638c11e5c8a69354c44c89b2222cc30e9d94726a659191314944ad4f18638cdb)
(k 8 26 0xa98a494d107444ac9372a64bc74a76262a794122e26292861a1a0b732d2910716d4444f8772a65fca692f22e53c6babe24a32c9b9071a253c7490d25259c41d5f18a898b688ea76498558c31a332d190cb2224ec82ab62c2598534b2a2247c6a90519e45c7392f50c50c9a99714e53c9892922645c62864a3248c928e74ac2b29296119e45c979472b650ca99352ca2949d85ca0a5b48891923a3a46ea1638c172a094f1864449282e50748c53d1714f464db)))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 183) (hq (184, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 30) (hq (31, 1) (by decide)))) (blueAt (p := 39) (hq (40, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 66) (hq (67, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 57) (hq (58, 0) (by decide)))) (redAt (p := 201) (hq (202, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1.result
