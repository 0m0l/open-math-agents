import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 1 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1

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
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 136)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 104))) :=
(br 117
(br 134
(br 131
(br 112
(k 8 31 0x2e658d472422560d34fd2554c4856f19a1a6428d99212d2674b895d2ee618a38a394e5b4c68d315e1ec5e88d2be52c6193d51424d570ad2aa564a38cd106b284954709527d8f09f28ead892b0614712158c42a4a4ac378b2a96274b088d17a17e9e8cd3065bc69a661252c65bc698bf12223c4da7e5b4b098d2e25549ead60790f65d4a696b0ee5844393e24c518b1a8a564c19770bf334b788f15e34c6193d13a234afaa253c4ad430a32665143d9712b61f4c195510a5d4408cd2c2564a88c313a2345e93d4ec594bfa32097254618552b653cb09670ea214254af1a6274468bd2b246517)
(br 97
(br 93
(k 5 15 0x2768295116e2425492b11e20ab29190da256aa8cd24a20a5a8b1)
(br 101
(k 6 17 0x17e10225c438b30ee1bc5790627e494b505791a3384fc8349c5b53914d08d4e51908d2442445f96e172242ad99d30e4f4b89452321c43785486d4149f04fd2528a939391622724889f8e2464cd)
(br 95
(k 8 22 0x20417cb512224e2565a85497229cbf88125a24e554b685ca564fb0e2569284f90e0c62dd47082952244598a625630e4b49090520c4885a97229c1a49da4ae48a1841a565b48593b10549c4ac911722d419d2513351c5545a8a6428a689995116a54d2b2d65f49092d0ca564b285367435e5aa8a1272d53909396ab88bc8318b9614a9939083414ba8aa93934cce84fa8a17ca385312d1222da6455542c4fc4d09f1321ac4e881081134aa991266908a705547d484a912728a5a97a2aa24e5a89ca668c8b692709f42c538b72ea4644849d12159420cb512b494cd)
(br 89
(k 7 21 0x2a22a29f92129e49c7127210c4f4bb8cd4ac5882c4b2a66514458b51261c4578a70864784790a08f15e418de1225545aa3220a2d4a90cd242858b184712e53c57820ca710e11cb689306625c3797912b544710974e450d471436742bc9088f42c19a85ae22c62d4489394646714f27e5b824e8294704e4e93d2da264a89451052d45e8870b546418ccd12142c9f)
(k 8 26 0x20a49c518b110e5bc9e9432764e40de428a92fe4ec45a7e1272f448aaa27e2f8588874642354709123232811c4b96f27299a2e09f4144b8b593f29caaa5a11a2729095e2aa15127c34cb74143288708e25c579472740b729c3b9532f65b43e8d31462a4b78af31a264a8848aaa82a4a2324fc50d472726682d64f84f819971484b593d25abe8490ac8e26686695151c3351909d2bc27e99a2e538538aa8872c64e94715e5149da4a17227c6692e4184585f28659c9d8a3a7e5445352506f08b5bc57a0a27e66a5612727cb512512713e828b72e24e4278468ee1465a86b10e2c44089919a2bc8f)))))
(br 94
(br 95
(k 7 25 0x5ac47cbc93927a1323f92d08750d3b12d0c62869093925654c4b5331465e54709384f8de998532e41a912a968a3514254ad1911943a893a9a25ac69692fe244645550b9906bc815a93a8a428aa9791342651f1334e44b57509d0952728f96a266266a29728582f85315a22c5a96e25a266a18950b749c8f80449f1ac2549b2be28ca7)
(br 89
(k 8 24 0x5654727e5a4aa9832ee534318b896e55c2dd3316a16b4b4998831762bcb1a8a15557c5b8b515e9c89ca3e5ec2c54308734c2dc5a93928a50cc1893266938a6961127514968b928e4ac4b88b29e0ae5b9910b150c579174ec50c95853a4e32e8b95930a5b4a69330712d45689528aa9857d391162443f9532da50c4e54f1474fcb096b16e27e26453d3948422cb9139116a6890a6609f5acb08b72ea2e43f9794b50b0a983e94e2d44d8b108293e5c8950b94ad5f10618c9997b1a624d3d)
(k 8 27 0x9f2160ad50c14ea3a6630aaa84b93628a85863022a8a6146696d102a989113a5b8ad8fa14e57ca313f1452169693d30a414a795e28e27c8ba3e14e28e0ca8593d19a5b5450af4144d90627227c28cbb5d42ecaa8631264cc22cb71d42865388ba662648513311f45cd30b723e5a8a98d32be2da8ba560de47c4d0bb28e27caf9432164a84f84acd304fa0a5ba2e50ca984529a27e50d2109096e51d330ba96e4289f93342c5d51f1335ac45c952e417c578a913d2e429e5c89910a1943594509a5b94d2a64ac5aa7614e1a64844ea6650c5193b0c21f44196b16a25527)))
(br 91
(br 146
(k 8 24 0x2fcb31349d082922458488651dc1346d10a2a43884d8a916754c499952da594489ae27c13a82899aa62c84e88722405393e1bc510ae5443a89b2749087b14668c29d530a993e3483ab065146b97210e2aaa687f0732644cd8329e49c498a986b29e26c3d98b2f624cc19ae28a2e5210cb56c22c5ccbf4ec1ae229665684e8ad18b29e6043494552c5aa2e1322d45197628e0ee1fc438850ad2e64881ccad14e2c85313b4cc3884d136288b508f14e3484f9022662cc4149b35c0e251c6b96d3520e2bb84d73c4cc910d7584299320b935ca309915a204bb33412154c5f9952b44886925a554d3)
(br 144
(k 7 18 0x5d91a0c651cb995b1435bd450de49c51d6514542c61d3f10b65452c828668ca34cd486994e60454d3d2da694ca9395e44143a83a88b2e49c8a90ad34d330ad0ca29c4d93a14e574bb8a2aa623c858751362fc598d75d40a7127265792b4ae9052da1bd550ad18712e4585697e17c1d4539724149c97514624c318b308d1bcaa8459ae26485)
(br 147
(k 7 26 0x9f85995f0d354c5194e5cca18a696d31e5a4b399523258429ccda8a18c268d32865bc2b48f12254d330c189326475053aaa29856cbf89f4cc9f9554e42b42b44899a8580b31bd335c44c9550ad4e4334a753c1bca993335c32c27d3317e2b4545454ec2a2bf8cb14e2b44986b8934fcb5)
(k 8 31 0xcd05387b17e2bc4488d306194258b31a69c8a894f29a2e4d70b22a5191172b4b685508d27eb28458bb8b3a2e54cb6a66634ad95f08d42d45045d391a62bcae8352c22a4328ad4649113f19a1e4c18af2ea594bb90b1465d8cf9671a62ec9c93f4142c4a2aaa56422c5c48532a1e4a29751a62ecaa8af29a29e9f95f4f453c9984cc855c54309f3564fd4703a8a7a0a9989994b45c3f8a59262bc22c1163a88d28a26479366266c980cc8d1c45d84527c1d4568b120a3285694518c45c99a7e17e518bb89fa966984389f94b5e4c395d29e28d5f04b91657cc385c8daa182fea291628c32c7315a2ec33463082b3e4998314f50c36a761651d44c9750bf1950b09b17e234335392044cc38965172264b303c94e0aa24c9928a34caeaaa9688285c8a38ad1d4122a397522e5b465126154698a3a8615d14e6589f55456469a1613e59447a66968b510a5349d))))
(br 139
(k 7 24 0x5989d0fe4fcb092d0f65343ca324143a88711925c5446696f4ac2e4ad0ca23425cba94d0952cc3f88d04a9066b89f0f22b66685ca0a5d83f94e15a15a5389d0de21c6b9a61721fc408651a629c4595e23e274a90bb1522544e88b2961bc4b8932be2bcb5)
(br 133
(k 7 22 0xb5272418b9af22cc2d53325a172a29532fc51422d2d05da8a9997511932a5a8b90bb16aa784b8da4a84cc9513333255c489321bcbc94f17c2ec0ba9695f23e49cac9550ca4e4a197e176a78caafa5e4a6ada176518999a656c53caf09515e4685986f10e264cd)
(k 8 33 0x1766b84c81069da6637a5f8d711a4ac489761bc1a9531960a390e5f8d71ec3f92a0954cc8511f266c386babe20abc84cc870f64e8a313326c19416699a8a1844295a0ad4eccd0bf031ac628ea19530a1a8e554a9a0a2148712617e5984399a23cad88313628c8b15e232a7812e4aa762742294d28657c3f89b1462fc458cb15e2ccb901525f88d21c2a4999ae2bc2eca3286196a985d8da096458932b69d865a8e1166685f8d74ac4d96a12125613f2be49aa6658b929e61c4b88310a1525f8b51665382cc8327a564b295303c8fa4cc338a313a2b4cb0632e41c86b86689d4cc470b309d4cd1907921453c518b351c27699837ad62748b0379965384c92e23e0e453883153464af97328e10a4589b2fc10c464bf2d420a274bf2a42e4af05aa3224c5196312e0ec2f9652b2534828792b653c5c8a919a5d93e06529cd3)))))))
(br 107
(br 103
(br 102
(k 8 25 0x99a4e4f92b14f28c544b08aba4a58c5851b07156c1a493a6657c5452b0990fa4f93d12747cb507148c1d438a3224c21466ca326c3f84c96e06d2d41a48b0c22544d8590f25385a83daee5d84a91b27a58cad87f14e2dc919175941f48c87524e0d24a9650951064f4c18bb0a619c378ab35a5949285d14e25c49a6a1fc414b708b14e25c9587f0ba4284289547c255232e40ca9984d89f1f48b8990fe10a20c6d09b2dc9189a8b706d214a72fe16a134329354640fe4f9725882d499256464af87f24e2149e87917e2dc539231620a21d46512508b1c4428630a24d89192611e5189f15d1651d)
(br 90
(k 8 24 0x3d91b03992a4f86b1271a49f89aa4a2a29588fabe0e6cd89e9520ce2783990e26a5f89e93529e4fc18d5f0a911cbc939117104939624ec132c18bb89f0f69a8651270b147c6304156445c7707121c2e6938851325f93d02e53558d2520c106588cb24e18c9589ea362fd1908f9930e241a3a11e2fcb186b20a46c958a610e2acb70cb0228e25f48294d28aa88c1a7228a9288fa4e0f61682290a4f41053508b0894ac8da3a0af27c2b04f95d1c49eac60fa5888f832a5649c8c84f8e24d42b838823a368e8ad9121344a9521162fcb728c4fc185272c64d40bc950cb1142c44714d26a9e82c4a921c1329aa361322c4bf9472d218c9295d2b659ca68412f28e8514b12dc1625489f45c11e2f84b9962e51909522e38a660a92c45c8892f24ac1c42549f12e224b086f05a60c1a5271322fa588b95442c54d08915921d1d1671468c8a388941425c4f88910a9e8448a3132134318cb2dd23)
(k 7 31 0x16227c4980ba1d4b92a45f849c8f484328830f225c1bc331634d4018671462bc538b28b28932bc659272645947f0624cb1a4710832465d84189314e28c264bb1ec17e3d9022a226c658a70fa4f8938519360f6388cb14e13e5793d5e42a4870970712bc5f88a06b0c6b187b10621c4d86109b1ccbc82a51b17218c3092d106908970bf19c4cc91a4e1962282295e246104438fe5892a1465b91d)))
(br 149
(k 8 27 0x25cb10fe1c499049cbf08232c214ad08ebc851aba4642a8af26a2a4334b51121c40e4b91a64f82d4b119646826c25a58ccb254898a720a34c5c89e99a2b4b110a2f25744da426552304aa4665449d0513623c9a88115238c48d630cd56c2e4a30952d45985897ea7823cbf16a2a4c994d1a654c8d8b90e232c469714cc45816c3c8899662e4cd0e22345d87711222c5485895a1724a84a95e12a23cb50b10de2cc548b513e40a2e15f0ad49c9f94d5e427e58cba957132af8a712eae8712325449a89a9724cc2a8751521724a85c8a91bc14e6593322e2b48d09520a5d85c95e13e6988b24c4cd25)
(br 91
(br 102
(br 145
(k 6 12 0x8c89f29c4989293624216c4395a20a1d4b913f22618c4094524208a568b921421c991951022e41b5051c41191b49290e27e4d94514627cb5)
(k 8 23 0x9289f0bb1162ac4da6624e4789389f9662c426d5f24a1ec3f88f20a53899ae624a518730a8b464eca293508515149d3316a5fc22d73127266ad92553c26c538a613e26c46d53146166538bfabe53cb985327eab84fca711e2c4299265742c4266af97306512d4cc3b9262f829ada22c57ca2aa627e1f92505f66c0fe48a9e2e6278a316a162478a98f61261dc4143a95b2da215731462d4a98b324a4f84f8b90a62cc6f02b47113c3c88510e16c178932be2044cc8f0de2ccab45c156568b1266156539770b12cc478478598a72c44fc9157c29d8f1472fc2c46f07727a2ccae84514e08a568b12e42fca30a711e2b4b544c09a2796526609a91b54d3f10a5587f0de2cab788f2761132b55f1332a615a28d132425f8378a745c26cb108995f29e2ac712762fc298ad22e2c43517327c99))
(br 86
(br 137
(k 7 25 0x2a25742293d12215f45ca38a71fc22c4888d0a21d468c2664385724e18cca99b166b0851162a283a9560a7595214fc51455b1e4e42ac8b90a27a22ea283f9166982653f34646c9393910a34d55048a4634c9696128a2ca51c990ab22c99a4a1221fc1b8b90f61cc5488b2722c42297327a57cae8590ab1d41148508b2249397e090abe9f91b12149c8f0652421e46993d2bc0da4c88b14e2a42345f04f1ec4784c97e2bcb5)
(k 8 22 0x1650a75141945f123644658b905156cae807f594a7194a28b30c65891b2760acaca13ea29912c416851152224388b945c25a4e49e9230911445493b0e2328896541621f8ab10eaa84396a12329ca285323a4ec938b51544f4a792122c1dc45d450ca4ec5482a96a2c434c8b15949c8d12115949ca78b392148c48896a2e4ec49c48523266a2848853aaa0541a8bb12627c4787f11a588ab26413e5888912626c548870e2133265212aa1328d83c90a32c46c999161965a8ea24662c4897b27656c9395329e23c5988b2de1fc5789f33634d250a98e31664c87b2ee214ae8b50b22244388f14722cbf))
(br 90
(br 79
(k 1 1 0x9b)
(br 32
(k 5 15 0x4489b03891229e8d927226a9844aee10e1594508a4742f8bf11d23c204b1)
(br 38
(k 7 22 0x692a44489b0ab13c2282d2ee4395906f22c48caf8c653c114850f6116478225a91545182a5132fc1121362785b1169f87329e28c2648d91926a5f83a8aa23c7708f17e154448a317c13c3b89b1191bca785f11e26a2a8a316246c8d)
(k 8 31 0x2260bb1dc9a8438770a711a559352764488e83a49c3d86d0a2a4682810c77564458a39132bc48c9b04491d44c3508ea668ca7e0ee224a313f16c272898de27e5dc9a95b2769e851ade11247827e359050e65549a93927651c2a5272244d8a32b222d5f16222624e5197e0cba4a23cbf8e2a78538a8a2622c5786b14653c59c4fca29390aa89822d131ec2350529e0631dca3145464711628b8b98852aa1735dcc68852b2554c792544cb79352c20daaf91906a2bc1a53d24e53c1ed0508b0892bca31131465f8b10a457c5f97327e4cc9188f09908b15e9f85f0e62fc3d8a915f28c2fc8f44c6953d0b613245c8988908129c5190e0b6114bc8872c409b26458a3a29c479351b40d6438770bf23c3d88b15465))))
(k 8 27 0x8b8a713220a214538ae82ca2e4591926a22e44c4292305758422c6d0fe0ea398e314e2ec4493204d19629c3893f0da57c2f8e311e4c8d611e4981cd051c62249b1464686307104991a8286b0b24f4998a30822fc9093e13e598810912c22e4378658328790d31b44386b0f65b41947f059064a715e1223783690a2c21e43f88509a204c886b2a25148c93b0d42c25e4ba94e32ca2ab223c4d44fc89abe5148c93b474214b92342349908218c3a89f2c40d62c91913d1dc9d88e91e3629395906528c899611122e4a917724626525))))
(br 88
(br 139
(k 7 22 0x4795a14e132b282d93e1d42cca30751468c83a95629e465350a2919614b69053326044657513f1fc4d5651195e48d90a668af1352ec4183f9270b64a81c6a2976244af91926a414428af1461948d027ca71326695926a534ad96112a194b505689f2ccd313516a2cca9)
(br 145
(k 7 18 0xda27e2a227c7f09e8fa2b49b1a318c20d7b13d1341ec42a3207f4fd1333423e42975126414b908523405e4c8b513e1bc539212361363d92725419a3e91920427ca79461325484ed3d08d614b983f8da16a47c8d92125a29c2793607b29d2713f46413c8f9274cc2645a94d24229c9995223e4f46f04c8fe4f81d56727a2d41b561232414cd06512a1d43f87d2b4cb13308d5144f9570ea214d3)
(k 8 26 0xf62a2ae91a2b42b4b309949c0a29325f8ad0f6156398b947c71843ac610e6584315e4a83f8d313690838c9956c2549304c89a4ec4aaa610e2cc4285599a0da5c93d2c6538539532e6574b186310e1d49da320cd1af2ed3b17e26c9384a8a72ac28d5f11f56cb389daa61cc578432d432c4c8bf19a16c2b4b34b40b329d2712721423c431274ecb189515e14e658a91a65745a93e132152a28b30f219a4d48509f32c2e4428a70fa51c4f8cd04799a3c84a93215a4d83c9962a432c8d49c2b427cb334c13e9f8852d496a661362d44ec13e9da321322cc2cca715a2e4ab09b204cd09b25426c5a97e13e3f84c8b519a2e5470850850ca4c952156468b59a68d84889914e3345ad272661d4234bb0ad2ac5f85f8cb10a29ca90559525a85f97234d13)))
(k 8 40 0x4d424e0a30e61bcc18bf13e5c95313229d35226584c6846af2172b289a95e4f436a0a08d4d4379591462fc9e91d24a4843895729e5d92308293f2ec8daa247cab0ab57c264ad0bb22e484b591b2464fcaf90e0952fc8b8fe17e5989b23226a494938712a427c7d08d34c24e56c9d88bac626ab685ca2624e9286d13e8295f23a48c6987f23226c9086994e17244cab9172321fc2291d2cc4888110e47c548ad2141724fc20c990b923c4fd1308b18c2649b1052444ec9f17610549cbf091172918488bb1649e956151414872be47c4a8ad0fe464cd09924e28c548d30fa1fcb78b32be2b44f926132998cb)))))
(br 103
(br 101
(br 90
(k 8 25 0x8e88da8e254b08aa95f50c475192b65a4b796b14759c51d252e213f654588bba32958a18a320a5542285716225d6311d0549629591957428e3387551429c958a32c65aca1a7216251cbb9252324189f88d9862c4a89a32d64948288330259ca2a6a11d27658d3f24616e58919106414b59394cc2b24184f272272538a904f5c41b41689514d24c204c313226a388750932a46546189346d2b0bf0fa1c51d49c1262549a8a917e9599906361cae93915e2569f8cbaea1264d4b893960c458771274646453313f4f44656b2c63d825d4324658ca293926a4644397615e10e2862bc8311e4d43892a266538511322564b850c41aee14319c408af18c8b0419472b213c1e8995dc538971b411e5888c92e3a84397666c9185d94612e548388a91191d45382297e49c2fc994751f)
(br 93
(k 4 7 0x14d4716d21c26aa3a561c44b857)
(br 74
(k 7 24 0x90813a918831a4af2d646c275332720f627c1ed3d1364643b88f84ea7e494909794ac60c4b92125a4f4a2a46046b28a3a362ce47cb291b13cb904d9722bc5706513e4382981fd552da5c87110e5c4ac8812461849ca4e24a2bcb693928a25c3787d12b27ca309f0bf4aca707511659c29c99a5620c0bf22d4311e1b4079732765e44f96326a29c4ac7f0e62bc3282b2663384ea4e13e8d96228e1629391f09f15e538870b120c99)
(k 8 26 0x162264a188d9868e92d0b14ac48c9f12b20c20d3313317e9a85b8a697e9282fc51845962aa9a52c22569a9872c659413f27c2fc8b102618932868d8b293f2569183298d4844ac8da0a27e23aeca662da4849a9772662dd252d6a38aa83e9632864f42eaa22642e5350b9146928a195b4cc8d85f89f1465392147c13e5f827cbf6640ec732b213eaa85f0ca26c918931051c44948113220c3a8790a3a0a588829551ec494a31672dc0ca2fc8ca3a20c4f881594186ad93b0f657ca396b2664fc154a71329a84acbf13620c2f8750f257c298b712648c630aaa0a26a4f8791625948c89b2e527))))
(br 95
(br 147
(br 79
(k 7 25 0x7d19a2d6184c88a90831f4b683d16761ca287b27e5cc29c618ce2ac850bd13a2084194527644853a36106518c88ea13a5a828c9d13620c35873092184408752f20a42086709d2645aa4a10b2d43d85d24a0f21cc929391626045a89d4cc154831564fc0f6998c628e8d8159320f22149b2541cc25430a662ae5a89b1520e4698c309565c4491e1330f23d91b09d30cb9)
(k 8 25 0xd184a92124a4b428c9d4ac14695b06146db84a83daf2b9819c95162138b383d946bd8aa8e634c5540bd2b13a4185489d0ec2a21e45586f30646c539430ba1a49512b2d44f069aaa4ad3f0a90832c42563385a90634c5b8a91ec3a90227e4ac5cc90820d3f21c8d94f2543a84a8b214e998b91a69c84284b52b14720c3f92a28ea28588fa12a66828c9d4942545a9322dc3a825c7b2e44505189fa724a9331028584c89fa4ab282052b08a29cbe866a722e4aa98632e164b695936214e42a3a0975b44c89d1524fc5a82be9597710e2057129c0f695899af24a96b16723a858428b51d428c1ed6d26616c4189f9621cc4387551c28c214a727e1353908512e26cb904b9863465a89b1332746316d2dcbd))
(br 143
(br 74
(k 7 24 0xa29332a2494558a71554d43a8bb08527c2748f1515e42f45889d14e22c8715548459c27d771336b4588e60b696211c4f90e266bc9213265d48da721574cd9b05e90a22c5d98313a2c49b04f8aa4943e8b511e2c57317705726c2d4459061dc9909f23629c959460bb69c5dc4fc9ab0ea189c9461364f83bb6e66d0b092a6a5444c97314627d4709913b1d4958aaa7e46ca299b14e4cca9)
(k 8 28 0x3b8448b90ca23ca390b13a1bca907734c4d8ab09d20c2744509296a1724292e0d22984b89d0b22ac28e4e9723385c82893a268928b91745448d9392ae5184f8650d24ac5c86f09619c308770a91eca706308e154699390b226c558a909a27c194a709d214811972664856d05a9062e43e8a728a26c699972c427c790b90a2a9e1069986f2142147515228c50c999450f24aca705329e42c4f86108529d350a70c65a97a09b116484a887d232494a393a3665c8a31020b446427cb91a430851a166682683288504d42ca297a2743a845065494448b507d17a2a44489d28e0ca274a715499))
(br 159
(k 8 22 0x14e4ccbd95f11d30e5ad432321d4b98950d3186aa93b2ee1c2a396725a2ec418ae8c326611e4189f09f1e42549906751c254e10b90dc1ec470e126c3842a47086710c418aba3217750c4b07b6741a4c329c1fc829a69582651d2324b43a96b08e9063b84a9561064787b1362a49c8aa97234c4f8bb42c20c1ec5d92a4742f2418b52c22ec9910a55ca38a38a187b29d1b0834e4b98d321c11e4e8959572f25949a90a20cce88e8fe2ac4a8bb0a621cb58b5494216aa8a728e494b7)
(br 146
(k 6 27 0x2541c8b51c29588e9762145585351cc38a8ae62a2bc87094e5a4439572fa26ca68b71a64d42ee2d4a789d23aa38d31562dc9da66594b5945)
(k 8 36 0x951552ba5b49d8a3aa257cdf8c49912da4edb108553450d77346146ca9791c226c9a85b54d2c2574bf89aaa23844d854a422a2b388f14f57d331690c353cd19732ee57c4daea34c2153d4ac2ce9993d2aa8c9390a31765550b14f65c48451d3361c26aa7a8a1bf53c5897d11e65425699aee5649c94507f26a1ecbb9191a6514479334ec9e8a3af25ac53d5f08f1dcb299730e42d2d17f47438430d4f15257c51899a4229e3398715614c69919272474b594529c28e5452b0c628e6b4aa88f2b25343589b33668cbd95d32e634b796563caf9870a62acc19192d64ec398a323a5149c9791a6ab8871392dc55ca393b12b2de5890b34647451d8712b1562645a89509a464858a91364e4b59ad11e998d194728c0e651d332d65549f0b75cc69812b2755526a33470a8e12b53cb589a0dcc089e97b65c5188f30d1b)))))
(br 81
(k 1 0 0x0)
(br 71
(k 8 25 0x12a0a219c1bc771164e82c9525942549f95729e26c1b91b2c41d44714f23e9c8bb0772ae4f81a50529c126bb84e9620ee4f9650f629ccd029aee624338b10462723194524a1cc1b483176414b292e2ce25c3b86b16246cc304cd5732e59d4f1868584ad0504fa3e4ac7518642c4a96a2165b86552b24a3344d5192ca51429d850511dc29d050e62565d85391212b274b188553c4144a8832565a8c345c2544e49f24a24ca188512507d27d2b09f2a450d8d09d09d41490aaa0da6983694e20a5a84f9869397221c8e899)
(br 76
(k 2 2 0x55c45ca7)
(br 102
(k 7 28 0x9f91729e3d84b8b26b4c490b2ca47c214b10fe1bc10a4195610a4d895869254136144388632469591f07b42cb286f1624e83d0710f6136458ea12e47c1552b0a22f49187f0ea338958b117a2e84d84294e1dc918a3a2e4989e837a722725896e12e2acbb09aa2e2d4558732be1e44583e94e1acb593b08da6ab18470fe42c9f2e46191d)
(br 67
(k 1 0 0x0)
(br 65
(k 8 26 0xf22aa12a5546d13530c928552744f51928a1a4448ab10b2461568f8378c349c8b84f30a4f40fe4e84f0be4947086912a1bd2b04ba56318958ee13f2548907b17a4d84fd270fe0bc959170ee25c6d2144fc26c8b24e114379170ba3a8589761670f24e87717618cb28972b62245592617a2569295e08292a4649e88a45c5e93e0f6274828af07b2f43c88b1263e85e845d0524a0564f9510ea1bc50c7711642c3c9192742284f8fa0a60943e89b0d2114971563881142789b414274a889b06a11430c852f450c7d09f22c708690d62c43694e27a0e2254a289f07129d050954644fd2714f24e59d0b2d4b9)
(k 8 32 0x2545dc5e92723e694ca98524a514548a727217a30c128452721162565389315651c854144f4828ab17429c6b08b0ee3c8539621b429c578ab1261acb504b25420aa78770ba5cc1dd1f0772548c850c9a8d329c10c4f0772d4358539621743688b9520fe4a87515e9584287a10a4db1209b1d5650428ea8581e44587d4ac2fe9e91708e48c3b8890d25649091908a1b42794e1ac8f8970ea2ac48cb51364f8a187723610a0ee4584da4a1e419c6f0d68f899a1645c2f45894e2862664f96a27250c499632e61dd0502549710a1342d8ee4fcaf8790aa2be66ca709314e1782595e1d424c6b05949c24d711c20592549b07087724c6709b0d21364a84e8b62d49f04b93e16c25d5f30626c630952c41ac7f02592e164b99862ea8ca563d8928a39392e64b4929230ae49d050a72f4b72e40f625cb51021743c9211625d91d)))))))))
(br 139
(br 113
(k 6 24 0x2562724a8771391fc408930b7264438ab23e2ea2342ccb70fa18c5493e10a488890438a3514830af97a5bc2149f23e5888f12e2a2246a29330da5349c89996e5d84f98627430d6506997a3a92508d0bd2dcad)
(br 89
(br 91
(k 7 20 0x4108293a5c93e13e4882886617a2686910e2c4368d314730c415130ca17a9c8ad93b24a4e44783f87727c1e4bd0bd5140ca589251342444f93921456cbf93910427253ccb9332a2a3a2614c2151933456ca28890bd1c4929190ab53c1948f2c22646995a12551c33461ab6464b085c97a9a83324f97208526a5ca0a09f2e4448da54c1c811453ccd23221cb0a6a5646910244c9c94515a26571)
(br 112
(k 5 10 0x8a1a6518cd4d4194ad25619a13e4aa4a26411e6689d30c4d51b)
(br 93
(k 5 14 0x4a95a1344c87d03514516a1bc578a2a6aa88ad10625c5897a414928a9)
(br 140
(k 5 19 0x16212e478811121b40b95144a99a5e4b497d106584a6965214548244b119a4e8b52e234c568af)
(br 97
(k 6 15 0x971c4829272962a212e6691e2665a84d4712da5449f09f2fe358a886b12e4c819c7f2c6264269621474fc63095a0a5484d5052bc5fc87)
(k 8 27 0x4d13e11f21423c4d15613a3f842ae60fe4f89c95a19aa2856ac2588b1a4a14e388274b12042748912d0cd2b4a28bc90a4d46503790a2b42b4cd0a61942b88f1f40fe5c8588c64a85689f24a254256668890da1f44189f29c930cd23e4385c96a2bc4c83f85187f2c623eb591b27e11cd583f17229647c4e52b57c2b58b2b655c9f0828cd29e276b194b2722e55122653495aee0e207127ca98a9a566a4b08b9544a713f2144ac4fa6623e17228c9595b2d6122ba95716121c8f8cd12a4fa6a2a2151415531062d42649f1134cc27c8509f2b43904f90a2b4b11472ae159214958372962c4b58cd08328c9f1222be53cc5a7228e4e53f01bd472725fc710e41bca69322965681bd7f21c27c569332d60e44c8398e21941cc7710e44c5f49c17c28a568b92b64ac5157f1022444e8851fc27d570a619c269331324b82b448a3e4ac5c9133061ac2b89f92b4144388295e4d4d32f42c4a9))))))
(br 92
(br 112
(k 5 18 0x2ca15ea297934a4ec2298516513a9a91b246214928579a64fca38469761464b913)
(br 91
(k 7 18 0x296b794f28a24620a5154f2a64cd4731a20a27e2464ea9ebf8a788f4e413a4f91253861ae613927ea78892e64285383c8370c64295a15b51c334ad10a4ec519734943a89f94f0912729692307515aa889f9051122149d07920a27e1ec510d22452544c29e5381165387529a9aae22b519)
(k 8 22 0x5f11f2bca684b9a615e3f9671052342bc932b65c423417a3b90a464548891225384a8bc97a51822c1d4bd34c2a4a88f617a1792516a9585885597a4f8998d313f0bd58c2f58f112234d2a8a2546152b032594928b52b408b2c4d324a2d43d85ea0a17aa789524e1b42384b8c62248c89f11423e1bc3e96228c2a8b529a2349f8a90ee29c5797605451f15e8c98f20a5e4b10fe29c5a9270aa1dc0c88d0da2a48f14d20a15e2da9a95910a5ccb1232594898b524a2b49d04f9350bca5a5150510534cbd2ba09415e468ea28a22857857a0a14c558890d2518b50af23c27c970da27408d29c478690ea28c8f956429251513345d8e21452341fc4e92317622c298a94141ac7b08f21429c3313f46420a4e88209d23c5d1a62ac14e828698ab2364288f24a3b895828a965a85a8a70c61fc8c9351a621455946135234b102348f41409a8294e2ecb989f25cc3)))
(br 90
(k 3 7 0x24e4951310e59c5789f)
(br 78
(k 5 23 0xea34c29c9f0fa5844496327620c959191864d4548af2ea2ac5890512a2f48f94d)
(k 8 34 0x1452ec12d2dc99939276a288991f15e2ec5487d2a214b23e4cca72ce15219b6b48d19b49c998998ae4e45649ca3e2ac4cd672d6898918a794ea989f84fc8d44c9991f56c1768faeea283a8952c4bd0b759428a164c694b07e59c3186d0fe0e23a8459625b8bb23e28c4a99a05b8a5a66a28950fa5386b15218c498af1462c49f02ec29c552cea894b24ea296512e2443289520c2544f91323c16e1c44299a8c856d4527e7082885397617c4797315658c3188315e0711325b8870be18cb788f2c62bc54a2659c5197713e2548f8574942ed2b2b42ed750954d412e0fe4fc2dcaf23e15e9ca263842dcab12622653847d7f14e4649f29a5692b24a21cba93534c8285485197a23cc3053cbb0fa4e48f92b10aa584944988f15622c3f8af23e254ad1322042e808aa29765e42d963256604b691a5dc3e86510a15c34a265d4518c326a41489))))))
(br 143
(br 94
(br 95
(k 8 24 0x5e4a284c90a1d41ed350ee0fa5a89b03196a28a4c93528616ac88599362d62d49aa8e11c3f92a15226c4f83e89b2d4a2b5213b4cc4104284c8c64389708e242548d30fe26c6504f92a1344e8b209a27ca304a93256849c4d8b31461dc4b84728e4fa9e29e29e938d32861fc4d93513a5c89393f44c13e4f49fad62d49594529e4cc5c810ea192a34c4f91d4ec3b9671064588e93931e57c9e8cd26a14cb383c9a327ca186b0ce28c4d94e08316b4cca194e2c4208a90fe0aa3784383c94e0bc7b06f1740bcb90870a627cad06307b1fc549160c65195624e09925422c15499654af8b11029c96715550c19c2d08214f44c27d915145e45904109fa262d459da91f55117d19157ca899a226488b58409270525a93928a164afa3a1664fc9dac22a257ca58b594f2e259ca391d242105552c26145dd45286b684c8411755846a4b54d411365cb595106e1144d55527ea79272e50b)
(br 153
(k 6 30 0x4a850cab1669e86527654425421c4a9a11624e4b498931e5dcc194b0d644d7f0672cc5489b0d36ecc9853286136c8a8a0ab1c4b504fa8a5c92109f4d42ac771232ec614e3)
(br 87
(k 7 23 0x13210b57ca38970fe4843c96634c57cb914f61c42d3f0b395a9185993f246a1851c3f96648c6f14715248c9e9834ac57ca3a6a0b529e4ac6987f2cc918a795a146264918950ca14c6f0f659d3b14312e2164ec91a8e14c3189193221c8b07514f2aa4a9c6028a56aa25e4af89d2c62c4a59672eac3a462cc9c9951364ac9a8b529e538b38972ae1ec4d85310e184ab)
(k 8 34 0xb3044d2713657cb19432460f2589563363b86f07f1365b4549272aa4f838a6a4ac3294e246045aaa5148989b2422c4ab29c4e88511a5dcb905c94e228918b326a1bc5314f4ec01146721c9f1c4268652d415a4285909a54426c950ca1d49a93b15218c438b525c2d50b02092b03f19c2d53b0794747112e12a2b89b0c60e2438910ba14c569430ca22c7d10b0c626c4e88b12250c9a93b0a6134568970ca4c8459c613e0c65a95f2764f4b585315a53c329430fe25c4583f95611c5488d0f61327192313651809fb0e63cd291d544be9892725e49094b2b44f86f152554a72da26cca97512e5ac5a8631560e29d84a9c613e9a90b0ea5d8d3))))
(br 90
(k 8 36 0x8713926a474a390655c632560744f83d8e62261c87509f11c5386b02553b14e439132562643a9965f821c950d620c2f91d11e0744f8a722c18d230af28c368ab2c426a1d44f91d0ca17e3988b09525c918a3156588a70be58ca90aa12a46811e8596133228c368ab2c44f9712c64ac328970ee144469572b629c9b0e22240d25185184f1dcb902fc952c43685113226c4487111a48cb1843172154bb0a32b45985c8511321dc5d8871021f4c18652561c46588f14e66925)
(br 105
(k 4 12 0x2fc27c2c55d2b44792315e2143b88d0ab29c9a925)
(br 88
(br 95
(k 8 28 0x10e22c2ba3188f0872442389b19c4ecbb24e55ccd89ea560c621d972543c88587e114254ca9353224749908f2aa1ecc2887272328a38451162143d95726a54545021c8b29e49c5d89d25659c9528e2143c8452ae2647509906710e5849e95d0ea4749595709949c0e8471363e9a509eafa1e48e92b1364586530abc83e84c92a51419d5d17222c20ce327c0f65444f935254c297528a19421c752ce1bc7199625611c545391366148ea661324e45f48b0c244c2c98528a27c9987914726648815cab8a38de5e4938b590e27495172aa8bb23a55806322c7b24e4a8438fa0a450d8508b2acab9470aeac26a49388507f27ea7a2612a1f49f063226998aa94510a5c83d9192661843c8438ea27c1c99656825493a8e27ca7)
(k 7 24 0x85855c3693e5587b11a2b42e4a70af1144c887095018d232544f8ad0918ea2548b09f1ec254991195555d0f212ab584684513e5ac6691913637843a662ce51d3505687d11413e51c87254a709f23c27c4e88d49ccb0ab15e4b81f4af38c13e5393315226c3188f0ad16c5d89713222c5589d2cc276468cd09c90e1ec9588324e19cc993327618c3a88f2544e8e321625c650458b304594e56875334408a911a2543189927638c85))
(k 7 25 0x4b93e4c81a44e8ad19c2384c92e55c3b9272f2184bf2460ee49c2a44e9350992bc3785193e5e422cad2ae26c71a162aeb58970da234ab056a8e49c4d90a12713e4a8ad2e424e0a328e4fc51d1323628eba93542ca197e09942d5710b25c5996b11e5599a0bcaaa4c95d0ea55c93923102274468fa2ba2bc909272864fc3288597e0ad196ae8ea4f4a293521c49c9a95d494998a7)))))
(br 147
(br 95
(br 97
(br 34
(k 8 29 0x5e82f50529c59932464298b70c210e2c83b2b21a46987310224451c4d0a70b225cac89105b84729c438d205c2e84283d20c1a8270fe50c2984d09112b264b30592f24082c97a4649d05ba4a208514830ba4d44e91916e588274852e42f4349450b22043f8ca14e2dc7b0698532144e9351122044f8650b90149294617a2cc408418f646c2a89d16e28c4f96a0632321843da56102538911321fcb285d1625145c8318ca658164a70824ec5988319627e4f96b09d1f421c650b318c8c9451512f424a5b9a30f62f44f89d0d620c12c19c4e94f2860a4438fe0d4cb96b0561541c89f29c990cb2d4cd)
(br 190
(k 6 17 0xee26a6685c8a726a5e81509909129c550bd0ba5885e9521325a85c8851042e45a8610358fa5393e2aa6585390210a2d51d0b51325b4539125942ca9f92d3064cd25)
(k 8 25 0x33477026a4c89729db107a28c244b90912ac1f44113a256b097a106106828b713a5981721585c8aa3e8b71464f881065056b294504ac4faee4ecb58490a21042783e9025e42b17254c3b94749414ca90274274a70ab494168690ba1944880f972159390ee2a5cb224022265b124a24a4e9512d41745846689916a1599610a23634c1349d2ca11e4fd0519610a418b10cb194204530ac29c891525145914726a29c2c8a317210a4087728a1ec9c869ca38630de59ca885514e2a41c9724fc8e88293a20a2684290e06529c992f419c4c93e10a28c244a909927ca2a4a13a554694b893e4782743384f12e1a44c94e2041d89115114e28c4d4bd13a4144d1660fa4f99a13a1723389f2d428c539550b22a427c9917210248840ae213a24a4f99a1323b84ea0a1c52d53932d97)))
(br 91
(br 90
(k 6 15 0x20459cb09530bcaa689aa215a274a98ce102d59390a74fc2b48996727e23d1b1361322044b88f32c28c5489a23a5e89f)
(br 146
(k 7 29 0x23a544772420646692d2fa1549a9450cd58499077214122a38a21794754d15360c3d82ac4c94d2c20ee4893a60c1a8851a42642911d09d1a53b0a6a3a4085349110430214466966154279450fe1ec5384c87b0fe1e47710a5685691d2a4152568ea09d1a42a4ad2e41222e44541409c348cd28a2141144c95a4149f)
(k 8 23 0x1722a4c293928a13a8289a8a8a0a2f4a99190ea13a1644090515219c5893f09d2cc1ecbd051c594cc9f53c5b51d1c63783b8a932c23cad028c719832a651d3539a5e489854c69156aa84fa0a13e5c93a194654a92720b9554c098532a1fc8e891266194ad0812c44d451c9995125a144ad0850f23f8810a990e274259561341ed051522e4bd0870852f48289f33428c548811360d42689995a2e4448b10454154529c1944884ea3a2f4b893b29a27c9c84d0c38475870f4348ca27c2cc4d9131564e434891214654cb554215330811523a84486b1024743189b19655cb68a309a4e43a885514564a296d0aa594cd05317a18c68ca316627c9c8e30ea9a84f8b141499)))
(br 85
(k 8 21 0x26c4ca9e2165c8b111e224112264434142862187911e28c54c319832ce5cd0b0992cc10cbd2543345e8fe12a568a79c621c122167514bc9432424a88f61c106254588691724f8390952444d8f215142ccd23a26a2164a93210a535051524e53309920a7342c8e689928c1659513510420c8e8912665ac438950f24484c95a4e84089513a4142448e95f15a33413a999472f4850772640831e4bd17227428869102224488990b94149f29c2ca8289fb3626cc194b26a5e454d331474ec969452a26344885c93e1e48e8cd0952b525)
(br 146
(k 2 3 0x1874ecad)
(br 94
(k 8 27 0x2d47193316f03396254c56a8e38c54d330dc8ee5385fd474740ad1ec9d8e32e62c44e8a912e5ec338632fea38b216a2090e1624ec6f17228c4d99d29e0f651cb38afafe0555fcafad62665c80950f648479256998aa0e6338b913a4b41c84727e5389993626618c6b14746c2fe2a5330d69d8319662be698a30a396a2644fd6b04aa6a5149ca661a32557917228c8d84aaa6b9853d531060f655d331320f6bb96b08329c69ade4f85e53b1fc44c128590790c9ace3394f23a4e48989d4cc0fad1b5229e44da712d2da113265555e44ccb487f1362449f92d2aada853c9cb0a1d4d484caf212a1fd951522757f14f28c53d1b041afe5e4569551a654cda8e30b0939264a8a26132ce87e13f44cb891d10a27c8d8670a359ca784f87e274b509f2e50b)
(k 8 25 0x2545ac9f8cb18c4087f08713f42c0bea396a4184c8ea1042d5392322e428e428b54cc2c88581496a8e88e92212aa789f94e4ac0ce1f49f90a2664e83190b2d42d499aa60be42c4a95753c53d1903ca6653825c951644ecb909d32c214d327cb11461225143982729e1545c827d551521dc7d0b589f2642a89614428a4c87e1664cc4f90e28a5642a84b0f653c968b959428e5894e2d4ad04c89515525611d870828fa2449692b7042544ac8129a46c9c96a18d1f4ac9852ca5558903190a2556d1870742cc1d50b53c614829a612254c9b0439323f84f87f29c254a78a994e8c962bc8cd))))))
(br 83
(br 113
(k 5 17 0x11d0c328ea29132be2a4214ad0be244958af966274b293524a23c274d3)
(br 101
(k 7 25 0x468b0887187234ad8a5a3228e274992725b83292616a3e82f1869f9710650b72747f0991225483fa0a0772743e93e0ce2784696123c30c8284793a2d52b04f93a30cb30369224ac4f8550fa13e4e84d8a25149285b8912cc52c194772566184389f11e28a6188e28a9189716a66807c2d8b12dc3e8d308e5c42c94511a25c264328ee0b439aad91911a2882895213e2c47f0a92d4ad14724627c95)
(br 183
(k 7 36 0x9f1a620c1521ec268690fa63492a0a5543689711e1051dc851120cca894713a618cd07726c8c89095a5c853c90848a0a20cb9091334b59470d23c88285c97a5186983b9864985eabe204584ca95f28e334828c32c41868292132a1e46695f4ac5549910e2d489895)
(br 89
(k 8 27 0x650852ac12227cd98932fe4845597219454cbd2722a4b710214f4144a86517a5885891e09f2acd30a396e23c3e8811122a45a89509f2f44b0588912dc22448abe16e4787d12a2d45ea261521565c8558913344a8bd50c16a3b8d347451c4f91911241857d4703f95715711cbd27cc186910234c92a5609153ca3025a8623c4f88921c17c1c51d0fa0bc9907f09e13a668570cd27c4983b9560cd2744704e8664488108f2c48c8429522642968296e29e50c6b09121cc3)
(br 149
(k 5 21 0x275255345e98530e464969392a228eaa8ad2e453d350a354c4789516a3344c95f)
(br 91
(k 8 28 0x5e84faaaac8aab2a6044683281547910a5ea8a23c448b113a244113214ad28e0f23987b07924c9982f1462462f86f0bd28e3f88f023d354cc9187f27c2f4a896526623d4303b93a2145683b91a489190a788a27c1a8550454145592d272a29720911122886914d27c438990ca928144b91792349992332a11a4d54d11227c32866a4a0fe228691351364e8288e624c4c88720a3684fcaf9532f4ca9230da23c588bcaca0aa92a3a13e1ec2b47332a24c998b124a4145191d13a5480ee4295a44caa8568da2743292514621c1dd0534c27c929551122445183b88527e23d0530c5a881)
(k 7 29 0x28a2424284baaa0f23d97a10a0ee46a0a09e2286f1122443485c9260ee3583c9621943e82c4a387b2a21a42f87926a4942895f2e46d1512a44080851e49986d2b49088d0d22048c88920a30cab1222a43593e13e2149d09d28c654950ad1392f42b49f146254cd06190a6982c4b92ee2a48f02a87f59c4689d1122444785124a1b4870b913e5a899)))))))
(br 113
(k 3 7 0x4d49293928a2344d8ad)
(br 101
(k 8 23 0x2a64942a65699b0910936557314b1d49c87b14753450d7f2ce03e9d85a9511622a4a198748c2b4d34fc494970568b317c4087f19a1d41c4b557c23a4c8812341142b4592da34c9197f11a1c49f0b50b5194a987724a99809d1951d0d214482ae66141b8751721644f88d23c2d4bb98f12e50ca989fa464cc2648f0d20ee9282f86e514298591392044f93613915a5544fd4b2d51914705b5fcb795512e4e41948f11927c1952305894b4fcb096a414c3)
(k 8 25 0x29e4c853c994945e8a90bd1944285fc2753f494af8731734cc2094f11e4641bc5332229e588a905317a5696609953c2648ea4a48c9d95550c44841429aa793a9283791e04288911e8986d53c750cd13b2fe29ae623444cbd23226a4949b09f14709d27c379192cc2449b0c624a899434cc2b6554599451bd3908f07553cac89f17a2145889b2b4b912508f13654c9193b3344486696215a4e8651524d49c829aaa0ee82885139234af88113e2aa5eace05333660cc790b23caf89f04793a60d2527e6980b62289310e2c43b84e9524e4c383b8662645fc9709919a4786f0711124f966234b398611e44c3b9450b619cc388523627cb5)))))
(br 133
(k 8 22 0xaa8aa890ac25f4af9912d65a4a897a4b42e53519a44c61cb509517f3466186b13657ca1850c8313627cb591d18c378254772be65c698f607b5fca794317c254b914725a8983587f1361bc4706722611ca19332ac5544ccb923a2b45a83fa265bb160c32662ac7716a4d48c93b0c32aa26c458618ee51c156215474cc30c8f1a6b389994317a17f50da70fe2cca984b2c41dc2cd4711c2f4b3a9e0a8a66a392d44c2ac588671bc15aaa94729a34c8e8b30de2fe9991912d1349d8bf9552e46193516a5b8a62ce2ca2c2a694b2d25d57f2a217aa295d27650c48899965042a8690a3a22646cb517f4645d45656528a9685757f15d5e4899211a650c55aaa1061335fca296515622448a3a46c478b72323345a92130c0f6aa8954d4870aeaaa50c5d4aa96e1843e8bb97a4d45dcc31435ac674b528e9c84cc9097530e564a291d2c4266bf95123a4d4b5a8e2e43b89f0de13e51cb529e334bb)
(br 112
(k 6 20 0x1322f42ac5dc670fe4648d95a0a227ccb0de50cb585954714744ca29212b25aca79192864f49511e4ec2a6594aba4a4ec8caaa2aa3d8a1abe2669582f4a730c2265688f2d632cbb)
(br 93
(k 4 12 0x28e2ac4f92d0ee334b58a71364d48c933)
(br 157
(k 5 15 0x2ce2d6a39792be54c8c93305495146c30d670a94cd7f08f34ca784396e574bb8bc9332ceab925)
(br 137
(k 8 26 0x1892a2438b313a5a46595d4cd47132554a989e8a92669093913350ca78a78b126c4cd05143272969252f606729c4753320a1d427a8e8ab5442668e9530cb69c55a4a27a554a29052c21d4a797308a5fd9b1a71652aabbb1e0a75dd2117f5ec49499b12065aaa1fc9e869156514cdacac183a99746c2ac9995509652c338992f646c1454cc875cc564aa94550c474912c21434cd5d0bd62cc1abe2ca2aa3a8afaf22aa5e8810d24146693d4b42644ccab0fe19c318391661148292d055aae928aa8ea136298ae11d2eabc85aaba9c8335652ba6448e892972214588aeb12336598aba8a28a909692be5644845695d152414ac8bd58408760cb2973196584a5a4aaa858533164242b0a3623a4884e8ad2fe5dcb98a9112654909051669e85aa72a396e2662b42b4a724a6992b)
(k 8 31 0x4f4b597b29a6ccb094325652c599730b592b46d870a91352aa4acb09791a66445c8b711d2d62dd3930c319b359c13a4aca90c626c9a8b366c60d8f2ae484568a1abe14e272b586310652ccb8ab27c1432f51d19a26c5a96115a286a789f14f1862d4bc96e5cc59aa626a57c544c32c22be95853aa626a5b94f4cc13e318a913655d770a685a9791664cd513122b482a564e4172c591d48455c632be3069a854aa65dd470334990289472dc9d04312c4ac6f0ea1f42649f0a920c60c9b15534d1b0872b41a61449d0fa2b431a7a28e2984d4c31a620c3787b19a18c3a96b2ba3f99614326c9a9330a951c54c7f2ee18c9528a16e54cae8c310e6045bd3517f4cc8e9451575dd190c323296925))))))))))))
(br 140
(br 139
(br 106
(k 8 25 0x2e23349f2c62a429627ce0a5a176a289fa66584ad13361441c5d8b515228cbf8b131a408a2a4647c938968bb23e5a4b08a315634c2ca5e1165145d91f24a9d8839454a4515390cd4d41765391f2fe58c5487f0de2143c89716222c5789d14620c9c93519e4a829c7d09f254388971122d4634ad13a12a6148f92927630a9286d296b189698d5444fca88cda5acc8a295230a25466a7213a4b466a6a08994a9681e495334419752a214ab289685a1a44085d10a2264e8c308934c5a8a908399a274590fab896616e152a29692ca1f4cc9391462ac698b11d44d50f069a262264eca8a4a4d52b)
(br 102
(br 74
(k 5 15 0x2285c93a1c45290717616cbc96310e54c8988d12b2cc33d45)
(br 86
(k 6 20 0x2dc14b4fc9788f2725b8478b32949985d1468387510a2ac8f89d9232664e49792d12d2c4a29ae24a5c8929c25c42dcb5)
(k 8 29 0x16611a29e514599670d4234772fa1b41dca28a7176268c289f654ce8588fa11a33c3d85996eb68d28aa14e5148513510a2e2b387532248c9599d534a8848c7d2d4b90ca15b4d45398b166194229794b45157513505156d4d4a78a32a247cb90aa1564d4958a713e234b515d1f42dcbb05aa9a1b49a96216f4d5710a71945349a9292e2544ae92d16a1c4838a32ccd70a705894e17c598910ca6b8550ea26a2348f09a1565d95b13a2c81d44fcd7514514773325c436a260ee162514b333247c3a89312e4ac878cf2da23c3694a02cc6ba7e4884ea5a5149d848ab61ec9788f2460da4bc968712da5143293510a57459c912e41a50f2dc35d132562ec1147d07d17454c9196b2765dc9594a26a2e4899071661b4b54942149a94511a2d4679c228a2a214ea693b2662d4a285f25eb197f1765c42cd3521e4acc3)))
(k 8 31 0x1762b4b292925e4ec9c94f10a274618b705b8478a32ce25697aba1e4898e12da4ecbe92d494429852e24cc9c84b4b89232664ec9c8368f25844296e13e52852cb74bcd285d16a2ec5195a47cb909598b25a4fca7a4aa682284fcad14e5e44289d0d35fc40887146928b317625e6187d16a3842ed3b23e24a9493309f4e5070b723452c2b4b71861463e8618ba47c4b4b30f2614bf89290e25a8993911aa282569293e134b793314e164408b31762a4ba87910e1b45b91f25a34d35044d2513e478831765e42c91f13a55827c9789d2e48f9452fa4b4bc94d2ea1e45b99e22620c4882ba33cb796b584bb94a27c2c93b2ca2049a94f2da1c45187d0b5534baa4a2ca5143490f2724cc85026a528da5b8852e41465a8ba1654b48d35c02299e5c89d16641c3888d226ae96d15a2ec9692a0d72dc4f832972254558af1072ec2e46b82d23e1645994e25aa287d0b92344e8852ea614408a919e30cb1)))
(br 149
(br 112
(k 5 19 0x9785c99e50cb18c3276534b6a4a2748d94f2724cc43c99a6a3542d51f09f23e5992d)
(br 137
(k 3 3 0x1261552c52f)
(br 82
(k 5 23 0x35d2f29a49cb688321e26c5392d12a2048f8af1761e44282ecd7136518b119a2b4598d5)
(br 106
(k 6 12 0x9a8c309f43c9d8a30bb33c5b43c9952042da4a96215a50d2f16a2aa1a447c9fa3a1629388d2a4154598b119a4748b)
(br 86
(k 2 2 0x5751d)
(br 74
(k 5 24 0x939253342a9790fe0b458866a6a2a43899e19e2e86793629c33ccb15e204919552a6234b68b3)
(br 70
(k 1 1 0x135)
(br 66
(k 6 28 0x9fab652c9c97930c9296f2aa15c999851522045c87712f23a224b50bf1ecb68a312624a2d449a4e19a539231a647c4d8d7)
(br 84
(k 7 24 0x5740e20ea4e8bb0fe1ecbf10220c5545389f15e17451912134c28938ca15b4bd3513323c4d8979ae8e89a81f50f22c4188929616c659630ab97e4e82fc4d4c3475a913613a35c8f32a928910bf0ea5c82fe22cb195b2d42d4539968e96216a2e4930b524e2e4579351ae47caf8a32cc2fd6d)
(k 8 28 0x9f8c64cc0fa5a8a31a4495270cd144474b114e618274c324e29c6f0ea1ecbf07109f25e30c1749d2d4938a70fe4b44d41ec24a9993e48ccd2e41724f8f21941745a9120b9334910972ec27caf0912aa11c4b8ab96a49cb89350821343c8892da29ca304597258849c7509693a9a9850f62c99e19e0cd27cbf26c27c9a8cd16a1d427cb125e65827c5a87512e5544e8d319628c578c32e49302e82746714e13a93a4a2c4329864ecb88b92be4d48f8a32cc1e40a723ccd0de34c968b313a5c8da09f09f0bf19a5a97213e618790a20ea4885a9120bf1a4a715e13e6599e54c4d8b31463b89389f0f21dc26849ca587b0ee618bb13525c24a6794647c33c659122c43296a2442d4a72da26c4992d2042363a88e8fa17c2288915e1bc4d92d1222a24cc9f0f22ec498b69622cc27d5307148cd7))))))))))
(br 154
(br 106
(k 7 26 0x14e548972d6162bb8a599e4e49f96f0f287867a3e4bc9693323619e4bca98791463b88788d23e16ea59450554bc5893e23e4bc3892527a1ec4984d12e2d44599a658658cf26c27c5888b15e104a99431662dc2686521e2248708918643d670539533064bca599643c4e4b111a19e548771764b455967254ab90b)
(br 150
(k 5 20 0x17208f3355b2e668c389550cd20c9488d2be5b4658a71ae25e5b51b1025945794f)
(br 102
(k 8 36 0x29c4680b929d5f11a1d4bb96e7349d85f106584b396d30a4a4b58599968789989310e1744796b14c3088b2b62da32cc28d71992151f05b93e5ac5d87b42c1228590f23e29cbf0d708b4f451a5e17229ccf0274b933c4f8bb12658c878b319629c43c69254254b50a59532cd2508514e5b4658b70c59968798604aa161445d97e5b43d95f2ae23c538b905a9862e445a7a24cb79331ae47c9788d19e2163a8e21462165589a13916628c5a97e1d4418a72c62ec8784aa3e708a5)
(k 8 30 0x62ccb06557437871163494b596f15659c57422a3e28c52827c5916e5893a8e82fd251362c45b9391221943690a2542dcd729e53443cb923612a47c2a44e8752aa224a6869126ae89c94d38433d1b1360c32fcb317605d33c2fc998a911e494308852c656c1e93e5545d8878d224c7089b01c4bf17225cc317659a7a04e9722e94b2ce21c708811663685c90f29411f2a48d963166534b91122bc5d94b14621c4e89b186558274e129c29c514bf2c428630d0f1462bc4f93312626c528ab1628e81168e95226c5591b0d21eca689f09f2e4538a524a54cd702fd0f05a26c6914a0ca8e96713a534a295b2dcb509516e27c8f95b2ce46c5c91a0d611d1c45b94f29a2e4554ce94321e53c5c93a1722680e2d190656c5b93310a53c8f88729a5997e2949786d11a2550b))))
(br 159
(br 79
(br 106
(k 7 32 0xc30b32d53d14a52c548b115a2ecc7a0e59c0b29496e1ec32d7715657c5853b13d55c52d552722aa9388394f27a2feb58ab1864ccbb9531024e52d13b2bc29c5d9292ee4ec41ccb15a554234a951449c43cb74748d8a295547c32c6199e1532b49984f44f32caa8c323a978afa4616e49cd3)
(k 8 36 0x5543e8938b716b16749cad88916642c4883196e1d4699332fcb99230b547c30c8595626d1d1232c22dcd70cf25e56c998d727649cb91252161ed450c30c3535070a6972528998a592f2952d05f99d2724b4b72ba1165745114e0140c8288d323a528550a95143e8b50ba4f44395a0ad1969288115e2d43c83197224c428cf1a630c4889d384191514ad16a214998b330a0fa5294f20e2e4b112d23424a568bf2542c41aea28418792b66643481d27a244598a70fa588b20b741c468830ba4ec9697f10e4ccaf9b525e46c9192723a1ec8f8b1274244bf0458ea6649d9250fa5c883a160fa4943db5a1ae558928aa24a514cf02892236891ae22e213a1454f4a71ae1ae5995b0fa2c8b10da0d71652518547485029cb125e42cad9450ea2e49289799e24c468fa2cc4284516e5a85743697105f2d4b71625683094a28a0f6678a7254cd))
(br 89
(br 106
(k 7 21 0x9c91d0ba1f44a89390e24e5694525a59cab8831764cc4f4b090f16225415a438cb2762c25baa65d4939550694b42b5452be11e494bb41c4f51b12744c41c2ed4542c1869e9ab342294cb95122656c43d2921657c8d93923a578a291d47c44cab)
(k 8 37 0x14a11317e4e93328a2266b82a52721e21e44cd72b454d0711324e53c839625b892843ca796e5f90712629c9c9292d6428bb0fa10f2b50b0589564a85f8af2ae21ca28a72164cc839862e4102838a92165c4aa8a52964e49389515a2ec5c91314e35cb52362168f8928c33845742fcc304e843aba8387910a15341c379511366b4438a55343693315a5dc8e9271762fc14aa99ae44d25052ac64e56b05908ec289698557c13a92a76030d0f2c248a4a2148988f2d622c9991b29a4ec4e8ad24c54c5291d0d20c4bd9332364e4ca91f059614ab10f1741950b0791862142ca8a2d441ce10948c32662cae212643c6b94521621c7d09c9852dc2455d2e42941946d28a32c1885d29e23c56889aba164b105f93d2ac4990f254cd))
(k 8 32 0x16a09e6a94d10e2fc2c85a8d716e2948f9131d42266b93d10e3689290a274418928a71726197d1620892dc498d315e5d4c184497e21c419670b712f354698832d65748f0918d62fcab8872ea4e85f8c31aa538b79ae1ae998af8d19ae29c418d308f2fca589334e60cb88af13a8984cccf1ae8f89b1561ae29c6789d2c42a25745394d28a35ccb1642244f49997e5ac3d88323e26c498d51864285a42c45392333c5d883136224b196a2bc618fa16e52a3a13a2d4588b91ae2942e55d276535070b720e574a68a51722748d12208f2ba2e460d511ae514a682997e16e2fc870d748cb08a2b223025746a8d38d521cc8a7a9285c8d710623c5d8a997e1ae2fd1d10a26cb0a665ac2fc8994b2d648d4f14523411a24c4788b0da8e93d12f3542a8b92d42fca285b9aa5391f0ba1f4ad0ad14a2ec4687d1565745f8b525410e2dc8999915a34c488ab2fc4e9072464bcb092929a2950b)))
(k 8 28 0x19a1ae30a5c4cd49c25293a262ec19693a3a1624950f0aa95d1449693323610a348891021743e97e24e544b19292ea34ca593917e2749d892a6651435d131274b48d85d13e5588e8549552fc4392925a614b888ea1e58c9c945172294c312a0c3abe43d2729e494d50ad8cd30c898d72d42fcaf1c2030d2530ab18bf1962545c89110f334ae8b12e2544b59974f43545394b12621c948b11229992713d55424a55c9f5142b41bccd2e625c6987d2be24a658bf0e22bcaa89316a6b8999c21632dd1312950c9ca0e11d2dd0b)))))
(br 146
(br 139
(br 113
(k 6 20 0x9689392d1465692125651c9d85d09f1521a4488653245987512f34c53c850b31f4594950a52424e8548b316e2acbea8a15aa68c3)
(br 107
(br 103
(k 7 15 0x2eaba14a28ca92461463e848ca92641f48502ea6aa682e5051061742d4951465b4908e213e2a4648851723f84a96d1468a85da5a13f25e51d6314e5ac9d8a3256146a79230fe6685a8930e248c1dccd27653c5196e09528c328329264ad27)
(br 100
(k 8 25 0x993342bc7d12f1a65b46156f22a4b4189692f21c4121584d319aae8b08a32261443caa22c2d185752f47c43c97a4e30aa089f92f5dcad04fa422ac828a313234c388652145749106696e5a89f8a391354c2b5412a25f4ba8a9aba1324f891b5221e13e3e90e2263a89108f1a42144f8ab2461a8b38e21262c269a5e25e2422ea2a21e4bc8996a0ca23e569463520445689a54851553151316b5854a0e0ce41c690ab23c1f439a5e15234a2394613e1944190e34a21d3b07f0a32b523254514228713520543a88f13e6540c81145592a6694d0ba2a48a84bc7534ca08228950ea4bc32883095334268aa15a29a2a4418aa34c3a90a07e2bc53c5320e23c338830de3e8668d225a828b20558e21644acb33344985314a194418d328258535)
(br 74
(k 3 4 0x25a4ac5c927)
(br 102
(k 7 22 0x558990b61bc2989320e132568a52765b80de29e979565b881122156478a50b716c1bc9322c1bc54d0f1263285b8812ec194478ad17224d270ad29c28c2dc5c9564ec52a6a14a14a569770de22c9a8379725ac2dc5697726a1bc5c93b2d6174930b741c5a91f146599230510932e44887f0ba4d4408a527c9587d)
(k 8 28 0xa5011418448c794b4a50e232852a2a0f23485290225e208af15624c53c9113e14a5497d0a51d42c88529a04f14c4789f09f68cc58a9ab61a63984592605e598a908b165644549a728a23c3997b16a89824c8b0ee126698731662a45b0459a614a2a485132584264332da1ec4f88f1ac2ac22d2f21c4842953f43c594bc95122a514a690f27653c5fcb39529195a077294a312f1474b45989f29a13e5a9410b28296e1742ec4f88116a3e869858429c5921e1bc4996e69438916244418850712a42ad7d1664d4b694d0b317406f15a43c499165b4579052dc3983690a53c3892726a20c2e8529662a52106f27c4847d15d2d41f4969512ba27c489451524545a8ad28cb9)))))
(br 154
(k 5 14 0xa39652a22ba5a9750951dc948412fa584214590ca22429cd5)
(br 131
(br 112
(k 6 19 0x8716d0a52e49512e484a28a39462ba348568f61342bcd309f4bc4fd650349663685c94e2142d4d50a730c1924a8a715a60cad97910a2944892b2ca1ec4c8a32de4bccd)
(br 89
(k 7 23 0x226cf84fa9e13e378bfb0e0fed998f07f23cb71761aa578484a930c2ca2b4c3973372669692525043e94516a254334d53461aab08c34fc1765b4d547c2da4fa0a0d23542b4bb13a13e1766a9771fcb28b729a54c44c5ba822d44fc649520e294866a8a14a5c8a394530d510cfa96152a994d2524549d8c32fe4b482a5610e22421cc911628c2c8710a72a44b8b913a2dc294910b70665685b932087354570d547cd3)
(br 143
(k 5 20 0xa91a65142b87b2b44388f0a61cc518b51162043697319a2545383542b4a958cbb)
(k 8 30 0x9110525628ca29862ec354b512626430c8506533452815c5144559c3082a93e1ec65497af216e4b89114a21c1dc488613342bc2a4b712225c9909f20c2bca307f2265386696a2f25d86485b99a4781cc0cc448a91ac4783188e2e62d9a32dc44cbb07f0d66989709f20cd509f09f1761dc39a9624c418979a62d46d151192bb8698c913e28c5a90a5685b847952ce866827e6987727651cb70e624c2dca729e17c4c86a93e23c5a9772b4958af14620c6190522c2a4428c32043166186a8a91a6104c287910e484c59450da214518a72b42a59d0c323c4088b16a3347d04bca795159c4714e1bc9f82b44f8a714f1c4a28a21a42e84f8ea0693349fa8e122428830fa4ac8a8b222616e828d31061bc5193f14e174a916a29e4fc2b86f25620c498a70852a4a504198609d2dc591a6ce81d4ad14a1745a8cd10628c8f09d15a4ac7f0ad116578bb2e429c95))))
(br 166
(k 1 0 0x0)
(br 143
(k 5 18 0x69ada0af3846992f1724fc518bb0c95045395a16d27c6d0e110e6686699e2a2b4869aba1664e8ab)
(br 74
(k 5 21 0x25e959c20479667087b1943b88913e5f48a84f95a19e3689d25a584a782cce1354939050c92ec324ab)
(k 8 31 0x59a5a3344fc911325443354519228a9d8af1522c22e86d14b112194b90699922d44fca593b24655ca892d10e579651aa25c52cbb10a28a5387b0a513e5c89f99a43cad0654a425c4f8b910a3546688f19e172698c34bc5145e53f15123c3e8bb1c2354408c90c78a92bc1472dd650936243e8850ae2ac6a8a916a2ec624a72ae2ae70a7e1a63245a8e15f43548f1451aab584b46496e5fd271635dcb3064a8a4b859a521024a4649275bc28a5b88119297a260d52bc5942cd474fcb788f2ee25c9492f1023249d0a70bb97215e598a71a63354b13a4142ccd510f23c4b92719e5a49793b4ac2942dcd50d31cc2e86495e25ce09792562ec828b5121274324cd13f11e58c378af20a1516b4a91062d45d92b2e4324698479aa3e89590215697a8214e0893545742c95a52cd29290cd2443496e1121c4b2aa20e22b99d0cd1563f88325613a548af051d412dc9788f1064ac9387b33a1f4b90af2ed4f))))))))
(br 144
(br 106
(k 8 36 0x24e16614716e2a4968690b22ec3c8972cc4185395a21e4588121c21c8f07d26c2dd9508727429c7b12b29e56c648d314a22cc30ad27c2cc548b725a23ca08651365945d8c941410ea392a16e97a0e4ec034c33a768f95a554b19352e653c3b93e2048989b32a3344592b2a64142cc69a0e12a348838f643c3785692618351ca70ad20a4cc8992b0de24ca99071365d8275052a441cc314519a2742089b32a414408692dccb08106d1a4cf0a28bb69c3e8ea24e23cab)
(br 102
(k 8 28 0x1929f83244d92a2ec5988796e30e3886495a1922b4478b715450d2f0b3504d70559922b48b0c90d24e88f8fa29c1c445a0a16e22cb9031a4e0e44787b176294539051724bc3f88b13643c498b72c654c9f25a0c909d5b4538b947d33054cd72b64cc5189729a2645f8850b20a21943d88f25e264ad14e1165c83d8b927c5d96e04527c644991766489392a1362cd6b41c33c4f86b936286978a720a1c44e8b94ac5341ac459322ec4788113a1a4274b932c2fca185585f94f22cb708f29c2cd0709d2042fd6b23e898679530a2a8614e459532265f8a31961565984ba762ece101f52b28e504a28c90ee1b45b8a3156595271162cca18e126a294c3)
(br 130
(k 8 27 0x27c264a516541c4787b15e152979921ae6986b96e0554bc3487d14a4e862ca193535c2a4532d623c35cb70d743c578cb0531141c9a52e4192204d28a94ad3b1471341726b8c92da4ec4f9351965d849d4716e53821cd2a0e2bcae8711a650c5b8534cb07a1fc3485d053b025c9432ca548b0ada1723b895a5a21e2ca8393b25a5b49a95b16e5986589a6186986b97604fa0e5c90f2dc4088713232475050c56d3529e5049996129a23c1943909f1161dc5389b15e11d8110e4e88132c268bb0ea19650d5d15d5b45b84aa5a1c4cf06190f29e4ac5994710210e6789527496819c9d28ebb8710cb19441cb705b93a3a864a765b433cd72fc49c2cc49d073243893514e2a40a6939861ae1c85c96e69430c4d19e4289789526a49c538599a627c2c871112214548348698fa6186187d25a5344193b28e104b68d71766584e8d733c6d10f0da214ab)
(br 78
(k 7 17 0x29a43c24e618a910e1c44da0e13e2b46495314d2fc144b69965b841cad4bc2fc172568710fa19cb5a0e3a857a76254408ab16d16e22c9987b25624c4f8af38c0a92b4458b697e38cc91361bc38cab32a4d4538b31728f8cf)
(br 97
(k 3 5 0x2cc4484f8a92e634cb9)
(br 86
(br 112
(k 6 21 0x42a0e2ba514a59534bc5bd6b11e2a6968a313658c27caf0bf2ac32d8313320e60ca709f34c21e4fd5328a44c9989f9964988396625e8f8a695d4ec2a4bb)
(br 100
(k 8 18 0xa0860ca90bf4ec7b0991a65543ca4e24e4a8a29661ae12f21d1f1c643c9590727c49c8390f13e49965049cd721e5dc7193b10a684839411f54d0d71a65340e8af116528978ad94d3066b83ea0e25ed4845b124d85f422d1334c9389f2ac5f45547b332614e694f25651c54d5d25a43c9e94129aa1851d130cb27cc296e1521566b86592b2a64f8658ee1ae2b852d272aa534b289b2a622cb790e2a62cd0f0aaaa643cbb8b32dc4ec459c60a949d1310f24c26410a4983f93e2555341d6d)
(k 8 32 0xd30bd95b32e878d328a5b4939ae5ccd293d10e52c53c8394b2fc9680da5cb0697822c4d8d3144bb89950c61ce32dc34c5c97312e52cc79c12f259cc187b0a638c4385997e2549793f286998b68b324e62c518950fe27ca28d325e55841cd727e59c9996f29e1d4c098314a20e5c8d344c35c59a762ca53cd494d27e25ea289fa76254878b932cb582a46b8d311624e4c96e24e5f841d834bc2cc870e34cc9d8ab0b30d31566b94f1262e51312750c104a299628687a8e08749c7d09f4ac25ebe89f0ea26d1f0b72ec32c5d)))
(k 8 26 0xda1431b4b910219c4fc5c96627cb715e1744193b09a4ac1ae0ba8390f342ae99212d0da504518b735ccf06b92a5d817470a0e4485b94729e50c2693f15634cb5a260b919e368e129c2cc67a4e08751c2cc9310a28c3d90f04c95297870976104538b92f23e820cc920e1ec5585524e34caa9413525e4479131122e44bc598fa3844d8a747c2ec1a4a90a52e4538b30a5194428649c641c938d31c21071845c96e14a408594a51923c88385d1c23a84a95e19e2dc991271c22dc719121663887d45419c27cb70b743c2dcd31362bc5392d17608b35ccf0d706996e65c5498b1765ac2e9272e4c8a0e27626a9a1c249ca39650e1324bf)))))))
(br 149
(br 103
(br 106
(k 5 13 0x13a2d44d8bb12e51c25cb685b14e2c69e89d2a4cb0a955c1b45aa4e294388cd)
(br 56
(k 7 24 0x2045d82d47d09f952c48bf12f19aa8866a4e19a5d8a8a6a19a168458cd13415209f9436f4ab8192a4b526a2bcb690557427d4d24e2e85a8cd1b425e51c3b99114e1b49f9432d49187f15e26c2d49710a1bc49a3a6b88287519a2a4b91a630c9e89d)
(br 68
(k 6 21 0x14650c999794743589b15d4142753d0a91f428c7509d5b42749391e0fa6484e9320692d481051c9d14e5b4578952ee4cc4d9962645194f12e4584aa5a55c428a5)
(k 8 29 0x3021a49522a1443098d0b52a20c313e3e893534288e10fe6541f4752a4bc82d08a0d21e8591431c205d06f35c459525e470845b5a2eea69352d41f4c906b8b92d49f57448858ca9172b682e89b4b4574b694131a6449a8d729a4c8196549432de55c5389f2ea28c9eb52644bca3a09932216448c9f4744a93a16a1430c90b29aa1e53c5393313551c3256d0b535ccb14628e969570bf4fc2a4a58d723c0a09525c87d1a519ccb12a28cc196d49c488d341409d1363d88f0de27c5392a30c25c0bc4e8a7254a90cb1943588292713650c4989f35c2d49923a3684e8b524e4d4969952da0a335c8b1c2244618a92041462bc9393513511e2e941127474968b929a0da8286f1766b89d29629ca50a1a7a4ccb689b0b5254a58a320a49c4f4ba93f23a49cb98832fc698c313a4281ae4a92f2fca184f9161643f8b197229422ca717723a504a589f24e5453513a30ccd))))
(br 112
(k 7 28 0x12a30c3f8f62cc998a529a54c29c9e8a52661664ccad27c96859a7e15a41c409350ba1e44888314e4cc4a885107534b687f14a2ecab92d19aa38bb8c32da5349992d14ac184a9aa17e4786a8de16a1664a8d51a628c968bb19a4984fcbf4ec2b523)
(br 113
(k 4 12 0x4bc9a9231262745985d93e30c49ca709d2bc658d3)
(br 97
(k 8 28 0x6752f5ec8e96d2664fc5345789d32e1645c96d41c5194b0d54d441c772a43548786a8bf41c94aa223c25ca393350c11e838a305c93a4fc968910f623c5187722a5fa4e17e6980fa828b32a4850939664ec4c8cb3343345794a1271a64d4a1a0a334918a529c29a4fca394e20e5483e97b27a5d4a09292aa4fca395d1964748a97e2aa5a88791e29424e8397214e2fd4b0cd20e4fc878a51aa1c4aa88f246a889d92708e448389660971aa2948e9522d466a5e20a43d3515e34c9f093a0a17424e8799a2a42e4bf15e4547f)
(br 106
(k 6 18 0xbd8c7829d0513e5492f2f620a388ad0549963aa0e1529194326a12e41c539a62a251d2706693e2bd3b052caf41c6592344c126978a70b32ec8f)
(br 145
(k 6 21 0xbc85491d12f12f4f4c198920a1362d49507f51c2a4cb0a925c3c85695e6b83186ba1ea184f8a928c2b49790513a6982ae6b95289825d0f22c254bb324538b9)
(k 8 26 0x24e6b90719a34c2a20aa5750725e1149389d27c2b47b03e93e6588285686ba4e4f86b9321d49516304d9415b4bf8b52a24bc5287b13aa9a1e2a2478839760a695a4f90513a578978b344c2b41c48293f2825344e97b28e4f8a9b0a1fcbf04f8a313f34e4bc948cb0de4990f35c2b44e87f2fcbb8b322c09d2bc9f34c12a6ba866480bf334a694354c268650b234c659ae4bc5794b0a543c5d8a7105196598b94d450c2ce4bcd30d21d4828911321bc5287b28632c4e835cd32bc5a8b789ea864fc950b092a5f8bb324d683ca6a9d85d89f1b441c27a6590729624c0c86925e28cd489114a1bc898504594742b4b693b09f4744288f0d226c5d8910de388322979ae4fc8989324e5a86253f24e82835d2f15a2fcb994343c4148e966648a72a429c81)))))))
(br 154
(br 113
(k 4 10 0x49c52ca995b15e58cc294327a5551d)
(br 107
(k 8 24 0x19a0cd09b4fc9533c328af1161228296d0a192a5b4458bf0d61b43f8a7176a984aa9e12a4994d0cf2e40f63694a2dc29453843c952d4be8cb172414978649262dc69a4e0bf16543ccd09396b54d052862a6438a78ae50454d3d2cc5353b0952da5f469a661921c42e8a31a619aa693e156166bb89f25e2bc3a8a50ca0f44bc592821ec4f424e4f99a4bca184a94a43caa97d2826784f4cf14a164a947c2a433c664a910a19a458810b52dc7127a6141a84d0b22951d)
(br 92
(k 7 20 0xb70cd13a5acad95359c2a54310f23c488bb082b125449faaa4ec7085495508a1c4a687912234c5389d0ea30c6d2662ac428334384950da4bc6593333ca18d31468f83689f29413e878cd0fe244ad93b2662ec388a314e2144a8ab14a47cb3)
(br 82
(k 1 1 0x95)
(br 44
(k 7 26 0x8f99e52c5b81ac1a50532c4a87b2d612a679530892c297833c891c22dc9f0951348f88743c1e467844a0a254c294f2da21cb0a4e1aa5d821c1bc5d12a2dc2a4511c2659291b453c750d526c32ccd0d54f4a68ab11d0b72246791f27a1d46699212a38885)
(br 106
(k 7 25 0x5b895033c5d09e4486b13a53c2884a8b718c9d8b3252548a309529c5786798325e8f83f94b13e66c1bc4fac64ccc692723a29c2a86d09a2dc4132c2bc5b92726c254c90552d41124750f14647c578a5aba10406d474a931a694ae88b10228c8f8a70ce20c57887082678ca1c41968f8cf16e2d4cd)
(k 8 32 0x33c43881274e08e12c25f89315e34c5d8ab186414598b7026493887102275a92d4ae809f49ca39332b614c5a8a714647cc593a24c47c870cf50c0d24e96e0578ba4e8ca21e59a3a1411a64fa0a20a168e12242d443cc9254cb023a548b720a254cb1362ec6991212a1488ea3e2ac6d01acb52248f8ea04e93d2a61e40288b2fc5a8a329649c499630da34c618b71664490a53410e33c9987316626c8796347c146324b68850921486129e2ec4f927136d487b10229ccd04e91f0722049487f1a626c5587510a4f94d09a1b44f44f96a0d26684a9c230c5b88214726650c2ba14ca18558b508e39a3a5b44d82d1222047089999a8f866a4e20cbf066a3e544c908e8cd2fca30b558c49847ce12cc585530bf2bc2ccc316e41471)))))))
(br 159
(br 89
(br 112
(k 7 26 0x12a64a8e1b4a68568fe244c7a0e29c51c648a92ea658d32ee2e428e8391f1025f92d0bf4ec51c6f0f214a24cc091f1aa5dc5399b2c61bc4d93b3342d45286d0592b4ab0bf1564789e92d17e578838a90fe29cbb8d530c10ea9a2628e47cbb)
(br 131
(k 8 29 0x3248714e15a3e94d07d15d19a22c5cc95093414b28a7226504a6a8e53ca2aa2192478649ae14154c568a999a4f89d01471f4a099224c870ad514574a51ae29ca919a5a824cd532c2a4bf05a90554499172165324bc97f17d28a2aa56a3e938428d534c19a2965690e4ccc38a99ae1965388f1265142b8668a51a4be89f0870b2a086689f1412baa5a760a521cd3028871152568c9102a68478912e4244498d31895743688915a0e2408a92264e856821ca513a27d7b21408a5697e09f73c990cd4a434cbd98913e355051532aa2a44e8a72fe9396e2f627a0cd6746f2dc9993b16a152a286693d54459d2709d0712d4bf06492716e3490a61843c6a8a88b72ba648b91ae4cd5317e34c9b)
(k 8 34 0x1670573342fca19570bb89b1524f5050912fca28ad2a6089144ab1020ad594991771a4b71530ad244348a71564387d09312751c5392a898a1a9a4a415a264b72ee2aca08711364a45495112a1f42ad5b43c1512f650cd70f25694d24e1bc2b4ab0d71742b46d1022443e89d11229d1d0d70ae2ec3797714e2e4b514b2c656c458a928e3244c869a2629c9487d0de2545a99610e4a4c315523a414b18bb16a2545c94d2522ac2750f23c2fc6195e0c912a938711364a4828ab17230c5f93e10f10e1a68992920a5b8890d72a440843af21ae42866a961bc5a87d12a24c26ca787f24e648bb0b72e45788f13e30ca50c18af2c244c548d314e659533542fc26d052ce5dca587f11e1bc438c35ac15244cab2961bc578a725232c5ad270559452265697e1aa699431728f851c698c18669055dcbf11e47d1314e2e46592929a26c6a89f2a6286b5a6628e47c529752ba17e668b929e30c9990515e2a53b)))
(br 84
(br 107
(k 8 23 0x27c438a997e20423a878b097e14cba91610a9e8438da0990e25b94315e1fd230d20da4880991acad0fe2149388b27c488fa07d0ea19459cb548cba8bf26c32c8304296e23c4889b0fa6982b49f1a6124a19130b61a43a8af08722c3289110a23c5d043a5e474898b729416c919760530a71acad0ad34c1d4af20e32cba9270429928984393627c5d85d24c18c3225287148c9d91f08b2fc2d53324e24c2c99e0ba17e04a3a8910da4ecb086919e29cb72e42ae4392712244c419532461d4324a51261142c8a71724a823a26d2f106504b50712548f85917e44cab)
(br 82
(k 3 4 0x5b85b93e33cb9)
(br 131
(k 8 24 0x1f4214a99a32fc4ec830872244984bcad28a6985a97615a4a855d551bc5548782196a618b385687d52ccb07d16e32c348c31641f49e94512a3242eac21131f49b05bb2a15aa28bb14521c505810c927454c9b0d223c4a8c320ac582744497e164a6b3a19615a5f92204286193ab39512c21bc3486d2dc3e99d17625430d0f2e41a4414b711e53856a3e18626624cad2c6324578d33842ec6599d0de26c32caa99d24e2544e8c91761545914e2ce1a86911e1967087098647cd5)
(br 166
(k 4 9 0xa996e4ec918c31472462dc5399e474a2933)
(k 8 35 0x1ecbf9c22dc358594c94f4b396b0e127a59c4fa8e1c4bf2c605693d4bc238813844f8c912a5d9231a617e5c8830e126c4993b0bf414174ab070a8e48c558b90c91151f11349c1c28f8772a64bc5bafa28624c918ab0ae4f45ba1e2263684f91f29c2d59d0c923e8e82aa574b49832d6a19612ce4ec5394113e3851f25e324a396312648c698b70da49c4d99e01d4b7554478ad15747c4084490e2649d9272ce27c3597e2bc3e8592465844190f1613249d09514e6a8c302046b2dc2e96117620c474c90d226c4882d4771f48f897a8e1fc2c8aa95e29c47d1317e17e4f8e106b19225e4c8878fa25e9e85d1132fc27ce110f09e4993b09313220c4889b49c27d1f0b71265395a2c63244e8cf12227c5785914e61859c1dd4717e5a8e115e2745392a0951614f42691d08f2242c91315a3b93b13e14313cb709547c33d270cf29cd50b7024cad106128ea5d4ce93d0d21f4618cf0ba2548f9272e4cb)))))
(br 112
(k 6 27 0x3555528e5fc47963196324a68ab1721e44286d25a26647c47c4b0d632cad122294578a3a1e13351cb590f29c2fc32c6341c2765fae617634c5f865a664c8838fe15e1228392607d2fcc3)
(k 8 31 0x48cd7196a894b1125688525e2444c856aba2745a8bb17e6249d88389d88799a1fc18c87aa61d4bb8838412a65045f93d2ae1652f13d5148e89d94d15d265232b4b704e93d5451f06496a2fd050a70cd41c4391f20a2d45f8831ae9385b9990d72bc4c89b10a47c949851122444390517e69853829cae95a6b94a107246554478d70288ad0aa66a9a16c3787509b294295052dc5f85347912222452b0a1f4418b523e5c89781ac2b936164388610b61d4949330c95443687f2766b89d21e24c5d81e49932c488af14e2e49507d0e24082d5510ce1b4488bb0c62145790514a4bc3f8d312658c4bd23196678978cd20a2043787516a1b45d8a719e2e44e9270fe43cab12711f34c3888f0939074eca78772dc4d985102244224bb15125432d3d14a29c2b4b50cb4a4679051566a80f2538b732c2e89920a2fc5c9ad30a2142ba388b72d45286599a34cc3))))
(br 103
(k 1 0 0x0)
(br 79
(k 7 28 0x99905544aa91509514f41c294d70c89ae5fa4e16e948ab07f38430ea8a7a20e3846ba7624e2dc2dd4725253c9d894a7a56c968ab1ae36870899aa2ae8939512ea19cad93616e698538b72765142387127a26cd78bf09b5fc0f2544a39652d25ac3194541c8e92d4cc558e11a657494a9629a20e93aae20e52caf13d14e24c52929082aa21a54743c5daa65992323e4bc1928f94d1562fc5d8c314e514a9)
(br 97
(k 6 27 0x454828cd23a9e96628e5f8b932e544659451c2a993b15656c9693311e1fc6994b28629610727465aa6454528b525a34c518cd49c9192f)
(br 73
(k 6 28 0xc916d2262dd3d28a4b49d89124e4745c8ab1c621e5397b2cccf8cd17610f15e598b922a3345d9ae48c9996f0529929788f0b332c698e1)
(br 69
(k 6 24 0xbb97e44c0b743c5c8991c634c5fa8e2ac899832d6324ad9430bf20e4142dc52a1e16e3345a96328a28c65ab65ac5791535c8f96611f2fc7b0bf4ec1fce125a1ae47c5f8b528e414708d50f699923)
(br 89
(br 112
(k 2 2 0x5f8cd)
(br 82
(k 6 21 0x1071a64cc8984c94d0a7a4e41ca086f1b49996e0ca548811c60fe3e8a2929266ae834d0722441d790a32e42ad6b1074ec22634d472ce5144094d23a4b44a9432bc4791f)
(k 8 37 0x2446694127610a8a889a8a56c8e96e55c4a8bf90f2ea1f45a89513a0c921d5113216ea294f23a2e54710f26c51d051c6a98d31964b4a18ab14311316e16e8794f2c65684a8de2d469855a0a07954d6b25a4549d9ae22608a18c6b55322a5545495115335c4287d0d2204bf0a193a8e8569a615a2f86b8de2e42fca699a1ae8285b94e28e5a4b99152965458f0bf59c414334b743c51507082956b58648d320a59c558b74ec51c9d8ab13625c6b94f306214698a70de4757f0ab2d4658d549c4748f09521e5784eca58bb2b44d96b47c0bf0873345ca0e2ec6993b23a255531962d4828d50be44c8fa662a250c6b91313234c96933083a8e4cc348d52b659ca79553022e4a292d18750c8e9570cb44c479052dc2a2a187f11e534b38d52ae454a589d2d65149992d2ac58d3b0bb47d5d)))
(k 8 27 0x6d25a5285293d28e2ec448a92ba5345b99206b1562a61e4b716d0f2648a549c57864a6625e9189d97658c1e4529631322bd1f2b44b45789397e14a5d8ee0938a912e1d4488d72264c93d29a28c5394510213c3b86f25a5f8a51f429a5687d12a4284ccd723e1f4b6864a4e2fd1d0584bf47c14d664b994133a50cdb88129e56c379650ab0d6a98569532dcbf0f644c5852f0c94b41bd8f49c9196314a4e8a38ab2462bc11e5b94a69848c18d1f2b4cb))))))))))))
(br 92
(br 131
(br 112
(k 1 0 0x0)
(br 158
(br 90
(k 3 4 0x551165452b)
(br 94
(k 8 27 0x153514a389113a5e49593b16d13950c5b8a220a14434c288a915a2c4b08fa26c1dcb716762ca093304889f8a282a86978a183d8978a22fc256289862da4f869abe1a650ca31432dd0524296896850d2b12d51451242da8bc8d312259c13e5b4bd9952a6504b72ce288288a71263e8af0971431444bc9f14e5b4c312d28a2a8b234e1fc1fd390c35ec4f84729e5143c98b0ca0c327627d0554cce823a42d283e86195d4b4a18b72b25044154f04fa562a882ad616e8989596b282998af9912f653c5b96754c4144761425626c9d94727222c99a0a1146989316e16e899212cc171574539391662892147c4cc6190a186a68484c325e0941885d08e194ae9130324ec4f91f0a24b57506f254368618bcaba484a984a8a32cc468af1261665b8189a612e43c5687123e152254698852fc34c6f0bf57c1bc9b0c31dc3f8b316ebd84f93b4cc6041665ba422bcb592d53c27c2dc8b26653c578d359d15)
(k 7 29 0x468539525ecae89f15e1524e823cc334c3f89b12a35d054ac415472ea594a28a9a725ac8995114157c2c6274be9652725c44d84f96e176998951ae5e5052d653ca089fabe5452f022d2b28660cb585b96d2cc30d2f41430d3b08d5c4a285d0da9684f92b3342dc13e5b91a2243c87d1264b44e84e945126254a08c32c4698a90ba90809f2c5152665f4ca88525e594ae93f0ca1148b19a254b893b0ee1745495a22a4851f)))
(br 188
(br 90
(k 2 3 0x11a30d05)
(br 130
(br 94
(k 7 21 0x51a722bc5984b89d2962c94f14e2824d8aea862dc5049f2da03391a5ac528a35b425c2952b34c5386997e1a627cb30d3186a184f9360f21949783514a22ca19712dd2d14343c30a45d3925e5eca190f2daa9852d2d1535044ea4e25a2ba5298528654cb894758457449c8ba828a82cc95a5a1ec3883886a214ab9712a66148a90f12b49d591391272da5985992e45ca392f17e12e234d30b326c2fc19d2f0fea18b396d286578a189f2dd21)
(k 8 26 0x4cca084b8bb14b08f2fe52c574a594618818b0a5280e93a2da2c850c311ec22d410ea11627cb10c313e228b890a30a66a56282978b70a793957435a5b8a551c2c4c2b3225ab88aeab2276a695305993b2dcaf88529a20d4b0b334c2e252ca50be3344288f2c61643a89688d2c49d8af2de4bca9857cb30e24ec66a7295827d85296a08b6aae0b7186968a315e34c5988530a505150b711430c27cb71a65bc97a6601891ab689c93328e534698852dca08451874bc7745c1942566b94a162668a98fa14a2dc8d05196e2ecd29730ea24ca98ee34a53ca98bf2722ec9587d13a51d330a791a11aa08bb2564bcbd93913a6184592f0de30c9c87b16e52cd309697b294698b896e334d28c30e2214b30a094f27ca996125e34c9ca4e16e4b4b885b91a1164bc3a8d72944bd8b0d721e2bc3a8528f63b845b4a0ea668bb50d21))
(k 8 29 0x56c2f54348439856ace4ec998cb29a47c34d2716715e9585e94d5842f48bb0a5f4b68a191f24e2fc65897845877306a09952965d4a78cb2fa90895a9aac84bc104bd1862ed2112f47c4ad3b0d728d5d45415e4bc2b45e93b24e29c498c31465b8bf2ae47c30d2b1768a93e16145d6513a4e49f951022c5953f2265b8698fa50c7514e2c64ad150328ad17a5ba2e0f6b885947517a3689088a97a8581f52b30c25e15a5b97a16e4f91505b89f59c61a2e0fe95853a2615a478459ae2eca54b45940b70b21fc4988314e28c658bf27650c8b2b4d68bd1ae5d4958c34b4b112704716330c478d7020a424ec9396e4ad1513a2c48500a32a65293e3f8c32860d4298d308b0c624c712f4858c292d2dc2f48507911466825a2610a5884b5155744b49caca0a34559d0b735c1e452915194b3)))
(br 90
(k 3 3 0x312861522ccc3)
(br 176
(br 168
(k 1 0 0x0)
(br 143
(k 4 13 0x13e4ccbd2da29457d2b24e17aa090b13a5c49d93f)
(br 130
(k 7 25 0xb3a8209318f5b469ab66d42959719a19a588ae93a2bab398d4b42bd8316d2545b453d6734a274c69592565e8a695d32e5644a8b734aa3851cbd50c45c5ea8a12b22ca2ade22ea98a192b12b1a66191717617e30d0f2da2be4f8539362c6114b711707d34c5b9ae9085b9173062f4619af2ce9d830ead93e35c8796b2824acc196f12a4ed271212ba2f4a388aa8617a4b54128a2be9f93b2cc2c490890a2e2d66189d12a65565)
(k 8 22 0xb28c297a28e2be05527cbd4fc479431ae2ed4512d16ea68a509f30c2942daa299aae89693321e9384cd2d4aca982d1671668b81865352125a574938afb2659c4a94a5f443c5888a0e427c6997b2864cca784fa5e1a6a282ccce93e9397a12a2f4a689128a4b493a162422f4228350ca5143884d112214674912dc0fa588b70c34b4b283eb2a1164282d2fa3482f46989550c8b85e95e1c46584896e27c30c8f1ae46a2a09990b27c97899922214a397a23c6b8bb21e49c4cd2b2ca54d4114d24e5048b8c314a14a859472a69d850ca528e43c4787d22e2149d))))
(br 143
(k 2 2 0x4ac51521)
(br 130
(k 8 29 0x2f451c1fd1714e2ec45d8b4b46183e9474cc56d9d1332a42565291e15b4cd710b135cab94312b13331e8ba76256b78de90a2ea25646a9a59452cad822ca529a95a2a2de878968a696216eae87b28643ccd17108f4cc5d8d7286a285c52b2b6514578d719a50c9d89597aa982bc8d2be45cb788ba2a5acb288b9620bc4d8a92a64a852c2f55d4b44a94521e5345497153c61c30d4d2ca4b46b94f16e254a2a4e22e29e45c9f2be2de95826d3309aa985bca519a254d712d514b585c5332dc57c959762822c6ada1e2565bcb18bb50d21)
(k 8 27 0x5145b8a2a4257ca193b0b5a8e27c3787b02ec952c451cbd53c2f4510a296e3197116755c51d5d2ea17a2545d85993e5282dc9f0f62ecb58bf28e514aea660a5485430a197a9d82664f9172f52b4b45155312d49c22c2a92b0ca51c9d8179914b4d681f46d0523c8a309a2241fca18d31362445389096e0841695a25a3b82dd212144845891a1162c89692a242a28588722a42955d0a28a859cbd065ace5681665ea5a528af9ae2c64787116e12a4e856a9a214931150a597a9686f29e14c5d89127251c9d859a4e8582f48b94d31628cad99d2ce5c4a517e274c3))))))))
(br 137
(br 112
(k 1 1 0xbd)
(br 90
(k 2 2 0x59917)
(br 133
(k 3 6 0x2f4568a9242272bc955)
(br 130
(k 8 25 0x5b8b08959392463f8b0a5e53d170bd55448ca38b72866b88b9792aa478a39392ca5f4b79912e261499a7e1562c4598bd2bc2ce4e4bd2fa5755911725449cb588f25e17a2f6b1a2e53c45d2b176254578282938af25e5746994b2b256cb092b17157c5d8d745ca1af217699a5a1664b49193925e4cd4503793f15e1f41448b16223c44a5e2ad3d05b81bc95a5e24e3e9220f44e5332f212c4197a1565388f1ae5f84fc4588f10a4aca989513a1d45da5e5acac96712e5143e92330a2cc5392722e294a9)
(k 8 26 0x20caf30a5945f88d9ae0af8712ba5b99a4cca78890fa20c8fa422553d011a5b99a3283d92a54c90a5a27a49c4fd2d1ae1ae4992f22eb082f5450da5942fd3d1ae13d30a53c8f93324e4b4cd136254b32c45d82349796b2a6578bf11e35ca082c45fcbd2ce594be9712a61b4ae85d0af254558d74b422995584668852b427a668bd2742ae6552f24e13a8b8bb1d40a29789797e5d4a08910da54804daba458bb8ea2ba379270b759cbca5a52c575452ae29c16324e5ba5a54ca8a7e46c55cbba3e20c1a697a8e5049097a35d5500faae8a74f49994f2ce334428b32f45e5174ac4bcaa93314e54c3e8b111e48406b2dd175846b88312a2ec5992b0ad49ca5)))))
(br 91
(k 1 0 0x0)
(br 97
(k 7 27 0x43c27d2727449c67162544cb05a85911a23ccb22a5b458a6a1b412e9e86f1625448a96619e3b82744f87d2b646c9c94b0da4543195111a659791629785aa8e55c9f867a5a28d2b22e29c4289a84f92e43c4696f2f25e8a5)
(br 133
(k 4 14 0xa31dcbd0ae49c1b86916223c698450ba2d535)
(br 112
(k 6 24 0x1943a9472560ca1d53511253423c538fa1b4584a908a2aa428931355b48782696a17a598b69472545148d0b329409f27e5ea2e43d8509f055a421b47b2ae13ea391708a1a4d692f47c67979)
(br 82
(k 7 21 0xb183c92d1ec57d7925e19c918485410b55742991728c22d43095116468b30479166984bc8b215050da14e56a562a4a28908aa8cf2be49c4687914f28e4bca19332aa4a84509f4841f4b116625e428459a69580d647a561e4468da22e568479528a8ab)
(br 103
(br 182
(k 6 19 0x5393e0bc4ea6a554d89972f41e85d11e1f44549387d32c15ccd22e20a0ba9a87f0e25442894312b22c549ae5941bc3e93d1565542c4d70da32d41)
(k 8 26 0xc49795744bc6b9574144154f0da6b493836936504c694d0bb89335a6044b88f22c9992727450c3b88f2a249cb383d8710aa5045785d0318f69a9510a648c939ae24cb50750d72c44e86924e5052d08b3341164ccd70ce196499230e22a41f49393a13a5f89b27c414668930da4b4939231623324f94e2f403b94522c3797a1223389ea5627a3285d0d25f88f1121b46b85889b12223c5590a17a3a826a176548f61b4be83d322554cd96a1bc4f8b103d4843a84597a1964d9272545549e8fa2560ea9085ea6a66827cbd08526c588d311e2d41b475196bc82e8bd1a626c3785e96217a908690ea1ec5487d2751f09399a2c227a1a49c9212825543a8b103dae24f43e97a2aaa297e27ab1866b2227a698a1af248d1f03f916a684aa5a32d3f02ea6a49d17))
(br 90
(k 1 0 0x0)
(br 73
(k 5 21 0x11a3344286b88a28ca88ad13a2f4b112e12a578370a61c46989b0ee2a4458a7)
(br 150
(k 6 19 0x32c478bf2c48b8939170a3196829551061ae5f93f0e226c468bb27c3b88b9660dc2988b13a10532c4d95114e2b4af)
(k 8 30 0x2464fc955743698d2da50c518d3136534544631160c6598a892e2f45749d24e1969986588f10a2bc1b8452b403799626c4b88b2c49510a196568ab27e2741165681f431a5e22c5149727e27a9d833ace49c4f44bcb9aaa2c46996b27e5441e42c54f4d49389e92e5b4122388ae2b6a297951c1b89d04a8de5cc20c8b27c27a909392565e48aa665e831e2a51512a27aa2aba49c4284582a49397a3e8d315a22442a4217a9996b13a4fc9a88a5f86ba468f82b44d4979271d9454ab88aaf210ad694527e5e95329a5f851cb194324e1f4878ad1529793a2cc1150fa17a45a3e4fcbf2a626c3f90f2c62ec598af27c469231aea082fcb187513d1352fc6f12a17e9988f21e1f45d92347c4b9431661ec4689a90535ccd0bd14c00f24f9330ae25c732862d64d4832f4378d31221a4668a32fd1f0da1941a4852462744695329c4145847f12b2cc3b88b2a25146987115223517))))))))))))
(br 86
(br 158
(br 113
(k 5 17 0x11d24221422c951ae05990e25d1f09732c649572861926b8934545d8a3a561ae968b70b729c44d65)
(br 112
(k 7 26 0x2a97e6143f88f14e20c4bd131a62346491b1962ec9c84a85e9564bc9d8cb47c4bc5599a2a62cd451550a294d1c48d8a92fc2c88930a9084a887166328514bd2569688392159432d2308724c2f44f889146234a298516629c658c92ca2ec918932bc354b5)
(br 131
(br 94
(k 8 25 0x17b1ec9995513652cbbaba2ba57c8717b126a396717b27c5984f97b0f2214b715b2662dda72da266654244bd9b5266174c89a530a5542caba968a39554e40f6978a1a664fc58a9e035a2624c4f8912b65fc5e55f22c27c578fa266698a29554e44a8b32daa98bf86aada254b58d32668f8152a3a8a5c44695b2965e41f42ead650ca78bb2665b46982a545115184514d52f25542f96e908174d52662fc4ed432be1142a865143254698caaaa2152b02ca8e27c06a9086b15344c9f96e28e9593323e5384994f08d27c5b4b72662869782c8ba34d41)
(k 8 28 0x28624cb321cad9392da4ad472a234c3d89b11a1dc15b57c11a65ccb484588450b26a8d717e4f94f09f01e4cb286908af1765448729c234a38a234e998a38226b29162e2a281e4bc89d22cd50a711431845a66116c086d069916184318ee505210632da14eaf9411664f89092d4e4355830b31455c4dc891162564a095f30665496a2a5b84cc95a2a4e4b2a9a1431164392a23e5a83553323e114ca92d2aa51caf813e959aa44c3d86d25a3e9150ca1665a89532415d3544984f88d0f6648950fe9596b29e4cc5ba761aa2be1fc4586322650c5f8d31761aa66a5616e3b8b1a5a60c43a5e0a227e4ac4fc870aca56af8c082d4844ad6d0b718c4bc913546486aa3e1f4a9))
(k 8 26 0x455212462824552b2ca514a786b8971762ac5f887242334b2aba156899510959ae44c9b0cd28253d5311a26621c898d725427e6b94f2dcb108b14454890835d3f28e242a0a265e44f95d0d7266958484ab9515055511f53c9686b91f24627c95042a3e878b68aea8a2ba35c91a56504558b72a68a99211647c8a92b15e24c34c5b82d12a21cd70ee2a45d94e322224474cb0c92dc21cb31261ae5589517e5a819aae86b8af2d45b9921dc4a94f26618c25c5b94f226589412e24b4438ab4bc09089089095f574a88fa29c5492329e4fc9f3068f8908af95b25e4ed2b43c4bc7715f14e4385392a14e8995332c478b71566a8574a18ae87f15d21ca392b13b5b44eda92ae5f44ed0f09559c484a712f27c254a2aa22265b4d347c47c909562f6545531412dc2aca38d30ab57c514b725e43c9594d4fcbf246354bd))))
(br 182
(br 138
(k 8 30 0x27628e26427cbf2ae959592ca5842c54d28a4b4b591703e8fe11645c8f96b29e55cb292d324484bf13629c29a9996b2aa29d2709f14422c8b91a14ea29ae11a45c8711f46c24295a1e03aa9899821c5981b9ae47cc945c2fc5790f29e49c458d32d6594a395954c2554514b2669088b9211f424ca709985aaea0e0649a632d0723e6a822c13427c9545cd713226ca98831a652812a838cb2c43b89917e29c45ca921e54cbb0aa91729a35c6487d23624d3b24e4b4e301ec4c99246cb38d317641c564a50872c53b1aa29c99a8614a13e719172ac4ec29a90a66858649171a614f13ea5a5a14e4cc8712d22c41cbb10742c48454d332fc45cd712d51c484b1153554878a78d721e6591d2c246cb7)
(br 166
(k 5 18 0x458164c941ca182d2163842888d15634c1212dd0724e584474539ae2cca52aa38c4854512b32c548bd)
(br 135
(k 3 7 0x354a98e322e48466885)
(br 142
(k 6 15 0x19221c7193324e14b5551f15212b2fc7186d25a54cbd0a511f38c5593e0934ac3249f21444d0b1272dc5549da4225649ca98a73544cd65)
(br 150
(br 113
(k 4 10 0x538d715e5acae85529642c45917)
(k 8 32 0x2f434c17a12e588630e2384b3266624bb8350b75043d8a744c468ab45c9d8550b32ec6494317e5541621dc47a2e664ae86d2724acaa8af17e55c9d859a8653cd706694a4f8294b1166a38294c93064cc2e96507f2ec2566491a256a18a1a8e46c1ae648bf28e1852717a29c5792a14b28a504998bd28e2545792b27624c2995512e50cb33542fd0b04f88d4ac438e12ca354cb0af14a164a793313e2fc3e885aaa2162bc9b0cd17e264528aa89f2f45985f962614264951714cd2b1852662f2aa9591264aca784ca96908a195f29c53c9989f0a752c9394738a6d44699530a5f46a93b2dc42c2cd135947645ba8a13e29e2bc4fa9611ada88b0b369432aa58b22961e8d703f9664a92107f28e254bd0d54cc35ca78af56c52cc697709f56ca89215144e42b65e939165850ada9653cd19771766144a84f8af1262645d96635d6504f94a16e6a8c897913e5988317a2344a84a88234cb145d07))
(k 7 27 0x47c6a8d72961e4a88b715f4cca094321608f4ccd58d52a2898cb1392fc44ca90cd54c0d51ae1ec468832965bc3ba2e2645f94114e27ca794361ca98a8a0e2a52713315422c839a62bc4e452d515541a642cb89532862bc5ba8a49c4599f1464ac9c89993925689855322564a886d2f44ad1b))))))
(br 170
(br 106
(k 8 27 0x11f09f12b14657c9087f13f21cc196b1260974aca7a5e1dca18fa2444a8a912f22c5a84594e54c22d1311f384cb054a7e22c9092708b254c8893a262862ed2f12f23e4ac4a84ac5154157c5052715e908a90872d44aca0ab2244709961362f52d09797a2c44587932244c59897996698498438a54844f8bd29d0705e88b4bcab92725a25c9d95112246c8e8938b547c41d530b52a49c8a342c44cab04484e94e4bd0727232c168a92a24b485829c4487117a838911522cc48545141614268672a24ec9c91614c2a4b5236474b7)
(br 142
(k 8 24 0x2822ceaea3e14127c978bf0bf0eaae8af0ee0a317e614c905f93e69883166458aea2695844cc93525e52111f1912c4ab2e22ba0e2959522a6b5847ccb29c0c934cd72945d8226a395f24e264b592d236484a98575132b6978a394b10a56cbb8a7644bf1265ecbd05f8fe35c8994738c0bf4fcbf9591621cc5489f47c969272f2184ab8972d654c90a161461ae5989793e49cac87512629cb88bb17e5a8428e30bf4fc9694b0e329c2cd5715d42c5a89f2f24ec9396e0c1aba9d89316a2dca992725e4850f)
(br 90
(k 1 1 0x12b)
(br 91
(k 7 25 0x22d2d0be52c938c897a17a899a332a55c52c8997127ea789696327c2b696a9a1270b34b4a89132e2839450a6858a791314eb38bca7225a9d8538af2762ed0f04f9212728393b1620b4a090f28aae84fd2d15144cd71272a417a644195154994b44891341c5744515d09a545453460bd41c6ba9e122548534bc4b4909130ea5044f82d32c8d8e3)
(k 8 31 0x1070a184a95b32283aba2641fd411075ecbd2ca26ca68c894a17a6981a65e8a54bc9317b2ec352909622b650d270c935c8d847c34c9f2f4488af17617e588b314a5346b85648b6452b1071072365e94e0a3aee4c86995d0bf8d35e45dcacad620c9395b2f4a8845b125942422f25e895264b112109f2f54f41c57ca72369682ccada0e20e649a32d65045d94f286a989084a8614698a3296574b8b2a4f9a9242594b59532b221c2c52f1669682d07d6042cc9128a50c2cd1f15265827c51d3f25621cbf2a270820c6595728648496a2a2bca989317651c1fc4a8832b651cbf29a29ce315112689849c9ca4211350cc194b2724ec4e9512fc4c96b2a62be9f84c84a91625c5d95325a4fd2f12d46c49d0f29a346709562424fc2649d94b28e1790a5322ae97a2c413eae98b4fc57491352242aca5a0ad8be97a8228293a0e12f57489941514484a0a9e0bd2fd531562867191b21e47d0b)))))
(br 138
(k 6 27 0x1c68f8b128a1566b8a52ca9086ba2e17e50c8ba820a38d335cd297b2862a45ea561844c9632362d44594528221c5790f15645d4d0873548586b96e0b345d2d)
(br 113
(k 1 0 0x0)
(br 166
(k 4 13 0x4f93b21e2ec5a8af22e32d2b2162dc548bd)
(k 8 35 0x15f31e50c4996b0fa599aa89816545cb344c5f9432ee35cb5a7e42cab93b24622e16654c9095d1162bc2ca8ba9650c23d3308b95eab88ba9e29c7085b85dc3296e24c478bd29e384a996616657a7e24e35cab05994f2dca28ab0453242acbd14e3b8b2a4628a49ccb2161ae1ae9f97e1172dcac8911262f4998cd24642cd544c45c9f0a88649ae8b8cd27e1ec4f92314e4ec708cb17e95a5a25a35c156324af811e5b85f45c8b15e2c4a789f97e16e499233061aea88d52164ad2d44c45d5712b334659950324958a50da898cb4b5270d727c549ad15424489afa089a2e11e45cc9276968d51432fc44ca713e122858af0a297e5e92a049cd52cd131132fc4f9232762bc6ba8e2ca171514c396b2a255ca194729e634a095d2a66b4ca97d12e2fc668bd44c958cb4bc8784f89d9aa5c4898c393b29e9095f1562fc2fd0b07f45c4fcbd15227e70a3e0a74845890a09f2ccb5)))))))
(br 139
(k 1 0 0x0)
(br 113
(k 6 30 0x1ae22aa195715242ca893928a44ca3853cab8af8652865b4a8921574a097a15e91897a8e156998d325a2ec6585791e2144b85f9ae17a95a7a5342f51d1214d44bc8918629c5b927)
(br 144
(br 142
(k 4 8 0x811625ac8a8bd21e30cbf)
(br 74
(br 158
(k 7 25 0x8793f28e29e3542e8690aa2c487813659a0e5e93f15e454468354b332d5f0d517a45447c5994e14e5f91b21c2fc5e91623e41d330b30613548781a97a17a57a76083aba4545e97957c9d91b15e4cc9306723e20c9994f25a33447897136324bd8bf2da898898bd2ac9181395b4548a399a5f86ab368f89f2ca19a8d832d1f43c9187f33c2cc548af1622ac3091b2461f433ca725a2ba4cd070b3594a991335c20e5e8b28cf2fce1)
(k 8 27 0x2fc5e5592d658d15302654528d509f11f49ca188b2cc4997a14e5d8ab12733c548cb04bd0715d23e948932361054e52b17d4fd5f0556741aa53cb5a0e9385f8bc90ea18fa20a2c4378c917e0e25e8ab2745ec4784999689853d071321aa9389797e858074414648fa33cca92928a694898a9574d71c220a1874152b5b4082859a92b257cd19613361bc398b11aa24c4d8a593e2ba9597929e54c55883a7e20e6591b1ae4bd2d1a11a1384e49710b2224d4961176294968cb1ae35535))
(k 8 40 0x2aa514a790f26646c3f83249f25650c5d88b0ee6a8852a630c4488f91a24c35429cbd03396d10a5e85b25a1942f95b14632c3986693a58c2cc8b07f25c2385517e20447abe13a3d830cbd34c354c904e9664985e8539aa4688941c2f412b2665e93e0f441d0f1021643488f9925046197e2ec2e86511a224478b31965484591f1125ecb688f1522fc9697d19a8986aa463e85d49f1262cc9193b15e2349694538441c10711f35499abe20c7d0b24b48d8af21e3344285e8712fc9f0ca48c4e91326c514d71562dc67935)))
(br 158
(br 62
(br 149
(br 112
(k 5 23 0x838bf0bd3521b4a888b1522746492a28c3188f30617ea987b0fe3349d89f98648c1c52f04596a6792d)
(br 107
(k 7 25 0x9b1870ca92a4d9ad0ba28c429623342285f29a0855b55b2820f626c8b04cd632c4a69521362d5510bb24c2ba588bb14646c578892a22a48a8fe10525a1ec4d9436f4d48912da5444b87729a28ca093311627c6691a1528e8588a944c43c6788e95254c668bb29c06f574998a919a4a8b510a598d3)
(k 8 27 0x710f655d1f276276bb8a896651ca095b2f45494d11f274968bb99a1fca9825d1316259ca38a92860e22f51513a4744fa5e266454539a627687864a0a5f8c31aa2a60af30ca389f2cc9d819c9f9631764f9a32b644ca188b13a1ed5f0952a457c4e93330654c6185516222c46aa20bd2765989316250ca38c32d46992f0548bd9a629c6486490a6185e8a94ec29d5f25a1524a8379360d25985e8952f64f8318a913e4e87f2a25f817a5f96a32426cb328e1864687f3350702f64baba24cc38bc8ee8794327252c468b10cf51c2fc618ae99e8a84b94350457ca70678c94156d1a64cca893f05896a454498b313e324469854742664a8af93a1365a8d32a2838a391509b3252d0b13342bc26c2c257aa233cb39470e893eb689114e44d5d1293345183da862c2a0867a66224458998a70ce5884f9861020c4b50c328624cb305994147c539a60d3574998a720e33c45354cb)))
(br 107
(k 4 11 0x12912f2be9fa0e22c9191f23a33c54915)
(br 159
(k 8 26 0x94851d0728613e4e48994511e12c338b51761866485e9074cc2d51d19a9797e15f27ca18a715e5446991d2cc2d65f88714e14e4f88f2ee51ca9a5a28e6a84f8979aa4b46194332c5f430cbf0d516a4e4c8a5e2ec969c20a94bc5794713e29d1b0a71c22ce6a8cd47c1aa599511c2498a98a92a250c27d2f29e30cbb91b23a87843a460c88b5ae23345d89f47c644c911d2742d52929a5f88e91e51c2865fa362868797f2b648c6a8384d532c9692f2be414cf)
(k 8 34 0x43ca38c32865446992d23a46c7081151a6644a7869a6652c3b95728e1fca1a3e66ca09531865f84395e5fcad8d525aae84a47127250c5a8af0f630c0fe9d94754c2a8bf85510a28c8a95234c5355b11a38447c9b0c34cc09f57c6189b574998790aa2a4468e11a625a49ace8385f8e128634ca795125a4cc4da264748d92309c89528a1342c95129e0e251c21c99afe4ec51979574b88e88be46c2f24894510a8984889f1445755b23a18687838913324bf0da2ed2f09689f41c43cc326645427ca1a3e59c4d8932a2071114cf1c24748d92329cbd11223c57ccb))))
(br 74
(br 112
(k 7 26 0x6792f133286204b896a2e6a385e90e4e46497e44c4189324627413a1c5352c64e49d91325248c8f85d11a0a70f61cc47c97a6a1a88310e25cbd2ac74464a0e1072ee979462a423c17a4f9071161fc4b88707a6b47109f4ec2e8a31265983c87f1524ac4789fa0e33cd504d4aa991256979bd0cd4fc4e4b514e21cc297e24c5489d1aa1fc91aa60a32f42f44f8cf1c4af0bf0a71528f9961664486d)
(br 131
(k 7 18 0x2fc354aea7e4cc14e6693e0cb4fc44a5e1768a81bd533244fcafa9e14f2cd3b0b319a45426c548550ba28682a5620a499452d422c978830ba28c1a93b2721365a96d13e53c998a39760fe27c378912664ec1a8632cc4cc93143234bd)
(br 94
(k 7 19 0x438af86785389c93f4cc9f04fb0a51c488f60de9d88b35a10a5449d89f2ce4d4999628f844c8b11f4cd2f18528ea986b55d45429c27d334ac50d0f18526a09f1c55115126c879532764bc23e9789f16654c5886a5a85757726a334a891b33654c4f9465f88d)
(br 106
(k 5 13 0x33c5e52b20a538872764bc14e588b319245853a6627e89996256a98ab)
(k 8 34 0x11611633c4d8bb11e43c35c551150d2578972d4548878c91c44696d32c168589222a22c4c08912fc324cd0b52cc1ec9f95111e1c487963196554a38a327c94a6a11a16a274598cd32ca72268f8932a61ae4bd052462a22a4538a182ecd70b39551ae50ccb33d350d71924d805d2c4ca8c66585511224caf09323448ca70cf26a3896a20abc8574ca99eac835cac99e4fd3309b14e4f85886f49d4146497922a5f82c4d721e5742c51f192b686b83d8b126620a539ad2a2679350cf24c2fd2f0cf2bc5d85a133174324829294d44482e8e2116578bb32a5e44e92213511a50c919b50fe5b46589314e6b8810c91025f99a13327e51c519ae29c3f899a3e2bc5f88b2cc35c5fa2695828c32a4bcb519a2c4cd99e4a44691347c2a42d1352cc8791b24654c82a9e17e33c4386ba2a27ca792f4b427e55c5397e35c6681a414c8a9922d5350c229d1f11a48cab)))))
(k 8 32 0x9a8812da23a15219e4d48291f1360ee1e96a958910ba2ca4f88faba54c16a9599216a3686b10e659450a94542d46496611e4986191a054a561dc9c8c930c658b3102514b6895a2a47d07156384244b705f96e47c7090744c06d1022ac6793a574a9a0a16689a5a09f11f41c2a52f25a23e8e9390b332447d0f1136153f064a0e29c28c489521541a4b50b3474898e14ac0cb27d1f2a630c9f92f2b62ac5ba6a16a28c4d854a3e174558b733cd505996e0b32a4368b516e4bc4acc941c2fd1f0a933c2dc698cf23a4f9850a94d48509b0b533c5388d1562dc47455913166454b295224cb692d12227cd7)))
(br 94
(br 93
(k 5 13 0x21c4ba0e14b5749f14e50c9f88391547c5a9512a64d4b3)
(br 188
(k 5 16 0x1a55745389f21e604b68e12a25c4bf09d927454a592f2da2c49f9392a2959472a62a2828d5)
(k 8 30 0xa389c8b094b0de414a994529e43c9c8a72264fc9389395f4545a8a5a5651c42d6b1c283841d0b50c8d8a89131155745a96b2524e51f2cc3d88f9132ac47d3525e28e08b25e388a347c46c9c95170460c6f0596041bce0a5a25e3e89ca0a25a9384f88725a4ac4fce129c4a454d2d25627c50d3527642c3e90f6a429e9a96d21e342be97112f59cd49ad0fa226a989aa564281c4e13021ec43da92d45a4c095916a27c9693226a244c09592ba4145aac225a4fd4532205aa763d94715e2cc378ab13e26c5396721e46c9392925a42ca9a2a06f2d49c88721665482850c9784b12f5150b0ae0fa3d92b13b1bc1f49f09b2d44b54b1bd2ea8f8e15743843f9271622da85896ace0faa98b0ad6514428550f2274828b210b4b4a192b24e5bcad91f4fc21ca741cbf16d1152442c92927252cc89752a21f450d4527e564cf)))
(k 8 30 0x6b83f90732d2b1054fc7d1074b4265270d517626ca184d29c4e48397e24e27235c9f8fa22c4acbf2364b4c90d525650c458872745589584d93e8f90b1c20a199635c3f85312628c574a50b13248f86b94e49c574bf0b15b52b2fa42c4c99e0958fa8386d20a4a4b691b24e4bc0631266543c8c94ac5885397721e4eca390753c3f92709f2ccd52fa5ac2a8e132c5584f97e13e6b89925a44d510898fa2ec0b35f4459aa2ad3f17ea28b682c4bf25a52c2c4cb2a627c4b4829362da2944787135a2646d0cb2cc32cd691f49c325074ac8597d1563851509d05b5152ce61c1e91b20e49ca89951aa20e4e9963848f8931661c2274a994e9586a8cb1c21f53f0b35144a42fd2b44c414a507d134b58529ae1d954459afa5482564e85532c162678875b48d90b2d65f42cd1f1322bc5d8ab16135c528bf4d402c4cb4d46d5744e8679c22fc83959226514b5)))))))))))
(br 90
(br 134
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 68
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 112
(br 109
(k 1 0 0x0)
(br 107
(br 154
(br 94
(k 6 23 0x2f898a5e1252ac9b9294844f819438a4a22c8986b0712bc699572b63d89fa325141c436a6624a2482ad810825145d8a217eb084aa7a0ea268a52362425492d)
(br 86
(k 8 27 0x13d10f4841ec9f1531a40fc6709f5dc1ecbf09f21e485850a6956af84f91328e4b56b08794f24ad08664b95dca291b25a3424b5612324f52f12f5a425c5586913e34c7709f04bcb943c3b88b0e22648d9612324f4629564b45789b08534c6d09f0992c64949e9131ec6990f09f4b41ecbf4ec07b12e46c9f4fc610ab2ec23643c7b24a4cd2b047a7e2364f95211b12ea193308213e3083d8ce0f61cc4b8af1dc5d92d0b92a4cf0b91812720ab48497857314aa83897e4b49e8d328a46c9f0ea19e548bb14443c4e53f1324f45d8d30a22a51710f18d1b4a287b12e25eae89f2264f531)
(k 8 32 0x12b24a4dc9492111e6945d86292e33c2895d14a12a27e3689282365f92a958a7a42a689294a29e2fd9d2e41b47518107b3149494529e4bc898ee12a4c84a895a4ae08102908994fca794726e4bcb892b0922948da7a172c685344a53326e44c9c94f0811329e91b2557d0b92522ecae9255542e4a909b91b4fca296914a43d171171524f4aaac214a2aa548aea2e9680815e5252542044ca7a554269c10ea294549610f41b48d95728e67caa83d09a594a98a51764bc9f9131325149e8a94c42544949908115e34c9590f23645c7b0ea5a4529550824e45c93110a328879330b94b4b493129a26c3b89718a4f5190a6a1e1b454c21e928da31454cbf11e45c9b92a514575390c546c13636917484aa92d1c41ecae899a4a4dc4948296726e276b1a9a24a4c83691e55453c5f9552544bd2b09d92526e4cd4d1522bc4b9462728d8928c530246c1d26226625d3d14e34c9f)))
(br 130
(k 8 31 0xc993d0c10af18a3683119118423cbb1171152d11b5444b81610961fc5791e51c538ab14a9297127a2646284526e9685197627a4083d30225d3f12511e28c4b85a46445c22e4088d3143e93713e9c829a8d95d68c9e92a25628c27ca3a3622cc887d232584ae8830e223c27d2512b2aca88971764d89c8ae86d4648512d1194e54502fc3e9721dc36a4a4dca781492b20ea69713824e4a289692b19e1cc4086d15646c9799d2ba54ca293729e5356504315326e9293b16f574dc94564424a20aa229e1b4494a309a2ec69af214d27634d252364dca79451c415e558bb26e23ca291b26d21)
(br 146
(br 144
(br 162
(k 6 15 0x5344dc859535dc5dd3f00bade8b8678411725d82f49b1c42b4518bd0e25345f90a27e8389695d15e09e5195710730c5ca5e2a655c57d3727e534a193b68c286ab8a995f4fcac8bb26e4f55b09b34c2b551)
(br 187
(k 7 21 0x9f8c312e27c4d92b0af12b2aa5953f23c30c51b165348390f0a527e12a30cc118a2144c8cf0e21325684d8ca9b89e95b1765fca885f5535345bd4322657c2f86197e28c4390721e4fc6792f55c27c398cf176998a68a187b2546643132e4b40fa5f8ca17e194a930610e25e4595a0ad6dc9593e17e5359d18141cb9)
(k 8 23 0x99aca54c3d91305595a9f854d572be5d4bea762fc618b1a1615954d2f10b1dc2fc398a92f433d071812ca8b85193304b99e1fc2b89f2b430c4ec208962563f97507f1dcbc9514fc564af8a72ca1dca892b31620c3f95343c4c854864956328cb8a6a565e86793313311ea68c10fe2645189f1cc13e9fa0e26635aaca5e42833c146b292a56a6e4f40e64fc5d9814dc8584fc6d25a2bc1b46527a264c28ad2ac6049d8af15627c4b8610f22645698523c0ea4791613727cbc94a2a6838b193b0ea1cca926c2e4a683d0ee0c3216322a189f00a5554d1332f4bc8838e21948510b1f489855c9fa569d93717e4f481)))
(br 135
(k 7 27 0x54417a5756b2be2545395b1164cc56861aee3026794326e15cba87b0bd2ad3f2b2156a68a1a162664fd630a517742c9f92f20e1eca68ad54c50c5348392a1163044c961186ac8bd1631569f89f9521822959d1532de694ce98b2ee97852a6e156214679650c311e2ac5e9a310a1d55d0fa204b08a91b42ce5594d1535645f95a1434bd8d0bf19e96a5611e4a49994d26e5d4aca6225a19ea8897a7e27e5f8a9ac227e286ad9594c517)
(k 8 30 0x5e827827827c4f10e58d3f0c233c7d21609e8b854a6e0e25199d13222e3f862c7d4ac2f4af0c322e3285e90b25c8f32624625c5487f19e26e4f8bba5e1a68b84d1463985e897246264318a506133cbb0710a71e49e8a51461344f8995141a69f85da2e304514cf2b41a69b92f0bd22e4789793b2c61fcc996717e21d3f07551426c5e8a52465d8a315c16f2f47115a28c528a91365586098a01727c28ca928a4c44ad59226116328278d317625cc688ba265682d0af2fcb90194214974bc9b96109517c27d3d17e0ee5784ba0e0ab25d3f2f4042a7e5347112a3043e97a182648a517213e4083a92e6a48b06d26422cad09b20e0ca428c115e29c4c8ad1726983e96725e2945692d27a5180b8af12a6789f97603e8d21724a8651530fa198bd20e27c13e5c8cf2b53f216548ab839a0e0a62bcab0991592ac9e8a90992ec9b99e18727ca34ad33)))
(br 150
(br 77
(k 6 15 0x38a623045293e039aaa3892f0fa5e8830a725c518398ad48420cc508f06d2b4a68bd1321e4389311469b830c7112f2f4770bd2ec1f45290b1862aca9)
(br 33
(k 7 13 0xbb0c307d4fc48cad2a42a4558c315e368450b917522c57861a7a26430c6d48442c831390ab2e4988e20d315229c608fa106988af0e21764ca2e1561b4438730c145cc50450da30c4b8a315a20c55a3225225c266538a51868c8989765148d8389562a4bd)
(br 144
(k 6 17 0x992b42b46d0d229c418348fa2f4528790b789705c628c20fa30c7109f09f25c618a522e1ccb909714a33cbb2ba02905c294b93421b44c98510654877)
(k 8 24 0x1552a427c22e4fc9f0c445c731322945d4265331065484783995a5d89b8479524b8438db97220c0c4548971063e8b8a8a4a5550574aa8af14e9f93e22e3d8730a248c710a915a3285c8a90af45c4c85a22ea9aee2260af15d12f5bc9e9134649b91b2560b84589715e5383094abb8bb1172a4bd0710b913e8b838a561049e8528294a32e45d94d18615c6787312f48c6bc5492e11e168fa1944c86784b93e5682793f1ec25c3daa60af1c4464d32364cc17cbb246294bd58413e2b4a9aee5843f88b1191cc4b8bb272574584a91142e458442c8b8975c4418c3226b78730c22ec9c98a03893e2b45c80ba626143caee1772ec618971561c48ca260a90d327c1ec971560bac213e6284b89c9162a49b87910644c4c8c3156b3855aae27a9595307d05a13e9e97a3683151715a27c5e92b1061c42b41686146477))))
(k 8 33 0x20826c62aea2de2a48bb262ece792b0a908f2de148ad8e62ac5bc308821561064092e2bc5d8ba85c4aa8225141eb220a45d8c893204aaeed48c94a45598a9084c9710308c5156295a9484548ca091aee17a40882a8857846c813145d97509abc86283e85e93f0e62bca2aee46c41c950c5236bc8bb146265216e44849ba7214e44cad08dab644d8d4f4615a30412141072ee272a79372a6a698d614b90e22724ad191454c41364ac2364dc9f2f4678ab4f49c9a31722a442a66099855a369093735226e9591316f45c8ca7a68cc68855940f68d87924625c83813d3f0ca55c3d8732525549598ab08998ab2f2156c89195741690f)))))
(br 103
(br 92
(br 154
(br 106
(k 6 24 0x4086d15a5e44588793e2264b4a2b0622649456ace46c9c852a320a61949290e4c459d852aa0ba16825179134584568822aa0a2268f21474b57517e2aa38885)
(br 84
(k 6 24 0x1ec8d93933a1d44993302546d0ba4a49d899aee4c52506d674959052e26842282d29e4e55d1215542692d03a825266978978970ce5f4b29ad21e5547b0ad27cafac225aba8c3)
(k 8 27 0x25a1cc279661171b4674599332741352d2422fc4b58524a4f84e85a2145584e92625c1b4a50418b38f23d92f0a6674498550ca594be8412542aa4e8872ae45c274a70752bc4b8ab14a24c5f98512a4b53907b12a46c2692105a2fc5589325a12a4b8d330c25412a3d8ab20c968a50ea2e84387525a24c558a52ec30a13452a5a534028970e20f24a8850955e4989552fa0ea272aa89f2564c4b093a14d53d2124a478254959990b64fc338908d623c5393e46c2e825c9530a16c3f86725a46c9c9651ec1264fb5a09752c198570f6318d68a21264280972553325abb9650821ac9087f0e26b4bf0908e2254368e604f1ecb2b060f6898899334bc4bcab1a62ecad0578ae48452c9093e29a4a845043c5d242a692d22e4e4b08f625ab285859d4bc25c6505555481)))
(br 106
(k 8 30 0x15a4bc9587917e074899b50b6b090b10e0da2682d4b405d25e9692b342b09132be41ca909f2ca8c97530a5e422c4dc978a513743c3893e564c28872261744fc4388b11e17c8386b22e564a905a9291f10a2f29c84592b55422eae85d226564b28568a52e21744796510a958792ea6749c8fa19d1743698509a634548d30e644c9c9550fa598226b095d4b44287d23e55c4950f2e2564ba95128a4e42cd5520e22e4b45697ebe820d2d1524cc268605251f50513f1474b51b)
(br 130
(k 7 22 0x8b4aca389f0959029991f10a27e41ca908a2ba4a83e92b0f45859d16163426eb09812be59cc89712ae0f48392323e53d4d07346ca289689a0624e8a38972e245c398bb4642ae27cb39bf186a69652de58cca9b52c2614d698d5e4254bc8854e40ba5dd5d2fa5349f94517e4b521)
(br 156
(k 2 3 0x55495931)
(br 150
(k 8 20 0x9e1b41b458d171ec25c6718602ea421171b49f1ec0e9552041eca590e2ac0f643c8129c5288b83da5e4845393a1732864dc0da4bb5e29c9f2ea2429984325634c25c6718c464a58ab08251c528752661684f92123c4fc5789704f4ac8b83c9061b42748f22c53c8b84723634c5589311e44cb188726e51c3393f2cc4645692108f10ca39311172ccaa8e60ea2b4898872421e42e86312620c5984f0d2294999762b20971b48d88b0ad2ec5986517eb0836a4243c52d2b0021771a62ed3f0ce22ca583d90e4853305a0ad4fc2b48716623c8b82b05a73cd198d2961ac52a62554a9)
(k 8 33 0x7527c9893b2b244c1d50f11e25c4aca512f34a0ce624255990866944594b14a9988f2a483827ca585d3164dca38ab10f214318d49161c4478a514e5842548117612a35a5621d4d1595542fc2fd0f14352caa94d226be8085335d42ba2ea8a2964dc338a731227e4f90b25e21c54b5a0214ac4fcad13760c4087514a22c3e94713f2fc989756141c49596634a50cbc9751761332b4b2a7e554d6854452d075352b13321eae91314b564a2899a760aa8d21757d28a5443687117634c3aa6e21e2b52f14d22d2105f8830ca6b4619071a62ec398439521c4528751025d445a422cca38aca1e8f82a4bf25e5d4c593117521d8d10f26ece85695d0ad5142191f2524c443d510bf5842fd8915d6741f4bb1434ac2a4b1b1a2429783594a15ab29472262cd17))))))
(br 86
(br 139
(k 7 19 0x15e3d83d8329a62ec9907b1328d8a290a2ee1ec2551b31210a20935226498499212360e24c5351929488d8514d7a4a1dd2117e0e64989290a27243c950d347c9f04989f2869b9631921c48982e96625a5f95d13527a25c2a52d4a561094a5a49424d0f1668c83988d8bb296584208992cca191306724c8f8830ab8f64b8969820829c894a3247864d2d3326b48789ab82574289a92322543883da424e49d04f92d1ec8388309d34c2a4bb09d46cd5)
(br 89
(k 8 28 0x4a89f2bc5483997624c4dc8f0f6535210cd584948ab13727413268d2134c4b46714f3541fd4701ed213344852d46c4944c85a2ae9c98d04fa425143e85792a4e48d97113a8f8a79395740af494c8a4251cb093328a978968992524dc1b93d19a484998478f615723c870412661ec9303f9aa3484995e1c415c4793727c5584dd2d2721c49d05787122666a3608f90e8d93305a5749c94b0f64aa7e28e1763b827c8f21c388af04f0ec1c47f13a24c4cc5708d8e62bcaa9b10ba0ec4e86d30a2ac4987b09e2643f8a925413e969062fe44c9d97708725e209454844cc94a4a2364b4a58930a2242548714dc5144fa721262a49283893e6aa6a2661ec4987d11e2543f89d27233507)
(br 84
(k 7 18 0x7b14e41c4389723c51423cd309546c949371cc2152b047a4a10e858752ec5149e8cd2166a41492b26e23c12e2647b2561fd2d2362146484b8ea14e908ca0d221e1ec1fd1b2423287313e23c23d0724c34c4b83aa662eca592f2be10e4f86509a1ac5449291e0eaaa93d0750ee9584394e41cd5)
(k 8 25 0x46c7b1cc4bc9093d2ee26a8d88717e3389d11e13a0d247cab25c25c5f46929a2749c88f27aaa84bd355144d4498fe24a578348731564189f92b26e46c4e8610d2228b1821c971ec3b84bcab1cc9192b1332564188797e23c4d51b0fe2bc570558f65140f64bd211822de9f847a6e2fc5397725251449a4a1fc57857906cd84fc24caf28e3245fd4b0fe929192aa4e58901ccab49455460861132324b89235149c93f26285827455a5e0ec418698104d315e43c830ab4cc339070ee1563d83ba3e0fe428558660e29489692646d210a723c1069a93327a1a63f8990ce26a9788f28e1dc8387d1262bc4b91b0f63989a899a5e6a89488f23612c3e8691321c4bf13503f8af2363892114e4b43e88513f1a4838f64381dc33a4a2423d8932561fc608af27227447898a360e625c9f89294e9e92a4f8bb))))
(br 95
(k 8 29 0x25c54883a1e3e89910a3344940a74f49293b29643c2f8fa44d330f24642cccd10a6a86aa2e10f1948994717627c0e82926296840a72232494b091e2722cc730bf97d06a50c8c94f4cc1f52b0ca5548b92d2724f5290428e2a284f84ac81464988989528d824c4783d2fa2ec398329aa51489a4a214514cd10413d5c431129272514aa92d18642ca91325344d09f29a43c4652b2aa4b44517f2564b4aa83299a43d21099a7e46c4accd1252528c93112b4e445c9988727619ca18a92de22c3992143caa92a14d43c5fc8d92a12eb084128a23c6a84a99a27a90826aaa11b1352b0ea165255390ca4b535)
(br 89
(br 93
(k 5 14 0x1312aa6a86a834d3d29a9f93127c34d2513d29427d2d0872a47d1994d44c921)
(br 87
(k 5 11 0x4ac5753d2544952112b4642549aa72584aa89aa620814e43d99a2aa4652d)
(k 8 25 0x8c9311f411e958cd0d551c4fa5a5141161f52b13a9984cd315745744b5194e41614147d24a4b413c9f057ca74fc4f83525e47d2b1061fc7b03e9a62c28d89287d22d1709c8fa8389c89ea3627ca29251cc24a9987328a46c3353103a11446ca92725e44d0292624c8464831929a895a4227a19cae8c92561f4be94d13918b4641cd1b2f24d50515922eb08aea6213e9284e45851b4fc8713523c4f52112126446c3e99a3888c8968fa0f42683ea6251490aaa1aa1aa2969a93f28a9e99909992b27e8c84cc733224aca2a7a6649d30a2321f4cd2aa13523d2d2422644100868d9374f53f2ce14c0dd2b038a7a68c30881186515352765744ac64a4227a4f895a0a03d88f1166685d07a64cb289d20a8d8648e60e6a58a722e5751912112c22d251060671ec5382b89611c2ba3390e26a3981cc670f41cc9f1064dd3312941c3268d8a92724c84dd3555495)))
(k 8 22 0x4dc1029284bc43d1910f4c52b10e3894522c4852d092a1e30a4649ea5a8b8389215541aa969770cd4cc97a8e20a9c88b871324334c69552fa4d44b90f09a5484e90527e24c3d9250b658c6688788313a5dcb181890f4ac8b10a1165488704e4b190f204831261dc2092e12b0f24587b22621d5508b152988549923162a42f86710a4ec978c92521e4898a526e1cc4389721e998fa045a569493920a5bc5492111e334a29371330cd19c2e89713a4648294527a21e9093923e5584d4ab51c4384cd3d09d4acbb86907b484278c120e2568c99217d5949e92555425c1cd0f2564dc9191328e3251706928a4dc9a88f24c24caf25425459c3ea4a13a9789aa7a25625687a9625e838a908545ca29390999771f5050a58e22546a90f1395349d89aa2e2669293d4644952112b4b49f)))))
(br 105
(br 92
(k 8 28 0x4643052d041cbf21e1cc33979242274359260fc3185f1254bc2ba4b49c8a2ae24c4a716118240a2e4588b88a09d45c908ad0ea9a91f08b42c25a9091e1172fc7b0a713656c4793508390e2ed3f0963542fc8d092a1e20c7b07b2b49598527620e4cc8792626285821c7b55441c5189b294a90811254848d93907a1cc4288394a26c9a86303190745ca71fc41c6d09790e45cbe92d29a4ecaa86317642cb30439025e487846a42554a690b07a4949889d0da2b4af0a921e26c6094d13a1fcc3)
(br 86
(k 8 23 0x27c08ba7e978339664f94d15224c4f2ae20c3b8468ba25e2bc8f10f56c3589284f90642c4988d116354a68a92b623ca322624a13e3d88d2ee11a3882708d44c578969330d259846c9289f0ce3d91311e4c85494523e534428930a25743504c9662197e0928a59464f96623c4288f9172de2ec9c8854bc3b88f9523544685d0d65344990b06d43c89a6e23e51c11727c41a9626c478432b69687712143c8998211621464813e228a2256548c926a10d3129c48424d4527a51c4853322e4e507)
(br 62
(k 8 25 0x13708f4b49c92b2962744093d20a1366a828e38a5a52c8f87945c5193e13f2cd07018a5a494549531663244f4a518223282820d1925e4089314b41c4b459a6620a4bd1f29c159494988531821ecb09511064d8d52561e43993d29647c8988114645cbd0bb84f50547c8793e8d88f9170a923e28d3725e22eae88fa9a30230d0705308f25e8391725a43cad97a11e828812362752104c49e9665348390509e30c9b096a2e57cb793b2664e44fc9b10a42ca6896aaa2a63387709991b2fe59a8e2b68f93e24c27ca70b30bd46c85893272232bf8539824cc83a5614e4148995215b3545496123654ca690711945c4da1e13304fa7eae8772161cc6198522e4ecd525a29c2cc2f53f2563048391e19423ca92269282b69e895a5a46d53484bf)
(k 8 24 0x20e2f83253313f4ac8f95526a17e1e50f49411e839060ea89813f4b48b45cbe8a913a214a708f079604878bf3265f458d450b32f23989915290809f4851f10b55c2fcad8874bc4fd4709b0bf4fd0f0b34c42fd1749427e928450d21dca284c53f2fc3295510645c5190a28a4f48d09b27422e17a5fa7a8d9390bf04d17a574b31aa1cc27c6d10643ca689c94b4c44bd3d03d9172fc8d09f2752d0a391e35505021ea9a4a438730ee2625790b25630c8b8991aa2349e93913a838928b32421149688d29c4089e8a2a362bcaa9250bb4b49c95d06d21421c4d85f91e8785f85988f2bc329021aa43c9d0bd01d52527a5e9368384fcb313a2151704e99d45c2cc9f2621e44292509a324a746471))))
(br 97
(br 95
(k 8 25 0xab92e2652d272a38969462a44e5211212e46712a52c8b89689705111b51cbd08da7e42c9292f4ac11833851a2e2788b93d48452d3927c13e06725d394fc14d19c59a7e2e44fa8e52d5509f92a45c5984c9523f85dca30a34e5070b388b89555c8383d1354e4bfa56578959472728f84d53115755427e5549492a1e89491b68cb08a692d2e41f42f0954842f4670a241c4b44b57f3140fa159072a44b43e88f20e4f83e81f49b2f4329432565f4ab92d14d26a5c883a4212eb784ba2e1fc3d85ea621025788b91f56422e4093208554421c5ca7e1a45bc792b2264668af2545dc5dc1c49525c9591720ea98a949420e40826238a4a4f92d3550f)
(br 98
(k 8 29 0x27ccc85e54d12133425c4d98349452d612320cec285352141d0f092a1e2749ea2e13e45c83889a7a4153904a89f25cb48671fc4f465087a7e9581069c92e3b9230831ec2724f94627e22e9c8c95144946681991c4a290217cb592f26e0eeab9291725553f2c648ca8a4222e9c89313621445d831464acbb083aae52ca389f1991061951f0e63249587b2cc13d47d2b46c23e23483256554348ab04ad212049d12a28c12e9e95125e19caa9252725849f12b11720c4ac9f46c1dcc908ba4a87852c712422869798511927a8b88792b334498a34d4af12f10f16122e4e42d8612aa6148c8671464b86d04f1dc45c8794f30a464aa95e9f88329a3320da87820d170a64bc498a32ec8c9475dc4d812e368cd252535612aa26c8ca6a08b9765543694b136084258af1064e4a392ec184c8ca5a42aa9c89f2cc918418f64ad2d)
(br 92
(k 8 20 0x4c41354d2b244c5196528a12e1529784fd0f27c8989793f2ec45c95a62614ba8a34b422e4c49f46c4bcce9595e445c4795710f464c291b14656c9509f09f4e4b308b93a8f82cd174144c4918811821f4969751465145993f55412e878968972ea27d5528a9084e91724283826c0da4f854497254d08958faa68a912f41c296ae95504fa9623e90a9a156c6836a5e20e5492d4fc25c5349f3042a436a628783e84b48112d4bc829213424b8a912a4ac83a2e09f25cb311728d25)
(k 8 25 0x3351b09e1ec8292f27e4943f8418991562744d8e225625966134a38bb0fa03fa968d95b17627e9290725e14b1364bd1f22e1253127c5182bc19c9f58c5d92f25c0e241441c7d2ccbc8bb13e4d53905189f0e652c9a88390608257a425845d8d5262aa84a84f48291747c9f25e22e4b8a320e2ec92a3226a09d47d1b11b324a39612aa1fc548d50fa1364d49724a32814f20c56c24ac18e25797f28e4fc97a2e5991b2aa22e51c478c10724d4aa93e28c268bb4b409618224c3d853232478fa0ce2144d12a2640be64c1b8c12c64f8432ac9b83892e15626e46495a9a668be8ca46c4e84f89083392b25219421a4a3887b23e9a80fa11c9f1b4bb04f8da274668971fc29a4d43e8dab088395211e25c4fd311824d49782a4989511569297a2728c8cd4b50f))))
(br 95
(br 135
(br 146
(k 8 26 0x11726a594969511ccbc84129ab988397215cbe98311720e498a698a252ac89908b126578949362b24c56f0935842ea51c3299b13267466961326564c189329ac083da0e5f4b79311824ad3314712121c95a1618250d5309b04fcb9132564d294b4bc6a99d19a1874bcbd2fa5bc95a66534b588f05324c8384cca390e266a692b2424b42183715e12b41c4b8872b651c4792613e24c6309f1269f89fa2ea9841d472d634297a621314cca392b42c54c42d4d28e1265698212e4a46a8432ae45c17c930e62a44792b2ed77)
(k 8 22 0x5397f2525844592114d4c4628a922e12a4c4b288f27e11e498c519a2d6a692f28617713ed187b0aba324bd7f54c8d83884f95a6aa6a2a62324ccbd25e45db50bd26231453b2205692a10c1ec9307527c3c81d0a2135350be28e548a69020f44687d2e412e5eab61362048b88c92e26413321c7d2a626c4c90b27c9a8a913129c2b63d89a4844fc2a49715e1cc465350334ac219172e413553c9728656cac82728e0d49583da622a68b90b1762422195a172252909262521bd2049730a26c9598a12e4ec27d2b2321722f87713256c5dcc517751c9884d86112e2049a91b2f54d4b414e51c3b9331214fc2193922e9698213e2f45492118a24d07))
(br 159
(br 141
(k 7 26 0x13228a4d43e88d2ec898b909e9769088b90a2a64083db260728294d17f15a91866ace2541029e84b12a2b45c8850b3414a693551c0712b48c93129a4389526a2e4428ce0f6a58978c5143334408d5194b7845c918f62e4a69051769c84e4870ca5f48b84bccd4c4a90a28f65344694727a4f891931147514bd16713d51d2b)
(br 144
(k 8 27 0x14e1a45485113255ca692d2d64acc285ca1648c1e8a991a1723e90522e4ec5e8cd15317627c554b92ea15a2cabe9a920a3e94d276226968bd13b4ad2505c51723c539572721263292b2469e85c84105a5344289516f2aa4bca882085a4f52520a2f49aa8a0fa28a554bb2727041497907a4ac4f4ad31425eaa90b24627c23c5cafe172b892b32a4eca795905c9252ae2045e9654b48f88526aa28a298a2349c892a0a334750baa72594ac9512761d45688f2fa56cbf8b926a4b529)
(br 153
(br 87
(k 4 9 0x948948952cc5c88d27a204b78bd)
(br 149
(k 5 17 0x1571525bd2525a3346aa8e19cac8c526253c4b50b09f1ec5693d)
(k 8 36 0x874955d18a5649493128a286a691f26a10c3185f0631664d4a38430be9685d01f2143584091a0fa2cc750ee20e09327c1c456ac21ac2e82d08647c2b47525c2b48504d4d43b9162ba12656aae01eca68724b42f9792624f90b2462349701164b9192de9d86b0360cc3d9432be4f90b0c615c9187713cab8ce44c4c84584f95a24c9507115a66821d2d0ad4945985c90242c2689513151c829ad19a5493d0838851522b48b05490edb8cd226254a70569232161ec3e9662a4668810ad24c2b57927a328ae8b893e0f49a8459523349e93609727c168a912a24a2484b9024f41e89eae2194bd0950b0b32534b99792621aa5ea7642c4d95b2ae3149e84b4a6a8e21427d352e441c230a929c2054f04c53b27c8297929a3349193d13656c2f8f61268994612628e09e25a948a388d3559927a29c2693e126569351470d524d571452e2918a90388be63cbc9312be234a697d15a54cab85129e48cb917942cbb)))
(k 8 25 0x5548caba2cc3e88111a5348b88ca7a2326689eade16627c9a97d256355050cd27a6289e9522265553108b0b928c4394314e44c47828d8f13250cc11131944bc9b11318a2bc519451aa2047b09f24c2054d19302f946a3a5608752c21a1631e1028b89329a42d230870971023a8ad12624624a3299a1023d856a961a32264792328a5d84086542c1c498a7227c2052b04395a44cad82b49721624c0e8350ca1e48c8824e49587b13622c5189f09a204d52cc10e25cad1021f4a94b423c4089e95e2563c86106535423c9f1525e82edaf22e18acc87b0b92b45793909f26a5385fd613546a43892a2a45e92b26249529))))
(br 131
(k 8 23 0x4a9391252ee08b2b4c548418a9088a0a2a4a90aba4c45344c8c089524c2b95f2a252c9796126212c415394ac27a9093912651481056929172439572c2548a592532a574b08a92623542fa2349ea42a2aaa08f1d4c09752d24a46a9612e250ca693d12e2549897a1452cc5196127a5545ea760ba83395154d2518a65c3c88d2ca3353329a5542cd051332a42593d51c099b3a929192aa204be96b1cc4acb911e5849489995235417cbd0ba8f60c25e8a71335443c90e125484299471362f44b01e426b326bc3d93954c5e8a32cc355310b894718a998a34ec9f1391814ac8c93113e49517)
(br 139
(k 8 24 0x29625a28c62969246b8985185099585572b42965d847ae23547d15766c0b318a5da5abf8208714e461496a8e2724a8b90ad0572ecb493928624c4085f2460e2518b917a2543ca320e629c4f4952b62e452d612bc3142ba3aa32608969692fe5ec8293517235491929176958968a395b1914845992b2d2a58bd14e4f827aab94f2725dc9d8450b92bc54d474b44f8bd12a11f55ccd4c41c452c66ab62c29196914b304335312424e417ca91312f4314850ad35418aa292a19b4c5350bb26a82848c9a8c12422ec51a5a354b946c2ec9e8429354842f8c104351c2b6a3a962fe2546a89f1ec44d9b1774ac304c694628e9889595e4a525)
(br 73
(k 1 0 0x0)
(br 133
(k 5 23 0x478cd85f54b17657c288978f644c91aaa304a693b272614bca423545555325659c5e53316f53c4cd47)
(br 145
(k 6 25 0x2660bd05e92a2ecad91331a5fc1b90e5bc3f8af12e29c2b52d1524c4aaaa62e4157514a7a5a9085e9aa20a354968a91729c85d9214ad2f)
(br 163
(k 6 26 0x28a599130c65dc8295524a4f42f44cc5c8c512a2b4d392e4a45dd450fe1665d96f0ca29e4b55327a26a54d5b0439669c89695b46c53a5e2b64e4b38636144bd3129a3049593b)
(k 8 28 0x2664840c88b95dc9db261729a95b4ccaa98d1934e45dc53a564f87f0b32bc479a713b5ac095a9a4e45c87119d6718222c2d93146c52d132ae12525c25c9527a1720f62a64a55b1722bc1eca92b45e5394846a8811192f42b83d00f6bba422642f45ca6a254972721dc9f1532262582f45492eb485e8be17203152caa93e51828c15a2e4632529984faf66357715e54c8993919c5dc9c93626a8d82a4b08b48e215e4c9131aa568bd14618c0d54d490826d71276a994b1024a4cda661dc9f0b495554cbfa7217f59c47cbd2ae4851b13308755c5fd1b56c4f4514949992c21f4a89252265683390212c4c82b5353544f84f97a4b96613e0fa13e96a424645398213e5dc495212865a52b09f2ae4e4468bd1465dc539252aa57495a6297808993124aa996627c870465fcad9771729780c52625990e66456a5e2e4a6a6a13e15727226d2f1aa23cb312113e999130ee4b84f25629cbb)))))))))
(br 135
(k 8 22 0x25a0fa9289310a6bc27c438a923c26e9092f04f51c4cc8712627e549720da3b89090645c1369091726a2b20bab989b4943b92e0970da4f9571362aca3917126306428928ba6341f57d0712349798a0968da3889290a144908972f40ee629612566685486a92653423c570c642c958ab19a56851c2a410d434bc559334c45654d1313344b92122e021ccd0ba9795517caf96b18a484c294d25645c5688f0e6c0953106538538aa89b29a4289591a4b4548bd19a264a5)
(br 149
(k 6 21 0x5990525a23652a2e25aa78598be26c45d6911f29c9f11b5349f8ab1774cc47d2321626e4992515a0b929d21)
(br 86
(k 5 19 0x6d226a586305a47c4c4a745c0ea2cc9293d2628ba6a1669b88b8e60a254854a662642cc8f12646c858ab)
(k 8 26 0x4d8e21dc53899494b32522948d8cc91b4c4a39191720fa8284f42f45151b11e1fc369662949b90554caa9aa4e49f2ae05ea4a4148c93127a4fa6a1724844fcbd2ac0ee5991913244c4188f13651c9c92e033a664f82053d484298992ae23429d2f28e28a8d98a0b94fc4bcb348c4850b07108f0479662e48726a9688d1610439662c25c82d1043187523e1dc9713d2a44982cc0fa59a7e968732c625a519350a250c8f93e12d22650cc294520a28c538790ea5c8b194f26a0f43a86d19a0ea27c9717a13e3c90524a25aa29661469184b9261351909713e5283e90a05199b2e29e92f20a3e8388ee2152113210227c4187738a4949a8b33320faab8b92c206325c3b883252614918931469684845d0815c43398526a21444c971725391931407111a27a548bd29c498994b45854f05382e4f89685a4bc8f8850b35149aa620fa56c9a83946d17))))))))))
(k 1 0 0x0)))))))
(br 56
(br 131
(br 138
(k 1 0 0x0)
(br 109
(k 5 21 0x2627189f23e2cc6789698e568bb186334879191a62fcaa8bd18a4149f91d)
(br 135
(k 8 47 0x24a0f20ce4642542fc9f494908cca9a0b6b185526e314bd079262464611255bc9c9860f23547b1750f2234730bd2041ec9092e1fc54c6195e24a3684dc2545791e18c488d527258436897242204254c530ccd17718a194469392324c4b79372c21b4c90cd20c4949886d13e4c8aa8a995d2f4328931061b44b9392424e86687912e0af13e4c4448992de1e5252c223cbf26c35413e24c791aa194959390e66184d11a2bc3f89d0da5c84f8932b4484668d513a5d44099e1213347704382f487355530e64c4a793b13615d2f45695912e12d3303555d2fc9fb4619eb29391335342f4af13211a6285ea4217aa18832c62748b04bc3ca4a2ba5797a2643988d0ee594b88812424e44e8a734ce109795a33caa93b1866b92315532c638b71622a45d8b325a4f48e905)
(br 102
(k 8 37 0x8c90e04d45cbf13a15e6185f9321963ba8a4ac408c51311572cc958ad26e1344092118aa9a726449f97909f883132274328598ce61890a563244887f15a22ca393b246256061a562b521314649475bc11a4a8b328e514488ad2764c49793f192464a308752c21c11a6188113228a568550be8ce62a721464892b1928ba7a17945c4e95d0fa22c90a0a58425461a4a35425e43a1a1161212b4b309a18c4087d09296650c3983d2544789c97e51c6187910a264488c933c059996ac96f2861f46a821cb327e3d8678b623e4b8632b425c45a8e2b262825cad15e484bf0cf15a4186790a1e423e598cf2442bc318bf2644684a8af3242746a8731322352b0bf13a408408bf21a51a6617e2344e97528a3243a9471225e9c22dc6391d17635c9392d)
(br 113
(br 105
(br 98
(k 6 15 0x12519235421a9789ca8a25e6b8de8af51ca6a6657c0f699aa62744951d12542c26657ad607d264b592625e57d17)
(br 144
(k 5 14 0x5e82bc54a5a49c35cbb13263c9b9734941aa3cac22349c91d)
(k 8 26 0x17a16e2bc11e969912f4978994c4234c90af4e44f4850999174f5131314744c44f44e9aab28ae8a723a54c9b92f226264c391729a5856d24e1d42f451c4b5453366353124e1e42f4c912726245cbb0b34f465ca312e27a538a38bb27a29c8f0831310ca2cc3f86f2244789714e28cb712f28e4c857891936588598a31272644b8a71622bc9eaf21332f463d4727a898478a3a5a5a46489b2465943989714e3e8328379aa44c478a712e1cc3e8b724e4e84789d2be1fcc889b2464285b8bd47525025cd52dc598c7146564a28938c9029a629697a1fc23cbb0910bd48c858b72e22044685e8fa1bc5395e24a514b1091296b28488bb2142f49d13128a1953907917a2349892327a50c649792d68ea1a19224607521c9788d4b45e498b225ccb68550a91944bd5310b2b64cd2715f21448cc8ac224a2c42bc43a668682c5331e44348910d59c49d1d2860655148e96d4e48997a594d7)))
(br 100
(br 147
(k 7 30 0x1aa4b43a87d2665344b42ec73cb707f25c21d7d15d4ec26cc709b5e54b14b5a49985488958453d3713b19cb294d15311e2ec3c88904a5185b8aa17a6b8a989b2c5250d68bb1462449bac62f4850978971ae92943266584b294d14ec389691a4e424acc8b1ad248c24ca32724cc53896a5e09b2b4790bb14e6a92a09b14e28c9b8b131a595250aa654a188d2724b51d1970ce28c998d73141624a8c530c18a8e92d54463513)
(k 8 28 0x1bc618a726cc28a3162594b394311a9684945d8530da4b98729a1545e8b125e28c3c8c74c4328852a20a718645cb788f2ae968ad2546b9610a71314943289c92a0d54b4c30929466b8988d512a52d5743430cc50531ae2ba8f86f0a717a2146b8a32dc48c4f92a1362548d25e26ea186a8a1a5a4dcc31250bd1ae30c912c22358912f1764dcc509e98635d514cc2a29d8553060f2a59630954b44f4c516218a6b92f17a3e80de2b4c792f0aa29d2d4ec519872de45c354c312d55c2b4c709b4dc31c5d97330e4dca59570fa1e4bd29a1868f826d2d2ca45c538d7186988c55b4494a896d18e5a45e95f44c52d1d))
(br 145
(br 75
(k 7 34 0x66c578872ec3f91f13e2449b90b2fe57c418890fa32cae8b70632a44c88693a1861864e8b10fe264afa4a31c9384f4d5634b885d8af12627c6389935c4946a9171962dc4c88b0fa5686187d21a2344c8750f6194515271ae628938bb2968e82bc46a3a3544d8a72ba5f43c92d0fa2c44a89e95a9085689688b31ca29751521f4618cb05d95e628a393a0d66a91d4c415a564aea425143a89524a35c9d9612be59c98a260c547422cad14e4cd39)
(k 8 30 0x5e83e84c4bd32a60cc48c7102928a72bc4988914b24443898a7a53c4c96502bcbd4944c4d51625684d90a1aaa888589e8b115e988d710aa28998c71364343791f10a2dca889930c2b4544c327417aa58992ce2c4cb89d49c49d1d22607d35521042caf10e55c99a5a264399510bb15e0bb2a21a4a78752bd332ba1ccbfa1a15e4885e96e1164e845cd52765685d8751621945698e28a4282b5330fa25a5749797a6b85f4978b494f1ae5e95e1b4658c70f62dc4289d0d61344c98a27a3152114744c2d66294f2ba4c51d09130a2b45652d2fa2c26b98d12f4740f2868ad2424b4a8aba2744c4d5099314bc91349c8d0a2a6247d39))
(br 142
(k 4 13 0x4c414b53d3718649458862a4e35c971461e45d90d)
(br 175
(k 6 19 0x5197a17a26cc714e49c2a8b32ca254659251aa1364bc6b9762a427613e63a4a1f49784694e1624591717a56a5a26462913)
(k 8 32 0x27a6a91709997632c08d434aeada578b30fe0d513b2ec950faa885798e14ea19172162dc2ed270971762cc5b8a335c2f48904d97608c238672f235c2456d30a162a288909a1f44798615417a2dc488cb4346a8ca04d97a35cb6a8e60cb58c70bd42c8b92709b2445987d19622461a620d6354234b11962dc3f95122e244859271864180a4d509545c5187f12631cc194b2162dc9387d262b28354c34941865789f0fa10e5b95225e17ab187d16627c4a8b72741769885da7642c8b87d24a136598b11312dc4ec3ea4e31c1bcd72b52d1311474948b8a32da62913019cc315a65c478c8a264b87518e28a5d92729a35c5ea420ea4f4a387f10a44cae89926616ea295313e1864b5172424c454d4b11e2964e85123e9c85985144b92704a104b296d06a26c4f89d43424e5e90b13a2cc4d8cb2543292512220c12a4895a1628ba5a0434b4c30b35842a82b52510a30c5ea6226479))))))
(br 144
(br 130
(k 7 22 0x574a68958c328a4fca589719532d0d274b68578c323430c4e9a61642de34c9d09a1745182908a1f4309591125b44c8ea35c928469792fc1ae8689d0d727c538b313f2fc658b6a6652c5b5370d71d4c50619721326588696635c929062a65f4bc8992b22b29b8bf09a29a469ad2ba29aa79450da9c82fd2b1ae29c3b89f12a30c85)
(br 134
(k 8 29 0x4c95e19c4987d13a18a6186d0a21e42b4651122541985f10a23c4d85694e1865c92b09d0aa95e5681d14e124ba9452ae17cc98b910a6780e9661552b44c8b90f225d2504395a0f64b89f0fa26c4e84b0b219cab89788312e5394310a4ac5c91625619cbd0af0c23a824c4388f2f46787318126c0f49d0cf574538b90b91e42f5a509d0872e48d07564c4b83299624a619a611626c4b84b93e1e46789f8c0a6620ca684c8e634c2b4972ba5784f94614627cc50a330c2f4628af2e4d7)
(br 92
(k 5 16 0x7934a13cb88d70e625c2696508717a26cae94d2564dc978cf13e5687d13a2349c991)
(k 8 37 0x47824c22e8f90b2de2a69f8438ce57445d3d09aa2a4a26c5184929a23c4487d13f0f43c8184bd05a1244d83d09a1fc4287d1464cc750bd4ac9c84793e5f8568ae0ca4681e8d720442c319322aa948c319627e4acaf8b32c613d2fc624264b6b42174de99125219650c9193f15e58c5191a2242895a27e4f839986a285b48d256154268751ae1b43e8992042de52cbf0ce24c599912da1b4ba96307a2146b89f2f42fca296f2ae52c6ba9a5e430c6ba4a4cc102a593f19619c368b1ada2ce619791594942b830c816442965f89f24a166618e613f4f55712535c49485094aaa1cc7f08509a99aa6628578570da2cc3284924a2f43f89b1064ac56a6e28a0f6b194d0aa27c5f85733c0e64dc13ccf2ba29c518871869288f08b1f42bc9702fc731465687a2563c83291a35c40929272698618288c32aa1cc5393327c19c8b256214568652fa1e44187519e34c9d))))
(br 86
(k 8 30 0x19c698af2c635c28c9b1125e8a58b21b435c950a29aeac9712d21a6a69650a28949a69296608528c4f8931a65dcc18439364c4a689504f12f35cbd0af52c5389796686852c4395d10a27c51a4a268c890d2e24c4ac8c50ca1ae4aa5621a9e89e8b310b2bc4d9631cc9b89d05a48b2fc4387316626c54c9721a1b4b189d3545bc198bf29e27c5149e8338de9f9792da2469b9591594c448d4d13f47c269961432564dcc19572624ec9294d2b252caf27a18c488d509a2fccf1454e48b955)
(br 156
(k 7 19 0x9f83d192194254352fa9e86d14512a1cc5992b2bc2349d0a3302bc88529a6345c8d702bccf15532c6b4519860b332c9f274b886199235c1cca297e1964688513d095a7a1b4c329632ca698a35a7045f8c91325bc9b971256bc8ae94d15d5e4599c118a5ca0a19222e4697d1725a4aa94d1aeb6931)
(br 134
(k 7 24 0x4d95e42cbf8a711a24c9793a51c33cc91472e424cc50b91265182cd5d27c2bc3084f34c11aae90e0979726783ca8e32c29d6f11a244d50a389f2cca784895e20c4d92e17225c4c92519e13e514ab94709a4fc9592330659c3185124a21c4998a4c4a68579461f4d7022c9333c4b8871ae3148503388517228ab787d2326b86bac24c4a68a31664f45389d2f40bd2bcd327651c24c9f1454bd4b)
(k 8 26 0x2c8750599aa4a8354cb2e44693d13f24421441492972ae84c8911cc27c4294e20c4fc9d0793244a45f95e25e6984d82a642a4a5c42cc951253141e8592fca686d09f24417e42c3b88726e53cb488d13ea39462bc54d3d10626e6489d2f408b0ea5a44897a2349897d2ca534c993d12e31451d050970c512e6a84d9722649f057324324372fc28c4d97f1aa4f4b89531162444194f0ee2756f15ecd827c458d32cca79470de494858a304f9aa2f457a7e1cc4296f58c6dc699630961ec5789909f314c189d08b2cc2fd0b26218ab49994ac2546652533c17e245252622242b8b911a2144b87313228cd7))))))))))
(br 135
(br 113
(k 1 0 0x0)
(br 130
(k 4 9 0x27a9d94b24627a5f83549e93728e3246b8a747cc5)
(br 111
(br 109
(k 6 31 0xa90bf04e9aa1442757d1362a44889909754cb317d32c3d84b93e1522b986166ad8770bf4dc2451510a23432cab18e3241cc4c4a90a23244289112e2343c99a0912a49d8cd53c32c890cd152678870c9384544bb)
(br 107
(k 7 26 0x2ad150aa9520c317d4d4bd2ac4da62262ac94f2a21864b8948b92cc2ac156989932a2958aa93517a20d0b2525943a897264126858b356c2f4ad91f54c4aca98b34dc4d429e61a629984a875584216aa94f26a5dcb489712626cb08c3132468598fa26e30c9d897464564cb1552624d4e104a9866284d4b92328b842d3b2a653c9b8b3132584629193342a4c9)
(br 98
(k 5 22 0x8f05b2cc9188b17632ca3854a162051f19229c4f8b90d621c9b92f19a31c8b893)
(br 169
(k 5 19 0x5547093d19230c3688105f92330a58c9d97f2da5586d1262ec4c97a18e5489f26e45c59847c9b93d2fd5b)
(k 8 31 0x98898a9e5dcaf8cf2b6224b993730a29cac9472a224cb193b1515742cc751855944c56112f0794c449d171362ba328cf4cc8a85ea6a17e6389582cc9789d92ea8889262114ae947272186a78b6a961944da3212b2f51f137276564a588712b4bc6197728eba8c70c28b7a621628f88d13e20c30cbf4ad551551562765d97713630c8b8aa17e9a84cd1933c8a9720bf1663552b2a24dc37887126584ac97728e12b5545392f2a252cb1a6a1666395f27627c5d91719e4a85594714e18ca78992525844e8970ee1165493332e5dc5d8b318e9184ed3318658cac94f14e2549892322a594b389b26a4ad3d061a6248c368970fa246448c91352c45d8732c64cc4091519e27c6389342c0972544f93a474488cd08a144328418ea2cc4082752b2e48a92312613a6789a91a2242c24aa320be92a49cc31728b8235354a426c4f8972ca2448e89309530c7d0cd0cd1265898e13b4ac639171269b8e1065324cb)))))
(br 142
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 89
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 112
(br 106
(br 154
(k 8 31 0x1cc570ce0ce18621c458ab214a708b23ca58830911ecbd0a391f2660a49533429c5112e0672fc3d1021342452d2ee13112f2148f9192c646cba94b25a1541a97a5b44788c94e1443988b09a20c3d8b90fe25c9f1312da53cbb89319a2446289713e5d84f92b1263345b4bb10a2443d9192622546d05b4910fe2ec2897e20c628b90bf25c2fccd0971041049f0da5684c42251929c3d88c99a20cbb86d07a1e44b93a04a95a4649f08caf21944bcad29c3c84b93b29e2442f24a95a5584f9760da4784b97e26231575056aba1484a8aaaba5d43c88a13b27d2d09512e0f42884d13a4b4b68bb122584cd32c1562fc4989d2aa2aa2963992f0966584ac9d0da3345f98612eba8618ca2aa3c92a20c5d84a9162e44088c8ad13a25448813ca730c308851192ec1e8bf27ccf)
(k 8 25 0x86428891191a525a989472ce0795544494314e4cd3f2fc4b5530ab13322c7b0bf45c1f47f02f93e4b4d30da2444ccaa8539a61fc27c87302144a586d2b44fd6505103995a2e45f89f5542b5193321724088caa61128b8912da59427c6d2ec1f422d2b30263426881122678538913345544498a0bd2b429c8b11e30c3687907d0da22c9689115a34c9f0bd3340bf574bd2ac22e5c85ca5a17a568cd2ca5d9590911166949b87313f2ec3c92d4ac5dc9f86d2562ee61aa613f2fc539633152512522e1dc478831223142e97108129c2b4cf2c65d43c85687952c1cc952b22ac25555077334970ac95d25e9f8cd32c2aa32c36a625e43e95307a25c8b89f95a2aa6285d0f23349d))
(br 102
(k 8 32 0x33c3d89a9963145f833d4d2325c44e93912e5a4ba95d2fa19e09b30cab0558a730cb9933126156b286906e2b4a793b0f65f86192e23c92861a6e17ebba6a5bc14e15c9b91b13a4acc304797e3daa62623288d01e95a9084944695e6284d49722e46c3684c95e3143288d32c9512106295626c678950fa574b4ada408c585bc929861f48b97721621d3110254c1f42ac4389113646c9f9212164a8751ecad8489354b429d3713f2ea204bb08c94e4e8468da5e96105795615a255250952044b4cb17a1ec2bc9d2e623c3024baa630cdb)
(br 98
(k 8 21 0x6d2554d05127c5d84d07a45c0f424c9527413e358bb2b4b085cd6d4bc224bf11719422ebc8a725e5e8be9b64842c65f49d9474fca68c09532c25a57704a17e8f8b2a560952752909a36d55090a7e29cb6827c5ca4232c56c810a7a42a693f2c204a6d8d7040a7e29c234a9a425f92e13536cb6a721351764f8af14e5bcb889d5a436c2349aada5a425c9095326e50c5382b4974ec9f3169789b93514f4fc9d8a790658cb39470c24e5170db4ac13a4ac8108b4844d46d2c62c24391215e2ecb793f13a29cb697a9682ca4dcb0a7e675810bf332a692b31a16f555210be9356059f13f36cd285ca5a12930cab8a5a6e15e4085d92d2e42f52f0bf2b425cd717525421c6b8c32642b4db5dc5549685d912c585c88909f5845592b0ba264538770c32545688b2b636d6308932525)
(br 109
(k 5 13 0x6992d09f1565f8990fe0572f44e8ab2bc2ac5f0d333c33c9711a20c618cb)
(br 78
(k 6 20 0x53852ca70ce51cb7a6259c559211350a72142149f07a9f95b2f430ca588b5343b87f0bc97a5796512e33c4bccb)
(br 94
(br 105
(k 6 16 0x26e4842bd5b2321d42a86525e29a5693b012d25574aca7e5dc224578a68c19129685ca7eaa8b78655a425e51d2522e4dc2e88d2e21549591b4c42bc79)
(br 146
(k 8 21 0x6188709a8f25395b0b247cbb84388b0ce06a3993e302d285fade2aa17e9f9872c620ca9921163534bb95b11669419c872144fc6183284f97e3384f9164dc3b83248521c3d9361472a64a4cc8e60dcad0851b41563687b1814d44fd2926e54c1ed6d2b2136bb83c8854c4d28989530f6b79ae08b5744f88f2ea26c4a88711226a29a2ba9faee5b44d53113615d54d5723e5f88fb4a1ae4846d1814dcaf0a7083157214c311f22c289630bf2bc1ecad2422ce55d5315315330c8905787b2fc4f8832c626c3d2de1369b8a9b4a1b54b09f95b4848c92929627e978c915610e988448f22b4bb)
(k 8 27 0x4c45bc558af13b1cc1125f8ca2ec9b93113130c94aaa69410a9f83985590a20c9b9332246044a9ae15e9883065595313367d190574c4254579ae5d4604449952ee979215740892bc4590e55ca3a9617e1ec2b88b0ea134418af1372624493e1120f2224194b923e2768c9861744bc8b0bf54c2556325a13430c550979126b8a98aa98657852c9522e20c4f8c30ba92a20cae8af1e47b13127e30c3529c1172fc478e60e6448350ea2049f84f15e24414e4a8c212a2254b09321446c409290ee23c438b926222c9b12f2622e42151935c15e2acc31ae10a5c91f2864cc5f0aa95e4c57716720c430a79312fc5c92d33260445d4b13e20cba8c58f232a8d9372422889088c8ca3684dc5a52923e51c26e6190a22c36a626046bada0aa2243082fd55214b684495d4c44189b0551b4604329312bc17246c278f6a582248525a51c948b927cad0224a70ea35d312a64841a8ad2ed35)))
(k 8 31 0x1254841160869694f29a2149da42116959310b205c93e24c972621944292b0fe1643185d12262d3508b1dc4c97e0f669824a399164486d0bf15c3244b99e07b2fc9509484990b2629297e1bca68670da3244d8770ae20c4f85c87b33c6995e1124c4bb0458459312e44186f132165251ae214b48890bb1b44a477045972484419672964bcb4a6a3244a4d31210bf52ccf0bea524aa2e15e25a5d8b92aa34c6b8564b791733c954dc4d44dd171554848c8732626589089f03997e62c4286d1761fc3385d92e0f64f83999e2a6b186b99225e9889b494659562425351b)))))))
(k 1 0 0x0)))))))))))
(br 105
(br 98
(k 8 32 0x2344f90b1972264dc44d3310612327cc71272ec44d391212fcaf12f0af4351b08703d0fa4b89f45c42c48c9f1064ac9c863a362464688f12e45c44cbf5ac2ac8b16908d8bb2fc8722a2344f9320a592527d2324e214898ab1234cd1d0bf13931c6511710b09f2269988922e50c9b9565b43d813499a9a8a84f81ea8a23ca894d2165e81449f226544519271f44548108f0c62fab59261515f4b68812ea594a69154e44e48b01bc4590a5584d1265b4b286d22a1745f8ca086a665596d0bf454a68a321646828d2715621c9c8652262349909296d2864c4399934bc5189313e1269b92722a8e8328bd484d7113045a7248c4b89ca2622e519ae21a44c89127544b286d14545427c8d29a1fc5d93d0e6474a58b3236649c64fc488b914e30c8f905)
(br 147
(br 130
(k 1 0 0x0)
(br 86
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 170
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 142
(k 5 25 0x192c387d24a50c959792662469788308d35c9f88f12e27c678bf2da5ac548c31324546a90b)
(br 97
(k 1 0 0x0)
(br 113
(br 76
(k 5 19 0xb483d34a4ac8a8b494b2c64ac909790de0e6898ca09142c7d29a5f469d1717622a449653221d525)
(k 8 25 0x4289d0e61f4548b310d28c58893022a4a1d4919390aa434a88bb1025946a95e17a4d8378354b705d0e64e4bd42c4d91b23c10b494649392f4c7044951354ac9252de4ec909650ea28c2262f93a1f4588bb1068b84d89d0b12bc9704995210b494a39392a25789796659c494b11124844d9ae2ca2ba4942ec64a1a50c3e92112e6a88116621a4288991e31c21caf12621a558b129c4944944954726e694959512c25f4b897a4e45d97e0a61131e4be91b2d248c494b114654424451a2e05935d671371462a4919512c25a4bf1174e44952d2f4244a7614057a4a989790de23cb69672c24ac2a88526e4e4a190d2f45d8c926646c53a9a26628a5384189b0af8b116e21cbf8ab2b22154529c22e2acb492311731c5ea8a4b4a69ae1332c4af12d3542f48f4344c5790bd2748d08f08745c5386a97626d15))
(k 1 0 0x0)))))))))))
(br 112
(br 106
(k 8 35 0x8b8731262044288d0fa25a9890527c2f9632aa30c418cb17655c5382fc9f16624c1889b0b209c218512b427e8b9721ec368a9a3e17e27c8589b1222746188117a4cc3692f23e95853ab613a2e4cf08315a2f50d0999722f53703da2e27c7709f17e24c7f033a7a55c9b87b2564b48b87510617e5685e92627a48845d3d33c8284fa1a21427c6d102262262678852324e8cb1728d844827a9fa661cc8b92d0fe19cbf21a58caa8cf1961194349b1224384fcbd23c0ae4f8771162043685993a17cb18871064cc4289b0bf25e8f8c312233c97)
(br 130
(k 8 35 0x4b51b25e44cb193b0f622c4b94d13627a9988f19647c909551b62344993a13d256534908b92742755509f11a8d8672bc22c850b90cf4ac9ea7217233c2e4830b236c4389f4649285984f91b2b25bc92a2e4ccab88b08e25c4784ea3e4843d88699636c2c86710e26c29c9311a3e84e85792e19c19e4e91b13e0d4908cb45c2e5472da13433c7d2b62428f88711a224928ea11727c468932aa214ab9470fa23c4d9211725184f9390ee36cc306d10213f2aa1e49d1864e4478670ea494af1364c8598188cf45c8d91f0731b49289b1861844289708a16491046a7e47c6787d28e5148d87716627c489170ea5f84590d2aa484489252326b8c9)
(br 156
(k 2 3 0x5745c865)
(br 134
(k 8 30 0x117045244af0bd28c2bc830fe36c24487126194458cf09095e36c9710215d09f45c4587319e5993a23c1bc2cccf1b626e4f8910ce19e4b88726c6182bc9d15a5c88b84f99e5d44388f0b92745507526e1dc9086517215e569960b310219ccf09b27c4594b1462445c8bd0cf2ec658874cc17230ccf0ad1762cd1729c30c6d0b317628c5c88b0cf27c15e56d2f2f42b53112229ca68978bd4cc3c8c34944945e8cb1862e45387929a4f44388f102244ba921236274aa8fa13f2625e88b94e1b41a88711e30c30c9d0578752565552f2e4a691a2b617c29d332ca4a42b52511e144a687b07733c3687d2aa6484682b44fa5a28a99847a421942ed2529a2363984493613e439312265e8a308d32c2f4c3027a8a494aa95d3244946d15725e27c9735c2e41ae4f97a52caa89d0ad33c85)
(br 78
(k 5 16 0x121171514ba91945c4d88f4b44086d11f55445d5d14e53467885)
(br 103
(k 5 15 0x5142e9660e64f8328da104ae96110a1ac8996f1b6256948b9)
(k 8 28 0x2265989f13f166534bf4848c93109f4a40972d24f89124a8b8bf0bf2344846509911a9f8a70731dc24297a1624a36894aba10b2fc8b0bf22e6b82fc9b9325d8948598e622e46836a363d825c8b1251cc5d95d0da4ac8d9371461ac5792696845c6ba5a5c8851b622e0979452aea98b91461852d25627a8b86ba42c993334a12b25e968db13145c4b5752961b48dade045296a293311e5982fc8ba963a8554d70f21b42bd4b0578ad10e10c2aa5a27c2d89314618452c910a22cc3c97e4848da7e25ec0826c890da17c9887d10223c1a9191131d4bb0a59472766d4ad9a1242aa8ad32a2b65c8732624cc8b85caeaae8aa8229aea68398a2a428f8850a68e613ead93f0ea4a456c8f06b9361d45f89e27e242a69763264fc6505795b4bd4b059a7ea386b90a25e25a5fa620fa2fc3387b12251c2fd571b68f851d2d0e62e49892910a8ba4a5e85685e9372524ac6da661cc4c48d2ca554478a70da574c9)))))))
(br 130
(k 1 0 0x0)
(br 86
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 159
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 170
(k 1 0 0x0)
(br 138
(k 6 27 0x2bc2460b31569789329a0fa5f92135c5d897936325250d723cb382151750cbb8552f4b688d23a7191b16232ca3931)
(br 113
(br 144
(k 5 25 0xa593e25a639592f4c38990f2694be8971764cd2522e24ab992b1132748e89b28648c26c92a6e26e4691b)
(br 134
(k 7 23 0xbc93d29622c9891b1230751130fa28a9196925a26cbd2b654ca194b058a8aaea5e17a9892b2ca25a6aa6613344d390bd0499620855d459c9896d25a11458923514bd1466b86ba4a46cb28ae89da5a6a85b8a297a25c5d8b7a725a49292344c44c6b8fe8b8514d7276534a886f11a59c8d95d42c4cc5144597a29c92a3a0fa22e9288990a1dc494b316220c4b82f52f31c3a848aca26c9d)
(k 8 33 0x3252d2d256cab8b730a58c3e96d2b246ca592b11e1e4911314bc4f48b87d44c13d4b53151c2dd612a213a57868c9c88f1324894b1314ccb089895e2464d89189da7a26d3711746cbd11753428a4b53159428a9ba3a1174f48998e13944c5f84ca3a25a6a8ca22e2fc1a91335c3a85985f85f9174c42f664c998ae92213465c8748c458992de6b8518b158c114790d71668e835c8ba5a3243c9632da4749897623c51c57d2f44cbd12e26644cc696322e6a81f427c27d5f0ca20c4d9ae5bc4e8a32865e85e91e25c5390a246958bf91325a58c9da9692814731c0ca589ae2ac35d2f16e13452c8f12f56452cc912e9281aea397a614589952ca59cacaba9691306aa624e84e8de234429611324e50b)))
(k 1 0 0x0))))))))))))))
(br 146
(br 103
(k 8 41 0x3985f86695652c3992927a1448f89722c2e84d07a1f42d86d0ce20c3a88112b3545c82fa5c9633549f0869725d8af09f2642552108b1aa2ccac94d252514cc8550ce25c4c97d15e27c912aa7084c9ae0c94cc5c8d72148b827c9084f81ed330aa1ccbf5f44887725612a3288c99a27e59807b1dd5534a19c998931812cc3694d4849e8cd13e06e1e9190932569491f027aaa6449495d564464b92bc12a32a2e13325c12c9f372464c184fa6a4ac32841a2e19a5985988626645c3290a5545106a96621a24c5586d4848b9190aa244bb0af19a4d4c91b67081212bca28514dc8f9472ba45c4289092e3345d8c91b6709612524c49f8b921644c6a9231564645fa9628c6395a08b12b06327e4bc4b9730da6448caba4f4d68910ab3245bc9597e5d49084d4cc669c25642e51f0fe31c918b715e30ca78d722628c588a94148a91d2a22f44e927)
(br 147
(br 130
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 170
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 113
(br 100
(k 8 23 0x47cad18652c4d90b0bd23e45c6b80dcbd2fc2686514e488a58339065485e94b17e6847d07921426cb1098a965145e93544c28c4b4a91545e445d832ee4d4b29610d72f2584d59354bcc8999199146858868aa1ae4d85fa6e0f28f855a965349511312f1e53304b91725ec39572762ac4b4319b9112214548a311e31caba1635444c870d52ec2ec898aa1229b91f136af8db05f8f28e85951331421c2f51318a1744a8a30bb4bc09a5684331c35d2d19b12a584a689704d44d1711325e45c6723a18e9b8ae92d0c71544191d0fa5888b91f26e1744a9aa25e22aaf94e36d63)
(br 95
(k 8 28 0xbd44c349cf0aa454438c50c392f156254bf8db1223c9432b410e5fcb29592865148a8bd34a2544e8f2245ab29a12244c8fafa28e6188fad21a53224ea5611f2b4bb0bd35c30ea594326a6ad1d09d28e4aca69352e60f29d83e88f42cd5b7a1ae6348a9a11aa314af95309d4746d92b4dc2be958ad0c30f2a3861a3e35c2ad1d10b2ae9b8898b11565d95e30e2b6a392b45c1bc588858870fe5e8c70a352c268588bb15629c3e89332e50cad16e34635c6384b9624185b8d56343545693a1aa2bcc31b69685986ba6e4aca386334a55c1669694f0d62acab95b0e6438a697d5dc4b4c317f28e1dc9a9612ba514abae64bc21656aa625647896ad236c8e8bb28644c67)
(k 7 28 0x30c9691d21a0958998a926e8f96e55ca189552c9d8db25e42c354531622646181e4af4b4ab0d51b628c5889525e2ecaf92d2cc4dc2f44895632852c5e90b2ac8f057a9617a4dc3c8810ea61cbb93b0f642c5894747c8692d1862642f4af8751464e88f1b61f4830a59562265798a30612eaca2e16e2f42f45d9332be4844d8810fe3789b9062644291d0fa30c6291f35c31a6e425cb14b44d8db30e2bca707925a274c7)))
(k 1 0 0x0))))))
(br 91
(k 8 38 0x13357c25e1764393d4cc6183ca621944e897a5a50c3994718e12226c618d73241aa9e92e918a7855ab256cc192d0af4bd37097a5a4f4638c345c25c64962133324ac95b0fa5149694613a4b4db0579763544e9870e666ccf96d2ee55c3f88fa9e27c4d94516228c474c918e634a388f98623a9b9630c34b54b12d2fc15e558c923a4785192f4ac4dc318bb2564b52113115e31c4bd211ae8588e95926260cb295b2f64ac9a94f18e514a98bf28e4bc8b92344ce319a4fc8c905)
(br 130
(k 7 34 0x30c1565186297e45d2117f4cc5792309f2cc4b547033a5a4486502bcd725a1f44098a45c6d0812e445d4b0d720c2e45f8ea10d4b43986511e2ac912ba17e12e999aa0c34fd1f05f93247c40899a8e6689990a18a6d89f9927089aa2631c548b117a274b4951)
(br 112
(br 153
(br 107
(k 7 24 0x8997628c3b97d0518ab2164b8b9314378a70511325782165dca689f4b4a388525c8b0c54d42ec96a4626c3287919215e4a91909513e13e9486f2c25145d89b1922645597e1723245f8512b29882892d14e5743c8652322e49a8be15a9586290212d51c24255a7e0be45857a9a0e624ca690b0ae22cbf1451bc04f4fd2f56c4fc2f93e29a9b84bc7313e288ae96f0ae48c858bb4c4bd)
(br 93
(k 6 18 0x10d3321f45c88510214e14b224af2f4a385997e17e29cd50bd57421a9795a12f0f2bba421aa48d3712358c2fe69cab8a72428f8ad30617e9190d216be86a8cd4645dd2b)
(k 8 35 0x1472460ad4bc9712613517a5689f2264a48b13528c54d212b613b2469795b2ae51cc90ad36cbf21a10d2f44088312254cd49292422e44f95e53436d312560a98439664ec8c9350ae5bc8995a26c3b819cd525250cab92f0f624c3c8770ae21c1e97a1724285e9220ad28e6a92a12e329a91b648428c215472045dd2b09112a1264b95e26426a8c8bd256204cd04c48b10a51c2494314627d45324bf23e4353f01b69a95a0664a92d22c908226c9896a7e5bc428a313e5f86694e48c90a5e164368810db1922cc4094734e42ca18a30a323e2143b91328e1b49198b4bcbd09897e4b49b13f2e4244af2564344b9563029b813e4d4ba8a725c6d93d22633436cab4fc9090d0e650c5c8a317f192144428b31224f45c89695a27ea38cd3021b454d211464349aa5e1925792b26e62963)))
(br 109
(k 3 4 0xbf0a695e33481)
(br 150
(br 107
(k 7 22 0x57856a7e0f6378bf0af2644fd3703123c2f4650a224221c8990d26e51c2ed231cc1ec7f16f0e61743a88f26e51c288bb28c2ac538a32564344349917c2ec5785e97e5d53104f8a31560c55846d26e8688314e2ae3984895e2fc4342d0920863291913623c970971326182a86d0a21749187517a5c85d8f215a0ec628730b918a4b85e89213e4c85e8ae23c7d)
(br 95
(k 7 21 0x5d89f264b79450ba1d4d08650e613f1126294d4842cc5bc4f9562faa295a15a4884891e059aba9f9173545c85bd3f1465b48b8352621e4ae8cd06a8654fc85b425e85e8278ea45c3f8971322ec62aea17a5bc338732ca30c9e890a1623c2b4cd1562448b95e1654bc5585d90255ca3856a2e23c5c8d52622458d09e8bd1728b85858736648ca6919216bb9471775bd2b)
(k 8 30 0x9896128a4f53f17a4dcac8d7a962b6b197615e58c750f60914fc4589923c418578c30449762b4a7077264458619261ed6f0b295e95895b3e12b2bc2693763c19a4b861a62a38265130694849d92b28e59c15a5dcbb26e23c328bd25666afe04b98a1bc3c97623c9587b0791865e8a715a4f84f821c89a1a0972bc992e618c3b8c317a18a4f8869224f48c9761e42b4730ca18a6a84b8fa1862bc3d8bd2465c8379360652f48f15b33444d9b0b30bb2bc4c8650fa22e668ad0ad6344589b0f61764f94e51d2f0449863342a87d1161d45e9310972b44788137a1444d8b90f220ca329a2462f4ab)))
(k 8 29 0x21a1fc4597515e30cae96d27a1161b57d02bd454fc3995d27a5e83b90627a9589910b25425e604a290b12f5bcbf05c95a226a99752ba2bc9a85797a2b6a284bac66b8baab2aa84f8619772b66ba6e2764fcb299128657c9e90b5344f4398c32ae44c4181b4af58d1f0730bf27c5392b26e2e44190d2cc15a15a598a710a30c3b88113e08f2246b88515a5e85687a1662686b8fa13e4d54d0ab28a5faaa2163697617f5f44b93d0bf166568bb0ad2e44a89945c03d176bb89f1566ad5529a30ccc85eaea45c9eb4a0612f42f9a513226c2b41ae15a8b8690ae19cb790b2aabe8aab4aa285795623c408aa9352ca0f4559a52e49e92b097214bf0fe58c2f46d21a0d44488319413230c9f0bd4ac0153d09a1542e85e8da12a3e88690a47c4187f0852ec4b8f231a45c8692f11e2544c93717647ccd))))
(br 140
(k 1 0 0x0)
(br 159
(k 1 0 0x0)
(br 170
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 113
(br 138
(k 7 20 0x12314529e5f9630bfa462fcb18652fa8f8a29920bb18e2fc64a3e4b89794e45c13e57cad25e28c419750ad4cc4cd6315e17e49864851a6e48cc50c92ea12a518ab0f28b8628da18a3e82ac4a95e4ac3994319225a3241b96b31c3e91706397e419212f445c45cc923c48c969766b842d3b2c64cc4b8c50bf95e6951f19245cd5)
(br 139
(k 5 18 0xbf16f2be6b8b314e58c518ab2f44a87d12e274618d54b4898c5)
(br 98
(k 6 20 0x63a164c44191d04dcab2762b44288f10e30c4c8a32429997511658c5f9ae4ac4acc909d853d232bd3311e13330c564be9692bd4b28e0ce22cc9226246484518c935c44cc714b5b45f83eb1a5d51f)
(k 8 29 0x58c5f95242c9b95e18e648850c91751471929694f25e2144b9890c92b49ba461fc19299a865b49a84bcbd42c25cbf146054ab22fc58a4615a8589921a3241a85e8ca122b686d05a15448c8531cd705ecada5a36c2ed4b15f434b298d0bd9654b4baa8e585230c70bd2a4c994b35a23d0b0648649ae968db132136588b6b1a0a6519a52c655c4291f4dc2fc7d25e9886384f97e47cb189721a4e89b87b0b30c73250b11e2ac17a91a9e634bf82f5332969789894628e5644e94d2fa5b4c68a32764dcbfaae1aeb18638a19ae2fcbb09d2142ae6b92ea289985597a2868f8bf26a6182cd2d17628a9796329e1592868f87f26a29c9f3545a49a93730e17a52d430bd0d73244789d286af85794e51d1d06ba5e51c5786ba3e8982fd4727a5343c94321620c649352ee5b4b194f23a2146a89d2964dd2b0bd1aa35ca789785f9ae5ecb988323e58ca7957156858a28ca2ec51d131134d425c9b10b4ad21))))
(k 1 0 0x0)))))))))))
(br 86
(br 99
(k 8 31 0x9da5a9b96128e5748591713947c3288aa8622a9e843a6212d1168a93612222a969ae11646c850bf1324cca78a898a9a89681d52d48c22cc52a22749e89b25c0d21165f89d15e5a48d95916e4ccc544c35c4d87f13e4bc8591f24246ca59370521bc9d91315e2644693505a2442a8f2058a5a918c51b629eb4893a96296a893b0aa4f45792f23e29e898428790f62f44c88d24421462a365349c9354344346b91f2da2da8a86ba2e2469e898a262145e992718d52aa2ac8c8cf)
(br 138
(k 8 31 0x1371321944b87924216e9689f28626c558a7a4625aac85f92309f53ca70bf1b642c5d9432962f455959272256979232444bc8b057d3725649c4d93528618c5d8bd46c1f49198a25c55a3a1372c291a6626634a54d2f29e9e88d93d3244ac29d3735c49d5d0d725a46d6b0ab9270991164e4b1a966943eada0d75b45b8794dc5745594f5844ed1b04f992564ae89113255c5d8b74f416d26e4389f16e315692d64ccaf161057a7a16eac9694752347c2d65749b99225c3c9230d74b49ea2e718cd1724c4aa8cf)
(br 147
(k 8 38 0x24551051c9994b2dcd51ae1224a88312e0954b43770c11748d0d50cbc96111b22eb68648a59aa9891f0954dc9c92103c9928e875032a3648c3a9170634c48f9611325f84aa9a0bd434a59372143544d07929e4cd3508ea1a52c578bf29a18c6a93511d574bc88e8fa11d09a5744aa464d53313726448c98a2ed6853d353140c943442d6d654469851b620c589332ba53446c85a6a2643e88da3a14e4288b92318b3546d8995944346a92e0bf5e4919173159709892f53ca888ba76584598db25657c45cbf09694ea1939242246a586aada17a36d1d151272584989174cc1d49915123645cc512d53452d1f26a5d85f8999926345e9511225643e8a714f48c8b89aa724849ba26719452aa464658cf)
(br 142
(k 7 31 0x14f2dc2dc314d71321cd1f0f651c488bd4cc53835c898910f62c4598cb2a651d3322c52d2f17626622c4e89c8bb11619c3f96f14ea895d48c11335c97a662743787d28c0aa9195e055314bf0a8a666644c87913a2bc9b94b4d44dc3e8af1b695817e48cc516e9b87948410e5f84bcbf1f45b9790871943c86f0bf48c20d330da07d324850994d4324a702dc5f98a9791a18a5da367184dc9a9c655c5954717a2e462a5a5146a9552324fc6790b)
(br 102
(br 107
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 60
(k 1 0 0x0)
(br 112
(br 103
(k 8 29 0x9f9661a104fd332362bc956040ca6a28a9896f37a13616c55b1a5851904c92ab28850950e66486489a8d515e69495135465170d513512a8c9bd2de214ac9656645bca2aba12645c511330515159106a96629c428ab09d45d2b02549da8a1b4b325632845c510290c24f4654844bc9f87534a0a2a62328c92328d95924210e0c9bd0731442548c9211b44844857d28e45cdc9912624649707d15e12e498ce2fa3f84b97612a5843a93115458c8d89d16624c8ba6a163484a287d1265743a84526a4288d88da7a4c4d54344d4354b186a9892de6f4c385107b1cc3084b90a868868aa1b421a9f95e13a2bcb3272565330af16c4344c8972ec274b2a2e15e3f8978ce26a95ad211b2ca3253f11b4d4429215344dcdb)
(k 8 40 0x9fa1a04614cbb06e4eca19131461cc3181532ecad82121a14ca192e10c3586f21c95843a661d4265230d21dc8f87f0a18ca484950e628c4d96b09912c9d82550d0ca54c95a165784b94e09b92e5d92636c32c9d09aa7e36c3f90d09a26c598f610e8d82cd173544185d9563242364851714e1dc218632864cc4fc0f68ba3648c989260749d90b131114244590b32621449195b27e5e49ea5e28a8c84e41951b2ccc913d4acae82ba6a25a25a24d1b26257495a8e057a2e2cc8714615e46c9507b24c4b85998a398a2ade14503746cb35842aea9a9a09546c9991717d4848592b47c0ada6645c338952cc972364d416613c3186f3721353f2560f68b86722c15c7711b27a5755f23e144d507b2644fc9586f53327a26a8d931276314499661161cd4d09594d4fd5d24213f3543389114e2642a92b4b42cc908fe21444ca317616627a9095d126314512acbf))
(k 1 0 0x0)))))))
(br 103
(k 8 26 0x12e46d354cc1d4bb2b24f43289122e1fc0fe194a194f26eb89470ea2e4b186122e2cc24cbb0cc4d52b2aa07724220cb58ea15e26a9483089708613d3f59c24cbb1a516412f1dd670eaaa84f8c615d1d4b30d60c998134a55caf13a9994d2b25743f8bb1b41d51b0cb0ee324599550752ec330332141265d80392e6a825ccb1211261ec898ea1fc3991b0660ea598659560e6648852550d09727a12f2426594726e55d0d10d2e44d4bf1920b34ccd29972865649495e4ac8b8852aa9d827ca388746c2a95513522e3f8bb52c6d9c22f49c879)
(br 91
(k 6 25 0x25a2bca894d2964d44b53709b2ac53cdb16212d53d2f1314e448cc51231566b83c9921924d49b9172ba2ec578ac91711a5a48692e48d1305791725a18d372b25346ba427186a9132fc8c95527e4eca28b9)
(br 112
(br 107
(br 156
(k 5 19 0x3d93e45c9084310a1b4c50a232c648b94d4d695d2324c491895)
(br 134
(k 8 25 0x2356718725c0cc651360669a8852aa13e3a8b38620de0c45d82d8aa26c3288507f58caab260932ec4309f1a41fc5d8ce12e1fc44c751466583a9552b259c4f8a326a2141d1870ce4a84fcbb11a42c4996713e1ecbd025a9f97767c4cd1313cc186724224c44c7b0fe0e68b89b0da534af90b22c4849689a8da48c3a87b19612f22c650931731335848c95514e2ec4990b1364594f26e0fc4a96325c4cca7ace12e3faa60ea26c4587327e12e2ec931551361749a8f628c8b95e28a19c8986d2524c428d2329a1f4c90c516751448c2d9461fc48c6f07719464c7507322c1bd6f08d28a9885d95e1563689192a28a48c989651561940e8872261d4c90a3a9a176919962264b42aca6b029aa360a313c288ab1261cc9a8bb08d25c1d44b8c611a464988a326a46c5e90a48c1146d2e40974fc658af2ba9684b89b4cc4854d2464c45346d12332454d351332553b)
(k 8 26 0x2de56cc5055aaa17ab089aa362e48c91245c55593027650ca997127ead8f6464b4ade27e44cb3969156194aa9535844d9a513f242a68aa8864d52d13305c8891d4b294d1561cd2d5742142acc52264846d0bd1161d418a4595d2acbb0968bf2249f86d25e958514bd2aa5752305148b90b112b7923176144cc86d4b49993b25e2144b55d4c401c2aea28930da4a44295d26a2f219c85a6626aa396922c8c91326232c91890a765344d56b1364dc5d8b925c69495)))
(br 95
(br 106
(k 8 25 0xb893b13e45c1669686727a26ab387d11a29c8b84b93506107d25c5d9130ca55d3322c5fc2c86f2262ac278d22ba3b89d859aba3f8914fc4b56f045d3f1664bc45d4512d4d4af9312d65a57129e0a74b4a2afea584f89766c2329a93d25428a4b53312345c9d96f12d52d4713f0964ec4f8952969584d48b0ab1cc4987b0fe23422e4592a13d4fc912468d89a85d9350d254c538c54fc22d2b122aa805696916122999310a215d2ac10d230f61ac4f10e2cc22c930aa9164c4598931cc1e97a27627caa84492248d1f)
(br 75
(k 6 17 0x12d2aa1ccb692f090a8a33e1cc5d8994b4ae85945c2b8858ce27c4f44fa6615eb5815d4529a07316b4a4ae92121d2d13f26431845c934ec0e6a2a3e25a4f96636c5c895)
(br 92
(k 5 22 0x1534b43a91625a4988d04f27c1395d2464e45d96507a02e1649184a17aa3852cbd10c4b54d23e11428885)
(br 98
(k 8 24 0x8dab62bcbc8f6978932164ec33a424ac28829c46c731ec858511462144997a0e6a694f28e0f62b825e39890a7253c9584f0871dc5d88512d51c3391655852c4293946d1711b2aa13c9f8311764e454c2bcad93b0ea5c485a8a46d211455342f51f12d4ad2308f92f272ad8bfa7e51c9584585b27ca6885176948db14b08591628c579175143b8670662ac1448f82ed2d4841b89f46c9d824457b1a5843294d25a51494a7e0e646c52d1727e4e4b08ab55c2f49a83990b27ea296529a4f44989f1392ac1cd9f4ccb3)
(k 8 23 0xbb0c9a5e5989f0b31cc45d771451942aa5a2141129792a2d29485104d5614a4429210a22249c91b4fc2ccab93f5540a28ca3d97a1454b45d9392ba4d4b312a9e829cb795711a2649993f4bc8b83993f5146d8b794529628a948a2b025e89512d6f45155d10a22e4fc45d6b21627ca294b2ba36d6556c1169e93311b2aa96a6211b4d54d09f9161934bc5995d4b4514570ea4e4a68852529181852d1814d40281504a28aca9652aa2aa4d4950560f44fc969460552f44f08b1fc2369aa7227eae84490a2ecab14b0a712a4d48b122534aa83d10a1d51f)))))
(br 79
(k 7 28 0x57146274ad8b92622ad2d29a16d45cb315d22454c5848693110d5bd1746c46c9ca7a08725e15445a2e2ac3f8771ec6d813a15cc545d210a5966aa89509709e6a85791b0ea0da6a88b47c07521cc512a22d6307507547c1189314659c3d92909a0cc5dc8b0ee51d3332c9584594e2f439885)
(k 8 35 0x8b1762cc3180cea99653061ec4199f2d64dd2d2ce18c3790e08b2653b10a0ae9087308b83296665855012921cb595724645c8ca5e20cb321a4b88d1d435867c6519f61cab92b19f45c2591610d2ed0b0871760bb21c2884b8ae266b38598f69786b3144bc399232d62445d90b1b42d65552f4ecaf0458b310646d1727415e438fe0cb0f64b92612f22cbd08d26c2345d94611a26a3289d117264959472764cc498bd29c45c2ec4b5174345e86328e4dca6885097194b90628a745cc913b22e4cc3396328e3244987b2545584cd352ca4e4629b609a89932c2b259a8a5343b8bd31425c7313a26c5588510b1211125597646c5c89547c11311a5da2e21c21cb31221b44e8730fe2544989b15646cd5))))
(k 7 27 0x15622e50ca898323e649ae44c60c9198a2149b84cd1713729c96a7a0a7a7a918db2ba534af12d4bc2be648c526e9a82348695ea5825a57a664dc1969894318a2cca889f45cd50a58bb29a2bcc50bda2e4dc9a94b4b4bf0354af22653cbf23e12e6ba161aa2ca0a72bcd52fc8f91716226c4c896a4610a64864a268d82fd3b2ca194b18ab22e0a7917315370f229c5d9330bf6f4ae92344cac97d29a4b46ba42719192aa4fca28b9)))))))))
(br 142
(br 134
(k 7 33 0x9f029d27514628c32ca1b45a47d3246b89913a0a78a75652726614eb39312ba36c9e89f0c52be17f10aa2a4e46d2f0aca8a20cb109398a4b85798547c5a44bcc527416e4688b2a230c0e6469ae20c3f83a95e25d750bd18a4f445992176b2a460bb23e648bd29689821c588bd10aa591b30a1f4539452269c9c62e411a7192316224c5c8a913a51c4d51b0fa594a293924e35ccb27e4846a95526e4646790b)
(br 102
(k 7 31 0x17e28a1625ca264541165c9aa1aaa9844d4506a674c693911f0464a28d55751f2fd850655c4a895905f9aabc8a2ad22d251537113654214550bf1d44c4b4aea26e8a97a1b54c53524e0ca2345c93532c1725f8cb42c16649854a166b89198a24644cbe9792ea5445887719e4e46186d3244088c9b638c9e921)
(br 158
(k 7 35 0x22a0971761549f0ce58ca38c916e44c9c8850852cc214c31152645198a22a3c8b113927422628cc517e2c4618c912224657c850f255851c8a93352c650bd5d43253511f28a52c648ab34a25cb68a2aca4d42d616e89a664e490852cc32fc2dc650853244557914b196a798a17e2bd2b4dc2f4a738c09f2de4391348cb19471634dc4889b14e266324ca8b113a3e9751b61c65f899a6a2c6958b91152722fccb2f625c61a5e354ab95527e4648d8cf)
(br 111
(br 113
(k 2 3 0x26e25d23)
(br 133
(k 7 34 0x2bc4c89d112314cb8672565e94708b2a441843ace24c9387d22a5f86f0da2044b852c2f5232fc25a6294525c2fc5f0da23cae93530c47c9b09736c1b65f97608f1aa8996225a1d44395d26a4aca98b132c6789899119627ea589b2ae25caf92d0da204ab0b127c22a2e4628972fc24c851361f44089f2b26b826cb91562746587d0ea5a48a8d7132468514c89812f25b4b293325a4e42c98a27c4d95d1ae18a958b10da4d4468ab0a9354c9)
(br 79
(k 1 0 0x0)
(br 154
(k 6 20 0x1312fd131372be5c8bb1922629d8871322044c46d95233c226989aa0934c4bd16f52c2353313135c33c468c932c55927)
(br 143
(k 8 25 0xaa9192742c4b9052ca787528a27491977464b31226a85c8458b14fcc28bb2ba54d3b091a7e898654d51623b8aa8d50ca4bc3a95313a44c8105ca324484290e17e6b821cb389d25623c4898651c10a618c64ec3a98a1620cb4fcb32769b82fcc52ea5144d87526e5748a86d1ae29c449322aa4683a8c510e1acb395d1624bc3c92b0559aa27ea29772ce1aa6192f1714cd1922a5a41134bd552324540ce9895611968d230c364459d3714e0a34645ad370d530c898c528a5784fcae9151162eea9aaa514194489aa0a230c419151122296d2e422c4fc245231166190e5f89591926e6b81729f9392d20a5194ec3145188f2325745997618624651cce93928a4649d8452e45194b26e44c5d91a5e84185e84546420ccb33c17a30c4689b1944b8cf22a2ec369791122acb695d256354c9)
(k 8 26 0x4d9aa2ae4bc4fd8329654c464d72462445898608f2c55f0958a3122224bf04789b2fcb31d42a418cd524c3146a88f14629c6b89b2042fc8712b4ec20428c6287916f0b346499a762fc25a628c618a439861d49b92e0a930c409450de1e4ae86d26e1d4449322a21451161f44d8cb31a5d4b2a7e354a932430c8d05f9190ea2053f053aaaa888c93a2a26296b17623c29c5d86196695939041a7ea28a8aa615229cd70979534fca58a5a46988a596f59c48c3592b1722a697919296514b3a6e2d64bd33145272544b3854aa623cc908cade5453b0851724697a052cb34fd190b92a4cf0c50af2fc428a712226643825c5998a2445da7613a4684e9aa564ae854a3233cdb))))))
(br 133
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 170
(k 1 0 0x0)
(br 101
(k 6 28 0x9f0972bc598bb10226e4c4b588f192544a18a322652ca392b1669989ba425142351b1222749698a29c548b127e49c5f8d7)
(k 8 31 0xa32bc3f89d1262643e87311623c6485b97651c10e558c90ce59c4e8af2564849f2362d215e2751b16d26427857a3e54446d4509f45427227c4ca6e918a797628cbf11b11f4e489a5e22615e1769994f11e274b58c2a2613952cbf47c2dd452422269592e0af057a6e9ca264849795117e6b84d44cd2f44ca995917648c34a9ba42454a194d5e4c525a7184dc5f899859d1b29e48d4b31452c315230ca6545b89b0f2296ba8911322c44e857a268f9630bd5742ac46cbf09191323657cae9335f43d1222f4538b10bd5d43a8511769c8634b689f314c90bf139315650b715e4bc5fa8e089a6630cc698a1e44c842962594ae8539926b9c62ca9a86ba5a4fc8aa6205ba3e56ca189330a09d38cbd8bb26a4bca988f1068d87191a57c2acad8de1c6648b692e11e5793f2422be236a597326e4852b1222a49698a5acae891a6626c5389f0af35d27))))))))))))
(br 112
(br 111
(br 109
(k 4 11 0x2cc2cccd1964b43e8ba9352744696525626a64885)
(br 100
(k 5 18 0x3c8670bd24c514bb4344f8ab0aa4149a8cf07611e668510fa2fc9c885)
(br 134
(k 8 24 0x27caa89109d13e252489961f44289e92a122a78990b31962aa4199e19a4f54709f1662448911317a2544f88513221c4888d28e3a8668cf196122ab96728eb984488d26a2544b93d1224b4d50a59664cc9f8a3ada574aa92d27a59cb28994ac4ac5595526c2cc9195b21624c559470be4c44bcd50d621c2a93d0da1663e88f19e32c4289b2ec25e5589f1224a4b3899a7e4dc5396125626c898a312e32cd706652f256684409814d42a89992b13f25aa789b654554892621a5354452ba29e3e8c892b4a426c4495523411448c8d26aa2896afa083114378ab08d5743c89d0fa224988bd214b9)
(br 92
(k 7 27 0x958aa27c3f89b29e2249994b34a5d4ae84ea8a03d0be5e90a234b283ca522464a49590213e9c84583d25e1744d89d09a5944389f93e59c468972b654d2d15d112ce82692d1b409e25a3c9aa44cb312b17a3289c9555e41e46a93f0ca56c354cf34a2ac3585e90e4ec275131021aab08a30bd5f45f88525a9a8354b310a33d6d)
(br 93
(k 2 3 0x214598d5)
(br 62
(k 4 11 0x6692b0cf0ea4e8a325a4a4438811322142548d)
(br 101
(k 5 14 0x27c488450d222413a51d312665149488125a5853517e42cb288d)
(br 102
(k 5 17 0xa283397e25c59859a7a17e4887505728c4c4af1064e4be96120a1444088d)
(br 76
(k 5 17 0x2cc2acbf10e51c488831ae4ac518971122044f85794e2343692d)
(k 8 46 0x25c488a70d70610674fca98751664ac65017cab10e988a2a46734408592c644c3a94b106034478151222745189f03c91225428d372cc2cc2ccb78894fd9508b2a6244408f65e4254be8d51062744f9811a15e5355541e55902a95621c4f8a336a1664eac21565e453b3a4cc28c9a95359c4c45384a8b31e44dc4796717e959331062624f855946584368520791ae1d40f25590a988b79460f2ce8b4ac220ca38148a3112a28911021b55d028d312fcb18770da20c20c9f0d50ca20cb3966226b08810f428c4ac9a9ae0ca4e8a214e2cc5f8892c2194350a713a2ac5197110e968a389f1ae2cd292f4194274d51343543395d112244999652b24a4b099e13f28a2aaab8bf10625e1264a9ae28c43843ace2565392909d4b4bd12b204224cf1595843695e04b92a598af26c14e10e5f8579ae51c4ac851365d436a6233cb393925a25d6d037966564148452ba13a539471352fc2892d25620c36a7a1232f48d))))))))))
(br 141
(br 107
(k 8 29 0x12a1352de5145bd332f4515230be1fc3684587310e23c4690a156618cb19e1565d8458cb26a3a9474345f86550d1955bcb90bd1f4255650b95e421a5ea32042a1a27cb687b25615c2e86125a244ab0ea1b44a8af414214b796d1761f49694616f2e427d212260c6978579962fc438c30bd2145b45650d25a4a451d4d34a0da3389593f5bcab0ab21a534bb0bb48c6343993520a5f4bb92910d1335bc90a9a29a215a525a1f469497ada48c5d94662842935246254b294515650c4c52d0fa2fc2f5190da33c828a326c22c254af08633c5f88698a4d4314bb0fa4c86285c8c553539)
(br 103
(k 8 29 0x4f88b84ea6a6a9211934341aa3992a12a4d85c95e13a2aca693d12ab784dd4b22e51ccb0d55f4116a58ea02acb34f49d24443461015626c3697295a1a2543b87d13e4284acb94e42543c8912fc2cc99086a6a5d851c17e52c24cab0fe9ea0a5bc4292a1664c8752c24c45d8af32428e22cbf19526a6f49c8d50f61f4a693d09313a4888709126c98822c5946f0e626ca7a8e15cbe89fa7245c15c652fe58c988751350e622c624692ca0e6988bb8f62c6238c4a2e6489aa6e0ce9592a07b4d41d50d16c21a338a25984382b9361e4af07512a4085f9322729084c976214cd)
(br 95
(br 139
(k 7 31 0x732cc2884a97f5143d8d52b21249596d2fa6944097a1d44288d1464e45d92d0324952561ac908511022ec6aa7a6696506489308257c3f8bb2cc7d07358419a4c4358bb31a32c2892110222491a7abc8324734144c49905d94b2c25653d13f4a44285da46354bf8cd0cd4b48284aa721056053510517a25422c995b44d4bf8f62f29598a1aa1f49688295e5c969)
(br 143
(k 7 18 0x22c5d8af22466898a562645345e9693226285da422421f415c18aa390e2cec99692624844f92a26a51c9597a17a2aea9a9a0c51fc668af30c2449912b0c519c5d86e19a264772cc1669e8cd41417a4392b20a15e3b84393e27a989191723547b)
(k 8 33 0x1672b661c5197a9e8bb10a4e4a59452ca4140c32624cc57aa655ca3a7a52c9682bca39134f49598a27aad96610e4f4339611721192cd53064aae9892b1534e48994502c8732cd474d44d44a59122611a05ea8ec08892ae5c411a4a9292c297939246355752b2144d68de87a2ec334811756343545517519417a4a8cb3222edb51575940be15495414314334899924153517117a594b09571862bc2f967196414254cd51412aa38d52ce95a7a1aa5c89a975272414b88ab819c51a6a5145799a4a88110a10a4485e84fa7a2ecd52522e45144153d234a692b4642f41924a96911a2645c87555d314fc2729f8852c220a0b327e4aa7a2e5671534c4b68998bd55c5b52b1874b456c3396951d4f0b5a7a2f43a96d26a19a8292d25653521)))
(br 77
(k 5 21 0x9e8484439691921951f2262e44a97a4144c90d146274668ab11e24c3d923)
(br 87
(k 8 22 0x2292d2da254bd0f65e42f8c91163343a89e8652e258c959832f2414b289913a17c16c950f65bd0d0c319a98861a320492f49c8c92ca2e466855132254b385e9161ec5586520a28d2f11a093234598124c311f20c890cd16c2ec9c8be1769686188712a2754d05f1942cc488f62ce3344595b2ac45d5f1615a456c5da460c91222ecc308b19a4e4ab2da1ec5a52b09f4cc518b30ca9798a12a2244c81191a2722544c919334314bb0ab1323286299213e2341685f246254258c30de464478ab132488af92f09f45c4890d274cb)
(k 8 24 0x6a90e1f4a39671261d4bd02ecc31961dc3fa7e20c20cb30b66288f0b312651cb788527232c3787711a1d4950618b33143e8bd0e62342894627e5c88685ea5acc86183917c1968685ea7a3143bada14b2cc658770c21cc42977112828414b35cc2ed2b16117a5f45cccb10a5bd690ab01b93a5988b26a27a534bb0ee2a64892b0771665e8a99060da3988293d12b1aa484245050ee5986aa6a08764c4296f2f44d4bb30c4149a97310a1866a88b13d2ec958be035a7e9e87913a1d44789510622cbc84a9962e42f5190b34ac4ad0510a44a3e0d52cc5e8564d52e45593910a9887b))))))
(br 153
(br 107
(k 8 32 0x12d27c4fc6299d2f24ac9a97a25a4d43a89b29a4acbb27226a428628fa26aae8a692a25a9192109192d2266289b056d931165cc4a93b04f17d2f13e2264989188712644d810765e8958968931cc4d485172b387d097a5a4fd6f05f25e9492101cc9532a4d4bd18a2354d09a97a484898c51443142ac5c90a1844886295e26c204431761f4a306295e27ca68952c21e42ec851221f44d8da1132f43aa620b92ec3993132c314204bb2645155d0b7aea0e6979672264a49a844aba1b43e9928685182fa262fcac96729e4bc62935242b681562344c891314518a70a22e4b787d0872142e44a8990fa408628bb2762145c8454d4a6a1a18a49832d2f1465743c857ada1125c8850fa564a693e0ea574be94d5e41f4bf0a7aca5649c94d10a1e4be95d17e4d52104aa1a9b84ca6226c9712f17a4e4988a32562fc1753546426ccf)
(br 103
(k 8 29 0x5c812e4e9370de21c2e8ab2e50d0d52549e84e88309d27cac8932cc4f44b8b20de25c5589f23e52c22c2cc5c93a9a91213e9084b9360b912a33a5612a1472cc27c7309f52c116599064e94e095a1a204ac9992d26a89b12a3e820a9f9163a843426c4f0864d44985c92e4e8610e612a9483a9064c4af14725e4844ba722fa4dcb787d0e60fa978d52442569e97e29a484b093112a1b40d25387d2621e44d87712a9593912227c850488af2544e93b2de15c9b84707a14429cab0af16440895a721f42d84acab2fc418464bf1cc4f52112e214cd10d0cd4ac5987d17e4c8137254734349c96f0c22445f84596616c4bc5bc8b19c21a14e24c7303a5342b92925426a6a1163684a8ea2bc4287d08527cc9026aae9132fa4dc1e9592625c8aba1a6a8af242264bb)
(br 95
(br 151
(k 7 29 0x15627a0c92acb488d0f22bcbf99a4a84586725a27c890fa5944289708c97a6a899064a7a8282ee9a97a51427cd55840ce5e8951aa328810ea12a354ce89712d3343e96f11a5948292351c9486483e8b327c9192909f25c4094710a3342ac1cc459134d4539232de27a9f8852f45798a0992cc6a88d3324a44295d232334bb08d1472f4b90cd20a4f53905da5a2f4ac95d2462244a939062ada8293f48414e5e8af081234db)
(k 8 22 0x17131457d2b14d3246a95b26215627cb30b310e214648af13555cbd0c52622ec95b764e46584399a192918a99b614751450c2f4a30c5144654279aa32d6f10e2bcab8558d52c24a48c9311725d8430f62cc2f44f4d54d451427c6a8605452ca6492b4f43e93512b5342ac850ab2425d9192523084088c9aa15c988b90ca4f4909471b64b80d44a8612ea4c4248450fa2ce9e8d52f442822cbd2e49585599227a4b8bb5742ac2049f14e28ca392b1224c8628db09f254514c9095464a38b910a50c5192141413d2ac9106a01c8f64a923324248571361343e8970ea27a4b46518a256408599761532ed213353f))
(k 8 34 0x10e5e97659c329290da8691f02ec2cd6d17a29c2ed972bc4b5590814fc4ca5e55cb1967059996025cab2ec408872765782bcb36a42bca713259d2f4f44ed4d22662821a27cc526224c4c89b2bc7504faa69b87d10d17a668a290a1662bc95272065a9a4fcad8891664e44d95947cbc9651722ca869372fa1e43285512a215210cd1722f55d04b4c52bc0a710e2cd2f2f219cc52964844d8bea7a25a5c8990f22148c85799a2eea19762544993b4d429c52c9f12620c9d05b5210ab2cd1f21a1345391327282862a560af534828850af2ac869312ba4b4628538af21a9a82bc9d32c4fc9736c32c4d93917212a668c528c2ec1665e89ea7e3343c8b920a2755309f2440c52ec9f4d44ec4892a199122bb93f2b648d672566a947))))
(br 144
(br 134
(k 8 27 0x334618538ab0a23348289f1164e88f10a6788d053a565f43988115e5c8cb0c33145e83148d11e24c5593713e32c539932fa334b993d29a1f44297617a48c3d8830ee174578428c2116328750da1121025588514e6285e8fa17a2bc950af1cc658cf1861734fc7f08592d2bc9b0a715e4c95d0c510653c9687d0c9a4654cbeaee23c4595b0da17a5584492e2643c8cf172534bb35c2865d97712b30d4b06699e2f42f45c9761f433c6692a5984c89511a1d4288830fa5344289d17a32c5d93d19a2cca3)
(br 103
(k 6 18 0x25c0eaaa8b913e1443c82e5051052cc6189e0f41a4851551fc2bd9103c92a1165c83d5743984189f0ea4b96d2745d899)
(br 98
(br 107
(k 6 22 0x97a7e2042ad3525253c9b92b5543f94d0fa28c9c83e92e6945352312d0f4535050ba1b425ca692d17e58c1eca309f42c8991726e4ad6d)
(br 177
(k 6 17 0x2ec4589c89e9965783a89f4fcad8b699a2aa5386195f5cc5b43d0510ce9a91716d26e644a193f27682852cbb19a5bc53c974b4415790ca2b295923)
(k 8 28 0xb788f8a2ada54cc99791262da9687f26a0a2a3ea793d17aaa8468ee4ec4287312922c45ca31175fc9f0ea29cab84594d0da0b325255c51a2e48c1128b8871862cc4c92e2ad3d1174dc144770af17c1322e4a99432962148f8823a84ca6a27e24c5189924610e4f447c9f25d5511f0ee5388b8770fa2cc538853344f5792ec061a9a4695e28c9b92316614f45d3f2f24d49788b87a9c89c96d0ee554538754141168f93f27a14e4692d20a28cbc84f9961d5731171944fc598b926e29a5d92325a9583d84f94e6645e8a308f8bb554ab13d55c2acaf0bb27a948ab8bd5fc4a47520a28a3282057145c4a4a28752ae134a68551666943986510a0f497897a0a4d466a7229a4fc97a562aa27c264bb10a25625a5989f2eaa98a312f4a42bcab5b44e43a9652da33456d0522e6644f4bb5e4bf)))
(k 7 22 0xbf4f4bd0bf0af08722d0528a15e9b8592961d420d3502f53f2fc9f5544f5630af25e2e56d09d1fc30c4f96d0ba1b43a92e0af274cb057a0a2fd1707d0ba1b4579ae0fa4c82348b92a66812b4fcbf26e2cc6195d19a5e91726a274b287f12e32c828994b42f4bb))))
(br 150
(br 107
(k 8 23 0xbb0c55bc26a22c24caf2f43da1a17a8993125617a5f9390c52565b42e9312ba4346196322621c3c8e618a36857a0a1fc2bc3b92e097434a30658c52343b93217a1761b44b91a0bb0892f43c89b184468590c632c2640d0c51b451da54342fd31155037aaa584c529a05c5185913625c48ade4644d59508d4e4ae95617a4ac4c8fa0578921ec538990da2ac3e8573144bcbd1121bc4d9351554e4ae86297e15e8c88f1631cc9f09195e126ae93539a25c4350518a0533143a95d1f41f47f09728c315390c52ecb9)
(br 139
(br 101
(k 7 21 0x1761ec4592326219c399130ba19425c5793a1322bc8d0fa13e51c146b88b9a1a122b0a961dc52ca72465b4418358869465ccb68b95bca78a985992e20c4984894648c2bca72ec27e978b35fc5c486a266286a89d07b25c5787d23c14e438c512615c3e8592621ec3148d1321663a88115e6689193f13a23c4f8b92329c89a8489aa5f812eada9651d05)
(br 97
(k 7 26 0x4e8a58bb1aa17cbf94f25e274bd0fe1143186d04ba6a05c4493e15e9587709d28c3e829cb693e1dc9ea0a4e44884b97e09d434990514bd0fe244a70fa18c4099a12e52c66828c9f434434a71021b44fcaf09a44cb68268f64e41b52309f2f42588325613e5d98a14b12e2e64f4cd0e64e4b692212c2bc830c555c3c8810c51f427432a324c425cab97227e20cd509c94b3149f04892e51c9c81d0fa20c3c9312644dd2b15b2f4b3)
(k 8 29 0x6a628bd07327c519a10bd23c4650d10613912e0f4868753148c9692ba1742ed9503a97646432aea1192fc578a7334434792cc314314bf1f41fc2eca73543145103307d22c6d0bd0f62c24f45f8531461ec3087d0ca6299510d1226aa4611a3542f4599769885d8cd0be4ac3287311e20c519190f64c56502d94e1b4434970d61663184fa5620c3d85d92605998a5d92212627c3d8912bc21c6291a1661665f8a752c2f44913d4644f55d0ae18a3285d8fe17e3988686d23c15e5da6213e519120bb10e4c42ec8d0f620c3c9aa4e43a86d0b30bb54c398552e61ec4193e1663e89313f2f45185d95e5c82244392312e12e458bf31425c810bf1fc3e87311e4c4668af0da4c8b089a98a8289d)))
(br 177
(k 1 0 0x0)
(br 101
(k 6 27 0x8b2650d13a5cca793d15627e2749f177694258a59b61222c8578e627e9c862a6a5748c84e99a2243142650d2ec2cc8697229682a5e1f4a38d5)
(k 8 28 0x1220ea4688915617a3288686f314335530c521c2f4a30bd1242f5670cd2645c90509a8489aa4a45598a6643c99127a2042e87d06a93e4684fada4649895d157057aba48c1853d16609e408790912562bd9306a4d43e84598a44c51cb914725223c4093516651a7e69428c7304ec9f0ea1949ea7e4acab94f0ae1cc21caf52cbd017c8b4fc5987f36c1464f53f0db4ac59a0a09f122628599764ac3f8db15e4c44793208d1029f8bb15e1664893513214e6299a5f828cc516f16f4bc5395e1cc5bd370c51b44dd392ba15e6689b0bf41428c7d0152ec2fc669322e46a98621a06a88a0b43a8991020b3204948fa22cbf11a12227d0d0612ac5188310d29c4fd130571869b8db3144d8579722322349b8d51064c4518ab176434cd25c36c14eca97a27c449191723149d)))))
(br 130
(k 8 21 0x27a166678918af13e246678314b915d254d197f2862cd2b0c328c3146792e55d3f0bf4d454cab97926a334a693b2de674baa8e05999e958c911a5f4668a32a6315370bf36c52ccb0b292b25e244428cd2a616625cc364c6d88d04ea7a2646d88f18ab78464c32ea4d4428cd1025944b88b28e18a578599b69f8538cf0c536ca7aae09a93abc88d0fa4fca383eade5c89f89faa65f826a575191325143e93ab4a2e15509a6787d27a54c8c8679923346d8a313223430cc5196b18628979194fc9195b12e4d4d7)
(k 8 32 0x9f85f833c9523e29c4b9565f5350bf2145da3245c2699d0ca2644696f26e11a11730cb994f464a694314748c5659d0f656c30c9a89d1768f90b25e1a7465530452654525617505fafa4bc438a328e134c587323e4acb6a6a2ecb19574648b89911a194b79375e42cc7d03ba2e2ec59aca13119411419c8d2a6274558679926f4b289897e27ea68be91765415664a564a8bb4f451481019d1f13712a8b92b13d2fcb311a1554f41949796f5e42ad2b2520da8f8949920cb45d374fc274aa97d11a685450ab8bf2969a9650fa674bc95327eb484fc514af2e659cb1a2e554ab92b48c2fa3348595547d4d3143345587510a234255171464bc4c93513e54caa8bf36c2aa9a9722da4acd7)))))))
(br 111
(br 133
(br 100
(k 7 26 0x8f2521e46a88d0fa0652bc618a29aa244949521529a85f9763344bcd70c527c6382522449695235c5e8db1761cc5798a1b49a9550f21962ec8d09135435c3a8fa15e66a1a17e35c32c5792e4d856d0d02f45fa8a32cb092b1461444f95e628d52764486b95633c8a8b1)
(br 95
(br 109
(k 4 7 0xd525c224992a62ecb38c7)
(br 152
(k 8 24 0x25ca396d32244c06610eb5a2659c0ccab12e51c4d8c709b264c2820cbd30c0544d96217a2ac67554244588a95fc17d44c63aaa48c5c831d8726651ca78c5296a28a29535a4559152be9c84d97615644c6393322a1550af44cb38c32f48a9330f23355d2ea2ec4b89b35c2729f8448b913aa987d0d72645d89713f2c42f5231553552d0ab18e6585548aaa64fc6189fa3e13a8984a9620cd5bd391532ec44d8b25231c44c999aa0c35554f061a8e91a5616d514a59391322443c8d538c52c17aaa8972e620cb38931864ac978ab18e51d7b29e38c44ccb0ba35d35)
(k 7 28 0x918a38bb98725e17a93a8a24d3f0c74b55506198a334b295928a5cca78a928e9c89faba59c0b928e1d4668991ec4e8670a25a44197a9a8a9ada26c3149702751311625cacaaa17a489aa18626c5c96212e3e8bb0578a925c518cd17a48cb393328e17a93a561726b85e8b914626c5d8d72241125e8d725648cab05147512b2c55532c8a8e3)))
(k 8 40 0x2e44349116231c4a8bb0ea27caa84e80baa625e92f254ad88726654c4d93512e5642a4c31966b93f1022564e95628c2f4448c719671898a9615203f35cbc85110223c7195637826d312642f4b90a317a35c830e31f430cd50e32c4434958a31624d4bb0b912a1f49f92b1c66a49d9591aa28c5d96116232c4e91a96895897126264448bd2d24c4338950ea28c5d84a89732d130d71aa27ca58590ea54c6398a0954c4db19e454a784586799613a2563546197217248a1a0fa354bb0cf31c2526195318e1d44398a2644ac9f16218a44c2d89f2ee49c9586718e5e82acbd13a1f46a89916231c4b92910a4c48a8f215621c4f94f0ee22463aba1962744c8a319a1aa898b122a1d48d0a388718a2ec3b94f2266586298654c6392b1622646a8bd0f24a8514c318e254658b138d23)))
(br 137
(br 109
(k 7 17 0x192548913144b4b30b3464324cb12d192578628cb25a21c6198e1e44485992a3545d86a89e935324969532b22444c9772b630c8d1311663149d04c87b2bc27e4649522e55c479330f66a95308711e54823c9731424c619531aa4e85789a93a2883a8ab87b3544c8aa986262969650d5174428732ccbf)
(br 100
(k 8 28 0x3e95b16229c4d86288b0c52a45892f19626c5fa7e2324fc4289719628c8918611e4649ba56186b488b88b97a29c658539524fd2308b1452a44485e8e618a958cd11723c468c32c226c2f4ad89b1122a5191371dc65048c9f86909222ca9314228a78ea2465d8410f21542a49c96929e1e42a8a78ea264af14558423454a5a1221b5550cb0f224c7705499623c4c86d1f42bccd14f073194bb92b2722b6aa96122e2343b88f2f41ae4fd2f2a61dc3196b2ee48c5191227e4da1a0c32a430c58a562244fd171366a828c8d1763345e8a74d4123464bf1522c4479690d729ca989b186638cf)
(br 103
(k 7 25 0x2f5050ba1a44997f10e2645393727209d30c4147b15e21c1eca707b28c4c86b16b4dc3488c90520427e46555354832761224d8970b92a409545c970f265813a418992cc4a89b31c1371068c9662f4639311d413214e9f9662045489b0ea254658a5a6e59c8bac61552ccb28831aa30d350d517232c9787b4342e4bb)
(br 106
(k 7 22 0x15511217a1d4b486193a334988618c50af2e46693748c2a4628730fa0fc2b9762464988720c9a88c8c531c4a8b11231234ac4585118e4d44189d0bb24c43849d2b30c2c45d88726a1ed171122e4bf019d194ac9b88115231c31c932764d818c831265384d8b924627424ca723415e2ecbf0da29c4d9220bf51445d1914e18a4892d4140c6598bb0ea47c8b9271222be9893308d4dc978792e221c9a88f12a26d0d)
(br 97
(br 93
(k 2 2 0x6b88d)
(br 107
(k 5 14 0x4088525c17a5497e2442fc9512d23e1f4959321462b87918e09931d0511e25e8688d)
(br 134
(k 6 17 0x1060c720c8b8aa9222e464ca948c25c6287d2644fccb05928c20c8f0c54e49a820c478930be164a2891274518af23431c5509125428c9b)
(k 8 23 0x59d532ae25cae84511a21c0fa0f66293a11eae89e8da2344b9221669a8a316213f2f49a8bf1161dc5189aa2e2c4b90c52044d820420cb927617c8289d554a90b303c9665e8c52542348c9962ca0ca5e88109d08354c1146724e2465c98a18a6689f8bf1f42a4591231540ca5eaba1222049512d32c2cd670bd0c52cc47841a4e4cc65a0a23423c9fa3203693a3353d09913d2744085b28a2fcc512d5b44149511a13a246a2a325a51700d4b92fd354e41062343b88111e5c87926a2144985b19a232548871622644a8b6a0a4ec2cc9b1466384e81448331425c8508b1e4274bd1462444c85991e123554114c516228d2d01729193a2bc831544649b0551026585c91a0c618e598c51324b49526a1721142549a9551e4b788ba5e31423d3119a26a2545f099232314b0a9e1725853f08b19c335272fd2b))))
(k 8 29 0x1d44884b2fc5380b0a8a4495e2649b97709652c4297e2449d8c70c72745485f94e1ae254538f249898a560ee0f613a4892b22e4644394616c448a70f29190d0488791ecb908b0b90b91ec4387318a18d2318e1b46b84994e46454c5720c43430249d533362ee8c84194e4dd2312715c0de56d9b2ee1e49a8bf45c1391ed9b26a4dc1bd532ce8f82452322e3a845c7b26a29d2b07b22e4645c9ae1064645f8c61ae4648b92b4ec2fc2769c83dac65c44292b4653313118a54c9f9232764ccad89d0bf65c9584ea322045c90d4bcb304a95e2444bccd0da2244e89910e2e48d0578871ae2a48325e25453859a325d88b82042e5191329185f13656c4287526a468bd0cd2cc988658b31e41d45988b92b2fa5749a859aa65bd390b319c4d81cd1726a4c4bb07d23c1cc870398439764a9170ea3d85985f31c4d45e9725f86d2c420a2fcaa89597231c4c96624c97))))))
(br 139
(br 109
(k 5 19 0x4645596527a4d4174911961ec8a8b29352c66788913231c5d88318a324468bf)
(br 134
(k 8 29 0x32c266b18cd196ad85e9ae048a963d89913e6144b52b1aa93865aee256af8a5ad209f0ea2454b2724fca28cb25a1f4378b915e25e6b8990544cd13e5592d3549e89e96320c20ca31765986a94522430ca286194b28e9992e12a4d4a293f119354368cb4dc224a59921961964b98a18aac8658cd0459961461669ea3e18a6689530cbc832cc90f220cab98317a1d446afe1865d89f0c35cc27a5fcc313e1e4b997219a32d2702897d47c598cd1221e42e48d56423428d454dc4a52b12719a4f4d548c2e228d450cb2543c8b3a4e4e4b192f19a324cf)
(br 140
(k 8 24 0xd51629186d47c329852ca59c47c8f12319a28c428974ac6b86a912066a5628c4b8b124e2763389d28a03caee48c589aa0f23e89d27a4f8a2a720ca4885e9ae5c8bb2cc3a97512a2464e42a25846657f296354ba9af1669196b162a28598b12ec1aa6692d2b62e491a5608530cd72fc49c48d4528e27cb194b2768280fa9199d0ee31cbc96717a5b46b97e52c6a88f27627c36897256648334c30750cd11f515392da2ccb10a924430d712ea20c2549f1764acb28891452724acb294711e2a48f873274514b9075324334d732c32c938599860cb28ae696711e1f49d0b33545d8bd19a324cf)
(k 7 26 0x5c85c9350d7454454c529617a5986a92a9597727e33cb49050c916291851451432c8d2f656c4ca8e272518cf1aa1d5231665f4b68515472da234ad8b32fa6454b0c30c53222343387548cb6ae2083514618619725d8618bd1152546795b30a334b697d0b952cab061a7a8284390519a3556313b13b0a922cb18bb2da4543a8578fa2524c8853144688919a2f4588c715664852ccd20a58c64af218a2fcb695b192958629ae5a51f))))
(br 109
(k 1 0 0x0)
(br 147
(k 8 27 0x14511913f2fd2b11960c4653315d5dc71898a4617e5d8a293527e338718b90c332d470af14b4c48713915e498ada5e296678559ae28a4e55f0bf1aa5dc8a8cf32428e54ca597a31cbb88d1724346a8cf2b238c6596522a4d4649291e44c4aa96522a4a49a89319e2965649a97726654ccb1924bcafac60834352d098a5632cc513341452c828bb19246467899a1a3149695f2564fc9aa6e0489568f8c720a156a98d70d73244a46498a12a9a82ce54d5518a8f9194dc4652b25a9d89f)
(br 102
(k 7 31 0x671192e46a8694d518625c599352fc0bd2cc6314e2e410d354b91392fc618692ac2fc5d0a22044694f22a4d52b02e5532ad370bd0b32fc988ea0472fc2b93522a2442f9630ee4cc5389728c05597a5fa4643861932256588354b326a5f49c8a32d24dc4088d18621c4c9362569d84b8911062fc9b9350ea658e309ba6638cd713b3144646ba0a8f8868b333c30cc9)
(br 143
(br 113
(k 5 13 0x4283c9aa2545445d95e1313544aafa4e48a9351314dc2ac9b10d234b48d7)
(br 145
(k 8 33 0x21c2ac2ba5c4bd27e1a4628770ae4e455d2b0f621c5495e2344b8439320f6a797e4f43e859a0a2566482bcbf2ec3246a86f1668689896233c4344a8970da2045995915633c9890532c5acc893927a5fcad95d05e9224a8a3ac6322648a395616622c518bd11a554558950d68684197615153c54497316604948ab0be4e49ea561552fc4ad5d27258cc38cf15618aa38bb10e9884a84a90e19228862a5221a6790532cc30c3097094a8e959962f49ba760a32fc2b88699625c5988310215e6a85e91a414204b119e2aca70979192b21148697a53cbb87d07d17a13a2a8850974acc30c32ec2a25584b9662ec408a912b0792251935417a4892b12e20c428bb1665189ea760bf5546a9620ca21a2a9960bd22c95a2a1462a22e98a5c8234c317619c5988919e2ac659051921d46a89918a254c7)
(k 8 26 0x2ac589961e44184cd7528a4ecca93a133464588ab2e48a8851324142ccc511a186244d5053c9d986454c532413b32ccf1723544394e23230c9b9761862ac5c828a5ca668c95d2f42cc2665997a434464bb35c032d672ee99897244b48d730cc693913d4bcaa88b17651cbf0bb20a1ae6598e06b92a9d9314d452c4341964d44baaa2649c8aea5215c6b8c92fc22d3d1851924fd510bf2342f89fac631cc30bf2ec30e9889d0c92bc4b86b8a31663549e9125446593327e62cb190d05392f4c54b2ac3153b053cd54c4a893f26660cb193b0ca5a49c8a32ba28e1472e4c327614f3552f2c65bd550ab1d44cc354c32542c412cbd0b253c5489d11a1f44a89115e28ca70d52ec31d8512f43451c434c332c25e5e9ae27e58cc94652b)))
(k 6 14 0x8315625c51d3d1313222acb088d1125f8988c31f451ccb0578bd514a704ba7a2353b18e07d2bd37027c8d18686841a621963e98d2724ec87))))))))
(br 130
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 170
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 113
(br 134
(br 100
(br 147
(k 8 27 0x28a2720dea28c31465392a534988b708714e4cc6d91312a6a889a6a12a4d8438cf91757c3f82b11e5e46188329636c3694d08216298859a6a8d91f08991b114c7019c4d92a276518b112d4bc4b45d2daa29352ca30c1e55d12d4e4a68a691358c06729c6192a594208791b41153135c2546186310e0de8d95f1122c42c523136234514c72ba52c5b86aa62328618aa0de26645c9712d31cc695d2361547508b952162598c32361e48f95d29a52c6d9310aa2dc18c8d1f428c31c42cd714615445c8d92a26c1bd4b0a31362a45d8c729689a8a58cbd1310c244c3e96126a2683384d11a46cc5)
(k 8 23 0x28e45cb492b0a288b11a48d1729e55c0aa1949193945cc712e1fc4bc9b35c1ae998c72ba2a44b9390aa5b91f1954d4b2850c4d9574f4b68db0f2254b193510e47cd508fa664b46b93518e6189993128a2345b8670e64ec9e92f2462ecc511f28ea58ae86ba6230d0b09509ea2e9985b55735c1524f4468554cc4bcbd29e17a5b89998a22eb18bb51429cc714552c22eafa6248d1302dd134bc8b94d0ea23c588b313e0a722652cc72625e4a69351aa1bc3e8b126c4d51f2ca25445cc31173151b))
(br 145
(br 143
(k 3 4 0x1712fe35c53d95)
(br 147
(k 8 29 0xbd1591716b48b899234264650ea18a208628d22a4bc8428589130b145d4514e18a4c8a91862d25eb9a0b128e5e4bf8bb2f5b909918a2a8a288d14b264911592dee286d05396f44c578db2964bc36d332f2d288b969634c88a79515f418c8586f2d2214664c72ce52c44883079244498db2b22ac329510eaae80af1e4832f4da8b11b66445495d16630cbe8fa14e2bc5e93a1761ae2ec790ea3143e97d322575950538a932a2cc5b875156564c893a35cbe83e9a55456502de5398912e469cd1170bb53cab08d56c29d430bd244b98b30d730d45145194c897d2542a25d9473542a25a4a729e29ec28a792259cb882bcbb254b286393a5e42c55d1591aa2744a89730d2d)
(k 7 20 0xae9ae0a28d74bca8a6650cbd9312ec11a53c3552f32a9993b14e3987f0cb22c2be99ade1161ae5da2e13325ca398613a0a7234428bd2d2a29952b21545786b8ea594628c331c2c4a3879216314438bb2b213eab8b70d75fc3f97b0d72bc6d9061060794b52f21625cbd94327a5446196b52c0af1aa1943a9852de13462a9e5444284da764699530e5ac8b8269868d913)))
(k 8 27 0x1aa8b830d172544cc25d3b2162dcb995726229c10a618a597629c45c518db0a22144c8c52d24cd2b2729385d8a328a4bc458af2ae29c9893e5582ec999512ce1b4ae8972ac4d8b72ca4d4b789f0fe55c578a30fa1763a9ae0af08f49c539561f4429471ae4191b05882295e12a6b86bb0a2b20c8690bd4c45c5750ca1ae3a85e93615ea58970752444bccb2164d4aea5a2744c8c523e468a993b44c17a96893a665149895d22e23e6596b0d519508a1f48d97a4890b037a4e8985e9ae2645985798aaf81ae588cb14e22c9988913e2444ea8a26c5790b32a4d42a96515230cc7)))
(br 107
(k 8 28 0xbf45cc19570bf48d452760bf315391b55645189ca5e22eae829cbd534368852ca2ea49c99a264d44cd6924245422e18a5589724e26291a8a6443692129a262859790c54d43c8b3a5a9b826e59d452ae5c4c190b14d4e499a62544429152424bcb293512a216ce95d2f264442d6d53c314565331155344b8bb2d24d4ab9212a249c9195d0f24b54309724e2c4518bb2264ccac9512464842c52d0f295832445cbf454909330fa48c3c9512f25751f0246a29311462fcc52345b5693220a46490b169262246af93749c8995d0f248561)
(br 98
(br 97
(k 7 22 0x5f9370af2da1062fc9d8ab11e50d270654c4b096351448c5112b4f449d331232ec0652ae58c832569e8d513d2ec93a3e1455a54d13926e1f4a19312da51ccc9131766343390b2d25948d92764423e4aca924e23cb492326a1345d9330da27a428ab32451d2104584d0d61fc55a8a4d4319332424f45783249194727613a289214f4ba93517e27a4591b2d28f82fd4511e4ac90a164f8be86653724e4b91b1272fc4dd73123194b692111e53517)
(k 8 23 0x9b94b08a93926a5bcb193d242272a58bb53c9989f16e16b12b116a793552c4cd3728a5583798e29e9395e17647c9a9332642d62ec9782dd37514c19572360a7a7a97899a7631c5f89ea42635150ea4e446c515395a42352b0bf13aa38a2aca49caf48c2f4650bf0b725cc90c92868b828cc70c72bcb493512e2acaf93313d18e48c28a9b9232b223c5f8d526a9096e2ec2d69b8a5a9e48d1f0bd27a0fab599215e4ccaf88d18e9785149ca9e28aa88c92ca5e44d49993a564c893149c0ce2ac9712a22c498992ca1543489b9461fc5492711e176234bf2da16e6385b9aa2751708b15e1923e93346d13))
(br 147
(k 7 30 0xc5a5a4e97e2bc2696317651c4b9851526a9231450aa12d35491152134b0965324117324ae8c31462bc4186aa464e44ba8a2747d09d644325350438db22e2fc36b5a174d28a30d52749a99104a6146384523429cb8a9a2e23c891a6614e30cb10d50f22a49989113a3284d4c921531132454bc895)
(k 8 29 0x37252cb3ae2564a78bb12d2362ec1cc548d519252cb7830d2d08b51c5ba165e8990af2c43549b07d2754512d57422e2da6a8791b62c4618af4b4a590b5d4958c1a5e22e22e6aa46236b2899a2612e48c850c94d53109d4e48f92112a05e95e30c23e6a956514354b72c617a22e22cc94c49584ba261aa4e9434cc5f94707323e4845f864a2e2a4b686534a1454848b92a19251a6e13647c2ed1315e9c83242557113a13e9d98d1335fc3551326e2fc9596347cb69a50514e4a394552c4e44291331c0ae91a1225e86d13a1f42aa62694c495930a54451a2e31c9b8659172552d11717e2541868ba5ab29354f412f26ea792b39a6949094d2c217aa29970955b45496926a5792d1922246390b22e46d15)))))
(k 1 0 0x0))))))))))))))))
(br 113
(br 105
(br 98
(br 139
(br 107
(k 8 32 0xbd0aa5d53d0d25b4204a90da1d43e88911a584b289928e50ca0817d390bd27c8687d11a1374e513514564b592b11a18c268ab5342ac5496d54428d271390be234938991bc1529e9062be434bb09f1fc6088985e8be4dc4f9650fe5b42d69e937082544b29311022244f9852de6f4c68c94e4a514d4941165189f2fc504505911374f491961182224a69731929084bc5053758c908518ab4cc939230a34ec24a5298e10a368429612a4156428de1562a4648ce1161ec909231fc2152b0a52ec4dc419822fd15)
(k 8 29 0x5949719212b17620c972c650c9b98d20e12e9cabe2f425d25294338a297e28a2a89ba5e17ebe87721a1414e44f44c53957c5d8515394bc2ad2713d4ec20c938bb43425d25086a4e5f90e03d95228d131563252105f85f21c6594126e1b43e96f11a3249594746c3246389e88d21a4b8bf1fc4c54d04692e1b43e8bd24e484978bf45429a438c71a42f41f53d0da17a2724cd2f17f4f4c5943256a086489e11646c9593126632c1f4a32ce564368611764688a8971164c44193d1762a43f87524628a3d8368822723088121c4e56516d4949f))
(br 131
(k 7 23 0xa98a9a4e434b69312ce5c49b9432a224aa28a8a7a97844c9297aa394d2aa474192928971522bcbf9670be4dcbb92313235c930fe0b0a5e938b1aaa5649e9772864dc4692308f44c4f4d50fe5342825e96d2ca4f44ea8a17644d6b06584cad697a3a90828e5e89d11a1bc919312bc0bd485454bc4956f2d62426a90d1164dd0b133246614d497127a51c515312165344f50d23a9c88e8a528a50c8995517648c9e88b28e5ad5f)
(br 107
(k 8 28 0x2669ea5e899672c25544bc57a6e2469089b899a72504ab0a511e1ec8e93917c51c9990627a554a09394d45e4b5ada25e17e91a6217a4752714150c0af96b2ac9d95b4cd13434a685a45129a50c3d9412aa4dc93a4a2422ac5295f15e272919331554bca18485134944f4988af2d25443d8452b254ca2a1a272b6891a4e4d4a6aae12308b27a5593111349ca388329a50c2bc6f4cc9b91a14611223a2249890d4cc939411334949b9432425589b0fe6489c8bf15e5045052724c48c9994d23a51c92837a4e484498bf4ac63c2f4a2a2624e5f94d0bf22c4e50d0bf64448d750a959cac88712513290a1613348c208ab077136428bf0f623c9585e87d22c418929571365dc2c9612ce5cc408892f24d4a191d27a4cc9ba4228c9f14504297d42c999374bcba9212b226ea188d23a534b688312f304b3890a4e28d15)
(br 99
(k 8 23 0x17a4349e9612be474989430be54c3d897865a829189eada17a418978a3a4e5548aa4a25e2468987329a57d6b07513e4e444ca542c564b19272822369d88aa4a514898854dc2a423d330fe17a4d9790d22cca98134874bcb592519623a2cc54a460d227ca30cb1bc3a8898e609648c3a94a25e3d852a164c88e826d1d2945f95724e43492833a1627c5792614607b4743a86b11e42cb0925286554a510b24c195310ce27c27c978a326c5f848ca52cc4cc91aae20c8b)
(k 8 30 0x13528a4bca1899042caf51cb49632de21419c9917657c0cca52fa3244d91d4948693d02ad2b06f1414ad251925449189949c3d97b27618d130a1a4e9c8579135ac25650d2745456c938a999620c3b92b4cc50498899246242899392864349e893a66ab82aa5149da5e9c92129a50c8693d2621348a8c910642c8d897a66b388991b1322746491d1364847f0454d521c4c91d1231324752719215e3549e85f0ce1fc429350ee4745492626c5585293527a4544196126249c4c94d13542c4d91d1844bc5f91d49499a6e023657a8a10b2bd552b25cc919712964ad372b658c9a895a624f4a190d23a9784d106246485252664f844c5788528623c3d8a323a938a515626c3796b26627c97089a6e2648b)))))
(br 138
(br 141
(k 1 0 0x0)
(br 158
(k 7 26 0x22c45d2b1364f97a234b18fa20c1ae4fa762a4658a315625c538af1022645d88f2da32435c11646840879256918c48c222e5486bada22e2c8990999ae8e88329658c5bc4f94b2aa4749595f4ec7d1173245d85b92e1171f4cb1711925d49b9552da5841f5452c64744d0a91ae5782cc8518206c9b11e528578d730e52c408c12fc48cc7)
(k 8 28 0x13b35c1f4a913248c6382d15628ca58565bd117224c49691465297a1945e4dc99100ca6494a2ecafa2e4845fa8624ea58939aa216aa8992c24cd5d117246c684dc45c5594b4eca51763045f897a86b681d4504d74bc5f92324e29c519632a620c5d8c91aa4ac504aca2e4cca1a5a1aea689589d97a17ab18c70bd35c2f4ab0b727c4ecd51275644ec991765781329b95e35c938c90ca35425e5e99d2de2acbd93b2b654caf87712e32c5386baba25e6384499214aa586b97e918ae97613eb181f4a524e5858d0d72aab694d0a5282694be94d24e17a6a899141325175140bd15256cd74bc9b)))
(br 144
(k 8 28 0x4e4bf45ca590b13e2a45780faa38c91762fc4fa4a2ccb3841cb994151cb38d5272a297a46ca192b10748c8e81133547d07d2cd3d2a62acac892a7627c8d9172ce50d3712535c55c514ae8a29126349e959136a389f2ee2ac9c889a4650c48d2b2ce17a4943a9592da54d371255345ad1d2361655512326e3544b93327629c2c917234224155224c89792b65fcbe86d1622646b95e304b99590ca858c90448652f45d1554ac5d9170b22564ea5e089889152a38c920e5e8590354c923c958b32f220c5f93a166b184195e2eca189da2e35c9ba4e4d411215e8389f14e2dc35cbf10b31cc9943266274958971769288d26e45c8d84d0b24752d)
(br 134
(br 106
(k 7 22 0x15214e57c858cb2aa4389c91e10e5e8478892fc3a89312e0fa578608af26c4f88311729683817cad9552f415d4e4b4a5e57d1313658ca589ca1625a8391b2a212d24a4ec4689715ed49712a226c4cdc11124c52712556427c5b89b1462f49e8cb15e44ca924414e4884d11a4b43a8791124d4aa94b0fa2cc5589c90b13345ca193d12741c224791272342447d2aa24e9696e24e41c970fe2aa8d849c8726c29d3b0b727cc9)
(br 94
(k 8 27 0x44c20c5ac6752f296898b5b0a1ae9595312f4ec4fa660419ae2ac8508349c605a515f1fc4e52f1666545f96d25a10625a106999ae50c9386ba7644d4545c12f2d6b09435149e8bf23a5644592d32226ca8a46091a5e49ca6891a8a998ab93e26696ab61bd30226c838c8a62534a591d25e2bd332da65496af20bb1061cc3e98f2de5fd4b06ba4ea28ab10725e2aca98bb4b441ca9aae1fc4f8bf0b7a5a8b85bcc19332b657c3794b11e26d2d4ec2244d88315627cab95f11e4ecaf12747445d2b0938d757c6396b17e5e4c897d2464ac9d95944c45d4315322e4ed4d4943249583ea8a29624e4eca59911255d56d2b659c959714b45151312d127515310aba5e9c95142c52c24a209572e2a28830af164bc9672a24ac9e94309f4e555044d4525a4c4ac94b2aa9788317e49d1b)
(br 66
(k 6 21 0x16e04d2dc5194e22c478ab0b12ec35cc1087274b089311b05593a938b20c115227485abe1fc830821623e82c9354e4694891360fa5985b8bb1662c49f)
(br 62
(k 7 31 0x1254c4b38af2164ac5f95925e24a2468e92d2e220cb192b16545c57d4d12542d270b72ca5f4bb8c12ba5c51327a5441ed3b13146c4f8d730a1121928992d10e14c498410ba19c2dc831621d4458d704e992478972c64744d84693e25a51844d1732c1d4af05891a5f8939172cc1544698216232d070bf05b91a654168bf0d21d4b1ac2474598c10820a56951441c4b54555445d39)
(k 8 28 0x12e18e9384f09a5887b13328a5b8589761a432c350fe26a4785397e1cc4ccaf04d0caae8ab13e16e2a8515270fe2bc8588f11224c4f92f1563a86b89f17e29c579521134d4611172e223c4491d1928388b8549ae4584cd310cda626a4d89592c43097924428c9a98211d1ae5144b98729ca894b18242cae907554262838164c8a3a50c9d8890a692f4948e8552864ecc92e24ac55935145256544324ab2ba89a4e25e41c8e93d2961742a89b055a4e6093b15e9189f0b88c92b2af84b1066c4d192b246544a193b18e19248c9d8832b24aca18816545492d13e8d85a5454e44e483ad61132dc8396329a4ec26cb11734e452d35139136558afa5620c4749f14546d3312f22624c5592d22c44cb18c91062be9c889a561562a892a760b74e41bcc92c624a958b4a261465588da5e24a3da4e24a4fa2e15e2fc478c91d49d)))))
(br 152
(br 95
(k 7 25 0x9e9aa25a8b92228a89889a4e0d45143d34a5d4c89250ca24a5893a1aa494af13d5043c8a291a2364c9551521174e420d4731a53431c9b95d0fe46c8b89baaa9688d85527c3557112d4ac494a992322e4ac588a913e2652f057927354468b115246d131554749e97a1126b935)
(br 175
(br 106
(k 7 27 0xb6156539472761ec4592b10a5d45488d12215e5e84f93620c2a4cb1392465d892ab252c45d3d0d61272249595517a52c9e8830fe89845c8925c49c8f12542c2f44b4b3176838ba8a287d28c46d2f25625eaa88b9271044b46532249483842ab214741d4b06b48c9a852a7a2bc5143e8998da4d4529a5145274ba92b33224eae93d44cb7)
(k 8 33 0x11628a3e917055a1629615e8597a1532944c8cb45c5d95b2864ec918515753066e46496134a1e4c096532252cada8e9285289b0fa429710a34ac8e89293728a59c478a3256998a38c92fa504d888bb0228edb9a52b255c4e9753325ecb39710fe56c91893a964ac9d93744c08f146575753721ccb29a52fa1e4c89270da17a898ca264c188523a59cd708ea6e8d85ed252ba24a5e9950ca8ca6b987132504c892b2ce44c42aaa14541c41d2716342cd29852ce214c892b2aa22e8d9651ae5d499a9a23a45cb2a7216b2aa9693322e468ae855a2e27cb199534a65c8595b2ce5c49599911a5d4aa9394bc4b44bd172669e935))
(br 106
(k 7 19 0xa733e2c656c9c94b24624e4792b0af0bd46d550cb24a22d0b0a75d44f893a8e5e52f1174cc166578c941c2dd3d1254b405e882d098b2ea27c5796e24e6489393614e2e88d9462462bd1315d32c9e84cd2d07d28c9792514544c5d93d2368b85d8448c90ce2ec8b87f21c5152f27a44c554af41d6f)
(k 8 24 0x15e55442c5594310b49c91826d7b2baaa8bb276928a284f84495e49c2650b4944b4b306523d4711335c8e828e4dc4f9235bc44a4a49c469550fe42896a2e2662148b8aa2aa8d8a986318e6d4bc96b2825c4b392b11645cca93713e5d4aa8d74bc9c82bd272aa27c27c42c5b9232bc6b92b23649c2c51707d0af0d256c6b87f15645c4fa4a37a5a07d49cb78f208bade96a7216eb384f9171060fa2c8c71ae4ac5bd2711a17a8d94616f4951308e8bd2bc4f94322e49ca09a511a99819224e4b54714626455ade4ed251060d65791d07d4e49591b089a4a6b91e15322e9294328a5049b97534a234aa91b4bca504f92f31a13e968c93321948ba4a5c44192b23a4e44dc8e84b4c92ea5749384494626e4f86493644c4b51716d29c8ea4a1929788ba722c56f11746c9d0aaa0e45c969654f419535))))
(br 141
(k 1 0 0x0)
(br 82
(br 44
(br 170
(k 6 20 0x4bc14542d4b32668c515951454dc4bd792725bc21664cae96f2ae5e4c8a4a62c51ad625c4f8a71072dcb192b23a96941)
(k 8 32 0x9d9451222ec645472ca1075754b25650d891650d74ec51d2f22e4dc9e89e91726e52d0728648c4bc4494b0fa4dc93848a7aa282bc550555146ba8227625c9387d5a52d0a58ca324959412d28988587d17345c3589b1562ec24c5b93a322a093729613a8384ac7d2bc1e5ad0c28652a635c579695149789d33a5e9430744bd1d0b32d29aa4a059a5e28c41c8f24620c9ea4a4ac8989f2762bcd511a22ea888382dc83b122ac10e44d6f1564ed9116f48c2f84795f4b45749695e32211e968aa20ec08a2ad292824e52cc08ca19148c7d28a1451f56915628a96a4a4ecca896889154b89a511a544a0a5e29612817a22545113574a98a2a460f2c09651f41e8010aa694ce95111a5056113d28e55c8990715e1d8574c925a4ec578833544f45b93e20eb388e9134dc51d352864ac2f5174cc35539))
(br 38
(k 8 26 0x12d12728e56c9b86b04da4e304d72569788bb525d458c588b1a8e45c358ca18eb094319148c49c24e639632861f44fa5ea58504d74f435ca58bb2aa51d0709d18d296664abada31cad96f0ca296aea269282749e92b4944787f10627caa9aa0c48c74bc9b86bada49c4bd072ce6152d22e664c09710415a4899612ba2354526a474a8828e35c9392b26e1ae838ca2cc3e889a7a17641d2d10722664883ac250d2526a27a6a86588927c2f5174cc10539)
(br 32
(k 7 20 0xb48fa1b41f47933a5641f4d71365141945d16d1922ec0e8551aea0844a6e50c304478a71062f44f8bd99922e57464a0e0c124e328309626b89389b2464ac648d714e2c44f92e11231caf1432ec224554b45151d49465407a0fa3cb221ae9692b18949c575691270ccb1289992928c4ac250c41cd507d2c2324b388f1665a4bc8d52865d41d22e504d2a661aaa88aaa7212749535)
(br 156
(k 2 2 0xc8899)
(br 153
(k 8 32 0x494d708931c9d98b0c95e42be276b4a4a25c5d8d52964dd132ce55c3252711324e564a2a0e10715f35c5d86493d4bc51c97a4e2468ea4a4dc1295909188f17a3293d20e24a6489f1760caba98119d5a49d95b2ce24a9b83eac2c88929aa0e831cb494b26e5846a90719289897a4620e9389f15e514a9048d1d17ac88aa69448c8d1474aca184fa2e2baa888994b50405baf258c9da4a2ecb98352ce50c9b92b35ca2a5a054aea5a44e98128a18e35d2d33a225251aa59c6053714541c495612864ac469a522ed489e8890f2234a08af2ce58535)
(br 106
(k 5 15 0x45c1f459a4e11247889a564f52535220c9d89713e554bc8af)
(br 142
(k 3 4 0x24a514aa9a9)
(br 168
(k 1 1 0x117)
(br 154
(k 2 2 0xae889)
(br 94
(k 7 26 0x8708b8fa554959272864dc6389b4b44288f16f28649d0711759c514afa16276514a30895840c70a44da5a585690a1a5a488448f20fa2f626c599672aa1744f8bb0e650c9590b4b4c88852c2b1851d2f106564a9837a2e48c358a312259c939432825155d12d26e4acaa89f08942c91893a76ab82254144c28c9904487912220e648bb12720c112838ab27a2ec9d96692839a6e28abd9912864ac49d2312327d4b)
(k 8 27 0x57c4d8588fa3789d93e1664486b8f21ac64555085ab2a08608fe23c32caf28616e1668ba4612d2254514511ec182ccd716e1ac4f89d2822bc2254506a23d750af2b2b0857d2701fcd757d170892bca19462b20ca5892710a2642dd834dc15949c959832aa514648ae8af35c2c49f0d75d50b14e0fe13e2fa2e2769eaae21649c33e63a762641986d2822ac5b8bb2b65549e95328e50c15d3706ba5a578b799625a5389b0892b29192b4bc2cc2443a8aa9121ac32caf4b4246578fa26cb189399216e4f98b17650c9e92b52c2b63285b5412b24b4ad8bb49c3f8bda461ae57854b5224ec88318bb2242ec9926e45c4b425a9794b146264a99125749ea8a838274608652b652ca2abe2ec5586d19f4bc4d8c71471ae634e096111206d1f4cca82112a28ab23d13)))))))))))
(br 170
(k 6 26 0xa28644d72c65748593910652c51892a765b4959374b47d1121542ba8388f13e244354bf12e4dc42ca306531c608548652c435d2b1d44948b14e2149a8c8a26234a091d)
(br 78
(k 8 34 0x5eb162664bc5e97d2b2cf9b913220c8e8ab0ca938a5a0e256a992312f4f49b88e8578894ccb308745ca1a4a0ca3a86a82252711d3244f48e88b2f624c588991f45596313e24e35917494475432ce133494a092f2e245cb39134dc0c9225252d25acb394322e2344fb52a295110714142d4d00e47d23a2451307d2245f94d15648c8586aa0e1a414e2aca1917152929451622f44887f17e438852ea27c4d1914e4225350379171aa5ac9184d2869287d4b424e2cc494932ce50c919332c222d0715627a8993926c5942823251324623a2fca092351c969370bd45d252a2bc82bc1f48b88949d2526e59ca1892a464e53b011e1f4d517e1945988313211223c5989b192474bd1620832245d0251621f41d49c23a5b8bf25e2cc9db222bc0f217a4499d1822ac598958ab45d2712d2bca286a11323a4ad911665144889a50c4fa4a4e56d)
(br 94
(br 106
(k 6 18 0x49d474949588326e2ccb39792a24b44d9432462269c8b492d2b21d45d84d2c2544a288b1064e44dada27c49c4488f0fe5c507)
(br 162
(k 7 21 0xd706508f44c3e93723a0826b82087e27c64891ad23042244787d38a166d4844afe26c639690d616e64907047b7a26cd723a93a4a0488de07e548714af17619491a9611e398c710726c6083296292892b0a2352d2ce2c2a19390858d705793624c558a349c35cc713e282919171132ec35d634941126b96728628c468a64749c83e86b96e2962bc9c92341c0fa8391e1132252718e59ca19174cc59)
(k 8 29 0x6b93716151c2fd411924ac2823e8ab1122ed1714626c324a094d2b62ec57d3741c2444488b8a58deac84498e0910dcb103a8fac88488b1ad62245903725e60c5f8b71465bc9388711ede8478c92d635c1f4b115964449c59654244b585591e22c2d0af1ae1ae838651822ac2bca310411e6b8ab0d7256578a32761123288b9521126383e83aad622c4f8b32c56d09127610835d0711e27c558652b22dc6492b18c5ec9b1072eca1a5a0ca16e2a47d48c5043e88519209b1955d2fa4bd1323a9282dd1324e25e3e96710661419459891abaa39691254dc4749f021c9b03c93e5bc458fa20c578b711e9292735c4952b1254b4a194129a2464f45652d17620cab8cda9650ca094d28e5dcc093712544d0722e999510654e40a455)))
(k 5 16 0x22628e0c120e42c8f13622e2a4b32869393d2769287f17e4e44f8af)))))))))))
(br 100
(br 147
(br 134
(br 150
(k 8 27 0x15b09d14f595251651e4c68575256242256d0a94bc0d45397a106b39ad12f2ec1744d045c3f8972ca9288597eb684d0b226cd29b535a59cca8b2a8652c9515d2622a6a1afa2ca52c8bae232ab4837a7209d30d3511a2866344b8bb2962da4a85f8aa3045482c8ab1363c8a31a94bc9a8635174e42dc6194b25e1045f9250f2489693541ae538b696945cad8c1a4a216224418bb306664ad98d18e5944116726c5894b0352e229cb28b891a98841986a28db)
(br 156
(k 6 23 0x3e8b108a18e46c1484106a59c22b3e31428c9514f26c645332c613a8e81b9450c62a88d9631340d262ad230c898449633543549995d13a6093516d12a45dc1)
(br 145
(k 7 23 0xa793109b0c129c2e8a90f60a744c2e8670a74bc29c9b1824e82751320c4bd5d09d14e1949d85f8f6468a7ab616e304b10871a945c26ca70a64ec4492a0a726d3304e96e4cc6389552c2fca5986a283d98a1d44bd070a5aba25c638db17e35cde8c12360d42285525e44c8b98d2d25844a8752b4594d5)
(br 165
(k 8 25 0x42cc69471b62ed4512544c60c639860c767c97af22162be182122afa161b4629351b6cf8870a291367d1b0c228a67cc30b718a2f45d8d51b62ac5186629e4d4b489a2886184897e2dd5d0b702896e51c498ab26246d130fe18416ea798650c4943a8ab10e2545d8614bc57d5d26c30461ac612f42c558832ee2546d95328e4d44b8872e216e618bb8ab1461f4a389744c4955f75c28c568831366ac6094715218c638bb0b725c28cab08f30d330c313646d3b03e897302654b48bb58c478275256accf8830ad5fcad9710b761c31d4f182254b2a0e2fe2fd4d09d0f22fc4897114357421d63226254494c330253c6391b47c17e31456b222244897d31a234a796528a5a48d8bd26a4cd1d)
(br 60
(k 7 28 0xb0ad230210e26c2fc951662acc68b71625fc2b64a9ab2766b84a89d1f56119f1944959b15f2e2b98c389d0f62dc5e91217a608db51457d9103e8b094e2f4ce96d2ba4948ba8a644b1a6214f654ad092a8e13a0ea4a8a295660d4f0bf574498a7ade36c958b4a6641c19867594514da96d3224949d88d2668e89d969354585430b714e2265f9691694949891b4d442cb48b186d302b093122e5c45e9a52866acb991b3326357d)
(br 180
(k 8 33 0x618d761c0bb21c538ab14535c6187d61c4cd996a42755b2ae4ac5154310b51ce481f49d6b40fa97ac623ea6885844d4514f42cbe9432f6d492b2b6634b6ace1130592dc478b098ea28c50956d4be98d46c6a889aca5e425e24c2cac62dcde8c3113604ca9452b655ca69670b742c57d1b4d44cd911951aa594b996d0672368993524a42cc89430c512a618514672f23549792525650c7d073186158d72fc1542549a91729a2263490727428c2d0951b41a4ca95a0b23e96d125226c889a933226514268a20fa9785142a8b25e8d511a184c11472444cc9783050b22e31c5b95b51456c89a3624a44c979472b46181649529a30c3286109a2ecc531a1b41b444cad4d4410ad94546ca795318a2ec5592517a2449793320e2351d12f28651c2754523aae8db)
(k 7 26 0x514dc9172164ac9d82dc9789b18e36c319895149d94d20e47cbc848a2e21644d9931a28aae93a16e6284d1aa085b3eb094d2ca5744ad793121824d8c689a36c262aeb229284c49b24ab18898a72561343096318e6346b9251b64ed350a708d0a72b644d9f17f31c4da8a0bf5149517f6344c57918a1349d834a6a8d8a28c1a3e4d51d)))))))
(br 98
(k 8 26 0x5190e57c09a8f8b182c81d92f5049aa4a4c51302792f2b64398722a3689291f22a535331632ec1cd2b2460fa5348a92b45c26cb31172f28d96e09b092a9e47c9d2dc5985d1562545498613a11a4d8a90fa0dc4a8ee2820be4dc3b96529a20c468ad0fa5b8194ab0b730c4d32e12e5d9230e626c7f04d913274338951522ec558a323c11b15626c9b9bd28648c8b8d25949087d2dca2889ada47d510950b70ee4e84d47f2ac1ec972f22b421c5ea4a1511645ea2612513a0f63e90e46c8b93518654861a2a11a5d8a39465f82dc9d15a2acc08bb0e626c4988d10a4bc20d79246484519334745340b25b8970fe6b45d87709523c1cd8714d47447cc34944755141c41c2f443a4a5289089512516d48442d351814dd630a351449456d6344c494a514f6ac5f85294d12eaf88b91e28aa88a8a3a48cd7)
(br 74
(k 8 25 0xb68a541c5f9374b4294a72b42c94316d4548f991117534229132660ad4d56112222e13a1568994b1461043c91e2fc3f82092214a20e1646d9650f2968549221b6339661b69b85e94d0d4454568a517a85842cbf47c2fc55042a0e4d853a862560ce15a3498b1954b46f08a1564895711729c584bd07f2949b9ae9282fd2522e274c30410a54b436ca72c2274468a91226049086d0aa214a893929a2c47d03e8bd1b622499a4a35c5297316657c4d94b0d542ca69350bd454495372a259ca192323623545)
(br 162
(k 8 31 0xc360c5591e35c908b110a2942ed1308f52c52c572662ccaf8db052d5f25e898afa66574a68bb2762cc6d92d67c23c9b0894549b8478b319b2946a84492e6340b25e96135c6da169296705950c9191b11a11246c6d8b315207d4b4bd1622365282f52d2da3c85b4d50d433a448bd0a314e928b11640bf18c3e8751b630c8b8a51562a4d517a20c22eaf923186534b28834b45893a0bf0aa30c5b88d1b6448750fa2a42ce9697a2c423c5289b3025c4998db1e56f057c9d224598a59371465b8bb0ce4cc2a86aa5a1e40db2fcd6afa928a914444c85028cbd44c6505ea5a638969232164b85e9ae9888591318e6d4478b31ae534998654d48e951)
(br 86
(k 8 28 0x10e5394b17e9890725e50cd522a544958d712322e4eca09511124dca5896a9e26e2c93929441cb28fa6446d92123e44cb088a8a726233246c44c97b4e484c18c12a25e4caa821d4638d708a5749d92d4d4352b08a526299896a9a2143329697a2a24d4d291529a1148d92310a4cd1d09711e18ce187b0ab10e8e95b0ab65c2fca7021c4d33e2d8e617e958a5b5a0b697845cd72965183f89714135c9b94b2942ac6b9360b64bc4d87b31c35c35c8f2422a49894b0d261c8f83c90a58c448931561ae4b81c97e19c5b89d1068582dd4b4cc07f12e5b843a762c4518bf926a585288a08a6b853c9b0fe1f45b8a913b35c2295b4bc35ca794129a2a44788913a2dc4bc9b31c31624d53039ad29d8c729a53864420ada6a52141c3329a84d49d51c53d632664c45589b12f5040f2348d72622681e4c38c6164670d70ced68b69821365ea2636d25)
(br 152
(k 7 28 0x2da8b88398653c229951171d4b287909a2a45887d0528cd9aa2c52d0f2094b08650790f623cb28b114e2fc1e45fb3635cad8db2ae45c99943574354c68838bf106a58cd97a09418da51624cc6d93a2ca9ba4a13a9a89a8a51222c42287931a45c3287d2344d45e90a107354329611542822fcb89792ca2c43ea5a6344293519c5951b1412ba194428a914ac085b4894e445d4d)
(k 8 26 0x4d88707f2dc58c3392231c2e87308e8d74bca71762a451832823d2d1820fe3ea0e5a431d1f2860c129d170c72c42f43e9ae1545748f8850aa50c9a9994744b94a15d26651c874843046386311d2dc588c313b16217a294a698d0b72254b47c0de638a728625c5b8f617e5592b0644b12943e92f42c146528c31568b9212746d8b186510a4d42a8329650b26349a94b2be4ccbe9a52424e86744c13629cca98717e2ac278a32161544e91230c4883ea26089a0ea58bf14e45c908c650c0fe5b8bf30e2ac9085b92244c5d8a326a8f8c10890fa30c558a322625a5394a2c65f4de8750ba61c448b315628c57d5d17613a2a84e98225e968b236c549aa9288d)))))))
(br 141
(br 99
(k 7 19 0x21c9c8bb0de8e99513a2449994514b25e26c5394f2ea14e9a9454c4b085b94326a2a44d80f24d9794bca74344344d93510a50c9b8c250406551c3f95714a4e98626a8f82a54528e5444296145c2aa50453a6e45c4894518647d15)
(br 82
(k 5 15 0x4e862a625e45892b15a8b94f14e4d4b28c322647457d2d)
(br 139
(k 5 14 0x9d25a6345194d0ea2cc5488509513125a6a89b98a0954354d0b72c43c92130c4684497a2828a8ad)
(br 72
(k 6 16 0x8d15b2f4b288f9aa0fa4b48694d23e1d4428b2a3a23ca181f4d51522f4bf4c430c4d0bf25447d1511d12a59547)
(k 8 29 0x2dc634555392c24dc22cc50a74c4bc95110d2d69aa5e18c6d826eaf94e45442857c872746d8bb16610e518c52d624c3143e8a296f2b64dc4189d10a314568612dca19512f4ca8234a760c29e5ba9a18d1d13717a0b721cd550410e3144283d9162ed4f0a218c8a94314e4d49f0a288522aa78c7a6e21ab094305eace5151318a184ca853d1325a454aa94d50444d7b0852cc44c6326c614a096f14e25a9882be86a5e2a45692b22a19d4f09ba3aa394d2c29988e814ea28e65044383e8b62ec379350c25b88b10d116c189593e29e4287522a4b48f0aaa5e4c429d672f61aa6d92b242544b293355c087314b71aa554318b313622c262b893e454548c116261821c3a9412e29799517a4b48a94d2541f429e9ba3a30c59a7613e13e9a845a6226a4e89d93126e116898ad2fc25443462931266274d51f40f69d85fa9e55c56931266504af937534534bd0b74551f)))))
(br 153
(br 131
(k 8 23 0x1aabd9374c44a98925e29c4346a95212a5185493a1aabe898a9a06f5ecad93714e1465b87d2f44c4928254ad936234c389d52c8b8b714e4849795a09d52cab9852e256cb49732fa61cb29632824dcc52a20a71462a25d8538de2a26291f0a797b2944789198a4b84b4a521d3b13b29ea984386f45cbe8bfa822a2b18c3a5e2f65b9374f420c61d2514e4bca898e26ea189293d10d24a8f9212de2a24954f29a27a9889ea6e2f62dc549431764852d12d23e5888698e6184b4951122dc2a8ca8ad2a4988ba91a214488246bd9612a661cada4a528bfaae0b2a89431252764849895127a534c515d50445cbd35c544b794f2d259513)
(br 139
(k 8 25 0x3996e8689516650ca885198a4dc4f86294a17d0c44e90d12a1f497086a62b184f49f48c286235455a43549895a189354868a328a5a456a7616e06528cc50b7434599232d25e89e8ad13d21a61aba27a4dd4d10d31c15a46a5a1953529ea2a17a14622a8f88f0fa2c4a89521b4428152ad8529565187d0ab2f428c9c95a1563688a89e9465348518108b514a6a6e30c9198a1462148a8e617a3c8c10a91629689e91515f434c704a95b2c64848b0e619c639732a24dc4c45b15f534ae92b2d2a18868a2946454b735c5144682ec89a6231ca696e2142685b97a4ec214d72a2166548a512a45491)
(br 143
(k 8 31 0xc218a1845fd3510a18a25e2c418ca5aba67c9d27a12e31c9e95a92a3a24a98831c9b2862a44789718a1bca88ab18252827d2f29a5c46086916655cbf8ab22c0b74746093623a54cab2d648c458d54dc21c9b8c10a922cb18328f218e16c3cace21a5892130c16e9295f2820c6628d5125294458ab44c14a5d8b10f23045582245295a3049090d25c3284749f26c3a8528da14a548528ab30c899960bc8b74bc98aba534b397112e4e4224d522a5049e8a52a22a4469221961545b8d51715745e90d09f2d2928a7a423045892f2263e86189d11a1dc9b94f0f219c9511d04a9569794d0ba27c23a9e8764ec4947909a27aa88831251794f4a309709522d733462c49889ea2624a3383153d22aa0889855ad65dca6a6e27a4c4b090d29e574a689f24a4ddad33e0a321a5589f2760dc228791621163e86f6440a34ec8730425456a4614a50ca894115a13e9b91331c4f49a88b226618a0a422dcd7)
(k 8 27 0x57d1d09b4ec6d8c309707307d21cad1826b83d84f8c21f48d0a92a23543392112a1f49e8c60ce4ed7b13731417a9788326e5ec12135c731622743394b25e4f8c309f25e4dcc71962acb70bd18a4ecab8d512a2cc529761664348b04488f03b9466b89293632c5398f4bcbf855ade18cbd85452f28a5cc9c9410c65ec8b1b630c4bd3b0d751c63cbb08d25c28ea293d23a638274528c3514b08ad1aa504a3a6e2be59c4352f53c0c323d4752d1314f26e3543d8db17628c4f8b3af62ded28de8d72ba4b45d88b09f27a63abe23d3128616e53d2b))))
(br 138
(k 8 28 0x22c2b431a7a5593b35c9094109f61c35cc313766428cc10c32ec294618c111a4896711e54c14a2a4b1a824846b862a724ac2b56d0d74dc2352d2be8b86b8c523e4f5230d70c533656c969410aa9ae4b4ab88d2829d93512232d6314e61c9194f4bc49491891a7a2f49b95551445c514d726e5bc2a8a325e5f89b85d9572ba48c5f87914a5d46092d30c9a92b25e5dca2a9616d55cb386f25e52d0b0d726c2ec6b96e02149f21d1f16e30c224a50a34acb384fa6e29c6b8914742944488b26a42c5b88529a4743388d0a54b427c918608a545c5b52d08d1bc9a8a916e0de858830d723e19c42859116154a58b71529288e9232164d95a1162f54512530cc7)
(br 144
(k 8 25 0x47c28c16e8f8bf29e5d44e88b11f26c2dd1728e929810fa48c9b9450b73551311f16e42c9190722e6182f48391726e54446a2626c89045c6917e4bc952ec1a44da5a24a28c53917226504a888b26a154918c717a041ca3494b29353525696126e5d44186d0fab699528a604d70a589d8a8a466387d2b4618bb47451c9282249710a23c2ed0730c52c5c45d88517a8996e12b25d3b0b6a4a8588f8aa5149182dd4b4742dca325e0fa5149793b31a2245e94d3024d42a91d0ad4dcd715745c65444d4b2a214555c6714b1fc225390971ae398322a5ada5144114560427a51a7620e4d85b91713e2fc9e87325e30cbb14b2dae08a9504c5)
(br 168
(k 6 26 0x22e9e94a26c2a8912ba55455d232ea594a686510a2ec294d512d30c4ec5fa1647c9a8aa98a2ca4b51d06b84391253445d3d2ca48c8f89b2b42c8911862143298e44ca2961)
(br 156
(br 158
(k 6 22 0x2fc2fd4b027ca392ea59552be18615617e4e89114a1956b2ee2b45e8afa3a51c8b47c1f461a0e18618a458c120e5d86b94f16e41d2f2ba2264c4a70295570fa98a2e2629688b85f98644c6b95d14e2b52311d10a2f4c7)
(k 8 23 0xa5935055cd722c9686f27626c5b8c8a9629c26d072ba19120e9794310e47cc715f45d0d02450d2f4bb10a0169465156b22e2744d93724621a5d84e94d50426d4b0fa6285d8a710d2dc8b89f0fa25cd506b98a22e6a94a0b189d434428a51574d46095d47ca28a70bb45c91886a5a35c4b50713531cc305e94d2ba15a969430ca13a3150d45c4d885a9615a2166a94f10e314898d712f0d52fc4389b1aea294d22c2445e96325e2dc8390d1f44344e8350da2b4aa86514a35c838c729a2f428d2d29c6345d889a962c4328c730c8fa6218a52cba95d14b2fc5899d26a4bc4bca78a725a5d48385293a1844dcc31312c4224970652456d14b18e518458fa08947c518ad30a2c4368912ba1f4538d718e5d4839354351d))
(br 142
(k 4 10 0x48cbc92f2aa28ca528a4d4958bb)
(br 131
(k 7 25 0x43435c0791149b4341e85d112055250da2ea4682506a0b4136638aa0a731cbd12513d296495992aa58c249430ea0b44e8a597a2a4a5053053ac6294a32e25bc8b92a0a724a2a48597d2b44e8bd21a36d570db14b2947d0b714e14b2244c4a34945488d0fa4884c49b3541aa448b122e2a445c950a52345b8db2ec07f1bc128551aa0de52a7656c4f8db24635cab8bb22e14a5485196e50c2946a8c22625386b8a51f48708693642c378a52ae1f4c3)
(k 8 20 0x2c4c684a9ae2a5172862fc28692a4624645c7d054a2e1fc3ea6e14a458468de4d45b54f1572dc4d8494ad167294b193d1251ae9786ba9e45c332528a710e48c41975122468b70ad2a435d3508597a45c9a8b727a2a5450d72ba4bc5b90b08d2b45488726a2750d03f9832dab789f2fe59c278db14748c549366383e90b26e21a639861862dc1869d9312ce4dc468cc95a20cc70ad262ae89b8fa15a4bc9da8214a4c55729e4ad4b11706a8a945ca509530cbb))))))))))
(br 95
(br 137
(br 147
(br 155
(k 4 13 0x53c538ab29630c6b862a56644b08db23e5e435d87)
(br 145
(k 6 18 0x2a22ca13a29e4c91714e2ac578579762166ba8a12abc88b95a3550d0af4e411aa295d2ee5ecc597f32229ca59592b62b49c9412f260921)
(br 160
(k 7 23 0x1312744686131490837ada2a4608a713218a4a9a50c693918e2a4c55144d5bd32215ab08db04ca1651c639170b74ac978931862ac35c950a92ec0ce4c961156d684eb3a0c72b48f8d70fa42ca5afa0631aac08a70f62ec5497d33a15ac6895174bc8a98bca562b4be9ab1766948b8c7314355450ad3052503f10b51c958590aa6344acc527246ca88ad2f42b55d)
(k 8 28 0x8b9ae29cad9615145d9591b62a662898a4a4ac18d2f4792b65745748d1822569a96951c2dca392b46c51433e1e5251862bc8d9592d2a38a2ac21aa1b8aca56594408418c34d44a8a28929455a4c50c52ec0f25eb12a58dca4204c88352c5897b0f62ac578891764c4274c50ce35d256444d4262a584c97a5cc4a97b2d23329a84995e45c63a4a46c3395a18a4c452d252ae36c908c31175c57d0bd18a15a9295921636c8da5e0db28e4ac5d84e98a161176c0a4aaf95d2de2a64d50b23e2bebc959242a7829ec095912265429d4557c4ad6d1b618a618a29172f2b492f2baa8939))))
(br 144
(k 7 21 0x8f852c992ae2965ea8e182aa92b494a88a7a8a2dc4682a52545c5d91b0494a347c578bb3542f5230b72a25b456a6e0bd4dc6b8c328a5e51d061a6e1865b55511212e3289908227a5184c9ae2aa928c69955044949e97646c5544697513a51d3515526eac86b8a38fa46cbd95313a234929a9176a28a789715e28cbc8bb474474b7a4604ca4a4d4ad1025146b8a915e3045189331c55c6b93745cc5)
(k 8 26 0x9a85689b87f2f64d43daaa6a89aa1a26a8f94b11f12f504c714553c1762652f18e8e85148693523a9794b5ac08b4dc870f6056958c70c50a09aa5145eaaa14e8ea5e28a549712c228a2aa9a94f2a2314cb8d543415e9babe14f21d3b51c434355352ca13c62937135184a2843a3a264a596e15a1aa869b602b1529b8a70bd184869860a94f4474b70c30af296b591b0c35145b90b2762d663843a5e0caa9897a562d631c9d90b10e2ecd713d08b6954731430ac8ad223a2884a94e13a46c5d94b5044f55d14b15a9a8438b8a3e29628a5a43298a28a21c55d7b0de304a99a5282262a591b5548fa6e216bb8770c551c2b49896e15eae8a717625e9a9aa17b48cb486395a8b852c145472fa5a49a8b71765dc6397b47c979572624aca98a704397b18eaa8a728e2dc6d953256a78d70d55748ba1a9c925)))
(br 133
(br 107
(k 8 31 0x10d09903a9872645795a2be2bc8f14f11e575451021640c8a8233a4a2689b92d20c448a29252764e4a686509e16c8f8af8fe4dca092d2546189695d23527095554458bd89397a90849d2525a9a82f44595e8a80fa5e95e50cb58c30f6264608b713e62815f2652526e5143b8591021844487d1264b44aa4e20c8a89f10e3146192e2821275042e965122564979431165f4aa88721a204ba9691265144f8938ad2f491a4a5ac17d3917f2729b84b8650452c454a5a1164346088116249c379752a2594498929325049c93528aae84d49923417a92937454c712b095156514ac84d322aa9650ea5748a96126a16d10686a5a1569385e8ab17ca0893055ada9884a98615e22c7d05eada5b893afe56cdf)
(br 97
(k 8 23 0x2ac9a89f2c25a4ae94d2960ab0bd25a2749895e5848a9aa264265351522c4354970aa8a912e194b896f2faa2999282534265352460ce8a92b314314b74dc3552109b97a314ae88f12d2fea5a4a0fe14b28eac9770af65d3926a5749292b2468683152521a1628d89290d23c2566290d2bca884dcc52729a8b48db18a6a84c5392d22aca68b11065044a8a924abe862a4609d17a19c6a91e4dc548db4b411e4e84b947314b706d9473544c8b71e44946aa2a938b293512b14f4e498aaa2b6a29150a5a1a938a3a5a504df)
(br 87
(br 111
(k 5 13 0x25e12a9392b2fe86896b3e5642ba86a3e29ec88a7996504ad82f86312621c4b8a390632c559271aa4d531)
(k 8 33 0x12b5dc256b592d1125b4b097926a454a898f2760989aaa78a32a6a58770a58d52b52514f2ac1f4c118f32c6d8b14dc4ac5151529e54467053d154dd4105e8d52d69b92b29ea385e8929aa5a4c097728a314918b12564d4a8898a9ebd88a8b89392562969d9352d69b9512f6274a390d2624c8a388722aae8b5865a5a4b852d4f47c2dec3815a92a96979152fa4b4918974842644dc296aa89d15a454d5132a793525a18a3b82653726aa08db16213953d0d46c0c62cc5186b21a568c508922c2c8569b65645898e0ce0950fa235472fa5a42c88329e868c297a48c9b8b492d0b2224c09212a25344689b97a53d2b0a7a1a5e49089129a4b57115d17a4d49194b25a14495a6232e23c968954e43551509297aa084985044546707e9288fa6e4c85e91a1bc18d4b2fa48c4952d09726a228c892325a8689aaa229e494234478c66a84946f0846d95a0de23c20c7d31527))
(k 8 28 0x8da9e32cd897532a2c45497929a2644ec63a4a25a8685f53934a1e52f0c725ca095d23e1672b2aa89d2ea354df0d50a90ad51c274c714615621cbd12611e5b8a38873542445eb42929690afa1ab8828d5f62c9c8ada4614511b4e498a1a49416d4726aa78db12518e6285fc6395f2b43f91b11a544a694531a28a9c8bd1229b86acbca5a4dc9c9510b236c469312ca9584d4a2a1a4e44491f256534122a59652744a95b26e09a6284ab2212209d2b4c70f619c9b8bd0ea314518952565a52513128a9186289126a2ac958a32349902a45995a254498751465f4968bd494468544ad4d42f4ab2ce0afa4abfa6e5740c157d252de5b4a79512ba47d4d06728e31c3f87917a46cb495d58424a5ea8a15acd89ba721ab4952b1b6a0823c1f44c96631c8d99d09959c5b59b14f5c4c583398a5684aa56305151391aa4c44c49130a123434672f221a3e9912b647c5896137d27))))
(br 141
(br 97
(k 7 22 0x2f55528e5488a82ca1a106a284c93e07f28e4c8ce6284f94521aa884a94e2aa5888aa6a2dc19c6a9232ca1449594f2e25345e87911e4349d05acd54dc478792864d5310a389960c538b112a69cb889117a262a28314514349d8db17114551d230f2455270bd155354b58a9262968134c50314996042693a32c1fc7b07f23cb58988f213a96862aaa2c51d0c50c527c9594d1625a48692d11e24411e4e493a1a354730f28b8df)
(br 111
(k 1 0 0x0)
(br 98
(k 7 21 0x59c4386a9165791d087264218a796e13a22c9f08b4d42bd610b6a965e4265350af504549614c422c7b09f26e2bcb093126a5046aa562ce49c53043a4ea184dc9924e14c5e53113748c4c54114f27cb598e12a4c51709928e57c8b9230ae1ec5b89f0a79328e8732d68684388b13b2644f96b47c12a1325d88b2cc9884c952194aa88d11e2dcb592b14627c61)
(br 87
(k 8 23 0x1aa07d0952424ec8d08e244d509548c6094d22a17a4caaa4d45891d13a25e2f435448c59d3b4dcc694b08717a8f94d57c19c63ad625a11f22c2c91a13c4b11d08d4dc571235844ed7b0d514f4b4a696154453c8e89951c51c3fa5614e1aa4755124c0f24c9414d4ad0932c24c4979791629384acb68a790e24c9913a28e4bcbd1275442cc418cb47c5f4aa92d15a9a8a792714f57c8f9353550d12d08d4348e96d1664dc569b622a23c868bb12a2c46d9352d629ca9)
(br 138
(k 6 24 0x15f4dc2c89f47457c4f88f1f44dd8f30648c6d8aa89f2b29d93926a14e49d432b44ed1f1822a45b4d50ad254b0850cad504a2917)
(k 8 31 0x594594a2a8e12a9c84509d0fe3a867434ad856a622ca5d83794513a634499aa262a5856af228e50ca5a9a47c9b896a8236c1b61f49ba5a24621c4f93b2862341b64e89f11a56d45176634638b115223c3c8588d5194c28754c42b5690db5444c8a893111728e4ecca8750ae1064a8db4b44b46db0a28a51cca8db13e14e6a96f27665d5f0a922c104992f22b2b58bca9625a4c4a194b12a24ea296b5950d08b95a33698a8247c5a4a59852f25ac9d94126e36c8fa9a4888f858a5aba85695f2629a84ecd52824bc598b11321f48faaa060a6e27657c1f4b72626248697514ea78b5932544a184898e25e224bb55416e2aaca08d5d45b93a28e2a2868db49c2caaf849d4716252c9c96553cb58cb2b64dd4509d24e9aa3a28a48ca78bb2b2654bc8afa9a4c49a8db26e50561))))))
(br 139
(br 155
(k 4 7 0x25a13d22d3922a3044e8cb)
(br 62
(k 6 17 0x5052b494a29230f62f2a88a292556d2705687b1262344a86b94516616cbd1251fc104c349c9e88692e96830c57cd713e9293d0b247cb08c54540f613b2b4a38830f64b45b49c870c322c6596b)
(br 147
(k 8 28 0x31a27424a3cab65342c9712720bb4944955b2442b53b11a13a95830a67c98a4a23456cd557cc58488be24a9d8638bd11a4185ea8a204166928a9134244958c745429c594b42ac4885925451cbba860ab2b4a38d5304a885695131431a534cf92f132929410f264446848a2a354a885928ab48a093b3522344a94f2e250ca3ac217a314559512e25a4354629150b2959862624b52317b0d54ac1ed233221564a83549128e544c28b6a8a5cc9594d2c29d85584aa5648ca716d058ada4a8d52c22763992b2d25d820c5b99951cd08a3aba1cc9794f12d4ac6096526258454d4529a5f4244990915a52517f50c25a4889d30c21c5d98a868a096911a095a4a18557c51ab62768695a2a44488d15b51441a5a1525e5150254912c4c112512a2f499092a825149d88d58425696aa221a0f64aa4615aa184c951314d7)
(k 6 19 0x1250ca25aa285d515152304498b3125314518929622644b521013c2b462a2a4c48695611a96af615a254b109567c1b89c8fe132af9762dcd70968fe2dca1aae1522349704ea464b4c3))))
(br 143
(br 147
(k 8 29 0x6645787d2ba275252a2434061caf90ea09612e65a4608b12b45ea4a574d495128e322868a392a9d97113b474182a99bd3526548e8734d49c89c9351aa18a578df3229589a8ab30c2b430c6aa561aa504ae8c98c19822dc6184a98716d2516d54547092a8255892886a56ca895a2a197494619592a2504bc9611aa66cc6853087087176558d50ab66da712a51cdda76a582ac5d94730e2bd254c452c4549508a9323144e91d495431530629565682c22aca89872d25ccac8ce66c61b4e9d861a864c44a861ae230e544d71be4e537)
(br 111
(k 6 14 0x2c41d4224d511a4188689a5a49791526a0bd10e1a4ac8aba466192a1969b81543e8b711a0824c9732ee5649e93113120d5535c5751d)
(k 8 27 0x2821e4ae9550fa15a2643c8b11ae5796b1552a64bd4316e13e5645b8591ae6188d0ad274958132568891065ccd72ec2b45788d13a4ed3509da962ecab861ab22dca18a33542bc2562f4af2544ec619ae2745b810ea7a9650c6384d2766282750d2b429e22cc28bb20d1d14b09557c750c318a194a197523a274d297d4d435c8ea4627a2653715532c0aa87a5790d1466295f2a22dc448510ca2ec9a9aa1aa4355d0ad26aa0a720af4349e91d1ae2dc910a79372ee4582de52d2f0ee19c9a93223c419591552549595e10e4b89d9461410eeb39372ac2647b0318ab0ee1cd4b2ec4acd708b5ec2466b92b2a6265570ba9ae4ac4dc62a964f88e96e08f2bc8e89117a11e459351961ec5b98618632c9289f146224d5454354314276628ca1aaaa8ad1962dc8311d4dd31)))
(br 111
(k 7 20 0x1062742641f4c312a4885917a0ab2bcd522a10d20d2d2821860fa98a5629e2b6988ea27a29c638b730a51c5592b17a54496898ab29c8a28aaa6228a9e8ab4dc55422c5595e4e4958731aa1f489086a8a53c4697627a0ab4dca094b2ae57c8689d0f2454951124aca7ac21224c52715b11612c558a712222456d2719612a5d91521c1f51d)
(k 8 26 0xaf12d23a0e64b5431aa23a629574bc12e4744f899314c99434dc2aaa291d32e50c2bd5d28223aa7a2a296554ae9412769c849462a8abd84f8c515e18e5e8b118227a4948688d264d7053d1524254435d2d1565789513a1322bcc50ad4343d9520c711a2646aa8e0af494a79ae314a585756f296314cba5e98813aa298a1aa9e91d2ba4948a94321a1cc9687b30c36cb70a7a5a484bc86a98618a8e8bf8a5a5a13a3a8bda8a276468bd17f31459453ace1b652c5892a166254d54340b3514b2a1a51c569b517a644bc8c52b65f4ac9212864c5610438c52345156931a654c897d34a30c2ed3b25e2b45e8d52ce1b696886af24849c95b68c2b54122a179314989514dd27)))))))
(br 85
(br 145
(br 111
(k 6 20 0x1311312f4bf8570ce29c6a9611314ec598971865142bd2715524e2dc6506917f49c9893329630c8fa1a12a9b8578c34f40d68f9960af554b1)
(br 147
(k 7 17 0x454a197f504908911862f49c9512622744c4d51670a757c978b112a53d2d04caf28e84b8c12ce2ec3794b060ace2644d85bab23f8db0c194e9785d84394e4a8c697f35425cc50b39ae29cc30c11aa2746188918a57a1a08d17a2dc578c1514529410d7314bc8a293a4849b862a722b513)
(br 153
(k 7 27 0x8a85da6249414a628b116618a6089f0912ec25cad2a25ac2b48a99622a4c85b8f623e338a88ca8e84b8af30c4555725a24a4f50d13d51421a3151d11532c568b312a16ea285b92215e549570ce2ce4da5e15a2cca28c1186458af89ca621523149f45c21a8b88695e11f4f48698a56c25d310c549427d4f2ae9d85b94e12f0c2224b70a62b68b86705da5e4689f13259c314950bb2c42dc9b26e2a44f5210af25c59816cc530cd7)
(k 8 24 0x141262264a786a89d1364944f49c8c317a5744689d2bc505130c54c4454991155ec4548b0ca11656a3e29e1324954b15a544a09572264c4b721a0af24a32cae93d26217a4591d13650c5994b4bc6197b21a25d4509b85ba9e55ca193b226264c51862b45da4215549455d4f11627ca18b315a968a994e08fa2a5d95125a1765b85d93e43425d310972c430d671594844e51345c15a4c42345490b112968b32425048f89f55c578c513218a2993d0de23e8b88f8b62ae6191d14f434d7))))
(br 133
(k 8 24 0x16322a14b4d48a98b28a5349c88304e8851020de9c8ce4acc511a18a5e8609329395512528c47ca2a1a24e17a569394bcb70a0a4e564979551255152d18622c10644897892a566289f2ba32c23cc30c11bc12f2829092b3142c95f2ba5451f1273541469594b2a2564a297113e1963791f2629b8106a089f1bc3a9452a255cae8bd2962449d0d506112f18222aa5ada5342f498a4e6295d4e426225e30a4a30c468b11829685e88929e32c32c6f226574478c12622dc6186e27223c6a92d22c2445192d11655c3a87912d0833546097a5746589d16e2350d095264af0978952f4528468a91134dc9795f3144543695d17a16e9295e2824849901bc9b9131622549a88f49c6718a5689ca1a08d3143692f21a4b4644bd166459ae24e10d52cc315d2444f8989ae1ae528afac22969d8aba5612a57852d31186a08969962c4df)
(br 137
(br 134
(k 5 14 0x6f2dc2446115f2b45d91f49c274628cb264aa8c327622c9c96b)
(br 142
(k 5 19 0x31453ca994532a61c5d96e1fc47832ca5a6653d1f2f22966195d2a229e908a7a5e49453955)
(br 83
(k 5 16 0x4e8c32422944a93d2a22623388f2664e44d5371165544b8d7)
(br 155
(k 7 27 0xa59aa27a4a8578438990de2145e9ae2665b84ea5e2725b4a293119c4e4752764ac22d4b24e06d2fa2344396928a52c4ca4e9a8c893d0d72f44693113230c4c545554c514f0c54e49794b0fe304938891aa568978ad16e52c9a99616d2a66f4c88a534a30cc531a61cb496f2ae564b094b2a24c46d96b22e1aea284f4c5262505390d7296aa8b10af32d65)
(br 170
(k 5 18 0x27a08f98a6a8992ba2549e84d15a54c958972629c8d712f514b795f)
(br 156
(k 5 11 0x892ba9796f23e30c17a354ab95d504af22e5a4c8931)
(br 174
(k 5 19 0x3b8c254cb8a4e544b38db1324496e45cb48a092128ab28cb29e4f4978d7)
(k 8 25 0x14104489d2bcc69330875143146511e234a8892a2e18a4b97114535c0b70824c41b9653146a89550461a6a36d271310894942389711e254234c511632c11cd7322268b686506aa4a4488faea63457c608578988c21bd4122e4cc49d5711f5d49d971314a88d71b45142246d9170ce264a88c10d731527163274c892b1969782dd4123e28c4d96b27619c9780d55045d96e3146da4e28c58a6a32c6088b2a245cad02a9bd57ca589d2c623ea888512a2a4b78af1366249a8cb25e2f4a792528a9e815e9294f30e5444f4ac98a5d4c096554c9993b13d35c1aeb69952fe4f4c995b26652cd4a6a5ac494b1a2e1aa45c6912729658d450af58521015a274a7aa658c9799118251446a4e0c2998cb0b69611ae4c4b72665e836932a08c311624e8b8a59571964bc3156334a5bca2a7ab9869d792c2256674b691f2c245c52d4f266644b59531969295927654497892a8a35d69))))))))
(br 143
(br 155
(k 8 27 0x30cc525e57ca693511a5445e84f13619c4c84552509518a6195e2d698892a8223a5b814a518b71324549e96b28227cc512a3542bca19869989c8908af30c27c9555c28c6517b2a64ecc3828d2512e354891324e46194149c4843c88d2822f44d8448592bc1b446941122658c10c524228cb70ca3f85782f4af3148b0911364e4a894d2aa4f48e8b117a50c6598330e55c5284b8a63049796b27628c4595a2f657caa93515548455cbd22a08b18a99ad616c5453b0bd2c45992f16e2bc2041168a91a4c450d1d2a263c58d2f0752b43155327614a938532421e4589466b85acc096330a455332da1fc61a2e2f62544d85e95522a4d4a889b27aa993b16232cdf)
(br 86
(k 7 21 0x1412662c6a99a322e2825d96e4bc58d1512535c22a29e4e5632a2a596b2764f48b92f5b455c98aaa2c418a1b43f89d5045e917484296939061ae4a84cd3132c35c9f02ca2e23a4f8bd28c2b2454a794b504b196d0fe4e459883162458c1)
(br 180
(k 6 18 0x16b13249c314c30c54cc30c49caf2545356111612a6f9512ba5054b10d24ebc93511d12a15e869751462c4c198d2c64bcaa9351274ec32a4a22a6b917)
(k 8 27 0x2b249c55c9d92735c4eda32da5444e95d093b1a4d44d4d70c50aa8a8209aa09e976a9aaa5ac4f89d4846586a89da4e2444e93d0af27cae8cb5fc2da90a5613617a4ac93935314a6a7212b49c650ac85e93d4ecbb05b97f4f4d72564e4bc9353025753309ea669884849792561c314950c555c4d86289288722a32c304af92e4ad4f139434a984384f92e484c30972ae1328e8ee578474aa9152bc4f5210ee63ca98a32c6b389985b50d53c1dd2511514cc78afb0654c9096e2aa434df08ea4a0a2628c330624aa08df2869386591d0921862a44e81589111a5043c8632fe26caf25c1f8b11664bc5e85797623a4284698207605321c9f28c28262a4e12e3226292728227c54c4f976282608b30de478449322aa6f8654ec1551aa6f96b24a4ccc38b6aea25c598cb16b4e42f4928d54ec494c313327c8906593910a2651d24a554c50df16e978b115711a5b53d4c54b))))
(br 150
(k 8 26 0x6a82626a92b14620cb739e17a33828d2535d272421ae5889f12e22c22449d0d25e25e5381bcad1622a42dc894944f85192f24490976145435331334dc2dc6a90d22a16e9285292e2c45493328a9e85189725e4849e93726617a8695928a4ec6b8a9116328528939392564dc4f92127a2c4bd2cc24a35452b9e6e4ac87f2665444354531a2349b93d30425ccb125089434c30bd1521624686f2542c45692512a294488d513e4bc318b30a532c6084b9861bda3)
(k 8 26 0x8aa82274a89394f4224d50b0a2a514295372ea4f409f35ca311e28a5d94309f25c35d2f24e4ad33032a7a30a4b9314e418d2ec999454f52131449c9104f559182274bf9511224acb1a664e44b8b193b4dcb289ba9a12e6a86aa62484565272b435d6903a97623c3384bc4a97632cad0bb2a42b4c10c0ac6368dea864ac29d3b0ad1aea6849d2f2445bc8b0ad2764b86b94528c4f8d196130c4bc4f93a0b745575051a4250d3d26e24e2eca193d13e5745897557c4bccda629290d))))))
(br 145
(br 75
(br 111
(k 5 23 0x5142a45893b2543b88d22a2144eca50c64dc8e8752be60c5b86b13212a598619aa224538c7)
(br 147
(k 6 15 0xc28a8a3a3543c8b114e254ae86aa5a4545fc9bac236c5451308322e1ec4d84e8c1106262568569ae26d130c11f423a2fa66162538418a7a266184b4c314f45c5695f25445c5d9aa36d0d)
(br 153
(br 98
(k 7 21 0x5053d0ad19620ca52be5945b93104f13aa794706b9596644c8652de274afa8a1ae715370b70ca3051d03910e928658c11ec1f45293755c47ca994f2d255c18d852c252c2bd2513251515027d1d47c9c89b0f6514988b31aa30c358a2a821942554722c0c109f1ec8aa3a434a085da76439451ae55c83843a6e0bb21c4f31c1765c44a85d9864e4598ad4f4be84fa1a8b88e88ea7a41d21)
(k 8 24 0x11f4544585f0ce214a88891662bc988c326c29e6189917632d0d1b623e6a88a93e0b141c35d0d2be45430d1f2a43542bc9b0a9abe5ac8f8af13e6b8991522cc6d95a05f29430c9e9528b8af89b0d7304329471664944e8db1861ed1d032d2d32a454b296124a2a42795a4344f84391210e6189ea420ca588db31c0de639250a72ec4c8892ae1368386b8c743447cd508d17667c448d54c42951715f2cc47ca91b615a4f8c613e0cb1944dd2522a56892a0e2cc4950d0ad214295451821362bc5293a0db27227c9d30c51486a2e27a26ea7921354b7))
(br 138
(k 7 24 0x47447424a9d90e10e618b5aee8f8db0d648450c7908ea3e5b818e459752c25049587947c52d5f24a42c90a9e26ebd8578c151407947caf28a1ac9097b29e6a88f94f55c27c5692a29c2b431cc545c4746709523e23e628ad15e15aab9764b418e568890fa24c4a84a8ad55c908c3a5a19c598af15227cd7)
(k 8 33 0xaf2b49294521a54ca18db186b78990c33141764fa4224a9b89d05145d98a2942952d5bc8686510a28a9296e2f63f8aa8a392513e1252aa9d8b78eaa7a5a27ac989e90a29e5bcc511d2d627d371475ec13250461ade9c98e00dea390705264c5489f2b5252ea5fccc9830651625388b23a224b387d12a36d2d18a18a4e9372262bd5f13d07f2f65fc9594f2a2224a28b34b42450d12a59c90863a268b845c2254708957ccf859b0e1bc5ed392ec45c85a9e4dcd50868928438b732c6d83e91a27c495450a56644949d19922c22c3088d2ec53c9da8224a4349541d2d053c59a4a968af11614c3787d3544f49913b07553c4198a19941ca0a2613e61939256a5811744c3d895b8a9e98a354a095d1628f82fa56a5a13e868ac9aa15eb38db12d52c14a9692529620c4289d28a63853925306584ba95128a434548991866b9130d548409d5153931409d4e54527653c92a6e47d57)))))
(br 70
(br 111
(k 5 17 0x950b10b11545b84aa7a12aac8190d249caf09a2943286b0959961d428887112264938fa31c8e891)
(br 138
(k 8 31 0x14b50c9587710659c909692f6194ac8b70fa224ba98714e53c31d2d0db2d65651b2668e88fa760fa6b9170ae93b29e2bec39a54ccc69212ea2beb785db5205335c499371161f57b19618e2ecb713b52c35d430538c712f4ccad0c12aa3e8569ae196a58a5a9e2be328a5a86484baa3a9e85ecafa6654cb496f11655c8d94b32e50c4c8cb30248453d555845ec5b8bd0b74cca58c75144dc6ba160ad5044889535a5f48e94525a30527021c9f2bc6a83b89e843a3a578419793043d95716e52843aea27a31c4287b2864acaba760a515e999ae11615e279591aa5842bd4108735c9086b16e5688e8d70d64ec3d88515a5e8438c1264264294bb45c5051b0af49cc5)
(br 150
(k 8 23 0x5885da76614a29273520ea9897116f0ea22c3f8cb45c3042c5450ea498891330c607d28a4a98214c5387b22e1826384d8af2dcbd1b616e4f82dcb11b627c4a8c72a4312254aca9e4c48b9272b44f49d857a6222421a2da4e45cd50af2aa9084c48b42c0b25e8d527426c2dcaf15a15a638a71963042ec6092a18235c651b61962ec15a5d9ae29c5b86518e45c29c52d450aa4896230e45cac98549c31c6093a4389898505792a4c4939aa2a4589711ae2aa5b8650538ca6389d9273041947d1124aca50bd8a514e5694705398e329750ad1ae4bc5e921256448c10838af18e24430aaa3a89d24e5151d)
(br 141
(k 7 23 0xa29752b24c410a0db21ca749c6085398e14e4d8750bb5e44a85698a1064585b8fa25e314af062a5e99a1a099a6e629ad2a2254a198d2ea29ca515128a6a88ea4218e2de2bea7a6e29e8695712a3544dcbc967242294568c52f65789ba762de98aaa0c510a614ab8952c2182a28a94dd6b12f0c513224493a8aa082b25fd273362550d1aa29517)
(br 147
(k 7 20 0x30a20c9b98a35c338d50f22444bd3118218abc8b11522b4538952ba28a0f62ec514d2932262568a790610a5486529636d871590a7a8a89899ace52c6daa217a2649d1451d4134c509918a14553d1314e36caf145304574a895935451415ea297a176538930a745c6d8ad1aa1b4bc92a8688e87918229c4a95d15a5e4a5)
(br 139
(k 6 22 0x2fe2c45694113a1aea28d52ce4844495912a1f452a6621a45814a57d331325d98a0c52e257ca395d2fa9990d17ab794f0fe27a89957)
(br 174
(k 6 15 0x4758547c838892629989894a23e4e89994551c2be3553313a2952f1452f441c528c71ae61ca58c12b450c658c72265046a9bd55448557)
(k 8 25 0x9905695e16e628cb2c225e6a8a701f4bd30e6142c8cb41c4f8b75156f0354af5555703156b216544b08d516e20caf2b6316544b0a2627abc95912f1dcb395714f4aca194752c9d84c8bd11309f26ca88a590632d1d0c5184ab8a731c09b5642eca513e2a44889793b3553d15918a35428a5ea765f4c086a94a53cc2ac222441caf8db0f24dc588d74c44f49d13d196638245a52b428a2dccb98a164b58d70c55443c89116223e5286588b194538a596f1f44486295a262c0862ad25d51d15f0ad2e25f4b491d5ec2c4d70af4f4c488394f1521f4658af27a225510bb0bb51ca798a0c55d4a895729e5a4449613021f51f1b60a5b4a7354525453c4ed0735423aa28a296b57cd388e98a3552f43418a8e92f2fa90a6613d4cc2ec30a5ea8a0a535da72262649898a60c28ab7aaa55d41))))))))
(br 111
(k 6 23 0xb25e92b2964f4988548d522a214359970ee2bc435270f2554ab9860af43498912152328204a91f44c53710d29c2245053d2941ac4352714a4dc6a85d95e5b8564bd47430c9b98323a4345d99610e49cc7)
(br 143
(k 7 21 0xc51322f42dc5790e0bb4f421d250d655c4955d1443a9131625d40c55646ba4a584a89135a431c3144e90e2446195724a0f66b83a8fe3289ea8215a15a4c89d1e42824d92515a3144cc9f22622c3f92a2c25749c93d0bb1e42f4a913d282a88650fe52845aaa14b5543c85b9766a8294c118e0a614a658672bc31c991aa23a2665696e2b2ab8578d730c21c6b89125630c4597913616c4f4b753c5d4578890553144a9528a90b)
(br 167
(k 8 23 0x4d9ae1fc27643445a6632c4dd1b2aa35cb591315d55c4358131c4c426c435814ccc385499627415a63aba254ab8d52bc2662c48698e63c4a95715e22c8992125636c8d87f2eca5830c9d10d5449895526e514c991d2965e42b4872422dcb88990ad57c554bd41c8584ccd715f31d1511525a4f4929312268b89883c8b70ac94731c8725a162ad97f43444ca70bd1622946289e28a5788692a2e28388692d54c564629ae64442d6724226621aa29794744753722a36d27)
(br 175
(k 7 23 0x22e03ca8a4c49290d2dd3309e1fcae88b11729c4b46044f4794cc2e95722e23a5898e0a390e4d87f4ec4f48b97525655d150988de6cc959550f255c4d93b0be46c588af2ec1fc4d8c70f62ec27a5d98a6b84f92d0bb45c3784f1572bcc38171161ec6591b25414a969170c72dc438a713e1bc3e9671168382753322a46c26cc5a5aa58588604a5a1a5e8639822545d8a50bb14a968c511d4dc8aa4e1366d8538a29172dd13)
(br 91
(k 7 22 0x9285d95a23a6291b18e4542bcd70a527cdf89e84c49e90b1f48a8c509b4949595e27c15e83a6615a3387323624a638a72f449c851132626a81aa226629616bc99a825946d8b110e4749e97118629c929bf4dc21a4947f27a51c9b93315a4c82d9530fa4e46295724219cb996728e17c9b8b110e4cd17)
(k 8 34 0x93863024a4ccc126e46c3c85d11221d7b2ae2a4bd24e1d424e4943c91d41c4896128e544868a72b48a88113b2a244c988569524dca395737e6a8434bd2624944492b1166fc5489606a9825c42885d23a22443a0e49c56b121aa4e8255272564984b454b5e49ca512730c49ca88b131c35c2b52731431ca89965786a8ad1b61ec428792a230cdf8a713a21c1966298e1cc8d93e1274b452d312724846a898a8a4dc8a860a3632d0b0ab93d26e52c8d9251fc6588714e4c818a638b11961523d8ad14e4f91314a42c4c4474c741c5d9270ad02394a2ed2718217a4d82b5271362a47f0a53146585690722a5143e8659524f8619aa24a4dd0b06f24e6b95e24235c3c91b22a29c898a50ce2ec8586ba4e26683932c78539270b127d17))))))))
(br 137
(k 8 27 0x9b16e2344f45b85691d15e1b43d0b22041b4468329162bca51395a40af4cda5504c50ea634132608a521417911d1645296e9e93b2161d45393a1593148924e24253c9e9472be14aa888b14e5ad351332c4296a79831ae5e4518484c52bcb7852ad629c589512ae57c9d90b554b08db13d26622c3396f09d2bc9a8c11222a45886293229c6b95718e4ec9391730c4cc16e9998642c6d91727654caf87911a504ab95524e98818322e5bb0a22c4e9391d9294c50ea16e4c891082106b68999ae6a428d310a5a8e57d552c236c1652716d2a4538235214d458a8a17929495)
(br 150
(br 70
(br 142
(k 7 33 0x41c5e54f34659d55352544c4b6a664ce9c52fa286d285894a14c2f48a94e26ec288da8e35c6455d2565688924e1b51712761d45e96f38a29edaa0e17a5395a35c2b44d0a7614644ac8bb45453d273525745748a91215a95ada5d45d4a39a514e27651cadaaa35c6d92b4c49a945089274998df)
(br 131
(br 134
(k 7 18 0x28c254539761761bcaf2be2622a4c704a88912e29d7528a8b85d04ccbb2c46391e42c2bc5d93e0ea4e8aa94f34a4cc8b9310d2568489a93042a445c53895514608970fe3065786532c22e999592be52caa90b2ba29ca196e2b29382ecad06f0a74ccbd0a61223284d0bb2542f49891615a6585798245cd5)
(br 78
(k 1 1 0xbd)
(br 152
(k 7 19 0x14c14a5d84517a4395511615a5393d1170de4cc4d98508a53c911ae0d521c5e9752aa164938b71365aca295e17a328aa88931c17caa9670b232c9b8290a6184229b509a5d4a28f214a45c6b8bb36a1d4ba94514e2dca315514668c8b9c530a29c399b52ba25c529270ca3e82c9551762bcda97528a588db)
(k 8 25 0xaa86b853a76bc8548af08e50c6b8518fa1495d065164ad28214a5641947d296154a0822cad17a1ae2ec29861154ab8c753d6d0d545c9994505381e53b0b22dda52b4354bb1521b6608530c214a4582a8539aa504999792f4a28165452665043995d12e32c608a52f23e85b5a528a8ba7a09b0fa9d9451341552ce5288b31c608378526a43e8910a532c14e4dd3d176bc8af12627c5b8312a2a7a5e9211b6c2815e35d4f0ca12416869554e29a52826142986126645c489451d4ba8296d483d14e5e8cb0d22a455423caf11645cbb01a4791529d82c9365683485d97a2a427d3335c5548105915232c3987d12e22ca29624a84d8af22414e304ad35219c418751ae1645d8bd112114298610fa51527))))
(k 8 33 0x13b3265bc5654b30e19425e5e8db49cb5a1a2b69889794a08b31c9385696e9b830a04ed6d31cafb0a28d3d12a2be659672b613157d371060594c4b716f49c544c113e529b52b48685e8b131a25c488c705e9510d225cb88cb434591820d4268b713a4dd451310869ae5e89d5d417a0b22b4d7434891271224ccda89f26214549cd71f5170950d71462b51719626c2bd370a289d15a8ba4e3046d9431d435c0ca32ccc94a2dc4f8db21a6d43a95a1ae5e86b8fa4dca585295e5552b04b95a504a28952562c4298c10bd1f41bd270c732c4e8b715d4350b13b0a749ca79331ae9a82b53d2b658c5d92b0b2554af89526a42c5e89794f27a57856856cad2662a44a82d0b22251735c35d431b61ae5b831ca795a45d274544ec45d272661a4a28998529272dc45a6224e4c4bb12150c2dc4c5171164852b1454f42dc4dcaf0ca25c959450bd49c4f92227a6090b3542f46b8c71964ecdf)))
(br 131
(k 8 31 0x14b2ae49cd48d72b21a423c9d0592443684a8fa29c3d97109b2ec3a917152106638934344f87f1462dc6d8cb0609570fa14c9e98314e216658a909b24e29e6b9860c6498658d72664c49398921c4f85907d2dd250c745c30cbb2942748916f1590588de2baa598e60cb387b24221c51a165fc5991d12753c53c2c53b2d623cbb0c14cc26c239961823e8a70c136c31d171521271bc484451964745896e14a1fc931271472dcaf07f0fa2bc458b327cad08701669888a4ec1a4bb28e928af11e4ccb389f0f216e3797114e45cad09f15e618568af2742445298216649c578489862244f83d95a45c5484f9964a84a8c3484d5)
(k 8 41 0xd728ab688316e05298e4344f8b72b44592b45c4d97502c4ac95742c519272fe53c9e9212b42949d0ee14a2b8810a55d449849c6f0ad0ae4344e91e58c908b694645c498392fe1fca79821629586389d20c294a90c726c0a531d172dc53a4a2162dc3488735a5945388128a24cba84113e5984e9122bc45c7d1b6052a1655c3691e1fca78b68f227ca58af0825c4a692111221c9e98612709a2cca88a324229c4795a5d815a26d4726e644c19212962cc8689311236c3e89f494b18af11630d5513b4d4182164ba8529465546ba4a50ca79671b62249ea2a11728c9e83795a26cac9211174dc4f9352962bcd50579066f82945994135c5395515226c378af13e37c6a94b12b0c30da92857c630b21ac418a345c438a91aa32e9b857966938bb29e50c9e8db25424461a6615345ca888914e3049a94321a3544d8af1334dc5d94f2961fc4a92b1be6591d)))
(br 149
(k 5 20 0x13b2e21fc4c95f49c628a32a227c6d9631be52c999212aa4749e915)
(br 109
(k 1 0 0x0)
(br 133
(k 6 18 0x1aa28c146565395142dc6396b14a30ca09452aa22c9c8952be8a893ace51c294d70a8ace52ca39554d4274b1)
(br 138
(k 7 32 0x474c512a1acbd88d2be59c56a3e05495e144328d511a5eca0a3e28c30d1d0fe1e4af94326a9d86196615e6089b14e13b47cc72ae53c59d4513d18e22cd71be15347431cd70c3514a7a6626a30d2712623a15a939551272966284f06728ca294f2dc18645d1f13d4ec4f8469a52fa6057111f504b29572725546b94f28a47521)
(k 8 28 0x5186b90e5b4c50c35048b9790c358416e62a628f8752ca1964f5450d72543c84a93d15e52c6b0474c51462bd3326c30d5511727a1174f5333546f835d3d4840f2619174ec2da62a6a26a4752716228253c989571624e447d3312a5946a862982262aa8932b40a596e9388e98651c458d7056a9a9996b16d2824f88e93b57c4745688531a22c6589a8ca13ca389f1225049e94a45d1f08b55c52d5528a9285689f2a21fc4d88d286264b88d3a664ec488494d549c4ec186aca428e8a59275345195f11d28a588af9832d632c5053b2a25284e84c98a354d28a5b1a5444a8631225645c54514a534af93b4f44f49da2e1864c4a591d15a9c824257856a9e27d6333e5bcc79432a251452d4714631cab94d2be2949d93155507))))))))))))
(br 131
(br 88
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 150
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 135
(br 144
(k 6 29 0x2e4830e657c4588125e6788f17e5cc6b8d312f544ce98d0c52ee4dd5318615930caf91f2b635c6997a26e9f830d373342f55d29a9294f2864e49489d)
(br 146
(k 8 34 0x4655d0f2644bc9752fa0bf574b99952da1295757b15269451d6f1925f4c586195e1a6ad89f8a3a5e5ccb1ace194bd09f2fa325610bf5945d55715d25e5ad5512f60c5d4c38af2c625e5caee15e66834d470a2ac85eabe2ba6b83d93f52c08f2524fc6983d2fc3586d14a1e4668ad26c574ac8a90bd25c5f46d13f254ab94b352324a6899aee264664ad19a3142f4a721c2520f2ac88f352554a69772f4d70e61ae23c3d94b27e314668732ae5785eb1627eb182f44fcc1abaa396735a1745b4b7983316978c9132314579612ca5f44fccd29a6198d54c4bc998bd29a30d311555442ae5d4bd34a604398c51aa594b795125e17a698cb4dc6783545c8c118a2954b17a0c915e678c517a9996b2be4bc294d30af1e433ccd09525e2f4c3073152604bd9632d657c479572aa1ec6196f35c4bc334c34fd2b)
(k 7 27 0x2ea326979612326187318252c9988312632c4596704f8a9254998992fc12f4fcd52b42a4d314a2bc2ba6aaa613b12951c10c44aa64acc329e52ca189113a4dc14e8ca9a14c9989f92b24c4c48b0cd20c244ad1a62a45284a95e5e85e93609f0bd256539863044c8ad12632c999291362949c8af3146b8b9)))
(br 144
(br 134
(br 105
(k 8 20 0x8115923433c771161b44b8a32162fc2fc7530a2c65c89ea8a2cc92859893093266548998de42c2a48d0bf22c15267a7a0a236852c1b52b24c3d9336945152f05526e534195810cf58c929922ca514a193d1934dd852b450ca69792a217f24d5328a4fd050c91720da829862b2224a28752ee2fc5c92b35c25e52d5510624c42d5329a30c9589b12f27ebc8bcab20fac18a28754dc2e5431554a4998618bf4f456c5553f26e4ac99943252494a293d194bd)
(br 107
(k 7 23 0x1574ac12e978c313e57c4bcac9460a927c7f15358c4bcaf4fcc18cf2160cf58c658c317e694c98971261fd2306516310b2a65444493f13e13e45aca568b290215e2b49932a5d4144c50ad48c1e4279720ad3047d14d13e5d4ae87929e5b4c18832462645c90a2ea494a914d15a314bd07915d26d2f12328d33)
(br 103
(k 7 31 0x1630b1aae544b688f25242d652ba5acaf94d15229a5c5952b226ea7839a8661426664a0a18119a565374942bc7518126e59485aaa3120ca3246050b2bd2308313a2aa56a8a13a1843993e24642c7f1236341572c62dea1aaa53482882a6614324a569921722643d8931e4af4ac20c5690a0992545c8a90af3344289f2be4589988b2565acaf9592ca30c598850ad53d2f)
(br 101
(k 7 21 0xa2846ac667cc389d0f2534bd95e116a58a9a7e4cc1bc8113f24c2c6569252665350b2da2c62a615f5f48752c858828de51452d2f096266d2899b7217c4bcaf12513a3c8266828467243b91a25eaa93e19342c999232da554a695326e1cc2aa9fb720a71bcdcade1b92b43993731a218ce25e514a58bfa7e4f454c932465b5a304fac66185486507f11a6285192a1e41647d13212f1ec858c31cc1649fb7215a1f58d0952746a4b795d104c9)
(br 65
(k 2 2 0x5396f)
(br 89
(k 6 24 0x18d256a58958ae94b5fc97aa66a45757916d54410ca9aaa12a575292b22daa284fa7a116af96b10b13e9f89593355c918c329e58c2bca70cd0e69b8b9)
(br 77
(k 7 30 0x2f45b4c919a25c216999552be514b884aa965dcb5953093494258632ae12653899a4621c43021a564589590225629c9e9531162bcb6b5e0ce1d45d4c92a42bc5196b12e22c43864a1648ca298a2a610a4593e0ae4cd7b12f24650c9f98524a654cd97531a2f4a297225661937053946b18ad)
(k 8 31 0x2694eb79550fa20a4485792a27eac8870c923ca794510a2f62f692855492aa612a3995a28c52d710a91342bc5f15524a1bca70ad4a431a9fa7a15eb69571430af2aa56a460a8a4abfa660932ae126a994d2a2334ae95e18c54c8509663cd38a90ae2ae5186f0fe5acaf8aaa5e56428ca99430c62b4cf93d2661bccc8c12a2a5842d594fd2b0af09529c0b2aa95217a9f863097b16519922de5b44b95d10a494a695113f564a29865f8186ca97e1cc56861b9225ebb81f42922c28d8d01e48b32a5f8a32f44e8288539165acc0853533414c693f15a3244e98a11a2b48529e2bc3b87f27c10512b2da4a84593e5145653f234428c32fc51452c9f14e4b8568970ea2743d1231e421648d8b186518568c317a2758d29e5c89b86489912a18a3795e14643857a7e5144294f17231a5dc5393e25d63))))))))
(br 130
(k 8 26 0xfa5c53318228cb194f18650c50d552722de4e8a6a7e52c2da5f8ca0b1a4a9994f112554518d727265892b0a29650c27d332aa4e44eaf224a29a5f92f1ae30c5bd3f2862344eb3218652c4795727e2bc18aa58da14b10ab6875272468894dc2bc3053711e6780734cc8d15e4f8c31ae48c2e82357950c50ca7a5e256c28a69794e454d3f07d4dc1654e59d274b908f9512daaaa8a0aa274a895d26627e4dd2512517432c6d31a2aab885199224a20c9b8cf214214aa9ae13a32854d3326e448aaa8a4e44e42eaf2be8234b1aa633c6192f2725f4a893f28a324aa9a617e4e4c288f1925f4c894510633ccd)
(br 92
(k 7 32 0xd714514535c2e91f29a52caf96b11758c2bccf1862d64fafa23c4cc792ca5441a6ac9652a221461a6e1372f46d09f6342f44a89f1ae30d2b0d74bc17a1812b4650bd27d7d2f24bc5492b2a29f8568fa3152509f2ba4aca514526e594918c313e53ca195d29ac293913a29646991)
(br 146
(br 155
(k 7 27 0x5ed5503a9662149f95f1822948b95312e2544f8a311e1265e95a15e2f43387f12e28cba8851866f45989529c34d9d15117427cc50549863e833c4995a5945549f12a2042e8c50fa30cce99615a51462a7a19e6682a9752ee5bca58c519a30c428bd3245546986197a3c8578599a657c9f8970d345c4f9a511e2f4518aa99666c6f4c910a30d7d)
(k 8 28 0x8b81824f4bf30e62cac96327c3295f0fe34c6351715e1e4528528d7204aa85f8a9166314648d34ac35cbd0b31a62542f48b2c6564aa88512e478628cb4fd5309f256618cf02b4aa879136a58d317a23c0e6a588532452d8b2561026b93f186a99774bc54c2bcc91464cc65883334012966568128ea1242b89f0ba448590a53043048519617e5e8c31ae2644a81666991228c3d0608d32b45e8992a24f5b90d317ad2828828c3d2544290207517a288cb29a6280a25f88f19e164d28d30cf1a6aa8c11965685697a544290c31ae27c69899196174790790991961e4428a507a1743b88591735c24c591521265993d70442c8915533c6516333545))
(br 105
(k 4 8 0x528568d745c2685517e2bead85f)
(br 153
(k 5 14 0xe66296d17aa997d32a27433cbbaca17a498d717d42c97929)
(br 103
(k 3 5 0x26c3d95e5153d)
(br 158
(k 8 25 0x694635172f26a45997126e30c12a35cc355430d2b097294918c90bf28c20c6b8fa1431641ccad32219154cd296535c0af45c398c15bcb68cb1661bd2923e5dc1956b2be0b291829caf4ac2bcc90a88c930c9d14513a518619574dcc50b38cb2bc5193f2d65dc6497d1161fc528830af35c5688f2ca57d6305397d2542fcc913a32c07a618ad104514b30cb48cbc86192b31428a2c92b2c63284194a6688b95317a15c4787314635c4fc5926e18a5f89b0c35dc58d5f27c13e2b54514a5543c95127e58cbe8c911e1512b4a787d27e23ccd0c527445d6f10610223d2b0cd4dd4b)
(k 7 33 0xcd10a6288f152204a68c3050d4b13619cc28811552bcb198a27c5553f12928c0a33142f877126ec89f2942da629861d45488f23417e468a20ca598830f235cbe89489919a186468b32ae15aa58a526e13729a6346b8cd0e66299620c47b222da4e8184658512b45987729a1a4408c112a274be8791044bc890328c31552fcc514623c5389f25252c9b8832f54516d6a4ae979)))))))))
(br 156
(br 130
(k 8 22 0x2045c92b1861725794b13d4cc698cd0bf10234c368cd09e97e2e469a5e20cb30619664e86b93b5f45fc61a8a25e9b84994f26e4f4cb18133c2fc67a4614e2fc5c84598a214669795bc54c1653d2ea52c1bd6f10a0fa2329e94b1925e57d13d19430a5cb1a27a2e4c515327a3684f4c32ea17932d4b4dc204264cb0e66683e9630c325421437aba4ec6293a38223213ab29592be5ec6b96717e34c46a7a6344659d25e4dcb88cd5151705caba27a469751360f4a294b1921b4658b30ea204328a510a6342557d19a274a9)
(k 8 30 0x6193f36a5fc1084d2b6a986193f4dc4ac6489d2de4cc514b34a42fd9d1a9102614be831a32214c6aca16627a0ea8c93f54ccd1c11532aea299d3521cc4794b03148d11e5c53d15a4a88505f9a53529eaea04aa8a6697d0da5bd190304458cb4f46686d0826287d2043149d14b040a324dd452524fc315595945957911958d1718111911a594648853349496f13a30aa2a9a14b2ae56cb7a8ad68978a18a32ae274d68a5a6e8b895a5227c29c9eac616545c2cabe8c93343a97b25259862a9a4cd6d13d058d1911a8ba8aae830cb309a52c9993f2de4ac368510ee10e4593713a15a4c8cb119535310a28ca5a4958811922623a95228a246b792915f28a4ecac97f31a5ccb39370b26b4c282d54c45cc909f53445d31119574998a92944aca29ae27e30c4ac658b354cb38d755415e4a9651362946489595a2144087d29a67830c65a2e5c8d3))
(br 134
(br 105
(k 7 22 0x232c095a324429571454945752b0ad5444bc4d0c94fc4f54d13f4a44fc9705699e2f43b88313a214518971923184d94554c234d70d71922e44e8831aa4389e8bf1655c45190511a1535b52b24c33c9e8a9a8a5d451a6215a0b94bcd72fe15e648a29021ae428b784f0ee32c9f8c924c958408bd28c4ac9d1773542e48719e858578cf27a41563)
(br 107
(k 8 24 0x3245f855c672e4a6848b4a5944d8990a9214514c125619632832a7a03c8a926255c95a166ec9f95e24cb39a5146152648a389f0865dc2bc6f153174339a50c92a44c97e1824284fa9a17e13c3057516528c3392f093214b90c91724392a12a0e6659230cb304c184313f2bc4c85c8cb24c544398a8947594e98a995e19c13c4c89f1bc24c3712f4fc3597e12611a5f89f29a60c850579266482c92f10a5182bc978971162a49529e13c5188726cad075136116534ad09b2d24a87918217e578458ad27c2bd231670812fc9304095e418126578ad2553d2f422c4c8cb0bf3043c83997220c4bc3c9750ea534498a2a7a5784a83d1061448533c2ea929812c228edc9a51722bc648652fa5a458c4d29e4ac51d511255342bc51a461968c85196f0a3304408398aa19c5e8de95a15a3685195125ec98368a315a4da5210e53c9f85952529e2bc9f2564646112330217c8c92b4f4c5)
(br 101
(br 191
(k 7 17 0x5f8a3a624bcb086d1922744f85f8a615a4c4a904d20c42c584cf2bc13b4c49baea21cc08933064144c54b2cc68c989971924649794726e54cbe96748c4c54d059c9551c9b8af0b3aeaa98ae95a27427cc18bf1722b4d51535942554d4a40b327d752d260d51)
(k 8 21 0x28c2c2b997914e5342a6b09a31a359d6d1672eaa2866a3217e3353116d2c25ecb2b3e04599e9495316627c2345f19a21ccbaee4142fd8351c2de6295e29ac081525793e1771cc9e88b33c8582c92e27ab085993d4fc31e4f94612e2bccd0cf116b78bb98f33e3352318119e19e9d93f2161f46a84092e29c6ecb313f28c48c8706713b4fc9f05bdcf2bd831bd631912e65a4a296510b4fc5691916d54c9e98115e4ecada5e17e34654cb39791755745d55119a2d29f93709d46425464a4a28a8289798a4c54727a2bcadb7219f1e41e49715e6b4c096f52c28ab2857aa64645d55b1970f25e55d16d1645154b0c558425d51079302134cd0951f43028c9aa5342ea22cca8a3aca4a83c8fa2b46a8cd4c571))
(br 95
(br 100
(k 7 20 0x4d8499751cc3a82ea4a9464684a8ca27a828c512f2f44c84d09d946c383983db0e5d49f15d09518cc084a89a4144c8ad07d304498bd2cc15c5d4b333224c278a70b2264c385519e194268599691324f8bd1e43169da7e0c0a7e518913342cc5690e0612f452c3c8a9494af)
(br 149
(k 6 14 0xc3aca2d29489497154442dc30a6aa2d68b895729a52ca8aba2ca9f8a6860ad21e58118760c9e81cc61d512d24f90b0930dd5313d18754c9fa0a17754c234c520a4fcaf)
(br 163
(k 8 23 0x22c18d052d21645691911a13121c4284d28652cbb822cad18c0784b93633c4996d2542da214a592a24d970458ce11a5494b1262a25684f3063a29d97209b25cc108b03e97a264b319a3c8298930ea2f8458630ce33c3787929c10a5749b05c9169f85f12924c67d4b27665c2647914b2cc9f0cba162ae9188103395165d3b2ca2524882e50b4fc42c9313f2764f89295a518598c114e0a926c4293e1723043e8c5166458cd0928f26a83549f24c11633891aa25681e49f24413c318792ae4c4b294606731429cb91464c463cc10ca2cc5dcad1614ec234a94a473)
(k 8 27 0x672e250d2f17a29c5956d5144bd4b16715a5a46093f15e574dbaa65e42fe979772764fc3e9432ba54c6aac22cad4821697a8acd89d8ad4f4ab8b0a9a216a8827d2f232544cf96603715e2cc3a8198f68586aa769884bc8b26c2b42bc2fa162a2a989b24c54c1e45999b2864fc5190b2a6b0830545276ae845a52544a689a18a515230892c20de1cd7f12648c2cd5314e31e18259a7a5e4465a92ae534a882cd534a44f4a19192b453459a7e4882b4c38e610e459572a260c499c716167c5783ca1628a918651792452504395a334cd8992c2214cf))))
(k 8 23 0x9e84589d0c21542e8650da1d43b25787b2e44c9ad0fa12a2e4851aa3c851cb192b1e4308992cc2bc2699a2a4568a88459a54945484d28a29a4f93d13d15d5352b0338854ac6686e2a20c14ad3d1e43042b5714640caa293d4bd810b195a26c538a88f62143c8a38b327c4184d98214e28e5988315a3385ca563184a8b30c21665486d0ea7642bccd04ab86568a6b3212f1cc6693715a50ca796d2d20e6335652c2c099229e4bc5994d2a23542cd470af2a45f412aa3ad24c432854ac2192b29372a2534730a88e658cb386a93e22c7910a4ad29)))))
(br 149
(k 7 28 0xd285dc4f89527e274b915e264608609aa4f427d37414a888d0cf3243985799a28c3345750511a534c18af2fc2fcbd0cf12a28c398bf11a2e46a95a5a41ccc50b91023144f8bd35c27c22c19c9f2a261cc096915218213ec3969414a38c8a521aa1b8929ae15a5784997a5f9630bd34c66aa60b90ad51c645532a22ba6a8cf19a4dd2518a234b4a1619a35531)
(br 103
(k 1 0 0x0)
(br 159
(k 8 26 0x15d19111f2c69e89e9ae324a3aa627ad385c95e1472fd9b08fa7aac98f2ce13e54cbe8d52ca4c4b18ba93d32c35d6719292864ade17e494a395209f2fc6f08fa7a12e354bf1ec1ae929462525d4a2a9a05f8c91664f8b392654cc8a4a5c4b493113a0d72f46295d5d4a8892a9a5653b16913d0bd4949334c192929193340bf6052523e82835c5f93e21c18a4f5912de61c488a90ca2b52519a102b4821d3d4144149e8f617f0ca63d812a65e4629952de62c4e8d519a5c4b484ea7a8c8929929785854509f4c50b)
(br 107
(k 6 17 0x2b4a784b1522349e88315e0671952306724c4bc6f097a4a28a3798217e2b84090a2b24f54d13e1261e45294f11a18a9789f1065c4b9)
(br 177
(k 5 22 0x10508707927d1f0ee61cab8a70f624a414919c73365788b1252a45e96615e39aa6214669471465bc3790b)
(k 8 29 0x276be9291364c4ad0f2bf96920a4642daa28bcaba1b4ba96118a2946689d51c5b51f1724dc4187714e53c5148c93117f414a396124a65817e304c593b252929311cc19a3995a5845285f98a1dc9b94f23e29cc90cb1921e44889312a4142fc6513634c4089f172274af12313e122324294c519a53d7113a2ba6a93724a24d3d09891905fa32a394f2b6244b09aa3049b9591460a38f2cc842aea0f2488a308720451c6530e09b14a245191464a43293732224cb797d0ee17cd31820d34bcbb97d1bc8fa4a0a997e6aae21a651cba9715344e85f8652bc17e27d531021953d13d20c464cd069a526497a17127c3b89315e2e42fd251924dc5394f0ba88533a56cb990b2ee6ac3544ec458c8aea92943262a397115d4f45c45506e2b41658717134cbf19a17e6494f14526e2745c8a521627caf2f59b))))))))))
(k 1 0 0x0))))))))
(br 111
(br 137
(br 95
(br 89
(br 109
(k 7 28 0xde4c82c8ea2543144a8ba58426448a6e2245d8619520752445704112a0249264e8b2578868be11e2824e85f0ba45c8c90a10a266214d593926e5748c86709a244750b60fc2485f0c220c9685d12a1dc8b88f1122bc730850ea1e42dc998954fc45caf13f23c498770934dc254890c26a8e1)
(br 97
(k 8 21 0x1163e8a20ce5885c4914144acaa95212a4c81f5534c42744cafa3341ec95895a4e45c3b85b0965e8515554742dc4c8a908b2f4555450c2254194910ae1ec4748f1555dc28232a2e2a6828958ba6284785892a28a488a923205d31422c7d2740ca3e8a225a5552b4e427223c3f8831164e87b05924c5795d07f1171e40f6958ae22c95117184d5048aaa17a9889928a9a8989ae13629e4fc4e52726a254b492f24c22d2d30625a9583f8ce27e1f4a89170bd254d7096b06549971170a29988b96b09148c4d8d747d0d)
(br 91
(k 8 27 0x2be1d415b122084a89332ca3a89589b18a2a6488a24e81f4512c259499a8ab88b889b4140fa4b4acae25049b96d0ea0fa2451910635d1707333415d851531ec1aa24cc38b222c4ac9d2142e2628c21aa1713548e8fa1ec7913929625c42917256274b104ac4593ab893212b1144896120a44848c9d1465148f8a99220caad8930be1ec1e4cd1321266b97a23e4aca987f10a0b11f48b2661ec1d4891ae548d584c8cd23a5d43c94b2562f465079354a8aba4d41f45144c87f04152d5510a0fa6684c9124cc54819a7215c1f44e88b096958488cd2e2114398931361347b05f13a264244892f44ac9791f26666c4cc8faf619a3d9ae0e6244a58959361ec9199114b4b4c50bd3550d)
(br 112
(k 4 8 0x56cbd1322555511e1329c8bb)
(br 76
(k 5 12 0x2744a9622bc45c8f18e1944483d89a86528a4595b23a244999ae1762bc3288948c6289b)
(k 8 29 0x17656c578791cca59752ca2a44e9a326a22c4284286713a45ca58cd15e20c518a917626c6f0a21362582746f12252c890b112452cc508b194116514a58972c4578911172ec2f46348c26c5d84ea2e8282c4950fa3349f8a9aaa314288af0af28c548f626a13a514a887726645c2b94b122464bd1764982824f4952a68b97128a474be8650893149a9552624789598e0ce2b61fd2310612d27e5149545ca591d06715e5d84b03e8964e88b9162fa4782bc950f62481162c93a2889587d1621442588507d18c6104a92f5d43b87f1061bcd69850792f44598723a4fc2588f08b274890b6a4e4d84a8af27e474428a993a2c49a8bd09657c2b9230be22c418771531f493027a9c9692be4d4419532624a9231642889b23a24c3099a6a88b835c931352624e4950965141ec57d3128a4888baa247cbd0751892544295d28a6444196927a3149c99a0bea584993625e4e88f87b2620e648a461365d8308fa2a50d))))))
(br 145
(br 134
(k 8 29 0x27a0ea08b21d0b1461f45c8938a32442165ea961b72dcab971189515510499224bc9f99512e29c3198310e2a53d5540892f54512a2a4668af26469c2dd0b4ac13a459271064fc85afe16e216177554628af2f62553d24424eaaa5e45c968b2a56618a984992f2ca54d5524e5ad37053a561d45e8ab95e6a8958baa969881169f9652ee1fc3b93127a54ccf89fa3e5b99724e57c9b86318e10c398af14e2546a8ce2e24accb17714e7088b9311c2544bb08b0af13a29c24c4b8af14e594a596b2164583b852a28228c20a2208498af1d428a539761e42c225d452444b44d0a707d22c5d8af22418cd508b91625c2f83dae218c398968ea384a319a11215ec498a0772bc4e8910aa334bc8c51764c89788f99734621c4188b9762beb084b88b14e6594b514ab83aa5a548348e119a6382e28f9372d652c224910e621d452f4c9)
(br 139
(k 8 25 0x4e44ac9c89f98624cbf92a27a3b83b99227a4489f85d9aaae81d4932ba192a294b1aa2e40b245946186418990592442e4bb0b72244e40aa3d97630c4c92a13d1866348b2ca56ca5899256c585189617612c6697512e28c3a905192658fa04692a5741cc6ab1a5d53d47c1f45c88f8c951420c7b0419724b8cd08f9865783293216e2e4732322ed710850ca2dc324a30fe52c2b83d0761ec22c752562e44c84b1063543b8c613d1921ecada8a214b28751122548c92b176548c588c992638325392562ec2b88705f12a274c312e1162dc9313228a6443d9592a46398a13f1ec4e95b2ea2eaa092d26e22ca295912d584bd)
(br 149
(k 6 15 0xd513236e5198b21654cb785e96b0fe9b8618ae60c354859761514dcab8971cc2dc1ccc917a1ecab8b129c2729b99617242cc7)
(k 8 30 0x10e16e8e9191222bc5398319a1723e95f1620a921c950ea4dc82a7e2244c979262354ad84492638447c968274954c4d29190af5148289905792a13a4883b09a0a32547326e31c7084a86530c4fc4b091116214328af14e11641825c91106618aeaae1063193718e5caaa296c68aa89895128a5cd0b2d65649c97923217c3987514b11630c4c8af0e61d55d1268e820c2dc1eca314e66c9792d0c65caaa124244731852629c85ca32172172aa95d12c254515531d40b252c1a8550de4b4ab96b0b754c9885f5543a8731268e8194859972e65853f0e65dcab92729e4bc9c8611261d42c83a92a264c75c415324d312322446a89d08b2e4892f41c227ebd8851322bc4e94b2a44a96b139354588932fe56d3d04643d8a34fca918e224c90b912a5e44490510e24c988e132c262588b92ec0bd42c53c3d986a286306512c27eab9160f65b8448e617a4a8328ae16e6a84594e16e9b85198e2ecc5))))
(br 152
(br 109
(k 7 24 0x2a5550ea4d9990d2244b79690e632a13aaa8a72de439751762aa578555531761a46187334eb996b09a899554a98c721a3552f256132998aaafa384145144be8af21654cae8ca20c498a71aa23c3d8951122ec384a90b71522bc708735555f1572be13abb91d2825f4a99bd03a5541d48f18e9685b85d8952643a89a8be35537)
(br 133
(k 8 27 0xbd49c449ab2b622cb4aaa4745d9752de4e4969592662a625c5b8791364745d9612ea63c4596f52c2e49a8aa822d552e44495b2f4999792b22aab0854ad2186a08930832643a84196f122504ada8a9f85c9531160bd2e4b725e4cd2b05e95e4fd5d02c89123a5e92b0ea35c8f18b15e4cc6284596e16e3b84d90e1f4449aa2a617a9f89fa9630c97a1a116172518cb17626cc707b1522544b85e8ba1f40bd52ca29912d2b88a92b24fd0d09d15e4c86baba10e448164bd2a635d2b1962ed5f0aaa7e70817c25da725a4a95f1524cc2e91d0bd4e425c4da562645b8958fa31cb1)
(k 8 25 0x314434a32b64f43e935024d0d15265c28d335c452d1f26e2b225aa99454e4a0867c931064d55b0ce17a2a4d71772f28e84cc7b2aa56d2b2dc224951362c45d854c4897a2744c8dc96e4745c8244aa97a504258d71365193d15b2c41ec28cb74ac26ca90b12565d85b849922868aba6e47d2f1962de254458428bd2e4be9610bd0ba5f47b18513f2a54508e98554c4c867136478a99770f66a85e89cae252c2f4abaa65148fad632c0a222cb921c4fc4cc6aa565145f0b711617c5c4cb4d415352d3f434c3024cbd4bc6a8bb31c2ec6b8a923e4b49994b2722f4e1)))
(br 159
(br 47
(k 8 23 0x9a84b44892a26470aaa4cc4e5170d512c2a4670d51d44bc85a561864bcc29351266484e96e4741228b98526629cb495d2c21364a92b1772dc4ad1d09b5bc54945464112aa8e11aa4ac5e91d1944f4d70324339864e9330a91ec2d84e9aa13a45c6a94628a4d88ba9629c29cb73142d29792d0870a362cbd8e112f2f43853555425c8b085a5a41857470a5e5844392224e6585493919a32c498e127a2445195152c3251712709322cd718312d42d2b0a31c2539334344e42454b14e4746a89b2de4cc2b92b12a9b89586a9362c4708d710629cc70c504398a6a83aa6e1225b86a88911a28862a2e18a4c85398e384db)
(br 75
(k 8 35 0x45823e64af64bcc997326666ca58d7256184488b94345184880b6aa891192504a32144689913a2bc3a88713324c2bcc51ae2969b8bdaae4644e51710b23c55c892f425664a7a17246420c9d31c6585194e0cd28c28cb90ea17228cbd23219a628cb2ae21ca904887b28c8b92a18e1265ea0a2164d86392b17a55c54917126464b10b906289d2a42e48713323e4b4a597a3254f14b27a2e85ca5e1323e8a797d464144cb0c92328b8bc835c952562348e9724f4548670ee1323e9194e452c19d2d12d42c979331ae4ad0d09113a4e4478d7414c307526623ce102295d1324d44bc75126a289114523c34826e2c955275792b2152234950af1365385498e384db)
(br 61
(k 8 32 0x16e061aaa588af1ae45c8f0aa8a21e4968650fa1a4ab86311635c334a892a19c4384191a23c186aa9622bc5389b1965c82a6aa95f25e55c6b88f2f51d05e9722544c91215223c5b9790ce26c538aa90b474488953142e4e108f0a911e2dcc51222c44497926a6485b8254a32f4b785c9862643a8d718a9584a95532e316c19450b95f43a90514e314b78c91268c8458538af194db08586332e5bc9991f05e1749c8611861d43288d11608e4a8c528c4e5170ce55c30c8f10e2c42549313610a6d84a88b17a539aa2165bc9999725a5a43487d12b57c64851932254578cb0ce60c265770a296e539570bd21c21c9b12d2f632c4b54b256618498c335c10e648d73842ae9c95f45d0d)
(k 7 23 0xb74acad9773062e4578a709621629c8b0752a48285797a15eab86f0bb96e42c9b18e10b2bc5490e21670860cad96e2544389308731c24cbd23a35c828a90a33852f0b717a2548c88d10e1bc2b8c713a2e4548518c620ccd8d52fe8b84999614e2dc43843a3a45c9593308523cdb))))
(br 75
(br 187
(k 7 23 0x9a9924dc5c8890c91865e85e9752343c95d0a92166b88689d264164c708b13a2f47510b13530cad9412324dcaf90512a338a708b8752548c8c92c42e44a8890ea29c9b91918e6583c8658ee4888f95726e57c4c94b1968e8859c223228cae864a1a35c618e11624984dd0d23e4cc3995b14626c22cc51720b92f51d122464b71550af96e9a89318a1742748526e2347083193257416491192155274a90ee254274c711e45cdb)
(k 8 29 0x11a86965199114619852a647c2087d06584d1d43295209b95f4343c91d23e23aaa93a0ea648868a923a4696e0ea8c85487531411e858ee16b55c438db28a44861aba18666816e86916011434a926436c36d372142a28694634e45c2a4db0ce35caf86d90e4dc3a92a0ba1b66494e1b6639051c2117464b10aaa5e4dc8b8b71629a83149a91f2aa1724688730c2d87b0af8b2588a710b19c3a89105e919544a31355142749909935c828c908726c28c730bd153274930953841554ac8b05945c45c732661169a91f2dc45c2c48b1322a65e85b0563844d90b23c3845896d2665bcab91718a2aa4ac5e8c530c22c892322164d8a307b23ca915509d23cb284791a2445455328a2e26288536d5b))
(k 8 34 0x54cb088545cba8af0ce5544381cae220c9c8751ae14445c6519a0bb2bc3349c93d28c8f8752aa19c554913544d5050d742c464930d526c5385c83e8d71268b91f27226cb71c20a26484a93221630c8b95222e26c4c88f15229cc5030c9530e9a8d50f22bccb87d18a464539575bc1ae8ba8a0959722c826895244b689c8e61724785c90624c2dc75095514b08478d546423cc90a345c2bcd72f429e4d85b9526d83e818c3a91631c4c88d10d45ca08852a26482bd174f422c2726487b1264d8af28249c18e85a5656c4391731416e4d85d8ee32c519195dc56d051512b66d86daba18a4886d8c72a247c6b98520a42c8b8af2540fab490510e23c6395221636c8e92b1460babb8b491a31c1cc4aa2e32c828991223549d05ba5626c4390b2e429c8f91716e5845489d1724acab97a38489))))))
(br 130
(br 98
(br 139
(k 8 24 0x2f46191e2745984789d24417a4097606f1022ecc4aa22ee13a91ade5945657d08f4fc5cc414e415c2ec0ae9c8bb4f4a51774bc2f49c8a93224f4652ca9b8528549862bc448cb1ae11e5d8a61714f4c287523e56cb68a5a6e4b85e8528af2aec28cb17630cb88a93220a54dc618990d62a454c9bade9e99225a2da2da52a6ea08b289d2825b84e42cc8129491971296594ac95713a25c2f87515258c2049511e1ac418b997a2ecc703d92f544544b716730ca584eaca17a30c408b732a614a58bb56c548a8a7a27ea085e98e8c89e94b27e5044cc93923166ad85d8832ee61448aca27a96854923324d5)
(k 8 32 0x30a9c95510626421c15748d8518653cb792f19abc93b11e18424c979ae0870fe9c9461ec3e84a9122da3a8918c320c35c8106b94a4c8af0b32a44f55b16324404f1bcb32825a4b995b10e1ecbb05155553026c6f26e59d531462bcab8a72762dc438510f6244329aa18118520c488872ce4ecb692f2aa23ead8979371326b8ad92353ca0aa6464bd01a52316e504b285b9369b8872765bc26c8f25e30c4642453d2aa5645987d2766a81bc9132a52c1bd3b13613930c670916a43486189ba7aac89906f2dc4dc650892949d0b7893294979652b22a4a09192aa2646a84197a25e4646731c23c639371462dc4a93d35c2aa6a8d70d2744669a914a3aa7e04e4a94fd552ea464465510e6246bc96d2d25944fc3ea5a07d2745e8b72fa5b4b487313f5449cae225e56cbb89916e274892ce354c9))
(br 100
(k 6 28 0x16135c7d25e56cbb8bb0e648c6789710a9e88917a2dc5189916227a4e89b0cb28a634ab94f2b65d4b496530a20c5e92d2a4aa8a72ce4d46a8c7)
(br 140
(k 8 29 0x33ca593324e57ca796315f09d1761515acad93b0952ecbd0c612a3a89d96e1765949315207d4e4489620832f46512e16265857951335172f612a638c32cc5757f0b30fa5845eae216653859aaa22e6b8448aa94f27a2a24ec3a8cd296354b1a4649c275391ae1ae9b9661ae20c9c93729c29cc712f5bd3f1630b34e4be9612de1ae58d4515b29c51555117266ae85b8d731c56d3b59c276599632ca5ac9784d146224678b10fa06d4fd710cf2bc56c592665744688317629c9b)
(k 8 39 0x23e136618c70cf5e41055114f26433cb114532c5d9665bc2a8679c235c20c2c8a9276244518af176166224638d71866584a9c22dc26e4a85983124ecc70ba2349522c31ca310e1ec3b9572b66b8a90c657c4188f12e4cc5786b92233c31d630b30f64ccb70e611a0b320c3d8924ccbb16227227618545d513265c49991f29657c9529e51452c99aba58c2ed2318633c9a9960792661dc5b96632c9b2941669c8cb1224d45d88316e53825ccb022c65a8a56c6511e6b85bac616eaa8911392a423c45c978d72c655ca52ba5c45b97612219c4b9712ba1764788333c1669f9361322c4a708b97635c4d8a71cc7d0cf0a535c2a4c314e4d42ecb118e428bb8cf2b620c4893f11727212a22c4c94129e57c3b9062c43784192e122c9863ac62c2664b70cf4dc2453527632cb308318e5393a06190631cb31764ec5b8b111a244d54f45144895125e14c3b97329e2b28f8b11461544e4a71aa5bcbd))))
(br 100
(br 109
(k 7 28 0x14e1965785389a92e1a40fa274a710621ca90a293a6284bd4510e314b98830f22f83e91d1b42a45786f0f226c3aa6e3845143a99a12e14ea29730de4dc1f8831c245c3a8ae9f89b84686d10e3291709a25c208771061e4194cb09b315850c51362bc9909b56c4fc5105146511e45c4393509a5499e196a98314a989925cc309d1cc614890448992ee5392b2664d4ad8c34346381b4af2ee31c8b8510ea1e4619aa18a428bb)
(br 99
(k 5 15 0x1264ec4788322e54c85841986274528bb16e2c467923)
(br 98
(br 94
(k 7 20 0x45c9184583695e49c3a8852a64988f0a342c28c731172dc1cc3d8b7194464d709714b2dc6b8a605928c2bc974ac1b4a708f2a65d84c8b694523e20c8e82b922579770930919262ec4896e3988e91e2742e91214629ca5891a1a1264e94125a2a42b8868a645c13a9f8971121cd1911d0f64790e30a1ec4dc9694b54c8b8479175cc28d2b08594645c8309929c224bb13f504a5)
(br 84
(k 7 21 0x7b29c5543488ea323220876447b2be5045051924610e2b84392f49d451ae3224f4c289910e28a8c8fa28a48a7e1331ae28c9589b23a4b4a089d4fc4393924e5284fc591b40849717714632252c4d93324d37099b2227e504645552da9d89dabe4f4a993723c4b40fa0fa658bb0bb56ca505325c368b895b48d3d1412e24dcc889125a4e51912326e4e52b13960517020c4394b136c888f1160945389d09b1a416581514369c11224e50d)
(k 8 31 0x2bc47ccb10613a6194f23217caa86b0a52244c89b10b1cc438ad93713745cb711716e6a857afa1aa04d94a2646f2b655435a5623cbb13d5142bc0da1ac6b96511e194410d24f42885508b4fc4896b09152ca29261124d8b489b15e3184888b30c4fccb0368ea244bb3220452dc0e91732a21c618910be4ca1a22e29457c2dc3f1326443796b43456d7113a30c45c87216518850b70ea1514ac1ae8b92b4dc9797d12b50425d19137554615691854744ec8b9d12a621c4b93737a1d456cbe91d5b43e8a54b4276528b71361ccb489d282a29162c85b94e0421044888b14a2648f86a8b22148c89b0b7224a28f613f2442744dca28b211f5150d132146a585294e21a3688684894e4ec8caee13a2bcab8a726e4745293913b2726a9510fad1845ca32140cb0ea265bd10a8b88908b8cac294f1bd434d1aa626e2455522d23)))
(br 106
(k 1 0 0x0)
(br 94
(k 5 15 0x12e9a8911065145544c8a71164bcb98972d62a495ab614e2bd1909a294d7)
(k 8 32 0x1334fc48c58422e328971c223ca94fc208aa93f4ac2a4a7b8214abc951045a3e1164988754c2a415caf0e621c498a72a2c280c436e3e8918b23b87912227a369392bc1a40fa5cc632a61d4998a312e0ca488c31262741f59530a0fa67a8a4ac9c92d2a50d08d08d16f5546507521c4b89119e1043996546412322c4993b10e1b47d0aa4645186b14e1044797614e2743e89a0fa4ac5848f86b2725044888a59c268752aa5885292b2aa449960234652565797714e6582c8cd13a548b72b62645da6a20c4285784b88595e45854a7221c5dd1702b99612609345c8b2761dc959412bc66a7a21425e868a50b25044287730c1643287b186264438414d430c3a8a522e5188694e07d56c549452a64dc4888b8a70ea4592b276112858449461464296e13b2a4958aa8da25c978c30f61f439a326b84ed3d09d06501999e8695228c5d8b110e30c4691d276658cd10d4ac2a8a511213d4fd192b62149b))))))
(br 140
(br 65
(br 109
(k 6 21 0x13f08157cbe96132a5c42cc8f0c53541ed6f0e626c3154f0c531c314871392568b8c316f56c244bb09133c4488d)
(br 77
(k 3 6 0x56cc327e33c53875)
(br 103
(k 6 19 0xaa9271221dc8b96508bace544a79612be5554b16e4dcb30b917a5d84a89d2c25fcadad6172668a5a3a1412be599712ea15b49d5523a1dc438b70bd1d4499652deae85049d31c2549714b13f2aa5e8c72ca154a7)
(br 97
(k 8 21 0x4eaca5c82e4b331c6509a1663e85549d16458446902117504b288ba46a282aa95b0631c4593118c4c4378c721c1ec5503188b2cc5e93329624622d170f621c469313542565985992e1224588d0d61ec9888723c12b45c458938de598a92aa1666389f86f2d2319310ee16618c3494f25c4392a1272e4b48599aa2a415d230bea728b89592e1aaa58c19175142b65484e97a4389596e306b298a2625d85d9ae2ce52cab8d55ac256256b0a2e53cb282cad62dc5858f0de22e318bb10e23caf)
(br 70
(k 1 1 0x123)
(br 107
(k 2 3 0x1662dd17)
(br 174
(k 6 17 0x19a5c8262919712e4505452f45148b12b1a42cc730b92a28e845cb35942cc5394123ab589890e17a5d891ade1726388f)
(br 67
(k 5 11 0x12305b93d18e6285e9768b83d94e1764a9690a34c445d67)
(br 99
(k 4 9 0xb885ca2e63cb388f13a254538bd)
(br 181
(k 5 19 0x15709c9792565996f2ca5444cd5b27a8b891a4e22e338cd12325caa8a894e5a498893)
(k 8 30 0x4888b0c50c52bc5052b11d224514628ae5bc5156104593112e55545254b88274c512a122518551ecbd0b359417aaf94e1a42047d0bd0d224656d412e2668ad91e08baca19c3f8892cc3b8cd08125c478a723a2742a8850a78f605111d2f4b712e514b311e274199b72ce06c2ca95a2e5ed5f1171b429c4095216ec782b65e8f6be88b837acac183b92a0ee0795943d9662be6685507b214c186d11e2558912317445c690b30d212e628bd12a4c48b2e418a4091d12a29c478b72ec2be9596532a28c2f4254bb0e62a41162bc4cc952ccb90b307d4ac919852e24e4a327a18a4cd3f2d28b827eaf9722ca2143487927a8b84d0ea12c2c86d0be0f2398c50791f41e4af31e2ecb702dd2b05ba7e5eabe5389f8b717a07d2cd170b323cb882e47b1162a49592a1763a86919ac1848cb724cd501729596e45c2d9450fa16e6a87b11e2744ccaf07d1aa5388e9260d6bd96622c63)))))))))))
(br 60
(k 8 38 0x5b85389b96631c5bc146a893311222c8511e30cad9721ae5784089a137214592f42cc510a31a430c5d1361663385c8da1f419c8d0bd05c97a2052b0fa7044693a2da4a89585997a488958b89228b84a85117ad288e94f2b64f44a917332134be825ade23a6387f11617c438429362246b86b94e24c2e8af0d71642e46b89b1121748f0fa1b59504c45397224c8b85f2f44a86d11226c5505992a474a093d1ae668254b95d40ce1555514e174ca99e15523a0d4209633a2694b695d1124ac66847b2a2146b966234b79371d42aa5992b32c1942dc4e97205718623a639721d4448a721449aca10a0b65987b19a33c8b8350be1343f88708522c4788d13a2bc368a71261646589592226c3a9620ce47416e05a1f44092f26eb6889246194c2a5647406a8e9554fc474aa9721862e43a8cf254474c7095334b311d13652c9d9612b62543e9264f4d50d518e244db)
(br 106
(k 5 24 0x3d8a71864bc3486d246124bc9762dcbb8bd27e1724d8cd0b25a42f8931462743a8c7)
(br 75
(br 109
(k 6 15 0xcb040a8a5989b93658443833467116584b719e1222a44d97725e6184a98e10226c638598ba0d4ae88f2de584b690a152578668d212a4488d)
(k 8 34 0x17a428430c21a44d88928c4088f0b21d43e86d0c52544e88b0ce25e1334ac2a255c9d96d23a52d2b4dc5955b2dcaa8b2aba1724757d0733342145d11e1224a8204c5276214b689511e654ba9712ba5547502b97ab08a58bd514b315d17a5c43485b10222c5187324c2f4275450fa2544d88f2a40ad9264bc8b96623cbd2ca2543495e1665385e85e8a72e42986715e2744589f9261dc478f60b92f43988b13a26c3498e23a2a427e2743a8810e616c4584b0f659cc52f48704ac732542442568b85b09659833a8a4743488e98e22e459721d41d4cd13621c3d85c96e136268af0b929c4996209328a5bd3b35c35c5b91a32c58469c4b54f2c248d510b932c315391260c519c958592744fcb0aaa1512ba5aca5a3aa28548b325e23c429ae2ba5153d08e8b2102214988ae35cc70be90a1224a8c55e432c4cd2b11d25663aca15e5c45e8c512a164be9392aa5155b30c28a9f85c9223345e8a31261d4cf))
(k 7 26 0x6185548b176675230cd24c3993704389323a4cc589862049d18e13f2e46d0998b22f85895e0d65e82f86d0ca2148f1171522f422d8b56c45c58946246bc845ace2564d82c89529c4e46184719a4dc3a8a335c48c2e49195f15e4cc2b93713624c36a7e1645e8a70be1d46396e2f20d24a8b718e594adad208b8bd2dcd72461544e89519644819aa288529cdb)))))
(br 145
(br 65
(br 98
(k 8 22 0x5284587307e1d4288428d65980a8d219a6386310e25614e45976091165410c724c2447b0751262946d051a5685866c6389728c4986310e204890a992b4dc47c970214652e439891155272544ada565644496e11f1ec9b8960e6194bc95b2fa25c8694e0b72ecc70892561763d95b28a8b88705c96616ea988718e5cc3d8c60b72244388519731c8b973137294931311374ac63887216204ce94f28a24eaa831d794fc4fc63504bd08b21a0b728c8b89336a1eca09312aa18cab8a72f4428c714c2742448fa1a1a4528bb2de25a4a8a08da21a5495526230a45ca792b12aab82886d14c47c45c592042e64ad172f44fc57a4e0a212e5e92b1164b4939550d65c85e8b308e4ac4a88b27a3785b90d14b2aaa78bb21cc31392964b442c8fa7e26eab85991218c1fc288ae17625659b06262564244894344fc9691f296254a0a7a32e2569e93930a282be87d28a8b8ad8318bd4aca70b70a316e8b8a631cd5)
(br 92
(br 134
(k 7 20 0x2a25e88125a2be24e31cb293f28c5985453f1142f5370b74f55504e9864689f93d18e23454b062ca5151707b16e3184690e1552f42f57d26e334458790c64f43488d10e4a8cf1761127085953f2f22aa30c2a5174f44885bab22549b93115555cd5)
(br 139
(k 7 26 0x30e5ecc199723e5bc939572b24dc9f96328a26e2a44096b30a9c85b98e2964683393a2bc2562cc8b10e5d85b99e23e26ebcb2616630a61965544244a8861a5a25ab18f223e12d5447b0722449b96b04096e9584b0ae21c5d9460bca969695b28a47cbd12d0b34e45d97119e234274c30a65157d)
(k 8 30 0x22c512b659862c8b1b9059abe51881144294a90a506c22ca70da9586ab065b86a8f62962ccc313f10c2e21e52b5843543229e8a2154cd0a927446830d712628584683c9868f85987b21419c950c321c5bccd8519aa4745749ca3e12e6188d13949c5448ea9e0de47cb1893aba5bc8e9372a2a289697d16e43849cb72a25e4358c327255c8fa160ae9021dc488851121b452885a3e5b885abe23ec185d02396e5989511f2a254c9387b1bc25d6f0b3102174258652c222c6a94529c4684b90e2f2618cd4fcbd06f0cd1441448d10e29cc198e2e242c599761862744a90b17667812e5993715254cbd1aa16e29cb88972942cc9d0d52543545395e296678a9a4e31c4388d18c54ce1)))
(k 8 23 0x86825456d312726a8a88a8a5655d3709552c2dd4f13d2aa4dd4514549c0892f54526e8f85e9861126781166a94a1f4a293745c1262f48f917515711272044e4aa92b1461ccbd9630ee57c4495724e4dcbe8751c22f44dc45a624e89587b3062f48f85ea96334538cf4fc272554499632542f98314e2042886313a1cc6784b16e12a5d8e131c07d264c30bd13a4886184896e668329521161226192b1524f44c98925454c668ea186638a5861a7a6a83d8731262045498913212cb28d52243545797638427a6a89d26230ccf434b3)))
(br 70
(k 8 37 0x1164a8c61dd2b0f60ee18e584a9937614a298b10e2562985d95e204b2a2e4742f8851172445b96218e39858a1633422c971712744ac5c8852a41dc459aa0554b710e859723289314611716f2a645ca92e4554d504a95b282544a28b224c4082dcb92a445d611452a232c910b7554978a323ac58244a9196438548a512a638af30c354890584955540ae21cb14f4ae8652e22245b94e1aa2e21dc3589530c638cb0ae18c578a30ca24c538892be8685d9c226412e2aa3b9861548b92b21a29c4b56108b3544c8af16e1cc518930be2244a8bb2f42c475)
(br 92
(k 8 35 0x650529462049889d12a27e6188528a574b0828c53554a788b2be2c91f11212b17a2c8ee33c2545b8cf1ac17a9594e05d4ac4488528a254aa9772ca16c318770d61cc588cf5fc1394fca28b233ccb15e1864c4708ce0ce0bd5453f24415e22e30c914fc258c72a618a2189d15522c3152d0c74c428d4f2c222433afa0af2f46186725a86825629d512625e88727a2bc678b103ba5661917196256b290d0b7214196958b715e1cd7f0b719c638f20790bd55551053124a98a92fa3345b88730657c30d3b0bd18c1e4730651ec30c8b1622bc1022a47b29c2a4cf08521672c628a719a4c45bc9892d3325952b0a21f44e85d15e2c43688719e358959968e92e08b0b632c9588ea7612229654d1d0854acbd0630671456509597a4a85ea1a0fe2768f85730c16eb2861a8a25458a2e2561946196529e32e53c3596e47c6585b11623a2584b4aaa564e53d14e0ba5798a384970f6354678a52ccb18bb)
(br 89
(br 93
(k 2 2 0x54537)
(br 55
(k 6 21 0x2545baaa2742aa4492b3144993d0c31f43586293231c658b11c24b83988b1c230c274af1aa23e8e93721a49d310ce13925ccd03a92e3548e8f2272b18a5)
(k 8 29 0x6294533262c9f9790972749b94f10a07d122628c34ac54c9b89d132be8751852f4678b114a2563c8274104b70bd4ac548cb1c21dc15c6525c3d8672ba2566187919e2c5550bd102264498a519e2c43c818c972ba274a99275549515535438430c9531c1863288512a5143a8bd13d22c318a70b724c1d85b9551ac6589e9c215e4ac3e8c34b43d8cf1aa86856d2b1220b26683e8f2214398630f61d4448868930f65e8d514a33c588962aa22e9594526e5043d8b127a33c6a8a55842822b29c8c293955418a2c83c9229e8958c35942f56115b23e4a85e96238497095955434a08a512a33c6a8b124e33afe1534ac2c53d28227a978c714a3544f54504492e2c4d58d52fa4b454d2b4e4122a9a3e2a69b9274c44345e8cd19eb1855cc527e5149d8cb29625e296a289ba5632d550c531c1cd5d0ee2c51d)))
(k 7 30 0x8b93f2560f4488638af13a5cc3d83d94a2543988b1224acbd0614409174fcbc95329656c3692b14c4a8991226180ca2998631d3d14e628458a74c4972ba27e5f4aa93125a5143e8672c6869610ee1e41228b8572c219c5788ba3e53c3b95f11721c37861b2e5dc2e261a161e4aa92726e1d4448a713922e679630a9474988c732c588bb)))))
(br 150
(br 75
(br 88
(k 5 23 0x9c9725543492a234ac8752622bc8584b0f62945b96513328ca28a719e30c8e893)
(br 109
(k 7 20 0xcb0c32cc2568e8a904559432c4d8ea1326386d065434c50e123c1026292a11d3141b49b18e538658658a90d229c5b899514af0c71c230d350c32342747704d8cb2a24747d1061dc2685d0da1d4b995b30a4d48688f0e631ccf)
(br 112
(k 5 17 0x13b29c7b10e24c8597a53c5189913a32c4d8cf2721725993d)
(br 103
(k 6 28 0xbd29e5542686b0e61ec2c89b07b20c34895102584b686721a1f4578aa9524f48b8529410b94d45e96d21a9c89916e14a2f48689529c498a3)
(br 83
(k 3 3 0x1720c54ec93)
(br 101
(k 5 12 0x8247445d2b29653c4ad351715543f94513b35c43895)
(br 97
(k 8 20 0x4ac518338408f25c8b713f05e9721eace26c2f4474c52ccbe85cac2136a28116a9a964ac53c9b20c18a959552d68684391a01919452aee2aa4ac4389923a2953503f14a2a4578b325411e12aaa8934fc9888713253c9d93d2d2434bb98e2a64fcad90b13631c4aa5e17234e54c868872a42e4a51662d656c98a8a276c296125613b25e5c9770f62645988b28a24cad93f2c211c99aae27e479ae2b62da6297511a4d46394512a4fcc997703f8c74ac4188d12a4cc9f94561517)
(br 107
(k 6 21 0x57cbba165549c9370934bc9d88f04b31c2cc5493b5c4469670c74fc9593512a1ec314a510b14a65c3f96f2664dc9f8832e424c87)
(k 8 26 0x26652cc993f2b64d4379452e4bb92f0ea50414a858730de274448959552ccc50528b942cc704b1312ee4bcb296d1525982563c972204308a928cac85185c9023e85f07d1a4579450519061463c93d0fa5283193b1120a2358528f22763e828a1a4cc9b03147328a584308811525986294626c752dc1d45489b1021e46712b05ca1645817aaa8ca14a989650211121468598a1023a83c8c22a4b7085af29a87d4741ac6289b13a1d418a1e42093b0ea1cc359460d4b089d0a62bcbd11e3d8518258a314b5fc3150d2dc314639065849e8102628bd2dc890ce1f45491715e25487063897a164343987b1524ccaf91717a514b723413b31c2b8410ce42c2f89d08b2bc5191721a628730d21f4b897311a0ca52886ac22729e87726a4984bcb306297a518418b331c3b83991e1b4348af0ce1d42688d26a1f499)))))))))
(br 98
(k 1 0 0x0)
(br 70
(br 109
(k 2 2 0x3787b)
(br 180
(k 4 12 0xfa30cd72a44e8169321963d86923a26c528b1)
(k 8 33 0xa5016e6b87d13a20cb794a60c99955102434358639772a48e98621c6a8b1161112274aa93323a20c869272be859721065e88b8b107b22c858d528a4dc22c570e61624086b21a3845b87518e5545e97608b94a619550f21d46a9a10e64345d91e0bb2e45b8b117a17c449a12bc2249910d24c22c709460d71464d55b18e2c47094e03d8872e41a89314e19444b0a2566199618b2665882c89d97622e6b88308324c85887294518529aa2f22f8af112112aa8a721a1d44c85c97a4a8294c323a2eca78a315e2c49b92f0874344984ad5b2dc5393b1715543e8751323849b05486b0ee4d429622ca920c57986172588590c717a4787506d18622c9510d1964985b94e2564c830cd728c16e6191d0ae2bc538a312620c30cd729410622c6d0f652caf87512b2541b4bd32e264498a30be8589e9122562bc539aa0b10c35d48e88f266434b91aa4dc4189d94e0b9434870b72243a8990fa4d85e9393853f)))
(k 6 17 0x25e9a85c8b307d33cb386513a2f4538979ae32c85a1a2a69d8b28a507b2e53f09b18b1669894f2da9c8678bb4f41f4db))))
(br 158
(k 7 26 0x1832dcb918a4ec5985ba9602ccc52dc3c8cf4dc9915357c5387b10e24c9710d58c6a8b10b314e6d83cae230c5d82ed770d21ec9888722e30c5892b32ca08d71771c254ca28a910d2a62149f9632e2b28b12ba13a2553529621c3d8932b636c989950bb354a08c35542dc8d)
(br 70
(k 4 14 0x384c295b2d223c8b8cd25c538db18632ca087b)
(br 155
(br 107
(k 4 13 0x1c2c2aa65bcb093b2a24cc3e89522e2dc93)
(br 101
(k 4 14 0x3222bca90c619e5988b21a45c638c525654c588bb)
(br 73
(k 6 23 0x11708b1c22dcb30e14fc2766299a0cd22e434b31f44347926a294518c713f29cb0829e628730d21e44e88925c3b8c736c6a86691e26c4a84b99e2c4b18bb)
(k 8 23 0x21a5997a14cb996913326a1692cd2b2dc18a5b9361412cd171c24b8a706296e2e4989062721c29793313220ca291d34218e9893522e2bcdb1aa2ec4cc4b82e49721a4d94114612e2dc588bb166a58bd22e1326d99e0369172ee1fc2996e28c4d8950d2172678e125c25caba6212e5e8d50b72c42c56b61419e4d92b22e5b4b49411122ec5984d98a5280692e45899e4cc972823144198b25652c19e4b9732c24ccb194118a9895f1161c22dc25d3326a47425ccf15e354db0a298a8ba7e18723a52c4a91729e5985b94a23abb9271834fc36d3112b1b69788ea3e2bc25e45cb305e20c638af0ee52c528690a64585b8db26c5daa612b18a54d513065dc538cf28a47422e4b91d2a64ac44935132354db14547c17236d551aa2948e8f24c412e8fa962ed3b))))
(k 7 23 0x1662e626a679721dc4493312610653833d334342cd850b95844c8db1351725485f4b33341e49c8a932c5288697626658c9c8db2b252ca99852ae225a53222762c6a98aea6a43421cb89852c25f43789913a3544790b2c63346789b19624c59a7e0cf2cd390cf36d3113910e25cb389514e4344c5352a235d69))))))))))
(br 133
(br 109
(k 7 28 0xbb856c9594f2bccb1aa264a588318a12e8787099211eb38988af25a554a587718e234979862d626259c38453caf5dc97a6669c15e4b88f2b24ccc30e160c1864eae6186c38a29062ce385530b3952958c72fc25c186265312c24ac9f8532a61dc2f89118a2344190d2fc3e8850652a43d88919a33c5796e14f2f231cb398b14f12627c518af112988d54fc4fd2b19a32467a3a12d28a6288e9921dc4a8cf11223457aae0c9314bb)
(br 134
(br 95
(br 145
(k 8 24 0x8b08ea386b32e49c1acb70bf95e4b4b99312544b824c3a8be544338971121f49d0b71ec28e25aaa99f5fc4a53128a5cc979562aa5c4a6a3e16e2c25fc68d5551cbb91f0ee25c3d89d13453ca29271454fc97841a3e1223b98628c4b4aa92f0af49c8f9760953845149f95f2a662cb98cd49db5022d4f51c17a28a4697912a51d3f1c23555505111a97841afe1062592916b4c425d2d12d2ec5345553f13a4c49492d65c2ec5b82f93a25d772e45540caaa9335fc5bb2228a4cc515272fe4b4c905bb562bc9889517567c5d8c91c22acc898125e4b52b0b91c2638514af18632e5cc489561527089710e1868f8c704aa8e668aa9721c2988709764accb)
(br 152
(k 7 16 0xa38d283cb0e2d2baa966f44cd990915f4958b9a5e29e5789c8794fc49c61b221462ce938d710e2bc274b085132212a3788b29631cab0af0a24981acd764c2e4418a325c1d4e157c30ccb13f1aa13aa285d8a313a2645592a16e3e8a913f6441562a85585924e35c4b92a1f4b919614512b254dea8e6184d84b9862bc6b86117f2a4c88bb3152d)
(k 8 25 0x8b14f2b247d551aa9c89caa232423e449672e6664ba951116644a6a8a4a453ca2a9613a4ad9314512e9a851cd731660c9c92b12e384579353229685a47092e49c4e8a629e2eaaa99326a5144a55925a6185c844a4e144c892929e24e3251f0be57d7709492d30c6b8b91c2244578890f657c515834bc25a49c8913a1064bc9724c5344d8d5186324518ab1764acc2927106156384b88d51924b4b3abe998b994b1474b499afe12e28e6199609789b554af826cb90c66aa4e25c43854d27042972518c72ac4acaf116017d5559ca35149989302aac596b2f61449a91f20c48ace4cc959272966181ed1f5dc4accd05b9462d66192b33a1a4a298b15514c254931354a499a9e091514a7992266708514299522e43b8cd03d95659c61a4e4a460d3918e4accb0c18932a6614b596117a969351924cc9392b5fd3f)))
(br 107
(k 8 27 0xe6ad9774b54724e6449c94f23e09a8b495b4b5730c94ac4d8e62da5d9a305f0ab2549329e9785dc4ba5a2ed5315b122668648b914c2ec2252723e4182545a4bd29e49c8f8cd51c428f209697a2e4a89772aa57ca789326aa38b725e4385ea661124e4998ab25249caa91f61438404b4c751d7519622c9519a5f4949562ec6299124e574429352722dca792f4c4192448792661366689560c131172174ab0ab23451ce12c2968c523eac899a9a1361474b45e8412b2214aa89597219c9709e49ca686b23e53cc3)
(br 101
(k 7 21 0x55ac20d22985593608a328592721444681241992a4d4af97224648827c48a46518bb06509533c5583ba4e26ca90c30a28a3a7e4c4bf92948cab30a4e49a8771362e4cd17718ec184b4ab3069584d855a6211a4f8c71521f47084b9866145183e98358432896abe1472ac639352a29589119ab385499208748c518933065ccaf8cd31409551c649552ce31c4da7e4d49c8b924e4ad1f)
(k 8 29 0xbb0a920c09748d753064bcac9672e631c4394b17633c4b45149f2aa1365d92925670851c8310e25c8504d92e3b82aa644669672da49ca325e9596e0419469f97110e33c9792947c4ac4ad2d1464bcc313123e59ca58bb256479352e421c4bad2194648b1828d5b32448d2b14b5b4b392d0a3a5a98894ab225e93893054a4e24e9783b2e627c268b910e10661959262254a693617248d5f0b726266825a4b9464798a13125649c9a84393610649c21d2312e4a93919a4bca58ac9a9136514c892b47c47c49d2b2ec48c9f2e4b08650ce1d44c89d1925583c84aa5653c4ac852724d46288f9395f4338a598e2ecaa9270ee5a432851ce14b42545592321c2ac4acc530c6486492b59c49afe041a7e1dc9493326a4b497896a722524b49f1232ec48ca692d4acb91463248d))))
(br 143
(br 98
(k 7 27 0x35cbf0bd2961d48e8af16e2244d88b0a2906294449923353f1832b62f86d0d525427e41ac617eb98a695328e4ecd699f2c6474ba92f2ae33494a565fc658b90e62044ac6442f49486517e354448b711d28c66851a5628e649060bd20cb94fc978565854e45149ca6215320c5f9760954fccb48c1aa958c910e334b39752b2534d69992e249cab94b0da2056d05e93b4ac9c8cd43c2dc5283d0a258c6a8bb19628cc7)
(br 100
(k 1 0 0x0)
(br 165
(k 6 19 0x2d69885c54f2a610e6196d25e5c89918e32e2dc98a4656c5555d0489232f44b8bb132384519121564d8254645312b64a448d390b96d53f2a431d452fc2c42fcb91f42ed63)
(br 92
(k 8 31 0x1234fc67952659591624bcab89b08e21c5b8c70ee5cc04b9869f95227eb0979048846a3a4e4958d54fd2324e152514588d52525e498aa65cc2555108731cbf041a8a29e20cad9512d6584618bb8a31064aca69612fe5acc3a4633428d4711d4c53f0bf31cb99292c655c9393b08b4e42acb10bf4bc5297a28a6b8a693f4d42b660c6197d2b24a4978a8a6a2aaa689fa6249cb98c72a65f9572f258d6705196727651c429932ea9592714a58cab9452fa28a55c93aa6b68082a6861936274950952c43b8e116e26a29a558b12f44c4891aa26a529590b71865486196364c58c9a98e17ebb8cf0d716ead8399292b2224c896d2764ad530cb48d0f)
(k 8 29 0xbb9932a22ec6788714a33495272262564a3aba919351470cd162638651025650f0b08b7a5660c6389aa9e4744495b2b251d0f2a2204329292765149f95359c256559466597317a0469462c44e8891562aa28ca78531ec5d87093143c950950a429a4c44c47b2b25449a95b254a3ac214427226229a619595549532e4a4254ab0fa2ec958b748c09149c2cea995919a988159862b29192a262458958fa1125b9061563842889710e2c4cb04c49554c7098e5f84c4256b19590ca60ca895b246879962f57f026c6a8559c211e618cd346564952fc2f8a52fe2a659c2552b26a4fcaa88d0fa194cb5e42562dca38bd43cae8a32a630c0c335430c7086190e49cbd0bd2643e89398e5f8939622a6658cf0daaa887ac216240ada1560318732aa53d634c4ac8bf252878aa95930c9786692f0fa548af10f28a5d452aa62dcd7)))))
(br 98
(k 6 25 0xbf12d22a4e49894d0ea174948b90c935c2e452a1e204254bd4ac358b390e106669590b94bc43c5f96e19229466a7e2522e52309519a58c4789b17e28c9f92331c6a94b)
(br 152
(br 145
(k 5 17 0xbe6394f32c5d461a8e194428d54accb97716e49c5752f0cb20cac94b)
(br 165
(k 4 11 0x1634fca78652da5dcae8cd19e2ec2a4bf)
(br 62
(k 5 13 0xb117654c4183d9c22bc0f62a4cb2fc328cf1aa22ca28b7)
(br 160
(k 8 30 0xbd25612728e1749d95312e6c4ab11e28c638baa5a55423ca917617a059d2b28eb189318c3992f0529354ac4c99a214264b085dae6638658bb4cc1ccc30bb1344cc8712b2f4ab1470ca2ec549066b8b38a518e21c498bd10628c891535642c6559621dc6792a12b17a6b92d56c146b18c34fc4d42f97311631c5d8a92d625c2ac6388725e4486b98610a5b8a30b24fc5889d2fc35c4f93f162a785580ad897336534549532e65556709f49c088339620a6638d732cab25e2fcc589925447a562dc9b)
(br 107
(k 8 27 0x2a626654d5d13e558e11765640bf1765e94529eae94725a2e22fc4885917621463aa625aac8559362ce43c5e97527656c9786f29e4cc418af2647086193e2a65492a12a6582696e2ce27c528b70e62acc89632b230cba92f21e5c83c8bf139172459331121272fc9989f16ea98255332bc4bd632b6322099186558a9147195670ab4cc2ec5e91256c5ba5a1560312ad4d0c72f49d9692c212aa786193e17a5348916e4bd750ab32c9482ac2e50f06f31c951125842995325256ca54ac17a2645f8590a22a4cf89316e4ec53c6525e8795314a27d350175254ab14a1044888326a6945497d534ac9732728794f28a0f2a986389a16454ca28ca2bc4f8b715322ccd)
(k 7 30 0x1472b226c329770ea3342f42e5472fc418bb0378a90b22143b8c31aa2f4bf1621944f88b12e0b7ace4cc518af08e27c5f88f1121fccb1522ec938770a530c4c8b10ca22c5e8d54b52b0bf4bc9a82e22c6a692d0975acbe98b0ab56c2b95f32c3b933254449391265dcac92f27621c458bd28e1950f16e0588cd152274a9a56659270b20a317221ccb2244acbf2b24bc31893186194c7))))))
(k 8 31 0x35c9d95954c9c8732662c2a792f12a24c0bd1222044c89d0fa4e4678c92ae9faaa918bb0c98c310f0a90aa9565e52d08922a5f881534a084893e26459ce12542982ac9516e59c61a662c62549aa5e0e6b48548af1323247d04d4ab15e584a9a5a5045b8c917e2655b14d2c22ec5357514764c585152b654c2994a10f4cc3199a6b8a316248d2b13f13e35c998931764ad7f0679233855d04cc9697a52c9a93f17e5c9062ce0e115e318730fa5842f95b1aa4fc528971922dc9988319a2c451a564d85d4950b092e11aaa96914a5049189dade1632aa969412464745f8670ea274ab07d0b943c4ccbf06d5a4529412462a43c9622ce948479123252b00deb3a9a56cb59832de5a4ae95113627caf93928e2bc9995317653ca0a566b8872b2334cb070ada07321e3845ba565149c91d25249c5895927e4bca58bf1962aa9197218c51835d2b1964d895afe24cc7))))))
(br 135
(br 109
(k 8 35 0x4c4b330c4a87510a56c9b8a983eac21ac2985f1161944c88f09d03e92e408a91961dc47827c812ca4cca0a6e21424c6508b2649b0aa16e348b08b603b96e25c368de274910cb1261942f9552624dc8331432c7911a224534619352ba2eaa596b0994dcbf0b317eac84299e07f2da1ac3485311e0f2b38598952042f86511613a4189130c3a88511a1ec8a9591261dc4495b26e16e45cbf354314c704e97e3544695319e5586299216623c23ca90b08ce408204794546388a956152328d509712255ca59332b24f48516310c6488a91a099a6e25c97966354bb9590834c445cc30ee4f42c64dc9596929a27cae8972cd192721946386911a4a85533454c2acbf21c4c45f9c204e96e4d4af96b11631ca59631261f4478cb12a2a49da6209aa625f95d18e0ec40899040936548cb1261044f8912b24b8638be1863d85f91233470a9e0c34c4bb)
(br 140
(br 103
(k 5 21 0x27d3b2624dc5586b29625c4e87713d32cba88714e31c8e8cd136554b2875)
(br 149
(k 8 24 0x5c98318e4dcb111259c4ecbd1921a14ec2ea4aa62618bca2e14d2c4a716e0c32625ca9626eb482ea57ca5a625c96922e1ac970ab1aa30ccd0c34bc2f4669ae0c18e62749d8b125e26c4b97222eb9ab605ea9a618d3a9e2dc5d52f33e386c589b1ae306938a6a2e56c449931765f8988d7296262a7a6609f0bf296989861869791719a32cc5093a722daa093112752c53866a6e262c09510c50ad9565a4d50fa18ca089f0b71bc3157b15549c2c4910b12f45cc589869d82e53b1862fc1d49526c1b4ba9a725259c969172ba0b945d4b0c54bcbc8614b91620ad51062a964c4830b962cb29332822a29bac60cd17e5b8a095169cb288953c18a9893b0cd55c3794b0b959c6386322e17a4884b16d62c56ca695513e504bc96549c354b495b306a78968c52ba2446657530a554b28750d52c4b757c594aa8c335c584938a71ae4dc639291125946286532cb3)
(k 7 34 0x17e266614ab9865ac2a89d25a166b197a22c5754b2b65a4a68752ea594aa89b18a32c0b8a7632cb095d11660ca394b56cb918604a89f272584b918652cc589d2ba55caf966b99751261d4b28276599726286599a14b24e65a9a19a3b8ad97e0628d528e5745fa665c91213b30d7f0b359c335370cb2ec438999062ca214d70c32cab483155b29a51cb494b58d17)))
(br 107
(br 149
(br 100
(k 4 10 0x558c72662a46196117e0cb30c398b71f45e8cd)
(br 102
(k 4 11 0x950950971ec6588d26a5c96127a2644d87d)
(k 8 32 0x22c59812aaf82b0da2448f98b09629cb904485c96626e25aaa98b1cc5292a174ab0b32dc0822dc4592f54cb988d29e5f9292f4478468a612a99852829455912554bd995122594399291e53d16717e18c97046972b08358bf2a42de504bd3325845859b4c42549e93225e1cc408fa163254c70b326c1cc5e9332ec18e3524c42954d17e1e53d11a4542958b2f214d2aca9ac212e239a329e1cc409552542625548f86510a4549985724e5589d85d91703fb223c92a27a469a124e4c4a50bb4bc1564a88d11635852a9e24e4c4bf16e29a11a6149da7a53c5f9525c8262aa91725426d6f25e2344092912e4c85d89882556d54c368c72e44691528203997e4e4369562ec548b35542aa8ab16172979292f44c4978bf5a4c30bf25e7084d8b906f2a49b8b722e29cc50a68a92824c53d2d645c5994f0fe1ccaa88b102015c792944592a2342e94f0fe2a40a2c19665c84798a4a4cb)))
(k 8 35 0x26299826aa78598ca5c8cd25e9d88fb1618694899ac2266ad905049a7622d3d19225e5b8979121722f49697627a61443961136264aa8a913d564828559122fc668c90792dca09391354a48e89325a4bd530a7266b389a85ca66384649314dc628414529765d4b58c52e658c64a2e175262618c922e564448cd0bb18a1ec3f96325225c4d8a729e57464a0a658aa85da0a22e998c919659c708fa0ae82945e95534eae94f2728f97b152618634ecc49650c35dc30c932821869491d25a05ca3e2ccc39772d24753b54c254a72be49c9788326e45c414cb0bb314384892ce324c7))
(br 98
(k 7 30 0x19a0bf0a22045c9290ca4b4a0a561bc5e8670cba562dcb397728219c9691d25c6686b30c12a618bb35454cab8a716e3348e8b8a6259cb597752c2cd052be12b11632cc3132354ad85f2961ac4d8bb0ce29c5ba762566485b98e18648c870c751c1862e93e4bc25466a2e23e9b893)
(br 139
(k 4 7 0x3224ec6694b16d4f464889)
(br 145
(k 6 23 0x14a638ab13e24c328971921623e8912e25dc8e92719e30c1f44c4c32525849c830d6b2ca2ac94894a9a60cb08cd33e62ca9898a96544a092f4ac4ad3d25a23e2f4c713127232c59a3a49cbf)
(br 158
(k 6 29 0x1564dc8f86f4ad634ec3b8970ca20c8284baee62c27d732da53c9989311f28e5ecb99a731661c4f86730c534b29412e662c9493713e5dcaf94f59c26e9dab627664996196a59590b30d54ad5305c99663889)
(k 8 24 0xca2fc951065bc948770ab276a985f93b07727c2e48319e2dc2245f92f24e52cab2f42e458d3119a3249693b2de4a49b055ada4c43b89b19a324678bb4cc3e813349c5b9562d6668bb0be5f9732c653c3e8a593e4ec13a98a5e25d2b0bf0e127695ac21794d49303553125402b15c9994b2a65452b24e22c5b85e90e5c84aad22d6bb94730c12a2fc9592f2e4989731261f45b88b4dc2fcc71352aa1d4828aa83f89705c8ce5584ba76958e126e414951670d62ec53895a6e5cc276958b22a4bb859cc31623e93e1864eca593720a5a46487d2b63287706192e41458895b4e52cad9870ee29c9b96322c49c538a906f1f44ac770ca4146488312eaf85c8c32964cd4709992a52c9899e0b92c47098e24c4499615f4ac9d8af8c32621bd270ee29c254c720a3544eccf2ae0cd32d771262dc1729591d28224c828d516e4ccb39774dc5e8892a64bcb3))))))))
(br 139
(br 109
(k 8 26 0xaf30c559732da52c22a4ec42865a8a5585919231c8699a10a3e8658ee3545149d13218e1226198a11925c5593d0e6166998d51325843287713a32446a6e13b2348906a81e4ab07b1d4c094b1195dc9e99a2746290d0ba264b311231c5d8870ca1dc4692a20c52c504a59651062344e8892ad5916105993a2344a8032c237a68c9e9370dc2bc598891ac282ce90e5a4355192ae2f69c89bad6266bf859b1626e8684e98a15e97a8a5cca58852565f8489190504959565992a1f49a84aa8a30cb08770b320c4c89d1921944395911223563)
(br 134
(br 145
(k 8 29 0x11f52cac8a327a6193719a19c2a2619561e430ccf2ca25a5f8b730223413758ca3ab2334851635dc16e9b93e08351c33c9f32c4dc999761663285f8ea13d2e44c85795b2f44989e86592228ea58a597f17a67cba95908d4fcb4b162cc2e56332228ead8b0a5a18a5d8658ce6185f8ea19e2e5370b909d13217cc31561ac5996e065a3230cb4a8e5c4cd0b0b1621c2cccd16e4fa8a1612fe0579969ea3e31d450ea2f4668658bf5dc32d970c368c22d7b2d65e418665ab624c32cab2e62d21cc4896329a4a4b59531565dd3715b22447cbb324244648a313e614a397f0968b1986b0ab22fecf867b062326697349c2b64b4a88852ca2354b26e958244ab2964cc9f97f176324a388918a20cba92d27a2fcd5)
(br 162
(k 6 21 0x30c3252d26a49c9b8659192c64bc668a32ce47c5ed770cb4dc4486b8cb5aca688c8cb56c2acb7027cab1965996b57c51d4b06299664a6611a3145c87b17e5d969)
(k 8 33 0x9f3549f899a4e4d49e96654c438af2ce5fc4694717635c2f52d035d2d4cc266ad99349c58d1f30a59c32ccd2ee4f428ea597e18a4b865a9a6186693f29a4f4cf14d2a258c9693f17156ca382fcb32c65cd5312e4f4c596711aaf893ad205e84f9aaa88c52ca156a696925a4d435d8125e4f4b310633c5788d28e2ed37030cd71b44494b19a17c4b9633240b1a9a939bd2a22c68c9991322749793d2ac30c6d0ab22c4d52d0b964cba85fb0a0619723d94617e579690bd1125348c92f27a6b897a6e23266830c9395327a1dc9b97220cd509f09485ead2254ab8b48e6574cd25e5349c8891ae558af0c349c56d350b94b451835cb2ada25461896b0a4d46a97e2da49c8c8de30e49ca897f2ae57c4f8c716e12aba8355192e49b9064f4b313728e54c9995d2961225f92e06b17e194c293d2da4184196625cc5041986232a69691663149e8bf2ec46449d2d32c2249e92f19a2fc4b9929584b88d1565a559)))
(br 140
(br 101
(k 8 24 0x33ca389da7a23c4ccc924e5789b93e2fcc197302bcc92343d96511f1564e9772f291867a9627616436983089414a598a24c2a49d9790e623c3b9271055fc3c88110506b274a317f2fc274950952ac1e44186511a5945f9772ba4b49e8c92524157109d2cc47c5a53b4e42ea27cbc92a4156d30c31430d4b11a2b65b49b96118e254c186f13347c59a8a20c274bf0c528c314a2a4e2ecb91652ea958c595b2e61e4bf9050ee2ccb897518a27c5c86d2561d4cd123034a0a93893b2a12a6191f33a23e134ad9372be5b44ec9513f67418e3d97213a678358eaa283245f5d417c3246b11e5e4af1271865981ed0526e154bf86d0b348cba92b156669652c45144493d0cd4cc5d87b1662e4d7)
(br 107
(k 6 15 0x1460892ac6686697a9593f1265ac0f2598a915e3344f42e4cd0aa21c5188f09a5588d4cc17a5588d2ec30c8320a266628c9)
(br 95
(k 7 23 0x952cc2ac9114d0d518a4ccc295b2cd270915dc2551f0959aa9b97f0ab51c2542cc5925c30cb91123242cd4527e0544c509a62d5b1725a44a986334ce8b48af47c3a8cfa6e28ab59772722cc272359472ac52d7125691848c2bd5b2fe52c56cb9514bb)
(br 147
(k 5 16 0x62859866585296a686198a1726a9792ba4e4b4a564cc255410895fc94945)
(br 102
(k 6 21 0x145059a46634bf97128e4ac4687d16e2c45185991f194234a387d09511e9994b14656c4582c4ab3161b52b35423eb1971046b3652c9986d2e24a4328b712e4bc6aa56428958ee314b914530c64893)
(br 92
(k 8 30 0x918b34dca3514429c112a68cc587729a5fccf89f11ab18872e64ac15b4ac6a96d27e6756352c30a9ca7a266979af09c897a6651cc32ca4f4438a30a698911a51cb2986a5ace266534c199d0ca4a413d20c55a4653448d4b186544be9675143164a9335b51f07918615b2542cd514ac52d230951f44e86a90a4f44ad470a893327a4e49b86527e4a94b15e2743e92213912256c429664f54511f12a5d8162958c314b2ec9e84490a12cab12247809f4f4be8f26a8a213e23c4886d27a2dc4e8cf0fa1664283ca661945d83f1bc2ec9b93d25e4fcc289125659c8d4ec5fc3545b8572fe5944089f1860c34cd6758c59c8727a6282cc9d94d58c9e96d19e2c44ecd531a2146297f26e5149caee27223c618a308fa724ac30cc8a9a48c2cd3d09f514545374ec3b859906099a76b397328e5fc2cc9ca3e1674ad370ee09ca7659b5e594ce8835b497)
(k 7 17 0xc9272204a396712a23e15b2cc2cc9fa9668d631234f4bb9861869d92f14d1a320c9ba0a0d22445b97125e4ac648de27227656c1674ed392528f9864ac9b92e09730c30c2d90631c8714b25e1d45b96b11616c9e86f2724dc9312b12a256618b31465d8ba82fa761ac9489f12358d7f)))))))
(br 143
(br 180
(k 1 0 0x0)
(br 149
(k 4 12 0x23455a7654cab9390ca5e430d4b10618a648d7)
(k 8 30 0x1624695122a1e49a80c31062a56151c45571171644b597719a2c52309631c296b09752ee246b89912d661cbf0b115633a7a19656d6d012a1f4478bf32cb119e2dd3d4dc2e44e5335cc2345146a97e5d89c89e8ca1d4b083c92259865afa13712a2ec20a4652c4c9331712cc2698d0b28285286a89120a4ed3d17a448918c98448a522cb793717625c43951376123112a29510f22c45d95310e25c47a761b44ed3314552c8a93532c3b8cd1465cc558c732405fb729192f26e334c897d1124545dab24149a939192bc8156a89452ee45499a7a5cc619792fa56c5e8c935cb18828970d509b906192ad95129a564be9462542cd0548c1234eca58c72944888110e1ec5995932c0a9122829470b62cc4a9394ec4092928a5642444f448a8a2f43256316629621c8310225420559272918a2820cd548cbb30c12a5d89e93330cbf0cb09141456cbf3342c65649c89519a27ad2a465b46597220a192294cb35cc5)))
(k 8 31 0x2995e9d8b910231c9f8930a0a0a558cd0b911a12a1525c88d17a96927030c9e962172559952da4cd2d15d32466996276534668d55044b4adac60b69725596345414112a2a446a7a6b89b97a49c892d220d2b0b9096ada02f4dc4b45c9561bc4485196e5a53b0b74cc3b88317a6b9632ec30c4dc2dc61a665a44dd4113d65cd58cb126414d717616415c7d2cc5cc26e5195f25a1b43e86ba6627644852a0a0572949318e2744a8832b25146688110e2e4938c332c3d93f1666284d4649372ba45466a765a4af9331124b85b4bd1321f4a08c920a22a618932ee2ec25a93996564a28c52d24fc4b97e0b949d4b1612de22523)))))
(br 143
(br 149
(br 145
(br 112
(k 4 10 0x18516f5546a9632c2294bf8833062aa5453d)
(br 101
(k 6 20 0x4593b16127a0ae5c94b08b4c48a89892aa38a39152aa53c6714f18364c585870b9334ad9312fedb82c29895551ca7b4e262b78418892ac2ad531994745984a93d252cb96309514a6390d)
(br 98
(k 7 20 0x2fcbd0bd14b2fc3aa6218eb185f8a72fe18d1d27a0832e4dc9a50ea4f4d197f1762bc5396e12a2fd6918523a6686690221a2f4990518975a49e94a27a6484bc2449525c9486f0772fc9e84b99a19abf84c48b21a5b85fb16098aea4f48351c64841ac6474c30c309728d3b)
(k 8 24 0x31d4f19a1751526a84ecd51832f45792f13b30c20c8b162aa94d08315430c348af1aa1aa518b12542ea4b99b2a62966a8c1a8e186c099119a4bc31a1a1512c64ecc8aaa2322326693b30e29c5e9475d4ab22a5c853cbd14e2549884288e9aa1548a89513a5588e95e1d428d3b2a6146638992241aa2de4344bcd52a660d553022624a8aaa762624754722a5c8de2724a41ac5593b15e29c4aaaa4748a91a1724c48e8c71862645e8b72ec30d3d1921320f60f6988b114f2a4b708622453c55cb725c4a8750a78792dc4599a2725584c95e27e8a867179169544b995727a5ecba8ab2964fd470af0d52e4a71312ec04e94e5e8a796e55ccc8ba9522aeb89720c32e47705797a448a6875132324b78d51f45da3a2320fa2624a95b55c8693d23a5988e98e5f8a5))))
(br 140
(br 97
(k 8 24 0x4ec972aa11d25cd50fa12ec295d32218a25c8508e97a408979ae172bf86a84297eb685f95522c4fc97a1a13955486851ab61aa978cd162154b498529a2f825cb931c25ccb10d1962e46282e44897aa78a3a762ec6396324e4a82fcb58b392ec19332a26142e5470c62d631cb397358c2e51d0bf0be2dc6388f2969885c98324e09c238c72ac2625fa521722045b8a792743412cc70fa4d81a8ca0bd2552f0ab306b48939960b95d53b086aaa6b85f96708b254a88b70454ecb192f12f3246598a3d84081cd6b35447862a52194558c18d516e2c4b91831622f8b584ba7e8683425c92e2fcb4a5e17e0bf49c9525252cb192f0be2c8b59962d68e83c83992e9d85c98e35cb3)
(k 8 27 0x4bc11a15114e599aa9793f29a06aa765b9461226685992a5c88317e4cc12a668b98d515521a15ccb97558c334999312cc5182553b4fc27663d6749c3551d13f60c4754d16352cb90b59aa2cc4bc468a314e4a8c73462dcbf2ac0a72ac5c8bf27e2cd5535c4346b99f3221f446975136544434cd18e2ed850669830ab2f4a790d20c5785f82e53f354c28a729e2bc4d94625e6b85bb26a385846a84b90a5587d2ba1aa57825cab24e52c6a95107a2bca79572543b8a318e2765b8bb17e0851aa5c8598965d45188d15e26ca70b224e99851a8e1d4c29620b725cc505f9565b4a793b2c62c4978c53241725d4328c72accb))
(br 100
(k 6 22 0x9e86a88b08309a52c6598a3345d8a516217c4ed3d22a1b4c30c509a6448aa5e1c25383143150d30cb7097a1a2bc9d8a735c32cab10d2763148906aa1a4ecc70d719a4ecbd)
(k 8 24 0x166578ab55c9c8aaa7e27e54cab9362ecc19332c2156a597527a15e54ccd14728c29a639862da5b8b11ae3141669788e8cd10d53c938a9a62a59851274fc30d47147146314a98979664485ca6a1913549e90d30a4d45114b23a4686183d8ee1866b88313129ea9856d5351ca6859830cb94c5610a8ada86820cab31c58486a7e1bd54c56cd498661d2712f2a67084d84324e53aaa1120c31ae988af0599869395311a47424e44a8e14755c9eaea12a61cb115b5444c4e10b353d550938ddaaeaa85c95e2aa9c99915554454c9490d5a449ca71063d93327eb58d883da5e384bb0584639565b48e8c53166646aa8e28e9793312f4e49a93d454bf0b10950a25f8370ce29c8a8a51ae31c448c5276658a98b594b16f172314cc9292a2174a785f4bc5ac5719a23a06ab0e5bc4caaa56d4f16e65c6393d60c53cb5a1a6180fcc335c2962c28a8b12e63349e93137a55c9f85d30d470bf29e658988de4ec97))))
(br 145
(br 134
(k 8 27 0x3786325229c4689927a15c438b719e2ac2a2a999b0acaaa5b92f2ba4a41952ba4dd7b29e56d552fe58ce698b34a66c4f591232a2820cb716451ccf1512ba4a42ad47063554d50469aa5d85baee5c86a8633241632e4a32d22744586507b28a2dcb32ee1aa6492f0a72fc4c98a1222a45f87533654c6386d2a25d43c88113a2aca589532c14720ca591663c52c0accb0b228ecb97d16e1dd3f0cb3245c419547314515812d632e9995b1474a412ea595527e32452cbf12a5ad4f15b14532cb5aee0b91dc2f8af0ab2552f09f99628c4c9912b64bcc383bb966dc558658a32aa644beaa6b18418b71461065c9761562dc5f96610e1061ec5592a13c948a325e324c730c15625461a8a2f4c095315135451d592ee17ea78418b6252cd85f8ea2b2c68678d610633ca28af2b622c5397725e1bc6196628e65861937324cd)
(br 93
(k 5 20 0x31c25218e988a50b61bc9e98a2cc648588fa414468ab0c932c7086397230d530c317e8c8a7)
(br 159
(br 89
(k 7 22 0xee32c5585597e1ec58c830b9272ab85f98e47414f5d4b920a4f4c894b0ab31c338cd15e61c2c46a9915dc25ccb11d4dc475391451aa614b090512a1f4578cf15669cc3a768c8464bf1962c432d1d2c231c668ea27a334458a30f2264528911962324a831b9e2bc828d99060f2a794e033972156b19a71395dd190ea55cbf93714a5ecb708b1062722d91d11d132aa840a3212a5e89d9aa0b6318a285b9722449c91d1ec30cbf14b32cc5)
(br 101
(k 6 27 0x1f461a8a4745193b2b2186a59751451bc368ab0f23342a8a51c2172678678ea21c29cb122a0af2c44e4c319a27a70854a9e20c950c32324081bc5d1062044a87510e628234a92242c579)
(k 8 28 0x5482c6aa86a94511a66c9b828d1d2a5831555d4578354bd151474cd13b1b41565487d3361548b0559064a85e8ee2de638cf1750952a4c34642a448a7a23a5885908c9731524f4369552ac4088b1121dca78c719cbc9592e40952a4c31aa0c6454ba8c5a8a254ab8d516210e558a58ee28e3385ea725c88e9390951525ed5519412c5594e2ee9b84e4b91195548e86b0ee28cbb99b29e12ab58970b229c9e95e0c34645c85396e3e82588712a4f44c905192354bb94f22410e5598e32229c51cb9384bf0354255452aa28ad48aeb3a558a5ac266cc495316212a489770ee152618a3a7a5c985089564bc8c95fc1ecab97b19a25c0f630c3b93952cbd96315e55cbb96b0c61bcbd07615e5f84b8b61529d84198e14f20d0511d2323a85e94e23a22c474a70b64ecc908317a5cc9e96b2ee65cab9050eebf80bd20cb928ccc93d276334c286d10268c5397f17e5b8828af4dcc5)))
(br 97
(k 6 22 0x1162e2a595507b21c9494f28a58cc585fa8e5dc5dd5b0b628e5585485c8489162cc4c8af1770bd22c952fcb187d30eae93d1470bf22d390792dc9d88e996362638c9)
(k 8 34 0xcd1722964644a857a8a11d554515190bf4c4c38c72ac5bc55ac623a51d5911d30e58cb78d512a3244394753c2ad85022c41a32339661561724c46397729e514bf22414b4c4bf584465292f40bf1943693111261c638772b221cbb8351222142ad630ea5e89912a33c588b330a414648d52a40b212c6386d19e19c2f4b32b217e468b12e4828d51922444a94e2c69e85c88299a65858a762943e85188e97e4146a84b8f620ab197f0b32549e94b0adaaa7085fa8e0b723a5999a1160a320c8e96b0bf12ca58890b71dcab9372f47093d0ce234b91552c425c5b90e1660ca51cb897520a514c28a931a26e4bd5505712cbf27a27ab185c92e5585899608729e5ac978a934651c5f9373144690512a3545884a956294294cb1c26389993732553)))))
(br 153
(k 8 25 0x2e21220b32449d9771aa1229eae29f8659893366792f28a8c898aa61192ba6948a9455c44695929a3a8ad8bd058d5331491119574448a72f232d0509f99633c8ca6e02cd3b26e9f8872f62ba5592f19e1d5190b132c5ac7711a1192cc9d98a30a4dc6593b2e63545289d98a4bcac95329a5489bada8e85c8474bf1965148293d1521d55323256c67a9613127a2fc5189754c6288d2324ec4ec558550f2204c325e6b84a9514e4314538cb19e2dc978ab1ae5e4b694b27254444992137296a99760b724458ccd24e20c5d8d71122ee6494526e16ea685d4bb94f534a296354c30c6a96128a54d3f16314f5c4cf15d15e4f46795328a35d2f4342e45d8c91a541535)
(br 134
(k 5 17 0x2c2ac93d2ac26ca918e4dc22cbf12927aa98a714625c2c66193d514514cd0972cc5d875)
(br 140
(k 7 29 0x7d10a3545e8552a222c4e8ab2ea28a4883c9662545893d2e4ad96d15e6142c8c90204b30952c53f0a21d4a388d2de3241869d84b92a07b14e9f9625dc6156b0c35c46795256c4384489513a32459946414cb17616660ca28cf20c0c320a2045987b17a58c6b8b70ce1d435c6599229c63a7e4f53b052ccb272354448a718e3345b93d4ed4709520cbd98a2fc3992f)
(k 8 31 0x2a411a5c9562bc2ac830e12ec4e96919a26a4c89a94a09518ccf0bf29c3b84190214a8285c8fa224a589d89108929c4f4cd26e0ea3b82b9062ec5f870a5e25c1c22e5550a21e433c832d2414254419534dc3b92712e3353523a598b114657463827259897176234a3953384418548b32723344d9272622e4ae8a30ea27e6791d2ac4fc28cab52c27e14e52c8293914a9d85b1764a94f1461643c9621552ac7098e27e3e85585da7633cc193123a20c2ad4b1461f44490e18e384bf32c384c904ed5317255c93aaa1069885596728ab08c723a4e49f89889512e2745da8e52c20c5d94e4146495d19e28cbd03da7662826a6595b14e5dccd929102528cd1924dc9787d2e24c45c8a927e26e5e9ae2dc1f42a4ab05555d254a79292b612235cc51521ae9f82ea6a2b6648cb106829790a94c426cb91552fcc3))))))
(br 109
(k 7 25 0x4ccbf2fa1b46793713e0bf4bc678570da1ec47881112578910a217e4689ea7626ec285f8a95542356509797e9a8978bf11a9584a8fa0978ca23cb29551261cca692b2fc55a5a13b4b4558552ca224af93532c0ca4ed2d11a2243e9552744fc9a88b2a61cc3f8930fa21c3b88f29a20c658a291256cc909712b2a485)
(br 134
(br 145
(k 8 22 0x28c224578b91325d8790a320c2aa1d48921c1d4419712ee164950c696629821c8353c1dc59ac21664bc6516329e4b52b0bb4f42f46a82912b2cccd0cd0892f44a88d2442a468cda92a5c451d2d2524bc9e85588b29c5bd91155604255310a72ec2ecb91474ac2a4bf8b953cbf02c24684385f0e64ccadb462442249d29cbf93713214ec882c99a104a9a8a634948753241332fca90cd2ac15cb31760a3a7e28ab787d2c64695b0f24dcae9331561b45147532415e218911162cca988726e1d49d0bf2e4cb)
(br 151
(k 7 22 0x27c578bf26c988998f619eaa83999213ab494b16756c6652b07f17e3349996713d56c64aa628e0bf2eea39a12ca4a4cf93d19a64c7319e324578a713d56c8b1a332e2ba4d5332b64ad3f06ba622f4ad92d1594fc4c46b93e3b2438a7a66334a30b919e2d2988af17a19e998a72ec56c5eccf1722d26b89517a4ac5fb061462545dc9f06f4ac4c87b09f29c55c29cd533c2ae3a86f1945b49997e1165585e9220ea27c97079334b3)
(k 8 30 0x1531e4aa85597a215592ae534a293502cd3f2aeba96d29a51cc295328a9884aace136518cb0cb4f44b45197605c99e96945146214a689526ac184d84189554c9e94f52c59cbb94517a29c338930ea2446b8bb29a2bc4a55f2b617ac88519660fa65894b062963286a8a92be5f86aa7a0ca51c950d712a2ec54d315f44a4c89712e632ca29610ca2144c8751562cc5d8bea6225a9e99e10e5dc2e4bf10a4f45194512a2ecaf87b29a46a6615654c5f94b2ba1b4c91331664fc3d99a13d1722fd4d2da5fc668a893d0de4a49695529a28c5f96629ab38b194d52cb78b3a7e2ae4f43a9632d23342ad3f2de52d3113d0bf2ad4715353d2b)))
(br 92
(k 8 24 0x58c9195554c27c5552f11a26c328410ba55c9708929c20c4590e26654cd70a728c5f8918832624dd4715d1664dd6716d16757454d7530a544b29452b61444697d4a42cc979712ae204ad94710625e55841a4613e4bc9190e6142acbf4b4266262a79612aa56cc297a12a9183395b28e9d859a6e548bb1314e44c4b08bf29a5dcb295b0a316654c9c94b2c620cb092d55452d3b07b6144eda51315f40f6b0a522aa4389692f28e25467a669a8968c2ab255428c999592aab794d1554d4b38b312d5940f2248d74dc4ed5113725e17ec89674a425427ca310e58c16ccf2962fc328432aea784bcab56c5544c52f4e435c9c88d17755499af219119caca469f8558a69511664cc9f96314754c28d3b09da9a5559114eb38a793948c4fc918a229a4689f8cfa464d4bf12328e17d3113511a5b44fc1ec37a46246989352a6aa92913f594529914bc4fc354bf0f627d2d15329e27c2aaa9a6e234a694752d2b)
(br 152
(k 8 29 0x5e8d72564bca58959060d42686d0bf2a44ec8f1534dc5193d0d50ba9ae558a52662bc9b8a5a76156499390bf1d41e4a30930d52fcb187a1ae2bd7d1062562fcaa93d272598690ab2a4950871264d8a39530a74bc9b97612b294ba9550f624c354951f425e2cc3684d2ac9b9320832cc9d01e4890d628c2549710e0cc27eac92f35c4597a1f49e93e1664e46a88313f27c5d99e15315e4a93528e2ec918599122fccb13d25e54c25e4d5531262a49e9231574ac478d513a17e9f8959662aaba96312b28e4cd3b2544bd3712b52c2cccf1451669c84a9061f46505f8833225745984785395652c998af14748d2b0a928a9c89cafa17ebb92a144cd)
(k 8 35 0x14a9f9470aa25e9586d0cb2744686597e0a54acc90b30319232ee53c51a5e4f4a594d1361796d4b313a26435ca9554c288313e13f29a1649a97a52c5989f29cb18a3afe27e9c89fab61554bccf12f1232f53b06b95e17e9aa660bd4fc9aa6e2e2234cd15d27e4f59114d27a1664c89d27e294478c899a27ccc8559aa1234f53b03189f2cc368a51ae26c9993f2722a5370d753d2b0af1666592a2aa12b4bc4f895a6e29c4996625c678cb5b4948a889585d0f228c5d8529263342ccbf09d354438b28d533c4ac4393e15423c658d714e51c4e93b2de33c648d541433c5f85fa562a4954f47d))))))))))
(br 142
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 112
(br 135
(br 146
(br 106
(br 139
(k 7 20 0x14e438968bd14a1cc2b95f2a63152f19a10e58cad0cb25e458978de10e32c8316d15a5745e8c125454cbb0bc96552c658bb2de3049892d5f427c4fcc33221725d89119a3047912f12f29cd305c92e18c3b87b1a6112d088b17630417a4f92a3344b49f9311a62445dc572b4bf)
(k 8 24 0xbf2325f459c1955125e1546988b232678d2b0a143574b294714a9887905f93e296548ab1823142b4bb17732c21cd30871345f45f1861e42543291926e18a438da17e5845752f2f655cc69550f234ca195b376968568ab2be4b5634fc4ccb18d31761e4c2861aae6c4de85d17e4c4aa83caba2a56d0a52a234c30c5f8ae92a594a887f182294538ab1769f95b54c33c266549612329f8812a62fc5d99a5641b456847aee30c6284592a0e65f867a5a1521e4cd0ad4dc4b4c14ac14a5f53f2c65445f45752b28e5c89113f314ac8c10aa08727cad0d314a3043995b176a98cd1f412f2e4c294b574de9910c34b41e5590ee2624fcbb05daa624c9f94b0a21948c90b15658c3c96756c30c28ebb92f2b624c5591f27c988d31162ba2ee2b933232194ad049aee27c3da5a262ac97e1512443e8812562aa4498a17e2ec4c52d23258c3289712a5385f92d1064dcb18c312d4bc54b4a13f254cd12f304bd))
(br 102
(k 8 27 0x952c617a9f97333e62c3b853b0225ab79172b21945bd312ee2a65495b085294484b799613232caf0bb2b42b4c591915e4c49a99e1362acdb0484479532a5912da29c988c30da2044b46d8cf45cbc852b021e436c952ea1365e84a8db5340ca678db2a62f4a6b4a25a36cc50c515a5d9350cf27e13c338af1262ec958989524cca99171b664a6e11e2de1948b92d1535dc5493f1ec2f93119e5f83e95317e1024d8a7122152618bb13f32c12e54ab621456c990cf1b4628a526251ca69350f246561)
(br 98
(k 8 25 0x855341b45115e664528cb34a5d41443698234ace862ca9a4258458d3f28ec684844aa9a2e4291550f48c85f8b5a9abe82cabe8fa58c2e8c91122bc52a2e136594b992b26651c6194d22e62c9f9610bb21c5fa5a10a9a8192909ae32c6094b28e1564f8bf22e56854c9f1862e4ab8cb17e6d827c8b9652da4bc9a8c9484c0890ade584949672fa2faa588b99625a2e4c307d25425c4a88503393e269170ba4d49097e10a39897896a42254af08917635c6589ba2e5684b9b6bb8554a692e2246d8a713e1125f93f26a0410670f490aaa242dc890896694c8890a9a5d44bc9f8731755f45115536c6446d0ab3248c90a25a35c9a94b294bd)
(br 94
(br 109
(k 6 19 0xe6254752aa17c418ab9365c82b95310e4487d1021842fa439520e63b8534a892d2b497a6e2b6126a992e1a62fc5547b0de1dc4b90a2c6558c3)
(br 107
(k 8 19 0x9f894864982156a686512e56c9f895a2ea989f8ad96f2521bc7b6241ec4513f4642de3d9812fc5653111912a27e5f860a5614e3049b1192ec549862de25a48499851316304acaa625c54c453022b6c485597e4fc9895a2564fc24c5284f0f260cad83995e2ec2b49715230d535dc2faa698b14354cb588730a4cc6049997e2a2bb92912b4dc4dd750ba92a1e4c1262858305530de26c99856aba45c5753109b2fc8c92b15d26250c969534fc4cd3513f5dd2f)
(br 105
(k 6 13 0xce90890a6e242b693109f4a4485590548af2e48712f27e1ec8b87729a59c4990a5bc2bc548498a915e1d4b913e2b6a997e13611e909820932e479)
(br 97
(k 8 21 0xbf0f23d83e86525c2ac8909f3043683797620c1ecc588320450c554b197525412e4aa5212a9885db3a26297894a7e0f24189f8a214d224c893f089144535a525619c5f9562de968a6a32538c58a72a4194ba8511752249889f10e1ccc586f07a4b4224968f62445586d1525784d4bc98313f5755321614b4d5291815b452d312b22a6a196f1171810daa19822de96afa06526c4997325612e1ecbf0b61ccc58a88979534fca7152256418beb0a1b40f5a51812da8c84388f0ba1443999d0a90ce3d9190f2bb89893f29a9689f2e40c1254a709b2ac4bcbb0dcb0a3c92b12211e3682545b17619c9f1211762452d09890a398a90c12bd37)
(k 8 25 0x4d8298fa4ccac88315922429c8505745c1e46f08924c1cc31893106438478ba0af4bcc084b52f26abb826e20a5a1cc44935152908a9ab25689697d2b229a0c64bc8b8f619c96aa626c9f828e4d9722a63d8790732b64f8a907b2bc27e438ce0f6978b79530c651c815dc2b4b78af2fac083d8a995e0f64b96f1521124f91e25a5f4b7a622a634e12eb69592965ac8715b17c4fc9b12f604194568850be26c7337612e4988f15332413e4ab4a0af5dc3da9a0f64bd314a45b44a8670948b91ec908429265684793e10e3192b0962a4b785f0b926c21d3142cbf15307321c8592f2ae51c968931122ec2184b08526c9f84cc7b604368a50be232c583685f0ce4789702247b2fcaf18255963)))))
(br 82
(k 8 28 0x1ae2aa21c2ad2d23212ea597212e9785d0bb4a4448650ad1cc8b26e1ae4d8458ce1764c86b85911210a5c9022de2147b05d95a1ec448ab2bc304950428ad22c4a9922a412614d42cbb1524586308b21c2e4438da2643d89b26e2bcd309093f0de5dc3993129a4d4a3890a2e4588112a52c4b4a923c14e26e6992d1f41b4b90d6204418890ce254478ad15e4f827cc11bd26a1b4951322142e864a2e5d41a615cad1125d4c8959172ae8568af1262ec870874b426a9b8b92a44b4104ad12a21c4b4650ce2142e84a93232521090a5e5582e52d13e47c439292624cc5694b1525749ba166784dd2122e5dcb288bac257c56d8b03ba42c184f9375bc4851f21622e9484a9561729988c82ea52484559614d415c9784a8b927c45c7d25a42d4703693e4843d90b5344a49b93f1832528b90b09522ea38319561dc4fd6112135c5306d041aba3e89f9471211bd2d2a4cb)
(br 109
(k 6 17 0x29a13f52ca888ca9a2a4b913f45c3b8a688f27e58cc914d4dc1729684d8ca6448c8c917e15c4286325e20ccf0b90b95f5310cf2625586792e13e2accb)
(br 139
(k 7 26 0x2864dccf196464b795728e19ea888b25a1269f84d0c62ba15ecc93f2a251d290cf3241ed6125e2c6286b69a61929885c84a5a124c27cd3286264bf15915b5dd530d709524c4186d23c0bf1ccb29510ce4b5a12b262caf85f8ae224478a995e2da4c464a8658c36937106438bb84999e4fc9884792e5d812a9ba424a4978488ca324c1)
(br 93
(k 5 14 0x13f05c88f22c428a9a7e90929256304225470369ae5583d13f0d267919)
(br 144
(k 8 26 0x27e4d44b9370da604db8cb13213e3f827d432bc33d8b16d126c18254cf2ca13e50d3720c2ac4dc4f93f0da4b4a199e3184f8ab1dc172679911924d4c49652a427e559163021d52f0499723048f0375cc42c459a628625aa694b0da2244f93f54c15e534ab85599ea192b33e3049f92d2fc26aa595d2565bcc198b2be2644d8c92c620c2e427c3d9266785789b10625c9b91e42c97aee2160b90cabe95d183694a899e26e558511374b49797311e54c698978bea86264a914d2fd59)
(k 8 30 0x6784a4ad96b0b924ccf322172a598b23e2669ba7e2ee398a5a625b427d8713526210c318772da5388f04d52f33c3f9564b42ac859160e60998f69a92f2165c84f91e5bc27cc192d0fe558595352ae5bd431325f8830a90548f6172a1a6a60c52c9311623c2a4bf2165784cca594723e5bc859832ce2bc9b8831361b4adaeea982e452c5dd3f59ccf2be60cc88ab11e42c4595358c33cc113717e5bc5c94d18262cb18932a66985f85dc5f92a2bccf1433044793715d4fc1724a49532242c4594d6042ae67a962a697824cbf2962ac858e6116968609a6133694c890b13e224ae92d11e20ca98732a52b0d28ca4b55912d0a599e2fc3685793e4bd352de28e26a4bca192e4b4338bf13524c6b8732e42fc2b8731dc858399632ac27c97916564cb))))))))))
(br 150
(br 109
(k 7 24 0x3a99a27e5c89f93565c2688b0c60cd5948f035274ad0ad2ac1d4b79312b65342c8550caca8910f2204aa85549d0aa92e4c4a90ba1849b8ab0da2444dcad08a5e8478fa1522e4c30c316f5548d0af2642c256867172194cb0aa89f1322ac3e9352757504b95a26c4396b1861fc25ccb17e17a4e8cd1022e4c5)
(br 98
(k 8 25 0x14e14f1375b55314342c304830b691656a4251c20c17cbf45c4853b02f9332ec8d8af1064dc438c22a645d6714313b534b591b26e4fcc993335c45c25c286a997651d6d2d24cc9fa5e17e45cb6a7228664c5789f26620c4991719c14e45cbf35408b5b4ad1cc5dc4dc5393e5b4c30a70a72fc2ee4f9332325fc558af14e4e52f0ad26e29ca18c348445cd70bf4ed351730932942bd5b2d2276a68b68c626e3b84991608b56ca79352a25a4a6961176a198b28e5dc998448e613553d3f2726585f8d497129a2b52133430cb68bf0a697e5385f9ae3348ba562da2748c88909f5dcd296f2564dc418b915610e25e5d94726a176bb93b30a2b65f919106568908bf1aea797a10229c529531365dc568908a527c958ad9ae2bc614cd17a6948b88b9aa30563)
(br 86
(br 144
(k 7 28 0x53c594aa89f4dca193f0ba5f4a688d13a1a464445155304ae89907727e3045e89d1d4694a693f22c10e33c596d417620b3a0d75545547519e32c290592764fdc1034ada19eb2a6a2762bcab92b27e50c45c15e4f99e9b8b69821824790b156c289b8c6ab2448294d71552f45389719e14a4f9350a56642aa548ca2aa174cb1591b4b90329522eccd14f2b25dcc294d27633cbf)
(k 8 25 0x4cd591ae9f8ab1161945284bada27c33c6a8834d435d1716d60c2e467a320d31765e8c12ee134b28cf2c227c659370a9a6e8b8bbb063925cc5c9514d454c3551727e4e49a955464294b68d526a9989a955172224609192ca34c67a86978328bd15ec286a9174c495845c47aca1cc988572562e425d3529a22413499182256678ada362ac12e1cc538ab2eeb283a9724f84ad5514d26a5c854ab61964d51715442c43062c57ab6535550fa2ac148a711a46462d31266244bd03092e4d42f4b90d21fc45c9107b22c4d44d4b697a4ac5da6633c2f50b354bf0b396d29e51c33caf13262cb784d26e6148d8bf2a623ca909a9aa45c2195311e2fc9305f95295832936464528bb15620ccd))
(br 62
(k 6 21 0x14e5c8cd0de20cbd1362321543687917e244309851526b852a2e12e26c5393e172534c995d13e2443c98633c2e4bb119304b08cb13227429d65)
(k 8 27 0x464cf11e544ba95b29e2fc3b88926e176aa8ab2d22446082e49f2ea244ae8651521dc9ba7e13e9584dd6d33a5742189756427c8b98b1761dc4693f09593314a1ac4b8832ea4dcb94ecac844952244a703a97e11e29cd706530c25c539aa0f64180aa34c6b8891363d95d55457454a6a0f41cc65015c810f22a436933106464439171949711917435c4193313627c4794a053ab65f8751025dc27c971061b4549aa27e20c409850ba26c32841a322a4c589b8da61972186608bb2f42e4ac95532c2a44fc23c30c99972354bf1765e85cb0a1aa8b85e879294b284498217a8c8958d632d310aa8544a94d427d2b2b608759d172ea5c89b9962a61372e53b2b250caa8a1a6a9789108ab0821c4b8ae9950ea478538f22ac608d52625e85c94a584268cf1964e85d8ba97e66899)))))
(br 144
(k 7 31 0x17d0c31932a635d3f2be5ac4fd2f15653d552ea2aab686a4a5aaa2aa5c93b286a68a89a62945d97a9a8cf1353244c8cb18256cc2867aca1860da658732862f44e82caaa0f4329a515525c32c2905935c274b915323e4489ab3a29ebc8b694d15abb84b8ad2fc2aca69326e4ad8c13145545285911232c6493925e4aca18cf2b66155d16d6444687d)
(br 154
(br 106
(br 103
(k 7 19 0x184ab1262a4449512b4112568ab2fc2b45f8972ec0ca4a9220652a45fac217e4587905589717e18ccb25634c4988b0f21045d8835542745485d1221b4c30bf2042b429cc317e5d43c89114a2ec9f036814a322ad6d30a2244dc952fa4c4498a715a2a4429a50955542b4650812fcb9)
(br 95
(k 7 26 0x3d89f8989192f4a985515a5446993b29c24c770952ac34c8b19d15a999610cd14eb681142c95d0ce4aaea1330b64a99619abb8790bb92a488bb0ba9554fc9895d0f25c85e88cad2408498ad26659cb08190a221c5c8970851225396d2ea4f829c9991b3322b4a98512e25444894b2f41e84092e584a796d2ea134c5)
(k 8 26 0x12a2325b4a72565849783d0ca674c2977176618de82d8830e610e4dc5389525cc5122674b6829c5598a5d8538956145b47b1695d42ec8f2f4ae8a908714e5682e94a13a17a5f456ad229436861aba17d2cab489d4dc29c830a717a29432b329885d8568c329cc29671ac4fc4b8772c22b4cd0f22da183254cd2960e68b8792ea20c3f852a5e12a4988f05395d2543c9552ee1b48b9612ce1644898614a5d8810a1a2e458538ad3144644c4628c6a7e1ed4b19964c2b58109d5d4255391762ee5855d30a2662ac528bb0bb314ba8915a42ec7927ccb04a93e1ec9982eace176538b59561ac574568aaaee978574c360c25d8503c97aba8b694a25e0975b519067102174ba8ca2ba3f8368f2614cb2e40732b4bb0ad32c9d8791860ba1e4b91261ecd3)))
(br 102
(k 7 24 0x15313a1842a86d19e2bca785323661846cc332c2a4bf10a4a96109d19615c9599b25e10e24d1709b9965396112f2fc4dc4e8a70da2bc3499212aa988f2b40a719e59466d7d4c432d1915e07a4b825d19266594690c34bc4c461a6e4a8534bf1064dc578a554cb095619246c2542a625c9506a24caf88308526c269332ac2891b15e5dc4e8750da295192f42322bc951326284b84797a5d881)
(br 94
(br 61
(k 8 22 0x4a432e618a759cdf8890a722e52caaaf21868f97514b2ae988b393166c21c4aaee2625dc8d9194bc4f855cab0650f2464b90c3aa62a69f8c5a5eaa88f92f306544af1991792acaaa622faba898a3613e47c4642557f172184a712229a30cab1a62a41d4af4a4bf0de95d4642fd6d29a4aca195f4cc2325e45544cd19254bf2da4c48f859cbf4a42fc2b13146c34d6b15114e8b89b09d97e21c8f07512a4f95f0da03a9725f95e20cad14d153464c593111f262be89fa2e1dc4b9b62ce464b68a512925c538aa96d4bc36e5fa625d4d7)
(k 8 26 0xa713e28612e1942e424ca72154b12225e5486d30c30c23ca190e4d89f99334a2a4ae9752623381e5192944645b4c50c34c4ab14b1765785c9331766981b48b86108e0f46490e2249b94b10614e3c853b0e2a423e4b9562956712f18b29c21cb926e5445e58525653c4bd551675d49493135c0d44642325caa645c62d2f1195a41957711e2625485ca520b24f88c98a0a74c4ba8c55b485236134bf0aaaa618315ccb88b23e1cc578a92c630c4b91e6d86042ed6d1729786b92614e24c15cb92fc1265f9a60bf53498853a7e29429cbb2da52c3305720c4c48c897112194429b612e4c49f2b425c0c22562c94e0ca5598b2ce14e4492f1b63141e8989060de2d88712226c0b6538478e64f98622c25c670892b40f26186113e578244ab23613e2048d88b09f22427ca715a28e5590a089214c911e5f8c085caba25c9891b25225e999ae29495))
(k 7 22 0xc327e8b94d2363584e8ba5554b2a61dc3392b15623217429a2ad1919229ccb07a1341b45f33a1265292a10a5d86196126412932ca39161dca98ab2b40da4a9ae0a39795b56927e9786488f92b3065542f957122a68c31726d82546da9a25cbf))))
(br 139
(k 1 0 0x0)
(br 98
(k 6 25 0x97b1a5a425cbf29e58c62d512f427d2b26eaa89fac212f2fcb189d2ea4582fa72256b28a50da13a608a8ada14a948991962bc6b8db)
(br 82
(k 4 12 0x33c1e49f11921c3349512e3244789b1962f4578d7)
(k 8 31 0x2562a4698bb05752b0672a53f34a5c9692a61a63d89705c93e6785caea1526589105591a608cd0cd1544fc1ed5d176634418811562a4668c90a92e4234d308d54c449751ae4289b15e174368255532de2622763d827d3f2865ec9b95312912610cb918b46447c5716f4c44898609529c2da562ea4595f106aa89b14d089262464a99332fc4643385552b25254c5c91b2fc3b93313e4bcb38f61b4534988b925e4b88f92b2364cc9b88f26c6088b2ac548aa8aaa625d84f9a62bc6b97a1760825f9631a613e658c11d44c8448186aaa565d4338771924cc4592a2a4578cb0bd26c3a8651724e86989d92b28e4bcbd15257c9b8ab0ae91253cbb05da56679630bf54c4c4548952bed28549962564189d29a32a428d72b41ec6092f0d52c61aab69753325ec3299e5c4368972a215a4488cac251c8d93309f9aa234c29a32c226c3698d2ea9882fcc115e34c4d8d72b6a995d5944dca985e89523cdb))))))))
(br 141
(br 107
(br 134
(br 93
(k 8 24 0x2a4658a312f2b45788108a0da5c8990cb08d25e568ba88a1e4514af1022657705691a15a5e86d1328b84492f0661bcc48bd2ac1b45714511a11a2141d4591024844d9522f4378368ae28828d1725e6084694514644c4c98615625e56b2a27e0da9884529a26c0ea279872d625e2ad530ab0d4a68452b4408990988892a25a4a915e15c4ca2e28a6182145191a60aca136182204368751342c8c9972828459750852f43684ca0a30c6093d1f40bf22c9e97d2b41a81bcad1d48284d1512e48b8451869a815c5588f25e5699e08d13c5c917116264448c10fe1564188b95e132618a317e62828cab15e2a45f)
(br 84
(k 7 20 0x4198608f32cab1162464d89f0ea0da578659a60be518d184386f15e2f97e2ee288a98bf4d430c8906918632c2c85f91e224cf0c88c95d4b486d30a4b44f9952423e80344c99130c850a28cb234b912f03e9366483993e28c6988517e22c34c8905c93ea982891a5682ac8f10a26a988919062bcbd)
(br 183
(k 8 24 0x618af10653c1cc9e8cb1868b8518c351c698414c30de5f84a93626e484969332ee304a98af1194bcc516d0b614628e6289b1cc0f63995a05f1cc8b0fe146698831960f25793e12a2b4564908bf22623c6090a0e66297a0f22fc909050fe2643043d885137544a694717e55c7303aa2e5683687b2ae53c9f91715e629130af32c242429861585f8ad95a32c4598330a5d4898c320a6789f93326e27e97827d534f48289917e28cab8ba84fa4258cab87d2324acb896d2d21d4b29316344f46f0bf15a32d4712f27e4d84d99e13e618ba95917d34a30c51a7a33c55d6913d414a392a26226256921214610629824dc4a88315e1ecad94d29e4fc678cb1860c61eca32e42b42bc518d345c429570de53ca394d26633c33c9b17e0954c4a894d24223c328511064b46786d17a618b492d27a4c4ad8959922a69088305b2a6a784182b986c98989a62a61869fa9a0b234d370c510a254969ad0be998cf27c4f)
(br 192
(k 8 21 0x998c32ae1fc56c6593e234b3aa62d695983059c852546189ea265b4659832b64852f0ad93f2154f08518615e32d2f0bebb89fa9a10a10a56a460af4cc2da3091314630c8c95b0fa979233043146484917a17a428618da27e5794d0c3544146308be2b62bc919692a2314a69822ea99a6e26e56ca99590861fc515232561464293545c2a24684320a20c698c31121141e4419461f49a9190fe5c8429050951365699e26e13e5785c95612a5180cccf0f627c9788b2b42b69793329aa98958af45c45c978a31565844d94d2ae22ccb860a6646828c5792a26cb49212b24d4558cb10a5dc25e608ab2b5670c28ad4dc56d3d0f645d230650b0a5e55d452ea4d44787b2f456cb493517e30ca887f29a1569b8af31473)
(k 7 23 0x27ab589eaca19725ea997324658c9b88bab625e99a8a15ab0845c9517a2b45f96b266a885587b3145ad4d12f44c123314ab1374fc4789513217c1d862946242534b684aa7e1369886b0be5f89893e0ce3f81d8a797e44cb697751c2ac919835646982ac5697e6784bcc556c61427cbf3042b451824a6233d170bd1f4116559a511e5b4ad98d28e5142fc2f87f11e33d5126a0343e9192e485)))))
(br 84
(k 6 25 0x9799e4d4458bd24626a4f83b2565684faa69693f15620cba8a504dca527e1f4418b93225f4b485cada5e8a899e17c8f1452264bc9993514a4fc658832ea988b28d228c6182f42628b8a21b4ba92b14a9691a17242895)
(br 130
(k 8 25 0x5da7a14a4ac20c478810b25446993d15e4f8b79512ea26c8c94d2564491a09a9a8a986093e45ca890a5f418252a5a12b2946d0b91d45849f93d1f43043292223264837935264039aee8b98233c26cc90a32fc6183995614f534a38832e45e43095b246a984d92b3229f89e860cb186145cab94714abb9b912b54ccc9692864e4be857a7e27a3e9a329ab781929eb029a8852545e44aa422de2729f89595324297828c9f30c4fd6113612a4f59709f1fc485830a35ac534968cb26e21c97951272a389f9394d427e9097648c1461dcc101853d242bc94a0b25c89c97e30c4e4430592241849ca7e2724c9352c217e28c579760fe28d2345cc5)
(br 98
(k 8 31 0x9e92f252544b28c6a7204a91a1b4328c92bc6189c97e0c25287d1722b42eec09392b254450d8d1395f45c965614614adb468b88bb320594c9102b78a5165194c196d4f4d289faa215a949590c94e414a194569632868b9572a226c94959156c288b98248c97a4213e4e54d16d17228c528c31362aca697625e398458218ab10626c2e4af1863d830d3d19c1929eb0a2ec15e56a465e86085ea462fc9992125e428368bb09f17aa29a52a65f439ac21460ee4844f99655c3d923046902c88be92a5344dd392da44c39af22ee16128c99a6e9585ead22a64ac41a322420c229415cbb45c9796929a08b224ab10e14a5e8449860da224730a98c31565a56f1134bc4394516f5347b054d1728644cad947165390bd48d2d06493e2fc9791727e29a48496a6e44c2724fa320953248ca7a18627cb68bf12a2e45795b14a5e84bca38c36045c8730ca25eb489795e13e464529692da2897d13f45cad92d5dd35)
(k 8 30 0x41847a268c95b15e28a2946126e1122944da622da0c645c2f41d49a94d28e544bc9915b44d2325d8690f62da4f85155b6042eca29510d2535a50d314645c3fa6e26e4282325d9672ae64cd28a52f51308b9132ed650a7a2e6595a14a1769a90217e27a5e8fa0ea23c528979761943c8a310210ac097214a0528891221fcb084f32cad8529761165ea5a3245f8ab32a2142f5132b42f51917213e6788c90225aa693f0a510aba8c35bc2de2f44785945c4d856b024fc558a30c14ac528c085696f0be20c4ca2e2e4489190bf4ac9f93e12d0d362c578cb17220d1727e30c5592b146264bb0755d4a68850da0664091a08b8e622e458c313651c2b42b4c886519230cc16049aa7a136219bd2ea0f24d457956182528b907a2149514f2a64c48c95b2264dd39)))))
(br 103
(br 134
(br 139
(k 7 22 0x4eafe634b88c327e50c9b95b19604c9524a9920e61b4b90c91a6b784f96f1721526aa8e0e66089595e28e604a19592de324578cb28a308959572461cca19452b651c4c99a0f61dc3587913a27cb78990b31cc6196129e50c608af58c32c414b92ec2e4a38bb21423c598a892a1fcac99b1960f65782b976354b48a299227c27c2cc734bc6985d97e2e4ad)
(br 155
(k 8 32 0x2241520f25d8c3354358ab0fa5c85927a01646f2ec1a96f08a44c9792127a5346d12b1524fc7513e1f49a8ab26c3094511e0b62ec4f86f13a2a4850bb1cc4c84fcbb33427c5586f2564a81324f92a2e42c95e1364ac3b8c12fe1cca28af11e2144f9a628e4f4cb0b319a30c650b30b323c6584a8fe34c5d9920a1ab22de898c18632ec54aca2c6302ac9aa2be564ad97929e6b4cd9992e26dcd2a620c11a485192534a28be9514d425426d51166228acb2608516c6993e166226198d3246978c88c10ca324cd8af28a1cc5f41bcbb5dc9786aade26ab2a7a1664bc348930870e62142c89930a1a41cc8f2b61aca18ab0b324d650934ac24d3f1aa11e24cbb334ad)
(br 163
(k 8 22 0x1762ae5989e97e10ab685d8be2264c83b93a1662b4950770772b4c4965046658c107730c4144a8ad27c1a45b4d512a5bcc489910a304978c313e27825a5dada50c8c97222627cab0cd13d19a1148710a5bc978c31a52ac4f86e25e1513548719a3c83b8558b316f32cad194334255451766484e8b6a662cc568c34ac2744f82a45589e0f24f9aa2542ecad10509a2244a89d2cc23c568bb33456d3f0a895a0e62b4cd1946a44d4cd2de27c9e9921515b45989527e9588e1262c65488b27a5342fc950ad1264f83aa3215a328a78921723c84a8be15a354549560be648569322324ac9e84f1922b49d0d48b92a44b56d31a4d4bc94d232584308ad0695442289f256598919832c6166478a295a44c4085693a2144c84c976668978bf2b24f4b78cd30c67)
(k 8 27 0x2545d8a905dcc913630c578652da4a8bb2b62e45482ec568792e4354b317e2645dc9515973c5dda30c21cc306568c93344fd350ad5857f0b92145dc61d3f6348713f5bc2ed9b08558c0af2cd4f4ac48c1265685989099a60ca19230b324c352648be2acb888297f53c17c8519c22c9b18206e304c488b25e1945595e4a8a790530221c4592f31a0dcb89720b34f4999711cc246a787309e26c31ade29e1aa9785495a26c578451922646697625e27e48cad1dc5fd63097a6650c9893529a254c68b4ac62756d0cd0cd2545d8731162145c8c91232a4b796356d5702a4c91772eca88cd4fcb589fab62fea7856ade176cd82ee9e9212be544c293126a56ae258d130b79931762a4b18c95dccb))))
(br 130
(k 8 26 0x9517627c2cc7b0ea13e15b2cca530a2fc27e4392a8c89e8ae25e658658ee27a3e8c115135414b2543989b1862ecbc90e30421cd55f4604305395ec2741cd3558424497ada172ab88516f10a17251c61877534254573261d42ecbba324e52b0af0b913a4f8772c22cc398cb0ea1f432cbb12b3541fc854dc4e44e4ad94b1930fe9b84f1822bc52ccb0af5bc5da7a0dab68852ea8b89e93710e55c578cb28e2ac9c8750b22eccc9852da11e528bf18214a9aa5a2664d42cc2742cc398872664a93962c9681fc951b44fc958fa09f1b48f0cb294122324954d457a7a214a914708f4ac2bc7b334534a292d19d4e521)
(br 92
(k 7 26 0x99a8e3695730a154a18bf3025d51922658c9b9a5262514549514d40f24ac21d2111e256458999661868bada2da5788b84bca94d5610ac95ea282b4a786525619c3a959242b6961294c285793328644ca29612568c9754b42bc9d10a1f49f94d)
(br 106
(k 8 26 0x27c6695112a56889052194c28792f20a392a3c8290a230432ca509f1665f84f93613a2544895a0a24cca39632a42ea9f8ca17515253c4091296a7a2f25a4b889e9764e51905f0891369b92f0ad2fc8b83b0fa2552b0548932b42c96d2721b44f45692b26e4c4a50d606d1649b1192041e88512205f2cc9f02ca322449e8813342568c8f22965a51717e27a10e06714b1ccb313e4f4d289d10222547464989510d18ce24c4d81d296244958a910aab85a53145c1e45f8fe4dc950912324f45f8ca26e2449492b11255c999432a20cb15a5289d1222a4ba88951d2d09e9662a49898601e42685d0fe204c997513e59ada4f4b197726e5f4590a52264489113d2a44f5171562fc988852ed35)
(br 150
(k 7 26 0x4dc4f4a90166a5aca9b89bb520664494d286145296b693329aa7a422caa38b284bd3d04f5944f8498d69b81d94a15e1661d89d3345f85f85f8ea3344d45c4bc8b8931226585287b44cad16d2b644c4393711726499a624640b2a964dcc98cb1a660cb4929266b682e8cd51c9596322613ea194529a544ad12f0f2204899377044489b92f2662fc52897a8a58c959ad29a50c4088b13eb08c34d445d75)
(br 62
(k 5 19 0x51d1914722e58c95a7a1cc2896626c6185b0ba5842a8bb1322b432885)
(k 8 32 0x13508faee8c96328e4ac3b9172425fc8985dc955b44647507b24c23d6526e5988104d063c7b2325ec8f89083daae18cbd8b890e58d771954bc9b94722610c0f6348e613c950732424083249524c255312cd3d0464911ec9d1320e613f29eab89919c9b9560570e66492b12f464408750b65284a88f26c254af10a2ec2545989a8f62a45153f1234bca3851c288ca5144989d1320732545491328e2742889922e514499922453d0a29924fc451451213243a84510a51d9109f91312650ca3a6a515190b8a7a12a648a90956449191f13d4bc9c8a2a321d4428d21920ce4aa5626e09f91f3257712626ca39652624dc958ab15e4a885534ad06493926e27e528d1aca26cc694704d2a53d1762bd890254912c69e8ab13a2a4989210b626c5d88530c26a1d451c568932464cccd89d256635192ccba94514526a549911755f4164790ad4c41749910a20561)))))))
(br 95
(br 139
(br 92
(k 6 15 0x919312524e4b694526a56c52d2d0af0a58f64d4458bb126194ad12311a2883d9054e42b48513910c4345f21c2f521)
(br 101
(k 5 14 0x21a2bcc11050ea2f886b1a19a328868a23544c4ad0c152c2b42fa6a3022ec9691221a48c56ac20a22b56d)
(k 8 26 0x27c13d2b45e8cd0c524ca58761f427c4d02d29e52cb287526416459a0a13e42866a6aad92b08d132868428868f62b4a90991473149a94609e98a2b25fd2d26a17cb890556c8682f952b084d50d2b6bc856851c56b0a544bc96527a13ec98a397a1fc49855cad28e2f43d8810be30cb8ab617a3c8569520a31347d0994142ecd52cd6d0ad17a334b692b27228ccd8a90fa27e86a620c90e623c5187b18617c25e30c3b4d43b8810ea5c4668a956caf056ab62344a5312f23243e90517d0d1a0a1953911a24c68cc90c94c4c883dab64ac258628279aa4f83d85726213c2187f11627c8f03c93f116599a932611e6484f18a4c4bd147256448488c93469185986a8ae28c9098213e324990599221fc458a31825681fc8f0ca54890856a72578354304c90d42f5450c91f54b4f41cc24c5c5230dc0dcb33122645489f98951ca585690a15a5789a9694ac2153105b14b28c9f43495)))
(br 143
(k 8 22 0x2a69e96123230d9319251c9f8b690a31aad8a2a965bcab82ccad0ae27c2644d25625411a9089ca6a192464ad15711a898b6a562bc7b1192b62245d94727e44c850af13e0e621cb330cc5196232694b909514b15a5e89f85994725465a7a166959aa0bd4d422d574c412a2b86a8ee13ea68ad1962e4c109514718a3254d27e1d42548d15e2ec2355b14d2142547d13d44c65827d2b2e45b44892f2562ec9a87513e32cb495b10a5489a8c6ada90a0a26210ec998927e12f2a64a8812ac1765994756ca68579862348284a8ab0ca6a46198d2724ac569050ee56c46891354428c513232ccd)
(br 159
(br 163
(k 8 24 0x322d192a9e832cc794b2a64ad7f05f3245983354519652c9a92325460a1a27a6a8a8af227a4aca596126a5954d0cb4645d4a29720594d46a94b27212cbcab60be081314b315213d6a4458a92564cc918c111a21495099256346644b29232565994d20a4cc6299a2ce6348909c933254918c110a664c6af20b2594b3a6a5843357f19620a5c95160401d916ad89e94d21a4a88513e438d31822e49595a10d0cd164b88ad4d4c69693563145c87d1191922646296f2ca55cd586495234d3d2b219aa882a53d6443348691a1aa5d53310d30513059a1a28a2cc4f5356044f56f19a28c58523119534bd)
(br 171
(k 7 30 0xa682544293331e54456b5227a534a7aca1fc5d9950bb3148282ca6a514c90950ec268b9064a1a27a56b1a15ecd82a4bb3362545f04a93528a224af9922145d85f2c2314569220ae958959861512ed6b09e905634a294d2d630c4cd2b1dc18d5ac8720a242b8ab62f2435230c8aca15a48c48cbb4844d498a660aecd92b2b61bd7f)
(k 8 29 0x8527a27a9c8cd34e1acc696f172534bf83d8b91c759c61c5c8462669884a8ae6ac54c7f07b1ac0f63353357c2f8978962265d8a99962a6a18af13624c0bec3815cad314869291aa0c25e89997f08b56ceb95f13944cd98f66ac4bd8f15e598334ccaa64c42ed2f0be50cd599769c324428b398a30ea684895a1222150d10d2a45c46497a02327212ac791624cd59971966682f9762bcab0a98fe0feb38b913e6184c8b39722f4d321c2fea2b361962324f4605392fe4a8b918a3552310d4ac4e427c4655f59c2599118d44c338ad97632c868244871332b6978ab29e2bcad33625e9584aa463b8698c383f98634c0ec930b32ec2cc488d317c87097b5630c672465bd6b)))
(k 8 23 0xce4a8a9b0e9e89f29e44c908908b8aa6ad9611675a45d89aa621451135a4ac9a310a52cc9b0e8682156966c0c954c56a7a56c659212b24b52318119a16627d932262e45d85ea625bca592363453cc11712465bc998c52a219a544b3a8a1234358d33641417d3d0b92d29a85b53527aadaae098a1a1454ccc1a6a52c872a22f2ad8c1246bf89a85149e97f2521fcb359c56d212264c460a722622ce2ed3527a2e52b10d09529e5845e9195fc9684b50d09aa1a628bd152b685999a25a4d4ad10d30e2a4ac8bd2c24d5a310d32c435130b0a465c8658bd4f42545495756d47))))
(br 77
(k 7 27 0x4f430ca392f0fa176959674145492115615e304b38872262545598a2b23549a97d29a264648650ea19c5487d2cc3146a94a2740d66a8a526a59c898b929a2144a8ab2f51f19a2b45187b014a8c8bd15a4f8909064dcc195f0d60a9ace4f9372429786aa628f91317221c969a61a6868932461374bc5187b55c054a6a2b4b793e17c4289d22655c66a3e2ac8f)
(br 87
(br 139
(k 8 28 0x13aad8c52723249b8a51762420bb0bccd96f2729e897ada1d49f89694a52c2cc9bace2743289a9720b366d651373244bc2b6da89f17a0553d13f2e46496f0ca52cb3a1a2b66295a172828528569664e4ad8c50e6518568811721763b8bd0f22cc4c8a30c541431475262092529670ca60866c9a95a0ea5987b0ca4144e88b14a478184c11322f4468a32541943d89b95a66830d2b122224468c914a3145f09f05193e2cc4098a2a44fd6f26225427c234b8b022a4c1a1a2b6146968de14a8285493918a414b7a4606e25a37b361a9152ad89520a6181acad0a210e6288f0f2234cd0529663246056f28615a3b8529022725b4951715843c88f14f166828968791924d469a6219265cc0a1a1a64346094307214c5993e2b85285691a33415cc517218a4f83991214a6985b4a511e335052eccb)
(k 8 24 0x9a860553484bb93127e112244bb32e1bc5e96b1a64ac59c59ccb2623042ee2e48690e1bc6689d336598bd25621a1a64d49f246334cd8668ad2ec1769a89d122196868de14a8285d98a4e495a6e17632d3f13717c1bc4384b2544b49e9930ae5848c94f21a48c5e92b182a98164488a90ae65865a4655a5e1370cd18a0de568b790d15c66c9f0fe2ec998730960caa98ab32c4dcbd256978831a63b86282e4a28cd24610e599532ec5590518a17c958574bc4aaae0ce3d8930b30ad8cb4dd2f14b26e1929796b27228cc513725e2a486a7e4c459d1908d12a3b88f83d98a5e8478cb2321ecbb89933431464aae2a21323151f126958bb07f19cc3))
(br 143
(k 8 24 0x59826843a0a27e3e8a90674844689d062a424d497977152b69961964788518226a2a42453d20a08d51cbe9760e4609aa26a484448ab15c1e4224244b321c4788511a26a4e83fa0a4e4b782e4d510a2642cc5d98a9f8a908e112908c130c2cc414674ac988598629472ec770f61aa166304c31162e4bd0c30c1314659993225e4d48a92622f4315210a91766a8b9082ac627e6193158499a6e16612f1963eaee4c49b92111262cd313525e12a9f92b2421ac428771211ccad)
(k 8 24 0x29e1968684eae60721864888b09e1226098a2a44b46297611e20a5d91a16625a868fa04898a16d0d11a23c4186f0bb2e48905d8cb0b23046a88d244b683c8721cc32c30ca30de1cc3e93a13a478a94f45dc11a5c93d18a5da5613a30d690d51760fa6187911e4f53102ec890fa3c96f0b622c499210d628c28cb91065e84185f2da3048504f12208328cc10e62f40fe618978e619cb31471466049c8c52de234958bd0eeb68598de1464292a12f10d28c3714b5149a86d31612c468871125682989e9761b44e8950969722cc419690fa6a88518211a1469581dc649964144489524432cc116620cc51392b45e93129420c1cc65aee20a258851524841fcad07313c1e5311461472f43993911a1d44e89910a2a44190521c2f8c334c24c7b)))))))
(br 144
(br 107
(br 98
(br 159
(k 8 27 0x312156448a98bb2de2e42f52f2b217a55d450bd48c95aaa6642ac5905591727c4aa6e26e9482ac2793b5bcc98bb12a13e2898110a205851555344dc27cad1963045649914e4cc949993521129e8665652ea368bd1728681fc204a70d628c3b8a21b4144a50971f44a84b95a0fe1e8a98288fe9b88689221a28a3fa5a1024489bba226e5554f0ad25a948a7844aaa5c8148ad14a29cc08bb1122149b93210a276c689b2ad910b3aa24dcb994329e1944c85db0a2b2308b2b221f40dab28771362ca4ca5a21a544a7ab64d4aaa0a31a4d48b92f2769c85588921a06115f4f50d18d1361b4ab12b554a8ade12a9487d29a24a26a5190a18664c214a34dc4f5393241fc54d3d15608b27a9a84d2e2594a797726e2a6568c3246aa93b16f544ac89ea7202e53c6d3322e579)
(br 153
(k 6 19 0x558bbaca194a892313222c5d89e98256426413e4a48b2b453c4f89915e1dc559372944493d09725e42cb6a1a1125e89ea46968af92d5349c8918a529a4e49299224a4289c8971725dd35)
(k 8 26 0x9b92b27c45891840885916594a9891a5e12a5196325c28c5f15b2fc5bd4d08591325c2795325e338a6a720de146978e6246af83d8a31fc4dc928bf11220c4a8a326c1ec9798b2ca44c9595f0fe4dc4bd0d24654c6189526425a9da6a1865cc499632fe29e9194322657c28cbf2a64ad77081172172868930be57c3f86d17e254c155c4b51715b1430194a50da9daae5ec9725613c9b91725e0da32c5309bade51822557256a68828c94e4304751172ae4dc3a95a15a12f5dc51aaa58c9594d1cc13c9c8a322e1063ba4620a1123692a57825e64aae1243e86d1552f48595313e45c2b87f09f4dc408868e628a5c84193717232851a6a42825a8b8af95642ca691648c5141b4514344f4828c8a1a40853d0d14a1d45c9292be2049cb4a21429e458559774bd5508921a53c5542f90d214bd04b451434214bd12d45c48c438c31566b4ce9172ea1d4518990fa4b5054dcbb)))
(br 134
(br 94
(k 8 24 0x5500a4af6445bcb91a629c34c891761844d8a915a2e256c549590825b42a844b820ea5ca5aa283d2fa0579122554527e5349497d2da1f4549920ab9c1514af1a62a49f96d3522b465061214bc8578b799754c4dd512e257cd38d32524b44fcdba5e25ea284fc550bb48d3d12f2deab897a161a64bd8318d13f4bcab92328a42d5b12312d54cb78c325242c97a9e5355526604f5bc2ac298579266dc4f8c34fc9184f8a70578de448329361442545d0c22aa3047d1456342165589f2143a92e25a5348992f246d285784bb4abd897857a6e3982258134c10a4f8df95629cb787364c06f10aaa9121d4918b92a42ac5494d2524b4978af0ea26c9e976079214328530ea704b699125e4a49693d19299aea04ba6e4b4b694525ea9860a162a2998c89454ecac8b78abb22a682b43d92e5c86189f0ca1dc559452b225c34c7b17c0825c97956d25)
(br 86
(br 170
(k 6 13 0x1232ae0a92bd2f12f54c2bc9f14522c4dcd313718232c5d88b29e9e8978d3256858a9a260aaa684a8970c126c25d131462ac54c8b0772ec1a4a903aa4628d2f09334c34c518ab27d3f)
(k 8 25 0x5188534a22d650ba1140974f5652e656ca98ca0a24f832a565c48594d15304b15f3126a4c59772f2bea7e42cd295149410a9b92556414523032828d4d0f4b99375f4c69292e24f4a8a7617e42c4d8990f64ac4f8b91514949d89510a3a8acb722a61fc91aba0ca4dd451370bcb2292a5e266a78ad8aca4a594699291762a6565132ba5444949793b2e29983e98248c2a292a562ce1d5730bb26c4ed3d04b95b1d45185d08a32c899290aa2ca9f83e9829b8a289b30a4ec91a9e17e32c2886915656c919c1182264654b427e4f4a789f99e53499ade19e39899b4a145266b293d27e174c29a529e534349826a42bca90bb8ab15e34632aca0b2699b931a6a46d14548c4bc29caf1a60ea9f88f226448a685786e4ccdc9232c618c69929574c9))
(k 8 23 0xbb14621c3186f0ca2fcbd92319e20c4d89f9321fc22c970bb1b4618608ee27e4f8073574c12de23c3685d0d257824ca31ec58c9f10e2ac224594a3051b46578ab8de0974ed0b0a35cc2bc3797e19e9784b89f5dc28c3d1375f4b908515233c23c732644dccb09f30c574498c315227cb79922ae182518b90a31325580bafa2a42ae428a79821e8608ca0bf304534cf2b69284c95e08a594648994bc65a6605f93b214b28a90994bca30a933c659770a929c0f626d6f1260f45c98208b5bd330a71463c85192f27c53c338a913617c658498a926436956146578558c310221c3d8cb17e4f43b8a29362ae548af14e4b8214bf152152558c215e1124bca90af304654fc9500f45486d254990a33244f8b911e1723d8971a62ec75)))
(br 188
(br 64
(k 6 19 0x4f4154c107a5e84520a6343a8852ca17a9a9850b922420a614608d32664d55d0ee4f45d1251644c86d0a20da09714a0da5795b2f48285d0ea4cd250852543f8d31124e465)
(k 8 27 0x105055aae2ec9f819eab87f1a63045795f3025689ea7e3292f20a9282e5052944fc27ad292e4145d95d1724789e82f43d14a34a4f4be8ca928bb4dc5749e85ca0ac8826e12e47887156294c095a9295114416f3025695d0ba4f4518bf14e30c558bb116928b91a42bcd287320a304618bb26412a9e9850ea5945685122409e5c823d252ea266218a50da26cb290536a2e4951760da658a30b91744c89e9123c8a7a720ad4dca99132a26349785e8b78aa9f852a7a27aba8459762249c8ababa41555099899841a864b95117769425d3b1556342685e87a294ae8328f22fa39856a2e2664fd370951fc294a301e95a5d85d13217682a4a0ba4490a1565742b4bb22e4bc54d7b0bd2eec0855a664e44dda50ad6142aa569a5176224bd8c333d35))
(br 130
(k 6 20 0x4945b44b4652461764e440a564fcbe8530852fcb91360fa3b8929920fa4c8b895d1366098d1250bf56cc68995341724bc95192574678c159414a608ab176368d4aa225657489)
(br 94
(br 66
(k 6 17 0x554970aa8abab2be879216544b68bb079172ae860933695250ab2ba4dd910aa9761e4b68b90ca3992309fafa2ec8588f24650c9594f0a2644aaa9a25e2fc5553f22e12eb69372461ccb994f112a28c9)
(br 146
(k 8 22 0x1771170a4a90e65342b4c11591940a46107d2943a9450f20524a8aa90215e15e4cc7309b2ec1f46d07a15e1f55d0c214e0541e92d0a24dc438931862ec3684d8fa1e49717e0c22bc9f08f27a5745d88132227a3e93729426c0f64792e5344cc699170972bc732a21571cd5d07311e5d84a85a1a644c9995129a3795a2084b93f27a26c26caf1522ecab1992a2605350bf0af12e29cb18d314a3c93534a5f42e86707a1949981d44125e42c9a83d8ca544b687d302294d294d2b4b9)
(k 8 24 0x4b43aaaa1b4408790baaaa1142a86d15e1d4448731024ac7b0af48c12d1d42286507a1842247d0ae57c5589fa46aa85c8da0975545c94a5685692a089aaa5dcb9112ae897b3a07b4b45b43095a5749f88133a255450890ca4a4369820ce4d54d0328af1a669c399121b45bc810894d41cc950ad0e615eb7a8615e34c8f15b5745145587312a23c6084f2264dc9faae04f91e449522a609e45d3f1f413e2553b27e2ac1ed4f25c2ea2bc4386f2be45c7b48c1364a9869e82e44495a9989e8750811125282953d104918ab18642cbb)))
(br 154
(k 6 19 0x950ca17645cae91326e96951165604aa93913219e1b4c097d3924e4948978ca264a902924adc812e535a133292882116448bbb4a0ab5f53d15d324ad)
(br 68
(k 4 10 0x1523a8450a94dc2e94d2fa164528ab)
(br 146
(br 86
(br 50
(k 7 20 0xcb1ec678528cf0f632c5f8992bc33c4f0b921432c4bc8b26e24c558aaac642c4c92e08b45c3d9821261ec5288712e42c7f03d8b293325cb92be264578969820b91824bb4a26c3684d8ab0da164cf0bf1dc6a4c91a94f5570a914a3048b9a513269818d3b27e59cc195f0ab27e998859a6266398514a995f302ab9551a614c368873066349e9892b24cd430a908b2e460895192978548af45dc1)
(k 8 21 0x10a22e3088713e4b46786d4fc28c5bc7f1969b827b4a1bc69897aba1324b823d172ec1b4a90af4cc2166096326e4cc578cb0c12fc438990af25e4ac7b1552666784597653473042a7e25c164bb19660c5195613e1263a8a88fa604ae8852aa0b24a89f8d20d20fe6595227e519a507d1525d8b1a2e116294d30699635558303d8da1f45f9a505a1143485d0c4b912f0c92ac1cccf1655f42c644c5187717621c498cf152478695dc2ac6494525e34d0b0bb0a34bd370c108b3245f84a92611e5592f0c94fc9b8a954c266648a30764b4a984589f9925f8d30972ec2544b95625a33c51099897254c10a43043d89705a114af8ab10a1744a8d0aaa0c43483d8ab33cb909315326e5d8850ee144478951320fe608ab1b557))
(k 6 16 0x22c4f86d27a4b8610fe0ca698a92562ba5145585d2de5341746532416f19459322564958d329a57460955192578851372ec5549683d10a25cb9))
(k 8 26 0x5291e14a4bc2086931a50c8b93b2465c85499e174a697d13d29e94867a6e2ac25c6a44cc9f9723a97d29a2ac9f034aaa228399230ca2945513709f2e54502906913e1b4b96740974ec6795d28a2ed6d0ee1a4209550cf2a455923216c28ae85caaa624555452b228a5497d08b31ab28539362ca34b822640af12621c3baaa126548ea1f45149f89b26ec589909713e304578a919e47839a660c122c570ba252be867a2e1161f53d0cf29e36830a7653457427cb90b92eca282d8ee264a506d2ad91)))))))))
(br 103
(br 134
(br 155
(k 8 20 0x4a93e5c8609564ac12ab78831925785d3022a429c5c90a2469789f92b30c264cd0951d44ac8f0431366984c8af2cc1822e4850c21d4978af13e1e46494f1321749e8b31125d8578949771554fc692d623c2555713f0afaae58cbb95eb28ab9634ac2bc9f07504b25c4982093e192449a628619269a5e1061a44f90a10a246b584d8a60ca4b96f11e60c27eb2aae6e49781cc7534c1bc631fc4acb895b2c653c595512ee64ca1a6608a25e2ee4fcad87f316b29590a2674a28ea0ee428abafa24c16ca92ecad061b9e164cb)
(br 151
(k 7 21 0x1430c90a94ac2ce91ade1fd3f1862ba69826c9d1cc48c5915d4cc5153b0af0a75dc9f0a19595543990a1722149709d12aa786493f3345e4668b919217436899112564ad8b319653cbb1670ea32c1d5251a6302ad8c0af24a45555933a6b455c3a9663222e8bd8b3574554ad8a70d355cc196f10ab289287f62c48da518d28a9d94f1a54ccad)
(br 157
(k 6 23 0x49425c950ad56ca78ad8ad63428a569a6192669a509294331e59c279290b25e4ae93d2b2534228570da568c313e1e58517520cb892b)
(br 162
(k 6 18 0x968859673246188509a4953f14e5dcbf971056a1632cad94f2d65c4c19672da29c61aaa24632cb688b1551925446193d2544197f2e2634538520af554b88a70ce494b91a627c2e4bb)
(br 175
(k 7 26 0xea6dcad8852a4d295d2de24d552ca4945389f27a1c934cc69672465ac9494319a27eac8c12e25b4a8866a7a10aa69a52ba246b7a5627e2cc6990e20c4ac2bd3d29a29a2689e95256ca88792da574948c10a7a56428abb365c4bf8cb1a69983687544c58c326b3a2655cb78d30932469588313e3f873)
(k 8 25 0x15a4a533027d774cc9712b266dc825c9b2c64b4ad8c348c20a958ad2aa12eb190a12a6687f15b4f4898569552ec2664f83f8aa92e59cab8a70b31b744d772662aec8899a4a4f42143695124a13c538af534ad0b31e42aa2aa2993d2aeb294d18f14e42a560ea4ac3cb7204295a4ad7718f322b78a910b194ba8753126e49d04b82e475256548cb189495652ea968b783084a9521fd6532429ab295b10a564a892d27a0cac2a521251fc0fe4aa16214baad6266534969752b263c2bc7f10e25c0fe4a93e56ca8a0a09513a13aaba16654648a727a2b2ba8c320a918568ddaae0c12b57713e32cbb04cd5b2ce2ee9596b05953c859592f2b29513353f))))))
(br 148
(k 5 17 0xc693545ca59331766248592f1595fc34d551721a42a85293e5144f49d)
(br 130
(k 8 29 0x8907b13335e2aaa79570af65c5e53927e34cb91564e8a924a26e6484a8ee2ae32ca50892ec2245914f5b42de2ca5b455d5d19c8f8b6b32316929721dc9ba5613a16f25e5ca565743b87309d2ac25d3728a5384cc92ab21064dc648512749b0458bb26647c9f91726e5f44483d2e44b877117494268ea10a4ccbf05d2724dcaa8d327e1d5850a52ba5bc6d0166aa92b2e4578cb2a26b49d1552945f85c89a1a4649850834942e8ca17227c9f8bb2fa51444a5a1662fccd)
(br 92
(k 7 28 0x25a1b4958a722e25c3395d30a1944a8851330608f6594084850521544fca931a114ae8891514b4d68aba1625a978a549407520c128a90734cd2d1561144b89527c1743105f5991529282a5256a41d49f2ba4e46904f8ea45c1fc5533a6449c8cca6a2da5284510a2546d12d5341fcaa84f8210ba24c8592f25a1a45484525c4b4bb33a14ac88d30f42fa1824292a0341fc552562bc368d3176634ae9ad2164bd792b42a44d08926a4e879)
(br 102
(k 7 23 0x58c22c22c29d3323e558b18694dcbb8c34f427e12ab788723e52c8b8ad0734dcc92f2205250a51711922953d2b26442e88b1321d49a9390ce574a68812bc1169e8830ba2643a88514a2049d0650ad27e4f5910ea5c4409395144f40d25697117e2743a8ca4b826e4389310619cad10a2ac3f88b102274510289665d824c528a922e4d56d0b323c55845c654944588113a2652d)
(br 64
(k 3 5 0x968af08332ca686d)
(br 86
(br 85
(k 4 7 0x214730fe0954953f09529c29a4289728ab68bb)
(br 78
(k 5 21 0x25c750a292f22ea5877166684c49b12249d86d0ba28aa89990756a4a697d0ca1129a95d)
(br 154
(k 6 29 0x64cb3152264c2a5a2ecdc99d2766b4c09454dc2ca9691e5448f9c12f262c428950b188f2f62a4c08851124fc198bb2ae514a89712aa9bafa24ad28451924f49987b)
(k 8 22 0x14b13d07f09f1cc478a71261dc4c9a632d372de0a58e64f92e574157326b29772fa48c9f9172b65990b2de4f44b8452ec554a907514a9982a4d302aa32982a28cb1524b823ca92ec47c5d90b22e2544d9773825986d00e669a96a289b2ee2cc338872be4acd787727e4f9331630bb8ae1dcc10a934cd286d16532c5d92f16512a21c4bd4527e5dc15cbb2cc2a41a4b32761769789713b32cbb8c14b415c3982785258c3b9811525bc9f94318f4ccbb8851964fa6e928b38a291713e9b9511551945153b15109f0b244a7a27ae08449a56a44dc398bb14a26e8b95d6141943a9a95f447c604598439521944983292e2953712f2ec58d332ba25ec681cd3732418127c174a94dc694bb2666343695d62c1762ba561124dd170a928a9f82ae4487f4dc41ade9283b8651a56a40caa2ac64f49992b0da574952bc4954d))))
(k 5 15 0x6082b966254658bb216664c589fa9a27c428a6992156ae89e94d0ab4b45d8512da704329555141946d))))))))
(br 95
(br 139
(k 8 29 0x27e27c4797d0f25743a8bd25a4949a8b906089911a458af15225a59826ab60ca4b4b90bbaa6898495452ca2146692327662cac9714fc2a292af22542e5850bea4a5b4d2b5215b51454afe24a4f44a94624a3344b42552524cc589911a28a578a323e4f557022d255fc9e97a11323ed095127e5e42893d2e29a8a298d30a5b4b896515e334ae9a50fe1cc4f88d66c0ee2c98a28a9c95a1394fc5e96d4a45150503aa5a24ab68972464fc9a8b6a522144f88112d2524f44c98a1e48282b5252e44e49a8c527abc97613d514c28cb11a2146084f912044aa2514cca4a27ac89852e2569230853149c9350bd4a423d6d0892ec829920934948999b1522bc5dcbd1664a4b88790cb18244cbf95f2f21f4ba8b923440899272414d3)
(br 143
(k 8 30 0x55a8a23c8905dcc9957182a28ab27e5355513f6a49981e9761133253d2769282f47b19261495939112534550328732761645d9791a64a45595a1566599122624ab68c130a1e4a6881172c689289930a55c5d93316625c9489507a3e84cc9f2aeba82b48b2662ec3f89b1324284f88f1554bc94945156172998aa9764e464a6a27e468c315504097a0524692951464492a7a0c12ecab0534fc4ac579861164e5131a54cc0b222455aaa598226449562542b99211a4fc42d551924bc651532f66e4ba9452662bd353143246192b2722ec398ab3344949a8af065ae2998aca565ac3052f2760de6986998629a6483e96633505)
(br 159
(br 134
(br 149
(k 7 18 0xce12a8592937a634598d31264cc5bc429ad30a634a690b1524a4968ee17255d6508d157494bb1813342b2e6aa252c30cbb8b7a462cac9842b665346e55113e3665d8bba86186698a1a5a1b75352926653830d770af98d29d232a255d3d)
(br 100
(k 7 25 0x15511644ca789f08b123515771362cc478a320a17a32c1dc2c88f0d227c32c4f22c1846f0f214e518539360a7226bb85611a60ade19b28c950a71fc4cd570c521c4f5bd01d459554a194f38206a195a92fa594599252ae21c2553d2666f4949520b798aa2829c519671821fc618a92f6b790b20aaa9292ca18a43b1a12a2ca3f94d18232c9997722653c3d0990fa1d40d4952fa6a4cd0a7276a581d48d0a7314bb)
(br 102
(k 4 9 0x2fa5e428ab297d6449e87517a54426505)
(br 74
(k 6 21 0x15a2a46097704b851ade24c308a894e30c558bd5545556518a4685682a11a14821c9726c5554b01ec875545e8ab11666c998612141165d4dc9593b2aa8c119455c7903d4145545989b10e52c2a89314e1e49f)
(k 8 35 0x11302f4ad1668588f28a19c61d6f18257cd584b8fe28c618ab25e65c48d6711334c2f49f5542cacb8392ea544558c32d6534a293b2de9285c9250a40670d2b39132b43b09f13427c4b8be15a17291aae08725cc52662b232ea9897aaa2acb59671255bc594b30ad44c27ca596736e64cb7a162a6564aa92309744c3a96f2d612ea196715623c9305c89325c2d8ab15c15259cad1fc2345688f182698ac8a9aa2595575fc4bc4cc9f0328b254879102658598af1324bc132bb8972ce25e928ab2b42149f09f13444c5f18a4cc771651652de28c4393e82815e15d232964b4304932d65fc116918652fea29252ca18122cab2662469d84698a2764f95a414a71570a194e0de314bfaae2ae498ab0874f4518cb48c9489ea6659455c5e448d6f5552f12f5ac29c9f14d10a2e4549550f21d43914534c12434d7742cbb)))))
(br 148
(k 5 14 0x25c59614648bd296304c50a798ad498d2724ac658b9)
(k 8 32 0x16b604bb953254898cb2f229c5e8971326688d2fe4e4c69591c15145d87d133256b28a28f25d42a65144b9770fa23ccd2ea59cb28bb6444acd4a5a1d44290514b22617229cc58810ee2acb389f186b79570bd4ac5d88995925e55c61ab629e52d6518d414534851654d41f57d1232165d4a28ad1724a89aaa212abc89689511e5149a8bb2729eaaa12e2eca68255052e4898595135f42b65693d33e26c578c319a5e4ba9650ea5344089f20a4bd530812de9d8979515152513d19a2f4ab92b1822aa08d29c43895052458c0a4a12a6685348d4e4ab8b788b24a545050a308d1122cc669162559113d4cc3349595e5584f92e15e3a8535910852349e8cd0fa1d44486715e14e4f82244b9024c8ab96628c5692b2ec1844284395a2bc9c8bb14e6484583a882846a8a3243a8f60d43e851164608771662644485597a4ac650ab86512eaa8ad175234b38cd125594cc9cd5e4c5)))
(br 145
(k 5 14 0xcba8ab789689532e3142a657a8a2ac2e4302d19515145eaae42cad9675545553910d5ec32533)
(br 96
(k 7 18 0x1d492896840ada4ac17c890292b4bc840a4a1025398a0754955d12523c1052912d25653c5195b14e494b91250ad27c850aba4a2ba82929254234628fa1463149984297626650c4f8a32342144a9450bb2344d8af0ca29cab92e13e55d670fa2aa32c5395a1934ccc39561570ab1cd331162bc1cc7717664a1a13e2b44488113229cd3)
(k 8 28 0x1254cc11686a862bc52ca311e54461821a568c90f21cc4cc7b32e1fc51a964e4434bb10d1dc2ec8f2a24acb309754c5dcd30bb1590bd574aa997125314969a126a4e45c54512b544b304d23c61aae2da494ab0555930d354cb359c5fcb68c92722ec6988f0fe0828a35b4ab11e65cbb94b62d5b086a9632a5b5a110d5ecba8bb0598bb5dc2ed0d314b38d34a423c869452ce4ec52cadae262c42cbb0652243389295e2b6ab8ab09a085ada194579672ae4e4971392ac3397317c56cc35bc25425cad32c099a5a554698af2b49709755c25cbb0434aaaee4bb4212a8285e8be2ee55c751794e49597215a04495a458cd0f216cc68372aa2de428971962646187f15e28c6ac51a7225a5d8aaa52ad8d1a8a15a868ad9a64aca7))))))
(br 139
(br 105
(k 7 18 0x2f4890bd1764fcbb9a52fa4b53d1021065c9290ee17a2260e65949ea5a5985987317a47ca50498e66485294e27a2be0824f8e65dc8991f3044d4b91251729f85385148f93d2f44c87f0992cc9719427a5e9454a4ad05c95a2948f9752f23048d09f27a4e9390a528a27505)
(br 101
(k 8 20 0x8911a60c4c8ad3145485693d23e54ca514e1cc4784181ec835bc218b78de13e299ab13928c6859f26a30caf12a2742542bd5b33454c6198361c5982e2b2ab620c4789f1825e44a8b932a32425c4dc4f52d56c9485d97114e2bc5ca8a1935c4c113d5e4c514f11225c3e8950ca2bc64a0a0c90e628aad88f63454d3d17d2043250512a3349ba4a12e18a60a72a58a289695a30c6484f4af29e26449895172274b38a32264149b93b2b230cc50be9189e8264ad25213e5d9530a54944e9594b42889e91a5e44789503295a6682caa789d0ca6289695abf8790a724a2ecc898511e6484697d4e53f)
(k 8 25 0x12952c3f84f0f21cc13d0527c548b311e18a5784f8ce17a9f84494e20a575390a713f4e53d04e946304ae86d1521cc478b332429c5e89c9666681cc2f43994a26e1cc752b455cc291e204ba8264a70bd0bd1865391233411e0ae3789331a4f41bc7316352d2d14b4bc55d9b2b5250598a3494528a929e6144c85911a5b49f0bea4abc84090a2ca5f4408a910a66c5e85794a4bc9f9b934a3243c8c313e495350b341409913ec99a92ae9e88b08d3043a86d08d2bc3047708d6344a4bd10a0a22f4ad0a705e8ea5653709f2042b55116d27ad489795e25eada5a15a29ccd02ca5a4f4369572b629c408854d41029e877192214ad9794942050509b98227c893144143049285394a1464f9054b42357d1052143c88f2e4bb)))
(br 143
(br 87
(k 8 25 0x1062ec20ccb20a1964f9390479766482e8bd1ec3a86591a12a4e8590750bb2344a82884693e414aa9850e65149c89c9922ec10425c895bc4f53732c30ca70bb11a3b8a597a176958448c9194c513d0a23243146524a66820c8d26c41453cbb2b64d42e8750da4ac9f8bbaf2494478bd2e42cc32c9526427c3288729a4a42249d11e2e45557d12542c3b84f95225e4a8bd0c52345f4cd2b425c4943c93d27c6588125255c5545ea1624a5c8ada5e2344e8a720a30cd3)
(br 105
(k 6 24 0x7d0c117d17a568c92ae9285ea8a1a4276928ea13e3787908f14e5484f93208f1045394a2aa23ca697d1762a43990b32c3d8651862349488113a2e427505)
(br 71
(k 6 25 0x494b32561ec559870928c90bb28aaa9350f615c318b92244189795a4149594e176368550ea13e468650fe25430ccd13a32c25ca5)
(k 8 26 0xa709f304af90b1062e41766282ecc526a5e444862a4a5398609e86d10e224bb314b3010a53a4a5d97a10a2349290b0fa20c5e8ce13e13e204468850aa1b4328bd1126285c93a3986282149f25c9503994e55c4191310e2cc8584297a25ca502ca7e1f4398bd24a0ee418f633427ca69392aa09f852a7aa59293325f44693e4dc9726a12f2cc538430a64a4858832265d8731391946699609f3148297d0ca224af8c9024a3049f54d6d0c14f45e8972f2224be9570a729e5c85385c90a5597617d27c7b19a9989a84f95513655c3ba4a4a42b8554cb25c598aa98a3242546513a334ad09991369c0852b49590511256d5329e17c3699b31e14c3b8690a74bcab12e26c4c89d87322669c59c3c9292aa4e49a96327e25c5495f1064949f1532ec3799612e2a653aee1566683d96642c8b))))
(br 105
(k 6 17 0x2b62b64dc3394514e568c30970ca1d44389d157554d097235226c4b89d3422a44f89914a0fe568a72cc56c5699221a8285c84b95a15a5d85f196324224a72522041ec9b12527d3f27224a2e52b)
(k 8 29 0x9b8992b6132869760521768691214e4152b1331664d88291e0bd16642c4089f0de30cbb18a1863684c9362ac3c85120a2949985d9923343da4a0ee51821a4394f2462465992b0ad2346189f2ec408ab0f232408725cad14a6284694626c2b4cd1642942562ecab9334348917c328258c515248c3b92a06d21c4687910227cb904b91218a2f5370ea5b430c8f08e0973146b0c31dc2c8990ca17a5684da66246528112bb9a12ec528be12d2ecb6892a1a2e432847272ad9670c314a314a712a608224294469763b8b912a334328218b396614c398a30c10e64cd8708713e9b95a18256d3919713e2a4dd8569822943685696628a4384eb524d48299210525a6099913a21c66896a6a61caaa9e2f24b44356f48ccb)))))))
(br 153
(br 107
(br 134
(br 98
(k 8 24 0xa293d27618ca78212a65dc304bb8ab2161694bc4a88724a24d4513d54c959516044955b14513453d290975343264a94d14617cad8872ea514928974dc55c2ad5144c10aaf85f93e13ebb9530972bc54d3d09713c5fc631811794d49292928a9785585f066264489b314e5dc3189f12657c25cbf21c4bc19c8715e24c6d4fca384f451d2f051494c109a28cb08b2b3256c89864ad22d29486592f25217c4b8674fc4a54d5bc4bc14449a7e2bc5f8a309a18d2309faa642cab9512b61ccc98c12c653ca3843a6e216898b7946968a395f25e4dc65d4f09a25e4f84b95e5bc10851a522ce8985449708327ca686d1122e4578cb25215114e4b9672be8984d5dda512f17e25e9285f26e20c2fc9312f28e898b90972ea20c2f8af10224c4bd1317e558278af25e658318ab13f44ca70979160aa568a724617c9912f28cbb)
(br 94
(k 8 23 0xa684684aa622e4ad93708d59c928918ca4654513d55c2fc92b7a0c60ca2d2194972b64c5454b49485152f2ec2a83512525e4f45109534a8982e475145254328510aa5349ea6a0bf25e9189f0655d4a788326e11ab68b3ab62c28988994517e9f96917f2244957d29a4ac2fcbe846aea4dc4da6207e4bc2284b93e13e2f92a4642ac498b493e21cad95729a9a90a21655c254ca92527e51c3195725a56c9e9532f29789190625e6989197603c92b254af13e51c1e8971766542992644cc1)
(br 86
(br 146
(k 7 21 0x54421c8981957f25e5f8679562e4a8a5a22656c5129a25eaf84b4d297eab86795e26c4a82ad3f24657c8598310b4ec6454d08b2544d8735f42fcd30a98c10da26ca29632a29697610e4b448d7d28c2bc67849982332289133242565e56728a27d37)
(k 8 27 0x29e13d19e34d2f13f346c08bb2e628c4f4cb17348c51d312b60bb5dd4f5144f5132fa1474c52913d55c0a36449502792a28c9db06a685a5672b6968a39792625349595b17f14c64d3d027aee42cad8bb55cc186956719e55ca393d08b32c5d9692320742ec752a69782194728c4f43294744c2525dca9a7ebe89f8cf53d650910a30a28cf4fc970fa154cb08722436897ab627a51d131472fd6101e92a1444392d15625c29c650c115e6785314634c5d93625e59c514bf19e5348997d2142e42165f8d317659d1312a67459ccb146574d698324653459d2b1615f4bc8da8b2972a795b27aa88978a88af95319e9f8a75a49e95729e2d29593b2b64a42257d0754645c827c8915215e67992176024658bf226968c1a9a9a8bb8b289510a60c545132566794f29a28c5954719348ca9826d6727d37))
(k 8 28 0x8c9821525c92925a4c4d29132ea4f4214970b932c488558ca1762a46593215e2ec4f8da1522266b4a88792324292308525c1b4911362bca693d1641947d04d89f304890810ea24c458d313e2bc2f8cb18251828a4c4b194d24a65c4497d1521343191310ab7932132558830b61160f4b912e28e1722f92325e1724f8af28c28c8d0499564f49b89111a2e4cb0b488d12665826c37ade2a4990b617c4484c97e21c650cb29c20c2349316528c4f8cb0a72f29785ca161323289e93b25648c9483b8e6544ba865131137594b194d25259ca8ad20ce0ce4989b27622c6595737225c5191a3222fca68a32524fc678991269281849b9262644f87711627a6599509328c4dc735f4af3049502a48b0f216c4895d09328c918c113e11632c5188d13e5385f84c9522ac9b26a4a8510a91321e44485b0ce22c578da1823084a8c11f4c9))))
(br 94
(br 96
(k 6 21 0x4bc4a9572864fc52898a520e6ba95b09b4dce697329e19427c858c925a1952b095534448bca320c2246398bb8572ec9d8a9a561953d12944c1cd95)
(k 8 36 0x8c90e2ee0870ab15a59cb998b2ee5c5354652f12a5d43c9912fa12ca795926e9f855a62252ad8494ab12f1cc448491724f829c4a95a55cba8812b6b484f85ca5e324a88814ec27c2544d41cc854bcab0ce6281f869943214ac8438a644c9d8c50ce55c9315d14a17e9a9130bb11214a948b91351cd2f0cc0972b4528952f2564a895b262928c926e654d29750ba19c3c8650c91bcce88a0ae1162ec3989b1525a49888914e5648990e10e9b9634b40be5652525aa68548bb0e625c2ad6f0ab53c5793b0ab1bc4f89fa6e276b1a7a03590e2ec215791922052f08a1723795f0be2fc4189305f8ab54c7315e918979191065d45797f2262245c96325a51cb889f26e50c9896929e8582b55313e42c98a5625e0752b454d371724b89ea6217e4bcbc96110eb382713d0d44f5a52261e44a8892ba1bc9585f0da5d48d))
(k 8 29 0x28c0deae84bc4395a32d290b95b49c93e2562489912b2ac33c4f90a27e1b5370ca0b08c4a4a654b912528c9495135a96899156214b69692a426e4f92b5c45745689f2544945f8e625ace825451a4a54c329952e25a4a89132b22157d1256941b42949784f90e2ac5f4a98a325e27d2504ba5a2156d2f2152649190a34acad4d44d48109f15d0652ac4d4ad34a156a88bf1764644dc730ad1f5252729e84f85fa564684b49ba7e2e48c89b93eba80f2958abb065f49fa4a2fa9e8812625d446a9a29e0ca1465c8bf0645252a53d176534ae9350871224a8794fcb689aa323045348507322440a8a0519561565f93d27cbb84510225a468609352e4328a68e60c69b957051a5a4f4449350892ec4285c8da9584a92b1962346f21613f0da2bca89691222e49f10212e968c111a214948bb272694858528b95b52f0234970c229c608852721ccb693e26a5684fa9a4dc85a8a48cc5)))
(br 103
(br 134
(br 155
(k 8 29 0x32414325cb392525216c648af59444d2d09551442ca912627cc194d2b4494a2976129594a298215a2525c8bb0b66a85d91353c15e648bb5d404f27e4da861943b85daae53c648af28a8288595f2c659c1f92913e16c53a56095256ab94d28e53ca290513e3545d96617617d494ad19219a968b28ee2a24b4890f217d2b4b926228651cc78773265b49fa2619aa294d13f53c26c648bb5d42ee569661aa29eb19471922bc59a0a0af2b52b14c26c63d572be5dd3d0e7a7a25a4a48597515144cb1aee51ccb0850ad44cd3)
(br 151
(br 100
(k 7 23 0x1771cd8136e1e4bf91334a5bc4f4b99692da4fd5b0bf28644c3c87d36e224b79a52325fd612762c29289a8c115aa786041ecb792ad48c115a4ecad9252d21e5570ada7a5c4a194f2d25b456b3615e24a2b59b28653cb69612ce1d4bfaba26a1e5471711350a75849db0e2cc4d9b729e574d38c88b319614e2547b29e5b57719121c22d470ea4942b4cd5142745a495276574d6a5214e698bb)
(k 8 32 0x2fe5697b1166bc4299d2e6644bc96d2c2c08b313644cbaabe0732b45982b4732542b4611611d40c6568b32a44d84f90a3354516166c24abb8b09255142ccb9145226a19712f22ce4489b2325b55d1352c212512a5bc9190b34a6bd7f2b4598438ad57c329832f25b4dd91933634db70a72ee6055b05c4398b32da26d812265d4cdabe4b5a904b88b6044d99b0ea44d4f05c92d53c4154515212e56843a8656cbb02549f0ca57cb0afe2bc4e8cb03d9255fcad16629c4da520ae93a304bda8613a2b460a8a2a428a5699a4949f88b10a4a47709715a53cad9792ba2cc8c92930e9d89697155c2644489f9721f4214950bb354264cb0cd1765684fd793041d44593a17644c6a8cd2ac32d190790c12745d85f8bb2b4a785d99a13655a5a12d2b49f89f1aa2ec4d8992cc2e49696115a94a8e22615a226328d50f24149a88b2ea08b29c9f1a6376609795c53d))
(br 159
(br 93
(k 5 16 0x5ca0a4d8ad1522642b4cd0762ca34d1314f48c2146a89a1aa4ac5993e2ae8593d18756c354cb)
(br 105
(k 5 8 0x125105354568a18a710b25c408d544c324870870ad55cbf)
(br 87
(k 7 21 0x10e14e4accd0ad55c339191254d4608ab15756c22445935156204608cb164ba8574871671565489b1161b4c90871d41924e8f22e424c958cb17f25632c650f25d45592a2568580cd6727c0cd5fcad1562e44ab0e0ea27c668ab31e48d05)
(k 8 25 0x19612a5f8890bf0952e47b09626c2a4592264f41ed050bf1941726aa5617e4c81643284e8f64b9133040c2959660255311ec9194713242c2c94f10e5489f1664ac828c10da26c309920c91aa548993261e43249d25628e5989f2263a84584f97e26c5484595656c51cb92261163a97d21403710ebb93b24642c1f9a70ae2ac4d8d510a12a3a85312e459473342ee2eebf86929a42c7b0cb21c1ecb934e2765585f4b49a75fc53a26196a3889b3629a10e669260ee0ae3d97e29a21c386bf87714e44ccd96f27abb89e0a193d246b3ac64644384f26c56cb3b0e56827a64967246354a393529c48ca397727622c448669360d23a87927a5349706492a19ca39662465c829c29c952ce6244d992304a78852b62e5750a906e26c2b87b0ab19a6494f08b2e41ecad2fc2fcc094f07b324a89672b65fd0509542d57))))
(k 8 22 0x578b304f89310a4b9722fc9e8cd0953245481b95a09f6043b1631726d4cd97f1665dd290459721b45489f27a5d8438cd17c2145f8bb98f20a67d574ac3246089f0be2cc5684a8cd2bc5d8ee1724142ecb356c19c5d90513a176668599061162d8c91342b45dc971aa59cb1a2620a2fc6487516650c18c45882887079254690872a45981829292a2a42fcad25669c458b327dc313215a30415a5c89920a2ee60ace4e83c8514ad2324b4548b30921744c8d26682fd6f32c5841cd5116d4c4828b38bf95a5a4299bb1924c4e58bab1e26459ca89962a2b6aca15a26466966165495a70b34d51304a89d3044c8cd19644c4d0a924a5445757504d92a4e93512529aa1a520ad19a228cb2ec22c4b82389728621cb186d2ec658b30b3254544a905992a0f25c919256584608bb4a4254ad07316626c49a261766684391925a44ca735547))))
(br 149
(k 7 27 0x20a051cbb19d051051e4b089b2724d4a584714e1169e8a394f2fc8f89ea6e6a84148b2144f53103e89f4154d0194d517e51c8b0d529ccd0a52bc254599322ee27e6a83ca5a1aa66866ac25bc948a797e11c29c771363d8b78b91325b48f8bcb324a4b08949aa232a38214cd4c49b93a15e2541aa5989d0f6214cd17e2ac4f95a2320ce9289f97e5344e8a51434f43b9371322b4d3)
(br 154
(br 106
(k 8 23 0x3092a1642a86509a2943c92d0ad1b42b49d10a2c666866902196b08658b611332c4d85692a2144f93d2a432c8b09695a0e68c9512b62328f87913e0e69e85b4ad24ab194f27e5982894728a0d5ada56c408ad2ea27c318a72cc4e9131968c95d4e413a5745496117e598aba7a21492897122698a892508b04a8c97506755c1b47919a157464571194f45f8972ec2e64f8ad079574328bbac629c2e2a19832a25149f84fa9e55cb182a97e44d2d0ad27e5141684d1a62cc5da3e21455cb88a72c6214978ba0cca5a6056d1772ec8993f2f22beae88551c2ea8ca7225213f33a9693b2c65b4af97d10a47ca3ac22fa929392a4b9)
(k 7 27 0x15a19a9794f28e25e529772c22ec2b5450a295a5485f49517d464b917d2042944293e11309f943584a7995332548ab31e4ec4bd5114a15c5849f2b42e4bb2c651c66569059d7f30e60d615f4ce8b097f1728c8811169684f84649f2e42bdad09524c5f84e9561563692d0a193a9e89689d2a42e52517924a428cd41415259c187495671762153f2b529))
(br 89
(k 7 25 0x56851c9e90e1ec5389f3542ecb91560bb30e96a2625e4f4652f21292ed19125172c082ecad644574488890ea44c5d99215a27cab869a7a3244888b14e19232afa0592b45c8820bb4b4328f215a44c9e93a1aa264bf0ad5340f69e8369768284889f1aa274a38ad25428a438a906e11c3b8bf0f21f448848956204a38a71572eccd)
(k 8 32 0x448810b49aa25e13629cd306a95a1643a92e96819cbb0f69e8ab0bb2fca903795a48892a323044c81d4929725789e8f205f92e2bc8f89b1ec4086d194252548ee17221c3c8c10da4f48b058d4526e51c6509221c408bf09a6444c8ab116668a28668872ba9691315632c22607b3344532a4f4949510da568d314532c5592e1344f9790f246444829ccd1366a88b1022449d02a47b13a3344c93d26e13e658d512626c9710222c608bb1f404985d1a65495a579131822fc5592917632c8c8893242ec579912f22e48c8c113227492aea24a2fa5490a13e214338cb08755c4887715e10e4589d0f229c568cd2944954d0ae90a0b9972928bf354a68929824645789e93a335050668be8671ec6595d15654857102294b487913d414494b90bf1823345c9690f26a845a8e0f6bc84b92546495)))))
(br 95
(br 151
(br 109
(k 6 15 0x112a2833a1a5683993e15a1ecb304b8ca538490c915c4b4af0b4959272544a28b3314810ad15e5583397214e2eaa984b9665a49f8399560ce5c83d95e5e84b4ad08694b5844d94f272544aca1663c2b56d2f256c8d)
(br 156
(k 6 19 0x26a0c513d33465aa62158127629cac9132da2ae15a9a8bb13e34c608a710a244d50b35145c8a90fa234b7929)
(br 134
(br 163
(k 8 28 0x2b4b32ec44cbb9aa2d24583790a2fe0f96f0ad2de6845c94536676c668910360645d8a709917c6a94f05f66c2b4731364b8cb0898de5183304ba8a15a264b78bb0c6214215691964657703ca4a4b45c8a32250b0b78f20de6a4bb16d4a45b4c8aba5e44b5190bbb2254c6a8ba8ad5e52504593e4a45dd2561c4b557226608448ae9822a4669252ac494ae8cd10e2cc26c5a4a715a0e4ae8b32ae234bb1614a419c5d89f25c968b0a321b315a2f4489bb1925bc8b156b384895728c2d25854542ca9a7e2de1aaae82a419cad1462ac2cc9b5845e97b182a286a8bd5e42ed711736ec2cd4f125414a995714f4b4514b79a92f228c3989b2ce29d690cd2de54c5997b32e5cc398952f259c5cb1646523)
(br 191
(k 8 27 0xc10872cc112338574b4aee1ccb083728652c19d531022762f840b664b8ab06762c6583994e0be1cccb8cb1662684289f9772f4d309753c9f15d2862c25753f14f30453a521a6578a7a460a29352ccb388d1ec2ce3398232c2982f54548cc917716f4fc6a98112a674ca9352d25e4514c3aca10e2bd5d23257c5a5290d350c2cd4f03d92e8995a16d1022a4d98a718c585873062c29196f2a630e398ab14b62c25caf15d44c48d4f1771325989f84392e10ec38ab6dcbb)
(br 184
(k 7 19 0x17529e24659c6486494e2ce37a8a334d28c9aba21c322b394f5a43254b1912cc52ca995d32e136b49bd246968cba32584143515692969a8ba84497927618cb08bb1aaae9a12da2e4b481388b0c65ec438d30ad25cdb8b30b31342ccdb97615a5ca8a27a0f6b38cb3524ec5c96115d0bd584970b953c9f044aba8c821c892c253c598b927a32d3508b13e2cc8c8892ba2b4bca96bb8a79531674ed57)
(k 8 31 0x1452260b319c4fc8928652ca79a12d22ec948116579131769f8b30ea4ec94822ca712a1cc598ee2aec992529ecd84a9136dc2bd6d2162d24f4b68513424a487196648ab8be27a5152310b2ba55c9704d9764f80ca548bd246648af1251164ec3585b08b13221c490ae4a43c86f1231ccae98f09a26c5d84c92232e4294b29c29cb92da07309a1e49487719c579451762f4b31a628a574a795725c514a78b929634c4a93e32d7706487366c28a224a724a714db94f16634aab88710a2e4918ce34c4b92d2b41124f4bbb0250c9d94f2ca644b68cb252b3827a574953249482b55d4945755709559ca582aaca4b4c1))))
(br 154
(k 7 19 0x22c5787320a335811a92d25fcb30b32ec254811815c4204970928ad4fcc594333a5b4ba8d33324b5470bd04497a55a262da32eb0ab61565854f09f10a3357709f2f227e5685e95356c828bb2e417a4949f09f5b4ad85527e5d4d6891171172ae81ea7a1666682b49f10251c668914b42b4bb354161192bb98129e574cb8952ce5fd4328e69425d1f33a2da5a4648892cd45)
(k 8 24 0xa283353d254969251675fc94826ad22cead89185c856a4664ca794311aae85caf22ee4a8b6851d250ca55cb30a348cd509f12a488cd12d3140a2bba3224a24a919772526489296756c2866a97528ab880baa46b38dbab6b89252aea98cbb0e6bc0d5771469e8575455a4bd1252b648cbb12d09197a28c4c88125227c32a4a334429a112556c4a96932a15ab28bb2a459c9295b30e51d051193a25d45189915211928a5dc89b6e194cd9752b25c4c89692f410e5e8a92a64ecac9d12de10eae856b7628aa3a5a24a4a851d5d2a2514629714146dc4f8cb15a2bc538654f45dc438a92325a4b085b15a5d8518a93340a9b1292a5a24ac8892a522525d4608c5464b48928ca3224649520a0f62b44949f2ae9e96623215689a160d558454d5d2ca5649d98b2ea5c4a88990ca2345c9695e44f4195251121f4468c513d07b15e5595b2262b4bd0ab15c2d8579465e428c9f232152948bb3253f)))))
(br 159
(br 163
(br 81
(k 7 21 0x24a17a9d92d1aa594c594d0b79732ea2649a89f4ec5e5671614c4a69652d2868b096742c95895ab21722b4628929aa4d57705caba15d58486a8a3249895746413b43446a462468c9311232e43352b26a4d86a88c8b62f46450b095324608ae91a26259a2621a514ae91929a26d05)
(k 8 25 0x2ee2543252509e11a9d8b926a2bac089b12519114cbd0674146282b46721a35449a3204da4a2e49f2a642c918a911a2b4439762762e42f49b5bc4b417629a1a9885850b10d24c5e96f44c42c438b330224c650b94ac1823194e33424c2e45d93b0ca604668bd12e65d251022e6585512322a28295904389b49459a6a2ee4d48c8814b42ec5992d2b24c44350511a2545693b2642264992520a464d50ae99525a928a9a62172c585f09744c648aea7633886a9aab8145570cd1aa2628991915732292854a5a16668d4517f54c5cd0508c8be9a91609e4482988626cab059aae2644f8ad27642cd30cd021c8b2b4514bb16f27c27c5f4344084f972276548569a62accb))
(br 109
(k 6 15 0x4b8870670b922c438972b44690504b902628494b91252f43290a04395a494989792b2254652ea55c4290526415ea299608519cab)
(br 149
(k 5 15 0x27a216868d53661ec9f3162cea78af19a55c22c85905316216579562e49697f)
(br 100
(k 7 23 0x3364a58b27a28c4ec276bb94315e538ba98226ac39450af4f4db8bbace868a9ae200b48b5dcdb99705763d0d16632cb88ab867057ca71ec6595e214598ca53c4f4aeace918338cb24a24c428cd0a30dc8986f1dc48cbb10d17a57c2b93e1931254ecc495301e5349e9050663349198f14e15d572ce336a786295e26c5d9561260a709a4146288d12a26d235fcc997110a50c1431ec9509a3145e97f15a224ab0b62ec6583d8ab27c870d49291dd0b)
(br 184
(k 7 27 0xb364d3b2169694329e604af9592a2594a69452ba254bc8a98bb2ce2a648a7a05ea7a4fa6227642cbc9321aa4649697212a314cd09148c2e4a90ca26210e276599aa44c2ecab0d563c54896a1631e8f94d2f22a64f44895d464354a2972276584bc93d25a9a85c8d5544ad17723263cab8b911357d05)
(br 179
(k 4 10 0x276177574ca9352ea544b2a4a11685945)
(br 219
(k 7 32 0x48c22c5d8548ab86511a5a4dd8c50cb4b45394d0de3542b8932b424abb90529a65cb348c23291936176c78a9956bf98705c976858a19a626a6544684d55d34662c94afa09767ca7a5a534a29512b65bcb29692e66ac65856c6593554c93017a458a728a544c0aee2ecb796554db30852c217d8707b414196a99a62cac78a995666ca187727c9e8858b311a56cb293513e2aca30ab57c57d13)
(k 8 32 0x55c434a725261c5c98b15e4c42994f22650c49844c9742cad8abaa62ac14c6b425c1611724d57d2326457738e5445393b2ca12aabaa6cf9132b42ae438de1264085dc5c95a1584987b26a6589184e12316617c4b82b434a29132622b457286056899494468cb14f2e48c8af1365d4828a71229191319c11315dd761c1ecae8991025d4b48d31362cd0b00f62145396943432a465690b20a5489293121644d8f0214ae8bb11a644ad22c3786309e17c8988117a65c5486715e26c9d8a72ac2cc2ee2d97929a172c88869325ec0995dc9718c4a84d49732c14cb32ca26d53042a762a44699129c2cc92a0a3025dc4c9a612e53d6f09b2ec4ec929192d2644829d71525745db360a695d12d14c7b2b612a598bb28632c9714e26c2ccd32d2cb8574baaa6c7886a162762ccab27d7f))))))))
(k 7 30 0xc39530db59c0269b6204670f24c46098b27a53c4596f5dc36d3b16723427c9731218a15136d0524a4d4608488f21b6458af54c5345494548c36ca9827c91ae2399b766d9316713136cc909f2ec15a4c4db1534d4d69890fa2345d8c927aab85689532c0b35c593010554c9f2de61c8cb26b89a92b24957726255c609233541aa9aa7209f2624f42b4c154d2b19a09b29a9598b29e2bc5e882ae2324898bb1521dcc198f2464ec4d4871b627cab)))
(br 163
(k 1 0 0x0)
(br 143
(br 83
(k 7 20 0x3141aa3149f12f1bc5584bd5348cbb0bb2bc294d327221413e4e4cb27410e6a8af0f64e46495220a46827ccb17656864c55a0a59c6aa5627e5342e45696911232462b025b4319132622cc699b616632ccd08d0ad35432cc50912cc9c8659924143b8c11365cc4f92b2541234f4bb0db5fc4f93b25e176928c9119304495671694ac18c4389513a22cb315e1ecbd)
(k 8 27 0xb90b913a1969e89195a5994d0cb33411226c458b913a3147b4ec468cb87916648cbd0ad1969b89512517a15c629350bb2cd3f12f27e558828cb3022542f454a4a4bc9c8514ad334db0af0c52745c8ab1b64dc69931182137119262494558990d5304274b91221226292f0c64baa63244146295e36c27473272598628ee26a414a90972324d42ee2e48c8d30b24c5533543b8731922ac4c84b98225e42852952234bb0628b32ec978ad17227a176978831562147912a5e84f46713a4643d8ad1722546d84f46a97f36e36c54aa64944596f1762a6ac8ad1a6658a99591374f44aa0a1dcc39674fc23441462869a7e4b96f10a2b4649390ab18a234428a915a2e49c8c1354a584ba5e18a6d87317a9d93e1051052bcdb29622c9e8cd0ab2ed2b))
(k 8 27 0xbb1252b62ecad25c2f816c5e93b1461ec6f14a54c458b329c4fd870b348c1761a663ca71161d4339671bc92aee2742e469a162ac0bd21a4945995a5d8cd1713143285308e53cb38a321c14e6999214e494770629664949f0ad1713149286684fa766a45d8b8a464a49fa1a10e28959015a4c992235a919a5484f91625a4d4ae92521a15a6689eb4e1442b4a92cc2244b44e88925c4b4650a998a828c912d29c65d6f10d2a42748688d0ae4d44395a0c5204469292ba2b4a50b33357f0b48a50c527446ae2324ae8ad24a3356732c434264bb0a72b45585e972495570b3897434828b324a4a89a89a9969c817125d452de6695b2461cc409572ce244448b313e24a234c912a4d44b4b91351725e8ab14513f4d4a309d1725bca28ce12e2b4448c911a48d0d1320cb19a4e8810ce244448b90a726c8c88d1e4db))))))
(br 156
(br 130
(br 109
(k 6 18 0x5c84289917e13a4788713e594ab9354fc32ca30cf2ac50ca59135f45bc9713d51455d530468994fd2d0af0c54fd37)
(br 140
(k 8 30 0x4693f2e25a52b28e2cca98a50fa53c54d3d09d33c2cc9526a16f4fc95a9a2a622ccd0679669195d1355f4182254a58a717259a2612f27c9e8be8c12cca389faa655c2cccd3544ad6328a12a0d768cbe8cf11e27a5f8c997d2ca48c9792b28e5d4af99d06f176b78baa962143158d11a1029f94ec09350da2de6695d13f1a62ed7f13d2fea785f8d314551d3b0a3906b185f95329628e2fca709d314d09631765d42cd6517d33c314678d35bc3684eb1635c29c6794a898468c9aa62a6a394329e4eca29352fa3342c95d0a9a964a99633a58c2c6b795313eae93f30231ac28c69024d45c57d2e517)
(br 98
(k 8 24 0x4ac5e5170c9a5627e35d235c44c95b4f44e8918825d44dccd12b5342f2958bca46ce84ad716d42e2a98c319628cb394328e55cad95115e27cac94f4b44f4acb5214d5c4b90d70b91ae1bc2ecd545c1b4ab28e56c1bc9f12d53c0bb2b28b8bc8eed1a6e0812fc6b95b0dedc89194f2b26584f84330c1024dd3f1865ec959662464ac9b936c2845d7902cca72f268c6594f2b69e9371374aca589d36a674968af5c45c975276978a785fab651c97a6a027e46b0a4d441b1a958c2a7a274be97555414b4f4299571024fc918bc93a8b86ba5622e9a836a9a0732561e99d2f24d4ab94d2fc95)
(k 8 24 0x13a30c658d714622c5d8991222fc468a90bb16413f2cc35a9f8b2296b88c91792bcb19574f45148d1a935ca6833cb78765814fcc49594f46a9714ac4ac45c678d510a4bda9192274a908b95eae8aa95d13633c1ae9e94d28a574a3ac6ce8694408970af33c64a7a6d46a89b1665758506ba2e18b2ba104478c926e33c104554f44e86d0912bc6ba7e2145e446a96e0828a57a2e6592a0af29668c4d8ab18628a538c92b62cc254970952fc6a86093a9e8d310a634668ca0a690211a4bd794acb88cf22645c918aaa8627e4a85d0fa2ae554a68a90fa614b795928aae94f33a11a4fd3709f93a1f48b96627ead88ba8e0bf48d7d2e44bc14b0d333c5188545c5f8bb5e453432953294ab93f30a5c95b4d41b4408a90bb1652d))))
(br 106
(br 139
(br 150
(k 7 16 0xc552cb19a928e19e2d2b1856a964fc60a322da9b89493d1353154f1651655b4a393d34214ec586d55ca882baba2ca3463047513a1b5310528cad684f98b2a43529a95d26220829d6513733ca793f28e2fc9481bd9311a6345faa248cb9)
(br 180
(k 6 19 0x1571962daa5891152304ae84889535a4a4b796513e4fc4d49d0ea232368e6ae2614255310cb6345b4a92b43287d)
(br 210
(k 5 18 0x9d0519474642fd31514464413826a4234b918a26ac69290ad1b4ae8a5af254432975)
(br 79
(k 6 16 0x1725d8c50ad27e2e49a97e25452c1655332c29c7f2de11a4c4c31060f659852d4558c15a5f92f34c2fc658a51a64acb69310f62325986b0a52322e4bb08d274a30bf0cb28c958d30d32b4368a92c62329a8e6aba2e43d)
(br 174
(k 6 22 0xbf1a61b4419752a225c658cd186304372988911022ec4198911e5445292312e304658fa2e4b188513a5e4be935)
(k 8 29 0x32c18b464468a91574c4c34f452c8b1a630a34cad021c55cc315a32d3f2f61cd3d2965446983484fca71664ec3591f1a64a4591ec4092b0ea27a4b885095244bf0da17519a8c8a92942aea2a460a72fa2541e85faea244a589d2a25c49ba7a1d4469b914a1b4c102895a0be8c2a329e93716658c592be52ca885288c91ab886188a5388c92e1b45497627e32a754b794b1765d42eca51132b4d09232c68c97d0da2ae11a5d98d10a1665196715a58c369516142956d3144c452d7d28a29452c4e8bb28a12a614c111e1b51910a6356511915a07a29610269853a7e44c5b4bb09532d190512453d097182244698a50a42b4a90da678609312e40fe1b433897106184b18851768c8a51a627e4e88cb7230c408911520ad464b904594a2964a89113a58c9f9511a66788c8c31762fcc518d19535))))))
(br 103
(k 8 32 0x9d12f5744a8cd0be8ae21c978b7aba10e1595902b95a9684aaea12a1f49f09f2566348cabe2ea4b4528ad13e214b90da9f825eaf95a334369752a43984fc955e414b1b4de98d0821242aa3218440845aea0c3ada599430c26d45134a276be95d10a274489512c634caa8ba8b34b44b4a913f2ae34d8514f4ac2752906d1528fa6a17227c988cd1631264b454877176334989231a61d44e8692b43e84aaea20c97051cd34649195f0d34c4958b38a72fa3387312b25e5c4a394f2da52c658a922c2052d1555744b8834f42e545)
(k 8 31 0xad2fc23247cbf10e17e8986d13a17e5585f91a4f426a5f847d3513e15c4694e19cc31130bf4d54713528c4d55f07b42c47c5c89d1962265653d48c2aeaa9355744656925259427c859230ca29cd68c127a4d44885190296848c2fd471825d43695f21627cb31222e4bb4fc0ad82c8c31fc408732a2ab9af18a5fca28652ea4b4b689f9465989f93e12254cbb1312e41952311a11312a9f9825f85399614eb7a5e0955542d82044f8aea7a47ca59712fc4a8c308a538aa91e53c2fc5708b4b43687714a274b19350bf12a29cb189d25a598834ac27a14e42cad2fc5285f9722c64b95310e5149a9a62fa4fc4a84a92e514a90be96627d37)))
(br 102
(br 109
(k 5 18 0x9894b27a46429c8d2468b85799e4ac2bd5d046a7aab859a3e12a9f8594cf534428a298a19e96953)
(br 139
(k 8 27 0x14a2a646432d312ded18204bb2461ec4589d2a22ccab8de2625f94b26a9689a99e324bc895032cab93a5bd192ca113594ad09d3144b48117ebe82952d12a594c68851024c55d04a9961345d88c87b30a47cb39432624dc458c92a64bcad1021940ae1968fa32618ab91f2fc0b24698a0854c42888d59412a8c9530f65bc678c5382674b294352d45023e4aa6e4bcdc95d09a2a43ea7e4b49187b0c3104958598b202353725e4a89d13224437a7e2a49691e16632d310548ca5689697e1025d84b4569965285f8bb3245f4cf12326233c64a8a16611a654bf19612a618bb065a8a5687d0ca4b454c52a7e274274c54653d)
(k 7 23 0x12e8c95627452a7e18a17e2ccab9472c68c84913a5f40b3464648990dabe8a534e8f8814d44652326205f95654c97a7e114b294b2ba58c518a54f432cbb13104f52f1665f9569586151f18ab783244689f9869e87d102274a90488a911e5f8c32de1f4959312da9685583153d25a4acaf4dc1d429a558a52de2a44b89ea6e9f8810830592952d10a11925454a6a678ec91919e4c545)))
(br 84
(k 6 17 0x17212f2e46b8bf5549585c9d129e5748ba620debe83282ca3a8a229cae97d2e59513f26c33c591b60cac292913a1744fd35)
(br 98
(br 154
(k 7 18 0x1570ec2b4cb25e0b32b4ba92d23e5b4bf1462fa5c85997617e6d897a9623e4654511f4a44bd2b13f113089af29f9675f4c29a71b62fc6152945c27e51d6709d45c968ad2561ac5d8a322636ca9ac6052a764f89525e2ec8989f9672a25e44092f45cd7)
(br 143
(k 6 16 0x14e5f81653d30c5c4cb05926e228608da13d5c52f0ab44c0b21fd3d13a27ede8af2da4dc3999d254117464328ad1829e96917e20865865a32a685faaa2325c8db)
(br 109
(k 2 2 0x45c5152f)
(k 8 24 0x1714eca98d717650c4e8cb4fc9b9630eca6e634d489d2e229e5f89b1ae8985d8bf1664eca789b0e62aca317152c45d2b1293824dd9d15313a9782fc81554ac82ed172ca5f48593b2865c44095929630a659571175bc618bf1565a4ad89d5b448c5c42348108111a29459192124328578a56a51711722c0810da29eb89b94dc97a2e58c0882932c4dcc68ad2b6102c295712e102378a335c4ac5e4c12fc4dc2cd2f1cc0d75e5370e61466488b17e2ccaa89b93f29a5d57d25435c27d3f16653cb197d22648cab05e4cb3462cc3295745caa86f3524b44d93a13f30a20c648bf4ac598cb12b2ec4fda329616d2ca969a51b95f4595d91d552c64a2e9481665faa630c2fc89832c9d45c56a7e53491873060840b0aa98492e228c568732ec6b9634653d04f9ae0d744c0957125628c44c59246565170815544d9720b90b30a54f45d523164164c1185254ce8204af17e52cd08a313a8c8c945cad96929a55545))))
(k 7 26 0x13d0cf17642ca9a5208998d45d3128659c5b52b26e17e9e9595940a78b29f93b13255cc594d2525faaa1724d94b07b2ca27c9f8bb3929a8aa8be8ba8c82e57b296304918b2a7e2ac6796f2b24f49ba5e18226454cbf1562ec658cf13e1165c97d05d4d57115d07533cdb09a9531224ec46951614c48b2a7a42cb494d2b24bc17245ae268444d19065252228c2aaa26427a4c4a55741961165da2e55c958da0cabe85f9564dcd7))))))
(br 107
(br 94
(br 96
(k 7 20 0x2ec194898554ad6dca797b2a25b46989fa4a1b52f15326e42c4990d11a1bc4d93125c0579123294f262aa90b2521d5750651131364953f2f655c378499a613f48c478c311a44c5dac69e88996321629cb39750e65344d95128e4f4a7aba0a724a1b4ad27c5bc3986d1065b42bd9529a724d29571a62ec62c4517d4948995d1535d494ab20f60f25789b0de5744791913e42c1f45693711e2bc929234bca5)
(br 93
(k 6 22 0x4bc29ca995145c94862a7a17c4b82ea8e1144dca50c631e918498ce06f4bc52b4a11eb194d05712e29c548610e62948718626e2bc98a1606a0da23c468899121bcad29a30c859560488b2929551121d479)
(br 137
(k 6 21 0x15621c8b1061b43c96b1521bc2ac6991e24c619230b91522ac418c30de29c6996f11e4ec9715754408a48c9a92ed2856a5205bc8f14a67c9755c25923262858a9ac60d342c37a6e0f62fd17)
(k 8 23 0x55c69830cae9a627ca996922e0a7156c7a7e62c57a5e31e42c8b88315e45835ac618627c959171cc5153129a0c61cc3792315625c4f88d05d13c34c4b88f15b1bc4d95724612e55a5e12e8594d06b58cad15b0d312324c8b8ab2b4b6857a1617cbf05d0de0ca5389317e2342a89f1e4056c2f4bc9724658d8f13e15906b4ec5f85f8f224c970ae17d3f16353c2fd4d05689e50c2285d0da15ca78532c65348b13f2ae3389d8c32c61e4918a716c95845a2e0b922e2944889f2ae25c25ec7ab66986b18f25e55d5314e24cb192b0a992e6cd232bc2fc978652b62acab89f95712525e698ab14e24ab1b1e0b25747918425eab9170ea25ea194526a61c50c9ab764ac565631cc20c1860f2a6ade58c4793529e13d570e645c978aba46d2857434d774bd0b1ec12325c4794715b4fcd2a5e20c9b82e4d311620ca90ae24c53897a1621a3084bd571261e4449631064dc478a71562a47307345c87))))
(br 134
(br 98
(k 7 22 0x414c11291ecb99130bb04bc9721cb4830982458438ee26c3494f15e56842c5d95a5f82f9120fe1a4a787b18217c3b8af17e15a4392630c22c21c498bf11258ca795a2bc3495610b2c64b94f10613425c77136304991051565c84b94e05f89b1dc990a24d45c85915a24c438559761263a84d8d24dc469461462345786f1062de448c30972fc5383d97227e2b8ab1351cc9f)
(br 96
(k 6 24 0x2bc4989f13220c8b17e44c3c8234af224268a72ba15e5c82d1052ec518194ad17e44c518ee057a6e828ad1b4c68430b21651b52504b8d326e2ec518932b47d)
(k 8 24 0x2161525c85c8f627c4885c8d332c224ab08a27e25cc30a928c152479231221342249915628cbb0610b91d4328af0ba4f45f87b122114590bf26c21c0da4b9630fe64c2d98f4fc9b8a713608624caf0af1cc1121531d5130ae2442292b1b411e4b87f15e15ca79160ea46825c8b2fc9e8489565d8988af05b1b432c9711221ca901b4971529f84b8891565d85491e18c4d8a71232bc4999e19615c53937082494369a608a22ca31510ea28caa94511233c4987d0d22a4378af11a0da1a8632e427e48c16d2f112234bb06d2e45bc7b1131fc2ec5499e16312657ace0f66985d94619e15c3989194634c224af2fc5509face5643792f0e62c25189b9a626c9f2b422c5c8ad9964eca387325267c5f8af1460bad29510bb34d350bb97226c618bb1a61dd05)))
(br 98
(k 6 16 0x15d3f04ba5e1768b97242c27c4388a12945d630bb1dc5bc8b8a71062644d9634dc4fc6109b2ac264650a51122e45da56176ab85d8e612e4a535)
(k 8 28 0x9891e664ab8af28a15c5593705ca2e4ac6784fa4a154a29550622441829f8929462443f8af23c23ca515d0f427c451320d313c95a6e09f45c34d2f14648c679571cc2fc678cb1229a84f92b0d32bc6d0bf2acad04382944395b27e4c43a8b945c2891a24c4c88f156534ad0be33c8597612f2520da0f62b86f07334c51a2e6dc4c81cd172bc22cab2b47704d48f56c27cb914e2a68984514a4dc2ecab22401c9721246d4fc9704486794328e21c8990b17e398cb08713ec59230175351a65d8cb1b42ec5fa561231cd291465682d09230c19e5790b0da15a438449465d4419722aca913709e95345caf2260f669827e979529a88b8fa1bb2b4412620932b5192ae2242b4b90af14a4683b9561a6608c317e10b2b42fd174ac45c7910e328928b689712b2ecb913d2243689908a4d505))))
(br 103
(br 109
(k 7 28 0x1f4a710e0872a5371370498ca548450a25349189f25c2b8578d31b44955d07b226a785ca6a0af4fc479321524d49115726a2bc73054a8a2644f93517e2e447a5e2acad027c7334cb310b1562e43999617e04b95a5bc4cb2e5787d15627c408d34342bd752aa4144587f)
(br 134
(br 106
(br 102
(k 2 2 0x2b8a9)
(br 96
(k 5 16 0x4fc2568b9a62ac4f8a39252a220c2698711619cab83695645c3b93d12e5d8bf)
(br 32
(k 7 21 0x5922655449976544b393d1361a45f89589706d2b4c497d26a544b684b8d224c1b47311317415126c219172ecc48670b215c499352042684f8ad1264d4448aa5541764d89f1063a8ba8ad34c1d42d87b11e56cab84d34a174699511062ac499665c84d89ba2621c9a8972a21a5a1)
(k 8 26 0x2cc61859851cb91361363c8da15c3b8a7a3225c9e976172658136368792ec9e8971124f84f97e1141752ecb91261e45514e2ea25c498a715227c9e8bf22c1360b32eca920a44cb391912619c6d0aa15c5393b27a2fcd309b1524fcb49613424f45395913426d5505d4892ec2ec53caba6e25c9a97131a5448c8bf27650cb38a72e42254708a0b912e5d8a70b22e82a5b72c22248c93d17e29cb889a172aa85615222d2b04593644c538ab13e1d48c9062ea32c2c92b19415c29e4fc9b96344c6d28e56425d3b08ba266995105c8da1a655c7f0ee18432ace2c6358bf0cd8632464ac8b9765449d86528e4bc4b8bf13e2ae398448bf22624c4d86b2a2698ea4f4ad))))
(br 130
(k 5 18 0x4f9724acb086d156106598cd09f2a44fc8b97128a564a888b25e2cc4f86d2464dcaf17e32c2c8bb)
(br 93
(k 7 27 0x10c4d88993d264b30a20c23b85f8b21063695a0832b4870c61630ee264a795510e5145f93d19a5692e0ea06d1648f0942689291208a22620c4c8cb12e21c268892ea3a94727a3785695606a2a4b9044c6d1322ac5c92b2b48c86315232c129ad2ea9a82a41d92b2b4a18d319613c558479725d44185908a18c550f224c6188b0552046089f)
(br 69
(k 4 14 0x32c4389b11234c608b90b220c9295915e11e5f92b)
(br 79
(k 6 15 0x2ba16656856a7a58c30849952166ba96d25625eac87314e10e304419752b226c959172c623cd30ad1f42e4bf)
(k 8 25 0xb32e4751062fc1ec6695e13a2bd2b0c212e4483798213a2bc5984d1064c85913f1a625e3689fa4a23c25cc105c9a689864c6d27a5144d8899822bc7f14f2fc24c8708f27e24697aae13f44d350972c626c5585b0a21844199a1651f4b3025caf2c644c2a89b26444c9d18215c5bc7f13734c15c59106104439355542aa4b8d306e27a3688f07b44ca3b4a0ee24a2e8498d64d41dc9ba262aeb189b90e2fc25ccd28e3981b53f0e626cab88739a334630979631255dc539234fc4fda12e24acab93117e334ac93b2a253c9e94711320d5d2b415a668b903d8ea0ca2fc2ca4d51328a55c9186326e2769789310e26c5c92e5683294e9f89b92f2aa6985686692e34c1aa4a15a2c85fa5613a27e2cc699630a74f43352b13f42c3995a27a6584f43a86f12656975256aa83790e6b49495e07b24c698b90fa5d4658c315623ca3857a562a9520ae25c578c117234c81))))))
(br 139
(br 106
(k 7 23 0x1fc5fa9622c418a70ce4c4112598a7184278698ad1cc2fc9f2de24422ccd12e32c12f29c9d30c01bc4f9a64488b4f49892529cc10b32a44f42cc2cc8993a55c5fae24d4369192da58d7508308b2cc20855c6f23c224810b31e42b49720a1666689f17e30c6097611617625ca914e4bc9594703dac64f8899660d68c85d827d631862cc8984f0e60f42ec4d52c9f8f225620d052622fcb9)
(k 8 26 0x1660479665953d13711e1ed1303ba269784bc308fe3286592e122194b287b12625c358e6568c305995e5382e9820d6408b90972e630c5d93d27c20c8989e0d632c32c731861865982e9734bc0f656a262044bc3996512625c4f92b2ae6843d8a71664783d92313c29c3d9120972b43287d1262cca392b1765c9752a4152a28b91454bc2089f059a26b293a07b13717229caf0fe20c4c8931251715144a535082598a2929294ad1822524f947102698b191617727a528b327e34c488c31522bc494c109f10656c8995929e5fc4b9630ea644c292519651c5d9128280f69eae25fcab92b2c64d4368811612947909f95b27a569454c4232274b30fa24c4b8af13216624c2089112508a4c9350af164ad186204cd1a11321e44487d24a18c608a712e28a5492b13e22c40975172414bf))
(br 149
(k 7 19 0x52a7a0529669f99a2e43549f13f2fc594b894d26a614c192527a82827c66a7e5689f8b913a4142b4cd1aa54882856ade2fc2b4990fe30c22ccd0832e455a8e0578d32aa1b4ad13a3482bccd15c4489fa1630c2a4d509b27c30cb90f214a1726aa0a172608334af29d37)
(br 130
(k 4 13 0x14a4944f8b94fc3e8b199a27aab94f10651c9196d)
(br 84
(k 8 30 0x13e0a58891d44fae26352f1570b326ea2819a328f61d49d84ba261f44493a16524c898659663f821c4993a2a84c5456545952516124a5c84f4650995144f887614196194b497d31a654ab94f594ac8b91b4664be93713e9a8b2a5206a1548f4fc326978e60cd27a2d69b8b912552cac91311e1b49aa7e1cd630578cb4fc4386b17227e048244655644789a97e172ae873252aa842c488d30ee4a49a8454fc21d2f2ecad0cb2942c65a4ca90e167584b493b26e8994f0ca2442b5353526744d49295103a5c4c88ba1ac2e56d2b26a89f8d50994944589d19aa3815e34c1771d51307648c9d9372fa42d3f0de52d611454c45f9290cd0fe34c5f9130d30ba4c97b33a4c4651763923995a03297e568732aa2acaeb0a25e1743586512e544d50d51835849497d27627d6d14ad082e44d89711e29c4894f13d2261941b0d227c4e89e90e1599d0d6054b692519a2bc4c8bf1311f575)
(br 174
(k 6 17 0x1251a62ad2f2161e414a2b4859654fc4e89785c8ad0da9f9aa2ac33621cad5f41fcb19610e6b385ca8e0ada7e568a70fa555292cc4fc9d90b55c2741b4ad25c4d4928cd2bc33483)
(br 184
(k 7 32 0x11e26c4384f0ce59c558a710222c5c89f014b2ccc99675b52f2264eca886135416134cad0c222ca3a7e09b4d4810ad674113584ac93b2a26a947224c286527a2ac6d09782e95a368e60652b49105730466ca68cb2ce194558770fe4c85d88f1f413f4dc3996621c52cc30f2294558c11724e85f8ad5bc42c539513343344f8669763044c9350daba89b8d320c27e0c26696d2621e45c966464558a710222caf09f95a42c4187d26e29497)
(k 8 24 0x30a4d4aa8b913a27d3f027d374d42ca5849896d6654b2b21374fd1327a0fe4d4cd02fe2ba7e51cb312e4f4d28d36140b2499631a6b789799928e5bc4b8ee5682b426a56856aae1e5611375544d48927a4c42b5252cc51452c4fccd5846595527a4c444af65bc23d291822e4559762aa2edad0598cd0d213c5f8a70f6304b7897494810a399a3044e8cb0f642c8b022ca54fc4d42ac2da5993f1129a9512b255c3997236844c6d68427c9d0bb3043282b92203b89a90ecc8a51120da338a38e65649e9662744895a29627e3694759c2fd6f05733452c5d90614b1b44fcad25c2e4172b09670ea51c9895527a334b35d4d5)))))))))
(br 139
(br 95
(br 89
(k 8 30 0x23c074990921842185b0f21fc10422c9924c2b44c8570fe61c9da8e134574891523044344944b8652e2134adaae62865d891ec25cc30970992ec2695d11e2a4810ad1cc264a30ad21a1944fd7119a5784893e0760e65697a15a2eeb297526a27c2b52528a182a385689f56c44ca397a1af56c8999aa582bca58cd13227cbb8a5976929354ac28e4f4ae8790e622c578a92564c50d2321f4165610a32f45f0bf87b56d2905ea4a698869470593350503a98a24a28c28c308971d4ad0bb2046852b116062c597508b146898959a628e2b64493e17cd5)
(k 8 23 0x14608d1324595a15abb8a893d24a958899252ec2b4a90a72f44ec2ed47252918146488bb3141ec5d1251d43e9290bb2e44785d92b2625d45187311e1d43b8992342524695e0f65484ac51a1a66828e229aa69835447a8e5e8314d526a2ec4784b97a316112244468c515e5e88a14e868b28af2a46086983d91625c608bb2e42343d8a3a523b82a42f264ad63c2b49885f1762f49f04989fae2304ada9630c518771bb51c2b57f0ad34c3983d8990ae5fc578c31a61cd8f09f2ec314810972b6224a90a91f422c1ec970be2bc5189f2f4224928aca969584089f0fa18ad2a0a29656cc297f2d2668b60f627c628548b917a27c4a44b9165682a44b9bf32ea994f0de4d4a89835fc32cab8b951c13d624ad48c12e2448b44c1cc890d517c24425c4595a4982449730c24453886132354d30731163144b85491e3346a8cb12634c4089f2ec87))
(br 105
(br 83
(k 7 19 0x5d95a2649a9250be0ba44ca512541432caf0511061a44b952125294b303049d2c22350510d32cb191920432c8292610651cbf8b31262bc9797213a6185289921c5145987d09d414a31251822944e88318b10e22cb914619c62ccb1862ccbf87f0a527c1952f04c4458a3166448c128e9e82a4bb4357506b2264bc27ca51465685293f13e274a3925262164608ad104d5)
(k 8 27 0x5c8d08cb2cc4686b20a13c5189913a14b2269f92927a5683f8b9176c782fe5d95708e2cd770358bb2b46f05e1fc2ccbb9222e6b48bfa7e15a6cc4dd1327630da12529785283e976ba85f0414b32ee4bd4b0a346415c7d1322ba4689b97a13b32c970e62a46185e8529aa5d8b092f24a1dcad01cc7f2b4a389e15a4985f27c16652c9720c14a4949495a194869630e644c548bd1aa24c82844c9795a2a44988997251cb19052eedb8898d606f2b48287f264c597506592e15ab197609b93e658bd25262c498730ba1ac898bb1724184f8be1132b42f8ee30d6f0c129630c5d97f4ac1725185c97a29613758d2531a0ca4199b0b326e3989d14b2e4ad1252642e52f04c85694a27c8c8a31022e44eb1a4dccb0a517a4389b88d27e1ac4f5310775b48c88312620432e568ca0ba5288718617c434b95c42e42eccb414af))
(br 101
(br 93
(k 8 20 0x4398b06e10e579132a224c4d45708994e2bd4b0bba7e64c5793e4c454cbd9310634fc298a313f48c5789190624c4bc21d3f15e4fae226e10e4f84f95e5c89b85dd7b0c6514c2aa20ae5798b27e56c4192366c20c4691e04627e439050a72da48cd199735664c6aae2102488538cd12c2bd9b19b44c4bc9f85b1063558711e59822653ade5ec4189311a398438a2aa66ccb693730648d4717b22616c28c898a92d2294988cd15a9b88310e24c578cda464fc5994b53c25c378b32b651c5389f92314e2b69790e252bb87308113e2cc5488353d7f)
(br 163
(k 5 15 0xad93d4fc52d732ce4dc4fd591b719a988a597362c33e9f92320a20cc58de13752d6f3061ccb694f)
(k 8 31 0x21c43422c28c6089727cc98b295ea585ca6a1666a97f2620d6122354bf8592d65a4ac94e65c3a89dab628c608ad9724d45dd652629f86286285393ea589fade6943e93118230821c24c9f31427ca30ce5643a85195e18aa287d1824c4274b929410d27cd557454852d0d14b4f50511927e668378e6b88a5821ca327c2bc1944b8d66ac18ca72765bd3f0de60c1bcae9512b65fc4f48748c28c1ec9725254435a2604b93a9f86f14e498d2849a9631a458e609d2bc3989f14613e2b966022b4a5795126acd95a16f2a61463593e2de2b8a715312c2186302ba966cc9314b60c28d9b09744c2bcc30e62a69785bca58b3182694d485795a4d46a50d13f614b6ae22965489f99a1cc929229b815aa595b2621dc9b99b0b212cc58730beb786f12630cc18b30408a30f25792215b5c4872fe48c830465991223549492ea7827c578d52448f)))
(br 92
(k 7 24 0x468468ae14a4b95118624c25cc590220a5784b98a5d86298b15e294a39821861669787d2b2314529670ad44c608da18a3a811e6a84b94a5d87d1e45b421c5993f2de58c988a5a9e564bb14f1bc49813c8d23c2248b15a2bc1c93e0ad23c5488b0be1bc4987d0892343a85695e1aa6289f14a4187b07d05925c20c811522b4a31571464bc4197a13e304988a927444c9f8ca0b2a965d9473064c4a89590f62b42eca32ce2752b)
(br 93
(br 83
(br 183
(k 7 20 0xbb8a38cd58c1bd4b11e4bc294609590fe5a4ad953246898929852b663c18d8b11e26444cc14fc2644195e1611051f4971521346098622628c618a90663344ca6217a2b425c8d077294548691322d8379053761f428d31232494488c10c325e5e86a94a22c4c9120d62946a93e0d50d21e42c8732243191320a1122a8910973140de608fa2644f42a4a89932249589923428c898c10ae5682b4973341bca50c327d37)
(k 8 26 0xc195920a2566693d29644cc9854cb0b1a2c2a2843a96316cd9692fe978438570812ccaf0c126409955c9593728e1f48924a17aa58c119a314c314748c355310cd1aa528b18578ad0af2c652d0d18aa887d14a4c48c85699a1dcc986368c4acc79af0ee464978d61822b41bcb897f0ae634a597712e6a8a998a2bc354a50d54d464ca317158c234568a51974f41453115eb289e9653829284b8a51ac5ad230e0952314608bd30c2a4c68a2b36564bf963057a7a334ad232c481dccd27a464b898b0c562547046b2611e0e8ad4a418c3f8af1022246088f1661e48b4fc314528810a53043c86a9512343e86091e1cc9f))
(br 62
(k 6 26 0xad0ae20421c4f89e92f28e3343b8632461fc4389315cb78830cd10e20c8131630d250ad26425d2911a1163044c8c314627cc50aa09927d051520498ae4b8992944bc73)
(k 8 30 0x1261d88f2b49a8c10de1662b99b0d22642f437a5e1234f48d1191820bca50a5334828419290d65ac9188125e2cc15ca53146182964f4d5224498991532262f425e6a96648c5781183f0ce1bc458c10c22646a86315c298a596f20c4986a8d25680ea208932b4a30ad9164690503b0ae668418d5294354770590b41662f43547529e44c519121dc298438b2116948930a98630de48c498d50a62a24895a2b84898614626e5b43b234434c106b2641fc8304197a5282b82ba6e30caf31418214c3698a2646688d14a20c81028c4c8ae1fc3b889122568568da1a4668224753544088d20a4792e08f0bc9790514a5484dc4098a1122044b8b31861b49a84494f52c3141da5e4c4d50bd08906b0a32243b0ee2bc4988b0af14c494570ce112408550291b43548d105304c5152868958bd1821aa8287702e5b43c8a50c515c410871124c8730410891d4b68811324793e1513046a96f27a4c44791911a2244d)))
(k 8 22 0x2ae2e267c4390518a64c4c93f0cd5fcb30b317a9797b14b2aeb78334a396627ca796720ab185e8339664149d0cd44c21a11e6a8cd11a2653f0b355c25cc50da1ec634671fc5c40a24887d11a1fc3392e5b45386297a44c2688f1021e4a312f1660929121ac4388d2443b9310fa2cca7a7e1b43d952092912488a718a2346695e0b30792f4a78532523143d8a910e64d4b22627c14b2de32ac6414628a92bcbf9060cd2bc5e93513e4c48c8d518a1f4548630c52352b))))))
(br 177
(k 1 0 0x0)
(br 95
(br 159
(br 133
(k 8 30 0xa910228a468cd26223d5b0af2e4bb82bcad1725745d87d25223cba887232204cb0af16113223c5194306a4c42a9525742783d8c6152c685693e21c4084c87b15ebf8890653045fccd06095e26cbb14731415a439728684b8cd0ac8ca2bcad1462ec9488f2ee434b306689756c8682b972244659aa12e21c13212e56989554ae8b7b6e2cad09691555d45c8d08ad2449899718263462a1a0ee2ccd50773351306715a958a28d317223c61c8b36c02a47517134d135dc9d97f2b665d5518a4a45596708b12e5c8629aa5141ec5f13e4ac25d4704092e51c8696915a4aca30b907525c3b85f3164ec2e8910aa12ec392b18a28caf17f19cbd)
(br 89
(k 7 17 0x2b62b62b6568d521a9d88710d27a56456c989b7644a28a951c494869762768289d9250f66685ccbda8e62cb595929e59ccba4627a2ac435474ac49495869a7624c5789797665c25c97ab619aab85689918a91afe1554343d95d356584608a90930fe478b299a1828285197a10e65d5b0cd1525585689797648c9d9aa8982f8a5a762a529)
(br 67
(k 7 20 0x15a4b82a50d1055c46282b97a156d58aa95322c2b4a70d312e1acad93e0c5434548b910d2b4948cd2ed2f05495d0d29e8568972ceaa88119a32d231ab24624c899290ce2e4c304592e17c5c87f11226c6a89f296296618d326a20a54869a3256c47a8e17a988628ad8f625cdb)
(br 102
(k 5 9 0x1794d05713b29d2b2b659c338b892e25e3b8958a32b62bcbd)
(br 84
(k 6 23 0x3284c89793b0ea8684526a0f692b1e2266d8811862ac1b62e45392e44c3e88992251c2f8890de4aca189f18628c5597a19c2643a8ee17a36dd10a313282923)
(k 8 24 0x45836d3b2ca51caa93529649424ca18af1462b4b298a4a54d01ec932b50d09728e6a84f9761b6918478d54bc1461724b827891354828bb2860ae9582b44689954ca70929aa698494451dc9f22614e115230be9760a7314c3086102698af0b928c5944f8f612e51cad17d18a0b69294f1dc574ab0bb1862ac2da268682ca4f8755dc4895b29e4a4ae9050b9176594ad2269a85d96b25e64c3d8ad10d1dc6989726a4ec6195b55c51c4ec9293ea683d95736d8f05712e34c3b8db0234a327c458ad0ae204cb89b1a62bcab8a704f1bc28cab22611e6db1e19c5bc628ab252a6855c4b94f0f2c78af14664c33a4612527612e9192b18644d8f0ce28cb389301594e25c618c795e28d6f0972762046187914619c948b62764bc61ab618f4ecd313d1722ac5192b02f56d571ec29c9585b744bd))))))
(br 109
(k 5 15 0x5cc579530568ae598ad91a152495a118a27c2cc5f0c329c166ab8ce166b484b9162ae9187f)
(br 134
(k 8 25 0x166a3ada29cc196f5dc5dd430fe584a7a96172c98a3ad228e918234c105392e3048596916644ca798a2a451cab9121aa5c8bbb2629e4147d2ec0bb976859130bb55c55c870894f42041149129c44c5531424a628b30c352c918cb51c09a608b21022e8628ca59c5c8a90fac685c8c52bc0af1524b8919763545184898246969166aa848caf2d244c2bc910972cc558a70b327c29ca32f42eca58871131135557714e59c918898c1057a8a50d235bc50d69060957494a596729ea38548972e422c518c113e5a4cb2b415a23457ade1bca79992b24d4b09291355a49190b16b0972041b8a709abb9675fc0bd5dc971aa15ad088111a2e45d44f98217a438538c10abaee5e84b90e2045d8b915cd3)
(k 8 22 0x25c568c9849553314479472d25dc9489aac22a6ad8ab0892b66a8bba26598adace0f62a65987f10e29cab86527a5d4579251722043e9a628a2d2554ad8d354cba87d1024a4558b913e548a3a4604c9351562a4bb14659c578b92ba3357b2ae8288d2de2d213b34d5b1665dc2aa3353524a4f4b792355c2de3a9250bb9a6bf834d7551c2ea699aa2ae45aba18a2a64b94f39a0bc9a8b4b6e51c9198b6ec0d4b099328a314438a7116354a9a962ea0f62254b27c4942cc25d47286bb96f2262d2a9b0e0fa26aad92328cbd))))
(br 109
(k 6 17 0x28a9f957334ba95526a5ec3989104ba9612eab94f2f4b789f83a8bd2cca30b330c4c8ad8aaa7e1dccb0bd24a2de868ab1722b523)
(k 8 23 0x17b0eebb8adb1e07719a8690514a4d45e8b619626a568cd2741365eaae12e24a698c120a334628b914a61c9187f1222e2ab8a72cc2ce928b919c4353713f12325c4343265a4a88ae294ad93f2f4d3182334334c51695fc4d88b42c1a62f5551322b43144c953434d286992e14a258628ad1cc1ed9315214b2f44e8810da22cc98971525c86590b29e3154324628c4dc5c8ce1466690e2ac28c1d8568d332c2f89b0ee2162f5250572e434d0514b31452c6b0449a6b78699350a626d4307b30421c7327c17a13e2cc5198a4888689f23439892aba166828a919a618628628592cc2989b0f21743389f93508b1552cd0d24626c288d305d2945395a28a8281bcc5304304918d327e858c31560ad434b911e14e5484b88118a414918a710d3044dca914a464619512340de5999a1121bc4793f0ee53c29815c970ad244408a52cc4fc479362325380a4c148c42c5f13530c4f8ab2f4bb))))))))))))
(k 1 0 0x0)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact one_case (by decide) closedAll (fact_or (redAt hr) (redAt (p := 136) (hq (137, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1.result
