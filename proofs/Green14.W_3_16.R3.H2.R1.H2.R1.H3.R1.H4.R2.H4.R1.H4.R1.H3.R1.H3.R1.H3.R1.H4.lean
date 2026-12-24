import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4`: the innermost unequal reflection pair
is p = 110, the pairs inside p are folded, and the colouring extends one of 4 cube of fixed cells(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4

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
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 114)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 101))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 99)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 114))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 93)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 134)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 93))) :=
⟨(br 113
(br 130
(k 8 30 0xb929a11a50498a9e16e9993515f4ec52c9b13b5aca9a3e276519632b226a6b84d53b454a285ba5256c47d1d0988af30cad87f0ba16e3886f26623cc388b136214ae89948c4b42351b23a4c4648b50aa2e43187d4dc2665b93b1b22649491d22a9c89887f11e28c5395d2824d4ac9452c656ca792914a4cc918852aa5243793922a4746c8c95440ad5351f2663249491d272364918a50a7a7250a7a09b2b45c87326e294c393d27251448c529391224c85d9ae2629f9631515649089d94b5ac47c57d3b2a24dd4109b16a5dc4586f26e24c3f8499722dc9c93553c538508bc94124258cb09372da4ecb946c1ec1945ec8fa9e5b8a313129c5d88d2725451d41c0a15148e9722646b86d2625e44685391b2942dcb51532964f4b294711e498b298626257c8a9212a25244289927e4a49a8a30b554c919371868f85ca662bd19)
(br 131
(br 107
(k 7 25 0xb9504a131a5444484d2f25b44849795723e4d49d96d2f23e89ea9e2468e89d0a11326286284ca3256c8e94f2342e44588d1bc22d2d12308d264ad0c514123451056a464ec8ca4a1462424bc9d9350a15e4992722a22884d0da47498889116494968bb13a53c8305d9423a94d0a1092a46468c50c628c234932c44ec9288f91d2856b)
(k 8 26 0x46c5744eca111e48c9783ea7a22c29c7529446c6f0a144448c8304fa464d831531131294b5a3e4844b460a4a04993147c9b92311f24a4f8a725e4b42d91b4ec3d83d1312945d8b72d44dcbf96d11e29c2d96313146c3f16313114e3186f10649462a3208c8bb07a988e223c2e86710a14c5186f0d2524398b11822d44199228214e568a216a1d426cc505a2c2cd81aada4f4399910c607d52cc91221fc2d5510b509b3152307d5f426c648b12722ec91ad209b4ed250b5144968b7031ae28ca3a0c61224d864a5aa68a496113a534b194f25e2d44893d2421428d89ba324c8b192313e12d53c9b98b15f16e3988cac6274288a31822624b4a489d236c189b05da5a4f4229452964fc9789b23e9d818d191368e94226e5056b0a729e2828ca4225a48c4d8ea141284a793223e1fd2529a09327c4c82855d25a4747f0994645696a23214e3887d0bb4eca783790a1268f9230c22328e8b5324b9))
(br 158
(k 6 26 0x264519725b424cc123e62c2865ba6213241a320c6928af03f30c48c870831d4495451314a44951d2765aca69612ae4e45694f)
(br 136
(k 8 31 0x2344ccad03c915234266a19352725b453c57a5e58a5a1314b54b08d1a44b4872a224a5b8890af2643f84598a46c5ad1f13a3642bcc113720c35c508c126c0d929e4cd3716e5148d89d2923048f8611324692209b314a487b11e47c3f891112574a88b724a8e84c48d112132588999424dc35c378992762dcad11624a2b45b91d26210a45898a665789284c95a22d430a12452318d1452aa4945b85d2ba6094d14e3654114523a494474790e21425e56d14113e46c831165745392d2628c846448cb720cc304891d29c428692be234398a310e186588c1071284c9)
(br 167
(k 1 0 0x0)
(br 156
(k 4 10 0x9d95923a5aca193714629c578a5)
(k 8 28 0x529920a34fcbf86089a842ab2969491aeaf89b12d16a4fc9993e146ba860a4624c5b51f15e03f07b3255f0c60c21fc4198297830c60a362c6978af2ea94a32129083305194744ed570a318226c3a8b127655c9198a172b584548d89328a2d4438a511f30c578a595f25e1bc9484395e30c648b530447c4d043a6630cc18b54745f48d91d25e47c538c626247571464ab85f4948fa47c5a9312da51543276b082d4628c111b24d191b22c496a4a1431821bc92a321e45d8c516232421d4514546c9487523c4646b85088d23620c2c9822c42ecc512147c5a8498a11455245152926650c1f52524255c8f9724ec9908307d07d46c5753311a10a5152d1314bc8f8b0897a6648d1d24a18210e99925252454af4642364bca4a321729089925257491898a864942e95718636446d1f25aa096e18a2e4928a32741465ca9a26e1234dc534d714a2249a8c529247c90a761a44c89d9862e4ad)))))))
(br 110
(br 100
(k 7 25 0x1410cdb0a9c92f0ee1f51f2c64cc454c10e64fc23460a562869e847d154c44bc8309922a304a38812624f495a521395048510d1828b90f0a30be8e89990d13e50c6b051a1a47460a160a193d2728f853a628a88717a1ac9490b142294608ab2c253c95a3623e54505)
(br 96
(br 107
(k 6 23 0x26c54c3e95f2e658ca688110a5744c93b2164988fa662828689983e9269485093125282857d3915d4148e90f28c57c378472162648297321a3984da8605b1f44da2a0a147cbd0468bd494ad)
(k 8 32 0x8b8a8826c99504b28c52621d4409590a142d2b17a4d44c50502bd254a50f12928259498a3621a42c4cd310af50452d572728e8b98859414acb3a9224a1cc9c8c605953110e8e85352b28e144c48872fe6045a949132868a623492892a822caad88e8e6282b993b22e4bcb5963236a7812526c5eae657c3785b23621c5317c4743791b2ba4144695f21e42ca311d54c15f296594359361ec2f96312a948a10a08a12a24da4a2b45184ca722ca9885b0de0692164d8ad2343a89497a4bc4f935236a18948428732669296517a4d4234949871314955d0198b913516d4141445d6f0a31261ac9a857a869c84690518aa591d08d8b923a4a4772562045694b0f654c2f89930e23a3e1462e63b90b296184319292b62145798309b45c47c7310b24c4e4bd1431ac4948595a132a98a09561bd15))
(k 8 32 0x14312d23e2243a959256584a992f2364f42f44da4a1795048a92f13e1e44489d10a1d47115a25ea69652629c94921605384c8e2a18d71414ac2648510b1fc5055f0a326c27d8110e8691b2c24f4568bd1021672baa8885b0253c4e91727251c9f9572e247cbd95f13615f42c538d72562bc8f86b97a15c4552f15158c9c93f50c4bca09572f657c4194f58435c97a7625635d331812b442ce693e14342c228d746d250a328698810298a2ab284e50d2e2594aa94927a4c48d8d29484484d9464bc509312944e426d292368284ac85a4a8e8c5)))
(br 107
(br 96
(br 130
(br 97
(k 7 20 0xf25a96b27616a9ea3e48caa88523211a4984d9460ae328a59232765c847cb91468d838a6a16a5e84a8949692b24d9391394648d84a9572fe4f83c9462e4ad95a1192150b04386d0f25693d0f62ae4d84d871242428569222724a8991390f2528751460c25c89ca1603b21caf94b2361e44c8a52f537)
(br 81
(k 1 1 0x8d)
(br 77
(k 7 19 0xbd5048689514a142918ad0e21342ba41885a5248ca68aea2248448d311292825ac178af262a582b050a0e444a68ae21a284d52d418491a720a12648522a13228e9b84d0ae19c731590ce2b4328950a63584a88314213493)
(k 8 26 0x4792308f2bc16311ea09550521149c91a2628e8bd16a2369183789a16a3a94216a20c479220fe2345a88307310617c8d92b2c20941491f24210c438b928418c528960c23d87526453c2f86b26a0ec4193109915e5c87114c2945a8af0e6868234af10e0da2822647317210c2e4872843d8504a11c44884d14115c5e8b514a1ad5304686d25642ca121a1142983f932134879351392564d4ab93b23e4a4428b90ba484399150ea0f42686d29a14c710712f42e4af24c1724987911d216508711061ec4e48d08d2949189196a4a820414c872d4ad07f11942c504712765348d88d91a2821785a8a1083474868951192e42289d8de276c390b41c4a4af850a162348d9351392b24748a9290f61bcb093716a1348891b4655d07f21a0ea468ca06f106a993b2364d44307f0e22e48589314c5685c83fab24d44788d0ca2b43885148c9f))))
(br 135
(br 81
(k 4 10 0x224c30ea494ad8932324ac62845)
(br 138
(k 5 14 0x1231264d4328c310e2bcb989b0692345b5191120de5c8a5)
(br 165
(k 8 19 0x3492909b1dc4885b11e23e588469260b624d190652321f4bd12907a2e44388f1322f4279230c32d4a504d9250ea2c43798656cb985b0b124c1bcb90ac0dea088694a20c4690a1721868c90d0c3474988a60b0b0642d1d02a9322f51908346cb5973284112949191420cc4795a1251eca090b3465e49797329e5fcb588f13624a468a12bc2b48e8c325e354a688ca0e48cb5aa611926c119610de1dc348a12fe0cc0de989190b92944949d9424989290d23c11e4d89624a2842990a2526a811ab9926978b592f24642c328a126e17c258772bd33)
(k 8 30 0x2c620ea990b256091ac64a54123e5ac5049326260c24d3b1834744951b0bd11a4c85a95b51446d4f12f2c26186aae613220ca789b25614a498c315a4751911912647c9e8bd25635483aa618a4645688ea464ec8389b97a4c48da220ce65cc597334661cbc87717a21cb58a12fe05c2987b2322f68f88f15342ca7888a0e106ad849a562324ac3193b11130c568bd58d6f18414544454d3509b47424d0d2164ac24c4792b0d626c5317318c2d95b11148c544ad93f49430d1b1842b2662de23441885a3a26a8390d0c54ec6a830c47a3297847a36126b58528af14224c418c6276474959192f6a88a08532e657c8389b2b624cba96f08f4bc5052b29e5ac8f846a7e232a88a4a3ac08618931491022f52b23e20c8da4a2c626a908c32a2918c692f21a47c8e9252469984688e94248c4a8690b215e4c96f23e0ad26c7920e15a588469261424748344485))))
(br 138
(k 6 16 0x1865dc5684da4a5644492b27a1f415e5e8a3087294288aca4a194524578bd0b21948f937505191592828e88e97224690858a5211a9896b)
(br 90
(br 131
(k 6 18 0x3a8ad09f1065049b27a1f55d0a0906a583092512c4445309917a8c852c9b0ac3584448354c27d1d04d434b7921)
(br 21
(k 7 18 0xf60c20cc4a8870a646d230870f448d532de1ac86823630a1a1f48583495a1ec5e8a530c21c8595514a0cc3b8a12322f450caf2a6a58af9432765aca78c32626ac1e90d26c142438c61362222fe949ad12917ccb86f29e29e52aba554978634cc64d21)
(br 48
(k 8 27 0x9b84753127e64c3193529e264a88a12821514dd6f08ea3e48cc51374351129614a6a8aba7a0feb085690d23a56ca58834941948684f95a29450a320792324a45c8a10e220c9f4bc21a27c7b32e16c268a52d64ec3888d23a5ccad9530d618ca595e4ac2345089912a27c28615c7b26c1ec6f0ce1ac2841f49b18c26c348bd0c6224958a617a5748711154c24626d8147428637ade2b614d4b11d30c4bd0d42c2b227c3191d2963555d26e15ca791f28619c9f85f25e0c63782f4889364ec2f83f0de4bc94b6e2ba3b88f84a936438a793f03f4349798699820c9884fa1a2f55d24a4a51b)
(k 7 18 0x10d2964a48c9352a64fc4fd4314b42c90830c225431414ec58d374445bd5b25626e27c2d92f42c15a26c628531128692b142a589e22215c4492b27e4645ed1f0f23143f88fa8a232a5898a3a48523163119252136286355234455d2e6484a9894a9643418c4d8d61fcaf053088a3e4d83f25e18c26c35853092579214cc2225688692a42c5e8990da284318a50c34bd1b))))
(br 134
(k 5 14 0x949261cca480c24994a5c8a30a615a88843986222378568ca1264c88e906141264af)
(br 148
(k 5 19 0xc31252049b91f2de1c45c8931321b4a591d17a2949e8af4649a939)
(br 140
(k 8 21 0x15a11a134235372be888afa0e10e234498c2062abe5693d0fa47449a4a111494af04495e15e3289f18a41c1f88527a2944993215e378568872e41461948714a0190e64785132a0dc198931464948d0a541c9e84fd071f49782f8af10b18414a3189126e27c92a8626c494a307d0c61b89793728652c6f0ad14d5f0732724749e9812ba41ca592b0c61f8084235111cc4446314a10c2993d0fa2e42e5070ae93d1cca18230c610c299650f22163694f0f418c9b07d24c42c368390861fc0f53d08d444518438fa24d25264a109c94214214c730f20f41f48389e2924382904391a5bc838be09a224838ca1329b813c5747304d4e49b96f12250a2230c2664989907a126838de2144d4a987d2be5949e90728e48c9784d10b23c5795a13524c35889136504618811512bc7108f0e24dca52f422257c2646329e15c2991d284445251361ec244870ca1343e88127a1744742b94630c83)
(br 165
(k 5 18 0x20e46c4da4a04cb6a12351d0b1025348ea4a216c1883aa61629597328623e8da8223a58d4f2660b69b8c3)
(br 183
(k 4 9 0x222a185e8ab8c52aa0d2989214443ea822164dd1d)
(br 66
(k 7 26 0x2d6574c088f15e888628b21343c87d0ca1c44cd210a12544484c94914a9c8ad17223ab08285414f42652b0a09112643c8ad29a4743d8751022bc5e8b10a108c42cb92364852508713620c9e87d24246c5c90717a294588c613e6185e850a22aa893)
(k 8 26 0x26a42c9985ea5e4ec155432ca17a4ed3d107146c488ea3e286a389eabe27a9889c9312862f49291b444544858a4a22ae8988c55cc09b29e8e899a62264979512865749e856a4a9c95b25647c9f8a526a1d430a92b021f49da6e20e4955514927a1cca893912b15f41c2b5310af93d15a8592f030932468aca6215c3a9422764e51f10b2625651d4949993f031450d3114541caa8aea4a5084c99328c8d0f20994e4928da32a2443c8ba137282574a14740c223ca12f44944cb02112284ac95e26e47c23439a4a254a195a88839883a3a3e89c97329a4ec5e87715a13cae93d173272c787d2668d828c5893f2aa1fc85856a4a889869188383149e8a52854129a2b4988aaa6e30d21)))))))))))
(br 92
(br 140
(br 138
(k 4 8 0x21e1068d8aca0e50c2f52526229420d29)
(k 8 33 0x3c8c9a4697a6643c2d8c31128588595a246948574569512c230d6910a3794f09193d0a609c6285f284c697d2525742e87919a584bb867151145410a54341bd7527e0f2224a30af21e3289490611e46c96a6211e266918511265a43392d0ca1bc6188915a574a78a32624fd3909ca460c6264d094a47c9493131a828979412b260ccf94925a5143286f13e2bcb896f2be4a46185295a225430c0a46294a093120a4fcb090f2d417a97a3a13e0c09322f5232c620c48d331235245191d2844992d4942940c2a0965414a792d25e2ec4bc1e48597a4144887d03e9261b47109329423c8590a27e3f81f54127c1f48293d48ca108509191e508859168e89195a1232844989f14a518d18850fe22c498a32a20ec5692d4942845691b15158c51a1e0a648cb50630ba61ca786709f2d49289114610a0fa9090d24a4bc4f8650692d46692d2641f451123282a888920d07))
(br 144
(k 7 22 0x48d1b091abe47c9891b2565bc87891a5e34a8e8b541c22ca51232ec14213291a0e1425d95517a2d486aa220e8a9330c525a4542fa4a2824153909917d48c9c9712b21fc5e91b24a5549b9472764a54310514d43cad0a504f93222c5e4969772b2414ce9612fa214928a093a474a115a1765aa0e2464491512543d0b)
(k 8 31 0x21621656892932214518a52da8787f04550b4e45049f93141c51a0a0e210b41507132494518ca08a8e21e50f2729789290746c11b4e5050ca4c51d01dc9e905614af96f25a54c498832e64eca79892564c539013e92a16545231260bb91e22cbc92d12685a3a2729587d41c5451f1250ca4cc958af125214af96f29e4ec8f93f5b4978a321e508a890515148d7b041d252e65943f8790ea4ecaf8bb10e1f5231462a65e9332565548f93f29a4dc49428cb143c2c45188b1224f45e89d14e47c4f89952442c6d08322443d1521a6284e5250f210a858ad1322f452a8603f93242d291312bc348a1057932a496507f504b69430c64b48d8c523a414b5)))
(br 88
(br 136
(br 135
(k 7 20 0xaf82253b1bc4ed3713546c5a523141544b5847ae6131314af93512699847aba0c55cc99083246c5853c3b2bc20c4ca3e18a2342254928c23c234ab29e24cb59351321e44cda349441c319232d4524989152462b4c30c32465cd0b)
(br 90
(k 6 15 0x44827889262156aa8bd5742251d1421b448d2d21a0c2838468ab0e203f2547b2ec48c1c49f3143029f889096ade9894d09912a284bb14d27d37)
(k 8 31 0x1469293214c3988326224aac8a72a615917c165314dc4e51b23e14ea48691692722ec3991228685929131286a689889b89ca622725e993176524a1252aa84c8508812c213c4f8ad0ee41c4888329a1fc6d0e65241c49885717c4491f1e4494368c257417c28c3f85729247c4f8988de0de14c4c8e65094d126998538a1a4a3d8998538891464944c88d2769b9072ac4e455a2a047a624844a8bd4cc8d90b0f64e4a78991492aa42c9d8a497a1c4b6896a4a8388ea6e2ac25a62a9a2b22ad155045b42344bc6f13720e4c8a6aaa15e5ea822921425189f11e2b2a685097a20e4c8aca2a0c29f9294941064c84c8ee4e494846a921421a81904e554b9892a2a0ca1e4435744940d48f2b4234578670de4a43c9970fe27e4f88f4cc57c4f862a6e0d4299312ba2bcab05511f4cc50855aba4748a955225230418e21fc53897a6e15a5186f07e4a43190b1264d4c3137046a765550708d5350d)))
(br 144
(k 7 24 0x10d0732162d4275250ba1265e89295a282a98832da53486a0e1428e9312522249d8978628b517a5345696d41c504831864cc98a460e648cab09916a4cc6186f1062b49293114e4a5350b54dc2ac92a2a18a18a3786293220e9a89aa5e1494bd2513b4545bcb50ad30c58ca98ad2e646c618b542d0f)
(k 8 28 0x9685241f92f4950712612648c618a315e8783caca15f43c56ad2292348d51255448a8879072a244828e4694d20e969511252365b4a78a74bc4486916a355591231fc20e9193b28443c9593714e4b43552f11e2543c8ad10f47c8da521231c4348ad29e28cc195326630c9b86514e2d45085312541cc595b1124b53502d430d1b14e354892824b45354914918a92844ada26a348878f229a3f9294c420d1510a8e894a8616a1e4a19372b24b4529151124350b0498bb14e28d2b2be18c8d9a328a47c9d94f0a64b43f9431124fc4193215141c49497a5a4749b9331324d4a090b4e40a153c53a6a4b44a92512d11b2b48d08d15e1dc8e88926a5192910a264ab)))
(br 136
(br 72
(k 8 35 0x15e5343a88f1164ccbb86528220c8689313e29c8c90511a32615a3090f0ad46c99a6211a4cd3f0532ac1ec9917d48c5bd0707118a0de4694108d30c2f87512620c4f8e60c32862de8295a368314734b414d2624dcb5aa611a3147328648c5353303129cad1332bc4f87521ab685585696a314950c528c534398c514d1562341cd232b44dcaf14941cbd1430c20732b4a189a8c24cd3104f4b42d5070ab15a4a8308732f429c99a7e6a84653308ca665e90728247c2b4a70c51942b50d0ad2544184a9aa264850535492462c8568d23145e80be5691a2f51f25222448cab12641ca188345422c13c3997a292559232661332b48508528c418950ad2bc64c3694e0c65a94208f464829872d653c8788b0de25410e9991b2764348588b286568368ad2321fc3883891a31a289154c426d230ab0bea088a92331424c5593214e2ac62a9a156265070f606f2465088f2f4cd)
(br 138
(k 1 0 0x0)
(br 80
(br 131
(k 7 21 0x2b48b0fe204468850e63144786310632252423c8b2ec22c6508d5044641324187324631456af24bc9085b2ac1aa918b52541765692f23e42c4b4b5079554515190e643cd793529e4fc48d412d6928379261161329294613e27e484ab24a1dc3f98313618c5d8935fc342929190bb19a1c4b79395242b866a1611ea2891a3a116a9842d2510507aa49aa246568a98935fcbd)
(br 93
(k 7 20 0x13724644840a6227e4783988311646891a1621423c9f8575232645a92d06f29c4593104d11e1c417c8b2b411c91a168c89f83b0ea5648e9a33165fcbb96b1234ec299312c253c8f90b49417a479260ea1c4348730be0be4c87710224ca3)
(br 145
(k 7 29 0x290988a2184ad0732044687912a354334194732648d8628ee2ce2b821af250c2be3993619a4188f0ad08515ca308f95f4cd391250631363095e1fc1b4750d50612b55d0732724749695d1aa2548293b1023342b45b0c521c3f8630ea20c5f09f973314469652622bc9691f2ba5543c88f0fe17c544d55042b44655d0ea214aa91d1063548911923a5a8af92f11e574aa86d08747c5a8750b550c1e53711f1842d82899a2acbd)
(k 8 27 0x13308ea6656453a7e2d2b595706150c4fd210731444fc6d13313c14e44a5e23a4292d09694523a9fa6e1874dc99965169574515852d6414969772822668ea7220a10e2f8851062acab841a3e2ae5696b33443c574ac9552da2daa9a324bc388ab2ca414a092164c4dc978a28692a64e4ac844aba57cb594f2aa254c89492ca414ab9411394853f2da25ec9ac617a51420c8c8be1cc4651d29255ca0a4a23a3144e54346c4fc9b9254ec3142342aa9c853292628c611e568568a70fc9d815d3321c3a83a88c94e8289c88c94e15c4987521e5183c94f21eb786a82891a3154105f2929285686123e29c6694125e1d422466a1e26c41aba1120a2628448c21d449935135354b788caba26c9294114e558388ad2d5311371192f50b))))
(br 102
(k 7 21 0x1c448caf29e584219651264a43a8c511918a558418951e44645597623287821c859774644789f1365345e4311192ac9a9652a222c628772b42b45588311a2543b96129e43c6f0ad0ad48c859431061565d87f17a838a69234144ed0d)
(br 98
(k 7 23 0xb11626c4f87b236194408550ad1bc3f8232820fc2b41f85690e27c4d8838bb5bc495590fe22c3b96a2da4dca791f2829c89b93f2464943b95615641c850ab24a1569b91f28c2349f84ccad13ea292d24a29e839414644fca709185f14e4687b2f420e4cd1916a4b50d)
(br 134
(k 5 16 0x8596a2329991257cbb8a30f220ca092d2761415454d0b54144996d)
(br 52
(k 5 15 0x8382345d8be0820449b8520f68288592a12a4d84a4430e626c828af0223895a2529686504a24c3f875)
(br 172
(k 7 29 0x4dc16a2243d3520a45586d2722325d86310a164469752821fc87a464b4a794d14d20a5380cac21372340c95f13643c8296d15d0b4a68852dea48465372c29f8ae92517a26c148ab0a618c518930fe215070ea1120ad27e484538895e4829451849c98d0ea32883)
(k 8 27 0xb7a9a2e80514514503110e0f64f8aa13eb784709f42c3796a4b4b688f06143c4649b0bb4144588294e1365595a2da41c518630f20550a45192d514379250a350c4187f0ea29c3886d0924681365688f116504b68c310e20d4525a234b48a329a1d42b4478a30da448ee17650c4d8710c20a25a85688225a538b6b0a16ab087510615a3b83087111a494418a31562ec5393f0ea53549061194190b693621c2f88f09188111623cad2ec0c48d0b55345586d1062da4a8a314e4b43f8750b428a56856aba5b4878ab25a234368732bc4289305501c5232ec459352a25685691a1dc1cc89136039464650892bc4954d123046a8a44a1e2462ed070bb089176a28552d4bd)))))))))
(br 138
(k 1 0 0x0)
(br 166
(k 1 0 0x0)
(br 140
(br 76
(br 131
(k 7 27 0x298a0a465a84d95a16a4f88518a0795b4ac96326a4fc9788f316414b992d11614ca788511a284bb0a11763185aafe0a626c1857318a214a08e6282558309491561fc5da4a24a518284b51221942e90d0fa214558a325a5643b90608f2ec93)
(k 8 29 0x15a14528652d252bc33867cad23c5058f2d224a5d96f42c9997f25a26a13f2850529e17f57d650c35b44f8af2924943285790514a1945689f0bb19c2b46127e9186f1569c8578b52522ac3292d1052b42923e29e47c5583093e8d88d857d3942cb4935252194378b529250c92ac219a4188da1a28c15a5785296a0f65d8c31164344fc2915653cb48834bc1428589b15a434558650de14c5192510653814e97a1a42c9313f0bd24d0f01493713627d2312316a60496a4a28c5597f14e20c8698a2b22860a756487943292ae96127224c5198d2ea5087108d0cf9435a49189314626ca14d42357d10b10f46c4d97527250ca797d0529e85e9230aa27c5186110a2bc388ca23615e52b0a4a42045b4329850da389211425842f96a16a9f89795625e418a4a1a47c89))
(k 7 23 0x11644a161843784d50f2b417a97a4615a2ac8511b5e442c47a824fc988558930712f5070a4a0e8e8838732462b449a0a0bb27e15a97969076a486d23650422d3114a18c95882a6e5b499a9e07141cb514f2822d48312f20a14a4495f1564744193f29c41c41c41cc52f49590f27e18a4188392617a9989795e4b52514110760cb488385f14e46c5293723e5e94f27e4c54313110541ca3))
(k 7 23 0x8290f1849d883a5e26a8e84191e4ac17d1b24a20e5d883a16106494988bb24c5685d885abe1bc4f4611064ec9293126ea186294613541c4d4ad2624145e90b1cc43c564c50be6648291b286624a490b21441ca094324a20cb493f18a5b49e93126e9c84c8a7a0e4485e9792be2948d93d13e2f25791d2da4fc2b683a1e17a828831494dc41c5d8ad26e46cb51814c52306aa6253933))))))))
(br 98
(br 102
(br 136
(k 8 23 0x1232642b42b42f91b2642b50f1164744f92346417cb11231c44e84689191920c20c9b3121ac26c3b86d47ca7a4a2325388c9232ec2322b4911762753100de87a4a4c9310d24090d02664648d96327e4c99e20c495234dc368632a614c3593114e558588ad1431622346f11929c5588119411a2042c86929e2744a89b43c06792a2b4989535cc9f99309a464c186b2463989b2ac18c468952445ad4302ad4f1bc6517609950ca741c2ec26e58d230c64793b09f2462465691b20c22c8705893267833cad1ac2c47712526c26e679192ac11e2f89929c4e48c8514c433c8f9230a21b4348651c40a0937232a19330924799e1ac5385110e26c5591f1768685381ccab24642827c53943264bb08a244264538432624681a8bb23c2642c873246388558d20fe1c42647324a58c2650f2465884dc732fe072459252ae244ad41ca1)
(k 8 32 0x8ba469292d2fa5945b86908f41c4750d0ba1d4a688908e9072843295328622e474b284b0ca1dca683fa0e1cc4f93b16e5886715a1624192b0ea08f284b494110e144ab841a5a8687b4c449487a6a0b108e90d2e49ba7233c5d8510d2504449424d45694d0eaa884e4a126650ca092b1062dc8791a22e434910879728a826687a6219e50496a1aa4841c792725584790710b14e4bc4b5071071cc50c851355c4b995104dcad92d604a110e26c4bc7725663ca387321a142b99250f65048a8912665255914345c5049a90622e918838a72464d44190f22e1ec5b891156b188ba3e4c847a3a083883a4650932174328830872368f89111d2dcb90494c519))
(br 92
(br 90
(k 7 22 0x232090a2e0d28e98258447c8109946423e60a3615d24a52c8c932a192f12514496a821b444846d0d24250c929654c4276a185141c1211dc9914b41cae84d5345bc5bd311d418246c8ea32435590919323888e93b2625648b9530c620cbb)
(br 80
(k 8 24 0x564998a089ca9e17a48d592764c49596d13a23e8e96b25e1d49688c8a255c8da2e2328788b96201ea5a8b90b2ba2baac89910f4f447cbd11723a4ad1924213b45c3689d97a4bc9893326e4aca19234fc4ea4a16211e2f8a185128c4f93d23226c9c89c8da868ae8c283caba46c9591f25e9c8510ea544b885e93d4841a89d0754b4928264a19212e64aca58929950ea4f49f9211cc4b5231730dab1a1654cae89d1252f42882f46d14648c9590d13a1d49089c96297ab228652c52c9ca1a54c4e95d047a725ea9e12f4b42689b28a5749f89d2ca204c287517a9d8369b2195434b28a0a4654c4e93d2425748ca6213128c408a0a46282a988b1252dc01922c8f16e494288910c25e85ba768ea0e04ed430a286a821d48582aa8a48c53c2888f9070e620c3f8d24651d04188f93628d412aa43c9895924203d265252468b83a89a1b4c1)
(k 8 35 0xc10c12654113a174b896528a36498921024221c5f2725197a2dc268310d620c21cc125a544988611021fc21647d1d20e50caf8bd26c06910224229c309315048d8be14e21c5b8a23c86318247828cbd1b49e841c7943428c5e8fa05d28c890bd24428c9510d2b24c84793e455190ea25a474b1125534162968989061dc1dc9da4654c9981cd071a41312c4b720e54c3e91b13a2651f09f22a2e692841a1a41cc1011e37a3a47c8693e1024d89536422e8e8d90de47d19091a42464bd0909251cc4654f27623e23a83858a4a9885e92b23e48c8a86d2764284848546c534c128d0f)))
(br 144
(k 8 36 0x1370608ab21e4753b0c24fc3d85326222c999361824788795a29c4889ba362045e8a096209b43d1f11d2d44dc87a5e21e4751510d28646c97a5a09143d350b78c10d646c999430f6454478a71623654121e8b90b0ab0609253265dc9688f27e508cf1562e68796326629c859362765a87b0b5a3e8aa220c14947d03e89143c474308a70e2508ab24a2d4b994313283846c9122e4e5550304d9504b68b10a0ade43c91326554268711112d523091b1a8c8bb)
(br 142
(br 108
(k 7 20 0xa147d0f0a141c20c56d0748c20d2b10f4dc2846b0879828692d08ba72444978910c64ac8384691109e184a588513e5249588160d1910f1dc1f4bd091274146468a129c434429560c22f4869192920c23c86714649443c8311953c2dc7d1334b42dc8b26e224464a71232ac09433899925142878558762762ad232b21063e8a33049b)
(br 88
(k 5 12 0x3ca0e4346085324622a2048316a45c4c4a710d4ac41d59)
(br 96
(k 8 26 0x5180d688a320a645cb18a993e5a96b15756c3e89b9114941cc7727646c1e43987b12a5753311921e20ca30a30d654cb707726e28c9e95d0f256d2321c0ee4391b2acb38a484dd194448b85aa3e0c21cca108d24a5184cd111a41a48ba762222324dcadade9193607947c4649b0e64888b8494612b628cb386f0ea244b093d22e1e4a116a1f434a161425348594927e5ac9787723655c9d9314ac18487a2a13610e10e4188ca2e2aca106943c2e87b0ab266298504a11124f85096e1424a82251926e524b490f12a5184687b16e4ac3c89b1121a49109b21e53c8f873256928b786714926c279170a25aa1a22254c3992515628c2d4518fa47c28c43d23142184888b54ed07)
(k 7 27 0x10d2d45094f444910889221750724a46c444a310a0d2418839230c21142189506a20c9892f19e3c8518e608714b26c4797f29a43467a221ac3d82851f20c4bd5b0f21bc8591508f14256c26a0e20e2d48b16345c23c1d49193641c98a4a5b8bb10726e55818c5e94d1062d45587b22a4e51129c2044d8854ac11e1d43492511a13a438832625089f12a46c5d8a31564487d))))
(br 62
(k 5 17 0x364454504349154c44185d09a214a78b525a45cb287526c858bd)
(br 152
(br 58
(k 6 22 0x10f0a491a5644f90d1022241ac4d96a888a727221c3c88315603496e2451120e29c5a8710f2204589421126092b24a2ecae93d)
(br 146
(k 5 22 0x2b241c5584d0e6204a694122a43c4e8b70f619c3c8b523e22c5392d0c11dc8d)
(br 138
(k 3 7 0x3045893911257455917)
(k 8 29 0x9b23255ca98a326646c9b94b0c11622d52f02352f4348d9812a68392318d1b29a886a5a1228f93906c91921a1048d0fe28c1334e49f82926a3087f146464d698d25a50850a0e0ad1b4530b730223c8b0aa81ea926093f3024b4a696a2822ac418b50fe1ec9d0c116e4a8a70a98d911e29c4189e48c878838594ad184136468a115a064b508329c5bd2d12a8c82d45689f16e8693f1374b48b96529a26e919335642825aa921192d4b6891a2e4cca7a3e28c910a714b26647c6791713c21a4d429a9641c9c8ab1162868b9ad23e29c9b0691c42354d0610d228cd912410d26e469825344a89d1162ac38847a0e27c5182795a4485091927e0ce2acaca661bc968a313314c4dc3090e2664b4a090d0de27c1f88f19e1ec8c88712a224508ab22c13e308478de288e621e41c4490d14e58a2211f10f0a72b45a8ab22e25519117284158ac8c24e5111125345887913a4ac3053d20426a47c9c91aae8bb))))
(k 8 25 0x45d1f20e554408aaa461329a9590234869820eca693f23e1468b89d5043048393f09a0ec9993523e4f88aa9219c538b50ba9288694d43c3a92d0a19322dc16e4954135a9186714e2ac4952d0952c25549b94543c2862a94552426492b0228227c3288b13a1ac368a10ea1fcb505593e4482d5251694dc9193f0feac827c190ba4358912d06ca3e4692216d2865ad1f22a5bc9b88f8ce23ea788aad22929f9331374d43f8cf21e564968d214353cb39235dc234a08c12d653c8a91f27e19c3f896a1e254538319562d50744413916f48d4516d45c6b54d22a28a9f94f09fb5ab8823525292bb8a719e15c3f8ab444228692f421a156679232aa574408a727e4b54122a2f4a490f4ac21e9591f1162b4538752b24b565)))))))
(br 131
(br 92
(br 130
(br 133
(k 6 17 0x17311d4e4ab8bda8a46c29d8b4dc28226c7352c1bc9311d58c4b5210908a2a8237a562c618c4995f1363f8474a9a82282a298b1412c64c93d25a9f8b196a12b514a994b29a4dc9e91d1823648c93948c58ccd)
(br 140
(k 8 24 0x4744fc8d945504bb98d17a54c518af93f11f31633a9b98754cbba7a14b185731412e628c9b86916a4e4bb95327aad89b8a7aa658cc98a786f31628cd39830fe57cbb8b52ce27ca295346c4dcaf9760a34dc4298b2ce64cb49492a658c9eab614e9caca0a34f4b79a70ae5f49f95b14527ea99731595c44f5392925044dd8d3065dc668ada3a5855d0ae94259c6691f23a4c52308d8bd4e41e88d9451f44983e89e0a124c4f8c20a554c4994e1454dc730a326c60c38a96272bb84dc7d1455049090d58c22d233644c515)
(k 8 34 0xb091f08309f07920c2988b12a18c5e96e2ec42a825aca7824d3b09691f26246c909b914a214238fa4e41988127a0b4268bd08a1061cc9c8bd4749196b2dc1bc8f17622ca10af93b0d23886110a2ec3387711e48c1b82307d18cbd93a0ae2749c89f2b44845146083d1bc2183789a0bc4a93122a0ea9c83791627411d0f14127c2743b12b14c9194602c6b68c22f4cc89d0a655c9f91564ca293926e56c20d832424ac4745e8530c65b92d50417ca313948c48d7b26c1c4a79922420934849b0b71c426d0d0691fc3e85111e0a327a1fd0d0fa2f4a109b0840a63f8de2824fc9c93e0d225aa0b1212357c908950ca5643a98227ea98c92f64c824d4b16308a4dcaf92b2f646c9186f1021d45745b3043e92d29222c57d210612b40c22649b1c4575531925bc5d96a0499064dc9095b2d64ac3188b2f617c1943c9461fc9b2360f2b989faa6474a7)))
(br 142
(br 140
(k 7 21 0x3188310a19c5b8c10e62a2a0829c630a4458b19462e2504b0aa616318c8f88b29e1cc9789314654cd912f2ba9883c8bd28a5444a86f13e28c22c5e9423252312316e2ec2e83193619c2dc83126142a98c112a27c2d0a7047a8224c1cc8b14e3185312a27ca987e14f246072c18a356c4984e4d954c3654908b4b429e508a707227d4b1710a12f460ca9a3e2a2a489ca5a306c68b1a96ae86c9822884793727e8585e94b1b2928b5)
(k 8 27 0x2da5049c8c124254432a464d94f12524c518630fa54c4c448c5c4d910a54c588911828795115353c5b5210535ac9c851a822ba9684d8c65b84db060de27c3f0a21465e891820d4124669c47853086246d78912e2564b707f4b4194a990f17628d7b09326c504a7b06136458a097a508a70c10fe4845d97b10254c26d230a25a891a6e0c4a4614c4987d08128c3f89f0ea11e46c2f87f25652cbfa4a2d4a10ba2825b85c5411b2204c129a858b184288f91e3f83708a14ca78a68de28c1f45397a2d4c9))
(br 133
(k 8 30 0x14e12512d5cc5293f2ae634b293254ca1983097a7ab19492d65f44e854d4927a50c8c853ac64e451992365590c91e40e64c91625a32427239a4a364a996315a588588d948c1452849f94b22a4dd590ba1b45690d272bc8096c38732363644d8ad1825e45888b246495595b4514b6943145464be85113a19209592f5649e8b12965b49915924caf89b1cc8d84da86868564992da48c57ca3494142b28de25e4ac50cb995b2f2908b71b2304ba857caba1aa28868a20995153927e48cb697d58c0f57112f45541086a8248cb5119123232928690ba4f4be979119324a99151194b4b59650ea6694d1452825acbc89b1391394649f8cd25646c9788ca5a5ac64942454bd)
(br 145
(k 7 19 0x162928ad0fa2425e90f2ca294142aca321252f4a885eaca6242e6ac91f5b45453d2865c5410908855e4389432962ec3a8d917a968176af9622949ea620fe22ca094b2d42c44acd910a4845e8a512143c5d9395344e45c4b117a6685889ea8213e162af9061bc5a98f1762f53b02f51925aa097932414b504328b2a8a60cb88504b89424e4aca622ca5685d11f334448a297a282514d94643a94d2764b55d)
(br 169
(k 6 16 0xa12f5192425144ed310995346cca285f2ee47cc593129e5384c5395e45b8574bd2723c89da1e5ac0428f91b504184b5)
(br 138
(k 7 36 0xa1850d195649b92d0bc9312925745752d008eaf97929259cc3a8629cdb92656c19ca30e62ec18c8318554420c9f27ea090f3245257b0fa22c9282c53926222c92ada2e6a581434bc71325371822dd3b09faa2c185385186326e4c46089527ea086113e20c3e9251162dc5f05249e96d25e4e49f9929da9a1794e4989252326689b)
(br 166
(k 6 18 0x21a484b796528224ab18430a624c5a83253b2422145e8d927e2dca2a8660c58c9daa24dc4952d14118c9c89b)
(br 94
(k 6 25 0x14146451b1a56c8f8142aca965ecaf8b723e1fc5193f2924b5652723342853d2564eca2a5e1429288ca1e12c2f89b)
(br 64
(k 6 27 0x594564a12e22149da5e43ca28b709a46c959251b21b43f852d1924250d2d0d25e40a55652f4f44f53915d11f2769e92127227696a821654653113b2b424a979622626689b)
(br 90
(k 5 18 0x418868c9292a191f27e56c9590f0a25142585055d4ec324710a526c305250994844ec75)
(br 77
(k 3 4 0x131272494a1)
(br 157
(k 7 31 0x28212619c4f85d24a334428b114e09c8e2a08272264930661742d8cd23e3f89f1464ac978bb3243257d2b25ad431410833243f96b2fa5945295961c3986488d8c49772620ccb595911f53cc9038942968a0a9251420c690aea192525e318afaf60e223664a6e8682944ea1a25a4c96e0834c54b14f23e4c5510710be60811cb743c1c44b50d21e50cd9)
(k 8 27 0x15f18d04ca96b293d18228c50d512724fc50d7b15162c53ccaab68c84c8c947cb58a5919181296ac92d27ea094510d4c425aac8a7aca4c4a2a42064a9e56498a865b49b8868fe54427a10aaca1a1743693f2a227e508a5aba36456853a5a286b286481b94950ccd07e29698a32132c9ae210d296144318a5262365191191e4a889612d284398ea2865143242143049e985264b995f284b68544c29325ec9885648694a2dccc93928262cb686d52c9082654f5c565031aca3ca3214e3a898921365630aea323645ad5b28a28d0f0991412dd2b0a115d464be841ae24b5250ad8a12dca88931591b251498a864ac12d4855f28a4dc959510ba1b44e97b2da6245694b264b1)))))))))))))
(br 83
(br 102
(br 100
(k 8 23 0x9d82c2509511565b5112b256c285051124349591b1632b25dd1910553419d1d20c20aa99372362985ec4ed5304b276b1857563544832561068e92d1534552f1312925fcb792f11e2f48f87d23213f20c8f955232c18a98318de56c97a9e1534ecc392f25656c8d9151124659313b4f4c585f4d418d6b097a324ac17d4909f22a53c95a762325e88c8a627657d1f1310674353914f0b6a989db160834656310d0912842a95d13e2f44e80ea86a5a4c83291a09aa889a92f5248a8a8a3e31a11ab1a3222a5943a94f3524aa221122da98a9aa1813ea18a655ce39b30de52cbb98f0664749592f27e0be2443e90d58d0b)
(k 8 28 0xe2434aa9152ee2e69691f25604caa61064693f29623c3f84c8dea789f0f603c5e8a5464c98bb8960a791a294979734649d92262c8585f11907114213498a6a1225e5592a225ea493917742c9b98b276434a6a8617a20c9b08c97d2840bd4652f5649c88d0634748d8912a6434b295710a5244d93b256535631510ab25e276a99630ca0dc4791f2da4345684286d1221942e84d15a1c44691f11e11e3d89f4641c44b15341412c488fe29e276b9a5a2a61c4c19635dc52c9b20c2644887f13f17c8692525a67c3189b14c2964fc8333e154c591f15a4342f93b2c61fcb12d6054d5d1364c90d26a8c8bc9224ec4644652f4b4464630610de3d8d529a1425e84faca4c44e87505ea321e44a96d0ea274b289929a4d44c5492340cabc96128a534b19590f62b4a49624548fa8615925a4d49796d50c928ad16254d0b4442c60632642991f08c4f9770858632845f0e24c43d91d1228c8831364ec89))
(br 82
(k 8 22 0x4c9269783b83186e0f20cc7b16a27c0ee4989e2145d86b0feb1811e4fd0b58c6c91523647c988be23a4d84b049a9654d3509304ca5e5cc4bd2137e54c3331e56c9f91b16aa7886824c86a966492b2c646c8e8d90fe26d3b08c8a10dc3f90b0371c4126509322248a819d2f23a27c3f99203f9152c25443897350cc927e10d19c4289912d454930469d89d96a12c2f8b629654c3d95b2161fc4f97709617c9584c4934ed0511919223c9091d30626ca789d9b2414df98f4dc0f8ab)
(br 140
(k 6 20 0x2441943e87111a648950932d4214530d964c2445f2e612246ca30c950c0e228ca994320a4fca89922d5110c901ec630ce64a3a44848a8a17a4d8339562222ac3d89f092544ae8890fa56899)
(k 8 41 0x3240fe64864a8654ca883bada1d44083aa7a17c2ca2a5349586112a2ed3b0b153c24d352ba2765a88a93a9885b10a2f4568a120a14120a4b51529e50c5692f0f24351f28a25a064ae25544788b0f6504498ab1022545882447925e17c6488f4354b14654c26d8127e1fc15854d6d33a4b4458752b22ac408b115a8a8bb2ba9880fe6492f0ea3543245696a574558b14c53504e84699227c3a8790fe2794209e4c5452a2052cc922a434478ad4c44a95928a5cc42963146106a19221fca88a125e234894443e90b0558b125a1e41e4b54444690517a30607f354448bb20cd185d27a58c3d84b11a25486882a1614cc908d17c5185a9368e88e94310614b23a26c4f2822244a91a1024743d0c208d474a10c99228d9b211f13e4dc9a91515a82888a5a4c88f86c95a9c84da4a11a58c1841f48d4742f9110e21fc858a30912146c88e936136184a18ab64c8a8bb1324e521))))
(br 90
(k 6 22 0x3540861841e53b0a21ac678379560e4b49228882b13227c45881112142ae83d00d23c86b4442e9192164d86f1025bca99211126084146aa623e8bb)
(br 102
(k 8 29 0x9f2a6524b988525a58c2b87b262544978508d525626cb1a4a5948694d10f4ec132a7a0a25a858bc95345422c558a984794320c129732764e45592d1764343c82ec8347c4652f17958c1c89d2644d4b11052040a9a3258cb486515413c711222041c89b53ca124615148c5584ca1e0c24d891a324d52512504c8c28ca1688896888a3229212f52d1911943ca695b17347c8da9e1068a839a4a26c2850b08f14255c9692b27a5246a9351364ec8fa460992dca9956125464559234e43543d9530d61344e88513e2ac1c8b72165c44089141411f53d192da5348a94950c11e4c8390ba1e438891225870790de22c3b85d0ca1ec4a8850e247c1165088f06909faa24c8b720c264792ca1425e49f85f26a50c4a897ada1742b8711842845e51943d1108894b2864c84cafa46c9593727a222868b6a764945954d3024b54909b354274a890210f2648f9120e226d315744dc39839aa64956b0bb1124147d)
(k 8 31 0x25650a8a304a1808cb695115655c9925a4ed231222464844a94d2b26c86cad6272588710bb90f26a6246a8812aa27496a22132508a330658c13a92ab25ac3054f1371828692b0ab4543e94d1221322224192511148c33d2b11e24a8f8bd21e6c90b16b41414291a3229e909361bc44452c1851921e4345191f2364b44453b09e488604912a6a68a59512a69788924615692915048a226088c8fa0a112250c96a3228c6c94a08311e26c8f88b2a65649125a4e41f4a54140d5292234408cf1764e49294226c8da9e3052109292d53c308ab2c531)))))
(br 134
(br 86
(br 140
(k 8 23 0xa1133514288ab122529710a628c418891865d419e4acae93258c2bc45ca110a4f54316e2c294ab2097a524497221e8a850c558c32949798222e50c96a624e41172e24ad734e44195f30230c538b91224a4b291f2b2525051051472944156525e45498a3629e6c88f8a7a86252224968bb266618ac99a23619a99aee36430ca7066a6e22e26c6785150c224a71764a49795920a988609310c118443853a3e0a25d85d8e64b4508d92ca2b2a2846931122224478a71b2264af0913354b07942d11)
(br 133
(k 5 21 0x9b92b1121dca69652b21e46a85793256c8a9292424b44dca519a16a5c8a70a12c44b4d9)
(br 91
(k 6 24 0x131364bb86c94d10a4bc5ca9e2bca493b0be4e42349b09b28421e4d9292be908928862524bc532ce12143c6692947c17298a0a29a294c30b1142a184888f92d26d1109289526c3792f14a0dec195628633cb5)
(br 77
(k 8 30 0x2524c426e609491161f49292d2b20c2508d907d35453abe25287847d5f62429c559472b220d7712d26e564b591f286b486c8c156c15688a9a09ba0a9999731256c8799e0cf4ec9922a14f4cca194a15f4c4cd060a2221cb28d528e534ad9592724545288525a414c311f25a15694a2e2861431a42b8a70ba1cc4588715e4f92529a264529721429584148d09ba224145aa7656c4853129a29c1f4d90b51424c8369aa2624a46c8f6454284a50aaa223545295927229c4e49b8a329229d0525a6185099a06920cb954421c4a49d857304a788f25a43cac88299e3640f4d50d9214304ab1051425648f8832de29c9911121e618989721426684a4c12943051511756d7b)
(k 7 25 0x292077444bc94d22a468829821e4284a50a122230d390c322e354890d509b98282a5214309f30c4196a4b48295b22a2949906191a5382369691a5e4449490e64cc8f92f1325348b8c12221a49496208d2bc9991725229c8f9b21434c43d91514a224488a733409950ca68a50f29497213705ca3e9d96328a56447cd920a45d5125e878284a52ac4c421c43d314ec6085aa9a132a28cd1720b12aaa8a5214a55838a5e4152b07321e4b48f)))))
(br 96
(br 130
(k 7 18 0x12b464519211865ac8e93b08fa8216a5ec29917146a693629a6c826d4f4c426d291572569c84c8429065b8264952ca2144f85088a1a48f0b709923c4f8de05b4ac4e51d42c13355c9c8c319cb786f11f1441850b1b228d37)
(br 60
(k 6 24 0x4ed2907e254184a10b617c319370e621c9c84daf22764f8a329409b4a4930de4e43988514627c6909b42c47d4d0691424188f05293628d0f11d14a5b889)
(br 46
(k 3 3 0x1460c346483)
(br 178
(k 6 20 0x28a25e2ae9d8a794b50c29829a360faa283ea6228d4106d42c418129434dca107f1bc1cd5509a14242c3d11f4a48e94d)
(k 8 30 0x2f8af8ee45c4a8370fa14c4190f14b15c2843d32a1368e8a18d623a50c3887711c1c52f09b42c1ac4d90b23a8c97922aa08094a184d1b2494298a3106508694dc53c9da520d21dc2583f0c64dc5786190b26e1fc8910625448826d1d21c0fe5293e04ed7d1843b8c32924d87f23e29e4ec8db2a0fe5291909b21e46c2c83f90619cb792f23e49844a422baa290b26412924c690a527c4188724ac096a14124c8792f24a14c8b8af26e50c518550fa3642689784489918621c690e210e2642f94a27cb51222143988a0ee0c3464830d60fe3491d099114294710992dc85841a1e2d85cd2b10652c2083884523a2d477093106be8508b75c44950f0872169b8a313e06953c531444a44191d21637807322e216388770fe1acca98d504268332425289e92f264a125220c4888910a21e3e91e09309a484989170e24d8890d628c3989125e16c2884d8c62ba3f8b72164744788514f20d4d)))))
(br 138
(k 7 21 0x6914111b4641314bc57c38a3e9d8950fe23c4eca0a7226257ca594d45cbb851898a5eac84c99a22e4f4bfa362528ca862ca46450d292364ed2b0595592bca492d14b2c423d812ee59c29d1b26e1c50b3244285353b43c48525)
(br 152
(k 7 26 0x38a525dcc195f2b6564a28871864cca391714114b2362caae88319a64823c712954323a236232254a32961d45893b4e422ea792b14e4cc948fe13b46cbb8c30aa51c4f9410c652cac87f26e96850aa226c2728e95f2864b4528752ea4a4b71292824ec4a537186474b395f13623aa7a1e11e2bc4bc2eca33249c95153413687820d4314128617c8f14e224b149413e9c8c30b753453937232828b5)
(br 146
(k 4 12 0x1630d95a4aa95b2fa1e4a093925a5c450921)
(k 8 27 0x949452b61fcbb890890a52244a2a5e07548451ab21461b54d0908ee2764187f2b65a9121228e83194d0fe588b28a3236a088512f43c4d95102163b94723e23c8e97712621cc90de4ec8b81d5214a48d94d2a24489b10a5053912929e47cb725a414508c288296e26e1164988c92f4cc4d84989ea3247cb684cabe6d458a7227229ea59371366343a92d28a4ec1d52108f2c54306d25ead8319172dc1324f53910c2169c97110e41453d170369323b91d0d657c9d88516e16e4d87d1cca111928c9489b91b43c43c53a9a04652f53c8591e25e0c6266a796722e13928449a564795b09ca862388714f29c11e50a6e43c4b45f12f55c5193214e9d8979432768f8948d6296a68a78a72560a745d4329a4ec8fa360a7a3e4ed393025bca590f26e2728c8498a709e12c1da5e14e8d87357cc909593712b56c99a7227c5896528a474879690994855105092626c5d95110e48447c5f2d4a5))))))
(br 130
(k 8 23 0x15a056b425745ea6e555231232dc2955b19a26e8e86ca9e1b2b089cad235a36a8e8a12fa095474508a50af2b44ca725b48d98226e2942944d8a788f2853913748c26d550fa9e88d8c30f227c8e8ad29c21653c5b9174e4569491394843652b26648d3f1391174f44e51d28229cb692b0fa3353104acad0b54dc908993049993d27e2ec5e8cd14ec686c8578d92fa4c44991d27a609234a42568da2a14511e46c59d2b2625bc8b95b11d2624849fb2623a5b8a0ada4cc4c8a13043053d17a4545a47d19a48d1f)
(br 133
(k 8 30 0x539290de48c6093315f01b94a978a28be4fc515b3182504b789fb3e62c578ac87926c1f52350c2f45686f1324f4918c106a1acc322a0a55149992f4b429c9cada0a15141329eab24b52511525e56c928ad3348784c84ca4a1f43896d07e2ec9791b2d42cea59332461f4cea3a2366ec5789b14e5fcb0842a6654c284a30bb6346c8791861ac564810ba2b29697d1254a45654307916a5684c99a2365e88d99228a9c8478c127e30c304852de4b43e8b7ace2d51d15114a46c8793925a3048aa5e9b82823ca86132928bd22a22e9c92d0a133428a9c9920c93348ba5e0bb2b4b51254752b)
(br 156
(k 7 23 0xa0aba4945692d09a6242f53d1b25942f4184b7192334268510de2b46c985514328648ae14a9785198617ab4828250d45594790aea824188f8bd19a2eeb892515a1e4890a0aca6088f88f30629d1d45c22e474a30f22dc608ad0a127a4bc2d9370de20c9691d59531)
(br 135
(k 7 25 0x8f0a99415749e8ad25a22e8e902102c189492f22e528c192b59c52d710609024b45289f12f2a6214568c14dcc1ab612628ca993316a284ad8a508f5c46912557c62c4985652f2844956725a4c82252f1421945b95b13611e3c97a0a54dc4f5313241065049f8a31325cc95a528f81063089329206920ca49322d436a5223ec497112b56427cd910a284b692d05f14153c6194a262648b497a5dca3851a6e3351b12f12f56515)
(br 155
(k 2 2 0x98883)
(br 77
(k 6 19 0x1862ca27e4c82b8690ba28ca515e1e4a292150cb089495a33496a2e0575a545c66a865b491a3e27e5e89888747447d75)
(k 8 26 0x515430978cd25a2bcc94c4b2828419c284731862385d1469786b256528a18331061bc8911f48d1704552f324918b728e5655f0b75d41733249688b8a529c8f8770c320c2bd634bc574b19332ea54cb096715e52495a820c25b92328a0a505e8b8710b61bc619630ba515652642947910e0a706e1dc454af4bc56c51a9e14e2f9670d61425b8b495b47c0c923d2f334595451865e859d5946c5948a93d2ba4b44bc5ba9e5d48d84548330c564770a595d53d1f131334a2a521424c4c386f27a4fc99852a568e82686d08f47420c7d0ba14a2547908320447c650a11bc5788fa2a0faba91b2da1ac3b98214323e6096a04497a2c6528b70e64ac16e3c8d248c328c79068b8a1aea21c1e4c106946c4a48b93256829e5394325e22e6189328e9f88908f292608cd1295c44f81828b88729241ab20a34fd1d0812862f45789f182358a196a2e65249692110e2f4508572829591b266256918238ee59d25))))))))))))),
(br 106
(k 1 0 0x0)
(br 85
(k 1 0 0x0)
(br 139
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 149
(k 1 0 0x0)
(br 113
(br 108
(br 98
(br 130
(k 8 23 0x10713746c9c88b08218422ca129228c5d90d2ea494b08712822642ec9987315748cb593713654ca690724a2669082ed092a626c8312552d1f08f0bb28e474928a12de8f93903ea361149e95123e839232b619c378710bb2648694d13a9d84ec4e8a147cbf0a523a1bcb888126e24c2c81d8a0ab21323e89b2dc164a8975132504cb1414940ec7501f541264408ce09921246cb896e2844987523a494659071442849c8e20b74e4388832745fa260c3a8e4dc8393f31a4f425d3344c8a92306128448ca52e2484a90750714e4508a513f27d0b)
(br 95
(br 84
(k 7 21 0xa282089382e9320c23e8a0ad2284871024444e53d07d4dc4f47144c27289a464bc19c319392e256ca289725e4fc40a1613546cb09872d64fca7881272444978d210e444731511ec132898898892aa569612221ec4ba2a132112438691423a89f)
(k 8 30 0x3042264dc3892753c4b9310ce13aa090e2643d92522a444348338a095512e5449b8a8a6a1112643294313124a5449ca1a1323886d1829394d093a629e824aaaa264f4ac89728648c8d94d4845547d0c3a4a8a90e0fa4551d0531ac2823043894f2961872651b2b21329887921c8b0e62265082269394f0a093a2986d11652c3990e4341596b22a37892a7e12e22c3e93f0d23a92f00a260a2646d1529a1a44b841a4e22686843a222263790b2342344545d9772a62849896f2ce584ab95b0e64394d099444a194b27e4343792f21622caf91e0f22465e423829a9e17c2a8690e65042c84f0da4fc37a4e3d95a13a84847c51c6112509190e62c9da3e5d84f2de2468a8972162369f88fa82848731424e421cad26e4bc9f))
(br 145
(br 80
(k 6 17 0x3043051d11d32c9a89f4249788b0831768d851d0927a388851132b444c438de13e5049391b10e23e858752769c83b93f21246c4188721a27a8f8849411fc2ec5693e4c8a919910d55d33)
(k 8 24 0x50cad1320de6591b06f3041f507013c972165d4ad2364546088b07e1cca28f620417c1274454f21a4549711157c44d071271a44944754f26cb7083041aa22f9520be4748a93329423a4b8b09394545d93329e4949d9571521e48da7e2822949289b09b2645491b1163f8899412b226c9894b2c232c3d91121a53c4553b47c4348e85694a4f825ca389f0b25544d827a3a5b85b8f6176839111553044583e89f2941f47508b1b42949d0bb1950909089904317c86889a2a46c55d3f0851a4ad0c21fc2b44593e11318243863294474899071bc554a293523a12c2c8752b68485293a23e22a8985694a27c2b55b10949c21c970b71bcbb23429e1e43895a1ecab9412621a43b91b0fe5144cc4094a27427cb71272652f))
(k 8 30 0x4dc5289c8909350aa604348a525e4c4999454dc5482a97615a3c88392f26a468671211d51310726e9d890a9a0de2ba9c84c844d3d26aa092f10757c514752845154d1374cc4dd4b0d20f24d889a8e13a5e499a22938272a294241821c4f52144ca79432be52ca692720e8f84390b29e0fe4c94d46c44ca291b27e50c838a51072365d86d13a84855c83a263e825cc114a1711bc9987925e4ec8887d44c4191b4742b417c9f89f29e9c93b2424cd2521a13f44d15))))
(br 86
(br 142
(br 145
(k 7 26 0x1362148f8730a6434a8aaa49c53d650de11a228af0a7a224384855115432c1f5af1d4176a792f2dc43497a6629e5c5751334942348f94a0a726e6549ea0e49c3188711614c5f8af27246c47d1160c9f8bd88d16e8989b92f4d45249e8830a646c50ca725e48515)
(k 8 28 0x5543287b2ea21c4eca510a4f48691322a045a0e2de5386f08b1d418d852ea46c54cad93b454a388729a46883a9e4f49c91310704e8d23e92eb681161f418ca541cb194725e2ecb28554b45093910e4348d829d0753c298b5a2aa182525293114e534b286f41d510a1137294a58870de2bc8a91f0a64352712d4d45545545551328621c3a9652724a4a8a362369a85251529a444a797921a5ac9ca3e5f849cbf25e5552513121a4943792f26a49d33087083a4e9d8a7113444468ada6650c97897aaa20e908928a72764cc979872228d89d95526a9688f9110e61bc8da2a11f18c5b4938fa49499a6e2862869291f1255b4968a715d454a8a9a6482352d12e41c4c49990d12912ea78fa494b7))
(br 134
(k 8 23 0x26a12f454ab96357c5b85ba2650c53c9688a94e2e25244a4850912868a92f15e2523a95126a918bfa3e25e4d51311f4945453349c53c8a85fa2650d5509a89924693a161595944949788b14e4a49e9512725f88511a0eaba95512344c9aa8e1352fca394f1354bc9c9252269889689892d1964ccc397526a3049289f0de9188b2aa4b89388521650c9793b11e24e4b88d29a2648f93911683822d0724a25c4bca728e4cc8f89195e24a85891a4e266a8896a6a14e4291309390b116469131068a853a724d88992328625c48c8992549c24e51c9898344d3909da4a25e9388f41c44c1d5250d21bd0b0a724e8a83e91346cc9)
(br 138
(k 8 23 0x286226979212224e42a52511f24e25e8991127223e9288fa6a50cbf039a266489391f12544c9b09b24a4bc8b09383d11650c2985516ea487d30e17e608549924443492f46c5045e45e58d336524c591f2341523e893a825f98128623688ac20ac8c92a5130ea534578918bf57c57d2f08d2dca1aaa15e18244d270a4a26aa93508e50c3588991e14eac8488e624e29c89a4a1223d89f113324234aa8c922c4d838ad6b68918a08911363249a9392664a4af94d2d652ca193b4fc970aaa6e4d4a594d2b20ae8fa1ac2c98b30a49c1f59544cac94d5044783e9415e42644595d52418293a4a3246556b2868589b92512542c4794315d47c9988b4b444c4584d88f91625c44c8f25e6083708b29c4489915e244a5)
(br 154
(k 6 24 0x6554149c505472862229b857a9a24ea5889a362269495f2664fc91848d132949689693611e4b8899234ec3499d0af4bc468a1)
(k 8 26 0x29446c23652a3e56cab93f24614a93a6229c97829d3113112e0a74c448c9718c608a1146528508a52442948b0419163a8988de0d22894d2528382954115416d2945095b2d22348892f27253507107554a094914ea7848c8d8af29a51c2bd1f29e9885310e4bc94aea2e24c4d996b30e56c9794105894ab686f0e22a4479110aa2aa14652a360fa3a8af10e4853b2661270439275043c87118248c37a2605b49c6098742c21c8b12729c3987b16227cbf20e0f64d94314a22249c49c48c9b44c1f45388b10e14c998b124652893a3628e61c93a1620e61d4d10b50cc901f5272943d8b728e4a44c86f13e2fc9991110e1215551328648c9892e09b49c859332421bc9199525226457a5e92856d0730e09f94a24e9789f23e61c4796b1314441c48b41c49c6f0aa20ea788384594a92893a524852d15e21c4eca0a261524b4bf1254cd3d)))))
(br 130
(br 146
(k 6 18 0x23c1362dc9d15220c7d1211942c8a598650448430d1b2164cca393b2122bc5fac60329c83eaaa1025049685b272528bb07d4742a45f9921391c50d)
(br 66
(k 7 21 0x23e32c4348e91f0a153c9489346c4d826646ca10c2204b79510ce5ba722269d84e89b0fa5388d94632423aa48aca7224ca894a1425488989fa7228ca38152a29714dcc89292728d94d0434c314a8da0e11b2849489b2768f89e90208d46d1d55415921a42c3f88f1261a4c311a2951b0fa272949511024f44d91f5841c51511f0b74dd21)
(k 8 28 0x10713a4dc4196e5fc649552b654cb193b26a264948a32420a6a5a22c5392921a5093d0a14cc9da3a424a38174a39594b45788127e4dcaa9210e24ec8e90948c1894cc9496d2848e89b26a89846a2a14b09911d21230a922943e8ba89955452c532844083d01bc8d2122646185311e50976296908a78e22ea5485daa24551b11b1072be07130d231321468d9472dc2dd0d24250420c5faa22be3a84ea6a2a53915721a11b27a5290d0a290d2bd5508b26c2351327211a2c94219c4189990d2924b49c88127a1fc83a3a454475210a1424cb07d12614c3685f0d628c1c4908ea19c9f8a722650446d0917630c2968d8bb0ea4ecae9232946489b16d21a57ca29352aa29c618bb1924dd4d0a522683883a520a3284908b74e4a888f9234f42951558430c2bc2dd092c64b4ac85ba9a1c4898aaa7216e4e84e8b21862bd0d284434849463242744f97e2a50b)))
(br 82
(k 8 34 0x4248f88f4f46596d0ca4bc9987910e192a49692722368987525a06489a16c8d88f60cd78652d65fcbc84fa6e1821d92f26629c16e8388532c41d3d12d0ea9c847a622722665ba26236b69420ea4ec98a9609b0c142c750859090e649d5f12618410b23d5f10752c998fa07d26cab85d1461cc429092629d82e86610a4b88395208242d61324324afa460fe23ca703f8a741c8f8a31522145b9272462045b09b0fa3c8988b110242c3a93e12d1f4cb1760c13251d0939924388e84d8be27c5792f28647d3704ea0e4483083a94542c8492711247443a360b109b3048d92f24e29c989928983a9324a52515f2165548983044493a4f43098d2fa216968a3324948995040b68993121652c9b8972822649495f10921691a6a0fa13d27d232722ec4481128f88d10e2a48591e29c8d98326e28cd09810ea214b899203f4f444a5e24515)
(br 160
(k 1 0 0x0)
(br 134
(br 70
(k 8 30 0xb119627c5d8b71461764c95d1121324388f514132919361d410e9695e116858b8a2609125a58c8da8a4743888f1465d4c10608af48c4fa2a14f2265343a8711329388b2365088ea6a123454a791d20eaa8a793b23644c4b50761c1824dad625a4ec8d92747c5642842ec6516e176228a748c389152d628eb09310ea1825196310746c89848a4e4d4a6a120ca26c4793523a1d44f88522a4b81829391f53c3056b11e5d425e93a26176ae93513506526a6088da8a8485889206349ca712715e16447a2223e338609094b446d0b0911ec1d4cb0912aa12660a2a5f851c55caf25e0a72452706344449cbb1474c44bd1d03aa8e8da4644d3311511b0c11c50911f0f293860a264c43046312f12f46d231272268888489b24e1344489f26229c888bf25e1cd350bb1d428c4747d22244cb115d42c2763050912e2ecc292741cc9)
(k 8 30 0x1bcc929c2c94b1829389912622c448264a725c3888392d28418c8f12311ea384492325a9a8284c310a4d4ab88909349c4c9230fe8585d4a11122643f88ea6a8f88393e23a2644897e19224c9e91f10a4cc5f8aa093992539350ea1548591f182424388d20b293510a6094222c9987d08f56c4484d0ce5449887b1324948890e0f612541cc921647c3a93604391f324389825188394f23e224478711325fc4f9252725b8474bf10b3249287113e1545b88fa6628a9687510a4d52f0910711d446d0b2224948e86713e48caf1252ae1928893910a2dc9793b23e46d13))
(k 7 23 0xde1165888716e4cc41d1b11e5b44dd3514e0b74dd4d0ea28c1d5092960fa534899350ea21c3f8b726e928244a716e204909120ea4d49288f4c4424af1430a141c8d0c911224a918b115e2351113d22244cbf0b7292304a89472664bc9391f2224d52d)))))))
(br 100
(br 141
(br 90
(br 96
(k 5 19 0xa084695a50c3f94525a4643d8912164e48a889a3a42425c3787f23e14467a1a0fc12e568d213a328a5)
(k 8 24 0x1f4105534aea3217c8a9571221d425c5282951925e544488cf0fe3e91224a858189521063688111a4283287d1a41f4a721209f09d2ec4188c94e3395528a11f19d2511618caf90b22a49c4743694a5c84551f25a41425a42c8f93a2341851523241427c81061294b904eac23482ec9d16225c528a720a8e830c8923a9c84549320a2ec4f87f2be48c2f8970d24888e8a508e4543692d11a2a44b89f2142348c8a78c641892892a3e4c499935246504ba9392c2514b9848a0a4742f8694247b07525a144208550be1943598f0a755cb983d8d24ec4183d9221471ecc307b42422c9389313e8f83787f1161f41a49d0d627c2949694e106848a644d0d10d03d08e92d49c3a8d2494829212965c893a3e4e416cc310a0d24b88295213b29c2148b08d25c1f49f30e89853861a622695a17229c8291d2961763493914a2a450c54a7613e1f83d8ca25c4584f89714a50c858a9214505150b91511f44188b2b45d))
(br 86
(br 97
(k 8 28 0x4e8a78691bc1783308e48cd794b0be19c22a348268be0d2338b10ea10a21cae95f22a49c5887529eab88a90b20447c2f8c64ed3707141c454830870870e24f9121063d8a5042b66479471152424d49892727639231a7e08591e2244fd150da4ec6929c4584e84ed1511f49c3785b0ce4846315225a4f96115f4c44b45648f04e2250b29a2428289887a20a3888b1150a72750d10513e5744488b07a23c790634759d0a7a861524dd1f1155648696120a484a396322604e8e83d0e226e4b48691542d8707520a1422b24786f27e1949c97f28229d0b12d49c23d4d0a924e898b283aa5a5543890514a86885955454455115c410b29e4291e1a43691326e13c9382690611c2d87908f1ec57c9f847a1624ea78390f64342d8692744544790e24e8885650b1068f826eac87d274c291d27e544a187b0f242c2f8a52aa2a8711252a4c1)
(k 8 32 0x852ba06090a8994121a92a6a0a74ed2d29e22698844c5b2f24dc4092f23a22683941182938539132665049b91f544434494a526629c9b92111d2a23052750c554838a713449c4287523e4b49b83ea0e1824682be83a5a538711a423a45822d2743449d1f0e24cd1104ea6a8288f8318a5494b3893a6e23ca895512544cb584d27e4bc998a70a747488a2a0ea4c45046918227c82a161112244584194110221cb191d0310d24e96b2964ccaea6e214525590a7614358bca9e222aa9611814c42750715947c5451313123e27caa95910a858858692ba3e85048aa5a928429612aa4752104592f2148d08590a829720bd927495132a421a53d272422149b9330a541c8586091d44c8283e952504a1))
(br 82
(br 130
(k 6 20 0x434a72e22148996124a11e84850976276244509352fc5189697214542c9c93b1256842c92d17e28c2a87f0ca0c4b893a2f28c9150712a4a891d)
(br 80
(k 6 23 0xa711f20e2762fe52c5fa3e3f84b216234a289da5e0e293860a3a86847a6228a8c852453875262584448b14353518310d5252d08f0a63046d127107465a31272828988990a4dc60cb9)
(br 134
(k 7 19 0x5b12523c9389d47c4b892926047a0e2c44989d16c4f9151224bca708f1265f81c46d1260624e8914b44bc3192d08494e175071260be8f8d21412fc870a18931869d84ed1f2fc16c631434b447db512d41c858a2a3224a938478d217ed192f30414ea18712b209123d2d15d1543c84b92621c14cbf1410c6608305274545742ba4786b1765cd43126464a094f17e4bc939452669da920da1d43894611e50513)
(k 8 30 0x11d0712e4538ae91d152518588710c242884a0e22a4643691323c41c8cafa0e2232538a9212468428fa0e22e52d1821612fa22c518b90b21940c87928a6841896508d0fa1e4b14241e8551612e24284695d21c35649c9a90b0ca524209b11125855d23226844c2c53b23c499521262fd150a70b12e454a5a26e1f454a820fa05233a329620fa26858aba1641887910b2244dc8725a29c3f93a1451f41949d29244c9385515d21649c8c847282454a487b272308312fa03f1f48506530c458a307110e4985a47d1074b4ae9ab2fe4543d88718c3c835857d3b23c938a310e2f6429a71164688390b164c10c11628ea4a16108f0c211e4e9392925843c8591166083108f0fa2e82694e11611e22d1f2c4304854944882e9121b47505952541c3d91f17e1b42750b15223e4ec9694b0fe152388971461d49a8a710e1b48f226464979450d224531))))
(br 78
(k 8 30 0x22a22241c0c65391e61861a3e0d28489325a0a1986869210a25144992d22242c474cf27e4bc8f94210d2442396128c28c268aa1864348ea0a1469b847a2624e1bc6190e2e24852512525a3e82242c9612ec1bc630d623c8588d25e1fc3490a15109baa247c349592eabc9130fe2341ec4d0ca8a85d2c210a83893a4a5c4908c8830ac24844f8508fe1425194f0ba5c448a0a2925149392542c24abaa8210947c9194509f2be9b8505432c622423abc90a678cea5a24eb092f2262eaa7a225c857c3d94e50c8e88707b2e4618b2a4e14e2e48494621a9991f2a214685a6208f47c49913276444338a10a492535e27d4d19e42828a8688d26e33c6324e25c4fb06212ab85514611e4884787d42cb11092261fcbf04247d4149683509a5845095204cc32a9250825e49d355a51306a868434a1614bc88f2c226a2293710a1349687524a0630651f48892f23e2fd0d2c4a890b22a2a4c1)
(k 7 23 0x155053922a29350b13043051326e262a49212725444251508d46441c5193323e23cb295113e3048c8b122a5549ba5a0a3234389152be5449a85f2ec44c28d0913e1d44b9311264dc8707d2a4284134bb25a618508ae8fa4b48a8932f242cb90b114e5949c8a322a2045492d186928588911822849998d2224b4b29311725442845522a8e889)))))
(br 132
(br 130
(k 4 12 0x2a41524794a4d48996d2162169088116a928b9)
(br 90
(k 8 19 0x2625041752314d4fd2d27644cb90968f648c9c8b149453c9d935282868ba8d21531263da3e04749caf87327244c9190d15247c530968971263d95127e1748981b2761761690624a4e449969282b085bc9314347c96a3a12d1f426d0d0511246d54323a4d4b288e90d1fc0fa9887e09b19c5d10d1a429c532a2aa861811d5f26ca19331430af87d26d2547c41c4192209687d4349b0c61b4469392ae2044887548c5888989322c07d41ca19334948992e6090b)
(br 82
(br 133
(k 5 15 0x14e2be8f89b2c62e4938a312627c5f91526a4fc50983)
(br 92
(k 4 8 0x11f2c22c44995128228507)
(br 81
(k 5 13 0x498548af93617c3045b0a68f9350b14b48e95b08f11c93897)
(k 8 31 0x4b89c84b8f6af8a1122274468af87f18c4994e29e6084ed5b1262b6ab84ba864c48f14104ec7f57d2764407e9196312e4fa0e1768f8a790e23e8a8a7a8e11e1f42be5088b28e50c43a4ebf88fa662ae898bf4349f82d81c45b2b683854ac20fe9a94305b51c50c6508f26a50c7709b09694e2a53b49c2a4c997e24e4983ba6620e07f27e4c49691e654b48bf0ee24ca993d0aa234711151d44e9430f222c5d8a188b2a657c9d96249d1f05497e4389a9552d28984ec7709d81f936af94347c1dc6313b53c4b4096ababe8388b14723e5f848c34ea394f2c2594b493d38a0fcbf91f22a30a47c4b0b29d91e2be3d8772a622cb18b60e23a847877272434a187b11626c3a93328e9a8bd9262aa48d13099abe9384d8468b64e49391314527a4d4b993327249d472aa4b4b087507d1c44b84d9264398292891861d0728e9d87b09b47c9c92725a5451d))))
(k 8 26 0x2e448c9294d0d25f4b08c11425148aa3a6042e5570b95cc9c8494aca3e56c9f9810b25444086957c9693128215b27425c48c6b91e22c519620d70d221c8f51c49d1f11f5ac20d631071fcb089a8c130c47d4d10711e5d80fa8391e5fc2751f24e13a92a8612509a4e93611a10612e929821fc338872fe58c2f87b1765f8468bf27c09b0ce3a8588fa6148e95528211d2856509b28d070b12c6505350a30ce23c3506933c11a838f65148a8d728e5389392525a244b183528a4c457d154e42ec234b126a23e9393914e99a1a0b1494549271221a4a89392825149a92d2c24c40fe8f9410ba5cc1e97129e4b49893b28a4d46789aa0e5ca220aba4a4ec9991f0c14d4939394348893127e5445c90744c4950b))))
(br 130
(k 8 33 0x7d0b953413e3da3e28c478a78a912223c850ca2c62e88c9421194d55d09d1466b842c9d4e4aaa0e51ca2885a5a4ec17235caa93917e4c50b07d2a426e9aa9e216b193b1315b42151949426d1d48428d3321a44c2625b4679772fe5bcab953061d0b41c548c352c5b53713151c8a93b2aa90890a725845b4a12924f48691d29a44cbd84b52309ba625550754409b494a689d0d71525fcb0a164dc26d514845b4a12f68f88fabe0d747c47cab8a12628384da465e49e9132a29a8495214ccad151272388a5)
(br 138
(br 133
(k 8 25 0x29d251821392865fc2152526a484a0892a4e6b89b17e24e9f85c4854bc1bc35ca70aa1cc4b8bf0be4fc5b2b449c548a716a23c9f91a18248824a0b6569ae49c8cabe26c4f86b97e2d4538890695042b5510c1514498770ad4bca512514a51835c9394513aaf95112224c90972060a9224d7117e2d45c8a50ee89856844d3f13e4290d17250448d5f25a28ca287724ec18214b908d44ccf0c089b122514ab95d0fe69c2b59549ca186ba5e16b2ba26cb787127261caa9532ea4f4a5abe5c435cc31462442e5455b44dc93b0613627c5495533d11)
(br 137
(k 8 27 0x4d8a926a08f89313a1d4a50ee9285311659c2952f32e534a098926a608608b209a194b514149c29c890a9214a889f8bf2921bc978a511e22c2d44587510e4684fd255945349293d25e1c49b06f33c9a897a4e0d2868a89391521365a92f282224299350a0a4a938b49411c420d6b1354cd1f2b42a2a697b1274949a8690ee24c4897214d1571574cc5aa3e33c5052f14d1bcad17e29c2b4a516b2a22d4978bf2ae2a4539414e43b8934dc0ca6084cd3b4f4a497d306172a685110e33c939812ca1b519)
(br 145
(k 8 35 0x1844299325e5b4438770e61ecac9190b2b8937086154a289d494a509d434489391162ec55c9795f09a1d442886a664dcb693906b823d3b47c0ee228590e62752d29435d7712f5143a8276af97310e4fc8f8510ce478b6204464c693d0ee1ec3292d0aa1cca290a22d2512220cc112521a4bcb509f90a21c4f96f25a1dc21a2a45d8b510a5a44f9414951f2ea13a9c95714e6184792f2244ed1110d0b54bd2713b4741251864e90a5041785f17e6a49f95513e2d4b90888750a19ae97939111524a710a504438a097122c4b493ab224e8681d45389d1362349f88135d250b947c57cb515915118254d430aa43435d252824849b854a221aed392730c2be6188b14e5283049b17e5d431a3a26e4fca18a18be1aed3847a924349e8bf09b1868f9274ecad05751d24e2445287f27e304afa860ad49d5708b2243888f28a1168c8528c21828685aa7613b2b5390c135d83)
(br 157
(k 7 23 0x3042494a21a2b45489f12f20c2b5211765a93d0852e42d4810c1474434d710e09a24c91127172a888922222230422421c5ac9b1821d43f2b4418a591e4345d843456982528b9a866180bf194a513a20c2e8690ea2044294d1526091d12230c8895117230810e528bf266204c14640b3849304998911125445c94a308e217214a30841a1a23423ca92a22044284e9762b4a3)
(br 142
(k 6 22 0x4f40b6c198f17e56426d532d249c0c6a8a96116b584d93e4cc3495a2ec4cca30d70d22ec488a31824686094a26697861093a9a26c3b8650c21a4498a51225a8cf)
(k 8 23 0xd72a2ac8a89460a8842936a6a96272318710714cc50c104a932a5ecafa4a2b21364393319e1d438883146608494d74bc565350c124a4cd532b41592b4c11522e44492108a4689102288b13a5449e9692e62e4aaab218c35cad13330ca989129430c52c9e93357cc197d1495742a2a5a5a10e4695319ea083049784d8d25693913e272548a51225a8294c14640a315aa59ae8685ad992be60c9e88d1821a5110d685c90a5644896d0ba2d49d11128c5f93d09d2a22e2ac8438aa2e4234d71331a4ad051933274bb1511c42b229a5195a9f852d254b41c4a594a2ce17e4fcc9842b0255d5327a27ea589108509b29654c5f93f4949a8b5294c12322965c4aca1a0a94442eca30531ae1a45289b2b45fd3305290e52c2b49b3041c45c8ad08a4684959b33c8c848a1a15a5a8274609162a45297ea1a4e03d95a608812a24d42945f10627c3089121a4648f))))))
(br 147
(br 134
(br 162
(k 6 19 0x9783183183b2949785f24a60875085a2250c8d1761225189796a44c16a284c11762245187d17e2883052321c28ccf07b464a693b)
(br 137
(k 4 10 0x494528bf30433c4d8890ea2c49886f2d4b285d)
(br 131
(k 8 30 0xb794e4ec508b10de0f6619432ca2449d16548c244bb12614e4697d2961f48c89c9631462b49d97d14224ca187d23252ca500f21894eaf96f24650ca587d1262beb88468da0be5891f0de069274c325e14e495110ad1441c456a6a0fe52c92a760e21342e94211f222568aa14a5d85392f23e1fca585510626c5886f13a1f4910a70de518508a733d2d09b018c9b4ed2515a0fa1b849a9e14c348830a5284489750de2c45a496a6a10624c529861261fc5109328c494cf30411925a17c9a9611344884126c3288d1120ea4988ca9a1243e896aae20c52d1f08324625c2f86f1629d8538a606926cad09333cb5)
(k 8 22 0x2ba4ea4a58491848c8e94a4641283508a1544cd2511d0be33cbe86f29252d4305fa469698213a48c750bb0aea4624629cbe91950ca592d5951106093a29692a9a0f62b4b096d0be1c4af9692b22349e92d5d429d2f09192f30457c9794d55c988a72224953513313329eafa7210e186528a70a24bc28c7524450c20d1f12253420c532ae6345893925e29c4496a0cf8b65691109d28c9e9791421621114b47527a468928ad25e28c5394a1464893509d0a66184492f0ee24ca58a72d50b))))
(br 90
(k 8 32 0x14e2151315f26c3d856a5e25e9684494a24423e969352a244cb92760fa0f69b83babe2aeb385d04997242c3c85d17620c2c88d0278a24d84114a0fe488b14b41643e92521420cbd8bb2a28f842a262da4949aa7625a12228a9613615a3a98223e07547c9b12e29c9789305e2263783615aa081f52511212e428bb0ad2e44952d0b225e988a70b42769288129655c4985690a10a8983798614c2a4bb058c9b1864950b2ae1fc2995b176294a593b282214588814b44945d03fa4a60827e3d93b0ba3e8850fe304970fc16324a4e8ad2e4cf41c2ca4b44886319e22c4ec831f4538651125242945926247d190b92264d545025a5689d2a25743b8494c4a0a0e55c3f92126e4fc898c12c24e48c94548c11f14b4bc9b28e1bc2d8bb1162820ec9194e51492a5aa1825c488b10a24e4909612fa52cb48c109718256896a9e0ad3052519727e4845287929658c609834dc0dc5699e8386314348d1d)
(br 162
(k 5 17 0xa4828c4997f27e5048e9194944398327653cb894a33ca6935)
(br 140
(k 5 21 0xaf9825743d98115d60d0705a544b888717e22c8f9132662ba5494114e24447ca3)
(br 137
(k 4 13 0x28e26cad47c4b856a9e17c3793f25e33c83931)
(br 144
(k 5 17 0x13d12326e2229a84b91f214ba99d0d22845353d2b4ca88387d2864f56110724a4693315950485931)
(br 86
(br 153
(k 1 1 0x9d)
(br 145
(k 5 15 0x4f45d54f07d4d4ab8531164e4a191d17e4442954110e4fc13cc3)
(k 8 31 0x44421616c452ae2fc42ca3102224298b909b1f49f8238e61bc4ba4a23e2343993d1125bc378b914a4dd411064eca194d23a5a41369a8af8aea7e22247c4e98233cd992f2b626eb88834942143e94a1aea681349b26a5a44485b29c4944e99119e1d4a688327a5c48888929259c3c9372862846095d0d24bd3904d8854b4b914111228428c832723789d98114e162bc8a14750714b21c17103aa4a2244e93f25e674a4abe4285c8b60c6b08928fa23e1fa160968b6224a589d2f24bd0b4c42fc96a7a2169a852ab614a5089694e23ec1825a31a16a08872865348e91610606f274888851422a44b51f14a2c650c239361cd0711652c4b50b30c16557c5396925e66cb18968755d4a08b18d74944954b28614b4b4294c10c64b8b692525e5e46b93d2a50716528233c9692f54c43a9e29626a14a53a5a21ca688b1612dab282888713552d4f1a32ae5349c9b513a445411525d551)))
(k 7 30 0x6525a10a38a4a4e4a695717620c538a30a52e497967139284a195128215d1f413607b2147d15f3362c449a3e1649b94a2ed2500e64d8931371dcc49393322c5250f614cc0891294519491764d44186f4b4494a70b0a3a5c4c08811224443897214a4f55112512525a9d850aba53c5d8a7146b489c92d5050706317513729492a0e444a09120fa20e4e86310e135311430a741d23))))))))
(br 90
(k 7 23 0x2de98850cad955534a983a94d5b430c98a6a1368589290a12d4c49b9351450705c95aac8a68a694149513028a6248892a6608544cb891f2825649993721633d191312e291830d1f126244a6a7217229a5c5074bc157495134eca288c9070b215a41d352a220e96856a16276489430ca6085688925a33d1d)
(k 8 27 0x222839753024e45192f13f11111129a4e46b90a13f4d5252ae8988fa962daa0852ca0a224ed4314127e238c18c14dc5ac33d071a42b65cca5a6a304a8a6611147d2f2b441c29d111864cc98a46044d1f19e48cc1a6a50c4943c91f5b4988a58852ae9d8692b4550851620ca19e4e5352224e8838c20fa4692f0ad22c44d3314e28c4894211f16d5a442a26444a91812463f8564889ae4c50b02e4b69552ca5bc9fae24f42a88d26a47c9993729e5349886b8b283aa166192f2a2234214b91574d45b455085534a08ad90b495070632a22e44e8d728e4cc979372628e825d310a65049986f23a6795a2444393b4b4a2919)))))))
(br 98
(br 132
(br 130
(k 8 27 0x27215d46ccea7656cb896125248455d252161ecb68928a52424c43e88d2161fc5a86f17e5bc2fd4f13e498929314f417c7711b33c08d24caf8bb46cb908d047a36274b595751c6795b2165849093128446c89885a625b84c8898bb284a39712624543787d252484519250ee9991d13113f2624c85096e66c4c5552e253c8e92148c6585c8269061574c4ae96929217e2dc5849917348451a7e2aa1e5332769283f9421a41841a4830a90f261c5b8a52765442a4bf142a3890a4a2aad9820d5514a1ec439a51fc5051526609d2ba5453b33659c4fd471494cc94925147484bb15d28e4ec998691d51b0a0aaa4c49d97116a4cccb15719606d28441951062aa85ba8e9e899a3a8f85d84c86f2e45086d1411e4d7)
(br 145
(br 134
(k 7 21 0x5b8bb16a2c44946093b30a2fc3d89b1cca19332de23e529271571a417e47c92982326938792a22c51d0b11d42dc494991624f855d4526a4c4a894110e614ac91524e2244d89d2c22ecd705d94216cb68772be1a4284b68692aebd88f9ae49c4756f41c2dc4c95f15f14a2fc4f8bb51c83a36097474cb)
(br 142
(k 7 17 0x27247c6582e2a49820d2838609720fcad850996a1933047cc126656d7116292832c9c96724a2e46253347c3c8bf12e4389f89f8ea8d8a48972de4cc10e8fb06a381428f8b891a439072dc2c4a48279429383048f19646c2d5252224cc32d852de49d3b)
(br 138
(k 6 16 0x2dc2653f17e2a55513b2745284c9251964f87715d2ec4ec9723611a2ec5aa8635c28a4184c91a46c3789744435d27)
(br 146
(k 8 24 0x23c23d5720e10e0832645b27627499843a7208c6b82d9762ae4e44eac22947049f0a526c2ecb547c20c55c8d0c44e49996903aa86ae92920e2785f89f1361bc4b87e16e23c25c35cbf14a5849caba11a3a8aca0e16a3e8bb1dc51c28ebd9392668f95b28a29247c4d9ae46d310aaa7e2c42794f0de1e4988b52722ba839960bf2342fcbb2861cd1112908d09a2fc6553908d50c2649f1622ba65a3e1961556509f0fc2ec9c96a4c417eae8bb1dc4e42343d86f0be26c7725c5a4a2a220bb4fcae939099222574a920ebd82e4cb46d6d)
(k 8 24 0x29e608a791a08d50c9ca2249c2daab9c32921c4adabe4ccd731a222988a193a29e348b727646c6586b823cbb2ae226aa942142b28aaa7614a659852722be32d6d1291525bc5d85f2ca634ca8b08da4ec65865ae21365c85d8cb5b42e45dabe11a5a93915f1394ec9d5150703695d0d21c45a94550cb092913a2ba1a5710a12aa9c93b4fc11a2e44f93955cb091b15d5b43ba8e0839962a4a99312c25945c9430d2aa97d13a1e45f88d1074ec938d728e3e91f)))))
(br 95
(k 8 35 0x11f0a512e21c9317619c2c49f11b07c348a905891a4c853c7d11a4d48e8962265089291d13b4fd7f17f4e424a1762fa365bcad9631dc4751108fa4a2a49a8a12724445b5432c6474d711f276544c996b2f2484b197f11f35ca385f23a4d43d9612869e8a397b22259cad98b2ee5bca29152c62369fa160142899771261dc5a96b34a4ca721cd0d11b45422a8f88d304b79671475843d889ac617cad87127e2369094928642c4fd350651826b82851b49c44d11089a6a98842d1111144c5da7aa0827d472de25ca78a3a765ccb29571522c43884f9421cc3e95d2625c4a295525256c929111470be444bb12735c8a93d07b1151814ec8686321cb99711491a43e9571825ac398d727a09a524a7835d574943051b09f4354304951b264398770d22d4868c11625ac9e9060bb27a0da2ec9f1821dc318a51424384f8fa5acc586921a1cc8f0d717b24e9e91b42d1f1434fd5f)
(br 133
(k 5 13 0x46ca288f89e9825bc9f91b27214233d350faa086713949493915)
(br 147
(k 5 19 0x41d3d2da5244c51b16f4449996128621c6793b14347c2c88da8e5c457caea722368a87d)
(k 8 27 0x1390aaa76419532622266b84fa8621a13b4cd112ec50db547c53d4505ba862da89a8e2a64c4cb08f95f0434ec4b8bb43453caf8bb5b447d491524849892909f33c5c95546c11b27d474d433d3f01fc9f23e23d3d0e6234c689d2725bc4c51b1634444d84f93d32ca985dab64fc32cad89d5144f4d711b4d49084693d44c46c515135550713b15720e50c27251c691528d8cb27e55541028ada2e87d07b47444d3315f31e16cb98751766ec5c87d1524c44fa3e22646c9c96223644c4c93b23e2ec9c839a3a5852508e82f8732864ecaba4a1a450883a521b42794129225226450a264cd5523e43407aa086d0be1ccb993f2be1ec4b9bb0ca494588c89329c96f30454c24d1d12928ea294148418233caf88d1623e87b0ce28441d6f09617c5b89f0d2264554bb13607541c8e87719e51c732724cc46c9fac628e86a6a10623647c5913e2e41a4bb27413ea091d1365e41f49d454b5))))))
(br 138
(br 137
(br 143
(k 8 23 0x2ec2dc990992b45284690e2ae5c8439022a409aabb7227ed384184c982c18ab99625eb7892a721829d85ccc10412b45488909d2e4b485499629a5b81a4471061729b98b21a2742993213a13ac18c148cb50ad17623463c8f14a15c15723c832de438cf2362d84dc608a90e22824e8b60fa2685694a2ae2249f9ae1064e47f23a0a5264a99232ec494438e62823084bc9d22c2b48d04587e4949093b27e4f8a68aca5eb783e92613e5a97e1555045fd4d30e48cb795315555cb58b517f6a4cd8a6b1a18448ccb23a35cb8a0a19655c4596b29a19623a4d89916e2ecb50fe1024785a83e5c533)
(k 8 32 0x24abf83045baae0bb19d3b2fe32c9a91d0b52929c854aea125504bf0b524a49820d2528a35c20cad10a1965c8b72ba4d499a9a27215a2fd5546d3f02463eaae5349a92923a2ec16c9f9a72fe9289b0932653b2ce15a348b71162142829f8852fe22c972d64cc8d8cb23c16e5a85ba46534b5842a4a32c9f1235a42048d8992ba4cc5c8712d65c45b8cb414534aaade089534419390349324f8870b55ac234a69495bc2647114a2d65485a9262de2786597213927c4396b29a4741324f9872d6bfa3615a4088e9393045345f0c12fc674b88408d20ce658d703f236184bb9829da6e1261328d85f1721bc4389b0d24e44190511e2dc5552533c09b27c494b514a2765c8aa9ae0b914aaa89d95260a7e172234cb11b2dc2a2a6ace16ab78cf0d28c85684dd51214144b908f304234c393616a5b8a508c91623c8e9960cb2d4408de11d0ce5a89f10635c4797114a4986097e12548c714bc55c928cf17e4bd27))
(br 133
(k 6 23 0xde929392ba5544f80ce25c811125143497512626c36a221dc428309526b84f8fa28ab589393225e8c8cb1721ae828b5)
(br 143
(k 8 24 0x2a49f20a13d1f4e386090e67cb688b3162765d92507b13e5a86d17f27427c5a9365c82344ca0a5284f859ccb4ec4e98b48c20c1dcb549c2be5a93723262491ae213b0f65297e0992d4518bb4e41525a84ecb53048888110e22c3888907d2fc1e85f94a1968292f0a514cad01483d29a1443288b3042948d014a40ad21441cc91a825542688d2765f95a2762a51909d13e4184590a23299846946414b59ae03e93b48ca6aba5ac49805e56936544b50ca0b526c4990616a4f84fcc114a4e4998bf11e5ac3293a5a4182568d21541f40b63e88f5345c89b27215a3196b16e21c999022d64cd0522228d1d)
(k 8 27 0x24e5c90519e0bf49ca1a760d29b82ed3b2b2aa84295a4e45245aa3a06912e2245a84f17e9b9190ce4fc3b91d1f42d45c84c9554644750511e658464b92ae16a65a5e1412fd111394343045d9712524bc4144d93d474474af8a562c4bcad11d21c57c4d8ee1252e5111ab2e657c60caf9112e55902fd375153918f0c21c44dcad2ce1bc9091113a50cb795f11d3045f97111e4e53b11d14a10e5d8b50ad26c5c92f49c09755c9988728227407749457d430560fc8c94a4cd3b3044293926e2ae9f88317614c16c9297d27a49c16d412325cc299332a423d1111127c11a3e95a24e3783b893a229790535d230b512e2fc4dc889054744c98b2b24e44ec5fa4a4342e51915149c93))))
(br 141
(br 92
(k 8 23 0x1320fe4849495103d1466086d0692a45751f25e418a506d27c99a321641b4bb0ea0a3176ae86d15214120c46a9a2044988b119214214590ea2aa9194221628a88ada10648c9d0509834dc8393b0fa4951d09d93207f2429d9592745283f90213a50816d4124a899550a3196174438438b6266508bb12654850a3a8283a81e93e132a385d09f20c249510a1304475271050ea28e2c68991909a554990cf41c2269b91920a5cc3e87e27c930f6132126a388d0fa4748506918420434885142224a914d05927649c4294f2b28f86b1121071ec9d24620c214a923a08e1d4428390465043486b106204b689d23a508772ecb5)
(br 90
(k 7 34 0x12e6785f16e4bd550fe22cb984b0c257c919190ca50447563326594c10931164f84993a1a4338a90f623a07a468a932c2c4770851828f81ad1316e20c4289f0f6568185130ee1a43c9451552a53114f09713e9d88328a4a497a9623223a49a4e05f98213e428b715212e65a262cac99432321ec3b94b24e42d47)
(br 140
(k 6 18 0x2a41528988516e0b144cc1116419330b72766049891111a2845f8a925e544a093e08b49cbb05d41447c8293b29486869)
(br 82
(k 7 26 0x650f20f41b8531022c450882a661144583887d0ee32c9b97524a414610bf20a91822aa21321685904b94212e4f85097e20a284751051645d07d2aa414a886931a2ec491551345445504b93e2fc8688b1762846d0970974e42d84f8812622ecbf27427c8d0790c2414508814744dc828bf0d25689f89287d15a474bf0611a46587714f12c21c4b8bf48c4945254126622c49a1a0ee4e4279270775044597d2da23c3f88d1372b422d1d284c1)
(br 67
(k 8 27 0x121504ab9672be226929431134ec2b49911315a50cb394d4e4276a0a1a2825d845aaa21618286a961324e50505da4e3f82ed052c6484bb88b2aec3841888a4e28c5b88f19e4a43a8bb29657ca1925216435450bfabe2829c96730e5dca194b13e298568869452c263c25d370d64a4164cf15a4854128624e928828cf4ec2dd5509294512e24d1322c4f856abe52c1d4a4a16a38a0849c9d5143f9214c420a24a414a395a272414a124e5144148884f4dc0ca8294527c414459271d5131132ecaf94b262a780c20752a44b19e49d1311a4c45b1272162346909a58c22c9f1961dc498852962265b8a31f426e5f84f0794144f8850c21ec8887f11133cb3886a4e60d1d0970568b725c67a26494869670f655c2dd052761fc4791f17657d331471762b49a92911e27c929412625549b9050fa4e4908afa162a523)
(k 6 23 0x20a08304b16c679523042c46112e15712c82a4a58c8ea262ae4682b43fa2627c518974841625fa8a12528a4f8b71164746095f16220ccb02d97e988588c152c938589261dc304850c11629190b))))))
(br 147
(br 145
(k 7 17 0x8c90a20e2b4a116e2b2c694713f16a1fc9a96f2829c88313528a9789c883ade2a22d52f1495144398f44c41c99a3a17222c6b89926216e4bd330b71b45489b95a4e42ed412be44d110d4a0e4e488a761ae2d4418a0a720d744ca797e26aaf890a5e4cc41c7d0bf51c5690b55c1e44c85ba8a1cc588a50ad3042ed330ea29e5243a93b474514418a513a2ecac9ae0fe31a8985f2d50d)
(br 131
(k 8 29 0x6f15a2044e8a916a129284b1abe5c44f49322233c9d94d07b1ae1cd450b95b43e83b0bea095b14d4dc5042853722258ca293623e2e52511f4342d45844a46796a5bc3f85f2fe16ab6aca47c5448d16519e928126b696a194cc94517628d3b2228e82849713f474a505a85a92e2c4528bb28a8e8d70994f44ed250b2a7a5144486d11a5345a93750435ca91794442425ca3e2b686a3207d1469b8851321943d8792be55c5485a8a12b425ca528a44cba8d71d41429b9250b54742d8a322626e49455cb525c2b48e8b2abe47c9daba1425d8928de35d39)
(br 133
(k 7 19 0x2fe4e435c1825095a4bc2b53123ea08a2a8e2724d4499110f65a43c88d1355045c94515725e2b4429792b21ec2f9ae1d48b14b4943e821d5f0a128e4a4b884d57f24a9b890a2208fa4a1e4b185b21d5f05b1a44b95a16424c4944bb2607ebf9ae2ca47c8895d27aa58a087b2261f4b8a8a27a44c52a5e5f81f54114526e4d856a962e4b506097e4943b96916e28c35c932225e44b95710a1650d)
(br 134
(k 6 20 0x14b0a50d22848e98f1132d4465432b6296998712f2608bb2c6182444388a12625e49989b27447d7d0de25ca2939)
(k 8 30 0x4945364c8889bafea088d12526e634b68ad23e5a5570ad2dc2b48514d22223442a328984942ae43a225a4dd86f34e5f91929e28c97aa64ecad9430a792e9989c93708ca8a6095b26658c5d87b1462dc56885119494a1877276ae855d452f253cb192f0418a69ae2045d871322222468ad18129a9791f2922a51330a584ab95d2624654114656c9d9432844d49c9632661163787d1415344b8bf11f2b44287b2c255c515370ad1761ecb8963272214999374943a95b2864ecb5066d3929e60c90a6e26460c9ca5228c9a8bb28e584465250bf1572848c8abaf60dc142a68c1232545930ad2942b4bb0f623e5b88ca6628cb0a8219e464b795d2665149c8850de9795b27650d3d0418b5126294a399b17e2849d8aeb06106a889d2da608ad272494a7a3a0298a10831424f4a495128d1d2ea5c46b8b70ea609211762643296d14d504a792513a2b4ab85a97ea589293128e5749c93316a2855f)))))
(br 137
(br 140
(k 5 12 0x24d3f1966045a89eb0e5745e4659475bc918a6a762c69b933)
(br 145
(k 6 13 0x12927a634568838aaaae2745689cada5084f9570b24fccb1391965944389f27e9a86b8bb26a4f53b16f2f22ec9d8d72ae8888388b2ba4e4ad93b32627c5f94727e2d51d)
(br 142
(k 6 17 0x658459332844088317224c3384b90a30412655450a0e2dc998c116b32cb51112fc2fc41cb51f46946596b266a68d70b5a9aa393b)
(k 8 24 0x14f0988a9a7e8fada58c4b8b704f17250892ab62145b507056a9a47cc399532c5354705c96521647cb555c948ad9354cca88a384697ea284e4509654fca391f60c2d212c498cb28e2e46795734a5a8ca26a8883047d4f43625645f94220e4993915a15a9a83993915a92855ca121c3e8c392527a6b8b296d16a24a4c892b2a5645c8b711a1525095d0d74d51f15729e26c5c8cf26a8884d49f95a27ccb0a696a1269289fa1661cbb94f16d4d4284cf10e1f46b8bf22215a5349495527aab867aa2b189ea66a089c85f84b99e2225bc9f0ce6049f9312642653519613e4e50708713e45820d3d13a0e6468bf1bc1745f88d17c139514c38930cea08c126c135444608a7a7227ab58895b41cd812ae4c4ad08b06127cb909d8c125c838671261d43c88328e47c7d10727255441cad2d44d4bc93f2726b8155114cd37))))
(br 95
(k 6 25 0x15aa59372ae928a126a56c8e9ae5bcb194728a4fc8c8ad88328a494b993724655c9daba216bc96b16a08748d4f0a12ae4ec419374c448c7310b23e8285f)
(br 131
(k 8 25 0x48c3b84588e8a113e1846654511a3045496a4d8658de0ca1363ea0a196284990cb4948897310547c8c9572822ec145296498a118232c4291f2d4c69592d226e5b45a85da62828274bb48c33c3a9291611968294d25e50c88a3a2625645491f1452ed2505da469e830827d452d46090510a8c9720cb12623a5093655ca09191763c8214304cb0c228c568b128628445a3a5cc8889489f5144c87124a55c5d92e05093a5c88915a2c4608a90f225caa96d23a1722652305b0ec3e8608a924c284850a10508ba1f55d4644145f11f216928b694d444d7)
(k 8 25 0x2b4ae89f14f534ad88fb0e04186732caaa3e28c3a8bb11a5c8d713a828a0a224e453d4314f2761ae919191375dc9887d27251d3d056a9a50c9ca7e58c414415232aa4c44156d10a3044687912e5dca18ad14f4f49d8b52c6ab85c44e83e95223c5685c91a1312b2574498a335c7916e4cc51c51c4e9725aa0a304a1a4a1234652f0aa9394dca395d51423e13a459ae1e43e8970b94642e5050c1aba9886ba4a28a4c53f147282b58608468a3a9a25c9b0ba15a4e85c8fa4e4ce95d2d50b0a7a6e2dea195d0fa2d4a387927e4c51d))))))))
(br 92
(br 130
(br 141
(br 140
(k 7 19 0x6744c469650a11f49d96922a5a81f46122aa29550e20c20faa396d4842d57108516a16a2344a47d2b247d5d08513cda8aaa2a4888a9212ec51c575290c25c4aa8bb2a410a2d5872e2574b195f24a44c2d54526a28e5149d9411429ba9a0c21741f529142214a5)
(br 131
(k 8 18 0x9d2425942925087d57cc69251520b557463541102152b894d07d0a95c4275814b42be5d90a25a5b82a5412b44b4cf13548579054a8225a508910ad1c49a9210b55852917915262c9f89f9425dcb0a162e2152ac9671024fc489490a95fc53d292c20fe9a8c593f4851f14b1215e49299747429e4898d276204b09411291220e42695a59458c1ecb893e26430cad2d41461347d2ca6344f0a92940f623e338992d4328c213b14a8f9760fa8e8328489061544c9456056d)
(br 143
(k 8 32 0x5b93b12620c3d929244529612822045c47114616ad288aaf607a10e8a93b146af846b3a07a4e82343d4241ec4f07b2ec294610b730e53c8507d08512d0754945288d1f43d03f2ecbc8a78915c42b4b88520ca24c4196d102244610bf17624cb52a4234a108116a1c42d4468710a92745d85531a1528a9555041483708a22c4c85695514622c4ca42184690650a920c45893077244b085b9426181324692914a13b121061065b8aa95a16e4694922a6245a9870d22ed1314115f5fcab8aca9251c2a53b142555350a515f264aa8429060fac78438ce1064f8711961225b85553b266204a08bb14244c9a9592e22aa428a91962aa5b91a122968296b893e4e8fe12d13a5488b125214564911322b22a4612da2965a85b8ad30d0b)
(k 8 26 0x5249298b05a8ad10a0fa4e859212584469214954705b15e4ec5b89291a4545d92109c50884a6a13551d4518d23a55c690911fc2e250490851ada4d494a4a644488b694f5840de5796e28e4cc89b5e176348928b22c25c4a10b72daa491d4fc2c29f95559c584468b0848c7d0612d4c891515f5053530ebc85a90222a2c8b6ace08551c4f942296b88b68a12445e51d0912422145294d23a28c234ad2caaa84281e93a1226049096109d27caa96d5142348ea2a0c24185094a10a07a9695a1961396e15a16eaa96713a0508ad4b5810aaab2908928831425945a9995c41a53b1862c655535226bc85a8c22da488b69353122b5a112115a5544e86950416a214498a32849084689d179214a6b3aa2855541454a94dc08113a9b985282968b08c226eab96d2ce5dc488a098633c51d492fe554ba9692c64a44b5211712da9f8c6a2a4250b))))
(br 82
(k 5 15 0x48c9291555ca58bf16a2144c81524949f23a51d1f32c264bb26e2b46b907)
(br 132
(k 6 26 0x1849d09f14744c9a92922a4849292d0fa5844196330e16c455230672463788f846a4635e3785b42cb723a1945d8988bb1d41bca309d2d40e62ec992ba6b8cb)
(br 153
(k 5 19 0x11f4dcb726a5149d923196474908bc9232d4474a32e223a5094f262494a3919)
(br 145
(k 5 20 0x9bae252c5b54f15e51c9d9352329085497e2644d4bb2ce10a16e8aaaa13e6b95f23e22a9f925)
(br 90
(k 7 26 0x52d1f17316352c5d8618a6a6296a0e27e4c856a8e28e9a8a13365fd210929152ca2bc34a42ac883a3a0f64d4cd91d2525e5452920b2a0e2348e8af2fe908a128e9b847d21214216908a926a216a387532c4845d9610b21acb394923a56c9b98d1424c4a79892de5ecb19472ae51496a7657c1222845791519651c9da4247c5d88d31a4a48e93f46447d13)
(k 8 25 0x13544c0d7484899675344d46b96d2525249e94f55c24aa98853124645b90b4fc4757b12161d1f2be2622628f9192ba474a7a8e242ad85348e8cb0d2464908a32da8a8d726227e9294f2b69b85acaca42242659890cb4644855d2ce53ca39612be55d3b17127e5843784f9ae2caad94f0ad5b453d372ee1534fd3123a2ed0709296b4fca09570ee4d4a38af10b35c41ccb29e4ed631590911731429a89d30e594a092927e24a5b9370b757461857a9e32c5744fca68551ae8f9150c2b68c693f4645b51d4842da2b5214ec5357552c44c65827c48a0e55cbc8bb23a5546b94f2da4ed2114151c9ea8a2c624a234a989110a1bc5f8cb28a57cb393f26e85848ada057a8e6346b95f14e30c3799d3224dd0b0bf58cb393f1215b42a53123a53c484912b432d492764f52d)))))))
(br 90
(br 138
(br 142
(k 7 22 0x4889b91a0534dd272c233d9125a4bc15a9789f2f62949f93326e49ca187b3228f88d9271fc0d2569364d41872b55144c60c9f89f15e4dc8992f2769189b92f2262a2658c20af11a49c61a6e26e9d9592a20a8ad6a598b33a0dc9a8a52c207d1f14326e968a6a662b2979092fa25e17ea1a464a44dd13026d4315cbb83f2c218c9b86f14346c9987f2264bc948cf554c103195548c32d6125233cb594b29a4fd21)
(br 170
(br 162
(k 6 13 0x2449292f12f09b48cc133a132b092908d33cc684ca16196304349ad2c21d42d92117d42c5290a045932609ad2160f4a099d46c5046d)
(k 8 28 0x494b6a762da9795718653453454a3662433c0d28da7648c4592f27ea188da122be2b47151f30223e4bc2d99935663cb28af3025f49696d312ac9091364a59105791a26e29aac95710946c948632442648305355947c2d9372b4c48a509b14a424a693750c50c4ec912121a4618a510a24c7d3045748f83ea828c8ac88d12548cc494333e31a8c8ac98d46c4bc91b1629a61897aee674ae93758415a5b4992d61f4429573125843d8cb18227650d233162364bca0957292bb89b98660c948cf27e25e8c92d05e5f55114d19e9084bc8c9222b4a8a162362b4948750fe2a430214126e9791b5448d08a1d4510751f415248a9a28210856ac212615a4dc91aa22648106788d2b26252f12f534bea16102928a887d4642a44dc4ed5d2d6a889fb064643a82b52f42c2b44d0995f441141232908348a899627697a3e026c9191a9f93b5448c92908a2943a94d30513))
(k 8 28 0xa0a4a24a63496a7e53446ccb1272b260861127244b3892b3627e679332424bc46c4eca093231a5f9590fa14b504b693f2e62fe505872862fc5d89916d30c5fc4da7618d0b60cc3286952c3983f19e1ac4e9352824ecc106705b4bc8d8851224195a11b25e3055f19e2644f96d1594947b0c68ae2fea09962364bc3f8bcaa26745052532232c6089f2da50d2d0a0a368492347c49d5b0b098d0ee4ed4113653424e55d41524548919274942f6bf99631a4888544c06d09aa685b2425d8a1a4644c658c10fa8c8898634a49af44c46d5f2a206911b1795fd9d0f63183488e2344da4e24e9285451f24eb695b02731a59c1f92918618c6784713a2363d9822769082d8691864cc6585325e29d432b446d452469b8040a4ec08692d655cad12746c3095111b4fc90829922264b38c35e46590928a62c62d1323250d0b)))
(br 150
(br 132
(k 7 24 0x8e8a1ada608672d657c4f8bc952604122268af8ee16c5097620eab852a6220ec684fa4a29a4853b07355447d3311f42c0912a460a3e17eb793b15e22c8e86f11d41ccb0b793f2ae8394f14349cc181bd2919c41d411964d4a982ed2957c49d3b1071245c54912733c5054d0a6a4e4fc9d86713a9895513f19649d25266b185cd1f17e58cad8830ce4ec99827a8648d47)
(br 142
(k 6 21 0xa587f127284b585696b296b689d16d29420c2397613f5e54d1794ec25237a3611a4f894893a7e2844f9362925e56f11b2969889489f33c5951941c41ccb14d2968f955)
(br 93
(k 7 27 0x24628648c418bf0de1d4a0a4e284b389d10729450cc32b220e9d98d08e1ac99814b41d27186cd98d04e4bcaca3e19c4f85486d106204a084094e14e4683d94a10248ca111f19c4cc8f8672769783495a0bc4ea3609091f2e23d92717e20c3b95b14252c9da9a23e3382513a1bc9295928254c999234c452c4949d95b13aaf82f23e27c3391926648d3f11b5542148f9332624ed47)
(br 170
(k 6 28 0x11b216a383aa5e296b993514b5ac52d6d11f1cca995b15959cbd831a662b2af8a5a6e50cab81968da16a2890a522cab789291958c58d3b12f48c1d53f11b304ae94f)
(br 143
(k 7 22 0x16f42c2be252a593724a54d7114750c348bf15e1fd272d6216978830af0af2444185fa8e17cae8a3a3217e548a546c42c4199615f29a61c6199b1ec245070fe20c5792f1965cca996b2464cd810ce1755c48d9251712745f8489262845c4af1071fc5c4cb14a98883854a364f94f)
(br 133
(k 7 19 0x428ad2a62bccd95724a52c608bc9315642625687b3168d85c4a58a12de908af27e59cb69492864c54707527e66c9298d2be2a4a39860a91ec2a25b4dd8695e45488393a4bc4bc9b2b41a48516d2a6928609072842b446cbf14a4fc5089151c41c9f98693833d2518228e8d93707f30c4b01ed632a4578379471cc278a12de4f8498bf28e4dcaf8a50ea26ccb)
(k 8 29 0x7b31a2344982f0ea20c5287d10206d2b4498348f62443e84890a0c1594a0ae22942e2608ea106408b6aae5341b557cb29835e58b58c1755c4ad2ba29440a9212607f3049108530ca116d075252a18a129a4d52107f28a14d49d714c449c9f84293b09a48a320cf29a30d63262338b18751754a4a593126a2849f094af291a0e01ed2705b2b4a698d5e49196b262295070d650d2512925e6593328e0834bc5f8c30a722c30ca10429422b4cf0948fe5354f08ca9629d8d07b28e29c630b3a4e5789d14a0752323483389a49435856a960dc5281915e2849794727d1b)))))))
(br 142
(k 8 29 0x5da362743b9372343d8c114a0fc288cf24a4a4509650b6a36524b387b0a7a369196f24a33c5f8fe12646c1fc6194f07f2949094d2a26097924a1ec464a711923427e4987f0b630c538771762849d0a72b45f85250748d270a49374fcbf93b24a53c9b28e28a4652f0574b09192e28394f28e5354b0f62fc9ba3e2bc4fc529962368988d8cf23e5349794923248c630a726a4844d96f2da48c3d94329647d5514d236998a4860a3e2845789319613d09)
(br 72
(k 1 0 0x0)
(br 140
(k 6 15 0x141143494b2955266104284b091f2e2ae88d9021329884086723e2ec369652623d89299624e6089a91a2ca53429ab288d1f4408a1182184d09b517690951)
(br 174
(k 7 25 0x9093524e242428772a25244dc9884125e5258d1355fcb4856b1615a8f967127504508ce88f965504ad9852f255cc394944c2c65c49f514a188d94128666cb187b10a5c4bb090a6ea38539412761fcc197e24e9489a92f19613cad8c12a651ca4941136514abaaa090ae666d354cc1429a95118232c5794926e4fc8f93328e55523)
(br 154
(k 8 23 0x304309410511820acc6861544ba854a1629a2146097520e185932da27427c4fcad0cb42c30665ade23ea195711346c9786120e0a64a4aba9a4ec5348593a16f5556d48429a8da8a11328a4c92929a5d88f88595e51cb095729e2842828d90619e978bb0ad41c9da4e0bb276304a795b0ea9393157c51c4c96d13a55ca195f0f6106938bb21641d09047d7308546ca3a2649ca1a66056a0e2bd271314844988528e2aeaa88595128e4853725218251c5da7e25e4c54327628e554a10bb2fe338cb266a5844d212da53c4e85da120468392726647d23)
(k 8 28 0x12141c93a96674a18989062168f893b1a24e2b4619292865649dad244c26413a4c4af12730e8f8549965683e8c20930ba62c2987d23e4bc8da4e27c44d2119656c8311b19c41d2950418615a2350b13b5d447c6b25ea094315f4c43387510ab8827d2115a6048594d2766343592923e50d3703e93e09927d1b514264b882965791f2b5271522164d8931062964f885b1a19c2fc7b1962168d83a88da96a28a0a864fc9b84199e4ec94a8e11f16c42893a421ec41c770d65645f9432ec0ea5b42e94323652c6596511355c9f93729e90945176144948c15542152307d2361b45288d13e2645d83ea4e27483a120cb4249187718d46d33))))))))
(br 86
(br 153
(k 6 22 0x13524e24627a26a96a3e4ecbb891aae2bea0845af633c2aa9194d4fc4d54916e2be3784bd234749089924e23e9ba2a50c98913)
(br 95
(br 76
(k 7 17 0x4549b95544c234938a72c24956d12757c66d432620cb44c9d8d724652d350d208f89d454a897126a9d88aa4e35c9891344461cc69431962ec61d1109d922aa9472c653cb88692624851b12514e5b448822d1527a9389f2925ac2987b28647cb19310d232d0b)
(k 8 29 0xa921d2512527c9488142c0c115e9287b604268672764a45d88346c2a48909d18255c5d9292be504ca8734d4304588512de1ec408751764a4469550e64584852511b22d6b0b89554b5232d226aa88495272aaae89085b11b4b54f08d09d49d1d060a4e368aa84595142ca716b14e9f84494108d1f4938a70de1b45889f2466249b90b2a28989391329419c1ae8f87e46c3791304586f0be1643888712f05221c3797f3048d21646c3686b2bc298a50b60b611a5788b29c09b94d22c388812c24848d2225555d13e42c47d132762a42348910e2944d11f10b4944480d4635045392d2741b4234578a489d4b43296924213a88aba44d1d08992f04912522c2184d25e44c1bc733045495b2348586d07d10e1544593e1161b8548a6294cb454276144948af2821f49faaa44c1c409b90e4849792d24e6c48b2462693b0fa1bc5791a28294865a1615e1ecab92f0a619c418870e64086595210618a2a11491))
(br 145
(k 8 23 0x11a15206f4548d2b29b883861a5ab89291154d45753d053b2a978454aba6e06f475071864a49fa421529888d8a1a2a5d822cac8bb2be4ec8d18666caba3e11d234978c32228986753b2641d41cc6713e21cd70aa9130d755d1f13e0fc29caf14a2aa9a8cb2e25bc4dd1b25e5b49894f20ea089f829d5f4550b04ed4322a22c5491a0de2f84285f14a21c859572263e83eabe29e2c8c0a622e2a085395e11d2bcd708530c4c83f49c5549d84dc2bcc145435d1327a1ae2f889a7e27c2aa45a3e22417ca91322c48d26253cb8846a0e2748ea4a13d42d47)
(k 8 24 0x2c86b4945655d1762a49885451b55442ca1a6a08595e8d95127a59c98ad614341d3b0c120e6b842855418921276bc96f3064c49ea2251c6b898a7e4d492a9e1825ac2f95524232c5789f2628f845845a0ea089a84fcaf3047d03050b22c5394a14e25e8d87d2da26aa48a517647c98a3a0af22c550339573044295127e49cae8a189289f42cd71762368e8a18d2196ad835842cd711c5d83123a29a474cb0af33c4fa5e0c61acbd89f2de1ec2f8b733e26cc591b27e2da5051f19e10a929815ac4943ea762a2538188a72a5150a891d27a35c39a2a4dc47d2711542ca086f14e22a57888a4221429d3b14353c6788a8fa41c91))))
(br 82
(k 8 30 0x11d0ea1ecbf0d224c518cb10a4bca59370389764742342345b89b2524f497a465cc9b9572f2494b595f18626432982185151150c111d4548484c8692ec6597e1152fd3746c2354108e8fe47d0705924a9988e826e46982318a316e5049895f0a1a3a43842a4a23a1f843a5224a3a883ac617e389474b425aa3a1608d4541c52d0bb214988611828c85f8858bfa2a4642994f26622ccb09da2a979130d24745190727c24e6087f17e5a49794b2aa48c8d91910721446c8b16e3068986526620e5396d2844b45092322a1d4948871522fc1fc2f84bc189274541f52d23a03e83716c2a8590ca1ac3083f4549795322642d1f0ba48c3d97e5ac5ec8b1864cc5094f20e6088593228cd7)
(br 133
(k 4 13 0x5049694b0d2214ab87b24621cc12d644cd7)
(br 163
(k 4 6 0x16548c26a5094325a48d1b)
(br 142
(k 8 25 0x3e84d5494b4a88a7a4609b94248cbaada5851107d454328a72f24cc18441d2117945460961121050af2969336141bc11648d07574c191514e09e6193349ca8824d071f4850c4a469e82355d11b53cbf1354c40c630c9896d1124d44f89b0a61854f0fa4549996e25e21c4f84684c4512425396b0a64cc618d74b43587d13124c608b72ca3d891a4a0cf22c3e88310e27ca793725e0fc5897d26230c328b724a284304618b729e5ac9a9254451f04ec5381957928a4d45d96f3121f52d12d304a107527663d230a127a908969ae8393309da0e9791f24a2fd6906f09a89a1dc5889f15e9187d30a2844454516e23e148aea9a28ab0827d0730c47c3f05b1ac4fd1b24a10e18cbf27a84821483a6a5ec8a8c112148c97890a7e23699897aa22ec92a2620e2eca3)
(k 6 23 0x2293f2341f8310d62bc4193b2ca282898690de21c305231862463d889088a4e24a8d9a909e222264418c347c9d891a264fcbb11f2264f84bd115fc518b7))))))))
(br 86
(br 138
(br 107
(k 8 29 0x8595f29209aab93f4948e90d0d64ec4942691f49c47c2b0bf0eaa1805d1f21c8d08597e4d48e92727e4a45489b4dc27e1345bc8f9430ba11c8693f22ca08968d64ec43845aaa46aba0dc2989d0bf246478a315f2ae0fcbf8a327e49c9707516d05f17e23cab91a8591d02d885246a189b13a28d1f0d20dc298f611611e48c9712228c8f8af2940ab91a458a5a3e0a41b89d0514dc3e846b020fca6a5a62ca08532522048e977276b582bd2312e28c4948b1020dc299434cc30e23caf03f11e5bc870af22c4b8850d22aa1b96b266898c3)
(br 95
(k 7 20 0x7532c0c5112764748727e10e418898b613a5484392e11d1f4939111222a88f1272b22a43890b0a64947b06716a2685045aa4e0fa9f8be1961160fcafa3e5e49284690e2a47308f13721c6f04b9131f4a509391d04344c4391a03891621c8d0b614d1f06f42c21c6b11e0398fa22c8d0b221c968ea24e23ca50c19411cc4786b2a4af)
(br 87
(k 7 25 0x1f53b23615c2694908e22c6793f0b21acac826c9a9232d49995f2824b4528870aa28c3587147c5493d0630e21ac4087310e294a995b07e4f49793307526e9191d1469384348d27a5fd0b0a624e6188f09b19e07525e22c8693b2345848f24e4a443975272918531868981363e88b08149c5188f25a1cc3784b234548c3272928434899232ce47caf90b2ae19c0ec87234238710b214c358a318623c5b)
(k 8 29 0x16a2945342d51f21a09a3795327a50c8e9292b6938658488a52f2504928a94b44b8a08de9f823e3e86f2342a8a927a1ccab93f4ec2768da661160fcab94112e27650d3f1524952301514752d47caf90d2764697707e1bc1bc975bc09d96a1c45724e1d74752d0c3a3a2469d83d89a16ab983369c1ba3e11a4081ac8d5bc48d370c64a4bb82e28fa4eaf849d370fc47ca512e4d816c2b2459a727659c4fc6585e23eb793548c8d15214c5289707e49d13123048c5134e50c4583d93a2049b0e621c2a8a947c8d86f14a6186187d2fe32c9693d24a50cab8a531a4e489a160591252669394109a0fa8992e14c2d49687b0de52caf95716c8891f10626ccf09192e23447ccf23c0b526c4742f08e5e4a093324a2a49a90d0ea05e3e94321628c445272be16a9d91a4a41f83e8b51ec28ccf06e1bc48c8f0632952f))))
(br 141
(k 8 28 0x25c4e8a311a214c580e4bf474bc8469424cc2a28996a2a24886f2be52c968549861470b695e9284392e58d2d25e4fcbf939125504495350d2244b388f84b9225a8a0a5244c21c9a98653c8ea4e50c29457d2d0b524a4752722620c8f830d2726a4743591314a5082952723e0e25549293530c89916142474a30a123a4784799e83850c9394f127475072aa1ec438a7a6e4d4a393f17e4bc57a460c34dc23a9ba9e5048f91326688894857892aaa9a87b1295046185fabe48ca594358450c96837a0e51c4b51f1964943c85f0a3a9e4b8a891a2c4aa89284ba761f4658c32941a4a32fe11a478aa94326a8e852a5e11a49c3484e96a5f828d0717e2d48593525ea085088b0be554348a316a1bc5441bc7d2346192511e57847d5144c2d42bd2d33d0d)
(br 147
(br 134
(k 7 20 0x7b30c106918871bc5186b9164bc9989788d0832743596a25a50d1119e11a30caf0832fc0c32844b89e22c5f94a042aba33c5f8870a61ed2d1464cc578be0a542d1f2fe0a542c2150723a4cc8894349410e18c7d1062345183922222c3784596224a5f8978bf0fc47caf1290722fc8f8d219348cc31574cc494318792d54b08b1862d513)
(br 176
(k 4 8 0x9a44cc593b1062d49191d)
(br 137
(k 3 4 0x24a4dc8893d)
(k 8 36 0x12510726cb52762849e88f8d72a64d4b289d27a4e4619793065049b87d2520fc1864a5072844fc9793714b47c2345f19e2049b01d44d23e5043e91a9286b8f616904d22c4d54f28227e5a85909b8d23ea0e33c5092e14c14a4dca98b512258cad94f22d5712f51d2d030d2914a1ed2d21c09a458a116a25cbf13d296116378c350c1bc17c8fa164cca304dcd72ae28c97a1650c22d1f12d26ca89392fe5245089144416a57ca783f0f69691128e4fc5f93710e918508a0a1690820e4591a2da4f4348a12fe4b87d27611a5a8c314b49467883a3e1ec5193317e21d1d08e84727e1cc548690aa4bc588cf0be52ca08652da0aa5a8619361164684d4a11f5070a61ec4b4a324a25c438bf20c2165184d2524cca78c30de5949e83f05287d12930c4d94129e969932fe28c379422162343997e0a54f5230a30ac9091d0a65785a85485f92e28c1d48d27e2c4b484ba429289126653c9e8832864754d))))
(k 7 22 0xb68929510751624f4a391d4d4ab85aa6e8998911d48c2c9791521c4a192f0b542c17e8fa9611f0d75643792f19e4fc488af42c468b523a53c99937276968ac9550c347418c9b13544c4b4d71462a218c8991a4944d48983f1364946b94125c2348119e83813d37135554b295723e4cca592f2861ed61))))
(br 90
(br 134
(br 132
(k 7 25 0x9b08f9361fc3795725a48c48d5f12d29a9392924447c671471f41cc1ac46c7d29a4888da7209926c9a8ca0821eada0ce9295b048a4ebf8939392aa1cc4b048a365556319e24a4a433a0e1361368f9960d24a43e893a2a24e5886d14d1224e88a89d4d416227527282554348731364690610720c2dd1308fafe2689c99e18c4b52726a2828d8a3a465084e94719647d1d)
(br 141
(k 8 22 0xa51060992fc25c5f05a42c14442a9a29aa78168fa1bc134632262261f44e849c4d454379064749116328e5f48e93527248ca086f25a18cc308c8bf2865cc8f8af0ee17e2a9221f44eccb13a1222649c94a49449d130912dc47c3f9861271ad0b1640a4a4eae9392665ac9195529e504899222723483ead209d1f51d02f0be6187a11d2264e8c30c21bc678cb1062724c84894a22620c3928424e25c9114222c20c2f89d0990bca284b07e1643787f14a618488fa32c65)
(k 8 27 0xa18bf15547c1328a88c96229457841936bc841a7624e1e83288a12f49c419131640bd0704547408a51c61a524d4af93b2b644ca104c8508c656caf848aae5fc1f8cf49c5253b12744c928a5a0e5049d0bc8a598633c5792551ca49352f65ccb595b27653ca09452aa12297a9a05e25e44c5792233893850a469985b09da96584a196f29e4946783f2664d4a687b15e55ca38bf58c24e26c32a93a5e19cb19731340b829226464a19352824950b089aaa65847d552e24a4a195f216524a5826c65a3e25caba765a4678a105349495142d2712e5f96328e53c8e9074e428a25e18647d5f07e4ec378af28a2681294a20e3b85f0a11f41228fa8e31e13a48a462e251c9c8b114a208508ca139244bf09d2a24545906316d4a4c08a55e427641a4a938cf0ce5552d)))
(br 140
(k 7 25 0x8d51c9194326659c9495f26e28448430d4719e8d826c328b1292285554bc8391f00fa4d943454948b108a544838651424cd55097a369686d4ec2348a94a11f28414230d1b19e264a092120c89a4e11b0a127617c3d9531261dc5f8cb15e514a68704a146c914b44686d0ce0fc46d552262656314b2c24eca192f2c63464a4969451629b8675951675744dccf35e136b68b141c9985f11f2fc92a3a28e11f12e8d91524641c8e90629535)
(br 138
(k 5 13 0xbf0fe14a4d84b8a52260d46184b16e26c338cf1f485927)
(k 8 28 0xa1820d0711d5244251f1325b93b08e8278fe08ca19370ca5049caaa0e4b194716e47cb6a6a23ea68908a18cb4241c9472da4d54515e25231850d1d27e57cab9415849992f11b03aaaa2fc259451555849c941065424918b711b4753526616448a261294841224e5092c618ca38a523a0e49b85b93a4bd2d26a2649b1231234e49797f2be52cb893708e84e9225d44c9575242a9910551d4bc865226595071411b426e8e8fa25a0de9c9592421f4b88969712766443aa3aae85c4379412b25fd496144754d01aa3a0ec2a9412b2a2896a8e938b18ae847d2d1d4bc9652c623e948292260f4a0a4e14d19e58d2d4250b08313a162474619550962bc3f8a51092fc7d11a10a1b43e9361271f44d82091a2fc1e84b15e2944d03182d8aa44c8306589d2da474831021ec4288b1323f8a515e2aa5f85791a3a84747d50c2fc3e97128630c8489b42c44c1950919d25))))
(br 82
(br 58
(k 8 33 0x49407d2fc9791f11e2744385f8fe8a935116328912c651c4551d2520bf4556121607d42d6900c6aaa4a3ea3624a9c825d2552418650a0e24699832c9713524e8ea1222a2fc7100d63ea2a6b8c303e9270b25d4b49352a64a4a48a135c9727623c518cb23641ca291d0c358c4884ba8e12e22a8d93d0b258ca291d26aaa805f32d251f461865a6e03e97e929555b412e8a87d20e4744988728ea1892a924d42c8360712fc978871962448d9470725243193908f30c5095506b8fa32ca926a1b88f9471aeb589ea9e24a99850c9720e475091151ae32c8b4b428479)
(br 107
(k 8 32 0x11f0e256c29624cbf0c69289b08750c1c425c55c7705710e11e18c5f99708150c2b88723e9d89b235252b60c788755c8d15e2fd1308d27e97886a920dc4fc5348c47c1f44ec4d2fc31831a7e226ab8afa5a17e1b824a46a46208592929e96b1860bf12e26c319134949481263f92e2fc298af12947ca09130868c2a4aba21aa781f9869383e9161572345f94b08b11a9384790e116c191f42c1c4928c314f18c1c5232263c89281f8af17eaf85330647c11aa186327e44c3292d25e21a9d90b45442c439162469488a98625a3ca3209748c8394b12927a5e489a3226ca0932018d2527a5244e8874548f8ab92e4e4298c30f2919132c699885849892a5a4ec578b695d0d68f896ad623eaa8938a615ebf8a34544553917f44c1ec1f5572ca48c5bd2f1465ac9c893a5a4a53d0af2524589f986264a7896a66136a48794dc46453d0d1864b4c39390b25ac9991324a16c43a3a1165b4a1)
(k 8 35 0x2fc1494249113d1a517f2824a4938e2554b184513328e5cd5b12752c58cc6ada42c18c8b226488990c25081340c6269424884b0be44c2451f11342c650612469789690911c1342a90b2825f84cc911e446c4884baa2658424a126c2fc938bca7622c99a320bf5549ca2a1272848d4349b84b48f22a4f44b53f1265fd250bf24a1e9350fa23e23e849392660766344e8c3a4a29e9e96d25e544212a492546c5253f15d4649c88fa6620e2fc9e91912e65a461270872848ca46164c391f03185927e3e97e2466196b2724cd4b09b4a4284998a30f646cc1a6e13f23e8398729e23c5f9331554252d05b9428984b93b4551d)))
(br 58
(k 5 16 0x10905f8fa5acd724e44c3788d0ee23c489612920a1a46246838a7a6e0fa8993317e50a3a24a388b1)
(br 78
(k 8 31 0x8a5091f49c8486f31a5fcb189929a0d49127214220c8d12e1541149c97e10a9a8671ae14512723650d4f15b5bc9c92f17e4fc8f93d48c9984d5074b51d1350771452fc6191d26a25a3ea1a154b1049c6ba8a4ec4291d28e8697544c49c514a128c35e4f448d832848fa6e13f24650899a262d2588a3236908434bf2460fa319110fe1ae8585516d44c4389b11d2dc909374940a39068d8cf2849c83508a4bc284cb97b216544c28cf44c338bf24a35d410a34542725f446893494a9)
(k 8 30 0x12322a1c4a78ab8574aa8692a24d4938c68a94d0f61447d35c4b5330bf58c1ec9710e08aa4621c6791e2644951f27649c4b9432c61550904b50923e1f41bc7b35c6510b07748cb591129a21c398650d625c3d8328328fa5f9222266589381c46306351d2326a47c9d8792aa28e898cf196444a696326c4ec9394d22250c9690b2824d44b86528e515190848ee23c258cb11652c8ca0e0918fa5782f8af1261bc9d8970f61acbf46c22642493871244b704897e24c8c8899090b65b88713616224d2d14b5042147120c0aa4f4832aa4cc5f92d1095142294208d8c1a8a22cb69330f62445f9a522625da148c5895516e2ba8c89192723625c9989b16e9293d4741ae8c8999074b43c91b24e474a3))))))))))
(k 1 0 0x0)))))))),
(br 118
(br 135
(br 107
(br 136
(br 138
(k 7 26 0xa68310e6959291831bc5a8af1665c8bd0a33449084fcb51a220c4b969252b08bba4a2c4a091d07317a0a924c2ee4ac8f2ae15c7311d14c23da71575ac3185e929244ad0a92dc418b512e2bc2b4b315729a494b14dc1462b458a564a5811252ac2b6b98c332616956d8324aa28a4830d2b4fca89392424744ad291662aac1925282515590bb97564cbf95f31651428ab5b065ec41a2e34660d27)
(br 89
(k 7 21 0x5885a82d53d0fa524851552925e9291041623d85e1628c84c8a10fa2325e939242424499492fe55c948951c42d45312d49412a4883a91a1bc3f8711054242d84c96a5c82e4a116a25ca30a311a2144c8409625483d95306f1428d8971774dc1423788d12225d730379422645889514624c4b9770622455708113225cb515357c8b80fca14fc9d95a0b917aa78548912b49e88e91a36e9b89685e1424a837a0a2125a82b12e28d5b)
(br 75
(k 7 28 0xc98544a9ab61561622fabe9589ca32242b492523a2be968adb7e5cc4ad1b28c1392702769c9d809d1b20c0c6af8560d12b655d8f4dc3aec78d1232484929492ae474a29271165fc9d94f26e6fcb482e1a22b4908911531a222a522b6534568bd26e20c7b0a329a46c8f15315328d3f08d8264854e42c54525a2bcd11220a128cb508f49423cad0a33145e83d926bb82ac408b116a3444791b55c6f)
(br 159
(br 33
(k 6 24 0xbe0ae4dc4993d1465348282f0e62e47b54c24cad0d61065a85305f2ac17d3b05ba364ec948ab1722044a87d126c188b09330c15d2b04a52b2a6518830a22044595757c284af)
(br 65
(k 7 16 0x4e42d49ca6e5ac949210588f646c8e9250952d45cc5f54c5cd5f0b711e2644aa765242325a93725216492ac20da628628a99771464853d16a424a488ca4a1c4530a92a62a69c9790b64ec4ed2114109e2f43da5a68860cd12525ecb58411774b44e51d141484af93b29246451)
(br 81
(k 6 18 0x494a89291776346bd3d21256c8eaa62521529292160c54c94ad611e1321ec278172fa584a786d17723cdf8b12e44688495637e948b74ac5acbb92112153ccd9b32a60d29488d15618c2348f0b54f51b)
(k 8 25 0x2ee28ab08bd1a20fc9c94d25255423d3d2925ac9d9191862bceb80ae8d9295ccb59d706d4ec4c8c30d62363f88d96a2bcabb2615b20a1e47316a4641d86b25214c9d96e232af8ab0175b75acb293716a46cab85f04b4a15e4568a92ea484b291b0b920a5953912d4dc2653d0992d57705712930dd70555733a66ccbaaee2345456b2822882995657d2b14d27a464a795518626e4988daca15e17d5b0795ac17d5f2f612b1ccb512b2ac1b53b60c23c9496b2aa64cbf95708f2ae56cbf8e62121e4b713725ac5846a3616e17c5886657c62d2508e8e64ed190732ac55cb50ab37e53c6b0910da11a688469321225490917717c2e4b516110a37e498ad2125589eabe2985892510a2342f9771520ec3590916a61aa60a12b62f98b0d62345a91b0f60f62444987127a3144a88111ab989915e1fc63))))
(k 8 27 0x3440dea29222348b99309305c926a29422429685c8ad0621dc2485527a5246888b1d41372848e92727a0fc8b88d1cc950da142428a2a1212d28422e3c95a424a788d10a4c8c194f26e10c9384611a284c995e15e2b48b9210862dc331452922049e8990b9344469461262e4408952c42e63985715e424588c61721869083c8af18a2c4a90790f60da428ad1724985592a15506d2e4928551ec5582c86f2c21d4711453142e4388c314c2a48506d2dd2d0c32d460c8b073036a565c8589562041e48f28c2842a6369725b4569212ca3145a9450a94f4558a29621463193b0b94dc1ec8b46c0de2c47f1562f44787515e22cac8631421ec2b45a8f24149283c92631442858a425942c4a92642524b54f2722f44296127a84a9a0b928a28a548da2c44290924209b8f639a36152628a98852b4214b50c315214cb709357d0b0299591562dc1c87b1b4388a31161425a89506d142146558790be23cb113242483)))))
(br 141
(br 89
(k 8 25 0x3793225c2849d0b12046693912a142488505212a49695515526a2948b98f30a2542993d2762b4549254a43348311d2342425496a2b28684c85086914a2345191304e29aa896210a5483f86f0a9142a68a32d41521948561424485a5a0f62c45289104e4a43a99a34e0f6378b52765c85086687e5783fa7e8c8378b519a2442290b04e2bc9a8a52820fa5884f0ea2b4a283d8fe5e8a98732ee52c2784c8de1fc4e8a109d0fcc285090d28c26aa9a2622eb093f0bd0862844892953c214530851c42149e9732a4132378a111a3d8b2aaa14d584aa99a2322f4af08d14f0621348e90d2724f47b2e509)
(br 82
(k 7 28 0x16219485aca274a292d2824fc1694ed1927e898a30620a111ccd23a4a44645199b23a484859172ee584a092553c4a85498a02ad59284b489922e14c318794849494f2b425a2a45189127e8c8c2aca254628ad28a5048e89d54c0a112242c832821249b88d12e204318969322a63ba324ac1dc530a912220485aaa5142653d146142328b122e474b50a0a5a284b908ca7e28ca292523a4b4d389d216232c294d17245d330588774850d)
(br 153
(k 6 24 0x28c5b9421dc578ad464d385f0de4348e89d17217aa690b0a94e44fcb10974b4b284b8bf8de8494111d25268917)
(br 75
(k 7 25 0xdf8519a24245094f27e0849461326886b15a3d846836242ab86912521a5e828ca11d4578a68990be4244b092a9ac993b12d2ad770848d111a11c668b513a2f4df92d14221a4785d0e256410c7b106bb89944c256848134a3226688af0cc4ecc79134642d29b85184e318ba98f0c5535290b1153424a593729e4345dcd12722a68c99b1136146f)
(br 33
(k 6 18 0x252484688898bf87e2aebb8a31ec2f93b0369421ec4a83da120ee4e88113f15c1dd2b0de18c3585306d1cc28459c23a3255c2c8b50a11e51318322d4d0a11171dc458910d24ecb9)
(k 8 32 0x22822e509612aa53d292ee2a2ab92d1064e47b0ae42c42884a824f45696516a2f444cb10b92a46282e5094349d93724a0a8866ab23d9422ac2f4a910229e5890d15a4e42c4b513922c4b4a306d0271f5652822e6b6850a128c853d2916e14284850a6a4f45e93706d4945cc424a797a1629d8b50be142c185b82f942898479468c8494a7aa644cbb81eca1272464548954245696516216e3195e55d3f0a123a5549587126e26a8c9770bd2144a5250bd26ac093b07317a9c9a223210628cb494244c2153b16955c44caf08f424284a90a93145c44746d17322c4d5bf07b17cac9932524e4a08928ab13215d6506887b2145309113220c2f8c623a1f836a7611d284ac85f2761742c4850ca4248c9d317766c3c82f96a2ae1fa269f842844c8ca6a15ca594253c44ca7a7664ca08a32523485a8c54b521))))))
(br 146
(k 8 25 0x2ac3d9390e21a4b49152fa2045989583ea1644c1f4ac94219444caf0d25884e8a129426a4eb3a1525f485aca0612daa2b322fa4c8a499a0a49665096927a4e4548652ea60426a5995e22c9f85fca12ae89ac20a51e42f897132628bb90b226968a5a1a29630d3705b89fa725644796233a5049c96513f4541f4af166234a90b15d42bc56a4226e2aca98b710c2648b16126e23cb396b26654c5e93f2845244c9613342ac5884111e184509ab23a42c9088115a3c84fd611522cd8115322e42d2d46418a5042f48f2a4508a30c54e4308b30af8b32a48a8a52b42849d12e1ec5245e99a94826eb4a825249c95913f4844846d09caa66184fc9aaee9589d3263368e89fa6627213a9fa521452521e5854545149495725a54c4689d132564999130da474a90a32928b8604c342cd1)
(br 82
(k 6 29 0xb10a10a10a14b49093d2562bc3d88b0ee4a456a323346287f12e2c4498950ca2a24cca295912a24d0d5342a4910a61265183d94520417a8c93227455cb9)
(br 156
(br 91
(k 6 19 0x22a8c8b12b2514b693d2921ecbb93325256c4ec948bd10b454579330ee6888ca9a1a22a4999292e65683ca1a162848c5)
(br 86
(k 8 26 0x8c96226a1354ad4d1562645794f2e486895a0a5a45dd3f2824745351724e26a534a892128225c58a960544b924c558bd0f2594a09053629596f22e47493899097485a312723a45c3d89918c2be9590528259490845ad218ca78bd24e474c312b0910f6484a0b1225c618bd4a42f46188d0a58ee4b90b22e68825c8288d0de1dc948d116a2a43c89d64cb9a761291ec9592727607124c9723a12e5348295b2144a48e8d12745a88eaee0f254aa62be2bc8b9492a25949d8990a93448ca660f624c8c9512522bcb3)
(k 8 25 0xe21352aca28c329217c5892113a4a4274a48f62568a899a2e6886929a2cc498428cd42455c2cd094340be1fc254790ee2c52b23a49c8b91921a53c162558da52c998cd2922ccb91150ab2e4b509711a4848694908d344c514d09d1464b88c9292425a4ad8a3434828b508d3144244b82bd2d3440fc7b2b29f84a53f1b44a41ed09254126378b50be4fc58896956234b903286d1063d88d21664ca58b108311a8c8850832544b4b52fe4ec2e49b93f11a5944a8bd16aab92109d2bcb30a30f62f449a2e18a0de45cb31a2999320da17225a4a96a06d28c9498a16a9d8519620be454d11192f42b85e95e1bca9)))
(br 76
(k 5 17 0x2322d49a905242568a10b742cb58d121a2c44147b17228c46909)
(k 8 31 0x2c22c45e9652762bc9b86526a5a4a084a5211523e8484852ba0de5496527624c9a85a1452845889228a208285212964ec999272a653c9e9350f6c08a2ab22545849493a16255823d193024f44a93513a194558aa232868a2a0a1425a89093528a3441a42f54d14d2c42b4a912a2352b22e1568e89598b5042757b09f9192144e8d111a2554b0c51734648303da5615c349592264648ea5223230c9e90d12a234318d111614241a7627a28423d1942c2ae3d83d9a22144585a9524ec2c494a9223a5345a88b26e4351508aa9a5643493f2764a45107b146434a591d2764dcd1a821a24346311a14f276ab90d26e1cc4356c284214d154c9996e14612956c8993b216234d116243443468ab2252a989f8a212a549220a922a2d458a9a3144fcd111547428d0521ab58129544a48790fa23c6f4541449d0ca584188a312a4fc578811572ac5890516a4ecb90a49624b8509192422c4b30af11728509)))))))
(br 137
(br 131
(br 157
(br 148
(k 7 26 0x37a2aacf95757cbea8273ce39b735e6fcd59d132660cb997b14511b5ccba8e9b1a6f4ab83b8c123a5ccbd8aa2122dcbd132c7860d1d2e6654b89812a25ec5059d12657cab93553c474a7966564554a495169c55c6c9992a2a384188f15a2f42285b1722045285f1261262395730c60453d6917e2f4ba87118f55c598ababe564de97334e5ed7f0a917a3445c8e912e5fc9d)
(br 142
(k 6 23 0x2a22ac33a594d15e4204ba88b17e65cc097728e55c8d95d282b085cad2514a485c9d21d25148f1613343a4a893a0e92e5a50b912e20c4988f2cc3445c88f10a464589491d225cd9)
(k 8 31 0x2565a94517e1566287913228a608c5aee204c797d1b22cc5682f88f185051284b5119334ac8bd2d22f2628469322a42855d15a55cc7862a8a26a514c146c464505452b23643497207f3656d14123265cae9472b657cbd98f2ae584959454f45048c965534304b09851022a44b89517a53c9593a2ba4fca28d928251ca797b31e2cc56a923a44d4d10d14142f25845051b344528554ab42449860afa142345651321663048f04caca4e8b09d228255c74a8a068a9ec184eb165cc4c97b09eacacb9570f24b8478a0855a12608992e41323e8585092e256460972594508612342e44b8a116a2945b8991d26c8be8b09722f4aa91b2b226462a9a2c2594a894f1723a4a6a329685a94d2b2166284a6a7e6445e8a929e63c4284a8b914a50453d3516a5451930a5f4ad961109364c088ca7a2a29588d99a1424e94915a514608e91a25ecab9620479623344884312d1445e8c50be2945aa122b4828c1152344c3)))
(br 147
(k 7 26 0xab96731ea08b895717e5dcad98b2b2604689722129e85a97a3a46c84fa922e2bd8c5aca29a63d6f34e28229ea495731e292d68c7a7a09f2e46c8bd1a220c569413663b95113d2a20ee294558a115a5d4c696d50453c7b10625c6c8bd60c4f4bf18330c525bf1bf5bcd3a521295349d151059d5117a949412fe4f4bb9651a562cb7b06494aa9494d47184a4a0b1ea292b)
(br 149
(k 8 24 0x2ae31214cdf93e25aa096f2ba252505591295cc505830a2a82b2897162282a8868a7e14163cd90adb1ea69350bca123444a5590b65945e93d17515d3022d8711515e44256531e5845949e9610d11ccc08974b425ac093e56d4115127a4b46898916256cdd98f1b2b7868a2a55c5cc9aa922aa505050aa89524a2b4c2a6a5645c929274594dea7e282a6abe11b26a2ac5c89f132524aeabe2fc9f9452ae4548294d15a5a8594949c33666ec5e92d57ca488d34664cd597f1095bc9e89731e60ca68bf28a365a7)
(br 141
(k 8 30 0x14d33660cd9825ab494d2fa5b4bf8a566c5a99f162424b89975049a8b98b53022b4b08c11a2494a79592ae9f82655f17a55ca694525ab28a08b50fe1dc4f96525a8c89493515c514b89bb36626a9fb4e3066fc5999132e5fc969452de59c4f9a70b4a82a7b560a0aae27d5f39659c508b73666fc4c97116a66c6f45aa6a69cb796562c29aab9872fe6fcb79a72ba4d4b38b768c4fcaba3a24a6c8ae8b72124d4b78bf8ae9e8a0868d414b4689092ce4d4c5aee04b8b74fc20d732845e96913e1dc9693d2de5dc6c91d64c13e968c58774a58f)
(br 163
(k 8 31 0x4544fd25064d994d4429af2da2444591d29a2a4409152a2135335732ca5a471a3230428541084972574a08a92b24146088115638d8302ad6f464bd115282a2884a7a63c316a0aae3a41ccd92b6119284408509a214f6accc98d2a45bd491493049a88e9b90ee2823354906464c35ea4ae65d51517557453c2a49f0cc5bc64d5d614304e90ae89aace5b45cb022fc3c9af16126a634d2ae6524184a499130a3a4ca8b90ee465bb1615344e8e35443226045f95963c356458689715442b443166274de8e928427d5d19145459cb99351d20cc4098531e66c7196f3058b09d1413046188f2f42e4aaa120429423d9091a2334348c117211e568a89322542a4750691723b83da9e2f466ca513d2dc2647f36529)
(br 199
(k 1 0 0x0)
(br 171
(k 5 20 0x1720e94b51d53c2ad290b629ea689693a4945249293d5844b56f09f25c718eba8a4548295f3162be478bf)
(br 183
(k 5 11 0x4b415c4647717752471830d9b4a5352b65ec10abba9a2129e945)
(br 167
(k 8 27 0x34e849723448e8912b259460a5a059a325e4bb89d212968534815ecad965135544b48c11d2b08d90688c11d25588514215caf9191b25345d4812e25245e82e52d604b4a8212e2e4a69a73069f8688a117a314244e91b22b4b70c129a4d53d05356160d2514151412d2f2574599bb27c568b705447119a564bc89d60ca1186525351892f4625b32b609731a2f41ea6a284b897d2da4249298766c8e861cc1a5aa08545a536460c27d5d5344b53d15f15f14259c9f2b61fc3d91d2826ac57db35142ccb38a12e6514a6ad213e29a3992518a554d98c32d25444b93d5ec10a4b5492124f4bf97135615d64c5687b4d4b494116e544a28ae948e3)
(k 7 27 0x1511651613a4a08a91352e46097b0b99794254d4b4594bd8b139675c2b9a70fc3a51d0cd26a39847b061a2928479b216169ca494d2fa5444092515215c528b11a22b46c94117a2ac71a3224a47496a7a1165a826a8494123c57d831a75f49e84ba0a4742b8e313c0ab5341a2ad94d504aa9354b4588969821a292855a321d28e88e93a4f46c96e09aaca69c8f27a494b994d2321cc5a9831c62f82b97e17315c7196128a5347f))))))))))
(br 116
(br 147
(k 7 23 0x304274a520a5a45a8a48a995a8a89716229250977094982a08a0a122a66292524217222a569691525dc5a9412de1fc8489724228492b1624a152a092a12e4a44a8a166c2a44b88aa521494a4b69153049089d5ec14f54c4e9510bd1ed4d12e24460a5a15a5bca0b2e153534a0a32091304d1)
(k 8 28 0xa38578c11890c4a8e2b99b23a5043789711624c4c91b2b5290a14ec09722a568991152a460a4259ca795320a9f8b50a0a524a851d850bd1f423c771262a4cb91929e25494a4a12a5dca685f0e6236cb94f2c24544f9871322a46091916a5152d0970972143a8952c253c9d8a998251c25d2909727c8284bab613f25ca784730e3783da325a4b392534451c6098a10227cb305dc7727e69cc396f1522d4a2a5a1cc23d472364ec6296742451c594a38ee2544f93f0775145891d24a3145989d2940964a54711d2ee59c9703e11512e948ee252bf84fd2d5a44fc3b8a54ec1dca3a9e2768c9220ee144508c52c23440a6368a916a31468a5a12d3449715a46423c508ad484254430973048485853f0d9454a38a9a5225c910b515b1823144c99712a5e4b2a5a4a53b1290913054f13b2521444a8c5152274a52dc2441ec4f9821bc584a3a2a5a45984ea9a66c5882ba82424bb91d27e2d4b9))
(br 141
(br 86
(k 8 27 0x28a594b393d21a554558990b32c46889098a4641dcc10aa2325e83bb1e25416728468a5220417abb860ace2425b86953c156608361425643111e0d2498ac96226425d191195943050d1f410d2321ed4f1692b2b2886aae3149e8994842843b9822325e8b3a8a12e2dd290a62cca50494c12ca182869191424d45708d0ec478b3abe2644843b96e2cc498498be57814a29e8ca42508489624a4b3850494a9e23445982122ae84b98a23c4a4b3121434499452143441a24b8752565143ba423a694850a4a5544850d1324e860820c5705e2644984f17a244aa8691ecb38b30be548499570a622c558772d42dc6893521a1c42dd210ee4641191dc0ee90ad238ca11020cc138532945a85f1322cc7307d0774849e93527e0ee4183b1250bc1383d91e11e1b86f12b17caa8b521a1c4b38b3364304b9)
(br 91
(k 8 26 0x53429a2143b962264950b1284b097513a514285210545192c52508f1cc464cd0a09774840f69fa6a54c928aeb166885086509d93f484a09a25144e84aa122a2aa83e8ee0ee47ad2109284b511924a4d4689b212a5dc908cd1225644c9551192f43988f13a2a46c8b54b43445087b19a2d44a94131e0fcb08b10508da9d969474534548a68f62f268a5210925c25cb143417a4a4848cd11e22c5044d29a4b86894262858886895a122ca8c96d1213649293314166c424bd1214b44ed1d2521b24656928422c990913145489d2941a2314a289f3164d432a8263c418a0a5617a4d4c785d29ea98a9ae614f4953f1354cc3445b5414ec4e83e8c52a627c928a10f22752909104d2849f98513f494948cd5843143b9910a1194669851295854d09492e264ac8ab2c24d41a4c514a4953d050a522a4ac8451b2aa8aa8c526a8483e90915e3649d9290ee5842bca123c2f4a7832a7628aa983ca8226a6c8c5434c1)
(br 59
(k 7 25 0x8512a1a48e90d0f638c2aa584c591d10a5097931e4345e9691212c45a93d30a24a53c3987123a28a949a214a6c8e30a52be4ac1ed292e40ae6089723c3444854d1bd573260972423d86d11a2745e92d14a0b49414253b25655c2852d2422124d48f0694944ec8309d2f4c11c62762f49516a135304d10c2a82276849352561069e8b51a22f4cd92d2142949a8869566caee28230533)
(br 195
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 75
(k 8 25 0x4f98253cb08b11ab2843883297f05e2b8b311eab8688de2764c9091c64642c49a9851824944d4d123a1a29d93d0375055306f4cc95860c9d8d11bce39334fc27c3d93327e29ecdb6e6fc2cc1328c9420654a4c5011ace6888c91a116a082391e182464b10d1484718a6a562523453b57c2f45085084d27a2645a8609693146512b17a614284958b51260ea8227abc890a5a0cd1943492d1825e49a93d2deb08a0a4a10d4245aab211e4b46096954426a508a524a5342154125a0586283290d3043887b0bc284214b981d3021e4512542644e89099a2824f8bd24a6883ca3a38d7702c5192842c412cb519a4c93d0b14944b5410574342ae8698213b4245e8993144647b0488b10f64292a38c4ec53d4109da9e31521232688718d147597)
(k 6 18 0x18a3e9821822ac8f08f1c44e8a10e624ce58950851c65289da7e10c2e63f8f613f47434455a4a2745b4ac92527a9089eae60a111e60a5a27c95aee1a20da908de0c514a548c112a194ac9731c62854d)))))))
(br 146
(br 91
(k 8 28 0x2520f22c2194969424790d1290ea3e8949321324584ca0a0ea468579292ac1425581195e3b84c9b2608a69293341f44292d2ca1a4d097713a3344c93f0de0f26c97a0c1484548d9106334b103693f23c6c8ab46420c430d90998ca5093d11a264194830d92422749483a2c417866a3212928213465232a785088d0aa434388d9162ac92e0ac942504b48772be0fc34a4227e6c894a3210c1f4b1156264ad0a90a92b46c8e60a0b0a0ca20858a322643056115a47860a1a11e3b92d1212f24a4d945429250886ab222c2c48307d4a4b2869132614968bd22a3344e8a9232364a512d0fa4a4c507114206a558c5344264508b107134495)
(br 71
(k 8 22 0x34a9493d22a2c48e8558544acb2a184548549429089aaa608e1821c44a9756152901e435654d295512112c194ab4544d44c91a18228a90a7a26a364ad51c27eab8d9252af820a2b8792f65a45093f15a15a6154d55c064d9147485410e89825353325629211a66c51d4117754c5ed5f06527cc114764cb49330a136451cd29210e2274bb89995a1ec95a2a1cc7703291a5984fd5130215cc397f32659469c94a2a0aa5997b2ea2ce2cd3314727cb492d2568c82ae9f837aa6328329625644a59b0a6ac2414558a15dc8683e8ee1b29985095a46497)
(br 61
(k 7 25 0x22a294d92424344694513a2d24644e8951b25884c9524142325097a142264a286b1594a4d112128a0ae3654723a59ca090517a1429483e9625541dc938974642a4d12b4334b30a894717a4b40c84d28417e94a1a25238825d291f44c896ace07d284529b22342a48306533651cd1057142bc9272ee28a908434a511a2a48103c8691b24b8af07517a164852b222c189271022a4469052b42b46893a2ccc1)
(k 8 24 0x675212822fe6c8951525e4b38d114c9595327e314c38b11422cc4c8970d12a2564588a928a1c41ccbf11551c8e854a822f41f4c512a1625984294a10a1b48e8b312e335290d118a2984c85592a1dc598bf15e434d90218ee1941f92b12954c1f42647f14a25c1dc9f2fc294d903f154274692be1424b44b98a08d15e2ac6c8271f44f8590ca4acaf86b14c6149499a0ea2ac5e97711a2044e8770e26882647d2c4116689860bf25cb33041822928686918624c3787328aa08868a6a821cc618692be3652113204b98222c3789313a2655123a9484998a2b2688379662a4ad55c1835dd5718a5a44b94d179514828514b48a90e62ad570a1365410a525462c9d0c113a51c8a9353452704a54714d19))))
(br 96
(br 176
(br 91
(k 6 17 0x5046c850a42414aa896a520254a50d12d4240694eca10ea54c5290522a4b49a8b4a8214294886b0a2884b46889a4848491513aac85789d2a43453d)
(k 8 29 0x28214211617cbf11a2ac4189a98d1fc2bcad057a5247823c364474a4c988d21255d0d023c7b4a56f0570b698115d734f45bc8aab22b24254514f22aa0a8e2a62a6282aba52514970a3a4229e6c9492822e482a7e1476649495520a54ca085f89711e434c095b30a234af8b12ee51ca293f55d3b0a128e046a1a328848822b49e95b2f6478b787e0e22984b9411b2c188697e33614cb6987306c98a3abe11e9d97f4cc242508ab9a2958529571226d4d28d12fe5e4478972ea4ac5c894a7a424a28435574ec5fd9713d0ec4ac9daee252aa85092b0a6564c290927620c469972ee534a2a0a17e55cac99112e5dc469452f65fccba2a25255d410c696f4a4ac99b61c1c6a38532ee5641d8bbb0a9a84795530e4ece797f4cc77005c4f92e14d5708f0ac73c3f0d114250425d3f3825549498d1ec54c4a4a692eb38bbb0e2cd2d))
(br 171
(k 8 25 0x20aa8882a825a4ac9a2364bd8a0a9a4ac156a0aaa2829e8c549cc693f29e4ec4ec344bb98f1794ecaf82048aa92a9862a7aa08b30c523cb783a9b2274aaa5a13d3650d05f8c53522ac8507d634534651151c43b88f1662da5083b97238c12ec695a2a663d2b12b17e38c6294125aaa8b6a7624e282c195f2a64145b8a12b208554d512aabd8a69b907b14954c4f95b282a393b434524a29a32d2534b695553c4346282d28a55482a7a9488696201090d4f49f8e30a9515a72fe524ad8b790d2be1e4b88a15cc4ed4f08f0ec13e9ea5629a4ecbb8ee1a25dd2d02125662c1da4e032b4e434508c192e4ec854a44fca2a8215a514528d156521)
(k 8 29 0xba97d1c65ec4e8b91424fd4931e6045e9532ce0af434598cd1471f45c87718a5ecaf84798627c5083daa6504bfa522920a513e30cc9ada6050d1732e4eb93f2f663caf8c534e56caa823d092524e9a120a4f4a097f4cc17f15d211772c4a98c312e9d854d774ac434a085a50d142908c30a127a948a2aa6142958a0a0a4546689498a5b82a65ba925bc142a496f25c848bf0f62bc5c8c3166554b3a5a18f17a154a295115a18f084b39551bb15529129454829211295642e52d1c63d89494917222c418e317f2fcc792b24251cbbb4e31527)))
(br 89
(k 1 1 0x119)
(br 91
(k 8 27 0x8f0512bcad2761dca28b09291525093d21a21a54c9e93b266154549452c44652d0970f6668b512d0754842b44848f0652f26886925c344cd2aa41428e4ed5b4a45a89493a0754ec8293212e5844e9512a60fa94a5610d1a21f45aa42474b109589494154c4594728a11cd116223c4e8c5ac255486a2a10a142a29530ad4545848d1531424e8ab16a54886915252514bc92d2aa54d4d55c4fc4349484725c5a94d0d11ac8a95513a142589191062180fa9f9292b622cd10e2614668b50ab2a45889d2aa434a6853155152478344548b12aaab9614545348a88f1dc284830a12a68c8da0a12c48c8a91565845aa120ad10a4ac949750d23345a9af4848c93314f4249e8a6a5a2d24f88d1161566c89910d2443658b152274a51290fa2944790d0d24243699b3144fc8c8bd1621443447b0aa162329750d23345a8910949a22d49704a57955caca8215284858a1a2322c4a50cd27495)
(k 7 23 0x79159544998a8a5221aa487189a5085150d2664ac9f93d3823141b8611321f48116a414aa96722a2a21452848a95515cb093d16a20c9f8c507b04e22c4c97e414a9052a1a2642a9672aa25ca29620a08a9454b095528e948ab20a5145a93b2e450449caf16a1dc5893f12e284ae92146413d51c958ae2644b9412ce154a98b902b8b91ec8a9833ae2143795f12e50455d534a49d9330e64648f))))))))
(br 102
(br 131
(br 113
(k 1 0 0x0)
(br 97
(k 6 15 0x4f839a322045b93d18a4e427c9485197a252509193445287b16a25a4d4409292ce474a38c52725349e92716e8484ac8f21249c9e87d29a464b1)
(br 89
(k 6 19 0x851192364789d9821ac5187b08153c4f80f1091721ec7309f4941fc2050952c46c8488f28a4948e8d925c4ec3fa924542764b87312c495050831b14ed29)
(k 8 24 0x1b2474b290528e08d4745b9772ca2c53b1774244252b24e2046089d1894a41ec264b91422b68c91d0ea1b46c8571020a15343443f0ea1425c9470914144686d27c2654b0a213e528689091fc4b43f96a06d0961943c8912ca1141f91e14452a7604686a4fc3d87123c4e9092dc464b087b2ca6ccbb895137047a328d87b063364a587f2842c57d137296b78ac9354ac276969020a14ecaa90524a475491612aa4e89a98213a2553928a2360b14653b24a276958a5a2a414d120c424688a12965145292513946cc514f236524ab93f1bf4ac3146328e1fcb5841a762762dca49251a22643e85f2565fcaf92e304cda52b985891916a1f42f8969251a24649485d09e17ca11822dcb388618a1451a4b68491726894d12b4248e8ad8b953c2e4c1a4e2968c8a388f2726cc9f95f13e2dc95895a0a09525d271069482ee9a942142b291d1294b4c795746ca3))))
(br 96
(br 104
(k 8 27 0xad8c528d4f10a1465252711e4dc3a96527608528a0de9c8c54a4a796554c285471532965acbc84330a4f4a0a6a42c17a1e53918695830c50a524ac8593b15e318a499345c4a4ada0a1292925b4a32ca5f43893d26e4b44290b15e4ec3585791e9082c82fa5241851896a9230c41a2a38c4ec8aa661592561249caa62565092128a4ec4c8710ee14223c831532042dc9704ca424ac30d292742526196528a484ad82313e252c1a9e0ee25c630852bc26a9490b0e22dd33029a5a2bcb91c611e4ac9495527a2046183296e414a313745561041894946a78a9a762bc9990b13345c5ad3512d4dcc28e346c08f615690b24acd891b13a66c0ee20ca115e18438ab22345649c8f223631927047ab266c990a593aa485dd5918a5a54509aa92998ab95915912e508b9a6e4fc8a9b128a9488d94545d25)
(br 113
(k 1 0 0x0)
(br 98
(k 7 19 0x2cc970a4a9e28cb72da29eab88f12912c2645f09949c3b853c6f0972cc46ca311a6149f12559415749c774140b24187d04f92e4088d09249c4c8518ee9089489588a15c348b90ee2353b0948d24845184d1325282354124246c4789f2844a42845ca9e23628c9691a256478c2a7a1f425c4694a49d09)
(br 92
(k 7 22 0x52427223d2d28a5fcb583ba2a6044e57328ea994123624eab80a637a5a55d290462921dc4785b13e51822a479174e44f91b0fa4a48495e0ee2748b9414ec10c378570d217c4c93b25a2bc9b88f13e146829420de274488af09f2124688da8225a8293b2cc14c79)
(br 59
(k 6 21 0x2361352aa2ae9283553cbda5228a968851552c28489992907120ca509389110a45c7b0a32749d83b0ae9088b88493a468419292762bc4281705655c3ca6e23c4f94211b20c592724f42bc53)
(br 156
(k 5 16 0x25c9b9172cc1c8ca5145792905e10495841ada1e44c927)
(k 8 31 0x29e4ec9711a418a318627c938b712909492e49c8b89111a0d29085514a1325793b1372529684951b1354f0f216620c9d82b07e26425ca35243f84b90214153c9a84d2921fc8a92d0ae45c40aaa20a8485916e17808a0be349429487512223442829105614368811250bd26e949336a42852d0429421c8929292b64ec8b91e1252f4b0b2224a38894a2a14f11a5088f24e4ed210a126e52c51492a525ac479271254cc23d15276a48488f21422c827549149242b0a122ee2129393b08695894817d4115923c57909256508a30fe2dcc305f16528247906328a490924e5144c9252a6274aa9150f246c53c5e89f14620c938b708a45c598508da28a9084fa56948711042ccb495905991e2ee45ca324e146a78b716220c8d8fa2445289f1295d42525995927627c428a553448499025c4288611c4ca36848564655853d0479291594145dd1707d1e52513720c45c590994ec2644d0af42438857a9e49c53)))))))
(br 141
(br 75
(k 7 24 0x64d1918a12d22ea689a8bd02040f28d215dc20cb314146428d8b15e4ec4644b26e508a78256bb89f23a12ca122e4cc57850a76849571214dc465251191e49488f1dc2425095312a29e999350954ec4848109b9423e94523a232928a7a5623c948a998a9f88c8479626144aa7a099464628b34e41532853f30a1dc6293d2725dc5892215913d4e42f5255dc0bebb91728c118968962bc9989f0c6688e3)
(k 8 30 0xb50d91ed7316238c3893b0a11394fc24a5e9b22e2c193b29a14f2845a88d06f2444aa3209315e8c8d914d2148e8d12424fa6e15315c346598b51c62398b15e1385653729415926e419423625886b0c655c3e8c511e2a65c80d92821f54f0a21949a9092724f48c82326ea685312a1d44688f1ec9d926232998d11c63b8948a12424f4c58d118a4948c88f14a5184984246f17224a9c92108d2bcb307b1dc4892b0a129453c2854d4a468a2e0ac8a15cd4d1264e44653f04e2c46892108f20c9d9170a12bc949092641ac1cc991461dc2188313e2d44e86c922424344b118a294b7))
(br 132
(k 5 14 0x950a32e65c9691ec2c49714a3145987d1b238c908a1)
(br 78
(k 6 20 0x5122a38c308910bd24a20c388478ee4ec4549290b2669684312522e28c850e30ae1c64ba7e09923d5b13712e289a207b345210fa0d1524999532521c4ac8a328424a588b92cc242509155345b8a5)
(k 8 31 0x4c9b210c318c326624458813e8c921126564a091e2c494a72514408a303c86f2dc4693309c8e616e5193311a3d883020d2d23a49c2891713252c9995b0862825d52924227c1d4af4e43192e1491374e4b096e4ac5e91924e8a84548b8f210c2152d2ce5854508e91e409a204d07527e4294923a1cc2f91728a204908774e4c514a2cc50823c388b092b1734dc389531735d4a48a525a1692655908f4746143f16645ca124e2ea534a593f29e49cb14642995710214213f2849e8632642984c8e611e2649f08f4545e81cca129425a478770a64185648f2c423c4b4972ccd913713f2644b48f484364908b11864fc9484cada53c5296e27e62890a8a05eada5153f13251c5151521647420d590c62a6828aca5245cd10d122a4a454ca29291269f8a50a153459896a4228a58946928e30ad85d0ee5142286d1223d837a2a4ec32823a7e0b6468b315e1e4b9))))))
(br 132
(br 131
(br 141
(k 8 27 0x69234c9a7652c5dca114d27c53d9b2cc4b85716e13b53ccb8933265b4cd97126a5bda730e59c4ed2908f4fc52dc32d657c23c388d189e8fe1ccdd9d32da53c499872de59c8c9662be509c329628c3b8b720cc784d4934ac0b54ac24cc52d62e4a12da5845e51927a4a45dcd913a53462d3f16b63c4b84b17a4741fc284488a91325a4c897f2c2274b88c10e214cbcaee5740fd3f31625cc78c51729d96760c306a594d1725643b8852da464a291d2c224c57d4f08ea9e304a686917252c47a7226a17d651b208f2c45087328a1942c48532225c2049d03e962868589712342c43894a1265a8b491961424c6cac231e53cd892928a4e4a696156423c4a95221a4a49c96111e6084798f2be5e8aa89927223c3e88e9522dc6098a1a747424cb12e53b07315f2ee5745f17752c5dd39135564c898f2da5849fa56b98e3)
(br 113
(k 1 0 0x0)
(br 149
(k 8 29 0x26a2e45dca48950388388a6bb89d0a1122d69592a22c464cbbad62bad18bbab60fc32638b1e0fa2e58309d264af9269d84c9835bc2e4b0a82296172a094630e27e88b162925049d93928a1b85149318a2e4a593528262db318b4a45845dc2e40a6bb956a097f09159456d8f3b6142e39464eca485c9113122dc4f99729661cbf98b64c2e49d09351460cd927e0b960c4a8990f6d995917f4a4b78af82b97226a4789a8a95143d8b09456246256f0995644fd2913ab9847894a76418e6126126304514b097d23d3b0c663cc48d19460b91747d13560c4e4370b1126234970694a4524aaa820712845c87b2522eea086b0b908c1b97e14126abb9110c6544b7983252624c50bbb264f8b9b16cf8b593b27252cc59592aa20ca496f49c0c123ca28bd08f1d451a6a26a505291412524f93d1294fc60d1104998a49cbf8c10e620c408a51524f423c951722d4c1a7663cc3)
(br 97
(k 5 13 0x11e0ea5c92d3062f49482848f21a608508e62942dcc516a25254927)
(br 65
(k 6 25 0x3889d12a2145b93d2d45582c51d4343e85ba8a25a264d910d2f4284c14ec059a765888f1425dc2a87314b2d4a089313d544b4a1a1a4a289d2be4fc6092d4d40915dd3d25a5044b96f2ce53d270b728c47529)
(br 165
(k 6 23 0x2f4a30952ca5249f93d0fa7484f9651b22f4b31271350d4af94d292204a08a92b627c3489727e5bcb09422b66285997e14226a1cda52dc4d49d2fa29288945)
(br 181
(k 6 25 0x129306a785dcb097514a664488bb9793a45447110d1d2a48430c60e924d4f09d60c4b87488563c1e5a7474af8b729a9d83a45349c23a1d2d098b1221a44796109e9d89fa6a2dcafa322ba49c5c94512e1b947)
(br 147
(k 6 27 0x664b89670a6444b694126ac19724988b0c61fc4b83157d28c534a494126ae989e8c19469482ca9e9871426fc8c92907e5fcb696729e4d583434dd8c1b4e1ac56d8b0ae63cbd96f)
(br 157
(k 8 21 0x17218a1d21d22d5770c12342d4c5584274a2afa2ba5dd3d0653064f45994d1325c8598e9504595194b48685c9620b92c53508f1d20509d24997218c2ba869b212662824c589d25f8514e934e604c697b25a544a51734fc3a48b07f60ca38b509316a23c748d907d2e4509661664b84a89c92617e598399421263a49d05725c5dccf93d12e2448f0911545f447a7e0a9584691c43145496e8e83889d17a08c48885132558284c51b26b4558b711e264608bd0a15ec4749e93512a2dc4c89d17a3481fafe57d29)
(k 8 37 0xee284a3811828458462a5a5b4a38bd2e24654f04e3a4aa90d0b95243143ba722921782554f11a1cc4731e51828ca116a2c446ae622c30a3b9113263a4504c52e21834b51d21a0a127ca2a525bc93050946304588792de1ec4f1930ee2b8968950ae4b860d4f1474b46958531e12ea2863c4ba5a5448c942c588e9a32d2514869b73264a48f12d1931ccbf15d09691128c1934b5852a25bc6c8e223a8c8629d25254f31e2fd3d56c25a23c8e8a12521ac4e9db1160dc318bf51d6714f2cc5cc49a7e12d53dc7053438a825143d97311a2c45fab6594a48c5a3a2724f8b734e0dc5998f2eecf8ad88ea72302b2951161524cf91127a2b69f993306bd935))))))))))
(br 116
(k 8 24 0x54c0ee1fcc586f53c7b27a2aca28bf1274842e44e88b0a9a5a508a98de14a629821534b55b0ab32e2745c9334fc0d654d7724e4b85a94713a16a509332aa2e44a98729eb0825c8f13a254999451729c8608a52768689d89998b25d1b1412925349eace28e28e9c95928249ca691b15623c505210974f451d2d1474ed1909089ca364b49729e2949d89d1725982545292e2843651913a104298bf141272514a48ee4ecb094f0a53141dcb915261d1d09f91e12e4a886982314b7)
(br 136
(br 158
(k 7 20 0x18a56c8592b6145f83eaa624c3898701244684b9066286f46c2564193b22e56c8f09713e4984a96a0fa5faee1560955dc9711e9f890a9a25646c6289529a2fc5891716a4a48e93b27e24cb90772bc46c2645192e11cad91d13b4b4555290d92bc4789f30e598e30b307b4a49692123a4ac8597311e4ec2b95f2a617c6293f0ee398c3)
(k 8 35 0x46c5192909313e071146bb969252062906179292dc9103194240a9e0aeb68ab13a1225e81a4a35243148f0f21422ac8b92d24e56c9488113a27c5a88f0d24c81a48b89915623c46945554428552c46c8bf25c18ca489f2164845e8850b707622c488772e62362b890a521a4c51492744083152b2764782acc522e56c4088f1645f98214f0b1254a4917554b08bd1ec284524c15345789f8e61414ac2395f13e2d48e8c528a5249c92923623c49c093a9e3d89518a3b9462c44b48d0f212a3f93b0a12ac53caf12715c274710c52644ac8f16aa9854d2724c49da317e5842c4508b527612696ae60f649db70a369c1423bb2e14f60d170a9ab63993f2e408d2e4c130c097314aa8b912a0f69491d0c5a2e9694913ea795330e598e3))
(br 141
(br 139
(k 8 25 0x23c9704289d8fe9e8b911e2642984b88f132378af2cc52c770b330a4e4b5967252514b494d11e594408d9172b082145e8d915e11c479672725849a9662766298235e2bcbf9872de59c398b91065aca6877126aa824d3b28453ca5a561b35dcc59872fe5adc32be0e616e3053b1b22e45186f2be5ac2596715e2858315515e166a78f627611a57a6602c48515e9d8990af4e4585af0b12f4aa96d2665996b2ce2de10a4b92616e528a78f60af2cc498a518a2ac418a62a224c770a52ce28a41b0628d0d)
(br 108
(k 6 23 0x25627e12b464aa94a2c4b893516a2f44c871182434b713b4f42985087b4cc20c5f07b1825c85292625459967)
(br 91
(k 7 25 0xc10c165ca084320cc597913a2ad3b5bcaa95f30e1069f8429331424b9530f628c958c28a68a9933294a11520a55349f8f204521a5ead203b9425288517a628858c52a660825c630ac34699b961223057d0a365d4f13b1831462c49594229a4f4bd03b9421426089936266cb287d07625c428bd31425aee04b8414ed3d23262caf93f0962e69587723c1423195e16517a27c1dcc513a234519420ec5487d2d24f4208af13223c73)
(k 8 32 0x17a43457c4d53b0ea5344287d17a608a692614a2993d2722764785292a38c53c9e8a514f2f4628830ae0ae4a88f1460cac595f0a7a662589e8a10bd304b089e90a4344f98f1332be4e4a6aca23d6709da1a3b86088512217c264930f21743887b06523caa86296a2ac4e85996217a4a8304628ca508418b51dc258418a129418a908950b298a9e94611e4ec2ccc114234aee29e3025057727a2f52b1c64b84a4652724f45e98f1c60c52e64742b98f2ca264a12ce2f42f44aa7a0fa4f50d5dc26434a762a4470a312b24cb904294a3981dc598412843e8bd12a23c304531721cc548931c657862c9585090b244a782d53f4eca994129a4b87314129a1cca993b13e2cca508e2a45ca3217a4e417a9598238d87))))
(br 156
(k 8 29 0x11e59838c4695b28a4a43c941314558bf326a393b13a24c464bd0ae1dc5888c893977166204558b1232554288e316a4889d25c5844a8f611ea684a95e17a29e8b9270e21666284c96a1629d83d97e296bb8774346183d84f9261268b85995e2fcb993b2561dca08572e405c87354c9da325044e9b311c5f86b29e5542b8c523a59c7189ea524ad3f0bb92e3148696e02cc9e8a351c9d91a969450774ac45c6f0c627a53d330772749484b5770de1944c9a712228cab12e2924289996e2f44ec4f462a668688694920c2e45786289d4b45e93b49c4a44a50d08d2e4bf1c630cc1)
(br 158
(k 6 23 0x1290a507748423c5b8ab1f4435331854d445cb90bf49c53ca318642c296b0aa622e96861a56608e318a6e4a891d07b4644a8b5)
(k 8 25 0x2143648327e2743653308f2f44a49992e12e51942142548529291324a8c3073061a42868510a61042a93f2da5e4559352d40b32150d2aa1661fcb9093ab614c598ab0fe22c4b8fa25a564bc95527e57cad8b12ca59ca593b5cc49d5313324e10cc19a32f259cb994f5ac4b49496e0fe25c514bd28e2dc4f88101d5271f4388b113e1fc2994b0825cc2f8ee0fa5985520a5185c94520a10c559671465285289494242c830b315e142b990b48419445c7724227c9691e1421429392116e618e30a113327428456c9d28c214710a32d667cc08d912e4fca6947276524ab13318aa9853d33156484bf07b13a598292418d2534b394716645c9985f23c2929995e090933284598a953d291c620453c0e25291718a2753327611e468a596f2d256cba9451229094143423c2dd2915e134968810a6194b384ac719429098614615e8b9291535244a5471c630cb9584c1)))))))
(br 142
(br 92
(br 139
(k 4 11 0x133276364a395529246468894aae56c2b515)
(br 116
(k 6 19 0x9b95213b1e41ec6f06a1a54504ea8a5f85f0ca13b1e4a48ab0de1d53915e13a938488ee1572a555107156628a503ca6e5249d86f1165049f8af2724f4559b22228a8b3)
(br 153
(k 4 11 0xa395a9b9830d95c45092d36630c9d927)
(br 113
(k 1 0 0x0)
(br 131
(k 8 26 0xa12b611e4d44d57913b46cce8c52ce18aa793f18f2361b24b58309d11e5a4a49454ec9f8b126a508bc9291fc23c3b24c152b98662b62c29697727a4d468894a7252453d1124e518218a62765984e8a09422d8ad03a8ee4e43f82b91130653c2929a8e6b98388a60ea3d84e96627c8d093ab61c44e8911160fc9d8a511a2b428c9f2d45dc1dc4445f28c2b88b0fe222568430a31cc4a85b26e5589393b17907b2847315662c8697e17324c2752d30c0b123d3b0fe2cd7b1610d92a2388b1292454a2861a8251c9f84ec9334e244a49470a6514bb91523c0b8c989f10c56461a4e4d56b)
(k 7 26 0x11e2ac27e9c8a7a7a45425a2b654c7515b5147b0e22b4628d916a1b4126aaa2a092d18b113f2ad3744443447a52222618a30af0e61ac628c351c18d3063d86f56c4dcab1625a49a9a318693855d110af23cb313f4ec1452ba9b94f15d16659cac8ea5544dd5713d5a4b59a72a260d73366336d183d95a1b49d83f3262ac949531468d8a5))))))
(br 87
(k 8 23 0x6c89992513a24a0f25b9a2232428ab0631b24b8434fcbb91534656c8881152dc8d87f13ea993313a6887b14c2221525b9a24343b88512a3983645b919284a50851b2498429392fc4e44e4d103d91b2148aa5224c1848d14a0a546d83183126504428912422329492e22ad18364498ea88836488a3625cad9572924649c8bf13a34454a762b6455172b471853c929424dc2d86b13e4e44988f11b2342a4950d908e32847a222224b9660d91dcb385b15b25c27e4f4ad17e9084b95727a2fc908da0814348c8b12449c89525a12525c9093b14a4b45b93a16e2545307b2a49383b22a2cce9)
(br 97
(k 7 32 0x15242a761949a85d2c22344986f0a91b424c750b9a7e4455708f4e44458309a92ab88568c6144518444d14540ad4ec8c96b444b505091e2f9210272888b51428396f1529d9211461ecb113f1fc4f83a93f16e8588398a27652816e548d124e594888b154d251c60d125a4ed2913946533)
(br 72
(br 116
(k 7 22 0x2855b2a625cc2815432a6e568ada661d4428839524f44dc8b0b995a8d83a8790aa9d81bd2d2364f4328b72761e44588393a24c6d0852ea6c825c8f2c43444dd070d14f44dc950b2896b9850ace0fe2dd4f4fc2841ec4f477102254ad2942849c8550fe274a793b27e5985b8a53144fd15)
(br 131
(k 7 25 0x428428948d111b1dc8333643440ae61a24689f14a11b20cd90419a22989d8860d928493093142554a28a526a5844e895144344c50772d425a56424d834dc478628ad272a289f2de88815120d194ec88846ab61acb10d90b7314688ea12923c9c95614f16151cd12ee2a44988521a1448893d0b14649a93f24e1d4a307f1191b22c40884f15a2744981b8e29d89713e598e3)
(k 8 22 0x1330b74ec4ed0d08f1ec3647312959c8a86b08a9b21b44b93b55c1cca107b24c5284b96638c53c498a91422522669c9a251851862a728583993b16227e27e9b9062d450818c5886b0861ecc18754dcad8811564b8274ad24c25cc50c528c25cb31c68885283d96645499a2e11127a4a46c95a644b083e8970555543b85492a588588d612a5a8a51c613b25c9f98a0d922ea78691734dc1f87726a6882147b15109495a5843aa424cc9712914453d410653644f87314f294294b50974445846d1c626e5994224228445cd94351b08a9534447188c9621ac998d118a29527)))
(br 62
(br 116
(k 7 22 0x428b708f514498ad9561dc5144309d0d42547509d194504ad09f8f6909270309a21c44093f0f21b49989512149c971752ca2145f0651212145124a15a28ca993d2b25c44a87113a5284b89f0761fc498731a21548d88124a0f24949e8812365284291e116549b227e2ac8d9622825144092527a5242f98a3224b515)
(k 8 26 0x1652ea5643a82428d9429495325a5149a915121524aa82a44ea8a21428458b0a0ea2a8972ca5d43692d22a152558512e28885492a1522483d8ad8831832aca4a6e2e64843c96e45c1b53b0692924b86309729249c319150d25188a9a34a4152a29354f428c326519552f696854a7615218c94ae62e6a4851a6a222b58b141cd10b143425a8385516642c3a8ad0ca4d519054c7b2b49386322e10a4b91b06a1b52511b1212c49689d2942a250a6621a0ea5099313e2b694839a2a26e528949a214ca98b30ca0a11cc20ca522a45c4b96e0c645c9393f1262cc838f6252215250b8a6e45d0b05990a998948a1204142838811521fc2f85691645c3b88b89095a5282043d85f284529661664f83a9a28d89482f95a4cc3982c5074ec469150b13448887513e25c8f36411b26e49ca90de2f8b32522349a8430a225c528a48a91e4c5))
(k 7 24 0xd921a90a3641c434b10b7162aa8c1a160d946c86aa64f42c5670d91ac9982847f2cc1e43496a28c5488398a38c5f895159252434408a917e254629612e21c44e9174944ec58859ac22dc4a85b95a28c219531c64cc85a320ca1162145dc972b42a86d2e22dc4dc9f13f1fc525450852c41ec8113f454454b32c2274388a912a314e9))))))
(br 97
(br 147
(k 8 33 0x28c36a568890708894b2724f9a222c998a68f60d127d2512b2842443f93d24a52cbf871047234458b10fa41c3d8bd0c628cc116b1223048315a24a15a54d2b2322c4418650d64340ad4551136666c909a325252c1ec5310a5ec358509021fc0f656906172968548704a133a5551124243496a4a27c458358834e54d14d4cc0d21ec9d0ea2a411c4e91a15c408bd10a1fc11c9f12b0bcbf82ba660ec45854c2394b2b483139172868868bd4f4c10419190c12e43faa622c4f93307652c8a86e0a64ac24c1d9553465a4948652849990d10a4f44ac831b419412928c23a221fc5326e164a79670e25fc928a109f1ac3043b14b20c2e5391165ecd10a33146f07f10d2565243f9073053b0a12523145691920e528444609191022f45882a47b28417aa6222304d101608c24c3b1191a29d86087b2324e456a66578e3)
(br 172
(br 131
(k 7 22 0x2445c89a95a24c9c83c93929224c4185252d28434494a8a958a50959a25845c9522765e99b12964c444b109692916d544b91a22945e8a91624349d08f13913e10c548f22f8479491720d3a52689492725fc888b94ac4593d15a608465611622942caf6292445151152ae4e4ca93d2fe5145ba4a3665bc9a8b92f664ca79190a78314ec4f8932ae5a45c895a222f42f8434a48688ca6eb58e3)
(br 91
(k 8 31 0xd24789103a98129a4cc472ca13a3583101d91e4f94f0c60bc1ec7d069234a108d0ea5188b3040ca0da0ecbd86b23ca10e62344587927228820a3d8a30e6509521a29e82494d2d2444282608fa4b42a93d1162449c8730ca4183e96225458423cd126e54c285290c14f42a4950a14cc2854d0d14e4222959629f83aa3212b4442325495527a4442a88b0ca4e458895534a995a12128420d2914622c3989d1522b4a509514a5a82a4a495a464908c14542d50d)
(br 81
(k 2 3 0x1624789f)
(br 179
(k 6 22 0x929610bb91ea395532657c9f94f2925ec1f9352d65fc50557092aae25ab093d27e5eca7a5217d494a0a166090d23215aa68e3)
(br 155
(k 8 28 0x1732ae5a4b59291eca595d21a5145cd392164ed4d13e2d41622f45a9335346d12248468953015c8f20aa994d30a4d4bc86b13e2525aca131e27285894a9250451492a2248413e47a564ec4e54b088953414a094926a18c909a708f4ecc189f5940ec3589f0a98f22748884325a484458ae14ca5aae22220c4fa9e1065947d05b09992b23c5c947284a794b08f55c5e84944fa525049c911292554358b908f125530bd14c9e84f8a12924683d8bd2a45884594a1165784e84691e3e82345e8831bc4a4a09612725248897723c9095a2385c8650a25349d9291220ec3186b0fa17c9c95512b0d14cc5894110b55c9096f1734e4076238b128201c2893954c9d91e0f609d11c8f06e4e4aa8a514c2424787b1834442d8bd0c652c9dad61398222222cdf935106594908b529a42c9594b1571bd3f)
(k 7 24 0x1732a62546890b25a4f43f88f3764fc9c86b1c613327249422a92aa6568b911a4b44f82bd3913915cb7979282272a28b927a0fe9685093e5545852929e38cc11570fea58b551c296929295fc15aa5ad60be2ae54cc12fe5ac3f86d20a4b486a762422e4688e313e9582bc310fe27c4787103c8fe3684b2d204d52cc12764f42554f16a38d11))))))
(br 162
(br 131
(k 6 30 0x524b59a2594af94726e234aa8256949a2328a517a2d4b38c529a252a096127a1a29c823c949412d64542d8a316a9a86527e4f4b397212d34569042a76548b10b744486868a4a12ca78e3)
(br 91
(k 8 27 0x15225649446a2a28455d2d13a5a445454cad115555110864ec1220f6428592de584aaa9e1424688b0959352764cc2c96f2824444286b3225091e1742529596913a4444590b2964cc9f05713a54853d292562343288f20c3453d30434494892af21825485093a152b08478a60fa9e860906454144651b4494889212c42b4344a92de9c851cb09697042993b25a1949b9152721290ca50982a68609212945a8518a516a20c458ad29227c9c94d3144e50d)
(k 8 29 0x5688a91e4ec9992d14214223c5c9331064e4c1133276aa8a4a1a294252928832c2534b28b529e2c2182a09110a1484a68a54dc28e689112522a49f1372e48682b53729e4f4928bc9261acaa89f083305392fe2382723c91e5189c8bd1723f84944714a628296949572724d45c90521a4b4a489311d670a4a4a1252bc9d9492224d47925a24c4f82f1c64f44dc9a8a64142829b8ca64c2a6928534a449454a721372bc5b09d139494909062d4276608de27e5352b0b916a3f83f0c10a144453d2912959c4dd3b1c613e6892b29a29e4dc9692b29a1825c93d27602e68af21421bcc50c11a2294a6847a4a4ec958c51c63f85c85c9822c4908e3222256688c52769c8b555c49413ad1aa65944e53513d4ec2b4b5135252d998f5fc57)))
(br 63
(k 5 13 0x12a15c9d86b22a23453c2e51118a2949282706e454518e30d654d57)
(br 157
(k 8 27 0x2bc26e53496939222579930609162b55715c9987125624c8384dcab94d2560da2e8ae2342564e92d29a1f4468c10ca25ab290d41c13a4a5074e44acb123c4b425a5c8d129610c7908f2342d86311611e2f8b1266484358b51521bc4703c8af4b458883a7215a5492116a1bd1902843496d27a0a256a0e17a3e8930c153486848a32314244b11372721452123cbf8b515229483012922ca595715d372a43445b13723412a54a7e11a23c3c8b5244b789faa6314378651290689065d45a9950ea234318190a210696a6e11e3696f2a655ca694216a9090d0ad2742444304886d41c5086f0aa1942193f13a484a996f266588094b518a5285695e1524a45785091e2c4528a6a920ae2444788d44423c9d10d4cc14241a5611e9e939304b7)
(k 8 32 0x14d048ae655c1d881272172284359552ae4e8c516a2c418220c2d2a4158418a29b97f2be234318753260fc518284588f60752849d0ca28c4690d0e62449683d9a215325634485906274588489464e424a50868aa642c48a222349e848a1a6088696a27e6296e0a1304b58214469421f46289513a5b83ea2206c2dc3f1464f815a20ca695316225a8c9422745496e2ee85856aae13c5194a06044f9426096e42cb286315aa381825449c92d06a14436ae60ec6292b2662b97a0ab8a9a225049c8b54dc999215349f84f2fe64c8596b07e01c5186d24c344a3ace0a10f64287312a2d44189302d28ca596732614c9f8be016ea9892ae64282f1ec4f83d9024842dd4b284718528a60a11ec9112a0fc14d5711a42c3044712657907))))))
(br 92
(br 147
(br 113
(k 1 0 0x0)
(br 153
(k 6 22 0x284771265445885454d13a454e916a2343f89f1375145053b14713e5f849a720f6544b89412d24ecb38ad4d40f694ad63448285787b4f49583d8bf0c1364498a314d09481e608b55245093b14a86919)
(br 169
(br 87
(k 6 18 0xbead87309d8ee11a3c89315674c5f86b13207b2b50d07717eaa8b5ab62d6514969151b44d460a9e1826891914c444e9)
(br 95
(k 6 20 0x2ac1eca596b2ea4d4308b515a3044546d09f2043047f06d25a558a622209c608b516227c791110e22ac358c10c21cc430532745088a95b24c304a5)
(k 8 28 0xa489118509906d27ca4a5624440853c8a93915216ca30f21ac2983b91a4b47b062946388b6a6e888a792b3464d49313969c2961ec3590d14224ca4a9a45458a3212a6c80f25446281696a51450893534b8a224149a90d07f4556b0a35a4524d12761514445442a28a8b15352b26a4a4968a133a314b390d2d2ab8889513165048c89530a1d43c9050a32ea1263790d2328a88a89921a2d45f11569c4356b07b302b483c9b24ecad0951022444c9392d2414e904e4a492d0272643fa5668c748ad14c9a8d92ce25aaa96b1493444b54f1571c42044c831455945444d194727259c2726a18a828e928c524555111b226a4887f0f2415290bca565acad8ad08e28cb3a2a37674c9d91129e2ae1f4888a91323598b2560acad85f08d0fa1e482ad61774449694909a1944c8791ed3707f056aae28c9d8ee868274a30be0ec5589f0fe26435942608254e92ae4aca090522a2b44990d132464a5)))
(br 157
(k 5 14 0xc78bf05f877445771624d486a0e499390da1bc608af)
(k 8 29 0x44495822ea6ab64a4a38b51dc4ac7328c2d85728214a2d49c90d04dd291e4a093926a4348c8b527c5352b5ac53c6b12b1bc11128d4d26a4dca0a2a2ac4dc8b11a2fc41c949572d645c518b126a51c41d4107d34455ce960c2d6c18fe0888e94dca295521a4f42b9262228c888ad645c9a9472826ecc585355b22e51cb595526a4f48695712d4a4a30fe1ac9c8f60ee1a2ad90d26e4e4a386b0fe4d428d6b0a306f444bf91702e11c4e8968fe2842b86b68c458bf11a6082544b51527a4a4a09172d64e49a95524c609b20a562c6094727a076508608e90d211c11d1129a2c42224ac772742846094d22e2c4348a908ec08730a12221f40b8650e61c4549020ee298d18b61222f85296a1024ac868752ee27c9e8b11bca30a3264444509562344443b8c1a0e3f84a881364458bf52c3a4c59112bc31694a922824149e91121a4644e93728e4e4dd86b2b64b57b)))))
(br 172
(br 131
(br 113
(k 1 0 0x0)
(br 95
(k 5 25 0x4b40398ea889055ccab8c1132514a69410be9593d2d64fca393b09f4a47497b27259c86919)
(br 79
(k 7 24 0x1734accd9933660e6af95712d53c15ca79932924f49c88b25a6ccbb91556c1cd7b04991b17d6b0949424b48c8d922222c198472825ac2189594656d8b1870c1a6e3984620a10c9e90d3364649697b2ce64cab8a307653c5b17751c46c8c94f0860f251a9614c284b312b23622c5087f0ee15ca089308e10c6091a1291cc3c8c114625a829b32964544b0959464b4ab)
(k 8 22 0x2364ecad92b1111322de52ca391a2768d846a322c42950d01652b1cca3a2ab98a792b23204791a195731cca38b31144d42b42b4932345885308f2cc4b4a39112324153b1190e22b47907f1d23289588f28d9305088a24c5f04692623c5195609aaee25a88ae6264468a50ca15b4ad0516728c12d5dd7314666c9fa2a0beb591912d51c4ada71772ccc78f6236a08ae8b38a097729e50a5a4ec9e8ab1512c44d50d0c14144b515051a5a5448a93d2762c40d8c10ca3652b0432761fc6089d26a468b360c1fc1dc8a850a56498ab12d2564794115c53d29))))
(br 139
(k 6 20 0x14d4ac8d93b1625245690d2d22568a85998242c9a823c9515a434d926e344948c699325251c4790b2ce4dcb08bf1a24f4959154e44e49d9152524644b51b4cc364a5)
(br 59
(k 8 29 0x55d2b0ca2949682f0e2684118c9a526dc14223d7728cc116a2562723a57753453d6909499b25a5345a91b14d3707b11a114488b527623c1d85f24c14f4b49ca3654c8292910530457b0e14d4445793b296414c39572f65a59709c8a2926888a527623c5e4c12fe09f17ca894664d5b0c127246c51a6a14a14a748e617753474a1a03da9260c24c51a9a4d4a88c15dc749410962bcc392921a8a828caa915046608529d242c9d8b129aa384dd4f15e2369691516224c67ce926a6cc9da662368c8e3)
(br 140
(k 5 14 0x4b4534b0896a222c4950ca2949a90d2aa23626ea689f9265fc3f8a52d44cc46d4d59c8a8a3)
(br 138
(k 5 10 0x8893925a14954c305331d252d471c62a626a39a56252ad99f)
(br 43
(k 7 26 0xa66092b19b3a4c488d1625048893b3165a4bb99336612b5cc4988f16aab84444a5752824cca48d90da222aa95d2d24ed3709b9825454707b27e544a49d22aea297716aa985dd37282524c59d307e0cc9c9672aa4ec4dc24caa8d1444a496929a479b31551c4255933724cc14d471115445aa5a2722ae4e4c14d41ed0d0c10fe528e3)
(k 8 30 0x2e62b64b49594b2ae3d86b31610cb58c10c11cf4b4ae94b16a524abaa609573cb31534d42d623d294cc12a2d4329663049a96b0d960c999411568d853cc12224a4234ab2bc3a46ca1a25a5f87491b25a528a78414a9975142bb9551824a4588a51772cc1bc608d967c5a89f09f2aa4b54f29629eb5860a6a09f0b51bc60a223064c9551773a49a8a51a25051b11b33e99a6e0e94a50d0a533e62d49099a3651c358a11471cc498b12bc7184592d2fc5a44a54d16a514829852ee2bc9f84f4c127ea987494a2fcd98e355c471392a26e4588c2ac252c868b51fc4b53b)))))))
(br 162
(br 116
(k 5 16 0x4456b17355c6253f29654caa9330575252921a2c4bb93b26e0af3049c8b32224fd1b)
(br 96
(k 7 26 0x10510514f4a47722a25a06e59a6e15e868455375241dd2b10d0af20a13a889292cc558a545c4449b94211723654c999732c25dc9687506a3145986553cb387f28e1225088f10d12ca30378a308e12c5088d111146434a492b2aea78ee45c358b31164dc4304dcaf2ee3145327a22a8689ba9255c5091115c09117c4e9461fc45a0e2a64e4838a9a1a2844e8a51169d8e3)
(k 8 28 0x29e4ac55c732be146a5a522349d894a822c463c95a2a0934d45795f11e4ec5095b18a554a793d2a25057715b59c0ad1cd2951c2224e5930da295171354dc41c5196711124ca694125662452a5a13745c4a47b0ca4d48396612b454a094b25a2cca391729e2949fa160f64dcb98c50ee5345889f2165a456d3f282344529152ce51c9a92b60c5344d48295b18a59ca79294e49693b14a4fc9e8b354c718604b087d1625449f8a52824ecad4cc45c56a1a0b10f68b9350f222222e94a9a4fc9d853459a2268c348b12d6194104a10ee5049d96914a3449a9334dc2750d03ba722ce1652927a584c98e341c0f6378468ee194a991714a5685293f13941cab1112d51b)))
(br 138
(k 1 0 0x0)
(br 157
(k 8 31 0x8d25a4fc2924689691b3265cc8693524c20425ac18b51110ca3892646c284d915a52468896a0a10c74845096b06a08969162ac86aee11e5986c9628385353754c1bc5045991e20e1c43c86d2aa264b12a68c8234508e92364d46894115a43424d191392ac24cb541c24cb10de156a98ee12d1528389f8ae2cc4e8994a4504bb8e915a52821a46846a5a5244dd2907700c53d2b0511564b45790211e09847866156248bf0af69d5305310c3f8a914a2844e89916622c235073042cc2cc8d0ad46458a8e05a89691a8893729a1949a846a923645890d232598ad45c46d33)
(br 59
(k 8 27 0x2ad2d1824f49c851a52182628aa8ae10c4693702545114d11a60c7532a1825589d2d64dc74aee2b61f496a52a983f96a13a244930931d23045197711a2d4a50518e927c730b8a52284a88949d218aa094916a0e66ca1a1461cc9e86f25a46c3a5830fc29446c204a3304bf8e9126af81bc7b23627d3312b42c5b4614e92ea5dc8595b074a52a688d16a1d29ca8e0a628c3e94d1562349b8951261cd3509ca8e584359552228c80f628ca127a1465584996a2344b47321a2c55b2f60b6a9ab99932ae57cbb94127a8d81ed5b51c0f2498b55ac3a43b2964d50707b14a23517)
(br 131
(k 7 25 0x9317c1d85080e12c2985b0fe4f85352d26e62cc993f07e4f48687346c56ca4aee2c45588d05092d2364640b93e51cba94950468cb699327e5249e8ab162234a0919306888079662b6bd8370a393e2b824d292364fd6b1c6222a5935)
(k 8 34 0x1eca892d15625ac983587b5ad4727e1bc4a51103a49f11c6882f0a65a4c28ad1293045cd571292fc27da727e25215a5f814d5518a444c114a2b8b11bb5dc3a488b0629a1ec6f4dc504b9a9616b4a5352160932ae88a5638c1d21ec6094b26a42c5aa6e5989489f25669c2347495e2cc4986f27257c9e97f4cc0a6ae22396f1824b51118a554e986b3164acae96111168c9996b2d2504528ab46c2523d8b314a26a6094904898256ca49b2182c09771622345a8578b5292a0a1a1110968da244994dc3793f0ae4d4568a514d2225f9554641e4a3014c46982a382b32e1bcbb89325642c8c91b1463f81fcb9a8e1d24e4b591954cbb93f1c652c8586f12646d670598b5444b48c12fe5ec5282cc6f2a268c9ba362b45f8572565ac1ec5994642d17))))))))
(br 87
(br 113
(k 1 0 0x0)
(br 147
(k 8 33 0x910a99824944c89495211c2f82a66095a3b93d6ec5dc7f13e2ac3189d0d91cc3654b2764842b5190ab91a2744fa222982312e05721a272468ab14cc18868e627c4b8b124218c9e97f14d464abab60c10733655316202c9e823242464158970c615abfb461622664c89122225c2b5572543462a55312917e45c9dab65fc9e8b1088aa64a94921a21aab89ca6614114c9a88517a25c40921162929262fe2663d9422920ec9288a92a3045293d20a25ce900ecad3a48c80b2760e64a8bf2b6c586c8c101f91713e2445481713a998f60ac26557086444398d60530732645089726653d5315a5fcd1)
(br 162
(br 116
(k 6 20 0x18248494890a7a1152b491166444499391212725851b0974b4444bd1215042954f0b34942f49d13e08513a9291b2c42b45f95213a2f4ab)
(k 8 29 0x13d0a68b30751424144ea2e909412a62422f91508e2f4484a996e05912526e4ec859524e48a83d93a54c5e9664a42b87916e22d110b31424887703a9524980ec2ba221e4972b42dc6511b1212cc8a92d1221ac299672aa4f4499532942340c78c68d92e0fa12e51c9a9152b48f1254a425c911374143587f13e598568f229a3b83295616614c5297e09f46cb58524b32523d88b14a1dc5b85715623ca10319662198224258851d390b3ae6928771554dc9a93d13d414589512361825b92d2829985e52d13745454d4112e4ec8b84ea5212e5f8488862ae828ada422ae4cc478c128446c928c11654545894118c2dd1134416717e9c9825e4b491b0fa2944e8910c09335048a94927245cb98b11e42195908d1cc4d49991b08a1b44894d2a21d44f89d14a2f4a096624d0d))
(br 167
(br 85
(k 5 17 0xe91531dc1d2608992224fcb395712227c5311b2dc4986322e25c68921)
(br 104
(k 4 9 0x4a44a4632b60be4948b8e627ec18aa9825acab843)
(br 139
(k 5 22 0x4a48d8ae13726a0f61a4c10d6464528d90dc9d9b30fe3068585b43701c299a317a24cb30e605c3b8b7)
(k 8 26 0x3c818c3ea365ac970f626e1ec409330318792664a49746c3995a0fa3642992d10a2f4c3a320fc0a62163195708892e4e49313a484ad0e61ac570468f625459a8e09291a5694d0464643288108627c3687b12e274969212221ccab8ee0f626e5995213a55ce908c9210862544e8851222a4ad0911ec9683b13e1dc8886b1823a4b716212e51c3b96b2ae1ec5b8ad13716e2cc6301b9664888d8ad4644e84947b0fe4b46089513e2dca90c14442cc4302ba8e1794a4771322dc4a50d0732742444e899102568b33a42a6929622361663d8b705296e15c2f891222304218972b458a425089285e48551c4686314d14a4b46c8e60429d23b9391b22a4d383f61c51c5b21648410d304909110be42ca58b110218cc18f64cd3714b24a2c49baae2424e8951322b6498b307489329a2bace1821b82b86325cbf))))
(k 8 25 0x59a42364a38770ad25c4854d059a365e82cc8da7a2144e8652ca29450aa64d4364b712141454d29137242a493904690526a4791b0ee1e45587f11612e319610d61574f4bf08f4e42cca1086608a4a6605697e9e9d21d2588305572e65ac888b113a4e490863236688608e92924e4319472b65dc3a54124215a3989b96616646851cb35642cc2352125c25c930932c42dd351414cc304234b345d0d068a426cc499334fc5cc2f46895b16217d5316517e2a44995a1264b94126611b25c8896645c5348ba7229aa38a08b13a519)))))
(br 71
(k 1 0 0x0)
(br 82
(br 147
(k 8 27 0x29a14d5acab2924196f0c10509062554d17e51c62aa622c18292aea0c7a9a51d5326e39892afe1829690528a12b4dca2a0e28e8680ad5ad532fe1a4968a30b22fc833161ad2912915914c548bf1b22843647355c4e82fea596f29e45c9494727ac18c50a11fc1dd5713a27c5f9494844848c94918a284838bf14927c6cab6252214ad8364ad2aa8c90d1222568389b9622d4a28e0a4228c5489d18a4985581fa0e514504c113a55ca98992924a454cd94ec15a948569253644e9194cc1942484113e26e4844096f284628628e62a45a94513a748e3)
(br 157
(k 8 33 0x26ea9977266594468a0a5645c14226e8d9b24fcce87121a2f5192ba252ab820d1925645c999775341a4990a9a525f857d1b22e4acab95d0e258945046caa90641c4588521a2fc8b8932564cc46981464b51292a4284266608b510214c365075844988c90a1b23e860a5255c4c860a7a2f454a5a2522a50513a0b49771b28d87f28456411ac285927e1f4bf8e0ad22e6cb9172ee8d9291b21b2564b49822323f860a924f48314f1ac1588694127a46435851d0d35e4ac9e9490fe304b122e3643f0a632e5dc6c9170a62149304ea9a5f8a913255d2110d09b835a50993464b720c365771192643f8a922e2751b17e16a83953141414a48b0a5255d8b11b041a924a52122e55c499071332a44c98a16215a6c92a038a364a50722e17c4e9661210a11a4770f24cc22c4a96e54c1dd2920a41ce9)
(k 7 22 0xc51694944e93712b414b291527a25618aa788524a167534aa9a518a45d9f0b26449e89d4a426649541434499491662d4504b1046ca1584ab86098a2fc598b6a9a4f43162cc5f29e3152516a0be5250d09690808d2dc0b8490da215731661ed2116a28c838bd1cc17e949210a317a6289f2a459412639a522429b92517a314e9)))
(k 8 30 0x4a4971061822984eafe272d39752b4358588c14343693d09d09b89720d532841fc631531cc4ec8888329613e4b8c51291fd0709707618c8386d0d620c4f8c126406c8f6ad8a926a56a660ee25c365530e227cad8a92664a8aa84dca989d444a094729659cbf97518220c868532b49986b25a46515083a7652c8a82b2b61bc4f9333440ab434948991522c48894105e68cc5aa63443f8970933141195529e4f44a8a10e618cad90755c4dc8393b1824843992d29e51c4b483a522224e868862a9ea293d1621263164b83b2b4465153a430455c8b818222979152a29421945888526a51d4f06964454d650be4643991512a59c52d0710727c41d3d1572d61244c96f2ca4ac54888aa6628285292a64650d0c50c5304315074e42f53311925a53c839d2518e3)))))))))))
(br 132
(br 130
(br 116
(k 7 30 0x39a66204a391514a62cbe94d29629a938a716a4ec59a3227425413abe97a5949da622669a96113b17a2d4428a127249d3f02458563c3f8b526a30ab2a862625582552714e5bca39152b628c998c51522d52d13f51426244ca58ee5bc9d8b322a4fd1116152429d731452fc54d3d)
(br 136
(br 139
(k 7 21 0x4c85711a17a6096d0b55245485aa7a2de2acc50811610ce4689311e1145197227a17214693a5627ac288f1ec11e3b8990b62444e83d99e2a44b8b305e1045dcbd2d21a4908fa2be1bc5187f2d22a49094d28a16c6288f09d20c5585c99e2cc44c478b30b26086914c1634c56166c3044b493972314bf)
(br 137
(k 7 21 0xd70f6091142c68a6a8a968489324ec6781222d8ab13a9f8674ac1044cac61834fc5fa4e2ca5986292e24e33d2912d12b49ca910a0fe1dc1063b9225cc9e8673041ae9681e4b917a9f95b2be14d2ba234ad97d2fd27173274a28850bf4a49daf618a2fcae94510a1e4409492c2275690990be49c4e8b32d41f42689518a514b7)
(k 8 28 0xa30913044a86097a25c9095113118225cc514165c56d4b0e619c4e93910a0af86f0f65189913e27e3f83719e146a58619821220c43f85098233e4689512d0bc28c5b05b05e4c846899635270ae24e13f1e4a319c14c488c3146284a72e45b8972420ee49c20c73131182124a107b2641eca716e0f6b08b5a42296948971210fa4fcab31442849ca311e05cc68b733a25c9093a2be153284730d74a4454ab0a32dc5389d0732041cc310332644f59109712a9c8c12f52b03f8a122a4a4478b713a1f4908cf2924f52b0b724e9f9452be5488a8508831262343c8469272643486b877204548910733152b197534a289d07710c2e4a709925c284850a333c314b71665a8248bb8b717949c3052112111c1fd3909916e5a84b94e9594d1669d85a8142bd93131a22c468b534e524b092950cad89d2be64c3993b14e304b907b12e629452e62ccbf)))
(br 62
(k 7 25 0xb902e52d174252519329883d1315142649d2aa132628488af14649d3d1172cc49d5b0b71728a83c99d22a1a88aae60a3264a50811422e49095218928c8b9150fe4cc59851a525cc9096f33456c529155d4102504a888f34e4fcaa94926a4ec85913266484b78a96149ea9aa18264bd2145f919)
(br 140
(k 6 30 0x2bc3094911624c9d92b14e27c3d8770a31d44b8d710a16435c5c91e5042649111a2a40b26b9172d4244b71a722e5585cace146184b89411222bc5493f04c92a5e93b19e938cd4e4528a1)
(br 96
(br 98
(k 6 16 0x2725189d82496f49d431434844b4b32e61722850b0a15549e84ad211cc2868b8d213949d530a127694896a662ce2dd13)
(br 181
(k 7 24 0x2ca4ecc394b22ea18b310623c4c5451314d44c50b0bf1644cc938972da5049f92956c50d152722765956110b145595211392c2c088b97a5cc28a252908810b21948a8675848b850af208f17aa1a621425f84853b17a45c4b9531dc99898a4e554285730774e4c0a5625242c850a50b642d3d)
(k 8 23 0x52857447ac258c8d1332cc518a28a5534584cd13a1322944c52d0fe28c2bc4c8a30bc488b891a08eb18b0aca2c69c88b9660f69589d93a32850c55a5a08a578a929a4e44f89d2fc12d27c651222749c91711623c5f87e2c2b98204a326a114948911560a349c9f1522746f02bc651434cc4e9732c661c5f92b44c34eb094111e4ad2d1465940ee89aee4e45b0bf1614b4b698528615e999352e61bc95a1610b51c13458d3f28e9598511752cbd95d28228ea69672a628a17a969312f645c54a261174ac4ad851522fd3b12b0a0ac29f97b2a652c2b8772ceb68514a0890a5ab79671465eca994b5d44c5351314cc5044c56155459490a4e14b4acb7985161484c3898a6a2169693f2ce54c2e45749149c2e493a6626a4c51312b28aaa895ae6a18939611612b64c5552260cc5eccf4a4a1)))
(br 66
(k 5 19 0x27a5bac25e42691519e2cc3485305596a4c8650f22a44e89599a524528bf)
(br 137
(k 4 9 0x3b8949421cc578792e6334958a9)
(k 8 29 0xb284b527614b926a2f4284142939726dc478d725224e6295f4c4a2894ac2262a389fa7a5243152114b22a2c2a3a161655840928aa568b85cae62cc4a53310b115166398af2f21943d95511e1dcb992905190b28e1dc5f2525c41492d428c954c45109222ab983095e12d28c9109922e598cf0951023d82d8af0ee478a496123424e4aa822669d97212724c579492762d43497e0ca4c42c8cf12e2fc349511022d49d0a705ca62939512761728b8b312b4a4a098a0d72e48b9273523145e862932544794e451c93917102484a88b311a20c3c8691221025a97317a528b092b093a5a04987f132a1a4e57c51d152e4a49172660654ad7d17a1cc2852932e172b982f8948f62cc4b8a511a62946272478410f26682f4a4a7211e5c89529a4ec28d732421042c8af1422fca905cd0b4acbe8af2764f4a28a512e11e4e5171852624844f8974a450c9d19e1228a8b096a1cc2854d152334b7))))))))
(br 140
(br 141
(br 108
(br 131
(k 6 14 0x478b1abe214a098f29e5353b14d66cb7857d3b4fc58c1fda722633cc78b949c63d870588e2214b098f29a4fd73)
(br 73
(k 5 12 0x226938bcabe08511e89b0e15cdd893906142678ab2565cc61cb3)
(br 91
(k 6 20 0x29c282a68aaa7e4c44fcb121a4d4578cf141244a10a545429cbd1852d24cc9d88d052a9e539312aa4d4c8915062142868af11e11a45886922142588a222a4ec67)
(k 8 25 0x2ce2ce9d9212664ac0787307b27e27e5289db4e938b391e2bc1bc9f07d53c0de2e52763c14e3e849c3b27d4b0468de2cc0fa5e24e16a2842383d9062c6a088d29cc78af0945342843392b27c4590b26a4ec4bc7f16623c578be1423a43896b0ce6785084688e6548a8911d24d4ba88b15e09c478b306925e29aa7991282538a214e1061bc7d27e23429cb50e927c3a43b19e2cc29da706f14e22c29e5287309e42c3f8b320c588a219b20c6706723c570c697131e5fd272564845354f08369c07d6b0ce42c9a93311e33c7714d2c25049a9512664acbf859a9e6142d53f31e33d7302353b24e4d4958b0a624fc6fcb529c29c8f0be14e4f98f19eb7874915262244388b113e52c198630ca1bc9988d14f20c1a94d11528c3985f17214e5948f19eaf849c7494a33c9a8af11e2e4ab))))
(br 94
(br 90
(k 7 25 0x13220e1dc8580f0ea1bc20ca12445185087616658ca50a149c2654d126154264cd04c9422cc731620655649f8252de10c298790a133c8a8ab0ee6b8204b793f0d20c4b3092334dc87f16e41c3a87927628c498754992964fc959592be5043a87927628c6512a674528ce2a42cc8a85327219c428a529c294e9)
(k 8 25 0x6bc9908516e2943b92716512a1d49c8af14a2265b94f25c67c8687a1323c847abe11e4d46f0b190a5595d244584a70b2ac2194ce8d79323a43a8a919a5085a42a8af0f21d49a9151242553914e2cc2449916219c74b1a14224e52a9a04a8992c43c8fa1a44ece91650fa509ad0ea22a548a58ab2bc2847312b1d22a4a511513212e4292720e1ec378ab2447f0b0aca4ac9f84b32a1949a91521a1549c9310f226a4c8b19d226a6684c94a2c4488535631224548596b25654c3b8cf048a5e4fd672be41c8f06512f59c239412a618ca78cd2621fc838cf14a4fc3796624e399462e663c509590b9ac6504cfb0e28289847a7616f54c7918757ca883c82ccb1aa60ec970f6272a88c8a1644c5457359c2cc7327e09792eb2879216a78c78b10d742c748ee0a52841dc7922a4e4428a92dd33))
(br 157
(k 8 38 0x83807d12a2b8b92c409ca541c978fe57c9986f0b92ac1fc9716720e264988b91422943892210a41c50857972938b39393342844c84795e254418570d2214a713519a2949f8a7484284234910b1264485690b110ca98490e629c5596e20e0ae489212a47485084fcc699514e4849126a4f48684aa625a4ba86b0ea22c294ba8f2106838731415345bd7111a4e4284a92dc328549022ac284b10a112e4c8348a630a5349a93d13569c9c82854d4fc3789721441ccf0cf12e498398b119c58c9e94d2aa154c69392b2272d386f1520b22423293233cb309308d264b90a73a4b5)
(br 178
(k 8 28 0x16e6b87114222a6153127a41c1323396f2622a4498952c4090a26a69063e88d0a114d4bca50854ac14e16a508909269789ca0eaf8544b54cc2d44c55f20e29d350b1142ac8a695f2a2484959330526549e8a88b1254408a714a2a4b0b0607d535711312664bc5184bb0a24c8387d22a5c4284a52b229c770b31ae1ad25d2f0e22dc0955f24e29c5085aa621ec838a51524884a8a708535cab13910a5348f0a109325c9389120e4f4599352722343986733c4ccaf0a509728c598549ae26a8385988120e6786bae210a338ab10713324c908a527235c5996226657a8209724425cd716e1664c83194e8582089784e1ec5347707b29c598cf15e23c2d45187d35c234598ce2ce4f49c93541c4d4a08a50f61dc47a665c8979670a1126484aa88b27a5a4a78a5266254a08732d4e9)
(k 8 32 0x3e9460469464a821334b088f16e27c868ab2844d5690951fc9c82845587119a9a932038a6a5c8eac083da9a31e408550b945463c851152c430ac0a420fe14e5794d294454a910b24425ce916a0d72c422a53cb14cc2c4b31d229c2bc24d152e459cb50479535a4af94226a678a5a0e0b74d40b1534a12d4b0849a729f89994a1264fc999520b54fc3b84294a1f44a8a722a2ccb894d1561ec4789f96224cc88a6a9e1ae5c8e91154e42c69ca0ea08a694114a29c748b30b133425cb519e9e835c5388d1621ecc993f2852b5cc2445884344c85ab1a57cd39795cc2d49996126233d4f2a216a398e918727ca111e19c6144f94e16e534a90398b534e54cca93927ab995f31e19cb90b949d2f)))))
(br 116
(k 7 21 0x950bd226478a920e4544cc9712213329a4f4a89310ca6c8a9294b083982d851a96408af2de48423d35266296938a9abe2a62a4cf0af20e2384f92e508428a11022a46f0528751322449c88f0de408bd2cc24e44c99aa6588b50978fa0fa9989e94a0a1294998470ae2dc4a94116227cb513324c17a1cca116c1cc8f1661624884b8de2bd0d05990a2d4398a92fc3645a88997a1cc578a527a474ab)
(br 131
(br 137
(k 8 27 0xd94c427e25ea79b25c4ac867a8e144285410c225a284288612a25053b0a13343353114703b4c4294b50c24c829c810f633c5b89313212f27e40959282508e213e61ac22825c4ae9592a25549e8932621ec4c8a516e3643c88d14e1f4508712449a85a95612d584a916f49c26a4fcab2c45045089934e3643642a4a117e9791713f51c2844f1271dc5353b2de4f44fc4fca13325d4339492769a81f5711652cec098b4b461c968ce89eb089789fa7609ea38bd8ee0811c4a10d949c4fc278f628e55a621261ec3996513245ca389799e27c9d9660a6b1a2d8672622fc9d897ae62ac5349dabe25e8b8b09511b256cb88b12be25e9893f292b189d850b76a383f8714d43511511a27e2389103a9422cc730914ec58c9f04d447254ba9652decd8ab23cb9)
(br 157
(k 8 24 0x20c122b289911e234548306bd94d2d22f4c6a5a52c428b72626c89792d11eb184b52f3342d4ab5849a8a092f0ee2843887d14a5f4b288f17a498244548935851d039ae64d43a89314116a60d3f093294318bf0932ac338b18b31732854b1731735249a963264264498d927e19c478bf5f4b9019c932e4598912c412a2d4b9085244c308510663cd794b12e1a46196349c59c364338910b529c5e895132534a092f20c5c85b0cfa6a4757311e4e41324a84191e25e564ba9c3306214a594212a24c4c97e14a4b84194e12a1325297a14223c910b5505630991b22e62947d13d2f4ca9391412d423c8d19e1b25f8b98e62c62d49c83fa9624cb92cc1222d48330c1225e8d92dd0d)
(k 8 25 0xa386ccc307714eb98c4b262452f16345c2e4470a125c1ac47a722725598712d5bc9e89f9734d423a5249eb0668c5f96349c09327e2396f2e4364bf12eb3847aaa0bd126294588b529e1989730e2449e84ba4e2ac4f51713d5bca093543425e364c29812e259cb2897a2e524a396f162408470fa5549e85e8ab4c425ea687d2ce4c4aa9832e2594b786c8690f62c6979830aa1f51728e56466a5a22e2c653498a5e29abf96f30629ab98989512e22ccb396f29ea08b98ee51c4c56d12f5244b53d0cab1645c9e96d2ea59427d7b04d6cca799f2829c97214627e2ca979472e441a6a0ab62c97a4e33629a6c8b1aca5c4a89551654d45654f3021622f4b1a2e2c62c46c8812a25854927a504595270d0ac6654df9670e65bc5c9491b21dcdb97f29e6cc559713065557305997a9ca1aa589a833d410b34c4ac98d292544bda5e69cbe96f1634fc1b2b1a8e4f453cab23a1069389392624ec58c309323d6b)))
(br 85
(k 5 18 0x147096a7e33c419464ec428bd11e64ca58a713111e2151716e9c85ea2616e8a8a5)
(br 151
(br 134
(k 8 25 0x4885096e12a11e2dc4893214608ac68750b72d44888f2842448a90a0a3245392f413228c9119e51c2f4670f627c498a5099284468610e25ec2b9660a151cc308a8852823e84c94a5384c44896a6b82a6c797a4cc4293b32235c9085e9226052706b90a29ab384d1161c4508611151e42f53122e0faad85091a1392153b059cb995b58c998650a622c3b8931422348f2541ae4c96a22a6189896e1425296207b28cb19952764d43a93111e2348a8bd13e142598550b12ba284989612442ccb514f29649c9d99516e454259350aa2d4a73642c4bf117075534c38992822fcb994913133c5ccb52760f65985f94a16633ca09150f62445f94b0a74ec5a8a5234b9)
(br 92
(k 8 21 0xce4987525a51cb985709335c5391727652429a5f99e0952622d4931b22fc244a72164ec8babe25a5285a9661b2a586b85196633c4788bb0e4fc4cc9fabe2945f89f0b329c1bc572840a2988a5276234678bf1dc152478992962cc19a4c86312222c4689a91e2a44084514b2544f8a517e508204a322e3b8f614229c14e3c95f0be5946b92d2921265091e12a9386509389528499131135284750672fc1d409c339325a833c6712623c29ca10ae598479274ec5b)
(br 95
(k 1 0 0x0)
(br 169
(k 8 30 0x3e9464b4b08853165e43981f439932598772f42649111a0950fe33cac87527624c732d43084c8e213205f0ee3991d19e194598a71225a87b07336436439aea4d4a10106598a310a544810de4d416a598a34c43c8510f62844687d14e25c9935c2ccb386b94229c2847d05a0eca9033932284cd0a517a588570bd05993509a1bc518a90ca5e94d19e12c9d92d1269c85493230c3a85e8fa1dc1869c8d71e42c49a99a1324e45187126a5944289129c5949d92d3025846791a1225ec999420ce1dc9f16712e27cd905e9ae3991e1870734fccf9422a43d8cf0ae4ccb384fc7335c2d4710bd45411e4c8a33345889512e29cb7)
(k 7 22 0x131132364284418284972443b97b23c19d4707527c0ee4b84b8379668b85728e5a858cb51221dc4c94e0b50ce144538970ee5cc4987b0e25d48e90228c8a9ae12a5b8488b530c2dc254a112e66833ccd22a30c5996512245c5a91a11725651c4a93229c6c89129406a599150f62944545912a234a9)))))
(k 8 30 0x13f28e45c2545f8a70ee24c2160aa3d90d22e1443c9730d64a9490951d44684f99e0f65384b4b51c424c9d91e10b4b5150932cc2d4772e42449d8d21322ccb387717e29c3c94122e4348504a8b92aa504b3aa6664be96116145c3a96f10a1642b88f0f65484895e08b8f24c8d711512a5994114e1328682c8de0b342c9592712a134b50b51945497a07b23c4ec5e97316a868bf12a22e9595b0952e42653f22a0bd2645aa1658842c3989da4e4c84ca2e0e23485905122e33c9397d1e4598971171724c4578b317a20c2b8b52c43294110a668244b991e5945786725a4ec8b8a914633c538cd29a2d423c732dd390b9aa65a513))))))
(br 150
(br 116
(k 8 28 0xa395616e1bc6787b13251c9d92f24e274509224c49e83f97a1dc4b8454b516141c4c93d0ee28c3f9210fa348408a136417c11d0719e4549885327a0fe5a8771cc2265e86c885284aa93d1135ec9d8730ee51c8f09117a204b307320e45427c8109d49cc109fa2650c538b30f6304a59612a6244a393b25e49cc504f95616541c23c971662d43985596e53cbd87744c5cd3b29648425d770c5474a3a8a2222225493112e3044bd1528e28a9097e0ab44c2cc9711e2a49d93d17e5781d4970be22ca187711d2bc9d94516e53d33)
(br 98
(br 92
(k 8 25 0x41c9112712725ec29330c66244781ed4b28a4cd172ea44c9d854a52234a10a129427c1bc8b91a42ca287b18961445d352522164cc9918516c0b64c90b6e4244a30b22a4c102f05189a4a9b90fa16418899182182b898d28a1551116107f28a4cc858a51522261464795313e6093b28445c98a4e4a42a4ad82507a1bcb88990624c43e8554443309304d3053904a4cd12216c9d9422951d04f95349c4684789f44c6751d11d58c49883ac22c68b85491d11e255110889310cc5508e94141d392ac2be16cc12ba5144985912a144528ce13e1fc4793308e24c378cd2cc41c2856528a12a88848a7a5a442c99091504445550a3524062888770ca4f44a8592922968b88ea56146a09692664ed61093132a9819d072229c82541321891ab89412922840c4912721943a9854c4b513925e2e2574c094133a5d43089511e22e49d31075284b494541c79)
(br 85
(k 8 23 0x4b8663042641828889510a2f4331268393f060a0ec28c2a8631a20c4a84f8fa0dc4ac5728e548548c129451c528972522a439a420b7a0e899475141f479111584304305072c28b82de9592741ca4893a8658450d2128e45c1cd1311e508428429525ec5296910711ead9632a614aa194917b2c6b087922e25c90a3a05f2d24844ba2252cbd97505f49c549ae0ca35c4f9310b225c3c8a705f2dc3b9172d42a4a08792c654ca392915349c4794322e25d39)
(br 90
(k 4 13 0x49c5b8bf0ee51c8592b2ea3989726212283939)
(br 156
(k 5 16 0x9a89391122e6086090a24c538bd12a11e3c92907524423db909925c8e8a9)
(br 71
(k 7 22 0x12b0fa59c9993b16558c28d872fa44ca99821423051116117c1cc444b099b2850709da0e42c909330a14444705cd5f15f1268b94248488a8a0f611a608a3121444a985ba7e2f45491d0ce17c6f04294254c790609424186088b89a6e4b3097aca4ac88848a0e1dc9717b22628c419532225842853f2424cc27d431664f529)
(k 8 28 0x1c4a114a5a444c7b1072444185992e52c298c284894251cc116f27e90860b721523387905098d28e4f4b192753c3e87f0f64fc5984d1062349a9491292c22445184889a6091d038b0a3043d87d10a2fcb88b30b24ac4694b2c6838a28ce26224e608c2a0e574b887d10614641c8d0ce0c4b2a862f428620e9ab0a164338bd0aa4c82fc50ca310620e4b8472e2c29492623c8ca1425bc8996e25626a8392117a2a628483a222763f84ad112424fc28d0b0bd4bc89aee182388838ca1423c88e8774a44c45e97135c598c292920e4c82dd452223386b8de20e5484a50751c41c21428463292a28932424cc3b8672ee5f829297aa64c4838bf49c73))))))
(br 92
(br 95
(k 8 31 0x132554a29350ca4ec5a85851107b36429c3705f16c9a8652ce5a42221a8532d442c4328a4ed4306358c0a95145516129a328898fe16c0f25092a17b44cb19320a686a8996a0950b4318861322a453a722ac19cc393e8384f93a09913e898a913a0aa888ab0ee22c9c99e04a9421425aa0e1bc6785a8ce27c4c5390ee2bc5589d1cc04ca4e45c9a88e184ad92b15e3d85323a27cb190b16a0650f683a5e2722222845a9324ec270730f216c5d07f1c42545728a13c2848d13a1dc9302847116a18d0714e1ac1b89f0b51cc18d450990fc4e9690ce1dca51c622a9983282794128651c93929284554b09411021ec1954522c5583f0ee0fe388524558ca6c88ba1614aa69110652bc1945b07f1c61cc1a92b15e0cac693308216438a2a0e2294a907327c58d3908b274c1)
(br 90
(k 8 26 0x98902152488c313e27428698895a2a17c4c49f1172cc5293222245c7189d0f2244a085d14e4c4a112f24c336899172162841c94b2e660c4894f08e25e938d759c4f547040a623b8938a109511c186939152be53c7713a1566b88893224e4f9610a11ae9783f94a25e998409662c652d1714b28e45d0b13129ca309f14a1649e81fc4fb0e6ec258ca14c144950951749d82547730c2b8518be22c5044f8952ac2845189e0ee488da91a1871dc9308b274066388951261a84748993d2861642990222c5588d13e15c2d94e33c31e2222f2a589561d4d19b15c445bf26a474b78a599e296958c1a7e16152c889134bc52d4714b45c2cd3b13b1150a758c9da865bc1789ea7e046958b198614e1a9172ceaf8ce1132044884f1164444c47f0be13ea18599264d413ca126507)
(br 85
(k 8 25 0x3b94618227c4545e51112a06c9e82393e51888afa1324688b0950d94443519e22271a4e0ae51d9314724e9d83bac2077305130d70c14ac8f0408a327e9394d2824546788f4e41163e8b092603a9820b6328421744443507a1543c8531264685713213b174bd87523c0ea8aa7211a22a608a323a585650990fa1c491141272a684697b23a28c950a30fa44c7188f27d0708e88d2c654c458fe33c6c8532d2282518951325281f85b0ee5a4a284c9072346c83e91e1945294e28a4ec41cc1132534a392729628d17)
(br 70
(br 131
(k 8 22 0x52c11d632e61e4548910191d4478a58e214a2a8990a5ac21c4525792622a5150cf1170ee18ca711527c47abe1822656907f4d44f44556125407c478a38ce7544449527649d8f0a922a4d44a87714e30d390bd94f0663f84719e44cb487107327c478932cc194988c1282226b08c4961474488b7a564449e81551752d4507512a4544ed310755c4b794714f33c455271156541d49d87d2d25c4a39655e41d49ea8a2c233c9da3a23a455490711829a8b60cf16c4c4508ca4743c88a8e2674888329222949d)
(k 7 18 0x57c44ccf5849da5e266454a393b45c45d3105b53c4bd2705b11c45d4b14a38c9589791512f27a8b893897a2e898c39352669582644d2cc45c9a95e1c6a388b9274e425e898b622e1023785b13e5d4a193515e4e50b30419e4ec8f1225c4455611824ad731614744f4b7893a7e53c898c682ab624541dd7b09942c0c4d7554555171710551f460a8a2c24f44f5454bc5148a971166284b0aca1b22a49391725511))
(k 8 27 0x2ba04cca31ec9fa9e57c57d3115e27c4c92a25ea48518c1194132a498922650445c1a9829a83047723c45c17c3aa223652b1611552c20ee35d1115e27c9504fc951ec8f2564ecaf8b08e252425452d274c425e4a93229260812a3d8ee524b49131322cd7511d4d5430811522569a85112f4a498911282a2833cbc9454bc4f8772944449594938c5141d57515f14a52c30a60cd296f66cb18cf06608166d1307552c8b82da56c38c39412225156508eaca66ac22be988a49751225a42d92912a256b2baa14a2be989752ca29232b7608f25449854a8a5249d14529258c4a8e327650ca392b1754745151129661573145296475351170c28ea1dc4f8810ba3d95f0910fe4782a4b193b28e4ac7f22e10c3987711e22c188791223899d0fa15d244c11814d419e3a93a29e50c3c8d928e4fcd8969292624ce87d28a8e8b0a2214ab28cd5e507)))))
(br 80
(br 113
(k 5 15 0xd22445288f0e24449594d1524c457921266474474b7)
(br 176
(br 96
(k 7 21 0x3a921143155704478a9216264a08aab565241dd2161448422e66c9f8ea55457d2b282c294614ab48cd14511755445d0723411e4baa60772aa28a51a2e20e94953274274a192f29a5644c88d28a54ca08a959445cab08f16e252838c2a2e2fc3b90a2964cc56c9794f58cb993f2be4ec4bc9089f1522f51307517cba88995654ca08830ab294a688990711e28c0e8a90ba2752906530a428b2929334cf)
(br 84
(k 5 25 0x17e8889f17a4acb38a72d4598a32043d89126635c678612a62dc4689d2522ac47895)
(br 108
(k 6 15 0x14a22e23c48a0e514c68b715616345ca30814a419b41d2924217c669532664fd8509fa0eaa8a18b742c14a408a34ac1dcaf)
(k 8 37 0x2dd3b17a504b512133c988b1829658c3f8d251a0e4c49d96f1ae5342ba2e4fca980e6838a31832cc6789713e5345b8c30be2445e8aaa8a5a84084e96e9d8d712f54d1109d28a3d84093219b24412251a2e4781225a91d4bd330620ea28a4e87a13f41c9790a23a10247408c930fe35c4c8850be23ca68312621eca08c327e244a32a6328445070be5344284750714e6188896e16e909330f635c4c88f50c578518c2a8a3084fd852ac0d41a423c9113a264398979ae4a9a919e94830c4989f2b2534b495338245c0e9412ea484a48bd36a5a89903b96a2752f26633c41cb70b75143d8572522ac4781a48113a24499943292514478cf2ba4843d8ca6941cc4d44c19420e554b51cc948c48c2514d28851565288d1651074a425eba96514d554a99330ee4846ba2650400a9095528c4a483a3a0bda0e3f9ab2b664caf94f2964fc5a9212de4c4a693317344d3b0cf4accd0b71854448b8a51114bd0b))))
(br 152
(k 8 27 0x6244797a4cc8b83da261bcbe8912ba48420e28632885907226c497a52ccc83529231290a8a242d288391a17d624b50b50b528c7108d264ce820ec294f22e52d4533a1643e9ad256574b283544441c6095d107535551070c10fa1c41a93a2344c85e91e5b8a989d3340ea1fd0716e12e3b92b081634489a511a5543884e9072d449c8894612245c65038907444478e64a88888d2fc304a994a0c144c4084aa8251c28d2722e2643884c94a2224689f2425583288f13217e3988d11741cd9)
(k 8 30 0x2f647a0e117304949891b21823d87317b1744c93314328c4a9991430d944c8593b26647591362aa8478c11074d4b7113252484a08aa93a28d4d05b87f4d485107182528429072a417725260b0a13e5dc6190b23aa492110a2a4a094d5142dc0d2838b7514b5083a6a20ea2975132294a097a0279821eca917e6b42292b11e5742dc954442922d45e9895bc4c9412424a48101dc32a4e644a5947276608aa8c150c5b92b3262564789f91142c99aa61461274d4651ae2dc178a990223c2090717e57cbc94716a42ca092127e45ca5a5e14a304c28a30b527423d0718d5148e8bf1454ad7d04acc294b5bcc193b2f658c9f883a4e484a389f2524444455314350449d4d30449c304332f44085ba3a254ab))))
(br 84
(k 5 20 0x97840a0e3e971122484949112aa2cc5385e91e1c43c94d27258435c1fc732d44e8e3)
(br 74
(k 8 29 0x2f53d2865043c9311322765344f97714e4cc8b94123a4c49c84c8732221dd5313b4bc4f4651612143c8d718622cb504f85714e5a8772821842185112e214578bd2ac2ac18428c8b8e26694117a1444291e12e948b708392913e42c3d9b24bca08510e22dca508882dd2f2229e87531a4cc3d89f25ca18838b54e43c8d90e2194aa87305712e16e4ec2296a3645195622c26838a3a294910349172ce15c329410c24748593325e4e4458850e6b08aaa525f85598715e49c3288125e2cc4187b1464e8e3)
(k 8 32 0x6525c16128c8d0a33349d87716e08d41cd92865349091123c1e89313e1323085f1861e42a89109126211c41c2345e93522a484a3304a487113226ab785ba662bc4989f19a1174bc28d071452f44c56f2cc5149a955122205430b291ea682a8f23e83644c48d15e4c88a97a4e49a88528a5385382764694d1866143e8811c4419272d2244b29824449094517a4e8ba9114a40b6252454c105e2569097922e5544687129a2a64c84513e4743c92713a3e8d90e65586c94a20e0746194d0f22ac888d91021ccb5091032932989ae38c4a4a28268970948fa8394a14a4e91513e36427452932286ba84526a1544a4851454bc4546c92f0f6574909291c6134b08854449c87909d2d4bf)))))))
(br 95
(br 160
(k 8 26 0x14b2225448a91d2d2bb97b2c64fc0fa13e5ca22194508e30888711148d14a2f65a49f93b1c64a8a69112144ed6349c50d2928a43452c9fac2113584b78cf2be5ac9f997276535330b959c49c49d434e41dc529332c61829394d16659c3649d9154a44985296225449c9d8933143055f4bc44c14a868712524c46293f22a9796f2222bc4fd670a1364719272724b84fc319722cca296a2e2187172554a12ce315450ee8584c4b51b229a3d8c529c2044a8a693f0b659c19c2dac624c5288e93e5c83896f09d8b91c4608632beb088526a53444c6794d26a98942152085364a11829484a93d1112565c93552c5943645892a5245088d13b58c388c126a1725288505d2d4aaa4e050ae694849a766284ac8eade56c9d9870a18cf0c64e47f49c5a51315f4fc44d452ac2c45088a98286a0e10d4bcb0931276444e9)
(br 170
(br 116
(k 5 16 0x53a765ec4f9652b2434a594f2be2d49c94d28e16a88935)
(br 131
(k 7 27 0xa128a9593926a4342f8970e2608831451342d91d12a4a43049f1291112a47b07b1e4444810a2b0e49849886a8a5883f85b19c284c389489e594a691123a584b68830a619c8a8550652c4d90949b25249f93d2ca45c9d93926a4ac98911156274548c10d927c5896126423a45c2e93524e5094311a2c44994521a3646296a2620a52842d94313e444c11061e49e8a91262623e89e8a12c46c8b0a3a0e29c9271324d4365290539b23d8a293b31469)
(br 90
(k 4 9 0x22650c339170b949c50ca718a51511)
(k 8 30 0x24e5c962162579290ab12e14a234454ab0e613c4b95e09e9d81cd33274b083e89f4a45843da621a4534528c692927e5754306a0ca25d3500324e5cc9898d5ac50c9d07e508525332764a54516307f50c719131061cc9ea5609913aa18b90ce5bc9f82754344c4ad772ce27c4b9752625845b04e9729c9821635acb98670f62cc9a91523a20c939130a150ca685f0e61423f9a70691f41f4b127a254498e208d13a294c11425481568b87724e226949821cc3c89331450c999291792c627d2729a59cd911527653c8697b1614cc4cd4d18a65cb5967272c9857a161152263f8830be1cc228b323a27c548e312e1e43487112b21625c9d93d1826c854a525a42348ea8a2c41725dc4f8a722e4ec8ea865cc398949062cc1ec9d833a564a5130554f485969117226a28fa0fa2bc3484c5152c48e92b2740e6629420959324548b97215cb98830a11cc8e8a71565a44b8b31894a4388a91293147189d25511))))
(br 165
(br 116
(k 5 14 0x2922ee868a70aa5649c93b29e4f49a94320e2868893f)
(br 131
(k 7 23 0x284599392c6108508e65ec5aa92534629470b1594988398538b50e22545528e5bcb083e8a12cc1f483364524869272e2544548552722546291556410a1093d0aa528428c50ec2e53f12f0d95357308b963524988c52e62146c8d210d20c558a726a514979471664e4348a118a62c5c93f2e64c4b0a7614233e10cb90b52c4284c11692ac1cd270b512a6c89ca8a31511)
(br 136
(k 6 19 0x17711753c9896f13142c45caf1392cc06e8ba5e4fcb9845ca4a2a5a4a692114225e9890b18a53859b2e19c544458c51424b84b92f17c4bd3b0b9a5e3984a4b2894ae24ac41a865f439a4e14349ce3)
(k 8 31 0x868b926a58494915076294348938165331565ac45c2e52b24ea187328e242b98b312b38ca11434a4a6842a7a26a8a8574a10975253116114328a8b95e2c61424a4212de19c9e9312765fc909330e30a10ee4544bd6507610a4e2925296712e51c1dca3ae622eb0850890ae62c89d9932bc1dca6897a7629aa38aa8685093b2ce58c2849a93b2c6a49610ee1332851702151c45c5509224e528389614f4275310a142c4f49496d2e42664bd0d2621dd1507328e4bd2b0f4286525170a490a939731492bc85ae2608958850aa534939470854f48a8b10f229ca913b2541421a455855a5649c719290e624e9d9826288b89d0d25a83e89785085512e4d50d08d1ccb086908d2564a4b907327c0a68b956608b512a6c88689d9721e49484542491a214af18a2d539))))
(br 116
(k 4 7 0x12f48424d072de1dca3911)
(br 131
(k 8 25 0x4082d4888850fa9f8c50d2899691615aca288a8c595d66c2e57127aa185752f27a4acac8c51425bca4ac628a5585c89594e20c5594551c2e61a45d226948a385ca5e4f897aee2924fc95833ade4a43194d1cc2225ca7227e2de9e95128a534bb939326ad8538988ca14e5c84f34664cb984c52f29a294a8a2a1acb38c51425bc44d113065ac5593928ebd84f413cb944c4b9a73165d49c94528658c295294ec5bc5bd65276214b59732b661c9792b22a9a84bd8711625d17)
(k 8 27 0xb90388772561cd2f0ce4a42849da8e14a114958630e62acba8b90a651c7d2ce2264cc409290a620c9ea2e06514aa695e25e2a8508772662bc9da6a454c108b8974bcd905fc99929284c122a4285c96a11312f5cca498238cc51652662e4d39731b261c8a9451562bc27d63113266514a496522a3b92f2ee38cb393f50c24c9512b22e17257a7222e22e4bd1316b27644d6f08e18a339974442225c897099364a796315e4e45485348a8e25a89f14a38ca7))))))
(br 90
(br 160
(br 113
(k 5 27 0x65270be2cc9a8c512a60ca312e27c5288d09219c958792e24349c8ab0c612e9d85ba262448a921)
(br 116
(k 4 6 0xbd14b41c2553f16e4cc28497)
(br 91
(k 8 25 0xb69310a14ac8e92111a22c1dc4d49892b20c548850a210a678508732f40771a44292112e50a223344c48a8cf35c1dc5e9315b44588d0770ec0ee5291527e25c57d071631446784c5632f41c4b18572e233c2f0988cf14eb0ada1066b90b2424885bd5522a294b99210a2534b88852da58a3626241c4449f92225cb898a27612e1443b871244a688d13e28c539212be35c528cf1529e88a907262558399b2156a481f8a194d41c98862a262623185b22a12e6785087629a538ab1ae0a129a3b8852f50d)
(br 134
(k 6 16 0x1dd1b22a474a18a730244c9d96729203ba3627c91091474a489d94226a2d89da6251c97a0e12260cb88cf2865249d9674cc1565249892f41ca29131265c8588bd19c484c3)
(br 162
(k 7 21 0x12e27619e2f46c9532b64ec52a564cca10a644c1226294e2e43384ed6118a4cc314b0915266c295b2cca38959075541025089726a20c2f9710b26fcd48ab2de22c62a6226a28cb794b26642d6718518a222518b12aa4c4468ab27219c5c96f2b22f4d7)
(br 131
(k 8 30 0x594af94d0af9425a4939352c627c4685316624c0fcd91462bea692b27213e548af9228d8aaada12a9e9490a512630c2996f2361dc28817c6714a07e1dc6c902284518a70a24fc9ca9a24429c8d13d2c652d3b0a5a9a5985493b22615c5289128e2347f2e41c42042182c92622c1dca109514458a9a0ce0be498191461e44689104e22c5092b09e4fc28abe0eeb7838906172534a712e2e82cc4985324e61c9f2de1a45287714220c284a30711025485c9226785090a2220934ed1b3142be8d8511864d48a8a92763143649d8972de2951d1275241dc7116224442ae20988e24889d98a1dca483149326257ca395b07e16c8994b1134449f93b0b25bcb914a2c4ab1132364c45294926a2acbd)
(br 46
(k 7 19 0x33452ca128c338911162620a346ca11612146284a9721464f84a8ce2f897ace08520c5588d11615c4989f10c24ea1a8e146334a70a30a31ae5c49d86f11a2ac5893d17a8d869126364338c525c12e8887714e59ca18bd4e425515)
(br 81
(k 8 25 0xb089727a25e28644458a9a9891d1272e22152b30e2569f897ace4cc9090b0a103f92e329110f22149e81449724e4a8238932c62343c88527a286a788629a2f5871522424c53f0b919c2a48346c1fca50b92cc50c50a8e1021612849e8a92f45c94e06692e8d99e1020772e49511a2144b8832ac24e4085f10625c29a50a36142a995f19e2be5848e92127a4bc8d8cf4442e4ab0852c4469ae2c213f2e4b08cf286455554e409746c16ccf16617ca109e2864442f9151664d49990b54c3c87314a27c4693d1312c4418ab2721425c8e21660f29888311a25cc5)
(k 8 30 0x2d60832845489f2268d92f2865349093d12a2cc534a722a0e64bc8a833ca12a64449a8b0a264545994d28629c588d92e224c5853b1611ae1cc4186922a2a44992a2f429a4aa7a8d949214284162409ae29c3c88d1861cc48a622561dc5389f2e419729c39a2210a2e42c9710ca2f4d70a93146700a238a9a0b43185c99e454628bd445270588459722442b89589e4ecbb89701d29c418e25b42c93d0ca3145295612b5548e9152b64bcb69434e4b3947)))))))))
(br 165
(br 116
(k 5 14 0x24e25c4a82446c94e314588a12e625d1b17244429d072660a72364cc852222e515)
(br 131
(k 8 24 0x29a8d8b185dc489454445953520d6f1734ec5dc508a251c4452f0d92924451509fa9a4d49d949256444d185349c10629d2b23649c9d8aa22a0e69389da36548154832565549e8c52761064aa2e2624449a846ca71561425ba7e21a2a8c531656c298b910c58c4a8ce09d1222ad111722de2982aa9a53ca2895a2e49c3650d041a562ad731652e68d897843314434b28551729aa860672e409150cb91dc4b8b714e214868b128e3643b08d86925e4443a8a528a419490be204538ab0854343297a19e0ea8d8811322c26693d0a128a6c89f0a1434434c511b2a45584f85f0e614227c772e42848d8d91725384a91a09d1a48b9620ee5294621a236678bd14a236468a4a6211a8888893e26229845c97264594671432c60a91c51521a979661421569a83fa7613c338488ae25c5b89f2be51ce3)
(br 91
(k 7 24 0xe2131254bd0954446187329e5cc2c96511113146ca113148427e2fa9201a52b20c31a362ac868cd25c444868712be53c619491b25143994724229d3d055a3625cc509725e9d895a66142858628a91225345e8a10a14fc4585494e14e6c898a7614f18a54c618734c44c45342c4553312e2886c89729e8b84cc770e60bc2853127e45429d4d1564f44e8532942365099e09146ce3)
(br 81
(k 8 25 0xb312b2aa42c39947266534939431612cc29a1cc859556049a945236988c328449c6b8a74342425152f21a5acb39150752cc1cc6ba2e29c859532e2a48ab0d914217c8592b23612f284b32e6274b90508d71322a49f8cf4bcb891529a2ca42d4315642850ca138c1c446d0d4f403b94240a6220c584970be19c5491714a4544ad4905f14ea193d11b21a5997110a5e842c5e9470ce4cdc52be2acb091713126a8d9710a15948a8a903b89f46c9791712e6c8719712149e92a1494fc4c4718afa36509171666287191712a59462a720b90951dd151061725984a94e0954c4a109f24ea689398a0a71445985f2569f83b92e2626781dd3130d11)
(k 8 25 0x9515229e4aca10f25c45882844f8e21142e4cf0be14e2993d071142548b108b9062cc9705992a284a28b9244234c50711312869594527642c62ae218a908c309895917231428a5633cba8a924253ca6a4e888b98ab16235c8b8a714a8685392719e5848b88313a2a49092f12e0e24a8c5604234428b310622ca292126a0e69896725e19452840942434a38973641660ca4b8a546c5397a33a6d42697d2a633ccb88bb264ec858c52e653cb58b3242256979751625149e8975244d4c08bd24e51c8b97529259446d2b13155435c5322a08d21654c599724c4a689892e8886b832a622cc4b897a9e19c8a8535b44848d897222b98a991713e584b38b328e1066b92a0ca5cc6c9471ae2f4a49214f417a418852764444ba720de2366b8a129e5cc9d897115244529431728689794712f49c5593b12e16c88831a2e1429598a1424ec939c64c88b92712e29e584a6955286254988ca5cc7191527a4ad33)))))
(br 116
(k 4 9 0x25d1b21a2a65291320e45458911)
(br 91
(k 8 28 0x38ae204fd2b1634c4491465a51b12b22e8990b29a41c2ac572544ad1d18609923a1dc5889725630c52892163254538ae534265714ec5c43b041d112549d07714e2c86b8ab16c4ec730989ae29d4928a14e868e30b7a0e25c45c41c4c93f2c69a8352e626a2890b0970ee4ed111071e51b1354741bcd7186236678c28e6294594b9b32256a284ca9223a8689a8cf12e236b993b2929982651b38c1e444c3990b20c8b89d18638c4ba9a5088d8a108335c8e9332a42943a88b2224f45589711a1a4d9)
(br 131
(k 7 21 0x71846c9919a274a10931dc2850d0e314c12a4c9b223a46cb30a30e62ad1109513e5485092b0ee6784c4950ee204868e313a3385093b18a5381b234a36514bc93d15638c8694d2c429ca506730c49c9109e8991064353b0992cc12e8d92227c528c30692c45484753b28e57c8990d2ca2c4b7895a2e53423658a6a2643064c4ba94d2051114d30c4f94213a2c4618730a1534468d91322a4ba93913b2cd490950be55827d1b31471)
(br 81
(k 8 28 0x50a4e314b98b328a38caf93514e26a14eaf9531734fc528b32d226aa19671c6286a7850ab22e6a68a6a2a51414e98a7a142544c546c5449fa92256ba89ea8e06ca628da162861aeb298f302454a494724e3653311b29ab081fc2c6508b32d24b8cf1ae4f4628a51562e4cc95b29a455652928b845c85a562549e8e32c22c4b9a7224e54c3498313a1dcc393d0951431623babe1ae8b84a92e1ae4180e66b9314aca105f13e2e4a28970e42744199e23659825d2b27262845d2b27e2784fd8324e4e4b494d28a4f4a18b353c286bba161312844b8692864e49e87922a3645489d29c49cc344446d0d)
(k 8 26 0x2f95625c268530d222c4f827846c9713e50c6ba5650895a7a26235c9109d942538558621225983995213f2a4c50951424e89898624e284458228ee19c44d170a129c5988d13a5c8a188d12225c4e915091255710489170d22c4a6a221949993504ac330e32c45f0d245c4688ba16b280c49a9ae2788dace1ae5fc938a1286c781a5174ec2cc9f8e30ca4cc9a96727649c6701a895a223fa2a29446c4686933c19e8893e1534ad730a10651c62941c8910e20e2959732724f48897122a8d89d1564b9472642e4298d713109885e106318c528633c248b594225d2b0b947459a22194a28e35242e44093d2166644189726a24e4ecb495b16642c9893529a2ac49c731724a93329216450850ace194a294736416c2c4930972850d)))))))
(br 85
(br 165
(br 131
(k 7 26 0xbc850d5f4acb497729a4ecb28a526a0e31224f4ad83b9464acc588697a5f45fd695dcb58970e366c50c9f09f444aa84887e33d27111514a38aa96d14e524959112763145ea2e1420fe6089913e2c49e8609721724a8c50b90a15e4a68e609167c7103faca1d42a85f2a2214a68b127225c5293d0e61526283f97233c4f9468d8515111465a4428bd16220c74a2a12720c5554327a62c39871a764e4af97328e45d7b)
(br 113
(k 6 23 0xee24e3f85f2be4fc9d88507e1695248a8952aa53c4c93f27a57c98929294a292112227cc98972d65849c8b7)
(br 141
(k 8 28 0x2445085f13e98817c414446791710a25c8a8a50a52a45384b8a10bc578518b122a33c771d210a24e0ee4194224e8886293b45c5e89115e0a149c57a1a0b74ec9c93d2524c56112e3a4c107314f2949f8cf22a54c9889392a2bc8b852a7a3a4d904f4a322e08c18c771ae2bd430e654c9d9720a2aaa58c9c98a5bc4a96915e204488a929a2f46c8908954345885192e29a4fd9714f3a45dcb909735c35ccf22a0d7485615cc45467ca518a1f44f86292e33c314a909f17c1f4b119f14a4544d49d2ba204428bd1154444889727a6083b8a30772544c89114e33cb993f2e43145c9592aa17c9894126a60ca997351418aa0911262908c092119e4fca18970866ba56172095a2a93a22294418a91d23142e4c10a75cc21460a761d2314bd0748ee578628b94fc1165cc9d97254c2b8851063a45389d5143152109935c53)
(k 8 29 0xaf49cb789929a5c9532420ee564a68a50be514cb9532821829889919e5088a92a2926b849d0d14a454a093d18a35c8512e29ca3860a7e1491414fc9899353c8a96f28a54c9ea220a991127c41a4e5046289714e4fc6b9474a44f4b71d226a9c97313d1724e4cc97d2e6282949532fe2523145097f2ea25c8b94600362c49c98893a2a5195f07e56cb793f0c564c678b192e1225b862afe8882be629296c49a88522a0ee5c8d914a45c7303645e93d45c2f98225c9891551449c49d1148418a9c8b735ca3a5628e1634ac8d14f50c9c85f15e66c9495309735c4f9692825349893f5844453b))))
(br 189
(k 5 13 0x182314718a517a194538a112a21435a3b93f2c635c23a3b84327e58c71a22194a393d19e51939)
(br 141
(br 144
(k 5 14 0x9709eaee08a3985f304408a914e2bc488b10c1434748d7)
(br 56
(k 6 26 0x51a0e629261243e8cf1061bc6088b0c127c2b93b07d23c888b711a14a15c479112443044890a25c214a712a12e748c68c12c411e518b70de25c6787721a0fcd7)
(k 8 31 0x508851221225e867ac62c49e8af1b7146204419132225a49e84f2a624c588af0bc2a4488852548a89da620c5073114b796921a19ea78518f25b881126146548b165c2446292e3a4244b48a30c541c8f042a9e4ecb7895534142a793b2e425c4c56f19e6b85ccb5a0e3f8534a125625c4894e27a53429a479872de838868c52144eca68cf1042dd6312b57c2caaf8a13565acc793d2e651883a8a35c51453454c456349e9132762154f14f28a5bcaf5dc57c1723e85ca9a4ec5e8a505e27c9ca0e142628519521465b8af9312224e4628a331e60851ac62d25785094e11e2dc4c5632445bcd750c4ac4ecb7262104328a717a23c2949527a3a4d903b8a10fe27c428cf1ae14a6289728c0ba5c8d72c414a4a9b2083284ae93b22a1dc42862a222bc5e94d30450c608b944d270b2a2628ca68a98429075354f14e0bc4b8d70a33145552b1d24c53f)))
(k 8 29 0xb61c46091d2c69f8b19d22b644d110e95dc6b894b0e2229c93d2de0b614a389132522bc6b8a350c4a58f21a0b7314305434842c298aa628a2269f8b117a3046c860ac62860e28384296e3651108896e27cbf8772ee50c58d5f28e5184b86c96e41c5297728e5158f0c89bd41c6289f29e585290315115bd211631622f45b86526a5d4a288512e6b8628b90fe9ca5617227e89a2a20e4fc90a9a1722c408a5c8771424d4718d719e51841c3e98a548a713e22c4b85090213e29a3b8971c64a860543312444398b15a44452100e23e8e3444b924428c8d0a3165314508492d2484a5048a0e42838c5c87327e53cb48a9524aa83f12258c4ac519352d25094d0b198a555113042866095e0a12a62426295512260a7609a9425184298a35c5397a2a2214509b217254c8894f4e527))))
(br 98
(k 8 27 0x9f92130e8d93502951b1dca58650468fe838972ce9d83180e648463172c18a9594a98c1a9e67c4f890b029586186b8c62e97b04b82b96e9d9b136a59c498a95142dc5b13b4cc30483a261c641d270c120e073144b707627c4b87b152428c08b714e22cb38971524448f0b910746ca30d72ce858a992f20e2145b8a52666644456112e2c6a2888ade38c4c45947117358c1698d05105a5dc595074ac978594712945956913114f63d3b0a31265143f13142c5953313e8d82264ba3628a5b8a71ae51d2157c4cc8993b25653c838b695d0ba27d1b11b276b781ec710735d45289f30463ccd0512141754512f32227c7195b1864cc898a924e51c86a4210a5d4528712764c44bd0d23a52c83a862ce27e4ad0728a334a19211ae29e9392627628c6090d2262da52131444c890726a5943990d0f21524c43085b2220dc4a8ba2c62455b14f5d42dc8892e294bd)
(br 50
(br 116
(k 5 12 0x594bd94b2aa54ca38a18b949c54d332360ee4ec9990757c90841)
(br 131
(k 7 22 0x5942e494871574aa89385b304304248a21825755909518212898a9a1f4584ae97a312554574c14d44d50d0d92145bc1a47f29625c4796209f2446191d1262cc2d94921a204b493511e2c4a685d0fe26a594bd10a1c43d05eab20745844091a1823e96f29a474588b926a0c15cd0d29621545)
(br 141
(k 8 30 0x242124cd1224ac468822c42e93533a29461c711824a449c609b22bc5e93b14f1aeb985c8a6a62af8c495f0d7534aca8a28a2b823871abe4784981f56512a12a102aa9732526694627c3043da662cc908911c623c971270aea56aa8d72765cc7199744c08d2aa5199a3644893b13e29a5c94e21422663d4519a27c2f44fca30af4cca2aca182514a5095acaaa8478a292e9d8949b2b082ca614c096907a574aa9822443888529a4b9af3364cca19532de0999652ee584bd3722c44688f10a54c2fa8a5343996f122c394b3061050d)
(k 7 23 0x5e815944d455849498211e668b11432e44a4989460b625c95b2e27ebb8584a329c634cb9312eea68594cd1624d4b795329e25e5c9ae18218294aaa0aab0a4ec5e96f50c5953132e4fc678a51c60b95b4a49632264ed2f10a4d44b92b49c28e53cb48a32d6714ae94334a1bc989852ca4d4b19825bca58a51628683054715e44ca18d925629c6b92719a1a4529354841ed1d))))
(br 74
(k 8 30 0x30608d3342894623c53d7512244d1b012a362c652c9f9335348989715f564ae97523a145610a312903c8948b63d9730d61854d2b652ccd14757c1c52b0ae04928c5150c1ec5d27601283a5bc4c543594a992712f4a435dc12ba5445758915d5d49a97a0cd0345eada07b2526688f12e428092488692863d9312dc16eb088f0928881fcb4a3612e5b84ad3123c6c92f17a5b4429620bd44caa93125217a8da1a1b20925e90d29454894827d270ee4cc548572ba42c9793107b23ca590d534ad8c1a560ee1755f1292be25697a7e1aeb3846c7b2cc57d4714a4ecb914f07b49c4b9d21720912f41285eabab08b08d2961614d915d0d920d7523a4d41cc49c2d01aaa85c9354342f4a694a30e23cb113b29649ce9089ac2348694492224a4ba8c314a474aa94d1d25b8710d921453474952838e3)
(br 82
(k 8 23 0x921436142f41c56513e664539634ac5555d24e16e0e2959554c51b12b0772f4731550acaba24c3ea561885851b0e22c8d69020ee2362690a045304b91450bc9080ee4b897a8e66cb798229c5885ed132d654cb795513346c4b96e59c2dd4312f30c46cb90c34c48e92943449c2e52b2422048e82f52401a286555652a25349495d13e0ae98a361995945994d186574c89455bc0b2608e609f364811294bc46cb10d91021e4c687d2e42e54913b163304b79431726bccd95d30e56c6194725e8682c53b4744ec95a9626293a0e1451229d9490c14cc595270f64c4435291661e4e3)
(k 8 29 0xa196d4d490846c5c943304908b32345e8ad85e88d8eea7947242474aa8af286868aaa0e2a42e5111214ec304869852222ccb38479ae60c4353b0be2bcaa82897241c8eac220e614888822042e5290bd5342343e962121514c29b21073048880bcc14343c8b11b222241d5510d0342c246841574a69490e22684681043b97a4ac548b920e222aa8b10c1235451021ae1f85ca52364a48ba28646ccd1073a42dc8392f0204cd12e8d8c2a52574cd9b129244c2884bade474a28b70a341d6110712e8685351b30649c2489f2be33c399292563347d10d4d454d1111b3a45b48d91328a164a69652224843e851d872ee41cb799b2c686895a6a49c1bce921660853ce92a48509117271931)))))))))))
(br 108
(br 131
(br 150
(br 92
(br 95
(k 7 24 0x22c468a12a4b28a18f607122c9d9630fe204509152ca142b086544c1d48a91129a1a42e9655e41c4284732d40e250a620360fc5a9192521c49c94d1425384ec9559c0fa458a130a15c2383f2ea13c3f85d0c21e439875143254a28530aa11a338c624e19ca39391164749898714262c1989b94d10c9585f2b264c4c439ac642c9f04a94549c55d7332612a8990b27e0eab18938a60f68a8b52764984583f945234c1)
(br 90
(k 7 26 0x2542545b19c2c85349f91128656d872621e43b90b0da1d42d85711c24c2f835152294198cf20424c33c950ea0ce888a19021cc5993e05a29845c7f52c24c8594228611c8b08b0b6538598a70b60ea4f85926211c3c8e20be08e4991314e22623a519412849d840916164678955cc0938ce3a93e254599171424ec679734dc59c288590770b6cd8751131c419d372e652c8d)
(k 8 32 0x22218d57c238952e624c9d93729653c398771524e46885313e0a5204254d126e6784f8ea2448d07d22a28898a9a14a1f8ba94d28c286594a787b0e624c2393b27a468e219e4dc3194b0e23345d013d4b2943a9820732342a45929a1445184694e47833a5390b23429d430be1dc18c5b13b1cc9b8b199e24c3a89512228c651661594c44c4751775d4bc8b284d2c6535610172e6c281649313c05c24d4d514464b28a719408c1998229a4654b05147b282a196529630e4a9932be4dc3996323229c898860ea5944a8c618309f5345f07b44c5cc2f04657c1647719e22e9b8a729446ca392f27e24c8591303d8fe2264a8a50c61942eb0e06c24c4f07f29cb193b2be4dcb303c865254a285b1612046689111e11c3e84a8ba5048e84a88f05ab28a71825181d571252174609512622b26689f2921f42c86d1c4a1)))
(br 102
(k 8 20 0xca33a6e3445389b8a7052a761c4b794f0965988f11b44c4c54304a96a398b210b1644f931041a365ccad91328e42c8e8f6264a114f26eac826208a4094224a68b462449e88d2eaa29490a133642c4f84f91a14e5b8a8a5e51c2dc3fa760fe2364f8a72642dc97046a924bcb290b24e50c9e9311222d54552c2aa9c93711e5245445448da4a6a4ce8251255e4b8824eac92a205551255245d43891a19e3284c94a5089ca7a29a4ec3a8bd0a74e41cc9924a57cab89f0fe51493a62262264329511425243f96abb848889a3266c9d82ba621194ec409452beb8889a9227646d5912f4e41ecb28812a2524df9ad4ac4ec5e4c1a325649591a29a44caca2a2a2514ac8aca364644c93716e85ac214f584d19372e61515351b11b27c4e53b28647529)
(br 82
(k 8 28 0x5cc515130a146c8e850a4e142988f64f413b5843b8ce29c4f87929e49c1cc472ee0b45097311b52c464970ca4a898951292464328fa0c65144195d08d5244b89f3040f24a8a614227c164b52cc50c4b86090624cb98531669b84888d2ea3044b91d28a5181a88b9824749d96316a11a33c3290627c4583292e19ea68a327a5b84dc9394242c1d93227651459840942264989270a116644c9d86746c2a240a6e1062984dca12361dc4f88b2dc5185646d3052505986a49ca289727647529)
(br 72
(k 8 29 0x44c11b52d312264743488308d29c3c87d08d25c499391321732844c86b0a62caa19391069b881194264b309b91d3826b4ca94f284c286d0ba4449c8991022a4750a11551d48f0454f4284e9189065555190752f422616c7b26e1d446d2727611e5e89b9021945492a14113e5088d26e344285450ba11e608bd27252d7513d0971424a94305b3a425c50ac20ea9b84c8f2142328514c6a261cc9c93713e4ec8eaaa9489b83448d0ca8d9291d251455098a6e44ca088d1134a44651b0e6564bb868a3a3a515)
(k 8 30 0x46c948bf2b20bc4085528a17e284a909b88985d5144752907168ca10aab124dc289a333aa88634a13464eccea4e3469e854a820e22c94d0a149444ce913d19e2cc5b9251d24751109492a4dc4544a8e628c40851106164d11451e42343b12519428a50a6223c7d08d91a6082345f93124a344a28652ca1e5131a446c9908f2525e81958d23a5948a859182494988bd0810c12f4b28509a2346498e90bd4c493a8a1029b8a313e2344c92e12a5a82342f2522cc3a8991823a45b88f142b094b)))))
(br 138
(br 140
(k 7 27 0xa093124a5ecb396d166574af87310258449cb92e65249c95b1634bc2e5470b91a28588f0598a71d29888f1721e4ad9222364fcada5210658ca6838a6e19c3e955292146ad82c91e49c56d2933458cbf1410b92829f94924a49c49d29236898a59471725350d)
(k 8 39 0x1e4588474ac91629c445312f64e4368ae8ea2042984993e1fc4c4a08e611627cb98f65c839aaa15a4185e4b90ea8984584595a555291270fe20c8987b14e1ccd108b8b1234a49370d620c2f9292aab08989661721112e48d26e1c44085f1062cca908895a42858a4a26e4b89c858a621f48b88114352ca6889a4e1942e87112e214538ad166494aa85c89f4a49513710a25cc11325f82f91d0d14c4910910914c4690b33344786089393118c5986506614c498832d228cb98732b65550d2360cf504989371312642e8b710a14427c5e9812e251c4c88123638866a2e26e938299410fe2a44090b2e656c9c94b16628d1129a0b90a298913302b68a093724e4acb693129614d450350ca5b4aaa3a0e2256b0a920a229d0d046972568e91625a8b39792da1acaa88314e49c928bd95a1f4598732363a44dd31252564a5))
(br 141
(br 140
(k 8 26 0x4c419d4116e1c4ba8ad10a28258caa98f0a54f4988a6a6e1c43aa4e24e2b8b284194e1c45b87911e16e50a7614a146938f60a549d890b912a2142f2a694223cb10ca87710a24e3c8a7a6e1949894a10c388fa2c64f40ce5a89f1161ec3e96711e4f4b92aa24ec48711a41422145687127e63447a7608f5853108364c58d271465a43a91a2ea504469a52d253cc19670a54fc1cda731e5bc9e98733658c58d2713d2a25ca2629a44cd49852c6634cd93727a6443d89f2a253c6144fd1313e4dcb1a829285a93b4e41643e86b2a259c5998507e14c20c598a1214869550f628c4789f1724e42c49ca621d42143a8951523887924427c23c7b0e612a9c84aa7a19427cb52a26fcd68692be14e4699a12731e534ba9831313348314f4fca88a7abe312b993b15f14153c7314f27d290a30fe1ec5b8672ea2aab294115a23c4293f0b916a13e66a7214d4c45e94a4950b)
(k 8 40 0x24aa099931e2042886328623aa290b16259c9f9a722e5c44a8991f486892a764c4182214a0aca488b5284b0828492a82a8823a520ad137344b696914e23d1d10a5848d29a4f43488e88e8ea23cb48950ca182ac93d1660da1422389f08aa08b1252584b905a8a714686a961255046885aa620ee9487f11d234b095914e52c3388f29a4f42a86920c16e24c106a090a26258cc12e2194409131222645a9422965383d92a0ee56831292a82254be94b34a595610a12e44696d27a528ac9452e25bc938d127e50c288651374c43d8a30ce2dc4788d14e2e4c396d2fa4a49e99a092a8244cb88c1853ca5504478730ea1c494a3a2d4a127a2524953118352cb390d122aa850d3725628c4c8bd2c25349d89514e0cc419552969c807d2952512a23c4fa82344b68cd2b25dc588a2a6e52c26e929551254fc3396f2969886913742c488b92722355f))
(br 90
(k 7 20 0x8c84452f0fe27c27d3108b4745188b93127633888aea5a4b08b8a820ce2b451a3214624d3f2e4958498a5a1a4ecb49411d22b4508bf0bb97228d1d0b92629f89710614624d1949c4647494a14aaa8255110ee2f4428a11322943293d10625d13)
(br 147
(k 8 28 0x2348888692e12a3f8752aa1dc4199511126e4343a88532a20d8314a1cc2552514e0b10cf4dca097e1dc4f8a90b92344ec9114a29d1d0548b92fca58a512249494873282a28a30a51490851e474875151535370834344a9951411514744caaa2040f252a4a6042a252b322764ac7315521ab489b97e28c294c11374fc1372b51d5144dc4a9452525c894a620a7534a0a9650831e59d2950488a2612212230a5289da9a3c83c9494746159518f14aaa89d8831264746708528c5550d13b5940fa4b8a512620c3383f0e61fc1d49f30a63cb794d28244d631630ea12a899a31461e4a585194a5c8a59134fc52d254644744b8952625344c87f13e29c898a311915544d2925e514cd)
(k 7 22 0x2fc12a989752e64ec5195b29e58d1108a2144186519a0b959419a47aea19a53c83097694408caa1a2fd19020ccd465550aba6e9283f9374ac2fd2913721a6d4d28adb2a514a88b324a20c1669b93f2ae8593b2868e82ca5ca3251541))))))
(br 82
(k 8 27 0x28a0c12a24dc338834b49894d10a2644f8b724a48459826e92a8a16e16e2b8650b98ca608609334ad2d0a28ca2dd63137124408cd1531454dc850578ca4c8959632aa5949f94322e5688b933242a7857d4509250c428991028984296a15a50496a3a18245c3b972508194b915a2cd150b715e2349f92109896e8d8a992a2b4284b912544c2bc8123a8ca162e69483c921262514a724e0969212842ae968ad16a19c5b8ca1dc51a164749e899a321ac4193b032a160c51512a49c5392925c464ab)
(br 134
(br 140
(k 7 23 0x49d691352a2ad8b71271948887517a222579610da2842cc2229388f1062cc971f4c2893a9a1668d88899e18d4d53111b25e42ca6a2a2722ac5893b15a2bc4451b131236598569732b651c4f94b21653c93a9a33c8a92a2d45949386f0e2544c2867aea0cf46d551314d446d3309103a95a5f88d2629c84a8c18dab18c196d14e4ccb50aaa4e2c48e90b2664e45a94629a51c4bd311025249aa2a11528cb32e445521)
(br 155
(k 8 30 0x46c15625c4449c94555c2986d0ea4892528627c678bf49c338b72162cca682665b911245311320774c48f08515a4a8608aa12e8a92108b96e1ccab8931661661593b24e13ea18aba4224e55847a7a14c2ee8b8571661cc4b97e0ee23c4ccb30e624ca389f16e50c6701dc5f08d4ccbb9420d44983057323a27ca789322e29847a2a4f4058b315a8d95e09095a2451d4bc2226789f11a2c446d1508f5a42b55b12211e9882625149da861acb18710de4688aaa62361bc910fa23cc126628a46ca111542c4e52f0ce2ccb90889261562b48d0ce284998b3102454b5)
(br 75
(k 5 23 0x11349ca295126a444b096b29a5f93b26617e85857a7215ea59210e22145b8a311e2ac2bd17)
(k 8 31 0x2f21b49c9822044ecb92b2132a883d94e1c44a8930b928451a4e46c24e469590de1dc3f88b16a25e3882fd1124c4c8b714623c509252c267846cb92cc1f48311356c0fa93a522440fc17229a2e4989452fc4448d252215270b94d449c9106d17e9ca861cca393b16b2ce5249e92924a5bc3d97f16e24ed180b27262d53093a86ad84a94605f116255312d445cb30c1262262488b728e56c519290a354c9d8b5166508284568938f65c8b34bc2548352c11b4e4b925256c5992527651c46caf5cc2222643396f25e5f91b42c2cc29e4c9130af3044989f0812e422ccf10a5f88994b12a214478a32364695b2622dc48a660b949c5388f1022c49985a9662845789147429c4a858d2714e22cac89312a132928a2a7224e4096910a5f88d92222eb08939065cc4a51305c8c12b50b0b94bc584b54540a655cbf2764cd21))))
(br 92
(k 7 22 0x1e48f15e1ec1f8631621372328a85f8f65682baae2cc13e54ca786f0fe44c9597e608444ad2d45188c8c128428c57846a2244c99897a8e05128cb517e2261ec455772de5688987e14246c6301c5112d4478a329eab8ee1150a494b2349b9150f62fcc114625e59a5a1468c83055929e44c8d88f23a568454a32d51742c4446711b26e55889a5226253927)
(br 157
(k 4 12 0x53a262325b9670e652c9394726e5149c933)
(br 85
(k 5 20 0x14225c652ce1dc9094f182214688ad1154651314e50ca3898a6e2d4a5939)
(br 137
(k 8 34 0x2dc859212664fcb08af1660b725212285a5a17caa89fa4e20c42c730914cc4fd1b2842bc46c399424cc2f82090b584418690fa4a56909693f2848d9331821cd73024a678fa59ca38b10678ae408a72b22dc9a88f12917cb296110b1cc9894214e5e891106a08a985b91b284538690a11cc4192922aaf822e9696e5f45694123429c33d272b657cab93318246c469315bc25a25459a16888b097e1026682e6508bf30e4f49286f2d29688310a24c588cd17a3445691d152122599852b633c25a2dd0b1521a44189312253c2b8cd24a5cd3f10b20494846a224548d92714ea2819442c478911744689908f11c1828588f16e57860a5629c594d10624f4a7a5a25e264494af2fc29c50a4e09a9d229c3a5534b4ad9752fe55c6887722e4ac9393315a4f4a79315bc23d1905fa164f4a7a221414b4599214a46692e2222b4b5)
(br 148
(k 1 1 0x97)
(br 138
(k 7 25 0x9b82b54915245d1d12a344928474650aba8a27c5894b0f64b8b713258cac92d05fa4a9884f92a1326895e12417ea29023348d84b8af24a2b44c5370b119a5ba3212a16e8c8b322e524ac95728a2b48e8e68585dca31325a927)
(br 71
(k 7 19 0x111464d19432b226e8d82c91d2c24d52d2e614c2228c8ad2cc0fa4ba8a29a3047312d1bc47462c51a622643169691945c9592f28624ca11112862628d8990ea5644694518253410a4892e41a160a395f42c2cc989354dc1d51d22e14c4995e20ca192f2564fd2504fd312ea4d4a295e2143788326e908cd)
(br 176
(k 7 26 0x204cd28ea68630ea25a4c9172849c84a850a5a4fca49172320ca9892e1664c44b922073244a292513220cb704b499284a79820ea13716618c4b83f27e509190b220c3a8b73349c8a91821a46f03053106d244548814b44653f12e4e44189923413749439a62266a787106d20c9788132a6044dd6d22e4ac348609224fc9c9a2099494bf045a6e5681ccaf444514929632864aca48c10d22a4494bf15f2b4ba93510a46468a42858b5)
(k 8 24 0x12546c968d12324e439851c2325ba3645c4b85ba6e3049591124492a621374c4ac89915a3043048d1a423645c889392924b51d51446c491332fc5152103383f2fe58c90a4a55c25d4512d2422b87714512e3d8195212dc4842fd3725a55c5ba2e143484a091a25a11a9ca3a17e25d1113716e8c84685153711a2441b42293524a3444aa5a4fc8e9192851b2bc1663452d1112fc1666092e15e8c96312a264429022d4166928a6a32264ac93105f4b49c84291a10a4b92108b94710a4aca79424949c8971534647b0992d42cc9888328e4e49f86726e2d44ba8a1421a29089885a8e627c4b8a19662549aa5a2368c94613f46415492a625b99a8584b8b526e47527))))))))))))
(br 138
(br 130
(br 116
(k 7 22 0x2865ecbf99b0f6949072be8993f22251cbb94b2c62ae2a21bc608aba0ea18aa95210229648ace0b61bd810932d427c5792e93854c4ea263043b8bf25251ca585f95e968a9aca4e424ea2a6613349d190b185b0952bc2bc5513f2ac6081a41992a4e883a221265f972226538839664b531)
(br 104
(br 131
(k 8 24 0x5e416c4b4c425a458773065443aa4e1722f8a1b262224c4732d617212d1e53158c4b49715b0f25e89490a2c6594830a1a624fcb08a28eaa482e53128e5749a9552e22daa496117a25c4288326e4a4a2a5611e12a5c87d42c0ad2444285493e2d6a293549c23d313264fc524888854ac1cc7b2164989a9295cc2441b4a284595149c488af9374c45357b13142c7914520c4c4939352ae55569169172b08419494645ac9895b13727d2930c1460d23c8912e44c8971062f4938ab8972b69483c94917a4a41a8a729aa285ea3266812d66c60972988ab2522ae93894aba56c4fd5f1315fc5fd511275c41651916153495894a920bf50c8c96327e534538ad2142b6c794912750d450a4a62a384fd8b4d513)
(br 133
(k 6 15 0x26222cb917a4b44285f15e266898731171474c44188f3045b850caf1262548c86d29a5cc548ad29255d3703c9726b8bf)
(br 137
(k 7 18 0x282584b693f2565b8b6929544514b0a9215a3385b9322663d8549292144a4a284b96716ca89630f2164a69820f203299aa0859304a497224e5ed190990b09721e43b83b9272ee51d4316e20c4b97b25a609490f624d3104a49150ca894910a4644986b12a35c4509710a2a4a48bd0fa29c29d2b12a24c1a4990992e579)
(br 139
(k 6 17 0xa28a292709225c23cab444a883b982172b08831214cc2a2569222623044c4b928c5154d055946296244b495a49cd70b92926686b8cd16523cb7)
(br 91
(k 4 10 0x25212a3c93119a4b4b289923210a548ab)
(k 8 28 0xb9555110fe286ab89117a2142e4444a9514cc9810a95c4518458124c118922c61a86214ae8bd27e28d2928e10a969350b926e55c3c8a32962044c842899146bc9632a6624b89815341222649094d2ca2f5433341220ad2a5a91463046683e93e2f655d2950cda9990a315a604968af0e6a99455045acb18be2821572c6574b28855054359c2e49488317e2acaa96330e2224c9452ceb48608548aaa52488949ae1026694b0bd5ac16c5f95e6ac2ad2d0ad264c0aa214313e52c5f88512e664a2a8228c2ae60a52605330889721745e8d71864844895119a09150d891111e405512e2fd572224f8a30d26041dd2d17a1742e565106608a88992423345cad22ae39a6226e8c86b8b912e49c968730be18635c594ab15215217d2712e8881f45c95a3a8938750be23c9f0c315227c39a8a1522b4c109f93725a939330f651c9a919252524b094d15a24c539321022649b9192421d4a68930fa668549292452b))))))
(br 92
(br 136
(br 131
(k 7 19 0x27c9884f83cab630456ac62fc2744f96309327e594ae8fe2520ea9889d152ab89128a26e58d4909117d4304f9322b43f8932825589f92d29258cc69375cc5dc10c5593e4fc53946122574a49992f228d611411412c2a1893af22a4ae87305f524ad8a715a5a82c8731770b48f1312860dcac9662ba164a09452c25249c95925a2349892b27e29cc3)
(br 47
(k 6 13 0x26e15a0fe5189596a0fe338568f612a2d4bf49c35d490c19aeaf86bae61aeb09450911461d49c8b52be52477)
(br 139
(k 6 17 0x274229451455345aa862869b85fa7264c399610bf52428c93a561469685f455a565eca292d33611c9b9610f215a24c939310fe5a8a358c2d45552725a4dc3994552c58cb3)
(k 8 26 0x5b06088b1543186093a5f8b5056aaa594cc92d29a50455d7916a35d3706097e988168ce264518ab0a915a6642645b47516c318568e615a3c8c316407514d4319d10c2fd7f0c660c2b58d1551cccb83b946116618d71bc65c518b52fe1cca1a962aa244519992b2534a9ac618219c2646f15617d52c3044e87550d271774fc274570ab23c5689394e2a69b8be9ae2d40e6939af16a35c5589f28c1f4548a596a27c2a43118261a560c7a862bcc993f0fe2cc1d563302504458379aeaa94d16a2862d4a08c15e45354512b664969492c24e5a902544ea4e0fa4f9370795acada86336a99812ea4b4a29732ba4e4a496129664c9fa5224e2fc28d4b0a329c2fa9388f0c64a4b58af2922989592616a619851932b4a085f5531862b53716626eb9898ac22562b4519ae31abd828d276fc49da928a22c331593064dd5f))))
(br 96
(k 8 26 0x5cc99858d614c42f25541614c49f6145690211c2bc959274d55703624e1ad204a9a266a4b18a092908e6a4c6a0e45ca392b2669689892d1644c43112d704a684c5071451dc9b9172664d45697313a1454d5611869c86142ae4f8af2660f4bc88f1661642ac910aa675312aa408a30530c630cd48ab0be22c518ee15e5689913ab284dd0b226cc8bc913155504a9045d3155cbc95506b2a49689ab822622c94d0af4e4ccab2093a525855725a594acaba2c215e15e28ccd2b2575570b2604b992b1525356d)
(k 8 31 0x990a20ee4080cd4b4abac22b4a316315a2344f94b30e5dc5387b0b190296851a92958a907b2566053513115a9989689115b4c48f1614dc4d5410812fc1dc54862096a2e52c53a564dcbe9472ce22cb08910912d43a86505b2044accd26a5cc569329c858cad1521dca08822c29481bd3149c898c08514b683d204b19992ba2944a89d17e1245aac230cac84a850d2d3564fd612b21e424c490490c44b5c11616645dc5f85f2c64dc8984951ca286249f9592ca7143c8b21dc478a32ae4a4a28815240bd9791262fdad1466344eaca57ca2959382a196709545ccc9490afaae958b2a7e332b0a72988b08b18494c54116112b27e9885f2b64b489a6a0bbaca4dca28774c4a0a4e1791635244a95713528c665611229889c8a3504b98a0aca49c56a96838838a0935132a4a32032a72568792824c45591924e578bb94124e4b54d)))
(k 8 38 0x7b1862aca08a289b9650498b2549812ce2a6ab860b2252cbc854a9a2224c8ab2b251d270af44cb1854a7e42c2651714d4ac544578c10a925264459a22534152122bd84929a3048987949cb996728ed49811295e4514a3873256ac8515110b641c5788e1524c8311592d2b28938a9986b18564912ae28d3f21615e8b8a290b4e42f4a51a935d551a726e42c4a52b5842dc9ca661612b25e4c12ca2d4428931372a6888d727242d4112914144cbb8ab26e58c9594d2c22949c9171aea484e9294d4ad1072724dcb082f4ad49c6ba320ab94122e44c519691ae24ca4ac24a4ad19409b9432a22862bc428734a52727e57c9a9195b45b888a2e2ae528949325349c95a42c2bc6b842a161248cac226e4448b933252294559610ca35d4948409c9222752b28a5ed112ce55ca393714e2cc8b90b26644c938c314a2fc608af29248432a62126524cd))))
(br 131
(br 140
(k 8 28 0x2e54d12e294468a31225c4af95126eb185051b16323689aca5542d53f0934e4948938b4a26a48b28ee16344d470b54d424c9b98727e4949aa1624e524a3ab226a668ac8a4a4ea5856ca58aca3649ccd17e2cc5582ad670bf564c097326a4e446847ac23344dcb32e40f25c98624e26481036ac2528244b92d4584a49b1342664be9911a25a4b28cf2aa5c40eeb0a9a25e9484f95646c4bd5144c2a4e94b42e216a62d0b1264fcb09b318644d2d1565aca09271622c69792926a3a53111b29649c44cad17b4a458c939a215b58c499734dc132478b627e46cab04b9392449f89c93720c0d87929a4a4189021622b50d0992d444ca91810f22a448941156528478b130cbd)
(br 95
(br 165
(k 6 21 0x4ac9294127255486ab25b44c93116234493816c62c16d3127e45c958b52924dc08c5f2e651445c9587e2a2b0a225ca8616ab18971062cc50485)
(k 8 24 0x4c46744a42751d027d2d44ca91f435967071554988b13449290d05b2b421433c468fa6082b5290da5648e9652aa0e29889525a5293904e9a24a44f8b12aa5249c96121a4dc888ad2645a8529d229a1321fc5aa262ae3182c8e607f16cc104cac6b483f8b518293893a522ae294624491a217cb089d0714e4af8ab83fa720f48686504a124b08d11024a45893222ea28b5129071504ad1d2498a092d16a13c226274d9a8649c5a893ac61cc86aae12649cab06319c5385a91615a3a5450fc2922aeb295d12f4fc55d5f2522aeb089c93f2a2ac83fada096a2a86126398afb2624e2d52b0298930e68e9595cc85a2209691d2b22749ba862ee93aae60cc9826ac644c16c889491ccb486e2822829893913518c1fc7325249c6d0b695d2c28882daee44cb18a72e6564ad8899391343456913951458c9891727251c7f07d2ceaf90b5ecb9))
(br 90
(k 8 29 0x9889524e474ad9451525245140a311c8b899127674b98b327257d43444a489508d19e4fc17c8b2c652416c27cb319c9384f8771cc6184089528c46c3b92b24c4fc5187312a0d4ab0a745c49c254b592f52c9a9329883a8ab0ee22c468910e20ab4c46512a2e65996922e8e8938cda5a24e0d223449917156988ada722558d11169c8593f2e630ca28a4a9a9b80f2498710931fc24cb314e1243b8248e6988c329a0caa28b226e2ca28d310692644897329a544c0ada1570be56c938ee4bcc08b3186534b189910b1329b97343447452d1128a434b395a5c85149123a5244aaaa10a588939d204592d57c3a972264399452362825585f18661cb994d10a2f44b88315a2a45895544c1dc4a824451c8b94d26a36aa4a5a292c097230d390969392e51b0a35144dc969495843584c467146598971065545e99a07709a5b4ce98111625ab094109226e499722dc4c4992aa534b889717a20c488a9162214a5)
(br 102
(k 6 16 0x5ccd10688434e4a39351a32e4a585cab230cbb91d24e0a58b644c8d917216468a34c52d1490ee58825e55c5195527257cb991d26e4fd2d15746cd12624ad29)
(br 97
(k 3 4 0x11e2444a8a7)
(br 85
(br 150
(k 7 24 0x489822a4282488a911e1dc518475410c12a4a38ccaea534a59551f413e54b2a252bd88db0224eb48b4a6244423a26a725944c9a226ea48296b29752ce5a4a497749cac9732362962ce5a4a496111e57d432e656d410c1262265130d12269a91712704f872c6a52376a38d988f14750cada720351b428c3aa721cc3182f12a2823e84aa5230688847a6e8e972051a825ecb91554a4a50d14942a4e9)
(br 187
(k 7 24 0x2b6a29792e498a8249458860a260ad182a094d2b22c4a297d49c5e846c98a8245ca692517a5c495abeab828249c98aae47495972b289d0791265848995917248844c98a824748b94d5542e45ea6e1872e4a50608932e4ad94d28e2864dd410775cc1dd2b16144c5ea922640ea5c952226428e9)
(k 8 28 0x2220608fea1855c4683f38e5ec3886d23629d431163b88f0a628c1395053f24c4f97220c504a50b952450c9b84fc930ee2fa3a26e428a594511d544869250ad5545488e9a25242457117d564e184c89f5349493510a13e518a50a598d26a5249f96730e5c85d111244428688a33865c4cd9ab2964fccb9252aa61cb588346d4149c49c2861c54b14624cb90935545644515747447485159126a689d141295b31270ad52c528a92f43443562588d2d24881c5652e4a485c94a17a5489f10a898a4911046cb08ee434d99490ae62ca385b19eab8aba964e48895b504305550b90afb3e52d734dc27c9127e22220c498fe15a5b8991111825486090a3a473)))
(k 8 28 0x8f07d5e4c29432ce49c4447507d524b90952648d2d24a4688344369592822dc538b311e3e8b91528995524a06d16355c4f81b8fe31658cb32ce07529c4f87912c12c770cf49c16c9311d2828997225c68a622625e86888d23a41a5a28c748ad1622c63045449f88529655cb2969344ac89b89925e20c88a4e23a5384e41c44f8990ea988a312e1a4614daa229696d2aa1245b885106468989622a44a4ad1d24349116315aa282be4dcb94c4b895129a1243694524a4344289312a2f4568911324a4748831522c4a5)))))))
(br 133
(br 140
(k 8 21 0x2b4584d715e2645b5130b9564be86ba1a0bd2a4588b90519869696d2b224d2f0d725c4fc4b96e3342b553086962132978d11726dc4989fa5a65d310ac8bd16135c5aa5e162868a51465b4988d10b92264c8b729252c6695359c57c4bc5997b584a5852ace3346b8d149414b2f64cd3125e215393065cca489c95f16a5686ba9a49454a6e0c799a35c2a498a5a1ccc0965172b18a5ab2282998b3aa61ae54537163366498b49671624286b8ee16724d6d1971414dcaf1a74fd1b)
(br 90
(k 7 25 0x9f2e4408a98a2a6e30c524a092b045a8a9b91d4e4418b312e5688ea5a0f25245d12b4c42446515712627c4e8a511a1fc1a96716620c5389728c30c6702895a5b82ae458ee8683285ca564dc868a914a2b4990992f489835cb72c4474851314841dc28625a2219c89921162214bf)
(k 8 29 0x4c435d1111b1391d48f26a2b22c6989852641ed412e4444488fa26e97a5a28c5b885234529132da494a48830952c4166579490911312e418d410752bc5288508d3342cc83131172898189321723c8328b224a4ac7d0c313551d734b44c4410b9444c112b26e5e89991d1321e45895a0b14c49ca1a1721829c952484688a285687b29625c4a94d13a57898aca564514a90af1dcb492f2aa24c2052d0578a722e4bc9913e24c3b9a214e888688671822a4888ad4e40a912657c4ca864fc339a72bd371112428e8514ad14e14c6887126203718c3f89329a4ac29932262888569332623b92f0a1b1a3049992f0ee262bda5a47429d132e4bf)))
(br 136
(k 6 30 0x4ac969212524e4a08d124a25c3a4a08b285faf667cc68490954ac369450fe24c51869c8d19e2c44c8a3126254470e91cc4f8792e43495549c5b8489414744193f0fa1725a8c31ae45c9b931)
(br 73
(k 6 29 0x16a4d45049780daa6a32939612ae2d44bcbf2e6554a493309950c49c4bd194a446d171571374c53912711e2b4b0a8a0554649c88530c24e5c9ae29a9085ca26282535251453a50d13557c464a908f4b4958d1)
(br 134
(br 90
(k 5 16 0x2ae569310e25848989116e15728cb12422fc9b8990bf2148c8e9)
(k 8 32 0x17e56856a8224411eab8a517210a2f29489d0b2264938b92ce172a597e0b0a5252cbf2c65ec4188d51c2ad35129172489653041dc5697a11e588a89714dc518a496e0215132ce234a99825a45549b95e58cb29452fd33020d3726a5b4b39332865845e98244d1b0c145c4a5590ad0b912e20c5997e46cc097317a54c52d592d2244949414e41174e4ab35c6185592514b46c8b97d0c129665cad9933125fcbe88f2661568d9252725785c959504304bd11b58430416cbf12923c4ba265a5310a1a8214b2c54715724e9485694610a4885fa6e5845b9392d29085dc275132622669387116e23c51891236564b1aae2641132fd572ca428c31ae9783b8a1a6646ce90d711e17a2bc99951282564a9a364e43985511b4c44bcc314125e2fc988b7294236b18772b256ca989514a4e4518710aa51c3cae627208f2f52f264564535272e4c0861a923a519))
(k 8 38 0x2262ac948b118250c6892b08988994e2ccb88991025a8c129620ca688f08f1cc9591d05b2e42955511d34444d290a91f4a39391863346ba5a0a392926a2cc5c9733a456a26344af0ab232a08a28ad14a0793a455a2635c6688d0b73052512712725a1e4b088525e30c4198224e5a9192262bc3052511923c748cd15a5ec589471dc07755c8987b14659c9f8990d223c3c972274428af16625c618d71062269289391324a1dcad19a1f42acd11522c449d19272484a3a924c42269694519a2c438c4b5552e24e4909490772b4598711625a8d11272bca38d726299813aab97b2c25549f85b2be5c91325e25c4c8b316a3a44a91916234444cad2ce474a39310fa4cc4297e45c9b8bd)))))))
(br 141
(br 134
(br 140
(k 8 28 0x5d42154d04ec8535c5193311a5294130e59c9b9072aa4e4b10972bc3a89507720e534c28b32ca2bcb90b9193484a103c84853b1b4de96213b5958d095574539072ce2caa89810aa1d4c2a6215a19e9c8e349c1225c890a9a4bd691390a5a9a5c93107d2c51113b3a42aa2aa48a225643e8ab282294b2842962614748a12f45a483a6a14212f2e44c8c19532d658d312de4dca882cca71ae1669b8992c2a682cc9125c284cf4444dc930339728385b8d719e4d4a68651d25b45cad21020e2599330a6124218750f22445b8ab14624c3b8a719e284838732f41112cca09351422f4912144c45653b09754ce29872ce53c2c52709b9326b89da6617aca89ea5e262da8acaaa574a51310d7264b490b1462b4a68e9484b5)
(br 90
(k 8 33 0x2262e42a2a69421466b89917a08d25e1e4ac9720510da4bc599852e4679892b25f55d1066344bca6a26514a8853c51aaa6eca29a924e17c398bd19e9c8aa92f5cc35cb70d75a45881dc5b98d2ea554a89452e61e428a964884e55525c4f56106b92e56a2206f2649c8a126a5844b88316254456926222428514a53a41e433cb94741fc5cd3b10661c4b8b72ae44c5882a23896f09d8f2ab8ad2e4b48910912dc4b86b9628885894a2724288897a3a54109114b284679310ce2cc5186793921435c9912625e74a421392e41dc9885989f26217c99242514b491d02f25c1dcad12f1324742b89f12e2f4cf04597250835c992c42b4674441dca79730da5346796e0b309253511142428565212942761c49ca6268c598971062b45b8852e62f5070a53a537)
(br 85
(br 160
(k 8 24 0x33c838971621949293518a9c83c85b94a5349c8af4845e9310399724f49d98329655c478a32a62f4a19310f244c0aa142c69392e452c790c614a4194311323cb0889a6a13b2344595e0fa588971462724f8518de3b80af44c8f1e43189f2c620c4891126e2f45094314f1454dc888c52ca4f4b0ad24c44b8ae18a2843e85095e5849e96e12226a4dc9d96d2e49c8a7a86839820aba26294388510aa66c399431422269086d0fe6089518a29c838931ae2448511d08b2e4e9)
(k 7 29 0x262579571434ec4f87f0af53427ca113128c4995310629a4e52713a1326b84890a18208627cb930a2745e9530ae2c4b48b19ae5845689719e888508b92948989d858a225f4328a113244cb48a524ab98528c50b135c24caf3124e44f9692265352103156909f2e53113a4f4568d72e6584898854d42969c87d10629c4a8a329a4d42b8930b92b4b08971ae2f4a99592ca26ea889d1422c48990714aaa8678b92622144ea3a0a54dc8987f242304e9))
(br 116
(k 5 17 0x13d07d5144aa6e8e9852c21cca78bd2a2554274b915e3049c913)
(k 8 32 0x15e0ad5651102b49d8712c25c4a51664c4165690ad5345183c99e90807d504908f223d6925e69c288cf05144c5153b22e1bc939821412620343792124e45c20982c483783146b4a5226608a6a9e29d412b2104b90999824d4a88410fa6249294d26eaa99312a13b484750b8a8a5e89b83b89115e44c988b717a4ecc11372543a862a4238cb0a2250860af2242444938a08979372c2544c988f08260890a220fc83890a3a49c8b8510ea4eca116629c4a8c51ae24485019e5c9314444b8b7284479070a12bcba9690a61ccae8b32662046088517a194418d714a5e4285212742bc5293d15a4842953b1ae2e49900b9514998b706f4dc858a32e2a0982274929425e42e5592c2184ba85c8b22b43152110a10a244991ae2c63c91a0b3444418c524e1dc4991d19e4c483a720af11135c9393318216635d3120e15a5298328612e2ee90857a224f5590991f53715d2e4b1)))))
(br 133
(br 140
(br 107
(k 8 20 0x9693313525a1229e9212661ccb894116d4dc4d5531855bc9c89bb4e5985c8bd58ca785a8a79662c4c095915e29c2d4429421592d57122217a3e84c8bd2a46882d4992e417a418512dc47ad230a1592953760c5942f53d0f23445084b2c22ca2725ead22e4284770b32bc53d110a122223d591734b41615cd2f26e4f4ca83d91e1dc3c8e616aa982849696a53cb696559c10a528a787e564478fea68162a586f0a664cb508e17152c5c8b12cc39859a6e23c9a89baca336a78c9a5e4842949c97f29e2e4b286311e25c979c335e2bd630974cd31)
(k 8 28 0x9c8534444b514f41c9fa6e28cb19552ce29e53859a725c8b712e1225e88305a942254478b937627c2f4730a62cc1225a9a32825342f4a525ac58771262c616a4bb661725341544a8b52454f0b509b922508772c21325854f12617ca6aba0a74b4af12d1728884f8913449a8b289992d4dca9a72988418a116a568488b90579114c5392c42845988d2144dc998a51061725992d2a44fc2c53115a5649684c8b72d5211631072621a23994624c3c8af32663c4d5730a7a9a9085394a0e628c9507354c9b8284a51461f4378970a69989b83292e0e6838370a128c338b714e5a89a8389354c4ba8992442f45093712e25453a7e173284579620af29c2849720e19c3a83997a5983d84fa0e29cb185a94626e4993f2e4cd))
(br 90
(k 7 25 0xa728c1fc9912609f1c45091d26e3140e23787f23a20c508c51265994514f4c45186710a2dc1c4218b704e214910a11450da5c8ee132568628d715a4ba2209b9ae9894d27e5b4af94b26a5884c52d334262a595f23a5ccb69410b21ae5693927a2c454a420a313e968a727e25c3396912253cb98b715a2645495510a2f4aba0e25a57c908d729e514ac9372da4f4a08672e62dcab8bd10a2a4a5)
(br 144
(k 6 19 0x14508bab25143c8d71575a4234a91635bd2d0d1474b68cb9434c45345a5432da56492a662be534ad25e4fc1e4628ad16615e548cd23a4fcaca9e12e9e939)
(br 150
(br 156
(k 6 15 0xb927a4dc418cd25e5cc3348b8b90d224c2f87341c3451105797217ca896124a214418cd2cc3444c9462d2548bd29a18a45c5e8b926a334c1)
(k 8 26 0x50836a221432e49994b0b92aa58c839d30aa18441c9d57c9e82a8de122418244a134420c7914d29658c9995d2a6296b38b722e0e2ac86f27a20d910af1a24fa620aa4f44886528231483885106598a988d2944c43c899a2e2be4dca1a0e214565250a124a5785788209f4c4531314f42848303fa622c829a2211a689821331450c14cc529421bcae8954c40f2509a219c5b88513128c34883334344bd018234ad22953119a4746b87725c2b216e5787112e2cc838cd1465091d2ca15441d3528a2de3a89a92220e52885092a62204529611662e4299821425e93d0b95040ee5e4a127a88aa2068925302184629426b8a320e29450c45cb32c654c8884cca157c2947912628c3387f27a142628688a11bd3109120c35cbd11716e19c3c85327a2941b8911ae668609073162bc509571265cc6b92e4c86b8a50a1344a9))
(k 7 20 0x98850c284d72b4628831261428e88e9624c499a6e4d4474d10a1334528598931321372bc628bd2aa624588d70a0ab26687f1462d2a28605315e4a116d282428609454e43451d1172a5250a6a8a3149f93319a604b48a50ca45c5390726a2a4b9)))))
(br 131
(br 140
(br 102
(k 6 12 0x1592f4b989494629a2852d12924427c399734d425a9a91a1272458f0989274b43895111a2c4b504f96a4d4b1a6e3062c42c4831c623c234488a11cc264508920b52c5630b14e53b)
(k 8 25 0x4c4b50925743c9b112a4f49f8910a68ab2be5aa822643e8a93025ccb482e62a4a51654b4214e312619cb53022a2b48d884a96a588488fa23d3b12d4a42649689daaa5cc5e9a22aa2d4548bd29a2c4ad1552ca9c8cea6a2d21321ec499424fcae8a314a0e624ca78499322445685993e13e508d39465a82953b5645cc518f22ba16aa8a8229a1e52916219e534538ad0f62c44794113e28c4ec912b29a84993b2822c44888f0ee2ca9a93d4e44ec4685aa5a28c3c89313b5cc4795216a2b44f87727e29c4ec8f26249cab2e42ca09e5c9221226894d0554a91729d93d2de58cae9270b92769684f9325a82d54d2ca1a29d93f1522446d0b50b50f63458d1fc2b42d5410a93449690a172504b294d076604a895930e5bcb895d33658c9292917f31a624b79932e2564ae9253366053f58414f2a53b0992d4b115d07d634bd02353b2ca2c4b54d513))
(br 150
(br 90
(k 7 30 0x504a794526e15629cb49452ae2cd1d13a45c0a93b0a35341c4611395442c69cace6141664a8a707127c5583a8ab28c57c458690fc27d6705048b93b19d5f15649a620d219c4e49f264b904ca624884ec338730d62cc939455e4c28992265483f9131222a449899284544a682c8f25d4488a91325288b93b4f4418972aa2dc5e885)
(br 80
(br 84
(k 6 15 0x12a8e9272f22745e9131631462829591d14e628948abac23a937062972a58244d111d4a4850915541fc4893723a1d4a58b91f41f525)
(k 8 28 0x1b40bcab8c297526ac694507922e29ca314d1841b4b34a4b192b2960950f21465586a584308a5922988bc8c691d06a24427a625cc678a76ec27c48a6e05d146989291a431a9b94b09e5e41a97526a276948a72744c4b29970be4c97211a4a4cd10a554928bd0a5159584b49272266744c89d17a1d41a84510a5449482e46d1560c42291313269c93967382574c50b91612f25c5592ee49c55d130ea264429a71342825c8fa0faaa8b481a5313144c55513249c5052904f2e53b0cf14f505250ab16e2f43a9552522649294615d4a4cd04f89913a5c9710fa66caa8b0a2633467a6a2b21a537097106346518b310a52c9aa2e60816418a5b89317a3489f12a23c3d8b4927174ba8229274a4910fa2621a836a9a10227ccd169494334850730fa1ec4785d0911144f89506a2149291719a3c81152915633abc8653621f4184c526e8e83987d264d1))
(br 85
(k 7 25 0x3045c5412aa1130b91cc3f8a094645c9b93b304770a52dc1fd1d14e26e4a8831450519724a88998a0ee609a209a1463ca72274304bd0b914517a2542f539344344a70b94f45e43f13a2949107908d2e45189893a474304915a42f45289113a3048ea5204fa8223c518a0972609551224e48b8a2a3a254b49292a42e40fe3895224429823cb91522444e9464989c862a524284f8269724c499)
(k 8 31 0x712e43698513e2042a8970c2274ab9451322be13e628790b9294a285913225d31146469130991f418a5c99a4f45495110a554928830c50fa4dc8b87114620c598ac96925c3c83e9522742f899034899314b703492e4783a8a5132a883293e0c51e45c88f1dc1f82354121418a488cd13e172b29254e42e5353042823e97a18a94827d311374e43287d19a1c4a889d10a2f4488832524a84e88d04698211a9a88f02694627cc5244234990c12a44d43297210608a518930ba5349d8a713244c1f4a913a4a83f0c11722a44c45c85d1524a8c50e626469034a624a42353b161474a68a907eaa88997a49413238c3992228c5493926e0cc2888306a11ca188f0f20fe66c9d8a31f49290a2523143e8710664dcbb94b09493e2c85189f4e41348311e11a3484893929c5c8790a328a5bcb71320fc2ae9490a272e18bd334d1))))
(k 8 31 0x5c9312a202ad1d5444f8cf2be584429224ec5e80ad5e54518a214912862cca696d0f25552927a49429e2144a95d11d174d11456442a8688e60509a223c678a31cd250494730c2899611461e44898a23a468a1a6e4f4a914a4c4b282142894214218a284b1a265654f085204285311d322c2ac5d02d1a45188f1660ab44c9f0989422f4478b313e15442898aba2f2568c52da58cac92224ac8856a7a24a468b9a6e24a9a965304344b111d0ae8a528a54451942156488ad0a124d2911d234b29372e409d9728e92717a4d4b29252aa55a72a085851d1a24e82b292a8a5545e965132544a689d22e5d4b495d1a22a49e9352722454b13127615d2722e6a097259c418974742688e9425542849905ba628993d11d126548389622145e96a02653117255ca10d29b9812e62149e93917a4a4cd)))
(br 139
(k 1 0 0x0)
(br 142
(k 6 29 0x398899310ea21493969266594b392b2862cd2d0914dc9282ac899d2a2854aaa1565885495e3146b8a51372e4a88cd27220c468b5)
(br 107
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 92
(k 7 25 0x151151444a28a92aa17ca113a2d44f8cf49c1bc8ca7614216a9693f28a2a45286518713a52c4729c27609e9783729ca195327e1fcb794b2664ac9e8335cc25a538b5266514548c111eaf82d49889d2864fc9593d0de8892d26abb85a83ba5a3445694f2561946786f11e2825393d26aab854a5212a9b85095e1424985a8f227e55939)
(k 8 29 0x8887484ed132d444cd11262b45e89da22226a98a8a9e8c82bc939612aa464e91622f42a4c50e92d46793150415e4445185f0aa1c46895512a25d4102d4b7152398b112e215195344449d1133049c80732d44e96f19e4ac9895112654ca144c9d8bd2ae52c93a6a1212324c44a93544c7d177262558548c12229494327a0fa2268ca4a2220a12e23a4688ad10a24c3ea262ac948bd2764ac9c9252eea094327a2bd4505795f2c24aca194f1521544a927504d39252626545157113227c4e87512e2265a91a14f0bd4c4b29450be1ccbb87d4449797330e1945dc989352d2244a284bb0e29c3994f16689855d132c6534978b32ee37812e98a262a42f47b29624a4c4aa93d33ca6a4e0d14c4ab03e8b344ca586f0d12acb097726250c9596527a4944798203292e8996a26a244b70c13142d56709123441a5a0429130e94ec388b32d45ea322a44e8c128a2349294d27a4845594a26251537)))))))))
(br 102
(br 91
(k 7 29 0x1822d842d375a4b194f2b60d14653b14f4fca192b0d127e5194117b41452545105282254a493b55c0771a28282d9430fa30c33a760c4a883f27e29441485282959492321c4348af48423242c489214b52f09ba4235c4dc3050523254ca493b15e4689525e998534d10af264838a712a0925186925e26e8594345c4149d11909948529083894ac296a3a25a232214469a21243c88f0e22544c839aa62169989d44c5a8b1)
(br 71
(br 88
(k 1 0 0x0)
(br 153
(k 5 18 0x12d117534ba93529220aa192928a504415132724949e9552325848e92f)
(br 137
(k 6 23 0x535054c4bd8850e24f44156112a5444d498942194419214b48c88ca5e2324d4979775544b49702de8cac2534ab93d2ee214a185d242969654fc3780a14bcc393f27a594a9ac25152d49408e1ccbd9824bd41)
(k 8 31 0x124928909372ca25c49aae0c14849927a1574854d2aa5443c883a2e105495390d14d4242398791021f468890a9a554a49312d2544498b30988d158c5997341c485454ec49428a839a2c38305252a230ca2af6092a4295896a721e4379354fc19e1ecb49512ae4e525020d594acc115e2cc3ead60b1a421bc98a0a4fc4b8c316624ca493d2aa1e49cab6182284b916f504718abaa60909820d74853f2b2242b189090661d2b18545cbd9412aa1e45ca860c3484a095330e1e4378b92f645d2917b4bc2c245cb197b2d2104a889119e504409292625dc1cca110a4dc418170de4852d4741321d43d89126a8399127225e538b09725bc56d1710727c4bc5304ed0756c3c84724a4e4c31262cc7196b10508e4e52b15e54d19))))
(br 150
(br 131
(br 104
(br 78
(k 7 23 0x992c6ab97b12925c398e31860b64f83f17a0045085449c92b16c8309292e2f45092922e42c2287d186264c1097604284610b1a72036bd91d1721ec948e307b11a8987307e30c5e86114227db10928b60b6a184ca2630c5e9451134a425c9f172b480d49704c0821cc8d0f63c8329221270ce45c5e94e1dca3)
(k 8 27 0x7729c2c8310d64687d0e61a44584702ae9895924e5c889a8a8293e2922924092e292618850a7544514831452f45853912a2628c80c62d8732e45851322e5f41fcac9395bc9295123228c4b88326402d27c4a881292898bd2aa2e4398c32860ca49d05276265291c60e650c8c8830c32341ba6e1773362eeb9a2642cc99832b64eca184087323a3b816d4321621849c7f18c4884fabe216336899822622056309493e2e894932102a584f9434dc464428329313043c8130e62442f9862521ec4090612f2c666d131321324191907b4dc8e92e0914a4a70429612041a4652165649891928ca1))
(br 96
(k 7 20 0x214938939161424c5372962965193d0b94e44149a87128ab0850a4a13e2849713520c284939292944145093a2524dcb194b256494a392f27225d4913d1421423f8c52622264f8b914650cb30a110a52cb093d0b2264389390fa22e598a30a11cc4e89a97249495aa22625142564f9721f44193726a858e3)
(k 8 29 0xe61957b3264fc9393b18658ca58458e25085316a174338a314e55c6290528a27440828c5095f4c445d372e6116a589530e1421424f86a4d4122255311d409e98aa21a4ba81024f96a1ec679351229c84144a92f23a3149d86528529050a0a1dc9d0af9463883d88b29c12212a4f93b2c629c3b8b5284338710ea8c81c5311024649a84aa5216a2f82f8ea2744a5050fa0e2488268a122c2d48c89e262338458939172265a87d0ce2880f8c618a539320fe2324c4ac9450e650869272274b18b51023c85645a8ee1424ac9d8b316349ca491316c2d5190fe142b488117525444c9f1992b2a285387b24416c939192722d43a871264272538b328a1e469234b903894228c4e88128a1fc830651c6274408a325c0e642cb19426ec27c791462d4338970c20fe2b87114e6841d8691c64e49e95728a274408c52144ed25)))
(k 8 27 0x504c1132625252f25549e93f16626e24a584994c4a18810a72e418250a2e2829789b8254b94bd1904f9821a24ac8c9434c4428d729a17c59a722262ae9b92e08d274274609429084acb48593049885328619c42a8a0b925630c5295328c8c96a8592924e0519024cc9395926e15c53a4a2d44889d1314e42752128a24a8b8b083c94210b0e6ac8aca2e20ca19130a993e514a39175a4519a218ac48285570774c4939172e41cc45cb924a9589984dc99ab234a420a14c4628970971aca88832642e492a722c244c8b9732cc050ab2328672d22cc5e89710220d31146104148990d222e9c951274c11132c294a0a2162851d))
(br 130
(k 8 33 0x1462652926e52c9896341c4689b8f21bc4989b94b2ca4ccb196f0f224ca393e2bcd110726a1dd9706529c6b84098a2a2c2953016c991821f45398927621553494186948a30fa29c578b52ee624b287b2de264a994515b54559068a4a4dcb29590faa089d09baae44cb294526a5543789315e504b90b945c34460a5603b8ab9a250c59ab29b9292e65842521cc2b8932841825090619c6b8b526229d2b2161f40c14a52b28c2569291728a2cc3490212526e30c9993b22e49c6b979052014419315643e85913e104298a70ba19c5788110a2649d0d15a5210345571e44dcb93025cc2e43c9071512424c98128441d3b0958f2a084c90aa688b85f2a2264528b318a4954912b2c25cc4c93b17a24c429492169c84949090a2e44f873166584519812925cd19)
(k 7 36 0x99464834ec2e94f17a2745895524a4c4719450f62526089f2ca55c9c92b09950c378988e352c978a30a12b65ac5e88128e5949a9572964acaa95927250cb52a62922144a89f11a25c368912a62d44e94528e4d4379432ae305131262bc8b9212be4cc42d41)))))
(br 130
(br 97
(k 7 23 0x55c94856a8a4cc4a4bc88532a514578a51525b4344938ab88f2847304791ab08b2ad625635a6e17723d431274c449c494ad2744a40ba0acab9422a43d86713e9b87f13a2b868ad20a150c95a161a21425845189d28a4c52b2dc49d390a113b2b50d)
(k 8 29 0xc2a4e508b712e2868b86355cb492d3225844c93911e01dd3b2b54303c9295ecc507e1322685fb264b431893a664ac1a59113e26639896ac613e2344c811c4f92950c5f87f12e0cc4c8831374cc0fc7349c5151712b276969425289693b13728a508aba52266569a214a274408a92524e4294ad26623c9294624e2765292517c5984e898a8a8584a43995a42c4c8a91664e4478d121428c9c9570d125a45c479614dc5994510a2b4b4aca2161dc9f8a3286314bd93313eb989b89d2524e44ca22179312445270594e42849909f4a4b296117e23c599734344ec598234a59c13229387f1521ac988ab10d264b08239a227c49c1eca913e434a1166a18a191e0a69f80ed271cc5b4508b6a524fcc693516623c98a660a14c42cd0d1a24cd0b1775ccaf))
(br 155
(k 6 28 0x2f20b43d9651d2494578992946196927a44455a1a030c4f9752ba5252915a869252ca4eca11a22c65f84cc41a1a4b94527e505271661a44eca492718698873c4f15ea395926a4b495917)
(br 97
(k 5 14 0x47823d0b0ea5844e92f2764a44bd0d12f1dca112d57c33927)
(br 147
(k 5 21 0x16d24a68c2fd4326256c4454f27a14a524831525649485f93a106568692563454b1c614289917)
(k 8 32 0x17e1944f44fc5b8e32842828597e2be8ba261c614225a85a263986f14317e4184b547096a268b96b1434d4b68a2a8256c8d12d292584b69294cc25ca0a562ae5cc8b97f19e51c12532a51d2d1a28597f15a579a72d25b45cc9113e28aa093928656c42ca0a564a43bab214d16e85943282a58a4aca22650c95819d1357c3b92922e8883a54532a5b4ac95f2ca3149294b2ee45cab25e01944b94d1465e49ea5a2a50b10214744ca195725e5f965256a287713a4a45594a1492fc4b8704a199d2fd250e255c628d116e14144c4e9172664a4559422164fc9789d252888910ee4b54f04e8a1a8a8596933a1cc2cab0945286524a3862ab20af42d4d29e2262bd174b43b9571569893b0a28e926628c5b96927a50c948af2948582924a4a38fa252314a544c5e52f15725ea28899d205a9ca821294bc41129156514910bf4c50d)))))))))))
(br 133
(br 110
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 132
(k 1 0 0x0)
(br 114
(br 107
(br 140
(br 96
(k 8 24 0x9b8830aea3a4a4829350b2aa24144686f21a4d420c91a6e29ea48b6b484513520a308b99290bd4149905688316c4298629e8d85442d91d5a49a96d4441bc61a7204caca4a4889394dc2bcb909a1c4869050b320c1bd1d1114946d14b1062e54104795e3148d8b908d2b4106bd94a1945486e1262f51513d0872be2646285ca7a33d4114f27a23c6197a17ab08a7a6a0a15046f05bd4f594a993515aac90515f29e20c61af24952104091a444494a109357cc18510af33c17c870a110c94905040a4a63ca792e15e25c6314a29e5c85083ea9e21c82929102418a792510611a4990510e0fcb3020c7b20e29e4789320a08ca11722cc530ac95e50c9283f12646c8889b88f1a917ca108f20c1243085f11e08c1f86d19aba82fa0e4342044194a19a628b59724c84c8830b221cba8810431f4685610b609a5e841a4a24a49850a0e2be2bcb90a111a24c6f0dda6e26e8da22a082e45f30d45)
(br 92
(k 6 18 0x1421422829e8428de4349910529c2d86d1074b4265291521232848692d11e214af16d1c44144095a1414bc2b84f2d65a42d88712f41ca50ad20e5a829c992521bc57a9e24a2bd1d)
(br 84
(k 6 19 0xb4932194b30990e69191d0a217c1426791e2bc49848c8f224475390a12b4968a522a2c22f423d1d14a564919412be83885)
(br 76
(k 8 21 0x31a53c918508cd2a24449a8c55a4564b50b48da4347117f41c4453910716a414a084927a20ec68b2a6a23691853a560dcbdac610d2d4830b0a222f69ba4a16a2841e45a9410e24a4bd15aa48a883297ac0859969246444668cea4a41c52836a1a4e56d0b30e641ca48a712e24c418c321a294c09434b431a4093527a4b42bd0d08150ca988391e08e679250ad1bc2055f11b2da91a422722862cc2f95f1115a4d08c34dc62d4707e59c2845e8a1a220ca9688f2ce928c7a3624a445070a1a4aa781f48f0a124a0a4730732bc25d290a12d486a9211a0e66687d25a4182f4204af5a46288f06e2b446ca5242538b491112d11e2950724d45)
(k 7 22 0x48ca985391e17a3888da4a24c48d630cf53c46c5aa0e11e5641c54f2dab089b9254744dc1ed1b3342de838b523663c1ec8d95f2962d4839412da4acb988333c4ac41a46126a78a715ea284792f05f41c4b8af14333c37883246484668b529e44846c7b08d33c578932cc48466866af64288d92f294246a2833d454943989315e2863688b07e2e6288a1a9e2ba1c4248931164846f12164c33cb50b5414ad)))))
(br 136
(k 8 26 0x8f0b551423d23015cb31825095511a1665a82344a8925b42f8af11e4484494f54c1784ca460762ccad0cf099224928a715323c568509665348a8a616617c9288f08d3049383719e45491952123284a98ad3145842b4a296b24a214991160dc2d94f1cc25e4b83796a5fc299869b82840aed196630d3732e48d2d14f0449325a8c52c22b44a88b1262c254d2d15e23c2649691a28260a1a26e5142783f0968a64d4c09212ba48c2099e2bc5852f1615b43885712516a574948d512a26e478c314e22c5988d29a64c8a92112e568b6ade2c2a085aaee58c4a54f50c33c48c514479420e2348b095a5fc5994f16a43448d29494b791b0a149c9c8891dc0f69196b16a63c2c6a29411aa2d4515254bc2d57f08f2c6678b1a4e04794296ac212333d5707111e2b4b69491aaa785885a8b30be2b4a895510e33d2d43507)
(br 144
(k 8 28 0x4b84b8991a4b094f23a0ee9585a97a0f6264398f21724285e4972b44384191e16a9e88b0fa29e528418972045b49315e20e5e4b88af0de584b6895a5e17a274274969625544791b4942c215f2daa0a4a5888b1252d43e85116111559097a4a54c4e9392fa568a08505252c54f083af217aa0aca20e584494b54d40729283e8e22e48108da82524292838a2a4a5e9394f4166928b52a62744091b1d446c6788b2c28e85c8992362b4b096d294a11490b52e48909d15a2644484189325d0d05295a02155f5043a88110e584b923649cab92b1662742798f19e2b5072aa0de868d510d2d5050a089197a509490b94b4a984b92516a958568de1d44953523a53c8a94d0a12244390d1066281325b4a128a53462a8225686820a3152b2824344193253caf8ad5e42f5253040a646c448b911654c5a90511e20ca129c2d4c3)
(k 8 29 0xa10a120a918b318620ea7857a1a2941629196531e354448a529a2b4a992757c9785792b0da4bd150af12e26426e368cf2de294a113754c48ca2a6a15eae92f14524a3791d0a9a3aa789309330c4dd0d0bd0934949197326a0a1494b086917228a1729e96112b24c61a3a4bc588b60b662849a1a20a285655045051510508f2bc8e88d0e21f49a8bd22a3145694f0af4943708310507d474474bd14a5091521a0d24689205092506146c129531663145ca3a2c5411862644b892a8a142af9430b94bc938aba2a0dc3552b21aa49821820cf15e355572560a4a82b48d53566749ba4a49caa915162249522d40de25c979552921724c95e2f4a78b124a17a5a85e8da0d54949396127a204a092f2362b47710516a418a08af4341aa5a9522964acbf95f24c2645395503b96a92a8a9484152b20e2a457d2525e33cc689711a252868b52f65152d))))
(br 131
(br 92
(br 140
(k 7 25 0x75090a1a5b4568853164c8479062823b8790772944fc87051811ec694228c438c916a4ca1a5f45eca515a4e49f8a49651465a45a8a54f45052507d5854f10d29229650a8a3341472045a8a553c9f92314763c64852d7124d1d07711e4dc5091d19a61c91a0a1412462cc3894213248cd1ac621c828b514605c6693e12620a05f19a16ca12649f09353c26eb290214657c388ee10e4284f99213ec78861323248e94314617c418a711d2d52d)
(k 8 25 0x8f04fa0a25a509692fa908acaa252c9b90d5e48a98723a1dc3c828c5f30e23ca79631065381629c89329629c48447857126066a724c93e474ab949564a129a355251055ac2723894520a14248499146142ab84794f31e4aca71051324284f90e2364149e96d594595270a148ca492d50413cb516328250ca79792964ac9b8b54fc4945a98729e08f484af96d27a5349192725aa09152961429ba5e1714849b89c92f1714f4a59370a2a792b12149c3492310a13956490a5a0ee23d151272d417c63024ab22b290a0a24e1cccd063474c9105041a821268291e1944144349910e4f84c90a1f4c1))
(br 88
(k 5 18 0x83142568892c2668492d24745195511e254a48b528232417d21)
(br 84
(k 6 21 0x22216119205721c33a6e5993f08f14c458b708729c1f853ac649c4f85f14214e248444b31cc146439828e8ad)
(br 96
(k 6 21 0x25ccd24618c51825d2528228c4452309212e9383703f254ab88519524c298a11325984387d2b4828c914f48425ca5)
(k 8 27 0x678770a753c5b8a31260cf02f95a49ca087b284518b31614bd450b332420c3b8a7474284a79430b61a43b85d1aa1ec5b88b24624c4f2941f88d81454b54323a60c59a228692511a55453d3d20a0992f42857312a18d29d1110a4b51907b17a214890a108694e8c8d513abd829d0d0aea884c84dc9c8a74351120a56829cc9112564a89052c6ab859a460ce22c813342324b4449392362743088b086494ab99a1925a8a50a148ca2859a4223a498a310258c9f03247d5045189928a49412b514831661eca488513a2544993714619c6788d24e414ad0ad2224488b1cc1321ec38942222b188523a1943348d0991e41b89b8da5ecab8b30888be534468b326a4752311249c518b52824846498a13a4342f91910a13c5e9612425046a84194a2226282cd1929c4f90e01b99e3e88c97a28c6a92511629c8f)))))
(br 134
(br 89
(k 8 26 0x284908a78448ae9491f4ac94114227c4687b3244a4438852a21d453a3227453cad25a414132a794a578529191923045cc9c888a6e13225ca129a4144dd19137182a18a709ba7249c908332563d89d1212b4284554ad4943244988712a2b44694a57a8a28c324b50c9141444485290e619210a609192529b86494e10e5194d0a74e43a89d18a49452a3a0af10a484238a71264c8830a2174528870f21dc504bb8648e24a48f29a1734850508f474a883e8a108529ca3099494284c10432d4b90429721ec568c12524443388f11a25cb10239371ec4289d1621924492910e2e420c5098225c5685ca4a414cd)
(k 8 25 0x19a4448b9491aa4a44b94d24228a334c120c5790511925a478b514630c53823caf10635451824c9922e4945685194e30c388cd24e4dd15087214a886494a14a2bc4294926e5050504991e342a79820da20c828630fa49c529491462bc3b94225e2949094528696814a94921354b504846f2d44f8992ca17ca597710a2bc6093911ea69720538b725a8889f23214e3b885149454c313721c3992b17723c938c1060a326685c8a72ee5085aa9a6284a4b92a2484a097723221428cc115e4444b86094229467a3a17223c3246792716e444830a52829591d12a2bc6088d29a2d4b1))
(br 147
(k 3 5 0x14f25e4dc5989f)
(br 83
(k 6 24 0x9684285e9692ca2b4a485c90a4c87105b324c312d1923b86d0f610a448969668c821459a322d46495255c4651102ccc524a8c92924227d1d19a11e5784294a09793919a4b48e9252e4598af464a1)
(k 8 31 0x21c8325a33490854823a4394b2d258ca293f5245a54f0755849794314f0ad13f4749e91511d4148f24c1bc419020f22cc9b93e2568b88ba5a5c827cb92d43345a8b713e50d1117a8c88e8304b34644e88115a4ac5e8b52424b48d021d1d2868c86d16a4b49092e04b44298a4ca3225c4684f29e274368891261bc548c130c23c628a916a28c23d632da53c5e91123a3046189732407a50c414b68c91023e95d14520a5686d29e29e8e8cf12e4b44685c99a2f51907d4447708713e20c46d2d1324746094a091a5e6494f2bc588608504608609454f4b8932324829352ba1828e8918af1f4304711232145a8a311a2f51909c91e50c978b517a9f87b11233c4b82e447a3253c4489719e1ec770b3334528b715a444a1))))))
(k 1 0 0x0)))))))))))
(br 139
(br 110
(k 1 0 0x0)
(br 131
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 89
(k 1 0 0x0)
(br 155
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 132
(k 1 0 0x0)
(br 114
(br 87
(k 6 21 0x50c6a9210ca2841993118223c548468a7105132294198b9142142ad8cf0da8c9292425686a8c118c2655f25a192918a79561722a49305ca1a92897)
(br 103
(k 3 4 0x12f25a2c4a5)
(br 98
(k 8 23 0x5951914e4b42985c898a5a4848a88d07b29c830b51425944649199aa18509922f423c55883236888438c928c2042784852527255c9d9431922a48a8652625391b2ce618928a127655c29eaba824b490a3a0a08de464a315a5944291114f26430c7b23a23244851942232444c10632321d45592d3350d09909d861a4225e8691910a5c8811152643e9922b4548b724a11e434a1182142668bd08307b16e1bc9d21a23c51a2212d2326191a1322e4649430ce1bc53830c34992284548992225196a1461468c8a14751f)
(br 146
(k 6 21 0x9901128f8ee8693b2424c4969152e49a88d16e2c44b88f27e57c5492308c9722c49091123e1ec448b727e25ca1)
(br 145
(k 3 4 0x14547c51943)
(br 75
(k 3 7 0x4bc9392d16a29c668a3)
(br 71
(k 6 20 0x9792d0c127223ea192d0834fc58cb4a968c94d11922428d0515b25e558288892a4a2823a425c93522a2dc3d88d)
(k 8 26 0x50c50c9483b943182a791d47c30c8703ba5e1f52b0ae182224439850e256c4f051a5e3245589918621c6704ad5164cd198315658ca1a6214b2868f94120a324559634e424c5acc111d2246f09314c2c26093919a4f4a5860a8649c4c94218620c438d60ee4e52d09791f24e8c8c308329c558b520a142378b10464a08851bc4ecd52362b47709d906264b52b613b1923b8a113c1dd051194b420c2f05a8ee224146514773265043383ba3a324b6899464a68438c6454d1a3e23e544b1864a765948294513246c93885085284968514c930c23229ea1a6251843899454a71432764bc4290525a49c21c6f0c12841bd6722a56d8713914f49cab2e42324149686f20c50839a224545891a23e30cb7094a4e0b929c96a32234888b71ac1723243252f4644c8b112f18c3246b0e249c5b84694e10a508ab2550d12f18250d3f))))))))
(k 1 0 0x0)))))))))))))
(br 116
(br 108
(br 131
(br 90
(k 8 27 0x8785246b21c3d89f0ce47c9085f25e1f47307d0525275149e96d20a12a1945691112e4f50f0691f428d3923e12a9f89f12727e2492121c97a5206b1cd4d09f84949d151620b74b4444c542425c2849f2944248997a29c2241f5090f207f1169090929a1e42a8892941f4bd25a2423a852a7610921c9914924c0a7104870b21f49f0891161c49f9052fe5a49689313210e294b344c21c49cb31845448995a06b1121125690e45449c710ce27ca90ad1cc589aa0f6094a46938345294fca389495d2aa504a69772ca51c91ac620a0ad4dd2d0fe5dcb29475ac49d3d24225a8a84a8ca0d6398538ad0fe6a97313725a354b994f0fe9d84f0d50794a50f21c514b10d52f45b8ae10a1e421c21c7d01e50521c9498a52436a4e13d3151513d544524751513541aa4f9151c411c8aa722b4454a083ea0a548549420a90e26a8a11465b489a4224222241527272284a712122a84822c49c8711ca507b154b9)
(br 80
(k 7 22 0x7b08144c2543c9725942b81ed272142e4730b92443a8529324bc5883f84c89105b254528751a22c497a4e29c414550910ea1cd190e22dc2955529a94894a9e48420a939390aa1fc5b89112629c409210538651e460855116116bc845a720c65c94a20a44c538551261fc5b8811222b88caaa16e39858a5a19e294828b924e3a87107b15a54a3a122264538b912a47909)
(br 60
(br 130
(k 7 23 0x25a0974a4a494d25a5443e852ac24dca709923c18c85112132a084c92a4442546111d3546085385389f14a3e8550a623ca484fa2a5c85c85398a1fc9189f1325448c91618a504889492324744f885344474888a32d63544dcb08d55042321f527294bd)
(k 8 29 0xc514a5144b57b30a59cb892f11224c4f96125225a3e856a2a14a4a861023a5245856a821d42f696a2226e294bd0bd2ba2048aa12484184628ad3540ca087474b79190f61dc98a5a5687510a25a8a8a0abe4243f85294e22a408b30e22240d25e92a27c24418caf8952b44849194a1c4d525c3141312de8ca3a244ad2be5042a88912a2140754b48e89713e8ca120bd1a21c52d2128888ca2a18aa888a9322320692cd093548f1720570cf4744895a1ec2dc990a51144848913e22a5983aa221321dc8891e2224a54111d14c2956107d2542648103e95a2545989f22230823256921132524aa92728e5c4a8a6e584555111122544289f34412e294888b31329b97a11e8486288e949282534ba8551f4b90711224548e84f8712e45985298a22a4c8438b34b45e88e8c512a49c44c990c256821d190875fc9f893a6e1c4973550f))
(k 8 26 0x8710a23a5b87b09a1d44594922608f44cbd14108a1ec429323543449517216e5285198212224e4c8a5172304b30c5a1225e23a166255091a29696f1232f4a0a861229b843a264143e83f937212354a50265452121f5432da4dc6a88e1aa4f868a1e09f03f2c63549195a438671623045e86887f244286828b31622f48a92a0fe8984c94a0914b4a70bd12d14e48c319aa84a4e12220a3e8d523c2b415ab2a6e0faaf9152c20faa290513e0873449516214a40844c7d1846a8890d12cc3548e92d29c354528fe047474828951463544492122a51c8f06895a4884f46a89691d5144092311d67c9397a21c4891512129489a128c85280fe5294e2cc5888f112464459090ad1f424e4388e6a882a26a884546923a15c3f8810ea0d10c23297f1464444393d24e0ae828812a225a84915069264488c11f4528b113e5b843899246224a686d11623c4893710a474689131821193547d1c497))))
(br 135
(br 137
(br 103
(k 7 22 0xae8a52be5695124e1c43f8b30aa2144a4951120ad4755506f2522e459a4a1321bc5691d16e58458a2a1252f440af2119244589850f62a4a09472be544389270fe2044489510a4941dc973444b50903eac2474379732da2f46884b52726e21ca912757c4dc970ee2dd05)
(br 91
(k 7 26 0x14f18a5751d25248c23d15091204184770ea2a4608314a78a6224a511d5e4314d112328484862a0a1422652504247324a21ca511e15c5488e2c422482856cab14a48c98a4a14a629090fe24254d7d037a4a4c8298774b4264d108eaa62ac5295a5e82bd250ea414970b295a4156115b08a2b45092725a454b51532461149f8c122a2942951d1532a42645591222ab08a09211129b8b10a516a8288e8ad2842b85287d2042844151523c6b)
(k 8 25 0x1470ab4148c96724e848599aa2848a8b526e1b42d47d07d2b4aa83f94a0fe8e85e93714749c3f91d2363542a86f11c398b904c88e4b48e8893142642e87f1a21143d92712d20a5a83f9561292828c9212b249cad00f95a8e8568ee2e45290e09923c23c951622e4399272a210e5a87d17a2847108725a27e6a88b0ae1b43e9150872b45e86525e2c43d89520a51c509520c224e3f8c10a5119254264554953542f48911555c24eaf93f27615c60a0a13149d2d0a521c7905e912a884789692a5582f4955b417a2b88b10e5482cd050da5c8a08bd132378828b32844b42a4d52522545295129e154ad1190bd11c9711928265c3f957474af)))
(br 89
(k 8 30 0x17a6a92d05453713251cbf93d29e304870c61fc9194949c354ad22a2a25283545290527a4eca597f49d2909706521c52a3a17a49c5291d4c44f51b05689525c91011cad474464bd12a4148a91e23a12a848aa1224955f0184991a44891d13e2b44a87f2ae49c528b53141dc2686d27a2443883c8870b51c41dcc527c1e4550ca5c8488a510a1fc4a9250954148a8bd1091dc2056d08157c9f894aa22328d87133c046c2aa6e4551d23c5a87b1bc4c8952ae51c3f8a51221945095215a2a26a830a3209346421c9917227c6f0bd12a4b435527424464a51594540f25e82994a304488fe09923a6a95224a5084f567414af)
(br 75
(k 4 15 0x1164b4608fa5dcb993f2a22d4ad8630e221c488b7)
(br 143
(br 59
(k 7 19 0x1566288110a4b46788b182102578ad09f2942443ca2a24a455110d522a5b49187b19e22a9895925458812aa08b10fa9287515a2143d8c51aa4f43797a29e16e1c442875122ac8b92842545093d1a24dc438999723145b94911623c55a0a15613e6080a48f1225685695e494588a10b995e134a50c517c5cc7f0c510a2447109f162294579aa266314b917d48d1d)
(k 8 30 0x11915b0761124548d9521b43493b07925a5dca385f156568548fa1ec4c8af12a4148723c4586b08f1fc2545308c8be6782ad1d0d64ec3a96f2c22449490518a2c4b70472841aa2e4af1222c44288910262c3582f90e0dea987f16e9385b87f26246ca38af1aa1ec558c51725285b8ad55c2b4b503892721c49c5088925a2448e8d620a688138a64c411c6f0d52ce46cc502e16a5b85b91e2ee55cac8731224648a86b1253543f8b510a22cab15e4f81c48c88912a3449f1752b45e8a9a0a24421c5508718c224a909690e5b85b8470ad21c7316b1166282d49f17a2b46a86f14c4749d8568c51e44284fa7e0de32844896222bb86aab22f45889912a1128282391d17c5091e23a2944f9569b8628379152626ccaf91e1ec21ccf2ee1fcab88e96e14c5e94705490a2f44ca0a0992149292d13e354628bd49c5a84f94a2bc37))
(k 8 32 0xd6a798b12d2acc50f2194459591622b4102244e784b1262244398a2ac4c85488908e909314948572ac968628ab2443f86a92951c4c8a39620ab314204b91623a84993b10e2646d53c1cc5c91b0ca16caf8552322a47d12d0da2acb705c89f9aaa78470fa1b44f8b71e426e368c3952344908b115629ab691b1164fca480ec6d2dc4895100fa2883b4c42445f474c5172568548ad2141e47b23c6783f8b115259c5695e0790d54c48f1724a80892b42b9670da3e87724a57ca887f0e224c5489516251c5585b94734a2a4bc8448a25787b23cab8cf2f40c13149f0ca4c4998bd1622543549e95510a3045e8b1126a8a4e1122dc6794a09f11e1f4bd9670c649cb791b4744a8b90e22a43f93b21256c5794245418a2e48d93e304a48390aa14a27cb70c656c4c93f1972a42f8cf276828b5)))))
(br 130
(br 103
(k 7 24 0x47c488aea2627c5cd1d11613d2853912e1dc8a82bc932a622c2986b0ae0cca682e8f648c47d370b927c438971664a8284518be998238770be2cc2a87316e21c348c115e368998d112a4b4a68ea18228623a8987f2841a49511f0f24f96b13f2cca505291b2cc8e85d1271f50905086f44c1f4b913e25c8c8b723c25a4dc9385744c9985f0f22264a8970ee1a4518b308f1668484b895294bd)
(br 75
(k 6 22 0x1fc6a8204d514aa69290bd2324244c96654ca705e93d2bc6f0922fe3285e87f44c2cc5388e1669f85791349435837a6e0ae5ba4e23c4f95b)
(br 143
(k 8 28 0x771791820fa5b44594d1565288da4a524af0ea2143783b90e1326a8b5152125294e39b33161bc438ab1aa3582f9a231462c0f22942f91b27a4f8a116a9393307215435463152194b913324e5e84395d0fa4549fa2613e2e42525787f284ad9132924dc688c54740a12948e91511c5c8ad98a172548af2260de329472669d818261437a4e1f45e9450f65793d23a344474c516a48d2d0770994543f94726e15e3691311246c8f09d88a1f413e214a288a3785c90e224b788aa9a4d4549190890f24f42e4ab4cc4cc5e95e1725085c96a09f2045094a06f0f2444a4a664645c9134dca8844d151720d2528bd26e8d83c8378d5454a888aa36254578bd33610a314b90d51912041f08a902bb84491b161454b507929429440a6e1025092949ca704fd1d1124ec3a89693e265372c22aca285384498a8983b95e26629ca511d18a8a84cc8923c49ca11132d4b7)
(k 8 31 0x23a041232af85e86d1525542249923a14e0ca4c8498c23c9331131f4264d52bc57d230a727c27c2d8952464382f9a21131e4b92da4f429c328b927a3552511b1ac08e2e49f0772bc518930e62523f86b0af44c2cc5b0ea5081125995e0aa408c51221cc5186293e2463e85e8af1dc3a8a10451724286b053a7a5c45491314624c3aa2a15e2f47f0578b7a265390e3046f08e94a1d443829d29314928af2dc27c968cc89f2324f44495109f46c2545702f8f22542f10e354244438b9087314a08bd1bca70a693ea98a0a260ee6085b0ca9b83545094325a53821c9f4dc22a43a52124214b90d51fc29d130e65aa4e0254d524a46d1328a1429e8a306f27c5c9292825ac358b51a24dd274fc0951322e4d78b30b3494af0af4fc1f86a8be5b42bca125a534bb8b527a48c48caf94e9394b15613cb296751c4fd7311e12d29d5b))))
(br 80
(k 7 28 0x1225b91910222c4c81d52d1f43887f0cf2328d9512aa14a97947169242504588991022e43887f4fc5552727242448493a4a12e5aa2612533cb31252142949f0a55342129388496a15c478ab0a547c4c94125a5388c8af25449d3d)
(br 132
(k 7 26 0x2bc4392a24e0928f212e3e8892bd1908e154bd1131cca28b912f46c25a4ba2a1d44283c8354794bc3993d12a5288c8b39aa9182bc4091b2f49689117223c6f06a87d11e8c93e14f23cab06a8e29f823c52a262cc8d915172214cf03ca4e5b89398a02097126a4846889522253a4e25cb095522a4f45c94525a194558732b64fcb5)
(br 89
(k 6 24 0xcf2f4588750ee314548ad14623c8a88513255c11c9726e08905e4648a96a2543a89927a4745686512e33c2d54711e66cb990e0b526e3c94a11316a9393d24a91825ca719e4884546286f23a4b4a719e4f93f)
(br 137
(k 8 29 0x26e9692110249c5b8349220aa539150ea2824a85394a16e6088a91614e68885015d2b52d4dc1f5271224e4a39152dc4a8b110a2325287725e0474b4ab93f23a5787f12726e5387125c22a8c9231a25445152110a4e4a793f0a533c3787312f4a48e91b4945c85292d22a24c9a91d3146a91f0a51525fca889515a314a789ba7e2641449f8a91261dc3f8751aa2f44a94f2de16ecda5a242af86292d5046ad63054a7e47888a362364fd471354bc2952508916e2644a93125a578968af15a58ca3a2a11d2dc2dd2d22aaa82552f46450423cad25cab08fa420ca0be9695d0f6438b10873542b458a2a0ca112538fa22a8d843858a3e3983f91526e4fc1991b2de594428d51621ec4a8a62362952f0ad2ba5c89307f0fa1245292f25cb5)
(k 7 27 0x14d09a85c87b29c8d83da7e14c9196a938af26224e5e844a3a23a4785a88111e5b847d2727e46d1500f2569152a228d1f24a24c548814cc5a8851322c429d1b0e61d44549f2422545e92d2ac08c94e3ca3a4b4428b11522643e83c96e3149111d15e4b8135475332362f45793d24a8c8b924e454cf))))))))
(br 132
(br 131
(br 90
(br 106
(k 7 25 0x9194e21c598bf28607c0498d07d5f412dd7242704ca95512613b534352d21322d26555b22a0ba488b10a71621c4d104d2cc484a94b44b43ea4e12721c5f9720d11723e9692aa6343d0850bf2648a87512210a388d108556c3e84294e10e4485243524c5ca1a22a49c9d09a92e4fc979612be50cb483524e2243c94108e26458893152274bd)
(br 134
(k 6 17 0x9d8284994b4a68a507d26a5e8a196211c4f85eac614e9e84b4b743c5c81fc5ea86544238b948456c25c53a8e4f425c978b72726749d97a27c4f5810914b51912f0932c4b08472a28a8a49411622762849f0914b471)
(k 8 30 0x17d04645f246134278a90b61eca08fa5e83a98a5a5352721a24454d24e554b0804298a889564a89f2f2534144348fa484269490911d456cb117a04a8672924bc898b10e4d125c3142e8751c426a4384a92e1c4909271952d14d135315511612324bc628b114a49cbea2a28a17d4444293b4d40d24b97a49c890b70972f46291524e4eca492d4f41a49084b4950c52646b1623444b87514a0d25e893274524629152a22942b9110e25985b94204b8fe22c488a519f5fcb094f2aa21c4e94d2d21654853d07d29a1e54113e5595118a25a8a89192f13e2b93b14209e9512ac629152921246906615ca792317a1ec9da2217ab192729c3144e91929a0e6889151114d4538712fc6249e8bf2d25cca388a8bf25e51c9d8a510a5388707d43c4d5412da27451c990a7154b9)))
(br 95
(br 80
(k 4 9 0x8c860a862e49f93525a344af8a9)
(br 106
(k 8 23 0x995a41c4988a5ab6524b690d28606aaa94124c1cd7b10d2d25456f1154fc4d4a883e12c4745cd5143c1268e8d22ca56c9d8a72da314610a6a5e514b489921a4d49093114e8c8a293548c29c43ca69220e4a48b4a2a1cc2e83893a18a26995091204154b10814652d06921a2e44b8a731a56cae89d2da50462923242bf8ae84b44d12d17c5389d1844b59512d1c4a1891aaa5244651509121a18a968a711521c315195a42644e8a548408eada3a2464749090f2e485)
(k 8 24 0x18a8e87d09aa8a27a8e84997223a628a72944eca593d2be2451113508713a8ead214a44416ca696926a9da622622968ea920b494517467949475410428a52226288ea7a1264c94729a2e451531292878305352a243ca0a1a23a23a8885c94a14a86947292535230a510d24c4ca4228a3142b94d28229c14a6290d276454a094d12e2ccb688f1a229d654641111342d8930fe2143287b04d1f4388ab3144445f242524398d11824348ea5a025a3a27e4c49a893286124a889113a88888afe28a9d84e94e1562f8bf93d2aa5298a27a4b5192924846910d04e98228e549314ec4992d1a2408548a294a5a414a86a464c48c92d2221c4b1)))
(br 85
(br 135
(k 7 28 0x5944a86884b11214609644c8f29e25a3ba3207f1a53d13d5249f88caf61161e4532f44b47114f1aa868479322b6608a108f2444649f0e621c2f4a91721125289d0a39132f48e96e21a2955108ca8e14112f4752d2c25555b18252c5753927a5442f53112d17a89853d2d2642b696a2205f56d230b297a4bc1c488a3ab88a897229410eb28bd24cc5)
(br 189
(k 8 27 0x37e0850fc5084702f8c52724c58f13d53ca48b910e2b6cf91ea384b46921a4745c85329a4849893d292284b48a95dcc384654f5ac1aa5384f54f4b4918b930e63d4308e8d553c919651dc07f50ca4ade63c8693d22a5b85b83f11951c5189e8ee48c23c670e661d4b05f292454b49551420d29c8b92224749e9512c41212465e8919aa53c4888b22a1fc5f2e615b19c5396f0ee48c4b0d56445c84a9425244b577222af8464a710e48cc3911162bf814e3152d12a3482448f1522548505f2e453c9d14f2942d85294214f0be3f91927a5a41a48f1525e8734bc15b23ca68b11425ac5ba5a37e53ca39515cc354b492150c5c92f05f67cafa7e22a44428696a7e48c21c2fb3e1aa3f84aa9225a8c8a1b162849f)
(br 183
(k 8 28 0x2dd35051c8f29e4bc0f97a0be5b8612728c85e89aa8e19408f6acbd1120d4458991f423c930bd07629c8512d26aca89aa723f8870e61aa17a4494a26a4a86553511e254a1a3a0aa5c8608bba42264388b127e1cc438b94f4023d1917cbd51c9f92f2e617a8989690e2e4a58b619f475110ad92d2f42f53515222c5c85e8a92fe2e4429424444a87310e2dd230735a410a2d99f0ba4e42494b2464bc2dc731722944fc690b48be4981fc8f2262545397a27e50c17c8890e6149c89317a0bca589692310a585790b2a46b898f1435745e52f27aa298a14e18a29c3f274354a49132224f44f51954425a389132462e42a8c11622a45288b1425445b9112324f491)
(br 168
(k 4 10 0x2868a9312925048c91328a21a908a1)
(br 145
(k 5 18 0x434be8d514a3155b29a16c4e88b0ee624988b712e07e11ecf8770462dc4baf22e2a3873)
(k 8 30 0x14317ca094913f0b2a225ac53d1d13f69c575972f257c5398a0a298a53d3f29a25cbc8a31523045389117a285352929684554b292284898bd13514510e6289514627e488439132bad3851a2a12228d9713f57c508a74b452828d3f274a6ab61614fc51a722b6644b69490e257c898a117ac786296914a50450d1d4f4475771655fc22a9aa8e286868ad9490ee24ca1856d4713f4c4b094914b50c239771aa2a4bd0bd4744e89f1472941892ee474d79492f54b32663c4f87310e2e53d21a9084782bea29812c24b4bd17c398a398a27cd994f1623548e90d2e68c84b4d517a25ca194d14a2e45091d22a08c94312ca78b92926a86a94a07f56cb49772f44e8a912d3144549f0e6a593d4bc12d2261fc9c8b90ce274af87331eada7e4bc528971692dc1b98b2d6434bb94329a2864fd1561c25a9f94f13f594a09312264e45290d22a4f555))))))
(br 80
(k 7 36 0xbd04a82a8650ee5249c92108a2642e87b0f25292d13d25a5b8750b75d41e97a18438a1a57c9385393a554634bd8d12725a53513e21443c4e5190a533cb109a89511d29427c3e8422244ea1a564348753042745292208e8a7a6a3f8b2a322428988913a3482d92a2c4a69552fa1c44290d23c2545b8ad8d651c899351cc474a912710f294b908514a46551)
(br 75
(k 8 32 0x232232348a507f1230bd1f42d96914624452a3205297a554a69430ea1a5190bd25a6a88b594bfac603f94e6a89557c4f93f04892a2950f14724c50c295191c457cb7a6a030a425e8478d54d42f49912d2c48793f04d5212c2a39231824fc5894627c29ca51262f8a1a920b126aada262924b4878d11464383893a2824844489914a13a348470e2524439131625b81a5190fe13a878b726a244224c10e25245293f4f4505110a503703097a24c589692924f52f14627cb58b4b0e2d687ab6274438a1a7e2dd1d08514a4c4979351a244ca693d13a232499115442f5270851225144492727e5245191112d25515)
(k 8 27 0x1d48f1725445cc9181355b4b4d5151214408a50d111e544bf94d0872756505f2f42f4b711d1aa4a81aa6291e2cc184a91022e4908314d551c899310be54452b2e07123c4e8d51522e452abe15f2a26a93e0a9474cf0d54349384b41a51d2a245424c4c97f24e604be9712a25056f0ee6294d02691e5fc3b89693e1f48e9aa204354a509514a8681a2518991a4a692f0f62a44496923a33cbc8a0ab64341f52109905f28cbc84d2fa0eca1867116434498a911232859ade21a5283a9020d26a9272f408e91ea08d15143d88721a2645495122a2946a84a8a527c8546451486a9223a2e511))))))
(br 135
(br 137
(k 8 27 0xbd08930e54cb74355112e504b692f26225e54d5f0b54fc2dc5e925151274a9a0a0fe24a5ba9e13f1fc82ab61a22dc8713b1264bcae8851412f4c505948905eaa2908d112a5b9052364e49895b25e24d450971324345e847a0ab38a292f24221caa9412764c465d4d46431433cb719716e1dc868fe9684946291e17a679972c25484b88ca5a2a462ade04b0a69663c89d1221dc2f87b0a216c988ad8ca2ac9087f23c9192f0c527c5a9a732e57cd512d2a29383125e9590b52c53b0d596a16227e162a28fe2cca996d16a28a2d49c9312dc8d8cf2f42f49d05bab28692714d2e421cd14945445107f5bc15e5288f19e548b292f16a5254105ea320a5464ab05e9411e4a911921caa8afaba2d2cb847ada2749390d16a6a84953f27665cc78b0aa2156a49751725a4545672de574a98a9a4e326a084ec892ba5cd390a90fa5b51b41423c2cc5b97a5b4ae95508f2745a92731547)
(br 147
(k 5 16 0x2622cec09712465654b25e232a989ea923146796f2224b49d947)
(br 95
(k 8 20 0x474504d52e64445fd3b12561c679332925b46089e8499775942957326661c478ab13a50442899a2262888a5a232868b920a1510c22744487109a5494f25a12d0fa5bd7714a2ac8e9871232766248895146c4e98a2ee6a85485794a4844994925a152bd96d1212d46884c51120a46c99951314544d51732ca564bdb4e928a791b14a204ac94d276414998b513a2e53d055a3a5341f4a69aa2e29d92d34e8c89296d434870a929a574a08a525a274c494f28a3542142845d14d2baa889d25a14a3b86a8a53152506aa5a4845f4528fa25a4296d2ba5044b4c54644c42750524a4842b9591a22c44094d1729e8355512da204608b913a2d4b3a1aa3823662d671668c88c96b2664fc5dc6b2e648c8513a0b12bcb693327a2d4408a13163882bd192e62855b2924b4888aea3a41497)
(br 98
(k 7 24 0x1bc4b44b57725e2144654704390a4eccb92d12a8e91e2948884a8992f423c9d07962c23c7f0b65fc12d2f42547710e2744f95524a0d12ccb08711224cca08652620dcd50772ac4c4572222625b8a38b74f4166bb84ea7a8e8a085f2ce48c59a7e0874945b93b08717c8923c608a553c4f4b5)
(br 91
(k 3 6 0x28a51cbd2922464a93d)
(br 43
(k 5 14 0x5dc3d8a121a4fc17d970a92a23883dada4448e86f10a27454523)
(br 53
(k 5 15 0x2d432e59847a1a4f426a324448e87d14a1626790513a1665495f)
(br 175
(k 3 5 0x3541fc770892ac4e8a1)
(br 89
(k 8 32 0x4348d98b544a092f2c24c45454912a5b48292d2b62d54713e5bc0ee528a78a92b64c4b686917a1fcd512a4b48e83b95b4145a8478cabb83b8714f415217c4a95d2362d5470e25dc8293f25e62c4e91d27ad38274d5152b3824a869aa4449690523a2ce4b86514a2548714f1421bc4f8cf0be12ead8a8ace2d4a493d27e4444a8bd20a17a5349096d1aa5bc9f8a6a624f406e4bab62547f25e47496b2e0e2494c596d07165cd68450b261c2a94f2e209751c1d97a0c2438cb902534448479521532de4ba7a1aa688c114205f62c9d94f10e5a82f45f27653cb10bd1dc4882bd472940973549785528211ca691b07624a2a69e8a52365797a2443888759c2d4cb96712614cc391b2764bca7843547262244548b51e45089f2540bd65c4392e33c9d89521a8ea320a92766a911292284528b520a15e9e8bd16733d7f)
(k 5 12 0x950a4a1a495470a15b451d3d0711bc9685e9524742a4225190f6194888d110a48c87088a3a4349d))))))))))
(br 103
(k 8 31 0x5e85e8a524e11e5b5191252dca1059a8ead88c89d4b44384790a4542749292d0792f4a49350fe24e4395b0ee5fd050fa25c57412e2948c8b330e4e5452de2842929aa362369397b2f43a854d0528aa68a29272149d88ca5e13e0d25e94116249c5c92f48c4654f14d55467ca2a4a10ab489395117a514a388718225c124b71423443b94f25e1c49d0a90b75148c8a2ade2cc43882a4e494b4a5a1424645285e96f51d2109707f504968870de2dd0d0850fa49c5292209d23c5c9271824651544c5c42765299729648c8d95b2e69286905293a428a103fa4a4cd492da2aa4fd3515529a4d53d2225041f44989f12e5dcc595b2ce28e9993129a2624ea0a20a9688d94925e8e88a9254644f41fca8945494a09190ae44496a9e10a2aa48d3525e5049696d434bf)
(br 147
(k 8 23 0x1aa294aa85d27a2e44e91d26a0afa8e12eb499b0de8993d13d5ec9d8c784e8de354a995133625d430b327c519114144f52d0811ac2d244c26498b1a25d052225242c46aa5a67cbd86b1468a84e97f2d451d231533142bc51c5089d12259a9e4cc2d425d252ba14b26648cd50ae1eca0a0a2c2888b09422426051d0d14b4354c50d529225d150b78d51bc8e9490d14b450aa61aa1aa5a93e13a25c9099b2962bd3d16f20a18a4f93d25e5c8a894713e454b0896aa61e49e8b094215c470a4a6a2929298f15e2044f51923a48c494d50d52a69688c98a4c54f04e88ca3a25e9e92503f46cbd26a27c1f45287923254c91a762a46288295f2624d49294f2ba554b494d18a27c529aa21c2d49197129e4c4519512e44151505ea66354549152bc46c2d53d2de5449a8b929e4c4918970af3549113d24a554a691d13d4545352f15ea4ace0bd2044b4d50b52742f4c522213a445510a12e43552144ca7)
(br 91
(k 1 0 0x0)
(br 95
(br 151
(br 83
(k 7 20 0x6a84e8c5214a68791491aa4c8264d54b4122524c524a4f48ca3a1aa4656f0852e43d84e91225a4b81748513a18c3c9411124f49695e2421ec4b8890552950d09913a4543c85510a5144884c8fe2244651d09d5b43493d2042048e9a218a548529420692943d89d1424b4b5)
(br 75
(k 7 18 0x52a1a24cb992d135065435492a2454b68571024744795b1150b52ee5243ba5a25a8e896a1a5443e97312d2c65dc4b3544cc5a92116627c4290d0869455dc4094a16ab68d3afa23c35535093464354d10a5285250a502e12c50c711424e81aaa587111d4fcb08a1112a19350293043e96f28246c24a52a3209d5949f93318228444a42244af)
(k 8 22 0x535192860a28a6af9bb4945994928248c29a91891abe1aa909412364342951914522a0d29298a13a314b3a660af4643f84ea6640850d6515e2ce99a3a14957c8ca7a3b88e88ca1a508929212921fc6aa5a2863140dc1aa9289a972a2862ad23b88e8b60b6548a58c52462c4912de485730999aa23a4eab608c8ee4f4b494529a2324994a15c2cc8f1652e61f42b96729e56c9114210a434a196d48c50d490b326a9689894525aa086a87d2641c44952d27416c494a52a44b42f8910f6294498573154701f493142a38b926a2244c84294a2745993b06e27cb5)))
(k 8 23 0xb686f0af1651aa9296f2c21235b5494cc214c50975f4ae8b7a7a56c59d3527250459c9e95530e494be8d52e65251d06aa4a12c548612b25049a8a12de5f4d597323a968a48a510216ca693d15e3549694130ea7856c598c54946a95f34e5bcb99610855f45bd4f2a257496a761433549a86aa4a4ec1bd732b69085cd652ba16a4b8811565bcad84ba2a29248c558ce4f4d38a192313a4ecad935177494aa97d2c269cb9997415110b9a4a28e5b4b08c50c259c7d13a2668e8b38b389d2146716553c414a3a7a13521c9714f4451b11513a2a44f8998ae5749e88d96225c908a394a5f49a94109d44531))
(k 7 25 0xb65e93309f2722f4ae9412620729092e28e3f81c9125449e83b9568c8910d52c456cb49511624944894521a898389133045940850e49709723cd51562c43b93d29e44c60a5a14e21460a2a2e42f4232a38ce52c9985e94e5dca90ab2744345c942226454909332965dc1b81994e57c2665e92e4f41e46313a244588c1152284a5)))))))
(br 135
(br 147
(br 113
(k 1 0 0x0)
(br 131
(br 137
(k 7 28 0x13ea096d29e6155705aa9a5544b99730e62cd98d134e48c4c9414b427d8f2ee082a52aba62272b78b3a5e57c4b4cf1294dc4a4a8ae22ae8a82ce8a97919b53cb793934ebd95f2824dca8a9218a4b4ae94951428294937292908bd)
(br 145
(k 5 17 0x54418a5bc5884b95a59da30abace829bb4a459cd510525a358a496e20a6792117a13a4f51d0c523a414a5)
(br 181
(k 8 32 0x4385ca8a948c115212a4dc5c8e616c0ecad0994c447d2112d4445888e25a8a84a92201d96a1153549892d27da313a12add881162244570c613ac582e479079076438c118a13e2d52d1622f81d9153240fa8a99e2845e8b3815a439262ae4cb4662c21c950a628421c9113a8281f4471424148b1052dc14f21c3b1423f8438b525c1aa3e8c50aa2044898b1622b43545689317c5e82e43b1843f89d16e22c2845c89d414b689492e8e82b48292d2a21d89f0794540fa4f9721224b8b109f2843f83e96e13a298bd1163b8448c929e284628d513252864457555254a897915f5b45453105548a9810f2284b4b1665c4894d5743553155c504c896d474a78444b51221dc609310b61e4508975fc55d210569312324155d1520f26294f1292ba4591116a6acc6850a4265cc19794dc6b)
(br 104
(k 6 23 0xf28e95f0e254413755cb54a4aa8bd05a87930e65cc69772f2545612fe554a293104fa76255372be5c4b3a0a1aa6485699e25cc196f)
(k 8 39 0x2a219e888ae85e4a88bc96a10e6a9db0a674ce59c30fe2844a9ab0b6b16b0a3e2daaa8c58b94dca580ca438a515a284691725144994b2d2504ba92f17a5c43fa7abb8bc93d232af85751526e2f49e85c942679294ec13e0b693e5c55d322244448ae9724e4ac9452aa9487f15d33c2e5972964553b18247ca889db5657cd9852d5d5dd570a8961574aa89d8e261c4f57909d5b494b0a04ca763c8bd27a2849495716a14a4b49493ea488891d4845dcd998b5fc4f4a4b3622a57ca68bd59c4f4aa94915d26422c9f16a1cc6094b17933c1cd873760c50b52e4648a90f29d8c125a0ca488810b92746a8b30f62984a55d0be21c4c8febd85983099ec180952d4a88772e25045305e16d3b2922b41c4a482992a2d47910516a3589689baba5085aa522824c888b060ecb70771665041192e5bc4f54f)))))
(br 137
(br 103
(k 7 20 0x11228a2e49c92a30454892a9a5243781ccd12b41e4488891421d4bc97d2e2484548b910a4946493212e5883c905119494a50c496108916e5693941459856b022e4648b113255492919242525410828ae2dc9d01e46520aa28a91424dc5b8ad0ae0be4089d1a225cbd)
(br 87
(k 7 26 0x598692324844c93104ca528a889066cc592d2f665d412ba245051725848c84ca2a548504772042245f14125c5085c96d12e51c428b32a220a5698222a648a088caa6928b129e0a795725a5c43f8a9166c199734646482a9a2c227d152d222a4c8aea62302928c582b55366c9c8c947c29a9c84aa5a5a57b354454599512924e49891911225c29a8fa4a2848294a1aa24a4e84e96623e908ad10a2a425d2d105304bd)
(k 8 26 0x4dc5324c664d59411322c41bcc50b92d411c951a28f84555d2141b4b30895b42c455d2314d464988598f21aa8a90515216268a5a25a3325c9190ea5e4588891a23b84c8b114a414a108294d2624545888294a1c5291024949712d22a2a98709690e4649094918a6083c8b5182a38284730d14143452508e454598929722fa4483c8ee25c2463149f29e2baa229e1dc628d10374142a86290e584548a127415d4a45a8aa5689b9291492a63047723216a2a44f8c12322251504a9151acb115d20a528a498a15a90814a5a89754ca085a94231482a4a1522941dcad18a12a5a88289f45447c2f0a153c3446f0951fc1fc5289920a51c9b89d6bc532dc2749685ba0a17c25d372de48c25d210760fa238c51aa2ccbd)))
(br 145
(k 4 10 0x5253d25a5145e89d1aa294bf93b)
(br 143
(br 53
(k 7 30 0x2a45c92d23a04c96a4142d91905a1a43d93e2542e43b1a22244292d0e6238910a696a29427c608850fa53c5485b2548710205c414370871726f4ad0ad0ad1bc4f91509f1e4968b562c254238b91dc3445a87124a3f8378b52749984381f8952944c83495a0f23b84a93e0f22d8568de14a414a10a520a1e44f837a3a304588a1274b70470ee2244e84892a344d5)
(k 8 24 0x13e5c86292204e4593312d22a22c3146f24c3d8314b929e6084544718a4c860931344224a98c12f41826296b1aa454871620f25684f94a0ca1cc694d529e4cc1e49524a344244988a53149b8810e229824c4592911cc91190de2045e8ad1720f6388472842b4b588e8850aa4848a8ca1c41944701d95e398829020764884583b21c0ecb9051a0a2b48e87b16227c9d832a2a1199e04e3547f0a986f1224e8d109d05c8de495050792243e87b22a0da4eca998b57425a379154c49f2660cc8be489250e22dc3087b1261cc23895116298bd09120a568b114d11d304a111d0ca3f86a8328c21bc2547d11254c5b83797a0f25680b0f622c274531422c40ec5e88b14214cc103c8a69d95e0f64ec1e46a8a65286a91509d224c91dc5745c88708e0ecb5))
(br 191
(k 6 20 0x1ba2ce4143f9b330669c48a7a444909152bcd68b12ee344b78870772522ae8294110e4449d8a2a922d4549212de9b92f)
(br 181
(k 5 20 0x1a955c9689f1a224cb391915a266ae83e9aa252989252224eca29212d22f41ad77)
(br 53
(k 6 25 0x9716a1bc9294f133172464889251665a4a886094a2ae9c8852424b44cc911dc54c3784f9292324849287710a2a4a786f2d2304b321c6e888a629b81bd3b5bcaf94722a24a6787f)
(br 153
(k 3 5 0x1196e2b45289d)
(br 35
(k 7 21 0x43853262252252968dd20a16754d250bb93e9d82b48c949252a894f2642769498a31e9886a8dd65c252b399e14513e4854b20a4e45a89d8ad2624643f9392b257c578c130653d5125a25d3d12925a4ed7b13112e21cc18c12f68a89b87912e59cd12cc49547)
(k 8 26 0x11d14d13e3e84f90e22c13e60a7a25a5756907d2e414ca51534944a41192e316988a983549491d21c488415291aa5a4d10b52945ca6e20a47468a7a1a21782a5494541bd7b1492a6578438ee13d2bc5c894a9244496a8228a2a4909492a2455310b9149302b38d125a5ed2508c8dd17229a949af54cc28a2a424c49e95d22a2bcbdb0627a4742d54d34e444978d12b2cb84b53d06e4a4a58530b661cab84c8de2b42a8a919e13e498630391dc13e43a8214a44a761fcb30ab88e95e44435457a5213a9687f1dc2cc870bd324574b504447727c3f8a51921e41198aa78d592132e374ab8bd20a0bcd181711d20ab389703724c6ac9d9971bcbd9830feb7947)))))))))))
(br 140
(br 137
(br 150
(k 8 35 0xd52e6554608bd31a68c6e99333660cb48c528aa797917b14f56d8719e14f54c5b8a99a2b285aa2a2f6a88ad8b719e5348aa722a6c28a9ade14f534aa9151325f4ac92957498841c4eccf1ba4c4b0aca252a68a6aa25bd371530b761c988d557c26eae8dd32641caf9152f2614bd95b25c5751b05355d0ee654c389d9a2839371b754caa8af4bc12e554379535ecc78af19e57c9b94508f2dca7b4e13722a61c348995745b91b2be344a7b2e16a324ada420ee2dd25)
(k 8 23 0xa785a8544bd56caf89ca82282a68b319e5d4b4a4a2aa9d85785347910a2d5250bd5745cca531e16e5ccc517d17ab293b5144ec9104ed453145b8cf12e284578bd1525a4ad1820cf0448b55147d2ba535471455fc838ad32e63cb793b48451d31092a9a4ec568911825552f07d0c90312b4548d51255a4af18a14724a9794524c24cb509496a9d89da425d4535391824c51505e8b323c4f8cf12e2dd37020ead8f2295390c54dcb488b26209756c5599733a534c094149459c4ed375bc345750cf2b6978ad9413042bca0848aca4c4978a12764dd291c68e8dd))
(br 113
(k 1 0 0x0)
(br 142
(br 96
(k 7 22 0x294678a30fe21c24c3c8a310a2545e87f1560bf4cd0d086a3e5b8b9a5a3e8204b722c2dc6f14114a4f84f8bf1422dcba8710d6434569553441dd7b0bf25c4a49e8952da4dc6789f0875044dc971394bc4a4a2a762825fa0e08b5ccad8bf07714caf1ba0ad3442f54120e2c4b3)
(k 8 32 0x1aa4388b1222dc05b92221c8f0811dc6786109134456d251e5450355450be4795d1a233c988bd2ea378575371ac5089b8a9125294868d52fc6e84a4790794dcba8712da284a0a0e0792ea8383c94a2824486f142244578dd214122b39991a24b85788f92215e868a927a28a9292f6ac2524f497ace65c838d1122152cc96611e0ee6a8bd1ba494508850be2cc2dc6eaea0d521c6e8c51422f56713b6ac2f4378a11622446e8b71672a4af04391e27a598cf69c2445992e29e838b389d90e315411332fc244d14e409b98a1311e494acaae89f0fa2fcb5a9e4bcac93b152554a28244628811165689f156a98514811b4b685990a2a62cc4f93119e2fc8395d4441b4548bf166156838ea2841b4b105992ac285f95e1531f4bd8a90da2ccbd12f1534dc971371c41334dc68aa669ccb93120e2f4589aa3752d))
(br 87
(k 8 27 0xa90852b4459152661f42b45488522a16cb695923c558c121c5e8a10872365ac9994b2b6528187514d52724392d21a14c078a9a366fca583f2fc182b3b4e266cb92f094a2a2f53103b90d2622851f2964bc4c92d24a56c5992a11e3242f4079264b322a6a80f09922a47c438951a432489030a52568ad8c90cc588869421921326aada29e4955911c166928a78fa3b8a6892a8a184ad8ad0dc4b46aa6217a49453cd522a0dc4c95b2ac27a5b4a7898a5a5349c8b13544b45495a24a8a8a7a1a5f853c4c5bb2fd3351c132a394f17a4bc4f8152598bca2a1cc2f85fa624c88aa6614c3b8a7afe27cd512a16250856a8222c37a7611e49423d2d22a2944f8b12dc2f4569210a395323ca91222144f8a112a1aa4f4ad88559c4589896e33c60856a2a1bc5715b1154c44791b272132598a2a5a43456cbd1411bcbf8b58e22b6998b3a4a254b988b16e4b8dd)
(k 8 27 0x1071ba2cc932b22ca8a898a7623e688a913161445571131254264b11471ba5149792929a4dd2d1422ba375112449095310a494868b51aa2f447c0da5a88b15217f30e5a8c3a72304ca850916868b5a2a1aa2dc518a134e51d3308b1dc19286953152354951332f4454c50ba96a9ea7610e598438aa96a2dc5494d2625a49e9750a9314b38bd53c21a35421a5aa9e9d91b10d5bc3049eb02314ba8a924225cb39392669b95d0b513e23621a2f9332626145489ea424a4a9890ab60be8a97e16a4585489f20e6282faba16a182264bf12e0b821c2f931594ac86290d4dc2988b0ca18a565071654a43b85209ab988f8b52f410d102484838be0d24c97e47c2644d0ca0ee5588b16e2f46784992e5682646793d162a3953137484989290ee26e9d96616e4ec3f887162594648d512e27c955146e89ba4a52941)))))
(br 98
(br 95
(k 8 25 0x29a4fa622ba5684ca221543c8c107d1a29684c8d54cc2046e90718253c3b92d2f65142693a1fc444a92721264443ba2a4892504e91f4c4a49571222a42653b1824e414d051050994ed070ad0791f44089127230487191115244b49611525aca79251822294a214a08388428968c127e4887913727438898aba3741343ba2a1ba548fa0609223b86093a08a16d21d7d2ce1cc9786909d244890a22ee2f8548f21024fc3991111e2759705f57413a3b9666884fcb29524c4ae939166928204c12ba2ba8a96909d1261e43f8a64e44894a0fa5745283512d4450747425a488b31564e43b84722a57420e4c88726623e8a94a22a4f44509ca622a44292d4945155309115c6894151c09f4c49111211c8384890e2cc3f8ab15254cbc95d1a248c978791822149c94124a308b5)
(br 91
(k 8 21 0x1451311494b41d93d29e5141c5111114549124a54c14cab1071ac4394101f4a5026956608711dc3295b03e8f210c4f9711122944b4c11110a31e4a28656141e4d103aa6e2949141c2f48fade0f22444491e08120a3e89116b524aa83b90e1949e883ab61ad1508394a2384b4ae94b27e28c2393913e23c39a823443b01d97347c9292327e1cc2995b0bd22a478de8e8b505151d20423a5583c86d274448ad0fe22a4f8d20d2488ae89d41422a48873156144184b506d2b44a8828fe8f81bc891020d24e826a0a2542747d1564784707d0ab414a988926422c8f8ab2940ec1cd2d2f513)
(br 79
(k 8 28 0x585310d220a1822251d24a2548a88b1321f41d8530a94442a48f10a55868830a0e24cb50ab1123048a8ee2d24742d88927a4c43b9792d65148a91129e488a786e2ae05f59c911bc71820e5aa26474378772cc41c2ba8e8ca1bcb78c113147c9e9392a24a4a283b0651974742442885b2a21cc3291b2a65cd4f1dc17d131660ee438b524a9b84a41948712616cb492544c3b9151822384893111d1dc09d41c65c5f0da14491414559151374444a94103b8de2aca9823a222ba8a8a91135447d02b21c4552516a38c5701bd294f4489450c10c14dc488950fa4fc8da3a2a42388713d27261cbc9231661824e8e34141dc45a2a156244238510da2766096b29e16d0709b8de8884893213a9288391f24617c8d92f2ba25249841d1122a2644a8611a4535410911ac9c8e322611f41c8d8932ce55ca485726e8288fa4a5a972122528dd)
(br 71
(br 110
(k 1 0 0x0)
(br 92
(k 7 23 0x21ca9474839510aa1d49493d22a28854843951144a78751f48d88b06f0612ac4585317c4552513a0b62743e8690a6214458951b4474838910d21544287727a4e44589525217c92911204454991290e21049d8911021443085b2224544c9072cc45441ca90a24cc4c87d1224f421c9d22282836894a7a41c8a88b26e41428c3087d144264b30b3494c9)
(k 8 23 0x558ad8910e253c5e8931a216cc8a0e0a924444951272515370838571525146a87510211c3693b1f4950ad51c4ec498e60791525e8750b6354b68ab2a20fc2b9972be51ca306f3242ac204a924a2247189fa0e4dc12ca320a1465148a92246c152152bd8bd95a8e9b30760d2514449151563e844a4a152498f20dea890e26e414990488369921bc8886a8b62253124a1c456c6517a57c4993a01e4a31a22451d12a438379264445e8498ee51c1985b0a63244c96628228e21ca913a5c44fd512462babc92f0e34e44294529e32a1411bc3e8ab21d1d1692444c57f1b30fe61c2393925a0fa83a5215d2651512d16629a8e823a5229ed394717a57c64823ace08e828ab54c23a54a6e1aa1563e91608904986f2241388525a5494921c8a8c912a14c4c8b349513)))
(k 8 27 0x504829723040fa94a2a5949685c9aa0fa8e83c95a09b89325a4e44297b1e447132204a913a0d544c8e92216a4b46b0910fa454b588b1322a44a89d1aa2cc35a6211d1e4b894525a454bd88b1dc252554a29aa47422d3127a4e48294a262264b89450792043884cad20fa308829a2214414c11924e444cb534a1824b5411942825dcb920a1142d92d23a888688b90951dc5292311d1843581fd2d44c56d7b0a310a5a8c591655a0e54ca48e321c9286f)))))
(br 84
(br 113
(k 1 0 0x0)
(br 131
(k 8 27 0x1728894b28e56423ea08ab2965acb79510592d452a0a2222b8b107920a2b44e9aa13147cad86e4e41aa9da5e4dc4452303714135460a42116968569a223e508bd13b1892f609e5caba0530b65c93e16e558ae8fe23e4445055b172b583f86e31222c870568d530a654aa915624458bd10a254d283caf6194488459564784485308723d6d16615b354678870a12745196d2226883e83ea8a294429692fd1d0a51053549914112d13224c8e8851e41e47d07d1fc488a09562824584287934422ca50990c25ec6888b06e5b44fc6b21c4541ad052d45eca891d2842845596e0fa0fa6797a898308689aa44421cad11623a3e93911d4c4488a5142554af8b528e5454f)
(br 91
(k 8 26 0x8291104d2bc8f08f1f4608cf4743887504d454a484b48f254554a2856a0a23e23a4148f2ca65c7307f2544744494f06d4147d0bd48c27cc108e95e414cf0af14127e54cb093914c988b129e1d55114d51c284828d608e4382c48e95e8a8559a28982841450523c910810810408f21f43985707d1bc8f113284bd1131545f50511d21c5152305d4dc2f4991621d444c6b12a14510e8999e3442f43522a928398ab102264ae8510ca1021564a8d64144f93716216ca504497a294488b10ae444b5)
(br 67
(br 110
(k 1 0 0x0)
(br 182
(k 7 25 0x26e2245c97311d53c9896124a23a4e8611a24789906a3043d8750ad33c5789514a2d41ac274225051f43885107d242528910a515a4c83e83ea0a0fc8a92d4c4688610b92d4bf06d262274a996525a5dc5786b28e264ab93710a22c6893b06a1ec5289f16a6a826847a3a484a386aa2a2e43a86124a2943d89516a344b3)
(br 196
(k 7 27 0x8aa265048e84791223a9b93311d44423d0502683c912574829792ca4848a9aa2cd25079184458449a233c4f8215052fc488454d520a184928bf2e44543686f1c42b47504508f2647d0d523a3048888917217e2bc608d5116265050de23a4093a05c91d1143042287b20a3e97e528ae89d23a20a0f47d0ea14a4f91125a224688b30a22b4898d511e3588a905022859294bf0bf274899560b92fcb5)
(k 8 28 0x47c29408a8f8714ecaa9392662255126244c28a56a824dc2744ec2cd13182568952d6574458b515d2942fcb94141845c84791544c388951162d49b9aa0af5445eca097e2cc4aa4a07d145494bf26e4b424a5f9051325049688f1acaa847a921bc295312265844a8408b92cc11e8294926217e8a95a20a2b847835aa22149d9aaac85f88f1412e49d9310d65143e85293a25456a9e30e30e47cb0ab64eca488536e69cb796506f4cc3897713e15a1126a82f34e5dcb28711e44a9150ea2948287d11655c67a3a09d2fc20a8995a2443a88110515a5c89506f2266a88294a14aa7861cad34e22c9287d111274388752ee55c4f8a520a33d1d0a893e5ab4a1aa59caa8b52921c44c90528e4dc9d87d12a514428bf06b44cd1))))
(br 155
(k 8 28 0x12d10a444508990a25149d8551822b45a827c5aada1442d5051622b8dd2fc1783b08e22c518930932cc2cc6f0a89722b44c44e95116d2142e4d565c5e8891ba478a0852823d055056d1324845942b5513441a282a8e132158a896a53d13047a0a10a6788917a2cc688811325742e55525e2c44b54d08f27c4e82394a53c2b4584b39492ba46c608ab10227d411225545f8a52ca08f44c529162cc23d4f15d34423d3347450468a4225a5a85c88e91e244d51ba09d20a5c8dd0dd294558891a24b5256242cc63)
(k 8 35 0x8da0a33c44cab94929e2f49d87d14220a5688292a3445a86b03d8f20892761443991512a17a4c8f22be98844b124cc5895e053414cf03987b1e43f8d5294358d111b20a534bf1052b42956d1422d4470d55ec23c5f82e11e15a5086e22a20a9293315653c6787514a2745a9720bf454911ba1663744e9050e62b48f8a115620a5f9150b34ec358829222d468a5aa383450527c3540d549447166344b09552be67cc58574afa4a4e4a08d116a8994919e2ca5353b11f4b4bd8678bf1025c85f8d14c41b89151c6ea4215a888b683e97e3751d))))))
(br 91
(br 137
(br 41
(k 8 20 0x4144e82b49954c9c93112215a4c49c94d242bb898aca27c8382e9ab0ea114a98992d40fa5a8d20a092107922ca28da1f46895a13acb96520e8e8224734942549084e9421d44c8568ca4e49299e0448da9284495a1d429a9286527423c5507f3443084e92a0da1fca109d0794842a83525a55896a0e1410fe4496a5e81cd252764dc2a95d08b2762643e84f2d43f9292624148e8ad0da27c1dc9112a528224b50a523a4c4969250e2ae84a91d15e41c449254a48297913e8a8528309424146895111221a4889f13a454c1)
(k 8 25 0x4e8a111625a4c8adaca2541424ea0a25c434ab12d11e20a3e8871e44a45151d20a59491151142474d11290a228a40875484ad10d06f2745e4a495b07757467a5a0732754f07d3442bc992f40de2849d0fa156578cf12d25c2250525221d2501e52920a0f2bd9212be25c9f95b1410865544b942264ad17a2caa3a0e12d1160ec378952f423caf13227c9487510e11e3988e15e224274a128a2a2829292422453904a90510e27c770d22ac2449d12e6081f4458ee274474c112e27ca504c8a987722c558972b4cb894a0e1d45290511211cbca2a04e8fa509551123444c87f1165148a89114a5884596a12109d0ea294458fa28422cd12b43f8568c227c284349152640c2a29152241a48f09d0fa344b889f2725e4aea0a1a24a92507d2c4504348349322a62644592a2a63a89f10513244839b2e1a25888684f92e5095f0691425296a0d21e4508a53046b))
(br 90
(k 3 4 0x868348d69d925)
(br 88
(k 3 5 0x2ba30a3a4e897)
(br 71
(k 7 22 0x95026a6e5b48b4ec1983b11d16ca48135052aa1544c8751cc134372b49289e97a27c56c4b49c91d112929052bc2f4449561054c45e8a20a2414838890de0ed1501b4a295a414a48790955ec8a9250c28e9510a22645790e15a2bca105e8962bc97)
(k 8 22 0x8b0fa5749c9452224a45595f0d24a8890c21bca089f0890872b44a87913e4149d0c12761820eca0a6e15a298230488ad14d330af1cc15a9b88929e134518ab13e3e8578448ea26e829232842b43489d13e15a8a94a1372249685b1461943e871057a5a294608652542b46f09692a5097a02695a5049686126227d370a525453c918de358458af04a8d298822a0a284a78575fc4f4488a50a2224284c107d0792542756d09528c274a50952851f13eb98ee2642b24b4218a32461b4378a147c52a4a20a2ba1821ac9f98947c9e8750915149c92112e8e87121a494ad9a206b1165584a89113a5284dca530411d4c48b1828283e9055044f8122568ab4746089f1842f42443c95a27cd10ad1a24b8358a521a2745689714614a2449189d2d24e4a592127a504a395f2a21c4770e6508528bd26507)))))
(br 142
(k 1 0 0x0)
(br 168
(br 63
(k 8 36 0x454a524a3242ac43a8e4bca08529622641d85296615c21c242a283895e55c308b325a2c4429552fe2428381c4a528241496a7a4341d88390d1335fc3094124a4b45f0a50a521d4f15613d294869220be2b97e22c5189f3541aa2fc5ad151664f448525294829112241cc4942f871116504839aa304828ee0b518286858a4a0ec968ab0ae508b995b29e46c25a1f43b8932da2242897e56c828ae99255c2694f1464cc4589f3543787918214a59a620be6889d8264bf14653c598d12b6224d523c2ac1dc648ab23c398b507114c2f8d114256c6797a0d524a5286f21a2f45a8d125c7181125e9311164b44987107615c488751324a47d10e16a2f4d129e14c53cb314f23c27c7330e2526784b98211e578868972c4484ae8b116a528e30598a12d4679311123047188f41c1125aa2a898dd)
(br 110
(k 1 0 0x0)
(br 137
(k 6 19 0x12e25a3b8a12bc1b95712221c3e8d113e4dc2b84f9720ee14a678a113e15c3a8970913442e4870972d50d0af09d4348f0b107d192928b54547185a8c912d4a507)
(k 8 34 0x4e8134b524a4dc2d46914f1f4598a3272554156ac8530fa57ca50b617e22c8511524c2d45f93a10a1e48691e282678494b52840ee21d152bc2d5492e44ccc108687922a3242528f9152d4a48a12e49108f925236554a594916614c4e93320e4dca096a889210b528215941c4289327c9095f11e1aa578cf0b605e4994551f1072d49e91b26e524949692aa4e4b594129e4ccbf0bf06e2bc9d0af15c2e47708394a4488a9623046886788f28423c6f0990a3a3e6a8610ee1bc458d12665049c94d23653c3e9373242fc3b83c92941c4986f19255d114ec242494869aa9681123b8512421bc3e837192578572b64dcbd12e12e0e325c3e86f1922c42fc2fcb92b6369aa2242242647b12e1f49c9332942e4790b90af324870d51d4654be89697d30a1dc378751662951529238c4496926653c3c92222a9e8c11252f531))))
(k 7 29 0x458ae99e344a08a107707913e11b2f46a8b123c3258b1564cc378648a60762f81b4770dc5cca513b61c1c455aae1ec5095e13e3590747c5a823d4512246c3785f16a5982825ad452621f4408d106e4145a8a1156244c5a8e27d5b13125c1252ac8f13e1451e4950ab2643789292e122528a11621aa2cc44a2a0ee608309471565aa2605797a239130968851429293b24641c898ee3045a89153c6e8e3))))))))
(br 138
(br 131
(br 90
(k 8 27 0x9e8b905c82953d5444ea76a58bda3e14a6485ca0a55462822c9f4645548294b232595611550fe1168c9614a4594b712e12e2fc5c9550d24385f91f2c49689d89da3e172584628952aa4649f0c51944386a92e122968c38e61aa5844393a0c516c968692dc112525510f24b49f85b12e2cc5b8870ae1223289318a2547f04149f3123543e88915a24cd78872442f84a8969222b44e92e294538b94a414e25454a5a59cb889326a514aa94b4bc3544e962938a590d15a17c979191262e449d4d1922dca485292747d2114d04907f585292d24fca882452d2744b48c92f13e6a87313f2ac4652112124e4b59509f2c42a4b944c1c420a4fcaf93523e525272522744153b15a4f41a4c52e427c7b09d2dc648a58b91cc4b9550992fc49ce19af2b65dc8f93b2e643827d291fc274b115659511)
(br 83
(k 8 28 0x2b42b50508f9271e42ad5f25e6285dd4b35415aab92708e9566290d4b457c97aaa08157ca58ab13e3541e51310e8c894ac61290ae274978a59132b44789f1e463d1d1aa2261b894ac6c3856849c4293225491119294970a297254825a47d3157425c770ce5e4c38a589749c3a87b03123c4484d12d2ac4c97d06d2e423c7912a1569483fa1a12d4bd1305592747c4b90d2421224793a1728884790e6489c89a8795148e9872c64a450d2d12116551496a5e222988af84297217ca58492325a427c9111210a3f84290e0670febd8870ae5a421cb92521acabaf258c96a76071242a18b495215a9a87f12d4c44d4c911d314414a510d28a58d19654bf)
(br 76
(k 8 30 0x2dc479222be434a597210e528cf8b73165588c99e1724f85283fa4e4b8b106a9725fcad94921a254568850fa1e4434a52c2514192a894b13b126988792fe56c515492c25f8b710e4a4245050cf07b47d270a525c25c64aaa24e348c088fa628c82b5274b414a978a8a6a4a4649274840b7314791522b44b8ab17289aba1aa1aa2e44b8875445689d2c25145845c8d5244b495511944cab84ea4e2265452d0568c9244b89554a43245c89d97e2dc4389f12e2ac8f9022a2354b0a0a16552d215e45ac988989921fc5b8ab13e5e49d8a918a2c511)
(br 100
(k 1 0 0x0)
(br 174
(k 8 29 0x6513f2522dcab87f0ca22c9093d51458d3130e1352fc9093d52c978528868931e51913126a4bc8fa3a0b947c888712da5252702d8a58f22fc52a0a4c49789895b464730ad97e51cab93d11f49d7702fcb909f3547d15a20a52871182194b89310bf27a514a48828b747c979272daafa7623a5245c92121a2743885f15a1cca5b22097aca24c88a962528285faae0be9f8cfa325584889795646569149252484a392f2c649c499652ae5a51309111d08f414898fa2b415a5597e434274d51274652d0ab093157172558a594a2b45b8fa644b4898a3215689867a4e1b82792f0fe25a4587113e2048689d14a6442b5192d241458c951664b86281fcc511e558ad2d223e8c92710525c598c697e0f25c85ed05156464a389724e1b90e15621c9691921a23d55)
(k 6 17 0x2e627c4b49e81f32266cc38654fcb18cf24e2320d282abe0d6bf85588f13a58c1992719e5c8bfaaa11e1569f8cf52c2b44147d35e5a4909192be0dcbf98b0ee23c97))))))
(br 143
(br 130
(br 153
(k 8 21 0x3b83b95a3542385c8ce524a18a9156286ab88715f38c1191bcd518a1dc4c4af8c52b45348e88e23a559230812946ec9a9721560f63558726248c8eb5215f2bc8e98110e294918b90a24b4889432362ee55a7a12215a49cb92d4a70298ee1163798211d6642a4b3a8a1222acaf0c51dc23a5caea27e2bcd525a15321c3bb2e32e8d8a9b6e172169172549352f2a28c51aa604355191715258705308e90ead9822862868eaae5f88c9271272e43394303b21cab88b2366782b256a8a3145a8512224c4b7)
(br 152
(k 5 18 0xb71725a44e97b2ae1dc2ae438472324d43f8a51573243552703e66c354ab2c263c5c94e132478cf)
(br 96
(k 3 6 0x2a44887f095314448ad)
(br 136
(k 7 20 0x2b49194926a4f49d8ab2d61a42bcc907b18cb283e8a18bf2a64e83195a28a938952e414e9a9590c623c379160f649ccf0b08bf5749f09385327a66c49d7729c4487313224c4a89115624e4f96a17e2d47f0b90ee1564393d3142bcb7)
(br 64
(k 7 19 0xa28918aea4eb08992b6464af8244584c515296a9259c4b55312d2c20b6a1a9a16b58496a8e13a9d84894519149c4c88928e2aca9a364f429d790c912d0c42d8a50b91e429c870e617b3145c93e23c6792313d24e5b85b95618a5f8a3aaec0866d2716e44cb98ab17e56cab92329224e61d455c42dc2266288b16150c61d270bf1cd5d15d2a53f)
(k 8 26 0x15304ed7951429cb395314657c4fa4e6a84c8e622c29457aba14a2488d91e56c7183552d15e59caf95128e4648d89926a4ec0de6a8650b62544c84e8d21ac9a87b0e627ca9a4e06f07f354a7156254568e313a5a862972057a4e6a96525a474439350f61cc7181f24616c6306495e314918a909216c558651c62e45505f4fc5ac8f07f15e474bf19e2ca14e8e96e15250cdd89f0b619238ca517231e3e86293a2dc2dd1d29a4b423c628a523a9f80ee438a529c29cc92321cc3285393e2a42d8cf15f2545ba4eae9220b52444e8c532e5e4478b70912ae4fc938b7156ae8b90771942443b9c618a2e43587711e568538bcaa2b085c99e65513))))))
(k 8 27 0x3f8bf2444ec5e454972304588409221562d4870ee30e888ab8b567c2fc889574cc4345f9921334448f11133c21a444bf30e29c67967495230b946c5145493512355c8d88893e16a48c3798b19e4d5590c923c528538be1725596728eaf814e324ac97e1fc55a2221ca38952e614a8695e2dc286544398c10a721c61caf0a8ace8d9730d51bc294ab0a72425a84a99e0a894e9d953242304588cf51c4cc8f0a527c2bcb743430e16caf94a5ed6b29a242aea3218a988ab89f0be5b4b38b74fc31471a4e16a968558b91922a214d3245452d302485790ab574569610531fca7064af69285398a0ab0ad314a708e6044344e8d52360ee969970ca38cae87d1c4b08538fe30458b0e246494c38c90be59cbf9474fc4fcab9a324a5fc5787714a6545896e1854b4538890ee51c224af49c4fc5c8c923c2bccf44c1728996925e1fc9893d26a2bc5493317e64c29d7b1131aa514be9732b659d3f24e5ad1d))
(br 136
(k 6 24 0x3f96a524a70b52a4cd85b15a48c4b4970af3242653f16233c5593d23627661cbf2b61722bc5a9570a91ac4e92512a3145392314333cb494b0ee99899a3a16a5b8b995b57c25ce3)
(br 147
(k 8 29 0xd515e10e2d4968af38c2d4a1ac215eaa93124a28664496a320828d515255c9e8a6aaa0ba3d88294a0f6a5871172538650b6112464ab9661cc929492bc5aace25a97829c4f49d2bc718710be3144a8a6a9226a4c8b525e13d38c43a5a4942d885324286579490d69f829c2a4d5172305432622bc9f15f08296a14e2f8d265ccf92f2fe25a4f82a5615e44148514938c2d4890a71723b85b15325a27c5c8d52621c46092116257896a4a15a2545290518a15e15e3c94e2d51912d1192bccf95f2425fc3293f292494719928984b42f83e899414568c944c999260ad20a5b4608b14644b96b2664946499e08cabe0a538cb527a484a7146264b59331165543e87191959c8e8730e32e429c8711912350cbf8b327c2e52516711c4993f053a862c4388b927a11c908730ca5249289f2bc4145b29633d3b)
(k 8 33 0x15d0971922fc4892121a0af13514a4ba2655c8684ca762e4a58c95742c68c8ae29627630e4ecaba1a46458cad94b2be55ca887113a50d79152314bf1435cc89819286a8a4b832486935286584af12e968649451a40aa869561729194e2322fc4b8a191925a44c3f8c143444d5718a37a5e0a728a11c388a90fe5dcaf1265249d8b910e55ca58559c648c8b02c50d22623c348730fa27c5592325a9788694e1aa32425d132bc1c56710e25e9085f9522264851918a46d2502ac6a9350af264649392d229d1924255cafa262264bc6293d2b6a293f0bf48c4953b25aa382fc2765f94732e59d2f25a38cada1a5249f8712ae57c5495918a9981ac972dc286978cf16e4ec4396715255c9ea3a19e15e8ca62085048a6654c3053d2364a49c9712c24c44cca195e2669a8c52a29f8932fc1f4771314ec8c89f1c65e4458a716e44d052d60852fc55d0d1c629c3492d10d2e4b5)))))
(br 141
(br 103
(k 8 30 0x4744645e91d12e5e43a8470e21fca88d38489412844dd1913e5e494a6a5543982a8bd2144854744c1bcb309689744c5095e2328f85493a23a91850a7a2e4474a51130b32bcc909994a28a474b58af1722cc304c91474e499a6a28e3f83a92325aa78c384ca6e8c85c93a8682948994210a648a923a4652504c88c8fa5249692113a8685684e8b12a51d0e2494af97e0b311e5499703787d15e5a4514d12a43449133e092c6843a4a10ebba262264b84894510e5a48f94b1464cd190a910e5f854aae0fa27c488a9294514a393715215c4b8c612d0d15753724a26e8993947408e9f8585412ba1666896b17a1228891d13f4d53718754c4b547125141514584b6ad234447c7d11f24444d7911f51c244a357c1bd5729648c2f49b92e9389f8a4a8e66cb297714627c244970a11dc478b310e2948e9570bf5cc648fe828dd)
(br 95
(k 8 27 0x13527e6289f8315372a45887f474719292ba47ca8a2215a5c89712d69c18a5a4719290fe5b4af91923e4b51161c578b524a3545296728e4bc6e82e459ca3937172354911374ec4dc9787211c6092d4d45b42d4c99851c64cd3b28a27653d1f32211c4b82ce61ca98894ed852d258ccb97f0a553c9b91125a38c4b94e8c899a3a2750d06a8b92146e89d0a29722cc449232722925292523215a57459a6e374a90c915728e578fe0aa24c4b88522262ca389ba3e1222948c8991121b4a90fe274b513b282274688a90439525c8dd30426e29ca52da1f43b92527e304308d12824449c8b5314968304a2a6e18a9fa3a14a304a393d2ca5a4a98612822843b89b972474968c515e11c3f8d158d05)
(br 143
(br 110
(k 1 0 0x0)
(br 87
(k 7 30 0x9505d5e41dca111e4fc4486d13251c5387d15a82891105324284a5060a0a49c872624e449cd5021d0530519113484324631190914151114520a4e85385f25a4e49089d2922e46aa7a25a388b492125a9285051306527e2944388112a304559331222e48c84397913a478e34145095201c4ab3049c8ee51c4888ca42274464c9177156968378828b91dc8714e6bd0d)
(k 8 28 0x192868b15a44e8ad17a1cc890f607f3241fc828712429a8330a8a1a5dd3729e52826a43ad257c5c87d5049685298213a2d44892d2da4e44494f28a0ee558c924a62860873122294414b503e2aca90a10471564ed0d1c61dc6094f06657d190324828ad5a5131bc1721dc3a93d0e2224b686b06d2544e8b1252608a11aa2b45e8b51921f40f8c599b15261ccb8ad2d651ca98a124a614415192924e49a84fad22c4609292941f46a8bd1bd270a915724e18a9b88292721c4893944c9e84494a1612521b4a894f1acb903ea0a4ecab9422ae908e34fc414414a9a4e53c3b96d15a2ac0a74d487224af85398a4f444cc917a4651105c8a726e51c3b8391a24f42aa0a4343f8bd25a464568c923c2ac529392424dc8c8a9182152304cb8fe12544ccb87f23c252539224f531)))
(k 8 27 0x10d1c64f4a7829d472524b5130dd21a38c9989f30e8ca5e11c91897abe1291aa3749290d2bd5127e2d48291110e3149b8464444e30ad0b3182575051852f4354a50ad2ba244a78b91bc2f4c91054fc634b4b5e4c41924ba5238d131ba5785149cace9e9870d62d49193711309baae444598c52724ec96a0a2f4d787f1132bca48a88d14944e44151910a27ca2935222226928c527628a968a129252c91b0a2824d45e87f15e52492afe222a78a094f246525291294c48e896896a327185457f2722d40de48c5523a504a397713eb792d0fe9e81bd29246978dd29d27))))
(k 7 27 0x22cbd1024b8ab0a0a0e3f83ea5a48c2284587521c5c92f0bd0e668825d071a2868e316614c10e5591926e8f81f4a091f15e5e82825cc890ea5548ca6a4b48692915e898812ba21c4896e2262949d05c94a2ac9f0af1222e4434a533c43444c8b3240fe41c9a8751a23e9192625f85e8b923a3788e88c97e998dd))))))
(br 110
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 113
(br 131
(br 114
(br 71
(k 6 16 0x36a5a2f631ea2a46484444c523228c112308b624a4fc9190a06d48c909190ea508508ab14c829ae46c5391f)
(br 107
(k 8 25 0x9a88e91a4b498a0a4842e41b4a516328c2da320418921e4468852421b45752f28a4c8570ee13d2303b88887ea08830a62245689091628c429572ac28ca29211164b82643685b25a2f88b28a03cab98f09e5ac468ab23a23ebbb0e1564bc4b48d53c23455c2352d0990fc5193924222cb5a3e07e55819d2f3145ed2728e25a9f84588d29249cbd9830ea1ec4088510e51cc399f2fe20c570ab53c4b497062a462f848c8d12e278a5a3227eb1a4a12122c4c86d2ae28ca1)
(k 8 25 0x1271192464157b1922a45f2820dc908a32ae1dc3248ca3e1314b48294b2365549185085b0a717c91af614e9795d0a723648caaa8222c2849696a05b29c8705b9068f80e23694206a8c8ee16a4644f11f0eeab85a9465284bd4b2aa4848291b246464629252924444ec5a8be4b5450a114e4745a88b24a4f817ca52b21429886285b932a084491619c4f838ad61168e855919494298d214623e1dc4f94a484648531cc20a41823e4c906a08c515215c508204a113221c429792a255c908b323650c8294e28228cc904648347c828ce0eeb5898a4a0551dc324c51422b44c8a92d44ec39889116524969050b52a4508458e229c1cc3327c49c23a9d98a11c548872ac0a14b4a0a4e464a184b2c662c2b85f0e61424aa7e15b1525393f28e5ac9d92516a46cb38b308e52c2b91f18a17ca187353cb9)))
(br 108
(br 132
(br 90
(k 6 18 0xb782ea5a524988492c212d49c5ba4a16ece894afa0b724a969312c25056d13b2341a4c507323a22c4b8a71122884f8b730c1fc9909f0e611a3452d5342da988b713e534d508fa965bcbf95b12a17c418a314e25d0d)
(br 160
(k 6 16 0xa112927c5b846a4623e479311662464489eab627a284228b72fa1e44b85f5544f56d29212e9684a94e12aa6883)
(k 8 27 0x988b1494869432b621a46886a8e21a4f84fa3e48412e49d0d4a4255110990a598a4b88692210a538650912cc5886a8971125284f86198a294a106525a3551f1310a73545290618a2952509292e31425cb717c18a1aa3f92e2345295f49d230539aa24a4349723c0c13544892a4449086aa4a2dc3c93110616e588d15b428425c27cc524e17c5384b90e18ab7853a9ea192d2da4949f88f2528e94d04fa1a23c4191f11a2dc9f921262444b695f4f429c29a5393d087122968a30ca144318450aa1d439a1a12a88898abe4844352518212723e244a392a4449086512d4f4988692cc30c4f8732845889292d29429492a3a214a8821d1d24e4849887f2aa1469285091a07a4b90d0691ecb88630ea1e4474b30752942143887b17c2851313d1424449d92a27a4c4650928b30aa1943a921262439712aa18c9f8690a21e56d314c9)))
(br 97
(k 8 25 0x8eaaa5fcb528257c8f86289a1528d94910621c478a71a20a92d43389f30a564ae8790774846888714e23c9ea4a16a6a88f8970b1294a888b0ea21c478434b448c96a1a1422d44b88f2544948e88718c162284538b71521e492a5a4848e88523620c8f93f1c42d42d4971aa11c3390d0ee50c2859b14e44cad98724693829d2d1621dc4489711e03892a96aa24445088527247423c57c91a7223a9298a23e48c5395d1aa49427d1b2aa868418528a718a61c33a7e4343ba4e23a2852103b93e1ecb532412324246c16ca72dc9d8a92265089092d494a884f4a92544fc8f0b711e8685b9a22824842554324647c8d89c92523e5755f31505)
(br 90
(k 6 21 0x1420a716f4149da3a24e29c262509272525b93b4b46a8539665442dc891525288f91a3146889515a484a690d)
(br 82
(k 7 20 0x16e9c9512ae5bc648972961649384b8c931448c9509daba47446ca741429c92a7e27a4c49f91b20a32492a8224a4f44f8971824e49f892a825156d1231394949793f2b41055049195529e47442a3629c608ad27a4684ed5d27a544a295515a27c4588d2526a84c42b497164458a590611a8f84aa0a122648b318d28410ea5a3a1aab385b9431522345089f2c52d)
(k 8 30 0x4bd230a93243241a22549714e04aa5a5344b9925742a86716e544608fe21419cc50ad1e41fd0d0ad11a4352313d21a4ca4e29e2784952325a22c8d82b54f23451a3a0434971aa2f8a928a1644aa9e23483041a3a478a0828d274b51f0234a944c969211a28288d8c927c8727e23a51482942145344a0812e53a6247405aaa9a24fc5892f08d47c3554111e5685394244c31621cb686b1169691f21a4ec9494112e2cc4793d1122a49ca0a15a2c44f8d525413149c868c3a3620c2789f11e6a95527e4148993916252c8f91d3243a846d0523e52c6489f2142b48293126491)))))
(br 151
(k 2 3 0x23c6b899)
(br 132
(br 90
(br 91
(k 7 25 0x164214538511562c48f9a24852d29a104d18892fe44c4343485d25a11a4b4489a244c27c58a46a48b18349a2928948b18d24a8322169a32fe06cb6889226689212c22ac1e94908311292aca2924e88f98a0e62448989d1862948694214d47c8d8a6ac62844b4830ab524b4896a462151d11f29a51496883092484548912524e42e85b0d2254274a150447c99)
(k 8 24 0x3447f0d52248989121a1924a86494a30c5242d84286a8671a47f07e27e1222044b8fe08caa86888d152348b312a9681a2af8fe224aa8950ca49c156214890f60fe9689d0ca254691662583fa1a11a2e4a529c07e1948e90d0b2174a703f19c518951221cc2b8ee26225c558990852a41746912d15429d1d08e0fe29d0d02721a5341f85728e0a757d3131e4747717c2045489d21a174348972844fcc523e02e84d47c9a96921a07c7f15625c4686a93217c236268d629c51830c2341f3545289d2422c41d48123e2444a8970a62ac1fca30f63b8b6890a5a5541dd4107f3243d84693a25c4c8b10f21ac8685f1862389a84a935494488a713a2646908d0ee2ac899231354942f89523a1aa1c847162484850651022445395214d4b486877296174428a92842744753b13b2341cd0d24223a508a93149f))
(br 106
(br 100
(k 8 23 0xa72c6244af95118a44c8d8afa620d890e9d94727e27c98a3e5042aa9d92313b4fc8996f04d46cc09472da0b69ab1a1311526344a84d11a314a195110d5053b17447d7304952724651d8d23e52ca1a5a0812442448d1a44eca589126a544a195512a8886289512249c9f86710225a548438d214a269510a95340b65291a14a248529720c623c2d9232cc1845489190224448c9aaaa27e989512ba44ca70688a71fca18c52a24d4be96d03614b1fc8715644ca693ebd8244d112a42825423cc524e1068f84b16c4287728253c4b89f27423c3884792a092538b329e27c494538fe13a25437155244a081688d24a5c8c688546c27d0d5a44444e85d29a4b521)
(br 145
(k 8 21 0x15f29e0b7434538b328e484970d22be8f88f05b29e4e84eada16611e538ca24a8883f848a964942457b11e124909452be558c68549551562743458d57c20d1f28e12e409210ce9686b94f63c2544e8a51521e43f88913247c25d5518a4345cade23e1435ec7f0ab4b4689451221dc53c9708f0fe9d835c7f16e2482485222c2be3f94e14e0b696a4e25a9091a0852342347709a1744e90d0be30c274912420ee4b93e0c11dc1dd0d33e5a45f40bc339272fe3b91a166c088689a29eb98bc8d25bc2449d03b8fe28aa789e4851b)
(k 8 31 0x47ca0a9666c9285f1ae4d41fca093f14a35ca78850d256c9a88f0692444f91a22247cb28772a24fcaaa6211ac683711f274a29132520429722956511a36aaa84d0b9184a48336bd94d57c4895526a5b4b394931e53c27d435e4d089d0b96342225c98d5bc24a608469720dc489a211a554238d713a23cb9ab607f4947901ac8d1fc9d88513a2d2345650971e4524910672ac25cbda9656c9503fa7652cb688716e2acb39062864c4bca8a14d5154715514302d14e2cd631726895b0ce2a43c97b4a45bc5ed4f36216c4198d09a8685b94912a1e4b68831524945c88126227ea394106e4a51f4b42769884293a2f68f8690be4a44912d08fa5a9289a93a584c284d14d4c4aa8c50c550521)))
(br 98
(br 100
(k 8 28 0x12e10e2343c8650872143b8fe23ac0843a4229eb989d27e1234449d8ab2365542ac0e4954746045f19b4944b8c323c4849189e0b611e9e91d0aa234429211862e4a11232d25bc4948f4341fc4a82e8b6a3a23c1c48d05f2548d90e30c474b91421465a4a093d0c64ec5095f2740e25289d1a230c50a1a24a90a3e0cc8d24ec8f0ca4c42085d0aa1c4b88730ae19c12a4784f28c2f87705a4843a87f0c62acc18b914a24828852c871fc5a53b03f8654eca388758cb884e95627a2542a9472b611cb189d94b3369289711d2aca311f0ab4753f13d44c0e41ec8523e4c4d898d2828d85c88ea221fcb888d48447d0d0b921a13c3491312a1744687b2849f)
(k 8 29 0x4382847f31a4c48888ea8a24ebd93f4f49c93511d24e4686951d28c8d89da52282908a286111a2e89394b2521565748991b2fa4745c9426084842e865146604b9887504a295212423c791112365b4a28b912a44c4389f23a49c9d0a949466c0874441551d2760e4a095651c27a9646d1f1112421fc4d052cb70ea49ca128a4749489724a0a090e5588fb1a0e4a29c72861349295b4ec24a1a2422ac9c93114546c3b84aa225b44ed25092ada8faaa13d23a329213064284d49899b14126aa589d99b12e4d51d2349c846a366144756f06e6c4c6860a8a08d2b29d90a1a2b28bd97d31a264989412722a2a284b9455bd1113502291a88a4213b474a098d26a5949094511f21479097222938a908f82d84617232a3a4e4949310722daa289d8874344354124222621c9d17b494ab0711212b60b64a91e27c1283884d21a4c47f09729e50493a2627625c9d03da3a4a49895547c27cb928523))
(br 134
(k 8 27 0x29a25a538949825146b83f90e26429a6491e142b98a305f2ac24452b3e192278b8ada17b4b44f450982224cf91a1565bc5096e0a153ca0a9218216e4793a2f62f6609412ba46d3b1230b753c1924888d50c50c5f1432942552763c1414ecc91ae24e539290a158c0fe50ade65c2857b2da29e5b89d5fc284b88a50a160c1f935046234328509662641fcab0be2748512304a9925748d8811064a4325272944588515612228c8f0b335c50c5588d27427a4693214a3c88909116e50a3e08d0be1c4c111e28c558a12c447c4891b09d28c1356d27c05b27451a5a13e9d8b796d1cc938750c947c61856c8d29655494a86286408419122dc28cb104393a558a10be13e1c4da88313a5b49391f0be23c94965244d10235234ed51)
(k 8 30 0x1720388a72e49e87924a1951d262172af88111d4d4a51a214a4885ec325234749a92a0c947d6909f28416cd70509924789aa4214a23c5594d27a5b4b495f5145b8649520a19272745c96d16628c9f85c9568e827abe11e5086530423a6093f10a2845b89f554050cd153c2356d24e2951d23e1726b8ab14527c9893a57c3f8b713514a2aa928b327e2842be4196e23cc10b911a194a9033638a4a28cb395b286604608912944a9352aa5b447cd11424f4b488f32435d214b4344908911124c4aa8951724f46495f15617c2849f2c423c9096d0be27c58849222174268918fe28c4894928a53428492a5a07747451aaa57c558410b21944d4d10d10e2469311124b941)))))
(br 141
(br 92
(br 66
(k 6 22 0x11f234488a312a2a44e83f1864644b41223447f0165855f1521668c86d0a78fea68919425cc9f8549061c450c5993f23248408d2335448d1d13a1525694e31428cc9)
(k 8 22 0x2a41344c8a492d11a4950547c274c904f1922654f0c948c2b4368a91822f86347f14304188d2d52d083634a48d20d25989105a87e18ccf88711a1ec9097f1463b8a78992841b44884d4fc0fd1d15a2742844189e53847c47c6113230c47c6d21c9f89f96a0fea498f1235bc3b84719c19882848c8d2748c8469525449a8829250fe9689508d142528b194613248834441491234d512117c18a4b4610692742a94904d244c90ababe5cc57d2316150ca782c8f617c5148991d1aa9a8239520fe1a408ec38ee57d3b0772424941dd3125a246af94f52c2340ce3f8a891a50d4923258c4882b2cc2425459f2ba4749a9432fe53caf92331419d3f15113b634990a6a0a0fe968a923a4d4a11051194b49a9251024749d88d0be19c6a86605f2641a54b2ae2744686705f1cc19c950732843b8c347c52c1a4471020cca32d49f))
(br 97
(br 159
(k 6 16 0x1e43d88b06d23c6489d1351694741a50514e524609250c5354bf96d08516a5149093a4b890882942494938a916ed789a8a90c947417cd509e304831af4642dd1f)
(k 8 23 0x6494916963c4b44b44849d5a44b44d24a0954b4d50d22de828aba6a4b8c786a29e2584b58f1dc3259f086922485190d519213e628a106292153d290715c45145ba0a11e4d41cc9f4ec5b43254f2a42451948c18a344971622a43c8ae9922b4b78a7942bf83145093b08e5249693e354b503543515282896a322743545929e2aa929670d54c45886a96a11c27c5a8790b517ca090516e464c504f0ee2d4a104a93a282898a72923243884ea4a464488b10b74b48f0a11a221cbf8a72b55f10d08f2742386913221a508a90f255c528ad3044145684348f2425b89d14a2d4434d516911c2dc5a8d51a42947705f18cab8478e229e548a7afe418ab8c910e08e829191221521aa6087720c20c5289d16253d6d0ad48457cb711918a2853116d2d415aaf8b719216a6284f8c218cbf8668f82d46a8792fe5dcac94f11661ca195708ecd93b08932527))
(br 71
(k 6 24 0x1225088d0c961c7313252c918971065b45684c9192de20c4b9825248e8a304298a3048714e23a96862a1a20a68825cd11dc8f8b1)
(br 82
(k 8 25 0x4341a49ca4a12e20c36a5a18a50862a6225a5391303694e8e83c91610d4b4bf93f0921e4598530f627c4e86911229d450bb94e28c9108708731429891146224a903b9825885387741413a6093212e11a5396a09a56825c8e99221ca28910ee434508ad1162645390a24a3148989d10a224418a123a414488a91622b4538b52dc1dc3148c89712a13b2d4628954949f1293041dd270b529298857c3f106274628ad11a5b88f8928c23188f8462324b48712d10d2d43689715a2446086216a25a468a612e458468b50774b48c9350713244b94f27e538990a71354b42c8912522646091f1a429c5a88c9124285b51944cd5)
(k 8 28 0x15f04298a23a4f88b2822648706290e448429a22b44193f0d510516a2b54905e5b821d1313c44c7706498a8f86a8b304b9aa2289f4b457c07e9f94f09e5544c8ad2dca106a8b323e5a84f14628405a5b88322624652cb795f10655c9f93b4144ec850e212d27cd505949c2cc630d50d54144f12721a8f9a216e4e8a90b509e568b10d52642466898210a43850916488488829a24841f93524a4fc28c43a3a1a41fcb51272145489715a12d2262d55f2fe4fc44c4f24e0fc25897354a709120a1aa5a86a96e28c438429322a45886a92d23a5688ea1a23262844cd528a2c45a8d114f4b4a1838a3a434214c54ec4b4c10d547c4342b4c116a44c92873096abe2869193f19212e438472326a84393b31421d1f49c5f)))))
(k 6 22 0x25230cad4749387f282194a289198a2465c8532322326a925192042a3ea58d52aa4b4a28372b6474898912d648c4193f0a623c50956186464b71191722844e9251235b499))))))
(br 143
(br 107
(br 114
(k 5 13 0x92856ad255c368611162642b44a8994441b444519284465210ad4141122e46289524a57c991425194f)
(br 88
(k 5 24 0x99982484a186d2ae4bcaa89114a28c5b8892262a4af9350f2284558ad22221a68919)
(br 132
(br 106
(k 8 28 0x19d07117310d16c9508d2e442a660be4484382618c2149133e266b59561241b87712d29603f254671721744087328c5984e84e8690ca554429122e43b8de1ec2ac54855b6e6748990625a11a5c82dd3327e52ccf9472544095e0a34349902246f1060dc9f96e4a44c83987e19c11a998d62cc3d87748c1c4598af13228c7f09108750c3f8a1b3e0fc69c670f60fe5997e09d2ac62a4213a11a12a9689d112296959460fe5789f8b72444fd4d0950b71fc89ade11a525510ab12225a5193f0c65354309513a5989684e8b316c4d09113a9084697b2da28c4e89126505)
(k 8 27 0x1024282dca310a0fe52d4d24620a9284a8ca286224ae91d2c24c56f266688752da1c4608830508a329a244248af13a829332da3048d0a35442dd2715250415209d21c3d88331a2a43f91a2bc459823442349111216e3043f8870b963cbb8a928c2dc7905192a82a2a071152275154e44751105989d0bd98254889156414b4a2a5f84693216e544b78af0c64f43a9292d62445192d29a4e4938ab4342465b822a9996908d48c9f96e2f688956142398999162466084f4a11ec4f4370338b6418509521252ac9911d0aea7a508fe09d3042ad6911d2223f97e28210a2654b4840bc4fc928850ee4e4af92707e17cab252434a391d28c09f8c251a864c4348558770ca6888b06e2863f8a108d24aba8b914b09a574b798118f4fca893126457521414c5))
(br 80
(k 2 2 0x568b9)
(br 76
(k 2 2 0x89919)
(br 138
(br 104
(k 7 28 0x146102144a58b927e2bc3c92a16e3592716612a3b8730ad4d43d87f09517244848a1a0f63a8c10bb93d29a0b4c391327e204ab314154338790e21343b8af2749684d46287128c5792301e8651021e4952dc255131721fc3d9111828e83c97721413a44cab29a4948892f0f619c6093525a31428648a4e2cc8e8de20a4b49791d2664446088522c31519)
(br 140
(k 5 14 0x25a2349794d10e2e4388830a522c5349117e4145586f)
(br 97
(k 5 17 0x8ea4627486886a5a2244586d122141294d50d52b44086f22248499927)
(br 130
(k 4 7 0xd50d516ea195714a28d41)
(br 65
(k 5 13 0x1721aa14c518b910a24e90855a2227660822ad615637a4a0de9684e8c514a4448b)
(br 27
(k 4 8 0x2e433916244598204578a92962b525254504d5)
(br 170
(k 7 21 0xab08d0f62fc4eca096b2b2594579712be1d42554d052608a32422b45752d494488890488aca662249089a1a43b8af0fe182244888c517e4a8468f60bf504b691d2b25fcd393325e8989690a434244a094a4585791110a50cb5877116182968629561ec5b848a1a1fc6f)
(k 8 29 0xa6822d5d29a2b4b996b03aab25ec3394b1525dc9f94921a44c939434ccc107114c318a68b911610e60a822d248d510ad18221c229132440de438ad2dc1bc6aa222042b45789d14421c378ad314574b493328257ca893f1aa9d8a308d016c691bc1348b2462341bc229211163b8b92566284292209d12710ea08de4fcab87735413a6a8aca669685c92a10a22c3545315e52862838a4a51848cb929a5b48e9690a09722a8854443545c8929165495618210e45911125254254b315e15a558608822824491d1220af504548b31561dc9299f2d21b44e91a0de0912422686d24a1dc5791615a4a87f2e421ca509d14323490849d4112152c6f3542862e49186d242929111125cc2989111612216cad25e4ac7b1254fcbf))))))))
(k 3 3 0x14613a56891)))))))
(br 91
(br 114
(k 5 12 0x8749c504992d65a4518c311947482892aae2325a94f)
(br 108
(br 136
(k 6 17 0x4f49385f13e495093145487915a15a4890d0872462449c8630e62c44fa3a12712555cbc87133e214ab23a43513236156578c3)
(br 130
(k 7 15 0x5249282a452a66495130d1244578a111346c4750d0a093f1428990d5b44548ea9608d3149f94d03991a534991562bc314a527a23c344910c30e6174524af14a44ca1424474a685f0da164a8887152354156469a24352d08498a23521)
(k 8 24 0x91282664928a91321cc112999392da4d40e655d7548c938b144c28c8e8d1162244c10c554424a24e4888f272264ba8372dea58b10e655489a1a152908345152664c492a5a27c4b45695e12305d494568b12a28983706d1845794b0ab4c449caf955266a785b23a0ca9694a0ad14a4c83f8a514652c989150ce4496a0fe1324194d23a10c3b8c10f22c4494a912221c3892d15e3443788f13e61830d0d29a226548a313e2829887110e244478af46c5549692726221a618c52f22948d9210ab504af857a9a5086a84890621a18a4351527a2bc354910832940d520c8d10210448a825584189a2c413e86a5a18a6886294328428611ab69565d4a39292d62bc4f8b11424b51d0d525aa68a68831a228c8e8b111a2ac132299421a4898559aa25a5296a29a5049f93124a484234c51424a457887122304348a546d09)))
(br 132
(br 88
(k 3 3 0xc14b450d23)
(br 106
(k 8 25 0x830c25444892a3445289d1460fc318688c112d2145295f07a4440f54110d5241c55d12d5345440e4d1234308b6a4a2663451508d2a44b49d2ac29a41a6214621aa09230fe534378910ba4483ca4213e1225b44188509a5bc3385f0fe3449895521a15228c61a9a4496a10e28c348490be1dca79231061563f863123282af92109a1744f98a07a1272ac3fa1a1a25a9252623149f91b0ba94857cae923524928d112a1221dcab2da17c2552d10218a4f84f8612f2584aa91324a4c43b96d2ba534cf89130c4b42e86f2624944695e4844184489106e30cb50952a505)
(br 84
(k 2 3 0x12d2548d)
(br 104
(k 7 26 0x8288e96aa19892c24a48893909503192a1ec5196aa684aa7a16a2857f00d49394f534b49612a61acb511e48c888a327a1a45f10e2462d40c2a6a5a0341e9392fe284ab0559052543093d10e224cca4a3042868292324a31e5a84d10a62848aba1224b421c48a0a18a4a91a1222344a84696a2ac9e8c527249d1311525a1ec9494d09a1744f8851c453444cb510e2bd0d)
(k 8 28 0x11a106264a512d2de50c57a1a9192929a28c1fcab0de27426452886a7a1ecaf929284434434950f657c378b24842348693d2c21cc6195d1424c43d94727246c4e48d9672e621c4689d1311569e92728e21a3385096a0a28a93f0a127a1b81847122a4f8bb93128e15693abe286b885593d5749088a97d09a53ca49132da1e4909392364fd555045b45a9292ba4f44451549421ca98b52c25f4888a12d2494b987318651c118390f68e8584c113367c9893f0f229e21c46a860dc504949420d2474399312d42645a8a122a504aaa729182549d11a49414430a564a44cc9f8ab4842d8ae92508d5b42fa862c28e8528c328450c50a7a26698a0a6284a45294246c91)))))
(br 138
(br 137
(k 7 21 0x224c513a5649788504d234348b88891a24f9210e21dc264919060f220c3b93d0ce1948e8ad0e22349513f24412a314872aa214468531325449f8b520a5583695e0c35642994a2a42ac57d052464d42b53d21a0d21223b9a22463447112349490825a726a8264868452ce1dc3895f26a4bd2327e29a928d123649c66d3306e484c1)
(k 8 28 0x122314095474d110a274344d52d64954b0954141b86a87714c4f8a595930c2741049523a1bcaa88e9a22b4558a32d42444391d2aa15a6a8d22b218a5a8e623a24e474518ab2d56d018d2713e30c9120a2acaa93d21a144ac87124a0ab0f2688512aa1ac3b8c32ae214ac96d11e274874b430c4889396a8c86a92720c2d441919264224418ad2a40e224440a4e1865a91d294296244428992aa5595d27a434bf9252ee5044f88f23630cb68a915a464ac8a513a57820c25a929562bd2711e4744a8d13040de3148e8ad49c49d2d0a22645a8af20a468444bc8b50e62144f8ad1868e89d20a234529572da20ca09251521a2464c11aa26523))
(k 7 32 0x44c8c827c2044d492abe5cc2849544c238a69a21bcb51414c4939791351a42a2829221c42d41a44727430d210a69a524e5e43892930c4e92125e1a498a962be888534c5464588a906f2321a4c11052bc0a1344c329e43498a5a11a3148710d23252827c548b504b27424483564528a311a25a34456a4e16aa79730a913a16a688ad0d25c49087118a25460a26444d546c9191d)))))
(br 95
(br 108
(br 67
(br 84
(k 5 17 0x15a1a51315e254289324542368a8c522c4546d0ad1d4448224c50ba1b48a88a0da4884c91a4b446d05)
(br 79
(k 5 14 0xd507b5242351b27a236868868f2849390c398a928b791b4c41c48b26a55c35491)
(k 8 25 0x25a308339272a2134468868613143c85d4242cc368750f22048d83386e648a08c911e4488481050d24e4e435a864d42e8aaa364c8848de18a45848cc14744844ca0a23a988478d524469d1304c86d04b1fc950f212a2366a884a1a1bc8d1151644582350d11c254390952443186a93928e48c1c8e21aa3a93123a578354af08d4548993118a475930c50d549ca387e30e282255271413144885d0ea4c48e8f606d46c928888510ca5c491863296244908a49693261ecaaa2a22a469322269884a87e28e4584953523ca88444991165bca586f26223c9198a4b40ce378629162650d0a0932a1896925474ad08995a29e222939211022243ca4a1a4648c50868fe2264348a87f0c65446a92a16662889b0e24e608aaae22263486a9224c82552526a3249691518aac8568b34c44949e8951aa5449a94d25a12a5790d12223cab11541557)))
(k 8 43 0x28408d0ea4a40c86d2a64bc9193926a55c95226574a095e1643286f1162246488685792a608a10af454628968c51a4770f62a42c42542543a9aa5785598a4bc54893a2a27c378ce0950ea0dc3788b2bc588a10f62a4270a1212534969151aa2ac234af11c2bc2350d14250441865051c672bc9513d3149908d09aa362851306e25644d772424b4a694341452c484b095d2d23049c90d69c46d2739e15eb58b5aee1bc1b9432824bd3b11b22a3661822464acd52bc208468aa15ebb8578c60dc3493b0a892a3888d8b3315092ae1152bd27106b3829a5088e147434af2ee20cab89553c2bc4f5094c40f61bd0d1aa1d442505116264988a9244494968c124e45482a3a04a9290ea57c3687f1cc5487704e1041b93b46c4c92d23a5a84c9672822c4ab8ab0f620c3488b26215e88893923142264478ab27657c1cd471228996b23a53c144b50910dcad))
(br 132
(br 147
(k 7 22 0xa3af64ec67169444bb9cf29e5bcb398b256244a08648b68a4a9a5a45a85b54b4942ad0d1411ec3053d66c9595d0c927a5244c92b4ec5a54750c9c95f0a6abe4fca3a2615f5242e45b54b454c89852f22c46085cb3e16a62888ad232462d6126228466c9da4a2924954703054b2ce53c89a9a5246298d0fe4ac9293943457d6f46c52ca1a3a0f650d2d)
(br 163
(k 7 24 0x4c827c4d166314d513b2265dccf8831163b86291e2844a84094a2bc2d84b5211c4588630b92a41a4c90c94e41aa909822429e8608d523a488629050ee2348d86291b4845c8629aa4744847112153430e928c61aa2344915f1524f58d15d0b65f49492b2624e4a590d2464759f21c304a596d29a324af95115e4fc588b91222d49691d0c541569)
(br 90
(k 4 9 0x9d8bb93b1dca18a115231492899)
(br 67
(k 8 25 0xfe4ec1fc4894127a4b48e89d2e457cc1192b387b15209a628b48b62bec98b38af8c519220c238711528d87b3264744ea720fc304b4a864945a51114320a9085484c94113d3044ea862868284e9922944e4aa99b2265f49899335450c6915e282b389ea9e2449695f0f6bd809d254228a913152cc50f62d99711a25653d210e22bc4891b23c102244d50913243547b17b6ec1ed5f09164c4948d02557b50cb39130c54ec1ed5f326204c109146c1923d8890e246c3395207b2349492d1aa1bc3083724a11c2746308d5a4354a50491c4b902545c8d5102a194b2941b8471052a41d8590e22348991b16612b46c9c92d24a3149e8650e24445489a1a41bc339112ac578fe13b2224548692d23a6044094d20a2d87118d3542488d23d87)
(k 6 19 0x7f18a5045887b13e1cc18a50d6915124459d8d15e68c294b929618a8d87b1dc4ec57af61729091309f8772ee296bd94f14d24567286b685a56712d0c61ec8893d6c55f06298254925)))))
(br 142
(k 2 3 0x3365dd27)
(br 138
(br 100
(k 5 12 0x4944091308746c4f93b1722ae6a82249d13e378459132322545292210e47967)
(br 147
(k 8 24 0x1829599b0995045e4a496122c5751119b5ec57c6f15f4945052d1ec9e8af92d5c425a37a7e2a6a597704944a95a122888d53521ac298a9982a08a995f44c5a86aa5a24a2d5711114d42b52b31267c172c68d525aaeaae15d2f21cc5a8955ecbba760ad0de534b49992a231aac860ae2584aea8267c3056726a296d39b325a4ac09d2e456a92464ba9992fa6149d8929aa5b4b08b0ace282968c3a5609d5e51115730414aa0ae2302464609512ae534db9415755f06f4fd1b03054118a4fc9099f2c25f5b930e5ec6745699f2f6444a698721a5f4b096d3662d5951412f64349f987366584b694a15aa98609113164f4a889169c52cbd95316a5b4ac99534e24488ad21aa8c93b2ba4b543)
(k 8 27 0x14152c9f97b24244c019c9912566d432e4e79712726ec16d132bebd80315f1ec3b83f2ce23cc9814a2e4549514ec992d28d86354b24264cbb8b92bc31a294b924654c2e5772e227459ca09aa30e89aba2b22f654c4d07e2bc8b21c182928548c113a1523f8a0a72898630b91c444c9115922425a6094a2b282833a1a31a41486aba09a11a08b234872565c9790c610e239431132bc2d8a52b42e24c9aa2a29a8578a6ab83981443c88912a4689d1dca192106e0ad2e4632322a44c8469225a89282aa9285545511a564909235049a95321c9d8a508746c97a261dc298d38de4fc5a91129659cc5)))
(br 150
(k 5 19 0xd549cb39932865acab84b10e4bc9c8ad15e1c49290d1274c44794f)
(k 8 27 0x147092ad29398f2d64bc94833eaaa1a9d8711674d45895f088a4e628a90af414414b905ca765a84946d06d4ec1dc6a8811625bcb50c519c51d2f1220dc3f886899024b0e55d2509d24464c8b0de438505474e451d5105a8a09825f49c8d5316244889512decd8a0a9a4a52704955f49c544b098b0ce64caa8b118a5a93934667c9793b2e69aa260c530424e60855d2723692877192245131254ec51cb520a90813249cab9813049592f13b53c494c910d50451d691412d4295390e22a4949211728da9604e8d506e48451caf0aa1fc4d5671928288f0e23051b2a20fe9c97b2963149385ccaf8aea1a55c90a3624aa989cade48c5557b2a216a275050568f654ca797b4d497a261aa2744a9692a24e449d0d4449eab214d2aa8992127259ca89254c451c1672d4829722bca095d2d20b92d45496949c2649116b4851b27a8c8b391915913b0962bc505133268da8e53c4948da4e2369c8a0aee2453f))))))
(br 87
(br 130
(k 7 25 0x564969722544785c94210a4e87904aa6a68a36172548a511b1a2494ad01d48d0c21e44ea122448d889aae57c2e47727a4848a82a5152b4618370a90fe17c8987710a2743088e15a378544d94349883b9a26a8454d514223c908d146422ce5)
(br 137
(k 5 17 0xde1aa344999510852e44550d2de5588a9511568492115749c254a50872b450891a8e47411d1b)
(br 86
(k 6 20 0x8d08b4546894d1aa4bc9891d27246c53c5c85f12a5b4479392d64949791d1a230c989294b43654706e48449ce5)
(k 8 31 0x2cc4542b29da3253c9292110d24e295092621648d1271444248c952182238939210b31528a87718607121a4d4548812ae5448a93d2424644652723461a5a4c4488235192622889a88da3230459354464b104ca2a5c810e5849791d2d28a82d86109951c5986d354488b11160ce6c91923452957272918459ca0454999824c48c84748c6a91a2c49c92123649c4ece5444099424988d924230ca79aa49c728de1322c44892129a4e48d8a510a44806f19cd569cb388b12726419d3921a24424e21c3f9391528495f26a48c52d675fc9885dc870d54548f1621335dd2f021d77354b38d90da53c889273042465c94f2aa4b4548c1262215570939aa8c8d384caae9084aa3a12a4486a94a5584548e88aaa21fc86896aae11c8c8d92acd10950851aa1724c92d454549471621728e8a521a46c479211ca4e82966c94d1624bcb694143488860a36344af921172464282889ca2a4a1))))
(br 132
(br 147
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 79
(br 67
(k 8 24 0x51c5349290d23a614cdae244ca799d28665c999b312ae789186c89211a518370e21520722e44e810a269434cd253142497f0b923423cd910d52c2f96d3244882445189e0dc0b1112558706c91a28c6a91b26633813b1728297b11c9187361c3583d93d132534448d111b29a0fc8e8854143250d0891e45994b4cc4a8fe08d48c72ade1b32ee5ec6709d1233144f0a32a450d4f11d21a44c4288e8e22e41f8fe09d414309312721b29e91d5bc4595629614924a468b90a31b2b68a961c1fd231234e52d04d07f0c93549c90d2564749688d2da52c4704b5bc3391324625567)
(k 8 31 0x46c2461ccd510a0d52d4911122943488f23417c4a9460d51231462440592112a0cc4c86f5dcb51fc548998e212b177266a18ee53cbd93f2961131dd670fe02c1989d88e2a424a23a8e0a24ec5494313b0de5187b10a0fc671411410de33a366480b93556761c6893123a4f4a69af33652cbb95f24a242274a897f2f6214449673364ac6a94d2ee50c5455f14a244399131662d291a8e16a1ec488a30d221477099a464a83b8c30d24f48e8a5296266518910e62647f4141a22e58b0fe1cc37933166254919b314730d2d03b851a8e6287f112192688e54e410d11d1b10a508258692ac0c55dc9981b1dca08729422a41f8992962ad11))
(k 1 0 0x0))))
(br 71
(k 6 20 0xde18a11c6a88a90e2342466296f2721bc558c92f62445887144c9891927e3949f03949f21ca192d232344458ce20a5487f)
(br 163
(k 6 26 0x871a222c8687924230cbd91d2722d45097729e4c49f9130ee1132e2464548a5192544868770f22144ec899121c42e4a10a54e4968968b530c234d11b28d88ca424c428d1d11cb9923)
(br 171
(k 7 31 0x6282668d98a4849493944c7293e438a3113294a5833056a0a44c51a622964888992a13a688aca5a16c44cab0e62cc5a8a108a91130c1fd1311a4b45988894213e4a89892228c2d8c11563b86715f0af88dab22a4a892d2da1a4d516228c471324bc5652315f1ca988338661928885b0772845588515a304b902364f992bb96b25e2845a92d2464354f02b5051824548712a14c458991424ac5a88d34e4bcbb91b0ce41927)
(k 8 30 0xb48475232864eca591b1aa214388b9274548b494a17250856a0a1924652115124a5188288d2644c49d8d52d4a7821433a365eca589db0e1c49e93911630c2e411c4544488513a1c43c86f1dca58439868d89d9460b52e57b35428c438c310a5ec9c85a92344c5594b49421448cd524411c4393d18622c898851425280b5465b159c4698d0f2494489391429888988988746c7b29e1431dd1d05191b1861e43d8ab21c5094f2621866a9132328884481dcc31561cc3798a1462148ea0a23a68864a622d44a8671426c82cec59972965c9392622844291d29e3652d05dd1b2e49e92d23a4e46c8a34fc5bc3f8871b29082d4c314a186b49211461bc5c9ca1722d47284391a282558a92720cd95f0f22a438ace8a92927a4949c8ab44c2e5110e54844ec9129e232988d91424c93e17746c21421cc311c1992312344c55843a3a24646d4f11d13c474670874b50d)))))))))
(br 137
(br 107
(br 80
(k 5 20 0x49c3144f55715a214848a92de30c469822bc379192ce2c46895f09926649c589194fc978a5)
(br 136
(k 3 4 0x157246908ab)
(br 132
(k 7 17 0x9383553511e64cc394548c4e45145f9553553f0a90afa465ecad9532bca392126649d2527a1aa49d4d09f91a4c45c89113f5349495126a2beb78c52728289195522a4147714d14d354ba87726a4c49e9470b74149c8c5504354a388f2de5550d)
(br 138
(br 171
(k 7 28 0x5f91e22abe1ac57c9709d2e49087b2f6928852a2282628b715a5a4b986913f344304a29292d2604b898515a2449093906e504234488652821dc428370f257c419aa156688568c125ea886aa4e1725483044ba4a2e47f0971a26283b97e918348578b497e97916276998608a914e61499842916aa82b460859086584c792907e5f9272564bc3487b16e4cc428a71a22981fcc29a22344ecc5116828414d50852dc548770c52b4c3)
(k 8 23 0x579724e4608918a94949a97f054a4a73d3b0f62dd3f0de1252bcb292b10e20ca887f2ce1ec5b8a758c354a29690f25c490951272304850bf25c2466aa0a20a2dc548ad30c57c9e92b156122a493b2c65a4615410fe6884ed2f4cc35431a5488d0c121411a494b09aa2bcbe93d186574b912e1ed3f0399aa5ecbf897112b186a96e244828d12ca8c84ec5693925e6053f1394144689d9560d12424bd3f5cc4586f056d2f4ed3317e58cc505b9aa3043d88311e67ca88852323b8172172484ab0912fc8695e69cd512e17e608c5123156234ad0f61412326a8ad1824944b8bf52527))
(k 4 6 0xd39571192aa929331162ba494af)))))
(br 147
(br 95
(k 8 28 0xfe9a94525e5344886d15a2ac3b86296a4a446cd50a106a8692e43895115a2a4608b12c260401c1f8a48d26295705c8ee6252546c2d86a86aa8a4951157c354424a085b0da6299207328519060a22908a290948c3553d09d2bc18257a2a15e5149c8b515a4bc48d570c146d0d00ec909311152a455d5d0da11ca29321842c8c11922229190915129c46d7921c588b50449523986293d0732349504c9412b4ae94508e2ac3689716229c5a862a12b488485924a578989220de2468893924a1548d8c50873545a8ad30e8685790d284d9)
(br 91
(k 8 24 0x11a48c55c29c9289d2acb3abe17f504619611a2274c79253043153f1251aa2469e858d2557c46a9e0d65744548d1a2254428ad13a244b529a2be1647704f49198a2b4d914e2443ba4224a4fd311391235249fa1226a4fca69420628af95a439561cc6095d29a2546186293a48c48a2214553c5287122a4f49a85f26266c4e9471aa86814a1acab21a1cc14a919420511cc8696a4a4d91234443886c85e20c4e94d4bc36455d0d2224e4a689d0d93442acd524a484af08d1325348a89d1821b26a8c512553c4b8872222bd1b0379aa292234c51651641cd3d1422444552126244519)
(k 8 31 0x3223649f94526a224a797f15a2822ac19c2b4234951862a4528d12bc5fd3f2a26c86c87e2c45fcb914521d230af5344449708d1ec454831234e43544e8ad25e9286c86aaae6489786caae5a8bca4222ad38688ad0a64449c94d25e354928b911a608254c12922e4af97927a5345a8c92221ac9892542403f324b694e4a44c8468c95341bc870c925cae8ad0d943435a360a710a5787b15220cae89112e2c459cb91922d41aca51153049893d2424451907b15e508c5)))
(br 67
(k 1 0 0x0)
(br 163
(k 8 24 0x20a159b226a4ed212a21b26283653952458492b2e24aaf86c8f626250890a9a4bc0ac82898a7243462ade1aa25e6c93b51418a90aae0af1525c89d15a324494c1064847554829392ba2b49094d354494710d54bc2350d01cc8f29222d3f0ce27e4196504e17cbf8971b262a362363b97e2dc1514244fca115e19c2d56d0a757c22d6f2fc4b87730e2dd2305f85f9aa25c5286aada484a895d20a24442a365ccb293d23a8c80ce4c8b119247447923242344b999714e25c6a88516e9f93e0b736533)
(br 167
(k 6 17 0x3daaa4bc6085495111eab8970d64745090d0d93141872fca08c91524e4474284b74a52f0b55dc2389724a8d85b94159c4a55f0a14cc42523)
(br 153
(k 6 17 0x23c244330162ac1426c94910a1fca50b5354588d111510d354c68a72a22b48d95e08f314c10509b23788a8b61aa1bc5891118a524508b52a22448ea322e6454ab8a71626bc5593e2825c8c9)
(br 183
(k 6 22 0x14d35482a3648c9c83d9524f44151924220a484ad2220f62b4909194748694e23c2b497182236ab84b98a5f967)
(br 151
(k 8 24 0x10a4e42b4d921a5a93f2222bc8e95b1824949e96e48c1561ad390a609c3d92511629c3b8c10ea57c2d88327627ca50558d555c2342ad252dc1b8830b71bc3b88b2c60b727ea08593442bc244a6aae544b194e1aa5a89f8b50de6293b0579a22a4478c52aa4f8aaa368a84d51b2524f4548a716a48ca11921aa55c4d50d18224a1824a8ad135435150d508f4547112514a2843493532455c2346c83929c5709916aa888da7224a1cca90a09b26297e14e14e2dd151422c46495d0c13145a85ba7a4945f89123a8c81dc2544e95e8a8a524a4445691d2ba0468b28aaaa2141dc9a8a1132154b515115c45446cbf304234a68ad13a4946491d2ba38815e8a97e504a923222a358635972ce474bba62314b9)
(k 7 24 0x4548293523a69cc39772120e215a4c9b25e4528b111e25c46cc90ad04ba2a4785930425c5389928423420a8d91d2a648cc786f232424469152723d8992d42be4684c57913a534578713ae63cd386f46c2b9351554843645b5495dc6093d2721728a85511e464d5052a2a17c9a86f242364c5)))))))))
(br 141
(br 147
(br 95
(br 132
(k 7 27 0x3542e4448a72443d8a49662644eca510d134a784695e584272868fe2964352b14d4c42228aabe1aa9a86a93b63425650d6916957cc6a4a24a50c8e8d22a4244b11693244ec3f93112e2a4948249320928898a29a434a103b94d125274869aa19c4a8c51524a44d499162284b5048c9507e144a697d25651c648a743452c918aa504af8434af122468a58af4c44c4711623145091d0a12d4d9)
(br 134
(k 7 22 0x991823541f87f0ee2769285e4a5982132d087511209552cd90d522c264ad0954e4af02a95a12e6a92211a5089294f2740ee4b4c11124c4488a115a528268ad1025449898d08b2444c86aa22224274a15740d93548708d5e4444bc95a1d4a687913a538488af2c412a579490ea1cc3c8a11222c42855d4644446a8811821cc5989d162244378a13241326c89d1161dca395d1424649798a077294b5)
(k 8 29 0x4b4888b115e8c8528a662cbc9571222b46c86f13a07e0c395a4c8a59722cc4b93b50c968770438ee2866c8970d92b5250d1a4a57857d2514c2551907716650c9794a23264a2a16624a6a8c20324871525854b2324a49c99f28a1bc60d2d24a51d431621a48b02e5410ee36452853454364d51644b450c448ad31a5b4b093f0b957c8c8af24a4bd1529c1aa4ac6c9432968a93959c3554f0888b28de1c4ac92f14a5449489929a524929aa9882e4911512941aa8ca82274a79250a75e4464b3115584328952622b4588d92d42d4a1046a320fe2651509d22c5684909d1b4454929a30da6c94f16a284c5098a824540a55e52b2bc5a95d24a9a88883795a4bca394f24a5a51d)))
(br 91
(k 8 33 0x14f19b16a70cdd9b32123547291d34e6acc397728e60c9a9392529198b011b0e24625ab89631ca5356f50c4b4b290916a56494a962de9589685b54f1a25c51134651c9490963c53ca59512ca246a298b2c63948e93528e60ca194d2521dc95a920b392328e514ae9495c43fa5a21c2b53126a1dc4486114a2744684ea125349489923a57811a6aa5a3945a8629234d55f0951a2524a688314a5e4508439314d4b08e51093154114f15e928488629412d4d194514e67ca192345423a524b50a5a868a9414fc1a2534528d94343991d2221a4578a1057a1a20c8893258c9495f2829786a846a922c45a8a11861829690d25e24416a2552d34430d3f10d142264254d11125780b4b506f354a714539519)
(br 90
(k 7 27 0x528590de4242f895085494918d797f50c2321ec2f89712a134ab8d90baaf9661191a42752d28c172968e52844d46c92325a9888c88d2ae364be9312122844eb3e0a1534af8a0a6a48c7293f5bc2129fa3a2824b48c92206f4b52f12553c50c9595a24620c689090ce2846c8a308d1aa378ad434a7296264398c3)
(br 132
(k 6 16 0x12b14b0a752448864a3a86939252172324870579aa98886a9a2d24345792b4545189da4a0a53249d86b29252c50abe22aa08c5)
(br 87
(k 8 26 0x9521a4d4970da10d4954b0b211c568568de28a508239a260850a3a09511a2650d1525fd230991225149d0ad4c445412e688a94644649524653c12e8ca1a0da1fc6f0951641fcae92513a454434712344644689204a8d10fe4bc2987929e22c198754b42ca1a534a28512be5043592213a30696a62097574af92b1863449c89d079494435111525045995a6a8474d11521443795f2622244696221a2848a8b111230c4c8468d5376112a296514f4743487922a4e46194148c6892514a6c82544c95d10a244a791115a4686aa6211acd89d23a48cb9)
(k 8 30 0x3794323212d4ec4c8d514a5f4a69b32d215cab977434949153060c93545bc64a1a1aa6889d13b2b48ea4619205a2e44286f1522b54317c238869062324ed9f1192ee9f9471ca5394b064a4a304458991865842ce6a8e535e494b193b28e5fcc5a3224a5689da7e2326894b119504595231b206c992584325191ca539235e49886b14211922a22a5c8d90f2394a738e1cc488ad0d6284d792312e1cabfa223155f14563c2e2394568c52922459b0ea434d98a50c925a4444b90e3562b8b8a8e5044c830ca72843955f06aabe958b4a4a52c949a731e4fd4f02652329a294949351ca504a717257c3951918a091435151311a44653b027696a1a394a762c48d1d2961cd2f))))))
(br 151
(k 7 21 0x1194d459c29caf1ca4c46294b2ae5c857b3e15d4b4888991192bc6893327222aa089aafe52cc3ac62ce1bc3546097e23c629314ec32e98a3a5dc2849696e2563245aa8a15ea38a691d13219c4f8ad2b229c9893b0b7098a464ecaf0be6c85296a1312d4d109d95e3545aa5a0a74ed190a532462a1a0458a7234af05a96e8e98d2660bf434d513b4b4648b918a57c3555115221a315312523954f)
(k 8 34 0xd55b4ac94905aa7e1825788f1a22146c8a118a5bc999672344954d2ee58c295430c11aa2bc9d09725259d4f0608a90692d53f13f574a485d13a50ca78c510a1dcb90b5146354a7925292364354af29a5dd3110e444242b793b2922e41ed3124a20caf8b530c444a2a5a0b9186a18d12924648487f28a2bc6c82bd3f59c998b545412a8888310a49430d1914e23c5096e0a72bc5a88716e58ca394f2b24c461aae1862bcad07122a4884ed0915e2143b8872ee59c9691116e4c51d0468ad1061bc284a72e4518670ae0dc2f9630e61463b85490a5dc2fd5711925c3f88f24a14327509122146528d90bf4743648c8910ae2745289514225caf10e2325b92d4142322bc414d91aa50c414a10473144246c98159c515570af3068a97e27c1b88718f53c5bd632625dc5b8c32229590d)))
(br 132
(br 158
(k 1 0 0x0)
(br 166
(k 1 0 0x0)
(br 81
(k 1 0 0x0)
(br 145
(br 107
(br 114
(k 1 0 0x0)
(br 136
(k 5 16 0x1fca7a869391d1322845788f2aa514474968a72be929932ee4ac50d7b)
(k 8 24 0x13f1428e8ab2743f93113227e584c39211594ccc797b2ce292284b497f13f57c4fd8f0ba48446a864c424a4fd49242265470b7182092bd94706e484ba96122a4cd73314314770c10d14552d090a3a4552709698229e6292717e86895860a1a2dc48889262284af09d0489a2124a29212622743b87f2722645796e828968ab1124c4508992a44942fd0d2c4214969332ce1bcba94f15e264938a78bf50c214ab07f143474a11614149897227e09c93aa198d16653c52d31172a4857d4328e1bc2a47529e2fc1359525226255855a7219d2d07126a514aa8b91314b49c9751a25789f9252aa4b4b398f17e0dcc989129e63428642925514908beaea4e52b1351434b52708f091156578b305b95e2483db1e20c5f84d0fe28e2d824a4a0ea96a1a27e4e42752714b494bd9411694b49898d28a4855d0ab1212bcaf94511e11e959251dcd5)))
(k 8 31 0x18212247896a861bc3d8928911522d46c94e1552866a91212ab3860972314584a12fc1f88516e9f825a2925b96f22257cd51724ec50aea0a73545c93b156324a39311421aa4e8869822222d460a5a25a6a56f04eafe378254c121c544a390a28e0825f932344434c512d08d06a92230c588b54346892113abf9472de5b8628a490a16e4a8992b629c5c98f222b886c92d4fd430bf2865f4c68b92da284ac8a185fafe25c508a196ea48bfb1e274909412625bcaf93f222b085b8954e40a5314a790d2ca1e4968850b60fc2dcd91422c4649611a212a5c89d0c51223785ba425ec5a85b8be14914a5b94ea1a3a16d09929c5fcbf1664fcac95d0565445289116e484a094f35488886a5a2844e8d123a224548b11724e4af0af2622846c93b2ba4b48ea6a39527))
(k 1 0 0x0)))))
(br 130
(k 7 33 0x4c89889530cae82a4d54ec9c8a72d6584a085ba421aa46824272a865ac459411a21fc628b70ab8b718a295230c31a25144893b2c656c90a7e286aa8b90952bc50d3d0d51ca9c829cd51fc2986f2d650445a2a5bcd704ed2316a72a8e242a68529461aa3951913f2fc50d1d1b243492933)
(br 145
(br 114
(k 7 24 0x15f0a4a4a4bc314888a913e619274545782b51518a2258d0ad294324b906d22c494611654845088a9324742b2928a124e24ab491116915e979214640a0a226b8af252929810da2946488b2422844caae1352bca18a51864f45098f23a5bd3b11116624a4395d1aa4ec4e88c95e4b4c78c92f22849093d14a2e54509928a5049da56186494ab85495e1926a93d0611522742c46f09d22c2f87310e324328c557430cad12f474908a5172988b5)
(br 152
(k 6 25 0x6f15e20ca486133a5843aa1a29c9a89aa5e505271114ccba93911630c0af1529392d66c5b93928a224ba92b2aa51c4f88b1066a8b524a2948e921)
(br 159
(k 8 27 0x5788e94514523a538b732e594619430538d91861d44b96129660c4c8538975fd431434bc608bf1672bc2dcc549c49c9ea5a15e354688b71864b52b27225614e23c628ad16a2dd2f55c2aa60a4a05dcaf2fc928ce23c8e8c31a20fc62a7616e494a293b27c2141a247933356504ab14b2ce2583449749c20c4892128a5f4aaa7a12d3445c8d5282b989695f4ec2c2524cf94510a484548972ac4b53d4ac26a4acd115a224ac9550fe2a4a08b92bc4f51917e11208a5c8ab97f4ec11e408d22dc1d4ad2e214e5592d18a469ae8a94f)
(br 138
(br 140
(k 7 22 0xc14cc12e35c214a728a2d45f89e96e6a852aca5c490891192574688b282bd492ca63ca995f4cc5f9210b75144359b2766084f4a2afe57ca08bf1ed271611825757b02fcd549c4f9551ae64c5b89516a324a28c50f65cc478da07f16e22c90afe25ca297b0da5943497d2e623c4f95f17ea1925)
(br 147
(k 8 26 0x27a97853a22604445792ca364ab8870b901824ea862b494972458b312a2941728895712a4bca716d2645a8979b25f89e92e12f132888d93142ee8888530e21d9f13d1432ae4cc5a98a5b89784a4b918a4ecb294b15aa18c310ec78b38b312d4bcaf143175234444608ab0912645687314a4b42e59f23a2d46c97e14e274d731a63cb88af52425aa1855a226243c99f2fe2cc438c52ae5245a85f12e6880b352cac95b1aebf8bf16729c559434f4304b733a6fc2b657b5e5945a95330215e9786ba2255d6109914525a2666ba5e11a08b2b44c8c116e4bcd518f1125589513a578978be0de398608d113a17c5386f21c2b4244a7294344830873144ed430913242ba1dcc1192354bf0a894e344b50af09dafe6a986868364c125e22ca88c92ea35c1445397116622d4925a4ed5f)
(br 97
(k 2 2 0x1dc97)
(br 161
(k 6 27 0x3044294114e31e6895108d2743045b48f4b4354b955c444bf35c05391e12e6884f14a2e45baae5749084b8fe4f4d72822446497710e5ec3723a27c2f85b96a1bc45899)
(br 142
(k 3 3 0xab4f4244d9)
(br 179
(k 5 18 0x25e2e46c9611332766895f09aa7a3785bb0e2769593913e2fccf94b2f65244c8b5)
(br 95
(k 6 22 0x468fe6089d1520ee1fc5486d314568b914967c55d411615ec9ca4a5a49089135c6c899022c8d26a174c1122434a095113221a539111ab524bda8a1725a93d)
(k 8 35 0xb9a8a2cc4c95e2aa539971733021e4cb94b26a15e868bb9a2314a898f2565b4419ae25e2964ec888b92a64e46289592e0d2b09732aa524d115210d35ca491a25eac86baba1ae5287f02bc53a76274be969252614c09712c2af92f0454e4a9822a925cc2926b929272cf8c390e2b467c579a23644bc539729286b8d10af24253935125314315490c143457c910d71723f857c452954512f15e4d4ac9451b25245ca820afa76565252b629cc498f2aa5249aa6615e29c9914522c648b555c1824e49a8d123c5c84f2825ccadaf60575574944e4aaada1bc889ae4f40c555cbd95d2a69289127a56c6c955116ac892a9210d14a274c09712c2164a08c549411a92857a1a978ab9a2057abe9787b2522644393b2f64d4a48c52e5452563245aafe0d12bc9f))))))))
(k 8 39 0x2c212aa292923a1ec244b706095e4389795b524cb85b8e6938579a225e25e6a9511a21cc2a98525252c8eace22cba86652f4d435460965266266948a2b325d4a88832b24d4c38579a24ec2788b55c2bcc34342bd550244a291129c458c34344348715725c9d9752aa4752d12f16e4ec458c32aa4a4ba84f23aa388e93e57c514ab8d523a1454352f0ca1d4aa85690a20c4a84f450a4e1a4a2967106214648b32aa5249d91d2822a43f12f1ec2dc9f05788510e8892934e64caf9352ea1ecaa93b186106ab8a929c4bc60a8ea78888c33149082f251c9486d2c26086f27a2f2978a28c15744457b14f54429e939aa1cc45a1a132629412425f9b22e43152b1274644f48c9ae1b21bc538d11864f40912645143c94e16e2a84aa5e19c96a4e14e8e8969a222d0d0bf2e4479192be27d430ad27a9c8a193a4945a8a5)))))
(k 8 26 0x569721e44484688215625aa096112d4acb29432045b47118248449c2842bcc12566b8468af494b2892a5a11a548af90e2da5289096e24ab0a3209da5e4b45c8c12ad570a19aa484348a31421ec428c127222cc90af96f49c9696151423c5ba620af4944bcc12ca534459312764b49ca3a53c53c53c5795f33e584ad94931a6b97f15b056895494a78831023044c96135ca489d262284448c54bc2cc9f0d706095e9389f4644645f0af0a724a2a44c8a2a325b8b324219c3d90e29649d1d06f325110a4a5e5a89f94312d1bc889210c95bcbf864a9e2d4c3))))))))
(br 137
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 153
(k 1 0 0x0)
(br 63
(k 1 0 0x0)
(br 132
(k 1 0 0x0)
(br 114
(br 131
(br 107
(br 140
(k 8 34 0x1052e4b78fa57ca28970f66d4c88604b94f4d18711052b4668ac9412349685c8264832be58ca194710e1328296a2145687b31a1944b84749e90d2d4438c515a51c8111a10647873126142634ab020ca13068e9392f2b48b48a53042e455886932a080be4ca5e4fc989812925055916328620a8fa8a0529668e9832be51c3995913224c4292d2a54b1450935b490890a922ac5a97a15628c599a328a9a85988314750c5cd1f24e53d1b14909f906c1963242514968a349420c5158724a236a588d8bd102bf9272c659c35a47c8d2caaf8679692a4428529050f22d4c78b6a3e194a097214228e4795624a5045a8beabe52d2f48c5143e82a59150c2056124a43511)
(br 136
(k 8 24 0x14617c6aa5a0fc4985499e4d4a18c114228640892b062cc4c492ac625a938558815ac55d1f068c679565142c50d07131493886ac650d3b0765bc1f4869aa2cc60a8221a2622d4a14143985885196a224af8c10e628a508a9089354146979212ac9a82ad4160c60c559454fc58d271271aaa18909270991cc868c14155b16d141242224568a320aa189698a066b595505e942b18ab0b64789795f19e0fa2642cca10c112e928ab15b15c24aa091ea2849422889514b10c55e4614bc9490b149cb509950c3885a92535447c5a8872a523)
(br 144
(k 7 21 0x5f18d4328e58c438cf11e4ac9929a1c450d4f041a5a8e91b0828be5f4a29430712d4ab84f31e0e26792f48c3143e88b3224f4b691b1391c4caa6a0bd21a4c98225e284969230c64e4ac9055544744e4c50388bc8c62c44094f50c5452318a4749f88f1565c82847d3042f48ea6a18a4e4a48d52fa53458aaa2461329a91f2929e862a1aa0858d5b26a46d25)
(k 8 25 0x4785885148d8b921a584499629298d2aa5a45189d92323a2b45288712311a51820c714d44347908e9722943883f2c2254a908f9466296a9889288a2a212713546d2512554456a62114628a928448c5990d18a2a45195f2aa28489123264a18988a2a828287d0284cf12e8d8812be06eb78d52c241448cb906150c2848e98a49c15f49462a8215f4952309923a5c92f12553d39054a3a2f4468b12be51493892050a3a35482a82584a4aa21594946d1571231aa5a45189323a2465c9614953109288a5445f5390a6354588c515a2244a95d2ca4f4a592f29e4c555141434c109324a23e8291627e142918bd1234d4c982994619e51462935142354428971462f54108a4bc0b54fc9591b4c433ca32462246292f12511493a3a16233c93a1a22c3e89920a5582e52517322d15))))
(br 92
(br 83
(br 85
(k 1 1 0x77)
(br 130
(k 6 18 0x13b50c57c50d2709918c1388a29428c870770bc4644f1392a498841a3a2825980faee23e20cd515f0cc4648f04c5432322a8a12422649f)
(br 106
(k 5 20 0x9f17107710e27c3088f3243f09913e2d824abe0cc21c6308b134328e225e938a928a49490885)
(k 8 25 0x1dc5b1464ac9094524a2d4a68ad864a868f8509431460daac89ca8a4c4269251492d42da821424289c93128a4bc3a96324e28292a7603f31e9d96129669cbb88b11e484a48854545448a91f18a53c93862a762324095728a157454aca7225e988ada4212f0cd4d1192d56503252f28a4c4d192b24e464334b41192e650c459421929092b3165345293b22a4b442a5e0c94648f0a1132628a924e4fd3705ccca9065342e94925a22433a5e2742048b30628c5484189b9312953f0a317c5c48f0508a329a1344283f204294b347c62a3a0815040e26494b10a5249688b06618c48525152143564989610a156c938a590229e9691f4652f0752760cc2e8891461445696a1153254d57c0ad90649d1d09610c31a3e134af9450b60c502d4dd1d2be2a4a315a2144c90e05f05b4b52f23605c2191f2b607c4553b0662a49f))))
(br 79
(k 8 30 0xa48928c90c19424948f94103e872248a0a0a2825a8872645d42b1595843ba323544645e4328a12c65a5054c44951d27628a9c8498ba1412844c9821aa3c88f98d23cab84085aa0a4c4a310d4842d448ca5a624ec868518fa1cc589270750da2d4a10c224649c4993b162455431251e403b48c870b614c5892f2865989d1121924785a82d53112655c909424584652710d4545992111e4c8e21922764554312347c47c0d96b21c1a48b0751341f47303896a1741f52122a4948c8ee3042648f05f23a14ca286d2ae2d4a188e848c5f264af8c114314d4111d1d448cc92840b63992316ab1821c3e94125a57ca296a4643988f1120b64c94662818a51a5a0a31921ccc51dc3149911623c1d8431625dc282628b50c2354828431164386090506610cbb942524939560409265a848c48c5194d1aa47d31286134b517c478c12720d255849873284a9)
(br 59
(k 8 22 0x12f24a2be146978b312616a648e20c92be214458be2cc4e8a11026284705f18c2a222c484a54bc6a82f9922824952312516a4dca0a3a21c23906087038a5e5ad51474608630f250c11d3145453b2d4c90634843147d2be0a11c4498d549493a3e4541cc938a32ac22c4c51f4140ae4188e91211c4385d1aa0e24e8c10fa2b48289313c1f4474ab23c05196a38a3e25428c7d0a312428c28c49414298388c95242d4930b513c9c8309820fa428908b522c1e48295a1161f45a8a328448c48d4b2ac2ac22d1d10528c598ad23c1568e850ab646caf92d49519)
(br 71
(k 7 22 0x9c93223a3a94d10e11d28d231050419414bc8f9052c24c82b06d324438b294111c24d1d0931e4154ad0474841f45050528d190d990e12cc18a32460acab05591d232a0855aba5ac928130664fca791f12a2742983e94614617c398c928448c4cac622a465430992ccc5028c2889d09eab96329a2248c91f0928e85f1634143887308c88f90548c1f92f1a45689d0a2418a09aa06e3548b0691e4a9)
(k 8 31 0x23219b4fd3110a434388c50a95e4928be27e4e46088505e1466486331e5ad3b09f8c62788b05f09f8be49d312421c4648b9a364ac37e474ab9454c49092706e1c41f9061922c90d24c4144c48e96f15f5045f21a0dc6287620a3983489524a29451a4614b474b30968c948c464649232ba11466965182265050690ba1d43c84d08a4e43186d192194ab85b020cb52a471019d192d4bd85b08a4e43194a1f4628419822144e8989192ae246929461522f298a0a2464e48b474282314afaba4b44648296a534bc925276a2823a4983131a4543197b2a44c9aa2969392147c26e28264a3a3068c8a5ad6306b185aa4e23e1b85a88a16a45899054a962544e85b15a304b19952722144c9472b29286483d5344644745a88fa323057329252cb188c90a49c92ab6152af88e95f2ae13c1d9631660a3474c946c3252153c11cab)))))
(br 102
(br 98
(k 7 24 0x11904ba862743e8a2a4622c5384c8d21c418d5709207314e4c87b29e0864b89d11e11e4586944ea862995714548ca115f10e4ec3e839a6e3689793f2ae29c479568888ca8e11a3c891891a329a846453a222053109aa321944e88122a434ab93b2624482ad252ae224a78a74740fa4696612e48c3d9772ae58d4d)
(br 96
(k 6 16 0xa78b64b8fa08a5087912a13e254568c20fa558869920ea27c4c4ad1922483e84f889262308b11922945ccab1b44d53909f14c82899)
(br 89
(k 7 25 0x1112a222412c3e91e19e939791275ac4688708f94e1b847897942228938a611e30807129c8f3254f0c908f2d2434a720a4753703721a958b48e62d24e864a360b69184748a816c8f22a9886521a64923236ab8318710a723446d3505214222844a322ae308f222226e46a4a25a444b104a81dc7b13e9287327253c5389728545)
(br 74
(k 6 25 0x2324c50d2a24544e88114a9788350c9c95728a1844598329a0c914223ca78d5106a18a7af609694b5a48c8612a220cbda8664d5d06355c3e881444928a191914f24e574bda2255c9288358c4452328e0b68e873)
(br 171
(k 5 19 0xfa9890d0c947c958a4a36454c98355115cc262c1a3a4f44b525053224558330c911ab183895a48c1c4b1)
(k 8 35 0xd50154990ae3545b1562dc2a2184992368c88b20c1428884146aaa22748d95f17a4549595527a29e9a94d0b0a9e968acaca24ea484cb0211eb6896aee2da9c856a761842753150c1b593083023c99444c48ad11a474528bd464aa93b262535630218d52361944e82d8c623d4323a0cc4c48e95f3264d49c9831430da8c84ea2a2f2828368ab0632744c886a32889066494e1311c4469552564548d91d21a11a92829d434e42868891d0c6a495f0389922857b0a72dc23a5096b24a264c59630c92c65ed110a7414a390d2368c82846490619ae61114642b4508630a12228c893ae25445ad7710d4eca6856a5e20a98a864744652505b8d50ad50c5590d444a694723ab9a8a023d2f464992624d4528d520a1c5230524c59a72de144308bd2322849c9373240f8490c946c50d45145264a707611a4e83a91e0a123d2322406d20a5b9194443884c9421943c849262398508b720450ca289916e124b1))))))
(br 88
(k 3 3 0x11d2844848b)
(br 96
(k 8 27 0x3487512a1e43184792659a3a2a4419270be2b425d5f0974ec7d0bd3242323e97724e4bc9883f0be20cb88a9276a08cf16e27c4448f89710a254308a915a18c4984b97d2a213728a47c98a9657c9191b21a928952cc3284986915a2041f85b0ee2dc518d520c23c1854112e28c3a89f32425d3b135294870c914c28c9293f29e1cc908171372b4314290862ba9384789a18c498529065242995641412e3e90d1462aca08650e62dc4f88f27614c6294211f2cc99)
(br 86
(k 6 19 0x28a4349091f13a194468d511f24e14533c51523090a629796b12e2642f49793523e4b52721a509152944d4a716314a828409192d4445250694ec5488f)
(br 82
(k 8 27 0x53824c93a1a3690510a21a9081c4a74e4166868851242cc8910d0a755c908ab16c1c423a4bc6329e4c45988d0aa25e4343c8e24d49d85b29c204851565089388d95b29d1911b0a1a1a284af8b30d22ac9788924e24e908930e6648812464644502051929c9b85f06a4ec498571561cd4509b85f2f2504505190e24f5210e621c4994d28e24e50d3524633cab93b0a0aae4848c9924c8ab89b898a5e41439889272184b30b7514465231024a8286a790649c9796303ea8a29cb31356349d9515741c445405a5993b4344e95124256c574571566489790214f2422e658d1d13e5395728a55425e264a724e33cafa6e21a205050a71566494726a4ec2b9420ae91af6282518504125191561a42f92f19e4189d12e414a89211321321983891d28c2cc9d85f19e2745905e8d5156649121924b52308324ca285389f0ee25c499422dc414812d4232438a32a420c8b)
(br 161
(k 1 0 0x0)
(br 142
(k 8 43 0x2320893244e9490be2548d87516e4ec17c248b728a8c96a0ada1a2766285b2622cc16c95324b894510d1461945b87510a1e4a2a3227e828be93e2aca706311920c5588f08a214308950b64848889713e4088d84e91e2ac3249f48c48c8c84905992323e46cb515662a4a13e45824e494bb94125651c9799e0cc9092327e27c7b12e2241d91f125194428274c931458c470c917c2757303d9421a8648ba0c952d0d07b29c192598ce13e24816a9386790e6488b12e61c3b8a746ca28ab0cf19229c8d85f1562763386490e4185396e10e1524182a4a892323629cc932659c9289f25e2744b87920a464b30da1d42ccbd05f4843148928a4782a44f0be1ec5b8670ab16e4788893e40860cc915664cb98bd2b613c5b88f29e17c9d88115229810254a2217c48cc513e4849591b28c6a8fa0388bd0c63e91b324a29252222a44e9261921468c9210c21b4508b728a35473)
(k 6 16 0xa711b111057414b522a4ac48d2111113225c42a1a2d69f9252cc20c3f04314e2f8909251cc27c6786316c4988d90d13a35545))))))))))
(br 134
(br 107
(br 96
(k 7 27 0x1272824c8a322a20a9095116947c9891d06f53c5b4939861329787d25214512e888932c24c4938652962b4528af19e1bcb39472560b608324c428af264b59810de594988448ad44505085252a7849d6126e2349ca3a2364449485f30c444578ad10a0e4504990ca2343086f4bd190970b3a322d91f2360dc9093b24e1b4298612ae3888881f52923a1ec47945292234888810de14c9c851a3628a30a3223e828f2129445250a311a2b4c5)
(k 8 27 0x4b45a894a3e1ec49cad11e25a518579565b42d52f07546c485390d512723e2b4b52362144793915448433c38a524c8604b50c329e272968265371161dcb516d555270b50ee224498b31e425a9bae65a5111111392645ca8214d444948b319e48498a0a132039485591534e452c93a5229e564b2ac214a564cf2a20b094a9594b11ea08b51694445053104c9725bc5596328e5642cc3c90a1bc4094529e25eb48ad0b54444785699e16a4b84d2628d8948a5454264a89110e266897a3a8c85684dc2249b92e8891d15325e9c847a962da5a84c95a25a9591f07b2621949594b03da225aa4e58856a0a19e8c8d52341864b8ab097204448850b61dc9591f11a1e4a586d23a23a98915099464c5))
(br 98
(k 8 36 0x444991461110a30f64bc0b43283f0763782d8ea6494e1ac25e4c91d23e1324e9062b4429864ac264b311111f14b29c8a98328e504b394f27623e3188d10e49c4188b0ce1942c8750c2484c32562cc7704749793b47c569864484491e1924ac569311114644787710a2348e90223a0ee5998225e47c5984c9824ac478e62763c88c89b8852ae4ec3c8c1264cd046982182478a7115264ab050c8d88f28e1d4a30a30ea30c59851a629784593e2542d99211e5588f9021062249385b2641dd2507110242855899304b909b94622c4449903689f29227456a222343a898a3a5642c9192a2184908439121592649709923e6048e931204c308d92124e51cc91022368e92d2e42e420cc94ac2645c92b1ac28c5c94e04ca22494872ccb518318213b11e0929791f172668b51464c860a3a172988518ea4841b44f947282474c9112234a1)
(br 92
(br 140
(k 8 24 0x5046688513756cac8a5262828c309ba8a8f88da4e53c13e514989274146198106f214a785a9051465146489f22a56d1f50c146b9a3a29e9684e54115a484af1290e22821d4969270a245494861272204215210de4c8ad16a0721c4484a11564ac8d93116a4e4c9038a2a4e49094925a2cca3040a522bc8902d9322bc6302a8c30f24a43890a242568a313e2d4988932942cc2957126e16c52d290de192408c306f2d423d2122a8f829d7147422a6684ca5223e4092707d474388c33052f)
(k 8 31 0x4c4b48b7a9a554a389f0a54b4498b310a28c9293915e30412f28c0e244947126254b50a32c44e88b13716a4f84f8ba1b422d1511f46c770d62cc25e4547112947c9c9212820c65188f93e0b53552d0f25384bcb50de338538538a0a768f8932641664988b13e5144e8a72bc3244ec598e25085990a1122626a8af0ae8284c837a0a608618d52b5431392ae8e8ab0c289499256c4dd2114325e988118f214e5588f8d66a85595a4ac5984c9062aa9289790a2628d9450992844849ba72252474c10d529a27c4ac57a724c48da0a93809228c53d2d4bca89252364e4908c150c8f))
(br 88
(k 6 24 0x2cc4586f23a50422c5252523a5042891f2421d4334631462645b94212c4a8731861862cc4c91a19a6489f11e2ac5a8af)
(br 91
(k 5 9 0x88a5a29c5a8c314a1274a44bd591421328892126241519)
(br 86
(br 96
(k 6 20 0x47c8d4143e92925e1e44095d04089711e4bc678af4442548d25651c3c88fa0a8c820d1912e668a794208f334ab13725647c8d9572e22849c92f20a52861a9a2520c34a4939212a2335192e2284a68811c423525)
(k 8 27 0x12e9395e3346191b10e28ca28368a10579326788c9022242864c8792b646c3688914e4b8a7aae30c51a22146464ab95114a4a53912725246c9c95110e28c6194551c25d3b1112ca98896897aca4a4ac8c348412e28459857a5a46c0c4874444091519e4c4528790a54ec8d1290892ee1e41291b19e12e66a222223688c8a125a4ac5991528e22294a4e1422485d0a893923651499294ab93127628c55023c94a3225c4193212f264a50a1124468889862d24394727224e464618a528ea293b2ae4c54b0a10889324eca29214bc518872ac2ad4d1aa13b4455509b88ca3e1c46794725650c978a1264b50514994649d811c9923256c5292949c5a8528af4841b48c8a530c2648119e4c505))
(k 8 28 0x60c50a821e4448a729a4a412e3e91a14e828751321329081f42824e49e8612b6444a487d514a785f1264c8828ca4a4264470ba10a1dc3e88725cc10ea29caf1194b44149d0630a7121272938cd28a8c8a291a55c8e93129a4a4a88a329411a25caf24e46c958cf29a4e49495913a1d48ea4a0a50a314a1244ca3255c9294221c2a94311a4a4b505b02647d4bcac83d9125792b27255c90888a8a19c2253123614218d4447b252668948368e255ca392b14a43850d270ae5049591b11c0fa6681f4992bc959471122946304511114e46c528f627cac96d0aa19c98a0a0b60713351923c49ca29212ae5345292f47413d5146683b09a474a78772bc2648910e25c4784c88e4c43884392a6083e8bc95d14b53ca69211115dcb995925651c445410750652b24b4389323723e91519e9795e46c5291a14a5181f51112929421c8da3a24c49c992d4c9)))))))
(br 107
(br 130
(br 96
(k 8 31 0x4f49089091b1412425c96b2521b49ea4e23e11c519864440e650828a194990da3d8754dc5049710e2041bc930ee142478509060da528a28765ac2f46689a19a264b90610b62b8a2a3a14a474c309e93251a3206d2828c9392ae584b595b276574634518b5a8a50cab94230d51161111464484505451791b46689ba56534bb95b0bd19a4f56105d1143488f264464c34d410a2e41c8831aa1141e94d0baa083c94a21c598811462243688f12aaa82388f9265682645f1411665c8832a255418c8c8a088f2f43a8348da474a1066aa60ba2a9121322142846d1129385c9272865a43685c966b584185d28c4f424cb930c11cad14c154142a0a3255c9d86325698847c518ca08f264a10ee5545048f8731bc5683787710625c4c8a530c4dc571022626a86189915a8d80a4994ac8d)
(br 92
(k 7 27 0x4848f8096a42518b314a49c6326269c2b88b14219d372562bc378ad0909464fc8a8484a35049e9a70de2b51f1374e54323a27e2ba1f46348c12111cad2622d4319412ba5b42a84dca34f48ea3224e24298a9a14147c282b4895aee4e4a393730a3554322a5349392346c5148f)
(k 8 34 0x1e44b88319a2d440943092049126568af14a25c204631664ac909410e62ba5a44ba720de558408c2a725385e89323e1f4908ca28a8d8908b58c330a50459a22b68529068c85692a23204096a8d8238931062543a8af2464ac5714a26e6692d11b08115c6d08116c0dc2391f2b418c8c8e62363289d1ec4644590a2329c84e4888f62225a89d15a9082f8ad3265ac3792b0ad19a4082b1191944fcab16a0be8d93223e55447d1b55c8e94227228a0f667a369e88f089028a4ca725b4b884787b444619412f41165096a222448a296906a13444971222c48851693342d91d46455088aba214478d085697b14e17a8d92d156889325c411e5397b2ba50d5111f55c4dd550b62324588f9861e41428ca8226e4089513a2945a92b2342f6514cd15a9882243b8368a7242a19291565a89511f25a8888d13a2b49c88f28c11a5688f19aa68d5)))
(br 136
(br 140
(br 141
(k 7 19 0xbe33c29c9911e2244695225ac998d0b51b41b84c97a0992d48b03e8b511a14e989412a43c86d12429c569855142f44b9450da4c4c519a2d2346b298d1312d44c5450714b42288526a26253c50ccf4dc33cb7a4e12f5752316b29e594a28cf2cc0de5a94f19a5b45383f12319e5bc995e42d46285997a1dd1f28453c2b447ca7942a28c30810ea2643185711a284a31351b4c1)
(br 145
(k 8 22 0x978a98f61642843da6e184378670a107b286408871124c49c8e21425585b537214514548a323c61858cb6aa25fcb994918625e9f95315647c5155d2ca4e4938a315d0872f4b52642344fcbd10a2ac5185195227eae88fa7227e9389ba5e2faa1a821515744792f2da2ac5196524a214548c3272cc84c8830f616aa49372aa0f69284c8e2132478a319a9485053711e4bc938c6aba1456353f2a615a618569252ba51857d372928f84b9254a44741cc4785923e1dca10a32a461906186428929451b4c1)
(k 8 25 0xf623c3046794116a24a5e8a71654c4285a71454d4306b493f34e29c5e86316609c5188d2646192f1514b53712f0cf4dcb293525a30ca08b326233447ac226a24e4c94526215d2908f0c34dc9a92922420428d372e6548a2abe2d257c4dd4547c19b27e408c32d29b91f2aa4d44dd2f07b25e574a794123c2f52908f334264b315d4c4490b1a524b4234a364c1cc2043d90624c438790811169388d1611bc5582ba9fa5e4e48915d2da5949915e24e4b4989391b426e5053f4d425aaf9270a72bcc997f2ded189f82b9464282d4811262bc599310711b49709aa6e5b49389ab46214a09821822654519b2d218f2c29f89f98ab989394f262af8afaf628a37898a6e13f49c5cd1d2da4dd5147c5fc538968c12629b94f12e214a094523d53)))
(br 155
(br 86
(k 7 25 0x1a4a903915c268458512d653cb98458a628ca117a0ae08b10cc39392d614c3492910a23c4a8a70f228c811ec494a785310a5cc8d8b99162a4478a31cc24a5088b14e4b45a8a329e2a49891523448ca982ba8610c5194f19e4a49d8712c428c5082f93247c234b110a254449292cc4bc264ab96a6189294d0a24ecb59532360dea792930406633c8f0b62d45392e05f2625a92305a06c948bd0b62bcd51630432a261c4b92754c9185094629cab)
(k 8 24 0x28c5a88d12f2648d8c527630c284970a33041f44084691b0ad8f66288f27628ca1063146558598a12d416a2b650a4e494b10a314d544628792e629a334811c4410a119a2542b87d2523544787150c2a420420451a622bc428429561cc50c8f1352645ccc10f62e659811e1eccf29eb08b314e234d391f0de14333d7325e3051b28458453d834945324604d04d161524b12a213c9496a2ac3087d11e14f16a549aa12e8a861ada16a4582694e11a2d4990319861f45484930409e9886f18233c428af0c223c3e88b14e2646d0a29324c4aa88e84c96228c3ea9e29c1ec8e96a50840899252164338b326a5b40f87310e23c428d51732c4265230c111e4b8af15624655c5a8812da548548e25e85483d9423045187311e48c234c331489))
(br 68
(k 7 22 0x47c46c28c8d15a1552c47b11f47448d8317a5a86a8c224c578408fa262458235312862545e9450f6538619820a92d4568791312843087d11616a6296d17f5855f11f1312b460a521024c83e89924e46c9486f1063985a9562464b88f)
(k 8 27 0x3d88147ca496b1aa23c16d4ec678412851b0a158c4e45494956c4ec4ed3150c47c2da4e25c46c9484a4b095b2b21e4549532c40ba38a9e2f2269450da6348ea6214c4c4a10a11f421c5098a08111a46d312b45584c4ad354b509395224e67873276236559452f62e25349daa62bcad93f2be9681ecb50cf28a23c558d50b20ee468c52724a4a9a621144bcc305a946548548fa1860a147c378ad1dcc148c17c5a86f0fa334468c114948c949320a108a30c3e89510e2cca48a191e9194f1232ac348d50971c49a85096a08f0e61b5232643552712d58447cad8508ee2344ed4f2a24d43888f1aa50d41017cd522a49c5995a54850d4125a354398ab14c48ca896327e25c97959352614b08ab28a26529031458b2e2a52330525))))
(k 8 24 0x1251271252ac1264088514a8c9720fa2e4568af119246a08852a42828c88546c0a92ad252324848e92f26a9c85051947c20c4dc8d8de2cc518a512a50d3109da4a0fa3892312a968518969624683784b490a4a3892e14612e23c12e9d92f28c1e49308f2f45491f06e17a5646a91a13c578fa24aab82e5571bc1bd390974c44bcab94d2721a48f95b2ee4ecac89ba4a474504b918a23c499294841e4533041e4948ab22446c4682353723e6093527a49c4e86095a2e46286089191a54862a422522b4609272362628f89785f5ec378830a325c30521464c3036a321ec6a85caae2344b9160bd2828c94d23a4a4908af12e1292e45e8971e4a7)))
(br 88
(k 1 0 0x0)
(br 87
(k 5 17 0x5052f27247c538b328625e648490ab3045057b23a182a284c95a284a7871)
(br 98
(br 136
(br 140
(k 8 20 0x11e2d4428ab24e2f44740ee4394629c3a9270e6648918b614e23d690399864c85688d11e29c20c8f91d0ee2f4c30f64084383b11e4b86d14208f25e57c2849f10e144369314dc23cab08f132a78478ee1324b84ca3e6681ec5e90e27c3b84391e44828a4796910216a4b9321b45186317a224af8571524c45c4c950c2641d88f03ea8a4945aa3a124b30508ab1665a41564789f1522cd1d09f2653709f29e8d898a5e166938a789f14f47493a3e156284c68530612548f85f11e2244087d1b423ca31a724a60d430cd2b4c1)
(k 8 29 0x8f8c90b50919120772ac504a913e5847d0892d525272047a9e22c5a90e4ec51992082538928ab1cc2ac534749681cd1f264a18236648851020f6518519528f92309d50c14e4e86d0be2d4ac83b2622a4299431469f84ea5e0822488b02499222c6f0e615c3386489d2462044686f27c29d2d0a71ac2468f8a72dc3b98610e082224c32464c45587711e2b4971420b9a3e58c5694303b9562b4439534dcc122a4b42847b05b25c0ad265251561448d9150da538b305d1594dc16cc348c5642ac99164305311234e4cd))
(k 7 27 0x14905ca921dd190813249a9311254ac0812645992b15623c64a325e91d087064869474b091b286494a30da57c9788ea6a5c4908bd2322da6689913549d1f0c90b9192a0935141334505631412ac5e892a42ab814111214c5488d10647430c9d324a317a204172539321cc92a3e4b42362a51f2a24c48716e23a608ad24e182668971562a64749b9314ad3b))
(k 8 23 0x8d846d152b41f4c112b4c44a5410ad4fc455271211151152b54948c4843893e26e4ac308712ce3046493127eb680ad214775943a88113249c268c94bc5ec1c5493341468d9422925a4594b98c128a4c4619492be4fd054f423654c5a93f51425261a8616946c8aaba28abe88aaca1452a6334af9829e848527182b597111b324415312462ca97a3e28247c948da1812a2978a8ada9688a8428932b49896d2ba5043692f23e4b53904f9464fc478a94742d2ac8c325a4849b8ab24e9294f)))))))
(k 1 0 0x0)))))))))))))))),
(br 92
(br 100
(br 106
(br 133
(k 6 16 0x4544ac1dc9e9274542253923a53853a4222a3484994a0770fea49862b249c959432e24852d09e93722e8a92716a658a10a792258c9382f8b506a4b52108620c5886d0e62545288f0f233507)
(br 147
(k 7 19 0x97a922045088b8a792126649943322988b2a0a4b453c5254d4dc5245295b47c4846d0a4912d484c47732c24c27c338790e613e5a92d10e24d492ba4144b53141c5249b896865a9657d2913b4f4a39174542ca3791f4ac14a5387723e9c88a8a78409371b5432a61cc5588713227c4549311547caf)
(br 142
(k 1 0 0x0)
(br 131
(k 6 24 0x6350c11b245433340419228a8b653c3792b2de574a5ac62863694e184338790a193e52cb513b0fe5742786124c4ec4995613e4381b47f0f2478668e61266584c45a96b0da294478cb1fd21)
(br 172
(k 6 24 0x9d8af29e00ea76979832b6244ab93d0c25dc3794d25210c9c8890a786920c4e45cd151dcab89899614a9e98928eaf897aaa3f844a0a14e96898a1e262b692b)
(k 8 23 0x24c9ea3e173454a52d214c4e43193d4c4505331333341125396926224c61906106a682bca722a4c5290e62521dc9e9962626046688929e4550f28e272225051310ee2256311b2b68b84cd3108345c3c92f1155044c46d13730e45c969572e21e48f93329a4f5290af116b988d91f252a783b99614e6183692918446ca797329a24c6688f25230e3b8af1961155052f1394cc574ad96d47c504948c20f223c20ccd23e554a68cb1b47f15d13145444a5608fabe9d97727a46c9893348420c618cb23e53c538412de4dc958192962d41dc612941425246192d29a46d3105788357d3b1315fc0de8da9e24c4544988b2361fccb2660de9589094114a4e4ad92947c5dc2d25051753c8f14f262a5822531252534ae99115e17c308c327648448a0a22a14e9891b0af23e2542bc8f45ccd18d43))))))
(br 101
(br 87
(k 6 16 0x12925e0e25994d1192441cc6f14d2ac22ca310e0da4ec2847526449c15d4d23a218a1a160b350c5bd0b55c23242d412f25d4ae9310e28a8a68994e445485836a824c49d)
(br 59
(k 7 17 0x11516a43c4185b2524c88b06193236893a62116528e78388490b2464858369328a86290e57c3993928c18c388318368e24c85d18a42c3c8a5272484518872cc2643e88b07921c8f18d08a931634a311e244454b32723f8908b526252c31481272558938348fe42c52d1527243c6286112221c9d)
(br 89
(k 5 12 0x24e21e1f4910752546294314512a4784a88f47424d0b1424e4264a3)
(br 82
(k 5 15 0x478c64cc519214644e8390f241c5a9270aa2ee8595f)
(k 8 26 0x1746f0b51e4488752b28390b286454228610a32844551703f8b51425bc2289128c6d0b51f42853311530c1fc978451864e43a849a1607f28d152524c81221f5071fca193a0c54ac8583146d232a08369321323f95d10b4cc3e91e28222a5347f0fa2844990f09305a4849c8730325ac21a0e0a32645f29616a262508990fa184388de4a4146a0a3222a5048c9292864884c8b5099244a695611d1b4a290525206e17c274872d28b87f0fa478454a31222750b4f40b23f88a91e47c8c8618864c49987d06d2d457c8f85190e83898942ad84746d132534204a3115104298930ea0be4388c8aa3023e82f96a27a21c2c93a2321a91608aa2e628712be23e9d84ec6d1fc1b4c309d96a4cc618831224544309d49c1f42189522a23cab15f50c2d45f19c11e10e8b87f11d22d311155ac3e82ee4e8811fcc305347f4c4b50b517c2d455a0e0815c49907506f45c3e9490c2244b589928451)))))
(br 131
(br 81
(k 7 28 0x139314588931024c42485d0e25a4a788311ea091b07518a25e4888312621ca7048a76a492106f09d14e0e2498830ee2842745386d0921e42b06f18c44a7629429c4b0c521c4e5210be0dc7f0a12e26b4a792114a14a9c93211f4e51d09698a23a9cade29e634a089923e56d1905951c06f29d39414232264628912561e43189591e378e628228268d6330e09d29cc19191321dd4f09614eb685246f0ee3989f06f4750b082837604b5)
(br 89
(k 7 20 0x3263888e838a622929796913112cab8a6a425a838a822923984995758cac88787553c464968ba0fa20a5391e2b249d0b077049ab253c5dd410861cc2d90f244439324e412f29cba9222c48e8692ae51c8599a1312444f9592425749c8872821cca1)
(k 8 26 0xe22d8752442687d1020629221844487916c9f0d225427c3489504512727cb7a8642c3a8860d21dcab1620e25282d94229a13e3890e0eeb18388bc96a1fca095d14a1e44a94f0fa49829c7117414eb59792ee504258872c627c9d89d96a09329d4f14a28441932029c7f24e9d87716c349770b20ec2e8b123e284258471064e824c671069c81fc5303f93a4191e0ab1e43888713e12713112f1c485a8620c8f84c942538812e621c558538fa58c5b0710fe4799a12213256cb692d2562c54124e4642869d9060cc2644e8b299a85866a3a2ac43819d1d21651c3b91e5cc3484890b23e0ac2991d0f219c1a93909223c3f926318218b11062aca98a50d21325088f13a24c73)))
(br 81
(br 57
(k 5 11 0x6f11920cad837a2a42c5283ba9a2cc2cd5f0592644ecc3)
(k 8 27 0x310f29895b11b23a224c51896144c9590b10fea6898ad2166a08afa520c51332ccb10c51664ec8ea3e2be45c9d857c7723a6145790511e3f8b32242ccd1a8616629e8f82054f57c47ca105ab48628de13b25e4aca694e644b68ab2e62544e93d1121dc5993723a23ab484ad434153108e88647d194e42328f93b08f0ac5994a2822869c8a1ade2869d84a5432244e52b3741122ccb10554648309b9393144bc262af81dc833463754126e9da861434b48f13b4ac0ee9d853ab2534aa95326243c2d93d2565952108b91e4ac3f92628222e3745046f50cbc95d26e5786e966155139504a9965077534d497b2ba46c5385054d4f53b1432b68b9792565a51f11f17346c879a92ae51c9888f16656c9693927aa481dc1323ba7625e8b8c350d29049a5e4dca394915e47c38a328a88b84acb14e450d651421194548b93316a578a489330c30c9c94a0642c51d157142a788aa363750b))
(br 76
(br 80
(k 2 3 0x374458a5)
(br 200
(k 6 14 0x1cc579192721655152118a1c42bd2713918a8f8cd12937450c4bd192e659c9b96919a58c8f945242a485151f46c2bc81)
(k 8 22 0x1772521864dca7943266186be88aa9a3152f12f5142cd0514318a56cb78af0c64dd3b1d94b429c48a3617729e0b88327656c9b8771cc20c4315f18a42c5914f12f5349490547c0acaca8aa8623e8d94529e5b49581dcb2a865281dcaf42c558b29262ca8c8a19150de21c488cd28a2bc8595913e22a5392b4b4a4897861a52534319392cc11e8a91f13a534c505309f14e59ca78b6294458b315657c319baa08829292ca9384482f85aa86242539372b62446298611648450c5dd272249b893a9a15662a5e1392922bc8927c15729c399372de334acad25b4a292723652416d773728585cc4a54f3522952f2b65048f81c52f2d25649090b2baa185a89218cbe85a98a534878aca72598528ac8b995b286694399224849c852d732b6294aea5a49cb30861bc4bd1f19a8c84a52f26e53c598a50c65348b91f37571)))
(k 8 27 0x50c20c2d8a125614c47d294bc50c6311755c2949ca1658ca707f274438691291291744cd170e2578448910da2844e8950fa204378dd0a2294770398a1464a491b0c61dcac9472ae43c379052564748a99530615e948872daba83a8969226284e818a19857962978ea254528870de16621c378b64e4398635341c4948bba9a58c3c89d20a21c6693e18a0509164b4a695753c2e963256978af166244ab0668388fa29c24a5e1663c8a116218c4e86f12a27c5594d0a229493))))))
(br 110
(br 77
(k 7 25 0x14b22e998a6a560fe15ea18a196608a12893a0a25687a520ee3c8a105d20a3781845d0ee98843c995244cc128998da17c9d96725650c50a722821b498a4a0ba0af2143b93110e59450840a3a1e46d29228619c1bc3312910c7f092276878d211d0ba2cd41314252ab90b2825ac9d92b079604158632ea0c2a684ca8649ca896a6088b0c11325189d1061d4528b1)
(k 8 22 0x14128cd70cd0959621d42aa7219abe9592ca53452aa211d5448515b5ec2cc33ae62e685827cd74bc22a5198a1324a4a497b16a60448997262534a992f49c166132958752ca08f1fcb13342094911627c13e2bc3189d2161844299a4484c9422443884c9024c4a690514a28d431330932ac26e6b93e1ae48827c770bc504a11370ee35c9903f8ee5786ba5e13e208939121ae8289285989f0de9492f22e4c42093b24e2054304396652c9d83b9264bca994308249d1f09db0a9c8a88991020c61fd4324e42c6ba560ab5444a50b25e414408a5933314a1a9e12620a3885d1151fc8591d28cc1))
(br 85
(br 140
(br 151
(k 8 30 0x998b335c5a8732945187f0da2728396914b56c9394925a1965049102ccbbb266745686d2ea32c939552925a4839ae4e5210122598ea2dc458511462b55927a1358d1531bc57832d411464e445a2a13223c579421324544b52131429e504b185d26eb28911464cc598b50de52427aa0932074658af13e0cc87982149264890a50a116a1bc5790f305311b222a4f46b9492b229c3a97125a54ccd04896632c988d72d228295853cc10d72ccac98125a4c443c8115e1b4215650b336468d3704c9663a8598cb182a988b14f2dd4b0a79669984988b0de29c3053122420449cc129529117166166999371710d94e4acada35c5183fa0e166a989c93113111cb896527acc86c94e14e4dcc50668a118d2b0a50fa5b85a8a752458c215396ed1d)
(k 8 22 0x1857f304598530de14f52c8288293149ca8847a421aec08a999611ed799f08f63c96a0e2fe4dc4f15d2824f95f0a545c5785b8cb14f22e6085691641c958a704cc853043c8a10d2a08828c111d29cb3036a2e54c3393229e27a32c3c9422fe63d512e21d4448a71161166b94a182af92d4e429236432c7f2668e8ad22e2dc4f95343c59c23c3308f564938668d72922245b87f1b2a78a08a51a453c668c10d22d49996611e41c670d927c4847d46c50515))
(br 98
(br 142
(k 8 27 0x2660d22054b504598731064f49b82e8a130a20d6905d1fc5181e49bafeae88924e0cea489b88927c5a9824bcac89516203c91e608b70c1524a689f14b2245887512a41c4589d946266398a6aca11b0d226cac8f20c23a89f0fe1cc5b8a332245c459b21826583994b28418c3c96a9882fe45c14c670de4acb98b1a9ea0937112524979822545188b14e2c48510f08790a3044ac3b0b15644fa822d521023d4b2d6364379272364bc852d226e2da9794f2b249c8d8ee2fe6589b9422828b897a7652539)
(k 8 32 0xb19890ee4accb84292d29614f1b53923623cb12660fe08b2c4998a716e0f28389ba9a2e6a7851b2e3683393e2d620e58a1e0852c4351071d53b020c998daa08751468b94904e21e5f48912d20e24225e8387a23cb48771425245f4892641065185b0d25d45087529632c538b714412c4c87f24e52c3989513e2429c96606708311e1dc228811964f43382a88f144990b61b4264850cd5b40a53105082558d4f10e27653c790af90f4cc5313e13b2653713b0ce39899b0641c2055316628d411126086092124e5a8d9))
(br 147
(k 8 22 0x182a792f2be6154b2aa4841aea58a7a6e16e5985999694897aee29624a484a4a3a264a3ab62521293542891b28ea691d1ae5549f0cb0a9a6e6c91b2ee67c4a5551294bd3b1211fc4dc2baaa9214bc8d8a129431a4dd2945422a4f4d998927626cbc9834a52d20e14d14f4bc99a9625ea995b28e5e49591b20e494528a12ca1fc96a6215526651d4f2920fe9d92f25626e57a721292b6a596322a294bf8ada9e1fc9893912955517060a7229e37890a9a0fc4c959059a9a26cb715a2422ca98a0e1b29681bcd91228d852cc14a441d3b0c11262cccb13b242264838ad2524c48917f16e58c9489091230a659372b235caf14f29505)
(br 91
(k 8 25 0x2362a64f48aa5e4a40fe41a9e12f54c9d94f4ac2569d90725296823c832944ed8307f45c4ed0502f6a78fe4184f05619ca585b09a57cc1041a964c4829b225a52caf0a7a3651c318af22e2189b0d5182136358d90a5414265471161368b84d90732caf841d4f46c25236931242454c98c114a22c57a5e3988a91b05616c2787312a2648b88b15e574a5820cc133414c4d10510c29e41cd51d441ccb0cb4c414d20c92b066c89b43c32c1aa4d8cb1b44acc10cb47407935442936a788794a13132c7f0a54bc1314ad8f23a43ccf8c792129aa783699621c5dc511214bc8f12519a32d2d0d512210cad94d34a5ecb68cb0339821fd4121e484a493141453c5286ca6227629442a5a284a74cc0f28e89114221423c3f8cd1f44954d2be5541f52d12927282860932242538a52cc0ae6a8d90862bca3)
(br 77
(br 175
(k 7 28 0xba9252d64dc495a7169336524aa9411266044c99330a5dcb694510a62ca59470feab84c49d84f24a5dca295b304cb2b230232d210c129469d1514f2b659d0f1375344cc4a557106454448b13765643f8a724a53cb196b45c45507)
(br 182
(k 7 26 0x26e45c2bc6592622e4ec31ec99af276b182e15e2182b0ce0874ac5306591e2729b949256484a08990a0a728b8a798f64c3f9550892428292d09ca9e4c48b94a182cf8672d6998658c10a66ec4496b1cc09e5cd5722e4185349324a292998475050ea5d4ab92d24a0fe989492426595d1053343995922e87887a2a11e29e43d9341c304494d520e1aa8e93e0c13649587529a4149690714a2c4b3)
(k 8 30 0x4dc2bc9311d02729a9494f25a56c535311b2484928a74cc52c3043f96b4cc318a710c43c2cea094f4cc5394a29605353cac8b126e57912276418b1a2a06c9824a50f28a45496921266414b31411963348782243d1626c8a12aa24c5394f094932474378266aba828b86709343c9286102c699a823646595e13c37849a1e2aa448a595a08a4c8670993543d069117354a108929e55c4896a326908c98e660815e6a88f21ea597727262452d4d22e594589574c426660865a1e182318ad08f3545054d14f1cc5394a35e07a87a2a22a16a52a5a14f18c32c479aa14ca687325a19c879a74dc06f14d9321e32c830b587a1dc5094d0ea4b4528b113259aa22d652cad90f1572729d93e10f54507)))
(k 8 24 0x28229432c196a090f4a498982256b294d1153544c5072ee2c44f8a094e10753c998a511e4e52d0cd2cc53d2514f21eb4829d3b20ea981dcc104998214a51883096ae6908b119a60d0713b2c65388d8c12c656c9795122a485530cb51c29d4d1121aaaa89993b11243d290cd2cd5f02cd3d4ccb3947083a768781cd074ac4a5250735a4ce88b2ca52454d3914e4c45aa3a12b32c9791b11d2ccd9023cb993356c9d858cb993b0a34e4c12d267cb58892fe10a879150ce15c98965162958d91734b55110e8b905))))))
(br 90
(br 147
(br 140
(k 6 22 0x978265291361fc4f887244554c13425dc2cd5b0754c41b247d432a68286d0c14742964c9171364149b88723e624a5047d05245070a9a0e2961bc52a5e624988ac86ca8a82ada20e56494b061b2538b5a562da5651b)
(br 108
(k 7 25 0x6088928a4f4979492362a21d50731213641ca18cb15e24c1a8750fe17c3688935415152cd55342524f8609261fc5109313e4084092f2e256c4a89f2da1424d88920e4855f0d51269582cd4d35e1d43e87131221c4e9792da32c5150712a2848d95d27a82832d4d56427a4cc90a3a514a486aa7657c9791b22e4a418c354894dca712f13b2b2524949aaaa8369054b424cad14b25e5b452d5f2564dd31)
(k 8 33 0x1311331661969b8a50cb47c8e96329e266aa971534c496b2da0b31864c4d194f14a5bcae95514f6bc52d634a53d0af2aaa384c54d112294b5953564ad9172562aa604ae9593122b4d088135e9d945094982182a68832ee56c528b313d1362645291f32c56a0a284554988a6a3e2846594b20a56cbb94733a45c62a8613e50c1dc4897732c3f85396656c4c860a9e5b4a291d1429781876053713757429d331434eca783f94f13e32c52aaa29eb5865966948a7a3a13b555472da4ac535170cb42c628a154414f4bcc1a9620c4398731258c6589929a5f460c265372da58c6595d2a6a1898abe42c22434aaa314a3848a76474bb95b5242a2a197925642ca391d2da564a295b08f982b594932653432ca18ad0d2284c095b292aa8618a698244847d052cc2252f13d182bb8829794c5210b325e132354a5256284bb95b2a296890a4a22e8d86a8cb35e58c9b88292d4c507)))
(br 165
(br 48
(br 140
(k 7 24 0x2a21826584bd4f0ce4b4c29770da27c9928a25e8e8618e2196b885789f35cce84c8ea21c50d0514e0751964c44f49f5d44094125e20a4c92d41c19682a360914bca391b22e2848e9051024c55913105a1124a49ea0a20a8b86d132568618c10da35c3c8890fa29ca5)
(k 8 29 0x9889111256c5085784198610253a8627c12aa794523a4ec6b93114221c4f8a530432c9304993e4c46584b08e0bc3684f90618c3884f8f22444486090e0e22986084fa0a1c48e89d1220e4a888907a26432ca518611c670871bc0da4945290e4cc598608cb24c418a8aea282ab89111214132d1d0c312b3054313c4a43711d2bc539361828d8348711aa264448c12b44bc25e695314a41c51d20a6c82568294d16647465cb78ad29e4943aa625eca193654c6b8a0aa229c408d525e838a494325e26c6188eaae2926b91713d46c4cca128a1dc55cad25a3642b5591aa29d0b0950b321c20483063544a68370f21344e8910da224388c314e1d4ac8659074c4c5))
(br 39
(k 8 28 0x4bc4380748326c488ad26610e3386f10222c0c11e43052910614c1e4cb0a121c2f82694a4d84d8b22b426c990a21f44092615a1264d92f09b2164f89930c2cc499330a617c6595e1960e24f9ae0949824d84d8992b25791206594a948d513e5b4838ea12617c6588123e0af32c7125e30ca187518c2bca190b2744bc9d8af2562942492d33a2a64bd5f29a5b48f8224d54948b826294aa28e883a0a087354a195b0be41c2a8932b44150b166538474c1196264c517120a17c4499d29a4949792915e56c598828d21262245448714f106859820e23a860907204304c30af1823186098a5142255903893a1aa5090532c1aa4394913a22c2888922e4bca2959126569b209ea3a32d070994bc988a509935c474408a125a50c4fb3a292a0861893122126408b31124bca48991ae314c109f126264af00aa16c318834bc3c88728e5048e9224145296628440931112ac83894e08724c4c8571434146c8892b519)
(br 21
(k 8 24 0x8610e09326c268ce32c1f98254c6a86f25e1961b89d0b60c64bcad94e0c109319c4387126c3a87d1022644e8530b64f82a29894e24c6591f0be2243b91611202321c6594126c319860b33050b043a522744a8cb13255ca09ae0c10531a44da8230cc5131081126608872161364495e0234a43887509f12630c578cb2166a8948a15641aa439591961bc51107159284a6a0a13a55cc508eaa2414ac9291422cc6087212695821c710f24bc5986329c224544c120e409b209b24c4a4b314a30c5782950523a30ccb0c135c304949412644a4ad0a1132505590d929d19)
(k 7 19 0x3643549f12a24c509410ce13e6b8c304fa1635ca187712a2bc3398204a4893046c8a11a421c499aa2544e88b15e4d8378af0da3184088b10e14e6a84e98618c498a205386325e46ca1a62274712163a88f86f12a1d44990f25e2bc6b84a902658305430c32246b89d2641433058320e22c41c3915e12697834b320d2b68388ea14f4a49912f35c5382049310515c34a822828d86bab28c80aa1b4c1504538752b24c4c5))))
(br 174
(br 39
(k 8 17 0xb8a3212f32d410c52b66094d2be29e4c46199350c9684151911d5c455d313643644bd1d5244ac8b9435444c52515115332caf92d24a9488e88f90721ea094511f414968d91514a4928504c12653b12908c92923e4bca512f2cc276498991363f84e9ae2bccb0de22462a66112232989572b65f4a19072b411d4c55122e0862953325e2528f898a562ae5058912f5644cd4913150c4c44ed2531254ca196b28e5248292f4b45ac4c52d0f255430529292286ac84da666c8a88ad224d5)
(k 8 30 0xab94d25e47c8b92d2865dc45c26d29232189294c328a35c5789d0c885a4c84d8e228659860a9aa0826c995644c5251191412651b0af14a408a891941c4c426d2907d3040e8a513a46d1d0c1026694ad660abe46ca18bba32252e488cab627a464b59072da514c092d23a5c4e48350ea674ba889132cc89d2f2564a494d4140b32641d09a628829291025c49596d18a50c4481f43a8891428ea6205aa6959364538464992b42660b47f2860fe608838de5ac3c92902853b23aa0a3e10f4c4d91512b4d50c113d50c46c27c204288fe879371820c3505434c44a56b1435548f83f9292b2262319b208a4bc891660e24c51d0c126450498ada0c150d050c11aa1123a94120e50c305050ab8d249451855112104508710fe1d4879452b241c991052cc1a55526c4c44ccc12e229c449472364f4a189ea0a292a084d0716045695512f4a5191510835048b91909a604989593143d))
(br 183
(br 39
(k 8 21 0x86256256a1936464c122e24c1666095141c4ecd90261062864d86f12645c879733544ecb59430de54c6b9961aa50c2bccb20e53d0b04304326cc30d70de29c6311f4bc2829584d8d713e418c11434645055f28e5cc50d2f22e09f10d0b08294e1dd0706f0c147c4489915a55caa92d13b4bc8b84fa16464838499960de6b8560774ec8b90523a3549790716656ca9a1ec9810cc122e41c658c310229cc50831aa2644d875062a861d4770c61bc4c49f10e232498af0a519661852a1645827d6b05289f4ec85a86286a291d2fe0fc8b94d09b43c1bd2f0d714e415070cb20e276a195520a57c859475dc41c9791715e51caf9532764c4a188cad6c68838cb31563)
(k 8 19 0xab8cb26c8388c8992b65984fa5e16430c4f8de28e4ec6b8c329aa89433262b42f6a18cb25656c8d8d71863b8a70c33541964989f09f2525eca792b2b619c6187723e418a70a741c2986290b2cc196284969212b24c8ad23a10e5290726c3706f0ee47c5388f96617c4f8439aa54c56889136232504a892d1aa498978a657831446d193046a83194e13259887a0e25247c9091928623a2654114a564a68750e22b4968c314e4d85ac8393721650c9b32c256a18d707732c8c89b2bc43))
(k 7 23 0x12a07aa18790fa26c349822844889d14e41c26c09f305291a440882a0e1021f90b15146413642d055145352125a4982290609b41c30482a32154ad09b21616432d0725e53442cad14c186609120c638857838a0e3a86092b2164849692f29a59827c359262866192b09e92627c9790b1dc12660a9a08a438632424b421ccb1ae29c32cb329432d5908318214c318a791213e294c3083a3e4990b09da0e6584991f2bcd5)))))
(br 80
(br 96
(br 98
(k 6 14 0x5bc16e228cb13613c2d93d19a1cc4f8830fe26620c45ca30c223c3985119610a6684193e0c227c47a1632a0754526541)
(br 108
(k 5 16 0x266139215050f24c4979372922543088293e20ab292510f1f48c86d)
(br 156
(k 8 26 0x4f847ca523645c3c92128e6d41854f19a27682a8208427d3d04320aa98a0b2a14a4f5711411ad294b49211461bc3c88a266978859512ae4f492a3a14a544838a30422dc928530de4f4570528450f224c43855184828a08fe348a883987f1541fc612aa52c2d89596e262518a52d21e4909aa0414932861a4b694f1843684319aa08791662dc5185324a3545c53d0941bc4f9211461b423d4b0479172955115e2825b81090a1e4ca89a0a54749784f3824c428aa0852a3a5549eb425b45196924208519)
(br 164
(k 5 15 0x1aa8d93329650ca890b24a49c0634ed3d11e9090f13309426e8e90b24e484a890f134aa919)
(br 155
(k 6 18 0xc2414a294f069475412aa4c44148724a11ea88308fa0941a44d0694841844cc9f29e18c129211061f4a509924e0943084d342494af9512166a8a3)
(k 8 23 0x14b1f44ac10e0724188f0d64acb7136a08a0a2e21e929aa0478d22bd4110a3084982a8e61148e9270d25142ca379173349089091d1364284d8c216527a4290e8282a89346426c6d0630732666588708710c18423c1847f0e641c9b2560c23b926047a2e4cc9b43c198398b620c18cb70cb0a41cd6907f10a49c8c90b09a1843b9171f45052129409991d2ae5151f23623c598cfa8623685a8221c8c8c21aa37814a308b328647437a82334348b288a1aa9892741411e528da0de908a8a4a4f88591728a52c669252e24ec19a95808a8f8d55453b16345c47d570854944cd2f2de43c8d83ea8a0fe1cc9329623c254a799503a0b4228978a195e27ccd0af35418c8513b23e34297ad620e32ca536a2e2928c20fe9082f63f93321e0ee9085ba369d843a2e29eb4895a1629e479194f54124e10727aa0842aca484349272ea51442c9541499))))))
(br 131
(br 108
(k 8 26 0x3065ccb19650c2514498a31aa2cca3a9e3023e9692a250c5883e85152542c60d691223544f89298a1aab8892a42544a1a6e0c516e544aea969883550b4b4414b58b5a3a13928d4f2624582dd1d04d54454453c8b2e2184d524e514355312724b42dc4596226e92a7602889e276879636bc4959912d53c1f4811469789b90f2ca414b493109b3552b18324e10a1f4a29314744153908b665190475194f49d9592d2544909452564c45248e94328a4849893b2b25453713d2865a42895f276544a29312a65b840a5e159242828872ba1e4598a34b4214491814e43689d89d90a5892518a274a7)
(br 101
(k 7 23 0x26e2be90a1652cbb90f23e1469787d1264c4a289113a23e1fc8b1051d4504b59aa2329382147f21e1d46693724e4bc92a3a18157ca893720a30a87a7604f2828c91d2ae4ac3e89d24a25e6aaba10e528828812a6274a897f2ba13ad687515f29421d1d2de52c9784296e09509a114b3a82474439ad3024149e8de4dd39)
(k 8 28 0xa1a5e26c8b17310e399310a258c2e68c84510e5243488121e594389313344bc830ea25a52c4d90f26e6a88587f2941213548b0c626c4e4cd10618a8c86a8ea8e845843a62684204cd12a2943a9391434650505f10529c9303a849a6226c3f87311651c5ac9f3543544911e54449d1d16942c5ac8709a2543685110a4646292214a4744bc8292249ca284bc879aa4b53114142c4c88ea325749c9252dc2dc9d09907f0389322f95714e3185888626e8e858a621374e4871311b42889788f5744750f28c55c1fc4b43690523a4e4a78e220a6692b24a1cd3124e1aa1b49b0d563c4e84896e16e428669320e65289894625a9791f0c543c2444d9265ad3b08524a4e4b3)))
(br 98
(k 6 15 0x29e92a3a1462886d0a099657c998a32328b89c8cb10c29c658532724dc958518ee388a0aca1461dc8793d23232d2f0a71244f89c91d2dc4dd75)
(br 54
(k 6 22 0x45c20c8b83993614c630fa57c9d85296e11e578b332c205250de21e364750ee29c4f89896211e668459321394c4a3)
(br 76
(k 5 16 0x6121c3a89332cb486f13e196478a70851fc18caf0a228c588cd)
(br 102
(k 5 24 0x49c2f9a121e4dcd51434143987911e2bc4149b27225e9295105f2c44e8b317b4753121621434919)
(br 89
(k 6 20 0x1f51b03a8fa484a796e54498887aae23a4f86595d262a1842a7216e9792510b12a588588c2262a08578d207f4149311b0fa538a5)
(br 33
(k 7 28 0xd9026e22cb7a6245d3b17c6586590a47c95852906262cd86f1395541fd0f0a52dc26c5292d2aa1e569061244a582dc3990f1fc658a2276939aa0969aa1e9371365045b94614a4dc378af21e32cba92523614a5ba3a1aa1aa9995914e5244389f0d52dcae9411465acab849cc690f29e2945ba62288b2a4246c6c885414574a091714a8c90b)
(k 8 21 0x958870364518be3a89132cc08578251a44f8459020fa2a882a821244143f851831a762ea0aa9ca0a0c63e8be16e8e851ad24bc204579570b70e648a821460a23f82727657d0f16524e5444da6e1b226e2a89b0754143090f2820de3e89a0b226c3787710e23c8b07324e5454b3540be4ecbb82f8de24c3992f12b43c49d4b3542c64ac9b9aa24c3488f46c16e2f9462ba414a095722eac8a889b2824651d65c07a518d912649c354af13e0be5b92a07f21e1847508f2bc4d94b28222cb110511e2c49d0b11e416c5387306321c0631068c93b24e50c999962c40bca722c066458fe10a3b815ccb14e5b88b8cb5a40c61cccb0ee20c1fa6224c0b4790a727ca5)))))))))
(br 130
(br 55
(br 131
(k 7 21 0xc1a9e2c6669362642d90f24235c4284c96e1322b4a314f0752763042e8d510aab83916e664278cb2566c84c8890a25744a8ad1f44e84d919093214569211120e24e87d0c22646b8cd2445c46c90f2922449093e2961b28d92b24251424d2d14942c485430854ec24c40a7253829d4b276474348732c65cc9589d13e22c6b8cb14654d3106a860a864d84196e42c8c96f1ae12a6587d272126428a68850734f49c94624226c3f94e27541)
(br 96
(br 106
(k 7 22 0x27c4ac2652750cab8959534745cd3910a13350d5f13347c50c44a2e23eb583f09f19c55d1b09310a21c8d96b1ae858b689510a4a48591e12924c8f98643c2bc4a8852dc1cc50d1f0b74e4a304d92b4a4bb90f13e46c8b91d23e5b4429b207916ea78d726e4c4408bc95e1c450c9f1393642041352705d1e53312930c43c990b721521)
(k 8 30 0x338339ae50c4d90f0e649817c488875943593910a11c9e85b0c6504348ee14415a57902122418a18aa1e43f83b84395e46c1fc4da8620c26cc31ae10e2bccb0af43c604512542448f1432dc25423c9316e0a23f94603ba826c4938732de2164992a1a455c711ae32e4a4c32da13c49c9108a4f80346b1061dc49850d2916e14cb586713620c5189c9264a817c931461fc3093b16e3188f0770cc3493229e15e4a84ec2307261885aae1fc3c8630af26c47835caf21e429172240c616c3f8730730c24991715343c50cc311e27223ca30a31449508a1c43492113413ea191d0e619c3f85b0d25b48581cc9b126578a79ae2729384d90e214214b71410b755d1f04f993174229a711e5d4b68393022444288716e8c8464a19265dc5b8732a642c2d86910a4dc6bad60a19020fe2e93621e569960b75051b13311750c4cd0b24e4dc8d857a722862166592626e479326681749f14626cd9))
(k 7 26 0x49c1d5432ae4dc958af13623c4c8810cd12b2dc5789d27643c518579964dc30266a3212d0be4ec51a866184989f15e4ac3389d2be4dd271271272926a9121aa2dc6592b1fc2246044493929a578a1a5a14517d490d21dc3f8a327630c1e4cb21e55c4e9369889984d92d12630c518732726044794910613917ccb2a6272958a1ade98844a42256b5865a1e1aa8591b17147ca6ad22364c44196d11e214af85519618c225270fe264d706aa9a484d9)))
(br 60
(br 96
(k 7 27 0x49d7908242cb49392324ac428c292b4a45686312253c4cc4284f27632c34865a1e35419c870c612441891083094232408951aa19c3489a23c134308fe11f1415753325241c9393901f57c41c9f09e5a422ebca8a20c248910a0af24ac4f90743c9326c0fe1144d63447c8b8852245184a4850668668fe4d88520e4985b1960fe4a86595a1dc6b8a612a1fc6596611e90850d292421fca29b2252294b7)
(k 8 23 0x6686c89896e5382287723ca6859a421a44984e9460a6a421c43a94e43c8512a2625688585f32c1469b92d24e624289392620ae6592912a1c429cad22c1c4569212ba4f832d310a219aa591f10a3e8458878c25285290f2ae24c4e91f0a21fc538d945c2624e95d2b247ca294b19a4844a8810a52142dd4d27213613124c872cc23e5b94e16e4fa8211f08420929272294288ad1711c48913313619a4a45c47129c458939335348b8a3282484911410750fe518b313a13a3e92915f4c493847852a72538458a72b4d70a7a0e2b4a085126645c4a8a32724a4d5))
(br 82
(k 7 28 0x5e4534c10909826196912113b30c6588f13e0dcb892d4e43a8bc81c9864e860b2a272a58618e6186148348c357430c511212524b41cb0214d4849c92d12641c5692b2ae388aba2e24223660a32132518278a790a27438851166564968d717910f0b69e92910b4e44a52d30c27630d3d25a465170618fe23c30c9d13e55c8bac63020c839946a084c9022ae30ca1a6207f1c441c851f4484408908ea1fc9888915a2748b061b6224ca7)
(k 8 27 0x2820d522c348d72e658c4a8ad12626c658a308b17d070cb1ae364b1a9a282ae86aa2e15a1fcc108730c1146686913a5984c49d1b245c3089109935c538810851325b88b1aa07f29c4389513a2642dd4109c9326595d0be83822e428b719a354c082d1fcc10b709e4d8c61661026093e2623649b92b2a6878968b708b5741d49913a18242d4122e2929884f9261826583e891282264609661822cc8523c2646094f0be26c890174c326c3644d92a2b44084890e1825b8cd11e0ba3e8224b2a2e5183e93e2822284486696e5383e93a13e4589ca92aa8878c98b72d2ab95314e182a18a1a56464d0843cc12329b8a795d61461432d6942c5a43988b0fe47c9b8872f228cae8a19122f8d0969484968a789f49c6144ad6926e49c4e88b4e450c858c11394dc8f90f2cd29))))
(br 135
(br 55
(br 148
(k 7 21 0x3f86aa5616e2a64793313e30cb193725a368af0ee224af83f9ae15a658b48be1374c5190518f29d8ab8ab9b2264518cb25a4649b093066996474b393729eb589f1aa4949794d1553262643c857a820e2bd92f52c1fd5307f21426c8f96e1362bd2b09913320519146608588659aa2a2a08a5a5e0cb4ed7b13e30c32c8c8fe54c4655f12b2dd15)
(k 8 26 0xa082c53b1fc41d2f0d504193313e2049095110e54c8f3643589699a4545786a996146a496e2a62bd6d04f8ae91528c6196232c4e8d9314146628d51b22f89884ecab8da28c478c30be5892526c4848911715318623c6589d94613cb49210fa334978af1b22145690224ca4982005a76a088916252c4189da6654c4bd5915923c6a81ba2e4b49910710726628c8a8af265190790618a5a661749b14660855d410f24ccc59733865b4a888309d1464cc8f4c42623b8860e21b2628a22664c4891532829083149f11e5ec3e8d52b22bd3709d35c1d49998310e8c89d82dc9f1361445895127a4ecd92821368c8c109f484658830c128c5cd1b41d1d))
(br 60
(k 8 23 0x498182a092923e2ae908ad4ec24d4b15d46ca794d15d4bc1fcb357c8e812610aaf96352cb89892b61d4459361cc388d524228c97a4a23e28257c9b25e364a492b4cc4741a5250a246c6592f0e23556d0c12be2da658d51b28b814cc109d99a9891f0c12cc4a48b89b266658b10c10fa2289889b22c5256d04f0e61628388388620e298850532cc408acaa60a23e84889f354609b22765b45057b32e2cc92a4223e5196e0b72669891b1ae0e65195311d4844b428cb74bc0c2a093323e4b4b313b32c4ccd90b72542dc9d31454c204528852921314a51d0a31d52f29e1368b89b90e46d19)
(k 8 28 0x1aa0ae8c56552f1774c4d39532a20d7265710a321cc186590218aa6865a2e16e2c890a5a214144b11173544f51f23c9d85042648514122d3b23a13c14b2dd41262618a89312b222d1714123652c8f8c111d41d1913a52830490a76644be96929a2cc24d19196524a88c522eaf821465890a2a1cc438b720e529492324d81669891e4dc969192be30c4d93b3641364acb69192a22444e8b111649416e6090247d4103f4846694b0c1364a4aaa1574ec4c9531ae1228c9412ce1aa8f937049a329586193b14a2ccb1919544474a892b5345744ad4126c534618932c626cbe9bf2d24b49d95f2a2a78bd9892328b8af94f30616e288d72562828f94909baf6be91725e1fcaa98949529)))
(br 87
(k 1 0 0x0)
(br 60
(k 7 21 0x26610253a5256c305410fa22c17ccb129262a1814694a6220469042a528a89391223a57d0708156417460a3620e3043484d8a7204ac8428921c46308f8a750c5192f126475170199962cc4f84903a62c368a30d713e4848b0c11f41fc4596e2245394a2361965285048e89f312b294526224c6594923e4b50722e216568a499a14a9490e0599314a46595b1748391511646cac8a5115214185211d40810ea838a50e28f9213024b46593116345539)
(br 142
(k 6 14 0x9784787d1228383657120428d31112102608608a72944bcc311f1392944d90b32c29629c4994a4c51725614624529)
(k 8 27 0x909ad19a22457ca7842a5e4c4a50a520447829466a5a53896a3e1023055d0c121c1c44bca789156440ae2098a865b4538a325628a6594a8b860cc1242454a28892a24ac6590b10eaa86188f5249c818c9911726e564909962cc32ca51434f4a586096519a52c9e92614f42c8d95b4ac9889f0610cb764e29891156c49c84ca425dc2be8aa7a16610a52ae2196368a3047932379174bc294304428a794a9786d20e21c6694522a8fa8236430c4288b13e5bcac88f0da59c66850448a5e27d4b146173454aa88f2ce35cb495914622c9ba162c6c395112f53c5442c6a890a1b444a2e10a53d530b316529e61a4e13e4c4d914157413224c6b96653849cc31b2574a7a921274bc6b98913e364478ad10228c50d1521645cb494f4b41d11c54334a54c4398924e5fc65a3e0b733421ccb1b2624ba95d4ad29)))))))))))
(br 108
(br 101
(br 97
(br 89
(k 8 24 0x23e0e29783a8fe19c8e93709b94b49c8584d3024c4a895523a1fcaf2325a88512215e878aa832888a5a4c42bd374a4a68850b743c42d1d11d4646284283a96a4744d25c1d43f89495e12e5a850c712744990f09b93a2683b89d1323e85b87f20c264b096d23a3051f11f4650507d12725c9794e082ac24f48795e3148c89110a1ec498832361324942d90f2528f90b1050ea3f81d529132978a72541263f83b93d03e1cc9700b1749b84a85e0fe3d84b8d21871dc3303892eb785721e0d20d63a95e07726e43c8d92213c5a84918c1f46716120c4645f049c651dc8d92f12e1540596d28a5dc1096b1732161689521e0dc62932252474b9937091232a590e0fa17c6287b0fe4c4268950e207d2bc330925385a899129244a28beada0cc9785f30a1228e90f47cc9)
(br 96
(k 8 27 0x4c42548c8530ce5b43696f4443889108708712e19d27216124c913b17c1f51d0e61190ee4b8184af21c8d0b52a614c2086d0ca1bc9989525e21c648f606f22e25c3287b2549484f23a1a5051271272348e98528617c4147347c234488d61430f62443595e17c3e839a160ee468972d64c83785924c5bc4b90606f57c8591f26c5345456109e4cc9292f23624c3091943c25c4950b23e26c24d0f132132324878c212a8d9390e619c488fe08125c21cc913212a8291909b0fa46c9991a0fe3984b92251885)
(br 152
(k 7 20 0x24e4d89122215e244c923224c4a826c7b2341bc771290da2749d94e4dc2d48786f1442d4a30a315e4ec3490f16e2d44a49b17c2dc2f9060c94bc8b84aa3254c3256d18a26c4a44d9192d259c6291d43c9693735a26e538949221922969491d25a43cd695e1364648d0b54842d44d88d2724b48b96f15e9d8a992f28c97)
(br 75
(k 8 23 0x9ba7605a9aa3287706529c4e89e946276c28978874dd5512d1d415e93a9a1594b56905cd5529a88a4a18a1c41fca71464c83f888aaa82897a3a45c4842d55543c1d482862abe2bd1909107f12d2d429d2f0b5494908851dc2d57727620a3284093a1225453d1052be4bd190a695e464429112429b89393622e276979462a64bc9093b10b5843289b32628c6f0a8a9a8789a07d2765148c8831191a42c91d2d46296911a11a9689692226c4ec8ea1e0e24c96e2865648e897a6e2728590525a0d28c8aca1e4ed29)
(k 7 25 0x5785784155f29c1f08f96a16aa592d1873243988e16a2544e8a708e978b681ec472aa4ec458332d25bc6494b0934bc1d44c8be095274af0991449b96a2964886493d2c2264ac8468b62046288f9224944294e09eb9a9a0f60f64a84894e1cc288851bc06f2d47b0828f62049d0d22644892d2dc2a2578a393b2dcaca1e16a10e19c4885b2c654c4991721e24e4c8f62743987f0a2418a3)))))
(br 142
(br 87
(k 8 23 0x5994e2729992929a1428288294d2629095114b444408a594d244534829aa25e4cc6aa1e19e19e9991611a4149c8d51161857919524e42c958b710e4ed2513108d14e649251023781ed251664b84c4a1222354615332ac2ae244408fa1fc9490b27a26c2e93914d1b4204ab24a5448790530413a998ac9312844ccab14647c4152b12232e6484ba1649d1709787645c3288b99e22e4b8b312730a48a3214e194198433065cc9b8b32162dc4688b16d2a25186087d0f647c9b03d936194298b7116878678b34cc8c851a2e25cb5)
(br 143
(k 7 26 0x1272d44d90e1a43188511a1bc8b88b52c4e8a30b561c3048f0c93142747312924429c3794b0ce2cd1909c94ecd8c38fe16a18c938b325227464891272494459062663044188b102274628b511a66c4154d1aa1363ea6e276878598b50b3414465530b553441c6f08120cb7)
(k 8 27 0x33c3892533e63ca988111e0b521c478851022ac3683aa4a50821ccf28c33c878e625c33c93966102bf85a85a9363f837a2e142488679161429785a94e35422e0da47922574678598fe22c518b50b2648878970e64cc8b92f14e2cc458c910a2226788727424a6793328e2044998f122142478c922e8588b80949b4cc3f87b1aa41c2848712e54c18ca70a12cc136878d220c1fcb52dc2d4878498829664447f18224e6493710752c4089111a2a24584b9294bc0d7a0eb99422cc349210972d44088b1332444152b11a444a996e16e4cc2785090216a3f8d52224d84291e0fe20e978b729c414a88679422044888525e518fa11e1464cc3d9221cc419250ea1a44bcb71360972dd0f0339365a84792f0a2558478912ccc5)))
(br 147
(br 87
(k 8 24 0xa71326fc0fe608691aa594538a58f6182d195f14351c2aaa695f25a97895a161374457912f19d52c508ab4c42ac9b99e3189790b20a26e928e61560651cd5d4a42984dc6794d15a29839a5626498867a5216a3689118729ca1aa615526ea689c8d5414648912924449486928a2644a4324991f4445191294c44bd434cc13a284630695546482d8adabe4c84a89d132a583a8951344451914b14e948c69392864943b90b4dc4cc912cc2169494b30e54cbf95b2562525a85aa8670c3259335a036059a32f228692859855a4a20a494b68ab5dc56d3929a0fa60892a8a0e6bc8330b564c0d9535544885994e4b864905286564948cf3022964b82d8c64b517)
(br 139
(k 4 12 0x48a3232453848abe20cc987d16a4149696f)
(br 67
(k 8 31 0x20a0bcb30f616c5b8d50c6166419892ca2a64b57712d6bc5dca9b0e26ccd85f2625645589712658c5942c24c8a120e4e4b589514e564bd8338fe58c158ab12e598930b546ca688d9532c62442aca70a75944083f9325ac998dfa525344505f18c58c999aa23447c7357c4b525099a3e17cb18934ec2cc9b8338d1aa6afade0c61fcada8e09b1fc9687318a2b49285b1062dc9b93342c414509111024b425d190e60ad2d4509323046485b11a2740b4b71294cc41899936164cf)
(k 8 28 0x538a68b552cad84712619cb788384994e2345a9472762148289d1421365b91f2a609326c7b57c1368f9061923e859a6e25a558324b3232414ae8931061f42acb716a3f8a59372669884d85a8ee6081d45b96624c4195d16a4b89b9191024b43f89713a444948999562dccf12d19e16a8fa4a0b733c3e8d51924145085f0ee2225995312d1569784c8fe49473056ac654c57cb312b4cd0b01263f96a4cc3195b16e1cca98b357c558cf26e5fc2d51f1924bc69))))
(br 87
(br 75
(k 6 18 0x12f11e3e93115322c9091912b2322cc889370de64cb99532626b48796a16a13488a1625e4c5291432164aca28b31329284e48d0b22843886f13223ca994e2521bca194b28a01e4780b04642d17)
(br 152
(k 7 20 0x25454c6496a184488b711a48470d2d29626e88947129276b788899b2ee2349ba321923044e8b715a2442785196a50d1708c95f25a4ec5689d45d39048a2e478c086d10e2444784698255819246839a1e8b8ad136464a98b5117574a593724a50868cc915d52c8796308d23cd688ca524dc324b30732dc9282d54b50d2f)
(k 8 20 0x60917414a492f2b21394ac5bcaea161668f888a5e1828b8c61112d4b88278c14141e895ab605b4142cd4b0dc20a59a6e16639b2e1662a24aa9a20a256464908910fa494979822683051124a575550b318224a88892a6e4bc488a160452c0ec4dd6f22e494c125e2443e8a125a5646f0a130a5582351f0c14ac9692108d464284a70752d42c850ab62868b83da9a22cc90611115748c93913622c5753717b4b422c731054cc2852124a2ba4c99e0b511f5749c98228633d2b1432723694b0b74941352d0b51115746a905272aa88294e2ba878398a5a9a28d1706d0c152cab92f24a59ca49211554e5334ec4cc2d4cf30a354a192f24a2445b86095629d29)))
(k 8 28 0xa6a1e33ca58ab14e2d411a879262ba9b851a0e256bb883a221462b8bba4a17733c94905296c1846a3e29643caf88899e9988f9aa09b06f26688abe4aca38cf0a59369489695f45c57c629925fc4a47f05351716a4694b0fa354ae8b2a524950f09123d310c922215f34633c92a762de3487f3366244791f067a7699936a284d8465334a48b8971423247b0949aa1592642d5291aa1aa8ba7646464898a221568285aa3e25223e5cd3b22e23d4b04f46c41c888c920a23c21d1f2361ec8ba8a41828d1b4bc2d49d898a6e45c978c920aa190b014e3c8debc83991ea98538948b48d21d44c89b96a4442354b0f62626a9361aa508539922ba8c89092b2ce4dc468872863545193320e8283e91e42c97ac612f444b3)))))
(br 98
(br 97
(k 8 24 0x10e88850c99048932544989430650a28893b4dc4a87b13a12f2643191d0a22544e94e13e2748309123a1c4b71364b86912d0632325389d2042dc428a31bc4642b629cb292d4649d86d2b22324dc438a30fe4ba222744f91b0a70f628c448970ba1dc25c714c426eb59324685194f2be4bc4ca9a021d1f13e889320ee1ec419022b29084d3024c412e5b42cc55262a58e226e5455f0888f64ec9791a12e8e89787b1bc444670fe26e16b2655910247ca196d262968ac83292e5181a49b23e264b7093a2222240a325a85b9252c24bc4c91743c09f5ac939661fc27c3710e1acae88311b604255390be9322223d94e0f62d5310e622c0631c51127a224ac9192421cc9881f0f620c1c43b1024b84c91121e4e81bc8f97329e4dc4f8914445993b0ea2044d057c7b2625ac47d370de275390a70dc2685129a24405ab583b89929c3d85725c2447328cc9)
(br 77
(k 8 22 0x4dc2351102d1b43a87b0754642348113751c9596920e42c4882353b4b42ee27cb2a225982f88514622c5385193729a4687b0fe4aca387925c47828c5b87b0ad2d41853309f2244783194f35a2acc124a8887928e4ad310b51561fc4796928408d02d4cc4d286114465951ad20c2cc26a4a0ce1ec99891146234428830c23a813e55a4e2664686f1461fc45ad62642d463444479470f2348234b72ae41cc489f43c24a878b18a32225a883887a664e420e87a4a4448c86091e23e518ce16a3f82ad3327c4584194e53c4dc538ab13343c25c8b166c288383b14e408a78b520e58c50ab214615718c5b8a32d44789f02d1cc4588396620428ca75bd1d)
(br 135
(k 6 19 0x13311f0b52cc5e53d2762149998511646487087166b780942ac5121c458b52d665d4f4745692b25e4b48b899)
(br 72
(k 7 27 0x14c5984f8e21a4318751024cc0dc990f21928b87328e0972650b12d2921e4379312e65a4459374bc29c830a72140648ce53a2220d190f614e478979112a21ec4f8690ea22c9994623212e14e598892b241cc90e61ec544a310a22c3a91747408d49d3123a204b088f0f627c44497166264a68850f25b89d06f0994dc8b98213129ca294d1061e45191f28e42c9d95916625c478992b423428cc915a4cca1)
(k 8 25 0x2d48c8a72de1fc5654f0e60de41837a5a2744b92515920e47d4b0b51210514c4a481da7253445a6e11e33852cb529a5442987311654c51ade1fc4449ba3e1464cc458670ea1e45084b9560de6083396f23e5aa3224e232998971665b8a689bad65dc4dcb514b53d250ab1123045995314b2d43fa360ab2cc458a716a41d594745bc5b8a730a09f4dc83a4e1fc96a7604fa3a9b877099a3a5988f25a85861420cb529e13eac94b25a889ad0f2af89c91b0e25349d8830e64cc4a8338a313a1cd110a71b44489708f2cc3a84e9162acc90c126e2cc5393226e242598a32d24649d8c90fe2965a96f10722c3195f1324b54708ca3a47d17)))))
(br 89
(br 97
(br 100
(k 8 27 0x8289b92923e5149894726649c9788907d2448589308912627c4a8278661ed7d06d07c398a293124213c57877124254b1091066329820661244f95914e3387505510b2865b47107d4841b89b98246c4a57d08e0af23e328c61822493229a4e49790b0e61951d064c7d2644f81c92e14e3384709a05f25c8e95329a4e44191b2664dc1d91f03a2bc3988709212e5a8e20ca2447f0991ec13e5a87f1654bc858991224a89483f8e2534b107111f15c890438be0cc4b8a713e19c8f84a8924745b4995f511098a5e4750f)
(br 90
(k 7 29 0x1552a29390f27a4dc2a88c995514a7844a1652420921302584af84457d14f5acd69452be54c4f89530427c67034a223894709313a25c3393713e3044449927a2968d9492c28280b46911227438a5e1452654d10b2323056d01454b2324dd114c444457826c652655909f12e3051d0770f617c8e89b12615c4448707b26243c2f95e1fc2084d13e2743388a0991c475)
(k 8 28 0x182878991291252c2514908a9a5e5893d0ee2240652dd292649c89b22256cb584a5114640ba8c87f2fe9392e14b2dc429892be484c18912da51cb187b1274dc9d018d6b2644287f15e5bcbb9470e24845bd1d24e05f25c3a92523a2c4aa9a33766acc1a9e14cc98b72fe85824215b4bc9895d18ca39194dc9c95112f51426e97a165bc2784e91927c4d8aaa4e1fc970f62dca7a8616e8f93308311916e594948a72be5642dd610c12224c8a18e22543aa4e16b4454d0428970da6096b2a6a88948c14845fc5ba1623ea48a28a189b444a68672d61d537121474222a596b27a474a49274cc274126a787f0872bc3d8950ea474650328fe4489f0890e22542a83b29d3909ba9a87a0a09b9224e427432a2226e4e4c11394cc90a0a4c4978b12328d84445acd69271271c4a892e20c238551364c8194a79390fa26c9291120a4b8a72dc2dc4d26647c5ad1b0992543d91926243d2d)))
(br 83
(k 6 17 0x3d90e2bc2bc712622faa69293264bd271270fea18671620632642689514207f23a328e24884c91e0932441c49f0f61125a882a3625c0be488ce2ad1903d0994e4a3)
(br 103
(k 7 23 0xf65a87d1924bc0712d49985d16e4447d1128e8ab0a1a0a4dc9d0b50f6194af08923c4cc6247d28c2ac57a7211239860511127554479390e69283891d11e28d290b515e28c4d88f2542621c46908a1440b87311126c879611562844194d2b443cb109495e2dc9695113a22215e858830e25a8b111e2ac879321592842b53311d2a24447d1322c485)
(br 142
(k 7 36 0x8512e0449510ae4e4309361fc0a92708e4140e8971a42f83e8e212e1c45d13928c4190e1123b8449372324145195e1cc4784493e24a1c89992210e20c3987723227c3f92f2ac4144d04985526615c418631f42687b0932d4828a30e61b41c49f1562882291b28423647cc105f444478a3122142999572724bc1f41f5191fc245291332ac4bc50ada063284438e6272444978958be5794d10507d2d43314f266879920911f4b70912c43a89d)
(br 91
(k 3 4 0x99414878b1)
(br 88
(k 4 8 0x12225c878c91322849687f)
(br 147
(k 8 27 0x2bc9498250c3f8a10af0ba1442295d0b5464244731334a4b583ba9e25c26c7f4142645a9292625944a8d22523089d0991424a4418972141295848f9433244f9051f4151254948c904919438841d052841c44504c92a2e8948c21923e9822143246921c242828ea19221648a360b517c21c50caf05f24c4a9920e202c3a93e15e2d84c8770fa3c80e4b50c611c8305f0af3259305aabe20c7f09916a4b8ab16b05753c5a86629650c8395509b4c55d04989490e608ab13e0d24d8d393247c53c7f5f4464254b515616a99aa20672d4244994b44ea220438ca284c12aa4b48c84d95620c3f89713a9c85ac8893105f3042688912a574c91292d41f5550994b48d8a7a0e192a689d107284428ab4bc27c55855834a525a8a12b45acaa9371115352509915e46d59)
(k 8 25 0x87a6625c5089493624207d2b6858cf8e26154f0aa266318ae88f4c43f83e96a1345083247d0b51ec3f9193261c44148926214513c9115343c1b49f12a25e414a7942608a78398993243e9460d25684b8a1050932554c087f262464c94e4af0cd93650cbe90b49424c9892512a2623e9772da18c3d888a8a174558830a2a884889496a26c92899534216464305051221844c84d12a43c928a112e578b293641c8d90e08f26442d3920e46c438a78faac885))))))))
(br 97
(k 1 0 0x0)
(br 162
(k 7 26 0x5598205aa3e5790b1261e4418a199e16b16a244a695a4d84695623d110608b51bf21c558a706949459c910c145c459512b4289474c44dc9d0af5644c92d1421d44084946792d2b247c3a93642c978630fe2bc8b8b52c40792b5111622d48b92f12252ca696e4148e8c9)
(br 80
(k 6 27 0xb50af16220e1369886f043a7624c37a9e2c4939331121ecd509b43c41d530a210a4688f2b4488518cf0c624d2f20a16b2d43f8934748c84c9561563984789145c648c1)
(br 88
(k 6 27 0x813544791d29a4bca98278fe1844294e1cc498a32164a4a889f1324cc8b90f1822ac09f4442353b12b2aa14ccf0609569389d946276499431375645b8929334b41a49914e5688b0ad3548591d26c578b5)
(br 142
(k 5 14 0x13716e26cd511627407920c9785116e5a8fa1344788512e18c51891)
(br 100
(k 3 6 0x9894d05a1fc2f905)
(br 130
(k 2 3 0x1264d8b7)
(br 86
(br 76
(k 4 9 0x53ccf09b09599e5786a8e22dcb50cf43c47891)
(br 40
(k 4 12 0x6084c54b26e42c9112627c8c8a310733c87959)
(k 8 30 0x971bc694dc4985311629c8b88332a11124a4bc9591749cab14b534019c6926cab304539174c44dc468fa354ac8a8961171252988ae94d137266534a9a624844b92923622435427ca88d508929d4b49c2343909b98222a220938494c126d3b4448d93d2564cca49295546f5470d54bc13121c4c45f08741c4489714b15ea19aa4bc7122e13e08753caf42c57426ca1846a4e98955043a5262488a9aca83c8a6a4e4c559034a765a4109472624bc4c4710b242c309172529688383b95e6796a049aae1ec4795e25c418732b245c97a1e1334dc2bd0f2442d44c448953444b18450ad91f49c2490722e43c8728e42c458a74642bc464cf2224ecb587915641c4184ccae90b2564ed3724a41d2725a29c478d51742626a88f23e29c4b52909b1f41145f0f641ca68af04589710e54c41927354b509b10623d190910be1f4428af12e53426c83838a9a25cb52324684788343cb7)))
(k 4 12 0x10608321ca6a965a8379262869688f0c65644c92f))))))))))))
(br 100
(br 110
(k 8 32 0x13a0ea4889715e4e43e839a9a23411a06529ca39312f21dcaf1432cc4192f0fe9c89723a12e628a19221cc87850d3918a9988fa522864e4a39652aa4b4d496d292234449312e68a8a189155c25c9c94321e20494a9a0a150d0b12b21ca307714e45c458412564e4a50a11970c516b4ed414bcbc8711852569c83b8f222418a979592164e44494f21e29e538a78fe4548bae22166448b92b0b315ea086368440856d2f256112a197922eb08aca5209725ea194a4c829e9c88a8652d25849c97b2ba515412c625a859751435ac5154d21e1dcab93328c8babe1614e494a4e13257cab0468b114c2cc991021bc4a93b14223e4496103fa86958948fa252a788707f0f6584338890de4c48aabe10e3b821c9591a19c731151a14ac448c615e2565992e1321bc9495f07a454a31560b114c308bc92b2d647c7d15d17d27031a8657d170a142cc1)
(br 101
(br 97
(br 140
(br 87
(k 7 19 0x4d1dc124388f64542f85903a94a4b8528760be2b86f0991cc2647f05d16a1c48b07328c2445987b0e61fc4591d20a45c518ca1665f48704c8ca9c84c8858c61348b88723450c4684887645c9688b0de28c2d49726217511)
(k 8 25 0xb992704905a8774c4408ea12e94852a960eaad8adafa1944a45a98216a3f89c84a94a4c8528970a556c5f4c10ca278164a337261c358832968a84a83f96a4cd774bc33828d312ee3046f17708a8ea1c4454492aa2968b8b19320e29484a9370be484468712952f0979223284bb261eca714304ca96132a094925a4f49ca5e272a384bd8531a5543f8a328e9490512914a99885a8a0b22ea30452939145371391314bca28650e22544893345c56c5291b12f4a4a994720a4dd2757c24e514998c50b42b8650e625e5a98f0938ee14e8a89212ebb8afab612e9b86344b95b2ee47452a5ebe84a98226649d932cc346ce852a362648a8c50ca1ac25cb313128c99a1e0b2182378b322a45ca58a58be4388e8872ee122248c128a0cc3a8a28be14e5155b27222c378a314a4551f))
(br 158
(br 135
(k 4 9 0xa083198a5fcb39372662bc5294b)
(br 98
(k 6 22 0x5051531649ca38710f62ccbb91725e5a43a9bd1414744bc8fb0211f5bd4909da92a28a48d222a25c5986d2d2ac8518b34e44bd31)
(br 133
(k 6 18 0xa4a4e4dcc59853025a449d290b0966ac89caee2b237915129504264528be59c52448a8a2924a51d03eabe64d21)
(br 83
(k 6 13 0x18112d4a45153923a29a939151172364dc9994523e4e4a51275e4282c09452664e43199b2960ee5287d4c42443887f1465a4ae93328223a3e96b5241f49993723e47521)
(k 8 25 0x8705996a3f81d47f2542b84594a19c1fc5f07f2745e49086b0e62742753113b52449c472824e43f84e8995cc408529160c2245592bc50c6f0730ca51857c4d1272be9493914352c4bc5f0af48451897a821bc8d93725c2bc5a87b0b5264368459021026085787615c2645f0388ee4c445895272504a507f19c2bc6f13a28c2d2af823a8a46ca585f0de26252c9096a4dc5194125c0109d83fa864bc519692c64156111720ac681fd315dc4cc8da8252c4bcaf8de29646c5f060a52614a08b313b484b48a32728f91d6944ec5354b2b22dec992f2a646cae98528a5dcad86f2665a44ed21117266af84a47f504484a365c0fe48452abe286a09392b2282988a0a2e475891172925048fa2a2762363f82949149c5fd2915f5dc9089788d8fe2f89394318cc78979432e6b793712927663c8e9872f25aca692d26645c109732de5054b1431bc0fea18a54557b)))))
(br 176
(br 41
(k 6 22 0xfe26464c7118a204498830de1664a80cea5922204a712f29a4e88ead225e56ca38228c650494a621270fe5389896a8d81b53159c2bc8fa2e43c2bc2d5314ec0e25753125247ca30b517c1845994b30429d0b)
(br 135
(k 4 9 0x4c4a09290ca12e598fe52c578a5)
(br 32
(k 7 22 0x11b12747c8b93b2961bc2cc518c0a3665c3085aa2e47d5f1275bc1fc51a160ee52816ca50861344a84c4b51d4328c507f12913207c972cc2486b0e614a4587b10212a3784b811891314328a528c294598a33052f07f07f26428d1f1020fe4a90e0ea1b45286f0a522c0ea5287d0562cc3987b25c0661d491134244a18d60f4244c109715c4084c90e1223f885946578368972524e498867216296294af0f628c9d)
(k 8 25 0x29c579390610912bc19c4989529c43857a965988b0a71451fc7b0a725e62898893a665049c89910e63c2cd4728652c9d87b22e5bc2d42642c86f18a05a3883b25c2e87b09214b244ad85d03e0ea4b89493259859a169785a8c517c4843685f1272d41c43a9932ba4cc93a164e42b94a12f2949d8e60953143986b0ae5e43787f2ca0e4309160c623a3895f09112e07a3893949c2651107d1241c53109119442c989211641348103890b25c2488e0e24589d89921c2647f2bc2d43081da4e1bcc11dc2bc9d14d1456348b92f2aa66caf893a525049c8538760fe419690be4ec608608de8f84a498a5e4cc8d86315542c579650771b44e4a50773040fe9886f0c642c5785f14a46c4d23e274a3))))
(br 185
(k 8 28 0x4bc06f22a629550e21649494d1824e52f0c63b85191a18d2525352f28e4e496abe31aa983093909e1cd3303b8da11a8a8970d657802c7f15e4e42bd5312620c438c112f2d45304c52f28e554afb1a8b86084c8af2ce5fc8e9292925aca293914da30592945149083ba824b499858c90b1a2043891d3721691127268c6085342c4c4628469822944ba1e22a4c49d08aa5e64c879312b642cb303b85b10214c1b9290e60fc3783b92a554498c10612952f09928625caf21e2754b06d1822cd77)
(k 8 26 0xa18ac85646f0e69b88aaaa24c3a9272f2dc97f2ce58c4dd3314d1114ed4b13b3263045296947449d0514545c1bc25ebf96714e50c279152d2a5a521211bc52a1627659c8b95923a5fc85a8225e3f8629170de42c529792e25b4599632665055f0971492762868a94b23a4cc56d2728a97888943216124409932be1cc388528ea1fc5a95e21657c29527276514b5856c971fc49c5b13c179245151bc1ccc163423e6292f23a2c6948888f61324a51508342c10e4c9822821c43a95911d10428d3922ab682448e9456344cca58e22863a8a6915141484c08710ea2c8454911bc0fa9490218a9c89782086f25c458730910ea5b4af0fe468a293b31a474599823b82ba8a8aeac69b9172661fd3107b22a4e850c9792e4e43084f2946049d99d2da2765643a95d2964c48b929216184773465dc3051f1171314a47113b0c14849889d22e5dc8f91b104484ac93328a4c56357d8507f25259d0f)))))
(br 142
(br 98
(k 5 13 0x29c29d0708f1465986f14b4c421c97276146878aca5e16a6783f95611639917)
(br 133
(k 7 24 0x2fe2944e85094708d4cc93840a6e57839922066948938cf12e2c82bccf20a23c838931062496712728e2f8578630ce17cc396b16a2844187f12a24c5189723612e9c94724e16a828479220fe2998212e15e6788f1bc46c5753316a49c2bd3914e25d17)
(br 78
(k 5 13 0x8291f19e5249497725e2448894b0c99211424e4938972bc8391f2345190f)
(k 8 30 0x1644448394d0598fa2bcc11160aa99894ab2a58a59022960fc9522e27282843c9995e4c49d85f0de3044a89312e21e268b51335fc8385656d4ac222b685f2ee1bc4b9075ecb585342d4bc4e43589318222cb494947c8b91a28c2424bd2720a5a4a09391794c48794a10e41c4b9561372f28392b12a25c5188b0ee5cc9e9612ca4a4c699e1821849091e28249c878a09792bcbd96131ac48308811425743984391f31a608a991628c418910de0eea08a0ae6182878fe14e2d69b88fa4e33c988af25e45c958b591723e22c9393d514282a592728a0e6bc97d145594b195334a326b593d4cc2c697838a964dc30455ad641c98aea2ca134529612f2ae8304998af16a28cac88b2945ac8111f2c22d43f9492ea254939592444bcb08a71952903390e2444a8b52f224e3193125e1445584389a888093184c12944f4bc91f22e56caf08d28c4a88b4e519))))
(br 147
(br 87
(k 8 22 0x5751911945c8a94d0ca5249c897a4215d50ca68cf444232a188cb0e10ca392f56c5bc4e88112e1dc8b87f153554c992116118d290ab0c661c8ba7642c296a19174ac4acb7af229a0694bd172764a53d02ad2926230e888cf0b54dc464b0af2262959390b51875852118ca9ac60318ee2d8392ce1542d4471a322a534de96152c559370bba8659c9793729c45cc493929a51c9e92f2422acc3ab606350d932765e4858660fa2a63f8e60fe4f43e83e9320fa328a5a2e27a82882a562c21985852907f554a592b22e5586aa6e2b68c81994722ea1a661611f41a4a391924461cae911137464c48a11d4244650e60871f53315f1fc16a8c91a14e21c488610948ca234770e60b66789726452c909334acb3)
(br 103
(k 6 25 0x4ba6213ca693b2924f4309291024443287b2d4398a98a55140e6528b616a9085aa6612625ca10499823f816499a0a4dc40949272444908a127425c9588610e458c5)
(k 8 27 0x24c2484b23e14c4c8810ca1664bc4b8c509616c2cc4684b1fc17c3f94310ca70b518c2225a88f96651c4b90b0fa50c671314cc25cc111945c3d93709710245c6290616614e1668f86911a4ec4183d9325a84998208396a5844c87b1aaaf92e1648b90e10547d2b02ccb589311a3549d88107e538a582d21630e9796a05a3144309345c29d3310e48821c9312e0ecc10b23b83891f12f2422328f98d2162c29488b8aea5e59cc992b11a4cd3105f18cb50498be09925c7d10e4cc8f8633049c94a1222525a8a518a14a4b92a121294979331cc5fc2a656c83917244998750591dc41a5e2c64ccd509315c25c3e8651a41fc7312a0a70b45990e0fab395615f0438fe60a6641c3689712f12e42c3d9052760fca708717c29cc512f45c4c94202e2c24cc13c7f10e59d5f296314959050c514a8f93727454c2a65a8f664cbb94306610c8a88307b24c4b8a51421cc8b)))
(br 87
(br 152
(k 8 25 0x4e45184683a84094625c5b4b550d811434a4438518972444e8a18488970f61243a8e20cc5084f13a21c4594a11545c518a12f213c50c8110e274590a592e2347d0268deb983891e2321bcaf9372762ba0de4687b11522c4789d117164bf9112de4a45053750c29d630fa2525a88894352c278c607a4543689d142298b0895a8644450d2f0d62944787d54c234bc8a193724213c7d13711a4bca084111e8c90f2cc45c45c7513a1c47308d28608a9c94b222414a493b4cc4cc2855d0a723cc697925202e4e8408b214e8a8911692d47f)
(br 148
(k 4 7 0x15d26650c4889714e12e4bca5)
(k 8 27 0x2c21814646508b89ea864dca388d1434cca113a47cbc9674e45756525a1f44ac26e9ca169788b89ca3e4b57106124430a9c8734842b29784c91742ca98a331a2c2b297f14b55c4e4ab93731a4b44e91f2960e46350450d4d11914145c591b73020ee3128c8ea584b289d09142c23d392ce5542745944447ca993d0a750c958a0ae62325cca3a962ca23e3193d0ea5546f1a918d42cb507330629ca688591a50c591415e44f51711159d6f10b0de59c45850a8643c1f48d29a4444e51725c1665343d07d1cc0f4a70735e45a9c315d5ccac845a421661663188b0a607c378c21429689ca662be55895a1e2862c8fe07f11a5641cd634bc4f51f1434ac50d610732da29d211171211cd3904ea72524aa8a704692b0eaa1949454455210e65eca30731465283b85186523eb686613a23433d5f29625d1108d03ba828a839963294bd93d0a5584a489b86b3048884e4a557c6304d25a484529394cd3b)))
(k 8 30 0x5a8832f243cb995325c134508a724c319330e628c8a8a289789688d0b54a49c899096484a2a8616a4148b8a12722651925c4641905391a25c388770f6244438c215745d151072323981d41d47114e4b8951424ec2f03088333c630a0a5e2ee8b8872661cc4f04b87722a1cc3ea624ed0f11906129d1f2942d47f06308a9192953114358c5156d132194468a30de1fc8f13d1190fe989160991849d04885298262c08c971021bc2947310e1fd192761941cc7d2ac12e534a289127a484a508d1843784f156262398558fe19450915272ac88d84ba7651c878a5a5e11550ca692d32660c878872e614d171064cc3998a02846103a2343e91e25caf98259c4889e9465644e9210ea1dc53a1604b88f14150c628478fe4889486e0ac2983d22a4e43983ea6609eae9050a721d310c21428585193247cb3)))))
(br 98
(br 85
(k 3 4 0x11d21e23d07)
(br 97
(k 8 24 0xee25e4b94e07722447c244245815042488fa7243c8c89dab28a88aad2272ae96525a0b64dca4a6214d2444553129e1d4b087113409129c8a92116a2641181744d0ec7723616c2b92e09a399461ac1223b89712a534448870e64e43191f2cc47c8312d15b564a093123a27246c8fa9221c4e4630b63d8224770f61c45a93128e42c56d170d6274598d205f1062647108325c2c489071244132244771064bc1084d0fe4e4c083f84d25cb305f132124378379621fc7b0b31ac12e3b887262154378530b647c2e84f8ce122368388fe17c5881f0761eca703d94e5043484d13e5cc9b93a03192217c469610f621c8c87f0764b82b1121123989f0772de50c3791747c29c5328d11)
(br 57
(k 4 11 0x13e2622648e9664ac9d86f2722745088b)
(br 156
(k 5 15 0x284a316614e3f9591071bca789f0ce45c44a3a33c3a897)
(br 81
(k 6 24 0x4b84454511146c9092b2ae4b4a74c48584391145c5d4370a622c25c4748a94e084298372d622d3b0560f4ae91f26604788723e4894e598990972d450c69)
(k 8 29 0x388770a794e1ec3187f0de5141663d93e20c910834ec0fc8b13a8892b0b312e46c9904b87b22a132599224748792b16c26e1454652729e22d110f22743688891226eb493b2ba4548b92f47c4b4889620f612a1c48d92b21651c3d84449b8ce5396614e5895d05990ea095907553c24e88ac60f637898a5a10e4e8488c612754d3b0b326410e2d8990ee4b45f0a693b49c29a4ed2729c3194150c29c0711351123251c9e9592ca5044694d10e5986f1022745887b0a718c8e85f0ba2649741c2620ea4b88b1024cc1d84929c21c7b112274a104f06303b9663093325a51cac84394204f44458a8a5c43a94325e42c4c5170de26245c308989421dc9722a488990a722c8f11d027d31444ce827d1149c8a9221bc45838a766243c89d22e174508d20992cccf))))))
(br 89
(br 133
(br 81
(k 2 3 0x5848e8a5)
(br 102
(k 6 17 0x12d504a2a5e4dc9c8c2a364ac8e83f89f2564dd332b215d4450711120e938318510613043490714a1d4828cf53c22260caf982618a78aba3a9489c9290ea29caf)
(k 8 23 0xb51371ecaf2e646c26ea292928245543086564618df92f24e2424bc2bc938932ca5244aa52a7849cb0a52505590af0e65284ba362e656c959612ae29488b2614a49c3294214a4bc790cf1271c48d8a511227c4b8952d49913714552c444971291344891b106254388790af1fc8f03889994a5097d0fe14c33869057a8a478c313364c8d8950f29c84789714a24cb789f2722bc679054744443d96212e15e27c892c25145885889f0f6328792ca23425c9309a1c44a85793224ea482bc9124e194ae89f1860ca4c8b109723a4a8be2e646cb792f1322548894313ec9827d7d55c07b57caf23a264b890513e5088e87d13223a498b112a4798213d25a14f2454949c244c114b23a524ca9792bac99192725046788f1111821d4acafa12507)))
(br 140
(br 136
(br 74
(k 6 19 0x7f0910f66695d08f67c8391d1275945e54111d2d41ccc30ec5946682f96a4e4210c310e2525a8668fa24c288a13044c89496528a52c9b8750ce33ca08b5132b982b88d0a21a43386b00e4746687525c51889)
(k 8 25 0x27c9791d2e633c8d91f26e25e475492522522be9b92f4c450c7f11d50449c285310fe9993909795f2448395d1cc1229387f272574aaa8a18d2524893216a1cc3f9072aa604bd85d2726c4a283892ea78475bf132234be91e29e4bc4f88f2e663453d1b23e50c9b8732524e44dc47929296524c99391262d53311d50421c993041cc5a89928c5549693905b12e2d5310711d456d411434a418c97a6e126182978a7286a78d398d2644dcbb91e14b4cc938b529e55434eb28890eca0a8a25a1cc53d3928c52c30a3a5784b85f14e1741c48910e6a44f8194912642d87b27206364c8d26e5142443989f29e137244991821fca293912429c9ba6609f304578a1a52504a797323a19c4bafa6182e6af91f15627d7920e23ca19392925143a9b507f6841092907d304cd))
(br 150
(k 5 14 0x1c4076389223345651b26653c53c8f0c348451a5e4e4a2931)
(k 8 21 0x24ed1858527524518a588f21e6151f14a29cac88389ca6628a28c47d3709c91e9991226649c838a514629d6509ba0e18cb518620ea089c8b297323e254a498d3056b08f1569588faf210e27283a7a29668d2913933d1d01f56122a6093246c24c4854f20e2728e848ad623a23c5311d4cc24c8393115e6749c8a723e668579330a22669491f1ec29429ccd23a2aca114946c4c4b5067a9e23cdc893aca29ea496b2640c20921944691f244399212722424b9321fcaa9863022e6122a48b513e13e9ba52252aa83eaca13e2e83d8a21293345a87325424ca116d19a14248956234244579320fa479820e64c4a34bc08da7a93a3e19a998d0a8a236ac88fa4256c41d4726e132a48a30cd4e449c6095e13324d310389222bc51852a36334998579825082451f0fe2d4b985ad652e68388f99a33c478a315e52452d3950c126a199d2ea5ac4787514a2643e9812ba644539494a505)))
(br 147
(br 136
(k 8 22 0xaf88305320e0bc910278e21fc7707f21c4681c51f0fe5a93716110e2c24887326e2345f03eac2334398c31565745393e2866c447c8399a1cc18c7d1941051c4618618fe46c91162254398ad90e09f0fe838fa11c670a71622acaf8a113e24c3e9120c329c398b11561ec4a8470be5743b88d1740a125e8387723a30c3993719a17c7125c50c9999e15b58447c7108e2521c41d54b50c50c9726e5781cc328a10632bd8d13e33c30889089234990a592919e5348f9891c41c50526241c0ed9f2fa4e44e5552425142bd373622960b52d162a7852d4f14f56c9b85f0a250c50ca58ee27c4dca19292bc0fe4389919a1449490547cc1)
(k 7 27 0x24ca481324887d4bc678490be5e4ae8b2949334b58e22923d88728a262534be85f2b221cb51864cc4bd2114b474a3854d1d46c3353923e14a5789794f23e5844a93729a33d29083a92296a688ea724cc5252f14b2644e547028a5e47c47ca492651d5f14d15328e53c5fd052d6c995f2ca0b550c7d12a0aa248b197f5f4125330bd9262bc9c99a23e9b857a2a9485354926e29e41c33895286828a14c4c1))
(br 161
(k 8 22 0x2962222f93723614d3130e5ac99825d3112c518371320f49c8498b7932224488488aa28223848b022229b83892e26211e96a5e1454bc4f87b16a4c4295331fc4a48f946146ac825d113025bc519592564849c94728233c8d2bc0970be2c4a691f0b6124998e24e45788d07f18d1107b19c2424147f23e23446c6326613e249821d44a41c4318ca12e978b5ada294ac932618978be95f0af2be9795515f25c9c92d15346c838b14444155928e2b2a0aba11f27261a2a11e0a215e3a91b11147c9c8e24549e8891824acac947060a9e09ab1861ad24c52911112f1c44199e0514443a94719e3050703fa9e12c2f8889862bc9e9150af11e8f88928e56451d2b18c634b990711247d3706198218c838aa26208f4cc3d8c14446353711256495861a722943052941462c0fd412d630c319292b21543d90719ccd)
(k 8 27 0x26615f47ca588f8a316a0769985a8fa14129a999390872d44984d304678b147441d590af863445452341f50508896b12a4e5330f658c8793d2b2454a399a0cd3052907f16a0a10d2578ab23a6086715b1ec538334608ab2522544b98d112182a29311fc338a316a4dc8ea2219a8394b4bc13357c4b4988fe88899a9a43c8a89716a23a8381fc7d1565345a91d4bc57ca7046a225784ccc14a4334671464888e8589829588e95f1465285782d0ea4c41f443833304ac83e939514528cf22a2c48f0146a7922bf92d272524c893720e1845a95910e51c8f90519a8d8578498a694b2c24549c89b90e4cc66ada2722888a87e43c57c7b30453c49a361d44c50513921e948242504c11fc5d15b19cc3097ad60915ac478fa454109590c61e499)))))
(k 8 36 0x6f0e2938a5244b795d0962044e89512e53cb187d2d41c4504911021848881683712219ca089f16a588488b60de5083f91e2642050513a1023e9061ac1e4418415271fcab0b525e5742f849072594b195929e1f42925a9552ae5a4909aa27c4c87b11e4e4a08b124c64c222489052424dcae93d2925b4b194f0a51c43e96a5f4509592821564b8a999a8c84ed112424e49b8418e22a68c83896223d1d0a51aa4e48e89d0ea1c42e87b11e2648d049c224a7a624ac8f92246c4094109a1843c84894a4e414a5ecb194b50c8a91b2561649c8cd25c1fca10cd1c49096216c2c649d5f5644ec9885b53412e9d8950e2498990f62c68e86691e4143351909d8fe3e89d11a3182443a9261ec244632ca2849c89c92d334a08a4ab24743e90511e2650b11d0d512613c368a149c3c84308d0e22848c92224e3f85d19a2644786321c25ca3)))))
(br 96
(br 110
(br 148
(k 8 29 0x17314303c8850fa1a4932cc3d8652ce1432549ca563f9370599621dc3c85f0fa3881265992a23c551431bc0fea89ae2ba254af946146264b51570fa4084c90e0af2865ad510ca23c9c95f21e5249707152c4cca188523a2868f8414b321e4bc7f0f21a42148f8ca2644798927c0d72662d4951c53b07d1665582d54307d1fc9791d085286958690d62ac8915116a0499aeaf88913209335c6923a25c4796b2c424d7b13e17b574d283321e6048a8972de5985995e45c4aca88afaae9b84145889921ea897b2aec489983ba765189d8af4e41949986d2721544b8951312d44287d0af264a689d902262828a350c9b143133594ae9492c65fca684bac21fcb389b8ee47c97a4e10a264334b12962240ae1bd332565ec438588fe348490cd2042645889f1022248f09f16cb485996a28d0b)
(k 8 22 0x589492d24ac978469495345089291747449c47ca992f29e494b8854557475331054acc48a6abe20a5241e51f2648a88e91525e47c9598911a49cae8992c44ed1704cae24ac6051750d39057cb122a9c89297d2ce42ca7af21364c8a111d2144e551179624a494d584474b514d08f2c48104d1f42769584386947c97834a4a214235490b228c2493112211f1734dc8591730a4692f45442c1ca3a24a474a68592565448b9395a423e3491d25682822aab96125e5b4508a1a964cc2ca924ac8b9511f4284b506289147c9c89514249414492a8a24c4cc27d6b3340e66286d1562bc514928a647848a1645c5bc5bd6b2729580588f22e4d88b89da5e494bc93926619aa194918c47c16295a5e2f29c94b292b68928fa11f33457466ad618ca292515f1f44e495a7618a1844887d23c24515544990ab8ee25c4988a9466042d51f2aa134428b120541))
(br 107
(br 130
(br 97
(k 8 20 0x972949097522249c4688f93709549cad10a534ad893a721461fcb78950d227cb486146c4f49893713e5b4a095b12a25d650418654a4568770b256c28c9110a234bd96d13e9d88791b13e4648f86724e2144991212632d0b08d26456c5954f14525248449a3e106a5842a1e0fe8d8a58b60ca4b84d0491111944b873224b30a6a3e2f6888419962544c45911a2222964a9325b44a488b1224e8d83f8a987653c9e8992be5851912723ead89ead242cb5)
(k 8 28 0x6593211a1d84d8a30b21343888d3543545b1530cb18c6f06f0af2657306521e25cb30329663c851ad6041264378a21664183784a093a5265c3490b0c61e44689b2643f8cf21e23c378ce26e56848846435922b78831362de308cf12e1fcc284d883a324c44b8af2760f288838b424683c8b22de4a83f91f22232c3c89115e0974a4950b2408128970572444d912088a3e5986111a1645105789f166b79320f21c4b484b912164d504da3e1c415c6919642c318812be23443c970fe1bc678ce12e4a44c84b91f0fe2bca29125196a2721a4948379122822f97f2d632c2c87910628c5692602793e204489570fe184b508233c428cb0b221c4b8af11e0ab893ac2948412d2164b511e15e8c95358c52d730a24e44c84b8ce0f2164148510ae16c4794f10649c9308d25419e4b9462b4a5))
(br 135
(br 148
(k 8 27 0x498860ce0ce10632cc352c4ed7329e4d8659a30dc52c5b11e136494a68930ca2b44792e2765782ae34936598a58d54dc26ca325e23aa982be989570de54c28a9614926c9894f2d628d4114d4dc9788e27626e4d9494cc0f2498b333458c276b092e5a4ab8ba99a5fc3553315f47ca69251fc19aab9692d65d46a97f13b47c9994d25ec484bc4cac62c6b29692a253c988a5a664f49b853c995244751f464354605612e6276668c9aae20c3553729a494bf8c08cd2dea792f2323182d88c97f24a02b98630996a595711e11f1c5530871663b84d8c60c22764b8fe2a232d8913c55ca685053b5448ca2a2821361964b8d529a2964a95758c55d4f1574948a8cd1514c4998651551e52b)
(k 8 25 0x5184c84923549041ade234c287d0c32c64d98326621c524a692616a264a3014616a82594995b4264af15a9d816a468a325e1463c8650b22be5889d98a2cd411154846901e55f16a2bd3b0ad1624d90231252862ad20b2ac2554c0862a9633c99a82525190909892924c94b29a554c09152c24c55105aa422964695511e5acb49330fa464891410f25ac4488f15a2ccb28b118a181464a554c0fe2349796b2662553b099504ab88a94623c57969354059504ad88126c2891b2a62622246184911e5aca58b110a54c8d2660d2b484ed3111254c478f2112628a09460d2528598a315e23467a321492d4498a9a764bc8d8c34851d))
(br 140
(br 136
(k 8 27 0x670f2314a79632de1fc4987d264b59491020b32648d11f26c2cd1b09a32c6786f05d18a5bc2893e23c11a22533236266a888f98a4a41f48315128ab783ca62136b184d9862a25a98d099164a30cd01f8c233c65a6611a3e85996a16a234a308d30c4995a08746c6790729e334a89290b549c568930fa4b80fd5f2664a4ca8cf0c6578c094f09a23c4297f2925bc4197d2ca24cc995d2a64a4b192f1535dc2a22892f5b44cd1d0650972b5391332bd0b)
(k 8 25 0xcb2944b8c30fa4844c8b326e53c9e8af0529320f22649308d1326794f133133294610af124264cd4bc42c6f12f2424ccb505196a25c498cd0da2b4448650791743e84b8b094a24caf1311bc24c659322caa782cd2f4dd2903e90b584a292127a24e124bb8cd4bd4904cb7e2949e865a5221d1f1152a22521b54b28a14a9b88f10e2524f87713616a598a30b9a5e8f849a921324690612e2441224096a4c48f8cd5d41e40e6a59bf2a64543789f2fa23c668cf4bca292715a28d070196a2af258ca78bc926859b522a5448f8a318a9c85289384d96a1e44b89990a3156126e12e9788f11216a4f9750b512f25ca30cb2cca4824d292bc2d46f18323421c67a0e10e266678a32965bc3c86f4e51d05193d1122d4990cb1466784cb4e09f2958319a59d1b))
(br 73
(k 1 0 0x0)
(br 90
(br 165
(k 7 24 0x13b23e10e4dc8f9412c641c9594d2f2a896d0b22661bc792a615f5048d15123eb48a89292cc4948faf61629788e92509b15e94a16129216a089526423e25c2d8de17c3b92b2da25217d5f15e2cc8d92f11a4489d89993d11a544cb1325244bc999aa0994a4b329a5eca2a4e26220cc5)
(br 155
(k 8 24 0x25c41925292a89ab14658c42d3328a46c4c41e4b10d24689da422165451106f2a258c4c8b128a1a4b693127629425c6189f166468858b230857d632f62f23389f1294cc4ed4912e0d24cd6b1464d82649494d23a42c3d9531bc3388710657c998b31465fcc683792e097634cf1294bccb15d22214a4c94926648494a3e14916b25c2792944426d3b09b1863383195e2525986199623e9988fa3a938a49810b21a45455d06326453c4d2a612e9087926649cc5)
(k 8 22 0x2560c69d94727ab795f24a1f4c08a8a4e2824f52f14a3548e931041a8218421caa889106249512be2aa4b8590a21aa9089915b0c546caf90b28a5456f0b1276354a39332da9398152412e2364846293327aa481e8611942b83916f12419d452aaa08893024c457cd514acc8525412222566791b29a314a288f92b264c084ba4a4ccaf80c55bc9915e1f4389111aa295414bc1a531112b483e9111aa0d549d3b2822a68f8c9a5e55c5056f12726652852a562de858b193318425eb191f29e15e9db2a2165458112f216b484d8b314620c8f89747455d314a45b410cb321611f28a1bc528c249c3b86326c18499030957504979496045058d0b32245056918a28c79)))
(k 7 24 0x888448692a63793d2565042c41957927a4acb2a161629493914f186908619365a42c49f1511365185e4792725a5250d609933c33d291f416c4294a0a326c9395325630c928b332c20c484730b61325198a14a16c949491841bc1c47d11a534528612b42be3983ea422445993b08f264af))))))
(br 101
(br 140
(br 142
(br 80
(k 7 19 0x6145c45d4105154c45c4309128c064b306118c66c6b12e0de3f8b58a622e08d1853332a2acb295d11713445c6f31a07262b0a1174cc8898d1140e40c2478a30de8b92609a0c61448b8c214a2c98d09c91a6283f8720fe2985296518a228ab11743d831331261b4528590de26c9e99e302092a8931049114ba93908f8fe2c2678b315e1c8b5aba266b2852a7a41d0504cd05114b5)
(k 8 26 0x390998c214a878e212e4187f06191a598578a612219c4b96a15e10a4b8b30ce2d4290971361cc4184111e19c498de14a23c4ccb30dec185a94616a0e25792f08d23c2346f0fe28c1c4930a314413441124282878af25e24441853136558368185330f61dc39949214318390e26345189110615e1c44896a306619110c3174544510b51bc0de99aca2c85288f90e1243b92f10f4cc4786f0c328c4a4af061d1f11f66d5115e5f44b86f4140922892b0a66544793315e6692a14126e574b29291063092f0932d45584106d1648885d1461bc2899e10e214408b309b2ac6698a2661cc5185289524c8f88309533c29417caf19e5a93d0b494a5752f08724428cc516b2a22ac6248715e4c4a091a08d2948f88312e28cc593d2d29c8b096b31656c9e8b542d17))
(br 130
(k 8 25 0x2f9370a54ccb69211890b5061236508b1ac228c2c6a09792bda109a54c4f48fa0e19ca189eab66344dc99aa22c2b28a893d2cab488f95d29661a8a15f4e59315f4a408b8be9c9472869988b9935846a4870a5a666182d92a266266dcaa22a29b89993d10e4ac2294214a83a6214a2bc56afa19e2bc9b97d28e4e4aa95d28622e9e9290e62c650c5797b29446c57a3e07b51d210b35acb284d8afa725ac9b86b2a62cc2bd1f1262ad330a195e24c558972646145084d8ab24c4c85128625c214b31063f85983f95e0cc9e9291362a21fc3383327a5a88518114410a5788d2941184289e20c3297d30d27042c9321c1447f2de14c418b792e2cc136429862ac2848f15e0c224c2686711e5e45587710625cb49292940b22ac2489711e50929264cd)
(br 136
(k 8 21 0x2de2bc1944cd3128a1646284d17c2bc9892a1224cc57929132c98244c311a0e84a4c354415a4d8f210ebe82bc4b96a2868b84392631e4dc43986164254490b511a228510c32661fd7d0cf0fe3c84188d2be5982a9320f220c26cb515a13462824a8a32a4e15e0a24cada0be1cc579292a25f4c99462a225ebe95600b06e998cf25e25caa84c95e4c4265411411344c49998a634544b50f2508284a888324e5749c9290f225c5105d12f2acad06126c06124c559422d64b87725217499099122b784a8c523c1841c8ab2bc18c4b8af30ccd)
(br 102
(k 6 16 0x12245494b2a62ca285912f186114858b795e5b413497151514a50c531a6e45983b5dc4a5310a549c2645687f15e2e850ca294a8b8948a625242c6f)
(k 8 29 0x117115296a08528c304914142c979152c62d64381d18a1048d0498c24b8979660529062c89526428a618ca12f4c4618de13145cad052a62264978f2282266a2ada2165ab5210e938ab0991452c6554ae96d36a2bc1091f2a620ca528628c2689105ad413126048d91723e4c4298910de14a99a8a49c3f8a09334bd6518a634a116b216c9847c3029893350c9b94b594378b515622e58d6b16b5b45ad5320e5d45753954452ca286116f22e30cc193332625eb08a513641c4ca82136b5a1e0c322e14a4896d2163156532abe8af90b14403d28d3105530c4388f12e2a605a5a95e2cab582b46f1142457d0ad17443c790b194626885048a4e32898956292574b49c1342594a09612a24c83590f2a25843f8851462084388a90f10f504970c320cbc90b23e18693887a2e0e299817c87a623c8ab0c30b0a628b95a21eb589929529)))))
(br 130
(br 148
(k 7 20 0x4b8ad13124e5590f2c220c47c2b52715e4cca98b3146262294930a09024a88793707b49d1d2d42d52b08f10450c2d44993654ca88578aa2148e8de15a23a5a9a92c250d0b09b0af2b4209273340e649c4a8a34ec2a8ca0a210e2d49330a13649cad0b55bc668a621e2d4598ad24e42c214af13121c2145193116a3343184d23a378498d61663f85287f0ad104a18552622bc9530c5e4b49412c22ac5189b0a525499)
(br 156
(k 8 29 0x186050a8ad0955302cc8cd2624742686911e13123a4eca1a6641c9b945236c184f024c612aa4753309a3d8a8b6a28cb4921049a3a5f5570b1a8a95849c959430d2334519692ae4caba099abe54455a2e554b095b2a651c5f4a2aae58c839372361335152b2d6266ae8990508870ee998972d660432a4e156286578fe0de618939372365456f1315a430c4c9469e89983f9852a62646193342caf9b52221868d9692422cc519435043c84c55f2d6574a089924213357c8ba764aca284acb396327651cad98527a22ebb9374cc4c96f133514cd81d98619aa9a4e26247826698a2e46c959451bc5449894612767c49d2126e55c27ad4a8a2d654ca096333c5188f42d79)
(k 8 25 0x5289991f0de308cd2be4445a8136988c25689711e1412d47f09895a25c3f84511e24cae9415945150b24219a598a35e41cc578a504f184428a099a2841e4b5141554939b52a2484ae8d211f10e4acb791b12e1ac9088b97949d451452425e40aa4d9261456d09b15142c165270825285453b1a44ad691892e646cd484da6e1dc9596106a104bc96924e669322aa0c28d84d86547c9b9272421c45693130c1c452a3a11a52c5293323e14aa29610ca6049588f89d9311e430cb516628c57af211a8884b95a3345084a0e2604b090b24e47450a7a28249c8f86f0f620452d3322e484ae96f10a33c478970e654c858951462cc4d)))
(br 135
(k 8 20 0xc507923447413b1e57923e4948e91a5a42da98a662f29093614b1255251d3125e4a6aa216a45c42a5e276125282a4a3a1644894525e11aaf85251d22a908fa30c1492968e92b1f49d9152f25348b95e28e30ca58970632bc4792f26411e26c3e8592ac2ad6d12e126419730e2136508afa9230c568b33345048e89788da628b94a2e64cc6185a8ae5a4b391f19e28212c5996954447861861936136578b50ca0ae5583b8c62cc194348c21e40dea891e16726c5992f23eafa9604b96a9d8409865fcb391f11f2147f0c5abe60cb98950c630c568b311e2bccd13b08522a1846692522e4d94d2d252c598b50af254991314ad29)
(br 90
(br 160
(k 8 21 0x2cd2910b09911a514af0ce3141849b146b78a2ad20888beaf8af25e0954c52952c2c6359221363f84d87f22223446d311324b88393114b4449991b5245b452c57a92544269910a54c4b484da7aae815ebea92044b686d072164b093129a2543884c91a14450c812165443d06f14b50c469772a25b42549908d4bc1ad6923e2363f89d9516044948da622421854530c252a88a895e2d65848391b6244a8a8ada06412e348498c285847d492345acc50a51651d)
(k 8 31 0x1244bcc30fe57c31412ebe847cc326ca987f2a211485a525144a5891a1326d6894ad21c40a89b8c508215e4d87f47425ca30da06319e484a198131a5554927a26e629423483893d2a2554328610da2543903910b07f4c52919e514790c353406525c2992b05a17c8f8670de154568870920e45189115657c3089392624e67a5210e3c8498fe23a858c52040f20dcb5a92604aa9692da25c9583924229607225c3087d444690c5534269892342864cd291362348591b15523e585511315a4a284da3a23e3084102b92e09a4990713647d4b1420865e49d91f26210450a425288e8b213632aa59791220ca9489492631454d2112925cb68a519e1fc99))
(br 170
(k 6 15 0x13645c2ac9793708a89592922e4d87113950d4133c2346b4ec52d27127484494515412ca8881f4ab11a26c299111fc2bcc3)
(br 97
(k 2 2 0x2cc16caf)
(br 155
(k 8 23 0x1849e85098a8e92f0b2334b285cc6698520e494a115a888a0a6612e28c510b29423c8b5af215e2e8439022929d8a495322a544a58ad5344c4928cd1222cd290504632bc2bc8f0971e4418911462cc2894d2524c84c8a0921474a195129a1e42657919a4a425d3129433c598af23a27292a4e0de1463e9431662526686115e49c236515411634e48e862ad2544a1079252928a091d4cd5d0a0a72614af84d8f2544938a0a9224e5281f4cf4ec26c26c6112e2cc3786314654c928914a419e9393219a49c5108d27697826c8f19cab)
(br 147
(k 2 2 0x88929)
(br 148
(k 5 12 0x1362a22962c6b09952d24ac5053123a4d92f4cc208ad)
(br 85
(k 7 19 0x444614c514a5e4b29170256514814ed790b199a45ca288f2644ecb490e222c884accd2844bc9111a03711a18c992bc45c26d3b29433c3f97f25e2bc5903908daf2444b687d169234528f22bc1a4a127a455310612364546288a99aa4833c6291733e134308d28ea8216d14a54ca591b2fea089d99a51c478bc95e4bc57d1722a4f44ed5103793622e5792f2d24f51d0af4c539)
(k 8 27 0x16d11d17319126d5104a4853908f236264a5125026c6111ad08a895e25c990fe0ec9082523a1354505b46913230b6a24251485aca09926cc50cc872c68248fa2ca3147905448d5143c96120e63462ad211a4884ec61286a489d93911e1e4c087b0a295ed087d0a2244b48ca12f13645c14d3b0fa4c89d8a2256314c48d2132b684ed2b2c246c9299525e1c42284d2d25143ca721368889ca3a0a6a48653340fe1324d81d0721c4629811229d90b2d207f5a452a3a13667a7a1071432348b98913d1b4268a51174ac691691e531)))))))))))
(br 98
(br 102
(k 8 25 0x9d8418991362cd0f15a11d2564bd41153264cd85122e164ab12f5a452411ea489f12225c8b8512c42c89792526617c4a943264475691dc2c4891695444bc5b53b2be45cc89692de50ca4a7247c09f1364cc990f21cc26d1f099144318cd8992ac264835044b88926250827ca486d2564c4a28913022cc55a820b31751f4640d247c46c732960843583991e05b47c532a61344190729e14365c9b05118ca10ba20458814423c830ce9b89ba0e266299561424e42886515a12a8ca2e28223cb70a11374648b8912922644792e0d2174588910922549c8832cd11)
(br 80
(k 8 28 0x10e92a3a4eca990b0fe4bc3783c94b45c18c2aca303c2d6a592f22e28c308792764dcb503b1cc5bc911372725ad5f1332828788b93234866c4ca6e262a0845cb790f1a4ab87b09e16c4a87f2964841483910a2de488878928e91a14f5bc4caca11f262a08b505196a9b95b09b07630899524d88504990ab474879650f2c284d84a1362922429ca82574d698113923c264b516e136a5879131224a7846b120c649497ad225d430cd86116a45c692421645100869ca6613639a6e292be95f22e14cb28991062243c98149c1392d68e9651324696128606f051474d68ab53c26c144870be23ca4a6626ea0893a2e8888ea5e2d519)
(br 77
(k 8 22 0x24a9b9072862d4bb9ad282624959472ca1243c8ada1e29e26445d73061222264b196a2829088515d10a99819c692ac43c9992116a4448f855adac28730988c2a183c86f10245c5a91125c2348f9892421e48789096244867a729d8b58890f24e49594323e4ec222a596a51d27165282b4845c938b316350c25507055ace9b826aa22151115b5f49591f132524a3a3223e4444f8730921492349d88524e0de2d45196b43d6f0690e412ab7885164959330790e625c4a85d66c4081d9492ac2d455b1261419e0ecab1469c82ac6713343c47d6f08a524a78cf16a8c858d1945c23418c6921e1e4c28ab22e44a3a12729e57c2c92b2425a843a3250c3c88522e2650b)
(k 8 22 0x6908791a28c4b8951221cc1c85151128e1569993d25658497a328e89982c96a07655a4e122214558438b29d8465271242ac46a9a19b1a52509145c524474852621643287121625c4193b12247c45cad12a3c82cc888ab30a0de2e8c4a2e8e88508d4841a4558cf22e50c4187349c8918506f47c2ad412920d2b78468c255c8b93b4e423a5a8630914c44796521e1dc474ab11921421c7329a55c9d85589f4e44485a8d22345690209f2d48b88b92e28cb111108346499))))
(br 89
(br 142
(br 140
(k 7 24 0x950391391ec5094f28218c5a89312216a8391a2e6266a891f4142347d31a222b292b05f1450ab4cc9892b5446682789f2922acb287f0fa5085aade08921c3ea3e43d8307d095184338ab12e2dcb784693e43c234b515e2726183216ab093d0931832722d69991a20c255070871f4224ab1740ab595111895849c8a10b5414a08f20a2978a7849d4925e5948f92b584998af1862d529)
(k 8 26 0x266a882665592b07242c8f95120a4688298609710e8896a16a30d8910514f284a8a420ba24a4cc8d43c8908d1445885a887a9649421e4f48f97152c1f49e9494dc9b16e29e3f821d4b42c2fa88a4e16ac48574989210fe17c5bad243cb284d162184428cd24e24d3318914410728e135251621842895d2e242c8f92727a5ac95a96a88214339569c85aa0a3489c8b505a48719a2541f99510a0c2288722dc5585789a52441d3d20a5084f4b52446189e98d2a23e8b15041fc284604af23e82844a1e142a084491e19a928ab9891f414b224635241682248d0d25046107d1125049c8912ac2249ba4e0fa5b83490f2d22885a47d594588521650ab2c41f56d141624908a5a4ea4844ad229285844a6609b2c539030aca508510894141844d9052d47903482e6928d2a5a1e16a9992f1574ac2d53703ea1e28899b1212e24c42a160e64a885951156589270a3941216bf9390d25949593741529))
(br 130
(br 97
(k 8 23 0x14109115a25428a322641a53d13d1949b86691218c0e68fa522362368cb1e1372d65b4a8a3e49c94b022a2ad8465432c65b49b90f143485731334c44f498a9a1272bcc089b4e41940923b91a26e9484a88e0ca2f89b8c610e4d84a96e1392547f0ce2a2122449292824f84a88d16e17c4f87f46d110931372444185d21e4f42d85112a234a288888d21ec494d23626e4a4a69652629084aa822dc4d0234710a28c89e8d20e2195290912364ccb693710e2bc2f90f0864e43592a0d24c84d0831431fc8921429e8888907724c2243b95e26497)
(k 8 20 0x4e48c9290ba0fe3c84988e43c1145b0e62fea78498651a427c88b0a21e2163290e2865b8ab06d11e272137225272bc2d8a30fe21449ca19221cc8d12722216c67034a3e5cc6244884990e5044fa224f424d691810c65348c95e23e122b09a30f2574b589ba2228c5589312a20d291310821a43d01263491288857a324b96a11f302298544cd3422d441895316604b695529a5dcb194531a889412d2288398a289ba861a4af0be19c4188f8a210e2bc9312724499))
(br 136
(br 88
(k 5 17 0x23cab24e57c2f94f0fe47ca1936224228952aa14c488c3)
(br 162
(k 8 20 0x10b12e50826e99aca23e5dd4f1a15ac2bc89464558b589396b29a9b97312e4d830a822ca6189baaa1129283496e0a1684cd08963460449c6319a6b4a988f29a25c53d6b1275544654113749490aa214f5244d0891275442d68cb6e504c69250f22924c94d2d224eae844a625a8aa857cb5899285270af4bca68aaad2504b998d0632aa618a695f12e604b69910f2504c699949413cab0c6ae257c6194129a0e53111911e66823c8d1344c5391392dd4b)
(br 102
(k 6 16 0x9b90b1a42694223c4d8a1a7200e551284514649881f4175194cc910a10c25244788312626cad14910a928574a8a320b49505b0fa4b826e94a321f4a086d2662b4c3)
(k 8 25 0xa5919072224488372e26048d29a35a9292911947c5e413627cbc8532da21c3e81d52c690fe2dca093913928215f26cb289123494a6611a53c4cc8f25e558a5a0e0fa8da620491269883f2521a44894d1062ac5d1251264c84d91f5542884385a91f4dc2d49f27203e8a2439294642d4a597b25c2d52f1332dc1364f94b2ac12e5a9310971f45589b1fc2d44994b2625749c831a325344b95e1390fa2ad3310625c5d06313616a469391a712e8c8998ba09e5583e8fe144610438832be52c4b8ab136244aeb4e4c8a589927216a3e8930be2dc3f92f42c3324c89baf255497a4a93827c4d82d4a4428950694dc228428398724884d8c64e41a54109f2322d84887d264b2848a9a0fe2e96d0850832542d4650fa4e4908168fe232a08a19364b84b89496a9884a54f2dc14b49ca7ad613e1b92f09714352d71061504aa84d0fe24c2254d234c3))))
(k 8 25 0x26e11e1262a28c91a21d410991f422a8c92225e68c2685b0ee214b1949604ab84ca3e12f4656514543c5044c95109a288859452d24e4428350ca1c4690631324181a48c83913221c3fa824d8790594af16a31a62050d494bc4991f30cb115526e9389b99a13108ca962be4da9e87943030d4325c4393924a4653725612223c269310fa2b42e88712a3344d95e23285898a660b71e4afaae0915245353749c52c9793929a4ac5794324e8f810e498890b6ca9252ae1843c877052d0f30c53d2f2ae2a2988a78b49574c4aeb2a157654710d0a4a85850d4949c544ab92547c692d52909593627cb19510fe54cbb89110a144b68a7a4e5340932624d9513021cc978192a64ac4184110a9487f112136348912c42c545232234ab097a9e114988930a65a41c851156264a1))))
(br 130
(br 97
(k 6 16 0x17913316508949cb58cd5141dc439228c8690cd5a4a68a2a7a4ec2bd3108d2d2528889810af60cb495b29e4843da72042a863889b08e28c4994f13721c4dd6b2c21224a89d94a42d29)
(br 139
(k 6 14 0x26c2945cd3912e214950f22243357f0a520c5955b0a19362bd2713915e9d849cb2850a622149b19a24c1848f1122bcbfa2228a4ed1f)
(k 8 27 0x10a24c4092912a32a4f84851f06f2248d2bc3c85793b2944cc2bc3b95b2364449989f2d4cf11f1cc4190704a83310e14c2bd37234ad88313e4785a92e14a5584b88f5ac24c184470931c44b8833342d415ea2a6633429a16037a325a5332d641c858970e620c4982f88d0e25a88f24415e37946021a723353309524c5a85aa964ec1ad630950a626614d3705364c9d851ac62d2838ae32228cb291f193444b088f20e19c5f0931cc2ae19c4f94d2ca5ac878134dca791f11e254284730de0f6128931291242143b8f214a1ccb59070ce3489c8810d2298c215e4c49086910a25c515391653340de9b86b12215c9c9872d6046939c714a28c499a312e24e3492125642c8fa524ec51452a9ea18184b519e1e4529910ce4182ae0cc6131e4ed331796144cc4512e13c3994f21e21c478998ae4845185309529eb58309432426796956c9b)))
(br 136
(k 8 24 0x53c13e3482d29a07726c7928a5a4228511025a8592722244dccf13128c1364dcb488d11f224518372d4af09b23c53c4dd2712625c26c7314654cbf91b22e24e53ca2969292224a989352c24a4846f41c3e83e99e4bc479562a235a4896911a53440845c8d22447c5130c1869b89b94328a33c9c8c326c47a161330fa30ca18930b24d90b3340b62448109b21c244a30cf27c5a8450892346684d88d10e5584bcc31461064f8489562883088325c33c468a31532ac4f92f2728389c95f0c320c515171494a4979371468f89488d23c25e23c8d12e1ac6795e8c88b93720e42c6688c93629e266478cd276ad88c9372cab58aa89b20c19a8caba24e9284496a1e4a1)
(k 8 28 0x11f1262ac8d8852ae4ed172a65249089da9a49430ca6a6e5f44dc5788924e43c8b925156334464c34bc49ca2963306574ce95f32654425d432d621c8d9072a64f49b94d1125f4a4a962960de8c8791572aca48ab9190d26684dcab49c45caf0a511950c20c931624b8ae80e2d1aaaa78af29227ca992f37250d3b0a79364ec9594315e2a24f92f49429e10a3b9062c4938af30c584b492f2864dca691747d291290a5a5255a7203946449c98a5e50892853cb185f2762545188326d290e224a4691f25e50c578a514f45c508c35c419e45c4192924214d650de55c44869162494a493924e5c46194d42c04d9863483915627ca684522e1363588925e28c4a8409062968f95307d4641c49112e14429634834a6e24c8ca4e29226d0b0a313620c8f94d23295a521572861434dc450a24bd2915549d3b131514b5))))))))
(br 88
(br 136
(br 90
(k 7 23 0x61a6e2c6949850f2264988aca5a09756c7b07b47c12e61a361869984baa62be544a30a341cd707b1124894309092735c58d1d1494c49995d04d4b4a086115d1e457893a526a844a962dc1c426cb089931220422c419860c326c6930a3d84d8da6b4518cf08325c1ed8120e07125c558a331226e4d907224c504d8694c4a1)
(br 106
(k 5 15 0x13606f35c2ac6ba0e284cd0ea45caa94112a1425384ba7212494889)
(br 91
(k 5 21 0x16605b3344a84ec9b146514a99331661075652713223c988693152d15e474aa84c986524a6929)
(br 60
(k 7 34 0x2664a4a589922ea18831460c49b08335c498630fe4748f83083f92526624c969790cf4e43389c95a23ccd25235c4c9662241fc5094e09ba6659ca79492b24a43394b27618c4e95f10649c8b92126c3491d12e2245188511629c3f95619a4bc8d8891162848b94b13119e9991f24e3985384b95a48826d2755435c55a9a0710fe25a4d8b31561563199a16639853a3a1566b9552828388d)
(br 85
(k 7 29 0x1462644a88324e0a4a489329a26cd70b227410a2544188f33c3b94920e9b93114229ca588b0fe11e28c3f89325c59899856a960651cc419331252cc9898a06e1b49b0290cf264538b3262a08599071fccd0968b24889b94b0cd26d2912f2340c535c488a74dc890b355433caf)
(br 87
(k 1 1 0xcf)
(br 68
(k 5 21 0x6530c0de264630421ec8f88f19e6289f13641c2992509929c99842916186aa898a5212e598ad)
(br 75
(k 8 18 0x1229b8929461fc1643144d1b418c9906b8916950707b2845686b91e0a1314c693709a5ec14e508b60da4894913735ccd0cf1391b5550c518669430c9911e5554b03d25a94830c2f88f264b304c92114241c9886919e33412a6e4a45ec5b28a1484b4d294913223cc503f91e186318250cf0c629d211261454e44d121524d7062a6e568a10910731fc3189329630ccd06309a368524d755424a678ad4a412130ca69314a4b307c25a3189322e30c166194c30633344189d19e4c89b8d28c69c89c8911862686b92d1a44b4218730be1fc4991a26e565550cd14e264aa94218a25a669312b439)
(k 7 23 0x5644e95d1251060a64789c90711e5695310729c23d3122e19e9984e48b18c22c42b126689308f15a518968852961d44e49d2cc26c99a922960d214e9c9172764c46848f08f264cd1461644c5075042b26696b2961a4334628c618a518751268e84589f09a23c564991392cc3a89322e49c731275541fcaf853cc3272598a122e16449d0712d4ec4791d0a318698949234a6929)))))))))
(br 144
(k 8 32 0x27250c9b0ad49459856a5e1568d8568a52761fc3284d0f22249c8ab15e2d48d11e1368e892a4e21e8383888396a20e5283da3a53c4788924e8582448f8532b42345f24e474a086525641c478879362bc5a96e12d1326194e0c3564b29411314ec38825d2f29a42c8d94326e33c1cd071661ae1c95709e124468a083f92d2642486f30c28a9791b43c3724b4468f24cc618b54c47716d45456d2710721e4bd1d10f2244dc1464b91d16e4553b1314b425c9924e2d8878a4a5a11d4dc8392d35c4490a4e426e25c999ae25e518b320e4549c94d0a310a41c47949504a8897a1e0f22d84b8a34744488d0fe12e5a89da4e22cab048a9a4b4b8838a828f98a0732564c4999271564e4a08af26cb291f23623c8384dcc52668e90f2aa4bc538a528450c4d93314624c0d7164b520c35cab0592648a87310a12924e5a9070988d2a486111629c42c9923a5041a5370a715aa9856a861cc4987925c478a12726a8dd)
(br 152
(br 110
(k 6 26 0x4944e897892959166274b69532564e4b291d05b50c79079284a085091a518518b224c578391331a44e47114a2d494927)
(br 107
(k 7 32 0x6a826ccd1268780b64953b102244579892a651c558a5936504d52f61ec43c9594126e8e84dab209b25ca325a1e4b515123c26c6695a2b24549b92d24a1e466ada24a41c8d09999a9c86796616a24a8798619e8d8618930f223c538b316a2bc3ba5e14658c9b94d21e29c5a933296146bc83b8f64e41dc4b8a32b42248f13b1468e8ae91519a1fc5a88f12e4e43d8b66289b8b51494bd27)
(k 8 26 0x14d27256855d3b21e52d252564d892a3a266b6866aa21363f88d0cd45c56c19e4da76594a59332365b4a18632a61fca4a5a4bc27c949aa26e4b48ba4e1394b48e92f25243c51907294286668a35042b4910cd1aa4a43353b0a622ca091d11a5b8a192728226c3f89104fa762b52d0ad24c5188d29c2b43d967272224ad9431461dc5388d0ad4b4c30912d40f24b93311a26e5084916a16a618998c343cc4855a7249c17d170b309121e23ccd16a49c6194914296821e53d2f34a4cca99470f245c96922594690519651e44949cae630c348ab16a6ecd29332c65c4a18495594dc4494916352c478b329a4d8478a334a5445a87b3222dcac8a108dade56450a921c44cd3907730d1d15904dc9b21e50ca7a4a534978910f61224954910722e50c2887b16e0fc5d0b62b2508f21c461a82628af)))
(k 8 26 0x43c9912e35c3397b13a1ba4f89b1fc1fd5f26e21e56856899292374a992f2ac2b43752f49c2b44b8569565988794a0fe4284d92d2861c44cc54525083166a19891434b4dd22e13925c669432b4bd84dd3949c878a1a9a24e97849cb3214cf0b319e50c518c6157286184a898114a22c3f87129223cdd23a2444d885034a924dc5394b10a9289395a4e4a68af42c2b48784c8a72acd512b16626ca68af2824745396e08e96e4bc13225a5b91d4bc9715a5986f04f49c4b50b1364ec42c3f91535c9984b9461325393930c14a0973548e9064cc519ae29a6186a8cf60412733c831a40f66a92205194a6b89b15e244498692244bc9516e50cb5))))
(br 136
(br 72
(br 98
(br 140
(br 142
(k 6 17 0x23cb320c4b87b20e20e5089996e08d52d3125e0b752c3a907216284c397929e18529c98a6e4cc448a32a21a5710cb0810ea3d94f20e12f6553128226e53d832a24ccb5)
(br 152
(k 7 18 0x53c29c5b8b5234349410a716e2d51b093a9eb88ad14b1466352f08d15a18c5195b13729c4dd4f0b34bc9397165c1ec4492f30c5c432c5b8a332e114c19865145155f053a365643799520e4bd4115a2886b89b1660c64688d8a232c50d073b270c29e43b5a2be978a30668a26186e1422b45b87b14622c4f92f23c2dc3d88d146102479631d416cad9452c65bc518cb2e6505171750cb49cc994122e166af8538c633533)
(k 8 27 0xad84d30a21ca289f171605592a247c27c27d451432be28a2651f2cc2cd4907f13413ea18538be4b826b2612e22ead8992d697a4e26e5448fa8209a18629c4c92e66852d592826145b96f0a617c438a328a1fca889b2be31813ca89675640dccd23e605690a18b5abe2652713628c45917042d714bcb399f0fe50ca2986968b1816ca591a64ca28b70be26c3f8750c64bcaf96613466a660ea2dc52ca894510e4dc939664cc8f89b93612e5a816c8d14c0dcad146a784b84b94e368318de10644851527028a86218a789723e57c1f97315a26c4c8952cc519410c68384b84d1065042d46312f5dc9992735c264264d704c9ae418a311645c4d85313e21c45c7b11247c9991e09f11a5389b35a20c518b70c623ca1)))
(br 71
(k 4 12 0x1424cca498110a4745988326e33453849)
(br 68
(k 5 22 0x5245695b2665a48bad618c1485f10a41c4589b14220caf9791ae1fc4f8a3)
(br 192
(k 5 15 0x5392e2b4458c313e7045988e96a1c42d53129a1d4d4999)
(k 8 24 0x31a6222c398a314eb788516649c66850cb326253c2b42debaa6264cad91f29ecba960952d5410a6a6ed88b581487127c518b714e35c9794f0fe1bc2861ba0e16a2f8b5a7625e4b84b8b507335c4086f13a41c6319a4c870c5996a29c348cd20c10825d2d16a1d4598b08b586596a5998514b5343f86f12e20c09e5998507e534378c616a2cca789717c26d0719a4c831a620841ec2342d5310525981b95a07f2d54f20e28c5ac6f0b520c2c8d2ac81ec5646907516e1fc510be5a85907b5346687310a41c4b8838b56b42d48312d28c25ca49070ea5389a14e32ea48750692d42dc6d15a0d2b589887f2366b43192d19a3d8972842cc2d4691321fc8f86f20e14e16aa58b31364848591f2660e69b86e5aca68a490616416a3192e0c60dc3786d29a20c9b8534b55bc204970b26184c4b520e2cca0818c59a96234b78831463494d12e8e82dc9733569)))))
(br 102
(br 89
(k 8 31 0x5b81c9530a5a6226cb89612c65acac8b0a4e2b4595292a6292388f21ec8da0a0772929991b33242c4b95925ea085587d4dc09a4a4794b41f4490390f25081250525e5049b9860ad30c4992d15613e508792b241c6906909b2ac6107f1274cc4cc318a71e41491f092bc82549494e1ac2dc9f0ae1331951d12942c4c43707907414c45073094254350820f23e83c9360752dc429371262ac4d86304a5aca79534141fd5109894e4183caf20ea174390f614e54429d2925c19420c9789310a1743d8a26183d92f11e0a25b95a0fa1e48f87b18620c328e20fe14e2e85592a194388c20954a4839770ce474a2883083544569590c2348c99430c21444b92f5040510e41fc9515a1f55128519)
(k 8 24 0xad13120e5ccbe96e18cab0499430d646c4599620e56839af223a9884990611e998988ad53d1912747c2dc32d071fc2dc2b43909a1d43f824c9725e1328388f1066585ba86196949334b45e49889693714e42c4189b0f21fc2686325c5f1330712526a89313254c6b8632320e22dc318ae2628b84b8d21fd050b71051443f93a12d25c29c3f883464c30b727c2ac8394219620c2b4b71262843f84c92e27c7b09710b29c5b85f0f61844e8a113e41541))
(br 66
(k 5 19 0x28857276614bb8892b4438b714e15a6b85b0fe27c3794d30c4b8a1)
(br 106
(k 7 21 0x2e61a4b520a28c5587911e2bc6b827af21771a49704b88304a5a8d7116594538ac96e45c9995a1ae368568cb3022d53111709720e0d2988a72662b26b8612d4828ea29216a1946930c49cb286baea9485a83485b95a5e4558b54c4ad88e92e54441c3a9ae15a6184dcd71334c5290f2b481368393111b2b65449793335c41d1f2d43f8a123a23c4f8a30e64484dc9712932c2dc94a4e1cc95)
(br 101
(br 71
(k 1 0 0x0)
(br 90
(k 8 26 0x9b0c2988c318c15e1b9664ec52d070c3276b581341d58d2f2504b1a3254490b020ea0d298ad22a2184510451191355512f10e2ac859172364b499907276d6835c615f41311d457a961443f90b4744644646120461415a97917095184c29534c485a520c62a22484d0fe1f48d08f852a688394b0514af2b46b9071843893b0fe4c89b92f11930c4c8a68559669489792625a1294bd4b4c41351b07f474971430e22623785f0fe42c4d8f22b64c4bc96f15e1a416657b52292dd8adb2e1972bd3712f614524525532d62ac5993741c52c5253753425eaa92e2a23f8ac92f4b464c56850c9ba3e2ad4d0caa5e1fd3121626c96a521260d1a865bd8d1d49b9752665146195329255454c1d4b34a44a5ad0fe0ca4c89486a26e8383faf228a5e48d0752528f822d8518750c948ab22e524b593320e52c408695442ad1d46527)
(k 6 17 0x4c52d5e4a196b09714e97846a6626250d171172625548312f2ac26cbb9294ec4ec29d314dc0c28c9861662341b95e15e4c4309421450934cca192f25245c37a322dc5394d2768f89d)))
(k 8 34 0x1c44687d2cc1ec9310222cb782b82bc3ba4e9b90b1261c42346710e11a49c3b2b42b4650232544c2a0a3b9b52b4d191f2d25b46f0b31cc268232598890de4c496843a9e19c9781c8c21122a90b2b4194991ae18c2690611f1dc3288b0a619c449360c23f84649882b912234ad21621c08d29e4dd1907e1a44490b0ce568652cc0e46f0e618c3f84d1441c46d0651662649711f1510572d47b0de1745790b0c226c3f8710e64a81fcb327411a0ca4c87f2164643e8953525f4b327c02ba0a0fca689949c9696f16a26c218af25e234ad2dc5184a48ca622244c92d29cc30f223c558a1))))))
(br 80
(br 102
(br 89
(k 8 22 0xaf1141c41a45943491b25a134494141346313e42cc691904194b1331b46908725c9b84d0e657d511f44b44985a0f64dc1ed4129e3083d91929c5052514f2e641c6584e8fe2b41f5195a429c34a722320b4ab11d04914f4b49891d11d544568ab06d0630da308320721283d88326e53c968711a415c318e607f544da98d06132c56b5a10a2b4228730da1a5390428c836ad225c2692513923e4e850c93aa253c538852624e4464390ab8d2da91b25e12433c9d56451)
(k 8 22 0x4c426c9893e02527d0703d9324784290721c27c570a286e15c9895e569410479312bccb1062623185793a2323f8930931361fc6287925c10a18c4794b0da4dc45a0e25c578d526618a9889d0f224ca708387b26c8f85791e0f64f8970fe18c5388312682841cad12f0f2658430ee23c5382890624cb193315e5584dc4d84d8861e41e44793a4b44cca490a0863589712656836a0e5041e48315e18ccf014e838a25589f0be33c428d50e21ec4b8792921244d))
(br 83
(k 6 28 0x4c4154c523658c458631061c5190864389d08b2042c8512aa23c5842d5073542046d0930a2598a308e98a18a8390a0f63c85acaa9190921e4578b321d3911d15e2cc7d12e2aa44899)
(br 106
(k 6 24 0xb48d22864dc9996d332624519052621cc4783495e2925692d08b16a1255928211e5ac8baca2a2268578c26581d4b51e42b4a8a7219655889)
(br 71
(k 5 17 0x314469072364bca99410e632c26641c9b2dcaea6213628d1d0a24143a899)
(br 98
(k 7 25 0x32c9394f0be33c20ecb96e25c3b8a310622431856893a0e8f91704fa6241c679372761d41ac430da1cc4b8892d61fc4588109728c4cd3910a19e4c81b95a0374dcb18b549c33c429072ac9b0d69970fe4e43988524242c9989715a49cb58ab26d2d)
(k 8 30 0x93aaa0b32bcb527216697851a2e136838932361365553b0ad20c9985aad603926c790af18c2683c8ea2e64dd1d1515046648391f26e10e10e12d2ccaf937216e299b3124bcb51532dc4bc5a92e938598e60370611275444e89b18cb50b330a575250e628ca991726632e9d8972bc32a9382cc2989712620c3c95f10e9396f5649684da6e6b48592f09d09b564d489386e24c2bc611075acad6bc0b313733cb5266164af2d61e48391960c2dc438cf1431264cd272ca514398aa119514288790af1a483a8223226e4cc8713b52c41c9b24225d1d2da041cb54149d0ea5940da5aaa2474d883487f19e2bc468c21371a425cb52821443a9ad09a18d9925a0d21488e9831662bc490af2647d04e88fa0ea5847469504db8a8b4a64c96831ade58c4b95511d26cb68790e6595690791270cf1e49b35a0f25988d23a98820aca9312ba22c9d2a29c9960692bc8904689f26cab))))))
(br 102
(k 8 27 0x1835ac7314e628972ae1e43890b2861fc49849ccf12625c8595a06e4185f0920ab33c6d18312d1cc5395726626cb71831531263c83782da5e27c8d84f0fe33cab0ab21699a3213311e24c3695647c4d88314ea083683484796e11e5589f41cab94113635c2dc531264cd05053a0a274498c505b25c2487f1ec4645397b296664c190b09999e3d8492ae1fc5b89520a9480b683a5e21cbb9410691695044191f06e1ecc52ae1248289b1ae24c9990b0da31805a5396f13e4b98612e2862b52920a5dcaf)
(br 71
(k 2 2 0x1ccc5)
(br 98
(k 8 24 0xb303ba9621c3f94d2d4c320e4ec67818621d272cc9787f13a22c518618e61548385aa9e1369d82d56b35c4653919e1b88c85196a3781dcb50774843f88715a10e519a525c2d4a588b0e213c0fc810b632c3f8a711a1cc514b30d71a42cc5a8920f64d85393a1bc5b90718c10a6193b12d0c318c971162745b86f24eb683984b8c612e518531a549435c4b8d612a2249b8ee54c658a70a341c4cd272962ccab0034810e21bcb50fe22cb68850d22dc29c4b9ae2ac83)
(br 182
(k 1 0 0x0)
(br 49
(k 5 16 0x1660d2449591461d44985f0fe1bc4e8ab07b12a5786586526c49c711412dc22497)
(br 86
(k 8 21 0x10713b25229a56c8386d10e938308f2ac93314b2a224cae96524e2049c87312ea283690722c1ac7d04695e53842c4990e4e81bc4ec9735c538839362756b32c4482cd3709390e8c9390e61f429e578399ae4b8ab136678524a69992d2514ae830a5a1064096a2f29c845a961ccb2849ccb2743e84ec185272729487914e4b8598972ac49c3c89b1ae4eca789f4142bc896542742741ec3892f1848286e5949c8d493754447c810e613a1ac8c9161f40e21a48296a1cc3087d0b54649d8a74a41cc890b307d274831294b4c3)
(k 7 20 0x12f184c315620421c930fe10e24c3b99e6343a84393a2f22ccac8692ba52c1b40dc9799607b35ccf03d6d4408a2aa21fc6131a1d421c9d5ac5b8184a599612aae8d72bc16626c3b89f29a515270168ca2ba308a31366b87f16e1b48388d13a6d47909d0b32bc7107125c1865991226625c33d271125841a44f92731e57cb7a9647c49ca5a9a16654c5794306952c4a867a4e5354f0651964d8a696e4ed29)))))))))
(br 166
(k 1 0 0x0)
(br 140
(br 98
(k 8 38 0x54c4889c9468389b1064cc45ccf2d214e45897045a0e20c3d90222e348458e68e84896a5d42444915a2c650c32c41804f234770e64dc9114622c4187f30c408ab0aa1663c82cc568a314e9789f1ec07730c569652443992e33c1e5070a729220c2d11516c0658ee22c3f87b28220cc329e196838a319e10455a5e34817cb351c46c87256ac84b5595141545ac0f24ba5e0dca38630cf1dd590d210b32d072726b95105192d565170a723c42c9c90722a32c9b1424c829c9909eaa61ccc192b28a4dca197312f2b432d7928e10aae8b9a9e25a4589bb220d2a095114345d593020b9b1e5a52f52420cc30ba065a824c86725a46c5b8ad10a41c368752ac5999a032d174e421cb50a28e9591391a43992f25a594a191b24e244ba8ad4c46043490b22e4482a64ac9996926e4bc3489116a8e899284398cd2be08a8b94315a35c6186d22a2cd1f)
(br 91
(k 8 33 0x524972643c88b23e1c4b290511a204334539864c42b8852b4a086796a07333c6195e47412720a529412365094522a132ac92921614a6188712f20a30cad0a1ab26696d09754c54c9498310e5cc4090b19e26c3d9170c6414988a60b510a22c25927294438570de22a6187f1053344692908f2448305a9068e820a45c419321e4af94b23e1bc93a8a30c3d8711363341ad1530633c33d2904a10c1c47f07f2442693123a15c73098867a2e22e9388284a1449687f28434829499594b688712254c4e50b25e14a1cc4786f10e8e8a099a14c619294cccb1460a12148e94f13614a6187f12e334b3)
(br 64
(k 8 33 0x584569410c494aac8750e621c2989313e1f44d91b0b542c479750e2214518658568b50cb21c3e86513e60c3d91b49c4d96310a28d0529e19e1c4a594311e2843187f0b521c398950fa58c3b84782ba9594b24ea287b25e2443094a1966b95e16a4985693616a1d43f87b1268d824ccb1368389f0b514a6185090a16a518a190710aa785048287920e30ccb29c990c314222c3d8570fe29c8d88d09a1f4c486710a20c318a312a23c4d9070ac9271ae1fc308930ca18c9920e5543e89514e5a92e14b5844187328214ab58850fe28c4d8511265d483a3a11b30d150b522e24c4f89b0fa53c45ca394b2de53c3fa865045855d0cb23c22c7305294b11e484a795e1f4a0a5e23a518972369881a1514c49952e21bc3f92132c5194247cb490725e4749693122a9c84c8b52240664bc4b89310619c479070a61bc2d4d708a1fccb22a2444387d1121969494f0d227c4686595a26c9891d09129cab)
(br 80
(br 83
(k 8 28 0x15907b264b28850a2234cb1561430b32c2ac96912e46c335072424ac9888326e0855b44187f242a0a5e47c41d4f0495144bcb512715e8b866859a5e1d4a892123610c438770f215e8b8931061fc4b93223e216a08e22c22d43f8970b32143c8490c619657899a2e20d1d1125284f4458791121fc838752825bcb48832864b48b8972948d9214e43e88393128a4cc9c84f44b8f61d42986312a22c14a5790e4841447f0de0870ecb5126658650b2264478659561f4488892ca828a3)
(br 70
(k 6 30 0x15b19e03991622e3d99613c1cc4593717c1ec6308a47c3588313621cb591b12627ca51220512944d8770d624cb308b1f44bd4f07323c8385794329e22c4791b50433c991121fc51875)
(br 101
(br 178
(k 6 22 0x21c21c1ed2f21e60cb696328a47ca512a42c3a8459225048e8ab11e28c32a21c3a8712c25281ed9d12f1a4908ab10e308632c62cc4ac9914642c22e5295d51445d5912f504ba9052bc1a44c8a62623787f)
(k 8 27 0x19e1412649986f2164c44395e23a41ca092f0da1363a8318cf09a554af12225c9896a23a25ca30b095947466966216288ab0a08a0a2e1d4b180e68ba3a998a09662824c95e114498830610c792f5649904c90e1e44888b58423a598e25a89b08e95e21c8b95619e5681845056136a2449e8aca865788325e2b44d89342c1cc45983236264488399173346788b90624c8f08b95e15a25e2bc4785709a1b4438f626c418790ea4c450c8512122d5923a4b94a0c607b33a9c9752c22543287f19e578a18af26c4c46f08b13d21cad0b54743c8264af12a3a856a0e1411cc5a91d0fe1e4970970b533c3f90611d0f21343a87321c3f9260a52bc850b528c124584af2721e45187310a10e4c8972cc5749991e14a1d4ab16f0ae11e0ec558872a614cba8970e615cd098d272578930fe132838b333505))
(k 7 22 0x7d2cc4d8568f64f4c092d23e23c4cc939310ad53cae93d50c5fd170994bc15a54d052ac47c5445992d27aa792f04cab2aea0e6685292f2d451819e9783b2b4398524cd4cc185392da15aad84d12a1323885690a2d4319171465789e89112e5244d8af1462d44ca8220e29e45ca0a86b282bca51d40712d4978af54cb291f2c652cad92b2d64cd1d))))
(br 102
(k 6 21 0x58cac86d2b641c8289322e5c4bb882842d5f21e65882a0e15132d4710b5c450d1711e122a48839562c28d93908912233c4f8974bcad15347c2945686130c2ac410ab2bc30c7104196f12650cac99630c30c9719e27d41)
(br 131
(k 5 17 0x26c17125c9785652f5acad11f21e5c49796a1d4678a30fe65832d2f1661f4489452ac2cca70c653c4288f)
(br 90
(k 7 29 0x18529e33cae8488ad28a26c9bab242c08830a826d44bc65b1a16821062342504c68832d226c5914128a0cb2cc911148d89511a11a2081bc33ca0a526589523e26c578412d256d791414f456413c91136104751122822d605a8592932c558892c2a88544cb03a86e1e4cf48425e25a9494531226c8f9410c650c9e894986224591460b28d9711665281d52913656c58d692422242a8e215624505)
(k 8 30 0xa284b82f8aca5e5452725243c3785295e2b6414999a132624d212d20e6294d72b43a814e168591961270d199616aca4b84bab21241dc39a3e1f4a510e2544d85391a19420c43916059294af0a5414c311e11a4f84a8978ad15e1e44786525c469152ac2ac2ee6595b22a4144a8af2b2514c30fa53c4d91f0f2a08469121ae2522d630d2f23e56856a9e51446d050ea2245389f11e1224844695e122a089b2cc3f82452f21e4ac8f8a708e1442d9050fe26ca78414cb29e5c51b2862cc4cc598822243c90a0fe518528858af8ad4145596b2a223c3791f0fe28c9e996454b892f25a9c8294cb2725043a87728a50ca786b8fa27c4687910628c448950a32cc4789b0fe22ccf))))))))
(k 8 28 0x13267849cac94a5786f11e1fc4b90b28a24e5992513a658a3040a761d43c92513a4bc5185449935406a94a18c82aa22043b86525e4c92523658451ab25a82a2ad9aa1664c8679851aa51493a7a2743a96e14132c6a8a296a8385792753c49c9d8d52e220a32c838b316e234691024bc22ca4aca2645ac4594a1332953d2b432c998569331164949d8cb33d311315a40879492d46932c248ab141214a79330f28e85289dade132839271071228285796622c5189d16a2ca3c96912e538838cf15a1e4999431324945048e87b15a42c9b04ba82af9690922b296887a624bcc51051661f45392510b2648909998a08b3145b933474348992864c49395f2165f49795520a266568315332be42c5b94310624cbe8a312e4bcaa90529c53caf0892cc2da538ea24e9e89e9aa9c8dd)))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 110 ≤ p := hlo
  have h2 : p ≤ 110 := hhi
  have hp : p = 109 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 99) (hq (100, 0) (by decide)))) (redAt (p := 114) (hq (115, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 99) (hq (100, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (redAt hr) (redAt (p := 93) (hq (94, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 134) (hq (135, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4.result
