import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H3`: the innermost unequal reflection pair
is p in [96, 99]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1_H3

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
    ClosedState 96 238 (Nat.shiftLeft 1 95, Nat.shiftLeft 1 142) ∧
    ClosedState 97 238 (Nat.shiftLeft 1 96, Nat.shiftLeft 1 141) ∧
    ClosedState 98 238 (Nat.shiftLeft 1 97, Nat.shiftLeft 1 140) ∧
    ClosedState 99 238 (Nat.shiftLeft 1 98, Nat.shiftLeft 1 139) :=
  ⟨(br 117
(br 115
(k 8 26 0x27227254c9892129a4ec4d87f1326788511e4942641fd2f1465c8a915a2dc534a384c8a7a524e8cf15a16250c569394cc5199619e32cb50a98b916a2f49291f49cdf186058aa6524568a525a9389497a2c2ac83795263813e9994324e4e4cb14712a2aa4f865ae258c9ca6a47cc10ac9825243f92d2424bc948bb15a132589ae27a2cca097125a2b4494c70a915a264db32447c23e518ac94326a51c5051f050d792649a902968b505453527a5197a1d4998b584ca3e23c969594c53914d17117314a41a6a13d1d49c86d0fa534ab1324c4c10830bd15119754ca316a1666d896ab21f49e9354e42654d0d21d447a52324d1)
(br 107
(k 8 18 0x49c24e162a195a57451858a7237d2126e07b38c6d8ab4944946d96a04a92d16e595250ee524b916267809b2c52b484929311c62dc5aa5e0fe33c94867a4a50c9b9d214212a2bcb11322944f49d8a396e27a748a127c0d24e84590a4942745314625a528b533c1fc4e83d90a6d9821b624e9295f28618c38cb71be1b64c99216e2529089a96533c7199a12b1324f8275254ec4d95f0cf28c26428213e5c8810e21665053f0b926e4fd572744d8c90ae9224c8a10712d4264cd4944fc9b8cd28249c9ca525b82522e4648cd4944d8b51322245096e2c4a992b50cd9)
(br 99
(k 8 23 0x1be050d1f17a56437a765c805d972568f62845789129447c8708b27d2f11f14a2f4378af2d42b4c938c6980a91423f8a710e95895a9211629d3d13e28e9997a2d40e634c4193307f21c2846313b38c4f8a72f51f24a6584ac5685e91f1554bc9689395a4393d0950632b45a9272669d99623e4f8d326e5886f9561624ac4f8ab10a4cce905c54112a4cc9a8544df4ac3251f12b2f52f36c7082b44bc752ac23e4c93e15a13e42a4a1a62f4cb1b66e8ed)
(br 146
(br 118
(k 1 0 0x0)
(br 110
(k 7 20 0x9b89589394e4ec0a32e49383491644a3e09947d3313354c9f02a85254713e0875a420c7758c27cb924e16a4894a29c56a3e13e4c953256548b30a526a02e2cc9320b9264172418eea884cd5549c658731469a94125a34d1f065a6a1d49996b07523cbc8e94f44d499a524f86194754c27c9e8c31529589a823ca525230456834a6a8f8939562525b85449389727c9909f4ac619532cc9d)
(br 103
(k 7 22 0x47ca393b282a189fada4e41528faa2256242a197223e2865ca6a2142e44c9d21772d48f8e92ae9985940ee99a7e5c89f1430d28f94a0a551c4cc19d3f1472953b17614a1ed2b38451c4f98226a302b29b22760a54cc8f935282748c11b2a781d49504caaa28ea696a28e508534b52ce5944a95254c25451ca696a54d2b13e2566c82e4cb2ca364aa86c93e54d35272304428a549c54c152b293a50537099179312524e11b247ccd12b0c1294db)
(k 8 30 0x2a89a8fe10a4d9212a651c9b93a4b455d2f2e4a69292561290a52742154d26e609352824ac9788fa42264a906d3a4409b61824a837c9b9822549392f2dc618d31271be7184ed1f3846586f83189f2a67199236427c5282922853332cb71c613f32c908939c68f8c11be34c49ca9859d8334e2642e94d4bc9f843a3e1312dcc92766c85387199251c9d8c12ac6d870986568548c31553645d874a5227c5284d52b38c8f8c11be3846d96a13212132cb72562cc6c91f0b32ac594a513f04f9965ba5209f2dcc90a74d4938c302ac5b92a30c5da6a5049592f384cd))))
(br 118
(k 1 0 0x0)
(br 110
(br 143
(k 8 19 0xb184e4a51511554c4ab9332725144ad2d2da2cc9f1562826d8ac97a388528bd1a2a18968b592d2f45296512d2cc948d11b69382c650c51a5e12a60a5210627cb59272ae52811e74a8a2ca94a8228a292b297a25e9e95214a2f427cd134c1963a4a7071274554d9112304274db0af16a15c44862d311b64e8389b229c990555311823a8bd266204688632ac13a4894a1432644486d828d39266528e211c458c105193e09f1c49d2e42745508b2f4938d914e968608a19331329696225e1027495205194a36c4f91230432c6093a32a938a19522c4538d14a535)
(k 8 21 0x1a22720af36c549272a2a694a224a084e55b0d65449592d4d44ad471354f449d330c314a2649689e9664ac6d8609a24e8bd1370a54ac54cbd2662a46882b4c32666d94e1350539169694508b5549e8a54ac05b5452d2cc4e44d93536c4f84593d2f44f5472662a4b1029c9f1869594313225cab88727649c978ab17a4cc9b9313641472764b4698b72744ac6199a4cc938b527c6083049d25426e5b9271365389596209d4d427430c85182a492d15e598a90589826d89397a1554dc938c134529))
(br 102
(k 8 22 0x26c9393b16e1f4538811653844a4708e35344a470b1a5f419419471a9ab682f270aaaba84c8a0a9aae864833c93a82575552ca29c4c8b7186384688ea19e2427091f25e4a46490a2424a4a50e31b229a3847191f2629f87191f58c188672d44a826264a520fe29c7094747c5d8d10e914347c484e11a24ac64a7e0e14eca394133c71a8a1393442ad2926e0d12f4344a0a62136948b50d127ce912f49c4a4b725630c7185e99e28264a7a1820b2a6219350ca30ea6897a30c6c860a522dc958e119e38d35)
(br 94
(br 103
(k 8 23 0x1394fc3b93b12e2dca3813674a7e14725a544af9d2bf84d96e27cb98cb27225aa7a661960a326622c504832a63f8a716a18d470a928eb382954707f5054313326c3a54f1a6958958969969a853d4d266594b593b16e54c9a84ad3351ca08d355c2ca908a1a82564a693b26a0a509920c7f26a95832a9592d28e749462dd371374c42d651c5ba725542d451d43062c732c4750991164182a93e28c2d45c5454cccb0419964cc654b514a214a7a560b12ea659650f654c5195716e9aa4e26a28c0b122c508a316a3183d92715428c9f09f24e9d8a194126c544a49451611e4c689d27e9984f95216a266bc9414accb0cb21418c25c9f13a26c418318429360fa5484e8ea07929d3514a2989a8b90f461ca30a50a515490845052a724d49090a24251ae228e2745049b1a41e453c998c61351e45894114a548d127ea29d234d1f12b23e3a4db)
(br 111
(k 6 27 0x51c3f9731662b44388347c3a93327e54c4e828c438633443da4e2625585594e0a31064ccd14844d49c92d50c54d2b26e3a450cc91c225671838ca12c45b929)
(br 150
(k 7 29 0x2bcb308360ca593311f059a3e356a1a725345393104f9632625dc93a3e2869b82952701f4594b947c9e89564cbf859a8654d471314dd3915d0d6948a18991064a49d14329ca69466882ee26a4a52f106518a729a4fcd14842e22649d9354e4a18b134c50cc915a2dc4cccb07b09da4e4393312727c9a9371a63248fa5609947c5387d26e4bc999d2384718d9)
(k 8 20 0x2d6504e316e2144e52125250c9d8e909c8c908a535211314bc47ce934447cd311f3647089c8bb94715225e0a118c4d93321c7f12e59d1f0a197326654cb14fc34c9f17516a4e8b711f07f274e912b11f51ce304fa3e3a4a732c2aa959491d22745393d2864a49f9370439961965c84593e2663e825e6597227d2110a07b2e453c2d657a722e6418a936c3e89f2641164f9462ac31e1dc7f0cb29cb19373a41b64a93d4a51f0e925e4ad310c9a420aa29aa3855531624265a904889947d6913120c9e94905455b28e98a4e4cc9ba5e13b484e902ee3f96348453a3e49ca88754e4949a226e47cd91c234d35))))
(br 90
(k 7 28 0x256172050a3e272a3a86318c789f8bb07a959452a4cf06793d0a1a3e958a30cf4cd354eca98b704e5430c60c6418caa560954e495a6628ccf12b0990632c43a88133c5690e1732666789fa862b54549c25421d2b1322e52f32c9b8c1099a4e4f4c316627c5293105b8caa7220c9587733c2a51f15a2566093725e718a493d2663049893724e9489a8b737c74840860a4e4c497843a526884fc5899e30c8f8ad27a4dc27d2f364708db)
(br 150
(k 7 24 0x242049c49c952b4ba99658a564dc988b71662666181f4df1c2484619c64d4948a523e34c47cdb05389d32c4b89f13930414e1f4cb1325144d4c14ac3053310a29429ce103a89951c6184e8fa384ab860a9e28630d272e49b858a3e23e6d99e08133cac94d252484618cb28a4d4699d2051a722eccf29a4a46d9a236415537d2f252344c9)
(br 82
(k 7 20 0x959651b63048f92709b94649c609a26786892b18636d4511f1373449592709599e608db2a423e2669d99e5549594d13b514594d324e30c909412c4648909c20a71a25c88f9822dc3052718626e698b10e936c708692429a8af0a14a4978ad)
(br 86
(k 2 2 0x484db)
(br 78
(br 74
(k 6 22 0x12b32c9994933cb116e4ec9b8544cb49c2c5210cf3046c82c48f88110e162958a72a66586798234c6c9214d46886f9561964f93125e4a4648db)
(br 154
(k 5 20 0x47c16d49ca1851d274cc9582992b50453996214518d109f3049899e4842652f186364948db)
(br 158
(k 6 12 0xc91b634427e485551d249c688d91022a24ac42842a664dc909272c4cf09992733c748b91b24bc648db1943a529)
(k 8 25 0x33ca48c32623649092f25236c748d119250424e678c31924dc9d92f0a93a490931252345650db1a2be8a88db26647c978d12823a4ae82ea924846497d252e28748c9694175344992922ac618b70e92c46d92f1924a4850d11653a46d83a4992b2204852fa304ae8d9065aa20e933d4129236c909623241a236c3a8992564bcb08c92b24c485695b50748d91d4978c11a258433d312da1329087488550436cb138a5f4a48c92ba694550d10cb33c948db1d213e6c8c1192a684accf23e54468865a924dc5593116e324979211d236c6752910aca87489391f11f3a4909315942c485172364978504cf29a688db1924a465029ccf0a749c2c48713e2dccb1a6364908d114329250427cc124234c9d8d947c9793109599e344c319236c94aaa10219e15e47cd1264345551b22c4979291b632585))))
(k 8 28 0x632ac989292562c41f4c30ca2dc2c4db1d238410a688aa9b62dcc904f92b050d1f24e0fea399654c9d89996e0fe608659522425d89710a5889092b364cf2620872c490867a5654c4f8b71c649c6ca7a14717616e49c1fd2122c3e99e16e4c8e313e2acb904cc5cd4725627cb12a62dc908c11c6658ab1a6365351351c649c8f9c223e6d92f059d351468f927142524d1252324950679651b64bc688c92524a83e8c951428e4bcb28692763449492a325550db1d44bc688c92524ec7088121433c70a6a3646d))))))))))))))
(br 115
(br 114
(k 8 28 0x2b52527a2469c93b304ad93f11a2f45294d1524d49684d49d8a517624cc116e28c92a6215a5c91f1665042acdd25210a2864a4ad1234e42b4b726e4ccc30234a912948cc337c304948e131c252938ab15312924cb509d03da4e56a661565a4a514316a28653d3714d0a68a225261a620a29f8988d283d8a62a29fa525f4b089d17c2a22d23a86162ca512968d332a414a9384a8fe126568999522ba408398a71be55982658cf1390679431bc1d48b13527654ca70a7304a31c2133294608cf32c48cc30e12ccc9)
(br 111
(k 7 23 0x13215548cb11420c548c1165885695252ca1a522d4bb14626c55848cbb4c42cce109197629cb92723a413a4a4c50c513a8f89305698a5085e862ab65ac4d8ab1231668f9623a447cb930c6384dc4c9712b211e239651aa6285fc618b295aad856a6e9486552928a554a48771869794f27a4e49893528e0c2a592d2a60b8aa6a392918a4bc54933484929b6116274588950b12e42c53518e36ccb)
(br 96
(br 104
(k 8 21 0x13326e2649e8831271329c80e57918a9682d90218ab184292224e929612fa02fa5a4c89ea4a0f4258458b22bd5911f24e27231d47059564292ac9255fc4e4750b524429218aa6a5a2848f943312b18a3afa528e9055a5a29a9c94924aa885645646297d20c4ec9f294488751390cb1464f967116a683aae21390a727d3d13d534142a68ea3149915d1394b4b887d2046ea620512049d82764e9021a49f29a081274ab04ea7627a5589d8a395658d7d0ab2929682456925a51d4d1422725794a0b662847d392463a499822ca95f422c2ac9d1945087909d09990a1fc508d203d2ac508cb2a45c8e90f2b485595e2440729c8bcb22156b49491a52d24e49d94d2e427c9c8b227a748a1174244dd1d5350a8893246a393108358cd507f15922cd7)
(br 99
(k 6 12 0x1d238c1969983e96254898a4e262458719272629286596a08e1c62ac929391fc74871152a88564a695a0ba7498a2a2648e1)
(br 113
(k 7 22 0x9c8ae8928ea919652be544978da56458c7d09ca5e14511e9791f2ae52cacae250cb18bb0b10b11d4b38bb1020e652a8e9688fa42024547296588614b4a893f2ca57cac896a4a2ec4aafa0fa2a4cb0579c216a4946352d0da4ec439222ec4189c8eaa685781c48b04b24e48ca39269696111e254a182bd3f0f62952508b58c658968712c49d88729256854a6a04aa4abd8938a91352b48b3246289d)
(k 8 22 0xbb04587f2ece109927425eae9062b432c5294d4e45393b1d217632c56a620ad32cc91ba13951ca68cb13a2dc28a589330bb384a90e935c27ca70e13553f04f84994e2c4c92622ac748dd1ae1491724a84f94e49ccb1331ba1844cc519165e4b58a70a73246b9529a84946aa6a22c988e91c28f86a82ecd557429c4c843a6635429cbb2744d56d0bb1b42ed2d1430cb4d4549472c61525b4988af2c6a9843a464ed3d13328e13ea989328648c7103f9768f8a189d1765942d5512722c4d713d2dc48c58822c52a6616359c2ce24475126214af2ae9189f2ec978b187347ce11ba90804993ea494b56c9793f2f2594a19210bb4f4e10f21766a8831564d45489e9d24c4c5))))
(br 99
(br 116
(k 7 14 0x928fa1625a9330ea4a440a5e2b47f0b11331f45a89f1021bca90930fa2c45586f0e220c5b424c7b19615255a660a59629788112f102afa4a14f2c499a76468a89712fa5244cd4d27e2b2988bea5a03891aad8a58578f6409310812c455a52628e1)
(k 8 23 0x9694d129504a79331522344a4bd26248471864a3e3b46e8bb1c208b24e282648ed18a2d4e315b4a49889ca422145894713636c325330c91c6598ab4bc12928c769592822d45e91f4e4708bb29a2c416a979c651c2f4db584534718a32624a4a592727628416aa58a5ab649c6d876a7224e9493b0ed28c98a5e0ed2a4988a14cc4cc1c65246da829388d272272524978459c6a7992292558978a699236cb11391b65d95a049052892a08852d2534768b113913e949a22b410a3a97514f25e51c54d4b126a88b9ada093505270b324e588519a26492117636c5c44ed2712728cad87695a15a649c6385250339a224427ca5a5214a9c8db1c61a2998689522b449d2f1ba384cb))
(k 1 0 0x0)))))
(br 113
(br 107
(k 8 23 0xa683e8959212b4e511e48c2745198a0c747d2f24a0469a6918ad0519a69c8bd23e4c84696e0a50244af0ce112368a12ac4e8be96b27e326a38aba5e25ec58ab2ee5645645657b2d653cc58ac96b5dc4122c13410e558952844bcb582b28e388cd8969164484b4989421fc184449560fe528c71ec262459322a651cac95112a1429692f62c6445842ad3125a2556b147132bd876b18584ab2d62a6645315cc090b16459ab54c22c92af61566192f2d624a4e87f50c4a44c88925a494b0830a623597a2ed1f37c48ce91c232431427c4dcc528c1fc630de21c26a34c37887274b585198a54c598c909f2c413a1fd3b17a57c4f8d318a4ca4a37c5dc50427429a588412c21bc7d3061c427e4eaee4dd254ac2648d125314b70992ecd9)
(br 97
(k 8 21 0x1450488ba1562652325a4a88f93a0fa92891a4e19c48c50ca093f5544b4acaca4c45a4545590af67c3ba8a05ad4555d2330669caf9872ce58d2b0951231995ec9fa8e58c51d2b49c28aaa85ca8e9297a0b925628e3dac6172918b7095a962e45ba4e15ead82e46b0bd0ce1d523564b50b124a28e5a95517748c5c9da3a4df048c489310ce514b937cb193b15e1d47089d26e324528dd18a49c97047c710b507113a488a9106a589712a1663d8a59726f84b47b56c09515e939be2d81228f818c52a4e2d84e8d60b35255f52c52d23052a3e2a4ac8f6122ad96e1be2f4ab06b0bd23e448a715e2962bca392225ce9015e388ab0b2255270bd2925c91f37c2a247cdf0df49ca386fabe1be928ab26e1586f9455ac51437d310df4949baae0bd37c969372ae3386f8bd1ec8b0bd32ce5)
(br 112
(k 7 18 0x25451823c52848926938a3a7627d2534c578ad25e2ec9191f24231433ca289300f25a84a94a2b4930ae58c5ba8e24e524678972e655c3d95f4fc91a4a12648449c574754945d86915d2b4c50388e907724e928938dea395f16e16a9794d12a8f89195e608bd)
(br 103
(k 6 14 0xfa18a348c94e4399461352749d88711a554b28398a32540c221c928a7325452ae25a04b90e5092a10e348af91a26a1269295a34d2716a314c1)
(br 98
(k 8 22 0x1424c89c9262346e8c127e364a692527a0bd494e51a403d9a6abad649cbd85185192695834c60926b9820cd31ac2723045b86112e2a52b2f63245b04f83c926699271ca2a4691b21da3248b0729168f86cab61b2394bd1563e817c9f1623a4608b702ca7227c6086996a31c9307d1ba6c823cdd47c1a49c91f24a31c6ca922f4508aa0599da9c82653d262394a692528c9783e98223c56a7609d8b99554f4d317624e7687f29a49436a7248413224d270ee4842d8a127624aa69372aa6089c92713e6390e0bb0ad056af64bcc38aa49448d3f0bb2753b0a4a7624a9f8a14e41425da4e6387909b8aa9672b24dc41a924ad4515515d0eebea4a1261dc5091a28a9481a463a764a45095a60931076a5603ca7a388611621761fca12769c820d372565f4c134ca5)
(br 82
(br 105
(k 6 14 0x6f853a562a45893d16e51c9385f4c11be49c63a4a2d44f8ed04f94649c1ed251270a34e416c1d83d93e20d254ec0f648a460b227cb7125137122969966e8e5)
(k 8 25 0x49a4a4bcc930452c3d81722ed4313e5c45a85c8a093f1ed251463951f2ae26a2a4539921724e447ca1955244728c9049aaa5084395a60a7615a0612e40992ec6f9722440bb504b92b45508627496a3e23e5a8c48ad32432452d4f56c579450ad49c24c9d91f04395a5c8c93052f02846f9765c9590812b49c84953f1424f49b8b911f50c5aa7611e4ecc91252bc2b4ed1ca1264e4728ad137494c10ad26e50c6485c97693a4663931091972304264244c11922f53712f4b4a38918613b49c89584ad312f448d1f12b4dc589be23e28a9892d0ab4dc5b87493125a31d4f051a3eb588f9315046f9ca6580da234c12723a44992d0c116e2349aa6e27e9592f494538ed0c72ecdb05040715052917a5ba3e29ce528a05b394488a313255d2715e494dd))
(br 92
(br 105
(k 6 19 0x26e07737c6588109521c3785096e9584a8af26e53c4ca4a4b415e1f42552d37d470952ed231264ec63891a4e020d3b26449a4a6e8e5)
(k 8 23 0x4ac9a95f0b10958972348714726e5ea4612b4dcab37c92812e6f8a948d2d012a43a8e6f89f276494bb15a4bc6093f13a2d4729270c136c648102a19354bcac8929265249e93f26e2f452c9f8ad0bd27e25e5a9570a8943264af862ca588750cbd53c564df1251be304578bd96a2b4264cb03e8ad2656d4dc3a46086595a2865ea76aa85a8df2ed230b527613e25e57c48d3b09d93243848c6313e40aaa2769a95a1162d55912627412c1434bd4f2be15124c91a76196ce86f8498872643583d8872b47f554bd091818c8109657c9a84393b0875549fa465681fc978f65a89f12f274990b5564bb47c0a727c710fe7281bcbb49c19610e5e8930cb51493a5e15aaf832cad48ced0bd2762b4929922b26d98e017aa185c529262494ad1c4349ca18c469350e549c1caa09251565ba3e25a5a87b25e264dd))
(br 87
(k 6 19 0x2b215a10e45a461bcbd12524cc704dd232f49693512a908469272d47289d9562c4608df0588b548ced1a636424a246488590ea4c88b2564bc8f8ab0b132c568ed0d90d92b4bd3744d429e56a4a274588d91ba3b4db)
(br 72
(k 8 29 0x9b89327e284b71254ecc12d4978cb15a37c9e82b4bd142494c705698e8f82ac4fa4a52c3a95517a6c891848cdf5541166fa8a49432a5343aa3e21c5e80961bcab05597a1c42ac2595a4e4b70518449565ecb75ac4f8bb47c9d94349447d3d11a594a29b2156938db1a617a9692116a98832cb739449c5e8364bd494539550bd2245149093d3943947d05497a1953112516e4a9920713643a92d12e2d49291f11a0ad2822c52d12d494a89ca09904c9529d88711a32c49a4a6986989d9321527292f48c11a8f8b10e52b6928ab1b64bc91a4e6e8e9)
(br 67
(k 7 28 0x91845a5e6484bc4695a0156a085596e325212d257cd916625cad03f9b22551f11636c46a4e48c12f2b45b9b2234589529289289794313a5249289349c9d823c2742ad532764bca6a4251464a4e1ac4954b1166c97a0b1a425697617a968ed0659da6981521629a84d48b5045392f2b42549912f32c939b25149592925a4949184e4b70a92724c955166699ba13728e929821da6f8e9)
(br 62
(k 7 17 0x20cd93241926cabe13a2f5a10da12b304b51329292d1313942be699da0204e528214d4e4aa9b22aca347c4c84693532c69847a460394318ab5044c94d47ca91a62d44ad272dc2be5489924e2748f820c9f17a728c9162929ba1ca4c44c92d1be31c938d91822f4569421da9e8e9)
(k 8 27 0x34c4ecb508b48c4c42b4a73644b8e5016a52c9c9ca5b88b11e1a627c5388d1562d41844193222c50c308ab849494e52a413e52ce52b4dd0e52f4908a325e32c768e919236c6f82ac26a8f89aa624c9ba5146488f97a24c6d8b72764a4929211ca6c8c11a40929a6394408ab07289d47cb08a92dc919ba16e4e4d91463492f18237c638c91b69381ca32ca729e5045052f0d94944952306ca4a4e9922c45a83652525a48c7292919647cb70b5304748ed05894115228c9788f8de324d928a1b2968b71da4a45392509895a53c92850c4695a5889296e29ce50d92d44952324e16e2d4d33744945b46492528a72872a4e1fc4e93113b24a27c27245a3e2dcd916a32c6f97a36c73))))))))))))
(br 111
(br 101
(br 109
(k 5 13 0x47819d5152d25c9593a648910c92c4b38999c22626c8ed)
(br 97
(k 6 12 0x28a12a6681225892a3b49489d2f44ad7505c9da13124652d1f31651415cb12f55504b93a2845491f5941228f8cd0672e4b504cc9d2a45e8c90e62ace5)
(br 145
(k 7 18 0x4c41f4c91422d452c9c8a3a564cc5d81249509518c949622563b97248418ca29520952c4c71560ed05623420972056988a52be20c998912f408351c1ed392aa4c41eca38558ce2a69b85c92e488aa9392624ccb10b92625284c54714e9597a8f8959b23342a49985ea520ca4a4a71294845d9c20e151c19c4396211f2bcab1311dc274a715549c4c4ac88d1264f48f8cd2d4b284e99231cd1)
(k 8 20 0x14704786313a34cb108f24c2c4c73446c8cd1ca4dc1274c4669a21bc4c4385471224e48708709124c7293919a2e42e58309320c518d32668f849c708b93444b873122af8938b914600f65c96d554b4aa64cd2747c24e47c9d18e4a4398914c4378cd4ac9b97a17a10617a70a8e2e43b8c72562a4668e5162528ed07309883d94a2e51f52c2f4c18a9007b51d752964c51f2f5532be2bd2b1b2394668938af27e05519c31c99841a4e4a8bd14e3342be4a8c714e2f44e8cd1d427aa9a6a98849c8327e21cb9033aaa8f9a223e19c539c25581cc24c1cc9711f21ca127aa993711e2e4c9))))
(br 99
(k 7 23 0x2aca99a23a45888f972294648649b61aa324324d11622e49186c9da2626d8e91311ae3a448cc91b633aea1da2f40872f4448d110a918ad292648649ae3343b4b909b36c8b0ed1721aa6d8528d53242e4948d148c6b8e92741aa528769723a428a508a9a4a2b4688b929226c294db324324d719aa8808b1cd2315a524ad99247c3e8a51362ac9892918a354598ed1d2085324db1ae9f8e1)
(br 148
(br 109
(k 5 16 0xb29492664fc9b8b1a5e29414a5fcc508b30c97a8a4844ac528c3354a793125a2bc708e9)
(br 106
(k 7 18 0x1211274ccab34e256378959211a6242998f61764385daee57c172698699162ac5d89351c22c508d912b3842f46985889317a2bc5096617a70a62045895a825445aa6249cb11c2b6814249c8b0cd0989169585e92248493aea067122a395e18c9695611241893842a565d8959a65ca4627e142a195b0a493a5e8d930c294598bb14230cc5)
(k 8 27 0x52c0ca69a468f89b3140b735c4da4a47c589b217a958b92622ec558b19652b251c4b8a28bf82f8a080aec8a8223ea89226156315751d5b0b19225fc8331450c314b696b47d3f04885990615a3b98a069314a111f2a49293f5c52303152458c514c53640b33653f29e4bc938ad1326b80512b55b1621ec4d98a11e2cc4e8d915218a1ecbd244a39251ae9984b8b30ba9b20b1aae8fa8a51c56cbf98a9186c8ab947515250628ea16e4c93117a2b5812da1472c6a2a9e9580971dc9124e4c89192b0e2524bd1420b18ae244c50765496a1220971065e9752e28f8b52e4669861511574c417d3f12e1ec11691a3e4cca49862c69280a29187b30c468bd16e294499222245889b020d9148c929372a624c5593314a2245e9664845d92b3941ca26629691a4a618af28a294988d312f50c27a978cd2244bc5493213d5dc5498a0b324662a421865c8ac9b2768e911f16d28e29c494b74ace1)))
(br 106
(br 118
(k 5 15 0x4d9232da20cac8c90c95049894b2861725592b0c32cc6c8db)
(br 112
(k 6 14 0x11f4d49e95f09aa3ea39330931564f44d56b49c5994112b0528a116a0e65c9ca9884996634422c59a6a28ec0872893177096458591321693947526a2ccac96155c256989550f2244ac97a0994c44493d50523)
(br 145
(k 8 23 0xb10958d32c472a622565985898a1664d44c4b11ca5045594a0b497a16926a9885597a2e649961254728c52c4af24e09512657a7a17a0614ab2bc2ac5d93327a394950b2988b3095294488255311f4b10588fa0ab1a654c938791592449517a2ccaf55462a4228e039a8e95a6224253817b22d472ac9386327a28e15e4b42bc4b484318b98915442a2578588894b44ad3d2664a8484af574545354c4bb0950c66981562257d05658c69a568f890820c22d2b122989352665597a2b210a1569691f4c45e9ca5c80b94acaa89929c65ce513a04b2e45e8752aa32e728a52c4498894c4b194216d1535645c8bd1430995742a657573564af4c410695a5a08b045953266bf95e0ab0f65d99b2e45344a82557d2e448a569885d93349d21344668629861a2648d9)
(k 7 23 0x4c9762444b51f26e484d314235c9998a54c9e9491562e4988998aa95f25aac96d12758c524909ae06617424e998b5a5654c3a8d718c48454d1f16a298458bb50c2ac9089d05d2bc5a9062b212754c8916a5244192124d3134425a4fc9589b10e5349ea92504c912128a294989b624e2922622ec3c8aaa925a496a4e23e5c9a20d149c669414ac5982c49534c24cc91552ce2cc508a528a4c4db4d46c851cc519236cc3))))
(br 92
(br 82
(k 1 1 0xe1)
(br 118
(k 5 13 0x1ec1424ac45986919352860b230c9199208748cd91d20c348c72a6215a558bb)
(br 112
(k 6 21 0xa698524248cbb2ea4c41e85919227e9c810e5d84c9621ec8508923555344144b528a4944b45894524a5e93512f29c72895)
(br 116
(k 1 0 0x0)
(br 151
(k 8 20 0x17a24e063c95a624a87d2bc4292d03d90e07b18c9514e0f6428d347cb112b29a2ac9395912b2c4b7091a6a48413a26a3c849d852960a29a84626a3585f5355d483085244244b88d914b20c4485155458a621461b51f01fc7912247c1b49d25a518b25e84e51f1064b4958214632c44c447c9caaa5e88faca0b14c53504888319a989564c8359231510f6aa94317d2241475f4bd15612c378b717617ab7841a6a1a4aca629284b45912526a8f943324d108b11f4acbd8a92424fcc3)
(br 163
(k 8 20 0x26a2563e89105d90e08e49c9a8d30958ac9125da5a988a71351644b5392c44d48d0872aa49c988b894d10a2629193926a29cb10b22442eca309534d1f0564274b89354c4bb2c52509195b29a4fd2b0a720c554584a588710a4d4830612444ac5f44296126a418959a62ba6216953c9f9772c62ac55448a628f82981e53127e518d311c2ac4948349c0574c496a5649c69939164bd0a1809122d5d2644b84ca568f82651f274419332f4509862a61568f99a032aca29e090a562457d13298aaa4e420c951550aa97a5948504c97a1a4955345253d089256928b294d1324681228f93224a34ab20989061644897a2629583da3e265353444e895962394b7)
(k 8 20 0x4711a5949a93229c25a4693512d4c410696ab25b92509184392705dc938da2aab38b38f6afa5a989764fc53c5381354c56b18d2716e959622e2618cd1ca07d344438c31ca05ccbb22c7b16e21c568c31ca9094932415606d4ac5589d1121ecb285b9224c80fc2a91a5d82624383da4613158d272865d8aa8b234cb106315b26a4c992688e51868f81a51f2960208d62be3f9ca61835a6615d2449c9621169b8589564c46c8514c34ac54499a4a162698918aa852d5f24248c9f842a4e07f2544c94d15529c3593f2dc48caaa6a9889191e4189184392116e10e938994c44c43d11a48857d2517748d4304c57125a534b293514e9184309128c3187b1a68f827441927272988989a62c8b3816b1ac6caaa254929465b828c7b4d41ad2314d05baea4d5311a62b89a92329a5b49693f2425245585d4b08b1ace4d5554c4a705d06d05b1fc25ac58d65b88949d2b00f6539162251f28620cc9344bd)))))))
(br 85
(br 109
(k 1 0 0x0)
(br 116
(k 1 0 0x0)
(br 118
(k 5 13 0xa10e51042a92b1661f4c30509869893714a564a1945)
(k 8 24 0x23e24c4c49a97a4f4448b127e2cce12564845d8d92460a3ac691841847d2d095847535212b2368488831264b49c91214b5353d16914d585411412b29293524693851c4393a29c348830b12f407d55492a8e5d83389689091f11c9a88f8ce089246a3a5626cb396220c5e8b714e4a85dcb11234d4058a463385729a57848d2529a5d54326a5054708959c5b8a71d408f11cbb1470c648c671060fe1120863397a4ac1d5351671524188f9764385749512629c308890752c43f8998931064e9369381b25e9596743f86526a1f45383a9350958690eaa393227213a4ca4e29c2f49c8654945f135254254929124883c8b1a3e27a508d9335310908a995907d524b189124e448a98f68f94114d1129e8418930ba49ca184882f45789b48454d271224a9121d466a626b8254911550fe338a683eaaa5d824d2735ce13445342460b1142918f62560f6ae87f51c5985747cbd15a49c4c94119a618e5))))
(br 78
(br 100
(k 8 23 0x29218a2b4b992b1363653f16215b5cccf9a215b2254126a05048b1ca448a08da62812f5548b2825442f98a56ca589b0ee2f4958e54e49aa9a292494ed16d2b24bca58b12c26184cd351122aa0daa6a824b426a314ad1b29f83493f144db0931b212b28453856d2d2d20a74d54d0a128a0e6aa88357c4ca5e2b6478c536c5b892849a6a7685092f4e429a0e69a8c536c4d86909b26a57cc596125e4395316ea08c31a24b812f2f4a08e524c8b0628629224987d256a585484590e5d8938cfaee688628ed1ca61a4604dc0cc4cc61549545350ea11a34697a5a2caf262cdb27a47c728bd0fa494918544bd314a5)
(k 8 25 0x494b72822348b2d654c4d91f053d394fc8f82645e98aa194714356ca08a1a961365aca396123e52c59a6661828c5e9869785ba6a2969382ccbd4ac98828a2a4991422b44a8750d914b31451c628d94ac458a38e21164a8a12f45a8e530c9a8728959b247c9aa4a099315270be932364b748c14226295848ca12b2b09862bc4d889132768d3176294262b0813d514d91da0971daa3a562dcc314a49d231364d4698bb1ca58855ca515e4c4548b11b26d83692302f8a212a3692526c698918272a38a388726a9195e98818caf246938a10319271a64a92547cbb09528e4d4698a30c614657818c8749cbd0910ae20c698b114d26c2ec5189b08354c448c615e378938d321c5d05d8578d923e4da621c43e8438be23e4ac31a461b25e8ea0579274e4bb14705790e1d41534e4872929389293524428a620ea0ea4e4a4a628f97a4981b491a4e4944489b2342f420c2f4af54c154629224c8579b6688e9))
(br 71
(br 176
(k 7 21 0x9195e0ae698489462c418d272f43e86f1360bb4c49388309534c870831312ec9287524cd10b8a965dcac858a5625649c12aa28b197a2ca938b1a4a20d2303b12aac98a3346c98613612b2f4669271762a490a46468689ae2942e65d9923a433a5549ba5a1a74b52b242494a09470af344748d91866d88f88fa7a4d41c53125a08751c49a4e2c46d86da4a48ce1)
(br 162
(k 7 26 0x1265244dcab9490db4b43d8871264f49c992272928154649b6af86daa626e31458a4651c93815d48ca110a26c51c2541223b97a918ad2c42f4b3192628db06d962499864c46c8d706285549c98a5885e96609948d2b30c0c5091a565897a61a8e2ee988a914a324a98d926a8f8246648a5284e519a34474847d3525a49caf9251b648ce1)
(k 8 27 0x628bb1361ec0ae9a9b61b6498533240ae6d89353c24d2724a4c4668d928e18a5e8d71d205e9391360664598a2c448cbb0bb0892462ec290c525d210379462ed4126a0524947b10e18a568933249889281d4a587724d310f64ac2a86907522c12c2c84495b26c49815e43a465d8578771ecb1089244d10449a26b8b3090834a5a29499864a562c4ab9254d4db1b2334748908c914a4d447c9309f91f485310d151c47d2d0954942ed2b0a3b8615ebd87f2c62ed230e51cc48c498bb2c412c589162cc6d9c2a989185e9250588a30b1146988439262624c95e1a64885c52526caca8e0b12bc7703b8bb2bd1f09117651c4d9c2122b385e9ae6889194a3a417617690a46384384e532425a0bb1dd772964dcb38ada5655c6ca6a4c4709472821c2689b6b78c3)))
(br 155
(k 8 28 0x13f28a2cc284a529a3b5351629695926629a9593124a6d9472820a514d0552ec6c963284504ad15f4acad86b1663b4db1352c4ca9832624945a8cd4bc57c72a462f46291f0d91662ec5e87b2426b84ac52c5d92b282528af15253c99925246768769b604d5772a6ca818d2d27ac196936c3b8a31761b6a694116e2de31436d3d26a4e451a5e028ca10bb59441a7a54a464cc28ce517a17724c54a966482f54b47c6c9310ed3346b8ae3a45344d8458d22945d8bd0bd2bc958b31a633415f4853d1ca2f46285e92116a39495a7291947048c54a7264a5e0e54f53509924250c999232824e4ed1b24c43652511f1925049087b28e294988bb25e6b84d44d4a127a5549093f324988ed24a272629b63a465)
(k 8 29 0x142075284e515a494a092b18a9194917a4bc4d9923346c8649ae1ca47c9688f97a4849592316670825aa49924bc58535149544325250b724ea093325648c528cd272769311550525353255f021c2b4974d4ab9929694128e4ac998d91c2494db1d22822ca47c3254127a4b4c526a35c504529da4c43b52505ea4a708a492528e2cc988c51b69388f93d18a2cc928ed2623852309a9923b4a39412622dce50c90ce6686d8ed1ae6c8d11d20db07510e5094d0fa1b6a09393240569426d92e2dc93a6a50c36d33064a5e56c5894326651d2512f4ac33e76a46254598a99ca0c948c9392f28e4cc958a31662445897a4c42b6649b235c3644e4b115b55cae9672924aca193f15a49ca38db30c16256c9598622448cd92a62949a92f47c6283399a1661494bc4995347c938db246708e91cd45))))))))))
(br 109
(k 6 20 0x25e5489915a5789a9723546b98e2341cc2d9450a11fc5892914a6086398a2dc4d826a9193125a4945893b256468c11524cc554c518e699d222c1529994525a2ec908a517276824a5e9a6708d9)
(br 118
(br 105
(br 101
(k 6 13 0x4dcb50bb9874acb28e516a514a187357c12d4dd2b1621eca2a7628a2b69b8bb0fe09f284970972b44e4c74bc1425a92f13e2b527)
(br 116
(k 7 21 0xa5090ab60ec2598b2ee2d65284bc4b52c5d8a48f616a5d4aa9350f69da6e09ea424ccb2ac2a689099e25e4b858a620894dca693112e9689685da6eb7856c2b45aa429b9852de4c52b0a4a5e51c9b8a596a16c3b8af10a2a4969311624cd45058a5624ca687b0934bcc7)
(br 86
(br 151
(k 8 18 0x5d44a4c51454cc4ed5b0c550c4a52b0c51eca503992b61c9381b52428a908fa0e6286949275b433c4684849703ea763155715b49c9300ae498b3106398b60e61d97a05aa423992725216a40942126282398cf1541263985089d8a11fc538629261d8a31062524285088510224c7b2948912912b2f42d92107b13e5082f53b33ca904a49309f4aca58cf1ccd90aea52374b693929214a909350a13144d45516a31c9906512e2cca696927a0959422149e94a9b8c724e588194162a2a6e6294d26a5046e8a2ac256c14b6155d07a3144293918d515290b126ea48534aea7637450c25c33d490dd4dd3b29651d4512a19e1423c8a48264a48c2ae83ca8a528a915d2558513b19e51c5d96a28a9aa420b61264b818ac2a8a2c29494a4d52b1a45242f52b26620cc3)
(k 8 21 0x53471133184408a14a49080d267a9a93899ab606949c9b9332c22ee9082f54d28aa088d1372c494a762524ec9a94d26626e938cf52c1bcb58b11371162666e93e1413753b0b315cad82c4458a314a504890ca10c2f88126656c26e5553b49c6e92601cc690ae4485f5dca094d28e2cc4f88b16c12915ca2a6e132328a30654cc52c5493314b19521050a5216c90890a6e9389089485b49c7309b94d2724d53b242408c71ec2644a4909450fe4cc7b13726649ca52be1271ed472ed4309f276026493162484408c728228ca55dc4fa8651c49d5b4ac2aa9392b1422c4c3))
(k 8 16 0x4d462a42142959a94dc18a9b93d1244842b69bac26a4cd8315376349e8ca5fc4b54701fca1124628bb1311946c8529ba948a38a514717a9485aa561f4810812525f52712f26e17a335291622ee6289993b25698a7215b4ac9988b2da2569c94d2aa6389594b0bd20c2049f019c7b51c4f8525473740caa29293142106710627da904c92712e5e89f12612c3748316a28a62b1a17a102b08264dd0833144f8e54a4315450dd31c4a451cdd18e54833942a18a08949521c4988650c319e40894a8624e24e6e93218612a94ab6262a28619314ac234c74e4a3))))
(br 102
(br 106
(k 6 23 0x274a689f2052d2ca5b4605472a6564b894527a2763022bab89429484b4a148cb594b129364584b926a2529289d9920c190e0f659835ac654c13cc1a660731aca713e027a76b889f2662557b284c3)
(br 116
(br 146
(k 7 17 0xb485da821c4a58a0ab21764ccb689fa8e27e4b94214a68834426650ab24e8969026042d24e921282b68918811e56f17725a564e109994127e564b489d0b34b55324266563054ca531e408408d12825e815ea5b022ec730bd2745cc9305d8b354c90a9211226d2d5143445083987b594a093f2d61425d89325a9b8c08b88f255430e4fc4e96d53caa9a50b6b02cc9752845dd5916b296535450a114411a5b4d09423085c56d505291492f62ecc7)
(k 8 21 0xa382ea1847089f17725c38aa62ec112469423985dc51d4f2c6a98c505849911aa798e408ac8bb1029b85b9372f24e4598448b50812cd6115316e2ccb2a829da5a096aaab08a693b26e2245290210a5089da723449d12d0aa93d5dcb3947584b894148c5242a499870851d4156cbd2e25254f29617a27d430bd12e5253f13a2869d8a6a6e17a5052327a4e452a8a1814ccb91490410b098d13e328bbab2aa96d25a604295a50a4882ba81b5752145d445284a285b57528a27ea7a820991853d04cd4913b14a9f89d2b6b689f8af0f24e496a7a3146042944f95325a9e9912825554517325a2e6aa8a50a5284294aaaae4ec294a2a923154f205290bb13b2da4f48110a2d4b282bc652926440a527639a7a5241cc49a4627ca696a0ca4ec91a8616a5481a4a513e4085793a505451450af27ea48991424b44ea5229263816632aca1665a89714909d1615953b2945154115b4fc4fd294dd21))
(k 8 21 0xa3ac24f46889f2922e44ac68a5a38413d29e519a20a1a76276689414b4bb10a17628d2109538459a722924ec6284e4a33456b0285231264cca989f25a4aca30958a34b4429411c25d8b31b23254d05c8a31522145989f4e55705649b28268831ca993224617648d4d27cd909b9a23d8282a99b24986c966147039a824289d08548d530b35145e561099484c91390c71029092317a27ca489328c126073524649792c2429590ca4e55314621ca39c2928272144649764c848cc927e2a4a10c92cc27c5c8bb0b94aca324294828c282ba93929a5a5530d14dc5982ae4dcba8a54aca12962a4b49334a52530c29226a26c5993b24225a24a5149d936a48e6274c926e4cc4c89692131658418450533242598994a454c9f8599372764492927a6c8a32720908d216ca909d9525987107b1e44482d93a6183654327228cb909fa6e28ca19a21265249c8c5384b7)))
(br 114
(k 7 17 0x1a9aa918bb252494678c516605ba826a8a313b2e4d9018c9885f0d26a8c518e928b92c42dc95a4210270817a91939384c3015e938571534dd3b2d61bcaf947284127284224a52bcab19e2dc24c5b94726c619960d5214c9)
(br 108
(br 92
(k 7 16 0x12b24ca327e5449c93b26e49c9e92913b25e918a08ad2566a89496e4c42baa09511234f49485449faaa2aaa093d13f50d2b06aa569c853c57ca59434e5772b614f554a1a562ac67ada2464dc678a1868aaa2ec6789f4bd4512328219e20a4e13a5544dc2745db322b85b93922cc393f4c4cb)
(br 77
(k 8 18 0x5b8d512b14154c998b48b34bc5dc974942dc494b34d46e9922aa4949b98b04659c3e9062ec4f9391251ba90923055cb74849a868a724f46e94d24629a2cc9184c8ce25c534b485d4c92ccb7123555251230b73243385b9061574945ba5616a9e8873553b02a66a9422ad290a8aaa5e4b692a0a1554369234bc9d88926a26e4f44aa420c94bc1b49f0be13e448971564ed251ba9386552113726a5346393217a55c0fcab0e622c10a9b8ab48c1924284c97619c6507328c6384e48515621c588c927525064a5e13e91a5228a17b276649332de59ca5a4a4ac4f94d26e4e458c9b88313727c958c9484b70ab12b2964e92332d31)
(br 147
(k 6 14 0x994bc1943545699e56c988c90cf32c5590e03f9961569086721c9792913b355410ab176a9890a6e2726e84844ed3919932c2b52f21c20c731462ad23)
(br 157
(k 7 20 0xab96e2529799220c56da71412924d4a8aee58c56d2b15b19e374a694325e9085b88534e55ca70b74c4731320949265696713f1162745896e04592e4fc3f92658c29cbb4bc494bba564f450c92a421324a44a49596e9894d1f40b149424a90aee264c92624a43244949f84eaee10a949264852f2e259ca696321c9c8438733549b923)
(br 162
(k 6 17 0x1250b725e4586b17620c2ed4327228ca68d51963e84bcad17b25e5b95729a4e46a8a31963984952f0c950ca68d519627c9c90e07314b494b714616e4393929a32d31095a4a4d53f)
(br 52
(k 4 12 0x256504438d529a4f49a93727248c94921)
(br 152
(k 5 12 0xe62aa1f4b72560dd1f42ed252969784c8b721ca693914632c9b923)
(br 172
(k 5 14 0x22ca096e0e65592f1aa6489492f1ba4f41f5253165e4359434ac1f4bb12b53c9c89f)
(br 202
(k 5 10 0x2a250c33d2912954c6a89aa423749182dc5711a3544f92f17c1cd4f)
(br 42
(k 6 16 0x928a194d25e28c958d526e4cc9ea8248c19e568832564dc9192f29a27d210a8a5e3744954126e48dbd272744485a9)
(br 167
(k 3 4 0x5b52112b156928cb)
(br 57
(k 7 15 0x27c831461ac558f212b1e43588632c15a948b6a4a48c8b0a09812422847907910c6589487d12f5b44f8cf24a48c8b5d44bc9a93729a48c928958ad25e27d2137a4e49d097a524f49c935242604658ab246a883e929129242b6925196d480cc9788d3246a82096e1924189f27232c871251255b41f52130248d63)
(br 212
(k 4 9 0x4a458c9f95127233c411964387d)
(br 37
(k 7 13 0x6a9251e421d5111608b1f461c872a22081aab69b31f5bd27e30e16e284358a31563c8439164fc2d0458fa48c9b93f67c1f4438b714206b28c6712922c16eb692326e3549a8195449fb1608722c4849192509719e2ec55a523c892a7ebb84387d2da35563)
(k 8 23 0x2561ba4f4929550cb1aa5349293d2724ac22d2f26e16e1186a8b717c0b42bea08f217c9bb3e11619c3727eb68fa0ab1164bcc908b0d632c7d07d5c49c99f13e4383e9352a659c9c93d24a55c959230be5b402843ba226a1b93f0929552da3e88767dc703c8929162747d27e12f324948cb33627e3e9bd2e227c8703e8ab1e4494949162745053f0b42da22c7d10ecfb6625e48c9c93725610e9083e85bada355290979162524e8670149fb1612f0fa17c8b1412422869292f1294ac9b9231e44941f5292724e897a7ebb89281f52510416e3556d0876049c85ab185d8cb0b35d412f324870fa4e48b03eada3549a9815444949493a0fa9f83e887055a824bd2558c19)))))))))))))))
(k 7 28 0x5580eaa1a46519ba4944a4ad25632c028cbd93f2e22a2a5a5a30eb4842a42554994e451c24c969762bc2647549426d2f0890551643a941155184cb34459a621a22bc949aa196ac8514ac99674899849a56a798e4ec6182e45898e2ec65a4e324708cf)))))
(br 108
(k 7 26 0x12514509b4a49e93f2da58ca084e851a465b49e9314e41c4bd00fa42ac61d52914510a4a4448b32f49aa4a10ab098650c478c10c1186678679922b426e13a94a6253c9284495f49c26244956304274c915a18650ccf32ce51320568b11421fc284630e247c3022c46095f4ec15d604588c14ec318bd28a5355926c5655148ce512549c698cd1864a4d524231c4392f)
(br 116
(br 99
(k 8 22 0x1aa5243552d0998a70588e626a4c497a9611a999434ec629aa156a795e12d1874ecd515eaf826614312d4ad472c49d2bc25651d4f2d4cb0e51431433954f2664bc9daaa2be1265793b5142aa5a93121c9184e84ea8e1231c4e51521474ac8d2be4bcb90242b693b16a53ca49264683024fca79552356d2acac8664a493b057ab24fc6313e24aa988d50c90971264292968988cb10e50d3f0cb2749286b29a14d2748d1125484998a12613a5592116a15e628750c526418ab68755252905657950cbe8b5354cd03d8af12b22454ab214925621cb88a951c284ad09da5e6047d2c46b53512f162408132978a12c48d18a11a3023143141248729aa38552c4988610e20da508c1172204930ad18a17c9f1ca1321ec2d493354d314f2461260934ac918a7ada3e91a13b574918ad182a884687f29248c5892b2d40d64994f0fa23c518ad13e6984c4b909f2846085195a1fc55a6a6b8e1)
(br 114
(br 106
(k 5 13 0x1311551354b4af12214a2f49893628a1365a97232699a421332be5052128647d632da5649d8cd)
(br 98
(k 4 9 0x112495350c32f42626191a53458861941162968cd)
(br 97
(k 5 9 0x6586792228c4284c48d1332ba52898a3e33cb19520ae5a8ad)
(br 90
(k 6 15 0x9d89b82f4af11a928374a52761ba5787f11a245291292d250465a6a15e4da3e24a9682bd1f13e5dcb69634845c8c1)
(br 83
(k 6 18 0x9485e9411452c4514a527a0af94a65a6a2824d85897213b3749c9574a51f0514cb09d5a4aa88d2945589f2824945c8a915a2c53111f4b41965151f266284568b9262908c1)
(br 110
(k 7 16 0x2c54509b0cd54427425cc123e5445ca8215d305350a323e13aa09232dc4cc1f535151504504b761c1f42dd4126e50d7914114528cbd8b31562824d8a0a86b584cc9b0a554447d431bc1c42ba2d8672a24d84d8fa23ea18518cd2dc9aa9e948548bd4b428a9d8b12462f4ad8548a697a57ca08b11330b15153b0a2a7694850d3b5ec25c548f68f8b393613a95848a6a2ad25)
(br 96
(k 3 6 0x8d5253b0a533454935)
(br 55
(k 5 16 0xa92ba988af4cc5d94a33c4ed2b13a4849184693728224d1f1212b45e8b9)
(k 8 19 0x49426ccb242999372461368f852a6223e14f4dc4dd1f1425282966594a9492d0cb4942952b24248c7d0a919e4885295e2e416e23455a625e49e9372d65342925149b9565c4a9898ab226ea6a6653c8f8bd14a48c4cc4cd49061504204204558a21a44b97232c2ac488b70612e42242bc5591f2823091a2949b4a45642249e97a4c44e846a521024dc6788f93e1a42f650d6f26e13ea297a0b1adea091a13a29e55855936136cb8630ab1fd291842825e82ce9b8b9a464fca297a17a1c89693f2ba6648d181534489311844f4512e2b689b85b89f0c0a9a27ca296d184b5b5a50cac8bd05ed235bca591f27e53c988ab0a94dca29295040c24f8348b78b991f282b189d0e2468b92dcb6840a860b35bc13456d3d0c2a097a13a2ac5c952c48a605716e1a4bd1521422a47b06127c2882854113a4085e53723427c524ab4a445494cd)))))))))
(br 105
(br 104
(k 5 16 0x23cb505749a951494248a72945885294d1625746509f15d372c2204574aa88d1c2594cd09f35c304c5)
(k 8 20 0x184d51232d42b409929ad093335411e6a99a1aa528b516529a92a4214a14a5a8e1099af26aa6a5d86a8da1dc14a2a52516a26e5386691235c9f006e529769b8d709785d8b3a666a93d484669022423b9261ae58812551ca926624a9e8b90ee204568a3a5a588d54ac2c42c4304a527c988990c124614e4dc9f4d44dd61152334968d531414216d3527a16f4ec27d232c44dc25d2b54428aa094f4cc4b41853517414e2de9b902978157305374d45bc9a92129253c2a55148c2e5650c11942142153b2c44d453d2b4bc08a21d4f26e9289b93325e4854d23455c2c5490515372c499a7613e30535058a4627d4d03b09b1824f93d09c8ad5652b03b4cc2ec634bc15f514b15944bc42842aca2a29a89b87e10a3044089a266a6952528b281153d2f24ccba902668b79730bb1364ac66a5a292a8965354cf))
(br 96
(k 8 22 0x2cd292662a4091aca20436b4a26c50847c9d87d0b2b2a662cabe8514a91bc53ca72942ae11a5ca76a082aa9994a14a3e89b282235350a92661a4b899a678949a226a5740fe23e279a24e4a994a4fc9589d16613e3443789b33c589ae09d08f8b6689ae2cc96949256484b5016d5b04fac65f425a408a52d6555a5524cd262544b29592ba4d4c509694b2fe13d204af292628772ce25c5292b28a23e9093112f334e101bc5a9262c42ac598af3152915247cdd)
(br 102
(br 144
(br 104
(k 5 8 0x529531652acbb81d57d08d29427e52a5213aa98b70418992942f5312ad3d)
(br 103
(k 6 12 0x13b09b16b4949d97a4a46a84d84d91f2ca3097b2521364c8308fe24a5554304b9325ba82061504a28a524a3555d)
(br 93
(k 6 13 0x35421c9b14301f3844dc708971412a69e9472523552d20450ca096625a2644301046350c4f96d0ae1aa4c8408991aa15c712740e22a67086325251c2b8d52042047705726caf)
(k 8 20 0x1491655045ecb511216e2d46e87f1665053709697a1a15b44197b14a16e5a49914550c50caf49425a928dd2461849db2a2ba3e8a18d50bd5b4264b75e414cb30ad94d1964b4a9ada16eaa8b2a7650d411450b6acaa087f0a50932dc99056aca59a5204d9474b4218b724cb54f4708a9145102141264750aa61442851c448bd26225ca1a8a3f8b594a08919c514bd15e27cb50a68ce29a57aba0e1286a296514a27c9301d4970caa28a52746a8658b1aba16a4f84b8895e42d5414f42c63662bca52ca5049d14728a3f8498a20bd1849e8da27e7086454d4c4294a98a09c21c25e96528e0b69b91292812e358a91292256b2f6514204e102dc9b24a4dc8914551c2184192525cbd054c5ad775049bada51c2052929a2a6224b6a8612670ab628e988ab4b51f))))
(br 146
(br 104
(k 7 13 0x2ccb385e8c22e216e59828cbd4c4ac8b8b1e2941e459498aeaae83c8672b2315674dc1e447d751372f55305091209b224bd0870870871949e9b9594aa83d11a528b3274266a98ac94ab183f84893a23e32d310a51b4294b9ac60d619c7b0a9a3e284890272cd29)
(k 8 22 0x994b44e82ed3f1264f84d84f8cb2922053f2dc1412049b2ca2a84e8a109b27c19e4fa8613ea48c61c450c5b8fe13a47c6591a13e1025b88d1561c43f8ee0cb0a509d504594cb47c5c8a0aa69f8a099e102234892a41532a44a4bb4fcae8935ec2bc28e2396f06e2dc57926102294890508af294499292ec26ccf2cc1569b96f12f12e2040ab266b8ad25949ca7e266114599424c4a08ac8a516e2644094154c4cc9fa8e28214a6592347c4cc515231849d14123e449490b70b726e998b294351c32d1f13628651410c5996ea49260f62d6508b733cbd0b7149534489652ba5c4e19b534e6649c93114125a205371730988af58c4893f6049c9650599265c4b28dd0af2ca0f2a693f4c55d09911a2c6374ba94b204aea92948948911715244a457a620911dc388b68452cc54aca5298a1122925151f27e314e1))
(br 104
(k 6 12 0x13f32c16651c9d4ecb48b2a724cc2141d4cb4c42951f09c95d2742a93313923e9f9932d29b85f4a096930a54c628ea294599552ac4c479)
(k 8 24 0x29250411f50481292b69650fa16d2926789fa465e89f07d4e452433c33d415b52d09b17a1aa1ec5e93b29e2646311f54c4f93f0992829182f455953504a689f1aa968b50a08fa9ca8616a388918b882f56513b4b54133c27e8f92d27cb705a97a4684284d94a35405d88726d6d1aa2941123e96e9f84296a4f84d8fe948e10ab12204994a48c911364f814117d7b4f44b45b2aa4cc604a48c0aba5544e8bda5aa782bc930a52ad630a59631acad8a54dc6e90262816324ca094b1566280b6a098a2945044504513e4884d8a6408b68dd5c4b097b14218a5045096a0a58fe28cc50c527e29a4b5495045091a0751840b61b94b2a61848107f2449d96e9485ea865982641365152f2ca28a14d1f16d4b54114a6794d27228a2941cc4d99e0e626d2f2724e8c52a416d4fc55c55c5f2ba03ca924983c8af1124089f5349b8a49371dcc506596e2cc9987f515290498ea14a4e97a27e548d50bb4b531))))
(k 1 0 0x0))))))
(br 114
(br 101
(br 96
(k 4 7 0x15226c278c911a47c53d53)
(br 100
(k 6 16 0x5142bd332f22d2aa8b497729ab58539aa1892a429d352ac2a644a9e14e0488d512ec3848af20e65194ea98a4a8e2745585dc891221f49f85087d2954f0dba965fd3324c12915d2d13a25a5598614623c5247b2ee24ccf)
(br 84
(k 8 20 0x204949251563d94f19a15a49415a4cca09250ea15a4a48d25a4889d4c4296928928a54cccd2dc2ac8fa6e29a1ec57c9d26e09fa82989250afa665294325a9d89b87b16a9399e2a6252106ae85aa3e98898aaa0d6bb88f84496a938cf096a6233ca79492ee4fc15eb8a4e09d5c49493747d4309d1434dc8fab6262286528ac85926215154c4584886f4fc62d471595ad291ac574a784a4585772b44a98526e5b4c79470204bf93f5757130aa98ae9569884dcad13a5f4aea862e2928a20f64c51f02049114a2746b14314a2897a14762ccf4ccc3)
(br 103
(k 2 2 0x2953b)
(br 72
(k 8 16 0x1670498f650d2705aa6211a9396e15a0ad50c99a4e348a183c97aa081cc7911223c9489d1360ad0ad4a527142039a965688f4c45a49d09724a5e96e8f8af02dd3b47cb58998b751c56c349566681cca70de15a948891265288fa6e0ea0731d41e456875075524930832661841423c8ad0a1262a4926168568b519a348499129d89386903aa92af81faf209d2624b4929514ec3aab207e16a22c7519a3c96e2922da494419312dc448cd14424c266276a49269397a0a22f44d8af1bc24ca9896a82334418bd04fd312922244d8b22a693a660891643b18e09b49c3092a559aa09f95a3d8970a996e4b4a502a2b290227e9495a494b684c4ad274511293344a45188113a294bd0b5a4e334ab066a7e4a40ee9489f99a2ca9394a0592ac8905293f2625692914449c9696a0891535dc73125564a285289e49cbd4ccc3)
(k 6 14 0x2945e822d4307b0732943e9490a399b26cd51764989aa6216b4ccaf0a51bd3b03095e1f45e8ad14a28cab0691332424e8a507916a929432a614a8f87f0b514a4b96e1aa24ccd))))))
(br 112
(br 97
(k 7 15 0x24e092408b729211216e91aae15a9c891891a524e4a303ea462b45e92723e2ae49cb725a5c84e4ad0af1465e894a4e47c628cd1cc558a2840957126524b5a7e28aa38ab2822e494828a9f97a2546284096e2d42ac575452b40bd28d3f4a52313916a598a08ad49d25)
(br 148
(k 6 17 0x2460b71412e5495341d416f52465093246a08b196aa6a4a174282928fa2465646fc6499d2a65aca3892a46a48afa6246813d0fadfa4aa4afa13924c4cca492328e928a9a3ea28a4aba07d4f45caca6089292328e5693b)
(br 144
(k 7 18 0x9193b049a9a2b628a4b4ac95750c54d3148c4f9270a69729d8a98ab0589722ac3d95b2aa9193b4e4ad05ca864ec9a99247c2464098a2b24e4b7016e4a96914a9e82bea68b715f1b56d2a65c88d18aa08c695714924cbe8aba8a2929ea46608314558695e49c949172564a693b26a5dd25)
(br 100
(k 1 0 0x0)
(br 150
(k 4 8 0x6b8a19461729c92713e2dc8f8c5)
(br 98
(k 4 7 0xc109f564812a2504b08a3)
(br 102
(k 4 7 0x5e4498732861491a4c68a915eb5935)
(br 96
(k 6 14 0x2b24e4548a1846a925899b09b1266a891858c34a9224c2cc9b55c1f45babe0a6abe4993d1235257350424d1f0c6a3e524548b92b217b292af95b14658d6b27c4e43b99b027ca95249c8b92daa0a8e92953)
(br 145
(k 7 18 0x891aa9896d0a6a8a5c82c42844b9720f249ab21a4116ac8bd145244890bc97324cc0aa2928ab93f2a2b88a90a1976604ae9575a401c4a15149993b494989aa2b6a98a94f436a54ccc9125a4c597d0f22a4a2a6a0b925c4887947c1220914ccb19814946044f55d5141cd350aaaba5b53108955c42927355491490a122ca8a821aa2a63545c877554b693d2923122b46a942172578a68d52921f4b695d27a988a9a6a47d39)
(k 8 20 0x449592922b2998bc8aea7e2aa09e1cc8b0c22baac891131292a5a662b25258113309552c3187f0c2c1a7614d1cc9994b13328a4c4b09161810f43096ab980d23987f2445b9932bab1a4a05144495915d28aa492660c3d85647b112b1a4a544495314ec9a9432a64b812e64c930e611655cb9091525250b2a088535413e0564beb0e998525890389265c82dab2b9a7653416e302a4a76544a0b062822822453b1595ac524b55dc2d563494d51250635733544949e91f2723897924c55933166af892a6251d27))))))))))
(br 100
(k 7 18 0x49a4222c0539474ec4684b8f64c4998bb50c60a522a42acc528c6a82a6524af96b354484ab0f628c6094e12129d2d02acd52853311653c485294d415529422d314a49f93930c0c50c550d2104f47b50c5589caae618d528d23)
(br 96
(k 8 23 0x4d4d52622ba1023c89da722ac9385894907726a9d94d02a4b311aa48b489389b075245492ac518c08b6a08a490a262156224afa921e4931490ab2820faa48d22145496e3362764d4b12829c9ba31c12326d3b24e6a86a9723352501d41d53509c9626545108d534b31aa49c4f8b92769292114a2ec4d8cd47c0f620d4135c2341a42929a80eed6926af8d68e64684d93b0ee2341c42623693326c4b94924c11a598e627647d3508d2acb1024aae5481b410c3989e4d9330b10d22622663e8b16b4b316a5b8a0946928505494ac6b8098abe4682cc932dccd85989b0e6588598ab215252ca0b1152349890fa4ccb2a926e93d48c4f8a519a9484c49b14a2ec55893242524cf)
(k 8 22 0x19a348929361d457a52294448bd26a47c6b854813116eb290a4eca911267a563540af1ae55c9c92b2aca09422dc638cd18a3748f9250d72cd23029426c52a765499e5d86a8a9009d5253349c6b96b18e908b518a3748f9251669192200eab883aa6a929292a650cb5a3e52c9d92b1366e89298a1ae0792dc26c4c5254a53314a4ec5699e2b224a0e63488913522c539334c426a2bd3328229c9688924a9384d4af4ec6b9aa1ba24e116504959432b22d444a6212548c958ad4d4d52ecb104c42524c49f2569292128d231362ac66898849c5254117b0a0a925bcb3953262938bb0552825256b13d57cab05ad512825595f5e52116a5742f6558348ab06247c4989f1424d86696e92a466a97215948c27e2749895350c3152324a568629464dc948559432e46685699e2dcc3)))))
(br 99
(k 1 0 0x0)
(br 112
(br 105
(k 8 24 0x26696849c5d8b74b48f09ca6a9495f2ae51449c9aa9e1292c293a8e0a3a5e5e85ea5617a68856a424d53d043a5205684f559514b094b2a22dd2f2ae23d8526651c60a560bb515492424d525163054a765340e6978b52fa9089797a0f64998f12723c4849796e276c18a28a6a5e5f4a4abe276a3a4a4a44bc5142d481186a486352f2b44bd2928e9682252f4ac4f4d147c2c42bcd135c256478d12424d46099a0b12529a848a9211621c47c5ea5225247d2f09292951c8fabe9589282c9491264a86595a1254a4bd0bd2cc2aa95a3e5b8c33544d44952b0c153c3552929a4ec2141572cd3b494458a094f1574ed2b09594f1164293b1665c4968be0a521c514970a529c9f0c11423356d09f16e3046a93d52425a438ad14925cbb4bccf)
(br 96
(br 148
(k 5 19 0x4880525da9256d2d15a50c9c98a2e48f8978970ad2e56d1395e49f8568c512a9ea4253495925)
(br 143
(k 4 12 0x12e0deabada24c9e8cd055aae9292716e2d46a947)
(k 8 18 0x95224ac84b5252fe9c8b7314378ab0b118a4f9331524c4a48b3126055cbb5b52d08935c66844856a4a2c6468564b2885132469392ae2725055d51456c7d14924a668ad8a0b0a145524b195d2b2b597b14f59c565252ca9698a13915c4e4b88c92564982ecc527c1dcb724a2ac27262a462b4a69414f5210c919a1321cc2ec890528732ed491490cc2c49512529221851d412aeb68ee05da4a524771362e44a8ad48c1763989981ccab2d628297a8e25635cb70b754c40aca0e65a4a2933242535430a1ac651435d8129e5cc9093114c2b42a6929764cc9592f08935d5700ee5144d1165d8b955c4a8ad48c8505b05b55c9996f27a524af92104fa8267cc59310b757ca78c9a42b289985b306a3827c9094f505530b75342ec90a463249318d1625946b8cf8d714729e55c97ada1ae908be097976528b704993e6292352452429250d632ca515474942dc5695712e48c6b9729683b89732ccf)))
(br 148
(k 1 0 0x0)
(br 90
(k 5 13 0x25e0bb1b44b87b2b45b84094609347c6293328e9280bd1b51f24a1eca3926479613346a8b9)
(br 102
(br 103
(k 8 17 0x6752499a6aa986927630c2925d8428a127655c14c21a5a30c991331e430c67096a665b8998a712a4ec9695a978b19aa0ab099a5e24d3f51c3c8b70894b5410b7039a5a16e4d9790631e4648c34bc186a98ce0f2a08a0ac6b783d84cc9b0ce14c14ca195625c14c5b0c6978730992ec3249309f90a24c338428f6282092508932424c8448c95d41dc54ca1a5e96a4a2c625a29d2f049932143265594955709da5a25a4992508619354c670b690a10c4a98726c29c19c95292ba96e35565)
(k 8 22 0x5b9314846a815a4aa42584a4a6a17a16b4fcd530c2dc6a86a97a585531530539aa61aaa09f8c3484ad50496812a2ad531632dd2149429a2ac5e9391862dd211b41564ec5b8890e64a8ee28a5549291f0a74b4a0821cd516e2c65ecab24e2a69292d2c209f9866a97525a4951f11e9a85e8ee1b54705b9395346a9352624b52b09aa4226a2ae92aa62a65b92d28e4085149797a5846a89da3e2043fa6606d2ac978892661eca9032d652acd1125096902a998a0a982955b11e28d2d2fa5bd2123e25e558978c52bc2a87920499947256344bb))
(k 1 0 0x0))))))
(k 1 0 0x0)))))))))))),
(br 118
(br 112
(br 103
(k 6 15 0x4cc94aaa4dc988569550ca979852ca55c528c524a2fca2899821497055a469f9331691b2328bca4a294ad1455c458c9f0ba85baca9985d52f50ca292512f4fc26c97a6e0ca9497632521)
(br 101
(k 6 12 0x25e24658d3d07d4c4d90ad1944492d18a494a284b825d2f2b4352644ad4dc449230895e425c9ba9223e346918d6a7627d3d14b17615e278a331521)
(br 144
(k 8 21 0x1022744694104ed4524abb9652de5aca09591ec479370de041ade448a0a8a5e4b686484ac8f26ea097d4949e93114d2ca09b514e92f22ca5156d16623c9e93124a9d96e08f214938599313649b92d23e514578b72ac2dc9d8e94a4292494a28712564dc9cabe3a49f072a9a4e4529451d2918214528b54dd2f1ba04b88d1942cca193e28652a8a09f097a8a50c4f9764e452a920e4292a29121e4374514792724f4b2af2408990b3056a4ab18b1a8648d3714523e4b4bfa5228cc5)
(k 8 34 0x39452416e25c518c5334e911e3745c82865b99a9294b1b296896a7e28e12526c7494b4b46c8e527e27d370e926e4946e8ad17227d3325e29a12d3354917e52c9993f1b2394ae95125e27d2b0bb26e9382aa749852c21532dd25062a5aa499a5944f92f24e39545089013ca984d8a92564b4bb14316c4592f2dca289727e49c8f26e4ed250e6374568b913e28c5fa821490a28ca314e93346c88f0c526692873062a4a9b8dd15a26e9389f1725782049288f3347293724e4cc97a72102314568b926e16c4786b0a0933192928e90bd2745c88b272394b714e0570891491494b5251949c8e518a5b88113a418730f627d1f1562cc9e9232621ca47c9f92d0e52fc9184f89ea462ac428a536529))))
(br 114
(br 102
(k 5 12 0x13328e54c13692a4694824a91a524dc9a95b2864cd491422e4b3)
(br 100
(k 6 12 0x15e5092308917e94956286678918a383d85785710ea58732244f47d4a42f43e9212ac5096609708f2ac7d0ab13e54ca113b33cbb)
(k 8 24 0x14a32c4ad4515e0cb4953b1762cc1631f46c9392a6658bb16612708326ca79962a48f86a9b22ec95942345410bb090a8247c659550b31965549128447c9095529569057a8250c99855a620d5284a993525e4cc8f929262196aa8a09769dabe2e42ec09b1ec1ec4195e26237825d4121d3b0ac9290d14eca511a2652f32c2ec9f1be31c0972ec548659369d9532866784c4cb2cc2a66594f28a19615332c1654149c57867a62584ab96b26a1365acb08af282495291aa37d3b0b9a82908659664ac5d8b92ad3702bc58c8717a6594149c52ca1a622628f93d26a4845282765099647c9e9352424d8a31212cc9992b1725a80235312ad4b2b653ca2a6e659631462eca183649b14a04952c9094524e5cca185299e65a762cc9985d9214ac5c97e26e4ec2e52928a48431418a57a6226c528b91664a4ab0a09566a8d11be31d23)))
(br 102
(br 93
(br 148
(k 8 18 0x95823d6118a28c284b0862ad628d330af8c52aa95aae34c9f12b4e44ad3d0c50a3194a085ac65142a38508f616b284284bf3365649b8c50a14cc2854754d250999611754b426caf29615e9c8a7aae4f8e32e4147584b98852722f53324a4f453ca11c6378998525594949696e01a54113d5dc4696e9584b28e2563d86f1254cc5c8a11f413508a5aca4879284524998b32e47b1534e53b07b31227c1ecaf25612e1429b95754c29e9b8be0a120ca527613e5b9b62921412fc1952d514295750bf4dc3e85509f2924ec75141142194968a52142bca48a289b13a528b92e225a50aaa14a5b8ba94f324e9)
(k 8 22 0x4ec749471a24cc6289d09d4d4a083153928e49c5094126a4789d9355143240760765b992192a19652b24e48f027d392c2284ac91e53427c4e4a28c919431a8239d2b09c96e39c9d1394dc6882bc2f559534db494192192a093e4d43887d276344749022725c81ec54c6991e4dca110227411ea096e2823e95507d4f4504505614ec234a39723142e4e709a8f626e6293d1a62c227ce713d2dc5e8aca4a9c8698a6a6628c284518a520c4ecb31726d8ac88134426ca4813ea284baaa4d8452042053708129a5f83294212e2049b93a13a3a84d84090a284c909d17a5b9d29684194308f4ac23cdb1663a40ca929920b71b6418ae1a23a49eafa2de314810468c91ec534688a39424f895a7a29423cdb16e204274e91ceb089c8345390a150d3b09d36c0775349f27a648418db15c494629021362fc649d218a3a4564a119236d4951414307f34c7b2ae5082fca53a45b8c524a2766da6e908e3))
(br 113
(k 1 0 0x0)
(br 109
(br 148
(k 7 17 0x5b4528ba826c9709748c578d3166cd832aaa2aa336508b91334954f12d2aad68f62ea0b95d4928b31a6cd8c5114a2855549041a9228c4794a142928969492d256d4512d136284a90a928a228a28da05223e958aaa925c43c923152cc8a2a421455d415250a4a152aa87525ad693e4ec1529687923e23e369491252ea5e84485554726e53c5b9361525c9615a40da5547b1451145cd251252f41fc6f897294a154c2dcd5)
(k 8 21 0x20c54c6f11a4d933246136438548b725c698a309b26e1365b897125224b313e08fa6e4cc4dd5311f4944ed5908716e2a64e88d0c6a383926c2a52309b2246989f09b2bc571391252665a545145484136a2a3e13914a2c84911227c285455345542848fa8a34c57a7629a62c50847c9b54d37121272918ca23e27a9b92d34426e9c925166628a29532aa47c54d391634dcb596d2b24940a14954725a998a99331334e49093d05ea665a4b1a4aa68418a32a629aa296308a6e46e43911a1a45883bab29580d8163225215946323e4b456c5312d54c4b53310616624247d612562c299a7216669a7629227a3489f96f2d254d650654e44e55518a2c6ba89d9494b45b4b4a4a9191e2e6048c3c8a6548ea96825a55c8d554c294d4f44b5750754ac5084b43c8ea2843295547c6297216648cd5))
(br 105
(k 7 16 0x16209d9365093d21c4ecb34dc584524b09552ee4dd3b05bd651124e53b1ec25aa3abe4786f13d292a98a98a98ca25a21426ca50a55542f52b0454d48f028c8f1d426c851650a9acaa492b1942a6428754dc28e329424493e112214485373a427c9a85853b13e50a5213b10e50c99ac254c4f87b2b6738958aa93d4a4c5)
(br 89
(br 145
(k 8 18 0x2142e561504a29391aa5b4aa89ca6a284628a5822a8e29c504504bb89caa6a59022d25244916d5ec52cc9054936514648a29494e48f09b2746aa4a0468c95145853b065274a094732a5f49694d0328bea7253489282275655242b64ed4503293b5145842c29da8a479122c29a8a298a9e8b089f2852115518a514275473a423e52456c9f0f629c2bc4690e24ac5a8a1251942963d8df284b9828e40a92468ad95e4b54f11f292bd8a28a11224b45789f0b919ca793609b5846f8e94ec2829e80c2229369293b12d28aa497a0f60b652d4714b29c7499235529)
(k 8 25 0x4a4524215290afa7a4a54508f4b46a91229238813e949852144b4490a48a4a5a328a904b93e1ec4d94710e2f48127e4e41a44f9414842453b26ea28468ad88527624446a5ab2815b1952d11a4ec811520ca2485555425c3f88d1364840f6968852964f857d4f26e554b70694a49d3a45145152910e4dcaa8329374b46a9421491943a89da8a5c81eca4a764853503293e0a4a8a44a522851f0a4a526285b85baf606b27c4094f1aaa585b8f692850c5845c9374f54112d4d4a39250a0a9263cc1852c4d93715b555530a5aa62a64da4a296c193e21c2e421c9b14626ea585196ea381bea496e9d8c54a44945e86452551c6293d29256c8f93b4e533))
(br 111
(k 1 0 0x0)
(br 81
(k 8 21 0x4f8a0a4216c9c8b91364cd4925a28493813e3152914a106a28b93a44a539074a8a4a5212bc20d1f12d50c1f4e726a1392fc5495924221d2508f12712717156c6054b2bd292ca3449c8e90a111e2e49381ed292fca3893ab6a48688c50a52b610ea28c513aa49430628a12bc2fd2913ac78ad8af13a23d734842851f17a081344479ce02048d0722d8bd29e5789707649c3a47b0bb8964d41f8af1ac504e74b417e2e46714705c2e43f14707e57d672ee0b92bd270de21c9b48c2c46a8908919494e4479ce4a44d89c857a52354a09212fca706b04f5291a2315452aa252a48ca292554b912d2746a94324a4d4b70949391a49085b16e55c3b91f17a28448ca724e21d2b)
(br 115
(k 1 0 0x0)
(br 83
(k 4 9 0x2dc6513a58c958832460ca578b9)
(br 77
(k 8 21 0x4ec44852d494a41d222a5a2e46893d2721d24e49ba6608a9a874894874a421d2a48a49724e4c58ca3443445ca6a28a3449e9395d4b70aa0632d64f46511e4dca4aca25219228a968a2a521fce926e23c129524890b227432844a4213a1129492128aa6890ac21c4b70b74cc0ca4f87b2846890a05248d2dc5087f13a9494517a27c515275542663294a1531944792912929223e4b4a6af628e2741f5295e46888fa424dc2a64d41c561324ac94126eb196e4e42dd3310621d2514507490a4e93d0852042a89094a5541293a5452ca294aa8aa94232896a6a49c194948b74949b82bc652e4bf09d09d1293244b89914a508508ca2045c89489a1454a49688f147147194478ce5dc4b9391725782b86f2aa2e44fa4e0e9214548b925243a4612512e344b717248d2b)
(k 6 14 0x194a11495543e85b28a13e5c8c54a40f6948194508f610211c2054f4a45944a48112c53c418d610a9189d2949c8a49572c615b29ea49574a49f2fc2840caad93b0652845797e2752d04b9592aa2946514b4a4b7)))))))))))
(br 100
(br 111
(k 1 0 0x0)
(br 108
(k 8 20 0x2d215a4844a54913b30a989534d46e8e70ab2a649d410e755c30a429315f44a4a48a0a42292958dd5d42829a87395a2ccb503e95950c3495106919e5681cc67a86564a393b5244a5531ba39c29294a822562fcc28b528298aaa1ba5249f95323e1495b41d4ad4a44a5412620a10ea4c5292a253c5a8dd15a5055504a4a14cc5a94f2b2224569312aa58c9f9410ab2a251d214d473ac217634c4d95104d8cf555294bc21cd509b1aa274d58730d662cb584583316f2fc57c7712e2c4ab0d517e2745592f0b325caba761aa318308f617e2ac3d94e2aea985587d2ec57c418433061ec3a8398850bd2644882b942122188afa6a9484d91f10e12e398a71765589781cd4b17757c4b8a99290c44eca59124d8af93b2525593a09d4ccd52dc4bcaf99e39d25)
(br 106
(k 1 0 0x0)
(br 144
(k 8 18 0x5d8b7a7649c49d451a614734cb084da4a8f88f8ea2c2b98508b9a8a24667aea1365a80ea50a7619429cad27a2dc15692a3e7192d15e2620ab16e92961142718ac93e22449c7189f24aba8b555c29c5d8b6942504918d30ab47ca188915e4b498a6a28258436869045a9626c1f52712e15e24e56897122c48550891b5450971662ec3d8ea274157504a493b1cc488c48ca2cc4b4ab2d40890d640a6a46859caf13523e4b8b724e2d59b14b17611a348550cabb9d20a295e4ac3b81ecab252448a113a7481cc9b0fa1d23d93111e5d8a296d1665683ea7a27c5f82c96e5842dc8fa4a428dd)
(k 8 20 0x14526a4c49e82623b942050ac2aa8b121c28a3ea7a12e56a760bd4c4aa850a7625ca193d57c2cd5711f10a09b4a43488fa8a4d4ad17a10a96808aaa9614a4478a0935157515472842aea38aba525845ead64f85b49daae2f4428568a3aae9e88fac226a1454a49392b51ca106d14762d310a709e94e3e8e314312b55ca105723e56847ca123d5f12913d2aa24e3eaae28ab093507d14298ad6558998505334ec9399e13b0c6902564a6ac29694705d38c1d42cca6a5a276a194713e28ea084fa66a28c782cd335ec96a7a26614ea2a6a15a939ce059a7a4c42cd2d1364089d898a9a1ecac873a8210a5057525a4781b4a14d40f69d8e728e58cc39571576ec64c4f8cf5ac27cab88719e39d7b25617f6949e8ad07315c5d8c990223e67952a28328851452b5294bcd327e4946e8e9)))))
(br 147
(br 109
(k 1 0 0x0)
(br 105
(br 67
(k 7 20 0x20c6e93109b33c738559550ab2aa9e8948834c46ea8e2b613699977296262b59371ba39c52cab27c2de4f88b276036a7ab79561ce2aa4fa6e156b88a314e20c5bc55a8e14a142504d897127aaa8c54a4244e309e8e32ad2b07731d4305187b27c3593b1222e64188b0a54a463a5e2924dc2dea189b16b276958b7a660fcb51332823743e97a12b2ce4bdc3266518979ce9c827d373a42ac2c53b25e314cb)
(br 116
(k 6 12 0x15c9b04d93327a52824ade4b8a7146043256b78509212ec52ca727a4f8329620a72142a8751121762b5351621b2214a5204524c7)
(br 151
(k 7 18 0x4dafe2fea586b11632c9d898a722d656ca594f18a32c9893b286b18a695928e56ca78c526252ca18d92ec19e1c48329a314ad8dd1ce5cc262b19671762e6a7a6a56417614e2ed7966ca689f162a48ada5a25a2b4489652664c4628be9ba39d3914d2e64b54354c05690a1b29e87566c6e9763145d5474a44c4c7)
(br 95
(k 6 18 0x67252234b29410c60f64a4408b5ade56c28618a45a5252d470692ec658949364ac9f04ca864ac9ea762762149aa6e26e14351c9f294314e30ad2c46381495a54d242999372722aa55c469394ec4e57308b38ccf)
(br 144
(k 7 15 0xc528eae9312da1ce7193d13d4a41569e89da9238c679311baa6847d470a738c51ca596b2765587385aa8e5b5a926e14e33c4ecab28e0cc5882e82ea6e5f43129b8824f87194619e4d8558cf1ad630d908f39ca3867a3eb8aae2ca47c9499615651d2b)
(k 8 22 0x56899ade15a9b85d4ad4a41364f906156102569124e427c5aa8627627627248a5233ca718a14e71844838a8e0971225586714729c128488de14e32c6d1312d426d3352c32c284bb27220c479ce33c6b1370890a715a2e95627ca495314237462ab22760d64eccf14a27d670b510229c5285a97a15a1962248128e3149f03147b1dc968bd23e1bac58a70d656c314cb1369484684593e47847a5638c638184a50a1a8e5f42822346154c628fa0a998353454d631f45293d11a38c0ee3e95317a22847cadaaa51c32ca52c6a58ea2a60752a63e8c509622871ac64f52b13e08a4f4569221c4ab1350a123e13e5e97d53447d3933c0251dc479564d4998e30e34f4639ce518aa84088f88f88127cad09b19698aa64f4a38e318e14e2aa2aa47ca993907d4d55707d534ad26232c4c4a18368c706f2447d11f27c8909b15a38956314b1))))))
(k 8 32 0x4894731c32cbf0f625c578a315628431d5552c41865a561c68f943266738cf27648c4f93918a2ec2ca09b0a5136a389f28ccf05692932d7114d2ac1ce65ad6292bf865a5e4e457a462ec17d3467384c9622343e8891422b4928b532c19667a6e22c39cbb0bb4ec57a86156a082245d9631426587528e27c418a715a26d4b0a510e9989198e47c50cc514714318e558bb23e4ed2b07398a71a422522ac4d9ba3a46a86a85942e55548c5a86511210651cad32c5353523e1231965f86592926a4d89ba822952113725e9282c45702c996359471234848f95609b48c949691725549594e0559421ec4092f13e4a52126a5a45f89b122554bb1392462d42fccb176678dd1ce6c8df)))
(br 92
(k 8 26 0x12f5549a8971422be9d89a865aaa1562943d9394ec678d548c33cb502fc6a8a548d2916a58d2b05a85a90e27ca5818a52658a71662ec344971552fca4868a5e284999355642949594114b262558558a51d421c6504f91a12e5f8989361ec53857c9728c558b348c5081663a9964acb51aa4cc9aa9e39cd91ba0508ac89c89c956aa85dcab256ba96e12e9a8cf4a4d916a48cb18e71ba4cc9da3e4b4a285f832c754bc17e6593256460c9495f2ea5ac9795a47c234d92724ac38cb728e4c425a4c9a208f949252919321664694715a6e8cf1d2638df)
(br 87
(br 111
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(k 8 25 0x994b52103e8c50b725a5fc5bc2fcaba7631ca5a860f84ec282b792d5cc9fad2419832c608920c5289128c144265612829ea4255937050d392fc5185654704f0c520d2d0ea27c314bb27216f2441ccbb10a1564191e14750cbf18e90855a6e122a0a62026abc850a522a52d055a964e48d1651629ba3e26a4b4b35144dd3b29e58c4b8bf36c6e828c1f44895626c2b54b3745a8830dd2aa055a7226cb89ba2b56f14a4fcbf16227a34453ca596127214a52c51c87272689672ac408a3a5214336d3f26e314638dd4844e49b8d12c231c6eac608f8ab52cc718a2cd450a38b78a534e1e4594ab12e4d48f25226a5953736c36d4b05848f594a59369da4604697e6e892a462945b8b110e2d44181422dcd12824789b18e204949371669094f13136c2cd450509b68fa6614b17e485232a651c5b8ab27611e6d9631425648f9c6145484e90998a31c66394317648ce71aa1252acbe9231c6594628b528a31ccb)))
(br 152
(br 111
(k 1 0 0x0)
(br 108
(br 77
(k 8 19 0x1561222ad291295a42722728f9564ec9789f17692858c4fa3e51c5d8a325624aa094201cc832aca393952c11a9b94223c4ec09e469425d89d16631d211371421560a310e5b9424e51f054cb72724bd1f4949d8e95544a43985993a2844f83b94629c55a461374842c8b32d44bcdd12b30a1f44843e9854ec27d1f07d2ca4d49499b2922d52f13b5bcd312b10604dc6514e4196226494853a56918bb12f1671292ec6712f55c958a71bc0b14e46718e4a42c90e14d1cc9484952312554c948ae4f82c8a9aae32cab1372dcbf)
(br 72
(k 7 20 0x1a232c13b52c892c22c414ea996511e3288fa8218e6892b16917a1944e86894a2a632c74a6e418a08d12523684d5251a24c832aaa5586891a1562c62ec59a826e4b892b08f9564dd2928406725cb314229c4682cd251625587d19e9184393525e59452894a5647c588e934c6e8e7)
(br 82
(k 5 15 0x50824a484a12ca4f4b711e5585092b1d2698418a126e688614b695529a495372ec34ccb16a26e918e7)
(br 153
(k 2 2 0xa7887)
(br 65
(k 5 14 0xd34ac9488d14228c5f89d1562d44dc73a424948f923)
(br 219
(k 6 18 0xbe0574dc538c711a28c690cf11a3985e8b116e3e839c2b93e33c5b87b0fa31ca48a1146208698cb166494958c72722ec991a73165f4b796116e3686e8e723c52c978c72aa51c9f9392464948713a12b28529)
(k 8 23 0x3493b1ba2849906912c0e719c508a351c31c5ba562ca4a4bb24a4e43a8fa0b71f4518be02249f1d22c4d319628c690e719e2dc7d06917c3a85ea72c583169092924a4f8c58e74ac4bc74879256b18958991f44bc4c8aaa7a52cac8e90f228d472721d47306d034ac6242b892924a4f87d2aa4e43a8948c71ce95867c3393e1d43e8e70995549c85608b2d62ac9f2aa4e4658ae07a1b4948992ec17c3986d10a2b24487d13a264518aa13e33c5e8b714629c558a10dd16a2845f8e62744784c912132258348e716e3686e962154554738fa564948820d31212ecb18cb1463485d96d29a654cd8752e258cc28fa55419e348990fa2f8958e64e58b7342641ce4fa464a44a5552c64fc26494a8e1d48f98b24a4e487)))))))
(br 105
(br 143
(k 8 22 0x9b09f62c05097a2649f16a6044d1714a42c4a508b2ac0e6a3aaa1227385194720c51d2f52c2962ac9b2ee4bc2c2a5b169c82e2afa9632ea392f1471454bc5595b4e4bbaf625e51c28a4bcc296f2aaa58a312f302294aaac223c9f15f2ac4bce758c32c2b626c6751c738ab1572c21569e8b18b14bc1ac559420c525caa94728c9114b1061ec2f89e9961321122f8ab18a588628cb1122484d81f88914e374628ba32c3315b29632ca304d929134cb9424faa6106594b78ab2c253417452d4d51c48571064d3d15632c5d55452d394ec1772c69e8a705f4bca3825c5f27da929612d27d9312908f2ac8b12f3144bc13ea58e623c5194214728ab0a422c24e497a76958604a2839aaaa6846a72314db)
(k 8 22 0x2526045297e59c658bb1372be2ec2ed2d0bf146a394129a26c2f5294cc358a1a7a26e32cb107f15633c538b197651cc193327a27a969294ec4cca68ae93d2c255d434842d626ca31562ec9d8b115d4dc35aa617ead8a492d2ae18e999213a4252aa9692422f4969b616aa582da4d4a2a5213e4088f18ecf95315651c2ae224bea52156588ae98a9e8aa8cb0a310e5087d52c748a594536c28aa593b4842ac2ac9093b23418a5593e1a44ec810e954c234a991e1d263a5a10e27694a82958a496b17a39c489573360ca5d821c832722845f89f1766586593616aa5863ab61632eca5a760d218329ebf98526e0de5da96314ad81a4bb4ec574a6ac62ba525572ca39d211b713250ca9a8e1222f4c694519655d290afaa62be614a5a524d4a28c74ad2f))
(k 7 21 0x559a225a142979432664ac11a274bb34412d2ecd12ac2deb2a462d413ab188126e48c998ab2fc4d4928918ea5985d98a26636ccf18e9084291f25a7484ccbf09b0772c64ccbf14512f29650c99a6e4aca115647c52c9594d4b45bc5593714252d2336c2fcd118e5289689135414a688d517612b31d3339c2644d9960b72ccdd))))
(br 157
(br 111
(k 1 0 0x0)
(br 105
(br 144
(br 39
(k 7 16 0x1470ce5dc4b8a50ee29c738568b14dca29630a11ba524a784685292e12e6784094e14aba8b10ea56874aca11e11e9b8749491bc634cf1ba5d852d632d4294e74bc4dc2cc4d8cf07323c4bca764c2ba9b8a72c60f6a3af615623c6e8a714557ca08a52a453415ca525e4dc294a725232d4b14315673811a294559635142ac89196568558ea4ba3e28a0ca14e438c28ea2d4a10fa1bc4a4514ab2b432ca191f4f4584db1d295935)
(br 75
(k 6 16 0x7384bc9a91a614ba8c51612945595a18a588468c50c5294678ab1625d8738ea1764bc318b12442449790e1625842c52f4ac4acdb)
(br 51
(k 7 20 0x4d829e97a6e4a4a5102244294ad1b623e314b114526e38cb51291625384d91e33c314cb04187a2b4488db2cc15a26c8d14a14a5388f10e32c51cb319e36c73145136374568a111e2cc6787514e314a903516214a4689914220c6847d0e623c17e978c526a4f4479414dc2645888f06c3b8418b151c1d2528751a4314a72ec47ce7)
(k 8 20 0xee23e4aca70a70ae1dc4d8692ec245670912562941dcbb16223d3717139c59c2a49488f20c3a92b15a0ea3b81d4a92ce47ca705497e21c3b8bbb269b89102b88f4dc5397639c20c6d87194e1524785493632c558bb0771ce33c53922db83d85d8b1294629350cb17e1524388f15633c4dcbb0870b4738a767c51455aca38d5d05990e29c7484399e0ba558718c51046d83a8b514e4dc528c526ac98e71cc11f1dd370e325e438b3a6639c23c5358d08f0cb21c67ac610e14a4d832966bd86d8a51662c44904394a3149a8e764c558b56ddcf0dc1369988f15d4bc36d2b0ad8ee0e62b9331c62ac478e712b1d253b422e253d4b07a0cf29ca182b8a91629b8770a74ac738d226e0f4bf8538e615a4f49ba9626e5492b12b1dc73b76ab89b8514a711e4a4ab8871ce1662ec1ec39b1a9ba5e2ca2ed2b0268db52c738a547c7f))))
(br 116
(k 1 0 0x0)
(br 143
(k 7 17 0x5249e84b99e2c673937065c6f25c4088f0f60fabb8cf05299e9b8a71ce56853a5611a27a4d8cf04a52f08d12f2f497116a28c5159554ad16a19e1bca712f39c658ba12e1cea59292de55825c52a5e15a1eca383d8b5224aa90262c2056f04b953554ab0598ca6282ba3faaa25d372c42c2a38770a2a8ea68a3a8659cdb)
(k 8 22 0x29e18a1452c4b095327a568a18a1a5a64d5512d2eca6957043aee55c679591ce54ca093d162b184192d1762b4ab94d2822445d4dc2ec1626296514e33c2c58d2fea2887043ac69e94129a0c514a2f46e97696a5e26ea3896a7210e27a555370bf09caaa4b55915526e4b53d314314439610e32ae18a65aaa23c51d490ab2b46f0c514e97a5612e4b49584ad2f2aa9e84ad3725e3748717e25e588e714e51c4f1732d24dca5858aae17e968aba7a53535032a724f49789b11e534ad94f4cc056b3629cbb0bb33d2f2e221ca393926a5144bc50c23c874f52b050ca121c21d2b2a64e55514f4cc554dd4a44aca595525a4ccdb))))
(br 144
(k 8 26 0xbf14317e9b8b508d48caf8418a10311632de2dc830e652cc192e0508e62b4a588f29e4ba7e04ba9650d2f11e21ca38fe06250c678b722c2864695612d29a9f8b126e919b617e17667a6629c12e15a9b9764f47485591e29c5a94b2466c8256b09b24b42dc928a125e9b84f53704b9254b458d3736ca087b55c4e425cdb0f65ac568b348c1252745dcaba8a12e9b9b629c3d84196ea5811e5b85b9426c895aae48c3e8ad0d92cc3f95625e6789987f2ae504969453a413333c33d374bc4a46325608d1429b96e3a4b99692964b4bb26c4b4958a711652c12d52d2f26c998b309f9b69180d214233ca1a6e29ca524a978b32665d9410bb3a49112f27e504b19331663a51f05593623c294730fe29c48826a9691e5d9a214b36c2ac772e648c9698a39c26ce31231a22444594b1c6658dd)
(k 6 19 0x2dc418bf2aa928495291292b448a4624a9989ba6a4bc5d9b22462ed2b012e599291566c8dd1d238c658db48d3926c24a5b9331765a4ae9572a24fca528a4b48f87f))))
(br 162
(br 111
(k 1 0 0x0)
(br 105
(br 143
(k 8 21 0x1771334e44b0e61622dec1b1626c285b305093e4bcb9a5632c1774bc738cf5eca398b1ec05f50c2594660c50cc3ae6256358a3a7a1ce4ac9eac65bc51cb12ac07b1d49f17a1474f462a5205195a2845344b2525246293e2ad970ab1ac1571cc5a54718a4a44d04f8bd2524d895b3e315974bc5246292f2c42824bcad0c52842ad2b0ad18a26d470ab4f4a51631ba64c5a547554678a192f29a73a96146534479290d6296559470a339c294a4a4233c95ab627a2965045752925658c1361eca30d657d932deab84a4a0aae554a39633b6256c9aea12928c4f0a0aae588b985f0d639cb495f2c619e4f4a493632e17a9596325239d4b4bc27a4b92f09719c639961464a497a9aa98a98b29532ce5dd4d2564e4d689caaa13613650c9f4a4db)
(br 151
(k 7 18 0x2d639cab92d15325a9487392d286525330bd26658c9697613d25a3752926c5244b4a7af65947395714330e55d730bb2f260cb294f58c4b89b28e9089b8b08e94b4cb9490c195f19ea492d060d7919e90b2e2157f2ae26e9c93328e2f4948e752c21c5cca125226e428bd28295861c9718e21ca58c518d4dccb)
(k 8 29 0x27c5e8296555490cb5c5772c64ccdf8bd0bb2ac52d890cb57d372ae15509b98ab897f52ca1a5a33c7386593338c55d4729a504196629390a5aaeaa96d0cb4f4a3a5214319651899a5a1ac58aa656c748db02ad4b2ca6956b0691b65d96925a4a4a09372e62f47388f4d41435dcdf8b11ce33c2ed834dc2b53d2ca4a46d94d26a51ca08e32e656d210b89c1554509912fa36ca79352422c2242a59712d636ca99350770a15546da52ab855821d29284a4ae62e652537025a9636c3188732269c908628a12acb8aca50409721c5198a36c51ce92869689489497e2ac52cb11d236c8513d2f52b)))
(k 7 19 0x3744a52315538c6592b1a23a427c2fc51c558bf12b23e5954d0a5a5e9488f8bf57c4aca591f27e9b9b650428d2313f1766594a05da862ccb18a3246a598a10e718c71a2375210e70568bf48c2825ad3339c4ac911d2354678d115338c6598e1bab18718cb1b6ab8919362ed39)))
(br 167
(k 8 27 0x658d913313625251ca894916651891a821572cd390a0a5256c9c9472ac0ea9c9ce3546784e9c629465865a563a4c70dd2ec21c7f03b8a316260c9e8958748a316c9e9735646d89592d10e39d4b2ac4acb196b2aa25a9c87b1ceb081d29696314255a8e56c4b49aaa64bc17b1952d12d54cb583b2b61ac18d2b1361d214cb092d2acaba6e156a194129a1cc409331330ad1ce37454d6b17956d2f1564dc17a56a5608d2ac224a314e7498e27a7180baa98a52849e9552ae2724bc5849ca5a2ecc513936c51c6d95756c7189685098aa182152f4cc2849994b2721d4d28891ba194598c290a4d4bd0bd2c25b4ab9554ad290a19424ac18a9b92d25239d6114359ca693305690237433ca10cf4dc13e9ba56314a185d92b15a315294bc71a42698df)
(br 82
(br 145
(k 1 0 0x0)
(br 182
(k 3 3 0x25e196908d1)
(br 172
(k 7 20 0xcb16108fa6e0fa9085096121c2ec9593d4a4638948c729237a5e0ad0d628c9ea3e1420872848d07154c2b53d050a8622a565584191f1372b4e70948730b2568a494225225290ac254c284908ad23c9f34c6f8d50e723e718284968508694dcb293d14b32c559a638ca8838c9e9a699852cd3266908df3146d8d11d20bb32d25)
(br 177
(k 7 22 0x121090a6e47cb298a3a42c233d1f26654d3d16926e52c11f6454b16b50c9e9a511eae8b0afa59439d5318e978a48b58e94dc9eaaa6989b85fa5e51c9e8978c54844dd4318e354658d91b638c68a5a0a5aa60d6678871ce51ca197d2de23e9088fa5a23e5dc96956698c7534a88524aa9532966989ba8638c68a821964853f11f15a52c9f9332c231432ce32a2484638df1aa364688db29a95925)
(br 187
(k 7 18 0x9589b94305da6e314ab94b4bc16150ca5a5ea3815d4dc55a42614a19652a6a49d225e5843588725a2fc298e32a6a089b8e90bf14639ca994729a1ac588e92824b5435544bd3d0479462c4484ab0519562c5531968f85f89090e043942b08bea7a31d2f0a354c58428cad2ac28c4392f1f42ae258b129621c9698a27a74a566989b)
(br 192
(k 8 29 0x12d1461a69789ea525bc5d8be5449f8a198e2526c8df05f19e3a46a8d11b63646fa660670e725c5f2521dc538c74ac2563a4730d34fc6f9432520cb12b22c5a55b1062349f8bb1c628c6d8e90f225c37ca10e72d4a18e62525f8a492952ca09554bc32c628d51a236c1ccc71be96839a66d985043152d0c74bc4ac62a522523154734c8f90e056a56949332921422ac5885699e27d1f1d24d815a69a3e5445052b0d3146968509754a42566997e256588791b63a45552f62c4ad25)
(br 47
(k 7 16 0x62c1d2c5a660c6b164849b95527a2825895a8f8b89373524cc870bb09ba924a4ab95328650415cad6352f087057ca317e56b163a52b34c62c54c4d8db25eaa971176136ca9474b40a32acad1490f621d2f09f2ec4857112b156aa865a7a1964bcb885595a3e86399e29627a948e325e0f699894a866286c92b3a423e699cecf9b3)
(k 8 22 0x908ca8738cf256358358bb11628ea589f2563152f14718a33cbf0b292b484e934c3c8a31b626e0672849482924f5531965acad857296278b12b46789b97619e4fa5e2ac13e50a563a49b09f0ad9330c552c658462524b5551371964cc51d2f1292adc71370e74cc2f46293d10a958948f632c4acd087d1d2ad895862a525244a5372820bd4aca3a5e18a65b8ed48a392b2aa2569e8909d24d9a64382844f8ab19e3a44a45c54b26609f5fd2f0c51492be3155d14b5543153d1d29590e0cf2b4588a10f62ad1f34c1964383709636ca98e92d439b3e0a10c7484678d612b31c15a51851a664b413e51a566989626c13e9497e1462084f8e72c43c8db09b2567489590e096978638e34958b))))))))
(br 77
(br 149
(k 8 26 0x14b23e13eb188d28251cd30dd2d4b293516321447dbd0db2c63482b46590a1a6aa8db23e948329632ca9088f8594d34845d8d10a136cb18df62c27a658908dd2d436d1f0b558c29cc58552a24cc25e3297d55cb19375941129e8e917e344658db2c6484850d2d4813e36d1f10225c9a86da526984a4d321c2526994e2c2b1b021422a6379291562fc9a8bb055aaa659331be3444a4db0dd4856d2ee0b5484558bf1374a44dccb0948ad34c8faaa3a4688b29b6ac92318e3545b925)
(br 146
(k 2 2 0x3e8b3)
(br 106
(k 1 0 0x0)
(br 172
(k 6 15 0x27a4e4508dd1be4b4718db5543753306525a3749b85559404ca7a8f8a12925d49493734d2f26a29247c9ba4227a4d49689c9214bc6e93318e32c748df1c636cb5)
(br 187
(k 1 1 0x129)
(br 145
(k 2 3 0x166554c7)
(br 155
(k 8 27 0x16308547c296b18e31b65a929001e2a6979a64846d94b5d48516a1a64cc8705a1a423e0d25ab52c2bb62a62c4b1aaa12158caa8aa5942c64f4968690dd1f46d92121447c2b5632d458d552cae889c807b1568f9a632c6daea08f47c94b0a484850851964cc7194b1943749e8db2d42fcb19331b632c97aaa595c70ad04fac666c375710fa51d8508f96a4a5c5067ac61283511f0dd23e5ab6a0d32144bcb51b6485a505aa3e228b186e96a4cc658e31b63286e96316323e5a84174447c5502c49f19e8f8e31b64bd552cad989092f2c636c8fb3e25e9a85a8e300f54c9985693967c1f5b32ca4d42a9636f413e8f8dd19e25247c5b8c71be344908cb29638d2f0f236c9109f1624bc6e95111f4e434d212c64d4678c719637c688e31b6ca86e8a4a3e3446d92f122c581625a88505f2ad1f10e26a908dd12f58c34d3318e33c6f8cb1a238d6d)
(k 7 17 0x14b15724231cb5a6669860d1f15f4f43294924258d4106da3e9693509e8cf52d291332522d45f88fa8211f14eaa8bf13d2d45506da3e9680cf4f51f34c8526a4e413d55d1f2aa58c9c93525223e19d6730ea58c716ea984a4b08e915a374a0874aaa2d4a482e8ab4f42d52118e21c9a9a6a3827a5242048516533d1f09f2c233d7511f2d44382a68faca2144397d4b451c5aa4214747d2926a272639a65552f))))))))
(br 72
(br 172
(k 7 17 0xb388b2966389485948f2521423749eaaa2d42b4b11b68f832d370874b432d3d3144a53534c2c237447cc534c6d8cb1be38c68a4209ea3e48410e628db4a4719a65f41754a4719a64d4908b718ea58949211a238c6f8db16e32d370db26a484296698bb314a89422be34c90a821294e46f8db1c6344909352ad4302d4b292d5849e856a6a2962b451d3d55425e5090e1426d84384ba6e2c46d98a3a4d34ac6a925)
(br 177
(k 7 22 0x14b1ba33c4194318e28c598bb1c64ccaa92d1b236c7493d23e12f57447d392a62ba6282d52f2a64cd6d0c52a69589793325654c71aca256aa8908479ba5546d8e92561764acc54b42b48f93319e36c4ac8fa5e51c4ac99a429e89092b2aaa084dd214d4d30cb48c6f925)
(br 182
(k 7 17 0x32c10e639c6344b79431aa23e2ae9488fa4223e4ad2f12123e9b9671ce25e0d60d6a0a3e4a44ac97a423a46d8e626e4a42b4518559624bc908cb1b68f84f49b9565545094b162252908b5894896978db4ad7712923e998908569214ac4854b14726a6d9331d2c582be90a565a450c58ade52c9996728e2864ac50d3d4bc7490e69923)
(br 187
(k 7 15 0x1562cc5d8519a232c718db1d24a46c818a43a8618a5886b1463a46d85fd6126e4e4aba5e25a4a4908cb17a9e89092d51c5749683e9352ca2d4505214f44a5550653146d8e94ac32c27d2108f4bcb38a30449294f4aa8ad18a958ae862946a98aa8c52c46da3e698df)
(br 192
(k 5 17 0x15338c659230d22244c86e9b22aac192b162639291b63a49e8df)
(br 197
(k 7 20 0x37412e1cc18a9499752c28d3947c1ccdb09f08f36c62a5618a589a60e634d3f0919461047192b1961cc1cc6b1626381baa093547c59d231394bc94925364296719332864ac558d51ba3449c8d911a4a45b8cf19636c87067a42748df)
(br 207
(k 7 18 0xa316619638caa8db2ae12d950e7364998bb0be0aba862429b84b9552824a53306595a52c4b93d4bc1569493725a26e25d7516a16a908e326a958be0c52fe9e85754b4dc57462a8627ab289492b55450c948a598a0d2aa8854b43147492f4d44bc2852b1baa090e1464842b54b2864f417c67aaa4ac588db47c17c2b5291b62c49a9211d226ea18978965d9a60b34e4739512423545d8cf121344948e31964ac9e8e91b6398df)
(k 8 19 0x47c55a5a344b0b2a4946386e8554a08e312b10a5746a53950dc712b5bcad847a661c75549709eb8e4bd4b34c272e39332a248cad9472866389791f24a6c8df21c15b25a1c6958850aaa564cd2921c52d1f34c32a25ca590e55c9ca4206421c4f0e326648c9a8e9252638949b22ec22c19e9e89590e25623e3594126aba8ad97b06b52c958ca90e978a392b1c69084852b296748959b6698a31950d329c5b8e72ae50cbb27e296639331cc6fb661c632c6d96f2ae28c32a2669c89caaa574ad897a96439a62ec2a6738d31cc4a4929b237c5f))))))))
(br 67
(k 8 23 0x8d1469183d9564dc23e4dce352c52452c9b9c6b684289917a0b651a8615b4bd5910628223e25eaa88f38ca4a66146688929961a2958cf28e3a425e999231ba1ba958c512b38c748d119e36d212ee58c51c9a82b55547c9f93727a4cc9092924a5dcb19b20e72d69b9292be66cbd851d212722aa3d94d2fe28d4b1c62c625231d350a5a6e908555372529c92d50c0c55c5371ce58c909962524dc2c8e929258c9e84f89ba8e9093925aad8908c729638c479294cc32e1b88f1375ac9485ad4927a27a94a8e26e2c2a193d1ce4a55b12d18e9c8bf94713728e3192952c4a4cb4bc4a4db0890b525eaf94703996ab088526a10a9486597526a9e89489f55457c908fa1426d8a48518532ac9a8a4a6e2aa9492f0e332c4dd2d31406e558813a40b1225492aa63a56698df)
(br 62
(br 172
(br 106
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 146
(k 3 6 0x12b32c998dd39c31ce3)
(br 177
(k 6 14 0xa30d3374449211421ba32c6fa920a32acc51a21a674855a7a0cb4bc958c51a2374639ce1564bc6e8b2a424f46386f2346d8b7)
(k 8 25 0x12f6cc62897939282284588b725a6cc4789d1c64dc9ea663669a825e3a9a632e9c8b70752ac418ad27a314748e71a24d46f8cb1b638d1f04b4ab8cb6cc5d9510cb52cb793f1b628c998d91cc2fa560e70e72645b8d11b6398ad0ea4d462a420a595a31c6f8cb1c62aa998be2962ac831554b44bc99865a5a4f475137484bf82f9764e423e699211b229c628c74ac32c6c8df1562347312b36d9f0638c29a66e8ba863a565586eaca0d3374508639d2344650dd5549a8554ab1ba23c688e311a4e46f98a09632c699ce2dc23e39cd32f4484739331c63146c89799637c688e91cc4acdb62c4840b6698b11662ec3483ba72344908991c637c6598a1a67385d8ab8d91a232c508e34ac5688326e1a6738de1ba0d3272484ab314751371ba37c6593f12139c958f61563744ad210dd2ec9e883234364bd0e32dc6d83022aea995636c739a632c718df47c1d4628c74bd77)))))
(br 177
(k 6 19 0x37439d371563a47188d1b6364628968a581d53d15a558519ce4bc32c558de2a6678559628f88fa560b14dc214ab1c662896a6a0468ea5596512d3149a8e3484d31aa494638df)
(br 182
(k 7 21 0x1492a25049e811e558b11392966145686f4bc4bd6519e36cd347c1422ad1f19e4bc658e315a1ba9b8db55426611e9c8ab26e699a527a654c295127e31c6c90a4d40c728255a3e07334d2f063956bb8630f62dc6da562821ba9a8852ca9092907548c6a925)
(br 202
(k 4 10 0x8f9292462722ec748d11b650d210dd4cc6f8d9)
(br 187
(k 8 20 0x28cdd1d4418e3256638bb30236447c4ad3d29650c978c526a1d263825aa9a3e0b147c54d3d50ca58314a08a3941554ab4ac2ad6b176286738e326a4bc638961563149793d26a5f471a4211f19e3993518a31cb58e74dc3741664b91a204548db19e1c65882694212b12d3149b8424d4ab11f26a314ad1530ab4b49a93725620c6d88f99eaa89b97639c5f0a318e29a9791f0da2a6b489791f1b62aa95b2613d4dd2106592b4dca98db2b631d2d0c726e38ca98398a9b024e51f1553157b0db2a64ac908ab1c6ab86e698df)
(k 8 25 0x55a3e04ac6d89e8ba8f8a991f13d28e56c47b02196ab84ca5697b665a490897a6e50cd31461a628c9194b2423a4c70d9aae4a4419692a24e4a585d2423a4519b24cc6f8e63022f8791620d49463a9811d22b4958d49b248428c2569a92f14b4dc9982ad3d16233c56d2f2e24ac6da3e18a39c6d88f1c6908be698df67c48c2fc978b34e4c08ad2563a47185d8dd4842f89c9813640ab4846295519e23e6d93912b242748e64cc4acbf09ca3e518b1023cab47c74864cc52346e858aaa2f447cdb15526a9585599e2f833ca325619e748749622fc4b4db0c74d44ac71a42259a637d8b))))))
(br 57
(br 111
(k 1 0 0x0)
(br 105
(br 177
(k 6 16 0x568678d64dc65a3e27a9584c88b14e23c5088f91a314264e713d27c358cf4bc33cbf0584ad11e4f8ab1ba3144bce719e9082ed2119e748db)
(br 187
(k 7 16 0x1490cb14b4bd370d62524bc2da5694b4dc4bc4bd21584aa8dd18aa18a3a7a1561434bd7b13d564b998b055a861acb9862b169095b47c71855ca58bb2729eaa624233ce911f2a66d82da5552926e4f89095654c2342aa8f93e4853d04ca5e284359532242ac909d20ba5e8c515336d2b)
(k 8 21 0x4dc2b254d3728e2ec9c8e32b615616a908c54ac358a989eada2f69b8b6a964ac628cf090a564fa5e16d4dce90b985cd7b54cb09370c756c4844e5371cea58a5996978e365455cdb6cc1ac2b49589f15632a092a5b261424a495a4215a25c4f4508ad2562341349f1ce9784a52b296908738d615329697897ab62ac65b2a3a8a69b6d985f1168f86384f97ea182fc314949490c54ac748c74bdb30cf156358db052cc98d613c9e8638c98a12646586b19e4ac4fa5ed985f1168f9436044dc57d2b12151c08351d2b3a4718db08fa8e3a46dab627a32c358db256a985a4166bd97d2d21ad536cc54d5f306047a722fc7b5cc26e55cb4b6631c90ab62565d85e9963152f286d486582beb088228e1562e95a1ac44a42090942af97e314678e70949214acdb04b8ab4ac4d5213a58b)))
(k 7 18 0x9ca462b45f88328e564958cb1c63a4132958dd18e9089c92b2425652d13936628caa9471064ac718e93164853304c9ce31c718db302b185192f5dc4cc978a5a3e6542ac8fab251c9b8c096d2b25dc458cb71c47c9793710627c99b3e4ac6052327a484c5963252494d9)))
(br 52
(br 172
(k 8 24 0x27caa84f869a526e84f96a0d30d34a4dd1a24c833e2f8a714638c4c9a662847cd32f4928908d339c34c5d8d919612c6396215f1a13152924247c479470999a66e8e918e13e658d91be344928e304b1a673b1602f4e731c1b94324ac592913a4ddb30c711f12b0a9554235354a4a98b291e2424bc9595f1462aa4d52913554c28c8f1d24f8e711f2f450cc70c51d2589a638d7704b51f1614842c45e88f93e4853734c6f8739960c54bc908dd09f28c6c8df1963448d1c64f4928c758c374b7062a526d8d5)
(br 177
(k 8 26 0xd312f09f19e18c22cbf08f56c5d95334c2fce308c25e6e8d11ac08c08cad9a620c5dace1ce4ac5b8d511f33c639461e418e6996260c25e5949a8cf256698d14842fc18c16c588bf14d484484cf56cc19532d60a33146e8e719e4586e8cf1ac234718812a62f4588e72ecd30dc0a492108d3723e2f4588a32a61ac9586f10239c718cf34d4b03582b64849f4cc41897ad6458e304fad6a195308b10238ca98a319e39d4b2562ecd317c39c5a9550ea204568a111a2aa5949f19e658658b089f2de256a989999e38c639a61669189626e2849f93316e25c5986b2a628c5d89d1b231c678d124647ce91b64942d53d)
(br 187
(k 7 22 0x20c908d90a684f97e256256b5895866314c18cf4bc314a30f6306a98b11c618e484e90dc1d42ec18a5dad225e3592b1460c2ab86296226e47d390dc749211ce2f4b7a8652c52c25e2aa62a525bd430aa89798a94a56296a98959c63a4588c712c12e9b83f92922c4dd3508b4b490867a5e25ead85892f2a68f8979961374bcbb0bf2424bc74a562f8479b6698df)
(br 197
(k 8 24 0x11634c1434a49597e12b19e39ca993323e69b7659c47c4c87517a23ea592319e49494ada14326647cd3246ca80c54a54b19e4cc8f9a632c2fd916042525f8204d34ac9c9911c632cb386e8cf246b6b3e09497e33cd360c4b04f89639c57c8d13233cca93948418a6984e4679a6252aa8e31965f96d1760bf34d2b12b484a38be0d339c5b9231a233cc18370dd2c45f88f9291061ba9c92524227c5d869a56b682ec4f896ca837475106c08d61963c8718cb1766042fa5e0e72aa33cd328c1b29092f25648c9482598e33c8f8d13a44e49a9652b6554a492125a23ca994705f28e959b6096484518bb2664e46f9810be365a9)
(k 7 19 0x1332cc0f61ad6d15a22cc09550c0a5225c5696d2fcd30f22c4748698c70a59331214dc3a55b19e47c658e711f36c15aad8e712e1ac4594b4bcd367c25247c7392d11f36c48537056ab652d2f34d9519f2425d8c08d34e425e2524946c8cb27c4c8db1aacf8c716e958be0be3643756d6a467c4bcd324228cd48c09b22522cc2f93f19f25e638d92560be9092324ab69951be12db3)))))
(k 7 26 0xe32664f49a939063ac652c4f97732c5d847c9083a956b186b1215dcd30cf92b31c2c490aee5bcc58908cb1b64fcc0ac60e367cca9811215dcb798b2c69c838d5931658cca9814b45d8a30dd1aa2ec678db33e99822d1f05189f10233c598bb17e99851a5a5dd4b25217e9b93d1d236c5893524213e9788fb3e4acd305193547c39d3326e2fc9f92b1d24849e92f252494cf9b237c5f)))))))))))))))))))
(br 114
(br 104
(br 115
(k 6 10 0x15e9a94f0dd29c93041a465189399613d5043753549454c09123c751ba5c5352cc19644828c6d4f4c697918a59499)
(br 110
(k 6 17 0x9b31c0b9a6649d4d0a1a46166978a72562ba48c66a662ba9da522842cc95850894aaea192f292a8848c55c5b0da524549272e49d8a10a115463469505250a48adaae2049da4a50d352dc9b8eb)
(k 8 21 0x29a908b925206f26c35ca115e31c518b52944a4508b08b949d25093a9e50c598b952c2d49f2be12760cb98d94dc2841890c54e4348792d24cc549365088f18d32d4109b35ccf0d718e28c5d89595e27c9e8b328652492813d4943e8ad17637c830ca27d5924e1e49b8b52e5230af16632ccd09594314629c9b826cb326e2952719e2ed293a40ea598cb0d612a2b4be8ac94a0ba3a88d09a90a32c650bf94f0a52bd37196399062ae5649093527a24ca187335c1965ec49906409772c610632c2ae4687556423465ac608d08d1fc24906ca8bda7a08520c3a9220ad15e4184a99629c650ac86350c234b315926c26d630ca3e82142148d15ea183e85f4dc3649b196378ab92f35d290aba7a10e2be35c48c9792924d3d15a418651654e42cd252e42bc2bd3712932ccd13d0d74dc928652ba4d44c84dd592043e86b91a0ae668f210a6398610e26a4989096a6a8eb)))
(br 98
(k 8 28 0x4c495a3a559551622d4e9246262046a62558b71621569584f88d23e244588ae31c47a3a23e519452465f84c44ac7497e31d1d23e6e8df11d2ec1624d4a094518e2e52b246738918b74840106a08a14ac9095b2624eca7ae65589b30614d14d4ecab1464e46e93f2424c5632dca18c71410132335571512963352b504ab1414d4b72ee136518a098e0ab5046393e918df05388f23e4f4b729e2fc0ab11e2bcb75052b14650cbb1629282a466a824949c99e0ab2769183e9721366688f9ba18e2ac15698a469a9b61564944c8aaa6221c52cdb23e6584285049e9362544388d12314326c994ec5084e523141285271550469569296a2fc8e9c612311d2dc47c8315e408e703791d0c627c9e923204bb0990bb4944909186307923a5d90239c5713d54c4e44f49c8acaaa1324e5452043e840844976568ada3a908a302ec0dcb720c4d84c9468e86d0832423e972708eb)
(br 108
(br 112
(k 5 21 0x61a4ea09491564f4ac9532864c49b93306f14e27d292562528f94d2764bc27a6b87748c568e7)
(br 91
(k 7 20 0x2761592825f93f2de4ac939291669193104f45f9c6938d51b652d1f02823e94233c2be2d29d8912849b29a1c45597e47c5e81f54b38c5993147402823ea3a2d942256918369364ccd52722945592923e4c4538db2e414e3c84d9d2252598b511a618e7)
(k 8 22 0x4946e8bd1ae38c738cf1b60cf1ae4f49796a4ac8f88fa6613e538992824954304c557474374d71d2494738db0ad1b665a6a1ba2ac719291962466d8cf1411ba6b91a27a15f0da27627616a3a6a91f29a4d4bf2620a51323552336c9486b97a0b6a9a2f4aba3a6e8a71252ac598e919638c9b026cd51722f4958b34746493723e3742be8f8b12466b84f9d22ac98809f3555f4748fa4a32c32caa8870cb324cf1b639d27097062cb90b92cc94a3a324918e74fc4a47493e17248c9c89fa9649c399ae13632c6d98b2961ae2ac648d899639d3f26617239c5f53c17ca5819ce927c6b89b1b632d370cb1561ce9b8bd14b3a43a49b1ae4a4af86b93e37894847529136504b911d29c5e9351663366b874b0a36d1f09f33cc3)))
(br 90
(br 147
(br 117
(k 1 0 0x0)
(br 153
(br 111
(k 1 0 0x0)
(br 12
(k 5 11 0xe32acd51c23246b8cf0cf30c324679961ba354678d71c223a33c46996248db)
(br 87
(k 8 25 0x678cb1723a45f8e716635c6e8c91c21c6374648d71c235461574368913aa484184618dd1c233c6b8618cf2ee6583d61c19235c678e318628a65b0e754e494b70c0aa3246e91d19e35c4d4cb08e9ba30c678d71c60ea154cb5141e80e58cbd82b4cf1ae3746a8c91c23a471aba0d518633c6b8e30c319e6580e58cbd9d512401c648d719e30c1d4cb2c65ec6d0fe1c63544d8cf1ae38468c5999619e32c4d92b1d239c648dd1ae3855d3aa30b560c91ae33c718c308932c072f658c374618cf1ae38c1ec679962a87f0cb1ae35432cc91d238c708c2de9930dd1aa384678d70c319e658648cf19635c708e318636aea1ba32c4d9231c23546b8e3186196196678dd1c235c718d564c4a430ccf1ba48c4d8e31c235c6ab0e19633c6e8e31ae3846aaea0e31aa2e4748e71ae374648e118409abaa88db)
(br 109
(k 1 0 0x0)
(br 21
(k 5 13 0xcb0cb47c738bf0933542ccdd1c232432ccf1ae18639c32cc90de4bc4f8b717e3746a8d70cb33c67)
(br 15
(k 8 16 0x648cf1ba3846b8c30fe12523a3546789b1c235c1dcc304d8fe658c216e38c678bf1c235c2b63398639c26c3084d8fe65b3ea28324618d51ba35c32ccf19d931251c630c38cd51ae33c59c4ed1f26a6585f8cf0ee19e30c7f09b1c62cc61a3e1c2498a10dd2f47389b89b32db75441566e8d519233c6b84c49b26e54c8f996196504738e916e354918bf1c63846e8d718636aea19647c6e8d71aa3242e4e31c21c62fc708e716e474678d709b32d7b0cb1aa39c708c91ae3747f12519e3a48e8d70e30615ecc31ce0c326ccb6f452430c5b8bf47c558508ee24c3746b97a1aa33d3b1ce1365cc55996cf8988cf1d24746b8338ab30c73847ca717a4d4cb6dd5d)
(br 9
(k 5 17 0x1545e8659921bc9789b13e30c718b717e37438cd51ae196284cf0cf23e30c738e31ba354648e11ae3f83d)
(br 168
(k 5 10 0x374598e31921c6618bf1c233c6b85f8b31531663f83f8cf1864ec3b13629e1fc5f92f1dccb)
(br 186
(k 7 20 0x2cc738c91c62dc5f8dd1aa35c32c5099e3386e8d519e35c47c9198639c2344a89b09b1fc2f49107f2cc26c9a8ee658620e92dc598e31ae126618e708f23e2842548d0e72523f99612826ccb1924c4a08a525248c738b71d23545c8bf1c623e6e8e11ae30c6d)
(br 222
(k 5 11 0x2ccdd1c638438cc31253546b89599e28233c538bf23e0ee3f83fb1e1364d5210c31ce2f55307f2cccb)
(br 174
(br 207
(k 7 14 0xcb1ce48c8f8dd1923846a8d70c338c670d51ba3246b8bb9960fe584e10c45942fc598e31863f86b8e31d25e861861ae62fd1f091986a4867a7639c192af8e732c5500387732c2fce116e48c8e8d70c92cc618e90c938c79)
(k 8 21 0x12932c648ab18638c5b8d70cb1ae6786792525648c8f8dd1ae354708c91d211e7187a28248c6a8dd1c2324748d70a138c738fe1ce38c6a8e119235c6e8f204d99633c6a8d71c232433c1c98616639c4d8dd1aa35c708c90f4748619c6338678dd19235c0fe3d88d0c91944d8bd32c4a4b09c21886a94324a59433db90c9134ce98f0d21dc3a4618fe1c633d3b0d71c63a4bd0e926230d1f0c95247383f86487654ce28a717a658aa1ce01c2accf0e3354648d71ba252708f2db832c618e72463a48f8e31aa3246e8d712523a708ce19e374648d714111a2ee2cc7f1366589291d3843107f19e3a48e8d701c8ce48cc31ce0fe15639c3b32c550c91863746b8cf0c31ce2cccb1e5ab))
(k 7 18 0xc919e504738dd1c235c618928e717e2dc718cf1ae0cb33cc30d7186598748cf1aa38c648e11ae12632cc30c31ce3a4948599ba38c6a8c91c235d9f1fd4506a8cb2da2dc738e123a3746b86599e33b2619e3549589b1923846b8dd61c19633c738e11ba35c33cc319dd50648d519e35c618738c919e3746b867986c98cee4963))))))))))))
(br 165
(br 103
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 162
(k 6 19 0x26e50ccb2524c4958b119211f32cc31ce3a44746b8a73845b8e317e1c66a8618e31ae4ec508d516e39c5f85e8c91866592e0ab30c9e92523e3848e86199639c5f8d51ae578dd)
(br 21
(k 5 19 0xb338c4d8a114e2b45c8b723e186708e717e1862ccd71ba1c66a84d8c91ce30ccb1bebd951)
(k 8 27 0x1863a41d4b393b24a4d4b89962e42c28e96526a534e30e335430cd71ba186186338619c216632cc90cb192478338e725638537033a4a324ab0c32e427e619c61560ce719aa12530c26e278c314a658b09923a42ca659ce2dc30ce317e1c66a82618648c958e91ce384648b71c62fc2acd525c39c748929aa32c6b95e375a50b30e70ce29a6492515330c9b99650c9d92b2462e4748649c627c5b8bf1ba3846a8919ae13d30c738cb1ba35c708d52bc17a4944dce715530ccb1d238c4f8b717e374708d50c335c1313b2463a4618e31ba35c928e10e3354975442f4928c325e48c568659ce27c5c8e91c229c5b8bf1c63746a8619ae1c2186658a717e3545b8e70c335c6e86191f2563a4738e11aa38c648dd69426c618e71c635c708bf0e33546eaea1863a4928e70c3384718c91ba2626aaba4b82cc1d89b23e718e10e91ce648dd0c332c6b95ebd8df)))))
(br 177
(br 109
(k 1 0 0x0)
(br 75
(k 5 15 0x19233c6b92b1ce2dc5f9231d230c474e10e12e42bc5093b38c6e8d5)
(br 111
(k 1 0 0x0)
(br 87
(k 4 9 0x19635c2cce119e136558b91233746a8e3)
(k 8 21 0x1d238c618e10618ae6b8618e119239c8e8b71c61585b9aa2fc6e829c4799623e7092323a4ac718d50ab196648919ba2a8708e70e7324948e924a2e48e8dd1aa1ba5b8bf1c630c6d0cb0e7324718bf0c335c26cd51ba48848cdd0b3324324cb1c61966b84f9861e41d230c658c91aa18671865a3a15aba24435c9892525230c658322484bc9d996494748e716e2fc6e8d50c338c09b32cd725639c748b71c64948e8bf1ba355b1184384648e90cb4948e8929ba3542ac708559922e48e8dd1aad28649c619648c39cc91c6494708d511d375510c31c21d264865a4a4747184d9aa3742ac708c91d22e46196d1c647426cd51bad28618e31aa4948e88e8bd32c6eaea1861ce648b923a38c7092b1aa2566eaa2ea95d0c908f986718d725648c748e10cb39c8e8b717e1366a8dd6c423e658c31c64746a8dd4844f07189330c9188f9c2276658d5256324494dd1fc32ccf)))))
(br 189
(br 109
(k 1 0 0x0)
(br 75
(k 5 13 0x50c738bd23e324cb1ae2e4558498bd0b239c5b8b123e708e30e335447cdd)
(br 111
(k 1 0 0x0)
(br 12
(k 6 20 0x6b8c30b3186648ab1c22fc738e316e1c66a83d0cb1d239c328a716e2fc2b88123a2ac494e11ae2e4718719aa488dd0c333c38c2ccc91ae384678b08e31d2618618c932caf)
(k 8 21 0x39c1bcc319623c558599ba35432c6199e11e718558e91233746a8cf17e35c35ce11c630c6d03d992374678d71c2192384748c31b4718678c32826595e18639c30cb31d22dc5f8409ae2e4558dd1aa15630ccf0c338c670cb1ce0752ccc914e2dc5f85c8cb35c48cdd1aa18632ccf0c338c32c4ecd70cb3246e8d515617e718659ce2dc30c6599e3384989f28e4bcad91f2762dc9192b1d22fc6e8cf1921866b8e70e71861424ecbd32c7f0ac494748cf1721366b8a717e186598649ce186718b708f99635c748b918638c6a8dd0e70a73246b8e917230c718d51bad28708d71364ec7492523e276658e31aa375750ab16625e6189b1962469d8e90c338d5d0c918633c979231d238c5c8d71c23546ea8a1b82ac7399630c718d71c23246a8dd1fc32c2ee6589324aa186b1364ac55891a76384748e32bc61)))))
(br 109
(k 1 0 0x0)
(br 201
(br 9
(br 168
(k 7 19 0xe732c9d92323a38c6b92b1c21c66a8dd0cb33c610e91ce48c8e85699e35c6e8e11aa38caf1251c635c708c31724ac6a8dd0cb33c32ce713c56c659532465ac9d8d71aa384474dd0cb33c970e31861866b93b2561562aa9493b32c32ccf1bad8839cc91d24948e8599ba0fe6a8919ae38c6785c9491966183d0c91d24948e8959ba35432cd71c633c32cc30cb2764746792b24635c6e8d51c63846725d9f0cb19230c718e11721c66a8dd0cb33d21)
(br 186
(k 6 15 0x94a62474929c24ac48d4114138c3749b1d20f626cad84d95661baa252374678d715b0e31dcc31becf8708719aa3249d8dd19e37c3246b8a198624c3254927633c738df1fd2112927654ccb)
(br 144
(k 6 16 0x2cc30ce10b33246a8ab1ba12e4ace30c91ae2fc61864a921c64993b1fc678e71be1c630c6b91f2762dc0f8190e11923549d8dd13c27a618d52763749717e33c738df4fc26ccb)
(br 222
(k 7 19 0x94992504748e31594746185597126a38d2314356c6586b8cb1363a53b7544744988318626c37c738cf2aca18cb0c91865c49a943196598e30c92823a471a56e18648e92824c4a495b09323a3d8c31361be39c679561c2474b319619648d431c629238c988c91d295b62c0830ccb1c6a99a5)
(k 8 18 0x2524d49291d0b73545f88f9ba1866b8cf12b1923847487498638c3f95e09e4a447cdd1c235c2bcc319e18638c6e8e719233c7f0ac1866b9350ab324928dd19e4b8384c3131374928d50c335c2bccf0c938c136618e71d2494718ab1ba33c4f0c319226c748dd24a33c7186b8c94ac976c450c8f99637c47430ce119237413cd50c333c54c9b8ab26a5944d85ea766586a8c91ae33c156a491f30c13c408a9a864a4b2996d88648dd17e1866b86199e39c4eccb07c38c738c91ba2dc678d70e3196618ce19238c6b8e111d3546e89599e4b8df4fda51231062cc958599921bea089b1d223a7183d9432a6554ad85695638c5c8a1936618a189da522acb295332d81)))))
(k 8 17 0x6e8e31c235c678b58bd12666cc309b2824ec5e9961ce30c708dd1aa32430ccf1c6338739231c23a4958e31921962ccd71ba3f89589311f32c4d8ab12b4ec475231d230c30ce30cb1ba324748e319e30c6d0e91c6374709231aa4746b8cf186338718dd1c235c6784d98628665b0ed28948c31aa494678d70499863746a86199e278649c6166384748499862567192e2523546b92519e30c670e11aa374678c90c335c7f13b32d750e126a1866b93b1561c66a92511f32c32ccf04f2a635c718c30e335430ccf0d519233c618a9996578658cf186b385b4c91ae1f45693d23a33c618ceb786793e37432c6185891f3846a8a49924ac32c9599e186718dd60432c618e116d3246a8e3256196678dd545b10cb15648c708b31921aa718599ae37432ccf1861c63246e8cf11f30c738cb61d21))
(k 8 21 0x2ac9189311d38c324b31363a428e5056b30c4948e8e11ba35c678c35bdd50e31ba324678c30e323a2fc6b87195330c9d8dd19e37c354648dd1ae33c26cc31ce1ae9d8fe1c61c6618b727639c5f8dd19e37c7961d210718dd19233c618718e10e330c648dd0af33c6f8ad86795626c618e30ab136c788f91d4ac38c6baca39c35d3b1fc38c618c927639c6e8cf1be3cb0e90b6206f8dd1ae33c5948e9c690b0e30dbd0ac8919664ac5585999226c7488e9c62a62bc5589330dd50c91c61c69196b0d64ec5c4e11363a42ac54d1f27a61b620e33242cc619ae3549d8dd0c333c6f84489b15630c38491af24ec47464a56186718618d559447467a521aa3253d1623f86e8c919e39c718c30f43746a8c919e38c618ce90aea12919223ea088e9c626c74848c6b1c626c55986d8b0211d252324a088e9c626c7485e8ab12661b62ae8918a18e330c9d92b1d22fc738cf0e73246ea8a23e4d4cb))))))))
(br 111
(k 1 0 0x0)
(br 75
(br 144
(k 5 13 0x1251d2196678c317239c4acd714d1d230d230c338c6a8db12f23a708dd)
(br 159
(k 8 21 0x24a2fc494978950e326c5c9863742cc619ae1866786193b13123a39d2f0c91869b99617e3746b8e719e30c26c619961ae324678c309b18647ccb0c3385ab5bc3a432cc31ae39c918498691ce4dc9d91f38430c4d9c61c66a8dd0cb18667b26186204558a715a2e45f8e71c635c5b8e111d35430c2f52523a4ac918b717e3a4474e31ce35c708959aae18dd2ba0cb30c5b8619c63a45f8e71ae4ac708959aa3758d11d1864a45692b2463a4474e31ce2fc6b8d51c23756919ea58db)
(br 162
(br 110
(k 1 0 0x0)
(br 165
(k 5 18 0x6492513630c494a19c6354508a715a2e4748bf1ce1c65b8e10c335c678db)
(br 183
(k 7 14 0x26c649c635c678c30a191f0ec32446a764bc14c7732c6d88f9251492a28e929384324738e309333c6a8d71c22dc618db0e123a3546b8c312b33c718db28c670e31aa33c618a185e9366586b8cf4ac6d88619e32c6a8d71c22dc4d8c30c338c6d8718ab1662dc6d89b4ac61)
(k 8 28 0x659863a430ce30c933c6b8d512923a494e11b603d88a1ac9d92f54c09ccb23e23e32c3b0d716407c6492a2464bc4bc5923e158bd31e1ae3189d92f23e25ea9b462ce2ac738ee196354a98c90c918c678e31544ec6192327c32cb325636c39c6a8e10b31aa6b8cf19636c5b61c4a4648e90c338c246719aa0b350ccb1b611a4a4a68ad095474e16ac32430cd71c635430c5b9c219230ccf1b6bd8948c31922b4738e917e4bc6b8618c948c708cf1aa1361726a9c636c3249a8919ae3546da56252494738cf18623e6249799626c5b8649c61566a8db13123a0e494925385ab6dc38c30cd7192186678cb1b61c233c648d51b725e658db28c24a718cf186324658db12324a70b560e330c678cb1921c66a8db12525e4ec9b93125270b3e2462b6504cb1c23a46a8c91b619236c949c6bd8748928c31ce658cf16e354648db12326e4a4e158d5d))))
(k 7 22 0x9d9252f4478ab23a19664847cc338c748bf1ce35c678dd1aa23a3244a8a991f192618a114e4ac918b715a39c748bf17212330c8f94316e234a783b0d626c9593b38c4d4dd0ab3546b8cf52c6d89e92f2621868f897a524dca19230c3494e1))))
(br 165
(br 39
(k 6 27 0x951362bc8e9c63844387093e2ac38d2511225e494ad11e284538a991f11e4ec9b8ab0c3324a189b32c5c8619d23ac32ce716e2fc4942fc4d883474759aa1c20bfa46949863acd70eb3746d8cf)
(br 21
(k 8 24 0x8e8a51920e2738d51c630c4f830cc925648c508ad172186928b31c63544f8619c2192738bf16c6e847cc335c17a658c31ae38432ce708f38c5b8618e317e39c30ccb0c31ba3182acc91ae32c4bcc30e11863746376c5b86a8d718627c5f8e716e374550d71d23846a85c9c639c5f8b71bac0b1a13627c9792b2462e4538b717e3a4718dd1c23546b891986b4826ccb1ce30c4f8bf1ba3546ba6619647c738b314f30c978bf1c227c6a8619ae2dc6ea8a33848c8e95632438c4a8ad30c708dd1ae1866595e36c678eb)
(br 48
(k 8 19 0xb313630c5b8e313e3545f8dd1ae36c6781c4b303baf66189f17e3746a8d71b61ae2fce112323e3846196e23a3746a8d719636d570b70c332c6e8d51b635c35ce14cc30c718d517e3746b8db0db13630ccb514678b619639c6a8d719e36c2fce109f9966186a83b98635c678db1a11061928f996bd86a8c31ae33c658db55c32c6a8e319e35c2fc6589f1ae33c598aa13e33cb28a7996618db0bf385331430c3324748e11ce2e45f8e31aa3746b8db19ea288f96e33864931186186234cb1aa33c6b85b4c338c6d8619c2578eb)
(k 8 26 0xbd0cb324748d51c63846e8d70e313e35cc31b633c354658b31ae33c30ce30dd1ae33c658c31b46d8e12bc12f3845993730c32cc91d21867189a9aa29c27cbf1ce37430cd71b612947438cc32dc38c598ab14e2fc6e8d50b335c6d8648dd18635c6d86b8bf385bd0e11865b823c4f9923746b8db0db1c62dc6b89f30d6311f192374658d71b657871937196324748e717e1c66a8599ae36c6eb02b48648e717e0fa658dd1c23546b8db4cc384738bf1563746a8d719636d5719e2d89285e8cb30c648a713e2c4558e91c239c5b8bf1353746a8619c636c1c2618e31563545f88e9ba36c30c2acc932d8119e338eb0f448879))))
(br 153
(k 8 23 0x47c738d50b738c598d71ba3246d8218933847482e66598639c9191f1c6354648d71ba36c35ce116c19e618dd1c635c648db1c235430c5b89b1ba38c648d71c23546d886186374718d719236c708d515430c7392323e374718c91ae3546d86a9c22d9463ac33c6e8b31c23246b8db09b1120a43485e91a324cb08e99e3546e8c91ae36c35ce167c2466e8d519e2cc6d8d71c2324551d63387a1fc3c85b846996354738c91ae36c35ce10c31c6354648d70d73846d886055986658bd1ce294958b924638c6a8e119235c6d8fe0ab32c5f8b317a39c6a8e31c235c6d8c919c758678e31aa39c4d8d719236c7095e1b66e8e91855d)
(br 174
(br 39
(br 117
(k 1 0 0x0)
(br 177
(k 7 16 0xc323a4ac9b8cf1ba38c648e10e13546d8678cb19230c718d51b6384af0c315332c718e11923546e8db6c4384648dd1aa33c5b8619c636c30c6b8e117e39c678b70929c232ca18e90cb30c7f1231923a4618739c23c88f8d523a324678cb16c3852b0c338c6db1a9f84d4cb256196a18afa4638c5b8c31b618639c948bf38545)
(k 8 21 0xc91ae30c678949c61ae3846a8cf0d538db71231d2246618919c64f4a19371434944ed1f6c432467a5636c50ccb0c91ba384738d706ba5e47cc319636d3f0c91ae33c7185c8d71c6618cb1b6ab8558e11d22fc5b8e70c333c324e319636c3846a8c90c333c324e319636d810c319235430ccf0d538c6d8a1996c68678c91ba1866b8cb1b618670ad21663a4738e316e33c3847198632c6daaed58b61ce33c558b71d217a618649c61c2354648dd0c333c550599c23a45f8b71ce186678359c6c68708c91aa33c30ce30dd1c2354648479c62186e8c31ae284738cf0dd1ae126619251ce33c2b0b71d233c619490c338cb286a8c31ae33c430dd18635c67856284738aa0b3374678d7192384af6c5511b627e659690dd1ae33c35c7198632c6daaec98918ab1c24746b8c919e0e348c8f98632c6d835cc3156324494619c2192718db0db32c1c2618d5192256678cb1b6d58b610d45)))
(br 162
(k 7 16 0x929c63746b8c919636c1267192b23e1c66a8dd1ae324658db16c4c42551d24a4a4e109b18635c6a8c91ba1d25b8db0b724a70af6196324748c30a138c2ad2b0e91c626c618a19961929586e36c23c5f89f38438c678c916e3546d8619c218635c678e23745b0cf1963246a8db1ba3f8658c91d238c618db1c257ac63ac61)
(br 48
(br 117
(k 1 0 0x0)
(br 171
(k 7 13 0x1aa3246e8cf0c338c658db0d71aa324678619c632c6d8598949863a4648cf0c938c658db76c5b0c91ae30c678cb1b61923746b8cf19636c370c319235c678cb1b611e718b619230c6b8cf19636c670c319235c678cb1b6384af0d51923745f8d719e32c6d8fe2dd7b)
(k 8 18 0x648d719e38c38c558b08ce4bcc313b32c6d8648e91c626c50c91986276658db13b1ce70ac60d723435d3516e2c2619430e95ac38c7b0e326c324749310c938ddb1434ac658db1251ce7086a8c91ba33c658db0e73856316c2dc748e71ae38c26c8f98632c6d8648e91c61c66182c97738438c9b1b628665ac676c2fc598ab1d238c47cc31b625e658b6cf8558c31c232430ce319636c374e90c91ae33c718338af30c658db0d51ba35c648649c232c6d88619235c678a498632c6d826c984dce319e48c958e11923546e8db58c474618d719233c658db0b31923a4718ac89b2b62acb298632c6db262463a4928b31c626c6189d9961ce958db58d9f0e31ba35c658c91b624a39ce15ed51)))
(br 60
(k 1 0 0x0)
(br 63
(k 1 0 0x0)
(br 21
(k 7 17 0x19e35c6e8cb19236c758748c31c6324658db16c27c469c2186374648cf19636c670e70e9374678e31923546d83e8e738432c918eb1d238c648d51b616e39ce110c4ac918e91c2324718db1aa2a8958e119e32c648e31aa36c5b28c3d5ecd898d)
(br 30
(br 117
(k 1 0 0x0)
(br 171
(k 7 15 0xe71ae2ac5b8cf0ab38c30c318e725654c6b8cf19c3a49f0c3192598cb1b61663a4718719861aa4d8cb1b61267086e8c91ae2dc678db19633af61863a4648619c632c6d86a8571627086a8c919e35c658db0811aa70b561863246b8cf19636c2fc5b9253857b16c48c6e8e3192354658db0811722ac6a8b1384a3)
(br 168
(k 8 17 0xe31ba3246785798632c6d8649d22d81f3261d238c6489b92f23e19cc312f32c6d82d8b915e708aa19235c6784d98611e718a193b32c6d88624a354648cf1c60b647cc319604c30c918d719e384718c90e3354551b61b8494718dd19233c56cc319636c374e916c0f8373262487492b14332c708c919e38c6a8db28c48c658dd1aa384648db09911a23ce30c93a433c618e91c6324658db0e716e708b619e32c748e31923546d83e8b938432c918c91aa16e2fce11c636c33d2b10c48c4a4cb1ba2e4748e119238c6d8d515430c648e31aa33c658db11d19e958b65186b8cf24a374658c91b617a39ce119d7b)
(k 8 19 0x648cf1ae246618cb1b61867085f8d711a33c718b718632c6d8918c91d238c618cb1b62d8918c91d230c718db15432c648e325636d43094a46709461d2384918c31c636c50ccb0a4a864d45b95f1363a4618e31b613670b5624833c658c91c63546d84d9651624a4e111f2922245093d2ca36c65a861ae39c5b8e918638c6d8cb19ca30c319e32c718648e92522ac658e328c28c28d6b25632c58a861d230c659291c62ac672760f61864d8ab196af86b93b186284b2a6a2465b8648e91c61c6618cb6ac6d86a9611624a4e115433c648d718632c6d89d9253843246e8d718632c6d861925385ab0c919e35c618cb1b616629ce158c35c738b71863a4658db0b938ca316d9f))))
(k 1 0 0x0))))))))
(br 183
(br 159
(k 8 25 0x39c718bf19e14a6589b16e36c38c5f8d719e14a6589b1b61aa35c6789d99626c6db4a3ac39c718bf1ae33c6db1a1ae33c6d8ab1362866586592323a9a85989b1d6388e1514474b70cf1364d4738b71ba35c708db484551431c633c6a8dd1ae26c6d86b9c22dc6d186196494738e317e35c678b718636c9158c4f0ce01c0f97b1291663246b8cf1c630c6d89b92f23e6586e8d719e38c6189b1b611a6586591d1ae38c35d350e22dc4d8c31b624a30ce113d631d6308a3)
(br 171
(br 81
(k 1 0 0x0)
(br 117
(k 1 0 0x0)
(br 30
(br 225
(br 54
(k 8 18 0x3546b8b719e38c558c319636c4f33e19235c738cf1c630c658db5d44306e6ac0c22344d8c319636c2fce110c30cb735614e35c678db15626c658c316e1b8598c315638c658db0db26c38cb71c257b4a0610e226c618cb1b62186b8631864ac678ab19626c6d86e18632c6d86593616630c6d8e21c62fc598d71964695e17e35ce10dd18638cb754411a30c5589b19636c35ce10c91ae33c618cb1b62786196e2196909316638c558718c632c6d86d9360cf4ac918c31c632c6daa21c65b8e12bd93)
(k 8 18 0x1ce35c678ab1c62dc6189b19636c33c5b87118626c658db0c31ce2dce110c184bd8c315632c6d8659361ae33c718cb1b64686196e3842cc558e31862dc4d8cb1b6384492bc2cc718e71ae33c6d8cb1861b630cb719c1aa35c678e318632c6d8860dc338648e91c630c658db1492c22c4e1604d58648dd19e35c718c319636c24c5f8d715a29c4182053d29a2c49514a234e16943247392917e3746b8cf18632c6daa20863546b8cf18632c6d8598ab1c630c658db08d1662ac9a8e318632c6d865936ea83a57b2da4d4618e328632c6db7a2dc7086e8c91ae33c718c31b632d512bc24c718ab16e26c598c319636c6764c55))
(k 8 18 0x598dd19e35c718c313632c6d85f8d716e708648cf1ae26c598c319636c670b315638c6189b19636c7095ebd839c6e8d51ae33c618cb1b62186a8d719e2ac718c319636c2fc738d719e2dc4d8b318632c6d8c217e33c6b8711362cc618cb1b617e4bc8f9c22f630cb76f44d435c8d1362cc618cb1b60bf13c5dd2f23e708408c32dd992425a4670b315638c618cb1b61964d86196e1923a4618e319636da51c2166324718c319636c70aa21c22cc558e318632c6dad20d65ec618e315632c6d83d93b15636c6591a1b64d87196e3846d2bd93))
(k 7 16 0x6e8d719e26c618cb1b60bf3746b8cf13630c658db0dc374b70d519e35c4d8c319636c670b315638c6189b19636c7095ebd8070e71c63848e8d51ae33c618cb1b6c982dc9312b2cc558e318632c6d86b8c33843546d8cb26dc3))))
(br 180
(k 8 23 0x658b31362dc35ce115638c618db64c4313c09a96650c658711362dc718c31b6286708748e11ba3546b8cf1c630c6d8eb5444313dc301d62ac658db0cb1b648c619361363ac558e319636c6189192f5ad510c31c636c918cb18c2b46d8bf23435c659292f238c748c34d448c9d96e24647c949c2e188627807514d581ae9a8cf28625e4eccb16e24a718c31b6186708eb13c0c91ba33c618db13732c5515e2786710c029cc91aa35c678c31b6c98aa27849032c6a8d719e38c6189e36d931c25783728aa883d0ac5197b)
(br 48
(k 8 23 0xd7156324474b31c630c6d86b9c20598931c62ac618cb0cb4ec4dac61c6958db2bc276658cf2462dc558b31c630c6d8928e73857b09e1ce2fc9a93125648c4f91d15635c5b8cf1c630c30cb31b61ae39c5b8cf1c626c6188f99636c4f1231923a4718c31b6384af6c42d63d8b315630c4d8cb18f2469d8498b31c62ac6189b19631e48d3b6c433c71a561ce2ac6a8dd1ae33c718c35ec39c678b31ae38c4d8c311f32d9f1b621b260b9354678d71662866587113630c30ce11b623e3748e8d519e35c708db18611d4d46587117235c7089b1b630c370d52dc19e658ab16638c618db1c257af625233c6e8cb17235c708c313636c4a4678dd1ae3844d8cb18636c4f0b31962ac5b8e31c230c4d8db2bd63068c6332c598ab16e26c718c31b618670886a28eb)
(k 7 20 0x246196648d50cb35c5b8cf1c630c6d83246e8cf18636c4d4cb4841d2a88d51ae33c18c9a99638c618db0e716e30ce16c4c685613e32c648dd11a2dc6a8cf186186718db0c913532c6b92b1362dc6a8cf1c630c6daa2635630e91ae16635c678e21669593b12632c50c39ccb18c468599362dc474ab09b38c618db0d718670a8a3ac4f)))))
(br 144
(k 1 0 0x0)
(br 48
(br 192
(br 159
(k 7 18 0x196678b71ba39c6b86596638c38c659860d72347186192b1564ec2347113c6584687b57c32c618e3256a186b9361c64ec6595b08f996a192b12523a35c61ada1ae4d8fe17e35d350d52dd630cb18626c5991f246324748b91293746b8d50659923a4738949ba35c6a8ce1aa71af636c4a46b9c211d38c678619961c66a8d71b624a35ce11893745b)
(k 8 22 0x6b8e1192186718709662624742e4c31ae33db714332c6d86da561d238c618d719e2e46d8e10db3556339e24a30c678d70d718633c384678d51ae218718c319233c7f64c4749a93124a5989b92f276658648e74ac6db3e1d24946a8d719e246618649c64ac6d8748c31c633c6b8d51b61ae708748c31c63846b93124a4ac678d51b6cf86a8e11ae33c4eccb25636d9310c30c678d51ae32c6d86b9c219227a61941262494708cf1ae32c6db3e16e30c708cb1ae534678db61c5b0e326a1c6618d71c22e4928d519e36d6370c33c9d8e10e7324354e31b63a438d2b5ec64c708d51ae33c658db0c923a3544acd724a33c658db16c3848e8d524a2fc6b8cf19636d7b0d719233c658db58d573560cf192658e72463a45c8b68c938c24a719aa35c6d8a495125270a8a23a36cdd))
(k 1 0 0x0))
(k 1 0 0x0))))))))))
(br 153
(br 103
(k 7 15 0x4d8618ada3a16d2fd3b15553c9b9d22ac1944a811850a3a077594568f610661a6e1e413229426c184991b41c9561363c8950951524e4a150447447426c7d14aaf8ae91d5042a4772fccb05051d2fd2b12717e52432d292b64ac5193b324758d7)
(br 97
(br 107
(k 1 0 0x0)
(br 111
(k 1 0 0x0)
(br 92
(k 5 14 0x2148323e2ae559c65049496d25e2ca8e84aa9224c738ad)
(br 145
(k 5 11 0x1571572bc2f49b38c2f56b1572cc5689f23e4bc4d539)
(br 109
(k 4 8 0x11f17a564b32520e611f21d4532c9e8e3)
(br 113
(k 6 14 0x15f0e94f40fe4fc852963acb1aae0baa48cb0a515f17c0ca5489128a49c398fe5e8ce8558bd0f220c4a8fe4fc65a3a04390a2544dabe378a58a914b2dc598aeaee166938bd47c23aa595d15632c4c8a71662f4af)
(k 8 24 0x12950c9b8ab1362529891f0af17d4a46fcad19a11217f1fdbf2f4334ab0e42cc5b4234b31221663c87590256817cad4c42b51f01d91a1449501455d1742965993528a4691f19428c2acb34744a44491f0ca1563597a4384bc5fc978a92ac2a443af63b82d0af0af2ac2faa606b23e4687914a3061dc5d19a4c8488ae8ae9563583d952156668aeb069f83b89c8469522b4bb89312a3f85f15e5985583b07f4fca18449512965989f89a1561128e95d139514772f46242cc595312b4ae8bd14b152574234770ab2f4578d612a66a520e74dc5955315326e5989b97a0a92725fcae94f15e3342b861296a882caca5585e94b31a26943055122134ba8488ca32aae8a519a9491f1458b32cab808d554651564dcb326a5b427c9fa3a2d6659921569e8e9)))))))
(br 101
(k 8 17 0x15638c6b864a3e1662a6142718ab26e4a5490c92246b97a0a591a57c52d1d11d28e33457a6e5597706697a2bc9393f4bc2f4990cd24c5fa4a29411a649892ca504bb95307d15626c569532953108f9253342bc66a5238ca98a9a6235cdb0bf1be2b43f8498fa1564494311e2ba15a3f9461264a8c903fa4e53c5193f2864c8a504d4ab28a23ca99372622a81ac871323247f29c21c6495315650cb3039aa62040fa4c94b11220420ca54dc4781ed8b1271323293111d5a4ab2a4e7)
(br 109
(k 6 17 0x14d14d242949671294942e52f29e4ec9a9431c63746b894a560a9a462954d14d2c44c8bd2d650cb084c4dd4e49084dd2349448d2f0cb97927253cdd2464acb0a6a2e51f)
(br 107
(k 1 0 0x0)
(br 111
(k 1 0 0x0)
(br 102
(k 5 19 0x20c55893026c578ad5249b93b4a48f8a914a5b4bf286749350e14942ace71251622ac5c931192598e3)
(k 8 24 0xfa26a6e8739312a24a42cca09311ce16523ec29531264d473a7252cdd09326c5c8989290e72ccaba568e809f23494a7217e588bda6259a4a14647c5146e95324a2acb32825e8b89352a239c2625fa4a504131494738b12fd1f2529181dcab16248ca893b3a423ce309e97e2cc948dd24e90829c2bd3528221c28455a4e7191f256156648b902925f92517a4bd2729e55a4212748c959472ba52c9d9262ba989aa0504ab055d93047ae655c53a9a55a6229664c4d9d20a92cd1f05f859a6261ca0ab652c55a728e95d29250cdd08f96693827c2fcb30ca6e9732ce554a493d48c27647417e599852c236a4d93b4e49f9ba4ac5cd2929692848cab38c13d2e498a464ec9a92f2523a449ce32722cc8ea425b8eb12507d11a5944955d27a5149c97e2e42fca72a6534979411664a44ed2113b474568af0bf39ce1))))))))
(br 146
(br 101
(k 7 22 0x619270bd4dc30c93127284af8db08d2ac26c9483994310e9b8565370358934bd8b17727ece835af226ea1894aaa6186689baf6478558c349c19a5e830da149c97a8a17b3349f97d2866d8c723ea5813621c53a6e31c4fc58c26d4f4dc978a32acbd10613713749c24d4b2f49715e9d84fca8a6e49ccf04d8d25f80ad0fa2a48e9569d8994dca38db28630c4752f38c50c3187f2d64fcad861a6e1564dd2718e738eb)
(br 117
(k 1 0 0x0)
(br 109
(k 7 18 0x13511f083157354b917a27647c4793110e5088d12e918af14313b15638c5996317a23e5c86a9421beac850a9e17a4b9361aa5345c91f5140ad4bc4487b12a23c4d94525c5c91f159284918b12bd370a112916e3482a5292c44dc8d0a1354cd1370af38c5685697a2e4c3)
(br 103
(k 4 9 0x176a8a5657c9397e56ca192f)
(br 113
(k 7 18 0x29609397aaf8a19274fc514378ab48cc30ab123156618b32565786a8618931f45697253c2a42babc9569d89d8c304d47d52c1f4559864aca68ad2bc9707d17a2cc57a3a05ec611361347d2bc9f855a4e468a0861a6e9091f08d31c5f8df)
(br 112
(k 8 25 0x19458ca48a32e62f49b14548c9486a92a0fa5c8b30ab097966166558812f42345e936254112136948750e6a490a246568bc89ca8a62cb0855a5eab82d87f0ea5c89184a9722be9489f16652cb08a2a4e499861362e53b0948b313e534a0a8a5848e94b0a7166978a2a4e4ac4793715626c5c93b2bc5ccaf84986d13f16c2ad454ec518b3286126525230bc93d4eca48a92722684f89fa76276a486328628c59a8e5341724d8ab2c650c5b87b1462cca6aae1722241454911a2a51d0ee214948af2fc5144fd2f39c3349e89304693e4f4538b1139474bf29a4a49792315a13b24c378b729a4a49b0f639c578b347c6f89f824cad11a25c4f89929626d4505194eb08b317e23a5c88e95623a9388f2564dc8f9760ad2ad21)
(br 97
(k 2 2 0x6f94b)
(br 89
(k 7 27 0x2a204c8b3b6ea8a5656c5ec5ed2b5bc54a828e8a8b4a2569a95f25e49ca796e2b639c3d87715a5251f27223a2925e4a88a095215623aa2a729197e03d96e8f8ad1730604a096f2dca29592c2b98a91735251d2462bd2b12b4d45ad5f4a416e15b4e4515292fc989731364ad2350cdd29617b504b694f15e2e49894d29650c5898e4845d8df)
(k 8 24 0x474106a0a46234568a105b52326a6a824c4fa462c43545b28a535312fc9c8123504bf3544ca3e4a490801cd6b2fd1f27c588ad0fa918a113229cad8af28c668df18e009f2fcdd2524744a8a128c9f8c727a26d1f48ca596e16b2fc6389916226d430dd2f42469c921296738172918a297e17a4d9215046693918e4a46ea562a257452cbd94509ea82ac97e29ca792725e14b2fc2fc2fc4d93748c31a9594216e6a82fd2352c55d315051d0514dd0b197eab9732d28ea722e615e3e8a497e9489582623087328a27c9f9273549c97e4a53b0d50282549aa8e972284949764845042729197e29c9898e2b4054a5629c9d96e6e92126e2b45d9412965e8cd1be1410a89ba8ea5628c9892139cab)))))))))
(br 111
(k 1 0 0x0)
(br 97
(br 151
(k 8 24 0x5443993518d4a45a4438af1513525d49f98d4a45a429c9354d4b12917abe82d2b293552d371372f61694a54b0cb54cd70a30e615a4dd6b2969183993758450c3191d0931ac64ca1a965c80ee21c492625589ba86ad8a599a1590be48c5baa611d2046695d0af902474b68651562b2d08b719aa988fa7a53840827d4b5a44888e8bd49c4fc5988d1fc51a520b08ea51c732ae52c3092962c52c2f9232420fa1fcb319a51c5b8a5a5228c95129052d5d54c57529124669612b46b83a84d1461744492909c895146ab96915347c16d4b24e8e88f95a5c9c20b935cc70ad29e6785c8bd2aa50c9a94f12a47c2f4ad1964a4639b6166748eb)
(br 143
(k 7 20 0x27e2962f55331621c9b8306a1b52a280bd6149ea5257cbba8626e2ed53143514d702cd435149bab60ea6ccb909f9532ec5749a93626eb5a46246638cd1ce3a428a9184f55715aa98e7028ab3a724c4b930a1675149890216b59d570b954d1d11d4a4e101cd5b286a29732d652c5c8a2a5226a9b92336c5544dc9fa3a48c1f53528250c57452d1d1963c89f83f8c75745d0a5a525248e8a192e2e457c830795b53d09b5dc245270b32f4e3)
(br 147
(k 7 22 0x6b83b9c226e2acbb9962be56ce31b61c232c6db561412ba555611925ac1ece9141286b284d9ae36c1246d996bd8a1855a921c62466b97a0db50d6513d1b638c8e95e3a42aa5691d32ca5850cc90bd2c27091d1ae38c7488e996bd92227e17a594e12be4e4a99471772bca0859a3a09f50d230b3524524b91233246d85b8a1afe718579d21b650c2bd4b073544cb51438c38caf11a15e568718db1c25e86daca27232549484678eb)
(br 103
(k 2 2 0x658eb)
(br 145
(k 8 19 0x2be2965cc638e324ccf870a7e2ba3247088d15aa486d89f2ee296a288118e3847197a39c32420c5995a31caf01d47f16e156514773844fd672b64dc0fe1bc651290ee5c94b08326a639ae1ae07112a20ce12ca5449495a136af8c72b62784a45c9ae59c9b94912a56c3b93e0a99c2569291561acaf0ae9c25984a49b8c715623a4f9666484c8ac85587f514758fa2f4e355c14b2cd3f1363425c84d8429721dd7f26e15a254af13e2f42f4db18e07e2ae3f86f13e1672e49335d39)
(k 8 31 0xbe8a58a910a3e89f19a2ad573245e9662b49f9351ce50415e1562bd57262334a0842a7e16b0c24f49f9921683b26a598a71368e8a292932c9c873145252408c71ae2e432cdb13538c7582385791a0fab69d22be4d52104f8972349e80ca949662963e8a727239c408e92bc638cd2422b49f95d17a5054309f83f95f16b1bcd716b504a38ab8cb4d41ae9fa521ae26cb313e11a578c71b63354323a0c995e544cb06b4fc4f86599a4e4b0865a8655c638a79aea58a1ab619a2ae15d1d2862529a8b69962ecc90db2e450ce71d22be14e1fc1fcab15b17ca5aae27aa48cb13f15604dabe558731325147f2f451457d591bc1d2bf95f47456c6d8ab196579c63ad37))))))
(br 83
(br 101
(k 6 12 0x9d81cc518449260fe9797a8f89b9c60a147c990a111d2247181ec54894a6aa4a766489389492f24ea489b2ac28a5e4c94c412f4d454c9ba62a587f1d6484e7)
(br 117
(k 1 0 0x0)
(br 113
(k 6 15 0xfe047a6a57ca113749c24c7132457c950c73a45c837a8227a17a285211926a8ad0c904f4c92aa2bc56a6a1fc58a762ac939431522dcbf)
(br 116
(k 4 9 0x9b84ecdd4a42e4b30dd49c324bb25e192908c7)
(br 149
(k 7 24 0xa5a8229214d24c5f8b32d64bcab0ee1325084993628c578b13744a5370559ba504bd0a597e544599928e8cd11d17a4bcaa98e1732cc6aa3e1451368e8514732fc378ab286534978a30f64e4578b31764a4e10e128649c176a18f62c41ecb30b321c4d843946276499ae1454e4ab93b25e47ca08ab0b337455ca29392a6988bb1c2484e7)
(k 8 31 0x24c296126708851062845193f47493aa64dc14253ca593727e49d1d2aca08708af2ec14613d26264864aae0e64e4a324c3787093e0e65289b0508fa4c44d9561565d93747493a761c20960f67090228c3989b1768f84c51d2c45b97e08f224bd25e2b45c805c9c29d9061cc244931361449b8971530e627c1d4b90732245d97e1312ecab1422922fcc92422bd1d35412655c23a4dca34e4c915650497931242738dd0831352ec2769092653c4ed3d09352c8f820d3b26c384a335c0bb4ed2123e3746489d97ea186a8a5a3a384b9849a8628caf87b25e26cc70e123a31cb3))))))
(br 76
(br 112
(k 5 13 0x2e4bb47429457a7a27a4747391f11a9c9490fa2ac4f45d96629a2343e93d484758b7)
(br 181
(k 7 18 0x6391d48cb313609b354b90b90528bd4f45089ba725d8b335c50c9a84698e718eb09da4211a9792905793b284599294d45494b12935c7592b36c23c5942a52739c6782a4e72944d8a495607d4d43793f0fe26c9492725e448908cf1364bc9b94209e5e8db1ae25e718668db19238d1f32c0a105ea5247c939662924d96e3244a5614aca193b2722866385b52b35c26c469b63acdd)
(br 167
(k 7 25 0x12705dd490a149ccb12a2ec909924f42a65d8648ab32ca59410cb4dcb31434bc1ce64a3e12923e4bd492c24f44da76176958b70c931c668b9028a544b72c24e52b26e4d4a189b2ccdd1aa33c4acd709a9ae2e49e9472764a44b92b25e0bd484a68971354bc549291ae9b8dd36c23e4849e9422924dcc705b8ab0da509721724b85c9b6718eb)
(k 8 19 0x28a6ba7a918b09aa47ca484393b2462244a92b1ae8e89192b292948cf12b37448c5c92923e2ae23e9a8aca524f4d70584d747d4513525218c4d9ba6d8a98e328665850ccb39c648eb04f44d88d196194d72ec5c82e4d525e1665e8cd16e1ae909294ac6789392123a73826cd548c0b70931ce599275345092f2864e49aa5635c639ba27a26a6a9c63ad411391722522e51f2422426a8cd1562dc638cf1921ae2e4b31ce16635c9389b26e6e8508908484a14dd3b095942559291452cc2429b9451451614d51f0a9a8a55c9ca9a13527223d5b2344852935c2728f846ae626cdd36c75836d211214ec48cc725258c95863a3e3ac939c60db5242ace70eb4e4a093b1c62769b92106d8ca38d1f064a3e36d3532d79))))
(br 160
(br 112
(k 6 21 0x5b826c4d0c21d4b913d1f42dca91622ac2dd311d68e8e71462bc5d93924215548431a3a827cb926e989394749e95935c59929)
(br 117
(k 1 0 0x0)
(br 55
(k 7 20 0x17626d3b13b32c29a95a3a29e25c9b9d2678bd12b374979270930a532d1f11f2e409b47c26d1d0ee252a787b29659c9b9d22accd1ce09b3345fa4631c11a2f45b98e2aca29272467188f9270bf2f2554a28a58e32852305b9212a65583eaf24bc8f9724c4a1893849ca12622f43096e2a4978a5a6a958cf18e6a85d86597a1949e8d512a3745c8b119e27cd7)
(k 8 27 0x53c47ca993f12e2cc4194b15649c4f5232e659ca192b2dc1732624996128a958a492b016d7329ea492b28a5993d0dd2569b9d21ba26c95a3e0ab1ba748a51625784fc9b4ed1d14f23e34e28a3751f2dca89432e64fcbf17a35c2768e9570da2ac5b8bd1d248cbb0a49667389492f23a2bc5287497635ccf08ea8a1fcd513b0bd47c4a89d99e2accb1492464a45c94331c05ca76172ac9422fcc712a49ca28d538c24e718b925e4ec9c82acb385f94295a3a27a98871a3e2f4948bf85797e38ce909b94728a4fc6697e23a2623345197e27255a564bccf16619e4dc26c71a3e4c4cb02ac4749ea425f8939c64ecd5049c5c85095127a8e9564ecd52862ecb726223a8f8bd1464a42dce9166918294cb2624848f91d39c1468f89303aa6e5585589b0c22fc2fcb48ea2cd2b12b54427e06b3a51f24e4eca196e2ac91a5239cdd0509722865b853ca524620caca7a2f4988d519e39c558dd31c7d))))
(br 167
(br 112
(k 5 12 0x35d3b4842e46b8a985c9ae4c4a4a76126598499760f2172b496e8e82acbf4a43066b8ab4bc2cce7)
(k 8 27 0x5ea3e5b4a49964dc668c71722fc17e9b99e2c4518b7027ec986b29654d1d3349392f2564dc554c73a409b2fc4ecad286678b924e4bc8f97613b31c23a31d375245c93d2862fc9493f24e4ac8f9c635447c0d729625c55b122c44789b24c9a8b70e694865ac654c9b92f14614654cb996b2c6555210af38c4a5431374acdb13b28626c35c4da566e850ccb19a738eb06e97e4dc9385cc4bd4b3a416e5a55128a5993d2be1d29b9270b347c9da3a4842ac2ac8e97e6784ac25e9495a6792724247cbb0a511a26c498b728647ce30e93342ac5d8cd39c28a54ce714b4bc948bd0aa9c69b8aaa7647ccb097a426a89d89089ea6a355370cb1425449aa96242959430a9056a424c4549291c69b8b94bc4ed1f0909722846591f286aa88f9ba6d8eb12902351d2aea49551214d4bf10e3ac6a8a98a49532ee3191d13b0935248d152658a389d8479565f9c63744a4e9135196738cf3247d))
(br 55
(k 7 21 0x24c5589727a27c3988313b17a5ba3a39c938a315e2ec9c92113d27224e9896f1232629581d87757c26e9da422e44849d93727ca3824d7313748c262499232e51d041a421728e8732e615e91a5e6b9290508c709b98e719291311374eccf1373a4758e71c2ae87485f9c239c57ccf1763ac71a3a374908fa01d45e92936c5b8b91ceae8e923a2fc6a9211c63ea3e1d62fccb)
(br 174
(k 7 22 0xa89728e82dcb92469d94327e4dc172a492a4bc235551374f44752715a4c494833d2b05d97e9492716647c658e313736c4f41429891f36c9391d1662fc9c92948c4fce71c232436c949ba3e82aa9da464c4528bd15a4a4468a4a3a19e19e8e89899636c4a4dd0cb39c918c91f545048c2869d959284419c62dca48ab2564c46a8cf1b617e748e11f4738c91ba638eb)
(k 8 26 0x988918a389f2468e8a32242244f87d1290449929894527a5949388f8e209f4c4908d528a0d50a4d8a7a2929480960dc39aa65149f2728f92b24e498518fa1265c859a468e83b84c43eaa65aca293d25627a9492724c54c518d528a4a4bea462e4631570b324629a4fa3a126b09451ec1f42143244c4851262623b9671f49392b474329651394a4568b92ac0d50d52249f2ae4843e92628c24c584810ae194a28f613127cb901f489474328b92ac4753911d4a4aa8ad4ecbf13b2bc978eb0256a989d93e2763d95a1744c449cb930a5554d13b5dc4ecb694d57c2952f4844693d1610a39212ae9d8a5a561472a257c930af09f2e451a76c79374c42253d04c5832052f0f68e82721e4a69535547b08522418c6a83daa69883da7a27e2bc5713123a564bc856a8a4f41e56d1aa4984983495a534b948cd71392c27384a8b909517255c3d0f207d4745ca6249c59939252484b7)))))))))))))))
(br 116
(br 110
(k 8 24 0xa7966274a999a25c458b52824c49a95d2a25149c93f26649c618b114e47c26a2669890216a0422fc8147c1dc2ac409664c49387528629e8f88b25625447c3493e26a618db4a40ea2b24aa5a24e2a494a3e5b44a54527e12aaa9620ab15e8f95b2a650ca693f0c34dc30d2b0ab98a2bc5093b10a5991a0fe2625797a07713e22c298a91364fca18bd2ad231370585372f4a70a747c94899a5630d1d3ac22c2449a833a6e654c09310791f4c32aa49cd9)
(br 102
(br 98
(k 8 18 0x2bc5b8a68a78254b70b75254d2ce4d84e54f1a209f55c57a624dc4f41265b8650b18b62b49f56ca58eb07727a55a925983a8ab89ba962b6bd9636045d42b6a68be282a49712fa4dd312725f8988d2a926644c53d59427a5257555471a5202545f8b69b84d816c55a9e62c1fc4993e598b1aee15653c58cba97756cb597e2e693a92948e14b424c2c62c6a587916c0775f49693e5582d9260d115a2343b95643827c3c8b6579660f22dc6307728c2662b65783c8558b9204930ee5b87f06f27c9b099aa61fc518930ab846a5a1495f53136a4dc17caf56c2b4a4aca2b6a98a9a665583448d2825549693a2ca2b640816c9309f2ac2949b1a566549272345292fc27cd31c68e8e7)
(br 104
(k 6 13 0x4f85948f97e23e528b623e1f84f8b71a44ec5511f1362ec951372842cc3f97a1020bf4ec718b311f214751372ac2dcbd05e96e2a8a104096e2fa9489494234c7194a9e8e7)
(br 113
(k 1 0 0x0)
(br 144
(k 8 19 0xe10970dc239790fa2dc4389b1455043685147d2f42fc9f1662a62a62fd6526e18b2a63e82dc7d2ca71464a8a39d4105fa8a39c4fa768f8a9945044ab611f26e2b5450bd5954114a5d8a99ce34c4dcb311f16639c931bc1f428a1bd1f2925b85baca2ccaa93717e9482f423e5ea8a4dd4125229464847d45127324b28fa5354705d8aa8b6a8a21447d6526c47d8b0bb5fc2f48face0bd09a378a22aaa188fa522868e88f8d205f1bd3717e3254133c0ab11d554b313647ca693714323e56cbd11f09d2cd6516523e948de1023e9450cf2953d)
(br 159
(k 8 17 0x16e0a526d1f4741025ba520de23a5e91204d96e23e5d97a4a816e2ec25a5b85ba8a9488f91a50c698dea783ac6f0af09b0d65ba3e16e12a9493a09b47c598bf26e12d2dcb386f17e4dd292ecaf8d35049f0b351c0b6a521362524b49d23e2e4b71a639c6f53c25237af21f53d11d13a08326d451564c42ed374cc17e0d34cc5b93a13a34c598ea8e9472a409b56c9b9432922fcb0a665e44087d2fa14556cbf8c28b71522551f09da3e6156526e2aa5151d5045d529095324cf)
(br 164
(k 7 17 0x11d11d0c2a3aa084749b09f49c9684d826ea089724d271bc1d4b74a4b30fa0468469361bc569274a43b8e724c950b3a7a4b45ea8e14109b2ed1d47c504a905b95299811f1dd9727a5845f8ad12f1296548f86527a40a82174ba94514a0529369484d97a50c17ac4a3e998a0a3a324cf)
(br 167
(k 5 11 0x23a15b474bb13b13716e378b9a4e06f4a52d2cc2544ea6639c5f813e8e97626c2ecaf27a8f8a9)
(br 160
(k 8 23 0xa98b32ca0155952055523e2cd7b1534747088d0ea09b33c0ad33d532ca5ecd18ee5d43a88a2f62ccb2baa0b34742e8751c223447ca287507728627a598de1f4812cac2811f54d452aa408c9166595ad0429022cc55d550ea5d4b28e759c2fc8e9652b626c649451663184749316e28c4d8c91c20aa28c2294516639c8111a1d416e409431923848e9310ea5d91f1b42b615c3b822a3e4088f8969924dc9495554cb28b30a18c923e192b6840b1a5543248f9272aa94b2a5d4b294d5ecc281024d9452521ecb299eb38554cf1448e87511a3849509b08150c698b30ba1d44f46f13d2342551f27c2b630a27c3aa3e13e9e93709d2251d28e07120c9b94523e097224b70cb8cbadab28a3a7a266c289194725eaa8b395b5149b33c9897a28a06526cbd0ea2cca9)
(k 6 23 0xee2a5332f25acaa93925a2044b4bd1c2564a689e82aa6786790a4e86d0cf0ec1dca506d2aa248214bd15c1269b97e2ac5c84d902998751530bb19e5851f2542f45289517e54a3a4c459d290bd1f45989f)))))))))
(br 98
(k 7 22 0x52847452972538348266aaa3a14a9a92d1a25392b2acd30d349c6c82e4d94a4126969d60ca344bf05391d34c5f8b324e21c4898e1234c45f88713653c7592d23a5b8234d911d31cdb15e08312d2fc5fc20496ab61a4524524834ac28a3a17e1a42c52b2fa5454d31ca087514a4d4e70438b931c24d1d1464e49f9331362c4528ab16e718e1)
(br 142
(br 143
(k 7 23 0x6889d14a2543585297620c344bf0534cc9b8309452822829f8b38ab9362fc7253f4cc574a293322c6899e11636caf0a1836d5d22c22d3f27a366ab9410a515e9a99e1362bc548fa27c773ac1a214a274568bd26c5487f1332fc345353ac4d4ab1764b4a712e2dc938e718635c718e1)
(br 117
(k 7 24 0x1a29b93d16629c5e89f26248c958958a0a7e4e4256c48d304e8ee1f42f85b9424ecbf09320c2dc9b26a9989b8339062dc99ab60bf4dc68a860bd4cca714127a5ccb089b2569199e30c27e0890eeaa95b256294a189b2744689515a2f53324655c4f88b0fa6d8af25e49c5744f52b1b633cd7)
(br 105
(k 7 15 0xd14f43492d17e51458858897a7a4cc0ea6892f28417253a4e1271cc548ab24ca50548a72948504f8932948d0ad1724a83b82d69695550cad17e4f4af8508954ac12d49c9d92aa798e12b03186b1061dca09354ac4d90a4684dc4dd332561529a91aaa94508714f1165389997e0a955c1d8b74ac124b109e9574ac539832462de5d8b9ab64cd37294cf14f27a344d7)
(k 8 25 0x1274ac932764fc4f92f0b90498b94ad272fe56c5896d53cd70bf1ae9985f85ba6622ce30919c62845f88d1f44cc938c483ea4e9582a4ab0934cd5f06912b53cb703f9334ac5991611653c9f94b1274ec99ad67398e12731ca726e5046784fc5d9352765f88b25607511a26c3f97e378970b75744f8af17a27612a4fc5ea460a51065085da4626c27e3797e998366aba66ae99e17e33d2f24e39c24e1ce99a561ce5f9432be48cc70be9431422349198e0ee9b8fa09724667867a6649ca70c71ce71a4206796e49d3f28257c4a8a7344618e1))))
(br 94
(k 8 21 0x1c63447588f8294b729c9f92f3646d81a290a4e24236491a3e064a4e50c9989b864a828f93d14a908d92dc584a98af26652c909860ab2bcdb4d424e1510ea5ba3e648d113e4bc758e151436c1353acaf3165bca289d2a64dc4b8b707d1762bcb78851b63852147c47cc31c627c6ca5a12b0578ee0de246282a49432724fc770ae4d84592b4dd4f0a787731659ca185526c53d2b1234dd331a209b2141a95526616e4a83894a26e2a9390554d4a70b28ee5acaf826c8529c9b93b1a22845c44d92a2465282daa08b594e3888312a5941ed8f26e0fa6883b94a9a8a08538e228a4aa8e8f9d64bc12f514a711a284969410c92bc11a2848b26629c9b8af1929d8d14842ecc333c0e649c4dc9e9351368f8c99352824089ba560a74f49d09b94f1029ea466c87f15e2d648ca086ca6a9f84e9374e49693128a6b8718a111625c408892be4bce7)
(br 90
(br 99
(k 8 22 0x26a02ce9d93e9ea4e15b17230c46abe2bd2b2d66b86b89394e2fc9196218612a35cb10d72349a9554bc0f6af8d309193e34d3d16e2ac599432929f92909d815e4985f25e48a96584af820d4b2761064ed7f30d270c34ccaa92312715e5c8292166274a69225ec538af24c3d95f246938ad266a793f38c0a724c21d490d2214488af2c42ad3512b2dc6192951c4ac4a8ad17e2cc2552f39c6d8a48a48930be4682548d53c1664695e14e4fc428e315e35c5987517430cc393f25636ca485f29e0a7126449492bd2d0b727406b21c8d14e11a5795a648e1)
(k 7 24 0x3993e26e688af25253a4e4cc959231d6364558c311a3243ad1f1b615e71890834ca71a21b29486b1d630d370d34ac4d86ca3e38c6d88f9925b8648999a636c6ca5a26e34c7192323e36cbf09193e13b4ac5793d2ba54cb114e22c5989489c8a7a7a27a4ea4650cd902549d04196e56422ca54a49b9b20949166c9372f6302136948791cc2b66ca7e4ec4a52b27ca892d28a8f8528365372dcd1022c9392b27e274a2a3e18c9f1665c8db35c34ce7))
(br 86
(k 8 24 0x468256b7a6a0ee46a6e26a2352f0d22942ae9a92f29e9e89992f10a4ac9696209d97e9187727aa699e49ca389595b35cd302829d8de1291292fc52a764dd330a5172bb88fac629c618b285f902a299e26e9a8c924e9082bc8b2663acdb09a92334c4f8b31624ac8f8c939c2bce30cf26611aa78e30535472c4d304f9354ac619ae1ae04193e698c32341d469a6a2acaa89d99e564948e31b697827c459ae48ca186994e26a418b310e38c618db49c1472bcc32d609ea785f19e4fc246a78c322cc90458939594acb10c612a4b4aa8a12e656c7f17e1862bcc91a62a4e731c2c45994114a26c938a736409f49cd734447ce1)
(br 82
(k 8 26 0x14e7584f44f49aa5e2fc538b12aa26eb889da9e53429a4988528a2caab93b26e634534b148cd314f28a4dc9e947524a884acd34e49f8af23e04ad235948b05faca998d118612b594d348435c9b853c61a562fc4d8a71aea68a6a7e0a1534b89474cc545352ca5241a451ca7aca26a42849ae62ca9d855c538ee28e4985393ea68b2942143143624b9aca29e4d89ba6aa4820c4da9258a4614e234a380d62aae211aa888a2923493909b2c4594d147ceb19227e2769b8d12aa9499e12334c51c8fa42738758d349c2522742754f13730c47c8b11f2e4689ae4bcd9)
(br 112
(k 1 0 0x0)
(br 78
(k 7 30 0x25a35c9883794f2ca16c508bf25e9592625e738a726621c558b712d08b13e6b9312344ac9889e8fa5898e4dc0e32ea9e9572ca554a694527e4b54f2564849b9311ce91863a525047591f026d41234948246469374ec75972254214759020825880d275a5a6b890a8a6784fcc719e6486b92f23e6d8d3045a3e2c42dc4991a5549992f2720469ae9ea464c4909b20eb33cd1)
(br 74
(br 104
(k 2 2 0x538e7)
(br 150
(k 7 31 0x26a0a485fce726622cb78af29e55439d3f56427d5311a63a561ce978aaaca588564b11362cc618bb49c918989b64849b91f08d0812ca75875a8a30c9099e28aa08998c74a429e9593f24e0af4acb288727e39c5b9164bca08611122c4539452a64a448c9599e4dc8f9ae0959ae22cc72662ec408eb1b60aa96224e9a92f31ca092313535cd32524dc4d52123e30c7507538c6c8116978b731c31c979862ecaf93f19e47ca087d2423acc9)
(br 154
(k 6 17 0x31c4a47193311646820448d333accf1331b28f9210d734c73869a8203c9d6678c71a638c7394e0d947c4a4c71b648473aba1d63643ad2328234c908e71b433cc30cf1d634c738fa08d31cc9)
(br 166
(k 7 35 0x37a4e5b4d731c3e8c32664c49b8d9031d2725e2ed431364dcd328238c30ccf0c7051d9106187d5744f96b29eac861b12604b88a929249cb11121064995314956c9fa564cc5d8a71724dca093124634c719ce1869491f04698e4fcca9410fa30cc909fa4630c6487d26249ca28e31b234d21)
(k 8 33 0xeb2fa1d4a487d1752aa15420c33cc71ae49c4b8d31cea29621651f5312420a799e30c8d4a41233ac8f8c329e4bc9499e17d48c2e9271b6638d91a639dad2b228a172b297d1b2a084689b28230cc90eb0fa1d61f4619624c48f9212521552c4a584bd392526b93723e4846191a27e3acc90af24247c739291ae999590c95058d0679d634c5887d35a364ac9851925d4be8751b42a4484a09452dcaf8589d65f43acbe8da1393ac9088d046a661ae4594114e2e99708d62436b1a1f4938d3674172919370428d748caa9592724c4949273ac648c30c931c738469a608b47cd906998e3e8e35b404cc2dc9794f26654c5d564af94b27e604b098e5252b11a554b89390eb47c9b931282588a2a4249c2aa589a61626c863a520d928a51d2b19e4a41b2a0a3e6b8589b63255d)))))
(br 100
(k 2 3 0x49c7588d)
(br 70
(k 8 23 0x13d2461264d4214b315e9598e4dc36881112a78b713536c6f09f16e6c897863a565884082cc77098b1a4eca697250ca896d1350af4ad3d0be36c9326e3648b0d930ca0848c9984b49985e52b4ec9b8998c6a789b844aae26d234d44d52f03196b4d44cd2b5942fc4d9620db1365f92f106a69a62bc16526d3b17e4dc4b4af0ce90a5ca42141214ca97529a16e27c5192d1262bc9d9472b60ee152a38874ac9ba6a758759862461d6459ae678e30cf24e1b234cb71662ac4f8bf2426883ad3f0b6a821366896317e9c875a6625c09f3648b02d0d91bc5ca821b2689ae0d28aa22cba95d16275aca17235c9e8b11c636c558bf252429310159b26182ca75828275ada9a99e244548db1b230c3a9271c64c52d0854851f)
(br 148
(k 1 0 0x0)
(br 54
(k 5 14 0x35c24c5392314214ea089f093214d316230c678e31b613718624c328e72143e8b72c22e4d9)
(br 88
(k 5 12 0x4f43d09a1142e92d18622c17e638fa1ae1f46c8d31c636c750cf48c2151f)
(br 166
(k 4 11 0x1f4998bb14e2246891f17250491849cd324647d35)
(br 160
(k 5 10 0x7592d142574d724648471851c998ea214d302e8e713730c8516e2acd9)
(k 8 28 0x31c2b66193d16e50c9b9271f4959c648c8f8d11a61d60e3186288cf1560a71ce13e6889a26c27c69b2a1b20a84f90e484678c3156624811b69e861a5a0d31b62ac619c532a2052d11414468aca18e24647c9f15334473868aca342618cf1b61a631d2d1562e816448c4e4c7204c29492ca9e8d12422aa19449c909ceae8cf1560d135cc35f424e04d31c8f8d919e36d4f2d69e8d126625649c6891f2664c55d2420f57112d063a9e4f95309e98e2b8d108a39c24e638872724dc4dd2b1ce47c28aba18e4ac4092d30c558db56423e6c82e98e3447389c99e29e6d8ab1a427c31ca714239c618db1563a8484c31f48504cd2313e6983aa4247c7181ce698c31b69686990233c85035c938d11c647c638db1561e8c321490813e21d2719e34c718c71a230c6d8ab214908ba1f418e36c3e8cf21439d6b186484652ea9e8538938d109747c5d0c74b4aa8639861a6738e30c32ac6d87d57535)))))))))))))))))))
(br 112
(br 98
(br 117
(k 7 21 0x5842cd850b1524b59572bc5d8a78b12dc1e46313928e368468a31dc4084e8a34bd2d1530af4e4bc89d4a44e411a2dca34b429c5287d11a1b4b1574668ab9ba3541fc4a89b25620c5684689c92a1463c8ad2bc5d8204af25615d2dcbb4bc2c64695528e1f4968ad1761e497a96166254a70b713629c4685b90266a4a16216295947141334cf)
(br 108
(k 6 17 0x242a989ca6e29e2be27c93a7ab084e8ca2c2574b935c719571661372ec5396125c4852925e14e14e4f8d732c738d5)
(br 144
(br 113
(k 6 11 0x17e17728ca784b9390b995a9397e498a783ca4e2ecb196e09d16226d5d15a428499434742b4418b7a3a12e2d8854ec2fc4fc5da4a2dd1f12f05f2fce7)
(br 115
(k 6 14 0x50c2e52d2ca6243e9531551726241c889274474a09490fa4c95911d4dc2e5791512aa16350d3757422420c5d91d2644754926e9e91f)
(br 107
(k 5 10 0x5d91661c54c9f987272b28ad93958c162b2a9613752c5daa22824fca594f2720ee92ade14324d27)
(br 101
(k 7 15 0x25d8d5144ec9495a09c8a8a6ea5a9e62c5c53b09f946b784f87b12228c8b04f3065d8a74f4514cd18b09489f1bcba965296a793b14e26409eaa8a75652d0bb0912344f82952d14b235712722964a45d8409124e4ad19a578dd)
(br 93
(br 64
(k 8 19 0x93a724dc15d5dd570a227a3c96b1572a2468b708d13d15cc8aca27d4504e8bbaae27e31aa887927a27c8d252a2a8614f0b3524a19575752f14933409e2fc5b89392629c148939432a6ab93d5241122cca9a5e58c498a2937252a195e0a297ea4897b222882d61dd2f27a278cd5944a5391a91723ca3a059a5ea295747c1655ac14aa49652725f9592344f53711f153594791552b44dccd15d0f2214b9494157515512b647c3c96f13a4dc27e565572e429659a5212e5ec3185bd492a61e4594b92b2ab854d4948c2965ec834a44f1894f42c652ca2ab21a113d490591e52519a968dd)
(k 8 19 0x16624c4e51f01bcb34b49c8cd0294740a4969163742353d62426411a3288e9721b45b87e2755709d06f17e4fa8619a474969571dc375251512ca0b72249d1374e450c9c83c84f8b29364695e2ca3f8dd05793e2ca2bc934b424c8514e5c8bf13913a2253d03b83ba925e44e5654bc2d8930979721245b95e1369e8dd4a55d051a922fc8f89ca7a4b45242e95723a274668919534b455d3d0850fc8f83e93d25a0a654d570b92245f926458dd0b913f24c4194316e26c5194526e2fc9e8574944f42e44989f4b45909b023471274538de0824f8a31062ae499251dc2bca495725a15155d231ba1362fc9b93d4946851d1460a293f0e2124ad93d13a468990eaab849a4ab58a596b23a27431a5e12d1044e8bf27cb325c4dc448930b323e50c9ca52274ad))
(k 8 20 0xf627c9708d49c9c8cd15b2b4474525651b54b44e55513f27265c9d82bd5927e3f93d4944b49784ba7a8f89693d14932a5c45449f8a7ad61e5891554e49195955ccb89293963415ca4af22924f44f5792724953b0c8a7a0fea4aca0a54b4aa93915923456a3ea285546693d15a11aab8aba3a47cb2a8a4b418d2f1a12a66643da4aad90228c2b615e49cb32869793d09695b2cea58a192d27a504a8ae616eb28a4aba8e85391d4e44f448d395ec24d7f17f4fc5148f92d58d29))))))
(k 6 15 0x990b2a4abc88e84091d4942ed2f14526e26e6797950d4909d28c4b4cb0a2a3a4944b4a492b2f255492aca9c8e33340a2a92554a0a3a4b4cd27a494b0a4e2e4ac929))))
(br 94
(br 110
(k 5 13 0x4f9d60568911accb8a992a8f95d09328e949a62bc12d3accb25e2dc9192529c588e7)
(br 115
(k 1 1 0xdf)
(br 111
(k 1 0 0x0)
(br 91
(k 6 17 0x24a5d92d04dc4f51f0e29094528e4bc989292ec9694e0850669124d85528a1d49e9761651d12314e4a84a96625a698e3)
(k 8 25 0x668b10448bb3345892525c9b2ca56c9493d1b20499364787b0de69811e5d96715619a25cc326cae92b2668e8a09254841764cc559363b84d92a49c34cb3012a2569789b9129e89eac2524d326215a4b4c31aa8f811e69a3e4b4a2a4e04d84cc58a76569a62ad1f0d349d250b11862ec44a3a4f80793551f25a5991d3ac18627a0928ab2249992e1124e8d31769091d28e12a7593e8f87732c03792528a47c99a924aca997624ccd12a2b44b4a48d52464bcb081aa494a1a8eaa94d27651496aa619a9392b2ba594ad9864f4948b304fa4e2b4a295318648c1bca2a7a2c42ac504c347c9993b25213b1561164fa3e4bc9699625e49d1d484484d90939262ac8e8ad3aca70d912529ce304da3a38c19a19aa289291f484a72fa14e9e8d92c22ac9484a837a4a7189389ea3e569863acaf)))))
(br 144
(br 110
(k 1 0 0x0)
(br 102
(k 7 16 0x409570812dc11ea298620c558d31412a4494cb04bcad04d2ad5b15e25e5f8b72ec4ec2ae34d3b5945545a5652b44ecbf05a56517e979432aea983788515a2244a89d8276c992656aca15aa18a495726c34cbf1654bd410772860de2ee50c931925692f17e26d1d19528a30c9289daae4ac495530a4a864ed1d0a704e94a2dc9b0ab9362b4bb0f62762dd8318697ade6781dc14aa48a91324d8851120d63683b95a6788f23e588e3)
(br 142
(k 8 21 0x951274f4d34dca693925e2bc4cc9e9961022b6988409722aa589ae37c13d32d3713d1564bc9d2a22a25c96f39c163224bda862c4b293d1234bc286b7a9e246554a28b708d0852a4514429652a62c49e92e9b848c970ad2b625c28648caf5bc54d654dc9584dc9758c5ec3d8ce15e2b4732544c4959ae0b115e274c195b48cb2891a564f4be9161b513a15e58a4697aae09d16ea287111a16e172918bf1962ae53cad1574ac4dcd70a4ab64a4b78b74bc852ec05555c57aaa0d4228aa8ee22c368162ae8112549510e69192618c1b7555231dc4dc57afaab9430930549260ee4b87355ca6b1e25e9d8cb2545d85558f1692aaa68abafe48c332aaa6e4ec658aba8605f96e53d654bc554274a8972224948cdad20f2234995d46b90a998a29a6678e3)
(br 146
(k 8 22 0x16e13e306378569721022ed3311e5152f15630c5445b92626e544b104bd5b13e5d8df26e2554115139c49c73a7a24e2a635d331725144ad372ca9d81ac2b24f89314a276469551925684bca52fcd309f0598d327c399371fc498c9176294478648a51564bca732c15a4f89b8f60e6538ab2bc6f8b709313e2fc408b91565a9411ce8f89b89b8294bea6eb1864d3f24c4589718f50c969495046989baa6256a689fa661331620de60c6989314112c96912568578d35c40946708329410215a4988d4fc5885e4a9292528d327c4fc69a5611264a762ca6b8df04fd6554ca182e5a91532865d850cbb6644ed790b2976ab8a49992ca5e53f5bc6f8ab92d05d9022c57716e292418891ae4ec294ad4cc14a9688d34d2f33c2d4e3)
(br 150
(k 8 23 0x252544718b9162568892565249e93115916a294aa8b90d317ea69572d62ad1f18606532c5294926225e6195e05db42408a889d10250436ad65245252309f25e1372345544089f4bc9b08313e538cb08d1b44c448da91a94bc2c95a1495145f943099aaa9782052f5954f19427409a5f84e84e972264449365d8cb14e164274658539161363690613a4f89185757d4ec97855d655042e48d16b196164452b485029eca8aaa6e9498528a60d4313f48cb892b2ca4eca089d93f15a2ec54d230835055704192e34c17cbb5ac20c26d3309f5c4bd95727e2b469853d6504daca2c9771721362ca3bb662eebf8af1962b4bb4bca533c0a71944a4b927a4c43887d2942ec5a93a5348f96e0891dc33c9f1161120ad4bc8b2ec6c9ae286738df)
(br 143
(k 1 0 0x0)
(br 111
(k 1 0 0x0)
(br 90
(k 5 14 0x18639cad92325e5444994d04a9ae589551c65149493d)
(br 147
(k 5 14 0xb90b15445389514a17239ca692f364545450fa2342ecad26638c9493d)
(br 115
(k 6 13 0x2753d1232ec2ac5bcc893a194409412aa17635c959552464eca0afa27ac589c9722da564918af282575374cc2bce3)
(br 103
(br 107
(k 5 7 0x16f5344dc6258309758c0d2bc8b148c6caae2de32d2f)
(br 151
(k 8 25 0x2694a12a099acea494128661d8d17e4dccb9a713353cab8a4a7e1b256cabaee12aa28538ceaa86d05ac9f29c4d8cb274136408bf14a48c8d05385297e53c9b8d327d7f13f2d614e578a9aae294365230a54dc594b71a695826d4505f16e2924594a2241443c8b10b923455c9b1b310614ad096b096b288f11214a2e44093a13a5b90a08126c26d5716e578d91965d86c89498515753498852a8a2d6a09754ec252528665549182158513b129295652ea554a782256f514918c359cad)
(br 155
(k 7 17 0x17616f2ec4a53f0bb25c9b32e514c28ad09508d1764d8a71512765689494a578154234ad2baa089197f6245058f01dcaf14124d235c415a294bb1232924184b8bb15e2dcb917131262d8f66c58c2945699748c41afa1832b565056b1250469abe0ad48c52aa617165c9194514a246b18529a69d8235230fe4f4998d3162594595534ad5716f09faaea095f2a64f46984b96327a4ad3b2ca17694ad60f66e4cb)
(k 8 19 0x9d8970d32c6ab9751575ac2ae578d927aa184a97e192998a184aace2665b8a08b1856aaa588554bb23415aa097208d2ec254b12fc2352b55d2305f5331922bcab96b50427cb7827d4d1b755d330ad24cc692b18634c4ccc94ec2ca3244b8af15a5545da9a55d531511572da29ea89452ec4ed6f157196cb856a7a14555d2b17f61c58c95858cad2a6aa8569551863388b14a538c948d3f12312b4ec4ad5513e2666494f1575dc5b899a82af84ed8514f13302fd654cd3f0ce3257716565c25ca70c92dc2ca9f8c95bd4d19527618d5253f2cab3853d2b16e48ca18c92feaf8a193355463cb289f5d45356b0bb32d29))))
(k 6 15 0x6c82e4529b256c9b8a09392561729baaa29c9f92f274988208b90409722697612a2ec5d1311312ecae87114a3689d86595706f48c22c9316230cbb12a594ad))))))))))))
(br 149
(br 102
(k 6 18 0x4ec96ade13b5bc97925504cf098a5e0691434c49799e2ec24cad504a982a5414b4ac9491ba4e415aa093929256525594a68968a09868f8e3)
(br 110
(k 2 2 0x2cceb)
(br 142
(k 6 19 0x9b9d62fcb188b25e28c578bb2964b49382c55505549325e6a8bb1c64ccb28854949d89f0930e329224c952d40fa24e35c5b91f254b54f414e1534bd4747c4bd5709f49c9b84989f35cad11f30c6449799e698df)
(k 8 27 0x27609351c6c9ae2c2554988b90d715e2dcd699d0e325a5a9332a2575250d9534a285682b4d727c578b70f64c455a7a186186928fa12635c558af1864682d53b26238ca294d1864a86b93a16e05ba8e718d729a1dc579414945c9310f62aca513b355271471d638c6b8d54bc4fc5b8758ad31e604b996515e4e46c89d4bd291be053b22494b18538428bda5e5f877162b29371372665155712f2ca9e9a60bf34c931372669686992f2eca893f12a0a74bc3c8a8853a524a8569626142529797235429cd73645789d93d13b2fc589373accf1ce0eb28a2ae6c92f33c9c8a3a5a2d413d4dc5c9b233ca392d28a6b8d516e39c5f8df48c1594b4ad18627c3c92f16e2545a8e704a9a64a44a53d1562e4738df3541be6a92d2fd1f))))
(br 159
(br 79
(k 7 19 0xd3494364658d30eb27a4a4978d359c2c434d3b27a1b29492f1923b8b48eb1a65389e8cb033a767592f51ccf26e1a62ec4ea4e17e5a8699ae37c1d692856a8215a4952947c4f44a46193d254978b11ae37c5f9aa39c09294e7599625c5193315e39c6b8b124e34cdd)
(k 8 29 0xd724e5045a93902b2a9a7a614a096d1726b8bf2549992f2921bc5592923e5149693119a1266a8dd24a0df10215a648b14944e83d91f2462bca525a35c38ccd07199a15e34c5d8b9494938d71be4986f8d33541be38d25176224ab0d7374a909530c16248c9b17209ea464949889e88d0d2ba92d19630c718ce2c54709d9d634cbf0d91be97824c4c88515226c55a8e294588b21632ee5d4a793b2466c86c9654bc13b4a4d914e55cb10b161427a6caaa294a293724a4b4a08bf1a637cad0a3a4a594998318e32b628299a5a1269b9430d32669d8136c58408772ec9d85692d2763f8af4cc718d31869799a282254aa93d2a61b29d81be3daaa0772949b1562fc3649511e978998cb2765bca3a4a2629b923324544d733c7384ec9195e4bc928a39aa37c5f8e71ba324b3))
(br 89
(k 8 24 0x2d4928b384ea5257413e938a72a252c9b93325e5c4ae9294f4a29310d3494d50d5234568dd0968b534c564b10ad254538cb1c655c5d8254d33745b8d51ce2fc57824c9f17e2b4968dd3ac6faa614715a55c4e8971962ac718c316ea98aa9aa2fcae93925a2bc739671d637c93a3a051cd347c6c86315624c9492312e25e618e32d45783d97e39c6f8658c29a66e84e86d08f98623e4a491906ba84a9451ce2dc6face08fa6249c952522e8498e719c0d323493aaa246b1894abaac8aaa961863ac6f9274f434d2f17e23e494618e725e2fc9f12524e37d1d35549)
(br 164
(br 90
(k 5 15 0x14e28c91871962418538b71ce37c33a8e4bc9e93917e18648c739452624a49e93925449d1d0d32446489f)
(br 84
(k 7 23 0x12d26e51c9394a6991d0a53ac6f8e701be3e94a5043d89f08d17232a4a1d4428952da4b4498b114e2248e89d47c2546f8cf0eb0cf34c6f8e729c37cb93544cc4cd4525a2c4282b28b285b55525a999311654946509b24a1a831a8a032a824d8319025283249b17e4a93b33c14e4a85fa3e09533c891628e99a1a651c9c827cd325a1fd3314e2c49892915e39cdd)
(br 110
(k 1 0 0x0)
(br 102
(k 7 19 0x25a2664bac212a8e86b0eb51c9d8ee0a72144745cd2f1b454d3b0932bc968978b114a4945bc9292d0fa1bc8e8b22540d44289514a16c20c57264254c91dc9b04d0852942dc890852542546104295612f164a512e24c4a84a9123b97e38ccf04bd55030a5a528e328a4d87d24e4942f23192d1a624c718710fa4e4939310ea5f88f09d15e4c4a294d27224c928a324e4a91d1964091f)
(k 8 28 0x25e6c8eb33c9384a8d52e46f8e712f0e32544296e1be49c8f89b196254a50cf2fc358a30cf1aa47c4d8699c64b41a693a4a32c5f92207593a4945793728a47c9e9271be4a84f54723eb895929606192aa39aa4bc5183ac3e86d13a23ccf23e214718aa9aa5883acb924a4b433c6996219e2c4a708d2bc8f9271be39c5b8a358c33c9b85d1aa37c5b8e70e319e37c73a8e19ea58718cf5541a6679251ac978a329447c938a312a1a67192d1274946592241813296923069a5e2fc9993125248c9b1450ba4e82952f2e42346989d17e4282bc9b2c46599e39c9391f07599e37c8fa4a5d86a8ea0ba9671252fd330d64f4af9430529a69799e19e6a93716e37c7392723e4f892a720d933c6f99213e3551d)))))
(br 110
(k 1 0 0x0)
(br 143
(k 3 4 0x9f354668a9)
(br 169
(k 7 23 0xd31474949e8ad23a4b49784f4d31570ab8bb12e5292328e96a5e0bb15a14a2e8b710224cd30f29995105694f34c539432661e491947514578950950ad4bc9184aaae53c6a9b22464ec2ae4d92a758759c60d52ae6c8eb2e4cf0cf35c29e6791d1aa35cbf1430a74ec5f89528a25aa08a0a6e282928a0a8e2aa2ca9b8aaa765145c5251928e8e33346f8e7)
(br 84
(br 184
(k 1 1 0xd3)
(br 174
(k 5 14 0xcf0eb2545f92f2724b4136234cf34c4bca291d2724cc7594717e569271ae39c6a8df)
(br 179
(k 7 19 0xb09d619a9683ad414dc34d3b1be324bc83553325a37d291431a63ac968b91be3244dca8a529299e06799a34c6fa5a49437caf0cf2aa20c4f8c915e35d3b0d3214658719332524a8b923a5452f1ce4e44749293925a91927)
(br 189
(k 7 20 0x5684994e1d637c9512319c24cb705525c4b43ad1d5144dca51aa35c2824d92f0cd4744489b92f2544bc554cd12a5686fa460b65f89799612a648d71dc3ac66a8e0eb19a3551d17637c6b91607726eab8294cd4b434d290df48c4b46b91d1262ae48c96aaa0aaa28d51a44cc7590a2a2658c60cd4c4968eb16534c718a28df48c25e699514a44f33c7389f)
(br 194
(k 7 20 0x1450774940ee3ad1d24a9b869a7629e0ee9ba5a056aaa2953b11a594af9470c6354a084dccd1ae9289b93d2ea3acb4a3ac78758a79a64f8e30eb1be94823ad19a62bc3f8a32d23346f8eb36e1dca89394bc19a3ac6f99e4e437d291ce45927)
(br 204
(k 7 14 0x1252c225e4cc91a821964eca792f4c4a386fa8a4a44bc8e8b10952fc668d722c3ad510631be1a637cab9414bc6b866a8e1d69d8568d72ca9bb460771a64755727648c9495117517e12a34c6f8ee99851c6fa4a5a4989232525447589ec78325331d637c9f1370d3354e3)
(br 214
(k 6 20 0x25a4ec2789db464f43348e8af176514758c950c9499e0cd2624758f2a24f47593925a4cd5711648c2dc334a70ad23ad18970ad1dc64a5e27c33c63c8b39627d4f1be35c73927)
(br 219
(k 8 21 0x2529795712313155d410df51c34d372a20bf1624f93963c0ca4d8d717e3547189e25e2144bc66a8a13e528d51c6b084f93b26e19a9692f0df48c949315540652ca678d727434c6f94a1d4468919aa1d68ea7a2a24e4978d18cd0eb4748b25414a4f88517622c5b8df14725a5f8af19635c254668d511653a4a09692927a1c69d869a9e1d6334baa6e32ccf1be27a6a8d725ec78ee012aaa9611dc4f8850cd4949199e26e27c578eb53ca392f63c6b8df1165686f97239c93863)
(br 49
(k 7 21 0x9b92f07584cd250999d68e93d08f34d8f25e67aae19e458c793727c17c5b58f2622b46b86bab61470f627da308a1d4a706bb46e08831724dc33c6f96116e948a09594949192723a96834c758989333345949693e6792632c9d8e7)
(br 224
(k 7 18 0x16310235c4f9471be1ae51c9d26e23a4b4474d324624a27cb29554cd8f0d1a666484ed6126e59497af214548c97875a3ab4869a5238c17635c4f86baae50c4e8df26e1d613cab84f891aae968b49331be1be968d706987a4a4918c91769b8eec799e1d8668679a637c7592f11627c6249892323a604bc96925e33e4bc5fa5222caca6652c33c4f86789f4bc6f8d71ce51c34d370eed184f24ee5939)
(br 229
(k 6 19 0x64ccd1a60ee998c933c9194b11653c6f8d712d15719a254d31d635ca5a6e39c9793913313e334758df0d34dc7387768c27927)
(k 8 26 0x26827d332a24b4ab8a39621626689723ac788b10a35403d99a3b89d192c794513e3544294e28e29c0bb55c7713e29e5292363cbf03b8eb4749d92325e12c1d613d8f51c948671924a86f92f32c6b85d9c606f94716b55c1d94f63c4f86985ad8f3353733c1a63344a9252ca514cf1be35d3b04f8d312cac85d0de234648754bc33d2302ae69aaa1654dd250774b4a2885077254cf2464bc7b24e39c4595a26e4bc50c7728a53c9d86f869aae9e8c78df51c63c6f8eb0e62aaa2ade27a2aa1bea3a5a25ea28c7af231e1dc978d359437c75ade1387589b9a64f86fa5238c63c2788b25e58c96aa24e43ac698cd27a0aa98319650c5d8c928e24c928ee678cd15648d371aa22c6f92f0678cb15a9789f28e4dc6f84b8b72ae63cbf1ae1dc0cf2760cc8b2461ec271264ab4639d3324e23a26e3358f13e0b28aa29e9eb1e5144a83da5e5685691e25e0eea78c92fc4dccb1ae38c3b75437cb9))))))))))))
(br 79
(k 8 27 0x1330bf14e698eb28637c1a50e25345f89d4b52f24a2d44bd470cf3545b9271ae37c73b4629e4bca294715e5445d4eb1be3643ad310979b2354a79372964948e8b528a37d291290c43552712920434c51ceb1be369396644f44ec4b89986a9b2a384ccd9276474b186d176494968af29ea18d733c9b8df1ce4bd8f0b117e17e468a393a27a57834a69a5a9789516e2d46b8d51be39c3552723ac286f8e75ec25e9992d33e1a6c69692c651ca88af11d24a758df59c11d51c51d290949b29799e0854bd2d14515e2c4a192d2669286c9aa4dc5a8b71ae37c938e757451434d250b78d96943894d13a1b2538754b434cb5ace28a1d496aba35c5b8950254eb4954704952f16e9995d57c5a94f1aa4746f8e706999e9b93926249d71)
(br 74
(k 7 20 0xe349c5c81bcd72722fcb694148ca28b72523346a91d063cb51aa2b457a4e48c97a4a4c46182664c5470ad4bc649b213325e6caf60931626c84f0ce5046d0949b24c49291d1ae53d630354d91165049191d24aa3aa229a5449e94124a35c8eaae2bc9b87f28a25e55c55d1d06f10a0ee4d8c350419c30d432bc0eec7a7626e286bd821a4a26299926668474ab92527a9b93b053a3a4ec918cb13b2fc418b914a23458a8e53ceb1be678e7)
(br 69
(k 6 18 0xd50d50d34bc4f475a8e4741aa948a39c6588758f20d3234bf33c5a8cd1be35c9384bc6f897a8e2fc6b8cd33d250364758cb2752f24a37c6b9270ea334890d919a37c938d74c4568e7)
(br 64
(br 102
(k 5 15 0x4d81dd3b4b471867ace1d44ed551aa2f25a49da8a5649393929a4742fd25)
(k 8 22 0x3b92f1ae1724959909e99e6645a91d0634dc978d515e35c3b8e71bed18678979d637c1a69e94b25e28db76142d46a93127a494568649570b2354418ad33c4f46793935c6f8e70d524a1dcc2a5ec7813726c8d05da8a2152f0eb2943c8c91ae0979a69695a2466a99e49c5a92523a37c73af629e0d32b452a5e12f14a6ca464c4928b51be3547392723ab882952f19238c4bcad12f29c14eaa8bb15a2949d0a52dca28b50b935c6a871a4e474928e71beb3814a9e99e2dca58af0ee24e6b8df1ce0e7272324d90eb38c5da5e14b1ac9786c9725644945aa7a19e6b8cb1c61ce35498925112e58ad13c1ce6c8b908d4a4938d5262474929452724b46f8f21a637c9794b6dc18c6a9461a62dc6a82a8c915a6786c9ae4bc6f8e763c48c9b833ca50ea544a286996e9792716a19e4bcd71aa474928df1cebd81743599e25a2b45790a1d4a292716a35a594979ae3549291d1ce37d6757434cbf))
(br 59
(k 8 26 0x51cd90d90aa9b29786ca9e5949b95a23c929450515572c2494ad34c26e4f4d326c6a8e314a3accf0d52be53c3f93111e22456a4e1d65782d4d32dc0ca2146a95528a57c554b295f14a568a09431624dc999611aaa389694510a4d81545a56155429d3108550c29c4513726c50d451aa8e8264a1b324b45691d192928b3853a664c451cb393b50c568c94bc7199e23ccd01749d14a6789715e5749294f25e658df1ce13a6b824a758ab88527610a448971266692911a6795f16d53c3ad5d0a193b3344b8af0e628c9c95d1d6978b524635c6f8e71a349cbf)
(br 54
(br 174
(k 6 19 0xad28a2ac6a89d14a4cc2c4eb1762e4cf09d9d634cb70a532c1fd2708935c578df1ce0cf4ec9792326649cbf)
(k 8 22 0x19e2e4568e71aa37c2dc5f84743356512650c9193d26e4b465b4653c19a19a9987368cb8a8e16e16ea39370d34f4214cd63ccf0cf35c6f8e718c354738d189b26e2bc5b8b28cd10a1d634cbf63c6a8cb17235ccf0cf26e4bc4e88f15e37c5b8751ce63c364d72ec2dc6a8cf17e18c739c615a354669ad30a68c6f8bf1ae39dcb13c2e463c8f2ae4dcd69270cf35c1ae678b91465c4478de11e32c6bb4609333c3ad3b0cf5c4968cb0ce49c6b89e0cf28e19eab89e4b41d8cb24e35c7f15e16a18cb71be39c18cbf0d30a588e8c3504a3b1e2c438c93a525349c9452a2278279764cc98985665b70b719a35416e97896a8e2461765b94a15a136428568ca294318b91969b86c8d319a3385f9aa678df0cf35c73af61aa4742944d85789b8ae2dc339760853ac6688d0cd224bf95b26e1c44ea8e38c6484d8b71aa4182149788e24ca78668d951c34c570bb274ad172678df1ce1122b4d709332d67))
(k 7 26 0x11d13c39d7b0ea59c9e8919273544b49194a2e45681b26191e0ad1c623d472462e44d8a528a3346b93718f55ccf1551c632c5d92736e35cae94e31e9794f0fe37c5f8b70b925e47437d2312325e3549b94514a6784bd231be2943a94516a2fc968cd23a35cad26249461af613316528a978aaa4655c5299e53c9b871a4e2e26a8bf23a3346b8df24ab384797f25e4b434ca72762fc56b4639c63))))))))))))))))))
(br 117
(br 110
(br 98
(k 4 7 0x3b92634c5984a4b31622aa494751365b8d5)
(br 143
(br 106
(k 2 2 0x57935)
(br 109
(k 7 16 0x564990ad5749a92b14753c439330870cea18c29675accb9870992ba344998bf4dc564959372621629689cad65c450d3523aba81322c53728e15c5e9662844985988e9354cc4d4991a24f85f90e1a2a184f9352965189a95eab81bc9f14650d2f)
(br 94
(k 7 17 0x992c44f8558de16211c5491604b152438ad0ce1aca3032d2b15aae8791324cc688a924c0be499a613e3b827252ccb574558458338772565aca313e1cc51cb3246a7893a662564c8d68aeb2e698d11fc2ba4c87d08b1dc24cb52d6578a18b119652cb589596b196938af1462d608b2bd390d2344b9895a861cc998771370491bcb313e286558fe2a4a7)
(k 8 22 0x204a94d44cc388a093349c1471723a8aa13a388950b894724e9290214e3f840838aae9685196a2764ad3112529e94a6a1021025f8a72a414e48c559330a72fd351664a51d1a64f84bc548a895657c69a5213e4a541044971204959471725549c82d238844a721fc9f159204564951d4494a9157272494cfa5210213e3a9269aaba15211e146658959664f8ad2340fe9184f9562fc5389316634c9912924e2ba4e45049ca8a2d4ba815e228398ea2828e9331fd554ac24c8e9591021e427c4a8fe1332728e9662724cc23a4e0822248d15717e1464f8cfb822ccaca520bf224a91395253504a851a565ac9788124e3f8959432cd2d2c405990e55aae2ae698a717e50cd1))))
(br 148
(k 8 25 0xc30cd15b11a53d3527c4955d2fe19aa3819a4fa4aa4832c32d3529e4f9025545889fa7224a3a83349f22c9894326e2544dcbd15226258cd109897316d0b7594669954dc25452c8527260c97b0a51429c59a4a9f8bf474574a097715d13e37d471552d43b9450b3494c382cc9f2862fc50a3a48c2ccc30459869b83e94316a2844cd1d2f52b08717e23ca792f15550c26cb9868a8653c578bf55c2ae9d91d2564d47708f18626c594b313f2bc5f9394dcdb)
(br 153
(k 6 19 0x2c416e09509394ea58b2966a98b12f45fa6e8e89882dd1d254a399129a5053f2925749a829d1d1269585f8aa88955c5cd472864ac9b9492624e4db25e0b0ab2a994f2865749a92b13a224bc8b929236d2d0d512647525)
(k 8 24 0x256a68bd2923541d49595b2ae545352ca4fcaa93b16526a574aaa5e0d11869b9552a21269a92b16e8e89aa720a2a6e6d89ba6a4ac5b8d52243549d0c329ca092709b9329689ba462a204a94e2a2b3aba12628ca193b28226d551aa51419aa8a6a5dd2b0b326a2b4aa9391aa5c45e9414dc544598bd276b285555116e354b2a5a48c09f90e5395961c619392d6504545430554a75455b2ca0958bd61cca941286a89772ae21c6716e4dd1d05052d5444d41555532c34a4e2b2544a494127649c978a9246bc829ca1853272504a28a8a4e56c498b318648c2bea894125e8ea56b79620ad48c9a84fc9347448c9d25a2822f52727255495a6249434c4bcdb0ee4b46589d0a18d12828e92d27e49ca70539414746f92713a9584e8a72ac4ac66a4a3542ce658aa9355449d8afa8250c554b32725141fd2d17e4dc2d25052b13525636c5fa6e19646a3a2825482a665a56654b59431be5e5272c547)))))
(br 98
(br 115
(k 4 7 0x4b44d4cd1be2b21dc2c88935c1ae528d52ec354b3)
(br 103
(k 8 17 0x4d466d4129a12a3c85287191f11f234a314e3384689529a1467180de469461029a8b90f20f21375042a8812eeb39912948358c272518b22ce29c7189a8e304d0f2418a514e5185951c1372353508d08d08b1343c89c879294830b25184c5352052b03491e28e538a51c628a28a26ab084d302b18851492bca383ca9a165102b194d25634828c478be16b52451d4d1a44aa7206d06d4b414d1f26c3193b11e28c578a68525395842bd790c8ae24d4585490d35045254d58c8b12a5290604d902272448d24ac4a8b2588718a516229ccd1311732e416434a5a29ac48d189532a4485bd731474b424c26d2d54c5cd2b4e4d7)
(k 8 26 0x5952d12725abc896a4a1642e257496a4a27e989721721b446a7215e26c13a4497629c2969293112a164b30b31a42bc5d82e89d18c599526a94903192358463496a62ac81252e4d71714b4a28690f25b95915252535048c810812c64bca0b0a4d5312b21232e52553412d1e49d89c95e08e24a4a25a51c6904756cac84584d8af139204a08f228e34a6e0de51cb905d8f26a8544b78ad25605ca6e45ab628e3b9ae0af2722e4d7494354a928c12a6b8831262e43b94e0d6a466b8272929ae29c5c9351e4ac8692dca494a139294348d52c40af4bd5d1554b458a5228e26629c968ea5585c9370524690ee0ee4d84d92635c9b855c9b5cc11a9a826c815041a4a9a525996e285252562c4cd0b3136166538af1568f84ac254588ea4bcd523e2b4d3053a5a1766a93714a334a69a214719c9c8a4897a4aae95529a718df)))
(br 149
(br 103
(br 107
(k 6 15 0x1790b52b660c2bd6f24a3189c92d196518a98c98c660cafa8e12d2ba51ae6068d7957c4299b19a5387f13d26c4e88d08d27e5349ca8208d2e427535494930a724a4d523)
(br 113
(k 7 20 0x25430cb114253c9e8478af1962841c4a70bd6a41f4551272ae51c2c43484729c1f45512c2d44aada19630c5193d4755f1511272c49e85393957cab8a0a3e53cb3b360a92c44cd3d13d5049294f16c4944a8508ce12a53849c672d42a57923a12a2c85aa825f8d30b113a59c3887f24e162478930f24f4698c30952ea3b8338990fe5f8a39461a62f44690e24a12a9384c8a34d45f89997a55c32828c8d18318cb51a6138578a11462385f8b529c83)
(k 8 23 0x1511dd6727a4a8cd13709281066054f25a9a91f26e3b8672e48d0d224a8e8cd08d14725a928991425e43491d294db0991331162543e826d1f2642653b29a0ee9282745d2842a44949911e42851d251a45a43b93b077264134a90f2528528992d51d2fc40847d1d08e4ec968672c414a9980fc9b0f6ab8a329a1ac98852aba494264a111f161495472462bc9694e0d347c9b8b9504294bd0a39792821369292d26610e8f93a28217e99a6a1362c42c427cb9152a383d8ee27a51c999355dc4d499a3e1350b25489b29c950bba7e47cb5059c5fa4ab98a3a860f22543da6612a2d4a30b513a5882657516a5e8c349ccb)))
(br 109
(k 5 16 0x2b417727c9fa665d4a194d26e1f4114a89350de928a69294bc61a3a11e13e6199a1665e8df)
(br 113
(k 3 7 0x3249391f1a630c578df)
(br 115
(k 8 19 0xaf85da6a16613e0aa5988b2669a84aa5a18cd509aaa250d250bb48c4f4d723a23a9388e95e152648c31be27e1beaf8cd10e0952ecaa88f1320ea548568cd27cb109f0c316a37c4385d2e21524a92f5444c8cd2742ecaf84329c13a598af97622c9793963457c334166be89d2aa16427d4d2c55114ebc8a889327e14e2654b13a49c29a54d550c1aaa458a69322044a82555f0eac48a695f13a4f962a386f9412ba18ca89c92f2524ac93919221c2c4458a894e57c5c8ae8df2a47f09550c52d354f4172c1837c9509327c4e53559c2e49929a12a2745c8b512722c8f08b2be2647d1ae11ea1827c6fa4e598af8a184c8b23a94d16635c478588589763e8588df274a94cccb)
(k 8 23 0x59849cb10a4a7a5a8224b1053897893aaa5f9622bc951428e897927494669962e4094a3a4a856ac22049181434a52323a3249c92a194569414f4b1029d1d15a5045a89c8ad2829e84d86f09949c8913d4d4b127c264bb24a22cd70ab91d19248c59855d471922349f2c24c4d726e2e4928bf34c17609d1c49f8a1125254af892ada94823a4c93911a4b4955842ecad35c2ecb90d72c413e539432769391f19a52829212625450aaa5393d27648c4d448c8e9354f45549e8aaa3a0ca5693e8f843a5e658d315e5e8df0d30af24c47c498bb1a69495f0bb27c0bca525051f1294945e53b51c23422494a6a26293893a5a25233493a4a4f823c4c49f47c549472a649c08d5152949449d2d24cb308fa6a1262c42bd2954c9b0514b9a3e4cd472a657c669422da26c939ae276979aa19a37cc3)))))
(br 145
(br 104
(k 7 19 0x9ba6a38c96a5e4745382bc4e89b1568e8e30870d61654b49493506b55c55c871351328e95e14c7197a25a36c58455a3a4782f52d0ad17a8e8b507915e9c89691d294a7014cab29c6d99a8f826a7194f1465acab91d29a53a4e02f4834d4bb14a13715252a3a2142245c96a08747c13a2956729c9f13510a6d99e37c26e2b250ca5a725784f53f2625fd670a723c27a5394753c2f452ca3a722651f14f23e2ae4793919a28c9f11f34ce7)
(br 113
(k 4 10 0x12f1424f447a3a2f4568538bd49c578df)
(br 109
(k 8 19 0x50c8f11d2dc5ea5e25467823cb708f33c9ca6e07733c9b8c327e4bc830a18b723a508af2ee4fc4a8a7a5e16e33d3726c2ca6791d11d17512a494a78a52b44c8bd2bc06126c4695d12a1d44ca4a14a8e82a5252924e4ac8c91625689293a3349f47c9a88f89694326a4dc09691a4c892892aca51ca555cba943137534bc95d544cf04daa2578cb93a56447cad19a5c85b8545351ac2b87f12d5846785753f15d0855849a8b08d24c52d0a51434c4b689d3324d4ba9615442552926426a4fd4f5342e459c8d29a56460c6909b4c452a7227a27e4d89684daf63f851c7719726c9e9695442e54f04c94a53cb485914f2c24f4b92523356d0cb94f16116165c9e89f4fcb913d4e42649b04d91d254a78f24a4b713f13f2aecc95115d4e535494d7)
(br 107
(k 7 18 0x60426ca504684ca4a4b42ae29c7117324e9893e2c5294d4568b92c25e4b2834c56a4aa38949760af224112428a5055d45262bc92a2624085929c095224a751cae84fc89664544691892d42d4b913f49424e53d470b513129c1c52529a16422547544a29355a4cf12723a095494978852624dc468948c25b8b9a6a14e33c6f0cf0a127cb517954c4dcb11953253d)
(k 8 26 0x28e4fc4789916d27c2b4336474b38b12825e8b54f40750b6abaa2846a8e9e91d2f49f47c93899aa665937262051a3e1ac659ce29c8e8b134c27cb905e8d329d3524a2ac5789e96e24e618308b185d4c4ae215158c4490617127ca513aaba6a5fca084fa9a50c2869ea8e27e24a254518770952c49ea3a12512a2f45a8555cc51d3d19cb8854ac607f4949394513613228a3092a4f84da3e6584d85b4b2879072b38b2aae26a4c84944ca6a1e57529a504b92ec12c13a4394f10a2f45893e19c51ca314a20ca711f334cf04fa4a49c738b72a6648df)))))
(br 143
(br 109
(k 7 17 0x11a0cd93adc93710e9a85cc9d4a43e8ad16519226443935252968569291a257892a8a5282552509f89f25a4bc8b18528a9981d44f9529295a15a4d46988b2744a49f9470ea0ea579a228a0f613eab8ad152998d31a2075151295691a6928379254bcbf474494cd11d24a4b49c826c6891a0b913646ae620c5191d0b928624c4d94a2e65f9494d4668b133c065166579294b427268a6a3343246892f2668e89c95a284bd)
(br 104
(k 8 19 0x16a4a41be4e821c9d29c2fd5b05f23429c17c792b51d13513e6688e8af17e5282fc3e89f13527498a3a2b52d2ac126238d300b2cc558a50ab2729a85a8d61324b4a49572522c28e82cd3d4e45283a8872aca711d50c27c4585689693e4749b9312c21669c9464fc1668e95d09328eab9431614fd4b051a3a4a4a393513f50cab8a0a5a1a498a7a578ab9393342be52c6b0bb15e2f8d310e38d2f1be5e8a093b26e58c6d5390715cc28c7908b50c5ac9aa7a13a294bf1c66785f84c817956156a189e59c9f89f13f29c6981d8930be27c538b92cc21c539352c62fc29ca35ac1528e88eaba14aa093f2e213a23a5397a23a24e4e826a5a27eb2932b09ce26a2ec29cb983c82cc6529224c8712a5d9830bb1642bd634b4a1896a521d4d5)
(br 103
(k 8 21 0x2be0419364e48730eb394306528c13a328952c426d9709d0aa26c28c4e5332862ec50d472764a8a92fc17a9984f9062ec10e4daf24e433a7a27a50c4d463c9a83916a9c86914a089154528b185746f26d99013e198aa12d3514a1ec3926458c27c2242ca6657d351161dd690a50894d44704a94321c056999512749b8a192558c58ca32a40ab4d421d8314a4dd3349c6997e2ba0eea18cb0e65ec49d7351c4f45394724e498aeab628e4d4658658b6ac2504a90bf4e41cc419120aa4e4a10e223469a768e855d3501bd6d254458b11572765ac3e93d0d249cd4887116418cb07928c20cbf51c2da9a89b152aa81543892a2d53913b07d4d49c92765449c46b022725744952715d54459d33474e3)
(k 8 20 0x648474bf15e27c568aa81424fa7a2b55d01e49507f166a293e2d5490208a394e0a727d3d255352f41269e89f95a668c913f494cb17217a6982a4c916a2f49a92d0de24ce31be07d09325426a9e95227c69a8e16214321cbd19a55852493132624ac84d4929312929d9434a40df2549993d4d492a7e24a10658cb98cd2b250d295dc4a46f08728e286334b9a5227692956276a089d93513127652427d29554b18545292c64cca593f2ec08d27a9f95d2929a8a896713296a8e4956b0cd27a28e1594a49f52428a335354c4b385ad3529226a9d94b5755f2cc22426a2d44d4932c64f829c5a93ea4abe20c9b0afa7a27c4ec4f5470bd1272c69e93e59827cb19664ed5919a5092f3543125653525a2ac4c89a97a4946986aabe1a64d4568bf1352cc92a7609534d2f0d526a49c45a8208124c5194324e6691d1be324e7))))
(br 147
(br 109
(k 1 0 0x0)
(br 113
(k 7 19 0x538a6abe2d49d8508bd0ad96a4ec8313d106428a49572c2042a28a90b513321d391471c49519516a2f4c08b210e29e2c4bc93351c594592be4f451d3b6a428e2ce21ca6979302a98ce20c9dae2126468126bcada4cc3493a0a3aca604b9b0e1422ce5e95328e9985fa7613a498b28c09462fd251868e99e17e6489b9a214e568df)
(br 103
(k 8 15 0x9d4949b8a909b8a189a8be1165b93a29533027152266b4a4a2669c90a0a751c5b84c92a2725294227222c4f96912a10a4c96a2e655456ca393b09f12a13e0caa3946b9aea28ecf8b4ace04a93e28c4e936b884585a9061064a89f0834ccbf0bf1365a4254a90952c4254b517a8e8b984a84aaa21f4bf1795d42864cc5a92a5889a8952f53932c2145288713d14a9c89c97e2e24d53704ca3a4d440ace6883383d8bf1324a88d16b4f4528cd2e412d19624d6b5cc4f8458cb28c22c49aa616b54c4e449b120cd1e45344dd5754c24ca9b06bc8ab8cb5a45c94e29a4b4b49392ae5cc56cb515728d4f08b053aa6428931bc4fc13e5f9722a24b539494d7)
(k 8 22 0x7399637d491aa35d330e74f405e89d564b31553349e8a925a15525aa48ea292649aa2fc6f91d06f35c65a521ce1473249993b1864dcb89391aa3349e8d704ea9232461a52474b31492f4b10d71aab386a91d11d29c354b117a0b31ae5cd3d2922fd290ad16651c9691d14e2f4cb11d30c6f84bca3a7a64a7e12628e6b8cd1562f40aaa524f4950a9899554a4a624949f14f4cc6b9472cc4f4b917e39c4cc9c92f24a3345a8d7252658df0929968ea6a1350a52fc55c409394f42652d15b474e713617e9b8096a8ebf97a274b319a2fca71be354d1))))
(br 151
(k 6 15 0xaf17a2845b8df09f494db1aa27e6586d91d16e39c6f8a12a45c86a91d4d42f430cd519a37cd101a69f93a4f9ae25a494e3)
(br 153
(k 7 32 0x13d29d672868e8ab17654ce729230c0bb05da4a4394f10a39c3f9aa16d494a394b2b24f96626c2e29294e1aa52824d252d45c91d4d44949fa5a2865e89a95513e255290d109f9a273a6e2964f44f91d34c658c91c61354749e821d3f4b4cf0255292764f4d52c40ab59c9894729e688b08a19ce9f9352ae2c49292914332c6997e19230c528b514229c5c8bf1a633c8e96e36c6f8d7)
(br 155
(k 7 25 0xa90d5087564528c329a4f45a9473445886a9a62dc5c8ad1c636c36cc90618d12aa1665b93929a948ad1722526d8c91c62fccd13d1b66b8df1ce1aa30c1aa668bf4a435c5b9b64ec738e34944b49a99e093106738274bf28c4d89c8bf2b2294a194e54c668bb27a4944944e4d12825a49e96733c39c3a8a52a45692916630c588d719234c33cdb1c637d1d)
(br 157
(k 7 24 0x12509a93d28a5b5252ec4955325a39cb312925a14752c9f92910e9293a2f44fcb194b0bb0bb59d2d344589aa08f13e30c9f8af2ce68a3a09c9ce54c9f95527a29458a3a4a49297e23a53ccf1a636c252598db26a4f4d7196106718df)
(br 159
(k 8 34 0x13d0618bd2a6a293d334aa93925a51ca680bd4a4498af286554a58b12de5392d2ca56ca889b2e251cd54d4a08ad1a6474474c91962e435cbf11d36c7389685d85399a9a8bd15a2d42f51d1312fca68274448a913227c5395b4742a49c8a19665846a9414c450c730b324c475352a634ce7344718df1312824e4a69471431a224c578bd2e65351d29e38c6599e1ae3346f92919626a73847829c9519a9a8a10254212e2948e7176598949ae6a82ec51d29354618b915a32c8e8df1ae5489a99e1661ae4d9b638d25)
(k 8 24 0x6aa4a30d2926a669662e471828a6a91d17234c6daa64d4688cb27c16e252688cb092aa66a8e33354f019a2ed252ccd51b626c5691d1c632c8709ea9e52492816e4d4cd54cd51965392d0d126a51c6992d23a324928e319636d430c91a232c7189a95b30c6d91d23c2f428e9294917a26c50828e9293d4d4589666a85252910e23c5499234c5c8cb1c611e6da9604da9650c4954f36c36d4726a6b86494925230c658e31a22b45e91d1b62dcaf019a948b12ccc919638c688db25a5f89689e94e04c55151c50c51a722ae9ea3a2860892868eace5ecb8855d1d4d447498a724f54b29254ca79a20b314e2751d28e4d4bd054cb34b4b10bd2ece70a094728a4954329e38c658d725a678df))))))))))))
(br 111
(k 1 0 0x0)
(br 115
(br 105
(br 113
(k 8 19 0x125026a6626657c295254f41ed3b14d4e44956d23c0faa58be1743683685d1630b356c5599b29620d4f06b62c254598fa15317d4314231e51c9c89e12e2ec55827a9e1f8488a391614a558671064e46491e08b23c378ab176b7a4e09da4e2fa6e28e23c52c9519224453c23c3a8928debc84d0a4aae4e58d0950bb21c614b42ed7d0438ea2449c97d1325947d0ab93721ca78ab9692ca5155906b17153d4b026a9e2ecb2a42aea4617d1f43692d2862469d896a662ba3244186d25a9b94d27a57c7f)
(br 104
(k 8 15 0x5b89f09f13d25aa996123c54c919022e46393715305d48c9292d13d2e466a6a1351f49686d16a564518cd0b5204ab1370ea2d43e8a319a34840a3e14749426a9b86706d13d49c22d23146a791e11ebf823c9ea9e26a9b90624649d6312726e6584f4751614e51f0a312a21c9a9220fe18e9e89682e92d29c1fcbaa3e4a8a327ca5045a3e1422545596e13723e9e89a8b709551d2523c1063594635c2844f835a3e23c51966095146a795b0d62628f93748cbd)
(br 99
(k 7 14 0x4bd1f09da3e40847d3304792f324a088f94a9d8cb13b25e584b58cb2b6ae8ea0b59474cc6583aab6b39711ac15a4bc2f48913b2b64aa3e2cc224cb54c5d45fd3d5240d6528cb24c24a9d94726e04aa8e9293929abd93310e07b23ca9a5e32c7f)
(br 143
(br 144
(k 7 16 0x29c732862ec14e97a8a1454b56112d04a9124cab21f46693b27a2c227a27a9daca50ca5050ca29651cc558988fe225472b24cc2546341065daca565611472cc574894ec0b34ec5594b51c4eca393728a52d5927a0724ed654945c42baa39591ae44a5e5e89b85d8399120be5584a91e1762eaa3971332102a98449665c82855d26614244a6ea1945145595410b2a824c42f23aa5a2aaa19331634bcd5)
(k 8 20 0x1594bca688128629a9d95b051c831ae4c94129c5682d93e2da6a83595607f13c13c3f8a32ac2c62780e09f1fc9983209e2dc4fb260ac286a389f1ae3983f8c21754952713b3341229b8518b3902192328ad98612a35c9f1450ae4b8fe14a27c6b8b30891b47312f19251c4884495a104358b312a0fe28d4b07f1ec14613c7f0d6bd91e16e6a809e4952f1fc4f89107f17451956ae97a0e627c3786915a1323a8528b313b0fe32812a598e603a93e4a8b751444aa61662dd671561450771944892a2a61cc6b0448e62489e817c734dd670a38d6559423346b8ad2f44b4b92ec095264668a32c229a53853a5e2946aaa654893))
(k 8 24 0x668be99627a908a115a35c23ca593713549c908d525423c0ea65a4e4f86a8264b315a21c23ccd5245249f12a2ac14a32d6f1162aca288909248c3b8570ca2e46a84f9020ea10e4083a992354a909f246354559669a829eaaa4690856cb30d52769a891a960e62ae9da4209f54ca58560752aa4946b95f152a589603552d19a9094927627c750909aa408a5192534494978d54d48b0cd2ad470648811569a92126e9e94e2f4172938354bd196918a29520de49cb314f13e1fc29e6a8a733417a3fa964ec9b8d5817aa99371cc4dc7727cad8908d60731425e8fe2c23783fa963352351c4dc5acb919650c2b89b8b349c1dcab0908fe6aa660afa764cd3714f2ccbd967137524a99454f4bb)))))
(br 102
(br 113
(k 1 0 0x0)
(br 104
(k 7 16 0x1231522043189908f9722bc4fccb14e5182651f5841f49294126a2048f8bd25a21c9d06b4c449427a9693350409aa8640a821d450d314ac0990ea4f87d53c4949d13349c2b8b18fe658658a617d32ca98be2a64b49a93147c1d45849923e0eaa994e24a14e4ad392f4ab)
(br 101
(k 7 17 0x9981764f89d4cc618ab14e2c53514356c524194b11454fc538186c5a664e8a49354f4a909e8a72a44e8b11764fd4b16731250c93a4613216927a51543246588a197629653a422860ca2c44097313218c499b93225054914327a5c82f88109d2e43483ba4ea584f8b91329189989f14e25c5582792614b24c672a4c50c509e93e0dc15299969274274bb127156628604c52e4505215f52b)
(k 8 18 0x12b29c03a94e4a8d50af26691a6a13b2b6524b727c0a74cd352f4a309982f46aa669c94e2728f8931525584e420d1f2aca194927e14e57c9fa669881272645ea3e29c979562c5211412922ad4713d2b60558b926458a429d82754124e2c52305ca822564ec9f4d413e494d513252455a6228623e50c950c6534368afa7e4c53312b14e4d46e84d45506b1fcb91aa9c82e5411330ab504349251424f8b11dc5642564849e9452b2a1891a4a4e84e89a94ea485b84d44493f1bc959492a623e5393a9c8a4a622662b8999210a74d4d50770a120c21c508fa5597a5d84cc958b0a3e2249515611f254a39321742ec5589aa5622423c9d89ca5628ea193a13a2ac51d4513b4e51f2f44ccc90a90a94ccb130c0b28c6a6a3b9531720eead83ba7a0d1926b29531724cc8f25a95956484c5))))
(br 144
(br 110
(k 1 0 0x0)
(br 106
(k 8 18 0x4944942a47312b15258897a3e24a9aa660e65b89e93348c15258858a564596612e16e18ca095f4fc296c497b13e9193504f92b2cd3329c143156318919522dc4ac8b2cc39926017b13c7510e4cca90c612ca712b50cb31625789198a1fc27a498495475cc5ad630a496ea08d71512e45acb311d0b75046309928ea18b192b04f8fe53d471ae0694b45c89d27a2542e541286a889e97a2cc5a45c93d2a4126564a88d70c7a869594b504a79652f62a4631410a72ac29cbd28e0da5c81a569555350a53153313113d29e4a822c254992bcb317a0a73069e8bd97a5b84a82824aa7a4ca862ba275350750b74f5650539521524a8538fe99820d4326a5c85387109f2e4c50630c5264bf48cbb)
(br 107
(k 5 17 0x13a141132328a724a30c5185747c5988f1024bd3b049c97a3ea288faa623c539374ac628cb)
(k 8 26 0x13a03c90e57d511522aa4c89f8fa28e599763149e8555712a21769ea8628651d2f058d492864945f4bc9531522f25c8bca4a3165f5492d2ae8a3b6e24ad48154891525a51d0b14dc346a49374e52727a998a18bb10e5b408b5bd4f14f4fc3f8b38c513e1fc872c69e8a494f3121fd3304cd9d2ba5b4be93229e438c549d2305d87d0af95329e99aba2668e854821c7d1162ba4c96226627c9f976296b893a2e26e54749c5389fa7a9580b149c2c51f5549e93917a27c52a6625e49c5949e95924a59a560a4a4e2665495927259a3a12723a9994611d1652a62ad490894ac54a4e4f4cb31c3142762f51f0bd2fa9f93528a53c9e8b1a865c450443afe5d85da3a52c63c21d232ea20d270b198aab8998a09569785c85e87d55c4f4574bb2ae6291d0bf8bf9764dcc51465b5431334bca5aaa17a2ae9f8af26660d470af1764fc8f92d4ac488aa89ba9655cb58b8a3e63893a4a4e431425c9532ce3))))
(br 93
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 99
(br 100
(k 7 15 0x494498568579674b41acdd17aa08b525652422ce30931162540551ac41946285252565245a84b8a138cb70530e34eca90448a38a929a3a84944506eace53449916a092b075524b72662d4b3026a56524968ad12d15a478a695e374c30a5933292a685f8569162f4292aba5aa096b08b56ca38a0a5e4ad27)
(br 97
(k 6 20 0x2fe12641a56a695f2c25884bc9529428a4ed4d27228cacae629aa0a3e4dc4fd5b2ae4ccbd829a958a52f656d472aaae949155272a98e3)
(br 113
(k 7 18 0x14f22c06b52d5f0a517e21d3b1062a6458931fc0a34dd6125e16d26e5254b2ae0b54ed25050ae2524ba9252aecd8528f62e6bf9222a64185fc528a4a3a2d54b3664ecad49c4744bc9e84748717a20d7129abe88eb6614656ab627a5342be2f44185090e3f8a347d330508ae94a12659ab620c10e22c65a5e5249b84388b0f65f95a6288f8bd2d61d416c8114a24c93952049ca147447a96146488832b61ecb7)
(k 8 21 0x1f44e899a3a0a629449c2c88e8a4a9a5289c91d13e1654124c24ea4a662a65497e15214d27a4745594a3154912f4c447d394ac4f48308913d4e45fd3125e47c4ccc511d0892665c4aa844a3a3149da920894cd79272a08998952725483596e15b4749d8a9564306a48bf2665654d097a629596618a28e2825255512f4acb32c429252895139274348a91121ac474b30a947cac8b128c1428f9492f43449382fd4729624e594a5a3a554b596d137545490492966359925e2aa296a493124abc817e59cb6a92a3a6617f6245d45c54b27aa494f25e958194d12a42c45bca69335241652f152628a894b266ac85493d2a24bca592b4e4cb))))
(k 1 0 0x0)))))))
(br 110
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 113
(br 105
(br 106
(k 7 17 0x9109308709353c952dea38aaabe49c04792914e9687d55423d57254bca460aa9292552d0851acc295d0fa1c4bc96e24255855499923634be96d5840aa8ea5952328e2dc952baa485ac909562a42aca49572345546d12a1f407523c37a5a1f4aba8e10e484a58ab16e4dc23d6b24c12d5649517b2ae2dc2ed491262554b48d250abaaa628cf)
(k 8 17 0x3442dd2523a5a85388e8b72d414a254bf4952306351d48c9713d16a123474b71a215628c3e85a96e47437a4a23a2ae50cd921c48c3652506b2d4850439a24682949323a1bc4dd2305f0b54948e96e4a8b08254a74949704a89aa465a97e93823a5286715559d3714620c6498e1521061262ae9ca5614a5da7a10e1762769e94aae84ed370a52aa14a5d93716aa192b47450c20d3d2c448c1960ec9ca7a4846f1460fa5f8ae89514f07f2846582e9b29e8a30a30fe2ecbf29454c2fca51464688e812690a9e5bc19a7a07a4857508711a4755915f28cab0852c49713d14317e4e51d0fe23a23a5f93219c2fc8331cc50234b598a25c358bf1a4af95725616b3149b10e0c712e468c524ea78810fa214cf))
(br 108
(k 8 23 0x284d517a13a24a504b297a284469565b868a9a2729a85e856a6e538c51370ad056a6e26c47942638539569d81574dca124a63aaa1214d4050cb74dcac96d49d3914e090a7236d2711e4187515a4ad252aa5a897a9605a815f1f45ead24a4a496a978834944b88d27a51c1b64ad2f13223ea594249c6296e31c53a3a08747492808fa4a24a979272d51d2dcb093d1322344a8912763e8494339872ce2d4638a74bc011d23c6d4944ea6a439564ed2712f1f40fa9789724e498db2b46297e0938fa5386b26e284aa892a3a25e638438c747c07d2144e88f85e95f1f4b517e9294911a5b81f525354c9)
(br 144
(br 106
(k 8 17 0x2aca596e1d4a8aaa15652c9195126a9e8bb0a58de2ac25452c7d16a2eca096e1322845b9521232555126aa2829eaa942ac80fa4dd3d5ecbc9592ca2d43aa4a2a65049697713f08b2bd4713f08b2bc2bc9b1b6b189aa662e216eb1a9629e36cbb13d15d51453c5586f4b5230bb0c648c495710378825582ad2d1d5592e408f2ec53a462542ed252e258c27a489631669b891942171244b509189e976514915052715712549cc90564968325e89715909fa5a5d8268e625c4105a1764b5bd12525ad484b8ba49c4e93d05d25a12a2a45d97a16b2ecab24ea284fd632e464c2ac9715e49c8f8c91f4c3)
(k 8 25 0x11d17e5b89f95a11e92830c5b8854945f8a149c0b74f5272f40ca928a10bf4dc468ad17a63825e5b93b13f32465a3a2bc938584b594323a32c57a7a5e82e26d8a716a564a2a5e9685082bd1d2d49d82751d50c5cd3d1b630c4f44dc2baaaa8630ca10e24e4bd0a13245449e88ea8628429c544af1bc2444d8f632455d6d17224e32c6481fcbd4dc9990e36cad31d2305546196a4e4c7055c639332762ec830e2254a398653c938b917e4953511a4f449c55c639862acbd19624e56815a4396b2fc5a87b15624a2f43e8928bd10e4a96e6482dd631725b45b49b97a96a3e12525c2e42dd3d50414216558c9f94f25d1d1634944fd450794ed3702ac499729e8b748c4748f11d2766389f8c72fc55c4953b16148c1566b5255cc4945b97318e5c91d055831c8326cada4655c9d84995a10e5d85d9724753d49cc5))
(br 99
(br 100
(k 8 18 0x8b266116116938b711e4ccbd0bda826789394e214a105049d92f23e528e21d42c94d06757b4fc1c51f25e2a64bd272f52503093633c9789988b14e13452a7a4949d16a24a2dc274cf10a2465a8ca0a796b0a62d492a4647422d3718c2a85f0aba464cc6912326c9795a36c28455caaa661162925549e975184555572b62ae9da8213325e5b45b9422aaa089995a9c81c53b0a948c194b719e0a55b4548b717a9784d92f2b52521c5fc14d2d57f2aa15292a7e29a9b887063294c3)
(br 97
(k 4 8 0x5296147d592ae5149b927)
(br 145
(br 109
(k 2 2 0x1f44dd1d)
(br 95
(k 6 11 0x13b08624ebd8af1270932e412218a56a4a15a9c83ba869d89da3a52827a15124d1f2944b24e50d4b0469722848b1391522b4cb)
(br 67
(k 7 19 0x13715eaa94226c5c89d15520c9384689e9431555240ec2e29b94957441852d5d23e4f4a497a25d611372666594225e2ba1f41649707d234a506311a4c8832e51d09ba665044e88323a4949da720a54e4c50474bd1361d92515e47c37819c348fa1bc4ed250a4a48cb0e224a4785283e94913622c26e4cc2912f0eca54740a4af1271c4474cb1271372953b28432c2d88b194194b915713724a2e54319623e9d92e08614c9286f20cad)
(k 8 17 0x528914948e85a85e95e1943795a344161575430aa9224744d9390aa23e1f8a197a5285286f2b4a114f181474b70a58c61bc3d93d20c28420d7149c09115a4e43d89b294498d14dcac943143022cad284af27206f15e508c551414f2763195e1ec8305ea8a4e49d9269e82d452a5e5b815a9788d12f20d3d16e52d27037832caf9672869b8c660c4f44b8ea4ec2bca189723e25e9b8fa528830b09425aa3a2e893826a4f46316e5282951d26c9d89ea4e0fa578bd11a508911a231499))))
(br 143
(k 8 19 0x8d050a9e2fc5a95e15a17a33c5a9410832845f8a553c0fe528990a7972498eaaa85c8a515a33c910a116a9c84dc1434dc9790e17e3d8fa4cc21ca101f47f5547516a5285a906032a4a528b915a1f4910b50928fa2745a94a9c857c52aaa524488b5093494bd0ad16a67a760b54944ec2b4294bf16a52d2524467a4e16a25e1ec0fa9795f05a9722853b2fca506b2f41acb71553142944682941cd2f57422c4397a06758533284264bf0a581fca14bc9306b2dcb509713b4f420c7b16a4bc5f8b7315370bd03e8932941ec49916534a49729682fc2e52d0f625ca52b51d)
(k 7 23 0x26e17e8e94223a2fc971b6564295410494a52fc14f2b4284bf2ae52893172244b391d4dc9f8bd19e57d3b09d9429994b16a1429685a95e0ada6e5097315e2d44f4475372729d814a57c5ca764d4579422fd412965b415a52a5a17eac94f4bc0a526e28ca694325e5092d0f6204ac8b51b65688d17e125244468751b62fd7110647527)))))
(k 1 0 0x0)))))
(k 1 0 0x0)))))))))))),
(br 113
(br 117
(k 8 23 0x214c133c9191b2ae2dc9b8c51be3b41be31cbd0c72624aca4a464fc16d37cbd262939371a23b4708b50873145cab20769252e2938990872dcc72561652b4a492516a294508a917249cdf19ea5821ccf12725a55ca6867a724cc989291274749189f2f49b8cb24a1432b4c70ad2dc6f8ed4f42dc24a4b82dd25214594a13145e89f15e4f42dcc726a4b42f4df0bd15537d1d1da908968a48a117a2a44e46096a196238e133c9492111b48c256b083e8b35545c93324e284df09716e62862a6e58827492a36054a365a8b108b0fe5e82d5274e4554cb33c474ad0ad0bd2849e92537c7685e94a4dcbf)
(br 114
(br 100
(k 6 16 0xe914a1d23686513e09f4c4528588cb54432d6d14d3a45c8e21311129a8fa09f52452afa2922ac4989114a2544f8b915452429d3114d3a43ea4e1966281f4538e29e88d86299654829c548c62e49d)
(br 95
(k 8 20 0x23a0cb26ea5a6223e4c53928a272a0854a8e15b2964d53723a1be5c9490a93a52d1532969493d14f23a57cac9392ae514b1a4a26e90835cc5ada5dcbd94b28a58cac93124aa1813152d1d47d3f11f05dccb244a91511fc9a89ba424a45451d28657d3b08f85ea961ec4a9352ce56ca493d4749b94316e4ec92a4602ba8626254b061d494852ca94ec2a43f0de27c2a54711f2625b89da6a5ac9195f46c3a415a4597a2545a89d12e05b25c4f89d4ec8f8b73142865e91b262504498af2924b49b94b0b947d27)
(br 90
(k 7 22 0x53448d212aa9d89293114124637d3b46c46c27c8d898a825b97d2be5ac378a524649c9493547ca48932964b45e8af09283b91f2e42662ad3124aa584f8791262c417298ada9688fac2296a784941fa3e4b4578930f22c49537c2469889111256cb094d1ec48c9911f18a5b8584968512d28f9312bea491b1828e937)
(br 85
(k 7 19 0x48c748505231234ecaf9212c69292925a52c9a89186f9724b4b395b2c23a49ea3a06f972988a718232c4a9611122b47495509f24662852d1d4953313312d3a49a92553ca486083a49a9391fca913124a4d8b78c14742723783f15e9089a8a9262a893f13e4a4af9234dc50527)
(br 75
(k 7 23 0x6593d2d23a4a49252be554a09212462c51f13119621453ca502dc6f96d272214b1242a192a584748166588df2fe5bc448914b442a4a16ea489d93247d1b11f2364e81bc4a9961d25485b4a546c6345496913e2cd1f0a52749292111b2c53704aa461f49694f026c7937c65890962494488e90ca988892924f51d01f496979122594df09683292d52cdf16e244afa3e1fc4d8bb26e8e91b2e49385b91b23e6288d8b682ea9a9b93d23a49cc1)
(br 160
(k 5 17 0x1769182752323e548df25a57ca79062cc538af0de29447cc117a11f48d37)
(br 55
(k 6 18 0x1361212442454b17a6f89f1768f8488bb48c448b10ad09b4dc9089f14e4754d07129648cb91234e42362b55f2ce3049f89d27653c48d1f0ad4dc578a71622948305c90699927)
(k 8 21 0x27215a13137c568aaa86264a526a0e2588891728f86fa3a0ad1311c54319f0c521467cad15909913e3b89e87b15a9d88d92526242abe24abf8a593b24a9f82ae98a728f88f9822bc2e4df20d230a185692516727c5b9065fc578df48cb794729e1069f837ca18b11726ba3e106999271434dd2d11f04d8b718a2f98f09e49c31c6ba3e4182dc538c118a418fe1062e4569be13b37ca189d17a4e43397f162a78af16c48c3f8a71620b718a2ec4c5391be9185b92712637cc115e29c588629524183f8af0c64b49382b54325a3ca6e28824c5c89b07212d1f26a4a43c8891512649c91d0831be0f220c4086ba3e568418952ec236418b71be2749911f2cd230a5906548a897a11b17c9292723a47cb113f23e608b993b31465))))))))
(br 111
(br 116
(k 1 0 0x0)
(br 118
(k 6 17 0x1560872c45ca3a15a90a460872e42acd54b412d17248c4992b5551d0ca504909492620b72be8e9272824acad2d42ad4b093a565f88f94b16249ca1)
(br 110
(k 5 13 0x9112b51ca59310631e4ac94327e4cc2552313d49c94925)
(br 106
(k 7 16 0xa1050d6b484c1850ab64a4b1a5a4ec5ac5ac3b89720c4ec2cc2cca15acd70a1244c589d9562ed1f12d2aab495f0b4a7a1522645e93155420cb90aaa4228e9e9422d64ec1ac951554849f0b90af554988712ec2a62cc4fa7a2aa9095612a28e276509514f451caca423ca461594845dcad9425fc9d853c9d92a91891ada27ab0852a5252498a822aa346988b92d421c4a83883789b2ac918b924527)
(br 90
(k 6 16 0xee49c4e97220453c3e8b715a172a39274840ee5c85c8f649c24e5ca562b4bf0f22c44ec4b8488b084b85b0ee2b45daa2218308912f44e82a89d25a48cb09628f85c94949c5b92a8e941)
(br 147
(k 6 17 0x2c51f25a484488652920810ab52c48a3e61447d7911f53c2945582f57948d4306525aa48b4a4a484b9149162484b09251e405f9728fae2604b089fa4a48483474a08a1)
(br 143
(k 8 24 0x12a24a4c49d1e45c89b16e2ec0e21bcbd0388951e4830fa4f4a515e2044c4599210ca55499039916214b1025c21c9d0d65c8790b92942764a9628ea460710d6b585984e84a9224a49892d26a5c85c94a1721312f4990ea1f44a8e28e8cb0968e23c823a1e92a04587a8e8a513a0b20f5692e432a5c9230aa1f4c29650e24c4510f2172969624f49297e246058887087214358bf08711c3f9b734e59d1d0f44188e9222ecb92ae5dc2ca4884735cab09f92d066d4935cbb88727251c3aada5e8b0ae617a4a9552d259c9e866cd710e59c4b8b728ea58524d725a5f833614b66c66d6d2aaa989fa7627e179ae2da3297a276b98cda5a51c3e9350ea215310b92629184596250848cb91ae5481635949d83889553ca1848a4a2a269d311691ccd70d71422acc38b94b4bd2ce51c5b9231620531725f85e88109361c12a5c85351c9d81165c95663c279531069190e0fe5b821c379651e424d310e66ba3a31cad)
(k 7 20 0xaa9724c452959132274588ab28613f13a52c5944b5791664b86b1562f24d5312b212a5f97214f12d2dc9f84f81ca56a397231d550a397e2f4a5025a9892e53c5297212e2dcbf0f2588116428ab27e2f4c384b94b17a4fd2d2e412b2f4b92de1acb58ab2964fc3b97e31d4347425a4e49da565088e93b11d2f42547915655d250b892b61cbb8c74f451ca90ab014c83286a397a31cbb8b70bd1692acb12ae284ad))))))))
(br 99
(br 100
(k 8 15 0x1825282724d9273049a9510ce1b53d16e14229e548bb17229c4f89b27e4d493a9a14d22425c4748f122318a509da3a3049b14d24a3a5270852a4b50a5a9a11e92835a6e4ecb78494b70b717b4dd4d23a9f82925096e9c8478c18a996b09b2965c8bb5341ad252dc4f4929354e51f08f8a127e2257909b90a1722851f296a4842a4a8d8d7047a4a20c538ce8b6a9648c24e4fd4b4f4a116d08da3e55c5ba9220ca785f4dcc1274246508b684e91b14e4e46f07e9b8ac821d592144d96f2464784295909b14d1bca10b762c52ce914e08b0511b4a12ae1369d8929552e649c9190a17726c6723c104a94fc53ce70a90458da154a110a2ae46c2dd55116274a888d8b29b93e26a6b845822d6d30426d250a918c8d89caa210a1428d873847ad6358b89365b8609212a2504a4a6a15754d2747cad)
(br 116
(k 7 23 0x26650c93a7e1c22761421b43a9355241f54300ea60ab2a49352422e4ad1255352752cb50a183987b10e10ebf8239161fc3b8a591e15a1825090611616a488851a4a8829902a482bc914949e8a749c52441a661822929f9432de236284a894357cab9332aa384974b4678d709713b2a45b94f0a94cce7)
(br 141
(k 6 21 0x5e86316e39d1f24e17a39d2d21c284b9246ac80835f4524932b2494bd0ca1b40ce5093a2dc2848521c30426ce70ca20c6795a16e5c9230508b93045b88f25c52a96344708b5)
(br 109
(k 1 0 0x0)
(br 144
(k 7 14 0x9c85c98213a4b8e11da1273045d93b076a964eca09692aa4e4ad0a198249c5b8e149424c568409765c96a1525545a8a11762dce747c2861429b95a2dc2ae56850ad61372849da861432849da7223a50c9d9394f421cb930523)
(k 8 20 0x23e0608a98e74cc28460a76ac85696e15aa1a3e041a3eac93924e4949b84e5591822dc9baae9189921c0ad49ca78bd12748c2e416e5c95a136608e147c768609ce4380a5474489330b549cab9726093911e2246885c811cab823c9126e4d9391392a403f2751d14a5ba3e609452840b503496a15241ab221cc107f1824081a46093913650ca12f4284a516e8f95a13b1822dc708ac8a633c9b97729e1769396a3b4a2a4a060a3e5b8b68b72b49494911f1829283f8e14ec9995739c6b52c0439821bc7d14a2aa0832f539137494ad48c9a8b928649c5b84dcbd2ae0ad48d390b693f2b611d47d4b1742b5572762b248d3315521c48c57d574b453ccf04ed6d47c9a89190e16ea69572669b850d2329a55d27304a108704741d4a1a46286939424b43e94117447d551226092e0a6a764b4919392b46b9a218207e5b9ce3853d))))))
(br 141
(br 95
(k 1 0 0x0)
(br 103
(k 4 9 0x2841429987f28a60c8e8ad254164b5)
(br 93
(br 115
(k 7 20 0x1711f0de48c8728a08921caf12d152588b52661fc0a921c4b89d384508b107f514285390e12d46084a0be2bc4b87f12b1bc264e931e19825d2d27212e608b526620806d4b4a49252724cc5395a2dc3d9591164e89e0fe172968c116a2c43785aa3e4cc5d11f15e284539474844843a4ad17a5348e89d0b691d2aa5f521174278c14fc26c3155d16d2a496844a3e2f4608b10b125c2f4af0c5274378a50830e2508a715a3c895)
(k 8 21 0x5d42dc48c4fa42a2848d212aa14525c4190eae8564929312cea28a0a424e8a484baaaa698a29a13e64a3e06489f2ba8f93f2d53511f2b424e569251d23045ca5a27e25a3c95528a2d4918952f408349d2d1270ee928929451e45149d11f53c5089696e25452896a4651c2f53f12e578a71210b91124945644a4214872e4494528f2968c525c2dc2ae6354926655429296aa216e6094d09149457d352d212747d4128a484972545a8db14d242649aa15e3143b8a517a27c2bca1276554524708b92762f4b51432462f45aa9624249d4707096e968a727e3251d))
(br 115
(k 8 21 0x16e4794323e1dc3793f15e2a414b4dc47a3a514589590aca569092309351ca18971214fc1e5391672de55ca389d23e15720c974b4e108f8b623e4ba6a11f2a438916095a421d29c847a5a0952bc51c8f4744acb93844588e87518c2553f16e4d4730578251594fcbbaca26e4d49697717a4ec9f91d5444e4568c95bc1b49692326a4745293b17a1c8908568a8a3a4a887192b3821d512b22de908b7aca2bc9f8e9684296324aca3a4d496979272af89f9252465dc9988f15e2b6b793b2ae4dc3255f0c92425b864a6a12e96b1a24657c9d87089cabe50d1d2ae2f49693f26a3088e8ea08f4745693f27220c9d12d24222c9d93547c7f)
(k 8 21 0x15a3452d17a2545294d28a5545b93f15725223e07d4dca68730db49cb715a5a8a513a28a4845a97a14d2553f0bd11f2d52d0db25c918871929285094e09a906344a10a91d4b687d16d041aaa12e12e4884195eb38a18ea9693525413a2f49395d59415e4a8ea5e525047c8313a15e50841828461554a4ab22aa3aa5a1222854109d4948714711f17a17a16e419352845a9255542c8a18ea1630b50d52d2d24dc9f9350fa494919729089b86f36c4fcc935436c1d25687497a29450a4e16e9180fe9b8a12be5b96a16e4382b54b16e478274b716aa38a71924fd1d)))))
(k 7 19 0x5789d14e24607d47c514a12762ecc916a768ae8a7a7a49c1169f836c971bc091284938ba1f4af4dc5d86d06f1472bc3e849d4f4a52309b94247c9d14113706f1f44e923244aa9560aaaba508b90a1274b50bb32460c4cc4d52355447cb90911832e4a2a8e5c42f614725d434f4aa8b558c25c2687109aaaa50ab24952d3544fc5784a92349c5387317647c3f97a47452ce7))))))
(br 115
(br 109
(br 98
(k 6 19 0x2a42cc292ad858a9a5488b0a11624ba524ec5289987f1292744bd3b256a082cc4b9028e9be106514bb0a29be2ec54aba15937d512424dc5c8a683d89912ead9232622e4e5)
(k 8 23 0x2862865bc7514d11a4d95b34c5d93324212114e919d62fca782bc8f09b2b629cb78bb28ca78959d64ccbd2be047a8655c92a4231d37016e28cb6a42474b948d2f037c4796b2c220d2114611e978bf14e7581d690a5e574ab94d2964b53728a1d6999252c423a7595a09c86d1392f40ea4ca4a132469721464a8bb08d29c5bcb70a68ba11e28cc396f07b50cbd0be29c5b88d28428ca934c11228c9293634cc709b2b458a3e04794d26cad1966482c45c9231064cc53ca70b94dc4dc9b4844cc9494d0812b4cb05744b4a90811521945ca725193620c1465c9252242949509d14328d2f14d05ea7251854a62538b30b113a1025e93529a2724b44b4a3081515290a52e46395a14a2a44c8b10c75349a858a624a43d8ad9660fe4e451a465ba3e72850cd33b42b4dd))
(br 107
(k 8 21 0x28c449752c61169b8a593f50c0fea197627697a3e0fe9588f8958992724e88f5941329084fc952d42f4b11215249c84f41fc18c9b93f1b49e8b52f61c4bd4e4748e124216e50c9b8a507f2f427a5e8e929c4849d0e23842b24e49b9763a53554414a9a83894e09d14e3887913204e9164489909d4fcb706d0ee14627899041b1a9f92b0990a52ec8b1fc29c9a82b8528da2647f2f52147c5442a23797a09d2f53516e384b13041625b87f0de4d4458ad1ba9489f98a8d8978978b7272949251212642f4c126a0558ad2244797a3a429c5e939095484c146cd3)
(br 141
(br 99
(k 8 18 0x54cad02a4b147c2a52b15f3948ea623742f45948f85b8a123e4ec7711f24a5284a96225628c4a91e9880ee8e95251ca688f1626253730411e8e9592b61374c4ad2a6534a38dd162a481fcbd1464d860804f304834bc9d89b2f48e8dd4e42a45e8ad10217a50823cad0951312c4aa96a16a37c4794220c2d49b4ac6e8e54a44e411e94a5662cbc9372aa0bcaa25789b65c2a58912f15723d7b1ca11ea491f1a664811a588a951cb58810a8962284548549125ac40ae212e22c94895152ac8c9054abe1523fa3a748e1)
(br 114
(br 111
(k 1 0 0x0)
(br 112
(br 95
(k 6 13 0xfa1dcad05619c3f8b10692721e4908c9172254850932342c4ab13116e11a3d952048d671ecb50c52149b013891a8655d672be0fe2555b2620f62a45a8bd1dca3)
(k 8 20 0x25e13c4a4630bda5e3f894aa60b718cb3b5e1364c4978ee25e1fca986309e25c7109b05f0ec3184f1f448cadb3e09517c890771bc534979532b62249aa3e0774bcb382f0474951fd5f63c2a617c7f2624bc59c9197b346214bb93126caf84b876bf859c3b06e2ac51825c6f26c47c3f06f13c26c518ee23e4495f0b74bcbd9535bc1625a4951562ec3d88d13227412a3f95232483169048d4326e51c6f0494bc7712f0ec5b88f8b754cbd847c9284e52328c6f0f64d4bf894abe2dd671bd15f2142151f34610a978fe5682f85b8a6a5a319212724a42b6304631474949496724615b48c17d472524bc3384ebf811296a5e485530675bc4bc4b89e051ace26d6f0970ec5a4630a3126272b39821fc6f08e92530444abe1295351f2e425c4f56124250cc5))
(k 8 18 0x9485155b3144847757c2625249c9292ceaf8ad50cc7829d310853245b8b91465f89b26e152152538548b394e3acbf31e1123044c85194a3156d0a90a93045f98f26e52c7587211226e608eb29a3284e89e658518eb192484588b92461b56f04a4b79526583d8b788916f324134a532c32d8f2622b5350b794d0a935e3256717d54ccb09718c32dbf50c0d2949360b52a45396e1963f8de060aaa2942a5371d66592927a26e988b94bc4c4628950c12664bccb136324cd13b04b9394d4a18a192a2e4286948bf1622e52d3251f)))
(br 98
(k 5 18 0x145132b288d0cb09325632c812c432d213345792d0b12848e8b91d24a4758bb0908ee708df)
(br 94
(k 8 22 0x26c52cad0568831fc5484491e1430792b47f574184224754841fc97a728f82523b8ab1521fc52a3e21c338990de2bc1e4ad1365d892826c9d09b0a12c42f12a4fd3d0a726a4e44a925098921099304a71211ec29c8f14225426c6093a9eace04ca422c5471365d89c9314cc11229d351622764d43889c8a928e624af97d12e234a714613225c9b0508c15dc8f484a689d8aca7e98a3e6681e48f94927a2c53513625e98a5613612a23c8f982154304468da1e4a285d8a12d42b4af0438a328a48c9a89b106484bb25e51c9e8b116a548388b515e20c44a521824e9c22fc09a8fe98a3e52428d3305687d1fcb12866e8df)
(br 84
(br 101
(k 7 17 0x66a925148e9532564c49085dd435349a8ab0fa147192b389599a5549894e2243342e4aa8a18cd1440f44a8cd3049d29a12a0fa6694e1325a8ab1c23253d0df4a41f427e41a8e2fe1064e889554b38558830328b22043485f274c114a2864684c83f0c62ac9999a02f9291d6958aaa9a2563289617f2aa258465a8668ce324b1)
(br 111
(k 1 0 0x0)
(br 112
(k 8 22 0x518ad8a894659444a7e9a91d00ecad21c4fca34a4285470bf8b94d4e90e91294fd6f0e926e2525bcb94845242524d4ad1729f92313c24c24c8e89e0fea384d93f1422253509b1354fc3f16eaf810e4297251c4c84d8f22845f2ec3a4b125e2fc1729689f9312da4e4a38b4a5a06d21c4e8b1169225352ec2e41fcc126a908498b60be4c4a396a25d1f05a4a385f27e4e8790ca3249523e2fc50a7a043a6a20c919292b41e4a11625249093d17e254af)
(k 8 23 0x9ea5aa48989333342c427a3e8cd0470305474e4cd2764f5670cd284a72622e474a6a25a4e82469a860a8e4ec50a7a12aa1a42054c4493b14220521162608c9334335512562be4ed3116a2e474a3e2ec94813d4bc988979d20beaf897a6e2bc1d42b99a9a8990c11d2ac8182aaa6a2eca893127a9094e2942ed431352422647705d8e94d4908a526c2b415d4d3243051f05455b4d46492f23e949a624226409951d670a3a722429ea6a539331a609999a9a91f50c5291d2521dcad9372569f8bf))))
(k 8 27 0x2c228405d8cd0956f147614a725a1f4b0864ab20eaa1864926544c10cd4c41766093125a7491f13a1929485d849902102609491d24b48f89d2e41e45c8891922ac94996192588df12937470866823d350a593a3122a2459623f832cb137424c7114e2dc254998b727229cc904f334162254dd14a56474a3e60929047aa2304669353ac5d8df15123e51c8e9c29584d89904a982234d316a4ac5f91d0cd14e254468992521825a99604b8c147c448bb14e6692b23a50834c284409432fa5c4751766092b2947484cc930d34a45388f9762749691d2e423434cb50a12544a51f1763a4528ee06310e65841a521dc9b84493624a8f8bf14e2543a8bb1725882da9789d23a48c5d8cb162609c21822d46693313d4d432c9b1514dc948bf17647c8b1be37521))))))
(br 142
(k 8 29 0x2b627e152af9590a91fc1fc1fc6b0c129ead96e9589591e748152959d29989b26e2945a82a225e23c934ad2915155c60849a8215a9c9922f42ba27e5b9824ac256609525851f31c5c8cb0a6853cab26e9997f0fe1492a52f2c612f2aca4aba0ab4cd511374fccb23e2c232d392821892a53114f4849d8b925231ce50e548c17228ce513a4ac5a8bb25a25ce119e0cb152959290b531ceb18a0bb1267583c93f47c484c51ca1212a29984d4bd1714fc5c4e51022ce94a3e5241028fa5609b2cc8f8bb1434eca692b314b91d26f8dd)
(br 143
(br 112
(k 1 1 0xe5)
(br 116
(k 1 0 0x0)
(br 100
(k 5 11 0x57ca6a6a6689a9ca14b4e5290a288f304d3069a6697866a4a14d2961b49d99aa981252dd4b54cc7)
(br 105
(k 8 23 0x14516a6095b0ba9785092f1ac519da26c133276564aea5e2869c8508c152cb79da1acad14725e4e47909d9da668214ad14a4a89909706349995a4943987a20c308cd12e1422b5392246f89c9460a30d60f4ad0979da5089708315a4a98204daa6224ad12e4e4419325e82765c4a3aba5e85e947252b182de408b78c251c5197a16f2f56354caa82765eace18c9994b4e4b90bd14e12928a4dc4a94d3b4ad16e5483f93706f98259c12a5eaba4cca10e22244d8448c12b43c89916a3345c8a92ec12551cb29412524bc7505b9254ec3189291666cd190655426c559632524bc3353b54c4bd330b0a8e13b304a08bd64cb18cf2866154b03da765042f44c89b172a18b725237cbb48414a14a2b6ac97a182998b512f3b4ad056b26a389ea72638e5)
(k 8 27 0x6f8f24fc22c09245889564998a927e638e518a3742722045495d63cc285527e54c3f856a7651c0a52b49ca5e51d310548b116e978479da54c4bd3b1455349f9334ac6684e4c72829281429d8ab514c59252c22a4408952a64c5351414b457cdd13b3946f98219a1253345e95912a0a31392f45d895335350b726a988b3152394c11be33c62a462724ec9589aa5a12a1465eade1565d96327e141335332a22cc728df50c37cb90df0df4b49d92b1420a92564f49f8b937c9786f840a56a184ad2327e4b4aaa962565a8bb3149c8a31ba395290bb1525544e45a89c976264548c14ec16e1420fe3b47727a609531394ecc72c64fc5d9331329594306084c89d5842a4b727e0bab18b14ec304b09464942842727688128254c2645492a6083056f2242552d08926c284cf0bb4fd433344ac4e4a129650c4c9be39437c9f9722aa3949d98a37521)))))
(br 144
(k 8 27 0x1a62464cca8a5e2f45892b1da0a5a56266419da27208732c670cb12c4fc831331d45e93b48c52d513045d825e0ee60a565c49c8ab1762cca59da54c948a92824ec5e89b142638589be28612f0fa659824ec588bd17248ce51431324e4448b11a612f264e52563a4cf02340ce95916658a316e214b10ea2ec0c621c811664d42c4a90cb33c3a8bb274508a50959622ec979be1be6385197a7582542c42c525284106a194565c24aa189514ec589c85da86b993f18e14e2556751c246214a593b16ea39361629585098908f3041825e8810c12564a84d8b123d4312529c162a1ac21d64aca9a729e86992327628608f50c5a53b584a097d28a11ea493d10260860a5614e30447a72286929da2862822345386d16252455a7a27e2c4918a72565499625e16726ca333ccd0e53841ca2aa50494a866f87299613f32ccd0e52ecb19371c2628dd)
(br 145
(k 8 25 0x27e659d619ea58971462bc5d9392ae4cc968c503493a2a452cb198a24caa84597618a19c5d96a129274a68751262845d91a1723145d94a17e2e4990c55040b32a5292b42569493d06732c5c8948ad2cc5d8952c49a82c5292825549a8bf24a5e9312726f82a4a726611e988284c112a4c454906143305390bd26c12aa08588c54c49c8cf4ac264629470c54fc2752b32c2762d65791e11e4e8a309d4b45a4a11527699a1362fc599373946e84b53d08f1414945696f3b4ab8c513717272857a52648e100ad4d56f225290979366786692604d97a5d88f2924a8ad94e252548a68bd03047f4dcbb51c29c59c97a6a2f447a66394d3)
(br 146
(k 8 24 0x731294bd4314b26a9981e84f2b4e51a64e45e93b25a37c95814e14e47a724ac29d411362c428ea1a625e8811ca2861344a996668eb1ba08f25a28c950ee204699921d62749792d08d3945b8af0aa26c6e8df2cc0b5982478b72b220c498a314e14e18264a822544d83043d91e1cc4e9124fccd1ba09b324b12622ec948cb3b4708959411a63ac29e0fe2962144082b2968b315ec59531555f15f2962965a96e2fa4a53f4acb112b4cce91361422a61d5710572ea4d8a98b79d2588468cd524608b893b08b0948d63a54f13652c9daf606b54d4725e2920a32bc9794f1ac9d95b55c214578c11575fc1ad3b28e4bd2b2dc69992384c7)
(br 148
(k 8 25 0xad88310e408ad0ad24c748b114b32c3144ad7d2824d449a664eca39be4e4968bb1c2374648224a88234b701ad572dc6110216eac97d08d214b14ac15a979661661020da56a56508a884796e5a84bc22ca48935ec5c55b5b4a58a985c46b4eca38af12606b5ecabab60e953d4b2dc5ec748458bf94f5445796e0b10b12348b15e56a5629611e2357b14d5bc630b72a623ca49366483025856d235331da3745e8958a492b2b49d87b27e58451856cc94bc999312a429a4e44d824cb728414254d7b4bc53549324524a34dc7098e2720b48c68a25494d1022e698a6612f2d40514fd3329a5495550c02c87d4fc7b2a4a994f4dc29a9994f13a2b4aa852d754bc9a91214d53cc932c9d8bd1621326785197231c709ca01b18e54c2388919e4c4ad1322d45c9351ca69816665856c419422f4df1762bc1645993a03f96220ccb0e22646f8872a44bca598a29d2b26e34ceb)
(br 149
(br 112
(k 1 0 0x0)
(br 100
(k 5 16 0x4cc3a430e55c9ba765fca58572dc578a90a79d24cc54a8e24c2723a8932b22c52f056a724d98e13333535)
(br 110
(k 1 0 0x0)
(br 102
(k 6 18 0x2c5312f4499390b10a989c956514b294e9a94316e28a4984a93a15e2f48130409d5f53d28a28a9793927654ca9027253a6a6089b10a2dc5692d1625d829c999626285052d3b4678c7)
(k 8 31 0xa885f2b66348d1512b43e8952ba51455c1443fad205791a419520a920c670faa69d204b8fe0fe25c830a58baaf65b85bb124a8a8ab67496d1522742b48d136ac8aa90215a5298e0ac846ab6159214833a45289b31c549652669e874833aaf8748748b71b525454abe235590be8ae8a9534e9624b681fce916ea898e50cb114a5c52d13218e5e811a5645eca39872ae1cca596e0952dca92a2749622f452a9208d04692d166589522be4789b1422ca568b531ca68bd4c4769352821513a539172314314a49412722a45c8e937c19e75852c29ca90c193aa88cf3ac249330eb2e4b114a0439d658d5129633c9995a3a4628274eb25c3ac678ad0fe1d63396a1d69c86283f89d15612cb137c9b99613a11207f5644b94f15e22cb71562a4568cb2da1d64b5510a918c389432c41fd411da08f156768934e43b4af858952544a18934c49a8a717637cc1)))))
(br 150
(k 6 15 0x5485b8678e550c6f93525e5884789a9a67484084195231c529822664ec6993725e4c4ed172040a926686695208f3b4d31660ada82554d496d2921622dce914926c4e4a954cc70a326a728c5324394e1)
(br 151
(k 8 26 0xfe6393926a5242f5670a59ca4e466996196b193704e55516659cbc9492a24d5330e518a4c8df56c53c26672996a98394998a532c6e8c519a4486583324c84c8aeab6615490c12046788932ce51bea1831c65982588a194213515552c598c52ba286c28569824f4a293909eafa584a28ab04ca7e9999a658df08731ca90328bd18a224498952d633ca58c114e668df2b6554a9939052ca932c9c9ca988394c50c13353b1371ca69858820d4d1a65157308d56c9c96726650c5f89b26e29c609d22e40a93b4d316a2bc9c8891262cca985c4608a12dcb68ad96b544c7162334a48c5324708eb)
(k 7 25 0x588e91724ec758c91da51c6093907298a4f4535490669965493b07298ab089eaa22945e8ed0cb4d45094727230432d4129e2c45c828a4d45493712a698b311224cc10d328c4c9391ca26e6586098e648524c73a5331c229a304a18a90a926e29c11a5349b9ca9985491227a4cc9f8872c46784cce5314cb0549962c4ac94129623ca38bd27637c991423ac698e91da38531)))))))))))))
(br 117
(br 101
(br 118
(k 1 0 0x0)
(br 103
(br 111
(k 2 2 0x3e8bd)
(br 163
(k 8 14 0x3717e256194588ac9614742e52d09746c90aaa1722fc9688da562aa61d2706550499a6a1462fd2503393d46c19cd7a4e4cc91812cb983497eaaa560ce152588938a94ac370770b919c4d05f8b149c9992320cb50551272564e92309396a13a588e95440fe93af616a388538bf2a470a7e09d93ab996127a4e49994509d49490ad611b32e9a945151152918a284589f17e32eac8ca50c90a4e11b2d46317526ab5821d2727e2fca0822d1b4d449c27e9397e9d8531511dc9084fa7aaa85a94127e3a45c88d9512f22762e6bca4e50c54496a6aaa9334acbd)
(k 7 14 0x1254ac7f12b05897e3f94521c5147105e90e9a88e83893559c21d772d43b85e94e05f97a538b52ce2ce959523841065884f8992925f8a91422e626a594bf2e421cc1139167474204832b21ac3d89c91d06b2a4b109588e5ac8e86312b2a4bf2d4194194b52b62725452b1430fe514b785d5731625646524259c5e52b09da56adaaa28a9985d4bf155194998a89334ad352f527)))
(br 108
(k 5 16 0x24a24a1251529f92f0b25f84496e1c4a3a3a4e81129aa4a2a4554b72d42569a9ba16a112548b73545c8e9)
(br 88
(k 7 19 0xe90e92f4908a916a13d13d4d40de2aa3a2345789a9ba3341ba5f88d0572bcb522c328a702444e8aa5f81ba4d460a8eaa883266938aa8ca24e21cb511a2aa5382a8b537cbd05c9be0a12f449c9d2fc9785e9ba5245a88d0b3a7a9a845a42ba811d3d11229ca905e8a719a9a85c86549c318a927e37c4396695945)
(k 8 23 0x16a26a25c2a42da9e97a4f84f96e11a379aa23c6f8598b915250c5f85993b1c246c9191d182334328b509a9aa09f334a5933524918c116a2fd251729e84d42d44fcb92fc51cdf4f44d492a4e2bc21c4bd3b19a6aa56087355211491664b49a92b12f564dd054a7a2aa5c97a4e8548bd12547421cd51214f45784e8e12dc05189d2f55526aa3945266494bf12b14d2cc4c89e97a668335252724b49a91b28649c5345e9434ac3b89593d2040d21453d17a59899374a709e97a07d28428a106979422bca78448de4d5552da19b4fc9087d25a9e9aa16d4ac5b87f3340a71aa9a8fa4eca18af02c949334409351325b9332461aa9789a8d525e50c57a56224508aa952166708bf18226a234548b72d52513d19a2b22fca3826a66a8e4fd3d25e4f8b50b30bf4ac8b0a71dc14e9a97a24a4d45996e49cdd4a429ce9)))))
(br 95
(br 142
(k 8 31 0xa12562c49988f50c9f81f45183e84d13e14e2c90a2949c85893b0ee29c21c5e8c394e5485394a4c88909d9525a85e9426785399a1c51b0a94bc13a9b96e25e5684d4594cd2a20a65499e55c5792f15a9284e8d896708a4f4cb9732fe56c32a67a6e04c99e8da561e43897a0af99e8d9652725a85199a2dc97833c4c8854ecc096519a928772ae4b456a4e162698ed0bd19a33c769c219e2dcab92b1461f44293927e3345e9b2097a4e2d4d926a4dca188b0bd2c45b89e9664a46d8d31da6e80cf275354c41372753124e51832a723346e8ed1271ba3a8550a32943888d93f24e4e46e91e6885493f2b64f42365487f27e5e92916e26e2f42953b344344d32ae4bc569d21da3a4df)
(k 8 24 0x256129256388750aa256588b714e36c9d896a6e1b65e93f05b93336c9b92b2be49c5487f26a97a361b66c8d312f37c2f4539c21ba0b32364ad290fe29d492762845e8d93347484192b16214726e54a361529089584dd1b13e59c2382aa564b850d2b18ca78a788da6e5144dd2b2a4bd1c209b9525292b1c229d3f0ab3344e92733c043a5e5ea6a27604fa6a4e891116294bd13b1312c62949ca6a2845793251d1b0e213a4784c92928e2628d94327a4dcdd09f9324bc2525ea6e2ca9889b8e20cf2ce4bca3a3642a5a032a6229c42856d31042a629ea4e2529b97a294a309ea5e17a8d8a50e26685e9d2688ed))
(br 89
(br 109
(k 6 13 0xc10c1474908548c11543053911d5541ba50c5e8af28e4dd5546c46c990c14d492819a8d9454ec3b93323a3b49a92d2dc4b4df)
(br 104
(k 6 21 0x46c6aab215e29e51c1a49f88f05e8d2a387f2b6579062449c8ad4844e46aa4e52c4f8538c53a43a53d042a6a66898a3a31c29256959182334dd)
(br 118
(k 1 0 0x0)
(br 112
(k 5 14 0x1b21424ec5ba7a236928a72ce4b4a58b124209112e4947f14e4fcc50892bc4dd1d)
(br 142
(k 6 18 0xb71474e44cc4ac792ca4d4a8ab226698858a5249451ccd05355b28a07eb893517a4986b08f4a42724992915e3f8668b102d2dca74f454c9f92b3a4dd18e2244e8d9)
(br 110
(k 7 16 0x4a43a49496229a0f25e8ab13524a748588bd0b110a418b51d294a7a8d82362f4931629e8e92ce2e829e4b493ae615e428b52b674848a620eeb3874a6e0972c52b31423c588792564f4a1ab22624dc958ad2864f4928d627a2d2468a394a4e416316e928a12ae26a8db52236529274a4cd)
(br 99
(k 6 20 0x15e2d4e94d429ca12664dc15274a9a4eca0849ce92622d44d48929621c9b87d4a43548324a5544894714a2b4588b9)
(k 8 25 0x4f5210364364930931654d412694829a6ab98d9214a38a514f46c25c4691210a3899a2b41b4e93144f82fe2ca2954f11a2a62944694f14ccd08d21cb387713f3a4b098a29651d2708d04f8a1364a54849993d15a46cb7132928af12128e594a88a90958ab94e929492b202ca360b2938e2236349470358d2928790852564ec8905593aa48928a70fa2249309f4cc90a7a27a74a6a0f224c5d44989f16e19c4e841841857952234a70ce27c5ba420f221c90a4e5084f88da7a1069594713a9884e8a133410a9a8468a393e23c46c931522dc214a74f43586685913e4391206f15e5386b11674810e5486b0fa28a9589f19a0f24e8358931522849d91a2da5ba7a92a522422de2da4f5292564ec0e2a69422252724a6c87483a5472bc51c94a4216d24257a7e1d29598a6a8749720928488ad1522e4208832956529a2f49498a102a8943062a5295933262564588e927a4d4df))))))))
(br 83
(br 109
(k 6 22 0x294518fe2720691fc5ea9e3a97f08359c1fc3d88e07f23c550a54ad1b28a2b4469353749092305b95a1623451b2ae2f44ea3a494768c7)
(br 116
(k 7 20 0xbd4cc4dc8d29e2bc13705325c776dc14d5b34613caf84e54f5ec4fa360a32f527131314314d316e2ce17a2344954d314d91272b44c49992d23626a8e92913e6e86998e25a5143b9352a24f404692e1d450a42a38bb2f49986d1520ee938244672a26882a94f11a26a4cca92422a24b49a88d49cc704698e3452913d27cd5)
(br 104
(k 8 21 0x28e2529f8bdae650c4f967246315591da2b48e94b0ad19e0ad08533cc121c3b462a720e64ccd54c44e45684299e3b53d23613933c3b9351da354a309fa3651c6394924e1220ce1529faaa2ec1bcafa8e30e2f4af0532be278a496309d5554f3542f49695a4f425a152525550b21569a9aa31c28ccf23a3b53109394314f51cd527a4fc56851cd527e15e9c8348c523a3b4494c450d330ad59c6b48409a9829396111a4744e8af26e2b53111b314ab8628bd4e4a18c71e418298869236272264bd15a55ccd0c11351e48d8cd13d2368e88e97a4a4dd)
(br 110
(k 7 19 0x1230bd1310bd1e4c10791334dd3913729a5180f29c86b256224ad13e2846ca7a2dc27a4acbd26652d4347417a51826e8e8ad2aa4d49597a9c8b7182588a193913f27d2903a8af07717511a58d2b28c1462e48d18a209670baac64d46296216cbd46c27d2504d52523a4ac9f334354c7)
(k 8 32 0x1c4a91270bd13e90a626242f47d18a9a85eaf20e2494992922244f55912b16d26a11219b4f44883d2842a49a95f2f51b11b2dc2445ea4e1b48704fca92562563594213d11a5493516e27816e5c4958734f43e95d2be23496965285790a79521cc9696555417a508ee1b52104f4b2a425246088728498854a4a2249f14714a4d44d55517a628c74a42345e99e12e28c549621354e45d9b21594f41f410a46942948b71294843692518a5046799a24a4ac9c8cd48c2c4d315a12333cb905684093f494c52621469494d13a4d44f8bd16e4f4292938224a92ea439aa16e49456a46056a4a2dcc548428e9299e334e103b99e8e8ed)))))
(br 71
(br 98
(k 7 23 0x24ca30d6246256518ea12c4199e1e44394b15a4bc578b7091a924e4bc94111a4accd0cd11a9081429584991a14ccd14622c3b95b29e948a8891a526f8938949b233c95a6226e6e86e94f3a426e579a20f225a74857a6a494349890794a44bcd90e91b2b383c8dd2521229aa4225e102bc8e921cd5)
(k 8 25 0x9d0db1621fcad1a69789f00a525250a3a56ca79452c4639b65b8b527e364938cd1be09989892b2426384593a9795a364949aa236678ed26a19e1b2928c716a37c33ce11da5c810e608a333c4e4a515a4bc31caf0751212ec2ec9d0912841aca507158c2bc4852f1562ec2e890894956284870611e48312705f4844195a6a8678a515a31d1d11b27c769a214f27c4c4939293440f2a6a3a46c4d476a4a11d26e55ca092f2924a4d10d24d45892d15ea188e85852d1572bc9b8a150c1824e537292ad88e8ee1424b43b93553cdb3742364aca52422c49692525e12e468d323a11a638af16e49c34cad06aa4253c9893d26a6c8948ab15a46c2952727a15a9b91d13e6886a96a374e9))
(br 149
(k 8 26 0x9ea523b49a92323a36c0ee2be13e929aa2c4ad2363849a87f1a63b52f24e05d95a6a8bd10e2c4708d331c4b8948ed12e668d90d537c25e6d8ed2e41354f4b933c2ce53c59c3054720c3589713b4dc137106a68c723a5085c8a50a1304a093510a3b89a8a51624489a8639065791a4b428a4b97308e5fc3f8a30be56c25d3713720c2863ba7e13eaf84fa9e5e99e4bc5a8ad24e04d112cb9aa4a4484d93a426e20cb7897a921aa06b52c811162a5252b651c9895e2524b87f0a080fe3ba5e2523588752cb3a4a2521aca31626f8979a64cc0bd0dc52a7246c3b88333c6686a9d26289681e51d2722b4db17a22c13e8ea6609b8fe106938a14744b89d1be5884f51d48c26a8e9b23b426e5097317a2a24bc7710611d20c970545732b6a3897494a49772469481bea594a2f45a8cd1621ac52caf1266286689d1462665e83f962106628db09492e14a6d92718a3b8df46cdd)
(br 155
(br 59
(k 8 29 0x928152aeaa250cc72920fc499aa17c9f95a49c9a92323a46c699290bd2366d8d90fe3a4768489390968ad24a5087f24211b2bc911262b64bc4956f17651c4987f28c25e8d92525ce108d14224ca385f27e4381254842ca9095128ea09750bb4b44b85f1e5790d22246c9350968a54bcbb9354a4d50979aa988494b73a46998a1b631c314d92e42844eca517a01654765c9717620cb91c22d47685ca46314cf07488e94a6787490e2b4978568af2366a92708731c6d8ed3442e4628ad27e296578b7116224768d91a236cdd)
(k 8 27 0x121021c9084b26a578b713528e178d61ec4b93f05b8ea2b44093517cc50de4f4ac8629213a4d50978a1354c719a1251da2ec870bd25c3f85695e2925b93524209295e0ce9790215e4984bcb71b421ca78be15e3f8a31290814b49292e28e2b46a97a629c236c6149288d9125cc9e8bb18228c9c8e933c3b46d8d916e5c8dd02f52915249c8714a2363b4af23a4f4174c71721cc518cf0fe6881522f4ad0bb4849f92926a25cd51da48c07b204af3146d86292923a334938990af354d10e12e425ce90871422e42852519a1a2748c533c83))
(br 161
(k 8 23 0x46c17631cad26a4a41561d45d8a927ead88724249c2ed493a427e2b4578bd3a56d1da6a8df0ed33c33c66a4a0ed1acdd1b60a92522525089913a3344b4ad2464748714a28c4bc2921dc712b6908ed27a474af0ce31c3f8cf34425cb90568af354928ed0df36c36c970fe1b65c89c8df1da6782f52123a4bc25a449aa49ce90af09493f1da2d29a85d2b2594af1214c4a89331294b45a51b11a3525d45595921cd506a90eb38e90459d210e9199e55cd103552f31c9a8b11da2746d82acbd10a688df37483)
(br 104
(k 7 28 0x2522aa9793f0ad15620c5da5a252748262939a74bd6702e8730ad5954912f4b49a814c5598b4fc684948994bc5255f645213548e90e56c13f4bc5ec9f90e15511cb989fa9225e17aa3ab62b68d82c81e5550fa164b495d1741753529a13151c4713f46c83484d51213148e95e09da5e6a98e029a51caeb2268d212e255c5553f2da5247689fa6a5449d95e242989aa3147492719a3754f0fe27c6793d)
(br 110
(k 6 25 0x5688daaa1da2746c8b125236c6394211b554509060639975fcb696111217c1d8532843b4998b12c25697311b24aad83c86b14252c668b120c3b892aaa36d7908359c4bc94923236a78b90fa31474931)
(br 92
(k 3 4 0x831231624f4cf)
(br 53
(k 8 25 0x99a923145545689926227c5f27a15a3b84f9d21d20be37c679493156d024caf1222426a8cd314748cf1b236c6f8c74944846393f26624a3543544988b2dcc52623b48e8e91b236c6f8cf56c57c629491121bc2b4e109f3a4315251da48c6c8db19a37c67a9e11231c668d31b633c484e920c31a314d50de1fc4844e4c52dc3148924618a698e91da1aa4191d0ad334314df1b6364678e218e3849293f1494a49082bd2528e4e451cd505b9aaaf8b0aaa272a493f12d1aaa78ae9064c4c512548c748439b23b48e84389f334698db0d537c3b4cf28418e274ad1da3649191d08713e7087098a15a6f8db0a133c7d)
(br 116
(k 5 17 0x9d86393b0ee21ca393f2245e80711dcab152244af2665fcad8a53141d4a124e5244bcbb0bb4844a4d9)
(k 8 21 0x19a09d2b45d94127e4849a9291da6a8df19e36c830929271da5686a8bd1da33c5d9c237c6c8db1dc3849092323a15a668d31b236c6f85698e1aa37c6c8c71da3b87099e1d85682a47693125a1254bc9d1332be908bd2b4709352522ecd51b237c6d8cf11c4fc9292d24e1dcad94f25e2bc354b724648467854a3a37c638ad14c27a70857d2f276334ad2461c28d8c71b234c6f8db0ed33c5f0ada5e0ee13556c2fa5e4b8a78b197a15927224d2d2bd1b1552b408515a409352bc3186d4944bc214244524af14f284498ee9685d05d95e17697a4a25a1129295a15d28c5a8949222b55505792220424c6d4d44e96e1161222ec9726a1764bc2bc9795225e4492921c13553d291521731564a4488ee15226a9492ead85cc771025b85492921c4b4514af0578ee15aad952928ad9b2909aa16e668d3129266504969be33cc5))))))))))))))
(br 111
(br 101
(br 100
(k 7 15 0x8f07d11a5084fd1f2de36c2aa61448967194a589b5144b98a11e285610a6a9e4749596713d47c938a504ad4b24e27aaa8fa9f88fad21429183e8b99231942989b10e4acc527412e22c528998da62899a6a4845887714b47cb909f2561acdd)
(br 108
(k 6 19 0x294dd2a64ccaa8ab19ca094b2461ba1e42542c4dd4ad47027ca51466e9552ee4e48e929266504918ab15c59c7710e23a28e4ad2328253c97094a565f8d7)
(br 110
(k 4 5 0x2c4a585898a33c4ac9483498a2c53d)
(br 114
(k 6 16 0xdb26601f5292a455a625a88d0a923e4a852c5f8cf2d4419731025a4a088d15625c9d11f13b2665494a2f447cc5)
(br 118
(k 7 17 0x23e13d5144aa462c42842f83fa5659c52d1f2d411d1acb94fc6d858d1f60d8721c2ac8ea7616a30e16f4ad552e4488b12c65ccb495304895616a95a965044a4a293d17e3164f4b907909e92219c8e8a5a5653c4acbf12b28452c4a95d27a5a972ba894a4291a8e0ba93d2e4528bd0b91dc588508b2918bf5dc6b8488524a12d413127d4b07b2fc5a97217e588a58911724eca514b2aa5142e56d252296988b548d27)
(k 8 22 0x26c95824e2c42525236d2b27a5a95908347ca280872fc284b50bf0530fe19e20a8e25c629221522fd4f0b91942fc2fc4594725c62a72a58a68554989725f89c96a152b4a3a8f817219e488a381b9065f85ca3a27ea7a3e19c4fa961dd2704e856c6505104192e4e87b2549a85c94a5f84a85f94b2748e8a92d42a44aad214204aa965c8a916aaa9623151f4acb99412f44ac274488bb9472b2aa84b8a110e988989522aa1520950caba8b31fc9715d56425cbf13911c678438d65c848832841ac2a284a8871464e5592566282f4a1091254314810911a43c8b91525a817a9583c922a383723a4fcbb8b50ae17a18a488810be438a516658a3e49d2312728a284ac8834b4058a4e3c8970aa24d1f14519c4a4c5334314d7))))))
(br 103
(k 5 14 0x729663342d4c512a272484176919350bb4c428e919352ac4d4b5354aa8c52e46e8ad9a61ba6c8e9)
(br 116
(k 1 0 0x0)
(br 108
(br 110
(k 4 9 0xa092f27a2e45584ba5623c98923)
(br 107
(k 8 21 0xab827453cbe9612cc2d853c4b1511774a48b09f5bd8b0bd1463589e9610ca3d8bf06b15f62c8f12912952d9b153296274afab612e09317ea98295772da2fc488b293a94b062549b494b59454fc53c157524a28a52853524a31c52c28d4914a4fd5302942d8972856b0a156c4d8ad88e52d2912509d2445ad3d0a4a7a288610915c4275515651f04a5511445e91f47427a3322f4504911416046509d1f42f47149424451871192b085853927a12aa09551254d45054f284a8829453c9d4945853f2522c69ea924753b09f8bf0ee9293d0ca47cc5)
(k 8 22 0xb348c0bf4ac25d6112227d2314a2a44ecb92e251c48c4f97128eac859aaa4cc255414f4a485c825c56c3f8a3316122bb8d625414b1b49112962c62d7102b248ac2ad94509162c3aa7225c8b04b9392f4a58aba9a2646aaaa12a4a4554b89722aaad84c94d2522b29aa7209d254388eab585c4adaae13a354951351314a4b927a0b12e4b713153d2b0231310872e41cc4392a495572ad232fd1f01c49182c43ea9615752d9b14b59c21cb70b126d2531626a17ac8ad608d48c13aa59231360ae558da1364b8a2832aaa4945104946d2e25154b26a589728f8b585e93133a234c29553229192525257d2b2fca0a3a04b9314bd1d36c25e509920792724f49293b48c3583c9664744784e41753f24656d1f1594f43597b11d08b4a452d5b494354db2fc2942fc97324c5)))
(br 100
(br 144
(k 8 23 0x24628426d3523a4944b87d0ca82e8b997b2724d92e534cb86d314a792b0ee1425687b0ad48c8e93554c0812b42453d1b66287726a0af4f448cad3b413d294318530da14a5689f31436cb112618a8e93517348c5daa60ed524a091d2aa4957d13502c52316a494ed5dc8e836ace294ab89724eb089a94123e24c9991d18a5f91e16523a588b52e256c0e521c4ca46535552924945345084d90a6281f43929a256588ad9713153d15b4cc25a5846293d48c4d91d0a65d8246a8ac2176ad9330394f4a48c529414a588214b11422ed3d1a40872c5231ec4fc5349b47c5a427a43a4607748c285272ec4f93323e9a9721432e42ed2331c14156c27d3d314a489317e6a8dd)
(br 109
(k 7 16 0xa112f1572fc4193b25c528b39331944b45702a92e408d518e0760de03da5a25ca1635352b24782aea697604c102354a109718e9788634c99a5609d5ec9998a18a15e959350bf26c9693b4742d231c99863ab63294f25a26a4ec8f102274ad)
(br 156
(k 8 21 0x17647d230990ca474c1961394b905da564785ca6a2a2a492f0b91513953d0264bb13a5c89323e4d4a11360b14acad0b112b284a90b99022662046d04d8a117ea989325e4b8969490810da4fc9194227a8f9722ee25e218af33a61c17e5094125c1421f46d1a4104a48549422e453274102b89512820a62b43186d27a47823d3d2824ec504a58c2a76a8aa62f84f51f11f296a68ab93b50c69955282a2815e19c1d244508b128234c2843889b2820bb1c55127c5494a6283b89f2666e85084ed570b910250841ae291897a6a47c4994923a638d508b0529161b49d98a5943b8c72b64d4d7)
(k 8 23 0x58447c12d2749587b2e5510c72eca684e94b0e20a29429fa764b4a985453f4bcaf84082de3e8b909a9a96d2aa194a15344951d3b42e53d5241429a85d9726a82764f4b8991142a49612be2e4368a52a64d53f2b40ed4fc9a8910e2a48c708b2c28f9ae1769189685c8a50a52846449108f91d25c6448e88e4088e95313f514a914508e3062e845a5a2046d16a13d5342a24e8a12942945097223aa28a295126626d3f27d4909f48cc50b905c871524ed15223a7288109710229417225a4084d922a4ae248cc52a231d590459724f4b11ba16211e2044d817ec1a4a54cad94d29224611e4d4a7a7e10e1d48129ab09424f421c2f85152358448d532b4ed0a92743b4d509f95129a5548129207925c3192314a4e82c88127c4b4a912362c081322adb325c452a8a1b416a27d2d4cc328409aa1510a55dca6836a46246328d554d3d31422c3149f37456c494ad31d41))))
(br 92
(br 118
(k 6 15 0x4c52317a4eca49392aa47c1dc4fc559332765b51f12d4c4ac8a1a9255405b4cc95a6248cb514928648cbf14323e544998a517e25a3ba528e94b)
(br 95
(k 7 21 0x9582b6bb8ee494b11065e95327e4d454a4609108b097a5604748d4754452d2515559c48d334c45456529a04a9c89284aa620574c49190a2629a962162268a984c412a988b125c35aa22624588709714ab3a5649c22d392745444e839a62a48a48d32624b5292f51d2428f8b589893352c48d2d2924a4e5)
(k 8 24 0x94a565cca894523a57c9e81026e8a323a27ca2a562cc5e9330349022cd3952c09cb1616aaa85aa763b84189d84087752c204b14e4a6945584272a595916a4ed3d1612525d8564c89611592c2a5a725145d93d5451f0910588ee9c89f2cc2f4489572a22c55b0b282c62c8b52aaa5a9a2de4f52947c284b127695a4608327a159162b094d23a9ca3e16148d5112b5ccb395b1364eca49334b42944c92b162474d331425a8f8bd26a4a4a193b23a34c9192b484a7863a621a603d0c29192a1a66289aab212b4c462a7a1e4214348970692ac5e87916a2848f848c5594311d27a5a891a6256c698535234acbb4b5211ba6a84ac6e98a4cc9391f1a60aca3e23e2eca59574a42a2b097a2b2b98acab617a4f4b33142846e9620a898ab2a5653d2326a27e8e82f4c54842c48e9ca4c525)))
(br 110
(k 4 13 0x2cc57a564c49688b27e4d44f8c729294899)
(br 107
(k 5 20 0x24424e50850813f166b694b2ee4ec4fd4f156a19421ac3f97a31d1f16a1366aa423944ecc5)
(br 98
(br 106
(k 4 7 0xa09424b49184b8af34c5493b)
(br 146
(k 8 22 0x1522d42cd4113b2b22a5431532fd210815149181665655b1230a12042bcbf50c15e22c40a462ed1f13608b48c48caf1242fcdb04092315e54c9c957286524598db58c4b9af18115b15d4523a9585f8a2a469f95228636cc993f047cadac609256d591e42045f942256a0a460ee2046d96a17e1ac3d847d230f63b85a8a2a469584754b0f64ac459662b66d8ae588408a18bd1020f65083c8970bf2f41ec5114219a56a462b66d96220c1fcb523d290a1056ca51422eea293f05297e52c5154148c0f291ab2474a94a4aa92d16a2449d)
(k 8 21 0x25614212b5154b2b224c8e8515652b25348ea925ccb0847aaa5f80f6295631654aca114d59cb9847aee50cb08b312f2565249497ea08d312305f1065e834c710be27a4189e9525249685492b2d40509525f95b0a35456d0a35842a441b220a922c5a8795645d8c5991142614a2a961424382c2b699162c488a385095aad8a2a56588328a114b2c53d48d292aa8f82864787725e508b323a5842b6a08b3025d5948c4b4b10b12d49794947c2462c51f50d292040c24c95523a34c5492d1024ac29654a462d42049494214a9e93a0bf2864785349911e5a9411a64f436ca5a5248d21)))
(k 8 23 0xdb023c931452c4a11655241264c4db29256a5231c9793512911e4ac2b4b10ca2a45589d10e5e82ce6d9312562529299a598b524239401c4ad2aa0f216494a621224c4952f42a42a52b1665a82c49515a2a44a49d1561f49947c4cce52425fa3a252142699251564b49391f04acd323e5093f484146698cd0da4fc912460a5204a90910ad2a51d26204d52b284a7a52584a492d03b9a623c988b32728f8910989424a9552661c49392324a5e8e516a0ad34c9880f28ea625a8979272fc17e9895617e9183c9392c21a4ac91f4845e4ac84ad234848f12131c2aca92c4ed0bf0bf26436c24c6d96648c9d8ed13a5081264aca12423b4b32a4d5))))))))))
(br 109
(br 118
(br 105
(k 6 9 0x1430cd4a4988a1a8a4ac07328475136594aa8aa8328508ae9483b8e6142514468238ea1421d49f23d1f0a14d4c1)
(br 95
(k 1 0 0x0)
(br 144
(k 7 17 0x7514a66866a4a2764b43d95b2964cc50923176548d12864bc5682945086f10e1d53b02844ad254ed3729a4d4bb01dcbb2848b15e28c998be81124693a1dd450a11d452828497a6e1e43a89225eb293552c12f514a38871525949d91a28a494a109d24a5944bd37152b49350a105791a4948f15220c794b42b650847d3b52c9993d15c4dc1f4999432c24f44bd452ea0ee8f9354b52916113a25a43850ca54a458d7516f5944d53748cc1)
(k 8 20 0x1530398792bc1ac950865b92b0ba16e4ac6722423c7125a16e25a2dd4d1ec11a11a224488e64a4b70892764194b142598a68468a123c3c94a0ce21c2844a5472a64e48916e294a314703c91e9c843ac653c9da4613628a24a28aa69423446502c9360ca9bac20a124a32aa627295855ca129a4ec5989248c4e4a385e949272968968b6a729181e55949427ab49452724b54d23c28c11e9c8a98de0ce9b97a1662d86906908f4b48d14505710e4dd252849d024557194449752c20692a423c6d15929e5e89d05093a22a4a1541bc7516129424a438b71460f23393726c23c1bc5093a4ecb34a4c10304a14a49193d354cd))))
(br 110
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 114
(br 145
(k 8 23 0x1341e45b26e2641fc1cc8da7a2743047720c16ea693930a1ec4489093249411f5cc532741dc96a3626c8d2cc51821c7913e05b8e11cd1f2364688f97a31c05e05e8f91a1e41f8c725217c4f8ee1371674b51b07e1ec21c5f0ce244244b705b25a17d2109f1dc1dc5ba5e09aa525a42442345b0e69b92d4c4bb93b13a25270a3e31c8313905293b26a8f91a5795a05d89d91f4a44ec990775649a8e120c578bd05e95238447c419765644d91a23e384211290e226c9b88f93223e9a8f25688919410613126a2f490a6e46c8d12d38420c9b92d03f0d2a184dab258c708bd4a426e46c5891a4a4792b46f0b70348a91220fcb7182264b195903f89b48450d1f4ec46c4f8c123e3b90628cb9090815d49304388af0764b4334b71365985e93a16e4a8810ca1ec5192e1362fa8f8519726285189c9720bd1fc4f84fa7626250d1f30417a55d7f46cd7)
(br 150
(k 7 18 0x26251473252598952364ec1522525e92e4c48f82a45892e2cc991b2242528979311ec16c6c96e5382944c89f46cd711f0a546c929721361371622a492a762624dd4d13226c598a6a3e468a7a522f429a59a6a17a378488514a7a525a54d1724e45495719a494519472764c4e12b42a42f54d28a1ecad9311662bc9989d8b715e26ccd1b22b414d2a497a9e18546d6f15e236668d9234cb)
(br 155
(k 6 15 0x16615b0bd4d5212861ec57d1b12a4b93b14608d8de11a38454a5e4d450d2915e4b89f23e5385e9291c22745285ea4246ca79ae065264b90ad9c2534609391364cc385252524d4a191b2421e4ad)
(br 144
(k 3 5 0x5349a8a327217625d3b)
(br 160
(k 6 19 0x2dc4e416cb314a31a4bc9c83d876154a782cc2b5cc5296e2ae4a49788116d4e4710de0d9514a98812351f0b325ca1829e4ca863151b13128a4bc628d913254ccb0b09962dc5389917292846c469ae25c629251961bca3)
(br 165
(k 6 19 0x6b9821825344a4b49c22a462a3e15a468608ce2523047111f2644a49d969112294a38d926a304988c726615e92a7250c2d24a498955384928c526a28a468c118e1dca1a5e1324b8234d725e8d8194a9136314cb)
(br 170
(k 6 14 0x1291452524c4a68711291ec97a3e1434ec948712be4bc628b746c0972624e8af2524f4b72369c8cb13b0bb47c47d2926251c9a93325e314658af0de518384b72364ec9a8cb29e30525)
(br 175
(k 6 17 0x24a568275351724ec4192914a2d254cd295b1254ec4ec791692a2979332b44694347c23e4bd3915a2dca19472762949e933252494990b303287354c9ca3e4945c8c725e6084185b9668d897)
(br 180
(k 6 17 0x13b12932c32d310aba3ea189892e2624688fa5e4f447c604ad2ba5b4a19311062949489717a4f446a724940f24e8a50658f29489297d2342b8658d719432c811452c24949ca3e2e53304489d50c4ec8f9822e51b)
(br 185
(k 6 15 0x3053b143276948cb14517229c6288319656ca19634bc9e89892912f2cc47c8d112304528c71069c89d94d18232c5995b29e50c41a4a0b704da8a58492ada50c7910224a47c6f066a8a468b94cc4f4949252864e497)
(k 8 22 0x8d92908d08d46c9eb5e28a1e5c30cb28670c1e8a291a2d81e48db5e2b43b93d29e4bceb9c315e2385b94318a28832daf0b746ca192f20c3046f08da7651ca192f27a4d49c9252c24a4a994503e1cc2b92e16d6945b8e118a4d4a195b372328948cb12946c9288da8651c9e9332720e631ca39330ca1e41e5a54d59b15325232c2dc62a360ca28a94a661294cca8897494a388fa864f49c8328794d426aa291a2624a492a5ec885c81823287947cb7a6a1444195328e4f49c83c8654bc9983ca5208329a328275391e45ba3611f51447d3926a4686b8609963789c94526a4a49761c2523054509da8651c6285996e8d89491b4e42724a51b2b64b835d1b4f409caae5749d14a8f89728628a3992918e51c3ca6a0d753cb39432b647d3309da3e4689ca4a4bd7d)))))))))))
(k 7 26 0x32c9c95d2aa5349e9c26c814232c56aca25e2dc194cb15aa2895aba13623c98aaa262448328509122e24dca597b4c49c961494096942272568cab289792a12a5185696e55492832996a69c24a46a93d13e668bb18219a698d718e4cc9091b)))))
(br 118
(br 105
(br 116
(k 8 26 0x56a564b436879152a496728e52ca189510a2bcab8a114a4c49d89989693327626255a8e59d210cf15a8e8475332764c43052d4dc48450899a6e55c578852765a89b92b18e5885a85852111e4f49b91d1213052d15a2945889b94306093b1692d53712a90953284514a48a514254c2fd3712a145484b50609374852d162348a3957142958588cf0f6304988891ae4b4854bc1945a895a3a2860e2114810814acc10c110c294510730734ac6d05da863d84d4812240da2548113b2254d13d112292a68b794929a5691e2ae52ca487b14a23c9682243059715c5288f4ec5dd2b09d95a23cb98a52ed3704083a0ee194968925449b88f4c44ac9894931d27)
(br 96
(br 110
(k 5 10 0x13628414235a9627c2aea18a994b0775ad2714b0a59163a82f09627c4883747ca3)
(br 86
(br 151
(k 7 16 0x2424a428623c23a429b8a185b13c4dc0f09c88e1289b8a5a3eab8a195349c0dc2395224e23c6787614d58c2c63a8b528a909291925fc95b0a11f11f5a464a8a0e65293504f2864294e0539374ec99a8a13b514a10a127a528a28d2082c78529450ca4ad4915726e5253504d89616cb505a89e2c48519c47cc7)
(k 8 18 0x1451574aca9823cc95049a8a3050a5690890a9a4e42841dc2a4a3276ab9214a455d370a31394f44d4b105aada2d6908a1aaa5080ee908b15d49c9334ec4ec54cb120d2704fa522d82d93b2ae29c9b92721408f49c519424f4588af89095513b4f4a68ba152284318aba4e51850d552c4770a116c2c4855cc504508692760538ee1a46394629a50d210a19469ca4e06394633c20a4e4f49d9210b69988552411e24e3a94b0f624e4889ea521fca31624dcbd0330ba07504faaeaa81f96a2e80945d2c22a59311e9e816a9e8ba0ba9388f2ea4a49589e266142234a08e0a9aa28a694a2d52114d4e426e4cc95b4e224a3895a724ecb10c709c95f5645492752c62c2aa4a4b0b0a51c204a952c49d5b54c55c585414aca304cd8b29a56c939464ac2564e5550939462156d09e9482a651a5666ca2a7a1ad1753b12911a4dcaf839ad23241ccb548407728c3daae49c9ba9605a077554ab14a2f4b150d1f))
(br 80
(k 8 20 0x894c4a481dc6b174ac826aa395528aa493128c23caa99a2924d5210cd2424a42924d89d9125acad93749c5259d15323e4dca3ada146334909296a4b98938ee52cbc89a89da9247c49c8fa5a312d488f9854a447c3bae612926d415542c651c5d95552c64a62a68938b50cd4acc596f07751452c730874dc21c518cd2ba4d4651650cd2a652c90b0a19a958669375cc28c2952113e21cab03299ab79455241944492b4c54312708f524399451495cc9b84491f26e1471a4a1a423253114928a958c692b28a1d4649754a52f097a5210aa282f09b25e968979124842446488306519a4f82f06526c6782ea6e8f84f85191e4a4751370cd21447c31a9494d1d52f0735546146510423eaa8a3929194428ee0a30774851f2d42763348f1211cc2424792d08f504a3abe2769b8a284b0ca558bd097b0a1121d57515d295294ad61)
(k 8 19 0x23e10a5589694638a622620ea5187b1a45e85308717647c4bc47c9d8228d20d247ca50da16a2d84383b214714c463936049c9b2d5311312ec5e875098936528979521945912704da5a1928f8590b62145ea621946b023c9b07110a5584f9222ec5e83396210e0ce5894b19451a622a4770909360b116a4d8850aa27c3a8e212f0d64dd31162528a920c47c988a926a11f2420d696a625289d84ed2b23e2c493a62428cd0ea538244ab832a5a1565a93b4f44f41dcab19a8f8518ab19ab085590a1a44ac2429e89a27a2ac95a4e1a42d896a5e1462c416ccd47ca704ac3287b1d42d94621c0ca5399a214334bd0d618e5888d0772d40b29593b02a4dc1d51f0622145e956a48368650851464785d11a2f4164b54c42d49484a46921c678ab04794505d2ac651522c40ca4382ba3e5a89889f12210ea48b11141949e89106d4bc5892b19a1741aa6a5e83582c99a33c8526c89))))
(br 86
(br 100
(k 4 8 0x2f6459270f22a44289da5e2424a591)
(br 151
(k 8 21 0x11f027a398d74a45f93711f23c63ab64cc2a4b490211e5088329218e588f60a95e4208a191f284a482847b58449d3d53428e394810e527a56d2928a54c18d4a5690a152d371452c213e29d5b2ee4ec2053715b4a4286296458e62142055b2b2b48c284f87f22c498a6a762484594723d1f16d26e47c23d4927a54c9aa5613d56ca6a4e2c26391214124426eaf894a6606547c7109120c8eac22c2bc893aa211a908225430ce2148e8bf0854f45e90224ea489e8f22920c64096216106e5f84704723c93891284a517305a45b24293849c5b19c9b8a756c24e2d48914e1fd3b0962822149b97606e4d89389b14e16aa08c70bb4dca933c47ca48bd12656c1eca10a126cdd)
(br 149
(k 6 14 0x2c22445891f2825449dab655424215510a2c57723e538670bfabe8e8b7a8e2a6938c729403317e2b94a504a598715719c3b8d717d43)
(br 161
(k 8 19 0x554b7ab62aa112a4a9a089302ad94d1736152914900a5284789494a2824481cc44a525456929a9e844844ad2169122aaab638e52aa617a2bc5498e9385f0559161560b12724ec2bc912d2aa9811555e431eaa9215242a56111e3d8478af2855b15518e10a5088f15518e58a9a2520b5584728c75344a5790c71e431c94aea24eae94512728a674c0851d2917ab489498b2b64dd4d1211295a5ab15f52d6d16125254d3d029d3b092284036a591631d6914b2f43a80849493d2760491e5495a4ab149336bb98b6b44849e8a308527a4856923c890a3a7a24411644a422d21943c87b2044ec44848916b084794215969c2447329627d550169161d455891142258238c709652caf93d1125894a8f849c8b13326e23e4dd2908549c4889397a23e559121568e85e8a3284dd)
(k 8 17 0x14926623a6797726e1374cd27149112584aa93d122a981468f93d2925544da666e84ed551ae474b693d2c41554ec27a9d96918e6ed372c61360922945aa76a48a493b56d2728e2d29092903882553b584309120b49129db0216a28ca295756c4ec5a53d14656d4119324e9085bc2509b24cac939149272c595b2c40794ec8924228a58ac6147484519428f8c18bf2a24f46b88f0f216293817e509712a2938b1058a4e9b8ad85b18326c56ca12768f893a7a1f8a88a527a23c6790214290850a5224e56c894cd4d129155374a49352ee4ec112939331ae55411293a6e284142374aa961564272ac8d714e5183d9022aa5899347c4a4a383ca8a28c5a93b11f4cc90894a4e33ca95354b)))))
(k 8 20 0x890671224ac9d97a47413b4c42d4bd1ae16ab09211224485aa7a2049b0af96a4a8294891c45d8398b09224ec2449396a20c4c40dc7b2ec33d1d18126a9594208733c0f21744a942368998a1256448a527c1423589b3742ecc914e1220890af4c55312a4a43da4e394254bd11f37454ccd12709124e474a12560b5224ab051c6d53455aaa11e5285092a08f224668a91621ae55a7a1122c2959334c44acaa93d262a2850a5211263849c891426ea8606709110aad94b2fe1ba3a898a7227cbd08ea4e5a8338dd1ae27c488952242f451c8929422454c5e8a71224095217a2a52b1ca12112249c8123a31cb14bca3))))
(br 114
(k 8 21 0x1ec4cc9b24631c53a522ac5a9822524749194617e569210cf1829c8161534979432b4639254849991d19a58891a621454944e4ad384129494c108d31c7093923a4c4569212dc18ea193b0ce1743893324e1c24c4a08710559ae9ca463045b91d2e416348d2518e2e496848ca192f2c2204a09c24d49e95929e494a316e304d10ad07f16a4d8948a5973282ac9222fc96856852c1843f8b25595b0ce06eb7936056a960de2bd2926214a2b5632b61e4ab16a48898a729b84884aa96a9860a5e1828f83041cc488488929365844a54912aa582cc9124e4e4ad13a54c52a6e558a58bd2d45f898a5a44824e4896a225431a265831a2ae3e94e2aca488d02d94e2344f87710a0ec2b893956448a94a4c9)
(br 102
(br 104
(k 6 14 0xabad24dd252b21461825a5374e44dcb19591c29692112d11f08d0a292a422f43a89a88711f17a4fd3928c1462bd3948c2a40d4519234e47114a1892249b87915f0a1ada9ca4a428e12741bcc7)
(br 112
(k 8 17 0x28e60a5a4490a2d451945524bc850a6a5b49c95512a17a17a398634795e490839a923249c8a689b204535370891765841645095e15f2925e8a2ab2538952423242bc534a713717a54d410bd5dca385086d2ed3f02c95e2c29f9392c42c49b23c26c1423386f1224e48f13f112a294628a2246496e112122224a48ca2724088d1622bc548a306910a10a588648792822345892d2ec4ac5d95326e2c4bd06d0f2224b713919208aac92228c534af23cc149457d1d)
(br 100
(br 164
(k 7 14 0x672524483283d93a08926c1f8632562ec3891e33294a4a0ce1570631ec918ae1129390a4a45494202da4f90a948a75d44e8b689d8570eaba8552243282e2949420752255327a2be9093b5141424aca98fa614142a6ada24e9e8714d42ec3384a44f2dc588a90548f65788f8a111e4f8a396614b18c5b818d292244d88f05a53a4a608a59611761d49d8a694126a2f6d496123a4b4890b72fd43)
(k 8 19 0x534d509d895355350ca26ab696523a514a18a68515290af4d4c10c135415e9a8590e2195611431aa8ea7a0af2044786081aa2d92329c5f86717613e23c9a98250848c1b24c21460a3e0ce1ac296ab9232d63d83d97657a52256968a68378814a42d833a962bc23c19d2931e584968d6282958204c12ec2d12909e92b4a42caae49c3f057a8a16e2bc5990a24c2dd1f1452504f48f514538812521123a8225614d40bb4fc5724e28a284c10a693a4d45f8b35bc1f424c7b03390a4491e92824a478fa5b827c5ba4a24a4792925521))
(br 96
(br 146
(br 148
(k 8 18 0xb6847ad653c16eb5b023d85e85ead64d826d4716e53d4915f1455ac9f9470bd1452de5249f933284578b594e2cd4f0876ac5249996b66c5844f5472aa5cd7b48c11e5b9372ec5245ed2303397a29c29d1f16e4dcab93623e3584cd4f16b5a4ab975123514ac9422925daa61534cc225672922dc5385e8166afb025eccdace14eb598326e5cd4f2ae29ebba9610a0fa5e85385397a6946508955c5248d0338a79461ec5294e4dc1365186721c55cc093e4cc29cbb2852b)
(k 8 19 0xbd10e4acaf83188706f2f42f54725a4d8a715928ea18448810b4b0a29c54d5927a3296329e09f0bd29c5284391a28c21c938a70f29691e9582147926c5154b5042340caa392d05545791f28e114a08ca1e53929a53a8a28e408d51450bd26c4e52b0452e22bcb085787e694b194d5b48f48c372a38b4822a7213646a4628252ca2a862825ed492cc0bd4ad4506524610a49c9a85eb2e0cabb9374ac2ec9b23c2f54b0ae2a4a10a6a865042924e52b0de478505434dc9a8ab8a2a9a504a3a9658521))
(k 8 24 0x18516d15d3b2465352110a274ba965046ada4b4276274352522da91a420545c4854d44b4d50a519406a44a8a50454826c8501369d94a5348f13a21423d41085055274891411d52107520423c6505dc449232b21d56d5d41362da52942a6850aae1945347d28a948dc89994b28a49ca125a142ab8590e250cc2a6aa483e93536a194b29454e403ca7644a520892425d47505e896a762bc4d8f21ac5d9212141e8908b094d26650ca092b2253509a9122389a9392424184489a1641d4448e229448c4849489b2249c9430d61ec5d9331bc8f094875224811353542149c93b13629294894939224654f42ae504e081b56113b3545284d9572f43557115250835453d4d2825c4b08a6aea2a4a14ac24ea694b276515494a448d390b21c555))
(k 8 21 0x142514285372c22441cc4ac5893a31cb712b08907328450429aac942244225792729586f4948f05084e8f6b08bb0a2ad69285096229224a2d54d14d2fd2b09591e9e8509365182dea694150cb089ba7a5254b0449492845856d0a12a49c8a5a7a26d2309507313a44a76030248c7b02293a234aa84695e9d8ab9614ac27d272842aa509226a86aa7203d98113e2cd332466aa4a26ca59490fa25609d15e1e4968c2256a092125435489292494b702252b17e1aa508929672424f5234fc9689b12b52ca32a529)))))
(br 144
(k 8 28 0x548958d11466b98e18e5786399e3a4968bf14232c708c90b490615a1525287510e4f4ab051942b089a93a14228e106438ab4b48d13b33c0d11761d49aade4796113a51494862cb489f8a34b4d114e2143b9562b25053325e10a274a0833ac233c5b87715e46abe0238b7a860ad21ca32acd10ab4ec34533256a592704ed2750c286939764cd371630cf0cf08f19e998a6a4eb287f1455d45790a19e514b98a32922bc5509d0418a111a09e3496d282a499e1a2548caa521e4a51491d427455a6a1125957125628e9ca46050d4b344b79572ac28e5596f4b428268a7620c28d2b24e4cc4cc93a6e8f8e90438b722c26a9495e14e4d429c752ec2ec1dcab9165599224e1a2518af29619e929960ad5246593925614333c99a3e32433d6f29655c4c4168472fa47c519692ca5cca5941192938af2d4056a46a499e47c7498e1371fcab94b28a1d43a455d2512f5945692d28a5d83b95e28c5a9c2608dd)
(k 7 22 0x14306b52c13112447c8915aa18a784ea669c94633c2964a4dd0894bd2310e4ac28e4c56105e9469c894a46095246af975252504a49ae06f4ac8f16a5341226b91f2b44bc9199e14309c8ee16ca33749b894a464ac439825c8609520a31a914695a72544a09620852926b9271564b4579d208f3a4d508e939292519251aa2b428caf0a35d412244b020c14b57714b5b452cdd0772c42c52325e15a6b9a2384c7)))))
(br 110
(k 8 35 0x2348b25659c478a713646c388c54f40de8f88fae623e2d9550d74f4558972be23e95a6a282a58a8a8e2ba9886592b4fc29d2726624e26a988958b117a5749e96529253c99941262a889aada116af89f98a9b8cd91b514544bda727492325e6c92d23a2bc9480a6a567496b2968f9492664bc9193123a6c895822c8f9d205889b3a54925647cb32be2dca182248f9d250c58a6a9487497a12b3a42c4b30949d2ad95128e2251d0e93651b08f8b3256364e9162938931a26092513a334698c7)
(br 116
(br 150
(br 103
(k 8 19 0x4b84d92a28e2ec5083b8d71662b47f08526a0a751c8f8d70a153cc126d1b11b0ad27c4d8671160ca254a10b125c1bca31634fc8d0aa26a05893627c4287723453846942608831aa25c6d04191f14e608a126a5780aaa8a1349746c4086d15a21435c3e91a608552b2136304468d5284a90a105135461d5912a1594d4a912b304284b112e638a089725256454858a6e2cc659ca26e1333943f95229c394971463544c8bd1425f81525e4810de5ac2a55911e1a4468892aa6a9532562829a9370ada5e6082ed2f2c4d3)
(br 98
(k 6 22 0x1310aca624f4c297746ce50815846584c48527e46ca688b0f20fe5489fa3a2bc4cccb0be2ccab0cb2d4479371c2354948988ab11627cc29772b2698d9)
(br 108
(k 1 0 0x0)
(br 101
(k 7 15 0xb525c468811bf4a46481bca90ab4fc4c8a704b832a4e9f88b3324844fd532d5370a6a86324b495b2622a4af07f16a21c5b8a70a926457a660610450492662d43f8a1a7e9b94d224a90be25cbf0b508b1522a6b6a6e16629c46a4e0fe29e9b9332dea897a728b1)
(br 112
(k 5 15 0x9a8494bb11a57a4249c8e857a521765a94746c588bf13d2dc4d4a7)
(br 107
(k 6 17 0x26a2343045bd274ac4f424e5a8c12c24c4524694ac7f25e29c4aca49920c92562592f2c4c711247c4d4524958959824dc7f0c76acb7813e3fa6a8f8c908326e2843c97a18e26a8f8c92925389e92b166192639628d8d3)
(br 94
(k 1 0 0x0)
(br 106
(k 7 24 0xd49a607734cbda8e0c89a69a812a278b50812bcd30da0874bcb795f12f2b44d87916a548568ab1dd211165d89f1664fc4492b24e5449e929023c3b057a9a538832c211229c4524464825c539522bc5d8ad1a6324810c914314934c816040554d489292574938910938d62343197b0b289a4f4ab29c5a841899a922d65395d0754ac4ed3f2a4a105592b29e4ec488ad47464a626391f)
(k 8 23 0x2a66998e1ca159394a9a4a4f4b1292979370b126e9584ecc725653c9ba4e2b28d824497860a4e2cca798e544b09372369a94102ed2f2564f4ad4849491f05b829e3793525e22527254c28608b314f2e64bc1bc5526a4c49530aa986a42dd4f2924c4952e69f8ad8c607727e4a93529249c1aca723426a4a93f16e56c35a5626a1825a90a639370af14f0af19329a29a31a9e94a6a2869f815e5898e4fc8d8912624684b8af0af2cc710a794e15e5997349caf9ca16b12b60c0315247526a3053f1b11ac2929f96229cc70c746c26a6394116218e6089b4bc9b95a0a306311a579ca52c9f85795626e5a8afa362ec6088f484102112b58a70712ecad84856130a53d1b3944d8c116e2b51f04a84ac5894925527262234a898e9299203aa8629cc725e24e569732b623c4d8b317e53c9893723e46d1d)))))))))
(br 100
(br 62
(k 5 12 0x9492111a3449584dc949ca1293942527298261498afa9a8c51aa4945694d)
(k 8 19 0x11b028cc10ee05891611e988488b14fd6d1c23680ea368ee29c268532565083042d89a296368e11750d60ee448aa0da45a9a0b68aa9f8e112229c8d8509822e88525414c2c4890a88af12234a9a06d2244d0751692248d2d40ce468af3540eea58830de26249c978a192f12b5bc4bc989434fc93aaa52c8d0b9037ab215e5b569155350830de46c53d35044a6a4782788f49c578c60554fc0da9fa9622c056a395e30652d271625b81dd27286234544af1565395a16e49c708938b50de23d4d25e35442976638c5059a424c42626394f24e47c31d2125257c2622952955426294a6e26a8d89493118d31c6504a54f31c29937236345652346546552113729657d430af94949d792e653c32c328a311f29c2aca54d426e948ca8b918e4a45513524e31c948c63685c8988c62e855d292de47c9c935262252908a598e252c291a1434a45152711f2e65b49fa6e4e4af8cba6a388c5534e5))
(br 95
(k 8 25 0x8ea6e214d11522b426e929620a14dc4289aa9212f4ec19ca115252846c9da6e4acb983b94256854aca6784dd313144cc62aae35c24a2769b94a1dc408ad51c33cd534c1371ae32ca988f2c5252524848f96a2660a946c41a762b46593d16e544a18549654c49a80a691299ada4fc9a84b8fe2d21121351d244a29961524d4bd1722b458858a360b15255f16a545370a4a360286999122b2a89524fca29960974d51d16627c5185496a46c58a6e2e52513b0a526e678b50852b45c91d2369482953b0cb474a08bd16a14a8d8b948449427e8e9021414951b2860af11b17f57d57474aaa6262827e50ca8a6e2d42d54532c266548c52724084fca8a6e204514bd2de2c5250b54845c852a525cc8d95f47ce5)
(br 105
(br 103
(k 7 14 0xad46c46c5291e59c4ec8d86b4bc23a8d93b25e59d8109ba5eb99652b60852764d5672e61dc8d93615526c9d86b12528246c690ee2369b94e14a15b4bca8856a660a746d6f4dc4dd67136508b99590acade1695948508d2cabda5e1623482844f8c726e2a52f1369d8770548850fe9b95a2666aa5602151b29d2f2ce20cb986aa561dcaf)
(br 151
(k 7 20 0x4d49592709894a5dc2949ba6a6289382f6a68ad2ec939451565787510a15e29231a3a314958891b26a81622e4a725652a4a39450c1ca4199130e1acb985094e5f58116170c15a26a269069589e8568b910e9591e2363198e085344d7)
(br 175
(k 7 19 0xbb1273644486f0998d129d1d2364ac3452513e1fc294365252dc06d3549593d0fe6c89f26a2ecb509f0a71aa51d3131459c4f4c516a578e50938d616cc798308a534cb95b0fe29c9d91b26650c29d471ca638365271725245394b28631cd7)
(br 183
(k 7 20 0x1a20b71a26c86cace2c4b891d1522b5370d92b64752b01fc5d8509b29b89b294ab95b2869a893a8e1b25a829a6ca4e4cc959aa12529d1b0a507f29cc51ca0d91bc2bc2bd2b51c4ac256418530f63545695e1ad271551b22bca71270834ac9f0af0de2f8958fe24e1326a91e6385884f527364d7)
(k 8 20 0xd789a98a176998bd94e6a8b724e2629e854d27474254b50b5494256a384cd2b49c5398e0929a2484958d90a109e94e8e8d916a93852976cf8e51272566389b98a4f89b8c51ae31c479471fc0d51b2479454849e92b16e2a61720b929c998b54dc2a647b0a5b9472b69291b1330a6a6e939432562c4ad8d5474728c5029d4723c9398e0d90b727cbba6e26c9595b2863f8b395b16902b5212ed333548d863a3a13349d572561aa6295e13d49c959aec782dca1855a7a3645d95b29a4f94528e14e9284941a2529252dc5aab216a5494318a9b8538de3547284752b15a29c6a893a8663805bab26ca6e2ad2523a46c50c9b98a15b51ca192b31c7f0c70a756c2d4568d94aca08b9895a4e2ed352ce55c494a512b3541fd1d2bc13534493aae31c9288f35d7f)))))
(br 90
(br 101
(k 6 13 0x928d736413d2dc2dd3529a6c89ea662f490a6e3145791f08d29a29629aa28ca2aab0894aa65a4494ab0ab5048f81948f92e15c2a4468de04b8d224e2ea9a5cc0ca9f97a2347f015c7f49d4f4dce5)
(k 8 21 0x94a364ac12e1fcbd2521124a85ea6e2a42568d93e4e51f2662bc5b814535c8926e8f8b10b11fca39330d74a44789f16e2bd2724a1274f4548a0abe5341829e84dd2550413f4949a8a51824fae6282b495f09aa524b83049a93e2952147c08b4951f0a108b24214d2ed3523d371365b810e939aa22c6094f27e4bc9a91b24aaa94b14f0b5a6a8f95f0a312b2844481da6a1fd3716d2344d89f89ca6e54ca2a4e09b47c9b93f11f2ba4f446a6a2b69598905714a3044796e49d290a505855d27a8f9854d427e92a4e5c82985293f12a2cc23459895305350ac9614d4890e24aca78398a349c2cc52c8f1fc13547c5292b61c9b16f0fe66d7b46cd736412b0fe1491223f92b46c6925e284041a6a9e92b1d52716213f2ba5255117213d1fcad92f29e254c11422c48535c5795531c2e427c94a3652ce512531402fa6a8f8af46ce1))
(br 114
(k 7 17 0xb313332c0c752d1b2424746593d1542bc6c9521fc0ee0fe9a95254426a989b24a49789f24226a8da6e26c29c4c4cb112628494cb0408aa9520831449112a0912a4949320ee5299607f32ccb8b90ca4d51d01cc4099654854956264608b12242948f9253649ea6e26c8d8d125c08933c418d14dc2f833d372b617c4191a53c33d4314e26c8f88d8c552d5f)
(br 108
(br 155
(k 8 19 0x5584d52931413d0a6a622898a5585e8ea194378628f21b43e84c4438a92ac9524e2dc31446c2b249d7f12a8f89fa9a508bd1511fc2362843192729c5b91e5281a25b8390fe2a49f95f25e52853829d3d1a223ca50d12dc27c558ee2a51f0712144fc9525d250a50a52c22255b0a53449e93b11f49ca78cb2962ba958ad852847ac61f44589715b2153d34229653d3f13f4ac1fc9596d5dc5454d1592564a8528b334525059afa2940ec9593d2b62b633a6a1f4b28688928d15b41fd3d0a52c25eab28d9ae1272b64b890a564ecd5)
(k 8 25 0x23608746d3d12e4e42965242d9872728da9e11b53c53d3516e25d2b13d2da9f84ed3557c46c1729588257c4ac6d27e93823d4b13d0de26d1b29a2a21511e4cb93552cb6a7e11e1725bc650deaf83d84787957c6bc6f49c29c1c4b92524ba4a0ca2c44d4b59722dc2be3295326a494a69492940965c86096e2948d0a514e3785453527a30e2f54128a66c9fa3609f2341bc9705b2941bc5b94127a23a528f85c93d11f49c9d89e94946c638a51414e44ac638a729a2dc9994752c29229aa993b29655446c8fa7a2b29582e51f256a786851f57c479ae2dc46ca513d1729f9470c3a3653447a4e9a92f03e88d09f4fc9c93b08d4acd72ce09718e5cc999595249f8aea56ab9470b1a7e938b58a52729e94d0939aeaa89ea964bd2904fd3d13d25223c398da25214aa98b95743442146d2524fd6d29a0b95744b87d11b2729392a6b92f4949094231449431c94921196a59562422e4d5))
(br 155
(k 7 25 0x514989611351526785092a2b45384b95647468809f10e22c2852b46c484bb0fe27a0da50850a42288958974cc12f53d1b2764d43b0972663e89996350c7716f1ac12e8d94e2664199e0fe1a14d51f1512e2504565351515bc5641fca7574d11511122353f2724ac4d4d899e2c4d7156384c100d89a20a723eababad092b27251420d3f1626b9821ae5188e9524c4928e146c65a4e2dc628d5)
(k 8 27 0x4ac8f94525ea08a526a2dc938e100e230e36a3e3f8598ad2241bcc399e25247c67b160bd27c4a81fcad16c5987915c2240925293d1125e4438b947caa8b320c26cb135c19e9f92f10e49d1d04f4bd0bd47c73276538bb0bb4840890831662547f07f29c589ae6092124a33c9106b91f0894d447c8d1a26093b2422145e8a728c10655c4f8b914e2cc1048e8832f4d70fa2ec35ca31a24b85d95223e0de19e5e91d0cf4d433d2f25249c4f43368f91213d244a71464acd730412e678d706f2eca916523a5549a92724aaf84f4d724e1826892152c70942044925484bd13d47428e468b114e678a50bd49caf12102a442a4a5ea3e35cab18a8d811a8d92703aa625c85c9220850bca7a4bc2e44aa569a8ea608428ad0ee13e3489709da6a524a71fc26a6091b14e18229d2729213508f154ac8851d430972508d513d25614e939626b8af19e384c7)))))))))
(br 112
(br 142
(br 114
(br 98
(k 5 8 0x23e2824292129e2362e5890b9236484a89575e45e45f4bca36448c9)
(br 141
(br 92
(k 8 17 0x28c2dc518b62ca2cc9318225a48c60ada12ebc828d2d4c492826cc11ae1265b8bf13112651aae0975ac28c448711345d8608890b1112b08449461824d82f8ca2464a4b71292fc93524494449230ab91248d5b09e2f64b8a098229e16e54c408a9a464b5571929882785f17e17e1fca7aa64985852d28e4a5670bd85ba5228eb38bf5344a53113163c4c49318248c112ae99927267c535210a68da968504bf48c60ad612e17cb3976325490968b3ab64b84b4b74c426cc1192b290a24628c28c9713e2ccbd)
(k 8 20 0x24c1dd25112156ab84945f12e27c991494c44f498aca0ca1dc7b0652dc12a1263c84c4a929a428c294d26444aae27ca7853d572469e84f84c92a1665b8970fa28c16a4982b8fa25c5488d1566083e86521424c304bb4c42149284a8b7a4a3b8670fa38842912a483e8599260b714660a9219c4e8b514f2c45b26c2a426c429121664889916a3352d09713d0712343b8792241121f49b4940e2378f625a2a49190a24a5197a0ba13d2521529c8935244f5572542d658ada16228c71097584244549660f625a49c19446842a5a54842a5230e0ca4297a32466a924482ac8513e1622d4930ee1925182d5494a5310589262ca4a8a499a4f4b70a492614d5243c89512e26c6690a2922a46689a19c0d48913e10a2520d4469125e85a8a91f42149c8b51c42a44483897a5183c8a92dd252fc0891dc26485524d7))
(k 7 19 0x29c1f46b8559665ac2cc5594514e1cc4d8814f426d2530414e648408ab2925144d9250e660a722d6060ad64486f29c5d93d2622cc4092913a1943e9254bc2d45384b49190a4bc9924a132304599472464984d17a47cb90a924a524b70d70c92fc6094726e1ae91891a5e26c2e4890c14f44e47d16e494a3)))
(br 105
(k 6 14 0x1351526a8b495b2b4a694e4845e85251f1361aa538a685f8f623e608a914e14d4a52126a569260bf534a104945697e5e8c10bf0e627a569290ad5e44a47148435d2b0952a4b10ad152284bb06688d46ca692f1aa678d1)
(br 102
(k 8 18 0x24a44a921e45a4095224ab9495ec254634c5351492c2a982543a925524c10448c94c40c6988bd29a30549025d493055347c304304305252f2a3832ad228e988a6931284bb028c9288551c26cc1524112a3ad2588a38608658c147c14e4bc6317e98a922b45846a84a92e17b3549ba622d209d18c55a628fa6a2c4a90579322ca448278a097d134142b7b0232e9a9552a465c5d93b10aa38428a113724c9a8b49412e64ed471b459412a42a923199e25e14e49a4215e688c5)
(br 150
(k 6 16 0x3a9725b9370a10418c2b3a6c5290a30974a561167264c502a48924210e2e95e23c6095a15227c48caf18ab68b92ec98a3635c5f91f)
(k 8 23 0xa1a922dc978bd09535c08516224c9b0852e4cf0d52dc948b28774bc6b85c8a112109f214c509f1dc304548369491025c86793a2848d0a12421425b95a0da6b97632c2cc5d97a8d80c7a82314508c12dc468bd2ec1525d87f17a3149d11e18258a362366b8a717eab85149086d11a2b44e8bd14f1724bc5b8cb15a4f89515223d1b1ae2fca3012468c0854c52f4849489ba565682b4890e24a45b98a27c21c224c52f44a4c112923cbb46c2b490811b25492a6e514ad3044d52f2a2678bf2bc02144694f2829095a5d89792a2fd1b1aa35c62a7204b81dc9727c5482849f1372a46d137534205232ec5ea362366b8bf15e5a91f02d46093e1223f92b1622b44a8b315213e4388f05495a2d44789f12a2ccb70bb2f46b84082ecad2a44f88f1662542246088f24a5244a8b32f45a95e8d8bf14e47d27)))))
(br 114
(br 144
(br 141
(br 143
(k 7 22 0xafada2820974b45254117a4e4504b6a9a59cb953c136a0b2e14c3b9310b71311f4969a92b42e48914525a535850b6acabc8b48954f41724dc9b49425c12e5c96e4f43d97e1694c49c88914149425cb517a4f464a6a0bf53c3044a85f8f69e859abe1822744291216a2c57908927a5dc9b0a6a8225ac18bd2e45e4af95a4bd29)
(k 8 23 0x2f2a7ada4dc9797214f25cc5056a5e9889a89797227435cbb3024942464298a5f42d62ed59302262b489917256853d4529a5049355c55ca092918a9e8254036962a698d2142149d2e49ea822241266097d0bf1722dea18504b92154d4a42cc5c8a68499722d4bf48c24a05f8da1354116a274b92724c54d33a0b12557d14d16a2e4ce945182948890c14f464816a5f92a4f45d8b9112918d20d72152f0a6a4a1824a8b526212a4f52325e35c1f4b30bf224775240dace842ada2ae1624287b2242149114f1722cc4b8ea29a1758514f1124c88d14f246568a48b319d25c488fa09b2e49496a2de92894856a469e856d2515b6149e98a28655d314b46743e8a08bf25213638a7a2cc29a42850485524b90379375a4948b92b44f53504b97217256a5e2b217e58889494224a793d314bd))
(k 8 24 0x53c1724298a1dc4d93d11224613a9c9a22bc50c2bcd10a72762bc5e85618a3443d316126a289186492310e1fc85086176369720a190a5ca6e050d41214d14a40ee27cd118a1ae5c86ba6e5145713f25e4dc1594bc378bd2e56f05e972a297527a624a696b2524b8810b92ac27c588b90f629c9b8c517a3985883f89f15e1dc1cc6d252688918af12e62a725182e4c547c5a4276b68af12909e2885593713aab82355709e1453917a918a183489d1029c89b9324a47b09c93a0695b4ab1395144c88114f4a49b896972368252a1a762ec2e498aae6049696b13b25a3152f15e4f45e9122cc8f95a0730b955d232ca2f429a5c9654ec2e5410b94bca48811564f4948aba3e6089e95b15b15ea18b925e5b805d26545204204b72724d525))
(br 146
(br 141
(br 143
(k 6 14 0x56ca68b59815249c82459f2ae4f4c694519a2f424caf8651452966349e95726cc15044f460cad95750444aee29a568a285349f185304514ad18d28a2d49c966af9a315f5ac5ad991494d45149eace948b692d129534b9)
(br 94
(k 7 16 0x5bc0f6b78ee1c45188510e2e42965fc9e8a697f5245fd814a4ad89726a4f809e9496757cc792d13e568a28ad1222d49a96631448c2c52927a27c2b8498ea0faad84d0ab1360f24f86728a4484498a0da5c84d8a693e3881d48515225c4f94d172314a3091a52224ad0b515a2243c8972ccbf)
(k 8 24 0xc509e15a548b31591312a4bf1a32be5d8518c11523f826ad4947564b089a97e0fa33541091af26290a2465043297208d19a53459a822242cd4516f26a2a4335411662ed3127a17ea18a0ac259c930a91360ee0fe2a49b09b2d47d01bc8d2fe4d96229a2345349494714d584919823884a4c115f0de5884db524a82799a14709f504919829e826c8d09b2c4548cd0a24482444487112a9482458127a1f4468d24e41fc1dca316e22442952334bf0b52825ca920568de12e9e8378be56c5bade22424cb918a2cc3f84f4448b324e52ca695d2c25bcc196b05496e224d0ab2515490b115c48c6d16b6b40daa08f20f2629312fc2c4568752b2224b0840923314b784e52309ca4652d8f3765f8499234c4bb8588ad16a25c4c966bf85c8c527d2d)))
(k 8 32 0x9725a2ee9e8ac8994ec9c98509db121e454a7e4c46094d01dc993145e8793322a52f01b4972142f47908527eab80fe4b90a27d2d1231a45a97208515b2fa5c456d592725aca595f13b51c4fdb32042e49d93d28e979855844fd411822cca683fa464c5a7042ac20f607956c9730a4fca68c12044bd512622c2a08a927248c56c609351664c4be93929a5049192f6643b01e53f11251d612725041b4132b08b51464e48125c6093109748ca68b35bc264276428a5885172968215574d42e52707e1342247729a50456cbd5844986295e2b89d86285696a4c8bf0f21a44a8ac9124e4a69310a31325ca8a2f29b9490a0af2558608bc83c962428ad1123284d8b704caee5f4549792d611ab89352762e42e52f182534810ca4c4a493747c194568c50852fc9d8b3a6e2d64dd1f16648c608a317239929))
(k 7 15 0x12a2724f4970bf27aa6856c4ea9244826eac9394b4ad0ad30413eac85f8be1bc4b9728d8932620773044dcac8acada5245ca7e38a15a3f85453f2f2ab83fafe0bc2e45f3329c91b0730ad2748d8ab13c2b43b8de2364e49e93103992d534988aba7246cad16a5f89e93926e254aa8d12e62e44f4688b95242b5314bd23)))
(br 144
(br 102
(k 8 24 0x32e49a36126a98a70814dd3f13561415318d2aeaa965254bc8b28da0a2a9a5a46092a1f56d25a13f29a324ad15329c4d8ab0ad1822aca949541005f2552524c53a7e53427ea09122744fc4fd5329aaaa6a24a54c15a9a92524c4e94d112524810a716e52444a7604f13f5ac4948d8c64ed352be4ad3147c2561314d449498912144608112a686d2d24aa82568569968fb0612e112534988974d49797604e925152a085b9822c632c4ea768f832c47a3e18c9694e18a5d9315bc58827eb2a6e52424cb58b2ab2929430a905392a1742648121412cac88152457a5e2869d99e2aa4d4989b21621824a826c5389291e8f93525e44804946d23c8904791253a3ea09352ec30497a625e8d1)
(br 108
(k 6 12 0x4489714e4bc9895529a1828f846d1f18a9a82e4978c547c6096a2aa0de608318ba5f4a686d1125b446c5bd57524629ae167304234a719635ccf)
(br 105
(k 6 13 0x5ea3e17e4485ea6e49c6b8a70b10b11ec24a5148da9a35c9314e2ec4949b892a4e13e979551ae4488d8a70538c91629da4a35cc12b46881934ed252b4cf)
(br 147
(k 2 2 0x254d7)
(br 81
(k 5 19 0x27c0a64f95b24c9726a149272124ac92e3b92316e04897a4b93623d1b16a35c5697629c5f8af)
(k 8 22 0x992464697209693227c1e47725c9193d31427cb503b89f314b709b2624951f06f24612d2a4b71350c510a1352f204102968b547cad04bc8531421c8f2f44bc629ae11b1250ee5d85945049b2ec850bb35c25d3b19612e1cc9533c1262364ac91849a829b8214771265d83fb0e4ec2a4214bb29eb382251b1762b8428b28772ec6705da366b99e55cad14e2d45e88d82eca70ad46c97a4a4b42e232c9f25c29c9d11b2d51f06b96a2ecb730409787723453c2ed371963781ed3716c2ce9794f11c2545712510632c672b4cf12e08533c33c9492b2543a94e55c598b723e10a077214a785325c9184bd3708f840ada5d9314b42d93502728f97633d414946295a14116e2829a92f10a5d89f0972466290624a4788f96619e4a8cb46c27a1829493525e2526293129227a598b592a8d805495a5da828d93b2aa4ac97a4a5e89796a2fcaf))))))
(br 105
(k 8 22 0x1b29a828cad162494890ad1ae6087b035cb10399371532926b8af25258a9a364538929129a92b09e9b24a4c123e4a84b4c11292b69286b91a1eca48b52a446c97054ae647ca48255290a947ca71b26a81692553529c5d8a0a3e6680ba4a43d85da4e28cab84f48947c4a46d2bc23e579262c4ad0bb5244d84a88f9124f88712e1493545252d047a8e25256a7a1222c494a4a0ad27658d294d412d47c8924a9597e5e82b51b14515a17e15a26e95a8a10ac29022d61c8b98961b215a9597131a2c4c29655640da2ea4a13b2b423ca710a25c438ea2e69a8d54bc494204588a95949b853a766699e0852f42bcad19a4e4d1)
(br 148
(k 6 22 0xb295510225460a5e12a658c526e47cd90a11665349f9aa0cb1593549b8c523e4bcd91463045daa227ea584e8bf98a20c578c15141b2629452ba5349a92d142344548c14e48d8ad17a2d493925)
(br 108
(k 8 27 0x14512aa3a7e4c414548c98a8e0a713e468b312a23650a5612a3544b89613146c590989721aa598ea0752d2574aa88d8cea3a920ee25c439232ed2f0671823553b33c5553704fca88c14accf17618232c25c609aa4c45da461aa2544e93146c9ba7a0a7244514be93e324c528213a236959231554fc6594f0c93145f5374d414e2964f98a4d53924e2d428c6095714f19e03fa7a4fc9509516437a721463ba4623c1ec2652303d96f16f4fc95524449611353146781bcac89b254c117627a4e44e4a2a9e33c4f9410cf4acb79570ada7e9a89ea4e27e6289fada3b85b446ab25ac919722b611e4489f0de07b16b17c5dd6f1745ac4b19218a535354fc06f4f495304678c60a6a7a4784a96226c4f85a98213f2844487d2ec628da8d88d8c532cd71350a1136555313348f8bd)
(br 147
(k 2 3 0x27e62957)
(br 90
(k 2 2 0x4fcbb)
(br 141
(k 8 20 0x2465d85685946d13e5c84f45d16250835c8506b90aa2897942264a906d16f24a4dc5c95a23428e4384fa5e2742b53d5152d0a8a4614728a4dc2a89213a2fa5e0fe4bc9524a13658827c891726b98215a10e112978b12ec27e5d897a562c4514a113e2cc628954dcaf33c5b8bf1aa2f45151f09294526a2044d52d0a12545049a9452a457826250937050ada2d63da9297843ab2644be8b0a5a1bc499250254a110aac9713321b4524992f24c44b4a92fa9a8664a925a24c42898a9218c44824d4513228a429495e42a4b6ab2a0aca6789aa3e2f4cd)
(k 8 25 0x2c64951f25a5740b1a7e18c9694eb2825456a3e18c9792d2745946d2f29a892896a824ec28a4a8a485095227ec09752ba928264568c15046d1254dca98929374b44d49686f4ed650a71422a4ac85b15e28212a5797513a1125085795213296a6a13f2a42854904fc9513a305652142652d51d2f0c1163494a48a0a5a2aa0a7214274a15ac5252d27626e5d5594bd6f33c584096a8ab5a5e57cbd9552c6312a18bda6eb282845facaa4815e5eca1a5e4fc9bacaac826e97a5a182a492554c15a35e5b4a11711122852d4bcc1a8e25a51d3b097262304c784b8934fca6a3e04fc874bcb1aca136bc89325a4ec4bd374ac8112d15e2844284295a5889685085088720425c969369784953f5044bc4b9825d80b253a3e11f2a43c96f4c4bd1410cf2544098a344cd))))))))))
(br 106
(k 1 0 0x0)
(br 149
(k 1 0 0x0)
(br 105
(k 1 0 0x0)
(br 114
(br 100
(br 101
(k 8 19 0x2a22ea52c23a5791f1692fd3508b1392fd430ac11a8d85725c23418d6d18426eb694d046a6e8e89713546c948e21532bca593f23e27ebba4e18b50c4fc8f8bf49c49c5714308b2fc5dc30a538b50ad1f0ee27e3789723a13d4909ca9a5949487d0bf092194b68575548e8e212e1555349687717e9385faf6474b6ac20ca4742522b8b68caaa8ab5445544dd1d13a24e2a28fada4b4a925452c2ac3b8bf2765349483e93a548a691202b2242a56129a9a8448bf1290c63e94749c0b254cbf25a5149b877352254c291b2345345389691229a25a3d8ae28ea288d0570929482ba3a2ceb68e29880915554d0a712e9f8aaae64e8b9a622fa5b4a5a8a4b4c507712d2bcd1)
(k 8 17 0x9f0e225c0b9246a88919468e88d24e50c4753511d4a42cc9d9270b348c9aa429c859814c61ca31acbe97310a15e3ea425e456c59a5a13e18e5796113d4a49b94f02d98e48c4e8969724dc4f49693711a94894abe51a861c4d111d15109526a638ab0caa4894aaa11231c3292315649ca19354c415e938c726a2ac52523484c101942088957c585352aa29e27c8fa7a2e4b309e9669080ae488b906327d210de1665393150c4848fa7649d1b16d2a22e4aa9351490998a31b226228c4a8d915b2148d57c07133a1f53b0652a5311569a824d354f51d17249d1b08d07b2d24a8b90fa27a9ca862a24d4a18ab1524a5232fc21410a5cc2e53b48c56d1f2be5191d0a34b4c5))
(br 107
(br 143
(k 8 21 0x5892f4842e428a5d92711626c2745c88b1c4ad05b4f407f08528c3662d8e25c89d294a48b885194a2e82fcad24c2fd3548424e2349a8a708e26cad1724f425442873172909220c61622b4554a48b31c52910a4d49ea5e15a246a4856935484c28a48b95e42b56d1296442c42c52128c4a55127a4c85c812e9097251a82a186ccb9054c5353b2526144a94aa19a131e14e26c9ba6a90890a821291725689492a504b5aaa4f45b54924e8d89d8a695126a26c93957252484ad4c414a8d953252224518294ad4dc4b99624203b9532b42b5a11514d5290a18f2908bca82aa85e424431a2494a24d292b4a0ac21615e459090a864dc3c8a1ada14469132276504a9894a861949a9514f450c9d82b87311a0e61a5292b49e82548e93d4a4932241fc4f456a362ba4fc2b5212d649d432e44ec32d291262e5310a595314b4c49f95d4a4b68949721431fd3d48cc1151046ca526a6087d146aa89aa922e4d9)
(br 155
(k 8 20 0x8ea92448a1a5226c9c8a4a362864a848ca48ab1364d49494b4c450c692362f49d84eca485185f8fe26c91af2a192f0a524e46d39484ad034a424c816f4eca993f4854312157c2ed292822422463f92d12349c24e2fcc794f1fc96a3652d390714bc25a0fa448710fe14a97a422869191d12146ca32e448cac939157484b5855d2356ca094b063af2264979411725549e890a520b0a524bc5b11a8e82b52149c55c55c5693d27d234ec2245653b13208549cb92728d84ed592a203f8714853b0ca234242a193d25e5b5232961274e51b2b4a097a6089689d8c28c7305291235244a4609491c425a2354911249cb09590a6a929da3611b5349492326418ea485b4918c7524ac8a68bd9829da3652ca88a69432769689d91b49c853441369c85281bd4f17e2253b29248c48d3926a8d8b0a526c8b683789b0b31fc5a88b2b41cd61292272988529b233ccb)
(k 7 21 0x12f4c40be9191229ca793f2c2554b12762548d89393f15912647418e97a7659442a622ca4a49da8660812f2524494f27e29cbe96b23613a49946254b117aa4829691a8618c93972123276608d92369e8589a20938b90a6abe2e55325291855d234e42ae17649a466094f06555348d2f09c89b2ae91a9624653449cb91229693f4c448d3b236344ad0d926265899)))
(br 104
(k 8 29 0xb393e5bc978cd2b60ee9b98b1595dcc796348c19a58c5894d2b60b63a94f55d811021290932cc5747713653cadab22b2a694b0774dca0ae62b215148c5c94f102ab8930b9937122ac8cd286504a7a523481574dca0a4656d592c649ca780d291a52598b72bc9d90604e5734a43b87329646c0ee91a6e56d592c649c2cd4f0948949665dc9ba46a18498850ee4d93b234234a70c111a1bccb03488526e21c3f84c8ee4ec83059a4613e53c3fa364ec8d14e13a658f29292104f86d122599550d60a4a9a929412722820b104c8891623283b0cf5bd5116e5994114119e8d856c4f8cf00fcb32d29b84714639aa2b39550d63152513629a40856cb35255927626e94867a862761121cd254846591a3352d013262d232365849b92920d2514a29d3d)
(br 103
(k 8 23 0x214a315e2649685aa5e49d430b30b32769289c94699a520bf16a4b4524ab0928f60692a4b525a26c41a862863024c4609254dc26e609369da5226e528992365689ba420832ac4844b44b5294dc8d0e22364b4988264ab4a4b313b26c4b8b513b01ec8d1121564e8fe5692d282294bf1310a0a364a45989da664289b13228c608af474b1021525236554bf36424e50c9b96a26c2d414929a9897e5442fd5924e5ac4cd632b60ab16a93a769b8262144b1a669b9272b616a4dc8e9334ed731372a205aaced781fd3b4dc45a4e4b899827e5fa6625d3124a16a4dc29a5ea084c53b4b4a912d24e1529b89d07f2fc4d84e9565689d8288612fc328504bf2aa16c3293a1525687112e12e264b504ca825545590226626452a5a8d84bc4a5272d40fa26d431561322a29488d9529d83b90618c9f8c696a9b83b83e9362d5333042d4d932c28c4fc990504ab32ca78bf2a44b4891334e4c5)
(br 108
(k 8 23 0x62a964b9410b91b5392fc598408cb0a9051196628c12ac18b2ce29a6285595265871162304a4a965a8274b5156a08a58bf26c4bc9f88728a2dc3f9660fe29a2d53f12e1f42a43ea5e2fd5515946c2c6a583ea7e9489383f94f25ca68a695616a9f8a697e9b8b902cca086d04fd29282534ada9626c4a42442749496259894a9aaf96e22457ca34748d97e4dcaa92f47d25016e4f45ea725345042d651aa2604bb92915158c5884b81951d2ee459292d65b82dea28b92c65b96b52d252fc46a3e9182fc144a918212f1a44a96a1145045d18a2da3e99646c8e875162153474a092f2522951f0ab81d53514b4a42e51d4949ca3e4bc8d8c148d31)
(br 99
(k 1 0 0x0)
(br 101
(br 146
(br 153
(k 8 17 0x1522cc09f8a24e94d2a56117930453c07ab19352a4a685496629e60a522d2305450a1a7e072609320a3a5215e3b8b32ac25e5589a14f15e4bca89434a4a29825ac2dc448771e42cc264086c595249c339471dcb384389e2dc2751f1472d65796a0ee4c44c422c988772a43903e534a295b2fd4b0cd0ab053d832ac53d475ec8f95219a4d82c2a78cd31e4fc4d956a88d48af50c0772a4a1b06a589f8a1a3e2bcb511f49c1fc668948358f61f4b585b41bd431445ac6b0fa47c892a49397e9b89b93f0992acae85456116b2da9b93f04d2764bca8b1a549450913352d)
(br 157
(k 8 16 0x1322fc368179245272ad3f12d4c42fd2908d22404ea4e368939124c84c84894b0992bc978bf09915652d3f49c7b1275749896a2522544e8489121324092e04b912558b503d912274a093213a5f84d54b4a4bd04c96a628aa88905aa5e0892bc5f8a71352d212ebd92212e23e4496a9ba9617e2523f93727429a56cab0cc87b15ec6857ab29b89f93a13aa0a4e31417c10631abda6e5b48918a9695217d5e4244ac85592f26262ca196a5bc8923e4a452c2bc3987f12e53d3514f14b47c9b0af0e6a189a95209b6854504687f5e45484d17947d274dcc1)
(br 165
(br 96
(k 7 18 0x8909ba9e9a8ad2ac2449b92e1560b68b655a5e254268978ca2044dd290d6468224ab0448ad4d5372d41dc9b1372ce53cbb85ed374bd4303064486b5a4a6a6e5dca38a1a5e5453f097a528f8b69430c62acc69295144dc1225791228a979472a247d27)
(k 8 16 0xb484ea925684b89b95a9483286933421c9489216a0aa17e4e8a72b42dc650651b44b8f214e11a49cad16413649c9d2a224e3592a1561b454423529057a4e4e8938ee0da5b96a15e1b4cd0ab16629c3b96f25c9909a88d11f49c3b84e92226cb52245148f89b89d122252328ab102468538379562749b08f93229c632f426424559314033ac22c2c18a61560f93a0e433a4c53f16615c0e5674a4b783398a0379562a25f8c51ec14c5f0979565981bc0a63bada0d44e93f17e5591f22449083058c4a4af1241123bb06b494d16619cab0f202bcab14e22d694bc8f91ac592d0ad12610647c8909a25417a5353712f1594dd29292474650bf10647cb08ae04f1dc0d4892ac25e2997d49c2acc52d42245f81346b08923a63498855a5eb48a692f1511129ab52565371512044985788b15651c5f8499494c4bb898a5e2eeba89bac6948c5244a9))
(k 7 15 0x132534544bd19a13214e1224492e2f26683f95912d4bc2e2449312bcc58bd097264a90a916b2242a54715d3718a16e20caa86514e504468aa92e2de2d54f13726c4dc890a90c61445e893afa514bf27409727ea885e89a2d537137224c104ba6e2fcbb94f26251529))))
(br 98
(k 1 1 0x199)
(br 86
(k 8 16 0x4fc528329822cc4a454850d2919498860a6626251457a961821823293146c1a49113505113b1a527274b511a1694c415e488bc8790c14a55509da529896a408548912240cc9b8a5b122a693822c1849154c127584912725dc8109f8c2988a6a8a2a23285154b2aa0de409770ca948571ec1ac3986129407e554731274cc8d8aa90223604ea98ae1222744086f0aea59125f8b086d0a69432d40da328b32dc2dd270939652ba5aaf229d4b30a0f62bc27e9390e29d372da23499)
(k 8 17 0x16d1221292364dc939525f8b698212e4e8134910da2523e94513a182ae96a04b92905d584a913a9b89908d23a2444b88e9524a421c9d2d45b426c971510925a94f3041744a48d08623a2887913a334bf01bca597aaa91d09717a2a6a5a4e11b50ca8ad20c64fc50c59d3b24eaa8a29274d454c9998b5342a56d1274753705a97a3c88e89720c0a927e3ea6e2748e9452da52c276328438926091a08e93b4dc1f4b6a364a4a90632741222353725246c4e96a5f912a48a288e8cd2fc2fc7d10226ab085293a26c4a8b28a989d83c97e17e99ac24e8274bf46c52d71141534236274bf2542fd292a413a6249a952448294bf013b062365048b1664e49f9532960795c5330c64a4a94dc4a425d373045a42451b282514b50bba660f65a84e8bc85dd1b554a096a5b44cd372442d4c149d31))))
(k 8 26 0xad4845c94b25a09709692e0ac92e9694e908b529650c919720bd48d1f09724404297248d4d2049a91d4c45f8418a31230bf2b22b2968ac89b23a9d8b9272136a7855d2350c1362d4bf2869a8ab94e1724e4b746d31048ca32e45ba8a0cd15b24624696a3653c51a620bf564a72965584e43b8bc9591343493b24650c5783c90a0855e429abd9632ea544ae943564549392e6236236549394ec6254515e5f891a3e989020bd02f55b28e4d4a18b5564a08f226451d7908555c9ca3623e4b45e5412de49d450bba360854b4449029d88f8539565ca4258a4a628b30ad4a49b8c1))))))))
(k 1 0 0x0)))))))))))))),
(br 118
(br 114
(k 8 22 0x11b23a1869082149692f0b09592644487b29e2ac439212d60e6af966012559132b08b0a9a9697911f4e42144115a25e4e53d15b1664f5352dc16ead820cb7284ab8b09392cc44a3a8d896a4615925ca688d94d26460860af24e48e92327e5252538428c30cb91662ad3112d08515327c438a14c4b5898a7633c1ecdf18613e7095132454c518c31234944088f2366882ee3990e33ca984dca1044942558ac9222dcaf08716e8f8a4a5e14f24ea5a620d22240f69d95ea182f52719e2dc55a361121422251b2924e51d08711b13b4dd1d1564c8b487330ccb)
(br 111
(br 106
(k 4 13 0x11d30c24d2d324918b3116a08bf12e2e4948db)
(br 92
(k 7 19 0x4dc95a3a0b14c5231d207717a2bc61a464aca59554e425229ea593e2043d84faa64fc4391d27624652848c870ce5a9270b547ccb13b2864a4999271862625449c9832524f497a4647c5da5a1463c816228d230a58b148c51a56659492664bc25665a521868f8bb0ee50856ca693f2e22854927a25cc9)
(br 148
(k 8 16 0x6192b093986908891321868e84ac5fa3a276618154a53349885fa4a6d84b4a92cc2945487b1024b48e92b47c24ea589723e6581eca112f2624f94312f24c55c9112f30c6d84752f1124c53b05ea5e19b51cc31b61464f852b262ba10eaf8a389d8a76b57d10a112d28508f22ae488c08a1505314ac27a9785297a17a9893713b55c1424389f4ac214b325a4c82e23daa652c4c448a762844ed4725608e294c883b8e661a3e6982940ca489462760ca48a424f4cb1661e4548bf132918e9)
(br 155
(k 7 22 0x588b51ae0a148caf0af13e2845a8b1244cb1390a54ac4accd36c2fc978f229214a6d93217e1232764cc9392b13e8e8d74845d9523a40a12a22bc58a7632c5d95b2625aca092d24257c9306acad4845893909d96964490a3a2cd2f28e23e474484a394a06d47c909623d83d97a2424f857c9f4acd3)
(br 162
(k 7 17 0x5652d0695049893911d12b4bcd312f1424c44092523a49c959122fc4e45a4a148c126979411231510e7a8223d7b2764992b29692827ea488124d1d14156456cd31412ecc906188f176534c92a4748284812462a4ac8e90282b4889205252b24f4c91a62fcb1)
(k 8 25 0x958c3069aee8f9471522c4474db266494748a08db4844ec4ad1d19a166988e948c24c1b4c313e2765d92b15f4744b85dd210f625c95890b0e9199219623e244a093125a474439a627caf8908c3204548db2660d319a4748f050aae51c5f94a19aa684848f2729884092e1a636ca716e9582c5210cb2722248112d2a439a463a56112311212627661a3e49c1965a9620f627a5d8a4986648929b62921f4578cd0af2c44a8a50c92842c44bcdb05332448cad5a432479064a922cc8904b8892c53108f2444c89186d9629c90212b23c14261a3e4cc9389926211e6d92f246102648ca2dc14d3245ba5a4740a14b44b54127e649432760cd4ed1d24c2dca6a5628c5993926230c6d89d9960c90b74ec418bb14629461a824bca492b2724c459a4a4cc23a16697866a76698b525a2dd1f09748c730c912d266a08504c94944ec3a9714744ad610925649c9523a553))))))
(br 105
(br 141
(br 147
(br 90
(k 5 14 0x22469d2f32a60cbb95b262126a986092f27c30454c64a625589e89a8a73053b1b614255c9d91f33c2acdd)
(br 180
(k 8 17 0x178678ab14e264790790e9114550890aa6082ac678e9634aaa6e14e0b24c8bd07b1825549f2ea0f25d82f4b119e568db12a23a4d4989d209a2e64389517a23c21d7f1372ec852441ac5051f19e38c27c4884897a4a46788a1225fc8513d2a213e989351c64bc67af211d4bc559431b62f4678e321ca315732427a374bd29654c2153513d4744f52923e33c4f49493113d0975d53513527a2945919ebc8ba93d2a24d48e93109daf233d8d11d1854f49898d1754d5d512919e27804a508894a49e93131a27a8eb4a2288e84f55523a9d89f19e9b89492f3244903046590e4f8438438db27660aaa15633cc90c963c2944c4af3a430a9da6e36827aad8f650ca093b0aea8215333656a6a448dd0e9156988a71b623a6789a9413245b)
(k 8 20 0x4f92b1920f612ec28dd504988cb1d2055aee0eaad8a12622b64f8c15ac0ea1dcab0961ec538bc98f2624985694b15523c3d8672942acaf09330631a0ab5055547c47d4b27d5304b8875cc479414bc6d88e99e23e4f48e889374a30262a9926c28499310715042d8c92964dd7710e07101c541614a554c988a9a964dc9f052a8252d2f15512f1ec43a7612626ac685b3620e2aa8c926ead84f8a5a5e4ec428a9aba608555432824f49a8949824c4438a994b14b5052f0a590e9db3e36c25c5e8873746792226a4c45e49491a5446ec4f48d2ca5447117931e5089e9290e2c8853d1d2a2be82b46d897614608e918f4f49891f50433c5b17923e36d551553745ac6151d27633d3712b32557)))
(br 155
(br 103
(k 5 11 0x282979390972a4989510692849e93517308f2760d2568852849ea3a1212b4c1)
(br 151
(k 7 16 0xad0a12ec53d1d25c7b04c92e47c7301cc970ad47c7b15c2f82ecbd23e338b319629e60c20c254732f42f91f1964f82ed8d0a54741183b3762cc65a760a11ec6ccab93e32c2ed3b0a114a2d2568a92565e91e14a14a338a78ad2622562c4989224e42f8528fa4b8ad8a523c14a2b49717625425d310a91b319c8f1cc17c56c7327c9309f13217a2d49c92617a2685e8d21825091d09c97a2848511d12e634a89834ec4ac4c53932c87)
(k 8 20 0x24c15521c9a8ad0cb2ae959830b1272ba843ace2ec214951572ba4d5211d2af93d27c0b4aae3a55f09332c9f1665cd1d0ad196196438bd0cb24cc797326a5ad770f615f30a284bd85f12b2c451521095942c78c2aa21212b444b065f49ea8224217c7487b16212a508b3474284ab8af4d45044744acc68972721d487021c7b4744798d2bc2bd83296b98a08b12624e4bd08e8a12625796f296abad6558294b493124c1ec6fc25d8307e18c162c185295267c6692653c24d5f07b52c564718bc8aa2b22ccc2a7a4390616629460c8d2822c48f8d2aa8ab05d92a131254908c11ec25453d2124425cb11770932c42423d8b1504ad056a3e0d4ab1b713564c53c60985574870c13358d0bb1521229e84b9323a46680c64992e3a4568a9196588549561792c2908cd15238c4a94a14f684ae95512a584348cd07b20cb34753b)))
(br 171
(br 51
(k 8 20 0x1ec25c5993e324498db504d789d89f5543765e45996d1413258128a302aa8649555bc5542cc9925e32474aba9889793b12f294afafa1835055b0398a92b43483986947425e34942152c88af9c961c5fc4f497a3a2b57d33c2146d9550b31b61e4aab1a1b65a82bd8f0bc2146d0e916d59c6daf227a53c4f41795e2763a48e94f5e42442b4451cc4bc9d8db2cd5d02aa3a2d82848503490abc82b0491cc4c4c7b1a15e3084ecb109f264b304faf23683c8611d21cc450b6c084f84bd5d474284cf1b6908b793d3256909493e2b431898afe2cc2bd5329e5ac1d4db14f4ecad84ac5e93e9786d8f6554648cf52c2d4528bd15e6e85285993e2344c8b11b656ccd)
(br 43
(k 7 17 0x12b63d591e498874849b1e4acaaa7a33e2d2c796231eb3833d8f1d23583994131e9789a839a56a582a4608e26d88e85596227c13e299b64bcb304bd734f48e9431ba23aaf895a6215d5ccc8a8a276aa8a982b53d4ec9786da522564ed5552d7901b06a3422e69ea3a06a9585451d15f4ad6d09f14b1454bd2b19e36d1f4842aa8f89f1451324f5a115f1a4c912b2764d4cd)
(br 102
(k 4 9 0x4f827d5f2a64ec498ee56c598db)
(br 59
(k 7 14 0x276bb86915627cad931060aa63a4b98e60e6678588bf95a1d436caf85f31a4f8baa562a633c4f4dd4744ad4b6ec578c094123a52c5dcdb2be18236cc689323aa183995f29e9595b07333c6eb1e0db4ac5648e9874f44ac98a860db4a5450ad23a9d89492b1b633c0f5310db1d2398d213d4746e8cf1774a49daa6bc8057a3e4f94357c6d8cf5fc548afa560db2be33c9d9a12da4b8dd47521)
(k 8 19 0x53c2be4fafe16630a4d46e95f1941c45347429e4a49e93b1c42ba564a893d1c4452d257ca58af8cf0badd8b12b44a49e89a98d19e57cad12f19e36c6e95f4758f0579664d49d95f23eaa81784f95f1c44a4db2e65552b13b25e2525692b1291964ed4b095ae64ec6794b4f4544a292b5fc57d5506da5698af223a50457c931ba15d24d730a15a44f5810cf52c2845691d4ec53caf19647c5cc558db4ad21035156256af8a2a5e554c90489821824284c4711b40f43f94a08f294a58c148415627c2c8e20bc5e46d09f1d260812d2f23a908e62a404c8f23286d0fa2143882f24c0d64c8e61625592e256554ad8a92be36c5b19213e4ec584db2cc2943c8a133c12ea98c91661266353b2bca7)))))
(br 83
(k 8 20 0x5dd2b27a1429d84f8d209915a9092612107727a1c4bc8850a312256aee4982c4932ac971772563a424ca310a3682b424453c9925c930da1621d24395e214294a15a423c49824d4f2864f5212f22422b4264ab25c12e498a209f2846d09321c2d8498ee0fa4285295ead82ba21c9ca5e0e2a08c6a6a2bd650b62ca5a4a5af21222ec4786d0873a49c9354ec4f4c90a125e2561cc9315e90a620cd27c2ad3b24213115c3b87f01b2d23494313527628ca103029595b5fc989732762a4519429784790a4398214f15615c0bc5b2ce2e66da762bc4f92f2cc5dc52c29412c4c88511e5a4c157c9f15e24214452a761822d8c916614a4c44f84b25e2cc282608b62bd530294930a5485852d22429885b19225e598c624212e27c1ccc11921f58514b67c5a9561614ec259b68f89c8ad0439422b43cabe09f2a51f0875a427cc1192294cf)
(br 179
(br 51
(k 8 19 0x12912916963c14a49abe27a3195e1fc2b8b354c15e498f615e4b8aa90e52c2bc176988971a5554176a9955242c28cb1c64983a55f0975a4c2afa2cca585694b1262cc9882b97634e649390575547b0585311c62cc549855545553d2861c66490e9d8126439a730a9d99d30263c5e95f5ac20c1223d8c697f25c2cd3123e3256911e17a4395b4bc4c49a85da7a50c9993913552caa8cd859aaa334c5887192948a5ad6098afa2ba3294b0a150c46894ad24485691f6ec4a56104b8ca0ca528999121125695512f47d850a9976a7abe4f89c86536c4f4dd)
(k 8 24 0x9109d94a5084e49147c4ec850bd1f417aa79553161c62b53b0ad091264bb0b99224c4aaa724984c4908a11629d8cb2bc0ae488af3242ee14aaf86e23e62c4b27a2be2be5ea9e2beb581944b54c25232c9114a122318be065abe1ec5d162254af27c0ca5154f10a6d814ca18a18a1a724495532e286b9824d2f27632d3d15c24d4f0a584b9395553b1292624f8af9394bc53c9c92126ab9824d3b25e32c5acbd12f27d3d13132465143057a76aa8c938c5842844f8ca6d90e28a27221c9ea5e554a19530528579662f4b48e3142214b784321c1d8aa9962662d8bb2a612e4f42bd551552cc11c44ad22ec7b05793921c5bc5718c5a48f97d4bc21cdb0af24c6ea760a1ac2266988430ae3744e49309f22450d5b21c5d91f08730acb843ae610e718ad57c8f))
(br 187
(br 59
(br 144
(k 6 14 0x1d4568579765585757c176558f62c426455a761564382bd5f23e4f825d3b31a2ec988a79434ac4ad6b23e4986091f286296989b60e647ccf)
(br 56
(k 7 15 0x33d4f14f4f44294b2864acaf85d85d9262ac33db512e9d84893b131146276a08d24e42452b0691542825891d16f4ec875940fe348870bb4ec2db0212665824ca30a31a46d8ab1628f82653d12221c6d86d93b63432c6d96a09627c4b92a3a4514b2895b6232d4b1cc56ccd)
(k 8 17 0x1460f29c9290921b427d352624ec276cf8fe1122ac748a15a41cd450ab27630e498af93e36cb507333c0beaf87b0e31269d8db0c10da13ca295f04a0dc51956302678af9964391f09f0912c454ca305721cb587b13d04fa3eaa8ad23a1414c457cc14ac3595623e15a57a7627a678679b62be36cad953112668b607b21c4882d98223e24ca31962b42da4ad6b12919a4f44f4bd54c25cdb1ba33d8f0db19e24c23c871e4748438612621265bc2b13b0872ac5b09e334244972c42fa9c91d2b21d29e9430e96d46d535067a964f45d85523a6f42b5511354e43a45a87a146c68cd124262d899f1555a466a52bc85789706d9424784f94632c28cb50892b44a4ac9391b6608cd0c13a44e42e8e91e45044a8ad12e2f4b169445)))
(br 75
(br 144
(k 7 15 0x2ac578db19ea793109a4d49592f0959562649e8cf5942be498c908f13230497ad20c45cc53d691925144d0935053b05697f2b2584753264ec9e8c947c2ec53cad2523245152b12f1264f8b4a624d46d86ed4f1125153b0ad276a883d99e50821c4bc9f27636c368cf2854b)
(k 8 16 0x5cd2f28227aa98388aaa62af854cbd15f2aaae97553c1544e54b2821b4ba92912b4d427221d2b15b52ca89461b6196a5a62d889795308753c8f8dd0951b6b9838af2159182978db1622285e96613150457497a72272ba93528c2f4718959120f6588da06515ea791f14f4c4a089c9121465685052f14157c5751d1b695922c685981953154c6d8cf2be47c2cc4a8db4ec166475794bc5fc97828448a9e8e8bf8da554870a78b6a3a9791f14f4c49a8e30b10ad2253d115690a10db0a310a978c11964389d89326a418244850e328c65abe0ad24c27c989424ec658e21394bc2f54f63c4ec3897609f4bcb30b2a5e2f52b0afa5e1742589f0aeaaa4e45097f28c54d2b0bd2c51f51447c2458d13d214c9))
(k 8 22 0x1462cd5d4bc4bc8512f2f428caaa9650c1fd3b15e23a554959355bc53c9d95612f4ac9d8a79312764e45494b25657d97055a5652c5e8db0b34ecafade276366cb83612b5bc9d94315c4ac24d4f27650c9c9515cc5a42acaf8932864d5651392bc6b13b126c184c5650a54eccf09313e71b3610a17a22454a762642cc9f14a28c294931311313a4184a9242578499c63e8748ab173214214b30ab28c13ca108527a4f82b86b2bc4ac4c5391665e88e9c65889493b1411c64e4678a31312ac909590c94a54f15552c2acb9a5629e6d89da860a105f1843693e1425193902f93e4285595e2429d89d9262868e8db08f33d5f06d10a1465085e99e0fe5993b04ca421b45192697b021c64bcb994532660ca894b1414f49d94309f5bccb)))
(br 195
(br 75
(k 8 23 0x4c54f1fc184a7897afe33d2114b6c42c46d08726a33ca98ba94a9986d832a5e5182523da5e4ac02b5291629798f4754f24c0934a54f27aa984990a654c1849ade142b58b595636c324cf5cc1b64998b13e33c770af8872142140c62cc8524495837059922249b113d4859303a29e3b82f84910a33c10e49932be86d85547327c6489314615f244bb12f2c44bc27d2b2946794212671aca1260e65542952927c4a4ab19e8f8949352821ccad95323e4bc52c438aca661451cd530870e698898a56d98a9855a8236c4e4cf1a50a563c6e93110e4e45a5934bd4f067a824a49ab1619e6497a15f21ccb)
(k 8 21 0x1461421429786b0f6328db09887b12b2be609424e4ab1731cc06c508ab2be478ad8499ba26857c6d9422d85181eca35cc6918133c1c41fc224cd3046793e04cc9f6046d91d284678ee0a32e636ca111d33c2a8dd2145984981dc9593157caa93927a478ad94f2962cc7313910a11e95a5e0c28bea6295a824f49c956095973296ae850a424e49ea5e32817d2f1422ac67a6a2deac8678428ab53c3d8dd4756505d132132198678f63269c8be93928c4d4649412144e4428dd12f1ec752f45bcad983366658282b28cb57c3d9831265bce3))
(k 8 19 0x2cc87095162c69452429d828c1ac510672143e90e3666583b04397a54a5e2aaa988e8dd0bb23ab489788e92953d5b12f4e44ed550a32421325da6214f2829793d2e65549996f316959262764bc569392963251f02952f162224569262f419c4bc519262f4870ee47c578484931850a2998498876353b12b23e2bcbf94b11f4ec3b099a76b78244518e22545e8af049a5e2294b166a98c60c91f41f56912a10e3248e8a210e53ca30772a40e6958c91b44ad8d2ac57c57c77085182a792b36c28c649390a32b4cf))))))))
(br 101
(k 8 23 0x2ee15b2ad8704394627c9d86d0ee718bb09715c338bb8718ab30e438e95bc13c4f44f44f56f3265b56325a27ac784ec97484282b1ad64e45057521c2ac5a8559822e84f843a7264c3056b2c416f58c5da76bb94b09c962a98529d29b8a5858c8f25c4ac60d4b12b61ca98e615a4745889313e21c60c5e86d2d606521d3b286b185dc972b65ec60a562424aca2a9617a54c95a729b8958bda7294a5e09f28c28c27d290e623c9d87b25c0f64ba422765884b9210aaa961948e9624e5370a326e61cab1b719752c9497b30e1629c9812ce97a3e25205a8a32ad2b54c2ad6b1634bc589ae052a762765a8ad15e2f42bc3296227d370a5276256988cb98218550c9dab62d64859b1412564ed6f0c127665c8fb1e558a193b4a42c426435c891372c5690bb3a42c49115a16c2ac1f98f096a524f85e93231e359461495a4a58911d211f27ca319428c508831224ec608932d5530448ad292a98874bd27)
(br 116
(k 7 18 0x11d11d4dc2445cc29447a766acc594b13e2ed370a894a4b5530578a19765ad5328e2a64793d4c41ec244bb2e655c9d85049f10e458a714660a4e10a25a292a593754c4988f4bc1ccad8399824c44748f4ac12f2951d0a527a5243691e4ac6093158424c24d2b0be504b4843a66a28ab)
(br 96
(br 151
(k 8 20 0x1524c8cf12927c58828a9081d49da9e56c4cafe4dd2d12d4e4a384f92d55c5689a5942452b09d83587b54c851162ae4b52913b2ed270bf1211949c885256a4828e11a27c3d8e6ae8399522563685f4a427c9102352b28e9494a11e11e4f8a529650427c4394b0bb4ec95a6e2da55c969474a41444f852543564a092908726e9593b5152113b15a4a4cf28454c4b5432564ec28e10e9594528451d2d0bf1574ad3b067a765e4b689da5a9ca524d427c4c8875246912b07312245847815c992cc7b12129c1d4478bb8f62be9584852b2a652d2927c25c51845ac64dca519e0ba33d3b1372c51f)
(br 161
(k 8 18 0x26626aab8e34a49b83353726652c958db0f62ad2d1294ec4b5650b591e4dd4912927651c7184fa6e4cc3da4225615f4ad572ca4dca493b25a9883f8ab84f4588715dc908ee4dcab14a2422946691e1621b86717728e5189495f1561dcc39471470ee1b61b96f2be0ee4dc750b150494aee28eb193e045962558a5a5253a3e17e0bf5c49095d292a3856cb5a8e5192b1474ec2fce30bf4dc07b21c9b93e3343593b23c2b6518cd54c4a4a994e1214ec9b8e32a65d836a214872d40dd5709247c508a38358e31dc8f9462769095636d27)
(k 8 20 0xb28999374b429c94a7652410e4a53b05092116a5048751ca984a55f3024f89d8de2b24a49d9562ee96a5604d52c52d2928212ea98db2761b64a4cf1552ac2ee33ca99630f6518ab2944ac6d99a8f85245653b4aca78a9895a5a33c6d8564871b69da4e51451d3729615319ea4a660b52ac6d85dc8f57c2ac6da7651498aca25236c36d3b0e64dc2c46d88f2ac4eccf47d390db04b4ab1b6909372be54c0ee5f9212d61a4668db14654c528224ac9211b6c5977146508cda9e13e484ab4a42c455a769581ec678a51b694a6615552cad88b0d627a4acb19210d61443aa8e0a11ed3b13b2c41791f4569464ec5893d24221452956272678db49c5ec26423ca314b19d4845552b4a451ca59332a69e93e13e4a4958a5a8e2c6a98ba256668b107307328a4a54736c2c45196324228e958a52ac504cf47d57)))
(br 151
(br 86
(k 8 20 0xbd82f5474a4a589ba924d45849da4225222d2709309f4845184841cd5d4a41888f10a4589da4e1471162852929e27a5a53712947ca4afa26e04798650850ac224e2a4934844288f8791ae2429b890ac22c4911274cc518f634a5e438937256a9ab628e58d45015c4f9422b6248a70bf1fc4ed2103d9421e4468bd47c37805a508922a4931cc4284283d97a3e849847c792f41eca32449701ed932c69d8a596347c5fc5744b92652ca385856907b0c61169db0a8f8509762f5450a2a762648fa562824dd7d027a424795309092209e1e4a1322585290a309147ca88711629e84f52949c284614970c2154176a287e12e3a890a520aa4c828c3c91f13e4b84f24e13e3088f025c79284308e6aea3a528209470571a41414a47b2f42f4852762522a63985191e33815c7f0ce27647a6e0ca1cc2254b27c4b9660e21524841521d9421422e9274ec4a44ed5712e49d33069324cf)
(br 76
(br 148
(k 7 16 0x262079284988dd1fc52c10a50aae248b30a391d0f2508508a2b48989462ae548428714cc3369e89717a5a4b384ecb313e28c3d8a912b5dc5dc2c92e03a2a5ad03d2f56109daba3246b86b97a296959a96145b43255d4c4910bd03d27260495ada1575845faea2a66055d1274ec8eaa210e0f6528285372be5a42c2285854744dca1ada224930286c2ac28e94b4b48f8d711f51d21)
(k 8 20 0x49c4c53d25a1528e93b035d210545214ad5f1214ec2ca9da66276968a192d09757c95a3a2f48f296b0856ca48891224795929e2ba989652565f4a586ea5a4e49a8ad8dd17e53c95a3ada89693b049a5655c2ae4799f4ec5a4968dd2624e4a7ac611e47d3358493b4e1121491123985e1123889d9660ca2c5731472c64b46bac253c51d3d1570d758d2b028453d616141cc652942d55b1662c26ea3aa98ad9432da60c32a524a998558456ca4a4224215cb117b2b6a1a3a1952ea9d89d9422cc4f8584908b124c5f887090a9e2fc4ed611ec295431663751d17ac68ae92125aa38b185d942a58c9a722c229415d284a528e56c46a4213e2d4894ac13e3d89704fac6a593d03da3a9d93947d37))
(br 71
(k 8 21 0x2144392b6149d91f0c30f633d7312110a2982152b2f49c81764fa5a4ec30d2b15d2946789597ab084b84b9350a519e21c3a85d194998d613e4d43b04a986b989489f19e45830d2b10e9d87b01747b1942f5312eca10bd09491f5842452b091144939390c23124dc438d29889399e0feb98678872cc1ec598cf1c4410b51762529587b0a347c4585e8494ed3d05e8ca29c5a93d25633c7912b05313b2949b83d92ece8dd05333c33cb314213316654c9582e2095215713949c4ba6650c4844f499a5254d4715f19eb185e8912861862f5471ac21d3b08b35c284126949521a4618b510a2f42951f12e959121851942f53d13d5d495898865214c9)
(k 7 17 0x11f2420b556ca10930ad892508d74a4284949391aea58b594b0d604927a9395d12e5eca588927235d2908f93d4a4a19450c2459222962b64e47b0a122ca18a9ad6548be8bd11235c50a562c42145f45156308f922a387b1ae4e42ae989612422848952c52cb1139252474b192126652d6b048a52252448b11aead8a28a111d27228ea1a524584b8a115f15f47d31097294294b14ac65))))
(br 156
(k 8 21 0x12726612e13252c531531c627638cb58b54ac8faae12e2b48f90a0fc49d4312717c36c7b5dc2e2449411222c455d3728a2529985656d2525551f0b147455c4ed292a64dc999451ec1ec4ed1f0890b62452926e1b626e0dd2b12247c9712716a71932ad89d8e30db10e4cc9d93751d3103d93326e4a45e92d2e25849912213295836c9919a4f51f08617c244a08cd10e1c48913d4c48f0932be21c2f88e91f26221c25648a5252c9992e23e3d835c5547b2f6a99412962aaa18a5a3e2e22242485c4492445555108950529097065244a08a91561563d93358447ca393523a1ed450bcae25249e94512e604b091d2a2112a083889147c224611b647812d2acb3aa6939614c55b12738ca3052c9f47c6d829d1f4ecb595326a2b28e8518ad1b694887266598a08791272a4cf)
(k 8 24 0x24e1ae9494707724e9d8a493d1274a56f11f162a993528a2962fc5788f2d64a53708f9472be908aea761812ce2da8f9861864483d93d51c52d5f1274ec615554a449c59d292beb7890ac2044a5293aa623ea289094b24e0f694a6e4d417eaa94127a8eab60c328e44a664ac0ab184a10579423c88e8538f24c81bc7b15e4884a48f8f2a5850849a6e142a297e2765894a058a6e54c9491d1ec47c1622ba8e214ab2665988f8a984491e4a49a9455a425a28e448a28aea8e908968da19c574d714e8f93d26aad9330a512d30c1ec4492127c2242657117a3294b04c8b129e2b47b14228e1d46b8c28434a4529125584989f0de21c18b2255b2a65582252922c8f1b6938ab94715349d2b08714749caa91d38c23a99847d4112952c2f491142938d737447cb328c256a385589590a2655314138c09f2ae42b8a6c52912b624a2895ac248531)))))))
(br 102
(br 113
(k 1 0 0x0)
(br 116
(k 8 20 0x5485789d93711a4985b2cc4c85993e17e518448bf15327c514a333662c5f0ab8872cd1b01653b224b70b32ec06714d0611bcbb2be20c812364f88911a146578b71222a4c10b314651c93a4612617725a4896e2642dc9f13f095534af12d2764dc27e2bc8d172a79660f2144bf2920932a65985989313e48c8d13b2fc0fe4f8d615e5c8bb07311b2bc5d94a264810408aaa9249c9f1721f43c88910e13e4684f92209f5252d23e4ec28ca58872364ec5d95e10646c5d94a60a520af1264482351b4fc4fcbb0bb23619ca396611215e2b96e0e12bc54c771264dcb291f11e46ca511b48d2509908f1462b624c3792a1a224440a7e2d24c85f8af27c56ca92245d8498bf10e27c4ecaf23623c5185d96e276688b88e25281fd3b0bb91a8d8af32e19c46d6713b236ab816c912dc1bcbb2cc4ec5991b48d1d)
(br 96
(br 109
(k 7 17 0x11a292348a917209a1a4a511f2c42945d8ee21423c519420ca2143b92e0ea57c949530a612e20c9b92b4b442851aae28421d3329224651c284ab8a34a49b8ab972a7890894a924e45489c91a11a3a8b95b49f08d94a18c99a7610609720c9f0fa12e588484832444783312d2924856303292e21ca38c62e44a44a47912e5283c92914c4a44888d2365196e13e21423c8d10625cb3)
(k 8 25 0xa50ae2428d81062964695e54c958ca0ee1060af20cab8b18b6ad68fa42094a3e9091a5b89692e48c50a360d227c548631321244a48d0ce49c4b86f10e284a39232929283191e16e5c946058cb746ca313e48ca705789489f194a32fc738b09370a4a5a5b94b14b534a191f03e91a27613925c8d18ca694308d11e4382e44710e23ca193e91840a4a0af27c1024a45c894961272a993e4b93714e2c425a4a45c8b623e5185c9291124b96e11a11a25a4f92e2ce5784194e91a365982ee4ac9989c8a29334a49592e4dc5393ea99210a18bb95714e5256f27c29e2524b9392924f8994b55f02349f0ab93e31a364dca492115c494948de25252ca186f09f2929292151c1b420c2a6a4a5250c46d2d24aa788f015c972143c88f03ea524695e28a4849a9250af46c9497712cb712b25a9384f49bae625a949490be8792dc5c94950c2dd532662cd3b04f97226a4851b39cbb))
(br 91
(k 7 17 0x2721b62ca0992ee23a4f4650929086928d1b2c412e1061d9121e49c818c9726e5a457044a363685244849108ea365348925c25c4996229c6538414536c4995326e23c9996230c5d8994fc08d1772823288f0b2909692925892d0d25984b4db016c4b9222723994d2cc4b4a30f28d86d2925c86d82888d92236cb30f22ec908c31329481068d8db2c44c83b84d3840ae484e12bc348732525284b41cca3224d1)
(k 8 22 0x5724c5326639cb911e4b8792425d835c598db0b51b63485991a30c30c4b421d3f36c599522bd390a218417230d391c41869c9121724c8a10db2c428a9181aca595e2a46b823ca12d625658986a1895a522cc5d8db132908539a251824c8126e514e115305f8a992a244a389938421c9094225c538709761864f9231661666d90a061a46429a209736c958bb142384a49390893444c94606d8d717e2cc358bb4fcba9462bc3c857102265290810a31ae548af122224598bb12b2525089929214630c5d87112226458a7250c1492729586f30d2123d25058a4211d27c21c23c9309727c92962126a98499525989c9c234428c1024795228529025d290e2a992110a08f2e49f1a25d8518294a30a31261c4972a44288d051a525d8519720a65987936c4e49d8e114e3449913939d1b)))))
(br 141
(br 93
(br 110
(k 1 0 0x0)
(br 113
(k 4 11 0x1212be2a420d2f324938972762bc528e7)
(br 100
(k 4 8 0x9692929a47414e7496625c98921)
(br 112
(k 8 16 0x1262941dd5309387724454c930d6484af0368ee4dc9684848511a29aab899146608304748ee4b4a50af8aeb389e8a32c6475272ac24c528ce11d0ee748a50428909822d44130e52d5f12d54c304488772422d46b08d28c2ac9693523a9393e0474a324ca996310a2a6578bd25a5594b14f2c627c2bc498bd5ac5aca5a729e92e14a0ce17a17a9387725619ca31774845a9370c110a56c9a91d3a454ca127d2f08527210a508b501c43c92606d1942e90652c31a9e0c60f24996356c5192504848e9264892d2c632c4a4bd16a4e53d0508ba5692e12d494494592ba0c6264998a30ca4b5210995a4245292944b44bc9684195e3c8429320ca348b2a72332332a693949428d29304b7)
(k 8 19 0xa306d10a264a10792ad314b49f9a229a494a90578ab344b38a325e49cc114a14b25a2761065592d262508a72bc4c88d1ce1ce8e937099295212522965c85282652f28213218228a50a76494a094d294549394dc264242304790c14a44883190205dc7728479034ad24a4c14ec29e5a4794c44ec9915252a5a14a0992952d1f405992294a5a14a15a488f22a51d0484b708b25a234c12949c89907d2a44295613e14d1ec4b48f1320634dc9d929304549421264dc478992ac1ec5189929c339726d825ce71225a86d8a515e4b4e9)))))
(br 112
(k 8 25 0x2644f89727e598774851f0d224a1ac3a88fa562449784c9254e4ab90a11f2dc3b95628c13e9b897025c895044f95325e564b49392dc54ca509796ed68814b40da2051f4a4099a52489412c64688107729455cab24620c4b93715d2dc244528b21d453407728a94a7a7493e0a6ab2b1a4a081332615630ee4ccae93f246c689189e8e94a4929592869c84f43ba521649c95a13920c58cab13e56427c9ca9a13e9497f13748c4dcab95a9095e25e4dc9199607727ccf)
(br 110
(k 5 12 0x51a522145052d15529628211a504a596e4bc59cb34a4750b21664b4912c60772ace9)
(k 8 21 0x9d96e344538b328232c678658db49c053ca336c264b74c4688908d1284234e924465a5a123244688e314e32c598fa1a204ba422352d13729a4a45493e142678949460a34b49da466d8e312332ca505641b55316548c15d373120571e454aee234db1230b26a94a2cc658e91a25586d96a15205596e4185585196e53d3913e688ad14155427d2909f2cc71815a9193921ccb16a3a4af12927232c53c989532724a4918948b78468fe9d83b87f08d21d2d09b8e68f9562464e4cf0870872accb09892952c3493725a55c488a91423c826e23ea6aba4a4a11565b9b613933c970db2d42626d9452521b46584f8d52ac5493528225c5a94626e3543489715e32cb315538c749720ac9161391649907f23c23cb916a14b484b115a6584f5392bc0c2589392424b49a93e14a71816a4099620c57895a4218c998e326a4b4970ab29c4f4b70ab354e7))))
(k 8 25 0x508504b72ae2ae262a392307c50c8701f58452c25ac289f5bc9c9464f4ab2bc6793715738415a48c9d99e4a49b8bb4cc2fe70a5e4ac344910a59a2156988832663851f24e39c3844ac4ad27252b995b2760ab27e7092f0994ad6304dcaf2c67089396252d2307316d2ac709291162ed4312f28c1c29f856a4e679961c24ec0de709372c69789128e21c4fcaf28627e52d232cc29e1168fa6e058cbf52d452d247c4a4ab897a964fc515634dc5193303b8ab0f2a288d3125a42d297a522652d077266918978969451232ac790794ad31294db09195e718dd))))))
(br 116
(br 110
(br 109
(k 2 2 0x4391d)
(br 148
(k 7 15 0x3ad4525a0ab23e759491862cc48c15d2bceb47c6191d5149527e49c99815675a6a4749694513a59c9f82bcab9d62d4b3875a5612aa492d1465141fc2aca716a49cc12cd1b09319b0a515b1d6408a35252516a304cd0cb04099a968731463049392b26a2bc9f)
(br 101
(k 6 15 0x29e52cbca6e5444d53f13726a50c4e87f49c5a8a889f4acd915e4b426e13d494b727c9d89525a51c938b5334052a7e50ca7a4a4b4cd24e598bd)
(br 140
(k 7 18 0x16229c9a80b32bd532942cc14a5995e29eab91f1521021a45a8c3514968754d44acb11aa7584f4eb49c4f89a829a49c8d94e1dc4a89b0a75944f8349562148d16a0fe1634d4910f22541e44f0b20ce23c6302891a23c4889529c66c7587d0e6408534510ce4ac9f2941375d5352a23a9866c81fc29c478f246c23c2957105129c209a15442249893e6c92d1622a4bd)
(br 146
(k 8 20 0x2cc132548ad966a48e13345a93525609114726654410e0f25f89b2cd652951b2e248c15e9a8544998a34d4bf47c24c5f8ab20423654a822dc2954d0ea7581225888d13a28220cb70b728c152b894d26a57a3e1ac9589b2b216e2bc8f87b47475815e1ad270a94fc24e514910fe1e4668d227e4c4854745b96605fa3a264429668d8504184a2a3aa4951102292968eb16e559ca1353ac408b51464748f9860e528a5f87f2ba4fc9685f8ab47c9391b16630cbd)
(k 8 24 0x2ac96a6a23e11f1265794e49c9194f2f42f5332562365f8b528215e2aca904b4a708d1120fa548a28d21314b4812ac1364087d2f42445793323e5888d94b2464cc53394668994741ca969572a257498824e8e88ea7a55cad92f524a393b26a0e5475311355744c55146c9f92b24623a085474539272467282a51d4b54104281d03aa9249c969225142445f394254a3264378b52cc04cd2b2bc3c88fa9e7287294629c394994744e89699a2d4b70988b395e236958a53ac4a89f23e2d4c3))))))
(br 100
(k 7 22 0x28e2b69a9692ae24ea28a5a7e2324fd372724ec27459a5611e9188ca627284dca795f2e648ce527e5049ca3e4a492815e598bb08caa22c4ad8812e62329894e2a21565143e9961245896a135464588810cb2ad7908c95e15cc33949291f25236d2d25e0479313951914e4fc8f8db25e4a4928494a710e254598db28e4fc9b85792d4bc11e8c9ca5da3625a4ac4b51f1764a44a8d124a23c599d626e0929d6a794623c4889d16a2ec9a8af23e5b8e7)
(br 143
(br 101
(k 6 13 0x1411327289d13e2bc548bb0294832a429458c4ecad96e15e4193e4dd3f06d3945a99a0c33948e94d27a5143952713e4ad1917728e2d4b389d48c4fc4dca916e51cab)
(br 109
(k 5 11 0x5d8514bf0a53653702ad250bd2e4d91824ed232824b47091d)
(br 140
(k 7 19 0x6184cc6888326e2a445a6a759272562dc27c99827c9e96e234a708d49c4c54f1290ae8a51e49996e0a52dc9995627c5aa8a27a11e22ca503ca8a5c49a929091091234a50ab14d2045286f1eca70a5224252288a527cc3022a6a758479aa6c82ec4dceb186354a691d3449992d1064ac5e97e38c0871e44194123a234c3246098afe2f843906474b595b12a5b84a9762fc759ca39c2b69a93d17a254e1)
(br 141
(k 7 24 0x2a626e53cbf2ce49c518af27603b97e668650cd4f42948d1462d52908130c252b69372d2515350e13049f026a2ace10ca4f8772ec989371d623c8b4fc4c4a909ea6a4c4e717a13525257c9b97e15d4d4e719a19a9285589b97e5d8c3344093a6a4f9c29692b1b239439c9a93124a20c468a317e574e3)
(br 115
(k 4 15 0x9693ea099a4cc548c12524d4958bd116474938d1)
(br 113
(k 1 0 0x0)
(br 114
(k 6 22 0x18226d1d0608409368eb12332584a29534c4be9712ca23a1366085f5345f93916a4b4b71d628c588bd26a29c618bb)
(br 112
(k 1 0 0x0)
(br 142
(k 7 17 0x18526214a4e498ab617e608c284194327c4dd9b0ab0a33444d97e9f8574d12542fc8f06153f13f4945c93e1e42ac9511e5d826c559671bcaf08128a5a43449294a304449532a42ec92898852a4a5046097e13e4aa926689b84d96e4cc5fa5a29c618d5)
(k 8 23 0x302244528af13717e40852a6217e2749b96e14953d3d1a24f816e1b49f1f427d9b2553f09c94a26eb4844a82524918a9a9a1562dd3f0a926257894828a4a53f0da27ebd89f86d24ea994927d4114a5da4a6685d8d130421d3326a04f4bf4a4d13ac958bd14d0791329285c85a5370b7644be94a2ba16e66866a625152912926c4dd5f2ac3348d1292d40a28d21724f90658c4696e53c254494b70b72e44d95625266a4611a28a34894ab21d45e8a309294e514a53ac13e2d5250ab234c336405b89183785f246948c12625da7e05f26e49c98976a493e2a4cd4b427e0ab2540954c55d14e4f496976545352562a44c4d13ac61813f4b4b29452f49492b3ad410bd4cc9392317e364d5))))))))))
(br 151
(br 109
(k 5 11 0xc725a4cc608d911a0a52ecb2873282474638a91364b4bf)
(br 95
(k 8 26 0x12520452854a5a4dca3892aa624ccd09490224aa68a50a59454949d892976a48668b3a9255c98a36598eb13f48c2ae609450a510215e15e40a4a48c499333351d02594a2644752d34c14a2651b11b2145952527e2d2a28529824e45488d8c10c61fc9f8af4745993309b9a62cd2d0ee20475a6a0af34cab92d15624c408772a68c8214498aba8a2d24f4ada6e6989d0352a4474af0ee1fc294eb10229259a5639c6a82bc8d89926a057ae25884d35a23d3b34c57c910af4744752d1d655c3b853c7107d2c416238a660e24095d14f2b68e8b99067388e933334054456c632c49313e2a4479a6b88812529298e10e2bc274c124a294918a909d98e8c8a49767186991b2521dc668559d6688bd)
(br 99
(k 7 22 0x8d17912d0b3926126c092d13b2bcb123a5e4a709a0419622344cb029583091d0e24c44691e2a263d3534ca68b30579562648e9233949489491d33411ebf89d88b037ab6958b10a60e23ba9e29e2a2ad84696a2c4b307d20c5b53339c13b2bd190870de2b445838a9e0af22c930932d4e71512e42d49f1322ae919c609d8914b42bcc89d63884ccaf0eb52c8eab62561322b55b156698578d31565386988d1353ac4ed67464d5)
(k 8 30 0x3647282ec0ea2b64dd410ee494b314a20c49cd14a44c88d93b2349f09f21c24a5046896626c708a52ac1665d8831ca8e84b45a96647452847481252176b885cc52966989414948f33436420ce530c23a9a9712ce574a99491352a44189f13d026d4927ab39792c652d351675cc52c6a99b08f27c8da9e50d270a726a688438fe4ac729a60d123c938d317a4aceb1c61c206f524a98a50e11414f49695514e8d943256598e30949273225f4b495f296504bb92d28e29caa8ab46ca4a7227e61c52a624d40ab1822b62ec9a9663351b0de708a74742f49a8e325629d190475192ac969273940a55244a51d28a1769f9272cc5493317a4d4958e31ca928ad9863546c8eb063d3508f21c21ceb11220c474a71624a86d0e209528aae97d15a47424a474951c49ea5613524a0935754f127474a52821254acb113629c464d52a426c49c5588a21c9f34caf0579c2334e7))))
(br 147
(br 109
(k 1 0 0x0)
(br 115
(k 7 18 0xa89291c65d8a98a4a3a292a688c8358832d64ccbe8418e2588a48c14752b05251d4ac5a85aa8e1495740de1f52b5ac5d93b16a52d4d5fc1163eae629212d17c5a96620d291c22a2534949331454645353d276718b78931622a42c49f32cc70c71c6668d1)
(br 99
(k 8 19 0x29e11a4fc4c4af4b4998cd08d14e5e4ae9552921aa176a48b153c9291e4ac66c1fd4b0d24cc308a732c13f26a969961f415e65a6624a9595d14e41846846a923345393d26a9182641949128a17c21c9f88d2c44fca78d21cc4fcb919a1264e8a595e658588d794b25a62c6694327a53d470d62b4ae96e27cb504c8b5126918832be11a9e92508f2bce30831322d45b8539aa8c84c853c770aa9712bc5bc9f2c421d351710d215e3b91a1623583895126247a5616222c9a94f14f46ca70c11622ba9d93327a29253a3a14e2d64ed5917f23a418ac932232caa862da658969aa698e1)
(br 91
(k 7 23 0x929412ba4ec689662d45793f2562f49191908f16650caf92b0294a893f2664e54d2e2a29294dc5a8b393748c6680528f2a8a32a68b513292891ab26c85aa6a24a5049f8bd26a4ac8ca5a2523451d1ca3840348da5a9612924c4e504fcb5394650e511a8c9370c313e234d90d948c524cd32c09510672957464e3)
(br 87
(k 7 22 0x2ec25a9495353c5a92514f51c99a92292a18cb27e4d49591b05d93d05d93e4d54924a8d8c30234c12cd1d17a4ac999c23946c8d50252a29828d95f29a4d49c93127a504929c602ba38452982bf9c629c5ea8a5549293d25623a2f4469ca3651909892a4b49291d098a6a4b4544d523a548a88d51b24cc770d91623549291d2a226a99ad24f4224143544832944ad3d27cd3)
(br 113
(k 1 1 0xbb)
(br 83
(k 7 21 0xbd89a8d5162a78d90914644651b1310a6a8a46c94875a6e5649a9b220c244d530c365230d111a48c8c96a0294c31e49189f1324d4d92ec1d66aa5a06189f294ac8bd16a6c92d11a9291d1c23942d46c99627a30c4685a49f2a614a8d94109f15146d3101d56727cc113d22c3649992a9a88d92d2ba54c2c48d9334c4a90bb8d226e26e9e9821494d5313442a4b91aa394d3)
(k 8 25 0xd923a46c4741415249593f1ca8ea7a04b55353ccd1d622c9f8499a2264708d94a44a5351411aa3444ca6209693e9496a0c15246c93f1161dc06f4a45299a478e548c8d9660a596651d491b23ac13a5a9a23848da4a0d91d66aa321260874d4999aa6981bc3652d1365748e9232cc01489217b53d4d2cc438a513250c75a922a4cd2563948d9191c23f86988f0eb17634d2d24a4748d872a3227c4187f16a61806894a2d4b32464f92525a24c5499a3ac6c91b23230c6994604ca6e2047f17a0cd2d49691e16a8c84184dc4796a9689d176439231a627ccb))))))))
(br 115
(br 102
(k 5 11 0x13f27c5953329a5049d8548a7a7e9193914d4b48d8d1)
(br 150
(k 6 19 0xadafa25614f2054912b56c28a3a1492d29591a1814ac53c5a9331162cc9f9624754d0b12fc2b62b6418814ac53d1d17e9d855d1d27616aa3a361494cc9fa52384c726a48c5d8d5)
(br 90
(k 7 18 0x1260911442e84ac59922544308275711963891a06b4ac4ad3f13f4a4718d212b2e651c9fa9a4a53912b16d4a53b0a89c68d822c4791b152574ada6619627e0a42a471196a495b4acb11c263827d2b17e4e48d8e114e2cca098248c9b8d1)
(br 156
(k 5 12 0xf208b4ac4a48ea9e11d204988e14ccc71a22365489e91d0f231c959352aa60852a461c28c941)
(br 159
(k 7 17 0xd12762b45888715e5f8e304889b15a2649ea8a5d8c3057cbd93e69453d5509f3052b15e13e25638c8b08b2c51b058b0e57d331661332345552b14f27cad31c08b46c9489da9e6393314a26d510658b34ac378991a218e99847440a6653caf26e5049d0c704398e99853cc75f4b493726a54923)
(k 8 24 0xbf14e8e88e93d0fa6353511d57cd12561fcc10c12bc8c9292ea5142a426a498bb3049894923a4a4e30658478589965487088d27410e7195a2ac19c474c1081274468e12fc11d1c2c78732fca38930bf20c458e311e5acaf4cc23a182a49291344e8bf876157234b495522c2c49988b1c241853c57d332c4948e11c451c999969584c47d13b474bc96b2522523848e88f13b38c95a6608f4ac8b46cc70378638cb22caf8c34ac31d192864dca09351194cd5106897e2b60b156c658a495b2cd2b17e2ec12ca785f2b456c959562b6a393b0558fa22d1b31c1266386f2a40999292fd1d2e2534a994928e22cc712923c4752b045a92598bb17a4d44d4e314e354a195e48d4b))))))
(br 99
(br 112
(k 1 0 0x0)
(br 102
(k 7 20 0x16a0b51a53325a494988308488b724656caf9472e237830a662d43e91a21c6244f9560b71561a42ac8d08327ccb09f1c64c44491e13e38d4317e4c8812a616a4944fc9d89da920de32c32d230cb4cc32d3d53c5a4b88cb4948d53425a244bf09f4c4262494bf12246824c812cc2cc690772da2929885aac2658e34a411aa48e3196081524718911320de65a9e0cb2653d0204b3132a78379962fd310ab0a915e6592d4cd1d)
(br 159
(k 7 18 0x17d0cb5acaa86590e41841a6623a50cb68e32342a232c398610fa3048d53c2352548c1ca558cb0cb20d2d0234cb24a514a78db48c9111d053d2d4acab11d4cc8da621960469969993b2ba2cc0da6591614c4c5250fa968e323657caf03944ecd51f51d2664944386a95e5f8958959330cb48cb91b65a8d3)
(br 92
(k 5 16 0x38c51c8f1d6419570ca0fc20c6f48c5794f11a08d32cb513534c4f91d)
(k 8 24 0x26624c9497e5ac928b310e53c41857d2b51c1aaa589997f14b2665f9252de1bc41a761252766595d0fa29c6ca8e13326223c6c9290b62c4958469ca28e65a5a25652c162a39962fcab53c51d452be0a699622d2d17e25646aaa5786a85fa7613b35499a9e5144ccab256254928871061b2a3a322de26a9994b28a5a8579770961aa3994f10e4ec4d53307d08717e9d8a72da524568c792d0aa962438958a22562e87b12d1a49c810e3687d2ce588690ba2b5330999629dab21555f40725790e63c8d060a569aa8e6984d49488926622d43135266968598af4ac574a793308b2bc588a94ec1332be968af4d4b8845aa653821cb151ceb187156156578458990fa29625aa79291325595f4ac699552668e85f82765248731e699351022354715f4c42c49a9224a51b03ac9c89d2fa16d2c53b1022764c98927ab88292969622cc9e89d0fa25a4c8758d22055929a4a54728a55c488b5a3a27d23)))))
(br 95
(br 159
(k 8 26 0x5244a49e94326229a176264a694109f2d4a393308d09f1dd254a42642cc5d8ee8e88e95211a72a9224a16a0812ed1d27a1492ed2527c688e521409109116e3e8b527c60a5239416692a822a42464fa3a968166948ee4b53b0114a5494af334718e117a4ac6a8d3147051549085494e115e5d8bd2ae3ac9d9372621768e8d3056d1d2ca0469022949f4a491a921665793b1311024dc2924c92915e2cd1d2a64ec91aae0a9495470810ab93e948d115e9e99a8d852860a3a34cdb)
(br 155
(k 8 29 0x13b2ae2b605f05f186ad91a294a484c54914a56d51098aa29d93e8d860a3a27a929734d49693334c9488112d2cc1462d4295692b63ad350ea2044c8b12824e4948cd0ad9a61a613b574a329660856ca50775c4cd0b8a929c8aeaca4cd1d02b64691d14a69a765949c88d8932ca4e4b88ab2ec264cd266929a21a24a47593124a1669693554c2961a25454907303d3449286d4ec27c850589a24484ed5b23a9189191d14a54860a5a28e27c608ee698eb25220459a561760ad93e9a8a384f95a4749e8589a29d9a64e4999651354b4408b32a616675a3238c4ec8e9ca1a2394bd1aa14a08529d1d2462a4db)
(k 8 30 0x14d0ee52a4a0ee9993b2a49192d25201948713e54c46a920168235a116e408b515250d4126228e91a92574a28b889115e2822924888a28e9186b481122988b52ba9489e953046a92a09432623029494b0b551ca2a9a9299a304077295492762d4eb0234a999a244451525149c81632dc3ba922c6bb89d15e668a927255c5325a264618c1474718e12cc013aa1b0e2ed1d21c4a4b74ec6a94d12652492947236689350a68a693e28296a4a24a998968fa728bd0e54ac6d84ac8e943394a391b27653d19)))
(br 91
(br 149
(k 5 14 0x15e4c45593b394ab95f29e51c5a93927e4b41654649a8d11194ec5ca6e2d4294c327e4c4d9)
(br 155
(k 8 23 0x8d0368c12c69a92324a4f4b69592764883443454507907f1cd650a28febb834ac654c2d24591e1824fa322329489eab209f4653108130c5744ec479863449991a4fc4d46886893d4942b2a2a4613a94956528b500ad2464eca51654a57f1fc9a829ac4afe57cb8818aca4d48f4641221d44083494a5dd1911a30d6f1254fceb04193e0be5588f2e4d90ae93309f4fd292aa4e44c41cca7a7e3841e54d1d6224a09472a6929451294b413d534ae92913e5052528e4eca994925a29a1029684519614b32d2553cb305d8ee2cc9506c8a08ce1e52529e4ecd13341960ce0a7aa6ad8de50c929665bc4ecd11266688b09f99a5d80de528933349a8bb13a38c6d8bd1463c821c6892d2a65245d8953343988b146559332464651d)
(br 159
(k 7 20 0x4b4166a4a9e294cd03e8d14a53101a54f1a21f5292acb394312d25255455896a826587596a25a9c872a760cd4b4949674cc9a832c6c89513257ca082d2a9997534a0aca2b6a2947047966234a089513e32d290cb394cd0cd2d46d9332769284c456c559792ba26c4f85999650c6f14315b32d2506f14f28a598cb5942cd2913d26272899077344cd2668e81964f8e5334a185f2fe1b24d87717306b146a78b927622cb32ce918e3)
(br 163
(k 7 24 0x5ccad92d524b09552ba29e94896aa651409b2ccb9899494a294b1822d4e51294e414925a574b31ca534cd0b34a4618e11535144953916a3ad3d1254ec504618bda4a16562cbe95525aa492927659c719534c43944944b54f1c232c7197f5243b96748c5e9191a236c9a804ccb19a4d45e9251d648c3b8d125236d33)
(br 167
(k 7 28 0x2ac14d4944993b2cc05bc22926408914941bd450812529181c4408ab494379234f41029488d4b49d9662647089294a4cc9ca92018756c932cc99945524b28774953101fc5588f1462b42b4478c2244b312d4c4918a512d1ca19c1a9312462949b15e1dc18c9f126a49434741669291d14a27c9693325248ccb12924a6899a27a1dc4693127675865a324d45e8db)
(br 171
(k 5 17 0x8ea8659c9a9332464a41ca50ca9872a96274458a347494967276598af14e2468c8cb02bd194cce3)
(br 175
(k 6 22 0x5294127a4e54327648c99892a62264494e51650a4a824b465c7292314a4d89315ead96b2ba5cc4c933474b38e1145131394b39532764cccb0cb4d45e9191b61192bce3)
(k 8 24 0x598529a22fe8e92902a6a194b2465993114b3457f56c4744d8b365c2cc26cbf953266929431411dc2cd97092ab6594948931411bd1d17363d491652926588e89b0b332c47465b2e7289493b23a54c918772962924b43f8688a58d91d6bf82986111c1fab65ac9d9532cc538a48599ca659431c6bb818ce52ee14b2cc2f02f3442cc8e8d125239450ccb5fc50c9993b1dc3f8a731ecf85f0504cd0b65cc3949493533e4b491a9665c1caad8db26ac396654c9985dd3332c166a4a7629cc78e323c63c91a321ca24a4741cd8f252a194b11d1ca196949254ec65c47977296cf8688e51941bca198f27652d2d068982394832fe2d48c93e0cb13326ce525246454ce317a4d4af0525292cc3443ac3ad4d2522864a45e92d56cb32b254c7093b49424a72a464d42ac54d2d1262f4578a48e51692a6394b195d304a294b1762bc4792d4ec91a3a2529991914e14a658e35bc2bc296578b31d68c96f13e48d67))))))))
(br 87
(k 8 28 0x26653ccd11a50cae9534c45e8296554cb2ace52764d49c82a652966234504cb1623845e8e31560619ca2f6969530ce21ccb4cc9a8a72769281c609f504928ce21ccd0ad830a505671bcbb3342b8a72de38d5312d4ecb317a4d499832cab2824b4e547427ab394727654d1b0a593b23651d252d414f28e54c4382254b0a48ce54c3b8cb53c438de024c6f2c624aa3a92c095d28a54d41334495391d61aa9682049346c51c92a7622c618a716a5994326a9484754934c47496896a6a286a584d4eb1b29d9411ca08e9312c65587938ca18e129e4b4608d917634d3309e87591a4b45e9333547096728e4eca706191d14e50d3320c9284389d0ab234cb07195918f4c53323a53c6586191a51c538b313eaf91b46459c5286684f996598c318202951d1bc5599a4d4708cb24a5d854a362d471865a663ac6c8d34fc46465d33272574968d92ae57ca794724a384619291962d48d93f09534d2b)
(br 83
(k 7 22 0x438cb046cc33946d8fe59c9d848c48d1d14a4ec344eb23ca1b1e1375fca993b2461bcd791b29650cb38be15c13b63c8f246bb891a8e26e36c9d92923663ca3aae0b31527586f13a2f4688e51b22626591d0254691a27586f4a48d9471b648c4740bd231d630452925236698b553c26a2ec5e8d11c24ec65a3246c9291d2661a69194757c1d634ca8a6a5746d8e526e4949d92d23a48c8dade13146c9f)
(br 79
(k 8 28 0x4c40ee0bb59c9b84993707759d412cc4c99a27e6589d9a28e8d91ca378408d107732c830534811963945487d1371961f4ae8de3444c89f9766695609b8892cc498a517214f2cc6f13f1f4688a33348d26a0728bb5042ecd112666a360bb1ca668cb48c95834423a26c671bc729664b459ccb01dc988d1684c7899334659561b29181fc4b4e51a26691a05c854956658bb019cb353c17cbb1361cc6f06f54c32c833349d9232561668d8e14fd250cd2d40339a731e0ea5a93b52416a204a0afa58d3714a48c4389186726e929660969025998f54c53ccb07f14a0de0774948d2ba4ec1bcad8378fea796629e0be32d2d2764944397620c2ec9915710e06f1dc65a6e3e85d96a9f84f53b0a79314dcb589b0ba428ab344cd4a43851905994d27e4eca188325a474e530c15717a7289d1763849da324fc9c92b2524945a91b23a718db0548e50f68e9591624d4958cb0cb1dcd3)
(br 71
(k 8 24 0xcb1b2004b19c1147714151c792043787152413d23a4093728e13d1e442a52928750a09532041e51d0ee29e5048ea6e379561021bc298870c24682049f8de244a52cc4c8184b314a2641b41bca511d264969526580f2494b30d22a44c8812ac36889394cd0b2a6a4acc39672ee51ca48d11ca69814a5989549409b8de5999a46c9a92b1a2948b12464b4eb1b61ca718699861962cc334949252ac958224cd2521b491a6e1ec3348727624c758c31625a81d622d3523a26c5e9aa1d6618758c31262949a8bd11a2acd90d534c419252fe085394e309132d19)
(k 8 22 0x1062348e8378cb1c64acab0719662e45586f26430c9d85f2465e811d4dc66956658eb1c62ec5192b2469f8af82d4b4841a6a4e48d8af93756457d5b15f4c459a322669692530c9d854832d3723655a3a23a032c9927a9b956254519862449d92b11a48d3f0b31c6668eb1fc588428e3072aae1ca968fe0c3256b78db16611d34c5d9531b61fd2d1bc1bc598e313617c968728fe36c690eb24a46c6d8d34fc1ca34d3f1dc34c7592627e9d8558e317630d4902d53f4dc5d96f32c8711d019a989962c4474a098628ce5051c61b26564b4a4a8d8ee4ac5a92305a90e36432ccd24646d2d0cb0cb21c304d946404a8a91365a8474891312344e887136559964ac8d9ca3840c25999a3f8929764a4758e31b612d0ab55c588d12765248714a28c9589334d4f))))))))))))))
(br 114
(br 104
(k 8 29 0x2a66f85a84948d9422d53b0a111b2d4599532429396e0b72ccc3026c27427c8d10e5986f102ac98648457a4602964c850cb329eab8a79573063c84ca5a8dab258c9f98654c63a320245352cc1625052304f92525e4e5231b24c891ad228c4d52d0a09664e4518d956c2c46d1121669f94d564c30af5b46393b24e4ad3709b12515e5a4b09862849693b2ca2c4cd1d60a3157020ca115928cb99332dc578a950428c564285410ee469624da761466182bd414dc504b50af464a69271d667812d2c4b75242dc8d0695042dd3911b2042865b89c9664c82cd352e259441959282609ce1212ca9c8679214b42722ec730d21f4488a7116194a4850902274df26a14627261a326485d82851928c4e42bd2130c9684385d96650c57aa64dce1)
(br 142
(br 103
(k 7 14 0xbf15626224a618a089b1594dc2b24d84d97e2cd311210a12fd3946c2ae8da56588284292a0a8e4d8559634aca98a09061362fca3304182ab939059a5697a321424cc6088d85cc9b93657c61a665488308da6e4b89d9272365a813a9f95223c50939464739960a346c4c81953332cc9)
(br 102
(k 7 23 0x46c4e96e2ac399c24b93327e2244ec204b725e46c4198231c59810a096a9ab08892644bc790856148c92e709862e452c27e4654b1666195b12513730d2f0c34ec4cc9d9562846091b32c9180ba204a6996494588bf2a44389f16e1e4a48892b60a932d3b24646c508c1172988e3)
(br 99
(k 5 17 0x4dc4e49e9792360cb0812464c89f2853738c2f54125a2fc559311ce131304dd1214ac588e1)
(br 101
(br 115
(k 7 18 0x13abe8b387517625e30ca693f0f63043708d0c12644d83a2d23595b4dc559510b8a9659c5589b2b69c9210c915208f2a4ab0564b0a6e4e4be85f2a453cab26413c5f48f2cc30c1448708c9524e4992753314f2965e48c82a4b352527089047a72b49591951be9b9770b54c420c9998224e37c999315351b)
(br 100
(k 8 14 0x1f4891330ca284af04e8ca28e29a57c9d2242251b044a7e55822579179614b58df54c17623e5a9122cd9721c4fcb984689d1560de9f9730be448df0615451951f30c1862bc3991223c0ca6196614b21c1f51f2ee23c9713f11e30c6f08715e27e59ca992e2965984388f4d41bd8529a55a9e17630ce314f14f2662ad472ee156b5854c870b35acc30ab0bc9569f9312a6afa3230a2be6144646f0b54fc465472ac514a4844b0a9d8614548ca10429919119274c30a138c7b)
(br 113
(k 6 14 0x14226e4954b1320672ac3f91a1cc4580844c88709a51c50a6e4b8559462ec08722d370fa264bd16e10e156998cc95e8c89b8448992acc3)
(k 8 20 0x630e609f956508994cc18c11e21c911cc5589b16608b15b54d2f0a92ac244b34cd19043a968f8a0854a3e23e0a347d692b69b92d4ec25c9993f2621414944c9312a65a86c9562cc9689c93f07b49c2c6c7899aa611a5989927ea584d9b225e4ba325b80c24496a1640a216aac93752c9993213a2acd913316a5240a2c594923e1944cd612a607b15e25d255f4156d596aa595216a13f26654a6e9888f8a9093a3e9b933272a092d19716608fa4e64c5791a10e2ccab0deb58ac82ad592a46f8488a950454d5128a9f8db8370ab6945a93911a13423eb5b26b48398a91569884c820c4692f336489662049684189d1022f4a90836840a71bd3713a9f85992f2ac13217d2f23e25e2ac9b92d2665ec2a4af58453d4505f51d5b073081244468ab4c54b097937244a289d15647c4489925c53c18c234be89d2aca2a7e6ca326191b))))
(br 140
(br 111
(k 6 12 0x2642f47396618517a599311ce4ac4597216e5d84a84ac9b92e39cb91062a4504a317e13247cbf92515d2fe2d6b99722fcc348c146919771022ecc9)
(br 115
(k 6 13 0x10a2ac4cc9789696e205610c12664fca8b4e16ecc8b08b70c155d8b0a4a5eb7826460aae49c489332a24fcb9097ac25bc3045bc3d96eab9334e49b88f)
(br 112
(br 91
(k 8 17 0x4bc0f69c825c9996f2740a321c7b2ac5ca5e51cb18a392f49d5b099a5e54d7725625605228a2a630c4e58916c9d12e2441fa3e4bc274ab09c9721729784ca8a9685c89d0fa5e96624e25c25e5e9664ad250a295347c4c8bd05f09510a272c28b947c9389ca5e57c3b0a2a3e14626c42aae28a575772c649c6b4af11f5ac5eade2fe11628c5a89110ab78b395e2de129494941272ac850ab2f48f97e13a0b30c69c8bb2a6a49330b91491a42eca088147d5717a2de928fa9184883f97212351426cb92a68f8a316623e18d4907b2a648c998a32bc25654c53ac62cc518992acc1)
(k 7 15 0x5ea460a32564cc93a4a5589710254c0f64082ca42ac655982055a4a2745c89728c4c84cad213228d2f051a464bc56c2d90a19c8907725608a97851a462ae429825d82344097e1573042f291a7254c214bb2ac2d89f13a4bc4395e24628ca989197e1469781cc9f30428c7b15659855c3f94b29e428918b328a8f8a2a4e2bc28c578bd15711225ca590a2cd2515b12e12e4289ca462c23d8b083dad248ca34bcc3))
(k 8 23 0xfa4d8b311aaf8245451d45396e54c214c90c92ac9585097623c0ab324bb8324c351cafa625c4488b71325045094614e13a204177514b710a27c5597e23d2518626a30c5109114e11e5144097e30c30c515ac27e5b8c30bf08111a5baa2ab89cae22845d9411325e9611824bc26416a308a1524428264b547c578978b702652f5acab11a21c15621c57a5e1562799957425e5a8de6088f85791f3047d0ab14645979070c4789aa3eb098211f4bd6b0655cd3309a95612e23c3c87d1361724c8428990fa2548728e60813caf09b2148d0579825b89f12b13e409714942c25097a30ce3))))
(br 112
(br 89
(k 7 20 0x3484ca5e3042f44f80dc9f0bc4d85b07e5b820c2e48715625c2f0a991621c4183c89925c608ab13c2e8c953c10e968a7832a925b89717c4b49585186953caf8fe09913e2d8bd30c12d27c9909e12f28cbb07b25a2f87f1dd1b15e47c7381464f827c732f4ab8a9a5a0e6a38650ae07e558c304a8596049096914625c3c9392dc13e518ab1dc0912dc919391a4b285b07b27cc146cbf)
(br 141
(br 95
(k 7 19 0x2244b49a9410f25e4c31924e42b65a455c46986448c903912e4f9460ab2243c89a8a98731421fc51ad655c938b585d57c30cab1210ab1e48156c0ee2d4c308154c5acab26628c55c5d5345249c9923d8a689f39c1ce0b24b8428971e44f9860f29996e2d225a39d390bd1394b4938c2aaea088924a01ec85146c789704b1dc2c667c852ad6b2a61623888b16b76459cb738639d4948c27c28c174428e6a485acab956918a496e39cc1)
(k 8 17 0x2844dc851464f92f0892be4bc8703089b21c5dc9748c1dc1a49f30428c43a9e0fe2a61532f62f84756c2152105d8bea4a5e26c9584189e8650a31a47b1364f8a98a990a2f4c996353c1fc4f89b12b08353c4d90a6096e0992722e52d05b09a8bb524bc9212824e47716ead8a687b17f13527ca78b70c99122352f09ea483baca0b10fe448b713e2f90a2ae2ec3289d12216e524af8f6b4827d491025043c8b92d253cbd096ac22dc9c93d24a2f24b49cab613956d410b92f428aa794d04f0fe3196f1762f42b612d8f16e52cbf93527c2423a8b74bd4903b0770b718d2d0f22f4b384b46317d6925c176a485ec772d2504d19530b963cb38978978ee96b0a65c5ad3d17a91986182156304918fe2f45a89114225e0f66189e22c4b8978c32dc1ec264970c32dc458be10a57c9b05f12e2249f09f2ece7))
(k 2 2 0x51923)))
(br 108
(k 7 17 0x10a0752dc5f42628d8ea928812fc2049914d234534928329462742fd312a62765c81e47546c13155cbf2ad230b709d24a5148d8e2204b50246a29225440515452311e274970bf10255a4a4e4bd1254ac08f9772dc9b16616e5fa96718998b504d8449566097e6e82fc98a36648e7)
(br 96
(k 6 14 0x17e23613ea482fd1b08fa829584292748cb715e5985f8524b72cc4c93315e4dc2dc59a462664f9361360b0b72a08a0a929594f1934cc584ab94f52c1a498898a661644497e1412141a56f13110a5f8a146cab3749c8e7)
(br 100
(br 111
(k 5 8 0x224812da5e4a489cab2137674c38919722926189b976908958a4a76242524bb14930c2469c92b5e551)
(k 8 23 0x48d51073284995e48fa724845443751b53c10e4c89c94e27ca309f2d405489090a2769c95699a3601cc8b2ad1b1225397e0a79325d84292d17e1c44893146cb30a72bc4e4a79c639c27c5f8c5ad22465791f25a4dc2466448523e08148d511694b4739321231725456f014d6f10a4e8af4eca992d26e08225cab4c44dc5596217e12e25a4f8bf09e1844e47b0bf52c5b09d8a6a5a4dca584faaea484f8a6abe4ccc893527a1669ba422429c85989f06517b24217e1942493355c5253b0fc2422fb22af827c3f11a21d2d4c4851ce8d9861122cc2a24f817ea490a8d813e53c9c9873224293d27617e9b96946d2124647cc3010a4ccb1025aa49632143c8c492a558a7484548971225f8a146ca88f62bc2640c346c8512e2f429c730bf2bd210e20f648ca10af2c412e55aa22cca30a1146718e75ac142bc94f045ad615629c5aaa68d85f9372962d44c951262a38a8a4617e29ca308b2bc2ec559c639c8f))
(k 8 26 0x1724940d629e558b52964c52f05895e17a4296f2d253c11257a8a4fd250b726ec096514b14b5351f38c5d82ac11f10aa696e2acb29c6494dd0a12f44c4bf25a24a9ba562a20429252dc9797224451a6226252cb113237d231ce02c5235ccb394f2e4c30919729d85d858858822c5d89d5cc4c9866151f48c5fa72028d3f23e146a292f262544a794b29a71892a466e8e727630d4900b54ec9988325a8f986988b31ce4ac30cb11322f45595209994b2e41a52b1022ec488791424ec548c34c54105ba5630d210dd1424b4a08a927627c55899005389b214dd184388911424ecb7162136409231462ec4f8c34c49b97239c5e9592424e51b))))))))))
(br 112
(br 140
(br 145
(br 141
(k 7 16 0x57c6c94907f21c5e84585f2dc1fc5b9492cc54cbb15d292c793d1d639c30c9713d26a1592ec5656b1cea48adaee1a32dc164b31ceb9a5e15d4bc9eade0bb1cea482ed492ae29273ac61455258b16b2b639d590a1aae2aea093915d5149a8a28c3525250e749c16646873afa4f45f163254bf)
(br 146
(k 7 14 0xd68468b795a22d7d55c264872042dcbd1660bf2f49f8e61771cc618871322dd495143acae8a4aee56418225c9c8eb52456a8a07b5145b8850da664bd04f17a2fa292c48b71ec2288d25e62c75a660aa97627e9c8eb05690abbafa2f42eebeaba0b35dd6f05f91a2ec264c32822f54555cab0438d217a5b830c7d17a2ba2f44b96e4284594217a5784fca087f15e5192f1b41f4c10c1264b9)
(br 151
(k 6 16 0x2d257456415aaa8ab49d6f1412ba2a6acaea17630d3d05bab227256a6a3ac15e2f48f9491065b84e9212925598f16621cd38db1864d57705ba7a49c5dc2e5275544fd690e74844fd350eb4e58b)
(k 8 21 0x558eb234176469062e4408950ea10215e558b91410a108b26c9aaba2ec7593a33a369632b21565bc5d9631f4244c12dc13a26a2deae9555dc1f5592dc368a491a428514a393517d5045996e30c469462de0be2e48528a5e89a9320409065b95a0de2bc4c83b95312e618eb04195a2e4e71b604195a5786f0fa12a2e42fa4212e2ae428ad2f4157514a988b2bc619472be59c7599557459c6da4e5b85184a9022dcbf0bf29239c6d8c14fd4327a163514af95305f8b71ec618c5b8a9e89e95a2de4f44f5535542be4e87d4d4312558b92a6b88a29552feca8aa856a8a469410ab9451421d428cbb6242fc8d2a61466d8eb1672ae6184e9ce0a16545245096f16b2bd8926a16f0eaa292732a7396e2ae51449c2e4c117e5ba82ae8ae88f9572925b99516362c9e9350b71ec4c8eb09d2ba11f2924e93d1065b82755d2a65c88f91aa282bd7317e14926c46a8a28a9a8c33163ac9e94615720cad5f539))))
(br 154
(br 117
(k 1 0 0x0)
(br 89
(k 7 13 0x12209723e979570c3236c081a51b28a5d83ba4a4c9390992742748d97d2ce55c21c8b15b4e42ac73861a364185ea4a5685251b0ab8c209d55c27d1b5dcb4b0212d05d2f51b14ea585ea4a2ac1e445897236ae823e1db8225c47da724a9c96e15f2dc2b64e51b2fc958af29e4fc2ed2f13a36ca3)
(k 8 19 0x28c52d2f09920cbb17a12d30c9795a2ac2ecaf17e39c25a4848da5e684b18bbace2362369288da92a382fca396b46d4512f2eec988d8b728e15697aa617725e8da9653c20c9794f47c50ca391f4e49711b04f8912143f859d1b28cab94f23e618af0ad1465f830d632ee2bd2511b13a13a28cbb4bc22c428a105b17c518ab0ee1fc991530c346ce705a56113a9794b1565f4519450c316e2a62b261a5e1768f8288f215a50ce71562fc05214642986b5a3638228c56a722c69292e23639c57873a862365b95f1614bc46c7311b25e4949723e25e266a98bf05a55f2ac5b8e746cb08baa4a55c8f873ac6c98324b1a3629c5789d15f2ee4bcb752c2ce7392d25e9c8a187336c7b56c29c55c8f97607b29cad1392fc25e6194636c1534bcad0f625e618a32ac1864ccab2fa9282fd335153f)))
(br 151
(br 117
(k 1 0 0x0)
(br 109
(k 3 5 0x2293f0e60e6598b9)
(br 115
(k 6 12 0xa112e28e56c2cd2d2645e84baba25a574850b30b32acad13314730d1b0b315a30c428af22429c56a7e14e574c1)
(k 8 15 0x892962b4172ac8a30a351c10e4b8c609628c41956ad84290215624eb0851b1615aa9a7e23e13228c8713a2bcb30af0ee21431856a426084e82e5211ccc1843906172274a31bc2720c6b793a63c4cd5313324e28c4195609d50c2ec3d88317a102acaa60a6558a1aee0c65192e0508be4f8a78319464b8a988f9530be3d896a4241a3612a2445182e45d24a4b8328bd12e4e83485e85e5596627a6096e1610b093a5bab612eb48a315909920456a7e0ad54c89089066ac24c84c9462b4ab05e8a358428c928be2dcb90929560992e44e8b717cb293d05ea4a52cb486692d0d29f93d224264448ad54c16e408968cd2ac4e8b90a32f49762c1dc56856aa60d25c84e8f613a5b96615a16523ebb8bd25c0ea4b8f60890be275931022b24b83db1e12e1ec7528e09625a4b96ead8a384b8ba2dcb346cc3))))
(k 8 20 0x428c317e4e42ccb7091132608928a196e0b74cd5b12109f494a295d090aca5149383fa4a5742dd7d25c5ac5b9632fc24ebba8e0b7484bb46c2b68f85ba4e4ad8511b4e42ec738ab18636c28c6151b08daee12ac989097a2e88f9575844855b0ab12b2f5250e74e4b715704a8834f4a2a36494992cc09914692afa54cd689d19a5753f05747d19a4f44f4650cd242559452dc254af11a1dc46c999432a62444a93d0ee2bc4697e11a2fcae8b727c2ae3e9ce60a8204f98654d1b0992a609124aa096e6842c2a091b5dcb318d2ca51c9992725aad96915d2247593f1572a65142564ccb75f45789f0bf234574e727a60ab21862ccad))))
(br 144
(br 157
(k 1 1 0xa3)
(br 141
(br 145
(k 6 15 0x17d5f16d29217f21c22ca48ee5d87f26e3ac7383ac6517a5147396e97816d5355b4bd6f07f59c2ed430e725a5144a8b58e7524ab8adade5f82ce5e97e39d3d)
(k 8 21 0x53c2cc53cc30c315b47c0e4bf1d69281dc5d0b912c755ac292a689f0c30ba928b6ab20f65eabe13d1d44f896ab2a98624a6a9e1fc1324e42cc3d16c24a5c89e9324e4514bb8a79860ae3c84391620c3f25c16cc10951821e44883e93a18a3e0b347d5717609c8b10a2a68da0742d66087a14f1b41b4bf35a0f55b02a1d46eca18ba23e27c2f8512745352507f09956d2d1d642847c5588f93e4acb92f4b702c99912d6a56d17a16e8f830d1f5a42b49f0598eb29a2beb49435b456a7232444854d1f2ae9e8a0af29a84b8d498629a085112ad96915a6187b18229230ca687214630cbd5641dcb3099aee25a2b65dc970f62ca6090a2b4b700825c94953cb7112c880be30c53ca32dc8509a1dc29a47cc316e0ea1865b8bb2144b61456403190a5b8309765a54d5245d1650c35349c95928a5cc81139132565351d6978e7))
(k 1 1 0x123)))
(br 146
(k 8 22 0x2c21493025e5470ab97eac9391428d8eb27e2d607f0b32fc292a698651d6b027d3d2c628e5fa924d4b9ab68d8eb0851329fa8228e17a17ead9862bc5249f0c364c0fea49593262ec4f93905b899534ab02fd4d3266192b15c5ca8214746cc11663ad830ab8a117a2dd791330af30d4911b6245c9591792c24faee058d6b524bba3651c938b926e11b0f22d4aa951534ad93711b5e49ca6a4fd5f0c30b307d4d417eaf8c30afa9a56d410b330475a921365c89a9334e51b47c524524ab4bc4bc9a9b61390bf2829695717a0b38f264cbf89e9415bc765471734e4bf176ac82f85755926a5ecc497e63d5f0969452c65f9410a2ad6bf93d3b217c5da928d8af48c4fd3b)
(k 8 20 0x1861b65989f4bc9f93b14909d4e53512e8f8891760a69b69c89aa5e2245a4448e72764e52d28e564ad24e0b31566d86d95a2bc5d8bf28a9194303b9b651828a102a68f62729689c9662725c8a28be1b49d84e49d1029a89747ca19272dc07f15b4bd5923e2b2a69892d24aca18dc97d3220aca722fca11393329697d0bb6455b30213ebb8ac99216d4e4918c929a24444ad29a82dc9116216e30c5d93251448d892ea4e5490970a192e12ead8bd0ab12535584e72828d82dc39c4c9234b45d8b304f9ce5f96f29e8d896a3e504a68a315a9e8c1))))
(br 109
(br 102
(k 7 15 0xd26088d046a9a53c32cc308d13e2b5650a248847897284304791251561643c8711862145b8ad2f24084089589b2dc5481cd632665e4a48c311a2dccb166a085092f08d3045495328e8c88d92f12b2dcb91230a0a5e2768f8de29eb285989b30cb1)
(br 97
(k 8 17 0x25e2425e8a7a9a2b69a89b08d8f60539021cd2f05ea7613265a3626c2c44bd1b4dc4bc90a6a4b84b96614d1b22a425cb11362e53b4c52d11b27625e0ec41841a8632c971364d499a8225e25e59a3e05b20c097aca55caaa4250ca69252769b8ee13e08327c1dd2f083565370fe1322b4b346c4844b8b70fe2e49b13b1490914dc6c9772da2648d0b32745ca3e9186f85eabe27c8f84b8b31962d2196ad8b356447c4ba362e45645653724a91a5e2c64dd350971352cd4513503bab6196b4a5ea7a321522424c92326e25e4cc918b346416648d3909d4bc9a94316e8f8a29370ca2a4b10992e4e7)
(br 92
(k 7 19 0x589214c49fa7605348f2569784bd2d4846d166264609562624fd1f16515d24a0ee8d836ab25882652125a2665592f1590992c5252f42868d8136928830f25345d85097b50d1f13e1469f8ab4ec26c958a111f2f45592d5dc565635044ac5b8b7850aba518c14c52301464c8b29374bc48cb32f55928a8c85992d0bd89147c4e96e0b347d2f0b325a908a68b10ba16e5e85b92d464908be1b4e7)
(br 152
(k 7 17 0x8129a2d211b1cd492c44ccc1040a3e46ca90a91f41e45490e0d215aa4ab20dd0d25886eab22844b814d4cd491245bcb10fa29c4b865a82468678c12b26c438848c8d1ba39c4b8bc902a68df1e425c918e71425488f9791ba48d352449c8739b212d2aaa684681dd4d304508f22043488f88f9232dc59a8211f2464849291a9c84b54d11f2464844ec91a4a3c84ec6e94b2823c8e7246a18559231a46f847d234e4b1041962548235233649b)
(br 157
(k 7 23 0x1ba2a4a49391368f921090942242738ab1ba9f81371e4a49622f4a69391329089d13e54c559552964bc6e94125c0b14b4a294910a538ab46c3746f93324a5549791b23e6084d89c85196e4bc8d8cb504af85684c9461626085690e9b88b33c2422dc9b24a59caf94327e4ac8d84dc9b47d23)
(br 77
(k 5 14 0x1ceb59350ad48c26563060abaac89aa8a13f2642cc9596e48c65a82232bc88f94e25625c599be4949994f)
(br 172
(k 7 23 0x11915a4083e8ae8ae8fa8c94d1ba4c9350b315a28c3e91a15a2644b08c8bb24632c9291b18e28c9915a4d4508e62562a64cd1924a46d4f0a1132504919250b314e4ac99a3246cbd0ea1ce11e2ac59a324e43c93514253c919252363485049929a4e427e484e74bc9a8a12564948da8a26a4e49094724a4ac9191b21c6c8c1017d2f29a4aca09ce4d43494f2725149192523658891)
(br 67
(k 7 20 0x9685382f9022f4558971667388d152a08a08e75f4b884dd19242b28608a90479ce154bb94517a2ac46a822054d1830a32a6a094b2e64cd4f11b0bd4b48c93f2424dc99922292464548994d446c59a8e1325352308da564d563)
(br 72
(k 7 18 0x2c450453829d4d28a9793517a2364b93223e4f8a09330850e625c9f9325a446c79053a5e5494625e19ea08b117a4d48f1333044cc5993f28651c9a94f1622f49b92d256036902a092d11a4d42ccbd4642b69a8a2a825a49f97729e8f85052f18ea684652f484e712f1212dd23)
(br 42
(k 6 14 0x51c959ce53cd494d05f2d64cc6f9252ee53d2f059a66918968b2a4231c6eada6542c5451651323e84dc990b753c4b5451192d26a45b9026544a87d1522c541)
(br 62
(k 6 21 0x2a565292544919252424645445496d29e4948d9232d223465481232a08132538b313e584479ba25c558b72464646592524223535099292a28548f211a608d9)
(k 8 20 0x32c29d6312e5a45988f14348d1925a4844dd1f18e2662669789196e1324cd631955344bd8b12137c658e60bd2a42a4b112c0a711ed28394cca98a1a46bb84c856a6a4e439d2111620c469250dd0389ba548d911a9691b0dd5043749711f2849184c9411ce1491695051f0e723e59a5e51c39c95a6a2724bd2312b58c4e48dace1664ad5b196364735b44bc0a13749915216e4088d232a08469251160ee4ca6a23e2daa09352c4b28ca88b195272272bba3e166b688cac646c9297a348544a484ba324e4b2897a9a494909321324e53512f12c234750a716e2b45d92f272408d91820d21cc8d962a282429785f09637c9926a06ea3e4648d932ae89a92f236538a99161a492b0214126a08d94d28d1f17c504ab0d26e86d13926e4ad3f0e74849284189725e4cd1918233d4f))))))))))))
(br 115
(br 100
(k 4 10 0x9916929a24e4ccb30de2a4679964ec918eb)
(br 94
(k 5 18 0x11b1371234acb09512864bc618598b95044085c92254c2cd330912a48d89b1568c935)
(br 88
(k 5 13 0x1210991569593328649c8f89b0ab0ac8b74c4c328e8d9231313045c8eb)
(br 154
(k 6 18 0x9b11929ccb17e2bc910872cc5d8ab0cb0a71025589730407f32cab2a425e6591b16e2b49688da324ecc313e065a362bc4bcb315a489491865649c87911246860a3e48c908a1)
(br 160
(k 7 24 0x5b89d16a1f453953266296438811561394cc50d2729627e6694d2424c9961e415633c994ac9d8ada4626e50c9593b23e1e4bb1d6056d2f0fe6589b17629ca28ab27a54c990334cb2653326e4ec9192d2620b29087923e61848539176508b9)
(br 157
(k 1 1 0x99)
(br 145
(k 2 3 0x13756499)
(k 8 23 0x48444853c11ea6af2a185103da8651ce58a1b662ac90a924c9892d214324440a6207f49ca90cf29e224608a91868c84ca720b51764c441a8629c6f8630a930ca9a6e1222b450c9d0c129c2ac619512a45f4c69b1286152264a1aca166a2866b0a8c8938651271454d0991271bea4939485330b5119244548a49322a69389ca8648418d37060abe4c44485391e9983f93730c6fa36658eb2561430459865485491229e8c9391452961662a4b52a64848c9322da27e322ad819aad95330ac6aea5b5492424e44fd454cc0a929d8716a4cd1b0a5899a36be8a2b5a1b4b689899a50cc132c958b91d69782e52f09ba3629e57c275211be9983483908a10244855a8e50c2a53709717428a620548c34cc4d8bb4644b8c110e33c5b94b27212e989214fc13927e5488930a9993109952c25c478990da5b4c114f186544478cf16ea1a5e65832c4852f1394cc5a54b25a2849929a54498879102468eb0994ad59))))))))
(br 103
(k 8 20 0x28290a924b44184c943464c319a2bd2f12f2329981069097d0d64e4c34ec508c10a126e16425a9986524e1562988b0971bc18423c9f9452324b5332d627692899a4e0de459420ab5049926c25e5484c9332d4a182649f92e136998ad099821932c696a20d3713b16b2b24ca5a1272a44184c90211698a321522048c89746cc305aa8a49c9d9332bc09da82595370b1945504ab11b4649b16a06350caf304cb027260931146464af1329788723626d2b032996648eb)
(br 145
(br 100
(k 8 15 0x5f8bc93215127a5185c8428b62862861ac8508c90a4f45fa6e07b4e54d17251a4247c9698611916a2eca30fa4780f4c39465544ed5b1510a3594534b14e423c9c85d94b25a5b49faa60872ecb962450c9d85fa72b8823cb10af1465544f942a2812251851972909511212da142a28915c42ca5193b5353d0bb2a62045c8dd2aa1772eca58b14e49eab20a61722bc588bf4e44e9862ae34614328c85296b284dd6566c2e57709110a2bc514a127c514c3464df)
(k 8 24 0x3048d46d312722626c92113126e49519054875304468639724848ca821592dc598df1522e49682fa42a32232a293d136534a49370ab122204be9351725c438a4a4b4a09864e49093209aa6228c6196529a5a4ac817292a625ba364e49b92125605496621c5c93b4944c8c31364e51f2c413d2b24894d26e05f9b24dc3891f6445ca4a4d4969860ac8bf232264c33645794327649c0515643789b464b926a4b5512922369c825d19484588a12824ac7597a0c7264429311622ac618758ae941256264999252d650cbb89b47c6192728a5b9210408408b9a5e1e53115b13d4c4959452e4b71360af23c5ca4e0b90fa9793204b97226cb75ac10a6189b12151430d3150c30c264b949475a320bd0bd49c409910852e426d211650c355d31464588eb1414ed1b0638a2850ab215318e59d5f2bcb7055c158a12bc9ea8a2ba1f5272ad1923e2c47593b30424a4f8b70a622cad1414e4e3))
(br 88
(k 6 17 0x5f93b07526c5592f2a64b5312ca8d82aa92892aae07b495432da8f8bd15a304a69390a7861a3ea688f17e8d88da8a71837ca486f85497e2acc11462e51b5040a3534619924bcaf92d282908eb)
(br 100
(br 111
(k 5 13 0x53ccb30a29c484bb4ec274c304e986b98bf2564f48c89f)
(br 101
(k 8 19 0xe306629e5b55317c55a8e13c9996b21c22c630a11564c4488b501d4ab1c6a788d1162d44892e3791f04d4a592ea793316a1461565a90e13c4891e17904896a1cc508bb2345585d8d238c8708fa9a4cc54c90a6a4b45589153d3b0650972ac8c94e11f12222c2785f21c3788c8ab23c4b8e31ec2ac5386511908906516a4b44a8da112488b31464384ecab14e1ec974fc71828c651c62ac03f4d421c5f2969f844aee4e8939335b42acb68de1554d54d05494d1bc5dc574b54f0a787b112328538de15c26e2a45725c11252c872622a44584492e4e8e347cc3021c8925a14f4b49987b2ac59ad251c988a78559865c4b295f28e2344b45582d23e43b0a054cab0e625aa7832b0a244459124c42247b5a53b0b494f30a26eaa94b25a6189b84493a29ea9a761212249892d11e4ccc28630ea2a4ab53430c4d531464af)
(k 5 18 0x4cc0549868f81a4a317a2849f0af98613a42976186a79c63ac598ab1351864ccbf08b23c53a364b4a1899)))
(br 79
(k 6 17 0x2b5312761ba172989612822fc55a4a26243939136564a285ca360dd2e5211862b250c17a214c30578c34dd454942bd3107709d2142baab972284468bd46c28c28661a6a8f85585185b95e9887b11e2652f464e3)
(br 97
(br 113
(k 7 21 0x14105b4af52ca88992664645e9964e42244ca4215246492a3e0fe9381522749911f1f45ea328d81dd1b2d45f8a08ab85f51f1f43f84d135274275490792f51b27a32c275211ec3ac6593928e50c8d8988f24fca793b13147c3782749ea321dc378bb15e4182d85c8fe1b49724e236274a6a42428368e213f0992cc46c2363e94b47c971762d457caf043a3e2649f9361271e48f9452420fa4293111f2624084b91f0d25c8af2751929a5b8ad)
(br 140
(k 8 19 0xa58b71ec2185114e28c2b2409371121cc6694f05b84195e3d840853a6e2dc5192e28ae246c08d46c970d22d23d8b4a6607b52c4b9454fc04a9687309a4090e14b51423e468971cca199509211a4e80fe2b47319a0e6418a592e288a593718d710ad46cb30ad073092274b31125e8b0853d2f4b4b295326a5149b91f09d017c732dc9b8810831fc5aa7e16a4485a8771ec274a709f8775ac24e9689d1449750c2cc3353f11206e4fc4fc7716a29d6b4cc17a3183983726a514a796612f0dd6912e8d93211a2743346312e15a2dc248cd2a61bc4fc5794f4b43353714411ac98b705125a3180c90e16e4b88b2053108126e0974dc991561325a89793719a31896aa60599224c57129e2a616a1fc992b41a44d0ba18c4e84c99aa18448578f60f64b4ab09906919a55966156595311372a62ac6f16a998968988fe37c5386692e62d1b091097154bd2a414427428a4e97d1fc4c44685128ea79561bcd9)
(k 8 21 0x970ab4bc24e4dd4b286514d494f1372763da7e0a21b83b8c60c62969f8be27e9985593326e5993213f0fe09e489452d4378830e6204558d20b98d25343e96a06324e4fd4b14b4cca193215c0a2558e605313634aaaa485584896a09d1569785a8be2bd4b2242f60d441a6e58c4e84081bc974dc0922256929a2cc4b956a589b8979565a8a083fa5a4dd270b5057b5e63c9794f12d4fcab4cc4dc15c274812fa53c9750ca914d1330512de4e96a023534534a712e9b85a8fa0d2b69b2025c8d1362f45687b0c69b8b2224c48810a694b25c10228c972a69d87b06f18ca90a91a49c84b84b9532824eca5a7e18c1b932044a9620c26d37524378650af1244b88108709fade4954b0a5a7e4b8438fe14521c9399913b25d3726429e2246903091246c378a225c40aaa29a46c268991be0d24c422c811fca92d51f)))
(br 94
(k 8 23 0x12238c23e1ec718ab1164fc999962eca11374d44cd2d17e374959364bc8c852c14b4652523e0734fca12dc2869681f5434949b92e1421531ec47c871494dc732669d8ab32c9582ac8f90e097464b71ba4951b0a110e15b5cc598a2a864cc558bb49412259a364e49ea5e0cb156504a125e4652104952f136659392562fc5d9520b31565451912f4845681663ca3218455871119284b723e2fc9c9c69384945b86f464af1253642324bc8d8978a796e6392515e7192d16616e2325188f2365587912e5c8eb)
(br 91
(br 113
(k 7 19 0x4840614c5411325084189710a06a5089fa7a15713a57ca395511a9984bc4195e08a12e2e972aea622664f4aea8a10a2b257c9795e928994644940d28c92124a205312d42ac8f91b0fa4949f9332562d54f08d84394213f2654315317297860a4a25612c2acaf9824bcaf46446c505432724949a94d47d271512861422047b14d52cb59ba0fa5f8eb)
(br 149
(k 3 5 0x26c5193130541)
(br 117
(k 1 0 0x0)
(br 141
(k 7 22 0x2a69394f2928c9472664884b4a78ab4c44b89928e508a299a4eca69211b2304928b90494b304ca4a28c5c93326cad982104329392422620d25a9392424b4928c147c5f93d14529254d1950446420ca992d16a938ab1ba26224e8c9471325093d29a3346c8c11724849daca2aa514509330874b55905a996584334509472a6364998994645f93d059a6292a6a0464b6a624899626466939242304518d91724f52f)
(k 8 17 0xa4896a4a08d19a50d25264a982651f08349cb50694c45593912f02758d24429d5308f2d455a4e1665bccd15e049cb323ea2896893b624784c4b316a11a3293a48a868c85141345153f4641cc98a5a0a2478989272d4911569984646684da4a9f8939430972d425e9884fc832c693a321272f25051914f4bd5312723e2745a9312a69d92208f27e8c8cd1564e5332042d26692715e6245044ec995249c8e213b15e24e47c9c93a13ab6a8218d47c55a620a789b494692b24e46d09f9311a4b504d892a4ea595a2662b293a5a2a611e27257a664fc8f89f8a5aa693849ca99224cd430a5a7e4d85791f18d19284234558990fa262234b5364cb)))))
(k 7 22 0x65a5e12f52c5a8bf4949f84ecc79965fc9f95f024a448da2a450850a42039184a091a6595710a578a09254bd370c105b52124a9b88f2964ccaf21c9e92b17249c08f08d304870fa5952702b2b59370de92a8a32c5752f0c11214bd272bc1024b8a10da12e5189290a5ca323ac46c046a928d9331d6608892b22e471a4a6e84944d5411764f4a292738c9c8b925a4840874bd271568c88c98e10e6589119a37c99))))))))))))))
(br 112
(br 104
(k 3 5 0x2ac518ad3352d)
(br 102
(br 109
(k 6 15 0x9d9474e4a089d1194cc9b82489694d26e274aaa724652f11949454c9287714210a978f24b8282a683c8590591391e53b4b40f255a325b838a4a16e1b4ad2946e8b499e0f24e4959250b246487)
(br 74
(k 8 17 0x9d042a3e8d8ab092a8e2f8d94d44ca320792dd2b0da09d24a46cb71411410854bd6552424416a2dc591464ba720892dc9fa322646ca4214714a4fc5787110a558558b706728c24cc1484484485191cc23e9a82951f46406196e1cd6b485413062b697827e50a3247ca4a8e8d80e630d4116f1025955316f4bd2117751c8ea4a2322364485194a2a6998409822824bd254acbf0b984ba32264464a511953c1228c8a712614452a3e3653503ba722646ca42658518a49392dc8c8a98224b795b2dd491655e48c92b494609d604d9562fc1568d8a2a4a29499286a084c8429414954912548461d6916925eba890a3209b1694ac370de20c525250895d44d51916923a4647917523616950479264b712b09312f4ac92af2164348a0ad228244857885484b9861a923884951d0a74bc2dd4113a2325284189b23257982678e3)
(br 64
(br 101
(k 5 10 0x294a68b3a92364594a29254fca386e96e12e1dc5b93216e9a869)
(br 142
(k 6 18 0x5144191b27250c9b92f2dcaf89c85d97756c9b85ba5ea9849a760bf3042c9561825245b8978ad16ead84b8bb4e4af04bd69554a498638d2105a49927253c71a429a925)
(k 8 23 0x214c48390b69825a46530a31ab285fa8a1c6ab8914bc8f927256a495d1ba554a682ac611373052d06925e928d18710c12aea482656504eaca5dd3b15a3125f5332b65a52d1691694b5350a4a6625eb295b28e8d8ad97f5e45a52b149312928e35849c85585f89dab620c54cc32dc5694323649416e16a929322153513b05aa4a525655e426a5a95511a9c89d8bf03ad3b08a20c6196e55d535bc2944c8ab17e1d62722364b90a26444873106b2854c26485595570c30852fd3b055a922244189b1869682fc850fc1365f8ab13f30c4d0c29792249294904e96e2b4c308356ca183997e57a5e16e2361454d4b730c46cc495e5247585dc56925664b485dc714ecad8a6a922761cc452fc46a3e13625e448ad12d26460c9794312f5e53b12630ccf1b238d21)))
(br 54
(k 7 24 0x4bc0972945a5af16a23450a5e5744bd190e355ccc8915248f92724a2364645b95314255c4bc52a9225e12660a7e14946d371194ec8f92708515a28452a4a28d411411c630e495490a14bc348790855a493833d474648fa6a0b715725e50c8d9061c68cafe1dc1e56d17926a5853713b574929494ac5242caa495b4bc2dd5d2d20ea1b3225452865b4a49195045052526a9085b9ba5346c939)
(k 8 21 0x4bc718bf0a532c5b826c558558b11e4b484b49b12e2ac9f828e3c8a520c9f85393a14a508c483994351c28eb2a662ca4b9565cd2f12d1354bc1e56f2865882d8299561cc4ba362fc9904854146c46d1d24c21425c4749315ea189b04914a4184991225e9b8498185412652509924a2251b2b42640851e40de999324d86622426c4282653b1fc57906156298318d61367583382183c89e4e9250ad1fc449265b892821a660f207e5b83c89d51c4bc4e94a4182dc8328e46c5b09b32e1e51d09b13a136528890832dc6309714c214464a513a1a43f83393213213c2146720c0cc418534ccab09b3ac18c2ac53112358a085f0fe0d29d8bb8662827588e9362caa9926608e31dccf)))))
(br 117
(br 103
(k 6 12 0x2462924b4ac88d8bf5049d896906a3810a4a8bf067305472424dd250a4a4646c969570b72362fc9090a24a5d57115e1ec7502bc9bace51c5c8a717e2c4c108b18224ac19211355648513d2752b)
(br 140
(k 7 20 0x4ecab27a17e9a92908d97e618934fc4b92303b8a12ec5553f13d2449c94d25a2b427242895056a4a2ec9c8b88bb2fe4e4a4902254b703d90a1f83d8871341162ed2d4d415a2dc37ab62542b4652de714495652bd2112525295a5e29c13b25e9284d0be2e44a9492aa4b4b70ad30c2de9c9292cc9f89c89092227e56856a5e4b49497e20c242568c12525392b49c2b49d891a7225c4b52f14e3551f)
(k 8 23 0x2cd25059953142294d515a1d4488a325c718939861663f8bb0619aa49424a6aa6a539392422425f92315e12729e90897a9224e9a96e4b41fc4b49289751c1929496325a1dc4b8ad1064e4ab26e04b956a3a3e1662f458d1f2ae57ca793f26e2b49c95e48c7184398626a3742bd2d4bc0dd2143da3e90851cb349c292598af86715e9a89a9221d42449a97a2b40594bcbb82caba2c43f93726a16261a8e58c9ca5a1354dce29b735266cc694f25e908a795f324b70b723e0a11492dd2512b4b428d350ad47d470b71ec17aa3aa61474b4b18ad2724f49292104896e5998617a4d4648ad242030d4916ea393d31a584bd4b52f2fd1b)))
(br 108
(k 8 18 0x8c8a88234aaa5e0f69e89ea324f837a4606b2524f8a130c719aa09930c13cbb484242568851464bc4852313f30c6d8cb29c4845685684c8e3186908534a70c92b4db06193e4ba3e252519432362728c8cb4d429e4e44e4a6abe5dc535531869094727a1721724993f0529729c8a38e630d1901f83d8fea98a30de2e41725198691830c4fc7b0e29181fd4f15b0ae09530d8f2ee9f89eade5185f47b1462949f02782d92213a5c8710da4fa8e8d84646f06f24c50c4896d119534a39272c24f89ca7e13e9b8a788cabe51ca696d26e95853a7a13d13d4dc8c8b913a9f89b8de91826d3f09e93704f4e5472a25dc9093e2ed1b30404f27d1b15f48c3d9966b8e7)
(br 96
(br 144
(br 141
(br 115
(k 7 16 0x1570d713c3187717648c5746b9451743e92d097a924ac968c9a865a44ac4f93305c93ea1aa28e84e84884293e24c810ee4b4918da23a5744e9c608e8b26348116252cbb9532d29e829291ace52c9581d89359425a4f5672fcbf8a9a7e256ac84752b10635cbf85f13ebb8bb9235bc5945652b1c64cc96a5e2ba38c9f92d0ab90627c9fa668c9161392ad1f)
(br 107
(k 6 12 0x16e2ee54c9f2460812a21cc5d8519832a650d6f0b722c7712f5955712d246678a18832b22725b83ca462ec5295e26e374cb)
(k 8 22 0xe620c772ac4b95e9781993e12315e06b4b43e85d20c057916c68d61dd3304ca5a1e4c2a3a28c6ea5e10a4f93d24a0fcb71262d609309f25d2954caf9a732e25220cb72ae28a28a5ba5e13e12627a2e96e2b22dd5750415313e20c4087725caf25e0cc1f9668f856d2f0214ab15e2723da5e24c770a294125e1532d64ac49ace5052d1dc92a3e13e27227c51a5e13924c92a7e4749704aa564942c694a7a0ee8e96e27a254bf93911d16f156ab88e92e2aea2a5e10a5ba465f85786e8ee6582242ee194b715e4f88e9562cc2bd2f08ea5e919769b80796151d16355cb70f62fc9293f16d47c919c605ad7728a53d6525a295412ae10a14355d4f13316553d6f0855dc1652ae5b9161e82ca6e8e809350497a569b93e13748c498e614a4742945793e1cc45afe29e03d53c6315725e63c7926e1264744753727c97177157475631932a202d225692b4cf)))
(br 140
(k 8 22 0x2ac2b4538a996e1571572acaf1572dc2dd6f09b29d2d4bc49d3d13313d23e4bc50d2d5bccc812d594b495b07317699a5e24aab943564bb94f27aa997e2a62ae9694f27a27a93a7611627c2c60e6a5a761562b633a9c92b4ecae93d49c1b4b72fc176a6aa617ea7a8a2762562ec58caaaa696856a822ae54d4524e5342c65fcbba8a55cb5a3e4f53f02544e440ab65f89e94e28a5b89e9562e52714d55c99815e5fa7a5353f48c29c48c56d3f5fc41897a6655c9599e2ca2ca1534cd2f286ae899a7633a8f897a5a7385b85dd8d4bc0932353f24e5f893a7a15520d1f05c88325eae9ce718a793b24e33c55d25097b1e2dcac8cf2e4d7)
(br 143
(k 5 16 0x9e8ad07b13d27c8d0a209f235912d215609e4faaa1914f4a71ba08925456a4a6592d1ce2dc718bf)
(br 147
(k 6 17 0x48cb913729a56456aca2962ca379372745745695929aa89ae15e538499650ee39c4f9762aca292927a2cc718bf)
(br 103
(k 8 25 0x177045a5629c851631cc59cad05fc54c530931ccb3a762c49f0c650c9792325c534d708513b08b02148b13658c9e93753cbd9772a663c791371dc2a29193b2921ba3a19c568d727e4bc971a54ad571571ae169246ab9291695340ce2048b4bc1dd3f14e4dc8509f27e26e5692f0948ee8e85f8ce35c73044a3a09353c79091a9eb192914f4fc494bf03c96e978948bf0ba294ad1ae4ba662b64f4a48568e660c23a12b215331ae3c94914365c94aba2ba50d8713758c25cae84b53758ca49291630ce54d4f1834bdb70ad17f0936dc9792325c999431ae9f825cc788632c2dc50c9727e4dc929260ac1e44bd2b15a9184085b91627c4683c8521bc19c5384213e5284d20c2b424a4086f20c4989483ca5e918d71234fc4f03cac611256897a3a35c735bcaf)
(k 8 22 0x2d299873a7e2664f89514614b2aa112568dd0ad4752f14553c20cab0ad94b4bc94a7648cb18529294cc52c2cc9715627c339374fc28a25e928a52469b8a71165d93927a5799638c5b8bf0aca9e27454c9d8a9a7229a9f89cade4952b0e730612e9d9772a69b81bc9913e17254c811462dd2f0449432740bb48d43276a98204791123745692d4dc27492916a8826e28c1ed4315a5dc5f92eab8b72be54c4e4ab8dd4fc4fc51a5e52c24c5c85ba6e5d840856a6e54d2356cd7))))))
(br 103
(k 7 14 0xc193d052ada12d27cae96218327d3d51c3c8a092a0cf93ea092304b93e5fafe08b1cc4cc2fa8e55c9b8b724638d2f0b593e29414aa08ad4f44a87909f2fc91ac61835045795325a55c594a795751c97a562c252427c55ad22d25f89781ead23c897949254a889785ba66c093712f137524b11372ae4bca38a48630f2264971231415a4605492a227a7a8e81dc730c648c2252d0732e42e51907332cd7)
(br 101
(k 4 8 0x2bcb30bb93723a4b49f4bc6b8e7)
(br 149
(k 8 22 0x4bd1d041a3a1e45196e15109796e16649828c9f28612a498b751cbe8b55251d0be96969452565097a92ae8791c45b4d511d11d5243892f2daa0851d1d0ee2dd290a992a23aa38ab25e4f416e8ea925b5452fc49d3908ea9223a52cac93d2ec8fa5a23a2dc1dc059a8ea4a3a9397e9284bd6528e2ca2b2a39ad1772bc9793e25e4084bc7b0c61fd5701aca32bc9535c016a5a534b128a2929e93e11f22cbb15e4e420d2f0af25e4cc1ac9f474e714d14a2cc52d3f08e9261e4589ce57c12c24aa6892a4e2948e95e2d6a79470932fc52ce72dc8f82bd1d1ce9781fc4b29e1cc9f8c628a4bc8f8e71ece3)
(k 8 23 0x25e578b723a2a651c9789c85149ea922a61d95d1474fc56a520ee15e51d4907697849851cb1a7a5151f2542929ea460b712f0fe5bc5bd392825944d0694a41dd6b09f24e25c1469787f2dc4bd234b42acb5a8e25e5da9216c2dc9493927a5949992d2ae24eb3893aba176918a4a8e26c9307707b49c4b95e8e82b6544a3a4ea48af23e54d252ccbf057824e27e5694551c5784b49451c59a3a5f92618c2fd1f2be05645f57c474474592bd3731a12c15e0728ea6eb1842a8e28aa795717e0f22be5148313a0f68e85792516a55c3689d1aa1e8214af13a25a4e14652cbb0830835344ea3e5b89382ed6d11d1061954928e5044e5292dc3195723247d2f38c0e6b79ae12611d2fcaf2b22141acb714a2744b88314b2ec4f852d1d1323c8b10bf23a97851c4f9594e49796723e45824c4e89f5249c8ad12f53519119296274978ad5141ed3d25a54ce7)))))
(br 144
(br 115
(k 6 18 0x2ee4591f2be4dc892dc22c9e94326e9187704b96e57c9b93f23a4f850cacace4fcab96b2be54c50cb6a6a26a4fd191294ac57d1d14348c9b90a24652847c579121f4489192f45a4cb)
(br 107
(k 4 8 0x13923222448c4dcb295e5b89914612e658c3)
(br 143
(br 91
(k 8 22 0x71132b689f0418a4a5e17c21c4095e2d426cad0fe0be20cab01d9164983c8c930c2d46493ea68da066c8b5dd4125e5ac56cbd10208b20c7188a08b24c318e31041023184086359ca098628a18c9f25c0cd8631264b8ad1363685793a4084e8ee1e410e2743b04e1263b8559192b64bc632f4494418cb29256c8b11924a4f8494792b62044fb6e14927acd98525e2b258d772b627ab48ba2b6648418a0b2233aad87119625aa48e88a08ad6652508708b1e4916344f4a4a5644827a2d2b695b196495532729a845a5211603c91641aa65cc4cc0cd5318d410cb0368b25dc8317a5cd2f13e528dd)
(k 8 23 0x9127c9f8c306127e0b50fe11a0b49727c30c4759c3c87e65c21c9304493e18c9a8c30f20318c94fc718558c31225788d136368930af4b42f90e1410412ee4faa626a13ebb94130c21c1862093326a18c9f4bc9708709325cbf13528210e38c9717e9282fc870c32824bc3192ecb8dd21404397aa085791a18c6185f2142ac77071b363752f0af0ee22c598fe08521cbf55c2d44d47188d1346484685289a494bf09f12c31897156102ab8930970bd24c3182645f83192eb69191695242ee4ba4a4f8dd2146715704997e16a214504931c56d12f1068c93d0a09264b81b471112558a08ab49431821c8930cad14109ea6a4f92f4dc4dccb))
(br 95
(k 7 17 0x2bc122579194bca489f13227e1564689b13217c1334bc8723a1dc4685713f55c811121024d49f21461421c9a89b5b4ab9190672324fa5a0b293d54cafaae48c9304284295e10e294bf8a31572ad2d4bc9e85985723a56ca293f48c49a9e12d12f1c415aa9ab64392324a15b48c5b491926abb2e2a65ac015c9324a5982b886a9a7e32e9190e15321d6712f27c97)
(br 91
(k 8 19 0xbb96b5a424c4f336156958590c60c315b5049f1691561e4595412b2bb8bb95918c2bccda6a4b8b189a92e0caa095f256368418ee15e5285789289eab6524892f45dc5e85eade18ca7a4612b22ca495b1490fe4093704087f48c3688915628c528419163b85248b02f1364083e26e2ac4f08e83b8894b48108ea5ac79730895dc545370771c652d5704b90a55d6517c28c1864ba5a1942154927c06622d230a509714a24481027052916358528ce1dc6d20c26ce308309e1dcc305f12e4f95e2460caa48224a589b5252d11d4dc9a841949464959452f411641996978dd)
(k 7 20 0x15625c21c8b26e1372acbd0164652444e89704e9024a44d48920c5e4919394dc4295a0232cb92e1d8531224284290613a2f4959492242f98608c876489230f219c398e315615a9b85f15c1dc56c4126e4f8dd04b8da2444e822d4f26a4fc1ac4395f26a1fd6732e2da105572145b52b0ad4dc2ce439375246e8e257826e438dd2bccb4bc51899))))))
(br 94
(k 8 22 0x252494af5145189f0870e24942e87715e19c56a3e28a4dc2452f25249c6e8a304ba5e32419225c918252de9793a1465152747426a4e8c91ba504948da28a9282751f24a13c4f8a3464b708f922174388958a293a28d1d1e40c32bc43a5e4649293708e9192522744652f2bc51a4e0e24f832ca28a2844a5e504af07e27d1d0af464b701121d883465451ba4951f21410a4d4ac94127a4a48ca5e4949b82ac8504a4852bcac93d09190a8c81293aa2a4e28c4f84dc50850a5e1612bc978f28e95926a4649e80f22ac9b89704f1c6a4a5e49c25caf13e8e8c912f5045252927a25e8c93a10a4dd25064a5e4dc6e93d252495512dd5d054cb713e1ac47d4727a32d1926e04b82a906439274641334658d24629a37491b365ba5e145534428f226615e252524970a293303b244b722459a5e296a383c8b749c0d65b93e8e825d1d232519254b42b4e7)
(br 89
(k 7 18 0x15e4fa5e48ccb15a49c4984dcaf0511964dc949191260cb2bd1f24a49ca389904b81f32c9387327c9121c2e87914611d2442653f23e0fc4d455c9395a24a8e91f24c1dc5a9194bc3082446927c4b4939231234946d092a5a3c848c931742b43c8ce12713225c4fa3a4fc8f8931c446425a979275241dcb528cbf)
(br 79
(k 8 21 0x518e709796a3684bcb54742f93d11d1ce4e92d1252444bd530578e72744885f90a44842ab61224b4a512e1190854bc5289792e5f89d0cb13c62c8e94612b2da2442158734e54c949250e251d1f1964387195e08f99697aee09115e28430d2d10a16a25ca31850891f417d2d2568e84899629a38c9586314a244a98c371c2847723e9796e15f0ad8762649692512e518732fcbb8122449465ba4e15125ac7844abe67c578a524a49c8fa6e00daadab2644b6a9a2244b90a0ca4889d09e1ac9e8cb39d3507387124a439270d64bc5184394d1ce5749294b25e28c8509112e24a252ae96d29a428428e2232214a32fc16a438659ce4e88c8cb2bd3f)
(k 8 24 0x5683c8214af21ce709c9ce4945a94747c5244393210a978a309d14507225eb68a3a524648f84bd5715b2744bd4506d4e44bc4e51f5b53512f4756703fa5e2796e0792645683591a5f82da978a4a9e29e9396e4dc1e49e88947c1321c4928ad1065b959053c97a9a369164384583584689121c3c8da10a2455927a1442b44592d2249b95e08b10e738994fc2dcd70969ce1e44b4b708f96ea28d713a5289794604991643857085112558a52fc6ea5612d22c22c5785782d54d1164a54908556c5b44595b08648c9c85f4748c89125a9794f0565392a224492a6a51496a3e4f4b708b2fc2b4d726e17e9f89715f17e10e4f45ba3e738ee15a30c4584585f1351492565b4b2a5e4653905a9392568e9195749282943c9192b6116a68974e51f26e3749e96e15e6b8368af24430c9585a88b057a3a4e96e4fc6b8971ba4f49289154446492a8a4b410e1264285f12e459232fc81))))))))))
(br 117
(br 110
(br 149
(k 7 24 0xb50a72a411f4bcbf0af02528f97e25c9b88726a979232f4598fa24c1f4b113d2462c45352923224ca711b5045a9461192cc1524188146c3a86714e9282fc4b0af2364a89496660817e5e85312929c4f52d0d6519431024645992530c47c9694d23229a12f19a61a522044c48d0bd4f45252d16a46492a36564a08c12144b4949be15e37cd5)
(br 163
(k 7 20 0xa52544a51b4d442a3e4fc9284b4b111a534928710b2204a98931564fc60817e1dca512a519310d2204499225980b3494831be5284b0b22c4a90949666189a9aa12d0b10bda5e50ca285d276c493504929c42a3e5196129a13547d291294dc988d52f42acc7)
(br 99
(k 1 1 0xd5)
(br 170
(k 7 15 0x4c40951c4ab162122c48c147ca6a6a4fc2c425a4a51b1828f8969294f4989660b91330bf30c2e4a72153126a4a428c7112d50c55c4d44a55d1f428ca72668f85396e5e8039a925f863244518870911e42e8488e22dca5156928d5)
(k 8 25 0x27a5954d15b1869493b2cc2b6598a716e4a4a51352c415d244a984fd1923e9a8ab2b2504244b111f4b4b30489662c830c6f8b1244978ab20c9184652529a47c589410af4d4409521829489f9aab88670ea0a505a8d34bc6fa32b88d5262234499291292dc5592a1865e820c5189109111b20c2452d2c42c55311b504b3054cbf4942a246d254d446448a9a4dca089e8b09065885d06f94a348588df1264088d93512c2c9521190771a4830f650497820cb32c42ca520914d41acb10df1ec3184b0b24a41dc4648720c4992a08d906304a98592cc294912341194d51b04786d0ee4393f16a2752510a0872a4a314e55846415e47866a7e5384992e0bf495332cc2cd3730c2322526193728611a2529a8a54944a4ad94f126ab93b2ccb702bc5592a4a4518b71829a92519c2c49482dccc92a644bc9712d2524a89592528c94129a4f42553f24a3a8d513d053d3516b14e50d5d47c919464dc6a8b72f563)))))
(br 106
(br 148
(br 107
(k 4 6 0xada424ac9293f055a9e4b495)
(br 100
(k 4 10 0x126578d31762ac9788f1ce1665b8d1)
(br 93
(k 8 17 0x9e93f04f55d29e3e89ea7e4b49992a23e4f53504bd3f2a4a3851d372e625d2b16e14724d351669285749f8fa5d4a084394e5e8618a717a37cae92b5642ba1661dd5925e9689da7e6885e98e0a51c459861861ac617a2b6aa9912bc9f8b31240e8c709b364548249a217a12a579370da1dc4b86194e364254910ab3444d82e96327e548ea096564039564bd1a22a44a8ea28a9a8bc84ab0aa38a50b996925e5794326e19ca793f29a24b7e0a72f4266489a20e22c8c71b21e46f8c30710932546c8910ee5e4638bf9a23e8998af0f230c11c932c6548be0af2543b821ca72f4618c72dd21)
(br 149
(k 7 17 0x1bc1642cc9e8b10974bdbd1743d84b98605d2cc8f1ce1666f89e88b069a5e928c7aa637c9d8e72bc4bc9298e29c152738c324a4bc47cd31be25e638e611e47c4d8e71be4bc574d318e448cd86985b4d308b66ca1a8e4385446f2be31c6f87360c0de9294d27a3187b11f13d4953b029d5926e295212625b48d92f24a2369e8aca6a618bc8df39d7b)
(br 72
(k 8 24 0x950af4846889788f15b2ae494126a9a362429791f2bc588459362389a9ce24a30c4d92e1a2538344a71cc29c13a2f42c95d22c274950142b646c22d592669088e494b71a61862546885897a0de17317c8f8458930d69b96d2bc4789b24a2544708516226c970a51cc1cc6894e15e30cdf17934c30c54c22c4993311c1dcc3484538908e6494b75c426a6182f95e29c4a8d166c2540e239c9ba422546f82bd2126a2545896e4592514e13d2bc61836a4254812e1869b95e5cd2123e39c24cb71be5e8399a6a384a92d0fa37c618d122412d1bd25a9080a574b6890a9a1169e857a3e0a518602a364946faca34d6300d626d632e247c9b9474849f8de0f23d811c531330bd116298f612122c3b8c60bd1164fc9aa664d9252dc2dc2994e16e4b4998a739c39c731be34c0bd56caaa4228e9793f02f4af1169093f0af23d3714e2426892530d4f0499914bcc28b124a5b4c7)
(k 8 20 0x2622e8908e20e62f85e8d356c5393724a25e34c950bd2d6654bc92f0af2cc9f85289eb2a5e521031142538b5a3e27e92b221332a62c4ab25e30c54c4584598615659845a5e15e3da4216673a9e09312a438e71be30c8904bd5310e46c46cb127a23629d7b31e142b891f2f454c5b8ab24a34c368a92549684f48f97a2dc60889152ae8c18a795624c2a4a70a739c17a458459622843c83585e92e3796e23eae8ae93d504534142ac97a99853c97a8a4dc209860de22c4b84b92630c1e8d91f52112f0bd484ac9a2022d3d2a53f2ba53446cac93d0c35eca792f0d313d5751f2f421453c618498a907b284852bc25cb70852ac14d2a48529c24c53c30c49a8a25cc090a14e4687d1b21be5097a25417407b53cae9412bc6f8a607153cbd94e10e6184a8ab1e4398d90bd0ab0f654942bb853cab14e8f8558739160f629caf08b2dcb14844f52551c75))))))
(br 115
(k 7 20 0x13709ba8e2ec998f21be22c999520b353c45b220bb2f627458a8e21c4894e90895a5a1a415a2a4bb099952538d10a914e19c569668f84acc885f2864cca893129a5493b2821e40a751d21276bf8a0a5e4b4adaf21664484d4485530e658c4b9791364ec8b1ae2dc2ad331be0a91cca71a28d8c9)
(br 151
(br 107
(k 2 3 0x31cbc92b)
(br 99
(k 6 14 0x409592fe142448a90b72d22b4ac8579524888c87a081464ad9590d224c4b15915624c590498ad29e1ccc1933156b884d24a338558e20fa156298d12a250cbb13b26e4952b)
(br 105
(k 3 5 0x51c0a963caf4ac514bd)
(br 91
(k 7 22 0x28ab2860c4ea420e235e9289113cd91510ad4853f2824f409baf23c89b9255c4a29a9156534a0a4296892a4e13a3486cad22544493126a1412664dcb78968488ea53455ab632ab28d94849e93156435e4585db062424aa320a0a422f299850d7926ea79531e49a93d0d226e6c9692625e8c9)
(k 8 23 0x458e224a2254108b2b44a90e152c18c911f11e4c421c58d371924e84e9261fc5284395205f2f45048f2acbb028654c4aab2558d11e49e92b26a4c4929690bd2a46c92e024d21204559762a4458279a28c85ec6c86c88e0eeb2a421ac478b2a825342a53527a4c4a882f4c8a424d4a093d0794b4d18e22629386c96915a142548548bb25c5593549412e12e548ab27e9292d5fc4dd1904dcbd2d2282548d9484bf93111e2b236444a5a4645f12d05e4913064ac790a12f425ca392b1bc284478bd6a4b4a422a42a51956cc30970a917a5585326c12520430cbd2869094b14553cbe8485a5504a894d1a24f41864dc5594b12654d252822f49a892a3e2d2604a681222b581352619430ad24d4714717a2b4ad9b91748fa4254892812abda56b487917a47c6905345955556c4a97f0c329e5749aaa629ab1a424f559058c176618ab12665ca3af2186c1a423c83c9a250c8fa5a3246c84d537464af)))))
(br 160
(k 6 11 0x9ea36a3a6a08f4d457a5624a8f84b40b24dcb2aaa9aab2908a998e0870bd24c3986197624a5588fa569a84d495947186b9855a3e2b4892a49d8c9)
(br 91
(k 6 22 0x2541c4794855b2ca4f55912d46c5653124a51c63a6a48851c95135484598bd5a4bc8d92321254d4af94f2760610a6b582eab257ca3892a7653c9508129c618bd18e5d8ac8ea116568c9)
(br 154
(k 8 17 0x5a45e94f2624b49091f04bb1234c8912d18626c588bd0870c32bc6924a0872bc4b8bd13629ca795212117aaa8951363c8890bd34c24cc7244186af84c4a9a362e6534b8a4a5793b0929864791f4ac494ab2322420fa498af08d4b444829d2d15e24c2555b1934dc1fd834641265ac999562b2bb8a927a2f51f13f23e10e54a4a4ac5a447c4f4af27e25c5cc5992b21d2512b1e410e9292b31e4484cd3f23e07ea784a9a28c852c2cd33465594ec18e2a4ab57c09fa4a439212a4484d10d14b41e42497a4acc305393327e2f4b496523e665212562ce234cc92127a9292d51cbb)
(k 8 25 0x5ac5691911aac8bd2da5749b81ae8d9271b2324aea4246461aa62aaa585fd5914a4648d96d2f25941e53753408b5345ea424dc93a860559a25e53f51c4fca58324d12ac2ed191655546188ca6e0a152c176689565dc1769f8ab1b25555f13f1732ed1f18646c34455a4e2e29bab204853f344599632961a28d89fa6eac88c94a3246ca9a53c34434464c485732da4fcc18d3186bf89091a53d591126245e8d951d2d16519211e8c8a992d232ac82f5212321bd6b12d30c37ca78472ca30c5652d53437c539372daa3a665442a6438c315e2a624e4385492d2329f94f0568962ac15a39ab224ca3965484a705489137c55853d1f2ec2aabea324a82ec9522452d370ab5b46b8c94c447c56498a3204aa3e2cd315549395105c5592ce37c449a252cae89fa4e31c5e8d94b458a765149e9250579264ed2b)))))))
(br 115
(k 8 25 0x5aa9a4cca996b2c24a425212926e2e4b14ac5fa3251c54cbd14a6f823224c52a564ccc72721be948b90df54c30d3f12b12b31ca9292978b584b54d51c2c4529be29297863afa2a637d2927e11937d1f2ca9385b8df15d4bd4113308ca5647cdf2864e45ba42047c8b4acb1242919350b735c35c08958c419532566b86ba7e234589160d74845593518629c771524645ea360b19410a5484439064f4df11e1be9c92726a4ec6b92b33c46c5b8ad3344d49488f88f2ac27a9c94711a29453ab22c62f4bf1391350a524e5f91f2ac49820ca529c0bf58c8310e52c9c95e23e4d4b316328e564a0a626085e8458b513a214bf2b20ea498a519aaa8479226884593912954c5691f266026cad14f4bc8b2bc99a562a62a64d87d2665e85a952344c9)
(br 103
(br 107
(k 8 20 0x29a2d44595b24e2b24b4b594f26a1c43d93111e51c9f8458b749c5a8772425253913f29e51cb18b2a464dc9692b15e54c23c7b12b29e134458af28d250a984d82716122c4493f24d2715e1532d649b0625ab996304e5250daab8aeae62c22e4ab8a0af249454c6d14151d2d4ac55c53d5328e4fc77053853a5abc8692ba5a49283b9722d5233042e45881ed2d0a508911a2948b0ba51844aae3483488925423c9687e2041ec25cab1dc27a518609254b41a4b548c2d4a48b61460f63b83d89294696834b26146c184d4b514a304ab8b113628c046458d20690ee9699d31e26a505571845a4a492d4942056558c5949b92d48c524182a0a5a2d8c607708b18c7b16e1169b853cc7a6e5184fc8b1364acab8952c64dd730a716a91826c4b92318c812bc31e5dd730a354c16e2ac8b09529c92a5a08f1dd830b516c28c26c771254b5231cd1b)
(br 145
(br 149
(k 6 12 0x8d14a24a28e494a526e55c4b424c9da4a9a94612528c9093d5342a48106694d08728c9b93d504ab89e8891724682caa66088c84185795729c4a8aba6a1069b9822e4ac84ec5398221447959172a696228a5a4bd)
(k 8 28 0x2e44a82dc21454c0b11722dc8b29a3c96724a2998f2921dc52a9e16216e46c6f925215970ca29e4fc6fa7a539730588a30428f28d8bd07755c6f92514a538896347551c2049b0a309b1d4b18528c14942f4df0ee8f814ea38df0c63a87712c2dc0ea37c928be8f89b0564a08268ba8f2518429490794f4ab8772dc65c710b74fd470a329eb19251be3a93529c5911e16723c0b0a8214a1e5ad50d472d60a52256311e344a305e94638835a4954728d4d13d19a1571e4a69470b211658ca68d22ae51c891413348c9620a31a4bc8951621624491923415c8c94d0af2c45c85c91a50d3501e45311e5388714614f2c4a18a310e5cc3ba8e2e6669191725298226e28c5045e8518a51a46188951c4a93d37c83))
(br 156
(k 8 23 0x494b393155cb993f15e1be5e92116229a9988d2322fa9685194a0ea9b824cd0b3a63c4692d1620d15cc22cbd2a64b55946c17e8d93351c0a327eb6a8e1dcb398f11b0832d4689471beac88d14a8f88d8b724a51c9b93325a484588cd2cea08a09772b660ca98bd24a9584fd250939020d2a3a3624ab888d927564be871a9a23623cb10af0ba28c47d67162534be9822b29588d0972f4528b74ec23c254438cd2b6bb83448f49c49ca329e256ab9492ce236a382548d92b28253d5919a514b690a17e2d64a84aace08549c8c91f514468a519a6085294e2e4067254b1ada21d251272dd35)
(br 154
(k 7 22 0x146958a3a3617e2045a9471462ac5889314e084c112c5b88d12b11b51c4ad4305f96a28aa39822e449c5f96e276478a711f28e5ccc89272c46708da5650c9294716e2c892828d472924b48f982418a517a28e2d2928b71d423e6093f29a1d49691b24a236a393711eb1971)
(br 82
(k 1 0 0x0)
(br 94
(k 5 12 0x116a385485fa56256428a3afe256b18591464ed1b1272dc418df)
(k 8 25 0x604c795f0b2a689307a286ac8a6ac62dcb5849d2b54c49499a8e59412749452492a364cca2a8e2b649814434b5ab581a5ad266b18a6a56093a8e5ace316229c5b96335aa98958c7a8e28e8f92d6845359511f29ac485196b27e4ccbb88f12b30463cb712b46c1491a54724abf9630792325245ca9a0a31827189596229d53057a4a2dca9b1abe8958a28a392b1269387714e47c28d2525a6088f1be2dcb5ae257c16e938c117e1468f85b8a228a588a711eb2853ca19512622c44ad4d1476344ad7f2c68d8b71beac810aa38b7182494e30be25635895899a8eb185883f8b746c4297e162478a72e2408ce14711f2562e453937564234712a68d971092a565182154712b28d4314d23c6f8b71d447c2ce57a5628e3a8cd2422c541085092a8e2569f96b2925945893d09349ca193326e4c48c92d16347cc12b237c8305251b51c1dc9f8f60ea9294110623c9583b893a8e2329597d12b126a09822dd3b)))))))
(br 100
(k 8 24 0x4687d11616e92a8a4f4b385b8534bf15311655a4a29e9e85babe9385345e9462ecaf86351c25e2fd252424e4364ad0bf25e9ea7e28a0de2d4b74dc24a979450a64982825ba7a16e9289321c4f44989790a47822d471394bd1f1251b24f44991f25c484d104952f26e534bf4a44a4af1a628615aab89325e53cb389392f2ae5f89729a4948d88f1a621c5ba5a05e96ea28d10d14b4a692748c12d28d270d10d14e45d8504bd4ad232ce25615e68a7e24e4e5490939a221ca6a7a24e48c9b8872a430e47caf153204bb8bb494544b70458ac96e16c5948530604bb0e9e8b72bc5956f176345231232f429e2f49b843a7a5345da465c499a8224ead881484df09d25e50c9c96d12f4f43692d0fa46c569790931254bc255234ac24c6c92d15eb585796a37cd7)
(br 107
(br 91
(k 8 21 0x1430de1362de3daee49c909470908908c61cc5c87b09d5ad3f08149ca78938630ee22d3b28eb28a3a820af51c51c810392e51b11a0774d466d2711a3064993f25416549d214bc1ec4a83d8a72ee0ae4d89511a9f92f28e9184e424c4a96b4fc254610de53d2305712a4e52512509548d2925a4bc29d1b12311b4d54902b9b24f4579490f64b49384694346c9791650429c22c695390571722b4a7a4a24c6faca4a414346c5751c4ed4114149c16c508932523d88d96227237d5f08b1269789c92f48d214dc25291829ab294e172928df4844848b11a5053101c45688d19b2752308d2e525242504e3)
(br 85
(k 7 25 0x48c29e939234847191b01c438c3c92a59c3b96113615d2548123cc692d149544bc96528e919270478ee2bc5fa3608f46c8b1422b425a25a372a4a8e2869d8b68a3172b2a36254172b2a4e23c23c5687b2924b457a5e90a4a047a4a2741a51b1c64e49515a9e8c7)
(k 8 22 0x272478e31391412b4a69291c6408c714630446c4392f2524e4a093f08f13b14f2a2585231362fc9513751c4394125e92824e9b8df24c5888128624a8d81be494a349c177494938b151c6f9291ed3b0952369785392929e91a4209748ca088b26e24a569c631ca516118e2b471a7a1290b54bc9392a0a14bd1b29a04795e3e8a748424c5395a1a6638a30bf12f53c0ca4bd5d22c08b4bd3b06353c9191e16f27e07192e478f62fd3b09c926a982bc479262b822c9327e4852f0e31b22445f8de0f24380faa394691830830a46093254a30a61bc908811c52514904bc9322ca32a651c9384853b25a51c978814954114e123116a3838c932469295b18e56851c4b48b1ed1b08725e2b64591b246116116948b951c252579026094a95931)))
(br 91
(k 6 24 0x6c94d0ea50445a7a5641dca31629b94329e9184649e94529a4a4939632aa2b4e34bc5f8a492a2cc0ab30692814cad49c8c9b22443a8a51624eca095f29e4fc94a4251c49cc71be46c5e8cd)
(br 88
(k 5 19 0x15e4189e89188b20c554b52668f861a565151911f25ca393915a49ce314e2f4638df)
(br 111
(k 6 19 0xaa8ea122a485389ca9a28e5f54928298897a4614e4848f92353c24698ad223ea19a22ccbd14a4f49b92b24a4642a529)
(br 99
(k 4 10 0x8b48c25e48d5107d2bc21c8b294a69c6568d3)
(br 83
(k 7 22 0x27e2f42625e88d8c128615a90a7a1492b46085ea724a448a5a28651a3e5342362f460a6217a59a4e0f6272608ad4640ad47c349564645191a056a7a8f88da9a2f42ad352322bc9309ca629b89a89f8af11e4e5310a317a5f98611f2ac2b460a5a5349b8c3294d11b234c95925)
(k 8 24 0x26a2629e9192560fa056824656a92bb963262968194ad12d5553915f46c1463c8914f4bd344a292547c0a54b5391262b44f52f2324ac4388d26a494d31b2578232978bb8948a52ae5051b1353045d89d1394b447c4b423d191dc41846c7726c23c870bb50c7193112d61d2f177071a32ab860a3e9f85193151cd111f08fa8e5197a578ad0fe25c9295615693826a08f26e6889b9394b5192ce1714dca3ab626e4c54f1b257a5e2cc9392b24a38cc3097927494a289b80914bc4e9a28c91e51c23d2724a26a5352b0e226e2847b029519244a39462b4c323e07b18228c3056746458c518439828f8459c61466189aa3655c46c3453949c3054715a494ab1351354ecb595328e4bca68c333424e59cab8c32ac9a88515a6c8529a60a181747d14a9c8ce1471f434a6a03ea72338770a51041e49ca6a4894613528c850ea2ce4dca394d25a0f62c651a361469ca6238c5692b2f4bf))))))))))))
(br 115
(br 100
(k 1 0 0x0)
(br 111
(br 109
(k 5 20 0xa18a129e595292e62652125657454d552b652c4ad372a230ea6848a824eca2931)
(br 101
(k 7 16 0xa91621652521d4449662a4204b124cb1a4e18c61890a66a585292119a21c6389d25295827e2c49c9192cc9114b2e44f858a565641b53d19a047a52554449221222d4b90b117224a4227e0949029f95308b484b10754f44e8cd2a523)
(br 88
(k 7 20 0x2561294ac9d97229c5689125e17cad96649c47c968948514910be0ed1f4fc9381352b30c47816615d5b17c47897a5629cbd047d2b09da569196608f9222b610223c9f8a747c5352725a95966b882cd2b59c2b6918a289f1235c52b2b251d5d2e450c91926016e204912e4a382909a5fd2b47c5489f0be29c939362462e29d8c32825fd2118e4dd19)
(k 8 18 0x12b13b2966195324652423c26e919431294ccd513654c9d92f0b349c61a4210212b4c415d47d5925e5248130c5d92109998610e166a08bf0bd4c52311f4eca4830c94a5e958a484fd232cc9314109d2524092b49c47c959361669083091f2924acbb26459c9084c84c85f97a4ad232ce484b3048d3f264438cd24249890a761764d9228c8464b311947c11d4e4979662c28ca46035ae2599814ac16e8e93b2a24a414d33035a5a19c4ad512ec97895a320b315e2dd652524dc4791949c2ed1f48425e4844bc91897a423d8bb048d2f4652b27a599062522ec4851926c4ac2324e84092e26c1c49920c338a517627e4ac2ccb895525647c8c96148ca4859a528e9865c812928a50cbd1764fc15261a764cd1f24e27c594a0a421321722745d8bf2f49489348d1912931ca1))))
(br 102
(br 113
(k 1 0 0x0)
(br 93
(k 6 13 0x6581bcb909fa8214e534559654ac274909962568d9320504b91564c86f1ac4ac4ed23266538288ee47cc118e17219619629cb913a608a14d49f)
(br 101
(k 8 17 0x2642d53f1454e45585598205b92e1843f828a464c86d11b09394f2ad2b07f2565886f3044ac8d89f8ca27446c9194e488b094515650c8da424f84c93d2561bc1322ad3d484b90292b282d87f13a23a660faa193127c61a6a12329a3296307d49c9891b1331824e43d14d46430e2a8912726645151b2d43040f527232b483289d25e13aa4848c9f30657d4529a2e49c89e9310c34e51b0b5a6660ca39394653f02ad3346453cc126250c53d6508130c332c0a7a9a8a58b2a7e2ca9184fd1b099306919354f44f5434842d4465330ab13ebe853d7d16a9889993a48c46c1b92e13e2d4b914d1452b2a4296488a59524ccc7)
(k 8 18 0x499624c84c9195049084c8fa25e25c8f14904093213e8f95b29aa092f1521322a4b13042e4b726a16b0c14d49f25e2dca713f1314d43e83e952162152a693209929c29c9f24c23425cab2d42c4989352051b0978a49310f246cb1204a691909e84851b51c991024e49a95261854829d4126253426496a3660812e2b52b4d51913130c63a660a08a491b2c52130c46c46d2115e4d4569392a456c9f1392e460a4615b14e1a4504832dc4e4990811326082ac9918e132609394c4d1))))
(br 99
(br 104
(k 6 14 0xc4a72272a0860939204504bf01a5491525992b0ab2dc2dd3d12b60c2cc8f1374cc0515245497e8da3a0912fc4cd1d1664ac9ca522ae2cc1665b8a4926504548ab534b1)
(br 147
(k 7 18 0x2420a4947504979294cc5b8a08b7534b305748b20d1b0305412529991d2564984651b26c5348d97616a2eac285905893324ccda96028a9ea58a7a7e46c6b0a5912584a79334bc2de4e88d2522c52104f2a4cb0a4860a968d8b7266053cb71423054b1022946b141266534872b452c29aea20c2dcbb13327655d3d24231e57c53d7d2e6464a0a5e718db)
(k 8 21 0x204db1421b65885885988f46454c999b69784184742768eab65b44994f4cc5889ca9a5989994a608598ad95336cb714d2ec4e40a920cb691e97814c4dc7d21cb58b70439162e85ba9a0811f4bf0bf2d4ad01f94a17f4ec9b97b13752c9990e2965b982718978c104742b47d4bc1f4508774dcb493b38c20d31574182aeaa623a5249d8aa8a123e51c4ed394bc15538d7d2b251d291294c41ec5097e2441ab0eec894921c4bcab17e608474c124c59c979962ec4ac65a7a9984dc4dca4a6615b4cd2f15d52c4ecbf38c144cb184524a6821cc29966088114205690225e608bb0b7284ac89f1ace308e9829e817c7b18221c389311224ccbf0872a4b5097a62131564c10a92662b4cb095ab215ea6aba256b59628d86f)))
(br 90
(k 7 19 0x2562a4cb2be2fc508b913e10e35c48c49809146c8132cb7a3a2cc3e88da7a5b4ae85584dcb92c28e86d1622963e96d2ba4f5274844f8ae89c9262acb49a238cc102da5d9ae8da3e09c93147490a36504469291322a45c8b119e36d2d)
(br 150
(k 7 23 0x2945384c84c89e2524389188729ca91331e42a4771351564a48b1a731a48a424c415706b2454b10627c0b458c4993904f926528b65f42acaf1394d46a81164c9228e97e14a9e9a22eca892b0bb12b13351c979321332cc4d4a90b32aca709f1834cca78de0e24cc2cca722c2be2ac45a8e0b94cd3546c13295859a66a188e8a3a560b915e5397669c45a46909821392ecd723230c678db)
(br 96
(br 144
(k 8 21 0xa71321f48e854829c2ca578b892e4fd412be2652b12b2acb92cc256264b907612c35a4608e92b5fc599564dc4ad3324629c8b0650714ac5383aa4650c624549354cc5747d00b29bab2558a70ea474af87209d152458a71240d64e853a3a1f49904c87d4dc9e8f20a910a13e8e94e1dc3c8992e42e42e4990f25997608b4dc3f8a7a96176a386953d11651d3f04ca6e5bc9f832a9e9982745902ac25cb32745489f64c274b29452de0cab69164c8451491b44cc5308e9330fec99a91163e8275334d458a4e24e04389122d230fa29c9593a4fc4dd1d4bc13e2c5690ca2a42a4a709f02f93e22c3ead250c9e9452642f253b4a0bc94a4c82595222d5546ccb23215d23e08f8ac8925841743b1aa2fc4eaba5d98746c20d1d22c2ec9313e6b88f8ab9415fc2ecb90bb49c60d2309951c55d3727a4e49582e4418bb0b911b20c9d26e2d64ecc1a8e10695a32ce81ec20c9d4642752b29ec685ca3a5b4e3)
(k 8 21 0x579ae4649891d292958a90b107309e4389f8fe093132bc8972f61b52f0c194ebf82be4fd33564c893529227213321cc3a5658ca19232924fc49ace1724c84313314d4e4a289ca7e2653d08126a4ccb127c27c5344cc7d2c4a932c0ea29a17e5b9322f613225cc183e96ea384183ea5eaa83a84195e45aba05f9325649d2ec21c65a568c851c1f5552562ecb3a325353315a4e48e9c6162162538bf08a5acae88b1324643e8a49525589980b69e93e2446aad22668e832a2645ba9649c1e55709bb02bda3a294b485fa9a05497e1e87913a9aa921434d43c8a693226aa58d50910bf266498ab2f68e84fd1d2665353d4e4d1))
(k 7 18 0x4fc2d24fc9d26a1f44694d15a8c84c81ec4b88faba5096948411f574a8a3248890a522bcbd0ee242244cb28a0a21324e93e2425c81e8d72a44ac9a93117a5741b448826d3701dd6b0be2748b1c45c851473246539521f42a44e88d0b947499484d50484528358872645093a0834848d18d14c21cc31212f4a6a322325fcb687122c9c82f4a688d4641e44e916161274183274bfa325745ea42309395642649097e52ce3))))))))
(br 111
(br 143
(br 103
(k 6 13 0x3352312922c4d9392420c322c9093950c5149e9391aa4bcd3017b6049693654c811a628d2f24264828e5ca4630a4f49199265819296a7248cd1)
(br 106
(k 6 17 0xbf3449694723a2e4a88d92324ec9492b0b91524746c89114246468a461664d89889886ca7a918bf0a19234746ba32484c304c97e5d85e894825a9656c4885f837a965e8488f62ed2324224cd3)
(br 100
(k 7 18 0x9d11e5649292d2f40ca3d9252b24e4438a2832a9215532d3f0d25e8b14ec40825c6b8872b2549862925b8a989f945137185525532f454cc0952054a92545690a94fcc347405f8f6549712a23225c4a697a56d494bc0569529c85490254c4e4c591651425c9b88910e65a7e918be8adaa64e4d10cb14f48c3297217226e2953b2ee276a68532b620521)
(br 97
(br 142
(br 108
(k 6 9 0xf291866a322461468c8f62461028c88f2de5140f28c972a582e42e9454652b0b308b1c41c56d04ba9626c5109b09722d2519148cbf)
(br 94
(k 8 19 0x266a7a625c92e52425c58a8632c2e5392760b115d1e44e858a569893f13225607b21c0be116308ee1949592e25629632a8e9893f0650ab8ee9fa725ca4625612b24a988952725897e04b8b34a41069f8a32622f8a69455244a9322524c4a90a314b32cc88b31435256116114513b0daac29592a4b9291611e46596204b9624587b0a20791bd2b2922643288105e24660c588962aa2562cc918f226648c9792b20c911290949434fd8713369c4bd97094a5e18725d834ac2cd275c406f4ac258f24ccac94959c1231e47b1234ac25c95a86040952244ac8f245aba5ca3216d51c61c770b1172ab82c45c92e585690b952419430891294d3)
(br 89
(k 7 14 0x2a64fc96a622fcb12920a9a624089d2a40831dc1e42e8cb03cb2e9192e2e29da625c8a192b4a433419a54a522c45fa4e05ca464b88325a2fc949492dc16a9d84ba5a4ccae9234e413f2c2a1a9627e52d6b24625e3353b05ca761dc2fa4a4a5a7eb592f59c2545f96227e65850c9197251494aba0b94bc25ecb93b25c1625cb062925f8a5a4e17e5b870dc707eb38cb4ad19)
(k 8 20 0x23c8c86580f40f49714a478d3254b11191941624a9022740a20a225c20d6746403d4c5672462468c96a262a48408994b42d59f1a64a8438f20cb52c25425d6710e2dd311a651852c9692e34cb109b029445a624a9062861dc1ec4c88120d194bc5a432c3c88314a45b065c85f82965c94925e4082e428a322fc699620e63a92a2949104b8b146469a521332924e4a189fa5a48cb914951416a98aba15d1744fc8114917d4c4cc89face6049d18151450d614644fc65aa62a658813b524589852da54c92ae29f94d1715a427eb38d74c52902e483162918438949611e45196712a1365c8b109732d1908317226c6596a14a5b4a2871162194bf4aca9))))
(br 145
(br 149
(k 8 21 0x4ec438cd0b94f425cbd13217aa292d09eb0e33497a7230e5885e852caeb0e4b92f4c46c8196eb8cd17e4b86f4a40de0decb82725c5f93d25e3b9a717509562cb996b14b12a0f65e857417a378872e2a69891455954b33e4bb0e061ca592e5e97297847817a2cc9d92f25c61c7750ccd87d2e408e43ab632c25dc734e588bf4644ec2f53125a4644c88ca5e4a40e63b96225ecf8bf19adb8a781f5190d3185464bd17d2549f85e94b67c8f25e2d22525f4a892d28aa597520c9e8a28cfab64b49e8ada524c452c94ada5ccbf51c2c4a693930a25251519079262252594aaa322629c92d29a2624b56d12d1a6a289497d2da5fa961312f4b287929a2e26c91905f8b5916989532a251c9f94328a5b4b1a5212e15c22c4a8b30970508963b97232d1928e58aea0bf4652f03b8950972c420ca90a92865e8c2ac613166cb597e8c92f21c6b4ba887335570598b125e8c8950b32e4508a514b17262ca28a5364b7)
(k 8 17 0x2744e42fc914a44a4810bf1292b64c8cb2765983aa8e16e54c5f8470ee1224b94a21c0ea264d910207b048952a584594b2042e45f87515a59a528c965083166166a58951b2a6825cd92945d4aca760832a41465492265a7e0cb2a65996202457715b17655cad34c5faa64e48c88304e0dc07e69851d5b15b12f51d1911c29622d1925e296a3b0e1a6bb813d4705ca8e45b16172b588c8472ec1dd3b5740f6c795302faba1d48b17e43817ebba320f620c870832b265a7e0b33645894b04b2442ae0ee3d92908f22c22d475742453f4644e46c83da322c83d840916418b89194ec464948419724e452ca115222ccb25cbd))
(k 8 25 0x8c94b266a7852ccb5642563d8bf25a4844bad65945c4ac88cad6ad832cc1a9617aa184ba5694895825c6b99650d6b5a434c49c6ba7e3643656954c54c948d309d25234d5b2d223c408b91623689395317a1d45889925256423265a962c24ac6c8b12a62653324234d310c8a863649989d1024ac478b11722fc6994a0de4ac2b9672a625218cb52cc54c658b11721721912e54b0cb2a44c8b10b34a4b505f49730635ccb10223cac98b18358494a3216a35d3309d2fc969435341cca1931196196464bd11e2045c9331a62a459aee1594842452b1162f417a56454a9625694a32a381cc8c89d50d2f05097a244be8a927e5a4a58792562043988f13a554588b92720732f415265a522c29589f94927425cb92ce485190911292a4908772d44852f0972cc69a76106048aee4a54925ca39712ce54d45)))
(br 94
(br 101
(k 6 12 0xd31ae039a6e5091909325c698a34ec8e84ad191424384184eca325c4ed3718e29c54c4748c92243847454c910915d4971a6bba4611634cb1)
(k 8 20 0x9645829648a624e8578f65f85f89312a2b4589a611e9d84c49349c06895a25244aa6698b727629c4e8699321322a6689292865089b8a1464464d935c15a699271392fca3063926528699062e45985ad19098ad62d65f953364979432761b225e0de2dca584ed6f4bcb912f2bd192a62a696a5616ea38870b124c1945183d8a187b0f42e45889d22c1ed3b0b90a72c44ea5607b16e488650de29c4192b0a70ee08b2964ec4b25c5b97259a321224985784ecb314e2bcb10a3232958ab820c791ec5648b14f0a32dd530870f622c2cd5325c9d85196f0a6947544458b752d2b2e5310b32fc1721632dc830de25ca2a9614e25c638a3564978bf3652309184393a5f9a21232564bc5199126e2b2488952928c953276344bb0a50991220a52447b13b14b564b14bc95897a8e0f62ec5987717e1669581ec8c9221bc8f0ca2960c64ac9728e5ca4608f14425cb124c51cd134d1d))
(k 8 24 0x2bc49d2109597e52c938a7146478579025885aa7659415e98a464bc2a62fc23d392c4638589324aca89491724651d1064a41b24b49b26e23a4e92b28a4ec13d4c49b17e565531061024983da520f63445886d26e27414a6c91651824d612544b5210acaa6918b918e5b93317b03988726e0f64089b92124c4dd232d445848c8b26628c48c6f13b484a12c41125282aa466399616a284918992564a45c809baa61989d8b71eca125a528d11062fc8c8b9484549760931dc4c92b34c34cb3))))))
(br 145
(br 104
(k 7 17 0x12108f4acac93d53c928d92721212bc589270b11cc408909321f42565890e29e5b82f4af33c244244a1355310b11aa29e1aa9595e21c5a84e4bd28e55d2513e2dc17e9894308f4ac834741390ea141204b755caf94f54c4e927055cb724ea996f484538d53244c44752b34c28ccd)
(br 106
(k 8 17 0x7511d1b22c4574a992104b13e9588b2e4970af2fc5296637448852942096aea1729ea620a91472e4950b90b947435a562b2ada4223a1552449593b284791ba0a3a4256c9d9522e44fa322fc5449482a53d2841229497e13e8c8a8a3a6c9862ec25a4a8910c62563b9851260994b4588931229097b2ba54c5984a92b09929c4a4b314a256448af12b11d484b90a998748495922ab83a8459224842443aaaa2baa385c8892ed6503a95e22cac94b11215e8e8a9818caf4ac2f962126b184a9762ccbd34c52c1264085797627a4fa4234cc9)
(br 110
(k 7 20 0x5c84a53b2ba594579668c8c719e24c27ca9142157464c314a14a6c829cd92564653102449f2562dc24cc315e8ca8202a52b171152514545370ee58c939669d89daae30c2cd5d13b24d192a65884fd4109b93e9595732427cd3)
(br 100
(br 144
(br 183
(k 7 16 0x5c85c9964acadb2e2b62bcb992b196a983187b23c27c5d861a5633aa98cb55c23c6148119e24c2052b61c50c2e465c6593e1cc548cf1862564089317e4babe17a152bb93d10253c9589f0a892e25a5c8a6aae4e597028c8f17e4654b1651ac9d92b10624c65a7e18627e518b92a633c2f4cb61c8709319e11e3184b0f6204958aa9721725d8172a89764f8cb29c2ca0854ac355448e9692aa33c9e895ada4e4564b29062f6d989db0e32d37)
(k 8 18 0x59414227ea894329e5dd71065cabaa2b6977674c382daa0a9ead92754c29a504acab652ca793f554c298304f8a793f22c7330e15f22c8f14e49c54a7a464204618af8b9ab617a3586155f2feb29532aa33cc192e1854ac8c8bb29c376538a89592b6c394b2ee54d4f08502152d22c5e9465b84e55b49c72c146428a12dc25a618cb25c2e65d94e49d3d030e50c30d5b22c30c6588a27d850f2cc8a69654645eaae5c8328cb0a916e488b29022f42f4b90cb19d1650b2b3a538ceaa22ca5445f17e2ec933662be65916099276b6848a7a1965c93e14a1222859d2f43d17704991627c5d8a8af62a295aca2b2091594ca9595458d0214abaa257d656149c8a0a7a8c95516b33d37))
(br 149
(k 8 19 0x5388709ca7e56caf92f2325044317e2dc2aa2d6b297228ac298b19928a9e856d3954c3165144eb0a538da1832b63e95328222832c7d0518cb2c5854dc55c21ca28a710c5b8bf09715e2289da6ea881862194b0b63e85ca5a40828ab29831b49795f06d55c284b895716260cb90b113d1b53714b09d8ad684615970ab93b615710a14dd655bc0ae0a7162d186590a18ae225c5b869a6e52d51022d392ec5954b10a2c44b5412049f08c8449964749688c9162e64b4b4a8a09732cb90bb2044dd5354408b53d4526e4bc5fa8217e9e84648b1724dc6d16415c2748712f1464641f4cb29c4285084a272514a9a822ae272b7ab62822c9521a654cc195b14e2a229ca992f2da47421d2525a5e429ca5a7207b32c9c9571a64b95b5bca0851851a824e49795712f34d450bb2322e4b7165151504d09394dcbd)
(k 8 20 0x5ad572964bc93810a5daaea08cb0b9196146538d30a88d658c97865a6e4f9452a60a354432d53034a9a9b8514429162829d8cb2965e92610a232658b710e1a645842aca1572ee59421ccb1aca98830cb1165393e2a6a5b2e33a54c29a9b89c9192f48b29617ab2823d852aa6593b63421422c5cc2848b24c5c8d315332d51296171194a594f1454640b245b162a60b29b9964f832c9b92f2825149f2f636af216928a2d24e5512fe49c659262e469b06139594cb93713904b88528c25c932e64dd512f425c9b8b22723682c8bd173186328a2aaa12e8c85e8c61b4cb11918640ade0a9a969c94527630a659529f8194cb33c54c9c9272a257cab8b123216f2be55c939192f57156c09323212e5795925a5489b8cf2ee21ca98b132c274c32a229631252c25c431626584dd735ec284c32a25a4ac829d77171152cb8b524e06922cbda6e9c865c62c4532c29dbb126272bd8f64fa7e5053d)))
(k 7 24 0x4fc3aa4a23259865a7a20c2453113e53d2905f89128e4b97a1293655311e61941132294a18b1028427e8c93b2620752962755756cd917220452a5261c464bd19621ca398650429c619622652b2421721accf04649796651c28c2746b05c92e5997a098a4a6197e256464a714d32cd913204acbd36525294909431628e937)))))
(br 147
(k 8 20 0x162ada329595914a33ca09392424bc8e89583752b2c43742c52b2a64f93312633ccb17a35435c1ba50a42242504508bd099204264910d52a5190a1a5251c8e972286ad867a961aa958b115b1424a4458b317a4fc909532662a4588b932c2324f4d54ecc31762560554ac618815345e977065abe9f8b725e56c04dae297a921729c9791494cc9099e4f46a99225a2d49284c92b12b0870bb35c684bf4c48f2f415e9892b0a6ac228250853a5a2d4b720429a262479421122b69284acb54c5530932fcb10a70a303ca4a4997e4e85898e0c0a624ccbf15217eac839a5a6a8354a09495a42b53f32448428d2d29a4c44599e688db)
(br 149
(br 106
(k 6 17 0x30c2e4bd34c9889f0a3a422fc588d125252ca08bb0a50bd296485472a669a3a4ec9b8949423244a4a289f1362946193123a23a10a9487755c2853b36c27cdd)
(br 100
(k 8 23 0x14a53453425c3989b8a88a715cb388725a494691692a259c5324227e20429d855c42e5191375055f1864f81854dc5192e2ec1b82c44db0e539a71ec12e9b93e534619672ae2a243a762dc52461d2109d92129257d651492f2a99335345445944f945524a096f05458728aa496f20459429c5248b61cce953484514a91b2b482e49f0b92dc4398328a2de29228c689655145bc5391e0d616e4d8a72e465a7615117215c4088f25c15d5715f2dcc34fc57c0b761d21232b2813e34a6665cc196f4fd3747404fc5289727c5f8a989fa8a5f45295522c2fcbd5255117d464c0a3a4e49b98529a5049ea5e0f64bc5153f0ad59c1ed3705093621ca68a907d27c658a292f30c474bf25c16c658690cb26ca704e88f4eca08b113b11e2c51d294db010e1ad3b36c9711e29c2752f1722dd5b04b93e4dc26cb709f0b21b4ad8834644b4c30c320425cd909f32cdd)
(br 109
(k 8 22 0x1dc488a312e28455c28d6954c34a5227c4ec9789f14a3399a2524c45998614a2763c859850ad20f24285a4a11b45d4974a4a592127eb284bc3c8428428f232d29052529294a1334252baa9605b2953b242a683aa324b4698bf013b26ca51e416e3c96625cba99a1a4929310a4ac64ecb399914d14ac3a5227632c348b730c968d317e464a3a822c61a49c809d966ab93312924a26ea08c758c7733425ca10b3464428c31e409f1294cca1334638c310c0b310a3c99a16cc096d28a30c988cb19c9f8599a61bc968bf2c44c91d)
(br 94
(k 6 17 0xaf23a4b41465f93b1064b54715305bd3123d472d612cd316e204d11724a42625c8bf4645285992530c9b8cb)
(br 142
(k 5 18 0x172494c32fa18640861a761024b4a08f620c978870a92d431c8c9252dc4c89f26e34c658a5)
(k 8 23 0x51d6112e1a2262a389754c11eada4a15e3348118e4dca28b31a62e425c9d98618651c4394a28e4ec9f94f10e57c9b8d34a44c828c6c8538cd1a43a8810a08538d21ec9110227450854d470ae364524a727c6694a28e28cb1040a926185089d962b4858a522cccb09f2e44c9ba0cd04c553344225252a24e4909372c419a31cd12725949926c458534639a2518534a12ec948c31723645296e16e30c32c172618cd0b92dca29571424c551176364cd97953430c908992ceb28264c319ac1821c6189f32cb10c30b12dcb38bf19a9484f9410f225a4c92117e21c2bcb116ea382bcb114130cc087d1722824c865a6216e94865a8e21c6689f57c0a2aca2e2a89625989f8b7aeaa09470b14a42a227e352949462549694d2cd8309513e6588717634c32ccd24230d3b4640b11225045495d29a8c94915e598a093e344698948af262364c30c192914d524b9a322a4589451424f44ed411a2484b29322952f))))))
(br 151
(br 100
(k 8 20 0x17c56c6b1412325449e93615224c814fc9b84b2921ec5e8b90bd292a98534534544a3644bd1365a413ea88464a31869d84f9369f8bb949604364a49521854e4b147427c20469ae20d224c13ab8a924d8408d3136c880454b4999029c8822e2288969711841771ad7b2ce0af62427ac49520872a46b26c5ac9f0ad34d4133c2f4a989f8d913b10228a4f8a997a2a65caa22a227da115160458a3a2a4ad93d22c322534b4a3a5d80e64b94f14e968508a514d05292e968c22824b5774dc14aa0ab64fca2853852a6e12e29c53459d414dc282a2a761f80fc735bc0f64fc1b54d4b45057106d1422142d03f12e9d93a2764fc2147b13b25d1d09ba9a26c1b15704da5aa68aba765c45107326e3aad22761360ea5bc9708e2ed2d0ca1575345754c679b60af57c26ccf149272b785196e35cd1)
(k 7 28 0x6f0b31e426c504dda6e534c289bae659c518c758c0812b5292be5c4a6985137252589735d4cd25a18e8c8bf36c3749909934c5d836d1930c16626c58c25d374a42f6ada82264968a136cb386da3229ca78c317e2ecb700ee948c730e4d86693b25265cc29254dc1e4a114e50ca79b62ec6192d1a62fca51ae4845e82624893a2624187510226c6b93d16e2c4d103341e5632b24094f2624b44c9b634ccf0364c34946d8bd16a4b45d93723234d1d))
(br 142
(br 100
(br 104
(k 3 4 0x1aa1a46b949)
(br 109
(k 7 12 0xa28a9a7e2945949995314910ec2854c4ba5abb855d535a5830bb92eca826c8b12e1bc428a4b7e5dcb3a6e27e29c5d84e849a6e2ec23c872943784d88513e52407e4d94a4640242295a4b829d3f2ae1024b89d26e54a760f6162a2842a3236652855c53a8a4dc528972a54d09da7e25c438a50a502725c6ab0e53521)
(k 8 19 0x9d9331732664b4276ab98b13221c6a92d186a09022ae4ed39191614545650998b26585159115714b30cbbaa213a6b8be8912dca0a921910a65dd530c32a6c384fd552e422c4dca9a7e276276ce95314c18b30c8b02f65b8a714a139165acb393f4dc4dc9faa60a6b7b0eb28aaa66908a994916f09d26e1a84e88713e2dc25a9d9724dca306b96528a49aa632d3f032d514ecaf93764c27e48b0a0b728c12e9b85bb0e908bb3021ae2a62fc8c94f27432c4649323c28cb909d1765baa2bb8a288c88ca764dca32965ac4fccb1769997a26608733a47881484464a093b1215255f14930c6a85892154ca916912213b244aba7e15754c07c5f4b7a7614514522493196c5a7e2dec98a2840949274c3053a76b4aa2354d9)))
(k 8 22 0x17aa985897e15e4e85893214e2f49f34454cb718e4a45c8a516630c0b74fca18274d730c5e9812621224c45e8a5a6650cbf364a393b05797e274398b53445c82e65a8bf276988b92524fc619629285e97634c09113f4c4c30d72041ae619261aea389f13953c1e42454b14f30c6685e9ae9d85ca866c8bb1a604985ad3f24a61aa21841664896e204d90bf18629c1d4b313e27e2cca910225531176998991628c89692108b2822cc2a69494b2f4d31a228652c948b11722cc30c974c425c68a7614e0f25c8951a68c9aa32c30e0b3354588b725c3796f4ec4fcbf262484698588bf4a4177515192964a4a0a66262464830d34b4db03c91917e11651cd33544f8b71964cd37))
(br 109
(br 82
(k 7 18 0xa083c84d9472854f08f4ccaf94b1310a158ca49332b29b82845514625c92961116274a59334eca193f4a4274c909da6e0934ec9729a20c3b94726652d21023c54d4f09b4dc26c479372b4c90ee15c408652664a492a76968bf)
(k 8 26 0x53c28264a7e968a10a093a21cada662fc14f4b42a696a7e55c4399220c508d52b229ea08bf514a191929651c2825a5434a49c92526e0afa66282514a992e28a29e5153f04504b9363aaa6274be825d3f56c55c3ea9a12e26c39a6e9684393713713e4ba42648b325234c92a760648648b14b45b92e52c69a7609da5a6499b30e20caf8bf29650d4d27212e909471662329492530c16550cd3244286948bf2669884c410236836a8e2dca4898a6e2149b09baea4b89b99e04086f26c24cad0b125c518a9122ad9661bb4dd6701dd4f2042053720c1372c49b06f2ce2b69b966162a78408b11d48f0d2948b884dcb34a434a320ce25c2a8a132c0f294853ca3aae2629b9532e6214b10b1a6e59853d2919eb2869494cd))
(br 106
(k 6 14 0x2ec35cd113b4644cc4a4a11ba2fc98827d294649d8d930c5046899213e598141245534a42bc90a6e554a28a9a624b48c94b12a2ccd3)
(br 100
(br 104
(k 6 13 0x4e8538b74fc54c59caba5aad89f8d75bc4b42dcaf9466784fc7316919e61cbb93b2ce57cc596f2aeada422be4fd33)
(k 8 22 0x2920999512829ba923751914f16f30d3914959c1452e263c9f29e6595529226c5b95909f16e2ae4998328a524ac96f15215f32d334640a107b4cccb13652c9f1162dc32cc34f4043a668c88b2ca60c9f29656c5ba821869c8a08b79492e227413a4fa662a51910217d2748b1b2514ad9654ed3f2a60d954c0a91711143aa7a6593b0cb5941652326593e2f49db42364ada7e17aa485eb022721865496202be52b0a4dc568a12922dcbbaa65e94d1723755105e4dd2669f949504364814b422ca985ea7620427a5953f2ce2bec889fae24e44fd532b24ec9f1622a42a5414941369f8658b39415144b5b31675c49c9491029994329e54c9295b33c59445821cc316e0b4b06459654ed870dd27c0ca5c84991627a5945ca76505710b393e1ccbb941152152a988f14c554bd1021964f4cf23256d21))
(k 8 28 0x172b898627e3b94927657c5388726e0274bd0c31421744d8a74fc4ec538f613627657ca8840a523063da7e1cc9b9692dc244408a114e2dc9f49405d2dc5853929e9f9472864dc4989f13f2f4b4a322ee4dc8906f5511429b9612c653d4d016f5dd972b6116b1a7e564a7853d5350c9b84dd4f4ed2528e13f27c6196b28e4ec3289d4f4a5364364c725a4c4d71622622cc186262294968af27c58898a76658aca862765982cd1916251cad93b4a53f24a4cc548c73742329999e13e2f4588c319e699211760b11ae1ae1ae585470de15eac91e25a5ba425c4a097d13a14320c4485f855c9b14657828cbf17134c4c4d70d30af1a6a382e9aebe97a0d32f46b926478079244932fc6993a14e1425e90213a11e25a4d88113a988a709335c9f01422d5532c49b07b35c5f96e928588a991e2653d18e33cd1))))))))))
(br 109
(k 1 0 0x0)
(br 150
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 113
(br 108
(br 107
(k 7 17 0x4844ec484991a208b27c4ac9d9325aca997e9288e94217e09d8e2b084ca424f96b0bf54ca387b28c4749297609d4944c8a593529a50c274bf4845751d04dd6107d27452991494b8951142af890a8e0f62ec0fa259773162be4d9250832be5daba4ad1f13904ea6e1ed251bc24a9b84c92b4848eaf210213f5852514207612c991252865dad6344b7)
(k 8 21 0x2d44942788d27a4752f2d6294afa3e4f94527649c64825e056a5e3c89f09f13cb527a988a32d257c9b0970f61362d54304d96a5193d0ba0cb49424a4c44b25646c2629285b53108d3055526ca496a16a50a5e8e9270ab0830939368f91b2563c84b8ba14a27c5094609e28cb502647925e5693910616a4f8a34853709711f0aaa5e999364dc4d492a7e24aaf88e898a4a4dd871352624957912f5ac1bc928e60c657cb5324b71a61324c49b827c9907716a8e898a66133474aba7a286939460b50b5474a34d46982ac9932cdd09905f0b32a618c49cbd2362041342ee9f85aa56a58a5ace27a0be9fabe49c24a2d94b56c50c93a3616b1c492a3e5b88b2763ea3a11625e9299212f0a32364ac278218731dc2b8bb8ce27e3593b12525c458fa2851d2ae2369b93e23e1bcab2fc4bc4eca523e34cc7))
(br 105
(br 103
(k 5 14 0x47413916627d4f256ac843962282ab9351462564ec24d3949d1b27a11b53cc9)
(br 110
(k 7 14 0x2aa2529b9452ba0e227c184419310a927ca309f28e50c988830aa8c251c3885193e2ae98a76c1851c9bac227d3d09f14709327d3b2fd2509915320d271591aa9185841cccb264524b915313d146659425442844ca4e48d1d)
(k 8 20 0x2ba9090e46c2bcb6a521452665049490e24c2a4634b09212bc15e48caba42aeaaa26e0c2a3933125635711d453c51c7558c5742bc0942d91aa39760b991a10e24257aba4cc5daaa558c9046c3e8d52da2ad2511b4ac5d95e1622ac6a91a9389f12b049a8e9289284c84389f1469d92346c2761264ecb689193b4949f11a08d4ec6746c9c8f61250fa4e4994ac2ba9d923256609274dcbf058a4a0519668d9a311616f4ec5789d82c47721c2849f15e13b10e0dc7713e49a369b97e29649c49d59242958ab4741472bc2bd390f650c6089c95693a7a11b14a4e446c6593e1ac0af2764fb065744ed1d26659ca3052a4693a6e5649e98e04796948c7709f12355cb796728e4981e8a7a46578928994e4d7)))
(br 99
(br 103
(k 3 6 0x8313ea095e49c2bcad)
(br 145
(br 107
(k 2 3 0x29e23d2f)
(br 95
(k 6 14 0x5790e5e88f85a83b89314499242132508af0af2f49ca3a15a9282851d0874ecc111d15e3985d84ca362a25689fa722bc2ed270a147411b276aea3a1cc9c821c8fa3a3d925304a5)
(br 67
(k 8 17 0x2e45554f1062b432ca789ca665751d0b391b264a092529e9d89d89d9964e4ab82b4b72bd210659062943289b17609910a304ac93d24aaa9721165682e4831bc9c826e4689363c46c999968e85789b99623a32d4511d2da5c85c8cb564090a966589d474baa86509194bc1964f82649b2b4264bb0c120c14220d4f0c132caf1550851963054f0bb564304a12e41964589d0b91f450c3e92f27232c419820b753c58497aba2145e89f27217a224cb18459c5749db0e25c5253d2f605d2844e9711493044bccb27a4ed4b2720cb2aa5c9374cc994751f12f11b0bd4bca79762369b84bd3d47423a9789dade176a794150d27)
(k 8 18 0x47c7d11d11d18ca50468a12b24e418cad1964f8af86347432cb70a92f4af14349c1969b89397a0b52bd2f13905e95e32c32d3b0cb2765bcb904da3a9ca6e49c4104f8508cb4743e9392ae1729f8824ec23a20a4ea1826cbb4652108e8cb0cb2bc55cb74dc50d270834644ec28a3045488fa7632c972321824ec60c8b284a50a11764e44cc9f94f0cb4dd1d2321764b8568bb1392dc8326c26e5291923e18232ca117a578a1a4e9e80b79969da3e9e93913d49d75014a3185da768f8bd4f4ab92756455c27624a4c84b8a1294284bd47ca28b0a4e9ea9609b51432c578d115223a2e215aaf88fa3a509192942bc8f96e318a7826c8e8cb2bc2bd4527c510508509968e8b524a46426c8d26455d27093936294bd4bc5d))))
(br 107
(k 3 5 0x28d1f0ad2949c88f)
(br 141
(k 8 20 0x8b4bc9f1762968c8418608930bd0bd27c9c8c20da529421369284f9a20bd20c7d4ec1849b8b7286a784ec53c28cb3a769b94a4b8174a0a5e5a89d84bca914f0890faa08814ec5085327c264bb07b1825684f9265f80872965b8bd515370812521ac27253c46860c5dc9cabea28d127c56a6e508bd4bc4bd5924a2aa8c81429b82d58d4649f09f4e45ea761462b4bf2bc23e4388c94624c2829d84eca32aa20425c7b16e8c88d08b2849f0992321320874642653727d550b29784f84196e3388c8992ec184b52e40f61765f8464991424388316a9d85d97a31a2d421d372dc2e52f1269382845e94b0f660cb589794a0b7284b5863c528438c22e442942304a78cb4bc9909f4cc3e8508b711653c5f94b25c2fc9796a9b805f8aa554ae95f5e4b58979022145a9320c0942204991842654f0a78bf264c14dc99817ebc94f4dc7d4ed1d)
(k 8 21 0x47450c388cb024a2a95a28c2b4c12942d2494495412953914f534294af2fd3b04944c93e9d9531265a85a96e10e0cb2849f23a5ca3e16a0831969d80aa2b51d5b4ab8d083e8714ec21c8b5745794103ea964184ec5694a9297e0cb4ec9b02dcaf26c484992d421ca58bb16a23427650906474b947d2f017e5da82534a584c94215a2be21d41146474b70bf24d1f49c10e52852c09916a2e98952c4385ac21c8b16a50a86978459460b7285334744bcbf47c25e1325ba3a27cb92ee1822d415a4c8af0609428e88d060aba0a127d410f630852a4a1363045c8412d51f0a11432fcaba4e9d94529e9b8474474bf2d609b89313a5c832d374749913615a2849c85f939304504cb06095a10e5da4a52a7617623a133475532d627d372b2176a796e8f89096a4b827c0932649ba5e9d851a4e8f8c128a49519)))))
(br 156
(k 6 19 0x48c95810e2f436a3e20c47d4d28a474bb0bb2841765044c87d14a47c9896e9793712f13720c9a92b24a16c5b850a3e1e4af07b2fc29e5145f942678514cf0b72ecb546c16a3254127a474678a08cf57c5592326e938d7)
(br 147
(k 8 23 0x2360af959494b72a64ec6785f85f8b22bc1b413c1f5410b7495450bf264459064848f8a6a7a33d4702bd1b5745593d1d499a3224a17e959372a25749082d2be95d46c5094d26a33c83156b185f96319cb888da3a2b405b9866492924a2a248ca492925d1b0ee4ec558a095e2368f89a9422fc6e91d0990b72ba10e30450459c9905793a618478c3594b751421c32491a8a5f84287b11e3244c9528d91f08d93a3245592311a2f451460a824bc999aa37415e5ca7a475192ec10e24c0cc256929353048e8bf1925b8cf46c12520c4952b23a8c8ad2bc2a25b90a17e3044987d0bf18224c3eaba33ca9266344a30a2828a34a3225c28a8c90a1865092926a5d93b0bb47d1b17209587546d192c647c9493515a5791d1ba33cb5)
(br 96
(k 8 20 0x5d89ea4208c9062b51b4dc05c9068d8bb2dd2f0575192664f49296e8f85b89b91f16a4bd1b53c478468754ec4643442365541bcbb2568cab22b5350a6a3607512e2c4a691916a8d93f2662b495a769288ca7a1252966a82ecd526e2b458850a8e4ec355232561aa8d89316e908b553c25e12118d233543393709d9292ce14f504aba425b4d5050571485472662947516224641828eaf94d25e5551b0ce5b814d694b79812966e43396e1d4b893b1564cd374ad452bc48c28a4384dc5749f93b20c3a8bb514a523e4bd1b2fc15e5699e13b33c9792b23e4cd1d)
(k 7 19 0x2348712e1215149f2620952d4ae92128e3551f46412513b4846112522c9f12e1725a9453242044e8c90975443288c8f213e549870972842a483121514a58b530c0ae93a484c346414d30c5352510e8f98317a64844a8a5b85e8aaa9e1211323c8acaa2a285049d4ec4853148c8e86485b8b502944ea625ba3211657a6a1232dd1d4bc4944d4515251166489915e474bf)))))))
(k 1 0 0x0))))))))))))⟩

theorem closed95 : ClosedState 96 238 (Nat.shiftLeft 1 95, Nat.shiftLeft 1 142) := closedAll.1
theorem closed96 : ClosedState 97 238 (Nat.shiftLeft 1 96, Nat.shiftLeft 1 141) := closedAll.2.1
theorem closed97 : ClosedState 98 238 (Nat.shiftLeft 1 97, Nat.shiftLeft 1 140) := closedAll.2.2.1
theorem closed98 : ClosedState 99 238 (Nat.shiftLeft 1 98, Nat.shiftLeft 1 139) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1.H3 := by
  intro c p hlo hhi hr hb hs h3 h16
  have h1 : 96 ≤ p := hlo
  have h2 : p ≤ 99 := hhi
  have hc : p = 95 + 1 ∨ p = 96 + 1 ∨ p = 97 + 1 ∨ p = 98 + 1 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact one_case (by decide) closed95 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed96 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed97 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed98 (redAt hr) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1_H3.result
