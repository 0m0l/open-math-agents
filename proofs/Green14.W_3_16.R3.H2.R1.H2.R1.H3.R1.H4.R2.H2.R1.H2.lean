import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H2`: the innermost unequal reflection pair
is p in [72, 95]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1_H2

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
    ClosedState 72 238 (Nat.shiftLeft 1 71, Nat.shiftLeft 1 166) ∧
    ClosedState 73 238 (Nat.shiftLeft 1 72, Nat.shiftLeft 1 165) ∧
    ClosedState 74 238 (Nat.shiftLeft 1 73, Nat.shiftLeft 1 164) ∧
    ClosedState 75 238 (Nat.shiftLeft 1 74, Nat.shiftLeft 1 163) ∧
    ClosedState 76 238 (Nat.shiftLeft 1 75, Nat.shiftLeft 1 162) ∧
    ClosedState 77 238 (Nat.shiftLeft 1 76, Nat.shiftLeft 1 161) ∧
    ClosedState 78 238 (Nat.shiftLeft 1 77, Nat.shiftLeft 1 160) ∧
    ClosedState 79 238 (Nat.shiftLeft 1 78, Nat.shiftLeft 1 159) ∧
    ClosedState 80 238 (Nat.shiftLeft 1 79, Nat.shiftLeft 1 158) ∧
    ClosedState 81 238 (Nat.shiftLeft 1 80, Nat.shiftLeft 1 157) ∧
    ClosedState 82 238 (Nat.shiftLeft 1 81, Nat.shiftLeft 1 156) ∧
    ClosedState 83 238 (Nat.shiftLeft 1 82, Nat.shiftLeft 1 155) ∧
    ClosedState 84 238 (Nat.shiftLeft 1 83, Nat.shiftLeft 1 154) ∧
    ClosedState 85 238 (Nat.shiftLeft 1 84, Nat.shiftLeft 1 153) ∧
    ClosedState 86 238 (Nat.shiftLeft 1 85, Nat.shiftLeft 1 152) ∧
    ClosedState 87 238 (Nat.shiftLeft 1 86, Nat.shiftLeft 1 151) ∧
    ClosedState 88 238 (Nat.shiftLeft 1 87, Nat.shiftLeft 1 150) ∧
    ClosedState 89 238 (Nat.shiftLeft 1 88, Nat.shiftLeft 1 149) ∧
    ClosedState 90 238 (Nat.shiftLeft 1 89, Nat.shiftLeft 1 148) ∧
    ClosedState 91 238 (Nat.shiftLeft 1 90, Nat.shiftLeft 1 147) ∧
    ClosedState 92 238 (Nat.shiftLeft 1 91, Nat.shiftLeft 1 146) ∧
    ClosedState 93 238 (Nat.shiftLeft 1 92, Nat.shiftLeft 1 145) ∧
    ClosedState 94 238 (Nat.shiftLeft 1 93, Nat.shiftLeft 1 144) ∧
    ClosedState 95 238 (Nat.shiftLeft 1 94, Nat.shiftLeft 1 143) :=
  ⟨(br 109
(br 117
(k 7 17 0x688588c133c3e8a70b12fc17e6f8b914e2bc618b32943646096e1be638638d1192738578578c9214498e714226cd70c11666e8344a50c739c5d8b113e2ac6e8bf16e568ed0a115e3245c8a70a115e2fc649ae16e6c86f9a22ec2dcad1ba34c7693a16e2e4508ad0fa30c6e85b92e3b4cd)
(br 115
(k 6 16 0x2dc26cd50b928cb586aac617a4c8970d52446485c95224cd30cb09b3245198e1462dc598932b220c628cb13e728698a328430c528bf15228c638892a6394df)
(br 111
(k 7 17 0x5998a32c528a111a384698d129e15225c4099214a6386483c99a19232c9b0fa2444c8ab1c2344b10539925a455976161136648b1196384768d11d23644a95e1da132598d5192192578bb30c354748d91a23142bc5293a18a274be9661923646595222ca886a94f2ecbf)
(k 8 30 0x709962b45b89514a54c438709423546b8b918a2ecaa8548810f21b4448972b612e518b91aa7683b46727c6e8e33344c8cf1161c633c6689917a3146b8a51722245589f0a5156224a98831462e46689f2da1522945192e156ac9da19e488dd3045387186589715e35c649d23344d8c31c26383a4a514238c708cf17e6c8668579da15e5e8a518a1da374bb04299a2f4d517e33c3345e96e29cb305791a0af5b432c9b16e314cd0991826e8628cd15a2c4538b71bc294a78cd20c20c26c791ae5c85c8d91ae2cce10c115e36429ccb13e2442a49b1aa5582bcbb18a364334cb25ce507099e17a304ed0e92fc4b86794e374384c71aa394d3))))
(br 117
(br 115
(k 7 17 0xa715a2e4528a10d61d42b424cd719a1666498a08b3045a8c91663546693e2645f85c8bf18a6785f85294653c6a8609326882347516a37c6598e16615227c4399618a5784b1ae1ae334a70cd30c20ca115a19237c658b31526385a8b315231c9319e2e4b10c71262ccb7)
(br 103
(k 7 18 0x85050962384538aa8e95946b86b9b2a78658fa24c2345c84f98237c2e4d155c172ab8e91621d22c4cb0b7364364930c317e2dca10872ae688618d72ec55ce10c1172538d32747686387495216224cac97235c768c11c25285f88b1611626585f94217e2c45088e106538ed0a338c2fc9f0c134427cdf18e1ae558b92d428c28458aae594294930ee35cc5)
(br 104
(k 6 11 0x6085f9be17e748c51c62bc2bc6e8ad30c638348af156176618b518e1223a4a71512ccd51da18231c5d8df1da1da5786197e2e499)
(br 99
(k 7 20 0x658e91421d22c4538ae8da498529861f44f8528d516627c618629d232c5b8991c638464aea1425f8648e32b41866a8e12ca2dc3d8e314e32c8b0a11ae3a4648a71c618a2c4648b71724985c8509622dc648e322c70870996a88ed0a115a126648b91963b4628e31c25786a8c91ae3b4d3)
(br 89
(k 6 13 0x5f8cd19238c2acd51da294334334d51be2945f8ed30c2c46a8ed19262830c9f081334518a517e6e86a8b513a1aa528b119225c5f9d217e17e5287498a3b46a8628618bf274538d50e9294768c112625ccd0ed324b7)
(k 8 24 0x19a37c6a816e568e1192304abab63346e8b514a408850cd1423b86a93a29c4386a8569861aa7486d2de564538b119a1022dc6a9ae1d230cdf0c316e3a4224519ae3348b03b9d2204354d70c32dc1dcaa9ba1ae2045299ab28234af2de24cc93143a44b8d50a5374274b515a0a531429c509ae1766a89b13216a6596e1622dc508ad2fc29c4c8e12acd90bf1ae17e648cb18216e5a85a98625c538659be15a1ae2b43b96e629c634c768658658d715a3545a9b237c5d8d30d938c38cc907497e29c1d46b8e92dc2dc5f9961965d8d327435c709821963545686a9be3a4b10d714232c5d9723b49f05696e564528b9156244748991be2ec718c11921d2658d709714e35cc50cb19235c6e97e18a35c6a8bb3643a4659623b4a9))))))
(br 115
(br 105
(k 8 26 0x3241d226c5c8d513222c64aba32c6b8fe29e0fe2e46497a3583c84f19a31cb28991aa32c308871ae53c2446b54c0912b44697a2e4b285094f14a22cb28d513632c6baa64485b85e98e2e4648d50c24a86393e2a435c528d50f626c559261122e45e8952cc2942d4cb16622c2949b0d72ac304a112a7681b4519822dc4695d15e2cc5589f38c2f42f4b91aa38c28cc91662d45585e93e67824c4f98215a648658c91aa548254c138c618cf01e9822ac648ad3b4244b30b32e45794e0da2ac3e8b50b72346384a8c12f45c8b315e688e5)
(br 107
(k 4 13 0xb64f8e1186608971262bc518ed19e38c56495)
(br 111
(k 6 19 0x244259660ec3587b152564418ab0c517233c548529ca1ca2c45caa616253866aa2658538cd196458930cb26c508598cf1967085f8b30b32e4991d2095172588ab14633c748628b92843a4c715e24cc3)
(br 114
(k 6 11 0x29c599a218e6485f8d13841666893633c2d4498a70972dc548be84bb1e33cb30a7136439961163445c89b1c2304a308312628c548b31623846795618217e518609562cc4d8b713233c9f)
(br 99
(k 8 19 0x13e2cc2b4b119a26c2a4ed17e3845e82a4e917e2945b85495a16e57c5996216266838cc930c2c4ed0cb16628c488b734414cbd1c2ba85b8b319226c7184d9a228c2c4ad0a329438cbd0e9284708668bd1d2618648cb2fc8b0569c615a74852996284708598671c232cb11da3443a45b8c517e2f4568b510c19e324569d214a688e11c628c7687197a19232cbf0b519e599161d2324c30e90a12b4768bd1a23845519aa885e8718439daaa8c314a2c4648bf13e344708438b532c2c4288c3192499821223444d84d99230c30cb11521627487491a1863447b166384af)
(k 7 16 0x951863144f8a31da29c718628a90ce38ccb06587b2ac648e30bd3a43b47193619638c6192e3c8b70c91da38caf3344585e8539922544f8b70bd30c24cab05e94e5882b45589f28ced0a32a227c5489512625c27c4a8a5152539963845f8589552a225c538a30a9162658ed17a30c57caf15a71832ccd1c66284f8a512a2645e8be9960e63a83a88b09f29c55ace1322f491344c1))))))
(br 113
(br 99
(k 6 14 0x4c97e16a3a45f95e1d2344910b51224d85a92e12633c538af284264488c11a2618768e534c2f4618c51a234c9f0df1d26b84f8b70b51cc568d30bd26c26c931ae2ae174c317e648e1)
(br 97
(k 5 15 0x33c768d51ba0952bcb50ce1fc284564244951765e85a96225c6e8e937c4f8c51920e916a6f97e22437cd7)
(br 112
(k 5 11 0x1a65b85b98233c6b86993a27c2b45a97e2f434cbb05a9aa35cd9)
(br 107
(k 4 12 0xd31b22c45f89d1ca3a46a8cf0bb314568c9)
(br 87
(k 6 20 0x15b354688b50ae2c4658d91ca1a2318ed254354930ed2243446a9421aa6e8688d92b42ece90e51a6374608d92dc37c2ecd317e3a4354e517a364ab)
(br 105
(k 5 10 0x1b2324304ed1ba1826786e8d92cc374bf1ca2ae2ac6e8559b22844989b2d42dcd1)
(k 8 23 0xdf1aa3646585d86c9ca37c658cf1464d85d8314b72d47687d13e2f85a8e519ea786f8bb1b24685d8d519e32c830b116a344970cb1a233c6a8c51a43646f8ed19e39854cd919e3a4bf0d117a3546789b11a43855827c2d4b71966c8e92fc3a4df57c27c488df0df2ac26cd917e5085b86c8c519e5f8ed1421b219e5a8ed1761366f8e55b41d23149b17c2546a8c516e2142f8d2122544458b513a16e608ed1522ec354df1ca3986c8c519e3546f8e55642fc508df1523948d051942438628cf1aa17e6c8a91be3954f06797e4bad217e33c2fcd9122214ab85595228c15a5f97617a2fcdf1caaa8a705e9463446786c9963145a89713a2a42d4df16617e7285496e6e82c4548ab14e72815232ca790e72aae1ca4b89d0e52ec394912be19e24c5b8bd1223945f88b3042f4b50548cf1ba6587713a2b45a8bd1f42dc558a926cc9)))))))
(br 111
(br 103
(k 6 17 0x6e8e114a34c2cc708cb0ee34c448558a73441ba2e48312a1725a8d35c5591361a61d4a30d13940bd196ac97212c2c8751b228cc30c99523745c8d31c26486c8c91c24f832cb91362ac618dd1c25d8e9)
(br 116
(k 1 0 0x0)
(br 97
(k 7 18 0x2f46489f18e1ae374d91da2d25f84c89119a5984c95634c3744c9762be32c628b32c4264588594b117e354ac8832e21066297a3b42fc9505718a2549d09d2cc32c9f0bd31c2c4bb2e42746a86f2be32c6689113e2ac324ad8bb17a5c86292e3062ecd70c931ca1)
(br 85
(k 7 18 0x951da1da5c8930b929c458a91ca1725f8990bf17a3344f9c22ec698334b914e14e3845c92a15e2c4e50e52a42849f17716a598ed0bf26cd50ed1966c85e85f85e9762445392a055544309aa2ee448488ea2a65a89b09914e5885393e3641224a8b50fab39a21762d45085a996334d70d11722cc4a8e514635cdd)
(k 8 23 0x324658d31b21662f4e10c92ec14e698cb1b2196385530b131c870cb0768cb54c7092657c588b31bc3641b22f4599263855316225c7b0d90768d71c22cc6c926a98b1584458668a52aa35c334b11a636434c6c8bb3b46a8498b11462bc4a8d9384a10639962941fcd315229c598571322c45d8638bf21c668e50831766a8728589aa378588cd1ca3243d8b33b42fc658a316629c32cbb0a7354e12e42e42a4a31b226c6b8d51761722cc5d9da17a2845789717e14a25c329961524d82ec8914a49992628438d50891aa5a8589721592e4990af1725e828cb917e1fc4495b17632ce10991426b8509a61aa2ec4c9221623145f89313235c5a936688698a91b221c468d11721ca649ba13a354728d31761666e8599c21525a8d10c51aa1526e8e114e35c638b53242a4598b517676868853992176708b31da5882c4cb1da1ba508e52e49f)))))
(br 107
(k 7 20 0xcb0c155ccf1222c4518af16a24c5389513e34c688608b514632c5d8a1364e118e156344568a305189d2e4344bb15e2d4e10d51c248826cbb264384c10e112628ca888b1326c855996728588e51c2314568bb07098e6185d9a234c6487284995a21c991423345b9da1a63445445a8af9da162498c90a130c53c498cb29c34c9f31c2c4538b513a2dcd90d12ace9)
(br 105
(k 8 23 0x16a31c2b4cf0ad2fc2eccd049b1e09514e57af6126678538c612a3b8892a622c6c85698e6a8639961b21066889309f2d433cd517e2a4658cd294e91322cc648dd03748919aa982787327c3086b2ba18225c598dd2ec3747f09f0dd2ec930a112e2f4950b514e6c85686597a2fcd105097e27c3c8bb1925444599e70831c28c7496a44832c5689b2d4d90b5254224bd09718619e6c8cb1563745e8952842b4b30a13340a727c870bd28c358b3976334c10ad0c11364b8652ca2d45387712a6486385099e30458cbd14a182668af0cf3245d857966254a90c717627c608dd0bb24c558af0bb13e65932768e5)
(br 103
(k 7 20 0x2b2638b10cb364364a118a16e2ecb489d1262d45c8873245f8769860a7976274648a507327c588ad3045088314e21c32c608d511a14e5694f09d284d93841b2768c128c6885a9ba0d92d4598a51920ca658658b694a5f82fcc11623449b0cb0a53245d89f1b226c58956728554a917657c508a51922e4618a712e15a32429c8d0fa25c2b4c331ce9)
(br 101
(k 8 21 0x549530e53345e96e3144c8c114a2e4508b1186374498d105e93a344578c1166364e10d927c19a0f2598892dc508910a13742dc4d8c51ba4f8688b72fc24c3348d0fa374b50951262ec5a97217e2e46c96217e1d4971c212e394bd0a90dd19a6c8bf169394334488a127ca50af0309ca364cd17e3445c8dd17a2c44f87298a5586e8b517e2f4c33a421c4b8254d92d43485a8e614a3e95f1422e4304e10d112a2845c8c51d218e364b7136578608709b24f8c33b418a1d24b86912a15255893394314bb0ab3045f8c313627c708dd16e2c4c9)
(br 99
(k 6 16 0x3545c8608bf1da354e50b71aa6c87298a30c53c2dc16e3b55b334af1160cd24cb90cd2d4618588c32844b8ba9b211a3946a8cd16a2b4112458b12bc4b85b93a649d21da688e1)
(br 118
(k 7 22 0x7499a3046c8ab1ca344628dd0cd0711565e82e4cd24c708648e13946a84b8cd13e2acd92cc1b2688d51823844e8dd0bb12e648951ca1d238426cc10972ec364b316313a4999a5b8324c11122e44a8c5146192728729aa3a42ec284b08ad9362ece91663145c87492628c528a99551822dc51887384cd1b2176364384e5344af0b70508af3342bd692a21e44489b3545595b0fe28c588e11023a46e8d11721dcc3)
(br 116
(k 8 19 0x6a95e18a156549ba0bd6244d99a384af8d10ad89b156498af2a22445185796a29c334e51a21a2334d92cc354354d914e2fc6886889b3946e853992384bb0bb15e2c4598a51c22a4648578b33342ecd91a24b824c224bd334488a10c52bc334a90bd2d426c508a916a59c3a8e52ec538a516234426c26ccd16a29c408a11626c82ac931722946e89113a25c26cd91a2598669c219a25c599925b82545088b364a881566c8852b2b19652f45d8d52aa0d62ac5d8a327c3646e92e1ba4885096e1aa5a8bf15e20cc3)
(k 7 25 0x14e0bd1461fc5d89b30c5887b156284b28930ee56c6c99a0c32b4af0d92cc6e85e8304bb334b705a9aa2dc6093e182126a98951622ccbf3846882e4930609262b45a8ac952334dd15e15e384d50c12f42acc513a36415e688e113227c5b8bd136136608ab0bd314314538c11aa648dd2ec314708c1192374598d11b24b8a50b318a16e314d917616e3244d97216e5885b8c5334304558a30c12dc4f8b93842dc498b11512ec6c8c9354324a52fce5))))))))))))),
(br 118
(br 114
(k 6 12 0x1be5c8c70ab18e6085b9c2324354d90a50a125c2acaf16a264cb19e0f61065644595a2dc528cb19e6186c8a519a1964b8ad18635ca78619c22b235ca90c1324b3)
(br 108
(k 8 22 0x34c5989b16e2b8ab0d3294738738dd19e2845599236e668528ab1ba1626984b91a39c2cccd0a51ba34c588cd1ce1582844115633c5e9922b234c21cb31361666485b962334576842cc558a71ce31c6785589b19225c7396e056588598e71a6334679160e934c738cf0e92dc39c749663344d8ae28c6585585caaa166668cf0ab32433cd30d337473882c584f8ab09532c32cb91a231c21cb71ba3347386f99233c2e421cd319a324c489b13e39cb31b42b4679c213e19a5b8c71462cc708a119e3742c4609a634473abe1962f44e8b112a53c508df1a63747382c4b71a64d8698b729c668608b131c39ca31c233c334738528ca5990615a2ac20ccd1c2374678e72642cc6486696e6644f8e71be33ca9)
(br 102
(k 7 18 0x17a39c6b9461b62c5592c61e46485b8539922e4214af9824d828cc13842e4c71d216e2946398638c1322847389b1462c4c10e6182528304a51ecad96918e38c4a97612e14e2ecc11c6182508508d2142b98608db13e30cbd18e598608b314e2c4638d71861462f4b71ce38c9d)
(br 112
(k 5 18 0x2dc7495e1cc5e88513228c528cb0bd196568cf3045886e96a274508a9)
(br 99
(k 6 21 0x568b31367395912a2ec6187197a3746785b9a235c2a4b50c12e4564ab05c9462ec990b915a658559623542c45c8ab196354e9)
(k 8 24 0x25c284bb16a3743b8af0ad2f4428870bd28c2645a88713e1dccb0b53a4264a70a52a61965982b9323746798a156156658529022aa7189702f2f4b134c648b913a3541c625c518ab142738a713e2cc74832c5d98a39c21ca105d1625686b0a517629c559d211a314a334c5786597214228c4682854f2bc5c85295613e2bc598a315654c9736c2ac508a71724d8b719e15921c4d8b11b66a82bca3151156214398973062c4e71d26e85582bce925c268652aa374718d50af39c5b89f19e649821c615938cb515a314284658e91b62dca50a11623d82dca117a5985082a96217a32c508a534c5b88b1323a4ab0e9162314970bd32430ca78b51423245397217a32c30cb11d236c698539921425693a1c62acd537c2b4598c332638c6f8ad98a5a42c4dd1ae32437cb71d233c5c8d515e5482ec3545295e39c6e9821ce5c95510e2a4d1))))))
(br 116
(br 112
(k 5 11 0x2d434caf1165444e8a30e712e2b44a89d14a374c116e3242ec4e8951a238ccd)
(br 110
(k 7 16 0x17e33c5446b8cf22c3942fc8d19e378578309622b47f0c916532c67aba19232c5f8cf26435c678c117e5380b25288112e28c2b8a70fa254d916233cc306a95e14d3644c87516255cc317e36cc50c31b65a8578db19e35ca9)
(br 102
(k 7 27 0x11a11a2ec648fa15a394a988d1c61ca5c8632644485285f9662b4518eb3141c6528e51ce688598970f231cb50156a79265982754f173574b696f2b257cc595b12a2ac4b96932c5184690622418a658eb156528990ab09d32cbf1921965d8b519e5b85f85998a6085b8e319e2d4a9)
(br 98
(k 7 17 0x192394618c71ce1a6324618e71261ce5486a8e7294588528d51a632473ada3685c8eb18634c7386c8eb5347d03f8b929c5b8699262d4588b31321d634c608d51ca31c73a9e468658a51b628c738c71aa34c9d0b3196186324e50eb29c608931523647385854f354354d32bc2bc538931ce1a6528699aa36cad15f1aa2e4528d327c126638d31aa36cbf)
(br 90
(k 7 17 0xe519239c544c714e35c196728d30fe192638c31346a86383045089331c538d11762eaba0b914e498e71861a235c608c32cc1fc539964682ea658639ce30c294a15346a91e19616e2ecc9186354344930d70de5086a88929c2dc534e71aa24c61a9e3e8728e71ae29cad0c91ce3446b8d514234c9d0d102f94e698c70a118e1ec3086b162274d727c324608618719262dc3d89916213c658c931c2c4639ae27c31cd51a6578db)
(br 86
(k 6 13 0x354106638b9264678d70bf09931c5c8cf1664686c8c71ce33c6b94e0772e4738b31763646b9161ca618538d71d6688588a88d9354738bf1ca33cd305d9722fc36cc719e35ca9)
(k 8 24 0x364508972c61b24f8a72ae2ec22ceb0a11533644089f18632c548931622ecd30d33046d8e31921b229e34cb91121b2508c91a209f2845398218627c598b71463247594a10a304af35c2c4558549962fc5b8b31922645385f9a218e458ae8c7152235510d125c304a3063962578b91761722ecd339c6782bc29cc92be2645f98e2944b8b10bf1b633cd30bb1522c4b91b26a8618b717e15e6384c9aa33c3c8d90c334429cc115f04f0c225c6a8851d61ecaf0c728429cc11562c4c905098e27c478c117e354649721921d6618c117e35427cd113233c5894a7282dcd70b139c6a8c906494e35423ca90bb3446986c8e71aa31c648de1a2be8c31b43242dcd72da196728d51f41922e4c70e734c34cd50b93954d0811ce35c728bb1aa364af19e4a85c8c909f0c71666b8cf22c1d63946c8c11923f8fa15e1aa758cf1ca364990cf1ca364d10458eb364638ab1922ec678a52dc16e639ce34c9d)))))))
(br 114
(br 106
(k 7 23 0xe1284528a71be0bf1be7097a1c2548b10e13041527095a1065c8db1ae2bc6382fc931726485e8b514227c6b8c938c31c588db29e38c5b8951be16e548508af14d2d46f88515a32458972558578a9156156284b713a1f4538b517e2aa498508953242fcbd32c1926385c9ae1f44e8df1c2688cf0b72b63045f82f4b93644c8a916216e708a70b535c6f80a4a11566585e9b6126264c719e4d8eb)
(br 111
(k 6 18 0x24ce30e314a2ac4e9961c62cca997a56c4c8718bd2e42e4a116e33c30c4c98a142314529b616e708678b71726886296212e29c5f8a510230c678dd1722c4c9)
(br 101
(k 8 22 0x2dc5695312a2242a4af05a9665b42b45aa9e2b22cd531121bc3149719a15a6085a93a618e31d608f1525b8952fc2d424c990932b4a889b0ad2cc5f8b70468e6204a98eb2a44a9ce16a3ac5f8af284678548db1362d45b8cf0a930c4e8e30bf2845795617530c5789717e57c5588912a12eb08b51632a42a4e710e554508cf2942fc4d8eb15238c4c8b314f54c25c8915a36c2fcc30b75346297a0b30b353c4789739c4389d15e1525084985a12e628cf0bf15e618950932ac166738598ca23c678950c32742d4ab1d6b082e8cf1862fc5784995619e4c8950f2378b08932f4c9)
(k 8 19 0xb308d36c6c8a71562e45a8c51a23ac1ae10a68966166b495b0a52045c8eb13a2ac6685594e6185b4e307136c618b918a3ac6898e568588a908f3345c8639ce2f45f87098a06526c6287b2aa2b4718e736426420cb329a1ce468b534424c6c8e729c384a11d62acb70c31c22f46e8e705689f092619ae162294ac8dd1ce5f85b8d938c5344f94f18a6d85e85e9b635ca694f1c21c25f84f9a22645a8a72cc2fc6d8c32ac384618951662c45a8a10c335c5c8a709f18e688508e13142c4bf1563749b304678608e10c12cc578334c130c304e7132374678eb0c338c628d1172274c9))))
(br 112
(br 110
(k 5 17 0x578e311632c6889d146314678cd162324314c10d32d434c5a93e29c34ceb)
(br 109
(k 5 8 0x15a294254bf19e35c28cc50a515a2a46789d3342b4bd)
(br 104
(k 4 7 0xad0bb17e2d4df0d3294618cd)
(br 80
(k 6 16 0x37c1e4bd0cb354668bf11616624c66952152538d70d52542fce30b31b238cc30a715214e5a8af0eb2f4718d927c73830cd91d6628cf)
(br 74
(k 7 17 0xa318a294718df19235c1bc5f9962d43144b15517a334648830d932c718c51ae4385889d18a35c538d91c64f8698a314e32c32ca91621a62f4e32dc2f46f8cb1927385b8cb18a2fc5a8e72cc678588a718a2742d4b31c633cc3)
(k 8 20 0xc532c618b11ce14e182364668bf1ae628b10d539c224b70ad2aa3543046a96e14e4e8589ce0e7196564354b73046698a4586689d17e2d4518a70c12b473902a880de2947586b96e1f4bb0bb30c811121964985b89314e1ec8b1ce1963542dc6599a274738d7186364538eb0b71823643c81a4c12fc4395e62ab633c2bc6b8bf2f21823556d1261822d45695314a224e719e182619c616a35c1965396e38c6185a97e33c15e2ec6598230c5a8cf3149f0cb0d32b46c8c90b72945f8ba9be35c738cd19e5481b2568529c65787d19a37c5f8719261aa4f84d8e32dc09f34c6f8c10e2a98c315a274cb0d51b26286f9ce5e8314c10c532c4e8a709f2d432ca509f37c37c628a32dc738698d91be39c6195a33cb3))))))
(br 110
(k 8 24 0x1aa274688c91567185f9b233c38cbd18609938cad0e32e4588a71ce0953644b86594634c498991ae35424c254d9172618a50b109d2e440992162538ad0ab344679be0a339c6598e0d938c738649be36c698c719e35ca90df1aa32c5f8cf17a36c4b86d98e34cb502c4e722c6c89517a29c6d94f1861ce688991a626c468df304364638831862fc678db1c61be38ca3152668508b10cb2d4528c717e2bc5489314e2f44698a0db2b44d8a314e37c27c5099618e3646d93218e6a86a98a11a2a45749916a3446c8c52f42b46c8d116a314548a71aa37ca50d90cb2545e8a515a3146a8df0bd26422ca92c4eb)
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 2 2 0x718d5)
(br 117
(k 7 21 0xb1866856ac62e4b714e14e46865a9e13e4a8a50508b92dc4c8b11466b8cf0ad2f4186b184f17a5643589516335c518ad3142dc3e94f15a3344a8bd19e17a4f91616732c598951322e4558ad1a238c6d8c50cd324588a503896e2645c9ae33c5e93a0b31532745c8c91c65b85b9320752dc6495f2fc588cf0fa2344a84f8a712a2cc439961962fcad0992f4790ad1265343e8c512a284d5)
(br 111
(k 8 20 0x2dc6589b544544bf0b729c54867986186294bd0bf1ae186508972cc2fc619620aa568154bf14a558a88bf0872ac508d514e5c830d511c62645446694a344544db0ad2f4678154bf14a5585299235429c5f8cb2e432c618c92c5990508e317a32c418cd17e1626a8409860b62845b9721a22fcab19e14a64aa2c38618a115217e568678ad29c56c658a129425c6a8cf11a4f85696216632c6197215a59c344bd14e25c5295619a2844d92a3382dc6a8b914e36cbf0a75644189b12a33438cd70d70de6186294a3242e4568b32841c6aa8a5186284ab22c3245e8b10a2564a78b30bf29a2cc9b1861925085b8c935c2f45891a14229cb90b917a2cc679060c535ca50bd19e284618a52ac9d0bf1a238c4f8508d118a5b8cb05b97e35c4a97a33c1664e8bd1561dc4698617e6a8538b732430cb10bd18a32c588d512a284408a72e479)
(k 6 18 0x14a0d72944e96e35431c4e8bd2fc1ae13a6a96e2944594f2a22a4468951426485e8c71422fc9f0b714a2344e89713e559c62e4538c5)))))
(br 106
(k 8 20 0x36c2ecb715212a2bc25cb91361c6498b117a698d114e284628bf1ae17217e688d70bb16a25ce30bb17a498559421a2538db0d13243245f98a18a2846d93617638c6d93e1923145a89b0db29cb10a71ae314589526f8ad0b90bd36c648d118a2c45d8458930b72ec5e8c50bb34c588c930417a6985f9566f85599a1ae32c628ad0bb12632c6294e284689527385b89f09f15e658ad0bb2a42244084d99254c698739526284f8a715a498628e72f42f4648b72ac2dc4e8c52842c45e96a15e176568c51672743a8a114a2a44595311229c5a9a217a27ccd1651a22bc6b8a7264eb19e1965cca98ab162264548d1176324a889d18236cc7)
(br 104
(k 8 22 0x5b86d95a5545594f11a34c2b4d70d328c34c6b92a15a4e8bd09d0c934c9f38c38c9915233c2f4204b705eb3a2fc4d95f0fa1946689909329c4f8b52ac2f4e30d717e2d48f05eaaa4e828d5b0ca224c90428b72f42ace315227cb919e6f8568db15632434c558a515a1d4aa88718a1fc5097a156638b517e234678a70b51b633c5d8ab09329c5f9be3342b42f4df19e15a638cd264eb04996e1a6b7834cb75345a9631d6192638cd1321f42f43246b17e192578ab18e24c5284791229c668cf28c24c4c8bd15617a5189519a60824cc10af28c698cd1b64e84c8c92a4e7)
(br 117
(k 8 22 0x2b434ca317e31c7186399615639cdf19e1c631c738a71ae33c6d96a1ae2cc738c71a630c6798a17a17a518cb15a2ac5b8e31b633c950a929a23c558a316e30c698df19e35c6d93e1ce29c5b8c518e11a6d8ab19e13e36c679ae1ce33c6d93614e6186b86b8d32dc618ab38c37c678639b628c6b9325c81962eca917a738b916a2fc718c31a636c678d714a31427c5e8cf28c30c658bb0db2fc38c4592a18a5c8a70cb12a4f9be17a31c4989d1ce18e658d32b4b10e316a16e698bd17e39c54c7386998a5185484a96a2f45799613e2e45e85d98a2a4df0c51be5286393264817a18a49aea17a36c7189518a38873ac20a728c73a9a55c478ce214c389d08512630c738c917e2e46789f2dc314a105e9722c4738c31c66584a84d98a36c7195a04996629c5c8b11ce33cc52be1f41665b8a71c66586295a19627c5f8e330c33c9958ccd)
(br 115
(k 8 20 0x9b17b2dc6f8c754c588a91ae33c718658df0a909331cdb0b126c538af176628698df27407f36c5f8c51c65e84d9be2c4678af26412a6f8438a30a30992f4db15a1c6499a61b6628bf19e5c837cbb0b936c568c718a2fc2f4e319e35ca10d315237c28cdb14e35c678851962c4a50e30b317e14d0ce4d96e2a4c70af29c658cf18a2c4498993242b45b8cb1322e42545d9be17a558cf0c73246d86588f1c62b4678db34c34cd72d40b52fcb38b1132718a70ad1622ce638e332c31c951be35cb08538b71266986b8c51c637cbb0c7192176698971325e85e8bc98e5585e8c90b731ca3304304304c51722542f4ab19233c324c71c62a4cd)
(br 111
(k 8 24 0x1572144697513a53cb98bb17e0b738c598bf2b617e5889905f9562c4719725e89f14e05f93a34c4b97a2ac598bb14e27c589960d72aca50b10bb38cb50e32a4678588bb17e1725385eab61866b8a919e648db0cf26c30c2e4e313627c274c914a1c6558b70bd2d438c5589513e2d4d70b929c30cb31b65083c8af83c9b6598a717e35c678e30e319619e599726683c8bd1762e40952fcbd2ae24c5189b142718559a62d4334c319e274ad0c91961ec1ae3d8bb20430c3d8ae194274658bb14627c30c6d23c176648c313a09636c7b5342a4194c90c932c4f88116235c5b95b29419613e4789b0bd274c915234c588b722416a4c89f16234c528bd16e59828c328b330c294518cb1626d8409922dc9719e16e2cc2f4c91322c4668648a127c5d8cf2e4c5)
(k 7 19 0x648a916a17a5b85b8991b65685e8a12944b98e05f972639962c435c649a60a530c498711422fc6d8b90b12b42bcbd0871b61b64c8c3136324518b731cc105798512e53c528872aa324658bd1b62b4c11ae4a9c6334678c5)))))))))))),
(br 117
(br 115
(k 7 23 0xd11b60fa334688c529c17c19a609892d65845b8a31be53ae61823445a8c515a14e2e4688c515a535652b218237c568ee358569062742dc6f9361a226c5691e16e2b48d1761923445d9aa15229cc195529a2ec438cf18e6586a9ae15236c4a8c70d52ec2546d94e1be678d729429a21c3e99612a6b86598636c6386a89b2ecb10af89d32c6f8b718a344b3)
(br 109
(k 6 15 0xad0d1324588e91662844e8588d11a6304dd0ad1a21d24d9551662846697a0b597a7494e1a23a4df1da14e3b4558bb1b2334cf0dd1be638d7)
(br 107
(k 7 21 0xc51be32c0ee6296e38c6385b956354554b314e3b41424e8971662ec5188d136224af95312a33cd90c727c748314ab13e2cc6f85995e3b4c903e89519a234b0abe12a538c51da5886c8274771621644a98a15e7195f18e1bc308658c51f4538b48cb1d21bca68a327c76972172314d30af16e1c6668cb1a625c5d8e91723b4ad)
(br 99
(k 7 17 0x14a3446a8c51722ec14e6e8bd122214314b719613e6a86e972ba86586e92a27c5e8b922c22c679d22aa3145c8e91da588458bd1be6484189f1623a41ccc916a12a5644385393e2e4588e90e91be6487499e188a589513e3a4528b10df324550ab17a27c748c914a354588ce1a259c4f8e90cb2c437cc90b92f47186f8e933c8b1daa884a8b11d2354d304f9aa12a7495317233caf)
(br 103
(k 7 21 0x2541c65a8d911a51866ace23ca68a50e356425466883284438628cd1c6284479c207937c388a9182554508a314e5e86093e1825c8bb1da14229c5486189f2e4254b514612a6099617a29c14e4694a1ec3489f11e748768b91823143586f93e17238c5b99a3a49b)
(br 91
(k 7 18 0x3346a8c91d215a374668a110e25c5a99613a13a6e8df2cc354668a71be2cc7492a1733244782446911a5986f8e119a4d9970915846182cccd29c5687b3142b426cd51d22e4d90951be29c6c94615a314708a11d237432ccd2ec314314ad17232c618c11462bc4f8df38c698ed)
(br 87
(k 6 17 0x30459828c529772ae29cd10ad34c6097a30c30cdf1d2162224538c5172584568d313e30c4789b3742ec598950d12b44f85e9ba2347485993611a539aa19d3444488b1663a42a64498a1a2518b93246c8ed)
(k 8 21 0x1462de718d10d1022c671365541f49532c6985d8d33449f10e204bd09f2d43454d11e176176748e115d32c718c50c51c632c4f8bb0fa4b8719866681c2224b288f21c68966166618688b50fe5686883397632460aba26c17a2cc871552ecab0bb186344971a612e30c3f8ad32c2cc5e8c31522d45685a9361865d8e927cd50ab1625743a4b30e11562f56513617a5189f097152534a989f1a2698608d317a27c51aaa16227c30c9d16626ccb3742f4748dd13e2cc6485e98a112324a98b31c23a4bb09713e374cb04f8c52ba598e330cdf1da17a3042f4dd2962445a8c50d53846c8cd1461ba3046a986166354254bd0cd27c618e916a658748d5294374688e937c3a46097211e6985c9c63b4a7))))))))
(br 115
(br 111
(k 6 17 0x32c5d8c5166159314528e536c2cc729321322ec698e51ba618274cb11e3144c8bb14a254568d51ba29c669522dc2ec5f8d516e708e9)
(br 105
(k 7 21 0x7499a14f2c21c4cf2b44c89114a1aa5d85695214e658678cd1da5585685499633c7196a1d22d4b709930c6382a44087d0d65cca711e1024a8991aa32c638b51c66086a8a90c129c658a50578ba7197214a196b395b0be1bc4f98f0a5172a78558c129c578d73446d8e5)
(br 99
(k 7 18 0x6886d97e3a43a54f09d182314314ab14a2aa27cd10e91525a8b732c2a4ed0a68c5152274cb1b604b0511848d16a29a3e88b13e21c23c4a95e748af8ab3446196216e2946289f38c3a4314b11a22bc618dd1525985285b8e92543a45b9661665789f17e344c90529965645b8e30cd3245d8c31b64d8cf)
(k 8 25 0xc55d4b18679d238c33ca30951d238cab0a930c1c6658f2192254548ed14630c558e32bc2bc7697613e1966189517228c6b8ed1c64e99a0a932430ccd13237414e6592a3a4708568658e1254254b715e29c4f8e92c4384294af0c6554538539962642bcb70af0fe618b392e274e30a92ac3a45486599a196718a7314324d5065952314668991862545b83b8b93543d8dd2ec1d25f85f93e14a518d50a332c28c23d4b264d130419a6086084b96a156668a313a2b2568b7106658658a31822bcd10cd15a6185b8c138419623437a9e554708a7146304648cd186274568dd15e27ca90c117e324b90e12ec344668b51964d8608bb15a588548c90b533c30cad0c33345c8b718213a6886794638433c5a93619e5d8669623742b4518dd2bc99394394598c918a2ecdb))))
(br 113
(br 105
(k 7 16 0x16a2dc2bc5c92216a2e26a8dd19ea588f0c716e14233cc118a2e431c578b959c314578b71722785b9671e55502e94a4f82bcb518a304950a117229c2d4b713e2bc658df2fc16ad78c119e156768df1ba354a30cb18a28c608af0d12dcb1053cd12a65884a97237c518990d92fc6396718a6b8e5)
(br 111
(k 7 16 0x5796e688d50a130c528bf1da394748578294bf08935cab09130c554991d23442ac618a512a3a44e8a3284bd0d715e56c4d8810852cc2acb71ca3b4508e91a233c6e95a29628cb494f15e3b4748bd13233c6a8a518e2fcb5)
(br 108
(k 6 11 0x5a8b70b316e6a8d113e3146e8568569922dc2dc6e9321ba4383f8b7554bf18e18a27c314b729e6b85b85b98a35c468d51a231c97)
(br 85
(k 5 15 0x26c5b9ca1aa4e87910a13aa88324659caab85f9161aa5781acd519236cb51463144c8cf)
(br 114
(k 8 22 0x13227c27c544732c6604b783994e26c6184daba2dc3246e90ac683f8dd1862e49d0bf06d2f4618b92bc13630cc10bf22c26c4f8fe0b62dd4b13a16e57af61422fc234c91ae2bc618618bf0b93245745e9ae0b9574af124c0823d4b11a2dc4d8d70bf16e4e8a715e2d84d8b71323f85785797e32c3c84698229c4c8b693a1825b8609861862fc578dd1923f8e6b485b8c918229c4c89d31c2a25c8af0d716ea7861ac62846e861992ab81ae2bc59a9e3748d0bf192192a7aa217236c6e93626432c60986488598bd15e3246d96a16e2bc658db0af354588d71ba4b8578dd1ae264a3)
(k 8 20 0x618138c52840ce5e9512e4648628b717ac38658b9146458d10bd3b41726594a16e3a4528d12bc3a4648b71b65a82dcc91423445c8991b64e98e186324478a111a53c3b95518a15e30c658a30ee554438c52942d4658e114e324bf0284c52fc36c618d12d4648a725c30ca78bf1923846292a17e4e84c8c91865542fca50e953c26c8f0e9234294c515e638688e915a284bd0c916a2bc4b8bf186384cf0b519231c678c51661464e85a8af2c42d46297e5b8aa8d117252c598b714e3246d8cf354c1))))))
(br 111
(br 116
(k 1 0 0x0)
(br 105
(k 6 18 0x6591217e14a3298a23c668c30a5374728a71aa1da3546e90218a6d86286297a30c6d8d51ba394990db3842f4558cb17e3146e9a217a3945685298a344aa89f0ad3746d8e118629ca10730bd2acb705e95a384cf)
(br 101
(k 7 15 0x33c669221566d85d8a1384284559ba0b335c668e11062fc284c30572ac628cf2f42fc5a8a713e3745e8db34433c6889f0a52d42f44e94225c538bf09730c5d9921862a65e8b319a2946b8950cf186294b50e12ec2b26189b0c31924e8a51ae334c50e12a6558559a2548728bd17e27ced)
(br 97
(k 6 19 0x548991b60b320c2cca92e623c5e8bb09926c26cdb17e364c509917e2a4d50a93b427c598bd35c136678ed1b635c5f87313a5686b87297e314568c73241aa768b315a2d46683d98a2543546297a2ec6394213e2bcdd)
(br 93
(k 6 15 0x32432423cc51ca508cf0d72f46a8bf0d504a9ae2f4458d52ac4d8bf1926885f8559a2192a98649325786b96615e21c528912b22ac648a11ae5483986895635c4095b14a2cc5b89f19e708dd)
(k 8 21 0x1aa2bc568bd0649a21a25f8cf0d12845a8cd1ca142768d709f3549b0c50d72dc5689716a1927286b94233c668318e52f46a8ed28c1aa29c569a22f4528cf1da4c826ccf1aa2344b8cd14a35ca915f0c92b4294c512a284478508a313654ca788912a27c529ae17e688d519e6c8192509521425a85396e344578d70af26c2dc950d12fce103e89911a344ad0cd33c25cc514638433c478d91da344af0a799e5346c8831ca3b46a8d129c29cc70910b2992528d91122b4bf0c918a509b60bf15e1222bcbd0c726c54cd707929c6c9a20d73445793217a35ca115233c284db19a3942245ccd10a92f4668db13a33c5a8d9384769560cd364629ba19e1da668bf1ae3547086c8c519e4f81e433975334708a71ca354db06731cb3))))))
(br 109
(k 7 23 0x2fc5746398a57c519d218e3755112e29c4c89b186274708374a3334196558b30ab304a889f1462c456821c4d97a538e102499a2b44f8a730ce50c51d2394668c717e6c8384558b30ab15a6689f10e304e51b21ca304c3192314638d72a42b4668d718e56c588c918228c7085e9d21d25f8d92bc1c43f8bf1ae3744684c9ca53c548c318a5d8d106389515e33ce919a394d304b9622a44c8a513a2ec314cd15a354ed)
(br 107
(k 7 19 0x1da6687694652c2e43b4cb31c6e89f1b21462e46188b2a22fc5b8ab10626c578bb3842c44582b4d12ec558a70d50b92843549512253ca589d15e344e11662961726888b2c21ec5e8e130c284589b21c22c49b09b0b91c23b4bb1b22ae6189d17a2cc6e8cd2642b4508d532ce50769962b4628b91a252c6c8e51c217a1da628dd1c23949916e69825c5c9a61fc459511460fa162254d315e544458d51926385c8b709531c599b22a25282e4d32b4e9)
(br 105
(k 8 21 0x14a0a7304c507318a5f85f9722544088f15e2ac56c5489515e668548af14e2e45f9aa15a162344bf25c14ea78d516a23c5f89f1722bcc70c717213e5a96e1821526a8cd0a12942b46a93614e5799e748dd0549aa2ec5285393e3446e85b8a11ba2c45f8d12f46c86a852982679c20a50872fc578a90ee15c678ab18e19a2c45590218a5385492e748628b119e30c638cd0a92f46e8bf28c314528529732ecad89b11e2a65e85098614a0c52945eaee5882045099e5a84794e568568a1176314558509624c8508589d22b44b84b98a16255996768e5)
(br 103
(k 8 25 0x548970e6354b19963042fcc92aa21c2349b09b192558ac8b51b23245d9423342d4ad15e728b918a0b7394dd14e0b93645482549b17e3245b85f9aa314c10d920caa8254529823145099a0c5304af384638364364a10e62ac5d97e0d92dc398ad3245c8dd1c230c2e46198e1ca4d8a53b407d3344c8a758cba82dc2fc9b334188431fc3344c94f14e664850cd2a44b8671165445188d0dd17e324e505c9421666698e0cd184468bb10225c26cc914e5785e8a719219a324539362fc4f8c7304e9)
(br 101
(k 8 24 0xbb0cd2f412215a668953944485a94216a5495318a1425d96e2e4384c117e15a5fc5a8ac93a1bc6685398219a5e8388bd25c2b4871c22fc629862c41862fc5085f956728a90e52f4588bb1362e4568c516e648c70c113a2ec5f8a718e68825c569ca5444e87f0f21925a8d116216a5e826ce514e548b30e522c5d8c735417e6093e1c26e85b8b51ba21c538bf0bf2f46882a45999a2845a88717e26ce50b51562fc5c98e18a31c9f06396a589d20ab31c4b8639a23842fce518627ced)
(br 99
(k 7 18 0x132284d50649463046a9a22dc344dd0c91765e85c986192344b3394668d912e15e1426a8ab0992fc2c47d10e29e284950bf2e43545796a16e23c468a916a668668d517e4f9d22942a42a4dd0dd344374c311e0d92dc5d4e933419aad8d12bc2c4579562d42dc9b14a1565e9da1d22ac5e8749b2344c5)
(br 118
(k 7 24 0x728354e53242b42c4bf11216650859ac22443242c4bf26c7489f09729c6e8e10b32aa1ec538e92e4478b511a1322e46a8ad16a5185c8b71925587494a0ee2dcd1364192728e116e3546e9861c216e2bce91b22742dcb30e1166265530e11665387498a1d25c85b8b928c274598a530c5099a19a14a568ab15e2fc708c31a21a27285b89b1a23a4c918a374bb)
(br 116
(k 7 17 0x5599a1fcc51461f4378d50c53845384d8a7394394b10c53443745c8911422a4588b50b5314314d91c21b2394d11925b87292a15e27c608d11ca16a2fca595b14a244549aa1aa6c8dd0e515e2dcc92ec25c688629c215a6c8c90d935415e304c514f2ac3197b0c226c4b8b53343644896e19a2bc6e8d91a22fce50e51aa284668dd2ecb3)
(k 8 22 0xcd18a5b8a30b71465d89f1662a4e10518a995e1765988f1562e44e8a516e2d4618a91ba16e374bd384508a73041662ecc1354354608991462cc568bf0e1314538ab1922dcd91a21c2136384d112a2d45586489b0b90a69566a9c21c2c0870aca1aa6c8b52fc304a704497e5e8cd0c113628cdd0d5156344708dd146578608dd1925986e95a172192689321572cc5c8609a219253829ce128c2e4bf0a317e4e8a78a72b4c30b51522ae2c4c1296244166688971565c85d9aa1a2578a70ac8b535426c7d15a554598a71566c85a54f17261826cdd1762d4990dd334334bd0a90b917a608bf19a29c2e4c30a917a599c25b86482543889d3545c9c230417e5b9b2334334bd176374374d1284e5))))))))))))),
(br 118
(br 114
(k 6 19 0x5b9a22d44d8b915e22437cab0a92c44c85b9c22842646189b5842fc578b50d72644d94b11214a2bc5a8c3244cb0cb364344708b915e35c558d928c2d4688c31362c4bb1921222a45c8cd1b235c5f8e1176324b3)
(br 108
(k 7 18 0x1662e42cce11462c45384d9ba16626cc91be2d47385e8c70992cc5a8b110223caa8589d2698598d31623847393a19a3245a8e71a629c748df28424cac89916a33c698e718e324ab1a2136294384b90e1234384c71622b426cb532c1d2528528dd2b44195919628cbb)
(br 112
(k 4 13 0x5b8730cd19c3f8912d2574a888b13a28c548b3)
(br 102
(k 8 21 0x648e92c638c3a4224d318638c102518d514e2dcb30e91a62cc718911845b13a14638c698b30c314e28c710d318638c59b221a630c718c7166c08698c316638c5c8a21c6bd85989f20434c2cce956c6b05b8b59860e2ab95b0b7594932962444285b9ce3d82bc30cb31921d23d9aa2944c8bd16a314738931721866f8749a61aa5f9420a11d24e8d31c65d8598df0bd0ee518af08d2dcdb0db1862ec7184c98e55c528a116e3a4d108d0bb166748df14a2dc538e30b931c9b)
(k 8 24 0x294244bd14e2ac578bb17e1325a8a92aa1f4628b08c51ba2cc718ad08f2a4a316218a2bc3288111e294548ad1762d4e90e9284d313a2e4274274bf1065343c8a51322a4328730a12a632c6d96a132558508b5156294810b518a448e90d32a638cad0c310e2ac5a8509ae156528b71321d2578a72f430c38c9117e2b45e8ab1d228c629721d22ac548b126cdf06b8911861aca91462e46f8b7156172658518cb1724c8374a92ec2aa5a8d715a2ace905698634c10e659d22e45d84e8d335c29a6196e5898e0c318a6f86193a1be5487f12252cd50b48b91323746198e18e548a3106314468a134410a568a916a2ecc9)))))
(br 116
(br 102
(k 8 30 0x578728d90cb1663646f0b331c8d0af1462b4558579ce1925d8e51b211a2bcb326c394738971462bc638cf1aa5484d8bd0c72aca58a5976136055a9e58caf8c2634e52f252cb28a914931ca988909b27432cbd176bd824cbd2e6136a788f0a918e2eccb0cb2cd6d17b1122ec4e9921921dc5bd4d13618d970b3294b71652a632c11a2dcbb9532cc2ccab53c234770b71965285291216632c9b3142ec6a8a91ca6985e9c21b2126598b718e2ec698e12d4718638b916e1ca4d8399ce172658409a62ec26c678c71b25946595e16e528eb0bb3546e826cb71ce2ec568d52ac719321532dc65873956394d1)
(br 110
(k 6 19 0x568a717a2c46b95510e6c86c92e274578a916a33c598524b315e59c3a8a709b35cc10af1b62f45245e99625c559d616a2bc559ca15236c6b8cb1d6364a1)
(br 103
(k 6 16 0xaf0fa1524b8c31422be648b93042ec9d0d728c5b89904c992304588e715a2a45398e2c655c4b8a31521d4598b11125283b89929e2e65e850ac2194294a90169824484b9627585b89713630ca688f1d6324e5)
(br 87
(k 7 20 0x1b62d4598c312e2b4548a117618e29a5a9a61b6608304c317a7186d8b31562f4719ae3643ac5e8d31b26a86386396a658758c313a204ad8a317a564a994d166304448499562d4638cb1b26285b8971663aca48e30a930c638a115a24c588bb1aa364e5)
(br 94
(k 5 12 0x4b8a70970d726c529b22e4364d50a717632ceb04916a2ec619ce23c14e6ca9a11e628b7)
(br 86
(k 5 14 0xc734c728b31d62d4618608b339c29c5a8eb13a344c90a71ce4d85d9c614e31c719ae1a6708db)
(br 78
(k 5 11 0xd519231c26ccb1b618e394c515f29e26cd70cb0b1394324b50cb26c6d8e31ae5b832cc739c708d3)
(br 167
(k 8 19 0xb708b31cba85b9a6284608c90c73942cc6b9aa30c292639ce3842ac758e50b118e6b8729862d42c45a9ce324708649aa0e118a2e8d73055d0688b535c528c515636c718ad8c71ae5386286994e38c6db1a1ca31cb70e53543845a8a914e38c699ce3e85d4e716a2a46b8d50b51ae31c6a8e73642e46b8c716a6982e8b519272a9a14939c5585b8c31d6304699622cc39ca51b63142dc6c8eb32c7189b0eb0eb34c5a8b31421b2618c91c616a638e729c1a6638eb14a28c31c5a9b218e5c8588a530434c6c8c7182b69ae0b532c518b7156284638eb3947083acc51ae30c598e53548d)
(br 175
(k 8 16 0xae94e14630c4d8b51d67283b8b131c284b70c10b131c699ce16e394364971ce1c263a9a14a3542e4970e52dc5887196a176738384e716a2ecc71f41c26389b0c7394518eb0c929c608d52342c4638b735c3647586c86a9d62d463afa18e2a85a8b934c354628b714e1c2638bb5b431c628c91ae3545d8b557435435c6a9a639c1627398e3254d1c6478618c516e23c3245392e17634ce71d61ce264758e131c39c5a8cb1926b8539aa3f84b8a51963046288f0d31d65385296e1c26386496a16e2e4d70c91963046287594e534638d709714a5b87196a3e84d8d71c62dc618a50b5394394c10cb3ac2e4d52346f)
(br 183
(k 8 18 0xd30fa31c3247196a0fa38cd70d30a1112639ce18e2d4688cb1922dc26cc55742dc2dccb18e7286c85a9ca152738409a618e6ba9a0c534c6c8539522942dceb0b535c608639ca468648c53546185b8699ce1b2628b695731c2cc6386516238cd70d118a6a8304e714a384648c50c91526a85296e1aa3145a8c71322c4294c98d535c39c970d3384658c91b461aba17634c638c519230d4d0d718a2d4608b319238c2ccd51963846191a3f8538b69aa38c314e50c931c2c4d71c21a238c3296e18e7386a8c5192384738d30a53955d05a9a636434ce70d331c3ace5234394528e10a51a25b8db18a14e2a4d50c735c71a9a30c8f)
(k 8 17 0x394738b70a731c6b8eb0e50e52dc2dcc50e335c3246198e18e738815b425c599aa0a12dc3246b8b331c524e70d918e538e10b33548d0d50d521c5a8599ca16a3243b87d31c2cc539ae292344b70c7176738638d3092186728eb14a16a6b8729162b67386294b3543447396e3245d5742ea6385b94a2a45d8e31aa314728c95343946c8c91a62946286c94e0d32d46498e35c34ce70c718a2d45c8e11860e51dc298e11aa186688b11f439c7096618e1b25a8529ca324324c50c53555d0549ca2dc394c71ce1ca698598c33546b8e153430c698b718e186628639ca1b25586a9461465991a07d354bb1c6c78638d536c8f)))))))))))
(br 114
(br 106
(k 7 16 0x5d97236c688549962342845d89753c2bcae85d9623044694f19e32cd707b09f36ccd0a11825f85f99229a35c5f8a10b736c2e4df1762c464956172284142559be2a26b8d90b727c4c9c21561c22bcb719e3642dccb1b64d8eb)
(br 112
(k 6 18 0x2e4568b32a239c6d8d71161866886b9622ac50855992182628cd0b5172136608649462843049f1863146697e0bf304598a917237c6d84999a172628ab1425b8eb)
(br 100
(k 6 21 0x2a45084997e344aa8970d12ec2d4c50bf30c1f45f8b51865599619e23cb310a55c6389f10211e2ac5086197e17e678e30ab37427cb318a3aca30b51522642fccf18e12e27c65986608b10a313e2fcb9)
(br 88
(k 5 10 0x2fc6e8c50c51366d8559ae18a35c6d9c615a36c608d72cc33cd90e718e284374bb1ae688eb)
(br 82
(k 7 18 0x2fc1b63046c8b353c8d172182ae8a78719962e5510c117239c6d93619e1965f8b90e7196609521b62e4738cf18e3346e9321c606e678bf1ce36c6c89f0cb28c608b91322ec36cad0ab1666398617e33c5d8db1726f8658c31ba688eb)
(br 117
(k 1 0 0x0)
(br 76
(k 6 21 0xc31ce31433c5a86f11e534b687d0a9182738cd18e2bc5b99609b39cb90e736c1f42a45787d32c608b91b65985f4c329e718598b5182314579ba28438cd70dd1ce314d9)
(k 8 24 0x5f8cb18235c6d8dd15a2a4508334678ad186224389961ce0ca6189d17e21c6795237432c619822ec6d8619c61865c8718cf314510d717626c598bf27c30c5c8c719e2dc27c619c63146d833c658b72fc6b95217e6e84f8e71ae36c719822e8a88e31366c85b8b91be2fc6e8cf0b72cc6d8c70df35c668a58d70b65343d8ab17656c5c8e32b430c6b9b20b52dc2aca918a1366786299a54c33cd91ae1562b44e897136334e718e1b2448e332c690bf16e2cc618df1c636c5d88f0cb3646b8c71ba1c66285499a16638c6e8e719635cc11d439c5b9a209b1e46182d4c312633c5b8c532c508d1112182518628d11be36c5087d2e46c85c8cf1b66b8658d12b428c32c911723646d91e16316a618db1ba284a79c64081cc618cf1ae5486198219a314db0cf1ae6c82dcc126c30cd10b718632c6b8e72cc2dc36cb538c8d))))))))
(br 112
(br 108
(k 7 30 0xad17732c5999e28412e27d551522044995929a524c69631422e45889b1d62f4718c11a6166619aa17a5386594a15a29c658cf1262844d9be09f2f4b50931622d44589b35c7385385a86b98230c9f12e3545c8eb09f38c6d84b9662f4c508f0ab30c33c568c31c65386595519e4e8c529226ccd)
(k 8 22 0xb714e27ce32a6204a785a946374528bd0e614e2cc5f8c33542c44f8d116628c3f8a71522d4ad34c5c89d0b116e35c3885499617236c658e729224cbf0b11a233cad0ad1565c42dd4913a17e588b194e15619c4e92615a4197a1461a25f9321964f85f96a6f86f8d515a2ac588bf16a3247184f84e99617e6f8ad12e5e8b90bf13e2c4cf3ac3ac3ac3ac6d12e57c5a87d17e2f44f96e2746a8cb132628478cb1ba39c5b84f9ae13e5f85b85f9ce3545e8c338c25c498b71965984b8910bf28c4f8b32ae3ac658d73142a44e87195a17e5b8ab96227ca4893192678df304524224bf1be32c618ab13a15a1365b8c51866d86e89d29c2a64984994214e32c6087530c37d550a72dc6d97a16e314b985597e2ae568568d21822dc5f8ad2e6548a1186678e30dd344cd))
(br 110
(k 8 24 0x659c6314538cf1866c8a912e2745995d0519c6354d318e1962a4e70659b21624f85598e09931cad14613e23c4995729a5244b89b146718d71aa073ae258d511c62644f8d91462b46a98634c67827ccb29432cc51526f838c32c9f18633c569be31c6c95e196364568659ce1c632c638cf18a6f96a1ce2f4568a314229c2fcd10c61c45a89929e2a4598d3136234628df304294538e71c60b539c528e332c29c608a518a468bf0e33245999a1960d92d4a70c72642cca50c289717e524539462445dccb0d32b432c9f0a10f222c538d124c6c8692f432c9d0ad2a4628314d313e304659aa12617e568df2ac52432ca715a2245788d1322cc6f8658b311a608971aa166628bf1492a4528d92c4eb)
(br 108
(k 7 18 0x27cd71aa1c6658d115a2f4668c718633c6d8ab1721562f43545597257c468628c71621625c92e1724385caaa18e32c9b0a71962e46a8bd18a6680eccb1522f432cc514226cc304f8a3314d737c36cb50cf17a0bd314678b528c5685084f9966a856956758e7)
(br 106
(k 8 22 0x698911762842846986195516e34c8313a1a62e4bb09d36cc138c4f8d719a0bd152718911362ec2ecd714e34c588db14a33c344618db314668524d10e6654b48990ab2c406a629a62ec6197e1a22ac2acaf17a33c628a11c61766184493e5c9be1862dc5d8bf19635cc915a1762bc2b4648648b936c5d94914e54436d5b0579765486d926698a10bb17234c6d9be1722646b87d0bb524648d3142609ce0d32c439c539762f41a67389d15e57c3f8bd14e21c6695d2d65986b8579a2aa8648bd0b32bcc50bd1621a2578c52842a4449511ae2f4598990c5324669562a235c628b319a5b8a88d117a34c4e8b12b457c5385b84694e44857ab202429c190830a41662eca70e620c4915114e3e85d83e9663c82ccb70fa648df27ceb)
(br 104
(k 8 25 0xd61f4d315a2845e8c50d327c34ca59510e6574578c135c668ab1762fc658c71520d31965888319a284ac89b0b129c3d86586590e30e578a12ee2b25384498e5586591a0b932c50a9e16a2fca788d52427cd70d31561c6ab9731722bc2bcb118a1d4508c72dc3367189f1763145a8af0ca1cc2848113a23c3e86b95616a658bf24c2c429cab17e35c9908f13a6d84082bc791262a653489044926a48d32ac2ac6991e1122449d13238c2fc5b9720bf534a32f4df0e31ae6482dc498730d26386385b9562e4529a6136668669322a40f2668538b5112b197517531ccb0cb0d64e8658b397e2dc1cca514213e6b8659322f4c139c27c648bf09939c37c6495609f1b65185c8db29628c488d32ce5681dca32fc2bcc110e3342445f9be1be558bb0df3147397a0992f42fc6998228c7194e758c3)
(br 117
(br 98
(k 6 16 0x53c8333c5d8b7162224b28b318e2ac37c1e4b71652e4224a31562c4d708d14e294cd1a60cf16e518c138c2dcc9)
(k 8 23 0x2dc264cf14a36c638d31c60cf09f1c64e8a32dcaf87d13234cd70931321ce2a25f89d1265545c99e1ae2dc9f1c636cb506796e39c598db21c37c10e39cdf292274538bf18e2646b85f95a2a25a8a932c2bca48e7142564598b915a6d832c7f14e38c448852ae53c32c63152678d32c42c44982dcd713217e5295f15a24c589b629c39c4f99638c6f85f8cb17935c5189311a2946d8df29e2e42e46f93e6782c4d72ccc10b918e34c6d9560df09921c38c5189d2fc2655f03ea9e4f9961be73863972304538ab0b91461c42c4cb13e29c234971022ec528e70632fccf07f17e698458a70ad2644387d1826d97a09d35c4694f14a2d45f8b31b61ae5886d9ce17e5e85b8ea17e4c8156b395a35c4284c9b62c4ab94916e6385a8d714627c558db17a31c931766485e85399639c5d8db0b733c2ec29cbd1b633c550e719e2344c9821ce0b727ccb17a3243e93a38ccd))
(br 115
(k 8 23 0x13a53465858ccb2a4698508bf27c568df0549966385d9ae15e32c6f89f11e196678b30b736cb91360de8ad13e6089d32c4b8af1ae31c508df16636c5588d19e26cb10b70bb304304e319e2e42ec4c8c10910c225cad0c131cd30618510ce588b913224454cd31766f85686396e6d97a19631c33cb1142196598b90c73046b8e30c11c62b4d31b613237c718c12f4b5022c9b12630c1364289317a2d4b731c548990a905694e30c5b9c62fc4f8c717a608538539820e25689917a36cd332432c6785699231c31c4c9521962a46193a08f18e324449522ac4f95353426cbd0c1284718548cb0751926082f97a1764b8ab12233c578e329ccd)
(k 8 20 0x9f314528b116a534479a60b734c34cbf14a17e508af04796e6186994e32c2b25797a17e6d85f95a15e15e5a89b12e30ccf304e318e3341625244f98a2ac578698db2dc2c4a10db17e2bc5594a07196258c3c89d15631cb90b930ccb0b11b65a85c99e35c568a704c98634c224ad0992fc588569560b51562fc5da96112588a51ae658cf0294cb24c2d44985d2b26185895a15e6785d96e7184b85889732c20ca50593145686198e2dc578618ad28c2c4448c534c2dcab19e5c97a13a2e46788d1ae2b4a90c50c533c5c8bf17a18e658a71c6669be0d32dc5f8cb19e28c24c5b87199e284658a517a27c698891ae608cd18e264c9))))))))))),
(br 117
(br 105
(k 7 15 0xc51da374548d117214a2e4b71ae2ae35ce90b7324374768c914a2fc6897a17a6586486498e2c47484a9ae1625f8af0b12242f4c511e3447695a15a374aa94d11e29c2bc538a9254658b70bd2b2599aa0ae95a3246a8fe2244994915229c598db1a233ce7)
(br 87
(k 7 16 0xb70db1b2568a48c314e38c679be2cc2b4dd1a21d2136678c91b2344bd0b11a27385b8d90ee2f4688dd09b1926f82349b23c2dc950df2c4598a73147684a8bd1620791022c44aac630cc51963647685884a9d2538d10bb264d50d50933246c89b15a3b4d7)
(br 69
(k 8 22 0x568418b10b131c4f8ad354738598c514e3746a8e937c2b4748ab13e648d119a1be31c648cd26c2b4669b61b6334538e11a2374bf0e11a23a4b90b10d93a4438db13e3345f9863b419a5986a8e131c2cd730df3145f8db0c515a6c8639ce3b4b703a98e36c768a71aa334d708538c2b45e8b30bd1c237c39ca90df2cc6686694e498d90e12fc2f4639360ea27c498d919a2fcb70d930c718ed32c16a2e4558a394e3389b0f216e314688a50cb2d4558ea14e2fc830bd1be4f865ac614a27c618b72a6574689d236c6b8cd08313e29a5f9422c4cf)
(br 60
(k 8 25 0x2b45e8e11921924f8e71ae2fc6e97655ca88a4861877334708ad1723748914714a16e568bd0ad2fc6e8e736435c668bd14a3246f92616e2cc6e8c319235c5f95231c3646a8df1ba3345f8c70991466196216e37c638e138c2a26f8c31aa2ec638ab19a1b2214a68df19a2b44d8c72dc2dc619ba6286c8bd1be32c738c70bd3346294e28e58c32ca315235c4f8ab18e2ec32ce1132364314b119a2fc2ec29c4d9723344f8c73a4cf02c4df2fc678bb1ba31c374c30c92cc5b8568dd2842b4cd36c688ed)
(br 51
(br 168
(k 7 18 0xc51ce30c5b8d71962fc5885f8dd1aa32c6b8e73642c4618c916a39c5b8df07d35c2c4bf19a598568dd19a6d8358931b64f8708bf19637c628e719a5e8628df38c768d10cb14e54c718a11b2142738e10e12c6628a397235c6d8cd0a32c42f4e91da344cf)
(br 186
(k 7 21 0x1923743546f8b71466286f8c919635c930952c42c45f8bb29c1dc628d51ce2dc5f85b8bf2b4314538cb254d90cb16230c648e127c16a354a685754c6c8b10b12fc5d8e118a01d15c8f0c537c3a4618b118a384a72cc2ec708c51ba1365f8629be17e6685c8a132c314e72f42dc6189517e37c374a736c688ed0b71be314769c608f2d632c7196a2c47495d29e1ce3a4990b519a38cb70e916e5c8df16319a2c4c50df16e2e4e11da344cf)
(k 8 20 0x3146689316229c5b8bf1ba18a648669961767386a8e71ba3345898635c688ed0c909b3545e8e113e2dc5f8991ce35cb30ed38c18a344a31963b4cf0cd15a3746b8e71da6d85f8a71a22cc7685d9ae196738c30b533c5b8e30b119e3449f0bd19e344628ed16e38c59ad209f2f4658bb18a1766786596e19e2ec4f9861ae3545e96634437ce30b918656c688b739c648ed5742c4db0c31922fc708d11ba3b45385b8c51aa374688c91daae8e319636c6b8cf1ceb185689f17e3b4314b728e29c6d8e31ae33c738cb55d87)))
(br 42
(br 66
(k 6 18 0x19e5b8e91c22ea334c50db2b433c7089912638cb90c51325e8a79621c636ca50bd156294d50cb2c6354a705b992374748d516231470b323b41aa5344f8bf12a36c718cf1922b45e8dd196385751dac38d1)
(br 168
(k 7 19 0x29c2fc6e8c919a1d25397a19aa98648b31ae4a8648cd15a2e46e9121ae3542b4e91ba1325e8528bd1864986497217a2e4a71c26385c8c30bd24c9f0a71862cc5f8c917a35ca90b31723246e8e91aa334b10ad0b13545b8c91c2334c50bf1ba334db0cb38c17e27ccb14238427cb90b93a42e4a51ae334628db33c768d1)
(br 195
(k 8 23 0x6a8ad12a1aa6f8bb16e2e42cc6a9ce1aa708638bd1766585898613e2ec5a8c533c354639d21622b4990c51763065ccbd17333c4c8679d2196618b321c2f42f4b51d22c46e97e1ce374db0812e25244a8c51662ecc90df16a718d11da0bf374538b91493a43b96517a324708d11c633c2dc6a95d18e658658d52ba7385e899186384688c51ce53c3d88f0c72b4718b71aa32d570e71aa3744f8bd2cc31c688cf17e4d8ed58c3545a8b91c636c6789513e3b4d7)
(k 8 24 0x17e6d82f4e933c598b717615a588610cf196538538bd18e2c4308b31762986686e94231c2dccb1ae196738639aa33c3091217633ce10cd1aa2946b8c717a36c2f4cf0c22ba11a5e8ad1923e92617631c558e119233cc51a213e31c6e8bf0cb334c30cb38c7686f8e70fa2dc35cb50df3245d8db0b10b724c6d8e7142668648e925418e7395a1b66e8738d51862946498a28e284648bb2fc31ccb0d719630c5d9720b3254e10cb1be71838cb7132234708cd1d2314cf0e71aa17633cb916a374568b127c13e6586597239c568b19aa2cc5545d9c21666285a9d2374bd1a23b575))))
(k 7 22 0x649ae2fc7086a85c8e92b46b8c91ce12a6e8e131c374598d72a429230c6b9263255d0cb1922fc598991d23846e97a1ba0ea5f8c31723245b8a51ae39cd907499628c6b94e17e1ce638a71aa5885b8b116739c648e13146685f8b718629c669b61967184a8bf0bf2dc2f4629462c42a4479d235c6d8cd33c688ed)))))))
(br 115
(br 111
(k 6 20 0x186106544518b32f4728a729224c5b8619ba3a451c6a8b914e394d31753343847499e19e34c9f1b617a3a47098e1862ee30cb307b2e42254919e2bc6389f3142742ace11ca334cb)
(br 99
(k 7 23 0x1461365b8b50b32c41544daea2ac2dc2d5513a42c4bb05896e3a4c30ad16e5082dc7496626c6e8cd0c91d2568bd0e92ac2c4bb0e930c5091616a718748e312630c6e8bd274324db0ad3142a23a4a78ab15a28d4b1b638ccb06593a13a748a109d2b4519520c90a95bc3e95a2dc768cb1d2698768ab0ad28e658519c63a4a486293e23c588418e90e92c4c30bd15a374c9304688e1)
(br 114
(k 6 14 0x688db19e30c2dcb310e244558a70c31b633c689461a2384618688a31925385b9221c2558b530436c6787710629c9d0c519a33cad0a7156192598c515a56c688688b50ad1fc629822742d4608b715a2cc990c12eccb)
(k 8 26 0x5b8a90af3a42e4cb15619e588ed18a28c718719861d2292548a716226c618e327458c7489d2f468851942668588d51c6172658c31c22d46e8bd142314bb0b714e1323b4ab099102628418b91421cc538933543344a8771162c4ad88130c748538aa89d14229ca4906264b38538ea2c45b8bb296244519c62d42e44789513e2a4628dd13a2f4e10c51c2568538b10a738c2c4b715e3b45e89f132648a885e97628c709ae18a3b44a8bb13a2ee2c62193e18a5385498635c6484896a658d130429c53d492b62ac658ad14f51c156659da15a5795111630c5b8cf07d1da5d85c8bb2cc3b49f03b48f29c28c3b4c138c5c85699e27c28cb33240af254bb182264448932b620432ca90bb2ccd50c11562b25685d96e1243b4a30c12c66a8cf1720ee27c599322a42b426cd51563697a344d30d31922b4db))))
(br 113
(br 107
(k 5 10 0xc91be3a4688689663542c46a97617e3245d92a1d25c8cf)
(br 98
(k 7 17 0x32c6c8c7126146196548b31762c4729a609d2dcdd0b11925cca108716e0d66c8dd08b182b997e12631c34ccb1b22ac31c6c89f284a50c91ba5a82ec9f1ca1ca558b109f3246a8ed2e40ee5f89f13a28453cd938434ccf1a21962a4c3)
(br 103
(k 6 17 0xaf05397e264768df10a55ca78d3186608e10af1d227c648cb2a431c5f8af1a6508d10db18e5a8578d31ba28cb1)
(k 8 23 0x15e698b916229612a554830a7186c182bcc359c488db304518d913e15e0d3354748b11ba36c618d11365283e88d16224451982364b70d31aa3963549f0b92641aa32c9f2842e4a51462cc30cb11ba2962a4b71b2344749be1a61ba304951323845b8d9162284bb05c9562ec598b10af142658dd1b214a608528b915e27cc33941426d8b91522ac4f8b1146374688891261966f8609a67682545b9861d46a85986a9722dc30cc1394588a314e2ec768dd1b236c6896a0bb1565ac618b996a28ce513e3b42d4b71ba16e374d93242dc324e50c9364578df17234437c6a8354a1304ae85b9ca2bcc31a64e86184c8e937c5184f8e536432c608db254508458c316e648649da1926e8608df1ca1326e8b1142324618e91b65286c8db2d47097e0a71422fcc10c953c2fcb90b93a46c8e10e913e548658e916e468d11660c319224ce916e2846d8d12d413e5c8e91a26f85c8b73b4c7))))
(br 111
(br 99
(k 7 20 0x2b4db2b61ba4489917a2845886d986162558669663b4324769570e6094668668aa5c82f4b932c688e10309b65ccb58a115630c598b117a32c5c8d10569b626458864a922cc618b917a2ac284cb1a22a8e15d417e334db1862845c8d10ed1b6658e10cb172384b322c33c6b8a116232c5c8c318a2ac598589aa3b46e8d11c24e8e9)
(br 106
(k 6 17 0x34c6d85f9c229c5285e9421b66686d93e19a558588d92bc15ea894f2b220ca38ac9663645f8e11ca1423649f2e413e628bf12636cc30c335c6e8d1)
(br 110
(k 5 10 0xb71663a433c518d913e6486b95615e2dc599861d230c668d92c4538d1)
(br 103
(k 6 14 0x29c34cb91d21926d8d10a915e658568b718a32c9b0db2643a4c306d9922a4619471722a25e8e51a2a78448d91722dc5494911e344a689b196708ba8c518626c5c8bd33419615ac589b15e27ce11ca344ab)
(br 92
(k 7 23 0xb129e2fc6c830cc50c32c45186b1b20b134c6197e284bd0c52943945896618a2fc358892a65743f8911462a45989f14a364cb0c31ca558a705fa9e2ac5e8c53b432ccd06299613a618a3112394768a732474851c4e9962cc568a714617a5f8e5132708d1)
(k 8 20 0x2f434ced19630c688588af3146b8e90708af2845885897e1bca38d11d22c2324c50c51923344d8d92ee56c658a11ae3a4c323c4f81ecbd0b1132628549b63a426c518cd1b6384688d30af32c748d72042c4334ed1b23845e85e9a63a4688c506895e2b4749ae15e3845e99627c7354c34c648bf1ae3b45886b9b21a6324ad16e15a2dce10589922bc548b717e3b46c8e51c22ea23c6299a56c3648136c7494a16e13656c508b717e2b45385b9da6485689f35c2fc5f4c530c30cb11a613e192578952b22b4588a518a2845b8ed1a6394db0cb142708e91a24e86c8ad13e17a6b8db1da394618e91622dc4c8618e9334689560bf2f46b8ed15214261835cbd32c6d80ca48aea1865099a1967286d9623a417e618911a626c578cd3142f4468b129cb3))))))
(br 109
(k 8 20 0x35c5f8e11922cc5786b8658853b4c10579da2fc6b8d514e28c588c91ba384a10af1ba1fcae8a115235c5995f18a1c25b8284af10635c284bb0d52cca989f146524499da1522dccb1a2668708b71962bc2bc519da344648e91aa4d87489914217e284ed15e2a4708dd0489822a44c8871363745098a344649a61d26c82bce11666181f44c9822ec708a70e13145b8d90cf1823146689d1363545b942182314538b315a19a5b99617632cb48b3126364af0c114a29c304b330ce5)
(br 107
(k 8 23 0x2e46a8b108b2d4e919626cc7176284688dd1c205a8a721431c4104908229c4197a2fce90bd324598d517608b33c4f9c232c508d13044c85d85d8ab2e4588990e13045985897a0d52ec709263443046a93617a61820ca11260ca4c8cf11e2accb3943944c8931ba1962c4538c71662e45a9d22fc3a49d1926c8124ed186374748e116a31c608728c31ba26c5a8e91c26c8a70588a513e23c5c9ca2ac638c117c1622b45c9ca3a45a8c7182be8608e51b2a887085f9ca5086e992354a30b915a32c598bd1d209533c528bd1aa608d11923b44e8d92bc1665387d1323745a8d11da6681962ac4087b3b4bd16239431c5c85c9b27485f9c234414e74982324d3)
(br 105
(k 8 27 0x112196628a115d1b22fc6394b11a176678bd12a17a32c8909314a33c9113e5686e8891562f4a30ab1762b42b4cf11a20c1ac678ab10e528568a327cc10c729a284528639822fc628b32a43044d8ad142588a98a12bced16e30c6a82dc2b4852aa678dd28e3542b4b31763645386c92a12a16e27ca384aac615a2e8578b71ad530ad2ca5d8d92f43646e9320bb27c27cbd152254538d929427ca33841762e4d50d529c3654d0b955c4285d95a2bc5f85394a27c304588bf1522bced0851722a45896515e678528b119e5b9d211e1da608a715e30ca38a518a3644c8b718e28c658b9324688e5)
(br 103
(k 8 22 0x658b51563e8394cb3242d46c90e1925786e94a1ca364c30a126c394618c1314304cd17219a2945e8c9136568a705c976274a389515a1b4549672b25543a8870a995a3044d84dac618a4c8409761323049309b1cc6199a09532c274ad3642846588f0c2214b195715e364830c512a3649f384638d10c11ca2e4558e10a310622c2e66597e2ac6e8e13642b26c89b3241825286493628cbb3b426c648a52a228cab8a91720a92fc4d895304324c70b70810af13a5e8bf1721449b13216e388409521362f45f8c9304cd0bf30c688638c329ce9)
(br 101
(k 8 26 0xbd2845f8cd0bd2642f4608cd0b52742ccd90a993a629861b2264af0568d92a623c5788919aa595617a2b4a5022446abe5945f94f2ee1ecb589d5242da44a8e10e4a84e8ab30c1c4a11533141dc8f3242d44485b8890ab5254b0f2364d53944f84f8bb14a29c314a31522bc4794d17a2fc3145f98209529c548bb18a1eccd1491765b84e942708c71a21862fc5d89f1722a42e4d90b91c2638a897a08f394af0b717e2f42dc9f07093a6385b9363445d85495e1a25999a09d13223c5e85714a24ce509d31c5345799a2e4b53a42ec142728c11b25788f2921fc4986c8c72e451828c5d93e3643d8872922845b8933841a2508d51724d86c87512231c72848982314ab0b71422545285c98e28c2a8e513e5f84e8e50b9354748bd1260e6508c52d4ed)
(br 99
(k 5 19 0x2ac0ad21c4f95f55c5c85aa9224c5f9d20e95243889b0d22746a99a2845e8599861da28cdd18a3446c8e1)
(br 118
(k 8 21 0x1d226c478a13345c8ab1ba3541562f42f45a992334439d253c4f8a51422e4628d5304728d11b215e0813a43a4c11362846a99a2ac2ace50b49926c8e10c93742bc6698a598304e903795a708578c914a628dd1a218231450858893274688a3334bb0a116252c4e8a30b12945e94f1ba2a4578e10d52a6284598dd16227cc112a3a4628d10d9156384e50c90c9166608358b33a4304a3126126398b4952274588d10c511e274bb1aa6696e0509662c4b71ca2ec708dd14a34426c5c8c50f62ccd50b91522ec708b11ba344e90b909d2cca98d51622d4518bb1ba1ec748e12b4bf)
(br 116
(k 7 23 0x374e50dd1ca578b914e2746c8d519a3442ac5e8e51362742f4e11621593944795313a2d4d9192344b70f60dd0d65b87b1365b4578991521666a87294e2c4608669c2344bf06c8fa17ac28b50d92dcaa86c94e1445495913220c598af10e0af394c90a527c688e10b314e6a8bf30c36430ce513a27c6085289b2962445784f9866a8ad0b53846884c8bd13e2946a99a3740af324b18ab186385531ca364b78a51ba344b70e10fe3046e8d12fcbb)
(k 8 27 0x3541aa6697a2dc6286e8c52ec4f8b3027c5d8792fc4d8a50c6564c517251c204a31ba2545cc578b91ba2546a85da925986e9561761ba6296e30c2ec598b72f44e9821aa2f45c87b11e264568ab0ad29cd9152708c90d50d52e41c26a9562c4384bd15e334538204e10b72e4608b1156628354b93646484f8b71925985c8bd0cd2cc6c8a705e9362644495314f2cc628b913a709861422f4a886d16a564669ba17d2dc2dcc51c23345285b9ba08927c5c8a10a3374649820c12dc528e1172478384931721b22e49b0691ec2dd612b22c46085c9766a97e728d1))))))))))))),
(br 110
(br 116
(k 6 15 0xcb3343149d28a2a45a9510d73642d49b14e2cc5585f8b307516a658ab1aa3345c8b73ac2c4578a91222d46c8b919a3142ccc914e728c3)
(br 114
(k 6 20 0x26c5896e18e678af1ae167304c295117a37c6b89518e162678b513e598679b215a2cc638c519e26ca89b617a7186f94a1be648548db2a62c44a94512e33c6c854857aa2648d70b70b61bcb68b91ae36c73982518eb)
(br 108
(k 7 20 0x37c56845996214648c70ad2f42fc658852aa35c538cd0912f464aa20cf5446b9521162fcab0ad17a528b501f4e332c5e8eb1262d45f8c71e4628558bf1622a437c569a22942acc91ae33ca68bd0bf19239c63946314670c50cf28c568e71d632c9d16110e32cd30ed1ce2c4c1)
(k 8 24 0x4e8a91c26388f0f218e28c254e10a30ab39c638b730621c58859166324688e13b4384d717e36c619822b45285e85e9825245b89316631c628e10cb09f2dc6a8c50b72d4e31b60ad1827685b9c618a6b8db54c182768b318e2f46d94230c21cb934c38c12a739622bc30c9f14635438cd30c52a46b8a70c3172678c70a115e2945499217210a50893344df0bf07531c4a9471261ac5989d0489265485b8e114a274891da15a304db0c118e2fc5b8cb1b653828c7f17e52c488c70a736c568539a22847682585f0fa244428d11aa4986894a5e8518bd2e42cc5a81fccb51c4b8bf1423546d8ed15228a2aa3f8a917e5e8b92c4eb0cb1c21c2688619621964f8cf15218a698c90e11be34c6b8a519e2fca31d638ccd))))
(br 118
(br 104
(k 6 15 0x1b217e2f4569020a333432ce554c2f43a4bf1622b45d93a15e394b905b99a524658bf1b62e4a51aa1b2244ab06515e17e528e10bf2e4478cd31c54c5c85c9ca4f82acaf14b09f28ce714a16e668c7304648e3)
(br 112
(k 6 13 0x3196e32c3942dcaf2243942bccd1ec1523156125c17e6688f1ca365530ad1d24e8334b71962d4a50a933c2ecab17213e33c13e478a51ca2154d1722d4c1)
(br 107
(k 6 15 0x1225e8c510a3242acb513a2ec2b4698c91d22acdf0db28c34ccd0a13942cc6f8e519a468669720b51765586529a584478cd172394b1)
(br 102
(k 7 18 0x15e1d23582bce917e5ac528a71223d874a9607b2bc4b94d1be5085b8e917e6483a5531530e92bd5b14917e5296129a6986396214e608a30e913a2dc3696f0c51ce27cbe85f304534b118e5d85f8e7162284578c11925c8e3)
(br 92
(k 5 13 0xc71c636c518e71561461566d8d519e31cc11622fc21ca594215e2f4749be3242cce5)
(br 87
(k 5 10 0x508cb36c6f8e90e931c6c8698d91d26486c8c73943a46c8e728e254d5)
(br 82
(k 6 13 0x6586c8d32ac2acc10ab2ec6a8678e71c65a86c8d33a411653c5d9a652c748e32b42ec608cb1c61a6628699ce17a364df1aa33ca10ad18a37c638b519e32c558d52fc1766f9b615a33ce5)
(br 115
(k 5 13 0x244659a628c2ac5188313e2dc5d88f1c63146a8c93042a4b1)
(k 8 20 0x32cad94f1026c8b11522ec6284399e31c364749be18a71833ccb1513a46f8db2d448810a6f8fa36c629691b2304399560d52ac718b316e2b46d8cf18a2f436c871120e319636cb519e1f43d92e1aa364748db1c61aa3e8e612233c608df1ca3643e91aa5833c6a8870d222c5a97e5082fc4590e1226f89f15619e5b8e914b2a2304729662ec3946a8608b715a6c8df0df27c730b70d92fc678c11ca37c37cbb1563a47d3245544b94d14f1b62b45e96618a284e31562aa51cc70b497d27c6d8ab1426086394d1822cca90599b624c748ad0ad1d2638570bd23c2f463a9218a718d21826485d85a87b5542f465aa615a598aa8c51b6608e30952aa3a4628598c52b458455a9216a2ac598c5182a98629c6b48568e918a2d42cc559961662ac4f98238d4b0ab17a27c628bb57c29e5698e398658e911e2f42f4c70b118a438730bb29a1446d88d3046c85d8d917a5086099218a568e51f4d3)))))))))
(br 116
(br 112
(k 5 15 0x1763545a8c505789d0f6354810da51c4a86a9523447199a27c588b9)
(br 102
(k 8 20 0x5c8e71c6284678c70d52b45d83a97e17a32caf0e715e1ce59c5e955172678bb17e38c9b14f16128a2bc3596f32c368cf1aa2b45e8bf1c6548558a911224c4a8ad29233c5d87f2da5284989b1ce38c658b914a6284d8ab176648628c71765a8354bb06a95e4a86d0ee2a4729a61a254c3986c94a1b22945f95618a5c8eb0af33c20cc709717e1a24486c89d1a62eca50a517e514ab18e18a274b90bb3242e4a993612a758758bb33dcf0cb0893144e84e97a2fc14a559a229e638cf192ba85c8bf14a1365e8c919cb7)
(br 108
(k 6 17 0x1361aa5d87d16215a698911a232c5b8e518a1d65e85a84e8eb2c4538b709f2ccd70a28d10ee5b8d529e34c728b5196314a515d0a5314ab1ce12a2b42f8a12aa21cc7)
(br 90
(k 7 20 0xe532c244c71b63246a8d7031d4919230c698db1ca2dc6d0c7284284d71ceb68638b314a35c188670e316e35c6d82cd573545887f1b44d0e50d31caa49571ae1c6428d51ce468a28e318e2cc6d8d31aa35c7393a1d634c638db1ae568618eb2f431c698db27c18e59852cc732c354e51ae18e354d317a36caf)
(k 8 24 0x12a469721922dc6593a2ac2c4c30c33545f8648648e355cad0b9314c714a18a18a24c6598e18a6d8658c71aa5386297e18e5b85697605b2b47394212a529a61422c46789d0ad2fc33d4514a1b66b8678d717e5cc6592e19e538648c707f284588bb35433c498a12dceb05f8d11963544d9d609b3ac8b0688bb514a890a2745b97a18a2b4a784b8cb294295590cb1bc0cb294c320c514658b729253c870c3196488628a552c2b48d1261962f44e8cf1666485d9422c4758a38d518a2c4a2936166354648bd2e4e509d0a532c32d470eb17e31ccf13611e628758c718a538ad0eb18e6a8538bf18636c718b7176294bd0831d6728e71ae54833ceb14e2dc508c31662b433cc70c739430c7588129224c5d8db1661ca538bd0e533c234b70b72744d9922a653c589961ca548649ae196558bf0b117e35cd31ce14211a648bb09728e6187299e1ca3acbd0b29d64d8b10c72a43949f03334c4e8bf354af)))))
(br 114
(br 108
(k 4 9 0xdb14a35c688cb1922dc678e7)
(br 100
(k 7 18 0x2cc6398233ca88811c22844e8578df19d2ec4a8a914a30c599a229239d4d0b323c3445289111a11a5f4b69ce54ca88398e70fa498498e721c2bc608cf2843449d09d30ccb04e99637c4086591e33cc519a3ac29c478bb3542ec4f8c31d624ca48c70c315e37ca30df2f4598951aa334b9)
(br 92
(k 7 15 0x2b26389b0a3186274e10bb0e730c7585d942384db19a09f14d2ccb70bb3843e8cd1d6136618a534436cb50e11666f86f85e986304708bb0b738c2ec8f3142b4498af10a28c3f83b982284668bd35c29a688e30fe38426cdb1be2bcd5)
(br 102
(k 6 21 0x2dc638c114e2bc508d70a12f452996314688b11aa33c4495309b38475865863a9e2b4578a913e59c32ca517a618e3)
(br 90
(k 6 22 0x534a296ea589b14a35c608bd1762c46f8e11aa2a420ccf0cb19e628db0549ce294678c11b6598658af13e2dc5689713a37c608db1c2314679863ac26c5b8c51aa36ce3)
(k 8 22 0xb30bd2c46082b4b13446581fccb18209f2f4d713a16c6785b8c119635c679a213a6282b26591a33c4495b18e274ad0b30b637c568e30a95cc53cd117a1c66286b93a0bd304628db1a2af8608cb17a38c6b89f1be31c32c9d1a23154b1e435c598a714b2f46789d1a24b82b4b30fa1964e89f1be31c6d8cf14e13a6286d8c526c37c314b71767185d9ae419861662a46b8bd16235454cd12bc3442ec4b88116e578db18635427c6187d1126086098a7082bcd11521526d8b11761362b4c519e0b32a4618a298a26c518bb16e344cb0c31962f4c139c758658db0cb20c6a8870db2b4378cf0d71962bcd108f19626c689ce1822f4569c63ac7094a19e2f46083988316e31c539a2136162738bd14e2bc6b97619e2f4528d732c1a26b8d529236c2c4e11cea986d86099e3444b86896239c708d528c2945d8ad1ae2c4539c61ae2ec588ad16e29c709263aca1))))))
(br 112
(br 109
(k 4 8 0xad1921566c8cb1862e45b8d3)
(br 104
(k 5 13 0xaf554cd06715a15e2c4730f62042ec8f0c933c6a8579722922ac9d37c628a5)
(br 84
(k 6 18 0x2fd4715635c579610cd1ae5b89d0d727c26c5d83a9613343497313e2741eccb09b254588758bb2fc4694f0eb38c6a99e12e1b232c4d99e19a1b2678df1ae4e8830b72ec2dceb1aa38cad0951962bc648b517e37ce7)
(k 8 23 0x2fc6985b3042fcdf1d61aa17e6985c9be2dc73916334172a98b70af19a34cad0ad0d737c5a8cd54435c5695630c7397615e2c46593a14d14623c6599a2e4579510952b46b84a9be0d33346f9aa2743acb129c17e3c8668fe16e4288b0cd164a889705b916334eb15e29e5d84a8cd30422c2b4cd1beb385786f9763ac284cd192304810b90cd2b49d0eb19a5887585b8bf16258c608af2b6668578cd22c3047592e15a4e8df1dc284334b70752bc59c6694a1826486f95a1724e8569aa15e3d85c96230c6d33c19a32ccf12e294758bb1a637c6b8d505399e5886b9821ae5a8e73641865b87397e53c4685f9a635c6c89d14e33c508608b53541a65b8b92943acad38c1362dc6599a2ec4595114628a2ec518d71962dc678678b7102669821c632c32d451ce6c98a13a1462bc7389d0c532c618df304538d30c50b135c5a8d31be39cd90d938c2346c8cf1ce2c46f8b52ec9f))))
(br 108
(k 8 32 0x6b85693e29408f1ae5f95738c568b31a2314528891165b8bb2b21aea286b8d125c50825ce331c2c4cb0529c6558718a117a2c45f9361c66d8c919a33c6a85e86299214ea48ad1a227c6d87195617531c598d7156528718d51ae2a4598bf26c2fc559620ad324cf37c15a5344a8c517e7196a1962d4598e329e3245e8a11b63445585e95a0651664e8712a61ae528cd15a2846d822cbf196678b52dc29cb10a8aaa6a9d60e318a6a8cb19235c568bd1b6698e7)
(br 106
(k 8 23 0x719a62ec3245d871986608a713e2c45f8af19e31c6b85e8af18e26c52cbb1ae38c5a8c516628412a5098614234c619b613a2bc6b8b52a42846d8bb15e4f85f8bd15e2845a8bb1a25882849517908b28e558d12c44688316a28e2c4544af2ca2cc629761624885093e5c85c8d10be59c3a8c517e18a4d85794235cc937c1c6698c33342ec6285d8b937c4085f9a236c2b66f9363241725d85c9b6204ad8bd152698698a92b434ccd0b319a509ce0a725429cc3009c952ec4995513a54ca688911e738599921d44882bcc92aa13a2bcbb0ab1d42bc638ab244d10419a25085099a2a26b8a38e7142588344af1ae30c6995311231c5895a1662ac9b0d72d4eb)
(br 104
(k 8 29 0x31c508bf1522bc6b8bb19a1622ec5182fcb92f42fc6b96f23cac85193a0c92bc538bf0bf275490cd31c31c9f0b126c6d86b9c615e67826cbf12235c31ccd17212a5dc6b86b8e657cad95e559be1c65281961ecab15254c3388915e6686d10a5acab949116244a585e94623c598a529a0cd2bcb714224c4e85585197e13e289691422dc578d717a609ce19e2fc738af0ee21c32433c6d97a2ac5d82bce72cc7185da9e19e294bf05f87f10e5ea8e29c29ccd0cd30ca30bb14b2f4558e3136106324bf37c142678e723c172578ab19a36c6195a1863246f8cf31ceb)
(br 117
(k 8 22 0x284738b318625c718d314e31c6d85d8c31c62fcdf0e733c33ca30509961c6618639be162738718df2b212a2fc5899628c4685f9ce678d71b65a828426c8716a2aa2b4c715529ccb15e19e6f86f87f16225c598ad136738739a60d32aa51ca889528c5aca719e2a4639b65e8578c316e29c5e8e705d9be2dc658a71362c4cf0a115e2b45b8cf0b731cdb05396e16e718b11766b97204295232c718a311a678ab16e1d4418c31a62e4738df0b735c2fcb30a50d72bc23ccf162564418b317a37cdb30417e2dc7399e35c658ad0b72ec618e33340ab2744a97e2e454c558b72cc274bd18e15615a738b91663046b8df36cc9)
(br 115
(k 8 20 0x2dc718b315e15e6d85986997a38ca30c32b434ca90bd2ec5f8569ae0bb2d4cb13a33c588c507711e27c578b115628c2e4599862b6678d30b90bb54c6285d9862a430c5d9625e8618b315633c699361565f8598bf152499be32438c5d8bf18a17638c1f4a91ae17662868cb11c64785d8de6585089511e244518bb29a5e86b93e1865b82855f0da24cb788f0a12f435ca911227cd30c52ac648af1be6082ce35c3e89f1225482ac9f2c4a5996196172498c11866284ea8e1824a86597633c7185889b1822ec678b913a38cbd0cf324cd)
(k 8 19 0xcb53c4e8a51462dc6198e2a45a89506593e1fc4794f28e29c5b8bf15735c529a616e32cb10d318616e528518db31c31cbd14e18667834ca50528d324c508813144e89116e0fa274cf1725f9821722ec628a713a2a46b95a718c906198a2a4578c71a62fc468ab0d310a314508af2c42e4558b11b65a8cf0b10b12fc61830cb10c32fc2fc629a62ccb90672845486197629c6782a8aa98659453c6510a2945a8c714233ce32f42845989b0a152cad854cad34c2f4a516a27c559ae15e274548ad89d2b4314d70d72f45d85289d29c3145d97e17e63852436d712b46287b1462045d99e176224214c517a29c6785093e5c86d8c71122fc294c51424d9926f830c678c51ae38cdf196274cd))))))))))),
(br 117
(br 115
(k 7 27 0x1670d650c2c8990fa568bf15e2a2514558a32f4a98932922244e8cf0a197a55c4e9663345d84e8bb35456c6a94e1510f22bc5f94615e4285191e59c4e8a514e25455949126688528569ae2f26a8bd14e1be418aa9665cc6498a1023449f0c918e27c6d8d117a5a8574cb116264a294d2862944b8539aa2d42ec6a8c537c569620bd14e6d8ad16e27c658bb19e314b9)
(br 109
(k 6 28 0x15e2fc3394b2aa21cbd29a50c5988f13214e1d4bb946294a28970e937c4f8689ba12e14a6895a17e3a4cf05695e1d2679720b92645f8dd2ba29c6f98e3b42b4cd0cf0a53346c8bf1da5b829caf19a12a29cbd14a588d7)
(br 103
(k 7 18 0x6f8b71c23444f85b9562a43a4668669c235c529821823a49304cab25344f8ab91a24c708a52e4554c707093a5d85c8c51d22ec4c8d72bc2bc518e911e534b10a29d23444f8c11765e85487497a2dc6b86094a1bcbf04b97a29c6b8b71be658ed)
(br 104
(k 6 15 0x15e19263828cc911a38cc50df2d46685797e2925384c8d93742fce907719229c5585397e2d4628cd10e5e8ed0bd14e37c7187198e324ab8749663b45f8638ed2bc9f06395a304a5)
(br 92
(k 5 13 0x38c708a713e2dc748d90b11b227cdd04e96e6586e96a1922f47199a15a638ed)
(br 91
(k 7 17 0xb33542746f99250c0bf325531da6684e96a14918e648df1c23b4524d715e19a658649aabb85989f374102708dd19a5345d837c6929e5ac5994d3245348d0a335c6a86b89338c5398a1da31c5d94a1832746484e8cd32c768d513e6c85d8d50d53146489518e27c37c629c61b2528719c23b4ad0c515e19a6c89f17624ce9)
(k 8 23 0xa716631cd50b135c35ca519a3242cce114938c7680cb21d551a631c4c8af3543d8d714a3246f85e8af1ae18e3d9c61be708ed2b42042bcc911a2c46989706855b192579aa31c5386a9ae38c2926b8e329414a354639a638c4997a1c6668b53145f8539432a22642b4a91c236476828c4195932ca48691262bc6c8a91da588b33742fc6b85f97a1165786e8d529c146578a797a594a688f0ee21c11ab08d33546e8cd3146c86c8a69aa29c6e8c92ec3545d8c128a36424cb51ae374668bf2cce90aa97a3345d8c729a2d4608b31be0fa2d46f88b15f29c418cb3542ccc90df3847687697e1963346b8ed224354668b53a42cc364b537434c648b51ba37c748d71c2364668ed2b431c6b8ed1be7193e16617a2cc6084f9926a8af1ae37429c2bcd50f22f4b184b9922b46b8cd31435c29cc12fc718df0d71be3547098e3b4ab)))))))
(br 115
(br 111
(k 6 13 0x284698cd09919a36cc305998a3546690229c18a598d32441ca3154b19a374528db32c354e11d21ba36c514558b330c708af16e2ec538cd1aa3a4b1)
(br 105
(k 7 23 0x4197a2cc6d8891c631ca98a715e3b4a308b1da264668c714e56876aae2142b4a519615e0ea2f428cb30cf2a220cc72b4488e31b629c4c943196648e91ca1531222ac648a13b45e8b31c63946d96a0972cc678a5196324d50568a32f4284cf0b32ec2f495292102538e30a329a354db1ca294b9)
(k 8 19 0x324618db2b4768891a20e317a36d6b1ba3b4a312627c324598a31c627438cbd0c92b4508ab98636cb70ad3142dcbb1c205da965a8c515a38ccb31c538568d11c63b4638891722d43242acd103395633ce91c6146618bb61c28c618550c71c6568b7196344430689562d45d8b727c2e46594e17a2c432cb914216e32cab0c51a22f4e91c61c631cc90ed1c661aea0ab3a40553444f9562d45c8b11c6658628cf2b42b42ac589963a4648ed055996538e31861da30c628d125c7905c9962b4618e319c63ac619251ca68a71da31c688e32bc2c4508b9186344748e3274cd0a486e9665b8599722845d8db1c230c3f8a510e16e1325e8bb1862fc6e8cf28c55859d430993342d4d1091274628db32ce5)))
(br 113
(br 101
(k 7 22 0x568d50e51aa364688c115a5786a8d9182345550d515ebe856ae62f46287b0a15a43946cabe0e627ca888b14623454945294364558c11a23143f92e12e2ec3b4c11565c8728df30c1aa6c99215e14e6c9ba13e1ca638af176324314c10a52e4d3)
(br 108
(k 6 11 0x558b315a35c728dd1be27c28c568df31c35c4f8d11565e85686493a2ac20ca512e192a28688ab29a2644796a27cb7)
(br 94
(k 5 13 0x28c549922bc5d8d51a230c2dc768d118633c6a86395e608d70c31ae3145c9ca15e708ab)
(br 87
(k 6 14 0x6a86f99e1a65c8e91c2394354b71b61ca6b8ad0e51422ac6f96a16a6885c8e51c26385b85b96a2ec2e4ed1d233c51867942384c1)
(k 8 22 0x1a23141fc2a4528ba534244b50e937c3449f1da6185a8db53c3946faaa27427c544c534c17636c72aba5c8548d319e274518b718a394dd0b71a6648699c20c3394ab1ae1ca2d429c678b71ca6085a8b731c354609a619e35c2d4c31662946988718e6f9261862945b85593a344344c706a9ca374a389f1d25c85198a172354638d118a16ea38ed14636cb50a33842d4c90628b71aa33cc11ae2ac354609a62b44f8dd0d51ba3a4df06b1822e46a94d1ae374e51a416e33c539821723046b9ca18227c438e51b635cc70c70c72dc6789f1da35c6e86e8b5394698c216e2c25a8a518e34cdf24c18e5a86399214e324324b718a2b46798216a30cdf0b3374314609a61a65586994618230ce50b735c2dce1215490c119e0c130c5294317628c7098e176768dd0c727c558324769822ec5a8790c728c6e8ab13e698e91b61a26b85d8c718a2d46e9ca16a1566a8dd15a344638e937ca1)))))
(br 111
(br 106
(k 6 15 0x17e2cc5d82ec851022741bc5f9266185d8a7126648558b3126698549470a92ec6d8bf1562442ecd31533254904a97e70862962162156698c92bc2fcd90c91ae3746d8c51ca384a1)
(br 103
(k 6 15 0xa51325544684e9c20e9335570d1374558748e134c3a4c90c918e538274ad1522ac698e11ca2ec0f26d96637474a9214e15a648b30a73445b8951ca51c748dd18a5784c89330c2ac618e51b6344cb)
(br 99
(k 6 12 0x9f0d132432c649ba0ce768568cd18a6d837419cd115a2857516a3b4ab0c91b6284c30bb17e3146e8cb16630c768cd5442fc688cb1b64e8e1)
(br 85
(k 6 15 0x16a394cb1b635c698ad149087364598d31526e8429c22dc74827c748dd2c4539772ce52c1962bd472fc374ad0b114e5a8d70bf2dcd10930b73646d8b317e0b5344508971263646d996196364588aa196618d31ae3a4cd)
(br 78
(k 6 16 0x186658539ba2cc6d8b715a1522cc528db3141b6579a21b22fca985f9b62d45b86d94e2b456c4086305e24c5c4a91b6628a58ad2d214ead8dd3445299216e1b2619ae384748d3)
(br 89
(k 6 13 0x708bb1da35c728709b636436c3997e3a4294588d90db284618a91a635c5f8e93342fc1dc4c89336c448a91622dc698dd15e3a4c5)
(br 110
(k 5 19 0xa31865c45a89f1b2264748d716e32432c578e93142dc930cb5247286c94e2a427c2d4cb16e688d3)
(k 8 17 0x1121a25885f9da364628449b618a2fc6d13e1dc56c324d12dc32c5f8b719a3446292e0c9344749761da384748d319a2fc6c8c55342dc5094d1862bc538669522d26c8ad0c9314162648cd0cd2fc5389f1691425b86d8cd2b4688c51cc314648d10c332c6b8399da3a55b51418a588e10a13242bc6b8e11925b8708d128e2dc6292e3a45344b85898a3a4c303dab62a45d83698a2dc3245b86498a3a47691235c314688cb1c23346b8d325c56aa60a930c29cc91a23343a46896e1da162628cb1b229c6b8e91c23446692e2b5452043846d8cd1922fc748c50d70d11da588c91863a55b089176368628c90c52ec5a85f8ed18a344709623a43b45a8d930d4d0bf18a1422c4769923a43643a466962618668b118635c688e956c9723c13e588e11ae2fc5687096e1ae628568b717e204539b6176324324cd16a2a46586d97e15236c3d87f12e1dc368812b635cc5194a5))))))))
(br 109
(k 7 21 0xed3a43a4d51c23246e85598a6989d14a2b45b82f4b70f652ca285b8ee16ea694915e2844882348f18a5146789714a35c5094624c56829a2bced2dc568a909d12e518933843b49f1966685e85e9c26c8c717706696e5885b8d20692dc992ca234384508d71b2314284bd28c31c9f12614a35cd505e99a2bc549961461462a45eac2294638b330ce5)
(br 107
(k 8 24 0x12631ccb14a28caa9423746789f18614a2f44f8a11ba33c6a98217aa58911562cc3044f8bd1266c8508ab1ba33cb1394304528b11562dc569a234c304304bf14e294678ad1a231415ab68a714a374a48d91265d827c832da33c5389d126524af0bb19e5b8ab384166568c31c20b51462bc56aa6658d10bb16a508cd16e76834c9714611e5a85381d85128e514bd17e19e2f4af09f284c105397a50c27ca1146182374b11661a64e8932922dcd90d32ace9)
(br 105
(k 8 28 0x12e2cc648b113e284528c311237414a5688919255c5399e1422d42f4509521dc538d92e22254d0ad0bb33c5f8cd16a324448b10a130c3649f0ee388568571ba284284c319e4284498e18e1bc4f8dd0ee28c449321ba4385e89f0bd33c33caa94213e438dd3041b21925e95a5ac19ea694219e438609ba142aa8648b31823355705d8f21ac66887524618609464782845894a29c6788918e1dc439261922c4ab15e0bd2843785a82b95a498ab15f27c51996768d503f9aa2fc2b49f0ad292678354bf21c3549307b19e27c53899112578599ba15a29a514a512e50cb29470ee5086a9467085a85484f96a304568971567685a8bb15a2ac24ca9182668b90c128a25c569621625f8a48b9112176538af1622fcd50ab14e14e6a8b93140ae768d515e153354a295a15a5885692e1825399e748e5)
(br 103
(k 7 24 0x6189714e32c5f89911e2ac6285d8af28e2c44f8710af2b4e10b715e648648bf28c3a45d8e1156354519da608609a2374374608e131c16f524ac9c25f4b89672f21c26485b97e2a6528a494e2c41c2568bb0a1324608630da3145faca1322dd5b0a7192524a918e1325e83e9462be4f8b3186668608e91620ab95eac9a22cc6686598a152162508d137409e27cc11662ec588dd2fc156294cb30ce5)
(br 101
(k 8 23 0x5c8c323c5f83a4d92dc588bb15a1b26885e8d927c2dcc514e1b213a628b915a344af18231c518d50930cd2dcaa88701e4b7274a68972d431c950b7314284ab1123046c8509521562c224ca917e2f4aa8235552d4e90af344518a51550499422ac43a9656c418b72c616e6c9aa05e8ca2dc51a8a10e2a46893a2aa5584685493a334274bd1ec53c5e98217e5298672828a5c88f2b2172294ab1626c8a11820a5304e505c9b25f8a317630c2546c94917230c7496a1823645c8b71461b22e4d52bced0d90e92745a8c51a252c518c118e6e8c9)
(br 99
(k 6 18 0x102344e5106534628b519a2945e8d917e30c6a8970569b25142b4d51ca334364830b92fc394ab0bf344344bb0d130c334b53b4648e1)
(br 118
(k 8 21 0x558dd16a20c4f9550e917a2a4b894d2b22344f99229c518d11aa091354e51b21421c212e408a11827489f0c13445c99a04b9b2648e91aa2bc6e8568e9064aaa6c8489c210e6a982182728608e914221c4088d0bd25c5299a598544a12ae2ac5986c9ba324688af1523841b26a9ca33419c708dd1a229ca28973a45a97e0b3384508c914d047a9a7085398229a39864ad2344324b10e1294cd0c92ac6e8d50cd16207958cab1261425f8588a13241cc214ab29c2949f1466c86c8bf0e13346a8d1394354ad2dc16e2cc5199a618668708385772dc4f8ad304528bf0e11452dc4f8cd16a2fc649b2394304d1186374bb)
(br 116
(k 7 25 0x2ad493146e8a10e52bca28a71461565489716238425c7297a19a4e84e9aa1422f4d10bf17a0e52bcc51622842d4d11c23246e96e0c509117e2bc3081d4648952e2515492d4930308c51920f248a925b99a2c4688970d1274518e11ba17e22c5784b8af3844f8c916a344c11321562fc6e9ca3542e4669b259857825ce516a6a85c9b22843444c85bada16e708a116a668dd0cd15e304c92ec2f47284f8b50bd3946e8b13645b8609422fcc3)
(k 8 27 0x568c53345e86697627c5982ecaf0c52cc2ec9f13a3746689514a1ba5b8c30bb2f4c10bf2a4e10498772ca2f4e13543544f8ab17a2dc5f8a7364384d108d016c5c9471665b94b264d10bb384508a916a28c384a70dd0b7284c50bb0ee2d45396518a1ba2d493142588a517a3643f8608c517a3443845e972182528708d128a5645293a618598d13345745e8e114e2d4d50cd186374628a5162558708a31611726885d9aa2a46c8dd166578628534c12c46186c94629450831459982334619562f42cc304e119a2f46182f5951222acd92dc384b18b904f9c2608b18fa20c458af8b91426c8b517629cd52fce5))))))))))))),
(br 114
(br 108
(k 7 26 0x872dc6aaaa2cc6294b03f9966186199e2fc6e8e70db0b52dc618bf1ce375410e319e30cc90c31b63544f8c515a38c6e8bf19e39c890bf1865e836cb52e61cca588317e39c6e8e20b725c354bf19213632c5298616a678dd1ce40830c7397e2ccb90c91ba33c738bf0b32e44d8bd1aa488a19ae1aa2dc748db19e39c5c8d72842da5f8b319e35c7396214a374508b91ce6885c8c91662b45e94d11e354e10b514a2ac5f8c917a2e4ed)
(br 116
(k 7 16 0x688cd19233c518bf03f8bf57c3346a94f26c33d430c9345650bf314344334cf1d638c2e4c717e15a31c5c8669663445d8bf1dc31c7198aab8a18cf2962c4b70bf2a4324b505296a12e5b8eb08d32431ccd0b531453c528c92ac5f85287b19a3aca932c2fc658b718e374668891aa11a6494219a2fc6a8c50b5294758b90bb324bd)
(br 110
(k 5 11 0x19e31c558519b62d4628b29c61be6885194a156648eb)
(br 90
(k 7 21 0x33d531623447089b1d636c2ac5089f1da29432ce7162344678eb1c236c630cb1a22fc588eb1b627c8309903e9966a8cf0d5344588e11b63ac930db1be5c852c5b8a512e658cf172384759861a21a230c678a7156658ed17218620cac8ab3145e99209339c39c991865043e89513e2ac39ccf1ae26c5f8bb172344708db1d65981866fa922e45d8bd1aa284568c519236ce3)
(br 84
(k 7 20 0xe1166132618d128233c6b8b911a2ac588c917e2f4508598cf1ae2fc558b11b638433cc91a21865c85594208130c5e9c66f8a78678bf2ac26ca1166334a686f94a1dc6888f0cf1566485d4b3132316ad8a539c30ca70cd36c1ecbd1d6658a68db16229c3795529617c5e8871c63b45c8a117e33c7596e14e27c718b71d635cd5)
(br 113
(k 5 11 0x1be508b11d630c3e86a9922ae28cc50bf1be5c86b949142314ad0ab1be354a5)
(k 8 22 0x6b8618bd2923b46a8619ae39d4312626c5286a86798639c5286194e1ce19a5b8a50ad14a33cc350c30d530ad14a4485297e19a354488ed19e292334bf112509961362fc618a528c186354678bf1aea58bb0b7186668c52ac33c6b815a4886f98625ccb17e33c7394152c5d89b2cc2b425cad94d314244ab14a2822645997a1766b8638b718a54c568b3112669b60a330c5d8ab16635c6d8a51422f46a8cd384758768ad16e3346f8a08991be6d85d9c2156384a31d6588598c32ee5b4b195914a334334cb058936508659ce3acd104798a1666d8cd1263ac37cd1042946708689da1463845b98e0ad30c738db2ec1712dcbd1a2162708ed26c15a6189f0fe18e5dc589462f4509ae1ce384668d71a23a86b8c31d636ca50a31ae2ecbf2e432c4f85d94e31c708df14a1c2558ed0a51566786f8a711a314bf0df18a3b453869196618769623347586f8b11c23ac27cbb2e4c9)))))))
(br 118
(br 112
(k 6 16 0xa28ab1462c46b8658bd2cc5a8c31760772ec4b85599628c2f4b316a608648d71b62c45e8b51862ac8715e10a2ecb69792aa28423c52ac2304a389529236c518c3334364a7)
(br 102
(k 8 23 0x224718d312a354a681ecd51a2618448b31aa6d8538bf16256c4b89b1a234c5d8b32841122fca32aa254548a119238c69a861a628458ca7166344c104b95252ca185e912264618c90a9304598bf2dc2dcd905095e52c35857969234a28971462a4234bf14d2944c8c917a304324bb1a631c5c4b73a42cc28c748f61d24d854ad62865d87492e176528a696236c3a4a11c6498748329b653c31c5f8af50c508b11825c8588b90c92dc2dc611021126d85b97614634c5da8628549)
(br 108
(k 7 19 0xad04389532cb509b16e33c58959106234a1156292514284bf0509266785f956254c90cf2a20e219e50881196126ad8b11a25f8951f432419e5f8d121c32cb71660b12fc4b85f99e3444a8fab986792216e32451ccb16656c3e8cf52c6e8d31ce1962c45e8d11ce1965b8d316652833ccb16237c738b314a2f4b9)
(k 8 22 0x15a2f428e61ca694b16a20cc32c42b4b915633c50c569ba3542946a99628624c35cb11562fc428d515e2b4679d21962ac4a8a32962ec37891172196738c31ba534569a21ce354748b12e2374688d72a4c71921622ac354a909114228e6a8ad18e718569b6152598488db142658e90589562d45789715231c6b8991d25e8588234cb2862c4bf1470bd52cc316628c748ad2e40612b5510b714e2e4a1102244589591d2649be34c3546d8cf0db1623a4970a211e468872aa1963449b0ad1b63a46596a16e344679421426e8d30a71a238c698438319462645888932c2c4ad39c32c738a519e3a46d9721c6156678dd1d22f46999237cc1))))
(br 116
(br 108
(k 6 18 0x31426ccd28a19a598bd1b619a6a8a30b316a2c45c9ae34c738334eb14a504ac8971722d4504bd08116aa28658bd2ac334a91a62962f4d716239cb70d31662dca1)
(br 99
(k 8 22 0x628629961965b953334ab86297e34c708334cb2a418a55943296384af16217e608a78b31062bccf0cd16234c709421520812dca895f0b722c5787f0fa588e119a0af52cc539c3845b9920832e42e4659422a43165887d1421bce70cb1666685785999a558c1159156628e10c396e384c91a6a38ab8af1ce2844a8b119234cad0a795e1f4508a919234c709aa182234458711a66b8478b11aa284419551b634c7085097229e5bc7387391e34c5c9963246b82962c45b196e18910418b30f6ae84196254c284e328e32db71c234ce78162ae8a11126b4658950ac368591c6c08db2bcb5)
(k 8 29 0xbf28a4089b1aaad84f96e0e72045f98a13e314590ab0c532c770c525415e5d8cb17eae8b985d996286578e751c0bf2ac32ca51ba628628b213e3189b075254b095959413e5794754c4181472049b146102568711722dcb289f0af20d411322945f99e38c32c2fccf2a42ec5f94209f1962acc52f62844b86113618a5d4b72cc0cf15228caea8238ca78bf26c2acb71422be2dc2dcaf2ec2bce113217e53c529965e85f8e31962844a8ad1ce6899a22c5a81a24b8b33341b6628cd2ca5f8b517a28427c5d9ce0fe36cdd19216a1b4468b113e12e6d8b335c1bc548bf14a2e4468519ae2be648a08870ae2fca113e679821ae51ca996b1325744a8a197619636c6496e1722ec254b10bf3042e4b733c33c6b95215e6a85f8852945a86a8bb17e3343f8db16e59826d4115e27c5f8db19232c6a8b52f42fc6795514a2cc6a94716a254d10b305f081324449531ba578cd0af19a5b98a758d3)))
(br 112
(br 102
(k 7 18 0x71982314508618bb2b425c689491765745599615a3f8dd0a917630c718688db2ea294629962f4af03b8e33044a9470ce2646e8a118a1361742bc81176324ad14a678124db1a630ca38bb18a38ca305d85d95e568eb18628c6d8d317aaa830c44965254254cf0d91dc2b4a90a92bc5e8bb1d634c7194e10238c264cf1d636c6985198615a588569522ac5e90e0a98632f66194e2a42f4cb1c634cd5)
(k 8 24 0x1dc284b39b20ad365552c61b23a8791061b2648b10b38a92a210ea28a732c458588c9305470c13ac698608cb2ec34c6c8b11565782e4619b22ec10a6095a34cd70cb0af2b46d8d91a21465c85392a1a2588d71a62b62b45c8eb29a649be0b13ac699ba13e18235ca90cf37c689ce11e35c4f8db11238c688b314e374224cb065952738518c91ae36c588d337ca50df1ae324508c31ba3445d8d31b65a8608eb1a62144d8e30758d327c498ab32c688a117239c2844a85c9b22ac688d337c37caf1b65e8364719462cc6596f2c655c4b8b50b32b4578bb0813ac35c2ec9f1ce38c758be99613e598dd0ad33cc10d936c688bd31411e2f4608a90b32ac5392a24434d4b0c318a1d6659511162a4558e31ce37c9f010e4baaa6586f1ba5344789b282344538b515630c738629d634cad1ae1a22ac6b8d32c4d5))
(br 110
(k 8 28 0x18a658c70a72ac679221be3145a8c72a621c668e72646d837cc338c698678e71c634ca90df15a32cd905999e31c698c30d22843a89b28239c34ce31ae5c81d451cc313212a7388712e12a558a51461965989f2aa6f86f9722dc38ccd05198637d450df2d4548db1ae3546796219e364618a30df1864f8364df196458cd06f8ad15ea08a331ca386c9522ac6d8951c6648738a9162354558db11a3246f9821be18e678e31ce2946d86f82254129a5a8ad32c698c30b91ce38c618c71b65382d4df1622a44c87711a29430ce313e324ab166688538af12a32c4d94314a14e6681ac9f2dc34ca905b99a2945249f2cc254ab0c136c0955547f15e2d44689713e37c294c31b614a598a92c4eb)
(br 108
(k 8 30 0x3242ee57cb711619c3b8972ca5143e97e15a3042c4bf2d4a38a513e16e324d50b88e21ec608b51422acc50a307b065504388b12dca4889142254d70a51ae539c6344598cb18633c5c8678cb0ad18a32cc911a1a232c628b3514314688db0972dc2c6aa9572ac5982582acb721cb294510a1dc5389709753c2f86daae5345347d0b726c6a8a698a2cd4b2fc3145594217a2fc12c4f96628c32c8d095284558cf30c284a389f18a30ca69ae16e3142dc9f1aa36c648a71772cc658ab29e2345894a17e28c588b31963144182887133c2c4d11425c9be1c63246194717a35c628cf14e2f2314314c916b18a6b8a914315a478b314227c618618ea36c35ccf1725b88d0cd13e54caf8972aa29c5c8bf16a254a78c319e51c6499617e27c830d71c636c688b917a52860c2b48732c4789b2922f4af94d0fa51c4f8b312a2846186198a264d53ac698e7)
(br 106
(k 8 23 0x5b8c32b4a98a12a227c4585b95212a22c4f9ae1562bc4f8c316e5985797a152176318c90649022f44a95e30c5998a166528478aa9861dc2922f840942544af0fe224599a21060c317cbb0c31524f88b0af166a885d96e16632c5e99a539d631c698db0af1ae2f45f8a70eb2a217a5588b18e688688952c42ac508c536c2fca50c527c1d6a4953142142588c515229c6d96634cdf0a49821a44c8791122a43045e8c51be2646b8ad15e2dceb1420a7152758c532c6d8d30eb15e2eca285f9be34cb30af182689ce0c30af17aa39be3145b82f99215e4f8bb15a34ce3)
(br 104
(k 8 21 0x19e1c6608b91662ac618af17e2a4658bb02c4bf32cab8bd0bd52c4694f0e60bd2ac910c7065b16558cf1c65a826cab28433c498832be52c3995b0f6224c90ab0b52c4678e314232433cc50a129c154bd0b11565f95e0a32f45a88308b326648cf0952c4b937c31ca50e33346986d8ab1821c62e44f8578c516a59ca88751166489b08536cdf0db23c6185e8c115a4c82bc5e9be2ec6099e1be2f46097e0a73045e8bf15a668668bf15e50cb30bf294eb08116a2fc608698cd1722d460aae09f304510c70a3304a514914a33ca789b2ae29ca08b31d428c6089350c0925a8b91461825286094e2cc6799618234cbd0eb1a6468598cd2c4e7)
(br 117
(br 102
(k 7 15 0xcf17a1963f94f14a1762865e93219638c6d8cf17e2cc630cb0ab3056d0d717e39cae88f0bb2b46593618246860833cc126c478992ba1fc6f0c119e35c718b3196538678e330c56c4f86596628e2ccb69b617e678539865b829e3194d2cc2dcd712e166478950b329c35ccf1ce2ea6184094a38cc5)
(k 8 28 0x538d716639c12a2fccf166658db0599be03aaa2458a916619437c9516a534509550872fc51c5499e1ce37c9f15e6585a9c617e6d8d31ae5886f8db17634ca50cf0991526585f9420df33ce31661be7389f15634c6d97a19638c5b8db15234cad0df0b11be2f45a9962bc5b86f94e2ec27ce31b634c0ee36c678792dc418a535cb90ac8b32c45688914a2645c94916e38c39ca718634c6f855ca989f2fc32d830a197e37c4d8952aec88e315335c5c94914224ccf15616e2845f8ad1be6d8678e31b65e98203c8e324c348b919e5b8a515e30c7382dc6794d18623c4aab635cdf0408f25986b94e1be21caa94b12a2ecbd1a6628568c514a0b12e4629be18a2bc588db35c26c6f8b72fcc9))
(br 115
(k 8 22 0x499961965d8bf0e62cc5889f19e50c518991ae1666f8db1a617e16a658a70c727c32cbb132284698d706593e30c5685698e38cb11be6082dcc70bb2aa5144f8b72a651c519822ce6f8bf14e18e30d4105d969304d716636c6997a0cb2cc5e8c11c633c6d8d32e415aaa87914235c6794113636ca282a4cb1553045098e09331c6d96a2e4618b30504b336c5c8569862fc24ca51426f86f95e23437cbd14e6285d8608b72f45489928256c498569622e44d8811c634c3145d8a909930434c612d215a3d8308b131c618a732c31c698cb1822e44f8e328ccd)
(br 105
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 111
(k 8 23 0x6583c966152b394f11a2bc1025989b2d4518b3942618c70cb33c528b10b32fc2c45a96e35c55831c4886f0f65c8931625542fc51c951062645545f8712b231c41972204c30bf2dc0e362c2b986508718a52ac548a496629c2ac2ad4b0a154cad94312e2ccd70e333c2c25c8b331425c508619621625f8a90cf1425a85a8a11865582e561294cb2f42845f9b618a30cad0628a316a2c45ea9a17c6b8bf15a15e2fc36c508af1266285696227c27c629962f46b92e1b6638af9592a656ca0813c812b4cf0c30a1196628bd19e5c8678a29522fc348d72a21b65695b1422dc408a31162f4638b912227ca70628af1962849b0ae1ec3b89f0da09f6acad88128c6d8bd19e4482a2a48bd1526587b1365845894114e36c36cbf0b112e5c8d7294c9)
(k 6 15 0x16a638c50c728c508af0c91422bc2e4db1762ac4c8932b45885b9412862bc458a30c728431ca91562c44a97a15a2fc6d85b8b918a2b4c714218e6186197a147324b48a11462b422cbf18667982718cb)))))))))))))),
(br 117
(br 115
(k 7 16 0x6d90a2344a9471522749f829d471962dc599531926a8a10bd3441265d8b711e33ccd03c94e35c508bf11e12a535490cd344344bd1462bcc10d717e28c5989b1b624c36c599922a4b509b1be0cd26c6494929ea88a90cf23c51c6f92a2cc37c5e8cf1b6538609ae1b65086f96a5885b8df19630436c659522d4b9)
(br 107
(k 7 20 0x52c22d4736c22ccf0b91d4a495f0fa3a4302579411562fc598932742dc558b317e2bd3f0e92841d232c4792a26cb10e318e3a4658b72142dc698df3242e45b885142234d90c91822dc589aa19e61c2d85513a4fc2dcd92a222c5096a162568ed)
(br 103
(k 6 18 0x588e113a2a4196a39b255c1fce91a210a6086094e1d2468a30e913a51c70895146304418e353c1d25c9be08d3a45f8a70a71466581f8cb26c5485398234cbd0bf0c129c618e333437c608b91b65a8ed)
(br 102
(k 7 17 0x8537436c558bf2d45356d07557432c7f12a3543541d4cb11e2ea5a8c357c1d41bc8513230c5a8d51a22544491a1650ad36cbaa9a0cab687d1a22545a95526c224618b52820f20feae8bf2c65e8569b62ec6882655f1662fc618d14fc58a8a1a2354618dd1625382e4d90bf2b61b274a7e29c6d8659490e913f32c3a42e8d517e318c2126618749b228e6d8a7146374b32dc768e3)
(br 99
(k 7 17 0x2b4a38bd1c234437cb106195a284658e10dd15a5c86597a17a2b4d50d51965885c8bd0dd15a6a8c90ab1aa3256d1c61925b8e10b930c37cd1155750c91621966a8dd0e91aa51c5c8cb2b47085697e38c324568a12ac1c26597a4586f8a70fa2ac2e4bd0388b92f4e31862d4748db0a117a6e85085095a5244d94114e15a659aa1be688e154417e508dd19632432cbd14e6986a8e918636c718c91a2384af)
(br 90
(k 5 12 0x37c748dd1863643a4569aa166648b11b61b23446d97e1be5c8ed)
(br 95
(k 6 14 0x718719b230c708d31a226c2a4588389b234c6497a0db1a69f8e128e304648b312a38cb70b71823a4a70d11522c4a88a316e6e8ed)
(br 118
(k 1 0 0x0)
(br 110
(k 6 16 0xab1d237c264af162274448db06895a698d91aa07f1be588a71462442c45397a59428c890b31d24e8a995e2b46c99614e27e6c8b330c29cb7)
(k 8 25 0x182688e91722842dc718d11b21a65e8b12b41c65b88517438c2e4508e92f4a68911123285e8e119221c6d06597a36c750bd1b236ca98a75dc5245e88712eb78688c910a5746d8b70da53567030e688d32f46d8e90ad38c658b32bc36abe0d11b63a46595e5343a88f1023e834c6c97a17ab28b723419234c6597a53438c5e8ea0e12f55516ea786c8c91b659cab8b114e345450af1c22dc07d172244698c259cbd3449501acaf1c62ec598c11a63247097a17a658b71b6534a2a8e0d91c62c4ad0ad21430d4d0b76142f5650cb29c2f4950cb14e36c68a9e196a38608b75549d0ad1b236c6885b8d151461a7e0b72b4a082b4cb27e564a088f1365488704996e508950a92f474854986324608ab0bd2bc32cb10b72ec3645e8a11322241f4bb13a3a45894d16e5985e8bb1122965b8c31d2539aa0ad36c548a71c62c42c45c996384748ab09514e1d4bb16e15a618d50d52ccdf))))))))))
(br 115
(br 111
(k 5 10 0xcb16629c6e8db19a34c2940ccb919a2d4cf0b916622c508e93140d2588db1c23a4c7)
(br 105
(k 7 18 0x294638bb136264658559d23b46782655b29a2ac7199a2cc32c32ca719e50c4c8ed3242dc5d85b98e504344a315626cbd05655d0c228cbd03b97a50d6715217aa982e8bd31c5d85d99a14a254932920a551ca7049a8e524668bd1b428c539da608e5)
(br 89
(k 5 10 0x10a1c25185193a0d1394af0e524436cbb2c62d4408a1)
(k 8 23 0x499922ec2c8691c61ba192718e128c558a783087d2dc6289d1c62fc16e5896a384e90e32a42dcab8cf16a38c688e117621c9b0b70d156c708e91ec4fc5494f1623a4708dd32cc714e1aa3b4a481a97224c748bd28e29c51cbf29a23c518749ae0f22ac2fca30a5254174244bf13a7486b95e688274bb0e92246b94d11e2545e9c214e28cc904c8a71a22e8518a710e1765893a12a2c54d0d71762c4c50d710e5285dc4394625c5d9da10e5f8c932cc10c708128cac82865195e1365b9a23546782045c99e53c6a8bd3a428cc11591022c46084b28e558608ab29c50c748931362c4508a3172374bb059c792ea304a39712ac3f8a32922e45b8608431ba18c418d52825885b8b131c0ea5492615224ca70c12ec2e45dc9f95227e1198b14912c53d430b926cc532c7199a36c0bf3046388d524708bb13250ca894115e36c4586d85c9ba384689461ba384668db14e5b82e4b71423846d93633ce5))))
(br 113
(br 105
(k 6 13 0x19618a768951ae39415e688a537c5f86598e196648a919e1562a4678af0cf2c4708d10d11c2638e5192518254d707d2c42c44c9b2374548c918e394b7)
(k 8 27 0x5e8ab102524a0943374294cb1622cc5d8970a35146a8d709309d14a0f25889618a3d89715a5b8a1056aee13a21caf8bd15a3a8af98a35c2f4588db2dc374a72fcd919e2bc2b4429752d6584ab94d15217e658b71460a12b4274b714a648508853a435cd91c217e2eaa08b91ae384c50e11b25d815a4d94261c4e9512be294458569722bc6b8518a19965f8c31c25e98e0b717232471302172a086498631c1726a85c96ea583245c8c318e3597b2b6a885f94b1b256c810d50c32dc9114e1ba3246b8f60c528c6b8c317e4585b8b936c21427e3797a5d83148311a2946b8dd26c25c638c30d535c6e95e1723145d8991d25085c86394235cad06297e29c648d51662bc5d8c32ace50ab1422bcaf94110625c4689b0b13446c9431aa2a4374bb2922dc344d71d22b45987499e1062a421ca112a3b45b8a59ba3a4c30c331c142618e513a234a78dd0bb35452cd11622b4638e92e42e4638e9294df))
(br 111
(br 103
(k 6 22 0x19a6d84d95e568a316a22c558e518a136618539a635450cb30a72a429cd90578579b6568c911651c4a9c21b65d8324af34429c6a8bb19223c528b32e42a470864a7e2ac4a947136152688d91863142da2c972658e9)
(br 106
(k 6 10 0xdd17219a5984d9421726c85d8669666d86285095e2cc5d85d97236c3b4cd30c2e45088918e2a4a48db176558e1)
(br 99
(k 7 15 0x2ac658dd18636c748e10ab1860a12e4c91961966d85898a196688e90a535c70aea11e126648c51ae30c748e127415a648db17232c668c51d218a344749ae3848b0d119235c6d8b9196314748e14fc13615a6b8dd3245c8b11b6314658cd1d238551)
(br 89
(k 6 19 0x34c34ca129624c578992862d45d8e50bb3b4628579721da6c8e90589a62b44689d16a364e10ed14a2ac6e8b51d26b8558a799a3b4628dd1ae6586d8c51961965c8a11d2364c3)
(br 92
(k 5 10 0x2c4374ab0af3445b8c51760b7344535571426485585d9922aa688648ca658564cb0e53245d8dd1da618e9)
(k 8 21 0x186186628569923a4668b70cd1da3845ba8a16ea98568db1ca3444e8cb0c91d258870976364628578cd1da2dc748e119630c688c525c5aad218a3346491e29c2bc36c890c92923b4c51ae384698658c5334314d114e11218a508e12ec5a8588a11a23846c8a919a2d4628f63a4618588c519a30c6b8e11d2344975341c2658589a23946c8d716a2dc698c50a915a2dc32cdb1ae2c46884e9c24b8e90b118a2dc749120f6314384b123c384578a31622544d9471ae3946c8c516e3a4698c31b53f0af0c9344658a70cd18a16e314c91b258857a86524748c30e92d4dd05895e50ca586599a364548a115a196708539b61a25d8e50d937410e659da15e5a8e91ae1ba619561423845789d28e3946c8ed16a374698b70ed2ec6b8588a132c7486e82845daa225c5689b11e648ed19a192518d70a33645b8e9314a5))))))
(br 109
(k 7 21 0x568dd0d31c226c4694f15a1a65f8a714a2bc6e8508bf11a2bcb73a428428466a8223c30cad09b1425284d9ba384284498d9152538608b7176599ca1d2294708d9141394688cd33c08b234e913a294af87d1aa5044c94314e26c648dd1c219e304618a7394688b735c16e16e578d51461bc41893292668534cd1aaa589915615e2cc5585597220c52852ab2608a70b31d2304539a62b4ed)
(br 107
(k 8 26 0x364658ad17e2dc4d8af0b115e3642644493f1b26298270822ce129c558c702743f893354588b931c4b8a31360bd29cae98f29e5bc5157d0bd1bc1285eab24fc2f46794a1061bc2f44e8baa088117e28c578b13044c82947f08b11c4e84e8e228a504bd0bd26c27e504bd07f186528811442825e89d094284528b916a2748d0a113a2825e8b96142f4a08775642d45993207f295550b514a29d43126524d90b513a2bc688952dce91da15650c4897b2963447084486197216a708a31562ccad13635429c5c89515a564688e11462ccc105298236470942728688d916a3045694717a314648588d138454c4b945112112478628b50cb2f4478a7116324ab3b4304b70bd1c26e856966394d3)
(br 105
(k 8 23 0x6c83654d2d414223cad29e6396528215a588cb0ee26c2c4af0d12fc344a489333453cb394316b2ac6586094a6286185897e15a4d88f0ee2342b4a733ce91663246e8344a50d92b42cca70a71f446895136182584bf0d95142554f0cb16e3045297a0c92b4538a50f221ccf0ad16e2a4ae94910e1d4498b31466e9c21d21ecab9412861d2b08a728a2cc1921845e8d9102b081ccbd16aa08748d9544294b10d92ccad0e92ac2de7485295a136ac8a916650c214c507529c669821360c22d4324812b4598bb0ad304324ab0e91dc8f153182156628b30ab254568558ad5246e8bd2643a45587b29a50c4c95e152194a986789717e4085aaca2866e85897a17a4785e9822862f4b30e92ac2cc6e94b2bca30a50a52b4304be965314314588c15545785554b1d255996768e5)
(br 103
(k 8 23 0xbf182314314c90d92cc658b91aa29c196354568a7152234d909d1cc2a5690d927e4288b12e514578bb14a14a32c6282495a1626a9827086084195a28c6a8b914e668518c10a33245594f17e29cd10728c12844b82845e87926cb6863166668284658fe1aa3344995926c4b94529e17a3048d2bc2e45094f294264bf0c134417a6098618e539d20bf30caa8c515e324588a517229c668d12d42a4214559821826587497a11a2ec5e8971061765f8b5364104438c328ced)
(br 101
(k 7 24 0x514528c32b22aca69b2628af1262e42b4c117e2dc5e8c716234466816e498991361fc9f8d109b2ec1ba4e98a286578a133418a2b65b897132514cd1763744492229c588668a1126314314af1561fc2acb10bf2ec5398e0629ba5286e9862ac4b8b928a21c639b2748578a91b251815a6c88715513c20856b222543c86712258c9f9c21c2ba9592ce2fc588af19a2ecd50c51762825142825c94a384478a39566c8c3126768c9)
(br 99
(k 6 17 0x2f4710b950c468bf14e648c109b1762f4b70c93543546095614e619ca3644b8264cd15e2d46188f1b215a30c1fc5696a2ec559aa172354a71621aa1426697e748e1)
(br 118
(k 8 21 0x6686091252ca18911522e4648649ca0c53a4518b53841361accd1ca4a8dd1b22b2304559a21aa304ac89110650c5689918a28226c578c1172748ab192384334e50e10e13042acb914a564504cd3646e96608930451895132524498d10731822a44e8af3242f4579c211e628579aa11a25c5e8d13a41063a43e99a354609b2374b70b714a2b47488f1462d46a8dd1722acc30932ae2d40ce748d11362142e5413345484486a97216e589551662ac204589ba2b4d92fc314608ab28e192668950b517e748708cd17e6c8559a2182314b3186374bb)
(br 116
(k 8 20 0xfa14617a728dd1aa628990cd0ce1dcd11c22c43344089117e17a26c5f848835a82669ca1722945a9b2284588529a2384b70e518a2dc5a94e19a4383145388b17a18a55941136284d912e1426a8af16a3846886c982286294564d1394c305598a3441a2a48b715e2ac5f8b93942e4364b527e25c4689d14e6a8dd14f0d90ad9022fc3b8b9296a48c11566284d8c214926c7286f5ec4b819cc50c09412ba5155b24cb296d1b25b8509a22ce514b51aa6696616a4fc2e4e50d52f4558a1186186688c10b393612eaf84ba86284558d116a668e11ba14e344708dd2fcbb)
(k 8 22 0x5a82445d97e17e2cca30c12d4aa8af314618599aa28e5e86295a2842ec6a9b229c6e9c20c117e708ad13a2cc5e8b91aa5b8c91a23342841260b6429ba334374a13445e4599472ba314e10e1354284598ad3642cc5e8d10d1284558b514a2e42e4d51ba5d8324c11561923845acdd056314a305ac912f4408a91423042cc3c9c21466e8cd2dc3246c8b71821822dce123c2dc2846095126c524e12b258429c9f9121165c85c9563245d9aa17a374a52fc2dc688cd1ba3645995e0c512e50c2ccb91a218a7096e2242f4448b92b4324628d11725182fcc91c25585f94a15f2cc6c8ad172344c130ce5))))))))))))),
(br 118
(br 106
(k 7 30 0x286bd8bf0b61cce915b564418a71862e4b58db33427e50caf2923c8534cd1662dc679492a44894b2a2514a089b0565552ac5985b95e36c5c85b8e715e648cd304498b10b128224422cb31ce294668a29723042fccf29e234d90c912a5045294b14e2ac6d945162224668b318a6f85f8c90b7364608cf1a2156658ad3942bc618e316229c748db1965a8dd)
(br 114
(k 6 14 0x9f897136504538af18237c17321ca512635ccb17e15e27e5f96e16a294cf09b2e41b25b8df04d982574c993f0c160c4994932cab)
(br 108
(k 7 20 0x1365a85a9821825285288f2b252c438a7514688cd192176588e70bb182678648e712a2c45d9562e4116568d32b25045d89b1565f8df1450911ce5589d27e1221064b8c11562ecc909b14a21cd115210e26c3997e33cb705b9822ec678d30bb294b98b90a5334738bf0a919e2445d8ba9a639c5295a598e1)
(br 102
(k 7 18 0x529a62ec59859ac20df34c5990a2b6a18b91324fc4e84a828ea9a9e524af2860ce528c90af2ec5e8a916a2d656c5d9a62e4e913f28215e438438b351436c648bd1324b9430d329c554748db1dc7386d98a1a6504a5304618748e11921a234c5d94a14a49853ce92a64f84093203d9d252953132a18c328e2e4a28b518a254bf)
(br 104
(k 5 19 0x748bb07398216e2ec719221fd4b14b1225946d10a274ab873a7e296ae85d9162a4aa8bf10e2042ecaf)
(k 8 26 0x970972cc324cf2962f4a48c314a28a294bb09b0f6a985d98a19e5a8a2859849294678a90b339c2ec678f21263282d90a31426cb51862786e9452a628a678c3176264628b51742a45a97e14a5895a21c2f42fca50ce314aa8b10c521c21cb5156658a712a18610a678bf1962a630c4c887149294b504b94a589d26989d0528438a2aaa4f9531566983aae20ab34c6b0a69a6564b8951116314e72c61e4314e31d2176678528a695629e2a4af0ab224718b28af2e4db0504dd2a6225450ca2ac12e5b99e29c14e579d210e718e732407d0ae2be678a9514528c534c718e71451a66e9511b6568578e30db2e4678ad16a2242ac569a66598216234c4895328a2ce558a51363a430cad16636c5b8a915e35c17a6196712e35ca79962d25bc27d4d28217730c9f8970c327c5bac21a657d4509b54c26c8932427e4a94f1622f4649451d2294539721b60b1294d31ae2e4c50bd162296658e917627c6d8a72d4df))))))
(br 116
(br 104
(k 7 23 0xc314a34c304e71ca16614a608a715a2c4d70d72a46589e86994e3947396a1ae146738eb2f40732de528950ae51cc29a61a627c3f9772d43288108f0a68e62d43f8770ca5288128239cd916628c728bd19e5b82964894a0f4a78791462a427cd313a39c6b8bd1aa2c4bf0d31d632c5f9763845543285994a51c518b51a632c4a8e51ce668c9)
(br 112
(k 2 2 0x2d42bccd)
(br 105
(k 7 18 0x15e5a95d2ca534a093d09f29cab88505b9b2524408952ba1fc1ccb12941b22e4548c151c4f94123429c529530b72a4ac8b296267833ca51522e4bf01d4c115253881132738e50cb286286a38294bb56c548e533414a478bf16226c4294116a394ad)
(br 97
(k 6 16 0xa535c469b231c4a8608eb33c0fa588c139c2a46c8eb0fa294d505798e51ca893d12a18e588d913e2cc548bb2d408f2c45a8c1122184a598e3ac548cf176568608d71965e8bf)
(br 91
(k 6 19 0x7287f15ea393f28226c5d8bf0c70953ac7299e1593945d89f14e2c4b50cf294294639b21b26d89f8971d62e4dd01fd7713d294d935c1f45a89d16626c488a31762e45f9ce16a5e84886129a3743e89d15e2f4c9)
(br 84
(k 6 14 0x54ce51d6304578e309d31c3ac668bf19629c5799e3746c81d62e49d1762553f15a2f4db0c739c334638eb1ce6a8d7)
(br 90
(k 6 19 0x17a534cb09d09f3045e8ad35c32cbb1ce37432caf1c636c1726c8b11ca2f4538e31ae36cd50b32a63645d8af33414e6b8b12865244a9472aa1aa578ac9962e44c88717624c718cd0b139cc7)
(br 83
(k 5 10 0xb91ce29431c648cf304578dd0d718e39cd91aa17635c6597a29632c718bf17a2ece5)
(br 161
(k 8 18 0x2bc638759723345687297a2fc3345e85e9ca2e45fa8236417e31c6a9d63946c86399a39c648a50e51d65c86697a3e8728dd1d62943acb316b2f4568354c71ba196728ad17aa785889f1c636c658ad17a50452aba35c6c8cd22c2f4658d914a32436439ccd1ca4d8db1165d8638c91ae3743745e8d51727585d8bd3342bc638bb39431cd90cd176394718db16236433c6a9d615a6386c9ae39c64aba1ca3ac6d8e319e1d65987597635c73821ceb0b93349b1b2192334c70759ba354528bf17a2ec6c84d86917e354cd1ce3883acc70af3946686597a4f45f8d92356b05e85787f17e678bb3346ca8219e4f43ac3545998e32caf08b3746b867972334334bd0cd2fc6c8e753c99)
(br 168
(k 8 17 0x4fc2bc991822ec2646a9661824f4729471d65e8a506a8d92922f56b1ca588608bd16239464aba1622e46c86b9820c71bc7596619e35c5e8af1ca3548b1cea786b8e55046682b45e9ae2bc528990cf3946c8638cf1965e45e9d61d65c82e4cf15e35c2f4cb0d518e32c6b8b91b24c84c9660cb31c5c8c11ae36c36c679d63646f0cf1aa29431cad17a282728729ba36436c658bd35c8b53c53ce719a468728eb17a2e4568c11661d66d8d915d35432cd7176182648e719a4d85e85e9b633c658a5058a9e33ce51b2166294678c715a3545e9d62ec648639ce3347f)
(br 175
(k 8 17 0xe51b219e668eb18231c7185e9ae18e5f85e8d519a32c578e30bf2942948b19217a6b86b8c714a3644c962ae85e8c919a32c6b8578d731c3946397e196324668bd17e4ca9e1963746a8b11b236c718d7192a085d8c7146504e70cf1aa3247186495e1ca1ca6699635c7385e8c92ec1f46797e0cb2d66685d9d61d6a78d926419a578679ca3047185d9ce2fc6a8d71b619a6c8b15049b06ca82192568c714a0bd1bcc116227a31cb914f1ca2bcbf1ce17e2bc36c609d627c3947592215ea08d919a39c35c738af19a20c7598e3e87287295e364758d50d531c2f4d719a4585e8b11723ac6c8bf2648d)
(k 8 18 0x2c43acbd14f334334c90c92b4598b90d71c6324c109f1b62c4718bd1aa394738cd22c574648751ca5d86e8658cf3346b85d9d6364990cf0b95642bcc91ba32c738d71c62ec6d8738d73640fe6b8cd22c38c5d9caa08bf0bd1821ba182678e50e51d65e8cb0c1334304c70d71b62747293f2bc28ca68c716664a9e3641bc638612ba3245e93f1ca364ad0c1089334568d71b2a081bc608851220e64e969282a78eb0c7334b909f19e294728cd0c735c2546b97a192568e722c15a728b917a2cc758bf26435c324678cd17a39c8b0bd28e728750cb1921ca5e8ad0eb19a598608cd2e4394bf53c3ac728d717e1922b45f8d72bc990c90ea0cb334851ca1826e8ad0cf18232c6d8c92bc394bd0e52fc28ce70d935d4126d6d))))))))))))
(br 114
(br 104
(k 6 20 0x2a46f8b511628c678af0b735428c588a919e1a43e89113e564a89922942dc609ce14615e6498e1aa2bc678529926583a8a993227caf8c116e33ca08dd15e5d826cc11aa6b86b9c2196668eb)
(br 112
(k 6 14 0x2b4db15e37c5e8cd19239c354354b911e28e2a49f0ae9aa52c54aae1ce42858956334628c90c51aa2aca32fc758568c50d52f4369450bd15e1f4b90932fc558df1b63acb7)
(br 117
(k 1 0 0x0)
(br 108
(k 6 17 0x7d2e4d52dca7891192374468a71561366d8a51ce1363244584d8ea16e5c93d1622ac628e31ce5f8568dd33c304d7)
(br 100
(k 7 17 0x60aa6538a32fc6386e9322a42fce70b91ce2fc719161725787399e1aa514668a914622cb68af2a231c679561c6628ad88b2961ac3d95f1ba314df08d1ba314bb0b495f1535546f96b2c24983498a0bf29cb6956156548af0a933ccb)
(k 8 20 0x3146a839cb10fa19ea78589be2dcab0bf1ac37d4b0ab17e35ca90cd19e3741222c4498632e45388729e234d51ae2a48b06e9723546f8b514a2a49b0b11ba3546b93d16a2a5410b917e1262ac5299e2b408d26c5196e594dd1be0df1d44c8a539c294d70e72f4c114318235c668a515a2bc588b714114a678558b71466282049b2a45382825c94653c538d719a5e9b615a36c578a198e28c608a70db2d437cab1621825f8518bf314e31410cf2fc738df18a2e46e85946f94a16e588bd1ae4f4db0db1ce2f4468992862945794e1ba2b4578df182719760a535c668db0d72ac6a85299e286504b70a538c5f8558528e32b4669592d60ab38d532bc106b189f96154c4c85b8ad136558af1c650c6d8c51822a636c5f97a1b666853cad29467a961aa2c6718b719a2f45f8b50b188f2ac3e8bf0e2678d72a4cb))))))
(br 112
(br 108
(k 6 25 0xba9866a88511e50c4c84994636c5c86194e39c2cc6a9be2ac5682ee6aa8e1ec3a94511a54c5588511e264ab94f2862e4618e727e3242c4ad33c5341626f9855045399a09d30c758e31ce27c568d53142b4d3)
(k 8 26 0x7184796e16a38c4697e0a50ce2a4ad0a525c3b88716e6785ba8e1962dc5a8933742dca70dd16e4a822452cb72b20b1996448a528e9e89554c2254917e196498db1625e9a64fc4e85b85e8b715e22c51895156534b128e50c9f8a911e2145a8599aa35c4c84f8b5344156548d127a2cc6d89f0d12bccb0cb2e42745e8b714a23cb494d172649be0d516a374b31a62c45c8c30b12fc7184f8b11565946e869a8a2745f8e32f42dc6599e2ca30c2b4b728e38c6798a7582f45f9265742a49d06a8bd30ca98a2ada5943d8a51122a6225490ee584548dd29c30c568af0ad1942545510a112529b60ab14a3b8d52c432c5f8952a61126f8a51ba2c4d103246510a294698a91aa5689333c15e658a3314cd))
(br 110
(k 8 27 0x14b14e6f85e8c739c3141aa4f8b731c34ca513a2ac354991b608b4f4518a199615a558c51b6294bd3ac39c758cd0eb2f4698698e736cb30cb0579966f8d518a2f4e30d31be4f4ac89e8bd3ac28cc719a35cb91470519163344a8b337c5c8b718a3546d8e7021caf29e2644f89ea9650ccb11a15e538db16625c9f9451722745a9c61965e8ab1ae5886f86f8d713228cac94d15a2053d1d639c718a511e31439cc116a34cd90244c71552d437cb717a438558cb18e4a85586a98e2f441a9615614e5a8bd2aa1a6658911669e8758c71c62826f95a1562d4718e727e364b10eb1ce668668a7166549a21620b128cd910227c15a6f98e18e6884d96e254ac85b8c139c37ccb1561ce598db0a93142a4e317a648cf)
(br 108
(k 8 28 0x15b3ac67850ceb2de59c1d62e8b31369f9ae144af8b52b21f4b715a20c4a9411ce15639c6d89518271810a5b9ae344558c51726f830c6b9d62cc314e313f16e564a389518637c629b639c39ccf0e734c39cb91d46681869f8b53ac628c706285b28a5b9be2543acdb172344718cd1ce33c699020ad2fc4a8a719a1866f8c51d6344678e70e735c8d0bf18a1466b87596e36c678e70c537c2ac6f99a4c85b85b96636c758ad182344698ab0c11be718c31ce5285c8d11ae2dc678e72c431438cad1822645b85f05295b314548a71b626c589be334678b31ce64826cad0b32d44a8cd1624f46f9472b25045c8e31ce1722dcdb0eb1723246d94130c5f85998e33cd5)
(br 106
(k 8 22 0xe35145c94115627c9e8a719a19a598b51962dc5f8d719e2c46385e8d718e1865a8514e32bca98ab0c73442ad4b14e334528578c332426cb10c536c1c66b8cd16236c5796616229c718c51925c9be2b42a45389d17a37c25cb319a7382dc5589918650cc7126524a3816aa489d27e568c32a45e89513d09e8ad116a48bd2a42f53f0b72746199639c51c5b9550c21ac438890a8a8e498498ab13f30c739062b251c5e8b527c1fccd2cc15e618c716668815e568d718c514a90ad2ac56cc312a6284d8c516a32c419492c4eb)
(br 104
(k 8 27 0x38c52c5798e53c4fc4e856aca29c558b31522ec639471ae648bf0df14e31c5f8b732c35ca518628e314529a6176176648c317e468558c716e324950c133c294b50a89ae34c34ca31822d4658a72be5044f93d17e33c6189b14a1f4bd0d718e38c5b8bf0df2f4618a519e32c6093214e66855c4a8aa95e33438cb518e18e5b8c908f314264a737c528b319e35cb10b705b8b331c55883544b19590f61e44593f13a28c09f4f431c55a8e5643246b2965b8a99461f4d31523342f428e9e94e334ac8d717e28cc102dd4d31c518cd504334b10c1146a1828cc129a22c5b95727e214a08b3264e70a51864f4534df19a2fc5a85a89e9826784c92a28628ce70a5156a48518bb13e33c528bf2f4eb)
(br 117
(br 98
(k 6 17 0x15a39c519ae1ce2bca51a633c2b4608a512e71829260d6535c2e47b14654c4694d1121a4638cf2dc1c6a69860e328c578c717251c4a8619be34cb10ac99e2b4594df0a338cbd)
(k 8 28 0x13e11a63996ae8e315d2b435d4f1a609932ccf0e319e618db0e31ae5282b26395a73827ce318639c6d9be09532c738b718638c0962c232c670b21155111e20c21c7529e56c408a9a8e0c332cb127a39c718a513e678458cf1c632cc71b65a8ab0e717e1b65689f0d31c6638df0bc97e08b50c548671a6638932da52427c638b590e51d3d02a53d1c658c698b30b321c4f44713d51c9f57c2545499e19e24c3d96a6597a1b62bc678679522ac35ca389f2dca48930b52cc568d318617e2a4cb09f2f46f86f9ce0a333c6f9c6608294b715e2d4264e70c1564588bd14d37c33cc70950a28a927cbd0b131c6f8b51862dccb0b527a31ce302dcdb27a514a48c71c6a795727e1623095f14a1963e96b05592a27c388a51262dc5d8e32645a9ae5c8608cb0d719609e93e6597a3e8738cf50c5282c4cf1764c8678b11b632cb50db30ccd))
(br 115
(k 8 23 0xc905a9c6568a717e33c6b8569862ac2b4b11b6192548bb28616228c5f8c32864fc4e8b51ae36cb70f62645c829a2e4a1a8e58cad97a5045487194308f2e4a31432945ec58c7f0c231cb38a916633c4995a11e17a09b31cad85acc725cad33ca58e32ae50c5b88513222c6d9921722dca734c6286186197234c468b313f2ce5ac418bb2b61ecb08b72a652c698b91462ac2c4b31525e86d8b1504539be1a60892b4c90a72a4a58ab06395a324b10d32e428cbb33414e6193d12656ca18c915313d2ec528254c914a539a60bd29a21c4798652c488a30de1fc23cc917e2b4e30bb1524f45f8a719a4584e8528b713f51cbb27a28cd70e331451c5d8c917e35c6288b2a24f8669560872f4244e30ad324b8864aa21c62f4a30bd54c5f8529561066298e37cc1)
(br 111
(k 8 26 0xaa97251cb18c738c112a994735c53830cd72ce28c9e8c72cca089b15e2ec2acd31472a409faea5c8a284ba9e2acb3a96224698d72f49e9960cb156718c70b9166619620fa0aa254cb11a31c9f0598cb18e2bce31a62c4a516e1862ec588d716e2cc4f96a0a538c5d95a36c29632c499491765e85e93f17253456c514b932c5145c962618b70cb1624fcb79b6196528a19ae62858c529662ac4394711a14a628bd0ce34c2ac618931b66586994e264a18b91ae6685c93f16217632c27465cb90572941b440962629161763b8a98892d65246297a17618a9f85d9724f8ad826d5b2dc498a506d2ecb2a82196538618b714e56ca90a517a29c4f9ae17216e4f84f9530be13ea285894a2e4c50ee16e538629ae9e856cc51452a69f8bd1625685c85c9862b4c70ad0af274438c50ca1524784390227a2bca502c5455345293f29c2b55336cc9)
(k 7 23 0x17a2942b4c919e30cc71621765c8b515e17e0c52fca50a515a6385a98636c2b4c9031ca911a648af16a30ccf0b52f4c10b518318e5bca19472ca514ae95527a57c4b89b0872fc304a50c7132a785d8b117e2545293e628324c72e4579a6718cd)))))))))))),
(br 111
(br 117
(br 115
(k 2 3 0x2fc5e8d5)
(br 101
(k 5 14 0x29c3743a962284329451492f42d4950ee3842d4b91ae1c24b8c9)
(br 69
(k 6 18 0x2dc648ed1c64f45e85b8c935c538dd1aa1926885b8ad2fc4f4c303a97a678294b71d23744f8a70b93446a8c31da38c5986497e33c15a2fcd11923149d8b31625eaa218a3b45e8bf18633c688d51aea28db)
(br 60
(k 6 14 0x12a1dc5998a3746a8648c51aa5bcd114e1d22b4bf05998a344538dd1aa16e2b4bf58c2822ccc517e3742acd114e3554b1b61da314c30bd0a5314cf)
(br 87
(k 7 20 0x773143a8950c52f4b395327a38c7687a27c5887494e2cc224688b90c535c6e8d50ab2fc2c4c91d22923145b8b11d23242f4649723842dc5e8d71ba3545f8c91d21eb0e1a24c94f0bf29c59c3445e83f3143454727a27c588ed0bf1a2718a770c2f4b310c314768b314e3746a8d717e3a4314b1214314cf1b61b633cc3)
(k 8 21 0x688e31da58c6d8d719e2c46a86196e3243545298a14e5e8629661a24ec5e97217a5f8748b91ba35c6a8c91a21665e8b18bd2fc354a71b633c430d717e2f4678a59920a524c508bd3146e8d50618c50a496e2b4558c31622e43d0c9186498b30c51aa508bf19e18a3543a8ad17e5e82849d8d117e2f46a8e116617a2fc688e11ae3246a8ed5743d0b11722dc598628d5284498bf1492f45395d04c678314648d11ba3846a8b113c768b9514250b116635c688bd1c2354648bf19e18a2c4708dd172344648ed1aa35d450c443122b1aea18a33c4f8e31da36c688ad186384588bf0ed1923445c8bf0b914e4ecbd1623843d1661d22c46b8cf1a22fc344c90bf14e2cc5897a384310c51a22fc648b30a717e2ccbd1623849d1ba35551))))))
(br 101
(k 8 25 0xb13142e46f0bd0c6224379a2172408750b118a2e4870873843848d0875242e4698974f4384a50b51a2314528c727a498578d912a2e44689719a4f8529ae1122c427cb911a5242e4bd1267685d84489724c388570c61bc18c1948b1531772944b91e14aa283586d274c508918a36aa689721c274d10a508b3145a8a110e5c99214215e708cd36c52c478a38bd18a2d4b90a15a42455b0bd18a3946692e618668364470d11da3644492a17a4b87519aa38588d11722f48708919a5a84398e17a528d70a5394ab0d915f34421cbd0a527a549c612e1924d88716a1f4aa8af0af2ac6188b33c3641dc38c155512824f48714a588459921944a8932921926784f95630c6b85894e31c598b5374394708dd13f2e4e7)
(br 115
(k 5 13 0x2f4728d534c4ecab2962d45d86a9c236c748574a99911225845397a4f4748bb2e42cc618bb19a354a9)
(br 109
(k 6 15 0x3146a8354b134c26cb70d528470858852850962b189318a18a6986895d2dc5499a14a384c70ed1d223cab0b31c233ca70d91a25784b8d530c294bb)
(br 87
(k 8 23 0xb92c4678e31da34433c6e8e31aa3442c4628d519e16271aea3b46d1ae1725398d0589a21a2718c91aa2f433cc50bd2b46b85e9da1ba292688ab17a3546b8ed0b116e33c6a8d717a7185e97200b021422c4c30811a6598538c916a2dc5e8ad1ba1a234c7199e2ac768d51ae314324629591aa5c86996616261ad216111e688a114a3142d4e31aa3745586283a962618b90a12cc6b8f21c62dc728dd17a33c6186198a354768538bd18a354b90a12cc6baa2364748544bd0890ea3b44e9563245996918634c718d91d25f85f8b516634c528b71ae364e1)
(br 112
(k 6 15 0x1422742854d14d24c2044e8f611e4b8a51aa2ac5c85c8b54fc4f45b96116a5145289d1aaa48b30b116a324a28b71ae3545c8b34ec2ccd9)
(br 105
(k 6 12 0x628cf18615658861aca074962395652e4394345653242b45c8d11aa5f82e5652922c4b70c516235459cb72cc394558dd1c62cc628c31d29d82945c98a28a588b31aa3b42c4ab0c917233c5595a2965f8558b9344bd)
(br 97
(k 7 23 0x16113f162a297a0c5132364911ca2ec5a89f2e416208a4f8bb1ca5c84291e25cb097d0be648b0a8213a4d83d9ae172568588d931c2f4ab0ab0ab2142c4bd0bd2a4499493b46a82c4d9292264499ba1b2678e909915610ca685c8398a22ad3f1361724b85c8f6354bf)
(k 8 25 0x27637416e2b53b0c517623c6b8bf14e594930a51ae18a5689b102102678bf18e29c728d552415a6297a15a35c315491aa50992049949276a09a1141284c0862ae217eb0862ab22ecc9162394a909104c8bf2963154913f18e1cd3b07318a4985f8ad116af99208f2449d97a0e65a87d14121c2a66489d0c92dc6388f16a3545e942162669a20a52fc508871ba35ce30c918a344508a51da17e5e8dd16e5c8af8a513e50ca394f1523b4568dd1aa344678c50d518a584c917a13f524568712fc5c8504a50c52e46e8538dd3241c45c9812e25f8d1564324b105289d0a53149d9ae3b4588e31ba354688bd08916e0d6344a588f25c2f4b91c65346a97e33d513647482dcbf15a3345c93b16238c6e8ed1aa0b716a688e31da354bd0ad1c6374678bf3642ecd71d2558668e31ae3a43a4cf0e91626287497e14a38c5f8ed1d2314679b214a3345c97a354b3)))))))))
(br 117
(br 107
(k 7 18 0x354668cf17e3046d865858972294a886599a3a45f85d95a3547d15d0b354c7185299e1c6a18579b64583a4b30791751fcbb0bb36c718748b92c4990a509b364508599821b627cb90cd2ec6a85ca9e5b8304cf1122749d95316e2844d8770732e2254a09b22a6598db2d432c678c11d239c6d86696e2ec5c94e02d2c2568c119e29e3645c96e2762c857992282bb826cb729e5843354919221c678ad52c2b47d14e3545898a1c62c44f8bf166698ed)
(br 115
(k 7 21 0x6a8ab2f41aa359411364eca693d0a61dc4783b90634c1325958d13b274c495127a5e46497e1aa539a21a24f85a8d119a54ccf0b91a230cdb0689922d4658bf0812f4a68d31b629c5b8d52cc4eca08cd1962e46a9760d31721e4648712f44d831abe2baa888d1862d4a9949126274ad)
(br 103
(k 7 25 0x4b936304e90bd34444895142564a994d14f50c2854719a11a36cb116a06b1b65ea7629414a5a85a90a16a608d10a51453a4bd1b25f8688b5162304e3029ce909a294bd29e2ac5d85ea86364294d116a418608bf1c61427491e3b44f49d8b50bf1da574b196513e5045d8af276a38c11b20fe2765a96226c2f45a9450bd4ec57ace17a2d4a732c38c588bd14a23cb1875106304c5)
(br 95
(k 6 19 0xe96c4a50d6284d116a51cb896727a1d4344a71c62762dcd907093e568254748a714a688d91c6324658ad0568fe6997a3b427c768dd192294bb)
(br 91
(k 6 24 0x3842944a95e5bcc511a53c5c89d1763045393d18618a2cc649b22d44f8234708a53144093d13e30c648e9172668dd1aa34c2de629c61726d8ed)
(br 83
(k 6 20 0x4a97a52c57996364374e90b317a4f441982274688c50c53346986698618a708d51da1a2354b50d914f3a44e8bb1863445c94d1da6d8e3)
(k 8 25 0x9d1821a236c718ce1c23a4870c151c50c5a8ee09e996b388728e3f8718d11722c4973342bc718db16a25c6995a0d927c6887184a9a232c3a4db097335570ab8e91c61a66895e25c6584f8d31c613e2ecd14f4670524d11823a46c95e25c0e3192468c12da3649f15e9e9431a6a38358309b624c3a8ab1762cc608e90d1324a28e30d127c698ee0d31a24f818c698eebb86d8b928a324748cb51c1dccd0514cb27c648d125c7f0c91c632c4d90e1c6344578d919236d550cb13e5a97a0db2bc5e8c91c217a7189b2822cc748b916a2eca50554b11025249e877126254cb13e33461814aa69862e4589b234c558618b31366d8a794304f49522c3b8970b11f42bc5c87d194428579323f83e8db1665148d14709127c578971b6698b294a2d4bd3742345888f14a18ca38771662f4688ab0ad3647182f4971923a4d30d91c2618568d12ec30ccd3146a8ed)))))))
(br 115
(br 93
(k 6 25 0x32c5553d304a99411d22e4304e51663b4384e3156284618c716a4ec5e8dd1ae1823a45c8ed1c66686585e8e33346b8a91c2374910c319a3a4cf0bd16e6d8d5)
(br 114
(k 7 17 0x3045b88d29e3845e8c918629e568618b71923840c12e4e10b736c689491963243d0bd196a0aba192678990c119230c5e8d10d12e43446d8cb23c304ab19e4b85b8e11ba186568cf1b632c2cc658c327a25c5093b324850689724ec6e8e127e2f42e4b70e1304618db0bf166658609421c2284ab0a89a2678e61822ac708c31b63445c8689434f4154569662f4a9)
(br 99
(k 7 24 0x2dc2b4699da27c658cd0a092232c5985597e27cd10cb1a6528dd0c130c748a886f08d0ad2ce5088112a69834ca795a54c8b2964f4534af1265242bce904ec57a82358e914153c1ad4b1662e25096e1a6528578d313e6084ec43aa665c2255b30c2dcd117e648608ed149324668910ed1c656856a96126748749122ac68856996548a08c10c12dc15a71aa22ac2842a4c934c6197a1ba6d8e1)
(k 8 24 0x27e748a7064a825e8a9172172658ab0cf30c768264ab0d22a49f85791210e5c8a73447199a0e11969e85e94e04d2fca884194a1565e8d515d27a65827cab11e2bd7907497e2849d0cb2242f46a94e688438af27a29a4c9692b2584538244cb10627c6a8dd2ac568b73b413e688539962b4aa82b45e94e648bf1ae3b4a901e94509e564e11325943b8970c250c29ccb1da1c25493b16e2749f9c60bd19a53986608528c90d10a932c5295d2824f43f8af1ae4984b82a4cd304a089529e29ead866aa622c334890a92e4a88d527a538548af1561964487527c4d86883f8b91065046486093eae8912f450c4786d0a928614e9e982182a98524b522435cab3b428a608cb14e2bc5b8b538c2c6514ad16a4ecab88b13e3a46a8bd33cd306a8539722d46889f15a2f4718ed0c917a2d46a99e35cd313a4fc3e96608f0b92f4a493d0bd2cc5b8ab12e344548d534c2045b88d1ae30c6e95e274a28a527e2b4db))))
(br 113
(br 105
(k 7 19 0x1da33c6283b4c115220c32cdd1a22ac708d55545a8608d516a33c4996e15e3b42bcb71aa315470a518e0b5952a188d314374e11da33c9f0aa8cb3b44b8af2962d46086096e33cb1065a7a294a68b71aa31c679920a18fa1825298a16a6e89115e1427097e16e6b8e5)
(br 99
(k 7 19 0x11617a5b8d114e6495f0ed17a314528c92fc152648872842f464864864aaa678a52ee19eb6821c6495b1b225c9f8c51ca3b5415645b8db0f64d8304a517e3646486499e34476a8a0c117a3648d142504458b71da344af0c51d26b8e1)
(k 8 19 0x4f419cdd0672fc6a8b70a515a4f42d4bd07d1225f89b1aa374790670b118a3245d8f22345f9ae099374a70ad17e3146b8d522c2fca58c905755f1e4b58c917e314b71aa16e5e8d127415a628bd14a26c538dd192344374cb1aaa88a58a914a3745a8ad14e55c588c91a22f43241f49d11225ca28bf09b2d4558a518a5b8d54fcd915e15f2d42dc688db19e3a45695e29211a498691b22445b8cf1962bcbf05b8174c52945697e2f4768d50cf1da2fc6a95eaa85a8e90d5276578bb12e295410bd0a7053a7e308b133c5f8a51aa6482dc24cbf314578ad13a4fc6a9c260829417ca73244887d0c92ac2ad4106da764d85e9ba35c0c52dc558bd57c6b8dd14a5f8568d51622cc5e8b72bce5)))
(br 109
(br 105
(k 7 17 0x578cd17231c5e8e516e3543b46085c8b13a4408e50e53746a86e9c2bc8628e91aa2dc638748e52e56305898a29c5b8d517a1da6087297216e27c5395217a2e4af0ed3345b0ed0c5286a08a71c23548705e982334748e11ba3946aa9a19e334374c318a394314c716e1ba578e216e394668c11aa598d1)
(k 8 30 0x1c21c26582b4e128e53c5c8c318a2a54d0ad0e132c970fe574aa8871ae3545b95327a27c2dc4e85baa623c6a9da374cd19e0a135c5e8b328632c4789e94328a2342e4ab14511a2acaf3b4544dd15a60850cc1196172374bd1592dc504c50b151435cc30c53841425b86e9823146192e14a2bc5c8bd15a4f4448d71aa32c850d50d714a608cf0bd1865b8618af32c708c51cc2825e8cb1c235ca90850cb25c54966728568e116e2a46b8c51863446a8cf1725386b8af1412ba5aca994b1526e8b70d7083394549722943a49719a30ca28e131c14e728b91422ac4894b0b93a46b8ed0b73346e9760b917a554e50e5294a585e88d29e5149d9d218a2f4478a1276618659c233cd9))
(br 107
(k 8 27 0xa595127e628ad172324588b5032cc512a204b89c21412945b93b364a284f8b713230c64aba1b2588872a625c5398234c6384f84f9a60b127c2d4508a730c45881083304d928e16e4a8588a72a234c6198e748524498c313a55c5594112a3747098e264a18cb1492b414e6996a2bc5086998a2dced0c32864ec538b118e22ca886095a2bc30cab0d9182658bf3941a6768b51b21b22dc608c7162748c92cc304768e933c2be1629f8ad1362fc509ca18650c30d4b3b4678639562dc204d91ba1ca9d9763542cccd)
(br 105
(k 8 23 0x4f962159314c717e08d304cf0b12d416eac9491522c46294a7494317a32c598578b116629ce11aa37416a2fc2b44913230c5894215a18aa28b1099304650668bf28429cc31322c44f8508b10fa334618ca1d82d45499e19e608d218228a0a125cc1286c78568f258cbc8a58c12b61ed4d0c65e84f82f8a11365884f8f61824384fac21824c8c31dc15b16c458652b43754324c21c54ca68ca658748cb0672b45883496a1624383d99a2aa5145a98217e2c4970ad2543045a94e4085e8e9196578548a48ee32c578bd0c66384d8cd18624460826cad19e30c4f8631265e87495e1266591e1961d2628af14230c488dd14d2f45a95619618a608dd0a12b4314bd0bd33cb33b4648e5)
(br 103
(k 7 21 0x5b8b12e6554a14ec32ca50cb1923644695e196234b30c9374558578cb314568c30549961f4234c10c12dc196548c126c62865aa230cbf3945385b8574578a5394429623245e8c31762fc5481f4bf14a1865e8b11926085d8d11162f49d8c323c4fc57966069324c70c117a2145494e748d50bf0bf1421a4439b230432cb515618e619da06496e16e4f45d97a1763f8a53a457cc11520c926cb317e2d4618ad18a29ca18b1156354cd)
(br 101
(k 7 31 0x628bd0c325cb9862aaa1c49d95f0a709d30c890a926c4ecbf0fa1864a8498bf10e26ca1087186364548c50c350d410bf294294ad061b261d4468a915a1f4b38a127657cb6956186294d1039855ada648b32bc419ca31c9e89f19a12e5c41b2a7976554438ad0d929c54856982176344558a298a2745799a23ca686097e7084f85a8b92ac2ac992921722b45d8c5165304e103e9563845c9a22f438493186768769623544f4dd)
(br 89
(k 7 15 0xbb3846c8708bf2863441ba5e8d12dc374ad394668638af16a2fc4e8c50c53842d4d90729926e85a89b1a23145b99a0bf344628b71ca1726c94a748668c117219a31caf16e0cd304bd0b950c5f8429523947085c84f97e6c85d98a768d5)
(br 118
(k 8 21 0x126748749723146e9430448fa5444e93f0e66c8e11563946a811228e9f8813a46899a0c53a4204cd17a29c689823946a8d92bc15e7487497a50c548b10af30450844956364728c51c23746a96e19a354729860e52e4a58c51aa504a28b5182364ad0c318a122688e51ba3546c8a912e4786687495e25ca28c12823746a8a09b21d25f850cbf172504d11c20af344708d517a364ab31c344514e91573042fcc70d130c5a8e50c72ac2ac394d1141304629c21c217eaf9b2374bb)
(br 106
(k 1 0 0x0)
(br 116
(k 8 27 0x668d11c221c5a89d14a17a4f8e51ba13b34a2f4344a90ab524cd28a18a14a176b38a918a6888d17226d890d1304b695f0c50dc3787d14e3745784d8c5156304e50a9384bf16222c1ba5295b14e14e394ac97a2bc9d8b11a2324508b51c21b2628bf30c2f49d8a92a62249f86698a3445a84d9761a2528b10bb3846186699229c2446285f0bd26c588558ee29cd92dc3146e8b50bf394648384bb18a668528b522c8f027ea796e30cb78a693f2bcc9182162478649723145f82bcc917e2e46294e2a46c8e107711e3145f8e1334c7)
(k 8 24 0x619c2668bb17a31413e1dc2ec17e498ee09a28eb58bb5245c98a13e9f89d0ad2a4e10e12ac588709862bc9d8a10e1324538bd3041825344388f156709b219a688c70b704e8c726cd10d12e42dcaf0d127c4786c94a0af344639622ac0c32145d97223c30c4f8b730430c931571725593b14229c6c8619a218a578a93841726197a1653447085c9863045585c95e18e5386198a64816ea08a7162608d91926e830428e60a7a708ab1ba4fc618a489d0c53646e96e2bc5e8a52fce5)))))))))))))),
(br 116
(br 118
(k 7 30 0x20429e9f9425984fcb34f413a9d8e627a3b85992623c296a494613a4d8970a127c2923b9762b22ed431523145e83b8bd2dc4f4a48a4a763145e8f2668b51165445587d0cd1422346889728a2b4588bd1ba2e450ccb16a2ecd905f8ca1fca1858a8a12e59c810bb51c514870b5152478ab34c26ca285099e2ecc10589a62d4c3)
(br 108
(k 8 27 0x8f0c527c4f47f2ee59c2dd5f0ce13e3b85ba7e55c46865a9e286aa88728e0bb2d4618db29634cd506a8c327c379672de19c3b87f29e21ca588f1a651c9f8ab51450c5a87f11e4fc970c319650c509ca2722acdd0cb0c32c45c8310da204a48d10792dc0fe5b89b2a65144c8b329e9f826d4f2726085892a6b8e70eb1a621c9d8cb0db2d4a18bb062ade598e51432dc30c5b88b2a22ccd713d3047394e1722ac728dd1ce2ccad09f14d16632cb70b72ac5d99a14e102514c31562ec688eb1b62dc668375511ae2ec9f083304bd)
(br 102
(k 8 20 0x17619619e4c8598ce1ca38c5d87f13e33c7714f21c196a796b14c4b93619e2fc4fcbb15627c7193950c17e658bd1c6548719c20932cc548e323421c499470ce394d305f99617e5e8872ae304568a79661672fc56aaa394a39a213e5743a87f0f23445d8e319634cb509d02ed454fc5584d11a2545e9963445985da921662f42299e5b84984887913d27e5f8712d626c70824982a49431490b324c268952ac2fc55a7211e758e309f34c234cb0eb1962cc518ab2dcc5)
(br 114
(k 7 17 0xc92cc6e93d1aa4ec5a8a11d63045f8e316902856d1f44197e13222cdd33c324bd0c90c92145e84287527a674c79811021342d8692e6688cf30c11e5a85a8a752c54861ad257c9d8a10a911a5f9961aa30c538c9176304ab)
(k 8 22 0x659ce24c344a75343f97d13e2ec12629c44a9a6a826aba16a9e87395a2c45f85c98a15a1165c84b8a12c42e425cb12ca318b28bf2a44f99e6989d27e18a1dc4f49f1562845d94512e17e688e10c538c618c928e17e5386496a2f428e5394927e2f44e8c30a71467184f893146524419a2314524bf162324e70770a11572fd4f1a62b6538bd0852c46499e05e94e3f83f95b2a630ca38a73444e9390bd33c5184589d4fc344bf16236cd730419e2c45d94229c514ae94d13a24d6515a2d45ccd71ba1b634c6b9731a229cbf0a71aa16a5993f0a70852c4cf15a3742a46d8cf27229cbf55c2d4b70c331427e5c8b116636c68824cb53546b8c91760d25b8ad18a3754915108f53ca38b51ae2cc698d11ba1a26a8bb4ec53c4f8a70a73045a95d1a2374648c52f4eb)))))
(br 118
(br 106
(k 7 17 0xbf16a2e44c9430df1966c858c6c9965785b95230437ce30c71ca688508514d92dc5a8cf15a2e4738bf1b6a086f98a142504284b917e5985a8449ca2b2264729821ca63956073284578b510a22c4e9510cd2a45589b18e618dd)
(br 108
(k 7 25 0x16709551ccb1a2554ab12625c548bd29227c588c70ab2cc28a468c715a304b495116637c708ab2925c8cd2761be508dd04fabe54c2b54710e2245093b0952ac6e8932926985c96a39c26c194ab047ac66887d146284568b11ce5b82553d0a1292568a296e2d4638ab1ce374bb)
(br 110
(k 5 14 0xbf2b43c85690a4fc488972a222c4e8549462bc5a8b7)
(br 104
(k 6 16 0x63857d432fc07a21c488ad1866394618e1cc519ce20c5493b142182284378bf3341822047199a468638d7186234e504c8bf31c418609462444e8af27a35cab)
(br 112
(k 6 25 0x264a08b13026081e4c12822444b93b2bab49450568ab2ed5913a17632c4294617a9f86095224c304af16a2844a8b90c13941325b89518a284cd05d96ea48668a31ca448b3)
(br 96
(k 8 21 0x568558e311e5349d8ad39c2acdb27a314678df14528253caa8b390e2aa31446a7a14648841ae219e358278cb04f39cbb04b95a26c9f0cb2c4d30a09a61624f86f8c72823c8cf1b6c48488a113638c284658ab16e4189f0e71a64f4690f216a6789e8a12b452c7196b2ca57c348ad2a623cdb18a37d6916909e8771f4ab1467287199a2762ec21c5687d1ce3142f4aaa7a5c4d316e0ad39cc70e32bc558b51b637c2bc6d8b733432c32ca115a72ab219e36c2ecd31551762449d8e339c39cc51ca334990db08f34c718e717626c729520a332c718c71be394b9)
(k 8 24 0x508cf2ae244448a396614239cab89130c33c790a498632ca307312e5f84c98e698d71c61c66f8db0e71562fc718cf18e18e6f8d713e4f4618db2d42ecaa8bf1ce1962ec6d8e752c34caf0d31b44080ca569a628c790b319636cdf3142b46193d1562ec2b53b39416a4c8729422ac598308cb1be09e254245410cb1e4ad0cb1be0f61e4ad1ca448498598cb2b4488c51ce4c9a616a37ce31b65e85b84f46d89154d632862eca593b18638ccd0df1b616638c6d8d718e33d431492dc15e5b9862eca91431ce11e6d8ad1be3144fc5d88b1be65830c8118e6980da659a618a518699be718e52c432c0bf19c4b89f1422d4cb17a2ccdf09728a568599ca2a4b9)))))))
(br 114
(br 108
(k 5 17 0x5c8c31a229c5588f16a3247185c8db1c6344c10d12cca685c95a1560a7274c31a22b4cb0b92c46a8e7)
(br 101
(k 8 22 0x4784d0a9ae233c738e21862c89505f8ab52ca988d12a449390fa4ec4fc738631451c44495509d30c0fab38c32ac2d4558ea22c9d8950479cea884a91a648619c629e1f4a3867a82282a186109b17930d3913968433d3b0b529c5942347d6344ec950ea31cc10b515638c4c8d70af2aa234498ab3242bd4304c9365445a99e508448af0af324608c30692cc638cd3441026186195e21c4b87d1ae33c304e708d2ac2aca11c6568558558bf33c20cd10bf1c4449531ce1320a891ea69ce0af30c448449ce5593b0e7344324cf62c3245988f2d6274a987128657c9dae20892ace30cf3546b9520bf14622c599451124e42f89714e618872be1029d8408fa18238c6489d8c90e244aaa2b4bd)
(k 8 24 0x6d8d70d730ca086f2e4588b30db2f4324dd0e733c3246b8b32bc3247098e151324709591722cc589a238c2fc6182906e1143e88b2822c4678649721d633c5e9ba0c32e4db0c335c36ce10dd1c233c6d96615e39c5c8c31d6688648c738c1a25c93b1422bc374bd1d631c0e26d9761767085e9c614e30c738cf1663845d8eb324994e4162a093d0d72eca18c317a32435cdb14e14516529c4a96d30c518a110e4ec9c8bf18e36ce31561867386b9c20fe27c478bf18e35c7097214e39c6b9a2608558db1ba33c28c678579ba2fcc937c36c5d8c108d1826b8419861ae5c95d0c739c6f86d9ba1866685d8b31ae2c4cf0b91ae544598dd34420c5c8db1a2334e11d656829cc90992ec6d8a91c20892ac609c61be2ca9e95111624c648e113e2864f4bb0df38c6d97216a678d10bb1a23847195a3acd5)))
(br 112
(br 102
(k 7 19 0xbb1ba32c508950c116e56c6a85589b28e56c102579062546495a2a6548dd33c156678c91424ec658b515e2745d94e14e16454962196196569553644e4648930cf15e588a915629a37d4712e21c2ae4d96e274db1c60b75049d8a119638cbd02dd49594498951321366794708132c6c8db16238cc50af1c632cd1)
(br 104
(k 4 11 0x1664e43f86595e2a45a9432822ac4d899)
(k 8 25 0x2b26c8e72b62d454972172598eb1c62ec37cd715e374354b70b50b33545d8df0850852b46f8af1765b9a615715e2dc9e9a61cc2b4970d358c34d6909e9a6a286997651c9f94313215951cb189f27e59c9e8b19662dc20caf37c2dceb13a6787393d1362545b8b51aa37c1762b49b1626785d8739b233cd71392ac35c25cbb1ce38c6c9726085384f4df2cca585995e28c39c9f8ad3042ccd301e4c139c56cd714e2dcbb0871ae29c9f89f1be2acd932c1425b8e71be15e39c6f95a2e4538538e30ad37cd90ad16e3acdd05b9a61126f85b97629ccb2f4008ab28a6a987b2b6116318e32dc2b45b86d12e254a316629c2dcd519e7589d27a50c4c87184b8fe39c2eca48932bc6584d8be0fe2bcb70ad33c524126588a31762c93e6085685d9823544f42e44e92e29ccb0c15247589c9c6146598e7364c506999e55c2b45d8b914235cdf14d2f435cb51ba39c1762b4df16a34c7394e648568678b337cdb)))
(br 110
(k 8 20 0xb314624c459511222842ccb11722ac71808b14c4a8fa4e49e851c8b13e50962314678559660538a359c9e87d0ea5889d93e52ca788329271858992659be05a94b16450d6710251c2dd3d12212232cbf0b31d44ec628bf27c2fc9538c28ccf0b7344d317a14e2c45c8a89411925246293919623cdf1ae39c698c30c91a622c4a8b918637c739561c65e9b21b60853446c8c51622ccc31511aa578599a61625f85697210628c2b4af0e22144c8b31b62fc5397a04e93e598a92dceb)
(br 108
(k 8 30 0x354c52ce26ca78539762d42ccc31622e42963289f17654c9d8b928e2343e89518a224a79ae16e335430d532423c6295a758cb18e1d66d8bd27a04fc57614a08a093a5b8c518e53ca185b859a76224b595328e2a46293928a31d3d12a29c53cb90d72f4588ad1b632c32c448db0a72b4c90db234df15634c688638bd04fc9c943162328a5ad620c4fc791573443796e2726288914e25c639ae29613f554bd2ac354538d732431cd306d8831a65b96a718e7)
(br 106
(k 8 28 0x8720c468a70a728420c590b734c284699222ac5a8c927a27ce31761c6598bf18e32c38cc519e1a65c8b105d9720f234ca08912761765889b1b6428c90a70db214690db24c2d4e30d31c6a485d8b31562e4bf18a0cd36c558e328424c599492a4314678a115638caf37c36cd115a0bb1726f8a90df2bc1486b10225c4e95d27e2ac254a389f1524ec5c85d98a2842acd11926082645c97629a548cf34c2b6544459a6569ce09d1761f4b316251c448599422441e42bcbb2fe122b685490e296ba8a98c31a62a567162324c506998a324264599764a8b50c918e30c4a9a20c151c52d550e718a58830d7d0925d8b729c2bc34cc52b220c649490c530c2bcbb12a51c498578c73444f95a1422dc588bb334eb)
(br 104
(k 8 29 0xab1161ec4d9612ca56c518bf192534c705f95e1fd3910a2442d49c8af0d25b9431062e44c815634a7a17a518950751565f8a48832642d4cb08335c4fca188b1462f44f4cb14e9c8519726088d0b7055a8e5e9552b232c648a995f2ea2bd390cb20c53cbe8b91565384a84685ba9e478a3524d339c0a14ec6193f1922d4c714620c5588d05b96a699c60c732c4e87f116196698c328626432cc115e3145b8cf2a46d8cd0e70a58459b65e84897e30c30ccd0e717e2d46685e99e3146194615d2aa5e8c519a29c954e420c68c63ca32ce4fca997e2cc71a761ce2bc28cbf192314638f6192314718b316a4ec61a9227e2d4638c513933d4d09f2e42867385197e4fc8f15917e17e6d9670bd29c669821652fa5e8c918e53c4d8e318a334ad0bf2a4eb)
(br 117
(k 8 25 0x16e31c598bf1c634c16e5c93b126224d70e71b638d390a19722fc6d8d71c66f85b8d72a42246d8bf1262545d8d316638ca303989636cb395b29e26c5c83689919e274a09ae19e579491261ae538c31ce34c718df30435c718df1a62fcad07395a3042a45d9be2cc718679a619e2b4609ae588588df0a896237c6099e29c37c6b8b92dc618589a62cc2dce331437c698589ae38c214bf0234ad31c698bf39c9c8524452bc39c6f8e328e2545498a18a5d8b33242ec192568e731ca49390712bca28be94e2cc5f84e4a095a254648b317e524d30c938c25c3246395a38cc505e49918a9c8bf33c1066786295e2ec738c70c53245384e8a728e5b4bf0c54ec718b2966284df0bf2a450438caf14e6097a04d0358ee5b8650e256cbf1665244f89527624c5086796219e5e81665b8c24e4468532d653c4a93b1426d8ad0ad3242b4c31c619e29c29d6528e16e598e3314cd)
(br 115
(k 8 21 0x659be34c34cc70c723c6d8274cb18e50ca90b538c38c6f8db19e5f8d70df1b631cb10cf20c176658588bb37c4c943156574c50df29c2a669885162244519392a237cad06396e2b4618791422d44c9431720f20612b4a10ab2449e85a8912dc518a988f2640ecb90b72ecd30d32a412a2b4a3899106699be5e82fce32bc02324c638b12765486597e35c5386397a0ea4ec43891272554569430952f44c8b11967181fc9c8cb2a26b96513e2e4a493d0e230cbb0a70a709da8ea692a204658554a3aba1b4489c60da548c714713d254bd13b2b4d31be17616f302aa8bb1ae6598a18e2f42a4d31be55982033959504ad11a28c2b4c30ad03095a2fc9b1869c8b512252c0da5695e2a4b087b19650c4c8b593d1861c6548c70a922c5e94313211e5a98218206d2b4cf0cf0cf23cc711627c5c8469c60ea5489934cc9)
(br 111
(k 8 30 0x32c6289129250c2e4b715a35c54813a31467996146598ad2e42dc5f8b915a32ce3149272172a594206f1966b94b2ec272658b914b2fc5b8cf34cbd0c517e284639620a932c6b8cf2d42ccac95f36c13a29a54ca097d5cc54c6528a0fc2a98a1762c4a70579b63986d99e0ea19e19eb792e12eb29510cf0fc9d9530cf5cc448b987728a53c438458cf25c53a7a18a33c550bb13e2f4a132c28a2f24e88f36cbf0bf31c27c639ae18a09b504cf14131c588ba8652c65443c85391619e57867aa631cdb1a65682843f05215422c8504798a33ccb0cb62432c971792f4584679a62b4b93240bd82bd9b224c89ae116508b92ce5e95f1524e45389716e7194712a4f45d8718d727e59c5399626c5a9411a631c678db2ac1ae648a31871362b6564a59451751ccb30ad1669d94f36c558589962a431c5582b4338a112623c559b6314b314e1665b94f17a2fc6b85e99650c4c833cdb325630b72862c4649a638ccd)
(k 7 24 0x2dc658ad0ad5442fd392c615a4587913a2544885b8509964fc548952725e8a316218e18ea896328a4fc4b89d2c255ca58a912232cc915e17a254a083b96e53ca29551722849d93927e2b45f8a71b63242b46d8a197230c5b98e0972be5f85f96e504c530429e1824e4bf15f0d232c6f0971fcbe846a820c21526593e6288f14e2e4554c716e2bcd338c668cf)))))))))))),
(br 117
(br 115
(k 7 20 0x678a388d334a59510b736c4f5371162542e4d110211a598a90b3152334689aa31415235d3f13f0d657c4a8cd51c628d11462b64c9820a890660d470d5504504a30d52cc5c8a91b65e8678ae9be2a45b84f98232c6197e0b30b32a44f95532c498d528226c6b88317a33c27ccd0c13145c8549860e630c6f8d719a2f4418fe36cb1)
(br 109
(k 6 16 0x2c428427e6b96e5043b86999e2bc588c72e44a8ed0cf1da294d10e93740a92fcb719e6c8be8b312620c50caa9460a34e49b0bb2344e8598e20ea2949b88d16b26e1b9512ba2ece91523b4bd)
(br 107
(k 7 23 0xc528e27c4a89913a2949f9371da2e44fc6993708538c598ed2dc2e5431d214d13a5b93d0935ac274b32ae1f44a94f2a651c1ecc5196234678b11726c8428e92ac2929c83294f1665b8cb33432c6c8a118a1b25b8639d22ac3a4b90ab19e4496a2ae13e658af14215e528990a14fca18b30b32dcc1)
(br 93
(k 7 17 0x1962dcc68bf18e37416e2f4c51c62d6658df04697a688dd09e8b351c9b95b355750d526e1aa5b826c339aa344618a916e9e8bf18e375630629aa2dc618e30d53445f8dd4fc37c6c8dd2e4334658e916e2fc618e31c22e42f4c51ba4e81d44dc5f3546f8dd18a578ed)
(br 102
(k 7 16 0xed1c214a678931c630c594ab11e2cc2ea4994d2823642e47099e4f40ce28e52c529652446c98a4f4449661ba4f8ed2dc33c628d11c60d2598ed0ed2f426cb130425430ca12ca2be5e87b1562dc709aa1c22f4162af8e327c27c5996e1623546c8e330ccb)
(br 95
(k 7 20 0x5b9be3b49b85b8548b132cb296313a4dc7682a49516a2dc1dca53042c4e133c618ab1d208732cdd0458a932c518e91be2ac6e8e12f40df22c4e8b513e5e8e919e2ac2d86909916a534528c11d22ac4f8d3284618ed34413e658e926e6386e8d113a3b44e4bd1d2384af0b70cf32c718dd08130c588ed1392f4d9)
(br 74
(k 8 29 0x2f41625444994917a4f44d9ba514549963646f8c518e34c718e104b28e2f4d51471521c2589592a66782cc54caf1826e8df18e272234a984d962678d30bd162628589c618a708658bd354590d318a3546596e18a354ab0659371d237c3d97a54c598c51872be5944c8a52a62347499e384314d50d52ac1566a8518cb1661266a8d92f45a8df0dd31c2cc658c53842f45889911a294708e933c60a8e18a18a749a618a5b84e8df38c670bd1be17a17a398a318a6e86598e162678e90c52a42745496e18a558659c63a86e8c70d51be3845b99618e5a8d90629aa698ab19e488598639ba1ba35449996364678e31a64f85e8dd18e314578a91aa688ed)
(br 116
(k 7 19 0x54d3716e529b227c5a8a91322cc2d4cb18234c6881435944593d2e44291a264a282e5372949c8cb14f2dc608af33c5346894b15630c579470ad8592bc4094126e6293d13e2a4d50a99aa53434ca927a1265a8b913251c2e4cf1966385d4b29451852a4b089c936678dd156292578b52ba314104d90af354528a38a5344bd)
(br 88
(k 6 22 0x1960a93546993e13e3546f8d91a6a38599c207511a1b44099627c6c8459823546f8a928a0a3514b30bd2d4529ba0b3374c30df38c7686e8d31863b4a688f3143146085a996384cf05e8d91a69c94d13e37cb9)
(br 81
(k 7 20 0x1ba33c768c516a3543546f96e157314418d31da3546886899e1da61aaa0ea045374bd1da344448fe17a18a678b71c637c11a5e9ba3b43b4d11a6355470910b517a678e316e3b430cdd0679a23045c9371a63646586296e38c2dce11860cb2f4dd1da338689be16637c678d116e1be718e11a61662dc504cf29a628679862c8658cf0c317a2dcc513238c768ea35539)
(k 8 24 0x658d11c22dc1ba659861c22ccd51da15f27c768cf1a22e4bd0cb0d51824fc6e9662d4708cf1412e4688ed1a6a38658dd1be30c5b8e11a63b46aa720d53745c8b31861a6354b71da16a2f4638dd186658578d5344354830d51a26f8cf52c2f4374cb15229432cb31a631c61833cdf1a25c8c11da1ba1be688c31a631c678ed52c1965493f29a50c9c8ab1c634c6e8c318e4dc6f8d10d13045c86596e3b53d18a18a564659b23c832cdd1c22dc4f8a91b234c2d4cf1861be688ed0ed38c37c658af16e314524578991122a4d50c534c618ed19ea581423a99638c354d118a17a314dd0d50af344618e11b234c6286f99e38c831da16a374598d11be3b49f0cf16630c628d5245590dd0af1666a8c11b230c678d315238c768d14f487)))))))))))
(br 115
(br 111
(k 5 10 0x7089f9723a46e87294934c6d85c8d31d26785e96227e1666e99617234ccd)
(br 105
(k 8 30 0x6489e8ab19228c46a761929b84caa62944a851a923a46786499a504304cb1160da22c4a95a15a6189f0c92dc276608e316e182a99412c652c659371d253c469761472965d9aa19a324a995e05057b33cc59362f69d9492961aa3247184b9021ac9cab651c1d4bb2e45246086a9964f4578468af2ec618608cb324a90b92b64ec6496615d4dca9827d3712657cc127211e46881156182658b3152334294b913d324579a21722dc598a91da1726a8c91266d8e5)
(br 109
(k 5 16 0x4fca5a725e8b316e30c629ca18aa28851561ca4886192e16e5d8af)
(br 89
(k 5 11 0x2dc324cb162384619ca072a9e3244b996354a915e2ec6293b)
(br 114
(k 7 20 0x70a7e102648b129a34413aa58569223243141ec7d2a4cb1391921c424ca90f64ec4193d16e30c628b13041322a4cb1623846487923c304dd06099630ca50ad1964b82a4c11863845e8a12764f4890cb1c25d8608c50c14ec314b116e384ab)
(k 8 25 0x30c648a91a2254550b11631a22a93932c2a4628e32b41865685699238c28e558c332c790bd0cb2a45d8b91a238d3f13b172196618d11c64e86483d95a354af0d1156524658bb1862f4488b927e1865896e66866866a8e35c589371921923f8afab622c2eced12614515b15f51caf29a27eae8bb30c9c9c60c321c408bd14754c30d3f1265245885e9ba324768cd1aaa885da7a1764f86484e8af38c6a8bd16227c9e8dd1ae5486a8dd1925345c8c30b138cb70b194616e2945ea7a11e9c86a9260fe7493f34459c254a31d22ec5484f9aa324718772fc35457c5face1dc4f8439da2f4588cd1ba17a6195611e11e24c2595230c23cd108f5e43446b09f1764dc9e971132534afaaa0c62a47d1ae1a2559961620a2498ab1aa35c3d8499a220c5c8e9314c1))))))
(br 113
(br 103
(k 6 16 0xd516a5144c89515a4fc4b89d15e19213a4d9411da0ca56876942354428d30bf2d425caf30450c6a8b51d26f85a8ed1823a46d8e131c618d7)
(br 107
(k 5 13 0x2445acd909537c5896e3845d8ad0ad394618e90c72ae5149f8af04296e6997215a364c9)
(br 99
(k 6 16 0x3945c91a1724f85c8ed524518930e5284688a19d214a3a4284d11ca9e85c85f9823946889d95a3a4990bf36c2aa568c10ad3a4c90c11d2618e1)
(br 95
(k 7 20 0x1be15e5c8bb27a3246c8dd0df1da0466c8cb0d9375430d317208b3646986c9be294294c11baaa85893d17236c4face2381a6608875246c93d15a2e4394dd0d33b4648db13e2c86089b9963646d94218237c276aa9b2394768468e5324364dd0e527c7d02dcad3649b8b1172374ab1d213a2bc4898609334ce1)
(k 8 22 0x3041572345244aa8a1f4369a64ecd51b20c134c18cd91c23446d8d50d31aa2ec6c8da2be468a12765a8608344b70b7254355370fe4eca289f34c26cd95343653d1ba1461aa5d8b70b132c6c834cb1172688a08b92d4749be09d304304b730c50c5493f1364dc26c649562c4304b527a2cc5b84d97637457c0972947f4dc564a90de2924f8c91264fcb689d30ce50b526e38458cdd29a2e46888b1464e45d86e8bb37c728c11aa5682ed391be1562c44f89334c3046e90a7685a8d508716a34416c5293710218ca794512e2d4b10d52e4769491262cc749be1766186a8bb29236c618b13941a2588e1095354769a6364af)))))
(br 111
(br 101
(k 7 19 0xb122c4dc4e9ca3353b1261267084ec4dc6b9771c2b089d91a2c4a10e11920b31462a53b046a764994f2845fa925e827a648c728e588b327c31c5e9a205903d916254732e63645996224ca49ba0a28da224a494b2722a49d0971124788118e2cc588d11b2394db04fc66ac62d4d11c212a224254b136427c7d0c724c6d8588d12f427c1d4b12cc5f8d31ca558324b505a9922a4af28e254708d91662ac6e8a51372f4cf)
(br 94
(k 6 17 0x1b21552c21ecd91423246a9721067089d9761c24e4930d72cc324708ed17e5b8e916111e2bc3249c88d2e4668d5126688688b90cd3840c4d512617e6c8669663b46b89d9763a4ab0d11d22cccf)
(br 87
(k 6 18 0x688bb0d11525c8b326e2947286899e36c2cca18a129a2c49d8b916a2fc5d9c235c13a10234e5949713a9d89da9a6d8d10d139456853cb28831269f88f26e5346a8e52a456c4d8d133c6b9921762e46d9da374748d9)
(br 157
(k 8 23 0xe10b33545d8d31ae27a27a34cb915a648b70b518e1592ad7d16e3246a9a216234c6a9b61923546e94326e2d45c8b10c726c698b30b719a34ce10c93b43246897609d176534589921b4b18a316e2cc4b8d31aa6d8e91dc27a708d51da34c2b4549b618e3b4bb1ae3742ac374b116e2a4698c91aa688e91a42c42e4dd1aa2ac768db0cd3846b8e9214334374b31da34c6d8bb0b335c2749f94526e2945b8b11ae3b46a870972648708bb146638e90a69563a464869962354d12843446b840868a8a23cc91663349b86e98e14a6d8e91a649827e5093d0b34dca788912a2344b9ae2e44c94315a334768ab0ab16e588e90b13843b4c90a536cd9)
(br 108
(k 6 19 0x9f2b253c558cf1d25c870a6e2c46e89b29a0ce3846e98e2dc2e46e8e133431c2acdd1c2a086d8569c23b4c909109d36c5c8c7156264a68b12fc2dc4e8a111a2544c95719a5aca794328e324d7)
(br 164
(k 7 19 0x3845f9471a62dc34ced16a2ac2fc6488f3446686d98e0ad5045b89915651c6d8c729a2d4cf05a95633ca38ed3547481c2a08b73245f8568bf1c26d8d51da19a698e904d9922dc5a8d31d2688ee16631c749ba0d12dc698e117e36c638b31d2428568354b51926886896e2a4678cd0ab35c2dced0db2cc334dd0d717e708e90ad14a4dc669a64982a4dd1aa36c698e919a31c4dca28a912e31c528d5324a1)
(k 8 17 0x4fcb716a2a49b9431473842b4db0bf1b65585b9a6156638e905f9b616e769550499da36d3d0d5344214668bb1a228a6495a2e424cdd1d2b286a86a9923746b8e116e3a43b4db1523942c44f4c715627431cc91aa6885985b9c21aa5c8d31763a43245d9b619a548649ca13a31c6a9a2b286883449f1ae64831cab1726e8d51413842c47096e34c34ced1b63a573284324668b7093166548568e92e4cf0d118e1765c8d31622fc324689b61a26a85b9c20db2fc688d52862a4558e124c2e46899e172394b30931a62e45986a95636c709421a2324d70b118e2fc5a8d50c72ac2dcbb1b63942e467854a824fc728bb13a708689ae1b62e4729661627690a3a557)))))))
(br 109
(k 7 18 0x1aa51c628749da698a913a4fc3d8af14a4dc3a452c91172504578d727e4dc5289b1863747098e2dc11e9b96f29e2b44a94712e514638bf0c5384384cf27e6c8768dd13a55ca293f2722bc5d9372cc0dd4ec6ba722cc294bb18a1c226e5d8c518e568d50970ad2ac6b99618e4e4a98cb28a29e56537166618708c32dce5)
(br 107
(k 8 24 0x186344589ca3146485d8588e1394648639a62d4ed19a374ad1062cc1ca1a26189d2a22ed3727e2b4394bd19a2c4648dd18a2bc459820b097a729490ae9826185e926334708c527a3245889f28e374cb04e9823346e88312a22c32c698e5384598698ad1c22cc334b93b464946030ce11729f89f0318c5385751822744595129e6c8b30d90dd3046393b16232ce519a18e2ec9d8e10cd2e4628b50709862e45a8c52b434caf3b5390e11ca0e5384ad0d32646288319a5587699e13a384b714f16a18e27457a7a28ca193717a22431cad1a25044389b0a097a1532765ecae97a19ecda8a26e9e87f1022543185e93e0a50ec55c5a8bd28e399530852762945e916689390cf19257822c5aa7ab384f9662ba30cc73042e4504bd07d2762f4c30c32344d8a889d18e2e42945e98230d3d0a097a2d5430bd2f64c89329213e5044d96e6c84f868982554498c310e2dc4c9431022e4d30c72ace9)
(br 105
(br 114
(k 1 0 0x0)
(br 104
(k 5 18 0x17e3149c85b8e651cab8853a4a509b874b5e5b8b3a7a304ad8811662e4628b11922acb515a31c668af)
(k 8 20 0x2d4894e4638a519e16aa683288f0b1294295530c32245848118e1026795a2ac4e4b304889c95315cab13d1426785287527254c9f14610e21450ca10d2628678c91b2568a993b334314b1304ed1962dc6a8568bf1521626a8cd0ad09e164318569022a4a095716e22c594d533c5a8678d52cce10c718f3b431cad1023142bc1786f0af204499aa304678568b52a63146788f1aa528708d517e2d43b4568c51aa2a4544cf1c214a314c106431c768e114a51447853ca9354678c10bd7905f9da2d4ad953112354628c719eb182d4504c13b4504cf1522fc628a48cf18e314529aa388aa93d1aa0fa6395609f304578bf0d5156628a993b33c870e115a276768d90c316a528579aa16a548ab0bf33d4d0d92dc0d26c8cb2821d44c8ab186214568c10cf2fc14a9e98a254548499aa1aa5aa6e74824ca914a1d26a8bb1821aa569531b231c558b718a2cc588c319a324b9)))
(br 103
(k 8 24 0x5045e951116608c310a284ed2de55c438a32723546e8a915e09709b3245f93b3041866389d13632c6d0c11365444e8f2182428648c710a30c6e8bf1cc304670c722c31c5f93728c4dc648dd17e55d390c12bc2fca09522dce907699226c628dd17e4dc548af4fc70820ced0c92ac4696d2a22a4324558ad1722c4a488338450cbf18604c9da9c9ba2dcd9050c57863192568569527087096e2c66a8932922e4608c317a3643693d1464e45989f3341462acd90d9324668dd1522c4688cb1664dcb5)
(br 101
(k 8 26 0x2949d0a7a726284d0ba07950c6295a0c32a4608a5286264cd0b75042cd3706b166224a195e1525a8af97e16a9d8124a98ad3645a8c111e3149d95617e50821d3b14a50c284cd13617750cc307b2a4504c115a314bd0c319a4dcd108d1522c2112194508bf54c930a11264384b831a7e6286295611a6883282793a2fcc30d1166579927282f42fa922ec9c8a90f62bc448b30cd364e10a58558b196a2b4891a23241222fc930c61cc5b89b19234549394394a91760a9394cd15e30c599aa1b29e89f1ba2c4374374ab0ab16a628a92ba514598af176344a489717a2fc5a43254d0970c95355304b9922d5450c923c2bd5b1432943242d4a794a5a461a6e1432d430cc912e5985e97e192314ab3942bc5a8e131ce9)
(br 91
(k 8 25 0x2f4136a08de17a418a52763146887314218a558b33045f8c307b16652c5589d1826482b48927e274558649821b45e8bb14d334324a10891565f854ccd176274a28ac94b2aca51466c9da1ba324a48b313a30c3f8bb3549b8a916a17a14a23c519da2ec599c209e9b25e8c313a2a45a8bf1ba324689d219a182618d917a3a42fc2fc9b0bf2ac4fcc319a628598c53842a45082cc933043053b1d217e5e8608b32c49f89d9566e82b42c9c2504688bb354e5)
(br 118
(k 8 20 0x688933341ecdd0a3394708649d23641aa28cb91322f452860992314748608b919a6c82e4a29823149f8d52ac708609ca0ea6e9662b419a1b2509821b2748608c929a6886c8e91c25587095a374bb0dd1b25245989316227250ca68c1166514b90b93345a8bb1a21aa748e10b31b2344748b11c25598e0bb0af334d116a2c4648e50ab3846e83745c8a128cd90d94ec18a9caae1324284d8b11a26a8579d204c887544d91c25697e19a15e6a86e8d51d2384c70a5394c3)
(k 8 25 0x13e2f46199a19a6484fccd354608a28c317e4f4d916631c688648ad05198a27a608ad05795a70862992618628548e130cbd1620af344d50619c25593b1ba0c5324314c11c20b084993e4485a8b22d63d86f156708559822ecac8c935438457d5b30cbf0d11b22c4518e11ba598648b318226ca08649aa2fc628dd17a1925d864986384c73940ad30c6a857966284e502fc7b2767295113a2bc5588b2f417e729520d5395491a21ca5a89e8af0af37454cc31926085d4728dd14d151314728bd3369b94528215c5498626c458a127617a608b916a6c8728c31a20a5394558c90fe2a44894b3545f8e11ba5d8284d50d224caa82961755d2c24686f18651c285592a65245a8932bc4b8509320915bca7872986116578ad324354649560b53547d0d51222bcbf1b21925c8e131ce9)))))))))))),
(br 118
(br 112
(k 6 22 0x9d8af1b61b69c89d26e2c4568bd0cd2dc6e8d11724f4728d919235c5d8cf0bb1ca5985d93d17210628cb716633cc1)
(br 108
(k 7 18 0x598b91391665b4b195929e4b8bd1ba1371723398e13f58c4e8b312e4ecb70b916e508a89612aa678e70e7071089204a0a72344508689412dc284554469165683e96226c504df2fc24c55d3b16e56c9f8b092e29ca28df1ba39c4ec9f8dd162204ad97e1266786a8df14e4d99213933c4d8a32d42fc648a51ba39cbb)
(br 114
(k 4 8 0x9b2bc5f8c116612a344c90df16e618b5)
(br 90
(k 7 17 0x871d220ca18749621be4989b14618e37ce30c71ce3146f8d71ba19cbb0e315445858829430d4d1baa98cf14138ca317652c9d86e94117311e678c72b418e4984989f284428a53a4d31b615a1be518e91b65c8668df1722c4719aa1be354c9)
(br 93
(k 6 16 0x2341ec608a534c618b10df2fc638e71ae18250ccf0c71a6748dd0851a638c6e99214a36c738d71c6374c50dd0dd304d1)
(br 104
(k 5 11 0xc31ce6388d276284284af0c32449f8a30d715e2dc284e91b630ccd)
(br 100
(k 6 14 0xbd16c2b4b316e39c39c5b96113e668930b35649f85b9c60af354c304ed451412cc5eccf2b42b4990b350c3689e95519e39c4b9822c4489a6166a48508d51622442b48128223cdf)
(br 88
(k 5 11 0x3045b8c704e9866f8e91390c73a43a4c118a254d304993b34ce31ce3546e8d7)
(br 157
(k 7 29 0x16ca112a126449d22945c99a1aa4195e4dc4d89727a39c568c50b92cc6e8bd19e38c3a49e8d519a1aa598598719422e4418cd36c738dd3045b8294cd0f626c4b88b1ce314678b32fc26e0a7334af3546d8ad0fe3a4738e319e6182cc6796318655cbf86797e314ad14d2642b45ea861b42b4912aa51c30c6789916615a5e8c52aa335391d208526c73871a8a1dc4f42aa439ce514a70369d267897304d30d51663a49b8b916e25c668db18a6f8d7)
(br 77
(k 6 14 0x578cf2f45f8a79d22e4598c30b931c31c678b31ba3a46b8db2b46a8df063a722bc6f9c619e17a568e918e2cc718cd17219a578d51ba37cc1)
(k 8 22 0x7489b9a63341a6638af16e2fc17e7499a2e4718519be1d234c668bf22c0e750c7b1723545f8df2cd7b17b15334c71986166334534668b327ea18e918e26e31cb18b938c6185c8c31c62ccdf0a30d33a437ce30b930c37cbd0d331c6b5ac37c718ab8b91ba3546198e15e38cb193f33437c6b0cd0408a112a5044999a5145f8bd18a30caf3a45d4598c72c655c6e8af0d62fc2bccd0ad2f430ce91c669ab614d2aa234a7873a6e17a56856a826995116e2cc5789c9ba22c6a8df0d3272678578a688339c5c829ce72b4e30d313933c529d26086985c8b71c66693715a1862a6669be1422f42ccaf0af2e4c136c2cc749412b239c146568b928e20c7498e3546e8c31ae1721b6608609663a4618e3334334618b31aa38c6b9be18228c538e927a17a5688b0ad2cc579510dd1453045198a17a619a633d4b)))))))))))
(br 116
(br 112
(k 5 11 0x668cb1a24fc9c8d31622ec2c45e8cd1ba2fcc10d34d42eca7)
(br 110
(k 6 14 0x6d8559822ca1dc628b11452f4bf0c117a9c85e95e18a5c8cd1ae15e334cf1511ae2c45786d28a4fc678cd1d65b8b5)
(br 102
(k 7 23 0x32cbd1821ec3e83f832cb739432c32cb756c32c72a8ec685e8378a23043d9471842f5490379cad097906f0ab2f43d8c114ab285f8bd1d42dc8905b97a4985faa61aa1d4b88612ce5243e89331c15a2bc5c96526c12e4d97a1425f8d533c7182accb18e2fc578e714a6281654ecbf4dc5589d99639c5b9a209f9566581d4cb31c529411260af26c5f99e23c33cd50cb12e5e8e30a518e6293218e34c7196a09d1a2224a5847ac64fc5a96e39cd9)
(br 87
(k 6 24 0xa73553b1561f4618b11b632c5f8e71ae18e678c512e514a0803a6a97614267867962066629a615a234588bf0c326a738db18a35cc10e31ae5e8608bd18a0bd304e31b64585e8c313b354718cb39431c698e51ae5b8d9)
(br 86
(k 6 17 0x234c133c5d89a98e364728c513519eac8499ce18e33c6c89a96a39c990bb0e534c6793b18a2b25b4a39861a630ca8a6a39cd50b51ce718d70e51b23ac6b97a17639c6b97e17e314db)
(br 98
(k 6 12 0xdb07d32c61a6a1c6ae81f4c739c574639aa2ba2da559ca1d634c5c8e726e4e8394b90c7174368eb18618e7387593aa68728eb2f43949f88918221c528db1a234cbf)
(br 90
(k 7 23 0x1ca32c39cc71ae0d51b216e2a86a9a639c6b8dab6807c698da38c6a8e50f42c46593514e35c738e30c339418e9a8e31aeb68fa1d635c6986b8cb31c34cd50d536431d5d0eb186728639c646832c5b96229c5d85d1265044389f14a14a6993706994a27c738eb344618539b21d6728499c635c2e4524d318635c719aa0fe1d6688659ce30c6b8d50d5364728e32354d0d507f30c758e71b635cbd)
(br 96
(k 6 19 0xc32942824d8c32f40eb24c3f8870fa25c618ee4684dca08de0ee3e8a72fc2f4b133c688699ce26a186679c6043a9e379b635c13a5f9351c62340fe7392a35cc70ab17e38ce5)
(br 159
(k 7 28 0xeb1422ec08f2dc5d94728626c4f9d61d4408ee5c8cb12e514cf0cb364688e31aa34c7381bcb90fa34cc71ae1d61967297e1412fc6b9b619627c6886897e2dc6a8c71a635c739621ca08b17e4dccf28e758ab1c63546c8db1ce35cbd)
(br 63
(k 6 14 0x3ac4f86c96e3546b8e70a39d6678bf0d119e32c1866592e2c45e8a102d4ec758bf3942ac6b8cb17e2dc26c618d74e4a58f219e354458e717e5d8254cf1aa39cc7)
(br 156
(k 5 10 0x39c39cc71ae3544ec6b947126524cf0e71aa5d8bf0d91aa5e86c8ab1722fce5)
(k 8 24 0x5d8d314e6a8bf19e35c7385f9ca1aa3ac5eaba19e39c6a8d731c33c5e85c9aa2fc6b8e71a2a28a10678bb2e46c8544cf2aa172a29d62dc5f86c8c32ae728d75040a70a728267965156758b71b63545d8a1186394bd0cf0975146a94b1c614f28a6794934cb90eb1ca5f8d70bb39c1865e8a716e32c4794b1ae39cd918e9a8af8b91962ec5281bcc7172a78619ca17634c9f0eb14a5b89a88b136294a28c32c63945d99e1aa1d65c8e51b25046197a2fc6b8e750c28e13a5c89f31c5b8a50c31b23445d8cb1a62dd350659d62ec31cd328a6785c9ca2fc31c618bb39c6b82fceb2f46da7619e1a65d8e31b6344658c31620a534c5c8c329658cb71ae1765f8bd04f94a30c508b911a2544e93b29e29c534d51ae39cd90a51a630c5394f0bf33c1655048d2e432e3b9611b25e84796e35ceb06197e2f4558558bd3646a8d119e2c45c8eb39537))))))))))))
(br 114
(br 104
(k 7 22 0xb30418b355c5a8d91222e46696e16e3342cc991424dc708a51929e85b93e28c4d93915e13928ce70e716a3346493714a26c5782cce728d350e11624d4a48b71726f8d70529ce2d42ccc91aa504578cd16e6584e8658b709f86e15a4891a1f4b309d56c3789e94a11a4f44f9821662bccd0519821964e8f213632d630cb324678b91ae618eb)
(br 117
(k 1 0 0x0)
(br 90
(k 7 23 0x1ba3846d8c918a17a2fc628db19e324df1ae11e0c350c534c914339ca9ac20c350c7380b80ba86bb8ab6bc39c33c910915dc12a618e71ec2d0c302d39c678ca2864d94126a4ec508a696e29c6d837d530fa5346486491e4dc528574e72ac5f8a72820fa5b8a127633c6da96186122294812f4cb0bf1ae5c8678e70cf102618e317236c708d72b42dc678d909310e538b91ae16e7187195a324d5)
(br 97
(k 8 21 0x36c7195b057966a186f9433042cd41065a86a78598c154c50c810b32745184e8c517e2cc738e34fc6786f8e319e3145fa7a18a274648be8cb2fc679611ce36c19e659829c8738aa84fc4ca864e866966132578a197a6585b8cb2fc6d86598a19271a6a35c1414fca58e332c6f86598235cab1350bd0fa2749e8af06e244e317e2cc6b85986b0ab1664e4a5897274b68a8aca1bc5f8be95e2f46b99633d3703d84596617a3f996286a98cd1821822ccdb04e9530cb39d434fc244a989d314678d72b435c214ab06917a2ac409be2dc6d8629361ae37cc10d72b4b9)
(k 8 21 0x1c25b8d91be39c2dc579c613b1394d4a09462bc9e8ab16e364db1ae1ae678738559c22dc5e8d50ab33c6f8d70dd1ae6d8e330438c579491ae15e678559b62fc4c86c8a588f3166696e19aa189b9ce14a50ca489912636c6a8e754c5546b9412764dc184cf1562246d98209b1b654d4126e294b194f0933346b8b72f4cb0b708119a6d94d27228c5e8539ba1b6708d90d91c26a86598237c2dce319e35cad1390cf15636cc10db17a658558bd54c2fc739b217a518e3314196668ab0af36c6e8e717e38c708d70dd1262fc3b8851be146708e319635cc12cc1826d85f9c235c304e30af3545cc9e8cd13b1565f8ad093354354e10ab38c2ac669225b8e70579aa4ec738dd1022cc708bd37c36ca098a5c87089c849304598c528633c4c86c95e1ba314499be0a31ba4dc57a72a8839c3ead24ec5a43719e314a481bce718a518738c519e488d932c32cab1aa14618a658a738cc9)))))
(br 112
(br 102
(k 7 15 0x1a2659411a62c42b46f8870cb2bc6e95536c2c4b70bd29c32c6fa6a1a25f8b78b7a921a69d8a107b2bc5bc578e62b62849315726ea38a0a6a17e5583483d8a48c61cc770ad2bc304d30c124c254ab142b28b133c718568db1c632cd9)
(k 8 23 0x1ba5b8214b72942dcaf14e2fc6b85b97a16e35ccb0bb1661ba688a726a5685b85ba8a28a3d85691e16e3e8930b72142fd5729210a468a533c2b46e8cf05aa964985b8dd21c4a9aa6993f0214ab1465143297e2e49b8b514e35c648558b92ec3245894a16a6a83a8bb0794dc2e4951921361125795a6785a8bb196514578b70c915a254a399e2c42d4d54f42dc658e728e2e43c88715a1722acbf162354bd13b1722ec6d8cf1aa599be13d1ba5e8d31c62ac598b11722ec2e44ecb71762c4cf0b72d4254c913b17a2d4bf0bd1c6569d61ba2b439c5e93a1ae39d3f14613a354b30559ce37c5f8d72c44dc1dcbf15a37c6e8b71ae5d85d8b119213d254bf16e2e46b82bc492b4cf0528ad2bc2f4b71aa33ce330437c518ad1962cc9e9370b32944f85c95613f33cc916211a5d85696a39c6b8568b112e5149b89f0b32e45a89b2826a89e8d52f4d9))
(br 110
(k 7 15 0x6689c8ab0ad98a64947126524df1b61be71851c518b713e71838cb71aaa195b0b516631c5e8c52924c871a762b4d305a8ab126524df1a6688638589562fc598d71b634c4d8c528237cc102c4a338c33c648c537c2ac718e71ae4e8718e72b438d5136427c9e9351823146d84d449891354c71621822c4b3047a8626c4f95613a29c599351465b836c8514e2f4bf0ad364eb)
(br 108
(br 115
(k 1 0 0x0)
(br 113
(k 5 13 0x6a8bd3243249128a4f462832c6392e528a10c53ac6b82f4b714a314ab09f96e354b5)
(br 111
(k 8 21 0x294618a3972192418d70c32fc25cb11562b25e8658b716626c5094f28a30c9d8d70bd1925285997e17e5c8438b717e4dc5e956b183d88312632c528b12341360fa5f93b14a17e254659720b32845f98635d6310c33c6a88f1664ec5594f0b71862acb917e35c32c5f8d718619635c8113619e598d50cb1865c8658db10e26c508bf1ae478678bd26e558ce5d58702ee4d92e33cc904397e558508bf16621cc326e166528d70831a2284b9274314449852ee62cbe8508c91ae15c2dd775143249d26e0f6a686494a0c32fc5086599223c9b89f14a35c971aa33c30c30cbd19e4ec508d52e430c668a117e35cb30bf18650c9d93d1a251c668a51b62849b9564584d86d8bd16e5f94f0bf16e2f5450db1a24395f08f2349b87d0cb2942fc568cf16e354c90c528431455a7618a1565f8b319e354c30bf19e3445093714a2dc9d97235d3f)
(k 8 34 0x10eb19aa23c4f8bd18a1f4538cf1ae0ad544bf0658c91a2569372da4f44288d1861f4a386f29e4d42dca516a3144f8cf12a35c2d4bf0c529c354bd0cf16e3546b8950a73157515435423c5d95a2d4a78a713e1aa628cf1ae2fc354bd0c519e2dc6b8bf5d43543793711a30c3e94712a294af94f16a4d44f8cf14e3146b85a97e1aa5e8860f8658c314e4d43e89517e33c5a8d71922942b4c50cf1ae4686a97a188618a31aa58832cc30bf2dc6d8c90db2b4528d718a13e32c629aa2ac5ea7e0cf32c418b119208712e29cbf36c6a8b312a344a79470d54dc5c8a51ae26a628bd2742dca393515a314678d717a2fc2b46d8d112a29c9a8b914a2fc628cf1ae2f55105394319e2ccb728e20c568c90cb354588b90cf18626c598b94d44689526e294628d717a9f85b9561b63245889514a15a6289f26a2fc538cf17a35d4522ceb))))
(br 106
(br 115
(k 7 17 0x32453c4e8df60ccb82e4b319232d6f2b61d62bc4c89d1bea387f0cd0d332465841966284a714a1d61ae609a20ad2cc558cb314304478af19a37c6896215122c5787f27a2aa3ac3a94e37c4c85998a14329e4a86f9d615e698759661624d8b91ae32d472ec3ac658b91923142ecab27c564538ab1a62e4bd)
(br 117
(k 7 19 0xaa9471924d448864b022ec5889b0c31222ecc51ae27c24c5cd4b13e2c4a70d726a9e82cc9e9061a230ca70b32c4344c90c931431c4894228e4f47513e35d570d114f30c48834c8351c2ccb10c71d42dcc913e0a69a29f97635d490a127e1bc2249f0a71121344e86d2dc388378b725427cc332c29cbd035c392744893b1510b532cc70c73445e8318bd314ad)
(k 8 26 0xbb11e15e2dc388890f63145c89351c1d5571471b4d314215e4193f0b708321c4a8628a114530d550a15c41d42dcaf58c18a438950f21e8618b91a65d98215b28e58ca18b330c9b94b14a1065c853caf15657caa89328221c598e30c530c9b94b136294bb37c588598e31866682ece315e2dc698cb18e64838d472b62f4668c116e2ec5895118e2e4628cb27c2bc6687197216e37cbb2a232c588c519e31c9103389b112504df15658c5b871a7e30c38cb318e1c6678cb0aa22ca88d32d41862bc2bcbb0bb15e54c9f87b1065644999219e38cab292176334b337c638cb4f4568d7)))
(br 104
(k 8 30 0x1f4a316a234594a38aea7a66866a6a6588b142214ab93b0c715e14a6988d1921d432ccd4e407532ccd2642c61b4cb2b62bcab8b927252c6493727e2fc598851465cc9d88f2a2a184c84787529428c51c9519a6586397e142539820ab334639627394115a33c0cf27e4e8ad324448910b123c2448d14219e5a84a8cb1472c43a83a90e10e9a86594315c2c4b516e55819ccb146264cd0cf2e4df1ae18213e1825f8b910e234648b339c3045288d19e5186098a31c5a84c8c90ab24ca48a12766f86d8c52b4eb)
(br 117
(br 98
(k 4 9 0x2c4618569c617a698d719e19e35cc10d729c35d35)
(br 94
(k 7 21 0x2fc58935276504a489f1764f43e8c114236c698930db29c34cc719e2860930d31463292e15c4d84f94e2fd3d053a822fcb583a92e37ccf13d28e568a396a1a6639960fa1426788b16a37c559c609f9969e8a52ca2ac538df1ce38c9a8d318e36cb9)
(k 8 28 0x9a8679962ec5585398634c568e70a536c2dce30bb31c6b82be28e54445a9e29e57d3f13f2a253851d4d2646199655c429ce294518738b31b64ec618bb37c32ccf0cb38c6985d4e71b630c6798e35cb103a99e39c718df1ae2c4598994dc2dc2fc1965f862678c70cb37c9e8b30cf2e45689f9ce14e07532cbc85b10e4d45089333c5c93714a30c558b31ce20c4f8ad27a4582dccb02fccb2dca4937544558c31664f4568e715431c679c635c6d96a26a1b62e64dcb726a29c5897e13230e4fcb111a2b4a094f32c618e31be35c16527aa18a52a634cbf2c637ca7814aa197e14a4a97f2b653c9ba8e196518b111a38c5c8d733cc10c716637c5f8d70b51be35ccb0db065a9e5894339cc9)))
(br 107
(k 1 0 0x0)
(br 115
(k 8 23 0x5f812a284c320c30c7517623c569c64f42b44e84c8fa2aa28eb1858a861624f56727e62c2c45907d1624489eaeeae8569862accb0124c338c5dad60b11462ec1f55515a11ce313223ca19492724f579043a6a51c4a8e313d2ec569a637c2b46d88b2865149e8ab1622646186d97618634cc10ad0bb304e317e4d4538df2f415a538bd29227c6389915e0eaa782b4719510cb2cca702d95a4ec6088f31c6d9a626a15a7189927a31ca79260fa32c9e96264815a608cb1762c4c713f286186589372a64ec9e88919627c5d9be62864861a8e0a394e5e449986324c10c350c4d53d051cc12b6538732c2204d31560c329ccb1c626a2ac618e331432c2acc514e324618891c65899a16f28e2942f85291e4dca788d15a2f4d318a0bb30c5f8a726a2ccdf0d319638ccd2e428c718c91b618e3346d99627236c6590a18e5884ecbb16236cdf0b30cb314718db2b4b5)
(br 105
(k 6 25 0xc91562f8514cb04994614a26ccb4f428a65b1a5f450d5d27cc512a5344693511e29c29e6087533c294b715e718bf0c916e5a89b9723345e8ad)
(br 111
(k 8 27 0x3293516a172146274ab2942e4bf32c5797a0b90830b94fc5a89f52ce32ce5045189b09d32c1d4bf292618a70bf2b42e4b708513a234568a54f45985a9761865885c99e36c15e9d8c305782b8ea07b2bc3484e87d27a5dc974d43294e2144d49b836a7625ca136c23ccf09726a13a658cf26c1366793901d4cf26c45a824ecb88a10619b628c6d2b436c328a71762b4bf02c47d1266589b2941412ca678570cf1945396f27a274ad56cc909e9962ec9506590223c9b89913e28c5285c45889129a54c3285d577282524a6a6e26e645454f4c917616550c5f8b115e4dc529661361929b856c81166618a517f2fcdb0af09e992a099e06930c419720be20c5c8619962c4578bb1922fcbd3141b6598bd16e50c618c919e18636c5f9560ab16e4d4b317a30ca18ad1922fc6786198a3c85e97238ccd)
(k 6 15 0x4689d07d2b432c568c92844dc5c98a2940cb4ecc526a2e4971860ad4fc5b96a638284c72bc4a816cdb18e28430c30caf2f431cc519229c0c21f42755f17a0fa4a89d8bc92a53992678628cf14e56982718cd)))))))))))))),
(br 117
(br 115
(k 7 20 0xaf1350d32b42fc9a9be1422b4db1761be5397a23c4289318a2dc2f42b25da6a4ec50889152344628b311e2bc2ccb715a27cd505297e2cc4a9471aa4c82f4628d20d24e8a12c61e4ac8d10d1264345391866683449c89f19a9a86897a2845686897e314c10a699e36c688bd18a304b5)
(br 107
(k 7 19 0x9f1492b4a787528e2746d8e918e18e6a850cb72ec3353b14e3b42146d81b4448ae9d89e93b31cb50cd4d42d4cf0234791c62bc508c92dc2dc9a8af0d2324448a48a995e1dc3e8a14e49d946276568d53140ea15e5b8a736ca488912616e628bb19e16e2bce315a3b4b9)
(br 105
(k 6 18 0x8d0ab98a2ccd513e5349d8a789b3749e8b70e92766387199e3b43b46a92610a568a38cf18a38c769420629d26a8db1a23b4718cf2bc03c8d13153925c2046495e50c4d8c71823545986893e3b4bd)
(br 113
(k 6 15 0x1b25b85b8ed3243a85b97650c5f88313e1f42d4678bf37c2d4688b92640d93144294f172384b719227c6f95a13e364648bf1be16a6783c8df0ce4b94612a2fcb3)
(br 103
(k 6 12 0x752dc2e4df2542549f0c51da9c86f8e11824e476a7a1a23b4bb0c115b314cd05b97226c768c119a6d83149a91e3b4a30116a1a8e5ccc11c23647689509918210a5b8d9334bf)
(br 99
(k 7 16 0x3146a8d11923a42b45e9b63843b46289e9a2354648e91c21aa564598991d236c24cc91c23383754329610cc35d45c4688a71661666e89517e3846485e9b62862b4e918a3b48b0df1a20bd2b45b8b33246a8e918a38476aa21aa374629531c2344af)
(br 97
(k 6 14 0xa115a3a43a4688dd31410e4e8bb15b3145384f53527c9d87495a6a84fca71b25f84f8bb3840e9354791ba21c6286099a2fcb30c51be5c8ed)
(br 95
(k 6 17 0x344df1422b45d8cd11219a166a19d217a6c8608ad1be6d89e8a13841b63a8d11b26e83045395b36c4794316651c4a8cd1d2384568df1ba5b8ed)
(br 89
(k 7 26 0x16e37652d4f26a65ccd28a16ea385baaa4e44198a126648891821366d94316a384304dd0e93445e84389529a18a7483e9921423a4cd3547685e82e8cd14f282384bd304334b512a112648d11b236c354e90cd1b65b8dd1da9e8df)
(k 8 23 0x6c83a4c51a2669591923846f8bd0c53741a2524568a117a22c628e1554a981dc499a2314568a12aea695110a4ecd50e91c22f46c85b98a3446e8688bd3546fa8a14e15a6d8408e9314708bd1a237c2f4629aa16e6ea823b41d25e8df1ba3443345b9b61b6374811da9e85e8538c93346e8d51da4f86f8cd0bd3747086d8bd3041726f8e915a53ca08a516a534669a216e6285e8c53246a8ed4e41d26889c8e90d11be4a96d2921d26d93d071374548b91365e86d9b23147686a96a17a668669c20cd314748a48933546d8d92dc314c14d43544c87d136274478689922249d8b714237c324a993516e304e90bd36c528e11351b66e8ed1b21922a6a78322a888b12a749aa3745c8d9314af))))))))))
(br 115
(br 105
(k 8 23 0x71835cb532c4f53315e33c618b718e4d44f8bb142126748a701d452d355549c9591372eced18e2b40a94f4748a32b29b8cb050aaa76847a862d49f3044d4548cf1c6668286544bb254448a919e6a81ac2dcad2722544f9422a62249107f146254a98a193b2a6488a98d64f54113d0a154c37c8920424409644a8211240ae215322426c91146334224ad1d42b4c709714a14237d692ec768a68ed15a608448751765497a08f294a49711260b74dc4f4bd534295590c14d4ad8609330c1294a70b735c13e9b95f32cd10d10952f4568d526a33c769661412f42253b1664cc428710f2204548991da6d8e5)
(br 109
(k 5 13 0x31c31ca328a4ec998c51521ba9c96315e26e12e628bb394a18df)
(br 114
(k 7 21 0x15a294534b518a1672949a955135534a932c37c30c62899ace2663144b9671122789992221caa86332d5b05489132c5388f54c29665a722ec5085fa760a913337c5695532c9e8b717e374678c713354ca09661127086294d0a74e433eb399d18a0fe1255526e37ccb1351be3149e91e3844dc709492765f982182384b1)
(br 93
(k 6 13 0x29c6f89919a3146e8e30e318e7480baa99827087484a9aa384718d71ba548cf0c717a37c6b8e319e374a10c719e3046a8d71c6374b1)
(br 111
(k 6 20 0x598d516a1625e9591322246394927227ca993512252c5485985896a1622cd3332c2cc998a72ba54c9a8d54ec2f4678cb162708e9)
(k 8 28 0x2dc59845a662a4344555370532c45a85aaa21626299616e9d86595a30c7085445455f15d1fc22caf19627cb1083196628e1166296384bf1512b4e931c5389c82969c93d04bac6b389e8b107321d373b42c4a90b14cc638b51866593b0cb2b40874e4dd2f432c224ed15a2c49e89f4d40793b49ea7222c618bd2922c48f1371865084d4cb29c25c6398a2925f8628b126622ca88c33a42c45e9c20c7374b70a189128c51c3ca9628e9e8164ed083564658a717a4d42a64d4a48a752c914e42be9c8a1933292a38a5ace24475050d630be4d439a7a28c578b517a4f82fea8a925744dd3918e0f227c509462865797e17e266cf89ca6e5dce934451c5f9331065544f8b127a17eac9aa608548629820cb305352822847484cce931c2c6609621d25e853a7626a5043041ed4156c749a233c7184cca90c12f4638e330ccd))))))
(br 113
(br 105
(k 8 20 0x658518d706d32d3d31435d5d26a29c3644dc6d2dc728998c535435472a9a14313b2c4b914a35c9b8bb13e1d47285c9aa6f85b96a16610e4f47512a16a5189f1ca244dd0a30912c46e8c916a76855c9b9be2eca78dd1da2947293318a28c5a8aa9493543445d8e52dc8d0a59be32cb094f14a4f4648d52663946e8589a22822660beaba724dc4e49309b92e4cc3082f952658d5314a685396a0d73246e8e52dc7d0d91a21a25a8aa97227c588bb1ae5786a8a10ea3144f8c91622bccf)
(br 103
(k 3 4 0x6f85796a51437d33)
(br 111
(k 8 21 0x9e9ca2b4749722c415e5456726e4f4488a7374a09492862d45986a97a2dc6c8578bd1962dc2bc5a972688bb02cc31a924489515a17a5d93d1d23545b85b9a24fc4f94d11e25ca29ae05e922b88832c62ec728e914235c50d5d2aa172a28aba7a504584aa8e51ae172292308a15c4a89414fc59c6a85e9ae1225a85d97227d3b0d72762f4c78b51631ae2a45aaee2ee7282cd5127e394b909f1ca504578a157c2e49d9023a5330ed1ba4ec658ab9725898615e244728e908715a30c6b8e91772e452cb71625e899054c892c25e8e51723a4a50b7364bf)
(k 8 24 0x2dc528bd03397a2c4569ba0ad3745293513625c598a728a4ed3d1a216e6584b8dd31415a16e5392227422c2b45388b53c5b90e0892dcbd18a5f9b22bc0b52bc1789d29a4d45d8872aa32c2e4b7354528dd1b215207d284439494d4c91ae15f29a6493f2762b44689b1ba2e4c50e916e3144597e1352bc5f88b26635c4d4c91322e4a08b54dc4ecac8bf0d53246c8d71762ae3649d8ad3153d0b92cc135214579d21ec338429321d23786293e1d25f93f2922742bccb30ce5))))
(br 111
(br 103
(k 6 14 0x2b4cd36c658a914e3546e8578659662b45d9c21ba384449b20ad384d11370449c236453a8e106aa84b1474f42bcbb0d527c364ad16e334b9)
(br 116
(k 1 0 0x0)
(br 110
(k 6 19 0x4d427a364a592a18c9d8810d927c689962d4a48b30ac9b25c8d30a72dc6b850d3527226a6c8d71666381ac9509d27c50cc71662e4c3)
(br 97
(k 6 17 0x16635cb397a5745a8b104b9625c93d18e2ec4ec3d8b118e2d46a89e9771474ec5a8b18965c8d33b42e46b8b31629985995a16a2fc568b31727285899a0672fc508b314732cd9)
(br 91
(k 5 12 0x27e2cc6387097a17a768af0a89c25c85e97635c6983595b1125644189b2ce14ea08bf1ae4ccd1)
(br 92
(k 7 22 0x4d42c4d9024421d5128e4dd792fc408b10bf584b68be95107f564cb1424ecbd04dd4516265a7a3946689d8a117a6a817a254bf2c46c8a30ce5642c26c8651aa418e50d92b4e103848b2fc354af1ca4f45093b2ec12a5e8ad26a2ec668e52aa698a19612aa09115a4a90e2c46a8611b21aa5d9651594d4354358ae286538b513e4f4d1)
(br 86
(k 6 22 0x33425cb316250c538890a53849f8c70e12f46982d24097a2444c8a113a4ecaa9412724dc9e93518e2cc669ae1a65d8b50d73944fcd1)
(br 104
(k 8 22 0xa693f5a42fc708cd1aea88578bf1a6335390d329c4d5671792ce19a9c8a7614ac82fc9309f9263885f8cd2542fc6f1021ae9a8b18d327e539595842725653f28e13ea69961122fc699591aeb68708449a635d5b15915e3843853b0cd5442bcac8cd1c29c8d91a60f61aeada6a3064e49d8b50e156469a7eaa83353926a2ed4b15515527e708cd29635cb3a660bb5543a93b2b23345a8d72964d5410a997e2bc3e95917617a2d4e10bb4ec0f64a9a62766b9410af4d438465a6627c4da9209b27659caf97d1025054d2b6244a585e9ae15e2ece10ae97e9f9352b2335430e10bb2bc668c596a35d3d0bb17e2d483)
(k 7 19 0x17e17e2c42ec991524ecd50589661c46a9c2394384b517a1a6152658b5102162768e517a1523844c89f0e12fc2ccdb18e2ec6986a9ae1b676a924485846583553b2c4418529366d935286554295490e22f4708d717e668224bf36412e294bd1323542245f8a90994d45a93d3843845e9b20bf5546c96234c394589764a85e8659a61626685e9ae1626d8af0d73944ccd50951b627c3f9411662c4669c2364a1)))))))))
(br 109
(k 8 29 0xe907f31c4686307f4cc4587492e1d2519391361d24e4999351366e8e10568cb19e708534e15acae8284e153c298610ad62411e708e21c2b686f1364ccbd88d13e4f46299a11a266668d70b326ca88a089b2e49a8e117319a2e45198a728708e51723145f87299e1c2669b20dd1722f4e918e364708cd0b913b304658608cb1c2599ca54820ce1196284334bd29e50c9d8a31723146a89d27e3a46c85c8b329e4cc668e1394608d72dc384658c10b712e748d90d919a2e432d3914a4dc498b1394af0469ca2bc5c8e91352fc31c60a963346b8dd2ec1d26a8b914214e162638973144f8af16e1b49e8cf19a2f49d8b31ba394d30d31624dc9f8bb09e8fa2944881cd3b4dc0734eca12bc4182949ba766295316732c14223c9c8915dc439122cc4ec3c96308a2766a9720c511e4f53717a21d59304ed)
(br 107
(k 7 20 0x17a2e4d31860b53b4b11222ec9d8c914220c32cc71a2354668dd17e3842c4264588ad0ee2845789d97e354b08b50bf4f4e12962cc61856996728112688b934c2bd5d0f25444589d1462cc4193f27207729227c5f8b30e232c5796211a6989514254451cad1924d4c714a4dce9)
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 8 23 0x1370a298243aaa18a658609d213e1829a94613e5549a83645e8a55645a9714dd410e958c2244b8c12c45544dc32d5530419656c9f66c27c6584f9824d43159314d5557f15b06d2d6314c12c432d510a2982182588bd16a2946e86091e2f8588e958c11e32d3717a58c6e8b50c52a4754f4374629611d25d85891615509e90e2ed7337626cc12ae1e4b18629969d814e3e98226a508c53241534f458982214142608cf4d41ba60a761824c8a31373a42247499613d3046e8e91624b92226a504519612ae544a693d2764a821cb898223c4c89e8a132c4a9661d256c529612ae374a688b2762cd47010e6094b5545e9421826e89509a89b94a58c753147484ecc119658c32c6093b2f53d0629825d84893b1ba27c448952cc244748c5166a384a96218264a8616a33c6e8659820f25e8608954ec224aa93b1221364b86298218a30c632c43146e8bd2cd39)
(k 6 20 0xaf0468af2c46284095a15a5ad5926a638cb11e15e24c1a47714e0de1dc5798a15e638b59626a853cd515a23c5393d4dc234ae94d15a4f4a515f15e53c6596e08f0ee5d95313e4f4628d1334e927633c598dd)))
(br 103
(k 8 29 0x2ca0649594ec508b110a56a7e24c3c830aea13215a9d93a5245799a23cb18bb29e2349e89f0690d50b25f85f8851dc324930bf1923e84e91223c2345297219a568af09d32cc10cb0cb51c5093b29e334468c11451963245c8a694e5944a8a1a6a569b270939146152282af88b16e544628b115e17e648ad18617e6c84e8b50b53249b860a820c91f4692c61525286089da6e4d89d8af56c2942844d8c12fc624c915e998a295130ccb1ba15a2dc65865992364b339432c648e1176504528529ca26c32426c649c22945c9824e428a384a89824e47d186182364c70d928ced)
(br 93
(k 7 17 0x394314c91722fc5e8cd0e514914e4f4c31b20449ca608b92aa1949a97e15a5e8af0bf3345b9c234435430cd90c931c6883883f8ad5b45b8d13345c8668d117229c9a9c2093344548e12fce90609c25249d86495e2fc508c31a2314384c714a0e92944a9b2768dd)
(br 91
(br 118
(k 7 20 0x75374355551c23247489c9a21c2658608d11c24b8518c91c251d870d1192ab81c2a093710e3146394f3049d89c9ba2fc649491d232d63139286544a48b31d2324628cb52c4e4748c94fc1529f84b8b31824fc24c8714e6484fcbf18210a25c4e9929d860a6e28c28a438d115313b21d630d113cbf8e9146529b20d93046586c95e384e5)
(k 8 25 0x19a2f46281572ccad8bf5049c8499c20b9384a788d2cea48a0a7660899957334578418b92a22fc5198a19a1ec5a8ad9525cc3345693309160cb9a961365085a9321321ed4d09325c2b4b332c384c739432cd919203c94a0810fe5749312232c4e9666694527225c519330bf2a44482bc6699215e658e131c14a6685293a5e93514e14d2cc5c865a7e31c578bf142314314dd14e4cce50b317231c728a18ba534bb96d0ea3144e8890b92f429545364e9007312226cd90fe1aca52821e4e93345c93b16a304578dd34419a4cc4cce10e1142b98b9152304e517a314598d119231cd5))
(br 118
(k 8 23 0xd513514e10e3a4dd0a28fa374588a32b2a08a7a722e49e8d126e294628a08c935472810a5793d3a4a193f0974e4b595f29a1c45c8dd26e1f4e13041726093d17e2547486e9466c80d63845f83aa8a294b90c2972748d10384a0b0a6c4cd96d0944e89b286564953649d89d84ec57942aa8c5292728628d92d4cb0658af29a1fc6e8a352c9c98604e8d52bc4d9552fc548b129621cac89128a304a78e51b2384384166438a0946609ba1aa384e90e11d2354c30cb1c23646a8e5294c7)
(br 116
(br 99
(k 7 16 0x2cc50c29cc3354b68af8af1525f95510e5146c830ca78991544e93f0c32bc389921860b12bcd522c13530d4f17e998544b118a514cb026861b026a93f2d621c578fa2662a41aa4fc4ca6613227a658e2152299390cb1bd430b33143547d2be668e1)
(k 8 25 0x6282bc9b8525392829e8a4aca628e10c12a499827565344344bd3346a8b114e374136af8dd0b12a4b689a9821362bcc519a728292514628fe4e45093537454c3785f93d02fd5b27a409630a23f8a6a6e304b298a344cd0bf13d3145c8a51923849a8ce19a4886e88d1c2254528ad1224d46289d22c214ab8d1172274a70dd1c22e46489914e4d46892e19a6c8d50a799a264538dd17e3249a9ca50cb309e93516526a9b89e829ca54d4c52aa1baa29b21b25486ca662bc57c345a114a2b4419330dd1b25798217e2cc488c11927294330c27a514d90951a223cb287b0ee294294b397e2cc1521664693a5246c87f26e4f8c513f18a5799a29c16911a52a9e2cca08a29332a21f4544c319a56d3730a26e29ca0a9a29e9f8930c952430c97394cb))
(k 8 34 0x12e08305e93a1aa268610c69a87b30ca09370ee539652b64cc568af1462244988b0bd2fc9e85e98227c4f4b13843746a9661c23346a96a0cd32c5a8bd1663145f9b216c63804ea964a96a2ca9989a942658e11b206487d13e9e9c229c2fd3528217d384b32aa6086595e17e6687098e2e45684ece119a26a6581c29d89d1925f8b552432d6d0bf4f44a864a6655432caa9492b4548504e12e42fc709822663245c94727a579aa182354668d9282554568bc8b32c67096215332cc50c518214a0ee4a82745954c3346510e1631514dca91920fe4e813a5498f4cd7d224294648274d913f2d4648d611a27e448bf2fa1981fc913357913725c238c10bea9e334b307f13509e25c4e47f2d256c9d13517462d470de2bd550a592e6299617e264b689b1c2304b90be8cd32c3e8ab8c13849b8b314a2e4ad18e618544bf0bf304dd39438415e6687526a3045a99652c5388f1aa364d1))))))))))))),
(br 112
(br 114
(k 7 21 0x3649d93115e27d4329a2d46a8bd0d509f4ec5e8c52dc1a4d1099334608629da15e2d4a294727a4c45b9352762f4df1d639c28c5d9370b92c4bb88d2ca0aaa7e5c93511a2c4850f627c3b8d5085304688a115e2d4d71352622241447387f17a5c8431612dc558739823acc30bd0af3446d8e71b237cb3)
(br 108
(k 7 20 0x304bd1b626a28a5d84e9b627c7198a1c62eccd0c50cb4f4699aa014e6492a19243a6a1829e8b119a9f8731752ca26a9e8a12a62346d8cd162a385d92e59ca7858a761662769e8b1354cf0234b95d46d9672965949c9410cf3245893d1663344f9be2aa4f49c9352821821824f8cf12e4ecb314e26a504bb162768e7)
(br 118
(k 5 9 0x5182c8e90851a46597619659982182214508bd276998b5)
(br 96
(k 7 16 0x266698c31ce2bc6f97a1be2f4739621961be9f8a9a7a5486b8e72742bc6e8bf26e37c6b97612e0925053713f35cab94704a93f35c9b94709510a2bd4106592aca8a55f42145944992a56c1a4cb172a884dd572e651c5799a678534a30af2fc679c613938c409470ee254b504b9ba65427d6516a2fc6f96603892e0e29e9763ac71939057ab63a49c97e0fe4193713927c738579ae12e2bc13c9f0af35ccb08933cc5)
(k 8 23 0x1310b7504c493b143282648989415e44d55933c7493f0af16e658c313526226a9993f28e19e19e3b97e19633cb70d519e32cc329c276578cb1372a65b9b61b629c5b8c32c42fc5b8dd19e5bc9a97615e32cd11c66686a8a28b10d5162ab853a7627c50a8e16254d331354f42c4b308f12e2bc5f86f13e30c1ac1cc950cb16e9e8ada6e2fc932f42f45b8c31ba2ccbb0af19a35cd10a12762ae5b8d533cd30b113935c5f8bd1b63a42f413e9a9929f8988bf17ab4824c5497e2f42c4db1a635c6691204aa6654cbf0bf2f46892e17a3246d8cd2943442245897a574224579762746493f2e41c45b8db09f34cb313f0cc92610a335510c95d4c396327e51d650b7172ab8b393d1724dc6d95e16e2e4648cd28e348e733cdf04fc6da72224678c31d238ccd11613a2bc52961166354719462d4c50bf13e4cc4c4a913f4f44fc9e8bf15e5e85f8bd2ec7185d84e4b72bc15e5ba962a2518b11393346a8c9314eb)))))
(br 118
(br 108
(br 100
(k 7 19 0x5f8860592dc9314e51c4a8bd2a20b70b7276a9a8226ca3a92082c08a08611be9a89a8e20a8a9222c4d8434eca08499523029a947284b8828aa096e39c698cf28651c389515844ec5f8a199e998a898219e2dc21c1ccb75044b8e7087354609660ab284b1)
(k 8 19 0x658d117637c598c70b70bb0e64d416621d41294a11a23046f8a719e9d8304598c704ba7658caf9652eca52ac4ec1763053b5054f032ca08ab5549b90e5a8af8ab1be4d47484ba72272539491751822c4c70cb33c3a49ca762d4b916f0b318e3d86391a2c45e8295430749822cd6f08f5ac338a18b551c2c55f27c11a9d8a52a657ca39371621d82f47304a073254b309924426c5898225c1ec5987608f094a195f2f23a450d492a60eca52ac2c49d8fa17625c9306933cd30c70c7304dd1ce15639c3e8b90d7abe9c822d432666e86996617239c166a18d54ec35569028a7e2cc37cb92ad5107110e2ac698e716c22c35456c5b48724c13aaf9669d85b95639c699420b750c5c8ad8e72a62d85bb361431aa498e70d52dc46a7628a2cc6a8b95ac5249e8b929e50cab3321161562cc4590e1a4999531434ec3e8b91ce354515041f41f4b92c42d63f89f8c1abe50ccf17156ccb0dd2ecbf))
(br 114
(k 6 17 0x14a6082a66594d27a5249a8df1aa2c460a769b82764190e244609332d4688b907918e33c6f8ab1060b352c9c9962d4c30bd0a327254cb10ab2e4618499962ccd7)
(br 111
(k 7 21 0xd316e30c3a426cc91a62ec6b8c7186b98514db1d235c648c35941366493315638c7485f9b62ec638d70c730c59aae16e3145f8a51464e49b8bb1d238c998ab0c536c598c70d335c61a920b13145b85d9b618a6b8ab16a30c59a7627a1f4649721ae3242ccd30d30a130cab0c32c4bd)
(br 105
(br 88
(k 6 14 0x9c85389728e17e7489b8e9614a9874ab630c650e92ac25c56cc317a448528c31262aca29022822946293514e6084dcab1861c4c7)
(br 100
(k 5 9 0x55899ac2514398cf13325c13e33d4d13b1cc6b96613339c5587394e17a284cf304304b5)
(br 96
(k 6 17 0x1429d8812ae2760db9564e53d174770d22765282aa2ea76284cf10a282282ab88d1572ace90ab14ac08679461466586797a2ce09653c5a94627a4dce913d1373a4658be1465293e2664d4e7)
(k 8 22 0xc72da33c618b516608233ca90adae22ae6e8e218a56c618b30bd374679220e22a581038ae2374990cf166a882d4b39121ec5f93d19e52c59902292604d093d13926a2cc50a96142ad8448e2186b8844a9e16aa38678c32a44c8448a90c352c9e8a14dc282248b526a5c4678bb1869d8e28a0a922042cc284cf0f61024f850b121f8509ce18ed48710b3225330ab2764cca593d5454d13904aa9a9b89bab60c51865189927a2fc5da660bd112a68c32ae2fd3b0a3285610a6aba55c5194b0a52c25353d0e727a264ad96a0e72d49ba9226ea2839cb52a2584a29372829c8afa663749a839d3b2662a45196626e2ccc50bd31c55c4993b2fc1414dcbd2762cc5f93516a50853ca52ed4305148918e5e8930d21c4408638c226424cb50a31561749132c24c5094114908155c30ccf14923c51cab8b54eca28c74cce9))))
(k 8 26 0xab916a6858a8e544ad95326a5044094b12233cc31ba264a18534c32e4598d50e732c4cc2fcb938c5246a9d210e35cd131c1d22ac9b95119628ccf17626e28a648ab12232c3a4a54ec9c8b51723146381469c8790ab0a321c1e49f50c554b132c6493b26a4cc628a739c4ecd1057cab28c588c9136344749ba0b391a514870dd324a989f18e2ac628cb2cc048996438a727e4ec9a9ce26ca18bd29e234a08b519217b2662d4c933c32cb91627189d83985a53b2b25da6e0d29e8b936cc1)))))
(br 116
(br 110
(k 5 16 0x136a493f15e4d4538bd1524cc5f8cd1ca3642865e8bf186758234c136c2f4d7)
(br 100
(k 7 18 0x13a292a89572645793f11606350c468a8a6a15e4089fae218658a9e0774d45794e1b65a98e5044d85788d0cf5045045516b544a785793f0aa5a8438a717a4d8579866082cc9b15e31c71863a86668588bd1b6758d10204eb2bc54c9896f22c4289d2aa1bc5a8e714e4d4c5)
(br 92
(k 7 22 0x35c2fc6b98e1ce6c827e638c653c758cd50c33c6c86092e5d43555109f31c31ca70cf26431ceb0bd22c8d0a799e3646686a9763ac354e31ce4d8678bf1162ec718a78cf31c6b95218e27c6a8931b239c6d96a1ae26a738d5026c9dace234a897b1331dc4ba825c41022daf20c26099e0d529d471162c435c4b92a162638498bf19e5d8e50c7364d3)
(br 109
(k 5 10 0x2346c8972bc6386094a18e5f89b8bd11a7587593618e364c5)
(br 83
(k 8 22 0xeb0eb12e1766886f1062349d8c33545a8c126a1571d62d4d12762ac989ca1aa7189a93b18608a5e8af1d66b8578e52b23045293716a2669a8d13142f4d91ce2fc2ec52c9995e2fcb39531b24f44589f276344a78c10c1132182244a51aa2bc7598a394182999ce35c53444868926234b534c2ac34cd516a2fc7585ac408e52926a86a8ba1aaac8a6a6a578a993b30c2bcd703094d262204d31b2a398e0c317e31cc109711a57881040a66102609a6344cf)
(br 74
(k 7 23 0x308cf02866793653c9b9310a62cc348a9504cd0b11ca2cc738bb304718599b20de33cd70610de4d4598d731c2ec334af1562342bcbd0cd39c6b9321ae2ec5e8cd22c3ac6b9a211e1262649a88d2bca789aa6e27c728e71a23046b8b10d71ce639a61591662649a98e394304728e733c688579aa618598a4932166a1859a6e4d450cd718638cb5)
(br 65
(k 7 24 0x1b24c4a086f0ee21c478af3145a8cd13730c334cf1ce31c1a6628cd0af33c27c679652b26386282753331c728eb1ce33c990e52954305288733c4d93328e534a08ab1864c4458c11b219e182619ce314688989ca5881a53115e4d4698bbaa651ca08e70af282678679864dc588d1354394394d11aa33c738498729a23544099a30cb31331d6152668d31621a6304c50b133cbf0eb1b25e8738bd17e394608d519e344e3)
(br 155
(br 47
(k 6 22 0x2be5f8bb186608e51aa13e50ccd1c61492fc718c3314354b505999a6c8618bf3ac738588d11d66b8266498750f6204528c31461265d99e19a2fc9f07750cad867962394a68970d61ca478e709719e39c5f8e5354d3)
(k 8 20 0x5285d99a0d9354679430c10d935477162698eb09f1ca13e6a9861a67381fd3f26a28c678b11d66b89a9c618a294618d72cc13a6083f99a26a294d31863544f8b11661a6628bd1ce35c7197e17616ab98c30cf0d921c4b93f17a3583646b1bc1fc4b8cf0bc1ac9f0d339c298728bb1b233433c588d513e394629a63ac738ee19e3145e8c31ce478998cd2b639c618d31aa27c588c517a5f8274570a213e2086d17e3acd706a9b21a26684398a33c5f8c31ae598729c60b82ecd51823143945a85991e3543b99a38c5285a8e534c354eb0c530c34ce705188f13b30cd31761a66686696639ccf13516233c759ae0bb1522c4d326a30c6a8b315b266628e71ae38cbf0ec19a5d8c51b219a598c317a3942d4729a239c7180d24b8b134c6688717e2cc4d4668d32d42eceb1ce38c2ecc335413e688eb35c4d))
(br 164
(br 94
(k 3 4 0xaf0d13ac6b8bf)
(br 47
(k 7 18 0xaf1a62c42c4e731c1a6628d91ca3449b0813ac504bb0999431593349b1ce6785785a976564a993528e4ec4eccf1412ac2ec69a62344588e7354314608990c5504334b52762c45d94305a99a31cd90b539c688cf2cc122598d30cd31c9d8579aa2c453ccf1ce5f8998af04698e5a8d51ca344559c6132344d7)
(k 8 20 0x2d4d318234462834cb10b54d4c7141162758bb0a79591ce5349d936678698cf1625f8668bb1d64d42bccf18ea185a8af0d331c9a88d0af33c31d310c72ac4fcbf16216a688e735408127ccd18a31c6785a9aa4c4314ab14a18a5f8e72cc3145a8d51ca344e30c71a633c689ae0d32bc7286698e162738bb0c11a65f8d10bf29e6785783a8d931c3acbb0d32fc2ec9b162344d50d9093156668a50af16a628bf0c516a7386a9a233cb30c11422aca093d26a3945f8cf1aa294689c618e3446793535c290b30af314a293318219a738eb11a2a49a8264cd29a51c11a408bf166738ab26a638bb0c717e698b11ca19a31c739b205d95e69816a3f95e638698ee38c31cb30c72fc589aa1aa688698d135c4d)))
(br 173
(br 47
(k 7 21 0xcf1ce3542ccd917e35c1ce4ec9a93619a598bd17e38c6a8d718e182468739b237851cc715f33c728bd0d51823648d1411c635c988bf50c505351f43945f8cd1c615e334cf0c73646ba6618e3947585d8c726624c478e5136668e30e519a678669ce2cc3acbd0bb18e6c8d726433c728759aa2fcc304f95e1562fc469432cc718234c71c6334e70bd3ac394c33143ac678e31ae6882ecaf1b2334ab8b118e25c5f93b13e53c738d71a2394d3)
(k 8 21 0xc734c2bcbb09718e759aa0d66685314719a15e5d863986314314d91ca2c45e91e17a738738cd2cc0498c64fcac89f0aaa187f166668a90c139c698bd2fc18e738d51a2718608bd16631c759ae0c30cd15e4d4cf1d61ca6984c4cd39c9b0c331c1766986995e27c3785d99a1d6468ab1ce3142bcc31a215e3946699e6a8478bb1863586794126231c7588718618e7396219a27c688cf1ce598638639ce4c4e30c715239c718c31a65f8608bf166182758c735c3b))
(br 182
(k 7 20 0x29e314688eb13534c6195513f4c434c618ab2aa1dc9898e26a73866b1618a26a698e518ea187397e06b13a26d973064d41acc50c72762fc7f2de0c72bc73a6651c498d91ca344d502d475186638d135c31c609c61b23ac738d72f434c2767397e3346c8b326250c5c439c234af3140ee6393322434c6393a24c31cd935453ce50d53444d42d4d10c25c43553f2861a23595316624c449ae18e304689c61ca3ac6c8bb2f44d)
(k 8 24 0x579a657c438c313e24c558e70bb1b224c578a39862ac738a08af1ce34c678ab27630c2368c3acb595315651c9d8cf74c1bc619592c65044ccd31561764b81dabe12ea3812c970de34c5584654c9db161d618a698ab1ce30c9b0d10eb3542bc6a9a639c678478eb2961dc9a84cd4d0479a69a87663a9e28e33c9f8d31aa3447296207f35430d3b11e19a6789b0a134c6c8931562ec6b0c51ca364678c750c30c728d919e39cbd0cd0cd33c55cc51ce5f82749f2a6224a389315733c6894317a6b84b89f18a31c9d8cf15e18e6b8bf1ce5984cc50cb531c6a8d11ae2ace3))))))))))))
(br 114
(br 108
(k 5 12 0x1370ab1b633d310cf262524599351c636cb50e32941aa5b8ab2e46e8e7)
(br 106
(k 7 19 0xcf15229612e548d714a498aa87f11a54c548e607d16ea788b13754c2a4b50ab56ca113b0a94c45b95316a4fc9b82c95633d3332c4c9430559765c8b113719a17a5c9431266d8eb05095e2e45a9370a532c759a20b52dc658af13f4ec5d8bd1ae09a204489572a22649e9330ab5ac528bb2e4e3)
(br 94
(k 7 18 0x991523c8a112e38c598af037c5d8c150cc307f1769d8b10df38cd70e327c5c8b709b9966386198a0c353c528b936c2a49c8b91862c4598c11be314e70db0579b6548911391b651881139284588b90c73045987196e6e8eb)
(br 88
(k 6 12 0xb70d1374608c71311b6678e309999a628a79351365ac304a70b3344d70554c52ac6089319e26c638b9166738eb)
(br 113
(k 5 15 0x52c9a95626e578bb16e3045c85c82644f9429b98e3ac5a8df1ba1766b8c5)
(br 107
(k 6 13 0x3046589928e4fc5093b1d629627eb58bb0fa27c558b52f2344b904c9862e432cab296186608598c134475a6e196678dd)
(br 101
(k 8 21 0xb30548a22047b3349d84896a15c52c9911a344266559420b18d213aa196a2a5550832bcb71371612864dc7b08617c438439122ac29c50c7710e2bc50c5791217c9909fa6e59853d371371fd530b319a1441225995b14e4c86f0598fe1bca915b1ec156ae8558911666684e95326e54a7e0b3244c696d1121fc9f95d4c420caf4cc106599a20871fc59982618eb0399710792641bc668a32acc310e25c5093b294336509770c1514988971862ee30cb533c3344194b0cd4cc9d88d14219a558af36c0932a44fc992722944490209b29622451a7e2cc9a8872724e84c8a90de4e49aaa62869b8ab1b62ca26a6188d054902a995d07b5b4a694526e13a4384d48119a488a515f09d4fc9c8a529a0ae598af8fe1bc990a926e2743b0550fe334ab4cc52cc71d60ae8a724c0eabe5bc558c314a6085989733ce7)
(k 8 19 0x5085c8df14e618b718a1867385c9ba17239c6e9b63ac26e6d8d117216e3acdd19e17273a9a1ba3442e433cd11ba1ba36c26cc3114374628cf53439c9d8dd29c3ac6d8dd6b430c738cf19abe9321322e4688dd4dc3741143ac6d8d11864d8628dd29c2e5370c51a22e93219ebeb421861866db2a1ba0f217236c9b1763ac374679a20e73146e94e4c86e8d117247830cb918a3457d624314738b91ba1d63745c9a2b8830c7387399e3ac991ba29a68aca4083046f9394dc998eb19a2e42e4c30db33c6e8b28cf15e1864c887276284a68dd344a5028aaba862dcc51be4c4638bb18229455840840982739371373741be374a52624cc4d94b16e39c5783293730c639b69a86d85588d30c20cbb8cf2722dc669a21b673833533374638bb0db304b3))))))))
(br 117
(br 98
(k 7 22 0x13b4c4a48a69c66b898976262538af09337c5894518e13907937c6686b8665cd410c19261124e4cd1be5cca9aca0f23d88d1c65b8a90b7364698d11651a22ac988c7266504ac8a90ac97d2620f2bf92e524b695d34c6c8e32f419a9886b95e31c5488339c34c469861122a45393f0b709b85f2a65ac5bcb75e4790894cc988638bb2a4588c629669847986364d515b1a22965b94d2622ac6a8d914f38c56ce70af34c4c45788135cc9)
(br 104
(k 8 27 0x6b574458d92ee17a0eea3a864c421c3b9b61b62f82f49caae4c49b18620c7195e2ea15e6495928221c718d316536caa8c34dc12652cac8db1865794e3066094d29e10e0ba57821c592aa5dca79862625e86498e6a8a68c32b24dc4d8a31a629c5794115638c6d91e0552622445c8d31825787514206097a4fca72ac4695929a30c6d85e99223d3d13d1a629429cab18227aaa94d27c354b501e54d30c6d88705c91a9e8bd2aa354639ba1721e47195b29e17a4c89cae217a4985ea92132a18a58b52042ec8d2b2126a08579922622e49f06493e38d3d1b66f8cd)
(br 108
(k 6 29 0x478a12dca695f2da584aa8ab29250c9e93b1729f94f2621966688d14a2c42b65b94f2be36c4b99216a2acaf87b10e59c4993b2ae53ce328e4dc2fcbd13f13e51cd502e4ab4e45a93719a294a68b11966e8e7)
(br 109
(k 6 25 0x5349c8872764fcab933139574989ba143375471721866094512e27ca093d19229a2f4325471626386199a37c2a45b4c13121926f8c32fc2722825188d262564bd14351c3c88915254ca68579922e4618bf39c334b7)
(br 113
(k 6 13 0xbd2fc27c5a98e2dc498b917604993a5b8af2762ec638bf142324d71822962fca38c712e2bc5396516e254cb)
(br 99
(k 7 21 0x9982661c4d5374a68ab4f44393713b13314e6e97a0b732c9505e9965f8c31ae39c2bcc90d72e43744f857d3d354558a50dd2dc618b91ae32429e649cea482f4cb2864cc5283884f8d66a86a8699ba5b8bf14e4dc1ccd71723242dc5e93317e73ace15532c648c31be2e46b8d31aa5885085c8ee2f4bb)
(k 8 24 0x1722d464a7a4cc2e4df1a609d4cc539aa1723246a8c135c30c669311a66e827429ccb12a21c9b9313547385b9a6304618c91ae1ce12a6a8bf26237c6986599235c34cdd4fca909b0bf32c13e60943196698659ba3346a854499996234a28a739c6f8c3024d3f2da53c9d8fe234af94313f3749e9451924e46f8554cb30c5c8d319a1a66a9165886a8bf0ab0ab5045b9ae37c618dd2ec1fc5146989514704c91625c8713e5f8a289524ccb18228a538d5185054a7aaa827d495146a8c11a6af93115e2ac514b90492862f24f42346a89f574d32660fe2bc9908d29c10eaa9621aa549ba0d31722644889f10e22c4b89b0a317225c459311d454aba2ac608a739c64808729d4709127e738b11925f94917224c9d9be2ecbd)))))))
(br 115
(br 105
(k 8 22 0x608989a128214152c8908937c184a90a9182354668eaa9856451931159146c6851af2146146c184118251c751472765054b2f4634504892f2342988c10ea3245392aae852c408518ae12e448278970da1425047f14b27228c359225ec575712ac224752ce5e8b51923555108f24c4f8c68498c11aa1aa5c9529986a8549821aa3341523a8816d42244d0999123080f4c1262c685c8c1684a71330a73046aaf2172126608c956c304648fe14e458204cd1924f853aa29a89b8c92ea524142182624c90c95047559cac8a08c12245a98e0df54c9d9330cb2d46a9352cc4ec4e55b2d657c4ec0c94e4a3284bd0c94dcab8892a63546686496a2e4cf)
(br 111
(k 6 15 0x458dd0b1314498cd0b118a3349b2961622cc5a8dd2ac33539112244518668bd2a40c630c4188e17ebd87712e0b35049f93b26eb29b619e2c4b9)
(k 8 20 0x5353f0b71b62a5391564ec6284dcbd1b65b455a664c45a8dd0c52cc16a116b78a917ea58831ba59cac8a31b638ccb0cb2c42c4c30b8895292b694108d4e45541b647a9a4cc2a8b130c1594e54126c05d11e4d8ea1ac448c31c65b85b95e14d1c6388da0a31d4a90b72d4c931c5c830c57c13e539529986198e64851cc70fe1865394b2f431cab05e94d30c4b89f14e50c559352c454c618a30c3374589354c46b84a8278649525384c4498ab4cc9f0a727451cc314b06308b13e3faba588c716a65816c4590e17e638d731426a5387f13325c4cca31162fc6283153317e28c548bd1926386496a10e579c660809c982285334d45b8cf2822c42866793631cc915631403b98227cc519e244ab0cf1ae28ca112a31ca38a94c426a5494119231cc309898a18a18a608b90810c32745c8d52a5330990d52a429c9d2541fcb10831626399638ccd)))
(br 106
(k 5 22 0x19e5b9b22e4528af2a22ec4894f19a4ecac9311b65145f8c31ae374638d3)
(br 111
(br 100
(k 8 26 0xc22ee13b2a24e89ba9662c4cd452a65bc2969b9452a6564c89710a12e2bd8714f430d5b4fc11e22c22c5727ca5314538d908b11a594b08b70d754cbd09d374638315412c431c34cb10b130cb90699725045b8d913624d351351533649c959302584a08a596e30cbf09b10206b5055b322604b093533c1446386d0be24c4d94928209c95ea982f9352745c89f18e9f8999ba0af26ccf1a668850d3513505f27a4dcaf0872fca98b998e9f857ab60e615e29d3b15f09f8872eed79612a65142bd67286a797b4d462821d3f08f4ecbb95b1370fc1149913b26a3a9535944dc3998e4b847824c4dca723ca48b113d26d3b0ae13f23c2c55f1af4dc2c299aee9a8458ca54c6394a10e14a4fd5f057a6a4c84cd3f26a14525d852ee9d93e0a7a6a5793733c52429533224db)
(br 110
(k 5 13 0x6c96213d4d4c71662d4548e326e2dc30c598e33343645c93516a156638931312dc31d493446b8d3)
(br 104
(k 7 21 0x4d4a0857a7e0ab2f42ea5e9a62922f53510617a498750c717a4c89dab22d42c44c8c7505310a48b14c49f0b186d2ac4c82f8bd13659caf8af54c5a8c72b653c9e88f28627c289ae1021445c8d711a05f34cbd0bd1b4588c72dc2f42e4af0b735c5193b18e2922dcb5162718db0ab0b52bccf)
(k 8 24 0x2824083c9322ec9d98a2349a84c97e34c5046788d26a9e85f94a4dc988b114235c5b8ab0831461311564eca588754ca19ae2cc2766b8c715634cc30c52a49a8a197e1ae998698c32c424451cb10bf1620ca4393f30c308a891231c1fca30711625397208751c1949897259c4c5370912dc6393b14209115512298956214638730fe2765d84c4ab0924394716e6b85f95e7185c99e5e82ecc515633cb50cf1ae2e47199a14b27619e2c64ec814dcb328e12e26c6689b9666294f14b2fc4c83c8c505bac616cb69452cc9f8c71761bc4b8bf29e588588a293b504a3a620a52ccb38750d2284589562bc0ee628b12766188d26a6d813321cb487336caa85596e50caf87d2fc284c519a2cc2ac296559224d45294f13e51c4d8a12824ec639c61795442dd312e438cb10bd33cd9))))
(k 8 28 0x36c22c244bf2f49b8cf14231413ea88670f609b504c526e0bf26ea89872e44e85ca7e33c1366293f4cc2e49f8a11bc53a761725786d96a16a27a578b91466889d867a6602a8e69f9371bc4cd5714d22c688b50bd2dcc931c0870fa57ca18af4dcac94a314a389305198a29c6486298e18e9f97e18e5e8b10bf36c5a826aa094f12a6486496a5542849b15e6786d972609310b517a284a789f0b73246293b04dcc113e9d89731c9e83a95f14b09917a4896e1826287310e27e314c918e4d45a97e6c9c630c324d702f42fc990de4d413298a6e4ec588989a2504504c938c17e7194e6c871a664fc578b51662dc6d8c31ae514608c7374668d3))))))))),
(br 115
(br 117
(k 7 33 0x31c2a29794510e5349b8a09b650cad0db4f45889f0b12a49c9922849f863a8e2545393126a1be6182a4d3162254b91762fc6b85c99e3042fc2865f8a326a295390a526e27e5f98253c649a21322b69c94f11e4fc28cc92cc14f20c9a8b1116284568a751cad9512a6534a08b31a234c6492f16e6a860856a923542c95b1511ae548df166344648c719e2e4c5)
(br 111
(k 6 16 0x1ba262589392a60ba8a72a450a66374374b12ec4d8a30dd1aa5982eccf1aa4e4b91330a999e4fcb93847485c9531d2698db)
(br 105
(k 7 20 0xa70db1da4c85244089f12a38c9929636cb512f324688688b312a2944f87510635c489350d13349782844d86b26e6786d14a4cca18c70ea29cc907196a768a1853966524498d125e5c9462a62e4648648b933c4f8b30cf2d419e56cc911254cc7023d4d1eced2b452c6b89928611e31d3715338c5c8cd15a4bc6496e25e2d4639d226a2ba33431846a665d86d1022cc678254bb24cd5)
(br 114
(k 6 11 0xa3151324264c31b62ec324688e15343246d91e192b58598bf1b631c678e109917231cd14e438430cc518e334678b94bc34461868972384b7)
(br 109
(k 4 14 0x2ce6493726252cc727e264588b72723b4688b9)
(br 89
(k 5 14 0x324978e31c22a42a43587b11630c4d8e32b43246184996a122628e13a4c7176264a18d5)
(br 102
(k 7 21 0x768272a09352866793309b3b42dcc73244cca90a92c4ac8832621522c46298204d88f4c4b118a35c4a9392ac26a9c8830a09724c4b70a3304d10d51da50458976159192534a9162314678c71da618342264b285d13aad93929a2a49893623c9994f0cf324628d5176748e3)
(br 96
(k 8 25 0x112769350c70a5955266518ad11e2e44193d2b276a7218ea489c94e2c46a84498a1ba0d51d4ac8b116e4a84a94a27c4c8c50629aa5f8ed2ec1165d81e4bb544d704198e6185445085888917cb398e29ce90931864cc3a8b10da29c9a85685388f24c9e95227c7699217e1ba4a8ad27a27c27cc50932042fc4a8ad1123749e8b12a43155b3844d456413e989da4f5630ed5c46a89916309f5c4752961322946a85ca6a26aa489513e48824d4951c28c69c791422d4998519322e45497e26a6b89e8b688907d3b44dd3d5643543b4b69464f42945589311e27a538d61da63a9604f1d451898b3e6445093318e5fa72688548499c21c22d49ba72152aa88716226431cb726a2be3a4a6875162087564a68ae9d22c45d0998fa5349b89a0951756d30c17e9c93f1394bc9b8a10fa2b4a39352aa36821d553b4e3)
(k 7 24 0x5e4c909359c3e96e1924bc4681c97e3744a89d27e518192a996e1925046e93f28ca10c92c4225310a69462c8a904d9414bc678a916a569330b72ac5342b55b1563745898617e16e979c608b3240932d43e851c512dc5495f23c2143e91211e22ca108b31461cc30c39865ac5649fa6629a564a996e2a46290658816e418c52c4259330c653c6194b146ad8549330b72d4e305b2fc15a5f8f61532c4a396725e314a7956748e131c5d943)))))))))
(br 117
(br 109
(k 8 27 0xbf0a51925682a4a187d14e30cad26a2c45b8e931c2948d0b91a227c9d0a518234426cb133c1d21d2468c11b2344cf15a27497a9e1d22945c88d15a29d3f0d126e2ec4bcbf0bf2c45093116e28c6793b1862cc749be0afa720de0a62ec4d9610ee294a728e748331562749ba6a4ec5c826d354bc0e25189355425e9a9a2132598bf12f1d24e4ad1825e8598272978a72944c8b11826185453515d4c4c396b1665e94118e34cdd1da16e11a28c4ed6d0ea2dc2342357350cc103112a528318a797229c4c85c94210c518a51264289d04f860cb728e4e93d2e42e461116504538a51262cd3f08b3a43e8a19923b4d7)
(br 107
(k 7 22 0x7184689d2dc2dc6599e19e16e7193e31c31c5194114e34c4c8e909532cb6829c9550c2549b2c41724e4b12621ec4088b1662fc5d8cf0e32dd3704e96e29c5d8a52b42c427a4689caa24d4254a533c5b8b33042dc6388b1666485b84e93e2a2638b13546c8a384eca486f0a12e2634b0856973205511472553726a5293113125e558b6aca1463b84989529e18c518771652e4b70c9354534b1095137172608b733c354c71b2628ed)
(br 103
(k 7 19 0xf24f4a086b1961964a9720ea54837d6313a2a4a39394d4538254cb13551c4d94f26e29cb11b20ea6884e5352f45289b83aaaa2c432cbb09b27ce1058a723449a8a926238410e5898271851d750df56417a6f9062c422c2c42c5374e4a386094e31237cbd1a25198a09b2869f860a9e28e538a2842a8e59452829d4103d8e227d4f28e5944ba6a29e9d97a32ce9)
(br 91
(k 7 22 0x498c335464854832c9d3546ea7a0b94f4748e114a27e2ecd527c2946ea6a0bb26a2e49b8d3274951162b615a5048112a1be5289d29a4d44694f0318c32bab28950d26a94711e3a420425cdf1aa55cc91ba6286a89c8408e111a52c3b95a294a68619aa3a4c50a9192295490d551c9aaa2187374a38d318a2e4648e11d26386f8c138c768d9)
(br 118
(k 1 0 0x0)
(br 110
(k 8 24 0x6a8c30298a4854c950b6a895b0874f44daba2aa26d410a337ccb28a2a450c4197e30c5c96215d32c9a89928229c988d31864e84189d0c129cb304193f2b659ccb2ae4ec2c52f12e24ca38589aa4c4698b927c2a44e4599430d222d4513114a554458a929226e50c4c452a725547f28a4f459aba0d35743a9675c42a44c454aba1665148d29c30e5389caba9a8b12f44d4988e91662f4a58b131426a6a89d95a51caa9310ad0b893e50cb38c6196a384fafe4d42646a89a5552f17e638d9)
(br 106
(br 101
(k 5 10 0x5085093521c5749792a1ec36426aa08b34f43788b1424f8458d32b429cc3)
(k 8 28 0x3049f0574468bd6a449262545471165981829e9662546394b1629d89f88326a1d4b38d92b62ecc311e13e5087b0bd13e30c30d3d18e3652f0ad26c1355944d4312a62845694121c4d4588870ea2b4b2926538ab0aa8872b4534c90ea0ea5d8649564d44c44bc569a64d4648d95ec2ec7b05d8c628e69898aa62cc64a9e25e2c44bc9a931176548b3155324b08d917428a698d95944dcc331418e26231d512a69a95909555426a62a9a262a094b13517d254ada7e524a289aa8612a294508992cc2cc9f93a24c648c08c531e524a094713a152314d3192978568994ec2b53d05994e4f4c31b22c426a3e81994e26c264a91865d859cac84918d4d54532617c9d93d2f4e90872962fe97824d4d173296259650ba5d8a592f51c4a8c91472865ecc793f11654c9d93718a30c59951554244a38be877122564a59690be5d9534d4d1))
(k 8 32 0x1c22b4698be9a209f4d4a28c909885593138c329452b29e9351662e539286384272a28b328610a689a6264608e91b25e8708c302f4c91622e5451c23a49a9a638c6c91a09897d1562ee718b34f4bd2863045889913d38417a304a18e3344708d34d4748d925412f29655cd11a62647197a3a45693a0479a22b4b69652ba628e11b238ca504dcd130d4d19609ca6e688952622c4698e91c63846c86883449b9460fe3596727a29d3925e55c428e315a3246c8e11d25e97e02b53730c2b4c93444dc5e8991727185899625e748c51c263827e09f28e23d3d11228e5086714eaf85b0a9a8e3799628e3d8bb2c4a493715a4bc5f89b97217e2aa4a8e32924ecbd1262da324c29792c2192b385ea9210632435a6e23c4d8b129a504ad98a10e988988e32ac3144ece330c1465e96617a708e914712f0b911c5597313f2fcbd10624ca085e9c617aa493d13e272314c9344df))))))))
(br 113
(br 107
(k 7 29 0x14b2545587d2622e455cb111a28c214df2a22844e8a52764dc978ad27e2ec27a6898e3549c84bcc71aa2c45f8b939416e699c23a46c87284bd31020a625ec4a95d4ec6893f2ae2dcdf0a09caa58c71b20de52cbb0df089025aa2388b913623468a6212a5d94f27a504a59565e8cf)
(br 105
(k 7 21 0x16e5d8b52721722b62dcbb51c16e5da6a4ec51c5a9671464e53713116e6f8534b73444f93d0850d127a9a94511a28c9b8cb16e5884f4b72944f44698e16a708bf19e2ea59cac94b27a66c2cc5c95912aaa89d89b96e1465a9592969c9470cb2fcdd1b21312d4ed)
(br 108
(k 1 0 0x0)
(br 114
(k 7 24 0x2ba748cb28e53c2448d25e4ec0c2979392665089b9be5280a505691a9da5e9b89b2b25098e2cc2669884e9864f44dc619be2cca90c32dc5d86f97e16e5c8b105f9be5e830cdf15d3a45693b25e2e4b504bcab32c619b61d22842ac4a8e95044c5372d24f42d4b71762f4156988a2a7a282c189909b4ec5a8bd2e45045b8a1554d504594b544288ad1222c45f8b726a5845094126236cdd)
(br 111
(k 8 23 0x1aa5a455843a7a5245b8b10f20ab1265acbf2763442fd732f4508b384aa7628e9985ac4a97aac8bf0bd2ecad84a9626186a96a0ab16a68abe33c19e2844a94713d4c4d526a234528b715a4bc5d82dcd12d54116303689a972514bf5acbd93316a26cad93b27a2c45b89f4dc2e45548d1372a24a84526a1d4529960cb1565c8bf13222450933126504618b713a1862fcb514a2a4568bb17a768e915513b03ea72aa8b395504aacea887e0aa5089e85230ea3822a62588c32ae574a293f0b12d45b8b309d33c998d525e2e4dd)
(k 8 31 0xe90448a69222dc408db2d54b13a27c9c84c95a2a4a095526e2949785a97e3b43b45f84397a2745a8db2e4041986a587517e5a95b2924f4a792f10221c4c88d1525549c93713e2945694216e097a6e5245195a32ca12722e4619a2384c717635429c4b9412ae0c31a2384a525e535370bf11a0ad0fa264618bf146508e14dc4198e1862b47099e18626aac848a960fa2c859ca5ada234751766a8508d117216e6d9da2f40ae9d24998e2645e8b715a2c42c4c31c24e4768d519e36cb53046e8ab))))))
(br 111
(br 103
(k 8 20 0x186598458ab12a4bcaa8ad0ad9aa5d97217265854cbd34c1360b613e19b5c48126c17a26d5b26e518d34bcad2c21366e89999619616e4d8f62ec2ecb93240538926c427d812d297853a9e2244dc9b135504c92b651c559b63642d46589b1322f4a084bc9aa822dc2045bad217a20d7d17d57cb99922825581c8a7282989a209527a419332ce4bc26c598932ce2546d8872b42b54f15550c9f8569411d41669b93e07703b2a459481143564ad29a14a598cb1a21165c976708e9)
(br 110
(k 7 27 0x314314cb09c8e630c3243243253918625c1e4b7262a894322c32c6d17314650d4718a4cc1395c4c926218a9e9472662649f0399965596214727258a6a24c2c45194e2cc7482c4c92e40e620cad87b2c2244a29924dc5889b1562cca49352824c45b9ca192548589aa12a698d9)
(br 106
(k 7 22 0x5c82e62a25f8ca53cac89f1b1234b92aa504bb063ca38bb17a5c9351422a53114e26c628b526e504b10b14ec4ec588a70e24d43d8931422ecc90bf09b8ee6284a9721724089897a2ac599a61312665095910618a648b31321325f8bb30c6c85c86b8b29562fcbb126262aa845ac6172ab95d2664fc2fd490aa97e53ca4a6a4ec5083c96a324d1)
(br 92
(k 7 21 0x4384683593e1965f93517a17e989da274538e5054ce52fc539c21c2588ac98a1c2598428e518a5d85f8a71324c4d316e17e1c29c92f13f1bc40870a624d46988327a51c20c4886b27e08e5e8bb2ac4f84f8e52c43b85e94e2d45b9a218a2f421cbb0628e526a2f53925e3585d8e610e1985d87e0b618a3593e1764184687d16a4fc4e8ed17a3d84e56526a2ecd10b108f3146899617a3149a9a627a3146896e648d9)
(br 89
(k 5 13 0x122628ed2762f46b8cb16a36c5086d85293e2b44992f1762fc5a8bd3846c8e9)
(br 152
(k 7 25 0x558a71531565d427ea397e0bd35cbb0bf57c658a706314734cb113e2dc2ac149254659565a45d56310a16250a8e35c5b85592f57456a8213a16eba92f27a5a9a23942d4569861a6112729da36c1dc5aca193d2b24d45d92f14aa988109335ca289d0ad4dc9f86893332c3449f13d1a29d8254731a2588508bf36c5a8b7384748d9)
(br 82
(k 7 19 0x1370bb2f4589a64bc9a8a92724cc6b876996394284659c21da5a85697e1ca6d8e91b20c52762ed372be21ca086b8bb27c9a830a3289d31427433e1f8973145da7a5a4cb09b89d1ae20cc54bc32ca494e2661969d8bb126b08bf0d70711426295a26a2b4167505335145144cc9b8931cc14e9b8ae9784ccaba824789d96927429a5a49baf25f9b63a4c9)
(br 159
(br 54
(k 7 20 0x708bd1963146c8e909793b292315451a24d46c89aa7254c7481b65f8d15140cea2a6a3a462a8213327a2b4db139344768d75842fc2fcdb4dc2c415227c58a663e9531b2314cb15b08d15a2fc978a12d21bcdb18a2c4688e913707d18a4b9964e9922dc698c3)
(k 8 28 0x659a22fc628b71b23a436c2382389d1aeb780b09316e344359060931daa98b609d314658de18a5f84d4db0de2dc06759c4e8b14bc768d71a232d8715b1a24186897ea28748db1062dd610349533145f9351b69b99217a18a648bf1da364c31a617e18932c2c2a093736c205390812c4196628979b69e8a99a2648b70db3b4324bd1b23a432ce11a64489982826d899a6a2fcc927654c6b8b71861925e8b51da328b11b2384748d10659b62d4708bd1863a4688c51cc3b46d85e9ae32c6c8c51d21963b4c32044dc588bf17a384748c50ed30c4dcb523c69834cd11da3a46c95625e3145589e8833445e8d71da36432ce11d234c9d1ec27a0ad5445145bd3517e4e8a289ea5eb489a83595aa085f8cb09d2b43b0bf15c4bd8b14114e32d6136c9b95309b26e6289a8a0a7632c6291e18a4e450902648648629966186197a35c2dced15634c708d91d234497))
(br 166
(k 8 25 0x2a84bc411d4a710a27a509b630c588a48bd2fc558d712a3b472832939314698e11b23a46886d85d8b117e36cd116a11e628ed1b22f4748378b10bd21c2049314e2fc6b8ed09d4bc3b56109993a3b49f1415147485556f2c25143a9b66482f4bb34c394314cb29235c5a8a915617e284db1da2f4698e11b29b9121a22ec6d8ed1a635c344344bf0d12f4508cb38413e65832847976162518cb3143b4a71ae1165f897899a6a0a74dc99a8a28a4289e912276478a28a7504514cb17e6d992364748c31b42a45d8b118612f28a5a440829d452ae52499a6e14ea096111e11e5f99234c618649966d85f97a1612eca38ab1b632c9b8c33b46b8b50c91ae4f4e50cb3146c834cbd2823949a8c51ae17a5f9a23a47b)
(k 8 20 0x3445e8588a09a24f46d8cb3845b82ecbd2824e44e93d15a6b86596a1b6768e90514db1765095313a39461c34899149274d106da7632ca71d22fc514ad1ae1027685d8e51da479923646286d8b29621a22acb715213a344c51764dc324e517a364698649413b416a589963a42f45b9c20e518a514b12662ec6d89d9861061b6979924dc698d917a0b9a76648c317a364629da1a232ce11d23dab61ae17a698cb186314196a98db3b4748d91a21494cc1426da824bc629390c92dc5e8d312f30c6c8ab1c23a4688cb56c27625e1d4438aa8ada8a9d9b64e4c918635c708d91d232c688c55a497))))))))))
(br 109
(br 114
(k 7 21 0x16630c5e8c70598c7374468970dd2ec508c32b43846b8ab0972cc31cdd58408f2ca534ac9ba568b112e284988cf1662e46c8518cf35c5e44697626a61a721334e4639410dd4dc5889512e2ac508b3172266384cd29e3644ec58d4f1ba5d8cf09916631cc34bc2627093b26a0de4d87095625c4685d9425b8508ab12f1662846199a364cb)
(k 8 31 0x29e6b80de74a9e2f4528cf15623c978dd29a324658bf26ea88374e957c35ca913250c2ca9b8a785553b4dc4294215c2769b89889f13915d6513723459c6593752cab1451374ec5092e28a285573b42ee7696e30cc113a1922fc6b8a526e2e45e8dd31c688e104e428d314bcac9630cb4ec4cc9ca8224c2b44c4a3196a684dca3554e10595312aa1a49c9c218c3f9872d64cd890ad19612f384a693f30a99abe1333857b0e12a43855d0cb53c2667096e28a6187d1a24f42662664789d2dcb493f27656cab8b329a11a518811722662e459982284ed01469ca5e709ba6682f4559da2dc748c71ba698d9))
(br 118
(br 105
(k 8 21 0xd72ac598dd0b318a5e8a999a0b32d6264912b654c9988f1024dc9d8890a30994c49b96a374548cd4e450c4e44f8dd1662ec9926e4ec4c44c4a32f430c9b99a2a46c8c95344cc49859899ab61264dc628c717e3254318626c7b03c93d18aa18bf1922cc6189b4ec286628c92c20f6ab9531392cc6193b136a584cc7b27624c24c4f851ab64489b16c31c2cc638b55046c84993b204a884f8b33241024498613e294598a32854d14526e584619765684ecb50a50bb5356111204fa9a5a8c354c4b9310a931c10a2245498a4e44c881122504a58c3176284ab28a748284c513e1f427c890f23a44089d93218a27c74956364cb)
(br 107
(k 5 20 0x35ad62444f8b528d3929623ca68cb1364ec55839466a762aca59761ca708639a23245b8e9)
(br 101
(k 6 20 0x9884e4bf50cc72964ec5086a82ca8251c16d2c6224a29534eca14dca18bf16a264689ca2e47087096718e15c9b93b28218c558a116a554439821ca2d4c30a598e748d9)
(br 97
(k 6 26 0x1ec1615ec7b4cc518bb2964e45b8d1334344c70d115a2dce102a4d504a83595229cd510a5b49b82d2604d51ec9b86aaae9a9490999aa5986a953534a1282224cd2a22449c8e11a22ec568b74ec6e8e9)
(br 93
(k 6 15 0x1a20d1304b728e1822cc9998a394648649412762dca19472662ace90569c29b8bf06496e2726283045996b28657d6118a508629c213a27c6484f942264284a514551c5b9d2254304d13346c8dd)
(br 89
(k 7 20 0x2962344b8649422f49f93926e2fc7285c93d10e4e4a08a30b93042b2608609aa4f86a809aaa942608c652449852ca48891241922d8338f61fc4990228aa08d089eb0228aa08ae94b35a525611842ee408bb947284a094b2ae9d849936304e93343043045f9d2354c50c538425c7489d90e28c305430c14fca38a1a724dc3053312a18e5c95918a2f44f93d17e6e8d9)
(k 8 28 0x1330498c11949989c92a708a90c128c23cab28e2b428cdd1424ec5f8c50a93540c126c408a133499883116564a89311ba64828a2144a91204b4eca518225ca699a28aa594709e97e9f8a985f9c25249d94d296302a09a732e55ca3a6615b4ecd517a314558dd1924d4989d22e458c5189f0c133456c60a7255c07520cab192a58930bf4cc9f95d13a6885c96a1562fc649ca1410a5143264aa9370f65f9a2234ab88511e534548ad16e11a266409d220c6a860cd13045a8e505e8b913a21d3917e254ac9492662a44d89309b4c4dd1c2638d9)))))))
(br 108
(k 1 0 0x0)
(br 116
(br 105
(k 7 20 0x6b95228e09a2b4a595d12f334488a90199331411244cc5f1313349518459d790d38e60ba15abd8cd5e4810ad54416725466949282a394b1dcd52ec2ac6a9624f413629c4cc953544486a94a15c3293d3142d44f4c527c55c46827a9794a5894f14e6789d856d512e258456ca12664c4ad2d62ac658e10a38aaaba4a92f155314b104196229c3d8e11965a83d8ab354c7)
(br 114
(k 8 24 0x538a685a98652498852a662623144c95f2925544e94514a52cab276658a113112e5b852897040a765899e2ec5e8d50ab1aa6385b8529454c457d410ab5849e97d1aa54c9d8cf13131c508678a54bc5999a16d132638a72ae57ca89452721f4a782253530c5d8cb0c30d513a23d6d19a5353114d2d4185234a7a9651429cc329a334b314d314c90282aa9732fa5895929a2645299e2cc4793119a3245393517a6e811a5299633414c539ba1564c42ac5111a1c4b594b1222c4c50ab30cbf)
(br 102
(br 103
(k 6 16 0x3b8c90c901dd2f272a389706f06f514bd14517a64854c892dd410c90c92ca4c85d2b2ae8a38bd1262dd3326c26c26c4f87b204831332946a8b3)
(k 8 25 0xa985993a2542b8a9a8e27a658a917a1c213e9f8a92dc27e2546a9392aa2dca995299854cb726617d32d31052a625f85ba7218c5183048d19637413d19640879112ad94a4e4439472ccc501c46094a1fc9c83f93e51c708cb0ab2dcc503faca51c9e8ae4cca2a921393040892dac089ea626287f0f60c24d93b29e5ec234628de4e4a28a4864af65a96613d1ba5996d12a1c49c82054d08d3146e93d0e24c470939524a28ab57413d574b32da3744a93a4cc5b8a917a498a489915204b4cc5b9532042dd71143102448408a22d64cd3109989d9124684e8831565495f16e9f86489312a1844e9591aa3885998a2860b6449421431524e8b713e658e131c2dc5289513e0c9204204d513e2dc9914d28a2dd410a9a9a2be0ca5ba8a354b5855945574bd05ea8a17aae8d5165504374b74f41555345b9025943b9c22ccbb))
(k 8 28 0x15a4d4354264ad10629c45ad26493316b16212c9d97d2d43d8cb1564fc0b62d48929e15a9f8d50711925385749f8a1186564b096a51c7f0b7274354a39562a4354b10b54cc29e5a85a9626585a94725411e5aa5e3154b016c9d27622ca49920b72753f14b1922842095115d1923496d302196196588a7126cd86f2e65a8649564cc5485a98aaa8998c52fc1aa5a8c925e2e65889306a96a3256d0934d4539ae16213e5a8a757c13308d324af9421c53b33c7098e2ec12f35c5053528a4eccf29224c204c92662c41bc9987d12a6385894912a4d4b501bc712c628a4d87312e336418c927a6b9392be5e8ab0cf17a619310d716a598649762fc7089a8a712a4fc44853a8e14e5e8a92662fcdd0dd03890228c998a918e5f8ab314c1))))
(br 112
(br 114
(k 6 13 0x50d5327250451825e61ab62e49c98a1724bc619a22f42b4cd17e0b924c25456932172688b513e1ec518bf35c3342825c93907625cc52dc2e4b3)
(k 8 27 0x1393142742b22b441902504524265730a19365545083d95ab28aa9069a8564ad156ad814cad14e5299e3152f1622b6136a989318a5b8bf1830a98a996e568a7149102628dd17ead9732ec688bd334334b516630c9e8d70d70174ac8a62b89f82ec890bf5253d2b22e49b8a293d4e49309535c292298a327cc526617e4cccd2620a3314a993f0bb27c5599619618a292468972fcb30ac98a4c4498b32d46e8368d7266524588cd2dc618548548cd33635c330628950ad27c6b866b798513350c50426c4f4ad25e9b85712e3143149f07935c730ad1411ae9e862962266668a62ca4cc5d95f2a627c3153d29a2dc5c92615a6199e1862cc5b8dd1625e98215212f16e4f44daa65e89a8a529cae89a96626e2f4668dd2ec15a6b8cd3442dcb106696e15b2de4f429ca91769794f2b44f8b333cd3))
(br 105
(k 1 0 0x0)
(br 114
(br 101
(k 8 21 0x5b4194ad1370891665a93a1564b8224b526e2b42cc8d2642964cc6116a25c2865a93215a44a5e2964cc4e98a3342669889880ba28e4e8d62358b4ccab17d50c25ea58b8a6e318c59322666284e8ad0c296b2a64bd5d122469352cc296978a5922aa9522962444b85a90630c0345aa8611e9996e14a07f4eca916a67850cc51560d25a8cf1464dc998a517e224a994227627619a2b4a14dc679ae0bf16a348558b21311a44dc5a8bf2822d2aa8ae892a4813a1ac491562dc67a922661ac1d48315516aa986119e34a965083784ecb758c9a82aca52d6998a08d7276a8897aa6549aa0c728433cc31aa6882253514a514ce95518d13ac98d112e31429caf94718631531131131514b1951272585850b09551a2315691470baa6a5553b14730c62a62b683124488d5a44b95518a3457d1331a20ee4c88733c30cb304383295f3064493b23416a98aa633c3d898a920cf1c565534c9)
(k 8 23 0x16e3544c862a8628c998308389764ec508b51ae176a089b17e28c3553919a31c628bd0a317e6e97216e5486b8ad286264cf0d72cc26a564468a512a5044c952132598a717e61805ca86639164d427c6e94f1564d49926629ca326231431cd514333c33cb30d52ec2fcc332405f0832c43b93333c528a750433d3705193733c5b8d553c6685b96a0bb354a19592a25044f93519e4f49b89b35c35cb308312f2ccc30b689e89d1261ad3931c6796107d2cc5d8d5324d1))
(k 1 0 0x0)))))))))))),
(br 116
(br 118
(k 7 21 0x652d4a7877296aa8478892bc6b8ada5e4c44b8d51562fc998e131c36cc1055c77063214c110228a528972b651ca18214c14cc10a608a55bc10ac08a532e9794d0999022f21144c55730553093141116524b514927c4b8ad97e16a65a6e0d622c3b92f29232cc7155085304ab34c1a6638cb0cb2e44b86996a4e4508b71ba6c8c9)
(br 110
(k 7 20 0x14509506b22d651ae2e44d93b2864bc50ccb3645493f15e4cc968b50a29661412cd5525a29c6282a4c52fc514c30629662f49f8871b64a8599ae2d4c10a48c52ccaa8cb13e5142e459a7a11a5e8db1521b65f9d60aca5a4d8bf1594fc5393112d4dc2fcc525e2d45982cca72b653cc117236453cc917a3ace5)
(br 108
(k 7 22 0x5a8772dc9e80d1295371965b91e29c14a5b8cb27ca3869a7e2b4a78988c3172638418b91663046982e46589e30c518c7126a789f89f89b14e25c4988117246815c8d14f4f4a487a16a4e8278c31262dc7d09da7a4dcb794916e24c6d0bcaf854446a9e51c4e93f23c50c4283893a2d46993e0b7294ab94729e2143e89f96a0a51665b93a2347f35c29c59a5e39c294e509e9ae4dcb186ba8a1ae5a94d2b22e4758ab2724c4bd)
(br 114
(k 6 24 0xbe23cc9050c578874b45595f3240af324c71c653c9ba62538c113226c998b90c9314a08bd1d609895e6296d276304719372925f86396e2822fc648eb14a67850cc71923ac5f9aa3444b4b5)
(br 117
(k 7 19 0x5386597e2b42a2639ae0db31cb519517e4f4bd0bf27e26ea78cb2724b41f4d70a751c32d3b13729e294429570bf34c29cc10a525c32c9b94f2ce4e8d714351c63a6617e2a4a88548ca0ca4684692a17e18d450b2b2e0eab593f12a4d97a6782d4c732431cb30c92ca534598c73144f42da5798a54c5984cd4331c54811cc72925a86392d34cd5)
(br 105
(k 8 18 0x9e8a509f282608b909b2bca689b97e5145b8d70c50a94b4d510204fa765f89690656c14aad9730a28eea793610a08b295331361d4234ab8752924b4ca899aca5152f03590a0975544694a1dcad29c4cc29c4da5a6a99e0a8952a49472d42dc6b8969aa4a82945aa6e314559a21aa6d8a79732a656c3a93b2ce35c5684f96a51c07f51c29d2f2b459c5694935c22c9d8db2d453cc517e32d8106915e24cd512a0af106a187f28e0fe5254f14935c4f8cb19eb5824ca38db2be5754318a59ca78a38564b518a2358f1c2594315a50db2a6a68a695a5384f9962fc678d75544b46a8b51ae2fc2d46a88714f24c5f8d75242fca48b615a50897aca15a4bd3b0c516a578cb18cc7)
(br 96
(k 7 24 0xdb1862cc548a513627c9b8c50af38c057d4526657986274568c5146719492a61fc4f93f26231ce727a0db314bf0739c65e87189694939c4a8bd1862cce10c327629430d4f0c34dc28a5399215f294bf33c29c4687f27e1ce11a2a2b68c25e8b508d31c2f4c31662fcd7)
(br 99
(br 90
(k 7 18 0x1962a432d672921490da3854d186458708c36f439c708db1ae9e8a88e11b639c7d07f234284738cb1ae4e832c9d29a1ce32c951431f422d3d15103421c658da1ce2c8a7a921ce20ca48b719251c358db0f632c3114d2a432c648e71ae0fa7e13a22c32ce71b638464aba2ba1ae3542e863116b59472922dcac8a4992192498c30e11ec1455755511a274cb1b657829d5314735c9d8649ce3846a8ac99636d2d)
(k 8 22 0xd50e21aa648950c92346b86786492f1c41c4990508d71c4a704c92f2e43e8ab17e39c2e64b56d08a66c29d7b2b618429d433244bcd72354f0c91ae4eca793f1fc274324bd94b19e4fd43065916468648fe14e3e846932b58988d717e5481269d8950d622c3099219e39c8316632cb704ec7394d14ec3977326276a794b2bea99571ae618648468c329e1fc3e9ae2749f8979ceae80ab254af32c04aa9e478532a4c496d106738b898612e5c95b0af3545f8d74cc10617c6593339c5395b28636c5c8d517e628e1))
(k 1 0 0x0)))))))))
(br 118
(br 108
(k 8 28 0x12f04da761365c89799522c419aa0fa0934eca8823a825f88f1161aa9b8c11372944884799a1526496e04f8fa6a8d60a1324a68a28e519aa08f61922fc4a8b91ba23c60a6a06d172354bf1ba244a59371c22d43da720d12dc9b88f18298826d2f0a52b43d8508988ca5b8a2ab60e14c48f29a0b74c4a68c928ab088109f192608dd2ec2ec709461725585f8235310ca156a784597e5c85f9062d4cb0651462d4668bd1022e4478c129c2b4338b91c24c46098e1261312e49713b2ac2e4bf0ab504468c90cd16e509be39c27a31cad0ad3043053117e2622accb0cb182bc832d3130a388568c72545085292f524d3)
(br 110
(k 1 0 0x0)
(br 112
(k 5 10 0x1372dc5d866a661393349d16a11e35c669373945582b4bb136112578ab18a608b9)
(br 96
(k 7 20 0x324718df0534af14a2b462a6e6d89c8b714327a5d9350af17637d4108f28c538c51c6668cb0488a2b321145555d08920422c5595a0c24f89e9766593513131c6a8cd192738aa93109b14e3252f020c7d28a324528b50e225c4e464a622153b12232c8705e9794bcad03f88d14e3e89710a15a1f45392221c3882d9922ecab0538ad2243893e0bbaaa4c455aae2f29c84f9960ae5745546d12e32c3d8ab4ecc509736cd3)
(br 106
(k 4 8 0x6d9be1be6489e99a262728d10bf31c31ccb)
(br 92
(k 6 21 0x7293915e1a26389c99a32c12a9d93913e59412a5595e0bf2722449529a2844ec4a95659426e55a8a13728e2744f96d5544509d13e5299628c5e89714e196638cd18a324df)
(br 99
(k 5 12 0xcb0bd19630d2f1222eca58d71ca3344ccad8ab39c15532cbf14a52c618d719a39cd1)
(br 113
(k 6 23 0x2964ecdf0ce618e726e16a9995128a4e430cbf15222c4b8a317636c688c5028c874e428c9f17e32c5d89134c978c9)
(br 85
(k 6 22 0x2249f28c4c4cb13d2720b532c124992a218a32ca34c432d4d12e6b93b0bd0792444d9352b4d31522fc618c917639c6882d4cb15a4d44f8bb27a50c5f9be192728db)
(k 8 25 0xbb52c4d93b0ad0f65e8af1b65045f8c91ce2d4668b71ca34435ca68a594a1a69c87b27e18434c9115e658668aa8294df3149c88317e26c4a83d8970a52fc5d89b13b54c998528ca1125e89eab628aa68979865686294913d0aead955155091314970b518a9885aa9a4c9a639c72815a729764e4d71a21be08a1b43283f97a272979a62eccb0df05b8ca37ccd36d370c31a63441a62fd450d32945186d9765685d8c316a4c4699be1a637ccb05d9be0df2ec5f8c52b468852cd30d32d46f996176334db0129a661a6e1a237c37cd325c37c6d8d119a394244658ad1ca4e42f53726a25e999472aa1965a89f13d3346d9a61be64825e569a661aa64082dc7393f2864c4568933246f8334b736c978e517a35c6884cc528db276669861762d4cb23c18635cc91a22b4978b50a1976344e526209794b4fcc317a50cdf05796e2fc6f9b607914a6f99634c9d))))))))))
(br 114
(br 108
(k 5 14 0xd525e28c6b86a9722545985fa622b42cc568b52622e4b70b33445585a8c91ba678e7)
(br 104
(k 8 23 0x314a89434b4aa94f10e23ca693501bca1946648b919a638831360ad25a58559276284354b519a5b84982e54325ea493b26a6e823c519727084ec8117216ea193f14a274a98a19ba1ba20d4f2721ba9a8a718ea082e4a58cd2dc428c90ee4b4b30639264d4599ae1c2504ac93910622c59a6e0b916623c22d5b29e29cb739c39c9b89b16a2f25652d1ae32453c64828c9b16d50c648418c91365789d98e96a721ce5999e03492d5a4c92821925c89b16a1725b4a49ae3741be5c93927e52497819489172b794f14d27424cb3384bb)
(br 100
(k 6 12 0x304304dd1ce2cd331aa1822621425f9aa2cc7394e0dd3046a8c21ce5a87598a2863146e8b31ce4589a8c50bb2e4df)
(br 117
(k 1 0 0x0)
(br 109
(k 7 17 0x37c4d93316e354a58bd2841be5da5a19e314910cf18e55826c478a72822dca117a4cc7195e0af4d45b4a70578692f53928a4c4a086096626c4e4cf18a6e8a68bd0bd4bc6f8c716e738599c22be26c568b718a38c5999a2762bc3f85e9362dc999310a13142dc6299a17673862956384b9)
(br 112
(k 7 26 0x558652e409a5c9122620b25c95a4ec2ecc1136254194a10b92bc5a8a71660c78352da55d31016493166a4875254c12762845c97e13112e26c399471224d455c489691729d83dac6262a597e4dc9f9331824bc284b513a2b4d509509b3545246097e2145085d1512e4568af25a2ecb70b31425e8e71691aa2f49a8bb2fa5044692f25a2d4aa8a11662b45b9be1366684b4298cd2b62fc569612dcc5)
(k 8 28 0x1412662665f8b30b49be284aa95d2824b4a78b514e1be2ec5397e4d497a622dc738cd18e2f42dc668a317a54cdd18a1ba2ad5b05f9aa33d4b1ae0a69aa4c4b929e39c5a8a48a33745e8cd18e35d43067a72176738dd14e35416a5d94135c2dc6ba669d84d8ab1ae03797e4d8632a650c428ad1462eccf25e2f419a6798a2cc10e292598c509323c5396e28c558558b32fc6b87717a6e85d8dd18a7398204ed392966e97a4bc5994d28a4d4988b5176146628df024d3137cbf87b2c223c9c95b276284a494d1ae314bf16e304e3)))))))
(br 112
(br 109
(k 6 15 0x12e558c308f15638c9b8c5262519334e41dc30ca11562bc428d11c63140c0a729692e56a5e04e5494bc4b537266594ae9466e8cf12f26e314b73341569789997e4b4598d31a2274df)
(br 104
(k 5 13 0x19a2ec698ad8aa9470852b63b842b0aa996115b2ac4a89d04290e5c8b537c2d4d5)
(br 94
(k 6 20 0xd92b451c598e315a24c42895304aa8cd1ba2fc2924d4eb3547384c43c83d9722a4bf30a5ecac81d53115ab885ca5a59c5993f1220754c4599b2334698bb37c2bcc5)
(br 89
(k 6 26 0xcf06999e9789d1463544b4c10b094927a24cd50b21d44886a93e4d49c8c1172294718bb12e4dc539b2374628e71861aa2fceb03f8b71354ecd32b62ac498e726657c16e69a5e4c49f8b91aa364df)
(br 98
(k 6 15 0x1d622c14e20cad9d65789112a2d43b89f00842683b89f5ad492fc3185290615e738a316e3ac2b44b4530f66789c8bf38cc10c30ee38ccd)
(br 84
(k 6 17 0x37c354d30c11aa5542c8608d516e9789f11e678668d34ec2dc968b51be9a86792a39c06094a9b89511e1949796e39c679c60a533cbb0cd1d66e8608989be5f8d7)
(br 79
(k 6 14 0x75826e969a63accf09694a354568af1ae2fc498e73040e334ca89610ca23c518d51ae9a96e37c304738df14e34c9993536437c738b517e374bb)
(br 74
(k 6 18 0x2fcc116a2dc9c89d26a0b726a5a88725e54c284a534c34c989be39c9f87597237434cd7033ea393b2fcb293d19e9a8524d352c998c113a3ac9f8b935434cc30cf1ae2d44d8e714e30cd9)
(k 8 26 0x13c56a5a33c5b8bf2a63ac618d71b23741c630cb513f2ec29ccd1aa37c4bcbf06c8bb4bccf1ce13137c4e8b719e2fc6a9723186c8d31862e44e8c115a2fc2dc4cd372c651c9f8991763ac6c84bc4b9372b6568e316e6685d93a2342dc50537304364d733c35c5f96a19a6f85c8d727e4d45f9aa3746d04d96e35c15e25e6093653426d4711e364718d312f0d7304bb0af25a5444e8d32c65099e0cf2ca668971224f45b8af27228c5a8df1a6354a706092d14e534cd14a28c478304cf2ec5b8d51be1826ba821ae2d49797e14e51c4b88f1822ec718bf1ae24c8913f25a51c978bf19e6184c889262304224bb1b219e6989796e30c6a8d71be2fcad0c139c0b59493349f93333d2f2722dc6a8a31be9d86985642ea6792d26447a5e2dccd186244519390cf36439cbb0d72d45f8d51be9a833ccd374770a399e17e6085c9be0df29c6995a1a65b8524c139c5a8cd0bf0bf34cd50cd3748b)))))))))
(br 117
(br 106
(k 8 20 0x1471ae26c32d511162f42f45d89d27622cb303e8bd32c2a4a711e05dad63255f0a3ad69a83ea860fa22c9b15259827cb31ce25c5492d1be2bc6388f4ec1b2324a48bd32c548b525a31c47a5e2826ba7a0a932c2a4a70cb292334648e72cc5249f9ae166639121663046f8af0bd29c3a8911a61164b45499625a648ac8b309a9ce9989929226665976176304648539961969d8ab0a71965eaaa06f2666592d15f22c648bd15626469a5e35c950bd08b266544cb16a2a635c57a5e1669686b98e50832c4f8fe29c2863f97a19225e27c9988b32c739360999969faa213250cc71a65684b53515254c5a8df37403e08b4b46115a2f4d32a625a14e309535e454820a6a2f26b8c90bd2ccc5)
(br 110
(k 7 20 0xada6e2cc538cd36c45836ccd1369c89513e2d4548d909e91e36c599530a9264bf1be12a57c9d8b30539669a859a926584f9721526086098a1461162ba51a9e06728c238975544e5450a78ca968a19350b328c978af25a9e8598db15e0bc9693225a36d731393045f8554538fe5144b89f17e36cad152314bd)
(br 96
(k 7 16 0x17a27c718c90e32fc6f89f9ae0bf17a2745a9960f2272a08a735c1960ca2c90e05c2b89f4ec164e333c53c2540c657935204d7292554598df1c66284f89e829ca926aa4853aaa658ad186314968cd17a37c649ce2ce50c23c5fa6e2ccdb)
(br 111
(k 6 18 0x518c725a4d414c509965e93d18617647861a8617a5389b1661ce2449c8bb4dc2444f8ad26e4bc5d9c614e38c1d85f0ad1342b45926654c2f52f0fa32c9b8892fc31c1122bd2d3145f9921362fcdb)
(br 101
(k 7 21 0xc32fc2b4254329450fa2b453aaa5246680791f47f1362a46993e0d319c539472842aa4f84f8f2568bf4f4514b92f43348f09997a718aaa5a28209e194a0a7e5dc5383d83197e19463c479520caa383394e5a89b13528a2a45a93307d11c14ca708126cbd33c33caf1ae13e0bb27d3f13d2a44cc811164bc9a8b339c1329793b1514f4539332da4d4698a916a35cc7)
(k 8 29 0x18e6b8669b625a31c6b9ce38c5f85e8568b335c7189699e0a34b49e94514a4cc9f89711e17a639b619e2cc5d8a9266214478c30a33244a8d719a73a860c527a2ccd71c62f4324d919e30c19e4c9b60a734c9d8a526a08b15116f22c9b06f29c4b58316f5e429d470c607526cbd1c66299e50c4f8b327a2b45d8d90cf35c5c8c30af3244dcdb0e31ae3146199a18635c4d4e32d4a34e412a6385045c8b523c2a4c51862f49a9ce1b6668d91a611e0930c6628c717651d3727a2143689f35c314e30e70bd34c6c8c91c61c66b9461a635c5a97e17a334648629a62fc6c8e30c509938cd70c919a35ce72b52f))))))
(br 115
(br 111
(k 6 20 0x12f1722a4a99352822cc1724a8b313630c459763744fc5987126e2e4c519a1766389b93326a2cc6385a9766586181e4350ee30cb314e32ca993b26e2944493d26a4c4968b718e2ecdb)
(br 102
(k 7 19 0xcf32454833c8127e2a4a312631c525331062acac85049f2e45e85498212d2a4af93b29e56ca19330a73146b8a11369885386097a2ec2f54318e314679861721ae5b9a212227a0fe998c52b64f94b05745f1a55253113a05f4cc3553118a56c17d4b4fca913f266314ad94d0d293d1aa2f89913d1e44f8434c47702ad3d2ba2f93513a68817ca909d27ea598e02a465314b3a661029a84f9462ecc11ba658e3)
(k 8 21 0x3144b44f9a22ac9881a2a39969995b29e20c4ccb32762ec618419b61861862b4998af2a297856a82344a48618d11422b4126418a7a92598af2dc6d99213b4bcbd31ca18d50c702d87d4d4528b515e2b4638dd146a484dc6498e1d4b18b295d13b2f4b392f2b4a18a727e4d412e5e9ba618989aa12a57cb29590954d49b9432a64ec618892ec5145d97916a264318a313e254d7027aae88126e9a8992542553f059d5113caf94726e50c998611764f8998324325494cc650722a22786b89d5b44cc9909a0ea1929e94e5489a98631c5a99604c4a932d5526a4b46a9631ae628324a70aa2bc4b92d064a6a54825439a8e23c2bc4b5911792661163ea8e2b22bc5eaaa23c831926185494627e2bcbb0c92dc629c6608b9)))
(br 111
(br 110
(k 7 25 0x75276136338ab13b27ce32969b8a3859d2d2ba4e53b4c4cb13b12a9f8669664bc5a851cb530ca193316e2e421c9d9922665480874d422c55a625397223c4d9450ea126a184599230c4a81569a97f4c4c296514a60caf9966c8618b909f324599333144b4d50b70a122c558931b20794fc1ccb532cd1)
(br 106
(k 7 27 0x27a2b215e5f81165793d2ec2ed2d2544d49f0ee1bc4b8d30a21e49d85d9661a6a984b9b213b2ac5997a324b913605c99a5987512626c64941284aa815e9e99222c3d9612a22e45998a0cd2cc698c729c324a0859a7631452c29a49aa65f9b62962860f25c88910e2f4224931551f4bf29e4ec2bcb5142324d1)
(br 100
(k 8 25 0x9f1f45f84f9422044b45453918609f89ca9a5153d25a5ac8b2964ec658bf26626d370cb2944b42289f90208a294b893e13d12e9f8b9a9a2fca923c0224b754c811524f54156cc50cb29c13e08a4798a1864095a09f285351772d256c448a504bd4d2b607359cc3a76a293f1450b24b84b9020ae0772bc971264e82ec7712e58c4e87527ea994214a26a0aa8ea5049d05923ca98ad14a5092e19c9b096ace6585153f2a64d4bf1350aa0fa1369994d5144b4a50754bca71690bca5a514c294a4fc2854d11214e4d94105ed5f5a4a994d0509451eca09af2c69a9854bc9989f852a9a2b4bf4dc26c9b98a6d82fcdb0ad17e9a98e13a07b4d462a7e1442146d0af8f6398408b518a4483698e6889785198e164b8935087186534bb08b1a627a658812b662821571344b9)
(br 104
(k 8 19 0xab17e27634c668bf1b415334c6694d1ec8104d8f62fc9d09b23c09b53d532c229c658bf0b523c8904499a4ec54cd317e2f85b8bf2e42e4a095919a4ec2e45f8daa185ca7a0ee0bf1dc550bf5b42763b89d8ab154cb1720ee2285f8771420ee6992a0bf1564d86599a2bc750bf97e17e658d31720bf2e44784a89b17f2fcab14217e658d35dc2fc2fccb19a28469ace438968a08658bb2549a8ad29609f32ccd2ac4d417aa996d25454ccb2fc1761765f92a1e4b91a6a384085e84389f132668892ac2ac9511e5382e4d32141ccb70cb3165b432cbd14e5aa622860fa5f98e0968a74c4af96a2344f85a9562b42bd550a70872acb913134ce3)
(br 94
(k 8 22 0xc50b95e4ad9a61a65993315d1450be0a28a2488be9592b55d2ca5c84bb0a0aa972aeae2284b38a28b9314638b330c0910ea6298634c30ca11262240c72e4c32b4978a726a2cd3b04a89f9864dc539532e4ab0c315a4dc6696112a6c8538a99724d5310b909f98610e5c85f8ce4a8554a2a8e2a93315d05c922438bf2f64cc69aee29c9b82ad3108d17e1e4b91a62855305fa623a8244891865a82e53f31c1a69d844956b389da6a1a6629960b915e4b57530a4ec32d3109b97e055916438af2724a93b14b1965caaa214508488a397e284c30ad5942fc969392625a9c628e32cbb)
(k 8 29 0x50c0be4d8a90ee16e598f22541fc5989c96150c9708132cc3314638ab17e34ca99351764dc98825ca505ed372961ccb396651c5955326209b9664e498ab69d9733342ca59986137102628c316e34c9f86926c4ec619812622dc5d96728655c4ec61966998af25a26e2a60b1aae2ad5b14265cc593b2ccb99450a118a332598599529b99a50c578c717630d2f26a53c52c628ab13a2345093525a54c9994f27e658b997e29cdb0bf1b65a8478cb26e4d4a78a717e4c4b90970852e4598cb27a254538a115a50c9b9b22622dc214554439965c45085549b8cb17650c910ce294d30851864b4508bb08717665a8e26e2c82ec951965f89f15a5c812e618a50f24889f0ea4e45d8aa8b334c5692f4ec122618bb29e1729e92d2864bc9ba662d4e3))))))
(br 106
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(k 8 31 0x4e410a51abe4dc194aa9964f94f31432cc925a2bc4e4d7035c379711065346d13e0dc2d9a257ca98892864cc324b50fa5b8bf19e698ad25e16e4fc9684e4c91a64ec6d96a1a62d45b8a28a50b65f98a17e2dca706597e3252f0c30c311e5242c98b2ce1ac9c9352d4af0698c925a5b8852742fc648a725a26cad065abe2344b49712d2d4b68bf1a630ccf3044b4bb02d4c32b253c9d8ad304bd02dd2f1350a59311669796e25c3a95a098ade16316d3f1965b8fa15a4682969a93d28a4389753cbf13634ca393717a25404f0b69f88f26e2964dc1f53f17e23c9d176344b735c5381ae9f85b55f1f44f8d12dcac94729e4ec988ad11a2846492f1a65289a81f46f25e23ca68bb17e5b96a6c810a6b8af25e5b97271813150c9b9491960e32fd6530a544a08ea12f38c6494a25438cb505a9c628d4505f8aea5e718b52722e45ea6a35c678c336438c9d27e2a41b29c92f16635c5fa662bc968b71826e8c7)))))))))),
(br 117
(br 115
(br 91
(k 3 7 0x2244c8a114a50c9d8a7)
(br 97
(k 4 8 0xa79be5894314e4e4998cb)
(br 149
(k 6 23 0x2a4286544b10afa6651ca88349aa2544c9520b14f4a893913246996284528ad17a26c9d84e4bd36c6b8b509995a196a38af31c32c52ca935a4e4cf825ccb59cad8df27a5646d8d74d43546f98a14f2c426d4118a4e4c9)
(br 157
(k 5 18 0x13913934cbd26a05f8d655ca695513e519a237c274d50d52c496953292224638bb06f95a354c5)
(br 69
(k 4 7 0x37c6a86a8c93142f46a8df4e43146492629c4d4cb)
(br 168
(k 5 17 0x4cc5e8c50309929695a35408712e20cafa7237cbd13a2d4a48c9152224588a728c4d4cb)
(br 80
(k 3 4 0x17e34c688d5)
(br 179
(k 6 17 0x1631aa56c698a90d551c5694d2ae54c688a38d150c648c50df18a355310d518a37c9c8bf27e9685e8c91a231432c9313919650c548df14f4b49f86b9760386291e18a4c44c4a90d72ec6f92d1243445f18e2fd33)
(k 8 18 0x354969432be4cc9f88f19627e5686a9be19234c6a8ad1be5e86a8c54c42f4648870c913131418a4cdbf4b4ad1962f8698bf1962245293317635428cd14e40d126449a723144e8a712d37c658bb05e885344538bb1aa32c6f86fa9a1a235462a6228e28e6a8df4b43305f9a21b65e94f13a2c45da8617a314a68cb4d40bd344ae8bb4e42f53529a2b4478a68c54c41a232469a72534658be0f26f8af0d118a968920c51a22f86a86295ac392d4cd9313d1aa2f4698d129a1a2354a6a621aa9686f8d52626281a4bd13f2644cca925a17a5686d96a18e648790d53444c4c50743445e8c54d42826a8c91a22144794d26a31434462a6205da7e224a79aa23c324cb0c537d330c90c92b262a5a2486485e9be4d49e8cb17d7d)))))))))
(br 107
(k 7 23 0xc11aa2824ec508950de2644b44394e53c6989b2c4648748ad08719a9d94a0e92564c49ea7656c10e608c92622d54717638c6305da6e4fc6f96b0c726e4fc668df4ec2ec64a8e4985384d8d326a284b11263647193e3b42749a84eca515117e52ca493503893516d5b1464f44fd432760b69b9792746489909f284d909aa7aa38e31da5b86687d28229c749371926d8a389d12d2c4768e314e4d4ab)
(br 109
(k 7 32 0x2be579471062ad3913929c3f97a534478e90d43c8891624dc3e8a94d43a4bf15a37c768cd12b17a4e89b1551ba5141769a97a2b44acdf1da182668aa0bf3040af2642b4dd1369c8265354b46097a3246f8cd1da4a84cc6997e4dc9a86989ca6a3745f97a17e4789713e1d26f8ed12b3344e49594e4283b8a315e29c5e86e9322fca18e91da2566f82bc6ea6a514648cd17e3b46faae1ba3345fa8e0d12b44acdf17a3b42b4cd4dca50df1da334b7)
(br 97
(k 7 25 0x833545b81acd1196374708e30df315590569a238c658629c2a58628871c29581221d9be2564dc9c93514a6e8c72c410e37d331b238ca593e18a0c5234d525a2b46e9d21b2294588e33344e45889d9c64cc6c8e12fc2c414d29cdd32ca59371422a4609331b25549d86e95a3a410a669a238c6386e9be153274548c18af94d2d658cb88a1152538894fc998ad1354ec63856a92364499aa1ba334bf09d3843547096a9e8ed)
(br 91
(k 8 24 0x26a658d52865ac9d8a126e2fc6f8a9066996234dd18234c1266a8649969986e8e914a2fc6f8c956c274668e11d227e354cb14aa386e8d3182354a7099a6a2fc2b4cb19215a708df2243747098e09c91a668df0524cd0e937c4529419aa48a7a6a59c438a31ba1be334a51d2a082d877384224d5033541173295492ae4ec468e90e14e46a8749ba348a08dd14b28e2445693529a468df07f296708b99d24989699203399a59c568915044d48d19237c853147685d4c538c09d3a4a08c926a668a52ce55cb593b2664dc6a8ed0b29d2334648d5314d9)
(br 99
(k 7 31 0xa182bd35314e916a2565095927a5043a53b0ce045902749592b4418539322c45d9aa0a111a7492b16a254a08c524c5f9470e91aa6587490e18a528d31a2374768e114d29e4b4a086a95e2fc478e1324374324d513b37c438911430994d42785f17e51ce92ac37ce3)
(br 152
(k 8 26 0x2be594dd1655649d8b2a5a304bd17e3a42725e94d09f2fccd0bd2d46c86c8bf38c6f82f4dd1be7086e9a61a21b25e8cd15f5144398a01a4c559c5090e2f44c8439020a3a5a62846aa25144c8bb3a451ca892b1bc1fc9593313a29d530e95043a53b0594e91122a45d98a2f44c92a1764b49d92b52c0665d8bd29a4eca8953256505590e917651c9319a4f44ece113e0834ec13d304a9aaa5444493e3a4224cd28e12627c9e8bd26e5d8a38748d210a448bb0e92a4c54d4d50748d5322234a694513925cc527a27c5e8bf19a384c90cd0d12b44b4e91c62642f4e106113a0bd28e9aa7a10e3347494e28e9984b4e9192629aa1821827493d3746f8718688e919a38c9d112364a397e558ed)
(br 150
(br 116
(k 6 23 0xd50a7135544162a8b024e4a49412b6348550d50c92bd6d2b2244c503256d1226295a25c4f8589ba26e264bb0589ba608cb0c14f46c8bf)
(br 101
(k 6 18 0x1bc2845393326a3f9aa53c21c6aa5634c4689ea86264708c909da66264608e11922c46c87094e4f85d89d1323244f95e3b44acdf)
(k 8 30 0x1165695715c608690a7344a089d1aa5e8bb11234c6f828cdf1a206352cd531404ad791e44a9aa628d31be46823cbb2641466897e38c76811a629462fc9e9c20dd3149f9372864f41392b4609ba264bd0dd4ec5d86097e18c6f8d31c6354b10991393144482bcb294712e629c23b4718d312b1472c4d50c52ec508c11a20c1374bf27a378374b10b12b4999532761ba2b4c11122fc07706f134791766a8850d2564a492b2722f4c50d534c15e2fcbd14e2ec448c5344718ed0578a14e4768a51ba4fc5d8bd11e7090e36415b314449512bcaf8bb2665344b95316221c9e88f1da364c90c5031459374c109c98a6f8579a21912ec9d9aa3b4354c90c138c6c9260991ba9a93d15a2fc4f4b11c234c648ed1c6364688df27c1a65e8d113a3146485f9821350fc254628791122843b8de10e3f89711e12e5689f1923b49e9aa18a18a324d51ba3b45f90a2724885e9be364ab)))
(br 154
(k 7 20 0x26e5f9a24ac6f8cd12a0d10e257cbb13e1762bcab8bd254559532764ac449aa17e708688d53142f4dd06897e26e6a9d21a2a484acd534c2924e4dd26650c6686527e11a2a22c4dd2f42f4e10a492a6a83846eaa252c668bb2ca17a374b10bd03297a3c8959aa4fc6f8dd0d29e8d927c27c891d2658ed)
(br 156
(k 7 21 0x14a688d919a1c2a495529a1822f4e32560b298a162a297914238cbd256384df0529a2364588af11629c4288d12a2d4629d23546e8748689c63846e8df1aa9e85881752a24f84f91aaf9434f4bd15e13d17a4a8772ca6e8234bd2822c4b299a17a5a8d532c0b10de3445597a21c958e31c226465a8a23ca693d1653744f8a71aa698ed)
(k 8 27 0x12b143182192688ab13f37c4dce92fc539490b509b9d2688a733417a1a243933554b69772ba5ac4dd5f1555643186f15524c4f9531c24ec276aaaa22ac2ed4d354354a698a0b12aa2952b0b14ec998544b127e50c559592ca534254429652f4708a5266a493718a6e82c45d9aa176668539d2374688d91c62564cca698aa28ed0e918a334658628628cb514528e12da6a8628b517a2fc668ab1f42f4668c55842666aa9216a3343a4bf18a4485e9a23743145e89f2564eca68bf1ba698ed50438c0a28922b49f28e15f04a91aa395527c0ae3f89310e5045392e3c8c932cbd26e15917a4a9453743745515e0dd1923844f95a3047497e17a374658c919a38c4990a1c26f8ed16d0bd0bd234a493f0bb17a55c47a560fa9d86f11654c6fabe19629c43aa24dc998a929a26ca18ab1c23b4d50bd2d53d)))))))))))
(br 115
(br 107
(k 5 19 0x1a238c769a621457897146274a293f27221c5392d1762c49d92b)
(br 105
(br 104
(k 5 11 0x53c2e4b714f06d07a5c8bd0a6478478a316a1cc9f0cb2ac51cc70b75bc4d4af)
(br 151
(k 7 21 0x6a8b928e4f464854431d6f29e514a3856a6650c9e8ea5846a8b959c06d2f44c4911524493d2664e4968b954ca493515b13928e5c94e39431cb500c227251ac25685691e2725285117d2b65080daad88f2c256a822d4c91120a3324bd0bd54c6a8e51726784a8cb1461472f4a48912644693914a0c2244ad0c72242b4a108f4b4514a68ad2a4ed)
(k 8 25 0x2825ea72354559b6514a894f1ca25a5d94912d33c5053127a3b45bc768e515a146ab8d54d42dce30e51aa4e4648bd15a17a32c6a8b515a39464a8227276856c679729aa962724d55914b0b917a2d455a7238ca986496e2824c4968a59766a836d3917262cbe95315638d5b51c55c64857a8e5449e94f15a4c45a8d5089040946a08d528a5e86a90e06aa9e27d4716a4f45e9761aa5585b9c615a76a8628e1d4548ad132294ac8418db2824e437c7928a33cbd0db4d49e82f4df2ec718c91da16e37c7694e9d82dcc91ca6382f4ed0e52924797d26a54c28d451c62ac9684c8bd2e46584c8a71024d4648b92a6224d50c931d33)))
(br 111
(k 8 25 0x4c8b92960e12e4adab2544a48811120bd384910b954c384a1272504548b11d217a2c4a09860678678f2384912a22ed4b2725149e85a95213f6a4b91624d4cb09798a6d8314255411d22e4c31763845385d8dd18a6586297a4d44d45c9aa9585c8c50c536c2e46e8a28b9314679863a5430254c32b22a44889f2c4968b52822e4708e92722245d8dd09d36c9a8a727a17a6a8748e131d3b0c50728db2a4a69552d42d46295514b18a5954928a488b10b531656c959590db3154127a4ec4c9391423845c93525a3546746a8969725d92f1312f410a2bc548b9159274c515b2565e895956618558e12fd33)
(br 114
(k 8 21 0x2e4d1192a188b1334c43446490a0c950ca08d126652c9588b186ab8a70bb1724cc988db1c21a23742e4c9055d2b344cf1564cc9915a17a11e6d8d14d4384688ab18e4ad514e42e4638689ba2349c92b27e3846d8bd17e30cb70d114b2624cc8f07e17c568a498f1a22a49c9350ea4cc9d04fd4b0ea4e9510e64c42646494115aa293527254d7f08f1923441f4a916e1a24685f47313123c5857154c58468ada2b44ccb893aa7852c9993a0fc3993115d2664c55357c6382948f2ac324cf32c17d10ea49511562941cc28c8f27e2724e95227ea284e8972b4cb09d2f42b4b72562ae708b91422c44e4dd18e33d2f)
(br 161
(k 1 0 0x0)
(br 79
(k 1 0 0x0)
(br 99
(br 159
(k 6 19 0x18a4cccb152196988a12b6075554518912b6689390a34ec6182d4cb4ac5b8e10568b1694a39652b2534af97b2a22849d8a925e11a5a8cf16e384e9)
(br 150
(k 6 14 0x1225241929798625e2b437a8238c988a09a20c92245052f1da374b71c216218a4692f19212a214c30a7891276274b12de5b8468930de548408ad962b086496a4c4709d219238533)
(br 87
(k 6 14 0x12f04595a1ac518630a91d4499921ec2d44bd4d08d22ca296b29216a64854a724f4324549650c9184509594ace926238457cd1)
(k 8 22 0x27a4ec3853119e23c32d3313b1c63a462a5e2ec28c568b71da2c4658e91c21d22ec38d2f314122978dd0ad3249886496e3a4708d115575037962344708ba8d111a324550d133c3252f4ac16a978325390ada9e33d2b0c916297af63143b45a8c90b553c7087098a33d4b06e96e344718cb256384628658be4c423ce919ed58978c9262344708cb4cc4ac5bc8f1364c49989598a159136648748e32564cd6d0e9314658b74bc2f8cf1da1426e8e11a2c38658e92ec4e4bf0469d211a6489b19e2dc2c4ed1ba3842dcd106291e324768d11ba3846792215a324bf5d48b0e32664ac32c7492b266a78b727630c4d87496a1d2508459624e4768dd1c21966893a16a2dca09391c61863b4ad1ba38459c51d2b29216ab78bf3241525a99608f2dcd10ad96218624ca387508d3a42b5412de6494b16a1d2719311413b4658dd4bc4bc588a59d217ca28748cb4f4709310cb5044d93b31551))))
(k 1 0 0x0))))))))
(br 113
(br 105
(k 8 23 0x5f89f0af13e33c558d10c51c44f498aca146384728dd52418a374991a23da721ba27a2864c476a7262876a9a3453b06796a478528cf1c23b458a5a0e517e5188f19e958768518b99da33c578a14e44e52b26a2949688f29a374688d91ca4286289c8ed2563846e8d128ca68e555c4acdf0a193537c4ad3b2821be968af29e1ec37c728af4dc4ec429371ca29c578d71ba2d46288711a9886f94a524a39720b92ec2ecaa90e33c559aa0ed314355471421aa5c8d13041724286926e55c708c109f37453c708dd4b4728d512d172354950d5364b7)
(br 108
(k 7 19 0xbd2dca28a71ca4f49a94128e2ec62a6218e9d8970d518a7081325045bcadabe9b8712dcb594729222450893276344638bb35c4d44d96a09796e4f54b2d22f42dcab27625e1326284f4911825b89597a5249d89d9ae0b72b4ad93b21c17a438df18a55abe2d4264558a49312dc5e93b554bf)
(k 8 23 0xb917a1590791424f9aa2445c85ea561225a8e916e6189589f1726e85545245593e6186b1164ac4d8dd1464e47492e2b42fe6a9760448ad5444b4a12aa5849d8a58a88a10f215631aa69897a26e4884896e25e5d8812b63a4d70b389787b1569b8d716e5e98b2562d45d8ed2fcdf0df0a10a1354af0751b6344a688f13a4bc4893515a1b6768b718a37c8d0951423146f97218a2645b92f13a244578df2fc37c6a8db2d425c5a95729a23c978af17a2dc6a9c21b629cae8a58db0d51744b4952aa5794d26a2dc0af1d52d29a2c4bd1be6198215a0932f4df28e184a08bb0a19166e89b93208b3753316a17a5c8a716e36c6082d4e916e2ba2ba429821526f8b295716a5c86097a25a1fcab0ab27c1be5e97e1d22fca530ce5074972314568bb1ca4dc1ca4c85d9720df4eca50a5514ac8cf284244971861ca29e749ae38415e122a58b91c230ce92b64bc50cbb15a4dcb509918a294768e12fcc7)))
(br 111
(br 93
(k 6 21 0x18a2e4698a88af1a636c53c8317e6a8b51960d34dca99432665049799e099052a829b8568a51dccf13e26e498399624ac5c93513732c5f8b53842c4a11ae1b69d81025253b35c698b11c23146a8cf2f46e8e9)
(br 116
(k 1 0 0x0)
(br 109
(k 8 16 0x12f0fe7088d12e2dc558524c515e1cc4e97e32c32ca10a718a2dc989523944ec498cb2be56ca189c8bf2ee2764b450ace57d3313b1969592f30c34c619da1454ac514b12c22929b8a111a294534ed1411630750a533ca6ab69b8a484351499a5e2ce2dc4b95625e4f49c94b16310a95858d2f2849994154c26e1420731548d1dc9888f0ceb189715b09754c9885052f4dcb08f22c6126c39312664e4ab08134d3b3344aca489326250c9e8771424d43e93b19a30cd5)
(br 88
(k 8 25 0x9e896a562764b458c55c96a562adc5352a89590f2594b92662766c95512626c17a9897e5042846695313134c9d85e8d92e43349313e768428b917a6285f96e374234122ad92b2722e4c528a1390d4244610ee2565c92e1bc314bf13a2842e25c8a112a534a09b22ba364ab0bd4bc66825c933746384ed2f1727698612b13e5c85c9b23145289d8b918e3144ad3733461859c2ac3a93b4e52b18a6e9961262f44acd502c9b25c89c8bf4bc6989f27a276284998932dce1)
(br 112
(k 7 21 0x1725dcb29b204a95a4acac8912726c9492669786327a27c29cb71262624f4d5054a5e26e5693329a0f24f96315515a9e89a92a6782a6aa92a4f4b38498cf1d420d4b0951b24f84ccb392a4ed390952444eca332c0b899e9692b1b297a821562624d4998b724c9797e2622fcb5)
(br 108
(k 7 22 0x14109a8511949d1025b89f2863344c89535c6592b17a09514a5c9aa172354cf12b0f21ae5e93b2821bc6a98612e97861826d372962922053b186294a296e5349892b1aa1727689925e5084e85b97a13a618c71aa5f85acbd09f2e4618cb19e4bcab)
(br 92
(k 7 18 0x9732c4e93309528a6289f1ba33c27e4e8a58a597a628488bd3946798604c986628cd26e4ac528dd1aa9e8a295112e7692d16e4d4274449371da12a6a8e50cb34c6686699e2dc4d4dd4c42bcb18cf27e2044c93316e3745e8ed29c6389d8bd0b0a960ba7293d29a3b4c30c5564594a51a629c6393519a2dc31c619ba35539)
(k 8 19 0x2ace51ae999431aa33467828aa09026285f93d16a4bc31cdd19e52c514e513d276544a598a0bf314978b50cf5f46a8ab1ca999320790a0a664c92f29a628b0a762d4678e517a3b55b0c525e2fd2b01ac890ed1ec958912f43545452b1512f43b4959226286683298a9d86293e25e4b4a093526e4ac9d8d52ac6e8768cd4f4244b714e19a679a60669da618b51ca14530c5b9392f497935256374a10959ba26e768e519a2a607b2ac912ee12e618930953144697a12e2d41ae558c314e15c4689318a5e87913e28c668dd20413a2962b89c82ba7635c7b0a49ae3784884a92634d7711a5e855a5619a61861852a96768499ca4f44f85252b374a10c516a2ac4c4e52a64dca90af33ccb))))))))
(br 109
(k 8 27 0xbd3846e8479da6989d27e2b45d92f26e24c162748085584ab8a29129d9310854f4d32be4dc12e9d9312bc28a5953b29a28498a5a155234508891aa5c9da2545b98230c27254c9696314d4f42e5411761aa2dd470a997a2bc968bb1ae9b8968af5141822f5391aa5054b0c10c12f42f4b712d25c50a660d30de298411452244d8c314a5046aa7625a2f55b14726654d491267693125e2ac6e99a2964fc16e9994b2ba26ca18dd4c44c8488ad132968aeaca0e6619370c32e4958a70b92947085c8969ae2726e97a172266609622621966693714e1326b8cf16e0c1374bd1c20ae59458972a68668d7186a38335332ca2bc528669965ac2b2a993714a2e4c314e2f423ce10cb4c52f16d1961c25e84d96e0b73352b27a162334a989b932678b90b90ae32cc35044c45145e98635c9b92b4d4132b58b92ece5)
(br 107
(k 8 34 0x4c9ca36417a7299605ea5e27a6595d153564a894d12f5249a92d1ba554d32762e4ed1821510a74bc4bced1161fc96853d354ac5a98e2bc6889b05c49a9a22bc9f92b27c589820b527c4c8369622da528ae9432542d54d13a6c9d21ca32c608dd15a4ec50c9d8a13b42d43645888711a51cc13a54102bd432e46c8cf19a32426a538a788b36430541286748d30d92d4394748d3276334ed4e43a4978ed0cb2f45c8dd0b939434c649322d4668d14c41d204e4a54f4545650ea504e930a26d370fa1d25c96110a6c94f28e2b4978bd192344968731ba334698c11da5b819676a5e2f25c8bd1824ec668d90e53446e9760aea6e25ce925e25e53c6c8bd3045a8dd2921f4a189327e27476813a2d49909d1cca2a86224429391b21225c85a9962fa0bab58c28754bc5f45693e13727c97a6a29eac9824c4e530c3047497e05fca1262204a496d3a4648c31621f4a08d131ca18c119a2ecd5)
(br 105
(br 114
(k 1 0 0x0)
(br 112
(k 7 19 0x1769e84aaa60f2a386c84ec891b22ec57851d3d23cbd4bc5a88707f2ba6e9350d93545f81769b84714221c6484794a978549aa6786795126a4ac3f8a92ba0f21fd6f27a51c1fd332dc9c8978a10529aa5b85292a4b45786a96a5385b89785fd2d0d21dc5ba6e25c4f95a254304bd2722fc21c678b7354b1)
(br 91
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 149
(k 1 0 0x0)
(br 118
(br 85
(k 7 15 0xaa86c88521cc111e2aa4c8c928e0fe21ccb1352b421c304cb17a9c86493927a1829a864a6251c5689e0da18a438851921923e93b28e09c8fa3f8c712e12e136234508fe308852b4262608cb1322b4912c418a65a5a18a2b495)
(br 79
(k 8 24 0x1962962584384b2824d49995b1769b84c83663ccd8608cb2b663c6330628632c5d95b282b582244dcb1182324508cd194ad8bb1eca687307b06e9329c94514528d470ad26c19c4b8a72724085691e15d4c4a494d0c94f45d9350a49022854b0a51612f49aa820cb176b08690fa1cc971ba10225ca58cb4b41cc2593914614a23ca38f64b44b8631835ac6589697637458c5396129e4e4a489c98a16250947176a5a8a0259623154b176254a1833a8e2fd374bc2245199e0f625e6586294f304304810b118a3749926a2840dc5884b15e4486ea5a17a4d89788f1464a86099a33d53)
(br 103
(k 4 8 0x4288713b0d2204508bd1b23252f)
(br 151
(k 8 20 0xca2344082394a2f4648fe1623043588b07f1923045e86b1ec6589915c1763d89e18a304314990632f45d8751022d6588c925c2c415a14a5d8892722445e8f6324608fe12c3989719c17a19c4f19228c4a84712e478176a693729655c7b08f2f42582b8c611c5fa8e15a2c4608a90ea374a689994a234c7096a8a538568a50ad12e54818c628338a72954528e2925d9622722c4628952c614a304ad11e18cbd0851452b4c914715a3743a8950dd5cc628b98aa18a51c5da962ca09e3989518ab08b08dd26c54c23c6518a374a50812a63752d2643745698e3785849e94532420c6489a1923a8a2922122318c71631229b88f0c12621464ccc511e504968609ba9c86c8c951c24423d4729487)
(k 8 26 0x2e22fc571620ce1969b8608b114a3f8bf18e3d852c998ae14a145294651ec5c465a6e1462fc4a93707f2c42c46712e15da718eb583048d162a982c4ad51c4dc1fc5293715e162338f625c638528bf15c4e5476541ed8314e2040ae4b8a197e2bc338a72646488f096a725ecad89b0c751c478c118332c87043a5a1ba31444a72304568cb1bc56ca597a10ea683755b0d626ea58bd153296554b89352b25049b9825342bccb18c0fe25cc129a23c26a26a26d3127a374629824384b80b62b9623245e8a51fc25c378ce2bc278bf10223ca08952b41824388f2a665829a37850c9ca8a204672ee4dc4dc8f15e5695710e1760851fc872ae3143798210e658bf1ed3b)))))
(k 1 0 0x0)))))))
(br 95
(br 116
(k 7 23 0x1311310d617f4c45b2a62c64fd4956c2b63fa7a4e41262d93609d5f44e5372a6a58499312bc294a33149d89d8a10a31634ec3d90212e2dc9d09d12e2dc9b0a5354ed03b8a12945b9a21da5d99a04d83527227a4e4af2ba1fc930ad90255cb2893384384a789b27c5198a1bc4b96f176344c10e12c4678524cd39435424c7699a384c7)
(k 8 36 0x176708b516e09e86e1343c84bb0a12e24c9c8a49394f47f13d2565256508165c5d84a94951c6040dd5d12e54ca08bb0f2ad9c21c25b9591522ac9898a4fc9b9824cc648c713a2f4618cf19a3642626086096e31c6694b1b20712dcbd14f3242ac9693501126492627cc129a4e45ea7a02f982a48b11524ac5592a3663253114228c5b9c2152618b514a2bce51a2163524d527650c0d530ccd0cd324728c71c22762ec988ab2b650c9e97309d94225ec882b52f09b3545b8438ab5ad510a89aab8850ab21332dd312b6aa81426a84b21cad94f2661bcab82253f2ae4cca792650c9c93113e1264c4b71ca31c51a8211612628427aa29161aa358ab0ab16e2585099e31c8713b56c5d8a485b8339aa2753b29e4d82749b16d19ec586a88113a142679334ec355710d5136ac8b28d54e450d410d51422746b13956c5d8c71f55f364ed))
(br 93
(k 8 31 0xe533c394649a2068992504e532c3946596a2f4628608d91890c125c6c8968930930931744e8ae8f25789793218232c304af27246a8a1965e43055d27c6896d06091a5954910e628a70c51a21d49897a25aaa860a9a1820af3044996b0c14e427cd919221cc50608ab902628a311e21caf8d11923a8a74f45286ca6a2d44e46084e8b9182978c926a728cf3849d8cd0cb1ca33c102378b53349886685a936344c91c2748145304e14bca393b14205713628ca105b4a48de979c26c8e518e0a1304294a09d22764999a09c9c2608cb11e2a4c50a133c4f40caa389714e749927682d4d90e633c468831966a8dd)
(br 87
(br 118
(k 8 24 0x1c22725c8cd13730c4d8dd1921863849e8cb1ca468728d91d23246ea8a1baa186184d9ba385350c71ba3046ca620d530d3b0e51c210e51c4f9491322e4d51b225d3306aa6a50c2f66aa6610a648b92923a46e8e128a4c4728d913e26ca1028e4189d941302468c13a4515491392e49999a2f43345c98e1726293118632c2e4e504f4ad98a504a29d255c9b8e53846c8195672b22541c2639464f4dd0e90e9182668dd1ca364c902a40fe9d9d24d4d5334a99510cd524a293707499aa08a31722643346498232c72872a623846e8d92852d)
(br 108
(k 1 0 0x0)
(br 106
(k 6 26 0x1021161169a96b13a5093f2c21163da5a52425a25a50a9e51429cb552ce907b186548538991869889d8834ac3a42d99226c3593728263933172344608cb)
(br 104
(k 6 26 0xc74e4c910e294a69410994cc9589f1067292f19e56414667a9e0e532c478c730c30c7087919231cad0cb2d4628c119a14619a65a6a4ec988bd)
(k 8 28 0xad98a4dc5a9331263741432d40e2438a911a6495332c04b5370ae26e26ea593a548a2b8811a549510c22941224e8e2b88570e6514630a965467816a3288932c9c8a2a8200b32cad12e2949a8c72646498624c4f8dd0712e49589b12f3845e9ca19c5146385a8e514a504c918a3746693d0cd1ca9c8658dd2824e53f13615a3345a8dd4ec50c9d8c933c33c729260e532c668c527231c9d0cf0b793f234dd12e20424c7299230c708cb0c73144f8c14ac1162646198e2a44993d14e2044a8a5282384658658c92d4628c11ba33c4da6a06198e6489314a27462852893192668dd13698816a29c2d8a129e4c49d93f25e6489a95a2a46598e1ca32893102304708dd0c93344f86398a26c3347093a30a4bc958dd0ba53c394991921ca468c314e4d4cf4b4e9)))))
(br 81
(k 8 30 0x132534998a91625b8e93940749825249c99a0b73a54f0cd5149f93113231c979330c72e452a5a284729da1ba5e89b9b22823b4c50e504c98e23ce90de4cc588a716a3346289f25e364c904c9ca31c6c9a2354018a4bab61fcc1152554528a14b4989472662e44e88f1ba4fc9a9493b4648d116a1dc9d8d9384244768950419c21bc9b8be98a6c8a116a324728d117a2c46693b1aa374959960cb34419222ce50508c921c4d9574aca2822ce52a43493b0c916e6686498e2949a8a73a4072a5a589ba2b4448992764d4638c519a34464a624bc6a8ed1b22d4cf)
(br 118
(br 150
(k 8 29 0x26c5581b4c91854d4aa94f26e7493913e25e7081d4e94f4639821925b86e8c92641d264865089504a112a1ba5c8bd1860e13a42d92f12e62825ea29c25644a8c3274658a50c114116e649aa0539aa24c9ba762044895b2864f40bd304398815049a8a13243546095b27aac95527229e6289c97216ea481eca104328e2d8950d625c4983249b8832de244468871fc21c932824f41bd5719151d3b09709f4dc6488d28e31c4389b897192c58c556c12e468ad942a484b93d14213aa794716e28aa49367499a196384649ca36401696130c355550b223d3b09d986999431263242c26096e4e44e4b913656ca483d89314714232e584d54ec57c63ab62b64b8379367499a3942dce10e91926e86698a364a9)
(k 8 23 0x9115633c998e1192728970245412b255c4c92f0a896e5645594b18d2aaa0a8a204a3839899102505331aa648659c24f4385390398992acb789b28a4ec70a6a14532c5094a018956658a29c2354749392d2504539492762849a9726c8364c90c93747493717212f4f49c9c26084ccc30dd2e45585c94a20c4b8e131c11e514c92b20b728a64864952a48a4a8616e9c857cb73645c86c94b35426c4e49eaf6748a08bd3043045e8931d24b8a106a93a4dc2666a95223c9c9411222c53b2b66686e8c91aa1222c44dca50a54bc4b8bd18228e2acb90ca26c13f4d4b727651c97945182648678b9284d90dd4cc2ac6a86c92e384524dd31c1b22849f92f2dca38a52660ab294cb19e30c5c8c939531))
(br 57
(k 8 30 0x4c92f29a19e5052d26a3046484785499e54c5089a95653c6882453f09d13c4fc9a8831fc4b89994f25aa885847f06512a21c9b8ad4fcab11633cc313714f2accd03b8b28891fc538555511525685f08d22c2ac9d0f20a72ac6794a2ba609861223049709d334a28a14bccb1621862640ec8714a284bd0bd2e4959ca374378d500ea9793b33c9a89113e2b42a4c91864ac5293717a314d916a4fc3153925a2c2728364e513a2b45e8b51ba31496982708729360274910ab0d225c4788d09d514cd0ad2844c9ca2249e92b32c679391624ec1427281a4dd4ccab9531224b4a58cf2724dc5593b262688659b22f43646697231428a524589ba4ccab93113e1caa79592964f49d9470dd3449f93713a2f4629821bc648d52dc2e46e8648dd3446c8cb18a2d44b86f1aa384c7)
(br 116
(br 103
(k 7 15 0x4b46484e8a907f2152b394394a525e1066193b0458c3395452c60589ca96aae2e414f4ac4197225615aa78d50d51a497a761161425c90e2769685ca8a0da6498e06f1374ec4f87b07f184b092f2044b4a11415c4b2830992354cd)
(br 150
(k 7 23 0x13654c54d5b0b719c5a8a708119621c478990ce5649a8e119229c913145488b29625c5889f89117b2d42d8d51492a65645b85a992354cd0c552c4d4488b51aa1fc4785f19a458a709795b2ae6487f28e57495986384c702448f3245585598619223d371372a4568b12621513252b25e27c6e9410613344d9ca13a2d4668c53046c82749f949334334c71ca36431cd51823853d)
(br 152
(k 7 19 0xbf94a5b9566c85b8c504dcd92dcb094a51434462a7a137364870c527a468c93344b92f1aa374568584c599a4dc648ae8c930c5693d2562e4e506f06692f2ac6aa961a4aa88727614e334c90c91aa618e131c31c4f4e518a334c1)
(br 154
(k 6 17 0x2766c9574dca293927e4bc4a853cac9b262854d4d2d4196728b52346a89f8951523144ecd514b2d4558b91c2638dd0639163647295a1ba324c1)
(br 156
(k 5 13 0x32431ce51a23143953d09a1ca30c628d127a4686893a2d416e6499a374708d5)
(br 158
(k 6 22 0x6385c95d3143146594529e51c9f8d11c2234b715a3744b8a084e94129a21caca9e1fc4d95d0811412e448862941234b70ea09f9964e84d9b25293b1a2354cd2ae18e3652f0c74ac2947096a18e728c1)
(k 8 25 0x50c2b4c30871925a8be972384c713e18e50c428a916a629370c316a6c8dd1372aa54cb188d126274638c928e4fc5a95d18a374b093b33418e2e54326e2bab292b39421c31cc30a98b53249faa2364688e114a27c6285c9ca3352f1553544dc9f8b51371562e4959ca19211a0ee648369625c95d14e1265a8c31c2638619ba19230c6c8d11c227c728dd4bc192638cd3554d0b71533945a4ac89129616a668a68c90c9334b90b91565898e4dc6e8e125e355491371862744d8b91a24ac3446489d2dc6092f0c93342d42dccd0cb274588c31c26385a8cd2b4334d51baa2832cb70b7364608b113a29c958dd186102534a586593a4ac618b910a2a46e9573147093b25e186334a296a1493955d1aa2b541)))))))
(br 157
(k 5 23 0xaf95128a1625dcab9455344e8ad262959b2678b526a4e4e125a25c668c716e30c60943)
(br 112
(k 7 23 0x2aa28a56856a7a1ec4f4c51454cc4794d14e6594100da4d9262f4e52ba2349789d15a374628d51491472f4568d525e3153d304355390649969a8524a99352a25ba624b45a8658a29aa2b4978514bd3045b85589785ea7a514c11722dc4bcad0ab4d41264c93a729861ca364a902b29588b2c24cc5f11e21c51c5449510e6589a897a624acad17712f2b54f0a6a5e6a9b24b4cf)
(br 106
(k 1 0 0x0)
(br 55
(k 1 0 0x0)
(br 114
(br 101
(k 8 22 0x1565696e2342dd4116a489554c49b8d102795628e25421c9323c23c5f0a926e2d4cf3245e86493525e2643247711253c5088d15a19e688bd29425a2d45288d0be0ca4ca8a584a99711772c252c9c94526a2649d0ac92d4cc9a83f8b268ca588d2ac2249a9594dc5145741ec9916e4e8a28c616a4384e95a0fe23460c5755328a0ce9a87e21c4cc64a8e29656956054956df84b90e364a38b74b42664e8c91322fa7e01a47f2a4988891222645c4a52745a8ad2a20ae9522d47f12e2fa4e85294e558a58a74b429c4e49a8fe25d371330c12ac6890e9782a4389372d46c8d133c1224b87f2a24dcbd30c0eea584e812e2893a61ac250c2ad7d189186a283491e13a9b84e9a2294608a117a668c7)
(k 8 23 0xc902ae50cb713d2a299899a564dc99344568284639324aca49653049689f3746c86e8c71563052f2620348991575041a4b48d1152608cd14129e989392dc649ba468648468571411944e842972324639a261863863972374a50498549a24ac6396e52c3452f19a4b4528214668971425b96328a4c4b91b24dc6496216e16a264d10b2a5a24cc31b2324cf0a198257cae9632a24e4a393f29e1a29992f296244524b289d30c958cd25a31c6c8c94d42dcbd))
(k 1 0 0x0)))))))))))))))))))),
(br 118
(br 112
(k 5 11 0x186728ad0e52ec4294d2721566c86d8c33340972bccd3a428c11a599d2374988749562e4c1)
(br 110
(k 6 23 0x4bd2d0912622045095729a1c44288f13b262224488a115a52d2f182698969461824c49b0c11ce5582acc119e31d410ad30c718558a327a2fcb92562c42fc22d432562f4a688f1822ac678e7364364e9)
(br 108
(k 8 21 0x47821c284d512f0a1354a9abea49590ad28627d412fc9c8cb03a8bb126978b32d64ec5395313e2fd3108d0e917e2b45090e28c2fcd509b27c9d8a092b13e9c85694e4d4599720ad1120873553b0d55043549f2a625e5c97e4c425ca314329c2b53518213e26cb31cc2e42e497a623a44989f14e4ec4dca12942943a4b92921cc4dca99550b2194538950e60e24d83a9729885c9661369c93b26a5585586093e24c4384dcaa8e210eb595328e1824f8934c42b44392a09f14121c5584d91a609d214221ca509a9372ac3b8a710e15a4ad2f28e4ec499126982745c84ec872845d97e304b08439921822e53127212f304d333c668e7)
(br 96
(k 8 24 0x488699560aa9a6558e613b34c658df21c1024ac4b8ab1322b4cb13e28c9d8e30a7324969ce0a734c438a333c14e3493914653cb193b0d32443c8554d32724392d2a2628db05ac29c631355549f18e6988b12e28c5593b17a2cc6d84ba5a748214e91390853a53d1661d2568c71924b4728e31be3549b0699220e719eaa99626c51873a5610e4189f15550433d3d1ca36c4f4e92945049a89f1424f462939196354718df1b6578b794309d96713920c4f89d9ce438a18d6112588a325e698c298e0e74f43b0d326a62865ab233c6492d0af19e6a84d9ca37c6da621ce0f26a8b313638c518e51b63a4b9)
(br 114
(k 7 17 0xb31be30c30cc919e1be35cad13131412626cb9132284549412666a812658c9b13b161112978bd0c6528a316609b966a5ab654c54cd70585372942f86915a1945e89350ca115e136142584568c55142544d8892ca4b437c794c44c4af1324886786730ccb)
(br 100
(k 6 12 0x6199a6a82ec57a5a748ad25e2762565681c4d525626cc318a2e4748bb37c4f411e4a966514628cf0cf14519e978ab256569a601ac8f34c8512e2ed31)
(br 94
(k 7 22 0x6b0934ed3909326ca089114226212a958a328652c2249589114228c39d4b1ac13e24d531022c4b0943073afa2844fa964ac548c726426c958a32142c613c958951624da76978ab34c718988cd26a4ec9795328624c998b30ab2564ec9788914a719be12215635c2849334c618cf32c748db)
(br 149
(k 8 25 0x21ce7156514244589ae14a6a89b102264548c306b9d25c8bb31c518c50c33346d8e30a10aa90e658a39d229c28c4c821d770ab35c498c532d3108f0cb15ca38a384799611e748d756c2a6294cb0d723d3107714a10a9a8cb4dc5386586293d39267cd29810cb6446da622a4a5861874aee52d5714a55832d3125e51c479372b6c984b4cb1d235c5389693d08f21c5394a25a5593509699616332c731462146d865c538e69793329698861a6ec29452244e4e30979322a2748ad0ee14a24c97996639a60b91c654c539574c4ba99130658c4d93d25e1864885c94a31c7484c4c32ec38c5c8589965f838c65aae2e53b1b6354628618e3334df)
(br 151
(k 8 22 0x2b4e728632c988b131c5f8b9186176678c51ae28c6a86b9d24ec1320d7204cb0bb2a61b49c85123d310c309318629d5316123c5249a9994c454847b260498e630c54aa6152478a9b32c2847aee1aea69120cb2042a42a5813264781cd53194a50a989f14a29c8111e39c4396613932c1764c56119652c810bb2664794f5f42941635cd3d26ad28a588564c54830d4b326122c68a928e44859a7214a5d89ca622824c54d4dc176568cb1d219698898a9a176478a5912a284e4a317623ccf0988499d2b29ab15a66cb5849ae62a6738cb31cd31b61723146b8e918636cdf)
(k 8 28 0x1be13d37ca59312726586fa5a314a49412e4a18b11ce33c37cd51d238c459451390a7996748b10c34b47193131c14556ca497b1425044796609ca82ad8a11365c8358e928220c4d8a9142a58b11c630ccd15b1c60ea1ac5148b13138ca689b08156ca308f3a4a58ad12d32cd30e91a658c718cb2ec6d8488c517e2c411a488d31322c4cb0d338c738e91b635c55cae8af17e2c47494b2a24fc4594535437c14a509aa28e354e928a2042cc6a97236ccd0e91be5d8cf4ec15e6b81426a98656c4d99a38c15aa189b2b638c4e54b27614cab88f29a272658ad9d269853cb9276564a48a92822c4988e31d26f8668d32ec6da6e0509aa26ccd272204ab8d71222c456899028e549aa6192d1124e44c9be1464e44c94d34c28c969c61ae1be618cd18e1be7197225a55c4596918e2945094529224c4b8af09b18e6686aa7628c5c8c51ae7486b97636d33))))))))))
(br 116
(br 110
(k 6 19 0x968bd3945c8cd0cd2cc05a1d455966384c11b23542c41d69b87d13651c2986f25614a2f87f3644ad2916e27c26cc51666189f84dcd94ac579292a2334598b38b728e29ceb17a658db)
(br 102
(k 7 21 0x1d40d91223a8c912e3154926c1363141452d24c8d142598759a29481066c9a22a425d490d94fc224a98d12f43acc52dc7384fc4fd412f42a4b725a4a46c84792d314578e71a265811e0f8312ae59c3187157c7393712e21c57c4b8a510e27c739361ce28a6aa8625a39c4305dc4f92e9694d14a5b85e9c25d8e30499962dc948e30b73246a83a85c926264448c91aa4a4184448915847191a16625a658e31aa548e131c3444bc96952314d3)
(br 94
(k 7 23 0x9e8999aa07335d351355d409d504b88ab36468a8a28c27d3f14a2bca886ca724b49d813e29c1c48322c4ac7f0831cc27c9aa6e04926c6f15930c4b462c5118b5b40ad5925c09ab18378e220caf35c648ab1c636cc10d92ec364b7061a8a36432d3b0cb324578b7394135574cb26e25c348a52da594519391562bc6a9453ac186609c213d304e7)
(br 107
(k 8 23 0x4e8a709d04f87f4f4a78c929cc108d09f3acb109534c4b4a489c929544978a4abe11a4bc4e83688d09a1f45392f097a7a4eaa257d5d0b10b12a24685093a29d6704e8951921c4b115b12a5244793d27e0e42594716221c4696b1963247f4ac25613d55c7f27e4f853a5e09f1d429e4fa564689799230d3512f292156a39a66385853d0b71729f94528227e9c89ea762724d54f047a7e4d4aba9239c1f4b78630c313218c5709fa7a5b85bb5613e2dc5894f0e2538608eb29a2743e8d606d26a5753d3525cc3894f112ad84cac227e30c7f06198246a6e26ea1852a8e18b27a609471961af23cb70b71a64e94508d2e52b060a7a574be89d036a7e3acb707f27ea182dc4da7e30d6d4a4d90d904dcc994b214aea7a27aa793e050b4239c529823f95f25e26ab789eaa64ac3043f92f13e948979a626e478d5156688db)
(br 115
(k 8 31 0x14a6885f0d650c9789f27e4a4658bb09989996232c9fa9e6389b05498e5989d93338c29cc101fc8f29e4fc29aa394912614cad852c8f17cae8978cb1fc23cb71422b55102354f5449f92f34a6246b08d1965482bcb10892ad5f31c292478b751424c348250ce284ac9292cc235390c7152999431362e4718d14ac25612a1511262dd2b2a622c9d91e5893f1c611e978b331c4bc59a524dc4acc12822645da5a25a70827c0d2948d617c4384896623c23cb113332cc714e256578d11c2264a098a0544891cc498ad31ca48cb0b12544d8b716638c628a71a228cc9)
(br 99
(br 112
(k 1 0 0x0)
(br 106
(k 7 18 0x26a38aa25845086116224caf28a2a24bc2665792f4ec2394552caf84583491a14e52449aa226a579d615e12d0be5789d234234c908d544224472be48827e9692f2665787d05794b53c3e9694d414f5454b29250c9493318129a55c999512965ec58a5a9d9452be3f89593525a6987595227626a5095115e4b4c3)
(k 8 23 0x998dea96ae98912d0da09530a4fd6d2924ac5b53523411ac2836a9e2b54314b0ad4b46316e6495f12f3ac2a229a574c89952d2564af27e9593306925e15525eb691a1045b9353243242563ac8316e2ac9995e488614af15a4ccb09550b74ac2bceb2b25b49e92f52c26a52d2b0c0a863144194b4cd2d2bea38a381b40b636aa26489d27a3887f16e2a4afa8a1f43146485f13f28e4689f25e5c81c41550e2a3a56256b390614e9785f02f87f4ac4195b25e3589e92d25ea181f5472da4bca4ae25882a295a8e47850d2f5342646089595b54535196698264b912613a508a4a8a4ec2e49125a2bce315b16d51c3253b2ee25eab92b266284af8589a6618db)))
(k 8 26 0x14a6c8d101fc575341a2958e6698eb2dc1b2196af96eb3838caf0fe33838cb70ae4f4bb9350de1fcb3a9e0d91c62eca7a6a57c3047f0d91a632d2d0db4f547096982ab84b46ca5e17c34464861996b7857a8e1c236c68afe1b2a795721c0d129a4a44e8a94ec4c9413649a8cb25a3845c8c91763ac1120a53449aa9a30d372be26aa789aa8e4b45d9a647830cd9176384ab8c126a2e4a38eb25c29a6c8e11c636c9f0b48a989f344d31d64bcab8978d34b4a70d91a69f81bcd30588d14f4ae92d1c22bcc111e1866c94d16e1b229ceb31415e9984b89b12232c5794f30c9f8b70c33649792b0c33045d8718cb3142ecd108f16f1869a89d2764ac554599370b34b4558c34a4718bb3245c8eb39413e22c294e50931b24b4d312d1b25497628a9494f1a23849d92b05c9b2598688a888f13e514b33ac4b4e31292bc23c9b94128e2a422cbb0d927c9a84fa522bc7198636cd5)))))))
(br 114
(br 106
(k 8 23 0x19216e7185799616ea28db028aa4a9624c449962a46d8d91c697832caf3441122a4cb0d1524a0855456a5a4d8ab162324958c102449b32c548d12dc6f8d91c636d3b0112a5933244cb0a94b4588af12d324958df0cb1525b82bd4b19e2dca1a5e0fa284e317614b13f25a9d8911566583a9523045d93636d310bb1361525749e94d4c42ecdf09f58c1be4f85f11624d3b015936578db2e44fc6584d8c99969d9730b758ca89310cb54c418af14a08314b24c6789e4885b9624ac608b91765f8658831822ec5c8db35c2764ccb704bd332dd611725a4988971532fc2fc2665b89d1069d85fa62131525530bf27c568d1172498419351332a49794e2ac3445c9be708eb)
(br 101
(br 117
(k 1 0 0x0)
(br 94
(k 6 15 0x5082948903d90226c9baf26645483d9321332842fc9308935d494ec194294a91226182f2448994ec28a4d8449aea4899986438448a289129250a5e36c26cb7)
(br 100
(k 8 17 0x124348999ce09228a4dc948678fa1c81da9a18696b322a63321f4692ac468cc8cc8c63146188d2742ac6291e12e1262bc3689254c124531a222450c469351611f44d4d12744d45fce72a633c8f15f26a558f615f29a5444f12d1c40e2a894318a3184e92d18a9a83891a11e33ca90c537c910950af0ee1d8e712e54c9b92901f9ce18b514910c513c39d6511a1ce33ca98f63048f08f18a9a8278b7a5a23c5bc21c7d1845486298d2346f89214d4a49888d1773149993a0910fa548c32ad8309d09d224224ab0e215123ce709f91e2acc51a25384a4891661b46782454d14d39c61a6611e37cc10871869f8688c34d465)
(br 109
(k 1 0 0x0)
(br 115
(k 7 19 0x2620b0afa544aa93158ccf84ca9e21c2529f91209918ca1ab614a4c44594f54d2f0b5a8614c6f941063244a994f4dc37c4a49314a2ac2ad630a6a6209891a4fd6717c5354314a56c0aa288a5584584ab0a74dc2be4984625e1022ad3117d4a423d4d53ca9015cad2a49914b14f37c6290e9983f84ca864cc979822de4fcd1)
(k 8 22 0x52c559612865149487925a29e2fc96a66988d913209894d52d331323649b0a1a5e4cc948d92bcb714a12f11a5345594a525370949524dc4e89709d5745152d14f15e1224b4a193f4dcae8df17e2c61bc5f95216e0b29664fd591124d4ad0892342cd5d08d0b72b4a90ad5dc4dc2749118b2a54f17b18a574aa8559375652d08b4c52f52c166244528d718a4c832894a960ca549310408992a4388612963d8a505488d1ec4589d0720f6a591208d2654112914a2a44488d0ab2b42fc9d2446b0b09291acdf05989e184528c5112c4a662ba274cd8a90fe2fcd90a795a37cd49826181a44a4992bc6c8c1152282262548a117e528a8837a76438ac93325e0d26c8c130c6b99e0a933cd1))))))
(br 91
(k 7 17 0xc5276276989291be252688d912939c5e8db0949066780f21b49b304628548278830c22a529344518bd1c66e84eca586791620c609b21b24d9332562c4488dd15f1ba2f4e30409b26197e0bf304739352764bc5d8bd1be15b1864098a17e988ab1b6708eb)
(br 111
(k 6 14 0x7384f4c91c65c8c51ae2ac6e8cf1b60811dc5c92d15e29212a5795907d594969c624c38cbd1412525645692f2da53c5c8d7264648db30c122648b912d0f67085799e374d1)
(br 96
(br 75
(k 4 8 0x374708e307192633cc31ae2f4738db)
(br 165
(k 5 15 0x708958bd1592866186c9c26b8709264c43844d4d72cc26c5994e2ac2cc126708b65f8619c639c6d8cf)
(br 174
(k 7 17 0x186324688619c233c509310b139ca48bf1b61867183b8e31262625f94914233c5e8ab1ce36c5b0c91c24a41863b9ae4ec538bd0c338c384b31ce36c5f8c23ac1d62fc6b87a2845e8db0c538c4c4e728c2b26b8e11c617a618ab0c333c184e71b63ac2b)
(br 162
(k 1 0 0x0)
(br 63
(k 1 0 0x0)
(br 183
(k 7 19 0x831c25249493112633c5f89b13538c558db1352824c4948b31c636c5f8cf06435c308e71b6126678bf0920c233c6d8e317e368709291ce33c6d8bf6644d87a0e127c538e717e2cc4d89a9c62ac6d85630c2fc738db18617e35ccf28c75891)
(br 153
(k 1 0 0x0)
(br 48
(k 4 10 0xbd09f30c718e71b61ae678bf1d6cc9a5)
(br 72
(k 1 0 0x0)
(br 30
(k 7 20 0xcf35c948e31ce36c27c478a715633ca48e725236c71b4a19e39c718db1545f827cd71c633c558e71b61ae2cc539310bd30c678ab1ce38c6db4a0c31726b8e315639c6d8cf0ad631d62aa4d4a492916629c5593117e38c738db19e27a384b09491664c4154c315633c738db1c6de8eb3aa16d570d711e27c538bf26233c558e71c636c38c6b8e719e36c618da08335c5f8e318a39c6d9460d11726b8cf14238c558e71b62d8eb092b49c9)
(br 21
(k 7 20 0x12b35c6185f9c62ac738db0c333c35c4f8b31c629c5f8ab1ce36c6785e8c316621c4993114e2ac5f8cf1ce136718db0dd630d714e2cc33cc31c639c6d8bf5ec2fc26c599ae33c558e71b60be59c3a98614717230cd709b38c558e71b626267b622d8eb04189b1862fcd709b38c558e71b6286678eb0f2c6987)
(br 12
(k 7 21 0x248248b91422b4679ae39c6d8e317e0941883737abd84f45e9ae2ac6d8e31ce29a5543ac5ea7a2ac6d8e31ced28a711e1b6988758d74a430ccf17e2d8262248cf14e2cc718db1ce2fc1285b28c189bd55cc9827cd70c32ccac8e315633c988e71b626a5f8b08c307d4a4718cf26239c6d89a97ed28eb1543c999)
(br 3
(k 8 19 0x23c3788313e29c5993117e2ac678e31ce36c13e3d8931562cc27cc319e39c718db0dc24c418a716627c988ab17e33c718e71b60f821c419ae27c35d2914e2cc5593117e33c718e71b6d28618d71422cc718e71b61ae2fc678c514e38c558b31ce36c4908f14e2ac988bf19e284598e71b638c3737a518708ab19e262618e709b38c6d85c8d711e27c538bf156186678a127639c26ce31b62182e4619ae2ac678a109b38c738db16c1e4678e31ce36c234bf0c309935c719311ce2fc6db3e31418946b48eb)
(k 8 21 0x27a504a492910e24c988a709f30c5f8ab1ce36c4c4cf08f1261864f8b31c629c5f8ab1ce33c6d8860a517a30cd717e2ac738cf1b62d8eb1460e116630cd725238c738db04d8e11866b92911e29c718e71b62d82e4c31ce36c719462fc758375ec09b27c619ae2cc5593117e33c738e31b608f35c30c9f14e2cc5593117e33c738e31b6218618d71422cc738db1c608335c5f8cf14229c718ab16639c6d89208335c988bf19e284598e71b638c3737a08f35c5f8e719e36c5528c7585b55c30c2e4619ae25e6793b142136718e71b60bd27a6b8ab19e19e30c6d1424ec26ce31ce36c430619ae26c418e317e33c558e71b62d820c9d9ae2fc508e71b6136719463ad69))))))))))))))
(br 76
(br 171
(k 6 15 0x2eca59c22b4c305d9c20ee4dcc335c5e8e71d638c6e8d91b609f8ee6188f162324958ab29a39c718dd1b66286d8bb1b23accf)
(br 176
(k 5 10 0x1c225a6b8e30a12f46c8db1ba15a1862a4b329a39c6e8c511e678c9)
(br 181
(k 5 13 0x2822f4172619c2534758c91ce38c4a4dd1b236c36c5698a06d94aa1897986534628dd11e3accf)
(br 186
(k 6 19 0x1ae12f30c5093b26e4cca894d384738eb1c62f46c8dd1b61866286c8ac986534758c933c5347089318a33c648e717a36cbb)
(br 191
(k 5 16 0x3845d9332561c22e45495d2a24b4998c930c758e30a93746c8db0e718636cc50a914330c6c8c91b63accf)
(br 196
(k 5 12 0x25617235cc3162324738e31b63746c8618e71b638cc512f1863ac9d8e72a22c4508db18a374cf)
(br 201
(k 5 10 0xd712f1c2618c519239c758db05ca862b470897986314738db2ec4a450cc31ce2846d8c51ba3accf)
(br 206
(k 5 10 0x2f41729798636c4b46198a26a648314e117a2847185999239c6d97625e3646d8e71ba324cf)
(br 211
(k 6 14 0x50c3852f17a324738e31ba3646d8568c329a1865198a25e39c6e8db1d6678718c91b2374a69351d618a738619ae36c30c6d8d72ec4bc50ce718a374cf7642ec4a4b91923ac738e31ba3646d86e8979ce6786c8e7315b1)
(br 216
(br 221
(k 7 17 0x4bc6d8d91ae2e4618c906e97a3646d8d719225230cb950c2f48f06b98633c648e71c636cbb0d91ce62825a618c517a324b494d60430c5e8cf1924b8978c329ab786b8c319e4b49494619235c618e12a4286618eb1b63255d0cf17a3253f0c30a135c678e717a38c6d8c92ec670cf1d61c6618e11b63743846198a3247b)
(br 231
(k 8 23 0xb91862f431430c5e8cf50c324618c517a4b86bb32518618cf2b433c8f075835c618cf50c62946244970c270cd599f15a23d450c91862f58115126a3ac6ba9a14917a25e35db754450c628c36043646b8c55344fcad13523d7b0e71b635c6189492b25e6786791eb786b8c312b33c648c55a41ce5e85e98629a5c88f192ae8649810db19e604ae8c51729786195a53447a5a1ae39c2e46ba5e2b49689a86ba5e4f424d4d14d2f4384ad0c333c36c6494d1ae1f8ad94d19e298618db29a38c7b12f29ad2838462a8636c64b3218a35c6794d4b435c348bd1c239dab76c25e6b8cf165694a6b3e0c51ae978cf15a38c4fb7a27635c648a34fc3246b8e717a36d810e123cbb)
(k 8 18 0xe11ba534758e31b632425c979723645682a52f15a36c6e99e17230c5e8e119239c718db2ec33c6b91e1b239cc5035c67b6e30cd592e1c636c6b8c30db1864b86b91eb7830d2f6942f5810cf1aea684bcc317a314678c94b4324618cf0bd1aea685eb0231435d2d28c36c6b8cf2a433c6d8c512f25a618c957438c67826d4330c478678d72b46d82cc6da864bc5b0c313c75a7e25e30c678c91ce2f46d976338678eb17636c3846b8e330c3846198a3247b)))
(br 221
(k 8 18 0x6d8d711e12e5c84b4d72ec1a4cf2b45e8c90c90b333c738eb1b638c30cd71ba14236cbd28c39c6e8ad1b21923647599e35d4d14d1ae36c6c86d8d91ae5e8619410c34bc7599e1c26489228615a6b92f1ba3646d85792f0d2294618eb33c30c738cf3242b05c9ae2c49493b1d639c7194d12f3145e8dd0bb3243747392f33c6d8ce1b21ae618db1ba25e3846198a1b65e8c91ec38c6b8bb1ce1ce648db0bb1b630cb912f18662850cb695e294618eb19267833cc31b22f46b8db0a51ae5d8c91edd9)
(br 231
(k 7 17 0x5342e4c91ce284a30e12b4718db1ba3641c62846d9465e88f0e3143172518dd11e62830d291ce38a508c51d63744799e1ce4bc628e317a166568dd0b318a2b4cf1b6056a5a4bcb287750ca0986338628e11b239c6d8dd12f1062b4618eb11e678c91ec374758e715a384648db1b21b6324b905e9ae39c718db2ec478a192f18623cc50b31ce50450ca118a3ac6e88f33dd9)
(k 8 18 0xe118a618eb1b22ec6d85d9ae1b65c8bd1921b2314738eb1b638c6b8498a11ce2f46d8e318a5d946a18648e71c2374568d912f3146ba9a186314978dd1b236c3ac6d8d91ae5e85d8d918623c7599e17239cc90ac50c286569ae14d35ca317a3742ecc91b61ce3ac6e92f33c6702b52f3146c8db1ba05f37439cad1863accf0db2f4648f618a39c758db1c625a6b8678db18a35cbb0a117a3746d8d903896630c508a933c30cc54bc5682869492d4bc6d8c31ae1ae5c8ad0b315a2846e8c533c6489214625a6b8a11ce38c6e8bd18a2b46d8568a52563ac6e88f33c670629863846c8db1ba2862bc978c31d6678c91edd9)))))))))))))
(k 8 19 0x314738bb1a23ac6d85c9ae092344648b915e39c758db052972384d70e11ae61b121761a2312648bb33c384c31d636c4b4d71c435c5d92b16238c6c86198a36c4d4d117a3742ec618619ae39c718d91b616238cbe98a186324cf1ba1b65e86a172384538af13139c718eb1b635c490bb19e324598709863ac6d8d71c5750bb17a30c758db0bb35c29cc95842bc648b91c22f46e8d918a136718d71d6a6825cd71d639c6d85992b1ae6782cccf344654708c319e2f46d8dd1c6344bb0959ae19e5d8b918a364738dd1c62f47591e9786886b986186678dd18a364758e31ce36c2ec678eb1ce2e54d0c51862bc5486199e28433cd11ba2a25c8d91d638c738db4bcad)))))))
(br 112
(br 98
(k 7 21 0x1c6668a30cd4e4b08b30f615a38c618e709e87728cd73646e8186518a7514eb04e4aaaba324488a595a2b6668dd3acb70df853d49694ae82154962cb18a4aae5f8dd0a4a729e8428814b44189b0d90b717e969ae2521c47189b16e17e3b92f12a4fc2525f90a18c9703d9261fc2689b1064fc3193e0ae2b60498b62f9432c6a489b0ee1c4bf10627c5b95e161272524524ababa5f84ad491c655d45094a929686309727cac8dd2cc7584b8af39cc1)
(br 93
(k 5 14 0x19a25e5684bcad2ac618d113e4f415a9797e17e1c46b93219a5b8b90d112d2e4599be1be738dd)
(br 104
(k 6 11 0xad34c9c85f8ab33428e958a397a56c1924e8518db21c4ac8f05d262564ab1ae3d89689d2e46a9be25e4e529)
(k 8 24 0x16e698b916637c4a4598df3544dcc90dd39c668c30609d6374968c91ae39c6f8d327403ea6a2b4c91524c45c9be3745992925a4ac2ccd312f3544f4eb0a91a66694e05096e35ca49a637c6e93f0df12b35c9884f9ce374c1152334619620d527e9494d25e23c3988b19a4cc5792d129186608648ab25254c9792d15e2ccdf1ce1d66e8b70b11ba6997a15e1466e8d52764ac9892d1ce4fc978bd095abe2bc2729582bce72dc5191e2cc0fa3b93608125a5794712e4a4ad139254c117230c759c618612a2e4c10d734c568b32521294f4958b915a2c4d5262186758a1a6a2ac978a708f334718e73646d89e84c4b10d351c2a4b727a30d3503049516e588c34ac1be958c31ce948811350b14ac8b0d71ce2a49f069a56498ad9692622bc4b87514e4b4618cd0a49266f86f9d65e87392f0e24ccb302ca3ba72254e71722dc5389728a53c699c636cbf))))
(br 117
(br 110
(k 7 23 0x29c2cc658c14a427c9d12a22412a4dd352c41366587710224c09926ccb27210e4992a27426cc1166334528d505792e59cc32669585395217e2ac6a9a236c1a45495102e936136a18579969783491613e4385b88722424c9513129c5f8db31c3045b8c331430c568b10c332c528ab26e6c81d5290d2264354688a12f256432c9924c4a4a70bf25e354a90752524e4710a92525882a9b25e85189919a294b9)
(br 106
(k 8 22 0x4a4538cd1291922a46c81f44d4608b12f5292822a4a494e9e821c9a8a92cc4b8df08b31c890cd13e61830d291564784f84f966252a993626a334b70c30348a94f4931b22246694b4ec978126548af197364b713a1529892b2b408128a5b84498e9797514e0d64ac31d2f08127615aa296e2862a44a4b751d3d13152c668b12842cc958a293508d2cc8713613622d2f08315a244a9093256538549551425b84885b95a6385489f8491f4bd32c2825992f1562764bca38811d4308448d627c4e8b71626b8a68c7063a625549a8ab52c6f89490e29cd1)
(br 98
(k 7 21 0x364a7093204cd0ea26c6186c9390524b689255887122284448b94c49b9ae31c35c949be0d7292214498cd4dcb10c34ac1465b92f18e71829d3526e2c4959590ea11a0961d441a56106234a71312567194616e6685b85794620cd733c4d4499491c64dcd11311621be9493315a1826b89792923421cb339c5145786b88d2dc2dd4d1ce12628c548b737cc9)
(br 99
(k 8 21 0xe31ce36cad26a26433c5e8e71b635c718c31666f85c9962dc10a9784f86d95a39c9b0e72349a8568e350c2b561132286658b722c35c7382b4e70ab3452f13212b4bc4a9832b24f45889597e3246d87392917238c5f8db13c6b9be06491e2cca996139c718d7286bd85894317a658958224e71ae36d2f2c225e112958979924f4a485ea621c69a864a6e1ce948b937c38c6493229239c9d92f1ae2b45c9961887389d8e7142568468f6264b08cb0bd19e3252b22c2847386b8959ce47873b3a1ae39d6b0d11ec36d4313258451c5e92b1b64a44bce70b34ec5c9be2a639ccb0db1ae39c65aae338b7544324718648832a62fc5c9351b634471a5e15a3446d8e225e3446bad612630c7b0ad5844c9431962dcaf)
(br 94
(k 7 25 0x518df02843899e52450d3d4e429ca90751be1525149c99e2fd4701c48333c990a14bccb15e0754f5290874c44f8ab18214e668979b219a5985999215237ce30cf0bf04097e554438a54e4668cf13927cab89ca6a13e608c928c2449a9491922ac5f9be6882944c89f33c9589128e4a49892f19a3046f8a9192738db)
(k 8 26 0x5f858851c871522869f8c32fc9489714e24c6693713e2946ca562e4688c90bf38c32453929262344718ab0b39c64f49489330cdf030465a7e51cbf0419964cc630cb2a4388df26e18214328e318a19511c451c2545f88b29c4b9522669a9964dd2b29e23453c589c618238c3a88111a9883053734426e4693d0d259c51d4314e32c9587514a5c99e36c3341662ce50c9509551c6682745384312c458448ce9e84f4168992a423c6309122c50c672c450ccf4accb0cb3045f85884995250c3086b1292cc32c8915e27cc90c11390592a627d292622a6648c128cd11b67385589494339c648750c92743245393e4d427665839d2b3044f96214632cd91b62564d42e4545571415b4c1196679ae26a3342244c99e2667185399606595b14e2853f2fc2c93916b0f615ca084ec7b284d70a127c252ad9862b4648979293065bcab94d38c9b8e7364052658c315a324a78df26e35c7195236cb7))))))
(br 109
(k 1 0 0x0)
(br 115
(br 96
(k 7 21 0x18e28c1ac6b84e48b2045349309c93e1fca58a509c8a24997e2ac4e4bd344628df09332417a35d530d70a3294d134c08712d2b08a5c4ae9472720df314770da2b4314c709118e3f84ba860fe50c4c92a34c12cd11ae324cb05f98e244958ad16e17a57cc90c7314e3)
(k 8 27 0x282598e312b09308f10219c428711162448d13664a5e07126cb71422c4988ab0b70b724c2dd2b0b74e44d8ab17e2ccd10e32725d818a9f94127a4e4989470934dc2252f256a59330fe26c5b8a903389b11e958bf344cb31c4c8a312d09331c678a31a2192548a10c92c4558689720d11325593315a4e450a621454c4154c50c54fc3152b13f31c5c85885591a689962864ec5c8b72ec7199a02725690221cc910a2764795729a54c5c99e224a39330fe24c4a94913d1322945995216e16e1566b8695342dca51024a4598c91462522dc2e85b94a324a4a72192659a216e7185b8cb31c2dcbb0b396e19a26c3584c44492235d2f15228d532721126385b9762726797a6980d6628bd18e24c5f89b4a426433cb917a5d9410bb4c45586e8cd2c427e9493126e10e959632a612a252a9962256998528cf2e42e4bb32cdf))
(br 111
(br 100
(k 7 19 0x2a2a993d0ca28c9313a27c2b404087756c66a82604ad1accf15b29c314b90f62c256c6284f8d250427d3519e5d8638c530c25c9b1aa09b07328c8907307726c4993a15e2dccf1aa2e6638638d50fa244bb0af2e4d10c518e6b84e86899e4ac629512661a2d980ee534cf4cc6286b1a414c6304b98a33c528692a4554bd18635ccb)
(br 104
(k 8 29 0x6286597e29c5d8a308f2bc6682fd5327a4ec54c28c23d5304b26d2b2bc669120772bc9d09d11e50c4a84d8e22ec510a913132cdd18e58949066a762bc4484d56715e28ca9863a7a564a1819c9b09f92d2662a458ace2249d99628215e658eaa3850cb14bc51c65abe08f19c812962440588f2b188132c9c8a32861962899a9889a972266112659ba5589d85599a4684c429cbf2c4a4891020c639369889125a558af24c28e1625796703a95e20ca74acac8a30af2ac4b5492960dd4c5431312e44689b12671827c9315e234489410a98ada9e3982c4998ea6e8c726c2bc51d3138c668bf2dc25a578b911a38ccf08918e54ca188f35c17e52c931065a424d2d1524ec9992b0d72a25d8b91c66a84c471922149095245551462925f95e262b4838c5d8b72454b055a62354d7089334bd)
(br 113
(k 7 22 0x2f44ec2545d87b17256c24c4f8bb4ec4d8ee1574fcdd05e835a963b8bf4ac374ab8612be4cc4705d97a13b5a52b08f12cbf8bf2662e54713f0d6136588bf19c4ac2fcb925cc30dd2dc5385ea6e17a0b115e524bf4ad2f0ab2b6678989aa1862fcc7)
(k 8 24 0x5640f61dc2f9624789d31413358c5f82f43897e9598653c4f8c72769493114e2664a44cc618244c314a122a98a594243855491186558a98c31535549b8a38912ee52a765e8c705f8ab2f461861ac66042a44495353c54d3b0fa26c5785594a959962565b84095a33c30cd70448932569882521f48111e2744a98a0d5932949224f45f8a118e618d70672ac679660cf30c4c85e92927a29c4c88915a3153b0a919e998678c3067244b30b74ac18e958c51865899a1863145f8cf0bd32c5892b2ec1431664f529132ac93727228c5d96d0554ac9d8cd2e40ee2ccb90d717e2e4c305482e9725985c97621c6b8bf4c42e4890bb2441ae61840972508559626a85645c94d264b28a526a504448598c315626c958894a49d9330cf2a44ac6793b2662e5310b9284256619621225644d467a721e494889095284598c732cdd))))
(k 8 24 0x648a5a565b858cac8b34dc5194f4b44b8a727613f52c688a13549783e839a8a4b4b6857a9e15e4b53b1862b4cf172608508b11765f84ecc1172628978d114525e5b85b97a3144c8648ad30426c608182978bd5546494a1824dcac94d112264a1a9212f0338e61ac690b6648992b42829b98a9d8534c130c4bc19e359822b46895e1925c81329b9821325e8c52fcc726227204a9625e43e8892dd3726a07a28c608b72fc6a84f8604a12a250c968912629c8d516e6e85f93b12a5b4b0955142344a492b16e4784a8aa9a22845c94e276314648519822c4cf09916e639a613112f17a6488f1314e49584d9763444c4ad2dc4b93b13b27c28cdd0dd31415a5b8bb4d4324a70a312e2845393907d2b4608b12922f42c49785892f11e554a488952c988afab6304b72fcd938c658d7))))))))),
(br 113
(br 117
(k 7 26 0x2d42c40399626788926228cb50b1274bf8ce2445285a97e31c6ca4e0a12fc6b8954dc2c4a909e9b2568988cb26e978679c23b42844e4591da608a794116a3b4c90ad15708d13a2b44f8aba969889ba8a1429e84ca5e6b84f49d4d46497212a28ca08d72624a497849c2a8a5524ac94f10e2cca69371b25949896d4e44e5630d75542c69c859514254bb09d29a6489895a3b4c5)
(br 111
(k 8 25 0x2565aa6228e0a14f45aa824e42cecda56106162254ba92f2b25243b95e26c28e136a696a988468954f52d14b0a4a965a922938d3971156698d70d30d314553c98895a5a2ac53d6552c2522de488a78ce69aea60cac8d11314bc4b45589d0ee294468a12561a242a7a0fe2c4bf18e5c89f87b4cc2b29e85898653c9892d14b2564f893a5227a568a4aaa33c9c92f2662565c8d337413320c4b49b14b16654859ad6618a527a2c4568b9142374978bb12d4ace506e8ab96269a6e3a41422fd2b15a4cc579453b413a98858d315242969890a15a948bb0a32fc348b993714a3981555445514f254bf03c97e2d48914202aca1524be94f26239442ac654ca58b54a49c8bb24435cd10b526257821c489a25b44193749c14a9897231c6797a2da099525550bd0bf0fa4889b12e5d4949354c4a28d12822844c4a51ae4f4d9)
(br 105
(k 8 23 0x4b54f2e4a682bcb92524b429e5c92d0854f49c96f25295895a86ab8e11b206112a1cc15ea48a729e42a5611a949313440af3452d2625244b52b2d41a29694a0b94dcbf01346092a34444868ada29a3e828e959a23652d14d28667ca795f4c4b52c22e49ea4e0a921caa947252032d3121c912245d841894ada13326e52cafaaa9687d089534b09272544c4c90c92e4d50a531c1763249c87b1569387d14a4dcae8309272724dc3796f3042546497228e2e45d96b4b49e9ce0c12ae5a8d533c13e9b82c64f537096a6eaa8bf27d2904b4cc2ae9490629a2145a937262354a18ab49c4a43846a8948a52925649e942634624b512e969571375742854f2a64c455d331572662d42ccab0a316aa199b2a693a726e8e5)
(br 107
(k 6 18 0x56cc54f4a29352522ec959390bb12b5ac990a1a564d579129132ab94114e0fe106ab87910a534d1364968af)
(br 114
(k 8 21 0x98865a9e0364a918a65a620a127a254d517a36c50cc549c4c4939221272622ac978af1b26a80c250a6253c4a9962f46394aa08504a5a6236c49cc52d42a69883e9522a652caf12e27a554a08b393f52c4fd7328e5aca1933354948bb2562f4638d94b40fa6a93d1324a4968bd14131c284c52e418a6c97e13e2fe999af2da63c27d63262292938292c589350cb595b29620d3f05ca7e378989350c14ccac88324e5245a85a9574b55f0a595d14b2a4938bb20ca38cb12e5789397e6182d4bd2ae038a964cae22665c981142584588812824c410aa193f2662ae9e857c855d4b59612aa4ac55c93a9a2d4a2941314dd)
(br 108
(k 6 15 0xa298a2f53704ba6e93856a9626229a9396a0ca13d1f55f16a122aa81b4ae84893214e46975194a28b54bc938bd0c1314bf05696a2f43e8d518a648e7)
(br 96
(br 100
(k 6 17 0xa12744d4b506316a234999412ae214a485a93a2847309a9412744f1aa1ce1ce4aca795560439d452a255ca09da2ec28cbd14110e30cc7)
(k 8 24 0x962952b0ed14512caf05352b49c6a95527e6184a9ce2e45345e9491414b4949c20962d47093713639c4ba72256504468a5036c61a5639c4b1a23849b92f4b49493517a3149c8d551c29e57833d2b18a9389b26a24e3146a86d8d518a5a8628d529436c688c525d390c53844d4c317204e94d30c96a56554518b939c590579aa1aa36cb505094a768d10db0731366a8d119ea783453714e4a4344678db0d13552d28293825456449d472c6554a2abe24ecf8992d425a5ab1e4fcc30d52e473852c5b0fe25c279412b226c3892925e28c4a4952722cce12442522552d26a0ba25a284d52bc688769ce1ce9386393f057d3751cb52aa27e6a98629a4b493a5614a628b88c52e414a4bd2d2824a45c8c51aa2f4e10ed36c8307389311e25c2549592916225c3883d98aa49c24b4aa88d13a28457c7099e03d3148714929433c9109720c398b909d36cbf0e118639cbb))
(k 8 25 0xd11750ce274468af5649b8688b928410e5c92e4b4314578e90438a1136aa89713e5ca9e13a6180284512bce91022945249125ea596a142a08db0ad26c27a1d25aa9650cbd87b13650461a5a15a9b95b09b93d2b4d10db2e45d8a098a938a58488e90a4a963a54f26e4f5270910962b4bd89f1061ec5d97a28217a768e90de2d42bd3725ab582e9271b628c52ab6738a889784b8ad2722049b50454456835a822583594127256c978de2ec27cbf8aba7e6186796b25e4fc5da6619e68992384c7))))))))
(br 117
(br 103
(br 95
(k 7 22 0x10c2be0ccab8e114a3b45e4b116a9990a0a92146327219a2984482a4c116a2c49c9792823b4851cc5181ed3316a61c60a4e1532d4ab93927e16a9b85a84a932294c128433439839a8616a51859c4e5532d4a1a4e07359d334ec49c4ecb50e66589f853a8627a4cccb2723324fc65aae35c668ed36469814a9fa664dce9)
(k 8 21 0x5185351c999671334dc4cc298b392d26e538930a71832e6a79462b23ba726294327614e4784d452a6e1822baa7a9a2ae2a29b93d292b889bb1611eb384a89b11eb997f14f50c3385354f2864dc5894e1b611a14d22cb119a36ca72e606d90a254ab8ee2c46b51cb9024c53c9b93f0d313a06d14c7555c771424684e8d2514b91022c42764cc2345246913b27454a9e5c8891421165884594e2bca50bc84ba6e274b91524a8a79474b4669d22a2594a297129a4f49b9332764d42e52d0b91d424cac98a26c53cbb12d554e10b9043ae649c2e4b127a5854716a13349c9e9350b94b4950d91c2aa85aa722eccb1da09b13928c5798a294a08e91b233437808aab8e910ab29722c456c518d92d456c25a9b9460e61ec518da36c18a5192a19a4994e3b4d7))
(br 93
(k 8 21 0x32cad094de80ee6295ac686b8da4f4768dd0e11921c21ae6c8c712a628629aa3b46eaea1ae35418a6b84a8c53546d0619aa9e8738c52344bcad18e1ce18a6b89f19c3143546c8cb2b429a6b8da4d49e8f23b46eac61961527392f1413a4648c50629026b8db1ba3b53f14913735c738cb1923a47084d8d71963a4628953346d8dd1da4e81aa6198a2844f8a91472526b8b109d384748c91b232c6d8dd1da5786a9290569c230ca39330e120449931314648df14232c738e909535c6c8db1da3752d)
(br 109
(k 8 29 0x1862d611e5c85c8a1a72a78a7292514989ae11a9a853cb91021822548d0a79ae9a9374b4a084ca5206b935116a78a6a8e4f4ac95126226c9b9412e49493a09935ca51522fc638df09685088529c4d4bb873136ae88b2c6294b58b32824a4d74fc13a37cc11ae9985c86394a978254bf14a31cb106b835ca92724a4469422543b9494cc968c73a412a2a4b917e56813e4e84d5334bc1d4ada9a5f8bb95a264468a52864dcd91450de4bc4f53715a0de6b856986668ed)
(br 118
(k 1 0 0x0)
(br 108
(k 7 27 0xad93f3a4a3a6a564c526649ca09390618b285d2f69a939315292aa4f44d94508527e4d46697e027eadaae22ca697e334c329226c6289aa6229cb515a4bc4dcb92860753345a99608912f2625697e5849c9291965245a99239c165315371d22e4d713d15a27a2baaa8b313349c94996314d5)
(br 98
(br 107
(k 7 14 0x1634b4988c212c632e649c4684dc591374e45842bc454c45394926a49856d31112324a483285929232444a6e51864889031a5a9b84d88928c2d86f9261472ca2bc968914dc235314e44dc97a6a4a8ac9410a65b49d94f26a13959457a625243184bc505371652929c93524c308654af26231ac62848102924bd51272b187f0b3aca49ca784993f24eb7ae613558d474c42624484bd315e42c95956c4e4a4b062e477)
(k 8 27 0x890c18a8916448b937cbd8162968b51121944686d15aa8a7251c9499223c3a495095282988588519d2598de86b53c3b8a70a48e92cc988388ee6681460b2ad9333244a8a51664a4df262a28a5a6a1272cc9b93b28a5049a92d0af126988598b2252338aa96529c49c9b26612a3a4255311023a9ba31c12f51436a521572ea2155b16d0754dc4dd6517229ca4a721164d44e56514e1534bd5b166aa8284539491491d5391721424088913aa88c489786b5645b53916229cad029e2d8fe9c86f2aa55d474b4668dd38415eb193b0634b4594ad852c894cc4b4285334a49114b5cc252aaaa630c59897827e99af24bc388998c34dc792621664c4892b414b4cc3309114d47131324d5))
(br 99
(k 8 25 0x9f3545249d8e719649cad1d23845c8c909f0dd35439cc90c951c324e91724980318e29e83185e1869b8ab06152cad2526a88712219c4a94716639c5c8e107396615a9794717237c709921ba3845ca6a0c949ce922449c6a8e91c21d26592f0cb09539c6a8e159c3246a92f12732c5c8e11d2a99352c432c25e52c588a906b524ad35437543122554479290ad4c49b8e728e2ce08f1671ace72864cc9e9472b4a484da524c4c91724d4708659473a475)
(br 89
(k 8 21 0x6b8e9274538e7093a7a6e829ccd1964cc3386a9ae08519a19a4a93a51450850a726e8911322945486b98211274a521961866693719226e6b85f9d22aa4f429d2935449ce72c44cc9892d09d1aa32d270cb1ce384890999963a46b8e729c354c905112732c968c91d235c708939ce5886a84a98251c528aa8dd30c9b8e704e9aa708df0ce1aa648911ae19628a648c31d266a52a484b4cb1ba3246684c4dd1c23045f8d31be334738c94f41bc5382549eab214e6693e51c5046a9920f27092d0c9122738bf1a637c13a6a99619a274e94a429a948a08ad32c749392764dc618a2927374528bf26630470825c9f142514a68ad3544b4df1a61aa66962a98608608a4ab252c93971354748659ba0c31ba4e89309e94e658d72826685286199a2760962746693e6a89915219a608d71d29481374a4cd17e6e9471ce1125242c84e92a6a8d72c535)
(k 8 19 0x5a8c91a6384748dd04bcad4cc938a6aaa51c24e32d552da5349e9454a44f499865a5252c6e85d1624f8c90a6a4e4cd313546b8948949270a14cca69964c4608c917e1866f8b91d234c6e8d70c31924b42d4d71ce3a45f8cd1a625e53c6199637c09d32cd51ae375330cb1be34c6a8d729c37c32c6b9aa1262fccd0cd08f30c508b29966e84e8b53a5290a124e4cc354c91ae4a4738b91822fc668df1ba3a4699624fa7e0d330432cd51723a46e8d70dd06ea7a658669ce37c5c8c11a60c650c698931726b8658d34cc374e91332ce4c44e898933554a38aa8c650c69893354950dd0dd1aa1aa334cb28e4e9311722fc2d4d71d219a32c4c8e117e1aa334c31a635c7494e24e304668d317e2e46b96212a27a658c327e2aa608d31be39c30cdd0c31aa6686a8cd1c2375311d235d2927d35)))))))))
(br 115
(br 107
(k 6 15 0x658bb065d4706a92d2c644aa24e48b146384c11863a494898935093a526884f5351766080ee939a21a24fa9a698b3)
(br 93
(k 7 20 0x12e4aad2294bd1ca4e46d8728ab98e9584a93725631cdf18613b2f46f8b11da4ac7298217a4d84d8609326681a66092b162a3857a52286a7869a826a8e10699aa30c668698cd1be608e129c132668c73a41ca1ca2aa7493a3b49e9450929f839b0a4ac9b853d4b256638699aa658dd)
(br 109
(k 7 24 0x1472f4a1969143276a69351390bd50c23c28cbd2cc5a54f13529c5349a91a5c8a9a621726a815e5c93959caf8a6a9e969a6098a9a5e8b7a72274569631aaa881665042aa3aa9a16653d2d2e4b994719750cd3262294568b11daab89728a4fc9b92f25609d116a095325e2449a8a7a5232c4aca9aa25149685c98655ce50ad92f2f4958a9186638df)
(br 148
(br 114
(k 7 23 0x5e43f95f24450ca92d450d4f32c518549665045385689896a978b12764ac4fc1774e4b312a2d43d96324e3229fa7a2aa2aa5044a8b54f55702047b50c042aa25248d55cb30b30ba9e83eb12be85994329eb085a9960de23c2fe9595e49c4e41b52753c5fc7f14b1729f865b3ea682fe9fa8627ea48a1a9a2cc525b533e969a21720fe4fc59a862ae5488b27628c2d52b1624e4979271566e8bd1c237c5f8c3)
(k 8 21 0x4d42e24a8a32721acd115a1126a846a5e0a6a9e57ca19ab28e9a92f13e6489896a05a89392aa991228c5346a97b2861532544b89f5bc7f2725e852c9c9a232ca192f1aa499a6068a6a698c92b626c978e11ba30c6a95e4fca492b0a68a693f4ac4ac518a69629b8a6ac22ae2c459a5a68851a721a2658ad25e25e768dd18616a25429a0da958d12244990a09b1a2448a11263884ad4d14d2bc7504a926126968ab8d6ce8468b3949534534af089375930950d115b1a2b3aae0c355d2b5fc55c204c31a626cad096a82534214d15d454c1bc458da25a1365688d20422d2b12b2a4498b51a29c830c47aae05995a27d57524284af2c42a69d89b16a34cc992712628222c5aaf611630e618af4ad2f3247080de648e153c2347d12d5e44e8a109509d91e27e95a92116284708931b45584e9965a82cd2705445753c3f86b4acad8ab106568ab9867498e027e4bc9d374a48a115261a563a45f93517a34cdf))
(br 118
(k 7 19 0x569964e46081125188b2b69c8b12566e93b1aa5042724d8851962c4b19832e62c6a18931221325349e89f18e5445e94128c2c451a92139304a934457ca684595a2249898612b32cb519211e4d46a85498628c588c10a3344cd)
(br 88
(k 8 27 0x5ca5a1969392f0cb4ac649491524c46199a544254538988dd1c25186e986608b30234dd10a51c40aa24c4b089d2964ec9792d26e54c9a93d24e2e4df09595734470828972334e5025697aae4dcae93f30c4994b24e25e609610a293f25a4dc318c130c598a12c2a384bc0833252f4ecaf94927e5d4c32ba5acb094d1be2d4a5927182a88598c325aa09310b328c14915e4fc548b34ad4d02bd4d4ac534755a40a3ad624ed1a92a68cd5c44dca6a8213749d61262688938d132c14d23c418b3276938cb14f1260fa358a49962cc4183e88327c2d53f02891e27c24ebf8fe24c8b0b394f23cab8ae90654c9f80ec8f0731123ea8e5782a42d4930d6ae94f2a62cd5f4ac0e622d2b25a619d2384c7)
(br 83
(k 7 22 0x182093324668b913a9a8e91c232c334528c934c30464a5a15218229e618cb1566686a82556729e4bc648d52a61ac969314d44d48b0c952c559a6a38668cb0cd304a3a561a66f86996619a354708df2f44c43f84f0b50cd2147312219a5188b15219a0b64dc4c92617a264a31560bd4f47308b0bf58c668488e69884f8bf19a9c85fa5a6089b93125a324d33441029684c98215298825ea989d26a53ca91324e4cb1c230ce5)
(br 78
(k 6 24 0x50d490b50a549c2d49395a4c897952728dd14b4e452d3532c9b92b0a199656ccd0a94f49d8a10c338430cb917e3546985f8e130408b2d4a194128a27c599371722a4cb1a6334e90e11a63a4bd)
(br 73
(k 7 21 0x28ea686b234b98cb34c2a45f1222fc3f8a315e2cd270d34b44c8a184f90628c4dd590751391fc518b52fc2acd530424e16aa08a0a5e30e619924c43a4cb1a6304324d112f063504608d31d22348131c11a7485a9921f4688c30c3334609411aa3844c9354ac264205310d10d123c2a48127a28a9c8659665049a8ab1be938a125a4ac1326897231c2e4c30832566085c97e1be49c2ccc3384e5)
(br 68
(k 8 26 0x29aa79a64e45189b2b61a69ba4e4b450ccd14d3044bc5054309125e4f5532723545c8e11ba32434c9c9820d34f4d127e2ba26ccd0cd2a66f97a0af4b42f4d30a33046f93e1aa2e46f9660d334434c7492d1ba37c6194a32c6a8cd1c24bca906899a958a78468338af1165644d8a11224c52b2d44094126e102688938b32562569c93115232ca50b32b4978dd19a25e5e8669861a66089d85345055725e1447491630422c6146b2b249c5e8c211637aa60b322ca58c38cd30c0d83b53c504a986e8cd30d791712925345245ea824ec74ad60578dd4b4a794715a25e598e922c4bc6f59c22c28e4584da5e2b83a4254c322c608361861bc4f8af18235a561365a8579a2648e131c28c344519821a6938699d24bc28230c6494711e4d99a1a6143344c131a1a66686d4f535)
(br 63
(k 7 26 0x1ba264c11be5046697a0419432f62765686b15611e2f256a9612a60aba2761ecb92f40e623c20ca11565e8c11724b5530bd27ca493534c354a90b92fc958e90833846484accd2964d45792714614627c4784f9061463d89b8a312d2fc8b0831ccc112d3942629b8359824b4d33442a64bc245453949c82ac939a266866a561024f9512960ee9e88b1a6658608b928625e659861161a26594b276284608959d234c4ec34cc12f44acc31c2324c7)
(br 58
(k 8 31 0xde13930ec291664a5e49ca594908b4ac7284acc93a4c705e9a66082f46092b2926394a015a9c8a32fa524ab895614c91ca244c72864ac74a82192668a09ba17a9893503e99a2a4a992b15a374648810cd3a4cb1be2824c826e7494f286a68699274d4aa8af2964c41526599a1a65e85499219a4c8638c9132a089394b2aa50c609672623a54912719a19a6396f1564dc7494b1821d29886997a9c9a20e90ab16625e2bca79224587d1ca639311be192699470a69d237d271ba1a66693514a26460a5a14d26a504a19a63246e92d19a32cb9186186708d51692ae4fc9688b18228c6f97e29a394608c91aa4e46e8bf09526c9a8284c92cc959311962e44ac4e4cd0b90cd2a4cb0c919a458599371574d4d31493942fc69982688988bf25a34c648c12642f4e91be3853d)
(k 8 26 0x96893a9a28e2922642ba9629e9f8a5a6a6584bc568a90632d42693532c6e8bd19a4f496a8614a5644ca5609926d3b0958c724e264d14e416a52ca94c45184c95624e5082922b9a237c5e8cd2e432cc30bf3042fc2e4c31be708398dd0732e44a86696a19a49c6d09699a519510cd18445829a52a9e3246596717a69898866a5a196938419a64284ec4ecbf29a2f4a30832ce558d33042e46f8609ba16126493823d35172959a224e3445952f32ce50a51421a29594f1962b4468c117a3a47098e35937)))))))))))))
(br 111
(br 99
(k 8 19 0x9596726e324d90e92564dca11b61d29d89d874a522764d8a7a5e2769b8648db29e4ec5c8e91862763a4b35a43352b6ac3245c92b1a23a46daf62ec4ec3a4b92b215a2e4c92621b62345c8e91a2324cd0a52564dcab131374344558bb16236c598b91d20834c49d89b172504508c9364555d411a648599ba294314768649a2428958c91b63a5490d124c192688c31d29d8bd22c1ba648cf17a3b4628ab1b63a49d0959a24a4748748d1192a483a4a11a24c44d0e91b62d87485c8d13247706e9923a4324d11b6ab83a4c963c498988504c9374628e94ec5ea7e1ba10a1066e8932922b4c90c92e4679291664dc5e8cd18a3b4748669b6a88e1)
(br 92
(k 7 19 0x911623345394f0274b10972f4c91ca3346ea7217a6986999e2ac9885e9b20a30a518c1941cc632ad310bd4e4208b11a65f84b56527a2624a8bf03eaca4c44a92b1942c4a88891b25f49c96517a53c2f4a72b217a5faaa0a716f17e29d514acac85ea624f4264b114d54c6e8cf4d4729a206b0b11dc8b0c527c374b30589666c8a90b32545f8949ca618e900c64497a458538f628e95895962394518aa9063a44b4554af5649c8c92522cce1)
(br 110
(k 7 26 0x459a20ce9e8a9156266544a10991422ad3114a1651ac54c9b2c49c8a34ac1494f454d311122944ea56262538284832ac4f4a912b2c45253b041a92999391469392919a4dc4ac969272a62845496633c1869498a34c6b8e90b1045822d51514b14ac408a0a6631426ccf152344c9)
(br 103
(k 7 24 0x26c8119a4b4528a92664c4518ab4bc948bb1a6022c9926c44a5a136668a9099926648a3a521372bc4d52d0d24c426ea7a5213d4b547026c4ca5a0ee57aa6132998c90bb15e26c4e90234c54a5e5689992a7082b52d066a5e6d9661925a86da4e2527286497a1b66c82e24d8a32726498a06295e1dc5e8ad11a648a92aa10e5387d0c50939732352d2ae55442936192a7931156688e9)
(br 85
(k 8 30 0xf20921e4852cc348a71262f44c8891b22a408b224548ad0d252c998750fe244399392f42f4a713a0a72b4d90fa13a6d89914a3347297e0d94ac6d9da284394bb12f19a2f4599ae12f35cd3012298896a4e2bc9a97a2f88d05797a5244684f2ce358831325045dc9381d4a4a8e1f4939652aa4484b4bd2821f53f2fc49d3d18b17e4f4245730cd56c49d4929c1ec17eaa9612721f45a8af14149c9e8d34fc1ec4497a127136a08cd2aab48468aa97e0bb21c49caf136968938832d54d0cd4d412a27a3aa8226459cbf0fa34c364cd0890a25a8538cd16a34cbd4c52b08917d0990c22248b2fe49c1396f4c42554d2ce13c9e9ae688e9)
(br 78
(k 8 22 0x7b04c9666288d0d712a508a51521865f89ea6e4c41e40c4bf1ae768598d92c43b4b50a149c30ce50b32f41f45088909f18a5053f18613f2049b08908926c508c312618a5045892b1b52f0bd1ec4f57701acc517c4d86d2b4539350891332b46297e18ab4825aa998a5049c8c30409124d8224c52b4539350f6ad84f88b09993624d5b1412fc3d85f9864d49703309130c296ad93610a4b8bf14e049aa625ca11622447d116136568d9112769922c22665492f28227c5353d11635c519311362b44a9531ca2cc9592938474811aaa9b23b46287d12218a9b87494a4ec708af1426d8d3)
(br 148
(k 8 32 0x14a15b0610fe22420459294205491e4419662920e659859936ba83c8853144b8af25a2fe18a6d94f30c4686d97e0f225c9f8db29e4dc528bf15e4ec989322b61866d92d2da4dc57942186294a904098a36cb505896636d270c5364538619ae18a5e8bb0d734c728394c318a0a930c6b8bd1122fc628992cc3346186698a6d8509b27682cd370e54bc00eaba429123952b095853966508e5294152428932fc112a48ca4cc28a5f97a29236d27176708e9)
(br 155
(k 7 27 0x95ab609da5ead8e6276359473062623a9b64d4998e112649c5399a4b45f8d91761025e86c8cd3141334fc9a9024f4c9040976364d70ad19a35c4fcc917e066a7618c9992d26a568a117e6d8b31b217a2ec6b9da2b819a628d915e4d49693136c5d89c9ae2a427a1165254d14d504c52ee4d43d9693244ac648d71b67086497e328e9)
(br 162
(k 7 22 0x2c4b32562344e46d8a15042352730c6c92f08d3345e8a726a4c4708d709d97a6984fca695315b5049c98a27c266524c5544314ad1334bcb28a917a4d46c8a7324688e912d09f9da9792b17e5049c8b316212f3346c9b64c46986c98649c728bd18a3a4688e60d92fc4a85f95a3b4528970c514a5089fa7a49c968648c53349884acc5192618b30c335c728a483399a7082fc4a9c2204508d718a584599391b24c4bd1d234465)
(k 8 20 0x468d226a3e96d2b29694b0893342853113129a698938bd1654b41ed35324d104fc9698a1b69592756c7294f1926185e84f99270825cc514136c468a5152284668d317a4c46c9352cc24e4fd311664ec648e11b2314d71d218a2f49382b6af985324a79272562552d19a2922ed2f26a4c4524d314136c25aad8418d34fca683aa621350f6649360b7942a085188d276968b51a63252b344095a763b9b6598668bf1164ec588ad24e4ac3b4db03a9925546693b29a4f4998378324895cc33483173282a6a566885ccd129e09b2d52725e3b4af8e54c43b4bd0959a22f4649760cd2764e49a89912e4c45092d1da6d96634c628e63a553))))))))))
(br 109
(br 116
(k 4 10 0x568b91c2638d917a1a65f8bb1ae0b936537)
(br 118
(k 8 18 0x9d8a30a912239839ac614a3182a4a4a5a54c5192e2241bc469372cc18aa79450f24ec5a459aa64ad2908f13a2241e49490a2bc4a8e11454b45047097a0b34b451c7b0d72bc5e952a68418bb0a22bc1ed5b09b112112a98831cc1ec2247911a5a428a6626621823d2d13a11e2d93313b1a45784cc910952a52918a4b8689734fc2a4688d718a54c4494630c56c4ec4a8714b4999669c827529354cd0468891943a8d528a4bc62825e5d9424cc5494d12906153b1a43c92b2f22e2948bd2852d18a28c6894a2a658c5984788313325d3b0a32246889498a66850895a5a23c5184a46a8b3245312ac4ec276508e6142a183984612e2843e86630a1cc890a14a4688a32bcc1)
(br 107
(k 1 0 0x0)
(br 95
(k 1 1 0xd3)
(br 155
(k 6 21 0x959c24b43855d29e4cccd1422a41533846788b4eca093f2662ecad18619a5e92918a4d45c8d11aa31c608d9)
(k 8 34 0x13928a968a92ca275412e658c4493113925e9593318626210a59467a5a2944c49d4ec4bcaf04493a58c55c7912e12e23c3b8428f64c413c4d19e2f52d13325a0ab4cd2f2bc9b15b1454c45154d0a2659c24a4384c527a2cccd1762e4638d31a23646093f1aa03992ea792b2661960679364f4a126629c9692950460a761224ac2c4564c51523654115e4a53112d09aa5a26d450a713512d504a10ad2ad3b0a755459896a625285984d85315a50495a6651c32c2cd412569780f29992b2cc41a5225213b4c44b9962cc58aba25eb581f44b9965054f09988332c6f18a668a083197a314599293845745749e9060d920c2acd55044ac4ec9790a2bc5e93210a2869d8de4b42826a851a722c44e83e85a56327250c5989d4f55925a5086a896a822cd31059a822f4cd0a127a59c59859956998978ad286534e12e4314548a7856a5e4cd5b14e19a598a294a26614a66a5231c608b930ce5))))))
(br 118
(br 99
(k 6 17 0x1d23445146c8d12943a4830d925c5a8658d91a228e4fc9b92b19633c6a8bd1b23a4ab0b12d5310d130c122748948e94cc4d92b16230c2c4bb1a26684cc4c9291d4418ad1866e8e1)
(br 108
(br 95
(k 8 17 0xad12b5545a85544695a2247109b1040935544b16625624c2649485a2d83553b1974bcab96d2664d8ab2842741f4d52c40ca50822c7109dada2aca116d2c4470711624f4b683959415a588712662259914e4389793b06a96213697a924cc1953d5a44ec6a8cb0d50b1a86a49331454ac2565086d1662ad5511c3549b3324f54113b2aa2ac948949320d8936388992741565ac1c4a72b65bd5527e4cd7d0a12aab49391629882146a9421aa2856d0a13225944c8d55540e6aa8e21321c44289d4c4354b1324668d1)
(k 8 23 0x14d5b4a52ec08d2c45e8a125c568891a24f44c45b4989422246893d2b21a223498a8a2764c4e92944a487145245370a30a2a6e4baaa14a4ec50a9609d8b24dc9e8a32b2276508d1112554a5865a52528528e62449c93513b29626c9a8959ad4a40c128452c518e2948d11d24885daca252a0a6206891a9893b08a504872ac0234bb58c458bd13a305314dc749872e6224a59692be2b4a082baa0a624ec74955294b515f0e621c598911365cca582aa545310ea5d4429451c41855553128a3e8aa84d9612565d57707554c5556d15751450d352842cc5dc4b8b328a54d572b455419eaaaee3045556909710a525450c8aaa98a5e355290c28a1aeab6894a8a3545a9651124d5413244fca09351551f4cd))
(br 114
(k 6 25 0xcb15a6a8988505310794b4d526a5094927225e4c89695e4a45f8a30c133c4c4c519a25a4c4678992cc33cbb2564cc548564cb30c2b44a4c118a284e11622a6354d1)
(br 96
(k 8 21 0x2842f4146ae9390bb9469a8ea2ae458105552ccdd0dd26c4c49114a4dc628978c514d282429291662246e8bd3845a8d50614851aa2f45da52534708b51314d49e9920aa93617a554b31652ec555391a2302565350e29e85998a6684a53d0669a25945590a28a3a866ac226e9a894aaa2d44acc514a18a2ec26c854c40fa54a9e262564a10528af2844cc5753d0f24d4949362cc628d13544f45dcafa625843e9920751669c81f5391329589b0bca8a04526d311aa2ccc90750d2504a2a526e814a2d55913254c9ca62262c289898522414aa0a7a4a43152f1ba70a5a0ab0e62ec43a82294708a30974e4cf)
(k 8 22 0xa18d51450abaa650c35c931531362cc8f0ca0c294a922746a9122523549514328a5d992282aa89e9620f65343541eca08af254a90a90c24489f92215207b274398e25044489110a26cb303793a10a11e328f61669b8b508f224b10588589669d8912565298611e25428a3284d8c328a4e93714625aa1895224e118a1762a6504970974a42eca50975a425c948791521844a46d534294a693f14409b244579714a43884aa824480b69da522524ec690e25984a456c274b30a25753b08311248844936b08449432d21362cc91292c88ad9c21922a4a485e9c2a689d8914fc384a686b09126c970599221364b8e20e123c9d84791214517a448e64a54113f2ed2d3a44b40f639ab626e9f8a5344cd)))))
(br 116
(br 99
(br 112
(k 1 0 0x0)
(br 101
(k 7 21 0x99841816a3fa5625ab49671424cc911729396d28a2569d837893a56a78a296d52425d3d14f24e08d25462a561124b4ac82441a55513a2de96a4e9593d099a5a55416c99a8e67d4f2d449d452bc4fc4cc544968a951d4f2ac266468831623143144a92225c235274c46981bcb2a9e2d42d5611854cc27e998ee1712353d08d13e5944fc772646b411a4caee2b2c489f96a266b289f524cd)
(k 8 18 0x4699a1269d88b16a4d4508cf09a9164ecd318624e4c449d3b0cd52c394668c312734c2054d5644cc9393b19a3586ca522ad4309984986b23ccd26a30c6cab61ca3642b29d9a612c3596219a2642354f1222c2968ab0994c4938c32cc5242764c4e5234508ab12e49c5a8d904aa4e15a4c97d2e20a14d4b52ca33c21c5a53551c5c816b49d2d19e4f444ab20a7ab233d5508d2fab590e29edd80e2aa92a395652c4d314730d2b04e8cf12d24eb5828c9d19a33caf12625655c5acaf27eb29322a62e25444893212a468578c22766681dca30a32649d0ad33c4986b03b95a12a3591615622c50d475dc58a9e08d224274931272c49684889a2544fc4189392b2bc6906b53c11a3495a5a84a8b530cc9)))
(br 108
(k 8 20 0x2620b516327661a6e2c65453127e26c5ca6a554a2816a504cb4d4409531721f4a2a4e2564dc534b5052ad213728a5aa9a9385288f2ae276408528a18890d14dccc8a5534c2a4e4695b1272cc0490feb789c8ca5285a93e26e479474a49f8b935c4c49d0b52b40e614e4089d35c9b8b91565344b8a52625e829a3ca6221cbb9270ce4fc9d9632da574a49551272765dc9884f48f14d1334c49f8b926c5dab62b629a9b966266262ae9969499a18614332d272764c44fcb9156284e5)
(br 114
(k 8 25 0x29a11a598dd12e2fcada92668418588ad4b41aca114a2fcb594f0dd12e2bc4cc9d12b2845689d94a3342c4bf26c2fc8f0af09da6625c6693623c5294d56c2945893f1425999e0dd116958cd12b4b4294b314ea193502cc932762fcad94325a66a6217e5c8949a2126938689762f4618c5098941514468650a5274be96f1311669489998649caa8598c327625c50ccd4b40da25d4329254c4389995e30c06513a9393f25ca793b4a4274a594a2825548f2d42824d92d15e2cc529420b099a315310ca26c528b32aa55823c6789d19a17d332fccb)
(br 105
(k 7 15 0xcd27aa6826e9aa4e4ac892620cd224bb16251411249c9a8cd5a449d4d4b44b834495868a7a5a88128a2e4568b129416229c9994a4d45697e13149ca39430b94acd703a93515d12e2a45795a1c413c5494a958266a7a764aca289312e27656972334cf)
(br 102
(br 148
(k 8 21 0x165029a4a86d15eca89baea4c4935249f8274b32ea4fca78de13771c3b837b6253c498bf5544c545504254254810c64fc3b86911a2fc6594f26412a4c84f4b35042655d1594c4a48969a724c5d93e16528a3749893f11aae84d9455044dc4dc9e95d28a9f93e13e6594f1f42246596a26e9980b1ab652cb3146c089b5249882cd3114929e22436b02554535371813749e86e93a4984c49e93657827c9eab654c4f46928227a9b8af5d44f44f58132c9c8a482cc8117ead8511961129b8dd4b4c505993f18a254770cb4c4aa82cc658b51549c94f4ecd1)
(k 8 23 0x4c9960da09d32c9714a12e498e117d1722544fca4a8a989391125e85ea5a13a2d432c29411a2953f32c9d12618c9ca66224a916654c4f416649a624cc2ca1560da2da9624c259472de9b8af24e26e99828a626586e8598814c4449494b4708a68be9534b43693d504524605315541269892d2824cd5d18b27a4dc969334e4c508106514a578a4aaa112b28528ee2d42bc9515b14a4f82b6a2937504b28a5286286b59550bd4f53f1ba11e06f2f49728e27e9e84b8b20e6318448952043b89d89b27c6e8a3a629697618a1d44a9550659535d432c7927e9b865ac617a294ab0a50da224733445c4040a5aad8d62bc4cc5952d15f2daa295526c2de4a93317a6144c8ada8a5549b8bf4ed410408d60c92b24093605154156cb293d2669695914a2fd3b584514529650ee374448952eccf))
(k 1 0 0x0))))))
(br 112
(br 114
(k 8 26 0xc607f2541c4a124c18d635244f47902c8a49270722149524c3498227a544aeaf22a46197e27a524ab88515e50c508d52564ed392aa4cc11ea4852437304548a98f230c5089d15e49d3100b22d23c9426a9392ca55c5497e9a8ad03053d504bb07d1424d4998b32d25e82745fa622b44c49533403d986a996f2b45e9451563546088f1662852f02b4c32052d17f0af0bc97e4b5571ecb79530650f69784b8da304c509d1261865e49597e0762fc850c34c4608a118a2bc5e92d2e42cc0950d2a497e68c5c9822145d93b17a29d29)
(br 105
(k 8 25 0x9a9270891522922a4b29aa5389a8dd4f4147355352c43545696627a1424f4b114e16215a6a9791424f53514d173254b51ba9484b4891291aa1aa28533149294354a48b519aa886a92f17ca70ad14a9e8b318212612a6a8ad08b15c355292c52b07929209795a304b1aa61124aa7a27a2c6174890ea6e8b18dd12d29a25e9e95a25a51c5fa923246b04495a2fc5992d4acbd0d705293d1864085711e5685e92e3046e97625e25a514514712aa13b050a569ea5e214c19792a64ccaaa6e54416f5152f50455c96a6a256b094d12f4a4ad04494a1dc4bca929c25a5399a152598bf16514a2b4a49aa374cf)
(br 96
(k 8 36 0x6a89d4ac4b42fd3d0ca1260922044f8abac609aa98bb4b4c18a7ade092a39651271769e94310610a31856cb517659459583515490b1ab606e44ac20a4926968b513d504408d20b297ea4b320b211232af21792ec7918514115b28e58d2d17618c418b50caa49792644b55904b4b597e60cb79475249ba72629311ba2e45481062e4af2b616ca398a55c428a19766b80e2ad8a328634aae8bb03b25431883314988b91ba2bc6aa5230c093ab6a482f88124c3b8d50da4c4bf12d1f4076629621272fc952663744e9660584a0a664dc22543334504930958b258827a7a0498eea093d1625341dd2f12c274292c686f294bb26c254254770b7a7aa497e12a5c8c91ae6784bc9b141514bd)
(k 8 22 0x6a8ad8dd31499825c4a8a72fcbd1620528894bc62ab62f4988dd2ec2fc32ca4a665492b12f01dd2d20c5b0d61263d8978562f650d310ad2ac24c50583097af6a98b4813c9b5ed430671ac4b44bc96af6558c797b12d54c8351c10c6acc995726c1544bc792924c44b52b0ce2248309d04093696af61414ac29c26c7726e96896aea25a21926b781dd2d0ad2bcbb04ed3160c9589695954c50415aa0a564dc5ed311351695042bca94b5430971532922b2968af26c9894115360c326a984317e2145382d8c63d81b49693619c4b8af0f6a184b8af05b1625381dc890d2569069782b52f2ec6aaca25a1120ee224568af504b9a5e0a9a5e292db8ee0bb9369788e36ebf8dd5849883c97e4ac6aa666799a35c053a6a4a8772564b54713e2cc5796530c9e929))))
(br 107
(k 1 0 0x0)
(br 155
(k 1 0 0x0)
(br 105
(k 1 0 0x0)
(br 114
(br 97
(br 99
(k 2 2 0x418b3)
(k 8 17 0x57a863645985384c96616758c2cea1a9e17c4b4b394e0ae97320d2f13e59c5653f08355c6696629e60a522861065986f2e4d115328a2e45c462aae2449496119a5f81442a4489021fc5a95a1024c86318a1945c45649910e49c294911b231449c238351832a6988548d65f462902968cd02a5714cc4c94324e3146c86f23418c1448709118a50c07f5745116ab0ae20c621c81048a86be8ae89faa64cc524acac24e425d3513f314990989614fc938bf3649d14b13212e1ecc50872cc4e4a50c518c314d91a2a282446885150c23428a3c8af25aa189988d5e45a88329414e274a5054a7e2f8538a5264458d614552c27eae8a79169982e248a969789f89133426c389b29882a43991a0fe568dc8673342b85688d1325544a93a11a33420cad09505923420cad2a468a5e12211a548d90c291a3f841a7e3343c8ca59852d2f25a5149395503fa4e4bd7f14b53c1324694514a3454314b334974a4cb))
(br 101
(br 72
(k 8 24 0x2aa5a94f2f250425eac9794ecb69330af04ccbd25a548a749ca28bc8504d52aa53d4b2662d55913b5a5611791a414b2a618c4193311e9397d2d43688d2f225e49d4114e24e5f94f14b17e5ea9250829c19e55a4ea58af02c9792522cd591322da3c9532c2968cd2b452c54d412c65e45a849c3c97910c308cd04614ca4a662cc9492a0b22843c84ed412c6558ad13f0549aa9d9691661e46ca5a2d4a99552b61412b24b43083552d2d254c4694d5e45916a0ad11a534ac96a53c6907531a548791b24a54b13b2fd3104d96a3344a92d262a18c5)
(k 8 22 0xab4cc334a909919aa495518a29e2bc418cd0af2669d89316658cad9530fa988b997e15e4b5431411492e658ca99791525640fa6a94509754d411062cd2709716a31ca51271411364fcb514a2a5331410a9a5e4d53b15349ca7873266578578a7a82a185794f054caf52d272ac5041641c85289b1a44fd4f0c21e49c8a7152a59272b62da52d332869884184d9262bc2bd8304c95e99854a6250c599534b413b2d49312e1fc998a90e616a4d97e5082be9396a2fc989b208312654cb196a2aa5794f29250cd1))
(k 8 26 0xdd14314629a4ac24d291490a74c49986f2acab8cd2762849e97e2f46284d824c9b09b5a4548ab2fcaf9392aa4bccf3040468750bf5247d2566094314e2645093d37496804c55733cdd25a948a0a9233449952244a193d1420ab99e9494925a2444c8a14ad3317a59830433d2b15e24c9d9ba4bc09999e4bc938c1374b314e948ad18e33426cc51aa58822d311322f4958cd09e8c12acd52522cc6297212b5045493d2e654c399331164a412b26c4a899906509732d252c4593509594214255cc993d2ce4cc5049589f50cb094d12a4da5a1510854e45491a6d4d1895073284a525229d3b19a2cc5c89693949c25608350ca794b11e1272cd7314e9490a2864ad3b27a4d4dd0dd24ca49a219e09b2d4969a23146e97613d01d54916a509514ec116a09721392e4bd05c8fa95859a661426797e4bc538ad18a4a4529351a24c4d9)))
(k 1 0 0x0))))))))))))),
(br 118
(br 114
(k 6 21 0x1412965b9311822d49b80a89266c89b0e69d97e49c998af354598e119a17e648d118a1666f89c8a335c19424c6f17e638498b70892c654c9995b2961265293116631c224ad4bc266568ee12d4c4df0df2f4c3)
(br 111
(k 8 20 0x2dc2dcbf1552be558559294dc5089f3649d813e9c92f2cc5192d16a25a9493117e49c95a663a41a44b52f096a565944b8911dc9389f2ae2bc5093b2662f46a9c61560ab24431657c912ee51c9d8a528a9884c49f4ac3385952c13e9584391a2769384696a1274ac2a64f49f51c9d9569682f46b16a49c958508a511a2f427c959562d49507b12b54c5349f1e424e4ad550f258a6e1565f9960b494d2aaa494501549d1ed2d04d52d5244393325e2d49d92e2249b12f4f4c9028c32c9d07a11a2ac4b13e3241dcad17aaa8ca654ba84ec53c9d8a3a4e3d9220d42194d0be2cc0a21422963d8a94ac912660d44685f1662fd2f1c627c95059c3da4e4ac5192f11a25e598c91956504e8ce0ab136275552442ac95045a7e2acad13e27e648b315421c25e9882f8d628447a56276598c703549cb50b52763244a88b354c3)
(br 108
(br 115
(k 1 0 0x0)
(br 103
(k 5 12 0x972be15a2aa5f9962cc4c4ab0ad1aab488d09d97e354a109c97e49c999350e25a4408c12625a8dd)
(br 101
(k 8 18 0x13725caa95d1b4a3854c9f16e5bca394315d3113f0a8ab2384b88814dd290875049e8655550aa87b27c972c660c4c45988927e60d4709f504568914bc25474a56021c5915a4b9470c61ec3a93f4bc5b94125632874a4e036a7e51d312ea54427e98a964f4515390751312944486d4dc26e57c2f94716e9f9314ac59caca4e1434c49f96614a554c12ac2aa514752624f4959391aa2b41a912d2b0812ba3a8ad2acb504596e4bc56c4fc9d16a10e4babe2acbf)
(k 8 20 0x5543a47098e5149a84d8f227c9c9310ad374458a3098a965585592e2845a92703aa5e2be259272865046e84483a9ba25c9f0a09261c49595a2be262a1898a5e3982d90e13f2b49893927627c8b1412341944596227e15f4fd432d21b49895627a2bea18ab12b14322c10cab28213aaaa7e27e27e9588b4bc2856903aaaa4d5311712829c96e1314e4c48350b74bc2dc44aea4d82f2b889eaa212e2d456c8b09b2b643a92af85b93b11225c22c9393e1cc10249b320864da826a97e0af9422ba6a9772d651c9ea522dc1d44a89f2ac4b89ba5e2d4b3))))
(br 102
(br 113
(k 1 0 0x0)
(br 116
(k 7 18 0x1ec4383d92e2743b85ec1ed5b08a0a1184d518a255292bcb582bc254810d528448a5215e4f8204bf28c730972dc282ad8b729a4fc9da9625228c3d8d62b612e5f8a31292dc9306b0811c14a56124e1c44898e05fab61545187512a3d84a92e4d84e428d7114527ac08a2a8218421c4988111a508509220ea4ea52598c1)
(k 8 24 0x13b3544a4b71295042dc4b80a78be58c812e29693e1ec5b8a79294ec27a94985504509660b316e9493726c4f53513539cc105ba72a484e52924c58412ea08912862924d44a8915849da5a29a26a245614a4588d532412d26ca099258424d292b24e451a5614613928c890518c74e4a186d1cc14623473a721464cca196e3d89a9826883d81bc25ab993f2c2534d19831cd5b2d64ac9d80b63d8a628d532c612d55435c8927e58446a665b8448be0ce36828c5088d4b414228d4527c9d85195e314c115d0de498969292a60bd1bc96a7217aa685b88d16c2dc7b13b3045096612d3044d8302998f61391bca69662666096e2848f0a1354db)))
(br 96
(br 109
(k 7 15 0x16e534a294b11627c578b31520871b42c8a908d08d09121c3d11627d550f207311a4f94a0ea14a509570d45dc5548d0d1294b70438a296e5083d0b75943f8cb08d2bc4f84f8a308758c3a96516e2ca9d9160da3c85094a32a5a13b18ab785bc7527c198529551fc1dd5309ca6e2289689bb06358a59aa33cab)
(k 8 20 0x39c6585b929129384988a719609732c528d539c6389689c9ce438708cb1a235ab20969aa5587396316e358c51a20e67083846b31c67850ce70c658ca993b13e384cb07096e354638689ce33c39ccb0631c232c678861c23446592919e3985b8739a232c678c750c7952c1c23452d1ce31c67a6612d28231c6594b21c489661321b49b86594133c538b718a2bc2bca99293543d86791614133c968cb26c9989a9a22cd3d08704a53b21c9116a2b4958e738c07325d370cb3845092d16e29c6e8948e12cc374c71a21222d432ca138c38ce74bc2bc709570a7aaa075374374b74e452a5a1221ba9c9634c42841d52d4ac554c715a0b74b49f09f314658e327a3446a85355527a0d2a8613e1d55532c5b8a94e4ac8ad26a344718d539ca30629ba33ce9))
(k 7 28 0x328cb032d3f2ea5bc9995f1525f94d2d20994b465a726041469cada272a8941049a7232d3108b30cd112e38c0914bce323430cb512f37412632c9ca5e35cb31c225e2cccf05252b24c4aca49622bc0b55552b0b52a253d490a3a56a594532c4ad2912b4d4988264a5a56a184994f4bc2ca4994f2922bd5f2662fc708cf3a4c7))))))
(br 116
(br 112
(k 3 4 0x1763146e925)
(br 100
(k 8 28 0x3ac5347293115b2741421c426afa11a3694d4bc2352514a2b49b8bd1ba39c66aa21ca3ac234c718c14724a264cf1c624a9499a17ab58678bb4e4a785d96a544538669d64d81629295531c3353114e2f4948e71b632c4949b0c755ca5833c9b04198e4e8a72bc18e4bc8d14e39c6e8bd0aaa89450cd2ec5a85d8c73ac728728eb1313346e8a283b98e678e217a13a4c45694b31c4c4e51ba33c6350c1f49f8554c72644a4a093753c33cb18b127e51471866863a7e4ea4a256505690a78da334588e317aa88928928cf28e334c70fa9c8eb14e5b822c18cbd85354f1549d29211613aa78995e453cb514f13a46815e45a9e29e3784594e0c65a95a1595cca4a4a638d514d17a274e528214f2cc638bb1c666a4e0af3acc50578c488d2caa385aa7e4bc54c56c8d24e5e4116c3a5eb4856a9e638bb0fa2f535)
(br 98
(k 8 21 0x16e1513642dd291d65585996a31c296638a5a9e4c49995f2824dc6c99609894e30537296534db0a09ca31ce30a506b54f14a9a84695e1352345292b16297a62304234c71ca6982b69296d4c410232d255249c95d1ca2fa282408988c70ce34c9f8c1234505954f44c43ac6389895e2a64dd41494ab83389995e4fccb5345b4aa865a623a823c6d181053cab19c5789b13e10a379020f24f475093234b309315e9c8a78af32c14cc74a417c6393238ccd03b8b990e2ac94a6a4f49b8d9354334262a08578b716a9a9d64f433529374334e7)
(br 94
(k 7 24 0x29c5b84692e4dc6a85acd72569e89b0b72c29a95126236cd92664e45484c49293d3644f8e31aa32c6b956284364dd15e13e25c518af13a1c34d44cca0a5665c2cab89454f41ac1bc238632bd4f12b29e29c999522c622c25c3baf20ee388a714a2749b33c559310a73642acdd3ac1425b939394394548af1325f826c4b96e145504ad99e125274cb1250de558e309d19e7599a19e494e7)
(br 147
(k 8 21 0xbb2d4d90a532c256698b310a52c132658690fa4f4469290d31d4b514e6384d4c72b431cc10d303ad254aca98952749a85694e4a42f6bc850aba0ea958b693517329e312a5847ad613a13a9890a9e84592a3122ba5783e93e1a627d4f4ac9307d25653c53853a625898e18d4ac11a4f8eb1262dc4b88f2be2cd3d2861412742cca0a7a3ac3acac9410f625c7d1414fd25364d70a29255ccab93b26a0da2354938c0a5176499a64ac4f8b325238c6093d39c6d827ccb06987516e1b4a912e54d3306c94d2ba4c53d28a32ca9a5227427c4692912915ea498e1261d4698e72525d8638cb1d60cb31c9d2647199a3946e83422b5412ec1265d82ccd90dea096a1265794b11a4c42ecd30bb0999a6a88b327a4a5350cd284718db1ba35cd5)
(br 91
(k 8 25 0x5cc0d30d32a49b89b53c57897282678929964f4718db1b22b498a662fc4ccc71ca24a24c4949f09911a63863aa62749b84b8929ca15932cc74fc0cb2748d2a6564a08812764e4379372cc5045f99e06909b2049b9331414fca9a4a4c4be85d11a1d4aa9b21360a78c2a082b652c810eea4a4a5984953d3645742cc9332c394bf0929b29b8638209664e84d8b324a67a52668e7016c8b26e2945393a1342745d0a51f49a95728e234d70524678af494b099a35cdd0a787715e284cf0cf4f42a4bf28e4a49f8e31b632c6b8126598750fa6b8ad2ae51c469b228e638dd1ca39d2b)
(br 105
(k 8 23 0x23ccd1ce355332ba54ca90478a894924c998a28a697931a5457b2824ccaf14d594d51ce29a204cd04d1525f825e499aa459764ac22d3d14d1ae2b412a6b48d27626424ca68c12765a8a6b022b52f31c02faaa4a86d31c5383b95a2fc529371aa588588d7087354739b21572fcdb1ca1412564cc24d2f2344bc3a8ad53417e1574bd2b12525e298aba6e26e6091a04bab64bc4bd331373048d215351572821354dc5395a5348104945d10246892a6e588588a11492564cc4f5574d45754d08559453c958a717314521c53a5e9d8978959164994a334738a0842a661735049ba5655ca994f354cf)
(br 84
(k 7 19 0x9596a0a698e4999a29c5f8bb0c124a4dce31b211a29ca793726a504a392512a284db0b51c6558719ca157304a505297e6e8d71ce1ae29c4b85cd370cd2043a96714e32c598d71dc4bc9b01ed493ac9c95928220497a9e0570954d42754113e29a282a893323426a4689b13e528469411f4eb27231d2b031d4f2765649a92f534aa94110a0459d646959274408cd2846e8608b4aca2ecbf33c4acd5)
(br 77
(k 7 26 0x53c1069593313f16c772be11c539d625c948bb17e6792f28e2b428a9f8488bb4943a80574a49956c5984ca86678608a68bb2cc4c8a3a7e27a28e1024389756c228a39852f6bc8b6a5228e598b18ea2fccf5042ba5bd2553c50c9d8bf4cc2549d3342fce50a117625c998cb2d4718759b604fa4a668ad11a2c45294526a25c539b20e557c6c9aa13357c5794326a2cc758cf3740994bc4f99a38c53935196494948bf1aa4ace7)
(br 70
(k 8 23 0x6786ba6a759312f6998af012e4fcab9d61d6579811814cc3ad4f1ba39c42aa267a562d49485089da6a4cc4b9311562fc5a8b325238c6d8499ba6084c4d7053c9326226435ceb19e9a85aa5e4fd2b2aa2fcc70cb18e6c8cd07584f4eb22c4884e4eb2bca59334ac2ca36d2b1662fcc116a364668e314e0302c692653461d8b53cb5a565dc758524d72c4988b513233c668e317e63863a4aaf82fcc709918e4e94105f98e998a715519a29c738db1aa35cb52a24e432c639b219613e31ccd266928678a393526636c65a564bc638dd1b2334eb50c19e60863a7a1829882bd5d4a42fc6e93a1ae9b86b93f1c661c5746b8c71ba608990af2625386393a97863aa21823753902fccf3046d8d71964e4579514cc4bc6a96a12625263865a6638ccd0d716a31c6d8e7364262638cb1b6928678989ae14f12667a4a116638ad3ad6d)
(k 8 26 0x494eb09f304578991624bc5a8d91aa39c728e319631c66815e75a562cc9b8931c636c4f8a715a4c4948bb1aa2d49784fc499ae6c8e509d8932d4a38d91b62c4678e531c6e86397e39c19629c929d635c24a589b239c6a8e517e13a638408990cb31c5f8e71c61321d4cf0bb354cd1c54304b8428958e22ca4a8753ac5099e2d43acdb15a39c7192917e2ec6584ac550cf254368a112f0da5a8bf15a638d50a71d66e8294d71ce374d90958c1166264eb17629c718d915a2d46582d52f31c19e758b504f87b284488810ca294d90851d41d63645d254a684aceb1f431cad35c33cdd0c72fc738d518d35)))))))))))
(br 114
(br 106
(k 8 20 0x14114104f4b7284499b652d2526e26c968af16a1314ec9b94915e4cc969562825d8578b714209896e1f49b85292f2764dc45a7a508db49c5d82965094149cb3896a765acbc95326616d28227aa58a0a662ed2725a4ed310b08fa12632898a5a136b489ea822a5252ac13636c49a4a50ca88a492505049354c52d2f4c4538bb1b6938989252a4b538c2ac989472562ecdf0e33241164f89d8bd2a2534a392624a55899a5e1cc5049b04cc8b494a73840a1ab258cd116a5d9410fe4ec4f93124e11624ce11c636c36cab35c16227c4ac0b22823e96e9d847a4e57c930c104953b1d45e8a088b2a2524b1abe5b89f26c102304930e25a9b24c4a38c909d89f54c1242ba2d83755c398c112e0974ec7f18d49c5cc4ba8a06e23c3a87912e5a92658ce101fc7d36447931192418499760a68e60fe428df24e708af25a20c4ec54c5ba5657c2e63993b24a14d474c4648bb2acbf)
(br 111
(k 8 24 0x12d564c32524c4928a304c85aa5217cc3142494a6a661865f8a516212e5e92b1764dc27c619920bb3153b0c34bc17a6192b39c324959532522664d92724a20c5d8bd13e4ec979c213b0a522c4ed2b4e4979272924c4949251366e83244c89fa5a36896837afa21ca69121924f82ec5198953450cc927e5889fa7a1465a8dd16e494d1058c1cd5314649ce127e5f89714a56c3853314d2dc9294b26e2a21a44293d1494fc98861a4a2bca992b0b14dcaa9c62565d8a10bf39c9793b1ba5584a49792730cb3)
(br 96
(k 8 30 0x42824d772563493b4a410a24c9b5044eca3374aca4a2949e96e4bc4aca116a4dc20cd71d62ec14335ca78771b29e92915a2523e95f30c3646693125e4f84a42042ccbc932a096e624979652ac3744d89285b9564993d26e294bf0374534ab0ea28c5da82928eb2ca6282be2be3e986ae96f0da2849d94f25e534568bf18a718ab8594932ae948b71421521fc61a5e0d72a45d8770fe2ac5ba76364629b6132344529ce10a2ca3e8e70bb2b44bc5692930c252568e729aae8eb06c986598d701ad4d1ce9284d0928fa5c55d2dc186ae8a69ce35c5d15f2ca2da2824fa9213e739570a3b0627c7389e2c6214399473064cd2b0b712e27c24c7309f2ed532fce1)
(br 91
(br 146
(k 7 22 0x5f9864ac998e71ba29a25210a24c4f8b1122739660caaa24f4638cd02d22c3f9321445a57d0428b3264548ba2ae49cb78a90c21e54d0cd2c4dd01b4b339c1164bcb7aa24cc215270fe5a4639ba1ba588791d411e10a5384a53318e22c9b08b20cdd204d104597e28c969431424bc6e8e72765e8599412624b49d8988be39cdb02bc618da2b499ab65dc5993117e2f46d9c218a2f45f8db18e718eb)
(k 8 23 0x27e39c3c84ca5a334938bd27631c6c9310d1374628eb1291ce6d86e94b18631c6d9c61b67081b44ad2d296374a28518b34fc34459a4e4ece72623345e93307f38c252668a536c628c71d63854d0a589b1564ecdd14136c758e11ce04fd2d4a4296948a32a25053d2b65349d854a56294e7266688d90629062cc16ce31c239cc31332764aca68a519a374bf55c3144b92913f39c7084fd3d24e166ac92b29a1ce528b13445584586c9865f8dd1d69c863814b3746b2f44195b1b6718504db33439cc31563ac0fe2d8274c30fe599311165ec5193328a4ac3694d14a3ace108549c4c44c496986534718ab1d6628d912d1292cc4792b3452f))
(br 86
(k 7 15 0x7089f9a233426cdb1ba38c6c89497a3ac29a688db1ba638c30c319a7384c4bb12d1ae718c71d636c7389b8d117a31ca38830893846d8e71d661a860b89467192b15639c5d8c71d6252618d90c334470a4a146374718d718e49c22c17a449c24cc294db1ce31cc31d628630c5892929e494718c71ba36cbb0bb0a530c1bcc716a374759a23652f)
(br 81
(br 146
(k 6 18 0x282628811264a45882a4a89ba5e92b2722ec638d918634475829c264b31892c4d12762ac5d8bf10230ce7042912112628af0c325c988b31d65345f9c21422867384fcbd1b21553b0e75444187f152314314e12522acdb)
(k 8 27 0x988be10a4489718a5349d8a13846d88f26e14a688bd15e1b67392b1663ac31410a62aaa57c9493725a7185098e36418ea892b37414a709ae0bb3849f94115e08939cd10d117697864a6213130cc5094992598bd256141314574c312d2f4db04c976718d90e312d22c5789b2824ac988d93747589686189b9a229414cb129a1f5292625046292f17a38c508dd25636c7098e1763ac409471624f49693b2564a43843f1b62ba4f88f15e1fcd750c5f85f8e1166504628709764cc9781514b59b16661c9b85d93a648833445e8d90e11411322ad3f26e27e5f84b9921c2988384994bc26c8914a2f4c307128231cdd1370c350c9d92b35c3744dc4096d13a4cc9d93f29a688a51564bc324bf17630ce707393b286a08832564bc1127392f29a3185e8fe112548ab18a384949b63ad39))
(br 76
(k 8 27 0x26e4a412613d5043489d2e210aac9292ccd139c3793f1762d4508ab12e12e628c719a0ab9ce689332a2314dd17a3ac1baab84298624c49d491762bc5c4bd1b631ce3027d2d30ce10c31663241866389e9760a630c833445e84b4d113e2944d92517a2ac93a520af0b48ba14cb3344708ab1762f4619ce1864a49d8e118a6d8dd1d61c21b64ad430fe6ba7215e143276a098e3149992d27236c2f4e712d2ec938cd1371c66b8eb0529ae7086b8599c231c759a20c526e418b51561266b8e712d02ea5a4b82fac209d25d6d16124a44896966708bd0b336c638eb30d2f)
(k 7 20 0x6f0bb13e688ab2663646684994a2f4628c71ce18a2c4948bd1ce384db1d615718a51c57d2d17624c9d92f15e31c6e9c6344588578a710e1b46e8811562ec618cd39c2ec3f8a7156286628a08e726c3a8a909b4a4db0c727626c3c89717e36cbd0d90a1314578ab12e126688dd03a8b1344558d92cc5d8c717e3ac8f12d18a2bc5e94d042a7e6d8e72623ac5f8b338525))))))))
(br 112
(br 117
(k 7 27 0xf230497a5a16310696946458a794725620c6d28a27216e3f8af182598950a595e15e1b4a59672dc9f8aaa5e92828c5ba5a5398a1825a89f15a4cc988dd17a37c25e5e9962ec6c89798609b59c4d48926212d4ec13eaca6a4cc449311e44dc1129293713a4b53b5d42e2b3a562825d8a3962678c9)
(br 100
(k 5 15 0x16e15f4d49d8b72b69989b1164e85e88927e538bb08534432ccf37c053a762147b37cb5)
(br 108
(k 8 30 0x1829b93e4d427c6b99626c5987f26611a9789311e5549593125221c558469761825a860a4e12e27cc302098a35ca715a15653cb395f0ab51cdf0439be1351622b42b52f37c4bcb3282558c513e5e812915d4bc9bada658b31062f44bcad13624c9d927282a28b39864acd51b639c4c450d352561aa9d8e70a384396356499849ace1425882b23c9492766356d2564f9aa1632561c4439aa5954313a55451ca19964d41aa4d44e9552c6a38a72b421cdf1ce0f612a4d4ad2b24ad3f4a428e2ba59458a6612a9f8a74a42b48529e1d4b88595311aa958bb86a93e1d4b4971524525550ac90aa28429762b29aa5e36ccf)
(br 96
(k 7 20 0x4ac2564992718637d290d71be4e86fa7e1be5984f8af19625c6a8dd24a524a892928a39cc500e2498630fe468e73143e84b84f9262bc7388f4b4b694d04b8af314529330fa5352509f2fc568dd1be18a1bcd72ec22c928793064c4a484f98f15e22ce28935044a8b703192e2b49b8b71ae30d2f08b1ae2dd4704d093224a392f1474ccbf14114f2fc50499a8ea899e1251aa5b8bf0bf1590d631a5f92f0c64ad2d2d22ece712730ce3)
(br 111
(br 103
(k 7 16 0xd54a420d3524a0d50a727c4393f4a4b895504fa6e214a3a5a49433ab226e3584cc832b411a1a4b8a8e04faeea396f2b66b4173595475641ce4e8a494a234b2ae29693108b13329492a5204f4b451d292b52f0a9a6e4c44b4ab8578a54dd2f02bc814bc9ba665d84d44bcaf49495)
(k 8 22 0x5591227c4382c69ba522549d1470ce9d939051c2dc9892f54cbd12a574891464d4a197e026a4fa9628c9d03c93a5989517a65a6617a0672248b12a4cd2b0bd49c1534c4bd49449c5f9aa00964d52b2ac5b9165f85f9432a44ac549291369984c9460a92fc948b4a8e2b52710617a9288113e2cc9f94e17e051c5e90a1e93316e5f82bc4584c43d51cbf26a1ec4d8b727249c9514a9584b1352565682f5314949f8b312927cb101bc8b26a49c9997e2cc7397613151ca497110628e9c8ad2ae2ec4f8a3a5628e2560bea392a0831948912f2563d84a87b55c2553f0bb2146a83d96a4384c4aa90e2b4a393f5dc2ca0da9690e56c9f93b2664bc5dace147534ad85da920da9c8c99614c4ac8d516509f17e28d4713a2ec418328810a24b4391390af4c496855ae62ec224831bd9949cd1))
(k 1 0 0x0))))))
(br 117
(br 110
(k 7 17 0x16e618c10d10d127c6284c49293e4dc959474d449cab05d272a089b92724a2826392b4bc8d06b25e296959252941d4a314b25e31c990c5256364b113903faba5195926a1c452cb592b16b26629cad13921412f1060c95aa18b295918a4d56307f162598564a31c4aba5a1462fa978574a35949a9574c41a69792d0854e44bd351624c97a16e314cd)
(br 100
(k 7 24 0xb706992e6286397a2649688f0b712e658af0495492b24e4c529a5bc588632ca02b88f2bc5c4b72ae62aa24cc9e87b0ee31c4f8bb37c306978af1432f44cc59c9eaca4e44f8bb2ea31c5a9be6884e84a98a13a34c629c616e11e6292618a2b4b12866b8cd0bd04597a638cd1ae6d84e497a5a25a5885049e95e6d92517a314e7)
(br 94
(br 111
(k 5 14 0x15925618a565390c5272a3868a5e15e9a848a62146718a718e32c344cf1352ac4e4e7)
(br 101
(k 7 15 0x27a11a04e88e518b357c554a792b01f56b52d3d14b2a2a293f1352a24fc5054b19d470930650a9166aa8aea8a2553d13a4b84bc972640f29e93f1366684cc59a6a9393e13525c95820ace49c25c9b33c12e4583893227cc7)
(k 8 28 0xca4d4af09102e29b8b34d49c9592965454336c6993b2625144dcc527a38c6c8cd28c07910a286aa931165194d11a6364a293b2bcad02cc5593d28c9a8d919a9c8ad25c5ac4d92727c6386d93533c2b4688a718a1395045684e4911a65644e8a1a764c94726a2ac539b633ce702cd3910a65c9f9372bc28c5689303449b95e9a857a726d8ab4b4a293d26225a698d919a1324f8e312e0a534cc519e31d5704dcaf0e714b50cab81a2a3a869693134620ca32666d812a5c43a9a25544195e4cca295a15e558b38af0de19c4c92d34c15a4dd7b26a4ac9984731c15e06a688d34b4a293d1564289c93125a31c9588325c1714b49a95e4f8518af29631ce31b213734c719353152f)))
(br 109
(k 7 22 0x14d26e4b4a39592342ed2b1360b74dca39411365299e4fc978af13a2c42dcad14e16224aa08cf12f2dccd023452a5692a6a0b73049c89fa8626429e9d94b2863787d14e50451c11a9f92d5b42dd972965040cd3b31230ea1a4a2ca234598992861f45382ccb7494a99414dc2dd3126a57cd712539c2b4c7)
(br 115
(k 7 14 0x9a94e0a7304a19a24b45d8c5095294334cf16230c31449ccf37c4bcd309912b1d49394d25e13a9e81064f8634ac9e92f2c44cc6d09913a3b82bea89624d44893924a51c2564986b09d2c5332cc12a2753314649ca909516267850cba96326633d472eccb)
(br 104
(k 4 9 0x1be334ab046a6a06fa5a46ab2264cf26e29433cc3)
(br 113
(k 6 20 0x17d0b524a2fa9589749c528a730ca389f1762b45793725e0b895f37c9f16e658d318a13b0528c54ac9313e9284fa5e2c4558af96e6b85b89917627cc7)
(br 107
(br 103
(k 7 13 0xc51cc25c558c620c498c19532e6938939124582e23da9e05bacaa7aae1353045b87d4f4950d918232c9f0ada6a51c2729a8f62a629c47a4e2c66084999614732d5f0c13152b04b8a51565cc5b8a6939196498558e6196418958c154c8b14c4944988325658c4ac4ac6ca4a61c51c95ae6256a7a6a182628a38c154c77)
(k 8 21 0x60ab65248b0d1a9229a9a856c93173595370a113c2c8968a5142174498c61464bc952dc49c28d3926a11a979560c18eea58a326e18c968b195b11625e5185192a18d970a353c284668a791e26a22c4a9792de2bca3845a9e519561820ee5193f12612f28c2089526ead89dade52a4a15e5898a24a4f82ca93a4a4d4a493b26e5989a84693b05956b25a5399b25e2ca4e58309d4d527494589532924c53d05296515a2652516250c98976062a9e929272ae50c4f4125115612b2524615411124f4a19272742683d99a5b88d1626c8c706598e0a0abe3f97612524cd90519623649293e1622ec9909c8c12943b8c73152b))
(k 8 24 0x19634c2e2ad88513653ca087502cc479432dca993a1d45793b1b24cccb18e18e4c8ab1a637d2525624a52813a9e9472761a4428ba27a358791270d21671a454434a8e15d2b16e0a3a5625626c4947b2669386f32c32d6516e3a84d52512b1f49f01dc9a88a26c49c4b8a6256378df32ca7937174a992a2940b5254cb0f21dc37c9b26a29c9b94f27a15d32c9c94318654c9aa56ac89a9592345649e8c509e1ac5a8bb94aa684e465ab24f541017a4e2dc4b89d2646699e1332e69c85744cc9a8fe95895a4e26c1d4c71272dc469962946189595a34c2ce0c6a39961864786596613e9e8c713629ca193737c6696206393d4946c8bb15e2d49599637c05b31c9699637c4d9372c52f)))))))))
(br 115
(br 102
(k 8 22 0x2c413213e2b54126ccf12a2f45049a8bd2ac33c831414ccb08648cf09927a24ea389d1622a49b18a20c99a9212a5195913d2ec13e9c8d530426c9f8ad82dd432cea0a5a1321461462f45bad2448dd49428cab1826884ed4d2e24949696725e19ea9867a7a254a49471262ec53d350c14cc24ca914e344d303d89d15613a49c4702863aa5e53c4e92649c958ab3161644795299827459d3325c3396f25653c4cc49ab61b45dcc13140751ec4c81e47b534932544d44e94951c4d44f4c134428631495a7e304bb04993e20468962658e3)
(br 111
(k 7 23 0xca92904fa8e28e26443ace28e2c896a52999762cc4d889040895962256a29665acac8a527a4b4c527649c928a3272374678bf0bd04e97a9585e8fe5241029598a17a4bca3a664ec5d8cf30c16658c9127251c5d8a48c527e2ed332a62aa53c9b8a3266c98a5ace176a883f89f93a4f45da56658a18cf27651c94897aa6106518870892542969c967146254b892525a554b327a5245d8a3a6a29cd3)
(br 96
(k 8 16 0xa91fc6449f0534d4cb15e2ad3309530c0a52547f19624a388a90de30cbb0bb25e698699472a24f49f8ab2562eca705fb162b652d4908e4dc62ccb0ab14e32c2a24e53712d5c46589e1961d8968c654c8f12d1394d44b49c97e14665a8611e29a4f4518c093e538274a898b276278a92fc2545f87f15128d591a630265ace6889e8408bb25e23ccb25a6281bc3f857cb2aaa2e9a630c4e8284a698657451a7e2be9692f18a2bc5f8ad38c3445f9391464acdd)
(br 149
(k 1 0 0x0)
(br 105
(br 94
(k 7 15 0xa396928aa192f2f618c3545a48928a4f54b1692f69d84896606726c9d8ab0ab52c1e4548a589b184ad04d9124bc254ab0d64881acb712f354504ad1d49e86a946a98488b7aba12e4d84a54b27224a9d91228c3dace147192929393445342b628d3b0e692859ade2a44eca18928e62a4b7a524cc2baad9331775ec0f41855b0912ac284a32cd3936c514cf)
(br 147
(k 6 15 0x244b0a4a3245b8a494727a5484795527a9a832c9ca6a1c64a92f4a451c25a534a595554c2248d27a11a9aa52574b308f16626e14659a7a24451d4b192296325713442bcbb056aa6678db)
(k 8 22 0x2962960da9a95d2ae5c5252922ec29e57c3256713926aad9a227a6da521c6a0859aa60d5296a684a83448d292a68e31764e494a4a1534a45789508d52d6d2821353555d1570d15353d0db4b5470b327229a11a599672ba4b451c6d0d157c2cc592f2285254ec4d4ae804d534308bb4a4d51462dc469b64e436a574bb4b49293d1c64ed4305797656c9e8e30a592d51c9c955345370db2a611a5b42ecd51291b637a9e2721bca1a7a1352926a9254b454c534969a25248f0659a23f847939068a9a4296d25a50c344a3196af84a8bb2c65545f125192264a18a38b30c79764a8811926a95e998549294bc2a4ad03b0a14ec9b9512b64f44ec4e420423d3b4bc9e8bb0ec3544f04f4dd6731e2823547715b18c354b32ae54ccf)))
(k 1 0 0x0))))))
(br 111
(br 93
(k 7 30 0xa50a55c4b499d2ee60c9f27654cb98690f656cc90c549c9a8bf28e4bc5593113102fd3108321c4687725e55c952ca2b49e93510a96855a9634c4f8b5044a76264c93449b8276be86b102594b88870f62949a992928c319e4a47189b81249597334caf1295242acbf038ca58d351c5592b5e4c896118a4f44d48126233c51c4ccb2ab2324d14b42f62d53115f23494896a9e49c9b8bf192348ac9866a8dd)
(br 100
(br 101
(k 7 17 0x2a213a2bc1ec6d14a26c9399e19e43833c9d2a219e26ea28871511aca4a662d626ea88b58974cc4d8cf3149f09e96f31553030ea4a7a30a9998a4482663d92718a4f889062a7e4d46d2c4314093af259c1bcc565c9f5342753f4ac314bd17726e524958bd13325a12e458bd3153b0c530c4fcd1)
(k 8 26 0x9c84ed2b1334bca689d0294a31a414614528c9e91219c690da2d4a6897122a489f8a6a92578a13149f06a9332c47714e4d42565889c89e89e8a352426d2d095b5a4291215e4b82b6518d25298a29c9a91631c4fc2744bc8915a4f49913f13d26a4c8d625aa18af8b4b0e264b88c610a6e8a193f2ae2dc999351169d84e88912b2f253c99899ace4d44b40de51abe978d6296302af863276a1828c6b12d4fd71524264bc82d52d15a28d4309b5cc2e2a1a969c8329351f4d112b0a1014c97204850d227c6e98a31cc30d534c2e2689670a74fcac9530c62b65b8a51125349a86f10621c9d8c52f41ec272b8831466902a48d126ccf))
(br 98
(k 8 21 0x2561626e8d517a2520d60dd2649b09728433c6e8d2a18408f64ec12e20c990992449c9661660772cc6e9225884f9aa0f65e8a682c65947b4a45ea9649c9d89530614d4a52f0672c42dc514990972c4be8bd2cc244589ba9598625a14212e1ac8107a24433c4b8690d6418790971221384b92b28a2585896e6193722c2642dd2b1aa2f4a305f1364dc5e89b95e256d78514d56842bd9312b14a5acb309c97abb8c31ba27a679a617a252618d51ba6c852cbb89993b15927d7114b5145355527210e29641a4e6192b26e2944dcb117a34ccb)
(br 106
(k 7 17 0x2cca59471a64ec2c44acab3444f4e302ce4f84fab243843ac61164a9c61e4c31b20ab27c5780f266a564cc9396633c33c8704ecb3334b511626c4cd2d1c610a3345e8588cd51c679a61b238cac84b30d290969621430d24589115e688bd15f4a44d8d31b230cbf)
(br 110
(k 7 20 0x4f89593b2c4988e315109f24e9e9310419c6928d310a24e4ac9d822555494494525354c4b7071943544349312c4d10ab8d20fe22d271221331a52b1a62bc589392522145092d166558a198e26a6c8a695933c2921a49d102095842acaa58d6718cf1b21221a4b130c364a5)
(br 104
(k 8 19 0x136554794c4b115b06752d0fe4d4cb13529c2c496a869895625a4c84096a0f6468929a612d26a32c2540271964492aa38a72ac29d4f0b10d21f465abe2aa2924a96e988cd16a234bf03da5a4c4658830b1534b2811a41a5a26453925162558588ab4d423411aaa9564d4af925020c8724e5592a26212cb10c7274bf0534224950952c49293514e2b52d2ac5b93e26a234b5053a6256c42965098aaa1f45f8951311acb111a69a560950aca4a29c9391a4c44185aa569684f88752c2564c4359674b44b41a44d52d2b29395a0bc2b43d09aa564f89109690e564488b55544b44394e5582ac9889b0e62145189f4b4a796e043ae22c4af8ab4acd31327184c44c5252ac4ed4326a024a98956b899525e5ac51d7d2ca4d4ad0b29683181ed5504b4c45b9a5194b28a3a4a4d4bf1750be8894c5252d2122a696534cbd0468b5286ac95126253ccf)
(k 8 25 0x2cc719452c4cb0de54ca388725e2fc4c92516e1420b11122fccb25250c968a7058d312fca993b0cb19c4b89a94e2a6949394ac4accd2ac1345f8a314526624e20d2b2ca31c9d07f4ec25648947276588998964a45694330c52c4c46593b2865583f8830be2c4c326a28c87153156698262a385a54709d1942aca552c51c52a5a5f8a12ee5ac29656458aca284ca8bf30c32d370a14ec639c60e30e35445287104a8a3a567196b26a58852a524c4bf0589c6968a112e29c554718a592d21c4b8a72ac9c8c72662626193b1669782541c60961949691253d2b13a495312fc948cd0bf4cc698511022849c9352762ccb72f430c294d319667849442ab25f44c45d0ab4d419c59d2b2ee554a995f17e6584a8b12a657ca58f612e4f8a50aa97a0970f25e92217a468690822c4b709711a679371424ecd9)))))))
(br 108
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 113
(br 105
(k 8 23 0x6098a5349692514e0cb314a68b724a4b46f0b707f25451cba8ab16e3245bd531062ec870c90fe2ec3f0324875bc5389316e2785f354494d70c931c304658254911926a8628be0c928e6aa4a12d1aa5294e16e6b8b50d731d5f0b394b12a24e499570bb4b42ec2548525cd514e4f435442a4a2d4638929aea7863826a6e5f8a5852cb686f354ab94914610e9293316e1f54706ba4a4a892a7a28e9b8bf18e12293892a564ec5a95e052c752ba59d554a49389117e07128c4b860c4285d16a224a32645c4aa9562dc5fa4a354dd)
(k 8 22 0x6d89f1262f54d051a864b8a104f9464c82ea4f88713a49ca105e8a790e4e9890e20de4288d0358de569925b8a696a19213a9d8832e61465e87d04e9922dc52942142938c507d2343d85e8a70c93443788d24e5689d96a06121c5d92715a36c994bc2d410a9f99224e3b85697a13f32493aea9282445d9422b4cb0cb1321b45a97e6382fcc72bc2b415a3596e36c4b8a317e4dc6b96d27649c31cb5196354958bb4b424a9b84a4629062445096e2749a92f15a2d4538af0b314e10e10e509292442542f2969410fa4d4a12962da30d6720c5d8db16a6a85689b84dcad21c4892e14a508b51b663811a52a6e32c3892515514a6d8b72fcc1))
(k 1 0 0x0)))))))))))),
(br 117
(br 109
(br 78
(k 6 12 0x8f1ba3b44c828cbd50c25e3346e8555554d0bf3a44bc5ea6a1da568748749926f89b93f15237c7394f14a4bc748cd4943b4b7)
(br 87
(k 5 13 0x919250e91a24ec929be26e678e7053943252968e904a9d29a8979a25544e4379665e82549935c768dd)
(br 150
(k 6 16 0x17218e25667a4a28c978c91be14e688b71d236431c738df17e5685080ce1fd2328624651a7236428d4929c28d291353a46392f2f4768dd)
(k 8 30 0x1723b8ababa5246c8e71ba2ae5e8498ed1625247393b0a32f42e473a4a25e748dd52c264768bd0e71ba3b45f95a1625b85e8dd3a5330dd09515a374768d724c5b9252761d2344768ee39d45049137524345571252b42c4e70991a21394d4a72f439d450a515a2926f8e712f2f43d12f1ae39c5e8fa25e2f4739b212f31c344568931426f8b712b39c678d70e71d25e82fa5397a3a4928ad14115a48ce716e35c97a721252dccd154768dd5d44ac4ac97a4a0de5f8648d1276284df18e2ae6b8e71da375630ad1d20874d4528c71ce5e82b49a97a3a42fc4a992188928cf17e39cd90cf1be6884a8364cf4949992b18e3244952f17e1d26f820d3525e1dc748cf2f4738d71541323a535166534a288d1922b49e89711e27c5b92525e37c688649722fc678e71ae338ed1ba3355104ece92fc46815aa197a738cd0cd2dc6e8ed0a519a6ba7e1d2494668ad14e15a334b718e19a6b8e71ba3b479))))
(br 115
(br 102
(k 6 12 0x6a9232541aa538cb27c28cad9832864c47709f24a1dd750d50cb1aa264a993e2b61dd3f09560c2549daf233c62a56272354bd)
(k 8 30 0x29e2d4cb13d28e244a58164cb254b389d37c2cc4ea820de2d46f87910e548a7a4629c32d2513219667851cdf28452a56009e4a8712d44689193e11a5989e9510772d4a94accb0cb4e45b9352624b4255251422953f04a9be9d831ca18df04a96a37d514acad0df12b2d53703f99627c3887b32609f32d892ae53431cb30b12749c84f9be0599626589f10e5484394e494918a114a0a94acad4cc0df5657319e4d43c93d2821be519392525e86f8cb037857cb337c16628a66264cb04687532c568df0d6a68658b350433d234ac57c3a9552a437d372762562cc9a96f494969721626184ac872ce2343c9593145f8658c524a2ccd709f12618a999311292cc9689909f16713d27ca592613f16727c4c92a13eb6a6627e3b88313504a93e4fc891362524c96692853899262549430588a94d49e837d590b34d52913d5744f54b2f4d5))
(br 107
(br 106
(k 4 8 0x4fc5252504c96626c63a563145b943)
(br 149
(k 7 21 0x145024cb90fa29c4d95a09526451a461bca50928a32944d88d364438b5048c7b15e28c598870de4c8ad09912916a9188727a4689313d25e4d85ab2a27a1664d86592a0cb0954bc518fa129254992355d0a392a13228e254cb5742646f1fc2d42d4cb09526535093504b1125196678a592d272628ed)
(k 8 28 0x24a6f93f1532b49686fa6a24c1e4a395b1723649a8ee4a41351945a93b2829281d8134b18590b528c6c8ee9288914e0da9b98a2b426c24a1dc3d83b89a498893141b29287711231824cc54d49484e493112989730e628c812dc4c41ec7709296d0b24986315ab188304ea4a1e4a30ad25e4946d2ac08937c5189c88914626e4d96e0b70d2365251dc24c51956629292542dc4a86c94a2849485295a2e4e31660a112a9b8b515a2e4599471564bc9893205b8cd29a1f4a98bf3652550c588c727a3b451ccf0cb08d068cc50f63344511a5b8329322ac1dd3525e33d250cb5cc2b4e30cf05b8ee62a6224a1b22844e87d18a2646d06d1643d88f25e2b53704fc4d8d92dd2527a11e678b125e28c6584dc9da4a564ad0929392dca98ad2ae28c97a62264494e32042c54309aa4a27624a4bca38ee284b5196264294d914e11e0af234b71c62729b98a2b49512f31d23)))
(br 103
(k 8 20 0x1251b25f82d4b717e5dc9584a9350f2564a08a08a926a5a814d2b2c42fd330a8a566ca8e65891a6e1466885792d28e3446595b2ce4ccdf013e6f92a28c37ca51362d46c8a148c48d3d2562c54f13328227c61ca3a7a4ac4d8971a232ab397a0439522e49b13a2244794727a2c4294a11962fce10951462dc9c8b933427427458996266a784c831935254688cb0d12821bc9b2f450c5894a17a26a5c85e9a22c5370919322e4254b11a24784dca52fc2f45f99a748ed)
(br 95
(k 6 21 0x5dcb113227c548c712e97810e4a941192aa8a115a38c92a8e658ab26e196324559be3646686f9c214737c5a89f27e688ed0d119a748dd)
(br 150
(br 116
(k 5 18 0x2f426c4d5ab2fe4c94113518e1d4a88b325253827c4a94e2cd493545b899a7e48c928c32a6364658dd)
(br 104
(k 8 19 0x37cb38952524d44c95513e4f4a18b326e2b40ad254b29356544bc9f14b29c208691654c42723e86928c2b54319526a1a4649be13e4897a2866186498e10e4a42acc90f212aa884884994b21c1e459cac90e30c350aaa523149507914b21c6183ebf82feb390e28664b8218e0ee438a76ac0d41749511e2444994715106a4384394707d950554950f2ac98317a2b4c88892f252c648c2356077254af112264ca97f0fe31c6f83994e26e26eb994b21c4b04ed3f21c3f843ab229c1fc951be468418498aa906264af0b1aba478c328e05962c4195a15663a5e6a8ed)
(k 8 26 0xb927c4f48732c4c8812824d45992515a2aa638a527e4dc095962719965249289d27e4c452a463842b44982dcaf27e438929020352dd4b0a796e20c5905690e1f83587912658c9f8af14c52c5b854cb74bc6705b90216e978e205b83b90e2743387154c41a5e4fc630870f203baa65ba5e3689787f28c14e9c96624a6f8ab12a31cc50df0df4bc3d8a315a50c9c8b30f22647197a1512b648cb287514a584aa92527a1dcdf27e31c5e89525212537cb9324768658a713528e4f44f4cb2764a92f18617932c63a4a4c44bc5995a2b6332166b88c92a2254148a589514c59533059584790df03f2cc998c922452c6496112a1e4978d216d25455499a5e948b093530cc53546c8dd)))
(br 87
(br 118
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 111
(br 174
(k 4 9 0x4bc6a85e9a232c7089596230c648e9)
(br 156
(br 116
(k 1 0 0x0)
(br 72
(k 6 11 0x24a28e658c31aa192628344c9196384718c31aa2cc550cb1923545e8b304b2b2628648d11aa2f4598ac98aab8b61a238c708b1186354314bc97a2cc4f)
(k 8 19 0x1352ced58b38e321c4a868ab217a324658b91c230c6aac611a2546aa7a1889e8c9131344618d50bd1a21a2649351863559f0cb1863246ab32514d89a531aea8324688cb186355510bd1c651c948c55a438cad947252315a50c52ce564708c31aa0d1324658c31aabdb9e0d1324658c31aa0bd324618d51a2de8648c31aa345a506899232c618d526acfac61a23553d0bd19630c6a85593134417a648cb1863557b0c44f04399658817a648c31aa17a3549a9a21885e93d1963246a8c36ac172648e314732c618d512f27a688324658c31aa1243176c1a23246a8c36adcf0648a399630c6a93512326268ac6de81328a694c681a5bc430c51a22dc708c31aa2f4314688b71c230c6a8bd06428e659622d8648d11562dc9e8b1196384718b318635455)))
(k 5 19 0x628bd16e2c44a8a114e2b49e9311c238c618e91663549a8254e328a3846499617a4c4d1)))
(k 8 19 0x13a7098a324748e31a232c28a126408b32622a4a69c2254364e31d2344ad1292f424a56a7a13b554b294515650ca789926e1869a830d5118a264a2a5e292a0859859a6a1926289f95d2924d495aa2988aa9a226a2a29889fa5e4f44f8b32824ad4d13f2a25ac554cb14e17a5344bd5526a6289a9d20ac9312864aaa268a5225e2f4a293518a5349e8d152c4fc95832d552f259c9888f2a4598a292f27e9484fc2a427d4752c949662ac5b92f1869a89b064a960fc2594f25e4dc0f25946c92958c4a4b318c364970f62ac6198a0b352ca7494d5))))
(br 78
(k 8 24 0x29c688e91c230c718c90978952dc7098a12b07d52c598e927ca783f16e5349b832d354945453102f02f18aa88d117a2964fa5e26a4ac5f095095344a69591d22c5290598cb27c2f8618e929c27d7f31e1514d453a9e5bc1a22f8a716627d5f55c1a2a4834a7624a3449323c1a49789308f344a78cb17a4ad3301f4cb27c948438c51664a5310aca624a4a71291965b8438bd13e2dc94ada2aa4a462aca27a4ac8f0bd09db36948cb12f315351372525049593514e27c34477276a684f8b711e26c4c4659522cc538598cb4a462a4a9f9aa12a2f46894d0e32562f44a8d11d45295518a1a232c5c8e34d41026289526a264528ab1724ac5984f9d230d250b30ee16e658bd354cd13d1c624a648cb12919230c718e10bd32c7484accb25459aa227a9a8629aa17a688618958c93144a8b31a24d44d4d517a2563245e93b32d4b0bd1863546889498a3a53337c6e8ed)
(br 159
(k 8 34 0x12300fe389a548c9a9961ccb18832e64cc598ab29c708c94f4719311d2364bd1862940f26595a23ca692f13925e534c51230c9364528ab25630c4bc6c8c927a264619c62cc5c93713e3a470a4a11e1c6314688ad1d22b87192914524a748c52864d4658ee1c24384f95b06198a9b892a6a50c27ccb2dc2f6948cb16221c19626c449d22b4989372dc688c918638d3d00a63b98a255251724ac5989f0cb2f4618d11c65399a2aa5749b868a6a5245452b2822f466868ada25eb285052f18aa284bc2d55f32cb295928e23c7494d14e4d53d13b26a4bc2cc9329226a27cbd2569884ecd11352a24a89899a2c4978b713626627a3e99626a74858c95315290549261b29784d96e2ac618624b308951ca58b72b69d8a7077166948a3854aaa29c5b8592f22cccb14b315253546e8ed)
(br 168
(br 118
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 111
(br 42
(k 6 23 0x5c95529256471895a7a658ad14a4a4978ab26e4c45b92518626e5241dcbd16630cc509929217a98959344314689aa384272688c5196648e9)
(br 51
(k 8 19 0xe31724dc979251662945685b98a2f42f4d11c23a4648a49aa17232c628c31c227a6a86899219238c618d52c448c658b71c618a5e8e11921aa2f4d167c2f46a8c31c63846486498a192384688cb21d870e31672f46389598635430cc50d1325630e117a354628c91a29986585b98a2f4688c91aaa58e90c448c2acd117a2dc718cb1c20c732c718bd25e4a4569621a2648e912418a5e85c9861666a8b11d23242f4cb1842dc718d51c21566886299212a38cbd1963a432c508e92c4b5)
(k 8 21 0x658d51863145e8648d118a3547098eb49d50d11aa21c978e117a13e64b02192588658d51863445eade196324688bd18635462b561aa344648cb17ae78e90c91aa3445e8c51961c23246a8c318a32dab1d23996330e1253145e8d50bd344344c914732c3d0a31923a430cc51aa192688bd0bd32cb50648c33146a9350c913548cd10719862f4494c51aa4d42f4d175424a628d5192344344bd13c4accb18448c5e8ad14a2dc979291c6494618e11aa2cc6285e8b9131344628c324a2dc2f4e31c23247f16a17a2e42545298a30c948e31c23549a85e9a23084d4d112332c7193716e494708d517a30c3245e895314314658c926e4bc6a8d117aa58708c918a354688bd4cc2dc6a8989a23845e86a8c316e59cc512b17a314c90e117a30c64962c98b63a4254628d11c63a4315250bd4c4618d528c31)))
(br 106
(br 51
(k 7 17 0x2524789d8c31293a4b1a6e11e3a458a66262a394b1290fc2b4688be4ac9e829263a6a28e6884a88d4a495abe07d27a514ac8611626589b1d24f89a97f494314748ad0572cc4d4d10cb1d24fa9e1262b4958c50d15243149e9b227d2f)
(k 8 17 0x29a688c712a09e25c4d53d0c73a4588b6a5211a5ba9e0892c49e94b1d21f874874a6a55495843ace256a5874a7a2545891e14b53c9ea4a28e4ec29d3126e4ccb7899865a8e928749a23f85983e8b10c2658e927c3442a52518e3140fa3152536411a16c7d16a2b4c095932d2f0cb12a2a421cb31571b2628c703e8b6a926593e3a4688f213b4c4534afa5221c4d49f24a1d223c4f53110e27c92aae10e53c9297f14e1b8a194716610e6892b24a57d6f0d111e4ac34462b9e27d2f13d0a92b4554cb2dc07d32c9f09f1dc2cd250ad1965b89594ec3874847b562864ac628cb4bc5c55712b2c4c710c2a45fcb8a4a29a9585492b1d22c5450b3adaa486292f2044c57d149196ae865a7a11e9a8929492564ecb30c31665cc224e90c31dc4ec5d2ca55c5889292632cc70b30b132c9f13534455))
(k 7 26 0x5b4e32723245698a16f25e3649a88d16a2a4b712a30c598b929e1c2658e9192928344a71c6324bd0658b32f4589251c238c9b8d91863253d068812a538970951e4cb0ca554564b307528ca08b50a49969aa7a26a7482c66595f3222c49d92f1d2a4967256a292913d384648e30e3364bd29a2949293e26a15d17a17a979329594127a1bc28a5e96a38c528ab16e494988c51a230c9b8c91d2384c7))))))
(br 177
(br 60
(k 7 20 0x1c238ca311a3794d05e21c5389789e628538cb2f44787195a17a3449a88f25e9e82a8a533a1a2c689e8ea14a3685eafa29cb68708d914a3e94d03a97a4685e8cb2549f065a5e4a4548e92562cc4a4bd04d8fa30d4905ba7a4ad3312b52c689aa31c6e8ed)
(br 51
(k 7 24 0x59825cd502849725e24c9da8a5186a8c923cc50959aa5686896a149354a71291a25e86a92f4f43449f0e91a29a8364c504a98a7196e0a52522b453a722e4a0931166384314d5131344588e927a4d4345231926f8c71ba3b41b21aa4798a09b96e629231926f8ed1d237463a4a17a07197a26c2f5774f49a93e28e37c3b93553c4789715a17a26cd51ba494a18b71da31ccb)
(br 33
(br 99
(k 1 0 0x0)
(br 111
(br 84
(k 8 20 0x18a344618619421421aaa486b12b21c490c54ec4c4bd09532c588708e3262494618dd1aa3246894618a34464931186354928da3a44949889798612b1869e9412524c58d0c328435420cc519248c68b0227a4a43452f12924c1dd2326e4c448d3b69461c38c6889321c4a868a7a27a1aa3247709b0cc498688c517450895604491231a2314928da4d44c4bd1232c4658e955c30c7694726e5049e8dd1493246a8d117a0ee6593552c384494c51aa374688918e330c748708c91ba354688c328d45)
(k 8 20 0x618c918a3445085097a17a4a85096214e6596a2a8348a4a624949489193b18a35468b0e24c658bd26a16e25448c959352c44f44a8ed17a3459113d16229c9bace13123c5b8ba0d625448c959352c44c49e93b1424959113d16229c9bace0cb15c5b8bad58718dd18a978538e318a43aae17a32c618d50a114a62a72188192344c7973095524254a113124a4d5870952f49e8649962a8b12ae5a8923a4a28348a1192354284d10d12f418a509250693245e8931d22cc2f464943344538dd0d1354611962784a4c512a38c768ad131344588dd1aa30c748da0d218a508d11352525e8dd1aa2562f4c90a732ca3))
(k 7 17 0x27ca59291d22cc98892a92344d50a593e5e8658d529c354a598a0b74bc5ea6a374768658d111e2b45a85096729c9b8494e31864dc958379c22f4648d131457c4ac20d2923c9281b8e91a29783452925610e9289e28e30ca703309e4ac9f0c52dc11a4f84f96a24a478b761cd51ba3b5450b79963245b8b788f2ae1c65192f17a628d51ba3b539)))
(k 7 27 0x7192f1522549e9231d2324b714e27a32cbd09e8bd27657453a522dc4b9310b125e3a44a4a496f2ae4385e8cb17c2cc8f16e3454514d52c2a4948cb166929aa1c63849285e8a91c22dc5c94d24a658c91863449f09997a3653501dcc5142495392924c49e85ea5215a958951562c44f8959964d4618e11c63a40ee21cbd27a284d11661a26a9be31c6e8ed))))
(br 186
(br 60
(k 7 21 0xa71a238c7094512f364bd26e2b4384718ad05b9b2929391a252cc509ea9617a1f54529e3a4568a4986344d504f8ea14e34461a7a2562546892e1d252874aaa2dc6282f4cb25231471a6a141314528991564d44392b13e2e4598599d230c70a4a35426437898a6a17a5394324a30c708c50708ee32cb71a2a299a31c6e8ed)
(br 42
(k 8 23 0x29c4d4658e91a26a95d0a71aa23ca693552c1a25e95511e0919965e88d28a4f93729a4d5390a10b13552f13d14e25caa9452622cc688e9254528748959aa568a28354d11965e86aa9e1bc4f49f06f4dc47821ccb4bcb516e2624a4574b73143144ece313e3a4314d919692838cc51862e46886890e32c4a85e9621aa748c91c26389494909517a6289e94538c6189584a98e5c8e10b13544f4d119217a4bc588b90c738c648e119627a68aae0e34ac2dcc517a4d4598e11aa34464a963a4df1ba15a1c6478a69d207527c3b9962465386296e12b32c718b74d44dc5689913650c6588d17227c9a8b30ad3846492b186928225292c24bc658e915a30cd51ba668ed)
(k 8 28 0x4a427cd10bd18a638c316248c30ce316e2e42f4e909332430ce10256afa7228a9a97a14e3549aa9631c708b732c38c74a4a13d2f4748b914a30c718c51253840e24f8c732c2b4628d11865745e9aa0cb1472e4a48991422b452a564dc9793124a30c354c516e38c708508ad18a5e8e91921922f4d137c311ba3b418aa28628d135430c629491261aa688a11c63846598e0d1514638e11965e8638bd29238c6185b98a384314d5192192688e90659c616e628bd1a2354748c952cdf1ba3b43d0df15b1c625e4b98a29c5e85e8989be6885e9963b46e8514bd1a26a96a25212f17a2b453d2511e354973143f86288f29c3549f0e314e3a4658ad13e4f4b71ba3b4d9)))
(br 60
(br 118
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 204
(k 8 19 0x1c25e829cbd1d232468a7a294296928518e31923453931411e4bc5ea961d23153525224ad28d10ad092a6a32d8d17a5341f446a5213d2cc5e8ad1d2314688aa0b34d49594912532c5e8d11b5333541dc5396524a15c9b8c50e11c69a84f92521c4f4b29290e14942e87b13227c658e90c515a3a46592eab82049b8ab8ee6296e16e32c708a99d238c5e8d14e42cc658e93543a49a8e3129354988c318a18a26c5389915a50c4a85b9962e4598599aa324958e1186928d15bccd)
(k 8 19 0xa28a12f4688ad11e4dc28a928ab96e1452767191e4d49998a03899630c9a93e2b462a9609192b32c559292f46894e24a24a2669a92b32c628af8c51352b25e8e94a4524928c50c54d54b1a26a81969a931065a6a4dc490ca2546288f0bd1869e9251aac086589530a2946296d10e5944d5550cb4f432ca724a24a32cd555c32c748c091e1929e9251aade832ca72aa27c62865a9a1c2928928e9355b109d9662a64f8a3a6a1924f471a561c61d24f90e2f42cc5b52b17a4d4438a7186384628da3454504098a18a3b8e913e15a658952dccd)))))
(br 153
(k 6 16 0x38c6289a9291a24c49584798a6a8b70cb25248c718e11d2324a392f4942766a8ad17248c6287714332c7186297a57c748e131c6e8ed)
(k 8 20 0x5d0a11ba978648d621c1c66f97a172588cb06e8d11743146e9260e12846b0a15245e8314bd21c3b4b11961882e8628a11ba97949097942358bd0bd1ba438b1196248978e3192384688dd1541743753b1421aca48bd0d11ba438cb0cb2c4b512b17a2e66892a17a314b383445e8cb21cdf0df2546e8ed09535437d250619a24945b8639c61c66c8e11923b46e8419aa978a38c91b238c618ed1ba5885b8d51ba3b4a30e30e31aa6389196e1965c8c31c23b46e86f9a23253d574374574d53a41965e8a70b127a6a95528e2dc3452f0e91a232d350cb1c2928638d53146e8ed55c1c65e8b70cb1d2314919431a22dc618c91c6384c712317a4bc98929186344648c537c6e8ed0c5196324718ed0d51c2638e94954b13d25e2c4928e32462466586599227632ce90718c9314748cb2dc4ec9a92918a4bca19231d25e8ed0c2a524ac9b8df24630ce11ba34545)))))))))))))))
(br 115
(br 109
(k 7 30 0x2ac1ec732dc598d514e4ccd30da1e4428b901fc2f9aa2f49485b94269a4617aa889d0994b45285b95228ca293715a2c4958c505049d314508a914a2b4469251122c4df0a91124ac588951c6638ed1ba1322849a83685394631cbd07713924a30ca7106468569660a718648ca9132948b90b32c4e5)
(br 99
(k 7 19 0x9993916e5487685e9be1069494d0a89da2545e98616e4a54b1252529989da822ccb10b5162153049ae62cd4b49d492b24e42c5290cd4cc1625a8e52241ac4398a18a549960488bd1ac59a962a4509670a128c9e8c517e7184b4b105a93f49c53c8713e4a49e9311522c4cb0a138c9d9672b629e9985497e748e1)
(br 114
(k 7 23 0x24a18262811a5493f16ab795f28a4944e89c925264a792702cc991529393f17c304bf32c48cc31371272864c93b25648c5e8bf4a4314619292e450826ea59432a4628c31232647092b276284df0939326787089da52588dd)
(br 111
(k 7 26 0x25467854c4f5230b34ac2f9962469c94309f26a999672a24ecb913228449ca915a4944acc314b34c26a9397e24626a28e4a4bd88e5884ac952a4999aa37414356c4d94d21c1ac99166354528a11291422a53d17e6285e53108d2442a64a8a30d34c4a10952249493504e92a2ccb115229c6297a14a48c1669199e708e9)
(br 89
(k 6 22 0x2e459c579aa2ce2b46aa9609513e2bd2308d2e52509f172938568d55644953d34c15a2a651456a4a3549e9a64fc9a9272f41aa9199e28c5f82a65e9a64b49f8a31aa4ec509ae32c748b11c2374958c5)
(br 105
(k 8 21 0x12226429a1e4e314229c4d8952d44f93712724a5749e93350c24e5b9520a276852cae949172938951232a49295a16a6581643198f2a61bc3b8952de2dc6b10e5244f9821967484f8e33340952ca4cd23524459aa0748b382dd292462f9226a92a49c5082ce6a95e196938579d2252279721bc2ce48cd50e949ca914d15a4f4c112324a564748a122c29648c174568d511a4b49493317f48c2e4af59c304304ad252ac899a7a182354e92547f0b91d267827a9994e51c9194f2861829b8e313649c9f13d3b414e2b4c1095182988a13353505584f84a9232dca10ca13b254ac86b3046b83293612207957c7f2b4136a09252626aaba055a8656894892932284284791524f46709492a20c48828e35a960fe4a942334b70d712a4ecc154cbd)
(br 148
(k 1 0 0x0)
(br 96
(br 112
(k 7 21 0x3c83c8ee30c558931325242b4b114b06294a534a88b7564558b11592a2929392c21baa493122c3149fa7a18a4f8e9038ab227c3e92328c5f82fd3128627c9c86d14928ca29672664dc32c6b87d15a3753f03697e9e8a487494b146b78af13e5645f93d4b435c748ad54c0faa586e9624f52b2a4494bd)
(k 8 25 0x3b418c1f45392a13e4c850c4f84aa56b48958f25547f07f07f4ac9b9161514ac644b117e93850d3313724eb684f26a06f13e999554ac539520971ac5184ca7a0f24f49f15d24e589da65876a5a1da928d505f4a30ea2c456ca914e4cccb0cb27c2b69f92752428c4f945152a69232a227e9d82924a9aa2a4ada6a09f4cca88589da59c5653d0cb5c45594d4ac12b135433353113935c2aa9f93d19a099afa65a6a322288651421e4968d517e35cc504cccd2e2584a895d2d22a46aa6a5e828a6b96915f29ca69672f4919832f217a999650bd51cad8630ee5245492b30c0b22f48315a0bd30c30d4d2464d4950b1644968a18a12ce3c82ca4a1744d46b2721862be5bc9392d3224d49c8a754430d8515e67cc190e1daa58a317e314e3053986748dd))
(k 8 30 0x17c9f4ac6793a5bca29530e21242b86d12a1cc559391aa4c45e8e326438c8906295d5242464ac9d8a315a2dd3f15f495693025342862b45b92b24aa4979514aa862a6a64427d6109f1c6a083c93f4e44484e93f17a4c862a624b4910b715a4cc6b850d3f32c6e8e32c41324c5252464ecab892a864e4a11352563145745c5452aa4886593f3022885a89293e3c84e8e2184494b114213e48d612d219649c998c6a5613e9294d0c23b45893515f1e54905253f4ac308a126aac89a84f8f2274b4855504ba8af25a04e88d2446a8cb1424f93d13b3b5392e4584a08a127212d26d3f29e4cc9287712504da7ea09312f4938e313f32ce9334708a9)))))))))
(br 113
(br 107
(k 7 29 0x54c54d4b4c414a26420c914c56d2865fc4c451c8328410651d314b408213a3084911a5848914725e4eca10a1061224a189a26256a922924a97a1069288137ca293f24631c6992b1621a65c93914713928a1429e96115a2e4949325046f8a7186728e102952513f10a5b8ca234494bd29227a4a8a128e6c86c881142384989412a22726392f1a6628db)
(br 99
(k 8 20 0x1ca2dc29e628bd48ca28d91da25c9b0274691424888111a3b44f8bd09397a358db2d41424bcc5141394768d916a52829ca505b94927a36c9114a9395929e3645ea5a24e0832f44586f1d218a4b8e548c488a521c0e52653d06b2d40992d4a152c2352d12716a2844386f93e1be3a5a908713e2d4410b54bc15a438df27eaa85546f91a528509ca918db2e4106438969d236c729860a527e4eca497249c554c51b2122748659da36cbf0a493a0de30d3b27a13a2aa13a61a7e28226d2f05a90a5245093e2fc2824ea9ea684f8b72344bc8712f11a21c750c339421c48c9f2f427e9294a648e1)
(br 95
(k 7 20 0x264509a61dc9692f1d228c314708db1922842aa3b8990de29c938509a636ca50db2b49698218a2d8608c539409894a554b38ed2e4558e90b149d2d15112752458a5e244df02e44c48715a2ad231d2294df2961be938ed09192b37c52a5e4fc9d8919a636c6e95e25634c6f8971ca6580ab49c9fabe18c0ca244990910965acab4bcad19236c4f821c13243aaa1a4ad0aa5148d16a374d9)
(br 97
(k 7 18 0x24624e929ca23c49ce917a35406f1aa418a12f49f89fa6a25aa2896a4a394c129a2be2e420d472860b52553b06f4ac296a394224e9985c93b08313a4c472aae10e16a728ee2bc20cbd15923c0b955cab2c41dc51c9da9619c938b727a50a4615609548ca91362e42548116a6a8e937c394c505a93b093a7627c951626f8710b1858a4e4f4df2140df2d5272a24b48f05c9be28e59cab96a3253314e1be928b727e768dd)
(br 112
(k 5 11 0x9388713e2dc9298a0c54945e852a8a608a726a16e698dd)
(br 105
(k 8 22 0x4a4628a590e24a5b86aa4eae8b105c8a15749290a2542645b8c913e2c45289a15e10e0b728ea48bd8b3494af0af10e3f81488b1dc1fd5f0af2b257d8f03ca925cc4491e2146c9aa27c8d04c828abe93e2e94f0fe4e4c512a4d44784d11a29c5ba7a11a354b50d395f0711292e250495063494b70b712c2b8488a91ec2aa4a95624e24aa390e1232bcb9354958d91624f52d01dc9d97748c30e91a9e4ac5395304ad3b25a918a151c12a919565c9592ce4f4df1ca0c1162508ab07931449c6292a768dd)
(br 110
(k 1 0 0x0)
(br 100
(k 6 13 0x9a9b2274a685553918a14e06f57ca5a9a98829d3128a468458468ab26227cb494e9a8b51727282a66ca4a634a896529a314bd0a99ca53c928c54f42dced)
(k 8 23 0x1ca2e4ab89110a93824a6c89f276a097a24e116529be36c1327298a09b262728ad0d24a414e529b21ca5c826ce5314398911be36cb50728b93546f95e12f1313149e8b924e4ac609ca37c5a8db1b25083946592f26637c6c8929aa4d8ab10e0a29967292912e4ac998d5156494628928d512e4d4d929416a729720d52ad4b0db182364af5540a70af2764c45e8a51b449cab06d5a42bd5706e05292a44879514e504f9ca1ca748ad0d21ccb5014a55a4e72972244949aa0b70b749450cb908759cd50de1ec748ad1424bcc109893b49c928a137c12e2dc53d29294478529251621bcaf10e2b4db1b29682624ec4c9361ca5c933314978bd14a4d49681fcc524a6089114e2bc28e294bb89d93e5c89e94229cdf0604af874aa29d857a4e2865c84f84f9724bc4784595e989ca4cc4ec234388b72bc18c7f18a2e4c10b92441065c830a7a4a44f541083194488418e212a448559554c45a9be6a82e4e536d23)))))))))
(br 111
(br 101
(k 8 22 0x21c1ec528275312d421c2749b8f6938b1244468d30a388f14d25ab489d2465894927a24c2845a92717e5653118e6889f19e3945cc4ac5353b09354c91ac2246aa805295a6e0fc35895a6a53c256af94f2853d0e52244cca88bd27657c9e85e912535490cf344c90a693b27c688b32b625691827cc921c4cc678d15dc6394709a962989721230591ca26c958576d43682963589327c3783e8aecf8a982caa2c499251c4098a04a47b11a508c512a5e9ae25634c2353b1ca2d4589da12609f4cc98a6a22c4dccf1662a69182fc438ea688a997a708dd)
(br 94
(k 8 24 0x9693914a4acb086d3143d9352462b424c62a5231c20cc30a1254539311aa2cc4bc698c933c15a25e12f2a6a895a4c48916e2bc15aa99322ccd3276284d70e12c425a35d692a24ecaa86992d4949389126a05d0e65581cc9515a23cd30d328434c590d52642c54f15312f12a23cd3065354890d70d7224524912d5311920bea629783689910ea5864a6a9185894b24e4bc1a65094b15648c5a8978872244ca6225a9a8978479a65789894ea6834caf24e0ab34d3114b23c398d54e42969894d2464bce119e688e9)
(br 150
(br 116
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 112
(k 8 21 0x53d4725255cb90ee2dc1dca49369784185643788326cb90b92241b42e48115256cad11e4382c64388b5649ea461721494bc949231722e966678559352465f828e2aa56a5e2ce5282b972678b11469b8a3a4e0544ab2e438a4624ce515726a2de918a493151c2ad2714a2cc9e8b713e958b28aa842a564485514d3945c49586514111e5642eea1ae22da6cd2b394555611534f5231550aa9885b4418b948cab96724e5a89793d33cd102a454d472661af2e4ada9216ea082e966679514bc2c6aca464f4518b124e39495a4a153344d7)
(br 118
(k 6 18 0x5f44ec98a5654c9b94326627c4ed2f12b4e4528e51664a4928b50a1172628a697702a96110a3945a8c52b2a6a920c5535a10c35c426551125504c9)
(br 107
(k 5 20 0x6a820c568a72ac5aa4e9892f2764f49b94924a2849a8b318a2dc52929)
(br 114
(k 6 28 0x48c9f14a4eca4972584a786291e50c4d88d26e2ac9a92f14e2b53926230c9482acb9354678db0409612e66485c9aa504a693d16e494679a22cc48cbf)
(br 104
(k 7 17 0xa585aa8e5f8931025fc4d89f16e0da2c4b982acb92ca15e2c42c49b504890990b92c4ba84c9412ad3126a24e0b14c4a4a8e5fa563062565fa4616229c57d672ea5245342fc2fd4726a58898a469585593e4bcaba8602564495e11a4dad2a0858a625652517336c07d57cb88a11324d4428c50da4085e4afa4659c9dae6648ac92733c08f5242f961162b98732d22a22a843a4e2049d85cc44a92ac8524ab2ce52c1122e8b52fc939234c4d5)
(k 8 27 0x30c2ae919252be54c508b72764cc9e89b2925045484080959452046b2a6a0840942332524a6aa21025cab610291912282b889c856c811724e4891b429244847a464f84f9232a24f4511232a45298a1729a84ad2329c25e15c294771025054d27613b5cc1422bc9d5344094e14ab483bab626a478bf36cc92622cc1625442545797e584ada462624384aa7a1729d8a928249c28e6998a15b31423c4d8b12c2564a932494861a922529a9aa04aa466a9531b626ca08ad25e4a4cf))))))))
(br 87
(br 164
(k 7 19 0x2765c8c30a13b42fd2b12b3944acdb0959552ac9386ba4a2844f8a796e34c6d9a2252274284e511a494598d314a35c4bc9489b27a4dccf3847484ec9795328a4e492aaa2fc5288906d86d94aa889a95b11a2e43d8e5302a28c28da58c3152757c0f62946dae6344448cf897a7a05e928d10fc18a449021aa35852a6ab48a99611aa49d4104ed6936c62a6e27a26e4ecdb13d4e49a8d51d22fc768618419da3549ba4ea687499e648dd)
(br 171
(k 7 23 0x2526284c86452317e05faa2558815a4b915208119e5c89126a5048311a6a8d70c33b46d86a833d2353c9393b1ae6881ca9c8b9224272b086883b9ca5c86b11e2a431a9c98a1533454114e9182e4728a914e9194156c504a51aa276768bf0a10a728a4dd4111e3445f9b66482a411672872a561c4ab10e5f9672b253cb29432b64cc56cac827a824e4a8859a563952f27a15548cac94110a33cd11234dc938d7384748dd)
(br 178
(k 7 18 0x30c6a83552b18a2ac699722fc598d7092953324ed0b495b3245152f2524945f8b336c2fc958d52824a46b8db394354728ad33c0a9a726488f2829194d1b61926784795618a6989297e3546b9a20b726a978559351022dd2b1a21662252709799e2cd2509799e2c4a53846e8e9)
(br 192
(k 8 26 0xa9813e9792748cad8d54e4559311661569482ccd534c4e4b724a30c568bf19e35c4c42c52b0b0a6a29c629921926789897e35c2744c4bf25e35cab123354d104dca29922fc94a9a56c67931166294569b61b630c958939a22fc344c906a9922ac508d718a1aa324679a20d548c6b8db18618a649521922c46d8d10db18648c344c913c5593a2fd393943141ecc91662e4ed13d2522cc9284e4b894f29a5043495d34493937166494949ca4d4344d32b62946b84bc5c84f4a4919371231234bd3d0ad1accf384748dd)
(br 157
(k 6 18 0x13e918952e4978891ca494509563146985589b14e354d112535c6d84dcc514d294282a2925272b4862ab62b69a8ed0f63541aa4dcc548c4949b1392a24cc9e97205052b224929355a4d1324748dd)
(br 199
(k 8 30 0x4f462a564d4aa94d2a619e4a5231531d227c68a8e0d518a959472a634431468a462482620952fc599724f4729aa9186aa524bc628b712333c6b8c31b63b44aca182fd2b4c4ac9691235046d895a7a262978cf344748dd54409e8b1354b915a284b894148c698e51662465f8c516e1aa6192f2a633c6b89792936c768dd1a23a5450c9131344708988d10e51a2708cf18a30c6e8c90d516294a4636c74aba25e33c688949c2131344bf1b63b4748a68539b633cc91ba9984ad231a628e5f8d7186314768e90b91a229a6294f2ce294ad8e93246a86499e375390688e5282294a69924c4678989aa30c2a6355311126b832539256628619da4a44c4998b9246708e91b637527)
(k 8 29 0xa8a6a12f59d45534449412d256cc912a394559b64c4568b317234c28e988a719253cd119e3a46a8e11ba1a21025b8a3a564dc344e505593328e27d3128229c469aa33c568b30e519e708c31ba91851d4125e246988b91a639434ce118636c749371da375251ae26213954c5c95b15a29ca1937166918689aa192678c30d51126b8dd07117229cad93524a708ed1d293848ce50afa4654c9393728655872a8e4bc998d706a97208954c91a8e53c938988ee384d10d1324598db1da3a4bf)))))))
(br 157
(k 8 24 0x13112715f4c541296688244988b13449aa4a2942d4b912534c9b8b32521b66285c8c52aa52c9885a9a26a805895658c998b34c472972314d548c284698d52924bc948c71b6618948b926249c2345c8ab1360b94bc93875284548ad16a618b324a7684384784e94e6d86d90254c1b695a6a0a75f4b293d08a24c9c94924a4cc9f0a73545485c9ca0be8da348a881a59950489089214224a109f114272a69515240ce2994a0b711e22a462fe186479266285c98e26e14a448a094e1371ac6998a2e43d8c74bc0811492b645912628510be1165284f88b2e43b8a918e4d49b0b999b1ec6995f2960f6b48a5a6a494ed12b09c86f27a9591257c6994b15f18a92935266689923a46e8508d11534c4d7)
(br 164
(br 116
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 66
(k 7 19 0x5f8b5152284928d716e1b6768e50e51aa618948d318a5c813d28253473284478690fa264439b6141534ed1aa15b224c53241723556929a2d26d8508c92965b9311ae34cd10a38a38892a4a69514ac648931022624bce524a2dc4f8a51a635c4c4d13842e414a97a4a28c4a8b315636c568b524e394cf)
(k 8 22 0x2d45485a9724dc978d30979a65289f12914a4c4db0d11a65b828e5f8d724e11235d2527a17e4d52b3449c9291ca36c699561a20bf3952b26a56c9492507d2a4344b513a70827d511b609d315410f654c56cb90a24d46a8b497e2b6a683d9da2be6886294126a5346a8d15c44d4e1324384344d714a2b45a8b318e4a4728c51da2e46d82444f49f3145284f8ed2e418aa68ae18a5b9350a9a9a2dc7b1a20a72944e89a8f66d8a68a5384c928429a12756ca11ec25e3d9923946a98633c1a6284ed18633c988db0d73547285153527a4944d8a51aa21c4489a9b608b2243689b27a0ca1f88f1862724098a33cc90a119e34c6b9c22861566b8db1c23243245f9aa689261aa129354b919e3942b4db0c314a1865c8e51ae508988db34429a7688915f2e4539410af94e11c30ced2961f8870b9354224d1324324324db1da4c4728d12fc3446486494a2cc4bc9299e17e2ccb538477))))
(br 171
(br 66
(k 8 27 0x12312317e6a8529b618a4dc918bf32410c6aa620219b66489198a33c589290c530c6a83b4b115a9885088d156354528bf2622a8d705f92f2a631c92a4633c64972a889784cc312466495524e52c15418e9292f266a8a8235cd10cf1a2544e11ba0a149449cc726e4d4958a714a4c4568ab17e1510bf584529254ac4c5353845985c92733c6b848cab17e6a92918a18a324c313119276814a9792924a509b63748b0d518619e5c821cdb18a48c528689722fcc92622ac6b8688cf38430c508a925236c649da3749d1231b6246494d125230c4dcc90708dd344989291861c2648384d12622e4948c3192694431310d73444c8b925230c4f4c916c1ae384d12624a4618c9154384648dd1ae30c98862c086b8b90d13844c9291861c2648c22521ae708c31923446d952728e9)
(br 80
(k 7 20 0x12318e2cc628e117235c988c325218609ca465c992186769311664d4688d71ba1924ace154430c172629922c46b92926231c9a8a89a2384598dd1542462943e9920c530cb91624a49a8ab1c235c59931092986768dd22c34448ca685f0c51b43d8a718e2e4c912f3b431d2912b4c4344e11ae3745993a1a22463443452b1c2648d7262728e90629454bc598ed11e52ca992b2724d4949251224c4db)
(k 8 26 0x41b0a26d393245298a4d4559371ca2c4768ad262286618cf17e17e6a8d70648c54e4a1863936504a695511e2ac9a93d1434946b9a21162749b8d11ca35c649273843244389128a1f49888d36c6e8e90648e13446a92918636c5f85a98a18a172648919a230c344e10c51aa26a688b117e3846d96a1b63146a8649a2294344e11862d84f8c31aa4a4988b11c22944acc91b62fc610cf192294959291b6354618ed0d54c43b4bf18a19e70862a889186a9a21a2649311862fc344e10751c22cc5c8a52624a46a8c312a3b4324bf1b617262aa21b61b6648c51a219e7087097eba8aa0619726489e9a24c47085999e4a430cd518a1c25f8294c936c8b0d127231c529351c2272678d52624a46d8c51da0c536cbf2745049492f1623146a8929a23845f8cf1b67286a9ae3a477)))
(br 178
(k 8 28 0x6198a2466a8db1da24e68850d690d148c6a8db11e3b4c90729721aa36cc525e3b4648d124a6986497e1a66b89596d2aa2dc4f92508733c728d13846e825697935053a46688c732418e68a4e26a5282829392f27a688d312748c4e93714a29cb71272ac588b515a3949482dca53140f620c6d92f2ce628c70918a3314978db1622d456a5617cc31661b60b1214929862cc529da35c344448394c925252897966708dd28449c4d86d97e30c34c9983d992314ed1ca33c315230c32b4598918bf16e33d291ae1562be2ac4ca4627ca68b714d36c6b9a20c9294a684394733c728b338435cd51ba498e9)
(k 8 26 0x11e3692256c14d4bd372b6314489b62d4728a715a1125044c8ab2e24cc9a92729a68893a4a29494827cd31ca344e11270853849b8384be9a2728d324a31c948a548c1462c4d126e4a4918d34c425269966091af2584c927a2ac9293125234cb90c5282618d70a88f60f6a083da520b90be61a62294928b33b4748dd13116210a708689ae294698b31862e448ce51273b46d8e9031cb92a2505231521454bcbb95b36c48c449c2246728e907b1414d4ed3246e82fc6aa6236c7289b16e33c54c9a94325e6b8729861b67686a92534c4e4939311532fc998a92b627c9a8b319e34c344d73846e8e90b884887e688551531a2708c30d126c1eced0d12fc3846191e3a4c924d73)))))))))
(br 109
(br 118
(k 8 23 0xa9a4aab820c8f14f2dca48932ae4b85084792ebb89489c850a524b89d28c4e42ae488b11ec50ab61730852e6b484aa522dd250a156451949272a684956127a5999a04a4a1334ac8b11d2264568a9494a502526689f4945488d282999632b650c688ad2bc12e4cca699a9d81bccd2e4988ab13b0a7a5a0775149987b4dc7913b1a44b4991454a41dc0b1290744b52b15a3a46282c6c294f2669b85a4a54b47489691e2cd310b3142514534a78f2234514aa9652722355902dd2d12eb289baee2c24f4b31622b53b03985cc734eca112e558ab8b74a4af08b12223c4e8968ab065156b286789f13a52a6e25e15606e97a6e11c8d18a5c8688793326240eecca722725c89c94f4b4294b8a52669822fc294c304784ec7713b25c9894d284599823a4d3)
(k 7 21 0x26e22c9694d2524d54f0ab26416e9d9310eea08b314e18a18cb9050cb924a2cc4784798a4186295614a17ca111a9182dd4108d1429292926a2ac9195e02fa522e47702bea4a865b4a294f25a5690612f17ab494e25c62986146354609351866b9ca4cc5f82dc5e8a598e9886c95e4ec2946c9422e418e4dca92fc29cc90918951326a9a6748dd))
(br 118
(br 96
(br 148
(k 7 26 0xba53c15c2e9021cc9c82be3295526a0a9a4a5e4aa8c62cca10772ae578a29d26685ca5a1c49393e0af494b70aaa9e3253b0c9364978749392ac2b43a45c94a14a4b8750b90e94b4988ad5141952516e7083c92d146133204cd2ae2849a8ab314548649ca0ad5dc9393b142314cb0ad14214a97832c5d27c4bcc519a698dd)
(br 146
(k 7 24 0x3440d11664f9372ee4e4bc84796e6694d0eaa095127649c4ec96a620a325a9895628249c5282441b5370fa3c967284d903f1b26483c8cd314324cf0cf3942bc2825793e18a9694d0de0c92724284c95e31456451a5a2a4b70938ee2bc4e454945214ab19e708dd)
(br 114
(k 3 4 0x19628464935)
(br 150
(k 7 18 0x2c227c388579721452e4cd12f1f428a5cabe13e3d85ca760e1079294a29351525e4539551f4b7070972146b097915226a9c98a0c5234ac9353442146695518a4c47494f2843147093d2ac29c939350ea2144b8a125e2ac5b89f2624f4c90c532c6c8dd)
(br 98
(k 4 9 0x27c9ba5e1a6658cd1a23743c8a3)
(k 8 31 0x14119e37432c6c8979a633474865972528295411941a8558e104194a264999a614a368ae8e928238433cd9194648cd4f4504328b68a08b933ca51ba344154e92c214a50559114554658d91a21147089d1ba334ca94d09e99e52aa215519a575412a21969e8ea0ea2aa3a4d314e194668dd4e413733cb19552f2584a895929628ca11d2334648dd1c23449593d27212e2769b8d31a26585093759c19e37464a823a4ac92b2beab92709f29c57a8a0348ba1dc1dcb10d63a4244939b26986799228a4ecb919a374688af4d41464f4cf2761ec748d11b22ac1bc4bd8d28a154749a609732c256529a61a65086993719474aca0508fa4f4d34d433c578a73246e8a08a11d41b24f8ab1d24bcac8dd555310a50a326cb709d89b0e223c5984dc95a5e4c4a1162272569a61423c8cb09b19659c588ad2c2708c919a0d333c528ab1b219e295370714c4708cd1922cce91a237485))))))
(br 101
(k 8 20 0xa798e5a8d11062349c8cf1c235c09b294a2897a4e4b84babe052a524b8b119e5c84c4a51bc33c8309f12251c3d8b723457c5294d50426c9b8529725a82c2979722b4e13642646b8a517e72814a72a5e2e4514ad25249c3949d0529ca2b57325a05b94525a528933949489d27e2e47092753c3949b0e52fc6892b1225081ca508ad1b22b8910c50b518a364728ae4c85685794214a5a8c51cc3149f0a50f658827d3724e364728b52043a47287b23cd3)
(br 146
(k 8 26 0xd11ba384534bb8a689b94a5b93f05287b18e14a939992ea0855257926e3c8b30b99426053f0a0a7e31d6506108109f4a44794227e4c9452bc0f24a5731222849d04c8f64fc4dc9709556425c47a9216e4d8a4966969d213a2524884892d2825249f11a265390a99261365ba561c24a4a3870aa62444fd3330c4fc4d8619c2588d13349d8688c315e384e50b48b71d24b40b54130a2a658429c99050b32948a092913e2dc971411d25cd4553425c498b714e1533a47b1329f8499472cccd0cd384689311ba33c5499204c90204fabe3ea524c411ccf09f15aa097e1320a99024c8b11f44a81ed29214679921312fc408d209b1422549d8a716e33cc924423c6488515a1922a9561291563a45889f0d249c3ea624ed370b78f64a42f93735624e3684c8b15d4282498b74fc5999a1594a4938b725e544a09632625149d8ab294d9)
(br 116
(br 105
(k 6 14 0xee2662949783d97e9b84a82042447349ca52b64bd530a925e47816936499a4e535372c24bc970999526786ca620a52c4998a7282a282ca4d43a885284988f62445a8a912e968ab)
(k 8 21 0x2924f4a59430b08a12824b8cc94a56d3729a51c26e52a760ee4ecd09331714f4488e12c25045ba7e15e4fc428951222dd39024c792442189fa76154579490638b625c348770c712e2bc9316112a26c5994a0f25d4c920429a5255528a2149f8ad992a0853d552762aa578a7b4a0f2ba8c985faea9f9421021223c8c92aa10a9b8598c213324ca12752905254f12e9493b2d214929e4dd295cc5cca52726149ea4e28e31ca293d1922a612ec088f0c92cc605471453025752924431d491732b62cca18993024fc24e3292e0caa49420c94fca684b93f132bb8b313e19729a54cd2aee0b324c4fa9e9b84098e12e5bac224e24e4b894a7e2cc2fcc70b092a524509922dda1049c8f0772844d9652b24b9473840b32548116a29212e5a91e594949455052d3343349d96312e49ca79451562d49793926a4c4d91863446e8cf))
(br 151
(k 8 28 0x186728c70d909aaaa31cb914a1ecbf0d949c12e30ca29532964b4b914249ca19ae3146e86c99e18a36468855d2b276262729ae374708c90c71a2618988a10c930c5489309333ca485a9b23946e9a647807f4ed5d0a1096aba62a524d4a489507d2922483e9021cc4d48f34c13d204d926e5f85f8c52d4364a90599a6588628254d307b1cc49ac254cc913a1b2678b90d931c7286c9c22526b8639a24c85086c99e4e45a92d14a3144c4c7186394708dd1ae5b829408f15ca10a549c6b8a75cc0a14a493ae62144792e17e598574529335845a94524e0ca6284b8a510a2c4214b31272a53d29a9d829e4b94256c1cca59322a42946b90254c47927153534284b35242c65149994249c49d4912924e40830ca15842d23c88128224c27897604cf34c728b90d731c2e49d8d73446e8949c209325c5c85fa52534384cf16212925c6f16e1a63d867966294638dd364ad)
(br 91
(k 7 27 0x18a3746b8cf1c20639a24ccad8974e47099a1ca9486699219a28632529364129504a49393345a8ad1424dc5493516230c2f8a52624cc63850864936334478ad1a26c8e518a192708d71ba1b267aae13b3347292919e19a7093114219a6c89492d3254d)
(k 8 30 0x1329d8528dd0f6558365270d926e5ec3f9451ec6e9262762c53313d33cd30d71ba688e10549a66181b22447b27a2fd272660a5614c51461a69a814a12a2952728a52c5f9a62ccad0539a6958699524cc4f8c54a46392d1272e4988699ae39466817e6c95a6786c8cd3846484c45f955296334709462561b29887098e18e4285191e4dc9aa7e534d150c068a5a668b527e5144da562fc638ab26230c938a91ca3142e468a662a624e618c535c30c668c51667085a85ca7e4a4d912d17e0939a69896a4a4204cd0604710730732042049329650c51894a66126b58f62544ac6b8be66866a8e15e4f8ab04992e628948da2cc9897231c708e51b20729c24ed2d26220c364ab0d914331cbf29a689323744cc6c99e1ae04dd3316aad9a630c5ca4e314598e518e2666782ac4b8b32fc679b2384688dd2b539)))))))
(br 110
(k 1 0 0x0)
(br 116
(br 99
(k 8 22 0x25a5583543e93253c9997e2624395504b9aa6186c94248c28448c728c61ca388a92e448cb50264d525c918248d50cb25e5244a87f4b44b48708b1cc32c538732aa348a7a4629a5c87d2d46186f49c254928122a793127496949096a5e4a897a6a24ebf8cf1314fc3549a8912624c8aa0aa4bd5102d29692a55ca48d549d43096ae65a8262a9893a7e968b4ae614f4b59708924e13589043a5a244604b50ca18b116264911d4be89f90abd81dc208892444282552d14249c428e6b68a494f0aea693512d54414c538b51225446d15114e7284c8a73547108b01b44506f15c4992222c22cb12744c89f96a14f2d4690991ccb701ac2f88f2549aa5a394c33242646a89d05093acc89127611c6584ccbf13f32c6a8c950c2d6494550cb24a319330fa0c65aa5a18127e4c4c914326450cd51c42866aabe27e1a4a984489d8c923c2452926213e65a9e0c90d65849894d53c94ab608aa196e668e1)
(br 95
(k 6 23 0x1490d127cab99a1651321a29f94924a668634dc2cd2f04c8d13349b0cd4ccb68a90ac93a1521dc5094a24c26e2094150ccf2be4d44ccad25a384344cb1aa16219a4f8529352a4689a609b33c538b6935354e5)
(br 103
(k 8 19 0x3946489b8c93049183b811d47504a9892a5e0cc4f8409412f65995712e0ee2b88715905e92e2040cc6f0932ce4382294227c59c648ae132abadaad89795301a19209d410c91d46b42bd41564565c70b2a821364c82f54149441137141264aea761023254504d95e2e2a289d12a2cc9f87514238a862821020de17a6487932ea08178ae11c9b15a4dc3586492914a0ae408ee5b99a0ad8975b42b6669421e42654326ca89351512869b8c91525c826c9730c19a61d5b0ae2b4728568919625949a8e51dc0b9152a092d2048f13313623c224852e62c4b28a512d24c24caf354d3)
(br 146
(k 8 20 0x48c4c4774dc6589b2dc12e9897a6c849cd9344578e11922743445289f0a51a2539a60cb1bc558a12861412044c499137294948f21411dc6588f26e34c7083649b0a532c64929077254b728e9f84fc6593e59c439472bc32c9708113f1475147f09f11c514408c606f08154ca51c417256c9f11e5944b9361262952907724e224b2929324b30102a987726d4104b55315325c918328da4e5412dc3f84d87f284284ab2621534b49f9c20f2050ad2a09120d2204971c229498a4e16d0ac96926c25cb754c36923504192a989f59c988449c2574a493d5142a6448504894fc9ea6e5e8988bd19610e599a26682246890e2c45092326205f1a225c588b90de27d272464d8bd15e30ce5)
(br 148
(k 8 20 0x3642aaa894527e1b2a08a4a469392d25c689351922acd52723044e8123364498a535445a4e30c9a89b96e254364cb1c23246896a0ad83a8c914a5995503c9664f89704089f2cc6489916e9689d26d7b1370a49663245b9531422bc2945a8b727c4b936b6826e59a9a4c49e8091aeaa0a7a53c0ca5a9554b42d4a50a5324b328aa489d49c024c61504a99669389916e4a82949f036a922942f821c9f56c9b1962825989509f16e16ea79315ec6aa7e0be4dcbb8b313a304d133425a14a2c4a894b0b92d54d13a6483b8cb27e9b86316e26ca092f0932aa4dca593b34455923186304e5)
(k 8 24 0x32c6c8a487d3544d53d0919aa1b2938974b43549f1353445985585389393e6a94a0a68a948c938919b25743f9aa27c48ca527e2dc9504b44d5230da514952622465495d1663449f93d3544fa5e0d32544d5272ba22c4f8b327e364af13a04f24e1d45b8988910af4b45b84492d49c2dc5396a9a854aa64f4d318203fa4628a979aa6c8e11a24fc5995a04f49f3649389ea662645792d30c364d51c23245b97a053d55192938730b5504408af32c49d3b0408aa91e65a6a12732c5344e9929b81f429c730ae2c4409920c33249d95e26d2d27a1929c8b9156061abe274c915627c9f93b29e5053125e304918d53944fca289b97a2462f45053f2caa496704f97a2cd5d25e13f2f44dc4394929a2cc5e93e27e2b92f4c4264d101d45ba7e25cae89514224c5a99627e5994d1c23245e9494b46a953272554cd))))))
(br 112
(br 146
(k 8 23 0x4d88f15a1965b8b314e51cd302352f15a2dcd32be48c4dccb18655caf0d34fc0b319e534a512f2b4d328e4aca0923186968b527219e5f8d7069966938c50b10ae8ad28a678a551c968aba6e2bc938b70cf35c598a489f1492143c80dc429265783faca4b4368a3314c10448c12049b82854910e51cbc8a09320ae264810c61123b8b706d3040af1dd2f1262645e46d02bc774bc958578daac95a1855e42b23694955c525330a1205350771825f99e668478cb15a2dc608cd18a29c9a9272f45143b8c32ae4bc9a8a7166172136a481865dc6f166b795f305230b94b42dc4c8b909708748c8518227cc50b90a092351448d570b928cc124e2469f93524c48c48cc51722ccaf0b90da25c4b5613025082c414627c55a924681125991a2157d04689f5243d0931e4c10a32a41e4b916a2845797e2f4e5)
(br 101
(k 6 14 0x25cc513e34c2a62dcd31825e93519e35c29e3782889e91a4f8c91ae23c538872622b4679b215a5f83789317a344cd)
(br 96
(k 8 21 0x3244684e9371dd2f12f2b42bc56832a7a9183b87d16e2b4b105247760c26e3b949038936264a490a978af12603b89a282499362bd3d294cf24e14926c979ca2462bc9b9272e411209ab18d917267923157394364c312b2dcd713f0af1fc5b98a13653c6285f27e1fc4789d1162a44f8b914a2bd2902245c9310fa1c56523406f2246484d8711623246913e0d25ca921492e5650524abb3a0e96130a326b693d089324268b90a31f4933944ac5c95a07615d4a4712720ae26c2148b0a992224c9f09f28d49314bf05143c8ee4ac24caf1452049b2724c4204ad11e18a5f94d0814b4cd00fc0810ec9314cc507d39424d312fc0a9ab60522641a557524c513e5f849a622b84fa5e1bc31872a46274b309b19a394bd)
(br 151
(k 8 30 0x4dca98a4937274cd26c3348903199a998c911e284b727e22ca8821ccd11e2e45f89d2560790972844b483334918c31922e44e90218ca89322d49c8d114649c4f8a916625a62826428c972e44484c9ae5345285ca6210a538b314223c2845c8891372d29889893d3022da368b554c11e28ca1514618b3137345230c349c224c516e72829ce54a433c508a51a20892949488f11627cb70a52d4668e534c264d90c313d2dc648d1266364539351ca314bd02ae2bc9689d56c56c9b9022b63699e0a156d471334d4cd1164ac939291663445485984ad372665fc5c55b0e25cc3389733c618d134c0811411dc5056122416ebaa622a69f92b0af25a504319321a4cd12d274a88b527222c689272522cc54aca04930c0de6195355cb095128a4a455cb08a35944592b0af49c2da91a5a314509371a272854c959a6394bd0e51865c8388b90b94a45a8bd24e3149b8a7364ad)
(k 8 29 0x27e5345a92d14a1b4988af1491ca4f45c85298a22c989ae2cc5f8cd1a20a3a7272830c35d3f0de728c917e34453a462cc2726b93f13e2cd2b0d72d40589ae919caa685f93f186968a526e3149992700fa9c9724dc409ae27c989b2334a30a18d13946ca5233c14555ce525a0c349c918d70e54dc890e5112218918c54a45b4619371a236494a622b64dc41871252368a512e26a4b451c9a953364cf0d32fc1a6688cf0850cf4d4a294109f99e948b51464dc939b233448c24d592d272a9a09693f13a56c939ae535232824a45493517e33c6c9720be8be9865bca28a13949b85794a0b93945796f2a24f52b0c34d4489330e549c5a92d14e22c548c51b29186b92e09b9ca6b8da4a45f8b34e4ad13d1274d472857a4632466825aab9473342b4d333c25a25aa099e4f425a66a8e19a998b517a27c9c9232523949b04f9ca48c9498a35cb7)))))
(br 102
(k 1 0 0x0)
(br 105
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 153
(k 1 0 0x0)
(br 114
(br 97
(k 6 15 0x2645e8b950c4e4c90c94c4c525224a63862a5e0a1aa24e499146286989ae2dc2e4c104b457a525699e1322dc978a192516e91835d235ec17ca309f3042866498e33cd1)
(br 107
(k 7 19 0x9d89d97a304a11432b451493272524305290bd4f45052b246354678ab0978c10ca948a10c15545696215a1414bc6a93915a58a620d518c49cc105f24e9897225e2861622464c8af276a48b53544bd3512f4a49e8cf12b504d1)
(k 8 24 0x13715e2cc4d90628d591424ec938b513909f13f05550cd1264a7992294559310a114e5f82462c4bf4c4469271322a42fc2d4d10479a22fcb9057a6212d04194d55ca90a92d53104f8c64d8a4a825c87d48c48d2b494a186885a4bf4c4c93542645f82b52525a2d4d14a424c438b91a2324c118a0874945a8c12464c418248c96a4a6292914a5b8bd04788749c6886292d2bc5485a843a4e5e9370973540630de31c504b7284bd2624b4a50949312d4b685a854a7e0891aa43a922553b14512aa785708f1bc262274b512a2921f437a9e498499422a64c4378534870874fd4f0a615cc513f25a689920931aa9d97e6585493715a264578a10948992b4b10bf2cc264c90938af13726ca11431325a83b9822fc2d4c932c4ac2762e2a08a7a72324a12522829795e1e41b40c91b4af28420d2f0f2968968c949c468b5032cb52e29390e24a2862a22ae9c8959570555c54128463a7649c9b344cf)))
(k 1 0 0x0))))))))))))))),
(br 116
(br 114
(k 8 30 0x1532c24acb794517248ca493704b85588511a0c2a088913a282a296616653c8f26e04527e4cd892fccd0a099a2fcaf4949d8a524e0515712de52c4b8852fc811614b4919492720535c4710c52c4598a12a249c494af374758bb0b938c29cc905ac5787b14e1dc4683191211a959925989b0fa2ec758b71c65e49994124a9083e8a594e284559472862d49b83ea564cc9784da462469385fa5a53c284909c617e5c8cd1d66a89098216e6c87183c8c5144504d91711c44086c98218a468b512e2fc90986039a8a6483ea422fca093309b494a4851d2d29618b4953327e4ec38d433345dc28a5a93612ea994b145286525411669385dc909922fc5593329453454c4b8b529a5293328a15c29454d271ec4687f07d2fc5b4cd09299aa0a6e3ac2d44b84f0de0a9224bf30ccb)
(br 117
(br 103
(k 8 25 0x25c4fc2dc05aa089514109d0ee4689f9332da2556719f17c264375943f89f162918968ae0fa2397753c908a085954f2dc2393527215c998d12ee28290a8625c9b03785881dd2d5946d89f1655052308e25a9c8595234d54f12e20c5144cd2d50c28ea8ace2469094e050c8325c358af146a388b13512355c4d46f28e57d4f03ba8e172a7a829585554112b4cc908a0a466580a5331332dc3e94112e29caf92b2fc26412ea0a564b49982aa2a99524222ca1972282c38265232dc4ac4b87f2862dd331763b8b9ad614d2ca9998716e50817322c5d96e9187b1351fc2552b53c13a498b112b28c5b8be0b293528250d231dca28a0a4227a9992d29c2942953316e4d45397e34537)
(k 8 31 0x1bc15c37ab6a799220cc89392bcc52464dc9387714e5945d93315951c9e89f0a70af58411a34aca4cc9e9592924ac4f8bb3546d8d94b40c52b62bcb299213a599432761369f92314e51c998d94b4a292727a3746696e09f18a4fc979a21362ccad94326e4bc959b23345d8c90a394e4cc4cc9f8fe6a86a8534d55944e9352964fc9d94325656ca292f2a23645d93d0c5324af1b619a15b314c91b6374b74c436c574cd1aa34497015b2547d09b09751c992ec5bc57c1762cc7f51c3103493151d6504905f50c4595e0bb0ed5b29c1f4d93541aa9793f27c27c5999a1450a54d45c89ea4e0de4d9b22ec9f96e12e4bc9587727e49c3f8a74cc2dc999b637464828e3f9aa68a421212ec6e95126a4b4588a709a94e93933256658286528751655ac9a9a21ac6d94113f57c378a72ae19109d1cc429570ee9fa664ac266539ba4bc50c4296232cbf))
(br 108
(br 107
(k 8 16 0x2824ac2764da7a2f62eaa79372ae9c8a793b1534dd5112b09f4dd5f12b51c5b8a092b13b29e4dc2d660a8251caf8b94f44dd3949c55426e60a7a4aca7a6a26a29e9ea7e14b4dc9e935256a28bc94f2561512c4264264b15842c4810a73041e46093f13a5aa7a27e4dd3948c27e3d8b28b31365a4a78939695bcad8c0a7a15f25c4db16a089b93f54438895840a7e4dc9189f9725883d953345250d124e5e4aa84eaa25c4ac893a824dca393528a58543)
(k 8 20 0x5045a827d270a28b3145574939332829b8ad99a16f48c66a9a4c4b74f42ac669764bc2cc669aa3742ac3f823c4f99a4ec51a6e08f2cd2716a15613a5a9410e61f42acb929c48c970ab0831561125049e8e612c2e49eac60959564f44b94a204a0ab29b93b13b2d49f89089096a9389393613a4fc988b926e156919531373442624dd872c69099a5ba4a14e246598ab01a53113e1634842f9722429d8b54dc4d93f2562469396e3b53513314b0c52ac22c5593e4ec998a592e4789b858d35314aa9252822a29e9452764cca70a726e5989993b14e53c9b09e9aa27ca289b9ba3142a65393713692a4e035aa23fa566185c85ba46023d252dd3727a554a592f294db))
(br 96
(br 107
(k 8 17 0x14a9e9a22b43b8d62245986f12e09e13d25c4fc9b2d426d4108b53c4f93a30c3440e69789a93e53c218a792f0e2224b296f13a4596a07351ca787389b8831ce5bca791648c4b83f4f43709e8e71bc53c1cd5d1a29784d93e3694e12d106a383680b64193a26e29d9328aae8b89a213a26c5689f15c55d354f4958db1863f853815ca72d427a5388b27eb594f2822344d92b2bc4b42d52b0af0b526c4f94f14e9e8c32c42bc5ec5296d15e2d828826caf4b49ca8a26a12e66d4562c2bc5bd7d55c2e6578fe36ccf)
(k 8 19 0x30c9c849ce30b2a566da5a1c6a2935028d473749694e4f43747193d4849b870857cbb25c688e333430c9f00eea799a1414f4af0b34c4958ab01b81dca28ca5d93612e504bb9592243a854c41a8a5984b96a70870a4e4dc09724eab95e1d45a95510615e26cb3142274c905a9924d43a8b310a4c49e94e36d2d3b42c62c615a3986f4dca507753c4689194726e4b4618a74ec4dc48ca71e42342549b1c6514538972bc31a518af935514908a29da6482f64da825b4bf93d2e64dc7199a678988952422b430c30caf38c4e8a727a2fa6893903f94e9a857992334e7))
(br 102
(br 113
(k 1 0 0x0)
(br 118
(k 8 18 0x2ec5a44b85791e0b8ad257902102598b496e2d2ccaa60cec08524af05c569204bb123136a085794138468a8a08113327e508b35a45b93a28a1532eca08d15a459a6e1c20930855a4e10ada821c2a993d23c25c952bc12e2547716a2ba5a4ac9732923285cc4bb225e4a4a6e0f6b794215b15b28ea989d2bc918a126c26e3d8af27c4fc4b8af246518a98bb8ada8e28aaba824dcb304115312e408a38bb947514af09728e1cc5984ba8a12eb7976c082884494f51425cb489d2aa564e1089604a493f1665ba5a24a17154c9693b15328ac09022dc25aa98a204ba4aa0a4e4cc515231a29c8b9)
(br 103
(k 8 23 0x28a48c9d92d17e4e44841e54925a4cd6b0969331aa4bc992041762664d93b5ac6f05b8a917e56499302bc8b8896a663e84481c55509b102b48c95c42886104b96d0ee4d82724e9364b42186750c56ca92842866ec9b09b6a5214942ec4ec830419125b93d1522a624a1bc9d09786f39caf05f0dcc3856c632f639c4b88e27c56c2ed474fc56caf99515c56c07356ca49452669f9470c64f4a195325c56d5714717c4fa5a0ada7e0b89f8ada5a5ec4fd2311c1f5532dc9b0b7096aca09b2bcaf8831324e88931a60c4b4909251763d84da66a193b27a3b817626d4709b11d432765bc08ea389b56c1dd7709b0f216cb727a5989e8388b72ed371892fd41)
(br 93
(br 144
(k 8 17 0x15b51451c689bd25c4fc264b789ba7e4ba4a0cc89b274971569e8d50a52460f85144c93a5acae82dc938c912e4ea4a2d42dc7d13f3846a91e12e2cc2dc770a09124787115b02749704e92e19ab6a084525e0b70bead89f91e2b87704b96e4c54726c70a5a1aa15f166478a2936968971fc4dc4ecb727e62c11873044a862f8478b726c9393e39c11228a54c6514a5b8708409361f49712a2cc28a2f84d9432743b84946f2cd4714113a264535254f425c9e8929924784e8a393d24a2825993638565156354af)
(k 8 19 0x4fc5052d102384aea8a25ab78ab1aa4dc28a4fd8d3422bc9688927a0f225c9d156354b2a624e4979671a254c2cc2ac9c9990c22deaea5a274274bc8895142b2a3a6e11e13d2ca4788934e6652d13abd82cc27477664bd83c93eb8826c9d59c56c5b8a2965524b38e7266c38b28a3ab24c423c59a9251491aea28e2ac2556511228a4e95e2f22f23e9431434f4708a0a6e25e504b294769c4dca089d0bca8ead9a73324f4b2a5a12a4dcab4fc1e4599a228e39c08123c890814dcb70c60e71c49f8b48c227a5248113f4cc2dc9ea5a4d84b86308f15c4f8711ce4dca113708f14325c5c4a551d270a529a4fcbc896a82708d154d25))
(k 8 21 0x658558cb1aa48c968234cb2dc73a6625aa99390de51c4f4a68658ba8a28ab5a53d2cab88659422469c865a8e17e0e22b2598e717eb8aa60b74b5411454c52527426216e2862aa5293118f17c9d0aa93a4c8e12fc5153d1452bc2fc614cc7394716612e2bcb28a98bf0a28f623413d6f32c50c5b8e217e2aca10bf2bc9d0b7184738064565a105ccb2ae259a7261452893ad24e9814f52557401e459ae29b96e58c4d8a0aa627426e4e9969284942942949d07f15cb38751dc1e48932a9b89f8b714a5582d843146a997e286739a209bace65a9216e2fc1362e228649496a824ecb31a22653d17e2944a9451aa02953d26e9289ba82598bf5949d02754315f0b71846886f2cc9b8b54f4214bf126448559ce0a5a4a4dc9193b14a49c9d36a694a28b532c26e1251bc30963276598991964e8e751d21)))))
(k 1 0 0x0))))))
(br 118
(br 110
(k 8 18 0xc7054ca331d432ae18e979251325344784ccad0569469382652715a9c856a760871422624da4e27a4c46b9434a424e4cc9b06b4a48f1271272724a49908f136518b61425682b5292c69da5e698ac827693a5e6992b2464e4679b20b28e713229c5990e25a34d2f4e43c85552928c1b4b113627226c4e4ab0a334c25a979662725892211e26c698b3079494978b38a3286948e116256826218cb325c558871ce6489ca566083244a49b12f2969c899a5628cc10f20a3304a912b2d4b7)
(br 108
(br 104
(k 2 3 0x4c4918a5)
(br 146
(k 7 17 0x2722cc4885984e4610964385d0f22c451a6226e5689528a5582453104384a95629c4f8651674e5311311bc19c53887294b318e33d2304d92e4ec558949531562742a2988cc98225c9b2dc6f8304b321c1f42625b8c154ca712933cc905b8a191e4fc5984da6e31d4114112213aaca5248ccd1411564dd27)
(k 8 19 0x15911e1be4a96116626c28225e608b12f2698e12b4282568810b495ab0959246384891274e40b337c9724e296559721a633c5b94713e4e4aa92b08328e254ab12e2d434c2252f49c304c90559222965c8cf0952c44d9832ce91a6214326e26e6089534c5993312f4ac5185ca464e45ba7a1432545045584a9a648c384c14f426d610c292312e3e8aa9454f4b085911e0aa96e514c905d992538514c92ac9e851a462561e84d8c91c2328648e11e49b88f1c44aa6219e26e5b8df1565c855891a8a5b425c6799219260891a4e25e1ca50c348c22945854d2e2544514729352444f4c134c1829189713e29ce12b529)))
(br 104
(k 6 14 0x5b85ba6e12d4dc4c9232729284c9022724e85197212528d431c6669510b71312bc9d8cd12f19ac281e4af1125589d9314d44c49c84c8a58cd4e4a339cc1)
(br 112
(k 8 24 0x149029a448b70e692879564b489e81f4b32dd291294bcc10c12740974a4c148c4a492861897394a31521865a85589f29e56c495370c152c4b5312861829193327e4a49a93b2bc25e72a4e15614125249c4f91e2a5250a988326c998a32dc5985195a2524c45684d96e978c314e284bb0224a68a2af25b85049b8c129a2822b96e16e182a0abeac826ca69832dc998a70792eca3aa6929690af14324a2ea4954d2dc508a352417754d254d49d8c33340cd15624d2524e27c979762745a8e5324141495372924ecbe96f13a24a969512c24a4a192f2466d85d98a13e2b4cb)
(br 100
(k 8 28 0x284930f6142968891724fcdf050d3d2f25945099a5145c8ad2da554b08830bb1369aa8209199a26d710911762ea126bb89f0af5344d94724613623cb3a8a0cac599aa085093a19a608bb93f5852509b0970bb1cd450b64945a99e1450b184b89b4b4a2935266a096e668ad25e2d4494c12c25986f92d5645249685da4a4f44d8b35440aba7a2e54114d2ea928991232045082dd3d2766099a49c979514a40e62754919a48c938af1662d4419ae2ac27660860912524969ca2be988669ce17608f534ad093a9a2d44bd4133c584678a212733c5f1560a6942998ab1351756744bce71564792e0fa3682043995a4b4b313d056d274a4b09ab4bc55aae08f2b455850966a189a84092d13d4a4605274bc4cc97a861022cd6f2642042054312225462899214504949450f626c428bf88f57d31067b0e18733d4513e26ab39772ae49c5a825ca124e4f4479ce608a69be69814e928b51252a44e8a1514e3)
(br 145
(k 8 21 0x24e25c9c8ab1966384e4448a50b105b1224cc9729e579b6146a28518db49c2849b09999e548a9a5231c49ce330431c15a639966b8e701f457a52504a1a7a16628a2c4638d70455b5394944a8269421e428c990c72a4b49491651390a32a5250b326660853c25c6b97754d252b651cbe96f5a4a49b624c06f4a4739465c8e333435c35cb318e314e506397211214627c25a4f93925cb926212225c628a101b4af92ea79724ec93a960b913e5096265816f2454b26e25a52a624ec4dd27286494549560b08ab57c71871a662cd4b02e4a90a21fc1ac3f88751c4a41e4b916653c6752c52d9f18ec58a5843ac25a83c8c715a10e2e49389f28459a5e15a3944a8af9564cc63b220aa88752c252a58ce6b4a7a8e2969389792a64463906618af129334df)
(br 149
(br 97
(k 6 17 0x5c95131c968e31b628c28c5099a15b1464c52f34c658172978d656caf80f6b08e3252a593b29ea387709f2be56ca792925e23d5712f67c2960fe2ed3b55ca78a325ec8853d4760c0a352441b06938cd12731cdf)
(br 105
(k 8 19 0x2da12697a525843e8a124e1ae4bc4c96155c4f4cb065252146658ab315771be4b809530a949450fa15a93ada4ecd785052924e9e84a4a15849702f95a6b83c8b089e9966b86746b8472fe9e92719a4784c8d627a32c7d16124e508ab8ad2546d912ad8286b08a185698a55c21ccb4f57712d28424428c224cb4f4568990c512d24561062922264790871294bc81152043a52504ababa334ac96528a18a96942c28978a30cb4f411eb092a1ac3eab6528c68979530d628cb094a2764bc518ad2ee4784b95614a32d2712f12e55c54c478db5bca38ad15349c2825295613e4bcd756c0a2c28b151424cc7524644b08ab26a51c9e9411b652c5052913923c9d81852928228cb185198e978224b525e25c21ca518e49c3e85598a658514a1276254979be988b28b0a5e14b25e4f86f4c4142594588ad57cab0988da4bd3d0cd18e55c9789724e18e22aa636cc1)
(k 7 27 0x13609b50494a4a2520829287128c4496e2525098224c58949276066cbb965535af23cce979129175494a108912949454d3950420c52a766d99a49c988e7156182638b91ca3146f8e31ae15513b284719721be528a792e1be5d8c118e2925a852cdf15349c608c712e9889b1ae36ccb)))
(br 147
(br 109
(k 1 0 0x0)
(br 113
(k 6 19 0x2f24a9beac8418910ce2ec3888552c2fe2ecdf33a624a695359c2762ecdf2ee51d57052c58af26fa4a4f430cc72864bc9c89795a304678c5)
(br 105
(br 96
(k 5 9 0x5897f1835c428cad2ce5645fd2f0478ad5fd3d1c326e50539)
(br 101
(k 4 8 0xe8a69424bc03a448ab0fa9896d0c72b4294c5)
(k 8 20 0x20452c99942296ab941151157504545694f42249507b12e15654ca128c1562047d137284b115b162638ab94d1225044f45094928210a2924f4429331a55bd4131a27a2455d22569141044a829e94929414139ca3a9a294a493d18a27a4794630654c94a622a25245b5414dc63a862a627a2a6a483d8949224dcad15325d5b14927a2b54d15318a50ca313d2a659d310a933d390a916d15114aa193d4a42a24c8c22522924d4a89432b44d4a491e266d894218a488264bb27258d310991522d25444495a2141d456946286d8815a9db1a2c64d94b13556cd882b5692ec2f22d256b0228d471ca50854833c8f29a5a5810a191e3149910a2882ec7294235c4295118a1295b462850951524ad18450cad922097264a68a114614926c67c8339c59c58ca4b765e5690891ae2455b16352d3154c50c9898e06389b1ae284be8931124095a58815a9ea5229a479a72fa524b193b16927a525335052f)))
(k 6 21 0xc71820a12861423c89b91254c4dcad12526424c4da92659392522a4588b91864cce518a2962c408f5f46ba762449894b1966189891226430ca902847b30ca99372765c94337c31ce706f98628ccd))))
(br 151
(br 105
(br 96
(k 7 16 0x448326a28b54f49d94f16526a31c9b4e4c68a79422b60830cf1416155f1629b820d8553d8d15b564548a7b360c753d330b35fc166bf95714a9e95a0b28fa9ca621421f4174ad0914c423c9889f19e9b85a423d33169514974f4bb)
(br 169
(k 8 20 0x4494315d13d292315852865294f09e8e528e529354dc30c4b8b10c3224810c511214328a528b1615930811ce06b2946f92235c4f86f9762da4d44098331a9b8b48e71324786509317635c3f9971222b9474c427635c7311e53c0f69d94f28e1cd3710226cb303391e53c6b8df33e25c9bab615a678b19672aea684d8cb15a30c7298e1ae1ae44865d852844dcc514d5252d0679420a1184408f62443c8508b0ad6b48cb0c993726c5849999353ca893118ea385145907b2543284797513651c37c3d8ad2944c54519e508c52ec2b64c5471964b42844a8c52ec9f0ba9454f4968c54e42b4ab8c991237ca59ae39529)
(k 8 20 0x1515ec30ab48c553c518871ca35d291615acae9630629762523947b5141ae5da5a09f21c6b93732c2042cab192d5142d218660c35654309b535665c728cf4dc1394dcb32d22949894d544a385094d26e1ae98898a8e314678e54a54b096a9628e27a55c4c56935c9ca5214b4b45d4c29a94a4c695f1ca9b864d292c647ab61022b412250cad1ae31417650cad2841ec894a42c4948ca15c152b08bb23c1692b462a52a2894a5a06bb0aa7814a50a9ea693525a4f4a49329982444c85b13732d6306791e1024dccb20c4f467a8a29a5d430d3d35266cbf93910213d58d4508133cad053cad19ec696927a4c52903c82b8678ba488370ad19c17499152418988914e41329c8660f2142948d20ce1e40ba478cf4dc410ad08f1631fc6785152925ca108f2a44f09ba5230c951625d8e54ec2b451943162264c7)))
(k 7 20 0x608df05099e0ad1375145a9293945193118e658df0df38c4c4db2940db284c11c628cb093d2925045992518e39438ccb4b450438ccb2622d4639361965c8be9330a12e4728832a632c678db30c4ec1ca508912965d929172276619ae06089b554a794927a4c4e32864ec4b92514e2cc678d71b630ce7))
(br 152
(k 7 29 0xa0843833d5f2a6112b89a93365e4a694131a4cc9f16f29631539052ae2276b39350f22553725a4a4b194734c194af03e98233cbb17230c4cc2cc9c8910c2a5a52852aa62a632c4492552c4e42952d534948a69a66094136c6386393b19e494948a11862c46d9ce35c718df)
(br 153
(k 7 20 0x4e52925a698b10bb2b45b92509285b4aca4aa69412fa5bccd2c20a308f25c494b70a3284cd27639d2913250c698ad36c6f89496713d34c36ca113d27c25d250db2d44a52d0509b69b823c53d293345286da6e2d44d8a12dc34d411ca31c6f84e4d333c276698c71427398214d16628c6f1423943c8971ce2b46f92d2e418123c5189a8a32d6b4847966668c719e584ab8ad9be618106ac8871424ec5898237ce3)
(br 113
(k 4 14 0x23d391362bca08b527a494558c31724b49d8df)
(br 97
(k 2 2 0x56c4dd53)
(br 96
(k 8 23 0x9c92902a5451412c6ac8a0a721e525094a824e4479435341e5350448ca5549292d1530892cd4116336c9aa7a5b89494225214214294a4a4e42a6598a10b74a48927ccd16a2ac2cc29455820ccd2dc448ad16627a5945592d252578b136c4f49b0ad4e4a08b54ec4a4e513732c638df09d94a28ccf15309b19b2ecb5825cb35fc438668ad27c5a855a729e856ac2146af8a113b26e678328a12521d4db34c10e6989f2c6554518cd24a27a9d856976544e7)
(k 8 21 0x284e52946b9410e550c9f9961772849e8b0a7203c8ae2844f8e74dc3988f2645494110229e15a37c65a6e4ed2904f537314a79472922a4a1941102968a88b19371375dca5044a6e39ca393b2a2599350a398a4f5292d253467941102a58a394f0a5252505371392cc9a82ba5a33cb492225a4a4a4ab66981ec644b30ad4d44a9a62845a8d713639c6693f2822ec929621be5c85545b44494727213aac86ba9e9285655b2dc53c44ac61462142aea794714f534b71551ae9ca5a0d714f4a4b18b5a6e92a962821392445ca5a5353b33428cd326a50cdb)))))))))))))))
(br 114
(br 108
(k 6 16 0x1aa0a32e49a8c130c708c90ada4a2e44492b29a2dc16e9282384d9720d626c7d504d50b73142e4b12fc6044acc135c48cad05faa22acdd093a4a0fa5f8c515a374e307086aa4a29cad11e314314c30ab2e4db)
(br 100
(k 8 18 0x14e3ace70398a7284bf0bf1d6a688511238c28c5f8eb048cc728c598eb50caf9271c25c84b42b8638d638c4c9466e89e88914239cc10eb1c66284388d0ab04e90e4786f14e62826a5dc9d3145f07198a51c498e22fc1c5610aa28e4ec498ab1471ec5f9610e2398eb14a0b313a25c60823d330de25c9121c4d4a2955294244bf16b29e1454fc609262ac2fc55a663147328428412e50a8a23c628a4982142314ab17e3e99624212607314a9d942658a293e2561769ca462ee538a49c206532d350932fcdf)
(br 110
(k 7 18 0xad25e4945b8a102ee9596114508d4ac7117723c5396e6a46f4c09b6948d7051b0231ca2a6a1a91f40fa92b3e5b45b533061514538998a339c638a19ae9c982092a529597218e1c4ae8992522cc488a10949665243b8c71ae60a463ac2c2928ad0611425b92f26e50ce3)
(br 98
(k 8 17 0x5597224a4ec47a46514938af0ab1367392d17e2ec02cab24089d0971365c96e12313e4ad2515e172908bf176518890a2a4628cad3844ac2826d827e509b631c4ba465c8bb24e2bc5fa7212526c999960ad06526ca284d8a592e4c856aa637c37ccb17e40829d430bf4cc6581e47b19639c1943c85f25c991224e85f85499644854ce148c50c1e4918771364e426c9795b2722449728c4c8df1125c89195661891850c92a764d86598614228cb90a116c1425c887093942918de14130ca78711624ec508f214149c8d17e718eb)
(br 146
(br 101
(k 8 18 0x50d3f050d3f1432cc991595252f1b638c1fc50c225210ab38ca889da969b824d3b4fc57c5f11e4d85ccad86aa7e4d859a5e186b688f0ab58c08d52cb328659c478449421863552d08d1f4afa9e4dd3309d8718fe53ca888f27e9b8af93f4cc5b92f51425e4fc930a2a5a2d54314516a558db26e2be2969f825d771451aa9f84c92d1cc5044d92f29655ae650c9ba760bba7650ca6a820ab244b526eb182c826ca087f5cca105aae65154b1b60a1274b7a864dc58ca595631817c9f87711e2442448952ca19372cc52c2452f16b57d3304dc990fe524a2a7e51c6d9332b62ee58459a5e618545731664cc2d45152d2044b44391e16a6a8998a587e21cab13b4dc7d49c57c152a58548f6558449262dc618e32fc0b30f2266a48a92ac2ac6312f1565bc9328426c49827a523e897a862f2244599432dc26450c9130c2a44093336ccd)
(br 109
(k 7 16 0x50426d214ec9692305389b28253d372526184d956135234b69661660fe28ca88a92c6554ac94b2824a4919565c8398a6a6e2669785cab652c9d823d214ac4bcb709ba6623c5995a48ce70c112311e5c865152234378918b32841bd4f33448ce1)
(k 8 29 0x28ce71820ee0c110a15d5140f6afa7e56a4649cc308517c05054727a4da8a5ec5a9331462acc127c25cb912312e978ab92323c28a4f8c32464bcb314524e2ccaf12f2ae28ca70c30b94bd2104cc6515f5041f45926c26d231525b93b0ad1822dc5c89b39c2dccd14270816aa394107913724491ab2618a0ada282244908bb5142643da4e53c9d848c4ca76468b10c3304e30c32fc15a28217ea585fa8a55c4ed9327e0f2999262664d813e9996e3d82e53317e4bc3d8c616e5585f8a2a8229caf94758c5245157917e504ab8a948ce115e2ec608a598b33a24e304a09554ec918388ad2bc1f4b938c639aa1233846189382e49148c5f8e126a2dcb310217e548708b92ce58838d2323c38ca72761c27392115a284df)))
(br 101
(br 97
(k 8 18 0x2c25cc4fd6b4cc2fa9f88b272b49770be15229696a5e0f22ac63cbf1325282242ac1292447f1eca94cd531c636c2fa5b4a9b120dc52c938df1ac4b835896a7e25c991b626e71af20528d649c60a9636c470be8a98febf8a98912d25eca2a962b26d8df27e38d5501f8974fca994707912e26e449534bc27e9992f12e0eea49531b63784c93a1822b80d47717c03f4fc7719c4fc2b49906b194144970de524aa89fa8a36ca70aa8aa4bc9a89b93f2664886da5a12e4e54516911249c9fa9e28a668fea181cc2244b9561512ac4b8711123f89309736c1fc9a9552964e92214b4bc4bc7714e4fc1e49d0b54dc4b9321be53c449825981fcc125e37cd7)
(k 7 25 0x4d4d52525146f88f2662cc558652da09b2854149c284bf5244ec998a10fa1e4948a7132668a51d6132284d713b09a9420914bca99410e62cd4925a35d2714a1425f8eb5844fc126448a98274910ca1b64d8c124ca10a135c398b349c528eb5542aa558aa8d74b4a28eb14a5689383184bc558c6524399ae4cc518b328456a6e1ae149252979931829ba86096a6e1e53b17950c468bf2923ace3))
(br 107
(k 8 15 0x4c8ad2726089c8b548c2b5294dc276a092f2a648ca192915a9e8b905d8c1156908a18c14e416648c5aa42056af29095d2eca08bd95658829cad1829493d097a422445587f2e52b0b3137112264538378a753c1c47f1be608939614fc4e4134c148c0a5275430b524252d5325230a6084e8892452f12f091085116295432b4b930c2864ec27650d5928e568b948461893038a422b4a496d27a9785445c85c922574908a126461a460a7176a1846a46959c60c30a11fcc28908ca91891a7e1729d93d1233542646198229cdb)
(br 109
(k 8 18 0x9591e15699a5e6694f0c10b31371dc286518c125c2cc6b4bc5c89b30c50c998b313655c9e8b727e5349492b39c4a459a6a3ac2b4e10a14ec1565c93b0a08612cc5489b33411a668b715e4ec4da66276bc8e11d626e39c4393912f182598a317226cc348c15a5794313348c59848d65156156a79432e42e6918975541665b84d89dad64cc53d5116d4e52b13328c9b82dc2465bada5549aaf25ac5192f26e4cd4339c2564b85692f137284468b94ec4ed6d0ad142524598aa8ad534ab4b47581dc6091a26e5985392e2be4d8b930d21)
(br 106
(k 8 23 0x2842acb929627aaf95328624297935096828a459332e4c8a425b4ab17655449c5895a4d4668bf48c1729084885ca42939355242844841729ea4e5141f4af2c2554e3176a08918504ab4f4a496115a9d849c9328e4bc2ad234ac484719823ac12e15d069162c0897524a105249324650ad20319169d89b2c648c938a090a5c97e14927a5f9791492a4284b71369a9591d62b4e105244eca49355a412ea494229649cb19234f4bf25e564e1055a4e968c717630489)
(k 8 25 0x1662ac2ac6b2ce1bc4d84c9331022249b9ce2a4c325623c30cc114e1866680d6918b32b6224409865f812337c790ca07f10e22cdf2e45a87d13629c9b85389b1be609862b49693905c9be53d2111a22450816e97972172529590a18b916e508a548c578c31d6638244df0df2e437c670f64ec478a329a4e45b95b29e1bea48c72fc29e3ac9d98e4dc5188f12f2b49092926649ca69391562fd3d0ab2462cc47a567182924d85595a90855a823ac1c44fc30457ca297f48c9789795e38835947246ad8608ae568224979821c44ea9225225c1dc710c148c9a93f26c2f812451a5e5398601493648d3d2525b82cd2f4b46f816b2a644a926f9332b61f49e97e3345082dc479272b65f8ad2864fc30d232664dca093b0971662252f2e4e1))))))))))
(br 112
(br 100
(k 7 28 0x6d91e21c9a8928cd2dc4d55518a0949213ac9396e136608d327e29d3d0eb2fc01947710e9a93a1d49b8b0976294a0899a4e48ca115b1c44792111226a658bf02a561204b692f26e2425d94e5540894eca711e48c2dd5317e9284d53317e2dc5184e94e5c89b8eb112568d937c6e8e7)
(br 95
(br 98
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 115
(k 3 5 0x12326648448927)
(br 68
(k 7 17 0x14ea29270cd4cc908a927a2c4948558498a88a897212eb785594e49d232c44bd6528a0959721cd230de21c5b89305ca564942c442aba162a99565145742c64597548c438cb08b24cc796729c15624ca711e54c39a92a385749592105692619421c5b956a9af21564c5890b715225c918cb2e5330a3a624ac939aa1164bc2e53328625a16ea49312ac524931312b44c5250d506d514b34a4df)
(k 8 22 0xa31562e44a9be1331214a4d30559a249caa96915a524928244ab2522b468868b125153337c54ccd172498a902ce9996e14b26698a8e28e518949526f89715e2d49d86f9313ac51c9294909a4c4cd1752c61cc9987914754421454a4e266968af16a4852327a5382dc4ad230794cca70df2bc24653a5a2529389116a1aa6685ca424f4698eb1669781242dab492515a3482ad232623544a855492a464c44a95a06d2b4578970bc2464286d5ac9a8458961ecb90951642a62ac6a9330f64d4b9126134928928963442a8751e4df06f91e354a496a2445486a8ad1292146f9a63acb1)))))
(br 111
(br 104
(k 7 19 0x54c2b4850a490a4e8a89022ac2b45797217252455021d2b0bab16938cd2fa54c49d4b4c4156958b94849514d24e1262b5215942de25e9893a2c43a83da920e42bc10cab224262b492d13151d5309fa425dc98afa0854b498ac212348493897a6225ab0890a822421cb3224e25e4492b62429e10eaba4249ca39615e42245912715a4ac214978a394652c58a5a11210e35a425caaa2422d249d31023d215a497a460e4248592925a8d5)
(k 8 24 0x142137294a291234c518ad2564bc16f4aca52b6929234a45395504689f32c9b8a5aa64cca49410ad4d4142998a74c417265ace1964cd2d1374949592f51c1474c40a64f88714f51c51a522ea4a99648c9792b27414213e56895494b124e1120a2a4a2ad4729c6599a1624cd21051d232924fd3325609115693858a46949aa1aa2b415a1452b52f0f612e518b31752c4ac8ac87b20c4dc519591d5230b14a412f48caa933252539474ad31048898833a6e568568e2146b08a99060ab2b4b948c55c9793b28e53860d234ac4ad294d44f9b211e166448519961a64bd21131292998a9a4649cbb))
(br 115
(k 6 15 0x4bc2bc484912c630ce302d9622ad470b12242bcbb15d3744f8618af1c65684f8bb4c49e98205d9c651ca493d304a9)
(br 91
(k 8 24 0x2b4928dd12b2c65149a856ada1631ba9b8a325e92a525241aa24c96a52a3829e2ba25490b1a4d458c9f4a4cd89a92529a2554709b8954a52b2242c64958728e4ac4aa4e9e814a9e9964d4a692b2da0af2b5372920cb4dd2114711e4bd2512f29227a5692505f23d271ba5d9a600ae418dd2ec959424844a9a65a89d027a4da6e48c4a9290dd4bd2130432c4e8893340872243c9472666694e0a74c424d2d0ac9aa4b4978dd4a448c938354a392658c97a529e8508658d54a4b095529a4b435466a622e49d0aca5a5d85ca427580895342254126caa8950a09122a525334699b605d8de0e257a4a48cb08a11722b4aa9292624f4908dd38c1461aa29e0d6a98d52ae4d475554599231260c9a5a0e2a2a5e48c499762b4eb28e32c7193d24a36cc5)
(br 87
(k 7 21 0x26e3446d8d90569a63ad430a999a38c6c8eb02ec8923c4f4d134c2ccc30bb12b2b6484aaa521ec4f88718629c719231a23ac6c95a15b1834b4eb13e4fc568b324e4f46c98a09e6ea5e14527a4ec9b859a52698b1172374538e318a36c26e6d8ad94e66a4a25e2c4030c4b95a525214b45293127a97976093494e31ba3acc1)
(br 83
(k 7 31 0x32ceb12708b13a659aa494618153554a195d3549d828a09e3887d30c4494b2ea6a8d8aa62c4a081aaa994d30c98a5e9a865a5a4dca49270cb2824dc30a4a2a64bcbb51c12551ccb5bc0c292a6612d495212ca3accd0cd24a548598dd25a48c979252d47189e94304c5212ec62a5e6c8db)
(k 8 22 0xa38d312222c98933256334d50b11b25446e8b30c34f41266992d182554958d91222cd2923c2c426d3324e4b4668498c119a4b49391e928668d92ac2c64399648435424ccb1a6364eb18a38c030d2f51c515251822acad9211c632ccd0cd49c8f27a19cbb0968cb096aa6978978b11265188b1b24793336c25e9084c5331a2494b28b111226ccd16609e9aa6c86f11e20c978c10b113f23c3e88912518220c5097624c4a8cb334c30b106352f0ea49c378a32ce4849a87b16256a5224a4a4a786e8de4f45892114f4dc939263645d9a605ac4d583314a993327a4c52f2865d8b319a354659231a675823d251a230c3445594632c6c8d336c970ad06155d2b44dc51a4a949431964b41e46e8d33ac24a699274cc4cc6b0eb274354b11c6314314d918212e34c2cc629b2618304eb2ac5d85d8c315a23c6092529a2ac659271522d4758d34849f))))))))
(br 117
(br 98
(k 8 27 0x12f1921ceb59610c955c5992125a0ae518a70af25e688979b225e718cf02a20de34a561424d89bad62620f2959c614e0f27189b2d6c18a0af228a14ca7a8e28a5299e15e6495d2ca55414a504cf1565952d2be51896a5e36433cd107114e344439551764a4908b31a69aa720a7a7229a4e4a313938ccf2aa58c26cbb18e2729789115a15f28cc90e312f4c4d92dc4e44e4678c720c12d5457314c208998a88d617c419472ca5685057b322544a2937292ad890ac20a54e4518648812ec998a8ade56ca38c74ac58d291392563b89c92d3442c4b337c6e82dc6b0a3955484635412664b45d92b14c2384857f28e37c56d2f1810b58791362844baaa3a89896e2d62665b8c724495aa6948a28b125e4cc5d8d21760a751cbe88109b2449a8bb14ca90790b110ea38a90ea252488ab12f2b4d31792562ec594908959620925d8b74a41629095a5985b8bb364d5)
(br 110
(br 108
(k 5 14 0x1272720712a249d6b0fa34429d33132a184ca5e5f89ca6a4dc29d23)
(br 83
(k 7 21 0x147266968b90f214b2dc6d95d27e544a49451394b45789316628c9a8d54dc9489b9272722a61169c96e4b46a854d2d25250ca48c7146658b34f49182525189683f92928cb112756c29a4682483a9465889f5440de16cb1304574599431429e85096a6585697e4cc6d89c9292bc91a561552dc50d272ba4b49a93f2564a49c8a324630531)
(k 8 23 0x4cc4598e20c6981162ac3597f10e5695531c6d835483132578b7146a19232521462863582dca794d4f49193525215a988d51463a82e4aa98e27c9a8d315e66c9192913d5c46d8a31fc9c9360ad1d45b97e15a2924c49c93326a12a9498228c5b94f27a598978a4a7a6593712f09525e36c439392ce4a49e93627a9692305ba529b86096725a2dc9b9662522d4488590fa264cb24c0b332c5f89726e48d2926653d2b09691636ca487d12917e2a4b50bf4cc2fc25a4bd3d29265af2027e234874ac4f8b51294d5472ee26c5649c94959ccb2ae36c5589715eae851c9599625c598a9156a785fa6e48cb1)))
(br 149
(br 109
(k 5 13 0xa74e431d2f12f15e29ca793f2824ec9695a2cc2da48ca393b2625c4be95d48448cad39c608bf)
(br 115
(k 6 21 0x1291062c42e2b4ae66f87b266638af13211637cad1362e44e8b314e0df4a4598bb0bb14e2cd470df4d44d494a6656cd5060a7a26ccd24619a678c9)
(br 113
(k 6 31 0x2ce2a8cf28a5dc1be29eaa9592925344c9410ea1bea59962945a86594e4c4949331554849194551c9e832cdf2fcab8af27e18333cc10cb4bc9b89c8c114a4f45992149c6c8c9)
(br 101
(k 8 23 0x13528e4a4588d512931c51ca889694f27e538ae9aa1762c4df0b12fd5514918e978539332aa0bb27c14e2c66a95527c4b83f0de54c43abe4fc3f84b8bb4bc235471f45f8c74f42923e9291be31d230d513e276938df0bf0c714f18ea3a4e354654df5542fc544c74bc2d41fca898e56cd693313a1e4498a725a4fc554d51512ec244df58429c5f837d47176aaada19f2c2638df48c13e5388718e18ea385397e4cd3d28417e4383f92f152184184a888b1ec22c7531c27c6a8c729c91821c7f2ec35428e93a5a4995a04584593227c4d9352664a8998ea638aa9624fc54ca393349c4e827cb11af48c5995b0654ccdf2e42543f9330a31264cc4cca749c12a106938755e4a18a914e9f85da6a1521264cc318a3286938bc8a951cb509b26a2aa3f8c1504cf)
(k 6 16 0x31d2924d531290e213127a94aa65989884692a1664f53551c569aa10e9782d5294ec1aa292a393b4846092d1be49c668bb1a6508b9246166648bf)))))
(br 113
(k 7 22 0x32448c64931242978a715e24618d13d5c464a46554a48994bc908a72625684bd2750c5f85fa7227a51893856aaa4f49485fa422549b94536460824618e378bf1169787d4f4539961461fc4b4af34428e48c97a624a4909371372fcaa9331966f8a38a38a39060ce37c9c851cdf1e5590df1d40a337c75022d8727666c6f2e63386f906ba89c9621a29e9671392fd2708358c49d332aa27ccf)
(br 104
(br 103
(k 6 11 0x5913736c28c5f0d61e4b389c8c14f44e52109092728c55cdf20c1beaa8b90f227eb1821d2d1b610690a721d491837d2109959c9f29c4e4bf)
(br 152
(k 7 16 0x25a4f44394f0bf0cd28c918c92fa5349ea7221429d2715a24e6085789b90e9785f5212822e64845557d1734d451d4314f48ca70792725f9be169484525651654bc1c89d09093a4c92d0b349cbc897a526a89f95329250cb597d26a1eca692325227a608608ea354e7)
(k 8 22 0xa383b97f14756d7912a5549a8254aa94d1325794b0f22862864bc5e52d0614d424c9905b06920d292bc13c579660630aa1ac3e8b317324caf1fc1e41a43c9535249a9292ad2135420c50c9b4f418b4bcaf0a195e0ee6d95f12f17c4bc7f2ce2849fa5a34c59a6e49c6681471a49a8ab14e24c28e34a921224ca426a829d2d282524a19350be5989b26e1352acb6818cb5883354af16626c53a5248c6693d21c2bc539272461b6358a184e5574a4af864894a864d54f24e1fca30a72ce608d539c39c4d4a31824bc9f05446489d14e51c359464d54324e5f8498968c94845e5272762ca97896a465a4ae896a9a54459d41052c6b176ab9271aa254508a71729c93517e554df)))
(br 106
(br 101
(k 8 21 0x135090a9254c2ba4f84f9761264ba5210253abe4cc27a09f28a24424d474f55f4a4a593b1454b42a4a792d1e42524fc3ca7a4b497a4203f921152949261265b89494e0f258aaa027d554a54525a93824ea4b2e20ca39894cca11551644f45d8a70b71a699899a4e2429695a1472b56d0a38b4a424b4939422ed610244538b112462c292669e96704b87912294942624b4850ac20922444b8949762743caaa04babe5d89d13f29c4f53314b4d45552752495)
(br 86
(k 5 12 0x49a92265334852f1314f4a381f44ca424c49e92d2ec0fa4c52f4ec6c8a7)
(br 151
(k 2 3 0x15e9089b)
(br 157
(k 5 11 0x9d1662ec6c92d24e03889527c4196609549cb10ea2445d853c7d33529)
(k 8 18 0x4cc94810627aa19762869489d254a0a422424cc1ac2d641854a669094d0d41c43069e9434a4b09791295244a4931323e8a38b21330d65243e9434a41f40e299893055976a1a522042bc994847392a1ce28e4c8998934a4a1a82538a38499430338a624d4713d19a4194e1ce4d854a6624e09329c9f1062445d94719a94a622a651ca48a7a620a784847d14e2649f1249888314722c574cd04993e304b725529087504164484588791a4a482c45d8d91f4ac8558e21763181c49514e3646f15d176176282588d91f48704f8fa4fc4192613e5b9314a53d0a1a522422dd470690f255440a6a4c4e72cc14e4194316e14c5984854315f39cb592712625c4d829c5313618c3049316a5b8909be31c28e3389316e49c25c608cd1362dc3c8609262d49f0b228e39c832cd2909085496e37c6389096b26654c4d8b72ba4dca49664c42dc5245555327c9f89149d29534a1)))))
(br 103
(k 8 27 0x1954cc0994cc5aa4eb69912fe0b71334dd270a39be91849c6c8992665b8a328e48c6f96b29ea1837c3aa462985bac2538428bf29ea0819c5fa8e3b82dc99851ca1a4e4c97e1aca792a0b726e584a09330b9a729397e1dca7a6a09b9be15937d652e43d827cdf2a250c469610e21ec4c94e5049a8a09794e45190656c0a9b0e939462649b96326606b1d52318220ca10a69392c218349d731574dcbf09b9472fc4aa8624e4cc41942304ad94f4ec1329c8214992462ecb71824d8538a68a10a88a148cad96b28648496a6e0a506e91852a6e5396e4e4608608834ec5f9b605649537cad9270a32848309926c29e6f93529c5f9ce24627cc49770f62dc48c1ad27d2329c5a8b726a624bb96b0f6a38458a3973123123146b593e1f40aa4193216220cb5194998bcae24e456c0b92c4832e2b58590f61d41d4a709f4cc9b0a396a57cb38585814cc165792fd2705152351caa95f50456c9987737ccb)
(k 8 28 0x2cc6c851caf0648bb15256826e468918ee9695e24618e2669195a4d84caaa3342be9b89b0c931c379334f413663854a9e48c974bc9d92909b4d409b0a195a91a5e17c9a98e418638fe05452331d2f2764a49a92a21c29e918ad0ad26e56c53d352524d96e2664b44b9421412dcb305b857cb74d457a6e539b601fc1cd332dd2f26a574595572826d96112f50c3d89913f4e4518c728e4dc938cd2fc6989784e89f12e53d3d28e4a49399637c4bc2ec53c36c36d5d29e5049ea8690a462425389ba524cc938c715a2cc5f83582bc9b16b12f504ad1d43d8992464cc9e85ba5228ca19393244d4c109b15a2ccd313337ce7))))))))
(br 109
(k 7 24 0x4d9432b44c99263863a6618e5489d27e4e42d256c4c9310a78a3a82194a9a526a93914b26a90892a664ec5bc26c57ab62de09b4e47f0baa7257a860990999664787f59d250aba864ccad8494b391e9c8599575bd47092953284548b91252bc5da9e053c4955c908b0859aae4885089750c0d6b78fe29e5491e5b81bcb30be53c5c8b79366aa46738c72562fc679a61ce6e88525a304668d9)
(br 115
(br 96
(br 113
(k 7 17 0x7f16a047b369083788f28e5555907525627e278fa15e13a538c091e5fc3f8958bb12c23c770bb5756730c29c1d4af10e31c9584e887284978ad11e54854a722a24bcc9047986928ae8c924a9381f4c724a5b8a395f0954fd43)
(k 8 22 0x14b1465644e9472862729e9210c71be2b46e91635c1334d427e9ea621069099a5442acdd1be35ca704cd353346f8c70549566e8951ae5884aca713328e494484831122424d52313d4ecd513b2843549587f15249c9b9434e424a03f932a384ca7aa18ae92722c56d871592a6b58a726a9c9ae1432ba9c93709c9ae929691524ac98aa228e13529ccd52450cad1ba37cbb04a91e296a38a1ac627c418cd1710c08a29a9370fa9e85193519a354a6a7208b23c5189c94e2a24193d19a988b49ae6889783187127a2a5353242b497851c5d1622541bc8f4ac9d84799a29c5d89a8a9a56535670a73742b45da8637c4ec9b8a99594fc979ae6180ee2b5372ca4f4bb0bb15a4184a91e10609a93e9b8df19a1acbb13723ca113d35c07323d37344d3))
(br 105
(br 104
(k 6 13 0x488c90fe1390a693152c9ea8e28e3587f1475c52506b35c1d49c8a348c8f09f0fe12a448a510612a9884a91e095146a78d62626b81ac518358bea788f2ccb7)
(br 103
(k 7 15 0x51ab6040946ad94911e5b4b349c2cca7972056a4e5649e92f54d37137282146508569362b6408359729184f8a08504cd87615aac9462e4610a784dcc709e2cca320c4683490e1f4a10569395644e43b24e1f47b0a214629e2f256ca0a5e4dc5aa725bca292324e40826c810812b428ca123cc9)
(k 8 20 0x3249c89ca6616f3364ecad8ea282999534bc24626ea9828e59a464dc4fab61ec3549b15616e9d8a9a9616e50c2dd75272938918df48463a5214712928652cb749c9c92526637d51063893b1e31ec2893ae2485292f65ac9d93729648d2f22449c4a4a595326644a7a0a59224c4a293d2a250d252521be5e40ee48a864cc51cb311235d212a64ec14329ea989f26a9493924a24a2dc73156938938d72a426e01d96e50cada6e2fa4e1ac998831665085bc9b0df1944a450c66936398508df15a2bc5f0a78df15a524771ac15a19d2924229ea28ba9be598c68578ad1365e4a59221222b6a091228a598908994a4549aa0af35416d51cd526c398939312ce4852959424a2b4491492ce166909aa1dd3348cbb)))
(br 104
(k 5 13 0x13903d9329299a19a5182bd431aa2d49d27e19a999312c24a4a4951)
(br 111
(k 7 22 0xb312326e1aa18a9587126e29c9d92724251d2926a1cc9293119a31cb113b09083c98a9587f13a49c678bf2769489594526a49c928bf19a1fc4e9234cc2cd392e45481551ec599314cc48d5b2a25395329622c9d94324e2ac4e8b119e51825648ca115e9089505118e589760cf56c264b312b2e4a7856c5da862522e46289d4ac4ad2f0aa96213a9792119e59a462fcc3)
(k 8 27 0x5bc998ea5ac9283aa821125640c244852d2915a292488c2a82a884949411e11ea485117e488928a08948c24494912f564b715a1248b1411542bcb519e4d8146568504ad2a26497d534b59610c90c9146a887b12715a4885698a15a16a6496e9785693b27e4dc99812247a4e12256a5e5844fa4a71816a38c4687554425e494565412245a8e32dcc90494b7324a10f60614b7324479790fa2d49b1254ad290508915443697508b38c9f89d28caf9334e44bc2bcc92a449424e718952b4959392ec9889792526627c9c8719612722a451976908b10ad0a94acab31c5c8b318648c05ba5e4d4c911e4d82649b48c508a90cf2e44193324212f33c9d8908678bb13a4c94914356c33cc948c15e64a721922ed330c92a413b14290853a72919725189c9251aa23c3d8831522e490a5613a1aa494a48b914658898a66558a39331431474ec959322a42647b1352765198638ccd)))))
(br 110
(k 6 27 0x538568f22d4e310a1c649ca32ae5f8718234bf28a5695648cd926a4b4578c31aa33c5992924a2dc658d712e34c638c1)
(br 111
(br 145
(br 113
(br 97
(k 7 15 0xab9560854c42ca255bd2c228ea09252744ec5753128a0675144290e0ee4ab0e1474ed5114724e9fa9624e2ec4f8712aa51c2545912720c1564890e1474c4a18bf8d5a4a5b44a91e32c49cb313f55479179262548938832aa5cab22664c49d898a8e2769f85a8b29222e428422c952ed2748449c21d4b2d6544bf)
(k 8 20 0x13e3ba62978ab01ad31344509292e44c49c9625642e52103585d0f22426aa622c4910e61722549292d2964386aa8a2529d84dc20c8b53c1d45c8a726e0eaa2a626586892f12a4844394326e9381729090e6389888725650c928a125e262a594a03ca6ecf821c5b8b54ac39895922a382641f9162ad432e606312f21c5b87f4aca58ab14a04a92114e1275e4538924587f0b6a423c96106b1c4870d22563993750c0715b44193715416895244ad0268a38a24a86d12b1962c8470350b23284a81dc950fe12c2aabb8ca31d8b0775ac24432a5615a49d4b50c50ca504c89d1946b2e42f29b8488b794a5b852ca51c46583994e196a385d4a52e53105bb022ee4dcab0f613f147514b14ac27ebbae21ab5bd31494bf))
(br 104
(br 106
(k 4 9 0x262b48d22d45a47924e9095e1622fcb9)
(br 149
(k 7 17 0x28c9f95f34e0bec585197e4bcbe85c8bf4c46694e0ce584ab2de29a504a193f2ae15ea785f09aa624188f0b925a2aca70a73345f90e2ae4c45faa60bc95e2e453a422aa2d25a85e4b48996545a4b514e1a65ca429884c8a31562e45389d2fd4713f0a3242558cd12d24253498844925316428bca6a2c228d550a31644b4a71b25c82f898906335531472fcb7)
(k 8 21 0x9c865595612422caa08a8a6a1424bc9693528251d5b1793162c250ae613528419ca72fa574c594d2de4854f0cf0da2ee2e4578ee2ae4886728e21d43022ca753d5519a28e15e0b926a9785554b0e62757d20cb094e10ecf8b10b948429ca11a63353102caf2282a18a3a4249c1949a942146cf8ab8b7644a588712a4c4588cd2aaa989a86692729cab057d7f4c49a8aaa8e4fc2e42e55553c554590d626251c53a8649cb28b52fc139154282938bc96948469a9e09526abe94d17252cc2a862f212a9c8b92fd3127e55c8f06496919ea192d2665f49a89aac22c254c275695046c841a72296478106a595150c588ae97129d310a73342c4116b893a28e328af9472ac3b850cb986751c54d5f23c5385c96e5fa4a0cd4c4cb)))
(br 100
(k 6 16 0x3a8518d61260d660ca2a82112908485530a2aa25197756cc50750a31aca70329465089c86b2c24bc4e9721ec10e62821cc52a65c8a732c56cd309d11e0a3544b78d618a658628821943b94f2e65846796514e5d8bf)
(k 8 29 0x29c1066c8c32425dc4c8b10ee4ac4b9272cca19371420294a9162a2a4a2842b29285993b1b24b89c9422a29597249c908ad895161252a18b91590511225c8870b9484564289524186504191652c5893b13b13f564b325c1655154b28458c595294acc30b2a8651c2f93734cc50b30b308b033834942a3a4258c4852b1474b45655b26a588908a98a38b4a8a27d2b13b19c9992719d4844ec4587f2cc969632c4156575313352918a33cb928224c2c4911522ec0b328e4c4b12e428e5798a254ad8bb12633cd30cd364314c33540aaa62504b11a628c484a727ea39511b24cc9297e07902cd5924e3c9451a6102418a28a21954330c6393715b33c2f261a5653c539311722fcad02e4549862245886f1a6284c5060cc5544949472aa31c5393f2c69593729e4c4cb))))
(br 100
(k 8 20 0x17e24a54cd91722844f8bb276006c5308714b14c57544a50ad09c8da4849d973535330d60b905d56c35aa24cc9708f0d62fc99a7e1372b4b995b09f047aee20414d4d12c9f95b52c35c578a31ac54c195451412044b8b6498408a295e2fc4f850a6e2a24e832af21392425286b26e2769f94645803e20c239532744f8af26e10e47847892ab6489120aa528508a5242329762ee6982fc913026c98a025aa09812b44b4a71a62ec478b916d5b14109f95a5b4c08518690e22056b0ad34d2f1722ec6b2c24843d99e0b922c4b4811a624c102248be172288b385789f14e22cb91ae2b6a98751ec1ec34c3d9272bc34c7313f2e42993a1020a116ead9162745d91213f50425a518892bcaf8b933cd112d1a22445088929a2940e257d4515f5c49d8af9423442e25149d14a61467972999530890bb13329ca154413a2ee5c912112528298a88ca5357319e29a9598a35ccb)
(br 113
(k 8 28 0x1a2489561864954128e9892d0e61564a49094f2bc156504378a7ab24e42dd3f0d150d2515a282a389918110a55c4e94f27e5652d147484545311124a4d712d24250c8d1252fc262439492aa4ec0872fd25252489412424b4398af4bc2c254cd74dc2344dcab2e41865585597235c9292f4cc1452dcbf29e4ec5394725a4849b8871862e52b0999861869892d0d74a44a53b1774dc39827d212e49792b2843429296510a244091494579564843992612c2e9470d52846193717e5f43795949c25e0a38931062252d12a2457512760c4b52f097a4aa789794f0862549da82578938ab52cd1186564b506508b254a5)
(br 104
(br 103
(k 4 8 0x4e49090e32d2729e25a57941)
(br 106
(k 6 11 0x9892b2ac4c4af0b90b916a98825a561265592726a5f849cab16a5d82389324e284418959472aca78969ae0912ac245491321d449a621320d26b94f2ed21)
(br 152
(br 40
(k 6 16 0x1270ba8b126a558b0a4e15690a561dc26a959a657849c5b92a4d49792529653c3b97228429eaa94b2820eeb38b51265f84a9962862fc6985a99666823c890891422b44faa624226840979184d7)
(br 47
(k 7 19 0x12d02ce939614b4831411063383b14e9585391e5583cb0a53c4986692d03352b1269a9225084384196e5dcd30939561564989391e34c4b42ac3ca4e11e44893ace0d2a892554cd71351a665828c8b0830dc972364a353c12c890a32dc4985184896e55896a7232cbf)
(k 8 21 0x9282b4408a118417ed3aaa265a111e132285790d90ab5e44d14f0912829282fc871225584c881154508d327429c29cab17e1dcb10af1221646c86c97e17e9c8a11d434c8519602bc950ea95891296558b516e24e5d8930af53c043296a39562846682bd2d14d52c3354121c50466a4e418578ee1562e4458932fa3345794e34c1692aca58b71474ec29ca9abe908538ab2d6b392f1022a659d2735c09d22c48887126a396b0720965c85588b2dcbf0bf16a659120af1460b55bc2accd20c47a561dc658d3296176928a70559a65cc4495335c4ac6ba4204a972958559532c24ec929ae32d2d0a89ae106909260b918c4187709632c498a32fc7b)))
(k 7 18 0x1410cd1a6a781064589329c23cd303d94e55ab604795e9da862fc4b45085789d85596951c9c855a5e254d316953c2e55524e2d42d420c5a95e2345094f50489089196668bf14716a1222bc5c8584892ad2716153c2ac2e4aa8c55842c25cad61725b8cf95d54cbf53462c292969392429385ca9e11a9d82ad275042fc9109c93b2ac2dc5fa82578439420f65a8d34fd2b))))
(br 98
(k 8 19 0x19126e172959410bf13725a504af16633ca893b34c51d210d94cc5084b410e5c8b234ca5a5617cbb88315b49cac94532c34cbb0cb1b2176929ae1292b24ec6c9792669f8418d729a2e92b14314322c958a697e4fd4717613f17e2f92626625ccb08f0ea244569592fa24cb38d7196bb823c51c8b0b612cbb92e20c498cb057a8651d590a3ab22b4958f22b251c9d8ad4fcb192756c1422b64084c832ab61748303590225827421c835149da8e14612c4192e958930419522c24e89732c4cd591a627e5f89f9ae3d84c84192b4a46a96105510212e2a2b18ba081564792e46c8ac92924e13b25cb92c412a0ba52cb920d450971aa20c948b60994bc650932fcb30d333cc3)
(k 8 30 0x2665395f17230d2b050a564cc9b96251c4a4930948388bf926264588be20c6584d1574ac5c9862dcbb95f0ca2244a95328e5249b9272fca184e93b14e4d49689d8b329e9495b2a650c5592112a34c988cb28e2ec938a135c01ed4f14114a32a760a64f8b717e30cd71566c8bb1624c49081021a4c29531945f86b9866c8b11129492714234c959471729286999e2520668794cc1e52d10e949212965c84c45999a2bcb094924e504a39214ac0449472c5292ac4989534c5d833cb919a24cc304ca522ecd70d914330c4a8a39125f9aa15b1a6678ab2762ec5092b1ae978ad))))))
(br 105
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 113
(br 108
(k 8 24 0xafa8260c1f561262649692964dd2f14a5b94f2760958bb25e5189ba425b8a098b262314c949c2d44891e9289f11a24e9e8d50671252962d498828d2512b0915ac7d16a2584952b1cc52d5b0990ec079244aea5e2745a95b07d24a29650c95a622745aa7e2d8369565b84f4929431f4b994f29c2b44ac7d49c55449cb6a4a4e4a196715553c6489292757c872fc494c71372424a4959572aa2fe50c0fa38830a82282c88a0b020fa5049104e8fe27d212dc2946486f2da9d8429262be0de584b7162b582ed4354c19c9b88b04f96e9f9362422dcc54940feab8b3344d7)
(br 96
(k 7 16 0x6382469798e4948d0832d449c4dc979272da5853b0912dc9594225e24e929a22fe18e12510e538b557cc7ab252c5884a8b51761292cd2d10631c5895512b59caf27e484c313b0495550d64b43e90612d5248d16a5785092549c24657a521862ec488a1484d514905ba4e9299209c8b206353cad4b4a282c8b10ee29cb5021c5b2743e98d08731c5b811a30a8a27e9c8e613a9399230ccf)
(k 8 23 0x3393f09b93e52821c4593e25ea79592e45692709b2865d8d72841f425e484af056d2f5c5272b44949d8c527c5c82b5432b225e32c9b83a8af5145149b2b21848714b13c9daaa043a86939761221574dc870494ad2a25554f1729782b53d172314a4a4e16e4bccb8c54844fcc320c4ed39053cb72ae564478cb292aa89f9762b41362de122d18ba21c90a7a29c5c9492ae939390cb2724fd3b022d555149d9394dc6194215a6ba4615b12705124214f2e42f9225688f276a193919691825e4e56f27e918a329632d372fc2b45449c93619e938505274941c44fc9e9252b4509522f62669b83792552c918569275041bd512dcc908912148c2bca195124e978448d61325f96a6392b)))
(k 1 0 0x0)))))))))))))⟩

theorem closed71 : ClosedState 72 238 (Nat.shiftLeft 1 71, Nat.shiftLeft 1 166) := closedAll.1
theorem closed72 : ClosedState 73 238 (Nat.shiftLeft 1 72, Nat.shiftLeft 1 165) := closedAll.2.1
theorem closed73 : ClosedState 74 238 (Nat.shiftLeft 1 73, Nat.shiftLeft 1 164) := closedAll.2.2.1
theorem closed74 : ClosedState 75 238 (Nat.shiftLeft 1 74, Nat.shiftLeft 1 163) := closedAll.2.2.2.1
theorem closed75 : ClosedState 76 238 (Nat.shiftLeft 1 75, Nat.shiftLeft 1 162) := closedAll.2.2.2.2.1
theorem closed76 : ClosedState 77 238 (Nat.shiftLeft 1 76, Nat.shiftLeft 1 161) := closedAll.2.2.2.2.2.1
theorem closed77 : ClosedState 78 238 (Nat.shiftLeft 1 77, Nat.shiftLeft 1 160) := closedAll.2.2.2.2.2.2.1
theorem closed78 : ClosedState 79 238 (Nat.shiftLeft 1 78, Nat.shiftLeft 1 159) := closedAll.2.2.2.2.2.2.2.1
theorem closed79 : ClosedState 80 238 (Nat.shiftLeft 1 79, Nat.shiftLeft 1 158) := closedAll.2.2.2.2.2.2.2.2.1
theorem closed80 : ClosedState 81 238 (Nat.shiftLeft 1 80, Nat.shiftLeft 1 157) := closedAll.2.2.2.2.2.2.2.2.2.1
theorem closed81 : ClosedState 82 238 (Nat.shiftLeft 1 81, Nat.shiftLeft 1 156) := closedAll.2.2.2.2.2.2.2.2.2.2.1
theorem closed82 : ClosedState 83 238 (Nat.shiftLeft 1 82, Nat.shiftLeft 1 155) := closedAll.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed83 : ClosedState 84 238 (Nat.shiftLeft 1 83, Nat.shiftLeft 1 154) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed84 : ClosedState 85 238 (Nat.shiftLeft 1 84, Nat.shiftLeft 1 153) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed85 : ClosedState 86 238 (Nat.shiftLeft 1 85, Nat.shiftLeft 1 152) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed86 : ClosedState 87 238 (Nat.shiftLeft 1 86, Nat.shiftLeft 1 151) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed87 : ClosedState 88 238 (Nat.shiftLeft 1 87, Nat.shiftLeft 1 150) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed88 : ClosedState 89 238 (Nat.shiftLeft 1 88, Nat.shiftLeft 1 149) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed89 : ClosedState 90 238 (Nat.shiftLeft 1 89, Nat.shiftLeft 1 148) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed90 : ClosedState 91 238 (Nat.shiftLeft 1 90, Nat.shiftLeft 1 147) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed91 : ClosedState 92 238 (Nat.shiftLeft 1 91, Nat.shiftLeft 1 146) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed92 : ClosedState 93 238 (Nat.shiftLeft 1 92, Nat.shiftLeft 1 145) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed93 : ClosedState 94 238 (Nat.shiftLeft 1 93, Nat.shiftLeft 1 144) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed94 : ClosedState 95 238 (Nat.shiftLeft 1 94, Nat.shiftLeft 1 143) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1.H2 := by
  intro c p hlo hhi hr hb hs h3 h16
  have h1 : 72 ≤ p := hlo
  have h2 : p ≤ 95 := hhi
  have hc : p = 71 + 1 ∨ p = 72 + 1 ∨ p = 73 + 1 ∨ p = 74 + 1 ∨ p = 75 + 1 ∨ p = 76 + 1 ∨ p = 77 + 1 ∨ p = 78 + 1 ∨ p = 79 + 1 ∨ p = 80 + 1 ∨ p = 81 + 1 ∨ p = 82 + 1 ∨ p = 83 + 1 ∨ p = 84 + 1 ∨ p = 85 + 1 ∨ p = 86 + 1 ∨ p = 87 + 1 ∨ p = 88 + 1 ∨ p = 89 + 1 ∨ p = 90 + 1 ∨ p = 91 + 1 ∨ p = 92 + 1 ∨ p = 93 + 1 ∨ p = 94 + 1 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closed71 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed72 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed73 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed74 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed75 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed76 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed77 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed78 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed79 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed80 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed81 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed82 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed83 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed84 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed85 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed86 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed87 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed88 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed89 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed90 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed91 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed92 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed93 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed94 (redAt hr) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1_H2.result
