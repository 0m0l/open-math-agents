import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H1.R1.H2`: the innermost unequal reflection pair
is p in [22, 27]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H2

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
    ClosedState 22 238 (Nat.shiftLeft 1 21, Nat.shiftLeft 1 216) ∧
    ClosedState 23 238 (Nat.shiftLeft 1 22, Nat.shiftLeft 1 215) ∧
    ClosedState 24 238 (Nat.shiftLeft 1 23, Nat.shiftLeft 1 214) ∧
    ClosedState 25 238 (Nat.shiftLeft 1 24, Nat.shiftLeft 1 213) ∧
    ClosedState 26 238 (Nat.shiftLeft 1 25, Nat.shiftLeft 1 212) ∧
    ClosedState 27 238 (Nat.shiftLeft 1 26, Nat.shiftLeft 1 211) :=
  ⟨(br 117
(br 105
(k 7 24 0x708609621723a45f99e15c162428d6162304a70d724c618d10579d262829c589d22dc438bf0fa16e6b8be15e10a468b70fa24cd50c11aa478314d719e2dc5f8e1142354a30d710a314b30b936c15e628db1a2648499961b629c5b8c30a72cc638cf39c18a688bf1ce2ac3c8a109e1ce608cb18e1966a85889f2cc2c4991c25e84789f10e344598db172166518bf374568ed)
(br 118
(k 1 0 0x0)
(br 96
(k 8 25 0x1b612a6789f1a237c33c8f0bf2cc5c8478ca1be618dd0bf1c21d4618871122c45c8e91ba36c6496a1d208e658a90fe3743e83a986274418df1c61c65f94e12a2d48d06799624c7188d1722d46e8df26c33c509ae1922f43b8cf19a2fc618b9132234508e12ac2f42cc931c23742688d142344648d71026a86b89302133c6a8df102384a50b10d22e44e87b1062946f8d71aa3847188d314142528c514e26c59859926334708c91c62fc6b96e0ea3346f8d70b132c5f86583a94e37c6693e2d42ac9917214e5b8c91867384a89f1ae2ac5f89b0ba2cc4c87711a2e4648cb1c21be7188909f14a678708a70ea38cbd0b337424c448d11662e4c509b14e18a2f881106324508bf13e30c559d2578ad)
(br 84
(k 7 20 0x4189518a3a4708bf0bd37433c8d18636c648b70b7126528508e93443146888519232ce70b71963844f89b1d22f4628dd354790df0793547085b9921be198d10a731436cdd16216e4a865895162678628db1122945b8cf1923843e8b121c2846f8b72fc1d45086596e314e90cb0c51426a8bf1a236ce7274568d7)
(br 78
(k 8 34 0x629c60b73141f84b112294d714210e6786113e1b25f8710d736c314648d90fe1c49b0bf29c598e705e1f4418bd1622643145b8bf19236c4f8a11ae6f8bb0c53747086789f17a3645983496e0ee4c8c911216e5c82c47539ccb05c96e32c4c87b14233c718bf16239c438bb1c26186f87512a3145d8b910a3743f8c31ce294599a206f2dc5c8c917633c508b119627c3e8d10cb2fc2843a97a7485d88f0e93142049b09535c6f89f09308e5e85b9961763e8a11623842dc890e73642ec4f98629420ca71666a8ad)
(br 86
(k 1 0 0x0)
(br 101
(k 8 21 0x588df13617e668b70671d25a8469420df2c46c85f11e25c7f04514e2785898611a5c8579320c627c3b99e16217233cbb16e29c5f8c339c6484a9c609337c3188319226c5c8991c22d4bd0c316e21c5d8891321342e8e11ba2345e8df0951862247f0d92bcb305e8a71e46c8d51ce254718cf16a30c6d06717a374578d514e124308e71362645a86d1c225cc70d516a1b25788f17e2ec6f8dd0dd2cc74819cb50de2eccd07926c284e10af2647183f8df1322fc7089b2f481)
(br 60
(k 8 43 0x24c598113960fc438a70ae1b41e865176628d91c612e648a515e11a2544b8b31126b86c9b61b25c8491621f435c5f0761b62344283b1622ac5c98616e5089f0b72fc12e294578b1122629ba20c688cf1ce1c45e87186899e09c738b30d226c508a51622e46d8b708d1366b8678d727c344bf0af38412c7d1ba1b6619460d914625c5d8db1420dc2f96e15c3687111a27c578669361666b87d14e2fc5e8cf0cf17e688689867485b89513e374538e71c238c678e90e93443447497a1b21a4578bd10e344328e91ba39cc506d23c18cc31ec2ec688cf1b238c73828c631b22ccbd0d70c626cb10cf0c6234718ee384479320be3a44f8a51921c23a8b71662fc3e8e3162284324db0e71a21ce5f8db11a3247489f19e488dd09315e618d737c1843787d0ea244668a516e364618930c914a5d88306f27c5885b9c22846e84897a1766885789f37cd5)
(br 51
(br 106
(k 6 17 0x314748ab0de23c284590d130c30c630c315e4382f886156668e71ae18e6484689f1625d8739b214e2f4388d108e2c4628e715e2ec6f8c7136384b3)
(br 71
(k 5 16 0x14e2c4558e118621c648bb1b62946b8bf0fa3746c8cd)
(br 30
(k 7 21 0x17e3146e8b90d23346b8579c616a27c5f8dd19a3b8579021867385d99218a1fc6f9560e931c6e94217e35c718531b6334538e213e36c668c90b24d8749a20fe2ec438ab14e26cbd0df1c6324438d714a334428b124c38c4a89f17a708b3)
(k 8 26 0x1a4418b113612c5085a88313636c2b87d0966f8c31122940b51d45e8831367494e1626b8468b118c3346f9920dd3a44f8c90b2334508499ae1be334508ab126678429b23b84c84112621c528d11ae2444d8cd10a1be509ce1be2e4648cd14e364418c310a1a84f8629be18c52889089334b30731ae0be74867942364498e718618c4f89b1b62946485719a3d8668a11be5f8468bd136264558a71ae2fc5883f1b2314428c938c33ce10e92ec1c238cc50af324384c718627c334b908529433c871ae09124c3148513e598bf1ce1c25082e45290a2fc679b21726d8629ba2ecb70cd13e0047382e8669d21d44692276c244a11c62245c84a8a113e76c7188d17229c6e96e1d2678509c23247f))))
(k 8 27 0x950493445888f1863645c84a9c63842c48d0cf284528d704932427cdd0b111a3244a86297a21c2e8650cf1d4508e31861ae3e86b8cf294344e71ba1ae39cb90d91c617cbf0dd14a7094618a35c708dd1ce3246c96e0a5344538c31622546e84a85f2f4708bb18e364990771923644f8a118e33c6b9d216e2f45f8c319236c6e8a109235c3d8649d23449708914e2dc3e8c318a3745f85e84698a2c4508c33a43a45c8c91ba30c9914a16e708518a517a3141d88f0d26890a106184648468471245886f93e24c3a8b7186186508d9354af))))))))))
(br 115
(br 114
(k 8 23 0x618e11b624c4d8a515622c6488119e31c68849142214384688b313633c2e4bb15617e6186793e1862a4db0d1166374618af29c2a431cd114a36c619161421d49728c36c588c71762d45f8c314e5b86f85c98628c678a11ba2a42ec678c51ec33cd10db1464f8c92642accd0538be33c4b85712a164378a314a1522948b0b52043147517e2dc6685495626c5d8c732c37c32ca717624c4a8c70a93144c8b50ab1265f83a8cd27c5b84f9720a71d46398613268863942608ad)
(br 111
(k 7 22 0xab17a3147912628c5b86915e2fc438d30a536c5d8c31d218a30c288870e22843e89b16a354578db17638474962196418618499663a4408d31c236c990db0ea334558a712a2846a8bd1c2166284bb17e3a46e95209117c418a914a28c508bb15e27c228b717e33c668e91a65c8ad)
(br 105
(k 8 24 0xed0911ae1acc114625421c668731c63a84896e18210c548820d64187191a142294549a21da3447495e0af11a478811323b4718749361a2488d724c3b4c30c118e2ac458990d128c5b8d710626cbd0d11da598458e31d2678638b736c33cd500384392630c16ccd0be38c1b897304578d513614a688791561926d8488c10da5b85b9161962dc6a96653826ccf11a2f46d8a112e11e548c113232c2bc6796638c529721c63b4668d519e2e43548d0c10f2538db04a9563546797a1965985c95e5d8ad)
(br 109
(k 4 13 0xc71462dc688791622bc6488d15a2645c8a1)
(br 89
(k 6 25 0x8b17e3742d8670c51ba4e84f0fa33c384af1da26c718a915a6385b8e915a384688af25c324298ed0d23844b8991c62b45a94635c6a87917a2e44f8a7)
(br 99
(k 8 25 0x16216e648d113e164348e31c22f4558490e21ec5f8a918a08f32438c6b0fa0fc38cbd13a186588631c21c23b875156314768498c321c4f85f9a26082d4910ea25c4d8b71563442d46e8cd09617c4b869136314530c627c3345889f2a422c628431a22a4338e638c7099613a12a5a84a95e13e4285892e126548770e121c384718b728432cab0f61562347097e19a2bc4a8bf14c15e4a98605d20c5f8e11f432c753a4116748cd13a314278e11ba2f4bb0b133c22c3a8d113a13c7488d1762bc668ed1ba32c70897152518ad)
(br 81
(k 5 20 0x13226c708d717e30c658c91422f45a8a91760dc678d51c62944e8ad)
(br 86
(k 1 0 0x0)
(br 96
(k 8 26 0x13e2fc488bd1061944389505589e668d50d12dc6b8e10e138c12a538e330c29c618d52c4344748e11ba38c588c50c335c314bf1fc2544f8dd1a23547093a1621c2718d70ee24c4f8ab0c33745c8d518a344970489a27683c8a914a30c4a89f07f2c4204a704f15c27c3d0651ac0fe7690e15620c5888718a398438732fc29cd707f2d46e996049344718870e330c558ed1aa35c6e95e14e32c628770ae114718e117a13e558709aa1d24985590e1ae4a8538ab1ae3a86589f2c429c5f8e317a35c749221a22c43587b1c6768748e112224c2c8871c6578658e137424cb70e30972c4c319a4586585f09935c538ab17a1ec6686a8e2152258b717238c7485c9860d2334658d50c4254af0b11aa29c7487b17a2dc5087927c25c4f89d17e1f4558bd3841e4669da374bb02e8bf38c618931323342c45b1aa2bc278e117a3b4c9)
(k 7 23 0x1d2264628e31ae23c6a8719960f238c6b952196688dd33452819cb915e38c588a517e2f46b0ab2843a4718a91ec32c688cf1c60cc478bd0da3843b8a114a3a8549860b1334618ed142294718751265b8558970e21845e8830f62846a8a91023847483f17e2945b8e329c2c4708cb12a38c368b50ee2f4508670f22fc6e8a92ec4589d))))))))))
(br 113
(br 111
(k 7 25 0x3c89914a3946e8d30d515e5c85d90229c294950af2c418650952152284284b11da394cb0af1962944987b156254bf0e51aa2e45d89d2242d4cf0c31265b8c71ae07b1c45c8991522d42988f07b1644a8399422246384c97628c31cb70791125785a962172658cf2f42dc5f8dd12a284d90d50b11225a8b717a122558990b12e46b8c7344748ad)
(br 86
(k 1 0 0x0)
(br 105
(k 7 28 0xdd0a127c22c5b8cb1a23045c89b29427c990dd1942fc8f0992243744f8bf182194830a515e27c930a51d42d45f94e142558bb0498f26a85f98e17e28c5d8b93141a25b8d518a27c950d508d2dc6388f14228cc90c51a232c428810ea13c518af1c21c4508b91760fc548b312e27cb10579462c46489f33c3240da364d106e28c708271762ac5c96e6b8254a3196374608b1192768e5)
(br 108
(k 6 19 0x1b63244589516629c508c50c52ac588638bd18a5185093e18a65831c7d1225f8d10bf0cb17e518a716a26cdd0c91222944f88f1ba4986e97613e13a3145f8a52dc488631121c44c8a10ea234d7)
(br 85
(k 5 24 0x428fa748b709732c6d8bb11a196354af11e2cc6b86b8af28ce51da3741fc5797e17c7089919e3445e891)
(k 8 34 0xc50fe17a5a89f12e3742a4498bd10a6484e8b52fc3744d8ee1ba26c8d0832bc2a4648db1ba508284d516e36cb90b50a12e44e87b0f23745f85f885324810db17e30c4c8cb29428c6d8c512a5883f88d1466b9ca33c4885f8529962e45986593614e32cc30772f42f8618bf23c26c618bf1b6294b719e3840b70e24a986344708e90e9284468ed17236c5f8cb19e5784784597e3b4678b73242dc5f8af1da29cbb0cb1aa36c5f85a99223c2349d0ca2a4768c506b17e5c8e10c933c33c579d215e2e44d88f13a3243f8bf1c22cc164930ca3145496e3449730414224c709d2126628b711e13c16e488370aa1c4408670861cc4784f1a22e4708752bc3149f0ee32c538a91da13e5e8359361722dc709760d6384a509b17a2945b8c311a728cf0e128c25cdb0c11d21942a86096a36c518b31da3147097e10626c468e517a33c538d117236c5f8a5324324748c535cc7))))))
(br 111
(br 116
(k 1 0 0x0)
(br 101
(k 8 27 0x328418a930c4f8891621126988119a18a3b85894e1862c4698e11ae598384a91662c46691a13e3146b82f9864d8598bd12a384668419863185e8b10e630c4f8de19a324d108b1425d86697e192344708d917e20c4a8ed1b62ec318b3186578598a10be36cb50cd0c5324708b5142394408bf29427c2d4709a2394578691a63b45385497e2943949b0e135c27cb31865584f80f90e2fc5a87714a1da508c908a2ec698b119a344b909b0b927c688450d62f43f89516a30c6d99e1023646486c95e0f41788f09f284348d110633c33cb50b110e3247f0a32ac29c8d0d624c6b85a98618a599ba1b2162668d71da3846d8a71661b2384ab1261c2334d11ba2d4c7)
(br 94
(k 7 22 0xab0ab24c34cc50d72ec668c71aa0b735c669b216e106559c21c22dc629661162dc5a8952fc314b10bf12a2cc398d708b3145d8b509d17635454942394c30c30be1dc578509da35430cb30d3224394650c61ac21cc919a2dc7081c44887922c6697e17e2c46386b1c26c82a8971a6354ab2e419a598b91766786b8bb1261fc438450ea244388bf0d30e65b8591321566c85f89116e2ec399461565385599a32421cb919e688ad)
(br 87
(k 7 18 0xdb1da37434cc514e354314698bb2e436c930c31b62ec7099e14e33c2acd512a35c498c516a2dcd108b0a62ec6a8d318626c6e8458c51ae354478e528c314a50b519e538768d519e1745287a2342944b8d136cc902f9a23b4344d51720e2728e116a294598bb2fc6c8ad)
(br 80
(k 7 17 0x728dd0cd34c528bb1ae1b65a86e9161362d4d506a9b64e85d9561761566e8e131c2ec649861621aa23cc316e2645d8d71562942ecb53b41f43d88f1522ec6c89515635c5a8559aa1a64e85a99a0e12c46b8d917614e498b516e639a21ba192588c31c235427ce51da5c8ad)
(k 8 27 0xb11723845f8991b629c678d10872ac628f20f26e8950a71ba36c708c30a52e45884189b132598d105c952264bf0a52ac3149519c0f2668b91921725f9da1ba13e628b115629c688d717e18a26cd512a1462c45b8ab0b2254c30b733c2fc418ab1ae384679664581ecc51721d430cdd1562046d8d112a3842e4618e133c2ac648793b42dc368dd13610c4a9ae17e33ca7274569b21da0e2618369922946d89f11a254418cf13629c478294d919e36c518b333429c810db2ac6e83b4a51ba2dcd30bf3541e4648ab1b22dc6e84313a3546b95216e728648c31b221c7688916e2ac5998e17e3244e8991b62a46288f344569261262dc5685f1ba31c598b91c236c5896a0d119226c8b16e2043a8cf1662a42f8e10d62b4588dd17229cbb))))))
(br 109
(br 86
(k 1 0 0x0)
(br 114
(k 7 22 0x1e42dce11ae172578578b6146448669161c2408930e127c35cbb1621ae5383c94a1c24e8cf0a51ae2bc7091a0c728cdd0331ae30c4f8e1136214578b914a59832cc30c1162498af14a384970609963846b85c9462ec6385b93a22c304dd09b254364c50a529c2e4d52ac1c42ac7f11a25c5389b16e2bc7085c8e1364294cf0d532c3846b8dd2a43545e8a516225c7089b334a1)
(k 8 30 0xed0b7384548890ee1bc468bd15635c48871142097384619960ce6a8c91ba668930cd2e45d88b13a0d73a43a48b0e92946e8b116632c478b70e90452e43c88916e2a45989f162768628a92fc6a8c91a230cc10224ed3049906e95e3444c8b914a35c628cf06e25c498bd1522ec768e91aa274a30bf10a28c478558a93a47089916e2cc6e8608b717e2cc7097a0a33b4950cd1c217e749360853b4498e93142c4d50d518a5c8c91a2698214ed1aa2846587f15e3746b8bd0f6294a704f18a21c6b8bd18217c6486b95e2dc6788f14a3344d8c31ba384c70e916e31c5e89b19614e7087091e304648cf1a22fcd9)))
(br 107
(br 116
(k 7 23 0x1b2374528b70b52cc3649505729c3746f15e25c14e4f84186f2f4348539921d44388d0a12942bc950af2c4c10a528c498bf099162186609a62ac18c468871460dc458971221c42c4b30c320c2cc770d32742cc9309d3241f43246196a2745317e2acc70b516e2f4768991a62acb90af17a6782d48b0fa6a8ad)
(k 8 33 0x1cc6e8891a26086096627c268509062e43387111e2743e8851aa1aa4988b0a11266584c89f14e5185e8659322945d8cf11a20c4987510a2fc3e89d30ce515a1ca26cab18a3244885886d11613e528ad0b91b2578a710a06229ca30952842b4970aa2fc30c5c8a715a7286c861946354678ad12e488628a31aa29c5c8ad2d432c528b90d21f4538ad186374bb0bb172324678bf2ac2b4d1384384b70791463945a8ab1421126589f13a2b4ed0831622d44b8711da16a688dd12238430c7098210628c6588d1c25c8c51b23245698e0e1304628d114e2ec648b317a2ac4982d4cb18a324569da1da668b7172394d3))
(br 105
(br 114
(k 1 0 0x0)
(br 92
(k 5 20 0x3345a825ce93541dcbf1962645d8c718a364448ad1862f46888f1922cc578dd)
(br 104
(k 5 23 0x29c4987d16e1d25f88d0e91dc2947b04330c3586d1022c4568bd1662bc2d45f9c2112478d90ad374638c9)
(br 100
(k 5 20 0xcf14229c528cd0ee234578850de22c618e10cf2dc628cb15a354518c7)
(br 102
(k 5 18 0x678bb15e3845b8cb1aa152538b117a1826185391e1d26284383294a102518c13b42ecab0892cc6e8ad)
(br 98
(k 6 23 0x1261ac658770be244538d918227c3c8b309f294618ad08d15a558971762f42cc5d8971521766086f1621e45e8950e92ac569da1aa29c528c726c678dd)
(k 8 28 0x6d0c10a7294e90e90e908927c5d9821964286b0e924c304b10ab25c548c309728c3a4548b11424a8558a52bced0529d227c4b8c30ea24c16a6087d0d61944b85f1322bc658c314a538b11aa14e708e61d22ac448d50c123c3a4a11c23b86c8bb0fa28c42895116384548d51ec2c47091a16a598ad0608ad126769ba1823746a88d16a2b4398ab126364294e92dc122748ad1c23542b48b0ed1ec354c30933742a46e8ee162598569b223cbf0439d22bc30c358cb1021dc3d8bf1825a8a511e26c708498d919628c3d8a91822aced0ed2cc28c709ba2b4c708d0852a46e84514a2d42dc749421d2498748ed1ba2949b0d92cc3a4af0e927c558768e90ee2ec5489312e608768dd0ed2d46a8e62b4cf07699627c2c4c115e2545688b1762dc6a85d85a93e1cc428950d630c5685d93615427cb11b2708498cf15a2dc508d511e2c4a30e12fcbd)))))))
(br 103
(br 118
(k 7 23 0x1422f45c8551562745b8a70d92d43648910a26c4b8748b91c232c629820e62e4748cb12e26c9314a0b326c558c93943843049b08a27c558b51921ec6e9761121ba6c8c917a2d4749061b2518ad1861822e4748c31c22b4c7)
(k 8 28 0x528af1422c4628b719a1926086098608b16e598c321c314750c91b22ac8f0589422bc9b06c9a2408648b312a23c668a5182314990ee1166a8648c312e16c5585f16e1d42ac811aa1822fc528c90ce50996728b90d50cd2dc2e4c109f32c3a8c90c32843049d0ab0d52e4539b21b23545b89b2cc354478bb0ce19a5b8cb12e419c22b4394608cd1ba2a45f8638d506e18c5f8b10d65c8951661425284f12e1ba2fc2eccd18e344850c914a13c6a8dd14620c4b89f17e498728cd0662a45889714a5b84c8bb30c3946e8cd0bb25426cc11621324b85896e274af0c1192538688a91862bc5c8b114e27ccb15a7483246f11627c5087496e26424ca90cd17c3c8668e62c46587498620c5f8c51723445688711e2cc638dd1b25e8688a11b2254618931aa1ec4f86198a2fc6e85296628c428bd14e3345687317231cb5))
(br 101
(br 118
(k 7 23 0xc10da2ec5c8688e125c5e8394a1176288708fe0653845e8b61c25186c9221b24d8950e90e91362e44e9b225c3e8a10c1394489561c23045c8ab2cc394c50e524c5886c84e98e1547297e12a2243387717e3044788112e2f450893156136728b91465a8124e51b21a4448b116a2cc5c8c5354618ad)
(br 88
(k 5 16 0x13a2f4368c51123743787911e3045d8a315a334538d5)
(br 116
(k 7 24 0x14a2344989d2dc5386689d314344730b713a548548fe25c344bd0aa21c5f8a1046956364294a91322f45088913a14a438c509726ce507917a21c2cc5492e29c4889d1b24a8668e51b22745f8972bc2644b8a50b32344d8d117a1cc5c96a1162d4728971863685289d052064238370fe0ec4589317e2cc2b8b5172374bb04d0b918c4e8bb1661b42988910e25c7087097e1425387f09d2a43345796a6385989d18a2f43081b09a2d45d8b912226cc9)
(k 8 27 0x8f1562dc2ac4a9b214a3a84192e1aa5186491616e6385b9661562dca90c90c92845b8c71a221c2e92615e24c559120bf1566485316e1d45993a1262a46087919a2943b85b0d20bc478af14616e6c93611a2242e8431061d43b89b1023045498a14226c438c91522246297a19224c990a913212e6488319a1544a84709a30425c5d07f2d42b8628cd12a5584b97a19a378a50d91a2254af0ab2fcc315a728dd1222e44f8618378c33146a8ad1ba1821221bcd927c18ca11721b23345695e1765f86190e0f22ecb70bb344e1))))
(br 99
(k 8 25 0xd11861a230c578dd0ea518bf0bf27c344a50c91a26a86e9361aa5587b0ab1923544a88f17e344588c530413a374609922345e8b118a3349915a728d916a25c3341bcbf1aa0d23348b08317e298668fa08a394770c51fc354a70cd132558668d630c364950951425d86696e0ce5486a8912742fcc109d25c5683f889186254418991622dcb50668be254334af0c31b46089708d1862d8ab05591229c3693215620c9d1762e4569927485c85e85992626c518bb12e668af10a1825a8598930bd28c418c316a6e82bc832543546e8e910e0ee668731362a4528e512a2d4bf0891823a44a8d51b2394ab15a768e1)
(br 97
(k 8 29 0x6c86a97a17a668a716e314578bb0a116e2cc630c11fc3546296a1b2358538cd28ce10a326418a7097e1c25c8d114a22c374364a71c208c2a86516a284648950c5294488b116621c578648e11ba6086c8dd28c3846892e1665b8831322fce90bd2a45689305a8a73545984b16e3a4488669c2344568a91763744f89b1262f42f8b10fe22c5189d1722aced0a50e92cc5e8ed1c23144b8951362fc1a8b91261c23145c89f1761c23e8bd1da344a30d90be24c670a91a21c25c8b51765b874857992384669320de11a6c8cd17a6086c8d112a3245f89f1da1b25b87312625c548bd0c220c5993a2b4e5)
(br 95
(k 8 29 0x2dc518d11aa20c528b10de24c2ecc10e10bb0b9384648ab35457826946142548771662f42f4498b115e294dd0c91fc304384d51ac384558b33343845b8c1314e509313e2444b8a31722f43388317612e548d10de08a30421cd11062a47289b1243846d0dd09f3947d07290a2f81fccd1c21b46891a1261fc5d8851c2598548628bd14612ccd1c23442cc7714a5b82f8d1182538344cd1c22dca10e52c4314548bd0ce2bc3b8570ca2e4588b31ba4c9d20c9284318b70a216e5e8ab11a20c6287291e2cc5d8cd1a2264488873641f4748c914e2ec358c50aa21c608d108622c4889915e4e821c4e9aa3244a89b1a23845d8274e51b2558b312e2d4628770e51b226c6a9462a42a4dd14a10a2bc628b91461b45486f14e2ac3e8b113a7482ac24ca1364668d11d22946e96e1722946c932768ad)
(br 118
(k 8 29 0x28c74864982142528c51361ec668dd0c519a354428608e918a6489d0c11d22f8438c51cc3843548714c3949914a1822f4628e52ac6e9661762945a87318a2ac5c8dd10e3544193e0bd25c1c25e8529b2344608609663145d99a35407e608d115229ca109724c5185d8e517a1742989512628c748439a2354629561564e8dd08f1aa2ac3389713a374748669122cc364a70d519a3847488f1343346b0cd15220c930972f44a8c51a26496e097334438850c626421c7b0fe2ec5988f1722ac278dd08313e1663a4c90890ea3145c9c26084d9261c2518e50a31ca304d10a325421c748c91a2488d913a1b2344a50c90792ec29444982394498a31223a44e8d92dc27c21cab1d22cc4a8931ba2746c9aa578ad)
(br 57
(k 6 16 0xdd3944d8ad17a254106749b21b22f4cd05e96e334318ad13e5586e8cd29c2ccc109315e17c6c89110a374d516a0bc628e1)
(br 116
(k 8 24 0xe50e53346e84689f304334950a73242545a86098a2d86689f1823386c9321a24e8890e50853246a8891b22744c95e1ca3645706e8d13342b8a3204588468c50853746a9723842d424ccd1b2488ad0af0d670c278d919a2545485e8ee294314a71220ca508b10a53447081e45289514618423491334688e12cc36426ccd1ba17c358b31624485e96a324b70b30b51322accd1ba2a44e8b114e354528ad0f63449704d99a12e6089514e1146c8d11322845487b10e27c598b913a294728538cd192344549aa3742f46488b0bd394688e119a28c6e96a2b4bb)
(k 7 20 0x3245488113a2c43197a17a2bcc51462144c8579722ac568dd1a20d11aa29c4f90a2f4508dd05c98a2746a8b11762542845e8bb1467086291a1422985e9661565a8d90cd1ba6896e1c22d4598d11ba17c508a51921dc4c8cd0b73548b0c50bb3446e8a51c2254448d91322cc5395e2b4e50b51ba1ba2343e8d51922bcd10aa29c4d8ab15a33493)))))))))))))))),
(br 118
(br 114
(k 7 28 0x2844b8331262ec3987f13a14c558b309629c33c990bd38430c9f099314314bf0c31ae384a90a928c28c7096216e2c4cd0348298b2659aa1060df1e4ab13e2c45e85316a31c34899146384598cd304214498b71aa23c5189b18232cd10a110e2444d85992a2642aca514e2c45e8d136430c5f8811221b4558d90bf2bc6a8df18a294384bd0d528428c9919a3045997213a17e558c516221c388b91a222c678cd16630cc9)
(br 111
(k 8 25 0x1521222d4b130c6d82f8f60f6528930db20c5189714e27c748698e91b616a6185a8ea1266389714629ccd0c32bc284b70930d72ac35c58893284518af16e3a45397a0f22dc228c70e6194538b312620c4b8fa0da25c398991122d44f86532433432c5f9123a43e8c91426c82c8bf0ce2d44c8a718e334598a914a3247497212e0ca698c91322e47483d96616632c890b928c2cc8316a2fc5b98a1a61266289f1d236c3c8c317e21c318438360f25b8d914e1b26383b9220ae2045d9622d45c8bd0bf1a635ca30931b6448e32b43345f85513a25c6488315e17e4d8a50b915636cb506694227c5a8db08e438558db1525885898e314d5)
(br 108
(k 8 25 0x1c210a6489318e2c42cc3397215a15a4990e12e34cbd0c91a64a8698e11420a44e8699263045594a13a34c708ee176304678b91664f85d9a218e29c690b11761d2448cb1c20e44a96a14a5b8e70cb16e31c3b8cf1a24884389114e2844f84f96619c648891c22ec5b8d107095a1dc5a887122374a51ce4c86789b1723a45188913e294688b10c92ec5e8c71ce2d41e89d2a421c324cf1d224c518b909a1a66e849869174238608691924482f97a19e488950c72c417a6993e162284b71a239c7d0e912a2846889b1723742c45b8bb2ac34c5889f12629c678bd16e3c8348dd31c3a44f8672243041dccb384648e71b42dc4b8e70f233c658b518e6a84485097233c6e86f19229c598a91760ce4d8731ce1764f827cd519639c850b12dc4084d89d28c1543c9a213a5597e13a18e7489b1c22eccd)
(br 105
(k 8 31 0x5683c9422ec6e8c517a2441e44794a192428738bd1421f46292a15a5a84c8c524c3584f8992fc538c70a518a588510830cf1f439c4118a244db85504a0f43085b0552a4428b513231c6e86b1626084088b0b229c3c851076264638d7126254ab0628990f22549f334304db10e1623146b8cd11e0dc24c870db39c6383e98237417c6697a17a489461022c4718bf0e623c638dd17a15c2c84b19e0f45d8a11dc1ce608cf1662643b8dd14e35c0c88711625c498c712a1e45f8da0f636c4895e14209e1dcc51ce2b4378bf05f1ec558589ae182598628bb1642847f0ab0873146b8971823682f849097284bd0c52bccb08b0f60f61d8c714a1c43f8391ba14c668b110a1ac5e8770a22bc558c910e618498ad14a33c2d48f1462ec4b8204a12a41fc7713e1423d8478a533421cab0913142ac508a7304e9)
(br 102
(k 8 29 0x20c294d10fe2c46d8850d135c4085b1521e43a46b8e726c1e47397210a4887393218239c5d93e13e538638a324c39cd50e9182354b318a16e3446a98614e0f2114c309d3a4608bd162264498d72842bc4989f18a39c2ecb716228c538c71ae344970d50ce10c4a8a310e2745c8d10d530c344b7176314bf03a4852bc2ccb715239c26cc307329c3a4710e91d439c790b724c3a4b91ae648478bb18a26c6d84c9461d42dc910e91fc1948117e12e5485b99217e4a85793a16e538a1186708518639d2354618bb1b65a8e3)
(k 8 33 0x6a8b906e2a43e88b1362044c8a50b135c618e30a31366884d8af12a2e4618b61c63a41bcd7112568bd0e22dc2b45b8cb1c62a4e70b91362cc6188316a6e8738d10e23a46e9761722d4738dd18635c748b119413a6588b1ae2d45e8e71ba26cab08b33c7098e176354658a309a1ec248cf14e2443388b1c62a44f8e11a22bc970f2314508c90a11c632c688db0b52c4408678db2ac31ca90cf1b64c8588db354354a308b0e65b8528ab3142dca70bd27c31c588a315a3143987b1a229c4f8b7142354e705d0f228c658c518e2f45a8db1d2578659661b633c4c89f156284598e915231cb909b0e92842ece31aa2a4738678af2d42ec9f0e72b4458b33242b4628629962bc3149f1521963585997a15e2ccb70b728c5c8b116a708558e11a21a45e8811422444d8551521645a8790de2b45985a9d23146a8b1374c1))))))
(br 116
(br 114
(br 104
(k 5 13 0x3ac3ac6c98632c5a86796e14a4789d0cb2ec284b10a128c6a8c9)
(k 8 29 0x2346e95623c2dc4895e3642e45f8c52a4608758dd1b2214608fe11e678428d927c2a4bd0a92b42e4a308d1ba4a8678d915a5085b8ab1d617c4387b19e364608c710a2b4659261961ba234304b11562fc610c52f42fc790a127c2fcb909e364758a326c2a4498b93541c6628cb14233c33cc11ba09a18c6589d2f4568d91bc2fc668bd1463046a8ad25c33ca505e8549ba32cbf17238c6a8ad0c5196558678e312e5784f8d531c32ca51d63e83acc511e6483e8dd09a1ec558a515a5d8498b315e2ec5e8d91ba1c6628a91d62e4588c115a354b50ab17e1826e8eb1c62cc32cc90eb354354a90eb1ba2cc658d92bc5685f8af0fa3acc729c3344b8dd1763ac2bc6a96a15e5485994e1524183a8b329429cc50af17638c65942364354539920ce2f46c96e4c8548bd0a914a2485f0c21d44c86913e1526285592a33c17caf0e321c5b84d8cb14a5a8bb0af324234679660fa638528bd2b4c3))
(br 112
(k 7 31 0x3989d1362443f86690238c688d50e3254508dd18a1ec5685d96a16e4185d8ea0ce498668b71761e44d8dd1aa5187d16227c5c82b46288339c668a517a1064d8c30c52d4468571262e46e8953046485791e1522ec6888134c6d8304b518a254568d514a598428931962bc7387108a3143d8dd1662ac5e8b919226ca7)
(br 108
(k 8 32 0x2f85292e2442387b08a2344a8a90d731c31ca30d3284234b90b52cc6085b90e18625430c8d16a2ec1bca11822e46d0b11a636c468a912e4e84b84b98632c608bb1664282e95616e4c85598a0f6314bd0b92b430c3e8b718a2ac568c70d32c45d8db1324f82f85e94a3ac3182f9ae11c228970d228c3d88f05f2d43b8ad02e1541a88915214a11a32c5298a2f4490db21c488a107713e3145e96e0b51e427cc12cca70c11862d46d8bb1664d865865873156274b716a254508bb15231ccd04b0c32544787513636c31c930c32841c43a8911bc23cc517a2e4d505f0ea35c3689b0962c4448ad0d72f45a8a918a2746089310e2e4508a319a6e8e7)
(br 105
(k 7 24 0x156344568c316e31c344639620d25f8688c716a2944487632c2fc7b0ad16a4c85f8b712a5086887515a31c4f91e09f35caf0c71dc24cb903a9ce32c5888f1ae2845f8af2a431c249aa11223ccd0770ea264408d113e2946097613e11a5f8c715e15e6a8cb0c72e44c8cd0cb294c5069162354468b708f2e42b4930de19a4085c94e3042fc6a8f6678638b9085314678c113e2ecdb)
(br 102
(k 8 29 0x5e8c917e17e298891aa2e44789110e27c5688518a0bd10a39c6a93a2bc8d0b72cc5084e88920c274750611ec1ec558a112217e1ec7388d1e4569261661845f8450812f4418890ea1666488f15e3543d8ce11e2dc3c8851aa2f43d8ad1422245494a38c3145c8b317e1c47185e99615e314a9081234648971462549b0338d51ba598b70d6254578c515238c638bb2d426c758e713a13a5d8ab0d627c5c8b50b531c4687380f32c27cdd0910f23684d8cb18e2ac5d92a17a33c5d8bf2dc274c51c64c826c244b31c6628973043141c4870c139c528b516e38cd1)
(br 99
(k 7 22 0xaf0b72c42cc4f8a32e42aca90fa144608469ae29c234930d7194398970b70408ce5c8bb10a2ac4b89d1ae12436c7d18229c2ac758d7176264a90c92249504699e618478608fa2a47188913a162658ab0872fc4f8bb1667381fccb0b330430c2d8e32bc2bc7317216239c7d0af23c2bc9314e2ec6d8a92d424c608b116a2e4518db09d2ac2a89109f2bc538eb3140ea338af3542d47389d19227c6b8c314e1dc398eb1aa264ad)
(k 8 30 0x2f89b05f29c3a8679222d42bc870bd20417c5e8fe17a558a50aa0c917c3a98a19e6182d45f2cc2d42f4a70bd1843a85994a1e4254cf0af1f433c890af1ba628ab0b530c1e46d124374658af2ec274bf05799232c5d8db17e33c5296e17e35c5e8dd1aa30c4184e96a50829cbd1963246b89f19e1fc973ac1365d87f11a2d4718cf12639c538c52b42ac4f8538cf1aa39c6b8f22643989514a2b4658b511e2dc589a20751e46a86713a3746d8e714e3145a88f1c635c578a32a40bd254228590ca1a44d8eb0f628c4195e24c3a8ad0e329c6889f13a2ac598bf17214e27c4684d9a22bc2b4b317227426cb107f30c5f8a335c2fc224c314e3e84989f31411a5f87d18a6d83e8318931124b85b0820ec5285393e1ae468bf1b615a348b90ad17a36c570e32c426ca133c29c5e8db1562c41387517e2e4134509522742bcc5374c1)))))))
(br 114
(br 111
(k 7 26 0xcf1b612629c5e932294708d505597632ca117e15a2fc629620e712220c478af32c5f88711a2644f8a715a284528b117a3846a8d72a46e8508bd1462ec6e8c515a132618619665c85886d1aa33c4f8dd13a24c538b7196688478b913a24c2a88d17e30c4f8a10a118a3449708d1342f48b1ba11e15cb109f29c2e4d50b9294c90b30a535c6e89d14626c2a4af11a25c5b8a70912fc35c83102156658b115a23ce3)
(br 112
(k 8 28 0x9a3043049f19233429cab162314bf0ee18a4b88d0c52d44c84c8b930c2ac5395a22c418eb0c11d63544b817c931a4304e70bf28420cad0c514622c759720f25e96e17228caf0c116e2f46c8c91d62bc5389d2cc3045c88312e2cc4d8771161744889915e2b4538cd1b22746a91e2946881ce5f89f16223cc10ee3445a86195a22c578b72ec2e4538b313a2a43f8af11e24c5189f36c284608c31a21f41625f9721825286a93a1562546d86523c458609760e62e4ad15e29cd7)
(br 106
(k 7 28 0x38c244ab1b616e5e8d71821362d4528ab1b62dc32caf19a2543b88b1b25086b93e1c6398bb0af3244c8718c91360ec3989713227c6087196e36ca70db1966386b8c916a478498d71b2264cf1621222844184a9822ac32cc91ae2bc3d8bb1625f84c8ab1c62945e8d71762c46c95a05b2843c8711ae2bc5a8bb0db26c2ac6d89514a378579321425e8cd1922a4b905a9ae15a5d89911a3245086499614431ca71822743d84a94a688eb)
(br 86
(k 7 32 0xcb2644b9bd0761543284911e29c718659222ac3c8d91821b2528529621c65e86d94627c294bb17216e688598d11762545b8931522d4cf0ab1cc3146d8a9166254688e333428c304e71723444f8bd31c2d42444c8a50de2a4cb1b61e42cc529a21ce6389f0db334558639726182dcb314e38c558d116a364dd0b91563045e8cb14238c678b113e6b8eb)
(br 81
(k 7 24 0x15e1a231421c579722dca10d623c6386899627c5285791a3046c8ab08718a71836cbd19e364478a51c66e86e8bd29c08136cbd18e14e688930b923c348a915611a1f44e9962bc679ce0ee3646e8b7162314288d125c1b2678dd09b2e44e8bb18a2bc408c70a1102304479c65f8658e71520de5f8689761b2608b10cf3141c4688c52e412e738c729c14a389c61ba2945c9566485c8cf14e6b8eb)
(br 76
(k 7 21 0x1c62845c8c71ba39c418b116a3242ec4d8c72cc29cd919a1a2679822742f4738931ba16624cd11423645d8cf19a5b8498bd1b2284528c91523348b0b72bc30c174679ce3344e85a8fe29c6d84b97a14a3785297638c334528e32841fc508fa16a36caf18e36424c458af11e274c916e658eb)
(br 71
(k 7 20 0x39c718d91a21b236c588c71c625c7398218a182738e61dc1362fc539ba21c328b118e2146d9261826785b9761a22e47195e106528608bb1b66b86099212639ca90d91662e45281d0be1bc6b8a91c6334649161b63447389319a2a42a4e30d935c274528af32436c5b8cf244cb)
(br 66
(k 7 20 0x618609ae1fc3489316632435ca917a1526d86098a2c44e8cb0bf0e72c45d8af17a32c4e8db1023145096e1ae32c244c519236c678e73642dc4907f17e2f4258a909a2ec528668bf3046b8771925c8508ab1723144a8c313a2f46489f1ae718eb)
(k 8 25 0x678db156324618811623645983f97a1ba2f45094e14235c830bd31c7386685a9ce30c5c8d114236c6792615630c498e7176186648b30e72f46d93e17630c4d87b0de27c5285e9ae334678c51c6344971d66086713a13a172274b30cd36c2cc49962166418599a218a344678bd15e488538e717e33c6185310e314578db13a2f48d0b1122314578d12542bc6c942182364ab0dd2ec10e6c8db18631ce31d65b8618618f21d44987d1ae39c1f4b708136c36cbd0a51c40f25e8b7156294578cf17e5082443298633c5b8db2cc24c2cc63982334950a5166142678c334420c678a131439c4a86f1021d46287d1361c42985592636c578a11a21362ac578bf33c2fcbd07395633ca51ae5484b88d0c3274488951821bc388c514a344d906914a30c468468ca11a608ab08d2fc3445f93a1265e9921420a91f4ab186254364870be2f42a4c518e2ec5b9c63accb)))))))))
(br 112
(br 110
(k 7 23 0x13a3542cc5e8db15a6986591a16e2a45a8830cc34c7d0719a632c759120972f4911363143acb115616e1666998218a5c8cf0d31b633c468ab1362e46091e16a688478a91c6314408cf0cf25c1dcb71a2668548bd39c648d7)
(br 106
(k 7 29 0x1947587593e1cc3885994a0e6198758822843685e8b71e44c87389f0a12dc67853132418678df26c32c598cf23447832cad274304930df2e45585e8ad30c2f48504989f1ce6c8b70b316e7587393a214244a70d930c5585e8b71266985991e4a85b96a1b234c7388515623c6f8a516a58819cc30b733c5487b1b21ac368b111e38c6099a1621564a8d318a2cc5c8df16a5f8738df35c2fcd1)
(br 102
(k 7 19 0x1b637c658479b22b45d8c10cb2a43447517a1a21d45a88f2fc37c568bd16a2fc670db1524a83b98a15a19c4186298215c3b8df33c1565689317a28c2c8bb0cb30c3584089313230c5a98a37c478d125c19c6d8a316a3245d84495e34c478791622f4b704295a28c6589d15e1962b8b718a2d42bc6594a13630cbd1a610a14a5b8a92242dc658a317a7586991e538e3)
(br 98
(k 7 28 0x364ad1922dc518490d938c274a50ae24c5985192a20c4484589d204364b90d92d4368bd19e2bc4d85183b96e1b4678a717a2cc6489d0fa758b105693e25c3d8e319e16c758719462dc4d89309b2542184a90a19e2dc2e8b52c43e98213a6d82c88115e10c2289b0b72cc4a8b50d61bc3b8650c636c538c917a5f8d1)
(br 94
(k 6 13 0x1863042e4498d919229cdf12a15a658579b638c124358b50ce27c448a71c626cbf0df19234c608af14e38c6d96e15a37ce7)
(br 90
(k 6 17 0x428d718236430cb9126182738739321ce468b30c3166364af0d72a47586982d9622a45d8a72fc2b4d10bf1a26f8db)
(br 82
(k 7 20 0x5733c5d86793629c3249f1262ac4a86792e1dc6d8678bb1b65787b0571765885d8d913e33c5587b1b66b8e30df0ba1e42bcd71822544b8b914636c3b8bb1965b85c8ad0cb13a2bc2288f10227c558ad304538a1192738d1)
(k 8 25 0x618bf16e304588d315e0c116e28cb11922ac538971426b86b8d927c254b306b9823ac6981f05232c5189f0fa364648b312e5d8648951622346d8cb1322fc910cf097304a91a20852e4548c90ce35c5b86b94217610a5788115628c5b8da1d633c518d91d42c89108d15235c3b8a10d73446c8fa19e1dc9b0bb27c2e4b30572c42fc9737c2e4448b10962542a42643a85f92a7189f0a924c4b8df3044d8a7142344649ce09b186608bb12e37c658b315636c688eb1a64e8338678bb1661bc509b234c22c811362547187b18639c254738cf30439c698bb23c34c7396218233c3392219634c9d0c33ac284254d31d65b8458951ce0fa658a11c66b81dcdf34419c458c313a28c648c11a235c4a8a727cad))))))))
(br 110
(br 117
(k 7 19 0x2cc26c9f0fa2a46d8509222ac4a8830992b42848d1463642645797e16e6582d4438b31b26584397e2944d8c515228c5c89f182588568b10ad21c638b914e344578bf14a1163286907f27c32c418e21461fc770ab3646297a152344618c517a13e5085e8fe1625a8c10c72dcd5)
(br 108
(k 7 26 0xfe1943b8a715a658c513e3346b86f986186678529a21464a82accb162294518ad1522a837cb11c623c438491523147d0cb0df30c6788714e0944a85518a35c2586110c294b916a0f25f8338b913212c678d10ba1f45489111225c4a8a331c6986f8c715a2e45f8b124c38c458ab2f4608e7)
(k 8 32 0x2e4508b31a22f4678db1522b4619a616c4d8670e61fc498431162747385689d1022a44f83b0fa2fc468d514e33c628991222e4c70c31a62e431c5d11e1ec2e48b0fa0d63f88909f2342b4a5122314548cb0c335c2dc638cf1ce27c628d521c38c5c8a1152518518cb324df02ccd332c32c628cf11629c5489316630cdf0699c6488bd12a2fc6d8e70e731caf0a11be1aa57887196314558bd12a18e7386997e1be618db2d404b9ce618af07f10e2bccb1460e41d4339c61a45c85098a2b45489f0873443445496a6f8830df1a2558db19e0cb37c71922354328bd17e254498d72c439c6388b0d218e498d11662dc558a11721b41d8a31521523248f1b614e6b8d517e34c4689b1223146f98218e2943b8c913e3444186896235c438b91022a4284588b51a22fc6384b10e2bc6489d12a598d30d33141eccf1b638ccd)))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 5 17 0x2943896e314688b11862ac5f86093e284568b917a33c498db)
(br 96
(k 4 14 0x38c38cbf19233c3d8d71862844489313e2e4558df)
(br 78
(k 7 29 0x3241643e8812dc368a914a1d65387598a2544b8619421d65c8b107596e2fc3d9ae0cc35c8d0c52643acab1a223c278bd1461863144b88d1323246a8cb17e196324b108926c284ab15a18a689be1aa1d6658810d624c628a10ea2fc6b8b11922ac5e89b1a22a44784f3343243a8eb156294538d712a1ae478589421ec2dc9711a26c6a8d138c26c6a8b70ad3ac528d10f62e44a8bd18a334db0d51962cc5e88d1a2314618b91ae36cb5)
(br 90
(k 2 2 0x2fc79)
(br 60
(k 7 24 0x17e2f45989f1aa26c324a50e325c668c71861ec408d71a2284498cf1721a236c538e30e31a25886a8db26426c890d11c6294448ee32c2647d0c71864685599e1966484d88716e29c638d51725f82dca517a6b9be0cb1922643a85f13e5b8a515a2fc5e8508bd15a264d51a233ceb0a71562c48f0eb0eb3546489b17e2344f8c718633c4797614e33c6d83911e30c688c71c635c95)
(k 8 28 0x18a10e2b44f97a35c2b4a50d7234eb0b724c294c30d72cc314d509532c2645b8c32c4314468ad18e30c6d8cf14e6486d8991ae30c9b0c917e33c5e8db18e2b44a8330ea378a911e1b43346286d97e1666186f1962244f8b70cb2c43246594a18a3d84f972196294ab17a18a2dcd737c2344d8eb0ee2044b8951aa314588d738c6712212e35c35c628cb11e30c588b31c62acdf0e335430cb919e08e1966a8bd18a2ac4d8e30cf2c42f4b319216e6b9d619e35c5d89f15630c528db12223c4c86a9c6368cd22c33c38cd719a3ac5f851344354668a70c5186334538ab1722c4688a90da6f8bb19e2fc3a8b71c65083d)))))))
(br 106
(br 117
(k 8 25 0x4f88913631c3e8439161d42ccbb15613e5085096e19231c5d8b135c31c9107516e1d8cd16a17a106508d312a1d4488bb07626c638991dc35c5e83b16a2c44d8f60b324c508971222eca505992a3245785b97631c5889b0ee2d4668bd32c15c5785314a2643b8c71761acc30a10c324c30c9d0c7244528699622dc2f4bb0ab2d46695a0c119a34c5592a1ac6f8b51362f44c8a910631ca70b31120ee5289b0c6284268b719206a294a91860d65398a1762843a8b51122ac1d86f18e22c6181795a29cd1)
(k 8 31 0xaf38c2684291e25c5a8bb0718af12a344618a9196d891a1923f8990ba10a3c8658850323446491210c5e89d19e26c508578b71862a45e89d18a2d44d8c914e34c5588919e6089f19a2fc6b8c71262c42f4578b31ae34434cbf0e318a4882696a17e6d8578db2c42c46d99a0b330c668b53662ac718d11b6314579421322a44f89b0ba5d8588db1362ac4b8a11c65286d8bf19a27c398b315238c6994e1422a4368bb0c52bc688931a66483c8bd0ab2c4688c31062ec5f8a713211427c6f0ba324b937c568698db1562f4528158cb17235c688af1242bca70d322c34c6b0b92c45b86d9421722ac6d93e17636c2e8b912e3446582114e27c588a119e4a8bf0d33242e45f8c50fa2f4448a712617e68849956324588a11ae6086495a17613a608b91621dc4f8a1112324cd0bb26ce7))
(br 104
(br 115
(k 7 22 0xb51b4528ab06e3ac324c70b71ec5e8579621246685793221c4d8790fa17a29c3982291233c4d8390f22ac478a512616a5f8759b631ca305f91a5483c83e88f126698c719e254cb0669462bc5f821ccb0fa2ccc712a3149d0408c527c4188f09f35c4c87d15e0ea498669961d613cbf16a31c0fa5f8bd1961c4478a928c13e4a8a71962d45e8d7294c1)
(k 8 26 0x6d8cf19226c4389f0af35c6389d0c12b4324c509f28433c7b18671833ce32f4284990b71ae23c2c8690f626c5689917631cb11563345f8931521920d3204bd16e38c4f89111e11e224b10b11045f8a90bd1161cc4086f1a638c3a88313e102648a927427c6d8c91762fc6b8fa10238ccd0b52b41225e89d1c614c5886f1761a42f4ad16a1f44f8a911e5c82b8930a22d44788910632c588bf0cb17a4e81d89d0c62c44d8da1d435ca90751f4ab07718a38c558a726421c5785d9721923489f0ea1f42e4ad1361ec32cab18a6785a8c90ca1c4398b70b922c6b8cd09e0f4c737c34c518cb13230438cbd0db334568ab18635c498a929436c3b83592a2ec548831362742c86509b3141dc628bd1521f4cf16a12a2d44d97e19e528608db14a6685e8e311a2442f45f9be36c38c4094634c304a5152538558508931321acdf21c618c709f0c528c5d8a519a31cad0a717e1dc4588714a3245d8c72cceb))
(br 102
(k 8 27 0xb33ac558ad11e2e44a8bf0b232c3acbd0b714c36c5f88f12e1c44a8bd30435ca709310a23c4b8bf19627c5598a1ae5086d8a717e27c388ab12a2f447986264095264538a50a33145c8bd3ac4f8b11b6324598c333c548d300fc5096630c19cab16e2a4439b635c648a70a127c4c8b90529962e46497a1b626c36cb317267824c658ce1b44f8a10c62fc5498a16232c9737c3ac4c8b70da2cc6588f16a33c608d32ec32c758d318629c3689511a18a4e8bb05392a608730952dc1a8a30991462dcc906494e2e4518c517626c9f0c30753245885d0fe35c51859196478498cb0c1186284a718a2ac588d72a42546085194e30c6485f0a635c5c89b2f4e70b119636c4c8cf0db32419ca712e2e4598bf16a2446b98e19226c5d8c318a2fc3b8bd166294658a11b6578e3)
(br 100
(br 117
(k 7 16 0xa31c635c5f85913a11212e2c44d8813145f8db37c5485785798a2545a8931322fc7396e18a2fc558d313638c4a8e71f42dc6b9661ae34c5a8b711a38c4d8df1566087386988b31c6f89d13e38c27cd70971ce5a8338e72e434c6d8e30d731ca50db13e4685497e0e624c7396e5687386f0b12cc5b8bb17a38ccb)
(k 8 29 0xc70bd3042985716228c304a50ea35c698c50b722434ccf08516e25c7d0a718e2f46b8c32a42dc658c119c2dc698a127c22c36c852b431c5e96a7189313218a2a46d8790571965283c8ea06b314650cb33c398529ae1865a8c70cf13a31cbd06b17636c4d9061864685e8579b65385d8db19e30c6b90213a25c6796e14e1b61944098a31c2d8a919e14a5e8b11865682486d0be2dcbf0af1462944e8b509a2b46385b9420d65e85093e2fc539726f8284d319e24c5e8cb1324a86587187114228c628bd09a1545294e33c4088513e1cc5b8890a30a316e30c0e87514a2a4e31b633cc70c72c44c81d48f04f14a2842a4a71f42c4c70952f41f48908f1c63689f1326082543a87d3044c9261465785397e18e1c633c498b1142569361a628c4f8932e4e705689b31c22cb713e2bc3889919630c5e87d0da2445f8c11762946b9661962d46b87509a24c398891362fc638c1186264ab))
(br 98
(k 8 25 0xe331c4b84f9a62945085a99e2b45f8d70e31ae5e8c31222bc32c508db1a617e4b8a314a1265b8c70bb2e4418699121b625c5c8b118e1c4448a526431c9f0ad1b66782ecd31722c45986995e2fcbd0c31a66b9be146558a70d719e36c498a717a2b436c274490ea22c448a11762e42c4af0a527c5f9be1825588d08b08336c608b119e1264685593e2bc4d8bb31ce70d712620c38c2942c99e35c428458da2ec319461764089d15217a136738e316a274ad0cf0cf35c4b0bd12e39c678ee1ce38c6791a19e4886f9861ae31c4d8bd2ac2f47192a162598a70d70af2c4568e31ce37c599821be1726b8429c631c4b8b32dceb)
(br 96
(k 8 29 0x4f94e14e5e85492a1ae288ad0fa2ac4089907524c3189d0d717a618c71622fc12a3c8c714a0dc6b88b0c62d4618a732ce70329ce29cb90e72bc468b312226c678638519ce2dc588478af146264db0b11964b8738f61ce36c8b0db2cc32c9b0c72f40e64a8478a12d4538cb1362f4639861a636c5f89b186679c614a14a1123187314634cd70d339c3e8ad13232c33ce30e7196498ab0529ae4d86d8e320c598718bf19636cb506d99e27c7397a15a6185a962758df)
(br 117
(k 8 24 0x1362cc6185112e0fe638d310a38c678a30e718633c8d0c336c1c64a8e719e28c990e72944f86d8b317e1c64388517631c518970f627c529be19e2c4718a714a36c55845055264438b304a2442c432c950ee2cc214e31b6164498ad19c0c82dc951c636c9d0cb19e35ca12d416a1ce4a99636c638bb1ae244698ad2a41c65b85b9be27437c6b0d21763d8e70b736c31c4595a16e36c5d0db1c6618459522d433c6b9261c63e8678e32ac15a6b93e19e2b49b09f28c34c678e315231c578b51be28ca70699ae31c6d8e70e720c4d8a119e5897215628c31c7f14e2e414a3f9a619e34cb10ab26c33caf0df18e2b48705f1422ac2bc5385f15a519b61b633cbb126274598588588e3116678911362fc6388d15a1be4e8d30da2e4cb0e327cbd)
(br 74
(k 5 15 0xad0b716a172568871ae36c538911622fcd30e228c658cf)
(br 58
(k 5 20 0x39ccb15a33c6d83b1161cc4b86934c4e8c30d32dc5f8911ae2c4188df)
(br 115
(k 7 27 0x1962dc719761a64e8610b52046d867906106288449ae18e34cad0cb14621c408961c631c6d95616a35c5691e15a35c6d86d98e1548b0b715a0e4558c31ae37ca112e16a31c4e8fe1be2ec6396218e4d86f8b918e5f89f0df15a1be28c5b8b91ae11222cad06d12c2a46b9561464f9a62fc224618e331c31c9b2f437c5d8c716234c6b8db19642832cd318e36c4f8d724c34ca7)
(k 8 31 0x17635c698bf13615a658af13e0c738c116719961226185b95e186408930b734c31c9717629c30c578d317e6789f09d16e2cc1d8c30fe24c658c715e2fc4b88116a1f46789f14e2e4d71365e82dcc719e34c5a88915a258718bf0b935c6587196a1c6638ad1741c62b4388b90e61966389b1022cc4f89314e2a4698bb2f44486f9ae2a838cdf0e332c498a315e2ec678d31321c65a89f18652832c5f8831ae23c4b9c61be5586f9662bc5d8438d734c37cb50e31ae618cf1940e31762d4d70e61fc3286b90e1ae4b89b1721f4418a72f42286f91a2144c86f94627c568bf04534c578b719e50837c3299631c6186999e2645f8971720c4112164df19e2fc6383112e2b45b8d32d4468284df19626c37cab15a144428bf11a27c538971462bc4783118e1cc698b516e33cd70bd1f42586d13c15a6186f9962d45986916e2fc2dc498c316a2b4d312e1a66b86513e26c679621c635cdb))))))))))))))))),
(br 117
(br 115
(k 8 24 0x830a71ae37cc10b31322fc3a8910ee1665a8a53442cc9b0871aa6584a88933c3046d8cb2e4354ad0cf30c638254cb17233c6186394225c528d52c428c5f85c9362b46f8c71063542f8b30c72c425c5190e1c4344ab1820fe26c9f0db2a428c548b32d4bd0790b137c608a915a30c6b98a0f23146b8af19e30c638a91962fc5b9761963046a8af18a284304bf1361aa5385114a1aa3a85d97a2e46185099e17e5685c9b634c9d09517a33c688c515a30c4799a16e1a6568a30a32f434ca91962c4608c519a2fcc9)
(br 106
(k 8 27 0x5686714a244708a731c698c913a0f65e8c119a14e25c638bd0ba384608cd2ac19212cc5132334608d71ba156538d10c62d48705095a0e42586f14e33428481126618498890c7314538cd0de5b8618c53641b43a49704e31c558731821fc618631ae28429dbd13a23c278748a112a6686b96e19a254bd08337c709660d922c4e8b31821d25387916237c648448b135c2b4c727c1e45b8ab19a2cc4e8a91320923989f162374539760833446288b13e1a2618b70b72ec27cc90c5142254b30e929c4c8d92bc2f4578c31a61861c24f8c709215c649521524a85489d18e19c8b0bd12a2dc548c91765987094e2c422c4e96a16a6b86199a1923344f8bd1ba30c588de658ed)
(br 103
(k 8 26 0xa13a4214bf07732c4486895e29c2f4df0d92ac1e46d8752e41b25f8ab23c25c538cb1b23045f9461822e4d718e2dc2a46d8d70db1c4748b715e31c2f46913e2246c8ab1724a84d96210e1d4c30b110e7083297617a1862e4e9162344578a116e16e708d729432c5f86316229432c9d18e14e4f87d0a335c618a91121964986b9723646d96a14a17e5b8a334c2946085c96e224708b11866284d89d1722fc4a86914a2d44c8e114e284628c31c6668ed)
(br 109
(k 7 19 0x1321d25f8b11921625e87718e37c2fc5e95a1421a25e89d1521f4810df25c344cd0df26c598609ae1325b85e8589822fc4b8589be28c6b8b715a17a6486f8b72040ee5587d0d22c4449323642dccd0d92a4950c317e29c5b8b90b731c4e8a90c737c37c3a99235c2dc6199a528ed)
(br 101
(k 7 25 0x364b72b4364bf18228c668971921a615a2a97a10e274668bd1942f4b90bb0cd14e4e91e12e2f45d0a717a194b10d91025786e9be26c2ec588b90d21dc4d88914e2bc4886515a6385386c9ba3345e8c7136304671ae0d63a43a4b115a31c5b8b91b22f4b50ad16e19c5787712e29c6f85c98e7185a8c70b924c748af0b129c518910ee38c2f4ad1ae25c35c9f0b52dc29ccd07f16e5985a89932438c648c72a43a4649b24a8ed)
(br 107
(k 7 21 0x1667489117223c2c4c71b23345a8c51c61023146f8cd17e264c90931d24584c95a13221c508a31362cc718ee2ec2b4488b91763642e4a70d93345186c96a34c5f8b32dc304538950d3274648e31222846f8608c91725b84e95a4f8638258cd3144f8bb14e1a46f8649322ccab0271c62c4648d90da274408991d22d42b45b8d91d22d48b19a528ed)
(br 105
(k 6 18 0xe914a3045b8a90b7374374770c51bc4886e9461a24789f0931a2568579921c65586396613e3743d8e10d60c25786290a2a44d8b30d2304588bf1325e8ed)
(br 99
(k 6 22 0xb915a11671825082314438c31ba2dc278af1d21d2538688ad16e3a4950af1d21cc4b8c50de2e89117615a2e46e86e97a0ee558a71663145f86f9123a4670bd2c4708ed)
(br 97
(k 6 20 0x2dcd910e08a458d11c63845f89916a1ba2dc718b31a220c9309917c17ca90d13044f89d0931d238c5c8bf37c19c598e313a668708a5126568ed)
(k 8 24 0x6286897a384719561d24a8910973243589d152116274548a118223c3281f1222d49f095085324629be1a238c9911218a588a501fc6716a274588dd1923847197a244344a114e15a2f4688c9364bf0dd1b23142b4d10de25c498a50953a438c2e9321a24485f99219a374770bf2c42fc6e89914e7086e9464385a8479923844f87097a2444c8668bd10a2644d89f1a22fcdd0c538c3346e9421463a4971521ba6f96617e2e47186f9c21462fc488b115c2f4630952cc2f462992182438688c127c2fc8f0708b13044489b1be27cdd0dd0dd2f44b8df1564c8628e11c64e84a8bd0be2843248b3a46c95e3b42fc2f46892e29c578538c537c37c9f156374769761c61c6648b312a3747489f17e1c25081d438cad192628b5364314708c91ba1ec568b91326687486f992548718d91022a44f8df1ba324669763b4b7))))))))))
(br 115
(br 114
(k 8 25 0x13e2ace112225c4d84d9a221c4a88d0df2645288919e274374648e110e2344c8a51120753247095e16e1ba3a8a910e4f8970ee1c25589d1be33ca30df1ba31c28cb70c52644b8cf2ec28c7095a16e2b4558951762c45e8bf19e25c649661a237c5188715a384608a906098a2cc448cf2ac8f08d3342e46f8c118e254578a50490c117cad0b92dc384b309b334558568df1462245288d1825498617630c6f8b712a2bc548a71622b42e4c51561723c85692e10e4785688931c37c9136c26c4c8c111e136368c70c125420c9d08325c30c548a61825f84c8e618e5286388f2242fc6294e13a2b46f88f16e5985a8d11b62cc4790e0922a4a305d0bf124c90b50be6784c8b72eccb)
(br 111
(k 7 24 0x1c23a4658a31622845b8679760ce3145d84914234c518dd0ea20c568b70b130c749661aa374ab0c51fc3a4bf0a303b2cc418cd16a3a43a4628272ec18cad16e384274bf2f42f429ccb1aa24c698e9254166628d517a2b42ecc312225c4a8e919a5485985513a384748bf1266385989d16225c5487515a2946389516e28c5788d102224db0c718a2546d8cb1062d4498e916e34c9f)
(br 105
(k 8 24 0xab3b4398d50831d26084d91e136378710ed1342cc911960922f47696a16e28c5594a1962445a92617a2b4608c91da15a658b31260e25a8649366382247685f1ae5e8930c11c44d8cb0a91125a8c9122112598d51dc284579720ed192254c109f2ac528609aa1e4658649662bc5c94e1722cc398cb1262bc3b89f16a23c558e91aa1f47b0c119a2445a8611123545c8b32ec31c5e8639423a46a8b90b32ec354770a13343b4850c629c578b50e927c5599e1421661ac289722641d88d0f231c4d8a90e23244f89336c24c598a90861ac6d8a310e0e64f85988f0d628c38879076298608fa0d63f84684a97a558cb08d20c638358c73242dcaf0a90cb31c2b85f1562d45c94a6885a8750fe21c0da478833045389f1422941b4b90b52346785b95e2cc3c8bb1ae2ace3)
(br 89
(k 6 24 0x9d18a19c308b51c21c2298d10e92bc2b4ab0e930c2a4ed0ad2dcc70b1186384648a30ce2dc558d115e4b87917236c6a87b13e35c5e8a7)
(br 109
(k 5 23 0x14a2c44e8a912621c4689f1561cc2eca30ea16c3e87b0fe25c3c8af14e2e4508b7)
(br 99
(k 8 22 0xad1922f45586b0a92fc38c750cb3b42a46189128c28cd130418a2f4769825888d19e2944d8408ab16e11a618e31921c64d8a50ad3b438c648b61966e86583596e334628cf0cd28cd10a51925f87197a3046705f17e234378ed0ea1d22b4e30ae28c668dd14233c5889b0c130c38cbd27419c588d1192294768339c633c4d8bf0ea2f45a85b0fe27c4b8c51cc7081d4b71d22ac4e8e31c20aa6188315216a2a476885106608224b7374294c50e911e6695e1d23845a8bd0323b4588911ba2dcbb)
(br 96
(k 8 32 0x4e9c64a8b11021fc5c8ad30c6e8cb0d21ac708991422d46b87197e16224cc50b12dc3148704998a5d8d50cb0bf0b67199217632cab03a89d38c6494617623c558b109d3846e8a309d3346a8c92f430c498af176314558bd0bd28438c8f1ba1ba538334a321c14e5d9aa08f29c4a8cb17a1347199213a5f8d72a41d4238b916a0ec268c510632c748a317a184d10a30872ac5d88315a2845387113a35438c4c9622f438c5196e324ed0e91c22c44e8a11922144a8bd1aa18a1d42688f10a18cab0a73b429cbb05f32c9f)
(k 7 25 0x3c8cb0cb17c3d9562e4448a715a1a23a4448ce1524e85589733c7184e8ad30c1c6658d51862c46b0e315630c870e317a3b4618dd1565d84d8bb1c63446e8c32bc156314cb17a29c678b103d8f2688569423746a8b91121da5d8e313c2bc6a9926683743d8831aa2e4478930c2688bd18638c768bb14a1d4508a72dc3445689d17a2dc768cb1422ac538bb1ae0dc618a91c2354528e328c5f89f))))))))
(br 113
(br 111
(k 7 26 0x528c31da1666a8490ed1e43948d0a520c2bc950821aa3947d0a524c27ccf0dd19e5a86a92e2fc20427ca11861626587b0d61965f8a70922d417c950825c8618932dc37417cb91962ec27ccf214568499ae31c2c46a8d70ba1e4428a50bf31c31ccb14615e5d8578ad20c30cb516e15e294a919e5e8578b11a6284558651ae1564888b0ea2b426cc71321965e84f8ad1621bc658b518e5c9a217e35c5289b166284638bd1aa6c8e9)
(br 108
(k 7 20 0x1423846989716a14a384c50ad29c2f49b0c517a384408b331c18a708a51922c4638a71563b83e8a50e52ac478d30a527c598db18a5b8568bd1021d4498b103e13e508db0ce18a648bb10e29c558cb2fc23c5a9a20bd14a314b71161d44a88d35c2c4558bd09b28c5a89d1261a22d4ad15211e538a10b11f4dd)
(br 105
(k 7 24 0x768cf1ba1825a8c71523245d8d11722bc4f8d714a2ac1645c8d116a2544689913e304294dd0dd2fc234cf0d125c5d8b318e3243796e22c2d42d4d11da2fc678c71ae324378c1126284a30dd07694a1a46e98a2fc638a71a22dc5c88f32c2dc6e8c516a2e4528a71561f432cc919e6a8e5)
(k 8 24 0x3a46d9722a4588c317a1866786191e16a5b8658be1363c8a30b717a2ec5389710a32cc90d509d314679c218a16e648b91c21f46597e1a22dc2d4c310e2e4708e91b61862d4158971c2678cb17e5798216a3746d85d9422443746293e1ba5185a99216e314bf0b916e36c6489925c2bc6487915a264cb0db192264568dd29c374b30af17a2444e9867281e4cb1d23545a83c97a1925886515a2e46d8d10a63b4498e116e314a50e51762b4518cf16e24c648c535c2344288318a0fc4e8cf0d623c518bd0b90b726c378a71866485e95212e324a50728e91223048d2bc4c8304bd13e30c528af1462cc294ad28421c5c8c118a39429c9f08b2f4488c91465f8529a21922e46189b13a2bc5f8a509e1dc5d8bd1b62a4b505295a28c4d8bf18a2f4d71c26382842b4cb17635c6185c95e2cc244bf0b728c58865992728728af25c6785f1c2264768d117a24cab))))
(br 111
(br 116
(k 1 0 0x0)
(br 109
(k 7 23 0x2b4668b10cf3145189d0f231c5387516e11c2584d8d51c229c6788d1026c8728d92bc2fc2487518a204618cd23c2fc708ed1323145889f19e2ec5b8de14a3547688119a384729060a226c5796611a274588ed18a33ccb04a99a3943a85298a18a4c8d91aa1522bc568911762dcc30af2743b4668d32cca10bf0e62bc678ad1aa6881449d12e1d4678c511e19e29899106162448c307520436465176354638458cb18623c5d8a913e498579a6334c9)
(br 105
(k 8 30 0x17a4485e8c5294478528dd0fa5d8599361922ec6895e1ba3b87288f25c23c6e8de16e2947f0a51ba2dc4b9261ba3889518617a2cc688dd1ca31423cc90c51c4314950d10a13846499630c730b716625ca70bd1ba3942586f07e1c4648c511629c3c8c333c0e6508a50d601c2a8390460fc1fc9911a26c388c90ba1924f84f8f21dc2982b92229c4a8c3146768598ed1c21cc688c32c42f4668b11da32c5d8a51662b46e8e519e558708b11661ccbf0c516232470889166374d50b3192254688a719e192628a30d11562546795e2ec618a107714a658519ba19e2f44495a394b9)
(br 101
(k 8 26 0x2487f0c3394138418be2c4638a705f05f20c670490be1e82f849164254970ed186374628a519e488249261ba29c5a8ab12a25c7284714a518578dd1ca5d85d9c223c374678c3126314708971ca458449ae1261624a8d71121fc2589d0b11e44d8af1562442c4dd1462a4708b30a529c374708b131c254d10ab1a2729420af3145a8471361dc7287b07b33c618dd1b229c6886296218a549921562243987b17225c5d88f18e2947097e09d3245989b18e2ec558a915e1665084a84517628c6387f16658850986344324688dd234294e127c29c2e4b11ae2944b8771ba314488c31c228ccd)
(br 97
(k 8 23 0xbd126284284ed0832cc1266295a18a5b86112e1424f8488dd1da2dcd70af17a3141b8910a610c5b8ed12c35ce50b11bc3544c9560d52f4bf0489262045d8711ca11c318751621ba17caf32424c509361da2f4254d50a13145a8450c2374728cf1ec2844a8b30b32b45d86299e15c5f8ab1ae5482b45889d2f46a8671ca2d4b906a8b322c19c610d5284478370c92042a4630d72f43f82296212e5586e9362541ae4593e1020c45489f08626cb70d531c1e9b2126284cd)
(br 93
(k 7 21 0x4285295a33c158ed1561fc278b703e24c5e8688d71922c44d87d14e2fc5c88f19c4f8394bd1da508598b91aa26cc50539423843885297226c3449f16e2045985c99e19e468678d63b416e689621626a9160bf1da3848517a3145386d16e35c508d12bc126458e108b284768d519e4881248b14a1fc358b315a3145e86716e26c508ab1c21666b8a31da638dd)
(br 89
(k 6 24 0x102384274d511226c5e84b8e119a2243f88d12226c408b717a5884e98a2bc3b47097e1aa19e708cd18a418668c524c3845e88311a5686796a17e728589ba0e533c668a11aa5486e8d52642f4d7)
(br 85
(k 7 17 0x2c43545b95e2b4344bd1b231c528639ba33c2fca90bf1aa33c4f8d138429ce50831a21b25f849122354244ed13e07a19cb10579aa728708d510a2dc408fe17e17e6a8371ca29c408961ca254a10cf374b90b111e33c708971321f4508931523545199a12a31c428750b6394768910963745b89f146274d7)
(br 77
(k 6 18 0xd918a33c578b112e16e5f86494e144668231421261925b86e95a2a46288f10633c288af19a2fcd10dd35c15a648b117e2746b8b73842dc6e96a1c23745a8d717e728ed)
(k 8 32 0x6488d15e354478951261aa4f85c96e1462085c906192448389321242fc6108b2442e476902126678669521921f4224cf11e3542dcd708b264628750af2c45e85e8579aa324548b72fc669a207124c408610d222420883122294678b717e2a4668e508e06c148950ba3544787f1622e4354a325c2e46b8458a317a20c2e8b50d213c6785513a648b131c2bc6a8519ba35c388670ea0dc7689d2842b44e8b919e0f44789506e1cc6e88d09d20c548a518e0cf25c9f0ad29c33424cdd28424c5f8b70ee6b86b8ed0512fc508971a233c548d528cd90a915e2f45b8579261a22985c8a22346b85389316e5f85393a17e3884f89316e5085b96a17e1026888314e35c4f8b50d72dc2dccd0cd33c7b0d119235c6a8d913e334a30e51163445e8d92b4e1))))))))))
(br 109
(br 114
(k 8 22 0x691c22ac4a8539ae19635c7090e2ec384b90ad09732c6b89515c2dc6595e1ba1a46b8971c2164418d90f2468608791b220c5c8dd1323f86b8e115e4f832c530de2b44b8e128c2b4709660b72bc2e4708ab28c488c12c42e44694a142182658a31322bc3e8e10e118a398709020e6478529b215e598598a32f428cb91dc1f45c8791b2164228a50e217a4c8a7354284678bd1522447087112a364659120f219a5085b91a1964e89114e2ac4a87113227c6b86699e2a42acb30b71f4528c71ba4d83988d07d35c2649714a2e42b48312a314c3)
(k 8 33 0xb21a44c8e92bc598768e11d216c670c21e43549709d2ec384910c324c2944e8d718a09c6e8e926c2eca90e11522c4688771363a4768bd1aa35c6e8a30e22644488732c648508771062ec749720ed3342f4578d128c2b84b1526bc4d87116e11c6e8e912413a6695a0791922245c99a274388750fe21c518a912a3542484b1ba3a45786215e1c2328d11662b45c8b71763546b87518a254248a91d24786699e22c4f8142558229722cc1f8c519a20c5487b16233c388ad3b45e8439ba17a4a8d10ed2643b4d50e935c5b8c918623cc117e0d73a4568b919a33c6a89918a2dc5289118626c6e8e131c2bc708ed19e284598b729c3847486398a2ec5f8628ed3043748f07698228c5d16e10e1cc7099a146384bd0e93545c8c91a26987085698a2ac548a517a2545d8b70a711a32c548bd136748c11a22fcd9))
(br 107
(br 116
(k 7 23 0x1da274458a70690822e4b512a1163286a92e1425698e1ec4d8508bd0b61365886d0fe0ec33cb913a6086398608e6888916e07619c6184f97a0d2288b909f25c31c930b92745b9b218622c4b8b513a3242387b15a2aca50dd12e2045b8d119e3b46485317224c4e8af15a29c7d17e26431c388c316e15c3c87b07b2d4254c1112214558b90932b45f84d8fa32c32c8b0ab264d3)
(k 8 32 0x6c86c9461244589713210a364628cb17e1c25c89710e29cc10e12844a8bd1a2334558b304c86d3046684a9662d4304970fe144448730ce2e44288f17e3844e87d11617e6a8ab0b91821b2618a719e2c44c8b31aa518508cd17a56830c5e93223c6c85694233c4a8d5156659ca0d9384648c51162244b8ad1aa08c378491320ac4a8d10f22f4558b3196334930a110a25c3587915626c4987f0e628c668b7196768384659ca18a608728b30e52c4688e110c32cd51263246c95e0b116e608b519a19e334ed0ed1fc394709361c23b4d10e11a2334890a51da3347d0c13146189307d1166c85097a1726a8dd2ec3945c8b31863744b89306d0e232ced17e1965a8d918a384c709f0b1364628d117231c648bd12a2cc558588658992244b8a71162cc6485118e1d4ed19a394d3))
(br 105
(br 114
(k 1 0 0x0)
(br 92
(k 5 24 0x3a4588b50ad31c368b712a1ac6085398a0e43149b1962fc668d11121fc618c917a2bc598dd)
(br 104
(k 6 19 0x8f2943a43994e14e6286b0c52fc3b8c31222f46e8668bf38415a538bf17a14c1c89107e374490e92c4598d90b52bc638c9)
(br 100
(k 5 23 0x19e5e8d912a29c7089f10a2946688f0ee2dc5d8c315e2ac588c5196354518c7)
(br 102
(k 5 13 0x748a117a2c4538bb0fe3144a8508748e6768509661c26e8ab)
(br 103
(k 6 22 0x6c8bb0a51c25485491628c2b48508b1ac234b30ed1ba2cc9b0d52bc374770ed2f41d44b8471161dc538c715e27c6c8b70ed3a4438dd1462f4a10d90d5384b115611a2b45e8e11622fc478a716e354c10c12d4304c5)
(k 8 27 0x558a916a1cc478d90c2244528ad0e92dc4d8a113e3045e8dd0b510e30c4f8d93843a4709460732b40f25598a136244b509f18a6081c4c125c2f45a9321363146190e1d230c518a21ba1566086097a2943a4af1862b9da18a18a2843c8953b4578a516e354b10c30e92943b4af17a3845b8d51ba5d8498af1b217c5e89b1ba18210e4d8af1562c4ed14215a4786294a384c703a4d53142b4e10e936425ced0bb1c23b46296a1d2548508d90c33a4c10559da384c729c224538d90c114621c4c89f15e18a288a715222c224c7176768790e12d4558b11aa5986287495a3846a88f0ad31c384a90d52dc2a44898618e4a8dd17a364bf0b10c71327489115628c5683a4c722c5f8768c5284314970e92dc3a48f0a529c598dd0ad1ba7082249716a3146e97a18a5481dcc51c26086e893354cb)))))))
(br 103
(br 116
(k 7 25 0x3944d8b706f28c208690fa152214af05f13c3948b0e520c394588c317e23c5b1921e45d85d92e2b41ca4d8bf2745c8a71260c325c2d8331da214438248c911c378409722c4394bf304116508a71863045d897099324284ad0552dc398618d62a4c70bf17630c4e8951462a45c8b712629ca50971523243e8830f62ec508430b21ac5f83a8a9264224b71aa0c25986914a31ccd)
(k 8 26 0x2dc418891463545d8d916a2ac668c313a1325688f1921b22dcdd0bb16223c6a8c119230c870ab162324528bb13a30cbf0a90c3364578c92cc2642048317e1dc5189b14a1646284d92a3542dcab0e21e42ec518671822ac3c9420922e85a95a0c31249d32ce517229c4981d4d9176324538c31361b22845d84b0be1ac498c31aa6688f1622fc5785796e19a6285b8c50ba3646187911e1bc5c8811962b4649820cd2bc3c89d1525282ecd9116274b33842fc2ecb308722c5589f0bb0fa1ccc91462f46e8284649824d86c8d51464186c92a1ba324708bb0462f44c84d0d226c9318a13a26ccb0cb15a5c8714cb1763742c8c510a24cb514a30c2f4498750d620c6c8e131ced))
(br 101
(br 118
(k 7 23 0x254364748a106122c5894a1dc21c5696a3142247b0a527c3a47f12616c708b30e13045181244f8ad0826c85193a1bc608470c722c5f86396a24c17c4b17a31450972162156728e10ee304234b91762d4910d118215617c459b217674828902244498bf1464d863820ca53946c8c10e9314304508ba2742cc6c9aa1d25a86c8e118a284b92bc22c5b89d1c22845c8b113e24cc3)
(br 88
(k 5 24 0x2a98e1345989f17a2ac364dd14a3145c8a11a22fc6486f0f229c488bb182334518d5)
(br 116
(k 7 25 0x6692e0d25288d0b72cc1fc5e9863841fc4505a92e3d82389d21c2b84e9121ca628a10d93741fc4b8870da314458b31ba1746f05491a374a708d2e40ce668b916e16c278971561e47088b23c3146687916e2646e8e110213a508bb12e1865a87094e578294e519a274bf03c99a4986c830cd93149f06c91a132558bb0de23c4b8931421a45c8bf14e3842e49f31c1cc5a8b30c225c5d8dd17a23c5b8b913624cc9)
(k 8 28 0x334ab15e364688bb0632d42b45094a28c2acb317e13a16a598a31022ac6c87112e344c30a10a92ac9b061956294458af0f23445a8bb22425cc50d123c3345a87714a28c30c970863146388f1a20643c8bb0de284990c315a334638c50d20ec3588f0da2ec508bf30411e3d85f986334598c11aa21cbd0c50ca3544485b0be13a3b82f9a22cc6084591e1c4268bf17a649ca3745c89313e16629c29cd919a12e4086c90614e498668f618a228578ce18a5e8538f214e5186c8fe12e478539562e42f4bf08b35422c669520973345694a19a2a4a10a91765b86c8e21b2448d108b21ce1))))
(br 99
(k 8 28 0x2dc6183f1921ac258ab10a2cc478730ee0d1324418ab28c538bf0dd1921a43b8c317a6085c94a14a30c6295a1922ecd53946c8a916a24c4b811a429921562346713a2844f86697e09d334a90468a122c558951022fc5a8b31462a46c95e17e2845a8d91923f86498215e1924594e10a19a648d918229c5f9721423647285930ce90339b21d2578c30a9344388469361a2608b10cd1d25c8578b21ba5686c8b308e4286e97a19a4b8568b912e2eca508707f10e4c8b108a2a4528e51365f86a96a182354588e917a36472956768e1)
(br 97
(k 7 19 0x15e2b4628cd0d91822b4bd1a2708bf14a22c304578b106707f3146a8550ea23c438b51666c8a10c12b45b89917e7485e84f15e17c3487f13227c56893192274668c11665486a8d11521c46e86693a2c43f88b0c22445d8811721dc4f8ab3b4364748d116620c5d82046c9d2578598a31dc3a4a50b31a24c85f8712e40de3e982164668748c11722cc7697a1b22fc5e93a2b4e5)
(br 95
(k 8 28 0xb317608b24cc519220454887384518630ab334334bd14e20c5289d06a8812845289d1622dc4a8431923146e88f1061421aa7089518a1ac4d8b70c93743246e9461925290a2cc258b50d52bc3145c8c90e65e9ca1aa68826cc50c53345c85e96e28c2e4930e51bc4b8511763542bc6a94e284152669c2142304d10e52c43544386713620c2b8ab14e2dc688751ba2a43289f1662c4629327486e83c96e3245589b16229c5a83e9662845d8ad19a24c6888736417c1166a9b22244a85d0a625c3387b18a1622740f8c50f6498dd19a3441c4668dd1a25185896a1aa598a51763845489b05c9aa314548a514e2ac3787d13e2c4e90b11ca25c6e8b31462a45296e0d512a6689d2643546e87b0e2384528a12b4ed)
(br 118
(k 8 22 0x3846483299a14c468d50d924c4a86715a136384a10559a25286c8cd3a4324dd0a3126294458e52642b46685312611c5c8668c916e748a3096244708498d51921725e87495619a258488612dc519b21ba16e428d514e254708a323424c649121924f85688319a324e518a598568669821166a8791a2384518771ba3145e89f14a3a4a916a0691b2708d10e91a23144989914e668a90b71ec4e8a50d9182568668d1156488304cd284344648a1394314b51ba5d84288716a25c418b309b324628a71723943383d8448971822cce916e2e46299a1d228c598dd24c6c8508a70912cc3a4c91ca3646e9761b2528214439d22545a8dd1463649d0e11422ac5b8a519224c6c9a219a0ee5085c956344528e516a24c6c8dd354af)
(br 116
(k 8 21 0x498e119a1264b8d514e28c6884991e2245889f0dd1a205c3d88912a25c2b89d0c92bce509b1aa2c4d90dd15e408314bd0c52bc3347f142344418e112603e394b30dd17c334a50e52c45389704b1361a24b8ab14e2a45a8b11426c86684d9b2234518ab1ba29c2f8b1166448669925b8628b50ca1cc428a91aa08c3d85713a2c44f8a7067166344448731aa2b43b8a913a2943d9ca4c829c459b22f4708cd15e264508dd053324334649a214e2bc728dd26c3644085799a3946e96e0dd364a904d99a374728d1304bb)
(k 7 23 0x15a31423c9f12218c538b11661642f85b91218a4c85b92619a518dd0c52e43146c8e23440be6a85489f3842e4c50b91c2354b10e129c364ad0bd18a6688d0e12cc26426ca118a2d4568cd17a6e8428b918a2dc6a82502613c3d87303e25c314bd16a294508dd2ece50cd09b3946285f13224c488a517a324688b31ba5585c8890fa10c3187b12216c548a114a2646a8334b92dc518354708b3394d116a29c648dd13a364af))))))))))))))),
(br 118
(br 114
(k 8 25 0x4d8c91ae3844b8c11d4304a71722c4438344c30b137c678871223044c8609923542e4a50d525c658be18632c6b8a51363845897a0e117cc502f986568618d119e31c5888715a354528812342b435ccf12a3145c8bd13630cb507519225c298bb0ba33c498a30e61f46189b1ae384628871725586b8e118618e30cb90b9324384a70b5172438498cb1b2558558b90e61ac950b931435c708a5196224d10c710e2b45c8bd13e3443b8a718a2c467922248314e1186344438992dc16e354679b2264428c91c23442dc688c91c22ac9114e2f46f8419ae1ae5c8c528430c598990b91c2608d518a668af)
(br 87
(k 1 0 0x0)
(br 105
(br 116
(k 6 22 0x25cbf10a21c288cb0c13144c8ab14618a3b84b8cf146448459521826684494212e2149b0c52542c4c308729c6b85396a15a2ac618cf16229cc7)
(k 8 27 0x6f97a254468db09e20c3e89317e1c41565298a29c2e8971520b117a35c4d90a1ec558870b124c738bf18633ca31921422c42246798a2fc6185893e18a5485b12a1425e8679ce324ad07b14225cdd08117a3145985d14e38c28cdd1562c4649321be29437cbd1923144b8cf1ba30c6d0ad1ba5a84c8bf0921ac588570e214c2e8510da2045987710e1ecd909911229c4986b1ae21c2b4a917e638528c711215a588c512e364364ab0d61625185a97e18a5982449f0a21ac408ab16a264bd32c324438250c22a45185697a1bc658c50a32ac2a4990832941042787a192428538da2d4588294c50e22245893e12e29c5d88713e1bc5593617627c5399a36c2842b8e3176196629661226e82b47508a1242f85107e1dc3785b16a2cc4c86b15633c5898e37cc1))
(br 111
(k 8 25 0x36438c9308b284748c90d521c2846c8b307a1a4749361362cc529021aa38ca70e320c2ccd70791b6192458a51c635c408b31d22487196e0c20f65c89f14e1dc5a8870c3144628551ae3247488911a3285c8d517e36c6b8991923a4628e60cd106338bf1ae2d44598e0f2142458a713618c30cb118a264598d71922443f8e921419c7187918e30c628ad1625e81e45a97230c498c51ae658448bf18e29c498d51321722fc438bd3642448507926c32c7d0d92846b8db1d25585f8a10912e42e4d913224c254ad0bf2945485096217e5b8b30cb36c22c6c9921866b8e92742e45e85c90e2dc628a71ae334748d528c264588e316a28c598e9156324bb)
(br 108
(k 8 37 0xb10bd3244387b15a1dc2e82d0923a43587107e11c2a8a71022346e8b91c218e4985687b33c21c950832742dc8b14639c304748a31ce5587f0932d42c46a8b710e146548419121023985493623426cb50b12b41166a8ad2845597e1722c45a87f11a3844a8a51222f4608a727c2fc488490a6114348811462744a8cf1c21ec384b91d2182558748d52947389f2cc156748dd10628c374cf0a71ce13cc10f61ce5b84c9925d86a8a51c21bc2b8b310626c608528c712e2fcab0e12645d8b10bf156384568d51662ec6093e1721b42e82511a2c4408952d41a24b96e6585f8b709b3445286892a0864885f9422c44f8a71c22eccd)
(br 63
(k 5 24 0xb532c598d51b62ec3d8d10d126c7485c99e162708488e11ce3a98219c4987494a374458c918635c3c895)
(br 102
(k 7 25 0x182182598599022d45884d9921824f8990c10ee27cbb08529c27ca90bd1e4638e707918e618254c30be294598371123a42188718e25c5e8e10b336c9d0b33142f46d9720d52843c8832fc09e2cc8517a2a45a8c510e0ac368d513e1345c8608ce124638e71543546189b14e2645b8c717614c2a8619ce3a4348bd16c2045987b142094588a71c230c5d89d1b6498598db35c2f45989317e214538599ae17a5c8c308113a2e4e71aa518e3)
(k 8 24 0x2c439cad1ae3a4294d50bf16246856891152264e31722f42e43a4bf1ce3446a86b17a6587488b0a535c468e71ba13c678ca17232c678a71c613c488dd1a22f49704e9aa2f4ab0d713a214408a515630c5e8bb19e2fc6e8e713638c5496a384c718a2846482d86a94219e558449ce1ce6589f1b611a2840e9721b60ea4394a1c65a84398a1aa39c5d0b337436cd10cb38436c639d21360e6142439c632c558ad1c21c24f85988536c1d45e9d213e2b4749721923a4dd1a24b86d89b1c232cb105b9ba08a738ad1c238c5c8d519e518558c91c228c6d86919639c6e97660879))))))))
(br 116
(br 87
(k 1 0 0x0)
(br 114
(k 8 32 0x2fc9b13e25c518d51422943f84b1923ac2a4cf0cf25433c890bf184184b10c93443ac8f09b1d61ecbd0eb18a2e46890e2643acad14e1a2324758b91ba2ac5697613624c4396a182344648b90f225c5a8bf2cc2742d8c515623c3487b0ee21c5898e1561d6548cd19214418c8f0a7314314870bd1946885492610e418b30871922a4528eb0ae1244c8952d4639961960fa24875102284d90b50b5314548a310613a668cf0fe1266e8871662c4688d90dd284374314b12e42e4c71d65b84b8cb0de2fc4f8d90851222485f8be1d65b84f90628c4a8bb15a31c688b319e324c3)
(br 108
(k 8 36 0x2940da2a42287d294488c30ae3ac4487708e24cb70f628c4086b96216a4b85293227c2945a93a1a24a86b97213e6087598a17636c308811221125b89912a3145487b0ee30c5194e1ae1bcc70c72b42944f9560b735c3c8eb1862ac3a8758d725c27cad0d725425c8f0a73042a8618d71bcbd0b726c2942ecd31863144083c97a1a62a89d0e62c4508911722a4639aa1862f4558650aa1ec4d8b51622745187718224c548ad1422e4dd06389f14a3c8a10ea2f44184f9360ce2dc550b72746a8dd152668e7)
(br 105
(k 7 18 0x1821ce6a85b9260be5a8a119631423c3f86318a5284988b0be4285a8d538422c990c71ae5885189b0da2146d8a91aa31c6b97e16a354548c116236c5288518a3a86284994e35c4c8ab0f61426387f1022ec1d45d8b539c344971d636c9f0d7093314688b50b63544a88f176284638e72b4204558611822fc428a30f21dc5485598a1b46a8b933429c428a11262dc3486b0ee1ec1b4bf0bf20c3545693636c294518a12c4cf)
(br 102
(k 8 26 0xc10bf3144a8dd19e25c2fca919217e7087d1ce32c4c8d511e13e2ec598bd0cb3444d8dd142324478cf0bb39c488d51523849d03b93a3142785b12e384368511662242a9b10562a4418d110e24cb704998a33c6a86d0f616e4c8a914216e4484c8fa39c658e113e196274d10d12f4791c60932cc558570aa2144d8e117e2646e8c91822845e8cf17238c6a8ce10e0f421cc51921442584e8e31325484c9421b43e8d51c26385e8bf18a21c428970d139c6e84393e2a41f4cf11238c6a94613e31c508a51323246a8251c22a45e8ad17638cb5)
(br 60
(k 6 29 0x1a22844485d13a21c5689f17e3746d8b705399e528ab11e2cc4d8c318a32427c5d8bd354264d73ac7387f1c22445a8c7)
(br 99
(k 7 21 0x2c46a87598a2a45f86a9321863146d03e8be5b8619ae0b719c6088b3240d24f8db1322c47388719230c278b71525a8428831022843d8911ce254538bb1925687585519e1626183507a0bc4089518216a32c598ad39c1bcc90c113c548b71ae2fc5d06596a106738c91422c45f87395211633c6d8951762647d0c92ac598489aa35c9d0550b50ce738931ae2542842493a18a6587395a478e1)
(k 8 28 0xb91aa3242f4d11121166785992a31419c4596e30c17a2c4b532c06633c670be2845190a1ae354628dd0e630c1188104a19cdb88516a2183f8b719e2ac4a8bd06a324628d70460945c88110a2e8628d72b45f8508d71aa2d45e8c91ba3145b8cb274eb0274db026144238770f619cbf172374558a71ae3446a8c307599635c6d96a1d6628611c639c518e12a4142758cf16e2e4648bf18639c708851ba22c5a97624414a5f8488e13145d88909f36c39cbd1d61ce6189516a14a30c5d8e316a1f4a70c517a4086290e1766485f8b10bd2945388905f204318db0bf2e41b4c933c314429661ce2f4678291721dc5889d0d113a5087590e114598db17e28cd709315636c318c3112324408691722d41987517a35c508a7374c1))))))))
(br 114
(br 117
(k 1 0 0x0)
(br 108
(k 8 24 0x718d71ce2fc2fc6191a1ce36c830c32cc30cd10c1314284588b31526786086f17e39c6789d0f21fc4b8dd1c45c83a8c50db13e608bf15621c5e8a50d72e429cdd0bd2c42fcb30dd186678d11ce5182e4a519e39cad0618c528c5e8b514e2c47087909e64828cd7136384738c926431430cbf172284588991a22b4478cf1ce5b8718b7152294448ab1ba2fc738db0db1c4648b90ba29c5683712e1822f49f18a33c910b910e14221c7093627c6d8cf14a3244c9aa02f93a618cf0ea2dc408610b72d42dc5590e1561d49518a17e1224b8b31f42d48f0b52b44c838cab29430cd109535ccb)
(br 112
(k 7 24 0xd70922d4738a70be1465889b17a36c36cc50a31a2324124ab0c12e43883f09a0644888d16a1ec4f8bd0492b4c30c117a39c6f96604935c688b31b64786199a18639c5e87b1621ce5986691e166498a714208f24cd52dc39c354a116a114618630c3334244a90c32cc2ccbd0a313e3784a962182628609922e45597e0e70c12fc5c8c51241b8a716a1be3245f0a518a3a84e9a21be598628d11564686891e1565684796e5d8af)
(br 97
(k 8 30 0xa218c4c8b30e23145a82f9be0a63149732c36ca317e16e36c5f92a166688558de17e304628b512238c0087519a44838c46996648659ae1522643889719a1d44488d33c3e8c70ee0d63042249918a3245f85193a33c324b318e26ce71762e42fc38c488951361c65c9be1bc6488914631c324d11ae16e468cd0d11c631c6b88d1926086b95a32c850a30a914e558910d73043289b0de2fc2d8db12e2d49f08d1062dc254c916a38c2e8750ee1925f85f93e1343e83e859952688688c12e42a4db0329965184f87d29c234bb0d135c1724c8cf1ae5692618213a11ccb1be3345185f1762447386b92e1225982f9020fe628608b336c638598db12231c4b9725e8af)
(br 81
(k 7 20 0x3446f85299e284304bf0c12f45885598a1560be628d112e33c3a8c11ce2ccc90d11b6538648c51262544c88117e33c5e8db15a29455996192314558871327187185e9b63044a8a511e32c32ce716229c33cd126c3045f8c913a284378df13633c2346f9561824a8ad14e36cdd04f93229c6d8e335c578d5)
(br 89
(k 7 27 0x39c24423ce719a31c3e89d3445f8bd1c636c6b8410ee2ec2288916a0dd26c4c8771062d45487312221c448951721526d8e31ae2fcc113e10a6782fcc12ac2fcc914a0cf0c6738d111a3342a4b71821526d87f09935c5e996196196678bf1322f46b89f1726f8af)
(br 85
(k 7 18 0xfe37c6b84996a14e7386e87f2fc3c86f8a923c668244db23435c234db142334ad0bf26c2a42a47d19e1fc6f87b09e14a378d70a90f23046d96a12236ca715a65826c5398236cc70a70b92d4c9067996324608ad172628324cb18a2b45a86b9761aa37c62972718af)
(k 8 27 0xee1ae36c5b9063742486d94e34429c6d8a62c4196528dd1cc20ca117e0b532c738a519e2fc418771623746b952152264c50b11066384e9721ce4f8af0db15a2d4508dd162344668b90a127c6789717e2bc8907516e152508af1a23346e92a1ce16a628a919e3446a8bf15e648418c717e2bc4a8d515229c4485493e3744c8c91a24286a8a71ae13e5f82fca12044486b91e17e418c90a711a2dcc70c125c324cb0c1196628af38c2e46d8a519e1066486893e2b43886588339c2844f97e1b62fc7391a3142d46f8ad11a3147190e16a35c6d85311e38c6a8d11925383496e374579760c11225b8e31ae0d25889f0cd36c2dc710cb16e6f8718c72e438c5b97e152678448a71a238c5f8cd1726486a8c911a2fc6f8cb13e33c6d8b71ba5d8af24c274588a71760ca5a85d98a1966086597e196344930cb2a44f8508cb3541325b9ba1aa31c628a936c1be508db16e374e30c119636c7197a2bc9b))))))))
(br 112
(br 87
(k 1 0 0x0)
(br 108
(k 7 27 0x5c8b31a61243b89918228c3a8b115a1962cc589be19e2b49708d20c4f85694e1962e4a50ad0ad2ac599921aa6186d8d32d4354609362ec2c44687d1223046a88f15a2cc4f8d313625c718489861863a8569763246d97a09d32c4f8770fe2cc758e30c32ec29c4316a1aa3c855182628648c316233c3a88310e2d45e8e318a13a2f44f10224c5d8a93342944e862996304398950ea20c3b8bb0c12d46f88b10e6b8e7)
(br 102
(k 7 22 0x930558ee538831761762ac659021862ac8d09526c3249d0d3354354a11ba1ec2fc418d315a274648810b6284628791aa30c3499e19e214b10539262845a8a310e3745f8b11225484e89323c2dc33c670d234c518751262a46283c8a925c3149d10e30cdb0a10cb1365388716e36c5f97a17e688e3)
(br 96
(k 7 26 0x91146324618ab17633c4a88d13617e2ec4e8dd11a2d44b87518a38c5590a0ab1767393e09b0da18c4e8b51d66287b1c6294618b90c525c5584099e3245488f1ba498528d71764186b8e712a3745a89718a27cad09313e30c5b87311e3741c81d1722ac418c92cc254738b71ba2acbd0c50be30c568950ea2746e8b317a658df)
(br 98
(k 5 23 0x5182dceb1b4428871aa39c5f88d0852b43e8b514e2f46b89d0ad2ec6e8d113e32c48899)
(br 93
(k 6 21 0x812945e86795616e368658bf15a7583e8d118633c658be19e5987597238c1166f84f1561ac718a715a34c770cb39c1026f84599e2d4538d704a1fc1a891186294389cf0ce1e4658e32144e8dd)
(k 8 24 0x538649b63444c8d519e162478f21546b8ab15a24c2cc528a11923442b88f1aa19e5c8bd0e63386493e17a244598cf15220c5b8ad172248588b319e2dc538db1ae2f44f8cb192459be30c4b8718b71be2fc6b85b92a17e5685094e12a618568c91a430c990bf186308d50d616e6585b8a914a344930cf15a37c4c8d512635c6196214a2c4bd34c33c6a8cb1621625c8ab13e12a5f86988b1c65e86f8d51ba32c5f90a0df2f4ad0ad30c649d61d635415a678b30a12f44a8e71aa2c45c9be38c618dd1ae25c9d07196e3ac354689be1d63083c8b129430c850e32342dc871922e4324ab0df1265986a93a35c3ac2f4b722c3445b92a14e38cad1ce1c64b8588d11ae6f44586d10a25c7189d1ba324618fe36cb5)))))))
(br 110
(br 117
(k 7 25 0x13e126558a70d61a2304b307e1e437ca90db23c6c8a114a077304a30a512a28c570a707928c508c12f428c608df0fe30c5988f13a4c84f97212a1e41f8a513223cd50c31aa344638bf25c5b8508db1522fc3587f12632c518d90d11523045197a0fe4e8a508f0be5c86396e14a6f95a156628618db1a224c6289d14e1665b8b933416c30c791522745987f14a3142ccdf1421464b8b91aa588af)
(br 87
(k 1 0 0x0)
(br 108
(k 7 28 0x498cb07938c688c70e32fc2a49b0c519438c4d8d108a20c488c7154618c919e0ce558a30df14a38c558bf09635c8b0628c719c458d71c4294538a90a71b40f8d118e15c4d8a30f4314718c918633c6b93a0cb3144f0cb186184718c91fc2b4bd09f1625c8d30338a731c3b81911623c6b87d1021be588c319a0b4528a918a13c258c91a62f49512e2d4608e7)
(k 8 27 0x718528791aa518a907a36c488b908e20c6b9a62b44a8e714e2741ce3a89d1b627c5e8a919e24c628a71322e4c70e314633c1d84707a32c6985512a3542649118a22430cad08b2dc38ca10c52a4538639a21c6314538cf1a231cb90b913a18e6186f0f2294678a3196649be1a216c2a8910df32c508e70da2f45f8c70e334c1ce32c509be2dc9d0d322c4b8db2d437c37ccb1aa14e688db04c9be4a8739661945a8c51522fc678831ae24c4b8bd2c41ce538b519218c5f8c716e1c4508d31462ac6d8b91a22cc5488d13624c628df304186538b50c32c45b8251522942dcc1146284648db1a62e41426f8c72cc2cc619261be24ccf0e71464e89717e38ccd))))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 5 21 0xe3087224628bf1ae3442dcb11361c4238719421ae4f8ab19230c678b917a2b44a8db)
(br 96
(k 5 17 0xbf15a2dc628a71aa1ec5a8d719e30c4489513e2ac5c8df)
(br 78
(k 8 34 0x17e3342fccf1862042b8b912a20c588db11a1dc538a518a116648588b7264eb0cf1261ec179b109223c4686b18627c4188912a6b8ab1a22f4278a30c51522846b8b316223c4a86b97a1b62e85091a0be354c30db20c2c4d109329436cab14e27c3145f9721926785c895102224478b11662943a8c532cdf0bf1d635c3ac9f0f21ec4188d1361d4508db15629c6a8d138c3546485d11a2642b8711a22cc6289f10e33c618d712a2e46d8eb2d42dc5f82f0ae1ace08711522040484711a0d42587713220c2088713e2ac4a87b14e2f46b8cf1663445c8cb15a35497)
(br 90
(k 4 12 0x3e9c62fc3889f18a35c6189517236c79)
(br 42
(k 8 25 0xeb0bb354668b911a30c6786a8cd09e28c528db32c418ab1a204b1366687112636c19cbf06727c234ad0fa30c19c5590e284518618cd1062ac5f8cb22cdf08b1761d4688a31520d44086f1061f43b89b1be2946a9c616214a5b88918627c5c8bd12a33cd70a11c6354354bf15636c598bd1862a44c89508f3ac3acb90eb144c50ad19a15a5285d14611c6b85298a2644186b0d72f42fc6d0a90da11c4c9962ec588b30eb2ac5384399e2546199208b2f46d8c31aa2e45389518a1162843e82d14e35c318c311e1d422cb1196324df19e4883d)
(br 106
(k 6 26 0x19638c6286f1261ec448950ea2441b8a11b61cc6485e9be1d632cc318e1d6588f20eb32c6286f9922845e8c70b3334498c319c5f8b90cb12a3146f8c31321265f8911b62ec668e322c1bc618c914a3341e8bd172548cf)
(br 69
(k 7 20 0x33c6285c96e32c4d8bd15a27c2dc3a8890fa27c508b119e35cbf186344eb0b71721466188312627c4c8b115a3445f89b0b714a3142388f136598648be17e1ecdb06714a29cab0b933cdf09f1be32c5687b0ad21c3148f16225c538d11b6718cd)
(k 8 26 0x973ac5389f0599d623c3b89f0ea21c5089515a07c5e8c93345f8c70b735c688db19e136294638b918627c5084d96226436c811661662fcc50d1162478529ae15a324cf0a515630c588a72f4df0bf0cb37c4b8d713e31c4085694216e6286f9261ae3d8639b67187186698a2e4678870fa254618970cb35c38cb711e16e32ceb18e388628ad1c62346485e94e2cc638ab1721f44f8bf19e5d8f217e21c2fc9b1662044b8a11721566789505c95a7588f0ad27c3786389f1d6618718df35c36c6b8eb1565287587596e25c4a8ab14e264638db19627c7198a1c614e758a51721c66b86b8b92c420c719521f437c4a8de17e4f86b8d125c478db2f43ac5b8c517a254678c9132284568db1a21b433c5b8db1722ac4f8cb1862c45e85e9a26f8e333467)))))))))
(br 106
(br 117
(k 8 23 0x18a18e6485b96627c34cbd05498a408648a62943245e8751ae2b4950b323c35c648ad24c31c990f615a2540fe249662f4cb0a930c314314951322945a84993e21c699160720b22e8790522144a8c5136126438c30a613e3d86f17a2949d0b315231439cdf0b32f43148f0a91663144791615a258379321963d8a116a5886184093e2c4cd0a916a2f44c8cd18634c638c516e5384e86f926324628249661923f8a719a30cbb15e18e3241dcbb14e3045e8b31862bcd1)
(k 8 38 0x15232c538c312a698719261224c86d8be154238a51762844e85b8a719e608bd13e3345f8af18e35c5882d4931320dc2c87918a26c4e8b31c630c4f8a90d117c2881f08e204308290951523444389b17e36c4890a09330c448d10c20d46d8961365386889317e648618d710221c6d89518a324a10d707d2cc5386913a2a48d0bb192284549621422c45f8c92e42cc5384504a17c6b8811c61d45f869079214cd0851662ac3483513617c538370b624c3a8c934c1862ccb915231c588e31a221c34cbb14e5e8428d31263242cc6d94233c548c51c6528af37c1a6718c125c5682ec6785e8a52245684489e17c439a62645085d9621be4e86988933432c8119225c17a698ab0e635ca90d316e12a2dc5c9762645089f1522044b8cb1ae3244e8fe13e0e6698b9152324c11a22bce7))
(br 104
(k 8 24 0x15e5b8b51362843e89d17631c38c578a12b4294a315618e65835cd32342bc6d9821c65e8bf1323345489509d1b61a6478d719219a638509521065686396a18e5b86b8bd0a134c5a9c60a20a6438991c620c3b85696e1f45a89f0bd23c549721522e4458a318a26ccf06699638c5c8488b90e65e85e9a611432c9d0cb17a334318a30ae5f85f8bd11e17a448b535c3345d8b51424f84487d0e633cc72ac579be18e2ec648a31261c64f8950c929431c518c512a2eca70fe1c62b45190e2cc304568a1334304bf05c8bb1466f85197e3242149f1a6304628569362d4304b32f4579d60c21fc1e4559d60be658690ea1966389112a1b628c338bf1361b4488c72dc31c459620fe4c8244a71d631ccd07f1462549d0cd35c12a4f88317e0fa4e88918e12c5b8711ae2f41d48f12228cc118a2bce7)
(br 102
(br 113
(k 1 0 0x0)
(k 8 29 0x1a61762a4228c93044e8890c111210c148b50a6174648be1e43046495a1a66b85389932c3046990213a132568b713e32c9b0c117a20c4c8ab1961ac6b89b16a1a63087723c29c678c7152488448bb1965c823ccb13625c5c8c92c42f4588c11563382c4c10ce1b45089b176224618549721e4c539c6d8b317e294126162509b639c314c30993243d88d17e1425e85494e35c36c618b117e2a4518251a66584785e9462ac5f97212632c588548b130c24c9b11a31c508bf1ae598314698450e22344a89917ade8ad17e3245c8e71862ac6b8a714232c8537c16e678e70be1ae5385b9b60b25686294a20c5d89f0832545e84289517a2d46d96614a0a66d8cf1822ec9b0b117629c3c8c31ae4c8678bd1b62ecb90b31262545d9960670c65b8ad1322f4658aa1863045d8791665f824c9b16e16c5f8bd1322ecc905b9122e432c2e4b71b6284568ab10c648bf0bb26424c5c8c91320f8659660866193a758af))
(br 100
(br 115
(k 7 21 0x25c2dcb110e2a4528589961b4508a30bd29c20c6389714e1744084f30432c5b93617a254538770522042a85b17c26c658a30420ea23c610c72a4368c10a929c50823c7534c5a95a0bd18e568b5196678679320c123c6998614612a6593e2fc628af)
(k 8 32 0x2dc4087314e33c5a8411421b42987119619c568568bd16a29c418911861cc5d98214e2d4a517e35c628568a528c4f8ab0de1e4214528b517269834ccb08531c8b38c4c85e8bf1061ac468b518e23c538448ad09b284579b60b6224810592dc6b8528bf17a6585f9860bd314619221763145e8a70ce2d46386594a176448af2e42f4578cb33c2bca90c313a314398591321dc31ca10a12b45a86d8cb214418a915e4f84f8a110216c4384d08223c678831222dc6386f0c72fc5d8a91862bc9337c1626b8db0ad2ac4b8b90ba1244686f8c716a15a3389b146428c10df2fc2fc698c11b62d4bd0df2ec35c990970d22fc3b8d713234cb70b115238c5e867176658af3ac2f428cd70de32c35cb711a0e43acc51322ec4d8a712233c508c32541d6698db1222bc508b918633cb3))
(br 98
(k 8 30 0x7f34c25cbf19e1b44685498e274478ad0d235c4086996a1625c86b8cb2ec16a6096e1962e47d0cb172429c61ae2fcbd1862444a85b8b11a635c2c45f8429666182e4c317618c5687114a2b86b9961862dc699261ae4f85c99e0bf30c6789f1ae1c46d96a6f82ece31ae558a70cb15217611e7198229c5c8598b11522e4df0718a90fa2046098e2f46785d9be44836cdf1e432c548df16a5686f8fe1421524588f0722ec5588914e2344b9867386b8e31461d4278d30b21443e85713a1a416e7187d16a2ac9310a1ae538678ca1ae7387197a17a38c9b0bd0c123c498b912a2146f962146234c30c71c62dc4b8d3186568718df2cc35c5288f08937c73976758af)
(br 96
(k 8 39 0x13a2444289930c5b8a50c61dc548a70fa2ac408950e731c18e2b4e70ba11c3783f0a62a4348810be1dc2dca70e235c294bb34c39cb90639ce588b517e1862d44c8b91562fc528d317a35c5d996234498cf1360ea2fc658db07223c2944d0e72c434ca90e729c2fc9d18626c30ccf0db2ec28430ce72f42fc3586798e1fc4d8db2d42e4678cb16a2ec268db2b4e30a907a2ac0fe739a6254508c70ae2fc398a31761c4248b916a2444689315a26c6193e1c6598af0450b933c408991ae2cc558e318632c5184b0ea29c588229ce2f42c88316a0744f89b0699420b4288991ae11c408691c62cc558b11961d4738b50220ec3e8a71862f41f85909620c0e89f13619e39c6b8739a630c5a8bd0b12cc1249b1c61b65c833ca129435c8372c2b0cf0d339c5a8be186162698b5136568538cf1ae234558c30752dc39c9913608a598b52242d49315e758df)
(br 117
(k 8 22 0x19e11a6d86d9ae31c35c890d725c1ae5b94e14e4c8a30529be2b46597619e2949315e14e234ab06706735c37c9d1a622c558af38c32c5f8b71362ac6186b98e2b42fce308329c30c9f09f24c32c5b90e36cb509d16e30c6789b1b635c558992a417e6f85499612a32ca313627c18e4c86b0be2544b8a91be5687389f29c31cb90cf146408658de18e558679a62cc2b4658a913a2e42a4df1c629c7f09515a38c3286d1562ccbb09b14e6d8af2f432c29c5c99e36c33c22ccb39c32ca904e9ce36c9b12a18632cb30b51ce2cc870df2b4528d30569be2e46d8a716a2a4698a517a21c6798e24c37c598b905a284548a706736c5a8e30a234c9f0ad08530c6985498e17a6d8b31361b6508a502f9966797e12a31c2a86317e2643f8e713a2d4d709b1a628c678e31522d49706d9ce33c31ccb1c624c6b9762bcb1)
(br 115
(k 8 24 0x26430cbb1422dc568a30950df1965d8d716e38c638db2d424433c6d9be1bc638a21962e46d95219e38c2a8db22c31c5d8d715a36ca505c9c633c548d70fa2b43488617638c6788310a094398a313230c6f8db1ae1965493a09537c639620d71b66989912a10c5d86116220c4e89e1761be678d30d338c278db11635c4e8fe0e32d4970b527c3a86986995a2dc43834c9b10212a508c30f62a45f98e2c44f89913a0a316620c5f986294448d310e6f82dcd325c36c6f96a0aa37c518e32ac34c26cb71b621c718b109e1e44f8a32ec33c638ad1c62e46b89f1c42dc2acad10228c5c8c308926433849095172124df0df2a44f8b110e2d45f8d71c62747f2f42b45d8cf136254558b11be538af)
(k 8 30 0x2b430c6b90a2bc35c9f0ad32c4b80e25f95a2542ec5a99634c2e4cf1021722fc678d330c37cb314e1be112698cb19e2e4539ae1f44d8af0df14e2bc698b728c32c9f12e5e8718bf1ae2545586f98633c638ad17417419e32cdf1560dc4d8af16a1325f89714e2cc5d97a34c38c6789535c448aa15a2781866f86792a15c4f8b70e335c5389b12e5e83d15e2ec2b438cdf31c9d05e8cb37c37cd715e34c638bb12a33c5a84709e3282ac619be2bc5d8c716e2546987d14e3a82dcdf1862d4678bf1a61e44f87512a35c2384516c0f232cdf12a24c2688d12e17a568639a61962e44087d274288a70df35c2f4b508b33c5d8af2941ae30c3b89b13e6f86b0d32d42488511e17c4b8a70ea1be638bf08a1065689514633c578b728417238c5d87d14e5e8a1166294294568b718e30c5a8bf34c34cd70d21944189f12e2a4518af13633cb10b91ae234db))))))))))))))),
(br 117
(br 118
(k 1 0 0x0)
(br 115
(k 8 26 0xd10a30a336c4e83a94e1e43048313e5e8890d324c3046d9621aa578578791b65d82285e9a237c6b8db12224c5288912a2a4770bd1325685996e1be36cb505e9a625c5b8af10624c4a8bb15227c608d11be2c4b90d113228c6b8db1765f82ccdf30c274498ab0911026b8d10c22bc538b918662837c690e2134288631a22a4698891222bc568b731c2f42fc539462d4628b11ae6785e8b919e3444a8810c12ac3445318a1ae568c33342bc26cc71a615e6a8b30e627c3286396e1a4608b119a2fcc90891622a45d83392e1be4f8669861765b89b14e19a33c4f8df22c29cd315a31ccb)
(br 109
(k 8 25 0x2b44a8dd08526c528831862ac5989f19a1ba588688e925c2b4990af0e926c344970af16c2289f1262accf0c917a22c4c8de126344679be1be5d84589517227c5d8c30de2c4748dd1266384a8b11ba5482b47497a2646f8891521ba618d9176334810ad0a32e46c87f1762a46096e17a364364a916634c678a51763445881a4af37c2b4c30d916e4484e8a11363797e1d22ec518dd18e2fc2d84c9be2ac4e8b70bf1325485c93e1be588c31a65385c84c94224cd7)
(br 101
(k 8 30 0x3383d9a65e8bf0b91bc2f47d0d22044a8e10c72a4418990bf1266085e9460c72f46a89710e1ac6b85c926384648a90d2458748ee30c31c3786493e5b86e8bd2cc2c4338892342cc498c31362d43b8971922e4549be0ad1aa458e11320ac489b20d62545995e0ce3045899a03127c4a8b10711646f8930b716a5985b8df1b44d83b8b72a45e8d327436427c5999a37c5a89b08b0ce5884f98e35c5e8e91321aa5784e8932a46994e16e1ba334a715e18c498b91063845f8579be3646b8b11362a4bb08b17a18c1ec950ee1b25b8a70752a42e84a9d217e5d8609361d25c8609ae1422a49f0b50c630c4d962678578338b937c5e8c70ee30ce3)
(br 107
(k 7 21 0x28c2b46f8d524c2d4631322fc2c45a8d528419c318792e419c7188b0d61ec2985114e1aa4998e19e31c458a31322d45f9361262e40b64e9b2126558568b33344c8a30c6172528bf1aa2d46788d2dc1e43e89b17e29c6f89d2ec2ccc10ad34c126354558c93144f89d1a637c5f8970c92cc4d87d1322ec538e314a364af)
(br 103
(k 8 28 0x19a5b8df0ea20c5288b11a1e4518429362d45887f08e2ec578bd0bf17a20c4d8b73a42f4528e117e2584f89909b2944a8e10992c43a4751a62ec618b52e421c718bd24c2145b8e913638c6187f17625c458b512654817cb736425c3a4b11c62fc138bd0e32d4558d90b52a4709420a92dc718d311a3a411a748bd1b22dc5a8cd1c22bc448c32e45894e17a28c608c311a26c3c85295e22c558c70bd2ec5c9a20e31e44985388a174358b10ee30c1785b0ca2a44e8c119a37cc5)
(br 95
(k 6 13 0xdd0b7364578a11a631c6f86f8a31863a45d8b5344374374e916e22c518d21be0e6748dd14634c568c71425e86c8ad17a31c618d3182718508e317a334448bb3842dc4f86f1622ec6f8e11c6344c9)
(br 99
(k 7 20 0x3546e8d1112194378458d11ba34c328a92842c4b30a130c4d8a710a16237c931221d21d26a8dd1a2186568c909910e3a4ab0e91422f49f1663384996e1661422dc4d9aa2546e87517a3145c88b2bc37c5b85d13e324548971a629ce30d51861442986b1ba3243a8951a2224748a716e5d8e1)
(br 91
(k 7 19 0xee2345489d0a9374618df0c129438cb90e32b425c6e8e11c60d42d8950c62343798a18a5d8609aa1c212a6a89f0ca3044c8e32bc24c598af1aa3044c8cd14e3244b8fe126374668d515e2b44c8c313a458e90b314e38c4383712e2a44289f0bb2b4528c30ad3544c8b51462e4d90af1ba2b4d3)
(br 87
(k 7 22 0x408308833546e86a966176618629421aa30c6e94a1aa5385e85698a1f4e90bb27c4e85e8d11763a4df0df2642ac7485597a4686e97222410a274d108d3145d8a50ea24c4f8b9182224c90a519218a598529a2264448a71d227cd30870ee2042f4c118634c4c9c21be718d9)
(k 8 29 0x1a24b86e8d1112254428811c2294d30972cc374b10c120c4883d0bd1ba3444186f1622cc228c119c2a8650970dd2ccc30ab2d425c20cb31a23045a8b1186164648433542f4588e914a244708558b31d21cc419aa2b46c86a9a21aa6186a992194870d51d22b4498a30972ac648a51362e42a8c13342f41bc7087d1862d46e9661564586e9a62a45c93e0fe27c6c86e99a1743d8d31922f49d0d31662f4991c6166126244c51c238c558d10f6254568e90e31864385e91a1664d81d4bd186354a30c52e43549f14a324df08d0e93146a8748d617a2d4870bd1ec2ac6a8aa1d23f83c8de1aa5886f93e2946c86a99a05b3146a8cd1621544f98619a4486f8bd2645489d17234c7194e1d218a6a8d11ba38c4f86e8df1c627cc306e1ba1be628de1be70837c930863644f86914a374668e91864383c9362a427c9d0748d11ba3846f89b2f4448cd1c62445489d29cbb)))))))))))
(br 115
(br 114
(k 8 25 0x1a224c6085b8c71266d86097e1be34463893132274204509b61a24b8890d129ca305a982294568b71423846d9560b73446d89f17e5986899e1be3746085c98a27437c7b07b2d46385396e1ba4b8cf2ec6484c8db099274598af14a2ec4288b1522ac6685298231c648cf30c30c558b713623c2dc4992216a388478b71cc25c8b09d344194689661a21362989915a0ee288fa152204a70c3166344870ad18263823c5f13a448568de0ca1444d8ea15a6783a88b28c5f8368bf19e6484d8c71a237c5494a2eccb)
(br 111
(k 7 19 0x7085a85a96634ccb0b336c578c31d21a630c708b514a2f4749321c234c749761462ec5a8e11aa3a4a10bd1d25f8dd0c509d32c314d516a374668e92a41d45e8c50c52cc5584d9aa0de4c84b8d51526d88513a1965a8458438ce5d8398dd1f43749514a384749621860f2538d319633c5a8588b313e5d8619521d2628bf0e12bcb9)
(br 105
(k 8 24 0xaf2d4718c71921d43c85a94619628c990e31324b86491615e324910a32cc224a719e0af38c5988f19e5c84c8b519231c538b3284304768bb1d22e4a50cd0c13b44a8e90ed2843e860976192488a70a52e4618af1ae5486383e9da24c5486f1021025389119618c5b86795618e3a4669162646b863966568214b916e6d8518a10a13045b8b30b7224638cf08f0fa4d82f87d1361ac6b8b91123046185b956568609765e8174890a32f43a87114a32c32c578bd07e1bc8f0bd22c6385e96617a6d8c934436c5b8a719e1c429c5c9762642eca904d9222a4578992ac608c90a921c658368bb12e22c678ad2ccd5)
(br 89
(k 6 23 0x688b516e38c6e8af1c21862dc568af324374cb0569363a86497e3b4c70b1142244518670a22044c8d115e4b8790fa36c6b8d517a2e44f8a7)
(br 83
(k 4 10 0x4e8bb186324408e91c62845f8a5)
(br 109
(k 5 22 0x18e2f42a8d119218e528950ea24c5887f0c72144f8c315e2043e8b71422645c8a3)
(br 99
(k 8 27 0x16e1da4389f14a15a1c4c90c91d4324d10d11964d86086699619a5b84f15a238608c51a258819ccb13a18c1f8dd0fe2144d8c115a2dc648921961d45b8af0e626c950499a226c7197e11e2b4488c116e3d8324b718a2c43997a182324688688c62b45f85889b1a23248718a2f4418cd22c678768609c6344318b717a09c6794613638c20cc513e17c588a92842fc3f8a51da2c4678ad16e2d4488cd0c12f44d956142162768c91c614a5e8dd1366183683b0ce2544187b182314548679861523a8ab1462b4578bf3a438c274a91623b45f8a517a5d8e1)
(k 8 23 0x9f172374bb1da1d25e87095a1ba438a10e12d44c87089f1766285898613e20c478ad1723b4970e12743845089f1622b4478c50bb2bc5b88113213e519ae1862fcc90a30892445f8c50a32741bc7510a2d45e85e9d216e6b9a218a2ec3b4a515a16c4c8ab12a2fc2ec9f0bb28c1cc6b86d2a46484b8bb2e428cd11866585b8831763a43f84c97e1e42fca11021425e8910f616e25cc90bf176244870b917e2dc930972d45681843a9865783a89d28ce33042ac2247693227c6484389b2f44989d1522b43b4c51c62c4254718ed30c6a8688e335c093304588b93143d85493a1cc4a8d113615261848946354719961621624f8ed1ba38c5c8b52eccd0748c9334618619562e4378e11962ec5888b1462d4528d111e284cf))))))))
(br 113
(br 111
(k 8 30 0x2a42c4dd1da1ba468551062cc374a50ed1aa12c598d714a2ac570cb0be438578f21862bc598fa1fc2c4698ee1ca4e8658ca2dc2bc548e51ba1aa698cb214354930a5264394418b112a2dc5385097628c4687b2d41e43099e2b42446b8489661ae5286507e2144e8b5162264468a316e2b4678af2f43b4bf18e0bb0ac34c9911a204264910972c42587f0f62cc538658be0be4a8b710e1142c46a8cb1ca428508a510a5e8ad04c8a121cc72e424c5e8af0e22e46b8ad0ea2846589518e1724c85c8dd132589a21ae344568ab1ba1565f8a113e2a44a8cb1aa6c8e9)
(br 108
(k 7 19 0x910ad324548a713e274518e11662c41225597a1c24a8628fa3442ec194264c52dc3587511a6b8648b716229c6988717615a4683597a32c558db2fc2c44b8cb1822b4648a111a3446384689f1ca6994a07d12e5f8e11b6344b50cb1a629c5f87916a25cdd)
(br 105
(k 7 26 0xc12844a8bb11a2c41c8528b124c4789119e214448af14e2ac15e5c84a90e33c628ab0e215c4c84a9262243e8850aa294d50d510a3c8d105a8e13744a8ab1a2314498911aa5186e8c527c28cd70931622e4598990de0b2578a70af254234d70d723c1c4bf17627c6396e142294428b71ae1bcc90589da18c398c118e2bc378a516e3744886b1aa324374bb11e1825f8d114e658e5)
(br 85
(k 6 25 0xa517e13a6187917623c0acaf19221c6e8b31622445a85a9267285295a192374618cb29c196314e528c6b8ed19e38468899)
(br 99
(k 7 24 0x3a4b90b92f42c8c313a2941f8bb0611862943a86d1522b4378a73242b4d10cb19e23c748bb15e2cc5c8728de13a6188509d2a4324d105715e5694213651833c9b10e2dc4698a10e304568e9146174678c313a14c6d8a9264768274769823a4398d125c32c4c8a30da274394bb18236cbf0c106f3a45b81d99226c5c8d118a1ec5f8ed1762a46d96a0d12b4518c517a6b8e1)
(k 8 29 0x2d45c8a114e21c568890fa214418a51ba0af2444b9961762d4659022742bca90bd0af2d47f0d51ba518bf1622cc2ec4b8dd13e244388a916a2e442992146284658ad31429c4d88d1326b84285a95e2f4488bf0cb24c648d7093274c33946786a85787d0ca10c1e4bd1366188f0db3b4394344478390da5a96e16a5187b0c315e32c870831425484d8e22c426cbb0871367485b98a10e2dc578ed2e42a45086311e2dc628db0ca2946592a2742bcad0a31b62c45a99e1362b45a89511e3146a89d19e7085b85a99e3545299218612a678cb14a18623ce50e22cc1fc768af10e6a8c50bb18632c76972344970c50b53845784314a36c658c92fcc1))))))
(br 111
(br 116
(k 1 0 0x0)
(br 110
(k 7 21 0x344b715a21c458b91aa1d4578a115616e364a70c32d43646494a1863445a86f1a62bc2c8870ae22c468a519e324cb0b9196172618431a62ac3a8c515e3945a8d516e4f8529660cb22c338c50d230c2989b0cb1a24e86196a2e4558a50ae1662f86292a18a728a91aa2dcb1)
(br 103
(k 7 29 0x708649361e44b85d0c220c1365b9262ac194569b215e5d8951163945e8d502f9c23245e9a21c23448f0af134294a30d11f4324b50933142acc306488a3845585717620c498a30be22c6c8c317a6583844d95a314cd0bb13236cb30e114a6982f8439162546c8b518631410c5e9962dc598d313e334b9)
(br 89
(k 7 21 0x1862f434c7914e2945d8e51da10c102629b608d30c7296231c2f4bf0ed2ac18a6d95a1226b8244cb15a2c43f8b51362144f8af14631c6d8d32841e46d8c505624c5e8af17e35c5d9aa0fa2442c4b91aa3145189914a20c568ab0ab0fa5f9b216236c5f84f9aa1365b8bb1721966c9c210210a588ed1462f4558619961224689718e294314ad1ae2fccd)
(br 82
(k 7 17 0x1c21ae5e8b715a17a768768ad33432c6b8ed1c47285d9aa1c24c8508e11963545d9922fc32c6c8c92a42ec6489f0de3845b8ed2e432c6c8e50973241f8950ea2fc2d8911c23344e8a916e5884f8ab12a15c324ad1c2334768b70c92ec3e8a91ca2fcdb)
(br 75
(k 7 28 0x19615c5889f1da1342c87110614c3f8a31aa3645e85e9861b213a619ae2ac3e8558db2b45b8618b10c936c5697e1aa4a85e8a90f62fc2b86d9aa2642bc9f15a2c4518d331430c5f84f9b220c3d86b19618a648ad1da18a518628b11fc34ca70d5394b90db1962e4588bd334156438cd0d7274618b9136638d1)
(br 61
(k 8 23 0x5186a9c224c6c8b115220c35cbb0d727c2d4c50c926c384cb0c913627c418b711a768709b616a6385e8688a7324268871da1c43e8b51ae27c36cb70e131c36cc52743544d92a06731ccd0810d52bcd30648af09c2ec651a620c34c870de27c3847d0aa3946b86596a16a4a8d90b51ae6285499a1626391e0d22c4548b71925f86c8cd16e35c384c717e17a35c5f94610a3f87096a2ec20cd50d534c2dce50d93b4ab0b11463543389119a254358a11da18e2a4579961aa6284193e2d4384c90c913e314bb0a334cb9)
(br 47
(k 8 24 0xb1344ab18632c228930b61561a4568c319c7285497e0ca2846d95e0992ac6b8a71022d46287f1ca398558b50b5254e10db2342fc6c8db1da5b8770bf1363445586b9861927685f9622d4314618730539425599606930c5b91a1a2324e10c318a4c93a1c2344618cb214394578c91c226c658912ec2dc568c511a36c509a612a156688ed16236c3886d8f21b666868895142438508d138429cd31b215e629aa1860e52c4a315e20c5d8e11b22b4688bf0a31864a85e92217e1e4698af2342fc7096e0f234ca72e4274658831c23643989918613c2d8b91b615636c7084718a3246b8a11863387f0952ecc7)
(br 54
(k 7 20 0xc515a15a638c317615c3886286b9522bc638c32843e86397e11e36c708bd186196438659021c23987f1362ec4909f186588588bf1522f4398811466684f9a615e384658e521434cb70bf1b22f435c4a99a1b66986b90e1ca3a87096e0872c4ed186558658e1152324728ed1b22ec618628bb1a6364619425c86d83a98a2ac7089318635cd5)
(k 8 34 0x2c4364b91ae1162ecc91b61726185f8ea28c5a85f93a38407231c8b16a29c26875162274344951a61f4508ad1ae24c6182a8c73b42645f9560fa6c84f19a1a22ac324750d7284618ed16a274670b91b220c790e12a42e42e4cb1762ac9f08b18e27c3a8af0ce0e44188f16a2044c8a917e24c6889d314334619b6218531221162ec2eca91222d46d8b114214217e688b91da36ca71b215230c698732ac172538ab1862fc4a8cd0af1e42bcd30d30ea7086989314e2c86f0d32c41e45e8c6364350c91422d45386b1da2a4698db04c916558630773842ac688c50b236c338a116a2a4b10a91e4668d910c19a4586f18a384c70ab1b63642aced18a2bc30cd71c24f9aa04336c354c30d72ec698a30c22745f8cb03534434cab15a2c4708cd26c30c638e113a3b45d8d71a624c488c51362acb7))))))))))
(br 109
(br 114
(k 8 23 0x1ae548e119e0ee28caf0e11fc384830b91c24c8971760bd1ba3489914a3184c96619a384b70cd19635c708ab1943846e94e14e2643c8e116e2a46583f92e364628f61c2294608991022dc5d962156264538b73542a4458b71623843845885d0863043e8d50ee244b91763147306d06d2c42acd50861ec4e8639ae29428420c7097224c5703497a31c710b133c214b30a30f222c971ba4d8568b30c135c6e8a514e2ec388e127c20c518c50f2334528bb15e33c1c2299622a42a4b709713a33c9908f0f220c4e8a51622ec5b8cf18a398529b24683286c8f23846686f15e29c458c714a14e3144d92e234c3)
(br 108
(k 5 24 0x698289561ec238cb0a62e4549b30ca2742e48d0e927c3783d14224c29ce119e19e6487099a30c688bf)
(k 8 35 0x6b8b307618c378769362bc678529c23146e99a2ec3b49d06a2a413a7088f0962fc468ed2b4748579560ce4f8930be152658768529c22cc658610f2344628b10cd2e4678bd186374548371d2518750ad1961dc558e915e33c910ed3543b44d8d71221841f8c503e1544a8d11922fc6e8e91864b88b0429da20c558e908b3743b4890ed3542bcb91223246b89517e32c62893186608990d712a2b45e8d516e334628a512626c618dd1c26383a48b1922ac5989b13211c498cb18625c6285586095e11c138831ae26c4a89d15224c5e8c315a768811aa28c6e8e116250831c578d718a29431c5f3a4498a11da2cc5b94e18233c668dd18a35423c2292e18a2f87b14e18a3c8ab0a12ec23cbd0bd1723546e8ea19e4887692630c638b30e93842f4428b30bd2844587d09730c548a71ba31c558c617a5b8768e916e2e4af1a2324d3)))
(br 107
(br 116
(k 7 27 0x618b3364658bd0d92e428c5b0bd1cc364971061b22c47b0529b2218b512a2742e8af15a26c3643884f93a1fc678a51022b44a8599a2136588b93041bc2bc508b12d4538589da15e4a84592e14e5685093a6386595614632c4b8b512a1e45785314e26c5689d1f45f83648b19626c558bf26413a6c8b517a32c398871861dc688af0ba2344a89b1562fcb70b10b931c768951462fc578d11822b4d3)
(k 8 28 0xd31c231c2ec708a119e27ce50509ca31c6e89515e3c8cd2b4158830b91a60e12e4508709627283d8431766284985f0e52e47086509e0e40d8a716a2544d8b310622c579da1da34ccd0d92446794608927c528ad0d21dc5d8af19e1c26189b10e25c5e82f4c3136728678e51fc2bc8b0e52cc27cd31a2136374a119a324c10a30b13045e86895a34c2683b10e254628c917e12a1ca5c8d319224c5f8c31a2708cd1561562bc569da4c8768c9182176708d31ba2f46c96e0bb15a26c7086093e224559ca2cc649aa1ca25c2acb518e2e43b4c518612e6a8b70af384384dd0e529c2e46b0c727c314768a318e2d4578e633c2845a8d31725d8708b61c2234729b20c73b4950ad08b33c5d8e516a25c618d31ba608708c13241da6983398e2545387518633c398c91823646e962334cb))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(br 94
(k 4 12 0x2b426ca11822044c8a30632c4224cd0d6324578c3)
(k 8 32 0x1423083f92e2cc10c5f156214328a70dd3145a86190e14a1d4c70ad0822fc18cc31622145388711c21c9901b1962e8518528763748d06c8a108a71ce882337209c0f9b5162e08cb0dc2943743b1ec4a81b4528ab16a29c618362b83a41b0c132c9b0c33241d46287d15a33c5188d12e2541e4851761fc21c9314e18a5983e9523244d8c31542ec528c713621c2eccb0c71544a8650ae30c6e896093294154cb10a16c5a84b94e31c6188717615c4a8c51cc30c748dd1dc1423d8650ee21c468b10aa11a132568571161dc648bf1626c8c30bb24c21ca30ad1823a4519360e9142588bf0b526c3d8ad32c2c45689b0f21ec5092a278528b3126668508cd14a25c6e8c51b2324af0cb16a3046284f9ba18a2e86099a16a678538c716a4d8658dd1c4284790991362bc6b0af1b24a86696615a32c7494a18a334528c72c4890569b224c6589909922c5986118a2c42345890e1b24a8608b33342c4c30d93246f))
(k 8 23 0x6a9b21b24c85d0d90ee29caf0c71d429c9f0539b25285799e11a294a118219e2b4688a50ee4286a86a94e33481085142588134a116231c668d509e176578c516e5f85a8cd19e2dc628c71ac17e4286795e284558b10f63149b09f1722946688f0ea2044b996748931663741d4568669262cc4f89514613e548990669aa588530b31fc2c45983597a5b8c907f08f2b46e88719a13e408b111a26c5f8b52ec2ecc31b2095354668af0ca2fc508b515230c6c8c91462cca709314e2c4378bb0c614e5284515e1ec4785f8ad2dc2bcb30f2324508dd33ce1)))
(br 103
(br 116
(k 7 25 0x1922b4428790f6294288308de27c26c729323b4264668fa09d3948d08d1341a44d94615a3245d8fe19a3245688f11a184728451da4484c9860f611a4295211a354168530f61f44489d17e394528c91363745e9421ca21430cc72c420c649a210a2c45e8ed15e324c108b29c2ec3949d0ea2bc5487b11e1f42f8b10d21145c89514e27ccb)
(k 8 27 0x14a5088310a1a26e87d0e62bc2fcd90d91a24e85796a17e2849319a30c2bc9904794a3546c95a1762c46a84d13e304498c321c6485b8c31b23245a9660fa34454861926186518c509909a16c548d126c2948f0d116a4384d8af2dc318324931862b49d32ce514e0a52bc5b8cb0af2144a86311624c354628ad1962545586594a186228990f22e4c10af1264385691e0e66482c48520c3a8a111a19615632cc91821d46189311a2842545697220c304b13640da6085896e2a46c8cb13e1d46197634412a5088b1623442e85f1ba314648bb11a2943188917e2dc4d9667082b454845942166648dd0ad2e44185992a23c538ab0bf2dcd909a1b23c85f8a1394394a513630c2545698e18604f21c5c8970c66596a10e2a4a30411c23949f0ad1b21b27085d0e62ac5b87b1925d8428a11b232c4c86493e2246a8ab0ad1f4628a316a2e4c13b43b44d8cb142344468c515e22c588d5176334bd))
(br 101
(br 118
(k 7 19 0x518bb18e2b43644a8753844b8a1083142608439622f4394b70e512e344394ab17212e7488913e2c4344bf05d8ce2586c8bb2543846c8ca528638d9156394b50a11d24d8708d91d2182638728d916e4c8688b61b25f86393a1b25a86c972578294d91422e46287d1666a8c3)
(br 88
(k 5 17 0x6e9b22a45f8bd18a324378d113624c518bb182334538d5)
(br 116
(k 8 25 0x6c98a26c5e8e11a2224438c30d92ac5f8a712e17e13a4d82f99a19428866916224489ca1863644587b1122f45f84514e31429c629221ca478e11cc2fc0ac771221ec2288f0da0ec458a71c225c619520d912e6692a19a5c85494219a2244e8d91523844b8a713213a5f8a12bc2cc6e87b1a22745e8a711e2e4b50cd16a374548a11723445f8e12ec3345b8468af2ac328bf14e2ec438e11421b25c8970a90d25a98e17a364264c71ba2947089f1d423c4689d0d6344538651423745e8451222ec5b89517226cc9)
(k 8 26 0x590d2488570ea234388a10b724c5486a9a2142364a51462cc3145a97a0da3642e8491a21c44d8c514228c638ca1424c8c10b3156294668550d91a24b86895e15c1c4408ca1265a8c10972f43046f17e6185e85597e448508d116a31461857152174274770892ac2845597e1a2598c1063156478528c52f4c93946e8b913e1b2334324910d523429cc30d920c3146c92a2f4498bf0b314a29cbb0c11b23346a8dd17e3185d8528d50f6668e22e42fc6c91214a3345387b1b24782bccd1325b8d110e284e1))))
(br 99
(k 8 24 0x58956374598ad1823145e88f0b32dc5183f8c511a5f8558dd1764d8af0dd1922fcb90ad1a2619ca2a46c89716a16e17e6885f12e214578a90e22546e8579122d4214ad17a0a719c6e9b21564d8b30ad0991ca558b51626086184b946374478b51825c9da172234558d91aa3b43f89d1522dc6285096a28c5f86c99a10a1426a8d930c234364cd1ec11e1c4c9067364668bf08b2145b8630d91ec5d8b50b6314730a112214e6489d19a2a43d8ab12a3046c95e748e1)
(br 97
(k 8 31 0x19a17c5e8d917212a2e4c10d907f1b2609661822dc91384354a117e22c528970538c5374688e11aa17a2783e8dd25c374950aa324364610d92c4438a116a2cc488af13617a27cc10d11744185296e13e5689917e7486c9520be16a6a8b315e2ec408a10ee2e4559da0b72647487094618a3849b0c62ec2146b11a29c344314b7192184488832742e4ad0a31d25582b4749a25284b8b73342b47485b13e26c3c8ab17e1d2648e116a2f4768b919a5983e8b317a294548ad0ad344668c9304e5)
(br 95
(k 8 26 0x15e668c91aa1bc338384931763246a88310e608708d50ca2044188d0c619c538b91925886a97a146688a114a25c4e86685e98a3546e85e9a20ce5b86f0af10a4c8b90c11d4508b114e748648579d22ec6e8d10cd3842bc7096615228c9b0de22c3e8ad162284559da0e63545e8b11320d412cb31062dc628d10dd0b651876976142558c111e6c86a82f4d91da1066a8b31822d42ab620564d86e91a1ec4486e9561b25785794a15e284769762742e4609921b2324578e91bc3b45399a073142324d50a73342ccdd0d92d4579260562bc668c131414e748c51da37458874976182648609522f82c44f8d52242ccb717210a508a91463145788d384e5)
(br 118
(k 8 29 0xe13046e8a515a15a498b10d928c3749511a2d4628748c13343844b84c99226c3746c89f146384629822940fa428bd126668528dd2741945089d1d2384518511264486e8e12ac4684d8cd192729661dc2142e87312617626c23c650a228c398b31d219ccd13a29c2c4d10e92a44a8ad0c11d22f454851106274688731b217c228ab14625c5691219a628dd03c8c113a3a4298bd33421cd9106264548ad12a344629921a22cc748dd1ca4686c8a5354b704299a3143d88b1521f44c8b316a13c558dd1460ca0a922cdd0ea314224628a33342f47d13260826c709d213c0584709620c4b8ab234538a10a33946c8a50a908f18a668e51b25b86e8d9146498364cd25428c608dd1b2324469721c23a4648e512a3746c9761823644d89310a1064f8ab14a2545b8c51ba6a85d8e11722ac648d9344af)
(br 59
(k 5 23 0x7f13e5296e1f44d8b110a304628d50b72e42b86a95e254334bd0cd38425c669921ca538a13a41e893)
(br 116
(k 8 22 0x18a668e51c213a428ab0e529c528b91a2354508558cd12e1bc328a116a6c8668579ca17a5c83b0c517c2f48314a1566c8669a20bd334890a7244364344692cc2ccc91c25b86c8c91c2354608b50b318c3d86c9421424d8538a127c478230e62f46b0c51b229c688af0e64a8294d92a42d46a8a51ba1aa648388a521c3946e95a1ba338910e11b25c8688c91b22b8608dd25426c5e87d204324728dd1bc394a1152087384648d5152364af06695e364728dd152384b70c91ba3445585c8a53647089129cbb0e519a2b46a8e112a1ec438a11522ac2acd915e4c86c8a10fa354628bd15223cb1)
(k 7 25 0x18a2f45187516a20c448991222a4468a71422940bb304931722b446895056176304bd1ba18a29c4d99a1264c8a1384374970b719a6483746689115a2744488111a19a4c8e11461f4649ca29c4a86317a284529a20bd0b91c229c4c87524c428c9112284e53542dc598a714620c669b20bd2b44d8c51663546e95605716e344338cd0f65d8a31aa18c4e8a712e2544c8a51522ac648a11b2374af)))))))))))))))),
(br 118
(br 114
(k 7 22 0x5085094a1ec638a316e2ac24c4389b16e2f46396230c2f4e10c31c2448b30931862b45e8a11be5c86b9521522e4c505b9c26684e8b10fa1c44786b13e1e4284871022b44c8a916a6a8cf0df1961be398c70ba1d44c8a9146384598c51122e4669821c22846a8cb1363045286691615e5189f16e6882fca11261444489d1322b4548b30ab2947085f9721ec538bd1a26c8354ab09f37c608cf16630cc9)
(br 111
(k 8 25 0x3d86a952204598bb12e34c2a4c5196152314669b61c636c9f1161aa558e90670c738c618a315a2cc628cd1d25c85e8b7186314568971162746986d1d22e45d9921662ac5f87716e2a42ac9d17a0fa648ad36429c598db0f222c6286495e254718648bd15a2bcc30a51ae5d86484e98626c6687914a38c4a8c51bc1924e8c52dc274cb0db17638cb515619a6c8649723a4a10e307d1761fc638bd0962ac6698617a698a31b21761f44794a1a64b8a908f26c364d50b7186648658a91c6324638a32242ac6493e1463645e8a11563547188919a324b90c931430c518c91123146d96a3a4b1)
(br 108
(k 8 26 0x2b45d8a10dd2c43d8649661a63743e9320d24486988b1fc5e86987323c2b4749260ce5189f0b11425b84585f8f26a8e70339921e42cce912e2c44a8d11021dc6586b18e28c2c4bf0bf3547393613639c6e9521421126493a1ce2844f8a917a5a8468dd09732c2ecd30fe23c558a90d32546a8bd0d32cc688e729426c638b717a23c5d8b311a1c44e8e729c2c4658d519e2f4558a512a1cc5a8a116639cb90cb0ea2cc498a313612c398b511e284e103c9363443f8b916a254468a11ce2fc5d823c6717e27c5d966384cd)
(br 105
(k 8 26 0x3085d8be1942485a87f2844b86396217a4a95a2fc458a715e1c4438224b10f63744b8951162cc578db0b538c5f94617a558718dd1662bcc503987f10a2545a94214c578ab1c62a4a507514225c718af10e2accb0cb0a70f62ccad0aa2142e8a317e1f4578791c631c2b4dd0ad2a4374870da2ac38cb10b136c9908f33415a204e717a284618470ee18c288af10e1c4558b132419e124ad0ea2cc648a10a11ce5d87393217a6d8cd0b315629c3a87f1b633c870ad19a324850ad374156438b312e28c4c8c71764698209222c5085a94a204518a719e2ec2c4970cf18e5484395618e294568f6314668538bb12e2d4638a3304e9)
(br 102
(k 8 30 0x21c5786f1ce3145b85f0da23c30ce108515e6d8c90e924c36c4992e1265886d93e1d2688b906d29c2c4548e917e384688d528c2dc7488311a254578a910e1bc518b506496e29c5492e17c254a50af2e49b0a11923a43783f1aa39c618db17211c2786d12a16e3a43685b106338b10e23d8478a5172354990e91a23844b98e0af25c508b50a217c368b114631c749760c32dc518e90e12f45f83d94217a418d50a339c2dc9327432450824ca11920942986d18419c3114616c328c712e27c5f88d1523145d8692cc2845e8449462ec588a50a12344c86d8bd16211c528a71322cc850d117a4e85797213670857879142628e73042c42ccb70ea264418a10f26b8e3)
(k 8 25 0x17e1d2468519a239c6a8bd11e12a224478810b226c618e32d432c738bd0ce3443495a17232c689ae1963a4ab0b90c339c6b8d52c4344718992ec2e42c45d91a2d46b952638e10b11aa2e4658db1c23445792e1e4418a518a284648748db1c62dc638569a218e4c8a91461622b45487116e284518d51a27385b8a12243a4658a91462d4c50c529c28c4f8ea19636c4f8a314e204688cf2ec26c2f87310e2644b86919e2f45484d11a284748b61a238c6a85d99620c4f8a70cb31438c8d0a326c5e8c71123a4af16615e28c558471aa3447389714e31c678e92e42dc428b31c639c678bd324324468ab0a926c7487716a164628b115a344dd08318a3744e817caf3a45a8b915a156518b31922f42e8b1384c1))))))
(br 116
(br 114
(br 91
(k 6 21 0x5f83346917e658990b92f44a8cf1520be588c318e18a31ce30bd0fe244548b11b231c398750e24985494e0cd24c6c9661ba5d85a87517a29c758ab1524586e8cb18e3345390e0cd26c4f8e317e3c8d1)
(k 8 29 0x2bc528c912a27c458eb0cb2d432c5792e15e498d91462842846489712621c7588b16a2bc2bcd50e6364630cf1d45883acbb1664e8dd0991d62d4bd08515a1f4528bd13e3747594e15e2846e8eb09f2d42545290e14a5383483b88a5e8488c124c2d49d0930ea3ac970459c63e8e215e38c658dd2ac2946a8bd1822ac348651662446789d1625f86899a196156638d91662c4608a51a233c6e8eb0d915628c688b517a2fc759861964b8558d115e2cccd1fc1bc214992e42b4304e317a2d4338870ea29c4989d16233c758dd17254832ce319e29c518eb0cf15e4b85a9b22c46e830c5b19a598a10e32e40f23e8a72fc9b0e3102364658af1d637427c214bf1d43884c94e14e2687597a102264630852c429cc91a22e4c5))
(br 99
(k 8 21 0x568e70a73141ac6296215a508628a117234c9d0b125c224ab0609ce34cbf0e315629c5f8ea18634c9509915e1fc2f87110e25c548951a62b46d96a1726c8cd0ad09d2d45f84f12a3646686714e30c38cc11d6598458cd0ce1424e8ad18636c13a438c326416a4495e29c2ac5685b17628c578a71cc2bceb0cf2e4c90e70c52ac3f8950cd1a4448459623ac698669420af092488cd1a61a4b50d31ce438738cd18a34c5d8a71543349717e0de334b90d3364cb0ab1922d4588d30c930c498568fa13e304d908d2e434cbf35c116538db0ea2c44b87d13a1164985889317e1d44e9421ac334759661524485798a112618bb1b26a8e1)
(br 108
(k 7 25 0x2f46e8db12628c3a8991621ba658c313615c448971aa1aa30c7d1422d42c4618a314e25c3c8931726b86b96612e4e82e8b513a2f42f49b09b2e45989709e24cb70338931225b8bb10a2844a8a90ea2b43d88d1aa274cd0cd0a52dc6b83d0f22d46086591a196628d693a28c5583c8a130c6a85a8cd18a6b46b8c3136598ad1b64f8e7)
(br 105
(k 6 16 0xc115a2ec3f8b717211a214589161522bccd0bb17c378bf0b114e35c558cd16e3ac449a206d24c1a4af0aa1942e8cd1962fc5a8893142fc5b8ad1622a46892e06d0c24d88316e22c5f8bb0ee2c4cf0ab17e354db)
(br 102
(k 7 20 0x678af1ce2dc658bb0e716e32c508bf1c21465d97a19232c578bb17a2842b92617e39c5b9561966283f8b511221c26cb714a1ec608a312a2ec428ad344718578cf15238cd509b0c52fc2ec5e8d11362fc578a132c5a8449320f239cab10e35430483083374678e327c32c628c11062e44a89b16e12a2dc4d87509621c4182515a3044b9261542945b93a2ec648d519e38cb3)
(br 96
(k 7 28 0x15427cd117e28cd70a12cc618630ee274558a91c61466285e92618a4a84d96214e3e87392e2e438c5e95e1ce5d8628579c62f42b4bb0861bc2245f8ea2e44e8a515625c2f4a9166254e10d71664386b8e312a2cc5d88d13a6485784695a27c5f86318a2ccdb0758de154568790771f45285e9862ec35c970bd2c44983099214a4e8758d713a3246186f10435cb909b2fccf0db15612e598d717e29c58822c7f15e29c4b92630cdd)
(k 8 25 0x1ba32c508d116a1ae2d48908b12e2e87b0a1116308ab0ee1ae648459aa1a2568c50a30e218c688b515a204648852f414a688208bf14a678dd16a2dc5c8c51923549d04e97a2845b8b91ba5d853855861146194c51ba2644b88706333c5d8b719630c4f88917e35c5086d89f18621c628d712a5695e7581ba598db19e15a5e85693a2ac3545e94e2dceb0971ba244d689d166354739720c92bc2b8db196264738bf1a26286e96a0f24085b1c228c5d8aa0b133c558c31aa2dc338bb1422d44b8e10c239c6b8af14654893)))))))
(br 114
(br 111
(k 8 22 0x17e32c6d8658d5156508970cb17a2544d8852044f86b95a17e5b85d98a0f62acc30618ab13a2944d89532c438b117a2dc708d51ae548738e11422ec6289118621c568b32e46e86199e1aa1aa224a11222e46e8d714e32cd10d11421e45f87b186106428911621863b8b508924c548a50d133c33cdd06919e24c408dd23c2ec6289d0f22d46184927c344a7093354c90b91862f4498630d72245f85f93a1ba2f88f0bd28c5388b1661962e46e94a196354950a917a5b86e8ee1764f85e95a2c4e3)
(br 112
(k 8 31 0x35cad1b63646185b07e1c46485d1260844b89513617c3a85d8d709d30c3d89b1622bc598db28c5f820485314124478ca3ac2bc5f8d7136294448eb28430c9108f13e2cc648bf16a18c4e89b126284bd0af33428c5d8d717e214548b114a136558bd04913e5685692e3ac628cd304334738eb1ae24c6d8b329c30c304971a2224528248a12b45885787d12a324b90c536c36c8f0e71b64e8cd1d64c85f8a717a2e4498eb3542bc668bf14e17e508a91aa1aa2bc6d8eb27c7383e86a93e264538af19a4986a91e1262a4bd0bf186598669622ecb7)
(br 104
(k 7 20 0x16e176618990793343b86799629c24c23cb30c71665b88b0f626c3c8c139c32c608ad17230c6b88b1762547d0cb2942bc498cb354204a31d616e29c528af09335c6c8cd1763aca10b71722646c89b16a31c508eb0ee2744887d0b3304568a519e254dd07d19e2745a8b10e72045286906b27c28c8b12a15e5c8c5122374c9)
(br 98
(k 7 25 0x4d8db0a932c254658329c60f4378db12e1e45888b2ac638738dd29c38c658a7122364458db17e39ca109b1965e8738ab1325685a9122bc5d823c9712a2044e8ab1ba38c41879162648a30b71b618e518bb1ce2d4548c11b25c8318991722247199a1961c6408971761e427cb71221ec6c88919217e5186595a36c134b917a618eb)
(br 91
(k 7 19 0x5c8e719a1326189b0c317a5f87392619a588509521b65d8ab0a11561b2284b917a2a45386b19a2d4438af18e2ecd504533c126598669722a44c89d19e31c5e8a115e27cdd06512a16a244a11b62a4668bd1862cc738c7176264cb1d61722d44184e97e1fc36c8f14e27c4c8b317a1c4588dd1d631ce3)
(br 84
(k 7 24 0x16629c2b4cf0c1324324a109f17a2e4e30c114a1ec5e8b913a23c610cd1ce38c990cf244364af0a73542f49b0811662ac648951c626c578a51aa136678bd32c1563f8ad10e174148a31221dc5787d1362e46c8bd13e33cc30a516630c41859082174648d912a2e44d8d516238c5e89f1ba1e4508db2d46b8eb)
(br 77
(k 6 16 0x1421f46b9aa374308e70b931c6186a99e1861ae31cbd1aa2e4588bf15633c6e9821ae2fc478af1c66686a86397a30c18cb50be2746c8bf15e23c458cf1ce65838cab1ce538eb)
(br 63
(k 7 24 0x6088b19e31c598bf0c12ac22c608ca1ba2fc810499823c86b90e0be4b89d0d72c43046795a15636ce70d71ce65838c639722f45686395e32c4e8bf14a1ec588e71b25082acd519624c56887172374738db2d431c6a8a51322fc358e70e732c1ecd710e3982ac7d17238c5899a196304718ab1062fc6a8a50e33345986d93e0e66c94e0c12145e83d0d23645786b94639c5f86b0bd32c32c9d0bf1ec38cb519a1962f45995a618eb)
(br 56
(k 7 21 0x35424ccb1c6304598eb1ae36c6686b8d91c62942e8cb1761ae4486093e1aa39cdb0a31ac35cb31d6538cf0b51aa2c46d92a0fa192518eb2e42d45f8cd1d64e8578e717e32c1e84f8f22ec304970cb2d46686593a33c7598617e35c7187d13e2941c8db0e633c7589d3742bc528a31ae36c6c8eb0cb2d4324c719a39c35cb91621ae38c478b51d631c409ba35499)
(br 49
(k 7 21 0x1825983d9c62945f8194b51ce658758cf22c3048905f9964e8599462c42c4cd0a31b63ac588cd1b238c5f88511232cbd0c9182338d506499630421ca31262f45d8b10529427185095e2646e8738d61ba294db04d196304b30a51ce2f4d90d50d62fc5e8dd27ca70cb13a334294c119e3644b89f1463acc30d519638c678951b63646e8851d64782cc589463046a8bf0f2364b9)
(k 8 25 0x19a658a50cf30439cdb0cb25c2fc9f0a31823282ccc11761f45f8991842ac5193a20c5c831c558a31244285f19a568658c91b63044c8e32d4758598a515a2bc408cf17e28c658648d60c23d8bb1d61822c44c88f1760b4598bd14a27c568589b63aca70811826e87184a9921626e83f09f2645e88f09a35c678b60fa27c5682f9b6374558eb19e1343488925c13c32c851ae3740689717e184758cf244126608cb1762c4a10659922ac6e85d1462ec598eb19a4582b4cb1d62ec6d9aa0cb1e4498ad13223c5e8cf12a3543e9b212e2b4b905c916192718bb1421964088714a196418569660be608609ba1ce5e86a962176364bf0d927c758c30cb1d63644f8b31623745688f0f6248db2d455)))))))))))
(br 112
(br 108
(k 7 23 0x698c315a37c2ac678831262a458847186668334ab1862c46986e18634c678ae1421d46d89b2e4334bd17608d1d45087b106264c50972d4608248248f23ac4d8730bb38c558a116a30c6d8df27c2ccc90bd192334398eb0df24c4189104927c4a8629420fc5889b1c634ca70c913e25c478c30fa2ac6a8c128c27c478891c633c5d8971321622d43e94a146498509726b8e7)
(br 102
(k 7 20 0x538ad0df2845885699e3742b4578cb06192e5086b0e21f4448bd16e21cdb0a11be2b4658d514e4785b83686333c9b079126628bf0ab18a27429ccf0cf2b433ca90568ce3483390e1826986a94a15a6d86d91e11e3ac558d523436cdd2545d85785f1562245f85a9be688e3)
(br 96
(k 7 19 0xb135c738ad0e72744687d0b137424cb909f2fc32cb30b12ac2ccb50931ba204af075166374248b71ce5e82e84f9062543c8579462cc254930bf2c46e85b8e72e41ba2dcbb18c4d85b9d6628628931222e4568d31aa2cc2c4bf1522344d85193a10a2f45692a18ce30bb13e30c1c4950de2743c8ab0c624c648d315a38c2ac5d962678df)
(br 98
(k 5 20 0x4a885146194588b31927587591a1744e8d517a3444f89317e36c65899)
(br 93
(k 6 18 0x2045c8a71ae23c4895a27c32c35cdf15a2486b8be38c5186f96e15e12e658b7172324518d729438c5b96a06b9126f90a19e738dd)
(k 8 23 0xcb2546d8d11463244889f0d12c419c9307919e2fc519661425683397a1722cc3c8931462ac588599aa4e9be26437c294b31ae30c5f84a95a186498499aa37429ccb0b717e374bd0a5126679a614a1a66a8ab1ba2b434cbd0cf2642f4618d313233c9d0bd1be5c871946324eb08516e374248ab13a2f45c8648b708e354438b114e2e45689b0812cc1e4a31226f86585b9a633c558b915a324eb0d319e2dc4f8db1ba344970b707932c538e31623746d8a31a21847f0dd1cc37ce71ae548658568d31b6678d711e16e7186593e19e6885697e1a636c911262646184f9d61c6518678eb2e417e6f8d31b62744f97a13620c518a516e35c3f8e30b6184298dd122264758c317e3c8569ce578758689be34c354738dd166438698be1d65c8588952dc4b86f97e1a23f8c91ae36cb5))))))
(br 110
(br 117
(k 8 22 0x17a2c45a85510a1845c8df13613e36cc70a517a1b63595e18e6a82cc850852946a8af23c2f4a90619662c4438db15626c548b915e34c9d0bd13a28c588cd1942c46892e19a5b84186f922334588ab31430c588b512a2f45c8c51422a45289d36419c4389d0d62c46f8550b1294478529660d65c8a918a1aa21c6f8b31022746c8b113e1ec688a92544b8264871522cc4a98e146304db16e196364cd1fc13e598a31062645c8c71523343d8d915614a5f8d116e36ca7)
(br 108
(k 7 25 0x37c7187b3145087195a1be38cab10630c2ac618d71c65885599214e35c63952152678618fa0c32746892e1c6518648cd1ae38c5589322c2c4529721c65e8458c510a25c4d97e34c13e344cb1462fc1c88309e25c6b8c719e324990ad2d4608e7)
(k 8 30 0x628a5192244258a313e39c39cad0c728439c970a31664e86997229c30c678c718a1ae5b8618a127c314508cb0fa64821cb712a2b44888f1721c4d10cb172599be0c728cbd09b1722cc4c8e30aa22c6d8bd0b734c638d72a42443c8ad1521946489711627c628a712a19e0b265873096172538650e327c568c31266f8bf1b639c244c717a264af0558d538c5b89f1a22b45f8c50da22c4c8629a625c2fcc70e32f4314568cb1741aa6f90e36cb506586899230c1fcc514e254df16a354518a917e36c328831262645e96215228c39cc712e3545889916636c39cbf15e2dc6b8c319234c4689b12a3146f98216219c6b8b712e1bc36cc904a1b66085994e1262cc6d87a2e42c4b50d115229c510db21c37c8f0cb10c304a315e0ea3449d0c33140f2598c711e2e4548c904a0466089d1b63148d09f26427c6594a34c37c658a525437ccf17e38ccd)))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 4 13 0xd714e31c6a8bf0962e46189717a2b4678db)
(br 96
(k 5 18 0x5f8ad18e3145d8a50ee254538cb11235c6789f1862e4558df)
(br 78
(k 7 27 0x1961d633c5096e25c1e4d511a2a45584f0d63241bcc50aa2b44a8a51b63445c8bd14617216e36c3a97e204528b30a52f44f852956254324a10bf35432c5c8a30d61ec6a986122284c537c196618b919236c4186f1320c43584f18a2545e8d119e24c5499a16e3246a8a118a344e305b9d632c648cf0aa2b4718bd29c16e7185714620c5589f12a25c688b919e36cb5)
(br 90
(k 2 2 0x528bf)
(br 60
(k 7 21 0x38c628d50c636c638c30962e42dc6884499232c4a8c7095204294770b33142ac6298615a468689721726a8718a50fa31c53877192354b137c1424f8c5162234528950fa18c5c8db1561d4688ad3ac35c4f8e32ec3146d8c31763ac4f8d11022e44b8d518e5f8718d71d62fc639320cb3ac6499e1aa35c6d8930661566f85894e1cc3146a9662246789515a31c8f)
(k 8 27 0x758b715a0a72fc4d87b13e33cdf17617e718718db17e628629420688566f8eb196284d70e324c669161846183acb719e23c658bf1562e44a8c707612a6d8d115a15a5e86115224c368528b71a214e6d8951622fc2fcad0d72f42dc6197212a30ccf37c2842f4d717e36ce319c2cc4d8e30e324c2f4ad0b11c63e8719b630c314eb0851c63ac4d8d116e2ec4094a1360ce718c30863ac3e8bf18435c7593219a1c6638d219a38c6b8931b630c7588e18e24cb904698e678719062a86b8378bf172194508ab37c618eb19e48832c8b19e1166f8cd1421545f8c312636c5e8610b2104719aa0d73145386b8db09a31cdf0d71ec3e8458a71425b86f8da2c422c38cd71263ac6d8c710c2dc204639be3ac550c7254334990e32ec2b49b0eb16e2c46395612e6185f8df1ae30c5d8b732c598cf1aa6483d)))))))
(br 106
(br 117
(k 7 29 0x448a92cc284549621823f8750d72042b8770d20fa5e86b8df20c35c8f0b32646386b87d2ec20c3c8c72445285888b18e4b87395e34c122658bd16237c95066966618ab09f0d32c4548bd1761763f86396a2944795a0c62a4598b10d726c4888914215a34c4a8d722c224318b31dc6198a18a31c368bd19a254618a91ec2a45985988b32c698c515e2f4334990cd2ac114699065385d84c95e30c4088f0ab29c5288b166304d1)
(k 8 31 0x4385797617434cb50f22a4678c50bb15432c3f8fa2745e8a10b917a2346981b87f17a508a70d63244e8b518a33cc138c34c5791e27c6b8bf12e2c42bc38cb918a344254ab0af21c188570b61dc5a86493e36c5287f0c929c3e8648e31ae25c930b5244448610c51c629c6d8ab1162e4a106d8cf1723c89d1a6314b30b32c422cbf0bf0d12bc5d8910af34c3587f2f4df0d31762942e4df0bb10e37ca90791724c8a10d72ac37c5d8b9126264b10d62fc2ec9f0a93242644487915220c3e8931722045e8c91a61bcc139c32c4d85d0d62ac458bf0e625c4889d0ee21c4a8c30a21944f8b11a22846b8b517636c7195a1ce34c162699be2742c4cb0d72645283c96a1ce568509b62bc7199a13a2c46684f19e30cc7))
(br 104
(br 115
(k 7 23 0x551a6334468b914a2144587b12228433c6987f17e29c22c8d1362e45483f0aa1ac508c719a51827cc719a34c6d8bf2dc3ac990eb16a1e4548b310224c3d8a11a64e828c529d62dc6989f0be29c668a92bc24c578cd35c1cc29ca314a0ec658d307317c548b909918c29c931ae608c5)
(br 117
(k 7 26 0x1be4a8bf1b61be4f84b0df2443f8650df2844786994e2345486f97217a254bb0c9314298b3186294164648cf0cf2fc254df0b336c3988f10e14a6188d0bd29c29cb90bf27c508ab16a518638af13e04a4a8650c936c4786494a12c294870a51fc548d31862ec2ec8d2b429ccd0790d32f47188d0ea2a46286d1662fc6f8a13042bc15cbd19a2844389b1161e4548518ee324468c715a23c99)
(k 8 24 0x2dc678c70f628c4385518a1d4648d70c516a698a113230c2d4ab0c527ce317e1c6588a919a14231c2f4a708b2741fccb06d18a2fc4389d26c24431c691a64986496a18e3186b8932b45484a9c618e24c6288728c32c449b61722bc508d70db1426991e18e122718db27c27c658811ae104188cd10e2543f8a318e23c468e31f42fc648b516e19c6284793634c2d46315216a719620cd0e65e8511962bc22c930d72a41cc3a93a17a3345f8631523284995a14e4f84f8cb1fc24cc70a119624c638fa18e518568cd17215a7196a55829c5595e184478b91761fc4399e6f86986996e27c668c319635c3b8bf19e2a4a5)))
(br 102
(k 8 30 0xbd1ae2c4558bb0ce132508890a127c1825399217a5c86b98a2441449b19e0d7304508ab1623244d95a13632c6b0cb1a625c4f91e1a61825385913a156588bb03e2f42a4b90ce26c3986f15a244648cf0ba2f8548a71ec324508c517617c548549961ec5798e738db1662fc528950cb17233c628478d32c41a6658cf1925e8478d32242e4830249b62dc518a717a33cb30b91a65f8649ae2a42e4738a71921ce5684992a1ce508548c31b6254529962fc6b8c71e4df09b1ce1825e89f17636c2f4b303798239c891861b62fc6311e17e2cc430a31825086087932c2c45998a1122c46d8310891b64a8bb0db1745285891e13e558c90db2cc39c7b0953145505b97e17e5989917233c3d89518a36c9d0db2b42cc438d7112294558b70f61b44a8db11e15456861132314678fe758e3)
(br 100
(br 115
(k 7 29 0x1c62a434c26cad07e194488850aa22c718c316a2fc3885f16e6389f13218e32cdb0db1c63c83a8db10625c4889f1725782d4a312e31ccf0a918e588718758679a6568b50e21942d4b708b27c4c97a0eb2b45e86513e1b43e8cf122136578b91962646b0d31962b44487b17e2f44f8b729c22c9305f0c71125e85093e30c578bf3042b4c5)
(k 8 38 0x4d84d95a29c5088f0d20de5184117e30c6798e1e43e8638b717e284618850ea29cc115619e6986994a13a2b45288527ce318a0c313e25c39996204548458970f21d4209a90920cc228c31761b41149f13a15e4084d0812c45a84096e136318388d612e5484d8c317cc50a529c24c6191a0a71761ac3d8b50da1c45087310630c9f1f414a6289d11256832c970bb2944287311220c29c2746b2b423c810a5314db09d17623c538c51ae2f4bf09b0750ee17ccb09b2042bc6b16a24c3d8210ad28c5b8bb33c15e628bd19e2b44385d1422dc618b52e427c5e8a11ae30c2786712626c5b98e6f828c459c634c6b8c72544c8234c50810b26d8c70ca38c5889505c9be34c5a85b92a2fc4c84a98a26c850c11b45d8628e317e2d4bd0b71ae314a905d97a2dc6f8d715e65837caf0a936c6b8cb25ceb0d71b61d45387b1262845c8c315a33cb3))
(br 98
(k 8 32 0x718bf34c4d8cb16e2e438cd70992ec31c9f18625c488af0a919617a5c8cf1122bc6b8b70b336c2e4678d70ee36ca505299e30c970a11a632c9b0b719e4f86d97e1420f6618cb0ae2d4698b918e589be1c65586d82e8790e20a42d87519e35c9317a2fc4f89b16214c468e30b31522c45f8db076638718fe284274bb0ad2ac2eca509d2e42ec4f8b1156608408b11562845d8b90f2304970ab2bc25c558a92642cc284b11b635c5e8bf0b62ec528ab112234579867387394e1ae2145d8e316a23c298b31862f4558558bd0bd38c2c86316630ca30d70e21948d0e318e2a46195a0a537c9705c9462cc4a8ad106588a70679ae39c558b330438c538bb1ae5b8578cf1c61442a8b318e29c608d734ceb)
(br 96
(k 8 27 0x142176224d714e24c4e87916227c638bf09308b21c318ab1321ac2b83d0651b4264bb14a1565a8bf0fa1cc61996738699722345989b12a33c24c5a8691662f44389916e234458db0db2fc4e84c8ad17a30c5b8711b66386393618658811ce729c26ca30b509339c638bb34c28c5a8d31521c46199e7186b89914a2c439c4f99634c35ca916626c558e30bf1ae27c5a8a50e22ac6d86314634c468b933c36c1ccd714e27c5a8b313a38c7396e19e36cbd0b11c620c59986758df)
(br 117
(br 92
(k 7 20 0x9515e2b42f4e71b61cc5185498638c32c718cf15e638658a31c437ca706714e254ab0cb0d339c538ab19e4c8658e725c36c618c71c632c4a96e1ce37c678af224254518db2d439c11ccf18e4d85887f1a61c45b85b9c631cd7)
(br 94
(k 6 19 0x38c388a10911ce0dc1286d102284df0e331c548b30b317e698569361be38c9d13e1660aa1624586b38c548d332c31c6f8cb21438c6d8cf2bc2b4638d31ce2ec4e8af0cb29c99)
(k 8 27 0x33c3389d1c636c2fc568cb0cb38c39c8b14a29c678598e319e4a8599ae1ce33c9b0cb34c21c618cf04225c6d8851ce4c96219e2d42688714a2dc6d86d95a1622c8860b5186678b31c636c528a715e418428a703e26c6987f0ba23c4c8b715a2bc738f619637c5688d16e31c448af12230c9f06b99e36c710d71ce51832c5a89512e2cc4f84a9be28c538c71a635c5f96216a30c318591b61f87395a15a2fc6987f1ec3888916e2bc610cb16a28c6f82111a38c224638d333c34c990d3294388738fe1c6618af16e3484295607932c4e8c32ec18639c6f8d31c60c64f87b1ae2d4b10b51ce1c43f8991a62c8770d316c2c453067166468910cb15a458830b128c578b71565085a839c7913a2544b8d70a21ac638b71422b4cb12234ca9)))
(br 76
(k 7 39 0x2442986110a4581505e0844787716626c3e8711022dc4e89313e1745198e36c738a138c38c5684b1b60f44b8cb18e2dcd30d31d42ec7914e1ce23c1485f0ea25c3c8630ee22c538b31b6528739520a934cc30cb15a28c2f89714a22c3c8db35c39cab12a2bc678b1)
(br 109
(k 5 21 0xb72f42dcbb10a29c3e8ab0e21e44888b15e27c4989714a2b4589ce14e638df)
(br 115
(k 8 27 0x6f8bb1c61be508c711e14c6586f8d328c37cab09d18e2a40e8411fc6b8224d31862746595a15a3c8568df2942b42b4c71f41761b4358a710e5e88919e38c488cb18e1e46b89713c17a6f96216631cb70d32bc37cbf0c715a2bc4b84b0e21643388f16e2f45d8a117e2946f8b119e2e42c4a91460892cc488e30ba2ec5e8b734c2f4d72d433c1b4d31c631c2b4a90e32c46b8cb21437c4581d8a934c2f4568cf16231c3884a2bc34c6d0c31e423c7d0ad214558569261a65b8bf19625c6b8ea16a2a49f)
(k 8 29 0x2241865e93a0a925438cbf32c3b89316629c4d89f37c2f45b12e1be5186f95e09b2f4518b712a1bc4b8ab31c5d837cb934c2244a99e1421be1be558951021744d8a70fa28c5b9c61722d86f90e32c298c311e25c3a89f19e6b82cc1be489c631c408a11521dc6187d0f60a42e86997629c6789b13e5e8cb2b417e2ac4789b1022ec508a90a135c3a89f1866f8af08e17e698c719e3281be2845f8c738c35ca913615e618810a1194224d314e2e4bd12e1f437ccf0b60c42989e17e0932f43888d146224659862b44b8c719e35c4f8d316e5a834ce30b532c6789713e2bc5d8718a315a6b8c32943c8658618469c62ac15a7185f2446385310624c38c611761f4bd0bd2cc21cd30b91943c8a31521a4528a716e33c6b89713e26cb1)))))))))))))))))⟩

theorem closed21 : ClosedState 22 238 (Nat.shiftLeft 1 21, Nat.shiftLeft 1 216) := closedAll.1
theorem closed22 : ClosedState 23 238 (Nat.shiftLeft 1 22, Nat.shiftLeft 1 215) := closedAll.2.1
theorem closed23 : ClosedState 24 238 (Nat.shiftLeft 1 23, Nat.shiftLeft 1 214) := closedAll.2.2.1
theorem closed24 : ClosedState 25 238 (Nat.shiftLeft 1 24, Nat.shiftLeft 1 213) := closedAll.2.2.2.1
theorem closed25 : ClosedState 26 238 (Nat.shiftLeft 1 25, Nat.shiftLeft 1 212) := closedAll.2.2.2.2.1
theorem closed26 : ClosedState 27 238 (Nat.shiftLeft 1 26, Nat.shiftLeft 1 211) := closedAll.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1.H2 := by
  intro c p hlo hhi hr hb hs h3 h16
  have h1 : 22 ≤ p := hlo
  have h2 : p ≤ 27 := hhi
  have hc : p = 21 + 1 ∨ p = 22 + 1 ∨ p = 23 + 1 ∨ p = 24 + 1 ∨ p = 25 + 1 ∨ p = 26 + 1 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closed21 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed22 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed23 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed24 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed25 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed26 (redAt hr) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H2.result
