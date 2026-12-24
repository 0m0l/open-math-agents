import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2`: the innermost unequal reflection pair
is p in [22, 27]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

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
theorem closed21 : ClosedState 22 238 (Nat.shiftLeft 1 21, Nat.shiftLeft 1 216) :=
(br 117
(br 105
(k 7 23 0x1c2182589723a45f99e15c162428d6162304a70d724c618d10579d262829c589d22dc438bf0fa16e6b8be15e10a468b70fa24cd50c11aa478314d719e2dc5f8e1142354a30d710a314b30b936c15e628db1a2648499961b629c5b8c30a72cc638cf39c18a688bf1ce2ac3c8a109e1ce608cb18e1966a85889f2cc2c4991c25e84789f10e344598db172166518bf374568ed)
(br 118
(k 0 0 0x0)
(br 96
(k 8 24 0x6d84a99e27c688df0cf23c2fcb317211e3286f986374bf1c21d4618871122c45c8e91ba36c6496a1d208e658a90fe3743e83a986274418df1c61c65f94e12a2d48d06799624c7188d1722d46e8df26c33c509ae1922f43b8cf19a2fc618b9132234508e12ac2f42cc931c23742688d142344648d71026a86b89302133c6a8df102384a50b10d22e44e87b1062946f8d71aa3847188d314142528c514e26c59859926334708c91c62fc6b96e0ea3346f8d70b132c5f86583a94e37c6693e2d42ac9917214e5b8c91867384a89f1ae2ac5f89b0ba2cc4c87711a2e4648cb1c21be7188909f14a678708a70ea38cbd0b337424c448d11662e4c509b14e18a2f881106324508bf13e30c559d2578ad)
(br 84
(k 7 19 0x4189518a3a4708bf0bd37433c8d18636c648b70b7126528508e93443146888519232ce70b71963844f89b1d22f4628dd354790df0793547085b9921be198d10a731436cdd16216e4a865895162678628db1122945b8cf1923843e8b121c2846f8b72fc1d45086596e314e90cb0c51426a8bf1a236ce7274568d7)
(k 10 46 0x4a8249a22c4478c31b22e4254e31c2162468679422946b82499213e6e85888d192254314bd10e174328678ea284718c30d71f435c6794a1a2738dd0d71ce5c86c8e30be5f86e8a5384a30c51ae3846e8e7192364b70529a229c618b112a3742542f97a3845d8c71b24c83b8c91b227c508c719e35ce90b717a2fc618c91b6374508491ae1ec324e91a24b8448a716e1f4618c51ba2fc2f4234c5162284619d21d22e4648dd1864c8a50b738428c528bd18a0ec47869344850830c2324234238922c437c9f1261d45b8c30c32846c9aa5783488316226c258a10b510626c6d8570fa12cdf18622452816a3a8bd10626ce929c2c4d708d162318668df3241ba7489f192164668a109335c37c668a115624ccf0853647709908224c438a51a235c4889b19a21437ca139c37c5c8c919a29c6c8831862143509f0c537c318a5112112669660e635c17ce90cf2846c8931ce30c3189f13636c528c90ae3347b0cd14237cbf08d17a26c4c8ab14e35c5f8b107e36462885192718679c21d25d83847198a15e6487098e30c4f86697210a5286790e35c1224986290a27cb317e39c384a105c8a52145f8cf3642e4db0c53745d96e19a27c008e705d0cd3a43a88d244ed84894238c448b909514227ced8e311a2e4538dd2dc3a4cf0a1384648fe17e3146e8b90d23346b8579c616a27c5f8dd19a3b8579021867385d99218a1fc6f9560e931c6e94217e35c718531b6334538e213e36c668c90b24d8749a20fe2ec438ab14e26cbd0df1c6324438d714a334428b124c38c4a89f17a708b30f429c588ab1c230c438c917636c528d717e1f46e8d919a478628e91561bc478508b21a2618618c61862bc8705f10c2accd1ce35c31cc908d13e2c4bb0e736429c5e8711a211c588c51ce2bc5d8df18e26c709666a8ce24c598113960fc438a70ae1b41e865176628d91c612e648a515e11a2544b8b31126b86c9b61b25c8491621f435c5f0761b62344283b1622ac5c98616e5089f0b72fc12e294578b1122629ba20c688cf1ce1c45e87186899e09c738b30d226c508a51622e46d8b708d1366b8678d727c344bf0af38412c7d1ba1b6619460d914625c5d8db1420dc2f96e15c3687111a27c578669361666b87d14e2fc5e8cf0cf17e688689867485b89513e374538e71c238c678e90e93443447497a1b21a4578bd10e344328e91ba39cc506d23c18cc31ec2ec688cf1b238c73828c631b22ccbd0d70c626cb10cf0c6234718ee384479320be3a44f8a51921c23a8b71662fc3e8e3162284324db0e71a21ce5f8db11a3247489f19e488dd09315e618d737c1843787d0ea244668a516e364618930c914a5d88306f27c5885b9c22846e84897a1766885789f37cd51e42c46f89b0bf3345b8338e92d4234a106f9623642f88f12e3f8228a713c2c4c308d2e42bc9906313e1dccf0b10b919e5d8b714e2fc619ce324254e30499be18c418c91362e44c8e116a5e8618b710e2ec4489909a174708dd11a2f46f84a8c31123f86c95e5982f4538f23646a8e712a38c678b5186368338bd1ba2bc6a8a70921847389b1322d4368e112e6386a8b50d92bc478bf17637c6e86e9663a40ce5a86f1766683c9361427085793238c1fc6f89917e3844d97a409962b418a7182dcc507e12c448a535c5084399e1844f86c97e1c435cdb0c51923643f87126c2fca716639c1787d1062f4588990c516e2fc648db13e2846b9be2ec314dd1c219e27c5e8d91660d25b83b9323244485b9720b11d4e732c1725b8cb1321ec508cf1c62fc588e710e2ec709861be1d44a8c51762e4428dd0fe30c738a51666881bcb71723245d8cf1422c46589f0fa34432cbf0a10ea5e9d217623c3a4c508126c254d71be27c24c2397a16e6585d8fa284588e10b722439cd90bb13e618a508329c599aa2b49d)))))
(br 115
(k 10 34 0x3a44c8c51c635c478d50e332c1e4718d72a432cd11ba668a50339722bc718b114a2fc5e8d6156508748e31523d8658d119e38c1988f17a1b470877142294750a930c162668c31da284528e30ea24cb70ab12e1c4308bd1061ec508d5152204708e907e2fc528b71c6538588e11962547186d16a1dc5e8a10ce1e45f8dd1525d88b13a13e2fc488bd1061944389505589e668d50d12dc6b8e10e138c12a538e330c29c618d52c4344748e11ba38c588c50c335c314bf1fc2544f8dd1a23547093a1621c2718d70ee24c4f8ab0c33745c8d518a344970489a27683c8a914a30c4a89f07f2c4204a704f15c27c3d0651ac0fe7690e15620c5888718a398438732fc29cd707f2d46e996049344718870e330c558ed1aa35c6e95e538cb18a1dc2b8451c63845e84f9561c26a8749261564386b92a14e2ac6b8ea19627cb10a717e38c5e8d71d2488688b10d61ec719da1d2384488930b221c7195e196384dd0932dc38c25cb130c6691619617c264d714e2ac5e87b19a1aa388548962dc5c8e31d2172618348cd196354310952bc2c46a8a71d21ec5e8b71421e49f09713e2745f87d1562f4e107919a768dd2ec0ba2fce318624c4c8cd0b116c6a8af09e3845e8ed324c115a13226c708d717e30c658c91422f45a8a91760dc678d51c62944e8ad28c2c42dcc91a227c2c8691c63845e8ab0921c43d8bf15231411e648718d61f41f87197a27430cb10c6384384770ea2ac628ed0931864389f0bf344c105a9221d44b89b16e2ac6885a8dd19a12c2f8970d226c628a618c4f8668b113e548458c5086344548671cc718e132c274254b50952bc27c850b125c24ca90ee1c2438708e316e508659561ec2ac468e12fc3345789517e2982bc9530c0ba418bf1c23e8658ea74822ce919a2746284f1c23745e976162678458751a2274278e911a2ec578cd1da374658e112e2a4a315a63822c5f8dd0b619c3146e93a13c3e8cf0e12bc7689b1c62a45698e16e3a4568e11a22bc970c90a63b4348e112e264718ad16a518d71aa1e45e8b913e29cb30c71462dc688791622bc6488d15a2645c8a136c3b42446b86b3045189508719a1cc718ea1225b860843152208359061c6468508a5152688768d11d25782bc4691e2044c8ed1c61d24d86892235c930ed30c304638ab116264344a316e35c4189b2f43447696611638c7499e18e2dcdb0cf35400e10e498c305b3342f8e306e25cc115e3544d8529a21e4558649b61223043696e16e458658b71aa5994e09b33c468bd1b62844b8479523044c8cb0af19e598e314a5c8718ed19a354678b90d52343043c94e36c12a558d519e5e865966172579762b4d30558bd18a3c8931462dc348af17e21c698529b62ec618e90c5186144438711421f44d8b51aa2bc6d8bb1c23a4b10cb20c30c24cb31d2204698e11b64c86d87519a2ac538951423545e8e10b31425d8bf1d2374a90488be20c548a51462845d8af13e1145b8bf19e334748d32e4569be1863846d8931362945588b192204678c71a2124508850e11a22cc4d8cf0b92ec5585f98619e4f8618a936c344598dd1862bca70a90c7344528db1864585087525ca30db16231c5d8b517e30c5396e1be172618a319e2846e8a90bb19e3147b0cf34436c5193e324990ab33414e2f8cf12e15c4a8590de28c528548a522c2d4810c51d45f8b719a1525589b17631ccb0df0cb29c5d89312a31c2a4c51322d42ac4997e0ea3349f16e13e5c829c7518e6184c9a218e509822b4e5)
(br 113
(k 10 38 0x6287f0bd2d44f8971ba15224c5e8853242745a97e1ba26c770dd1364684195e1523246d8dd2841426a8b71b65c85a8509722743d8791ba2fc2fc429924086d8bf1862646594a14636c628952c41fc468a335ce519e2442fc294cb1722cc32c9b0a71966183b97a17c30c5f91e13630c5f8db14a5b8cf1c205b871254c31a238474874942234768b91b62fc658cf2bc23c22cbf1da33c5b99216e2fc578ed14e5d8658d51b62fc2d4c911e11a4e8651523b4628358bf2e47086499e19e2bce90af17226c4789d1921fc5f8e11660b24986518a2a4b71a24b9820a1126384e90933145b88f09e2dc9106e154388810ce10c3988f09e3445c8e10ea5786293e1dc658a71523b427cbd06b26c2e45b8e12ec1ac7094a1362f4528b7186234e519e1c25184b9b61823a4328550c12d46d8a31663b4628e12fc20c4d88d1ca2f4678a71a22e46d8bf14a648648e918a6b98e02147d3a45b84b99636c5d88d0cb1aa5788f16635c35c57946728ed1ba0fe2bcbf0be3844c8cf1a22f4489561b63244589516629c508c50c52ac588638bd18a5185093e18a65831c7d1225f8d10bf0cb17e518a716a26cdd0c91222944f88f1ba4986e97613e13a3145f8a52dc488631121c44c8a10ea234d73643742849f08b16e32c688c117226ca509f264374650bf23c264890dd13e2fc6086520c2945789f24c294750b517e538509562ec1263c9aa17e6385f8a31762e4c506896e3546289f254354234b718e23c508a3324314688cb10a2043a84f1462bc708711422e45d83f1522cc4b89f2c415e518b119227ccf0c90368d93441b8a31c209c5d8ab1725b9ae09528c658dd1822c4649da394d315a0f2264528e51ba34c35457972176408a70a52542bcb1061942548548a10a12c4768e532c2bc658a51261ec558952fc3946a8b9176274890b533c30c4996e31c6b81ec71172264548b50a623c1ec5912a0e65088918e1325d8a30c72dc1e44495e16a5885c99633cbd0b717e3744a8a13643542c44896a2dc5e8489562642c4b91ae31cd11d22b4df)
(br 111
(k 10 31 0x1622e4708bf13236c538cf1a210e558c51e41e4dd12a14e3746d8e118614a5c8b1083136264b31a20b92a44c97e14a5586292a3381e4cd1723242e4bf3b437427cc51622ac538d11ae2fc3144d9aa25428c588b71561644a98616e6785f88315635c708cf2cc8b03d98a2e43a8619ba2ac408db1a22547085c8c31c2678558c90f27685b86d1ba26c2189535c2fc6794e4e8ad364ed1c4c306d324528db13e2344a88319e26c5388f0529b233c6d8a3166668539021b6558dd07694a3745b9a617e6a83c8c91563645b8dd0862746a8d72a42dce50c9186364438ed1122dc558b331c2fc6489d13236c548c511e688ad24c24c5b8ad0be374638b31723846d8b12d41a23244d9162dc4087519e2cc5485f1c21ac568b11ba2e4539761ca374334d314a2ec6b86d96a1ba4584d8b53541aa6d93a1765585d8559ba384c70bb1926185886a88f30c5b89917635c558a50bb2d4ed07d0f623c548bb1b2254558d716a1566a86993a16a668384b11ae3645d8539262d45b98e6886e86496230c708d509f394769722b4a10db1da37434cc514e354314698bb2e436c930c31b62ec7099e14e33c2acd512a35c498c516a2dcd108b0a62ec6a8d318626c6e8458c51ae354478e528c314a50b519e538768d519e1745287a2342944b8d136cc902f9a23b4344d51720e2728e116a294598bb2fc6c8ad2bc2ac2ac930d331435cbb19a31c6a82dcd719a6c85b841956708708b718a598458b716a254bf0c52c42fc4a8b30e635c22cc51762d42745d8d5152508e530c30c2f87715e142768d50c32cc34c890e51943186b087324668b71c20711221e48b19a5f85f8b118e1ac709b20aa25c698d52acb90669662e45d99e1ae2ec4987f10e1143a8910e22fc34c3996e1644c8559b217e2445b8bb0e65185594e156668c90872e4679a22b4bd0650831526189f1122c4224d3102334314770b129c30c588d31c235cb30709522cc588cd23427c628d705f30c9b0b317a254708cd08330c630bd1621cc6189f1bc334649a2116284bb0cd2fc324688e11b22fc418951da36c5d86316630caf0b314217c6d96a19a18a648e116a2847288117e5284f85a8e1344728af0d234c768a70a92fc528729361c26b84f96630cab09f01f21c5f8b50ee2943b4a11921145d8d3162334689721361724f8d108a1ac5e87f12a2d4618db33c2046c8c90d92bc1e82f11e13e508691a220c6786796a16221c648fe1465585391a1ac498d70b530c314b33743642c4cd1ae3b4708db14e2cc3647095624c384669a23745a98e658e9)
(br 109
(k 9 31 0x1da5b9c22a4448770de2345e8ab1ae244388a104b9c230ccb067354648dd334498669722ec4589d06b9d21d24587494a374588b319623c5b8748229721e4448b71522cc4f8b13b43145497e354648d1186608112769824c8374af1a22645c8a51ae3146783712e24c5e8a91763b4748d513a5185f88514623c2ac549d23844c8b71663743045b8bf166384bd0519da4a8668e10bf3a49b0429da24c7498a1626a86a8c52e4648d134c10a768d514232c3f8af1ba35c5e87b14a538278c510e35c5e8c10be32435caf16e33c478a519a26c618dd1c2638748b718e2f44d8cb0a73843848f182324678d117e6c83c85b9c235c2e4af0af16c28c890cd22c384811261c24f86b9762c435ca70792943849d19e14a35c578e123418e519ba06635c6189f1c226c428af172294b30659861822c49315e2947092e0c132c708d70b928c5d8c70b7274458609ba1364a86c98a14a5385c9aa558388558fe2344b8a71362dc578e10b91c26c85299e1aa658708d71ba5486a8bd14a2c44b8e113666942728ad)
(br 107
(k 9 33 0xe6374448d1304304b313e1342848317219c3888f13a1f4428d50d524c4585089332c2644f8a728c2f432c9914a2ec6788d10624c3a88517e1f44e986728ad0e5136558c51922442c43688b09f2945685c8d92bc5388503114e5184a94215a4b85517e1862e4538ad39436430ca31aa33c56897244314518d514e2e45696a1962945c8690fa29c568c31ba5d85d8b919233c5f95615a689c21c25b83c8a31ca2d4558a108932c4f89d15a768418b116a25c388ed0b53446e8911c2186384c108314632c468e12e4628d91922b4c7070982314688a7176324598bd15624c16a658c51922b4ed0ed3345b8b91ca6986c8dd14a2dc2d4b30d925415ca70dd1bc5789705393e1061bcbd0d214e6487510e234284a50af2542bcb1304294a31262fc26458861982698ab06311a21c5183711625c488710b12cc30c830b31dc34c9d0b324c274c907d0c91865a89d14c5f8ab31c2d45b8bd1da264698ab2e42bc5e99e0b522c3e9aa2b4e9)
(br 105
(k 9 33 0x3686085394a7487487484493e2ecc10cb214358749261825885592e2a46184b9461d22a4588a12542ac5295e768294e913e25c618751262d4c10fa1ac328970be264578cb186294a716235429ce11cc3a4558891aa18247874942384770d91761f45188512a22c708a91aa3d8588e12342d4b315a0c115a24ced3743046e8d511a2d45687315624c6c8529d25b8244e915a3846a8569161da3d86a9861266e8548dd1dc2c4b30ad3644797e0873a45786186b1962043b87b17e304b514a23c4d8e10931b232c5187b152304559da1da598518e13745698e11a10a548dd08a2945a85b8e92843a4930e91da374529361b25987495e1d24f8ab0ed1d21dc5d8a912625cc10ed1ba1da5a8d51cc5699e0ed32c4f8589822bc4a8ad1162ec5b8d50bb0b527c3988512a1ac618ad0bb26c2a84f962364e109319e2b45b8a11aa23c589461c25f97a1261ac658770be244538d918227c3c8b309f294618ad08d15a558971762f42cc5d8971521766086f1621e45e8950e92ac569da1aa29c528c726c678dd31433c5d8af1c22dc658d50a929c588bd0c130c29c8f0e931421c194a508128c609da176558449663745699a19e284538a519a1dc468af10a1bc458c31c219e5b8c51962b46a8a318e648538930fa2dc3a4bf11a1d23b8528f60866186b0da204588ad17a2cc5785a8bf3842248f1b215a6e8c7192688668b504b9d26a83b97e32c4c8bb18e3146c88915a30c5e8d111e324598af1ba5c8e5)
(br 103
(k 9 28 0xa515e284588c516e334324c10c130c1162dcb3186438628ea1923645591e0b1284579360d9344810c9166254478cd14a304629321dc22cd50c918625c2d8ab0be2dc3a8559023543045f8a519219ca132ce51721aa19a5b85c98213e658751921865086093a1561aa5c8a73643646a8b71365986a88f17619c334b719625c83384568728c119a374548bf0c71aa0dc318bf1621acb912a2cc284a509e25c3745f85d99a31c6890a192294278d51ba28c4189713e2fc930e519a0cc548b112e294b7099176618728dd19a1764a84d9822c4264970b12dc4e95e182324a70d115230c578b916229c4f9962b4e91923788b13e2843a4b7132126548668be1e43347316232c3a4c31062fc628b91a22b44388f16631c6e8d92f4344508d912a30c498d50f627c30cc517e374294b31462145e8a719a2b4398b918e5a8508bd1721545589d16e29c364b50d92244289b12e1d22e4708cb18a608398b91d232c4b89b24c5282cc9b156324e50e10c126c2289f1562d46487b1ba5d84486e9b23245e8b51d24186c9462b4618608b91d230c708ad31ced)
(br 101
(k 9 29 0x478ab16e156254d90a51d420c970d528c3248b0b731c2dcb30ab16e548648649422dc638d110e174930af1262ac8905f8ab324298b70ea2cc9d0931523043c8cd14a1dc2d86905e23c578a30b73649b08d112174218830ea1dc4d8811822a4c50a113621c648a9112314bd0c91264c95226425cc91063342a89508e1346084b8ba0fe5a8570c519a254ab0972f43346f14a1b23444a95e1565f9862b4e51ba2445c89f0c306f186628d515a374304244379b24f8319422e4364668ad2bc2ecbf0c321c1e45d96e176689c20a511a24c4e96e29c3344e98a1a23985b89d2a42a47f12e1a25e85510e2fc508234ab1b214a5489917a2844489d0a521c6284b9367283c8bd10e1662a49714e2444e8d9254334728d913a2fc4b95e13225c5285991a26c688bd0e62e4b508b16a3944b8c31b42944e82903211c1b87f07622c498bf16615c5a8b91ba5d82685c8c62745d8b30da14c4488712e384384bf0a129c3f84e95219a2bcb531c2cc4e8c517a1840d84d16a2ec5c891136649d213a2f4368c51123743787911e3045d8a315a334538d52c4304368bb1721a23849717a0e52845d8a21c23f8194e117a2d8709461b24886c9362543a43a44d8b913a6c8970fa284304e5122558708c11722acb30e5314394931621b213a638551ca5f84a8890ce1dc5f8c111e2044b8bd14224c5584d9ca2e45196a0493946c8691122c45a8b3172314d51862b4ed)
(br 99
(k 8 24 0xd11861a230c578dd0ea518bf0bf27c344a50c91a26a86e9361aa5587b0ab1923544a88f17e344588c530413a374609922345e8b118a3349915a728d916a25ccd1bcbf1aa0d23348b08317e298668fa08a394770c51fc354a70cd132558668d630c364950951425d86696e0ce5486a8912742fcc109d25c5683f889186254418991622dcb50668be254334af0c31b46089708d1862d8ab05591229c3693215620c9d1762e4569927485c85e85992626c518bb12e668af10a1825a8598930bd28c418c316a6e82bc832543546e8e910e0ee668731362a4528e512a2d4bf0891823a44a8d51b2394ab15a768e1)
(k 10 31 0x648a9102274588632f42f45798a28c428990af2e4558ad1ba3441a23545389f2145e8a11ba0b93144e8d51622ec4a8508bd17628ce10c5234284530bd2cc2acb51b219a374d12dc3845a8b31a23742f8a114a3243b89919a16e6a91618a176688dd14a3844a8891b2264598a72bc569ca16a3743744687d1aa324579a21545389b1562b4669261ca1ca668dd08d13e6086692a14e6484a8b50c13145b0cd13e304670d92643449d1121ca10a648d51123644e8992bc3946c8ae0dd1a266857146408b108d18a10a6e8d52e47085a84999a3649115a15e1ace184f1b23344a8a90bd1dc5286294e244194a116214a688e103c8a512a28c30846922668d11c25986c84d99a3742f86b1662c4890bd2d46496e16616a2645599a3745489d16229c6a8a515a1ec6892e09b33425cc112a29c228d91a2264508a90f621c4f8b3172274528e50a719a324688a93546e85e8c911617a728d11c2334518dd2d456976748374e51362b45e8950419d26c86c8bd33417a5b8cd0c62b44f9561ba334a70b330424c5785f1b2244428dd3545a82f18a384730a31d21926085094a3144d87b19a374314668d510a1823a462992274304748be10e314730e10d521c530e5264528608bd18a394ab1ba5985d8a516a1cc628ab172374438d51064f82f49707097a14a6c8d1182182598c5176668d501f982344548a728425c931461763945e85d0a6254498a31d210e688d518a5585593a37423c6a8ab0ce25c4e8dd1d219a448b30d929c354668e11d223c4d0cd1ac3345488324c25cbd12a314689925b897334438850c626421c7b0fe2ec5988f1722ac278dd08313e1663a4c90890ea3145c9c26084d9261c2518e50a31ca304d10a325421c748c91a2488d913a1b2344a50c90792ec29444982394498a31223a44e8d92dc27c21cab1d22cc4a8931ba2746c9aa578ad3b42dc518d11aa20c528b10de24c2ecc10e10bb0b9384648ab35457826946142548771662f42f4498b115e294dd0c91fc304384d51ac384558b33343845b8c1314e509313e2444b8a31722f43388317612e548d10de08a30421cd11062a47289b1243846d0dd09f3947d07290a2f81fccd1c21b46891a1261fc5d8851c2598548628bd14612ccd1c23442cc7714a5b82f8d1182538344cd1c22dca10e52c4314548bd0ce2bc3b8570ca2e4588b31ba4c9d20c9284318b70a216e5e8ab11a20c6287291e2cc5d8cd1a2264488873641f4748c914e2ec358c50aa21c608d108622c4889915e4e821c4e9aa3244a89b1a23845d8274e51b2558b312e2d4628770e51b226c6a9462a42a4dd14a10a2bc628b91461b45486f14e2ac3e8b113a7482ac24ca1364668d11d22946e96e1722946c932768ad2fc1b21aa5e85e99a29c5b8c515e2ec2845b8b318c3047f0d518a5a86c8d614e334a338428c990629c25f8709723445288b0dd0d929c708230aa1945a8a1192254314a51222c45988715e1923846e9821b2374a30e11a24b85996e20c4c8bf3a42f4a915a24c16a29cd516612c5b8e912219a708d115a2a45d8dd13e26c498bd0be2c43f88b1462745c8ab3b42943a4b317a3b4708c512e2544d8bf06a2e4498708c517227c5d8708fa2f4768d128c3642f89319c2a4688709722d45d96e1d215e648e119a4c8378469b23345e9821b23444a8c917e27c7686c96e1cc498971522f4308831664e8ad394c3)))))))))))

set_option maxHeartbeats 0 in
theorem closed22 : ClosedState 23 238 (Nat.shiftLeft 1 22, Nat.shiftLeft 1 215) :=
(br 118
(br 114
(k 7 27 0x2844b8331262ec3987f13a14c558b309629c33c990bd38430c9f099314314bf0c31ae384a90a928c28c7096216e2c4cd0348298b2659aa1060df1e4ab13e2c45e85316a31c34899146384598cd304214498b71aa23c5189b18232cd10a110e2444d85992a2642aca514e2c45e8d136430c5f8811221b4558d90bf2bc6a8df18a294384bd0d528428c9919a3045997213a17e558c516221c388b91a222c678cd16630cc9)
(k 10 36 0x6a8b906e2a43e88b1362044c8a50b135c618e30a31366884d8af12a2e4618b61c63a41bcd7112568bd0e22dc2b45b8cb1c62a4e70b91362cc6188316a6e8738d10e23a46e9761722d4738dd18635c748b119413a6588b1ae2d45e8e71ba26cab08b33c7098e176354658a309a1ec248cf14e2443388b1c62a44f8e11a22bc970f2314508c90a11c632c688db0b52c4408678db2ac31ca90cf1b64c8588db354354a308b0e65b8528ab3142dca70bd27c31c588a315a3143987b1a229c4f8b7142354e705d0f228c658c518e2f45a8db1d2578659661b633c4c89f156284598e915231cb909b0e92842ece31aa2a4738678af2d42ec9f0e72b4458b33242b4628629962bc3149f1521963585997a15e2ccb70b728c5c8b116a708558e11a21a45e8811422444d8551521645a8790de2b45985a9d23146a8b1374c10830a53443f8b11b6214344d710216c548790e91ae39c9b0791ce5c8429221ce4c8608e71764f84f94e18e28c930e73543a4608d52cc6285b8d11aa6185383c84530c274e91822f45889912635ca10af12627c628e70bb2dc588a314e31c6b8d125c3543384312a28c4389d172344354c30d12dc5d8c52fc0e9214af0b32dc548e709b30c1cca70e91c43a4750e71e42dc930e92e46b99211e2ec6289b1b6132518750b72443a47f0652045f84b95216e6485f92a15e4e85b94e284619c214618e748d51862ec6d96a38ccd0ad0792845d8dd18a2f44883c88f294324850e717a2843e8c52542b4b509918a4986b09f1325f8a718e14a314b10a210619e3e873882314489b70aa0941e8610b60aa5488516a264638dd0d62c4c1081116164538790a20ec4c8c71ae24c4a9560c51321e44a93e668609b621c2c4628d719a23c1b84990e1b6738c707d3046e82f8cd2f42f49128c204588e317e1cc478c71ba2f42b85909633c1e8bb1423b839cc119e2cc4c8771ba29c6b81910e22c4b89318e2543c8bf1b41ec6d8912bc28413c3b98a39c5686f17e0be3d8ab0b135c304b30c51762c8508fe15610e628d712e3046d05f09212e5097a18a579961161ec1ec3b18e2943887f072374298cd162214358bd0ee144578ab19221cc309315a2946785a91e28c5d8970409425483f8ee27c2847b08f14a66843956122628558a114e609d26987084299224c638b10b30ce5c8568569264384b8d32f43246992a1a63845082913a1a6498c11565284e8d31c23b85d8c119e2e45993e176688638a71a42c45d87491232c7083912a5a85296e39c32c5b8c70ee33c6892210e244538a113e13e59867192224708bb16e3441c25687716a21c488dd2947393219e26c5c8e91462244f8a51a22c4324bb17a31c738b507a274a90870c933c748931462e4268699ba1261a45d08e1821a4649120be5e86792225431cb105e9a64f8588a12dc688e71f43a44a8a11a226c5c8dd0b116e2ecab0d316227c498a719e2f45b8f20d2374c70e913e19c890c107732ce119239c6d0b712e39c3c8cf1962d4639aa1121425c8cf1ba1bc648a71662a45d8339361cc7385d93e09f354658e72142c4b7102136274a30550f26884e9565f84e8639d226c708bb334d90548488b52c4c31b60be3d83d94a24c36c8314625c5389f1d21a63a46d85a98616a3a84998e25c518a733430caf0a12dc24c35cab0d716224ca11462bc5b8e914e5e83c8b708a31c3986514e2cc4988312e3e8368970e6264448b513e194c90cd0cb17e448e90fa324509b20b22fc338b513229c638cd1662a4528c91d25c84b8329a63244c8b91d20f6598598cb2242e4a30b320c5a8bf16e6286984998a27c748db0f230c5f8870c610e0d83c96e3645386c98e0ee4882b881176588b51722f42fc698d728c24c6d91238cad0cd17e1544e89719220c5785f9362942e4558db2d419a5089f16a36c2390e15636c54962162638c5354df))
(br 116
(br 114
(k 9 29 0x2346e95623c2dc4895e3642e45f8c52a4608758dd1b2214608fe11e678428d927c2a4bd0a92b42e4a308d1ba4a8678d915a5085b8ab1d617c4387b19e364608c710a2b4659261961ba234304b11562fc610c52f42fc790a127c2fcb909e364758a326c2a4498b93541c6628cb14233c33cc11ba09a18c6589d2f4568d91bc2fc668bd1463046a8ad25c33ca505e8549ba32cbf17238c6a8ad0c5196558678e312e5784f8d531c32ca51d63e83acc511e6483e8dd09a1ec558a515a5d8498b315e2ec5e8d91ba1c6628a91d62e4588c115a354b50ab17e1826e8eb1c62cc32cc90eb354354a90eb1ba2cc658d92bc5685f8af0fa3acc729c3344b8dd1763ac2bc6a96a15e5485994e1524183a8b329429cc50af17638c65942364354539920ce2f46c96e4c8548bd0a914a2485f0c21d44c86913e1526285592a33c17caf0e321c5b84d8cb14a5a8bb0af324234679660fa638528bd2b4c30eb0eb1b2618cb16a19e5b85291e27432cbb0a12c4284a31aa324d1)
(k 10 34 0xbe26c17ca70ea19e488b50af21c2f48105f17a3f85e9562942a83245f0ea628679860b517cb30b50bd29c2f4610ea1665287909533c2bc7d0cf2242bc6e98a2ac2d4c30791b4490dd1962bcbb09d2fc15e648cb17636c5f8cf14a5b85f8d717a3746a8c310613a5a9420a72f4658c91ae27c6787f25ceb04d9761fc468b51c633c498e714e314ad0ab13e14e33c6a8e71ae3c8990e6254528ad1962d4478b71626881d4791aa19c4e8dd1b639c538c516a23c718d715e28ca90bd254228590ca1a44d8eb0f628c4195e24c3a8ad0e329c6889f13a2ac598bf17214e27c4684d9a22bc2b4b317227426cb107f30c5f8a335c2fc224c314e3e84989f31411a5f87d18a6d83e8318931124b85b0820ec5285393e1ae468bf1b615a348b90ad17a36c570e32c426ca133c29c5e8db1562c41387517e2e4134509522742bcc5374c10af0b72c42cc4f8a32e42aca90fa144608469ae29c234930d7194398970b70408ce5c8bb10a2ac4b89d1ae12436c7d18229c2ac758d7176264a90c92249504699e618478608fa2a47188913a162658ab0872fc4f8bb1667381fccb0b330430c2d8e32bc2bc7317216239c7d0af23c2bc9314e2ec6d8a92d424c608b116a2e4518db09d2ac2a89109f2bc538eb3140ea338af3542d47389d19227c6b8c314e1dc398eb1aa264ad31c2f4648bf0bf14c448d517223c4888713e2b4428c505e8851ce3549d15e4685b9662842744490613a3a8308f60f62ac508910bf0f639c468f22b4930b30c22fc2284097a20c448750b3324478af1aa1ec6708f16e1e4428d517a1ec568a11122a4a51c618a2e4598bf0e238c2f4cb0af18a5484091a3244b8a312a4d819c6a8dd2cc5b86b12a2bc628a91c631c5d96a1363ac7389d09d2ec5586b13e2e45a85a98e23439c0799613e6e8488791b426c658c71562ec950bd19e2ec5f96e13a628e3264136122598e33144b98218a0e2438609ce2945a8b71c66899a156344568c316e31c344639620d25f8688c716a2944487632c2fc7b0ad16a4c85f8b712a5086887515a31c4f91e09f35caf0c71dc24cb903a9ce32c5888f1ae2845f8af2a431c249aa11223ccd0770ea264408d113e2946097613e11a5f8c715e15e6a8cb0c72e44c8cd0cb294c5069162354468b708f2e42b4930de19a4085c94e3042fc6a8f6678638b9085314678c113e2ecdb34c17c2949712211c3d84511a2545486b98e18e5186994211a5c85a9663042dc870c312a186468b51760de508c1172368588d31b62345489727425c25cc31963045d8b3214174ab0b72642acc507b18a5e85c95a1861f45b8c51562b4638699622ec6d89927c17c2f4a51d618c17cd708e1144b8691461ec4782f96a1dc568170aa0d4448a90a508d196294c517a2486d90e2445083b89f18a2f4b705a8f213e60966538608c316a36c5d8b326c32c32c398ab13a5b8b512a2845d8a918e6682586192a23c3a89b1b618e498619420e21d4488de11e628bd1726a82f8751ae1b44d84b1622245686b97a2d4548c513a30449887172284518cd374739b20e62744d8910fe19a408e31a235438c951423746287b15a1765a85b9061763a83392619a2dc5d8791363746a9461f45889f1720ad18a20ce719a2945e84193630c314b511a15c498b91ba254c119215e478548bb1a2204d31b60c12d46289515a3545296610a24c658af1ce1c4228c50f6374598ab17a2e46489b29ce1))
(br 114
(br 111
(k 7 25 0x33c6d8498a717a4c8a51c23541565d8cb2845f8568bf18a588e712220c478af32c5f88711a2644f8a715a284528b117a3846a8d72a46e8508bd1462ec6e8c515a132618619665c85886d1aa33c4f8dd13a24c538b7196688478b913a24c2a88d17e30c4f8a10a118a3449708d1342f48b1ba11e15cb109f29c2e4d50b9294c90b30a535c6e89d14626c2a4af11a25c5b8a70912fc35c83102156658b115a23ce3)
(k 10 34 0xcf1b62ac648c31022c46c8b307f2f43745e8a129c2846b90617a638e70cd0b539c618b91a22846d8cf24c2ac618931ce2ec30cc91661ce5e8db27c2ec6189b0f61bc4f8a50bd35c668cf18a38c6892e3acc10ce2742742e44e96619a6d8598932c42cc830b3344314688cf17a2bc910a71ce2fc678c30a621c628af1b62745e91a162244628af1a24a8578d92843046c9561ba5d821cd91b630c639c63acb70c30c31e43a8930fa35c7383e96e1026d86d97a14a3881e4bd16e2ac528af19e2fca104886530c678b71b6598498598c73046692a14a2cc284cf186688418cf142628738950de2043a8c50fa26c388530ab24c6d8af14234426c558af17e6785f97a0e72ac6794a35ca909711a1864e89112a3043787118a294689b20d22946188d08d194234c115611a5f8688bf27424cbd3242841523e95630c4a86c90e17c5e85498a31c5d8b738c759961861826b87f0d224c598c90d72a45e8549b6182628b113a32c2fc39cb11762bc5e8cb13a36c408c51425b86b8cb091314648db19e39cd90b71241fc5f8bd0962a4268bb14a19a2fcc11ae1dc649721422ac5c8c512a30c4e8bd19227c6b9c63ac850e71c63646886c8db16231c718971ce608628609ce3987704d8bf14e6e8870ca2c4638851b64986099e16e5d8688b91c65784194a1822ec6d9ae182648498e72a4364598b914a0742f86f1ae2a4718cd1924586d8d11ce24c668a90a938c364d709d14a2bcc90db16e33c9132c8f0718a117231c6e8e71062c45a8c90bb13631cb30a73646686899e6089d0bd1ce24c6e859893344508d917633c6696e1262f46c8a114a324548cd22c2dcaf0c305d19e738cd13a16a3f8a71b612e5e8528de14a5d8e30cd14a38ca107f1423e85a8db2bc638d90931162bc4789d3245b9963ac990af0d118a10e2bcb916e5086b11e31c344cb13e2942bc8d182364558438c538c1b65e8cf1b223c528e33743745e94e0409b65e8c70a73444985c91e1a4548ab08d0fa274cb15e33ce70771b23745b8b118a1446892e0d933c6e84d9722745d8c515e2046385088118223ce32fc32c738a906f2fc344bb0d93045886798a0e23446297209739c6394e0a51c4e30dd14a2e4ab3242e4678a735c7594632c9912e6f41d8550ca124478a71c6196488ab0f23646086c94a14a5887197a1b65189f0a52ec5c85b9a21663445d89516e24c548b533c2ac730c51b62a4598951a238ccd0a30c139c5c8d113e2f4c70b5091132294378a932c6d8790b314a6887398e27c36ccd15618e5c9860b72cc538e31563445a8d93742e4558c117a32c508e319e2c44f9ae3acad0e30912ac6d85b97a35c6084d8b514a2ac6d8b70cb2bc668950ee22c6c9421ae4f8718e62ec2bcc91321c63244d83b0e625c4c89f1821c65b8db29c36c6598e1ae3245a91e12635c6c89933c588488a110612a608ab0cb3246b8af0f62ec5897e1322ac718a517a35c5d8b11b256816ca10f21c46b8af16a2ec36c9b0ab1b6254528de15e4c85097a334648a92e416a6b856976264468c9142192658510c729c6089d0f612a529a23acd50268c10c127c648cd0a72ac588c52fc3b86292e234314b51321322e4c30ab14e5688b1063ac304758d512e05f24c690c139c2fca10832b43145188b1d65c83c97a5b85c8a32bc3045b8bd1b2324758af14e274b30c117220c4b8b31361dc4585d122264578ad14e3346c89d1aa478a51a207397e27c5888f3043b8d116a1865688b15e2dcbb0b914e2cc4e8a90fe2bc4789314627cdb0a118230c6887d05897e5c86094a1aa4e8558951b61948f1161825d8398b92b4578a735ce1))
(br 112
(k 10 31 0x1862fc5b8c116234c5783045b8a32c4648ab14e25c509ae1ae3649f0952cc1ae608eb1a607c148cb14627c3e8d91922cc4b9761922545888d1b632c4c8bf24433c25cc12a4688214b9152324338d716e1ae5085d84295e204558a316e368758cf146364750b2244234548d70ee28435cd11b23e86787726c2ec9f0b92cc15cb10bf25cdf0b91122c4258950a90990ea17e4a9c627c2a49312e37cc113629c508d119273826c619822ec4b8df1962cc558db1a23ac6993a0ce678bb1661bc509b234c22c811362547187b18639c254738cf30439c698bb23c34c7396218233c3392219634c9d0c33ac284254d31d65b8458951ce0fa658a11c66b81dcdf34419c458c313a28c648c11a235c4a8a727cad02b99e2ec33c9b14e1924f89315625433c970ee36c33c5d8db2bc3d82b8bb2c42ec6c89f19e2ac3d8db35c7186f85d0f215e6b8c112a25c5c8a31b61dc5d8cb2dc2e45686589d15e1144788113e2ac5698229c508c939c6894a10a35c608d90c32e4498609ce1ce4c87391a2cc30c598d92bc35ca91d61a60b6588a917629cbf0ad3442fc689be36cb50c318217224c6c8c914e6f8950ad32c2bcdb1c60921ac5a86713e224538e31365f86f8c91a6304578a71c636cb70ad1be7397a364ad1922dc518490d938c274a50ae24c5985192a20c4484589d204364b90d92d4368bd19e2bc4d85183b96e1b4678a717a2cc6489d0fa758b105693e25c3d8e319e16c758719462dc4d89309b2542184a90a19e2dc2e8b52c43e98213a6d82c88115e10c2289b0b72cc4a8b50d61bc3b8650c636c538c917a5f8d131436c6f8cb08f364568bb182196548688ea2f43443a8b511e5f86f8ad17a2d45f8ce1b62a4950773142b4338830c53042b8771be6782acad1262f4518591761966186b081126264618b53146f88f1a24b8338db1462d4648bb0892bc6988f0f22c45e96e0852b4518cb13a2bc32c5716e3145a8578cb29426c6197a34c214294b71524485b8cb1462f4eb0d323ca71c6668328eb0eb27c398710b32941cc330eb1045086d0bd16e3c8990e713e1425b8cf0a6264830cf1be4d8658b319e4688f06595a4e8609261be5c8ab0bd15a6185e90a09313e39cd916e1662dceb0e72744284894e1b2618ab0bd16e24cd30b323c950b72d4364698e710a2ac478df14a2d4b103398616e678a90f63643586d16223c718c13342c42ac951a6314598b91be2d4bf0e71be6b85f9a26a84e8d50b317a36c569a61964685b8a916a20c330d31f41c6698cb1d644825cbd2444d8c50eb2c45585b8599a66086297233c34c6d8cf11a2ac4d8b91824785a9a211e2a4718c510233c33c970772dc6899a1522f4e719235cdd)
(br 110
(k 9 33 0xb91422cc688bd19e36c548ad1866985b13619c3987f12610c4589d1ce15a274408a913e0ec3e8bf11a354538cf18a264488b931c30c698b90c71744787b0b922c3e8358fe22427c8d0ad294488c515232c30cd70b718e33c7389f18a354870e31722845494614632cc937c0b334ccb0cb18a33c458a715224c598c337c1a6719222f44a8bf1b639c39cc72bc2846f86a95e21c658c51562f44a8639ce1a65f86f98636cb504b9ce618af07f10e2bccb1460e41d4339c61a45c85098a2b45489f0873443445496a6f8830df1a2558db19e0cb37c71922354328bd17e254498d72c439c6388b0d218e498d11662dc558a11721b41d8a31521523248f1b614e6b8d517e34c4689b1223146f98218e2943b8c913e3444186896235c438b91022a4284588b51a22fc6384b10e2bc6489d12a598d30d33141eccf1b638ccd03f8650ee29c569963144f8cd1ae1be6186199e14a6885192a0ab32c588a51462b4548aa0df2c47188f10e124548c51f432c37cc319e21c5382512a154628d7096184430a52e45a83c97e0ce2e44c84b19e3442e87d1522444489712a28cc71a61be31c568b917e2c4930e31162acbd18239cd90b309b27c3e8a91b6142488ab12a20c264ad0a1234518d909915e5f85b9960b510e2cc6c99610e5f8a5136314548a317227c6096215a2c42b48718e2e4538d115e2fc528458ca1a41fc9f0cb1063885187f1dc2acd918a5e8548d11863145e84f94217a3f85896a30431cb7354eb)
(br 108
(k 9 33 0x6290e2b44f97a35c2b4a50d7234eb0b724c294c30d72cc314d509532c2645b8c32c4314468ad18e30c6d8cf14e6486d8991ae30c9b0c917e33c5e8db18e2b44a8330ea378a911e1b43346286d97e1666186f1962244f8b70cb2c43246594a18a3d84f972196294ab17a18a2dcd737c2344d8eb0ee2044b8951aa314588d738c6712212e35c35c628cb11e30c588b31c62acdf0e335430cb919e08e1966a8bd18a2ac4d8e30cf2c42f4b319216e6b9d619e35c5d89f15630c528db12223c4c86a9c6368cd22c33c38cd719a3ac5f851344354668a70c5186334538ab1722c4688a90da6f8bb19e2fc3a8b71c65083d0bf17a2cc4f8d51361925287192e334638c30f62046b8d114224c678b90d11b629c718718d12c43546d932136448688e314a224771961323e8638c32342accf0cb32426c438b714e31c6a8b92fc16e528bd35cdf0658c91321d42f89f2dc528ad17e2f42845e8ad1326a8d119e758538ab162478758759aa3244d8bf11a27c638c319e23cbb0a719e36c1c88f186344638e31ae4a8f20bf1e4b50c90590fa204b70da2a45287594e1d66289512e186508759722c41d65b8bf0f66b8330d7234314990eb2ac6888f09e2f4518618c512e2344c8c91aa32c5f8658c92c42249b0a12ac568629a26f86a8759962043589318a2843a8bf1ae2c4648ab17a26c688a911e13ccd0c90ea3ac558a514e35c4a86b91e1625087b0b725c4689b1aa344e309b1aa2dc2b4eb14a3443d8b912a2f4628cd36c354658b317a234688c51862e46b8db2d49d0e30e32fc648cf0f635c618a111224c4f8b915637cc10528712dc628d116230c558bf0c127c508ad1722f4678931b6698e7)
(br 106
(k 9 31 0x579c61342148f12e2d45d8e315e254688c315232db12343247f132174214790cb10a064688c9224218bd13a33c4d8a10af16e30c548bd13a3145a89b19229c698ab11233cc113e3345f8d718e24c5885e8af16635c6886997e1c63149104d2d42fcdb0af1b6588588db334166618cd16a6cc558e31a236c628af2842645489f136174bb0b11b626c5589714238ca50db17e3344f8731662a4718d329c2845486d17618a578d112634cc907917a156588d118620c5d8bf14e2642284f8de174649726f8ad0d31b62ac5e8a502b1962e46b8d115e2485794e1a6458698d6172588b70db2842e4558db27c2ec6d85d17225c688cb04229c4f8b114233c9517e1a66485c8bf18a1f45e88914e24c2fcd10932ac648b114235cc10c92b42ec274c11722c43b89f1422246499a1764d9ce13e2244d8c70fa10e458750b32ec5584f9421425b8648c71762c4d70c72441d45b8763345a85e84194234c4a8751222ec1d89b18e264770d717a0ec5a8b11363d82cc9314225c488bb2941664a8c915e16e5d8c716226c3b8b519a2f4cb05715e14c528990ee31c5d86b30c28430c930c327431c9114a1a6588b70bd2ec2acb519a568304668d31564a86b1be2d44d8bd1322a4418c729c2cc4483b94a26c318a109a2dc6481a8a52a46183594e6285d8a10ea2d4448ab0761bc6388b18605e568a7344eb)
(br 104
(k 9 26 0x36c678c913621c4f8579ae31c4e86095a1926284f94219e3d8c338c19e7197a1424c85b8d711e1643487b1362b44c8bb18e588ab19a2fc498a90c90699025e8b71c627c4888f08f112588588822fc5485e88b0e6204378d31c61d44189f0813245493a13e36c648bb17e35c7d0811c66685a95a0912f44e8e30a62c4378bb0d217a568b50fa27c5488f2e415c4985116a23c448831962c45f8658bd2740ec4e86316226c6d0ea1ae5483a8fa5583b8c51c62ac5393210e2bc2ecb90c91a44f8750fa1725689b0f6196558c533c2d4648650e21cc5b85c91635c6684f07a639be1a628c658991821c65e86d99a2b4558c31ae24c5494a1b61dc1ac951762a44189b13a1643284d98a0ee3145e8a90fa678b509516a26cbf0cf2943046d8a53342f47188d12217a2fcdf1b61c6204a31a6182528a929c2ac284498990d66f90e30c6384f8629462ec528cd18e568538bf0ee22c438a51922ec639667582d46d14a2ac1b8eb0c931c2dc7b17a15e5884919a15e4c8871361e43e85e8a70e608a448cf1360e43c8ab11e2944985a97e1d66d8c728c17e469520f20fa23c499a631c6789532c19a518af17e08732c3e8b331c4a8c52741023149f10623c27cd71321f45783a92619a6587584f2fc5a8c703e97e2f46587111e2a4a304f92a29c658b517a35ca5304e7)
(br 102
(k 8 26 0xb33ac558ad11e2e44a8bf0b232c3acbd0b714c36c5f88f12e1c44a8bd30435ca709310a23c4b8bf19627c5598a1ae5086d8a717e27c388ab12a2f447986264095264538a50a33145c8bd3ac4f8b11b6324598c333c548d300fc5096630c19cab16e2a4439b635c648a70a127c4c8b90529962e46497a1b626c36cb317267824c658ce1b44f8a10c62fc5498a16232c9737c3ac4c8b70da2cc6588f16a33c608d32ec32c758d318629c3689511a18a4e8bb05392a608730952dc1a8a30991462dcc906494e2e4518c517626c9f0c30753245885d0fe35c51859196478498cb0c1186284a718a2ac588d72a42546085194e30c6485f0a635c5c89b2f4e70b119636c4c8cf0db32419ca712e2e4598bf16a2446b98e19226c5d8c318a2fc3b8bd166294658a11b6578e3)
(br 100
(k 9 29 0xc70bd3042985716228c304a50ea35c698c50b722434ccf08516e25c7d0a718e2f46b8c32a42dc658c119c2dc698a127c22c36c852b431c5e96a7189313218a2a46d8790571965283c8ea06b314650cb33c398529ae1865a8c70cf13a31cbd06b17636c4d9061864685e8579b65385d8db19e30c6b90213a25c6796e14e1b61944098a31c2d8a919e14a5e8b11865682486d0be2dcbf0af1462944e8b509a2b46385b9420d65e85093e2fc539726f8284d319e24c5e8cb1324a8659c61c4508a318a2f42685514a538cf1022144f87316e22428c28c5b8c303a1d4528a938c6d8cf31c31cb113207523c13c528a10a929c7d0b131c254bd07d22423c718da27c4c9820950ea1f4c11324985195e14e5f8638718cf1262c45095a4d8698a313e24cb939c15a26cc708b2dc4f8af0e2264658c317a1f43689117e3045d8a51ae598658b51ae1d4268930e62244d8bf18e304618992ac28c718d717e1644e84484b8b1136204c517e36cdf15215e15e6289516a24c4c8bf1ce5b8628bf15634c4d8e312a39c7d0b71ae5986b8d316a2dc468e313637c559821ce1a622cc71be2744f8e309f35c25c7396a0ce39cb90d31b638c35cc729436c4f91a1525f8398931ce5b95a1ce1bc2c4b316e2ec5e8e332ceb)
(k 10 36 0x2ec6b8d317e26c2b4cb15e27c18e71822ce332c244c30b72bc30c8112616e6986392e2ec538618af1a62fccf13e4e8b71660ec6187f12632c638af17e25c408b50fa33c4f8a71726b89b2f416e638cf1a62d4448ad12c38c5f85c9ae32c38cb50e331c568ba0e315a1c45c8730cb31c4d88116627c498a715234c5d97a22437cd71541c66f87199624c518af17633c698990e32d44f8c32941962fc418d711e25ce30df2ac37cb315e2ec21c6b9a61be5a8718d730c678ca1c62ec5a9ae1cc3f8650d721c35c971362e43e88314e5e8450df234428990df28c4f8ad17e08a698af16e33ca106f86532c638c30d333c4c8bf12e2e41882242c9be33c5f8c706225c568b71a65a88d0509be32c4d86f9562b42888517e2344f8a712e28c5788f06231c398d316a2dc679ae17a3e84b0da2782b4c30df32c5a8b30d22dc5f85b8931862d4569a625c34cd70ca27c4d8cf2c438c6b9b60cb16e38cbb0d32743085a90236c33c83083144224d70c71a6568658a310e2044b0e318e36cab0b51ae2b48f0ad1ae36c36cc70aa4585b8ad0722ac618d71be508970b518e2747f0df17631cb10c726c37c5c8c72fc4f86f8ad0df1462dc5c8d70891165683689615235cab0a327cd317e11230c7198e18e4d97a1be2ec638b11a635c6d8cb214196698c71b627c6b9261a6539ce0739962b4678db07622c398970d26989d1861a65b8bf12235c588311be3a85685b8b50b92b4438d71b629c488b117e6987114632c6792a1362cc6185112e0fe638d310a38c678a30e718633c8d0c336c1c64a8e719e28c990e72944f86d8b317e1c64388517631c518970f627c529be19e2c4718a714a36c55845055264438b304a2442c432c950ee2cc214e31b6164498ad19c0c82dc951c636c9d0cb19e35ca12d416a1ce4a99636c638bb1ae244698ad2a41c65b85b9be27437c6b0d21763d8e70b736c31c4595a16e36c5d0db1c6618459522d433c6b9261c63e8678e32ac15a6b93e19e2b49b09f28c34c678e315231c578b51be28ca70699ae31c6d8e70e720c4d8a119e5897215628c31c7f14e2e414a3f9a619e34cb10ab26c33caf0df18e2b48705f1422ac2bc5385f15a519b61b633cbb126274598588588e3116678911362fc6388d15a1be4e8d30da2e4cb0e327cbd3ac09f29c29cbd0a925435c5115a1f4558811320ea4986313a1ae2f4c318e2c45f82547918e2941b8d711618c5a8c314e659ce06539c539721ce5788d1662444d8cf0c70a339c5b8b108f15e28c4c9b616232c970e71ec39c6d9161b65986593618e5e81cc9508f1425a8a719626c5e8c730c34c6d8bf13630ccf38c294294224630e628c699ae1a67387d15a264658679c61ce32c931560a535c9b0db1c6418b30e317e32c6d96a0db33c4f8e72f42b4c30b52c4eb1be60838cc712e13e698a514216a678ad17e35c38c6b97a30c488af0cb14236c6985f92e28c5284996e31c2ecb91061a64486d8971722c463871112294990c727c2b46d99e0bb34c5c8b11661a6578bf2f430c699ae6f85195629c35c678db12629c5e8ad0db09d1243a88b1122845d8b90b12bc2949f17e6f86095623422c20cdb1822c46784991a1564f8af1362ecc739c35c498830e30a50b2678d710a116368bb0c65185d9022745485e84d9ce38c5a89d2b433c33cd712c2f44b8e719e3b8738e319e468679221be6186b8c71362f4ab0bd1c64a85896629c35c2bcb115a38c738df1666086f85c9ae10a718c712e2ccb73acc5)))))))))))

set_option maxHeartbeats 0 in
theorem closed23 : ClosedState 24 238 (Nat.shiftLeft 1 23, Nat.shiftLeft 1 214) :=
(br 117
(br 115
(k 8 23 0x20c29c6b8df3042cc4c8bf0ea2443b85996a294d10b326c21c6a99612a224cf0c11b632cb90d52b433cc318e09532c5c8cf18618e5089714a354b128c5f85c9362b46f8c71063542f8b30c72c425c5190e1c4344ab1820fe26c9f0db2a428c548b32d4bd0790b137c608a915a30c6b98a0f23146b8af19e30c638a91962fc5b9761963046a8af18a284304bf1361aa5385114a1aa3a85d97a2e46185099e17e5685c9b634c9d09517a33c688c515a30c4799a16e1a6568a30a32f434ca91962c4608c519a2fcc9)
(k 10 31 0xc5344bd1c238cab0e92544884b9921ac4e8a908b13a2a4508c111e1940f89116a4f84a842992314df0d11c64c8890c52c45280fe338b513a2c46e8c91c238cbd1221a2508a70ad17a344649b25f86e8d918a15a6886f12e24c5284a9d21c6174990d12242fcc90cd1ba3b85f96217e3744c8a7384374a321c2d423cc91c227c384bd1222643345e88513226c4f8d117e6e8629c619a374a10a31d24b8a90dd37cb30bf17238c37ce10a317e244588ae17a3184a96617a314c90c121c3446093e17e478384589822244d8df13e6e86e86e97a25c6f8ab264314708e32742545e85f142192459d2364af1da17e17a3449714e2bc29c629be1be4f8ab1ba3b4bb0e30e3324598951ba3a44f8bf0e12840ea1c6568c93145a9b218a384648dd0f62b45c8993343a437cc92a438c6c88115227c6f8dd192334bb1da5b82dcd910e08a458d11c63845f89916a1ba2dc718b31a220c9309917c17ca90d13044f89d0931d238c5c8bf37c19c598e313a668708a5126568ed30c2e4568459c6094208c510e30c6e8b709e2bc7487494e1a22b45b8e92542bc7487312e314378ba2445d8568b91ba1ba5e83b95629c598c517e1be448e919c2f4b11c23b4c70e914a3045b8a90b7374374770c51bc4886e9461a24789f0931a2568579921c65586396613e3743d8e10d60c25786290a2a44d8b30d2304588bf1325e8ed34c1667489117223c2c4c71b23345a8c51c61023146f8cd17e264c90931d24584c95a13221c508a31362cc718ee2ec2b4488b91763642e4a70d93345186c96a34c5f8b32dc304538950d3274648e31222846f8608c91725b84e95a4f8638258cd3144f8bb14e1a46f8649322ccab0271c62c4648d90da274408991d22d42b45b8d91d22d48b19a528ed35c0d92dcad0d92fc608a319a25c648698568aa5e84389d19a2f4650bd2e42ec3345393a4784b8bd17429c5e8652c43644095e1ba6f89b0bb1622e434877136224538af1221945698e14e1b26e8cd17a31c4d8c119c6b8358e90e92c4568c716e2e46c8bd2d42b45b86715e1dc4b8a71be172639c616a31c2e4931d22bc2c4a71462443b8e30bd2b46b8970d727c2d4b70a73341fc5b96616a264c90e319231ca90e91926c92a3b4cb0990e92fc588c90b12f43b8c71be17e2f4ad0a10d12f44e8a90fa4086f92e1a26686f9362cc304d70992dc2f42c4c117e25c2c4df14635c5b8ad0bd32437c5b9020772ac3e869162224991b216e6686c9524a8618bf14e2dc5c85b98e274548639be1be1d4c91ae16e30ccd294769b60a13a4214bf07732c4486895e29c2f4df0d92ac1e46d8752e41b25f8ab23c25c538cb1b23045f9461822e4d718e2dc2a46d8d70db1c4748b715e31c2f46913e2246c8ab1724a84d96210e1d4c30b110e7083297617a1862e4e9162344578a116e16e708d729432c5f86316229432c9d18e14e4f87d0a335c618a91121964986b9723646d96a14a17e5b8a334c2946085c96e224708b11866284d89d1722fc4a86914a2d44c8e114e284628c31c6668ed33c15a19c528911c229cc71a63244e83d97a3046685389718e2f42e8e1182334ab06484b3144c8cd18235c6e85594e344318b521c142568390961bc538cd0a12044998612622431cc514e3343796e186314d906d0e925c138c71561cc6087f18618c6b8a10a76f44e88f09e1d22844a99a1ae5b8668952f420cdf1c25983648b13a2cc6087494e1e4588df1921122c4d70ad31c9f07916e2ac668b313a2a44c8248e627c588dd14e5d820cd118a22c4f8689862dc2dcbb09f324314508952cc3a4a7132364af0bd15e30c6986187093e31c248571925485492a1522746386722c2f44a8b71523245d9661c2538b108b13a5a85a9ae186668648cd13e2f46e8c3162379963b4d5))
(br 115
(k 10 38 0x791961962f87b2ac5c88914e2b43447488919c2a49d0ab12e678e309d15a61838ccb1aa30c588d61c62ac6190e1c62f4768c31ba2acbb09b17638c688dd1865782ac629962f4538cf16207b1e4d10ad2846e8d51722243b4bb1c6278578d5324cd06e87b1063545c88f126184d117a30c718ed1762943a8a114e5b8688ad13a2f45b8ed196284558a717635c1b8c31523846a8a51c6518bf13e09d38c951622043f8b915a618dd1961a4358e11322845a8d70e32fc2c44998a1625b86290e093314bb1aa19617e16ce33242ec6595607513a718c928c2ec478ab16213a708dd14613a668d51925e86189315e2ec628ab17a17a5087191e374374a706694643829cbb35411e538951962f4268e3324274bf1ae5483a8471722d41d84d18a20c658e91462f4309a214610e558bb1062b4508a70e22746a8718992c45e8718a32dc649da1d23845889d1423244289517a3543143a84d11e2143195614e768539760be6593e6082b4648bd1561ac2a4bf0e31d432ced0a9186244a30a3344c10628bd1da60962234678a51361022ac5b84698638c648719362942b4ed0e31922d8659ba1960d65b8cd18a33c334a33442946497e1c65e8c119c17c5f88d0de3b43a8748ad38c2b8a319a374508cf16226c304c30e32f49d067162344648a51da0ce718cf1362fc3a8bd16a16c3f89f12e314731c20752dc748ab13a38c7082a98620c5485a8a91da214419820892dcdd0a53143a44799a578748e116a2f40c8ed1622446e8b72ecc70a51622745489310e2344f8ab0e6176518750b61f43d87f12e1e4578a71722845b9b609d18a19c308b51c21c2298d10e92bc2b4ab0e930c2a4ed0ad2dcc70b1186384648a30ce2dc558d115e4b87917236c6a87b13e35c5e8a72cc156768731aa1063a4c109b23c26c6f0e21da2685992232c1245e8ed2d42dc518ab29432c488b524c2f4568c11923b42b4cb16624c1c4b50c926cc70448ed0be35cbd1261823889b196152224b5192244224b31aa3b8508af2e41da3244a98213e558a50c13543c8cb0c92cc578b929c2e45987319624c5787713e2d4478ab1d23543e8f6182334488b50c22246a8b91665d8638bd0c7284748d51721665d86a8ee1426687690a18c538af16a1d24f8ab33c2842cc358512e44c83b11a1e46389b1521c46489f1266d8498b315210c358db14621c1cc9f0b311e1ac518710f20ec530c11f41ac7f08d0952f4ab19611a418c706b18e6485b95e152196638570be2ac5a8b9294d10b50ea1fc4381b48f106608a713e2845283697216a468cf0b72bc5987917635c559c6698708e919628c588a116e19e5d8338c5176124508d31463743a88315a2dc2c4c31d25986a8dd2ac3147f0e92fc28c0ecb31063345a8e90e918a09cbb0632b45b8e109d2fcbd0bd0a732c6a8931a63a49505998a3545e8ad0bb30c4889712a3a4669521661544e8e11d22fc4998e166274588971521d4568a518e2545b8a315e2344088936c31c628951b632c418b51263a45b8d327cdf04f8ab384488971361366888712a23437c9914a2246789d0dd1923844388d1322944481d4c91c25785b86e8ea2a44393e25c3b8709562746f8cf28c37c6e8c70a32dc3149912e33cbb0a31c25685b8ad1562545d8b117a2fc67897192598688df14621c568e11822a4182628b311233cab23c234cd0b91be3046389515e2941243045f2b42e4b70e12cc26ccd15615a37c5188914a234609526185d8c31be2dc4a8af15229c588ad0b93145585c8f215a4b84391e15a224c70df244db09b1323044784d8da31c3049508327420c970c31522986097e1323986394a18e23c890bf18a5384e8ad1be23c5b96616a3446d8b311e438248a928c1742fc493242d42f99e1322dcbb32ce5)
(br 113
(k 10 26 0x1d236cb91522c4618bd0c333c30c8f0b52dc32c5f09b1e45185b8bd17629c4b8851966486a84e98a33ce10c50b73245c8e10fa32cbf0d116e16a61887172384748db0c316a0ac4b8e133c658bf2bcc10b51ba36c2eca11221ba3149f0dd28c2d4c90b718a5f85c8b71b63244c92e15e3243c8ad1326586d8c91322b46e94e1ba598578bd122274c33940f2658e91aa2d41e4bd0c92c4328ad17236c688531da24c708b718a528728bb15a28c678b7126324629ae468851063141f89d19e1ac478a317a17216e4d86f14e30cc90bd2a425c6494a0e51d22446091a5789906097a27c618a515e28c5985295a508438b91823147285393e1165e89119228cbf0a53443245c8c3136274578bf14a13c3b8bb17a36c5496a0a52b45189b17e3145e9ae384c70508569962ec6b8c30b92bc5984897e16e518b10cb324e50e515e4b8cf0be3844c8ed1a22f4499561da33c6e86096a31c548c91763445c8af13e35c528ab1645c8d116a2544689913e304294dd0dd2fc234cf0d125c5d8b318e3243796e22c2d42d4d11da2fc678c71ae324378c1126284a30dd07694a1a46e98a2fc638a71a22dc5c88f32c2dc6e8c516a2e4528a71561f432cc919e6a8e534c284708d312e2d42947098a15a5385e93618a2f470881166638314e114a324588c714e2ac7707d14a1ca5588f1a614a4f8b31b6314b70ad17a2043a89316207c27ca11b619c314c917621c538ab1965f8478b534417a2946296e22c3a89511a6b8588ab17a136518b513a24c3445a95a2a423ca71421623e9ba6c94a30c768599aa1243b4790e5234294830af2542086a8e51f42949309f33c3746796a1aa4b8bf08109f284618589961ec3586597e29c248b505f2542097218624cb70dd05f2e4658bb09f33c8515a1266b8c70b11aa35c2e87910a2942fcc70c732c5185797615e2b4830c32d45b8578a52a46797a15e2c4698a11561946b85592222c3a8ad09b31c4c86597a13e2b45886f1962d4639726885f8d714a26c598a118e2f46a9b23a4df)
(br 111
(br 116
(k 0 0 0x0)
(br 109
(k 7 22 0x2b4668b10cf3145189d0f231c5387516e11c2584d8d51c229c6788d1026c8728d92bc2fc2487518a204618cd23c2fc708ed1323145889f19e2ec5b8de14a3547688119a384729060a226c5796611a274588ed18a33ccb04a99a3943a85298a18a4c8d91aa1522bc568911762dcc30af2743b4668d32cca10bf0e62bc678ad1aa6881449d12e1d4678c511e19e29899106162448c307520436465176354638458cb18623c5d8a913e498579a6334c9)
(k 10 38 0x324468af1aa23c4a8930d527c2e4b70a31042e4830c92241c49909217e308459221723b48109333c334a90c90fa1126788f1aa16e6b8459323143a8579622f42f42bcd51922a45b97e334d10e2498810c21a444841106244528cf16e2fc548cd1ca11c0d82912a1746a88f0fe2c45c86a9464b85c8d708b1462f44185d16a1a4278cf0aa274c9162638578d50a33746b8710ce1d41b8ed13a5085689d17233c1e88f12a0dc398dd11a13a418a914a31c19e4b93e15a538668499ba508498bf16e1dcd70d71da0a25f8a112e344678a91aa519b21522bc5e8b70af24c344530b9144468d70a71262dcbf0a72742fc7109f1262dca10b72d42fc204d110629c6b89f16a1ae5b85b99a19a678f61a23246b8d51b227c669461ca22c688bd1b2569c21b2314678af16225c2dcbf0c929c288cd04628424c324b70dd2b4548c511e20c6785115e3345f9a21ba6b82b4c91622fc4e8d716e7085b8dd2d43846e8b51ae2fce51da4d85886a8b72bc5686897a364638a50c73746785f95217e3546789f1a2708539ca106344364bf0922446a8489da27c0f4339620af354e50e11aa2145b8811fc2fc2fcd506e3945388112c3944a94219e6e97216223c678e112e2643e8a11262a46a8a3334254638850ea16c728ed12212c6e8b713e28c4e9ae558408e109d3544489b17a12e384668890fe2344889b1022dc5e96213a628af0ed1c25f86a8679c23346290619a314930e117a20c4695a19e5a85f9ca1626e8394cf19a2846a9521ba354990bd35cb30850a52b46782b1da2ac3f84f16e07c498bd0d11ae3245889b0fa29c5f8b911e3389f07297a3b4a10b31723544d98a0a7284708710a52e44d86893e2dc408b30b933c33c8d0cf1ac7682dcd12c42c4d522c17e3b47090a2f4628a70da2dc6b8a11a257824c8b1c2116508ed1aa33c910249162943f86b1662b4628bd0ce2dc4d8a11563842ccd71463b4c71ba5d85e89314214276841966093314ad0c52dc308970a127c2446e8ed16e6b8578bd18a0dc488530862dc768961ae728588de1aa264ab06a97a5f8244931022ec388e508e18c3a8b10dd0be579921262849b0ed17a12a6a85098a2d4228611ba394678f61422545985995a2ec314cf0ae2fc558d72a415a2c44e97a354338e516a5c8354599160ce3086a94223c1b8649021523186b97a1fc114b10972ac3749b12a0d722c9f0810622a44f8431365b86a98e0f4d9093142669860921fc30ce504e1062f8b118e29c17c17c8319c1242f87a0be1245909525c3b4618dd18a294679220924986e8a716a2ac4a8971ca11c5294615e374729761767088f0dd19e30c498c51c225c729161126b84985892a35c4487f0962742c4791362bc558910b1374518a91c22cc294a70dd1c22c4c70953442ac689ca5082bcc516a11c4d8771ca1ec1eccf1863746c8a71a218a58862952648558890e61ec5c89717623c638a51c25f8274c916626c638bb1562a45785994212a1145d8a318e1fc59962142618d10c91a23748d0a53849f0a70b92c46b8a512e1dc6e8c512230c708a3334cb05e91217a314a511e14a3743e9761664d8648bb1a25786e8ee1ca23c9708f1ba3785b8a51fc2946e8b712e4986e8e22546185e8b31a2374728c508f324314710c5254344284e1192658c31cc2dc5989729c2f46e8e50961bc1f871192314458a70f230ccf039942294358070aa0e41183f07f2644689b0e23242e86493e13e3c8770a60ae488a712a30c519da1663b4708731a230cb10bd19a2c4768cb176294598ad1ba394679561c22c4598732fc314588c91c2224598dd3542cc648951a229c6786498a28c3445589519e578bb1862841dc529961466e8678bd112568e52e4d3)))
(br 109
(k 9 33 0xb21a44c8e92bc598768e11d216c670c21e43549709d2ec384910c324c2944e8d718a09c6e8e926c2eca9384548b11a21dc4d8e91da2f46a8d71ba28c3889911221ccb1921421dc418bb1d25c83b4cd0bd15e344a30ae12c549af1361c45b8471ba3a44904e99a5681e4648891726689d0e21d43f8871462a44a8d509212c6e8e915e188578708ca344598ad1722dc5d8d51ae1d4628950922a47491e19a6788b13e05095608a5c8b307e314668831521ec588cf0e22b4ed17a10e6e85e92a3443b4990ed3543a4d716e3246188f3045f835ce915a2e4668cf1aa264628b714a2446189b1ba384c70af1c23b4678a11662dca70e11d218e628bb17e18a3b4c10dd23c1da608a31745b8438731c2668518e12f43a4d5172324689a61c215a628ab1522945e8951762dc29c468cb1522f44d9d2304688bf3641a4708ab12a14e6b8658d71c2438bb0e12e42b425ccb1ae254570b71965786e8691ae25c708591063643c91a1821e46c8831723744c8fe1ae3845793e0cb14c378ad12e384a30ad1c25982dcaf0b91c22aca3122304b10b911a5285086099628c4c8af0fa384384628e61c24083991e14a6c85796616628cbd0a32e47707d1721e46c85908a2943885e93229cd50a119e2f4548911c21c44a8d91964483c86694216e4686593a244538ab12a1c44c89f1ae19a678a90ab2cc2dc7d14a31c6e9360e62341f4d709925c528b90ad20c4a8c530ce5)
(br 107
(k 9 32 0x1b21b25184911625c4c8428d918a32c5f87097225c438a7304384a112a2f4688cd1562cc4c86d3046684a9662d4304970fe144448730ce2e44288f17e3844e87d11617e6a8ab0b91821b2618a719e2c44c8b31aa518508cd17a56830c5e93223c6c85694233c4a8d5156659ca0d9384648c51162244b8ad1aa08c378491320ac4a8d10f22f4558b3196334930a110a25c3587915626c4987f0e628c668b7196768384659ca18a608728b30e52c4688e110c32cd51263246c95e0b116e608b519a19e334ed0ed1fc394709361c23b4d10e11a2334890a51da3347d0c13146189307d1166c85097a1726a8dd2ec3945c8b31863744b89306d0e232ced17e1965a8d918a384c709f0b1364628d117231c648bd12a2cc558588658992244b8a71162cc6485118e1d4ed19a394d307689d11629c1a4208b92d44a8458ca1aa4b85095a6387b1361422f42d84d9621b43f83b0cf2e44e98218e618239a22245b81d86718613e5e8348a22e427c970c724c2e49d16e6c86188b12e2d44e8c908e1ec568ab2943744b88116e344678ed19214c5c89313a2bc568a71f45f8990c70e230c5b8570f21ec1ecb5095304448851562e424cad17e1363e8cb0cb22c2ac9934ce9)
(br 105
(k 9 32 0x558a916a1cc478d90c2244528ad0e92dc4d8a113e3045e8dd0b510e30c4f8d93843a4709460732b40f25598a136244b509f18a6081c4c125c2f45a9321363146190e1d230c518a21ba1566086097a2943a4af1862b9da18a18a2843c8953b4578a516e354b10c30e92943b4af17a3845b8d51ba5d8498af1b217c5e89b1ba18210e4d8af1562c4ed14215a4786294a384c703a4d53142b4e10e936425ced0bb1c23b46296a1d2548508d90c33a4c10559da384c729c224538d90c114621c4c89f15e18a288a715222c224c7176768790e12d4558b11aa5986287495a3846a88f0ad31c384a90d52dc2a44898618e4a8dd17a364bf0b10c71327489115628c5683a4c722c5f8768c5284314970e92dc3a48f0a529c598dd0ad1ba7082249716a3146e97a18a5481dcc51c26086e893354cb0d917614a384a90a922c5185690a116358469661da374599361aa5786e8ee1da5e83a89708e22c3b8a718e2bc4f8d916e1da748871ba28c5e9421b21aa709622ac234568bd1c22c45f88f14e2dc6a9821825a86098a678748a117a2c4538bb0fe3144a8508748e6768509661c26e8ab33419e5e8d912a29c7089f10a2946688f0ee2dc5d8c315e2ac588c5196354518c732411e5287487329c29cc50d618a5f8771862445e8dd0cd17e7082b4a717e2f4298391220fc6e8921d2588b31b216a578c7192688748b116a15a6386d16e254358c10a73141c86293632c5f8cd1a22243f8c31922f4578b31ba5c8e5)
(br 103
(k 9 26 0x2dc418891463545d8d916a2ac668c313a1325688f1921b22dcdd0bb16223c6a8c119230c870ab162324528bb13a30cbf0a90c3364578c92cc2642048317e1dc5189b14a1646284d92a3542dcab0e21e42ec518671822ac3c9420922e85a95a0c31249d32ce517229c4981d4d9176324538c31361b22845d84b0be1ac498c31aa6688f1622fc5785796e19a6285b8c50ba3646187911e1bc5c8811962b4649820cd2bc3c89d1525282ecd9116274b33842fc2ecb308722c5589f0bb0fa1ccc91462f46e8284649824d86c8d51464186c92a1ba324708bb0462f44c84d0d226c9318a13a26ccb0cb15a5c8714cb1763742c8c510a24cb514a30c2f4498750d620c6c8e131ced0e51362dc1bca30821a43e8548852bc17c4f0e522c394830e516230c5f88f16c648791761764b8ad0729362fc9d17229c49830c970b60cc7688510e092324470de1025c8b10e52fcc104594229c618c117625c264c90a12b4154b70e6186358a931c2fc5d8c313a254518a91722dc498a729425c548c90fa20c3d8bb14210c2c86b17e0ea2a4990892dc6a8309661a4528c7334e9)
(br 101
(k 9 30 0xcd2ac578d91a22ec18cb50ad142528a30ab2cc5f84e85a96628c408ab1b21c44b8d130c2842a4ab26c186558a51162bc3c8d116a2ec890973143448f0cd16a1dc528a30c325c218c518e23c688190f22ec378a126430c568cd18e3143483b0d623c368bb1422fcc10478f617e618cd1663046a8872f4314328d511216c2f84e8ee0be688b31821164787109a2fc5e992728dd17224c4f96629c29cd919a12e4086c90614e498668f618a228578ce18a5e8538f214e5186c8fe12e478539562e42f4bf08b35422c669520973345694a19a2a4a10a91765b86c8e21b2448d108b21ce106692e0d25288d0b72cc1fc5e9863841fc4505a92e3d82389d21c2b84e9121ca628a10d93741fc4b8870da314458b31ba1746f05491a374a708d2e40ce668b916e16c278971561e47088b23c3146687916e2646e8e110213a508bb12e1865a87094e578294e519a274bf03c99a4986c830cd93149f06c91a132558bb0de23c4b8931421a45c8bf14e3842e49f31c1cc5a8b30c225c5d8dd17a23c5b8b913624cc93a40aa6384d16627c5e8ab0d9374528c5172284688bf1921bc3c8a71222ec608cd146354b10950d91d22841848b1625287708715a5a8c50891ec2949f0e91fc4985b1c22cc384c114604913e2b4209b21464e86f18211c31c8b17e18e5a89305f12c5e8c51425c8588559ca3843b8c108d2e45d8b52443446085585f1166c85d9d20a2408911262fc5193618e083294e51b23043a4c50c11422e89d0b31b26a87496a1b2384628a12e4af08b16e274708a11722c44f89330ced)
(k 10 30 0xad18a11e4f8910c629c588b30b217c2dc890c52642dc930cd28c6e86297218a364711a205f3542a44f9c21726285c8e11aa5887094e1b25685e8c533446870966132136508c516a2b4668bd3742145c8c516e3541281309e1ec3981f12e18a5e8b514a2846e9767286684d9ca3142f899126244528bd192344598dd2ac2e44487d08618c3d8910b62a4508a513235419a5c96e28c1aa384599ca688b514e3246e89d1b2578498e119a1264b8d514e28c6884991e2245889f0dd1a205c3d88912a25c2b89d0c92bce509b1aa2c4d90dd15e408314bd0c52bc3347f142344418e112603e394b30dd17c334a50e52c45389704b1361a24b8ab14e2a45a8b11426c86684d9b2234518ab1ba29c2f8b1166448669925b8628b50ca1cc428a91aa08c3d85713a2c44f8a7067166344448731aa2b43b8a913a2943d9ca4c829c459b22f4708cd15e264508dd053324334649a214e2bc728dd26c3644085799a3946e96e0dd364a904d99a374728d1304bb3a43846483299a14c468d50d924c4a86715a136384a10559a25286c8cd3a4324dd0a3126294458e52642b46685312611c5c8668c916e748a3096244708498d51921725e87495619a258488612dc519b21ba16e428d514e254708a323424c649121924f85688319a324e518a598568669821166a8791a2384518771ba3145e89f14a3a4a916a0691b2708d10e91a23144989914e668a90b71ec4e8a50d9182568668d1156488304cd284344648a1394314b51ba5d84288716a25c418b309b324628a71723943383d8448971822cce916e2e46299a1d228c598dd24c6c8508a70912cc3a4c91ca3646e9761b2528214439d22545a8dd1463649d0e11422ac5b8a519224c6c9a219a0ee5085c956344528e516a24c6c8dd354af3b41662ec1164998a324408a910e708a30c61566686697a29c418a513a0d5102508a513a2c45b895086324628dd11e20c284354e112a3143589b16e1926e8648dd28c324a52145984b16a1aa578628b91921ccbd394354d104d98a18a668b90bd2dc5185c9261ca378970a22ec6a8578d529c5082a4cd384284609a21ca5886a8870ce26c4185715629c5b8d10ea3745486513e2cc588c5264e90dd0792dc648ab1362c4538b507d2cc508bb15a334498d110e6c82f88b354d91122542e85312e19c3d8c50b113a07c6287b24c6e8cd1a20e23346e8d128c2c4b50d52cc528bb1c22a44d82e4d518a2a4528a71561bc3e89f162748588e512e374598a3152294b706a8953344e9321aa3743d8711c22945095a7697e0af15a3146686c8c115a5e8d13845f8a51161822bc5883383f98a3542a87511e21c5a8b33645086095a2dc4c8bf3a42f4278af0be1a43f89913e2b4498c913a334608b32a4354688a90e23743349d1621fc458611222ec408b90ee27c559da1b23a4688b31062ec102364e92bc2cc518ee1d2528598d12642fc3897206f1f4c10b23343a4608b91663b4bd0d917e2f49d15a729860b71860fc6486b0962ac428b311e1cc3b8344c91062aca314e2fc374648690ee30c5e982172528528c318a568648bb354e51b22a45a89312e04690a6485588d19c4e8a113e19a5f8274cd2a411a2848b156254408bf16a2cc518a91b25785f8a116a364648fe1926085786491653842866992364608a717e5c8508d91ca164c33a40ce6c87495e30c2a4d10e211a4d8689822c43347497215e2c86e95a1b22cc2390a1ba5e86692e15a2e44b8bb29421c1fc439322c4228a914a3944d97e1aa5a8608d51623a45e8d91ca559da384c7))))))))))

set_option maxHeartbeats 0 in
theorem closed24 : ClosedState 25 238 (Nat.shiftLeft 1 24, Nat.shiftLeft 1 213) :=
(br 118
(br 114
(k 8 24 0x1363246b8e112e304750c129c5c8b110e344c30b137c678871223044c8609923542e4a50d525c658be18632c6b8a51363845897a0e117cc502f986568618d119e31c5888715a354528812342b435ccf12a3145c8bd13630cb507519225c298bb0ba33c498a30e61f46189b1ae384628871725586b8e118618e30cb90b9324384a70b5172438498cb1b2558558b90e61ac950b931435c708a5196224d10c710e2b45c8bd13e3443b8a718a2c467922248314e1186344438992dc16e354679b2264428c91c23442dc688c91c22ac9114e2f46f8419ae1ae5c8c528430c598990b91c2608d518a668af)
(k 10 40 0x1621ce568d71d214a6a85f8b12342b4488a9132718b917a1721d25f8e71a2354358bd32c3a4458529ae234738dd09e33c650b919633c538e309e2446e8d117a4b8274d517a5586b89d10a204528ab1862f45d8cf17e3747389b1c62a4b51c2638c514232416c354a10cf2ac224e70e732c4f8db08d142074b90db07521ca50e32d421cc50d51ce2e8599ba1b6688659c21b631ce909b0730a121ce31962ac568e10e127c2cc429b60ea2f4e909f15a3a4b90c91d26e8d125c36c4d8e11965882dcdd04539c568e11c62e46a8cf28c2ac648e114636c348cb1ce374bb3043c860860966166408b51621366486093e2643043b89f2ec214a709f2a42f47918e39c1e46398609530c2f8a51660dc448e908621c6389717a3842ccdb2742ccc50bd1b65c8354a10f220cbf0278b32145e8a916a3144382b0da3544f84d1721823384918e39c550d518626c5389916e31c5d8530aa186738e90d22f45b0811661ec5082516229c708c31762746d92616636cd70bd16624c5f88514e1666b85e97230c2044e8b939c6a94638ccd02d4cb1663546d8bb0f63443449b1d2172678589c2122384738ea608671261d2528dd116324618d70f22547f2c4bd3244387b15a1dc2e82d0923a43587107e11c2a8a71022346e8b91c218e4985687b33c21c950832742dc8b14639c304748a31ce5587f0932d42c46a8b710e146548419121023985493623426cb50b12b41166a8ad2845597e1722c45a87f11a3844a8a51222f4608a727c2fc488490a6114348811462744a8cf1c21ec384b91d2182558748d52947389f2cc156748dd10628c374cf0a71ce13cc10f61ce5b84c9925d86a8a51c21bc2b8b310626c608528c712e2fcab0e12645d8b10bf156384568d51662ec6093e1721b42e82511a2c4408952d41a24b96e6585f8b709b3445286892a0864885f9422c44f8a71c22eccd36436438c9308b284748c90d521c2846c8b307a1a4749361362cc529021aa38ca70e320c2ccd70791b6192458a51c635c408b31d22487196e0c20f65c89f14e1dc5a8870c3144628551ae3247488911a3285c8d517e36c6b8991923a4628e60cd106338bf1ae2d44598e0f2142458a713618c30cb118a264598d71922443f8e921419c7187918e30c628ad1625e81e45a97230c498c51ae658448bf18e29c498d51321722fc438bd3642448507926c32c7d0d92846b8db1d25585f8a10912e42e4d913224c254ad0bf2945485096217e5b8b30cb36c22c6c9921866b8e92742e45e85c90e2dc628a71ae334748d528c264588e316a28c598e9156324bb37c1be5e89511a36c278830fa24c5f87105594a628a70ba25c5482c45e8d71364287b15621c2c4931ce2fc618cf28c648508b108919e628bf1861624f86295216c4a85097a19e738c92b41ec508973742045e8c5166174538e30a3374558b11924c86f8a50df2f4648c512e33c6e8c31b42b46e96a1322fc2486b16215c388530ba144368811661dc4387b364264448a71261ac6b8870ad2a45f98e14a31c448569623144b8d90d92ac3585894616a5f86296609127c2886b1022ac5a8992f4cb0c910e094308a914615a5e86f19631428cab0a926420ca504109e1e86490a14e368b51620a5314388891624f84b8a717621c4f86f1564d85d89f14e668db0a10ae38c5d86598a598489ba0ad1d4228490be1441f8770de16c5a8b31321ac558cf162638df30412e5f88510e1446586098a264558a30c51dc25c678a322422ca90c1334224a109710a4d86292a1626184394e35c29cb50ad15630c678b114e639d2698af))
(br 116
(k 10 38 0x5c8d519217a6888908b33c2cc9518a0ce22cb71860bd1625a99603319e3385f14228c850d71aa3146e87318608c408250ce6dc428b510c1fc5b8cf1562545e8351923146b82304a2e4408851743146b95a2fc2846b8d516a2f4648dd18a2dc6593a75813a6d8130a211c3b87b0ce5f8b91ba2ac538d71a23546183accb1ae36cb50eb314308e31ce28c709520a13ac678b71723245f8c31ce384428dd1162d4bb1220a52fc2447098a2ec4484f9b61ce5e8eb0e730c4a8b50a51862ec718b50fa538628bd204314870bb3242fc5885e94a29c4482f90218c6d85f9720da6499e18a214b30e717a33c148b90ee2c44e86889d2843ac8708a2cc6d8bf1466b8498ab1b618c61889192204348b916a0cc3a8bd1ae284539ba608588d50eb314548bf0d526430c628da07d17cb70c335c16e338c11166481a49f1b6264588e710e3246184f16e2a4b50851062045087b12239c4a8a7176324ad0eb0aa33c2c4c306a0f41788112a3042d4658b315a73837992182278a916e35c5f8ba0cb2d420ce7192284588bf0e72a422c678db12a2ec4c8fa192558b30913546b93a0aa16a19ce712635c4a850849274314cb0e72b48f1c2638344508890ba274438ad13e2fc6e8db16e0a733ca515623c5989b1863146484f8bb17a6a84c9ae758e70fe384488b518e3c86085f98a2546e8cf12e17e548c90bf3843e8e71962646a88f09f1762cc5e8659a226c6e8a119223c6785d9ce2446a8a91c24e81dc9d18a13c2d8971c21b4288b3112154d882b15220c688871265b824cc519e3543687b0b7264548a10b72242647d1ce32c7089f0cb13a6886897a3c8e30499662ac2b85510a26c708bf132374648c11422f4678b91c63546708707a10e628c90a212c274718992a4264a10da1f46a8e131c2f45f8c510e2144b8689ce37421c9f1520fa678891c6354a309f18e28452899192354128e11522f4568bb1c65a99a1821ce6a85b9260be5a8a119631423c3f86318a5284988b0be4285a8d538422c990c71ae5885189b0da2146d8a91aa31c6b97e16a354548c116236c5288518a3a86284994e35c4c8ab0f61426387f1022ec1d45d8b539c344971d636c9f0d7093314688b50b63544a88f176284638e72b4204558611822fc428a30f21dc5485598a1b46a8b933429c428a11262dc3486b0ee1ec1b4bf0bf20c3545693636c294518a12c4cf34c294368a908a1f4a512230c2b8eb1121dc238932dc3d8a31021ae5885a92e14a4c89f0a516a4e86892a1ae5c84f9821d66285d8db0c22044884496e2644a8c51521ec3b8c31465386b86f31c31cad0a513e5582dcd70f23ac618ab0ea1d635c9709f2b435c9509723c29cc10aa18635c6f2f42dc9b0a50bb34c618c51020f25e8698aa274398b11422445c8a918e6a8618bd1561942a87b1362d45889d1461dc608931522b4508b937418e27c528f22843a8bd10613e4d8338b71542dc9d1aa3745499a39cd905f93627c4b8a31aa2845287f0963247585499e19e4a86791217e308309621926887591e1363ac3d97a1d63145c8d121c4c87595a29c344648eb172374558ad2ec26c498872d4304688c91721e44b8b517e5984e85b18a2ac478690f61dc438b131c2ac3aca919a3242883191e14e6286290e17a328d10a924c21c8316610e324548a51d615c2489912a5a8c732c32c1f4490ea204509b216a16a628a914620c274cd19e1fc24cdd10e2cc588d11b21ba5086e8629625c85c98e3acb70971961bc5f89f1b210a244490bf17c3acb709f20c518951762b4638d116633c64986728af)
(br 114
(k 10 33 0x1dcd71b62dc831ba12436ca71a214e36c531620cb2946e8e6106508bf05a99639c528cf17e20c3b8b11ba35ca90a91326285888331c274b90e727c5786d8ad16a2846e8b11a23345c85093e33c4b8bf15e4483a8b70a9284578d119a374950e70b5314548cf1a23545f8af32420c638bf15e2546a8a914e2242a49f1ba264648d1214354538d709f2fc17e5090222435c8f0bf20c6485388d16e6386092e192658608cb314579c617236c528cf0833243449f15a1c432c419ce14227cbf0db17e39c8d18a16a37c5688d18a38c870b51ae36c2988f1c6354688c929c1a4b71ba2bcbb0608912dc718d70692c44f8669b616e388658b737c38c639721c62dcbf0a933c224538d11c62fc668b93243546488d17e37c6589f19e36c5b8dd2ec5792613a2c4538bb0652d42ecc50cb30432cbf0cb1a24986595227c284659aa0992dcdd0d518e314549b60df2846d8b71ba718608cb1b638cbd15e4d83f8df1ae1265a8539ce1ba1fcbf0f21be2a48f19a09136c8d0d708d36c508cd2b42fc9b0a90a91f46787f1be1ec278528de35c2a43c8c11b65a8488db29c5699609b14e608db31c29c2e4b532419e658c91822b45c98a0c932c628ad16a1ae5d86a8df18a5c9c62bcab0e709108f39c668c70fa274d117e2f4718db1ae1043b8bb08a2245a83749b1321dc418b51521cc488871122545c8549b638c6b8bf3044f84299e0bf304ab0bf32452833c319ce344468cd0a92dc608549b61fc264d717a6586586599e2fc4c8bd1ae27c5c9be2bcb30d11be14a678a10c12fc304bd1621566285582f98a3444b8cf0ea304738b33243446d94e192314498951322045f8cf17a36c568a5156658648c515621c4c9c61c617a6d8c112a294478cb0cb39c588a70cf3449b0c117e3244e8a10de37c4d8cf08d1be5586092a2b4538db37413e4c8a71b638cd715e354a30a218c4c8b30e23145a82f9be0a63149732c36ca317e16e36c5f92a166688558de17e304628b512238c0087519a44838c46996648659ae1522643889719a1d44488d33c3e8c70ee0d63042249918a3245f85193a33c324b318e26ce71762e42fc38c488951361c65c9be1bc6488914631c324d11ae16e468cd0d11c631c6b88d1926086b95a32c850a30a914e558910d73043289b0de2fc2d8db12e2d49f08d1062dc254c916a38c2e8750ee1925f85f93e1343e83e859952688688c12e42a4db0329965184f87d29c234bb0d135c1724c8cf1ae5692618213a11ccb1be3345185f1762447386b92e1225982f9020fe628608b336c638598db12231c4b9725e8af30c35c248b51ce29c2f85196226c5e8db0db31428c688c90492ac304b90e20fc268191222345a87b13e2f4124ad30c3045e8e71be598124d71a22cc6d91e186668618e717a1ec5887396619a4785992629c50823c93354b70e70d52845a84518618c30ccd0912a430cb30b32f428c4f8de12a5886098a182648b91565f839c304bf1723144906e29c5a86f8c917c294628ea13a6886f96618a3445591a1a24785595a11e5b9762bce10e31ae39c5f85f8c323439c6d906186598619a2182628508b11662a4cf0c10de2fc738cf13a1e43f8971ba388b907518a1b627cc117e2ac438bd14a1ae5c8539ba17a5885f9661ba30ccf1a239ca305c94a33c7395a0c318a518bd16a29c588e10f213cc90519ae26c708e71924c86286197e2e4508b11323445688f19e39cb70e316e2a4528891563745f8e71b61b6388c9172174538ad06e25c3045e93e3146792217221c284438e126c4f8db19e2946489935405f274c319e1d45b8810c216e5a85b8ab21c2ac3a92a3142fc244971663e85a91e16a56899071956528619a212a6b9966c8eb)
(br 112
(k 10 29 0x539926d8d11323546785891e3c8551ae2ac568930b314a284648d10ae23c6a8679722f4398ce1924f85e89116633c5488316e2b45c8921622cc678b714e36c6b8bd13e32c649166f8c312e1c62dc6f8bf1ae16e4a85f95a1425384a98615a324690c32642fc618c23543585b99616e2a4528d124c33c568df132354498d7186588528b12f4d30cf1aa32c588589722ac4f84a97e1a622c7197a1be3546e8cb17e42837cbd2b42b4c3192758758d505699e2cc284bd12a39c6a8b11726f8e31863746b8972741c65b8eb0d51a26f8758c20f22c4a50c321438c8d0b721c648b90c92ac37c499661aa4e8d70eb0bd2dc8b0d116e4a8538e32b47387192e1623446b9bd1161b4428971c62746e8c91863f8db2d4102528bd0cf2ac2dc6d0cb17e2b4eb07d1a230c678cb17c33cb30eb2e471822cdf09e2ac358e314e2b4698ee196738204df08b33c5a8a71ae0943f83512230c5287139e19c3c8cb1c64289d1ba5d85182dceb1b4428871aa39c5f88d0852b43e8b514e2f46b89d0ad2ec6e8d113e32c48899314244518c91862ac5d8cf12a2344d85f8bb13a374468b512e1d4628e31564282ac5d9ce4f89b0da18c4e8b51d66287b1c6294618b90c525c5584099e3245488f1ba498528d71764186b8e712a3745a89718a27cad09313e30c5b87311e3741c81d1722ac418c92cc254738b71ba2acbd0c50be30c568950ea2746e8b317a658df30424c1563b94e20c5d85d8ab196408618ab2342549b0c927434cd50d52846e87b0bf10634c5689d1922042d8a118a1e46a8c30d2678678852c414e498a116a28c438dd17e2c44895213a24c8f0b70cf19c348d31461d4498a918a0f22a4970c5274438c336c28432c4d94e21c5b8db17e5e85f9a238ccd0b916634c24877132304518751622b432c598b137c33c5692e11a4189f0ad29c32c5c94a15a15a558b3324354c30db1a65a86a8c126c5d85888d0fa244608d511e2b45989f1a626c4b8e309130c30c750ad2ec648db2f413a6589f0ee1fc598eb1c61865d8538862d4354790aa304c50c91862c46787510621c5a8bd1c63142745e89e204498bb1526685289d0c532c6087312a1d4418771761825a8df11621cd71ce6c8af)
(br 110
(k 9 30 0xe30a50f2354a31520f46d89117211c418d734c568951ce29c4e839c7513a36c4f8bd15233c498c514e2645c98e1c628c6783b08e0f4658d30aa2546a84c9223144486195a1165b87194218a548a70c734438c628a719e3446397217227431cc30de1e4528cf14632cc937c3442d8551221be658a11ce1b45e8bf18e1c669839c658a137c5b93a1a6458971b65a86f86f99635429cd11b609937c950e72cc328b518a2a45f8cf10635c4989717a58839ca716a324318bf18e2dc388a11a628c558db172344598a911a26c498c51be60830ca716a186588b704a2a45285b98228c508c91b634c5c8284df18e598598c324c37c4999e1ce28c9d12e2fc7199a498cb07938c688c70e32fc2a49b0c519438c4d8d108a20c488c7154618c919e0ce558a30df14a38c558bf09635c8b0628c719c458d71c4294538a90a71b40f8d118e15c4d8a30f4314718c918633c6b93a0cb3144f0cb186184718c91fc2b4bd09f1625c8d30338a731c3b81911623c6b87d1021be588c319a0b4528a918a13c258c91a62f49512e2d4608e73645784f84995629c358688c12cc1f8790df2a436c8f1b22845281dcc128c2944a8a315c29c1e4a3142304bd0a318237c3f8c316623c4e93213e5c84a87907e2944c88f35430c6a8d118e2fc9716e14236c548bf0d61fc498cb146364344548c11465e83f93a29423c2f97218e5b8529be5685598a18636c6889318a2745385996e2e4cd05b0c31e45489d1661fc528c50b337c5085192e2e46a9622bceb)
(br 108
(k 10 37 0x4b9d629c4f82cceb11e1dc4f87510e2844a8ad03e2f46499a2fc6385b9ae3446d8cf09b14a31c5c8c313e28426cb11321b6408b30b317e628688b123c294d70ad192678528ab1862c45397a6f85f8659be25c6b89f18e2042b4a10b731437c930d71ec31cdb38c38c334c517233c4387d12a30c4b8659ae1c65b88f0b7196758c71c4314568e311a3242f4a716631c558b90fa27c5f8cf2ec790bf10e17e4d8b310225c508b90ab33c4a82e4ad3ac4785693e1bc31c4f8eb30c38c6f9ae1b635c758ab2943ac3acb712e254558a713231c6d8cb13e38cc50e30a73ac528b90e335c35c5c96210638ca90fa1be2546f0bf27c35c6892e23c6d97a1d62dc628bd12a33c648991422b46d8d10da19e2dc6d8b915627c658c31622f42f4d137c7199a33833c6285c96e32c4d8bd15a27c2dc3a8890fa27c508b119e35cbf186344eb0b71721466188312627c4c8b115a3445f89b0b714a3142388f136598648be17e1ecdb06714a29cab0b933cdf09f1be32c5687b0ad21c3148f16225c538d11b6718cd22c19638c6286f1261ec448950ea2441b8a11b61cc6485e9be1d632cc318e1d6588f20eb32c6286f9922845e8c70b3334498c319c5f8b90cb12a3146f8c31321265f8911b62ec668e322c1bc618c914a3341e8bd172548cf3543ac2ecd519a2e4468c319e1aa334278a314a36ccb1062ac68812c4d99a1c4498db0672fc19c9f08d2b43e8c3067156438a1146186334418ab17e32c8b37c22c5d8751a228c548351021bc4187d0ee26c6f8a51aa7185885296e2246189f1722f44a8cf35c284718d50d52fc558db1662f4618a913225423ceb0eb2e43ac513142b46685694a174518471ae14a628991061ac35cbd0bf1b42a436847132658bb1622cc3acab14e10e6789518664822cbd1b630c6a8b914e254628458a10fa0b4538d70c630c4787508b2c4658c937c679220f45501f4e317e1c44f8c51ae30c4a8b91b63c96a0bf19a17e678c310215c5c8951062c46d88d0ee29c528c508b3242c45b932758678930f60bcd884911e234358c313e20c4489535c558d117a13c518628a914235c598b111e25435cbd0db1742848d05f1aa6186d9061626884994a1b6558a713e18a2fcb90c933c2e44a88111223c588b314a1d4629966f85f8eb1ae1d64f8790f620c4689b0ea2846d8ab14e354689c61aa3242e88d13215c388d11663144f88719e30c6b89517236c7596a5b8bf05e15c359c10e22a44080908e2341a84b0ee2644184110e27c558950f629c5e8d719e2cc688b91962b46a92e4e85f8ad16e314538d50f62d46b8cf1862244a89f1562e46f9821c610e448c517e35c6885b96226c388470e328435c9f156324618cf1722f4568951b6698e7)
(br 106
(k 9 38 0x2a4658a7186254d30e324c244990db17c2a84714a2ec5089d0b714e33cc117a27c668bf15e31c6b8b116a4989906e1643c8c5136274598e318627c548688be1440f8471021841484a8a91a221c4d8bf1b6244850499862246886106a36c4b09b29c344498bf32430c6b88110e36c4a8c51925086b83e96629c3489d1524685d8c91422a4b10a11622fc6497216629c228250be35c408e30ea2fc3483c90a668428b31561a41a89b0be29c1b85b1261d4649a60c31665c8a918e2c4718d110e1a65d8a72f42146989319216636ca119e2a4628e3294579be0d338c6092e2b417633c2f4529122b42244f0be21cd31322842ecb10df27434c4499a196408c912e0bd34c558731ae548698b709516e2e4bb1322844f8a910225c658d71922747f09f07334c5c8a9192608d115e7386286399216e5989f0d32f415262902192298a50c917a1d46b8ad2542cc8f0d71922b4930c72643d85689503f892598bd32c2a4c30c50c52544c8a516a1264f8871a64581c82c8ba1e41488512a3144d84990e30c2984f8f61bc5e8a52742cc548c50e737c2ccbd0c523c2a4598c511e458568960de4c8658f62845a9621861024f8b13342a45a8bd132334618d318e3145b94e13a1be498c918a092598648fe29c668c32ec578638c90772ec538c117a2cc618af344eb)
(br 104
(k 8 23 0x15e5b8b51362843e89d17631c38c578a12b4294a315618e65835cd32342bc6d9821c65e8bf1323345489509d1b61a6478d719219a638509521065686396a18e5b86b8bd0a134c5a9c60a20a6438991c620c3b85696e1f45a89f0bd23c549721522e4458a318a26ccf06699638c5c8488b90e65e85e9a611432c9d0cb17a334318a30ae5f85f8bd11e17a448b535c3345d8b51424f84487d0e633cc72ac579be18e2ec648a31261c64f8950c929431c518c512a2eca70fe1c62b45190e2cc304568a1334304bf05c8bb1466f85197e3242149f1a6304628569362d4304b32f4579d60c21fc1e4559d60be658690ea1966389112a1b628c338bf1361b4488c72dc31c459620fe4c8244a71d631ccd07f1462549d0cd35c12a4f88317e0fa4e88918e12c5b8711ae2f41d48f12228cc118a2bce7)
(br 102
(k 9 29 0x34c2ec548451926089d112608890860a45a8530ba3245f0f2182324ad0d335c29c4c99618234c8109d0992b45b89f1964d8608bd106264558cb0d635c4d8b50d31843b91e14e33c638a92442245d8cb2e411e6589b12e2e46496217a2c4608ab19c162608670da2844d8bb11230c2a4b90f2629ce36c598bf14a0930b1284db1ce18a6184c9921ec468bf0a12f42a4a71ae1b630c588bf15228c128d332c23c2f4a31562fcb90931962c42a4589861264d88d18e2845f8d72cc18a34c2287111a2544c8bd6f4568bf1922e4738c315635c538a1196429be0b733c7385f0d729c2dcdb0592b4314a51062ec4f84192a2f42144a8bd16a36cb30a505336c678c11764d8588bb14e1e4618d726433c5e8db1765c85989312a2eccb0338632dc5689917a32c550c31822ec3c8b32fc1264d8b70b62fc5e8991766482dc891721961725b8db1422b4558863245f85d9321262e46489907c32cb304330c9d3ac578e3)
(br 100
(k 9 32 0x2dc4087314e33c5a8411421b42987119619c568568bd16a29c418911861cc5d98214e2d4a517e35c628568a528c4f8ab0de1e4214528b517269834ccb08531c8b38c4c85e8bf1061ac468b518e23c538448ad09b284579b60b6224810592dc6b8528bf17a6585f9860bd314619221763145e8a70ce2d46386594a176448af2e42f4578cb33c2bca90c313a314398591321dc31ca10a12b45a86d8cb214418a915e4f84f8a110216c4384d08223c678831222dc6386f0c72fc5d8a91862bc9337c1626b8db0ad2ac4b8b90ba1244686f8c716a15a3389b146428c10df2fc2fc698c11b62d4bd0df2ec35c990970d22fc3b8d713234cb70b115238c5e867176658af3ac2f428cd70de32c35cb711a0e43acc51322ec4d8a712233c508c32541d6698db1222bc508b918633cb30970b72c4438a914a1626586d14228c2f4a708318e25c5385d10213cc10cb16e4d85e89514e1dc148810aa16c5f09b19628c1083a88f18431ca90da3042a4a714208f1d4d316a5682f46395a2d46599e19e4c83048f1a66185184a9964f8bf18a2bce7)
(br 98
(k 8 29 0x7f34c25cbf19e1b44685498e274478ad0d235c4086996a1625c86b8cb2ec16a6096e1962e47d0cb172429c61ae2fcbd1862444a85b8b11a635c2c45f8429666182e4c317618c5687114a2b86b9961862dc699261ae4f85c99e0bf30c6789f1ae1c46d96a6f82ece31ae558a70cb15217611e7198229c5c8598b11522e4df0718a90fa2046098e2f46785d9be44836cdf1e432c548df16a5686f8fe1421524588f0722ec5588914e2344b9867386b8e31461d4278d30b21443e85713a1a416e7187d16a2ac9310a1ae538678ca1ae7387197a17a38c9b0bd0c123c498b912a2146f962146234c30c71c62dc4b8d3186568718df2cc35c5288f08937c73976758af)
(k 10 39 0x568618d72145786b93e15a6589701c4bf2b44a85d8b532c6985c99e2042e45f8cf1a66186f96629c37c224d319633c5c8a735c3e89b15e1be29c578d316e5186593e25cbd0e317e35c4a8ab0df30c678c715a2e82e833c659be2ac1b89b15e2d4264bf12e29c598bb2f4698718cf12a6b8891542b44f030cdf0cf2542b89f16e1c66b8a713625cbd07a2bc5d8568719be6393a0bd1966f86f9ae2bc698c7176254678b508e13c650558c337c578bb18e2dc4a8d30fa29c7505b9be30c5a8cf17e34c3c89f0ea2546b84708a2d81e4659be2544984d11a25c2f4ad0c734c32c5c8810fa4e85114e1be6b85e96a116678bb15e52835c6187713627cdf0d61a65a84910a23c2f89714e1d437cc717e11420cad12a28c678af16e5082e4718bb0fa29cbd1422cc528528ad16e31c618b517e698699ae1a43288313e25c548a315e26c6796217235c469b61321865d8a116e2b45184a86f8cb2ec6b8b71c631c6d96a12219e36cdf0de31c510cb17236ca90cf1c61546d91618e2ec6b8ad1b65282e4e319e2a46b87d15a1a4430bb1c633c4188504a1cc5189918637c6d8d70cb2a49d04a9be31cb106b8db34c4c8950862ec308b11062744f0bb0df33c698699c613c6d88b1ae2747f07196a4b85a93e1d434c34cad16e21c1a64d8810952846187b1522fcc716227c4c89d0518b31062fcc314a2246988737c16e6992e1b637cb50551be28c719561a61365b8db10e38c5884f0f227c5197619e31c568e317235c4f8e216e156568811462e46184493219c2484a8b90926f86f95227c5888716a2fc6b8e313a3f97a15a2ec6789b12a2ac588df29c579ce19e11a6d86d9ae31c35c890d725c1ae5b94e14e4c8a30529be2b46597619e2949315e14e234ab06706735c37c9d1a622c558af38c32c5f8b71362ac6186b98e2b42fce308329c30c9f09f24c32c5b90e36cb509d16e30c6789b1b635c558992a417e6f85499612a32ca313627c18e4c86b0be2544b8a91be5687389f29c31cb90cf146408658de18e558679a62cc2b4658a913a2e42a4df1c629c7f09515a38c3286d1562ccbb09b14e6d8af2f432c29c5c99e36c33c22ccb39c32ca904e9ce36c9b12a18632cb30b51ce2cc870df2b4528d30569be2e46d8a716a2a4698a517a21c6798e24c37c598b905a284548a706736c5a8e30a234c9f0ad08530c6985498e17a6d8b31361b6508a502f9966797e12a31c2a86317e2643f8e713a2d4d709b1a628c678e31522d49706d9ce33c31ccb1c624c6b9762bcb13ac13a2444289930c5b8a50c61dc548a70fa2ac408950e731c18e2b4e70ba11c3783f0a62a4348810be1dc2dca70e235c294bb34c39cb90639ce588b517e1862d44c8b91562fc528d317a35c5d996234498cf1360ea2fc658db07223c2944d0e72c434ca90e729c2fc9d18626c30ccf0db2ec28430ce72f42fc3586798e1fc4d8db2d42e4678cb16a2ec268db2b4e30a907a2ac0fe739a6254508c70ae2fc398a31761c4248b916a2444689315a26c6193e1c6598af0450b933c408991ae2cc558e318632c5184b0ea29c588229ce2f42c88316a0744f89b1a65082d0a22646b8471021a4718b31562c4658751ce2d40883b0fa29c618bd07e1642588303a27c4d8678e71ae1ce698c316a2f42c4b304926c7186d9720cf284a50d720dcb0ac33c34ce716a2f8618589a62d44d95a14e33c6b88d15630c1d4b70e72644d8229662d4890b524c579d637cc1))))))))))))

set_option maxHeartbeats 0 in
theorem closed25 : ClosedState 26 238 (Nat.shiftLeft 1 25, Nat.shiftLeft 1 212) :=
(br 117
(br 118
(k 0 0 0x0)
(br 115
(k 8 25 0xd128ca336c4e83a94e1e43048313e5e8890d324c3046d9621aa578578791b65d82285e9a237c6b8db12224c5288912a2a4770bd1325685996e1be36cb505e9a625c5b8af10624c4a8bb15227c608d11be2c4b90d113228c6b8db1765f82ccdf30c274498ab0911026b8d10c22bc538b918662837c690e2134288631a22a4698891222bc568b731c2f42fc539462d4628b11ae6785e8b919e3444a8810c12ac3445318a1ae568c33342bc26cc71a615e6a8b30e627c3286396e1a4608b119a2fcc90891622a45d83392e1be4f8669861765b89b14e19a33c4f8df22c29cd315a31ccb)
(br 109
(k 8 24 0x2b44a8dd08526c528831862ac5989f19a1ba588688e925c2b4990af0e926c344970af16c2289f1262accf0c917a22c4c8de126344679be1be5d84589517227c5d8c30de2c4748dd1266384a8b11ba5482b47497a2646f8891521ba618d9176334810ad0a32e46c87f1762a46096e17a364364a916634c678a51763445881a4af37c2b4c30d916e4484e8a11363797e1d22ec518dd18e2fc2d84c9be2ac4e8b70bf1325485c93e1be588c31a65385c84c94224cd7)
(k 10 35 0x6892e6e8d1112254428811c2294d30972cc374b10c120c4883d0bd1ba3444186f1622cc228c119c2a8650970dd2ccc30ab2d425c20cb31a23045a8b1186164648433542f4588e914a244708558b31d21cc419aa2b46c86a9a21aa6186a992194870d51d22b4498a30972ac648a51362e42a8c13342f41bc7087d1862d46e9661564586e9a62a45c93e0fe27c6c86e99a1743d8d31922f49d0d31662f4991c6166126244c51c238c558d10f6254568e90e31864385e91a1664d81d4bd186354a30c52e43549f14a324df08d0e93146a8748d617a2d4870bd1ec2ac6a8aa1d23f83c8de1aa5886f93e2946c86a99a05b3146a8cd1621544f98619a4486f8bd2645489d17234c7194e1d218a6a8d11ba38c4f86e8df1c627cc306e1ba1be628de1be70837c930863644f86914a374668e91864383c9362a427c9d0748d11ba3846f89b2f4448cd1c62445489d29cbb0810611066a8dd0d52cc2ecc30c5284354618dd294354a70bd0ad3143e9d21764f89d0bd1a22ec749be1be4c8558e90ab2f48d0dd2e44482144e9a211a628bb14a1d44989f1723044499214a324314b30a53444c88914e3a44f9a610e1dc4085e98230c6989938437ce31b25783b88d1522742a4dd18637c304a50e32e438cad0971ba384718350b62543188d0de628629761826a87084a9aa27c328c113238caf0931662bc6a8c1132334538c912e3f8498dd19a354578ad13230c4e9163a42cc538e310e0dc4b8a910a27c2ecad14a30c2b4d51322d4518b93642bc6e8ad34cb70d51ba344448650de1163446e8d30ca2a4a10b12cc284c313629c428588df24c488748749aa3746886195a324264438e92ac3a4508bd27c598ce1265b8598508b71366a8951ba1d45e8c517222caf0df16e1744f8c915225c698a738c354618510a61ac6e8c90ea254688891d229c5b976384c70dd0b7364578a11a631c6f86f8a31863a45d8b5344374374e916e22c518d21be0e6748dd14634c568c71425e86c8ad17a31c618d3182718508e317a334448bb3842dc4f86f1622ec6f8e11c6344c92fc19a5b8df0ea20c5288b11a1e4518429362d45887f08e2ec578bd0bf17a20c4d8b73a42f4528e117e2584f89909b2944a8e10992c43a4751a62ec618b52e421c718bd24c2145b8e913638c6187f17625c458b512654817cb736425c3a4b11c62fc138bd0e32d4558d90b52a4709420a92dc718d311a3a411a748bd1b22dc5a8cd1c22bc448c32e45894e17a28c608c311a26c3c85295e22c558c70bd2ec5c9a20e31e44985388a174358b10ee30c1785b0ca2a44e8c119a37cc533c28c2b46f8d524c2d4631322fc2c45a8d528419c318792e419c7188b0d61ec2985114e1aa4998e19e31c458a31322d45f9361262e40b64e9b2126558568b33344c8a30c6172528bf1aa2d46788d2dc1e43e89b17e29c6f89d2ec2ccc10ad34c126354558c93144f89d1a637c5f8970c92cc4d87d1322ec538e314a364af35c0ce0f66997a2fc2e46f0bd1f43488112a38431ca91062642fc4998217a51831cbd1aa25c4386b1ae172498e11922a4349161d23b8c30c70de1924f96e1ba2f4b30b10ce2248d0b312630c4d8b50ee25c648b91526f82b46a9163844c82b1226c835895166578338c11626680c49f12a2c41c4591be24c2dc5a96616e37c6d1360ee2dca917a34c9d0d909f166668df16a26c22c3396213e638d717a3a44c86a95e13a24ca91a65385b86e8cd29c578631262e4418e117e15e6f8d91ae2c44d8a92ec22c5e86307b2543b86c96e29c1d4a90ba12a7485f9761824d8749721826b8508a927c2d4318c31365899e15e0ce2e4df17a31c3b8c338ccb))))
(br 115
(k 10 33 0x27c5c8dd2ec7687497a1c25686e90e284384b51321c227c5d98a1626184f88311e2b45c8ed25c3849d0e114227c588ad11e3142ecaf16e2044c84f9466b8618bf32428c2249117e31428c9d06f1d4428b517a17a7485b9ae688628bb0ed2945685b1322ac4a8bf0bb27c2eca30731ae1b4a919212e2ecb90a33446199616e20c5d8e90fe1325f8790bf2844085097a2443d85b8973242fc5d89121c2e45f8b724c25cb515a0610ea6195e0ea274a338cc10ab0891da4c89f19210e26cbd126274548ad0ed314718b10951c63b4c31aa1a238cd7024cc11622e4c50f61524e87312a3444d854986122518d51c66585885893e3b46e8e31722d4bb3341d2324cd186186558b90de384658bb16222c518b514a344478a133c2dc3b48713e2942b4389921923a8649a21a232c9b0c10cd32c334b709e2b4470c118a344b10ce6589d0c60fc6e87f10a26c608ad16e324490cb0ea2dc578731364a824cd113638cbf08f15a244608b71ec1925b8c51621ccbd0c11923443446315a2fc2c44d8d1192438c517a20c6691633c3b4304e31a218c5b8bd04e33ca309b1c61066289f0be2c45494217e1fc528ed16233c568b716a2446686097a26cab0a10b13b4648e30a52f46e89b30c1b41d86712a20c3d8c118a2a433cc30a91d4558a315a2bc5f9d21c613a548b11da2fc528bd2ec7098e18e2f42a8d119218e528950ea24c5887f0c72144f8c315e2043e8b71422645c8a336c2745d8c3192204748e31422fc5294e0d116a2dc718dd15e38430c5b8ad15e6486e9960ad26c750c92fc7698e162284488a30ce144408991a22bc970f21f46d8d71aa2f45c89f14e5982bcb51c631c648750f216a518658a326438c4c92e192458578c924428cb308929c6782bce316623c679721322d4648c714e2cca10c11da2ec748b9294334304ed12a3a43b4a10fa1825d86492229c294b91862bc6b95218e0fa768931521bc4084094e2446586316e19e558638e919a458991ae18e5995a0852e45b9b6146284284c116e2cc2dc8918e33c23c3e9360be1f44d86b1ae2e4448c118616e5595a1825d97a05d22428cbd0ea1c4528cb0cb15e2f41f86f23c2f48b18e17a5985e9b6324d10db16e29c678710a71725d8990bb2a4136488a915e264ab1823242a4871960da2ec4b88b19e2b4b3354d30e10b50b52cc699961666d8af1863a434c618e116a2945e8e9264384698e92ec28c5d8b51c23547494217a3a4bf1ba18a13a658629aa2d46e8cd1d25483a8bd18a18a598ab09b3541bc990971aa2a4db10a27432cb508b08719cbb0731ba3e86e92a294708e92c430c1e4a71a632c678b50b116627cbb0c32a43a4c517e1c2579726f86889318216e31c499b61825f86f8d118e24c4c89d0811426d86892e224344a728c16a608a515a2dc508e11b65582dcd11b627c5f9661a26786f8dd1821726289d0df1ec1ecb518e14e5b86e92e33cbb19213236c2649d1662bc528bb10a22c548ab19a14a608c719233cc30c31562dc4d88f0b71264885a8e211e2dc7309722c274d10651a25986884d8a62645683b8a23e85488129c30c598d121c2b46098e08f17c4e91215a378328511363a85699e0ea22ca317e0da2fc6799213631c688df152528bb32ce5)
(br 113
(k 10 33 0x16a2e4508a710e2b44487d10a20c528dd05792225ccb0bb16a32c8113a15e5485e85796a3f86a8dd28c5f8b116617625c6e89f1221c4548b5172214c90a314232c5698a14e26c4689935c2142d4af17a2445f8659263246b84993a619ca33c354af0fa1942183c97a26cc311e1b67687286888f0721b4b52dc2d4a30f61862bc6590e106284a909b1c45884d97610e26ce90b731421c5b8af1da5c8548a10c623c5b8c51b6194528cb2544e85795a14636c588b533c26c568b512a23c628d513a33ce10b70b533c6a8a532430c254cf19629430c479ca1c45983f8ed15e21cd518a17630c658ed2e46892e18a16a708af0862946d8cb1925f9820e92e42e4bd0b230c4e8a507e2ec184618a50ea1b4548ad0de29cc90ad34432c6788f1d22ec578b31721ca3784e986214274a90c934415c5795a5084d9460cf26c438b711a628438c115a3a45185d19e30c4e8531b62a4991da09d1da608e90e6344970cb13228c3689d0e52ec608db2fc3041bce916e0766489b1723446287b17e3b45d8a91b65a8344ad1463145e9ae384c70528bf09d30c3c8bb11e056578c910e374598b11222d42d493394294ad0c91ba30c6594e0cb18a7294635c768cf1c23444c9560c12844a8bb11a2c41c8528b124c4789119e214448af14e2ac15e5c84a90e33c628ab0e215c4c84a9262243e8850aa294d50d510a3c8d105a8e13744a8ab1a2314498911aa5186e8c527c28cd70931622e4598990de0b2578a70af254234d70d723c1c4bf17627c6396e142294428b71ae1bcc90589da18c398c118e2bc378a516e3744886b1aa324374bb11e1825f8d114e658e534c2442b4c915229c4f89d146384598b10489565e87092a18a3e8d10bb065099314b70d61d4469ae1922dc588a71a621c5d85691a0d65e8cb15636cbf0b112e32c608ad192284468d118e11a27c729a65281f44b97e3846d8d12d432c698a717e1e45a897374d90a90b13747686e91a154418b30dd2943b46a84b16635c528ab15c32c2f90e15e3c8618af1663e87f0b11a63b87293a196328b70af1523946e86a9a632c850d524c294990e51062c44a8b714e1425d8a311a1ecb50790c2678ad0911ae1225986b94a1941f88513a2d45889911a28c5b8ad19e2bcbd0ed2fc6382ec2b0d32644688109924425cb10961fc3d8b314e1962f82f92a2dc438450b11aa32c7290a1422944297a2b41322848731cb909317a2bc388b91ae2b43a8a11962546385c9321723744c9626886b8d115a2ac6e85597e2844f8a912a32c6a9b23a4df)
(br 111
(br 116
(k 0 0 0x0)
(br 110
(k 7 20 0xd12dc568871162e46a87515e2845585b8d929c30cb50d9192528618d116a1bc698af0b221c2b88b11a294678c932c2e46585c98610c698ab0ea314578e516a3545b93e14a598cb22c338c50d230c2989b0cb1a24e86196a2e4558a50ae1662f86292a18a728a91aa2dcb1)
(k 10 40 0x1621b25c8d708b176648db0b930c2fc751462d42fc9d1c20e4639162d45384d0ea2c44e86892a34c3e8a115a35c498c305518e7684c8bf2ac1f4d909e334344558648ea1ae508c31da2d44e8ce172364418f21c25485c85c9962ec5593e11631c4f87515e19c1c88311e2d4408991522fc498d113a628668c336c430a624422c5d85d9522445a8db1622842842fcd11723b46d94e3642a4618d30e65582e4a715630c5f89519a15e3c8579a61a61d4e10d312629c590de1a65883c8bd18c6c86a1922845a8a70d63b4548d31b609922cab0c60ee708558d118a1646d8671422d4549621523c8cd1b22183348b0de3147098e15636c6c8559da314578619ae3849f3540866d86a9861ae5d8d31461844e8bf19606a688699562b4588e119a4d8618c71c2274768bb1ae34c4989118a26c5596e18a2b42b4c71862ec2b8710c50d72a4578c71865087d0c72fc23c6d8e117a30c32c870cb204384730fe26c5d89213e30cb10b117e2a45e87310228ccd09f34c2bc708cb1ca4286996e17e3645e86b89533436cd30d721c394750e12dc10e589da30cab0cb1c22a4648e51da3645d8c30c517634c6c8c3284b90db075314558e112630c6b9aa3681626895630c6584512616c2ac348ad186338e50a92fc194508db2bc132558d714e2045a8c50fe394730ab16a16a4a9c21b64685f8d91b63b4b70ee17e26c688ab0d730c324ed0bf2c45a8628c30e60a7284ab32c0d2618b7234344649c218631499274384688c3196428728af1923844d8cb1225d85b8ad18a2346d8a134c2542acd11da2c46d8710db1e436ccd0d112a284870a11a2708539a63642bcc535430c1ca589462bc418bb1c2364568d117e14630c950bd2442fc3c8d315e4685f8e12dc1e46994e5c84e8cb1063846c87313230c2785b17236c2ac6d8e108e314648d714230c670fe12a5d98e2f85186a9c224c6c8b115220c35cbb0d727c2d4c50c926c384cb0c913627c418b711a768709b616a6385e8688a7324268871da1c43e8b51ae27c36cb70e131c36cc52743544d92a06731ccd0810d52bcd30648af09c2ec651a620c34c870de27c3847d0aa3946b86596a16a4a8d90b51ae6285499a1626391e0d22c4548b71925f86c8cd16e35c384c717e17a35c5f94610a3f87096a2ec20cd50d534c2dce50d93b4ab0b11463543389119a254358a11da18e2a4579961aa6284193e2d4384c90c913e314bb0a334cb91ec32c2b8b113e3b4268590e220c2987f1463546c8bd0bd30c364274c335c5587d0ab1b6568b70c31621926d8ad2fc354950bd1521ec5f8570db3544c85793e2b4588a31a6628618bf09f3644187b0d632c314c915a3b4314a30c51623f86994e1aa729721b632c5c8b117a6682ac8719a1ae4e8c317226cc71a24b87086b97a2dc5685e9da1da2b4cd0cb1ae3b4711ca1766a870932142384658d5176648bf0cb1b2324a90bb19227c378e116e3b4b90cb1b239425cc907e2543a8bf0b6244708cd13a2a45b96213e2ac4a8570c92b4708cd1da2dc324bb0fa2a4728bf36ca50c317a1a63c8a714a2ec728ed086081314db046986394b118e17a5f8769560c536cad09135c122658ad1621fc5a89b10a27c578a318e36c699420f236c6282b1262f4578bf1ae2ecd507d1221625c8d518a28c4c8a51062b45585587d2fcd90b11b62fc27cd509b2dc5d8b90cb364e10810852c4768a317a2ac30ccb0912344b8c714a18a568d717e669661c21924d87912e1743088304d96e498ab06515a6c857976254458e517a3540be708c917a688708d123c2bc4d0a528c3447d0c92d424cc50ab30c192228e115615c5d88312628c2f88b1b230c5e9960e1136568c53342ec4c8db2cc384529a60be10e458951b22d4618c504317a658b716634c4f8cd2e4cf)))
(br 109
(k 9 36 0xd71660ec3186f0ed26c578cf0a5384628dd3345d87693a0d4548274e111e12c5f88d1da568e90af2ac19c9f12617c2a4cb0ed0a5384598cb0c21e4688c516219a5c8cf17a30c6e8a906e3a4a30ea15a32c3b8ab1d22bc679221da6a87689b1ae2443083f18a07c2a8951a23245f8dd1d230c971160853b4418ab1d21166e8769121da6a857972244648d712a2fc658c512630cc11321ae254568bd1aa2dc668c514a24c4d8c31ba384c7074916324558b31362642389319630c4b8c50ab0c12bc2382710635c4d89513a2a4498bd1862b4ed102354518dd1c22c4a10638af1ae314528638be748931423b4598b729c304678cd1ba3146a84784525c3145f0f629c314791561425d84797a17a2e46a8dd1d433c910ed24c618c71661d27085e88516617a5088b0fa12e618a914e374638ab18c2f4b70ed1d22dc5c95e344649a61a60a25587b08e32c298b91526cc3289d0b92343a49f0de0f4508930a7384678679921c2668c31a22fcd906b9523846783b8a32bc3847f0e120c2e47093225c5d82f46e8d2264528c6132598668e12dc334658d71c22ac650e11ba538538990f23845b8a91960fe4b8d918a3d8708a5182264408b71765885589914e2dcd50a91162dc588e10e1162174218c10fa3543b8912e45d8c51cc1b41b4b10ab3542187b13a18e6b8a50a10831c25c89315c0d25e8c71c42c4cf0852cc28c3c88b25c6e93615a2cc304d71ba294538bb0e23849f0831463143c8cd14a2ec578cf0708a6588a90a92dc25c4e8cf26423c3c88313a294588bb16e33c628e614a6c91a0ca1b23c8e119a1bc578a711631c528538c51364b88d30ce5)
(br 107
(k 9 28 0xd31c231c2ec708a119e27ce50509ca31c6e89515e3c8cd2b4158830b91a60e12e4508709627283d8431766284985f0e52e47086509e0e40d8a716a2544d8b310622c579da1da34ccd0d9244679462249f14a2b4348771762bc6787098626c4389717a0bd30c4d9ca19e3947f0af22c394b309f34c6884d8dd284668c930428c2c4c117a1a2568d309a0ec4389518a3245f84a87297234c6489317e30c689c2334558558af15a769321da3246085d9c234c6e8bd1b25b82ec5689b1c21824f889156728b31926a8728970ab2d4638b90ed3146184b9aa2dc2bce10e1374394a70b91ac31c9f0c51da28c638b515e398cf0a116a34c5c9761c22d87088d1ca6c831ced2542b422ccf1763945a89718634c6e9821c2304c90769a60ce6389514e1d4618cf0e6324608d91ba588cd32c1862ccd91962f4364b90a316c2f4730d925c4186c8b11ec14a6c8862d44a89d0ba2bc5689b0d90e213e4e87f19e294408ad12a1666884d9622e4c106f0af1422c4b514e1627685792a1164b85395a1424e98e196558518cb12e2d44a87915e14c5389b15a2747d17e0d922c6589b1562fc9904e9b22d45e8cb0e621c618771a22bc2e88d12a26c558bf2dc2c42e4c71da254518bf15e344608ad34ce9)
(br 105
(k 9 34 0xd5364364990ba1b21dc5395e18e3a85393e0a7364a50af33c2345294230433c568d114a1dc850d50d529c6690210a284b10269422c4638cd1aa13c2ecaf18a2dcbf0b519a33c5b8c518e3582fc850cf2bc508ab1621ec6293613e2e4528cd11e1d44089732ce91262cc6e83a8ad0cd24c5989f12a28c27ca91320cd354b10a61663f8588b306b2f4b71920fe11e568dd10e33427c811622344d8bf16a5d85d98636412a6a8cd15e1945f8a116a2a4618d919228c5994e12629c5886f17618c29ca508a2bc3d88f0bf15a5b8579661e4648a11ba679c22846107f25c598218be2ac4286514e1ba628b50c321c2943a98e15a1045f8319862c4428a710e2384393203632c5d0a30a50ec6e91a0d9142114e39d10466e41381f36a2c5c11961b85286e8763d8950368a51562d4538c306c57074836182659361866483a8c50fa2b4678a311a25c4a83c90a2ec3f84392629c314b307d2a46489b1862a85d8a518e26c4385d99618e2a8950ca15c618dd12c1265282a9962142d8b509729c638c310e2ec2b89518a398618e91ba3b82847b0ca1dc4388d162154234264ad0ae22c3b8c917e2c4d91861764984394615a304748a326c1d2284b117e16a4d87b15a658588ad1361e43d8a12544f0a516624ccd0a119a2944b8dd18a3646495e1962d4608c509f3743145d0c13342d4cf0a718e2d49b0cb1ba388508f213226c578d615e364950cd2cc2b4658e9294314668a518e589120ad364498cb132132458b30c2314588468b121c364950c1166668589861b2648de15a136508c1102264518319621126686b1922bc6197a768e5)
(br 103
(k 9 27 0x294a1106214344dd0fa1cc5785f9b21b23449d0af2d42fc509263346185793208f2946a8d92b42ec588d509a27c60893186438c90b7186364648b52cc1f4688a90c324c30ca318a1321342d8a91a24d85291e1a22d48709b15e5b86306492630c5693a659ca29c14a578b719615e428950c622c4986a8c515a32c4a8ab0cb29430c451321e45c98215e24c870ad23c1ccc905890a4187514223432c2ac659923043a8c31262345084a8ad2e4418609626c81b4c10b12dc548d919627c3a8c32ec688254a11162c46885d0be374628c9176234528631122fc5b89b2cce115a2a422ca10b33246e85697220c2cc9511e29c5585f96e6c84d0d91e42fc509ca1ca5289b18612a2b4c70c302790e2e44b86332cb5087152518208e11ca4f8568d90d93842e8731562dc3d8c92ec214508d91962643249f112354558568fa314518b5172609da1da26c658a11a2234628af1162c46a8bb19a5e8648ad10a1e43d8a50a20c23789f09b1ca4c8ed09919a3e8274e52342344d069136518568c91763f8668c915a23c468611ca114769121326183d84690a548468d505a14c3d87d1122745f8e514a3244d8dd17a508728850c331cb1083192688428b117a3b4578c930422ca70bb0e52743a8af1521ec4787d0be2c4348451722545389f32ce9)
(br 101
(k 9 28 0xb21a4910ae1d44687114216e498a90d53442846c94a28c598628b52f41b46c85d0923443889b18a284518c7194284991821662ac528cd0aa1b2344970d12bc2b83888119424cb518212e5e8608de2fcc30bd0ab2fc890a11a22d4628c30ae2a42e84e8ee112558508ab2fc344b31820c62ac8f0a518a5e992728dd17227c364668649221aa468539861b2418628d92545e89317e16629453976182364668d51ba2fc630bb0a51aa1eccd1c45c85f8d9224294668a70f63648f05799a264b71a221c509c20d93144d8bd1c2344448871861b2558bf14e25c2fc2749b05f334328510cd22c4489139430c6c88b0f62245e8bf08a29c628538c52443948f1c23985f8158ee2443d84511e1b41d88b14e3844b8c32a41b225ccd254334b90a92843344489d1b22a47089714e264274bf142578598dd0f63444e8bd14e23c5c96a19a2d46e8a91422e4688bf1c25d8668b708d15e5586517e29c5d8871c2284364b912e1521a4b531c2f46c84c98e374528e113e3a84788d13a1ac688a70ca2846e8bd08a2445d8b712a2e44d992748374d91522fc5e8c51921bc6889b12628c5d8c119a29c6a9621462ec638ad0d912a1d4e112e28420c5098210e588bd0e52dc3944b8d10e52ac5c84b9d22244f8b10d12fc176338961b22ec950e11b23294a18e364558e52d4284749361c23647486098e1ca3645b9321a22d86c97e18e4e86c96a1b25c95e0a5364508b918a1f4599aa30ced)
(k 10 32 0xc517a28c3a8b51062244c891152234538a114a05d982498b915a2344a82b0bb1825e8dd0c514e26ccd093264509c21ba4b85b8cd3241ba334488ad13a2244088d0cd264708a30fa324e514e254318bd142294d105e85c8e114e2643a92621464889142729aa16e2cc538a3106334d905e95a26c628b31aa374ab02b8b71a219c6687b2ec518d50c62745389712a264528a9156324508d91ba578314cd1ca384274851561ca538a51723446a8a10ab19a25c378651422d4d90cd0af3942f4b907618a2f85e9062942acd90cd34417a6691214e4886c8688d259859992384b70d91923846a8c116a1663187b0d92842849b0a71424f88f0461cc5e8d618a364538d115e1cc950529b25485a8d514a374354c907114a438728dd2b4374671221c2364b90d1192364570c11ba4a84d8bd0fa408648e51ba378729422a410e708c91aa2a46c95e0cd2bc6c8e51ba2a47096e192374688ab0b914a6c8e1122539761ca334568d51c22543d8871422a4558559b22bc990d91421f46a8c517a2a44796274807f13e5296e1f44d8b110a304628d50b72e42b86a95e254334bd0cd38425c669921ca538a13a41e8931dc1c2608dd14a2b42b4931621b25186e92a2345a8c50e9182668708970993244d86e8d913e28c708c53045281f48517a24ccd0a51ba4e8328a113a3a4708a30a224c890dd1c25588d09b19a324e52cc3b84285d0e624c2ec4d8478ca144518731663a43399a274538589a21d25489515a1823a45e8a90a220c4e8d10e63642f84515628c4b8ad224334c51ba0791822747485317a668439b220c4c8a915a254688c5324344598e91ba3948d0d914a6a96e214cd18a1ec458a90fa264598b509e2ac6e8a30650549166e87518a1123145199a17a3e899304136384e909e02c2384b10625c5591a29c508519ca364528548478c5334728d92dc3746c8a324c1b26692a1463046e8d9192234b90e11d2324728951ba364bb0c11b226c4988508327c558a512a2dc628dd3542ec708b91563246c9a2579da0af334648d50de19c1c2498bb192354418873043846a86510220c468630ce29c5c8c92c4354bd0a3344508a512e2743342f4c51aa3742f4d10672dc378578852645c8608ea284588a73a43242bce9176374688669c215e384b30a91464d86f1161f4568b11422aced0731aa2f45889906a0965988316e3146886e85b28c3b4bb0a12ac6088f36435417a6c8ed083354598c116a155b102b26c3748d0f6224374ab0d92bc2bca50af1423b4bb13a172304c90d91922bc748de1da29ccd0398a11926a85399a1666e86c96a2bc9302b15e3346098a0a73a4628ed1ba2c43a4bb0c1324304a917c16227c6a9121665b8b9085284548a318a2bc469c27297e0cd0be2f46c8b90951726086c83f8d9304b30c116e489c21aa508bf1162944b8a718a6e8d11c23542f44f07d1ba4b86e92a1546486c8c21b2588871422d45989115e26c2f44f9821a22e8830a52dc27cad1322fce90d92a417c2d4d51662bc5d8811421dc5c8ab3b416e4c8e90e128c3147093618c5d8428d62345386886296e324308911064e85c95a1463a4ab0568e9344a509716e668568e90b627c4d8791562fc3a4c91c22d45e8ed172334b307d1662f4528a915a15a688cd192609ca618162558dd1662b4608c517a23c2ccb71460fe3144697e1563745d9362bc374648bf2e42b468986728a91b225c5a85b85f9a217c4b88515e2a4388951ba15e448b50852b45e829c671ba6c8559362cc2b4264729562d45898218612e518dd11e2d4609727685c88d1563646a8ed0fe274548b718a1425a8a317e1b2668428509aa364c308d0d93347b04787132419cd919a2fc22c8516e18c3647b1762d42d8c51cc28448853992274668a90f62ac4a8c11b2579d2384c7))))))))))

set_option maxHeartbeats 0 in
theorem closed26 : ClosedState 27 238 (Nat.shiftLeft 1 26, Nat.shiftLeft 1 211) :=
(br 118
(k 10 34 0x5f87491a146688e71aa2f44784a88911e2042c89b18638cb50cb1ce2f4338d10d25685c8cb1a26b8658e92ac2e430ce71ae354b10d11c6264bb0b90b1176468b51ae5498e3842c46a8b919636c708d115e4b879106294628a11921d236c718b718e15a688639322a4518588ad1521c45b8a1146354689ce16e284890e91962a4518b5314314a70a313e3a8658db13e28c538811a233cbb09b0be1cc4389912e1a4678bd152134468a11d22d8688e31aa1766588313e29c32cc50e323428c9b17a31c448e92bc598578a315611c6a8d11ce25c538c719e3a4b90b710a2cc718e719e2f4c90c911a2ac2a49b1d21dc5a85918a2c4568d137420c628dd13a05f2bce916a2e4568559462cc648bd0ba2c4e13048715e1bc738c516e17c3688f0c3384214579b63243a4930db1264b8499621b64f8749a22e41b4a70b11523a45f8e11a2354a30b71d220c4689515e2a44386f1462d41925b8a71524b85f0952942bcb926c284648e90de0fc6a8e718636c5c84709e1b44a85b8e90da16c418ce2c4388f611e2945c8d52643a4688e112e6382bc971422d42885f0da2c4518c71d25d830cb71463a4384bd17e0f65085e90635428ce70b724c9d0c9142093284648250a61b4610670c45185b0ca31c4b89f17e234548c51761a4b30a117a112518bb1622942848d1321b62f45884714a29c4c8b32143445e93a15e5c84d9c215e1e45098a39cc10b10b32dc3a8991062843c9ae38ccd03085d8be1942485a87f2844b86396217a4a95a2fc458a715e1c4438224b10f63744b8951162cc578db0b538c5f94617a558718dd1662bcc503987f10a2545a94214c578ab1c62a4a507514225c718af10e2accb0cb0a70f62ccad0aa2142e8a317e1f4578791c631c2b4dd0ad2a4374870da2ac38cb10b136c9908f33415a204e717a284618470ee18c288af10e1c4558b132419e124ad0ea2cc648a10a11ce5d87393217a6d8cd0b315629c3a87f1b633c870ad19a324850ad374156438b312e28c4c8c71764698209222c5085a94a204518a719e2ec2c4970cf18e5484395618e294568f6314668538bb12e2d4638a3304e934c2b45d8a10dd2c43d8649661a63743e9320d24486988b1fc5e86987323c2b4749260ce5189f0b11425b84585f8f26a8e70339921e42cce912e2c44a8d11021dc6586b18e28c2c4bf0bf3547393613639c6e9521421126493a1ce2844f8a917a5a8468dd09732c2ecd30fe23c558a90d32546a8bd0d32cc688e729426c638b717a23c5d8b311a1c44e8e729c2c4658d519e2f4558a512a1cc5a8a116639cb90cb0ea2cc498a313612c398b511e284e103c9363443f8b916a254468a11ce2fc5d823c6717e27c5d966384cd3641ec354a91022cc5d8971a6152628cb0a918a334db0e31b64f88b0d52ac748338639c630c518ad166314668e92e42f45b8c318a2b44b88b13a34c368e91722ecc90b31562fc3b8b71521564e8bd07d324569b214e2cc6d879116314324af12a38c3245e8ad15e618528d72ec324274c31363343c8a51c6254628de0c92746296e13a6586d8bb1c65a8ab0cd364324b91d25087183e8bb0fe31c5e84b156334c30bd34c518d90bb0fa23ca50d325c548479361b26a85b8c332432c548e319231c519121563249f0a31b22f4508ab1aa38c448cd1925c86498a18628c6488918a36cb51d2589be1421425287b18e28c5b8ab09310e26c5b8bd18e588c30bd38430c709122cc24c618ad17a2846f9721ae548548b931416e7099a13a2c43e87111e1ac4f8790a121c408ad1322a45a9aa33c37c6586f8e631c2e8751322a4518e1166314448b919a608708a11aa32c4d8c114a19a4585794627c5b9a20bf284498511122744c8ad1522cc2aca51c217e5c87b14e2f4689b20d52ac27cdf18233c598c3324e5)
(br 116
(k 10 33 0x6e8cb1423445a86b8b522422c4b8ba1ec284458c22ac3b86b9921166a86895a31428c388631a22d456881192214bd0529a20822fc5299e3745a8b7172314648d527413a5e8a116e2e46e97614e156184518653146e89912e21c18ccf1762dc658c313e2245f8d71421b627c6188718a35c4a95a579d606e96636c6785697a15a4e8ab0d517a538b73ac25c6e89135a274598d51ce5c8324af0ae36c658991ce2fc6898a1ba5a83c90216c708a31762a82c4cf15630c6a8b70ce2ec508b512e384308e71ae2bc5195224c2a93e688bf1466b85096630c3187713a2ac548e30a33142f4930c525426cb10a71f439c971721c62f4af0e72ec3142bce317a15a5d8430de1122fc75172274528ab12e17a548b312a7086b8b321c35c718951662ec4689d3242bc234ad13e2fc318c51666d83ac6f0aa2b43c83b8fa2942f4c31761ae4b85e96224c184c90a52743ac6b89d19230c378821ae5c84d97e6786d8ab0972cc6b8bf14e2c41163f8af14e25c931866e98219e2bc738b71962ec39c5b8cb1422fc708519765e8648cb15e2ec5e8a10ae4985f8e716e5586598a0fe2d44488709b2dc5287b18228c4a8bb10a2b4d11c615e33c548e335426c314bf0bb17a3444d8bf15e284cb16a1124c83c8e72ac438d50c120c20cdd19e38c9f0cb18a304418b912a26c5b84a8b71361d425887106094568c112e498550a516e4e8bb192354678e32cccd0c115a2ec3f8b717211a214589161522bccd0bb17c378bf0b114e35c558cd16e3ac449a206d24c1a4af0aa1942e8cd1962fc5a8893142fc5b8ad1622a46892e06d0c24d88316e22c5f8bb0ee2c4cf0ab17e354db34c2f46e8db12628c3a8991621ba658c313615c448971aa1aa30c7d1422d42c4618a314e25c3c8931726b86b96612e4e82e8b513a2f42f49b09b2e45989709e24cb70338931225b8bb10a2844a8a90ea2b43d88d1aa274cd0cd0a52dc6b83d0f22d46086591a196628d693a28c5583c8a130c6a85a8cd18a6b46b8c3136598ad1b64f8e73642b47385398a0d6314b10ad284314508b91a64e85892e112558304e71a65f8718ab14e2fc750c31a64a84c8af0fe17c3888712e2a44a8d315a36cb50b93646685684e96a2fc278951b2334338a71861c6608eb2cc22c668670a1274568c31b609d21c619320b5224af14e1562b42d8bb1462bc538e615e75867972648738629561fc4a8668d222422cb11d634c334a1057849244668d30d25a8698e721c39c668c51a62ec538aa19a4b8bf06f19a5c8699b2658558c916a2c46986498624c2b47d09f1826c8469721a65f9ae08b29c6d87516225c3e89d08b24c2c4498bf0ea274a10d619a3acb30a92242bcc508930c5d8d93547098e15e2946489513e22c7586596a1962bc970af24c6c8a31421423244b89310e3ac458b515e15e6a8731b2318678ea2c41d65d8b32746e84c8eb16a5e8428ad0fa2945e89f1ba3aca70af1423747584f96a12a294870a529c1a41dc452f42446092616a4e8498751d64b822ce31f4710af1c632c6e95614a3545e8c11561a4328b312233c4e8b12fc344cd0cb0ab31c6c8b3162304528d119e3747586c8ab1463445a8bd17e3acc30cb25c2ac688af166668fe0de10a4c97215a182718bd16a19c4387514e24c4e8b119e3ac6e8b92a4196718cf14e28c758678af25c2d4d91623741862d8cd2cc508719720791f45397e4d8718811b232c578eb1ba13e10a5f8ea1c4264a70a71343acbd0811323184296214e648d11726285f83346917e658990b92f44a8cf1520be588c318e18a31ce30bd0fe244548b11b231c398750e24985494e0cd24c6c9661ba5d85a87517a29c758ab1524586e8cb18e3345390e0cd26c4f8e317e3c8d12dce5)
(br 114
(br 111
(k 8 21 0x17e32c6d8658d5156508970cb17a2544d8852044f86b95a17e5b85d98a0f62acc30618ab13a2944d89532c438b117a2dc708d51ae548738e11422ec6289118621c568b32e46e86199e1aa1aa224a11222e46e8d714e32cd13445087917e1ec6184190a244588618ee2d422493152294344cf0cf3741a4678931023748f0bb18a2743c8b51861249f0d129c24cd5324b91862f4498630d72245f85f93a1ba2f88f0bd28c5388b1661962e46e94a196354950a917a5b86e8ee1764f85e95a2c4e3)
(br 112
(k 8 30 0x35cad1b63646185b07e1c46485d1260844b89513617c3a85d8d709d30c3d89b1622bc598db28c5f820485314124478ca3ac2bc5f8d7136294448eb28430c9108f13e2cc648bf16a18c4e89b126284bd0af33428c5d8d717e214548b114a136558bd04913e5685692e3ac628cd304334738eb1ae24c6d8b329c30c304971a2224528248a12b45885787d12a324b90c536c36c8f0e71b64e8cd1d64c85f8a717a2e4498eb3542bc668bf14e17e508a91aa1aa2bc6d8eb27c7383e86a93e264538af19a4986a91e1262a4bd0bf186598669622ecb7)
(k 10 32 0x334cb14a19e608739b61964b85f93e146304650599822ec3e8bf132308558a3274418b90638ab146248850be334ad0cb19236c608991c65a8eb2cc528ad15e204678bf14632c3246b0611ec5d8eb3045889911e2ec168b317a2944f8ad0b136c7594e102304dd0e30953242c4dd07e13e4c8bd11e1346b8cf16c1f44f8ad05f36c6e8ab1d633c268691124b82786590a35c6e80d12e2fc308eb19e48824cc11962ec589420cb324558dd0ba28c5d8b31d63348b0569963ac5d8db3541963c89315a264478bd19e2546a87d36425c569720b922c324e317628432c8110e29432c830ad2cc17cc10c137439cbd0d52c42ec6c97e1b24f8eb1861963ac6c89f1662c46e8ad11e1ec491b65a8aa0c12cc1ece314a2fc0ca5a8e732c3ac679161824482fccb2742cca3162162668518db1d62c4668d91c62fc428891965e8648c119c6a8324cb18210e5189317a2ec588294a138c284af13237439c6b0dd14a6d8268cb182598528e717a6c86a86b17e2f46e93e5386589d19a14a608cf1b225c4f8a31d66186a8cb1c633c4a8db1b2374428eb23c1662c4a31823545f8791b25c8c61aa126658e31822cc758d71b633435c6c8e314a174658bb0d72243049f0d51ce6d8518d61ae598eb29c6785a8d516236c9507d0c928c7597216a2fc668eb2742bc738bf1960f427c791761824b86596a33432c9d19e3acc30bf1ae38c3e89f14a0e46d87319e3ac4e9ba15e294518d71b63647586596a192638cd1ce1ae5c8b10d71c623c5a8eb18e204dd1aa4c8e218222c678c71662fc304ab08b1823286e8bf204126608f21ae4382f92e27435cb10c119e568558db39c35c739960e318e5c8bd15a18e578cb13a2fc5287b16239c6c9420ab3546589315a21c5c8dd1ce36cb50c71aa2944c8bf0d639c39ccb07b35c438e60ab1f45c8e3162668658c11c62ac418bf1aa29438ccd1661b64f8399b25383048517a0f4348d915e1ae518e717e1ac2f4cb0cb2742fc7b0e32d4668658bd166569863ac7f05087d1ae6a8dd0c239c2e4c71861aa6786186b8c72f46a8b91622fc558cf1ba6086b8bf11e2bc7199a1aa18e5e8c30632d42f89d1b22fc5788f11633c739960e32ac7394e3ac9b0b314e15a678609921925084f8bd172718608a50f62f45c89d11e308668e71c64c8679221b2578539aa17a4d8408b31563244a8e31362bc528d509b33c5e9960ab1fc568870ba0a4518910ee2bc3e89b1723645e89f19e618528b318620c2c8410ba3246c89517226c6a8b11c62f44f8dd0f22846d96a35c7595217239c6684c98626c30c5e97e1ce498669621425486d9762ac2845586c8a12e45e8a914e1ac668b510e2bc638bb354114cf04996619a5c8a9132274678c717a2845789f3741944a85a8912846d8a919a2f4618b31ce31c5d89932c7585c8b510613a5f87f0db23c5389f1322cc5e871162374758c738cb709b1b61526584a8cb06538c1e86f1b625c3c8b1116558c70e71ba538718cb14e2446c88b1b62fc7394213632cbd0e7156264ad0b5224578bb04792e2544089d156374718830f22c4c914616e36c31ca317639c5a8a9182364b90631322e4448e333432c38c8112e2ec3c84f96e2443d8d91123242fca30cb2b46d8269722f4c31d66285b85d9862641e4cd0ee19e658a709308f2cc31c5996e22c3d89b0f2304e70cb1822b45c8c31ae22c5d8951f432ca50af12632cd508128c7585b8a714a2bc24cd71b23345d8eb2842dc5c8991b226c5a8c71423ac3b89d1221f42ccc115a294678953741f46789d16a2c439c8114a1a41ac9f0a322c4a857972314488dd324d1)))
(br 112
(k 10 27 0x32c951b6344518c912227c344b106724c1e4678bf1465985095a0ce5e85c8b30f224c518ab1621666a93a6f8990df0a52cc6b8c317e12a568619261266a8dd0a732c2dc5f8dd2f42944999e698528699aa2ac6e8ad0d32f433c990bd18634c4c8cf2742f46f9721c6518c93ac2145b8dd0922ac4e8bd172648b708e354438b114e2e45689b0812cc1e4a31226f86585b9a633c558b915a324eb0d319e2dc4f8db1ba344970b707932c538e31623746d8a31a21847f0dd1cc37ce71ae548658568d31b6678d711e16e7186593e19e6885697e1a636c911262646184f9d61c6518678eb2e417e6f8d31b62744f97a13620c518a516e35c3f8e30b6184298dd122264758c317e3c8569ce578758689be34c354738dd166438698be1d65c8588952dc4b86f97e1a23f8c91ae36cb50408b914e35c478912b44f86586b9be2b4490d717c718a30df2dc2bc25ccb16e2e4648a31ae528718b72d40d7224df21433ce71ba5d8254428a30ca2c4598c93ac3ac8d0ba2746a8bd1a227c498bf1b632c4c98a0b135c738ad0e72744687d0b137424cb909f2fc32cb30b12ac2ccb50931ba204af075166374248b71ce5e82e84f9062543c8579462cc254930bf2c46e85b8e72e41ba2dcbb18c4d85b9d6628628931222e4568d31aa2cc2c4bf1522344d85193a10a2f45692a18ce30bb13e30c1c4950de2743c8ab0c624c648d315a38c2ac5d962678df30429c5686f9422c42b4cf1ba15a2bc65830c97284358710fa2245e8b710e6d8508df15a32c6a8a723c2dc1b43199e4d83c8933145f8558c513a14e6786795a19e5482b4671a419c870c134c354a50ad36c36c8f08f1d62ac6a91a1b66e92a2ec2bc2f8ab1122fc2d4df3447199a1a630c568df0ab19e20c498a916211c6199a0cd2ac618b11a61b8618d319e2b8508751b626cb90cd2f45d8234751421ec4189931425cb51820920923c8eb1361cc2ece31562845a8c31b637c9f0b33242f4648cd0e63ac37c931062441249f12a18a5083f16226c718d329c3244f89711e30c3e8ab1aa304a309f11e224718cf17625c4c8588b50fa528519261425c9ae39cd9)
(br 110
(k 9 31 0x18a2946489109628c4f8e70e72b431ca10e725c28c5993a1a65c8a70c319e31c6286b96e1862849f0c514232c3e9920872dc4a8ad12223c5c87134432c5c9666f831ca32f426c5c8b313238c2a88b1b62f42dcd318e35ca90910f22b45486519225c4589f18a29c4a86782c9961cc2585c94e19438c9f15a30c499be2fc6d8e709131c5e8992bc156354e316e27c688ad17e3143688b13218a698970bf31c38cbd0c515a32c5d06a9be438db2d41961a2648c307f3145389537c5a8d51462a45f8db0ca20c4989917a588548a30e731c4b8d5162264598db0e72fc578b71ae30c648d311a26c4a8c51be6096219c6b8b712e1bc36cc904a1b66085994e1262cc6d87a2e42c4b50d115229c510db21c37c8f0cb10c304a315e0ea3449d0c33140f2598c711e2e4548c904a0466089d1b63148d09f26427c6594a34c37c658a525437ccf17e38ccd06f8e30f6628a10e32b437c7195620c618558c31ae38cb10ab32429c6b8c72a42a4cf0c31f41864e8d125c38ca30c919a35c718ab126458588a52e438cbd08b18a2144b89b2fc69827c6899628c5f83910613c4b8d718e33c6493215a5a8c11ce6c85e8b116a1544286117237c4d84f8db31c2945e86d8d6578639aa0b3214214a51aa2bc8f0bd2a4186598b110e36c5589b1522e4578d32742f44e8a3162334650b11a24b86696e1061be488cd1622acc50c31622d44a8bd172314508a914a274d906710e274358b11be1542c4a511e14a598359722a46286a8871be2cc4089d1b22c44f87b1a22a49512e09921c548b312a638518c136c5b8658d93347f04f96628c4189917231c548cd0f63645585297e3445b8db29ceb)
(br 108
(k 9 32 0x758b715a0a72fc4d87b13e33cdf17617e718718db17e628629420688566f8eb196284d70e324c66916184618eb2dc6788f1962fc558b912a31c1d84a9b63445685697a184548930da14a2dc688539b6254588bf0bf2b435cbd0b71865c84a8c333cdf0a10bd35c5f8db38c670b313638c38c930bd2b42c4718fa1c66d8c30c53ac214718eb1363445b8bb1025284d8339c630c218eb0fa2fc610d71d64c86687198e348668e31ae24c6d8c31d6238638932e411a6399e1c6418aa1ae0de2fc5c8651422acdf1863ac679220cb22c678459be3345085517e30c498db17a1842c8411c66a835cc514e1ae36c268c737c35c7b0fa11629c5096e1be368b108b0e335c498eb1b631c430b708118e6f8eb15431c950cd26438cbb0ad26c3ac5b8b118e5584b98617e37c6b8c31762dccb16633c6a9920f438c628d50c636c638c30962e42dc6884499232c4a8c7095204294770b33142ac6298615a468689721726a8718a50fa31c53877192354b137c1424f8c5162234528950fa18c5c8db1561d4688ad3ac35c4f8e32ec3146d8c31763ac4f8d11022e44b8d518e5f8718d71d62fc639320cb3ac6499e1aa35c6d8930661566f85894e1cc3146a9662246789515a31c8f1e42945f96a1961d633c5096e25c1e4d511a2a45584f0d63241bcc50aa2b44a8a51b63445c8bd14617216e36c3a97e204528b30a52f44f852956254324a10bf35432c5c8a30d61ec6a986122284c537c196618b919236c4186f1320c43584f18a2545e8d119e24c5499a16e3246a8a118a344e305b9d632c648cf0aa2b4718bd29c16e7185714620c5589f12a25c688b919e36cb52742fc568c718a2ec5287712a29c658891ae33c4f8c31722ac6f9821ae29c638d517e12c5c8c312e2f4568cf1b6698e7)
(br 106
(k 9 31 0x10e15e5d85d0d32d43c8a919e3142ec550cb0fe3e89d17a2842e45e88d1a606e1fc5e94229c358c913a2d4628cf304e30d315e4789f1ae2fc4b8b12bce32e4628d10952ac2bc8706215c2d87716a1924f8db14a1fc324a70fa19238c6b89724c2d491112184314718a71b62ac458b92841b633c5c8f2274698c52cc2ccb108b2fc2fc344af1762442bcd30d61fcbd37c34c5d8a50b937c2ec438df2a41e45c93228435cab0df1762e4498992c4358bf0bb27c2a4c90991121e4548830fa24c5c88117a3246986f304e70cb136174358ab1162fc398971222743b88712a30c2886513e2c4688a11ae2d45d8db1c6568738d30589a66f89d0b132c35c9914a0f25a87395a1426d8af1c66684e8b119a13c678c331c1122a4b30a1152588608fe1d435c810ae1dc3483e97a1ae37c830d723c2cc9918e1ae1f4bb0830f231c9114a16222c6392e1ce578d30489962f4588df25419a599862ac27c34cb11522f45d85d8fe18e5a8a511e568318a91662c435c9b122224508568d312a35c8b0890c62cc77186628628c70da2f4668951862a47b0a916616622ccb1a6314578bd0cd264334ab0451a64194e176132578c310223c2aca714a22c598c1344eb)
(br 104
(k 9 27 0x2dc678c70f628c4385518a1d4648d70c516a698a113230c2d4ab0c527ce317e1c6588a919a14231c2f4a708b2741fccb06d18a2fc4389d26c24431c691a64986496a18e3186b8932b45484a9c618e24c6288728c32c449b61722bc508d70db1426991e18e122718db27c27c658811ae104188cd10e2543f8a318e23c468e31f42fc648b516e19c6284793634c2d46315216a719620cd0e65e8511962bc22c930d72a41cc3a93a17a3345f8631523284995a14e4f84f8cb1fc24cc70a119624c638fa18e518568cd17215a7196a55829c5595e184478b91761fc4399e6f86986996e27c668c319635c3b8bf19e2a4a51be4a8bf1b61be4f84b0df2443f8650df2844786994e2345486f97217a254bb0c9314298b3186294164648cf0cf2fc254df0b336c3988f10e14a6188d0bd29c29cb90bf27c508ab16a518638af13e04a4a8650c936c4786494a12c294870a51fc548d31862ec2ec8d2b429ccd0790d32f47188d0ea2a46286d1662fc6f8a13042bc15cbd19a2844389b1161e4548518ee324468c715a23c993ac154698cd11a2e4528851161ec488a10cf1a61fc5f8a708b2344d8b91520fc2a86b14231c6694609f31c668d31b62fcb70eb2643ac5a8791522cc408930f62846993a0a314a758b71a627c2f8a719a2a4af09315e334d70730a728c5283b19634c1cc5f1522e4264630a724c6b982314e7)
(br 102
(k 8 29 0xbd1ae2c4558bb0ce132508890a127c1825399217a5c86b98a2441449b19e0d7304508ab1623244d95a13632c6b0cb1a625c4f91e699825385913a156588bb03e2f42a4b90ce26c3986f15a244648cf0ba2f8548a71ec324508c517617c548549961ec5798e738db1662fc528950cb17233c628478d32c41a6658cf1925e8478d32242e4830249b62dc518a717a33cb30b91a65f8649ae2a42e4738a71921ce5684992a1ce508548c31b6254529962fc6b8c71e4df09b1ce1825e89f17636c2f4b303798239c891861b62fc6311e17e2cc430a31825086087932c2c45998a1122c46d8310891b64a8bb0db1745285891e13e558c90db2cc39c7b0953145505b97e17e5989917233c3d89518a36c9d0db2b42cc438d7112294558b70f61b44a8db11e15456861132314678fe758e3)
(br 100
(k 9 38 0x9b09b2b4538a111e1a41bca30822fc618cf31c3c87d0c716e2fc508c310a1d4539822ac33cd30d3294274568a510a4f9c631418627c4b87332c408a922c4b8790ea104d4849066114618bb0da08a4f89d0af204268409622d4204b709b18c1c46b0972a426c618be6285294e12630c8d0538bb0d61ec5a86d0e2284398831864f8fa0a53144e8892b41964b85d94a2143988910614e13a3595a11e4085298a6d84e8bb11e29c628d717a5f84d83a8770be6584d90215e358b51261ec108569462dc5d99e0af3145e8cf15a21c2e8a116e30c5a97213e2f4508d718613c338931362dcc737c14622ce31a635c6392a26411a6284085936c638651c62c44a82e4df1a62d42dc9517e264254c5136428608da2ec314718bf16a5e85b8d718a5482ecbd16e37c6b8af32c1be578549b635c6592e7586b8db0ea29c3d8931422e4618ad19e598718a90d309b2b41f8651222142a88b1c630c5a8bf0e217c5b98e27c4c8638cb36c36c718f20ea36c4189712227c5c95e0b528c4b8c733c2a4639621c61d619e6995a2d4388650b52dc22c9f1325e83acad17a1944f86d0fa33c4884d95e2e4658991ac34c658ad1121ec5f8bd13e2dca708b24c17c31c4497a1424f8c315e2fcc10ad314e7)
(br 98
(k 8 31 0x1c62fcd313632c5b8b90e335c264bb0c727c618971222bc2a46585e97233c448af1ae2dc2ccdb0b919e35c3b8db29414a678c325c284698cb26c2dc6793e1b65f85083d98632c2b8b51a62e4639626f8719561b62e8790e20a42d87519e35c9317a2fc4f89b16214c468e30b31522c45f8db076638718fe284274bb0ad2ac2eca509d2e42ec4f8b1156608408b11562845d8b90f2304970ab2bc25c558a92642cc284b11b635c5e8bf0b62ec528ab112234579867387394e1ae2145d8e316a23c298b31862f4558558bd0bd38c2c86316630ca30d70e21948d0e318e2a46195a0a537c9705c9462cc4a8ad106588a70679ae39c558b330438c538bb1ae5b8578cf1c61442a8b318e29c608d734ceb)
(k 10 41 0x2241865e93a0a925438cbf32c3b89316629c4d89f37c2f45b12e1be5186f95e09b2f4518b712a1bc4b8ab31c5d837cb934c2244a99e1421be1be558951021744d8a70fa28c5b9c61722d86f90e32c298c311e25c3a89f19e6b82cc1be489c631c408a11521dc6187d0f60a42e86997629c6789b13e5e8cb2b417e2ac4789b1022ec508a90a135c3a89f1866f8af08e17e698c719e3281be2845f8c738c35ca913615e618810a1194224d314e2e4bd12e1f437ccf0b60c42989e17e0932f43888d146224659862b44b8c719e35c4f8d316e5a834ce30b532c6789713e2bc5d8718a315a6b8c32943c8658618469c62ac15a7185f2446385310624c38c611761f4bd0bd2cc21cd30b91943c8a31521a4528a716e33c6b89713e26cb10df17638c37ca118e23c298cb0df1a65186f95613a31c5481d0823f8d70449a630c4e8cb2b42b4790ad1be5285685698e3e82ec3686b14e21cbd11233c7189119631c3c8d712e2782f4df2c42cc6396e1a65786f97e18e2b4578970961c42c86711e2dc5e8bb1422fc528df16233c5c85895228c112598911c61745d8bd16e6985e9ae5a8678369a638c638569521c6588d71964286f88b03b1526985e8ad19e2c463871094578698da1863c8478fa15a428ab0ad24c34cb717e32c4b8d71d42d45493e73816e5e85b9762145387d1561c43c8911162bc4f89312e294568b139c29cc71be6d82442986110a4581505e0844787716626c3e8711022dc4e89313e1745198e36c738a138c38c5684b1b60f44b8cb18e2dcd30d31d42ec7914e1ce23c1485f0ea25c3c8630ee22c538b31b6528739520a934cc30cb15a28c2f89714a22c3c8db35c39cab12a2bc678b126433c3389d1c636c2fc568cb0cb38c39c8b14a29c678598e319e4a8599ae1ce33c9b0cb34c21c618cf04225c6d8851ce4c96219e2d42688714a2dc6d86d95a1622c8860b5186678b31c636c528a715e418428a703e26c6987f0ba23c4c8b715a2bc738f619637c5688d16e31c448af12230c9f06b99e36c710d71ce51832c5a89512e2cc4f84a9be28c538c71a635c5f96216a30c318591b61f87395a15a2fc6987f1ec3888916e2bc610cb16a28c6f82111a38c224638d333c34c990d3294388738fe1c6618af16e3484295607932c4e8c32ec18639c6f8d31c60c64f87b1ae2d4b10b51ce1c43f8991a62c8770d316c2c453067166468910cb15a458830b128c578b71565085a839c7913a2544b8d70a21ac638b71422b4cb12234ca90e30e22842447383704a1b4408a137c38cc71522cc2cc5f9a615a4d86f8e32744f85982a8589161ace315234ccb0c71be32c850e31b633caf0ad18e34c738bb13a2bc32ca7264bd09515e2b42f4e71b61cc5185498638c32c718cf15e638658a31c437ca706714e254ab0cb0d339c538ab19e4c8658e725c36c618c71c632c4a96e1ce37c678af224254518db2d439c11ccf18e4d85887f1a61c45b85b9c631cd72e4eb05085d88935c5389313a1e45889f18e2fc24c22c870c62ac4c86b0ae0f41946d0992ec5285596a2fc3e873186659ce1a65c88d16626c4a8cf09316a1a4598bd10e2645b88d11636c36cbf13a1322b45e8c316e1c46d98e18e4d86196204739ca709b28c2d424ce718e2ecd30a316a34c54871186679c61ae264528b10e713e658d30d72a45989b15638c2fc6b89f16a294388ab1b618c518d311a2e4cf0db07335c5389f16a2cc4e8e31ce5b8678db2f42c471883166619d637cc1))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2.result
