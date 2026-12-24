import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H1.R1.H1`: the innermost unequal reflection pair
is p in [2, 21]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H1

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
    ClosedState 2 238 (Nat.shiftLeft 1 1, Nat.shiftLeft 1 236) ∧
    ClosedState 3 238 (Nat.shiftLeft 1 2, Nat.shiftLeft 1 235) ∧
    ClosedState 4 238 (Nat.shiftLeft 1 3, Nat.shiftLeft 1 234) ∧
    ClosedState 5 238 (Nat.shiftLeft 1 4, Nat.shiftLeft 1 233) ∧
    ClosedState 6 238 (Nat.shiftLeft 1 5, Nat.shiftLeft 1 232) ∧
    ClosedState 7 238 (Nat.shiftLeft 1 6, Nat.shiftLeft 1 231) ∧
    ClosedState 8 238 (Nat.shiftLeft 1 7, Nat.shiftLeft 1 230) ∧
    ClosedState 9 238 (Nat.shiftLeft 1 8, Nat.shiftLeft 1 229) ∧
    ClosedState 10 238 (Nat.shiftLeft 1 9, Nat.shiftLeft 1 228) ∧
    ClosedState 11 238 (Nat.shiftLeft 1 10, Nat.shiftLeft 1 227) ∧
    ClosedState 12 238 (Nat.shiftLeft 1 11, Nat.shiftLeft 1 226) ∧
    ClosedState 13 238 (Nat.shiftLeft 1 12, Nat.shiftLeft 1 225) ∧
    ClosedState 14 238 (Nat.shiftLeft 1 13, Nat.shiftLeft 1 224) ∧
    ClosedState 15 238 (Nat.shiftLeft 1 14, Nat.shiftLeft 1 223) ∧
    ClosedState 16 238 (Nat.shiftLeft 1 15, Nat.shiftLeft 1 222) ∧
    ClosedState 17 238 (Nat.shiftLeft 1 16, Nat.shiftLeft 1 221) ∧
    ClosedState 18 238 (Nat.shiftLeft 1 17, Nat.shiftLeft 1 220) ∧
    ClosedState 19 238 (Nat.shiftLeft 1 18, Nat.shiftLeft 1 219) ∧
    ClosedState 20 238 (Nat.shiftLeft 1 19, Nat.shiftLeft 1 218) ∧
    ClosedState 21 238 (Nat.shiftLeft 1 20, Nat.shiftLeft 1 217) :=
  ⟨(br 117
(br 115
(k 8 23 0x2c4df1ac31cc91a633c3146389512e2344595e0d627cd50bd1aa518b70d52ec3546d8cf16e2ec499561aa304518871762dc699ae0bb2f44f8b915a2c42c4af1262946986f99e1ae2f4a30db32437c5898e4182b4b118a10233c5d8a90f62dca114625c559861b61aa334bb0da2046485d97a2a46893219e2d44f8b913221c368db058916618b70691a66386d9920c7314a90b515a2dc9319a47822c9d12a27c23c4995225c334bb1462dc639960c524c3c8d319630c33c890c50b127c870d7162548df16e19a5d8a31b616e294b908317228c528bb1522546d97a538658cd08919e628c90b127c5a87b16e28c6d8578c531c31cbb17215a36c678a713e2ec558991aa5e8d126c08a2486895e24c1f8ab1be13c548588a31be4585f06f0be5086990a30c354c918e1163246a9960be4f86d89316222c8f16e598688a717a33c518688f22cc2a4688bd0f24e86598e0fe274ad1862ecbf)
(br 109
(k 8 25 0x4a8648be3b4254bf06b1da2fca50af17e37c678ed1463f8678bf1da4f8990a51163348f0851d237c568991da2ac3c9361262bc5e87b0a51ac648831be0af17e5e8c90d64a89f0992142946f9363b45d8ce0952fc768a51be30c478572cc26c3047d15220c6989114630c6f8ed21c2fc2fcad1661a26e86f98633c30ccd1da4b8364bd1062a46e89f12623c588cf1be344344a30bd2ac5982497634c5c8ed186274a70c114a1365c81a49d3642e4ad1023b43b4cd0cd1da5d82f9665b82a4bd0a73a4618df0af23c2f4990df2145b98e0ae234334518e9182328578cd1044f8bf13618244897126324d7)
(br 107
(k 8 21 0xad0a51262e4d91622d438cc513a1c62d4cf0b129c24c5b85b98225c668a11d22d4698e31323548b09907918cbb0c514e33cab0b70a1314748cf0cf1c62c49312e18a38cab1a63042dc2d4cf21431458897132304a70cf32c16e3c899156314448a713a37cbb2041be5d83f98a3245f8c114e0b92bc498bb0872fc5689d2c422c4e9b21b2304328b117e6792a12a0ea2e46c96e25c4587d15a37c32c6c8c12342c49b0af2ac26cbf0b7354364b527c30432cd51263243644e96e132588e31a62ec1f44f8cb1aa2ec8702b126529663b4162508931a632c34c9512e1a62b43787d0aa314af0df2947684f8c515a2fc7191615e32c850a12ecc7)
(br 105
(k 7 19 0x374930ad0ad32cc70c7294478438569966a8659720479aa4994e32427c5390a15a3544291a15a254374b3172186588571261ec4f8d10b13244d8e32bc1d2638ad1461fc538c91c65b87185296229c4a8dd2fc3146e89915214a6383799207525c790a927c1d4d10af2c412e658d51a2314528e11364985697e5e8ed0bf0bf1c63b4469461527488f1722dccf)
(br 103
(k 8 20 0x12a2c4528750ce1c238c618730fe6686093221c4b8830b912a2f46289b18621c3f8a537c20c4f91e1725d825c4197a2c453816897314668c315617a528931b22ec769460c52c4468e11723b4528a91a2304a109b1c619a538a31423b4478bb2dc28c5388f1761d4588b90ed26c1c64a8ed25c2c4b516e6585a8b709f304274a909d19a268428cb25432c6309515230cb113618216a254b72242d48f1760b532c830f23442645497a19a3045a8d118623ca314a5f85b8d114e17e5285391a23c2f49b087184448418610ce2dc9d18610e11c4d9621624a86095e31ce9)
(br 95
(k 8 27 0x13a18232c5089d19a1962f4df0d92ac4d90e10e1966f8cd1c23a84a8b11b2274448450d623c508de0ce688e90c112a1566f8cd1363d8438a91321f42648911e3344d8751d212a688ae0d119c2c4873740d4708e9142166448d921421c548850de3844a93e0df15a338a90f621cc30689422f4578c12941ba338e114a30c688df09f1942244710a518ed0cb186364668e31be2b4294d11c23b4b50dd0d91ac718a517626c748d11da1fc970cb15227c718831b21526e8769122d44b8a518628c2f4d10a53a4a70d919637c668dd1d2294508ed04f9b230c748df1da38c9d0ed1964596e16208921c76996384688569922045283d8c938c1526593e3a4c7)
(br 101
(k 8 21 0xbb37c5985f15a13e26c6f97a10e3782b42392a1ec22cdf1fc6185e96a0ea4784a99a0d9374af0ad09f3645e8811622ec2f4b53541866a95215e1726f9c60ea3345789b1c624c708598e31524f84a8e213e448589aa1623347b0cd30c384bb1d25382049d1121126a8068bb2b4648708d50de22c5392a2845c8990791662645c88f13a548e316a1ecb707f1b2254364ad1761665b8af14e15e6f89911e38c5a8cd25c2cc5788311e26c498591d21163485793217a2ec748b52e4548e31c2638ed)
(br 99
(k 7 20 0x17a568e310e1d4688ab1ba1a24a8ed1c2458911922dc1ba508871763844d87b14e214264bd0a117a15a4687310a418768d11c24a8c9089192498688bd15a4f85d9721063b4b119c22c3389712a21c354933a409f12cd51ba1325e88d14e38c5c8951da384af)
(br 97
(k 7 18 0xd50d92dc6e8589be1aa5d8e30991625480e95e0813647194e09329c5786f1462944588111a15e3f8e31526886a8a721c3342588316a284488df10e3a4578588a70fe2bc8d112384b30d510e1ba538e91a23842bcad17238c9f0df0a73145788d1ba2cc668d10fe4b8ed)
(br 93
(k 7 19 0x3549f1be38c27c791423346e86283a9aa3746691e07914a26c7097a3344494e1b22ac488931922644a8cd1be1cc468dd152284b70e91ba364648d116638caf0d516e16e668890d5126568dd27411a6c8ad19227c668d11ba0a71026c8e11923444c8cd2f4344448ad24c344a11c64b8ed)
(br 91
(k 7 18 0x1421c2568b91d22546688f0931d22e4579921c22749f08f23424c9b14a2643846a8b91d21fc5289929c3146484d9aa28c4c9b21263546f8dd152264528c90e9364468a12cc768648ed0ed28c568a51722345789912227ce3)
(k 8 21 0x8f0d50d5304748b5132364a705311a2b44d8d137429c4a9022a4719562247681aa6287494e38c689561c63444088b26c2a8a11061fc7692e05397a20c29cdd11e244408a9172304668c91c63b4ab0374752f42d8931522145a9a22249f0ab10e10e3a4bd1923141563c8459262c44f8e312e3b44d94618a354a137c20c284dd1da1064388908717a384688e30931c22647194e3b4670bd0cd13a6a8b204a9aa3392e37c28c6e8629aa37c6889617a3845a8cd1c6344768dd1be4f8254669aa37c4c9560dd1a44f8c112a2244e8b1102264468a13a41d26692211e3344b8ed324b305e8953042f4c50c61325984a9721ba4f87095a23c2f44f9be11a29c4e860966314479aa38c27c258911062844789905d354d11b21b23746089518a5584481f9a227c608248c50bd3a4850ea1665288716223c6c9923b4af))))))))))))
(br 115
(br 111
(k 8 23 0x698891ca2a4588248b714228c429761a64d85d8ad1ca384588e922c4e86992627c6e86a9b617225c124bb09b34c458a31563a43d99e14e2e47499a0e12cc5c89d1363a46d88f0e522cbf09717e176598b915e27c458b119a3a4c50b90c515a3344a9622bc4b85c8b61ec3e85e9561ca698a31d2166254a11261622f4bb0a11662e44a8cd1465484d97e1666d9860e517c6288712a28c4585499a0a26d88d05f1ba5883c9063840be4e9721162e4549121525f8bb0b11163849f1a6102529960ce0bd22461962274498e91c22fcc7)
(br 105
(k 8 24 0x6d16e25c3f8950a5344324c70658a309a2644a9c63443b49f30427cab08319622474895132344558d72a431c718ed2bc2a432c6896a16e6689b0d12ac1dc71982498648ed30c224468ed1925984487f2e426c2846489112e304ed0ed2cc31ca51562e4ad09b3543441f4368771123b4c10cd2e44b87695a3540a51f4c110e27c1988f1da2d8648a915a134cb0cd22c2a42f966166558af0c91aa2e49b29c3042847f09f1844089b0c928c6a86689f19228c8f0a32cc304a90ad15228c5b9162e45588d05f1722ccd12f4334718ed14a2243786097a1aa468668e31da578398e327c558970a92ccbb0cd19238c30c748cd2844285c9121425a828c810963a424c9b15e0c23d8b919a5687493e2accf0d516e17a4c8ed10e34464828cbd13221c5d88d2e43549113e192578518b729c2dc850a32a4558c71266d8e5)
(br 99
(k 8 23 0xb510e1024d8ab12a284334c31b62bc36cdd12e1862d44b992568e113e2ec428498409a21a24d8ab17630c7186e9b63b47089728c38c4482a8e315e648408a130c458229761ec2ccd10a32ac2c4db1c25b830c718db2b41f4bb13e3245589314a344588e110a2bca90bd1da24c588c912a344708628ad0af11624c830b5274428911427184a8a11c6374499866083446918a2cc448558b32c422ca31c618a28c418951c66084591e2a470996196384598bf0ee2846482f8508ba1dc548bf1c24383495610e324ad12a1462847090213a3345a96e16e16e5884496a2fc568e12343844689512e24c7d0c115a284548970fa28cc30e12ec1f42c4c333c2bc3846687d19c628ad23ce9)
(br 109
(k 5 14 0x618850a728c658990bb10a5b89505b0a23744689b1424589f394264970e5244578c9)
(br 89
(k 5 12 0x244588e119e2fc6485695215a4485b93209117c548b708d22ccb0cb2ece5)
(br 114
(k 7 19 0xa33045289112a14e28c419c22bc478ad04a9c25b8cf0539822fc4a8a51c2558688e12342b4518e122c33c990c91722b45f8c511633cc30d11c230c4c8b516216e508ab26c2ac548990990c118c678be1225b85b97e192438499120b53245488923c26c8b14a28ccb0cf1ba32cbb)
(br 96
(k 8 21 0x1c20725388714a26444826439126072458892a4374658890e11964a89a0a7254528c217e3348105f8da1fc42825461122134658bf1f4254af38c1dcb50b915e29c5d8d519a32444822946768498871ba1da648e11862acad0579763345f88135c14a5d85f93224c748e11ae2d49f07710629c27c5499616a29cbf07d14e6a8519da38c9d0951ba29c6b86b88732c384c30331da1345d8b526432cab0af112748488cd2b41ae658ab1c23a45d8b527cb10bb1aa2ac6e87b1c20e221c668e1102294c30bb2dc1766b93210621c5b9c632438c2ac972b438c668d528cbd05d8cd19438c870be2d43c8a10b52ac32ca709f2fc578559aa1aa29c4f8b11fc2bc8908b0a52ec539ae6285e8e91561562fc7486322c27c930bf1f41ac4e8891264c8748ab17e5086a8ed14e214af09517e3344289d2442dc5f8cd15e6b84187b314d1)
(k 7 24 0x5e8ab1ae1d25d8e31221a45884c9521d25085099215638c8f0f61766a8749a23745383c8b113e2d4718c517625c5c89506281a2c45d881274cb04e996618748d1102324588b91aa2f4b70cb15219e748e30b1324578c316e5699a19a2f4538d11da2a4448e31765188b))))))))
(br 113
(br 105
(k 8 20 0x14a3746f8ed0bb3142eca90df1962e82e95e18a3045b83c9761aa548af1661aa7090e10e5c84487d11a2dc4788b0ce20c6298e10e27ccf0c51aa31c284cf16e2e4c90bb192314638ed0ba2bcb50e11263444f8b918a3747692a12a3b4498a516a3045b8b30b53846285799e588678b31961fc4b8e11a21c25b89505d1da254598b514226c6798a3242047698e0fa3b45a8953046a9463943b4628dd146146182628e529432c9f0dd2dc31c588b72e47084999e5f809a4a87b1562fc5985791a5b8a3136314d7)
(br 99
(k 8 23 0x438428bd30c468619761962349b1b213a20c9106591a378568c317a6b8488d715a30c7294a0ad16e2743b4608e92446791a23c2e4d71a230c6c95e10e2b4578a71ae23c548830439362945c97a17a618e90a52443a47288124c4b87499e13230cbb2841265094612e2b46b9b60679664888f0ee3b4628d114e19e5688117226c3d8459762f4528a91b65a8468c50c51f4578831ae28c748568b918a528bd0cb12229c9f1b65f87488708f26c378c309d2dc2dc9f06f13a678d70a1182274ad067182274a90368de27c478bf19e4885b9a2648e1)
(br 93
(k 7 19 0x648c30c91042dc628f22346f04f882578b30c11ca28c6c85b98a2d4394c91da4b83046f9860b46d9062fc0ac628a116a2fc3c95615e568628569421e46c8b11662fc2fc9914e25c6d9ae374354428cb14231432c9b0a130c6486593e35c6e97209b1e4468d71322fc4a8b30af17e568b90af30c354628111562e4971ba43827cc517e30c6b8dd384304568d51ae37c91)
(br 111
(k 7 18 0x5a8d52ac5c86a95e1aa4b86894621c4f83b9ae2cc2dcd90b52c42bc558b1146364688871725e85a8af33c3a42c4870a22cc2cc58922156498d712e1b23e85e9461b224c749322d42445c8b12941f422cb11ecbf07d0a21942149112623c3d84f9ba10a58848899254254499023a41d45e8d71223a4a108133c3749b30c2844a8c312620c4b8ed1ca2a4688bd0ab14225c3e94a1a24d8528af2e4cb)
(br 108
(k 7 21 0x1aa374658b309519636c588b327c27c7d1c21ba314688cb0fa4786094e1ba29cc90d51822f4598e121c2646483e91a0fa6e89716a16a538a32fc2d41f4c917e27c5896e1aa16e5a8db12e2344a87f1ca37445825cb732c3945b94e16e608810d528412a6a96627c7093617e0fa1ec6896e1d4469ae0d50ad394cb1ae22c598d118216e394468971ba2646d97e38491)
(k 8 24 0x4895e1ec588ab13615e5c89913e2044a8488ab1722c44089914e5b86e9462cc6d8d70b72fc2d4539921ae3248505b90a28c5f8ad31425c5b8af0af2a4458bf06f15e2b45f84f11e2649132c2a42947f1321524f85e90e17e2bc5b09f26c4a85792e196488670c924c35c578bd21426c9d30ce505394228c19e5197e19e32c4d8a522c2fc87152152284429720fa33c5e9860de2fc6185699e7085b8910ea3943d8ad146234628db0e52e44384d8c514a2e4a10991222944397e3f85e8a114e2a44389b12a234568db19615a1bccf17e19e3a4e10a904720c5a9aa1a2254b70d52e436c518873b4af0a71ca16a678bf16e6482fcc50a53b4648951aa17e1bc7696a38417e528d52344e86593616e24c688db2bc7486d8b339424c688d529c2bc538e530c18c4e8db15e3a4cf25cc1))))))
(br 111
(br 99
(k 7 24 0x22c6e822ca31862ecb911227c5f8d91921ba324618951162ec5e85d8dd0da2242b8b31aa2f44a8c514e5085089b1763249317e338648931664e8274c91aa2d45f89516e68835c408ce22c4e8a317630c5f95619224c17e4d9b22f4458b51862e4156458bd14e30c769762cc990cd17e2cc264c313e32430cab16a588568a717e1364e88711630cdb0a10cd2c46c8d11060692c4b932c708e9)
(br 101
(k 8 25 0x24ca1122234708c90c52bc688db0d714a1dc394c512a344a90a121c36c9b0c927c36c648bd10226c4f83e94a5384b8af17a618478af10e0ca538a52fc2943246288f14e508d112a5d8498d11923b46d8c32d41ec4788718636c628a513e588768bd19a18c628729b62c44f8509a6364b30688ea0ea364c918a17c7682f98622c418618db2fc17c8916a34c9d09f15e1043847b1360ea2d4d10db12a5885485f2fc25cc30e135c1a4a52ac19a588668439165f85f9862d43145892210e3145a8a515e234558d11c2334830cd27c5d82f8ee324b907d116152578b31762044d87f10e2542bcc517a30c1dc4f8c92e417cb533c21c4a88d09130c21c629621225586c94e284688b50b12ccdd)
(br 103
(k 7 23 0x3646489912a30864902192334b90b31a622ca713e0cd12a5c8c91ac2f4ad05790668827ca715e15e5c8ad166708384930d12bc4789916630c9b0ad0993645789f1a65581ac279c214a648a316a2ac6e89518610a2bcb92ec36427c4b88308329c2c87b3244a88510e22c5b8d111e192628890af14e4c87f1762cc1b2569566d8e9)
(br 110
(k 6 16 0x458d909f1ca4d8528b50d92744986d12a2b4729221725385c8e92cc3a4628d912a354a10c91b2274749520a33642bcc316e29c668d518a2d4548e916658822cb71a624cd10d71b234c19c5b9a22d4ab)
(br 92
(k 8 23 0x25c2a4bd15e2ec4e8a13844887f1da192518459aa0bd2fc4b8578a13945a8ad1522ec539561162acb705d8e115a2acaf0e11165e85596e6885793e0ae1622fcab1aa344448810f62dc2fc5089d28c2ac9f36419c3c99a15e17a1dcb11123945d8a110e1924c9a61562c45b85d89f354b306a94621c4e8851323342bcb31a62d41acc91061425d98a1623246c8bf0de2747284a9da27c20c6a9522b42fc408b115a3b45097a17a132728ed1aa1bc4f966618e9)
(br 89
(k 6 15 0x3e8bf1762645486b9562246985e8d91ae334ad0d52c4214498af36c34c708d517a1bc3646a8f62dc2d4d7284284668ad1ca2145a88d0db2643647f17a204589860912fc518a519a26c36cb51a62f457889162628e9)
(br 85
(k 7 20 0x19a35c748d108b1b6364bf0ad17e5d8144bd09c294af0872c4698c30b13b42fc748d11862bc5b9360951421fc3986509b2dcd11da34c364db0b71a22fc538a3334618da1c24f8708c31b65a85f8d705f8ce35c4184a95e12a5b8ad146688b50d336c2fced0bf30c748be17a30c6892e17e2c4668a50d135c28cbb0d13646186c9da1ca698508fe2d47b0af1a236c384931522845e85098634cd5)
(br 82
(k 6 14 0xbd1921767086d94e28c2f4648d935c36cd50890d53846b93e1c22f46b8bb2b42f4448ad16e6981d4db16e5f81d4bb0db176508699221ec34c6c91615e5886d9061ae4d86c8d33543648116e628e9)
(br 106
(k 6 17 0x688bb0d135c768c51a6152618db0fa1fc124618db2d436c459121ae3445792e16a35c9f0b51b630c6b8c51c24d82a45a88b136334c31b65085e87094236c5d84a9a227ca7)
(br 78
(k 6 18 0xbf07b0661b23a9923b47482bcd13845b8b511635c1ecbd06d314254628579a2384748be0c9132314468a93646b8bd16a2bc7091218a1ec5f8b10b13b44f9860b70d92bcdb1ae17e618314db26c748e11a24b8d3)
(k 8 23 0xed1c22dc688cd1d21a23146b8ed1b61da1a4d31d21ae324314d31d2344970971a6308568971a24184b8a115e70824c891a23a4628cd1b24c8688b10d1324628771da3946693612e10e698c50c92ec2ecb70d326c2c4568c92fc668d91b43445694e0e5324688c51623846d86b9763347b0c918a1f46b8bf1c22f4669460e12b49f1cc324344bb1b63a4b50d717e6185b85e9a216e6b86b95231434cbb0499a63846495a1465a85483d96e2f8769b61b63144b8d120c34c5196212e2ec5b8da1a22c46d8c91a62ec569360f617a6b88715a1b45d8d31a2538e90c517a1424b8e930c810e91c21d236c324c51b2578448c526c3a44597e1466685096a18a3245d9ae17a6986d94e1764f84986994220c36c950b53142fc588e13444f8649ae18a6c8f617e3b43e88d10632426cdb1ae61830c4086f0fa628bd0db3b4668a71ae384748d125c8f)))))))))))
(br 109
(br 95
(k 5 13 0x34c8515e15e35cc71762f434ca13a4214b715a0533a41dcc51162dcc107098e658d9)
(br 118
(k 6 18 0x6a86695e28c2bc5b11a1625d8688e920c334a915a2445089919e2ac3a43984f956274588cd11a0d65c85c8fe28c568cf0488be4c8509526088914e0b32243287713e19a5788b0c52ac4689b0c52ec6186096229cd3)
(br 105
(k 5 11 0x538af18e314e90e11ca2ac468bd1aa5187493e17a394668d52dc608d1)
(br 99
(k 6 15 0x1ba17c830e526c29c29ce935c20ccd14a2bc618971c214e384c90e911611c528cf12e3743f8c50c53945b8a9136384ab)
(br 93
(k 6 17 0xaf0e5234398870fe1f4668c90e52e4548538af1562e4649d20a53948312217a29c508a9122618dd162063394d7)
(k 8 24 0x11e7089b1a230c3843396e3546b89f3341c2568bd1ae3146a88516e398709222746e8e909f22c538398cd13a0a65b8668b6106628284cd172384448490da2cc610b7264618468a518a264c106092632c438cf2444f83347096e27c6b8cb2142f4658c329ce50e11d21c230c4c89f39429ca10ab1d25b8658e533c1c2668cb126314678c323c1dc6a8cd19e488d1364394538c31661823186696e1962846c9361963945b9c2214748d125c3a42e4628e10ad30c284bd1ba27c2dc234c325c314cf3942746199a14a2e4618e119e6c8d128c384384e5097314558a70e127c384bd18608f13e729ba1b2648d72a4374508c10e52ac488598d73a46c8728a933418a728e92dc1ca508cd13e1e4658d51822346c87b14e5c8658d70fa2cc5e8cd16223c6e986344648fe093334678b917a3042b45e8991962cc4985c8e128c2ccc33942a4e90cb29c648669a2364af))))))
(br 107
(br 116
(k 8 19 0xce16e5c8a51661364e83b91613a374428952443448f0bd10226c4a8d1224d90d924c578bf10614e186458b30cf28c1449b05703e0dc5180f10a4f83a92e17a418458cf1922cc6c89f2bc15c9d09f14a2cc618dd1922c4408871fc344bf3041f4234c314e10a458ed0a71da2c45096a116304590a71da3a8ad0b10d63048108b1022cc9d0c91624a98e05c8b5364528cf0ac4089332c3b4618a72ac17c2c4b508f2e4558d10833045f87f15a24c3447689525cd3)
(br 89
(k 5 12 0x669da394658659b21965a8729221da4e872932083394588dd116274578c93045b8d5)
(br 105
(k 6 13 0x1ba3947686597a18e2b46596219625c459321ba6685885a9da3944a8830cb1ca5e8c51a244876992146394ab0851b2608b7)
(br 93
(k 7 23 0x394678ed18619c5585b15e2b43949316a126478708cd28c3b4910e526433cd908b1ca3b4518b119a658568569da3645c8a318230ca10cb1fc3b4b70e51822c4668d11561ac6c97a374394238631363145b86b1821f43f891186374d5)
(k 8 25 0x1e4cb3644589d0e112e22c384bf0cf30c5e8d114221c539822ac4189319a17e19a458d90991623846789311e3549b0d5126558bd0679821825e89315a6182f4c113217e4d8b112a384458ab12623c850a115a3046189519e364478ab32ce50ad16a2444189910a33424ccb3b410a7096e02844a8ae7087d10221c5382b126314678bf16e6c8ab1061c2182618a71622e4e50b93b4668d528c2c4768394d91da658bf1223546884d8cf14630c538d11ba22c4889d18a608c916e3f85185586911238428cb913232c5e9ca0ee608d92bc20c4d8dd14618632ced12e1da458e10a3186384ab042986284d10e12fc284588dd10225c344ed18a498688cb1c23986e992364c7)))))
(br 105
(br 114
(k 1 0 0x0)
(br 85
(k 6 17 0x2f98a748af16a2f45b87498e0e9314cb1ba1d2122298cb102284648b106d1424d815976082618488c92bc1763989114a234990bb162499da1da28c5b99e0fe314478cf15a29c5b88b1262f4659aa1da21cb3)
(br 118
(k 8 25 0x568c907714e26c618bf284104930c12a44a84a92215a5888b0d90d21dc4988725c304499021626384685090e27c284930bb25c25c9b0c716c33c8b12214e25c638ee3144a9d207518a508c304b94224c5d8c508227c25cc917e568951ec12c31cb10b116c4d8509820ba3d8b312a4482e8c72bc19212e278951262c4ad19a5e8608c50893a43a4c715e24c5f8dd2643a4678c112e14a5f8a71662546490a0810fa29cad0ad3644289f1122546487715e334438990b5152254e923c1164985a90218e7489717a2c42d4c106097a4d85890e2bc33c4a9225184386310214a25ce90de2f42cc304628ca2bc4d93e10e25c6388f24c3a4628ee01a2ec438bf1eccb)
(k 8 22 0xa731c668b912e2042345699e16209222cad172224539aa1024f84696e14e2dc5a8cd1aa4c86a85b9b23446689f0d5204548a31625284f8b114231c3b84298a18a3484b95e5f8588a113210e4a8c110a334688b509f19e2645b8a31425283a8c7314284678970ee13c6a9164183382945a8ce508d10b62bc2d46a8a528c6691e16a29c5786a98a3342b46a89733c5f8499624d9d21ec056748af18a1b23445298e3045685b8b114e1dc3687b182668bd192354519962cc1265e8d50d53645d85d99a15a2f45a95e15e448588569662f45d8af2dc3546c8b321c2246a8b316a334a7038926344364428bf2f46686c91e1aa2f4b32542b4224b71aa1b24b8d119216627ca70489123648f29424c1ecaf0a919a508850cd26c468b30851265f8509920ba4787905b96626c6190e679c202e9c21c2568c113226c4a9121c2498b90e133c438a31861fcdd))))
(br 103
(br 90
(k 6 17 0x3945286e89f11a30ced0cb324538729a2314374688d92bc39455966182364728af2b421c728a52fc3e86c9720d6638cd)
(br 102
(k 7 23 0xee4d9c21ec2c87113e1525f88312a1f4508a70e515e568b30c517e1cc598a72dc2dcdd1aa192204508408bb264204b71821c4549d20dd284b902b89f3a4a309f1aa3244b8a90f22845f8b916630c5897a1c22845e87910227cd9)
(br 94
(k 5 17 0x3a43b4c91962e4418a1186234628d11623546e8b317e0de5d8d9)
(k 8 22 0x19625cc31622a432cbf13e224468dd0bf0b1294850a924c0be6599214a0566189b2ac3b4294d11123a46e8c910e154568649562a43a4bf284e505f8bb1ca3a4850851f45681767097e3a4930bf21c1124297217e5187499230c6886285f0bf394689960fa25c558a51960e926ced12a2fc5c8c318a3446a9426081662f85d90e6488f13e30c32c568c117630c508b108b13a2ecb338432422c870ed12c4c8729865f8458459c2192658c1146374618fa1422ac7296e34404322ced0ed32c708a71662146e8b116e5c9b21a23243a48d0f2254394a90cb2b4628599ba1a24d8394e92c4152729aa09732c6a9561922c4688d51262ac6e97629c708528c514229c438a31923444a8d53045c89d1b257818620ca115227c428930991922c4af12e748a51a236430ced0e9142294608c31a23b4b90ed26c1da518e5374394648e90c23642ecb91363447318a384c7))))
(br 101
(br 91
(k 7 21 0xe931c01a4887492e2bc4c9ca11a688a70e93643e8394911a21e4548d51b21ec4c99a1aa3a46c87b17a2645390e136244508158c73a43d8d50ee264b50d90cd3a4a50509ca122748a91562644487b14a5f831ce92c416625c579ca3b43d8991426186a8cd2e419a749ba3242ece1)
(br 118
(k 7 17 0xb91ca27c498d10a315e24ce104e9b2394bf1d23a8b10e90568650ee4e9b2314498e50873545f05f05f3647496a1c22e45f8d516228c4184b98231c498e516a056364e922c2d45f8a32ec0bf1cc498bd1122bc4a899394708e911e2e458942091394c3)
(k 8 26 0x1422fc26c668c711e2745d8b30e25e92629421c334a5166568068c900d354438f6192688648a12543246895e1361365095617a2d4578ab314e51ba2e44f8364ad1ba2f44184a89911a18a3449712223c5e853106668890c5304254628d927c334bf0c112e498668c51165d8164d921ce10668af0a50ab2bc4b9ca2446c8548ab16627c6c94e07325cb509713a324558a113e3f85a8c51b2374708bf21c364b90871ca3144a86d1122d4c70ace902f8970de21c5e8c10832cc4a89106b17a3144899a1022343789722c20c408971663d84594a17a5f84a9567286289f17e18a6c8af1127085e91e1066a86694207314a2544889b1022ace5142748749ba6180567488b16a3145298e3445e8dd1463045d8cd14e354b1)))
(br 99
(k 8 22 0x538b715a1422dc6e9a222c6685b936182418ab17a1763242ecd13542e46898615a1562dcdd23426c324a72fce51b22d44b8598339b215e6085c94619a5d85e8b3132254548d917224cdd0a31662ec2e4569b22a4bf0dd20c234b116a1aa0fa688b130c2444c8d51623946c9567682c4b91563345a8bf1a23744b89314a354c50d90d93342c4a10a118a4985096a08d19c4b8bb13a304c90931ca5f85c94e16a1927289f1da2b4c305b9ca24c4e8d514e27c6285897e2ac394cd0fa254548ad182364af08d0911426688b1722d4284bb0b530c2c46a97e25c6c91e748e1)
(br 97
(k 8 22 0x2745789514e334b70b3304648a30b32b43248715614e15e518ad3145e8628b908d2dc648a516a5f9ca23c6a81aa668c115a5e86698a2445f85e88d17e26c498850ad2045a8c1132728729a215e3143b88f1625b84e83b8ab394364d515a3041267296e2c4314449224a8728729821b26a8c514e2c45b8bf2cc146728b715a3545a8bf27ce10e51b23143642ec9f354588648e51b2578728c51aa25ca50ad0d92bc409661ca2945a8af18a3247f07294a3146a8e119215e598a129c394b70d90ce478bf3a41ca3249314a2a4578b111e0912dc5983d9aa668bd02bcd5334a107b2ec5a8891567686c8749121e43887492e2445c8c91262c44e8af1a22b44c88316e2cc0fe5e8d91623444e8d516e26449982334dd)
(br 95
(k 8 23 0x19a0f22bc628b506a96204d166498af314569822e4549c20d53b4c90668a13144f87f0f62545c8a90ce324588ab1aa5d84f8b914e2643b88509328c27cad0a12dc58851976146559b20a33345b8d51822cc479a220c2eca50769462bc3c89116a254598c119a23cdd0d52f41122845887b06f2e424cab14a13e649aa20c24cbb11a2a4428648e113e2e43244d9ba1c2628d50c9294a309f2cc16627c3581b0562045a8ab172708a9142314374a730419a498499822a45e8d90c11c25087f0ab17a3844e9725b9ca1c214a3745189b03c956728451aa3845e98a0913946089b08a4f87097613a2eced05299a3748d0469262f4d104889b11a728e11aa378628e11f4334344a515e25c708b91aa374548891624c8608498851522bce51c25384e8bb0e11a2608b11ca264b30a90991da2f4cd1c2344b70bd1a22ec448b714e2c4608e5284e9)
(br 118
(br 91
(k 7 18 0x648669822b42cce10709ca4786c95e1b2448648af3543645794a22c3846a9461922c4dd0dd2743344d8e1112364568c51ba3442cc689aa4b86885999a2b47291a1821a2728a914a1dc6288f14e3745789312a384748b12841ca29c4e859146294c10bd1a228cd91325583284b94a20c748a90e62543446c8c523c384ab0971564987094614a23c9913a374bb)
(k 8 17 0xe90e92044c8668f628c6887095a15a3448d0a52c4384589560a5364668d127c1b2748a318a1cc668e524c1cc304c915a2d49d1ba1c2344558dd13a4886a8b91a2324498d90e91ba334688d93843946a8d119a3648b0b90bd11a608e51b2374498749aa4d8608d118a2e4648d9284324324369823444e8d912a1b25e95609718a29c52982364bb2bc234264dd0af1b22a45099a15e19a508b913e364c90dd1465e8708e522412e6698a19a52815e7499a4984a8a51c212e608c51ca2746e95a0873040accd13a6a8608c91c23146a8e52acb3))
(br 116
(k 8 18 0x2ac708dd1920512ac6e99a11a23cd10d1162548498e50bd3646892e1a22f40ee6c99a5285a9121aa0d127c4e8d5334314c111209b3446688939421c7289713e23c4189913a314668b53745086c8e51aa3744a8e129c31426c931a2384648499ba1dc5188913a284b703488d14e224508953044c8e51b2579661aa2f4274344c112615ccd0d519c3345e8d11b23784b8fe374324708d11ba5386e85999a19c508d91565784e8ab14a2246e96e14e2cc4b8891c22ac5c8dd27c274338499ca2bc548b723cbb)
(k 7 25 0xc5304304970d92b43248f1520c1314b31a22e46e8608cd0c119a21c4f8910b21943449b24c5a8689723545e8c50c5364374a30d517a2e4e10932543446c95a1621a26289115a3546c8429c2508648608891a22b4e114a10a5c85c942374bb3942ec334384b71b2628dd0cd3445c85b992136384d529c2e4508bb1b22f46485b98a3446e8b32ac0c13145c8991662d4508a711e28ce11a2274394cd0bb354558c91ba364af))))))))))))))),
(br 116
(br 118
(k 8 24 0x638d909111e11e528a134c6a86c95e1a6364a30509a63546c8d72a434c6c92e18627c448b11ba0ce6a86592e3846d86997623434ca50d3244b50c72e42d42d4c71ae3545088d17e33c5d8d32742845a8dd1c22944d8d71262c45c8509865682d4d31421ba5d8509222a425c6e9b21b25b8639721b2578e122c5e85798a1b2688708b90732145388d1ba284598c50d314e5a86c90e08b3846c95e19e374588e126c33c708b531c6898217622c438850bb25c5885d93a264628b912a354478933242341bc670ea10a4986a92a176708c108d1aa5a85d8bf2942346a8fa126294c50931764c85d8b31062fc688b927c2bc4986d13615e598c10e22e4518b518e4385a8d53242bc4e96e0b71aa27caf1a21fc488b91264b84d87314620c5c8a512a264508c12f4cd)
(br 112
(k 7 27 0x6697619a4e8e31b61fc688c50cd1ec5284b96a2546a8b306720c19c930b70cd2ec6e8ad0ce3547387f1062d44a84d14a2cc6d8d123c2ec9111630c2fc5d8db1aa30ca316227c2ec5e8e317e12e3a8b113e1c6628831661ce518c90e730c39c578dd2d41fc9509f294c108114a25c4a8d534c2ec2a4af1062545a8c91862c44f90e1aa2d4628dd0f62cc558b91922f4a7)
(br 110
(k 8 31 0x1fc3d8730de03a408648c326c2746492e12a1f4528a20dc17a294a71ae448658a721c2f48f0c52fc3145f93e18a2d86c90617e5c8d51242f4658b11361ca448c917c2d4254c31362745989f1923a85a8c517e36c5287f0bd30c6c8cb21432c758ab1ae30c598bf1ca4c83949b33c28c2f479172274208ad1822cc1866c8c114a758c90eb394678d523432c6d89f0eb1b6628d5172324728cf24417e304490493ac6b87299e1e45a95209b35c2bccf0eb2cc568cb0d923ca107f17a2a4578b50ea294448629d61d64f85a98617a3ac971925b84984096e20c4a8990c532c2cc6f0cb184518911922844487b0fa304324af15a1665a8a9334166728b717a3ac25c4887d17229cc10af17a618588c11723ac539b23348b)
(br 102
(k 8 27 0x5e8af1ce38c488cb09b0ce1ce17c2782706e2fc3399e2ac38c5d8eb17e438c91aa2446118e28c4483245e88333c718ab0872ec5686a96631c6f08d15a4f81fcab0bd33c548891c62ec638fa0599ca4685993a05c2cc5d15228c5e8068b30b31d64691e1962f4bf0659ca418638b317a23c4699209d2f4a52dc2e46a8a5146254134a90fe2843188911a394d30bf19e2e45d8ab18e18c26c5f95213a2ac6594a19e27c5489b2b42ac8d09f34c26cb71c64c823cb312e27c5b8af18e2ec718a91a65a84f8e516e0fa558a317e196528a10bb16e4c85b8bf2f4294b50b3244568951c66885b85991a11a27c5197e1124c8e308d1c619c8f1ce13627c4799611a26c598a31822fcaf0cb11e1fc4c8ad16e5298a07927c4389310626c27cb31323542642f8a50ea14a478d519c31cad0c72845e84c85989b2dc6a8e71424e87391a2a4d9)
(br 78
(k 8 24 0x2a4b11c62d44d8bf1ae36c468d10a10b139c6889b1666082a4a11ce6a85b8db1823446a9d61ae5285f8b53142dc6899216e33c638bf12e264528b339419e7285f9d63545d8c908b0fa638758c73142fc194c7192294c12143ac649561ca3247587599e35c39c6b845304bd0679d62cc6d8e315216e3146498e1d65687597a2ec5a8972bc2e42dcb509f10e6385897e1d65784698a15e5585a8e51f4394a50469ca648628bb39c324d132c16622c5c9ae32c6889510a3942f4728b72d4344ab1822b43acc51aa16e394a11ce6c8d3)
(br 94
(k 7 25 0x5388d16a1f46a89f1ae2e45b88f1366c8db1062c430c418851a21bc718cf18a36c7388d1622d48b1462a4648af1262842ec678970de24c548ad1422946a87f17e26c418b11160d926c5388b2bc354c516a758248d709a364428a311a2a46d8538c911236c498a307594e688d922c39ce30648d722c6d94215e588284d71c6418ab07594e3a9821d638c618478bb32c608b11b211e3acc50c317e3ac9f06497630c6088b25c364b70bf2e4e5)
(br 86
(k 8 20 0x17231c728d113630c538c50b139c22c729522485485f94226c5889117224c284e50a1126758d10e73140d0c71ae598539920c931c478e50c725c4f8c31b61fc5396a17e39c638891663244b8449ae17e6784b96212e4d85289b27c0fe7388b29cc10c71ca29c4a8b912e2acbb0c51aa25c6b8db17e324638629d62ec4d8678d714e324448bb12e14e35ca91861ae4d8eb18a608408491422d44f89534caf0bb166284548ab14e3947385098e18a46822c9f304689b215e3947386498e2e4538d117614239ccf0c719239c750b10ea26cd30c718a34c4d87d162618678d91ce528579d611a2a45087f16639c5887d11230c0b4cf2fc85)
(br 70
(k 8 20 0x3ac294d31b62642445887d1322e4698d116a32c619ae16a3ac5c96e1ae2944f88f36436c758d3182224688871662dc588bf15e32c7198a0af3acc904a8d70fa2945898234c344a70eb2dc3acc30a911634cb91922cccf07f1222843a8e31523446d88916a24c698d910e2e434ccf3543ac598c319e26423c678eb344508759aa1c63546795212258861956166608bf0c31aa278558429c63ac6098a17e38c5086195228c688d5182264890cb364e50b916a32c588c3192314e7)
(br 62
(k 7 20 0xcf0a92dc5c89f176304538c91561eca51c61822c4618bb254254af08f31c27c294b714e2ec2bcc9152344718db0db01d35cc72d4304588e318e2a4bf0a716232c27cd91c63043f8c317e3446498a1b224c508a512a186558529623242ecbf17216a16a6c91e1d6364c51a233c719aa1c632c6785798634427c9b0b51fc5b83f89f264558678af2540c2658d119e548449822e430cd907f1aa638648ab1221e4638d116a3ac608b9314e5)
(br 95
(k 6 17 0x36c24cc519633c448991d62ec5485284f9a632c851ae182314e715e1ce638970c70b1132698a51126a84d8659522dc6a8c1126284328971722c4e5)
(br 87
(k 7 13 0x1361860da30cc93942a4589ce35c4f84a8cf1422c4648970349426189f3543ac2c4d30f224c4f8e70e72acc50c719e35c558c530438c284d50b13146989f08935c394c90c11ae136588e31863684394e1ca34ccb1b65a8d9)
(br 103
(k 6 13 0x648bb0d13ac3ac8313e116618759ae18e738588a934c3241785d0f21cc4789f15225c758c339439c498a118e394d5)
(k 8 21 0x2d4698cb1a24786a98e2dc6b8478c739c5485a8910c72c454899142728c10e50d908f2dc738d51741662e8be1b24485b9622ec548e31b6528268e31a229c5285296e26c738ea1821867290a1ae1ae2e8d51bc39c20c5996a1ae32c738ea1766a85a8a51623d86b956166224650a512272835cb51b2478729c6182344588e51aa1aa194990610b3244b50f4134738cb14a5c8304e716235429cb913214a39cd71749f0e716a6485a82e8b539c174c309b34c268eb02e9b22a4a51461d62d48f0c31d6488618eb16a39c448f21d62d4b90e5324c50c11ce3942f8d32542243149f0d914a36c698cb2d4314850c52544b834cc139c364e50699ce394d10e313e13e5a8a70ea254728a331c6186889f0a734c658b718e16a6c8b11866b8264b514a3442d4d70852c4618be16629c448d110230cc90c90b532c688e703d8b9294d30e71964d8729c636c324528c735c324bb23c6d)))))))))))))
(br 118
(br 112
(k 7 18 0x2e4628b715a234344970b9264488a9166142448a539428c5c8ad1ba2845e89715222c5793a2d415a19ccb08b2ec538c9136224508b51622f4d909b06c8b3194bb1323741d48d0d616e648448c90d6394910a92bc2bc728c927c374a31622d4c104496e3245489914611e36c931a230c5a89518a2842dca70b72fccd)
(br 110
(k 6 21 0x1a62442a4a313a21c244618a915a26c4b8d11aa1865b98e1a6508638ad142324528bd11e204d906c9462b46296a2c411e518770d22244288d0f622c39cd91a6164548c918a0d25985b9361ce324ad162344c1)
(br 108
(k 8 31 0xcb12e174418ad0863945d8a32dc4088d0c61ec3984e8a10e633c6392629c5e85982c4418fa5f85999e29c5d9922542c44c93e13e26c598a71422c4499a60c72fcd10c92ac738698a113639cb50a10df2ac6588d0bf1aa498bd0a126c638b31ce5c8678cb1a22dc4c89518e3045e8ab0b319e24c4d8ab12a6485f84d996468418ab1262fcb51ce4385b85b8df324658b9102234678074ab27c2dc9715a12e15c5389534c688c71ce4882acb912627c738698fa13e394890cb344284558872dc2ec27cd31ce5694a18e2345f85f93a29c50850966204274911762d4cd)
(br 104
(k 7 20 0x5f8e728c5d88f15a2ac2fc3a8cd13205e558710ab2ec3485f95210e39c55962162478d715a638831420561ce228ab0fe27c638ad3040be668c115a3544991a196132408c71aa24c30c9d09d2a4334c111228c6288f172728c9)
(br 100
(k 7 23 0xa108f13a3d8b112a126458970d52044886f9721be30cad0c30812bc890c31b41266f9061865a8c108738c1cccf0408399824f8a107b07d304970c214e4886b0a12c437c8b15e394619a615e13e608d30852b47296610a10a14e698af3044b8b72ac304718e718625415220cd32b4498b919a19e5b85b95e2fc21cd508f1aa6f93618223c618b70c338c3049b0ab25c5a84898a2fc5985099e254bb)
(br 96
(k 8 26 0xe70e71cc15a398518a208c528a916269829ce718a2c4ab05587b0821c4548c50a222c539ce1ce718db0fa37c6790e1ce1444389619618a7397205621c12c4533434c6593635439c12cc721417238ccd0e339c528c519631c6f95e0e51be33c738cd0ac0acd306b1522ec698cd1ca228334d52cc13c678658b32f4728db2b4a107306b34c1d4e310e2e4354a31062b4728df1b65a8598d312e2045886916a2b42cc851361b6658449ca27c5b8af1aa07b2bccd13237c8d)
(br 92
(k 6 17 0x19a38c4f92e284334b31b61b632cd50972a4394c30cd39c28c6a86f986284658db2fc31c31ccb11628c5389f1b65a837caf0931427287513229cab0e519a4d8cf0229be33c8d)
(br 88
(k 7 15 0x1162d41865b99a2f42dc4f89b14e23c458a937c36c718719a6194408d511e32c850bf1a626c6b92e08134c6f8a91c61ae478d528c2fc6b8a713228c6989731c728478c70c730c7184b9a6186408739521965186689b27cbb0a319620c478d710e28437c698972747283e98a0865f85097639cab)
(k 8 23 0x17a6d8ad18632c7282fcdf18e394579aa1b65a81965a8c70ba29c3e86f97a196568c30b514a558611b63948934c0df30c5a9a621c32ce711617a17ce516e31c5d8294c338c34c5987d1c62d4ad0e30e620c739aa1aa6d84e99a33c910cf1563540e52acd32247198a0e337c1126b8e30a22d439ca514e36c628ab0da234d316e17e20c558559a6638499ca0d328ccd1aa4c839c5a88f2b4428af14e3543689112e2746b8c5015845354cd0db0913542d4cd15a314df16e2ac274136569a62dc368cd14e5e82c85b8d22245289515e2fc4c9ca05694a6985a9be314408af07b0a5264e513a2ac5b86f986334bb28428c28cd31be2746b8c716e0e6274e50e31ae4086f8c318e33c5e8408c734c728d72b4284668af16a22c4b8e718a264719aa18e15a698af2eca9)))))))))
(br 114
(br 108
(k 8 22 0xdb1ae5e86192e09e35c8d1a220c3549b1ce09238cab0d517a24c688e715a0f87396e1a2508248e307e284284b717a2e42dcc504f2b4598d10ee35c7393a04e996618629b62846886d05396a5b8ad1ce2f85e8d70ab32c4c8d50bd16a5b8d114a2b4738c91fc30c718d714a2146a8e727c38c6d88b17a3545b8c51ce4786b817cd71aa264468a92d458883142324558e710a6786a8b717a33c22c6193e1265084591a1262845e89b1c65a8658b72a44786098a19255867962136538e72fc1c639c5f9463145a89b13e2b4dd)
(br 106
(k 8 24 0x7085097e1c627cb91b61b65386d98e1262fc5c8db2dc36c5b96233c142718b11cc22c5b8932a41dc508b120c2f4508931c66086d8b713a384274bf12a23c4b84b1ae21c2dcaf16a16a2dcad0a5172718718e12342847194e5586d8b914e0b538cb70b938436c6b88b10a3847d152254384bf19e4d8428db1c6162578a71822645e8b52ec1f43c8e31221c61e4b708d1b6378890892d42244e9522ec38c6d8b71361645494e6585d8e31962345485492a0e2639923ac35c638648992ec7088314a126568a90a129c4886b8b51c220c468bb14e2248b1822dc1325d9723acd1)
(br 104
(k 8 21 0x4c85d99e15a588d70b938435c24cad132304738dd11a4786394a20437c7085d9ae2a4678e719a4586e8e729c29c588bb1be33c4a9461ce14c568dd13635c35cb519a304b30cf0a319e37c6e8c71544985d8931a44e8951026483787f11e16a6788311a1522f8648b5284568af19a658234349ba1264c8a710228c378599ce24467887099334658588e7284284c50cb2bc1a45496a5b8eb09919e2cc118690ee1f45c8911160b20ca5988712a28c1a87d1721bc7590a132234518eb24c578519921d66285c9c235cc3)
(br 100
(k 7 19 0x1ce24c4b8cf0a91c26688d1ba38cc10c114e264a10e32d4618b918a27411e2bce717e24c718a512a11a6e8ab0e331439cb306312e132388c52e42346299e1722fc629863aca303911215e468610610ec2ac6304919e38cc50bf30c244314548b230c758bd274244538492d42642f8cf1520be4e8bf17a2ec478f615e17c619666581244e85191625cb919e2a433c9f1ba1c21dca10c51ba5881f8e12941ec6e8b91263844f91229cdf)
(br 101
(k 8 21 0x38c204cd12a146528c50669860aa538df13631c26cc514633c2cc7f3045a86d88d0cd30c5e86112a1ce6f8538fa0be1243e8db2d46385398a26c19a598c30f22f4478c71c65b85b8e32bc6792208730c6d8cf18e1865b8c50fe1865e80695a2fc5d8a3274758578d708d24c718bb12a063224a507d1844e8df0db26c2946d96a17a6282fc9333c38c5a85299e418348158f25b8eb2842b4598a50b335c718db19e0922746286119a25cc30971ce33c5992214e2945d85b1ce30c9b1d6166124508c51d62246d96a2dc990c308d2cc30cab16a11228c4e88d0512cce70c32dc2ac5b95e1b63e8469c60c32cc5b8ab1ce314910c333c11a618599ce2d4990cd16a38cbd02309e38c3d8ab13a39c5e94a17e33c4c8a51862d49b1ae3aca9)
(br 103
(k 6 16 0x8b1862944b8a31763146d8c11ae1462145b97e15a418eb09b0bb20c529421262cc4c8eb23c36c294ad1463ac558d715e304b1)
(br 98
(k 7 21 0xb713e718951521dc1b6408671ba3ac5a8a91c64d8548e33042245495a10230c548c729c10a7191e1ba156718eb1b630c7387d234384384a11c630c304e70771ba5c88f2642ac758b928c28c4d9be0891d67089b2bc112708e31523746f97e0ab3042844287b36c518e117e38c7596213230c30c4d88b2e42b46f91214638ca914e15a2a42988f1722dc811ba3acbd)
(br 102
(k 6 13 0x2b45087f1322147089b17a0f6618bf11a0b329c708c31ce2e4718a90e317a3847d0d7264c10eb18617e2b4e10b336c2e4af0af1ba548708e72f4b7)
(br 88
(k 6 15 0x1d6093304bf10a182738b91c62844e8ad0b937c518738c114a29c408b71d63845c89b12a6d85e853946304d709914e384c7)
(br 84
(k 6 19 0x2f45b8418b31362e45f88914a204468469b62f4538a330c2f45c8b73742841cc5c8e313a2cc509b6568d70e71ba2dc6f89f1b6126214b31ae608eb)
(k 8 20 0xad28435cdf1c639c488dd0990e70fe5698e1ba5b8509c23ac38c6e86e8a11ae638e71c24086b96a16a24c10a5589d106294274599ce37c638d71d65684984305e37c488e70e31be4289b13e5c98618636c384a51ba3ac8d08d142142738850ad374478638f227c1ac910dd14231c618b538c35c264e71ba40837c6b142374718d71365c85b8db1ae1866f8c724c35c6192e1727086d8c31c62743d8851c22d46f9123acbd09d18635c6384e96e37423437c8b0711e45d88138c7586b9425f85b8bf0e12cc5c8950492b44b88d0c338c5385e9ae0fe2f44788d15a6d85987f2d416e708851ce38c5f8c209217e2ccb71b629c6b8eb27c2ac5b89b1d62646d85b89b24c519ba1ce186708d717e374348eb10a234890e71ba38c538519ae3ac4194237cc1)))))))))))
(br 112
(br 98
(k 8 23 0x758cf0759463b87595a2d45983b8ad1ae1b45a95e2046585192a1d64e89f1321ce32c578a30b11464989d0e32b42d4b330422c4b8c30c327c738430ad29c39cb307b1f428c850f26c8758af1663046788b1ce26427c73897364910d91c613e6089d0b73ac4386088d13a1bca30c310e5c8dd2ec2ec24c971861823f8b3146166578a114e5f8db0c31c61b638c61926114588ad0a328426cbf0b71e411a498bb1c6408619960ee5786794e364cd0ad0a73644e8bf19636cbd0d9324334d1)
(br 104
(k 7 21 0x17a15e5686991e13c32cbb0f21a6428569222e42b48b13a2ac1a65696a21c2fca31362641724a8d709d2145687f05d8ad214cf04e8be5582b9420923a8b537c1462943c95e38c588a910e1f44188d0ea2544889b1322246f8dd33437c4e85a97e2cc408ad186244d5)
(br 109
(k 6 16 0x1b2568214af1961525b85b8f21fc3a89510e668b30b734c2ac46895162244568990ab224284a90a52ccdf0df1a6142498631c6264618d925c1b2568529be3745c8b317a34c6b93a02c95e2c4cd1a62dc6b8c3172364a3)
(br 94
(k 8 22 0x57830c771b4758690b722c32c2acbf214738758d613e2846688f1361265f8e725c14215e569121a4438bf2a425c6f88519a2845292a15a324378cb0f211e4f8c31562cc739760c622c2686b0fa26c528b30ea3acb90c108915a1d4d31ce6e8608b71aa21c4f8bf14a284498951d6718458bb15a24c548af1863746a8e31d621c254598ad1766f8599ce182669221aa37c608c917639c6e8712d422c30cd30951be5a89b09f2ec1f47109b334498b903b982578759ba588758d31be39c618b91561965d8c9093156668668eb21c5793a152334448a517625c5689b0cd22c5785d986374a70ad1be21c27cd51021666186192e14e5c8528bb11e29c9b0df334d9)
(br 89
(k 7 17 0x1561765685794a2546c85b8ad0bb294738a710e254cf0df2e43643c8df17e34c438eb13a6a8528811722ac5b8ad14624c4387592a39ccb0910fe3acc30550e71b4c90950ad2fc6f9821be13e5f88712229c698bb19239cb50eb09534cdd)
(br 84
(k 8 22 0x950b72846e88717e19232c324bf11a3542fc9f09b2942dcdd10e67821ccf2bc374658cd2246b835ccf10e28c5f9721a63046b9c615637c719ce0cf0c22d8b90c6134448df0e315e34c6f8b927433cc91ce35c5f8a32b43246996a15e2b4438a30f625c37cb916a264718dd0cf17232ceb0bf1a64085b93e17e738c91ae538608e317e29c488a316a19e6f8d70af34c7582f8b732c37c6b8cb2e432cc91ba5d8348bf12a17e5589d1ba15e4d89f1261be738d72c412a5c8831460fc568d713619e5d86b99217c4f8b119a2d4d9)
(br 79
(k 6 15 0x1621566085299e2ec4c8bf0bf1ae6984495a1a6538678bb14a22c5a8931ce648498cb20c3ac699ba13a17c5b8a730c3ace30ad16a30c558bb1be39cd9)
(k 8 23 0x35c5f8b50a31a62acad18639c39cb10ad1861f4648b51ce3f85693a3742fca10bf24c354648dd15630ca708b16218c5297208b2e4528d7106334204a10cd1724381f8c12c41d45f8b11a4162418a71ba274348631a62845f8d718216e304931dc2e44c95a0ee2ecc90659762bc304b10b11965685c9ce1a439cc905f1925f84b88b0f64c85f92635c6d0eb1766199e1a616e37c3d8931ae4588d10e3246685794a274738dd2242d46e89d11a35434c518bb2145c8ad05f88311e22c589ce26c2d4b71861f43b8cf13a354c138c1465c8ad11234c22c971361ae39cbb09b0ee618528e72ac35c6a8df32c2145a8891ce30ca70a70ad37c618bb0c332c71881334d906316a28c32c8319234c718930791a6618558ad2242b4518c9274294519821d637cb905c99e30c658cd19238c6986795a2d4304d71ce6c86a8bf1862d4698a50bf37c23cb92c495))))))))
(br 110
(br 100
(k 6 18 0x618428af0a9284658c337c2746d8e333437c4e88112a2fc5c8ad1864686f8c313e39c5f8b10c32bc6d8e31523348b08b2cc37cc117a09f37c2d8a931426426cdf07394625c5f9861862fc7d17a097274a918a6c8ab)
(br 84
(k 6 16 0x1726c8db18e14e688639d616e2b4529a631439c6f98216e33c5c8569a63444a8b11ce304d502698239c5188518a354578b719e38cbd0db1be38c738af19e294b30eb1be344598a118e36c6793616e3045c8af1ce5f8d7)
(br 108
(k 6 19 0x6186f98a1964c8d31a233c29ccd0339be6386f9721724d8518a717230c4b8d11ae33cb10b918e28c6794219628cbf0b91d638c5f8c71a656865828ccb2ac4589b15a4782acad1465a87187194635c628812f4608e7)
(br 104
(k 7 18 0x214b937c1e4eb16615a6384889e1f413c4f8911ce26cb50df18e204558339064383ac7910e2e49d0d32f43acdb0a713636cc10d30e72f46384e95630c3aca506911238c6d96a4a839cc71d65f8224b50691cc5c86d1062cc498811862f4569620b332c4c8871722dc3e8e7142166638539822fccd)
(br 96
(k 7 21 0xaa30c538738eb10a2d4750b322c508738eb1865b815a7397a274598d71aa36c7f0b334c28c6992e1d636c738d22e41fc4a8b318e36c6987b12e2dc7d07f18636c5c8c712e1ec7393218636ccd0e714e4886d87591e4689b0d5162628df)
(k 8 27 0x6f8db03c88b14e5e8ab0892b417a4596a0f230c3e8ab14a2d46988b12a2246d93a0672544198a16615a6d8b50c33145399a7581e4d315e3544e88709d16a6f8ad18a2f4e30b51263341c63c89334c408e70e332c32ceb0d32f43ac699b604210c5186316621c6788b0ce274668499be639320c338c39cb51b61c66686195a1863ac6d94e0b51327597a0d625c6b89511628c668871ce6386f86f9d6628cf2441be718d314e36c6787598e19e32cb30cf18a4683acc70eb37c5396e18e1d6698e32f437c7599a35c7394207398629c368951126f82ccc31467189f0df3143286196e36c6a8bf0c32d44186f92e204254578db16615e4585993e15a5f9d612e28c5a8519165e8cf0771c62cc2d48110612e468ad13233ccd0df166558d72c438c1dcc31a62b42cc9f0d32fc4d8629d61a62fcab0b31aa518cf0eb1a65e8d70eb31cb9))))))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 5 15 0x2944d9c635c5a87191e2b4468950b735438cc917a30c678db)
(br 90
(k 5 19 0x14629c478bf38c5d8b31a2314438cd19635c618b913e36c0b24e89b1ae23c4f8c51aa2c45e85514e758a9)
(br 96
(k 5 16 0xe307197a648c5122294678d71722246888d18627c558df)
(br 78
(k 7 27 0xb72fc6d89b0bf32c5084c99a1f44a88309b2e4568569aa1ae5985c94a19626cc90a92c433c8d0933142b4ab09f0752fc67887156619d62f4688a30c31362f4448990b92fc588d50a1314568d108d162658830d133c2fcdb0bd29436c488cb14a2c4568bd19e6486d8c317e2b4678972acdf0bf0bf1d65b86493636c314a109f1ae4b875956344e3)
(br 100
(k 6 16 0x29ccd0b32b45d8bd0bd21c37c568fa2344a85398a17e37c9302e96e32cab1e40bd3acbf18a2ec35ce31661b4669160aa678c3)
(br 85
(k 6 14 0x1727588d0eb2b42fce30990ea6f86f90e0a73ac9519c528890eb14e264598c516230c658a50eb38c790df17e31c618a312e3ac6d8a92f41e4718cf0b718e688a907930c91)
(k 8 22 0x6a8d718a1d63148d1a21d66d84f9c614230c6b8618b71624b8588d1132468c537c3ac1d65b8df18e344d713e10e27c499aa2146d8fe14a2c4688db23c0c53acd51c64a86b8e31b62e4618da1b638c688cd2b41326f8cd15a3547197e19a196758db11e2fc6b99e3389109f0529722dc6d86d93638c36ccb14e1726885c91a0a52dcd70a71723148337c0b735c5c8ad14e27c71883142668599aa16e628d13ac334688d71b61d65c8c71864a82b4eb2ec27c6a8db1a22e4618eb2fc36c628df14e31c658628db18e668d71122548f0cb0ea1967599e3c838c2fc5b88737c758ad0eb29c478f21c63ac8d05d9d62fc6b8df25c3ac8113636c5497a1c635c30c628d112217a2cc1f4d51a221c629722846d88f0a126c5285b8d118a284619ae6f81fcb70b33546b8b117a2fc2b46a93e1a23148f0d72542dca73ac17a758950b91a26f99e3348b))))))))
(br 106
(br 99
(k 6 21 0x658a11ae24c20cb317a3445d8b10b129c34cc53ac24c598d11a62145d8bf1224589913a36c36c588c916a0bf22c990a1294284a70a1314274bd37c3aca9067334678c1)
(br 117
(k 8 21 0x13e13e4e8a90ea244668a112e1ce2bc1fca112613c3189735c2742d44e9666582c8930a12744b8ee13235c8109b1262bcad0b315234c6f8971324a82d49f1ce2bc4d8ad2f415227ce716623c3e8ab15a30cbb0b31ae2b45788f19a4582c814ce726c2a44f0c92146987d0b32f42046f0530de324950d31124898a1962cc4588514a2a46984d98a2bc37c6992a2844c84f92e3345a84c8df102294568872ecb106592a11210a6099a2a4578579761a620c4492212a3348b09f1764085e93215237c4a8bd0fa2bc4c8c52c4a703389215e5d88314210e3a8790bb30c1d48b0bb23c5a85d8c32b4d1)
(br 102
(k 6 23 0x39c698bb16e21c5f8cf07126439ca11922cc6b86f1862243e8b514a13e2cc4489914221c4b891152324619be19e2a4ad0c336c408e3)
(k 8 23 0x254af0e323c268cf0fe2b433c5b8fa16e2bc5c88d0fe2b49717a2fcd31422c46b82446d85e93229c33cad09e22c52848952152418234bd15e29c498b9254d30af324438a139c4e86d8bb19e29c2fc5d9a62bc5286196a1762bc5a9c61b66285d9220911762ace314e5e84a8d71b65084b8a7106294738c51262ac448b31ae244a90528db2ec36cbf0c534c4b8a70e72f4438a10db2d4b10b50d717e438990fa2142bcb10d72a433c910ee2842645494e1ae468833441247182b0f215e2fc2fc8522c2f4c30b1284284912e40a46187d106224488551a62740a48f1ae09f2bc6b0db1263c9926f81867192a26c488d10e32e46286d94a2d4558a717e32438cd31122c46b8df0228e61622ec4f9521e45c85c9322243588112634c649ce1c62746f8bd102224588fa33cc1))))
(br 104
(br 115
(k 7 18 0x4f8db34c638b30851365396e21c5485f8db14e31c6685388f1b65e8598aa17e55820ceb33ca309f11e21c29ca511a33ccb0ab11e0be658b916e4982dc648d7152204659a63ac668ea0b332c3f83d12233c33ca30b32f45093a19a1d4488a117a2144792a156146758b71264c8658d715611e1a64a88512222c7518e16e35c5e9122742945f8d710650834c9f106204448a906a274489260ea2749930418249883192234c5)
(k 8 27 0x932b4338610e622c298710f6214448a316e32c4c8950b512a142568db1466088311a2ac32c5b8d712a314609a621ce319a2a42d436c698c92741e84a8bd1cc6b82288f1522443e8d213a35c2c48f2342244e8c91942f44a9262b427c244bd16e21c4d9c619a3247189d264264538e313e14e588b516e2a4b908f1fc3245f86711e2d4498d70fe16a4e85c92a6384588d16a0a64389b0552bc3f99e1622d41e4bd15a13220c4a99a274254d30991c64886997219a2b4418c70fe5b8318e31722fc4c8d3106538cf06506535caf2acdf06092a36c3388f0c11e4418c517610a668910cf26c648870db13e38c1d4cf0e32f4254274bd22c2148d0e320c5587f142192499be1b63245f86d9be2ac468b507d14a6787190e19e4285e94e17e6186099a5184285f8df14e2ecbd0bf2842845e99a1426388f26426c0ae1dc6295e5e8578c732438c8f0bd2343144794a17a4c8cd2b4eb))
(br 102
(k 8 23 0x5d8cb1861962646b9521725384c92a31c2a4c50cb17235c5e8891323c8698c31122e4ad0d323c274518791524884c82ec538be658c317a588568c309d17633c63946254a105486192a538b107927c3088108724c2b49d09523c2a46598a6085785b9361e46083d8c134c26cb10a930c42992738db17e2942ac32cb317a30c1b4e70e71ec19cc712e15a2cc8906d966528cf0890b12cc6798a1621fc448b319e5485497e18e33c589320ce34c598ad19e5c8639ae1ae36c488b9324df02e46126c3784694632c36cad0671fc0b9214db12632c5d96e0c22245d9321962ec5989717a19e4c9621b635c648cf1823e8678d71962945f8bb12a1ce3084f96219e3b8891665385988d0ea2c418c499ae0ee5185199e2e43e8953142cc6d8cb1326186b84996e324588e717e1664f83c99e30c3047d0e20fa2cccb1322545e93a758e3)
(br 100
(br 89
(k 5 16 0xad16a102136568b914a6989916e32c3e8bf0b719636ceb15630c36cc10b11b629c5b8ad1866b8bb)
(br 115
(k 7 21 0x14230c3ac268c123c5a8528638da2645c8b527c12a2e8be0c608522c538b512a478a91421543d06098e2dc31c8914e36cbd08b0389d6184c70f21b4658c31463045386386b34c5a8991525685b8a308f2b45c95e0a10c72b4d333c29c7597e15a28c6588511217a758bf186468c5)
(k 8 19 0x18e5b8378cf1ae2d44a9a62341545089d2b41a64e89514e1265a8a517a0aa5f85e8710fa5b8c3304e304998a2ec2bc588bf0b13144c8529766d8b50930bf314bd09718a234618b51ae4f84e8c517e2d4488511ae294a90af13e23c498d31062ec4d8db33c23c2f4cf14a2fc6b89f29c3144f8d72dc31425cdb0c52945a85799e08a588628cf28c2bca70db2245e95a17a1626284e93e33c5d8b509f30c2ec890bd284b908b18635c6d89f0db24c3589b19e639be17e37c5a8911ae24c4684f88d12a2f4cb09307d36c6387709335c5a84691e26434cab2b438c5686f97e35cb70e309f2f46388b1461ae588951b61ae4986396a17a55837cbd2bc5d9721c61ae498bd15e0e24785d9022444a88d314eb)))
(br 98
(k 8 21 0x548c734c438d717617635c5b8b326c34c8b09b1424b8698fa214e30d319e20c5888f14e32c4f8d70e326cb51861c635c4f9720bb38c4e8a314e25cbd15e24416a1424e98635c4f8b704593a5e87b0d32946785484e9324b86591e1664484a96219636cc706b1962cc518af1a62842c8b113e2d45d9726f81b6598690ea22c23cb10cf2f44f8bf14a6f86f8fe2bc5d8ab04e99610e548b10fe2fc578a10df2ec2c471902638a70bb0e332c6b87916a196558af304469ce19e35c4783f8e310a5b86995a0b735c568b510e1fc698b926c35c6088539c33c4992a10a39c6994e1f46187196619e156578e310a1ae6984b95a39c3e8c323433c24c318b935c5b8679462cc618d30b738ca50c106323c4b8870de2bc638b312a2e4294df0e318e5696213a24c578cf1a638c5587d0530ee0d27194623438c7395a26c408a72f4eb)
(br 96
(k 8 23 0x18e1863f83b8c32ec4e86396e2644f88516a12e28c5385497627c5a83a98e1764c9a614e2fcab0c724ce716615a35cb10bb17e29c4f8a51561ce588c70b534c5e83a9ae30c578a132c3e89b11a33c17e1465099e35c15e228d70cf17e3c89f1562746187d36c2a4cb0b926c36c890e72b426c6592616a1ce658d314a30ca70a119e36cbd0bd1ae418678438a709f1d4cb1a636cb10d715e2f4658c32cceb04c8af17e244459ce34c5b87d10a1ce4786991a2cc39c5489d11a23c5997a12217a294a31b62fc5998e1b62fc618d333c30c698bf16e2cc6394e14e22cad0ad19e2dc5d93618e2c45f8d30c31d42bcb90912cc184458830ea25c599462b46d96a718df)
(br 117
(k 8 24 0x27c4c8e31b635c638d314e2342649510a25c4587189509514230ccb13636c1f44397e1b6468638bf12230cbb37c37c5d94a19635ca30e706b30c718a31ae24c4d8bb2b4146458509ae38c5381f0622441ce22c5f8e333c4d84a9be1ce5984596e2942c4d70e329c4f8ce1c65685f8df0df2cc5b8ad13e1426b93a36cb50931ce5582543e8bf13625c528739b638c5a89318e35cb119e2445088b15a2dc698ab2a41be4f8db1122ec4c86592a31c2dc678d318e6b88b0d71ce34c6d8ab16a22c679521ae2bc4c88b16a0d635cb712a2ace30a316e39c6f88519e34ca503c96e37c5a94e18e39c6d86596e4d86f8e719e19e6b84d93e15a37ca52c4b903f89537c2a4ab0ba2ec578b312224c718c71422e46d8d30cf1be14e24cdb17e25c5c94626c3e82a4791421f4378b911a34ccb0bf0e737c638d30a336c990cb14e34c458b527c22c6d8930f225c738739a632c6f83b8c72a436c992b4bd)
(br 115
(k 8 19 0x37c4b87f112244678d71b62ec2b4618b70ab37c5f98e1421425185b9b627c294990892542acad13616e6b9a61a61a6284a316e408264d31be27ca90b714635c28cbb1be0a138c598bd12a35c5d89f132698db06f8ce27437c638f234c4089916e36ccb0db0cb31cb12d42b45b8990ad19e158a70c21cc4b89d1761222843d8249962ecdf0db1a6518678e31b62ec5f8cb2141766f94a0cf12433ca11c625c6d96a16e1b6518a912a1a65687117e1a66789d1c632c5d8ea0b71122b4529be2f46796227cb9)
(k 8 26 0xb70c7091214df0df32c4d8658df2b432c9f08d2bc2fc6995605f9722bc4689b1222a45a9c62ec38c5787f13a1c62bcb30df2d4518ad11225c5d89f18e2944d8a730c2e4d30ab17238c20c5493a25c5f8ad13e2dc5d8991a626c3e8a732c22c718af15226c5d8bf1a66786f87192214437c9904e9be2b4c30e32ac2444c8a50fa25c4e8792ec4d8c716a32c538b935c1266f87198e1c61566b8c711626c469861c6598619462b44b86f9721be5d8a716e33c5f8d32844097a0718cb0c71e4bd0b925c28cb50b90e614e658992ac52871942172598ad13e2dcdf05b9c622c4a8ad186204498a914e27c638b517e698699ae26c679620c72e4db))))))))))))))),
(br 117
(br 115
(k 8 23 0x1a65e8bf0bd26c5782f96623c2cc911422ac0be334bd2e42cc6988b09f14a254af13a16c478750832ac5c8a1344324688bd0bd28c2b483156284db09f1660fe27cbd2a436cc30b31961fc5e8a51b611e5486d8b3254254af0db2b46b8a12c4324488cd1be192578b91862846b98a1961965c8731862fc0aca31a6284cf0a30911625989f106182698c31b62f43044f88b0c134ca905f2e4a70731862cc36c9919a3145c8910bd1662546193a2845f8a92ec27c548d316e30c5586a94e31434c8719a13e4a8c912228c32c458b71222ac6f89d186598649b61b62a4628ab08a5d8cf1424484e8c51821666a86297623c5689707d116254b10d519e5286f88b2a469865972146354d11b618a2cc6d87b1462dc66992498458ad056124298710f62cc4288f1a616a658bf12211e578b71422ecc7)
(br 105
(k 8 23 0x31c31c688e32bc3146a8c71fc314850c721c354b30d123c2a4688b33742b4578b31224f8588870fa538628c717226c1aa569262a42a4599ba18a438a70b63042b4851d25282ccd51ba31c8d14214a374568af1425b8548b915a0b928c488c737431c7b1663441846893e13e2ccb10c91a2558a12f4768638bd0c33444f8e316e29c7697e14229c7186098a3b45e85e97e1625c8b733c2b4638569963a44488311e24438cb91023043b4718a62643b4a70991da38c8d0ad2fc2fc8b0e32dc599ae1ba2545888d13620c4b88513e2fc678ed18e1524388b12629c3e8c916e284db)
(br 99
(k 6 23 0xbd38c478b70d217e658d11422cc6187190e11220c950a135c6486f89f24c748db22c1aa24c911622040c8250c623c528b302b30c6d8a113238c5c8c90d5344354bd19e2b4af)
(br 87
(k 8 21 0x1c61be29c7d0bf2546c86798213a5c8b704890e2546c83a93a1dc5c8b73742dc33cc11b22cc4a91a1be1d4c90db06f3a46c8c91561924184a84a9be7187505f2e4344b307717e2c44f9ba1727097a1be2f4748cb16e3244a8d125c5085f8bd1923642f44a9b624c274618912ec194d107112a1d4329061762f46892e186748a12b430c30cdd1b21a26d8a713a37c224689922342f4e116e13a5d8cf142528ed0910dd3a4648598c92247088312e1925c86f9761c22f47495a1c22f45990e10e1f44e8a529c324b105e9c22ec8d0d133c3a4588cf13a2dc5992a3b45098a14e0d2324c50c3374234b3095344254588bb2943445b88b2b4364419223b40063249f16229c608a524c324568e90c22c48f076922558a10dd1862b45099615a4c9aa13a2fc528d91922b4304648d91662845593e26c18c4a9621622ecd506511a2dc588d51922845598a3b4d7)
(br 69
(k 8 21 0x14e38c5997a314364d514213e6182e4d1192284df0df36c2cc558b91a2354448df06b30cdd0bd15a36c6e8690ad07528cd91425f85f8a135c0be5e8df1d23144b8a5172284cf06097a3246f8bf19e284e104a8a51c2678d11b61866e8719622b46a8df0e92cc37cc90c535c931da0a53641926c98a2d42d4930672b424cdf16633c4d8e10cf18a4a88d1ba3547696e13a29c648a916637c1f47097a12a0ce21c6f8aa1d4bf05f1265a8389061be4b84f95a15a2344189730c6b82f9d213e5c85c8e112e2345696e1b22ccd51423b4cb)
(br 75
(k 7 20 0x1dc5d8d91ba38c2ec951aa1c6254ab0dd1aa568708850de26c648a71be6286f8d92c42c44c8b91be33c658a118a5e86285e9b2224678fa1422b43e8b716238c648df27c33c6a8c519a21c588e31be6185389915a37c5b9b617a3145b8bf1422646b8d51be23cb31da34467)
(br 107
(k 7 20 0xc61596e1b26287d1721d21f46a8df1463049f12a2b46d8ab0e90db3045b8a31322b4718d50952c42d47d02b26c38cdf2142744a88d2cc1b214cb71aa324418a51621f46286a9be0813146f8ce36c5986f94e4982e4671622cc4c8a71b25d8418c11322e42dccd15a2ec3e8df32c508ed)
(br 106
(k 7 19 0x192166478dd0892ac13e668e929c7686c8fe192528749361da4885997a13e324df0b31da37c950ab2b40d90ac9d093304b714209f37c539620670a72746193e3b45b8a91426585884d93a13a538a51ba17a6f80ac9d2dcbb)
(br 91
(k 7 23 0x2544d8e919213a4f8708df2cc16ca71861925684f9ba4989914a2346d838cc518236c314719721b65f8719863744f81586292638c6d96619a38cc91464283146714a18a2fc2d8c327419c2c89f2b45c8cf1466c86185c99a36c38cd91ba33c7491e16a3643644d89314e668e31123844c8c90cd2e4569963b41da338ad1be2ac468a51ba5d8608cf1da2b46c8cb126548a1)
(br 83
(k 7 21 0x158bd32c9d1061ba6f8bb1d23445c8c514a2ac718db16224c518628dd1b62fc3888511e264708cd19e1f4588e30d917a36c6e94617e24cdf0cd1ba2d45e8e3162658ce19a126688dd15218632c4093e05621c4d87b2f432c5996238c33c6894a1ba33cc51be608ed)
(k 8 19 0x2cc30c658ce1ac348568cb16a6c899176304718518518db23c1b64795626c36c588a52cc3642d4b321c23c5e9966e8518b32542cc5888d0f6284488c33140b3274cb0b330c5586890e254528db0c31c62545589b04897a6886198a29432cc91b6339be3b415a4e85712a2041864e8d11721ec5e9ba28c214468a31922241dc6f18626ccd01f2d423c748409ba10e658e30d938438c659861961d4df0cd324671da2a43344a8d11c23b45a8df3045093e071996608690ee2ec598d917a2146d8a50e31a20b11c64a8751465e85994a36c648850cb14a4486597615a2c4d919c2145e8e91122ec2b4cb18612a5986893e38c30c7196a36c9d1da284bf05a8e91a22e43049b214518d90e324c2c45189f1361726f87732c1965f83b9262346d8ab1d24a8a10e918232c5189f0fa2342544c8a91362f8df1425e84d8830ee2545598a02b2742544e86519c6d8a12ec768608e917630c588a302b2fc768a1294cf)))))))))))
(br 115
(br 111
(k 8 27 0x1c2374cb16e1962cc5287f1ba33c2c8690e23144f8a32d42446a9b62645686a88934c668598cb1c22941b4cf176394b90dd1660af2ecc50c536c2d4598bb13e3145c89732c669523a434c678bf14e20c438711562ec4a889083384548c51d21d24c8b519a5e82cc6d98a3745c8cf16e3346a85997a1724c84c8db2ac2e4598af34c32c950b929c32c9b1d24082f4990e52cc5f8559961724e8d311e2dc6d88b1363a4c30c516a2e46a8598db2ec5685d97a17a668b70c51b64b84d8b319a3145c9861962e4a51d2588598e914a20c3f8931362fc408db1c2638a1)
(br 105
(k 8 25 0x951da38c15a769661c63246a9321c63b4678b315632c458912242ec4a93e15a6381f4ed0cd224398b710a2643d8931763544a8519c66086786098e3b4304e32943047689315a31c224870e31ec3b4b30ad22c2647698618e468ab09f2bc6b86a9765483b4631022544984d0a31c63344d8e91221644a887224458ad0891965989f08933c3247498e12638c7689f1ae548378ed13e33cbb2d4244db0269b62ec6087f08d152334810af38c6185999e0c12a4ad14a5c8528af0d60fa498609ae3242bca709311631cab07d2446d8b30b72342bc668c914a5c9a218208a478b31061ec36c5d85b966158518f217c6182dc910a25587694a12a6a84c8d526c136518c11aa4086183f8ab13e22c951ae26c890c1136638a90911323b4ad08933c2241fc9911a2a44b8ad19e294b92f4508e5)
(br 99
(k 8 23 0x2c4b70b12ec388ab0f63846882dc8b17a2cc3a87110e394528af3242dcdb17e0a517a4d82aca53447688d19a30c5d8e312e384a306292619a2c8b3075166688ab13e28c2c4db1c6384cb0911b622c308710ea2545886d8d23345585e98625c598dd14632c1c4c92b42dc22cb315e224418950b30e11622ccb519a4e87092e13a5d8a30cd2ac12a4695a0e10f65791e116384750912fc23cc33a41c2578ad2a43a4648dd1c21565f8708f61923a4709161ba518708c52945e82fce9186568ed0650e120c628c310e13a4988515225ce3093344324618e31123848f0b51ba12c164871c625470996608a1)
(br 109
(k 6 22 0x32c17c408b913a13a2495a17a5b8a510a2ec438408ad1ba2ac52946728728cb1862ec718791a2458728a3224508bf13e1222a46b8a11862fc8f0e52bc6487f)
(br 89
(k 5 14 0xa7162384b717e30c6485699e2ec2b4688c9152659ca35c6a8a1)
(br 114
(k 7 23 0x29c384ab17e192384378bd27c29cc31a21a2528b5304304648bd12e2bc7091e234508cf1161ba15230c5f992182688bd19e284a312227419a618cf14228cad01d4e10c65189115a2f4479320a32e4588a516a24c558a726c2f4458b1182384304bf1562ec4e8c314229cb70629522ac1848f0b52944c89715a2745b8678bf15a5185a9761024d85f88111a2b48b053156254408cd1362344b85916e26456879244cb)
(br 96
(br 80
(k 1 0 0x0)
(br 81
(k 6 15 0x7f0cd2f45487519617a3b46894e0a922c709c614e04a719260c63b4990791ba5d8334ed2242d45e8cd10e4f85d8a930c6b8d5)
(k 8 27 0x1263a4428c91d41d4870722fc718a516e1344c8718cd31438c8f0e31962b45385798a2dcb106f1c62fc6e8a716e5d8718c527438c658ab112768d70730c329c3a4718dd2ec5685b91e09e668479565e84e82797e3346b9a210a2a420cbb17a3441fccb1c635c3444e97e1763d83a8b115e478718e12dc950bd0d73845f8b71023b40f25d9aa18a23cab1ba11e35cc30c506513c398a932c2a4258bd06a3a4d10a91c63b45e8b7324384658658a91fc478bf156569160be19417c790b91266a8af0991563145789511e24c5e9a217a2ac7307f21c3445f9d21a26b83f8bb1962fc368a915623c5e9c21966493e1923a45e85f9c60d627c5f96e1c26b84599615a5596a1c63a46285e89d384558a70538b92ecd515a0f2194539960e61744f8ed17a264c90ab186384769ba14e30c709ae34497)))
(k 7 27 0x24c27ce9156374468e31a230c0ac26ced16224c568a72dc1562c47912629c24c671c6314cb3345f83a4618dd1ae3147088714e38caf17a33c2183117e0f4248850ce1e4bb1420bb32c6e8b91621764d8b70cb344334af1c2172498c31c6294508bf2740cb24c558d118a3b45e8a7112112618c93346e8e11c62945d8d71422fca90c516e2a4688d714a33c19ccb17e2845d89d2d416a688d515a2fc334c91ae30c708cb14e2a45d8e31425188b))))))))
(br 113
(br 105
(k 8 22 0x6e85d972254688388a90bf3846e8cb1b21666885d895304394b91ae5b8498df18e394870af11a15e1f4df126394b107f11a6285c8b50cb3746a8b718e29c7286c9ae1266f93216e20c6a8b505f2c4374df17e2e420c6598a31c7294a1be354588c5087374728d7176558658a31ae2fc5384a96e2c4254df0c531c7293e1ae07d2d4b71aa3945284f94e31c5c99228428c548c10c12c45f89f192284cf043926374508ab10a24421c508912c437c950b30872c49f0c1324ed)
(br 99
(k 7 22 0x5482448b1823a422cbb1b63943e89d0ee5c8468bb2f436ca50e917a1f41ac5d9222b4548a51b65a85a8bd18230c448b90c121c6786094a2a44e95e172234528b30973047288f1d236c4f8c50cb2f4bf1b23442f45c8830ca3644b8c51a26b84985c97a0e635c8f09d25c3a45b9222942d46f15a182548d107333c6c8bf324508e1)
(br 93
(k 7 17 0x1b23544f8e50e12341aa20c952bc5f85b85397e3846295a10a364d70c30af384518c91ae2ac4c97a374186608771362e4568e11ae3745f8af274508579da17a364b50268af1661dcd516a16a5e8ad1621963785797e3a4509be1be2f491)
(br 111
(k 8 21 0x106528d119e3a432cd915a04a8a532cdd2c44c8b30af3542dc6a8d11d233c3b89912a5e84b8dd1562f415e559aa2cc7497217a1a2578a710a2cc4c87b1721126a8cf2d4344418950ee3a43f89313628c428a713e21c0aa488d91d2274b70fa25c479ae162162558e51261fc394991022a43749f12e17a4386a88310e1fc3e8f216a4d82c8b116e3945492a3a43a4d730c2f4618ad10e2dc348478872bc5385c9961624b85888d1ca4a8449ae14e2acd90d924c1ac558912642445c96a5f8a1)
(br 108
(k 7 16 0x871ca13a1fc971c21ca5385b96a23c28c478459961e44b88114e6e88d0ab1964f86584e9922f44085b982374688b313e3849b0c50732dc6485b90e2645a84597a192588db1562ccbf06518a394448bd1462545288d35c2dc658d512610e6489711a36c518b30ad0fe224468dd0ee274234e51b625cbf0bd35c1f4b11c2488a1)
(k 8 25 0x4b8748ab1121f44b8a714220caf13e2c44382689d0d52f44988514e5b8528a128c598db0d535c3745197e12a2fc284a716a6485b8bd1562fc4b8a115a628438af14a152558648bd244568a11326585e85f09116a5f89b13e35c5385792e1f42f48512614e4e9867287f08d1ca3b46a8538c30de5c8cf0ca3144c8418e91b60e6588c52d430cb30c332c15e32c8d21c14a354af10a3b4628990f61fc438f2172394618a911e4d8598a51325182c45196e33ce109518a36c538cf0ad18a4389d2fc32c618e517a0b67688b1aa2fc04cb70b728cc91421961b66785f92a30c2dca511a2cc36c618b339429c729aa1da354678e92bc1c2518b117e628d125cc1))))))
(br 111
(br 99
(k 6 18 0x1921b6374678b91da3146890a1926b8bd1963848b0860c92fc324d11ba2ac5e8c31963b4468b1166162344599721166b8e1274508e9)
(br 103
(k 8 23 0x5289f10e25c4c89316e3246e8db06d99262820c99102568950d11ba4682988d0f620c2bcd11aa1f44589f16e2244a8933843146897a12e176578b90bb22c6688918a12e6985d92618a618529ba3b85e8851ba3644a8e112636c8f0af1b616e6886e94634c4786e9761a25585b99a30c9b0db1362f46c8b91021b65588b11e2d43847b11a1162e4559a21b63849f0a33746a94e081334578a313e3844d86e8a32ec7284c9b630c384548851022f4ad2cc384648950c93142748709b2945e8c307714a5c86d8548f630c5c96a658e9)
(br 85
(br 109
(k 5 9 0xbf1ca3a46c8b70598ad1e4438a13344c8509a6166284d5)
(k 8 23 0x4f861116274448449da2843746b8224cb1ae5e85a845972204489da17e498768e51c22dc9b0890af2e4698c33545089619617a2a8b736434c2c4d11ca30c4e85c85c97a30c6984595e6a8689361ae2fc930b11724f8268710d22244f8af16e204bb0b137430c2f4d33b42a44a89f0b53b44b8a51ae394cb0bd0a932c688b71262fc358c33645087e05197a688a113e3641acb909115a284408519ae2f85c8bb3b43445091e26c3b4b50d7374650dd0b93445689b0d124c698ed142364991d217a1165d8b91b21a2568c31ba1362e46e9621b23844987932c4b86e8d516e698a10a114a2ec618b510a25c699da3a47f0ad0cb2f45b87d17634c6a86987b3446e8990e11aa344698991ba2d4b91423a4a705c97a0a70ea3c99634c6a8bf15a30c4c81e4e10ba2445c8a911e27c619b224c6b8a11d26686185e9723a46b8d31c23741d46e99617e2c46b9aa284b3))
(br 110
(k 7 19 0x284598d90d927c748628e926c4087491a2742c4748d922c2c4a70a32d42846c9a218a698518a70870871f46296223c508d11022d4599961662bc508b509b3445396e16e2cc658991d2498699aa18a2b4598d90d90ee32cb11aa2bc2c4a30d92e4c3)
(br 106
(k 6 19 0xe10b31063845f8af1b214e4f8c90af2ecb909f1a64984f8d326c2ec950751663344f8c911a6d8d70599523643e8b91b62ecc30bf1762cc5289b15e27c6b98a1722645889d0fe2a42d45c94e688a1)
(br 92
(k 7 20 0x518488b11925e84689d17e0d62c4d307b29c22c8313e2a4d11da07b2f4c50a717e28cd90af1da234b30b112e17a64822cc928c3b49f15211a4184397e334689962d42bc658b511a1ec5487f11217c598ad14a5d87284090a3246588f0c510e2a417c972f42f48d1da17a568b530c18c588611b21325189d09917628c5789d1b232c3f9161925b8b3384748a1)
(br 78
(k 7 20 0x384688510af32c4686d96a35c36c6497e15e628ed1420cb3445097a1622b47689f1421426b98634c284618c917a34c6d96e1b22f45b89515a1c4728ed1a628430cb114e1962645b8a11b2314568e536c708d125c364658e116e34ca506c98a1b2658ed1c236c508d32243146986d99635c32c628af16e2b4378e51b23b4c3142598e9)
(k 8 22 0x6c8bd0bd2b4668b71a23a4324324db1c23b4224cb16a16e324314bb15a17e6d85d8cb384728ae16e36ca70db18a4d86c8bb19626c538b71241ec448b10c63844d8a71ca2545b89334c748a12942145e8af1b21a64b8930a50f22dcbf19a1d26b8748b72344d8468af13635cbb0bb18a35c9f0db2d4112768e11d23284488d0ca1526289f162364cb1425985e8a3132364698e921c264548c515a36c4d8d91623a44689f16e284c305e9963445083d8d135c4c84489b14e344508c315a648ed0c336c19ccd0c91a2698768488b53142846288317a668d714e18a5b9660c33145086496e1b65985e99a29c688d725c15e628d715a2846994a3a48104493e11232c699da0cd2cc204c9176394769b619a5f86d9b20bb224d717a13e36c3692a1662bc5492e2847486d8bd12a1f46489f1423b46b8e930c2fc6b8e11423a44f8b53448f))))))))
(br 109
(br 99
(k 6 26 0x728539ae0ac20c3908311c4989512e14e6e8cd0e92ac578c90e62944489f1622fc618e106e8e128c394cb1aa4d8418e91c25b86b8af1c254822ce915e35c6489b186374708fe0873a4628e11ba394d3)
(br 114
(k 7 21 0x2ec20c508dd1724c87314615c4a82f46c95e2846e8cd234234528d517a11a478851161b2538cb11c3747b0a72c4598668a33843046589514633cc50cd17a21c628a70ab32c6b8a12a43845393e1c219a3c87090625c558af083156658a710e2345096e1962e42e4cd12617c518a90d71ec5885b8cb1322a4c50c529c6e8a516614a2845899e1c235c508a30f62945997a4d82f86599a2f42cc608cd0f22345295a27c1966692e1723785995e29cc3)
(k 8 31 0xa90a938425c8913a2045c96e17c598c31561ec488930a91222c4598b91562044d996354508658af126284ad0e11966e99a19a5d8384b70ab3b4508c91263744c8cb1d24382bced1762846487b10635c4e8dd1c23a49f02bce11ba668791362844c88f11a678578e118620c6b8d517619a6589917a374548e9142518bf1160dd18a2cc5d8a310622c5e89515e35c2e4cf13e25ce91a21f4478b704695e0f22bccd172284418bd04f9725585e96276899186608a70d517a2e45d85e8e12cc112768e12641aa7485e9da3845d8b31dc4f8214e91da5885e9561da6182e48517a3046a97e0c53a4618bf11e2643a4c11a2354930852dc508518519da2dc748a12bc649a60a53845687097a1fc438cd1aa26c4f8811762dc2b45e8d512a234498971a621ce91422fcd9)))
(br 107
(br 116
(k 7 21 0xed14e10c4787b19624c0b5104589222acaf18663881142344448bf13617a12e458770d221c25c618832142149b08331c5184f84a906578418ea2e45f8a130430c1fca50ae1744789f075116468639261a24189509f2d426c9d1426c85c88b14a30c5f8ab12a2d45196e1ba2745b8b51aa30c568ab1722fc990851122545688112223c3d89313210a558b717218e3447689525cd3)
(br 105
(k 7 21 0x2f4458568cd1021ec9310e1ca5c88316a26c394708b932c3845c91a17e3846887f18a20c3d8872543b4728e12442b4489861561666e8e51c24c8374ed1c220c6590a1ca3b43b4c923c32c628b916230c6e88b1b2394709121b2608b7)
(k 8 24 0xc3214384cb1a22f4438a114a29c16c5999a1a220c2c4d518215a6181e4c314e2fc668b51165e88f0d11861262fcb91621aa5590a1162d4cb1427286189b1322fc20c4d871132274e50c32cc334a711614a3845c8b132c508911262dcd90659823b42ac6a8c111e254658a1394384d9192344970458709822d44b8bf364678ab0b90bf304458cb15633c384b1394364b316e162768cd1aa284a30850459c26c8a11963545e8d11663b4668fe09f19e2c45e899156728669da26c3b4708c9162658a10e51966a84b8ad13e26c4c88f172114c10991da5b95e0e5354608af19633c12a729622ac528a716a3346287f1b21261262c86319e36468877196294e10e5162344669da1da5b87297a3743b4911425d8568e51ba3544586a9a23144189b0ed2ac658a1072986608d91c2324c7)))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 8 25 0x16a6c84f9821843588b0c116c1a4b11461823e8ab15230c19e31ce91461f41ac890529d25887495626c93093334364c90c11362b4bd0e919a3042545a9b21825e8c91dc3245e9221d21d24d86b176324af0e90e92246e8970ad1d2488628a7112598749560e92acb109f18a2b467897156374c10c13248514217628c4a8e90bd2b42d4930f22141c4498332a4254748791866686c91617a036568c30ee2bcc91424786e82497e314558770712245e8cd1922845d88f0d910a284c105a9162acc72642f44089b1d229427c359560ae4387f0b218a3b85a85598a4984f83e9124c8bf09314a31c5a95a284cb)
(k 8 20 0x2345a82e98e11a6a830cc516a31cad05c9262b48f02f95a4b8364469aa3143b86a90a27c4d09f11e6684f87709f214548c72fc35422ca514e19a4d85f9061522944591e13e5899e19e2ac4b8a51b25b84a85898e33c5f85d99a16226c4498a19a5483d95a18a5595e2841726688114a22c4b8bf0fe284cb3a4598dd0c316e22426c6e91e1626a86a8be1525f86e95e21c2ec7f19217a3447b1b21aa5383744d97a29c438d11b24b8688af0752f4648bb1b229ca505d97a3746a8b517e2c46c8a72cc374468c115e23c364ad0dd22c1d49f0b32946499e284e1)))
(br 103
(br 116
(k 7 20 0x3743785b14a2b4418c917627c5084d97e0b72bc4f8bf1a24b8b90fe07b2a42ec578bd17e3244b93610c5282d8932dc5099a30c5385489317a3445388b0a72bc5885798628415c4999260824cb90a9214578a131c2fc618af1422c45c87f14e27ccb)
(br 102
(k 6 24 0x568c50c52bc20c9b085254368730c124c1cc691ca27c304c91862cc214579620d22fc648ad0fe27c618811764c8a10a1354214499ba1c229c5989f1022dcd91722f45a8a3)
(k 8 26 0x17e21c5a9da1e4034ad1562543b4c91426c8769462945889b0ed1b2324658a30de2c45f895126608d11861ec57827c1e44e96630c468b90d52c42b4a71426c8af136214528b70b105b0f25f8c914a2bc56982708519ba19232c6885497e22c32c4490e17e468dd05199222cab0dd2dc3744187d2646286c9622842d4598a31565684c8d9192224314a31ba2ac498ad11a284af0c51da2fc2dcdd1a24b84f8ab142344578b30a12c49b0970ee26c5987691a1965f84c906619ca0d909e254e117e2c4428a916a3145b89b0cb1c2254478bf15a344c10ed136518dd1923f8214599c22bc5e8b518632c688a117e2e4648d902748516e294e110228415cab09b3245a89f14630ced0a53546e9761821ca688a9162364394c91422e45e8a718a384c7)))
(br 101
(br 91
(k 7 26 0x1849d1a224c318af16a21c4588914e136274558c312e2d4d93a4364a90e92c45f8d50689b22fced08113a23c538590fa22c2fc569b22cc3645986716a2fc228e911e2f4910c30b2498668f21162cca9394156234668b912e748d91ca6384b8d91621d2668a916a224bb0b317a22c478871362ac688c73745089907915e2ec448b914222c4c8bf10e708c9)
(br 118
(k 7 20 0x1b23443f8d518a4b89916218228c4e8af1ca3447491a1b22b44b88915e14a314c11227087082446d1822cc4e87f12e6c83a946204244e518a1ca6a9561723949309709d172638a512a26c518e52fc3a45c82c4ab0e923c5f9b22446a96a14a14a7088d1622d4384c52ec1227288b16a1fc4f8b111e618a1)
(k 8 25 0x1762fc7d24c668a50bf14e224ab13621c194c50d52b4e517a2846e87f17227c0da6c89514618a2bc6e9821b24886c94e23c314688d9334334bf0891b229ca90b318a4982444b89217c578cd1ba2fc568a91165d8871427084b84f8c50952f45d99a19a2ace509f1ba394911520bd394468a929c2ecb90cd15621c648b91ba47810262895334334e5089324af0cd04d88d1bce513e13e4e8872fc0ce4786294e3744c86695e2e4b508b0d92bc264b512e384364ab17e15e5488f31c509d204695e1c44a85e97e29c2745e90e152628578cd2ac2cc558a512e2bc913942bc2bcc517e708528c118a3b87f0af17a2fcb50bd23c3649f02948d0812fc418ab394e90d935422c668a913e3246a8d11825686c97214e314dd1426180fe1544d8a917a294b51562fce918a2e4508c91a230c568a7146374608cd176364b1)))
(br 99
(k 8 19 0xdd19a2cc1bcd111e2942acd51421ba1325c8a71061766a8539822ac439921aa5f85f8b12342c4648bb2f426468986728d90b90d53743f8a512a2dc4986e8931466888d03a9826c860851972364b30a32c43048309d1ca5d8588d130c3045d8c31623946c9567682ac4f84f9262345f9ca0ee4e817c911563045888715a2a41c4cd0c52dc4e95e1ca2d46184e86932415e6a95618a4384997225c8b0cd17e2a46187f13a22c28caf12e3648f142748e1)
(br 97
(k 8 23 0x14e6a8b50d5274354850cd1fc488669762bc5689916e19a2bcc10a31821823a8a116e4f9c222c23c314308a329c4b8469aa27c146629222bc4288716a2b441825c578ab374568a51a26086c96e2fc508993a41d26c95215e16c588428d515e2a4670e62443f8b51462ec3b8811422e45588b3b42bc5585f10a1cc688408ab28c5686894a07b2ac8708927c498124e915a598568e922c17a7488114a24c5705e9463245a88317e17a3789b1222ccb90891722cc990a31c23a4688c525c384648bf12e1a4468a51b22f44d93a18a3645a8a713a1ecb709f07d3845e86895a324c10559822b4348af0e12645e8c5334e5)
(br 95
(k 8 27 0xd52cc4d8991462ec13e4985315a1c25988b1aa204c51722a44384f9561aa5b8a114a29cc11920c5384548bd16627c6a8ab3346888313a36409f14e2d4c124c304c919a364418c515e22c3843849b14a2745586485929c2e4b53543048d0d52f4156609662a43743e8158b93843748d1363146a94615618a6c8549c21623645e972274468709665b8a13941723e8c51323445d8e10d52ac598850ee1ca344628dd1aa518a110e09d3645889710a394548a51663845096e1722c4408bb142384ad3b40f23746a8d124c4b8a31122c441819a4998a3747098219c7289d15214627c378550e51c44b8bb1aa20c4d84089b3b43f8b91c21ca548b1214374668d115a20cbd0e11823746a8e50d52ec488b12bc126394688a917a274768891063845199a5b8374578d51267294e18a2745e8bb0853545c8a91c237459932284e9)
(br 118
(k 8 21 0xc106099a3946e8d928c4e8d50e119a25c4c893106748729221ca3246a8d912a192689160d527c354dd1121c24986c88b3a427c5c99a254304d126c3746c80b9ca1ca6a8518d91fc3a4729c21b24c95628425c3a46086091212e6289510629c4899a1727286c8c1384224224c106c9c2568b90c1354489920852b43a89d14e6e82bcc11ca4684088512e27472956284b308f09b304598ad03e9b214e1cc5999a244568d1162648668af1b21cc458ad29424c669aa1b24e8608e128c324dd0a30e10bd3a4498b313e668dd1623945681d98a35426cd91a24b8244648e91466c8e50c93544a956192344608dd1c21c2304b31465487289314a2bc8d1425b83443990a364498810c119a578a91621a21d2708be19a5982cc579c2468a105f0a116227cc13241ca5b88d12a1824f8d10be24c509363741e4418e51623246c8d11ba0d1214e90e12b45092e1ba5a86085a8e13646289d1ba394a50cd244bb)
(br 116
(k 8 23 0x708cd0e11dc2e4d5192374324950873442d4204971aa1aa728dd26c1aa578b514a2e4708a31ba244a706c94e26c688870af3247088123c3646e9522843742d46e93625c3343494a19a3585c8bd18a418068b900d3748f16214a0ee2f44c89b334d10bb18a708669920c92f4458910bd384628a51462d4548dd14e2ac0f2668c51462d4d9162448a12dc19226c708a517223cdd16a2045d8831b23443942246f16a344cd0b5314314990d919a6a8478dd11a5381e4498b5106668970ab3946a8b106318a25c4c88d2e4334dd1c24f8648d909b16a3046299a2447289909d1ba334bb2bc36414c4d87714a0964886f156668e11a23244496e284b3)
(k 7 21 0x3341724b8c13143049f0c514a2e4a30a32d429c6691e37413e608c52dc3246a8c50609c2254598c90b91924789f1362348509f1c211e6488912a2cc5687b156498dd14213627c6a8ad0e6374334b30e12645d84c98a0693744889b0b3334d113a1a23746a8c52c46c8498b319a1f42c4d51b22f42f4e113a1b22f4c52e45096e728314c117a21c4988f16e17c538991223442ec508e13944e8344e13342ec469aa1aa384608a11a2558c91b2374af))))))))))))))),
(br 116
(br 118
(k 8 23 0x508ab364488dd1c20d50ca30cc70cb3644c8a11ba1b24496a09f0d230c5f89d2ec27cd32941a46a84c88d1c2638bf13e1164d88f2e434c17e2accb04224c6a88931c5288f0b918e2dcd90d91a623c6d92e5886b8d316a23c458dd12e224528d908b2e431cd50db1b24d9521a61842188112a154488b116621c2ec9d17227c6d8e1136568bd07f1522dc5e88111e2245798a176688578ad1ba2e4438a109f1c2364b30a12945e84394e1422e4cf0a50ee27cbb0dd1422d4708ab26c6898217a2bc4289d11e1945a8c51262645c8d512a2c4c9025c4c90257883073284284b3067344214c10e114a28c5b8b52ec2bc5d9920bb2bc9306709f3049b0a534ccd)
(br 112
(k 7 28 0x5789914226c468a9334718d118a36c3e89514a19a3385d8dd1ce2bc718db1664e85d96a27c19c930e315226c4b89d13e2ec618c91fc4585d8bf15e488b10bf1763746a8b31b62c4619462e424c718a317626c6e89f0af2d42d4b314a0a52ec718dd25c2fc7f0e730c2cc9d0b3254649820bb334528d534c34ca7)
(br 110
(k 8 22 0x758b309d3343e8e51b21626085e8db25c3ac314d92ac304bf17c0f43943f88b146194558bf18429c628af1162e4eb03f8c23ac4590a1ca3e8608cb364314cd0558853ac728d90fa35c99114408628a713e2445189714a3642cccd1b62f46b87299e354334cb24c1d64e8e515616257857946324508bd2dc08a2c45e88b32c6d8912d43ac5f8b7102334678971223546b9520d92f4628b30c22142181112a264338af1d6304538cf10225cc30bd09b11a608b916a354648c30a71fc668578d72a4ad)
(br 102
(k 8 29 0x182408770c11522fc718419aa2845e823c81072064488ba1523f84d8e31c41dcc911a164338c217a2cc6392a0a124c648b912a13e4688a1a426c25cb318e38c39c508e513e2bc7197a1462bc630e31fc5488f1bc2ec2ecbd1562bc6388915238c38c8d1f42a4a509b09b2cc648cf1123ac5d87f15201a3ac4491e17a5f8a52dc2ec2ec6317e18e4185692613a5c88d1560f6548b70e526c719321ca26c548a114a2f43f8e31760ab394931661522bc7103e96e264598a1274cb09910a10a4087509924c1d8630ee28c284a911a254729a60b313e338e315e5a8658d31822243f8a31c610a5f8a50cb23c488b31d62d424cb70cb2bcc508514a39c254cb17e0451964f9421ca4c827c8519639c228951424e8738b70d25e85995a38cd10891322cc688c51362547388d1aa2d42acbd1521962747f06723cd9)
(br 100
(k 7 27 0x11a2bc4288b0af2744b8b113230c2745796a2e4234a70af1b6278ab0ab13a6a81c89d2b4c717626c628a50588d52bc4a8ad13a2ec4d88712e1b4659d615e5e83885696a30c21c8d13a33c5d85a936608608cf1ce2344a8a51322e44e8ad1ae354328b718a3e86288b17633c738a71861f44a8bd23c186378c71021764e85d0cb25c2ec7d0b313c5e85385998624c5083d12e2f43e8bb2bc12a6289323c17cc10a72ac26428cd133ce5)
(br 98
(k 8 20 0x5b8b903694a2445c8651ca2dc5f1122fc31ce70428a22ac1446997239c370d317e24c568a90d322c2fc7f1aa344518b71ca438538c716e758698c10e52e4448d11660e31fcab0b73ac739360d534c2fce516e20434cad1663acc30d10428ee14e499a62f429cd911226c34c688db21c618619ca1a6354619d60a734c718db10e2fc4994a1265b84e9ce468758c31b62fc498cb23c34c1148d1622f44486c91e2cc34ccb05f2fc32c6a93a304234e72bc39c2ccc71c61fc6186c96e28c578cb0e31ce2445c8cb23c30c5b8ea1a22b46594e36cb5)
(br 104
(k 7 18 0xd30d32c44f8a3122394738cf07f19e5486a8d32740dc2ac7f2b42941424f8cf15a254d712639c3e89d1c66087287593e39c6985694e1fc2ccd516238cb505a9aa33cbb0b51ce6582083b0fa24c7589907d2ec4e88f1b232cbd0364a5174468b313e2645e8bb1c633c4496e18214a3f8e70d3234518bd176354bf)
(br 90
(k 8 20 0x3a8cb09218e5b8a702928429ca90d53945d87397a1d6364728728eb32c538b318613a638d518403c468d52e439c6b8e514e3544494a0d731c5e8d91ca39c23c284ad1ca69822cd71aa4684f8bd2ec12e35cbd18e6588e16e31c274cb0c734c35cb91ca16e3f84d8d72b42344d94e0c724c388b935439c6b8e516632c8f17420c6a8d314e1ce5d8b31ca11e6584c95a488db0e715a0fc5287f18229c5e88f1aa28c588db38c31c2f42dc9d35c518509b230c478d309d39435cad1c636c950cb0931c62dc4a8991962b4c71822f4478e713a28c2c4d31b236caf)
(br 94
(k 7 19 0x518af17639c29cd514a17625c990eb2a43e85391638c6b8c31121260972749b15e2ec5285194e38c558619ce0de4f9821d62fc5c8a5182728b705b9723ac4a8a709716e26cd704530c479b21d62543acbf12e2946b8b91862accb)
(br 86
(k 7 17 0xb114e3946c89f0d91ca10e114c11d64685c93614e5d8538c11361365d84d8de2fc610451ce2c4528429722fc478af0cf24439c63942102354bb1ca6986084388f33c5d86997e3642fc409b635ca906f2cc1522ecd314a09231c5d9821764486990a27c598b11d61fc729861a631c7280699e1ca5285098638c6d8d71622e47388713a36499)
(br 82
(k 6 17 0x35c274698c11ce284cf07b29c5583b9761826d8588bb1d66a8538db1762c4931661862cc1626b8a11a65b84794e3043048d15639cd91c60ab3645d8e71ae33ccb0619963546c8eb0cb25c38c659561d64c86c9722c4e5)
(k 8 19 0xeb05b84216e4e85b9ce2ccc713630c254d30e725c38c34ccf1662fc6590a1a615e679461ce458274eb1a636c274698cf1ce38c5398e16233c698db0da28c5397e0c71ce698e31b630c458eb23431c678eb1a632c851ae54833cbf0eb2842c48d1221525589713e24ce50cf04d0ba19e538831ce5484093a1865f8759660bf34cb11b614e498698bb0831a65f8639861764585395238c588db26434c9535431c35cc31aa2a44e8e50d714221c418c31a62246396e2ac738bb36427c234234bf162678a711619e5781c4db13a28c678b11a630c539ae12a274d90d71c614e698c339c186274d72cc26c618d91d67298213e2dc38c8d17e2ec5186789b34c5584c8b71a66b831cbf1ae548699b212e38c6991610a26c5f88f29c33c5d8c139c34c5f8cf13e364d509d0c72845f8d9394b9))))))))))))
(br 118
(br 112
(k 7 16 0x2dc568990ad2e4468891222cc529ca15a4b8618af1664e87296a0ca27c5189b0bb2b4468b11122845e9b216e2ac4b89f0b73946e85d8b33143147709b11a5186294a2d4588b904919e5698214625c6185296e136608a717e284cd)
(br 110
(k 7 22 0xad1b21e4188568c211e4285b09b10e24c46946274528619162ac2f46789f192294910d9344244810d9284628d50ad0bd28c718b91923443545698e4c84c96e1b25882f44c8d528c6888d1a615e10e638d30d2224629221125b8c91362cc3244d95a2c4c1)
(br 108
(k 8 23 0x30416e508cf13e2c41e4ad2fc26cbb12614227460906136468bd12a0e621c284c115a12e378810ee33c284931161664a8b10992ecc909b0cf304588a111632c4c88f126698639a239c3042c4658e51824d85f13e34c438951322ec518e72ac0ea4383a93613634ca10e639cb50c91a61fc4b85095627c6786a85399233c6589f22433c8d15a344638e724432c2ecb71a61064f895156274448a90ab3445a8e729437c5183199621c678b30cb0a537cab0cf2f46888d12631c2ac5a98239cb90224b726c2fca113220c1e49113a18e588a51a22eccd)
(br 104
(k 7 18 0x73334334a31522ec2e49d0af204478e31aa2ac2bca515a1ce1ce5585594e1bc284cd0e723c528a915a19a5c8528fe0e64f85b9361762148d30410e2a4e70c619a4c8c302f12a558549720a92fc488cd1d45d8d715a6384e83798e15e6a89f18226c2bcb911e2246285c946728c9)
(br 100
(k 7 20 0x6a8df13e1e44886f9a60a71cc4188b3046b87196e182678458a91065f8588a915a35c458b519a2e45f92e2f430caf0cd0873047286f1a61824b8810d32b46b8cf2cc4c8678589ca2e47385b99a2d416caf0b722c930d319e142608851723341e4608e319e5b8bf1aa16e25cdf26c3942c4598af13e6088b12e2dcab08518a2dc6686f92625c4e8b518633cbb)
(br 96
(k 8 23 0x5b8658cf1be314458872ac6d84d9662a42444d93e2c425cad0ab26433cbb0b51aa518678ad1b631423cb509119e36c6f90e1c42f46d8ab2841423b94e1424685890a6984382f4a32b44788b0f22144489916213225cab1423145d86293e10238ca716e14e6a9ce1a60a1244cb0e336c20c6d98a1ce32cbb0a13944f86991e11e588658bb1b65694a166166718cb1122f439cc71be578378871b61be33c6d92231c38c9b15a28c38ce714e394b906f0b336c5b8d30891664f8e30a126c37cb905f28c21ca70e31e42ec598a32bccd)
(br 92
(k 6 19 0x658b113e354628af0c312e5185797e0de18c5911a146598ad37c4982acaf1421ae498bd1522cc618993945389b0cb08d38c588a315226c728cf31c10e2c45a89528c4d87913a2846d8d517e38ccd)
(br 88
(k 7 18 0xd711e29c4c88712a22c5f823cdf0cb34c5a8a338c25c7199a1c61c65f8c30ae3686f8cd0cb186479020cb0df38cd317636c6694a18636c6b8bb1a616e6693a1ce34c618b719a638658cd35434c5a8511862ec458bf1120d734cc70a33143146b92e1166a95612226ce5)
(k 8 23 0xdf0314a5156698e71ca0cb294b50a536c6385a8c710a6a8cf2442244586111a16a2ac9b0752544b87d13a18e488870e22944f86998a354e30a319637c578559c6122348449663941be718e22741e4c314e1a66d97a07917a244db18a2ec6999a17639c6f8d518633c7286d95a122122568bd17627c6a8c511e2fccb0df2248105e8ad1561b6369a615a32cc7091394668d52641662bc6289b1266a8b71962b44e8538931b62b45b8c519a6f86f95619611e568b319a12639cbd18615a2d44299e2acd303196a2646b8ab14a0e6568bf394314314d31663942943b99e39c718ab0d3274618cd2eca10e715a1b66f84391e1ce6285099e31c4f8628699861366788b1ae428a50bb04b214990c72dc578508af39428c36cd31ca1e4448af13a28434cad16e37cbd0b30b626c568c51ce2444c8e3354a9)))))))))
(br 114
(br 108
(k 8 19 0x15a1b65e8e71ae16a234538a31562cc6d8e73042f4708ad18a29c6d8e72642f4718e72dc39c5e92e166294739a209b2844689735429cc90ab09b2dc738970b71824f84d97a1ce478318dd1ce314810e71566485b84d9aa39c648a912e314469221ba2acb10e72cc354519125f8608ab16e35439cb10ab2842dc811b66786b8bd18233c6481597e29c4f8598bf2dc1463a88514a22c5391a1663846893a61833cc9097274194b51361363e8678c32fc2d4ad05694e5285a91e35ccb)
(br 106
(k 8 23 0x9b0ab24c07f19e1649332ca110a2ec18e2c89330421c6d8b71562544286313a22c4f9c60a11822c90217a2dc349c214238c33cbf176234498cb0db2d45e8c71e419a5b8a716a384ad0e10c636c53853956304b11d61962ac2fce11623046688f13a14a334db0ab2b432c5a90e1824f8cf1d64483c8244932d4468e11d619e529a21b62ec528a71c2344384c719a2bc678eb264284284b717a2945784489d32c2ac689623ac3847595a548638df0cb2bc5d88f10e254558bf13e6484c82bc9305b1fc6311e1562fc5d8d11522dc6691625c568708d116e244559621ae2dc608c91764f85b8bb26c244db0ab0d724c890db2f4b9)
(br 104
(k 8 20 0x102172498a12dc578cd1962d4518658b71022645784994e19643840946314e70499ba26c628a313a2244c8bb12a37c8d1ae1822a45a8468832cc6b8890d70825d8a333c1265c8569661ec4c8890fe334e10cf1463746b8e129431c39cb31be2b47087095e1ba5d86f9120b91ce5b926314384a32c42cc2cc8309b32c498609ae18232c4706f25433caf1c20fa31c658870ca274408f212627cb918a618eb06b19e1965988107d22c33c9d14a2ec618264af31c6e8950359be4f8519723acc9)
(br 100
(k 7 20 0x548e71ba25424c8d13e26427c739c233cc10dd1ce33c3789923c304b50e713e2745f87b30c6288b15e2e42a4628e11ce2f44b8c1132204304708c529c498eb085254264628e12e42e45f8e130ca30a11520aa18ce712621c154a715615638c738a713a6285798617a2bc6196a6582b8cb0f627c468e117e30c2246188d1ba2444f92e16a498b10e129cdf)
(br 112
(k 7 21 0x27caf1ce568850248eb2b48d05c9864e8911521262dc7589d12e1e4428b917e5e8b112a1622cc4888f17a1ec448b515a25c4f89d102264df14216a2e4408950be22c4d8a11226b86b8a117a52823cbd09939c264931220922dc548b92cc4b85f0fe09e428a50931ce588378e710a4a84a9121625198211e3ac6d88115e2fc4482acb729c528a113a6685b89b13e2b42ecc109f1ec328eb0af25c2145694212e39c9914e1462b49d0b72f4c5)
(br 92
(k 7 17 0x2dc24ccd1c63ac558bf1ae2944b86384c9ae36c558e71d625ca304c99a35cad0a315a5d8b50a51b63ac2fce31022ac5d89b304254498ab0ba39c4089f17a17a568bf30c2fc588a11222ac5d8b31ba6f87389b1620f22c44188f1223ac8509918237ca115e14630c758e32f4c5)
(br 88
(k 6 15 0x39c4985e9c621435ca30db2bc334a10db33c458578a110a2745497e31c75838c9918e2dc6f88b17e3745297619a2145e8e717631c6b8a51d62fcb30a70a73046b89b17e1ec5d88b14238c4a8af1be28cab)
(br 84
(k 7 19 0x628419c66184188b39c4d84d9462ac528718db17a30c1c4810a12742bc890ab0be7387394a1165a88f32c32c32c890be284408b511e2944f8b72fc17c3c88910e23432ca511e2b4cf0a33742fc294cf0af33430c224ab32c156659ce06732cb50ab234b30dd1be33439cbf16e26c1324d8a533c36c9f0cb2cc21c6d8b310a27cc33046b8eb)
(br 80
(k 7 19 0x5d86b9562744d8c113e33420ccf1ba19e7385d87912a22c448cb31409d26c4088732c348890e62945689f18a39c6e97a071264568cb13e37c29c7f0c626c5b85395e254db0cb2fc2bc6b8bb14e26c294bd1ba2d44a84889b3045586097e1963046e98a718eb)
(k 8 23 0x6f8b70ab1262544f8a50dd39c6d8539ae37c679821b61ae5e8e719e2fcc301246b9866089f1be2dc3f95a18214e6188f15a18c5b87f1361c4408608d26683746b8bd0a739c638db1be6086088d14e2246e8b31be528f20c31be29c4d8813043487107f186448af11665839cc110a224468bd31436c24cb31062ec26ccb11617e3744a88b2246296a1be2246293a18215630c6e94a2743745697a1ba438619361122f4c513e09f0c12f45d869156618db1ba17a628628dd21c4b84993614a658c71e4e31d60691ce2ac2a8db0db2b4578a51822f44b9961b66f84497e1826e86d9ae17e37c6e8c71ae7186598a33c759220cf0912d45789b17631ccb16e19a26cbd0cb29c2f4568cd12a27c529ae14a39c6284e97a35cdb1ba16e36c658c51ba31ce305389d18e5e8bb097314a30e718a38c6b8db0db29436cdd19e31c6f9823ac99))))))))))
(br 112
(br 104
(k 7 18 0x1fc34ca30af2b434ca91561cc588b90d32ec4589d1362244c85d8b117a2e44a8a90892742bc8108d10a678438890fa1ec678810fe26cab16a0a20cc5095a6f83d8cb1462645a88d136254488871121566f8dd33437c5f8b31866a8c5)
(br 94
(k 7 23 0x4885910e0d32744399a20c268af17e2a42744393e1262dc5587d1ce3085087d1ce254c91722b412e2542988d1422942c8911262b4649be334284c322427cdd0af1d67184f8b7196294718b316a15a4b8e71ba5d85d98a1922dc274cb1122cc3348315e2e4274d518a374618ad29c3ac254579be1b46986a93e1be2c8a90592d434c2f922182568dd19a2ecb10a515a2cc758e312234c5d86a8fa1aa6281f4b317630c5a93e324d909d1a6364db)
(br 98
(k 7 22 0xa30eb16e39c588bf1ae2ec3695e0519d6579162d44e8599aa1aa2fc4892e27c6587d13212628c5f8b312a26c2744c90a1664f8b50d70991244f87d20c2cc2495a15e2144a8cf1ce4885f8af0ba39c4e8cf15a4b8489963742bc498e71661664f8ad2c4c103f93a1464b8d51ce196538738a72b42d4739820de3c9b21461fc3e8b310e1c4589b61262ec274a31862243046d0cf26411249879204578e30eb364cd)
(br 109
(k 6 16 0x2a4cb097065334ad0a929c29cb10d32cc33495033caf2b4a51ae1b237c990ab13a2a46b8951666485990e15a2bcc30df12a2b4bf0df1a63344d88b1465b8b9)
(br 89
(k 7 20 0x1be2c44b88308b1a620c588b935437c9111a1aa738af0d52dc354c10b12fc2545f8e71aa20ca907d11a2744a8e70d52fca10df12233c4e8a31762ac34cd915e528739921a6364738df0df2fc558cb12e224718c117630cad09f1aa39c6f8bf2d428c758c10fa324dd)
(br 84
(k 7 14 0xeb2c4668d30d315e718b91ae16235c4f8a51be608528cd14207a5f84395a10e3389f1ae6785f8ad0c235c418a31722944f9961421acc90df1ae32c6988d16a3ac5280747191222cb90b73246e9761be19e648ad1ae39c6a8b10e722c5a8cd3641361d6718a133c33cd91aa14e6686789f1ce2546a8bb32c2b4b91ae34c9d)
(br 79
(k 6 13 0x5083248d33c33cbf1761aa6585a93a1ce124508b12942c433c5f16a1a65f8c913a4a8248a10df3644e95a14a3545696e1a66e85b84e95a354e3)
(br 74
(k 7 23 0xb73542c4ab0773342fc610cb1ac4188d0b11fc32c890b71461fc469261d65a8c10852b42acdd0df39c5c8658b927434c4e986172304304bf0cd2b46186190635c588dd33c33c5c8569d62d45f8a11ba30ce306699e34cc90df196324568d50ab11e24c6499a1ae5a8538ab16a4385086a99a6186b9a639cd9)
(k 8 17 0x16e2ecdf1ba24c304d70bb1d62d4a70dd27439ccb1a633416e21cad1ae25c498459722742d4c31ba408224a10af0c65689d1ce32c5c8dd1ae1762b4274649321766182f90e14a4185697e0a70f656912374354a11ae1ba2942485b176588ee1062ec1dcad0cd18c18ca50bb2e42ec9d06a88611a698890c6588528e73246b8c31b4cf0af0af2c44e87d10e0da7382c8418c2428268b11ae498308a510e2c4348c30ec34c75942039162698c6172374739161ce28c6e8a51aa3b88938c1625387d0da0a711e2eccd0cf1247195a1565a8930d530c334568e32247382f8ad1625c8678d318635c489420be2846f8d519a2447390215635c668e722cd9)))))))))
(br 110
(br 98
(k 7 18 0x2846c8c91661be4d84d883274274cb0df192408db0658a134c638bd1b63886f8e33345586f96219634c418cf1b631c5f88d17a488698b30f224c488d917a31c5f8ab19a578c114e1aa31c588c316e2d4598970c13344d8ab17a20ceb)
(br 117
(k 8 18 0x1aa1024f837c9f32c468a71b610e36c9b04f90e5885396e06a528658d51862c45c86a94a1aa36cc116e358a90b518e3544a8a512236c6688d1523446c9320d92645f8a71822dc549560b5152638b714a2c4668db156364a1029caf36c4f85f9b21be3048109f186498cb16e1a26a91e09630c5f8db10628c2e85091a3444d8658db1be2845889b16a3449f14a598638db0fe29c438711a224428cb515e126588608a31a64586994a0fe1c46d8a71a24c8264ad2e42c4a90ad364bd)
(br 108
(k 7 18 0x38ccb05f9322e45a94628432c38c9f14656873982196122718e717e1be609561a6196718d71ce30ca50991722fc5a8d72a4294739020d7122518cb10e1965685918215a508a50a330c5599219608a5c84f8f224c5689708b14626c559921ce6086596a26427ccd0559be6884c8ad284678689522fcb103f9c62acbd)
(k 8 25 0x2a45c8bf12a2cc6d8bd0e3156498a110230c569a625c4e8a711219236c39c9d1a22a45984497a1b6324508ea1fc2449319e2645c8a731c1d4274a31ae2645c8598d72945485c8d10e32ac528d51524f8548d31ae30c4495a1a233c27cab0ea488428a118628c659926f85086f9961be6785b1121be3d8ab1061fc5f8d312636c5385498e1a64882ccdf22c5e95e19e31c5f8a705928c0f26f8ce0d137c6995a19e344368bd1a631c5f88b1d44187387f27c6d96a0c30c338c368811562dc2249515a25c274d117219626c528d132438c990cb12e599be36c0be1a47381111a25c5689916a2e4df244548d517e2f4499620a11561a25e8618d131c3449915e2c43486892e1465a8b939c2aca91362346f982126284698c312238c284719961ce4e8db0b319e38c618b51b6588698cb1722d4638b71862cc5f9a21263446f98209337c698cb13a20c5f8e7204cd))))
(br 108
(br 115
(k 1 0 0x0)
(br 106
(k 6 14 0x528d315a25c5a88f13e2845e9c62e45885c8499662446488717e2f42fcb137c1422b4b70cb30c2b49f0f61864986591218a4888312a264eb)
(br 98
(k 6 21 0x1a22ec658ab18e2fc6986b992234608568a9284618cd172204488db0db14a33425cc317228428c4b8a532425c9f0ad16e344930cd08130cb337c5a8294598d719222cb71462f4419d60349d630cb719236ca7)
(br 94
(k 6 18 0x1722fca315a18635c678990bf34429c870bf23c2acad14a324df1821d64185f8d711e448b513e1f42dc528870fa1565f8689ae1564f8b111a1be4a8324b717e4188f08931c0fa26cb72d4e3)
(br 102
(k 6 21 0x2fc618a51061ec588a719610e56867932254508b93ac5a8d10fa23454865899162324538b31ae1865f807c4488113233c7921436c6788124436c8f0b3196528659726f8e3)
(k 8 24 0x11a2dc4c8c90da19e4a9ae36c3e8c706b8fa13c538890ea1bc478a111a3045f9c60cf1a2558509861a25f8658bf0ab254539721ae548588a132430c6b89117e1244285c8b719225c71916192498658bf1ae254648f217e4c8db1f4df026ce32dc2fc488a110e29c4485399232c4a8b913e192678991c617e2845c96217e689be0b732c4d8c91c624c4a8b905396e26c459ae2c45988d1a27586f84f96e38c4c87d10632c688c11262545c8a336c6993a07911e5b8a712a2346088915225c558c71a630c658c91b618e324659be2ec5c83f8a710e25c4688f3aca50559c61c6648d11b633c324488b719e32c518c113a36c5497e19231c438509c633c689be2e432c6d8c91a2758d32b416e3045d8a111e718ab0b72b4688b319625c618d719e204438a917227c6d832c9d3acb5))))))
(br 106
(br 117
(k 8 19 0x2c4638a9093106324588bb2cc6685094a16231c5d9021ce284bd09f07a2a41747f09a1b4578b519a2f4cb0668872cc3a8c717661839cbb0b3334358b129c2dc2e8c91661dc448649ae152438bd18209a5888b0a929c2a44488d1923a8c331429c608cd16e35c334b30579a62ccc519227c9508f12e274438910c534c314bb12622430c9f0612c4228b512a09f10e06952126314bd0af0bd39c43932568578831262ec448499ce1225385d98e09e0d42b8951923f88b08b09d2ec8704195e568498b523c324b30ad11e31c5398612a32440889294d1)
(k 8 31 0x13c3a87f16e3143b86d13214a4387d0be1764e8a708d324679820fe2dc2785d95e20c4a8cf34ce30af1762d4528a11a22e46291e2fc448c710215e254bd13e3346b8b10d319e2ec4a8c51862046d8498950be204448a714a2ac6d8cd28414e5d86294a2444a8c3102548698c514a22412c529662046d8bb2c4176458891c62d425cb31861dc6285888b1c62ec910791864f9721422445588912a2c43c87d1722741324597e1ae408db0cf2342ac5f8cf21cd10509b630c5c84398a1724f8891ae649be2b42ec37c730f22244186f9721564c8931362745b8ad0a91721726d8678bd1962bc569221724a84596e69857992156274628458932ec5e8950f20c25486293e34c34cb9192608698a90cb2c42ac91095264408ad14223c64889334e7))
(br 104
(br 115
(k 7 22 0xb331c699961962987b17216a5286591213a224a90cd0cb1d43e8d72544288f132244468bd1161d62345a87d1522ac29c559a624c528cf13a19e14a4e8a931c2a87591214e6694628416c5a8c719a264334890ab28c34cbd11e2fc214638cd22c3a8498a70ea4896e1961962649f18e12632c7594a19a5b8418a716a5586694611e1525f8d719a458658750fa334628911ae44828ca72f4c1)
(br 117
(k 7 19 0x17a2bc5f8a91421b66798213e4685f85f97a36c648c50bf2745089f0bd2342145095213e5c9be1826186297611a324244bd0cf2945985e97e17e618cd28c37c5e8e31b61ec428c31a620c598a314a43820c5190a24c508af1c618a6191e17e3041dc5387537c4a82fca32945584399a1be478c72642f46d89f0bd2041d4c91062a42f4579321322f48d0af34c38ca50a530c2bc6d91e334ad)
(k 8 22 0x2d431cad12a2644583c8db15a608830b528c6288d1622ac438478b70b70fe6b8c734ce319a2a42043482f4cd18a324498ad10a2f86386392634c388c90b2214510b51a62bc6489b28c4684d8930e62344f8db0732c46993a12a1cc34c7d17a17a518c910a1624e85b91a3142dc5e926126638f613a1445b8a3192234489520bf1a635c7b23c2345089b1ae2f41f4ab09515a1d44696a16a488698ab17a2348738c1c636c5d8ab0d25a89b33c33c5593210e27c4589110a1565b88f0ab33c2148d13205f22cbd0bd0d32b49d2e4192338488c917e3c8d709319235caf0d717e1549b0c915e35c4d91636c1ae5a8af192234549420a32fc4d8e31ae558718673344e9126f82bcb717a2fc4e88f14232c4c8c119a2b4628cf1ae2a4a5)))
(br 102
(br 113
(k 1 0 0x0)
(br 117
(k 8 18 0x12629c33c5d8db2dc3a8538c116a448498f21ce204678b71b62ec710fe16636c5e8bf0bd2d43f8a71764d84f8db1ce2f45d8598bd29c2b47f0bd2e4304751542f4538bb2340892fc3a99e39c6b8c915a2ec990a71822645a9621120b7304930b22ec518408c60d25987f12a628598bd13e304cb0930b336c4f8ab17e33c4c8a730c35c2dcc5196324314e708333c4a8871322f42f4bf0b90e71dc5994e16e36c738bd19e4f85996214e1d4678c530c9d)
(k 8 21 0x13213a4f8c509d17631c6199618e3146904193a314a90c519e6b88d04e98228c5c97a17a17a608830f6182288628ba1a4428d711a2dc2a4cb29c1b44f8a917a478658a918e24c4f8971762844286590223431cb7172588678a70f62a433cd30a22c431cc30892842544f85f30442992738db17e2942e4628cb1861965487509319e2f45499214223c658509926d85e8db19e4885e92e18614a658a31a6142558a71922dc27c9b0a511e5496219610224c509b633c24cc311a35c5f8a92cc1266d8b91ce254518d7224df)))
(br 100
(br 115
(k 7 17 0xcb34c5b88914612275838cb70611a65683f0be15a5e89f17e6386392615a31c1843889b112264a333c3ac459620d32047589111627c548db1622e45f95e1262f422ce31b633c32cb1102294b50cb16e28c568550f222c448b917a5382b4e317a2241acc71262c42e8bf0a92bc2a4588bd12a3e84993e0b11ccb5132608c5)
(k 8 19 0x2dcc7146196698951422f4568678d316e1f43689517e13a538ad0bf2944582396a30cc138c2dc5089915e2d4609ae196172172678a11b613e6288d0db2c42e4a325c2946286599e196478c707719e2dc4f88f2e43d0b70971526d97e0cf0b24b86b26c25c658158450ee5c8c730c30c23cc513e2dc5a9ae0af12631c658d635c5294e09b314618b714229c6b8c719e18a6d90212e36c4086b8de26c538d30db29433ca918e136518b117e30c5c8bd2b4df0449ae1966f84496a2ec5286f9b616a5588d17a0bf37c4685e93220c528d309916e5595a1c616a35ccb0e334c638db11a2941d4bd0bd2642dc9325438c698b51be23c6d8a31761165897211e21c4b8df15e2f44d8569a61ae3288d314eb))
(br 98
(k 8 23 0x518bf166638a91421d45889505190a18e25c1f45f32c5988d34c4786386992e2fc5a86793616a5b8b916614a3a9820c12e46b8b72ec619c615a22c518d711e2a43a8cf162254891022bc4882ccc319627c448990c31a6678bf0db142528489ae1425b8508679a61465c85f9662dc34cbb0d32b4bd0d30811662e4c309132c2e4b716a31cb137c1662c45e86918613a548a50912e45084d93e1724489337c37caf13215e5d88d09d0cb2a4408a119e2c4468af31c2bcab14e1262ec2ec638ad32c6b8a713e2c42fcab15e609ce14e14628428c4d9566b88708519e29cb71861822dc568bb0ee2843288b186718348e32cc1ae5b8a312231c4b8ad13a2cc6986517639c6191a06b0d223c5389d1062e4d716e21c4b85b9c62a4698569861862bc679461c65994a0c737c678d308b28c598e30df1822b4852c434c204af18e21437ccf1c604928cb316219e4d8a72f4eb)
(br 96
(k 8 22 0x31c5d83a8bb34c4f8538bf2ac31c9316217631c5389513230c4586396a659ce26c468cf04689b33c618b910a07d30c264d307d31c5085f90e7383f84a9a611e6188d1522bc7516618623c4a86195e162678cb1665e85f85f92e2dc7385b94e32c2846595e2f42746d8b130ca508d12639c588db19e5687385799e106618619622cc31c8b15a36cb538c27c588cb0a11964e8a31061d46d88d15e2e41bc36c9d0b733c538b135c558538d30a72c4e70d31c633c1e4b12941ce4e88514a4986995a16e5984a86b9622847385f9c62b44f8b315636cb50a719e38c7397a758df)
(br 117
(k 8 20 0x4e8d71be1be6d86f91a27c1866f85998e13e659ce1964986d8cf06709922c5789d1262cccb1a64a8658c318e24c6989f13656822ccb1c629c6d89112616e33c2dc468a70ba2cc9513e36c6715a19624c24ce713e2cc6b8ad1b64e96a0bb1c630ccb1b62dc638cf1ae20c5588d14a284488ad1a654833cb70cf37c5186b86b96e37c6d8e31464a86b8df29c16236c8f10628c36c6794e7387393604535c718831362c4378e713213e2545899e2ec6188b1a64e8618df13e28c6d96a1a626438caf0e332c7386398628c2bcdb1be5685b8d71be28c36c7195a19e36cbb294b90599be1be678b91b634c33c29cdb1c62c45c9462a450821ca11262e4408cf0a92d45986794e26ccb0a713a2e4468af1c631c2fcdf1021be7383f9a614e6d9320de22c5a8d327c0ce2bcc71a610e31ccb2b4bd)
(br 115
(k 7 15 0x5b8a1132698df1ae18e24c6799619633c5090236c37c6d9520db34c498a91c632c678bb0bb19e254df10627cb90c7176164478df13233c6d8c31ae4486d85c99635c618cf12e1964589915a58813a619be33c6d8bb0fa27c2dc6d8a319e1b4d30e314237c5685b9a62fc5898e0ad31c6f8b114e27c6b9520e331c698db2d4bd)
(k 8 26 0xcb0bf142294df11a29c5685f9561422fc9f1ae18e578698df18e26cb70269a6498718b90fa1944c89d11a07718e3c88b0df2744c89f2fc4085c92e26c274244df28432c4889b2a45785496a1c65d837c5a89f12e23c5d8f231c528891462644089b15a2e4659861322e4d30bb29c37c5c8bb33c244618bb19e34c4d9660b722c37cbb0e321437c7f05f9be4487d0ab32c4b86f95e2d42acc703c942408d305b9c631c3e92227c678b935cbd05c8e30254b938c164c30d22a45997e1724885f8e30ea204518a72bc38ca116e27cdf15a17a5d8a504a88714e2ac508a516e28c659be2044f8a918e2b4619a61c65a8699ae26c679621722b4db))))))))))))))),
(br 117
(br 115
(k 8 25 0x5e82485c8be284559a217a3a86d9662a4658cd18622c2e417ca90b913232c548b30ac668c31a64e86585c96a2ac5f8c315e34c5099e0b310632c5290e2544b8a31ae244274cd0a92fc6d8c30bd08a5c94e1a22f42f4db19a172678951462944f8688bd16e2e46d85e9be14c2e4af19e334354a318625c2b1fc13a6a8671422dc274cd15e5d84c8b31b66484583494e1966f8b50fa12a4c8db18618629c810db1be23ca90af3246b83248b056599620d62cc698db13a16e2a45294e30c324b909d2ec2c4cf05f344669120ea2e44d8cd10635c354bb10a1aa6498a07f14637c4b97a2e42fcc919a23c5a8c51122a4618b116e32c4a95a0b11862cc669961c4254ad1462dc3a8588b33541624594a14a5c8d11b616e36cc90cd18a5388f02893e184518c319e2e45595e13a548689a64985985895a324324b70b72bc418649a623c37c9302930c5485a88d12e27c4d89532cc7)
(br 107
(k 8 21 0x1d231c5988b19218e628e31361666a85c95a1aa38c5f8699623642b49b09d1b25a93e13e2347194e0de5d8718af1b215e4583194632c4d8ad1322842446697634c5996e07f2c4538e319a3144d82cccb2245d90e13a22c5689b1a618e38cc509117232c4d8e91a65b85c94e1c63645390a16e14e5899a498498d91923346089917e2dc5c8458af2b4428b50df31c3a46088f21ca504d8c73145d8e30bb2e431c9f16a1c6668334932cc2e47494e558ed04f98225c3f8608af0fe3787189529c458cd0d910a3347d0452741a4870d9224334930b91e45d83c8891264d85b85b95e628498af2947699e1721fc4188711e15e678cd1462245d8669562cc5382ccaf10a2849f18e2fc4d897126324db)
(br 109
(k 8 22 0x951163b4618831460ad2bc2bcdd0d133c418a91be2fc7694a1bc2fc2b45726c1a22b8429be34c6e8a311630c7693e19237c7f08f19e2bc5f8578bf25423c650b127c19a6890a1bc344df0a326c768bb19c2b46e8bf0fe24c4f86099e14a4d8679be1a25d8688cf11e27c6f8d917e4283a8dd0d12fcc30cf334768ee12a23c548ed0ae2946196603a98228cdd10633c688bb09b3344f8c31be2a437cc91da4383a4df1ba33c668d112a2343f8d31da4b81a4e91b223c688b912a3b41d44594a37c37ca913a5386c89b1862e4568ed0ed17e6087699a34c5996e15a24c1c4bd07521422c6f94a2dc548498e923cc7)
(br 105
(k 7 19 0x1f46a8618ab12634424cc52b45989107f29c31c8d06395a478498ad14232c598a33740cb31cad27c254688c71422643a48d0c92e44f8dd1c232c1ba248a12cc7195e15a3544a8b319228c294e314e5b84286195a374bf07f1ba156628629261ba6883f96615e5c8498b91a2358bf09f18a588568e116614c3f8671a21dc628bf284608992f4768748c11c6182628871da27c5f85f97a1d25b85889b2e4cf)
(br 103
(k 8 25 0x27c428950531c6294398c30fe6682f4c11c42e86093221c338970b912a6f86c91e3b427c930c51721741186b11e2343f89f12a264668d91623b4831422ec2f4688628b538c6c86298230c314b10d129c30c8719a27c5d8ed28c1c25382346092a718b91423b428ca511e2ecb708717a26c538a31be3b429c4396a1dc264348b10fe1c4768e32542bc6c8bd1324b8a91760b5254b732c1d42e8ed09f2742c84d089254274b10850953347689b2645d85b91e1f4114bd05f20c6887901905f0f2178bb14e30c6888f28c2f4a52fc3444d85f1122a42e44d889182458a106f3345b81dcbd16e2e46093a1721bc608b70ba2948d0bb1824a84e95e14a618238c315225cb109531ce9)
(br 99
(k 7 22 0xb10e31aa5683988327c27c931721c2648ed22c24c659d21762cc298630d61244886a9262fc448598d52c424c9f0631666286895a13224c830951c25c8498e13243b45c8d1166314708a738c314e919c24c688e317232c3a4951ba1964c8ed1c25784f8ad08b174558bb1d21a243845962384c3)
(br 101
(k 8 23 0x5f88b09f1821c25f8ea334224df06f90e22838c752bc1c64f8ad15c3b8b315219a374578df152328568438af17e6e8df0ee0bf3849f19a15a718c91d24a83298610e2344e8c30893846f89b0932f4548e91c65384a8af2e429c6687517e2e48f0649b229c27c548a12746e8b31c6234b706c93e2c45d8a70ee0de2c4951ba2b4364c30a71762ccb70b715a334589162a42ec3a8b31422c4af35421c4585e94e1dc648d519a17a5f88f1363645b8ad1720bf11e459525a84f8bf1b21fc3a4a7192334478669860a922cb70a72bc2f4df1c64b8ed)
(br 97
(k 7 20 0x13e598c514a3341c26c85698a33422c6687f2cc8f0cd0b3294428911722344c8e12dc1e4528dd0fe2dcbb0d50932d45b89119a1fc708de0a9166264629aa27c870dd2c47184284e9aa2944487f16e374708b106693a1e4d912638ca70d1176374498a313a27c2b4e116222c6c8e32bc2c4438b311a1766a86a93218a3b9be1d22c45787510e1f44689f1c228c668578dd13e38cbb1a21fc9701d4d92746e8831be2bc37c7715a10a5285a9c25f8ed)
(br 95
(k 6 12 0x9f0ad2f4364a10df192378a714a192294538ed3443b4588a311229c6088f3743b45690a1b23846e8ed1c61da6f86f94e1be5995610a364568429c2284768dd2dc2f40f25e9a22c4e9)
(br 93
(k 7 20 0x5389111a2c44188f12a2644e84985490e1fc234af1362cc4f8b13544485789d2dc13a5b8831a22844f8a71c6668b91ba16e172384af1462c43c889152374ad04d8c514e6a8b116e324668dd0af3a4718d125c2dc6a8891d22bc5c8dd152528498af0c52847185796e6f8ed)
(br 91
(k 6 18 0xe11262e42b4e311e29c6e8d91661667488d3144f8910e313a1bc578e11221dc2749f08b36454899166648628569b213e598a512229cd50950932cc1dc5989b3143747094e2e427cc1132668ed)
(k 8 20 0xad17a3b429c708d10c1314568a113212e344718c514e668688a718a264d506894e2244c8a118a38c9d0e915a2d44789b13a182688b90e93144c8953741d2324d52a47695613e116498a717a3143442d4bd12e29c6a8dd1365185e9423a4df0871421366685a98a1b2162314cd1a24b84d8c50c525c478d114a6e8910b11d2354df1c61262744489516220c648cd1d23446f8689ba38c9f0629aa3446e8689261ba364e90e913e13c668d113a224ab12237c7194e3b4b305689f1561326e8a709d3a4bd1c637c708b111a2846c87482ac8d0c66a8dd1b21aa56851893384c50d11aa38c708ab1323a45989f06a8d128c718b31fcc10c51c23447189f1b2254b905198a08e688d50d127c124b314a21c3a44691610a5c8750e92c46c9923b4af))))))))))))
(br 115
(br 111
(k 7 19 0x254618cb1762ccb913625c33c568d517e2f4e10cb2d417cc51b63a41662e4cb17a1f46e85c9aa2046d8cf1d2488628b90b917c708ab17e066598a30db23417cbd1ba3a44f9320ce3a4698bd3342f45d8ad16a374668db18a31c2b46d9863a4a10c30e50666585597a0ab17c4e97e1ba2ac5797615e2ac599aa28c748cd2a410e658559761126e8db15a31422c9f12e0ce668b70b3116274c702c9163345d89d30c3146195e3a4b1)
(br 105
(k 8 28 0x3a8a31562ec548a50a123c09a718fa142324c70e3254c11161820be538bb27c3045d9d219257854816ca91766086d15638ccd0b7234264528c31763b49319e0ed23c6b8e312a2844d8af18e27c2344f97633cb50c916e32cb30c90cf3b42944094e35c31ccb06790232c6b8b526c2a4990c123c24c6792219e2646394218e55864966126324538e919a4595a0a92ec4a8c91662642a4c13541125487f10218c1d8bb0af38c4a85796628cb903f8ce3046483e9020ec2886498e0ea19c2b0c120c328308752a41fc9911a33c5c82a4558a11ae568cd132234890ad3541745b8a52ec14a608b516626c9f2f42dc2dca514632c5a8931523242dcaf0c931c17c4997215e598658c715e35c5995609329c658d711a2cc5a8c927c17cbd3441546a8b91120b63087f12616e5d83d0da17217a519221725486a8a316e428ab18e6d8e5)
(br 99
(k 8 23 0xa31220892dc931060892f4498b136c468bb08f13a2346281cc45912588db0490e45686308f28c419961061f42bca33043045d9423844b8cf05698226c5789d0e225c304a30a32f4304569421cc7085b8a31b61bc3a8a510221c5088d1263846792218a284bb0e127ce304493616e7184d8a32f4468b512a34458843926116508db19e384c909515a2c4468b515e3845d8569c616e5086589727420cc52cc304708c91621c23e8bf0e11d43d8ab0c516a4982a8378d63244991a16e15e2c4c51223844b9020892d42745a8932dc7092a33c334bb15a74821ce31463446482aca115e374649821062447495a16a598db0bd1da2fc468970be294688c123c13a3287316a658558ed2ec709520cf22c304af1661825287293a28c3a4ab0e92ec2ec4e9621423249b0e9162304770e31024b87285d9623247f0b724c6d8718e914a24c599520a12dc748e6384c3)
(br 109
(k 6 18 0x9916e3146582591e30c4386e8be1464d85d94a1324b89f12a7285e8ab18a2fc618b712a25c5d89d1c62048b0e5244578c9)
(br 89
(k 5 14 0x6896e28c5688b12a3845d8bf186324678558cf11a23c3a88732ce5)
(br 114
(k 7 20 0x304628c912a2bc5f89d11a3445d87096e22c374ad0bb2643045c88d11620c628c914a2fcc30dd1a23249319e1ba344438a519e4d84883694a27414ca913606e0e4990cf2b41ecb70b516e4784b89310e55860976658688dd0d1075304cb075324344648e129c1d4970c92f46787087122ca3)
(br 96
(k 8 19 0x2c4a905920c4e89112a224334d109d0af35c538c510e334e90669a2314488bd12a4c8b90e93242c44489d07f1c23345297a2e4374950c9204c302689513a6187f15a264588911162fc4785f96e09a174368ad17e2f45a992314e303a91627430ca70b121c4c86b98a1622a48906191e2fca51a21a2558b90b91562c4ed0a710e3246693e1625a9961da2f42b4438e138c294af1562645a86e8e11fc2e4c30992244e8d713e3446a9461d20fe4a8c314212a718748fa2fc2fce10d7224628718cd2e417c5b8cd1c6418509da10e19a6b996374bb)
(k 8 27 0x2e4768950ee23c448c514215e5689116e35c6586596218a3b4bb0b11d22ec518b72ac3a4558a32f42ec5194e30c7199a0a319e254498c51722eccd0af30c488c91c22fc658e31fc30c2ece91c6234488dd1c2314568a10af324518bd1a24b8668ab186294448e114638c658851ae2845f867176548658659862844d8b91c22f45d8d50cd1765b8e30cd176748668cb13620c748bd05629c6a8e11c6518bf274324334cb1c22c45b8bd14235c7188d14a33c5f8bb13a5a88b))))))))
(br 113
(br 105
(k 8 21 0x538d117e31c628970c5162418e513623c2cc3c8bf1ca6e86e94617e2646a84b8ed2ec638a31c23947b0991ba1da5084c91e1ba348629463446a8768c72bc37c850af3847290e17e2c47685a9aa1aa518df24c3b4538c70be648658ed1ba2bc538850ed37c37cb3192196638e10d123c28c991ca4f8438768b915e588bb1363946a876992558488e514e1962bcb11761a24f88f1321ca6c8c918e12a374b51561b25984a8a31622ec658d9224b706e9462a4508c10c12c43149f19267810a688e11565b8a318e22c64875136314d7)
(br 99
(k 8 24 0x2b4e913e15a2bc870ea28c5286b0a510223c1ccbd0d63146c8c11b62ccbf0469963285f9761724d81fcb916615e608811b216e568ed0ca26c529221824b8cf0830bb2f44e86b0ca1bc598a530c3944f87295a1726f89d0ad18237cbd08333c394af0df30ca10931866886285b9d224c6785d97a2fc688a515a2a46d96a1be3a46888117630c4b85e9162746287494636cd70c30a31424e8ad1523444f8b716a0452dc5c8a10ea2a45a97a182274cf17e648e1)
(br 93
(k 7 20 0x5b8538c31ba4186185091a5785b88335c4c8b30d71862bc30c6f0b51865b8dd1041924d8c30b72d4364d71ba34818a728de4f827cc51861862dc6d89918a6a8d71621425a8dd25c1ca6186299235c5a8dd1cc15e7288914e35c6e97218a364538dd1ae21c619c21ae2e4578a116a1fc5e8991b25584e8b518a3847497e1aa2dc5f9220af3044d9da0bf2ac4d8dd0dd2542c45e8d521c2fc9913e2dc748748dd1722644d8a130cdf)
(br 111
(k 8 24 0xaf13e3642b4418a71d22244c8a11561f43f85b8b53744885a9466885c8dd21c1565e8af15a6b86b88714a354749361563646a8dd2cc17a558b11ba4586e8408d12bc4399e1a24b85c84a9ba1b23742c8bd2943745c8a92842949108d26c3449732c3a42f4b91661fc498a311e20c3944b8951b24884a8b71cc29c568e91c43647d0bd1ec2f43d94a14a1f45795617a2e4cb0ab35c2e4b52fc20c214e517213a5483e97e2dc408e90e92c43a46e8b9254394990b915615241893136438749421524b89f0791026a8488a135cc3)
(br 108
(k 7 21 0xab1523445889b16a2544089318a6e86499636c598479aa07d3146e8b11a24b82c4dd0ab2f49f0c11925383e89709b15a204b50a62a43f8991662c44f844922294b706f13e374228550ea2d4324b707324c27c5b9220fa508db15629cbf09d10a1f4458c50b710a314a30a32244a88d1421d4d7)
(k 8 24 0x35c2f45b95e2d45588312e36c2d4558b70732e4428990d71f423c8b0d727c1fc8306d96a4b88714a6a8154bd14a518a70a32fc0a9284a717e6485b8b50bd16a21ce9156324c30b717a28c5f8971422b4c504b99230c25cbf1322bc2a457942186284548b7244569967284188f1662f4254478d114e2cc768ad0c22e4af19e2646284699617a2bc9b05e9862646a8ed0d6314790b71d212a1e4d119e2b46d8c52d430c5b8a73241543b421caf19e6a83b4870dc354a712a14e4e8ad07f2f42bc538cf2d4628e52841a2184af1965185a8b714a264628d519e7085787f1b6324598e118a2dcbf0af1aa14a6587b18a1b6314b514e14a3785b8a71ca6186d88716a30c5799e19633c4a8af16e3149b0cb192518579c215e748d125cc1))))))
(br 111
(br 101
(br 99
(k 5 13 0x2e45889f1a2384384871660bd2e4599420ce558831261626d8dd)
(k 8 25 0xb92d4408dd21c36c6509d1926285e9520db1ba5a9561ca2f48d0651b6374910af3842bc548bf1c23445592e2f8648e10fa2ac6d94e0be2d4d714a25424436c9d1262942bcbf1c21b2314528d125c6e86e8e516235c6d9561ca5d8588fe0e52ac698bb1ae4d86d8e129c35c588b917e1fc688bb14e5e8920d30e62ecbd15236c478769022ac314b112a10e5c84a8e5344254448db3841ec448b92d4254dd2840db3246c95e1ae5587f0af34435ca712630c5d86191e092284558d12e45193e176394698af1523842a4db13e2e46e8b10b13141e4d91465982f82f9022e44e87d12e2ec5289513e6785e86294a1bc5083d9ca192394c30e51dc15c3d90e29c2846c89525c3246c8c335c17cbf0629922fc4a8c31da498294c912e3649f0b933c314db0870ca27c4a8d715e708538a51ae24c6489f16630c698833748b09f1a2374598930d12f45c8db0db3141e4c31ae25ccd))
(br 103
(k 7 21 0x2642b4ab19216a3145c8a90ba2ac8105c9b230c698e215e192518ab3447082bca7156314db0db106638be25c36c648d91aa10e25ce11ba1b25c8a9186314598bd3344e84184a859364518cd0c536c7291614e364198c916a1b66688f1a23849f08b0a53845682f9a2374bb093156374598b50ad36c4e8a317639420cd10b314a6284692a192224224db1a2234599361a2384568db1362944a94e5b8e9)
(br 110
(k 7 16 0x1362c4548a715621c598688cd1923a4478c52845a82f86c91621c538cd16a518629a6354146618b3156354448e924c18a3a4a11a21ae5583b916126518d32dc3a45986c972354648b516e528628a516230c6c8a71aa34caf)
(br 89
(k 7 22 0xb11422444c88912625c4d84197a2ec568708a134c2acbf18e2dc2846c8a712223c578b918e768588a91722d4c50ed1223545e87916a2a4508ad12e6685d8891426b85e8d50711aa4c8cd18a0e66c87f1ca1b25b8728a116e5c838962618248d5142334588bf1c22dc384a51566d8e9)
(br 99
(k 6 15 0x3445588f08936c6c8b113219235c6d8bf1623442f4ab19c3246b9161b634422cc91065d8459721da364498ab1363543244d9ae2544b8db30c2e45f8cd15630c6d89b176354528d728c708e9)
(br 82
(k 6 14 0x6690a1726c89b15e176568324b92f427c568b93b42d4b707697234c5897e1922046c9ae1161da698b91923344d8b13143246a8b71762fc4786c98a6d8e9)
(br 75
(k 7 21 0x13e4e8a916e13a768d717a17e1926b9b228c618d31c21a630c4a8911b62dc650c51a636cb10d716214e5f8bd3543242bcc517a20c3b4b11221b66a89514629c708d720432424cdb334688668589862f4518d31ca3846891e1b235c688cd186558e9)
(br 68
(k 7 16 0x136688c91da3a4708669461766b8588bd16e698508b70b526c628e50a13642ec950bd2c4394a31cc2dc5d8c936c1d23b4b72744f8498bb162384438c509d2dc748d11b623cbf04c88f13e458d31763b45a8a32e42e45e8851da3a4728b71b615a2e4d30952c435cb5095364ab)
(br 106
(k 7 16 0x2bc5f8b91c21724589f0d132429cd31da0f66c8589b626c27c5d8bf1ae6284f8db0cd17226ce11a235c579421622ec2c4af14e2fc284d70b909620c990b927c7688713636c254cd0bd34cab0b916a18a578d70af2ec2fc9b0d91423349f0ed2ac2e46b8b52a4c3)
(br 92
(k 7 15 0xb112a458d10af0b7324144578a92f4a30d120c748508508ee28c344649623a4bb0bf10a17e5e9561d228ccd0bd0ab17a2dcd11163a4d30c907b3449f0a70653b4748e112a27cd906997a3a45d8d93140ee6485e9ca2c42f4ad0bd2445a86497615620ca90a127c6c84287b16e2545a88f2fcc3)
(k 8 22 0xbf16e688e90bf2f47685b96a3643645e8991622fccd0d117e2f42d4648d31d24e86c99a12a5882b8ad1a2034254b11ca2fc730d10bf254630d110618c748d321c548748559a2478558d9192344698e21766d8748d317e2d48d0b616a24c5e98a1223843f8a91022c4628d32dc12a284628711ca4e8db1d216c3b8bb09d11e1fcd730c5f0db0bf2ac768e91921922a49d13e12a2446487714e5884e90e1924086c96e1ae324c51a61a236c628b71623a4648a30e6668c31b436c688ed0fe2d4458648d12f413a5b9ae3145d8950b6334698688e12c42ac629863a42dc1f4d70af0d92dc3c9421a2558d319a2545a8bb1621c26d85a98a1da2f46d8ab30c749020e930c6b86b95629c698cd0e92d434c748d120c3a48d09518a394539b61a6334e123c384588d719217c5b86714e22c668ed2fc7b)))))))))))
(br 109
(br 87
(k 7 24 0x1c22dc6e88b1862f42dced142152658b31ae234678b91923a45d8bf0ed0ed32c598b916e344388b117e33c6e85e9d22b46b89514a30cc10ed1d22dc688c9172698a70d71623245c8bd14a30c6689b1ba384c70c70a12dc658930b128c2f46b9721264b8709662ec2cc4b986728d9)
(br 114
(k 7 21 0x1ae13e1f4599322843889111625c628629521526685e8a12342f4e11761962cc4396e10624c538951462a4598dd26c3545889f1461a46b8e10d51524d8891b2558318b315220c28cbd1b22c4a50c518e2b4358a914a18e538248572cc3048d30c3645e88f1aa2c44887719a35c558428b7284176509321aa2c4368bb18621c5288f15a4185e9661762dc9d09b1ae23c598a527cb9)
(k 8 24 0xd7192428bd1ba32c7098e2cc6189b05f8c931c931421da17e27c35c8b12e748dd1562c45e85e9462dc3e8c90a931c658c3304324498b315210c4e88718232c384b71a237416e2b4589c2344a31aa30c418b917627c10a3386097a2841147093a17a5c8791861ae499da6682e45e8a718a3446e8559c25189715232c6a87096e22c648bf18231c7f09906098a2dca10b32145f85b9521aa1665e94611e2fc428a316e4a86e8cd27c2845b8d51564b8628ed29c3b4708e91aa4d8284ed06290a748e1176438c70a308f3b47485897e2ec6a8c724c648d10851a25c9a609d25c558bd1022a45d8a51721fc518a10e126c4f8b710614a13e274b90c534c32c4f91a284489d22fcd9)))
(br 107
(br 116
(k 7 20 0x1620672c4ed0a71da1acb50b52742b4588fa30cc71a226c2f42d89d19e16a5384596614e6385e92e1423684a8c92bc2bc4d97e28c5898226427c27cc30fa2d44a8458cb23c2588313a16a4b8d104097a32c4a9360c71f4a302393e2844d8cb18e1dc4a8971bc2e4930bd14a32c4e93213a27cb33641164e8a117a2bc6886c96a2fc438951565b812a2b4c715630cb114e1566888313622c2e46396a0d923c910ed2642c4568ab2243642fc85304d3)
(br 105
(k 7 21 0xad1ca384418d11ba1ca3e8688b11d424c4192a1da2b4728e11b22d4688c50d11ca558519ba4486590e1ca3446e887192488b90c52342fcc30b3192364468bf1ba3143b4bd1863345c8e52641da568ab1723946590a1b2344728ed19a478384d93042ccb7)
(br 99
(k 5 14 0xc3304354930e532c598830b12ac518dd0a319626c5989111620ced1b23844b8c9)
(k 8 23 0xc301590a688d90c12cc354930c31f465832c618b5304478d51542848b0d11763746c89511e32c4f9321425586a84999633c2d4ab1162fc304c318c0ea608d51422ac5891a10a19e658931aa3f830cbd0d12945988f19e37455936728428bf0569ca5d8811162d46585d88b1361861aa678892146498216a29c528b914224cd9384122568499761543c83990a2d43687f11a20c132729962dc669da09930430c7087314e2ec1ccb30c3194528dd11e33c58865956728d10cb3b4384d91924b85a85888f19a2645e8971062cc5f893364284e516e3b49d02e4853845a8c10c30c33844b8b11762d45f8b73646a85c8ed314364618708b13945287295a33c5b8c51aa498589661b2394264c316a2e4498dd1aa658248ed18a2d42f8b71165586c992334a302ace51766a8c514e294608cb11633c4f8608a3172708729662dc5e89d0cd176344598a116e32ced192364af))))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 8 21 0x5f89b0c72d4629d21ec1d2498a12a4294cd0d914c6487f1660ce0ce6c8931621426295a1365e85a8cf09f25c528c718a176668ab1ba16625ca908321cc10e914a2cc4a8890fe2843d8c90e9244358ab17a097114569824285e8c11d2182668638c212e27cbb16609e3a47712a1066187490e186304510e92ac8f0c509f2cc5d8cd17e2c4348870639d24986095615a48932102364648991422444287f2bc2c45a86790a1625e87f0ce334598bf106314608990bd2445583b90e1225794610e14a25ce91662ec5f8a30fe2b4508bd03311208c21cc70be4982d4e923c03c2185d0ee2bc488a326c28c4f95617a2b4498bf1eccb)
(k 8 25 0x2bc2442f9aa1f43548d19a15e3348716e1aa6785692e12e1065b8c52942bc214669aa20c990b50833144c8cd1762ac4693e1b21b25284699e2045d89718615a2d4548ab17231c1d49319e6a91e08f294468b711230c3047d12a25c6385299e1a4344608ab2b42948117611a214d50bb2bca706792609e5d85693e152428d108528424c578a129c294b72fc2e4538bb08133420422cd514e25ccf0d52d433cbf07d3649b05b99a2445a85895e2044b8bf32ce91663741ba4489f10213e3345f8b51ba5d85b8bf15e27ca10fe28c14a578cd1862fcd10bd0bd24c668c91461fc8b0dd15e3545b8bf1465985f89325424cd90bf1aa1425b88715e5881264a9aa2a42885f15e2944f8a1112364134b329c1b25389315e25c5289f0e2324468dd1661925085f8a9166284b733ce1)))
(br 103
(br 116
(k 7 20 0x1ba2bc5088f0c22fc4a84f0f22ec2646892e1422fcb70a52140aa548d126ce509b1ba22c5c8af2742f44c84c95a1c43d8b917e1322f46a952294264408512dc2741dcaf2ec2dc6b09927c2dcb333453826c3e8bd1926688d0cd2fc334b90e512a27c5388b28428c4b986608458bb186334398a30f62a43249305511657864982142568508c915e3b49d12e214c7)
(k 8 27 0x22c5a8831321bc5b8852e4588971760ed2b4658bb1726488714a26c14a14e648b93b4588bf1961925586a9162d43b4d912a6086c87d1364e8c518634457806f254d51623b4144ad0ad3242b4a70ad214469b20ea4e8af1362945b8548b11762b4578a50a53244b85796e609c21865181da6c9466e80a6658fa3b42fca10d23445d8b50d521c5285f91623c324dd0bf2141cc518ab1ba5b85b8549422646e85d9a24d821c7699226c6e9261461ba5b966142588518cb314142688b10e6132648648d10aa518a91262cc6c95e16e2845a95a0be32c6089912e13228c8b13a1d4c3394374688ed1b223c588a90e51ba5086c92e2d4628b91c26385b8c109b2846a8bb14e13213a548530c63242acd90ab2042846c912182618569760ce214933845c81027096e2ccdd16a28ccd))
(br 101
(br 118
(k 7 22 0x3545c85a9622f44487b1322cc2848d13e1725585a94616a1d24e97e0f22b41e4c1384384518e618e09716a749b21a27284398212e5689f16216a5f94a1b20be5c8b517a2847292214a2fc5a8912ec2ac19cb90e5304488ad1762fc518bd08b3a49b0d914230421cb91761ca6286c8e51766886c93e1a2284970d11422e47b0991a25295e1b2224244a117e2644e8b31c20e65596e089394c3)
(br 114
(k 8 21 0x8b1262943444994213a156478cd0de17c578579322fc508c71527482c8c915216c3b84b0de192688a50f21a24a8d90a1244d50b515218e558d11660ca2d4548d13243449911e3d8558c111a1925a88f1521fc528bb1a2264890648ab2746388f19a6285595a192334488c109113621c748f61aa3a4608fa294628a315a5e82f8cd09d17a29c468ad0e4378498571662984e97e192578248cd2ac17c6090e12e21c8b14a6185086a95230c4a88703492e7486c9663443546c87b1522cc668598ce4885497a1524784898e264b7)
(k 7 21 0x2bc1dc6a98a15e608dd13e2f45f8668669521a4528b31463244489f29c29c4f8c319a2ac3f8b93643345e91e17a2a4930cd08d3146889f17e374bb10e7086e96e31c126314578971222ec27c3289518a1a45b8b91ba2849d0b71a22bcb30670f23445d94a6688d18622c538328dd0f229c3784f91a2d417c8f12e6c88703a8ce1cc3346c95e384334ab11607e5a8a712211a3145a8a12a419a339260a92749709d2fc2d4bb31ce9)))
(br 99
(k 8 19 0x4d8bb3142ecd50bf374598688b30a71ac4684f10e1266a8c13243246289b112558648bb0f65e8648b30f628c538ad136344c33946c8b512e17e19a5188308f2ec28c439ba17e598688bb2ac3648d0ab30c374ad09d25c5a88b0bd067364558c32c4244244a31ca2c45688f16a6082649308d2bc5e9727681da5c9b22844784c9861866a86a88d2fc2fc970991aa3b43285f16625c4e99a1562846283b4811426687296219a548c11b2578498a11761bc5588512e30c4690e14e284308b1152224628b712a2e44e8c12d428424c4891a2bc0963794e20c1b4971562ec2849d09d2e456992748e1)
(br 97
(k 8 25 0x334d51822b43b87f0d5314344628d528c3543549d21c2746093e2dc3346c8c12bce10af1aa2e45889d1b25f88311601d94e2946e829c79314509b228c1b24f89722c568b11222cc364b515e20c43817a539ba384689822dc4c8bf3a41166c8c1172274a905b8548af354cd16a27c448dd1022343b8668b626c528911761a22bca30cd11e3f8b31162ac5c9da14a0f67483a4a513e2b4ab1360bf294a308d2dc314668c922c2f82ace91c2344950b71d22b8709761463a4628e12242cc558e91a24b85a85e87d16a324e903b384344a90e12b455864906608568d110a30464829cd93a4910e11122b4528749664c86c87713627c528b31223b45e8bf1925c87682f9c214e6489116e1a24685b97e2ac28c8916620c5a897274e5)
(br 95
(k 8 23 0x1ba2ac5788f1161fc498bd0648bd3744f8c528c5884a8b91563245d8b514e6a825cd90a103926c5a9aa2546296e728871a21ca2ac3986d166204488a115e3144287293a1ca4b8ad10e304136628a91ca24c2f4b7166132448a33345886a9760892f450893182689d20b71aa6c86489f0c92046a99a2b41e4990e916e4e8648d51a23a4ab0ad37424ca50cd0e92ec688ab11a142728d92bc2b46e96a1aa28429ca315a264749721725882043899a2e46e8c91a2439da1aa1aa5c8a71122c4768bd1022344c8d112e2a4578c515a0ee2bcc110e1d2204498a311e3046a8ab3341666a8c11723445b8a92d424c748911623445c8a904095e2acad16a19a4389f2ece1)
(br 118
(br 91
(k 7 19 0x708c11a23146a84e8c11523446a85689d1126c8e118a648608d915a254a5039897364568e51263144a9061822742f4e521c384328d513a20ca31ba1ca4686c8e509b3444789d0d92cc748e118a2c426c8712a374a10c113a28c729561ca304458e1146274748478d12a46c95e156132284af1c212e4d8b11522445287095a14a4a88d13a374bb)
(k 8 22 0x508e114a2343f8a913e314488bd1ba3243846e9823945c8499a23643a46e8d91ca182668428c12f44a8d126c3443c8c91d23944e8d92ac384728d50b51aa334c10d52341d4dd1b25186a86c99225c4689d10e3740ac228439aa3644f88f0d92b4709820c1324e518a1823a41cc9b09b244194970c917a26c4b887126508c53342f46c8c519a354a30d519a304304ad1122646284b9ba5496607b1b2608ab0c1344344910c127c4d8a5126374304648a116a2a46e89d0609923d86691e2ac4c8a53a42645592a12614e708c5136374a3099162166528dd2b4bb))
(k 8 21 0x344558b50fa2cc448578d13144f8930ad28c264870d123c6e8608dd2dc364b908d0a115623cc11b211e364b10cd1ba598609c21c21066c8a90ab2b46888d13a6a82e4e1166374bd0e11823545588b0d12345a89b17a1a25b86095a16e3244c8bd3146e8648dd172509767282e4bb0b3314648dd0b13442ecd529c19a2e4bd18a2842f4dd14e2444a85e8ea0cd364629322c43948d0c53842d4c90c919a688628b51a20ce668dd12a234a50649ca374628b712228c3782dcb91366c84f84f9a226c5b85b992354cd0cd1722846e8e116e4e8344cd1ca314ad06299a3946c8992bcb307296e3642f45199a1366a85e91616e578b10f6244244559a2204334e11424786e82397a3543e86c94e122334709a21b23347713214e364a90dd1b22ccaf0a713e2d4204970af274438d51ca3749b0e117a324688dd2dc3345b86696a354688dd0b72ac334e11722a48f2ece9)))))))))))))),
(br 114
(br 116
(br 78
(k 6 19 0x298cf0cd184378dd0cb3642fc718eb3142fc2f8fa294648679a22642dcb50971d6374678bf1565985f9aa19e5683e8ab16221c648b931c284758dd1922ac5e8a51325d8a3)
(br 92
(k 5 15 0x5e8bf13628c528ab12e35428cc917626424cb30bd364568b5)
(k 8 25 0x658b70910a932c2d82599a3644995e2b4324b30b30fa528c113e14e2b4528d915227c488c117a618bb0c11aa30c679361621666489b15a0af234c313e244651d609b2c45e84d91a29c0647d1023242cca51226e8578931c63ac324bb1962f432ca91ba1622f4b714a364a10e30e323c658a10eb2dc618b11ba1f44c82e93e14232caf05995e23c4f8d11aa3749106186e6096a19226c578eb08130c6a89909915a2845888f16e314c70cf29431c678eb32c830628eb19a3245d90a2c46e8619b22dc254af0c708d3343f99615a2dc910eb08a3049b0eb23cab0710b63343acbd0a71564682295219a3142f0d51963ac630d51d61b4578e328420c268750c65283983b1d62ac348d52245883184519a638638a919e1b45286f23c598bb2fc5183245f1c63646e8cd05f26c204a51aa2fc608cf1621923343b85303a2fc288c113e374578b11aa16e5e8560b72444c87119621c678d924c29cad1a228c97)))
(br 108
(k 8 21 0x1525b8b92fc25ca50db3843845c9562240b63e8b91c25a85c9ae0c11f44b8ab33c1d41025b97e35c7084494e1963d8ab17a28c1345998216a2aca530c1da2f45b13218c2f4db14617a718318e11f430c2acbf1721ac708a31ae4e83e8db2944793617235cd11ce0e130c6b8a50b72f4478559823542d4cf0b534435ce30d119e35c6a8e120c7390e0c3156658d71323b4688ad0658b6344b50db2f41966198a2c424c6197e3547391a0b713e5f8cf1ce36c4683b44d0c639cc10cf21c2fcc513217e718a51a228c304d728432c5388d08713c1da438cf30433c931320b63384c94220c32c970e322c32cc51463545e9920a73046b8ad14633cdd)
(br 110
(k 7 23 0x38c3987b0e20b71be678d718e38c5e89f2cc4d8719422442a4db0db1c640831cad1be448638db2642cc5482495626c10a5996e2d4538a11022f44498218238c598a517a31c6b8ad2e436c830b3324069144328992cc458810ee12626c8d0e729c6484c85f11a508a5344758a3)
(br 104
(k 7 20 0xbb384598a718616622c618871c216cd713a10616e5c8af1361866682e4ad384448b321427c2e48315e1066b8a724c20c6b8af294274598c516e2ec30ce1126468578cd1dc2a4578a519a6582cc5c96e26432cc139c32c678b10af26c4589304d95e638e709b1da24cc109b2dc21c5498a15e20cbb2841122ecd519e10e39ccb14a2cc2dc6a95a06e608579721664f85c8c126cb51463ac37c4e8d512a2ec408b919e31c758b318628cc9)
(br 100
(k 7 19 0x27c618bf1c23b4c10ed12a4785095627424c71871942254d515e0ed354b919e1422e4618cf37c2a4768c31323847386a9062bc5c90a09316a6087d18625c7386097a2645787714a2e4679661be628a309704993a2343b96a284294bb0a72a4284bd08d18a5786196616a0c6508a509a2a4598950ea608a30a13540ac509563accb)
(br 84
(k 8 31 0x3f8e714e2bc438a10c337c5a89f1aa19a5b8bd0cb314608578e736c3348f04e9ce5284a9da16a21c509c60cb30c6f89f11e3045b97e0a138c418bf2e42e4718bd0b936c5f8ed26c6b827461996284478d733c1146089b2c47584d8579b639c6b8b91d6498114e31ce32c5f8950453140de658bf18a21c618468cb17e354c10ac6b8eb2ac05130c4a9ce2ac4385510a38c6d8b911e156678b71623046685b97e35c768eb2cc2b45c8871363b4738bf09b37c538cd0b92bc4e85e9b615e528b31ae708a3)
(br 92
(k 7 19 0x2f4c31c225c334ab0e139c768a11363142f4738cd0e120c314b10db284758629565b835cad2d45d8bf1461c215a6d8c71da3344d8851663145193212e26c5581593e28c4a88116616638c930a11266384d94a1c235cad1da60839cc3156294408b11426f8558a11c635c498db0932ec16c5096e2247687195e1b62ec5793e2f4d5)
(br 81
(k 1 0 0x0)
(br 76
(k 7 18 0x3b42eccf1621764d8bd08d2cc244c510a15a35c2b4bd1b623462833cb50aa2b44487f39ccb1aa0a135c32ce712e2345a8db1666085798e1ce3144999a0d72ec628db15e334e10a117a1f44688910a274598b114e2b4528971ae7185a86290635c3e8c70b52f47385e92e03a0dca71361b62347395e17a4f820cad2ec4282d84a94a2cc5d8df1ce608569c2618eb)
(br 68
(k 7 21 0x1965e8e70a12fc4a8bb0cb30c638cf19a384588738cd13e0732bc738cb30c7683e8a731c678678cd0e65895a1ce36c678bf37c2846586595e30c850e123c3842accb1ce1c230c9514e28427cbf19e37c334ed3042446d8ad14a33458827c5097e7085f96a6a86087395632c618cd31415e638ab16a2c4628db1861964b85e9aa718eb)
(br 89
(k 6 16 0x6d88d16e2ac32ce70b71b67085599a2c46b86197e1b630ce31761c2638eb0c31b62dc588851562ec24ce114e1c276826876866668bf1d6608cf)
(br 113
(k 7 13 0x186186388db0fa2542bcad0fe314758528c317e2b4428eb3042c45688b14e0a44e8770fe31475956196156568c5186254214d71aa3045a8eb20437c3787b16a11a6d84d95627c26cc710a14a3045e8670b22ac5f8df1023f8758bd314a1)
(k 8 20 0x6d85d9c22c42c421ca11766a85b87394225c538b13046f8284d51be4e8708db15e5a8eb0c11760c12dce10af1c26d8cf0b139c5685d8c11b62fc5b86b962196668e70cb24436c8f15e14236c739c21963b4cf124759262942ec6588713e0fa18c5b89b1da37cc10b7162304810b104530422ca51be14a768e6182708658c11c26687086f9964e831cab2541946796a1aa27c6786a8cf2dc36cb11ce3b4065284b518236ccb0cd0b53849524c19e498499da39c428b10b736c24c6d8bb1ae334c113e384ad0a51825e8eb1a42b40924888b0fe2dccb091194578bb0ea2543e81646289532c8d0cf1c4156568a718a31c5f87d19e408658c118a27c538d736c15633c911a42dc134c10af27c4e9c23acc3)))))))))))))
(br 118
(br 112
(k 7 22 0x1d225c294b70f6668b10e916a548cb0cd2643f88b1562ec4e89f1662b43a45b8c91321d24185798a116314ad0c527c5485987913e3a49708918a6685596a2c4c109d254538598bd17220c4289718204b2cc4b88332c5d83295629c478569422c4448931366c8a3)
(br 108
(k 8 23 0x96324468e913e2b46a8a919e2046e8568951921ba324490ea24cd30dd2fc688488d516e50869875152284b51ce1821025f8ab1be13e2ac699961962d43d88f1023a86592a31c254b30b30cb2ac910bf2a432cd105097e6a85a97a1562fc2ccad1be3544699217e2845589111e31cb71ce4385085712e374284d518e1423586e91e1a65e84a96a1961065b89518e2fc6f95639c9b0b71661762f44b06134c6582b9561dc4783b88d34426c890a12d4548dd1ce5284f8c70352fc6785d1123747383388b2a424c9d09329c528b11662f42cca108d142374738f60b11b4528951d22fcab0ab2d4b90c70c726c5b8bf0c7344488588f60de2fcb30b51625384988f10626ca1176668a3)
(br 102
(k 8 23 0x6989b18627c438a718e2fcdf0b11c64c8c91723445d8850af13e2f4648930a52fc2bcb31222ec5c8c73a42cc508f628c3a43a4af1b638c518c71ce344970bb12638c6d8d314e30c588a3274122748b117e0e925c6393629c4987497612e274c91461b62c4489522ccb70db0db1665083d9521d231c811322dc488b11c66a8698bb16625c718b91d21664685990e17a4081590629c1dc308b92742cc699121d239c5f0af16e2ec698e31724d86d8bd1ce488738a134427c7489b16e2ec4c8b31aa36c7190a1be36c718f205634c228850f238c5298a28cc1)
(br 96
(k 8 22 0x1be1c62f4658d12945984293219e438a709b0b736c6785d9d237c599422a432c294438c528432cad08f1dc26c9f0ad14a5e87498e29c36c748a52145885d83b90a25c4c8c7136469a610a15633c4d9422a4598a713e204d50bd14a18a31c358912ac5d8284bb264264a916e1964f86995a096588439aa738628cb14225c4689b1c633c6f8538a13a438c7495a36c284d52d41c62cc659b62ac6888114e31438c870bb39c21c738df20c314688e727c37c8918e3a4af0df097156658cf0e31b6578438db2cc39ca70db2b40d64893631c749721be38c5585e9d20e25487b1ce0ca408508bd33c20cad0d31be25c2ccad1164f867976648748af1223246886495634c324639361224585496e1a64c8791626e8a3)
(br 104
(k 5 20 0x6597e2145d895186374568d731c3c8c913e3a44688318a28451891)
(br 99
(k 7 19 0x5e8e916a2e439c2d4499d22f4598b70d32b4519961466e8a706589738c748831ba39c5b9160f63747186b1d2408749aa17216a718a91463545b9360f626c2e4711026b85e839c8b30c5f8a713234c519620c31ae588e92ac1ae588a91d2374bb)
(br 81
(k 1 0 0x0)
(br 69
(k 5 15 0x1962e46186297e16624cd516e17618a499921965886a9566f8e910a374548b5)
(br 106
(k 5 17 0x38c508db12e2cc538b913e15e4a8c537c568b116e24465885)
(k 8 24 0xc514a0e62acb50a12044f84892e1d45984f8c52f4cb14e2344a8528990ea21c678ab12e2841b4c53a432c628f60e616c24cbb0a532c32c970aa17635c7b0cb2d46e82b8cf17a204598d712a29c910d719e3a49b0a12c4ad07b1422ac488bb0ee2bc618511626485291e6989d0e90931862bc558e92842ac718a71d227cb50b521c4787b12e15a4a8588b522434c5f8b526435c5d96e162186508ab0b31c4448991263a4538b715a5e8194d309717e1dc74895294418d715e2245a86b8b523c5b98a07b19c748d30748c52045095e1e45a89107b19434c5893a2ecc937c2845e8b515e314648830aa2945f8e71ba35c678568dd10235c358a516269834ca117a2d4e92a41ba3a4528b334c5e8c50d31d2678e71ae3242ac990d31d24b8b10a936c3a4af1c6274478b717632c8507192e29425c9d0f22fc548e71b635c628cf14e23c2ac5288f0ea35c4f8db12e5a8c91322b474893136374b9))))))))))
(br 116
(br 108
(k 8 24 0x5b8c71fc628891aa39c2dc5992e16e2e46383f9aa2d4628c11ce3e83e93616632c698db18a2644b8d51ce4e83045c81496a6b86b986224638c51ce4f84e8931323043f89f0a513e264d718e39c870971222ec4e8b316231c7386b84e9624a8db0d5204354c511209117c5a8890d324ca50c72a48f04e88f2dc638e72ac23c3689910a35c6286b93e13e5a8e729c31c5c88f0b93146085393e2741865394a1726a821c539a616c6d8a92d4294d11ce4686a89f18a39c39cc70a71aa5c86d936568618ab1d62a42d46b94a3542ac4d9723143544f8b115236c4d91e12e3ac588c11ae4084e8b91d6294479065e86586594a354738891322ec284c711a196294ab0b71764d85b8c724c2ecbd1520aa2748333430c4789713e35c558c513a0fa58862932196418871362a4668931722d4508c115a6e8a3)
(br 102
(k 8 23 0x658d32a4114548a51565b84e8b7204288970a51fc2a49919226c518264bf19611e4a8319aa3243247709f1fc3883a9c22942544f8eb2dc6e8a32ec0ea10e4093634c5f84a8d52a4204b70b7152528a333c26c4986a97e1365789f12e23c298ab09308a1565d8cb2dc26cc10891767083a8609762dc678e10972247d1465e8528890a939c2947f0bf17c2749f0a53ac428870b72ec608a315a688688bb15e5a8e3027c672d4448659a20f22544487f0de274b715e354718cf1465982fc5b85713e4986b13a2644d8e309f1c6428ab06732c568e70cb2d4548b91a61962cc5f8ad1c2578a331417e4c86595223c5d8531021f45b84b0a91ac274ab0e3196628b512e384c7)
(br 96
(k 8 22 0x1922446886195a34c4d8a11261a6344a50d31dc116084a510228c638b11926785f8e318e2cc558ad0c7324870851a21b6508b317228c589ae14a30c518970bf2ac31cad0d318e2b4930bb1264a8890930fa588528a32742b4c939c3445f89b11a18633c688db2b4598a31c24f8438d71021ce4f86b99e1a2498e31561ce5f8b30ad31c2b4c90c91a62fc638fa28ca70ad18631c38c9511a1941bcd70c926c2346b8e32a435c9f0e32c4518ab08d384af0d314e3447388908d15e274c91c229435cc314636c27c719625a8648e71ae2c45a89d08b25c29c2b84130c3249b12612e4f88d1521ae418ab1c236c5184b8c91b61a4418bb15628c254e32bcbd051926214738598e31c228c5398e1ce29c8b0b910e4f89b0492bcc50e10fa3ac2ccc30c32bc548a10c335c5f85f9362e42c4b509329c29c87049314dd)
(br 110
(k 5 15 0x538c316e244204c516226c314b511a16630c6a8ab22c2dc6a93a2e4eb0bf16e548a3)
(br 94
(k 6 22 0x4b8a512a29c688d53ac26c538db1ae3446586d116428349761d6468e10549d625c6a8d71962945895613629c5d86d1522dc4b8e12bc4488f0eb3243acc516a30c3f8a3)
(br 81
(k 1 0 0x0)
(br 69
(k 7 19 0xd70c71d632c6d96a23c13a27c5598e73831c851ce568a50ad1921265a8c31b650838cc715a36c558d52e43accf0b513a354658cf1362942cc6a9d61923f8e32c41aa758a734418e5a8eb314284658cf1ce548638b918639c528d12ec488e1)
(br 93
(k 6 17 0xa517e324738c710a3842bc648790da2145c8991522cc4f8579d631cd50d53442844d86498e2dc598d11c234c9d0438be14234c9f13623c31c931b65a8578579a6344678b31c631cad)
(br 90
(k 6 15 0x1aa29c7584698e2c4354d10672cc31c5f04a8a734c384c7186478758369a64f8e30688ce4b8db0659d631c598971c64e82c4c718a29c488e1142354598e312e36caf)
(k 8 20 0x15a1ce23c4f8bf1ae2b4d10e70c3294538b70de1dccf0a71626a8588a70cf0ecb91b60922e45598a69855855861324408930ad12c09a324ab35419c6183e95e34c4c96215e34c710508ce34cb90bf15e35c5c9b60552c46989f14e1a6568d616639ccb06715e628428e7196324971c2638698af0d318633c639621e4254569720b134c6398a0af2044987d1b62c44a8730da214c90c709b2b44a8b719e23c970970ad2146294a1ae2c4324c515a2fc6a8cf24433c5f8a1344eb02e49b3ac35c5896e264388c50fe166284738b11aa2ac648d731c2fc628c9162688e11a64e80ea6994e2fc5b8398559ce35c234c30db2b45c8b71c26386b9361b62dc658b111a254538c71ae294628d53ac1622dc8d15a498738731d626c6b8c51aa38c8f0d71ce384618fe1a62b45f8cb136354628d71325782145c8a1126758b115e32c6887f33ca9))))))))))
(br 112
(br 96
(k 8 22 0x950cd1be5b8751ba32c5c8678df15e5684697e12a12a24ce31122742dc5891617e4f85f9561624784f97a7385689f1621b24d8991061625f86c95e2e44a9ae0d727c2c4bf18619e5b8ab1ba334718bd35433c5d84a8cb1ae5488115a38c24c578ea2f435c739b22e4a50b91be254648dd1562b45d8af2cc35c738af1c637c22cb71061625f8254e717237c932d415e2d4589262742cc5d13215e328598fa2e42cc5796e19e35c950b32b41eca50b71722945693613e6585789f16a39c758ad20c38ccd0b3374c50b30d52f45c8a50cb33c2cc5e8a22642ccaf1262fc6685f9c620c2cc2d89514a0ca658e31aa39c6e98a4b8a3)
(br 108
(k 7 21 0x334cb13e2346b8a5162196172538ab1662644f89b1626f88511e19e32c528a911a214448cd172172618831222644d9aa1662e46f8a71b61c4bd09f14e35c5087f0c3354498cd314186478972d43242ccc516213e6a8d319a2141946499e19e34c5a8e3162538bb2b4738a3)
(br 102
(k 7 18 0x5b85f97a30c38899057254568bb0d5152224388a119208929cbd0439521d4cf0a117a408518dd2ec3b06f91268853834c892f437cd109333c5d8c638c1865b8d11ba28426c2a4af2b4718a336c25c30c568a929c718718a133c2b4dd11e3445193a112374568a11c6344b10791862645f8d11c628cc5)
(br 98
(k 5 18 0xcf1ba2845787f16a27c3e8bd2dc1864b89d0fe6a8d105796e5d8bf1b632c51899)
(br 93
(k 6 22 0x2b42bc5b9a62fc6b82bcad37c4788b13e1f45a85c8b539c29cbd0af3444e82f4b732435c5a8e71621ae5b89d1724982bcad1262c45a8e31ce4c8dd05394a2645f8ad1ce35c6888b32c51885)
(br 81
(k 1 0 0x0)
(br 63
(k 7 18 0xcf17e2a46b9421be1626992629c34c508d70bf234569960f2738588d31662e4950b737436c35c6796e2ac5c8cb21436c688cf19635c718dd22c1a636c7196e2fc738d11562e4970cf0d12b46b8dd1ce2acaf09530c4e8c9)
(br 66
(k 6 15 0x698eb0d51d639c6b92a1a66785e8c60cf34ce306319e29c33c4f0bd224398e715e548718b715233c30caf15639cb11161d62b46993a3446d8cb)
(k 8 23 0xb709b2943d8bf0cf25c4089309f15a6e8528b732c2b4d70cb29c294870b725432c990bd1624682dcbd1ba26c4689923c1ba5e85892621c3985e92a264619aa6989d11617239c3a821c4495e56849992172468d51420c636ca50a515a2fc6a8b92cc29c578b30cb22c25c5989514a1c45688f142448598d524410e4889524c244479925e85f85e92222c6896217a33c6a8b917e2cc2ccad0ab19e4385299211a1b65790235ca90508a511a6586d9662c44c8b91a626c6487395a35c9d37c33c658a70670a734cb30a11c633c7917e264558ad0d50f25882b4bd1c633c4c95e1aa2f4718cf2042f46e8b717e354679161aa2f4658df13633c4c8ab17e2b4a90659162f4b90ad30c294c90bd1a612a5c8ad10e166618c9274eb0df1a23ac698dd05f93e374368b915a294559aa1262f47196e16e6184f8d135c2dc6f8eb116588db0a725cb5)))))))))
(br 110
(br 96
(k 6 18 0x1aa2c47386288732c688739b219a1644a853962618668e71aa2fc930589ce37c7f0cd17e35c6190218a2c45c9561be4686b8eb0b25e8579b61ce2ac6f9221be3ac5e8e718636cad0e71be648a3)
(br 117
(k 7 18 0x1be17a658638c516a6a89907918a264c31b60bd2bc6f8c31b64886a8df2942cc458a114a2744b8d50cb37c2f49f1862e4b10991622cc5487914a23cbf0df2ac1ac5084109e2bc5c85d1362d45f8c515621cb706997a264344d515610e2649d19623432c891b21b65f8509625685b8631062545087d0f616e30ccb0bf2b44c8569623142cc8f172668a3)
(br 108
(k 6 22 0xcd1923141e43f8a505f2ac448c732c3246395219231c658d32b413a1e4cb18e4386f8ab20c0f2658a922c61832c719561f45489f18a30c7104c9c62b4bf0a50df2c4b90cb2145a85697a39c478a3)
(k 8 26 0xa532c5e8a911a23c628950953546b88334c196699421c64b8b715a27473864873996354678c50e72845e8a71022645c98e15a38c4884a8e332c29c830509c623c5389127c38c891520b724c508cb34434c558b314a5c84e8af196649be18a274274950ae2f46785f8871022648909129c32c830a727c274738e312e568db2d42a46d8b31562bc4c8ad1922dc658bf1ae39c2dc658d517a2046b8b931c850c90c316e2e4599be196428bf1b62d4549160cb16e3144f8d10452544b8a51222b4314c90b329cdf1aa24c6b8bd2c4518658c519e2243d8711462cc548d31c61c6244b90e33246d8498e72842cc618e31b628c418c90db2846b8cf2c434c658b518e2dc618b317e688498cb13a2145f8e3204cd))))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 5 16 0x9912a27c628d116219217ca538c38ca11861c6558b919e2f4568db)
(br 96
(k 5 13 0xc938c2345a89b2fc26cd518a27c618a71122ac5c8df)
(br 106
(k 7 19 0xe31be27c5d8c710626c488588e32dc468719b616e27c6187f1b638ccb0e316a23c4c8a12240f221c4e9962cc498971b631c5e95a17636c4f87595a2446498a1625f84197218a12a618bb04495a2c4528b932c4189117e36c668851c6458cf)
(br 98
(k 6 20 0x5287196e1462dc4288314e2a46897e1c65e8c90e332c668c31222e46d86b8c30a51ae3c8930e2224294a11320f6344bd0bd2e41162849d3244f9be2ac5a81f85b8de2e435ccd12a25c3e88d17a1ec38cad14620ceb)
(br 94
(k 6 25 0x3f86718e2cc5d88b2dc4687b162254478991062e4408a712e33c6186b8d117e1164485f91e29c2e4ad0d720c29c6b966294649be16e5a8eb14616e28cdb)
(br 100
(k 6 18 0x1d65f8ab1862843acb709b38c36c2a4bf37c1c63acb72d437ca50810b124c619ae10e14a4e8b51ae3686b85b9be5386692a0ce38c6b8b112a6385699e28c2c4b3)
(br 69
(k 6 19 0x6786796e1d62fc3c87b17632c488a113230cd71b61ae5288511a0a53acad0db19e1d40b25f9862544c86195617e4d8588cb1b615c8d0d135c32ca515a6f8264558891b65f8a910a718cd)
(k 8 24 0x10e5b8ad3ac3ac13e7596e658a31621d62145a88f14e33c3d8c311a2545189935c35ca51561722443e8a311a264658a536c688618d113212e558b90ee20c4a8810b11864685c942172538a50c335cdf0df14627c6b8a70d715636c5288514625c5496e718758d71122544c87599e2c4688db1c66693a1543ac5b8b314616e678931b616e26c3186d1a21bc3d8cb1866b8c709d38c4a88f06197e2e426c61962186508931ae18e3e89537c1c65f8d119e29cad0db1d635c990db0b711e2b4eb29416e24c37889274638448a513e1f4378811266f89514223c4c86895a1966d8e333416e2e4eb1ae36c4689511e1d6568cb13238c8519c0d73ac35ce31323446d93a32c38c7595a1c6204598bb1962c4a70cb2343ac6185b9ae3446d87f1c6668758e329438c950439563347184a9961a2508d70b117e2acc30d7294df0cd1a22fc498d71b65c85c8659d66785d96a31c79)))))))))
(br 106
(br 117
(k 8 19 0xb115222c5582489f0932dc458af176214214cd2cc2dc3287d1be2d4468c735c214810e726c37c5a89b1222a4408ab2f42dc2a46d0fa0bc2789716a0fa2f8af19a2f44e8c332c39c3b8308d3192578850d32f4618a93142cc2cc891ae31c24cb10b139c2a4910b731424c7394a5082789f14a1f42dc9d0a131434c950d32c416a548be18a578498c52f44c85e9561061e44c976087314638ab30c30c5899a5682cc9f12a19c124910d321c1cccd0cd30c21c5996e17a4185497610e4c8448c12ac092698a916e6294e10e2ec29caf0af1ac458b318e14e4485d8c715e4985396a0932bc8108730c2044191e12a5283b8af2b4d1)
(k 8 23 0x2544984a96e0ea5c8cf0cb31421c24495224d313a2f45088b08d07534c5a8489420fa22c4e88725c6d85099229cc113e718cd1ae2c41a62e4688bb16a2ccbd07912a5885b0991dc21ca719227c4d8a50ab0ab254588c911a30c628b913e2ccaf0af17626c6b8bd13e224598e312a33c2cc689524986b8d11562346d82d97227c4d8a718a33c910931a24581e4e30d117c638931661c65289b18a1366486185f1266d9426f8ad0548b12ec3487d1121523386f91628417a6f8f227436c5b84696633c264bb106172578a710e2941d4a91966984899215234c6b8a718a1765c88912e2f41f4d1142152344629562c427cc930432c488db13a2a4628b110e22c5095a0ea2bc1989f14e304588bb0fa29434c5f14222c850d30d32f4254ab0f22a46585493e284448c9334e7))
(br 104
(br 115
(k 7 21 0xd712a3245289f34c638b11b616a31c930c919a458bf0912ccb710e1ec4e85a8bf1a633434c9f1720e64685594a19a31c9519e6584e9321a635c5f87d19611448823ca71324983897a116638af0bf17a5b85f8cb17222ca50cd17e20c65956608a3)
(k 8 26 0x718b519e2ac438a105b9c623c5087f13e30c438bf17a698c70639824e813e23c598751561ec3e8c534ce335c38c6b8c12b4668648518d32746b84e88936c2f4990b51a635c8f0952e42e49f0b913e7183b8c514227c3a88b1122a4b70b516e638448c717e26c31c9d15223c7186992a2e432c5e89918e5396217634c548b111e0c42c4b50bd2743a8650fe152668718bd29c2bc7d0bf11e38c548831ae26c5392215e4c8488d719a2648b05c97a568a30af1522646b9421ae32c3498e558578b914622c5587f1361366299e6f8718d30e3314458cf0db2d438cd71462a44e8cd29412a5e8991422bc2d4638fa0f2628b314a14a20c254db17e284c10cf1b63246390a0df33c718af18a2948f0bf14e23c5c8af132214678a524423429cbd11e33c4e8c51665d8c305597a2fc4c8d31862cc428a521c284428b50ce1dc4399a28c2ec1c65e85f106578c70872ac468a514618e618cd2b4eb))
(br 102
(k 8 24 0x12a5d84a94e13213a264cb16a4f85d96214e6485699e19e5586589911e324558b10e62846b89116a548658c512a2dc8d0d316e3245c89b2f4518568a3196639ce36c408bf14a0b332c284468cb20418e658e715a1ac408b72c4314508cb29430c6797a1ce32c528cf2a41ce5894e1125f8638cf1624c80ece70bd32c558a317e5c8639ae1421b62fc9317a2a4c937c0d736c6596e1262049b0fa13e5884e8db2ec4384d8db1726786592a19e36cb50b72fc2542dc9f1965386d8cb30c26c24cd714a29c5c8294791123b8a318662832c6196e36c2dcc511e16e648bb14a2fc5a8a32cc2ec990c111a2e45a89914609329ccb0991964b97a758e3)
(br 100
(br 115
(k 7 19 0xcb1a62bc548931062845e8638af1662d4498a51c633c5c8d32b4478578671a63ac5f96e04d95a19c4f86312630c3898e32c2f47596e1965489122c244a70cb1d63d8758d326414a2a48f0ea2844c84f8be2f42f4890e331c1f4bf15e1c62a45e95a11e25456962608a3)
(k 8 19 0x16e32c6386395a16a5d8951161b62b44a85a8d309526c4088733c4885397e12a214548bf2dc5d98208b3045d8a91561f4bd18a28ce313213e2c45d8cf0cf0bf2945b8b112e6286d96a0d723ca907311e4686797a1b62a4628d717a33c518d327430c6d98e09b2245487b18e1e46788d0fa2746b8a717a4080b66d99e0b649849916086508639ae1165f8a90a12c45e8a32b41962f46989222c618a316e284b937c35c27c4a9962fc37c609b62ac0bf2f4db0bf13e7189d0972c435cab0832a46995a19635c2d4569c61c44687512e224578c71765b86585e9be34c6b8db0752dc4c8719562ecb90971be35c578d3314519d61ae36c5c8c315a33cb3))
(br 98
(k 8 24 0xad17e17e31ca513a18e5d8699522ac6b85d8c12e4304b70fa28c1e4850a10fa5a9c630c2945c8cf1ae1d45989714634cbd15e24436c32cc30a52845786597215e5f8d70a117634c5c8619661a6568a315e5e8618db2dc2e4598db13e28c6586d9362d4639626f81b6639962c43a88f1322845c8910db1962c42cc75136186458659122f42ecb90db2842846d94a6f8a70cb17637c638d713e29c588ab3041626f8c72bce70254449be5785e9761be4d86f8d722c37c870b125c3e89d0e20bd37cb307b30c5588d06b94a37c2a46b9ce17a718c32b4102578ab166608738cf21424c304cf1561be618bb1c64786794e19e1366b8ad16614a35c5d9c630c4696e28ceb)
(br 96
(k 8 23 0x6988b0b714e30c5d8a32f429c9f0d7176548b506b9864e84f89518628cc709f18e498478d72c42ecbf08b13e2b41d4a91222c44c87d15630c2c44f8a718e25c488c32542fc6194a2d4cb39c152739722044d8cf06d17e2744089b0a731c2445f8db136528548c723c14a5f95e1ce32c1acc72842746d91a0c339c4789d11a34c6d92a12a678578619ce33c5b8bb2f417a578bf07139c5885894e33cad1461a62fc5987913625c578bd0ea1ce6385f99e2b46d8a32d4e305189f33c548db0932c42dc27ccb1b638c4192a12a36caf1560bf29c2a4d31627386d9660a133c3189310634c2a4589961ae5c8679c610e618659662ac35cdb2741b61acd716230c698e32342fc618b10a133c718d30db20c5194a15236c718ab2b434c27ccf1b62ac7397a758df)
(br 117
(k 8 25 0x1ce35c38ccf1b61864f86392a1be4185f96610a5386f92618612a35ccf18e6582d44a84d99e30c2846b91a2bccb12e1861ec638639b629c718b51362fcdf0df1425285d8d717e34c6f89f13624cad0c31964296209f32c698db1ae2b44984e8df33c32cb7156294a904c8b518e29c4882a97e26c1e4970a72a44099639c24cd30d32cc6d8a515e19e14e7385d94224438c931022c4599be0bf37cab022ccb31c24cd31be39c31cdb08718e5495a1b632c852f428437ce711a2944286196e29c548d323c2dc38cdf09533c18e6f8fa26c33ce70d736c33c6f8d7136548738d318636c638da13e19e6f8d71c61ae6d8d32740c732cdf22c31c6b8bb1321766f94a1c632c618831be1c6578db12e2c42a4e715656832ccf1c62ac528db2d433c4a84a98e2bc718df1ce2ac6d84b94a1b65397a5c8a3)
(br 115
(k 7 23 0x38c5984a99628434c578ad1066d8bf19e2745d8538cf1666f89f1460d32dc6f8bb1662fc6d8970e333c37c698c71b612622ca917e33c519961a62fc8f0ad19e2fc6593235cb50e318e36c6788311635c4a8ad29418e5b85c8c737c4c8ad106588618db1ae33c468730f2244458971621c434c308699122a42e87b31c5389d1760cf172176449a62c45f8a937c254b513e0d636c5d88b1361c41a65098e29c5f8699ae38cb707f0d337c5d93228cbd)
(k 8 26 0x37c4f87d1ae1be5685690a1be5a82ccdf2ac34ca50c71a64e8658df14a2ac8b09f15a2fc2348b0f22145589d15e2545185a87198632c578d30d310e5086190212a2fc5b8a10b738c698af0952ac2acad14e2cc519726f81a4e32ec1a65b8811322944a87189d10e254408ad1326585689530c1866f8bf2d44d8a30d31722b4970e32ec4287d13e2bc679221861be30c5b8991422ece312e26c4286198e1be5788116a34c30ccb0fa27c678a71726b97a0a11c630cbd1762b46387196e33c698d72a41be5c8294df32c3286f92e1c65a8a31522ec1be5c9a62dc2e4c70d335c4d8cf2c42e4db))))))))))))))),
(br 117
(br 115
(k 8 24 0xcd0b910630cc516a24c578b1034906294658a7112106588c313234c518932042c4529b62fc1b44c9921aa126608a319a688608df1461925686f9621922dc6f91a10e33ccb1a63348b09915e2e45b8589162b45a8bf1b634c648d125426c134648db28c2fcad1560de26cbb0c931433cb11721462e4a72f418237ca707532c23c469161b65e8b515635c3445a97e17e5d95219635417cdf0df0cc5a86a97a0be2546b93a28c314688bd29c1244a95e18a224498d113a2bc4a91613617cbb0df2fc35c6f8d515634c619422dcb305f9a217e4e8971be19c578b30d72c437cd50b32dc518c90c91a22dc9513633c4686488d15228c4e9721522c4bb0a119e2ac438b73343245484d9aa5e8598498de2c46b8bd1565a93e0449925687110a2445b83a8b323c618478ad2c42dcaf0c916224c830bd2ec37cbf08b32cc7)
(br 109
(k 8 20 0x992dc6e8ed0b71363b48d10e29c154bd0451da3345696212e648364b7176334338c91262f4698b9274124508b71723b408a2497a1a24383b8ed3043b4cd0ed12e41866992328578cd0af2dc2dc9b1ba2fc5882889930c2dcb30b137c548679723b4468459125286e89317a27cc70bd15a1b25b85e99a15e234b90bd20c0925f9621623745291e0772fc689021622fc234cf2841246f8b729c0a92b44919a648ed21431c5e8c91020af2f4ad17e27c344df16614e2cc5c9462dc668ed2542843b45390a294598810ed3344d8529322544b8c7126324d7)
(br 103
(k 8 26 0xf221c20cd906f90634c6c8b92f4384768c509f234118c311225c250e1172234768c50872f4170a11063145c8769362dc538509b2224330df10e3b4468891362086596a17a2e4768c50cb2d43f89e1be10e5e8ed0992d44487f18a3586584696a2e46285b9c23b4314a707526437c658e32a49515617a29c6186310e27c658ed1b2304a305a89532c628691a625c708b92c437c5a8c517a2a45c9a21be2c44194a0922dc508d11da2acbb08d10611a3441e4a72f42f4950bd264254b10b123c24c4294a10a4b9d218a284748bd14e2d45c89f0e91724a8e33342d45086313e26c2c8e914620c6682597a1e42f8668e11624a821cbd12a34c618a329c2f4d11da2ec2dc5a8951da29c8908517a5297e0a6204588d90c638c368950fe15e628608cd22c5f89f0d90c127c4596a3b4d7)
(br 107
(k 8 23 0x2cc4586a98e1923789d1b238c2fca50e32b42b4bb14e0a522c268591c63a4518cb14234c294669662546a8bb15a5b838c5196e1766a88d14e146588c71a626cc50e312a364638b116a23431ca517629cb90850d9254668ad176162638df13a35431cc50cb224870e31d21666486f9aa2e45684d9620ad2c4d324c38c648d916231c2c4d31822fc4d88711637c254b506d162234a727c35418e334a115e6285b9662146f8628e326c38c9908534c15c8d14e2e42e49f16a558ed)
(br 105
(k 7 25 0xb31a2284718c71522645587910222c498a507f1b45b86290a1aa478598751466e84297e0d128c5f8b118e3243c8519565e86a8519ba23c4b8a7234314408a91a2264324c711622470822c972c428cbf0a52dcad0bd1a2304588851924f86e8c511611a5385390e17a6885e9461625f86a966075354748c715a2fc688e125c3449f0af1d25b83b97213e2f4c91c64a8ed)
(br 101
(k 8 22 0x38c4e85d8dd03593a5985d95a2fc718992dc2c46094e14e5e8374bd0e929c3b8991b23242e4b711238c750a710e6f85f83b8932b46f9520bf37c2f4e1172122588710df0bb27c8d15e1ba5386f95217a4c85795a17e6485696e13e3745f8e313a6692a1ba0565b8a7172478538bf0e3334970cd1b212a548dd10e152488bb0548de1ec970c32bc3749b1621ba2bc4688929cd509506324c478e91ba30c3b88918217e4e8ad1b22e422ca90d92dcb508b15a2bc5c8e91c624c4f89b1ba17219c4897a3842c4d5152638ed)
(br 99
(k 6 21 0x95192458bb13e1342d86f0ee30c5985b9262145089111e1c23b4568c91aa588e90df18a354478e90bd21c4c8b10e929c4886a9662944a8568df3447084f9ba3b4670589aa3a4718e11da578578459be3a4bf)
(br 97
(k 7 21 0x3143f8528cd3645c8568773843548908b24c3346a9761a220c7087090222c9d0a513a5f8578cd1122dc708dd2643445d86a90a24c6c94e0cd364409621aa548364e90c51b26a88b1522dc668e12343645496a1aa3746887f0a71aa6685f9c22e49f0bf0d518a4e8b50a5374438b10d5334469661422a45d84598a16c578930fe6f85f85296227c5d88718a718ed)
(br 95
(k 7 24 0xad1c23b48719a364608a10df17a2ec7689d06e15c3b8a510a23c518c11b23789b0bd1461ac769a21a25384c85a962294479ba0ea29c428dd1da2ccab068982364768bb1c64f86e8df1c23b47196e15217a688b13a43346c8ed1c228c224769ba29c748a10fe34497)
(br 93
(k 6 17 0x6c8479262f46288d1722245089f0cd18a284b70c52946e827c6c8dd12a5b8e32bc14a384bd19a374448b915e38ca70af16e38c708c919a3743645b86d1262e44c8812946892e0af3546e8b115a234648a516e6f8ed)
(k 8 22 0x6e8c50a33845885e8c62e421c8b10214e314951c63642f4719a20b13a46c9923b4af0d51b23346e8ed1922d44793e2a43143144597a2b44185692616c3249f1360f24286e8d111e1ba4584d98a1a2448ed0e124c7195e3a4df0a30c537c6a87f1a23a4970e909b09b28c6488f1d22e4c504095e3248b1261aa548428d50fe37ca71320a52e42b4d5192264d91da0c91ac7088f10e18a6c8c1122264e32dc1825e88516a21c64838c7510e6687196e224374a90e323c3644395e0f26f8748d11923344f9aa16e22c318a90569923549715e2f44084d99a11a6e98a16e19a5e8b51c211e6e8df11219a6a94e3b4ab06a89d2d46e86c98a3045882c97a1aa4a82f4a31d2578748d91a212e6a8df20c38c6892214e3546089d3343a4668971be374ab09d19a344708d90d12f43a4dd0c12c45784693638c6f93e0913146a8c111a37c548991425b83549315e2345e9923b4b3)))))))))))
(br 115
(br 111
(k 8 24 0x9f10e33c4b8c51422ac4e8b70b131c2ac459c21665f8384b9176418e904c84b314db08718a36c44857972264810ab3342e45e8b30d61722cc9110e16c6d8508e913236c4f9561f40ac4186a8be5d85695e6985b8bb0b5384638e924c314314bb1c22c45b8bf19a3a49b0bf0e52f4708c71d21ca5d8db1aa5184a8a115e2ac3a457966102418a317e1423147493624c18a678dd1664c85c93a1663a4408991064b8db30c2241e4b113a24c2acb312e1ac4388114627c618db1063843344e97219a699961662ac408ad14e20c4389f1ba1ca628b919a156618970cb19c6a8438b92745e85f8bd1aa708598db1c25785e8e528c1ba2f9763a4a9)
(br 105
(br 114
(k 1 0 0x0)
(br 109
(k 4 10 0x28c17cd50bd1aa5b87d10a1925786a95624c638a9)
(br 104
(k 6 17 0xa70e62dc2b86091e16e458a31021b44386498e19629c5295614e5782f8d611e1b4578a72cc29c658d724c21c5189514a324b9)
(k 8 25 0x29c9f02b15a25cc112a0429822046b88d12a25c6a94e5485b08f32c488af0a715e4d85389b10221c578971ac29c29ca117a2a44a8ad0cb1122848f11611e5289b0ad30c579da17a17a4d85118216e324a113e2446585b10e3f85c8c10c917c5a8d714627c4d8af38c11e3045197a3544b88715e2a43b46b14e38cab0368972e45e8c30b91022f44694222c5a86695610238c448972bc3a49f33c284768c912a29c2d45115e2e42082b42a946408408ab2a42dc9109f1da6596615210e608d50e622c4689b16e14a768b5066902678910fe19629453972146304e308b254930bd0cf0ea648648a22042b48b0a12d438ca508b1424a8b315e15a2ccab06495a4d8568a532cc708d1263b4668791963a44b83c9aa1121ccc10b510e3046a8af19e24c9106a8be38ca9095112284618a52e4bb))))
(br 99
(k 8 24 0x5e90613a618e11a2244728548872ac3449f1621c22acc53043388d17636c4d8b30ed156116648c31362cc678768cd34426c618d128430c8d0dd0dd284bb0e336c7094625430c708890c31c226cc91c6162394b30e32742cc718e1162488728b51462c4930e12ac2f47097617a6d8cd2dc24c468590bb1a4628629661162ccb118219a418e30cd1a2518589b608f194468911762cc5a952384cb0911c232c5581e9621dc3a86687f11e27c8b06d15e598438e127427cbb0b315e1b49319e1121545989511e2746791a11633c429861620e4498e111a3e8608e12fce90c11923a43b4459c62543a45e8c916c2a4b30339865885996a1c65b8518b31d2558718e93141d45a87d12a5f86194a1c62a4cb08118228c388a92bc0ea648e326c374648e31962745f8c536cad)
(br 109
(k 6 20 0x28c17ccb1722145d85e92214632c8b16215a4b82493a14e5089509d196314428bb12a4c89f0b3172214458ab2dc529ca2bc418c9)
(br 89
(k 6 23 0x1a2234538bb1c2374648689462dc5e85b97219e4e86592a2c42c4ad0478c932ca90cf2ac2e45498616e5f9ca354418a1)
(br 114
(k 7 23 0x1622ac2aca918a1c23f8b51a2608670ab1a23148f1322344e89515e22c374668a72dc678ad0b71822a45288b0a7334648cf30c16e688c313233c3e8a510e4d85c89b0bd29c70844986274374971a21ba5b8ab17633ca309d1822945a8a917e0ea478359560fe23c558a20fe2ac668870dc3244491610e4d84c96e0892ac4989511626c678ad16e298608cf13a26ca30b72eccb)
(br 96
(k 8 24 0x196196324294509861465782e87d25c629c60ee32cab0a71c230c9313a07190e6297618a18c5586d2d423c3b96e17614e418e30d50f22b4a30a716a1626e956324ed0931c635443857893334478dd08f126648668558ea3b47187f28c3145c89d156354658651ba3b4972a42ecd7076843875112569961b44e8b515e2fc5d838c87314508619ba00330cd70932dc2742fc9316e324e10e1152518769563348b0e118a2ac5c8ed14218a5d8a70c51da29ccd0e124c384b70e13241d42ecc51da2944e8a711e324cb27c3242accd1c627c5a8d71222dc3b4648e313a27ca31aa1863845b8dd2ec2846e8a316e3997a1ae3b45e8e917e2bc5184896e09f3b45e8a916a2946e9561561d46303e94618c8106f102294cb09f14e2fc4e88f14a4983a8a119a2bc5b8419262945e8d718a4c81d4932e4d1)
(k 7 21 0x6184d84e8673146185492a658589a22d45e8d70c5196196588bd1421b46a8cf1265584d9920558f2658c315a3245c8d529c1ba688b11da2b4538c32dc71824c768c31ae2849d19e1fc6a8a71ba2acbb09f0b72c4538a91da2b4408d71a238caf33417233cd11aa3245f8d719619a5d8e118629c548e328c4588f))))))))
(br 113
(br 105
(k 8 22 0x2dc5594a304304c50851965c8244852d437c768b31ca314b10ea0cb314728dd14e2dc5c8b32a41b26a8df16e1d48d05f172394468c535c10a3e84290e3243986912e1d44d81133c10a32ca310e1d45d88d1ca35c89132254508af0ed1ba23c5386593e37c2c44a95e16227ca108f2dc6785c8c519e284c90b71722bc6e97609e558588489a2354628c928c3644f8b912a314538b719e5f8588b91922244c89b18a6b8e50ac2fc448d114213c5b86f90e16e2fc9519e27c518519da1a2294b10891b26b8e524c2bc678c117e16e5a87d0a32845d8d13842fc628a513e3245b8a31ae394c7)
(br 99
(k 7 20 0x5c91a2843e86793629c214749862943046589b1b213c768bd14a244af0768bd2e4508b514a568528bd1b22a4408a727c1225a8b91b25d826c4c9422bc3787b16622c528c339425cdb0b70b72743786d1a22d41a4cf0b51cc4f8d90a10a726c5a8458e65686094a648324314cf16e36c9b12225c768df1662bca30bd15e172748a306f1925684592e15a629ae15a087294b91d2314508d71b21161326597a0a13146c8a727c29cc91b65f8e1)
(br 93
(k 7 18 0x3946099225c3944f8c11be5c86497a1be2846d95e19237c5a85f15e5f86f9561be3943789b14e10a4f8a11da13a578c517a6185e89513a2c44c8a71361fc5b8d5172314d71ba0c1324578ad11a15a558db0bd10a6b8990c52fc8704b8bf0be608dd2442f4e10509ae3245a8bf162374d9)
(br 111
(k 8 24 0x52820c499a217c5487b0fe294b50d52e42e4a711a1266e8b31b2021cab22c4297a166579ae1a24f81585f1263a4458a91462946e8d91ae2cc970831723646e89716a5b86c87f1aa2949b0ab11a3744399e0b10ac0acab17221c2285f0ed234678930ab2f4cb08b1ca3744b84c92a12a4184b8fa27c5b8af0971ba4986e9021722ac4c90e09f3545e8ab136508e90a135cc30659622945385895e3a42e44b88b22417a458ed2b44c8d908b1562447285594a3a49d0bd28c22c5385c9ca3a47f0bd1d22e47b0b92d4bf)
(k 8 24 0xbd16e15e2dc5a8890db0e915a27cb92ac528993542f4a314e11e5f85584994e2fcc90e90e92bc2a4b710a6182dc519561ec3889b17a2c44b8a115a6283a4bf1862dc5485495e08d0ac4b8af126558ad32ce510615e1aa2e472942314528b711616e468748ad1b63544e88d0f617c4c83f8a5394478ed14e33c6296a16a244a309319636c5b8b915e5f823ce517e22c5e8ed1aa2dcc906a9422e4378a51862a4748a71062bc9b0d519e2bc568568b72f4e10c51962844985f9b615e5b8579621da2dcc907d1ca3544e98617e708578e53a416a648db33c6892e6086d8ab1960ab324628b5166728bd0a308f2f4659ba0ab32c2f4d527c3746494e1ca2b4628a516a27cb709f1ba36c498c90dd1dc1fc910cb25c5b86090e29c5a97e10a3144e83e8c528c4a8970a722c3a88d35cd9)))))
(br 111
(br 101
(k 8 22 0xb51863143b4194e118a2c4618b52e42d4931360431149f09513a24c5a8128b116a5e82f4951cc2f4e50b11ca19c810b51a6628f60f22c43245f1c23a83885a9a22843e8b91c224cab0ab1b2324d704d0ab1b2324548db17e24c7b1a65383a88d0ca30c5c8c50c51ae4f83a8c52c46d86d9ca5986b8c90ea1ae7286b98a2542ac578bf3b4314768e12e4324559a20932445596a36c890b9045384628c91ca1423a86292a0fe254498d31c222c9f1561c2538d70db14e668d125c3b46b8c50a717624c4499212a35c5397a2fc588b50e51ae334ab09713a22c5d8811562d4b92942745583a8a51ca5485294e22c5984b98a20c5d84b92a075344b517a30c3244f8bd2e4cf03e8c52c46485389528417cab1261924484a9a21422c4b53742f4274a51c217e2d46696210e2743f9561a24984e9b6374c7)
(br 87
(k 8 22 0x34c6d8e10db1c26786d8b11c24f8ed0b112e1b6649020bd19e709121b65584c8c91566189220c152678bf1663146a8b51ba264478b10810e2648628b119e16c3d89f30c33cab1d426c588d31a22cc708331aa35c6d94615a5c8648329721a2708db044972568ed0bb3142c4a50e135c2ecb30c9162618679ba458e91b20c915c224528e61a2328c31ba1a226cab0db274374b10bd1c25c85582a483324708c32046b8d92dc254728ed1ba1ba648d716a2e4598599aa36c618c51763643246c95a3a4a1)
(br 94
(k 8 21 0x1722fc6b84e986146698628b93241a6488810c21b2538a51ec1fc6c8ed1a6558b50811224c83088b33c1a64888b2242ac264d71862fc489261862ac328c511235c678ad2a41724885591224c4c86c9862d4b30559ae33c33c991925d86a87b1a61125589d1222342b45c966172478599262ece105992228c21cab15a29c30c990bf2345d85f8d31764a8b52c41726189319a2242e4c716629c22cad1562d430cd517614e244558c935c34c5b9c2508e90ad0a1089204ab0ab2fc4c8d50ab0e65d8698ab23c6482acb72e42dc4887319a518558b91aa264a70b533cd1)
(br 80
(k 7 18 0x29cb107d1ba6489d11e13a3946c8a72e41046e89119a4d85895a1a229c4e8b71ca2e4ab0b51722246489116e708669661660f65c88913a344638dd19226cd50c9176354c305d99230c6989917237434c568c72c44f8d53142ac628b712218a5d85b9861c2599b60b7364568c511a384364c30c32d430cb30dd2ec729ae1761666c8db1aa1266687918a18a5b8b50b335c334558b31aa2e45a986768e9)
(br 105
(k 6 15 0x6e8bf0dd1ca568e9122498499a2186428c90dd156294b709515a394748d12c42b4c50c51ca29c688e92e42e44988f17627c648c318a678b3)
(br 73
(k 7 21 0x1921b65f8569da17e6389f16e19a6785688935c364769660be6a8769563945a833cb3244354bb0b70ab2d45d85a94a2742d4b33842d4384bb19a19a6486695635ca90ab1b26e8548468812cc2ccd70b32644a8648cd2b4678569ba6182547297607d2ac5d9162b435cb716a688e9)
(br 66
(k 7 20 0x13a688810d11ae27c6a83c99a31cd918a15626cbf09b2244886c95218a4c821c9b13e23c528bf1ca2e4c90ab2c43445f8cf15635414a6488d16e26ce51ae374bb16a1b22a45f8ab1ba2d4568394c91aa5c82e4c52c43744598e1626686a8a913e2aced1226184f84c94a1f4438cd19e29c3f8911ca6d8e9)
(k 8 23 0x768c91ae374748c30c32c4790e934416230c628c91e47b0c31d24683c99e38429c5b8b919e23c26c4118614e264529023442dcb10e216e4f8669c217225c6b8e12cc1ec4d8d116e2045888d19230c7f1d23384d8b31da1c426cbf17216e354768a5244708cf09b2b4748d12741e4678679ba2745b8e911e344618bf0b93b4ab0c919e15a638c50732fc4f8a30bf2dc488c31d26d82b45f93a2c42c45b9660b2314a511e1923f83a49717e5c85c9ba17230c950970b1254648db1ec334e10b90a53144d8d71ba334768992042fc6695610e2dc6b9a214a234648b71c22546688f29c2344a8cd132679166c8bb))))))))
(br 109
(br 114
(k 8 19 0x1ba28c4d8a510e3844f84796e0a31bcb917617a2ecd70b71362444499615a11e708d7196364af0519962e428cbd1c226c5788114a6184f89b1ae19e578d90c5182354b90b92dc448498b715a4e86b9761127094219623c518531362dc708619322ecb306b91e3844889f16e2cc374a51aa538578ad1762cc334b709928c708a71b20c628c4c98a11a2545289918a6192e11e294598e10af32c6b8658c529c31c9b08d166384638c11462ecb70c127c1a4448b9354ab)
(k 8 24 0x29c491ae2644d887106324378970e917c5782b4c922c408b71863747098e05095e10e5c855112214ed0973742346e97e0aa598508cb31417cb105588311228ced0af2c45e8b30fe1d25f84587d374770b9354234d70af2643a4c716e324619820b713e2bc3c8710f63542244b8c52144985e89315e519da32c568ab1ba16e1962dc9710e3142a8950a92943145b8ab106519c232415e7099e31ccd0a10cd17a224384dd194338250cd21c5388b0c11ba1ec748bd3141461ba608ca29c8f1720aa2f4b30c11d25b8d50e131c1d2354768560562245c8b62bc112768f21da478dd16e4283a4ed18e25c628b91aa374951a2324d30e10e12ac4b8c31362944789f16e0632945389b15228c5e8cb0c5234509d22fcd9))
(br 107
(br 93
(k 7 23 0x31856986254588d11361424e8af1561a2478bf3946789119a3146c8528b90ee23c678970af1b44e8931561b2394a316a70831cad12a2d4538831a63845089108114a4c86d0a52cc2b450895274558cf3b46e8384c51fc34c5189910a2844a89d1b23b4b705a93226c62891166374d5)
(br 102
(k 5 20 0x162728c1122324394711723445a87d1a6224518ed0b32dc394cf1063146e8d9)
(br 105
(k 7 20 0x18e28c618749822f41d2608be1623683a4c112a538709121466e8518c114e344970cb18e2f4628a71a224cad09919629c5196a192194af16e0c528c5b8589d25587484995a2bc4c8cb0e92fc3a4b70e92ac6e8c123c254b90ed15a598e5)
(br 99
(k 6 17 0x59820cb511a11a498a315621ce90a30933a4558b51067686084e992458748e5182658468308be1f4508649161d23044f8a511e489861964d8598931362fc558ed3442343a4c317e25c4d8c912a2945e8dd364708c5)
(k 8 24 0xe128c588b505529c458b30da3445e8b70489ba2cc5883c96a2345e8b90b728c344950b31362f49d0b724ce917e6c86c874972204688c913a23c568b71aa32c7690a0c334420cbd1921161d24f877364598749ba2743a4ad0d928c6a8344e925c5f85996217e25c5b8d11222b4528d51ba4d89918a23c658658528b93645687f1121bc588bf384c10c117e182518a514e33c5a87095a17e4988b17a162344b305199e3545e89332c146708d116a5c83c84b9823845c85b13a2d44d85a8a3124458608de21433c6086f2343049117e10a3a8a730ce50569c21da518729963146a8cf1d220c5b8588cf14e324688c516e106708b914a264479822746c95e0ed13629c458b33945f8cf186324658e916e20c4c8d117a314ab)))))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 7 19 0x8f18e33c5d8ab16225c25447889294e905594a33c4392219e23c6e8bd122294639362cc0be3287b0d63a43149f05f1dc448cd17626c5383e8bd1ba25c25c3a942158c70c52c4c107b12612c2fc8b1422ec628a70bb1924b86396211e2ec4b9820ce29c458b30d925c639360b62ecb52b40760b4639520ca628ab1320a25a84c99a1565883b982518568c517a23c264a10ee0b2558b113e0ab294810509024385a8bd24ccb)
(k 8 24 0x3f9aa24c0bcb114a23c5d8a107736429c3f84997e334519a210623c538d515e368658c515e448548bb16e3449713214e2dc669160bf1dc54853926224508d923420c438cb0c623c5b86a9266383986096a14a4787f0f628c26cc519a1941d4c715e2644486592e1965593e1aa314354af18e2c45c85a96e1a22dca50d51722dc6392e1aa6692a12622c6085f90a14e5085d8d617e29c9b0a120c214568a12c45799e748b31ba0ea11e6e89710e1b224c748c33546485893e182354598390ba2b45d8c91ba5a86a8cd29c2cc2b44f97a1ba5d85996217e6096e16e2f46e89f0a72fc4b8d90dd2d49509f16e3a41fc499a20aa2b45e88119a2344c9121b22f495294334608ad14225c4585696e374528408b314e1ecaf33ce1)))
(br 103
(br 116
(k 7 20 0x1ca16e2f4429ba11c5d87294a27c5f8a91862e45384284297e2f43b4648bd284588c330426c5e8bf0992ec3389f1461265b8b333428c3b45f92626c294a7162344478c325c30c648cd0e61ec4b84f8cd24c4298e0a11623389b13e22c26c9d10a3443f873146294830991662f45d8971922dc32463962304304a72bc2ec2949d1522bc5c88313e29ccb)
(br 102
(k 6 21 0xc116e2b46a8bb10629c18620c648952b42bc9b0a717c528bb17e24c29c5796e12a25c3c90215e629c20b73846c8c310a6e8b91662d45e8a3)
(k 8 27 0x3545687f1621564e9c21c2398990cb25c13a708950aa3543989e15a5388b16e6c8bb14a314428b51460c91662e46e88317e1ac2648b0f22ac5384396e6c86c94617e428658b9192374b5176224528c33b45789b0cb0598af0d2294cb32424cdd0dd28c344bb0c90f61e45289f0861dc2c88515e438314c91a24b86c91a196364648bb1125f8294cb1323444698615630c6888711a25c9b06e95e2145f8a515a588648cb0872d4324bf0c92ac6e8bb0d11564d942728568bf0a53845b8569362742145f96a1366a8d10e131432c568c510a2c4648d125c32c6a85d15e324a10e5176324508b50ad19615a318a913a528a33b41745d8ed2e43244d8b117e24c658a51862bc6894e6081ecd90ee2345888b15e24c5d97a1da30c5c88f0932d44f8d917a2bc364a10e532428ca70ed1764b88318a384c7)))
(br 101
(br 118
(k 7 22 0x394608d125c4886c8ad38425cb71322f425c9f09720c1cc469761c22b4608bd1263c8384c118a31c728d11aa2f45d9462c41643e8bb17a24c74936093394a10d509d364448a112a2dc3d89b13e22c7297e0a51d21acd91ca27c6a8b117a2e4508c52ac284608ab0d91a2528528e12644a8bf0e12741e46c9aa1b25c95e18e22c498670ee224568c517e10e728a30932e4488d506b2ac254af1762f4b50489ca2d4c3)
(br 88
(k 2 3 0x3646e8d5)
(br 99
(k 6 18 0x8d0cd2645f8ab09d2a422c933a4264af15a294518bd0a116e16e264579d218a2dc5e92221c568a53943a4d91823446e8e1)
(k 8 24 0x16a74829c5a8a91067498a324378970e90fe5b8870e923c5f9b2344568bd1260338b71423749d07f2f42749715216e5d8c5126748598ab0ae2f4388a912e344378ad1e4364af18629ccd1aa28c0dd2744a8c31a2186628bd334334bf11619a25c6a8ab28c4389f11e18a1764f8c314e3345588f364e104989111a5a88f1321265f8cd08909d16a334a12f4224af18a0bb12e4e8a114e2a425caf0d51bc5e85791e1265f9921a20e62fc478cd3a4a50b515e334ad02b8792943387f14617c4985f93a13a6686292e19a29c4b9661362748708d17a274579226183345f9521d26c8631020fa488b51463542fcc90cd3141fc6294223c578ad2ac1a4488a91162cc3989708d0f26685992a2044d8408378a26187497e156354af05e9222fc568c515e5085791e264b73943345788f1b20b22f45489d1063245a88f15e384c30e518625c5f8831362bc890ca136508b913e12e628629ba344c1))))
(br 99
(k 8 31 0x1926887d17a244608c51723746685197e17a4d8a50a31a23148b0c11a25b864893234354334c92ac1726491e172344ad0af1a2598558dd1ec2f4648dd16e5d868986728d916a20c4b85989b1461ba334b911a2ec1ba339b219a6186c8d520c4784197a05f9462b45b88f3446e9322d42446c9561223345b88f14a2ec5a8c32c43642b4dd1a22d4438e5304ed0a11ca1425782597e1226186a8e50b51c4b10af19a1da5c8b51862d8598cd0b63d85093a19a2fc6c90e13a394bb09d25c29c2cc6712e2745784496e5586c8b11da6085684a96e30c348499562d44b89d18215653861976648418ad13a1f4578cd1da23c61916748e1)
(br 97
(k 8 25 0x2d44a9aa2244889918212e668ad0fe2fc588668d929c334b70d9182344588ab2bc1825e8bf1aa479c222c0f23746a8a113621cd91460c45886c8dd16233826cd918a458970d52d414a6c9221b25b8b315e2b441856853897374648d1304e906c9d2304648cd2a428c1ac2d4a13543844e8e91ec2885f1ba15e598b110226c5d8a517a1dc458ab17223ced0850b72744585f8e13645e8431120bd384c10e12b42fc970c11a22fc4489715a49828cbf0bf214568b51825c85f8d129417e708932bc2b4648c111224c5294e1823a45b8ad13e2745c8d12cc25c2f4b91d21e4688af1322fc468c51cc314324e91822b4ab0ad0e124c528ab16616e578bd334e5)
(br 95
(k 8 21 0x708a316e2ac508a516a2cc5c8d516223c1025788719a2c4498ab1aa27c648a114e294c10a33444e8d90649822245a8609c20a7304a10e12e44a86093e2f44e8508af0fa2e42845e9b23147086e98226ca314a13e2ac648709720c91f48912a0c924ca716a14e5d9aa192116518bd0c13842d4d523c3046a8e118a1c23145e9420ab0dc478e113a5c85992a5b9ca20c0f26c86a93a2545287b0559aa10a6c8a51667289919a1dc4587086c9ca1cc4e8a52dc26ca916a166384558e504d9726c85c9ba354a3072946274bb0d910e2e46e8830f62947095a7683b42e4931062642849f1222343b4e10fe2dc688a90b914a5e99a15e2eca316223c5382acc50ab07d244dd0a225c26cd50bd1aa5385c9422cc5d8b139410a628dd1c22bc438b1304e9)
(br 118
(k 8 19 0x459b2648c50731160fc2685b15260889045992498609421b2518608e52f43049d0bd1422241589318a66821ca313e3a44c922142394648ad1aa142608dd18a4b827cc119a2544e8d519224c33421c4f9822846a89513224c489d236404514e6099a254688dd1aa364729360f221c648e91ca2746c95613e21c254e913a1c2408931322946a8709425987087087519a608d50ab3946c9465783a4cd1c2192688649ca10a568dd0e51ba558558e11922a46e98a0e62746e96a15a334728ab1ba528668af1ba324952ec3644d84b98219a1c4b30bd1265184b9ba17a708498e52341a25e8d918a354910c1192344304b30ee2544e8e91c2374a10bd079364708ad1ba5286a81b4d914e24cd118a374708399925586a8cd0cd3840d8a50d52445489d1263a44a8a11ca364af0c51c2334428730c52ac468a50e12b44a8708c917c4e8dd2ecb7)
(k 8 22 0x97172274528690e62a45a8c11122c44889317a18219a6295e374314608dd2dc2bc5b8d90af334648fe08a478708708ad2f45c84d9a21725087b16a2bc304a50a12ac344d51ba0c13846c8931a21262847089d354428dd19a1725586889917a126708ab099334384d51b24d86e91a1263845e89d1b25996e72838424cd509b344384a3394314d91721c25982a9ba538728af0b509e2bcc10e50a72e4559b218226c5a8d13342e4468a10b92ac394dd0a534420c5584d972374cd0669b2284b30dd3846485e8af1422cc558b5224b70bd1a220c284559b24782bcc91c23546c8d125c364324cd12e374728870b51c23749f0e52cc374648e129c214ab0491b2334d506a99a344508e11b22ac990d90e5354708912e42d45b8bd19a304728e11ba324a52ece9)))))))))))))),
(br 114
(br 116
(br 80
(k 6 24 0x648dd0f22b4408890ea27c33ca306f31c7589d0c72c4548b514e14e324bb0c72e45e85394a1d638c2389b0d22746688318e6585e8cb1223445396e1aa33c4989b16e5f8d9)
(k 8 26 0x19a2342cc5e86397228c578830cd244378d91165b8468cd224364b118211a324608b110a3546c92a11a3f84695a18e38c274cb13e2fc2045e95e06f2ac950832b42acb10831924898a0eb2cc5f8bb13e1c45e94a112244568c11762f42f4971462dc32c6391a196314d905f324c30c1196364364c30c31c63745c8eb3144a8cf0b310627c608450e22e45e89733432c6e91617a6a8b126c2bc5e8e31d617e678528af1d60a65f9962b46c85f94611a2fc678af10e2b4c32a4354658af11a3747585e8a51825f85f8bb1aa304ab0ab26c30c910bd2dc3ac5e8c311e2b4c50c331c2345e992538678b314a3745b86688331c314639623ac2ccb904b1d632cc90c517a19e528971d63245b9864c82cc851b22246589d0f22545d8eb19a1665b89311e2c4d10bb1ba30c1a4b30bb29c26caf162186608648dd10e3ac618d125c30c4992217a23c2489d1d62a4cb0bb1863ac488e3162304a50d92e4b5))
(br 108
(k 8 23 0x166234490be2843e84f97e39c7186b8d11c6418c51b6186679820491b6314469825588b09b18a2e4688e7166324588cf07390a14c598c118a1f40b82d1c60fa3289b2fc22c5c86f1821f44b9ba18a1025f8db2f4a30b918239c678d12b43146b8b31a239c678739924c85984e9862e45e89719e344588a11ce18621cb51325b85b85b8831165f8951322a4568e311a33c649aa1b612e618d51663044c8c90cf2ac3788b0d71865486b8db2341bc890ab25426cd103e8de52836c4f16e4785295a08d30cc532c3245089f1562b45889711e16e488e116a2e42849b0cf2545e8d10ab294ed)
(br 110
(k 7 24 0xb90df2c4318730f2264308711c62f4448718b91ac37c8b0c724438c810bd36c2dc588db24c5089b05496638c5c85c9ae2ac6384597e1be568639125185985997a29c508b907d16e5181e9560932ccbf0b3264448b510226cc10a11be0c439c6384d0ce194548d61044186113a24428cb118220471860956648eb0c107309929c3c8871622d4b70b91223ac6f869136478950b71be4f8ad0b114e23c8114a324d1)
(br 100
(k 8 23 0x2a46f33c33ca509729c30c1649712a4e85d91211a2fce30b52ac2cc308719523285384b89e2fc8f0932f475996214408b10c30c7344738739422fc2e4759c206518a5f8e71d62348b0b90bf314bd06517a6584b9662a421ce30b133ca308d13a0ca518b515214658848897284538a50a110a4f9be0b930c768a919e23c4a8b314e1ce1f41e8c312e6587096a18633c910b917a294488e131c7593211a39c3849516a21c6182f8871f42a4a10bf16a23c5e94e0fa558ed0cb33c6f9820bf3043e8951ce33c388a1132204718b915e668438eb0cb1761c64389915e3ac930bb2e432c768a92ac37c5d8c727cd5)
(br 113
(k 8 23 0xaf19609137c658a91165e86b9422342ecd51460bb2845785794a274db06197a354891622544781bcaf1222745a8eb0af2e4ad07d1721965086515a2344a8b111e408658488971622f45195e3acb70c70a523431cbd1ae14a6d8659162a4142578d711e6a8659862c4870df17e3546d8bb11630c418971d64f86085a88d0e625cdf14228c30cd71aa36c2e4af0b927c35c5f92a1be1c4b70c332c5385c9623ac930b915e2fc658a315a274598b117630c7589f2ac28c658439422c45585093e2b4c5)
(br 89
(k 8 24 0x4986d9862945685695e39c5b8b904b9863ac5c87f14a1e4bd1462142f4548b511e2945189b1122c4df04698237cbb0c11be2143c8ab15220c768b714a17a5897e18236c758b11562545789335c2147398e08d30c0484d14618c6b8951da23c558b715a2f4528db18e3045d8eb32c32c758a91122fc6b8ed0ed26c6385b972196538b133410a5589915e1c45a8579960ca6184c98e26c5d89f1b6678468cf16211e33ce70832e45d8af14a35c7085b861906568518c126c2946796a18635c5a93e3acd1)
(br 81
(k 7 18 0x609c236c0b2608892a43049918a2743845c8619ae39c35cdb19e32c850c30c538432c8f1da378678e71c25084285788f17c678b91826881acc312e2ac4788314239c5f8d71942e45f8e71ae30c688e131c3446d84e9c21b65d8ed1521da2ecd718233cb10508e72e45f8cb1822bcbd0e11b612e1ce5c986176678d70db1a21747088f1721dc7686795e588508db0a12e47386b15e3b4bd0b92fc284c126c6a8eb)
(br 73
(k 7 28 0xc10ab1621ac3297e2a45788b12e2645b8b510e274538bd38405890a2d4bf12e708459761765b82494e2a44c9aa3b42f4df0c133c17a608df1ae6185f8df0e62647689d1762c4608d72842dc5f8a119e3b45c8d733425c4389b17e35c738950b533c4484d8c315233c419821523048f0a13b455826cb51526a9961963b46a8b10b92dc26c4f9ce1aa5384c8e11ce1fc538651121ccaf344354658a913e30c4a8cf1826d8eb)
(br 65
(k 7 19 0x1ae26c6794231c15a509761425b85d1be23c5f85c8d706b972558528bb1562fc628b915a2dc6f8c730c2ac6b8a90c32dc6f8d5384678509621aa35c608b715a1a4db21430c508ab0b71be708559621ae354688cf0ad224619761aa4d95e18609e548a118a35430cad0d72ec30c6b87223c2b4650d715625c4d8a12bc2bcb70c11ae2bcc717e658eb)
(br 84
(k 6 16 0xdb18230c6b8708d72fc3348b0c129c22ced0459c2448448ab314678668c317e17e678b70892bc4588f1ae09e22ca508b0865e99615614a659aa15635c5f8a716e5881943c986244478e716a2e4708c5162688eb)
(br 76
(k 7 18 0x17a528688ed2bc6a8c512217a608cd0b739c1ccd70cd182708609622d43845309b2e42945c8c713a244578971c235c608e70e715e659b618a12e658a515a15c5c89b0b914e6084d99e18a29c8918e12e3044e9c20f26882489d1722b4399ae618eb)
(k 8 21 0x1aa2ac2ac870d613e708571161c2578559223ac32c6b89d0d72846d8d51c21ce68827c768f26686a8cb31c2ec528d22dc5f8af08514239c5b8af2c4758c60cf15a21c479762dc3b46887932c488709561961f44388f0de2dcdb0d10d732c7089113636c5b8bf3042846586f8b7344668ad22c628eb1cc2fc528d70630812ec379aa39c2fc2b4e12c43844d8a536c2ec39cdb27c2ec708c11d436c7096e1aa136384af0d535c5686b8ee1363989f2ac7597217622c4485d8cd3844d8cb1d6304bd0b71a22e45a82344914e2944f86d99a2dc3448b16a11a768cf1ae5687097e26c3443c8eb32c2f47383e93632c27cd115a29c5b8eb0b91365598212e27c4d8db37cc3))))))))))))
(br 118
(br 108
(k 8 24 0x492b44585f10e6988911a2a4508d105104321c2b8350a11b4398891a22ec21cc710234cbf05f18224c538a11162c4dd04190e2fc5b8d11125583283e9422a4538bd12e2acb31ce0bd2dc6f8cf1422cc0da608ab34c738b11523549105f156344508d517e1aa588ad17a29c458e726c2f46386597634c32c5e8d51be2dc5993e2244988d0c70ae10e46877136558a90892d431c509a23747394a1360921aa4b99619e458dd0ba1ba5186796a1364985f9562c42acbd0df28417a4b96639cb90a71162dc4d8b50c12ac1444092e14e498558b724426c458d3284214244b71ce29c4a8d52cc2cc5f88d16a2f4358cf2a41f4508ab2c42dcbb3241bc338771322044887108533c4f87b12e2e42ac8713a24c448a114e2d4e109b1221ac648a102596e7485b9261ec23c6394e17e2845396616e4e8e116a2eccd)
(br 102
(k 8 27 0x3a46b0528d6698358c213e6484292238c2a47198614e2646b8c517228c698e32c42bc6996618627c328d30c52344186a89d2c4718b936c3a43a49309337c6a8c91b615e2a4498731be274449861265c8970931a62bcb32842842fcd30af3a45185f8a12a45b8e70c935c3a4951b61c435c648b727434c6d12e2c42c4598b723c2cca70649a64c8748851ce4887398e38c7b0df11e25c538d710e1ce518bd17217e2e4e918e0ce2546b8c712e5984485a9d2578618fa4d8748d30c50f6598b70d31c64785785f28c38c790e717a28c9f0599d24d84389b132274b93042dc2dca31c620c2dcc317e284749a216213e2945b8a713620c2dcaf1ce608bf05713e2dce90e924c6b8b50e3182518519a231cbb03d8b7146578a51922543e85f8ce23c15e748a32742ec5b98229ce1)
(br 112
(k 5 19 0x570de1d24b87719e2645b86593e1d25e87494a16e648b13044e8bf16a28453895)
(br 96
(k 8 30 0x871221cc4b8711521e45e88508715215a518439221cc2f8890a32ac3c8850cb2c45d8b70c51a64f8658d31464c9ce1a67482b4d32cc32c830d31b62ec748cf16e1e4689421ce6a8df0509a632c2f4e314e3446f93612246838ccb09734c6f85d9b635436ccf1d215a3146593e152468659561d26886586d1562ec6f8d126c26c5698e528328771322f42e87b14e26c418a315632c294d11aa14e7386d8c514e4387398e37c7486f8e9224af0af15632c4b88915a31c2aca70e727c598578ad26c7484b9465c8568cb0c52ac4b89b1c61e438c5c91636c23c628d31362e4a30e31b6578699d237cb505e94634428cb31362c4749ba1c61745a814c9711e21cbd0892742f46509709e0fc3988b17637c578fa10e5683291a15e2685b85d9d2428b10bd27c38c539ce1a62cc990b3354c9)
(br 104
(k 5 25 0x6585b95e1127389b1c60da5c87317630c3498e3742bc8515a1e46b8a913e3a45e8c918a20c5088d)
(br 99
(k 7 17 0x2b4468bd13232c34c950e32dc6785e9ba354618458d51862cc518b717e10a569d20c32b45f8699ba3a45a8d51ae548748d714e2a4408a31ba24435caf17a30cb90911d255835c490492ac488a51122b46187d1ce25c32cb71725882a4851d232cbb)
(br 92
(k 4 13 0x468ab16228c4f8e91222f4568c31926f8dd)
(k 8 23 0xea32c2c4a31162544c8a716612a1c62d8b30e91b4548a7176244428658b325c6798a23c6e81b4cb0e718a1e44c8629522c4a32f41ec518598a116c4589b14e19e5d84c9961325f8629d219e2f49108330c284b12b4d304285692e06e2643b8c312a76c359522ac578b134c488bb17e224c913a2341dc5f8b114e1cc428588f62cc2c4890d72a44785193a25c35c9f1d2176176508a913a2fc618a71c6254418a32b435c35cc31d2254518b115e2b45397a16230c7493604127427c6992e18a5884e8ca1d2538ad17e2644483d8e91124d9921ae2dc4a8e914e559be1be196698c915a36c748718d32844f82f8699c64c8619520df2ac910c31963685699e11e156518a717a314678e30d326c34caf11a2fc488719be3a46491219626c558db0a22b4870699962bc4f8e90d71b63a44f9be528558ad3744b96a0bf13e1923e8db14e2ac508559621564889518a6f8cb12e2b4d5))))))))
(br 116
(br 108
(k 8 21 0x3f8c716e3547383492a2645c8528d510a31c6b8b91ce2545d0b70e71fc378d32d41a64f9621622545286b8c51e45a8699aa1aa508e71462a42a87a0d114a6b8c512a354738a9162268294b713632c294b50bb15216a36889354638529ae39c3542692a2c48f0c514a14e5589b152264688cb16213e5a8d518e39c8d0e70a512a214d713616a5984d1622ecc106993e196264368b11ae204b712e3547393a10e2d4638b91ce116538509625683043c986254528b51b62c44c84d8a714a6b82f88f1462744a8b11525587590612e5b86b8b72e4bd0c317a35c6585e93221c4e89b1462d44986b9822a45c8b1102284569ba14a11a4c8328e713e224c51421ce4d8ad0673445e8658b72741e4b51ba2a4cd)
(br 102
(k 8 24 0x196384528a911e314718548d312611e5d86d19e38c370bf15e5e8304348b912218c5086e4f86298e13e38cb30628b91c21b8a126c6483849318a5b86789513e1562947706297e5b85f8d62a42fc6991e1722ac4f9661024d88318e324204549c235416e3b97a38c450d30da38c5b9120710b71661b8ab1021fc4a98a38410e6287531c384a91c62245e8d523415e2fc9b196244558950950ea5984e93e1c44685b8850ab1dcbd09f34c2345f9521a66a82fcbd384102558698862a4c505f9521a4648cf18a384c71c6308658678bf2a44f85e91a2ac284658cf31c2bc9b1c218e5b8d30851ce32c6988913a2e46398a38c9905292626c24cb307f27c648ad12e2245d8bd0bd2bc638e32d41ce658bf0ba254418ad16a0bf20ca50eb1ce4c85f90e17e2f489176176294b709f1962dc6096638cd1)
(br 96
(k 8 22 0x5892a38c3a89f18e2fc2fc4f8b11222e4e70d713e1ae678bf1c62c4ad0d736c12a378a90ea38c588719b63445f91a1c6458698852ac39c468bb12a2acc90950ad2fc5d9c21a638c6b8a30bf26c4886f116324708d127429c738d71061163b8e308b3246d8e12942fc718e71c22c46488313629c3449510a2cc579261ce35c6d8d114e1b65286393e1ce4e86b93614a6986b8c713e224b11c25a86187713a2345887588513a1864b8bb1022c4cf06d35c518648412bc26c9f0e320c38c739c21c25586b9b65e824c7097e38c428e70e731c2fca712a1a622ca509d2e439caf0af1c631c810bf14a6d98a17a36c3a8a109b35c438b90af3144e8ab15217a538810af2fcdd)
(br 110
(k 5 16 0x1162bc3887914214a49885112274628910ab16a29c4692a2e4eb0bf16e54881)
(br 94
(k 7 24 0x5f11a264688a53ac3ac15a2545895e4d8c31a22483c8ea10a4f8a103a9d62ac648579b638c658c313e39c8b04f9d63681a23a8a112a758d711639c4b93a1422bc5c8d517e39c6194612e32c6a8e718635c7186115628c5795223c3444d8c314a39c429761d6354548a51ce30c5f8db1a22646589f146628b516e38444881)
(br 93
(k 6 16 0xab1522bc638a30c739c294b70ad26c618e11a232411e698b915a2a45989f19234424ceb18e6a85689f08b1aa2a44489531c6d96a1162dc354eb136344698e12742fc6489b1262946a8e11a232c85)
(br 90
(k 7 20 0x3246f1ae18e3acb30d30fc24c508e114a324a70e218e468379461c65b8cb0eb17c5886a8d31ae3244a84698e1a6448c50e72b419cb11c64786386b1d6344518d327438c5698636c284358589ce24c688b31b64f86983982f14e1ec4e88731caf0599963542f89318a38c708db19225c688a314a2747f)
(br 87
(k 6 19 0x698eb05b962106508e30f635cc70d32fc738468eb3244d8678d729c324c31661d614229cc712a38cd506986f284648db09238c7595a15a3ac29cc91524587585585f34c73893192628e1)
(k 8 21 0x284738c31022fc4c87b1ae354708b11720e1156458a33146789509519e39c708c51562fc234d719c1a235c498ab1b631c4c96e13e588d50a52fc354174ab18e628688e7162508628c717e5c8428d5162678738479421424f89111629c4a8d118a569a60cb0c9284738b117e1ec6982dca124434cab1ae638699aa384528d127433c36c9d09f31c558a517e224598638bf13e5886789f1625086391630c10a4694e17e6885389f126274508b135431c5f86390a568428a7126629d60cf3ac738e31961724e8c3192344518c508b3543f8538bf06d116224cf1b62545b8cb13e698c71e40d339c8f0ea21434ca506d1726a86a87a3443ac7f0e715634c9d1ae13a294b70d312e568738d71aa6183accb18e34c568e718a28c708d72fc0b1274528933ac6985095a678758d71aa184408a306713a35c5598e2fc498e1234a9)))))))))
(br 112
(br 104
(k 6 17 0x15a3f8549961cc2f4bb17222c4686996a1a65189d1320ea2b45d88f1562fc2b4bd0bf2542742bc572e4588b537c2bc2948510e1f43489916a2343a89512237c448dd3346284589d10e33c658b318a30cd5)
(br 102
(k 8 24 0x6d95a678910a716e15a6792a28c36c9d11a1a6274b107712a5284e84c99e30cab1ba15a29c588cb16424cb506d99e26c4e8a711a24c1a66788a19e2c95e0d30ce5686996223c618ab0aa2d4468951b45d8558cb0ad192538c30c32c44188716a2ecd908512632c3a8af176608e30368eb24c658bb1b630c3aca31b238cc50831a62fc4487d11a16e658dd18a16a4c85f99218a508d51b238c810ad07b32c6f84b9b612a5b84b9aa20c468608b71be448699461be588870d52ac33cbf1b238c489521a632c5b89714e21c488bf15e0ab3045793638cbd)
(br 100
(k 7 24 0xcf3642a4df1461265a8e70cf23436c8f1721ce428bf19c4086d8cf1466983391218a34c6f8539b239c8b0529be224628eb1b234cbd0d91d62ac468b514a30c598d319e5d85a8b717e1d46f8d71ce13e5498215a254558b51ae3ac4889f0cb24c4588d0952f4364a11461466286f9361d65c8c31a61965d8238d730429c6f91e4e8dd)
(br 96
(k 8 23 0x3144f8bd0ca2a42dcb311220c314388830fa2f45b8e31662ac679760bb3149111e19e1aa598e713a2acb10af19e3549b0599626e8518890751c62e88316e2645a97219e364628cb11219e578a50d91c428cb907f15e23c5d90626cd704295e2944b85298a2c45589f0c535c1c47199e071204b50bd374ad0cf15a3145a8931ce0de33cb717a126698588d31ae4786b9ba19639c698eb15a33c9f0d50b738c4f8eb2cc950738ab2bc18a4f8b31c61042a88f1561dc314719ce354679261265b84990a10a69828cc519e4c8a909310a2a46788f16639c950890ea5c8679965f8df)
(br 93
(k 6 18 0x698a91ba2fc6b8d916223c5a8bd12e2741be578d31d62c45e8d92b4364c50ad30c12e4f8dd0be1a45f8a71ce3145688b32c15e2f4d318632c294eb18a5b86b8e71ba2dc548431be2cca3)
(br 90
(k 6 15 0x29c4e8b91c62ac578bd1ce2fc19c579be30c6b8db0d71aa30c5e8db10a6c8598478e32dc6e89f0e630c5e8d915a36cd3)
(br 84
(k 6 16 0xdb16e28c5e9be1be2fc5c86712a2ac37ce709529437ca316e65821c8b17219c4e9aa0ea2dc508b303a2942ccb10df2b418c3a8af13238c8b13e2fccf0eb3742b4598911462c45288719e2fc2fc951b6698d7)
(k 8 29 0x11a32c2b4c50d729c6709f19e39c8b05998a528ab1862f4d90ea0d936c3d89311e2245587d14a3544a8d716632c1fcbf1421ae5b86d9462f412a5c8a116e2646d89b19e3548b0b727cdf1ba18a3544486f86299e32c950dd2e428c5c91a12a5284a97a12a4f8bf0bd1b238c6195a7586f8d92c42dc6f8d71b23545f85f8811aa264478cb1162dc4f8b11b23746b8a32b417e508d9254618568bf1b236c5897a698354d30d32f432c670bf14635caf0cf15e4085e8cf15e4586f8ad36c3ac5798a1161165e8671aa34c628cb3641b66989315e2dc518d911e39cb10c51b26190a17e36c5e86d85b9661aa5f8af1ba35c2c4ad0bf29cd30ad30c354619b23146786f8c51662fc4c8d918633ceb24433c2e4df17a0932f45c8ad32c32ca31ba1222c4569aa15e354759861ae2547588717236c5198a34c9d))))))))
(br 110
(br 100
(k 6 16 0x2bcb339c618739a22ac5e8db19e274c7172136344618cb15e2a4df05f98e254598db1c66686f8a931435c6389514a30c628ab10e39cd9)
(br 98
(k 6 16 0x698cf1622a46c8c716e1d6126589661262cc6c9022f4274698b31622dc468bd27c24c6990e2ac1e45a8b111a23c6c9c61c65f8db)
(br 108
(k 7 17 0x1be17e718b518e29435cb91ce1be32c528b530c264639061c639c810a51724987398216a32c2d4a7172304618a512a39c32c5f98e5586599e11615a7597a0d70922847194e27c738a91062545186596a25c5e86b98233cb1)
(br 102
(k 6 26 0x32c15a658bf16a6886d12613e1acb10a316e318d710e2844786894a1f42841e43e8232c4478bf16a34469966162608af0d11a624c5984c94e4a8710eb1a26d8598d31b6244a90db15e274c706f9621a273902126678e3)
(br 96
(k 6 18 0x538a91662545e8d513a0eb2fc5e9621d621cdb1420a32f4588730c62cc36cd118e1665c8659a63a83a8d114223c538731662a4ad1ae1d62dc6a91a17225439cad17e35c3988d20439c538bd1322c46988d2444d8df)
(k 8 21 0x718718f2294248ad18e14a3986892e2145086a8e724439c9d0a128c5885b89d09928c508d70d11c6568890e71425c8508e72444a8598a3186354b137c30c6886d9622145f8b3093166528a3156196294688b12b418e5b84f9662c4468912841a64f8bf0d125c344990712cc354a7156294344ad1625e8528b113e2dc639727582dc638b313a2946d87d1227586d88934c558a31c617e4a8cf16217233cdf1ae5484c8b318e29c36c4199e1865886389119e21c589aa0a331c9509914e22c5488916e38cbd0990eb2b46d89b162354bf0588d338c678ab18e15a598db32caf0d11621e440838cb115a6f87597a17a6385c8df18e4f8688cf14e32c638eb2741a2398a310233c5c8e721c2cc7592a36c38c3c8bf15a36c4389f34cb5))))))
(br 108
(br 115
(k 1 0 0x0)
(br 106
(k 6 15 0x8d38c4b89b1662fc5a8ad10a36c508b90669662e44889b1922fc244bd37c2e4b106596e176628c30b516e2a43f88b2cc4184f92a0fe2b4a108926c4882e926264eb)
(br 98
(k 7 23 0x35c4c87197e2ac5284498e17e2ac5a93e1c64a88b0e31ae4685f8529ae478a70a525c2dc9310a1c6508cd1862e4488db05b0c322c688a119636c4c84b99216622c6594a12e2847b0d727cdf0528e310a2844b8c91765b8950b728c5e8830651862ac468bd29ceb)
(br 94
(k 6 21 0x6b8478d72dc678b514a334408c312e2e4172488cf0bf2ac468479a21664085f8d71ac234b10251ec5184b986264df13615a116519d60f22dc458c119e30c408fa1c6638274e31d635c5a95217e6d8d3)
(k 8 24 0x6b87d2dc438a938c698ab1861c66489711a29c6d8cf18e2e44285f8c916230c368658951625c8910b90b92846785f91e28c6b91a14216e5c8cf1263444c8589922546d8fa0ca35c4a95217216e5f89b0852ac618619ae12a35c5c94e4e9be0cb0db1961bc618932dc5c895274264658611861bc4f8f213a3e8d10d704916e658a333c16e29c9d19638c688a11462cc4d91617e32c6889714e4788d3ac2dc658c319236c4789513e3046b86b8b316e32c5c9be2ec35c5d8953aca5027c8714e7185594a244608338c131c4a8cf0c919e6f8bb0a53445c838cbf12e2145c8a511e36c4a8d10a9324589d618e18e7193634cad0e30569c65f8bb12a324658c319e35c4f87117213a13a658ad1c6254598c91a2154eb1b62a4b50194448c31722ec5296e26c3e8a115a758759b62345a8d11022a41b6568890f62c46885392a2a4254b90d719e2c4478db2443443394218e618648db186469be38ccd)))))
(br 106
(br 117
(k 8 18 0x37c892cc3d83887d12a4f88716e112274588bd0324492cc9b0b32a42cc8b07f23ce70449522c43e88b10e334152378cd15e4a8b517a6586698617a2cc15c9519212a5487b14a12a458b71866286b89f1564184f8738b12cc6b89116e2746385995e30c30cc52842dc448a911626c20c4d88f34c31c990c718a2acc916a1766195a0ce39c5b88d15612a31c9117633461846906538558bb0991225788b10e176538a50c92542cc5d85d24c11a5d9861925a8418c92b4d1)
(k 8 25 0x156122578699761a65489916a17c32c7d09918a324548b51fc2d4cf13a2345e8a105797216c5088b0fe274698cf09508720c6d8bb1524b8a70db1365a8c930434c8f13e7188519a35c58861838932224588a70de1a64a8588c3284408698bb2446485986489b2144686f156254db0911c636c459a20b336c5f8891a2162558951763e8698c31922d4458619b616636c2597e25416a688b32ec930b31a638c6899e1a62cc618a914a32436c4594233c5798a1ae36c558e31764f834cbd0f20f22ec5984591a428b50ee1622ec418771660ac5a8792bc648428bd30c5089f2e4df15a0b3156294448a90ce1724886795a19e579a61a62e4990bd0f22a4358b710a33cbb1622744f88d0db1721a6488a715e2544985795219e5586d90227c34c8913a22cdf0bb21c344a11921762a45e83e9a210e5584593e2c4648a1304264408910d61ec588cb1722ec508c9334e7))
(br 104
(br 115
(k 7 22 0x2dc2d8b51622347585b89f11e6389319a21c4d8990f21f45483c89919224c308a910e2e43346709f34c4488f14a2cc2546998e33ccb0ab11e22c4c8af18e3344d8791b624c3e8a92443245e8649a636c448cf1262343e8c719a19a659460cd32c518c71a62849d18a0b92fc1d44f99622c2645d09920424c2f8cb0ca22ca50cb28c6685f96e15e11e4a8cd29c6b8518a72f4c1)
(br 117
(k 7 21 0x37c08e5e92a12a2344f8ee1b65a8670af31420c4f8429b61563a8bb152678629661be19c5a8d32fc1dc2fc6492a3f827cc133436c5e8991a6314448b3095304668e329c304c30c516a24c870c31b64784298e15e2fc6788518e23c4388929409936caf1c61fc3a84194a19c5a8d318a2a45d8c715615e438c311e1c631c5093e334ad)
(k 8 23 0x16e5a8991ae3142b49d0831b62b4c10a72545885a88f18a3043f88b34c2dcbd38c38c8d19a2a414235c34c8f1922dc668f627c5686b89b19a19a5e89d0fe19a5a82f89d29c5685e92217a4586693e558990810fa2745a88f1463145b8ad19a264b10bd15e0c25b8cb13e264589c61ae12a6587716e2445086b9261a62445d8af19a5e8378951b64c8851b426c1ccc91a62dc2dce3095244324d70b12641d4254911962646b97a16a35c8d05716e274bf0bd1c66691219a26c3389d31c16a3145195e15a5588b11a678468678bb1c6538510fa1564a85b95223c2545b912176518459321925a89d1621966389f2e4df0a11a618e6084898a1b6668bd17e2745a8d719e2a4a5)))
(br 102
(k 8 25 0x498ab17616216a3c8ad0c630c408a31a61accb17a15a314274c30da33c448bd142254699320c32c4b706b13223c588a717a5c85d92218a2ec448790a730c16c2f4d309730c4a9521ae2545e8a12645c85d8bd28c29c7b15e608498c70b728c538590a22a433cd3186214c939c6d8a50509b62942c4cb0db24c4a8710ad196314638b71ce408830ad0c327c3a84098a254638e710633c9b0db2342c4a70c319e5e8508c316636c628b715a33ca90e718a44830cc519e39c910cb2fc33c589321b62c4970e70b132c598c51465c8d70b91ae2fc548bd324df0678bd26c19c6d8fe1b62ec8d0cf1965383c8451362645093a1326484a8cb1322ec6d87910e1265396e11a1b43b8710b936c4d8bd19e2fc5087f07f26433ca71841f44c89509529c890b71462c4468b931419e27c671b65a83c89d0ad304c30a11b61f42fcc309b2f44687f0972c430ca717618662966758e3)
(br 100
(br 115
(k 7 24 0x15236c568bd0bd16e214254428eb1165688d04227c338479b663817a4589b31c8904598e488468d330c34c990db16e2f4618b31123ac7d17e15a2cc31cdb17e5783589b12e294398cb1322344a8890b531ccf07918e588758b7146498568b717a5381d4c716232c38c5f10217a538890ba18632c5395a26423c930b127c5785397e608c5)
(k 8 20 0x2f4678d712e2245c8304a115a0b922c3a8489525e98e1761cc5c8a325431ca51a618e5a8658bb1122745b8ad10223c468b531433c5f926718851320ae0a5314930d62ec284a90c50ee678a705391e1762a4a50e60ca508538c5274db0912f42f4629ae18a26c678d720417a4989f19618a5d8b119e448c7031ccf14a6d8b118a2145e8a111230c6b95a0be17a448c72fc22c30cbb18a19e5e80e4cb27c32c8914e5c9be0d731c31c6f86b95e6d86d91617e32c9f0c72247186597605f96e6589115e35c6993a0df35c930d719636c7196a12e38c2647198e37c5f97a09337c37cbd10a2bcc53ac3ac24cd71b62e4618a115a33cb3))
(br 98
(k 8 23 0x9b0c10c72fca51562742b4d71521825c85189d1f414a5f8cf13e0f228cb10a52ac294890d72e4284a91666985f8b92d42f45b8b513a2e4bb38c6188515e24436c698cf05f93a17e36cb30ba2846785192e2ecc309935c36c7d0cf2bc33c548cb22432c9f0b317e2044d8a117632c284db1ae528618a309533c5d9721b61865c96e16634c658b507530c06cb72c4df14e0598ad36c2ccb112e19c4e88b1121525085899627cdf0792e437caf0b92ec46832c4d85319c458589662745798e15a558a70a117613a2eca50b927c478d716226432cab14e244c139c3041ecd710623c488598cf1ae6f86b9762ac33c2f4b109317a7188f0cf25c38cb308b17a25c8d28c20c2f4e32b437c7188d30c1466b8e32dceb)
(br 96
(k 8 27 0x5e8d734c1a65d8c329c27cc70d728c0fe6993222c264931562c45f84f85d86d13e2fc4e95214a458ad02c8b124c5289f12e4a84598e18e5a9967389b11a33c2e45085089312e11c2c87d1162744c8790cb28c29cbf122738b105f9ce5b821cc723434c950bf11a678738cb12a36c5b8a913623439cc723c13618ca507d33c5888f07d36cad16613630c2dce715e2ccbd0589a626c5987518e136618b915a36cb538c1f435c588710f634c4f8db16e1b6508e72545588313613e2c46985099e38c6d8ab2740a2678f21b616e678ab10626caf06785b9b627cd723416e6d8589ae38c6789b2942545586b96e2e4418b10ea19e2fcdb0a534c6186b9ce32c850b11b638cad0b110626c4e88515e36c5b8e314a4985f8b71ce29427c519ae22c718ab1b65a86b8db2cc32c27ccf1b62ac7397a758df)
(br 117
(k 8 20 0x1964584599e29c718db1220a72fc7185999635c568a51b6338658a713e35c4d8db27436c6785699631c31c730c712e6186b9461864185f8cf26427c930cb29c33c6589318e3685a8a511a2b44f9c607313238ccb1b620c498970cb2ec6792a0f2254528d717e1546396610a2b4529a65886f89d18617e6d8ab16e31c4586599e38c6b883142294568911a65485f8a31a619e6585092e2bc39ca704c8e30f229ccb146438718df24c598518519666d828cdf2ac19e658a312a31c25cd30ee2d4738b31564f822ccb0e331c7387915e37c1fcd30791a65895a5e827ccf18e2ec23cdb0db35c31c890c70b735c4c8c338c38c638cf22c2746b86592a38c9308d13238cab0d71965a8638d70c318e218418de34c5d8e3126528698c71062ec6b8df29c31c738db26c26ca30d718e2b45189f1c618e6f8c314e588238678e31dc34ce715224c33c9f0fa1be528ab07f1ce4b8a72f4b9)
(br 115
(k 7 22 0x4f9a60ec2f85d96e1be4c8618e208b31c4e9c618e136698a136c17c478bf1c635ca90d315a37c9514e15e15e5183c912294548c30e223436ca71261a6718bf0ad33c34c5192e14a6589d17627c2fc4a8658bb1245b85d94227cdf2e42bc37cbd1522ec498c72c42dc23ce30409c6518df0d32b41a67193211e37c931b618e36ccb0bb15a2cc2f4df1b625c34cc71ae5486f85498e588598cf19638c4b8db2e4b5)
(k 8 24 0x5784399626432ca10d71be4f8c30af274294b50df2ac2d49307b1962143e84692217e37cc70b928c2fc6f8810ca264af0df2d42ac5a9521c631c4487d15a1be5c986196698970c327c32c9b17629c1226f8ab10a2ec3e89718e34c408b51962e45389b35c2bc568b91a629c4d89f17e35ccf06b8c31722bc5a86138c6985c99e2ec4a8a719626cb30d71c61be658bb13e2dc5f8c719e34ca12f40b938c2e45597e27cdf0df29437cb518e32c6b89b19e5885c85c95a24c588971a6214db))))))))))))))),
(br 117
(br 113
(k 7 18 0xc116e16211a5c9be3247685b8c115216e6b87d1da1623b45b92e31c2dc8d31433c608b71be3447692a2ec254588c918e35c6f97e0d137c628ed1760c6314478df18634c678c12dc9d0678c319c37ca103e1f41882c8b13045588b17e3246c96a0fa19e608df1563b43b49f17231c1226f8c732c37cbf2f417a4f8df1da35c2f4af1322c4608cb1c22fc20c558c912632c7690e13e32c648ed16a3147096e568a5)
(br 105
(k 7 21 0x12a1ac738ad0db15c3849f1160d62b46a8dd2a45e8578dd18e1d4449a217a31c5b96612e10a579620c71d48f1ae18e32c588d112a19627c688c113631cbd0af3842848f0e12dc2f4db1ae498608b11c21f4638951aa2ac2344f9161aa5b94e15a2f4538d111e5f85e874972384738bf10e6786a84b8af324748ab186374588c714e0ee3a85e9162842f4930b135c304cf314528ed)
(br 107
(k 7 23 0x228358cd12e6d85186b36426c324d90d62c83649d1163685a89d1b6598508af1ce2ac6c98a31c26c599620e72cc588df18a31c6d9021123644e8df18e2c49514a0c52b45b8c71d215a668b10c53642b4b914a36c9305c98a16e579763b422c3046586592e16c4189f11e5a89d17224c304c517618a5584d96e3b45299e05c8be36c4a8aa16c1c8711be2347689d09f2dc2dc9b05f25c558e710622c5285999a09322c408c7314a7)
(br 101
(k 8 24 0x13e39c2786308a13e3a49d0a71ac27c870a71b429c770a713a498970a71ba2e44c89f1c23544b8c91d24a8274648af1722445f8891d24f87313621c4b8a11325b85f8619622d4354b70d62545c8ad1466c8738d512a25c254af2ec126388e11be2d4334e90bb2342846e96e264488e71921be5896613e0ce27c6694e1264b8bb0a72746f83e8e11be20c7b15a12e5c8bf1925e83c89d1822e430cb10631be57861942162364a317613a1325a96e26c2d46f97a6782f4d50ee23c678951be3241e4ad0ad13e23ce709516a1145d88f1ce10c6f97e1ce6095212a2c45386a95e0952bc9906724c19cbd15a25c2545e89f1d22dc478e71aa2b470916638ed)
(br 103
(k 7 25 0x2146685393a1f43349b07730429c950d22d41a46886f9ce31c254b90c11d23c83d9425e85396e16e304748bd0991a2518bb1361d22d4688ea20cbf0db0e72fc408e91362ec8f0e90db13e3a4bd0bd31c4185d0a72bc3449918618e2d48f1562dc11e748951dc5d85b8e927431c9b08f3048d05a97e2f45c8810bd3a44d8bb2a412a748e71725882e49519a10a5f8b117627c408a911a284e114a11a29c6f8c113a182668b714a628ed)
(br 115
(k 7 23 0x14623c4d8459621dc4a8bd14227c488649b6083314499562dc18a6f8628933545188d0812745589516e5986d8df1222b44c95229413e2bc750f62a46a88310228c344b311e2c46f86f91a19a5b86f92236c5294e0d52744a8b714625c558af2ec1d44e8bd16a2b4478bb1b6324bf06f97a2cc468bf0f62144789104d88322cad15e09b324b714a6386f8b915a304628a517e334c3)
(br 99
(k 6 17 0x2444a88914a2dc3849918617a5686f8ed2c437cbf1723a42b4528bd36c2b452992338688d515a224498b117a3147688d1c2294af0df17215e748d11ba254568bf1b629437cbd0bd3243148d0a11262f4771c23b48b)
(br 95
(k 6 16 0xe93446e8519b213a364539b61b25886c9921127086c8db1521dc5195a09d2144a9be3b41da508db19a29c8b17618636c4e8c91c23b4568d92bc14e748688d928c568459525e8a5)
(br 91
(k 7 19 0x4d8bb3844e8ad11e18a4684a8a13546489708d0d529c708a31424f8991da13229c769b219218a274cd1aa2645086e98211a618509c237cb30df1da6d8a509319a1bc4b88f1362944689515e37c4c8b319236c769160539aa4f8ad1b630c6f8e9122324768d9176294a9)
(br 87
(k 7 20 0x6e87498a0c117a709622244689d12a1726f89f04d97a1564f9a21d229c628d111e264d50539aa5d8ed1b21c227c6c8468812cc688bb1da618224d118a2cc4689f1723b46c99217a17a518ab14230c468dd13e2e4769b60d12f462862893354314e91c23743a48904b8ce6d8bb1b2568a5)
(k 8 21 0x18a3043a4d51a211a3146899a1264a8910e11aa344374e9132538538dd2740926a89519a122708d10e93746493e17a19a6a86a9a2274589422947686286299a12a6a8d111a1c24f85a89517a334418b90f21d26c86a9c25386291217a354910e11a2374478d528c2f44f8dd1b2244a90e909f354708a11ba224628c92747695609f354254bd18a2c4748c909f1923a47709f2b4284558bd21c116508d51921165e89303e2944d9466f847864936294488649be2f47685e8e914a37c768b1172539b61aa3642048d0911aa334b313211e588588b337c2ccdb04098a3b8d109318a1d45890e1461a2748870a33344e8669aa2c46d94e1aa37ca914a3b4c308f0d527c4a8a518a3746f89714e3b4bb)))))))))))
(br 115
(br 111
(k 8 22 0x569c26783f8951165d8e91462ac508dd1b61b62c45d8b914a3a4c50b31b633c5293e2dc2cc1dcb913a3a46d86d9561464589b2fc2cc142459763a4708db14a2fcc719a13210a23c4c87712a2bc5e96228c468e91521723d83a8e9152334a11261322f4bb0770ce20c2649b1d23884d8bf106558588b336cc3024ce52d424c891b630c4b8cd13e2fc418e10558691867295219a5182549d1625c8a532c2dc568e51d214e6683d82f9225e82542f97a5089f196294d3)
(br 105
(k 8 26 0x5d8ed19e36cb514e25c2cc408991763b4751523a44183d8e319e14e28c479722dccd0b51126886b8cd16e36c5d8e91865586488f1da33c910991923346884c9d2204950c919a1665b8e92843a46487504d2a4768cf1066385c8c90f22644089b10e1a2324a315630c748cf1964286684c9923a42d4718ab116334b70549561c46d95e2ec3a4c723423c2a4bb08729c5b8478811ae3a4508990564f8c30a331c55817ccd24c3b4b530432c6b89112e23423cc90da1ac4d83249b33c4c8679662ac5b83a8a916e638598c722cad0d711e1221fcc11722cc4d825ca11a23b4a30c333c54855836992244608a92b42445b9765e8648ad17a2dc5d8db0b92cc23c6685d25436c5e8bb25c0ea368cd26419e1589315a26cab04f1522ccaf354528e5)
(br 99
(br 82
(k 1 0 0x0)
(br 84
(k 5 15 0x418c30b13a4284e30e92445a8ad0e91ec5d85696636c6882346732c4b8e1)
(k 8 26 0x478950c138c6e84699616e234ad0672cc32c5689511a1d82b88d15e0eced0bb0e32b4578a212a1c65688f16627c6583b2d419c288870e92345793a1623a4459560ea1965b88d1c63b4679260b132c518469d216a718b319e12a648748c11da38c598c919c770b511a254234b320419c288338e20ce2345b87638c22c6096a508e10b51922f44a8e50ea24c4e8e11da5f8588c91c61ec5f8ed08b0ad3b45f8953041c64590224c7090619625c408ed1561965885b9d209f38c3a8e51ba3b44189319e2548b17617638ca11923847f0af16e16e508bf1da1ec5a8ad12615a658e126c3047489d12e23c6584e9660e92048d0cb1821fc7191215638c6590a3844d84e8ad1622f467897244384bb1426285e84d95a2545b8b118a6d8608e11922342dccd04a9825e8dd0b11d233c4d95a1c23d8db30c16e488af166334204b51621561cc2ac932542dc609421422cc9d18a33cd1)))
(br 109
(k 5 16 0x25c658c32b44a8b70cb28c23c6e8971562548b14227c16651976294e50e52bc64885)
(br 89
(k 5 17 0x264344cb16e274588a90cf2b42a4ab1762f42dcbf0b917a2a4c308f16e4a9ca354428a1)
(br 114
(k 7 16 0x2fc384519822bc4b8519322b423c5f8dd19a5b86e8d122c2dc9b14a14a6782d4c119a2444a8a115228c4d8e114a5586086695a1cc1d4a312a22c4d89716e33c5298612e22c628c318215a304a70c32744d84c96e14e2445b9561925f8688ad28c2ac238c511e548a532c314678dd08d32cbb)
(br 96
(k 8 19 0xe10e127c528a109d17e6b8ad0d73a4314459c621c64808e688ea1ec568c91d21a25e81d9ae3145294e0a91c27191e0a13546e8b70932fc6284187f21c214cd16a294ab09311e1ba538bf08b0f2324ad1722944f85f95214e27ccd0c513e2a4668e114a5599612638c35ce119a2645f8a90bd0b135c708fe14e18a7093e0e635cb70cd3b4132488b91522945888932c6e97617a2542544194e1764986696e2e429c770d717a3348b0429c6508ab0bb2642c45e9021ae548538bd2b4529861623145b8a71ba2541324a9aa35c1725d93e2947685f86688514a459a2186254528529527183849313e2ac6e8991da21c5296a324af0cb13a24c688a70932ec1e44c9da20c3845595a30c374bd14a354a3)
(k 7 18 0x15e38c6787186495e568d70e329c2b4831863542e425c5c8d50ea38c4f8f213e1985c8d614e4a8ad32c3a4a10ed0af344558a717a5b86a8e918a32c508dd2ec32c5e84c9763742ecb11a21a2538ed186186508e3274cd0cd16a3b4106669a23545e8ab17e35c708c319629c274bb1c6294a3))))))))
(br 113
(br 107
(k 7 19 0x3642dc9d1aa2243645b8c728c5286391a2545685f89b11a29c619ca16e244364a315a3546190a1ca274538b31461ca5f8a518a4585189d2ac2f42acb30a130c4a8bf0bf2dc24c5b8d112a4686a8d120c2cca7112204529be1b235468851962234528519924b83a4bd1aa384354b916228c3c8b71b2294af0891723843848116e264508b118a364bb0d10b7146588c91562243448d0bf11a5c89b18a698cf)
(br 105
(k 7 20 0xa51be3546887688f1425a8598a516a6e8768a52fc3446f17632425c498bb136354598dd0a32fc468c714a344c50df1322d46e8af18e2a46a8a51925c8548a315e31c538a51be4f84f8dd0ed1ba244a31661a23b44d9be16437cd5176294469561a22bc264dd1722cc468589be1ba4289f19231c5296e16e354578bf12e37c37cb910e3745286e8b72cc1bced0c914a3649f2543b46a8c510e2fc21cc10c53245889f1be678e5)
(br 99
(k 7 29 0x608628ed1522f45084193e30c538e913a3941c4b72e46886189e18a304284e516e3b4568a70ca4d8394c31f41ca508de15a3045c8ed0872f4304c31a25786b0b71da33c4c88317230c4d8ad1762f45496a05e91a458b709d30c3a86f1a22d45399219e27c5684d97a2cc5b8ed12629c579461926d8d906c93237c6286293e11a1f46297a2bc27ca70932d432ced0a73246d97e18a32c508911921724e8d91a228c6d8a925c528e1)
(br 111
(k 8 21 0x1aa0ce3944e8a71161722595620c2848d0339a25a8508bd1cc2844988f146364658b33743447d0589a21a25586893e2cc4689315a2dc5e8d92bc748578ab13e1fc6599e0e6162478bb1161dc2f87f12612a728488e525c25ca90af1264f8558dd32c3745e85d9222e4831d26185e8a715e156374b10b92a4374a30ee0e52bc890852642f49313e1722ac6e95a36432c619423a4870871563545d84e8a130c344cb1d24d85783697a24c2c4ab07d1ac598e91b22344c8bb09308d2e4cb0b90fe2cc3287517632c274d911a264749225f8a5)
(k 8 24 0xc915a24c5b8b917620c11e244b519221c3c8a10ab2a44e87d354468a70b72fc2bcdb1320fa2e45098a10e2ac508911262fc4c9960bd32c5a82d4a13546e8659b616a4a8508cb1164b8b326c2bc5585e8af17e25c5387513e2cce90ce264498830cb15e5b89d30c529ca0790af284d513227430ce50af3b45b8c515a234528a30c31aa2bc768ad14a4d8728a529c3a41fce516e2c4458a30af344538ed11a2b4628db2d41f45089b186678618d51da2dc518b511629c52881324254728a716a2cc628b714a5f85b8c516a1fc478bf19e19e5689d14a709821b632c55828cc916a294599ca2f428c648479966e86e82cce12f49f08f2c42544e8b316a2946494e06d1e44d87d09b2744b8b10c915a2ac518d11b62c4548992d44f8a52dc0b62b41d8dd11a4884c9821643586496219250856996146244890b1142318db1560e65397e2ecd9)))))
(br 111
(br 87
(k 8 31 0xe117a26c418a9344890b132c4385091e3a41ec649b61a24a8b70e930c4f8728e91b6384384bd162344970d11c22f46989316e35c618ed1d24e85889d17a3444c8688ca1c2478329525f8588a11b62dc728d713e1c2658d31da3a43445b97a30cab0db1922f4748d129c3243249d1d23445d881186568658e91563244c8449022fc3a4408f627c618db14e2b4b50479923b44e8b718612c7489f3141426d8c31da29c748bd2cc3844c8b10ad3242fcab1da32c394b512a2dc12a689a60c916e1585f314384b30ad27cb90c50d30565c8a11922d42849b10e27c6185d9522645985a88115227c699266a8d90c51422d45c8b71561d2588cb15a254498c314e354698d911e6e8a506d88108126c518872b4548569a224c3848d0d13945984c9ba32c6c88b0bb10e27c5b9721b24a8408b30a3344c50950f622c688a32f427c699aa1b26183246d9023444496a1aa384ab14a3a4cf)
(br 105
(k 7 20 0xad0651425989b18621c25c36cb31863a48106b8db1c23a48112211c429121862ec5991e1425b8112689ae1ae768c31d215a4d8488b121c6d95611224c628bd33c18a508d137428425c5097a17a658bb17e2cc344448e52dc2cc8f0b3234374589320d64a84b8852b432c59956156678a71d25c85585c94e3145989b132156498c91ba6a8a5)
(br 78
(k 8 22 0x1a20cb1b24397e25c478690db1b232c6893617e3986d85f9da328cf0b107709b214ad14e10a638538cf2dc769921a2468598ab1962445b8c5284324468b10d21cc558b314233cbd0cf1b2324568c71aa29c5b8c511e2ccdd0a117a6b86c8bf1960b2768d51061222c46597a142628ad09f0b22b4c90ab39418a4993233cc305f8832f428c509923744f8cf0bd34427c619b20a31861223d97a3b4688b119e6586e8ed186264428cf1ca599720bd32c28cc911a26c3247297217a588d7384748a5)
(br 69
(k 8 22 0xb11c21c25c8db1860b9234c90c7314a119a2dc528a719e16e2ec568d514a1745f85d99e17633c688b11427087086a97e294509b633417633ce110e5586a9661762cc668ab3b42ec324ed19a618679ba19236c5d8ed13e33c6698a428638d5132176508c50a130c30cad1ba2946692616205f0a2214328712e4c30d72ec2ac8919e1562fcd104497e24c538b3106708508a718e25cc919a294bd0c91863b4284e105e9725185d93e17a638750b92fc6789b1b629c2fc649621926e8a519a658e9)
(br 51
(k 8 18 0xb312e30c5c85c8b33842b4ab0589866e8a50b316e6b9b23a42dc5c82f9862d47286195616e4482f9620be628e9284334508d50ed2d42dce10c336c354ab0911c26b8dd0c5344528e924c2b45486c91a2244c87716a244528952fc3145b8db1922d4528ab15a3841ccb31861b6364768d51c208130c488ab1c2354b314a499061c21c255847966156508cf16224c24cd11d23145297a1b633c7085099219a5c85c91a166768559ae1a236c5597e142334c307519a284730db16230c478890ca3249b0409522c46798a29417c508cf0c235c668b308629c3984718a294bd0b11b230c488c9374cb0bd09b1c221c21cab17227c5b8d714a2c4d90cb1cc26cb303995632ca11d219a33cc30d90d72cc6d8a51d232c688ab24cc7)
(k 7 19 0x354d11863a49309323c3a8b118a2043146189314e2dc7497a36c6e81ecc91ae1725d8b71ba2ac6d8e928416e688db18a30c748bf26c30c4d99e2942442d4c31b635c628a114625c4686192a146438890a92f45f8678c3324688a532ce5))))))
(br 109
(br 99
(k 6 19 0x14e314d31962bc394dd10e1ca41872972172478354e526c314cd0e925c29cc91863843a4548d317a22c4a89b1ba384bf0e51163a47087494e1c26485e9866b8a5)
(br 114
(k 7 19 0xcd09730c528910d92ac5d8cf1ba35c4a8438d717625c548b719e294a106a84b96e508bd14a2a4618d926c3346b8971c22946e93e0dd1aa294bd29c13a5c8cd14a1ec2c46a8cd26c5d85d9ae29c6e8ad186418b30bd11e35c708631621824c84c99e166538d51364986e8ad1b233c2b4b313235c2cca7176102618a52bc28c4b8871362a46b85b8d7284538668a91665784b9220691523649b14e2246b8a32accb)
(k 8 31 0x15e708b72b41ac5b99615e688b307095e224688ea1c2678569ba35c3844998a0cb3848d1721965089508f0e12bc5b89719e224598d728c6a88713e15e2743c89b18a2c43889308d10625ca31421426a9da6688b17e2441720872bc5b863146668599562c43549115a7685090633c6b8bf1ba06f2fc628d717a2cc5887d3a43a4c912a30cc10ed0811ec6e84f86718a678608e12cc3b4ab09510a3046491e0ed304314e9192438d50bd1d25b8768e916e354688c925c284b934c3042842b99a2ac628d31223546b8bf1862245c8c910e374304548d33a4bb14a0c50993b46a88f12a698bd13a2bc568dd1762946594e0c53a45e8cf10615a2f46689f384438b714a2fcd9)))
(br 107
(br 116
(k 7 21 0x19c5e85a8f22dc5c85e93a1325384d89d2ccd915a2bc458578288af1bc438851020d20f82b92215e2389d0af0ec15c5b0491422a8b93041a26c8b924c5f8ab0851a23b45a88d1162ac4a8b7172698126589da1c43e8a10a634c24c3045922c1fcc30a116225c4f96a0a62b46194e638a5)
(br 105
(k 6 18 0x1c23445c8438972c43445c91215a4885e8b924c3948117c4c88d1361ca668ab12a1ca18e7687291230c6e876956196478c522c608b7)
(k 8 23 0x2d4bd19a0c11242f9b224c26c4985f19e4888f14a1b2418ab0991aa2aca10cf18624c508d514a2aca30a122c304618d9132294559967288507b1aa2b43948f0e51dc28c6d1962d432cc109f1722c4448a114e6c8b70cf16228c8514a708518478cf1722cc669ca1ca488a510a768384508b115630c478cb19e728588dd17e16a708bd132294d9192344970e50e5186234678e12e4538bd17e3146a85599a1c2608c90c11862e4668bd1062cc5f826c588e128c509ca25cd916e22c5293a1da284354518cf11a32c598a517a7289d0773046c95e0a128c6586b0c3304478689163343f8c51b20e5136274c10c328c5586c92632c5a8a5384488b70e10b72744b8c30e626c558b319e294489da3743444a8811362144e88f0fe2dc4589118a30c6e9aa5d8394d5186234418ab1963744289705c8ae1864987d15e26c458911a220ced0b92d4528d91c2324c7)))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 8 19 0x2642d47510a31433c7716603b27c4d8bb1322ccc109925419a6094e1d2438a50dd25c2bc5986f10e3a421c5399e24c368c31121222c45e8a125c5285f8a117a2b44288912a2947b1942f4608a532c33c658bf0b11424b84b9ba18232c194992cc25c890d929c284af0dd0de29c9314a30c570cf1962d45787499a2943a46590e30c334748ad22425cb314e1964c85384510a294264b530433c2f4ad3248f0e9112234658af0c12845295608d1d4388931962c42f81591633c5e8c3156294c7)
(k 8 24 0xad31c6788f0cf0752b4478af0fe0612b4588c517c3648912a2ac458cd3543646384799e4685a87715e3144b85d1324f84796e0d22d4468d50d51ac10e499162ac4a89916e344a70cf15a14e354c515e264508cd21452833c669261dc588b70a5284578c70d518e6297e11e31c4089714a659d22cc6e85f8931662f45d8d506097a2ecb70569aa304509622240b66a8b329c6c85989f15a234538bf1ba344970b316a0da4b8dd162364af0cd0972b4468b313e3744d879192284cf14a1ba2b43c89f14e3645085e85d1ba488bf0ad33c5186a8bd16a598a505f926364950cf3242ece923ce1)))
(br 103
(br 116
(k 7 22 0x16272942234618bf14a3243c82fce50fe4e84f0e62e4538850bf08712a468b9186294588c914e6089704495a2844f87d0c6136354a90bb2dc26cb314a66826ce50e53246e89f1862ec4b83799a2145294616626c6e8c311a2245e84d9821ca6485e96e1324b825ce52c45395e08f166354649421ec398cd12e29cc70e50c32a4528b913e29ccb)
(k 8 25 0xd515a1d43548310a15a588508c327c2b48d384518b7364438b502dca103d95a7089f1560ca659b228c2e4548c90aa5a8a5186768af17626c458688b30b13643085091619221c51996196374730a30af32c810b61aa4f85f8cb24c24c6e8af2ec2844c87313e24c598bb11a1466e93619219226ccb1aa2ecab05b9ba27c628ab17e1ec6593a1962646888911a1bc344a330c132324cb0b73746286593630c6892e1123746491e15230c468ab162568a539406a97e2c49b14a2245a85299221c569ca30c5c89d11618a17e4a84a93e2344e8bb1922b4529c20792846585685690a708b51463145c8a53b426cd10d929cc10c31823441927294229c628971522c45a8a5172384c703d9da32c4d8a118a374638d11aa2c4458bb2f42dc568a51aa214378bb14e0a92b4628579360f2368bb16e1a43044a92615a4186c99210640858942294e11ba2e4598b517a28ccd))
(br 101
(br 118
(k 7 21 0x234498991c2274518b317a1ec264688e1126354628bd1425c87d16e16a588bb14a16a3444b8a51d24d83c8e51821f4498609722940f26c96a0f231c3b8931624e8489461b27095608d1c26c8a527c0b4728890fe1e44a8b3116172344c70751945d89f0d93a43145c8a11ec3045a936294af0d116222c1aa4e8ad31c4989513e2ec4d8b51423945297e0b3394c3)
(br 88
(k 4 13 0xb51b2294568c517a2ec608a314e3346e8d5)
(k 8 26 0x7493a0e91e4b514a6c8bf06e9d23f89715e3445d8ad17a20c4988b04b8b716a284468b91ba1ec2dcb30b51d41d45f86c96e558578dd16e628628bd1762fc6e9260fa2d45491e748a515a30c5399a3545186c8971762b4528dd11e2f45b89317e22c29c4e8811261b441840976344548650d11ec6c8a50d923c29c5d88d1062a43097a66829cd9244e10b507311e314224d107d1ec1ec9d324568830af2dc3444c8a9142668478e913a4d84b97e152344438a70d132405c891222b4d50d517e2dc6689b11e28c930470f60a64b84b9663343184098a0ba2748709d20c13c910489062343c8a32b4c305f9d2166548d90c62242a4d50b51aa4884e992112254c306c8565784895a28cab14a16a3a4668c31522b430c5f9120fa64864966294bd3942342846197a27c4e8ad1162fc708c519a3745c8af14a344c10bf0b908f2d45789f17e2ac2bc3395213a4b9d226c284d50339d26c8d11ba384c7)))
(br 99
(k 8 24 0x991a23346e8bf10621c374c516614e5586e8c92343745f8b31922ac468c522c2ac688c91fc3446e9361926182ec99166166688c31aa5b8a53946c8b512e06089128c5c85796624c619ba11a668468510b64d88f0bd19a30c831621ba5a8688359463645a88d1362cc5497e294344578bd16636452956116344973b415e6a8b712a234588ad10e2a45c86a9421226c8378c517e1264c8ed0ab2dc5499a095364c30a119a2bc468b91822dcb50990a3186468b7099274304669162b45a8a73243244e92e748e1)
(br 97
(k 8 20 0x11e6c85e8a73341b26a92a16a3147f0af0f25f86c8bd14e4f86c92209f1566a8b515e4b86696e0d1334628b916a5d9c221c458608648e12bc628d513e19c17a6e81f45f27c598873641e45a8e11ba3244591e13e344708b31623246e8671164b85a96e2945f8993a4364a906a99a3843349b162192384548bd1d23747b0fe1c2518771162ac0f6669762945c8913b4344608b91123a426cb71661ec458bb1061a23842e468982498708891761c24987b1922cc9d0932641826895a16615a628931b2254688971762dcaf0bb1d21666089d17222cbd0b31822b45e99a294e5)
(br 95
(k 8 24 0x599c22f4648b11763541162041ecb30de1665b8b9152254e113e2ac2ccd5192284539821c26889d1b21c224c3d8709621dc478588e12ac5d86a9921265e8c51ba2343246284a9c23546e83f972518cd0c50fa162254e10d93245c8cd0ee284c10c12a43546083c9c21425888b152334468dd0d91c2274b912a5b86e83e97a1944e89515e599ca21c1cc1266a89f3646688b0ee0a10fa344d90c92744596e19a19a5b8b12143646689d2e4354b50cd1b226c3c8b328c2dca91762b4ed05d8b309d16627c5d9da13a4c8b916e1725e99a1722dca906299a6e8a30bd126688b11221561026e8558a2104488a1176354588b33943345883b82cc81314e117221c7289d142344c10750d13045b94e748a5)
(br 118
(k 8 23 0x3a46886899a394498d906684f9825e85c91a2644e8d11b2708224e91923642a46a8a73041ccd126c3541143246e8fe608951a22f44e8d92ac1c22f44d86a9923388b15e2346e8c515627429c5588313e23c2e4559b2214628e10c9354c10ab1927284e8c11722844989714e314cd2cc394314e11aa0b3364c90d928c28cdd12614624c254831aa2cc3999a142344344c10c12ac588609ca1923048f12a2b42ac729aa28c6e9360d119a244439823948b07099a3444a8ab1aa274508e51b25796e04b9d22dc218598e91466089f0fe668609ca2a46c8c515610a3446289f1062a4598d9384304ad0d124c394b51ba182364688a71922cc4b8951ba4d8688508c90853a4264d13044a8d9152182364324e923c3a4970b71d24e8dd2bc3846e9225d8a5)
(k 8 18 0xb70af314648a315615a478971a23742f49f17229c5a8a50d513e26c628c90d50c92bcd10d12846e8518c50c52ec5c8284b93542accd0bd0cd24c2f4a115e2ece10ad156334a90588b920c3d8d50a12bcd12dc324498d10e128c558771522bca714a7286082ac93093374668a31921ba5e8af14a728b5142354b30b9176314438d1166374d903588b15626cbd0ab3342d4d91221d44c8629c22c4648448cd192688a50d909b11628ce51921ca6e86c93a1ba428608468952045584d89f1844b8b51a2324cd0d119a324b70b52842e4669aa0c5334538d91ca578a52cc27c6489b11e1c219a4f97a12e4a86890e2d43545c8c9394488dd15213617a648b91c2374a709715613e708dd1b20ee6495e2941ba6689d1ca364b72ece9)))))))))))))),
(br 116
(br 118
(k 8 23 0x458499a632c32c6993a1e4488951420ab32c698b114223c518dd0b71a64d82acb916e5285c92a6c8588d90b131c850c309f294708dd2ec21431c731ba2944789d1aa2842ecd90d92e4a905398e364af0d917625c6e8b911e29430891186132234588a91262b4c70d3254b50d33145e8459a20be15e2ac598ae1a64f8310b210c27cbb09f1765285d92e0ae6386e8db2a434cb10751ba5385797a13625c5c99e344c10b517a2842ec8512a2644889d18a35447893162648598af1922ec5b8d50d527c2cc5f8d10f6528c70b316e1e4910a12645a85298a0d61425d91e1665c85d89d15e34c9507b1b22844d8912a42fc638bb1a64986889b2f4cd)
(br 110
(k 7 23 0x9509d1142bc590da1864584494e20418a2f9221964c84294a28425c528712f42d4ad0c524c2acb93ac274a90491522f4428930ea17c4085e94e25c214d70d722c35c9d1421ae5c83e8a72fcc10c918a2a43b84497a1d42f4810be254468a50b32d46089d0eb166428678c91ec5682a4c119e22c93142244e50a9102214578c11c2284488629962d4cd08b196172538871520d632cab1461624186b8cb23c498cd12e2b4d9)
(br 112
(k 7 24 0x2fc7187186525c3e8c90892dc224950731b45289110624c6a99a28438c578c51662e4508d518636ca31162d45889f0a51aa6983e8ad19a31426c718a90ee5f8b516615a39c5a82b98a578b91a6254c10730cd16e5d8830da1e4488a314a2d45c8db23c2eca7)
(br 100
(k 8 21 0x638bb1aa5a872986344628479ce0b523cd70c51a22d4ad13611a126638c112a2ec4d94e11e3447392e15a182468e518a2744d87284798e458bb1a225c2b44e9ae178538d133c31c758e51764c86784b9d63e8478eb2dc2d42e4a71ce2146b8a111e2dcbd0cf0ee23c5a8b317619e2f45d96e16a518ab33418a598668e51d625c59912112588588ee1325689d0b733c2046793612e2ac759960ae1b4d704d9d635c4197a06622c658e718a3544c89b29c2dcbb04936caf)
(br 102
(k 8 22 0x1c62cc8d03d91a5785d8af1f45685087389711e274af17a1ca658e308f19e598719462fc9b08918e38c5d96a0bf08133c9b17a608a50bd1c65586586797e26c5587712a234729a61aa34c6787711e38c38c9b0bd24c26c718bd26434ca50739562d45089b17a23c7199606b2acbf2a432c5f8598ca214378658b30de38c5094a21c568b512a2ec729a21522cc5d8e718e6c85589b1521345c86f1ce1dc698b31c6156658488e326427cb50931962044891e1725189505193e528478e72bc7598a1ca3446c877176136448bd12639e3ac5291e17a518498a51764b8468468a61bc528c511228c26cd92cc166498c52fc2cc5e8bf33cb7)
(br 87
(k 7 16 0x2b4698718a931c5982f9321ca5b8a309d166394718a71b65a8548e72fc34c729761863946987299e1325984598e2d433c9b0d318e488bf354204718e71ae2fc6d8ab3043ac3c8518e31ae3886d8ab3045b85f9ca20c4789d2f435c6386399625c33cd308321c6d8eb17a3946a8618d32fc4d96216234c3c8d50cb16410623c490be4a89b0490be22ca70eb16a5b84d8d527c204e70cb2cc2c4bd182628d9)
(br 71
(k 7 21 0x509166386911a2743e8d118a2942d8ab1260cf284688d71aa26c3e8a718a16c558b307924ceb08b39c4b89517a16e3146a8db0b529c5d8a906724c30c3c8db2f430c5a91a39c39cad0e731cd90d11b23145e9961b232c498bd15a1b2558c50e621c758b90eb31ce5)
(br 94
(k 7 24 0x28c4b8a71aa7589907a1b4568354eb2a4558548cb19e1bc458e72ec628891b62944e8b510613e2d46a8c511a2e425c6f15629c758a315a36c25cbb0c52943a9b21861166b89f10613e6c86794a2ec558e31b66083c8e315620c6289d12628cbf09b1ce35c5f8a118a2344a89316a5b8618cb17622c538b512e24c588ad1d62845c85c96e304e5)
(br 86
(k 7 16 0x688d90d124c598c5186166728418379161ec2783f1b2102558b931c1d66b8d50c73147390e18e5d86982798a0d124cb51863945d8c71b2538db0d116a3146c8eb1c6142364c708918a29cc31b64f84e86d11a18e698a908716c758c32fc20c2fc4d8a734c4a8991862cc34cbb1a2394cf)
(br 78
(k 7 19 0xa91ce658e313636c528d11b2136728638e5146254c50e735413e1c436cb931c6a8a50b3394b50d11aa558439d634c314548629ce2846a873936152658b10a11aa32c7d1c634cbf0368e21144c8e31022544d8bf1a66b85f89b11a1d639c518bf2c439c81065916528589321ca418c70e52cc7184d9ae34ccf)
(br 70
(k 7 17 0x18631c29cc50c70933545c89e18a5b8378b10f61166396a16e528698c739c09e718d5102314688cb2cc2dc638d50b539c728738c722c364728d524c5186a8c721c3ac638ee0ee2dca50e51d65985a9822f86c8639aa36c738a50ee32c758c11c628c9f0628b134c314e518e39c6d97e1361465f8a71321525b85b9262cc6a86098e03d34c304eb0d22544c8c71665c85998639ccf)
(br 62
(k 7 17 0xa116a22c2c45a8771726a86c8ab2946d86b8a513236c6c8ea18e1d4c50bf18a658458d51ce278e309f1a639c5a8a91565b86b82294a24c558b91a63146a8e31bc1265a86a8db2846c8cb1322c4354e70d32042d46c94a38c35c739a217e31c5298210a126698d91d62d46598a2f86a8d716e39c6592a146186608509a62645b8a918e39ccf)
(k 8 21 0xb50c735431ce71c62ec6586a94a36c2dcd70bb13620cd10c72cc61834c391ce1bc4087394a2e429c5a9763ac314b708514a6b8314d51ae3b8294e538c35c5c86c96a224688738ea2ec728639c61725389a14e18a6a89b16e1822646a96a18e2acb10c738c6d8358d11aa24c718b735c25c5a8c739c5d0d709b14e2e46d8e71765a8e51863686c8c532c9f0eb0d7304214a9136354638658c70ca7285d8c739c28c488a71521945b8c3136126698619ca62834ca51ca214619625f85c8b31a230c950d5172254508c31061164b8551a21d43549916e1822fc448950e625c758c339434ce7097116166688790c328c4a8498cb2a45b8e70bf34c394d5294cf)))))))))))))
(br 118
(br 112
(k 7 21 0x518ad1062842e45f1122ac468a51667285292216e4b8618ab19e224488a114e2cc2e4ad15225c5e8a519622c5793a2d42b46785c8ad11e658ab12617251856936284538891626c84b8c90893946e87298a1564185d8fa16e3747292218a2eca50e51dc33c4f8e52b427c5b9462d4394b9162608274a312e09b23c5296e18a608a717e284cd)
(br 110
(k 6 19 0x38c910e226c648ab14222c4b8b91a229c4e8548af07b2e4618ab1a61723449931c2b45f8991a6284458c913a2e4d90d51862f45089b1562946296a1b2478b10b307b3244585e94626c34cad0c92a42b4a7162344c1)
(br 108
(k 8 25 0xa10fa142458a30871464e82d9322f42c4830cf17e5384387319e32c970cf142468890a707d2b4378bd1322c4499a610e4f82645b9925588f0bb1a64a8659a21425a8e703e9922fc2dc8918e34c658a311e142568bd0a12c434c9f16a1a64a8d11ce4d85b8648b3284304d30bd224378cb0fa1564a85b84a8652ac6a90e1aa5689f1a228c638e724424c4d88f1062b4258cb1ca2f44b89f1122544689d0851323044688f2ac548469a22d47394a10e32c318cf12a07d32c8d0951d45086789329c5e87296610e2c47289f12a24c5f9561965a84e8b528c739720b32dc19c7b0df2845c87392a0f2488d113a2eccd)
(br 104
(k 6 16 0xe315e26c5f8b915a314548d511e5185b8659ce19a468739723541844f8bb2ac5298224c21c3547d0ea1ce668499562a4608ad1ae2144789931c648528619ae3345c8c515e324e5)
(br 100
(k 7 19 0xdf0df2742746a99a2e44485f8c339437c9718214e25ce319e1be2b4bd0c32d45787192212e38c678568f61ac458af186698244cd17e26450822982394628ad0c134cb305e99a19e2f4668af3044a8c30d32b45a8bf0652141826691e10e6a86a9be1aa304b126c1aa33c579822dcab0e313e194348b10ee2745086f9262cc5a89518633cbb)
(br 92
(k 7 22 0xab09130c4b85917e2bc5686d15226c2fca319e1d40b229cdf2d45982ccdf27427c27c6d88621c568a919e15a4d8718b329c5198224c17e658e331c2bcd709d059304358951be29c2bcd51622d4718609322fc4999a1aa24c5e87513631c668a118a304e5)
(br 96
(k 8 24 0x6d85083b92e2ac5685b19627c538bd10a31cd311612e314638df2bc12c4696211210e558f212221c458b713a518579aa1a61d4478bb0d328c2688908f1a65587b17a1061d4488bb2643149f16e2bc21cd539c28c1dcad16221c9b0539421364b8991461d4549ca0f2354738ab099244718cb0df1b64185d8ea31c36c870a923c2ace50cf2b420c9f0cb10627c5682534c34cb10830d31065089f26ca50c714e38c678db0ab354728df1365a859821c233145b81584529c39c8f05f1a64486d8e31a620c3305f27c23c4194a1e47281e4b726ccd)
(br 88
(k 7 16 0x37c1f4cb1ce17a4b8cd03f1a6718699320a534c718c31ce3345a94218e6b86f8cb0c338c698d71b63349d0651161ec658e331434c9b0299862646d8971ce2246286f8d332c3d8d72ac1c6698639ae2d44d9461be334659aa122264e5)
(k 8 21 0x31cb513e31432c518ad12a698871ca0ad13e698e515639c6b86296a31c2d432cad30c32ce32440c337ce30df0ad13e6586b0cb26c2246114624cd30cb1a6638af1ca12234cb514e5e8718830d224c568b31866a8628d31c66d817a30c6713a2bc629b62ec6999a06d9663144386294a38c5d8628ad2d42d4ab34c5b8cf0ab31c728628cb1ca36c8d0d33346a93217610a0ee5d8911c636cad14e1964b89d11e2dc6b8d500d25d94a568b713a1a61d4428b72cc5387196a21c4786998a25c30cd50bd1ae559be0c537c6d829cc3354cd0790e62ac5685a8ad1aa4185293229c498cd394a106995a23c1227389331c668d715e19a2fc4e8af37c18a6f8d711634c5790a18e34c6b8cf15e4c8668d71865b86389d05734c678568df38c5b97a1be33c448c51421e44789d39431c0b4df1a62bcbb0950e3334728ad11639c62891354a9)))))))))
(br 114
(br 108
(k 8 21 0xe1304558c51b639c17c4f9861fc688c916622c30427c6b98638c5e8b31a23247394616629c7395a1ae36c970c513629c568b116a344598c91ce4c8738b514e38c2f4719022c44c8a12dc2e4459aa10216e4d8c30b92ac2e48b0ce20c6488911a1ba2dc618e312e324628b328c588228b530420c2e49b3541566094e0565497e1522fc4288f0f217e608b31b62b45b8d533c30c468710c310e164cf1b62242d4619561bc35c648c116a2649504f2946285a95a344cb)
(br 106
(k 7 22 0x16214e6d83c96e1c2568990ab2a435c528b738c31c709361c64a8284449265f85089b1c636c384990a11264a982156126708e31b635c5087704d23c4c87189327c2ac6d15a3345786d97a5c8cf0df17e2ac4b89d14e1c4468b516e2f4bb06108a2a44e84d8d715e298bf11217e38ca70b7142458bb19e2d4cb0ab0bf19a508b90c2214468df1322a44a9923ac3042d4bb14e254578579961be5c85096e3acd1)
(br 104
(k 8 24 0x16a2bc6e99e2545c814cb31822e4578a713e22ce706e93233439c8d14214c3c87f0f6102518739162ec538cb1522d4b70639ce16e598bb16a1165c8d714649817cbb06d15e26c3a9721265988113e314668a1112708578b31222545c8c71c235c6686093e1523d88b0d72b46e94a0b71be4d8b50a622439cb31061665688114a2546b8738831365385685996e28c932c428c22caf19e29c1a4bb0e724c598911962944a99213a32c2b4a511631c5187516e1e4468498a511a28c4a8cb304234708cb15e4084e89f2e46286599e618eb)
(br 112
(k 7 24 0x2148b0ea5c89f16a25c4187595a1be2cc4f8ad2f42e4db0c32744c8a10b115a1725d8c31226b85c8a30a32747598a0731d62a45c8a12b46d8d70f21d4890ad29413624cbf1ae1cc3b82693e13e1e84a91e09124c738851623684896a0e71fc830bf25c2ec4f9322942e4ab09f1946f8558c31be2948d0c32f420c388a512a2e4518a92b4c10491162545987518a284558a73241d61d66296e2ac538224852b46489d14a284cd)
(br 100
(k 7 24 0x15211a37c5f89d1962c4679461ec31c458b11be508bb1c617238c930589be39c6e88921c116518a117e2ec7193e2ac1d4548678925985c89315633c5889f2d422c5a8dd17e2cc5c87388d264950439962ec2849315627c7194e092284458a916a2445384b9961d43c8e31566286282744532c6081f93237c38c9f30c3046189915e668eb)
(br 92
(k 7 20 0x5b85b9ba3ac5088b12e2ac448a910616e5f8d71862745285e8b718e3144a83b9861165f8970b11426b8eb28c3346e86193635c718a517e6086b8971162bc6d8a92d431c6184c9ae2d45d8b11163046695a1c62f42f45897e1865589714a2ccdf)
(br 88
(k 7 16 0x36c738dd19a35c678c50df13235c9b0e322c3746b8af1365f82fc6f93616e719523ac3345e84d9ae39c6785b90a2946f8bb1d62fcb305d95a38c5f8af20c374678a515e35c458eb28c29c29ce71ba2fc3d8851c62744a8af1be35cab)
(br 84
(k 7 23 0xbd1463145b8559c60cd2ac37c7b0ab36c448af1c626c334bd0ab294cb0ab17a5f8428ab1661567182547b07638c5585591619a2fc9d16e1bc498a228c0a2658b31465288d0a51c65e83d90e0598c5144cb0cb38c4688719a24c6d9122d4c30dd19a224468a30ab0a26184597e214438a111e67839c5298633426ca111a2fc284b70ab18a284850cd2f42fc308a71be26cdd3046b8eb)
(br 80
(k 7 18 0x5e84d8a50a333c398bf32c6e86e9ae29c4187385299e35c398c516e374bb12618a374608cf12a2944d8b736c30436ccb1262fc9109b18a2d45f84d9ae374374a314e7182f4cb17e29ccd0cb12620c24cbf1c6294458df1ae558eb)
(br 76
(k 7 18 0xe70e732c36c0e2659662ecb514e2146f8c50db35c32c5984d99e1cc6b8bd0ad17a7383c8db1ae2d4a50911062f46516e618c705e8b532c478b318e1866791a18a39c6799a1122f4528d714e2b4469c61462ccdd06518a30c7189f0cd0f25e82d92a19673873976294294cf1be608eb)
(k 8 22 0x1ce5e8448d70dd2f4468cf13637c2f4738a72dcc10449861d4308711162dc304ad32c2fc4d8df11630c690b719e35c5d8df1022f4618cb2140c2608a711230ccd0618b732c32c8917a18626cd70cd2345f8f21962fc6b8dd15a4a8568b317e26c4b8810c232c6f88b1ba528448831962f4518c33142cc6d89b0c11366186094a2bc3488b1ba31436c832d43149d0ad17e2dc4b88d18a3742fcc116a1824986293e14a5e8388a315a4e835c1bca52b4518c5224e31d61962b44e84e87514e618c71be0bd30c608ad16a1864489713e718608419866b8398b339c37cdd0c119a18c3086f12a2f44285e91a26c6f9b61060f66198a3ac91)))))))))))
(br 112
(br 102
(k 8 30 0x508cb02644b254558a11dc2746b0ab1fc5a83b89118219e4e8c612a2c88303accb10e2d4698a51824a89a19e3082149514218c890a715a5784a8d3182274489261962bc4e8b51263a88d06995e24c5b8ab1be2fc658912a42fc568a11ba2d46d0a51922ac468911860b22a4af0ab25c439b62ec2ac6789314e196618a91062d45d9b238c33c538931aa214558ad0a72846c8e32c43044c8a31260a30f23b8db2742bc4e8c115a448498ca3647198a04d11236c3a89d2b42eccb1aa2344a8dd0a124c5f8d90cb17625c508af15a2fcc50db1ba2b48f1c6408478a7162324448a51361365b84d95e0c624cbf1c65e820c811c6224558a11ba2fcd1)
(br 96
(k 8 21 0x33c33cd716228c28c9311e30c2741fc910ca17c478b139c1247187512220c738a30e722cad08f2e42b4ab0d71862acd50d718a5a8489662f433c5a8d71ce2946289b0b518a4187108d2e4598d917a2acaf012c5a89b1ce4998a3545586a9621266784a95234c22cc91961165c97e37c122718a90cf18c618528c52ec35cd30e7176314548cf24c558679922e45987197a37cb70b50d72b439cbf12a3243642c8d51a6518678951925286788b1e415c618d312626475019491314bb0bb2dc3ac698bf19e2ecb109515a39cbd1be4f84d8b30a332c6985196e2444b8d711e324dd)
(br 108
(k 7 19 0x196095162679aa1d4528970cf27c488d70bb1723244b9461aa46833ccb29c2e46489b13e2c4df1ce19e2ec518a5136244378471aa23c5389f1ce5684f8519ae39cb50ad1aa1666f87509f25c3e8810b32e46d8c316a5e8658d514e35c7385514a2cc29c5689f1c635c7393a1e4c5)
(br 98
(k 5 20 0x1aa16e2b4af14e1465d88516a2744886a8ad20428c5b92a33c28c971927588313e36c65899)
(br 90
(k 6 14 0x6f82c9a229c648bb16e14e2fceb0e330c6e8578a713e3446e8c334c2ec688d50d537c758c32c416e37c9309323c374bb0d327c2dcc911620c398971865e8db)
(br 87
(k 7 19 0x32c5485899e19e468910b135c4f8e70418d333c4085489f224718dd1461be6d89117223c7595a1a639cc30bb1362b4699a21be34c5c8679661a6618d71ce1be5893a19e3ac6e8519a62c4718db11e35c6894a0d31ba2945395a2ac5b8db18623cbd)
(br 84
(k 6 15 0xeb0a519e32c558b31762c4df1ae1be1d6568811ba28c5c8d70b9294214759c61c65896e16e37c7189b2f41664a8b11221225b8d707f1d6568b90e66a84b85b99e2b4518b91662246b97e1be2fc5d8891a2324e7)
(k 8 23 0x678851ae3745e8678dd0b32f4488991c621cb70d11ba35c5f87f14e6584c8bf234166538ad17a17a214b11326a9a62e434c568d11aa2946488f0d519e24c36cb30970a434cbb0611cc2ec830cf324670d117a20c5986795a324550d51762b4690911a2164349620ce5584b8d116217e6a8cf22c344649321aa294688a1162264648cb2141623445d8cf22c2145d8c611e2a8cb0bb1962348312e1c4108a51665c82889b0da3546784d94a16e4f85292217a3a850891172598d71e4df0679622b422c6f97a0f25d8508dd1aa4b86f8bb29434c678a51aa3f85e99230c2f46f8c90d52945f89915a3746192217a37c618cb1aa3746490a1622b464972758678b90df2f46489f0cf2b46e8e70b33547187f1761922f46e8d53ac3acc31ae34c9d0d70931762e4df0df34432c6993a0d137c970df39c36c759ba354a3))))))))
(br 110
(br 88
(k 7 28 0x32421c538b7132294cb22c324af0df1964a84e96627c37cb51b60df2bcc50c51b64b8931523545f88917a13e36c21cbd17e30c598b918a7582bceb1ce1d64986f83e9d61d48b0df1ce4c8758e72f45f9820e32845e889126294619a219638c6f8e70a92dc2bcb912e21c2746f93e13a688688e32641446296a13a5099a33c2b4658559be1fc2b4750cb294294a30a72fc7385192e13a5a8c119e6c8d7)
(br 117
(k 7 19 0xa71a22cc28c6a97a2041963a8d50df2ac950d123c29c5e8ab1862345a9222a41325984397a2944489b18e29c409b614630c6d8b312e2945b97e0532f43b8951861866888f09136c5a8ab17e18e5c86a91209b34ca91b215636c9d2b432c5f85694a29c4b89916e2e4cd0cb1a62dc6385b94e3444d8638d12fc4b86c96a2e4508639aa126364698d12f49f)
(k 8 23 0xa338c638638c919c31c730e722c39c458931b633c4a8e314a314a10550da34497071946428568bd12a30c718c524431c5993a1a65c8a70d31c6186598ad10e15a6385298a2dc2b4438a314a5c84585098e33cc90a71720d621cad122254d137c2744a8910ce35c6d8a30aa22c448bf17a31c699520c937c13a7398e1be5984f8c714e38cb90cf1a631c45952192628bd2bc37c718cf0a928c4b85696e2fc2fce70c72f4528d50d327c2fc518c51ce5c828c4a9be39c658911aa4c8db2d41962a45e8b91a22ac439ce1ce3449918a2346f9820c239c32c811c61c6448970e728438c509921964e8db04e9ce38c910df30439c719a26685686f956196718bf16a2243e8b91821be234c309f204738638e316a39c9906f9962644787d19a204698c117e24c7390e1962ac618b915a21c7394a19621c5199e1ae33c638bf15a2ac438e7324152718ad2f4d9)))
(br 108
(br 115
(k 1 0 0x0)
(br 106
(k 6 13 0x1fce313e1c65a8a111e33c5c8b109b10636c5489112a27c27cb10bf324679be21c32c618a10c32cc4788d18a25c2ec9f0cb254eb)
(br 98
(k 6 19 0x971a631c2b4bf1ae1265b827ca32744285f9827186b8a523c668911862e46d86b86193a31c5c89714232c6d8990ad2942dc9f0a5324df06696e192568bd13a758a7)
(k 8 24 0x4f823c3296e6b8a11522ace317e0bf38c16e719565e85e992234678718d7274438294e336c5387192a2e41721225e8a113226c36ca50c32346785f9921962e46192a07b2dc619ae3c86d8710c31d45085f91a3442dc870a52f46789519c2ac50820cbd2e4528cb0bf16e3e8658d730c32c6b8ea14a6485c99e4584d8870b3122558a10852e44c85f9920cf2e44985f1322ac970cf12227c5c94e1725285f9c61262544f9ae4e9be0b133c35ca717e26c6484f8a727427cbd09d23c2dc5c94a234eb05b9c61c66888f10e27c5d8db13a2f4114458a919219c6d8872fc4a8cf14e2e42fc5c8a119233c33c5c93a25433c6490e6f82fccb19223c4f8b11462346889509b21c5e9d634cad07d0a734c4c8cf19635c2f49b18627c548a517236c7596a0cb03288911e3c8672dc568b514a17e6486592a19e4c8bd3ac4188d1a22a415a6d8c913235c2b4bf0c709b19c4088d3441e4688cb1425c9be38ccd))))
(br 106
(br 117
(k 8 22 0x738a70c313e5d89b1561926383c8811862ac4b88518e324598c131434cbd0c71664c8248b72a42cc6b8b517a1f4930c719a4583e83e9ce0922c8a50f612c328cd16a264b10870ba13e5885a8b335c30c8d192334890b307f196438d715613e334b715e1666982f9be14e468738d312232cbd04394e3346b8811924c8578bd314950669121964e86b9262c4628c3152508448d30fe27c34cb113230c498950cb2ec34c7395218a27caf0ab19627cbd0c723cad0bb12612c378a512a0622344a8ce1643d88508d244448b5049324d1)
(k 8 25 0x4a9c61262bc8d09a15e3687d34c5e89d0719a65a86999223c5f8cf14231c17a578d318a29c5c8b51361b6508719922ac598bf1126089f19a21c6b8b10688b524c528d31b61c636c468d126424ca90a907914a718d318e25c6d8d117e428688cd32438c2d4d118634c4b8bf192578548c9314254688c912e294628db19a35c810d315e1a24389b1b6294628538ee27cb10bb17e2c46287719a1e4648a50b10b12546687918a18a648bf2142ec9f2e41ac5c8579762d45f8971a22c438cab0b934c2c4cd2f438c3087711a36c4f8c91623140ac3c97222c669221662c4334db0d732430cc5172186458559a2509be2b437c578a90661be5089b1261be4587f0bb2445b89d11217a224498af0bb2e424c5d932176528871526986999213220c498309a22045e8399522245c85c9a6324c10b91222bcad0bd13e1fc548cf0831765886993a1a6338a11122046488f334e7))
(br 104
(br 115
(k 7 18 0x1b44883a8c714a6985599a2ccb71321e43e8831520fe31c27cd311a23c6799616e19a11a324eb1ac438a91b611a1e4890452941bc3d99e14a4786698e17e23c9328c6283585f8b314e4087516a2c431ccb04e1623f85790624c548951a62849d0bf10213a6585c94a3345186592a0c72fc489261964c8d70a31ae29cb70a72f4c1)
(k 8 21 0x852b42d4b71462646589505b95e26c618b93044188d1561ae4f8b10b703f96e6b8c7116699c621c668a909d1921a65e83d92617a4789f16e09d1845f8a90d332c34c4713e2bc5a9561462ac990870a92545a88116e29c2f8c52c42c44f8910cb34c27cd71062344d89938c132648b10fa2acc704f84e9362144c88b2bc478bd10e6784283799e2d4718a915621c38c950852dc10e5f8a312213a4a8b72f42ec4289916e5886598e5c9be16e31c678ab0b935c4e8990af1ae608cd15252831c679c6182618ab17e12a21c4287728438cb30e328c254698518d31746d87192615e5986798a334538539725e86789f0f22845c8db0931423a8bf23c2fc3b88f13e334638a70db37c28c6d99e17e36c8920434c5587f0ee38c2f4df0ca2ec618a905190a2848f18a29c5991a14e1dc2e4bd0ab2b4668c72642fc608db0bd18a5688d19a5283a85698e049214af14a1be5f86916631455895324eb))
(br 102
(k 8 30 0x9f07b2ac5d8bd1ae1625389309926c2e85d97234c264c30a6196338548b923c448a119219e1922e4bd0c931c4f8a928c34c548699422446586395631432463962568588bb12a29cb70bb18a35c2bc6294e1023686995a14e4a85494607a478a10331021024397a11e29cc9304e71b62145f8a50c31b634c528950229661666289916a2346b8e7196408bd0e729c33cb917e0db17e4988517a648648a71b6314678b91ae54830c9317a29c738c51724883381dc5b8c736c791a630c738871322e42cc6998a3244b8a92c4df0e718a1a42046d8bb0ad18228cc50fe6b8608ea16e648608b715a324a50c517646867932166304bd0cf08f39c3d8991ae25ca70b714e5f8598bb32c3146d8cf30c27c2e4cf17636c598c512e30cb10d71ce36c3c88f17e172568c30c332c304bd1920ee4c93a758e3)
(br 100
(br 115
(k 7 21 0x11218e4785e90218e4684f1521f4418638304b523c46897186718639661a630c5992a2fc2249f0cb36c152638db2bc38c23cad0891c65e8718d62846589513e2a45f9160b30af2b43c8b50da1cc3b89713e1f4329a66786983a8e31a62bc569822dc468bd29c1f4608cf15e2a4489621c62dc4f8eb18e15a598970eb1f44888d0c72fc6789924c3acc5)
(k 8 22 0x31c5689d07d0690cb1cc4084f0ae31ccf16e16e5f84197a6085f8b522c27c528cf34c2fc5a97612630c5a8b719e2f45f85e8fa35c658ab23c1a65198a718990a711e22c2ecb90c526c2e47714a1944882290a176314538cf1b62a43a99614a6b84298e16e498628b92f432c5c8bd10223c5d8c31ae09a3a8da0b10ac6188716e29c6b89f0bb31c2f49318a5081c4750db2741d49b0752945b88b09d2e4588639425685d85d9b630c294c516e5f9be16e2b44489b0c236c5f8c713a13a6f8638e315236cb50db2642fc498df22c36c6391a11637c3a8e31f41ae6f8bf29424cbb0db15a2944e95e1c6172638df17e5e86f87196e35c578579a609e4a8ab314eb0c51b635c538a11862b4b3))
(br 98
(k 8 27 0x17e528a913214a5085f11e1a64d85f92e0c134cb510a1f45585f96e2e42845c8a327ce3071946304b10639c628cd70e31965d8c304e9c65e8af1221862a4294d3176122598598bf1a617e529b619636ccf0c327c284b70598bd057244c309f33c244d31765c84083597231c598509362d4b137c1521426d87d0ea23c4f8b137c36c678d71c63c87f0b62bc5d88b09d1961fc458bb1ae2bc910df1b638cb511223413a718db12224c598af31c5385795617637c5f89f1262b4478659562bc488a7304e70910af14a14a37c408a724c5a8a110e6b8e715625c37c7197a122468c30c11c625c6f8b310a5885b8619be28c5386f97a16e468609c60e333c609a61a6488ea1ae2bc4e9761ae2ac638a316234c4288d15230c718738e32f438cb72b4eb)
(br 96
(k 8 24 0x6b85b88b15628cbd16a1a414e698bd27c2f4a515223c0ba5e98e18e5f86b9622e434c5483f96216230ca71561526388f16a0be3e99614e499ce26c468cf0590e7244164cf18e2946d8b90cf0c72846d8e70db1964a8b91665f86d8c3059294638bf1ce578528479862c46d84a8c64185182792a36c5885a97e3a8bb0af1ce31c678b11665e83e8db0b51ce36cc7116569c60db35c7382d4d733c204bf0cf1ae548679121a66586b93616e164569c61c64983a8299ae33c658af1c630c5c87929c2b42b4679ae30c718930b539c6d88d2c413e678db2f436c5e966758df)
(br 117
(k 8 24 0x19e2cc4f8e31322fc698db18e35c39c6b89d1c62fc6d8d3254428970c714e32c1f4c31362fc7183c93e6f87194a18635ca31261c632c738a312626c6b95a1462fc638b718637c22c6399638c49822471916568db1222cc284738d71961c65387714a2cc5586792627c568db19c30c29ccf0cb2fc5589f1ae2b46d93a5a85883a8b31c633c5b99631c6d8a11762946b8ad12234ca90a909519629c2a82a90e2944d85f89b14e1cc2e8871ac2642a4cb25c2c48115e2eccf18e1ce698b31260af28cdb0a304c8f6658c714a1966f8679c60f6468db2841647189303f996698c716a39c9f0df2ac1467389f1c632c438bb15e37c2a4db1265697a1b633c18e579c61c64c84f9762d433c6b92e1c62b45a88d2ac2b48b0db17635ca50cf1b630c35cbb18e4786b9261ae37ca70ad19631c9b0d328c37c638cf1ae5886f8cf12e24c71873936294638a72f4b9)
(br 115
(k 8 21 0x519a638c678bf1962ec4f88f04a8ad2745d89f1422dc5f9be17634ca50e324c38c508b319e2e46f8a919636c1bc638df13e5d85f8db1c62bc638c219613e6f8db1a64e832cdf1b63f96a19616e578ad1b61fc4e8a114a2a4618358cb1766388f19e35c4f9120c71966f96205b98e338e31ae1c64587912e33c598639862545c836c36c832844889f16e18e448950b715a30c990892e4d316229c2ec284c3045986588bf17229cdf05698e34c6f8d72a40d6508bf1362cc718b11b65a8718bb0ca35c448a71662c45c89512e2a42e45889114a6f8d3274bd)
(k 8 25 0xbd15617a5b8a910e0b92ac5289f32c5d85c99e17238c338b70cb274c30910cb2e4810c3264274558c32841c62545d9862fc5b8ad13e5a89b37c2e42b44c89727c2f4df0bd24c2d4b714633c348718bf19e5d8b30b930c5598e05b8599562b40d4c30e629cdf19e2043e89f1725e8971361be578b519628c4487198e6b837ce317e31c2e4d719e27c568c30df264508871522d4d30bf0e30c72e44487d0e32bc328a713e25cbd0e32b407737ce32ec2fcb516e1be598d70468bf37c4389f1522d4d313633cb109d0b92b4db))))))))))))))),
(br 117
(br 113
(k 8 27 0xb70c517a294418c91ae2d4b907b28c3b4870a524c598628ed1e42dc498ed24424c578b910637c710df15e21c6b90a14a5f86c8c512634c428af2742d420cbd1361fc628428c5136518a90e235ccf04c9461823c8af1666885e84698a264548cf1a22e45a95619e2dc6f8c91da2744886b9b22ec2c4bf11a32c8908310e2fc528ed1562244c8911be1da658d911a35c5c86c8c513a5d94208737c28c5386917e678b31a63b46b86b98a1a6688b90c51725d86f8d11964b835c932dc950af08b31c648ab176274488951da2d4156458b52fc588639961da548e10c513a1ac4787f1723846f8af2dcad0b11ae3b46c8d10ed146344bd1523245b84a8bd1da2acb90c71923644a8a91ae37c588b717e3b47095a192344708bd1a62ec9d27c37c588c116e21c2e49f0c113a548bb18a32cc3)
(br 107
(k 8 25 0xb7172274588c50891ce2c4d908916207919a2348b16a1ec5c883314314d904f9d222469966358bf1320b924c3788909f2c431c4989d2cc0c4c509f11626c629b21784c89336c2c46984f0c61a61ac5898e0d62245889b15e34cb302246d22c6998a1266d8629b2218498368933145889909f0d626c5f84f364274498a50fa2ac5a96636c570d90be314638b11b627c2845b8db12e34c5c85898a4986391a3f8498a109310a2346993a224518469b616a5885b98a16a39c429b2264590bf19631c5c8b51b216262862956093314b70c136c950c10b72d45888913a3645c8589262646694e3b437c3689511e274768db18e5d82f86715e2744f87d1161163c8418953145d8628db26c2246c9263b4cf)
(br 105
(k 7 19 0x891966e8599a22dc5f8d50892b436c6397a1720c6344bd07d32c354b316e17a488658a1224648c31fc2b41fcbd1aa39c4489b2bc2245e8bf13639c608c308317e2ccd11d25286582549f2f4468a51862bcb10d51c22dc244dd15a39c688318cb1a2354528c72f4284db24c1fc468c71c22fca70db1d228427ce117a2fc2c4a71ce678588850b124c5e8468d50b12f4a30bd1aa4885e8932b4234c9142628ed)
(br 103
(k 8 27 0x951d237c2846f8e919c428af13a2c42f4c10fe1be304508e923c10a5c9360b92f46887f0d21d4418cd1b23b82f4739423444d8b109b2e42e4df0b92d4479321322e45898618228c6698a0d11b64c89b19a3143b8c12ac36c588509d22f439c9b0b13143a4588bd1a22d4619061b66694a1b22f4a909b1d22e4548771862ac6d8a11b244819cc51d236c6c8ab24c2946089b18a2a4668b51b224cb709517a224618991b617a748628d11ce30ca31623045b83c88d2ac2dc7399a5385c89b10e2c42dcbb0f630c4788313e284e10a11b236c558bb13618c738bd10630c2846c8850c627c5e9461867097e0fa2a43849d1be16a3a86f0a914e2d44f8631be4a82a48b25c39c6f94613a3043e9362bc254bb0950ea2bc4b8771fc1ec5a96e0c11c24a94217618c6f97a658ed)
(br 101
(k 8 23 0x4f827ccd192264b71062b44d84e89524c5c8a315e136234254539160fe10e4a9be14e668a315e354b114214213e3c8af0e1274bb09b16e11e668bb0ce20c588a31ba19a5386e8ad2fc3546698616e5c9b214e22c3b84e9b239cb51cf0751c26a89b14e37c5886f9ce0de3e8b517e1724783d9321aa618911d2548588b50b529c6e8748b52541bc4f9aa1ba5b8af0a71862d4cd2cc21c24c539623545f87b0951464f84f8a73a4648a90a92b46f8339725e8538c908b0f2548bd1362ec5787f1b22b49703591223c708910bb2842e46308b1c22c8e90bd1ce3544889b1be384830ad2bc598458df13623c930b715e2f499152638ed)
(br 115
(k 7 24 0x578930933145089d0c61b44889917a1dc4b89b0c936c4a8628891265586d8952a45b83c8a917223426cb114624c478df16e36c2dc57922538688d50f22c422cc913a2545b9660f23146686a93a2dc4b86295e5d84e8d11765f84586911e2444287b19219c11a26cc92b45989315e2dc5498e14e31c5c8c119a2fcc3)
(br 97
(k 7 17 0x628ee38437cb31621d424c6a8d90b136c2c4b315616225c7f0b1264310d90b124c27c6a8cd1be598668d91ba318528b31dc1fcc709336c450c713a23c1aa3c8e92cc588628b31c22c4458d61624c8db1643342bcd511a23c5c89f18e6882285912e27c5184e9a22d47097e17e3a4688c517236c638912a4304578224cd3546e87b16e13e354931b22a45f8b11b631ca71da1b63446389f19a37c6a83b91a14a508579321a22b49d1523b4bb)
(br 99
(k 7 19 0xe91a21266d86f8e91aa1ecab0bd29c3548d18a26c8b0df0b112227cd51d223c6485e9b612a01e4c8ee0ee4d8628189164986286f9266882f4df1d23543a4c5112538ce1aa3745e89313629c4188b18a234af0b31923a46d8dd176344971c21162bc7488f12a384548db1325b8ed)
(br 95
(k 7 24 0x2745b8244db17a3748708716e16e6d8fe0ca10e6c8ce16e4a83283349d21c3f90619a3d83f8d129436c850d125c2a45b8d112e4f86d85f16e374668d915c32437c459b6374668438a512a688ab2241a24e8db2d42bc748dd1b222cb10d915e4d8448df1b22d4a31c23b43b46685293a2546e97617a3b46d8e91c22dca7)
(br 93
(k 7 15 0x2b4628529aa1e46e85e94e1ba6d8364792dc2244f8db1b22645386c9a22ccaf0932a41e4748d11722c46e8a719a4a84f8cd17a2bc314c91b629c528e11ba4e8578629aa2dc448a715a1e4548dd1c25586a86c95e3446e86892a4b8ed)
(br 89
(k 7 22 0x3546f8b70e1304748db1b2314648a90c91aa428338db1f437c6a8c918a5182f4db0e90fa6a8a616a1926a89f1ba688628d10e93546494a18a36c910dd14e3545a88f14a1e4628b7192668648e91322746d8d91a23345793618a2f46d8df12e3646a8a51921b6314cd2c429c6a86a926284528af1be448ed)
(k 8 23 0xc51aa26438462899075354bd0b112627c5687d172224478991d22f48b08d3246c8264c93447683a8dd10a364234c50d118a6a84691e384384668dd122364a70c5073146244bd1724a86e93212a37424c8f0c63644c96a3b4ab0af1b2294668e1192354518b11163b49b0e918a374a909f1261265385397a28452822cbd0a71e45589f1623b44d94619215a28cbd14e1165888d1da1a24f89b1563a4af37c2f46c8b113623c648649723343f8d11da4b8668b914a3244c88b17a1626f8ed0498e92f45894e1a237c748dd14226c1d25e94e2e47695e15a3346892e6d83647706a98a4586d18223c3249f0c52340f63b86b294354950d92a4304db09312a7089909f06d126628db26c7686a8d929cb7))))))))))))
(br 115
(br 111
(k 7 23 0x1762f45a8930b911229cd51663a433cab0e622c518a11ba36c2ec2ccdb1723a4c50c51b625c5c8cf1d24f8b70bb16e2cc5c8e91b60f24597e11236c708e917e638538a33342ac5988f1362f45b84a8dd18a588bf1d21765c84e8c52846d9860ca13e6289d1862343989b10e18a528dd07922c2a4b10528ab24c398a315236cb50b51c24a8970c5152668598668ce5c99605997a5d8cf1ca36c2e4334bd1763946d9121726587292627cd3)
(br 105
(k 8 23 0x718688ee12a2e4610c91a2638c30c70c25486f0931824f8718d122c30427ccb19231c6189508d2b4578933b43b44a8b913e1844597a17a1ac689660950ab1865697a35c518871d233432c6084797a214379a21a25c8568ed2cc3345c8ed2bc2e49913638c890870ad2cc4d9aa18605624cc10c12b4408324c12a44589b0cd1a227cab1c61824b87197219a2bcd50d515e5994e0d51c66683388b1525e82f89f2942a4af02f87a488cb1da1aa3c87692e11a3b4b50952ccbb07498e1846a8cd17a2d437866916102598bb1c6087184b90b90cd2b45e8bb1c62ac890569da4b87493e1723344089f1c64299e17a1aa338d119217a5c8af0da2a46386a90a6d8e5)
(br 99
(k 8 26 0x314e3136394668951ba1a4618970ed2c45984689514a18c4b89b122558b51420aa23c5f8b519a648718b31063345a8c912e5495a2ec4f8930bf0532bc558b318636c708709c62ec768468ed1ba5489728c2d428c910c3166588a10a12ec2cc668551426482a9b6384b708f14220c458728e330c5f89f1c2192448d105e986384950e31a22a43192613a374508d113e2fc5294614222c558e1314c10691122b4224c51c625c4f86298218a6d86094605f8922d493146688154892c4314589661623048308d0e62d4a91c2658468811822c42985893e1664884192e28c5584784791a498388ea13a334770ab19a2c46091216a384a10c52fc23c708fa18a5685b8e12543044e84790e14c5f8af0fa3845a95219a384bb19e0aa2345489530ce9)
(br 109
(k 5 13 0x2b4cb1862ec2f46e88f28c32c850711165386192e27ce50e52bc64887)
(br 114
(k 8 22 0x284344a71762c42aca51862f42c42692e095384668bd14a3449f3042fc8f13a33c578b31162643742bca70fa2745d8e11a2176598498bb25c5586899e14e2fc67986518304a70c3112558b312633cad0991a22e4488b51262c4559361161f4598ab1823845f8ad19a2742ccc31222ecb70569222a41e49d1a233c4b84b99219e4c84189915230c4b902156528678970be2b4b3079132324418c51662a48f04f0c65f828899186324268cf0c6314598ab12e2a41f0a915a2742f91217e2ac668ad16e2cc5a89b12e33c3d8a619e234528c922c2946089b132274a30c52eccb)
(br 96
(k 8 21 0x5f9261ba61804ca91a23b4cb0bf2445a8c50e30c31a2314a70d610e658ed17a2d82f443986668768d118a30c548bf2ac314768bd0f6344668ab0c324c708488c338c2a4bf16a478538c335c13c748931521c23693e1c2334618619c65b81ae538ab3442a4e906d1524f8549921aa588ed0c538c6682d4b11ae254418bf13e2a46699619223c6b8cd30c8b0e10c53447483a4a92c4448ed14e1266485c8ed2dc314910a930c2fc568b91da2a4539c65786484f9963a470830c9d38c7683e8a92ac30c709ae3546892e14e08a3345a89f15e1023c9da354508e31c21a2528c906d19a38c768bf2a438cbd1ae126619461c235430ccd1c6314558dd0c52bc5f8a306f1ba2fc5795212a30c7097a1ae38c358931ba32c870bd1862dc6592e0c535c6e9121aa3845889712a2dc5093e1522ac588a53b4bb)
(k 7 22 0x33c3a4ab0ab2643a4c91522e4688dd1c630c3140ce4f96238c27c718a929c29c628ad2743147191e35ccb0af162274b733406b172284d1334618cf0c21d4448e113a29c598a91c6294a304e8a51aa4d8bd1563146b86691213a4a8a716a284658dd0ce2cc548bf2ec45893)))))))
(br 113
(br 105
(k 8 21 0x378528b71460be6297e25c428e515217e2cc418891522d45c84996e6e8428b71ca4784388f1322a44d8850fe394a70a335c1b43f98e0a514e6c8851622644d8a1174116354931ba35c448e518a324638a12342c4728d514e20c468950e5284478d11262dcdf0bb14637c7286597e1be5986598e196648294dd12a5b85b91a4f8708a116a1be688d91aa2343545a97216a638d72bc354608b118a1625489b13e324cf0ab1ba314478509761464a88913e0c521cb10853241dc609522bced)
(br 99
(k 8 23 0x30c30ca508d14a2ec728d715230cb90bb1ae30c748ad12228ca109d36c2947289d18622c6b8a70c52346d93612e30cb70e917635c6885c93606c4082e48d142238509221ca528c31b62745193e0692b44485f1ca1525e8348c323c2b45b91a1ae4b86094a6484f8bd1ae3644d8db1a22dc6182cca116e5295e172234508bd0749162dcc908b14e578c30bd37c6d89705793e4e90614e3444c8a911625c274c918667826cb912e7682e8678d630c2f8b90f6264628468af1863245b87b3a422c5e976294548db2d42bc2d4b91822643688113a3a46d8749421d2538648db1324884c93e0be6286f9ae5f8e1)
(br 111
(k 8 22 0x890850ad2ec728e911e176579ae1566c8771ba26c588b50588ab1ba5a9a20ab2f44d88d12a3a46e89f162528498af17a3646e96e25c2842ac8517a5c85a8408d12bc4399e15623c4186e9422545d89317a2a43f88b08b15e5c86e8ab2443b4438bb26c678468af1ca4b99612a3642bc4c8a716a5c89d03297a5685888e2dc2f421c5297208a6c8ed0552c4ab1d21d2478748b515e5985e8bb35cbf09916a1325e8b70b724c3a85a8f216e4e85a9362bc658598b917a508558b52fc748598dd2042e44189713a26c658951ae3a4a90dd172214164951d25884f8e933cc3)
(k 8 25 0x22cbd16e2cc5a8971762ac4087713620c1c45b8a91361ec498770fe6d8558bb17a17a5b816c5d9722b45095e15e529aa1ba2d4bf0bb17e6485b8dd314324578a112a2fc26ca50ad1923f89932c3246b8af29c2f42bc5e89b3a42f4990c527c5d8578652dc32c9514e3244289d30ce510e1ca2ac688a11923146d8d50dd2ec394b30cb17a438458c50bb3843c8971424f85a84b94a3243984d9462ec4188713e5b86e8e109d324a7029c9d2dc4a8850ea6b82745e96e22c628a714215a2dc870e51ba314730911ba518519ae2d4bf3642941225a93632c548478db15a284c909b2cc16e3a4c91aa32c4d94e18a1b6768a716e5c8538d517a6186a8bd18a7086a8c31a22b43b4db19616e16a5c8c31363a46888d25c6c95e0e924c4b8a51b63246c84599629c2e46c96e5f9820822d44b83499230c3f83c9c22fccf))))
(br 111
(br 103
(k 8 23 0x384b915a2ac344970b92944e85e89f192698364af156294db0d31721aa558cd1b6274890c90d62f49309930c2bc3e9461aa3844f8e51463344e8db22c28c688ab3743245787717a354c50519a2374698a515636c4f8e123c2e4708bb1b617a568dd25434c5d85d95a1b6628579a20af3846b12a1c23445492e18a638ab0c91265b8cd1864d86c8d10e11f4638b912a2ac36cb51aa10a6685c9a61b25b86897a1a26e94e13615a26c810452243345d9aa1ba4c8bd16a30c728248cd27cb30e10ca0ea548b317622c728a512a3146182a4392e4204648b91b65a86897a658e9)
(br 89
(k 7 19 0x699b63146c86d8a13545c85f8b93843145097a10a10a6d8bd18c314314db17a384931ca15a6b82c4509aa3847685a97a1c25c85e9ae394ab08b0bf314708e517a35cb706a9b234c478930cd36c5b8ed18a35c9f0d31626e8134e10ee35c5e83c9622d46e9961362b41ac4d98a284768339b61fc5782b89d2a46e86c9561b25885a9960aa0e632c6293a2bc3a8d92f432c314b50e2374768db2043b4658db3942644f88f16e17a58972618e9)
(br 110
(k 6 16 0x284364b111e146488810ad1522d49b14e10629cd114a1a25b8e90af1a26985b8e924c24c638d90e2146588af30c31c618d116a28c528b71ca2bc699561b23145a84f9a205617cab12622429c6c95e13e344a10ab31ccb)
(br 82
(k 7 24 0x2c41622b8bf0fe204c50631b26a89b12a2d42e46f19a1722bced0bb2b41bce105d98a508658d90d92845f9ae196196768d916a3547092619631412e658c53246a8cd0ea1965084e8c935c34cad0bb3849f0890bf34c4a877142192568d9172172708b52f4314588b90bd3844689717e3b4b705e99635c6c8e107533422cc70e12b41ca5c97e558628cd1762ac25c4d8bb1563384596e2745886495e18a2dcbf1ca6d8e9)
(br 75
(k 7 19 0x1aa17e6d8b10d92dc24c698d51da1326b86994217e6597a0e12fc2dcdb0913646a8d718c4786593e17a17a658db162394c30db17e2b44f8a31ae15a13e6b8e62f432cc30bf2dc488a70db23cc91a217a32c364c31ca1ac708618fe1aa518728d50e5224d30c31966482f8c315e5485e88d152538d12e4284658c33340ad36c668d51562c48b1861165c8d11c2638e9)
(br 116
(k 1 0 0x0)
(br 68
(k 7 22 0x40992314638951522fc5682acd135c6c8649721262ac5d8af0ab34432cb908b364bd0ad1a235c9f0d919276827c4397211e648930bb35c910bb15e2a46b8ed26c28ccd0214ad12a32c6287719a394bd1726986584d9a21366483247f23c32cab0cd0952e4ed06890e2b4629021166396217e344244b911a17a508489763345584e9da2c46996e1161dc4389f14217a6c8931922342ac9b1a66a8668d31922ec2dc5597e394db)
(br 99
(k 7 15 0x5689f05f3246688d1aa196419161ae5582b4d71961763248d0c32ac11a658bb2e417c538ab20c2642b4a114e2ec6293633811a30916518364671761fc398c512628c2348b16a21422c7d2fc1f4768c50873446d8439964e8e1)
(br 47
(k 8 18 0x18a2f4648a90cd0cd35c6584513630c5687096a2fc364ed2ac254708bf1b63b46691616a11e2d47512a394428c916e5886891a1dc196618bf0a135c30c6598a17e4d8569620ed30c6b8bf2547085186f1162fc419a213628c6c96e34c9d054956234156509861865d87705f9a2418418933842fc6d8e126c6985f98a6a8334518bb17e4a88f10a1163b45e90e11e254429621aa3b86a98a1a22f4ad0af1162fc558bb1c24c8910e10b132c6a8d315e4685e8e12dcb9)
(br 54
(k 7 17 0xcb3846286285e9a236c6c95e196314768b11423e8568d1102438688c535c284468e12442849b0db34c15e688d71a63945d8db0bb3b4ab02acd107736c698922b4488a32fc32c6b8ad17a29c4685597e28c648c5334156668bd18a344578933542ac2accb17e29c398830689b232ccd0492ec124e11460f2384a12e435c4d85c9a22c45d8e110234cb7)
(k 8 21 0x19a2f44c8c31a617a364cb0b5162768218bd11a0e522c630b11ca6186890e11a5b82186b14e364548a3384284688bd1b24a86c8d11ca18c619062d4378428bd06512a6c8d30de3f8578d927c3446c8339da2c4378af10e34c2d47732c34c2c4c317a0ee658389063645a98a1c22ac619765c85e8d317e4989d050986126254ab0c335c6884f9c2172538bf01395627c384bf0f224c6c8cd09d30c8b0c33142ac5f9b612a30c558b51923149b0a11863446d8bf18a1565c8a7064116218459722441988d0321d4bb05884e2345d8ab17a2bcd30af0ed2ac708db17e35c5d8d314436c6689f20cd5)))))))))))
(br 109
(br 99
(k 6 18 0x1ca6e8d7136264588a515e2e4618870b915a748971c214e384c90e918a3846e8e534c34c578628dd394354d7136384ab0e90be384bf)
(br 114
(k 8 20 0x1ae0de4789b0b624c538af0ee2c413a568b70b718626cb9166708709020a311e224488472f4408cd18a26cdd0dd2ec3745894a1aa3145e89d1ba294668cb0b92ec2dcc1112508508dd14a6785984293e1fc318a50da29c518bb19e172478498e118626cd70d7274314dd20c2dc28c9b11624c448591b238432c6c8a530c3546194e4b83787d07d1fc588a311216e5485b8a914c5d85898a22c374a71c215e528709ae5582bc6d12e3746a8ab15a24c3145699e0e21c83486f07224c7314a30c14a349821822f4478b11562645389d224274608dd2a414e618dd2ec8d)
(k 8 27 0x35c9d0b10a11a4970733742186309713a5186e8a923c284a509714a374c31aa0913b4509661c24187095615e5c8c933419c8905789d1ba6697633c458bf12602b9da6685095e1da198191561da2ac910cd14221c5792e33c3b48b1ae2945f89510624c6e8768b90bd294224d706f2fc418b1093314599d23246198229c10e3144f8933b43389712a1c46e8e113629c4585f8c53a42844590a05890a11e5e9da3846e9461da1da7486b2bc5c8628e11d24c86696e3246a9a619e3142b4cd1aa25c4f8b717614a26c5689312e34c509d22fcd9)))
(br 107
(br 116
(k 7 23 0x13628c30c688f21b23684a96a16a2a86c9161462d4598c919e2b49d15e2345f85e84f9b20562b4488b929c468a319e16620c890b32742f49708d2bc33c9b08325430cb10a12fcc10d91722f45f92611a16a588459aa1426184992a186438830b514c22c5a8f606d2349f0d925c5f98e0a50ce22cd911a6584a9560d11722449316e3646585895e15a459a61021622dc699b21a6558b91aa34499)
(br 105
(k 6 19 0xe51c217a6485e9222d4638bf18a3345795a2645c88701b4890fe23ced1ca384648b932c264488cd1ba2e4728e11925185684292627c4b8589462d46288713229c419861b2608b7)
(k 8 24 0x27ccb1162845e8a7166314668508c10831862b4850ad15665873132186284b90632c4598608619962e4588bf1aa5e9ca1a22e45e8b30e11a24b85c9221ca618791963245b8c524c1867287d18a2fc458671ba1c44788310e25c4c8cb0c313632c5388b1427089316e6c81166c8e510e708b31da2dc4193a08b10227c5f8b7364678ab0e10b930c4c8cf11632c608b10c329ce50b1196598ed19a354a30b30689aa28c568e11722cc658bd39420c5c982364af0cb1622b45c84d9a20f25788914e1a24c87687689b394688a713a28ca10ad19a5586784c9da598708ed0fe314489261366c8dd10e1da5b8708ed1b2374c30e51865e82b4d113621c3f8b718a244618dd354bb0930e520c468ab0e532c6e88712e1562b4658d1122768d91c2324c7)))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 8 25 0x2b4548749821ac518529121b24888d0e92bc2fc638f218a648608ad2ec3a45e9620ad2f46c8af0bb24c970671d22d4608c91763b8568c11462fc5890a2f89514e1b21dc408950fa2244b81f08215a5e86c94e30c5188d0ad0872c44f8bb087364930e92bc156578bd2442b48512411e5684996a2bc5d8b3156176618539921926286497a192428952841462ac448922849909117e2b42b47b0ee1fc5e8b10e918a4c8588ad16a1ac629261565182f87915e21c4d87f27ccb0e911e204314ad12e33c558a314e15a2fc5190a1464a85a8da11e25c568a332c2c4c70972cc2ccc922c1122bce9087314518b308517a3185e8de1920d25289f0de154428f630ccd)
(k 8 21 0xc729c29c4d8af19a18e6289123429c8312e1722ac56883152254669aa13e142678d115229c5d97e1aa31cb50c717e5b8678d917212e6a8cd18a17633c3497e528628d515e2fc568d109f18a2dca519e588458b716a1bc578cd13e4c9d20c50e62e4638970cd23c4487f14e204e915a2f4648a31aa658b31ba17a1763087714226c2ec8b14621426ca912a17e1ec6e89f14a688254d529c2ec5396617a6c8254d516e29c6188d15e588328ad16e2cc538cd1ba15e284a50931522dc870d91aa3048533ce1)))
(br 103
(br 116
(k 7 21 0xa10bb1dcc110623c17e2b45b94220c284a30ee22c479ca182132728cd1e4176728cd17a4e86695219a438a706a9423246687b1526384d8d518e2dc1bcbb1161ba61861906136598a72bc2843288d1ba21c4a8bf14a15e5b8c309e16e638c91fc2ec2b4cd1ca1d4528b91862fc4a8a71a21fc6392e1822345389b1662645788f1062dc324578dd3942e4c70dd2a49303f8a92743588b1762e45788713e29ccb)
(br 102
(k 5 13 0x16e304394c31aa2ec438a70c90ee14c214630bb364284c30c30f24184d8d92a4e11ba2e45e8a3)
(br 99
(k 5 14 0xa51862346e8b916a21c5386c8c31721524d9da1b24185d92e314648e1)
(k 8 26 0xed07690e1e45989305b116508a317a2c4bf0ed3245588f36432c5c8b30fa5a8a51360b63243d88b1b2314658ab146254c11a230c5782c4274c30ea6c86c8b625c468af0cb24c4d8a516e13e16454854962364618ad3041e4548b718a2944e89b15e2fc5696613a649c21462745788d1366e86589b0d117e364a10d92d432cc909b374304284791b23241f48911e558578dd1a226c589661ba2ac648b5099284a50578c932c6e8609363449708b19627c4a84e936264548b509b2cc578dd24c2845a95a14a3b44d88913e2cc32c970cb2fcc33941ba26c0a31125095e374d10b52ac4f8d93943885a8ad11e354309861ca2bcc914e21c3543c885092264658b713625c568c311a324479c22f48304d865132164388833843d8a31562d4508b30a52fc568b91a230c6c8548568b317e26ce10b33244c87b14630ced0e514a6a8871ba2f4bb))))
(br 101
(br 118
(k 7 20 0x15e3a45987f08d2443a4639722ec5189309714a2bc5b89510e1ec2b44f9b224ce10af1724d85c97a0fa384748d10e914a5c8950e53545e872926314ab0d91c22cc628bd1ca4c81cc4d8691322f43389712672942156588748e112a244568a11624e84589d18e254468a513624c5d8a10a1394bf0d906b11e2bc4b89b1422f4e9091354558c52d4394c3)
(br 88
(k 5 17 0x364b50d9374628a3172304378bd17e324688ad14e3345d8d5)
(br 97
(k 6 28 0x16e4e8cd11a29c4d86f0ee28c2748118219a558a50a713a448bf0a51562cc5b95e0a62ac973945089f0c11b224ce117221c478d50a717e27c688cd16a354bd0af18a2d42d4bd10e27c6c88f106284e906714624cdd)
(k 8 28 0x2ac668b316a17e2ac5986095a18c5a9221aa5785b8f62ec528a31a2142344c90ad1822fc648d112a2ec930b70ab364608a91a24d84a91e0ab324528a915a344890ab31424c6893216e2fc598648f6314568a52f4e51ba21c5c89f0d10f627c628dd09d152364a70c51421ec6e9220ae3641ec6c98a18a4f899065344558dd14e578304c51061fc2f8d51ba2f4630bd2e42ecb70d917a2ec6891e1b22746890e1322ecbf0bf18a499c205e93a1ec5989b1722ac264550b62843999a06c96e668d11e42ac5e8fe21c5f88b12616e192558a512622c598890bd14a24c8f394244a709b172244668d92ec2ec398ab11224c688689ca26c598b919229c438d925c2fc2887b1122e46288f14e5484e8a51ba0ce478c90d121c4986c94e11e598b92d419a628d91ca22c19c8f0c52cc508870cd25c394bf14e1665a8538bb13a2ccc92bc274628e10a21a43a8a71262ac244509ca19a2ac708892542dcb531ce9))))
(br 99
(k 8 23 0x186344599463045b8d51562b44a8538bd1a2324dd0c91aa2b4558bb172254a10c92342e426cdd1a2628538539aa2f46e8c512a2e43e97e728d910e2d44b85f8991aa23c2eca50d9182344af16e12a6685191a19a2fcb11162d43346e9860b3304588d91ca559da17233415e6a9421423644a8e5106618930d912233459956126284668a92fc0c66a8bf1662dc628d92643347297615e2fc628c117230c5d87f12622c870cd18613c4a8b71062c46096a16a10e4682f9aa334284ad0cd2dcc90cd0c92bc6087b1762d44a8e527424c6c92e748e1)
(br 97
(k 8 25 0x1b24b8811061dc5c8a73544c8ad16a1aa608b105697a4786696e182364af0d91822ac5c976708334e10fe5f88b05588b16234464891294438b512e3545086c94e2b45e84f8dd15a244bb15e20c2f4364a70bd2bc5a8a53044c8bf3a41b2748c119a5486681eccd284518af1662945888b16a2e43b8a917a24c559da0c92ac0862f4a31361444897220c344a50c51c23244088917c3247089b17e144418b51222f45293a1c23247b14e2cc2ac528c91662fce90649d23846892e0b91a227ca317a4c8364bf1a22345688317624c708af2dc384166708a724c27cd911a22429cc915a2f4c10708c12144c8bd334e5)
(br 95
(k 8 28 0x19a538bb1123146a8b11260d22cc162498b715a21c478ab1aa1225998a27c418891722ec648cd152294508a73046889d1b20dd324498e117227c508c51162f44e870893156314314bd16614e6e89b14a5182d8710ae2243f8a715e1e46489d1b21b23849b16a2ecd50c11ba3144b8451162746c8b523c2ac7086311e16a364a10b52f46686098a18a4e8629622a45985e9ba234b73941aa1aa509b23146e8d10f6264668af12a294354b31c2116558214588ab0a66c9362d45484d8b9085334628dd1aa5182ac588d13644a87289d2845296e13226c6e8a52ec1666c8a11023146e87b16a2ec528e12b4ed0a11da2cc4789118a274278a316220c4b8a909d2f42cc6a8c515a244708dd1622f42ac70982578a70e124c1242f47d12613e6685e96e11a378d514e284e506a8a1334728dd2ece9)
(br 118
(k 8 21 0x1922ac708d51ba1362ac6a8e11526089d09b3943548918a12e08a354a10c92e46299a1663546e8374c13846c8408d526c304304dd15c234354cd17a1425a83993a3143548b0c923c304629667486a8bd1ba324528e11b24386c9261921aa728e914a3844c8d92ac19a518c9156364d12bc2cc518ab0e91aa344c1152374708930a33946c88f15a29c4a8b127c324304c515a2d4588609362546e8568c52943048d062956234528f60dd3049d06f182314a90d11ba518568578dd3046892e0c13446e8a518a398748dd2443a44f874992364518b5162668748c918a2c46888f264bb0a31560b3364c91523844e8950b33942f4518d93340792acd92940b321c668a53648b02b9b21e47086a9ca24c394d11d222c518cd12a4d8688648e923c4686c9361a2728990d128c36491093192628748dd1b2294892bc2bc608d914a254568488a515a5089d0a31cc364930af1824b8dd2ecb7)
(k 8 22 0xa51661fc388b10be21c2bc5714618c498ab1a21a22cc971723743345194e1824f8608dd14e5b86c9321823341fc3789d3642c4c511a1ba2bc5c8cd13e688498569422bce10d1264344b30b91263645997a1a22bc2dcc50c112607a689c22f42f4a50c51823546888b3246e9761522c46089b1b2374598d119a3245794e7282f4e11ca37422c4d9aa17a3747094e0dd3846a8d92bc12e6a8dd1c23247f08b294374538cd1b25a86e8d92a4354274cd12229c548528cd364709321ca15e24c508a5374224cd1b21266886c8cd3543946a94e1ba3346c8b13143946c932142334628e1156374264629724f9661ca3742344c8c91220e65e86d146668728be17a1b4d90d914259828cdd19a2647088d1925c8158791762346e8a319a5282bccd1923449704d99a374508bb1922c49d2dce9)))))))))))))),
(br 114
(br 118
(k 8 20 0x314384d11823241326b8e115e1325297619e6c8bd13a15e3644e88f12e18a5a8bf0f235ccb0871aa35c5d8e10d732c324a90b931c6c92617e3842e4d716e354608bd28c344cd0810a92246389f0932e4234a516a324679861c21be5c87093a1126a87d19230c32c6f8b112a5a85c98215e2e4c52ac2944b8c10f62d4618c714625430cab0c13545c85495e1a22e470926182284cf0bd2c42dc558933649b14e172384618af1ae2fc3048d19a19a384609521365289919229cb3)
(br 112
(k 8 25 0x478648b937c598a916a1a25786093e1464e85798a15e3048117a15e37c8d17c5585d8e70b31ce35cd10ad2043446b876182618619b615a36c830bb1ae39c8d0339861ae6089f1b23448906b9be30c608d914627c6d8e218236c5798a248738db18626c628810c11be4a86493a15e5c8ea18a23c738c90b328c6b9161ae3645e8c51925085c8bd1566a85799a29c25c2e4a309527c2f45d8b9224578459521be598cd06a916304508cd2ac22c50962182628c314e5f8eb09918625c758ab0af2a42647908528c33425c5597e498558c120c1343c8db23c39cb31421426a8a70cd1aa2b46d8af18a18a24cb92f4b7)
(br 108
(k 8 28 0xc316e16a598a10c63444d86895216e28c4d8d1274324870bf2e417e5191a1824f88f0993a42dc5f9aa1866d8be39c588ab14a224284648b90e317c2ac2dcc3172314bf09b1865a85f83393a3685f9ae1923b8610a31ae38c5591a07e5882684b9962dc50873192678e90c31562e4870cf36c17e6a8e927c13c6185993e5285f8cf1a2294dd1ce228618379823a47384187197e5b8870d123c30c9f0b71c66a8609b61326b92629c2dc5f8d70612d4468710c320428cc918236c538b12f432c5b8bd1562e4628a71ba39cad)
(br 106
(k 8 21 0x4183a4712bc5d8a513a17e588ab0712e422c4f8af2b43ac8f0668e2304970e921c2b4508559c62ec758c91822048d0cf0af32c758d71723044c89f19254835ccb17633c578558931245f8c11b65a80e6488b92ac4689d057996668719821525a8bf1d65b8748ab0b535c758a51b616a284b70ab1d22ec758c11f42dc8b0d70fa428378a91562bccb0cb31c3a4cf26c1ae578bb1d61966485d91a23c5b8b908f15e274b5344538468d71c62fc2bcb90db1565084992e1b64d8bd19e29cdf)
(br 104
(k 8 22 0x758dd1ce2cc314598e715e20c4a8a911e5b8429d20d24f839cb70b72845d89115a2bc748eb09b334990b32d410a4687315e618578c70dd1ce3ac578892cc4387491e1d6619260812d4618cd0812dc2748d1822246388f32c19a5b8771861267397229c33c4985693e6b86787313228c738e91722a44a83a4452243acc319a15c3ac9d1ba29ca50e70ad33c22caf18e204478348b51665d87b12a3a4518d714e5885789316631c488578d611a6186f93e1664c89d0f20aa1a4b11d62d42ccb90cf1be5487492a1be4082f98a29cc9)
(br 98
(k 7 24 0x30433c8f1d2588589161d2468c317611a2dc738618b711e5a8bb0c72ac33ca109915a4585692e14243996172374569c61d24f836c719162ec478cb13a5e8618a128c25c5c89d11e2045887919e0f2559921621d22dc66956274508971c62f4458a30e31c425cbb2fc36c348dd19e39c6f8c30c12a43a8b50e72c4114cb0df2bc1823498e1965186197627c32ce906789f28432ccd1ce37c6e8e9264284e302f94239cbd26c758a7)
(br 91
(k 7 24 0x2a42acdb0e90dd26c5f8ad33c1165f8ab1b65c84d8e71721466e87b1566384988f17e2f4508b51062e43d8bb12a2c4488e71c636c6f8cf3047586f83c89315e718ad11a2fcc309b1d61d64c87490636c5881f4932cc24cbf0b31b65e84d986668348c316615e3aca917e23c4d83084e9d226c758af102668e784e9265a84e8ea152718598a91025e879132658a7)
(br 83
(k 1 0 0x0)
(br 77
(k 6 13 0x1be33c2c45c87197a30ca30d72a430c5d8ab16238c6e8cf1be608618e315e668508cd1c61526e8c33a42ac334c30a133c2a4e917a17a6d85e8b51864e8748b517a3a8529ce22c2ac4c98e658eb)
(br 84
(k 8 22 0x459ce658e30b305115e6589d17221c6098612a39c609920c332c30ce31b62846489537c11c22ccb33c304b10cf0ad30ce90e9186334588c908f33c37c378951722bc47b9a22cbf0cf0c32cc608e90bd38c304450cd22c508b918c2fc6d8e31d64f8618ab19a102678b113e36c5684a9c613e5e865992196498c10931b62ac2accb39c3346f9723ac290e719238c3889f10e30c19e65966196458669721c66d833ccb1862e4ad07b10a608648db1965e8eb1f417e748cf1022b4608df3746b86486599e37c32ce91c636c4f8eb1ae4c8658c919e284588e91c63745e8db17235cb5)
(br 70
(k 7 18 0x1bc3a4c90c938c6e824ca115a0de738811563a4579960de6b82ace90c932c4a86595a18e324e31ae458cd0659c63a46e8bf162324408cf15620cc108715a39c6e8cf1d26f8648951be3a43a4c71562043a4cf0c937432c5599a192738d71f42cc31c598dd3a41bc2b4e732c668d70dd38c609320e93241dc6f8af12e6587492a196324bf1ae618eb)
(k 8 19 0x1d232c758d71ba33c668304dd17a23c718e715e14a658eb0dd3a4588638af3341967386589735c638b90579966686d86b1c623c749ba3ac711924c82ece91d639c71881142156608ad0c13743886099e097304bf0cf1d21d46b8bd0bd1ae33c5f9421c45683e992658db2d43042f4b315619c6488519a1824a8608be33c5f89d0d71b639c5f8cf1d6518af0b312e14a5184393a324124b50792ac5799619a2bc608db1ce3ac5c8bd1ae2d4ad0cb0af3246086395a1c45e9d26185a8dd1322cc718db19e3a4122658e930c38cbf09f132294b90bf1425885d8489962845897a19e1ec588931423a46e86197e27c2e481324df))))))))))))
(br 118
(br 108
(br 78
(k 5 21 0x3a48719e17c33cb5112254508c90a12dc488cd1c22f43245a8cf1c2558468e1294384b31ba29c738d3)
(k 8 24 0x234608cf0933746484a8339762f45885d94224c439a60d32545c8c12cc19e338c12dc3245d8c12ac264284d31ba344588c91722acbf0c114a0a52cc5d8ce2f4588a13847383245e9a60ec5882516e144498a5172354708658ad0c92fc748529723742fcd51661365e84d962338e71a24b865855865982374678891262b45f8a534cb502b45f2644f8d512e2e4448a50a513624c648649323a827c5f1be224810558ea2ec4f811172294408df234324b10751a617c950cf1a6254558b71723046f8e128414a698dd17e182438b91c25a8e70c419e1aa598df16e2c46e8d117e39c672a4374648ab1422dc6880d152254738cf244538608bb19e3742ecd309f26c304b11a21465c8d505c9aa25c2e869192344bf0c115a2c4cb0d30ee374a51ce1822fc738ab2dc2ac738cb19e488a722c19c19cb317e1c4188b11763447089114229ccd))
(br 102
(k 8 24 0x5b8b915e1ac74879132294c112612625ca10b313e10a2bc6b12e1c4318a11266d8c704b0c64885b9c22c4688e306b06712c4784e9b634c39cc10bf3842e4d708f17a588b51c6354a30748bf2bc2bc7091a1dc4f83b8de25c384748db24c2245f8e91c22a45899217e4a87094218e738598af0e22fc0aca11ae24cd31c63d8a706d8af3542fcb713e1fc688488b128c2d4c70c92cc274e114e6186089f1ae30c30ca30930ca5985991a39c304a10c11d22dc738b32bc39c950791a6304b10af1a625cb50af18236cb90df16e2cc6194a1722cc28c6f98230c5a8a9244638e314e4d8598990e92943d8598e908624c970852fc4a83794213c368608b7244738d71a230c518a718e38cbb)
(br 112
(k 5 20 0x8516e23c6e8bd0ea2944e8cb0e92cc5c8678cb2b41e47489f15a628b1304304a316a29c50895)
(br 99
(k 7 21 0x608ab10a2644d8890c132c688678d60bd3742fcb9186344a30619ce588950518ea5b81ace308d0c139ca30e72dc2e4cb16233c910c11626a8589be1a611e738b510e30c39ccf1be3546e8bd1a25684485789d32c478b312a2e4458ad182748588bd1562942c4911722bc2049316a26c689ae116344468931362d45488f1ba5d8a7)
(br 104
(k 4 14 0x39c5189f11a284568a51d229cc11ba1b45f887)
(br 96
(k 7 21 0xcb0a312e0ca3e9a61c64d8b316e16e558b90569962944e86518a7384b8a51ce4885283b9a62f48715e1463a4548b115a6e83146789b214718cb15e468698cf17a2ac7389b0972e42ac678d321c2e4af0d33742ece916e50828c411a615c628ab1b61b638caf09113e36c5e9325a8df0911c62cc4084f936136588cf3545386e8d313223c2dccf11616e5789f0d339c2bc2a90e2d42dc4b88716a2bcab14e37c37c558e3354c9)
(br 106
(k 5 18 0x3246289917e2e4718db1661b64f86d9561424884d96229cdf19622c568b7)
(k 8 27 0x4c98a17a2c45286593e33c358db22432c750cb21c6182eccb14a3c84f91e3745489511a14a23c5785798a7486183d97e13e678890712cc2fc5e92e23c264509760991e4cb162374ad08113618a4c8b117e166718e91ba518a734c0ad1ec258478c2284589a62dc618a717a26c558af0da3a45d8931126489d0bd12e23c2fc8913a1ae5085e92a1b65289f1d217e2044f8e91122cc5189710e2dc4a88f31434c1dcc30d317e438b718a25c1fc3d89f13a5284391e588508588a332c629721424d8578c31a63a41ecbb1121e42dc4493608f214b105b0c44f8bd17e2e4c914e6f86986b8cb2ac6d8cf0a338c5c88f13e0c4548438b91c61ccad0d32943f835ccb2bc4e8c90b90be3244d8e314a36c4f9be1a638c368ab1463146d97614a23c3289d15a36c628c91722ece90ad3744b8a72d42e4528a115a1be5e89716a2a4128991b639c6b86f98a16e648bb11633c748af14e37491))))))))
(br 116
(br 108
(k 7 24 0x1aa2cc36cb917623c34c378950aa20c598990fe25c4f96a13e608468c11a64e86183989735c758a511e2e46d97a1a6568e70b31ce628ab0588c134c738ab1862ec5498e0ee344448690b526c7383b8b917a5285298a23c4985296608a5884e8a917a2249918e5b85b8d716a2ec4789718e6583385593a354468e714231c2748f3342c435c8b1562644d8eb0b51566582f91e2a44989715a6e8a7)
(br 102
(k 8 19 0x13e658bf1aa152528990991aa4a84e8e114a3ac4a8bf1fc648294952dc3682b4a50fa2a42e49b16e324cf09b15e2ac26cb7196598698930931fc4f86112a1663a8711563ac4c8890fa468e303887d32c2fce11c633c5d8c10af2243acb90e31d604238ccf11a1b44f8559ce1765b93619610c448491762948f0cb17650824c6713a38c528b528cbd09d16e1f45f8990ab2bc4986d146384c70690ee12a468e31c21c25f8559661c63847f0cb18e488718cb23c32c7094a18e2944489b0da2e45996e3acc50b31962a45587f0da1565b8bf09f16e5285d8bf28439c7b10e38cd1)
(br 96
(k 8 22 0x718a518e35c26c9d0d7324a106b9426885f86d9a631c34cd71862ac6489b1a2384850c91a2498508418ba14a5686993a15c548bf0c71f40fe528ab3441865892a2e417c93192738498b31860dc3e89d1a62244d8a51d6126508e70b111a5187392e344b50d707722c2549b07f38c6484f8a31c6418931c236c5597a18e34c708708d327c274db1722543aca505f3444d98a29c17e2f47f0c723433cc3077384384650db2cc38c9b04a99e36c5f8b11ce6b84d99218e33c6d8d72a433c870d71ce15a708bd14230c648871b65a87398a29caf02ccc51163f8751462bc588c917a224508a90c916621cdb12e24436cd702997a6186d97e29cdd)
(br 110
(k 5 15 0x2bc6d8b30a70b132c5b8ab22c5689d0bd314314910b31464a85f8b72a45c9d612a5a885)
(br 94
(k 6 24 0x3ac6d8cf17e2dc5189f14e294368508f20a53ac9712612e6588f09d3441d6578a716232cab0eb32429c578c91ce294368a915a5d8b510a30c70889)
(br 86
(k 6 22 0x15e27430c41916106588419221224a84a952314558db172638bb12625c528498af0fe30c5a8c53ac24cd10a912a1fc678bb18a18e4586793e344589a610634c678e31922d45d89314a36c6890a176708a7)
(br 93
(k 5 15 0x192528d516639c28c9f0d51ce5f86a8da152244368bf0fa3244c8b714233caf1c234411e27cd32d431c85)
(br 90
(k 7 23 0x6982646d12a2e4358930950ae1ac2544f96224cd331c31c790a51d66882a8278f254835cc71d42bc628d51a226c519c615e24c4d8a51a227c518eb2cc39c31cd71362e4628d51c2294438c91a23ac6584f1a62bc5193a15e32c4d8b312a27c6b8d50f20c42a89d11e384648d114a28c548fe36c4b8a7)
(k 8 25 0x8d22c6a8e10ab3145f8b91ae29c4a8498691c235431ce70732546283104917e23c678d513e0c4a30e71a2354658c51c22fc610491624b83f8d51123845c88b12e3443d04913e254538990fe528708cf1ce344628499aa29c6b8c31b4d303d18e25c518951c2344628c91223c82dc698508cb2e4598d731c278670e617e39c6984f0e61bc718fe26c648648b917e314a30cb2ac128739aa25c708d114a4e8658679421726b8951923444b8d51561aa498a70cf16e1dc538b313a24ca50a7314eb0d31aa1aa758db17e3143544a98e14232c638d31c23549d1ae1a6738a72a42fc698d71561a635c678e714e5c86792e1a64d8b31961a6618548d5294648e11a213a34c4f8cb14e6289121435c698418cf0a12746b98e1a67387599224c35c9f0d31c633cc30c72fc5986586598e2dc6498a1322a44a8871a62fc628c319238cd51c229caf)))))))))
(br 112
(br 104
(k 6 15 0x2f44a88b0d30fe568bb16a2745189b1222641dc4389d11a24421417c8707a328429ae2d42f45c92a15627cad0d716a509be17e1c6568558b137c6e99a1be2745f8c31166a8c5)
(br 102
(k 7 18 0x4d90a1025783b93a2546586a9422346e86e9261261125d8c306332c274a331418a57885142244b10ad16e32c25cc310e2bc2bc93063314314558b7186519b629c2545089b19e37c538c53647182b49d136224468b50ab15e37ca10ad25436cdd17e2c46c8a71c6244a90df11e2bc4486193636c5b86a92a2c4438bf1c629cbd)
(br 96
(k 8 23 0x9b2943f88911609933c5290a39c6f8d516a14622cad09f15a4e851867916274b908525437c930cf14a3546f8e715a2e4d90b70832bc2d4bf1362e42946795a1dc5d85b8ad28ce30cf0992546f8ab17e3ac2e88d1461ce5686b8bf2d42545a9061062bc7594a1ce364d52c435c658e706b8e7136429761ce7187196e16238c6b89b2bc2dc6f9265486b8ad0ea2045a87111e324dd0e31ce2545b89f1ba24c27c578b726c294cb2f412a2b49f1ba3245c8b71be1be5f85f95e1ba5d9660cf2344c8970b71ae4884b8992fc2bc4c8b50ee32c468a524c2b424cbf28c35c9d0af1ce32c4c8cf0652ec9f1d617635c5193617e102294af19e28c791ba17e1d6498d925422c4a8e316a374518b32c4c5)
(br 93
(k 7 22 0x6f88519628c234bf1ae11235c9314e11a558698d714e5b85f9ce11a61813cd91d6628658df09b1c65b8ab14e39c6197a0df2bc3b88f12e1a42bcd31ae16e658659162c433c851461a66c8698cb2f415cc50579d66184595629cad0b70f25a8dd)
(br 90
(k 6 17 0xc51ae30c488eb1be2f42b4588d735435cc916e29c5f8db15217a2c4538db18a3c86a9ba0e32dc4a8b31b6374648d715a29cd3)
(br 84
(k 7 18 0x324ad1d624c5287597a13a15a678bd1066f8568d314a26c6e8e3172428a709d04519c5785516e294568731162642f45b9d6126698a732c2dc2dcad0de2145887f10e33c4f8df0872ac5c8a71326a86f86599e2c427cbd19229cd90df196738d7)
(br 81
(k 5 10 0xb11b61ae698d51261d6718bf0eb126628a70b317213e2344298a23c568a71aa39cd9)
(br 78
(k 6 14 0x2c43c8b919239c528569d61b2324df14e1be5e8c309f1562b4588991ba294539aa1b230c598b91b62ac568a70c93142bcdd1ce658d3)
(br 72
(k 5 15 0xdf32c37cbf18a33c6b8251923742f46286595e264538cf3ac33cc31c636c6c8568d519e3748b)
(k 8 22 0x6b8df0cb14e5e86599e2645b8c30972fc6e86f8d919630c5f89f15a2cceb0d91962dc618bf17a368ce17a2042b4951422fc4d86c8bf2cc2b49f10e166468d70bf26413e5e8b30cf21ca514e6986a8ad09f1b639c6b8a73645f84331417a698b70f635434cd913223c5596214e648678eb0d32c4628c914e13e23c388c314e1cc588df2f434cdb1c63c81945690e0ad21c588bf0772644d8a11263a86d8bd2dc37cd71b21d6628678df13224c718bd1b635c658c51b2528a70df13e7395e17e2b4538b10b635c2845e8b119e36c730671fc6484f86a9962f45386d98a3246b8e73642f46a8b918a29c679d61ba1267596e19633c6d8951c62ac23cbd1ae39c790c515a24c738bd0e636c6b86d1b25791616208b2c4cf1262544b8a718a36c648628a71ae32c648e73643243c8870d31926d8810fe24c538b11b20b71e45092a32cdf0d338c85))))))))))
(br 110
(br 117
(k 8 21 0xad0df2a4598599961a26684398217a2b4548bf2545a8658d10bd1d46c8db11e5085697207532c9d14e14e628658c314e448558cb26c2b4618c51163044d86f9520ba5a8a73543643f8688d92544489b0ba2e43c8a713a1826286599a468548bd1aa15e3a8d113a29c658891b2334990cb15a2fc5196e16e2bc5a8579b6364548bf17a29c5994a18637c37c6714e1b24b85391a1964d8609523542f4951122e4528c508d1b6508418c514e30c6c89b2bcb1)
(br 108
(k 7 18 0xab16a6582546716a2845c94618a34c4e9321962d4618d32941ae2e46293a48826c2b0e305639c9d17e25cb10df1ae2fc679cf1260344288f16a0c42a9520b92ac5f8e718e32c6995a0e332c7391629c116518ad2f439cc1)
(k 8 25 0x13e528d50cb314569a636c648971a21a6508890d1192314558e314a4e8b912216e1565c8a11462b42dc344ad172638284ad27c2b4a512a0c9294c50b92ccdf06b96638c648bd17e31c354d31b654833ccb0df34c638b317224c26c6589338c34cc30b339c5e864956142308bf0d336c4895e29c30c6586595a16c5c8a51a21a64f86892a18e5f8718b928c3544f936146254ab0b921c6d8a712e5a8658d514635c3a8a7122224508e71922bc3244c8cb31c5b91604f8e612e2dce315612a12a71986136448559721ce32cb314e6f8bd1323541c66f89f142518d72c418628ce70b71ac39c811961462848b0bd2c42c4951a618c5c8db16624c4e8a907397e688a7136234628df30430c698e3166186498db0e71a638c469020772c4738e332c39cb70c51b62cc519822fc538658e314a2245c8c716e2cc538bf344cd)))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 4 14 0x38c6b8d512a2942c49f14e30c5c8cf17a2b4448db)
(br 96
(k 5 16 0x2d4bf12a1c6638cf1ae2946a87198a30c5389f1122ac5c8df)
(br 90
(k 3 6 0x3ac4d8a512a718a7)
(k 8 22 0xd506892e628b73ac6f8b90df33c21c21cad0b73ac6a8b92fc5387585f9be0fa2f4398759765b8b919e6b83f87596623c6f85b95624c6d8c514e26c7199a08f3341c46891a2246288714a658850df17e35412e2c98a25438c6d1ae214668cf14e6486a83a87d1421fc629be26c6d8a719a1264486694a214c319c32c648d112a26c528629ae25c5b8d515630c6d88914e2845c8cf0a31322245c87b0ee23c4a88d0a333c6b8a518a1921b65696e15a6589b0cb18a254d514e758cd22c2dc5883acb72fc284c911a16e16e5f89f10e2944b8ab1b6658b90eb16e23c508951462345c8c915a2cccf07f13e25c5f8db186628314eb17233c4688313e25c4489510a28cd71a217e1ae2fcb71661466186d90618a528b10912b44f88d0b12e41ac3a9961724a8cf0cf196558558bf344df07b1522c4418db1423244687598a192528ab1aa1ae4d8d138c27c5f8c31ae18a5b8559661465c88919e36c7597a29c9d)))))
(br 106
(br 117
(k 7 24 0x324930af1122cc698c10fe274669ce1ec5b84489b2ac39c4985993e2c4639ae1265a839cb316a2445597a0b524c578bd12227c8705b9523345d84e8fa1ce5883c97a2d4438af32c2a4638b11ce2f45294219a2ec5089330c47825c698912a43f86b93a23c4c88712a18e5e8ab0c71124683986115631cbb16a2c4ad02696235c2dcbb0811666482b48b174438bd0b711221c953140926486492a126124bb06111e234ad16a22431c24922688a7)
(br 99
(k 3 5 0x9d1b62c4688cf)
(br 102
(k 5 15 0x698d719e2ac244548589a6324df14a284448c30e732c5687393a36c538e3)
(k 8 31 0xd71722cc3c8e30793446485507b11e24c3c89910e176688c30b938c2a46b0752ac6485585d2c4af0af11a264648d1172162344792140ce558d11fc27c498ab2842ac890af14a09c30889162408238c90c916c418a515639c9b05f8f26d8558d117624c1d4bf13633c910498ce0ce618e314a36c5f8d125c2c46d8b318a13e648a5136156284c30ab38c9d14e6f88b09f1ae29c5f8b910e274508891b62cc648c31be0610f2284c3172324539c617211c4f88916235c9b0af17e29c4e8c910e26c308b918637cab0c91662845d8c51a22e45588918635c8d19e608418719761be176739721062ec6b1961c60ea254e72cc1164a90e1c6648a70af09b3244398a1721be598c50e72f4498a736c5f86d8a71722045e962698718bf1ae21c688439562dc5889718229c658bb1a636cb50599ce2f4538c51162ac4e8d110e27c588a112235c5a8bb1b638cad))))
(br 104
(br 115
(k 8 20 0x8511e31c488a10d323434ccd08f1ec2dc338850842487d0508b5156758850fa31c668a514e5182243f9a633c4d8668f229ccb0288b11ac0fc7d05215424c5890229c31ccf08f2f46b8e215e1e4528a10e628c1e4eb26432c2ccc71a62845393a0eb1246688b14e2445c8a12a42dc2dc64863034208b90922c43887b1321f44e8a92541ac27c990af35c5588914e06b2fc8f08b2f429c249966085285f142224668630ee35c5e885136264304ab1b62cc5388d162324c5)
(k 8 22 0x2dc6d8cf0b531c304c313227c5c8d709d3242b48311a2c423c27cc71ae314459a629c314ab38c668891520b10e6448449b61121125086b08620c5389d12a4782c4d319a2fc6b8be1b62f45109b18a2d43285114e2a4c90bf19229c668d71ec16216c548f65b84493e16e2345085e9ae1625a88312226c4c9c613e38c588b714e2a4b90c931c21c38caf17229ccf0448652f4398270d718c35c6d19e26c1e46b84195e5a8328a90ce4e821ccb1f41ac5099a1760ce1f96216a3f85895a12a19c9918e29cab37c19221c2f49517e6f8648f62344586f8cf17e314a319a29c37cb514a17e33c6f8a1152314558a73042fcc318e1be1c6628a51b631c5391e12a1465285287733c668c714e2a4990af0ca27c718b50c33146388f09310e2f46294a2ac468cd2b4eb))
(br 102
(k 8 26 0xa90f2304518c30d734c2a46291a1ae418890519224d8a112a0d65c86386098a478628c11722745d8a319e4c84b8c309713a608609522e4bd08118232c5d8a11362dc5c96229c26c2f4a318624c53885324e71b62fc52832cbd1b630c648ad0ad18e558618e71ae314448cf2a4324bf12e15a314618cf24433c990c718a5c86b8cb09b36c5f8a90db24c36cc318e598628428c536c738c70e72e44385196e16632ca90db29439c970b32b46496229cdf0c50e71266b8c917636c4f8629662c4468618b11766585d8db2e44c8498e72545f8294cf17e2ec4e8db0bf254a108d1362945a8991962fcbd14e758e3)
(br 100
(br 115
(k 7 19 0x9e2f438c771161ac3a8bf1662bc2f422cb708b1d6224ad17e10a578204459c61acc131c2bc9f0d336c36c990478bf1666385a9c636c4c92607524c4c8659b62bc718718a123c4f8bf17a5483788f13e1f431ceb16a2bcb1025cd315e568c713632c4c88933c628a7)
(k 8 25 0x274c72dc2946b86598a2e4d30b725428cbd15a0c730c6788714a1f424c9715a16e5f9820d3274568b514a2f44888b18a35ca914e718891321761362ec4889909b24c2b8690ca28c26ca114a6286795a18a588498af09d2b4618529362243d8cb10e6d8658cf15a24c214a10ca19e3d8a516e5486d88f1325f8498a317e2045c88315a1a4698bb2f41225e9ae0db18a2486d95a284498d70f228c9f06b1b635c4d98e29cdf09f1be2f45586b9b618e2fc5788909f1ae6f8a3162162698ab2b42b4a511a1ae11a718bb18e5b86b85f97a4a86b88d1be2dc498b52e437c578579ae0ae6982595616a5485791e254c53ac3ac698d716e31c5c8a718633cb3))
(br 98
(k 8 26 0x13a1165685b0f228c4286b95219c3a8b112e25414220c4088b15a2746797e2dc548b11661a42dc9b16a2e4c105899617e5086916a17c174cf0bf24c5586d083234d30c11a6214368b517230cbb38c578910b30d336c4c8d717a294196578db07b34c5c87f1241249f04098635c4a8cf0bd34c1e49111e264750d30bd30c6b82f46d926658c717227ca10bb1725b832c5c9861866d8d317e2645e8c705c986599626f8a703a8548be26c2c4c30e232cdf13e1be5085497213619c6d8971c632c4890a2ac5d88b11a1b638c548b131c31c658d730437c5c8c12bc37c608b10e22e44b8cb1b62ecb514e7381ce6b8b1304478870ce2f45989104d8932bc638c30b12ccdf0509c619e2c43e8ab2f4318b90ee35c498c3166518338e311634c3c8598c30a138c6f9462d4970578e71866f8a92ec34c2f8409ae31c5a88f1c656828ca504697228c569ae0ad24ce318e23c5996e29ceb)
(br 96
(k 8 23 0x7f1a61164a8912f434cd715e29c31cb10d32ec2545d9322e429c930992ac2d4bf09d07f2c4638b517629c3e9967389b11a33c1f42bc588cb39c4689b0e70d620c6d98e1b6678698bf0b32bc244c712e33c6d96a0c7294738cf1941ce5f8d31b630c468951d436c5089709339c5b8d309530c4d8cf27439c678db16232c599460870f65289d1ce36c498b3162568bb0c308d2bc5a847895146738b30ad24c5b97a29ce30508af1022b44689f35c658c30d339c36cab0952942845a8ab11e1f45185094a26c4699e1a612a678d71c62cca904f8bf32c5a8cf1ae1ce4a8659a636c599621ce498a70e315e39c5397a758df)
(br 117
(k 8 22 0x618a50ee39c294cf0d731c31c5d8d31ae548569b618e2ec6d8da09f35c698cf27433c5b93618e36c8b0b728c36c5b87194a37c738cf2545381ce3a99611e6386591a0e730c1d4cb071996438b918e6f87b1ae0b31366d94a1ce4b86f9461c64a86186f9ce32c518d72b4539620e737c37ce3136136698b317224c6385f87d0e219431ce30ae1bc5488d12e14233c34c3f84e4f85092612e4d84b8c72e4409960cf28cdb0df2bc38c6981c48732c498bb0a336cad14e5e81cc1cccf1361965e8b31b64e84e89b14632cb10aa29cb5)
(k 8 25 0x1965f8751762d46b822ccb2b42745a92615a32c5d93e29c2dc6b95e16a2b43a89b2ac2e40ea2acdf32c3489f18e1f44586f8b92844d87195e0bf37cb50e315a548d30ab17e22c658b513e26c528ad18e34c4487d30c37cbb0a9172284cf06f9c632c5d8d319e2544d9660910912bc4e9c61f44589b0df31c5a88111225c264d319627c678b935c5397a05f88538c31cc30c332c32ca10b91424b8718c32041c4a91122dc2e4b314a29c38cb515a27cdf0d335c6789b2c418e5c9b609534c568bf0d335c34ccb1b618e34c6d8d71425485193e25c38c28cb315232c678bf1761662fc4a88f37c4f97208f16632c4b8991722a4b50cb37c6d8d719e4888b0658bb37c224c715235cb114e0db2dc1d44f8cf1c6518699761b61545f8a331c2ec618ab37c37c910b51be34c6d8992742ec638e21222dc8b0639862cc5d86710638c4c8db1ae27c3e9622a430c224548c734c718b91b6568a72f4e7)))))))))))))),
(br 115
(br 117
(k 8 27 0x678db12a17c1dc6792e31c558699aa18e354af16e1a23549f0771aa5d837cbd1aa5482f86b27413e28c5d91225c699ae1ae1d45b8971521826a8ad1b649837cb918227c2e4bd16e314a70df1462b45b97e0633146a89f17a3440c65e8a512633c5b9721465f9360ee3045f8a730c1365e8b5156334688cf0632fc3a8891aa274548d712a172354bb16e4c84f8cd17230c678b517e2b4639961a22543489f0fa2f4448579b624c344a918a2fcc909516a15e688db06b2f45386b93a31c5d8c51865981521bc9f0a621c488b511a658af0d72ec26c57916314314a70ba2944c8c314236c32cad08f19230c5489715e638b919e0de2e46d8a71525e86f8db1aa21c628c918e35c3248b2ccb1)
(br 111
(k 7 19 0xe51ba2ec598d517a2dc2f4d315a314244db09108934c658a308d2cc384b709d294b90b9334748658db30c33c728bd0ab30c6689f1b63a49909516e2e44f8bb18e3546186199a36c294c51d25086e8d50db3144c8bd19a2dc2ccc70c51b62bc638bb0b92f4c31d25885e8589863844f86e9762ac4a85d9b63341d4558c519a126708b51622eccb0b913a36c5997e3a4a9)
(br 105
(k 8 25 0x1122cc4882b4399122ec678b30cf324b518e1da31c718891562445d91a16a4f8970ad14638c4f8bb14e2dca11d217633c7199a1120e2648e912e2849505a8a11927689f035856114991261322545a8930a71b4e310a608368951c6182638c914e33c7488d29424c1f43688d3b46b8a10ea1da598b512225c558bb0831ae748718bb15e1847692a1da35c719125485d8a90cb22429c9316e304679aa1926d82441f89536c7188718230c4b8ad0e324c518cb0bb11a284718db1865487f07133c529720c113e768768c2152488b9112142638b30911464d88d028c9b2b45289f1222dc751aa14631c264b71aa6d8608d51665d86d8c11aa2a4ab0790f62ec4589f14a6797a14a2e4608608bd2242248b0a71ac1fc7b03a91e6385b95e0d21acb304583b224278c716627c53956688e5)
(br 99
(k 8 23 0xb114215e2d44a86d10e294c90c9162338970b738c2dc930f61c6488ab18a36c448a90488d61da688ab18636c30c344ed2a4468768532cc244509763844b9460b5156488b713e2ec478830860e52445312a18c518319a238c4b833952152598e132c2c4184c90c936c5a85e9521b6718cd0db2542dc910c333c14264936186558588a932c3d8972b42ac618e1142196458a509717e718728c61c21625493e1c62dc708ab1a24883b44e87238c70897152224a30af1862fc718b124c184c930425430c5b8b53246087b1521fc7085b9963145f87093e0a12342dc9112e2746589f08d24c568a92c40fa17cb117e32c708b72ac22c2549d1d4e9)
(br 109
(k 5 17 0x1662145d84c92e25432c7714e2ac2e45e9221522e4658c328c4f8a5394394549162bc448c9)
(br 89
(k 5 10 0x146688c319e1c2568548b517665832cc91a22ec8b3946b8a1)
(br 114
(k 7 22 0x2ac708bb0c2156628628c927c548d13041ba384ab1a24789d11a10624cb70bb2645788b093182568708b913a2a4578ab0a7334458c914a6186e8d110e2949b19e19230c7088f12e2746886499e13a4686e8e11a2234a50b913e578569561923448b28c2dc4e84e96a3046788315a18a548548ae122304ab0ab16a2a48f04928c26c488b52945d8518a922ccb)
(br 96
(k 8 23 0x528693146e8e108b354648314648cd1aa2bc749161bc5d9622dc32c6d1462642ac458459462e4568a112e29c5b8af0f6374668c93b4176658a314217e6487694e1c24b85f87d2dc4e82c84f2bce303e88f38c6e88915a24c538a31726185c81185f32c618bf1ba2842b44e9c63b42fcc90bb3543742c4e11923b47195e548628c30ee18c4b8991626b85b8970e315e1fc4489d30c538bb08935c6e8459aa1121c6459924a86b8628bf1261fc5b9c229c314cd0e123c648a10c925428ced0a718a07a6687f1da2946489532c9f0d71aa2b45288f16e3244f8e11c61ba354ab0971762a43f9860913746489f1aa5197a17a116294d71461165f8d516e32c29c6a87d1062fc4f8c51ba2a46695615627c5f8d7264d1)
(k 7 19 0x126558549923b4688d705c9a25b84993a1da26c6894e13a3b4579760d52c42c4670d5274538b71722d45685498a2445d99607f32cc31c60ce2ac3c8e31865e99a0ad3347689d1860ce2e4648c30f25e8a70ed2ec718a51525188b)))))))))
(br 117
(br 109
(k 8 26 0x2141d45c95e15a558a31261a23b86e8bf26c2a4428a321c17e748c127c1ac4d91a37c21c6f8428aa1d44a8cd1726484d85f8cf1be428931924785c8dd2647685f8ed30c3b4bb0bd15e3b44d8932c421411c9519a3b46f8c30ae598334dd1723a46088d17e1d26f8ed2941be618cf19a3443f88d1a63b4970a30dd3a4478d319e2e47687497e30c4f8b113a37ca70c11d22e4678df1da1726682b8812b42fc950ed2ec698a72dc37c528479d22e46e84c97a638214a114a172378cd1da14a4c8a71361f46389319225cd7)
(br 103
(k 8 22 0x4b10a10a284c111e1ec5e97e37c12c12c9d12a1ec1788b32c1a6258d62bc32c7913624c18a498c312e2fc3989b0fe1325b87b3340565f94631c314708ed0fa284284bf18217e38c4c8ed2d42dc608cb2145c8578c117221c7908b23c0aa3789717e18c578b92f41823b8e31026683d98e17a18c609620e2688ce19a09914e268612f44789d19611a5b8c315e11a0c23b89b2e4214b10b131ce908716e254528294e92f4284c7162334558ed2ec13a2f4cb08514e7484a946162478d118e37c5a8ed27c2bc28c851b224c2d4cd0c11fc4d85798a0c6588628b523c2fc5890e16e3146c91a2ec24ca50772e42d46c8af19624c5593e3b4d7)
(br 107
(k 7 18 0x3b89309d0be0f6499b21b25d8d30812ac538628d91322c45c84295a284579c609d3646d06088d0d32ac6a98a2d48b0d918a38c274c90ca2fc568971aa3049506a96e3345886a93238c698af0cd3244686a8fa19a5587496a5981be4996615e4a8629162fc5a8b911e2046094a12619c2c8c918a38c204d30ad1925c8588f61a6438254c922c2d4a531c3046989714231c5683796215a458a31c629c2fcd90ad26c2146c96a4f8ed)
(br 105
(k 7 26 0x5c8c11c21845786b2b4448c9146244438639ba0ad31c9f0d51fc384950c934427cb31c618e2345796229c31c324749aa374a50a516226c4285895a374bf0af1a222c2c4931c615e598a1314354134c718a32431c790c92cc4286289f344344bf0bf18e2bcb109f0ad3745c8af0f631c268c515626c931320fe24ca51825e8ed)
(br 101
(k 8 26 0x5f8e30991c25690e1dc21c6e9be3340b119c718771d43e86f1be2a46093e0ea38c4095e1be3844c823152228b30bd1be17a6e8cd0bd2b4650af1be4682cc4f8bb2f4648d90df38c27cad0dd1dc748af2543745f8c11222bc6c8e10b33346f86e93a234748e329c3746688715a618538dd0ee1d45d8e31524786c8bf1422a45d86c95a24c5386689915a6e85692a38cb709317a3a4648b71722b45496a13e16e5684d9762245a8349522f427cb10b71865387086e88e49822cb317a2a46f0508aa579aa0932f44d8e917215a6c8c30d52d44784999a17a5f8af0fe1726f84987f2dc3843789914e23c4d97638c9705397a3544d8708b72342f4911d212a5988f0e92d4548ad0b717a4c85c9c6638ed)
(br 99
(k 6 15 0x930933241565697a2145c8910ad2842f4648e1126588499d21a22846a85297a1ba384951561ba4986a8e117a4f8498ad12a6487198a12a5c86a8c32c4284e919c3745b8d51663245c8e9162384af)
(br 97
(k 7 20 0xab0ad17c354e910e2d4518569260be3a44992e33417c5697e2441d26f87198a2d4438931c23344d09317e38c3f93e15a2fc588910b125c4c8a3374354bb0d51c21c2598a91d22b44889917e18a7196e102364688d516238c284bf0af17e5983b9765286f84898a38c688a92e42446c8428d90c52bce90d521c344bb08128c5f85f8dd27c5c8b11c6538ed)
(br 95
(k 7 19 0x568c10e10bd1c62444789d14a648a11da438a313617a1d43588f1da6886894e18208b2f49914a23cdd0569ba344608c91763b44d93e0d92f4384a71a22544486f93a23c5d8539c62cc769560e316a3b4d91425b82f4d11622b4e9)
(br 91
(k 7 17 0xe90931666a8c912e1361ec5988d1aa6286f8d52840a31dcc51d25786a8c9364364b904998a3746489b11e14a204af12a45862893192568708c91d22cca91da0c52746f84996a364608a538c3147188d1523546487319a1da4e8e912a264538a11be374bb)
(br 93
(k 7 21 0x2cc7480ea5397a324378b3136688e11c61aa6286a91e2846685093a0f2568dd0538753545688d1c238caf0bd1a227c4987d0a7224374950c52cc508b90309aa3446e83e2645886a8cd1ba2c4a51c64b8344bd1423145784a94a6f8ed)
(k 8 18 0x8f0769464f8748c111a3246c8e3069192294718d5112364d109f1d2354628d91c6458304c51b2708ed2bc3243a4c50fe1d24788714e0de6a8cd1ba2945a8ed26c548688d51921424388d11e1ba354930a127c4d83c90a1921aa688a71723b42e4950c927c4695e17a4c8e937c18a27cd51c2364518e316a2e4688cd1da1fc970c10c13a4568539b23842f4b919238c364688952bc12a688b937c384648ad14e304d50bd14e344478e313a668688e31922742145e9aa1b2344af0bd374c51da558304cd0cd12c334708d528c3545e8cd1a2374718df27c304364d52543145a8931aa25c588a513223ce906897a3a46a95e17a15e6a89f16a3644c89510e384549923b4b3)))))))))))
(br 113
(br 105
(k 8 24 0x612945888b146244348528b718a264314b11a2658264d91ba2fc730c531c37425cb10b73645584c9663946a86a98a3246590a16e12a5f9820d71f4728d512a3746d06c9aa1aa428df1ca4682fcd92d4234608d516a2cc8f0cb0cb2aced0d50fa3146f88311a3b46e91217e3541c4c51562c428cc11ae3943646e8b513e5b85b98e4986a8b104b3046499e1aa32c6e89508719e3488d1363844b8c71ca35ca90b71aa3742fccb0d51f45a8951925c8768dd0bf3145486f8d927c29cd10bf23c3b4c90a51326386f9460c9304cf1c2394a10b717e37c5a85b9a22346c8b90b310e6a84888d1726b8354b916a4985a98e1b227c588d71765586a99e3b4af)
(br 99
(k 8 24 0x4c8ed16e568468df16e11a418a70da5c89d0b929424c3043699623c358851b232817e4c9722dc2dc831da3644488f24414a27c6d95e3e86c8728db2e49b07d1726285c8e91b215a489ae0ed2346b95233c1ca2746f8ed19e418b314a6185c87491a2946c8c110a13e6184095a28c478b30c317a418528ad1f43a46195e15a5489d0bd0de294c50a7186679420d72bc4e8c31726886285297227c548c31363b46b8e91b2344970910e930c24cbf14a26c5d8bd15a33c6d8a92d411e5383198215c5189f1362dc284cf09b14e2d4ad0db1065485b9a2648e1)
(br 93
(k 7 21 0x2844d88905a648db0db1aa2744495e0f22846489f13a3b4538db1122c4c30af0ed304970690de20c4b9ae37437c6188915a3146e95617a37c4296a1aa32c6f89d1863245a8c51ae374b90db1921d4598a31ae3144f8871ba2d4bf0b717e2b45a89b13e3746b86b9be488628bf18628c558dd1ae2645388713e7084f84f9c22846b8bf162374d9)
(br 111
(k 7 18 0x3542dcd702b4af0965a8d711a26c419a20511666b91614215628cd72444b8558d52e43444393e0811d215a6895e21ccf0a30dd27c768911722f4678930a510e394539561da3646892e6585e8ab1661cc3d8b11ca3b4748488971ca2bc4e8a72e42f4a30b91d25285c96a09d0841496e5f8728bd1ba2cc748d702c9224a84a8a91d23d86a93632c2f4a10ed1ba5885a97e0871ca3287b1662c46e8b72e4c3)
(k 8 22 0x1aa2e42e4ab0fa27c2d4b314620c5088d1b61726b8a70a311a5f85585594e2fcc90851422b4c50579d22fc4989913a2f4c30bd097294278af0a52444c85788f2a4569967282d48519621c5084597a23c468ad1661b63145b8b514e5f8a906a8b717c498a116a23c5e8cf30c2fc498cb15230cb908f17e11e4285899e2cc568bd38436c678b114e16c5288317e32c548a10a516e4685b9da1b63b4870db19e344970953543545b8a72e433c20c748a52d4538a11aa2cc438db30caf0bf0678c6538a91862f4768d50852dcc93043246584b8c121c6a8c50dd14e1f44e8ee1aa2746e9461ca598598589ba4f821ca32f42b4588a71662a44c872956274324870e524436c588cb2944f84f92e5b86284896e284314c91ba2645385391a19c2448704c9165e86289d25c5a97e18a05b274b735cd9)))))
(br 111
(br 101
(k 8 22 0x25c364d70811b22a4c31920438ca4b9c212e368bb0c512635c6c8771c23245a94a0fe3b44682c98a2946c8e119217a688bb19a5c8648e11b2344548a71864f8408c51122fc5c8872c4284698c91ca3141fc649223347084994e18a4f8669523440ae648c31522ecb123c0da2a48f18a2c4449b619a142588d70bd28c5d8629b61624f8668ed23427c588d71da36c891ca59830cb9152364728488b9324538579b63441944a9c21863249f07516a5885c88912a24c4b8a911e1d4bf0b92946993a0db2d42ccbd0db3342745792e0ea344a70ed12e2f4550b91da528244490ea4a8d71ca30cab05f1161c217ca91721865e8648c31c22e49d0e12945599e14e2946286495e224294628a72c44a8254af28429cd10c319e2c4b50b12ccdd0ed0c52c47084f9a228c4585c8e12846e858966112558449b624cc7)
(br 103
(k 8 21 0x6893225c5e8a51a636c3246898a166708598a51c234c6493a1c2468708c91a62ac458bb19a5c81eccd146324708d11561a2234bb0d127c344871b6448708db0e1344628b918627c8f0c31763846e92a1a61126d8e10c7324214d114621c264648952ec5b8c326c11a578930f23145e8d11b216e698548b73244c8a309b1922644b99a1a6384ab0852d4334c30772e42f4c72b43246d86395a1665c88b0e13346e84d9a21b6364ab0cd15a36c870b719a5183c8c9274384950d91c23444593e538e9)
(br 109
(k 7 18 0x17e3643687715e2041b45393a17627c508ab19a6a8558e11da3546889f0ad334518d31763a48916e18a18a21c698911c25f8d119a3a4970d517e2c45d9861362fc438cd1c230cc70d31c23942dc6a99a1362746998a2ac74899176598638b7081314354951263a45186395610a5f86689d2cc364af176394a5)
(br 105
(k 7 21 0xc91862e4748369a2172629422fc284588b91ae314b30d612e2c45688906d234488bf0b72543448f0e528c0be5c98a0ca314298bf2941bc5c9325e86888911e2fc528b318a3a4850b71861c4688e90bd314439060c31b41b4d105616c338a713627c3a48513221cab0b31a26e8528b31562ec648a73542f428cd713e3a45d8dd1c23945385596e122374c51aa498538bd1763446a8b918a17a588769561ae3b45593e374124b31463a4af)
(br 97
(k 7 22 0x548c50ca4d8418bd16e2bc5a8a31664088f06293664866859902458649760f64886c8af3742a45f92a2ac568e90cd0912f4638c90ea2ec728e926436412e4298a3a42c8c70592a4204bd10e2ec76962102354578b30cd3b43549517612e4e8b70ed244568e92843b42445f97a314264e50bd17e56846966354284c916a17a244831ba2ecb9)
(br 93
(k 6 15 0x728729aa294558890931c2294648629422fc671661421666b8b11a2354559162e41a2648b11422cc7084294a152254b915a0e6214ab2bc5b8508c91062e45b8e131c748dd)
(br 89
(k 6 12 0x3b4748e10e12f4548748b112e2ac5f8bd1da6685e8d91d22a45a98a1b24f8708af0f20b25c88319a27c2e4c53543a4d7)
(k 8 24 0x448b9384384b708316e6b86285b9c25f86c95e1062844c8a711e27cd106c906638568dd0ed16e638e51c22fc21c578b717e31cd10af2d42dc688e112e2a4cd02990235432897152334568c714a6293618a17a6885f85b9a2314c90c92344c8a51ae3744f8628d714e3446e8bd0aa2b4d90c91b2344e11aa13a384c71da334a31d20d12e44489d0d1254638689ca2842e4c50c7354234a51da15a2945089935c3446b93e19213a5f96209f224638d51ca2949b12e1a22e4588a33743243442f97e3744a8528dd28c4485e8b735c6a89f364668e922c16a31489142146548b70b718a3846a8a53642dca70bf254112648c512a6386c95a3747492618e374708d711e0911c22bcbd16217a5389d1ba31cd10d11da3a46b9321b2384748539a215e4a82f96e394768a52fc3845e8af1261a24a8a53542bc6c84597a2b45b8b50d917e68822ced244748dd1325c85e83c8bd3444789f1d23546b8a3334ab))))))))
(br 109
(br 114
(k 7 20 0x6a8b711a2f45189912a3846b82a4cd1ae3846a9561ae384a71760ee29c4694a1261c2518a91b22ecaf0a30bd2b43c89d0ae2946a8bb2e41323b8a91c229cb30d71c2354528a71764f85c8cd1c229c24c349562945796209d354364cb0b92bc528a91620da3545288d2f425c5c98a1722acc70ab1aa31ca70bd2cc6e85b8cb13e679361822644b89b19a2b43049f15e0ca638a50c729c32c608ad2ccc3)
(k 8 28 0xad1ae548c51322e41327499227c448b714a30c438dd1c26382346a8951962fc4b9161ae548499ba344628b30e92c43a4a50e91f4478b910e1722ac294af15228c598890af27c2948315a2c45e9da1da2e4990ab2dc374c91866089b0af0e128c5b8b31563244485b9862ec678b913e0392bc2a4bd142224468810fe1c25185b8e227c488578b70f24d8224a30d23b8933b425c578751a227c5d8b916e568c71aa6684a8a30c11322f4519da1aa314e90ed18a2546e89917a3549b1561aa3b4a70e91462dc9f18e1d233c384a317a354638c124c2c4374a317a1ac5b8c91a22e4af34c33c498a51aa31c3849714626c4f88b1822ec5b83e84a9a612e5286591a244509d2196438c31a22fcd9))
(br 107
(br 116
(k 7 19 0x1627685889d2d4538811261da3a8a31421426182b4c922c184488b11aa23c4e91a638d10bd0c62d44a8b318e19e29cc30cf2341064f85112a2ccd10a1274588bf3045b89b05098625c3b8b10469824f84596e16e4e85b94626c2c4528950ba5982f8d116e4c84698e16e499b215a31c688bf16e099224b5146162608b90b7254d3)
(k 8 23 0x30c384cb16622c668508b3182136708599622ac2acb909108517c3a9867283f8851923b4708c318a1ca4892619a1ca498ed1c21c2428b51cc304598cb14e374448608cb3845f86593622c498b73640bd30c3549312a23c30ccb0d1284e50e51323b4cd0e1364970609c22d4728ed2743945086c9c22dc5a8ed19a354a30a31c215a354518b314e2f4659ca16e608d92bc1a2384c114632c66801e7295a28c669da19e6c8688ed1fc3b4b70d11da6283297a37412a6889b0fe2dc618c51ba6a9760e5284668871ba204688830c33b4518e10a3186384c10659da30c23ce5182344628dd1c25c8d90c31563744d8a110236476966324c703d9960f64f84f8a60ec24c670ba2fc6185893625c428910649da244344e11ca5688d1821da3948f07516a2c4668c91862ac5c8c117a4c87692a28c196769162dcd3))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 8 20 0x19e29c304c51521d23a8b10b125c3049906498220c870c53744a94231c558408cf13631c33cb312e142588a50a512a20c4493e14226c3e90e1d2558388a110e5f9b219a2fc628890c516a2246e95a0ce29c9918614a588ab18e21c9308f06518e568c91662546297a0893a46389b07e174478ab16621c3587b2bc12631c5990212c3d84095e26c1e4bd18217a488249561321a48b28c17a4b89f1321ac5184091206527c5f94a15a284c113615a6386091e14a598af0c518e294478b52accb)
(k 8 26 0xaf17e2246283f9a215a6c81b84998a2b42689731c3543146397e468498811863448f0d116a314638af11e284a70a916a3446697618a2c46c936126364428cb09b1966283796a2dc478a119a458588a70de1fc4d8c315628c568658ab314284c70b12bc0e61e4a52dc29cb50ad2649f0a70492bc6387f1422dc5a92a0a12942b431cd517e4986a8bf214578408c129c29c308af26ccf3a4598dd06e926176658851422bc2a44f8ad09a1ac3087508f2ec378af16e2d45f8c92f42fc6489f2042f49510e1962bc618a317e2ecd10bf14625c5089b07224c3a89f1fc25c6a8bb29c2f4d905e9aa284528d111a5886e8cb0f62c45f86c96a2942c4d516e28c134a72cc28418c648a92b4408a7166374166248a11924682ecb32942b49f33ce1)))
(br 103
(br 116
(k 7 18 0x8d0bb2844989717e14a3e8ad3940fa728ce30c30c5b8931722eca90e51cc448a707304d0a1184930f628c5885c91617e2f84b986608338e50992fc518d5065099214971661022f4b713e16e5299a152284184588bb19a4d84d91627c334830e51f45b86693a224394c30b70792f49719629caf04c8c912a194618ad152354a10af24c2a4cd12e214c7)
(br 102
(k 6 16 0x1ca2645f8a10de3144d8d51122ec5386486495a15e1e46c94e14249853873136528499020ce5f8c53842dc599ba2e45e8a3)
(k 8 28 0x2e44f8731162d4d91562a43d8b33b4618a5162314688af0d93042c43646a93e2b4478bf16e13e17e4a89d1622b4c10d921ce102fced364a30d90ce6e8328ab0de1a24b8870a92bc294790d915e4688514214a6e86c8b32c4364364c10632a46e88f14a2c4bf3942d47687287694e1da5a9b2344364728732a43946093a3743646f0ed1c25b8af0dd15e294a3162648398b50ed32c508ad1aa31468876992294578658af1b21b25988d1562fc234c90d91cce504c9ca618b90d50fe3145289510a25c478b719270906192194394d10ed2845585297e14a4a85f91e224344768e618221c578e5146224ad0732d43b47298614a6a852972374bb0ed1825e85d8529a230c4c8dd0e52c45c8e10a9354394ed13e3245e8ad14e4d8294d11da364364c912e2a45a87697a27c5887295e29c62876972384c7)))
(br 101
(br 118
(k 7 18 0xe52346c82b09e22c478930e51b23446092e1225d83388f13a092294c116e24ce10e51762cc448af182508708c115a2f43646a9722c44c85797627c7f0e10a518e2dc4f89512e6c83a94623c498e518a354364b12ac2e4588ad12a294498748d11c2364c71762845b89b1ca5f810e4d8971762fc569b21726a89118a5a8c3)
(br 88
(k 5 15 0xe915216a4888714e638c51a22f46e8cd15a2ec608d5)
(k 8 29 0x5598a2dc5a86c8fe25c509d22a4578bf1a22f44789305b83f93e34459827c8d1ba1ec4189b0fe4e85a95e16e5483791e1a21fcbf0b31a24b8a10a516a5d83c86724ce914e0ce3445d97a2b46199a21c518d50d11522745d8c516627c3345d8a91aa30c770a91765189510e18a0be4f8950ea334558ad1326c9c20ee23c508cd1921323440b62f98620c2dce91423349d07b2bc2d4648af0b61bc418cd3543a4488931922ec4785b8e9274bf0408a61b42f46289930c358d51761aa4386c95e132354a11a24b8548d111e0be5b89916a28c5d87d17a21c578c92cc022364c30cd2cc5d8a11aa0fa3449d11e1424394a11a2fc4389b14a1ec3687496628c0acc507f056334519862b46a9567284988913a334538c50e53644f87297e19a5e8d10bd374459820b90b7132284cd11629c448668913142bc264b9254224b53a45187293621c6a8d11ba384c7)))
(br 99
(k 8 23 0x1ba0a33444a88b324418bf1262ac264689aa1924685c98a146294bd0c91ba2dc5e9761262f45d9361a2619ca3645a8970dd0dd17e498c316e1ba334619062942bc2e4d92343645f95a23c374bd09d25c5a8618d92ac2ec6c8ab2c42645188b16620c5a982768142418ab0852fc3a83b93a0de468bb3545b8910832e43146a8b11662e46185c9327286192a17e4786a92e126204488ad0a22246c8548ab2bc27ca10a115627499176668b50b50b12dc6185794e0b61bc488cd234234ad0589425c992748e1)
(br 97
(k 8 22 0xd9354668668d528c3f8bf13e2bc478ad1322dc2f46a8b9304e11160dd14e08b314bd1aa26c5a8a116e2c4599b20ee29c5d92217a518af10617a364708d1304478bf3a4304a9021c5d8a7284cd13e19a2dcaf0cd24c344a31721265a87f0ee22c488bd156768344970a217c364a50d92e45d87497a264418408b711a21c5d90a1a22e4469821825682e4609c24983e88d1b23844b8b513e2fc5e8ad2cc324708d1176294af0e918a3843143e9462b4608ed2ac2dc344c115a1a44c8a533428c3b47b16e2e44b8b3274e5)
(br 95
(k 8 24 0x708c91762c46a8204418b71aa2ac5998a2ec458c905b9c2668951721c2548a7142294c10e13444e8d90499aa13e6c8dd17a0bb3549b04d9aa3744688f12a2a4b705b8a1172498971762bce10c11c22944e966192384314c11ba2dc2dcd92ac1b25e8c51c227422c628a713a6486c8c51c2274579422946a946728314e50971721fc4e8ab11a6c89919a2d43d8364b912a1bc3d89f1c214e688c51aa37459946146548588cd1c225c3989515212e508a52dc274339760d92e4648a91622045d8e12b4ed0334af204488970af2f4588b313e2dc2bc67176344518a90a115e3143e88f172294548d51622dc5193a29c2bc5e86299a2dc498a50a73541949d1762845885291a2cce504883b99a628a30de1f42a4dd14a29c508d1304e9)
(br 118
(k 8 20 0xe119a608d51b21163646689713a1265a8629aa18a4f866942254e90cd1921b26a9361063a4448b91923944e8d92ac1822e4cd1aa364728668d91ca5e94615e2844c8a7192354438e50c90c93045c84c95625c4f9b214a4e8508c11aa0333547b136394528a70a9314cd2cc1ca3347b1a227c344ab0992743383a8970ca2a4529d2142478b51362546e8668dd24c588304d928c2846e8e12b4bb066966304304e10cd3542f4970932341e425ce5182508649ba0cd3646a8609a22646e8b312a52826cd914a2344b8930d92f4ab0cd1b22ac4b8a51ba4e8668689822a4498509c23a4518d92bcb7)
(k 8 21 0x1822e42bc6695a156538608cd172518dd0629824f84e96a2643346096e19a3748f0d51362444788d1322a4588ad14e10626c4c83d942234d119a3746086c9261263343d89718a1265c8a31827085789315a374538e11b25586c8cd0bd3844689d12a5984985895e314558bd0c5304508a502bcd53445a8bd18a22cc91ba5d9ca0d117226c2e4bd0fa27c4e9b21ca578dd08d12e2945e8d10bd1364c99a1ba708c90e11a21bc6285c9b20c23444d8dd16a394cd0c535422c3349b1c2344970e5254334890d92643946c94e19a5086284088d334688e11922545096e0228f21dc4489d14625c6a88316a6691e043334334931c22744b8a114e254728d51b25796619a2e4648d516612e4d8ad12a23c2e4649ca2446e8a90dd1922a43e8911c2364af0d1192374b70c916e122688d51c2374a72ece9)))))))))))))),
(br 116
(br 118
(k 8 24 0x569a61b42a8699222742445c88917e2043e8a71c23545698e24c4b8a30a51962e44e8b316e29c34c990b9284d90930bb364508bf0a130ca90c71a6364af0d91a6126638638a71125796a0ab34cc517a091364d10a918a27c5389d19e2941566c8cf1ba2c4870a715e3f86e8bd19e34c5c92e0a73645e936344c10930b52bcc90990f621c478c716e0f6284b31a62d43e84c8950fa1b45a8bf2ec388c10b3244688398d307b2bc264bb1fc1825793e0b73649b07d0b61a43b8711522446a8b51725183d8a50bb31c9308f11216c3b8b91223445287f1264b85b89b2f4cd)
(br 110
(k 8 23 0x5e8b114a214468a111e17a498ab15a10a628428db2442943f8971aa4a8314790c519c810b516e3549d1727585f8c52a42ac36c971ae1d44385598a1ae4d89314212e3846914e2445c85397e608628af0b72f46789b07f28c4b84293a2b44a859982182538628cf2445a8628f63242cc8b1427285786286d0fe658970e62e4508ad0eb394314890f614a32c5792633c2dca90b325427ca316a6684a8a715614e5e85e9ae11665835946274368b10bd2644389b15224c608b916a2b430c97142334d9)
(br 112
(k 6 18 0x176274688e30af31438c5d94a1ec1c6339266688b0bf176354458db28c588548d11b6698b313e2e439c11c8512e1c45a89f1662e4528d312a6084f8b51362ec6487b1722cca7)
(br 102
(k 8 21 0x1ca18c468bf0e50c62ecbd09317a2645a861134488279960c62fcd51c617633c6a8950a915a4d87291a32c718ee06f0bf1564c8ee0ee658d51c65283b83b9522ec24cbd0e518c7191e0ee2f41fc6999e17e6a8af0d132c478e327c3445e8bf11e17e7285f9aa38c890e515e16a5d860946132559921ca284284d11961dc4786f0e32bc1dccf16e5983ac610b71142dc6f0ab2a42f4d10c91f46a86a8c92b41f45495e0ee4c85e8b91521f45d89b1d616e5588f15e39c5099638c6993a0de11a658ab13e19623c5996e0e323c7d15a1522cc2a4612845a8bf31c2ac4f83c8c124c2041709a1260ec870c7254448498349962fc4496e1c632c5a8911262744493215a254658b729423c598b51465782b9726282ac3999613e2d4b31362645e8d511a39c2dc598ad23c234c709b24cd9)
(br 82
(k 8 21 0xb10ee4599e35c1e4bf0933246a9d61d62fc6b95227433c5f8d51922d4bb0eb314658b715627c30c4b8bb17a1724f8ab0d70fe1f4bf0e319235c5d8c30fa3ac5f94e1c66298217e17e68895050982678b11961ec5585f8b923c2fc659521ce2c4d518a6984f8bf13a2ac54828ccf1863245c8eb2145a88f17a1221165486d1762d4cb3941dc728ad11e2ac2acc51ce0ee0fa3f8b111e2ecb718216e394bd0c51a62dc728b51b6284498e729c14e5a8e515639c870d11823ac458b916224c4a8a335c2e434cb71ae2d4478bb32cd9)
(br 95
(k 6 14 0x2bc678c10cf1c631c598c31b6568468db18e2c45589b2a42ec609ce1ce688304c71a22a45b89b11e28c578d331418e5784889711e264d33541e45797a1c623c4b8a1152156658cf18e1b46a8b91662c4e5)
(br 94
(k 7 19 0x2bce51922e44a88106794e13a4d8a115a25427ccb0a73545a8d1192314eb0e530c33c6b83b0e212e7386b92a274758a907d20429c9316212e4f8db07d0e225c5495e394c10eb13e23c738a91862dc6095616e22c6d8bb162182354c30d71d62b46f0b72ac3544f8b723cd9)
(br 86
(k 8 19 0x9308911cd50af1562ec2986a8d6408268af0cf24c6b8d138c204498bb12e2743a8d51c6478478932c41346a8c51623b8408d9176394678b12cc14224c738762d49b0739161a639ccf1a21627285d8ee3642ec679661ca2ec598de1ca204c50c51ca718be1361866a8e31a216a344d70b51ae23cc725425c4687b11e24c458ab1ca5c85489b18a6d834caf0da314688e30e7304458770bb31c4984c9b2394354b51b6538468468c331c4e89b1321367587598a344c9)
(br 78
(k 7 21 0x12a2d4c90b532c558250ab36c2acc50b527c4c8eb0a13042acd90d925c698d10871362445c8eb0d9192314ab0d925c509ca0b31ca2eca107716e758af0af25c6999e18a2d4578e317233c688d306b3044c89b39c2bc558c70de15e5a88112e27c6d84a9661ca4d8871ce34cd50eb09b3642d4c71322ac6a88919e1726088b19234cd7)
(br 62
(k 7 17 0x1365a8cb1b63644c85c89f1b61722c4c70ca2047186c91e6b85798218264827cb1132204718d90d332c6498a1ae688548b11962dc608c933c2146c85898e29c22c9f11e234688638eb24c3aca119e38cd50c914e24c5b877136284304cf1320e2548659a21c64f8d90bb18e6a864972728628a11a2204698589c62d46b8cb13226c5d8a71aa324e7)
(br 79
(k 6 14 0xa30e73046382846190a264468609a22e4d70d72c42e41726b8b13042cceb16e30c6386892e5a84686c90229c738b50cb24c518b70a32e4c51c60cf2cc5088f1560ea538e314672858891142264628b919e39cd5)
(br 71
(k 6 13 0x738b119222cc70d935c39cd10ab18e3ac3acc93142ec658c71a23644d8eb39434c324c712e2c45d8e52e4192508b1186154458971ae39ccf0e51a62a46b88b162224508499b225c4882d8330de34c4b8cf31cd5)
(k 8 23 0x2cc6b8d51964a8e518a1a439c910c51e4314990c70d73046c8b31aa5a839cc51aa36c6c8e51a6428c906f12a264758e70c716a5083395216a6985b9721ae6d86d8991424485d8c724424cc10d51ce4084a881152628699621a61b25a87f1a22c4628c117c618458e51a230cc91b42d43245a9ca2ac408b91b60f222ceb0a710a698538b918a3946a8e71026c87586a98e518598b50c329c6d8209aa1aa6986586396a5b86a9561b2498558d339c5f0e7172284688e31ae5485c8e518a608608608822ac698d50eb314718910d730c18e4896a1561bce51923f91a12a2cc658a11ae324234558eb12e284589ca1626985d8e30eb2cc508c71ae2a4589aa0c72544496e1c631c6482a99618e6b8d50489aa36ca71461ae6996a36416c324910a739c498ab1522c45b8539a60ca11a558a91a66598a5787284d9d634c548509621ca3a8469861726b8639ce0b934c4c8e5354394c90e525ccf)))))))))))))
(br 118
(br 108
(k 8 26 0xad18e17e32cb91ba14632ccf13a1721966793e16a3849506593e13e4d89712a6986585f99e2b44a8d11c24c8e70973241e46792612a1d42e89b1a22e4678c717e23c5e8c90993044b8e7126558568e119e25c5f89d0bf2ac5c89f1ce598558d318e39cb10a51261944a8d11ba39c558c12ec1a4708e717626c4894e1362e421c4a89d132558c937c34c438e11721822e46999e1826e8608dd3242e45f93e1be558d11ce458568c91ce26c2fc870bf354588a50da254688911562e42ccc10cf176478e114e37ca106093627c5489d1962ec324489561565288f0c92c42fc4d873344518e72dc16e4d8711022e419cb30b328410c910b32742dcd11c22eccd)
(br 112
(k 6 17 0xb916e2b44a84c942294559ca05c946728ad274394b5102146374478b90e21f427ccb0b72f45689d0bd39432ca50b92d45889b304186478991422345a8911522545287310227425ca30af304cd)
(br 110
(k 6 18 0xa30a317a698ab13634415a6994210e354488bd11a164508a910217a568569663445585799226cc10bd1a2498b1)
(br 104
(k 6 16 0x334448e328c6a85393a2944588f15a10628429ce717218a2ecab19618a3349f0b92342bc7d136294569821262e4354bf18629c668a91ae2b4c707914a35c6685095e31447857972728c9)
(br 100
(k 7 29 0xb7304508d50b738c4a8b51be1e4728990da09b25c5e83d8e7284328470a123c2847710e3946289912a27c588b50a129cd30e722c6b8b905c942244739861be25c458d327437c7197e14222c4095e0b5304728d516e2fcab04e8a915e2fc5b9be12e37ccd0b12d422cab1361be3c92615e13e608609a622c34cad1ca598498d31ca25c3e8c315638c5f8b30df3144d8b512a33cbb)
(br 96
(k 8 21 0x136658a90cb2342d8ad0d21565e84d82cc912ac2a4cf28410e33ca1264518a70871463146583597a36c558438820564c8558db2242b4c70872c41945e93e0c52848d0cf29cd306990e07a6584b05214428c7185f087144ad08f1cc3687918a1565083c93e2dc538d539c1b62ac678c732c5e8711122843549b0e727c6f85e94e5a8718cb0b33546f8e70f618a4f85598e224af07915e36c2ac4493e28c1e45192e09128c5694e394b9036c8716e31440856056308b90af114368a513e1e42849b1ca15e468738af28ccd)
(br 92
(k 6 17 0x6f8cd16a2843988b12626c628db0b509f16a6f8bf1326585086691a39c6b96639415e31cd70d519a5f8b50cd36c548910f626c5e8e728c244718811421ec3c88b14a4b82bc658a537c6d8c509325c5e8d711a558cf)
(br 88
(k 7 22 0x34c3f99622c4889d16a29c5e88f0d32b42d4528950e32844789917a29c629be1a66b86f8f614a38ccd15209d2ec6f96e1ae34c5a8a70da314719461966a86984e88b1a6658a31522dc6f89109d3346a98e16a2a4204559be1963f8a30d723c638d52242ac528a312226ce5)
(k 8 21 0x2bc186729562ec7389f19e11a294368950f22ac294234b319e6286790223c728cd09110218a6588f15a3945a8a319a5e9a612a29413a5199a22437cad36c2ac6d8e718a2bc478931866a836c810cf2442b49b0fa21c4a88f0f61be5e85e9562342d4a513e25c6a8c538c37c13e658bd1461b45a8e311e29cd316e16a728af0659a637cab069946668d526432c2d439861122314718db196568af1ae2746a84b8d309b2d46289914e2bc5587d09118a6a85e9666f8628db0b5354cd0bf16a2bc558579322f44889d39437c34c6f8e317e568db12a39c5383d9862bc558c519a5d94214637c6d8e30df2cc34ccf1ae0618f61c64895a6388f16e2bc2dc34cad0ad30c7183d9be5e8668d31c624cc50df0b33344a86f9c626cd50c51a6274638af2ec2f4498a318a2844d8bf394a9)))))))))
(br 114
(br 108
(k 7 19 0x708b30c92fc738d11c61c66287d1b615630ccf304458628468650de618e31922fc3749f07118236cbd0b92c4738648d71ce30ccf1a25185c8c51ce33cad0c51ae344598e719e1ce6493218a1367185f97a1fc2fc930e723c2f4a716211e688cf0bd21c4c96e0b51f4508e114a2744385c9b623c4c87712a2b47188d19e324d50c906530c4d87d1822d436c8d13235c1c46d94e09d2ac890ab25421ca506f2b4324c50a5344cb)
(br 106
(k 8 22 0x589b63447582bcd11963485586916e24833c6890629ca10c1196284758d11f42ec658bf2541a41a46f16208c5a8a7086568bd13e1422fc1a45b8d7384568488bf16a658bb0bb1c221c6b9620df2d4d10419a25785f92e3ac930df0a72ec708d119e2bc668eb2642f4608b70db2d42546d8761562f45b8991223e85093a13a5689f38c304384b11b6274638d11961c25383194a1a2438609322b4668e304b9ae2fcbd0659262fc6b8a51325a8cf1d6448688d713633c38819ccb2d41d4579422f432c679121ae4586b93e1a238c7095a3aca90d11763ac6586394238c6685a9562544785393e1be5f9921262d41fca115e35c688559c61dc3245a8ad14a2acbb0bf0fe38c528b5224244558e10df1bc688a525c6d820cdf11e304528bf1b624c9f04b8c12fc5d8a926c16227c9319a36cb70e12f4b9)
(br 104
(k 8 23 0x7f23421c3e92616626c5d8931a4458cf0b719e5a85988316a22c2a4cf1d4448af0ad35c2346b89328432ccd0a713616e678c711e2b4598cd1ae5882ec8f13a2cce10579c239c3a89316a1f46b8b32e42dc738cf18a1ce508bb0b732c3e8cd0cd2bc6b86f85c97639ce12642dc738b319e3846b93e166304518b50cd1426594a14613a658790fa22c24c609ae31413a2344c9662946288b19e418e10931d42dc4f972618eb0c705f33c6f89d19613a3d86392a186358dd1663acc9)
(br 101
(k 8 25 0x718a505994a12a558ad1c62f46d8cf1ae19e4986d93617a38c8f2a45d83f88914a18621c610fa29c6f8bb0ab26cc10650618ab2a4891c62944d8bb0ab1862944d9824686787710e1867389b1462b4638bd19a1c4368a711e2ec9d0a9015952558891762f45398a0ea1526788d14e2f4528890e2274578db2d42ac2f4e318e2744588916a2fc5783049b17e2bccf12a16a38ca52842544789d0da21c5389b1765b8358ad0a92ac29cc71122fc508e317a1ce2dc5e9362bc36c558b72d41a4508e32941665b8e325437c5a89b30411c4688b14a19c5387717e2bc5b8c130c2a46198a33c911d619e0fe33c629ce1f433ca511e224538db0de26c36cd70c33342cc7388f23435cbd0cf2bc758628469165d8528eb1ae36ca10eb38c5b932142264478499121326188b0c32cc21c294e71424686798a14a10e6193a16a5584786f2541c6498608b339c2a4ab12a314679223acc9)
(br 91
(k 7 21 0x7b15630c5c8dd1c62ec4e8c719e3ac9308d29c5486e8bf15236c17e608a90ea3146d9c21b6678598bb18a30c6d91a1762ac6e8a7146718eb2142e426ce11662346e8a739c19a708df15228c6e8b917e314678e32c437c618db18a3ac678871525a8558c71c63845a86198a2ec5489319e3acad0bb16223c7087098a3acaf0bf18237c6686292e1c66e8c70db2e4bd)
(br 86
(k 7 18 0x2cc608c714e1c66b85499e19e4986b96a19a458a117219e374bb0e33142f4638cf182314a30a51ae0fa468b51c61ce6295618214a6785398e274264d718a18e35cb91566182cc5d8df17a248db182254458cd0cd0e6538a118a708eb)
(k 8 23 0xe31d636c598a91721664f85392e1b66787198a14e5283897619238c548b31d635c8d0d71ce244418c91c63ac5489f1664c8628bf0fa324598eb2ac17a6b8539c61664a84f9722ac468eb19e618628509ba2f47193613e3144a8a50bf2ac5c8831d630c598d73842845f8e71ae1ce15c438db1ba5e85e8e71b63ac9f09333cb53044e85c8e314a2f4498a71ae16a508428a717a5888713a3746d85c98a1062e4348db1ce35c2a4bf0b92541724c98a0d622c3d8bb2f4c30db33c374528459c225c4e87b10633c499926f8588bd0db0dd2c4579423143e89f0bd30c33ca90a92fc2f46387f152314e30c518639c5f83f9ba25c36c9f0b11b627c619ae5c86f8dd12e234548a11ce33c4a86f97e38c33cc509512e264298c52ec39ca708b30cc90c91ae23c588dd0dd29c5f85c8fa17e7185e9361726298209d172648db18a30c39cc113e18a579c23aca3)))))))
(br 112
(br 102
(k 8 23 0x2f419e5690a2d4378a312a16e438a11aa38c6586589b1462d4c511a16e32cdd09518a1b66e8a516a2345e8a11c632c9303296e162364ad17a24c659be08937cd10ad1962ec628d10872a45585a8811742385191a18a608bd1c6364af0c307732c5d85d95a1ec588dd1c647826cb713a1dc21c4d8291423746299e23c4a8eb18637c6a8bd1c6344970c30891d62948509d32c2c86315e1126c86a9422c43d86c8b715e3ac6199e1be32c6787724c5d8678a50f22c43e8871b2628679ba38ca70c50bb186234891d63046a85699e1b4548d115638cbf)
(br 108
(k 7 20 0xd51c628c5c89d0ee26c12a518a110613a5c9ae19e5986b89f2945586b90e16635c9704a972324589be39c2cc4e8c312a2ec7394e1be166678ab11e29c738c12b42b41649f0a329c548ab1ce5a827cd50b337c5d8c30df29c648488fa36c354b52f409e518830462cc508d504325c3289110a13e538790d52f46d8e70a72b4c5)
(br 96
(k 7 20 0x17e15c6599e0c61ecb70bf1c673822c3698a354678a914a234930d70a338c5d91e18a11a7196a18a35c738b52742742fc931d62ac678c309132c6985286d26c9f0d73742c4678e30c539c4a8dd152568479661ce2dc6e8b510a354bd0bb1522fc678679ae30c33cad0e223c28c5889f2d42e4678ad38c6e85697a1765995e18a2f45189f12a2a42ecaf18635c1864e88f38c2f4d30e31525f8094af0bf24ccf0dd17a30c559664b8df)
(br 98
(k 5 12 0xbb0972b46a83e94622c354b30b7254418c93ac4f8bf)
(br 93
(k 5 13 0x1162e4658a314a6f8d70b719e698658b72f42dc6788d14a2ac5f8b31466485e8eb30c37c6b8b51a6688dd)
(br 90
(k 6 13 0x3ac36cd317a30c36c990dd1b65b8688e335436cc912e1b66b86a88117234c718b312e3ac6e94e0d5172344df1a64e86a8719a63ac6e8e70eb30c354a515635cb1)
(k 8 26 0x1aa29c5187b1660b44088319624c6d89f08710a354d11ae172648cf22c2dc244bd16616e2fc970952e46889919c2f4558b11462dc254b90bf1b633c688a119635c850bd2cc7907505f2ac5689b0db2cc518569222c42ccd51ae4e9be234214528a11a22cc374428b72b42145097e17e6a8509861be1124b84913636c5889f2f42dc2b4b314e659a614a1422f47910a2e44b85e8e32545f8ad19228c15a5e8cf1422346e8932c42f42e4649be2b46a88d19e458598b91a6324618cf274eb0d317e33c498b90cb3ac4382547914a24c5e8b115a17a13e658d11722549d0772142145e90e6f83c8089a617a4b8b1126204518c92dc34c688b31961d65b84a9726a84e9ce35ca90689be2445f8698cf06d99e6f8eb2b438cb70d119e2b47597227c2b4658d112238c468569a635ca90ad126244688c31b62dc4f97a1d60d62b4d33741522c4df39caf)))))))
(br 110
(br 117
(k 7 24 0x32ca109514e1a6528bf1aa2886c88918e2548d0d91362fc468c60a31445a88d1aa5883449309f09f29c9d0d531c6d8a51b213e2d46a96210628c348d31b24a85a8d114a508ea066996054578d316a4e85d18e254608d11522844d8bf1b614e588a52cc2dc6a8951622a46386696626c4198a162354294a70a1344344609b62a45b8d9264364478df1822dc4e8930f6314ab0c70a7344304b50cb1824585392e14e378931521466c859962314bd)
(br 108
(k 7 18 0xab19230c4484197221c294c537c4784e8c519218a528cf1862fc588478831e4458c732c5a8738a515212e35cc917e1be5c8950bf23c39ca116a33c438c728c1c6518cb1a621c648b51ce4c8558e71be136538c719634cad0df162314469821821c65188b17229cbd)
(k 8 24 0xce1ce6d8431922cc344428d518a2f4568a134c2dc790d328c28c8b0e32241662dc5e8ad34c6892e1862dc4c8cf1922ac628e314a4e8b914e13e38c698cf18e224628b709f1465c8518cb18a33cc903f9562dc478910e22244c8b9344df0698b31722f4569c639c33c628c91ae39c4a9be22ca90d5152324678bd13a36c3f86f1861944c89318a29c7384898e14232c558890f633c538b718a24cdf0cf18e4595e0ea33c3f89f1522cc4e88718a3445389718e14a34433ccb1423542bc9915221cdf17a1be7396a0c305790e658c50c52cc2d465956166538659462a45683a8af1422b4c91aa6f8bf1ae2345e96207f13a17e688b105d0c232c638a116a4a8b939c31c6d8d71a6264a911a26c628df3041426f86596634c378971b63445c8a9182264648a313a23431c6885890630ce70df1a2448e30e719635c6288910e2fc428cf14a36c6f8e324ccd)))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 5 15 0x13e1ae5b86b9622d4254d138c5584c94230c5e88b17233c568db)
(br 96
(k 5 16 0xfa648b508d16a4d88f38c5d8cb1ae33c6188913e2e4558df)
(br 78
(k 7 24 0xb33ac14e759962ac378a909e21cb712e2545086588735430cc90eb33c58824cb735c3acd11b62f4518628cb1b62ac5685693618a508bd08913e6b8599aa3441e4589726f827cd71aa1d6628a111a344e30bd1862cc6a8b91b62c4658cf1ae344b5)
(k 8 22 0x17e38c6a8c50bf2343e8a50b70b711e1fcc513e354659d61c62fca107594a284a70eb33c2f432c5f9be5c85f85d9aa29c3548d0d5294428c730c2dc344a50eb16e628629261be508b918633cd70891422e45688712a2644d8bd1b63442245c89917e35c6285f95a2f4508c337c3548d1c6668ce2445885f8cb1b63443accf1ae21c488528c50512f435c810d70e644899051244588499422b44d8d10cf1aa439be3348b0ad16e1c6528cd12a16e5e8d117631c618cb1720ab2f422cb90d71567185298a26c31c5b8ad1722c4d10ab16230c5388732cdf05b99614a2344798a38c6b8569621c64f8659322545f85697a344eb0eb0c33345f8b911a2544b8c518e6d8418eb33c7905b8a70c737c2b46103b9d632c9918a1322e85391a16e2b49705b9be1d44a89911a498f22842fc25cdf19a4587594633cc902945f96e21c4f8b919e30c658db1e4b5)))))
(br 106
(br 117
(k 8 24 0x449ae1926285b9663445e897047882568408d11521cc599761a235c648c515a13e548338499824485792216e698ba1ae13e498ad284102628a90bb2cc5a89309f2f42ccd11ac2b4358d70fa2ec688df17a126578649662142f4598d727c1a6568bb1be35c4d0d716e3786609d2ec6494a12232c3249d18e2f45090618e35c598831a24584f8bb29c15a358bb2642cc688b713e14e4986f06f3242747b12e0e6488378b32a45686091634c196598931a2304890b31a635c2b8c9314950470e6174378cb12a12c508890f62b42a4930a908b1f4508df12a4f84f96a588638d310a25c3d89914e0d65d9861662c45389513213a5d8bd12e22429c608562b4cd)
(k 8 25 0x1fc4886f19e2ec478550599a62e4af0af2d43143a8c314e294418bb1b63445a92e2745089317a1422bc4a89309a15e3a86d9661665e8cf18a274c138c4f88b19a35c588498b50932fc718d30db30c648a90ea0d32fc718d116a4285f8d313a5884f8a913a294c504d8c30ca2d4852cc1622ec66865122344648b5152429721b630c7186295213a2a4c91722cca105a9c630c598a71620ce254b91761662fc489a65e85586b0b12ec548751c6274598c30c91dc498618ab2842e4c50a11c62c49f0b31a22e47196a1766795e6f8ad0a90df1525d8b90a92444e88d0db1722a42e4bd16623c678a734c648930930931cc4e84c8a92ec314b917a34c3089f1926082ecc11b40a92ec6d88a1224d86513a1723045f0c120434cc914234434ccf1ae2346590a0fe2945095a1322c45c8a11822ec6488d334e7))
(br 104
(br 115
(k 7 22 0x1626586596a2e432ca914e21c34ca50cb0f646865926214478991222f4114698488be294368b512631c5996e22c508228cf14e0db3ac7912631ca30790be1d4588a90d332c4a8c71664e8418a306b27c2fcab0d71e45e84a8bf12218c5588b0f23a85297207f27ca90c72741d45b83507514e22c471562d44886b0c64983a8930931fc4f8bd13a4c98214e3ac5886b10a2ac4d8db10e2cc4c8bd192234c5)
(k 8 22 0x27435caf12a2641d4618550fa26c5287b11e1a44c86394216e5c982234558294b718e35c27cc50fe23cd338c6688b1520f61ae6486698e0e62bcb70b51ae1222c44e93e718bf0db18e3285891e06215a5885a9761945f86599a0512d4328fe0ea5b85f98e55836c518da4c84c8b1156244548b72e42ac2acd716e2c41161e4488b72acbf1921f42bc3e9721724784a8b506e31c339961c64e84e9b64484a8558ce35c324a718a23c438a116a2442e4bf0b92642fc38cab24c2247199a5e82bc4708921c2646f0e62a43488f17222c5589b33cdf08b0bd2bc2f46485f1c64a86f0fe12a4f8a90c533c19cbf14a09f2f4cd0c519e2047185c8cd1662fc4997a11e4685f94a5382bcc5284324254339be2ccc705e98237c448830c12145585b18a0c4368a11362a44584e89f24c568c72d4eb))
(br 102
(k 8 23 0x15e548cf0bd274508d30bd2ec32cc509318a4085785108133cb104e99619c3c922162538678a71022342d8a10a71ac588853242745e8cf1622ec6297209920c658a71ae1a624c4a91e1741e4bd304e71b62fc52889018e6293632c738f2196618448c319c2c46588f34c24c6797a1525f8678b12642f4a70c51122ac5197235c162698c30d636cc905b9b6152528971723142accb1861865e8bf1ae599be1ce2e46288513e23c126628cf17627c6d96e14e2ec6288f14227c5e87d1541e4cb0792c414a6789f14226426cbd1b61963e88f3046185b8d719630c5d8db2b4324608cb11e29c618bb085186629661b619e36c9b13e32c3e89917a2843789514a12a1e4a70b712a6288f0c1196598599864e8538b715630c5988911e2b45d97e758e3)
(br 100
(br 115
(k 7 19 0x678699961461b4ad1321a6428539162c4498498569b67586784687515222c5f8e31d636cad10a0e2588911266384b8c71d65b84986999e36c5c8bf14e2444f84f9462c45b95e15e36c6785796215a4586792e5a815228c8f17e2b43c9c60ea5386392a2645789f16a18631c23cad16e2bcb13043acc5)
(k 8 22 0x638428a134c13a33cc712e1b420cb514e17a5283e95a16e4a85b97e2ecc10a3314e313208f2946b86293a13a618a10e217a2743b8a918606d314618af27ccb09f18a1c44892e12e6d8658499425386588f0d22746299e19e25c508a70a936c9b0d718626c224db19e29c810c512e1ec328a719e5b86d86d98a0ee36ccf1361b65295a0f625c5389907730c3187115a1125e8cf0450f24f8199062845b97212e0f2528b92fc28c618931b62fc4d8b719e639be09f32c2c45a9ae2ec35cdb0af18e35cb906d9be3046994a17e35c8f0c715e1ecad0db1ae4c8638bf1825582bc5e95a2ec4a8b90c735c698e325c2746f84e9520ee5686b0ea2245d8c72dc35c5788d1a638c18cb71221be5e8bb0d72ac4a8a9314eb0d71b629c5c8a115a33cb3))
(br 98
(k 8 24 0x14a608a31761dc3e85d8d332c30c9d0c314a4b84390a18225c588a324c18e4d88514230cb50c10c1274b938c38c4e8d710225cbd15e2441e422c359321744389f0c323c4a8a31422ec21c5a8d3142658599b626c2846594a1b65f8529ae2dc35c6185197224430c990792042fc4c9262dc1e4b30cb21c34cbb2f42845c8599a62fc528b718e2d4b137c5382b46d8549962c4c712e2ec3a89917207905713a6d89f2cc5f8598a92b45e82696229422cbb14213a5c9be29c1be438930b92ec24c8b14217e5589714e6082ecb9162579ce10217c6788f1c62ec5c831ce719e4184092229c2346b8771222ec698df28c38cb30d718e2e4538679461ce4d8b315224c7196217630c698cf13a1ae6f8679821a65384b87728c5994a18237c5892a0a533c5589d18e39c28c638b112a6f8719761be598a72f428c6f89511a25c2348511e244538b319e31c528af2dceb)
(br 96
(k 8 20 0x34c5d86997a17e638174c32c4498538a91760d327c5393a14e2ec7d0a931c5a9967382ece72e44d8cf0a70fe26c24cb70830be1864e8c709a18e2e86597e7386391a1b617c4e92a16e32c4088d1361ce5f91e04a85d30c398b91467395e12e678b30218cf2845d88512a2dc578e71665e8738cf1262c4598b90a732c6d8952b418c638db0a116e6189b0db2e436c950db2cc33c538c712e4e86d95a5a9c615a08f2c4e717a17e6784589513a2cc4c8b11a62b4d70b919630c558db15a38c7396a19e13e658d31c6254254931662f46194e18636c718af1ce24c5996e758df)
(br 117
(k 8 24 0xaf32c4e8890c31962ec638a713e6f8254cb35c35c8d0a12942346f9461ae31c698bf2b422c518a71262b46d8e30c72545984093e2442fc6b89f1b62cc6589519c19e458a32c40d6618cf274b50e709630c5f8890f62d45289b1561ce6d8e318e33c6b8931422dc488d315a54837c568d31e4638bb16a1ce4d84f9c629c6d87192a28c36c5389f19e20c5088919616e518b515625c569ae14e14e718e719e23c6f88b26437c6d8ad0df2ec718d31465286b837cc732c618e71b628c37c9f19e26c39c8f0c3196459625c833ccb16234c638698cb18e2c4bf0c724c2e4af17614e2e4db05a94636c658bf18e2946f94209332c5c8e317e39c950df12a34c5f92e2cc37cab0c717e38c658971be34cad0950d62fc718a312e34c1c4c715e1a4738ab27cbd)
(br 115
(k 7 19 0x658cf0ea23436c718cb136264568cf14a6986791e24c34c6d8a31722dc36ca50d316e2b4e304585f2ec6d8b713233ccb0db06b34c7184998e2e49b0c71be36c5c89713a3f8d72d432c6d8d719e234418a91161526396212e2ec2489113a1ec388ab14e2c4478ad16e162264284d317e6f89f08305530c2b4e30c336c33cd313e2dcc70bf1a61b6568df16235ca90cf1a636c588e32d4bd)
(k 8 26 0x6f8af17e2344d85584a8a517e718b711627c4b8b30c31325785f8e32e42ac618972745387d11a26cbd05e88512e2a4bf15e30cad0cb2ec05285f32c558af2f45f9be1b4468ad14e25c5b8bb13e5a826c5688d1562d45397a32c2f4bf31c2ec5e89f11a2a4568c318e2d4d30598e3172234638d317626c4f8a12f45f99e0e309d30c4d8cb0e32ac578d313e2e4bd16e1f43a82ece314e31c6592a2341be7194a2d4368cf06f97634c368cf11e26c4b8c71462745a95a6b8568658af15a274e314a0af38c638810ca2843489f1525f8b70cb2cc14e2dc61972698d713633cb1063972172568a51522c4458971a6234db))))))))))))))),
(br 117
(br 115
(k 8 26 0x568cb1aa35c518cd22c368930f62ac334b5091344274568a50f62ac6890e1a2648558ee182324bf0d30ad324688b11ae284559b607d19e1aca315a09b1fcb90712ac1d49713a2c41be5c94e324bd06a9622844e8ab16e3344c87915a1ec5a85899e2f46d8579721622e4698db25c1ccbf0b1324950cb0b73346b8d518212633c890cf2bc5f8c90c13445185c8b136c114870db284304319561a26993e0b919c3e89908629c2349d0fe2dc33c9b0b124c354af1862fcbb0df08135c6789d0a52ec2c8498d214a618b508f324538b917a6285f8991aa2ec1e4cb1a62bc5184883697a2c44788d16a2486486714635c5f91627c34c6d9421964e86d9862dcb304389b0e2648c31be24c558b30b32dc3447b09312a658bd17e638a9)
(br 107
(k 8 24 0x1922e4718cd12a2942bc5898a3544c862837962508539361325d8658c52b41bc5686314226c539122fc1b45f87d19a1dc6f8d318a26c5690e1761361b4d914232c458d30cd29c5f8b31aa5b822c4a8a12dc5a88918a2ec5c8ad1a64e8568cb10622c528b70de3a4488628cd29c38c9b05d31c274b30c51926f8568c51c62544186f1d231c698971dc9306996238c304a713a36434cbf0b714e2b4468c12e4364b527c324668448a31063244e8d3314324509c626c4c86297219a5985093e19a538b52ac7684a8469621b25a85591e21c3c8bb19a1b24e8c50b924c3644991215e528ed33c2942dc0ac8d3044089b1da2746689319225cdb)
(br 99
(k 8 24 0x19210e338e30bf34c21c630632e4bd0bd1724d826c5495a6d86f89933c4086f0d51be344408891321bc678e115255826c670d22ac538cf244618e916627c4782b5cf1ba15a3885d0ad14c4a87b0de29c4c8ab1621922c4d50ad36c09517c3d3a43a4569222e46795e1b633c548d31622e41d45a9d238c5e8dd1da4986485a9c6384528b3132354548ed2dc24c418b31863842c4699d21d2384770e92d4354d117e1be718a928437c44837c539624a8e11da37427cd516e39e184488b92b43846a8b91d229c4985525c22c4196a2a4cb)
(br 105
(k 7 18 0x87304628671921ec5287117e0af2f46784b8cf1a221c6498a1a2538ed0dd2fc3749f28c28417e5299e748678751da478cb0a51c629c498c92dc2bc5e9aa0bd1fc4b8579a22c45f89f13223c548ed16e568498af14e09735424cb108729cc50a72fc4f8b91c62dc6d8a91923b495)
(br 106
(k 8 21 0x10e23c4b8ed0a12dc6f8628952ac2845b8c51223b47713e0c31420c2528b52cc568a912a264d905b8811066c93615225cbd0bd142588364790352f4558338621fc6e89f16e37c4e9760bd2ec2f4991d20bc408c31da23c5488912227c5b94e1620d906c3b8b30e91ecc51361b23a48b0c9136364b70831923a49115611a538ed079166324d10ab0bb294508c130c2b474879264af0ad0d61f4338af1661da4f8bb11a1a46684e94e1ba29cb10b732427c1f4bb24429c708b72542ccb50ed1625085997a2a4cb)
(br 98
(k 8 24 0x15e708d11c62d4668dd12a2cc678a707086f2bc3288d112284318ab11e3342f4d11c63b42245e8b11a2678708b130ca31921663746186e95e32468857946166669d21c23744386e8d124c718ab0e92cc38c6791e608294e31c2324678dd1a24b8224e10be30c2746916a25c5685699223c3d87099e1b218c3b89338c6e8668dd1c233c1dc9329c224b31da5b8204930e91922b4a51622844a8ed0a30b322c4e88712a5e86489314630c5992e1762cc6e8e91da30c8319e6f8a9)
(br 82
(k 7 24 0x2f4599ba20c4e88f08334417a748db2fc6c85f99217e608b50bd12a1ec6489b18223c6d99a1b2344618a31d24b8e10bf38c5c8649be16636c4e8bf19a304b70db17e2645e8c11c619a5b8e11be5385f8dd19a1b6254c90dd30c30c9d1725d824c9b15e28c688a10db126478228932f4284bf33c768a9)
(br 74
(k 7 24 0x1c25e8c11b217e6689f1921965b8970bd3a42fcaf1720e12fce309911a2243f8539822045b8509c227c558af1b217a5c865962162234329d21c22348308d16e5d99e1c636c5d8b11c227c578d90b73342dc9908b2347495a0cf1626587197a2344f8719822b45c8e11b232433cab1d236cb50468e332c5c8e110217a2e4cf0e31624f8b715a3a42c4db37c1165e829c872c46c8db19a25c2643897e1624e8498d916a558df374548ed)
(br 91
(k 6 21 0x811261863242fce31d22e4d90cd0ca53832ccd2ec518328cd36c38c4e8da1923a86684e972678709be06a194b302a9666e8a115219a608274d90ad24c438c914232c748a91b65a8ed)
(br 83
(k 7 22 0xb11b22444f8e109f32c374df0ea1ba6d8329860ea5f8e30bd3444784b8650fa1d45899e19e1964f8d91c61dc154b31a2668608752047685c8bb1b21d21d46d8830ca5e85c98619e4886199a38c3a45188f186688ed23419e374cb1da3449d0cf126364224cb1720ce668e3156384748ed1b65a8a9)
(k 8 24 0x2f4364dd1421424e85d8af13a2c46d9be1be4786f8a127c17a5f8db1ba27ccd0688df1c2568c938c3242ecad17a17a5f86c87f1866e8d11da4b8568c909e1bc37cbd0fa334344dd1022347689f0971fc24c8f0861261ba2fcbd13e17a334db0dd384718a11323b4770b31b637cc10cd1da25cc303f8bb2b46c8b10df2344482b9ba2847695e3285f8569a219a748689b623425cc90df38c344518e915c25c5f89f1ba284e10a62e44c85e8cd0451be3844d97e17a2fc4d89f344384931c617a5c8c91823386e8e90dd37c6c8db19215a4785e99a1be6086d93238c771da3a84b8a108d12e3a8689be0df1d49d0669d237c468ca13e1d44e8748bb15438c8d19a2286d89d2fc7699e18627c6c8c917a1666583382c46727ccd0d91962f4688e11c65f8ed0b117e27c768b919a2accf1b65a8a9)))))))))))
(br 115
(br 111
(k 8 22 0xbd1763742ecc516e1765f8870b32b42fc2ecc536c36c6a88b162384810db176638629263a4354588db1d24d84884a97236c728ad0ad26c498e90b32044387294227cd30d514e6685c891142384638bb1b63a4a30b117a34c59881126264708db0e10ce638bf1d25585889717a2544787b15613a3c89b1462fc578d30ab2647485e8cd18a5084d976176498589b66184885892a25c4d89315629c5f85c94636c7087094a1724f8628db1c24485c9a6658a9)
(br 105
(k 8 27 0x196768224bb1825a87694a18228c558bb15e27c4588911a3b4e30428890fa1264a8813045589b14625c7688d15e538c319e07f1d44a89f1d226cc70a714227c6386092a26c658cf324234769660fa3b43688515611e26cb50fe24c2acc11223a44c8cd12a568a906d076204598b70b7254528a31525c85d8810ee2cc4483a8ab254608114bb264549aa0bb304324b71ae2cc4685b95a192182768ad19e2345991e1324d85989b354244a30ad16e33c508c922c17c5b8bb2ac1fc489722a4bd0b508f19a6087d0da31c648528b72bc32c7b11a2a43344688f2e42d4468c72ac2bc469661923346b88d2f4d10bb14e17c508429460be5b85193227c638a91266d8e5)
(br 99
(k 8 26 0x294b70b311a2b42189513e1fc224599621363445312e164cb09d16a2dc5687517a1644b89f102318498629566085d94214a2c4468659562f44d86597634832cd11425f8658ad16e6d822cad087244388438b5304598971362844f9c60b72c4408871561ec0ce6d95a16260860926618e10528ce1ca1589f0ad1ac688e116615a254468ae15a2dc9b0c124c38cbf08f36cc90608d63443e8a50cd26c33c6891e1a2598931da1da2f4e30572143447193a182344cb0bd36c26c5297e384a30b116a0d62eca11021ec4a89318a2cc234a312e13c55853186186678648c52b432c9f09323c1dc708ad11e3e84e8ad2fce907b09126c468ed14a344718950e31da608748e330c3a4649621365585b8d114a234608ed1863a4719461d23247197e0de2dcdb1c2578a9)
(br 109
(k 5 15 0xa7186518b719613a3d88f0cb2444a9ca1ca428a90e52bc6488b)
(br 89
(k 5 19 0x32c32cc917a33c568b10d12dc1cc4b88530c2c4ab3945f86e976354768d710222c508a9)
(br 84
(k 1 0 0x0)
(br 114
(k 7 24 0xa71562545c86310a1bc629823444e8a515e1827089b13209524c6e8cd17a1724d8a71565b8cf11a156568648e11a21824485f8ee274568ab19e518678dd2ec3045689514a26c5f8b719e618608970f62fc4989d12a26c5a8ad0ad264264b70c12ec30ca50c928ccb)
(br 96
(k 8 24 0x162538c316e0af23c3787710e2842c4c31967185883e8af38c5692e1c238c648539960ea2c49314235c348fe26438c4c8cb1d25f8578952242546587b2046a8579560ea5187089319a4f8518d50a3334588c915a27ced0bf1ae2946a87492a2645b87b1c637432ced18612a32c7d2ec21c2f8bb13e2fc5a8a10932bc38c7b0cb29c6a8748932ac6b98a0412ec28c4a96e1922c47692e1c247871932146668768619ba5586494e354bd0cd1d227c5f86315e102518248bf1d24984f99612224c328d71964c85f8cb2e4d1)
(k 7 22 0x2642f4e911233c718b90e32b4648ce1622ac509860c53a46b86899630c768e31e41563c83c99626c718ad07933c448c303c956284768c9172398628c317a2c45686b1ba27c5b10e218488891c62e4648a11aa538538ad1aa3a4718d727406f17c9d12630c448dd2ec19c4e8ed1762c4618dd1122b46a88f2dc12a748c31da2e46e8d714e3447195e668668d11da30c5f8ab06e29c5685c8c31ba354bd19e284648e328c45897)))))))))
(br 113
(br 107
(k 7 30 0x9137c1bcad1a2384588e90ee20c3a49b0df354438db12e23c4f84e88b0ee3844689913e2c44b8e52ac37c7298613a538729721be3a4728d91c25f86c8fe1a22745788f0a53645f8b12dc648234e91a2116344df0e930c3a4a70fe1be4d86c8ad23c6d8e131c628628e11d21b2648a71661c25b86c96226c6d8d528c3643144a97a2c44b8c30af2ac2dc9d14229c6d8b92ec0912c4648ab1765b8a3166264468c5136698cf)
(br 105
(k 7 18 0x16613e13e4399630437cb10c51622445792a1be2446a8dd2e437c6a8dd05d27c5896e10a2c46295614a314c7087162678688588a1314304950cb374708d528c2dcb50dd1b2314374ed1c22c4264768d912223c588711c24986593e1ba5b85a83b2e428ccf2fc37c628ed0be3745b8b10d52d44f8ab1c25d85385596e314518ed13e31c28ccf324728a9)
(br 99
(k 7 19 0x9f12220c5d88d1b61d220c26c9f0990461044d95a29c6d8499ca2d45d97236421c7289313228c678bb1d229c4f9421723946084c86513e394a513a2245185f1b22446d97e13a12e5b8b51ca36427cad0be1825285c8b511e3648d0de1162dc378e521c294a7324182648509d21ec7287290e1ca5e85e97636cc30cf17e2146d89f08f1ca7484687d16a568769961d22f45c8e22dc22c50912344518d92bc548e1)
(br 111
(k 7 18 0x3545b8bd04395e2f4548b712a5c89114a1a2214499ba2cc6c85b8e926c374344af16a2a4cf1761ba12a154b11da2945e8930552ac3b45592e33c5499610e1225b85e95e3b4748d90a72642544e8e90f62ac2f4e514e1945b97212232ca516a5f83748312a2fc4f8910910bf2f43389f1962dcb904b1ba1f45783b0ce5885e9423a417c229762a4c3)
(k 8 23 0x3745c8971b628c4c86d9361424f89314a1722ec508db2bc2f46492218a5f86e96615e26c528b718a2645f99610e1965f8b317616a5b89b09b192558b129c2fc5585b93e2ec5e8af07f17a4485e9321563e85e9362746d986728cf11612e17a3546895e19e538728d530c25c768e50e52949b0e51da5c86795a1766282f4e51aa33c6d8c52d430c728db1762cc5c96e1b63b417cd505a8fa4a86d91a2f46581dc7f11a7285c98a1864787695a41824cc516e29c5a8b915e5f84d8a716e17612e679da1426a8728972d4619920ea15e5a84797e2b46a85699e16e5282949310a4b9c26082f4dd192142538519c236c5986593e0d25d85287d2dc29c508e11a2374870dd18a21c5e8691662dc4f89d2fc2fc2fc518cb3745a8c92ac2d48f05e8bb1462ccb71563842f45688b3242ac7f0b529c4989f142374689366c8a9)))))
(br 111
(br 89
(k 8 20 0x2f4728679723146a8729762fc2bc498d917a3542f4bf38410a2f4d32445a86a94207b1366c8891426685d8528b70ce668e50a135434cc536c1366d8539c23643e8698ab334354b916e31c728c511a588a907b19a19a4985393e2c46d8c51563945a8cf1526583c8b90bd11a2ac911261964181592e0f24c8b515e0cb3349f0b93942c4bf0812b4354729b62a4c307713e234558bf112394668bd186264334d309f2445a8d51766b838881162284498d3099314418ad1526e8e9)
(br 110
(k 7 21 0x9b1d233c2b4d714a244628649720ad214c30c90e2578618af264344578811224186b8b71722bcab08116e102568a515e4984d96a1a22e42b4c723424c2acd914a3a45794e186344538a135427c4489b1b2344558b506b2e4538cd18a3544896209f3146c89d126294678508a529c12a4e9562d429cd118e658a9)
(br 106
(k 7 18 0x29cb918a2fc284c915e15e2845388d344364638c50c5284db0db2d4244bd0b917e35c0c8310922d4488bd2ec2c41ccb919a244708890892d46b83994215e2849910e26c768db2ac2bc3b4b51762745e8bf0b92ac679860772e43e8711b6234314991921325285790210e708429222242bc55936698a9)
(br 103
(k 7 19 0x931c4c9172364324579b62ac2e4990831b24a8294af1562ec3c8930f622ce10bb23c3845a8c915e2dc559a21923146c8d10593844793e3a43a422cbd30c2bc2bcd119a394698c31d24d85c86891a1f44a85c94a2d4668bd1d25383e83c97223c4388111624c6d8d90af3845585a8be658a9)
(br 99
(k 7 15 0x1b229c618ad19235c748648529b62c47497e1b23a45e8b11922245b9421ae36c7498a116324748a30de2fc5a8bb2e4324768e90c935c35c6b1422ac3b49b09d2fc28cc525c13a498d916e0d664864972264d11c218a27c768e11b62c4688339562d44985e8e1284cb)
(br 92
(k 7 22 0xa317a6489904597a5f86f19a0a228c5387d1021dc4f8833644a86c9da09128cc516a3a42145a8b71da3a4ab0c51d223c4c8d11ca29c559a60ab2f458867067364648ed0bd2b44f8b530c5d84a84698621c11a5e8d11da4b86895e2ec12e2299212a558b532c2c4578d90bd29c2f4c90d132c5b85a976708658c914e264698b51ca116768bf176528a9)
(br 85
(k 8 27 0xbd19634c6d16e1343887d1d23946d8a105e22c344690d1196394748ed1a64d8518791b234c749620cd142658d127c1ae2f46d06d1cc4d8e52b43642dcd11a61b26d89f0a132c2c46c99a264728e9144394bb0e90cd254728d730c24c658db2d43845f8d70d12b46d8e90db34c1d4bb0bd1d25886c95e1d261829cd11b66586c9da13236cb517c3341cc6c9a228c2c4bf17634c2fcc30d93b45a8e91ec13a35cd115a0ea5a85d8d12c42ecdb0cb1da3446d9a61a24c85f9b2448a9)
(br 82
(k 6 13 0x648568bb36c36ccd0bb3b42ecd31d21ae284748ed1c225c649b21ae29c568ed1d228cbd0e91b65f82547b1762d412a5e9261227689d102364cb0a315e2843b4d316e1426d8bf0d71425d8488a11962ecc91d2628a9)
(k 8 21 0x708cb0b5162688d91461a2648648e13945b8508cb0791426c9da16a284588b71925d8508871462ec729b631432c648c51ae1a6768d90951c25b8668d31c26d82c4a11a22dc6d8cb0db254244c51ec548e92043a47094e27c1923848912a17a688b10891c2324870891a23185f8b136c2c45d93e3a4618658b51c2394394d11d23346c8668e53b43644f98a19a254628e536c7b0a10a124c4a8db1a23a4a71524786c8d10a736c748689c23143245889b1ec3446d8892343245e8b728436cb50e11d2364d70e11922fccb1520fa20cc30c51da364324cb0a335c2f4568769623242a9862d42d4768c320c4c8589c22a4748be34c9d0509920ca29c144bf1da458b10bd34c3b4db0ad14e2c46493617e658699461a617a5f8cb38415a36cc91422545e8509c21462bccb08d27c6186d8bd2c42c4a7132314730db1a6132618cb11a35c324a72045486984c8b130c324629b63946c8e11ae2a48f1a23a497)))))))))
(br 109
(br 118
(k 7 19 0x16e448811aa2e4cd0cd2345088b1560c50b1334a334c244a50d325c13e6989715614232c5995e0565c88530419a598bf15625c528b7274304748d111e1c45185d102122284cd13a2c4469761825682bcb715a264678ab14e25c4e8a31763c8a9)
(br 104
(k 2 3 0x19a708d3)
(br 84
(k 1 0 0x0)
(br 105
(k 6 16 0x1ba12a748e50d51c23942f0d52642c4830a11c23945b0dd17e394710dd1ca448518d526c334748d51ca478628d51ba3847290e1aa384728b1172538729661ca5d8c9)
(br 97
(k 5 14 0x23ce13345e8d714a2346e85689b0832645e8d711a29c2f4b308329429c4692e11a25caf3945f88b)
(k 8 25 0x18e7489d1b2284568cd3141b22e4531ba35c468a516624ce50e92442acaf11225c18e748749b211a17a5b8af16624c449ca30819a2e4b718a2444487b3946481707296e5787292625c394dd0a415a15a5b8cf12632c5582c8791265799a17a6c89f0b71b23144989f394394971ae7087497616e13a668cf1121aa244668cf19619a32c5c9361c23a89f126234448dd394648d70bd0e111a24c3d83a956728c91d23746c8b32bc16e374cd08f0ea13c4f8d5196224e519235c670c519635c6c8c915e2cc970d7162384c70dd09f3a4c108d1d25d8de1962f46c8cf17e3145d8d515a254448c906a8e2314c70e926c3a4dd097384669161421ca6e8b70e52e46587298e364628ab083136364e90629ca708518cb1762ac5b8c535c3944f8910f624c438b91ba2bc598ab304990e914a25c5f8af18e3245d8b10af3846e8709221c24e8d51660dd13a2cca31963145d8ab13e354528b7394a7))))))
(br 107
(br 116
(k 8 20 0x3b419c8d08d22c22cad0b113e15c768ad2bc2b49531c3989b17e1a233c3446314e28c2845393e2e4408951660a727cc70ee0be588648b11423a98219249822c850b5284678bf16e26c438bd14a4e89905f0971326e89f05397a218750971722047d14610e25c4d85b93e1685089912e2e86191e0ba22c9d047172274478a50ba4683f8b70621ac6888f1dc3045e92a0da12a2942b12e1f46f0b724c0ea3398e6c8084b10c13444789505f09f304b50d92e42fc49883146438b70b9264d3)
(k 8 23 0x9134c5c8768499a27288b0da2bc628c917e10a15e2c4d338410a768e52d46695a20c508668e50c530c5d8a10e514234ce10cd18e2e44d8851422bc1dce10a7172728dd0d327cb10a12cc384a50a10b912e708b31626c8cf0d9324a30c319e2444b8d105f2145e87294217a6e8af18a22c2b46289f10629451867972122618dd384394cd1926082f456893146254e50de3344588717e3744f8c50369ca3446287d13a14a568a71ba708ab0bb116214394e1142344ed2642cc304304af3846996e1ba1165684597a15a558a511e16a2b4b70ad0b93b4690ab12625c5314e092394478dd2342342ace51c22dc599421ca3045a897142618708a711e25c6199e1ca31c538c119e3b49b0ad1823143b4e10bd29c4d88b0e52cc528d91ba448538699da4f863831ced34c608d91ba5885599a0cf364c932c1823447085c956224659ca2dc6e8c91862ccd5))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 8 24 0x196182568dd06297632c388f61025785d8c92ac2b4890931ac1c45d8b52642ec748ad0ea4785a8c90692145d8771124d827cc13343042acc511e32ca30c10912ac6296218a374bf0af1423645e8b10bd2ac5a85f9ba3146486d2543141ac850c53342b8af136598284b515a27c3b8c515611e374950d619e5f8af19615a32c578511563049916628c5886e15a3241665e8a13041ac678a1244204b106b09e2c45f936192478569962bc368244ad3a418a2488f1163a45d9564b86c8a3182244618b105e182648609661fc1b94e1d22b425cd90933340a64b9821824d8749861824f8568cb0d64886086b19a5e865912528a909b1ba29c3588317e15e7485699e24c2f4a30a330c5588b1522c4c7)
(k 8 21 0x628b911e2945d8548c533418a5385797622c23cd91522c4d50c51022a4bf0a507f3340ecc50c52ac5793e14e2ec588931461d43e89516a15c294538cb23c5596e1062c427cbf11e2a4ad0ad0911722fc549aa344970469621ec458971723141948f1aa1aa0dca70af27c5f85795a32cc70bf1623542848f12e29c5b860881152528498d622ccf3a4598dd0ad16e1b26a8579121663646892e1f4648a719a374354578bf19219a1ba5d96e5e8a907f14629c4d8930c12c4648d9152428438354cd29c354d913e2d46e8a92542ec4087f0cd0ea688990d125c3584f9262546c8a707b13e2ccb50b33545494a102214448a50a53345889f17e324508a933ce1)))
(br 103
(br 116
(k 6 18 0x6e85b8bb284648bf14a15e3e8ad3942845c8bb1bc2843249b0b71344f84c8ea2cccd0bb30c2bc3a92e22c548a70bd0c63b43b4c90c929c3b4b90a727c5f85f8c92c4c1058942304648b919a2744b85790a2a4c7)
(k 8 27 0x558a113e24cd910e29c32c9d12e234528b515a31417e2e44a8ab11e2cc539b227c5d8c31367686c96e2a43b4a315e1921960bb1b2509a2234af0d237424c6c8c921c3446a9621424f86491e15e3747689f11e24c9b0a30b532c970cb0a31b224ca11da2cc2ccdd2dc1b25a95a1966286a8c9136558a90a91ba5f8264af11a2a4558bf0b73742a49b18a3985684c9963446c89730ce502f9ca2fc17ce10ad124384970e52dc2fca10bb35426c6a9a21b25c84f91604b384328d11aa2bcc514e14e2842849b0d2264528b915228ced3043246c8dd18a2c4458a91aa24c578bb2f4294394d11723146a8dd11629c2e4618a93b42ec6c92e3247098e1922a4588d50ab15a204348af142274588a93846c8708d529c384bb1722f4cd))
(br 101
(br 118
(k 7 18 0x31ce91a236430ce50633545f0639d2354344e512430cad0c70de23c5e92a1862e4b505f0bf2ac5e8e90fa2449b13e17a2ac578c31623845f8992dc1d24b8c71c2458728579221841c4790fe24c4e8bb16a23c5888b1665085198a0c517c688ad17222c344a116a2c4c1)
(br 88
(k 5 18 0x18e5a8d90ab3146486f1a22245d8ad17a3746a8cd15228c538c1)
(br 99
(k 6 15 0xbf1aa3444b8b91163747083b84697227c2884688229c7086697e1c2508533a43a46c8dd14a3846a8b92bc5482dce51aa3449b03487b3a4b5)
(k 8 22 0x18a11e29cb515618a5c8294e914e4b8c9364568bf1222a45789304e89912a1542bcc50dd234508b509d0f21cc3d85d8ee528528c524c549d20bb1527497e29c5e8528c51562bc538b705630c8f3346a8a30529b20773141dcb711e2bc2ecd9334244628bd16e4b89f0cd2fc549c20c309d3246a88f17c2b46f0d526c17cc503788d32462883102248950d92fc2d45f8c314a2ac6c8492242fc31461895324568d513648831434986204558d53342bc5f8ab09b354688b518a508a908d16a27417c970de26c5284699a2846888f264364748a1081314668158d93546885a8ab144244ad0c51b25788f1662a44c96e09117e1c49d1aa23c1cc488a52243a454986112598ad18a5e9ca14e1865e8ad116334578c515626c3488f1b21c25f8119721ca6889f1ba2a4c1))))
(br 99
(k 8 23 0x192688609ba1f45689916e1566a8950559ba4d8649862f42cc3b86f11e204528b117a334649721a22acc50c91aa5f9ca3645a8971160671ba6c8c111e2c45c8a512e244458608dd1623444790a0ee618b50c113a394bd0a31723445989511e20c6c8c32bc28c6e8d110a2646c89b0fe23c5a8a524c549da0cd234194830fe25c508b506f0c22d4c90c915a558498ed2fc11a648d929c2d466916142304568b112e2d44c9861723345f8b53143546686c9863244c82d96629c6084c9561aa1026697e16e4f816c488be3d8364cd24c5a8648cd22caf152748e1)
(br 97
(k 8 23 0x2546c9aa2b44c8b70d53043046c95e708384d927c17a708d11722c44e8971b25f83141e4bd1163544f88716a1aa5084796e2c4599b22b4578830588d90566e8e11a2608911322fce90e10b7224568e91a2374274d50be24c5e87094619a598538fe294458b51562e4ed06884b8773043048718a0f21649d0e92f434860912176384b90b32b45f05f15a3a45988d1a24c8518d114e234418651022b4598e90bb2943a49b1120fe608921723444d8511663b45389d0f6304b70b70b73445c8c90b709f384c1112488648249d22344d8d918225cab0b3182182708c517e2ac6499a728a9)
(br 95
(k 8 25 0x668a717a2e4588b31522d46a8708ad0b311628c5d88710623cc50e12545c8ab13e3246a8a914e294509821aa6889d1b21ba1c4478d517a18c5c85096e18a6c8588f60b73643d8af1621c44a8cd1ba4d85b85599223c4e8950fe498a50c52ec3545b8b918a1363345392618a4b8254892ac2dc6a8c51464f8bb15e7086091a1ba5984d8b3176234b5152728354d90d522c354b312615e558770d913614e688c51aa374a30509b2324728cd1ba274398a52dc374ad152768374e515e23c518d51a205b3143146b0f61c4558831362b4708529a22f41dc294bd1c25b99a1ca4b86e81584533429cd115a3845898213a0f2768a72ec3b4204d11aa2ec488c51ba2744b9322a4e9)
(br 118
(k 8 22 0x971c23944c89d0bd19224c5589913e6c8d50e91723946a8a50e924c4499a156628a90539921ac4f8c5156354354e50749826682ac2288f304e112a364364930629c23943c8d51b25184d8669d23545c8990e52ac3046b06922c354a30d525c28cdd1b21b8a506299a374728609c21365e8519122946c966182106518ab1aa364d11525781624d860942294d90c92443383d823c4326c748d5166314cd0668f24982c4571263447492e1a25684d92a19a4e8668791061c2558428ab1a2384a139413a668e11ba354a30e51b20f6668689aa1b2528558d11922844b8dd1b2448952bc5496e0a1304708c90d12343a4810c118a528478cd2541ec5794e2b4364668c926c5a8dd0e51b23846e8b52ac0ea6c8cd14a3146e9661d23743a4568a31921ecd90931ba628d125c548284cd274bb)
(k 8 22 0x6085696e16e4d85b91e15a364970c12cc3649f1723742dca70dd1b25185b8c51ba334911a22ac22cb51521ba4e83a8649a229c6a85697a314578648c11aa2f4568be374374a109b18a2c46c8408499ba2e4479a20913446c8ab2cc24c598ad15e2845c8568c1314e10c11b2142708a71a26a824c599c2374bd1525b9ca10a09f3144189d10a344304dd16a668990d118a6c8669aa136374648cd146728729221b2324324dd25c1a2668dd2842d4648e11ba2346a94e09319a3745198229c728a11b2264af09b1021362d89115e0964b84c9563842ccdd0811c219a558b3314588a119219a2cc5a88f0bd2ac649a25b8a90c117a2bc728d50792b46e86c84c9ca3446e92e0d52f49d0d51ca374ab0d919a3749505e9aa18c498951ca324458a11a2384668dd0e65a8688a51ba5b8a92ece9)))))))))))))),
(br 116
(br 118
(k 8 19 0x638639261266986594a1c2488a30cb18e1365c8b11661ba4c89d16e6c86c8b712a5082ecd90d313637470926354284c32a431c6c95e18e2ec3f8a30d52bc468db0d326c2949714e1b24f96a1a6244518a716a23c5b8951022bcc517a116688528c70fe29c508bd0db1022f4af1663146898216a6486c84e96e12a2dc6a95e23c2dcc91822942fc5a8a52842dc4193211e2cc6289b1fc354408a51a21fc970d528c2dc6089914228cbd0d91764f8638671922dc4b8b3142498628b534ccd)
(br 96
(k 8 27 0x2945d8d31861d4408b110639c7189b08d1a636c568d921c648b50c31123246d85290633c2044194615a3b8b9136254d7156106364508b91261864a88d08d324c706c93e36c498ab1922ecb30a50fe254e10a10c724c548d10a939c39ce11365f8678db0ca1161bcd70d720c254870d72cc5f84a88b17e35c5498e3842f4718c714236cb51b2578498c709327c38ce70772bc4a8b9156364688db3142946284a9362f4718e11920c2314af0c51f42fc750bf2cc2bc598a91c22f464895234cd0e30c316a34c718c91022e43e9ce2f420cd70d729438ccd0d736c3845797e344970ad0ad17a6b85698e38c31c5e96a10e6287397e2cc25c618751d622c628bb17e1dc7194a18e3e84f8a517a2846399e0e622c5d8c71666494e0eb24c528b116a2fc3b84f8e328430cc709b2ac408549723146c9ca11a18a5f8a916a29c5e8d70931424d86c8af30c24c5e92e1366486c93a384dd)
(br 108
(k 8 23 0x1fc2c49f0658da24c4f8369aa2645494a31c27cd70c30da7282948712e0b4688890de5a830c5f2543545d83c96a31c3acc51563948f07516e2646988b15216e35c558d31aa2286f1a22849d09d0da13a6a89912a29c6b93617213e26c5098631c6b89909f2ac588e50cb14e36c4a87f1625a86389d2a46891a08b13e618b110e2d46b8b91422a44c8933743745a8eb1522846d8b310e2c4638d12b42ec4481494a2ac2dcc505f1ba2745487323c29c9b1622b42ac711b61ba30c6b8db2543ac6b97217630cd52f427c6e8b11d61ba5d8a11b62cc6a8b513a35c6394639c2ec4f8c71ce1965b8a51aa16e4c85b97a16e23c7388916a35483152374cd)
(br 102
(k 8 21 0x750da1261263a9521fc4b84d05f88f1aa26ca91c24e8658d327c102658bf09d2dc278548d51344f8ad39433c6e8d512a19e3543389507217c2887617e2695e0cf2bc5f91219e2dcc90811a616e12a4489713a578e11ba1b4bb025473184708bb15613625c1d96e0bf1d49313e1562ec578a91363e8398bb126274549325e8b50ab0a52fc5b8bb16a21c2fca115a6883e84693219c5b85b9962d47098e38c2bc4a88d1ca31c24c4089d1a232c2e8c90de2246396e2d46a8e32cc26c24c4789d32c7185597e17e32c268e316c26c7393213638c698b916e2fc6b1220791722b4659262bcb30cb1c623ca51c23447598a1c618a468bd19213a3149b12e3742ecb50a12cc698739a22246385f8c52a438c508af384a3)
(br 90
(k 7 21 0xe51a635c3742dc9d11e2e4cb0d714e6a80fccb23435cad0c31aa2dc588c51c6274518831c235c6995e15e2b4548d71463447592e36c32cbb05b9ca14a1e86918635c6d8a312a3acbd0d71a6394618bb1b63149f0bd1fc7384a84593a1f43a84e8ae2b4718db0f612a48856976264508479521fc284a705894236c6187f27cc7)
(br 114
(k 8 22 0x3746a82bcc91aa146588bd1c42ec6f05797a5b8638bd17e3aca70b72542fc5d94a17a618619561962849d0c32b4354638cb0f225c758c90a517a618fe19232c5985099e1d47589d1ba2f42f4678b72c42f4648eb1fc32ca50b11ba28cbf0c317a2fc4f0eb35430c658b72ac8d0b7192294568872e43ac508bf09732c5c8b31ba4d8618618b72fc7187919e19e4986e96235430cad1725484e8648bd17e578c70b724431ca708126c4f899091146588558eb22c374a90eb2b43c8b9314234488a51d630cd1)
(br 110
(k 4 11 0xa329c30cb10b12b44e8c50c52442dca917275889)
(br 94
(k 6 26 0xeb29c3ac658d517e39c6b91a1524d833ceb24c2346106a9463687592a2644e87593e1d63f85492e2dc3ac4b9561d61d66d95e1aa2bc718d119e32c4e87915239c5297615e6287599230c70889)
(br 93
(k 6 14 0x528b909d31c29cbf0c739c708d105f17222c548c314a29c17c951a238cd50eb1aa2dc7388b1863685f84a95e2cc718a718e5686a8b913a19e4a86995a2dc528e31c234475)
(br 87
(k 6 15 0x1ae38c2c4b711624c3ac38cc70f222c4999e26c274e70951ce35ca90c71c624c6b97e0eb3245f89d18638cad0eb2cc1a6658c9314254598c719e2a44c86794225c6188b1c66a8e1)
(k 8 20 0x18a24c30ca10b7324708b913219e3a8ce18a35c70916116568678e71aa10231c458d12b4384688b1142188558d51720f43f88b3142846d9320b939c658c518422c6785f9a238425c9f0fe0f44c94a0cf2c45f8e11aa29c4d8c30a717e30c3d8d12b424cc51b427c5f8b118a2e4679226985b8610c52442189714e35c708c315a4a8314e7196284458d308b1a63144d8cb1f44c8250cb2ac34c6294618e6a8c91a23845293a0a12b4438d70a13544b8d10a11a44d8c91961622dc679260ce33c5692a1aa2c4648ad1265285f8d71aa3245586914a08a658ad27431cc53ac31c758284eb2b424c638eb3142e4628c720433c6392a1ae5b86999619631c6993a18a31cc91c23c86386594a33c628991ae28c568338b11c2274698d139c3ac8b0e735431423cc713633c568e10752e45b92608d2fc618a70ce28c2fc4e98e35c738e11360bf33cd3284a9)))))))))))
(br 118
(br 112
(k 7 23 0x18a2ac5d8a50da1f436491112184588bd1721464c832cd91e44b86b8ad1662dce504296e2f4468ab0cf32c3a8b308313e568dd0b310a6286e9322c45c8628dd28cc10b70cf3645d85b9822f4a90c50b7106244c11262746c95e18a35c5e8db2d42dcc30a315a5f8518970a52dc2dcc117e284cd)
(br 108
(k 8 24 0x33c2b4dd0dd17e23c6986095a15a3748b13e16e548bd05f1425a8951cc6882dc7314216e2f89f2cc738638ab0dd2ec7289f29417ca30a51a22b45b89517e6582dc609421526488316a29c1923c87b196304528b514e2f4698a92245d89f0ab2542cc6a89f18229c5e8a912a5685f9a228c6e8e726c25419244895132194ab11a2b4408cf0c116e324468d519e5084b9522c46e8c71a239c910518ea18c6f8c719e1ca2fc4f95615633c911621565e8a71661825097212639c5b8598b71ec5885b9a22eccd)
(br 110
(k 6 19 0x264c70c72a44d8a50ad1220ee24c5e9462042b4a134c1322446a9462345b8a91161924d8b31a616434cad18a608608ad344186518e31922e46893e1524a8b1)
(br 104
(k 7 18 0x38c6718a518b73344e88b1522ec478ab0e713e28c2ecaf14e17647828ce714a2a44d88d20c2bc528fe0af2ac8b142608ad1260e728c588930961462745484b2fc1647317230c348a719a2ec568569ae6386b8a116214c4e8a91122e4498c5146728c9)
(br 106
(k 7 19 0x5099a39c458c91c61ce57872926192408608832c42bc9119e0af192608b10af2fc284df1ce558304db1722bc4994a31c15e729961c636c6496a1be2ac5c8b31522bc32ce50318b319e5085c95e608ad26c1425486f95e2d45288911e14236ccd0c62ac408a719e31cc3)
(br 102
(k 7 18 0x14e1263d88116225c5e9be1ae4d8bb1222742043d8db17a26c598599a638c5d8739220ce34c4e8db2c42fca9186518648b30bd36c6b8bb17e264588c52dc2f4538c716638c578d31762d436c9b19230c7287b14a4784d8c314e25c598af17e20c4e88f2842bc27cd31c626c5b84d9661ce518e51be1921e45089b29cc1)
(br 100
(k 6 19 0xe312630c7389f07e3145c8cf17a35c598950971c62cc678bb2dc34c3d8e719e38c4e88916a2c45c85088913a6f8952b437c728d326406114e6995a478ab0e319e2dc33c9b1762bc458ab1ca2ccc1)
(br 98
(k 7 15 0x428911262f4508678678ca19e18cc112e1823e83e89338c24c5e885116394ab16a6988f0bb39c28c6f9ae12e39c27cd31ae284448ab08926432c2c4a124c2a4e30509a64694a1b628c6f8e52e437c234cb1ca2ec5b8c115239caf)
(br 96
(k 7 20 0x639ce15a0e63284b1222a436c5f0730be4084c8db2d4509a61c636c2acd32c41022b45e873132284e716a2a4718cf1e42cc8d16e0a733c5593637c2cc37c9b39413a418b713238c1cccf1be1566983e96213e7285698e1b633ca9294132234db08d2ac4d8b311220c488c71ce37caf0df0a536c7283a94639cb9)
(k 8 23 0x971222ec659a638c6d8990bb24c34c6b93a1b62647191618610a224d323c0ba2fc4b9a65082cc549a636c7193606b99669831cab37c4a86f83e8ee32c359161be2c86b8e70a25485f8d31ae39c990bf28434c9d0c723cb115e18628c30ce314a1866f869956156658618e727c6d86f8cb1ce29c6d89717e588658df2842142fce714233c578db264b50c317e26c4e89f0f225c528b51562ec2844484896a658a711e264589ca0ab1e4548e71b635c37ca11262bc478509ca19638c6186331c2fc6b93233cb903949319e6988f0e530c4a85893e12e488a716e19625c9b0df2e434c6f95211e27c990df38c34c3286f93a394b31b617239c678db16638c4a9461a630caf0a313632c6d96a0d732c3a86994223c738b70df38c5c8db2acbd))))))))))
(br 114
(br 108
(k 7 25 0x6b98236c718e70b52e4588d113a1c6598c90e3314548710f622c11a1fcc318a38c6487197a2cc688e728c1c6558e72b42d4708d716639c688c926427c4d8ad0fe38c4e8bd2dc16e5c8e31166a86a89b07f30c1bcc909b1865288f1a2192548d732c2842445096e35c6187702293614cb90b72d432c2ccb72a4478c51ce5f822c379ae2fc648e710e2b4508db16e678648b916a2ac2ac7398210e678518f61566289713e2b4dd)
(br 98
(k 7 22 0xdb17638436cb90db1c25e8a90db1dc33c7098212215e5499617a384890bb1865f8678db196478224c11964685d8cb1c203e6194e136384619a216e37c608d12c43045b8b919630cab0df09719e658d11621e4558e13247585b89917a2841bccb11e304588c70c12fc4f9c61c623430ce710e22c5a8911a22bc5d8c11d6384ad0c91562a46186f8c92e4324e30e32c4608c719e1825f8658c917e2546195e19638c7d0c934436c4e9c23aca3)
(br 104
(k 8 24 0x2bc384950761c45b8a506f2e43a8c319a29c4e8294d70a32e4264c319a26c851961dc4086b8cf13637c658b71c25086f8cb16e30c930b313a2945c8af14e1965482cccb2244382986f0fe51851942204589ce16e32c2cce70b326c4488f13a2c4284d70c338430c5999a13a5d91a1ce26c3d88b13a2246786f9622b44a8810ee1664f88f14a6e839c4f9662e4588bb16e5a8eb09f0952ec5a8b30488aa5781e85329c37c8b0d519633c690cb30c4084f9723acc9)
(br 112
(k 7 23 0x37c5c8b51261422c42e4950932dc5487716a6a86b90e17e4788d0b12ec2dc9f0d5264354ad13a1d616e2e4df15a27c3e89d11e5e86b94a16e2cc5c9b60b92b4758ab1466184a8c30ca39c448d70270c65c8eb0bf1ae478739461ce5285b8b91861f4b30a52f4294ad0bd2d4c10c30bf2244c8610ea16e4985b9622444e99a0be28c39c9519a22c548a51322e45089d0a329cc9)
(br 97
(k 7 23 0x196196738bd0cb2946b8b513e14a2a45a88b126718719b61ce2fc428d70d2194718cd19e27c890cb0ca2f4538a51ae568bb0e325c2b45e8a716e38c24c6b9360b6334b30bd1f42f4e730432c3187514e37c718bf19e27c8115615238c3283c92a1be3e8a515a1be608a71ae33c910bd1be38c428549262bc568599ce3342b4cf2642ac7398e1562cc204c114637c4c8bb3241be5e8e30e32ac5289b1922fc498c716a5c8eb)
(br 100
(k 6 19 0x17e1ce5089515e33c28c8d1ba1ba6f8538bf2a45d85f9aa146458304a1152718284a317638cb916a1ce1242d49519e2bc18ca10a112633c9d039942459961762e4458608a728c659663ac32cab)
(br 92
(k 7 25 0x2d411218cd50d62ec409be28c738d71ba15e5486b8d536c2d48f16615e36c598a31ce374990d71c64386d87f1aa5885187f15225c6f97a1c64984c98e0d515a6d8993341566a8e30db2f4638bf2dc354354db1ce2fc5d84c9ba4d8eb)
(br 84
(k 6 20 0x1e432ce71422d46f8991361966787397e28c2fc6d97a06933cdd0cd2c44f8d70b52942f4e309311a35c528b116a6a811cdd1ae3345286f9ce608eb)
(k 8 21 0x1b62dc224a70912d43748b04584896a334cb13e598349360b51123346a9961dc6e89f116558569761ce3f8a50d528c374378ad0dd26c2ac6313e08d24c4d8c21464485d89b29c35c6d96617a35c6a8cf14a36cb51be1662fc6a8c71b633c3f8b50c65b9821be15637c790df224304668bf0a6244578bb11e6586a9464084a8bf1ba17a5a86a92e1ba438658bd0ab2fc638d71ba4884b8b51fc2ac6b8bf1ba2d4638f216a2fcc138c7586d86d9ae17a718b718e1365d8cf0db2d42f4af19a39c7593213635c19e558a51be6586094629c2b4c70db2dc2944d9321325786b8529b628cbd1ce19628cbf02198232c488af0bf2ac6f91219636cb50cb0a72d4578ad18e27c37cab17e718eb2842b4718bb16a37c638b70db29c2ecd519a1ba5f86e91619a33c5f94212638c5186b91a1fc669563ac2445f8cf0fe3346b8eb2ccb1)))))))))
(br 112
(br 98
(k 7 23 0x2dc578d505995e30c468a51aa5185b96a1aa4e84589525c2cc83176186568c93ac448990c31662745e85389d2b42ec990ad28428cb509d1aa264568e717a528b90f26c82344f976162578690d91062e4d703297633c6b92219633c4e92a15e234678f213e354718af28c3e84195a1966e86e8b72ccc109512e1a4428a315e2d4328a114e3245e97e1b2274db08912a17e518d91c6668d1)
(br 108
(k 7 18 0x304cf0fe1964e88707f1d44b8a50d714a4f8618b919e25c8d0a71262444c8cf0b92ac5987511a2c4df08f13e25453897142294ad0cb08d27c698c11721964b86f94223c2ccc30b9294d50ad2ec30c3d89915a354438971b62a4b50ab1c614e6185391e34c5d8c91b65e86183d94e0f24389b0c319c36c9d10624c5a8a9176668e7)
(br 102
(k 7 18 0xcf1362b46e88d12e23c8909b152538b51760bf2245b8872f4718139a20eb29c304568890b216c368a133c4788d0608d324cbd1763447189e19630c5e86196e2b4719b6196254648911822f46a8679d634c5d8e30870fe6893a19e1c65788f14e2f4608d50db284b1)
(br 96
(k 7 17 0x32c9f10a22c2fc9315e17e2b4618a32ec24c528d712a13a658b10b12bc1ae5b90a2b4cf09307733c578a30e72944f8d712e37c35cd516e54818ccf0752743289916a28cb906b9522744a88f1926e83549317e37c1dccb15e2d4b30b509539c6a89d14a2e439cbb0a52b424ca30a512a1d46a87d15a22c8338c1e46e8b10ba27430c9509f32c6f84e8e329413c2b8df324bd)
(br 93
(k 6 14 0x22c698b71c627c32c1dcad11e35c5f99e17e498538b71562b4bd0b71122acc90e330c37cb90cf15a35c35c8513a28c5a9a21be1fc568b51ce598dd)
(br 90
(k 6 15 0x354df1a623437cd11561d64a86a88d15a2acb317216e354568b912a3ace306f9aa3ac6993a12a618c91b61a236c7f)
(k 8 24 0x2fc8b0e2234bd1a22843f84596629422cb1036c658e6458930d21545290a08b2c4990672e422cc90c916614e568a51321665c8b10b33546b93a14a2c44f85f9663446792213a2c46a8b928c2e4448db19e14a2f4cb0cf3246b8f26f86785888b1b65b8a315a27c2fcd119615a648284dd0d532cb30d130c32c528b712636c588c92f4d30a119e1964e8ad0cf1425885891a25c528b90cb1ba27c4d88d14a34c2549d12e2e4bd0b3324eb06585296e7583c89d08932c5e8b91322c4df14613e6886782d166162398b91465f82ccd31d66e85b8dd1d60f25085899e27c4a8df1323445c9aa14e2fce71ae548588e30ad10615a528a10f235c5888b33c5c86d8b932c1dc438e72cc0d235c569be24c738bf344344c30d716633c718911ba16e2b4d32a42ac488d10872b45b8db0df2c43c8c32f4af)))))))
(br 110
(br 117
(k 8 22 0x3598e21c5188d07527c0d64f8872f418e234518871223a89a0ea2fc6112a2cc3c821cc115a26c4c8a136c36c5e94a0bd28c2f4991862e44194e1422f45b8a52a415a6887d0f226c2f4850bd15a3043e90214e31c910a71a24a85696e15a31c509721b63545b9521725292609929c6d8a516e2e4cd09f0cd2dc32cad1220d25a8991a62945784a95614a5c93a1962cc29cc31be1865a8b91461be1c8971322842f45489512e4685094a2bcb10a71862dc668b10b12cc468a91562f44198a0cb16a618ab1522f44c8a5142314d9)
(br 108
(k 7 17 0x10629c7188b18624c294c537c4d835cb10b12fc5585593a658b511e1be3245c8e71c61ce4986b9521866785c97e13a5a8c728c38c738c7076234478bf1261e46995a0b538c738d7162344628cf18e34c990e719226c4788b146314c10e308b28cbd)
(k 8 23 0x19219c468a918633c5388b1323145c84d8e30aa30c3d88318a122344930b729c1e8b904998631c688a5192338658c318e324790932a432c5c84e98e25c4d8c328c2a45886b8c718a33c792cc0752c44a88312627ccb18e2ac718d11863242c4a50b12dc8b37c37c244244b938c4586d1aa30c1645f8cf2942e46790231c31c598a327c5e84389f10630c378bf34438c598c718a24c1488d0b21bc6b8d12a4568db34c354658c91862cc6788b1323144a8b1022cb132c618cf19231438c95172264568a90992ccdf1ce36c324c717a578156699c6244628718f22fc438a712e2546384186185928c548671222dc438ad37c2dc37c8717e688214df27c37ce71b61be28c37cc315620c4b9625a8154154950722e45989130c458b50c62dc698739a22a44689b18a37cc10659a228c6386f8b12cc4486f9a62946d86d8d3166408658d331439c9d19e2bc718304c3196204508b117234c718db24ccd)))
(br 108
(br 115
(k 1 0 0x0)
(br 106
(k 6 20 0xd338c4b8b511e1c65089f0e30cd2cc5f8bd37c5888d08b0de30c5085d98a2cc2b48f0ad1844183092a12a2b49f0ad2345e89b1622d44c9d61065c8cf)
(br 98
(k 7 21 0x17a2fc51885166304568a90a30f21462f8c91822a4a538c4986b8ab16e17ca119a30c488b91b618e2cc2cc618ce25c2dc5291628c294a10a52e42fc2dcd727430c9f37c5a88d0718ad14a2d4618a12dc518950a71ec3246b91a2f4eb)
(br 94
(k 6 16 0x7916a18e648a90d135c618cf17e2044689717216e2b44a84a972264538810911322fcb30a723422ca314a116649be36c17e27c598b11222945c946758d3)
(k 8 22 0x1d61c627c33ceb1726b8638bf1862e4688618b92c433ca937c2e4588db16635c478c11c631c950c714218637cd719e6485b8648448b71a20e4388e32fc598a113e17e6b8951722c4df05f86b99e1c4508b91b624c4f96e758d327438c6b8db19230c6386b8cb37c38c6b9a22ec5c85b89d11a23c519d652871821c398c938c5d97e27c698b908712638c4f8950fe25c478b10b722c4c88d3ac1566589f17229c4788d18234c5d9361c63ac38cc7294ad0e314a324698bf10e35c678b91862344f81149d15a758db1525a81962745c89f2dc568a1132254eb16a196468d11522242cc678a104a2a4438750b1234448990d116e4d8a51ae0f235cc905f98e21c538951321664d8c90672246b86594a188638ab16221c408b30ad33c3d8b90c717246819e30c790a23246b8b1132de90a2a9be38ccd)))))
(br 106
(br 117
(k 8 19 0x438d70a91ce1dc1c8b513623cb315a1526383f9560e25b8648d31162f44a8589662845498a1662a4c307915a16e648b10e62ac528831521ce4c857986334bb064976214418c50508f2598398d222c588598952f42dc4d8bb17a294659521564c8d32741cc3882c9521226986598613a5d859906186638bd132538418c9176234358a70c908b0ea4c92a176478418c917a48830c8d087174a90ad2d4d10ad08b2cc2b4a90d32f4608b118e1660e631ccb2842bc638c91ce1f4379a22942b45991e13e20c4a94e1a231c5d8952ac93)
(br 115
(k 7 23 0x468792e4548671a20d31fc890db2042e45d90a1524885d96e176398b10bb25c4a89d13e28434c254b91421562ecb10d32442849f10224c549be1061dc5389310e14e24c9f112204508539a22f4699820e613e609921522e45f8c510e23c608c91563441d4b30d12dcaf0b91062ac69881152324cd)
(k 8 26 0x488bb1a22045688913222c4189315e1225285796a2744a8bd1420d12bc5c8d30ba13a5082e90e07f2847d0da33c5a85097a29c274c9304e311a3346b8b10af0b5264408c91b62a42ec689c635c2d8b314e0c43f83c97215e4689b18a18a19a6d8e30b13246886891a29434ccf0cf18e558679521b62ac618e32d4294314af0f25c90a19e21c2ecd11b63144b8d71dc2bc438ab0c325c5397a1c62ec3b8c915226c34c852440f2698e31362346d85c9a22046b8871924486184a9c62046887192218654868992498668d714e2cc6484b0c336c5788b1621c6688b90b11c62cc6d8b92aca10618db2847189313a2942ac911522ec36c5d8ee3146b8c927cdf)))
(br 104
(br 115
(k 7 20 0x16a6982098e3344d86389112a2fc5589b1623a96e1f4478a90810492945c87119220c4f8a911a1a6508cd1b629c3f82944924ca30d314a2d4668cf1362344a99609331c518eb1a6334508bd18a4e8114a305624c588cd16e4c8668bd0e623c294831ae2fc4c82e8d70be3f89515e08a518148eb15e2fc5192613e0ea6598e0932fc5e8850c6264628d7244c1)
(br 117
(k 8 25 0xa70fa3145a86d0e3274468751421425485093e6f86f8e317e36c648c319e388a50528c50fa1643686b136284bd1762344f8bf19e2d4538c328c36ccd0bf19e3146f824cbd29cc10a71be3042f4951521a64e86f0da28429cc509f33c304b50a7294304cd0df21c294c32140ea1584517e2ac6489513a10e1dc5387510a284df075334990c514a254c70cf0db3045f8c515e31c8f05c8d3176314bd03b8c52f4af18e23c6d88d0e31b652862986334ad)
(k 8 19 0xd716a1bc22cc914620c4c89d0b71b62844d8a51862e4c116214e2dc6b8af16a23cd30b52ace319a234548648d704a9621625b8649b6448910950cb16229c518f65e84115a1922bc5487d06d0ea6d8ad16a27c5893a142324409321421125e8538c9274224b71322b4650af16e34c6b89f13624c4c88338c2442b48711a3242f4b70fa27c4c8bb1525c86484f9ae1625f8b531c2742d4af17222ccf0650891465e87313227c2f4b908b2b46784393a10e638578bd2d42f4cd0c71c63e82b4bd1323f8334bd17e5886389f0fe334cb2acdf)))
(br 102
(k 8 24 0x1323a85389e2345086598a09933c5b9121922c8609761a64e8659621621a618a5c99626c648b509909b144b71464f85884795a2e44483e8b119232c4b88f11a538a116a31411a658c52746b8912a414e6185b9362844889d1562c4bd0a115e2b43149d31ce71b62fc33c21cdb18a14a658314538ce638738439b632c5c8c52046b86b8cb1265e86597e19e2e4a90bd1b64b83c8c31b619c9509316232c24cbd1420ce638a71ae186468bf2ccdf0c50db2045287b1421421b6429ae16636c8f0ea2c42cc588b532c5686d8b71ae2941884d10233c5d8ab12a314368b31543146786793630c6d8950b31865b9821ae27c30ca71662ec36cb10fe468598a70f22946097a17a09e6797e12a2fc618d72642c45e8db1766482dcb311e3244184091a2fc2dccb0ea0f2538b117a15a4c93a758e3)
(br 100
(br 115
(k 7 15 0xc716236c2945706096226c6d92a095124a91422f42145f8b50c72f44a8b115a71827cd31b63ac5f8af16630c7d08926438c568a116232c4a89918e6783e83e9d62a44c92617e27c568568b712e698a50b723434ca317a538c5)
(k 8 22 0xbf16e4e8d70a92f429ca30ab2ec2dc679a616e17a4296a19e2dc388a91ae2245c8a325429c4d8b713a2d4ad0659a628c5698a7189911a05312e6286297e29c5b84e9b613a36c4909d35c3884f8db1cc3146599e0db29432ccf02998a2fc4d85235c04c6b93a328c30db31c35c274cb09d36c399421361622a4488bd25c678c71ae4084983e9b6106678679021b46986788116c6386b94218a204509122c46195a1020ee658831862ecb937c2b4214579b62544685f97a1be498248b12e427c4a8b916a26ce30db2ac2d438cad2dc36c6f8d709b1ae3e8991a623437cbd11e2bc9d0cb1c62dc559761be2a45d8e31ae1c65b89511e1944698a758698d71b629c5c8a11862b4b3))
(br 98
(k 8 21 0x5f8a13044e850936214558678bf07d29455828ca927c3049934ce30e32ec10a7187d2d4618608b713e5c8d70519c65e8af12216a32c4e8971122ec6983c9721966d8bf1ae2dc12e619421a62fc508b71ae5283d89105f2e4548488a332c568bb2f42e4358bf0792cc638b52c4df11a0cb31c568af1320f2264264671521f4264490491b64e85d9120925889f0a519e3a85c95e172509be29c2b4478df08731c588d717e16235c9f0bf2ac578a7304e70a518e1be438851a62d47186f99e2546186f9622ac4688f0bd1621622f45289b33c5985e87d38c14a6992e0d6619461ce1626b8c31c65686b8b11c639c6f8b33041be5c8e312629c618b32dceb)
(br 96
(k 8 23 0x538d707d2ec5885392a2fc1fc0ea5492634c3289710e30c558b532c2b43a88114a1064a8a117e63817cd318e24c1d4539962545d93e73827ce72e44d8cf0439862dc6986596236c518739222644d84d8d3186678518bf1b62dc4c8cf31c598588c71a626c33c9509528c598b91b65a82c84397e18634c831222844d86f0fe1364e94a18e24c528b51622bc6d86d9862545f8ea1865d85a8499ce36c5895a0b72d4738b32f4e311a1b60bf2542a99e17e7187518627c1025f8a70ea27c4d96e19432c50869883132429ae16e468428952e41c64a84a91a5785f85f93a2ac618db1f42c44f8d339c1b65b8d71ce33c7186b96229c4994a1b627c4d8e32b435c5b96610a32c738b70e330c598ab1b65a8538e309f33c6d97a758df)
(br 117
(k 8 20 0xd21ce4c8459462cc638e30cf13a1345989f28438cc31b619630c2d4a304f89538c638a3176204df0c31fc2d4d712619631c5f8d712a274b30b314e2d46b86f98636c6791a196698738cb1a638c6b95a14e35c5f88b1c6254638cf264b10c304e8c339ccb18e35c4d88b0cb16a678a51262dc5689114234ca90e316e1be658e716a30c20c6399e186478678e324c33cab0951625286394e28c2dc3f8ab0be1f46186b0b729c5888311e176568529466d85d8cf14e14e738c71461426d8568df2c49f0d31b625c5a8a326c13e678a71c636c638d70d71b6698b52a4b905f9ce24c5c87199e2844d8b31b634c29c34ce70a133c4b8bf1c637ca30a10cf17e238b313619e3e8d312e23425cb932c142458a913629c598d30d22745c86599e39c558b527c31c4b8af17e18e698e71b637c31c498bb1c637ca92b439c33cc717234c39c568c719e274db0c719e40897264bd)
(br 115
(k 7 20 0xdb14e234d312638c568c31961a6678a512e2745d89509909d32c528a114e2fcdf13e1a61a6678b917e35c6587195227c4b8db0b90cb34cbb0c71b63f8658509be36c6b8d3274b50df17631cb10488ad16633c2b4891ae27cd316a2ec17c0ac7706b254448ad16615c368a917e6f85984f9a62ec6d93213236c678ab1ae2545f89715a4d86f8d32745386d85d8db34c6b8bf2dcbd)
(k 8 26 0x990c72dc8515e2844989b19630c1ac6b8ad16a5584e93e0a137c518ad1662dc3089711a2745a80751c44a87b10e2d4df0a21f4519c631c5097e2045489b1a629c2e45f86f88d12e488c71521525a84b9a62b4598a716e26c3e89f32c2e45a8d313e26ccf0244b30ee156448a111a6f89716a31c6589b10234c4f8cf17229cd70990d738c3887d11e26c5989313e2944e8c714629c658cf12e5d97a14e05732c638930fa2a44f8a712e5e8a30b91962a4578a730c328a50e32b45d85f96a2dc2e4b30718ab0de2dc5689f1966f8c334c34cd719e5885c89d15a2c44b8d311a2a4db))))))))))))))),
(br 115
(br 117
(k 8 22 0xa31b62dc4d8ab1522544b89f0458d12fc20cab12e1466d89f2f42ac89089192344b308f0c912a598db1ae3349307d12a25c468b31125785a8d11821365e85b99a1e42f4b913214a2f44f8b71425f85c95e2b49d0b330c3346f8d311e13e418a90ab2dc658b31222bc618db0609a25f8608df2e46b94e14629c5c8cb1862ac32cbf1422bccf0299121ae4986b90629c548b30d5324324b91866286a85a9962646d85e86b37c244951822941646d88112a578648af1ae2645e8971fc3346d98608f166658991ae30ca919e5885c84d8f21ae548a706b9aa4e84999a0923f8b709d30c1e4c50d516e578bf2ec2c4648bf0ad19c4a89f1262ec12a589be116528af0ad2dc4887b15232cc7)
(br 111
(k 7 23 0x7084189f2e4748b316223c568950bf2ac4489b16e3742fcdb1421522c44f85c9762847498a14a1065c8bb1d2678598519423a47098e1522bc6d8bb1ba1d24d8549461623f8c71560ce5085089b2742c462916618338793343945e8a115e3a42ecb90bb0992e49134c2445c8cf10e2ac6d89714e152468750b913a7085d857152254b105a9ca3845c89b0ce22c4e9121ba394628c713a22ca50b934ccb)
(br 105
(k 8 33 0xc3192668d51222eca90cd1b435c8f15a2342a48b0a9192508990812bc2bca513619624c4c89b116204529da1762bc7316e1962e4648c316e3f86087f0933b4648a516e2bc3e88d38c28c1d47693618c2088b0e62dc468bb2f40e6608bb1c63b4304bd0e32dc38cc90e31765c92a1921b4448811c64f85a88912217a608cd14a284568d52ac2e46486d1862f43985c9760a128cb50224cd2045a8e32bc354719161c65599e1861ae5e8cf15632c2f49f1aa2dc2f4bb0a126c3b4e304d0ee27c950b71aa2b4509161025c92e1aa2b44d8ab13e146408b909f1da658339421aa5d89516e598748bd1922bc2bcb50c12945585693616a4f8930e92a4294cb31c2f449887106144408669961d4304a71422bc3e8c905092a28c6588319229c4f94a1561465e8c923432c519661963245e8a52e4d10599aa1725b8ab12e2546389b1426d8e5)
(br 99
(k 8 24 0xc90c930c628b5136244136458e318a6d87189b0762fc618833b4ad0db1ec688a914a27c0d22b4c91523b43b4e30a930c30c9b1561ba6d89728c708688bd15a26c508c31c62944e85e9b61a2334728612c4324b5156384b705a95a1864a8ed1c2314718d10c51ca5287194215a4e8bf0379c6344768c51c2489821523845897619a394518c10a51362dc5188d2246d8449c627c274d10672cc24c478b32c42245992a12a304830c116a2cca91c2658578ab0f61bc718871262cc5f82fcaf234708588af1f44b87093a08d1ec498972d42c45791e162284b713e182334a308d18a2d4730e12ec2c47088116a5484a8a916227c5589732ce9)
(br 109
(k 5 13 0x518cb18a1525389d1761622e4b708f1ba2ac5d91616e5089f394578c9)
(br 89
(k 5 17 0x9d32c648951361ca588bf0972dc394c31da1ca5c8e304e996548c50b12ec6a8a1)
(br 114
(k 7 20 0x2ec708a91a22845a85e9866086711617e374689461a2578b10b51922bc68891116478cf0e11861c2538bd19e568689360dd28c5689b2643745e84d99a172618bf14e5b86086195a13a4c88f1361d45f83a8812ac1d4459462ec5b86189911e5484d8d11521844488b294cb)
(k 8 24 0xd10b10b93445386713a2b462996324508871ae33c274c30cb073344678b11062844988716e30cab1c61c6284749761aa17626ce91563747187195a152618d12bccd04099a33c648911ba35c558a117e264718e119630c528d51522eca311615230c4a8619ba3547085e9162444e8d70748e12a4af0458c910e2943594e658658bd264264bf16a2dc32413cbf19618c508a704783b1d4c30bf2dc3b89d38c25c5187b17a264668d51922a420caf1422dced09917e22c498c315e384668d52ac16e6e8ed1c61c6668ad1aa35c12a4988f1562a4668a532cb10a914e2645b87714638c2742dcd71c22846e8cd22c0f26b8e11ba5e83b8e11ba2e4c30cb3b4bb0529c238c5f8d714e23c204708a532c3b42e9321ae588ab0ab354c50bd16e08a518c503a97e354418e924c28ccb0a31061165f8c516a3a4668dd2ac2445f8a31122741d8bd1ae31499344c1))))))))
(br 117
(br 109
(k 8 22 0x7682fc6e91e27c678ed10637c548ea1922fc768a1194558418571ba27c5f8a91be264668c91da4a86f8a317630c6685f84733c7694a1164d86f89f17e34c34cbd0a120c2f4930a530c37ca30df19e4c84c9562ec4d86899a3b47708519a2f44a8ab1863b4b30528ad1ba114bf11a28c498ab1b215a648cf1a61be618cd1da4b8748689ba3644f8a915623c374bb13a2cc618d31da2e4a70bf14e33c558469822cc768e919a14e5c85c936186364ad0d92ec3b44695e34c2e46c8a91da2b4992dc22c264bd126294428b731c304264af14227c448e90a710a3344189111214e4c8ed2e45d8bf16626c4b8c7126324d7)
(br 107
(k 8 24 0x15c4a8771c626c6a862962264508bf0b1166364539d2172568718c51423645f8ad2dc334528b91622cc5f8972ec16e6c8bb1aa2cc508ad1a64e8274d91be3144586d1222c446883095116528e90a529c3647189126438c9b08b2fc6a8748d531c7b04a9922b4748b90e30cd2dc3698a0de4b87494e0c25885b8ad18a699260811122343d8833144c89717e1d44a866966136284e313a079314bb14e1c65c8b52ac2345688b1be29c648bf09d2d44d8d306f2c49f0811462ac3b8e30da16e4a89f02b08a4e85198a13a3145a8cd22c4d827cb924c0aca5176678ed)
(br 105
(k 7 19 0x529d2162152748c9354354910af1a2518419ba18a2c46895a1d22b4b70ad18e2c49f0cb0fa384374d50911aa628b31a2294608688ee13e4d84b8d518a558990671965c97a10a294688b71c629cbf0568b3374588e10d127c5f8a70b32ac7186299219238cb7254294588e317e2e45e8c5156678ed)
(br 103
(k 8 24 0xa70951722bc6285d0ea7084f99618a2e4bd0df20c314708831a215c410690821a23e8ab10a1264b9461c6384368ab0df27c418b51a215c9d04a9c23445c84f10612a5389917a3b829ca323c19c4198e1464d84194a18229c4e88f07528c4f83392e182578c73a41c632c2b17216a2f83192a12e2d46288a294708c72c41c23a8b111a2f4528528b92bcbb05098229c5c8e917a38ccd05b84f90a4e84d8ca18c274750832f418c2f49d1064a8a30bd3441148f09d2ec1764a92e12a2f46691617a3e82f4551825284c89d0e31142f96a5f8ed)
(br 101
(k 8 23 0x6c8dd17e1d4498b10a72f4718538b722c3345687d1c22f45c8c91622849f0dd14e24c748c316e1c25687b14215c5188e16e548539be20c09f29c6f8bf2f47185396e3a417e4f89d2ec5785e93208937c6e9622a46c85b9924a85b85e93e194618af1be324548892cc374538e31922fc618c123c3742f4df19a29c5b96a1122dc58827c8b0fe568830b12845d8589ba1662a4c30c316e5785d94e6a82d4a70a73346489515a16611c309aa17a30cdf0d92bc354578a717e26cbb1c64b82f4b91aa1d22f46a96216e5685e8b71c22c4538bb2645488f16a638ed)
(br 97
(k 7 20 0x1d21d26289f1a23644e89306a93e132748ba11a3a45c8991ac29ce109914e3849106b38c3a46094a15e15e6289913e2845c86e94a2a43749d1c65d86e86e91e29c6a8b51be518718d11826683387f11e20c4f89109e3045487d11637c4e8af1ba5986f8b91ba20c708d90e3334b10df1ba1dc5a85389d15e4285b94208a528e115a5f8ed)
(br 99
(k 7 20 0x38c708a11ba13e6a8c90d524c479162445b84c84c97e22426c910e125426c590a11a438c1d89118c3444493e0b228443070932418b91920a114a6f82396e17a6a8ed24c3b46491e17e254b30ed2c46708514224ce90bd16e13e244d51ba2e44a8b11d2384af)
(br 95
(k 7 19 0x3a8518c111e2a43b9ba214344cd0bd1c63a49d0dd2b42ac12c3b9a225c598b10bd3743686e90a2bc5d89f2542b46896a0de508ed0850852747688f1c61fc3b4449b210a3d8e91425b86e8e91a23642b4c91da418588a90dd3446f8c91c63b4a5)
(br 91
(k 7 15 0xaf3844a8751d237c6e8a90a3304314568af1b2384548df3243245a93e13a3142e86b0ea294548a7354768648d514e3844f8dd0599262946c98a09f2cc9515a0ab3a46e93a2e47699a0c53647189f1da24c748e11be3745486e93a334bb)
(k 8 20 0x1c2538d112a244668d51c6558ed0e91c63745a8e11aa2c42acc91da2a44493e19a27c748a31aa1fc418a11da4b83b45c93e1566a8a70ad2f44d8b11d2314126648bd12e3746a8a71363b4a337c3446a86a8cd3a41d2608a33743a44496238c5086a9be14e334910418b11aa628ab19a3a4970d5324136668749a2364708e30b13243a4dd1be4f8ed2cc35418a6a8f22746e8951721aa4f84b8cd1aa3b4588dd28c38c708d11ba3b4ad0ed2642a44c86a94e2cc648cd13a374e905f1321d4718e937c3b46f8dd284bb0a715a2c47083b8b312628c4182cca33844887495a628749be08d314598d53243249f0c51825c82ac629aa374bb04f8ad1725e8e92546c85e86498a08e6a8569322ac4a86494a2244f8d93443446f9c63b4af))))))))))
(br 113
(br 105
(k 8 27 0x3d19637cbf1122dc59822c4b2942dc6592e1ba4785f95e182538258d10bf284538f22a422c6894617e3146e8ed1b22249510226c1ac508bf1821ba4d8609262e4658d1095204364768c1172588ce126344658cf12a2e45884996a1623c8ea1b255812a6f96226c478a911a364708af16a1726a8d11da33c9104a9a22dc6c8c71523842c4ed19e19621c2c4a319e2345998a4f84a85c98a1a45b8dd15616e5a86e9425d832cc50ab354478ed18e11e678b93241a22e4b71463246389b18a6b8e5)
(br 99
(k 7 22 0x2bc3a4c315a2e45496a11a4d87490e1d24b8508c31da5d8e508d2942ec438e515a5e8528e51d22f4578d111e30c9f08d36437c608e515a21c6c86098a29c3148d0c53a42e45697a13a3145287b14e4f8539763b4bf0af14a284a30df1d21365689711a3145e9ae17e35cdb09d17221c4884f0be1bc3984d17e2346c85b95a15a4f8a514616e688cf0b52f419467952648e1)
(br 111
(k 8 19 0x558b51ba1722d45783e9462542d4910b5284469a215a22c598d91d24d8970b515e6786e9760952bc518729562f43f89117215e4b8579361425485594e24c678bb32c17a598d11761a24889d0ea0921d48910a25c479ae14223c1ac910a11745b8931ca2543949702b1ca254228fa14224c9f0a126c25ccb06588a17c4990e3a42f4d730c22c4c86b8992ac2dc971461ec4785e92a132528728a51d23649105197a2946c87332c1225e9261725a8a70af2ecbf)
(k 8 20 0xd70bd28c5b8ab14e16e6d87d04095e09b2e4ab0af2ec4385c97a2dc5487914a284d50b516e6182a4a717630cc90e916e3246b97e1922ac3c8d50a32f45d8811322a42fca115a658648ab12e2845f8b515222c26ca315a629ca14221426cd514a27433c769921dc294a7023c69324b70cf30c1aa36c911423b46785507f39426cb709b1a4324a72d42dc5298a1a236c618951962dcb90db1420b11b67694a324618a31d21926786d8951d24e8769724b83785098a29c5a8c916e2bc5c97e15a2fc628d516e15a6789d0ad2f4e130432c394c517623c314ab17a1962c45289d14225c274458991625589b3743546e8c50bd2945093e16a3246e94e0fa1cc568b30fe0fa438a513e5b82f87312e314558b71661fc4486489f1ba2dc870ea166162458fa274488a11b65f84789f17e2f43684f93a1d44488d35cd9))))
(br 111
(br 101
(k 8 20 0x448b3073166498830af1666d8508b131425c950570931c2508c507b14225465294176708ed1623244d93e07b2a4488b130c2f425cc914e17a668619663b430c768952c4314d90db1923e8618d71924f8158451262fca50a134c8f05a8e512a448d93442a45e83e8953845986c8d11065789b09712617cbf1da11236c5996a2946993a14230c7085e90617a648bb0648ca294bf19a3445a97214e36c5e8b50cd0ea29c5a9a21a2254b10db1da334508d312e4d821c891725f84f9661c2528c30db394384d72ac12e6486c90e15c3849f18623c2544f9720ca5289b33c1b44a86c93a314314b319e29c20cd116a6e8588529721ac5a89d136384688ab1ba29c10c518e11725085292636cc7)
(br 103
(k 7 17 0x950c3172388b307134c27cc90b31ec4d88f08d192688518c31362cc528b911e2f4469521921a61065795a344364579722cce1099146364458519a22dc5285189512e2b4a70c51c4324890a52cc479b61b6344b50ad1a23545388f0d92cc618d30950d6294b92ac2e45289b0992b45a87b19224c518bd11e2546e8709665d8e9)
(br 109
(k 7 21 0x5789f1462dc6889b1a62246505794a6488b0ad15e22c5b87114a394508a31a64e82bcbf2cc15cbb0c918a2c4598a13542cc5b99a13616e2c8588da2546886692619a51887095162294af1ca2ec6284285d9422bcb31d23985998617e2a4588bb13a1b23d8890bf1922c49714e15224cb315e1622bcd11ca3a48f0e10ad364668d316217e578568b12ec354992ac17c668499162dc7086490a1d23849d16230cc7)
(br 105
(k 7 20 0xc52947485d94214a448328e928c1cc3a46294a4f84b9360e65387088918a3a4688a32bc294b709705a10c2f8570e23785e89f1421125b8c52cc2dc3249721c2f45d8b323c6186886897a394528618c9314448579763a4538b32e41126b89f1422945386b99a394748ed1361d235cc31322ccab09f1ca344dd0c50de2cc5588b0fa21c4988311a3742f4c30ab29cd5)
(br 93
(k 7 22 0x2b4ab344468b50b12fc6186b8af2a4598559421863145f8a10be6483b48b166354910688da7085f8c91c23b46b94a15e1322ac538e115a1b43b8569a2314851521864a89113e2cc528a12e410e648a51aa2b46289b1ae3b4618689262cc418bd0a119c518b70d1142558e131c748dd)
(br 97
(k 7 20 0x1ba3242f42145e972192388d51ba1fc6691617a3d8388b916e6c8254611326385f8ed0e24d84d96618a2fc6b88d17a2bc5c9521660fa4e8a30ae1663288f12e26c2a45c8970ac3384e9262b42e4992443645e8e51325586a8c919a27c478a309331c4c8d908f3142742d8ae1aa358548992e431495156508e904592a314668b710a18a4b85596615c22c3e98e0b9284671ba2d4314a315e2a4b1)
(br 89
(k 6 19 0x364b91ca28c4d86693e2d45e85c9562fc2f4ad0e131c2fcb70a10e213e5c8af3b42a4dd071162628768c52446b8e9)
(k 8 22 0xbf2e417a2c4488d12fc3f88f12a2843d8668b118a4f9b217e2d44c8a919228420cb929c3246c8458f61aa588dd15a2d44f8a511a578344374b922c5096e08b2e43444195a1fc354a714235c4f81fcbf13e35c468a112e3d85f8652dc27c5c94a7081ae384850d1192508bd1da458630d620c5283d9b26386483d94a374588ad16a3b45e84897e11e688d519a17a364c70971aa709463a40a127c579aa35c3447097e314324709121a25b829cc91ae2fc970c51425287099a1423448f0d116e1f46288912a1ec4198e374749260c73645b85b8498c73747089d3441627099a3147493612635c22cd51ca16c2e4488a51da116274bf1aa5e89713e09935c6a95e1c41ca5f8d10d120c4c8a313e708a10e11422b4c71ba04897a5f89f1ba384d90d50d52f44f8951da2841164a9a228c1e4d916a3746396217a1a26c8a10fa23c588b914624c4b99a3a4ab))))))))
(br 109
(br 114
(k 7 19 0x539ae3345c87d0a72844b8831022c44a80fcd71422b46789f12a1ae388dd264334e10e12cc3647089917228cc50cb18a2bc5c8559b21c25e85e94e2cc9b0cd0dd23c6b86595e2c44f95215a3845e8c11462743849712a2a44c8b10e112e578a70b91aa384588ad14e508bb2dc32c668951463846b86692e2942e4bb0cd2bcc3)
(k 8 28 0x1c2638730c72a44b89d0ea1c22ec4e8af14e2fcb71162842843a46b8de184678749ba1d2388ab19623c3a4631063446289905895611e3146894a2e4ed0873543b4558af1262245e8dd22c3b4b718e3246198207096e428691ae31c598a317a2bc5d8ab1423744988d15230c4789f0b71822cc478304af25c28c770bd0d24184b90211e498a13b41cc4e8551ba31c6b88f13627c5b9961426a850972324cd0768cf17e6084488f19e748b31161d25b862850966254428709022bc4c8650e1374688791122aca3085354304304c511235467922095304628dd1162dc6a8c925c3a46297212a384c734c196708c519a3546387092e27c5b8bb11e14a14e5c86a9a626c468a13a429cc31a22fcd9))
(br 107
(br 116
(k 7 19 0xbd29c4b89d19c5a87915e2b4344254678bd29c234b315e15e4b89d162608ab0c11622045186d0ae1da338d515627c4e8af31c20c20c5383b3646a82495e2ac9b0b5264284930d12fc1724e8b52dc11a478c10af2b44a8ab0c724c2546092e17e5c84b9322dcd3)
(k 8 28 0x7284685c99e2244a9c2176588d31ba2cc5e8c93042146e8709b206c7687b0d4338418af0c12cc558e221c0a5394c112e19c5f8c530c30ca706c9824783045f8b31922e46288f1ba528c31da384588ab2844f8930c515630c498bb1a62cc384608a1162728cf0b10b13146e8b313a384ed19a518728b514e126618ab0b533c5e85711a26c2ec25cb11a63445c9da06f116076368dd214509c20d3384c90d117a324af0ed314314698b52fc6695a146304698bb1862b45e8d106195a2f45c8831461464988f0ad27428c9f0b9374e50ad1a6768ab2642c4618dd1c22d4374579823646996e1162cc5386288d3644d88f16a3b42f4528991422ace507b0993b4708dd1622e4bb0e524c3b47098e1da394d30d93241427299a65824c2b4bb13a2d43f8e114233c448ab0cf26c4f8cb394628c311a2dc384dd1922ccd5))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 8 23 0x438e918a24c4f86089f17e0ec258bb08726c358c5116678508631022a44386d13e22c910cf13622c4986d0cf27c7315e136304458499422bcdd0608bf18a22ccf15e538438609922345e8a72cc166568a31d21ac950e915a2145389130c1cc4f8628b117e6586291a33c33cc10cb1824d895186528408b117627c27cc511618a658658e92fc3a4770de17e5986495e19e5186294e1ba368579521960ea148632f432c748a924c2b4428c11264692e1d214a6084b0fe25c4985f16226c458cb31c3a42d49f0ee24c588c314e2543a4314c11622484f932122508c911626cab)
(k 8 23 0x6685a95e14e32c4c98a2e45f85488508124c21cd93543142444f97e3545486691e2aca50af254334558b91622fc3a87d1322344a8af1262d4b709f12a2fc5492e18a176408d112a25c668a117e5682c4831023545586b12618c4b86290e2e4538770872540ec8f08932cc70b114a1722fc3b9261cc5685c8ad1124284792e1624f8af0d511a2bc9b09b1825399e7488b16637416e58895152304688810fe2ec6c86a94e1ba0f21ba5d97a364518c314e2fc970d916a3346e95e3243346e8a11a22c46c8c914e354a504a95a0ae5b8689ba17a5f8439aa2d46c84f94e598568539b22cc498dd0b70b70ba568c92841823b84713e29c5493614e2dcaf33ce1)))
(br 103
(br 116
(k 7 20 0x7d16e24ccd0ce23c5484d8bb192132588b315a30ce50618a92843998e1021526a8b3132324394b12bc394649a21da19a378a11922fc588c31a2608648c30de20c6e8bf1a22845186d16e23c5986715227c5794e1862946e89b10a1364e875132182398af23417e4e87295225c578b113e29ccb)
(k 8 27 0x5c87513e1aa618709561c25886b17e10e41832ce13243548d11e6c8a305097e0b3364e11961965c84595630c529da0649da4e8dd0f61ac588d11aa19c458b32d4578931361ba32424ccb11615e5886c8cb05f324870af2943746584e992294a10b11b2224ab0af192628114d11564d8648ab1b21dc4992e15e568648a916226c358648a5284498772fc2d4548a315a344c33941365f8c315a2946a88b0591922b4e110e13628c6488b3b4324a70ed2e4294d115e60826ce115216c558830c12e43d8a312a284394cb11e2fc598d11863246a8d90a9182294304a112e1cc5588f095324518c33b4394b51ba5d8364ed18226c688af0ee2c46a8bb2f42a4608e514214a688d91622e4648e131c126608ad10a1d46a8bb04b94e1b24e8a91621264d85595e0c12a46f18a18230c338da2042046a94215a0b2579067082dc931866e8a316a2f4cd))
(br 101
(br 118
(k 7 19 0x18e1aa2b4588f20f2688529b214a7485292614a22c990ab2cc1a2558d515a10e4693a1b22b4609c21b21b24b89109731cb90e11225186c8e10ab344748950972e4af0528b916e6c93e1b2274274b914a1b25787313628c5d8e52fc2641cc931d2234588bd1462ac6296a1ca2d4c3)
(k 8 24 0x1e45b86713a314489b22b45f8d112606716a2f42e4b71ba25c2547b14208d27c508bb0f63744b94a14a4783c84d91e3744b9267484e87512e5f8c315a668d511628c2741d4af0cd29c334911162a44489f10e26421c4f8c30bb2344a8a514e334559b219a25cb70ab2fce10b50fa3343f84984787d324870a12dc4186488f19a2545d95e0a135466936083274c30d51d2274618b711e5f8408d90792f430c990c513a30cc9089354970e91a230c244bd15a2dcb30e917e3442bc4b9863545094a1d23146c861875324568b714208924c649aa559ca0ad3945e8e108d334508648cd24c5c84b98a3446e9821aa3445e8971ba3842244c8ab17e384438971ca1c24e870972748314e91a22fc528d917a374708e61d2264b50d51564d98e0b50ce638a51a23746488b15a2ec608cd146354b1))
(br 99
(k 8 21 0xb90c11aa2e4c90ca2c4628bd0c937430c5986f2dc16e6e8c326c26c5397e1ba324ab0c91ba1365b8b91822fca13946c8b512e0bf2bc5d8d51ba1a4244c319a23419c26cbf3644784586c9762648316a17e3446e88f16a5486e8c317e2acb30d925c2dc688dd304364609727682f82286316623c91042892618b712a3645084c97213a2bc8d0d925c394870930af354438468b61ac5089f18a2ac5b8bb334274b506f08a2b423cc316a11a5385a86f14e578488bb1424c992748e1)
(br 97
(k 8 20 0x2d4354cd1822c44c8609761825b86c8c11662acaf3841c26a93e2fc364538d51762f45088715e2b414e3642f95e344508a53040a517cd923c4c89f0d92dc5f9d21b25485b8d50b61a25784e8c219a5d8668d528c3347f0ca204488b51722aced1161662ac5c8a50bd14a2cc2f8bf1367486c8599a22fc4d8a917a1c49d06c9d2136628e11261464e8f615a314688b9136172528bd2642fc17ce913a4b84b8991663b45f8a713a5b85687097a608384c113a1a43049715e294628bd334e5)
(br 95
(k 8 21 0xab15e2ec378d505988b16e628599aa2845c87099a2ec538c9152294c111e3444e8d90c10609263243d87d14e708a513e19c478bd13a1260c6274589563645788f16a0750f2294b926c0f27093e2ecd50e118a3744d8d517a2bca30ab06515624ce11461366c86e9520fa5985c8c123c3349513a5b9ca0a1364688dd0729aa558a90ee2542746c8599521e4a306a9b22cc708ab2dc22c5587b0ee2945489513a5c86c8b11763146e95a1b21466e8e11261ec5c8a5264ed09b15623c3d89d12228c6e8a910e384688244c5136384768a91a21662a4688e5284cd0ab2bc588294c50fe394538529a22e44b8e11522c4c106899a394478728fa37454976264e9)
(br 118
(k 8 18 0x334172709822644f8930d53943e8d90748d1304728d928c374950830fa2548d0b91c23746c8419a24d8628e51c23a46e89b17a2544e8d92ac1d221c7288530414229cc10971826485e8a623c5289f3642e4a914618213614c4b9d220c4f8a30fa6682bcc1314364284cd1823145589315a6a96609b394578428728b62c43b9821ca4e822ce517a1ca57885126098588e11823446a99a1560d126c790ab25c284c914e27c1e46499a6c86c8b314a3a46e8e12a4334274c11ca384548dd1b2354a32dc0c92142dc9d1261fccd1b23944f8648d91ca3e84f8d115a264358b714e2c4e10e51c2558dd0cd1b2374b50b51a23346e9361823a42dccd1262644689f12a16e728d91ba578668ab15e2a4708c118a274728dd294bb)
(k 8 23 0xc115e334c51721565386690e3743146e8ad2dc6886c93227c126608a309916227cc50932cc314af1b209310a6e8af13629c5a8cd146254d113a1563846c8c113a6a8518b30d93546e89d2f43443e8ad13a374609421aa1f44786a936294598a713e3845187095a254558b717a17a608dd0990832bc5e8c91ba628688dd284bb1227287284b8dd0fe3941ac893342f49d162324508d114a1a220425c528a30be20cbd14e264588a13641ca2bc518831122445a89d162608e11b21366882bc9b0ab15e468d13342945a8d91623846e89714e3949f09f11a344708669563646484994a2c4c50e51b2274b70d90693345a8c914a384628a72e42d4669aa598728c91c21c22d48708f3346e8648dd1c2284a703596a3846e8ce17a3646e8e11823249706c96a3346e8d11c24f8648d92643946c8c919a26caf09f1b23446e96e1aa334648a91ba394a52ece9)))))))))))))),
(br 118
(br 114
(k 7 21 0xbf15e2e4708b70b7364324cf1820d118223c638cd2dc528b517e2a46b8df19e4d87098a1ae24c678d51a231c6f88318a2f4a30489723846086091a33c6496614a2f46b8b50c624c598c11b2344518bf32c2b45883794a384358c912a2fc3449f16a1926787098a2dc2bc498b526cbb0639263841dccb15e2a4384bd16a334648cf14e618ab)
(br 111
(k 8 26 0x4386191e1a65088b0961460ca618e915e5c8314a124c17c4990a1961b4750498a117c698bd2b413a5f9b2196418508b90fe23c498d935417223c6d29c36c5086d11e4d8508fa3864f8538b510e3545489b0ea20c5e89314627c569c618a2a4569760da38cb70d30bf3146a8b10de38c4f89d1723647494a1622dc5e8831922b44684f9261bc4d8e31aa3146688f1b62a46b8a31d21fc970c31b625c5f88316e2a46c8cd0c62e44f86691a19a6b8e92cc3a4214b11b22e4418bb19626c0c86b17a2d46a98e0a117e28cb910a2dc378cd1ae26c26cc90af34c4185293e2ec284c50c519a354518e31b227c930cd1a66d8a91d23d8ab)
(br 108
(k 8 32 0x33c588748c119e2543d8dd14e5d8a909b24434c9d1ce13639c5d96a1262b46e8291ce1845a82f1522446a89d294304508e71aa2b47089721c33c730952e45185389b06d34c548b11aa294488470de20c738971c2638d10dd1ce33c0b84b0f2214218d30e621c228c70da25c2d89b0cf354098c91521aa264ad0cf2ec1f4b11a25f86387b19e28c538d12f43045e8831320a92845f89915a648d118e23c7489f1ce5b83387091628c348639a639c22c7397e146408bb0ad30439c6a8c12e42545193a15a528e913e5984b8bf0b92b46088d11e2942b899099254368d31d22c417cbb10611e28cb516e344cb0830f6668ab)
(br 105
(k 8 32 0x16a568d70fe1ec638569661947187d0d72146d8950ee16631c678dd16a38c6b87f28c2148d10e1c6668bf0e329c1ae568b31c636c5393e19e38cc50bb09e0e43588719a2d44f85518e38c54895294314438e32c45786d0a114a2c4518c717e38ccb0b317a2045288d1421c63f8770bd23c2945117e2bc5a8c70bd126284579ba29c244b10a336c6686d264284668a516a1a46586590a2bc588a718a7484287b32405f39c9f18a33c5084f976056284a711a17a4d8b309b37428c568a511a29c5898e0be2b4648b1214214538833a41dc439b6608ab)
(br 85
(k 1 0 0x0)
(br 102
(k 7 30 0x851021aa5083b1b62e40286510e0d42f8bd1a239c9d1320ac2ecbf0a324c28ce109a18417ce98b305e2044c8a51aa0ac7489b0c21345518a2d44f82045d8593a45b8a70ea21c6184392a2f4628e70d52642cc9316a2946d8d11725784d8269663a4508550e929423c750b321c27c811621063b8d10a12a44c8b90b93542ecc504529c518509ce608578d11c2638e3)
(k 8 29 0x38c39cb10d73442c4bf0ad234538589321ac4a86b9d233c4d8831aa1226e83a49319622cb90cb2f438c4c8b91d25786e8d12ec3a4498e717a26c6a8c31c62ec4188719e374b531c708638b11aa064248e11ba344628bd1462bc970f22a4508c913a17238c658e111e2cc2f4dd16e1c24f84f9321423a46d0cb2c4294830c716e25ce70c71666a82d8cf1d238c2685308239c588991aa384c90e319615a4d96a1c6354638b112239c6e88f18a264a70a11ba2dc708c717a3a47395216e31cd10658e31a23745b9ce17c5888d16a314748e11aa33ca309b0e125c648a119620c7184f9ce3446e9761426d8324469361667089917220c638a51aa14a7184199639c2e4d10e916623c1f8d117a2e4db2bcc1)))))))
(br 116
(br 114
(k 8 29 0x1ba334578678d12843b8b909b1922bc6e8cd14e498678aa1ec4187f11a2b4588911d617671856916142518688cf15e3345289d146598499523142845987b10220c4884c99a3ac5d87d14e304518b918a6385a9b20d615e668cf162244418589b22d45d8c70c7264364a71a22cc7196e16e2d4234c913238c4488f17629c3b8d10b52943ac6687714a1e8668d1204192538991ec294a905a96e6286484799a274758c51125e8d932c2f4688c50af2442bc9514626c2bcb30bd1065485e95a3042bcc90ea0fa6c8c730c14e25c4e83932c6e89b13e314598af12630424cb9176172638d51625f8ab)
(br 108
(k 8 28 0x3e8971ba2944086194e1b62f48d0bd1ec2d49306e94e2745b8d30dd1ae5a8de0339ae618d316a36c5b85b22424c5b9620bd2dc498a51ba36830cbd254598538c317a62826cbd2646a85c8d731c3744d95a1ae1cc528a31723ac298db16e2ec4c85b90225c3885b8ee32c568d50d731c2dcb30d316a628dd27c2dc30cd71a613a6a8db16231c2d43687d254354bb06d0f22743d0c71a62d48d09d2a417c3c97a18e568629ba18a294cb23c2945a8bd13228c4a89d15a314d10b7334738ab)
(br 105
(k 8 23 0x752a4354588b50d61fc568e71c2638549361e43045a8d50fe35c2c8b917e264a70a72143842fcc127c13c5894a0da24c5c89b1862246a8b122c354db0491b620c5889912629c24c8b14a32c5c98a1526683d8a71061866a8bf11e1a46386a8ee15a284608a5112468639161726d85096e15a214b10b12bccf0e715e334448b513e33c39ca919615a508248cf16a2a4568f6102254b90cf2dc27cc11b65d87384496a3346183f1262fc2246b0a51fc35cad0ee2ec588c51d6688ab)
(br 102
(k 8 27 0xd1274378e7172166248850fa324274659320ac388470c213a628e10aa24c26c648e111a2fc688eb1663147388330413a658bd13226c368a919e1540a8511a22244b8b31c20ac4196e17e12e254508c113e354bb18a32c6e87b0c52cc1844f8431ba2842e8c90d22cc6a99e5782dc9d1c23045f94613a13a658eb0fa39c5d8b719e26c2a85106a9323145b8dd1c21c4af09b0e2244708a918a2645f8d11842bc5e8bb2842dc5f8511ba2a46a9463247f0af1665a8e307195e32c70875126638ab)
(br 99
(k 8 30 0x14e1c43a893284488eb3543acc908539c1b4b70f615e4a8324af264254cb05f1d662824c6288d1b6588a713238c7d12e0fa284649ae1ae4f82f88b2e41742e4cf0eb1ae4689f0de1f4618b712432c354b31421d44f8990fa2242bc458b916e17c3a9c6116538c91cf092478951b65a8628b92fc3247186f1021c639c4c8c92bc6789517236c1695a15e39c6b89515a0d2678588e71f4448568ea2e44f8bf09f3146d98217e33c478b71aa264a90d52ec708ab)
(k 8 33 0x508c91aa15a5d8658c916e3f86d94616a2cc9309b2c43743c8a71722b49907730c2bc2ccd53142345199e18a1bc5d8b90ea2844c8cb1ba33c538a316a5e8678b913230c4f87f1922dc9709918627c388b714e5f9d614e3745c88f102354678b302a35c468a30de30c488b51621ae3546d86d11a3382b18a2742c8e71c627c658e129428c5f8e713e2343688f0d52841583f12a1843f8ad16a35c5b8b134432c0ea3c99e284568a518620c688dd1aa3143f89112e2d4308e31ae39c708a32a45588b07d17a2241243682b08230c3e8468c2194568950d725c26cc933c6e8368eb2741f4db0d11ba5d8469261363746b9520c91ae5e85f20433c6b96219230ce30bd1b638c831c219238c6b85f15a27c4e8bb172738b318a1c61c6568e711229c2c4d713e0ae3285688d33c2d42f4cf1f44a85e9ba17a35c569d60c21bcdb0eb314af0af10a2c44e8ad1c633c5489b1d63746d83a91a1a26b97e2acc1))))))
(br 114
(br 111
(k 7 23 0xb71ce24c508dd18a1ce658659061c64d87184b8b92643c8a903e32c4e84c9361c6378bb30c4f85c9aa1ba678508cf0cf3143a89d1523541e4b914a1265e8508f61aa408629062c4284a71ba648328931ba33c478468d61aa4a8810fe1e4628ad13a2a453849996192518b7172688528c519e30c6a9b614e324518af0892fc568970a32e44d8478a52ec35c6d8d12045b83f966708ab)
(br 106
(k 7 21 0x930b92dc6b88712a1b64586d9b223c5884597e1c6648c709708d15e294b519a15e648c70de18c5e8bf1ae658658a933c2f46d89514a2fc2f47510e2644786d9ae1fc548a718e33c9b0a719e31c2bccb0f23245c8c13441c4688490c638c4d8a716e5d84a8c110e2a45a8990822344d85f9722dc5087715a274688a5384758ab)
(br 101
(br 85
(k 1 0 0x0)
(br 54
(k 5 14 0x14a2341d4e71b633c628518c515e648344c92742b45297a1c65b8d90a7334758c3)
(k 8 27 0x348c71ae2643985712a2bc5b8cf15236439c5e94638c5f8c918203a2b4264b51ae006578d10e72240747903f28c2bcc90de1865385698e18635c3799a19a6083e8d72341f46797e0fa7183e8730de25cbd1d61c86b8a519e38c24cc91a22dc518eb2843045191e1420f6578b510619c6485791e2942dc618de19a3489308d1dc30cbf08b18667864867986518378bd15e1dc718cf17e23c5a8791923f8528cd31c2b4294a10ee19a4c8d919e2d4d709d166294678c513236c568b719a31ce71d62880e48d1522f45f8518bd32430c4f08d3641ce598c50c238c9115a284638eb0910fa16e668771d64e8458cf1a2224508a70ae3ac6096a19e36c568b710638c7584b1b2578a61c612e38cc90f62843b85a94a39c4784888914a5985699e18639cd11b614a638d702b91a3145a98215a30c5b8b512229c6d9b23ac8703488d3247585396a2f4284a50eb31c33cbf0b535cbb)))
(br 85
(k 1 0 0x0)
(br 91
(k 7 30 0x284af0fa304488630ba1fc4581d15229c5a8c30f62742044e8db0c622c3f87d1b233c578c33144a85791e3341a44086d93229ce70c13742c44d8e709b344458af1b217c6187d1525c86d8791523646188f2b436c1ece719a2445a8d90f2374bd0651ce2a4458b50d62343f89511e182678c51ba1ec5897e15a17a6e8c30bd36c4a8a90fe21c468c719e334b30c31722cc6d88b19a2a45a87b11e29c3c8a3142708eb0bf1b6364488c71863ace3)
(br 76
(k 7 24 0x538689762cc718c30e12344586895a1a22f4770a72042f46e9723242ec718ad1924f8608e723c6685089317a1d46d8c111a27c1c4dd11e05c4d84999a20c538599b228cd70c31b62346e8d917a2c4528c91825a86e89317a2ec378a51b61ec478b119a384c70e71b635c478bd1623743a8d11922ec6693a0b928c618ad18e23c6886d9ce2d4668d71923f8708db18618c638bb13629c6c8c9162578eb)
(br 96
(k 7 18 0x24c4d8d11ba1767385198a0a5344830a538c35c35c8d0c25e8739720d935c5187519a39c718b930c30c7186918e2ec5e89f19e3745f88d324324718691b20fa5e89f162598308950a330c738c514a35c5c8ad19a7086286294623c4b8b30f618c4f9b615a39c7187519a30c5c86b13e13e6d8d11c22cc6b82b2a4758b5)
(k 8 27 0x224419862f45c88b18a3445886199e2a4498d90b11a22a4458d92cc344dd0cf1863acb50588ee20c59865142638468c71162a4628b5162718498bd15e274708a116a33c758dd13e6b8248e719e2d4458c71ae3ac8f2b41587514e3242cc5f8c506c9025e85c9c20f65088715a35c35c628e71c21c235cb91a20be6384097a6182e46b87707e4588d14a274378bd14229cdd0d71c23745e89d2c42046c8c317e3246299e116324538a918a26ce305e9862c42048b0f220c4686294218a4b8589ba14a678b31ae38cdb1d65186d8d10d63ac298c50da3844d8e30ea3245f8a717a234cd))))))))
(br 112
(br 108
(k 7 27 0x19e2c4608ad0950be23c718810b22443a96636c2cc5690e166528990d712e5185c9361ae648518b31626f86588b0cf37c6b9521662a44c8a50be5d84d8c32f436c598c318224c228991466285696a1822ec38cbd05933c508d313616a6b8df1b64f8658df162294378d3132224478bb13e38c5a8bd29c27453887334738ab)
(br 102
(k 7 21 0x33c33c9318637418cc510e28c32c33cc110e1945b8b51a64a84d8a612632c7b04a90a6a84e91e18629c5a8bf2f4214628b119e30c6495a16a132538c51622f4378771d6234479421321ec468c313629c588930770e626ccf16a314af0dd3441265e8d116a25cdf08914625c358c510e2dc578c336c718ab)
(br 96
(k 7 21 0x658ad27c24cbf1a635c39ca316e30c24caf17211a2b43b8b91662a439c750c62946a85f92e2743c8c338c2bc458d317e2cc568a31ae5884989f1ae1965184312a38c3c8b709121438cb10a31f41f44a8b116e38cb305791625cad1d6374c50bf10a2bc2a8811962e4618d70492b46499e05f33c2b4bf1ce27c318b71ae1ce35c569960fa598b906316e628dd2ec6f8ab)
(br 85
(k 1 0 0x0)
(br 98
(k 5 19 0x18638c4a8b31ce2ec25cbd1ae2fc4d87b19e24c6889f1b632c45899)
(br 93
(k 6 21 0xaf16e29c4b89f1522f4688b514a35c294cf1723242d45e82919230c3a89717235c930f21d64e8538a51ae2b43acb732c32ce70678cb17e1f4649be428dd)
(k 8 24 0xdd2b436cbd17e2142b4b119235c1125e8cf1ae38cb710e16e284770bd3544985b8d530c2445e89332c294568d119230c6a9461ae294a70c9196284498bd17e3446d8a71ae549a62e44b86588919226c294a914e2fc2fc950a72dc2fc648fe0e64c8538cf2e42e4d50d50d53445b8a52c42bc5891e0cb36c678ad17e2c42fcd51262e4b30cb17e2c415caf1022cc3a86f1ce1a25684096e5e9be0952cc718bf19e18633cb10cb264528679723242445889f17e2b46e8c9092548678871622b45f95e1663246a8df17e204508e315a5e83389f0ea2f45788f17e1fc5692e7585f8950df27c27cb30f237434c6f93a14e4386e94a1aa38c5b96213e4c85389f1c46485397239c2547195a15a37cd10328d51ba698ad0e639ca90df35c3546e8e31ce2bc5c91613e344498fe36cb5)))))))
(br 110
(br 85
(k 1 0 0x0)
(br 117
(k 7 21 0x568c31821824c8cb11e2d42bc750752dc5c8b30fa28c668bf0990772cc5f87f13a2bc4d8a736c32c2845498e36c5f8d11461425986892216e668b909d2d49f09f1966c83a8db19a2846c8a9166528598931b22a4628a11463546d8af172588548991262c45083f92e13e1fc5f8b11d427cd10973645a8c518229cbd)
(k 8 30 0xe71c619a6d85799623c6a8d719e1ec4d8670cd132308a50e71624a85794e0ad39c3111a3145088b0f20cf38c518a119a23c6b86490e2b438c9f1263142c42c4c519a2846b9661262c44d8c91fc38c9514e07f0a6254b112630c5988f18a3246788332c1624d8a71961f44988f344df0e71c64885797e16619c6187b11a2e4658599323146b86f94e3545f89115e36c5498e1b65e85c8990af1462fce313e0bf27c5998a0bf38c9505096e688628bf24427ca91ae2b4618c717a36cd309516e0a41e8b913629432cb11461c6668679a62b438c5985b136618d506f9a24385193e2f45f89111631c31c668af0f638ce71b65a830c4c8d717e32c5685196a1c46a8b10bd324e70e72bc4387b1a62344d8c51be6086585398e28c548bf05f8ce4d85f90a33c28c5692e19633c6683d1c629c9d0a71c62a48b0df14625c638c51f438c5f9221322b44308d2e41c45c8b130c37c8f0e32f4698b518239cd9)))
(br 108
(br 115
(k 1 0 0x0)
(br 85
(k 1 0 0x0)
(br 105
(k 5 17 0xcb1ae0d4688b117e234648d50762e4618bd19e23c568db)
(br 78
(k 8 30 0xa70a611e618d51423144a86b16620c4987d0932c46d86791a26c6486a8db264eb04297e3542486b05622c348c10ea2b4628de1d633c6a8991822546293e14e6b8d114a25c5e8a30c3146192458950f22044688f1260e43b8990c933c3787b1b61666a86d8d526c21c5c94e27c2c4bd10617a2e45894a1862dc538bd0e227cd70bd142689be18a2b43243d96e25c538b10ea26c5289312a36c6a8c10c5284689c619e1dc1485d1422646b89f18a26c688b314a3246a9bd0bf38c5c8bd18636cb5)
(k 8 27 0x36c718890de1643e95a2543acbd14e31c16e758a71b6628930eb2c431c264eb28438c6387b1022f45988312a314508cb37c284759a20bd2dc628c712e32cd70d118a37c658d706631c448a712a2f48f0c51be3444d8d717a2546398619613e2dc619be24c6b8c717636c5f9721a23accf1e417a718a50b708a2b4eb0df1c42dc5e8be1d638c930a13543acdb19e1aa1d6628a530c25c354eb19e3446392a0b71aa264659d64285b8d51364f85b8658c337c5189b1ae21cb905698a2cc468bb19e29c718c332412a2dc5c9be0fc1c8d519233c6d8ad13e23c4289b1863683e8ad1c632c648d71862e4678d52fc6705f8f25a8628b514a21c4a8d514e32c6b8cf11e30c4489f17237cc10c50e335c4a8971a22c4198bd1aa36c5b87511e30c508b90c51aa2946589915a36c4389b097136264bf0a524c2fce30e316e2f43b9ae0b735c8308112e294c90e314a2e4a70b914224cd137c2545e99e3348b)))))
(br 106
(br 117
(k 8 28 0x11237c2a4c70bb184198830d71bc37cb10df2142dc911a61425e86583996634c6f92a16635c8d0a91ae5a8448c71764b85a94a13e4d85a99a1122ec4a93219a6185a8b719a2c46387717a16e4f84c92e18e4795a17a31c548b71ec13e4388f0ce2242dc591020e4418cd17a31c61863932538638d31762443d8490af2dc528650892845384b98662849879192294548c316610c468731122744784790612231c5988f12a5086f344558124bb1963146986d0bb17c3a8990e712232c5388313e1b4bd19218a264648611962244f95a334548ab16e25c7f)
(k 8 34 0x294af34c49818c5d95e2dc5385399217659899152314679821825e8ab38c4f88f16a35c5f8b1095172344698d70792cc2849b0d11c62e45497619e21ca70b910e5a82a4bb294294628b51425885c85797624c4d897186294598892fc2e4628d114a648718bb27c2c4598bf0ca21c4689f1a20bc538bb36c559be1a62dc5c89f1a22f4548b511e29c588bf18a33c9109d1b626c5784316e24464835c358a1344c10b90952cc5b8af0e2294498cf15222cd309f0da1dc588930b2074dc89712208c3486b06a20c548db10e35c1d4b317e1a64e85494e3142cc6d8a71065e86999e0e65b9762ace706f1ce254618ab13e2f44b8d71b6284468b532c136738a917e324598c51161444e8650ee21c3989f156234688a116225c6b8b517636c7195a1ce09917a7397627c648ad1422ac598bf19e35c618a511a36c1ec6d8ab10225c4f8a137c5a8e3334284618db13e29c5a8d115633cc7))
(br 104
(br 117
(k 7 27 0xa71247186d12a2f41ce5e8c91a6518628cf24429c8d0df28429c8f09f1d43f8c706f8ce5d8649521b6438c314a1be0c61941f8a12bc6388718a34c518bb11e30cad0af1b633c738bd11e34c52843186244438d21b631c538a311e30c739320e728cb315617a2bc718cf1b613e468c31322cc6f8ab3041e43a8bb11233c548c307e31c648b31565f8114c1156224cd)
(k 8 28 0xc53045b85093e16e3b86394e2344e8730c934c1f43994632c2dc6292a1a64385b97a7185b8d72c44c8cd17e2ac478a904389916e4486b0b71b43a8c508113a5084e8649024d84d8731061e81ccb11f4136318b715215c3586518a1246913e1124986495a1fc36c5e91e19214e2d4af17222c328518fa23c3799e1126b82e4d31ae2845a8cf1262642e4bd38c22c5086712663869889334559be1ae34c5a8cf0da0ec418c917e2ec658ab11e2a44e96615e18e608a31962f45f8cf1562a4a50a311215e2944f88b14e1e4d306d1d43f85f8b331c3047d06094a16e29cbd1ae324a10c11465486993a31429c8703f9a61bc4a8c132c18e5b9361165885b93204534c4d8b118a1fc4e99a0c72fc538b10ae1345c8a915e0ec1dc8b18a2644d88316635c9319e2ace7))
(br 102
(k 8 31 0x1466785f0d62146b8699922dc5389115e2745d8b10bd0d3146284438bd29c4c8d71022e4568af1626082dcc11461b49718a0bb29c5e8549322c4678c530c0f462825902164618d71322d43999617a13e2f4228851061fc3d85d12232ca71623146b8af23c559ce36c598bf11a294073114b715a2d4498c51662c4618a51922f44c8550c5045126538bf1662dc648cb0db1963245e87d2344c8c3304559d60cf1ce2fc468d719229c4a8b70a136cd31862acdf07395e638e3)
(br 100
(br 85
(k 1 0 0x0)
(br 117
(k 7 20 0xcb1a60c26d86997235c2e4df0e30ad39c810c722431c670bd2ec1d47189127421c950bd1be1762489f1ae1b47185f1f432c6b8db18e38cb505f1a6234b30490ea39c519321be2a45e8d717638c6392e0df17c7197e09739c4e8d715e2fc6f8a31662ecb70af0952dc6b8d316639cc5)
(br 89
(k 5 16 0xb50ad34c5c87115e1944c8cb16e2fc6087d11a2ec528d7)
(k 8 27 0x12e2b45288b16a09e16e5e83d12e29c4985f17e19c678bb31c19c9f0cf16e2243c8c513e2b44593a1cc2342dc9f19633cd338c578990411621626586d8a61944f8cf14624c5a8a90d30fa22c4c8a5162628458db22425cc30db176418b70cf1862248103f1a65e86785319620c4f8bb0da5c84b88919e34c3d8a51761d4518a926c15c26ccf0a124c518c31a61945c8b117a5685e84593a29c388751026b85e89b0aa2844998e18a35c3e8b913228c2a4630da31c4988b0ad2f4538b72fcdf0638ea26c2a4e313e17a538458aa19c27c950a30d331ccf09f1f4254b717226436caf0459c633c9106117a154488b919e1f44c8af196448448c713e2644d8bd16c152638db0ba1ec5c89113630c578cb0fa2646990a18e2bcb107515a2bc1c8651222e46787d136264930e319e2c42d86715e2e46d96a16e398638c313638c4a8730ce32c5c8cf1324b85397e314e7))))
(br 98
(k 8 27 0xd2658b927c4e84199e2cc3f8b11ae1825685896a2dc34c7d0b107d34c8538c24c5686094627c6b8b119e1f44d8a916e5f8718d7162204428651662745c8bf1a65e8c311e2bc264518679022f4448cb1ae14a698328992cc30c7d0c31524386997619e5789f0bd2dc28c6189f1765c8518cb1a62cc5c8a92c4df14e24431c528b11b627c508a913a081142294db1762fc499be13a5c85d9322bc538274569962245089f0bf31c6f8b111e29c6b8af3041e44e8bd08611c2284b15a1b6458bf1ae23c2d8670fe33c578bb1122945398673824cc71c61be678a706d1362945a94614a5d85895e1c62c4950a52cc234254cf1ae1745096e1c661828c419be10c468a70fa38cbd0b11ae2f4619a6758ab)
(br 96
(k 8 30 0x24c9f1062b4348790b622c488a311217a6b8990a92ec4b8b50c327415a619622fc2a4538c71622d418c950a930c2c44909d2643e84f976659ce13e5c831ce72bc4689b19e1722fc234db1321327386d1622f4518639522cc39cb7176176538508db1ce2a4438b709e29c4c8c71722ecc308d1ce4b8568b726c2ec9d03e8be2344986d1426986d8bf1862a4388d3136679c61b61a6738bd15e26c7186992630c23c4a88d1362bc6d8a51ae27c4999e15e39c4f9720a932c698a516a2f4418c31ae538588791b626c718a71724c828cd717234c718c31ce1e4b73ac558df)
(br 117
(k 8 27 0x18632c7385a9ae16e6d8bf0b538c38c8106b9c65086d8e31a6518468c71fc1be679261c61c62fccf1a636c950b918e4c8448911422344a899102218678b51b64d8638bb1b6568678e31b6154508d315e244a505b99e1ec658c71c628c618da0ce4388f0e31965982ecb91c61fc7383d9ae2b42fcc311e264598539b626c2e4a51a64e85a8cf10e2444d8c71a61724a8e714a36c6b84910223c5f8b31325486f86389f32c33ca90d22b4738810a913e5f828ccb23437cb30ad26c2b45093215a6d833cdf1965d83f8df18e26c970569b637caf0b90df39c4f8931b65397a176196678bd1421445c8738cf0da204538fe18c39cc316638c6d8d70c718636c6791a19631c8f10a29439c39cb30cb38c5c87b0b336c5a8a717a6f89b1a617236c38cd70c62cc6f8c328c39c518bd18e4b86f8af17a32c678d71325f82fcdf1ce1764788714626c698931ae1967195a588ab)
(br 115
(k 8 27 0x1a633c5b89b1c631c204af0d723c6d8678e31b63f82b4990cf204528db0d338c30c679062fcb90c71c636c8b05291216a7189d1b635c6792219e19e6f8c711e348ab0df1a631c6588f1564f84e8bb18e5886192e1c633c5f86913e2c45d8ea0b709b2b46183f946186278651660ac398b534c5f8a913e35c718518b533c34cbb0910b7146508810aa15a618b513e1ec5f8a91766389716227434c5c8b30d333c3687b1522b45a85698e2fcdf1565e8678a919631c6f8c31621b4418d712e2ac9302dc7534ca7)
(br 109
(k 2 2 0x5c8ad)
(br 88
(k 5 19 0x5e8c338c508cb10e6f89116e35c38cad0d22a4638b51462ac4d8cf)
(k 8 32 0x851ae2ec34caf1261862b4cb15611238c618bf0619c62fc4085d19e2bc3e9161be6586f94619e3a85c96e23c5385192e18e4d86f96a27c5597a1be17e5e8bb156196568176718b91565e8cb1661f4d705e9ae2fc659021a65a8264df30c1c66f8d31662ac4d89f0fa29c1a8bb18e3c8638d71c432c7504e0ec6787a1721a6658ad0e2186368861c61565f8cb16a27c5987519e1c6638d71a42f45d8b51ae2ac4b8a314a33c699220bd2fc2f4cb156122618719ae1c65d86f99e3283383f8e30e6084458970d61f42287511e2e44f8c71365e84f87a1c4538a310a34c488af15a33c558b72840c737cc305089f0ea6f9962bc4d86d14e1965d86f96e0c737cb50df33c1686f9a6244598ab0e24a838c2b87711e25c4f8b70f60a45984116a2945383d9962046789b2f4578ad1220f4558bb1a64e86f8cb1261545d8c719e17e4e8d315635ca9))))))))))))))))),
(br 113
(br 117
(k 8 22 0x5398212cb10c12fc3387115617e0f23a8b11366f87685f9be26c558f617e18a5891e17a2bc4b8450fe364508670e231c408ab20c30c678af18e488d70952ec6486b8b517e17e528df16229c578ed28c2e4518c91864f86c84e98a33c6f8b310e2947688d15e5b8578d916e37c768a11321923845188316e27cbf176136628608c516e4785f96a1a24882d8a115e6b85785297a3b45c8c916a6395a1be27c7685899e2a437c7694215e2fc7695a15a2e4c70ee11a5384096e30ccb)
(br 111
(k 8 26 0x13a35c6988911a2443f8a71ca364688509962dc5286c9661864c8bf18e2ec2ac32c618bb28432cbf12a344234af0bf1565286896e33cbd0a51ae3746a86b8a52f4374bb1da25ca90bd1223445b8488bd2fc3b4bb1ba33cad0af07d3745f83a8e50be5586e9861a24b85e95a196529620930b117e768d530c6e86e9561226885f9461aa3e8ad09533c6396a3a40a25f8c71762cc538af1ba34c31ca10e518e4b8638d527c254509961ba25ca90d52d417e2f9563a4b9)
(br 105
(k 7 21 0xda498ab1726a89716e35c508c708f08f16e2acb51722bce706d1fc4f839c9f2946285b8af18a35c638c909139c4f8a12342cc628b515e16a4a8911726e8628e71422ac5d8a71621ba244659121824788d13e3243c8953b412a314c11b22bc508cb0dd2dcbf0c909b3146e8b70e22c46a8c113e678e5)
(br 99
(k 8 23 0x33c39cad17217a508738fa1364983e93e1462b46487b10e2cc6791611639caf07f18a3785789114228cbf08f18a6b85098613e24c678a129c27c6b9a2067284678c112218a5c8c31ca4c8e108b1822fc728d70e52847094a0af2f4528e71921b42bcb70611ce548628e713e32c679161823d86c94e142304728912642b46297235c7091a0b72b4498e90ad2fc5e824ce91a22f45c95e1365d8a11c22a46d96a18239c468528cf22c5f85f98a2ec3849f1b235c6892e1b6172748c31c21ce4b86d9761865088d0e935c728729261825e87489115217a508749ae384618d61262346287d14a2645e97e1323a4708c128c384d127421c6888f16a2042dc5e8a51725689314e28c4c84097e2eced)
(br 114
(k 7 23 0x558649421564e8911122544584d12627c6d8629761b25988d196146364628931222d45d8b913e5f85a8c1192274628bb1724b836c9b1ba1265c84f9222ec6596e1ba17e528c90c92a4588b31822b4a70ab192374628558dd26c2845e97214622c5393e1923645e9524382d4d51722dc588971123746c84b8d51566586c97a17e5195e0f20cb2f4910c913e548811122bc27c950bd2644e9861aa1c45c8bf14e30cd7)
(k 8 23 0x519ba35c7385694e17e4385193a17e2ec9f1a207d274274a515a0911e44e87d2f439c5696613a6296e07d13a35cbf17626c528e71c22ac6e8a10651ba6285691a36c990c50bb21c538519ae39c5a8b723c2dc294b5142234459aa1ba3143c89d116344970628ce1622b4bf12e659b22bc3146a8db19233c3449713212e658bb1661922dc5989123c2dc478bd1aa33ce104992e1967685d9aa4386a8ed29c3546798615a32cb902f99212a2745d8c930c488a308f1da6585195a2d4629ce07f24c2d88314e1f4264e70b53645d8870931c24b8b914a11a6585b9925f85e8db19e2346a86a8c32cc708750db1c25686d90e0b52543e8d125c344ed0db1c25c84b94e1da6586597e3642c4e72bcc1))))))
(br 117
(br 107
(k 8 27 0xb310e2d4b10d6166218468ea20c3687713616a37c5086f12e21c5989b1a64f85b8953142cca50c50ae3343a8731022543789716634c8b0b717e32c6489f1d225c588e71721f4378870b92d42047105f0f23189b081314d904a88a1d41f8e717e1644b8b3136204ab09518a1b41c89b14a22c2184d0c215c358971566384e88d16e1ac6483e99a31c4889b36c2e4648b3196136638b10c734c1dc738b11726286c8b33346d92618a364458e912e2cc638ab17236c1bc4694a3346f94e0a12044c85b98a2945584714e0c6598b912a31c6d8df2ec7684685a9621845f8af0de22c5584312621c538b70e91dc5d89b083126204c50608f224c7494a3b4cf)
(br 105
(k 7 28 0x2f4578470ea1d24a8611922043b8ab12228c438b30de19221c3a93e1e41fc8b15217a2b45c8c314a5885e9ce10a2bc5b8c717a6d8558dd15a27c638af3443a42f4950d11aa5686394a21c5185c8cb2c4708db16e4982e4609ce16e234a51962fca705788d354354bd0bd24c6187495617a648a10b119224cad0d11ba30c5592e6284d89315e2e43b8811062845e8c51ce678ed)
(br 103
(k 8 21 0x1d20a93a4408bb0e92547397a12a52830ce9284558a316e16262830c689d23148306093e314518870c12c4748bb1324782644297a2c4608a518e2dc2e4a918a4d8344e90e92e44684f952364628a31823343a49908d30c264748d1186528468bd1ce2946289d26c3a4870c12c4a7075077334588bb13e284419c212a3344e8b714e20c0aa5094a26c1e43397a39cbf0c117212a5889b0ee0ea53822c9d39c254a90e137c17e538672f42fc548c300623c4394217a19c578a31ce4b85c96e17e30c7396a658ed)
(br 115
(k 7 20 0xd117e0bf2f46d8fe1be354b30b33141fc628832ac3444594630c2ac598df14a36c6187b19a4986f8af1b61b65e89f0c919a25c528fe1664a8b52c437c6d88b18a284618cd274274b70790d22e41a4d51be17a558b312e0ea5786f9222dc518db0832fc3546d95230ca70a70752c42c88311e25c24ca90c614e5989932c0e66f88f1662b45b8cb1862a4c70d513a1e4548a1172314274cd16e13a618598c51865786198e2fcbb)
(br 109
(k 7 20 0x2f4344af1be0ce2648f0dd2947685e9361322546883f1262946e8cd1be3b4770bd14a508668df1da5985e8df1da4387687694a618648d119a3b4970bd14a37c7694e0fe3441dcdf15215a618328de1be5389b0dd27c7697e1d214e428b90b9284568bb15e1da2b4991365b86e85897a214548b712e24cc7)
(br 101
(k 8 20 0xc907493e1dc9d1523542b45a8af1d2438548e91aa21c4c8af1365b8a30bf1cf2b45186f18620c5a86a9522e4d909d1526f86c8d52cc0fe6e8df0df14c748390df27c3d84d95a334618b91aa5886a87d07f2544c86f1be5d85d8b30d52f42f4871463042f4df16223c30c5b99a17a7492612a364708c315222c4d8750932f45d8598c31822549f0651ba5b8e929c29c668b715a26c3f8d90ce2ec5792e1263846e84f91a3545d88f0df2c44d89108b264374af16a1d2538ad152638ed)
(br 99
(k 7 18 0x9f1aa142748a519215c1422f48b2b422c6b08b3445d85e9622443a46f8bd17220c4d88f24c5b86e85d8ad156688e917e17e5e85e9720ba6283f8dd234588e119c1fc1fcd518a2e45f8c9162384af1da08b24c5e8af1d22a4a7)
(br 97
(k 7 17 0xa11026285992219a19c519b219a418b917e274334b10590e92045f8b11663185782f94e374668bf06921cd10b118a16e3a46a8871266c824cd514a688cd22c204284c51222c45c8971ba334688708a1274bb0d51be2fc5c95214e1c229cd9166344498ad0d92fc6f8bb1724f8ed)
(br 95
(k 5 14 0xdf0df166558831321da518769ba146508b113e17a3644f8ed13a568689821b25b86885e9422bce9)
(br 93
(k 6 16 0x11e3c8a70e92745087099a2946283c95a1a2384671ba0ce384748dd13e2845496e1ba364688a71c215a5b8a11322e4af0e11923346e8d125c768348931922cc4c8b915e29c5b8ed0dd1a229c4c8d510cdf)
(k 8 20 0x4083a4d12f4648990cd1ec468a10c91a2478538c53542646a93a1b2374488c926c7686e8c116a3344a8a11aa3b46493e0c528c748a115a2041323f89d126314d50c127c314b90c53246c8498a31b22e440849992688ed2bc24c4e8c514e18a2f4b11223b44687f0629923b46a9460ed3249f37c3846c8e90bd3746687f1da344970c50dd2f4314d513229c5a8a508f324768912a411e648a719a2746a84d8c914e6c86294a1925489905198a324c109d234314314590ae264608d92bc2947087491e1ac538df19225c7f0c5172364a11da5b8608bd0bd3645b8df1d237428c588e910636437c970b50ee3842f16e2a4c509524424c748d9324254508b71263a46e85898a668628bd1aa3246e9a23b4b3)))))))))))
(br 115
(br 105
(k 8 23 0xbd12a27c4687513615a28c1924f8a3304408569961924b8af0f226ced0af146254548b72441922f4ed16a598448249da2f4ab05c8c919a2ac7f11204b8f2569da5083f8c91122a48b08f19a2f409a5487f27c2cc830d628c1ac5191a2bcd10ad0d51064a8b913e244658b70a931c23c5c8cb3444d8d724c2945b8930ee20c6b89713e1bc4d8cb0cd2245c8ed0d52cc3a4790cb1d25a9760cd2b4748b90b92cc2cc4b11619215a478e9116334a10c3172498568a12d426c6495e1722243a97617a3249f1566781b45e972344264af0a32842f4ab12e324548c713e6d8e505b966354528cd15630c5d83588d0c92044b8c30fe2ecb90af19a33cad0a515a65824c3d0d719a3249f1da2b46f9820ea3544086692632c618bb0c927c6d952394a7)
(br 99
(k 8 20 0x31468832c4924c24cdb0931023184989111e3445915e05932c32c6920c344c11c2106508588558c532c668ad0ad18c418228ed3045d8a11b6384890951820d65687691213a508449b626c408e130c164488811425f85788d12e2ec6e8ad102284608df18636c7094612a2fc568bb08d2c4618e10b51c2508af2cc394598d115e25c6789514a16e5685696216e4985b96a0d6608e117e2f46d9920d60964787b1c216a6588117e17e508588592743247092a15e6182044d17e5986495a1c25d83e99e748608289963b44b8a110230c748cd0cb2346d8e117a324a9)
(br 93
(k 7 20 0xab0931be608e91ca1826b8e116a37422c126458df12e608609ca6586e89f09b32cb906097232c488b316a0be2bcdf1ba35ca91421c23944f82f9961aa4585493a14a5a8b31ae3745097e1827686084b15e2cc4d84c89337c728ab17a2d45098a18a10a6b8df1da374c30af13a28c458971ca2d4508ed33c3146a8dd1622f45c9b60fe3b4538e91962845c8c51ba2d4cd)
(br 111
(k 7 18 0x5c97e1723546e89f19e5985f9361aa314931d217e2cc5b9b617e334548b71b63a4ab0ad15e2dc5983593216c2c4ab1462fc2c49b0f63a42fca90cd24c508509b6618498b311236c2245996227c7085885193a5c8548e52ac2d4628b12942d4628db1cccb)
(br 109
(k 5 14 0x1ca152658931721ca4289f0fe2dc4b8c31462fc648af)
(br 89
(k 4 11 0x8d32c5b86595a1924f86e9721865e8bf3946a8c5)
(br 77
(k 5 16 0x5c8e117a3145a8cb156244344a113e2c4e511e2b4768d7)
(k 8 21 0x2dc618a11561aa3245e8a13a43a42c4ab186358749a219e30c768a91a2518628b11a22dc274a91462b4538549866599a22c5f82c4324cb2544c8748d714a264539861c2264af1722fc0f64984c986384748d72a424c619461461462bc930a332cd10a70bf1aa374529a2264ab0c31265b86587919a1ec3543c9462b4648a93b42bc5882394e1c41ae428cd11e2bcd10579163f8b70d128c32ced0931c26493e0ee22c688e90851625584897e1fcc50c31ae156688b71c23546497a608192294a717e3841fcc30d22f4589821c22acb71321c25788b19e0c10d62f4c318a33cad0379921926e88515a30c528ab19e5185b84695a3045f83d8372a40fa5394614622c468a92941ec48956659ca0e51922a4cb10a3a4518688e90b735c6587b1ca1925e8ad1da314344bf0ed28cc10648d119c748bd15e1eccd0669961c2608dd08b394224b72acb5))))))))
(br 111
(br 101
(k 8 24 0x21c6282845f1523240d22fc628be618a71ec3e82f9120be224db12e1861a64e8570de2042887d0c52245082c489186438561b62743e9c20d32c4548430a21ec274e11922f4d10a917a384950bf13a2c4508c512a2cc518bb16a5c80acc51da2746c94a0563445f8b11860ea2d45f1c21626d85994e1c26b95614e2cc578d7136364618b11a63b4648b927c25c5c8729563243485f1862d45e99e0b925c508a314e34c34c6c89f1522fc5c91e2542f49133433c314d90b1344558538d127c2c4558c314e408b312a6e8728a11ae12e6483e96a13a5f83793618a6984089d24418a4586b9422fca505e94a4a84d8c333c3845e9561864f86489d1022acd10671a66692616217a4a8d9142384538d109d2ac344930ab1624f8449b6374c7)
(br 103
(k 7 17 0x2b4629921765e84f9a212a2ec628d13542e46c8d51a23583b86b1a26d8568af17622c5c8d512a24ce10af1263945b8d313a1d46e881186294ab0b918a2946489313e36c7091e15e294728d50c9314344dd15210a2bc5b9c21ba384518d11ca21c970d12ac24cc71864d86484a95e364668bd1522e42e4ab1ba1562e4d11aa538708ad1b62f44c8a31b230c7287091a1c2334558b517623c5c93e598e9)
(br 110
(k 6 15 0x6c86c99235c668c50c931c324588c51d24d8648e91565b8b50c72cc324558b312a2d47490a18a1722ac629b2254c30d1166698618d31a26a8618e91722ac698b314e364af)
(br 89
(k 7 19 0x2e4a112617e5585396225c5685e98a28c4086996e2a4112284d30a23545189b0d92fc2fc5095e1b25b89f0d5172469da1b22f427ca116a354d70931aa15e7687f18a23c6c8811620f22d44f9726185e85e9422bc5489307916a2a4bf0a3364e10b91322ac30cb111a2fc5a8e131c334568b11da39424c509aa1ca6184998a6d8e9)
(br 92
(k 7 19 0xd50bd14e709161a25782bce1192284bb05d97e3248f022cbf384970d11c26387096e33422c5b9b21924f83547695e0ce5e8a712e162668a10553644285796a17e5b8708ed394ab0bb3141ec688c918a3b45a8ab1aa334a30bf11e2647285f8d12f46a8c50f628c38842871132558bb142698588728bb0ac638a30f2274548670b1364364bf05e9325686c93e618e9)
(br 99
(k 6 18 0x15a324688c306f36c364b10d71b65584597a0ce2b44589317a5f8588d1274116688c31b6274470d51ae2dc8d0db2d42d46b8c917e3b4bb08b0d13246d89d29c0c24581848b3240f9bd0d52745d8ed28c748e1)
(br 85
(k 6 15 0x1421da6184a96236454829ccd3843e8769b62245a89b0d31da35cb70d50a92f4384930c31da6c8a519a5f83985791215e5185e9a615e5486696e0b5384408b717a1ac4e9261265385b9b2688e9)
(br 78
(k 6 18 0x35c264bf0c53946a8b10b11b66887696e1da35c5f97a18a3444089913e29c6a8a106d35c4b8ad1da1ae5e84694a6c8688bd384748d3)
(k 8 20 0xdb0a138422cd913627c6b8b719a3a46882ecaf16e15a588e90db16e2f4748d125c25c698d116e3a45d8da15e2ec224c916e2c47b0bb2d43346d8d128c2dc3449717635c699361a22dcd918a398648af1b214e35cb71362542f4d10b72245686c86b9a2628648d714e1eced0bd192698698e11da5d8768c52c47490214626c378e50ad2f46b8e90e51d235cbb0ad14e394488d71d22ecc90731b65a8698ad1d24086b8e92a434c648d92c436c2ecc91b234c5b8e9162628498d317a5f94a0971d2408d717e6184a8bf1a236c628d70c92bc2bc5f8b10e635c548d91c24d85797a0a5314448db34c3142bcbf1ae2d44f97618a26c6b8db1162ec5f9866a87085394216a6b8890d71a62ec4f8953b412a4997e17e17a2c4ed30c1ac5d850926364324c31626285d8c91862c47087095e29cdb04a9c21625e8509aa2a45a83d94e27cd104d8a70c530c2b146056698d91ae3846892e3a48f)))))))))
(br 109
(br 118
(k 6 17 0x3387912e2742bca90de19a5d8990b91fc488578bb13a0dc3c8831962b46a8b928c678ab04387516e578bd0e233c568a505992e4298226c2c43045990a2845789b17a07b13e47952698bf)
(br 105
(k 4 6 0xf628c284428c53a4468e5)
(br 104
(k 1 0 0x0)
(br 93
(k 5 19 0x304538b919e334618b70de23c588b30722441b25b9d20c93a47f1523146e8bf)
(br 87
(k 6 16 0x2cc678bd0d7304284598bd1ae6687298619a24c6091e1522f49b0bd29c1526693a1d23747098e09b394668cb2c42f4608ad11a23c3d89d14e384b90dd2fc648d9)
(k 8 20 0x1c2638708aa1b422c7090a0cf31c930e127c3a4b70c11e4384384b71ba6687091a30c4d8618b70cd2b432cab10e18e4a8a51421424f8a70e126c2342dc4699a16e508a71c21826b8cb21410e5c8e10712242e4c31ba459ca14e3846685298614e4985c8fe1d24784799e19a5b8990c917229c628c328426c708e92ac2e46188d19a3849f17e6c81964d8990d729c2a85e8ad1666186098a7286c9d21fc5f8cf24432c5b86c8d71963744a85694226c538b10c310e629ca2fc748458e131c970cb1c215a1725b8c514e15a418669967286b8bd3043146a8b712e334d917e4e835c628931860bc2b4cb16e728d50933a43546294211a2b44f8a713a35427cb719e6c84e8c11b21c2638d516e35c4f8ab2e42b43d8b711a30c6b84b1aa2cc4f8b9334a30c50d73045989f1c21c22cc498d712232ce50cb1ae25c5185b9c26686c8659ca4d86b8e131c35c4b8b90f22fc50986324a9))))))
(br 107
(br 116
(k 7 17 0x5898e5a8671163443b89b17e2742f429c6199e10a318b306d17a6884298e0be588688ea0c24e8bf3044c85e83398617a4d8431a2204368a10d1294294870529165383193224c4e9b20f2274364b509e1843989115e2ac5f96e16a29c408c30973b42bcad0ad24c4387692a264558b917e2dcd3)
(br 105
(k 7 19 0x18a2fc468951220973b42fc650ae1b4598c71ba244668e52b45c84f98215e364538c91da478768bd1b2394708c31ba2142b47689313e324cb10e3145c8c126416a659560ed3145989711e18a568cd12230c5c8c11923745f8e11ca518b7)
(k 8 22 0x1da668708b91a22b4618991362cce50e10bd05f2143a8b317e728cd11e608076619821867087091e2cc498b73643946c89f14e24ccb0d90bd1ba23c648e119e314c10c11c26589d1260922d42f8851b2314c315611a344628ed3345b8e61b2274498c31a22ac5989116a16632c6c8ab1c2728cd22c38432c608c33943b4cd0992ac648658e13646892e19613a23c4f8cf17e6c8ab1661361ec608dd10a1c25c8b10b129c4f9ca2dc2e4ed19a354a30b305c99e7085c8498b93544c8b31962f4e51b25782e49909b0812b426c890cb24c2e4b1093294e11a21ca508b31220e532c708b10e5126568d13b43947692a1c222c6c8b51a23b4cf0cf1ca274769861ca2845789114e23c669563741827088b1da5b8728b51365e84d8991a22445b8c511e30c598dd354bb0b115a1ca658a31821424185e8d5126284589861ca5c8dd12e23c2ac568cb15e2446889b106768d91c2324c7)))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 8 26 0x873043144d9d20f63245a8c109b3a4408792b417c3648703e17a3a93e1d22b4648c521414a6c8c52ec1c42f4c11762049709b29c304ab0ad2c41763a9320732b4408a518a1c44284f9621d23d8891561926186190e2487497e17a0c11ac3c8be3a414e748ea182438c31764885e92a1823a419889102264478bb0d62fc6484712a3b8478a9132578588c1156374488b50b518a3746190a20c30c871362bca304519e1262fca518637424cb510a2a42ec678bf3a43b8a70a53144a84790e15a5e8ab2840be26cad17e3a44485f9421ac3b85696a16a5585097a18a2aca30ab18231c528bb2c4cb0479d222412c5d94a234598a7074902518749822c4cd)
(k 8 19 0xc30831aa32caf0af16a478b712e07f1b4a513e19611252857952314cd0529762c4368c51721bc638d52fc1766a8c515e18a638ab13e53829caf17e17e2c46a86314e6385792e14a4795a1aa29c11c5094a10e5885895e1dccf0314618da6a8ab13e25c1dccf16232c5f8a326ce911a37407f27c5f8893445789915226c2946a92617e3445687912a27cbd0cd1aa2145e8af2c4648294cd13e2fc5a8dd2ec6c86a85499a2bc4b8bf29c15e4b8b71822a4458d51ba0d65283591a1425f85796215e25c850851e42a4528b113e22c8733ce1)))
(br 103
(br 116
(k 6 16 0x5b9421ba1524d97e1aa5785790e2b4398c918616e24c5688b25ce50631522dc5d8b333422c618c919a2e45f98223c15a5084195e3346498e0c33044783b136344658bf16e22ca7)
(k 8 23 0xe116227c468ad0ea2dc539b228c5a8508b319628c358791560bf1aa6c8fe29c428274418cb10a324d92d4529da1b26189b0dd1b232c364bf0519b210e6599211a2fc9b05090e2fc649261963982a4bf1062d4c30519962dc648d913e35458956728498499c219211e708b532c17c5f9561ca518728ed0e5364b70e530c458498c3156364278e516a214518b113a22c9f14e344c10ad1b21822b45f9ca314394c91362145384982786f32c13c8314e28c3949b0d9214ed0d9374588d125c3444c8689661a24d8729aa1a2588e114e13e608d92bc1ca608b912e1d4568c90a12dc688b51863640a25289b09b2fc648a10e62d4619da1423045c8c91524a8559aa374bb093093394688a10e52bc648d913e1ca294b114e384c70c71b21dc5f8d11aa2c4458af1765e8608bb1860a72ac5684b9762fc4a86d186186498a93846e8b317a28ccd))
(br 101
(br 118
(k 7 21 0x13a15a2bcc713e2545b97e26c728c114a23c14a609c21823984f9221a23544d89115e11a16e4e9b21b2729560ad274608e514a26c394b717a1b21b85c94614a4887298a31c9705f16e5d86c8529d22442384395a23c5e89518a5a85589d16a136498af0a52ec708e9166264478b928416a2f4498a3394c3)
(br 88
(k 5 19 0x2d4498951661bc468a5192344568c517a374538c119a28c5d8d5)
(br 99
(k 6 14 0xa53945b8d11721a44b88f1ba3842245f87b1c22dc4986913e748728b717a23c4b82e9d2374708e61aa2ac4b88f1ba4d8b5)
(k 8 22 0x13a7088112a1fc284a7166668af17215e548c906e99a6889113e0b709d2a413e4e97a314498b314218a5799a1a4618668d12d44488714e748d513615a20c6a8bf0fe1c24f88f12e2d45b8b913613a23c4f89714e22ce91a26c86184394a1924b8398923441cc529d20b530c568569a215e748cd0ad29451966112294568c513621c3d8a11a24082f8b517e3343d89714a11c3a8a11a24e86888b0a12244a86f0a71524984d90e0b5224ad354354408d91a22a425ca10a11441cc2a47496a2bc618be1a22b86a8c619a5987b1325b825c7310217c528b315a16e6a97a04d952158d512632424ca10d52dc0ac6495e0bf0ac810a7234354748d91862bc912ace50a50e52dc5a8c9152166688b91460cd274e10c9354478910459d26c8dd2ec2b46689b1562745d88f17e31421cc91b21b2538b513e1865e85e9ba344c1))))
(br 99
(k 8 19 0xdd1aa2ac17cc117a2dc618518c31922b4b90c1186344b30d11ba24c5e8ad1aa2dcbb0d51a22945e962728d916a25c4786e8d117e15e558349761526c85792a2f430c8f0d92b44b8b50d11563645e9620dd364990dd1661ca4d8a515e23c5a8a730412e2fca31825c9da1aa1162bcab17e1ca4982cc54891354354af13a2dc49942364284378b317e5c82c4e51da2fc8712a17e1b22bc99089354354a111e2cc5b89f3342c4488831da30c438951722a45b96a25c29c368538c33944a8cd0552b45b992748e1)
(br 97
(k 8 25 0x16a6a8c116e2641aa538a31062d45b8b115a12a508bd1a2668668d9132578568c116e2244087913227c5a976708384d52fc0be22cdd10e354578ad13e2ec4a8b51061c21065e89f14e6086a94218a5b89917e748a905483c89d0d52bc478bd2847089316e3444f99a1dc354a516219a5a86692219a5d87f06695e5189b1722aced0448e11922343a468982112378688c92945f1221d21b23242798214a5d8af1221823d8731461c2408708b92244c8c5124166418c911a4585c8d117a294768ad1062d49d0749164b84985990a3146c8af13a3b4b70649d22e45988d182558688689822b44c8bd18a6684b8b91562cc528e92fce5)
(br 95
(k 8 22 0x9318a2ec6886f1aa0951663545c86f1562b4e10c52bc5d84999a2a4648a714a344c113a36416627c668a914e364629821c2558609ba14e3744f89b28c2ac5c8dd2c4528bd13a09e2d44e8cd1220de0de1f493364528af19219a558359061923d8bb14e6a82f45c8b514e4d8831622ac518e10b9304668a911a374364c52dce505c8b113229cd9156274708b30f61262ac7087b13e15e648c53945a8cd0ee25c26c688c51aa374599462a41e44b8cd0d9394588a90ee1663389d14a5b86e89d12a5d84e8bb2b4ed0508bb0a21c4488831c2274688a917a0ee27cab0ab3141e4579666685d8a128c4d8b10bd0d52bc498a11622cce50e115e3746889d304e9)
(br 118
(k 8 22 0x38467192354418a90bd1b23a44d8a31c22e4549821d24885c8c93941aa3086a8bd3043988d0a22045199a1521aa669421aa0a7304234a13345183a9ba3941ec2f4c51ba27ce10cd1663a4631b21c23649305199a3647d0314439d228c468b51aa668d92043a46c92209f17c728d926c142668e51724a8354e51c23a46e89d1b25586a8559823346c9a25787285399a364688489921b2748374649822b43545383f17a3443b8419826c86c94a28c588e926c3446491a19a0e6648e91c2498418c11423744c9521d23646a8224c13244689b1ba294509661b23446e8e116625c518c50870f23846e8a318a608609ca1a2468579aa55832449873166668d115a14a6c91e0cd3646e93a5b81ecc90af334324c10a12741264e8c1384314a50cd1824886c8e91a23249b07b182568dd0cd182394628dd2cc3646696a1c2374608cd069136648648811b23b86e96227c6892e0e118a608d916a374528952acbb)
(k 8 22 0x2bc204cd0d910a2bc5e98a19a498ab1ba1ba4f85e8b518a37429ccd15a5b8669a218a354578b117a15e2e4588d52b418cb31420520fc254a315a304508a73446e8688dd1562745e8d90a13542c46c95a334264668bd156598538a117a334568c53843844d8d917a33426cc10cd2cc2bc9313a2b42849f0dd15e334d10d125cb92dce50d51a216a15ce50d52ac4a85a992204334c51c21b23949b0d125c214dd112264334a10e51825386e85a99a2444c8e51b25784f8dd19a214b90c51b2344344cd102354a30e506e9ca5e85e86894a14a5a8871426c8708bd17227c294d1334648628e5079334449665b86a8708c13343549b0a10b5324e51ba2a4364708d51ba5386e8c90449c2668ab0d52a4508d92bc294264cd13a394b72ece9)))))))))))))),
(br 118
(br 114
(k 7 19 0xe11ae1ec4b8bf11a214384a10ad1464185f9b21422244a8579a22b45187d18a658b519213635c708c915e28cbb0a5192678638e11122d4528449961be5c8c919e6186b85298633c668c912e2e453966142354548b51862f4638b30d71c24e86b9621ae284ad0b33346492612e3546486a8648fa2ccc10c91c24e8b50a12c45186784196e254519b219235c4d9260c1284b90b9314ab)
(br 108
(k 8 27 0x5598219c5f1a610a648e105f25c1462b49111a1f45889919417c4b87f1625c8350bf35417cb51ce1ce52895112192234548970ad374558bf06717e5c833932196528339a2244708b51ce3a8338b91ba3845983d0bb1aa2d4c114a2142cc1b442897294d31ce248248c10493845f8e717626c4894e0c93047396e19234c608e70c12dc164850bf0d44186094a1065a86091a1922e8a70da16e748699621825c86983e9825d8df0bb2a4354950bb344709420e634c55824962284418950ab23c2ac6089f1a631c9b0a129c32cd10a11a25b8528a71ba4c86392614226c5c8dd1a65f8418ab18232c5887f14a5a8559c212e304638cf1ba5d8e71e42ac1a4cf1ce2fc5c85c9661662ace11a64e86387496e042598710c734431c9117e17e37ca10b329c2cc9d1c22eccd)
(br 102
(k 8 23 0x2e4308749be17a518d71764d8638c916638c4e8bb0af13634ca31122946f8b520428c5d8e3264264378831d2688378c31be3a438c990c31d25d8a2152112498df1726d8428c3132344418bb13a588528b11361443684d98e2745d8b32dc6a82746d8c528c5a8a51861e46f8b310a354748a92442344c8df0db354588699923445d8932842cc36cc51923a4114d313238c448b914e1e45287483c96e34c538df1c62949b09b3440be38c851ce2c4bb08d10e264528bb284c105296e304518618e92744a8a10af18236c9717e29ce1)
(br 112
(k 5 19 0xa517c328c50f21763a44916e1c43a4bd1122c4568c916a6086093a29c50895)
(br 99
(k 7 21 0x2dc4a8cb08930432cb90a90cf3045c8d128c32cb50e3122418df0cb35418226ce70ca30c488cb17225c21c6196a0fa528df1aa344ad0549ba32c688ab1aa20c990991222a4608b916e2b4e9044892182738df0cb17c478ad172354688b72c42c44c8dd0921cc5487d1d234c598e71c62acbf071196244104b11061bc6e8ab0e924c4d8d135c344348811ba2d439c6b96238c7489912232cbb)
(br 104
(k 4 13 0xa339c6e8559363a452982254548830c12bc438bf)
(br 96
(k 8 22 0x34c244ab0469226588f1522dc2dc6996229c38c6595e1524d86d83519638c6e8d513659817cdb16e518488e71a62c44d8dd2ec21c6788d0fa2cc5384711e2bc25cb50b3224c904504525c33c4d8e73243987f0452bc438a31b62e829c2f8a11145a85798a294589d21846f8658739c6314478a719e1466e8d513637c790db19226c698c51d229c6f93e0f227c5589d0db1be228dd1363a4519720a104933c7492e2d45c8519ce18a1727190e37434cb30d31ba4d82d88514e2d45499237cad)
(k 8 24 0x791026589117e2344a8718710e31e44d8c3102518a115219e74865962196478dd0910cb2f42ace91525283d85e8bf11e16ca114e19e5d8a30a12a4154cb0749424885087b1ba254618a71d22449b09b12e5895a6980b6569a615426ca90da244558bb17e24c449922744c86b8971120d32144e95a23c2dc6d9420e330c8713e17a4c8e9052922204578d71422fc5b98a1a62944e87f11e25c294c51325883a49d0da25c478893241066b8b112e29c5b8e92acdf0df0be34c6d865922186548c914229c568718db1322546b8c91866786d0618ad09632cd31562a44c8699c6196488bf1623246f8db22432c5f88f19e2a4718db1ae27c3f8990cb37ca508f3a428cdd12e5a80b51e45789717e2cccb18a29c649be1be548991d22b46e86594626cb905c8539b638c26ca11562ccdf0e31b65a8931962b4d5))))))))
(br 112
(br 116
(k 6 22 0x15e1fc38ca90cd25c334b5079294334a115a2443a8a30cd2ec2f49d11616e2bc4f8bb1b6698c91621c60b52cc5198a27c5d89d1522f4618ab0e71943b85e8e725c3346e8aa1664a8a51a6324c10b529c304b9)
(br 110
(k 6 21 0x5689f1b616e5188d0db24c33c6890e6985e92a1b65a8ab13a0af2f44e8b3156758b10af3144c8b90b10bd2b4c10b10cf2646585496e23438c87093254408c10e319e4b832cdb1c6478d13346b8c9)
(br 104
(k 6 16 0xdf2a44e8bd1162bc5d8578bb11e5686f9462d42f4568b516228c2bcb31c62a4d30d30af2d4a50b113a38c448df334284568a53546284188b12627c738449762cc2ccc314a334e5)
(br 90
(k 8 24 0x6b8d518a0ec7183d0e71ae6c8a90793342ccdf1d61c62bc2a4930cd2ec334d90c13142ec9d1942845c88b1aa27c5488d0d538c6f8739b21726484f9ae3d87386086b0ca1d45697e35c6a8729662a4648738d70ca6c85f95e12627c38cb7093304328729326287199a1462b4bb0b337c590bf0993146487f0c116e498d50e516e35c4b98633439c950bf18a2cc750bf2a425cbb2442cc6f8bb1ae314568e329c284284bf1c61424a86c9ae182628830e32ec304c32c43ac20cdf1c62cc5d8c913a3644b8719822bc354c32f42dc608d50a138c528c915a2ec538b310e698db)
(br 102
(k 7 20 0x2f42f4951322344985e8bb32c32c750a728c2acdb0550f26c853912196578354a729428c9d0a90db33c5d8a710e32c618eb12a3242ecd91ca56829cd917a2bc4988d2c42f42f4b708f16e4989d14e28c224af15a1be6c8bb26c34c6d8970e52b44e8891d62fc678418ad354a1069132284294cb14e1d6518af1b2628e3)
(br 106
(k 8 20 0x24c34c618bd15a294d904f8f2758991be17a37c6993a1d61ce4e8df0e61e8b917e39424c6c8bd1021844e8e71722546b8c51c62ccc10df29c34c37cbf1ae1be364c10bf1541626986e1b27289d18a2dc39c610d332c32c5b88114e3144c9d61b22b44e8c11a63ac6d22c2dc26cd30df27c6b86b8bf24c34ca50d329c678679060a73accb2442dc5686f0cf1ca4f8a71ce37c34c658f23044c8539621be4d8d70bd21c29c9d2a42842b4cb18a39c718df1321d66186197215a5386f8d31ce358659563047281f8b312a27c568c52fc97)
(br 98
(k 7 17 0x30c30ceb16217c3ace30a32cc244578e52dc274648bd10e204468b12e4678578e51b24486c8b72942bc7285d0e239c328bf19e3c8728529b24c8568d90c328c4a8b31c633c7588125c10224c5b976394136498d927c13e2ec930f23944a8d92445684d94a3ac244b30b713e1c8758e715e58838c5b12e5198212e19c5789317620418c24c4f8da1f4c117a284cb)
(br 94
(k 7 22 0xd914e1b4548e51021be6485c95e15e478970fa30c698bb1b61b237c578bf1b61b236c911861b25d8c92b44986988f19236cb71c611234c5d8478f22dc2eca718636ccb0a71a64e82486f96e066568e71c614a5789709f32cc1)
(br 82
(k 6 21 0x4f8cf2847589912e2742b4598b72bc738931462a4558d71ca1425c84b9b61be28c569b21a62445499215e2645c8d309f364548a31266586b8559ce2bc124cb1c624cc1)
(k 8 22 0xc91722dc698bf0892a437c9918638c7d0c91526786f9ae1ce35c6d0e31be608608b91662fc5088714632c3a8588b914235cdf0870ee648658c939c8d07719e23c458679121a42bc9f0af10e598a30bb19e658679420e227c548cb1664b8579b612e6c8e70a11ce35c6d8bb2c43ac6c9c60cf3646f94e5686b82fc933042c4750449262646d88b1f417c970d7364508518970d92ac61831875264448b12e439c224af1b635c3f8d9142568608d923c0f65f8df13229c3a88f172648eb3941421d6548d90b72c45988315a324cf05c9b22acd70569c67385c8b11a62fcdf0bf1822dc6c85b9863ace525439c2b4cf1ae234558df0e71ae518569761760822545c89935c4b8b315637cc10cf2840a3364df182394618eb1766486c9b634c9d))))))))))
(br 116
(br 110
(k 8 23 0x5585b07a728578370b619c3f89d1aa30c850c51cc324a30c52e4538970b113a4586292221c2cc658bd1561fc5b8b918a274eb02f8a124c4a8c91b629c284bd17222c4e82f88b2c417cc50bd30c4098210a2f41e4cb0c335c3d8930bd28c5886b9161624b89b10e3044e8b91422b4d90eb0b72fc588d912a2746b85f99e11a1ec5f8ad2e422c991aa17e4d8c52a43ac538b31b6166618529462a42f4b715a3545c96a14a122628b51422644687d09332c234a3182324cd)
(br 100
(k 7 20 0xb51b428caf19e0ca4e98e1f4558bb15a2f44d8a50b712a2f46d89b13a2ec589d619e2b4618af1662845d89d1366082c4354a112a33c2c4af15a23c284b931c5291a13226c428751761764e8ad1c613623cab0e325c2ecb5334688758d50eb2dc5389931433c638c31462845d8c117a274588608bd1865284e96a0e22348f17213a628ab05f11e1bc5588118a2f4618a329ce5)
(br 102
(k 8 27 0xe307514c498498cf16c38c470c60792ac710de0c24886388a156608a32a44f811a7296632c5f85708a39c518ad15238c9b0c719e18e4989f1d63e84d85599638c2b45796615627cbf08f294c50a919e26ca10611825d8658d51522346286093623c729a611a156728511d62e423cc717a1365d84995217e6784f94a5b82944b99631c488bb1c65a8498c719e38c27cbb1721525588d0e331419cb70a917638c9b1d64c8628bf1ca2b42fcb30e721c32c570bf2ec5085d97a28c719a20512ac7288f0bf2944383698a15639c478be17e6785e9d609323428cc51ca26c5a8cf2cc34cbb1c63f85f895172264568bb16e244478a10d12a42a4c107f16e7585598a1c63e84682f97a39c718ad26c6993a11a16e658639321666a83c8d52945485993a1765e8638b316e2145a8e720cd9)
(br 104
(k 7 18 0x558c518633c6a84c95a1865e8598bd19e7586c8cb0aa39c8d081041304d70bb0b734c758e71aa3946786b95a3485389f1ca39c4a86d13a13a4188f176354679220f23ac468ab1ae2747393611634c468c114e33c758bd13a2b439c9f1aa1d6728459ae528738cf1822b45e8e50e52744d8e319617a34cbb0eb354214d72841fc2946b91e2cc3042dc8f0ae468bb0bb2747585995a14a6a8e32d427c758bd11a34c588c5176354bf)
(br 98
(k 7 22 0x31c650e526c528d30650fe2586a8b718e43832cb923c34c910931b2758558eb2f43acad09d1d62942b4d31e43646995e13a244548af39c2ac38c558cb0d6638750a534c2ac810d32c43648f0e31fc29c3f89d36c6086993615e5b8bd1ca1361a657946468598e51aa34c3549f16e2947198604b31c2f4489ca30c6982f95e2a4bf0cb08d23c23cb11d6162718b90b927c6084f94e36cb5)
(br 90
(k 7 17 0x9d08d3546b8e310631c608e50b312621c738c31ae568568c71b629c528c31464b82796e14e2e44b8831ce1aa2c4638db1c639c7d0db1ae568be14e2dc7397a18e32c568b312e29c6d8e31ca3f82b4c11722ec6a8c31ce36c6993e0b135c6a86a98e1a6468970d92cc618cb1ca1aa5c8bd1c647831ccb1ae2cc618e312e11e354e50e33044f86b97a2742c4d31b236caf)
(br 84
(k 7 18 0x7589319619e6986598e26c2fc679421a6578a71ae17e34c7189b1ae568588b91c632c6b89939c09d3accf2f423c5f8e70e732c32ca51ae14e6181ac4738c6d8bd23431c618738ee34c4686b14a2ac284bf0c72c44d8d730423c22c3a89b08b14c2f44f0fa284cb0722c44e8b93942ec2f46596e31c6b8991ce6c85384b97a31c4785d99e17a508e714a19e5c84d96235cd5)
(br 94
(k 6 14 0x9b3ac678a70eb1fc468d718617e2e4529ca0e330c1fcd71b62c4559821d614e7289913a1fc738c125c5b82f89b13a2645c82f9d636c26cd70d51d45b85b8eb12e29c83364394cb)
(br 86
(k 6 13 0x5786d98219e3f89713a1ce6c8638b939418ceb0db1ce3544e8d91ae45833c7f2ec176538bf04923c31cd715e14a23ca10bb22c729a61761766c8d71b64d839cd31ca264758af176354c3)
(k 8 19 0x12a14e34c4690a39c21425ccb01e4cb294910fe254e51360c7394294cf0c72cc6b8a313639c5794219e35c4d8d32742645c8164b71ca2e4498db2942e4850c3254254a711a31c2dc7294239cd909507d2ec6785798e27c4885394209b274bf0bb0af30c678bf1ce4c84e84f9322fc478e72ac3ac698cf29434c4284c9ca364b93543641f42cce713a14cc709b3ac0ea6b9a63542dc638d31ce2fc678d52443643544a9a64285b8eb294718308cf3944b8678eb1ca26c6c86c8bf2dc26cd526411e638d50c734c658578b30612e44787b196678e322c39c6b8d914a3acc32c42fc29cd71a630c558718c31a62e4e707394e30c6983897e38c6d8ab1b2528528d71a6364558c716230c2c4950cf38c8d09d2cc3649b0c319e3644d8b1394c1))))))))))
(br 114
(br 108
(k 7 19 0x5f8e71ae254c1192156598d110622c4b835cc133c26c5c8599a2324718a71562f46294617239c6795a0b917a38c5a93e33cd50478cf1422a4bf0fe2ac6d8e318a3445685997a2645a8e72dc2442acc913635c568a51a26584f84f9822fc5a8cb0cb2dc304bd0f61363445b93a1962fc3a89d33cc3)
(br 106
(k 7 21 0x1c62444589315637c5a8a70cb12229c9b0a117a2b4528791c66d87187b19e36c5e90216a36c4a8a51c627c678cd22438cbb0db1ae33c5b8ad0ad2ec528792c431c2bcbb26432c0dc9114a2646b89d1361965e8b12a418c6f8509561d42847d0ab2d44a8ad16e1e42d48f1122f45497215635c718509721565a85594e1362aca53042ec2ecab0ea32c4783046319a1d46f9122e44a8990af234c90419ae1265a8bb1921765c8cb14a688eb)
(br 104
(k 7 18 0x1be2ec598af0cb0e72cc2cc9b0dd0b339c658b51523a85c94618231ca10a3314374bb2dc32c6e8eb33c1d44685b96632c930df0e70aa1165c9463747589112a1a46599209939c31ccb12a2e4488691822b46e94a1722ccd707396635c2ccb911e1e45a8890f60812e46788913a2d456906324548348ad24c528c52c41bc4183591a33c578579020d44a8518cb3243c8eb0613346284c93a1d4c3)
(br 100
(k 7 21 0xdf0df28437c9f0df20c2586f899214528a90df1ec4a88f1c62ac2ec5086f9ba1c4738738df204538e328c28c5d8c31565989116224c14e49866986186468ab11e1665a8b10cf1625489f1be6082b84a8cf2cc608890ca1a4718ab11e1422ac5e8c512a23c679220920a2678a11c6314558fa658eb)
(br 98
(k 7 19 0x36cb713216e718a91be2b416e4c8b115638cc10b90cf2ac7191e0b912a2749b244182548cf16e38ccb0ad1965386597a1964482e4718db0fa29c9b28c578418508bd17237c9b17e374578ad2ec1ce2b4990ad32c468b71c627c5f84b97a2bc25ca719e618eb)
(br 102
(k 7 21 0x3e8a91262f4718a512a39ccb13e22437838c9b1526089d07d0de5684d87d1964285984b9962144f8bf13a1d4c30e30b23ac548c711e196388891ba27435cad1425383047394e2b4b10cb0cb30c758e31724c831c598bd32c36cb913e15a4786197e2c42cccf0eb374b7)
(br 94
(k 7 19 0x1825986b8c138c2246309f2842942cce728c1666d8dd2ec36c6b9261462ecaf0a316e3049b09b0a5284578bf1ba408599221c62b4608e71b61ae4888117e618970e715e23c4889d1be38c5289b17e35ca90c70a7374718db15e26cb106b8619466d8df1c62c425cb32e4126488d714a23c6d8b70911b62dc619360fa3286192e658eb)
(k 8 22 0x4c99612233c5d8a710a28cc31ae1b67186b93e1ce4b8578fe23c758658bf15635c24422ccb1466182fcc325432c9b13e156508638d717e27c619c63aca50eb18e37c508e31b64e82b4db374294294bf1362ec3286589b2ac2346e88f1365183e8e72b426c9f05f13632c4a89107d15a248e330c234124ab1325985582f9ce35c6e8eb1665382044c9362fc5d89512230c718cf1b627cb71be6086b8508a51ce24c15cb301689e6786795623c39c618ca6586f9c627c538dd1b6186194488db112374374ab14e27cc11d65a8608ab0bf33c578df1ba38c4d89d0e71566d84282446b32c4e8e711227c5389303736c678264cb2b4c30ab19e36c6196a35c7595218e1be5d8dd14e26c5f8a91c62ac6b86b86d92639c5289b1c6608eb2c426430ce30ea1e4508528c336c4d8bf09b3742bc8f1620631462444f93210a618b535c2bc618d71d62845f8b131cb9))))))))
(br 110
(br 117
(k 8 23 0x36c4487a1824387f0bd28c4a8d90458490f4b10d116628c4e8db12a668b90bf1aa1622a85990e1a4354651a223c428c30ee10a6d86599a2dc5c8ab0771aa518b20652c44a8db1aa2ac142698711b25e8990c32d45c85e8d528c5b8ce1aa31c4a8db1b2162628528631265e86f9a216e5f85e8bf136558b90cb334750c30af2f45484398e36c518d90a32ac31c950db33417c6397e4885c8890c336c24cbd0d51322f4d10892a42bc618d32746c95a1961966183a97e196508631a62bc5b8b90d91022c4509521a62bcbd0df2ac9f)
(br 108
(k 6 17 0x14a6f83a95610e718931ce1c62fc7393213239cad0cb15637c5689b14635c698c31722d47393e14667829c668d137c7186b81d32c5f8738e312a3e8a919e588548a51822fc558b11c612e6283d95a1be438e73242acbd)
(br 102
(k 6 15 0x146314678811a636c5986f94a1664789d0c124c7186d89316638c678719322e4438b52c429c598e312a688bf)
(k 8 22 0x7396e17e2c462982182324588d71c6278638a119c2c4718e6162254648c50e238c7f0e71824e88f0349ce2744c8c917223c628cf186488608672b41fc458a110a23c5b8c51c6274790c11923446d88f18a2245f8e319e4b89f08b1723241cc618a732c528990b9162224e30a723c30c9715a0892c42dcc9196314478a50d129c2dce326c244658cf18e2dc6b8a5063254ab022c4d8811561ec628cb30cb11ae599be07931427cb71662fc608bd17235c33c9115a36cd30df1a632c5385b9c61c6678738679be648db17a35439cc128c2ac26c558e337c678bd12631c699521a626c658c913222c628b10a10c91c6588698c33146785197219e4c8a91666f8db17a2fc7386f9821ce26c5f98e244af0bf1821be518519a62a4438548e31825882c4df1d430c519720ea2fc2c9a217a1be658c31a6488618d327c1d45f9661c63046895a36cb5))))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 5 18 0xcb0e32dc4d8d711a18a6a8b311e2d42c4bf14e2845c8cf17a2b4488db)
(br 96
(k 5 13 0xe30e32dc638a717e1c66285f89b2c44f8911ae2245c8df)
(br 78
(k 7 20 0x5b8db0f62644d85b98a0b33acd509b1662c46495a254508b90451721c4628851862d44c8bd12a224d70b71262f43d89f10e254418c908b35c3c8b315a678a71a22345185e8b918a3445687b1b627c2e4a30c32ac2ac5b9421725385c94a16e2f4508a712a2fcd70311ae28c2e8a114e2e4b30c933cdf0d70eb2dc558a30c926c6d86b8df2944b8529aa17e3acb514e344e3)
(k 8 26 0x649c61c64d8c311a27c5c8568bf3ac3e83e8639862b45c8c937c4a8618eb14e1923f8618da2345689f31415a758d71be2e46d85f91e5e8758c90bd35c4f8c51862c46586b97213e30c8d0c936c508e333438c758c315225c31ca117a1425c8bf354671220cb10e2444d8b911e2ccad0439962dc498c31222fcd517629c42895142344678d71b62342cc5386a97e2b46d8568de20c5b8871422ac6b8c937c35c6f8d11562c46d8d538c6691608d0b92dc648a715638c669161c6658d108b16e344538b113e2e4d70eb19a618bd2940cb3accd1b629c5f8c518e2545e8d111a162162658a518a0b26189513e21c0fc6d91a1624c86282597e234bd04d97e234659126f8628df14e25c638568b71be5f9c61762dc23cc51862845c8bf18e36c284638c31362245e89513e21cdf11a38cd50718a52dc448759763146188d13e23c638730b72c45c9ae12a27c6688d1d6678f20e31e4b5)))))
(br 106
(br 117
(k 8 17 0xc708513a20c668c918e1265896616a4f8a90ab2ec2ec588bd0b12cc2f4910772642dc4f91217a508a50d72a4e70b70bb1f45e84f9522d46184d0da334cb06f0a9324324870608ba4a8549761a63246106123c5285089514a2244b08f2446198a136294458b109b3144b87715e16e638308c50ee5e8308c51865d8578c32642bc498d312e2a48f2b419c6688308927c4c88f0971026184f8832a41326695616a488c709f0cd274bb18a5385d82499220c2acc30bd1d4508a50a70e6488890df2a4324b50830be568418ad23cd1)
(k 8 28 0x5d85792e274548b510623c3a8890c90c923c378af0af2ecd338c668d71220db284528d10f2224468810ea2543788707735c3689108a20c2fc5c8c512a284618618c72ac7185f97617630c871223446b84796a428618a11b64f8508d118638c3b8d3274274448d11426484284e9562ec4b95212a35c358cf0e31d45f8689622946286893a1c64f85d9661665095e0d72ac2e4c319e2846885998a2d41567190e1722d49110215e34cbb09d29cbd0db18a35c5f8a71c62ec314af0d32ac9b37c568498cf15e13c448610d31cc2bc850d31725d822c439a65489d1422642f45d8d31721ec2e4950b10cc458114bb244508244d31425585c9022a4df1921562644984a89f17e314539761dc3086f91234c5c8c9304304558d315227464889334e7))
(br 104
(br 115
(k 7 22 0x698a519a136638750f62e42646b95e2ccb70921e45483a8a90d621c338669a62d45f88d16633ccb0b30eb08a1e4bd19e20c4f85e8a126c3ac6693224c214c90cf142da8648cf09c264648821a6468638cf17a5284c95217a558669965184f8cb0cd2ac488a30d722c6385e8d72242944c93a13249982093304c5)
(k 8 20 0x638a519230c5c8d706521c5889511a0de0952dcaf0fe22c479a61a63149f06b95e3148306996e264ab38c6689115215a0ea4e88f0ad34c2dc950d323421c6b88f06a1442d8e32d4488224c928433cc70e33342dcbf0a708738c6497215e2846b89b17636c719321962bc2bc9915a1c61044c8c714e508a90bf23c3347196a314b10b908732c4c8e31765e8488670cd2545f86d0ea27c5486694212a2e46386917e658288e617e4e82a4cb26c2245e96a19a418334a1264679566f85a88518e1245e8c51220e32f46289b1162ac509be1925486094a17e668871860bd2542f4c516a3345382499e294619460b52145e8d319230c668b914a3a8528a309f37c38c5296a2ac8f0cf0a717a6f85397e30c124cd0c91d45488f18e4c8578c51321924f88718e23c314c319a14624ca12b4eb))
(br 102
(k 8 22 0x12218e4d8bb16230c5582a4790ce31c31cb11a62e4cb0bb1a62c4a10d7136254568cb2642f4368c71565b85e8cb1a628c5c86b97624c628850cb14e4f86592a14e648af304e71b62fc52839c6d8b318e2dc628bf1863c8618db1723385191215617a508db18621c5f9a61660d25e8bf0ea224550db0ce34c5c91a0db2944887511a254638ab17e32c548c31ce29c9b09f0770ae6d8c517221c4b8e70d32dc32cbd05730c294a92c419c991ae0d328442867324df09b07936c26c204c50fa2b4d70d22d44a8a719612636c608792f42b4658ea16a5f85b8c129416e658679ae16e5f84494a1963485e8d72cc550598ce6487385c99e324478ad0ea2ec9909f19e2ec528db1661963f8c918a5885984b9b632cc30db0932dc738cf10627c3b89517e1766489917a29c6193a758e3)
(br 100
(br 115
(k 7 26 0x14615a34c5286d9361446186997a2fcc708b1b64b86392227c3e81f49b3ac28c1d46b13e33caf0c71b6548718db1165a82845f89533c718911d63d8569261a66587584489331c5789f17a5b82b48b1d62bcb10d315a538759320bd29c4c85f09327c264bf15e608c5)
(k 8 23 0x2dc31cad19616a428638c218e2d86389e18e5d88b13e136518a512e2543e8468cf13e698478ad0468fa34ccf09b2dc2d45297a0d2458bb07d2fcc138c4c89109913e2a44b8a511e1d42049d0d30af2045d98a1c4204ad0b91ec3146196222419e579b613e1625c8db0af33c448bb17a658408229521ac5d89918e2b49b05b8be2b46587b13e35c5c8a518e5085e86d8cf32c6b8ad29c2944e89b11e2e4638bb2fcdf0d70d72546d86f97e1c64d89304392a24ccb0db2941ae5489b0db37c448b116a31c6995a1be35c990ad0ad35c5f96e1b638c27c4b97a1be52857916254518bb16a5c8498af09338c5e8a91762ac4b8569a6194c53ac31424cd71b629c5088d15a33cb3))
(br 98
(k 8 23 0x6731c6b94230c274970972a45c8b316a2143c87512a2c410e6587d04f8ba1bca334c0b25282c962142568bb16e2d45c982718af1221321a432c578b316a34c2bc790cb2e45d986196528890a52fc2949f1ae0ca176448ad0d22fcbd0c31b65b85985998636c4f8cb16a589be08314e24c528639165687f12e2745087513e2e45789907f0b11326d84e972196114911521765e84d93e18e5f8a51426f85882f825cad1be438b532c6b8a515e2acc139c2c46b8e315633c38c7398218219e6b9461a6568598d31c629cc30d716239c6186b09738c24c9b14e2cca509b0930b67186f8d21c65c87191230c5996e1be2ec1a4a315a2c47187393624c558a72f4eb)
(br 96
(k 8 20 0x5e86b9762c44c879116116508a31262ac618c717e0fe29c5887d17627ccb39c39cb916616a0f44e8508db07d33c274738a518e1e8991665f87384c94a1b4328509b62144787916443833cbf09730c528b31721ce6592a26c39c4a8a528c1ce2c97a0a1294658db0bf33c478b316226c5e95a15a36c699767185f8b514e2bc38cb714a2e4738bd18611e658678cb1ce2e45294617a1a65f9b619e172538b50d32dc528a10f210a6d8991366b867827ce732c7189b17a2fc2f4d314a36cb10e317a39c2c4d72b40426d966758df)
(br 117
(k 8 20 0x1be0ea7389f10a2cc6d8c30cb38c698bf0cb33c32cd704a9be4e8a50e71c632c6b8d313e5684586b89514667893166126538e308b1c65682508b17e5889f12213e29c718d719c1426b8c314e4e8db2d422c22cb50df39c6383c9c636c6b87195a2844d86f93a294488d32a436c27ccf17629c35c4f8c3156718539361ae15a5d8950cb38c254c726420c6b8c713634c5194a1b62bc738cf0e335c32cd30df27c4d8a72c4b905c99e1c43f8ab14e24c19cc70fa34c1a66794615e6d85a95226c2545987d1422a45c818c9f34c4d8b532c39c2e4db17e18e6589d2640ce6d8699960fa718df2b4bd)
(k 8 22 0x31c5182ecbd32c4a82fcb905588708916631c51972294bd15e26c459960bd38c5d8cb1366181593e1c630cb737c1722dcdf0e230c548b534c37c5c8cb14a2a45f8a133c1c62dc5a8bb18e29c6587d15e34c498b913e5e8cf35c2e45f8b31962ec31cd718633c698b52b4095102294e30772fc5387196631c31ccb0d31864385f96a1c6508b715a26c4f9be35c679620c72e418e5c95a294498a91422c4488971a66d82b4d309131c6789f1ae2845f8db0bb0db2dce308111a38c528871ae548718cb1be1a66186994227c5f8598d333c32c690d32942bc5b8cb17e27c348bb1d4b90659be2ec6d8d719e142639620a131c6d8678b714a27c6b89b1021466d895122698a90d32e45385f8c3176172508a937c2dc6d8df1c437c4e96207f34c6f95a5e85e8b519e1525d8db1c635c658b7264e7))))))))))))))⟩

theorem closed1 : ClosedState 2 238 (Nat.shiftLeft 1 1, Nat.shiftLeft 1 236) := closedAll.1
theorem closed2 : ClosedState 3 238 (Nat.shiftLeft 1 2, Nat.shiftLeft 1 235) := closedAll.2.1
theorem closed3 : ClosedState 4 238 (Nat.shiftLeft 1 3, Nat.shiftLeft 1 234) := closedAll.2.2.1
theorem closed4 : ClosedState 5 238 (Nat.shiftLeft 1 4, Nat.shiftLeft 1 233) := closedAll.2.2.2.1
theorem closed5 : ClosedState 6 238 (Nat.shiftLeft 1 5, Nat.shiftLeft 1 232) := closedAll.2.2.2.2.1
theorem closed6 : ClosedState 7 238 (Nat.shiftLeft 1 6, Nat.shiftLeft 1 231) := closedAll.2.2.2.2.2.1
theorem closed7 : ClosedState 8 238 (Nat.shiftLeft 1 7, Nat.shiftLeft 1 230) := closedAll.2.2.2.2.2.2.1
theorem closed8 : ClosedState 9 238 (Nat.shiftLeft 1 8, Nat.shiftLeft 1 229) := closedAll.2.2.2.2.2.2.2.1
theorem closed9 : ClosedState 10 238 (Nat.shiftLeft 1 9, Nat.shiftLeft 1 228) := closedAll.2.2.2.2.2.2.2.2.1
theorem closed10 : ClosedState 11 238 (Nat.shiftLeft 1 10, Nat.shiftLeft 1 227) := closedAll.2.2.2.2.2.2.2.2.2.1
theorem closed11 : ClosedState 12 238 (Nat.shiftLeft 1 11, Nat.shiftLeft 1 226) := closedAll.2.2.2.2.2.2.2.2.2.2.1
theorem closed12 : ClosedState 13 238 (Nat.shiftLeft 1 12, Nat.shiftLeft 1 225) := closedAll.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed13 : ClosedState 14 238 (Nat.shiftLeft 1 13, Nat.shiftLeft 1 224) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed14 : ClosedState 15 238 (Nat.shiftLeft 1 14, Nat.shiftLeft 1 223) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed15 : ClosedState 16 238 (Nat.shiftLeft 1 15, Nat.shiftLeft 1 222) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed16 : ClosedState 17 238 (Nat.shiftLeft 1 16, Nat.shiftLeft 1 221) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed17 : ClosedState 18 238 (Nat.shiftLeft 1 17, Nat.shiftLeft 1 220) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed18 : ClosedState 19 238 (Nat.shiftLeft 1 18, Nat.shiftLeft 1 219) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed19 : ClosedState 20 238 (Nat.shiftLeft 1 19, Nat.shiftLeft 1 218) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed20 : ClosedState 21 238 (Nat.shiftLeft 1 20, Nat.shiftLeft 1 217) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1.H1 := by
  intro c p hlo hhi hr hb hs h3 h16
  have h1 : 2 ≤ p := hlo
  have h2 : p ≤ 21 := hhi
  have hc : p = 1 + 1 ∨ p = 2 + 1 ∨ p = 3 + 1 ∨ p = 4 + 1 ∨ p = 5 + 1 ∨ p = 6 + 1 ∨ p = 7 + 1 ∨ p = 8 + 1 ∨ p = 9 + 1 ∨ p = 10 + 1 ∨ p = 11 + 1 ∨ p = 12 + 1 ∨ p = 13 + 1 ∨ p = 14 + 1 ∨ p = 15 + 1 ∨ p = 16 + 1 ∨ p = 17 + 1 ∨ p = 18 + 1 ∨ p = 19 + 1 ∨ p = 20 + 1 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closed1 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed2 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed3 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed4 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed5 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed6 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed7 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed8 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed9 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed10 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed11 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed12 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed13 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed14 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed15 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed16 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed17 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed18 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed19 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed20 (redAt hr) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H1.result
