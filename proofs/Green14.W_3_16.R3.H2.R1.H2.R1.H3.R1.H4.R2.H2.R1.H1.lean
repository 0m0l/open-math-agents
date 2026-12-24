import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H1`: the innermost unequal reflection pair
is p in [42, 71]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1_H1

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
    ClosedState 42 238 (Nat.shiftLeft 1 41, Nat.shiftLeft 1 196) ∧
    ClosedState 43 238 (Nat.shiftLeft 1 42, Nat.shiftLeft 1 195) ∧
    ClosedState 44 238 (Nat.shiftLeft 1 43, Nat.shiftLeft 1 194) ∧
    ClosedState 45 238 (Nat.shiftLeft 1 44, Nat.shiftLeft 1 193) ∧
    ClosedState 46 238 (Nat.shiftLeft 1 45, Nat.shiftLeft 1 192) ∧
    ClosedState 47 238 (Nat.shiftLeft 1 46, Nat.shiftLeft 1 191) ∧
    ClosedState 48 238 (Nat.shiftLeft 1 47, Nat.shiftLeft 1 190) ∧
    ClosedState 49 238 (Nat.shiftLeft 1 48, Nat.shiftLeft 1 189) ∧
    ClosedState 50 238 (Nat.shiftLeft 1 49, Nat.shiftLeft 1 188) ∧
    ClosedState 51 238 (Nat.shiftLeft 1 50, Nat.shiftLeft 1 187) ∧
    ClosedState 52 238 (Nat.shiftLeft 1 51, Nat.shiftLeft 1 186) ∧
    ClosedState 53 238 (Nat.shiftLeft 1 52, Nat.shiftLeft 1 185) ∧
    ClosedState 54 238 (Nat.shiftLeft 1 53, Nat.shiftLeft 1 184) ∧
    ClosedState 55 238 (Nat.shiftLeft 1 54, Nat.shiftLeft 1 183) ∧
    ClosedState 56 238 (Nat.shiftLeft 1 55, Nat.shiftLeft 1 182) ∧
    ClosedState 57 238 (Nat.shiftLeft 1 56, Nat.shiftLeft 1 181) ∧
    ClosedState 58 238 (Nat.shiftLeft 1 57, Nat.shiftLeft 1 180) ∧
    ClosedState 59 238 (Nat.shiftLeft 1 58, Nat.shiftLeft 1 179) ∧
    ClosedState 60 238 (Nat.shiftLeft 1 59, Nat.shiftLeft 1 178) ∧
    ClosedState 61 238 (Nat.shiftLeft 1 60, Nat.shiftLeft 1 177) ∧
    ClosedState 62 238 (Nat.shiftLeft 1 61, Nat.shiftLeft 1 176) ∧
    ClosedState 63 238 (Nat.shiftLeft 1 62, Nat.shiftLeft 1 175) ∧
    ClosedState 64 238 (Nat.shiftLeft 1 63, Nat.shiftLeft 1 174) ∧
    ClosedState 65 238 (Nat.shiftLeft 1 64, Nat.shiftLeft 1 173) ∧
    ClosedState 66 238 (Nat.shiftLeft 1 65, Nat.shiftLeft 1 172) ∧
    ClosedState 67 238 (Nat.shiftLeft 1 66, Nat.shiftLeft 1 171) ∧
    ClosedState 68 238 (Nat.shiftLeft 1 67, Nat.shiftLeft 1 170) ∧
    ClosedState 69 238 (Nat.shiftLeft 1 68, Nat.shiftLeft 1 169) ∧
    ClosedState 70 238 (Nat.shiftLeft 1 69, Nat.shiftLeft 1 168) ∧
    ClosedState 71 238 (Nat.shiftLeft 1 70, Nat.shiftLeft 1 167) :=
  ⟨(br 115
(br 117
(k 8 28 0x2f4d30d331c4a8a91a20991b63447f19c1925e871142344548d522c1a2639121a2428449660fe4b85686724c344498c71e42cccb11a2bc17e6898217a25c638cb0f6234508af20c36c689720833442f4df1aa2dc304cb12e538c31ae0a735c578c716630cc50c51aa29c37cc111a2b431cc31322845a8438ad075074cb17235cb10890c537c4a8990fe3445c8cb162678478cf1a26684d8df0de1ac468a515229c3a8130952bc5089914636c618b717e334bb)
(br 111
(k 7 19 0x528658b32d4568db18a34c28c4a8c51ca2fc5289f2e46686a8b91b65385d97a0790ab394cb17e21c2acb50bf2944785f9b61ca538ad17a334a91863a41465e8cd1863145a86e8a51362ccbb1d2508598cb17225c558a715a23c2ecbd06715e2ecc30db294374b516e3a4b10671c23a4c7)
(br 105
(k 8 26 0x304950b532c6b8ad1361e4748558a32442b43592e2342546b89b11a25c990992dc26c4f88b11e508af075196304a90a51522dc2b891081284358ab1466885b9b63542f47484a9aa1dc3549b12e1da5584f85d194468b5077106508db2ec2343a8a91962b43c88118625c528952e41b63789f17a31c688cb1da17a5696611a20425cc90792cc5d8ab1a235c284cd14a1922a49f08f05f27c66982182768478791da27c598af2543b4ad29c14a29c3b84d14223cc113227c5a8b71662e45788d1ae2ec559c61861425c87318e2f431c769361ec5985e93e17a458458a12d4558af176678e5)
(br 114
(k 8 25 0xc115638429cc31b611e3389516a1824c87d152284598638c319a2d45c8a12b42ac5991615a5786191a1662645887116a1ec558e11422f4374bb14e5b8548c31562645788d16e31c588db166166458ea0c1156708831762f4318af116234618b316e5f86e8a10a136c7087095e264548b30c12ec4b8b7172344a30539a22f4638af18a2c45a8cd1561ec9b0a315a678304558dd1161acbf19a29c688b113633c568b91b60dd19e518c1264304568a711a61830cad2cc2b4648bf1823344d91e428538cd0549023d87111631c568a308b25c1cc6d0db2342b4b30c71523783687d06f2348919e2eccb)
(br 89
(k 5 24 0x288e315e1cc4d8e11a21365b8cb0ca2346b8dd13218e588c30f236c6a8bd1722844f8a7)
(br 109
(k 5 23 0x3e98e3388908e0fc3a85d0f625426c8b0ee27c618730fe2bc5c8b711a264508a3)
(br 51
(k 8 27 0x9131c718e90d12f44f8688e3264384690cd1c631c930c5091334650e9234384648911da2bc7192a146528628a516a658638732c4508558cb1c62fc568a318e3c8658e91c6324cf8af11a0f45e8ad0b63846b8a12a43346398619618e668c515e38c1f4ad0af30c31c7912a33c5e8a914235c7091215e2d4638cb1c63842190a0e931c659761766a86797230432c5b8e31462f4678ab1d235c5d8e111a3545084f152304669160d62f4768d11c62c44a8a917630497)
(br 99
(k 7 28 0x182528ad1561da518cd0ed1a43045a8e2182648b109325421ca90ab20c2ac5f0c11463246686d23c12a6088f19a5e8588e61161c4379d215a3a44786f1522a82ac8b314294688ab15a3a4304b11ba3344f8731f42ac17cb130c374588ad1563b4528a30de2f47185f0f630c3e96e19216e688550fa3345587b12630c9b1c21d238c548ed19a324518dd0e32b43d8548b52fc6289b1c2578748af33c3a422cb119a2f47084f0de3743e8c31462a4bb)
(k 8 26 0x6695e38c368bd1022843b8748ab1c232c3d86893219a4684d90a3743348f0cb1a24b8669063b45e8c314a38c7907195e4f8749760af334a316e22c5f89502a4a31a22f4428c31d25386894a1343e8619620a7162618bd0da718549c2186344518d509a2c47686b1c21f4890b12645a8528b119230c5186d132146768951aa57820ca71d24f84f98a1123143b4244a71261f4529a22bc5a8c30a3374748b11c2558418c51d21ec378c31c6384314891461c65884f9422946e97614613e278c51c22a47185499215e5c86a8718ea3143b0a91dc428b51ba5f84b89f10a2ec48899162384344c516a14a578a335c24c518c91722944a8e10bf0da548970972ac6b8c50a7334618b50ab3441945486f12e2547683299a2c49f32cc1)))))))))
(br 117
(br 103
(br 118
(k 1 0 0x0)
(br 107
(k 5 20 0x17219a538a507e17429cdb0d221c3648f106274628930ee2ac5b8bf1761824d8e3)
(br 93
(k 4 12 0x549d21947088916217e6d88f186234638d1)
(k 8 30 0xca5b8951a617e4b87199618c578ab18617e51881126314194a70c31c229cb10bf23c38c668c30b637c6284f15634c318f61c6388b90b926c3848918e11610a5f8bd1461dc638710ae29c448ab1721c66285f93617e478508b9146314b10df30c28c9919a3a86f8a323429cd10a70ca3344d84593a234608b70fe224508870952bc25c529952c41a44d92614a17c5b97e0d626c3d89714e1f44991e30c639d21d22c423cc11b20ee23c4a8b11125c85e8e628c304d108d1fc2944a8c71be3e8699022ac254bf19a6d8538d917230418cb10c123c2c4c70c134c498468d217236c6c8c11dc234a30a3162224428c11be194c50b117236cb50e31c26684c8e11c65584087713a3a4c30bd14e688658a712a36c518850c61e4398e118234c4797e3383f8529362342e4df0711be628659b23442bc5890e10e2c46d96a1b628cab0e930c1e4bf0a51463444e88f26432ce10c517a6984b8a333483))))
(br 109
(k 7 21 0x3743b8d114234cbd0af2cc4d8388a329c29c8308123c2bcc30c115a668538a52ec548748cd2dc27434ce915a1b25b8c910a5f826c458238e2568d31862a4538b70de6385c8a119a214528c717629c4d8931926b8688bf1d22c45b8a71422cc618a91566f8ed)
(br 107
(k 7 25 0x26c448a136432c930a72344784510e20c1acbf0f62c4194509c61d2428d30b31c63e85b8e31a63b871972126558ad0af08b2841bc930d21946487d0ab2244e89114e3044d8d5162628488d516238c598ad0fa5d8568ab1921746a8b314a2fc4d8b5176638ed)
(br 102
(k 7 25 0x2ac23c294d51463045588d2cc4c89b0a72f4568bb17214e6585e8d915a23c3d8bb2fc182688d511e314498dd1962045c93a1262742b8510e61bc5186512e32c468a516a2b43884e8a71262ec5a9b21b4364990f62e4b70bb324166284448e113226c3e8871063445e8d519c648b91fc768e3)
(br 95
(k 7 26 0x6f8cb14e136748539ba2d434cad18e15a6c8538a515e1544286f0f623c4d85d18e34c6e8b50ea3a4991c212a5b83a9561a26085e89516a384618ab14a304e31921be2946c8dd2ec364718569862f44d8ab1a23045d8e91a64e8ed)
(br 99
(k 7 24 0x6b29c384ab0f62bc4188f08126c32cbd0891741c8970c634c61870932196354708752c42c4a905e9227185c8dd1da254688cb16217a6f87686b26c2f4ab0ba568428af1aa2f470992122254b307f18a1f4569d20ed24c658e90ca374bb)
(br 91
(k 7 25 0x1c237c4e98a32c6e87095a1be2b41c9a70ca68c368570e623c4e8dd1963548b13229424c6a8ad19228c4c9b20b9274708e91ba1ba6589919237c4a8c613a13c2e8d51ba2344c86b12a196749661b2324528a71be7183a4d92d4364648b514a3a4488a717237c598992a4698ed)
(br 87
(k 6 22 0x6a85999637c4d8bb0ea38421c770c50de468658f60c129cc30c12642cc4a9a618230c7094a176558ad0490be18c5189915a1d4698a51ba14e4585d9661d26f87d2f4254b90619be2b4e30c53246c8ed)
(k 8 24 0x5882a4872f4698558c91062b4708b1102244358933144686991e1623a4428ab18a18a4984b2cc3745991238c354628871662d4c307f1aa34c478b31022ac688e318a51838c5889125424c871122b43a88f0ee0ee6189b0cb2cc1a25e8d51c2234619463a4528498d50ea2945a87b136214198550fa19c549926f8ed0b11d23542cc951c220c2c4d30792ac37c6e95a1a63f8b517238c6581a65e8d931447877196204748a50f62645a9923447692e1623743742585a9d2658d911e1b26284293a3043a84a89d0bd37c3d9a21661ba338df0f63282c4b32242f4990d129437c689061d232c598d530c30cb90c334c37ce31da5383c8d91a2324378a91122647083107923c3648d0a71fc2ace314a2c45086f99614237cc30c32b432c9d1da374bb)))))))))
(br 113
(br 112
(k 5 13 0x2bc6a9a60a33146798215e5c87d0c12f4182698b51b2428518e92ec2bcc315a1a65b8ab)
(br 107
(k 7 21 0x2b42dc689b208b1862acbd1a22144489714e23c5f9be1ca16e6c8e615a2943b8d917a638c504e8c5364728db1aa51837ce515a2942b45293a23c15c9916e28c648c51623e85c8a50e5234538df16e364af0df18a2dc6c8bf0df284458a71b65d85c8d915e698cf)
(br 97
(k 7 29 0x3a45887512a21c5089d1a318e13c398a10861c45c8650be2044c89d14e21c6484b9aa33cc10c71ac19e6089513a2445b1960c720c768cf0c62244f8990ca3546e8a12f423c2848710624c3f8970730b220c5a86519e4a85c96e1224f8e937c08e6087912e2d4638db112324538dd2ec3745c8671aa3a4388591963243b88914e2944c95617a5f8c503e96a1d25f8c510e324418811760ee5588916e25c658db14e2bce5)
(br 92
(k 7 20 0xa11a631c304930a13a4688ab1121ca3b4369aa1423985f1ba2b4548df0c71d237c558dd15a3246d90a0ab3546d8b11122b4af0c519231c578df1a24f8578c711236c6f8d114a5b8528589970aa6f89516e354628c91b63444985298e2b4cb)
(br 87
(k 6 29 0x1562545d84d0ea1844888513e17c4788d0fe2cc498b71da3945684597a2d4394db13a33c3b45b98e1da2acd30e512a37c698b51ba2846787935435436c7499e2fc5d8ed11e19e638bd1be608d9)
(br 93
(k 4 9 0x3a44a8bf16a34c2aca10cb2b46d8dd)
(br 82
(k 7 16 0x1963643446f9821be3185f93a15a6385f9b609731ced0a31921be6e8e922c31ca90a735417e488cb0e22c46d8d11d25b8638d91422fc9f0c717e374749660bf32c2fcc108728c598a90a32643a85b98e37c6a84f9926986a87910e3444586a9a63245a8e90ee36cab)
(br 72
(k 6 13 0x6585b97e3045a8d10c110a2846c8e534c1a2698e61da3945690e09d2fc2acdf152354bd05f9266385e8a916a2dc31cd10b72c476872956648639b60e52f45a89713a2c4394c91da36cdd)
(k 8 24 0x3543a8a11a2398cf1be1ba25ccb0551be0e6394c91da274608d528c1ca6e96e0d9374394a30aa284448631be1163f8398a12d4428a90d62587285e8c51cc5f8cf1961d4238e927c394b304c89f12a192508c519618a588e6394548a334c2dc394a913a0dc178bf0a317e27ca10dd26432c588b21521a65890a1a2354648b72d42fc7511e1a2598728c92f4568729d23e8728c90a116a6f8284a31aa1bc5b8e519629cd32ac2a46e9b616a1f4c70c517a2642489516e1da4b8d10c12c43048b0d31b25982fca10d9374ad0d31423246c9461b237c608bd1964286c9b6146448e90d908d34c6f93e18a304238a11662b46d8c917e3e8c58c931c34c32ca31922dc568bd11236c5f95619231c568c514237c4487f1d236ca90ab1462cc6387d39487)))))))))
(br 111
(br 116
(k 1 0 0x0)
(br 109
(k 7 18 0x488d910a274468e11621b2578589961a25386a8a518e5f8678d518e2bc4090e0a52fc669521521a6668bf2cc334658e517629c6a8ed2ac2ac668cf16e2ec689121c23646a8cd186508678c71622ec294af18632c5f8870a51aa508c50a71862c48f0812a4c9)
(br 105
(k 7 17 0xc51a23745585f92a2342fc538e52e43447508d1921ec9f0b92942e4b31aa172354578a11961965985c8c91fc4686a8fa1663a87694a2dc22c539a2588618d71ca3242c4c513e192328dd0bd192688648dd294374830dd17a1dc598e523c2f4528cb2fc6a9221026785d8d119e2bc1f4b112a354e1)
(br 88
(k 7 18 0xa71861ba6c87511e172638a90ed2ec4d8619662d4558578d918e3246e8bb0ea6a8bd0c30b21425c8b317a1462d83c8f61246398a13a22c23ca30ce254558b517218c548851b22f4d104a9ba27c6c8b31862a42ccc50c52e42549d0dd192688539561567686e8c91522bcb50892f4639961422f46c8af16e234e1)
(br 80
(k 7 19 0x1ae2f4314c30cb1a24a87713e0fe5986b94e12e528af05189318a659ba18a30cd90c32e43945e91a1ba5a85e84f9662e4728d13541726585196635c6c8af1362dce108f0a322c7283995e29c468ad0b73742ec6c94a30c29cb90c3354c90d51ba3846888f1b23245c8c318a28ccd)
(br 72
(k 7 20 0x5f86c9ae344628629aa3b4314689921661c25e91e16e468688b714e2b4469061923e86c92a0ca2ccc30c537424c598c91865a86a8b517a1447285714a27c768dd186558618ed1aa19c478491ca1bc5a8c91565c8728b91923845a8a521427c3b4c31ca1865e85e99a29c2f4a51522fc3e86e99212a709960a51563746b8e122cbb)
(br 68
(k 7 18 0x126648b915e2ec2e4a511a11624c4a89d14a2045a8a90ea6585297a07532cab0bd1b26b86c851992568408ab0b9364658d73b43546b8cb1762dcb30c91ca35c6587292e15a2c86b94a1924d84b8d71946349f0cb25426c5e90e19e344408ea354354b30a92dce10790ce324598ad1c228ccd)
(br 64
(k 6 18 0x3842e4cf16e2f46a86a8ce31432cdd1da1462dc6e9b21462dcc30b51963a8558a926c3b46c8a91ba1d45694a15a5987097617a29c768e115a3745c9920f22a4558671963246a8e11a228ccd)
(k 8 22 0x1166487d0612cc3345f8c916a394b90c91aa2fc728cf11a5186c8c91043785286797211a768a717a374cb05c8b532c548a3254192308d92b414624cc91aa2fc6b86c96e1925e8cd34427c598cf0b51665c85e89d2942fcaf19a15e2ccad0bf1aa2cc5c94617a3944f8d72dce107709d2e4649861aa324678e11ca2a45f84e8932dc3846886d11e2a4728cf1ba354a30d93365786c9da1a233ccb067334344b50c91a235c4598a1aa164c326c2d46a8b31ae2fc6685497a13a4587095a1a23985690a04333cb908b13a528d198e30c184ed0d11d42e4a71ba5585486a8ab344468b718e384528cf0a92b42945792a12a33ccb0c52cc618dd0e128cbb0b90c9184598599b20c92e46c8ab32c22cd50cf0ed2a4728ab19635c9b0771522cc3f8cd1b22f45b9c20b50e624cab18a2b45e8c90b92dc6c84d99a35c6e8d53442ac6598631c79)))))))))
(br 109
(br 118
(k 6 19 0xc117224ccd0b3136698668d70ce1dc628a523c3045d90617215c4f8811660ec4989b0c534cab1121a6588659861d24a86994e09d3345796e3545f8ad)
(br 105
(k 5 18 0xc5162748c71aa2f44a8af16e334518679c21c2598dd15630c688e5)
(br 104
(k 1 0 0x0)
(br 93
(k 5 14 0x6c8d519a30c6b88311a2cc6e8558539ae374e51922a45f8c5)
(k 8 24 0x2c431cdd1c22845c84596e18e3986d15a08b3a47094a30c35c708ce26c1561fc2a9c2668b30cb0d72ac708b718616e4d85b8ad0963849f07319a5c8b109f1362646590a156599ca0991167294e1d2384bf05c9ca3a431c9b0c31c2478728e127c284538fe19a5b8bf364394394ab16223c5c8990e527c31ca70e5224224608b11423745c9862cc5286508f1ae7487497e14a708628c31c23345f89936435c708fe488748d71c218a3842c49b1722dc4c8b31ae374e50e910c3345c9b21d2458728a129c32c5b89f1d22545c86118a22c730dd13e3346c88f12632c4c9822fc9d0b70b91c235c6e9ca1c26c8890469ca6186e8d733c374a70c31ba33c238cd0c2274458a53046a86528c3a42045588d1962dc4c85095a7287294e0c13949f0e91c2638c91ae548728911521ec708b711a35c658c313a1d2384c70e52cc384b9061893152708bd1ae2cc5c99a1d21f44589911e30cc10e12fc3a4c914a364af)))))
(br 107
(br 116
(k 7 22 0x7f2d42e4a70d522c2b49d0f22f4448a513609b22c29c9f0be1d45884e98e21c5c877166608528752342f4a107931620cd10c710a3e8589262642c4368a10b21d44388d13e14e4585891e2cc3b89d17224c639b21222743e88d0d62ac598b52dc31cbf0769222b4588710f22342b4ab09120c438b71322e4d3)
(br 103
(k 5 18 0x378c10e517423872996274418b912637413e22cc10fa21c569c22dc528c51922f4538ed)
(k 8 35 0x6c8dd16a68c398d31662ec769910de2f44d8d10a31742f4a70f622c558750e11ca508518e11561ec5988b1b22f45d95e1b23b4c90d11c2528688c30ea3645287f1da368708509ca5f830c509ca3b43b47293e314688728e117e3445297219a5593217a1326189f13a2fc6284f9c22bc4588719a284688c914a6087285595e3246e8a118a3b48f0ed2dc3947686c8c115e1ec6e9c21da5b8518af11e1bc318a70f626c5b8692ac3b47117a4182cc5d8c315629c5f87b0ea26c459ca31c628c90a33846888316e0a3394528c71922ec378dd364930459c22ec358a70da2f46883c8708de1746c8630fe26c608af1322f4458bf14220c468dd0ad11a3744d956728568c127c384c90c31a23845586d15e2442e8d3132374649da4281fce10893b4728599421ca498768da0d92dc6e8c10e65d8a70d32f46483b4c72c4cb05a8ab17234424c3c89726c4e87315e2ece51922ccd5)))
(br 105
(br 114
(k 1 0 0x0)
(br 92
(k 5 22 0x2845f87716e2644a8c106e1ec658c50e9364638c919a2cc5787f1a228c618dd)
(br 104
(k 6 22 0xb516e748c91622543586d0fa2fc3c8bd1461dc14e508bf1763043e86f1461ac3b88517a478669c22cc384dd156314638d9)
(br 83
(k 5 21 0x3042d46c8c5122264e90b611a5d87498e2a4588a50c13243b4af15618a508629961d233cb70d92cc668d5)
(br 99
(k 5 16 0x5e8990a3374608ab1863545f85519615e32ce90b12dc3749f08b314648e1)
(br 63
(k 7 21 0x16e23c5f8214ad06d2dc5986f33c3a4bb1160bf3646689f12233833c6695a2449b0ee1b24c8a3192192608cb17a3146e8528c10c894a2343b8be1ac458a30572c4374748cb13e1bc3d8cf25c30ccd91e1cc668c90ad264ed0c51b21d4648c117a2dc598cb1ba384d5)
(br 58
(k 7 20 0xbd18a2cc438cb19a18a578c31b262c2a8731423545b86788d10e22cc58510be1ec6a8a1166364608cb3842ec6a8cd18a32c378c116e748678679da3145b8d516630c358af1b43a4508c9316354608b323c33c6285d1462d45e86d0d62cc77)
(k 8 24 0x2446486c99e1dc5886284590a558af0d90c532c870678d91665691a176364648f619e5183e8dd15a33c2387714a2bc4d97a1926183792a0ad0c2648bb0ba22c5791e02395a1646290a2bca90c133422c0acc115628c164568ab2cc3647119a4c9da2845b85b8dd14230c4286e8972bc6c82dca115e1623048533c1aa6790e19e3046a89117a2645b8a51ec354953841765786088b3643b48510e1aa588528850a126c278af33c3645896e152628254c51765586c8ed19e2a46092e1da2d4668c532ce90ed04938426ce90ed28c5485192a23419e6c9a11463744286e97a45828ced1d2374458ee1c23a4550ed19e30c2799a1ba314648ab326334cb0cf1d25b8658d90ba2ac308950ee2bc648631862f46e8da1ba3146a8d915a33c588b72cc6b))))))))
(br 103
(br 116
(k 7 22 0x5b9421624687293a13cc687312e324394bb0f230c5f85084717e17a618c91da608ad0c931c25c5f85f8e62b4a70609ca1624289f0ea31c4b88b1ba2dc478fa0bf394394af0e22c4639520c11cc4b8a91165284d84b9161ccb90bd1921e43b85f0fe10c324ad0d62fc5c8d5044932508c709927c2dca509b1723545f9522cccd)
(br 83
(k 4 15 0x21c618611622fc648d11ba2a4668a10be294658af)
(k 8 35 0xbf3b43788d10a224478990d61ec628d51621f44d8ab0c9304598c31423442ac5c8339b21b2588810b11ac364870d92b4364c909f15a5086c88b1d4192499367086c96e374126508750e212c318d918a0c52ac4995222c4789913a3445b8b307e3743748711230c30c5f93e17e6a8649622b4e50ed0c33645686c9522dc30cc51a22c436458992354a30cb1922e46a8dd0f219c6189d182364af0e51963046e87d1922e46a8730d9093324618bf1ba7686c95e1265086c9461da4f8599a22145896a1ca3b44d8af19615e648950e52fc2bc688e11cc384b30c12845a8d51ba5d84d8bb1ba3643b88f15e2ac468d517e1ca648710cb3b42bc658850e2314731721ba3446c8871aa2543286f17224c810d5384568c320c2ec5885d9da20c3a8891422b45b8b31463446e94a0c310a768c915e3647098e0ee2045d8791823243689f0932fc2a4c51ba2e4598d51b22d45199a1da364bd)))
(br 101
(br 118
(k 7 23 0x5789d14a3441ac748e12e4314730b91bc1b45794614a384710d91ca4a83a9362f43147096e1ca498688d91ca418608af1ca558728fa12e384ad0609c2314bb16209514a234e90e96542c4ab15a5a84b88d18e2d47287b2fc2d4c3)
(br 88
(k 5 26 0x1fcb50c6344408590fa24c5989f1563145c8c90de2943c8dd1aa284568a717a28c5d8c1)
(br 99
(k 5 18 0x1ca172126668af1762fc4b8a70fe748b50ba28c6a8c11ba2f4708a5)
(k 8 27 0xe1274628548c51663444d8930d11e42885995e15c509d21a2294bd09f1a23a862972354cd16a21c4588903c99a234388951a230c6a8a309f3843a88715a2d4648dd17e6c86c8cd152174528c917a344558d50c630c3b8a31b42945a8c915a1d44e84b17a354688ab14224c518cd29c25c3a4cd16a3442dca107b2a42dc830b517e1ac628d1316144418a91a430c9304e96e3a8570ee17e2d44a8d10ee6a86195a186448539921023545b8cd22c224648d528c2d44b8c988d334b30c51aa30c354b72bc11a5b84f0b5354618ad1462bc5f8c92ac2ac628cd0ea0cc498628ee1aa4d8569861c4318bf17a3446f3942bc6c84d9ca09d334708571ba1ece90dd0af3347f0e91663746f0e51c2374bf0dd32437426ce529c324628e919a384730e1244354a92ec2245a86d15229c3784d0ca22c4e8b919a254628d913e2fc528ab1a2374c1))))
(br 99
(k 7 29 0x4185c8dd3243a87d12a274394c315a2f45d8a711e334628a91b21ca588729aa1ba558b30ca2d44b8608af1a230c588b915219a5a8579162ec3784c8ab16a4282dccd1a23546e8af24ced04e90a3646685a8cd1862ac588c112a364af0af0ce3648f0851f43241eccd1ca15e6a86a8fa15e4f8c524ce909119a1826e8ed176126688ad16a2a46c8bd1925f8768769a23642d8bf0ba28c4f8a7192528e1)
(br 97
(k 8 26 0x3843346a97a314384a30a11d44c8c90e12045787704f9b22ac1f8850f62643b89110e334b30d51822d4578c61b23346b0e12c43147f1723445287097e2b4538b705f18a3545a89f0aa2443a8a115e0ea254508b515621cc11061823e8b715a2645f9d219a1e45789d1462d4558b11022e43b9da0e92043a46882317a608a309f0bf28c769721463045c92e1b22e4344932dc2dc5999a0e11362f45389917c5f86b166204488890f61844193a1a23845c8b51d21cc5e95a172324748c10d211c398b512e558648e916e364488952bce5)
(br 95
(k 8 30 0x1461fc3587311e708709761c24289510e1bcc116e2d4508c91523545e86d172274538831b20b930426c708631162acd50b923c5486098a19216e314e11ec2a45c8c11ac136709461b26e8304e11dc384354c91ba3147d09b1b222c558c516e3986486e9b24186a93a1c2374bb06a992384af0b71aa5e86086088b18a6487519a364358bd14e274850e12cce51a217225c364d515e20c398ab1ba3246287d0b53843d8bb1662344a8851521ca3645496e071364ad3b43b4a50768769662a4528d10e12f44187689910a11c568c516619c478931dc2145d87b1362844993e1265b8499ba6685e8d116e1bc5689f13a374578da1525c8a70fa1ba1aa5e8af1261ec5c8bb1422a4599ca1c224c6e84f8e117620ccd1423444e8a5304e9)
(br 118
(k 8 33 0x17a4d86a9722041261b46880b0ea314598a31ba5b8e5224364b10dd1ca4f826ccd29c1942cc891242dc5e8931622245f05b97a1a4cc8c1162166728fa0872cca50b31ba3d8399321dc334324d922c25c6e90a1d21366c8c918a3743d8e520c2dc6e93a16624c7291a1ca2f4ab16a0d5334e59bb0cd2d45e8c512e3745186e88318a2d43c84d8a713e648d5304728a51b20893342ccc51722946e8d93843641926e9823546b0bd1ba28c6c89918a1366488b2dc1aa358bd1ca2944e9560c93a47284c8bd384338a9166274528d9244af0af1b24a86c95a03d98a14e4f982364728d113a13a5b8598c11b22a4688e21d25286492a16a568dd0e11ba12a7295614a324488dd2c4bb)
(br 116
(k 8 26 0x136668d10ee24455827c97384334b515a19a6c8a51ba1aa3346e8fe1aa2ac4c87f18219a468499b2394448710d53444a8b11c21c22d44794a1262c4708650961644b85713e23c5289916a6e84b8d12041261fc5799a3643d899314b30e51823246e8c51221926894e1825488306d13a25c334bb0be1c44c8669062444a8e10ee1ca598489722a42f4d114e1a25a8669921ca3a8729622945084b84c8d134a70cdb80b04a1341b8a90c61c42b89f17620ccd14214a274b518a2f4d90bb1b2294628d11021d45a8a713a114468a11ba3243585f156254588b3224b7)
(k 8 27 0x1821827285f0e61b44089d17a3642d8a914615e568b51421c2558a512a1c22ec588b51521cc2e4d11b22945e96e16e3847b0b7146648708b90e52ac3784595e2744389f1b232452867112314d50b13742f424c628d91aa254438b514a3745587b142709660d50e53842688911a5b89914a23c4d84716613e6087299a2f4368dd0dd344648fe1ba2ac668b310a3244b8af29c0b73144287295a254508d11327086291e1c26c88b14e0cc2e87b1921ca6a8b910e37477))))))))))))))),
(br 118
(br 114
(k 7 23 0x990d929456897166384384658b33043045a95214e3646f0971c235c7306b99e2b47089f21c16a658d92545e87098a16e3649b0e133432cbf093182364639620cb2047098618e1cc32c8914a234628d51826882bcdf1ae3546889b19a31c608d92e42ac6f8c112a648bb)
(br 112
(k 6 24 0x1926c89f18a2dc478459961dc5589317a1843c88515e2d43f83b8b30772dcc11a22ec314518a70af2dc5d99a18220c5a89315e21c6888b14e3143d92e1025f8c3)
(br 93
(k 1 0 0x0)
(br 108
(k 8 26 0x23c4f8870f21a64a843112274518651261ac53877162344458698608bd2444c89f0bd2541d4688e91ba5288b0d31dc27cb312633c589562a42546597239c29c3a448972274518ad1aa264548931a22c47391a0d33045586b1622f44c851996354528b915239cb50ad0b72746387319e29c5a8dd1561a4738679a615a2ac678e70e23743390e5f8538931322744586792215a4685f90213a26c4595218c2a46b0b72c45e829cb72ac39cb50ab3746545e8cf1623484c92a648688c71722f45383c9621026484d9662d4cd)
(br 102
(k 8 27 0x20cb30e926c478579322f438c9f0439d2354718c328c3544487b1c6428698da15e3c8648991723f83a8309aa28ca90b310e20c238750421e4548b918e358638b917e3886a8a307b3a45f93a1863a4718bd2941522e47193639cb50df35c30c638d71ce2d45c8af0449024a8498df27c2bcd510a1aa172388d61aa28c9d09315e1447194a1884c8c929c1c44d96e1722a4c50d718a1dc368e312a20c6f8d516e6d86f8850d316a518b71c6354b10bd0a939c428e318a1e42dc9b11a3245c8e930430c5e86b18a2a429cc10c12dc5f8c71323a4d1)
(br 69
(k 6 25 0x2c4850da31c5289716e2cc3a86f9721964889915e31430c831ce1326d8739a212e748d709d15e26c748b3156344718e70da254c919e374548b5)
(br 96
(k 7 31 0x1c6c89ce0a31042b59134c0a49708316434c711b61a6678738c51b63986998e1c65286794e12231c6286113a1c4528cf2ac34c1e8a52a42b42acc716229c678f61560fe6591203d16a31c438a712e1ecd318c5b8d511a26c38c3c89b152234658db214136698b51aa10e678db11a3585e96617a39c678b71666485589b0fa2dc638690e22b4548a53442446489b0c92b4468591621e4318c537432c718db0a739cb908517a748df)
(k 8 28 0x588cb1d21623a4ab15a33c294c31361d4538679521cc2b4dd11a0e9314950e718a5985691e19e374558330da32c398652f42a4224cb0c33a4398a71ba408478c51662945488314e234568751d24c9a62745c839ccb1c63542fcd10ad20c4d8dd17a2e4184d71020da0b135ccb3a430c6889b16e32c7190a1aa1c6738b912e35c6e8cf244136244ad1aa2dc5c8dd1c63446b952638548b31862e44489332404b2ac34c952c47487499236c4f8b70c91d23284b86731418e588c516e24c6d8d71d2324790629964485c8bd1921fc5b09d2b43145c869186194468b31ae2b4648e916e29c911360fa324568c517e1e4294db0e32ac4d8cb1d2428618c91622e4d537c32c6f8d513e2fc26cc918a374748db0c25786f8b10b130c538bf0e62645e8db1ce35c6784d9922b4628a904f9462a43a88f14e33c7189b14a324488ad1b66986589313628c6a8da1a6224e91ba25cb5))))))))
(br 116
(br 110
(k 7 29 0x628b1122758b51ae22c2d88f14a24c4289d0eb2843d85e91a1863a8ad0eb2ac4d8b917e17e548a30db12a1243e9930c9284618bd0ca1fc4b9821525b82bcab162324358b31162945a88f14e24c3acbd15a2e4e505296e2745087d1122bc678830c52fc658b533430c5288f12620c5588719a2b4d9)
(br 112
(k 5 20 0x2d4344628e33343089112e0bf39cc10d32242fcad1b61a64e85f8b72ac2a45e95e32436ca71162cc5c8bb)
(br 102
(k 8 25 0x32ce50d21bc338d114618c358c51c61422b45c99e22433c5689911a34c658ab2746c868966156528d50659a23946284712633c5083d8c63544485495a28c7197e2ec2fc21ca918a2ec5998e2d433c648d508d2cc638871c6136418718e21c65a8719562f424cbf18a13a658d91765785287291a3444d8630c5224388870d21364c84497e2d432ceb09511a2245189d1ca598c919e2ecb705998a2a43e8d316e1646a8890b72bc1e4d908131c5a89d0d90623586c8931562fceb0d9284738bd0638bd19ccb17638c8f)
(br 95
(k 7 30 0xd30751966789b1560d4348d70c61ec6887f0d30d3274a104e8856c4b108913635c678a51626d85294e0a736cad0eb1a60e44187b09e25c398da39c1424e97a38c498468689a636c558b713639c7187f1e4304548718fe628409aa2bc24c6a83990236c6288919618a34c3e90629cc70ab14a1b44988f1c63544d89718e304294cf0cf2dc589ca18a304728751262bc718d71aa518bb)
(br 87
(k 7 29 0x3246a84d10e244478890832b41dcc516638c508cf14e30c2d8cb13a2dc738730da2a42b415a459aa1f4738891622ac4a89d1520b42a4b71c613a658db0d535c6298e28c2841cccb18625c4187f15219e568658ca24c558951622f43549b0eb156628658eb23c314b70952cce507299638c6a8e71ae28c4e8db2d46c8bb)
(br 71
(k 7 30 0x33ceb162204548a316a2242d8950b534c2c87b09e2ac728c50fa3645e86c8134d5284c68c509e2f4790bd1425686a9661a616a5c8bd18a35c9312e19e2a45e8b3162314e71c611639c548548d534c5b8569721aa6d8588a71d63e87398a1527189713a1626b8e531c17229cc71a63645e8e50f2658bb)
(br 93
(k 1 0 0x0)
(br 63
(k 7 18 0x244648d714e30c3c8bd1362945187189b1ae3245285396a1b4598649562c4498db18a6085886b96e32cd30a11aa344538bd1863144b8cf16e7586487594232c628bd19e39c3c8a316a458428c518e2ac648eb0f62f4658528e307a5a87192e2dce5)
(br 94
(k 6 22 0x75136758451860ea608a116a28c648e312635c3accb1aa0ca38ce50e71ca588658d718636829ceb36c3acab0e531429cd9)
(k 8 22 0x698b51b6214728a51821026c8b908b1ae045364508c7192254358571ce5b82dc6bb3a4b81f96a264718d10c71ce6a8d327438c5b8c716622c6d8b924c1162acc710e3946885396a18e3447292e10e39cb304b9aa29ca50c3093264468a117254834ce726c6d8728c731421c559c65686a8e518e16a6b86a9021ae2b4a90759163949909b1a21dcb703698e738738d90f42dc7587710a2a46b94a1522e4758db0c61843b8d132c2e46a8eb14e394394b70c71ae3646d9961167391a0e5354658d91a2388608e718e264648d516e18e2dc428a922c5c8cb18a1c45587d174364508a31a21ec4b8e70d92d4608731d64e836cc113664c3587b0923445184196e2ac658c51ca6985384d8ad3946a86a9ae25c698e71c6618de0cb3ac106619ca1e41dcc10a72146486098e16e25c5482d0a731c408c12e4394b30e51d635c3d89526c31c26c850f6568e70e53541dc6a8429ce0ce26ca134ccf))))))))))
(br 114
(br 108
(k 8 28 0xe104d9725b8ab1ce2cc688a508f32c32ca7046996648bd1ba1822cc518cb1266b86088d34a17a5189f18a32c7388930c1aa488490b20cc478711621ac3b8831c61826e8a3112234648a70a32f4304d70892a4658c31ce5f8618c91ae27c5f8a11ce3746d8ab33c304628e116638c4c8ad16e36c7385f8c51b639c468ba0ca38c7d07d2e40de548c53742b46e9a23543747399e32c8506497e35c688db1861862fccb1aa2b45c8ab0ab2dc35c4196618635c4a8ab1426785e9c239c8b)
(br 90
(k 7 24 0x2dc344af1ce1ce448529321ce3d85789b17237c930971822a4bf19233c758498c92f42dc2a4e70c61b45787f06532433ca114e34423c890c93122bc2584d0f26a84383a9226086494a19e354bf09935c5e8eb32c31464c24c8b32c7086f15a2fc5c8eb30c6d8bb0bd14a23c568df1ba39c678a91923446d8bb1d6598498d515e2f4508bf162374628c917636ce3)
(br 112
(k 7 21 0xc520c6a8e71b62346b8408892fc2fca70d718a354a30d716e2c4548871ce1dc468991be3346d92616e11e39c9314635c528df15a6085f8df1b65e8294a732416437cc11ae2545488d13e2b45788719a324ab0c91a25982f4569931022e4c110a29c5786084f94629c6486312a4c8cd30c758bb)
(br 106
(k 7 24 0xe31b61c65b85b95e2942e437cdb17e2949f09b1ac1c6608b91c42dc8f0b7106308891522c4538718bf3242bc638bf1522c45b91633c3d8bb06494236c678bb32c2dc35caf176688528990d6344678bd16223c5d8932b42e449844942126538d70f62343345499623c15e27cd488905c6583338c32c718b12b41bcc9176558eb)
(br 104
(k 7 26 0x8d1622946b82648519e31c6b87115e5985b8a329c28c7d05996e26ca90e71e431c5c8cd1ba1446b902166648428c11842c4438d71924a85b85199e31c488a91ae37c2886512a184648a7284204648831be254890df1dc2bc588e70ee324c50832b42345284088d0ea334c11461dc6298602b2dc5885c85f37c3e8cf13231c528c30c32b4668d722c33c738c90f62245b8c732c5d8eb)
(br 98
(k 7 21 0x6926cc109b36c7385897e12e5e8890b91ba2b4549c62bc2fc7187d1ce2bc438bd16c2146f873982408738d60bf38c7b0af3243045b85b9722c4568e71925586e8b924439c558af0af3245e8a332c37c324b909b28c6587b19e2b4668e330c5d8eb)
(br 91
(k 6 18 0x438c70599826e85995629c24ca917e18e7184c95e1b64584992e18e4886d9421662c4a30c133c204548631c61ec6389932c758bb)
(br 84
(k 7 21 0x19e1565f8b107b2f4718b90dd0833625f8ad0c62cc6d8b91c66085687198233c7591e17e2e46e89515e2cc7594a19a30c538cf26415a619220ee0f6618e709a1147188d05129456893073304304a70bf224358539b62f47585e91e658d706099e38c6d8d71222bc9b)
(br 77
(k 5 22 0x13e5e9822546788f1b62e46e84115e22c3a8678c117a518b10dd39c304a70cf2fc304ab0b137c5d8eb)
(br 70
(k 7 18 0x21ca50cb36c618b30bf2c45d86199e1862b4598e31122fc4c87d1be6085e8529c62ec6589931c2fc638b3176538658c118e38c5d9021161bc5f8cf18e6e8508b31ce33c638658ea19637c4c9160ca31c890e72c4194a70e7204284dd08538cc906186f3047188133438c458bb11e558eb)
(br 63
(k 7 24 0x6b85198629c6587b17e1727385098e14a5785c8c124c1826b8830b937c638e71964c8608db0a132c610bf14a4a8608df1b64f85e8e31422e4458df19418237cc311e2bc2c8690c231c5388b2cc30ccf19a1c6102739560e719a658b91c62ac538df1665686f85398238cdd0d71b62646f8bf2c4758c9)
(k 8 26 0x19e25c348649420851c46597a14e668389620ee39cc10cb1824881c4649322b84c8dd1624a8608cd0eb2648f0a31822c4718bb1b63ac6e9021ba36ca50c127c32cab04b8db18227c992e41423e8b914e25c668eb1ba5684c8dd1d625c598648fa2945d84d07229c718b111e1ce1f4c10d21c64f8b9102144558bf1844186d89111638c304b310215a5c85792e27c678eb0971923ac6b9321ce304334cb17238c648658e30b229c830bd25c22c7d0ad1ec304d70cb2fc2046599e3ada30b315e182568569222e45185e8af25c304d70cb2fc678eb65419a538a513e33c4a8c91662fc758c62ecc30e31422c46e8ad13e1226187d0bf20c2f41bc832e4678678509ba2fc53893324df))))))))))))
(br 112
(br 110
(k 6 22 0x368e31b61d66286997a0c53ac5792619e3e88d0d52742dcb112a2cc20c698e31b62ccad0b70e3162668d528c214598bd15e3344a8a719e548ab1720fe32cc10cb19a688549ce1826b8c9)
(br 94
(k 7 24 0x6f85399a2c4254b30ee38c698658d530c37cad15215a4b86a8e311a2a43c8fa18633487087244688c50d5186186568619c621c29ccb11625c688c527c274c98b90d21e4608d91a230c698d612e22c3c86698619c398ad11e2a4718c52fc32cdb0df1b2334af0cb17e174608b3172314c90419be738bb)
(br 88
(k 7 21 0x5f92a214618e716635427c7b0d52942548b19a2bc30ca30a515e6285f8668be38c6b8a32ac2fc628d7186334578e724c2bc478751ae5c86f8599a6364738c31ae334a705a9a61944788b172354578c519a5b85b8d31a224c5f8b918a6d8bb)
(br 93
(k 1 0 0x0)
(br 83
(k 7 26 0x19a3c899122274698a90d3224224690df1ec13a669d615a3f86792e13a518698a524c2dc5490235c1b64996a1be3344787f0d22d45f8a31262a4af0db2e424c4e8db30c2dc6f96619a1ac5f9aa19614a2d4d31863ac4c8a913a1a65693e13a10e668df0ad2e4498db16630c698d70d72d4759b21aa2fc3988711235c618a31922a4e7)
(br 66
(k 7 21 0x1061d6678cd11e35c2b4d308f2743987190e16e5286795219638c204c51ae2a4af1a222c2b44a8cd1aa2fc479be16e2bc338730ad15e668d31522e4629b619e2b4738d517e11c248871ae38c658c92ac1c62dccd1962fc738b91aa518678cb18628c6a8c51ce6c8698db19628c2bcd11723146087b1862ac34ce31923f8758af1b235c6d8df15232c93)
(br 72
(k 6 15 0x4986996a2a4598d10a92fc6d86d9961662dc548b522c3445999213a6187595e12a37c739b215e1966c8c11b625c5f8e71a2628cf)
(br 44
(br 50
(k 6 17 0xa906127cda8891926343183d9b215e3649309323c2bc6c90e1b25c8294af1526d8294db25c21c458ab1866884a8c915a598e28931062fc648b91b6264c5)
(k 8 24 0x19a3ac254cf0ab2d4468a31a216e6f8679521566c8628c30f22fc5b93e0cd22c4189515236437c7593e19e3e8c308319c37c7f68c3646f9661c6304970eb1be2cc930df1b238c5c9b619a3044989f13237c324b303319c35cdb1721862cc458a31c656827cd91be4a8a912ec684f8509b22d46a85195a19c3644991e19a4c86491a1b24386c9b6344598af0cf1aa6f8970cf2a45c8608c50d9182678b912622c548b31a236c668678811f46a8198ced183886c95e1f44589308b324338870f22644686c9b62a4598d10cf37c5cb722785a89304b89f15a608eb3146588d1aa334548df0759323146088d33c17e549921ce37cb30d71965286f9a23d86d8cf1c61844387d0bf24c6c8d71a21b2659a61d637c6a8ad0fa1d624ccb0df16a648698cf1aa2d8549b615a4386994a1aa3b85099a14a14a6f8eb1265786f9ce30433c6f8d51ce334d905198233c4b8831d621c598b91b63243e8d531439))
(br 105
(k 5 12 0x38c5b89f1a22cc6d8c91862b46b84a9b209f166364ad1c62fccf)
(br 61
(k 7 17 0x6099e2b46589f0ad38c32c718b5146cc832cad16a4c84f94a2fc3ac6c98a1d63642ccdf11e5c8628c11d639c3644595a1ce598a516e11e6687597e2e413a60897172234758a538c314598e31823f82e0ad32c3286b1b21c63c89307927c6f8c30e31b216a629ae1d63147197e1c63146c8d528c28c6b9721685786f99a38c629a21a21ce568811722d45b8c514a1b27185a8eb1be3f833cd92a41566c9821be4b84e8e318a5186b8d924c43)
(br 50
(k 8 20 0x4b8568ce27c608831d61f45783046193e3447909315e2dccd0950d63345791a1261e4549b61b62b4718cf23c38c498db31627c288ad1565f86f87916e2cc3e85712a25c608ad0cd22c7388f10c3646f9ae0bf2ac598831ce30cc906b9a23146d8bf1861b6498669061be4f830c9d126364690d73247386d8e323c2546c8e321c38cb70e718a364c10c518238c6c902e283348b16e30c254b316a1723e8db07725c25c710cd23c2546b9821b2334790b7324314578b50cf364830579063346b84491e408668c51ce354579261a233c6d8e315225cbf08f0b7324418bf15a30c628af3ad99)
(k 8 23 0xb31ce31461847902224192598ee11239c6a8df19a2d45f0df19e4a8bf09328c28c5f87512e718204df1b26d8738ad1123547187d1b22d48307f1be21c6a8b90c22cc738b534415e678d91661e44184990e1163586c92a10e3886d94623c364ab0d92042745a8cd3444b89e1d62944b8af182364498d71ce28c6a8b52a437c598c11b22ac22ccf0cd1b24a839c679b26c44186c99a1b23586b89d234688458ab13a6f84e8cd1023f8608f21ae6d8678d92bc39c6b8df15e1e45f89519a36c890b4204508cb0f22dc6d8ad1ce47828c6c9821e4e30cd0ab36424c8f11a37c38c890b528435cdb0c1192598218a1132678628e309933c790cf1c637c6d8c51fc2bc6d8e316636830cd91664a8558af19a6885583c8cd33c6a86f9660c437caf16a3043345a8c131410c4c8813642dc578b31462d4610e59917202d166278e304f33c970cd2a58d))))))))))))
(br 110
(br 117
(k 7 18 0x638c316e10e598a517e15a294609b6166628528d518a1f44195214a3546d8b72046c85085f9521426883593a16e29ccd15e1425985992e17e2cc871b21b25a93e17e1d44f8ad2ac14e658b31822fc9509f0fe2445f84f9a221c5a8af14e2942a47116622c628d92f428430ccb15e25c568db0b32f432c508a52344f89b0c32d426cbf0cb364354a92c4234588b707a314318a51561065e8c116a334b9)
(br 108
(k 6 21 0xdf0ad38c5f8a30c315c398648e319417e7190e1920f2628c329414a6f96216237c810bf1be2c4688c31c46786f8a319a1e4509061c63e85697a2e42ac528ad196304518b10de30c5f87317a224a70c52a45a8e7)
(br 102
(k 6 18 0x29c688b316236c28c284cb1664f8648c614e31c598db1261c4750a71661c44a8db1923f85895e19635c6d8d318218c598c90e64e87391e1ae2c45789d31427c598d113a23ca515233c5f8e3)
(k 8 25 0x15a19c5f8c919e29c5c8658ab0c7324718c30c71565c85c9666f8a90cb16e2fc6a86f0d72e438ca9186254568db34c15a6f8bf1662e4648c314e36c548d528c34cbd08916e24c3d8c51362e46486516630c3089117e36c548bd0a931caf0568a338c7389d18e32c4a8a70df10a39c529a21be598bd1b62bc648fe07932c508a51aa39c368bf1b625c5e8a91a65a865837ccb38c648a70af30c358b91b62ac5186f96635c328d517e24c5e8a92c439c3f889126324598b515228c508b70c62344d8c51be608738bf0ea31c67865106214578b51a62944083c8b538c6b8ad162314730df19230c324e71aa35c31ccb19e19255815e6f98628c538ab1a22e45b8d51261ccb10d51963445c8c90e6718bf0cb1b45e8db1522d48b))))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 4 14 0x11e718589ae2944a8d50d630c5e8b919e2b4538db)
(br 78
(k 8 36 0xcb0ce5b82dceb2b4278cd07a6342d8570eb36c358930db26c388659061bc508c10cc9d6558b911a2c43acc30509d66a8950b731436ca50eb13e5985b8931360f4c685b16630c3d86919213c4c86b1122344a8c135c688bd14616e36c508c51ae27c3d8c31aa18a5e86294a17a688539061965583b8c52cc678508a715a5c9be1ae24c548a51563ac3a84895a3542fc588a932431a649360b73ac8f18236c4685f8c5284689c617e26c2282f0d61744c88d10615c388d11662545e88714230c4f8cf1ae29c5c8d51d636cb5)
(br 90
(k 5 17 0x11e21c5f89f1ae3ac678a71866ac6d8498a519a2f44689514221c478c31ae33c4f8a717236c79)
(br 69
(k 7 21 0x15a294668c50c535ceb0cd18a3d87597219a468911462ac6785692a0cd32c4794e3445e829c2548d162284569723443a89919a2ac5f83c8652dc4d85c8cd1424485b88935c30c6a8c519e20c558ad2cc33c870cb324df06b97e3ac4a8cb0d732435ca91362cc688bb1b6354e3)
(k 8 24 0xe310e2dc658508fa24c5389518a1c62ecd70e336c7584d8831d635c5d8a3152528759721723acc308d1d6678718cb0bd31c678690e628c5c8eb176294ab04996e36c2988f12a2345e8ad18a344618d519638c8507196e1b45386b0f61f4558c5152254598cb19e2ec619921c621c5f8a71562245c8df3041922fce319e4882ec568cd1921f46d8c31722345f8bd1561ae2f46ab4a16e529d61d64a86594e19635c648d517e36c618c71b4678758d51ae2445b8c70ee2ac38962344294628890d627c3d8d70e22cc478ab08933c31c6b92a1622b4648fa1926a85b8a11565c8488d7162618488a515a254688ab2f42b45c8bd1ae24c5291a18e354bf37c3ac528df13e31c37cbf0d72244986f92a36c31c6f9421d62fc648d11c42b4638bf3146a8bb38c79))))))
(br 106
(k 8 24 0x970e336c5b89d152324578bb17e23c4f8cd1ae29c358b10b31762f43b85d06a24413e4c9c6136698c90c52c4264af0bb2943245d8b329c2eccf0c918a27c6d91213238c3e95617a36c538b10c3324578ab28434c4488d13e20c458910af1e4618c91765c8458990af20c5c8e317636cd137c56826c2243c9662a43d89334c5889f0b318a26c5f87d37c1566f94233c458af0c10bd34ccd176738548b10b135c638bd14a0f20f2498cd1a62a4588a51925983e8e72442a45e8b1136334528f616e35c5284d992628498c9166264af0b320c2cc5e86b98e274588c514a1cc5585a99a20c4c9421ce32c578bd10617a498711562742a4c91322d46695a1222c41687b1522d44e8a50b2194448b71562bc3889929c24c568c51961ec538cd13a6185688b1662ac539a22eceb)
(br 104
(br 115
(k 7 27 0xd2428951ae2c44c85b0ca2fc368398b11324682e4b71123a8b50f221c29c678890ce31c699960752dc669161961d4538b31162bc4389114254834ccb13e31c4d8b31223e85984499a5184c8668ea1fc578c71523ac7b0c717e28c9d07f13a1ecda99b3421a4288a10761cc5c89f04e17c1e88b1561044a8a70ea2c428c712f42044c86b10614e4a89114612429c6b91217a3e8408911121fc5b0658a327c6f0bd17e35c3287d1ec2f49d18e608c5)
(k 8 24 0x6985698e2d431caf38c31c990d3234558bd14e2fc314b10d618e2bc668bb19e2745f86b16a1c4870d316a1f4448a11826b85789514234c4c86486b10634c4c93a19e3c86495a1921eca708919e2dc5385f0f61945f8bd176518578c61624f8578b11a635c508bd116264e304e99238c6798e1921dc29cbd19e27c588c706b2dc5d9720812f45b8670992bc2f4910bf1f4678264af26c2f4b90bd29c4181f85896a29ccb18e2ecab37c2645f8a719e1b463829cbd2ac37c9b08527c37c8d1663346287316a28452834c6797a1b43e8c51be2fc5098230c36c36c4c87b2bc31c9f1822d4468d3186334ad0ab19e2fc538b50bd2946d8c31661cc6986921c5d9d60a1304a9))
(br 102
(k 8 29 0x32c4c8d31761725885d0cf1cc438408ee1624688909930c33c5d8da2844d84a95a13e518608a33241624f8c50ee4782c4c113a17c5c97a196324c739c6d8bf14a18e30c428713161442f8b10d32944189919e32415c6795a196558618c91a633c428ab19433c628d70d7324890790b118a698ab18e5c86497e16231c7b0b11a62843d8c70ca2e436cb719e2ac5388d17a35cb337c2144084996e16e6d88d15a2ec5e8cb1620692dcda8a108a2d43e8832cc6185b8db16239c558cf16a2ec9f0b70b135c618e716a1ec568cb17e2ec4c91e19639c4c88d0e230c6b8b31765383383399624c4d8ad18a23c6d8c31663247f3ac34c5889f10621c448658d3304518c718616235c6194e14e568409921925085197a1465c8af17e1ac4d85d1662dc678a51b6548e3)
(br 100
(br 93
(k 1 0 0x0)
(k 8 32 0x1f44c8b71a60bd33c628b10e3304498b739c448718b71a64e86994a1c66b84d8b717e1ae314a90bf20c2a46d93216e18a4e8bd24c39cb30b71bc469d61a66181dceb1962dc398cf1521b4518a1186578304751b638c6785b95e18c558758db10a378608b119e5084d8d32f434c618da1822846793a2fc3ac991ae638314eb19633c39cd316236c618a51ae2bcb50990ea2c4598a517213c4283695e1f4628c30ca38c4e8a90f618cc68691022ac6b82cceb2dc17e548bd32c35c6d8e32d43ac638af0de194658b31ae2ac408b71322d47912228c8b0cb14622c2c8890f619c4c8bf1563045e8c716a2944e8d729c36c2b86d0b11ac36c7706d194214c705f08b3146592613a2bc63891284314314b1204314639721b65a8628ad172174348d316a5e85e85c98a26c3a88128c14a2845788736c698911ae2045c94e043164358570fa24c508d70ca29cb70d30d610e658b910231c5b89b33c2e42e4bd1ecdf))
(br 98
(k 8 33 0x38c07738cbf0da17e6388b0ce5285299617e478811122cc38cb10a527c1a6719521a6558214d319624c338811f438cb716a12e2dc2988517e2c49b0379a66785f97a13e5c8719ae30c5d86b1222bc1b65284a94235c5d87d0d3081274599861a63d8b513e132678659122dc27c4887914228c2c88914a2dc5d9721422dcaf0590d32cc244b914a2244f8b71962d4639626f8244db12e162658e30cb2a437cb50df2e437ca10fe2fc284ab0a11962c42fcab0f627c5c8791ae608658c71c636c5491612e2cc258a9172224c30ad2bc5d9ce0891721f4d70a138c2949109d0de1f46384a9be39c3289724c37c830c11ae548d30952141be678651c634c558a91361f4bd0d31c65684a8cf1ac6185b8c312a34cb30e718638c6b9622eceb)
(br 96
(k 8 27 0x35c2c46199629c31c5e9a61a63d82f46b9a64f8b50a917a519ce14e35c6590a1525c86b96e33c3188d14a26c33c738db1061b65287396e1ce3d8658cf1ce3985b8c71b6498284c71d431cbd0cf26c2fc738738ea518418bd2a436c23cb72c439c678db2b439cb938c5985289f05499e1c4168810f212a4f8b52fc3d84c9122b42fce310626c5e8659ce106618b30d706319e2944c9b62cc738e32dc34c678cb16a2945c8831862f45994e14238c33ccb1ce2e44d8bd13e2b4618b31fc2dc27ce724ceb06998e2c4308631362344e8b314a2dc5c8cf2ac5d8df)
(br 117
(k 8 25 0xa132c738d715a27c6d8438631c62b42d4e70c7196618659021c64f8739ae13232cd30e718634c8d0569866d9621c64d8bb0b51ce30c5d8df16e538588ad1a622ca50b51ae1c44184d13636c528df15e2dc5d8ad24c39c32c4996a18c2089b16e2b46d8d711a2944e8bb2a409d32c9f0af1a613436875186718a515a19e6386b8f218e27c6b96213a33c588af23c37c5684f99e38c389161be538678af0af35c638c31621343687d1222b4db0c31ae5a85b8cf1c636c538a51ae5485b9361be0f20de6599e26c639062ecb90b712631c5d88713a2fc568e31ce5586d8b7176598738b90b918e29c950cf21437c7512218e558b10e62844d87d05f9c6568a90ad34c4f85c8650ea33c6f83f92e1be4e84b9a62a427ca70632d44099614e1fc5289b16a204558af1a637c9308b15e24cdb1662ecbd)
(br 115
(k 7 24 0xa32f42f433ca315a38c659a61c6638718f61cc438bb0d30b91222b4df2742ecab0bb27c2f4478c72a436cb70bb24c2ec4e8c71ae24c5587d1522b4b10cf16e1a66585d17a1465987313e274308bb1be2fc6b85d8fe36c588972d434ca70d315a37c678cb17e2ac37cc70b91ec37c710ad1f42cc991ae24c5d8b71d41b65389b06e1944a8690f625c588df13230c5d8e319620c850c71be458af)
(k 8 29 0x2fc1be5f8c338c398c70cb2644b8618e32e437c5c8ab234294810912cc5389f15e26cbd176176698a916e1be2e4cf1120469c65e8cb0ee23c448b70ba184538bb13a34c618cf2b437c2ac1be7197e1b42e4970e32bcbd1462ec214d30df1963a8559121c6598690b927c328a714a26c548b72c428c698931122a44389d16629c5b8bf19e19c638bb1f40df15630c639c634c5d8731725e869962142468588fa26c4089f19629c478cf0ea224d703d97a1be5f85f132294558a711633c6b86d12e2245b89f15a2a45d8d32d42e4db))))))))))))))),
(br 117
(br 115
(k 8 31 0x1923541f8ad0da3142d8350d123c37c5491a0be5e83f90e15a2fc4a8db1564285599e1122bc9b0892643386d97205f1e4638671362bcb10c718620c3f8d115624c658a710e36c398670b61ec6792e2945a82b45f15e34c2c86d18e33c911460db18e3145e8b317c17c6b95e30c4289919e18a2f4a71722d437cb114617a2b45c8951662ac6b8b51863043e84998a1666a8a90d517a538438df2c44914ad48658d10a734c6b8c518633c488a313612a578569b61a62bcc71d43446a8d71b624c5a8b305f30c338cf1a64e829c569be36c6b8b50bd28c29ccb152196608528a921c1e4d10b31a2314d50d134c32c6a93615635c598bd0b24a8378af1463145e8c132424c4e8c519e29c7b0751a630c598cb0f22a43391e45835c9d0da294468ab18a1d41b87f0ce33c518af2ec14e608d51ae26c658ad16224c5d8c918623ccd0ad14a28c4b8590fe23c4e8d716636c4c8bb17e304b7)
(br 109
(k 7 28 0x14a2dc2e4d712e2542c89b13a1d46389114e374af08d1bc1bcb11a61ba618731122a4418748c9075344608a91ba2dc6685b8ad1d24d85798e19a378d3214294b30c91d22c46188910e2ac198a716635c6992617e334378c9126254d91da15a1466e88317e33c2b45391a14e1d4650e9204588910c134c22c6f0a72cc548c719a3b4bd)
(br 107
(k 7 24 0x1dcb71462644388b16616e5287d1be2ac5685b899146364588e917e26c6f8d30e229c648b32bc2b4c71021922ac6388113e29c2b4b91d20de29cb10c53644d8b7067334294b30af0f22acbb07920c3642dcc916620c528b11be4e8d324c33c528c90861646988115a1cc4c89d10621cc10950bb274588350c23042789911a6a86c96a1621926c8d50be13c5a8cd1821aa5184f91e21c28cad04d9625d8cf1be658ed)
(br 105
(k 7 19 0x12e628648d531c6e8d11c62cc314599221ba4086e9521ba478558d526419c2b4dd2dc314718d115223c608b714e1e4a50dd1a22c45393e10a2b4bf0b71466784f8d10ee374638af17e1962fc27cd10ea3546088b0d22646e9461a23582b49f2c4324ab19e5e8ed)
(br 101
(k 8 33 0x6f9623646486d13e1d4718bf08b1c6304bd09f1e41f48f0592342f4710dd2644d86e8f61b27486e8d92242fc578dd2b42b4771861ba5b86099e1161362f47494e2343b8b718237c5696a13e12a6e8df16e378588ad19e5c8678e91721e4708af1c6364648bb15a1fc970b31d22dc718bd0e31d22dc5d932384c709518e3642389b1161a4648b10ad2d4619aa1aa37c598b711e17a678c309515a5a84a98231c5f95213e2c4368811762f4254bf15a25c3b8c11c6668ed)
(br 87
(k 7 26 0x6e88d13a264608bd13e1825989119e2ac2cce90c52b437c8f0991823749b08d13e224598773241d4bf0e931c33cb70cf1925c8598a71d22fc6389f1722ac5b92a1be30c638ab1727185286917e1bcce83f19d18a648a716623c558719122646186f93a1c65c85399e688648df15a344628dd2ec6c8ed)
(br 93
(k 5 20 0x6a86c98a29c5889f19a2fc638cf1da374488731022a45689d07d1a227c668c51ba31c7692616e6f8e3)
(br 99
(k 6 19 0x4c8c90b62e45484f1862243286f0d524c5b8751d2214488bf0950dd17a4988517e38c264648b91122c4ad0bd1ba20c618cf08a43829c851d42b4b71663b4708ce0e12f477)
(br 73
(k 6 20 0x1166a84198627c6e81e49f18a2246f8dd1165984194a18a648354a71ba488cd0dd13a324b70a716e3346e9361a22dcad0b32c42dc4b8df38c2dc718a92e416a598bd102748ed)
(k 8 24 0x18a2d42649d10621c6e85b8da16e4f8b91621622cce90fa3b430c628b73543a47191a13e3547492a6c8748bf19213c3d8dd0fa2d46a8c512a37c338e30923b46792216e3546489109e33c3f8ed1821e4a91022b414e6f8d512a1aa4f86f8e61ac4d8630d51f41bcc11323a42947b15a2a47181e4a315a27c7497e19a1926889718212e6a85f9522d4254e105f2cc37ce30d53142fcad2ac29c1c4e90e92043784514a38c628538c51be234438e316a4199e15a304dd1da5e84f8559d23743242dcd917a5f85e95a0b7364b918a18a688558a517a10e748d113e2d4258b918a1ec7188333c274668b514a6a8568c91aa588678ad1d229c628d513630c408d125c2fc6e8e318a1c62fcab1721aa688e10b733c8f0790791c66289f1862fc708b71363746a9460be2dc5e8a71c634427ccf18a3a44b9be3b485))))))))))
(br 111
(br 113
(k 8 23 0x1ba1965c86e8a1354498a31b21ca354d30dd1ca34c688d91662dc7d0a32b45e8578dd33c2a4568b116a284790dd09f2e419cd1132354548cf1262f46c90e1aa3945a8bd1ba364679221ba394214d516a2dc6c8bd15a5282acaf17a2dc6c89711e15e3b46985d0ee364870d92642446587b1b2394932fc2ac5787f1a628c218e51aa1f42d8569a21a224c8b14e21c4f88114223c5d9ae06119c6b88b16e63832c651421646e8bb1aa0f23485095e196498598b91ba4f84f8a920c6785e89113e164328e52542e4588b70b22045a8af1222847d07d1725f8509ae618e9)
(br 107
(k 7 29 0x991562b4374599a61265187d11e1fc5389f0c92bc324cb16a0a732ca50bd2dc30c5b11a1ca7086a8529c25d86198e25430c498c51da2ec5687d11a394518e10c33546e8cd2841bc5d8e518a16cc58e119227c288770fa1ec478d518e1ac388810fe3344684496a18e5688316e688628dd17a2dc658730fa25422c3294a18a478659122345f8d11c26c8e9)
(br 110
(k 7 21 0xd918e334648d10b923c398ad16a3143246c95e1163083596e1aa324910a72042dc930c72cc324518b11022dc5a87b0ee3542c4b330c394204b31aa344d30628951b2588cb992134418c30c91142f8d312639c598c719e658e9)
(br 106
(k 8 23 0x1061a24c88116225c438a914a244468950b313a172428bb0bf2ac5488117a1b6498b509334425c5c8ab16a4885e91a1624385c8b11222f46885b254490d30d3124648a913a2f43d94e0e129c5c8d33341a62cc528a913a249ce0851a62f4cd1b239c8f0ab0f234c6285c9860c31e4ed16a33c6387397617e728be1b22ec2ece712629c678e109d2cc2e4738ed1224185c9ca18a6d8c71a23348b03c91617a598439862746d8c50c331c3844a92615636c911ca344a1)
(br 103
(k 7 25 0x1b64289d1a2184378e717222c628569321ca1c2688c92ec364a306995a39c628cd10a358a916a1a25e8548f61b6344ab0b930c3141e45c9c23644c8c315236cb30d11c221c6c8a913e3945d8db1924785c8519a236c528990db2cc3344293e1f4364ab1a61a6738a929c17a248548be22c738b918a658e9)
(br 99
(k 7 19 0x458749ce334648539b6166324768a72ec314749421c43a466956192688588db17628c5986f19a1f4738730fe1ecbf09e1d230c378c515a2cc558b90a7284738bd17e338748c917e39c668db1a23b8588d11722cc73847142658588db13e5a8e1)
(br 85
(k 7 16 0xd32f4768e90b31ce3944c8e930c1f4769121725d85995a15a5a8768cd36c15a5e8b519a688258d91620d634cbd0b51fc618a914a39c49852966106768e50cd36ccb0b70b7344568b91da13a6c86c9860912dc3997a0f217c748ad17a2ccb10cb334bf)
(br 78
(k 6 17 0x6d8e70e73145e8e10bf1b66884b8a30db2fc588e10893443d8459722dc7699217239c408951422446c8738ba1da348478de0be5f8648b90ca27c7289925c5a8598419da314bd30c748d3)
(br 71
(k 8 26 0xe70629ce5c8669da06f30c4c8bf11a28c3f92e186358659ca29c30cc90cb27c25c5c9a619221c4f9c21c2324768c32ec2a4930c910230c498cd10e27c549b61ca2f4628db0db2045d89f053972314c909f3b4618da1965a85f8c31ce6c84f8db34432c578a319a36c32cc90cd2fc2a45993e4486d8e718620c5d87396a1b6668d30bb17239c49942162384910b13642f46689512620c698b32fc394c91ec324628ed1ca3646d8bf0e1142668b508b1425e85f9ce528e9)
(br 64
(k 7 25 0x338c51ca20c56899152112498cd12223430cc90ee196708589b62d430c6496e07721cbb0db1ca2f45d94612e5385e8c916e2142f86d18a36c539a20f2324538611621727684198a18a5d8658e7254314910e13346d8618c51a632c668e1106344254db1ac7b0831a61dc4b8991521c25c8c51b63345b94a0a332c5c8e11b62ec25ced05a9c23f82b4e71b62f41f8d31dc32ca716e598e9)
(br 74
(k 6 18 0x618bd1c2264568c50c33b42e4e70c32ec1c2658e718a0ec488ad294384930ed1c264c9f0d929c5b8629b618a364448a917228ccd065912688e9)
(br 57
(k 7 16 0x568e714e14e4c8729a214e3648516a146234db1d21ca3844285b16a39c9318a1a63345e8e70cd1b6708739323942b4c916a1121da49996314a50b910a284c30891ca3147688b1b6438708db10e364668e916a30c688c527c34c5b8e71863246687097e32c6d85c8e10f62fc388cb1625285e91a16216e5e8db1da3644687d19a448c51d234497)
(k 8 26 0x17a30c768e515a0da314db1763a45b83244b86f314728e716e1b4708518e52cc384b50a33645f8ad19a0d26886595219239c728a916e2d4a50b70cd3249f0b71ce2fc6492209f32c619da3a4b90e1166324688931963b4748bd29c2e42e4cb09f384688b71263b45e8611ca28c6d8e923432c2fc569b639468827c9331424cc90af1261ec4f8f215e27c5b86c8f63586d869972344a70d11da4387693217e394648cd2f47486487297a3a46d9461d229c6585b9725486596a1923846d8c510e1ac518bd09a34c748ee1da36c428e916e1ecbb05e9966186c8790933845b8bd15a0e25f88d0f628c5d8e92cc65)))))))))))))
(br 105
(br 118
(k 8 26 0x6d3a4408cf1c625c558a509f14a22c3e87498a2845f87f0ea25c739962cc25c4099b0b61847489b19e14e4f86f1660da558668cf2241a4db3042ac328a5182204678e71523346d86915e2443b8b31425e8508bd1963a43a4cd0a121c284bf0e72a42fce30bd31c2f4d91ec3a40e2748cd1b6284c11622bc5f8bd1964284d8e70fa2a45783c97a1fc4b8830e91a45985a97617a3d84194a1964285d89f1d2668609c635c8f08917a27c6c85314e13e6084f922182548bf0813a42fcc70e91c6589320e729c5589f1ae1bc6287916222c3b99217a2a41e46704a1fc2f87318e18e6b8739221ae3286490a19e6285e8c61427484f96a1965d86396218a1ec4f8991ce23ca50cb1421ccbf0b11ce2fca70b50b62ec3f89724cad0ad1262944f88517e1442d8770fa1ac458871826e85a8cd14e32452893162618e5)
(br 114
(k 1 0 0x0)
(br 116
(k 7 21 0x23c102548c71327386d85388139ca10631ce5783e8ee15a33c5a85b0c628c578e109f2046d90a32c31cb708119e6686584c96a3846691214631c6a97e1222d45c8a319a2b45f8af3142d46a8ad136314518bf07d1dc668c113e3846d9260e623c5f8e11566884389f0fe2fc678a11722b4b10b514e24c688e717e2c43b8a30fe21cd7)
(br 98
(k 6 26 0x14632c608b50f61a45c8658de17c6e8ab06f33c6186e9aa0fa27cc90e335c598cd1a22f4368af15a29c488db)
(k 8 28 0x75077204488670bd25c28cc10db16232c6091216e3e85b8bf27c5d88714e3444c8508a71ba344b50cd1aa37443853146304318d1196428c90b71623546e8bd1460fe688498f60fe32c6c9125285285996e0ba6e8650de2645d85d90228c27ca70519663d8c916a08f294d12b423c6e8c135ce118e1c4548ab0b715e2842dcbb0cf1423d8d108f24c558790791f43446e93e0af374870872e4384b10dd1722dc2886f14e1e4478cf2fc2dcc918e35ce30668d70a225c930b91822040d81f07e2944b8a10ee5385d0fa2bc3989b0fe11e0f2648b515e718408539823682bce311e358548e32ac204204b909b3545a99e11e1bc5685699e2ac6a8bb2cc2ac6b893075294294c90af2ccd10c91821f4c70d110226c548c90b9354db05f0f23245a87319a36c20ca30d618e2b49b0569125984d9ae15a3046d8c20c2224990a333c2ccd52f4e7)))))
(br 99
(br 112
(k 1 0 0x0)
(br 118
(k 7 20 0x4c84589d2c42c4c30cd1ce2645f8b52a43a4af0e91b23a8bd19e1d2568e504c96e2b4d10679d24386a8b726c1566c8ad1ce344728e93042b4d706c9262b4b90b117235c568bb08b2d45b86f0b525c344e717a2fc6a99605990e738af1322d4538bb1262fce3)
(br 115
(k 8 27 0x588e30d61c4648c317a1d2418749521ec6d89b0bd0e320c588db1ba116648748fa13a548af2b4102748a11620fc6e8bd0ba3246d89b0e22384a8710f636c4b89b1142cc2cce92ac38c5089b1525f8548b118a05a234ad13a33c5a8611ba3944d90a0bf3a44086315238c3d8711861845a8db1363b871976344344344549922ec748711862ac5e8db0e938c4b9460b13a4458bf05d2cc718c30f6374348611b62a46889b17c2845986d15e10c3786310a28c568cd0429122b4c91c61425a8bb0a126c3d8509a22f46d8ab2dc324458b319e2846d8630c21f42e8648b32dc3249b0b71fc2ccd11c63a82984b8a10e2718649122744a89317e10e6285e9562d46898216a12a7485f0f638c518971a22fc5484398226ccb)
(br 113
(k 7 27 0x6285f9ca1d26b86597a28c043184bd1721f4358a31763643d8d716617c9b08d1366486490a36c304b70c533c1ca2f4438b91124685317e364af0c119e538418679422e46d83f1761dc3d84514e2646b95217a6187286597214c418d719224c5b85690a33c6187719435c629a20b7126694e90ee1165d8611b62a45e96a1822345c8db19234497)
(k 8 24 0x1422ec24cd116636c608608b31a24d86d8b121c1bc164db24420c688c6106408354a11960de6e9321b62c48909916235cb90a12f42f44c986172132688b319a1543089109e3046a8ab17a648468c52fce50d22d45389706f1562cc5a8d50ab1423b85a98613e4186c8fa1824b85b8a733c2bc9d0b52b430c8105d9262dc678a310e224cd06711636c3b8cf0b32744c8e515a5c8428a11b225c558d5196334750851722bc50887196334bf0950ab29c5d8db12e3042c88b13a1d4438b910a15e33c6a93220c568c3324284458a715a2e42345510221c29c9510615e4e86a8b11f422c6517e14e558c335ce9)))))
(br 93
(br 110
(k 1 0 0x0)
(br 114
(k 8 29 0x5287389e678d508d2fc628810ab35c478d10433843286a9721c2518db1c632417211a2642d8a110c5a8ad1b6cc92609e32c4990e132234688a116a22c7187095a36c2b4c5087194590c90a12b47195e1c25b8164a316e3044f9860c139c5586594a21c618d51b638c5f8c91a23d86b85199e27c648c516a1ae718db1a230c1dc3d8b715a4e86591e15a5c8de1c63445c8a10ca1ac6b8cf16635435c368e11860e24b9821962fc6b8af2047693618a18a608b70e2344678518d12843848f0e12b46a8648d50ca284408ad17e5c8529b61727185695e32c8504c9ae36c738ed1c62fc708c92c42e4658bf10e324558c315e2b4e9)
(k 8 31 0x14a3046586099e0fa668b312223c558c317e35c5a8629461ae3485196212632c518691622d43e8ab23432cb91a215e32c20ccd2b43046b8cf0f21ac578b916a4e9c21c4508a912a1ec2dc16e709822c4528509961a23d873152274598810c13143889512212e66820ce11362cc3d99e0fa384688951421cc408a513a2cc690d919a4982a4668b3304db16a0e13044d95a16e618349ae768304d517e2b4508ab1862bc5a8d7172718354538c51c630c3e8cb0e313a22c3a9523b4c10d52ac304a10b626c1c64a8a1334468a31722d4588cf1b62cce70cd1da2fc334d112613a4f86492212a478204cd284718558e11aa5684e96e182548769b612a5986094e19a658c31722d44c85c8ed19a39c6d8a3364e9)))
(br 87
(br 108
(k 1 0 0x0)
(br 78
(k 5 16 0xed0cd16e1ece91ce2e42d89115635c688db13215a3a42785b0da2445289917239c6b89f384598b5)
(br 118
(k 6 22 0x6e8b70a136c438a511e2ac3a4c91021c2628a71ce344192608e107b3a4348791726684d99616e4a84497e10a618d70990a92dce505b99a2e46e8a524c244e3)
(br 116
(k 6 24 0x9917a314478ab12a284568b50cf2dc4f8e31c21e42d4b30ad2a4394930ce39c6b8a70d717a30c648b313e3745f8931561c6708598e7116629820c52fc3b8a90c933c5b89f19638ccd08d0d72a4db)
(k 8 29 0x3841426694633c4a8c51122f43348f0cd2c41b6518d112e27c368cf10c334b70cd1a44985e98613c384b51ae2445987086791224c5b8bd1861f43889514221c538d11b66089917218c5484c86796616a344c311e35c344a30cd384384bf0a92ac28cbd0ad244588548cf2dc344588db1c22d4598bf1642acc50b33742cc6d8b72e42b42b4db166344438bf1864982accb1a23845c8b11ba449ca1421966d8b71ba2fc5a8791c233c538618951b633c4d8a71962fcc10cb1ba1a43b8b305a29c5b89b1c233c890db3444f8b10e535c5c86738c394394cb1a2204618ab1262f43c8911521a4668ad18219c5389b16e35c6d9921ca3046b8530d722c4d8950ea30c334a7122234708569c619a678384e5136112668e32e4304498e31ae2b4a90e52c41126098a0a33945696636ce7)))))
(br 84
(br 107
(k 1 0 0x0)
(br 96
(k 7 17 0xdb1d22b46e88f1da1ba3b4718c92dc30c508b71566786d8ed27c0ee748509ca5f86a8d11ba1b6748ed0d238c648fe1d23b4508cd22c30c3b8cf0d216c4586d19a27c7199619e38ca704d9da2f474893196344970658e317a3a4a70fe394558539a217a448bf13a3546e8ed39c39c224cd17a3447485f1b61b66e8b716615a7183f9161d26785e93e354a3)
(k 8 24 0x1b2718b71861646a8cb19e1bc498d113a2fc12a5b8db1ba1dc5289b0bf1865186199a264568469a217e6484483c95638c648d11661a2528ad0c923ccb0d10cd32cd50a11a21166588f1022d46e89d16e354668ad33c36c568d5186439ca0ea19e2fc7932e2c465cd90bd20c0e2159361ca3346c88a2b4394678cd20417a678b7162318658b124c30c5f9a21626a8668bf0f6354418d12743746c9321722fc870bd1aa7185a94e36ce90a10b11922fcd917a33c30c6a9ca16e30c850e91fc3346c8811724987496a2b46d8e33b40fa23ccb1861b42d89714e0610ea658a333432cb10e526411e658970b61b43a8c31da1bc408a114e5985597e2746a8669d238ce7)))
(br 81
(k 8 26 0x30c384e9192234528cb0da0c5364db0bd374364b70f21b2374e312e204384364e90ea1b26e8e31962444a8a511a2045e86d0f233829c7493a24c558b712e38c338791162046d8cb2d42f4d10d92fc218cf15a06297e15a679c618c6b89d17a2ac618891a236c6e85a8dd1562f44d84d992344708c33a4c10dd07728438cb716632c2dc648a52fc2f4529b613617cc50a53445685f8db1a22645697216e324629561726b86083c97e2e4408db1a22dc2fc9b1d233c658bd30c2dc608db13a17e618609021824785f93e17e648d115a294599c2192364224cb18a23c30cdb0bf194588ab15a16e6e8619723a42dc4c9c61c232cb31a24b9ca17e324678c30e51a2658ab15a2f42f4db0c31a2448690e11b64984f0bd18624c6d8d125c308e91c629c5a8388e51c215a718cb1a218c4489d304488d739c39c33ce91a22ac39ccb186294274e118a0e12746884b11233c5c89f36c588d71c6668d5)
(br 78
(k 8 28 0xbf3a4324ed1c21c26d85b9726688b13e3146b83c9ce19a688508e90e22dc7386b1da568334ed1c2354689262643685b1661c239c5b8d70d72cc4389f0e724c3846b9361666d8bf0cd17e2d4508e71da2ac708b33a4c105b8d518a334e90ab19e768598d51da418668d724c2f4628d514a29c558e119e3b4438db2d42cc6a97e3742546098639cd90831d21ac3283f0a2224408ad1ba1b26786c97a1844c8ed0dd2e4438a50b7334354d705c96e6d86798a17e7386b8d53843a4d119230ce5)
(br 75
(br 104
(k 1 0 0x0)
(br 108
(k 7 22 0x528729aa2e4648cf1863147099309221423c468bf0f633c4c8b719c2946a8e11ca33c7907929c2d4e90c31c63245a8590f626c678e91f4284324b719e23c708a51962d4559da0b72fc6a8e92f43a43a427cc3354328db14e1d25e92a1561da5c89511229c628bd1c211e6d88d1c6196678990c328432cc922c6e8e7)
(k 8 23 0x3b43b4e11ce2ac5684d8ed36c3b4b907932c6e8768768f22d45c8dd29c2b46598a0f239c7489b18629ccf334c38551c62cc45830cbd1663844685997e33427cc516e17a678a50bd19e284438bf19226c5a99636c16a618b70a52fc468b31d218c6d8cf38c2dc2dce119e1ec648890b73347483f8e336c6e8559ce7698218238c598509b61bc38cb91163142fc811323b4648668c130c5288f0e916e2cc6497a17e5885e8db1864d86d8e32ac6783e85c9862cc648cf1b67387386796a30c3f8ab1c614a508bf0a12dc304508c533438c9b09318622c449b60de6a8449da1662d4e932ce5)))
(br 72
(k 8 20 0x1da3847399a2fc618991d261c4584f0aa2cc71835ce919a166708bd1923544c8ed10e1c235cb711e18a2f4769ce1d26186a8db16630ce309b17e6e98217e12a6a83c96e1b65c8428db38c5985b9da2642dce91ba0c12cc5588311e19a499ae1663a45599213e6284286b8cd0b327cc118a3a4309867282c43a4c31ca6b87296e2ac668db0dd2f4394a5192182708871aa16e3546e8cd0d229c4c87f10e36cbf02acbf1ae5b8d51ba7187484f9563246a8b911a374ed1ce6c8cf)
(br 69
(k 8 22 0x749aa1c2768c51362946e8e31ae11e5e8d11561da5b86b8b7324d905f1963744089512638c768c91b66186115a39c32c6e8e11c630c0a11fc42906324498b539c1bc6e8ed13e7482ac719ce27c6895a1563846199e15630c6e9b61d21a4314e712a26c2b4e113236c598a535cc10a5172354708e31b62b45e85e90216e618498c339c3a4c50d535c3a4c905b9b26585a8288c36546a89309b16c378c91623745b861972384990749722dc528ad06f2f438cb11ce314730e71ae11c5c8db1622ac618dd1a23a467912196264688d51263a46c8b11562e473942728cd)
(br 66
(br 114
(k 7 25 0x5088d3044c8cf1a22544081b4b72e4304dd0ab2242e4e909b354374e315a36c2dc3b4bf1023546e8ad1c64f85f99213e5e87488316e1ecb10ab19238c4c8609863446c8e11b62c4a50e3186384688dd17a36c8706c9562c43287915a27c2b4c51a2224768c91c6478438b913e3244c8bd1a23b43d8b10b9354748ad1b6498cb)
(k 8 24 0x730cd1567487696e2b4384a519216e6d8cb0863c82506e2643687f1ba38ccc8768e71c61c6678ab1aa3745f8719b61c636c7687d15a3744d8bf19e2ac36cc918a3985587696e294e11966081aa768cf102374558e70ab26ccd17226433ce9086324608cb1c63386a86a9d22c45c8c916e32c32c559da3743547699e0ed1e4bf1ce6c833c5f88718632c1b8431e46c8350f636c478e30d919633c738bf0623246d98d11e0d42688115a13d990c22dc6e87f12430c748d509539c30c8111e1c2498c90cd36c33c5b9c62f42b453893132768cb0619da4f81da36c678d11c2294790ed29c368bd19638ccd19c304304e11da2f43a8cb1ce19c9b0cf16e36c718c31622e4338bd19232c7f1ba2d45b))
(br 102
(br 113
(k 1 0 0x0)
(br 57
(k 6 22 0x6b8e71da1a4438c917230c29c559aa2c46d8b71d2204186508b127c6783f8a50da33c508872f43a4890cb2b430c658e917a3945586d0be224930a50f62c4658559d235c408ad19e4d8c5)
(k 8 26 0x16e1ca4f8bd0d230c528659422d41da528368a523c6e8c914221c6a8bf09f30c2fc4d9ae304670890d12dc6b8ad08736cb90b71b632cb109b16a6785f86594a27c6d8cf06c96236c608d10e233c5296e18a4a84988f1826183d8cf21c1ca498609d230c648d926c5c89e0b917e39c438ed0f61825b85b9b233c2c8db19235c6a8da1b25283389f1b633cb51061ca27c394cb1b621c678bf184284c31621b83a4b715a2fc258dd10e35c67824cbf284738748d932635c418e715a1249b07914a6186d9920d72dc7689b1ba5c83c8ad19621cb117a2d8738d10c32c45289f1d2314438ed1b635c6784f8cf284384658a52fc1ca658679d2344449363247f0c30e71c23c8709b215a5b8509ae1ca5c85099e27c1e4628e13a42342dc4a9d235c708a51862e4d10ad1d24386b8e11ce3a4930db18a16e418c31a23a4679820f21b4c92ac39c618608b71e46586717e184678dd16a29432ce10ed35ca7)))
(br 57
(br 51
(k 5 17 0xed1ce38c3a8e93643648d0ed32c6d86c99e35c628ad1ba26c728b5)
(br 91
(k 5 15 0x6094224c3049f16a2241fcdb0dd1ce2946585d15633c990c126c304d70a13a42d4b107d2e4648ad)
(k 8 27 0x769961ca598c90e729c304d116227c3b4db17214239c6d83f1966c8264e5164394ad0bf1b2748c5060b266b8648cb1b215a6b8db1ce3149b06b8a71da6089b0e21b25c88d0c23447386b8a71ce2e45a9661a235cc5851172384890e736c6286d8ad2945f0e70c91ce5f86c9ae1562d4cb0e909264cb915a314304db0e71b6364a50e91ce394568c51622e4359321da2d43b4d918a2c4870ed1ce2d4588cb29c370e51da29c2fc6d9b239c24cd718a2d85f8d71922c45c8cb0e71966c8d51b63147b0cb0729963a4d9192294628e70e729c4f8629b63a839456982182598d911a36c1c229cc118a3b4318b92fc4f8d738c24c35c599822e436cb507f1ec16a4f90e2c427ca707f39c5f8c51da61830ce51da39c718b10c618638c2ac791ca748ad0c11da29ccb0a724c35cdb18a2fcbd0ad19235c5f8c51c636c4f85f9ca20c529ba1822f417c17c609326c84d9c63a44386c8ea314cf)))
(br 108
(br 115
(k 1 0 0x0)
(br 63
(k 6 18 0x65866ccb2544f84d9722fc5084f96e16e498768e52643946b8dd0de33c7b0e522432ce31c216e528c50b510e26c6d8c50de2344a8e917e2f44c86914a6a8c9)
(k 8 26 0x28416c7096a34416cc505b38c27c8d1121ca558ed05b2e42e42845b0b235c598e321c4c82d9920ab11e2d94a1da588bd0b31c230c468d70d22e46d89e1ca5f85f8c332e1dc7184f1ae1a4768ab14a33c5e8c9112264b707916e30c5e8d70be3145c8e931a0c4a70e91c614c448b91aa35c7683f1b629c9b0438c314e174254c907b18c3a4890ee11e498db11a1ca5c8a51da2fc3b44796e1da3a4558e311a2dc5a93e3c81964f88919e1ec5388d11e324438931cf2647904f9c63b4468e118623cc388714e2a8351b62fcc68c213c4d8861ae30c708e91262cc35cc50b306135cbd0fa38c38c679aa16a7685296e0b613cc905d17a1f46a8e119e3b46485b9261c6468b510c3a4768e329c17a1b44789f394538b711213e76843992354358e926c1b44d8a72fcc10b51ca16cdd0b3162234538b91aa28452820c791a27683c8ed2541e4598b71c60d47285318a36c6193e1da2349313637467)))
(br 33
(k 8 33 0x2ccc11963744d8250c11c2498e917221c648db08230c0c8598bf132182498b90c130c6287293e354166728e126c6d8ed1d23247f0c10de39c708b704a36c5f8d70d22ac4f9c62782fc658511c238c128b908a21c4f17a39ccb87b1623246d8471023746790606b8e11ce38c348ad0d721c6789e27c6d8b10c1102748c308e3242f8b90f23f81304a1b4310a616c1eb1a29c1b83947398220c558ed0ba6345c8691623244f8609ae21c304cf14e31a718db04f9ca6185a893112324418e31862f82847188113e30c648bd0be2dc5c8533947917e13c6102d46b88d1da27c5588319e38c4786f16e634538bf0d2608c224867)
(br 51
(k 5 19 0x5918220c4487f09b284708ab1322c4304b70b73a4718b91b618224cc31922fce5)
(br 36
(br 30
(k 5 20 0x2646d19e3b4568dd19230c598b71b620cdb8411c664c74879394c1)
(br 24
(k 6 24 0x9e07f394d71ce0fe33c478a714216cc307f35438c678db26c1fcdd0b521c348e919209e2844c8dd38413cad0c117a254178d114e2c47487b102374ed172c685508e17c2986d)
(k 8 30 0xcb1c62c4348db17e35c748b714e16e32c718db27c2c48115a2e4314a50b717e36c0982909a29c618e918a2c4d50c111a318568e11ac3846b9da142678608ad37438c5b85e2783f8a10992042a85b91e2542f8e91722b42646f07f1dc1b6728e10aa4486d90e0fe2845b89f15a1ac1c87b0aa2e47d0b51667687391a0fe18cd504f18639c448c514a2b4178b916e3b49314e11c2b0748e317e30c5c8b70c633c2d4cb0e91a4234ed1b60fe32cdd0ab1c65286a8e319636c870cb0bc5389ec98c902fcc10bf3a46d8c907d3b4304cb19e156318498cb2945389e08d3045f8d71422ac588db0c13846486086332c2385630c5c8da10e23c536340a513c568bd1b62d45989f18d384508729561c64786d8d70a530c6e8ad1ce3f8598db3b42b45399e09e2b44d8373245b8bf30461)))
(k 8 23 0x738ad08f2dc678679421664984c9aa2ac284e31ba1c61566a972196628659121aa588618b31ba2c46a8b93a4e514e0c338c3585b9c2186478ad18a1a42b4cf0bd1964f82dc71883634bf0308b630cc90cf16e294d109b16667c2cce31866a8658c31661a46486b16e384d70cf29c1ca3e8bf1c26e8708931ae1a26587194e14c618418c32ac509ce09b2ac708cb07f2946e8559ce0da5b8a70d67681c6498bd14e2ad8d3a40c31562847f1a233c5b8e118a72869063126738678e721c1567295a0fe33ced0e517a3b49f0e53743946b9d229cb53040fe618dd1921a42dce31d23b4db)))))))))))))))))))),
(br 88
(br 114
(k 8 34 0x1c23446f8db0ad31437ca70c52a4498ab0ad3646786285c9c22f46787f1522ac5688914e2cc718a51ba3646b94618a33c688dd14e38c344519ae31c344e126429c678c51be4886e8db1023443385d0f66443282909618c5988f1ce24c308a71222a4528af1c6418688db2d41a26f9921be5f8708d71ce31c718db19e3146f9821b62ac7099a14236c718ad1c2244548dd1ce3044989d1b20db20ccf0a72cc39ccd2dc2ac35ce11b62e46c8cf15a2bc6f8c906f9725d8c71a26a8eb0b308d18a638eb14a2d4548b71a233c5f9d21263446c8ab1821425b8c5192334ed)
(br 117
(br 118
(k 1 0 0x0)
(br 113
(k 5 22 0x8709537cca8b314668c2383910629c4086796a274274c306717429c931762e44b8c90a735c304c5)
(k 8 28 0x2d4708df1323a4628a70671826784698e19e2f46c85a97e2b44c8dd0d732c314659aa21c2bc4d8cb19e7385f9c21b22045e89716a27ca70c136c384748ad11215e3c9be11a5d83146731d930678cb1cec98df09e11c5f85718e2ec6c8971ae2343c95230c2bc738dd14632c308bb09532432cb919e3a46d86a8af264618d918e2d4750cf1ce264618b90cf36c5491e0df32c6b87915a25c314af0c627c5a8d90cb374364579aa36c31ce70b52fc709421ce3146f8d51ae30c4688f18e2fc6e8a92cc29c7086595e6a45f89b1aa2ec4989f0661b4598791f4234364cb18620c478b319216a6b8db1aa19e2e4378c11b62cc6f9361be5485a9d21b64c93a19e31c2e4df14619e6289b1661427088f13e32432ce916a1964984992e09532c438c137425cd90c79be11e658b519e738678cb1b25391608d2f44f88118218c6485998a0ce5a8e118636ccd)))
(br 111
(k 8 28 0x8b19ac58c5172176768629021ba5386c9361da4c8e108b34422c468fa1a25f8e30da3543b430ce31122cc6289b1aa1a4688bb1223384c96a2a419cbd1b60d11c66c8a90a72f45a89b1461366a86a90217a628ed09b6746d85c8db39c36c738a30761146e8ed15221c478e330c638f20cd2944385297e244448a91b626c1e4c31ce19a62836867186314dd32c0fa6c8a911221c4789f1422d4c90658dd30c638e31460c65286e96626c21c3a9a227c6a8659b61422e4b70ad18636ce70e30c32f47396a4e84f8d117e28c5a8e10552e42dce31ba2542fcbd0d1314738d51b2578e9)
(br 108
(k 6 21 0x304e1116182678930e32dc4b87199219c688b91ba32c29c5a8b31861a43f8d11725f85d9362a4638d508f0fa12e5f86b1822ac25c9107d1a4668e11ba2d4538bd3b41d4638ed17a2dc5a8c11aa748e7)
(k 8 31 0x739d214a6b8659aa2cc39cd106715e3982a8af2243a46a8fa2b417c9918a0e915a2cc4689d16a7387d22c0ca314418873a4b909d08d39c750e733c5087397a1ce3a4c331c2543789309a284468ad18a3b43d86d11226c488b717e294578d725c31c4c8d111a284629b60953a4568d51362fc6586516e3143e8d71da274c908b15e518dd0f238430c3244f9d22b439cdd16e3146b89b1461d230c6b9c21863684d9aa1ce374579761ba3244189b2ac354578e92fc3547099e12a22c274a915631c5186d17e2bc4d8bd19e314cb0bf36c176658e11d236c6a9da608a70e7186304448a51ba2ec284ed18a28c6d828caf384142708da1ce4f8739521c23045197a1423b47b0d51cc182548811a230c6e8c514619c5e8db15e1ec368a7142294cb16666821c2bce718625c628578db18a33cb51766085a8e719e374628ad3243385d9da27c558b911a3446b8b3112284e3)))))
(br 94
(br 116
(k 7 29 0x3346887d16a156308a90763b43a84e8b528c4f8c311229c3688515a24c4d87b0d713e33c3b4af1862145588319a28c3a8930af38cc11b63145c826cb71ae3046a86b1723343d8db15a6c85f87532c23c498bf136184388e30d22d4578b7172374518ad1827281c4a70853444d89d0fe1bc27ccd04520c6586892e0ea548c91323145a9d619a38c738a70d630c5689b12627c688b5071304e1)
(br 110
(k 7 20 0xc31c215a16e708af14a2445f9a61a65c86d9a21c236c6196a1b6518709921c2658cf14e38c0f2719b21a6384b30518a736c718b516e2cc409ca1261d47688d0d234431c8716a36c24c4b8992bc5f84394e17e59832d931662d4558a110a3b43492a1a23b4548a70d63549f18a364eb)
(br 114
(k 8 27 0x718b90cb1b64e87d1322a4528770c329c32c7f15e1c65b85f91e17e194659662d432c32ca125c2dce70cb3242cc6f9c2122284598b51b6314738c915e384890a71c238c578a9354354709b205f30c5195a18639c5b8d91922d4708d51b635c6f9821962fc384c318228c6c8b71ce186628af0c1264638658ad10a1dc518b71ce2fcb30933242fc509c61ce6d8f618a172294579b63844b8931522cc364c31da17e2dc3e8ed11e25ccb0a138c2fc5c8e7186384c70d535c35c638991b223c4088512e3843e9824d8eb)
(br 117
(k 8 24 0x1264886f8c72b44f89b17e39c6784c8c719e37c7097229c768609b612a31c628c90e21c2498648de0fe4f8b509518a6c8518b336c39c6289333c768358a313e25c6f87d1c25c84687913e538920922e45988d15a31ccb09b1265489d0e11da3546f86f8a333c5a8d11ce1c23546793e13e2bc648df16a638d90c136c1a26f8cb2fc66c498d11be32c971d414e608d50f634c7686f1222ccab09318232c6a8990bf36c3045490e25c196698ea1966f84198a13e708d11da5083f8a7146304678731b632ccd0a11461dc3087f1da3444686893618e2fc4d96a3242fc9d0c72e4598d90c71da4f8ab1c2314e3)
(br 115
(k 7 26 0x244518d116a1a64f87915635c2acd519e38c6189d0e221c34438cab3345f8c907923c34cc70648ab1ae2a46189b1da33cd32b434c668d71a223c334a30e2254308568ab1ac34c9d07f38c2acd51926083a84896e104568791aa2745f8870fa38c478c32cc62823cc31a66f8e1)
(br 113
(k 6 20 0x244670a12b45f8b30fa2943a879146274578950ca1221c46786506b2842449519621c6885a9460d6568af37c13a618a50ca142254688310da1a4b51462b44c98213e2345f9b21b27083f8bf2ac284c9)
(k 8 30 0x26c4f8659ae2642b4a50f620c284b309b32433c6b0ee30c4a8db34c5c8af14e1b6304cd0cd34431c698970f219c3f89511e2e4668a9364ed17e1da3646d96a354196768b33145188d0a10ed3645c8489060e25f8598b72242845b9262bc5a81ecc32a42246c9921b22cca70d708f324668951461c46189d0c621c30cbf08d17e5c84994e17267996142142699321722fc5985f8d50860e4328d730c6485c9a631c6c86a99e3585f8509a63644c8d219a1d46c84399668867897172344508a5112569be19a36c3a8c11362b44f8930890891825b8bf1a236cd305f9a63585590e0ce1e4a70890b718cda8b315a344df0cd0b734c768d11362a46087710e36ca50c116e2b46d8d12bc37cb909f1be36c699b2314e1)))))))
(br 86
(br 112
(k 8 26 0x294678971361b426cd309a16a648a31661126f8990cb2a434c6f88f3442fc3f8de19e304950d137433cb90af19e3ace30cd1a622c388dd156324618a316a1dc408c51c6538658c11a618a598ab10e15e38ccd0ab172688c30af1121dc618cb33c6e9760ce2ac6088b16625c438c51ce3546986996a0ce29ccd364294368eb18a1bc6c8df1aa2d4548dd0c52dc6489514e4f833c658b53645b8c317e264ed0a309130c608d915e31422c9712a1865387b1422dc30ccd1d6354e506f1a238c4d897152254768b514e3545c8c9166374e9)
(br 118
(k 8 25 0x5487f07b19cb30b321c5c8489d229c4083898238c2fcb50ee182478539a22dc38c599be1a63446c93e14237c324d916e2d4638e30c71dc284c10b725c5c8e726c30c698d1274364e503d8d33646b8c31022d46f8e31d2394930c50d925c728c108731c294b30e52dc618d732c2a42ccd31d2244324d90d9174364b709727c3b8cb1a223c728b51ce38c27cc10c331c34c6c8970fa27c608e918a3447194a196364748d111e394529724586b8469be3946c8a70a525c548b718e23c4e86f8d330c34cc10972d4364e90d734426ccf1c6374bb)
(br 113
(k 7 19 0xd70d52ac6c8c51d6091364bf0c53043143649d14e33c608c73242dc539ba1ca31ce90a519e26c2d8bb1562cc4288f1222bc6e8c91be5087586598e2bc5d8e514e37c608d51ba5c822c748c131c648a31662546e8b916e264e70d918233c318b317622c628eb17e39c6386f8d52e46e96a1422946488b11e28c4c8ab0df37437ca70b70d21f45293e1962bc5b8dd2e4284d71aa3a4d1)
(br 116
(k 8 24 0x6386e9763ac5585d9362746b8e70d333c29c6698a19a5f82f85799a3944982d1ae2745c8dd204348628d510235c538699760d6678354d926c6e8669d619a5f8628cf14e64b9e16631c5f8cf0f62945589f14e2ec408dd1d41d44d8bf12222c668970b635ca90c71b22742348714a11a728cf0c529c26ca90fe25c34cbf0972ec2eccd1ba0d315e6a9d61aa31c598cd1ba2fc4d9561ce314c964c23c5f8e716622c4b88712a3746b8cf14e26c1acb50e51b2354678e72e4244758a911a2ec668ee0a53649f0cd324334728c50aa25c6e88717e102488eb1b2578920a534c5f8b3176394294cd1d635c638698d72546e863992428628a51a63744e8eb0ca26c6b8b5192608728c7166264678bb17e374758d530c3146b8bb15233c558d5132334d1)
(k 8 26 0xd11563742cc6c96e1964c84c8d923c374890cb1ae2cca90d70cf32c234931322d4c30a91263446c9aa0e635cc48a311e3046e8d520431c5d972728728c33145f8751363241ca618489ba33c6885a89d152344368c7186374c90c91b25c86497e0b634ccd37c2cc6585493a234224d30c926c4c8b71aa1a63049307529434c668f61822943c86f98626c6a8c931433430cc711e35c658c125429449956152304618a3132294478a139432cb90b91a63544e8cb17e35ccf39c2bc34c6b8d110e254c916a334548b90a530c518b30be1ec408770ba23c5f8c11563546c93e0c931c498739ae32c2a4698d71925b8649be16e4086a95e3045c85b8b927c27cdd0b719239c8d1460fa23cc309f33430c990c7112558324af186304168d30f6334558a13443346497e0d51965b8ab1ce344d90c718a364548b91a237c618dd2eceb)))))
(br 90
(br 115
(k 6 21 0xc10931662a44698e27c31cdf1d62ac688d309f1ca5b8cf0df16e3aca30d319e5d822c5191a304699d233434c598d10e2384728c519e2a4c908d0ab2ec4e89f11e33c629ae156768db)
(br 108
(k 6 19 0x192214728950e307d394c10bb28c678dd17e27c2dceb0c13b4468b30ed07b394648e31c21ac5d9aa1ae27c598c31761944a8e50953b417c7f18a2a45b85b9a23ac6e9d21d23b4188dd1c6668db)
(br 109
(k 1 0 0x0)
(br 87
(k 6 18 0x16637c5b8ab384308cf12e3346a89b0699a237c284679823746a88d18e1b45c89712a2fce30e11a2264679ca1be6487186e9aa24c4a8df1a6768638c91ca38c708649821824a8609ba334e9)
(k 8 28 0xcf0c11be2cc678c538c4f8a90e329c518a50e51f4314b90df19e6386485c99e3544b9d618233c6a9a61aa37ced0c90e51d66a8c11da31c599561da5d830ce51d637c2fc9f14a1aa5585c9521c6698699763b4e10ed0c931c7188f1662dc758e53a4930e23346e8d10eb0a538c6a88317e35c254e11861d6598ed0dd2e45d86f9360b73ac970eb2640ce669d219a31a758c70d62247695618e3b46691628c3446a8d71c22ac768cf17e17e27c6887d1d2324eb0b71566e871986608344709be3a4068eb39e0c4d58991ae22ca90e31da3a42e4d70a73446a8b717e1c6344e10c5324599a642834c628dd19e354e31ae1be2ec678d1116728609861ae6686b8d527c17e678c51a23546e8b71ae7586684898234c728d71767685f85f9a63943f8cd09f1a26f8db8e330c394d70e323c458ed384a1)))))
(br 92
(br 114
(k 7 19 0x18e38c6b85b91e1325286e8cd22c264bb09916e62838caf11e25c9b0bb0a6708749923b46f85b8bb0da36c6f8cd1da364d50b314a1be708c90ee3b46b8d919a6885089316e22c768c718a21c688cd1ba3a4528de1aa2ac648e31223644589d14a0c66f8a919a3747497e16e136408bf14a3146d8c919a738eb)
(br 118
(k 6 20 0x21c4d8d10b31267489f0c717e384498cf0a12cc2a85f93e3446e8e7364304a70e9334648658c138c2344f87907b2fc4e8c510e2a4378c91d26f84b8a514e1cc4589f1aa264748679823247195619a0e6608ab36c32cd7)
(br 115
(k 7 29 0xea4c85f0e21ec6f87711a0ee658a917e1a64384394a196668970df19a4f88f16e19e4886f94608d34cb30c1384214579020af34ce309337434c7199217638c3b89315e26c648eb16662828ccd1d633c598d31c26885183a88d34cdb)
(br 79
(k 7 23 0x35c6e8c70aa26c6d87f19e2a44a86c8a30d226ceb1420a7364df0a30933a4598cd1d45786f9921ae304518b314a37c7489523c2bcd10cf1ae3746d8551161fc37895156284688c915e408579320cd3a42a8b71826a8bf0e91be354e3)
(br 113
(k 6 13 0x17ca51ae14a698951762bc35c579aa1aa6e84e8bf1ba4586b9d61422dc6a8cb1d26f86485b93a1dc6b8751aa374c5)
(br 59
(k 7 28 0x32c628730c228c6b8b313225c5588f1ba1fc578c119228433c7486793232c5786512e28c6485d98e3146e9d610610a1bcd719634c6489b12e29c3acdd15e2e829ccf10e304698dd1b2324598a30d72ec274cb06c99e6d87498a3a87589d1ba19c2f8710e625c6d0dd1ae21c6d8b318a1cc368611f434c4697e18214e6c8dd0ae26c3688f0c225c4c8c918e284a504b98a2bc638711ec0d2748d935468881)
(k 8 24 0x176384384b71261766b8354df0e63146690617635c67b5a1b25586a8c2176354650e128c33c8f0d529c33c37ce11b26885d9361be5f86f98e19e4e8132689be1766389d1a63146a89b16624c558cd12a35cc90e136c31c34ccb1462ac4b8b30ab364538698d912e2dc5188312a2f8c91761b23d8679261844d8e10a70f61924e98a0cf1a6468cd14a2ec4d86113a3784d89323c3346c9aa748748339b2384194931563446385598234c384af0d3354354a317e6e8708cf0d93a44e8a90de29c4c87487499e1fc6e9a61d2608708d92bc6486c8c115e274709b63341ec578811422946e8cb0ca3844d98e1d231c8f0e919a384bf1a23a81764d8cb33c6b8c90cf36c2842349b31c35c678e908d36c6f0c91f43246d99a0f618a4d9261be4c84c9ba2ac2bc648d9344eb)))))))
(br 96
(br 114
(k 7 21 0x11e538cd17e3546386907d0da39c6696e14e2147f0933746d8cf1ae3ac26c538b71862ec648e10cb1367684d9aa3ac6d9561c626c950d119e2ac6a8ed12e1866b85390e19e748db1c63845f94a19e35c4188f1c22fc5389b1a21b6364b718a38c758d528c33c2881c9ba2fc4d81d0e722417c851c2314438d516e36c768d72a42fc4c8c51a226c638b706914a3346c99e1ae3244c8fe1361365b8d93b4344324ed1ba5d8e31d6508df)
(br 118
(k 7 27 0x698cf15619e4c8c71162dc294738f21ce21c7d069922428528d223c1226895e1a6548738873641ece10e71a234c9f0658831e46786913a4482acb719e3443d86b10e4d821cab1b239cd50d914233c0acd329c2acdd0a71562dc578349761ec1f49b0b71ce34c8505f2642eca90a727c7099204b1425d8c90a734c3c8e33346f85d8cd0990f2244af13e32c2e8cf156224699b61362ac358550ea20c438a71a631c5489d19e36c378d914a344e9)
(br 111
(k 1 0 0x0)
(br 110
(k 5 14 0x4c8db1aa29c748c90c719224465956142364688a71aa3a84a9021b62a4638a72bc354d316e1d2628e1)
(br 102
(k 5 13 0x2ece91c232c6b8518d315e1ce658793143a4708e71ec34c5d90623c2fc6b8cb3443546594e1d66d8e3)
(k 8 28 0x930a933c5b88310228c3acc918626c5d8ab0fa29c6989712231c2fc6488b18628c0a87d0f60b42887914e254e90e936433c4b8bf0cf29c5d87938c2fc719961ae2dce10eb0d3214d115e12a18e658bf1ae1ac488369462bc408c90ab17e2a48b0ca1162545d1422dc28c264a115e1dc459c60fa1d23a9a21a22fc638e10ee1b45d93e0c338c6982f9ae3a46893a7385f8d10bf34c5d8d70d11bc3445d8c327c2545509d18c39c4e8bb12e1142a8d30c621c478b70ba1ac499521c6708cf04f9264d8578bf36c538698d719e2ec498951c61dc6d8e13a435c708b71ce6c94a08939cc88e307f1943c8688d92bc548718af28c1ce2bcbf1c62dc549261c650831ce31ae4d83f9a61c62fc870e73ac5386880bcaf384718d30d129c759d213a2bccb0d733c6d98a15239c688c310e1a26b85b98a18a39ca109f1ae5d84f94e15e33c6486493a384e318e36cd5))))))
(br 98
(br 89
(k 8 25 0x2649d1912fc6d8bb0bf334364cb14634c39c7b15e19a3ac698c31964385d8db3b47087487097e2bc758bb14621c5b86599a0be334db1a60ca768768771a63f92210233451985186374578570ca32c3e8ea1da3a4738831ba34c7093e09b1d44e8e11962dcd50dd0fe3b4e30eb1b2648238cb0ba2bc3f8cd10e3743b8bf146548518619b23346d86a9c22dc4e85d15231c324eb25438c698cb1062fc578dd192384a50cd0953ac5d8a918634c718ed0d3186658459921da709120e73a45189314a3544d89f0ea2ec2bced1c21d671857992264688578a334c8d)
(br 82
(k 7 20 0x718518cb1ba698c70c7284408cf1aa34434caf0973243549b1b62ec28c718e93841c2668af2dc3a4538e30c236c29ce11a22ec638a10bb354d91ce1ae1b2658c713e1ae5d89509f25c518cd0db3b45f8649a62dc6e8658e715e2dc4099e3a4df)
(br 91
(k 7 20 0x37c4f8cd1b219a708a714635c37ccf09d1d24d8749322343744b84e9361c4708cf39437c728c311a3d82f8cd1be364748c336c0f6448691ae324468a70a73a435cd9186758ed0578f6688244af176364d50469d63940b8e91a233c6e89f1323b4e3)
(k 8 23 0x19609132ce519a27c4d88519e1fc2a8890f231c6f84e9d20cb3943b87118e27c6d8e91ae384a30bf13227c6586d1363b4e30c31ae39c4485519237c7689d142758538eb35438c29cd31be11a37ceb1ca1b6378ed0a31d632c970991c236c6a89531c6686b8cb1aa3ac378d3274bb0759be32c3289d17e31c6689f1a639c18c27cc935434c638c91ce384668cb1ca7486a8eb0f234c4a9761be2046a8a31c2334d10df196254448e93b46c95e1c23a434ceb0cb30c4089913a3947685799225c6d8e33742747386d98e2fc678dd0dd19e2646599212e33c6393605532c750df1364f84b9463ac21c4d84d88e174348cf1966a8688bf12625c758dd1064486e9da35ca9))))
(br 100
(br 84
(k 7 19 0x693b4d51c21be6787692e13e558708eb1aa2dc768d334437ca50ab12629c5291e31c2ac599ba1a223c528eb0e62cc5589518e374db08f1c25f8668ed14a23c678dd0e622c5b8ab0ed3ac6386f9b61dc5f8e21aa3b4e70c31562644a8a70d623c458b312e35423ce717626c698eb16e658d7)
(br 82
(k 6 22 0xab16622c6185319e36c7386508d3646b88513634c6dce919a27c394c68671d22cc3289312a11a3c89b1b2374d518e1b61125f8dd1b23a4df0e93843547489b1be374bb)
(br 80
(k 6 20 0x15e2eced1a20e22ece51ae1766c85b9ba23c4f87699e14e6d8679c62cc7086597e39c668c70ed1b224c688e51c627c6b87298e37c6e8b719639cd5)
(k 8 27 0x668d91ca20c6a8e317e35c4b8659861b24d85b9a619a32c8b18e1d23ac768d912a196618769161563287199a35c6d89f0cd1b23a46596e1a2354728bf37c344578d912a36c7189f29c6993a1be2ac6c8e51a22cc709ba0e9156428971963644d8a71c432c748b71c624c679ce0ed3ac5d8cb1ba33c618931ca31c18e4a9d2126274df1b22fc16e6f8d31ca3347494e1b616e658831da31c598e713e2fc6c95e4687285f1d223c3184995e36c688d905a1b25f86b1363ac3a4c71c2196738cf0e9334334ed0e5166204738d93546e8748931366f84e8eb0af37c9f05799e374708951aa24c718d90bb29c354b31a21aa658669ce5b91217e2cc658dd13e39c768cf14e24c30c659ca13a334728cb2ec6f8768df1b63ac558e70a734c34c9f0eb31c3b4e90d32dc374729161a6668728cd13a354689760db3a4598ed1962fc8d2bc99))))
(br 102
(br 113
(k 1 0 0x0)
(br 117
(k 7 27 0x478831ce0fc6b87d0ba264428ab19e2843a8bb09f14e14e6c88112a39c678bf0fa2649d0cf17638819c9d1061ec354a71ae1d45d8bf19e13c558610e2264738a110e3f82445096635c5f8e71764486c8bb3841e49703c966368db1a2196518ed)
(br 93
(k 6 20 0x4a95e29c618cf0ed39c658b31ae1dc638d114228c344508c71ce32c678ab1aa34c6b93a1ce284618d119e384911b63646e86d)
(br 81
(k 5 16 0x5b8b30a61d44c8e719637c698cf1ae29c21ce10e136c6a86d8a719e1fc5b88f1aa35ca9)
(k 8 38 0x1da3546d8d71c225c528a705591a13cca86d12e1042284731a23c3388107b264328631ae18e738d11c211a6d85594e374348d31be658658e91a236c538df1ae1b4850a733c31c4e8a724423c768e71a21fc6a8df1ae1b4488db2243845388f36425c4e8951da1ec468709b635c6e87499e1b66986e8e93440f2748a71ae374658951a65286586593a1a2578db0c63547686d1be35c6c9521a234c478a91964c96e16e3a46c8ab27c1562bc36ce10d26589f1ce37c6c94215231c2386310e1e44487495e1b4428d314e3544a8df1ca2841c4ed1ae33c3a4658ab19e7087493e364bf0ed0529da6a8cb0e525c3a8439b233c4f8df1ba39c284db18e0559ca658d51be5498611a2dc196688853a42bced0cb1bc32ca70b71ae25c2d8a717e3546e8af1da548688379da6c86d8dd12e224748448ce6f8448d115e6981b6768a9354658dd1a21dc558c7284b3)))))
(br 104
(br 84
(k 6 15 0x31ceb0bf37c7086f93e1ce528e916e0dd294d30e11d636c6e8d31ce26c528d218e768678ab1d6374739b211a33c5b8e10f2728538679ca1fc32c9d1aa31c6d8509da618d7)
(k 8 26 0x3b47382f90614a7284e9d2146428528c32cc5d834c728be468738529d24586c8eb18e214728bb166234890ed1ca3d8294e927c3a4294cb29c3b4274cb1ca2ec638ea1da718769b61a6708dd0eb1ca6a85f9be35c39c758dd0cb3b430c6d0d621c1d8db1d227c6b83a9761da394738db13e2ec6bb260af214639161d6718e10af19e35c639be4c86b8e71460da6988d14e1fc6a8dd0f22ec6f8e52dc3646988d1ce3946b8769861da3f8e10d327c6d8990fa3ac2bc9d0a31c2638cf0cf3546f8dd0a31d634c468dd1aa364678df2fc2bc429764886a86a98e3844d83b0ca32c288a711634c6c8b71ae1aa3846b8650ea29c4689d136374e513e15e6f86c9da0b73947585b9ae34c4f8df166374bb0d506d32c5b88b18635ca50d519629c4f8d32fca1))
(br 106
(k 8 23 0x1be698bf1961bc3f88d18e17437c670bf394284728bb2bc2bceb0bf1e439cd90cb2dc284658ab18e2fc910638bf394364eb0d9204364af06f3a47385f8c337c2fc990d938c3ac4689b1865d8639ba12237c7594e34c9d0930eb2ec3385f09a38c6f8599b22842bcc71d239c678ed17e4f87289138418e6587195e34c4f8619b239c394e90cb2ec708dd0bb37c32c5d8af1ba24c6789f1c630ca70d317e36c748bb2cca50e30e717e394d31ba2bc6586e8d33ac1fccf0bf264618738cb1c6214478d70cb24c5585f18633c6e97613a3ac6f9420fe26c708cf1867482ccd313a394768df12227c738cf1126c92a08d3ac578cb0be1965085d8fe18c3a8d915614e708df11e15e738418bb10e34c5b8672cc20c5b9da15611e7498e1ce29c5d93e15e13e639ba35ca9)
(br 108
(k 8 25 0x33c6f8890d627c2fc7585f1366186f1462344b8499c62542fcdb0cb2ac768558a737422c518dd3a4738d30d71d21d26584a9561d2698558ee24c4686998e09335c559c636c3a43e8c730c204538e33747394a1962ac3988f1c63a46e87112e2442aced17e1f46788b10236c498b71ce7287b0d71da39c4a8a70c314a39cdf18e1be718e51a6374a10df196708678679962dc4a8930822842fcdb1362cc708ed1760cb30ca50a51ca748528bf23c2dc37cc319e488708bf27c37c4d8eb1c22eca70e11d2638dd1ae39ca9)
(br 110
(k 7 27 0x728638af156698728e322c34cdb05b942664368c71ce1445f8f21a62f86f93e08b64c7d0e523c2846f06995e7085b8d317e448578c71ca1f43b8b717e194670e51be5386392e1b67587f0639b63ac6993a1ca748699da1d22ac5187296e2cc6d8df1ae31c7395218e2bc728a113a37c708d71da33c910df09f3ac768e312a1743b8db18e34cc3)
(k 8 28 0xe717e2bc5b8c312e09118628ceb8351362bce52541447393a15e6386b32c13a1e4cb16e31ccf0af29c30c6786b12e6f85b09b1b6508bb0b717e758729da0e93b4738a71d6284599a635c4f81f46b86597e2641c8510ba23c518df19e12e748558e91ae5485d9ce1d2598519b610a09219e4888b1c66589717639c6d9861963b4718b315e33c870cb1c61b65189931ce516e1d26989f294196728db06a31c6b8549ce2ac7187497e1ac4485b09d3ac1ce294e919e698c31b419e748a31422dc7387295e1a4538b31762ac6b8679a618e2fc698771ce20c4a9b616e31c3783914e37c6b8db1423ac7398638c2d8811da328678539be35c36cbf0691964a8428a526c2947714614a7385b8e20812ec518551c63ac5f8fa23c3ac7f057996598ab0a93946182dcd31662fc558c31d6394a11d23b4e1)))))))))))))),
(br 87
(br 117
(k 8 20 0x5f89d0b71be6786798238432c708e92b42545384a93e13e6d8509662dc284c737431cd117a3b4344618dd162234678b30b33844e8bd2942f47699205991a7487b11e284688c11be38437cb70b133cc50cd8911663a49d19231420c6899b2b40e24a9a61223486884f991274ab17a3042cc418c3284314638a7176528993542fc648b917a2b4688cf1961da29c629aa3a45b92e19e36c558931be254568e90c71766a87d09d32433cc514a1d232cb11da6b84486898208b3445d8c71742549f15a18a4686192e33c2b44a9720be2b49d0d52dce7)
(br 115
(k 8 26 0x2244689115a14e648990c12c44a8a90639622dc4f8a91323846b8d53a428cb908308f22c6b89f18a2c4438e13444d8708dd1ae2c4e309117e27c6e8d51322a44a8e91ae26c718b12ac15a2944a98e2a44c8ed18a618708d12742c4cf0e914e20c3a49b09b1625584c986186768d70b734431c538ad19e1a23894638ccd0c92cc0e131ce916e5a8db0ad16e2e4344c90ad2cc334648a51b64c8bf394354618c51ba3b4588d71c233c3c8910da38c548db166394bb0669321da26cc9081354204b50892ac3885d9520e21ac5d9721466d8409a21aa529a61aa1c25c8c313634c458e91b62c4df)
(br 111
(k 8 19 0x698ad1ba2c45e8728c51766185a8559422c4568bd38c12a589961da1aa5d8ad1962f4b90b517e35c498ab0a1354628830c52dc568bd34416a688d31962f4e10d108720411e448cb1462d4c50a1354204c30e53742ec688b51da5c8ad17a648e90ad1620e6648d1156294db0d718a32c34cdd1da18a648b91861426a8628c31322ac6a8bb15a2e5870e11622e46496a156688e927c196324c51a22ac718a51ba0a127cd511a2e46b8bd0bd172568e90bd1661ae52881384a90538811ca36c6895a294104dd1aa22c3445498a2f43444f88d1b65a84688b13e1f4449723a4cf)
(br 105
(k 7 23 0x314224bb16233c4f8b70b131ce90c718a27cb50d532c6b8db1722f4648a708f19e2f4e10b518a3246a8d71325985a8bd1722ac4a9ba11223c284e91962a4628dd17a324ed081112688688cd16e1c2678c717e254618a71562f4628d52942d46e86e9462fc2dce114235c5885a8b7344e3)
(br 93
(k 6 17 0x314678c91a212e34452883192658689aa35c5584c9b617a718308ad2e46e85297e0c2589ca18a12e7484c8973b45e8c91561d26a8b11a235c6d8b91ba38ccd)
(br 113
(k 7 20 0x1833546786d8c72b44486795218236ced0d5186688639d218e354689723842b4d71622f43845e97e17e36c5896a3745584a8e91622f4284ad0892946582d4d51ae2346d8dd244354568bd23c284a33943845e8a91562c49d)
(br 109
(k 6 22 0x708cb1ba264588c319e2541e4ed1723445e86d1220973b43b48716e2b45e8d712a294588931ba608a708f19e35c538bd13232ce50b91c26386b8953a43849d0e9324384bf)
(br 107
(k 5 15 0x688d517a2dcc98b31563b4658b10b938431c7919219e60822c3e89d31c5b8bd1da24ce9)
(br 118
(k 7 18 0x6a99a19a518b319216e25c648bd186354e91ba1126886d1562441aa558449ba3245e87d07b334468e90e91461e4e106516e354688a717a4d98232c2445c8d51962644a86491a196558688b7284e505f9a23046688d12a2e4708bd31c3946a8658d531cb50d11ba244508b71523849d)
(k 8 22 0x1526786699619a688910da22c5b8c313a2f44f8b3384314528cb10e1d44a8b71861ba598b114e2f4689822d4638c915616614a224cb12626c688a111e31c32c618c72dc558bd1ba142678688cf1423744f8831263346399219e588568e12e45f86e8c31623845c8678d11ba1365b8a515a2f433c491862fc294e167c324cb166519ca1a232c4e8bd18a2fc678a918230c599aa1962fc708991422cc5686d0e51ba5a89f1263542dc728ad13235450859912668a917a2c413e628599262c44b9821aa112668b106d19a628459261965a8648d528c708c131c3244d84696230c548b717a15230cd5196678678e112e2fc5e8a9274e9))))))))))
(br 89
(br 117
(k 8 25 0x1064a8dd1be38c488b11d236c648748c10fa1744499a19a6b81f48b0fe374c71da498771a6264374374c11d235430c1bcb71aa36c538bf3343a46a92e2d4638df1da1227190a08913a6a86b9b638c5885f9c2374374d30930fe668ed2842dc4e8dd1321be588b50e23a44b85a98e224274c30fa3b4cb04f96e12a27cd51ae324314538489861f4508b13345a8bf1da6c86f8a914e24c4a8d713e36c5b8d51a630c244c50d53245f9ce2f42f41bc7913e1964486f8d539c17c9d1c6334508db1d2374bb)
(br 115
(k 7 25 0x3a4588bd1726f8b50da27c37c1ec45897244409931461f4368c917a254248ce1be428730f22742c422c4d8b1324314e313a384c70c71963845f8c31361626e8bd06499636cb50bd2e4e50971c220c1f86b0833146d8a70cf2e4768951ba2f4bb08b35437ca91ae1b63242d4991da1724686a92a3945e8ad0831b62e45f0b51923545c95235cd3)
(br 113
(k 7 19 0x2c4628c11c2374374df05f1ba5c86f9aa3b4930ee2a437c768a915a3046a8b11b63146e8cf2142146e9461ca374bb0ed16a1aa35cdf16218e5f87697633c6e9421da28c6f8770fe23c284bf1762ac728d734c2dc5f8ad16a12a1be499422ac2fc6998a6c8bd)
(br 109
(k 7 18 0x6585c84199a398970732fc126728cd172384658bd17e618488df1762a4668618971c21cc290c12fc5f0512ac21430ccd17228c4e8d518a2a45d8bf1d2384790510851e4d30ed0bd34c668709be294a10d31ca27c668bf1866e8728c135c3a4c9)
(br 107
(k 6 15 0x37c6a99b0d962c5c8499d21722f4ab08b12a27c648d517a234569961b211a30ce91da1da6689f08b1e4a10ed1b25d86c8ed1ca3a45e8d326c1422b44e9862dc5e8d53043a4b10d91be186304e91763b45e87699233c91)
(br 116
(k 7 14 0x678729ba1924b84891a1e4508b50710e537427ced16a354469720ab2340a63c96e20c304ed08d1ec6a8ad3341fc7689914218a4897e182708468b50b53647285f932384a50c11ca2fc768cf18a364c30cd30a1264a8a112e12e394d916a1766a8770e5264364668951c25b81fccd3149b)
(k 8 19 0x18a2fc5b8cf1762a430c628cf1522ec5f8ce19e698669962c42c4699ba2f42a4ad37c36415a6c99e2746e8b71820a133c5f8bd1ba6986c92e1a65a86a8b115a2f45a8bf37c11a6786c98a2f45f8dd2ec37c5d8c912a374930cb1aa3045b98670815a698971123845589e3745c86c89715234c5d99218633c649220d32ec9f0b919e2ec304c91aa2dc6e8c71ac32c6c8b91ba2f46a94614631c2b45c89f3646e8c31c22dc950671822f4618930d917a24cb916e314548629a66682dc399b231c284cd1ba14233cd31c25f9da1c20b7304528659b21825c8c719a37cc30499c25f8bb0b91c230c5f8cd132768bd0bf2c424c6189f1b21dc5e87691e22c5a86093232c518b9324126608bf1be2d45e9ba10a364648cb33ce5)))))))
(br 85
(br 115
(k 7 19 0x18e1ca658628a317e354c107d2c45d832cc11ca37c678bd0d13145d8d5224122728a336c14e4486d8c67586a8890c73443c8a30bf36c6b8bb19e18235c409d618236c6a8b2498c306b8cd3445e8ed08933c728db176698608bb18e2b45e8609627482244f99636c6e8bd0d116a3746f96211e2c46b9260ce34cbb2a413e768a91d22c45a8df1a62b46d8bb1d61826a8589361763b4bf1860ce304c52642ece3)
(br 117
(k 7 21 0xd71361ae408b90c5172224638b53246e83a94e4989f0ee30c4689917e1363246a8bf19e35c6f86b8cf29c5686b8c919e4f85b98e4284c8d117e36c6e8b906335c4982e4d72ec314cf2843146785697e29c649b23b45e85f8d71921be314bb0b71be438769322f4e3)
(br 113
(k 7 22 0x1aa3b4d31625185a8ed1ba22cc913a35c3f8751b63a44889717630c568bf0b508f3246588d17635c618dd0912fc519ca1422e4588cb39617c568b717e33c5a8528bf1da22c50926162548e937c2d46e8a306d2dc1fc4488d13a22c5188f16a324ad0cb37c0ea29cad1ca314648dd2fc374bb1626c8bd)
(k 8 19 0x182182628d51ba08f2dcb91ae14e3066e8b91762d4b106f14e3145b9b61021e4609961362fc6e8c519e6c86684e942196628dd17222cc90659b2192518ad182619ca3444c8264d90e53146089317636c568d517a12e3645e8931463146a8873341fc6a8e534c2942f8d11363744c88f17a5b86a8cb1926382dc4d9ca26424c728bb17a2dccd1b619a638ad1865f8618d31a26b9d21261264e8bb12223c3a4d30c763c354e50f61d22c46e8991223247290a1a6608db03a9363a43a4d71722fc488c31ca658688c11d25b84386596a324608b11321962fc5b8e610e2c43d8e914624cb912a2ecd90d10731ca5b8db1762c46b8c31a6508bd3b41aa2b4728cd16a3b43346a9b6498c317210226461891214548b10cd1da1ca6a8dd15235c61829c8b31ca10dd1a63b46d8e532c099344671b633c6188b17e3b4d91d22f4df))))
(br 83
(br 117
(k 7 24 0x33c6e8a518e37c2544f9aa0ea718ed12e498770b735c6d8b11322fc0ee678e31622d44c8c30b72fc34cc50cf344768548cf11e3b4e109f3542dcdb12e31c6f90a1fc12a5b88b1122c463837c7321c4f8c307933c254e31ae34ccb03e8cd1062c46b8df3041ae549961066286d9861725b8bf39c274678e111e35c618b119a2945c88d1da2545a8c510639cd90d91963544e8e71b6374668b91a25d8bd)
(br 113
(k 8 20 0x1121863d8730ee1fc4e86885a9ba234648d30a939c4d8b91863a8428768e61b63f88b1462a46e8bb0d337c2fc6e8e7364294e505199237c39c448b9152344d31ba3943521c2fc2b47914a16e6987313623424cb90b925c2fcc30729ba34c568bf60c990a31ca2fc6f8c71b61b6768ad0bf1a6394c90cb3545a8439723e8768d91be3945d8c70c1176698971a22d46e91e1a631c6f8a91aa2c4354b517617e6d8498c72e421c529a21766185c9ba508354d312e2fc5a8dd18637c7399e1921be688b91b63945d8c31ce33cd705b9a62ec5f8cf186364e1)
(br 115
(k 7 19 0x6b11e08b1d4d10d521c3e83e9862f46b8c53046d8608a513a25c548c311228ccb1c226c5d8708cb186304498608e128c2fc6699225ce519e1166f854824c753043c88d0c13245286d97218221cd10d11723583099e35cd3)
(br 118
(k 7 20 0x4c8c92846e8c719e2245c8c31c236c518d30cf1be6089f1360d12744b8cf0e131c344d50c72c422cc12141bc6e8609a631c5c8508b90e66786696e0d23844d9766c8bd0c91b22dc31ccf0b134c1c4c30b72846d86989b1b66f8618b738493)
(k 8 19 0x2d42dc6199a0a5254d309f2ec354364ad19636c890a504b90a668d933c314618a1146152678b51aa2ec6993a1b65c8bd3846e8c71823443846c8a11b635c23ca916234424cdd1aa1b2294698cf1c235464972162374cb06514a1b66a8d12fc1ba338d52ec19e32c671a228c5d88b1b619a234c90672e47098e09314232c672d45e9be1b6274608d50db0e118a2f424cb71621cc5f8c11646585b8bd1c2354a360c1ae6086099636c7098618230c6d8bb17a14a7085a99631c790e11aa2f436ccb19a3742c4d12243846a8971262845e8cb16226c384658b7334344dd264304688d509713e21c618d11c24988f17a10e658c53240a517cc317e2f45884c88f2dc6b8dd364e5)))))
(br 81
(br 111
(k 7 19 0xcf0cf2942c4e311e3745e8d50bd2e4d30b10b13245f8a51722f42e4c306a9424d8e90c933c2dcdd0b739ce50dd162204768db1a233c33c890cd23c568c71c216e384748c912a344618e51da5c8e317a0f631cbf1aa458b5)
(br 114
(k 7 16 0x648a111a176628bf0bf1c632c4388d18a3e85c9a217e31433cb113232c718d517a4d85c88d1162f4688bf2943041acb717a2942dcbf0bd36c719ba0ea26c6888b16e33c5e8bf08b324e708b35c2e4ed0bf1822dc6d84291e2944e8e709714a5d8d53841dc2744f9c2172768738931b65684f93218a2642e87d1da4d8bd09d1da2b45e9961d23446299e18a384bf0c513a2fc74875324c3)
(br 93
(k 6 17 0x18a3845b9c6344668db0c719a7486699e18e3446c8cd16a6ac629da19a7385f8d7186324678b91ce1244e8620e91c23b4658e72744317a3546e879)
(br 108
(k 6 21 0x8b304618c535c2e4619c23246589706b3746d8ad1aa16a374ed09d1da5b8769a22f431c6a8bd1922446b8c30ed374bf0b50a531c6a89715a3742dcbf1a22f4e30bf10e678e7)
(k 8 22 0x9d09d324618e917a2c45c8dd0b91a23a4589da1422f4768e91622e4344739921326e86d10c30c768dd1963a45c8bd162294628ce354708618e31c21ba498950b927c5486e9621c6384c90bf3140fa739a20e131c628dd186748bd0c314a3446499e0e321c5889717a2dc688e911a26c6e8e118a33ced1aa608768e11361dc3a4a116e09d3b4b11c633c6286099639cd70a118635c708dd1aa2f4739b60773b4748d118e3747387388f18e30c5286899635c6e8d617e3748915a18e3a87688112a2a4930d71c2588338e733c19c314e119e6d8d517a38ccd0d10c517e2546e9c62346d8b909b08f33c6b8c53a40b124ce913632c2dce1294568d517a0c108d1acd113615a678d513236c718bd1ae738588c719e1966089510a182668c50c538c3045691e3745e9da69830ced0ed33c30cdd16e28434ce11623a45c8cb1923443b4c50ed1ba384688e72fc6b8d517a36cb5)))))
(br 79
(br 116
(k 8 18 0x18219e758d519a2f4628618bd394708304d117a2b45889918a3b46d8e12fc334e70e518a2f47396a19e334344ad0853b415cc51ce2d4729a61ce2fc5a8cd08d31434c6d8d92642e45f996354618e131c2fc26cb116a3746a8db19e1b2618cb0bf162638588cf13a568469723b45e9ae13a13a22c4d9b22346d86198e1ca668e10a534c374174b519a7586c89b0a532c498bd1da344708c71e42846b8359963445e8fe0cd2fc708cb11e488528b91ba344698ee5b85086194a364698d1099334768dd0911da294b51c22f4bb)
(br 117
(k 7 21 0x3446a8dd11a2fc1ce2e45a8c31ba3346888e36c32cb107315230cbf1da3a8254cb18636c37cdd0bb35434c738dd60c688ed21c1ce6a83a97e21c31c6c996234344c90df2c4768d61961266e8d51ce34439cdb10e1166f8d31da4786f8cb19a3b4cf0d91823242d41b87f2e45886c8db1ce378d31be3b4d70cd1a62dc6e86b9aa2fc618d119e5082ecdf16e3b46786597e708bd)
(k 8 22 0x304cf15217a6588710635c2f4c316a14212a5f8d71ba32c5e9a636c1966b8c31a636c5d8bd364e10cb3445c8cd0568a50872e432cc519e3348b1522ec22c628db1963346e96219e284618d50a91866e8499a216e7085d9920c932c5d972338730c50c533c6e8d711e698186508ce5a9be0b715a33ca10628991be33470936608509162245c8c91860bf3045c8ad1a211e2845c992374930a11be1c4708dd11e6d8264c10c3294478d50529866b8bf192428678db1863b84d84897e30c678d71ba6c8648e11ba2fc384b71aa5d8bd394394608a919a1724d8549c233c6f86d8549be3446789713a2fc5b8c71926586f8cb16e334bb0e11966b82a4c116a394648cf17a699ce0d31ce608549b61aa618b10e535c2c4df0d51be36cb50d91a239c6b8c31ba5b8698df32c21c1ec449021d4398db18a384678d12fc26c3286599e204618d11ba5d8618cc99e264688e71b63746b9722f4ed)))
(br 77
(br 94
(k 1 0 0x0)
(br 91
(k 7 20 0x1321ba728b50d50ce5d89d0992c4658728c71e42ec2ece519e274658d20f2314638991da7581d4e51d65c8688e11ae3b46a89d1ba2d4488df30c374668eb1a219a679d2172162314e11863444e8cf1ae17e758399da37cc103a97e30c284439da37c568610ee1da658a51ae1262b4eb0ed3a42b4b91ce1d619c6399a0ce6646697613a394b53643046b8d518a1dc468970d93446584e87d30c394e90eb1965c8e11ba39ce3)
(br 95
(k 6 13 0x6f8cb1ba3a45486e8a530c394628bb0bb3a4d50a10de1965299e1a22a44a8c318a708688c714233c4e9921d637c739b20e92844a8d519232c6f8b53b432c748ed19e344628971b2284b1)
(br 97
(k 6 14 0x15a37c6686516a1be2d4c70e92241b2749aa16a284638bb38c1be718e91ca608728cb09d38c5d8d318a2b47394a19e354638d10c738c709da374364708e71da394b9)
(k 8 21 0x1d20d11b2568e71da374708d531c6b8344c919a33c7086f1ba3b4eb1ca1ca33c2e4e10cf132254708d5172718428e51ae748678b91c6244668833b47598218238cc50ed19233cdf0d71ce394628dd1b224c528e91be354b50d71d23b46e8eb18a264648e31b22d46f9520a13a4688b91d62d46286711e3242e8e70c92b4608991be5882d4759aa324628d718e374588738e31ba344588e106b324678911da3a4df0df1d618e768d52b41c66a8e91c225c378d71ba39cd919a5d83acd51ba264748d71da1d238c5d9ce304314164c115a6787389918e324548d52e4394718df11e2345a86c9ae3346e94a1da1d6738d719a34433435ccf1ba3a8a50d71d65a86698a1d622cdf2c4cb0e91aa334658c70e919a6087196a1aa1ce5c9b2196324639da1822e4a51be35c364184cf1da35c284c72b4254668c91822d4748d731437c7483b9ce0ee678e11b223c294a91da35c6e9761d235c76962394d3)))))
(br 75
(br 91
(k 7 22 0x33ca918a708709321c23344c8e736c60c4c8e71cc37cb90a90ce758348a9172304638b124c1327285293a374bb0db1d639c608b91be2ec6e8c71aa17e708a530c334658eb0e51265f8c30c739c479d2071142728729aa2b4418bb1b62c45c8a50d53ac7488f18e37c1f4ed1ce6c831c6f9721825f88f1521ca6586594a14a6c8639ce1865d8549ba38418ceb38c5e8d1)
(k 8 23 0x61996728cd05a9ca71838ccb3242b4eb04e996748508cb18a6d86d8e13b438cdd0eb15236c768b91c6738394768c92e45086498a2b4df1621b22e4528769423747486d8a51c22e4324cb1d2568e30b531432c568cd19238c709521d636c71962678d1087172254738a50e92c4668264e93243a4e31ba36c3547498615a374a10b131433c30ce91be3b4738d51ba608d11b2384c70e513a13a6189319e1862b46d0729724085687093a3948b0e12546d8568e93b432c618e718e6c86a9c61d638cb11a26b82b4ed0ed3ac6a8dd18a1625a8e30b1304304e90b136c3a47594a3842c43b4d51b63ac4c8c9182099304e328433c6d8a51c6264648e932c3646f8e919e3946d98619216a6c89d18a3b4488b11ba1d6748d72a46897e0c71863849d0bf13a5284e98a2d417c708c50e71d4719ca1d2364488c93b41fc4c8c719a2e4718c918a30c4e9421da588dd1a25d8bd))
(br 73
(br 91
(k 7 20 0xe71d230c6e8d10b12545a8238e91ca244688871ae33ce30e735434c234d71ce30c668b50bb3acad0e30c515a588e719a3746b90616a38c738dd09d3ac698e923c2c4608e51b21a62c46093a33c668df2fc2e4718810b922ce10c71aa274718c51be768588c50c5374688bb1b23b44e86198e0fe254569c61c63448f0259825f93219e364344e51aa35c6e8c51be30c758588cf3843646f9da5086e8eb1be3844a8759720112c4e91ae548bd)
(k 8 20 0x3b4608d919a15a728d714a374628608e518635c768b50d90c33b4688c13547486c95a1da3147199a16a5297e17e2c422c4e8eb1ca334a11526d8304c31d6394e706715235c729be1d2162458d11be0bf37ca50a51ce324c11ba0cd3a4b90a530c2c4ed08b08b264b50e71ba3b45a89927413a5f8d714a6a98e1d2142548638f239435c8b0d53042b46093a2943a46b9d6182718548a13842d4768c3116384bf0a517e314db33c2fc748a90bf1da588e70c130c264b51ca37c33c4c8b11a25682d4ad1ba6a8304d51c65c85f8ad1da1be304990e92e42e4d50b531c7291e15a1d25c8c317e6b8668d119e1a239c831be3147186297e1aa638e10e92c4a534c3a45f8b51322946b8528eb1ce254748e518e244678d337c3a4b90751ce31c294bf1a236c6b9aa08f3446b8ed1422e4628d31c24e8b10ed1be334748748ed1aa6987688d394ad1ba5d8bd))
(br 71
(br 101
(k 7 19 0x2c45c8eb18e418bb0e51d64e8294b718a2ecd90b70d12c4628951cc2745b8dd1ce3c84a8d92d40ce5884594a254e90b10be648bd0e534c1ca738c918a3846d8a516e1725d87397e1b66e8bd1a24c839c6296236c698c916e3a45e8d72a4274548bf1c21ba5d8768e72e4529121923ac5f8d117a374e3)
(br 93
(k 6 20 0xeb18a2d4a11223245c87d10e142668e10a11d23445b8d20ce638589ae3542545a8eb142334708d71526c8718ed19a37c850ad11a37c628e91c62dc5a8993945e8dd)
(k 8 21 0xb51c238c688db1820db2e44a90a1ec3a4d90e114a738448d10c938c34ced1b21923b4e919a3546d95a1d638c6d8e91aa6286b8e10e32846993a2f439c708db1aa2742a4c917a1c6354648e11a22f4a10bd18e394448c51b6528708d107595a508bd1b25897e0eb17e35c35cb11323b4638ad3644686c8ad3345c8e11ba1b61e42e4758e62d4458e10e11c635c6e8a520c35c68952428608cd1d631c768e339c5e836c3f89918a1a4359d63b46e8c717a182688e12841a2748bf09931c6d86895238c668d715a2f4729a65b8428d318e3947598f0db18e6c8e91921722d4768ad17e3246e8e108705d2b4408e317e2d46e8ed192699421c2738bd06990a2d4738e51a23145e8eb1cc22c7086b9c63b46e8c91ca2b4748749062f46993a37c36c458890ad106698509d21a6548bd294cf)))
(br 91
(br 69
(k 7 21 0xe71026c88d0ad18239c6d8d160c32c691ba3845a8b90b51c24a86e9621da3ac708b51e41c25c8489aa33c6e8c11b2418589a618e35c5c8cf1a220c708eb1ba7487286e9c23b4748d91d632c9907d1d2374568db1ae25432cc519e1322e4c70ad344a517a1b633c6688315a3b46882b4eb3640cf00dc313a5f8dd1ae2f4a9)
(br 67
(k 7 17 0x1a63b46f8ad1ca3542fc6a8db1ae3b4eb0e52c437c749a2508e31763842fc668b5172374628679c22ec688df1ca19e394b104a9a61e43146d8e52346e9c64284e89112a12a758c71c2344528b91a6264cb0ad13a334528d718634c5c8e509d2d43b4831be1aa2fc568ed284274339526c8bd)
(br 65
(k 7 15 0x1961ca488a918214a15a7188d1be314638e51ba428bd08d39c314768e31620f25d8d30d33542c4c72542c4529b21b23445c87318a2f4408ed0b918a2fc5e9821822b45888d186638739764c83a44a9a63046c8e50cf384468a917a1c26a8609ae1ba768468ed30ca1)
(k 8 19 0x5f8a50d715a7587d1b632c718d91d21d62b4588bb18e2e46c8e907932c9d19a1a238c364e90c736c659321963ac1ae618cf19c608669b61d64e83c9764686c8810d71d27184c9862842ecc50bb344274588ed14a3045c8df1c62846315233c910c30cd2646c8bb34c1a6278628de38c34c9d0e317c3acbf1da1da668759b64a8bd0e70a50fa32c851da162162428791ca5087586198a284378b919e34c9d0759422c4bf0a10d32346786b93a1ce3a8728e71f42a4e12b4314728659b22a4688cf24436c768d51ae10a1f4739c61ae38cd318318a35ccb2545e8f607b186528eb1d23641ca3d8e91d636c2ec850e134ca10c538c6a85c99615a35c628a11622a4678bb24433439cb11aa2ec3c8319ca196294c30cb1d67487498a4a8528408d138c38ceb1ba2c438cdb17632c990d518215236c629d63643d86b9861d2394738db1aa1ec638dd32c39c628b911a35c758dd38c6993a2f47f))))
(br 93
(br 65
(k 7 18 0x37c5f8cf2947684c85c9be384698ed1a22f86a8d91a23245cb521b237c768791a65486c8df1d437ce30a533418c438d119e2146d8e11ca5886596a09d33c5c87d0f6196384991b61ac618872b4394638851922e4628d72845e8dd)
(k 8 20 0x6586591a3246189919a36c23470879095394850d31326c8528c51ca0a4d999d07e30ce717a1aa39c6f8d717a34ca90758f2488658e919318c468bf1a22a45e8c51a64e834c5f0ea2a4364a517a2c4468910bf2546d96a3743144c8738d91ae31c3b94a244468b915217e5686f8e71b21242b48512a3a46a8cb1523385686b90e39c638ed19e24431c8d15215a588f20b137c528d51d232c688142265d519ca90672b44888d12a5a8bd1923747f04c9961da738d717e1dc394951222845489d17a3146e8e610234c468871623b4324768cf1a61b2448dd1aa214a90750be38c568c51ae5a85f8768c337c5288d1ba33c394e9284354374738d51da3386195a192354618f21da374b10bf18a374768ad394950e319217e6a8b11961a67685f98e1da7293204a9d63c9220d1394738c51ae2b439ceb0de3b42347398e33c6993a2f47b))
(br 69
(k 8 23 0x7394a1ce588b50e73a46e8d70d22e44c8718a509d3a43a47695a314264b52142b47592a1aa35c648dd14a2e4608649a65084e8a536c708bd19a0d730434c6b8e32b4284d51ba10e19e508e518a2a46b9b20d318a708e52143ac6088319e354e70e71c66f8bd19a5f8638588ed1c2354738d31924e8d70b13142746498237c728638eb1ca36c6a8e10e1172768d71a65685899e0f234c39cc71be39435cad2943b44a8d312236c608d91ba294628e11923941d6638a52b4990950b518e3646495a3746d8e119e5f8bd0a51b61b6314709ce2f46b952334cb0eb13a3146786594a34c548c70c71d2354698d71ba3b4628719be4285287595a3042a49d19e3b46f8dd39c32c3b8d513a39c6f8c936420432ceb10a36c6396a2f4122568951ba264718d117a5f82b4e910e36c6b8bf1da37c5e942334c3)
(br 95
(k 8 25 0x2c46f8e51d635c768e7095384668e30e10f218e4c8e70ca568d5042952678628cd1a235c6c9861ce1ce748eb162224698950c3214a5099162102718e11b65a82943d9c62c4768cf0b11d2358528e6354394698eb3842c4db2845e8c90e91ba39c5487382f9624c8b509d1c661866899162448d51ae1966d86d8b11922a46a9221d22b46b8951c636c6884e8e339c39cc52945e87488516a2246d87b18a2f4648cd33c83031c7692a3a4708c31b633c688c91aa658ad0eb1d2304648c315a3546d8d327419e5892235c66830c698cb254678659324287489939c324274e70e635c708cf19a224a90a915a32c6e8d71a6304d917a10217c6c8990eb186568c112a354648768c51866d8bd28431c3445486b3ac398318c734c5a8698c732c344db29487)
(k 8 18 0x509623243d8851ce3646885889932c1a2254cb2d4664398d92b4394a50c114211a34c728d718a5289938c33c698ed14a758659b62f47086587189d39c6e8569be354678a11ae15a33c19c690fe39c7098e15a394738d318215a6f8dd19e1da37ca91dc1fc738a909937c3847d1423546b8cf1ba5c8bd0d71a236c758b518a16a678bd19a354a50e51722546b8a10cf1ae32c738e51aa608509be142768cd09d1da1ae6384e8758be334e512a264ad0eb19a214738991be36c3b48d0ed33c6c8378df3241a66a8d61da37c771ae548bd21cc3))))))))))))))),
(br 92
(br 114
(k 8 22 0x771062ac5910e1763846b9262742b42b4970b72544e89308709f0df21c5b85b92a2182fcd524c294448c515a4185b82f976334991990d63045d92e275a30e439c2ecaf0431ce5184185a15e2cc3c9521ce2bc870590d72bc6c92a1ce4c85d8d924c2ec9d0ed1ce35c6f887192274d10e31da2cc6b89d17e388ca14a38437cc91861be558708e72bc2acd90e33546d86887d1aa6b8bf06d30428c478d70c32fc810b71a26690a0af354648d11861e42bcbf09f15a608db0ed15636c619b21b673922126146648e709325c3c89f1225e86b8a5112264c08c906b28c6c8b31261be688c137437c518c51662ac528bb15a0be2bce10c519a4c86f87095e2944c9a22fc769623ac2dc5e8bb1aa38c548ab0eb15636c3f8bb13e2a4c50b730c30cbf0d52d4354ed0d1374334428bf304344418dd19a304718b51d64c9360c126c758a916a25c5287d13238c264bb0b72fce9)
(br 108
(k 8 23 0x1d22ec738449b63b43994e33c2947f0e710a304b307f1ae2245a8ad33210c6092a32c6183f97e1be0ce4a8e918a334214dd17e17e769560e614e3387f0e21ec568891525b837c748ad1961ec678f21d46d8851aa61c4a8e7182488538a112a2f46e885122518468538b717e294588f214e608a11761826283c8ed2042346087f18a3983b4792d4204a90d71aa32c518bf1b62546092239c9f0e91ce17c468dd19e1fc4a8ad0e719c39cc10c13845f87383c97e769260709aa3c8ad37e2845b8951660be28430ceb17e1427686590a1d65b8ce1663b4e918a39c5a92e0e925c538e734c3ac658ad17e28c2dcdf1ce36c6687394e304508618e71d4748619621ae2b4588db17a24c609c21626e43c9da1262ccd10db12627c6196a34c9d)
(br 102
(k 7 21 0x930762ac568990a929c224cf0a91dac18590a91aa33c7517632c33cc506d2c424c2ac7499e18a4d8b117615e324748d73b4810ed2747184d8e719e2ac498b710e1ce538c911238cbd0ab19627439caf0da2ec5f8a90b12dc3aca30bf3b42fc5b8eb19638c5a8a926cd10eb16e3b4719b6182354628931ae20c5a8ab16e32c2dcdf09d3a43a4cf0df3745d8b11a238cb3)
(br 96
(k 8 21 0xdb0c539c768e90ed3843b48714a18624c658a70eb1da3a43899e19e2fc688d51ae29ca90d51ae27cbb03f9763acc50e71966981fccb36d9310a1da3846d8a71a26046b8d32745986a8e718a3b429c9d1b614e2bcad0db2fc618eb38c314768bf1aa36cab0af1462cc439ba1ae1b65f8a91462ec598ab18a1f4578689ba16a28ced0dd1ce6186e8af1ae30c5f9c212a2a439c9f106214448d31566a8ea19e1465f8af14e3747685f8ed25c3b4d50d51ba738759ae508df)
(br 118
(k 6 21 0x6712e1be4f88f0df2cc398a70d89be1e4af0cb13a388b10af16a558124df1c62d45989d15e3f8a31c23743d87515a24c4d8d1)
(br 90
(k 6 18 0x1a21ce698d714e2cc548719aa1aa558719863741926f98a1a235c6a8dd27c34c751d224c4b86b8cb0ce758db)
(br 87
(k 7 19 0x4f9963446e87310e2fc538d50cf08716e6889f0ca2fc6a8a1176176539be1a219e2f8ad17e32c6d0cf03d344e70bf2a437c5b8a717a3541acdd0bb2b4438931ce2fce30eb0b113a6f9c216e33c6a86995a1d6344bd05f1d6588699361323acab0d124c950771aa38c678688e339c568bf1963844f9021462446b8d11922ecb3)
(k 8 22 0x6d8e90539ce354cf0e725433ca90d51b65e8a50db2c439cc90e93146885b85d9aa2945f8a138c2a4dd34c15a738e1176344a313e18a1a6678bd1761a65187f15a20c14a6991e24c4f85e8d30fa30c448b71ae16e678ce19e314a91c234433c648a50e12f46b8b707719e628d11e434c5b9ba75821c224911461463245d9621c65f8d134c5485e8b11765585d8cf1522f4a710627c0be32cbb1c62dc38ca10cb1aa2acbd0bd29c056508e327c670559622245288d0913445385599e0ce548398ab15233c5393e3c8e937c0a31966f8a10ea35c791c62641966f8ce2a44a89112e24c4d8d12cc18627ceb19e26c5f8c91961d6738d11c22cc538970830bf23c4b89f0bd21c528508329963c8618d12c41ac759921422dc7314e3842c4b337c142759b62ec35cad09916e2a4628e116625ce90d117e27c738ad1b635c5d94634c9d))))))))
(br 90
(br 104
(k 8 27 0x351962dc3787388715237c7098e035136c98b70642ec4989b144668830e10e921c318c912633440b1628c2dc628e91c232437cb10d51923e9c61ce5f85b8bf12631c29ce31d42dc34ce323438cbd03a9be2dc668d71a639c629561361cc508851521166987398e2fc31cd517a324354bb1462ac234508e33346d0e31566c87388710238c708d50e72ac364bd0e5324b30b31ce2f4518a91564f86b8659ce2ac6f8e306993e14e6b8a32f427c458bd1563a8d50d5394c105b8690fe7489b1ce304518e30e31ce364af0af324558698af156708324e731c1c2418b335c5f94a36c3544f8e708712a638d919a2fc6d9d614e2dc718951ce354548db0df15a36c9f1ca15220cb11b2384384438ad2acdd)
(br 110
(k 7 20 0x8718e2f43e8951662946d8a915c55836c573943ac6087b196204d903c9b217e728db1c61c66a8b718e3084c8bd1221c27688711626c5589f16636c3b4708659061ec5998e2dc3a4609ca3a8719be1862fc718cb166304394ab1da3846d98a15e30c604bf18a17e3e8c092a15e6586696e0e6738269361c62047287737c3847294a17a5496212e22c488a9102142588ad1062dc438951c21d25e85993e16e5584b98a1b27685998e36ca7)
(br 114
(k 8 20 0x384c30d521c354708bb2ac4f85f96e17a2dc6a8d914a718db0d51b62b4718d917e2cc32c8f1ae3b4a909f05692620cc315636c32c6d8bf1be3e86c8cb1b62546530412a2947198636c5b93212a3b4719923ac2ac6c8c91d62946d9621262644d8af16e2fc4f88b17a2ec758b10c13846d830992294e70cb0cb27436c5f1da37c26cbb17e2345b89f11e1924385494e2c47598a15e0fe1f42889111a2bc3a8a911e254cb1b21b2628c10c529c30cad1aa1aa4f8498cb2ece9)
(br 98
(k 7 18 0xe319a458458f619a39c6b8bb14e3b44f8a90951026f8db19c36c74829ce92cc2fce315628c768df1e419c6d8e30ad39c388bf0cd1c636c8b1da4b837c768ce658559a60a122c758e314e34c34ca910227c5b8d71b6384c70e30b337c6c8ab08111a2ac739d610630c649ae29c35c759c236c6993a1c235c264e71d221c4f8ed19629c558db16237cc1)
(br 80
(k 7 19 0x7498e384438cd14a1662c45f8e11464986389d162308384c71d431c5893e0cd3a4738409aa2fcd90931ce2b44885112e1966a9da1d23644e8bf12a32c7086a9da1c25b8d61da30c6a8e10de1ec2cce71462dc4f85b9d235cbd0df19a34c34cc71b2548274699ce37c768cd2ec32c768e90e927c3a4769a61da588c49ae538db03acdf1d2618b31762fc5184994e3643d8d50d5126568e71a636ce3)
(br 86
(k 6 15 0x1663545d9d2152758bf18635c354c7196196364c906498e73828cc91c224c4c8d538c34c498d917632c4c8d71c2768db)
(k 8 21 0x768a71ae5587b0d913a758930758ca2fc6a8af0719d64d84b8d517e3647d1ae5b8328194e33b43e8970e332423ceb1a615e708d50932fc3b4710ed35c6c9861d61866f8ed32c182718d70cb1c62a4df0e31ae758719a61ae6c86f8e31923846c9da4a8274499d63847196613a1266384e8eb27cc28570c91fc34c9919a12a2ccbd0731a61b4518e12ec254608c91667186384c8ab32c254c919a38c709620bb32c468d717e254ed39c1f45e8708d90d934c758d70fe11a6491e1da24c7588f14a12e6c87393a1ae5e83e8fe658c1069186324548d51827184f8e310a1f4bb0c119223c3d8931762746a8eb0cd2dc4c8e326c31c498a516e136698c117a36408e698d716e4f94e1261264689b13a27c194831221aa528e31c239cb30c918232c6b8d91521766985b9c20af64ced0b729c7192a748db)))))))
(br 88
(br 114
(k 8 26 0x3f9be2ac6688b0be28c2fc7098e1227185f99e11615a304a716e38c678709561221cc1cce11a216e3c8468fe37c54b7a28c1d0dd0bd18a20ca71461ce6386292e1ba4886c91a33c314ab6240e42cce71c20e717e2adbf1be3984989d17c28ca50dd14e244dc8628e637c4e86e9a217e2fb1618a37c970730be4c8cd0c719a4583f8e10be1b2488a618e5e8a21b22ac37cbf0e33343147097a2946d00f0a51c23c8e71a22542fc678cd17c850559c229c748d135439c6e8e11c6204bb08d122768738bb0c124c5e8a31d2354274bf14a4d87688518a344739921aa23c364bf1ce26c708739a21a25386a99a1b27186e97a578eb)
(br 102
(k 7 17 0x384578a71aa2cc508d91021b62b4658c523c36c538639a20fa5985198a2344d8244851b25b8c337c36c971921562f4618bb15e214688448bd1024d8c939c39c418b718625c648679461be598af37436c6e8e719e758e308912e31c6088111a344718619921c66285e9a61a24e86f942354ed)
(br 118
(k 6 16 0x6d8db8d93247d0c939c39c6f8a912e0fa698c70c71565f8f21b26e82dc7d12e4689d0a312e116558e714e2745b8dd18e4886f82f4e731c699861be30c739421b270837ca11ce2dc9b)
(br 112
(k 6 11 0x11e37c5e85d85699e2b83448b1be6a8498a52bc628dd0c115e37ce70ad1be28c598dd18a538508a315e37cb7)
(br 110
(k 7 16 0x2fc548eb18239c1dc6c8458b332c488a9192354df0df28c5e8548eb1be344568b31464f84a84a9be3544c89b0df29c738a90df1b26484c93e1863acbd2bc364758df1861be738e314a35437ca125c3ac6f8a7314678578c317e24c628cf15a264b7)
(br 106
(k 6 15 0x1ce0be1a6176738e61e4364a11521565786293e32429c9137c0f6628d33ac34c678569162cc628c91a27483ace71be34c5f8e90bd1ce27c5f98a17e3e87394e4d8b7)
(k 8 22 0x2fc488c314e2dc638294e317e6987199e1c66884e9b21a4364af1562f44d8284db0b72fc5e85784a936324428a116e31cd109b17a538b308916e36c8d0db294284204c917e34c6198a6f812e679a62546287b126116324234d308f30c4f8bf12e2145989318a63831cd32b4274d91362f42bc4e8cf15a2f44d8b317e29462982748284c70569963647f0bf1f42b48d1262bc234cf0671be5e86f90a1be528748a518e196678d314624c31c6595a1be5e86d8d3215950df14a5485f8cf1463a4568bd25c2b4529361863046f8ad1d21ec4998a0ce30c548d313221433c578df2549d3ac1167487490a19c3c8749221fc4d89909b1422344289331437caf03911626437c5312e62c20ca113e33c578850cf1924a82b88119e469d60cb3ac6193a18613a638db1c62acbd09d1be1925796e29c0be6597612a27c32c7f1be1be3a4710cb2b42f4a718a2acc10b7344e7)))))))
(br 86
(br 96
(k 8 19 0x1b9ba27c6c8bb06489f1b6768e915e1da6e89325c1f4768e11022ac6686d186344cf0ed0bf3a4718cd19e30c8705f9d22f4678cb1da3b82fce919a2f4708e315e1c2758d929434c5f8cb1b23745186519a274768e329c27c5f8d30bf2344b85f9c21fc25c9b1d66283b4d31c63145f85e92a2ac578eb39c27c5e8c511a33c708bb166344619ae1da1c61fc629ce1ce34ca50e326c6b8d10e730c39cdd0a51a635cbf0bd19e6c8b30a918634cc909736c14e748d927cc70ab1ce19e3f8d707d1062946d9862ec374c991a3ac1f46695231435ce11da38ce5)
(br 81
(k 7 19 0x136648bf12e334468d71aa374698ab1861421662f46799229c718db39c36cd10d31b21b24589b1aa2cc718db1a27686e8ed2ec204618c51522ec578e31a2354e504f95e39c6e8d5186334354c50a538c6b85e8d51b65d86c97e3b4eb0d11c63942fcc51b62cc29cd91da2ece1)
(br 114
(k 7 21 0x15ee78670922743c86d9ce3ac2647599a196418459561962ac738cd13e538718eb2dc3acc50eb2a4204468b71526e86586588d1ce4c8eb1562a4748bd30c38c7589f35c294468d70f23ac6e8c51b2688549da0eb64c4b88b16e2ac668db1b22546a866952234688b317635ce1)
(br 117
(k 7 24 0x1ce21c5d87f1861ec558a10d52244f8579d20ce4e8648bf36c30c9303898e6e86e8e71aa11a659b21b22dc6e8488d3354355931ae5486c9c60db2644f8e90c732420c9109f34c508791b21a6548e32f4156648a51c626c548d31d20ee4186b92630cc50b70a53146d87d186264418e33343244c84c8c91c6578a511e18e6e8618bb18e2a4559aa234628cd3443546e8b70dd16e578bf186708ed)
(k 8 24 0x2ace116e2fc618549961dc628d11ae19e738749921a26e826ce91a25984e9b638ccd12a27c468ed0e306d3241926d8469c63141b4b312232ce708b2ec38ca91aa34438cd70719ce2f44b9da08b2445386b0f62ec6d8a91021a44c89513e284579d20af3a4738c314e36c688ed0e732c9d31c224638c90e733c538cd1761945f8a906d15218c3084d13629c4589517a708579a21862fc6684a97631c5485d942344e90d10bf3a432c8b17a17a738cf24415e7493e3146e85089714e254284e71221324589f07b1425e84c996769a60ed0bd294790493744a8528ce14a38c4a8bd1a24589d065869122768bd1a22946a8b734c2741f45296638cc90911ba5584e8e333433c2f46a8ed25c478a51560e6539c239cd9)))))
(br 84
(br 118
(k 7 20 0x748e30fa1e46289b0c51d22ec7289134c26caf0af1b24a86a8e319e6184a8db2341e43145e9a6394468d90d91a61e4af224234649a2352654668d30b70c11aacb92e12e4486691e1d2334790d32341666f8d91bc6284d8911a65d85b8ee176324cf0cd24ca10d90c134c718c71a22dc599ba1d233c1e4a31b227c4c8b71be36c688c72fc1b6668e512a2dc678bb1b2708d7)
(br 116
(k 7 23 0x17e196254e50cb17e6184a99e12a6284289518a5384e8c536c22c4b8bf08d3346d89b1b24c86289114e4985f96e11a284e30e51b23444e8db0fa2544889713632c678c511629c7191e17e25ce108d19e334608e13740e52accb18236c718c51c22ec6e8b72942dc578eb0ee37452867986314538e30a72842ec609c25e8618af1362546286393a12a30c8d17610e2bcab0c52942ecd11ba6a8d7)
(br 117
(k 6 17 0xc31be2ec3449f08731c3448f06a93e31c4599213e354708c728433c6a8e31c24b8b71661a26d86d9ba19e294558b70cb324708dd1865f81bc3289911e5f84f9aa3145e8dd1a26c86a8dd19e488d7)
(k 8 24 0x1962cccf1ba3245e87f14e19633caf0dd2ec354870872fc1946a8b32dce113e30c62833c5b8bd18a3246e8bf1e4618950c919629c6889116e1f45983e9c22ac324a50d92fc30c8d0bf18a354950912f42acdd19c156688d91262f45995e1c233c688bf0e22dc6c8b31aa30c284618bf0ee628bd27433c6d8cb14e354598c51ba5d9be10a11a6584d94230c27c63992192478a706a9a66785d95e2dc294d90b73842ecdf0c918a2ccdd0c91c2374bd38c2ac6085110e156528658d119a6183e8b31be23c4589f19a648334c915627c650cb9924886a8d10cb30c7191a19a5b823466986538558b71a227c4d8c92bc36ce10c51b237c658558a333c32c9b0c327c33cc116e384bf0c91c25e8428df1563045b85b9a20d41687313e264538d90d11824985b95e2f4489ba728d7))))
(br 82
(br 104
(k 7 20 0xe91ce32c38c154e92dc6789d1aa1ce518dd13217e3a46a8c73ac3a4ab0eb36c708658b714e31ccd0748eb2147386194618e658951aa384e50439d619e738a10e72fc2c8c90cf1322dc691563346583f9c257834cb7146334638e71ca6c8338e535c0bf1d4459ce1ce5e8c50d931c2fcd519e10629ce51b617e0e6738e51b62bc9f0e91b226c6d8af35cc1)
(br 112
(k 6 14 0x39c7186b8659b26286294e2243a49d09b0c138c6317613639ce50d51ce6786f8a11b2394db0cd06537c37ca71ce154578dd1ca38c628d91b65e8138659be1be5d8e512a2ac6c8e31aa3a4b3)
(br 108
(k 7 19 0x748a718a1ca6b85b8d71d637c538ca1b43ad890db1863a47718e18e1225b8db38c3a44e8df32c18c5e86194e37c628d3374614508ab1ca1dc6496616e30c638c50e937c22c659c61c6728629ba1d25d8b31b64f86d8a11963ac748bb1ba38ccd0b709337c758e91ca6a86e8619ae3543a4c519a34c6f8e30e331c758718c536c314c9176468e7)
(br 96
(k 7 17 0xd70e22ec6586118e38ca70db264758518739ae3a42444e9c6196578cf19a3ac6a86b9b6618264d71c61c6638c91563f8748db1d638c658c717610a7291a1c630c4e8bb17e35c7593619e354638719ce32c3a8cd1762ac5e9a618e34c658bb1563ac6a8d713e3a4668db19e628df)
(k 8 20 0xbb1ce32c2dc32cc53a43a4d30b738c38ca30d71d226c6d8b71ce2145f842966284334c31a638ceb15e14238c698418bb1227586f8eb1a6738cf0c51d63344f9d26a833ccb1422fc5d8eb0c539c37cd70db2cc3ace902f9a6718738af1a6618ab3240c6264509c6314538b319a2ac2645986a9c6324489be39c748628b33acdd0cb0cf1ce35c5f87d13e618a31be0c332c5d87d12a468d506799637428ce71566487f0c91b6374619c60cb29c2fc6798627c318658e22543e8310fe2644e8bb3a41e4738bb1ba4d8eb3941ce26cd313a1c439cc90bb35c618cd166112658dd0cb39432c638df38c28c6f8e3142334598851ba7583aca336c30c394bb1ae3145b8db1262ac5085099a3ac738953a4bd)))))
(br 80
(br 96
(k 8 24 0xdb1263244589b0fa2746786b94e1e436cdd0732f4344cd0a734ce908708708728ccf15e2ec5387938c38cc50679c6364d515615e27c678bf18a35c659d618a31c5d89f19a2f46b8dd19e4b861cbd1c61c6698c91ba17a458d10eb2ac35cd50dd26429cbf0a7314e70e714e21c2f44d8af1b2264648699b610e324ab6c44288d0db19221c658d115e234538d965c21cc50af14e6a8558c911a29c628d510e18a658d91141ce558e91363745e8cd0e23c85599e768df)
(br 94
(k 7 17 0x2ecb70b7244458769962746b8711c61ce384c719a18e3346486497629c6e8b31a2314719461ce31cd50911460cb25c6298639c638e10ab34c6a8698e1224598738d32ec344c91c66f8669d21a21c639c689461ce3d87199627c20cd519a1466d8e91c23b4eb)
(br 98
(k 6 15 0xc31c21b65d8ab28c28cc71ba3b44f85d8cd32c6a8518d529c1b6518811aa39c388ed0f224cdf06b9d63642ecdf19227c678dd1322fc6d8a71da384b7)
(k 8 24 0xaf17633c518e70b22ac354c31ae32c698951b61d42cc749be38c2bc15e619aa254558df1ae2ec679da2dc2bc334679660af3a49d0af197204678c308a2dced0e71664a8bf1b638c1dc6f89512e28c718c71362dcbb156648598c71d22ec718991da7585b8cf1920b73245398e3341e4658c71162bc678ed1c6599ba1aa3347489f0e71465d8538e71d21e4559861d639c718991ae5f8274d71ce3b46f86644332439cbb19e5b8dd06717e2cc6f8c316e2443898e1762dcd336422c578b71da3642dcdb1d215e6986a8cd28c718758d919e598668669da3546b8e72fc2fc678d71ce649c213a17e668d91c634c678a71961aa30cc70759ce33c4d8dd19629c668e31c227cb30c71b25b8d70d313a32cdf0749be35c638b31ba33cbb0e71be34c718ed1ae6485b8bb1222cc618bf1da31c37c6a9d61d6678d319a1ae708d92bcd1))))
(br 78
(br 104
(k 7 20 0xe31b6538bb1963246c8931d619a5e85e8d91be394678a724429c5e93631c33c394c338428c639ce1ce1ce518e91da354648cb19a5f8758e719e31c709661be3ac6a8ed09238c708738bd132668d92bc3a46a8cb1da33c744398990ca3a4df0eb19a6c8669c2558d3)
(br 98
(k 7 18 0x6f99232c6d872936354394e91c6156608618db1c66686f99e16e33430cbf0d220c518ab0ab3243c8b30da304d90c31c63a4608bf14e73838cd91ce3046f8ab35c23c648831be26c6b8e70ca33439c479661aa5d8c11867586c8cd1b6176598e917a324728eb19e708d3)
(br 106
(k 7 16 0x418a70c12ac3ac608df1c635c6c92a31c38c6187114e5b84a8bd13e2ec539b60e22ac6d9661063046d8b339c698438e7166122538e51ae70859848996384458cd186196758b70b73242f4d90b738c6991211619a7689b1c6394698d91c22f4e9)
(k 8 20 0x32c5f838cb70d73a427cdb1a632c850639d23b43a8a317e5785f8ab15e32cc30bf0bf3a44d8ed16631c718c314635c5386b8bb1a6146638ed1c23ace71be608608c90c9106718e91662ac6d8438951da7584c8b71823a4d70cb0e530c6d8e915e38ce10c111237c5389b16e36c4c8b31ae3a4e71a65e85e85e9ae1862dced08133c5f8e50e131c35c769b617a29c5d8af32c16e758ed2cc0762b85b89b2bc558cb0ab2cc5f8830e104d32c9905e8ee759d234c7199a1b61326b8bd0bd3846585597e1462ac5f8a71da384658db1cf3946792214e35c748cf2341b65f8e916632c3788d1da3845e9d61be3a46592a0e935cc10b717e19a558cb11a25cc90cb0cb1ae1d4499ca17e478eb16e254c31a639cd9))))
(br 76
(br 104
(k 7 18 0x3942fcc71ae0752ac6386d37c3b4cb0df1866086097a1926d8668d73642ace907f12228c448851b6738668890ab2ec518db18a1d4e10bf15e2ac738c71c2678648af07d192518c31363045d8ed18e758758d738c3046f8c71ca10a31cb70830de668e13741ca738d71b23ac5f8c518231c394609ba1d6558328e72f4b3)
(k 8 18 0xe51ce2fc6b8df0e514e37cc30a31be3a4638f20a7214d30cf0e11a62ec478d719657833c852dc5185d9d614e314c31c6668518738dd12e12e748791da728950cd31c2ccdf0bb2bc1ba5b89b146196639a61b63a4578b31ba3b4eb2f43146986d1962cc6e95618e2f4628e90da2ac2aced0eb2cc2f4db0cb146334758e139433c3accb16e196708910ea334558e91da5d8628ed19e32cbf0bf1ca36c55986136146598eb1561122ccc71a61ba478759ce1ca6585b99e30c2f4d70ed2fcaf3241f41f4b71ae2cc35c9119e1ae5185b8e619e558598ab16e648558673341465d9c217a2fc2f44594631c2acc919a6e8748b71da3746d9d639cd90ed1921c6628931c23ac2fc708a717a6e85f8c917627ccf0e114e38cc30eb1da27c6f8d71b2578768598ae2ec4b8c51be5582acbb17a1446f8eb17e38c579ce13e32c4a84a96630c5e8e336cc1))
(br 74
(br 104
(k 7 18 0x39c658dd1c616e768289aa31434cc31b61a639c5b97a234648498db1da2dc618d528c32c5d87598237c6d86996e23c6186498e3743044897e4f8608cb1a637c768c71ba30c1bce329c2ece91c217e1be578910bd3ac648e919630c2f4538bb34c3b4659b2314ab)
(k 8 22 0x30c648dd1a63640ea538cf176738b70579ce638738ab16e6b86088b15626ce50b316e6d833cb316e394e105398618e3e8931ba234758bb1a626c7288f1c22ac6c8b73a43a4ed1be0e30b717ce518e37c2cc649b63a433cc11ae156214d30e916e33c6f8ed3ac28c598c114e3a4e1314394648649821da304eb0ab37c538738c91d633c749760e7304648cb19e384911861ca5b82fc708c329c5b8e534c33c244d31be2fc728eb0e31d2538ed0e532caf0ed1ce34c748911866c9aa1463b4698608eb1aa1a44b889374658e917626c6b8748eb1ba30c768749be34c6c95e18a64838cbb39c3b4354e70e738c2ec8f0c132c9f0ed1be15e748d703d36c4d86d85f3546595615625ce10e11be34c7496e0e31aa758769b233c3d8d708b3244887595639c6d8b72ccbd))
(br 72
(br 104
(k 7 22 0x931ce2f44d88f10e2cc308c90e93ac6385596e1ba698559b217a1f4388db10a3a4648a737c3a4598931aa3246f9ca0bf17a7387399a194648df14e2146a94616e1a66b8c71da3946e8b317e4f8438c71ba3b4608a710a354bb19e19e182768d717e32a6a88f16e0eb354e50e734c708d92bc39c698e51be36c718dd1863ac678c11aa3648d)
(k 8 19 0x6f8b71c239c7685b9c61ba39ca30dd1ce4782ecd513e30c5b93613e3ac618ab1be6586c85599636c4196633c14e7389f1561ce658599b61123a4558e31b66987397e12629c26cc7196364748d717e36c31c8d0bd34cdd0bf1ba39c6d8d71c6384e50539ca38c578dd30c678df304384718d71ba32c32cc10ed1ae32cb30af1da7485198614626c658b310e374bb0ed1663746b8e52ac39c558b71c65f82f4e30e53741946e9da2cc6b93e33cc90e51923ac708e71861ca39ccb1d22fc1366094e3741e429cb33641865389731c39c598e91b6768e30e11b62ac5f8bd16637c6a8e328c304738db1563745b97633ccd))
(br 70
(k 8 21 0x648ed1be394288648e733c6584d9b613e1467389b12629c47887344192598ed19e7586486a95e7485b8b319e3ac6a8a71d26e86089b16e33c538bf30c12e5986795e354518d13842bcd70d50659ca35469b2622c678bb1a2558728e111e38c6f8e71ae3a46a89714e6c826c32c4096610e608eb3a45d8dd18619230c6e9460ee32cd10931862dce709336c6a85b8c31ba1ba598df1ce31c970930cb2cc688bb2ac2cca70ab1d26c8e33343545985599629c394738eb09331ce90cb0cb126748e70fa3446b8c91aa31cd90669d22acbf07492638c758c91aa35cb70e91b63b44985f8fe354638eb1a233c6b98208f1566c8ed16e3445d8dd1924f8394d90d93ac708b319a33c4989f0933b46a9461aa3041a46c95628c648bb34cc5)
(br 94
(br 66
(k 7 18 0x728759d22ac16e4b98a1266b8228631261ae558c31a63145b93616e374698c31b233c6f91e32c3acd11b60df176708ab15e30c384e91823446594e1ba1da758cf1be36c658d12cc324688678dd1a23b4eb28c20c3e8e1126718728e30c13b4678c509b1d6748dd14e1165584d8c130c34c3e9a232c9f)
(br 62
(k 8 20 0x7687295e39c9b19e30c26c8706a9362bc890dd22c32c8f1b231c354608ce0de39c648831a631c3993e0fe166668731a63644796e15e16e698e518e13e7585b96630c30c599821d22dcd925c27c2ec3092e32c758731da186608658eb24c27c659a2384638f218234c3747389f1023b4eb1861d21d2498bb1a2668768d12bc2ec758c119cab0cf1d23945d8cb16e314334e10cf1cc3f8c71ae30e6d94e1ba39c628d30e71da688608d12cc5b8759c6354a3)
(k 8 21 0xc71ca0fe394a70e124c1c22bc6126c1d4ab0af0d727c6a8e534c678738d31ca36c6387094e24c6e8609ae5d8678d11361362ccb71c63a46a99a09b166578e50931aa608729ba33c3f8729961d26b85b8c53243b4c70b71362bcd325c182458751aa3345b8e31a26c8558b31a232c638e71d26f84d86b96e39c618394e729c2ec599c21962ccdd1d60a73046c8e9192344458b71761dc6a8eb1e43346189b1a237c8f07912e26c538eb24c3ac4b8df1ae36c12e3497630c478cd1365584b839cb726cc709734c18e394ed0e929c4d8d516634425ccf2bc0ca6d8739a22ec758d907929c3b49708f20c558d528c81)))
(br 68
(k 8 18 0x6787096e1a2364dd1ae11e3ace70dd176344a30a339426c5798611e2dc4d8db2fc0c66f8e710e33c6b93e1965585788f1563644f9da19a12e7284b9da27c558d72cc29c324d719a374334db0e933c2accb18e0ea35c4b86915632c648bf1d6334e509b3842ac648cb1c25984b8659ce34c6d8cd1923744d9da37cc10538e11da3747398234c324eb0a73346c8b71be6a8758d112639c7185598217e2cc4f99e0852acd51a615639ce90bf3841ca5f9860cf3ac6f8d10de1dc4f88f04b3b4558e92dc3245b8a31d639c708cd1ae6c84b89b0ed27c59996374c5)
(k 8 18 0x27c1e46493638c27ce909b3ac194718d917e26c4f8db24c24cd10971ce334bb09f30c69875874992192768d31aa33cab0eb3842fc27c5f992344668c71c2354384db0e13b4a30678ea3841c26c8d120434cd529c6585f8b30bf25c658bb1d612e578d70c90c9374558cb26c2bce30cb33c698d10cb30c38c33cbf18e194578c30fe35c698cb1a21aa30c9b29c0ea738749ae30c348ab15e3ac354b30d733c2ccdb0bb324658ed27c26c26ce90bf27c7384f9a21f46186e8d313e1ca1fce70bb1f44b83e9862cc6b94e18a678cd0cf0d13b46a8e50c31d4a30e119a3446a8c319e364af0dd13e2bc738bb09f3b43446e8cb1a633ca71c219a2cc5783c8b3314970dd18a3348b146558df204c1))))))))))))))),
(br 93
(br 94
(k 7 23 0x3641aa5799a15e6484c94e2dc679d22a4588b3196284638db1ae37433c4c8d50711561bc4b94e1d232c508411621bc4703a95e3744b8fe19e3449b152384639d60d935c708c31d616a638dd38c32cd30cb1d238c6a8c90c336c2d4b71c2374569ca10614e558479a632c748659c21ae528cf0d33543546796a14a204c90b719e254c70831a62acc307192a2b46a8a73ac33cb337c35c5b8a11be29c0fa36cb714e44879186384748e3166374e7)
(br 115
(k 8 23 0x4c9aa3a424c538d514a1d412c3b92a2ac2546593e09e27c990fa196728ed30432c698df1d633c638e31b6448608d728459837cc11d6384728c7156284768759ae1be598769b61da719621ae384658eb14236c6f8e919e488dd0729be354388971a629c4f8b31c63842cccb1b630c6e97218214e6a8d71c21fc5f8b30af1c26f87d0b132c638ed1ba5484c8cb1aa132678b118e35c718ed1ba6683e89f17e24c5c8991ca1ca6f8d31563b4718e11ba1be678db1ae334b5)
(br 111
(k 7 18 0xed14214233c748c92943a44992a1d63a4688e11a63b8698b31d23845f8ea0a12946b8931c2728728a11b633c5596a37422c728d31626a8598e50ee1d44c98f0e5224488951c6374458d320c34cb905c86f1921925f8b30c93b48b1d2172508b70e114a2b4768cf16e3a4588c3192172509ca374850e51aa344508b30cf1aa2acb91da17230c5085c95633c7492a1d2344ad04a8ad394768c92947585f8d51b635c618a11da5495e1ca374cb)
(br 101
(k 6 14 0x1a216e3246a8b91b41b58f0d51d26686b8a71ca324438b70eb354548fa1d63642dced13233c718a70ed394ad18e1a23ac698d51c217e324e527416e264e91aa28c588ed19e5a8dd)
(br 87
(k 7 18 0x1c233c648508d11c22644a9da34c6c8eb1c62742141323b497334678951b229ce91ae394384304689da3244e8e91d634c6c8e30e1394b71720813a4718b71ca364ad0e917e1d2698cf16235c20c5f8ad192728a51b214e3444089f3acd5)
(br 117
(k 6 18 0x6a8931ae27c538c719e334548b31da3741e43e8d11da2a45b8932543243c85b1262245c86a8cd1da16c99162d583b4791ba3481e4ad18e33c548cd1da3b8568d71da374a10d716e334768a11ba29c9d)
(k 8 25 0x13a1c213a6b87097e12a648b51862dc568cf394668db04c97e3244d87d1a223c4f8670b93544a86996a17e2e4e50c92dce90c31a63343849d07b14a588729a22a4ed24c718dd0d629c304638d70d106f2e44a86b91e26c30c9f0a72fc5b8ad394394cf0cf1a23546b99a1aa186728bf1c22d4304708d116a6685295a1823f8cf3a4334334c119e394688478b71a27086398616e2b4d70b538ced1ba428698b513e254638c919a354678d71862e4538db0b51322542cc2b4972943e8b918631c669d22a42e44f9c216a2b46d9c6374d904f9d2126364ed0d912a5b86c86c9da2c4538ea1b23847694a1c26b8d50e931c718dd2ac1ca6b8db1922ac6c82b4d91b60a533c399822c45a8c904b1b633cb70c939423c609a21ca6b9da1da6185a8378d93b45f8ad1a231c4a8648c73942d4a30ed274e90d71b234c61972374a1)))))))
(br 91
(br 117
(k 8 22 0x1421ba4284e8dd32c4984e87518e6a83a49d20431c5f8c91d23f8548c725434c3b9ae28c354698851ae32ca70d5182224af0dd1ae354354ad1d223413a498871462bc558ad12e6487491e10a5387498e6286b89515a12a5c86b93218e4385c895244548a71c23042746096a12a518bf0e115a4f9c608711e14c6295a3a4354a109d13e6b8498812d44c8568a11ae4285697228c2b4628ce6c8ed0e11da274284d91ba2fc4c8d31523043b4c90ed35cb30d715a3b4db0a11da35c708870db3045487097e0b61bc5596a0ce6c8e933c31c3f8d70b929c234db1322cce7)
(br 111
(k 8 22 0x718e919e1b220c5f8da9921d4318e50bf2a44a8f61d234d810d316c2e4718e91ac2d46e8ed0b9364749561b211a4d8ab1c6394738e9204314718bd12a2bc698dd07335c5f8b909528c26c8d152172374278e329cd10718bf1e45488d17225c314498ce3945a8c90b91b24e8e71d21a238c728c934c679221d238c548b930c344558dd14629c548e717a35c5c8c31da1862046889314e648e90e534c374518d71d2598b528434c768771c62cc368c70ce30c1c66990a1723a4af1521925f86e9ce588c28ab10233c648d738433c688e71b2294638a10a1314db)
(br 105
(k 7 25 0xe10e10ee2ac6389f1961c4b516615e528891421aa648439a22e4354d91860b53643449f06d31c558b919e748679b619e14a2e4e337438c5c8b31ba6b836c499c25e8638d11ae3a4224910912f42f4b318617a6d9ce1ce568e5)
(br 99
(k 7 17 0x3b46c8dd12a38420c619ce08719ce30e61a2374738e127c364688a517a3145c8d51c6384a30479322e4598e318639c708d5394132658950e21ca508c51021ac618ab1b23b4709d20e732c618ed1ca28c678d11aa384b10e713638c2bc9d17a2cc688689ba16a678ab1b23846a9921962f4578ab1c239cdb)
(br 114
(k 8 22 0x6084d96a344548970ed15a29c678c5364518e90fa38c6d8768d51a232c6d87d23426c748e31b628c3c8730f61b63446591a1f4548851bc1ec398d519e38c4b87f20c598488cb0a91f426cc11462c418ce31d21b25997e1b62d45e86598a11a6a8d90cf1aa6895e17a2cc26cd50bd3a416ce30af17a6d8bf2e418a408e31962b45484d97215a20c468b936c6886c982618214d10499661cc3d8a33046285899e1822e4a117a6e8328509021865c85e92e0b63045a9aa1865983f8ed21c36c8f3841625984c996304708c317a36ce7)
(k 8 21 0xa516a36c6a8ad1922fc679870a50792d40f24897e1326b83c897146649c60f22845f8c915228ced1261ae2fc4f8a10fa29427ce919633c26c659da3386489b0d73a45f8cb0a31967693a0c53a45e8ad19e5c8c3364578951ce1c21466b8c31663545089d14e3246c84889315e1dc438d91c23545284786a8e11f4469061c26286785a9b23844b86b2fc364db0c930c599c63446e86c857946354718cf1ba3841ac678e33241ac5193e15e284db1627684a8c902691e2bce313a2ac688ed39cc1))))))
(br 89
(br 115
(k 7 16 0x15e6988f0e62d4638568db394758d713e2e45384884884696a344639ca27c274649d63b45c8769a611a36c73cad16235ca932c394394a91ba2e45f83c98a1625684c87536c374a718e15a678568b119e5e8639421ca699be17e2b44889713a2bce9)
(br 113
(k 6 15 0xdd2c47286f9ae3145f88f10e2543144a8cf17a3b42f4dd28c608609b60bf37c628d91ca1ca6b95a17a2b4628cf1a630c5c8a727c314638ad19e35c528619ca28ce9)
(br 117
(k 7 20 0xbf0d125c4e87f11e15c2f4af09f61424c7707492e1fcdd30e17a6f83e8d10352f4428af1b637c7494e17a1963748530e2a45f90e1d2638ed0a11d2374638db2d437c688c30933a4708c91da6285f86d85317e518b118e3a49505a9d22ac6d8df19a3b4d7)
(br 111
(k 7 16 0x6b8a31d21ba1ca678d71d23b8768e50a135c548dd19e384748f619a33c6e8e92343b4708e926c18a4d8e91c2394db0db1d25f8558629722fc6b8d91d236c669860cf2a46d8ed1ae2ac578d90d92f433cd31d21a65095a10a2f4728e117e3a4b1)
(br 109
(k 5 13 0x1a6768ad0971ba61c628e93046b89504a946668a70cd2943c8264c11622b4548b90f2384e5)
(br 107
(k 5 12 0x3046587295a182688ab09d16a30c568b11562fc4c8d13a4122728cd3b43b4d3)
(k 8 24 0x3040f64e9962444c86595a2544f8c714a26c5a8bf093374588344ad1461926589b162678b917a728d315612a0972fc588c90ca34c558c30fa608bd0bf2d4528dd0c1394679c218a1826688f0f219c3149d08d18a30c708dd27c5388b0cd25c518539b233c4c86188d0d92946e89b08d3345c8bf394156468a718a1ec298469862fc708cd31c25c658628ad324508d918e19b2344b98619a678bf1c21b24c95e1b20ca658e114a1ca648488d93343346495a1c26396a7484383588734c4a82f4871926c8e504a8f62444b8e51a412e1424398232c7291a1b2394698c91ba4f8698658e119e438a512a17233ce50e51921bc438cf364364728f619628c730971ca428ca1b225c3a4b90dd34c678609ca2f4529361361a66486499e2544c8e913a1822a4dd14a394ad0d30ad364274991c23a4bf0b9152618558e115e2fc6e8c314a63830425c9b1067487d0c1102628608d21d25f86c8b91263d8c3334ed)))))))
(br 87
(br 115
(k 7 21 0x38427cd11ae29c6184786338c758c93043389913a0c738c708c519a2646b8bf19e29c31cc93a433c708e51d6344638991c64d8d30c90e919a678a91ca38cad0ad36c334678c513e5c8748eb1c22e46d8d337c304304ab136768648ed13a314678759a21363c8689523a45c85489b34cd5)
(br 117
(k 7 16 0x1a23645888d0db2543a838c9533c2e4a70b90db324658cf37c264538d313a37c568d935c29c5c8df0953a4648d90e90ee6d85c8ea384254e32f437c214ad30c768324e931c14e31c649d2254324d11961a2364ad1a66a83b84093629c4788d1d235c3a44a8810f2364d50d9102344c90c9224354c31c23b4c5)
(br 113
(k 6 21 0x678ad10632c6d89717e384c11a230c6b8d517a15a2f4588d11d26f86f8bd1ae3446d89318e5c87088d27c12e6f8d50df2d4c18591b62343f89f2ac37c2c4b91da354d30d51d22946585c9b627c61861952728d9)
(br 111
(k 7 20 0x1ca3b4698cb14a30c4a8629aa1125e85f8ed1364c8618d52a41ecb10bd3846c82044e9922a44a84789d2c41ccd515a688528cb15a2fc4a8d31b2384768d136c2fc6a8d71c22d45e8509da36c6c9561621a2728ed0ab3545e8d318a3645697208d36c688a9156364618d31c2678e9)
(br 118
(k 8 26 0xe9081334708d51ae284334d11b2156156688d31061aa3d8558e11a62845c91219a3549309b14205e448933a439463986d38db0728d51a22459d1b63a43385a9823646985a9ae1c22ac488b931c30c7483511e0285a8d918ec28364d518e34c224b51ae6144d03d94217e324d10d714a2d4ab06736c394668db1ae5cb4e1c22846d8e91ae18e334d10e11ae30c891261d2698d963c3f12e1563042745a9bf09325c6385e9ae748609a21823458f0cd14a35cdb0b512e2444989d11e5c8ae19617a688a11220d52fcab05e88d1143c8990da0f6408933a434c668930fe1d44c9b6196334d70a313226c2f4931b62ac4b9723286a8469d22a44c8b915636c6c92a11a1d2608cd1a224c558559a6324528d53141dc518c71ae3a4146608c73345f8749a61565c8e50e51a6658d91f42e460834c5b1d20b660b020e916d971961823c80dc8111420c559a21a22e4558d318c648a509518a2ac659aa3649f)
(k 7 18 0x19e106618b11360d736c619461a22143d88f3245f86b9aa1aa30c548d10c922425cdb18e23ccb3944e8ab1a614623c7286b8c314a2a4c11a618a35ccf14e19e234689961ca5c8658d32745e9c21a633417e668d319222cc512a1323846086b88f13a5a8a70a70da6a88910202d9024499a1aa384c512a6386485698627c4d8bf1263542c48f3945e8638d336c3546d8409062c45e8c91ae18e538508b134c6599e748d9))))))
(br 85
(br 117
(k 7 20 0x314314d71b6344708d509119a538df0e11c635ccf24c24cdd13e30c5f81ecd513235c5f8e11a65083746295a3a4264a70a333c5a9b206a94e748d31922443446a94636c3547f1421aa4384f95a16a3a4dd0d137c7197a17a354748d717e6386d8c51a233c668c70833046189917e738ed)
(br 111
(k 8 22 0xa92c44d8cf1ce1ce618bf06514e688db18e3c8448a71866b86c8c31622d4688b91aa718dd12625c2fc6589910630c264cf1c21625c85e9a21aa6d84c8e117e17e5c8c31962f4d90cb17a718668bd1c63649319c2fc5685897a15a688688bf2443547390633c28430c6731c14e5e8c335c668669b64583647917e17e458831b6196488d73b429c6e8c71862942f4e315a35c14e6897e18635c5f8b13b42c4e10b117e294d50e31965a93a0e32e4738dd0d73446a8ed1b6698e9)
(k 8 22 0x196738e11da192748658e91c22849d0cb2d4c711e24c14276876996384618bf1a22b4538499d215231c1acdd14e344628e907518e314bf0932d429c6593e1d2528589c20fe2fcd515a739822e429c32ce711e1864a89b15a18232cc50e7344518c91722fc2f427c6299674832ce91ce384c70d135c6d99a0cd32c618c70bd0a5314638cd13a18e658933a432c5a8c73b432c5697e39cd90dd18a2fc538d11ce3b46a8cf0d932c28cc91621b25a8374a31523547693a1b2294738b524432c5892e2046b8c317271838ccb0cb1b228432c6092224c314d70c13241f41f4cb142589da1826d8cd1aa16a304304cd14a2346d8bd1aa738ad07d14a39c5c8ad1ae3266a8cd3a4d3)))
(br 83
(br 117
(k 7 21 0x1ce1a22c4668cf1d2264c111a182234cb13a1826a8659ba13e334678e71b6618678c11aa3a46e98a09f1c44685c99e134378748f23444b89d1ce5e86786798a3541d46d88b39c36cdd0c13348f0d738c344588cb1263a46d8d737c08d186428ce2f4718d331c364658c517a1966e8e91aa31c708609c636cb50890d9374618e91be36c4a8d113a39cbf)
(br 113
(k 7 17 0x32c518729aa3043944b8499be364324c11523185f8ad0d335430ce51ba2e46885f9be438728c11be2e4990e71ba3946f91e0c9304518b93a437c5298e1ca37c6c8e735c0df294630fa3a46d96a1a62d4618e71ba37c6b99e17e364e1)
(br 116
(k 7 18 0x1fc648c70a11ce3986a87728c4b83d8a32d4498db1361422147387930c6586397e10a294498568c133c6d86794232c738738bf1126885c8b523c32cc734c6e8bd09717e35432cc91362946e8b539435c5e84a98e1dc5a8618a523435cdd12e1ba5c86e8bd26c21c7b15a39cd9)
(k 8 17 0x1866a8a90c32f45c8619b21aa5a8364b912a34c6a946708dd18e3446082e45f84992a708dd07097a6584999234c324548dd0b9354699a214a3445c8d3196384cf06c94a284488d31c26d9be0933543146e8b128c384df0cd3444d8ad1ae1921aa4998218a6c84c868946304c30870bf324488ad07b314508d118e2f44d85e96a15a354cd1ae6585e8ad1be3545889f19630cdb39427c668c90a93441a260922384304791361864e83c889122274648a919e26c7091636c3040ea32ca9334488c9116172688d713e36cd30618d134c678c519a26c5f8e11964285f8c10c530c508e10ad36c30c30cc1324e50cb1622e4508bd37ce7))))
(br 81
(br 111
(k 7 19 0xd119a194628bd1521262f48f0c937434c478dd1da2fc4e8a930c6a8728c5196374618bf1c2354b90bf38c34c618cb1aa678274c919a3742f4b118636c36c4d99e568678e119238c6d96a17a1923746a8e322c2f47b0bd1c46789b1c236c5894a0f232c618b11722d46a8e112e2fceb0610b9274708d514a36c6288319e1963b4bd05c8dd2746189b1b63846b8a536e67c6683d6647186297e638e9)
(br 97
(k 7 14 0x708709b2354698d10d11b23146a9d631c678a90399821b2528378ca196678b90e11724282e88d19e4d87088d31c759ca1b65e84d8529a217a588c11423546285e8d525463872992384e90e10f633c6d8b111e34c6e8588d117a6386399a354ed)
(br 95
(k 7 16 0x24ced1a234c4c8c90b93647584c9ba1da384e90e135c24c488e11d2324e30dd1ca0de748eb16a1a6768c10e3182708d10751521c2639964f81f4a118f304134eb0c63242849b03e9ca658d133c34c718b51ba2144d8c71ca528d5)
(k 8 18 0x16a2e4649b22b4758648d93a4688708c11a23145a9da3343846486b9621ba304ed09f344508c734c3ac628d114a21c478a916a3a4374ed1b25e8708509823b4568c517a3a4548eb394314438991ae17a3b4eb19a17a6e8c90d73a4688748eb1ae588728eb1da3749b0d31a2394a533c6a834c4f9da1da6786798a19e6c87599a3442c4dd0eb3246a84f9c22a43ac608cf15a729961ae17235cc50ad3346e8cf05c9966386b8931963b46c9820ce3743ac870ee314374759ca31cbd0dd1d214c628d11c25285489b1d634c668a51c23b468962354db0d71a63b46e86c9921ae394b10ed3ac32c6c98e19234c768991d63846a9820a9364728629d6294768d518e5e8758dd1363843b8970e1314528d50d33b4748db2d4e3))))
(br 79
(br 101
(k 7 14 0x3b43ace32b44e8910ce31c1bc4c8711a234c7696212e1ce758d718a2646886698e06d3a49d2e43342e4eb30c1d4698c10d31d24b8759161946a8358d131c7397e09d3ac7089b0e134c354ad0c73146b8ed19e3446197a0b1182738ad1c6162334d519e1d65e8738eb1c26387398a19e314639b235ca9)
(k 8 19 0x768c91622d4738d104d9d2628dd1c21da5e8e50548793946e8749b21da3948513a3843a4970ad3042a4769d61823accd30c3a4e306d19a1e4304850ce15a304588a117a698b90c13ac1d6324c13942e4508ad3641b2768e51c23aca90ed1b239c628b92d4cf0ad0713b4648e70679c239c628d31b2608609a215a3acc307d1361ec448931c225c648cd17230c589aa15a24c3d9c61a618a6086099e25c688399421427586693a38c30ce51ce7497e17e39c1bc34c83102364609d230c708758e13742c4758c32e4688e331c3a4182319b2172c38e31261ca15a608749426181ccc110a31cd10e73142d42d4d5162708ed056889186428569a231c628d91ca39c5e8dd1c6699ae0e714a458b918e3342fc1c4ad12e384768ce1c2728d30eb1a6588364e91863684b8e714a35c638b10f6264a90b92442fc254eb1ca35c688ed304db))
(br 77
(k 8 18 0x3b4708384e51523b4648bd354758e70a91626f8ad0e70dd324294e11422c42fc499ca2e42e4eb33c2fc768c517a19e5c8eb15a39c5a9d21be7186c8c11623a4668c515a1aa38c678a115a6f86f8c117a294e530c334738769d633c6f8569821625f84b9521523acd50769d65e86f94212e3ac668d11ce304619ca1522b45c98a17a2845498e097394394e908b2c45c8d91822b41dced0b12a43a4c51925a9960bf2943b4b50ed2a414a5f99e38c33c738c331c2a45a98a1ce17e354cf11219a498a918e38cb90c116a6486a97a0752f4548608b5083324749da15230819ced3643b48b097314ad0a11d22a4284cf17a588e534c152628739b206724ccd0d92f439ceb0d53941ca549961ba12e3c8e70e73ac728d519e588548d91d65f8748d534c37c6a98e1b239c668ed19e394758c72e4db)
(br 75
(k 8 21 0xa91722545e8cd1aa17a628a50a53942f4e11d217a6e8758e70bd26437cc91c23a42b4ed0e51d65086498219a132728c69923545e8449d25a8669b617261814ccd1aa2e45a8d917a36c6f8e11223ac56952658d106e8a515236c729863b45a9c615a10a6a8c109332c3b4c914a2c4758708b1172294c309d16a2c4e306f9522b437ca51d66d86d8c11aa6e8768db15a2c4e91a25f8738e308b13a748749022843a4b10e9324488718c31d237c6a982374708508e90ea1fc768e318a2e4549d61966d8d91a26385a8b91b2304738c317e1b2638508e71822e45a93a16a2e4ed0ed1ca568748ad2943845f9c612638c768c32c42fcdb1a26b85f8b11ae1d61966a8dd1821da5895a1be3acb90589da748d10e91da354870c117231ce70d13846d8568c51a26485e9863943145e8c91c631c4784597230c244dd1c23447294a10e1e4588db0c12fc688cb1c217a314588db1a2648e5284d3)
(br 95
(br 67
(k 7 20 0x768d918a344748db0f62341b6758c12a43b4748cf1aa658c908d30c7184286f9524a86c89d24c3ac748e70c336c364ed18a1825486498e508668df1d638c24c718d51ce33cd90cf1ae364a92b43b45c8df1ae374668e11aa2d4d30429d2324608a918e1a6718639b6528648eb14232c408e909134c3046999e1be6886f9c60e12d4930df2a4b1)
(k 8 20 0xd31726c85283e962364628e61c2728698c51b239c284e5244274df0d3182384658e53341a662895162394528cb2143b47086f8cb1cc2d8739b23342c4d30d32946d96a13a1d6588c31a21a26f85a9da1b6628689a61962c4768dd1ae548448c519e2e4618499a218238ce710236ca50ed19e36c548c52b4830b90fa126718951ce1da5a8db1a2394264a90c31aa3446d8e718e358648e71862a46d98a0892a4e10db35c0f25a86595234c7399e1b239c728cb16a3042b4659d6196698738d531ca10c91aa3b4354d30b538c6e8339d61be7286898e588cd22c26418c6f96230c748d10e91862e49d09d314264e70851ce35434ced1861826786796219e4a95a1be1ce6d8eb1da0f6708b10cb33c31c739a235ca90e91a23146a85892a36432ccf0e52e42e4709da1d2354468b115232cdb0db1aa264e728433c314d31ae2542c4ed1ce31c6f8b91863945a87389138c5494a3247f))
(br 97
(br 69
(k 7 17 0xa50cf3a46087497a24c438a90c11526d8748c11b63b46f8b915219c4a94212a2f4358a52741be609921ba2e4718d119e13a658e91520fe37c749821ce759620df304d707494a7286d8d11d21cc478d71aa274758729da1ce608769be568cd)
(k 8 17 0x6f972254224758d519e3344a95a12a2b4668d9234394588ad1b25e84e98236c698678c717236c7687918a344304ad17a508344ed0eb1a434c5e8d61dc4c8b11c617a6d8d72a40e71fcc113a3ac5c86095a0ee52838c8513a2e4758c73943b4728c71ae374438b134c15a6a8cb182668738ad0eb1da6a8c50ad2641ca3f99635ca90cb1c62f4568951da35c748c91b66f9061aa19e758c10c11d62c45e8fe1ba33c6b8c2172728699be14a6c85e8e51da6686b85e9ca374394ed0eb37c850ed0bd394358e710e264344d51b22943549509914a2f4db16235ca924c34c2543f98219a528588c11ce32c730991e4334bd0e731c3acb90c71aa2f43b5930c7304628d72842b4608eb1aa3344a8588d3284718c5196428284b1132334df05c9be3843b4eb14a38c6993a1d232c36cc13648f))
(br 99
(k 7 20 0x1325c8e319a384648d10831d2384b109d3140d62f4cb1b65a8659823646987587299619e748e71921066c8d128432c3547088d3a43a4c10cf20c264e51ae3246d85a92a1ce0fa3b44e9d23246a8d31c21aa688659225886589d16238c6d8e11a65e8cd22c2c4748ed1ca3346a8c918a1162746596a344708589821c25e85a9c6364324d309917a304db23c22c5c8d31323841a66090e17a6d8730e3364a505098232c588759b62546e8cd1aa35ca9)
(k 8 21 0x478569ce2f41d2569da1526a8b11ca1b6324688e71c222c588e51d615a7485e8eb0c9182748569ce3845483a4d31ca324ed1ba0cd2b4c506995a1aa6c8eb19a5c9261622d424cc918a2f45c90667824c2c4a915a679c60811a61ec708d11d63b4931721261eca50e52844e87595215a3a47589d192458499b62c4df0df1621fc6a8d118a3845c8c910636c728d912a2644e8a114a19e2d45291e6b82f4628c12845c83149d2444c8cd0e72a46d8d70b518239c668eb394284c91c61ce344548d71da588738679ca1ba6686f10e152758729a61ca768d72b435c304b1172162678911b63347186f86f96a3346997a1a239ce50b51262e45098a36418a738b516233c6b9524784e8cf1ba3246d8e71aa3643746f8d31aa33cb10e51625e85a98a1ce1ce489821a61a434cbd1920ca5c8628d71ec4686f8ed2c46a8649ca5086c8e51cf3ac0de739822f424cd71a6568678e51ae548cd22ccb)))))))))))))),
(br 94
(br 92
(k 8 20 0x509ca1ca718d91165b8738991ec588a71560db0d339c538dd162758a918a364768c717e5185b9c21ca384558e30d915e598d13541ca718e71da3ac708d114634c9d19e14611636ceb1ae274738bf1c62a42fc5b99a116729d2156344284c712a1066786c96e1562dc910e33343acc91a62fc18c738b11da3544b8bf28c1e4354a319a224488e30ca598e90b3394df0eb15e0d6648cf1d23b45f8759b6116638758c73742fc759a61a66a83384d9a61e4e70c735c3ac459ca2a4ad)
(br 116
(k 8 24 0x731161964989b17628c6a87587909b2d4508728eb32429cd71ba348758dd16e3543accf1ae1121b66088d16e08e408d50b538c678648ca1b215e648cb16a2dc6e8ad1e46bb2a13633c3acaf0b137476b521ca3ac3388b1462eca11523e86e8389a513a2ecaf0e5324176538cb12a7583244e95e348728eb2840aa609ae37829c649d63046c8579ba09b364d70b53546892e14e36c3b4dd1aa2245b8539b226c718cb1ae55822c4b8250be1a4398af33c6d8c916a1f4608e307135c5b8a90eb3648307593627c718cb1ca3b43445596e6685d8b712e1da609c211625c3987913a2d4304a313226c678cd16e738bf)
(br 108
(k 7 24 0x1f4d513230434cad18e37c6b88914e1823546f90e0eb29ccf1ba1d6628569b63441226f8db1a6304ab0dd1aa34cbb07919e664638d70d51c25d8e51a24b84f87b0ad304558891b64d86e8ab12e26c528eb1223246a8df28c35c338c11aa344538b315a25c324ed1be36c488e51a65b8bf04392a33c688bb1b626c2cc6f96e2a4cd)
(br 112
(k 7 20 0xd51be34c1625995636c42827c9514a25c4385d96e36c768d532c2cce715e13a34c668771aa39c768af34415e758cb1a66e8324df1d625c738dd1b62bca706496e34c738db26c34c768e516e37c2dc3a99629c2bcdb0eb1226a8d10df1d634cc92b4394c517e15e3ace3)
(br 118
(k 7 19 0x324398911420e524c4899619e31c990df196598658ad14215a27c3e8951ce4d84092633c639a60c134c4c8df16e548638df38c304699b612634cdd0c11b634c7195e1820a43d8a912237c5a8e312616a388489961ce6d9460a134c34cdb1ba38cab0d31562d4508cd1c639c4b8dd2c4334718a319224cd1)
(br 114
(k 7 17 0x18a0ca6593217e5485d8c51a45886598218a374c90c499618c548a717e27c5791213e3146e8bf38c758314e31b62d4758719ae39c5f89726c36c31c7199625c5d8af0fa0fa5b8c913e1c635c891ba3ac5f9261ae374528e71d6568568c11623ac718df1b62fcb3)
(br 110
(k 6 21 0x1fc244871a2314348d50318ea2448d0a31aa3b8518992b45f9d60c517e7590a04c8b27592e09934cc716a2dc6488915218e738e3)
(br 98
(k 6 16 0x33c34ca512e2c45f8e718e1061923446f8b11aa518649761a66386a94e1ce4d9d61a6558639c618e5b8324df0fa2446a8d71a6658db)
(k 8 21 0xb7146136648db0d325436cd70db34434cd50a31a231cc10c10cf34c688bb19a4586094e1761a6518b52cc5f9ce1ae588850d50bb14e6b8739662a46786985494a1c44887511a2c44a8298d721c67996142648bf08106b08935c539563245f8910c917e34c9d1aa33cd137c57816a4f9aa25c34cc709337c578db1361b65385d89b1621dc4a8a133c29c6d95613e64820ca31be1aa538698fa1063d8c103f1c430420cdf1321c4950a326ce703c94e14a122738cf14e518538bb1466f8d509f182182698df1aa4a9a22fceb0b51be13632c458c73ac528459922ec32c638a327c5586f8c735c304e70bb18237c5596e182598488b53543ac608d51522dc5d8d7112578bf38c14e324679ce09531c9b1262ec2ec649ae2ac324b30d7344658d51b62fc4f8558c70750fe738d11b62ec6f8bf3ac146688991761bc4f87912e354418d30e62a45b8891662fc678d72bcad)))))))))
(br 96
(br 114
(k 8 23 0x2ac768c91c635c7085096e32c2e4c316a2c42345095a1962a46f8b70f61dc589660fe37c334b7264234508992942044487399a604364830cd21439c428a114a20c224cd1f4284738eb1fc20cad1be538bf0c51ce344568a519215a768cf1d614a6587098e196364db0e72a4718df17e478658c70cd1c22e4b30cb1c6618618ee2fc9505b8db214508d71b21b25a8c90d91d25c8e714a3ac708bf27c1e46b8b710630c5c8bf0771526e8759c613e284e90773842a4ed0dd2cc588418bf08d264d90bf1b2186658eb2d46f9361323a430ccb1ce196558559c213e2ccb70751a25385b8ab2c430c5b91a11a1f44f8ab1ba6386599e0c72cc508cb32423c469c62fc6f9261be2e437cab19615644867932344374db19216a2ac5c98614232c6f9c61ba26c659662fc16a344933a497)
(br 116
(k 7 21 0x2ccdd0e709f156698c71662bc25cdd0af1ce6194e36c274cf0c519e4681d45d0da20431cad15e10a438dd11a2744a829caf33c234db35c35c26cd309b314364830c31162bc629ce0ee678b32c42cc6799a10a3645c8a115e3745a8cd1a27686b84998e36c768cf14e39c6699216a29c214c713a07330c639ce314e30408e712638caf0e730c30cab1a6708bf)
(br 118
(k 7 20 0xb51ba1566c8e71be1666985b8a109e2246a8990c5234559060738ea438ba11e1c43e8b71062046a8e315233ca30830832743e88d0f2294408d62143844d84d956156628dd2c432c628e11362cc5b8d517237c9f0850d32ac3e89d0d2142528508f215e5c88336c39c5188513a374528db3443744d84f9c22e4738a50971462e4cf0d32c46d8df2b42cc508e70db2bc2bcd113238c7099a16621c2ccb719a27c6c8e31be1ce698e10b533cc9)
(br 112
(k 7 16 0xde126598658e71524e8d30d737432c738ca2bc24c4e93621434c6b8df15630c598bf2c41863ac698d717e2acb11922147f0d714a1365886695a32c294c91aa2e45f99e04192a1d4e71aa33c5f9c613e2245c87d15a23c24ccf1be39cd90cf09f32c5b8448b91b233caf08d13e18c5b9462fcc5)
(k 8 23 0x274458579aa28429cb90a716e2bc588c312632cb304c88b14627cd71922cc569b62fc16a6b8cb0952c4538bf33c29c33ca51663545f9a219e2c4558cd1aa25435cd31891ae408830d5344c53ac33c5a86788529c5b8af0f235431c8704b99e21cb10b72945c8678d536c19ec18d52543245a8d50a92bc588ea1962843a98a2fce31be0539a6548d513235c5885899228c5a85489d14625ccb0a71623246a98f1fc29c6b91219a35c4b98a08f2c44a8c90ea1923689d16a192518af38c29cc18791ae334d10cb0eb35c5a853992284174d307519635cd10d128c6293e196196518ad16220c4084e9c613e6498e37c5f9ce0c538c6488d0c931c6a8cb18636c6b8cf17e27c448b915a37c739b20ea15a5986f99a32c4c8951ae28c32c6b89939c35cd517e1d62fcdb0cb15e2ac4b8b718637c738d717e314b10df324dd)))))
(br 92
(br 116
(k 7 22 0xd91a633c6d8c526c3d8699ce1ba33ca70b509f364638db2cc3e87289d0fa3744a8ee1261264d8a11ce4783e89d19e27cd708114e35c458b51520bb33c4f8db1b22ac6b8dd1d4ad0d91a636c7286994e314558dd35431c758e71563646b8569a6588728c70b72c4628db1762b4678a732418e668d93b42742844989d3945d8a938c708bf)
(br 95
(k 1 0 0x0)
(br 106
(k 7 20 0xe305b9b62c4e51da30c678dd284368508db2d45d8318b31862ac6b8db0df38c2c49719e374850df16630c6b8d1176548ad0509be334e70db03b2ec598b10f622c618ab0952dcd30e71ca0b7116729c62b4648d11661e4af0e71ca708488b31c236c39c6d8c3284678ad1a62ecd9)
(br 91
(k 6 14 0x374374d114e324214538a1166254df1b22943344c9b614a18a648dd12a758394598ad34c6f8698eb33434cdb39c324698931be344324dd15236c738af38c2bc2c4e51b67082144e89f19a2b4eb1c2374d7)
(k 8 20 0x698cf09f2bc538708c939c488ed0698e5294768691926186e8e71ca3b44f9621d63b4c70ed0cd1a6738e1204186728eb2ac214758ed14e2bc709ae568a10af18a3744e8b315231c768b50eb2ec19c769b21d629c688db18e6986d8d11ba3847689f16a2ec27ceb39ca30728a715630c4a8a90c738ca119e2047082b8408e3614418e114a0ae648688cf1861c6598e10c33247d0dd1c63245d8e11ca30c6d09d19e758c5214186598a518a34c4f8cd39c284718ab3b4294588871da3842ac618e119cd937c1766f8c30853ac4f895085142628b50ab3b41426f8c539466830cdf1a6284e30df38437ccf0ed2b42747289b17618c33cb314638c7689f18a738518eb1ca33c628ad1da6d82548515a3b44f8a135c2d428c569ce3b4728dd19a3845d8cf2bc99)))))
(br 90
(br 114
(k 7 26 0x1863446b87b1562ecbe8db1ba3acad3520cc35ca113638c3a8a51621c22cc618db16238cdf0af1ce24c548dd1b2344b70931061e43883a8ca2046c8ed1ae1326788904c892618568b72ac6d83d8cf2842dcd10b319e1ec4486b1425485987b186528eb32c26c5788d13227c618a718a38c758dd0eb16e688b13a437c23ccb0ca13a618a509f11e5986bccb33c408e31d66482a46c9963244f8991c23a4758bb1b66a8bf)
(br 87
(k 4 13 0x1aa669d235c6e8e11a21ba738cf1b638c5f8d9)
(br 51
(k 6 18 0x3443242ec67996374558678dd34433c32ce72242ecb337c334e10509be718334b33a41a26f9ae36c3346f9da1ae334598d11ce36ca50a71da384748e31562ec6d8cb12e6a8bf)
(k 8 28 0x6584a9d22b4c719218e628ab18627c7084f16e25c314731462ec30c648e91c231c224718c7344df14e0a716e508cb3542ec739ae162314738ad0df3246b8bb33c6d93a04c90e38c30ca30d11d6588c52741885d19a3a46d88503993a3a42e8db6f4549ba0cb12630c718a30cb37c5d8a119218e748e127442820c9d0fe24c2a8620cb274398bb1b2335871b625c4f89b3b45f81cc508449a238437c7699238c10e6189f0e32dc5589b16629ceb0e735c2cc638973a45d93a36c5f83e0d51c2324688ab19e24cdf18e1b2374678c738c374194639a2324cb0c918e344d71b60dd2ec6584f99a2dc6b8a30d91cc708db1c6274639d21962cc4d8e330216c398a318e36c5d9ce1563646486599e3346a8e31ba27c639da2fc79))))
(br 88
(br 95
(k 1 0 0x0)
(br 118
(k 7 25 0x369ae2544f8b7176344628790489963146c8d12ac1b431cd32041ae638f616e5086f99a23c284970c739c708638851ce25462c66b6a1a61682f8cd66423c5730a1be31cab0cd1a632831c8b204c30971564d86586598e35c6f8a916e3841a6508d7102274bb0cb30ca50c317634c5b8d7324334738c91d26a8dd0df12213e698c91522ece3)
(br 114
(k 6 12 0x1563a46b8458e91362a46486b9b2678e30931663a46c8e32dc2cc648ab1d22646b8e131c15a708a519238c738dd1365d8eb)
(k 8 23 0x2b4668b711e10a6786796610a364d51ba708c718a324508970cd1a62cc5b8c91c22ec688648648d3344850d131419a374d11aa1aa598c328412a6e85f0da1524e83c95610ebe83388711e6886e96631ccb37c32c2cc688cb18a638990cd2744d8e104798e618bb09716621c374cb11e2945389f16e31c5d8cd1aa384df0d52bce705f45296e698469b214232cdf0658a316e30cdf1526e8831ce33c1ae5198a71821c6f83e8df11a738ad15e1766b9961967186b8e7364708d514e2146985386f86b14e1fc5d9ce2bcc30ad13637cc90c31762743685393e2047199a14239c578d70da374708951c6628518810da38c478739961964a99e1ce37c6187d1322b46a8a71a63246b8c519e384c73ac1ae758971ce2b46a8c9186344628a909d03f8cf22c629ce35430cd7071324c70409ce254628871225b8338dd1ce3545b9b20ad18a638d50ad33c27c678c63445b9a6384e9))))
(br 86
(br 95
(k 1 0 0x0)
(br 112
(k 8 17 0x16620c2ccc91861b237ccf09f3ac30cab07290a5d8dd0eb1b634c3947598637434c214d91ce648678c31ba364bb1d21ae5585988519e3546e8ab3442bc698c30c33545486c8df33c364bb0d33a46e8428dd13a6886c956d489210a3644b8ed1962cc6a89f0d335c538e70bb0bb34c6c95e1d66e8ea17615e628c91aa39c658659a6458528549361a65388f0da374658c31d614e6a86d89d2ac3ace50d937ccd0af17614e2ec651363ac698dd1ae3243ac6a98a3b4b7)
(br 118
(k 7 19 0x1961a6264a50b71f433c910d326c548e91b63541ec294cf1ca19e6c86f1d21be6d86f96e354a11a22742dcdd18a0dd2844d87311228c698911a233c749ae142166548db39c284548e51be10a63848996294688db1ba354c30e714224c4285089b3644b89d1be344c9)
(br 116
(k 8 18 0x1861a2678c906f31433c499020c92844f89712a2047598e1a25386c8eb36c324758c71ae468648c31a23346e8db2cc3645995608328420c45932122408a71b613e1dceb0b33442646e93619e6b86189b1ae2cc8d0d118e29c6699216655b9e19e31463829cc311627c4b8db1566a86c8cf0d531c758d72344d8dd07509b33ccd08b1a225c6d96614e33475992c9839c559aa23c29cc31a235c36c6399e26c6e84d8d30d223ccd0c31a236cb30a713a314c912426c598d10eb30c6e8cd0db3142cc770b320c234628893248509b0cd2cc538dd102394bb)
(k 8 21 0x598db1ba3142a46399628c578668c716625429cd5099224d339c6c8d117619e1666e8a914e19a166528c336c314bb0dd1ce33c629b213a374678830ee688538368851422a4db1ba344364cf09719e4983589b1ad36c688a71a64e83b8cf09d21481324df0af08b3245589d03c98a5b8d30d30f23244189d3544c84d9b607d36c9f07124c23cc307d32c3544097619624cdd0b7254314638618793546f89f15620c27c8d3441764e89f1b6344344793341e46e89f16e39cd93ac364548830a908d3446c8c72cc234688d9156538a10678e730c5d8dd18e2846c93214e20c668ab11e3448108d1561dc73ce719e25c25c678892bc528328de14a39cc7176364cb0bb1a26b8548a11a236c6c9aa3ace5)))))
(br 84
(br 95
(k 1 0 0x0)
(br 100
(k 7 19 0x33ce11ca354294e318e14a1962a8689c235432cdb61c38c508e51a23846d8d218a3446d8729c631c5b8e11ac36c718a330c19a31d8d35a1b46187d196264154af13e23ce70df19e196729b21061161ec6794e1ac3b88f13624c598e11b6408718b71be354dd0db14a314718c71663447392e0e50c33544b94239c628e319e3846e89b1a2768d7)
(k 8 24 0x12638c448e11aa25c6987707f3a44f8669b619e13a748d314e1aa7683d9ce19e71838ccd36caf04f8a7334679a21aa6e8729b215e32c39c689ca1ca678ed1ba19636c729be08137c728d91c66696635c28c738699d22ac718e10e91ce3846989b32c3847193e1c639c709b635cc70729961ca558c714a384344708a51ba29c6d8e534c6c8df0b3196384224369d21266e8a71b237c4c99a35cb70e71b638c6c8a50e703b87f62c224ab1322bc4d8cf3944f8a132c37ced072996688c71ae34c5387394619e234768af0ed1f46b9d20731162bced0df38c4487494e2046c8cb1a235cd530c1d239c379a62345087d13e33c6d8ed1a2384294558e71426f8618ab1ce6c89d1ae374bb0a71361ba26ce90a728c13a23c4d9ca13e668e90e725c378729562845785799e34c518bb32c34c20ca118639c6e9c61b237c748e73546b86f8e91467686c8639ce3b4274df294c5)))
(br 82
(k 8 26 0x1be384688a31aa0ab3946c86c9c224c3349f0e534438c6c9ba1be678e70689da394c70d91a66a9961b2384688709aa34ca70af0d139c4b87913a2844d8a71da264658d71b61da668df1d61da6e84f8db1da25c659c21aa344738ed1ae1da658a3364b70af1c238c688cb1aa364c90b70a131c6f8519ba3ac32ce50dd1b2394578eb344144db04b33c36cd50df1963746885b9d61da3acd50d333c7199a0e509c1aceb1b26496619a3646d8dd1c639c3f8c710a23c698a30d93ac7686d8e31d66a98606a932324598c3394518b71d61aa30ce70eb334768dd05b8cb3b4738dd36427c678d91da394224d70d739c37c44966374e12ec31c176519be132738458c90b61a43c89b1ce146448a13ac29c37ccb16e3ac519b2067364708578c91423644d9d6318364a31ce618ab1da13a3ac6c8ed38c3ac508cb0a338c6387693e3446c9a6628bf)
(br 80
(k 8 20 0x28c324718e931c7386199e394758cb19a35425c538e51ce27c638d51d6628dd1da0dd32c6a86b9d61a6718639b23b432ce508f0eb354658cd314ab0688c319e36c719d63b4748c90d51d22ac6d8e31d67286989b19630c6d89f1a22ac4499a364af0ed1ce3545787398e18a31c768dd3ac20ce51a63a435c31ce71da394749a21ca6d8758911a639c6b9b25b8768d91ae1d2668b707b1c63ac749be39c3ac25ced0c338c738df3143ac39cc53946e97619208d3a4cd1a636c758e31a21d24e86789f12a25c4e8ed1763ace70cb37c3ac768cf0e93343a4c716e3243b4578ce1d631c9713e38c3a86189907b3b4d91b618e6f9aa1463a4678539b639c4b8669922ac769ba598bf)
(br 78
(k 8 21 0x37c14e648db1ce638eb0eb3a43acaf1761ce768e11a61a23a4558b71d62cce50a70b732c768db1a23244b86b9ca37c638e11c618e2ccc30e1196394748db1c6558598cb14e39c748ed1c6578d33542246783e9d21d6688db1c239c768d31ae1961da33ce91a236c6b8d32bc36cc907493234c4d8c9186384738ed19e35cbb0709aa394638cf1ae2cc698d129c32c3a4eb14e354264e719235c768759b634cb71c6668618a30a332c5787499a39430c758db1da384689661aa166658e32dc2dc7699234cdd05b99a1ba638a31be30c758a70e30e93ac5d8b71b61866e86f992384658a32146b8418991021a4748c31c627ce70669d216e3a4eb19228caf1a6628bf)
(br 98
(br 76
(k 6 14 0xab3645d8bf16e28c4d8c309f1a6384648708c316e3248d0e33342aced0a733c34cdd1be2fc8508f19a31c558b732c2fce7)
(k 8 19 0x7389f0cb2ac768cd0f23746781b4cb1d23646e8eb19e578668bb30c27cc70ab18633c5b85d0d73b46a946196394638eb1ba33c6f8d50d91961f4768dd1be5b8d125c5f828ccb1c238c3a4a70e12dc4d8478d51a61a64486a9d232c6c95e2fc9505391e28c708b715e5f42f83b8d91ce3b4699d616e28c329121c2638649ba19227c448d93543945b8d51b237c518bb18e4b8cf17e4886e8c31222ec7689b1c232c648db0ed0e138c6e8d90a3136648d113e32cb70811da3743b8ab10623c2049b19e13e6a8cb2bc3a4618e116e28c678d51a6538bf2142dc518728e914665895186364678d30c31921d230ce519a1d6708d30d533c354ed1b2578479ce1c63345b88b14634c6393e1d618e3ac688c91ce36ce91ae1aa1aa759463345b94e2fc35c5b8d5112364658698e50cd3ac5188b095354638ed19638c5f9d21b26d8d12ac8d))
(br 100
(k 8 18 0xbb14629c6a86d8cb1d23647695e11e618e31ba1021ce678e324c39c718ed1ba344970cf0e32dcc70659ca136638d314629c668eb176344678768e719a33c6b0a71da30c6e8cf176409662fc384748c30cd2dc738a31ba35c2dccb0eb19e36c4f8e71ae3b46c95e15e34c5b84d98e3ac36cd50e530c6c9662fc990ed17629c598578c31666887089b196344478a718e2cc2cccd2dc3ac698c71da334728e339c35c6a8af176334769d2374678bf24428c6e8e71aa3343a46a8bb29c768688e90c7374718ed14e06731c538bb3346a96e2fc394668729022445188513e3ac6882ece91ae368d92bc11a758ed0e731c3a4e50e525c678d52cc89)
(br 102
(k 7 21 0x1f4e91963ac688e30cb384354ed0e129c6f85386c966384c70d50bb10224c729d232c618dd0e71ba678eb0cf2ac6c8e30e51c62bca71be1ba384c7264354598d30c71d64c8449261324786c95e1aa3444d9561aa224738d11ae538598fa5b8478d713229c4d82acdb1c630c729961ca3ac698e32cc2dcbb0ab1b63a4598e11c6364af0339b238c5b8e131c8d0ab1ca0e73a44d8d91d65b8728db1be3ac6a8e71c2658e319e37437cc3176488bf)
(k 8 20 0x1a6374c719e2ec6b8b71ce2fc2cc2cce70bb3ac3ac38cbb30c6e8d70b332c6382ecd31b25786d96e1323ac6c8df22419e5786f8eb11a31c851b632cab17e6a838c6b8e711236c768d908929c639aa2cc2dce91ba33c618bf24439c678678eb14639c6b8ed1be4a8b71222fc578dd38419635c558bf354738e11d6374e50559262ec638dd1aa3b42ec5b90a364738738d91ca30caf19e1d22dc679660cb1c230cc71aa15e3946b8ed1965d86f8cb3741566b8e71962bc6a8e51465b92a2fcd1)))))))))))))),
(br 97
(br 81
(k 8 22 0x3644b8c71a63745589d15a3346585e8cb12e34c678b11d2324549be35431c6a9b63443a42f4b11963446a8db3b425c408ab1a616a6c8b71aa7084e8a117a314688d91be36c6a8dd0f25d8374d918a35c4e89b15a3445f8cb19e2bc6a8c71b634ca51930749923b46285f1ae2486499606b13ac9b7e196be8bb0c51ae4c8658810e23b48b0cf3443449709714a6d8d49c21525b9ca1b22c42d4cb1c22dc6a8770a12ec2943b98a0d1294db1da758638c91ca32c5d8dd1da1ba6d86d8ed1ba2ec7497a33c759ce192192748a511e2c4678509b63442b4e10a11ce6b86c9361d63944f8cf15a39c66996354c1)
(br 87
(br 99
(k 6 15 0x284718e917a1a2548748ad1a4344c90e51d64c89d08b1ec0d66a8e30d13943a4c90ad39c8115615a6d8718a711a27c548cf1a2608d9)
(br 86
(k 5 10 0x14e36c668d314a35429c6d89d3741aa5d9d61aa688cb)
(br 60
(k 5 12 0x5489d1221ba6d8bd1621b63b4739020ed334a71b21ce3b46c8fe14e3746c9761d63b4d1)
(br 190
(k 7 20 0x6a8cd0cd0e925c698eb1be124354a911c2a45e8d117411c1f4e712a274528bf18437c38ce70d33a4688ed5fc2844a8a51323b82ecd51a2182718991661aa6f8cd1cc38c768d127c03634dc11be3344f98a182354748c914e4684a8df1d21824f8a533c3144689d32c324688cf0f63ac718bd14a728d9)
(k 8 23 0x1321f45e8e516e194738e91ba0ca658294d131a50834d8d1823644689129c25c4687b1225984c8c11963f8468e52ec304cf08317f11c5ecd117e1622e87318a32c469b50a5156728748cb1fc6784b8912f43445e94e1923ac688c112233cb313a162264488a10a51a636c768e52546286a9a20df1da3a4488c5254cb0e3182538768e91ba36c719b51d63f8528a11325d86f8c11d23ac6a91a162344cf13a1c62542e8ed16a192728cf0c51ca33cd16342c4748912f42846887d18a254284cb1321221fc4c8d63b49f07198214a6489d1d61d6488bd0eb3445f8cf2cc2b1b2d883a4d51b629c7284a8e939c6783a4e71da2f4558d514a394539c61aa688718d11323649f0d508d3245298a1be394758cd1a22646c8a92fc3a4608bf142294b30d511a334728b732c5f)))))
(br 96
(k 7 14 0x1c63ac748d7284284b516e1ca083394e30c931c698e115a0fe2344b8ad16a748748e535c850d50d11f4478ab13a37cd90a73743ac294e51ba37c394cd15628437c758a12d4cb0cd0a73246388b11e32c7085d97f11e718718e119a37cb105d9c63945493235ce7)
(br 111
(k 7 17 0x17e0f2598ab19e13a6c8b517a36c4a8d317638c7485e87599633c6e8e91b625c668d918a3249109d0511d631c2f4b30ab5fc3ac9720c6447112a36c648dd26426460c6593a1b24a87395618a3a49717612e32c738e915a5e832cbd1d63a4b30cb0fa254749c6588558cf1aa254718e91ce2b46d87396613a394830bf1aa2cc6f19235ca9)
(br 117
(k 6 18 0x6a8c51c2344668589b627c638ed284354628cd0a5344708ed214354708b117e2acd91c61b23a47f19e13a19a598ad16233c768e332c1da3c8588d53644e976196334e7)
(k 8 24 0x4a8cb1b63444f8b31da38c6e88f19e0509aa768e31ce3399a2ec1ce668669da354628810cd2cc4f8cf1ba2a47193a22c13a6586718a2145d8bd1622944787d152284458d508112e14a6e8d50a728427cb5122314e909711e2a43e88519a2746a8c52dc6d8bf1ce6c82649706c8e72dc8116638c448a50669660de528599923646897d0bf18a4082f46493a2f82f8d9116448e332c6785f88d07f38c3e87197a14a2345b87d1762f48116633ce90d91c619c548971162ecab394085294d516e334538339b239c13e2ec3e8ce3344594210a5583a4a11b63445395a1aa5e87189910623c538cf17a2b46a8ed1c24e8768a11c236c3b8bd2d4364748749aa36c6b8d12a4c704f8bf18a7486891e1ce448749da3345e8cf18e1062fc5288f0e733c688a90ed31c6295a1853a4738e518e5b8569561b2384d50ed374d3))))))
(br 93
(br 113
(k 7 21 0xb90cb37c6b8589ca3a41ae6f97a25c548b51c217a35c738b53642f46c8a11d225c4f8ed1c21967386c8e11722d4430d91c22e45ab3215a5b8e531c364768e51422a45a9a6102254364b710a3b4658b93142445c8bf1561cc708eb15e34c9d0c509b3b47086291a29c568af1ca37cc10d313e2444186b96e10a2f4579562b4749aa3743b43549118e2fc438e71ae374db)
(br 109
(k 7 20 0x28408d16e509827683d93239c6885b8ed122588519721ce344d51521ce5e8769d216e1626f8e91aa3b45495a11a2bc5c8469ce18a4b8509a63447694e1b23545c86c95233c354b111a3446297e14220c3b87d14e2fc628d11da6b8518a914a10a508338810d5294990d31a23b4970628f248820479274174508cd10a3946792617e3345495a598dd)
(br 117
(k 8 23 0x790cf11a28c5f97b14c1e4628de0d53146106291a3f83a4a90ce1fc7d07917e6885c9be0cb1e4629c20f231c6b8df1c2374668e91a25981e82fc531e437cad0861626b83c86f20439c5f0bf1ae39cd90d63349b0bf1ce35c5c8c71c237c6693207d28c3f8ad0ad3143d8e91a20ea6f83c8c51ba2f47382498e4d8638cd1ae37c739321ba39c6f8c70fe35c66966d5824cc514227c3146f8de13e388830d53441963c9c21ce384688dd19e37c8d03c8a618e5685e8a5364358639024d8558c71be39c668d71724c8620ad3144f8e71aa1fc678df19a374b70d50d5314688990911a25c8dd0993a44384c96e364af0d513633c5f86f0fa1aa264a918a3846e93a18a1aad89950e20f22bc628dd26c2287f0892dc708bf0cd1ae31c991a24b8ed)
(br 111
(k 7 20 0x2b46b8bf09532c588e51321ae548658cf2d422c3a85f122614224490ca1122a4488850cabe8728af1b43d8558e133c3844c86d15cd10e71ae2fc488b11a66a8698d5314152708af1ce1ce6989f0ee1ce6585288b13e254cf166314b90b13b46e85a8b91c2638e9)
(br 92
(k 6 19 0x384bf18a27c4e9ca33c658d314e3644887b0a717e3946385093e18e5a8e13a457835cc11fc6e86084f9aa3946988d17e33c6e9ce0d5394468a11662446589f1ce1ecb1)
(br 89
(k 6 13 0x518cb1a2384698ad1821c26284a8e1132284738cf3b46e86099a35417e668d114e19a264b50cd284528e11ce374e9)
(br 81
(k 6 12 0xcf18a1da688bd1b214a748b50c719e7386285f8ea17c5b8659ce3a4689c218239c508b11a232c678d73346a8dd)
(br 84
(k 5 10 0xd90e7354678bf18a34413a638d91a22f4678d53a46e8d7)
(br 76
(k 6 14 0x314c10e535c394d115631c568cd0cd364394d517e1ca3846b89b1aa2f45f9ce17e1cc2d4c714a3846b89d1ce1c239c6b956768334cb17e25c528e71ca15a6a89b1c2344e9)
(br 57
(k 6 13 0x1621e4609ce284688dd0c1196374568cf1ae768728499827087683e9823846e8d51a22c4729a619a12a698e71821825085e9c21ca304a516a19a2d47098e374e906b90a32c72824ce1304394d10671822b4e91ba448c5)
(k 8 20 0x31ce719e294668ad0e518232ce10e53446e835c6796e3546e8728dd1c26586e8e1244384728dd2243147089d15a33439c669da354c107695633c6e9a209b3b4354e713a204438b517e33c3b45589d19e3845f9ca2f46e8c71e4830cd0cb3946a8cf182374354659ce19e31c910b70dd304659c21822c4658a518e2846b8729a237456912498768628cd3046788917a344708b710e374728608d739c16252850982374cb0e5354d30b51a625c638bf156344668cf10e35c6284f8cf0cf2b4559c21da3d8bd1aa374739b219a16e33481136374738bf86914e5786e8a519e3a82b4a512e334538dd1421ba5b8d13b424c678cb10e39c528ee1ba30432c8111624c689c219e3344e8dd2f42b44d8dd1a26a8638e519a3846e8d12fce9)))))))))))
(br 95
(br 111
(k 8 23 0x6c8568a3172294648a9144598d30e318a2a45c8a316634c2e4c9136388568e518a3b46a8a91363246c8b52c47484b8951121fc498448b71727285a8ad2cc2e4a938422c698e11aa20c4986a9123244d86498e3a4d10b10a5324438d11c23a4384b31526d8588e513224c568b71b63b43e8d91ce12a2f43c8db146708a50db17a5486c8db2bc6b8cd0a70a72c43a8d918e6885e8e713259876857972364e32ac2f44e88d10e26c5a8ed19236c2543a8b52c4528708d124c7399615a2ac3885690a1ac478db0ee1f4688ca8c91a228caf1d20ed224b70671fc1e4e70b132ceb)
(br 117
(k 7 17 0xe31522d4698b113a36c7695a39c708cf13619e3644486895635c2f4cd08139c6e8c91c23b4a308715a27c698e11da1da5a8768de26c6e85199e39ccb0db19635c738e119e3b4274678ed334528448d91c65a83c8a11ec3646b8db2a4698dd2dc1ae548991463744f8569a6152688b70b7334e9)
(br 105
(k 7 15 0xed1c60812944b8b90f67485c8ad13e28c5e9961966885e8d11ca29c6a8971c62cce10a917a254db0cd1c23445e8b91b23946d8e318a5085286d1da3845e8e508b1ca6a8729721d2548d916a1ca3a45e8d933c32ce30e91da29c718b71ae2f4598d125cb1)
(br 90
(k 6 13 0x1b2518cf1a22cc2b4e114a2c439cb70d916e384529c60ed1c6668c71362c46b8e7264364224e518e3445e8cd1ba658db)
(k 8 26 0x2b4b30ed2645089513e2dc688a717a3246a83246a8e620447893384354cb07b33c6b8748cb3745599a1bc71819a6888515232c508e30d11c62846d17a14e6d95e27c35c344659da39c7083a9b61ce3b4658e12142f4709c6338970e90d5204548b91921526d89b1564e98e19a39c6d8e104495a718718e71da658668e71c64e8a916e33c8b16206738c4e8c51aa18a648ab19a33c6b8dd1a22e45189b0971121964e8810a31965c85389d10a3346b1a21aa5086e956192214b1039942214284891724d9da36c739b20712e426cd90b72ac448d50ab324718374668e21ece90b71aa1366c8e71921925585b9c64086c86a9923a47388d06f26c1eced18a17239c348bd18a5b8be95238ca10679aa1aa558b71d22ccb10d50a7324748c719a364cb0b910a2c45e8a311a2a44a8c919a2dc628b3384e5)))))
(br 91
(br 113
(k 7 18 0x14a3141be418d32e4708eb1ba43826c5d1d64f86f86f982106678cb2542446096a13a2bc5c86f906374708e716a5685c8c50652ac5a8dd1d67286f8e51c2364658cf18a39cb10a50c72e4738e136c3845c8cb17a33ce90548d52744a8e708f2d421c6599e0e67686c8d31da254558a713e2a45c8fa18e5e8dd3242147585c9a637cd7)
(br 115
(k 6 17 0xb924c254d31d227434ccb1d614e37c9b156204518568eb1be5982d4568a11ae28cd31d2324bd0e1166132658bd14e728658509ca2c46a9b60dd304ed020489324224bd1b632e658c11da384c7)
(br 88
(k 6 13 0x394668cf1aa1263342e48513e1ca508ad3846c8709be17264835cb918a33c649d21a66586c8e9142384284a519635ced)
(br 79
(k 7 16 0x6f8bd15e182728a919a3246a8b90e5132294698df364364d70e50b53844d9ba1ba658708a5166354658d91ba7682f8669ba25c364891a635c638729661b22f46994a384e905c9921aa5986e8ea3a4374a916a12a708d91ae3b4eb)
(br 61
(k 7 19 0x628c91b6354508428a90db2f4538c51427086286c9aa2cc4a8dd39428436867922314518b31c21c25e8d71160d928428c892143249d14a2b44a8db3b40ee628e112a31c6d8cf1b2324769d61b20ce728e11b63b4384759122cccb)
(br 106
(k 7 16 0xc53ac6e87512e3b43246b0e10a913a31c629d63b45c95a1d61d63a9821a6192364ed20c33c758ed3343b46688109b15a1fc629b22e46e8a91a631c5e8629c23c826cab0a1384578b90a9364759ca1c26b86c86c9723b4db)
(br 52
(k 7 15 0x659ca37c33c528bd3a423cd90e13b420c5598a1962acc90e11ca364528cb0df0e47497216a34c728ed1be6e833ce91822845c86d8991c232ce514a29c3a4d90dd0c929cdf1943a4528b517237c708ab0e91be3b4dd0cd1d23b46f99e3b8768629b234c5c82f4669a67085c8c5166358ab0ed1a6658559be4486d85984a9a6708d90df3b4ad0ed1d23246e8b30c13845e8708e9314304cf08512e6d8628d937c9b)
(br 86
(k 5 12 0x1ba36c37c19ccd1a62d4e10c518e34c4c8db1ba2a4478e13ac2f4598cf35c37ced)
(br 77
(k 8 20 0x1963147297f0e91ca374811822cc254ed1ae294394749321ca708628a536c31c708d72f433428ce11d2cb8314419ca3ac538dd2e436c6e8891da18e6486d93a2cc2246499e29d8505e8cb19e36ce51ae1ca3a4678ed1b6668498c51da7585e87699a3045c8d73643b4df0e51d63746b8df2cc194558cd1722f4e10eb1be3641cced0df33c6e992108708d71b22446686b946112284e90cf18e2f47117219a35c3892a1422e4db0db17a4e86e8d712a528708d91d23ac658b918e374c90e119235c528db19e2f4b315c3846087098a2243846d99e37c3b4d90ed32c394dd0cf35c33c6e89d3a433c3b4c10ed3645c8c732433c628dd1ae32c4c8db1723a5a90324ed364334e918e374304e161445)
(k 8 19 0x1ae17a598b91b23a42e4eb0b332c3846e8cd1ae33c6c9161ae5186f94e1d23845e86b99a33c6e90618e3344e8d924c172498b310a32c6c8cf3243346e8d71423b46786e9021da37cc10eb2ac2e44c99617a33ce10b519a2143a47693a1ba3a8d71ac1ae548a7254254308e11be3b4539b61d635c5e8a114e17231ce90db3846e84e99e1b2244ed11435c274cf18e0d65286c9da1da6e87692a1d25e8769821da2f4e10eb18e2745e85e9c224c35cd90c71b2768758c1254570cb1b62446c89d29d9707f19a244658af1061d66c86593a628ee1a6384608b90cf3ac294df0a1156384609da1961a62f4e90cb3ac34c32ceb19a33cd90cb1822ac519da198698639d63342f4659b21c26f86f8e919a294709da19e32c5e8df1d2598ae0d320c648649463a424ccd37489))))))))))
(br 89
(br 115
(k 8 26 0xe528c5a8dd18a3245c8951620be1024e8ed32c34cd51c2d4817cd32b42bc758b51b63b4324cb106354324658ed1aa4c8729ba2543acc50d32b432c9d0ab1ca3ac6b9521b6344658dd18a324568699aa198324cb0b518e408d10a3264548c511e3d8124eb1ca588394b51a63ac6388512a2a45789713623c568bec981e43985b1ae204769963ac698c712e2bc4a8a90d32b57d0699922b41ecd51ba35c2a4c71963444d8e118a2ac588ea09d31c758568bd34c4c89f1aa508569c613a2bce90550d62fe4b8a310629c728e11ba2d4558b917a33c698628b117a34cad18e3a4df)
(br 117
(k 7 19 0x7091a34411a6289517a1f42bc6a9a21d26e8689b6d48ed0ed2241fc448931a24f8708d31964e8df8a51aa2f46f9620d53444a8d71ba17a344db0df0cc638648d11aa6284a8c51b65884f8df0df32c890d517a2444b8609ae31c548df1fc76b261c215e648bd18e1d22549d1b617a688b11da1626bafa09f3545a8e10d52f4578689ba36c4e8ed2840de2747f09f26c19cb509325c234dd18a13e688ed334304e3)
(br 111
(k 6 15 0x18a3345e8e10ab19e384538dd1c66985e9320ee19a4d8d50e66d87195e12233c6d8529c22bccb0678e3244418e50ce27cb90cd1722944b86a9561c6c58e111a26cb10991966b8e9)
(k 8 29 0xd5334488cf1322e4688578670cf2b4518c51b632c334d51a215e5a8334af1da34462887324344970d519e36c9d09f1da3246d8cf244528b913229ce907913a25c388ab14228c6d8991723444d8731da6e8d71622a4708e308d18a36c314548a73344f8539a22c4478e113216a718ab0e132c6a8508d50ad25c2a8648dd1d44f84f8d52bc20cc50c91c61b66a90a384518cb3b429c588db1326b98215a374678e30e1354578d71b615a244648c114e21c304448ad284578628c132ced34c33c2d45f1462ac3e8a91323b45c8db1ae10a608578c916a35c768ab1b63059309315e1f4518a91ae192608ed1b61ae5cafa10a3a4cd17a17a36c6084a992294304d70bd3341f4ab08d3b4cb0c138c709ca0c138c4b8c51ba18212e234b914a196568cd3b46a8609921aa1822b4af1da3342bcb50ad0ad21c990c91ca33c7197219a629d2384c7))))
(br 87
(br 115
(k 7 15 0x6d860962344518688db18a3a45894e1a24c8588c53061645c86f93220c638d60c11d2538b91a2374c90629d63a45c85c9a62acd50c111e20c498609322e4648951a636ced09315628c538e91da34c6d9ae19228c6d8b90c519231ceb04099a264e908f3449b0cf18234ce3)
(br 113
(k 6 19 0xd53941f88f0ce2b4374df1d62ac5a8d31b61d62a46e99e0df34cb10df172172568ed14e3746a8e532c748d90d51be33c19e469b616a748d93043943acad1d23b46d8728e91a64f86797a364c7)
(br 117
(k 7 18 0x17a2c42f4ad172132294499ba1263a45c8c931c27c2c47f35c61423c5291a2b44b8b11be19231c9b36c2745c84e99621c698df14a2f4cf09b1ae1dc418e904591a28cc90b124c2543b97219e294c731410a1ac4997a2ac6788313637c628a509b23c508499aa15a354993446c8ed)
(k 8 20 0x4d9ae688628cf19235433c6a9a2518508d71a233c4c8db32ce50c71926e8d304f8cf3245e8d51ba14e5489915a13a33c478851362c4378d3156254659b61623545a8c91a62b4d10d309f116394264a73444e8c50ab374678648b512a658a92e4df1823642f426c4084a9ae2f4588cb19229ccf06799a4e84e96a364478408cd1ca364970b11b26d85483f89d2845683899a32c234569ae12627c6d89d2d4c70d51626283d8db1962c44b8cf34ce90ab06b8a73a4614cb10e28cc18b966c6d8c50398f628c498db1a43a4658b91ae142628728d714c314830b91025385592a4686086c92a3a42947d27c37c748409a61a65585c9b61b6668648c12846c8ee18e3a46c8d31266e8658509d227c628b91ba29c498d9354284294639562e46b8c91b2688608cd19637c6c83e8b90933a46e8a73242ac508c9344334db26ced))))
(br 85
(br 115
(k 7 18 0xc51c2374568d115237c6785698e1322a4658c118e668348a91c2728548cf0a91fc4287098e1c232ce51b61b66f9061da2c44c8e519e1ac6d87f1525a8568cd07d13231c5498236c6a8bd1c233ca307f19e314638db3ac2c4394cb1c236c20cd10cd11a638639be3b46b8eb0cb354679260e513e658d70c13b4204768952f46d8659aa698e3)
(k 8 19 0x12e5e8cd18e1126b9d61c26795a2a43ac0ce6e97a31c728a51621b63745c9da3843ac768e519a31c648e116a6b9461721ca6e8428d3142364ed1a21ba3343b49b192758759c26084e8b114e36c628ed13e1d6384668ad31c990671162746b89715234c2b4eb1ca718394b918e35c628ad1a22f470826ce538c31c729da19a759aa18e17215a709b236c364b11ae2d435c689260a718e6c8d71c6668589a61a21a219c790833b4c884b1d62a4718589aa1126b8718c71ae5a97a6f8708d909d1ba22426cd117a0953644999a112638e11720ea528d737c224d30c119e1e44e8d305737c1e46993e1a637cd70d731c509da0b53046f8671ba324304e10db2448f0b90753b4538d30db31c6e8d51c23247f0d338c26c1bca1081334448d70a1294314c91460926c8e3394cb))
(br 83
(k 8 22 0x34c608ad1721ec4d87698a344528519c23546e85c8c51a225c2d4c11aa374304ed192748458a92f432470869864982498bd0d9334304568dd1b65a8d133c374e50629a6334728749821823a433cb9162324628bd19a6c8db35c1d2394768ad3046e8e11ae1823a46a8d73241aa6997233ce30528c93647186c9623441625c8cf1aa1266897a1266d8d31d26f8698699aa2b4588bd18a3943846d9be3a42043b4c91ae2544f8698dd24c458c5093102688499aa13e2b4e90931da718b11be609ce18a34c4a8ad17a3344f8b11a236c324294b537c678729aa3743044589d1a63946f9ce17a14a6c8df146708728d918a748698df1ca7199619235c568bd1a23746d8a919e2e436c5e8cb37c374d91a614215a6b8db1ca324e30dd182364304d319a35c688e33b427c498ed19e3244c8e51aa2b4629d2384c7)
(br 81
(k 8 20 0xc904d9d623c4a8a91ba5e84d962136608ad0c13b424cc507297217a768cd1ce34439cad18a1d22f4a90e5294c71aa384394708ad0d93ac668629da2d47387399e3a46a86298e0dd364628a11ce608314eb1c2649ae0d13ac5c8c918a33c528759ba11a7485c8e92c4708629ae16a2c4628c13b4728d534c1b2768cd1ba1d6374cf0ed0d327c668d71a237467849962284c10609da628708dd31c3844f8c519a33c33ce71ba13e6395a354354a50d71d639ce50439d63344e8d111e31c3accf1ca3b46a97a6586585c9da19a4d8e519e1726283f8ed38419a47952172528698dd11e09d26ce503f9ba2b434afa1a6678cb19a3b4bd0cd1ce34c7098e19e3ac708ed19a588314c11da6b8d536c19226cc516236c768d51ae3846e8e70ad3342c4668bd19e65822cc917a2fa4b8d11ba3846a8e72e432c708b11a235c6d96a1a22b4628b50b118a3b4b93ac22c6b89d19239c7098e3a4df)
(br 79
(k 8 23 0x12e24c3f8b11aa708c909d16234c4b8699ba364688b93ac32ced0b9304304b50eb1aa3744c86b10e25c648b51da668658bd3a41d2698e10dd3b46698a196196758c51c225c5e84996a7386e8c118a548658c51aa2f45c8a938c728568718b91ba5e8e51aa3642a4d10c53a46085e9ce17a5a8568c116a3544b8d9294304c91c2638628699921ba568b51a216a708e30d11ce364719621c63ac63852992658638629923ac3b8a90e6354374d916a39cb91d26f8748c90931b25c8458d12d42e4eb04d9723a4cb0c1196314e11c61a63846589b16a3347195a1363ac658d116a5e8748eb1c239c4d8c919a2a4628b51a25899e18e19e344738e13042945e9ca3246f8609d608b37c2e4c131439c304e10da25c718931d63b4b10eb182314718c711a23cd30c71d638c768cf1c23146f8992b439c7487f07615c758699a22e4768cf0cf2b46f8c917a1c2344c72d4d7)
(br 99
(k 8 20 0xad1b6214698e71ae2843a4d51c216a284bd0a117a648cf0c917a36c628cb1425285e8cb1ce374324db1c234c6793a3343647386694233c5e8d71b62943b4738d90cf3a46b8cd1b6568358e11c6628528c91c2314b91a24b86086493a36c6b85097a37c698d10b91973a46d8d31a25a86d98a0e3304344cb18a34c758db294182418e91ae548748748ed38c758dd19e14233ca51ae0ce1724597a568e121c3043d8d11c23545e87299e334738529b61b61f4e90c11ce3a4284d51a235ca90d714a2644e8468892e46698a14211a738bd1b21da528759b65691e1722746d8e31d634c6c8d70e30c13a4648c528433c658df1da3ac6d8d32946a8628c134421ce70c117237c6a8e91ae36c628e71a24b8748d519235ca924c1aa608870e72f4678c50c929421cb90bd18a2e4e519a1962e4db0b517a3b46d8dd35c142204489c636c19c690dd3644e86c98214a688cf0ed2e4ad0d71822d4759523849b)
(br 101
(k 8 15 0x6a85c9d6182768bd1223343ace709d14a728394ed1ba35c4a8db17a334b508718a6f8338d710e304738e50a12946c839ced0e7394324cf19a364b50a117a37c5c92a14a284c505f0ea38c314678d7304508d90a1334b123c17a4e8b10ed34c38ccd1ca31439c254b11ca608668629ce35c6d8ed19e568df0910e337ca50699da136254749ca3445f4df0ad33c394a10cf1d4668db2d4930d50d92e43b4b50e339c374d30d32845e8568bd1822e4769d614a33c758d71923546c8c539411a5c8951ba38c7389b37c3ac478cf1823b44c8769b234c5e8c50c512a6f9623348b)
(k 8 17 0xb1192384758ed1a21aa14a608ad1d63146f8264ad334304528eb2d49b0bd1b2324688c50ad3349307685699a374728d91aa18a2e4c91ae1d63946b8ed19a5e82a4c51a24b9363043f9b605c9ae4b9c619a38c3a4ed1723146a84a9ce19a3545e9521c65882e45e95a334629ae1c26f8e50df0d5314648d10d52f4374a10a51b6768d70a11c2364388c118a344ad1ca0db2144a8ad1ae1ae24cb91d21a46c8a10d72f4689624b9a61ae294304ad17a172358529b61521825c9c21d219a6086693a19a4281dc438d73a4eb04995a2f4758b9162278569be1d6314e526c37c5696a15a2a45e8f60e31ca748499be3046687b16a4585c8608699c22e4548d92b4304c91ba2f42e4568cd192374628e337c2b4b10bd0bd26c738d31da38ce91a24b8324a51a235c6e8649c23ac7386b8eb15a62874816ca934c758c11ae1a6569720e32b46b88b1be3acb504188b152428bd1b22d4b123ccf))))))))))))),
(br 100
(br 90
(k 7 20 0x5b8e31a21dc728b91660e317c548e51f4628314d91b6384a70b739c384738e51b63a46887392a16e3b97a13a638708eb1b63a46395a0672dccd07b19624c7484295a3141b6be94e18e36c9b37c38c748638e31ca274709261c63547590a16e658c50c337c24c588c50c5674e723c314758cd1a63946f8739721d66a8db27c2f4658e5166364528db18a39ccf0e30ad34c6f8749760d22b4cf17211638c6093639ced)
(br 102
(k 7 22 0x598d30ee4a8a90b32ec528338bf2842ec9d18e13a618708b71a61f42dc8112230cab0c11a6274719460b73ac768bb1c636c528a11a62ac3b4c10bf2a434cad0ab142618509be4f83048514631c214d51ce3a45285597a2a46d8e11c61ce2ccdd0b735c2dcad0ed1d2384699421765f8548bd37c8f0e11d62e4748ed0c71be3a47907939c728e324c3a43b86796e3ac618db13e2fc6c8339be0b7304ed07939c39c7098e38c9b)
(br 108
(k 7 18 0x17a126428509ae30c6287094e1964a88d0518c335ca50b71d66a87098e14229424cc50a130c448bd16e6f8658539be6787087099e19e6f82a4b738c5985e94a1c66a85b9d610e37cc72b42cc438cf1963142ccc317a728e70c318e35c738cf0cb15a5f8729566e8678ad0ad1aa598e71be16614e458b12dc214398e10f239c9308b166204588ab2fc2dcbb03c96e1bc4a8a710e39c3b88b26ced)
(br 114
(k 8 20 0x224ab12a2c45c8bd1d63044c82acc11c631c758d527c132498e637c31c688cb1c237ca10b31861ec5f8639aa32c6f86729c2c424cdf1da384284a713e0de5585098a5d85386f1a237c738690991be5c8ab0ab3147586f9861be6e9461321863444094617a24cdf03888128c9f0df29c344748bf2842cc348c339c28c5089932c32c951d64586a8e91ba3b4478469c62fc29cdf1ce18a304618df32c678eb24430c5c8bf1761d2558b103d1866886892a384768eb27433c3586910230c558b10cf3041244591e354758478dd38ca9)
(br 99
(k 7 19 0x499d24a8df1ae16e37c9d093354608ad0b913a35c6189b0d7344488b10673ac46895156132748609aa3848507193a25423ce90692b43a4d50a71bc354a50e333c5f8ab1a234c7094210a1a4709ba0dd28c3ac6093e09a374a90c12945886d17e33ce7)
(br 96
(k 8 29 0x2242f4768dd35e3027387d0d238429c430e734c2545e9d61242f4738ed1e467b4a1a616e758aa0bd2246d8ed63438c539162ac5d8354a11962dc124538e75ecde8738bd31a758658f20d239c558d514a518758a31ae2a8508bd2ed9f07694239c6b8cf2441f44885e8ed16633c6984f8e6c08538569c6518769d613e11639ced00d2cc5e8a363433c718ed154558699b619e2f4bb13c21c538ad17a3b4678508cb1ccc68438cf09e488db176c386795210e19e748d71a63ac618e11b627c658dd2743b4539790f61ce438ab1d236c5885f0b135c32ccf11a1ae29c7693a19e29cad0cb19e2345d92a3746a8c31b43b45b8589ae36c2dc6997a2ec3b46d9ba1c639c769aa428df)
(k 8 20 0x254254e314a2e428cd109f314588ad17a35c7085699e36c214399da698bb1122741726584e97e33c5b8db10226c27c678b91b62fc6b94a09f214348ed0da1dc528bd2ec36c688930b932c4d8c309d2dca10cf13a2945c8368bb2f46a8488bb2fca70c31b626c528d310233c6e95a1261dc5b8bd1a223c6e8d50d12243a86a94e2044d8bb28c2b41a46b1861b44088f1221866a8d714a374a91d26f82c49f19639c6f8bf16e2f434cdb0a316e37c750bf34439c4f8b717e4584f87919622c7388d224314738b11c636c5b848966498548bd1c23a4588e31a22946d8d30d335c6293a13e2dc5e9763b4eb)))))))
(br 98
(br 118
(k 7 19 0x19a28c1964b8659c63343f8ab1a236c214739761965183f8668ae2ec688a12bc39ca71ba33cc117a14a32c7489911209f28ce314e0da10a3f8e314e2ecc115e13e2c44684bb2622c9119e37433c5297a18232c578bd15a599a61a62244c8a30cd2e4244b31d26f8558a317233ce5)
(br 116
(k 7 17 0x1862cc498910c31ba244498a31d636c698cd1fc6a8698ab09d182598c317a3947193e1827385f4850ab07924ccd1b634cbf0e317e39c5487196a1522d49315617e588489aa3ac7098e1c62d45f8e516630c334639963ac6d91e0d924c418bd1c217a384dd0e132c23c758c12c46a85f8e518e2f4548cb1d61e46a8d9204af)
(br 114
(k 6 16 0x15a408c31b21b27087517a26c5c8e30c317238c759461761ce418a311a26c5c8e11b238cc10bd18e3845d8738d638c3888f0e129c39ccf1ba4c8bf09905f2f45f9be1b613a2a45398628c33ca108d2bc668e30a12f4cb)
(br 112
(k 6 16 0x1966c8db1621e45a8bb15a35430c6a9d619633ccd0e31b23546590a15a1f4678dd2641ec568b91621b25784b8af20c5a831966608bf0528cb3049f)
(k 8 28 0x638a511e13a548c10f2264538d717e2bc5d85c9aa1724d8609a22cce70e733c618d31b236c186598b90e223c1ac6699633c39c4c93e102264db1a21265f8d70871763645f8d11a636cd50971423646a8e719633c598d3294df0af1ce1d42b42e88730c29c408d11121bc529760a6354a319a14a364739ae1865c87390615a37c9309b11e29c4199e7581fca317631c35cad0a324c294568b52fc32ce70d32ac32c608eb23c2946b9aa1aa3046599e30c22c698a313a2cc5d8b927ce30d319e35c388bf1321a62b4608b938c658354eb2bc688db0c719a2a4758659262e4688db1c62cc6188d132739620c315236434cd11726f8688439be29c588509aa2b44e8833ac3ace30d526c2a45d91e1ae6589f1b65e83586599a1be488791ae36c468b10df1aa758830eb2f42c4e317e2acdd)))))
(br 96
(br 116
(k 7 19 0x344d70811ae6786e9661a43a8db156142364a50a10812ec6e89b1660fa5586d8b52bc284cf0b931c689da1b235c768db14a4186b9ce0d915ec984b8d71ca65d8f0856a41f45e485136be82f93a1ca0e86c86615e438a50ea106738b32c43b44a84b8953743586788126c3b4cd1ce15e26c689ae1ae4f86c8cd20c7297a18e18e738bb16626c568bd19e7185788d0ea2745885297a2d43b8c315239c718951a62cce1)
(br 114
(k 7 19 0x19626c5486588d0cb2b43e9861a4758dd19a3845d89f1562e430c538709361c25d8db0c32ac334b90ed2cc758619c637435c618ab2a46590a16a2dc4f8479322c4558e139c38c244ab0991da5c8d70db334738eb28430c36cd71422d4738598ad384718eb0b33341665b89f26cbd0618b51bc2c48d1da10e678ad0db2ac708b91ba39cd9)
(br 112
(k 7 16 0x17a4d8831961d433c7699a39c20ce309b1123b43e8e72ec6e86f97213a2946e8e71862e44f9ae1ae2dc6e8e716a3b4719621ce34c34cb11d637c6785299612e34c679c61366c85b9724a8374951623647197f1223b45d9660ee25c32ccf14a2544f8b316a3642cc25d7f3b41d46696238cad)
(br 110
(k 7 27 0x12e3b4548b30588712f4598d518e6144b86d1525185e85489d2c44588f60c1d44488112e2344d83ab060cc54afe0e71d44089b2fe3546389713c2c4408d11522e82c4768bd1d4638976342c431ccb14e23cc88b21162644b88f1e41aa39cb111623c3c8518768c329c750f416223c4488b1d4c18c71021e44d8971aa1646b07594637c2c4e72544282bcd50ab39c468cb1a630c6f9221621865999a16237cd71b60bd3b4618ab15236cad)
(br 108
(k 5 12 0x5a9c634c558698438832ac2849b07514a5b8b53b43b4cf18635c6f8e7)
(br 92
(k 6 14 0x3ac3ac4a9ae29c598bb1a231c31ce31aa2ac23436cd519a25c688a718e768df0d51da38c6186f8791da5385d93a27ce7)
(br 89
(k 5 12 0x142758cd0d33b43b4b715630c688768bb38c3b4ad0eb1aa6b8df)
(br 86
(k 5 16 0x19a6d8d716a29c5d8c719e34c29ce305d99e27c588870f228c5a89b1c636c689da30c6f8ab)
(k 8 22 0xa72dce30a70c338c5189116227c38cc715e738176538c334c890e73ac11e7399a17638ccf0e717638c7586793e31c39ced11a1d4d51be1462dc4c8a512e2ac578df1d630c549b6122264418619aa2d47185794a36c4682bcdb21434c518830f25385b8a314e1e4bd0ed2ec3b45e99a1b639c753443ac3acb70d314e3ac519ce1326d8539a230c638df35c25c6f8d719e1a64386f84690e6186d96a31c528a70fa18e14a768b51c629c644a90c19523b4719621c66186b89910e30c8939c31c528a7344cb0669da31c6789915207933ceb09f32c7184198637c9b09d14a22c5a89f17a1b6678ab1a6354688c714e2ec3546b83593e2ec668c739c4d8df06a8e62ec2ec6d9a6334ed0ed17a354518bc9ce33c618bb1b6719420bd38c5d8cb19e354698af1ae16233c718db1a63346a8d13ac638df06b96230c578bd1162ec668df0bb3546382945e9166886f88f17a3445a89f18e6982f4c338ce70cb26c95)))))))))
(br 92
(br 116
(k 7 16 0xd51ae3845b85b8e3099162384c71ca39c9d032cc716e4e8e71aa368698c71ce4686a8d72b43946b8e72f432c598e512e31c718d53340c72dccd1ca2ec31c711b63546b87293214239cb527c2ec34c5498e1c44d8cd16e2f4728e12fc1625f8b31ae2d4dd0d90cb2d46d8b31ae27c5f84b8c7334ed)
(br 106
(k 7 21 0x6c8bf1ce35c5389f15e2ec4c85f8459761163d87709129c3c8b31860aa4f9be16e1367085f95619c24c6f17a1fc6f8ed0b738c4f89909f36c6b84d8932bc6884d89f1be2bcbb09317e1b44f8af0b73446c9067282fce51be3b4718cb8792cccd0af17a11a5d8cb0af16a498c317e1c6538588952cc1ca559161ca37c7d06f92a2fc588e5264d3)
(br 91
(k 7 17 0xc308331c6e8bf156728af14a1ca7085e8ab1ba11a618af37c38c539d60ad18e759960c33946d8eb18e2c4658e7364186458af1b239c2c4599ca31cd106e8d1394738cb1d66684e8cd14e3644186b1862ac408b11662f4688dd1c6384d7)
(k 8 21 0x4a9d65e84f9c63843645a83a92a2c46d89f3b42a4264eb1a62cc709ce1b638c708e72fc3ac768e11866b996214558dd0dd1a62cc548bb0a73645a8cd1ae274638bf0db0d730c5f8b11a27287594a17a3ac728a914e20c598af1763446589f17e3742f4cd39c374ab0e50c7364598d70d732c6687292e39c5a8db3b4a30e30ed1861ac4c8e724421c688f231c30c739461463b45e8e70f2294638960f63161c4bd0ed2ac548559b2244688e72fc3b4284c31ce4f86589f1da39c7199a17a3446c9c217e3447389f1ba5d8768bd1c23446e9ca6f86d8a516235c5f86d9ca37c264689961be32c6b8db3b417e658851ae718768e51b635c6f8cb30c38c728971ae27cab08b0d33443a8930f62c44d8eb19636c718ed0c31b6728249ae2a4bd0eb1b23b4618dd14e35c6f8bf384ad))))
(br 94
(br 112
(k 7 19 0x4a8ad10a3a4df14a15e32c790da0b337c9d09f17e1b4588d534c24c4f8d51a62bceb0b313a354619ca1ca274768830cb2945789b0af1ca5b8e3162668338749be3946185f95e3ac4e86f9a21863988b1a636cb50ad08737c5f83c8af1ca2747699a186394d31a24b84f8e50ab2fc6d8af16226c2fce915a29c738e32a4334558b70af344bb09715e2d4388a70ed3ac589ba0b32b46a8e51b63b4d9)
(br 108
(k 6 14 0x1ca1365f8db0cd1b67482dcbf37c6786d89719e758728eb29c3441f47496e254679ae0ad3a4688eb14e36ca50df166344678db14e61838ca315630c6b8cf374698668b51ba34ced)
(br 114
(k 6 16 0x1be1be5d8459ba39c284cd0992cc5487486686f112154a10fa21c718991ae2cc569960a339c1ccdd0d72bc35ccd36c39c25c658e7264448e91b6618eb)
(br 84
(k 5 15 0xcd16e33c6a8c33a4738b117636c718d71ba34c24c3a43e8b532c6d8dd1a610a568699aa38ceb)
(k 8 24 0x768990cf1ce354658dd07b08932ced0d536cd30a30224872ac698a319a6f85f8951ce21c3e91e19a658b314a33c2d4d515a36c6e8c31da6883c8ab0df2244286b1963445d8b50fa26ce306884e8689563f88d16a2ec344890d11c4184388b526c7699a1a22ecbd8610f238c618dd1b6354a30af1a44c8ad3a43746d8678f210e2b44088d12a1644e8518f2688730d13a42d4569060d53a44187311a3483c8ad1a24986d8b326c1a4748db1a233c3c83494e0b53a49d0cb0f23a4689261aa374b31c424c738691b6166688cf34c37c658d138c2fc2fc5392a1a2748e715a2ec33c739b614e6e8d51a64c8ed3ac2cc5d8c319a1ae688b71a63544f8bf19e1be2ec518d516e38ce70b50e61fc5d9d20a316a24c679962ec718519a217e33ccd1ce37c6a9d61765386b8751a6334749da13a3ac699b6508768e70e625c6e8af14e2fc568d30bf19a17e6d8e30b535427c678bf34c2d4dd0b529c738ed3acb1)))))
(br 90
(br 118
(k 7 25 0x698df19a12cc886b284c487313620c458911321423946a89118639c679960cf2b4bb09928c5586f8d31aa1066189738c26c26cad1122546e8e71566c84c93e1a628c6e8e514e354b11c208f32c4589715e2ec4d8a313e35432c698c724c15e63986748db)
(br 112
(k 6 13 0x2ec698b71ca364738a71be37437c284e51a63a4618e31b26a8738e515e37cd10930f61aa6f8eb19a25c7186f9a25f8db)
(k 8 18 0x6c8d30d335438c5b97e33c38cc719630c578cd13e1aa19e7189b176374598c717e16638cc30dd32c32c688e3334df0911661966c86597e19e688dd0d92c44f8ab0d909132c558a93542ece30719aa3749b05d1021124c8d91361d424ce330ce504597e3345984598637422ce30b33544886793e2c412632ccf14a30c30cb315a3746a86789327c33cd119c2b433ccb186196588b31ba3449d06789522c5f98e758db0638df19e5f8d313636c2dc6d9621263445887d1462a424c4e9661ec394990d1162678db08f1325b99616216e32cd11422644f8bb0cb33c1acd31b65285b9c6738688d919a2c4698c711e0cd24c5b8478af0fa3646e8d12c424d8b04796e1ec438a211e2c46e8ea18e3749908f13a739961662ec69866afa19a388dd354132274c738c24c5b83c9b234c4e8cb1ba39c7194a36ce9)))
(br 88
(k 8 17 0xbb0d11b231ced15233c274548d138c6e8668af38433c6d8a70d13746c8bf1c6384639ca5b8ab0e31ae334758dd18618e34c34ccd1363946c9da5186c84a88d3ac0ce7584f9527386e83a9d638ccd0e70a912a19ceb1a23645193a13a364ed04f9da6987589d1ba2dc548a51a636c688cd2bccb0cd0a134c6c8db0fe25c518c70639a63646e9da1ba35ce30bf1c234c384cd18e3b43b4c309f1da6b9d618e2442dccd19e24c24cdd1b23ace52b41e4638671522bc31c66887394738668d90e6708dd0cd36c2a4338cd15e7584d8cd0b735c5f8dd2ec39c758cd2cc24c2b4eb1b2394558db34c384728db1762ccd13541b2618398678d725c448ed156354d31661a615234ccf1ba30c568d50cb26ceb09d2dc25c758a31c62ac6c8b317e344e51ce04212a57830942106658911d635c214c30530a930ce70ed2b43b4bf0bf1ae2247d0e716e3ac618d717e354728ed23cc70af384e9)
(br 86
(br 99
(k 6 18 0x1ba2ec688991b629c6789d1461a430c6b8ab1ba3ace51be16e37ccd1521d671817e4c9967685f8d71c60ec2bc830af36c769d21560ce528cd10e1aa4d8559ba244d9)
(k 8 21 0x3642bc3587934ccf1aa146768e51ba15e688e31ae12233c528af0df1ca6e8719c21c66b96e0d91da6a9d61be364688e51ba2ac6a9b61a61c26c86b9da38c2cc6b8a13942a46e89d1c63b4eb0d31b21ae768e30a10d2364718b3126274419ca1523744e8e31da75b9e1da36c508d528ccb0ab1b234ce908d13615e528a71562dc6f8db1ca3ac718d70e50af3ac558db0ee35cd50ed15e35c699a21a633c748ab10a394768b738412e758e114e33c768a33646e9761a635434ce91da36c3b4df0d11b62a4658e91aa384769d60831c2598810d71c23d8e919e2ac759ca618598a91c63ac698384bb3a4518759ba1c66b87699e1766a8658b311a10e718508cb33c6e8439561166a8db364bf0e51d63a42047493616e3accb0b317e478728cf35c2ac4b8a912a37c5f88f176344344870bb2dc2bcc29ca364e10df1a630c5b8d115e32c36ce107716e21cd90e927ca50cb1d6364598bb1a630c6d9aa38ccd))
(br 84
(k 8 23 0x758254bb39c1aa254e713a2fc6f966146354c70bf0d537cab0df30c2cc3e8af13a2fc6d8df2dc67837ccf1d634c4a8b71aa0cf254b30cb36c1d65b89f1b62044697e176739c218634c758a31b6274639c635c34417e5b9963542fcab1c636c2fc2fccb33c758d70c584e88d2cccb06b36c274d105d1f42accf13e35cc33941a2428e11c627c758d318e36c4a8910c728c5286392639c578df0c73546b9ba19630c758e31c217e3accf0e52545285b9aa1c2638709763746b8e73641d65b8af0b723c2ecd50d3196136618bb1c6678468509aa638264af1d634c9d1ae16e6e8658679ca34c688c71ae294bf1c208d0fa2bcc718615e699ce7482fce50db1666586587737c394d51a615e2dc6585792617e638699aa748274cb0cf2dc5f8911ca354e10ab1aa738d91c635ccd)
(br 82
(k 8 19 0xb70af28c658cf14238c758e90cb17e698d70e90d71b61da6896e34c468c703e96e518769960b73a4c30b71961fca71ce6c8338d71966f89f0df1d2344344cb0448d1364b70b733c6d8758ed30c34cbb0671da36cc70d92bc7199a0eb2dc33ca11be2ac5f8c31960c3284658e91c62eccd0ed1423acc70bf14e2cc558eb18631cd30488bb3ac658d3132364af3542cc698cd12a344748668d91be658d50eb19a2ec598cf2dce10cd1c617e28cd31561964c8d51d22dc4d8698cb1d26f8688b717e2cceb0c31d235c768d31a2264668e7364dd)
(br 102
(k 8 27 0xe90bf3545b8e70ea1664f85b8d11b6284244b325c7186c8b332c2846c8db1a638c709561362fc4b98e0cb2dc688ab30c3b438461996354698d92bc34416634c55902508bf1c21422bced1961963b4c31c64282dccb0931d62fc6787115e284738c71b61bc3ac7d1a46889b0e93b42bc750752ac3acd70cb384698e32743a4688711422044487b11e1da344af1a613a5b8d52ec27c5f8db1be34c688618db1a6204ed0cb2cc718d528c2dc758ed1b6344518d91a628432cc31aa1da36c688a10ea32c6e8509aa364af0eb1da3a43a49b1ba34cb30a110236cab0c3384384688ab1662ec384769d65f8e32543945189f0ab31c3b4c31a61da708559b6156688eb0c71d636c768d12dc23c344a31aa5d8768b71aa1f46e8df1ae2ac488bb1a6344618689965985d9b238c8d)
(br 104
(k 8 17 0x59946196618dd1c63842bccf1be17e6d86f956166748749760df2ac7084e9d22ec6185b8e933c2fcd50b315e37c5d9ae3b4354678eb1ce384e52842ac30ca711a36c6a8d71c21be21c708d71061be698eb2fc394758d31463a4768dd2ec7182bcdf1ca39cb72542dc6a86f8d52fc7186c9da35c7086c8518d931c7095e1c6468759861866e85f8df1d24e86a8eb1d235c768e11ba5d8738539ca2743f87d15e2fcb319e488518e50bf31c768dd1b635c6f82cceb0933746b8df29c394cb0c713a6c86e8e71ae5b86c8e11be39c6b9561aa36c558b7093244678e12ec31c708709ca35c6d8b31ce1467585f8eb37c394d50c31aa5385d99e1564e8d92bc99)
(k 8 20 0x186384eb17e28c5d8c71a613a67869848986264678518d72cc638bb17e6f86e9c61be1ba638eb12273834c6f93a7686e9d20dd31c618e939421436cb71da2fc6786f8e918624c20ccf1da2ac6d8e30cf0b732c32cdb1461da498e31561564d8d72fc6993a16e33c658c31ae384e51ce37431c5386f97e32c738bb23428c6385998633c6592a1da34c658274eb1c26783e9ae10a33cbb18e36c4a8558bf19e2ec8d1ca1ae3845f9be1566e8e7264d90dd1d62fc698c71861223945d94e1766d8638e515e4f8698b319e31c5f9561ce6c833ced07b2dc5387498e10a708ab1b638c2fc638e30f238457996116384b30e91b2618e70ed0d92bceb0ed14e2bcdf28413e7085798632c6c819c8b1ae2fc3f9661b239c618e912236c728791ba698b70599967587388114e2fc6b8910a73ac6c8b71c6374bb254d5))))))))))))),
(br 101
(br 91
(k 7 21 0x5c8ed1422ac738e11ba638c914e30c4b84d8c515630c3f8cf1926c8bf0a91421425f8bb0e32f4688e739413a748a90f6224558cf1a239c398a50f22bc648dd1b65a8d70e91c63245c8b507d39c24cd717a394d307493a2546784a972324468d71ce2d4769d61661223487d0f20ab144e90e92f4274dd0e92e4698db0b314e24ceb1ae13a6c87486d1ba13e688b916635c758db1b24085e8d31a229c6b8dd2943146d9c22c4cd)
(br 95
(br 99
(k 6 13 0x344738e119a1b6588669d20d327ca118211a29c68956374224558e11421da518a92542a4469b21c637c768a51a6384b9)
(k 8 25 0x2c43e8810df2546a83e8cf364748699a213e6686195218637c8d1ba2e4344748ed0cf3942758b12a10e254648a73ac3344308712a2886c8bd38c2746c8db2ac25cb90a730e6e8768e535413a558eb19e27c1a6758ab21c5c8769aa17254b961587289d1b229c6684e9a22a4718688a91ca618af0eb19e37cc90df36c3b4729aacb86f86f8eb0ea2a45593a18666836cdf29c678748cf394394d50d11626eafa1ca3547688d1b63746c8d10e92f425ca91721b22e4668d10d13a45e8c9152152324748e64e88a0493944e8a71aa3b4508cd1a2374578bb1462e41ca268ed34c6f875162528c106790e34c3ac7b0cf0e2618769723446e8c11b65a84884e95236c688c91723a4718c139c27c748ed19a2d4284d51ba1da394748d11ba3247d09d1aa558558e939c60c458bb1023446d84f8ab364718c121c1f44189f33c2ac6a8b115236c6e8cf1823a8be1a637c558af14639c768d519a304e1))
(br 88
(k 8 20 0x3144f9a6364558db19a2bc6e8688951ba30c21cb90c319a5084397a11e3745298a14a5983c95636c2e46698e6f822cc71a629435ca90af27422cdd17a2d4e919e0b3284688db186314678d51a635c6c94e304374578bb146364608c31a633c629c60ca29c29cdd0bd31c6b86e9aa34c768c30a70a32f4748d72d427c37cdd06f166638a716a3547692a1861fccf3ac2746f8a909d2ec2a46385d93a3b4688cf18a248758df22c22c6e8ab1fc274758df27c10e6f96a1aa2e4cd1c6304e7)
(br 94
(k 8 20 0xe51d6304548549d219a3b4748749723047593618a3a43303e9ca1ca6282b9c209335c4a9da2e44d8e922424474863889394438439c23ac3acdd0e53148d0b91c2374db0eb12619a708d30de2a4628b91b66a8708d52ac1d22a57733c1ae142499be314538629763543e85a8933942e4951d236c1524198e1d25585a8bb0fa26c538e93ac35ccf1ec1722cc3c8e93ac3acc7136176294d31521d2628cf0d30f23a4dd1da3049f0669be374608d33441165c8768b9182508a9156374e3)
(br 97
(k 7 19 0x6f8cd0a93943c8891b2344394c90cd284738ed0cd1526a86f8cf1d63a4578cd2d4314649ba3042a4354d918a18a668b508912e3ace50b53b4354d1182468678d51b63b4739721522445a82b9ca3346094a13e244668334a710e758459921be7684184896a2ac5289719a3ace50669ca22c6a9360e5364669461d66e8c10cd39c9d)
(br 85
(k 8 26 0xd70a139414cdd0531d2668b916a11a36c548b51723347487b0a9395890af1ba6486c8e533c2346786f8e517266c578cd16a298d36fc19e208468e514c14ce10d33243308d0dd1ca324698cd14c14ce108d08d1c2298d36fda90e10a633c104728cf1ec570e51c2234104e961414e748d71b61b2708d31dc384334df1d26883d88d0cd394c507d19e3146d8af1a63445c8e1354384688cd19e2e4748c90e9142324dd18a3549f03a9be36c5487d19a234528b916a31425c6e9d23946a8d71924d8698469ca374488af19e37c394d51727185486898e36c628669ca33c708e314a738c1)
(br 87
(k 7 17 0xeb0bb10e2546b8dd37c718e91122341be5c8871d2364628c11a2768628b30ee30a1dcdb0c533c689c20a21427693619e1dc688d31ae2346c8911d23ac609920f63744a8a90b91bc628d119e6a8638d11a63ac6c8d51c637c708628d51a2768218e91726786299212a364719ba3049f0df0e13b45a8a90a93243b4d51b21da688cd1ae304a5)
(br 89
(k 7 16 0x6d8c903c88b0db3945d1422957f13e1b2394cf05a9ce35c6d8d937c37c6c8d31ca768678768cf22c3d8db1ce12a36ce50b534439c6f8ed27c7d0d31921a65a86990e31cc50e91a218a6d8d53342943ac9f0b53a42fe4b9ce16a4087099e1ce768739b64e8c1)
(br 90
(k 6 22 0x3244b89b14a15c3f98509323c409ca34c668d71d61262244388d1d27685488912a12e628cd0e9274518748d32ec769ce126324d11ba0fa3b4688b91ba6a8738eb1423446e8b933c608db)
(k 8 21 0x728649ce1f4678a51d235ca91c21266e8639b214e6883984f9c239c748831223ac6e85494a4e85493613e39c6a8ed19e36c4e8dd1a2518708d533443822c3b8811b220c6a8ed1c239c7494a122284c71ca1ca518728e91b61ca7387194237c678d72a4324548e710e1ce3a49f0a728c508dd274384244e91ae36c738e3334c504f9b2284548a318e19e1c65087d1b61b2768e10a51b2548bb946c38768e119e2a46d8d51923348b06c9da3345493614a37c6a9a61ce38439cdb1921ce3a4cf19a4e97212a0f234c51972374688324e31ba35c538811b2384c50629ca39c708eb1ba3b49d09d0c534c638d72a4394748cf1ba35c7694219239c708e90c51b2768728c51d2398b90ed1024f8d50e531c384768812746e94a5d8c1))))))))))
(br 99
(br 96
(k 1 0 0x0)
(br 111
(k 7 18 0x19230c3b8d10d124c418e71d21ce6d8bd1c63845f8eb22c093344588b31722fc2c42cce717a24c5c8c93ac708e922c2b4e30629266db5615635c6e85b8dd1c65083acd71da2ec719261c62ac6a9063a4344bf0931b2354669861322ec5c8a517e2b4c90669262fc588c336c708498b91b22ac5d8e12f423c4c8e11c6354598c517a678598c314236c748e139d870b31422c4768bf1ce2f4718c51a23a4708748bd2e49d)
(br 91
(k 7 22 0x748c50f627c618ad0cd3944686b04a9a6738559ba1ca3a8274e91ca1d2284e70749ce358c52c468836cbd18a528eb0e715a2845c8bb1d634c3a4cf1b23446e9920e9334738dd3b43946e8bd0bd39c6486d9d6364769360e7192748559ca294768eb1865985c8d31ce3ac648cf0cf17a2647695a10a598d118a718e1)
(br 86
(k 7 22 0x13220c648b31b21c6508c519a294678b11a235c6a85e8a13946e81fce52ac394c31a617a1a6508b11ca36c578cd18637418422ce31b6649ce1a63743b8e311620c428bd09b16673839c8b30c2f4d73b435434cd11122ec588bf1da2e46b8688ed38c30ce70831c66283a88b1366d8458d3324eb)
(k 8 21 0x628d7156344648d319e1623444d8eb394618e10eb374548d90a9162769aa09b354db1c62e44c82f4e319213226c538db19e2ac468c5394668649ba19e618d11b238415e2ac389a22846e8db17a38c38ca904695e668e139c6a86e85f972394668cf16639c39cd11b238c708d53b4126284e519e344718ed1c214a738dd1aa1ba39cbd152364bb28c25433c618e52343e88517e1522fce70953646b8488bb3b4284738d72744f8428af0a12a45588b1661f45d8378c91564e8bf3547082bce719e27c4e8d51da1da6b8438992fc2a4618ed23c5996211a254698a917e35c598a71ca19e768e12e42bc508579322ac7099a0af2c4598cd1d6264718e10e11563aca7314e9)))))
(br 97
(br 115
(k 6 17 0x2a4ad15e1cc4e8e51d62ec668970b9192374669462cc2e42c4c511e20c728589362fc6e8cd37c3946e8cd1923b47196e0b32745d88f19e38c3c8af384748c1)
(br 87
(k 7 18 0x374768931c62ac3f83a46e85f38c2eced15a19a53af233c62851873076384768e319e68833ccd0c537c7488915a384b30d31be2cc344bf16a324314e90df1d6718649b61762d4699da408708759aa36c244dd19219e748b11da1422ec479be16e2d4e30e31d65984c8910992b45d8d334477093176344648ed1ba294204d50e133c274e327c608d906a9923b4488a7162344698e9182364a9)
(br 80
(k 6 17 0xd70b11c63b43b4719ae244568b909716e2e4c91763a4df07716a708cf0e10c62c4598811aa27c2c44f8e9364274bb1c63b4eb0b30eb1be6c8a709d1be768a319e6687486796a3ac628c917214a6c8e119a698c1)
(k 8 19 0x8d1aa1aa3949d0e13342746a9da1aa314468cd1ec1fc6989119a6e85c8e50e11aa5a8a91623345d04e9aa2d46991e1ca334990d533c11e7082e9d61ae344ed0ed2e4314cf0c19d66e8d528c16a23c9913633c768c91aa1327188d0b335c6e9be498ab0d11ba38c2cc719d609f1d62fce51ba748758a71722fc548cd1a638c5d9aa1d63847187f1765a8729ae13a394408e31ba2d4698d51d27684e8cd1da35c698910fe2ec7091e428c10d50fa1a27285f8b72e425cd70d532418a748d51ae2e48d0b9374354cf0a937c3546499a19a374538d72c43143a4a716e3545c89b16636c37422c5b8fe758d719213e64cbf9ca334a50b717e3542fc558711ae23c5889b37c518558711661ec429ca13e354e11a24e8c136413e374768599ca2d4394db19a314931560e13b4668b909f1da758689ae1da6e90a085394708dd29c3b47597e126394cf0ed3242041a49d1d62fc648b11ba2e4559be304ad))))
(br 95
(br 115
(k 6 14 0x1dc1fc633940fe759a21823948b0c127c394b30df36c2e4758a31b6354748a1182374bb0e533c3a42cceb1a228c728c1274718ed)
(br 94
(k 8 21 0x166728689d62543a4e30a929c3888f0eb2641bc364ab1a2264749be0e22644b8a711e344dd02bcab1726f89b14236c748749ca11623cdd0e93ac3a45b8dd0e24f8668eb33dcb0559be3ac870668e53a421c2944a956344749be1ae3346f8d319e284688db2dd9705b9b21667283884e96e718d10df14a758db0af1ca1a2759d22281725587b162344df1ba2045086f9d61d638c549d23c84f8d11d238c4e8cd1ca3646a9461722dc4289713e224538ab0b71c63acd915228c598d714233c3acd30f636c6a95a11219a5b8558d529c37cb90d634c12cd11b638ce1)
(k 8 26 0x35c3acb51871da29c4e99a1d6718bb1521720f6518d719e2c45d8eb1c619a748b739460827ce91623ac708e31822ec729a6508db0d31d22cc6d86996235c4e8b5192374608748c115a1b65b8c91ae374709d62ec0de748a916e3042ac5b9c218264866966182538eb3941d22c4529a63246d89713a2d4728e11767690a0990eb274648a916227c4b8d1073136768439b638c6996e1ae16e5089f19e344758fa3740e25b9ca2e41ca3e8d70ea1326e9461ba3b471885234478c101cc8b3b4374e30eb2c433ca70e33343b4d31b62e46095a13e2e45d88319e34c6d9aa6c86c8a91d23843b8990c92b43e8911621da324cd0d12345c8d51ca2ec3d8a512a2d4df0c91ae3ac748951ba1623a4708c138c3242ecd52041d2668e3176374709da13a354598a314a334758ed1826886f8ed0ad2746b87694a2e4609b6364af)))
(br 93
(br 117
(k 6 15 0xbd19e3144784b95a3a42b4b70bd19e23c6b8a1634634689aa1aa738dd1da3c81e4771123445383c9323b44f88d17238c708cf2bc2dc6b8c51c616e648db0a717a314678830fa688e11ba3b49d)
(br 113
(k 6 18 0xc53845c8e718237439c608c534c2f4698dd1825082acd31c23a45b8bd1be2b46e8d918236c36ca71da274af0ed1b23745a85b8b518a3b4853243142043c95a2c4448971ce0de31440883284354b913a36cd7)
(br 115
(k 6 16 0x5c9be28c6a869952384254b10b91aa6d8699d21d237c5186b162394a11da1aa37c4e8ed1ca28c709361a66b8dd1821aa304c5)
(k 8 22 0xdb29436c688c53943949b09317a6f8a105b8e91665287b13e1cc728db18a3445a9da1ca678728b518a2a4768b71363046c8db0a112622c529be156679920933a433cbd1b23246d8e50d918224ced18a1da33c629421da2845e8e51823e86f86a9d212e508c118a324728bd294d31ba17a2dc2f4c50e518a428c11ba10a678a30cf1da28c608ab36428c558b71d2314608cf1ba499c215a37c5986f9a2354648db182284304e90c93146c8648d31b23446089d3b46e95e1be1aa578b515a33c28ce11b23046d833cd51ca384e91ba5c86f8e11a213a264264ab1c21be5295a33c34cb70bd1e4284264e52046e8db1b21ba5c8c10a50df2f4628d119e3046c8db22424c6c8dd28c2cc478cf1b6264768a31823747f0a51123446c8c11ba4d84d8df35414a728b916e1bc608d91ba1a6284ed2c4d7))))
(br 91
(br 113
(k 6 23 0xd124c344bd112274df1ce25c548cf1c22e44f86f9ba36c648c51461da2b46b8b919e27c579d617a728328eb1061e44b8ab19227c739b208d12a5c8d91a2324548384af2d46789f0b937c28cdd1ca698c1)
(br 105
(k 7 20 0x6f8e51b63a45e8678d11b62b4730cf1ec6b86b83c95a324668568e62c4548870ea394428952cc2c42f4b31ca3a44a8d125c384598e716213e7494a1c21f4418771ae6e84a8db09339c728e906123429cd71925586d8e519e14e748dd1ae324b90db166758c1)
(k 8 30 0x509926c8b10d92cc2cc9d1462f4708e53b43b4d1102093344649ba2ac5c84c8bd1ca294508b11922cc709ce304384608d931418a648ab15a2846c81cc933b4528a90d1374374b11ce2e439cb31c26f85c8274bd1da2ccc898107612c3b8a50b6668669161662e4408a72ac488b10d91ca628b5079089364728b51021b4599a2284344e70c53842f4dd09b1c2374408a11522c46c95e19a649d21922cc748599ca1926c8649da15e334e11826786c89d14a244648649da33c588dd1ce14a2cce90df2ac28cb91c2304d70b919a26c20c4b90a19a314e10669722ac394e12f4334708b92bc738669ae304db028c6c8ee2b45a8b935c468e91321b23a4a50a52547381dc518390f2629c23040c61a4c51ce3a4468b913a254c90e127c274538498ab3149b04c9ae33c609b61b22044c8c11923846b8e71be598539ba3b4eb)))
(br 89
(k 8 22 0x1b4cf1ce13e2f44a88304b8925889d14222ceb09d14e668254d338c34cdb35472819a579aa0d522c4f9b236c7086c8e21b2478910d9274728d3102768388d10f6294768a71a62d4d713217a0e734c588e11b67589d1ca3646b85786d1ce648cd0bd097314e30649ca38ccf1aa19e2e4628e311239c4f8d53b4a30cd18a34424c8f1c609f314d90eb29c738688b51b2728668811c6364af1b61d612e668e5324274d70648d53346b89f3b4334cf1c2748728d11aa38c6c8679c21ae7687698a0ed1aa6c8cd324334729b639c39c2944a8a33b4578b51aa11233ce10f21ac354768fe35c628d119a2c4729a6568628b90a52c439c910d5083364bd15a3947483c9b61525f47188b1b63947499e1b23a4a105597a6b86a8678731625e8768e728439c9b0bd314578d734c2446c86a8e928423c830e91c62849303c9aa1d4768e327c23c5e8a11cc4b99a6f8c1)
(br 87
(k 8 20 0x7095a1627382e4a31b6768408951422ac628bd19e74828ce715a68855883354cd06a9d2146768489261d2538738e91aa2d4810e92a4688bd0bd3842f4db0e11ce678748c52c433cb934c39c678d51723a4568bd38c608d90d30d32e42f4b10cf2d42045592626c2e4e11b217a6b84d8b131416a588e119e2ac4c89f344748678e136c1a6568d71da1366284d8d33444f84f9423745c8e9324df0b90db35c678568a7344324a51d2364364d51ba30436c28cd11be3046a8539d237414a6895a1a23a46e8a71f43646893605f3444c8b934cbd0bd0bd33c2f4649a218c24c810cf1aa3a46b8ee3742543b89b22420467942364c50d918a33c609c23b4eb)
(br 85
(k 8 22 0x1422c4698d733c548a31ce3946e8669aa3ac748e30931b2688668d914e35c6a8e736c39c538698d12b43ac24cd137c38ce10d110a6b8428eb1a638cd51b65a8758e11aa394334729d235c3943946f8ad354e30cd36cb90718d31a233c38ca314e758569ca3746d8a50668e52b4e70d335434c354739c62a46c89b1ba428518e72640fe1f4d315228c4e8db19a3946e89f1c639ce9314334728d51d2097314eb0eb35c2b4509a61d66d834c6795a21c6e9b2648568d917238c1a26f8ad384518c513e3746d8e91a618a1d2538d11ba18a344ad05d1fc3644990e13e3346a94610e6d8749be38ceb0dd1a234c6d86b1d2314719ce0b139c6f8e91c63146d9ae5e8c1)
(br 83
(k 8 21 0x1c63545e8e916a344324e51d63b43b43ac528831ae5e84e92e1466e8b11aa38c4f8d11926d8718a33343a42c4ed152364728e11a23246d897065314718769d61c6334b90ad1ca2944a88518a36c588cd1926a9a61a22f415a6485e9a23344a8d324c34cb10d91925c8758d116a6e8588b913a1ba3ac4e8b92d438cd927c364db1d26f83ac2f8df16a1cc3e97a284668ad0a11b26486b952354334dd0499927086a8ad34c1a67596209f3ac6d8ad1521bc22c810e9284448e10e1354589721a617a7598a678c1)
(br 103
(k 8 19 0x15a0a9284a31b6648668d71d637c7398a0d91a6568e319a36c708e91d64988b1aa19a2846a8d11c21c2628e91ce3ac9f0739421426681061e8e712e3b4669467586c9ba18a284698dd15a498d72f41ec718d314222c758d70699c62646b8c913a354a30d327c688db2d42f441820ce91b6344629461dc34cad06f35c334738eb2646a9623043ac748990d32c4768749aa1b24186999215a708db1825c8728eb0c528c548df0e634c36cbd0e91b66e850992384324748931a62b434ca91b65c8508d11d62c434c871ae2e46496a3048f)
(br 105
(k 8 17 0x25ca51da2d41b2344c92b42b48307693e4386495213e16a5691e1be12e38439c8b1d61d66895a2e43acd51b63345a97a1ba38c728689522e46d8719423142941a2629d63741eced1ca5e8d528c6085e8e91ca14a768379ae34428cdb0d120c27c508a321c6096218a11e7385c9aa394354dd1be16a3346295a19a708668c51c639c709ae11e38c294c50f635c568dd3b43143b4d71a23740d63b4a33ac478e50cd1ca6d8b91c21ba6a97a3049303988f3b46d876992314758758568cd39c7289f1b615a768768e635cbd0e537428ce30dd0e93b4648e51ae314a909706a9b65e8dd10e334729723049b)
(k 8 21 0x334e10a51c23645a8cd1aa19a314db0db2c45c8bd37c518e906c9be24c708e93741066d8d5182344628cd1d27284f89b11e1b66f8d518a758518e11ba2e45a8c914276813628ceb2f44986d899152394c51c2344648cd1823a4e70cd0c537c5886d9922e47686d9d63a436c669ce3445a8bd1824b8628ed12e15a3947599218a588d11aa2d4608b91be71837c136529d6628d51a217a344b10991da384b90c5324102758e91b65a82e4e509b3645a8eb19a1da6485c9c636c6892e304d7))))))))))))),
(br 104
(br 102
(k 7 23 0x17a488a119614a4689917615a35c6d8eb1522445f8a11961a65d8991ce3f8950b331c2dcc30b71322a4508951cc16e728cb1d23ac6d8bb0c33b4738d71be196364bf1c64183645e96e2b4618bb0ad31c7190e102614c087b1ba1dc758b717a2c46585b9ce1422f4bf0b32e430c731be10a3b4659b631c5d8e327c2b47087296e2fc608b51c6578738eb1662ec618af1da38ca7)
(br 90
(k 8 22 0xc917e3941b4449761ce5b8790fa17a4287f16220c5787488915e2c43a4851ae1ae114831561562bcc90d32fca50d51d2438658b714a20c538eb18e33c3548b18a374a90c90af2943f8e107a234738bd0d52ac354a90a737c678538ab374910e115629c648cb0912dcad0e30872dc598ab16216e1f4e91721d25283f9ce1be7087397e3ac930490df2ac498831c61c6578bb0e32dc38cb90d331c4592a1d237c3f8bf15e0fc15e488e51d235c5f9aa3143a46a9c239c22ccf0d715e2ecad0e9122294578e72dc14a6a8af19e20c5e8b7304a105588937c6b8a51d2364728608e53745f8e71d61ce37c5298e196304b926c31c6b8df1c23a42fc539d61366e86f9721ba5d8cf0eb182598758df2ac9f)
(br 108
(k 7 16 0x31c618bf19e2ec2948b16e18e23cb110e083294458bb2543741e46e91e5684188b14a468e70ed1ae294488dd1d62b4638e7264294618dd1662fc6d85f9be2f4568c71d639c9b0bd16221c678bf0dd37c15c3b92a2946286f98e39cab)
(br 114
(k 7 22 0xe6448579aa0af13230c6489f2ec5b85793639cb90fe33c6e85696615a354658b331c32c6a8e92942cc2ec5c8c71aa4c8c918a1c2264b10c31ba3847695a19224c618991663844d8b72bc27c7489b2946590a3ac284678d71ba2cc748cb1d61967398213632c6b85298616635c6e972166708599ce3aca906b9aa3845c88d0a1324598e91861725b8e71d64585b86495e37c6b8cf0c730c33ca50b73a475835c831ce33c4f8eb2cc91)
(br 99
(k 6 17 0x27c6706737470837c951121f4628a51225586f9921aa3b4254df0c92148b1752b437c6a8eb1ba314548cb15a5083acd51da2b4af0ad34c2c44f89139c39c4f8d73042b45787699634c87)
(br 96
(k 7 16 0xd315e1b627c5f8e92941562fc571da5dc550ed0a52bc650bf1d4284578bf1be6285f8dd15e2b4658e31da37c5494e12613e2fcab05f8f24586b0bf2442fce909f32c699ce1be2f46e9761ce10622ce914e26c598731a62bc5d8df1b62e4d70ab0df2fc468a914a33c6b8b31b62ecd50bb1ba39c6f8489c633cb7)
(k 8 21 0x32c3e88d12a2f41b6324e72dc578d70dd2b45f8c50628f62241fca50b122c428bb3a4d31721771fc5b8d71aa2e41fcbd0b91621745e8890cf1f44f8b72bc2f4468a113226c6d09f1362b4558991123a85784796215e5f8b91964a835cab06d254538b70ae15e6a8650ab1246e8579725d8224ab1721f43b8e311a33c2fc7088d1ae24c509aa19e5b85e8ea458538e10db2bc4d89f0bd35c5886a8b93242e4dd214354354e11ba3246b8bf0cb09f2bcb92a41766a8bd1021125b8c91c6374679223a435c5f8d31aa629be17a2545785790a29c4388f1ba39c17a6f98a2cc618a50cf17a314e90df18a548578c917a30c528579662a41d48b3542f4428931362a4478cf1ba39c529723b4eb)))))))
(br 102
(br 112
(k 7 18 0xc50c516a5b8629461465086192e3a43ac699ba142186628db17a364728a92bc224bb09311233c548579ca2f45d97e1a62ec33cdb0bb28c618b10a331428c628b51aa30c58942254728d92b416e6d8df1b2314cb0ad0bb3a44a8d90930972ec618950e628ced1ca3748f1c60d5112618b714224c3d8a912e2c45d85b9da1865e8c506592a2f4eb1ba38ca7)
(br 101
(k 7 27 0x62952738a30a92e45d8a716a0dd27c3b8a718e4c8a10e737c598eb04f9ce2a4314dd1d62cc639621762d4638c5166468468ad364698739ae2fc126588ad1a6528739ca38c2b45c87b1426a83948d18a38c6f9b60912cc5c8db1a62a46c8b118a2944c96e09f162364eb1ce1d6264529ca38cc30b316a3645d8c71a639c39c4798a11a39c9917e18a31c0d65b87d2745d93e38ce9)
(br 93
(k 7 15 0xdd1c6618538e31021dc6d8e21b6284749da1fc24c8d0e90e90f6768e316257839c538b33b45f8e31d2374569821661d23f85f94a0893a4af0c129c3547316217e374ad34c29c748830812bc608d31b236c6e8ad2dc2743a4ed1323742746a91a638b5)
(br 96
(k 7 18 0x29ce734c6b8df17a3b42fceb0d333c2fc9f0b91325e4418739a65b87292e1a6748af0b91ae2bc698b736c718768d516e112728dd1d6234408769d235c5f8e315a15e3ac718873142b4d314e598648c51ae3546d8ed1c616e284628d71aa6784797a2bca3)
(br 88
(k 6 14 0x1ca3b46b8e71ba1466283b4a32e424c6288316e4786d8d53ac2dcd902947f3b45e8a715a36c548c51b2374c315e1aa394b3)
(k 8 26 0xc319231c6c86195238c39c7489f1862cc3a4ed0e92e45f8738699da2e4638e20991521057b1d230cd91c63d85f8498c713a224568d514a3b4e910605b14ac08b517e698498d32a43159108312c1ac3b4e92e40f227456991096224579d2598698931722cc2bc3f8a53a47b0b516613e4a8a907b274d91c6408bd0c90bf14e6c8cf0e728c5985f83c99116a5984996e39c679d21462cc6c95238c9106a87b13a6844986b30c4c89f17a3145f8a319e152738519be35c6e86f8479da374d30df2e4354618a315a374b30599813b4448e714633c698498cf2043b49513e1662d4c717a748749ca508598a51ae374518508c537c2546186f9421dc5e89f15e2dced093324719b61861e427cb51b62f41e4991da0f23b4678d7146284c50d716e2e45f89f19e3644c8c31b61325eaea18a3a46a8e71ae33c354c313236c5e8ed2743146e8d51da2f41e4e71ae538598d919e36c3c8ed18a274748fa38ceb))))))
(br 100
(br 118
(k 7 22 0xa90588bf37c9d0f22d44888312e33c718508cf30430caf12a12222ce517a14e284418b51623144289510e14229c8f0a12bc458c334c2b46e89536422ce905b92e1e45f86c90a2a4618364ad34c0942d95e1123a4df0971c65a833cc11be488b926c37c5b8d91d2374bb0bb1b2394e1)
(br 112
(k 7 26 0x1ca0d713e3944789b1cebe8bd17e37c5f0e50b51ca2f49d18a39c618da15a2846189518a39c389022dc138728d914e3143a89b0d419637c9d15acc86f88619615a6b8bd16e39c5f88f1563d85d89d1b2394890bf18a758758df16e314568db14e5c86f8d31b26785f8890752b46589b304748dd)
(br 116
(k 6 13 0x4d88b08d11635cc10bd29c1c44698e0af29c6f0658e322ce505698e39c24caf1962c47296a16a5d8638ad15e11a72986196374738a715e13623ceb3142bcb7)
(br 114
(k 6 18 0xde498509162c4578cf15617e2844589310e3ac6a8759ce38c5795237428c758bf31432cc30c52e422c718c31ba3145087d27c0c65c89314233c33c9f1ba6f83b8e709d19e5dccb13e1bc718b112a2f4b5)
(br 110
(k 5 11 0xcb18631c608b918a27c5b86388509b3646587937c38cab04f9be364af)
(k 8 22 0x1422ac6b8bd18e0a7364ad0ad1aa2a45d88f11a0fa608d312e254b70c116e2b49306c8bd07d26cb71263546396a15a4f8c338c31cb904798614e508639ae2fc5685389b0fa1d42946a9421022ec418e622422cbf09732cdb0cb0db25c5384e9ae31c5a93e2f45b85d8c306327c32c9d11216e5384b97a5c9be1ae24c5588d0df2dc234d50d716e2d4639c61be6d86f8cb1b62ac6b8b72e4eb0699c614e2fc5698222c34c950a72f44f8b511236c2f4eb09f1d65881b4548d32b4498569822d42b46088b1d40d6568c12144a98e7386b8d308917a30a1bc2b94a1b44082045eaee478d51726f86a8b71b22f4eb1ce1262b4558a30da2a45f8c307e2d4698d71b2578a706f98635c2d89b08b32c408911562d47393e6283043e86f12a718b518a34c578a511215e2f45a8b71021262f4831120a913e4d98a18a4787b37c18e1bce31a62dc4a8c514a2bca11622fc6b8d917206d0a531cd318a2c45a8cb39ccf))))))
(br 98
(br 114
(k 7 15 0xe30c12dc2e4d91c233c6d836c709721c25f8e319e5185a99617e39c4788716a38c2dcb91965583742dcdb1c62c4a10cb2d47384285499639c63956172578579c21b633c608cb1d223c718df15e384a317d1ba5f9361c23325c8549361965584f9c62bc26c708792f44884c99e618eb)
(br 108
(k 7 20 0x478791665dc3786510631c30c5b99118e61cab1721962ac5e8833742e4b53a454822c9f0a531c5b8a315a6f85b8db2fc1f45b8c711e2ac6e8d738c14e6183f96e28c6a8d73ac35c35ca71722f4758e30792cc3a8db15a708e7)
(br 96
(k 8 25 0x6d0e13b4738e90e71fc24c508cb6046e8738d71b62dc538b316c3a4769a633c9104f8738a109b34c5588f1b4568738fe0e714234c558da2fc5687a1cec385f89f1561b8738aa0cb6049d5ec61039c931123a49115638c3c82d8c26942a8738fe0da6989e0db16e33c719261ba488610ed32c2ace763434c2b4e319e36c6a8d71ba384c70b11061366b8e93ac2cc2b4d30a72745c8b70ad2ac38c830872c44f8698e119e5f86e8ed36c6590a0c721c33cb115a3b44f8dd17e36c6b9521ce3a4708ed13e2dc27c6997e33c758419ae2c4b503b9c62e4598a911e31c678d70b7284488cb0cf3b4558db0c714e748d528c1d66b8d51062b44f8b318e374548ed0c721c1027097e102102769d2578df)
(k 8 22 0x196294588bf14e33c618d715635433c558bf14a718db0bf0a715e6a9d26989d1022e43a432c294911d22ac32cdb1627384e8871ce34ca10e92e4578479ae15e6a8dd31c08b284b913635c6e8ad0cb1ba5f47388313217c20ca91aa33c5c9862fc2c4658d51861ec6e8cf34c1ec5f8d518e34c679b63a4df05989317238c6787525435cdf0cf1c637cb707920c34c578bd10222ce90af089136678a716638c7487196e30c6a9461be35c6a9520c328c748234a73545b8cf24428c578d51a60a734c7f1ae37429c950d51ba598a919e588ed3ac1966f89b17228c6788d14e35c558c71d219e1be6b8a73ac2c4d30d33b428c5b8ad1d27187197e1ce3a47197515e19c518bf18634c7589f2ccb504d8c32446a8e907596e3b45f8d528c2dcb50af16a18c768e717e36c679790fe22c850eb2746589f15a264e1))))
(br 96
(br 114
(k 7 19 0x1f4db0cf1be568ed1c62cc284768b326c25ce90a11da2f46d8d516e2c45490e22438c558d51d23b46f97216e2045e8b115a1dc2acc70bd36c25c8f1222246f9ba1ba2344d8df35c1f433c6b8b126c2ac7491a3543546e8b92dc6f97e1261561d4b913e0fa2f45c96e156569c210e0ea5f8a91ba27c508df18e738eb0e90d524c41825d7732c7189b1d637c2cc708d71ba32c5e8e91fcb5)
(br 116
(k 7 21 0x27cd908d31c3e89b1562c4294d30c739c35c528e722c5f84688515a2fc638ab2cc31c589da17e5d89307f1462bc558bb2f42e427cd715a31c5f8d336c36ce30a315e3b46983b96610a5f9c20fa34c4d8ed0812e4214bf06f35c1a65f8a11ae5299e0ea35c5f889162166538db1da364dd)
(br 110
(k 6 14 0x5e9222c43b8ed0cb1e44985e86b31c17a439662fc26c5f95218e21c2fcb112639c578bd1565685e8b335c1fc5489912225cdb)
(k 8 21 0x7086a97e32c698c71ae3646f8e31da13e3b46faee1da2cc5a8d90710b5364e31d61aa1f45a8bd34c6f96e1833ac588519ae3542fc659c61964f8d90a53b46f99e1c6294758df1da32c3acd736c29c478911562c43c84798e14e5d89f1c21c65f8df0bb0a538c638b514e2a4558408ed14a2745a9621522645293e6583e8ed17a354638e116a37c759121121cc418991a628cd739c39c2446997a1e45d8b315e18e6a8bf0da27c6d85f99e32c39cd70e317e2d45e8d71aa39ceb06590e294538e316a10e6a89b0db2dc3787b0e339c679da37ca10e311a1ce5e87199e2ac5889f0850e22d4658e738433c0fa5e8a5162698658cf11a294e30d33641d4e105110e5a85493e768718ed36c2ecd71be5686c8e308739c3d8930ed26439c9f16e2ac2fc38ce71da2dc6a9c23ac2945f8ad33c38cc70cf1da3545f8c736c19e759ae37cb9))))
(br 94
(br 116
(k 6 22 0x4e9b629c3c87594623c4f8971aa2ec738bf1c635c6e8c316a2dc2d45c84b9d60f2618d51ba13622cd708b15636c83364354718dd394768e1)
(br 91
(k 6 22 0xa134c4187315e264518a90fe2ec538b90e73544d8b31c63946785a8a51ca10222c5597e34c6f8a719e6c8184d30b3172728e1152364db0db3b4394dd)
(k 8 23 0xc30891022bcab0c32444c8a91623ac2845d9ce17635c358771062c4579a6364538e10a70891bcbf0c315e7684a99e10636438cab0e12c47384a99e31c508c308f394b937c3e83ac7693637c5389513e1be5c8b30d32fc718719791be29c3d88712a2ac618ed17631cd90bf1c6274578b318e1023acd315237c6c8ed1862c4cf17d07f3ac598830ee2bc638cf12a29c6c8679da6d9461c23ac3ac8719e3742bce30a934c254bb0eb16634ce705d9c6374c30950a129c5486f1c235c718b917e558729b66a8112699ce2bc4c8d91ba2a42bc6c9c639435c284589ce3942543789b132718718e52cc6b0e514e156718dd2ec1ac6c8ab1aa35c638e31525c8638d91ec1862cce536c07526c408b1142698df1ca364ed0491aa1766c8750af34c3b42e44925c6f8ab0a912e508e3384ad)))
(br 92
(k 8 25 0xad16a354e11ce3b43a4dd07689f3a46e8c30d53845b8e71e43b4354cf16e2fc619160cb33c588c313e36c5b8e91ce1d26b8dd274d913228457825c57881186718a11762645b88f1ce176588589462ac7084087092a38c448a90f23b4d50bf1da38c4f94e3742ac5f89f32a1ac1ac5f865144374558c6196c18658b2384569b21060cb2546f30627c568dd33c749be0df38c708e91b22dc27ce714a36c1fc4e87935c3a46584294a3844483f96216e3a49b09b36c6b8b533c37caf0c3374769d614a1024d8b316218626cb71322bc13a61976186718df1da23c384558e71c624cbf1d22842bc508970ea3b44789317e2dc24c6f9c216e6c8e91320ab37c5a8792ec2ecdb3543a4599ba1861fc558810c21bc478214a3384384d50a33b45a8558e11c62ecad35c759ca1be07d23432ced0ed35c5a8a73a45d8769860ad2ec748d713a2bc529c61da518768e93643a4759b63846e84c8d71863ac708dd394c7)
(br 90
(br 101
(k 7 21 0x3942a4cf0cf1fc4e8394992cc448bb1a631c6f8a30e515228c3c85b9322246987d19e738a704c9ca22c538b318e34c618df14a2a4a10739be588d70e51522c4448dd3542c433c8112626c538dd0da1dc2fca911a1165984a8b3274639d61262c4738a31a6224618438c319e489da0d3116274c709d3945387694a3ac234b31ba7486787d16616e1ec9d1d22c4548a709926c33c7111219e6e8a307f1ba618748dd25433c7295a1d24686e94a2acd9)
(k 8 28 0xe91ca37c578ed1ba1ba24c738d71661c635c739b2384bf06f9da2bc3e8871561ec448a512e2645b83e89b1127289f1462c4568b31ae1ca7486b9b21ca3b46b9c215e364dd30c3743845496e2cc374bb0e129c588e50a13b43b4518e10dd1565b8e5264749a60ed29c718e51ae1ca5f84997618635ca90bf3643a4718ed14e35c618579a62acad0d31d635c5f9666a81866b8ed0af38c4c8e71621da439d22ac528eb0a71762cc568d71522ac758ed35438c749be0c32b44f9ba384c70dd0dd37c728d71621a6738638719a6768518b715a1c43d9b21c63642c4a114a39c6b8ed3accf))
(br 88
(k 8 16 0x748e10df3b42546c8db1022dc769ba618e50e71ca3ac6f8af15636cd50599a66b85589713a294598d31ae3a4142708e914e3b46f9aa09d0e92bcdf1a60e66a9b61d6394dd2fc394758bf1ce09b3646d8d33b42ac568e71863b4498b73841b65f8ad1ae6a8dd2ec2b46c8e71562bc4c8768e7116264699d21d26d824ceb1d22b4768a91ae6a8769ca384c70429a61e46b8d9074986738699462a42fc4b8870a12bc738d73942944a8a9146758698a91ca364d505595e364dd33c3a4738638639a618e6f8d53b4548dd03a8fe29c6e8449be1ce2744a95234c518549aa30c769d61be29c5b87597e33c5d8c71ae1be528ed1a616e6a8ad364cb)
(br 86
(k 8 25 0x12236c398538991b632c4289d2fc3f8a915e2ec4189714231c618d30c31422ac5289b0c72742bc2bca7176698bf1b274834c9113a25ce70af1a66b86c8b717630c739be08d2bc6d8bb19621c488578e22a4234d70bb37c3546c8cf2dc32c5b8cf39c1e47384e88312213a5b9962ac748d730ce50df1ca36c548d71aa21c748e317e0bf2ac719b21c6659ba18639438cd71b23542bc5999e19e37c728e313e5b8dd0d936c30c738b31b24a8578679a65f85d8d932ce10910a91a6604c70b333c34c811d21025f8599421a631c9b09113633ce30489aa5b85f9c20d32945f89113a394718699be31c1ecd71c23745b9760a12944b97d17e21c3e86c93627c34ca309939c28cd71c6384cb0df1ca18e244d30d3224658e91c2354c30bb36ced)
(br 106
(k 8 17 0x61889196364358e30ab394678678b30bf2ec468dd3a43745f8cb18e244678f20bb2cc6c8ed3ac2bc3a4a71661965b8748cf30c31c768e93ac6f9421162bc508e51da33c708e70bb2fc718d90d91d61c45d8db1a6598718c71662fc679564c86d8bf0d338c384df1da33c33ce509732c2bc4296616e7583ace71ae132718c30c33a45f8cb1ba5d86185999639c5d9b24a82dc950ea156728e116636c2546c8a714a174c318e35c2ace91a61b61b66c8e91a65f85f8b318632c718e91a6374bb27430c30c950b71d4708619a612a678538d32442444199611e37c38caf1563ac618dd0e65d8658eb15e7286e98e35ca9)
(k 8 24 0x2a48d30c4788712e152678b70cb14a2dcbf1c22bc5d8c70618cf1765487297e31cdf1a635c37c7289d11239cdb0cf1c229c5d8a51ae39c598d30e70cb1ae709be30ca102accb1122fc638b73945086f8d7264678728b72743845f92a1ca468bb1ce7182a49515e2ec698c311a19e6f9d60cb394384a90e1274539da19e2fc1965291a29c578b713231c6b8e70a52742845d8c713a4a8ed3a43a4394b70cf2a46d8d70b314a658558af0f62146f98e09137c264c71c236c548cf1ae3a433ce50a116e36ceb1a64e8748eb0a91d65b8951965f9ba1560ea0fa5b8cb19e21cbf1661662dc538df30c33ce11d217e768719ba16629c5f9ae39c698558db1ae30c1865b8971a62ac598953a435c6d87f39425ced0cb1223946b8ed1be38c698eb3747394a16e2ec728c71be3b41564e88510e35c7697e0bf3ac7699e3842ac5f9ba39c990db18633c33ceb1c61367686d94a2ec638659c235c6e8e72a4d9)))))))))))),
(br 105
(br 95
(k 7 17 0x17a3742d4e31b23947685b8d514a2f4bb9622ec2c432cbb1ca24ce90b10b71ae718e91b2394b90dd1266381da6e932244b306d16216e5e8b50bb2a4498b31b25686f8dd1ae31c5a9a216238c758bb1c21ca6c8bd172678618749aa25c598dd1c633c6898a0791ba3648511a2f4408c11522e4db)
(br 87
(k 7 20 0x1622a4e30b70a517a568a3196344e10b51966a8b907196e6b86794e1aa598c907f0c933c33c890a72542dcbb0b738c2d4c739c6c8739b60ee2ec2e4b11a21727184296624c384db37c324688c71ae364c509316a10e4c8e31763746d8cd192364549da17a3446a86895a3243b46a98a35c3545e96218a678374b318e38c768cf1a24386796e36ceb)
(br 103
(k 7 20 0x748e71c2478c51722d45b8e31663ac4388b06d90a364628cd0873045a94e11a2ac748bd2c43543b4b50b12f46083498a32439ccd0bd30c6e9461ce3ac608e11da21c748589c6374628e525c2245e8459ce106758b10e71622cc430e72ac648e118a5283ac6090a2e45685c8ad192738429d217a588e526c2d4628cd0f22f4568eb1b215a608609b614a7085697214a2e4569d239493)
(br 111
(k 6 11 0x658d10cb17a5585d94e1aa5985998a11a5b8e90c91c63945d86894e5c84983f8d12f45d8e5166314ad0d517a3b42ccc51a21a2718e11d226cb1)
(br 102
(k 6 13 0x14e3a4224ed1c6394930fe2cc35438cab18a2e45a8769d2102344559461c65890a17624c5c8a71a238c729ce1821265e4a9176224398d116236c5996e18a3445d8e31ca2cccb0931da38c658a71ca324a5)
(br 86
(k 6 18 0x2f4e1374428c91262c46b86884b97a2dceb16a29c1266a9d21c26c87498a2cc728204bd132224608e91922e43a8b506d29c729ce1aa1d6738459d22a45a8618eb1d24487498a344344dd14e394c7)
(br 71
(k 7 19 0x354708c1192214718cb17218e528498cb2dc31c458b51b638ce70b916e2d4d71ca0ab2d4648a50a52dc638951b63957f0e315239c708d11923046b8324e32ac384748e31121a23a8992dc29cb91ca30c6d0d10a93a4738ab17230439c758c71c65b8739b639431c528e5182648bb23428c5c8d1196364708e52f43645e8e31b6394dd0ab12a35c728bb1ba36c618549d2324ed)
(br 118
(k 6 18 0x6596a35c5d8e50cb2f46d88512a30c4d8b115229c2ac628b309338c264dd0e339ca30b112a14a5a8a918a748c908707d29c234e90e926c598a91b6374c1)
(k 8 17 0x354c516e3246b8951861aa1c626cc70a52145b8618c535d7f19618e738e51fc2ec6d8d91a214a638b11ae2e46484298a0e71c6528b9192344588738b91222c4518738d525c36c6394ebe85a8c535c36cb70d7196548be1c636c548b71a231c6c8bb0e92d46f1f414e1aa4b9b20c713c931ae1c63245c8d539c31c2cce71ae2e424cc51761c639c6a8db1a2314970bc18a7482f8a71262a4d50d539c30436cd525d7d0eb1ce1b45a8ab1c60ab354738be35c3f0d514e38435ceb1761d2354e70d538c36c738c91c235c6892e378e50931d231c38c688b517273874885294344d71ca5b8638d510a35c5b8e51fc8d0598b714a1826b8d11721aa4d8c918628ce71c2394bd0c711238c3145e90618e3a8870e10fe21c5992a35c2a49107736c558e50d51824d84387516e1463f8e5294dd)))))))))
(br 103
(br 96
(k 8 22 0x3942249b132284658ad1923446d88b14e1922ac5a8a53b417a4d8d916a354688951462c4568bf1f42fc648d711a0920757d08517c2944b91607726c529427482a8e933616e29c0f8330821685b1265cc2145a8d21aec08538b11f42d43687d2fc76829ce9126529d61d235c6d99a0993ac538ed0a73a42d45393e1da448d91a212a4d8bf1761d2668ad2e41362dcd71aa3446c95e09b284588ad08e1bc31c7d16a0de25caf1d612e5f8d538c2b41e4a52fe3346a85697e32432c950a52c42bc6a8ad12a6b84996e708df)
(br 87
(k 8 19 0x7d1aa254428ad14e1b2355870e71c65a8568c919a2146d8ab1762e46a93615a2c45a8d5172688294eb1aa628568d530c70828cc91c62ac61895176172314eb03a95a6d8d90d9384df0c917228c758e30fe22c2e49504327c529960a5384688bb146224384eb1621c22c4e31925b85c8e31ba196728a71c233438cd51b62cc394c91b25085a8dd1a23543c8bd1623345c8a71563842ec648db1a2384df1b215a324618b11c2354e705c9be254658e73ac99)
(br 69
(k 7 17 0x1aa3a4728639b61e46587290218e688728a11ba1e45a8bd10e2fc990e92c45c8e10c31463a428c749792f439c749361d23f85a8e9344284c51c20ee32cb71da758518cb1aa1aa508519a222428c6a91a1465e8771726c828cb50b531c708dd162354e319a17a39c708d91a21761e44a972334df)
(br 114
(k 6 15 0x1922ec6d86498a1965686d96a1ce4485a8ad1ce6c89b0cb15a334529862fc2cc618b71127485b8ad16a324d10db19221c568b51b239c2fccd04d96e2d4d1196508eb)
(br 93
(k 6 16 0x1ba3c8890e21fc5c8ad1c22d4438b71be30c16a3c8e109f0b72f46a86f97230c588a30b9284598ed16a33aea1d64d8468bd19239c568ed16a21421c739b21ce6f8d519a2dc99)
(br 60
(k 6 18 0xcb2e4708ad17a324df1d219a758ed0b91aa32c5a8b115a2ccd907f0ee314588a51aa35c9b0711b638c708d1142324558c5162364658ad25c14e628bd17e38c688e91662b4558b51be354768c91ba518c7)
(br 77
(k 1 0 0x0)
(br 51
(k 8 21 0x324cd264538ad1560924f88d11e0b73ac388e11962ac1c4df0cb10cbd8611a24b8c30b90df1d2758669c23746a8ad09f2f4688c51cc214658ab0c25ec5994215a3846886d1863342f4df1aa32cd90ad18611a538ab0ab12a4f8b30b11664386c926186354748b71ba384a131c38c658cd1aa1322e4759be36c7696a17a29c4c8cd0c71863aca10cd18a1c4408d11964284295a19231cab0a71be5986f8cb15a6c82dceb1723b4658db2d5870c711a11e558df05998e4a85599a1ce214bd8d9264172218d91a23a4c98c727c2dc31ca113e75836cdf19a5a8fe1d63446e873af661c1fd990da0fe29ccd1da1d66286696e18e2c46c8ad30c3ac478d1166354768e72d4a3)
(k 7 21 0x3acb91be3746a8c50cb324748d10971c4214890559be4c8718c214e2ac398b30febd84c8ad3645086c8eb1c23a4234c931c29c31c9511a2e4448990b925c5f8da1ce5184f8284b315635c648fe2dc254a718e1c22846d0e728ccd0689d638c618890d72e42ac7b1b63b4b5)))))))))
(br 101
(br 85
(k 7 17 0x304708e918638c30c304dd13a2e45f82c9da6c85f9aa35c3b4488c72d429c378c30fe2b42946191a2bc254608933b4324c50ed1b65a8b71ae7287284897a2a46d8e117e36420c3a9a20a73846c93e12a5c8729c66f82a4e50a73445b8d91720c52343f87b1a223c638bf3a43a49f1aa0e12346a89f36c30cb51ae38ccd051aea1c6244cd1ca1262243687d1066085a9be264e7)
(br 115
(k 7 22 0x5a85a9322cc618a314e3141224e8872b42444490211e6485a94a2fce50a52ec5c89f0bb14e116518ed0872e45684896a1da528c930424c244a71762b4479d613a24c2dcd10bb314478b50c129c618e53342e45d8a7097314758db1c26f8528a315a71825cc517e28c6e8cd15a38c6085f93e1ca3b46094a1222344f8e3126388b71b63ac7084a8b5344c7)
(br 99
(k 7 19 0x9508b18a3944e8891aa498d11ba38c608db1c21b6142758dd1ae384bd0d517a1ec4395a1aa5783a4b51ba3ac548cd1c25b85b8bd1be38c6c8e918238429c548e12fc2f4569ae4f8728c116e35425ced14e2d4668d91ae384a5)
(br 111
(k 7 20 0x2342f4bf0e624c2e4eb0bd2d45787d19a3641263d992192688d70b90773444a8bb38462823cc91c213a5f8c519a2ccdb05c97a2a4e305e9522d4508409462bc2443188d0de5987305eafa478548950b92745087285516a488bf09d2bc668f6152718eb30c2ccdd0c31761da628628de0fa234668ee166384970b31d4244870c395e6e85994e35c9f)
(br 107
(k 5 12 0x6c8c507f2e45d8950c93ac568cd17a1b272836c8d1c2608528529862dc6a8bd18236cb5)
(br 96
(k 5 12 0x5f8e30a91d62fce513e3445a84f8439c636c728d13b4648758a516a21c284ed1b6344bd0eb29c384dd)
(br 93
(k 6 16 0x1ca2fc708ad0913545c87098a18a468629da1ca3547b0bf1da718628e53243a47597a1aa38c748e10972f47693e1c216a2943b9d220c448a91aa38c4c8c91da5b8dd)
(k 8 21 0xb917e354628e104b9c25687498610e648628e91926e9b22bc2f42a4bf12a14a748db05094a3449709721c598568b3234628b70971e4274344af1661d25e9920ed2cc4e83989d2341662245788b10e2d8471062f820c9d2042447b0832947185799214a3787183194a5f986728648bf1662542b422cbd21c2e45688d0fe4b84a93a23c24c7189d2dc2cc618b717e274a70d52bc2645385793a364598c30b32dcdd1da7582bce11d63946c8d117e14a27ce90c52a42a4db1aa0d13a4498db2cc35429ceb1ca314c309f2e42342cc4b9d61d24a8c50b32e46a8db1c21aa2cc3d86d2a4314a50953444c96e38ccd0d516e3b42441dc3d9861266a8b71d6186284af0a114e529ca2e4314769b21d66685e9a20be13a4687f19a2ea478bd08f30c769d236cb5))))))))
(br 99
(br 113
(k 7 17 0x830de568e916a15a3041bcc516a26ce71c211a11a22cc11b22d4708a918a528608ad1d21bcc908b0d72a44d8e136c384d10e90fa274479861866f86083999221c304a50e730c758418e72bc708d12dc3a4284c516e36c2dcc90b70a5314710b72f42dc9b0d937c324d10df30c930c117a344ed)
(br 117
(k 7 19 0xe91ce36c648d113e2ec3445898608e5b87494e18a35ca50911761cc2eca110a0e6498a70b31924a86d8c5192528428ad12a2343b84994a2fc3e8688b139c314748dd1ce5086481f20c224344d51663a46492233aea12a2c437ce70b12d46889b17e1aa528d71b615a648a70e72dc6e9163063544985915219cbd06a9a21f45e88b14e314324b72bc768e1)
(br 109
(k 5 12 0xdf24c37c5b906162374c318229c39cc90e7364324e905b9ce3747484a8fe2fc4d8cd224548e1)
(br 84
(k 4 12 0x6a8d90673a44e8769ba304648d11ae2d44f8e1)
(br 97
(k 6 16 0x2dc6f8769ae26c5685b96627c6e86f9b23542f44e84a992354a112239420c768b710229c23cc909108d3246712a394e91c216e16e728e11aa284d1)
(k 8 22 0xa30e22346e8e51be3545389d1ae2c439c6f8b72ac1925b88b19a1bc3e8b518a2fc728d51da284890e51ce3b46e9260bd374394ed1362fc3b4d50b71ca648d71be6086e8458a339c26cdf1ae3b46a8588531ec3b4738df1ae29cab0649be39d7304097e354284c905f9ce3a8729ae2c4769266886b8d51a23b4738338c91aa294688e70a53b43b4738bf1ae58aea1ce37c37c9b1a2609b212210a24cd710e1622fce70d522c234a119a1ce5b8588c115a2ac2345694e648468d719a5a9d23843a439c748ce1d24e8830a11ba294e50e932439c488ed17e35c6a8a5192374668b518a398738bd1ae2b4648d52c4709761ca3b45b8a11be2c428ce717610e1222c48d0b7284728d514e35ce914a1d235c688c512e39cd90e716e3542dce914e294344e5324b3))))))
(br 97
(br 111
(k 8 23 0xcd1ce3a40bf274738e517611a768e91ae2f87f0cabe87713e1ce314478739323b4284c9072916284488d91625e97219a39454841972364648409361026285d9ce35c748f61621366c8af1062644f8429ae24cdd0951220bb2d4a11521c44f8bb9ca1f4748589ba1062f45589f1422dcb938c2e45685a9761424e8cd0992ac628d91d21c639c748c52c43b46c8e918a4085d8e30fe4785888b374730771ca1b26b8e716e3b46e8cd98a3a422cb90e91724087494216e3142e57d1d21c46e96216e2d4cd2cc214508af1b2136548579561925d84a8792f42546b883192364930af1da2d4813541425487f0ca2344a84088f1663d9b618a2d46d8b11da38c3b45d9722fc7485895a13a1623c8b91aa3a4a90c51fceb)
(br 117
(k 7 23 0x6c85d9aa2642dca516a1b26e8b117e1ba598598b73342d49f0b72743146a8cd22c2dc6a8a70b7334589263b4384628d52b427cb905795a6d8578d50992b4768cd13a688628dd13a1b2528cd16e3b47f0a71d2364628db0fe3b44e95217e718e7)
(k 8 27 0x29c579aa2a44d88f0db2dc588990ed384558d11ba38c7399a0cd39c7f06695e3745a8a92ea1e4338d52ec3b4548b31422f45f8c5132344708ad16a38c7393a35c19a708448dd3b4738bd1d23546b9461dc1da669222e445819c6e9d226c598449aa3140e91fcdd11a2d46a8d71dc6686e8c529c438bf0ab1222c45a8bd1ae3446e8cd17e4789d19224c6d85a8d5172708e73641a2384b70b71ec3989113a11a2046b8b92b41e45c87b102172ca8d73162f42f47328c1b656867346164bb86f0ca1ec4291219252824c738b72745985991a2242ccaf09b2944f8bd19a4c85789938c364648d710e6fc3b4751222344d81d1660cc718cd14e558528990fe38c224bd17e2b4688c93a4e5)))
(br 95
(br 109
(k 6 15 0xd923438cc10a117a374578d92a44d8d11da2dc364a706b86f2a45384096e344769d63142c4688ad1d2314438d51526f8e1)
(k 8 24 0x3b4df099156244548e514237ca31d623c568c518219a3b4508a915a304499d20ab1ce6c8b91827186285d8b93b4738e329413e718b91563a4d70d913630452889102182728378a72a4364710fa1b24584c9660e27186c9da1d2394c5374204728a91da17237c930b929c6b8499c61ca4f84098a112559c20dd3046f86f95a1be768e91c21b2304d70c1294284b518a5887285c92639c6f8ed0eb1ca35ce90e51da39ce10dd1ce3ace30e91be214c51425b85188f0e21ec4489b1262cc5c8ab0d938c5a86e9ca35c748b71ce3841c25c8a31c639c7587b0b92ac1ec5883a956258719263a42acb737c5097a19a3a4264af1b2041956438a70a72e46b8b518a172478b737c6e822c3f8a339c6f98213229c6e8e91da759a213e14e1562dc3c9ca70826ce52f4628b30e5166264bb1da10e1224f8df1ce6c8428e53a4126264df344d5))
(br 93
(k 8 21 0x2d4758c50d93b4578c116e15a28c438ab1d223c364af1820ab304bd0bd2dc5a9c210a2bc5c8ed14a2f4748b33946f8708ed1b229c748a515e18a3847687b15e7285c85c91e29c3797d16e3847685f1363a4df324314719ce1c6142234e5172314304ed1921926f87685696e758758df39cdb1ba0c93b45b8b11723ac628e11b239c6e8e31b616e314738b91b2374598e32bc29c324418a313e1dc578e73b45c89516636c6e8e33045a99a0c52bc6c8cd16a27c558db0c93942ac25caf16a36c3d9c61d61fc5a8911362ac668c93a41cc62846906362598e939c6e9aa1b22f45c8dd0449827386a98a2ac5a8539b611e09b39d7916a588738eb1c65b8738c11ba21c568b73842dced0e137cd7)
(br 91
(br 102
(k 7 23 0x11a2643a4b91c229c3d89d1823242ccdd0c935c384ed162498db14a34435c598db1a22044c8689ca2e4418b50a71b635c769d61ae6e8ab1460dd1e4df21424c324ed1be394688db27c6a826ce509923c538d71aa3b464860962738394991b637436ce114a2c46b876992354af0ed1c224c748a71be35ca9)
(k 8 20 0xc50c52c4768dd1ae3a4718578b91ba31a558548ea22c629a23846d8e737c6a86a8db0ea27c648d11722ac508a71ba14608ac28a70a32f4718db0dd344529da177384b51ae106374648e10c938c38cb11ae738df3040569527087935476899146142628e30e11c65c8e716637426c6a8e117a27c354a3166234718e71be36cc10d52bc7484784c9ce2e44385683a9ba21c830de1e45784d9022845a85991a14239ca71da16a6a9a27287086292a27c598e30af3243249d16a3b43244a89f37c354dd0e11da3746f98218a1366a8e32b437ce70c51260da4e8b51822042747393e0b2538b31da6b86f8ed11226c304b914e204db0d73a4eb))
(br 89
(k 8 24 0x11a26c718993ac768759be1be6b8e90dd3943a45e85c9ae39c6a8eb0bd2acd90538d93a4718df1ca39cb50ad1ae5486a9b61da29c728d909b244568af16a2f46a820cd514e3747687d3ac3645e8db35c354e31be608758e91062bc5c8749ba2d4558759ce3b437cdb3142944f8a31d62bc7297b0fa2d4538c515215e608529ba35c558b10549826d83c8671ae374749be38c2545581eced284294db06f3a4d533414e7285e9d63146c828ceb39c5486a8439821526c8738c12144589112e112728539d2768538ed35cc906e8af18a354eb1622ac29c6a9d236427ce50eb0eb28c729ce19a304568e535cd1)
(br 87
(k 8 19 0xb51c22e45385c8cd17a28453899394394609b632436c609ba3143546b8e30c92e4628538831c62d46a8bd1ae3142046a8b93243548b3442d45e89f38413e1ccc936cdf1b20cd28c688d50d11aa728df1c636c28c718d507b1466686a9ba1724f8518cd26c374c909f1ba708df3046c9da19219a688538891da6089b156384264569ca182254b11b615a718df39c2b4688688c91be5e8689ce29426cd50db29c7683f8df1363b46d9ba28439c6a96238c6c8769ae17a708528b109936c3e8b91ae1ae354a719237c768538d71a24d8e31c2608518519923546e8891723647686c8ee14624ce1314eb)
(br 107
(k 8 19 0x490d91ca5e85895a36c6e88b0e51b617a4593a1d42d4c519a182528529c60e33143a4eb1be374568b91ca3b42c4b50e333473873982354a30419b23746f8ad1d23546486c8b91ca498d11ce1b25e8db0e90e92c44e8eb1463945c826ce91ce6c8db19237cc127c3a42f47296a28c4d8eb1c217a6a8ed19a38c37cc91b6344970e70c12f43a4d919224c304a30e73ac6d8cd0e93447084e8ad31417c3a8cd15a3446d97253838cdf1a2394668b118a324ab)
(br 109
(k 6 16 0x2c46a86a99a2e47486a8df1322c45c8e91da608568e71ba2f439ce51721fc588d10d93a47582849d37c394d529c2b43a4d91ca37c6a8628d517a39c6e9921be314759621be6693614e374768d50c5394304cd1ce37cab)
(k 8 20 0x1f4628ad1da1da5a8cd1d21aa364708e92c42d4bd0b117a204668d522c2f47688312a3845a8852e43647490e1da2e4688689d61726c8ad0d12d46e86a99a3a4a70608d5172518c516221c37ce116a14e4f85c8df14675827c438e1304569831323145c8ed16a4984f9d2738648df18a17a2a4688c53745a8ed1ce354438b938c37428ce71ca344708d51da1422f4688931b239c1b4354a717239ce11c66f85c8a71da2b46684f9ce758e923c38c628b51aa1aa728719ba1c6324ed05198227c588e339c37c539d61c627ce91a24b87185a97a19a5886f9b21be1be5e86f99a708719aa2943445e8e13746486c98a1c62e4649ca1be7685a8718ce1626f8e539c37c668a517a354688e11922e45498217a29c768b93a4ab0df1b21be23c4b889146294548e1334354b509d13e29c668d91c2648b91822f4324669d61d6728559da3a42f46a8dd1923145c8e738c9b))))))))))))),
(br 108
(br 90
(k 8 30 0x16e3ac354728dd0de1dc768c934c7385b9ae2244c8e30eb33c23c598eb1065f84c96236c23c5b8eb1b63846487f2b4468a90cf0679664392a08f294549961d23b46e8e31ce3845885291a5d8c30ed1c62cc4a85f2fa1aa344870ed294648c51ce162668e10a52ec758a9186498588e516e38c6e8bb1522cc758db18639cab0d50bd2dc35476b021c6398dd19a2cc758478d51ca698768fe1da5d8bf15230c6d8e726c3b42e4e917a38473819e398c5142609ae1a6408bb0e72dc0e55fc5d1da1dc7087d1ce528dd09915a558c31d62a46d93e1ae0d335ce917e156768529763345c8699663743a4cb093324678eb0eb1ae2e46698a2a46d94e14e24c4a8b114238c628bd1a23744f8e91da13638cbf1c236c7385b9ae18a2f4b30cb16e6786a8b71d23b47187197e39c6b8688a12cc6d8314e51da558599c2278c30e919633cb91a61fc9d)
(br 104
(k 7 18 0x13639c35c668e72dc34c738db27436c5f8e718e2ec599721b64a84d8cd0753744a89d1a62e4b10cf13a374758e71ae5485c8499ba3ac728cf2b4618768c717e3742646684e936224398b937c2c4e318a34c598eb0df1c63b44a92230c739560c335c35ce31723ac4685b99a31c32ced1ce19630ce52942dc6f8cd1ba16e768bf19e39c2ec5b98a19e7286998e30ca1)
(br 84
(k 7 22 0xb91da2ac6484f9c221c5f8dd1ce30c6b8718598ed3845889b0e32ac5f8e918639c39c39cad16e50836c4f851384c884b0cf1c25085d91a1423786d89b2fc2fcc908d17e4386f95631413e708c9294738c319c6b84d8bf1062ac749baba8678b91d238c558cb1c2374738d50ab14239cc51ae196354c909f1c25e827ce117e21c5385f93617e558dd18a354738d70a715664aea30c9d)
(br 93
(k 6 13 0xeb172354668758cd2dc3acbf0cb1722b4e118639c3ac738e11866b86b8cd1d639c6199e374294294ab19229c668bf1ce374ed)
(br 78
(k 8 28 0x6b8c113e37c588ed0b133c33cb90e915637cbd0cf1ae478d31aa0d536c699360b1374568e51da33c6a88b0fa162758559823845286f97223c2e46e8ab31437c4599234ccb0e119e35c4c83d97a2ac628d51d634cb31ce2ee27c314790ea1f4378a516237c7286b9d22845688918238c768ab17a15a6a8b90651721e4cb0eb1724d8d31ce5b83947196e3ac354ad1da0b73accf1ce1be3ac2dce30873246a8e71ca3e8739360df20cb907111a26c6f9b61d638c608b71ca3b4ab1a65f8c3)
(br 86
(k 7 21 0xfe1c46d97e2dc38cc519a2cc36c1e46d97e314df0e332c5c8cf0a5172728e90e91ca6985b88f1262445c89b10e2fcd51ce14e3146f8e73243242acc719639c5f8d337423c6789f18a394739c213e2fc1e4b70fe1aa1325b8bf1d22c46489514a458e709936ceb)
(br 88
(k 6 16 0x5089f1da35c3341d4ab1c66586f98224c34c668d71425b83e9aa1ca384cf0ab0a738c758bf19e3946b9ba1aa37c598831a62dc728731423ac678e11ba5c86584998e1da5b8b3136748c3)
(br 82
(k 7 19 0x12a598e90e91b63b46f8931561ca4d982136304cb0a70e12ac5e8709b663827c749be36c728c71a63acb90e91d624c3f8db1ae2cc328df1aa12636cc708d13e5386d8ee2ac27ce3314738758ed0eb35c3ac7198a1da508759721223ace91ce5b8c3)
(k 8 23 0xed0429ae5b8d31d21362fccd1ba33c264cb09b31c26c6b8cb304648e718a13616e6086097e33c648c50e922c3d9420c52dc728e71aa3345e91e16e334768dd1ce234648c118a3846a9260aa2f47284298238c5f8718e91ca2846b8df1da5b8284b71823843598a39c9f0c11c23546288f126264658e31ce35c6492a0b93545b8cf14235c264e90a1384738c50d532435c748ed1ca3846485f8df3041dcc51ce4986b97a1ae3a4768e112a3147393e598c306f9323a4608e50a1254254cb0ed2cc2646f96e17e234c90b91ae1a63949f1b6324c50831163a44d8db1923747597a1ba3ac31c5b9da33c6b86f9922f47199a30c7394e0bf38c304658b718a728e118e16e3044f85b90e1325f8c918e7684d88f0b72444f8dd1722346097a18a334758d31b6264950e316e3b46e8850912f4df1ce30cab)))))))))
(br 104
(br 90
(k 7 24 0x5b98e39c5f87191e28c658d717a354708db11a1122cc438bd17e324528a115a24c3a8e3162374708c51b6698598c910660c4586f0d524c588dd1360dd20c2c96e2e4e50d31c25486a8a117a32c5f8dd1b65d86088312a21c6a8ad19236ceb05296e38c4e8d51ce3045687f1ae7485b8eb1ba2945f8d71c631ccd)
(br 102
(k 6 19 0x2dc698b115231c5f85894214a6585683a89537c708eb14a38cab17117e3843d8cb10e38c990e50792ac31ce70e52e4548e914a2cc708eb1da1ce3f85e97e36c7193617e3045b8449ce32c6f8e315a1966394630c3b4bb)
(br 114
(k 7 20 0x15a0a133ca30c71dc418e91da21c478519be24c758e71ae1aa37c678d711e21c568b90b9384758dd2ec1da608c932c2146e8e71d63246096608f39c658678dd18e3b4a110e5b8648c70bb384768d51962543b4589ae33c324a516e14a102294cf0cf20c294638e62dc294448cf264a10e11922cc5b9ce578c3)
(br 105
(k 6 14 0x17e294658b11721966386595a15a458748e71ae374284bd0de2b4b70c115a314b30244d72f43b88d0ad254528e31962c46495630c2fc6b87d09138c5e8c714a3246d8e7186314af)
(k 8 28 0xa932c21cbd15e15ec286e8ae24c5085689119210e2acbf1941d41d4bf1222b4508439622342c4990b1374718db2540752fc1ccb12ac6788d1b66a8184ab11a3745f96e0d528cc50d51c62ac4687f35c749be1c21c2579930922843a8c516e11e2bcd718633c658db1da3a46e87913a5d8384648c515a2dc408b91aa33c6d8e31963b4af186374468e71465d43390a2cc458a505595e2e4528ad12a3546d8cf1c63a4618d717e3740f2518930ea1462247689313a3149110a17e4a8519961426b85f9d2738df30421c5d8c91aa2f4718db0872ac21cdd1862cc7685e887077284bf08b13a2146a8c11262e44d8cf39ceb0d71da1667583395614632ce71c22fc15635ced16e38c708ad2bc28c6b8ad19233c5f8569d62c4709161d6384b9065aea22c5b8ad3743746f8890cb39c2bc559322cc5c8e10e13247193a0cb2ac2ac6495a35c528b715e2fc5894230cc7)))))
(br 106
(br 100
(k 6 15 0xe517e1ca5d8c11a6428ad1861ae6582b4cb1ba2645f8e91da30c870e51da3a4a70e91da2b4628a72cc1ec5d9710d634c658ab1723046e8c315a57829cd31d63345f9ce0cb394758c71761d6548ed1be30c93)
(br 116
(k 7 22 0x2fcbd1b62ec628cf18e17a5385389b23cc08ed11621c528b30a717e35c598e518f166638729361a6758639522ec850cf17e36c5d8bd1ae31c5b0bb0b531c7285a9d618e64ca91da498758d318e2cc9d0d339c34c2546289b2c40e8330b61a640869b020f23d8911c608d31c8b176578c3)
(br 97
(k 1 0 0x0)
(br 92
(k 7 18 0x3844287311626c39cc10df2bc37cb31c636c5a8cb15a14e2dc4b87919e2bc5489509137c33cad16a38c6e8bf34c2f4224e71da38ccd0c115e25c6682acaf37c5a86f9c632c3e8dd2ec2bc18cbb1c636c2bcb70df3845a8790db2f4e5)
(br 84
(k 6 16 0xf21c6438e70753146e8598dd18a2e8558875fc678598d30af2dc2bcc51964a86e8e11be588bd8df18a2dc558e313632c678dd2ec38424c4b88f10e264eb17638cad0e31d62ecb50b33b439c768e3166668d7)
(k 8 22 0x394538698e51be35c678bf17a1ca5792217a2b43c8b717e2949b0911ca3b4629022d42dc738d71da1c45f8cd16a2f46295617a13a31ca710234c4a8cd18a2b45287936c36c738e51da33c6b9320611b633c498a718a738cd1da274578c716a59836ce51ce374498b32ec1ca5b8b513216a1e4bb0871561ba4a8cf16a5782bcb514a4085a95a314e30c50638ab2f4ad0bd21c538d719a18a4a8ed08919a264b303c97a0ee498c509d2ccbb3ac12e2acbd15a33c528b513a38c2b4698bf2cc629c204997e4a8a50fa334638cf1a617e6d8ad1d62dc6e84a8ab1b6374cb0eb35c2ac6b8df16e33c529c212632ced0579a617a7598a1363ac498e116e33cb32c433c4c8ab16638c5e85e8d21d62f43ac9514a204768fa1ae176678bd1dc1c44a8771125b8698bd17e6d85e9ba1c634cc50bb0dd2f4628ed39c3b4738cf1c6374af0e50e50e61fc5a9362ec758df15e17a6e86f96614e718e724cc1))))))
(br 102
(br 93
(k 5 19 0xa13b47088f15a17a53853992254598b917e32c718629b61d2678d71ba608c3)
(br 96
(k 7 19 0xe71d61ca658df11235c5f86484d9ca598708bd1ae39cb70b71a632c6b8df2c439c588d728c24c728cb16e37c9508d15237cdb0b11a637c4c8e10a32dc5c8d733c0f24d8749a62cc438df1ce768e30a10ee27c658a311e38c558769b637c24cb30930ed2cc6f8cf2446b81dc6f92635c5289f2dcc503a8ab0a928c758cb39c6e8bf09333c6b8df07519635c6f9a61a6768b31c6538c3)
(br 118
(k 6 16 0x6f9a61423d89b10631c598b9073972518b70a116e1e4284b30c534c639d238c6183c8851466d8478a514636c619c20a716632470aea1be6d8e518638c91)
(k 8 25 0x74824cb32dc4c8539962945f87597a1d26f8749ce31c1d2548599723accf0cb0c739cab0c51666b8374df17a2d46b8c7156588658eb36c718f218e33c5981e49314239c5f8549962f4639d22c432c6e8e717e2246789914626c749be1626b85b87f11218c498c50792043a4cf09914e4a8b10e911229c588bd1ae599d616627c338eb36c71b0e0bf3a427ccb14e1422945398a1965583144d8a13a4448a717a31c558bf2cc3a4cf0b92c46b86f9b638d750db17a314448bf1d638c598b90b30fa264629d22c429c6295a1d22445983487932c4c8b11d65b9ca0a93a4628e50993746b8ab1c619e29c728e339c5e8538c517a394719960893a46e8e528438c729620a12ccdb34c1266f8d30931ce38c598eb2b437c8506728c35c558eb1ce34c991d21d23ac6d8b12d4c90d315632c678bf04299e5b86990211236cbd0ab16a2fc408951a62c4549261d224c5198a1921125e91e17e2b4e51c6708c3))))
(br 100
(br 97
(k 1 0 0x0)
(br 118
(k 6 14 0xa716a21c7389f1c2394126509be1ce33c628af11625c4a8df34c24cb10cf1be3a46e97614e2d44989713e2ece30e51a61dc4b8931c6558bf)
(br 105
(k 6 24 0x18e25c348b918a3844f8ab1625684c97a2844287111a21c6787b12219e39c5e8d71626087704f9c63145e8e532c1327395e0b933c3d8a511e2f4df)
(br 98
(k 6 23 0x1ca244cb15635c418e11b61e44587115e24c5d8850cb1c235ca30e33a4528b315a2a435ceb0a30912f4408d719e3a42a4cb1b62ec24c5184927cdf)
(br 84
(k 5 12 0x14e182738af1b63745d8e10a719e294408e117e2b46e9be35c182248751c62cc638d73ac19cb5)
(br 112
(k 5 14 0xdf1762fc4a8dd1ce1463ac4c89d14a2d42fcab17239c2ac51966728d71b617637ccf)
(br 111
(k 7 20 0x13e29c490af33c728c7102196df86583a1cc11e6a4490cf2b42c4cb14a6d86d9063a4124538a52ec51829cdb19635c6e8e95f429c2f4ad1ba3a45f0db19e1b6658eb17a2ec6b8e91d42fc7486599e4985787313a204518dd1d235c3a4b90e931ca1)
(k 8 20 0x1ba3ac598c706b36c748638e71d63a4890a31261962b44b93e2ace305f9ca588738638e907732c679ca35c31c6d9d62ec990e709f32c6f05e8bf13e72832c749ca578ad12a1c64e8738af19e2cc6b8679d260833ce931c1ca5f8b10a338c638b90e92f4568ab16632c678749ae36c711765386b8cf1d61ce2f4679ca1b62f49d0eb07d3947387299e17a33c74b2a28c5518e19617a31ce91ce2b46d95e1d64f8658ab19e28c588b91661ca748c70c735c39ceb1b61d27187289319e2c4598a30e53046b8eb18e38c6daf20e73049f18c3a4394e719e35c558eb1b63882cc529ca5d96a1d215e738b10b133c6e8e306f1c65d8c10e706f3a4c70c73ac126728639d21663a45f8cb39c39ceb22c1ce32c74887394a707485e996304e513e2e4638eb2d414a608eb36c8d))))))))
(br 98
(br 97
(k 1 0 0x0)
(br 116
(k 6 17 0x39c579962cc718b910628c6d89b1c213e29c498e71c66085394a1666e8589d615e3ac6e9ca13e31c658af1d62e4d3)
(br 105
(k 6 15 0x1eced1c65c46b88b12e1ac5e84884896235c6e8a732c6d8768bd1665c4678db1ae6f819c9316a29c790cf1d6568e5)
(br 89
(k 5 9 0xdd1d63b4678db1ce1222a4528ed0ea2c42c4dd0e736cdf)
(br 84
(k 5 15 0xc70cb39c558a716230439cdb1da2bc32c39cdb0b92ec589be15e3b4cf0df18e7586f9ba35c19cb5)
(br 113
(k 6 14 0x32c5b98e35c568851721d4588951831621c45088f15a2f4429d614222c5c9760bd284558dd1d62e4e50a315a3b45c8751ca39cc1)
(k 8 18 0xc71ca508c10c139c578df05b92219635cb88b72c4558578ab3042ac394cb284304758d722c2f4738dd2ec39c35ce119e3b46e86596e1ba214738ed1561da394758e128435c728df1d6588c6bc91211a37c758759ba1ba5e87599e3b416e156569d62bcd70ed2c41ce33cc11622542eceb0c132ce124c39427c738db10e608cf1ba15e638eb09b37c18e658eb1be3483b4739960cb31cdb1d61d66f8588eb0db1d639c9b165730cb1833ac708709821d6589261ce3846b82dc5d9c235c4d9821966e8cf1be448738738739ca36cc11ba33c638609d618236c8f0bd37c7920c2dc658708a51626b8ab17a3b4304578e139436c7699e0ad35c3b86513629c5888517a25c769d61ae3b44d8cf12e244c38b11ca2745d8db15e6f946182106758ab10e2c46f8678df2444f83a8b11ce384cb0cb36c32c6d88f15629c6e97619625c708708ed3ac2ac758831da384e528cb9)))))))
(br 96
(br 110
(k 7 17 0x588eb0b132c6b8d318616235cb7093204428558b70a73ac748d715e30c24cd32f429c3b8af1322ac5e8b71c235c5f8d3186598448a91c22cc4d8593061463c8e91a62c4ed0770b321c4689912a2c4658d71866d80c65389928c4d84f0c22042cc5589b2d4c68538991122fcc688d126bd82aca11ce2dd930d696e42853922728df)
(br 107
(k 7 16 0xe936c30c9f0b12cc5b89910216a36c4c85896634c5b8ad3ac2945b8b118633ca70c32740fe748a716630c658d32f413e698a315e2f4619ce0a539c538cf0a32dc588c32ec3ac6d8bb14630ce50af1761866789d1ca708df)
(k 8 22 0x8f0fa26424ca90a92b47684394a2d4e709328423cb908708d394ab0bb14e2745e8ad27c3b4b115e0a5394458a710232c4c87291a21c768429722d40d64a8a514e32c5a88d1723b4eb0bf0bf3ac2fcb1136234749c60ca15a5a95e678b30850a13b44a887106196558508ab14a578bf13a1525685797a394db0b517e10a2f4ad13a1c652838c9310222c4f86593a2ac5e9ce1ce4a82ece91962cced04989f64c7385c97e1362f8950bb5f43a82ec932cc39ca339423c7187197e2c4528bb1522245e82f4833b45c85e9665b82147730a0ca4f89517e2dc214b133ce118637c2dc294cf16a3a46d8751662f42ac478479b63a4598873b46f8748a52b42946f92a17a27c27ced1523a4e7024c9f39c678ed0ed2d4548b915a37c5994e30cd3)))
(br 94
(k 8 24 0x38c2b4e70db0c739c4b94611636c519d61c65b87905c8ab16e2945788f38c508e70ab14224c5c89d3ac5d9be1c6768758bb3a437c498b71562845489713622c4e85b9ca3ac4f8bb14a708b50b910e3b4538b715a1f45d8a509b16e728b50e53a42a43f83e94e1162e4c710237c769d614a2dc5a8c72ac394db05d9be709961b61b67596607919c5a83c8b51121dc5f8ab1c639c8b2ea1cc22c9110a25c548b715e1b615a758b91c26383c96607d28c2a86312e29c7588115a3a42144089316622cb70e92d4e537461832cbb1862ac488af18e186568e71c6274748b70ad0e32ac2accb1062cc618e937cd70308dd1122e425c9310a2bc708c317e35c588e52b45a88d0931ae3747296e15627c5b8dd0793ac478a5172394cb0ad1da384728b11861561eccb08920c2c4bf37cd3)
(br 92
(k 8 24 0x759be0339be659c62d432caf0cb2dc5386f9c23a46d8b3055922284578bf0ea39c4d88f1162d4658ad0872cc758e91b6698568bf3743747485f9c6176708b316a264e50df12e196558a70c21cc4584b9461d47289b1663a4738b51523846e8db3b439421cdf10634c6d8951462c420c468b514e34c7188117e394569d21d236c719d62cc28cdd03a48d32c4b8dd15e768e131c618698dd0a918e7487496215a708db08f13236c568e91ba5d827cdf32c5a8428b112a10a6f84599614a3e8528e714e4e84689b2dc274bb16a758c317e3b4cf)
(br 90
(k 7 22 0x31c738e10dd0b138c738b319e35c14235ccb07513e4c9da29cd30a11ae142678bf1562cc588dd1c630ce51b612a14239c22ccb1322744999e27c6e8458e71ae33cc71da38433c519c636c598c33ac2dc528af14e1fc3984a9a63ac7386587f35c34ced09d15a2845784686b0b1142498ad34c7587d03f96225c479ae29cc7035ca71ce638ed1ca4f8b30a52ec718e11ba36c619d20529d22dc659a63ac708db18635ca9)
(br 110
(k 7 22 0x12a29c394cf1462cc6b8e704f9d6384c706f8e11d23ac3ac8111633ccb1da38c598d70c715e6d8d32745f85b85397e31c678951b61b6518df1d235ca90e516636c538759961666b8e90eb3847195a09f0e2234cb12a1fc3288113a22c4b81fccb09312a438df14225ceb15236c728b70a333c598d71da588c3)
(k 8 24 0xcb2544e8d71262147689714a2ac37c768ab31c56835ccb1d62b4d30eb36c5986d8ed1be5d8758df2fc6186396e2bcb10af1ce3ac428738bf23439c5f9a61a6528c31ae1a60a72644f98e26c6d8a51d635c598c32b433c639da0e731c768738a134c6b8b3186294950c70832bc1d64e84e98e34c5999e1c65f86795a0d311a638a519e2cc5b9ae18e11a658a93b461962142214738e319630cbb3a419e106568a736c5b8348e71b62342b4cf32c2eced0ad2cc2ac569c60a52ec6d8e335c5f8c31d614a30ce90e90d7264538b70cf17e294758a71564d85f9be18e76962728394ad142254748718d71ca2ecb71ce3b4284569be36c3ac2145789337c37c8d1ce3947697e09d2bc568d71ce3b4cb0a91962b42fc589a61a6214af11a15a2ec204569662dc478951966f99e30ce1)))))))))))),
(br 109
(br 91
(k 8 25 0x619ca334548658e131c27c53b4e13e1724c88d1022b45f89b5f426c638e613231c350c723c31c6993a1ca34c638811626a8688c517a2b46a8a91b237c5d8be0a22f4548d11623145c85488f3847b0b92843b47488d14230c738749a6196638b9224364768b10c335430ce10e10f639c4c91e3a4334c51a6344971ae17a2e4698af1ae2fcc103c9a61726086990e26c304c31ae1da6696611a1524e8e71be31c769d60cb3943b8891be364608608a9172384bf1321c2638bb1d617a6985e8cb2bc3acd72ac2644685793a39c7685f8c7176568d738c234758851b226c2bce517a3b42bcd71661466686c94e37ccf)
(br 107
(k 5 11 0xaf2e42e4c718a2f4508509822642f45587b14e2bce50e93ac304bb)
(br 106
(k 6 13 0x26c4f8c10932f46384e8c71a6394b1049922304628b91322745e956196334618dd25c1864b89113a38c7294e1ce2e4618e519a5683a830c7537c3b4cd14e1be3f8e91c62b4b3)
(br 115
(k 6 20 0x23c2c4c70b31522844f8af1d66f8368618563ac5d8ed14e32c548790a71ec4b8d10bd2cc498dd10631ca30e518e3744c8b31863b45e8c9172568e3)
(br 98
(k 6 14 0xfa33c599a618e4389708d19e324bf0bf18e33c91091284274729c209713a2cc678d337c132509ca4d84388f0cb31c768cf2e4126598cb15633c7088d33432cdd)
(br 99
(k 5 12 0xd32fc4188f1c233c6f8cd1960cd37c3a4a9186568418cb17e384dd0af1ba274648851d633ca7)
(br 114
(k 6 12 0x718dd172334708d918629c29c5c8c313a3343d8e11d65e86f8b91ba4d8438539561524d8990991c65784797a6584d88f18232ccf)
(br 83
(k 5 12 0x853ac488a917636434cbf0bb146364bd13e274568ed)
(br 75
(k 7 15 0x324608b11be1be5687188f14219a6586595a19a6f8678df61c650a119a2b4709da15a374608669be1962eced0b1142678708ad0ad37c648c11ba2ec71837ccd15a384ed1d6cb88a0af3846f8c91c62c46c8c30b133c698569d23a8748d315a15e678769823643b4bb196428d1)
(k 8 16 0xaf0bd0fe13e3e9662fc6784989f2246e85f8b919a2ac648dd182478698d91be152648c11c41be1924f8ae0ae28cdd08d1922f4af1960c134ced0e115e32c4999e0b315a548d31163b46f97e428668769423843b4708eb23c6787082bce1214758e30851a65f8669da37c264cf5d5770a11da37c5e8dd09217a2ec578b933434c32c27ce117e2ec558e314620c2f4658c1152478ceba8ca26c1d42b46e95e1d23ac6e97a1a65f8758bb19a678668d33b42c44d8a30ed2f45989f0a314226ccd0ed2b5870ed15a6f8648eb11a3b42bcbf0e91da5684c9720993ac7697a1d66e83d8cf1da364e1214770c10bb33c334df0cd2741164e97e17e2ccdd0eb2f417e508bd0e13346f8459a232c8505598234c6f9da1d237c768c30d92f43b4cd06f98217e5c93a344364e31d487))))))))))
(br 107
(br 103
(k 7 12 0x6a8759d23042ec8711e2dc23cb50e516a2244595615e182458b70852ac2bca70a7364304b51664a830cc116e3a4648b30c1334a503f8bb17e608629d61961d6608e91845986099a4d8668a5176182334529362ac718b11a22d497)
(br 99
(k 7 21 0x1862b4598dd16a21c3a8619c6254408428a717e2d469992126768658499d23ac608cd17e38c8d15e31470842893196374629aa1961a6758d11863846c856976324599621ca2c46a8dd087122568768af1a6394950af2d42144992e314709560b93a42bc5095a32c29c728d915e608e10cb374304d50d5324588df0d9142244688c11962c47091e4f8578931921c6324df0a130c708d91721866086c8b932ca5)
(br 117
(k 7 19 0x112334648539261ce354528813045c849832cd327c4d8a516a39c27cb911a1245096217e1f4468a716a6c85589319a2344f91614a37ce30a51360fe5789314e34cc505588a1644088b12616e6c8950d927c718851dc3146f87d19a5d8ed)
(br 102
(k 5 11 0x18a0a5314df1563742ace50b73b41c4508cb0cb2e46c8ab2f4142769921666a8e3)
(br 96
(k 7 21 0x3744188114a15e1d25985e93e2497d0df284224950be2dc47832c9f1661424a89916e538448e71be3846a9162fc1427483f88b39c4c8891aa30c6f9a20bf3a44185b98115a21c5289713230ca71ba2cc578df1c232c37c7f1d43a4528dd0e9234478b717e37c738e136426c6e8e11723446144198614a659ca0dd384698c3166588738b7186384728b915a2046f8d1166374bb)
(k 8 23 0x588b712a3a4324628bd2641fc2b4971ba2dc598e30ed2ac2cc5595e0e72f4688b118a398da2ec38c24c588d11c63749730216c38d7b07697a2e4588d118a3985885e95a1ec5b976248738e9089344588e118a3245c85b9c615a6e8c208132c58825ced2b45b8b91e42f4588c91a23745c90a1c62ec688b923c39c2e4e91c22ec588ed17a324629226985b8e71ba2344a8508d108b2f4598951a624ce918a32427c5e88f2c4314749961ce5f9b23542ac568d51c23a46e8a504d94a284d918614a768cb0d916e34424ccb13634cc50e90c932c6c84b9862642acd317e142294b70992bc2acd52f417a2ace31a62643a87d0a53b46a8dd1d25984c8931362ac6185994a23c768d10a53846e9766f85f8af0e12e42b4ab1161be4d8a70b13446c8708569622842aca51c62e46e9761263846f9861561264c9967282e4e51a21a26f85e9862c4648b31d21d22bc5e9a61d26c86988f102294508b139cb5))))))
(br 105
(br 95
(k 8 17 0x16a304688b11321325c8728b126c3646295e18a31cad0eb1a21966e8629d238426cd508d14626c4999e12626c439862f8950330a333c2c4d10dd3142c4ed1b22ec7284c8ad16a28cc70b917a1a2588bb0c51aa5688716a1ba2e4991ca1b22c49b0b51da2c45d8c51ca4f892c98428b51722c45488708126c3842e4e92341a25889f16a374408ad0cb3b427cc30853541d08d1c2354688568d12c421cc30dd1aa146679261d6152768b11ca3849f17c2046a8c31da384678358cf2c443892be8638d518a1da598c31d61be6886c8ed374354cf0d51ca5c91616a12a5c8dd13e146628cf38c2f46c8e51d61666f8e91a22b4b7)
(br 110
(k 6 17 0x166354688c50952f44183ac952bc28ca90a31523c87195619628c6f93e10628c4f96a1363846f95a0ea2b4b90a333c33c718b3186668e5)
(br 83
(k 7 17 0x304254c71562c4648e31861663267488f0e95f42d8e31926a8749c21aa5b8bb0b71961666a8e913630c5d85b8e91aa5c80f48f304679ce176304738d9186324ed0e91263545c88515e122304e71963445b8e12b42545c8d118a3643046889b3a46a84787d38c3b4ab0892ec5996a0b939c6889f19223c598cf0c13b4708e3156668e5)
(br 103
(k 6 10 0xeb16639c768c10871922c4609c61aa748718a91da3045c8549d23948f0df0e91d42c4d50d561c354550b915e3a49710e0b32e4449ce3949b)
(br 91
(k 6 13 0x2cc658df0d93a4708bb1ca2c42c4648c1166688609d61823246c8559a22cc5889f18e37c729c60cd12a7388b1622a4758e91ca31cb90599ce344558e50d5384ad)
(br 87
(k 6 15 0x5c8c51a2324568a919a30c638598d11aa2ec719ce0b937ccb0c50c526c659d21a238c599c218a2cc4a89f11239c688c71c6758d9)
(k 8 20 0x6c8b31762c4688e30b11d221c2144a95610a619da15a304648bb1b232c758cd1c22e4bd02ecab3b45989b2de2345e8ad19a628354a312a24c688c30c31c63445d8ed2ac5d4448c52b4749be1be1d4628d50ed10a334ab0df10e3549b0891aa3b4951fc72826cbd0bd2ec7683f95a1822e45a8751863245e8bb2a4728d10ed08f2f46888b1d638c6a8e528c2545c8bd1023b4648e31d6344b339c18a758bb18623c7185e9823642f4cb0b30952e42cc7516230cd515a15a708e90c10fa314498e31b2324588489123a4ed0c51aa2f45685e92a1cc314b10b121c618629923a4df1ca344970bd0eb32c618d119a3a4718b51b21621f44b84a95a3a42ac5488d182334599120bd19c3b93615a6188316a768768971c662826cbd16a204758b30b3344648a91c6738e527c1f4768d51ca3243b4950a90a324c990e918a2cc8d0d530c354768e52c43b4658e7186568659721823545696a384c7)))))))
(br 103
(br 102
(k 7 22 0x24c9b0d915e28cc90e915cb98691421423a4578c7294384830a33745a87098a2e65c82b84096e1c4348a11322d4548df1b25e85d8bd19237c629ce1c239ca70e130c37c5ece91b25987489b0a1384324709ba39c538748bb1c2304991ec2cc748c31c26a8e3)
(br 100
(k 6 16 0x1561a2578e90c528c5f854962728728e9274344bb0a91d2638b50e92dc7083e8cb1c239cd90cb14a23c6e8c5126384749be13a2bc5d8a717e2f4748e31ce3b44a8ab1622cc9b)
(br 93
(k 6 16 0x608eb09b3b4234e10e10eb26cb11be39c3b4558e71c24e8dd0e91322a4578df1ce31c598b11d613639c599c2374a50b71ce37c598d91ba5e86c8dd1da39cb504d9d21be738639d63443a88d16a374b9)
(br 95
(k 6 16 0x3a4508b116a1e44c8b91a2384718870e10ee0fa728e91121626a89d1a2608bd0b11da1962844298216e5a8e71a22f47482594a1d241876946758b309d0ab2dc5e8b51a22c4608cb1aa39cd9)
(k 8 24 0xdf16a1be578a70df264428b30e12dc364cb0a93546090e1c63845c8758cb15e1b4738b51da3746a8a90cb1723ac1a4e337c59aea16630c739b216e638758d916e3545a8c718626c2c8961d63645b8d516a31c6189b306c88758758991c231cdf0e11d630d6f0df1d62cc7f0bd3642645b96a1b238c9d20c6092a1d61be5a812ceb314598a50b539c768618e32f46e8658dd1ce6c822c629d62cc768d9099374738c720c31c6c8e718a3a8d50599da548c128c3643846c98231c738b909510629c348a51361fc708e70a5314638b93acb10dd05196268c23cb70b51c4645710ee374d10a3186768d50b715e364294a11a218a4186893214a3c8e71d6659ca0c3394578508c312e294768a73044185798e374738468769821364b97208b2945789d08d2dc294870d125c6383b87b11231c4189d254eb0712cce9)))))
(br 101
(br 111
(k 8 21 0x2f45592a3243a97d0ee0ea438589ce31c7912e0a127c6286391e11e5e8c912625c25c3149f294418bf0528f2374639560dd1e45c8c90ca1dc528bf12e314739462ed870870ab2546289f1861da5c8509623242c45c8ab19230c7f0b91563246197e12e24c6c8831863245f8294c7122558528ab334550499562c4628e614a5d823cc916230ca90cd39c12a558a51722c46e8c31ce324638f2ba828cbd1c62ec768d90ee3244b89b0a1126528e709319225c738833142c47504d98a4f8588a137466916116102518a115624c6188312e14a3746293e186669660b92c44489f0a51562fc4b8b938c2c4eb1762a46c8c50c513e344549922cc618e12bc30c5e8a908f29471844956344e5)
(br 108
(k 7 20 0x254374ab16e234458bb1462fc4484a9823b42fce512e10e6a84a8dd3243343748d1226283348f0e9234769771661e46e8729860f23e866906156314e11925282ace51da182708d10a526c38c3c9923346e95a17e3ac7696214a27c6a8ad17e334a9)
(br 99
(k 6 17 0x2e4628cd04698a2a4254a13a4294bf0c13b4588769a2162394608cd0872b45185f89f1466883a8bb98a548b339c6a85c8cd182344970e919a354ab1c21c22a4738ed3ac18a748c11a22cc588d51d6384af0eb1c2354dd)
(k 8 21 0xc517239c6183d8fe3846e8931521ba2a47394e16e5985397a1ce6a87497638ccd1161ce1222845e8e91924b8649121427184b8cd1922ec4794a0f621c519770a525c719861762945185295223cbf0a50c53a4bb8b714615a7195e1222b443893152324689aa11e1fc4b8c917e362324af1461121d43089b152488ed2ace516209f2f4738bb14e14e5482f48d116254448e314e4b85386b0f2254438b30fe1864589735419c458e72fc1124a95e1aa5b83b8409662e45d8e3334769d614a384384bd0bf0c32f4559ca14e758d10e1172394689da10e13e2c4750aa5e4499890a91d621c990ed13e3184f9a20aa5c44386329c2fc4c8871ca3b4568fe38423c4398673829cb1093384738d1374c1))))
(br 99
(br 113
(k 7 17 0x759261d223ca10e9324518b715e37c768509ce3843246f9a2364284728bf0e52e4758ed1a2364708c9294146528e91722dcc50c108d14e748ed0c52643a4750e920c3a4c316e1ce5d84e9925a8528df08b234748d116e2d42448314e1d25f81c48b13a6486089116a7687293215e2fc6493e2e4ad)
(br 117
(k 6 16 0x10a3446e84914239c5b8b90b30833145f8991723a4688a71c237427c588431566a8ed5d41be738dd0e21ec4788d1322dc748d51c23b48b04991620c768a71723a45d8ee1aa3146e8d11ce384af)
(k 8 22 0xc91ba2fc6a8c50c91ba1ba2fca337c3442b45f946146609ce12619a519da1da146739520b10dd1ce508d10a91ad750dd1ce60820c39c671a2ba8e61ce3d89736417e374d118a5c8498811422bc418b707b264204bf14e1261c42f9811062bc6689709d19a469aa08d224478ad08b2d453992748648b518a2c46f87d17229c39cd90e93346e8a50e71167686e9821d2304589aa0c13b4738e91aa364588f616e2b46a9a2598e10578cd1922dce91ba3645a86c9be2c42c4d109310a3a46c9da1aa548e12ac39c39ce91b22fc628c91a217e3b4748c51ce2d4df1c21ce384768e916e2b4e51ba5d8748ad16a24c4e8c114e14a728cd1b23445c8df0568a3324559ba1523a4ed0e715a15a6487d15629c5c8d11b22d4b10c916e3046f8a70ad3a46c8a50a1334689660d13245783d9b224c609aa384c3)))
(br 97
(br 111
(k 7 22 0x7682f4e32844e8831561c6be85e9ca3344b85d9ce1ce548769d63642542049b13e6e8478a132438cd51d21da38c244bd13e2ec2a4831aa5c85e89d1b224c6488f0bd172718d50a913a394488b526c758e92fc1765c8c91022ac6e95a1ba13a5c87f1263645a8ed2ea3543a8cd1522f44186e95a1c63ac5897e3a4b3)
(k 8 19 0x394468bd364274eb1ce0bd39c518b71b2294558911d6668324b73b4568538bd08d0fa728b315e3b4568bf1ce748b9024cc113a2e4578bf1927284e9da1ca3044e8af162204599ce0b115e394c11b25e82dca717a3b46c99a708728a51022dc6088f1563645986c9d219a768bf0af1da758728852e4d105796e12a1824e9ce16a2ec7297a1422dc729221822f42f4e513e2fce90e916e479c607519a5984992a3444d8419c63b419c759b216a3ac538e31da3445e9d21b2648ad17e2e4d506c86c916748791c6334688b10a717a162738d53045c87489f1662bc498d517e3b4304b13acdd))
(br 95
(k 8 24 0xb90d505892a72860972284578a915a21c539c21aa2a4b70d53a42bcbd0ad132718398af1763844d8d515a2dcc90e53b439ceb0c90f6294708e31662ec6a98a2d42cc6a8e713617a39ceb12228c1165e8e71da5c85297604592a5c89912228c549710e71fc394bb0ee0fe598753842dc448c51766485d8ad24c748558af0ea1624387d0b917a3a4a50b91ec758b505c95624c4a8e92445d9c66f8294e914621c628d515e38410e558c91d21d45b9be1765a8ed0df16a294748ed3ac2bc4e8bb11a29c5b8c514a2d4769626883a4e5156324718b116a2cc408748b11aa608d10b11a23b4eb3741225687299226c758438a115626ced0e51ba3ac438e215a478e70388ad38c538811d626cbd0dd2c41223e8851ca14e7685597a2d4628e72dc2dc739a21c639cc109f09b2dc739aa16e10e5589b1921cc3e83896216e688e737cd9)
(br 93
(k 8 19 0x1da18a1f4558ad0c52e46f9c217a7587085c94229c7689115e37ce309b3a437c5e8b30d225c468a71c238c769ce1d21d24d8499da1d2508749ce11a2845593e16e5687698a14e598749d62e45a8e33342b4768891663944b8e72c41d220c4f8a717a4d8ab0bd384628e30e916e3b4eb16a334739b20c537c758e119a1da5b85b94216e7186f9120ed11e668af1ca29ce90e31466c85a874946599920e52b4608589be2ac5a8c516e2cc538729d21ca648cd07b0a1304559da3643b4bb9d6688dd)
(br 91
(k 8 22 0xdf0e13b4728b515a1be588e917a17a718314a50c51365586296a2845885a8ab304d90df0af3845e88911a2a4598e914e38c569721c620c758a339c364728b909b37c2d45289511a2e42c4af38c284244d93b4132609ce6886c84e8bd2d4478951d622c548a118a2bc314518eb0fa6f8991c20bd364a70a117a28cb30449be688e91ce64838cd913a3047084d86b166384539d61b2768a90d92d4588558bd1c2364759ca6a8688c90c93b4324689463543b4d90b91b239c769d61c22b46c9561b22344c86c94a3b465cbd0469ca1d64e91e324314e13a439c5e8d118a2e4df0628f2354748ad2cccd)
(br 111
(k 7 18 0x1a209326c7599239c24ce1172334718d91d21ce27c1e4758b51b26288315a1aa38c5e881136668e92cc438668d90b517a718b31723941ca5c8d113e26cd50b93b47484a8b51162e4dd2ac23c528eb0b116a688d915638c708e91da2cc0ee628e92e4364dd1ce354669461d618a3743946294624c6a8629d66486a97239c2e4bd05e9aa718344e31ba558729c213e354b31d2364af)
(br 113
(k 6 17 0x1262bc508b9394588e11ba2f4688488e11d22b4728b111e608c50ad3641aa578559b24f8eb0af1b227c5e8e50e51d6628419ce0e2394538e11366e8ed1aa5186c85797a29c738ed1ba17a304d50e92e4b3)
(k 8 23 0x374c1112344334c50c52944c8c91622f45484d866966294588c917a578669aa12a27c344e9136146344cd18a19a648b10cd3545a94e18a5583a4b5182344468a71623245e8dd36439ce105385393e6087498a1423346e97a1825c8b109f3243546e89f28c2743a406cd5314314bd12a27c314b11421166e86a8d129c34429cdd304304b904598a708d92bc09f2bcd50af3a4648a30fe3449706e8b11422d4a310a5d4338419c22ac4f88f1d2304374d10b51821166288308b3444a85fc9f12a2ac458831d23459335414e519ce18a39c1246c9aa1f43549514a2f4c90c91ba24c558539aa1d2628bd334b33ac304324a31aa2ac3e89b1d27286c8ab14a2145e8508d50872f44487492627ccd0bd3843646a88d324628609ce1e4ed))))))))))))),
(br 106
(br 96
(k 8 22 0x6312a36c39cbf0c31ba39c7d1a22e42e42dc3e9c629c2dc9f0d930c6d8891ba0fa5c4d15e42e4578b112e1acb88498dd25436c830b92242d4d117d15e2d46e8832fc750951be39c7688d1ba36c8707594e3b422c8916e30c5c8bf1b6558364ed1ca38c5899e1ce37c638cf0f236c688c31ba3647197a19236c558539c630c578df18e19a6787297e374758e72842ec2ecb91b23ac688db0eb34c7198a16e254498831a23144e8751b22e4618bb1c637c2f4db0df34c638bf162598738e51d62e4619ae0e72dc5e8c316a2fc4b8c50bf2cc33c6185e92a2fc738c527c2fc598972ace1)
(br 112
(k 7 16 0x678cd1c631438c334bd0cd33c5989f16a315750598ad5d4d91320d917a2d4628ce758678eb0b917a6c8398cd2c4364b51e419e598bf1862dc5a8811c6698668479b214e27ceb1c639c6f86f9623a46b8d32741722c49310e35c5a84996e2b4468eb394394d1)
(br 108
(k 7 17 0x16e3244389113a10e548749762844f8b317a19232c5688d13215a27c549762845e9d639c1f44385699634c628df1b62ec7397e1da3944e8eb1a636cb50b30e72dc5a8508ea234568768769262ecb10bb1063a49f17a1d220c459221ce3b47b09f162659721662a4508b719637c648db1722fcc3)
(br 111
(k 7 19 0x17e374bb1562d44685f98611634cb30b31e43345994222412a1e4409863744487d0d7284529c615638c910bd18e2544f8579761d44186e986758488c50c5264638a119a30c409b61792ac264bb1122a43c8529660af314d31ba588588ab0ab2fc768a919a38c598c30bb27c22c618f219a27c3c9221427297214236c5f8891ae374758c517234cc90579322c46e883112234488b915215e2e46e97633c29cc70db2d431c2fc95274d1)
(br 114
(k 6 15 0x689ae3b4538cf0e32dc748c71d615a1d64989519e344cb0932c4284488b92fc2dc4c8b519638c468d11d65d85f8c71d638cc908d14a35cdb)
(br 105
(k 7 16 0x31c7487397615239c568dd33c5f8568b91761d2678ea1222a4678b917e26466916077334648c316e2b46e8bf0fe224950eb2cc2ec5c85992a324679c61d26d8598af19236c5f8911761f43a4b915a2944c8cb3143a4678bf1b632c5986f19a2b4b1)
(k 8 29 0xa91562c4658d11b63246e8bd31c31cbb10e1e41066396d0de35c5e8c915624c4f8c510e25c598ad172344528dd16e2fc618cb1c639caf12a1ce2ec2f4678bb16a748c918614e1eced1b638ccd0628d131c6b8b519a2ec31c6285992e3445d8c316a3357504a88913e3146719a538990e719a166224738dd2542cc9f16a0ea2dc5d8cd1422e86e9d235c9d0bd16611c6285d9862645389b0951d23146b8c923429c6199614226c6493e578ed0b316e16e498598d72745e8c70af3444c8578cb192224d48b717a31c5f0c32842a42dcb3112628cd1da3c831c4e93e1262bce909f5d41d46592a09e1946389b2b4314314ad1e42244e8c535c27c768a71a2418cd22ceb)))))))
(br 112
(br 102
(k 8 25 0x5198216e314af0569762dc648dd1423b84089311e25c7f0811b43156f0f226c1dc498a133c2bc314bb27433c5089315e23c6f9620972ac5894e2441765685399623cd90df15a32c5b8c513a3742b46589b2bcdb03c96e2ec5f881182768e307d0e923c5f8ed14e1d2508db18614a658e32f431430ca71da1dc2dcdb09b37c30c6d95a10a37c5b99e07733cc102518a3b4bf0a7132186568df0932947488d1ba448d31c64a832ca51c62244d8bb1be3745f9a21730f25b85395a1d6398c90b7264e5)
(br 114
(k 8 21 0x8f1be2242c4c10a31bc598568c13b4314db0a31365c86b94a1825a84f9921be23c8d1d60b928c2447b14a27c6f85287b1be5786f8b91824986f8a529c37c568bb2cc35c688b91be4d8629b61661ae30c629460da6d87b17e22426c498911922946b9821262cc5c9be198eb64c39c5c87d11e1863ac5d8bf1823243458318a518739be09337c5391218a6d8be1463146884b9662e43048513637c37d770df1764e8eb1d41d426c618b33045a8df15a3ac950b91922fc628ad1d65085c85c8853047588f05f8b9304930bf2cc5e8db2dc37c578e70b935c6c8c91b615a618b711e3ac99)
(br 104
(k 5 14 0x2244a8cf37c2ccb514a16a6e8ed0df2e437c3b8e719e2d4478ed16630c3f8c517634c9d)
(k 8 22 0x19e2c44b85288512636c5895e10a2c43b8db15a5b86e9322545f8719ae698c918a1b65a89d1722f4294748e312a2e42bcad12e2746e8214af0da28c5d8ab1121dc2acbd10227ce70b31c65f8d70568d72143e83b19227c3249333c214578811662f4b50429762f4ed0771ce2dc7185b97e28c2fc258af24c2fc950b517624cb30af35c38ccf314c10c104a99e5b8c90952b44388f0e32bc5a8dd17e1c62d4a71da1ba146628c918232cb30bf19e2d4768a727c244648af1da3745f97a758678679a61965389912a2fc6d8678d327432c6d89b1ce1dc428ad12a508b50db19e648599721562bc538cb1765e85789d17234cb11ae6f84f8a710e23c508ab1622d41721865393a1ae29c6710e23c4b9461ae608ad04b8d3176274ad1826785697a0c910e5987b14620c5d84f8fa284499da14e11a324cf16235c05cb51a64c828cb90b932c508b113224c649be39cd9))))
(br 110
(br 92
(k 7 20 0x38c698d919e334638c937c438438a51925589b05e9ce3ac768d319a31ca30e535c688518d915e214488ab0f62c4bf0519ca2f4768c519e2346891e0e31662fc6289d394638cd1863acb70c31a626c288a31620fe19aca8811d426c698c3146b886c9561462ac871ae1c630c558d12f4ad06b1662fc6b8ab1da39cc10e51d63345f8d91ae33ce9)
(br 104
(k 6 12 0x36cb513a22c488df1821be5487284c9ce38c5e96e07730c4d95a0e51d64d89d14a2c45e89919659810e568df18e3247690a39c31ccb1622f49f)
(br 118
(k 5 12 0x4b9661fc5888b18e28c73863922608568a1182698608a319e39c1ec418ab31cd9)
(br 98
(k 6 18 0xd31b22fc678c70fe23c6d85f89f3a44b8e316e3ac5e8658d31823ac638bd192598658e9142234718eb162418748c11a611e758b518e558d7)
(br 103
(k 5 14 0x729423345b8a916631c5a8890a114a31c5a90a30c5e8518df364364cb)
(k 8 20 0xfe196758758af16a0fe638c32f43246b87587d1865e8cd14a3583acbd11ebd8749521ce37c74ae228422c4d8d313e2a4264528c71ce1826b8bf2e22f4610bd12a28c5489b13235c648fe19a3ac699120e9304758cd234db0609b637c7496618e304234db2e63ac36c990eb30c36c890c734c18e738cb1863346d99208d36ce90bd2cc750bf1362f4408891222645085e8b336c6b8cd03e9466384c8a90fa3a4c91d6728578448bf32c568a916e22c618c90912f4e302d4bd30c718c70df1322f4438c1324324ad0c3132468648e32847383aca318637c638cb1ce4f85e8c713238c6586f95a2d4698a1182324ab36430c2dc468db1b2608af1322d41326d98e38c528d30db18616e6b88d1c6668338db08e1dc6384f9ce294cb27407522c1d4cb37c2745792a1be5a89f0df2cc6d8bd0bd16a7286f9522dc2d4bf1ae1862f4728df13a39cc11061c637c6b84598627c739b21ca38c6c887334b1))))))
(br 108
(br 102
(k 8 20 0x1723acb71ce35c29ccb0eb2fc144c30ad22435c688db1ce3d8c70ad14e678f220415a1d65396f0ca5dc32c749562242dcb90b937c39c730ab1d65f85e99e31c79039cab17233c6d8eb1e41b84f18e2ec5486217a32c5f8b91622242acb70bf2b424c758cb1863b4a70e923c6d8cec38e306f95632c1566591e2c45b8408e71c63b4b88db11a23c2acdf1864986f8c311e508478ab19e39c1cceb0e71ec71932ba83d8cb07194e33cab0a720c224758e31b66348f0b719630c6d8b11d23b4718fe1ce3ac568e324c9d)
(br 97
(k 6 16 0xb53ac428750fa2c4648db19e2341ae5a9d209d1266b8598ea27c32cbf0b92043048d09d29c2ccc93943a4658db14e2d4951ce1522c4658db1ce3a42a49514210a6b8c937c394748d714e36cbd)
(br 92
(k 6 16 0x1fcd70fa23431c9f16232c558df15a3443ac164cb16235ccf0d12fc27c284bf16a13e2d4a30ea19614e6f9562cc4985699e182639da0a72fc678c51ca3ac7484e9ae5e8e7)
(br 72
(k 6 18 0x2fc6d8d716e2ac6782ac4e96e37c6b8d1142254234c915a7185b8a119e25ced0ed31c1946d8d731435c5b9d21922cc718bf11a2546b8c51b623c728cf34c314274d715a3445e8cf1da758e7)
(k 8 22 0xe91da3946788f0ed1a608d2fce312a16e3b46d93a2f43b4cf0e337c748468b318233c3d89739438c7698e1d25a8fa0cf0ad2cc5589f11a28c478d118e768679a632c3b4e91b616a32c6d9ca15634cbf0ad17a6f90e1d21f4b686f1262fc688890d138c5e87198a21c284719921c62c4608a116a22c274e92dc2d46888317a24c5b8a733cd70e518a16224c688bf16e314d70c51a232c588628d135c6f8971423e8cf1b61c62fc7287b1ae2dc2dccf18a6486495618234c658bf1b65a8e639c0ad2144a88d11e25c6719e2d4234d71ce2f439c19c7d16a4f85d8bf1ce2a45a8c529c07d1761a2314738b728c5381fd9914e4c88f196ba8ce1b4310b708d18a5688f19633c6b8e71a23c836cbf18a23c748cb1a233c5b8e722c17e1166b96e234688cf1962f47393a3b4eb)))))
(br 104
(br 118
(k 5 10 0xc1172394334d70cd39c28c54899172638831761765f8c9)
(br 102
(k 6 11 0x32c638d70e52dc758e90a713235c65865962738759b638c3ac5184e9122e43c8c315e38c6097a1961ae728e31d6314a5)
(br 90
(k 7 18 0x39c648bd1663046d82fc609d632c224d3166192728699ae1ae2cc658873a432c698c719e28cb10bd10217e33cb116619e6486636d931760e932c5e8df19e17a758db1d42043acbd1922243a4b10e92cc6d8cf22c32422ccf1ce35c274b1102254568db14a46831ce71d236cb7)
(br 95
(k 5 14 0xe70eb0e724c628b71b6608bb1621d2698749be1461466f8e916e5e86f9960e91fcd704597a35cb9)
(k 8 20 0x18237c33c6f9920c9394718df2bc15e6485790a314730df0d72bc638c11f4394870d70c937c9b0b68af3946d9771825286b8a51825b4324e52e4394578c130c4e86f8b919e36c5b8c11962a45d8c31d241824cdf1922dc6d8e911e15e5284f98e2b4729a6093314648b313218a38c6195e1c64786f8cf14e21c5993e1762b4c73ac2bc2943487d07d33c0d22387d1923f88706937c1549f172244eb0df35c618b12f41ac152658ea2647481d45d12a4785b8da1623e8c504e88f29cc11ae182182528b914616e6485b9622744c95e1d631ccf09d0a7304bd39c196254e71c6264618578d31be31cd70e71867586f8d716e3a44c8c519e172254e518e648498a71921226f8739722c46b8b717632c38cc32f4790e714614a748cf1b6274304e319616e30c598d71827285e8b914e3944a8d737c394bb0488471721f4bd18a294738c33ac8d)))))
(br 102
(br 116
(k 7 17 0x1025f8890cb23c418498a926c2945f8991dc6482285d2e61a43a89909920c5299e23439c4c8bf16e32c304bb0fe17e578318fa2d418c3a89d23cbd09319616e5f8af3947185f84692632c738990cb2947198a0cb2345d8c51322ac3e8831522d47198e1a628c4488f1822e44b85d96e31ced)
(k 8 23 0x39c39ccf18a20c5587398634c6b8bb14a39435ceb17e38cad17a2341ce678bb1a62945f89518a30c33c629d61ce2f4ed0449da6d8618db1a6588e30699da38ca928c0bd28ca70bd2545588d13634c2a4e51763ac3947599e2fc718758e51c635cdb0e72e434c718b91b6768768db1ca33c6b8bf1a638cc530434c5c89b15a30c528bf1d633c548d70e536c14c518c30973244983e97624435ca917e768588ed1ca36c3b8af314b703246199e2a42a4b139c628e50cf1ae7585d97e31c2fc508a91a6324ed1c64c8728c71ae2ac5882a4ab18a2342b4559322d4244bb1862c423cb939c5e8a51c61c630ceb32c1522f46d8891da314678c71e41e4c31c60f25c8810890f21626d84d99e2ac5c8a318638d870db0a132c4089709333c1e46d9562e4618e35d428c558771b6254768e334cdf))
(br 100
(br 114
(k 7 21 0x1ccaf16a2a450996294608438af2cc5f8811c615e5c85988f112204608df1da38c7b0cb12e3147499e1d2264478c131c7584588f13237c638e319633c5984b9d2254628508992e4759461d239c2cc7d19e1ce4c8658329ce3a4a70cf37c1cce31723b47592618218a518eb1be4f8748a714a1666586509f38c37cb909f304c3)
(k 8 29 0x7526c6d89314a5b43788d1527382b48b38c4a8ab0db33c5085694e2e45989909519e748d70579d236cb531c768718ad17a19e638a51562d4618db15e27c2844f9811563a4ed0e32fc2dc23c5f9c622424c9f18e11e29cbd0a91c631c5396f0da2448b16a3b4e70509da598748bd35cc118a1ae306578e713e2f46382b49b1266d85b8d715e2f42b46b98e36c7519616e35c5f85b98e718738c716e35c5f9523b4eb0c518231c2accb1722cc588b508d1ce6786395a2bc4c8d70e716e2146589f1662bc6b85798a758c30478cf15a508b50e72146ec9f186182558990ee768db34c1cc6282b43094a6d84f8f61b6112768e92042fc458bd1da7581e4bd11627c768db19416260c5e916146538891da5c85c8d71d26386d8e918a34c5c99e15e33c758792a4df))
(br 98
(k 8 24 0x528cb1721a61f45c982394176658851822b43e98e23ce310e2bc6f8b50e514a678568ab18237ceb1220cb34c234b91521e419e4890a11e2ec4694214614a6996219637c930d32ac37cbf0e318232c728df1f4284608811522e47288f21ced05384e9722a4588b532c608eb0c138c152638eb1c64787197e7385f8b915633c438b51221ca738df00c44494a2ccd31722d4738cf1ca7693215e32c21c32c8d132162234738ab22c2bc558be23c5398e2cc408639822fc32c5194a18239ce30b5394759d21c60a32e6719d63b4528af1d25b8728bb0e317737ceb0e52bc5f86f9ce1d6598ab1d21be3a4559965e8768e91be3944e85291a17e37c639220873b45f8911666986f88314229c5588d1323945d9ce08d2fa738fa6d814e458a316e1ce678ed0932045c9d62f44c8cb17e36c5887584c9da6987598e0529462b44685b11e284eb38cd7)
(br 96
(k 8 25 0x1c61da1ce478e313e2c438cb70e7254d30ed13e2dc9b0428a534c739d229c38caf0a12f434c7496a1c61ce5e8d32b43b44f8bd1d63a4578b52cc3c8739ca1da5c85e8508bd15e23c3e889146738eb0bd394394b315a27c5c88d16a618518d30a509526c30c771c62c4294970a534ce915a2ac34c15a698e3284559da1a65a8468a51da5c99e1c62a4bf09b14e2e45a84d8e61ec33cc310639c2f4618cf22c598679d617a33cb70c734cd705695e13a5f8c719e3942b45f94a1d62fc4596e06f2bc518b71666b8728bd16e35cc31a61a621c529da6d8df)
(br 94
(k 8 22 0x14e748a1057136658ab15e1963a4bf0930f228cb98e90d22ac9f0cb2cc29c4e8a917e738b90bf2b4eb1122c43ace31da35c2441bccb14e2dc5986d9ae2c45d8e91c63ac578658e92fc5c9ca14e3ac3ac439062245b8af0e32e44a87199e2c46d8d71563b426c5d8911522842a4ab1623ace70b72d4c70e50d717e3b45589511e27c748a732c6d84c93a1b6518af17633cc30768e31ca5c8af14e172738558890a51622ace30ab1c63d8b50c328c30c990752a439ceb2fc5d8718892cc264518e31222cc244ed17229ca11d21660c7284bd8ab0ab0f6104892ee2542acad38c408871d26b8244c317e2ac418d711217e528439721421da618ab12a3ac5392665829ceb1ce2e4748ad0eb1ce294bb33cdf)
(br 114
(k 7 20 0x378e732c718af1d22dc32cbb12e15a678c70cb28439cb106d962234718b315e32c638c326c758588c319e3ac6d8a135c35c6597e1b62cc6786b9861c631c598eb1da35c9911e162748679be1be5f8508c70e91525f8af1ae0af152c98e330c2a4e732ca50548e9132274478811da33ccb17e39c32cd71622dc758db2d41da518e30b137c748e70bf2dcb9)
(br 116
(k 7 17 0x25c738d31da1ce618d717e16e5284c89514a35ceb0ed1ce26c758b713e18e3b4d314a1a6618d70c72cc538db2d419e5284298638c658d71ce2bc35c4e84388d15e1743a89f34c4787d1b61712d43e84e95220ce719e6383b4d31ae5f8b32c427c31cd71c639c34c46810c8b3ac1dca918e678bf022c4e996638cf3b4b9)
(k 8 25 0x4599638ceb0659ce1ce21c5590612e718a714a6f8af16e0b138c4d88f19633c2ec2ece339cd30cb15624c4d8bb10227c5b8c31a65f825ceb08534cd70df31cb912a1d631c588a10cf37c34cad14e1365b8b91862cc27cbf0cf1662e4589ae5a8db02244995a2fc5d8970f6244598a510e2ac479a61526f8559ae0cf0ce4887d32c33ce31b619609721c528a718e1dcdf1ce5c837ccb0bf1f44788712e39c21c5598e35c2944984599638c4b8ad34c31cb92c434c558a91721a6498e719e36c6b86b9be4c8618df06f996588a71562cc30ce31ce16634cdb0df2a432c5697e1be6b85a8294ad2ecbf87b10a2646599e1be5c9422dced))))))))))))),
(br 113
(br 111
(k 7 17 0x8b08b2f4568510ad17a358698dd14a2d4990ed26c658569d61a6294394dd15a35c7590216a2544c8bd1a6688e90bd18631c6986990a25c4f8af1aa344b90bb16a2f46889f1662e42f4c715a3a4a10bd1ca3a4688a30c32d43447d1763ac30c6899627c2bc659ba16e5284c8a10fa394d315a5884a8a51422fcd9)
(br 105
(k 6 18 0x608598b9354234b705d0871b417cc911a20c579ce16e29c6a8fa0912dc5387f29432cc7043992768598913746286499e0dd1d6528e11da33c6297e1ce3749f0b111a2643a8651ce254628469726b8e5)
(br 114
(k 7 19 0xaf32c6084685687b28426cdb13e19231ce91ba2e46f0af1922e46b9521d6122548971c4304308c91ba60cb58b90cb26c408fe17a2c45c89113a26c5987917e3747596e19636c4b8d50c72e42f4d708d2fc648dd1d63e82a45e8bb16646897162152648eb17e3748b0bd16e172638d9182354658eb26410e27ca10af3a44d8b71d635c498ad1ba5385e8a913e2dc4c87d13a2ec2dcb9182618c5)
(br 117
(k 6 13 0x568468b52dc6c89718632c29c5684c98e3b42646899e315750bf19e2f4768c515a2ccc10b71462b4d708319231c2c4cb13211e2fcad0ad27c6b91617e33c7685b9ae29c688c527431c5b8ed1ae314bb)
(k 8 24 0x3a45b8c91320de5087d18615230ce70e733c7685c83e8ad284578bf18635cbd1a238415e264e91923445b8bf1b65a85a8d1146244458db192384a518a6386592e17e13a29c438479922fce71361765b8519b60a9146294e7186234cb0e12b46885b8a112626c598a310e3446597a1922ec658db1667685a8e10fa204528bf17221c6589b11a2b46d8ed0c31d2254bd0a52dc28cd12bc30c5ccaf1722d4648e13542fc4d85e96a196648e11866783a4c316e186738ed0d536c518bf1721da65823cdb1964685f9c21962bc7499e3449718a608338c916a34419c5e9463146a8cb0e72dc19c5397e16a354708bd18a39cc10dd0c12fc6a85f93e1ba4b8c718a1326b8e71e43745e8d518a35c739161fcd9)))))
(br 111
(br 103
(k 8 28 0x27436caf0c9294558e11a62ecad09b1c24c8b51ca354324dd17a15a28c5e9b21c24a88f1ce15e2d4468d917a688569863a422c688d90873841acab0a518e3c86c95a0d522c9f1a61a6668c91d25c8518ab0833446a8dd1ce1c22acb91831a24d8649a63a4a718a0ad38420cd913e2dc668e51b628cb30bb1a214e5a8db18a2546c8bd32c2045e8569663644c8a30d92ac2645e9a21666d86e8c51726483c8c912636c4b89519a21ce10b916a6a8e922417a4a85d9a228c6d8e906932c4489b1c2314eb)
(br 108
(br 69
(k 6 15 0x2cc708cd14a3242ccc310e1c22dc658c918a344970831d230c6288912a344b909717a24c5988f2fc30c768599c225c3a8cd14a3a46d8931a25585f8b910224cd509f1866e8e7)
(k 8 24 0x2045c49f0ad21c6884f8c72644488d083254738bf0c714a204588bf0bf3549b0bd1624782fcab14a314930ed1923a46e8cb1ce538f205c8932de2645097710231c2e4d511e1622ac7b0ab224132408bd13e5985e95a16e20c508e91ce2e46494e1c236c628cb29429c589bade85b8559363845f8c51ae39c6e8c31661f46a8b694221c12c9911a1422c48f0a11ce35c6185127c2dc5f85f95649b323c867154234438529061061f44c8a716e2842f8a561429c5e91e12a2347b0ab2e420c6b96615a2f4890ab16e688538b32042acdd09f30c3a45f8db186374374c91ae254658e718a344970ad16e2ac628c324c11a284618b914e27c5889918a638469ba106528b789522420cb30b316260c358a723c2c4d10b32f4254508a7204708528b715a314618ab24c550b91626a83849b11220cb886a9422cc7387d0e127c6e88118621c21c8d1d217e2cc8f18a35c374598c72642cc5597a16e2ac931e575))
(br 104
(k 7 19 0x3a8db14e1c234c53962354418d70a7162354c908f1ae5d8c50890a32044e96a1922c44598e17a6683d9731a6224b70698872dc5a9ba1b628c628bb17a7587084e8b12bc5e8cd1a614629cc918e27c21cb71d65c819c69845aea4a8a1162142668449322e45184c88b20c4e84c8831ae3a85793e558e9)
(br 109
(k 6 16 0x32c4e8a11c2334334b316e3a431c25ccd1862545f84a9c20ea648cb1d25886a9ca3142cc588c7192384728e918a528648b30b126c5b8e117e3ac518ed176394618e918e314ad)
(br 76
(k 7 22 0x176176738a513a1a6598e514624c758b51c22b4768709ae1ae5e8dd0ed17a28c7099a3a435c5c85c93e3747485795a6482e45897a2846b8ab16a334758d50811626e85d9263a4c30a11262ac588bd186354768e91c2638c5)
(br 68
(k 7 20 0x2fcb11425e8a31363942c4cb1da3346284a8b93542c4dd1ae16231c2e4bb18a3b4c90d716e254558bd18e3145d8dd24c284738b70ab2b4588bb0bd32c438b91aa374628e534c102458d70ee1b43f893166254628bb06a9622cc628b95d44289d1da758658d71922b46684e90e1962944e8e52544d8658c92843945f8d71aa26c931ce708e9)
(br 64
(k 6 16 0x10e30c3b8831d62b4bd1aa12a2b4728a31aa334ed16e1d6186589ba1722b4538b71aa3743a99215a6b85687b1ae1dc6a8cd384628e9)
(br 89
(k 6 13 0x6a8bb1ae3745b8ad0bd3ac2e4d319616e2f42f4cd1562b4708d513e5083c8eb15a618508b90ab32c708bf0d327c568b709d3740e26e8cd0fe2f4c31ca588c5)
(k 8 25 0xb12fc618cb15a35c668518793847486485797239c7086e9a61ba618708c924c384d71d24f86989b1863543c8a51762e4518ab1963a4ed0c31ba354284b912a2b4588e11d2638c50e106511a658ad17e0f228cb10ad3b42ec5884b996618e90bf13a1fc2c4d319a3b4639723146b97a172324708931ce172508b71862b430cbd1ae3142f4cb0c9374749ca0bd384668e51aa35c6e8589861a67685c8a112635c26cad16e1466e99232c2347689d17a758648bb0b915a29c67136186588cb1c2638e918a3b85f4bb17e1d4498c714a2b45b8c30bb3b4738cb1ba3346283c8619ce0512f45d8ab18e5c85914a2dc668c51ba588d70b914235c31c9317e32c6e8c532415a374c918a4d8568b917620c4e8589aa35c658cd19227ce10cb96218637456b062545389f05693e498ed1723145e8348c9172419d62e62f4629831362ec648cb0c924c619ca3a48b)))))))))
(br 109
(br 101
(k 6 25 0xb32a4cd0a930c6b8cf18e36435c8917e3a4364678d7384334dd1da1ca6a8d110e3140de7297a12e30c438d51da2dc5f8c52840fa2dce51ba2bc458bf18a4e8c916209d394e708d13a2843a89715e3746b8ed18a2fcc1)
(br 106
(k 5 13 0x3645f8b716616e4b8ad1762c44e85099a0ab3b4c103f97226c6b9ca0913a4c7)
(k 8 27 0xeb1ca2346889f1722942e4cf0a11562e4ed1921a65f84e9ae314c102fceb14a608bd19223c6c8770dd394668cf0dd344628d71c239d6b0e518a588294c110a2c46796b0e2374708e71a63946c95e19c6389b07387297a618830738de334638dd26c1bcb30cd34455826c599ca54826caf1ba708709ae136344cf0b31721e44b8cf1562a45d8c13b4629460eb2fc6b8cf1763b4578438ed0851dc458971ae17e528468a91fc4a9823842e4d31b212a384c718a7486c8eb0e91d63945f91a0d91d64d8bf18c5982144b9d2394a90eb136b5822ceb1ca26c7108d1cab68578eb1622fc638dd30c14a728c71d61d65e8cf1f4214728c3166378518b31162e4548e51b21b25e89f1923742cc9717e7084b9da314ad01dcb93ac638cd07d394394e70e73442e423ce52b41ca2946891e2b4558ea09d172738ad1a21b27497a1822a4344cd3b4394394e70f23acb30749d6304588d32fc3ac609ae314b7)))
(br 107
(br 97
(k 7 19 0x13e39cd917631c728e10b734431ca31aa1ca3b4b904f90a22c4787112e2242b8b51662c46a8a33042d45d8b316228c7285898e304ad0c11c23946993a17a2d43957913e5ec558729161dc588729a21ca599320e9364708ed176394304bd0d929c344670e124c2f48319e488c5)
(br 112
(k 7 16 0x5784b86c93e2487399315e25c7b0c12ec498248b91aa3744b9460ad27c9b14e092658588bf17219e5d8d31261ca6a8a71960b12e46e8c528c5f06c9822ec698930c11764c85c8c11ba2c4a30c132c126729aabe8738d90e5354568cb06d13e578ea1762b4698a715e176728d922c2ecab)
(br 114
(k 5 11 0x5d8c116d3646587d1d62e4768518c11b215a658d51d64c83b4cb1d64586a86a932304d1)
(k 8 21 0x658c11722fc55853992162738d5254418608af1962e4568c91aa39c6e8cd33c16a2ac4b8dd192334d33b43ac668991da34c39c5c8b72d47718a122334588b51ce3a42bc658d33043a4dd18a5e86e8e719e2fc1f47396e2e46284d8972d45e45f8da1ba3ac628cf1ce3b858ade0b53a47394e0932c4758e725433c668bf18a4584d88b2f4d90bd16233c6a8c51461d22f4678a71a63546298208318a608dd1ce6c8234d92e42d4ab19214e2fc5a87f19224c678b91ce364769d64f8568cb1aa3b4254b583a8852e42bcad0b5354458913a46c8538d3324c70699ce1aa39c66c9d0cb1f463889156758cf15a37434c659da2e4b30bb86992a26c678ad304668c70d50ce758b518a132768b91ba5d86c8d31822e43045e89311e324588b919e4f8ab1662bc1d25a8cf1063140fe4f8d5304498b116626c4c88739c668bb1da31cd1))))
(br 105
(br 114
(k 1 0 0x0)
(br 115
(k 6 15 0x99334678c9095176608538a52e432cb50830a7304658b91560d6468539922bcd10a1176234618af1122d44d89519a32ced0b51926386089511e13e5b8b91365e84684a91e31c23cd113e2bc5d8cf1da2f4b3)
(br 102
(k 5 15 0x3a433c7094a2e44789507487711a5d9aa29c588bd07b11e768749562cc628dd)
(k 8 24 0x126374618cf0d91ba2ac498b714e22c638538cf06c85b326c686796a768c71562dc4f03598e3b4eb18a568538759ba3149f07598e1c26c8cf0538972b4419da1b23ac9f18a2e8374538cf2b4638b31c23545b8b918a3c827ca71aa24c4286a99e11e3548d0cf29411e538d518e6c8608a519630c638af3b4629d215a3546e81b4a51aa2b4cf1663b46c87696a1d65e8b918a5f86a8e116a2f46c8ab15e2dc2fc5a89f14a748c52c414a364e91aa1d2588b30b5162638509d618e364dd0e91b22c48d0e90e9304618dd3b46290e0459aa1d4509c22bc10e11a4798e384528589aa748c506c8bd2b4629da4a85689517e2ac5a8e10e933c2b4af16216a5c87488115e6a8b717a3146e976142364438678a110a254c113e2bc528c716e2e4658d50ed3ac708c53242943f89f0cb31c5e8234538cb3a4448c916227cc287b1723045988518e374b715e314d1))))
(br 103
(br 117
(k 7 17 0x12a16e748bb0e10b93a4658bf1da0ce29cbd0a73443444487517e5aaea2ea3b45b90e26c16e748d91c22e4418e711a3b45585f92a3348b0671722545a84315222c9f0b517a254518b708f2fc22ca530413222c4a86596e748659823b4304e10e93346c4830e927c22cd10cb0ea20c5f96a4e8c5)
(k 8 25 0xb71362243c97b0739564c8a304d96e28c5688f3243548b0d515a618618e7172b5828ced1aa334810e515e26c1442dc810e2136b88d517e294358388fe12c1ca1d44f9364c99a7480ee7499a36430c6484b1025ace50d52aca905799a2fc5588d14a2cc5685b9aa1e45a88f0b931c7285799219276864952374bb0729ce324638d918629c5a8ab1ba3a4d118a19a2b45f8dd1ce1ce3946a8bf30c2ec729da0cd32472936192558768e716e2f4b30409ca374d10c91da30c5a8cd1a239cd918a3d82fc648d11ce35439c5f87498626c5994a19228c6c8b72ac2a4ad394364b518a2f4cb0e508d294578749922dc294ed0e917e5c8459862ac688618ed364394769aa1aa2e44a8bf1a25a8c53042bc548990f22ecb58711ce2144988b1963541dc3c89f0ad15c4b8950792fc6a8c918a608648ab0ad2e429ccd11e30c6089f0c915a2e4b3364e1))
(br 101
(br 98
(k 1 0 0x0)
(br 115
(k 7 21 0x1d64e8dd2de2644b84a8bb3046185d97e2945b8ab0bb2d4518cd0cd13a2ec2344e9d62fc23c3e8b11d2538b52a4254528a910e2743f8b116a688648c316e3ac4383f8cd2ac2ac5487d12229cc1176728448951362ac5f86896e2945183a4672a47098e1ca2c42545aafe16a34458b1e2ec3947d09e11ec68be8eb2742556d0de374b30a516a31ced)
(br 91
(k 7 20 0x19a2446189d1b21b25f84e8d52345e8bb39430ced1120cd102729a21ca2d44784788914a468ed0e52f43949d0e52fce90911362bc5d8c71a229431cb516630ca11ba17615a4586a93a102668b31da758354eb13a3747499226431cb1)
(br 97
(k 7 22 0x1662ac528a310e3440ba2f93a25ce516214a6c8d51c23ac364b50bf23c768688ad17e2844e8b11d23846a8b51b2578388a711a24cc28652ee2544b8b31423445288f1623546c8eb3343a45f8a50e929c518ed11e254438b51a2384bd0468bd3947598214e1dc598d117a354dd)
(k 8 21 0xbf1c217e24c12e7297a2ec598c118e1cab68b528424c7099a1ca2845e8bf21c58821c2fcbd13218c708cd25431c5f88d1c25084a9927586a9b212238421c499421f4ed06c94e21c1eceb18e3943ac930e11b25285f8e50a135421cb53b431cb10609d63b4bd2b43b4324af1aa2c4668d916a384d10639261264a85788f14e5a84e9da15e18e7284e96a16a769321d611e25ccd2f4284579c21ca1c25d8ed16a3645894a324e904384397a1fc5f88f3ac528cd0eb1d2324d91aa1623b8d108b1c2639ba19a0af3a4508b31125487498e2c4688d51da304648dd0a506d31c5f8ad1ba6c86a8a115215e6484494e2b42445287f14e748548509da469ca2d4ab)))))
(br 99
(k 8 20 0x374668bb16e3b46885f9b23242a4668c93a4324748ed19a2f4770eb27c2c4648649d223c5e9ce1aa2a4588c919a1863345b9d23643acd108d1861526e8bf176344ed0ed2f42dc668dd1da2f45d8b104a962749ce19a2c46a8c31a215a374eb17a3242845889f12a2f43d8a939c2a45b8c314e19a769d22aaea1d63a44c8d10b71623a4e71da2944a86a95a2f4669161462dc324d515a3ac618ed0c919a2ac2fc758cd24c5b8c33a46e85088f0a12dc6a9a2162599ca0671ca324e915a2143b4d914a2c428cbd16e30c688eb2e439c214e916630c394468bf1a25885892a1a2528ad0011922fccd0b11862ac6889b1666a8bd0669d2344ed0a1374374334e91ce5484c8ed15a2dcb91b2578344b70a715e748b91662b45f8c30af15a2a46489b1663445f9aa1aa768bd0a11a22a4dd2d4628e1)
(br 97
(k 7 20 0xcd14a25c508991ce1a25b8bd1822d456819a549da1d62bca71321d6688bb1826a875972182394479d20d50f224c5e8ab2d6394cd1222a4bf0cd2c4334728568e52ac0bd394ad1d24484e9aa2d42ec769d617a3d8518eb2e4394b30bd1ca24c6a9820e5304e73846286a8b909f384294a719a3443f8c50b31c229c688c5394738314e517a3547397e6c8748cd0689261ec448ed3ac3b4a30429d65a8204e918213e468539622f45f9b2314dd)
(br 95
(k 8 21 0x2ccad0d93b4528ab1ca0a719a648bb1d62e42b4d916a5182e4e111222c538b31b22347589d15a2d4c10b30a1324b70e116a5885d89f16a2dc598ed14e274e704b9da2b45289d1ca2dc5896d0de29c739d20af3b41365c89f15a6c83e9822c45d8769d21923a44a8b919a2eca70bb39c25c488b110a334599c2091394588ad11221c4e8c11563247396e1365a9aa08b1663ace50fa224498a11561423ace90f62c44a8e71c22b4bd18a0a51525188d1361ec498811162cc5587596e2c42f47589b1da314578b10c5334e905b9ca364748e718a608d50459ca23c768c5324dd)
(br 115
(k 7 22 0x2bcb9192518e91aa091344528bd12a2742ac4194e2c43745887724c3445789f3542f4e504a89f116539920bd344e90af384c10ab1a25a81d4c114a2c44c8c90b1354eb0e91aa4d82bc669a219a648b50a31ca354648b130416a5195613a748eb2dc6284c8931461e4548e90cd2e43349b1da2d4274bd112284708e518a374bb0a31ca1a25b8d50e52a44e8ed0e52e4394af16a2ec708dd17a314b3)
(br 117
(k 7 18 0x17a274e91323845a8d5172324628ed0d51b22a4768c52dc17a344ab1aa1ac448a71da314a30bd1923545c8e112a3147688f30429c2b4d516e384478709b21d26e8c919a314769162c41566a8c10d5344344bd1922dc768c50a31826e9661aa3443a4bd0a72dc708ed18a374bb)
(br 118
(k 8 25 0x7d1ca4d89f07e23c4c88736474823cd12ec528429c23742dc4b8e93346287497a2e43245d8951d23746a8b918a394ab0d11763542dc688bd334364c918a3846e9061aa2aca30b91aa3047084388312e354488e117a294284cd17227cd90b9192394709563146b4519ba598334bb1aa1c2688bd1ba2e4629260478a113e1dc4a883334e9172344354e50a12cc558bd18a3743445089914e20c528ab1ba21c4f8b918a394e10429d220c468b70973547089f172314528419a2608d90cd1c2314608d51ba364a30d11d21a2608e118a374bb2bc3046e8d518a364b5)
(k 7 21 0x2ec5082ec9b0ab354418a73a4588728af0b12e4d10e53842245c86b0f629c52883156244548a10cd15e394bb15a5e8b505c9c22bc7488d12e2d4689820e53444d8ab14e2a46089f0e53844b8cd15a6482e46685593623c728b13a4344970833545a86a94229c568c9364384688d92cc628344458a50ee2f4668913945a8d91922bc558c51aa384dd)))))))))))))),
(br 116
(br 114
(k 8 19 0xa71362d45c8cd1ba17a5d8ab1d62cc2fe4d85c97a1a4588dd1a25b86e8eb19a38c5591a17a61832ccd1ba2846087d09b2ec628508c938c5e8eb0d917a618ee1ba2f42accb14a25c598719861ba498b90a93346a8b12fc1a2374a11d62942c4a919a3246199e11a1f42cc5c93229c5b87b31c344618a517e38c638dd19a2ac214618bd3142d4d50cd0b9284628bd16a4d93e1922fc638cf08d24c4a8c50a516a314cb1b21b233c6e96e16a364348953448f)
(br 108
(k 7 20 0x2cc608bb19a1826988d3b4234b517a0d325c21cb31b66a8668b91dc2acc51ba0d526c5986e98a21cc309d0911565285e96a1dc618478bd314b70ed12e4c86e96213a2dc5288310e22c2c49718224c5c82756f07e1344b9666b8e7041972284558d716e39cc7)
(br 102
(k 7 17 0x7088d16a2f46586592610e548d11120ce2ac518eb31424ced1c612627c368bb1a238c5e8659520f2274ed0ed354bf0469962ea4998e1363143b48d16a1da1ec5583387926c5d8c124c1bccb05a93e2ecd12cc3443b473976314d30738991c62143b936126548bd17e374cf)
(br 105
(k 7 15 0x1124f8a508d05f1725a94e1a27383688d2a4136468a114a14a5899e36c3846588113233c6b98e11e18e738688935b46d8b125427c4698a0a73044989713231c6589518a76822ca70b51427685c8cf182498d106f314284b11c25685a85a8a13b4678771ce5d86789b16a224638db18a2c4d5)
(k 8 23 0x234678d50d73b4708468cf08d1546a8659da385750c91aa4582a45f8b111ec38e139c1da4585c92623c658a12d42fc15246996162508970fa11a738ab0a132432cb5091354284d71c24e85088b1922547395a6387914a2f46e8c509f1ce1ba1cc468509521f4284d12fc2f4ed0d11c65385f8c91c63146d8ed28c27c688b112a2ccd70549b614e6487d0bf39c768e131c13a648538b535c708bd1da36c6892e1c239c5f8dd2ecc10b708f2445e8b513630c688c51760b135c4a8469923745e8d50db2d419c9b0d530c27c5a8cf3442145a98aba85d8678bf3446188518a17e32c3595226428c9b0b714e30c6892e31c790b51963741dc33c6594e374568c92f46a8c522c17e6d8d117a3146498217e27c5d8ab12a2dc2dc5e99636c2fcc116a2b46e8c908535c2ecd5274eb)))))
(br 114
(br 110
(k 6 18 0x19213233c558bd1b62cc4d86498e2fca30991365c8b50df34422c4c82e4853443e8a11565b85e89914636c718d919a498910bf0932cc638a112a39c408c91be35c28cb10b32f4264629b6608eb)
(br 108
(k 6 14 0x529962e44d8b30cb35c3141dcc130c36cbd0cb3b424c608bd1aa32cbf0ab17e30ccf0ab12226c5e8c523c6bc5c859922284418ab0a11da344599362642acb509b30c4785c97a5b8e7)
(br 100
(k 7 18 0x53824cbd152658499da254758549c61425185095e11e2047598a14e3145e8a915e738738d131c32c23c9317631c4a8cd1da5985387198237cc305191e2bc6a97218a2a45989d1da334758c30cb1da578c72ac1ec478ab10624c5088911a39c588bb1a23b4cf)
(br 113
(k 6 16 0x2e4508a90ae1f42d4bd14a14a35c7b10210a1be5e83e8bd3044498614e2a4619b61ae36c618df27c36c8d0db2c41426586d9aa2ec26cb9186558758cb17230cc5)
(br 92
(k 7 17 0xc506294630cb70c53045a89d14a2cc5f8ed0a303f871314b70af2ec598bf3842f45b8c51862ac488c107d26439c9f0a9274579b613223cd70e710a668418a90f22845a8d717e26c2dce10bb3042bced0b736cd50930933047387713a354d1)
(br 89
(k 6 18 0x182619c22bc3045b97a2ec5286f97e2ac4c8e71ae0df0be738b732c35cb10d71862c4528bd36c2947389331c17e608c333439c4687396e2c4528d716a384d1)
(k 8 22 0x39c39ccb06f962578d11c21be32c8b19a1ce35c668e136c758688b10b12ac37cc11d61426d86d9c216e2ac708c11b6182468738e129c3846d9be16e18c6a9a23c82acdf0f633c2acdb0bb34436c689c23ac8918ab486786b976344538b70d11ce588c509b1962946d86595e33422c6589f1b66b86f8b7182334e16645a87087096e1c2608738af36d891d64c80f2558558a51166789916a314284bd15e15e5b9961aa588d70d71962dcd10d514a5a43549b3842ac39c7b1822946b9b63aca90a91a23145885797616e2ac638d70cb2bc344bb2841f4668d730435cdb097169284428a5182708eb20c37c5f8ed12e29c5b8db1c23ac5288918235c2dcd130c2d46d8b715631c678ed17e35c5784f8b51ae2146d89916e708e70c7344284709763ac618558991d6384cd0559ce2ec688c31b63ac70982498314678ab0ab32ca917617e30cc1162182314529c21763046289b162384a11d6354a3)))))))
(br 112
(br 94
(k 7 15 0x15e16e374d30eb5ac3d8578eb1da38c5d90a2d46c8cd13a1263745b85b92a274618e330425c7587594e3b46687597e122438b70b734ccb0c319615a698dd0972dc668bf1726a8e70891a229cc896d14a18c5086f0f617e5985f96e39cdf)
(br 106
(k 6 17 0x1c6364418891a233c668931861ae6089b18a1b25c8679621be334bf0eb09f24c6796e0c33642dcd31ce27c588bf09f37cb3)
(br 111
(k 6 15 0x1526d86594a2c45d86d91212e6c8528f61962b46d8bf16e364b30db166224438e720432ceb0893442941b6224af2b46687d1b2234648e712a3446599e19e36429cc91a2254588b51ae34c9d)
(k 8 23 0x4e86694e26c3489713e2a4468eb1422cc5cc538bb12e2ccd305299e152698eb1ae19a458c313e186628e309d36c5995e2543146d87186d95e668b31762fc204758c530c768488b116a6e8b928c374698f2126214c90b31ae3246e834c6d1921ba4299e2a4bb8651022e41dc4a89f15230c538ed19e2fc649d65b825c4e8b91c636c6695a33cd90a315a2ec768b718a2fc678b90cf1923b46e9d617e2bc568e31da668668d319236c5c87d10a24c34ca32746884b8d7364990459661b22cc9d126314518d713e2bc538599a637434cb70cf1da7582a4ad2fc2bc538a917e3646899a658428a516a2746687d12a25c4f8578b313e15e15e49976176bc85d8c632e3d85f9c63acc50bf2e4146578cb0a55b43d8b90fa768669861a63b4dd0b919615a5d8d912e2746e8c335c31428cbf176374548ed1665b9820bf16e2244b8bb0951ae2fc5895215a15e5891612a4f84c85792638c5c98a324c1142234e7))))
(br 110
(br 100
(k 5 12 0xe31ce3b43c8810ed30438ccd16e344344364b119e1b2629be16e334b30830c139c6d8b91562ccc7)
(br 109
(k 4 10 0xc719a16228c5688513231c539d6182698c5)
(br 104
(k 7 16 0x8315630c63863b220df2ac4d8d3186294910c70912ad830d32dc31c558b917a2d4618eb27c2d4718cb14e2dc2e4c70bd34c364df142568112658d937cb10e72cc2844e8c733c31c768eb2fc39c618e309f34c3e8c717e2cccd)
(k 8 23 0x1126f8ed34c3c8699022f434c8b0df2443146396617a2fc478a518a3545b8d719e30c6988519a39cb90579865583c8e732c2bc5a8b91022b44e8528b510e2b4df38c2ac6a8b517213e30c698b92742e4b587916a5e8a51da03c88b34cbd13a3b4930488a71e44198a18a669d605197e768df15a17e7185a84a9a628c5e8c32942941648712a2642946f9162ea6389d09d2d46295639cd906f9c61c627cd31662f4768e71aa33c5c8d70b931c204628b936431c7689d146364469d650830ceb1c61be6c8334df16673845828c8b21c2649f18a0952bce30a32f437cb306d364cb19e08b32cbf0e71d637c5f95a35c2745a96e354b10538772c46c8c70579864a85886917234c4a8d921c628850cb18e0d922ced1a630c6f9222cc39cd70469da39c6f8c32b41325387597a3b45c8d918e314598f218a6683aca30a739c930e72fcc1))))
(br 108
(br 115
(k 1 0 0x0)
(br 118
(k 7 18 0x5986488d093284678599a63446590e28c4485682eca12dc4386599e34c4a8d111e3e8699221922546588f1a22fcab08f15a2acb50970ab224182558ae1a46894a1be10e2fcb70c92b45e84b94a34c658a316a2546881e48317e5593619635422ccf14a2f43d8ab146126638b32e437ccd)
(k 8 18 0x2cc5a8a916214a568bd18a2ac1f44397e35ce319a18e2fc648d718619a5586b8b714a16e2fcdb0a932c19c6b8b71626184b8d714a26c3d88f1325980ca4d8a514230c672ac2cc835d42b44a8a10e326c528c90c535c12259986234658cf08514a1b65b8c718633cab1e42b4294c519a30c3d8ab1a235c3146b8cb2cc678d522c5f44388d13628452856992146618469ae33c9d37c1aa18a468d719a19a438cf17e3c8bd06d8bf2b46783c9962f46ab0e1f411e30c5b98a1325f8cd0cf35c658509aaba85b85b9aa2fc658cf1a23346b9161b630c658ad192294294cd12a16e26cd717a3549d0a519a3546b8cf24433c6b9627581d66b96e3046a88718e2fcb9)))
(br 106
(br 113
(k 6 13 0x12a6f8d70952ec6d8911922e437cb50a112637c5d8b91a236c598c53042bc2a4c517233cd30c31da36c3788112632c628bd1724f8ad)
(k 8 22 0x344738bb1b633c568c50eb37c3046f8c70a611a7598917a2d42dcd10eb2ec3ac588bd16a334cb1e41425a8e71561a2608759363343b4739b61ce3ac284d10d1254628cf5a432c1b476856902344eb1823357922436c3b4eb1be1ae6890609517a3443483c8b72ec449d636c769261b61b66f89b16a2ec688e72cc2ec2acd116a26c5e8c11662fc4a8891b635c7686099a33cc30b10b13ac4f8c5166166638cf0ab17612a758b339c1a26fada24c2cced0c31ae6d93218a32c5b8c109f37c598c719e2bc668d70af0c128462893122344ed0cb1ae12a5d8d1166738598eb1da35cb52a435c628d118237c6182bcdf3b430c639762cc6d8759ce1d639c7699a32cc90659d624c5e8e719e15e2dc478ad2ec598739b62c42ec598db192204df16a6987385d98235c618db0bb17a2a4598db18a22c3e8b134cb9))
(br 104
(k 8 21 0x6396a34c608b717e3346b88b1762a416e2ec479421f4438911c61426b826ca11765a8cd10616e3242648b15233c14e699b62ec8506b94226cab09b16a34c718cf1b6324cb08316e36cbf0631a61cc668e31925e9be18223c5f89910e31c14e5e8cf1b6314df1761be4d8609261322f45288f2b4264c93ac0935a45f96e16e3f8912de1e44c89d1d62a46683c87f0ce2244e8b311e19a6988d19e658508a50b9174359ad0a7644c185f9321e427ccb19a14a6b8bd17913224c69922609ce15620c5d8d71861965f8c911a2845e85d89b334ed)
(br 102
(k 8 21 0x1ce204628eb0e72c4638bb13e30c548db16638cad11a16b0e72e4ed19233c5f8a50c317a36c769d62c4718738e32a4a305e9da39c548bf19e38c910bd0a72c4648e31b6162112598c317a2ac488c91c6429be1ce162568a90cf37c538a518a2fc698d718e38c2445d8d31c676932058986538c915a14e628db16638c34c4f8a9176294418b30e316634c6d8a531439cb93b43acd717e37cc10791d634c7185c85692638c639ce09915625c5c86739c718db31439c5c8c71b634c9d0bd18e274628e325436cb30c5294cb)
(br 100
(k 8 22 0x2b4428bd0fa718d306998e608cb0cb314578b71ae2642f44788b0bd09b33c4098a17a4e8b10bd29c12e6290e19e5b8409422ec2a4c304e95a32c274678a529c4488310e22c2bc8f08f31425cc336c638d737c34c950e31ae5c80e2569b628c4d88d17234c6586d9be2dc5d8e30ab1762dc718d715e234c53ac2dc658a309115e2dc2f4a35ec2bd8d0e6196369690812a44586992e214498718568bd29c25cb115e2a44c98218a36c698a316e7585688b1421164d8458a315e468758932dcc739c34c4b88f15e2dc204619be38c1c62b4548af116739821be33cbb15624c5c9da1a61a65186396e2f434ced0ed3046287d17632c618a51ae2d4b3)
(br 98
(k 8 19 0x7689112e2a44d8a315e2d4658b117a30c67832c32c9706592214a4b8921962845d98233ced16230c6b8b934c1962a4498b9304e70a909936c5089b0db28c152409761022a4c3044aee36cd30c30b317e5e8e716e152284479b61b64085995a4b8618d31ce6785a8c31b634cb137c19e294a311e21c608bb0cf1626f8c30b12045586796e3b42dca708f16e2547691a1767382bc7916a16e499731822442b46f91216e5c8b11a66b9d60a53042d4698ed14a518618a52c456843976182738d70658a334c9f0bb14625c588bd2fce3)
(br 118
(k 8 17 0xd70cb1a630c4b8619c631c21c6599e2e46d96a2dc34c294e70e727c234db0db0db284af0b32ac234488e32e45b87398e37cc105c98e37cbf0b71a616e7384b94a27c5d86095237c678bf18635c7d12a0a11862cc234c10b52ec33c4b8b32a44a8678a91e4234658b5264d308d06538c5a85490e33cc71b61b62fc639be1426b86397256837ce318226c3e8e70e71c6638cf1b61660f25083c9062bc3044d93e15a4a84a8e728c2b4609521826d9a62e4bd)
(br 117
(k 8 18 0x9f39c498a515a30c36cbf19638c6f86f85f88b08935c468e333c6d96a196638658a51a637c678d713638c638912a45d81f4a914612a27c5490e34c2b4509c630c38c5a899112294468a333c26414c439962845d8c319e738618a913239c4f88318e186568a31a633c609b65885b89f18e2ec538739b61b6528ab0e730c718b506592a2dccf0609b633c468711122b43e8e316234c2546d9322d42dcab06092a529ae5c86f8c715e18c10e639c60e231c5389527c32231cbf2ac14e6f9ce2e4196718b11ce26c5084297e1624086f9522e4cf0df30428c5c89d1222145f8a1152304db0db19e30425ccb34cbd)
(k 8 26 0xcb17538c3b8972ac37c951261c65087d14e27c5c97a1be678b70df2ec4c85e8cb1be254678ab16e638d304397233c618bf1761766f85098e2642f4e30c71be548cb39c2f47189719e2a45b8a31562fc6f8b30bd2ec2e4cb09930cad06585498627c2acc715e1f44d8b92f45d8a519e264518d30df12a2b45d8a314e25c528e719e34ce316e5886f8cb14e2ec4b8c70df33c4f89916e2b46996a18e2e413e29c319961c632ca908f30c38c990a519623c254bd0c72b4d339c2b4b50a918e32c5e8b313e2ac4c8b92bc38c2aca51522cc5897e1a6264b71be6087186095a1a62dc4c8bf19622c4b8a516231c569ce37cdb05b8c3166608a114a2c4658d315a31c5c8df0ad38cd7))))))))))))),
(br 117
(br 115
(k 7 20 0x658a91ae34c5f8a31362ac354608ad19a3246f8bf2f42f46488319626c3589d22c354890ab0a32fcd10bd04d97a518519a23246f89312e6d8608a90a92f4658b70db17a5c94e196678c30d51ae33c6198a13632c5f8d718a3346a97614e13e3548917a36c47864926314354bb0bd2fc2dc6593a30cb305a88d22c508bd186126338d3152344c7)
(br 109
(k 7 20 0x136678a10cf2942dc9506b96e2544189316633c6e98218234c538912fc6f8ed1021be688d90b71823b4cd18e1d26484786895e0f23445c8c95c44c84d9d22ac2643594217e6c861912136498529763b4ad09b0c21723f8ab0871d4498bb14a11a3a4a7142116304cf19a1d25f84c98e3b4bd)
(br 105
(k 6 14 0xb724c688648bd31c5f8e311235c2f48506897a3746b98a17e234a709516e31c5e8b31926a8468b918a678ed)
(br 107
(k 6 16 0x6a89319a2b45c8c913a09327c6688515a2d44c96e0b73a45f8b90b7324d90d918e4a86484f9727184d8df1b25d8498d917238c3549511a20cc50931422bc2049b16625c4288d13e264638b52ac3046c8b913e678ed)
(br 103
(k 8 27 0x29c21c5b8cb59c2bc83087182314658f20a727ccd83c9065fc2f47686b13da909d08727c278bd14a3b46284217a0f26f83c94a3b4628b70bc1064e8bd1da3159f07910e13e4e8a518a3b59108d13a2f4768c50f417a3c83308310420da90f61da4386c8ea14a21c628d91da1ec3589e2584187693ec187f0bd1be26432c83182234628ed5d42f42f4558a11721ec6590617a4f8ed6342f44384393a3b4628b21be2145b89911e1d43d8ce1c20e11e44c8ab1421ec831963b42e48f08d14a358ba106314528ed11a1da4f84fb060df1e46709f1962dc60aea10631420cbd0d62784c8cb1822dc5d5c43b42dce11962e45e8c12541166c84e99625c3a8e10cb214508831a23b4528bd2fc364688ed17a5d8264b718a18a608bd13e38ccd0d10a52fc4d88d0a912e538b70548a51425e89d1963348b0bd1522e45b93212a5785791215e6185393e7486f85c9d22ecc7)
(br 101
(k 6 17 0x2ec2e459c2c9b2384b7186568df16631c748538af166364618bf14631c609ba1b2234598a31822b453829cb7374708539762647199a1be38c648c325c3644a8dd1925a82545a96e374618ad0599b2458c71766a8ed)
(br 97
(k 6 13 0x813546f8418639d2598e117e1be4f84689f1ba2fcd90499aa3a4354a313e2fc639a21d237ca908717e27ce30af1423644f8df1c65d8ed)
(k 8 24 0x28c29c748c10439aa628b919223c3f8d915238c364628e31923449709714e21c5188f1c26e956156334748a718217a6a93e24420c688439d22443649f0e937427cc10a51462d4538c10a73545e8e3334334c92cc768688d513e3a4649be09f14e1927185989b1c62b4c524c324718df0e3384850b33542cca10df2a4334314ad0a73a45c89919238cd91da5b86e8568d5146628891be18a254b7172166304448b71327484e9921aa1e45c88313e132274c911218a559a23b437ce31b2578688a711e224508689461367486f1523245b8b90d12b4528569c238c2bc628d537c0de2b47912a2340b21bcc525c5389f3643a46a8b71c625ccd1da5d8748204bd1be23c529a217a708b718238c27cd90d90a92b44a8bd1a238cc90b5112344dd1da5f8438df0ed2b4224599aa38437cbf0b71be2cc5f8e31c2648324ad20c37cb90bd1422e4bb0a1172748708d1254c7))))))))
(br 115
(br 111
(k 7 18 0x7b1422ec5697214e2f4629620d518a588692f220c519161ca6d86a9260f22cc5d9361722c46d93217e354e11d21721222a47087a2c43845c8b11262a4358a61721f45488f19e384690e11724b85389314636c70ae214629c598b111236c708b9204cb06789f32c5d8a10509c24587092626c4c8729b63a47f09914e2844d8cb16e27c3e8e51d2334d303f98a2ec25cb11260b91ec4b9521165687499e31c2cc748fa374c3)
(br 105
(k 7 19 0xb73442dca114e2342dcc91521b61fc7189311229c68946192658659da11a748e50b709f2ac448bb1c6668748bb19a3245e8e525432c2646d1661da2cca30bb2dc24c448db1ca2ecab18e0bb2dce32d42d428c7f1ca0f44a86d07f2dcb785f11a3a41fccb2e42ce3343e8b719627ca711e24c63821d6738c27cb50811c64a8d707f1762847697a1da3346b88318622449932608cf0bb14e2cc648c10b32dc4c84c8c12acd5)
(br 99
(k 7 20 0x6d95a13630c478b5324548568f624c558bb1c63441b65ac8b0dd30c718ed1521360c2618a91762f4768e319ca30479862ccb10e3274344598ad14a2ac2f4a31622ec2cce30b12746d8c32dc7085a98315a126588b30b7166688529462ac4185a95236c718e132c28c768830bd30c254b11262fc2d476996384274478a1106719820c12d659c388752c42343e9522dc708ba99219e458cd0c9182568468a90fe2dc3e8e1274e9)
(k 8 22 0x19cab0f20f20f25883c9a219cba8c532c1366799215a2c45b8a11ae33c5e93a09532c5685e99e2dce90449a23b4568a928c2c47497638ccd1162fc618568c50549465388b11e2dc748c307f1062c45d8a712228ce317e2d42fc30c9517620c4489715a3144e9c2156162618a31da6e85e8890b130c7484f94623c629ae1162ec4c8e11861620ca4e8d718625c539520fa264529c60a91845d84999a25cc508112a294910952d42445189f09f2ec4b8ab3b4cb304598708cd1262c4458b913215656862986324688b319e2ec4d8598d113a324408c51060b3274a918608f2a4c109926c21c21cc119e5684e8b52fc3043d9561561e46488318626c5a94a1862a42b4b322c5d99619610223cc91a22e432cc10b31566e8618a125c5d9460f62ec5193e72829c6184f0c21cc3c89718a32c4a9ca132354658fe22c4489f1762dcdb))))
(br 113
(br 95
(k 7 20 0x4b8b514229c3e8a5172608509462443049d17a32c578d70e91963045089d0dd3145a8d73943142d4b719618a608cf34c10e3b4930a52845e8e91c23246d98e04e8a31f4598d71965b85b98a224538dd0b73246d8ab10e6c82e44897a2c42949316e3642e4b51763a4df)
(br 107
(k 6 23 0x298c90de5b89912e3846a8d119e314458c31562ec0952c46896e698a10912e4598bd07f13228ce50e931c27411c4e8b71062bcbd1d2364df)
(br 112
(k 5 11 0x29c578d519e294618c50579621d4418e93045d84e8a73642dcbd)
(br 85
(k 6 21 0x2d4628b31362e4618c914e1a6658831b63a45d8d51ba2941aa5a8c50af30c6e8db0a332c599ca16a5b8394cb1763445b9b21aa678bd)
(br 75
(k 7 18 0x14a608c91d22645888f1b612234c6c8bb0da274d50b11b63a434cd529c30caf0d327c2847488f18a30c4982e8a50fa2647f0c51864f89d39409f17472972364749be34424c6d86293e3444787b1927686a8df1a2324dd0af1a637ccf)
(k 8 21 0x1aa1526f8b10b30fa27cbd14e3446288918e0af16e354c10b937c6886898e36cb50728a31223a4548bb31c37c728d117a2d4d51621be2d45e8d512a29c4785e93e16276986186628769b618e679420b911e29cc71522d4b78bd0fa3544f85a84094e30ce519e3b4c90b710e24421cd518a1aa394a518e23c6f89f3643645182cc9f1161aab88890ea1724386c96228cdf07d1be728db3740ce2445996e59c508dd0a324c4386a9323b42dc7699215e588648b727c2e46e89b1aa24cdf0c9162678768991622ec21cd519e628c71ca6985a8e51ba27c588db0b7324288578dd13e37c27430c7f1aa31c4f8df16567058895374608a914a31c34ced0b937c8706399237c6a89513e374bd0df18e67828cd316a274588a51862f46798a1822bc304d31ca1262c49d17a10a6389f19e5082bc648b9394678bd3a483))))))
(br 111
(br 101
(k 6 22 0x4f9623145788d1a620c5f8b51b23944b8469da12e648438c913e1da629721da4986e8b9344324d709f152344e10c911a2bc489b618a2343745990223c324970792e43948b30c26c4e86c92e2cc6e8c51862e4cf)
(br 109
(k 7 23 0x6c8b714e21c518d31863b4478d51762fc488cd18a2c412e648b11aa23c2b4c50972fc5d85894e3a4850ad186244668c518e498628c31624c85689b2cc192568569c214e688b31d23b46c95e19223c5986a9862dc2dc5991211e5d8e928438433c709922dc4786a98a2c47686495e19a598408a719a2dca10c92ec324bf1ca3a4a5)
(br 105
(k 6 20 0x18a17e618c92e4728dd1a233c5d8e91da27c374b70c55cc1a25e8e518a604b98b30fa3546e88928c2fc5b9261264d8678b91d2344a708d112176344bd0ed2642f4409625785e8e51762c45b8b91863a45dcc5166374a1)
(br 93
(k 7 18 0x284498b3093324708509122444785c9aa33c5cc9b0c92948b13e18a32424ce11aa2c45a86d1521266885297a116384d70c91a22f42945e9c22c4671722fd750a30da2944985c9aa30c598cf394224568b90449a2355730c920433c648a518a548509ae18a76856986578e9)
(br 97
(k 7 15 0x234498f6264478678b31ba35462825cbd2e4314791b23a48b0cf0932644b8d91d24d84b8d91da2cc6e84785f16e5c9020b92f4394b31ae2fc3148f0bd3b4748dd19e4884b89f1aa2e46b8ad16631c74942097166628d91d23242e4ed16a1423245a89731c2bcdd0972a4b1)
(k 8 24 0xa104f8d52843b44f8f6648499121724c82e4bd2443b45c9060a32443b4a120424c6b835cc92f4508d519a3148b19e08b29c5785e89928c638479ae354204638459725b85c9ba15e6786493e334d10c9142192688d7106548508d51ba2d4668ad1da5884785b98a2b4354b90459da5f8628c91aa518d10ed1ba5884f9ae6c86a8cf19a2c433c629b21aa5e85b97e172508d72cc1525088b17a5e4b68830c61bc4b88f10e1b24f8d115e35c204b70af16e678528cf1125686888f2fc2dc6c8cf2cce11d21462dc374d519a2cc324578e51aa678d70cf16e2bc668d91ae354e104e98e33c33c8d1ae3846686e96a6886898a3a49b))))))
(br 109
(k 8 20 0x25ced1923546e85f8ed19e3745998a6984a8850c92b46b89b14a2f46e8e131c34d6f02e4e93146a8c7186324678bf0c5384d90d31b2324688e11ae1b26a8314d33b43a4dd1fc15e7683b4a11d2528cb0ad14231c658b31aa314970579da29433ce91b22146390e1aa1da468e91062dc638d32e43a46297e11a6b83e88b374619820833b4508448a528c678dd18e25c6a8768d3304598709561822dc558b3314658338af1821e44995a1c26c99a18a3b43b44b95e18a3a46a9a618a6c8cf0d32f46b86099a3446e9220ad1d2608bf17229c3b4d31b23446485099a14e2e4d5069942628b317a31c6b9762d61742e4558cd15e3747f0d522c2cc5510e1ae388668dd1ae2ac4b89f0fa3785c86b9aa32c9b0b113632c5e8dd1761ecc50c5384354658c713e2eca70b92da17a608e11962b4419861aa204c185e8af2443c8d91861422acc10592c42b4e10d518230c99234e5)
(br 107
(k 8 24 0x1622f427c5e9821622544b8ad0e93044d8a11c263833c699c22f434ced5bc142748c90b1304708699da3f86386895a34c448bd19e458748930c93b4688cf244182c38792d21ccb78d32cc1a6658c71c22b45b8c11aa3445996a12616a708bf1661266188f0bd1361ba509820c120c4c8d1172428609967281f4b11ba27cbe85f1ca2d45988b19e2fc5b8c91c26c83e861132284568d51ba33c5e8c90e9304708b51da1663a4ab1261c2354e51a64e84f8c71a62642c4e10d31c22e4488830fe264ed1661862b46e8ab1da2cc384b13946a86c96e1b23b4568a11aa2dc5996a518748749161f45c8c91da3444c8b116e2745a8e10cf1562c4708cb3942f4748b71c2698d92bc3945a84988316a204658d33b4608558ad1862744987d1a22d4e117a1aa488769421a25c84e912364bb0bb0e11963645d8b719e21c5c98234c478d11220cb34ced3143442dcd31ca304658c91ba364cd)
(br 105
(k 8 27 0x4b98a23c5a86294e1d2214548991762d4b48558e91363143a4a13042c46098e14e4087491e1622d46086098a519da1d2304628ab16229ccd09711e3045e97e1d25c86286298225cb385796a2a45f8b914e31c748cd32c31c5e8990e9314608b930c1da214588c13a43b4d919a314cf0668b93a43a4cf2dc334618cf1023042bcc52de2f45a8749723646386c91223c5b8cb3542f4608d516e32cdd1923445985786097e2f423cb714e16e598538bd1666a86a92e13e16e548d11466e86a8a71663745099e708e5)
(br 103
(k 8 25 0xc68ed12a1c25688716229c5c8588bd15e7484a97e1da26c4c89513e2fca10b117e2b4ab0891262e45798a17a618769aa608b310606a88b2842cc5395e748bb1822f45289b1da1da4b8ab1c26383a5872de3b454992344254dd05d9da22c418b306592e5c87695630c156568c117611a478c316213a599c2374d90528493243247494219220d7d0bb17c324558c15a4628344c911a31c628e6182314638ab16632c9b0a10b126c870608a12a46c88b0c6234768c9162314bf0b116631c628ab3741624d8c91962ac628bb0cb15a688d92bc3142bcd11522ac5f8d9182619ca1c22bc508a51922fc5384d98a1c2304931aa1065885b9ba2cc5d8bd0569321ac3f96b1662dc284bb1822a4e90e1364cd)
(br 101
(k 8 19 0x498c91821923e8a91323442bc408c108d1fc0e49717e2acc318a728cd1623744f8668a71462cc5d88718218a3646687f156344af11e1826e8578972a43644e8973542ec5497e708668dd2dc5c8274528750a53444a85f8970fe23ca90a924c2dc2a4af314cd14e0ab2dc6184798a254538870c516221cdd12e6c8294669563144c8c907f30c2ec870089565784d8d123ce504c96e106578bf14e364234b10a91b22c4ab1c2639d204698e5c8728d92ac3647d0e51b22ac578992942e46f0b917621c55ada1b2608728d912e488558d912e3a44c88b1264185d84b9820ca5287b16e7085c8438c7344589690e62b4528bb1ca5f8304ab0ab2e44b8e926c26c2b4d9172314b50e530ced)
(br 99
(k 7 21 0xed1862ac5288f0ed354588bb1661da5f8cd1921722cc28c5989b10e1ec478ad19a354d10c930c354769561925e8558c9374304bf394136768831722fc4b8dd19230cd90d91ba2ac568a11922e45996e16230c4e8c115225c394a1156364438b712607d364508972e4132468508af0c25b8729861ca5382a95a6485397e1da2dc558b315a15e548bb334e90c31ba2e4598c91a25a8e1)
(br 118
(k 7 16 0x24c354479b2274548a3156304508dd1c20e13644a8749422ac5a8c51ca19a688334a12443a4c92ec1467084d9ca3441aa72992142304284749c22d4304a30b73446499a36432452862982284548e51a2364bb2bc274558bb10225c1cc2a4cd18a5185197216e6e84e89714a314558b91ba748648e11ba2ecad2fc3a42bc4d8a3334728ab2f4394c3)
(k 8 22 0x2ec4b8bd0c12dc5286293a18a2945b8a113a264af0c128c304c305f9822cc5289d1425a8a914e3742dc6e8a118a2544189b1561eccd3845c8668930d61d45889d176648374cd3442ac518c1166264688b7364364d50499822b45e8c90d113e2ac4a8a715a6a8254c112e1ec5a8a5146244548d90c12e4648c530c3044a8c51422e4528d91922f46186e8709922cc5289d17a13a508bb182186629465f8598519923145e8c1264e50c512e2e46a84888d136668991c23242746c9a218219a458d139436420c4d86c966224358933345c8a11c2374b70599ba394548e11a22b46a8bd29c3841c45e8a910617a4c8dd1263842f4b7334538558c1152334508b1394bf0a52543944d8d90de2dc608e11a22845f8c907d16e3843d8d91a2669760b33646a8bb17a1b229cc115a14a3142bcc917a7286e91e1b25b8bf30ce9)))))))))))),
(br 116
(br 118
(k 7 22 0x176244548b50c31522dc708c51764786999e28c6e8699562f44b8af0af1362ec6e8d119e608b91aa2742246e8cb1362b427c8714e2445b8d11aa3045e84f972156469b215e2d435c8516e23c3b8bd126274c90509aa2943587f11e14a498479362e424c9718224426c4996e668c7)
(br 112
(k 5 14 0x718d118a274598a716a22c5c89f1462ec2cc628bf19a3744f98216a354d3)
(br 110
(k 7 15 0x1a4b31d635c29cbd19a2e42cc7299e0cb99a598c91aa264488891b6628608bd2d42744c8b514a3245e996093394578991d628c3e8a92fc32c668599262845488b14e28c5e86695e2d41ac508eb394b70629d610232c538910e223c4a8c51822d4d907f2ccc3)
(br 100
(k 7 14 0x558af07119a458388cd1542647d0c10bb2f423ce518e5389d05d99e29c518d51d63049b0eb19a394538c723423c608cd15e35c6d8c72d43ac6396e09b2bc5a87394e2746384d9d6568759a21d611624c5996f1562d4af1ca36cc5)
(br 102
(k 8 19 0x1d6408bf19638c2945585c97e354738e318e5486a8ab05f95639c71936152378a51141567385297e3ac7184a96631c8d1222ca13a75863849966468758c765c15e468cb23c1ca4997e1965283b8a51125e96e0812ac758c70b92cc304758951721725b8af18e2a49305b936bd8e70bf2947198a1562dc4f8e518a69827cbd19617a5b8c115a38cd10b316e5cc5e8cb14a2e46a8e318e5a84784b8ab1723644e8eb32c2349b19e354638e31f42f439c5b8eb32c508af15a31427c678a915e2f46997e1ce2fc2bccf16e3ac9b0bf1a66a8b51c631c99)
(br 104
(k 7 16 0x9b0bd28c5a8a90d50304d717c3acbf0bb3543acbd5f416a4f89b152b5afe17a2ac6b8e71a628c3acbf2042f45f8d31ae4985e8d51ca4a85e8eb18634c5687599e12a5d8ca9ca2d4a71c616a35c448bd1c65b85b8b519e2f4cb)
(br 98
(k 6 15 0x30c29cab14a22c36cc10559866c8559a614e758d518e1b23547288718e16e4e97239c3ac6396512629c5b8a3112364af0c30ab3646d8c71ce478728e31ce36cb5)
(br 90
(k 6 17 0xe52dc698ad11e39c5789f17a30c6b84f8e50b330c7385296e224294bd07b1961fc9d3641b26b87f3042bce305c91e394698d73546d8c7)
(k 8 24 0xe532c678eb1b62bc698e718e35c1962cca51ce2fc638d72641d6728d318e4a8679221ca34c6d8c318e2546b8e72843ac5388b10227c6d8ab16632c518234b299e69827ceb2dc26ce70d32ec34cbf18e394b906788b15227c7294a26c4a8ab2ce204598e315e1d4738469ae1c61f44698631cc105993a30c6088919616e224608e509d59434ccb2945bc9b0a52141fc950e529c3945c91a1ae478c71ce6c85c8cf15217e7286c98614a2e42649f1862a4bb09f3ac3ac6993a1d65982eceb1b2578c73540d922c69afa2646185d8e318e1326790217e364718c729c29c284d31c639c6b8eb1b21b25994a1b2304618d318e4a839cd31ae27c6c8e518e5c86c85f98231cdb2b413a2acd90c329c608e31ca2e47589317e1ae2bc619aa14e2a435cc113a2643acaf176172304738d722ccf0d72dc2745d8971862946b8ab32cbd)))))))))
(br 118
(br 112
(k 6 19 0x23c831563244c9691521cc6e8cf1722044682dc5716218c3789b1120572ecab19e16e4f8dd172608bf18627413e6c8bb0b9304cb0b9196394a3)
(br 110
(k 4 8 0x519ce2dcc11c630c6385188b0912b4d3)
(br 108
(k 7 19 0x1a216e3044b8a726c4688b0ad3245a8b90ad1621aa2dca1132112418d1102274bf1ce172678c705b92e0ea4689b16a658568568c719eb68e710e32cd30cf16e324698658b721c32c6f97213a13a5b97e12a394a50a526432c5b9a231c7395603997e5b89b1ce16e668d11a633c2c4d514a2d463867972498294b715a1a23288118231c678bb95639cbb)
(br 100
(k 6 16 0x7387398237c4e8b717a2645d87395e2e4688609561be6a85b88f13a604b785b1322a4368b508937c6a8e517633c93)
(k 8 24 0x6f8c719a3145e8718bd32c618ab0cf12e294294cb15a31c728cd17e314719a61be1861862d4e51a627ccb1ae354628cf1b6196738cd15e31c910910cb2d4bb0df08f2de1ce718ad17a698e519a33c6a8c726417a10e6588114a264569a62dc4b88f13a334224558e317e26c6586594a6f86597631c334d50c5394b10cd18e68832c448a537c5585a8bd18a2fc4c9ca344354cd0c5186334579b61ca1a2658ab10a23c4c8c32ec2d4578d118a25c3f8bb1aa718618cb16a2fc728c50bf12e39cad0bb18a2f4cf34ca10db1be314698a308f25c274d10c3136334628b1354354628d338c22c6b8bf17a3944d99e2ec639520cf26c6d8bb13e0e325c4d8cf1b61b65d8c7294196418c50e51f46d8991462f4ab06d9c63446a89f14e3146395e15a28c4f8bb14229c5783a9a2354639ce37c2bc7199a6082bc558d51a21b6658e719e608558c3394334a70439962d4508bf1aa314669be31cb9)))))
(br 114
(br 108
(k 6 16 0x5c8bd1ae3444d8c317e1c22cc5f8e71b613e2f4c30bf33cc10c31b62e4568b31623444c8bd2dc38c739920fa17a1825096e2645a88d0f621c568e31b6384648a5354244678c90fa1b62b4971662dc274c30cf35ccb)
(br 106
(k 6 14 0x13e13e4d8e30e31366b86d9be1c25f8c918e33c24cd10e316a099344d714a2fc5e9761b65686684996a2b4638bb192658eb)
(br 104
(k 6 20 0x3745c8cd1025b8a72ca176508771be39c638cf1ae3241ce5a89b16e2b4669963842e47382dc99284468e128c26c538931961964e8e118e618eb)
(br 112
(k 6 14 0x5589f1925f89913630c629ce2dc668648d712a2dc618c50a318637c9d0ab186468db06196e668eb2142cc2ccbf18a2e4758c32f41b45e8bf1ae334a1)
(br 100
(k 6 15 0x7d0c12fc0fa609ce1bc5a8850b32646e8e30991ba2a4718a728c39c5a84799e1763e89711a16a4486094e11239c7b10e0fa2d4ab32c5c8518eb31432cdf)
(br 92
(k 5 16 0x6b9822b45a8a516e37435ccd0b323c374bf1621824d8c71be1461625b98a1be31c6b86b9862ccbd)
(br 88
(k 6 14 0x304518d71be1892dc528a71be39c6b9660df284428e716e3344e9b61ae37cbd0c118a35ce30739362d45b8dd2ec758c7)
(br 84
(k 7 20 0x5585b8c116a0f6334ab14a33c4d8a132c2acbf07b08d304dd0a3314374738a51662dcdb17a156374e30b303d9061bcb68719563345389b5c4334db09917a2cc5596739c1564e8ad2ca5b44683d9be2945e85e9c6c585e97e09d39c558bd31424c870389be39c2ace31964289f30c6b8eb)
(k 8 23 0xe714a1ec638b31ae19e0932d4b310e2045387395a16a6185299a35c2b44897a0952446196e31ccb0c322431c6294614a31c6e87398a24c2945999a6d836c26ccd146658d719e31c618bf18a186529560e71ae59c5b87513e36c628c72645588917e374bb0831260dd5ccbb0e71062dcab0a51ae6d85a88313629c530cb1ae39c6e8c518c39c6b8db1ba4c84f8ab1b6448468bd19a2b46f8c71b62dcc30a715a3746d8df16e16a4c89f15631c4d8bf2cc39c6e8db15a2cc264d716e2fc6789b18a519820b517a6189718a03e98227462986418bf0bf3742f44988513e4386b8cb2042b46595612637c0d66f97a254294cb0a52ac568619b63746b8c7244e30bd0d7294558cd19e39c638dd18a2fc2b45f8629ce31c6b8df16e16e6e9820993043f8c513632c32cad16e6d86f8ab16a2ec6e89f1ae2fc639c6508eb)))))))))
(br 112
(br 102
(k 6 18 0x14e6189b0da1fc588810c325430c26cdf36434c618f638c284578bf1c629c4e99e0ab32cdb0bf3441b633cdf21c304dd18a0eb29c5e84d9b6314b7)
(k 8 20 0x5c89f19236c36c6499e2545a8578bd122284588b53446b85c86d9563ac4885891e34c5987f2fcdf12e1ae37c578d10df2fc739460b31d64a87594e2ec578a511230c6888d0eb2f4274538a511a3245e8b91ae1164a8528951ae559be1467399608f34c5e8b31525dc718651562045c8af1d60c92e4598db1a635cdf2dc1664a8b11a61b23ac528a932c688c30b12d42cc6597235c32c5a92216225c2c4d32fc12e5e8eb2dcd50bd1aa2dc354a31b62d4688cf1722c4578d71926e809a578b71ba2f46a88d19e1aa28c97106324eb13a2fc5d89916a364c50cf1ba26c39c9f17232c40883186324598618cb2f45184789b1961aeb388d17e1f45e8b31ba5d84587516e30c6e8b51664a85a8d519e37c5c8e73641fc5784b87f39c5f8cf11a7184189b0b116e33caf0cf294234970d9254518dd314c1))
(br 110
(k 8 26 0x11229c508992c438c9f0c32cc568b719e1865c8a91aa35c2e4c508b19e648508cb1262a4d137c4b8344e71be24c6b86f9663145f8cf1522e4648e31b6668c70e314a166628c317e31c5e8519722b438c628d12a46d9a61be2c45c8d118e2f4548e71161062b4e31a636c2e4719751b6274699465a85e87398635c658c716636c6a8739623245b88d18a37cc10df10639c15a5f9c61be498970df18614e658c112e39c8b36413e5b88d1522445c8ad05c96e668c11a22fc4c8c71b21f4214538b30b32dc4b8891163646398616628c5688d18e29cdb0b33142bc4f8d118e6a84f8a71a231c388c51b25e8538bd0a7314548d51b22cca50c505532c6a8a315a2641864589f1526f8538d917a2946291a15a354972c4eb)
(br 108
(k 8 24 0x34c5588d12a1fc4e8a10b71a2234ad09731427cbd04e8fa2f46289f1a22344a8891426b8c70a529c2742dc9908714e324ad18e0fa628439825f9c60ad2646282644388516623c408a119a5f8718c90ea628668539b65296e0b73346187d32c3448d12a09d18a284b735c6786297a1063144a89b08932c468a50952b4588bd132186314bb354eb0759ae32c678db15a2f45f881182354b908f1962644d8db1c63542ccbd1621722c4c308d14e26c638b311e1aa314538bd09b30c7193a1a24c85b9265f84d88d2942dc638cf1aa3143d8cb3241f46885b9663146188d35c29c5286592a2c45b8e310a17211e438a714a1a23997a33c1944a98610e26c658c314a4e956162354204b311e314538e30669666b8628c31724e9426f86989b18a2fc3e88f19a33c6b8c310e27c528b91b65a8e7)
(br 106
(k 8 23 0xb516e2ec5e8c31422bc2f64b96f0fe1b421ca117a2345a8cf3042a4c915a7189d19a23c4f8d70af1c6314678d30d32e44f8c91b614235c5f8b91b66186d8c30c32844988315e14a5c8718b127c6b96618616a718a91b62c4578549922849b37c16227c498a937c12e6d8cf126698af19a30435c598b91161843e8cb05f34c34c5c91a26c6d8b12ece705797639c5888b0e72a439c8909d28427c930df2f424c4e82293e1f421cbd1861524a824ca922ccb09d08b2543044e8cd14a0ce334951be4488f152152418499922f44c86589f14258819976598698b107530c5b8c91ae24430caf07712225cbb0c91522ec4891e11634c448a926cc50c938230c5485e8af2ec449a2758c7)
(br 104
(k 8 21 0x6b86996a314518bd19e1366086d95e2fc5d8cd18e2a45c85781d4813242143d962162448b98891a64784488f24c3249f1ae0a1204b70d70752fc588cd06692a2d4cb0d329cab0af0a12c44388d126156659c615638c9918e1921b632c7195e21c4588d15667829cb117e1466488f0cb33c489721560865c8289a615e718930bf12a28c648d71ec2e4668559a6448558a317e4889906b90e2244e9670ea0ee5b8da1a6628578c933cbd37c0f62e45789b334448cf11e0812bc2ac5f93e1964c8a30bf1324785597a35cc108911e28cd30cd1a64e8c739c36c5085f95e15e36c9b12614e4f86d91a1822fc3d89b13228c468c539c28c5d8770af1ac539730a726429cbf1a615e37c932f40e2254bd18a7185686287737c328bf2ee17e4a9670ea39cc918e758758cd17e26c588b916e32c6b8e317a31cc3)
(br 117
(br 100
(k 7 16 0x3e93e37c27c9518e2fc0fa4f8df21c28cab0df1ae6d8598b118228c5e89939c0fa2648d0c71ae2fca90db1023083088d18e264550d737c31c738df26c6995a17e334598930ea37c638bb2dc2f46f88b16236c638bb2e428c5686d1ae2a44a8bb1561be5b8e312e2cc2b4d311a39cc5)
(k 8 20 0xad1be33c39c5d8cf32c2dc699ae31c29c6788d0a137c37cb91322a456821ce32fc33cd318e5e86f8e715222c4f8b9052986718538458a939c2849d15a6584f97a17e6984389717a28c5299e31c2cc26cbb1a62845c8c735cb10bf15a16e254d716629c5e8c31c637c2543b86b90a29c5587d14221c6f84f97a1ae528bf33cc10991ce35c678db1562fc39c2e4cf0b318c3888d1b6608ad0990892cc6b96e38c2c46589f1c66199a19e24c28c5895e19e5e88712e2145988118e12e156678c738c2b48f18639c2f4518e718e166618cf37c538678b11c639c6f98215e1c64e86b9be25c468b311e29c6396e11a2ac5886b92639c2accf0b730c568e3334c5))
(br 115
(k 8 25 0x15a3f97a2cc5a86797217a448559ae15a4a85a93e2a4718658ad29c2e4db0cb24cd313a2c4628af0db16633c3a8ad16222c34c20c3f8ab30c6797a09b17e6d8b111214a488a11726289f37c5d8c70e315e22411e27ccb2c423c324930fa38ca70732ec254c31562840fe7197a1861165e9ae0fa2ac5389715e628c71be608698a71622244d8af19e15a648658891321ec6b8811062c46f9823145e8e30c59522845889b18a38cc30cb18620c3049317a2444a8a71a633c7195631ccd)
(k 8 25 0x16217e234a50be2145a86f1222bc2c4ad19229c5e8579961b63244389b15a314cf05796a6198222435c5f8cf11a2d45b9a6274e318e3345c85385699e2dc2d4cb0cf27c5f86595223c4084f8a32e46b8c704c8b113a2845c98634c2944e8831a633cdb1ae09b294678851721462a4af3246398a122264648a91622e433c34cdb186324850a5166508d707514e36c548c7172254cb3347185c8b119e1722a4bf1ae2cc2fc13a419722846b8c730c1225a84887b35cc88a511611621c5b97e2bc2fcb138c23c598cf0ad2e424c6489918433c6b0cf5c433c5c90218a588a134c2243d84e9861126b8870c32c46485297233c718c704a9724699609d2fc548a712a284224428b514a718448b91c630ccb1a61a6112719ae31cab2f4df))))))))))),
(br 107
(br 117
(k 7 21 0x5b88b314368590c524c294498fe0fe588970b116e2ac6294e1121126289d0f23a4668659626784f8a313611a5889916a0ce5388b3641aa2acc52ec2ec678bf0a11b2628a50ad22c274c938c2e4304cf1d22645089314a2ec6a8c91c61726c85b8ab14e38c6a98a1825f8154c12c42d44595a4a8569a61c615a628e90e92345589b1aa2d4c70a7132224b78a50b72143e8e912e334498c91366d8ed)
(br 113
(k 6 17 0x5e98e1844e8a310a2645884e8850a1192519b22ac3545d8bf1867283a4c723431c648b911e3a46a92e17a17a2eca11d21f4408748d92742fc689120712f45094a6f8428df1463142e49334c738cf)
(br 115
(k 5 11 0x1761d215e68868906264708a3304274c31261a21da559a61a62ecb3)
(br 109
(k 5 14 0x32ccd1ba344628bd1aa17a4c86696e17a6085b8409ca5d8c90bd3a4384bf)
(br 116
(k 7 20 0x1221962f44b8ce18e5789d1322843545e916344b187913617a17a4b8a50da20c2d8b91221a43b9ab3025ccb283f891146508538c92bc284bf3042e46e8c116a21c2d4c30b123c1f49f13a14e17c4597a6c84984f9b23b4d3)
(k 8 24 0xad1aa1da6482844f88132431c6a9a216e4889b37c588dd0d119a31c5e8b517e7287288715a344628dd16e3246f9821ca10619e579823246c8df0c92d43246f96e708498ed2e43942c4294c116e2fc568e51ba708cf17215e768d528c58c5e4890e516a708448729c21beb18c55a4394669061622dca31322e4649561ca28c608a11723246e8b70bd37c768d52cc1262cced19a2f43183908e28c344d514e1625a8768fe2dc628c107310617e448b310e6f8dd172364bb0458d537c628bb16231c5e8cf14e1822743f9c213a2b46f9da14619e608df15a122458bf156729861862845788916a33c5d8d918a27c6e8728bd3b4284284c519a2d46e8c31566f86c9921b2708c70ed2c40fe578e12e4cb0bd1c23942044c8c919a314ed0c51762d4728c730c374b70bb1da394649562e4d3))))))
(br 117
(br 115
(k 7 18 0x34413e669961963a8628af16e34cd50a115a2544d89106918c37c731721aa2e4419a612225c3e94636cbd0b719662c6792612636cc91861821a23e829c5f8bb1d4bd0d11b631c8716e14e458638d11be20c8f07f1a2508568a917230cc529437c6a8db19a31c354d10c530c33cd30bb2a46491a05f8c66884a9762a43b89d1861966785c8ad36c99)
(br 109
(k 7 22 0x2e63747487d1722745687487d14c2f80a64394a3b85785497e35857b1617e21cc587d19e5f42fafe19a4d85f90618237c678e92c431c5b8a717e2bc6c91e19a37c749923b41621dc418631a6518b91a23045f8ad18e3b4bd06b0ee2bc1448f19e3a46c8578a72f47691a0a718e2144a97a2b44788713a294224dd0af1ba4586792e3b499)
(br 103
(k 7 21 0xdf1621ac4a8438a316a304548609627188f0b126c2c4a713e0bd2a4e90e914e254718b71064684f8bd1d2688589c214e38ccd0950a12d4588bd1d23444784a9065f85f9760de3a42ec950d125c5588319a17a29c4a88f2fc304e12d64c82c4b517e1e4b184c97626c5782c49512e5085a8fa16a5b8e11be14e25c5489b13a65c5a97a658ed)
(br 101
(k 7 20 0x27ca11d2274538af11a14e6e821cbf15e374ad0d933425c5e8e315229cdf0af19a1265e8a70af2c46caee1c62ec668dd2dc13e2ec6696e1f46e8c317a6a84485895a2e4748dd11e638538bd18e364b50a713a1a43c8a91b22844c8e315a2e4668639d210e6a8498ad1aa6e8c90d90fe4f85d8a715238c6396e4a8ed)
(k 8 22 0xb918a2c444845992304324e90c114e274e10d53746c95e1c63a4688d51ba3349f1da0e1314548950ad38c6a8c919a3b4354769b25b8314e30a7344708c90c51b2578688e11c66685e8689d22d45b8cd1926a84d88f1c26e8ed2ac314608b71d236411e628a71a227c5e9c63542c4dd19a3b49305e97217a628ed1c629c748dd0af1563247489f3443b4b737c14e688c50d917a718c914a1522bc4f84e94e152628b71626a82bcd51922dc588e91c66f84e8d11c6668dd1da5d8718559be2dc748dd03f97a3346e9a23b4bf0c51c2164354d917e0a922cb10af1fc3846a926152294668bf162538538bf38c37c548e32ec769861aa1c6688e117217a4c8b10c50b92f4768429a213e6a833962385750b10bf2f47091616e354588e12bc29c499d26385e8d11ba1d22b46898e3125c45786aaca20c2f4529366286897e18e7187196e3b4d3)))))
(br 115
(br 97
(k 7 18 0x6f9423745685e8538bb16e284e315e11e52982314314609c20bd38c458a315e33c639d21423b4749a61c26584a8b31da38cc90518bd15e728ab18a2ec608e31ba2cc9916518a254718ed1665c85984e9be2fc728c914e1326685d89d38c1ca288ab0df3147499618e7695217a1ca568dd18a38c6485197237cdb)
(br 109
(k 6 17 0x2cc728cb11a2641be548cb132234c50c518e2fc65ac618a294791da1a66a8639ba1961526395a344648428af1461dc5d88315a5c8638a917a3746a8d10c72945785e9461a26986e8c52ec28cb91da488e3)
(br 113
(k 6 17 0x6385a9023845c8c90f228c384852c6254508970c7176548990990a92b42fca311e25c4a8b714217e64828d9f29c5d9822ac2dc518418c91466089f1762e4d3)
(br 93
(k 6 18 0x2a4d51d2304418b914e1322e44199a14a768748b937c34c5e8b52cc2a4c50b91d25f8629ca1d20ee5c8cd15229c3349f0b93543b4a50cd2345b996142678658a918a638dd)
(br 89
(k 6 14 0x13233c5c83997a698519a22745a8c512609d26c578ad16a10213a469d2374698e131c53832ccf11e28c5b8dd18e152568bf1c22f4e505a9962e42048313e2fc4d8a11a63a4df)
(k 8 25 0x3946884986889910a374548e52e25a45c97e20c648689d227424c578bf0fa2b4418bd1ca3b45c8dd0ee2746294e21cc10539262d45089116e668679be1823b45e8bf1c220cc70b50c508d2a4528d116e384c719e29c2b42d44b8a5264648a93942a4689721522fc5c8e114e6f8ed32c142182569da294548cb15e182498d5049ace5c84a8e931c13e24ca50a531cd10e933c729a609116e13a68996132418a11aa2f417e729c216a5c8334cf3a415e6799215a33c578b910e2d4728c734c9b02f4d333c398bf1be29c728a51d23344e8d11ba17e2a47498e1a2708538e51ba2bc374c71c2264698768bd344384638d116a284bf3041da2dccd1c237c5e8549a65c8d528c0a720c3c98206918a608e61a2314a90c715237c5a8e518a65863872996488344bf28c20c59ccd2640ea608df19a314a119e17a394689c210631c548af18a0ea669d20a3264ed0bd18e344678ed34cab))))))
(br 113
(br 105
(k 7 18 0x4a88718e2d41aa37d671a2598418a516a1e4b71560852dc33cc52da1bc3f8d51da31c498df28c28c6f8cb16e33c708c727c2dc678ed116648649723943646585c94213e2f97609919e498499162045d86089914650850996384bf)
(k 8 22 0x2d432ce50993046785a9be1b237c8d0df28c638ed26c2d88b0870e52f4bf0cb1262fc9710a0a33944b84d9822cc428659be3645a8bb28416e274d917a22c678a71da23c5f84a88714e1d4b388516e12e33c4796a19e5e8bf3043b4bb13e0ab1d259ca712a61c3a47116a7299214237c688cb09f17e638638df22c182628bd1a2354a30df2a4354ab192156152658b317e3044a85f93e2b46d8c7394a505389f14228cd9192314548cf16a2dc59822cb11962ccdf0b73945f9ba18211e5a83384e9060b21d49508b2ec2f4bf1d26f8a505e96a3145389708517a6085e9320f25483e9920fa4186f93a196559ca1ca2f45a8db31cc30c116e2fc5685f152354768dd17a27c26c4b86095a20c4989f1863a45d89d16a36c6898e2ac2ac588bf12a14e2ec5f91617e2ec830c727c4e8e937cb90d90d92f45b8bf03a4bf24c5b8cf10a2b46c8bd304e1))
(br 111
(br 116
(k 1 0 0x0)
(br 110
(k 6 16 0x1425985996215e4189b12a10a6885292619e324b388f18a6c81d4b10b129c4a85894a2cc2bcc512631c5a8cf0a5324cb0b31aa33c5b9a60339b2b98a91a610e5c8a314a5582544596233c638d5166324c3)
(br 95
(k 7 14 0xbb0d330c768cb0a51226d85a87d3842dc529921b6324709aa15229cd10a90bd2c4688af14a0ea658ed2ac6385e88310e384384db06312a658c50db24c5186d9921925d8558bd1aa234669a244822c448a52f432cb10c92ec32ced0489622f4669561da618768e131cb9)
(br 89
(k 6 13 0x162558e112626c32c9f04597213e508931766a84f8a31ca2eced0ed2dc3945e8cd16a6785e8669da3943e85499e354c30418f217a5189f1762ce5a8b131430c19e2dc790ee5b43799a34cdb)
(br 83
(k 6 16 0x17a294638b117624c2ec9f1b21b2558668cf1921565e9c21b24a8559da19e5b8578bb18e20c6a89b14a384678b736c1066485599a688688bb1aa3b4558e10a3364b9)
(br 77
(k 6 17 0x1962c4518ab09d156688c71b634c1866599219e4686d94a18e30c6d8a133408732cab1426c8579aa1623245b8c318e7686c8d119234c6a9c219236cb5)
(k 8 22 0xb11225c44a97a27c5b8619923542c4314d52ec2c4648e515227c5d91e33c6d8e10d5162384479b21723846a91224c2c44b8489a63145c85c992234ed0b91a61726c85c9aa384668cf2ac2e4678950e615e5a8628709723945a85c8b532430c5c97a34c9d18e15211a6484397230c728c518e2f46692e1da314a50c31ca334ab0b919e24c5d8c7156254768d90ea3146693e08f0fa5f4ab11a3246d8c318a5882ac6997a384648588c927c2e46291636c8932c2446a8af13e1726588d0af2c428ccd12615e2e45e8750d52c4e10ab1c2234d309d0ca3943a8b1152354c93441865e8669a21a26a89f0bd2ac3548d0d12dc1a64e8d5324324a50d50c3324698e517631430cb119a1925c8d93b41864a8bb16216230c698931127683a9922d4224e513e334254d132c32c5a8cd1b23245c8b7384a1)))))))
(br 109
(k 8 25 0x429da6682cccd3947488b06a946364498c30ed314548c71d22ec7285993e2dc689a617a214a50ed1a61067282dc5699a31c678d3116b186694a3a4790cd2c657832c4d8bd31c5387f16e2bc618cd1da5c8748768c13346a87491e314364a716e136678c32342b41dcb10af32c6185797a29c264e51463145b8729662e42dc518e5294e10931ca33c629731a6182638870b314a384850cd32c162668d319e304af0af22c619ba1d2394698d119a2dc4389b0cd214394cb1b2146334618b71ba294698d10d12a4e101cce112630ccd1a6374608b10c13a46887294e364af25c27c4b8bb0d32f4568af14a0e924c3788515e608a70c51c26397e0a73644b8af1a632c608bb1aa3a4c9)
(br 105
(k 8 27 0x2b49b1262ac578568bd18a304559461ba2b49f09b0c5244b890628427cbf0d918a2f4950c112e5d8448bf12a214a509b17e254358d921c304cd06095a2ec4a8c319a2bc8f09118a304668af15615a5d8608ab31c990890a53145588f1b2659da3542fc6a85d95e224468558af196638568a510e27c284c10c323c304971567686383795e20c7686594a2fcc50cb1723b4578ad19a18e5f8c50c73042fc628b91aa23c4a8a9294930810933b42bcd515a679d20d913e37427cc114213e374810ad33c5c45697a1421bc9b0a12fc2bc5091a768489561da668771aa5983b43b4972b41d4679822945a8cd15e2ec518b9196354c90e918a31c6c8dd3445b83548918626c2245689f1922fcbd12e16a2dc5f8cd0bf1a25e92619a1a26e8d51fc6c86a8408b7166568c111a58c3c88713e19a6499e708e5)
(br 103
(k 8 22 0x569da10e2c66488310a234588d5384d914630c5f8dd15e2ec4d8e90931d209b3b43e8e13245585395e1da6c82488b142364c317e15e26cc51a26081364c8ed1bc26c5995616c15a1a4d11b22ac830c15a42ac6a8b31f43047307d21c304c30a11962b46888f1da4b84a89b18a3045897e19615e688871da648598d91922ac5f8c51a223c2acb7374e50609da2c43b4d912e3a47098e132102324b58850af264608c726c558c316e1d2598b11b229c2845b84295a1365f8508b218c6c85b8d529c1824d952126409c20b33a45f8a7186384dd0599d2304a31766681d42d0b23644288d1aa1bc578b117e304538bd18a1cc6e8c918e334b5)
(br 101
(k 8 23 0xa90832444d96e2944484d97a2cc6c8991a21a22a45599210217a5989d0b51124885795625c274d9192619ca2e419a578d90d913a6288f17a2dce10c717a2d45b8ad172344668b11aa5f81f44b89b1422fc25c6a889244e50e5334638b11723446292627c15e1a24b8a516a24c6c99a2f411e26cb512e3341fcc3097186578668972fc26c449567284f8ab0993344b84396a24c5f8a71c2639d219a16a31c6694a2e44f8ad1a21ca5e8d918a3545b8b12ec354498bd15a26c6884a8b115a264d904d9b2418a51761567285d8af1aa3a44e8ab1725083648712e708638e117226c578bb2fc619da1b21fc458911a22cc498c719a384dd)
(br 99
(k 7 21 0x5d8bf14e2ac1ccb315a2c4354c314a2e46089b16e2f433419a7492626c5d8c106717225c25c9b364244c30c32aced0489d2364c50cd0872fc3b4d53443b45b8990853442acd904c9da5c8931aa30c4f9ba17e2ec3b4ab0ed304618dd17a728548c31822e45f8c51ba5a8e1)
(br 118
(k 8 22 0x1ca0e51466086a88911e1a24b8a3364b708f1d224c354a31ca10a6099a0bf394194d90d9334830a32741926c8a50b7394748dd1723146a8992ac19250860891192274e91aa314708a317a126136508539c23344a8e90d52e4264ab13e6c8bf0cd1562fc569ca5982dc52828571354354a33346e98619a1d2508b914a2f4628d11ba1462dc5c8dd18a27ce12de1aa2dca915622c4882e4598a3334488c509137431e2cce13a43a4870ab1d2649821463447492630c1865b8d5192728748d53022dc558911a24e8d92bc304294538b70b73444a99a19a5f8ab1862b4728c51b2374bb)
(k 8 21 0x608a31322b42fcab0bf30c30cc50dd2c4314bd0bb354e51721ba2bcd10e53641fc628b1132304668669a21ba3942d427c9b1ca66866972264538bf0e5344628d509f19a21c538e5364b306c9ca3345e9560af394394d911e2843647292e11e294bd0b512e6a8bf30c3642d4cd1ca2fc608c31ba1862bc4999217e334d12ece90588d119a2fce517a3642ac598d9354618b91925b828ce513e17a29c5c8c51622746c9aa2cc30c6284f8c52ccc11ba186668d105b9ca334870d917a3445391e18a458728cd17a364548d11162646e89f2ac2b45588f1823345c8dd1363446c89f2bc2bc4989d17a1d45289719a74822c408519d227c5b98a2a466824cd518214e5586696e16e6183298a728b92fce1)))))))))))),
(br 118
(br 100
(k 7 20 0x1ca0c3284df15216e6c8668d91c41425486cae2334b30d91be488499621661b2b88c31ca37c5890615a37cd31c61b21525684b89d37c728d31c63348b0d91aa116598a91ba38c6788f0b33346993619a7487295611e38c558e51be0bd26ccf067942538559ba11a2acaf0679563746c9121a6738678d31ce5684b9d260829c4d9d2254628c30e92ac6c8b31ba5d8d105e9823645c88715a2fc6889f1ca0b32b4608b72a4e1)
(br 112
(k 6 14 0x23c5b99a10a35c9d04d90a14a658c51462cc6798229c4f887056ada1666788d0cf27c448a113611e5d89336430c5c8a510a264608b7156728bf)
(br 114
(k 6 18 0x1cc489962642c88111626c122658991760f2558cd3042ac890bd24c518609662a433c4d98614614a578cd18e35cd10bf166294d905f95e2cc498d114a3046c8a11862f4b9)
(br 108
(k 7 25 0x31c6592e0cf25c548b31463445b8c71824384bad20a5284790bf142b18bd0cf20c21c8d12a2242dc24cbf1a2126568c11462a42fcb10bf2343b89f17a2549b0b115a11e5d89f1122f4508cf12a21cd309b12e488548bf13a284528b13747386585481192e284bf1263745e8e918e1ba5184f9665c85c84d96e0de598a113a2eccd)
(br 102
(k 7 17 0x10209728cb91222a437c6a8b71125ec245712cc24ca11711126185b89f302284b10c310a2f44989f15e6d87488f18a698e304196e37c508438a11025985194e38c698e930430c578c11d26886885b9822cc2dd690d31823a48f0c12c423cc318e38c9b0e91822dc588be93214624c748b312eb78c30e731cbb)
(k 8 19 0x1691422a42b4810bd17e2c45494a1962b45291238c32cab0ad33c2ac528a908925c4898a1466e9a62746a8b907395a1c62e49109d5c42b4b10e32145585896e10a2bce91aa1562c4990dd2ec2f4618e326cc708712212e34ca515e35c478558a130c30ca918e0a112e14a559962b4639723a424414a449a62e46b98a186284499aa6f8558bb0c72bc618639ae39c6e8a9106234509a217a14a428558cf1d25085291a19e658b30ab1d2354688b126c354678cb1b6438568678ab25c2a4db1d2156588b497628c28c1dcbb0e233cb592219e3a45888726c5948d34c31c568569a60991d4a31221c65387196e122106519560b6588bb39c146638b709158c598871623a4dd0db1c62dc638a3196234558c50a53442ec244a339c344831d2578234db10e31c4b86a9462b47497237cc1))))))
(br 116
(br 98
(k 7 19 0x812dc6c8d51d629c0ee3f9a62a46082e4e31d6156659ca0ab594478a51aa4e8498db11e5686589b11a244618a713a2d4e70b50a734c6a8e7156334758e131c31c468418be2445586693639c7086c8e72d43547198634c3644694a4f84287398e146708d111e3542149d0639266997e1ce34c418468d25942c42f2e614c4e85f0ab32c3646591e1a65f86194e1ca5e95e0ab1267599215e364658cd1b62dc728a90a92fcdd)
(br 112
(k 5 10 0x34c5d87199a374618bf1820bf38c4a8a939c4f86a8b5176374a7)
(br 110
(k 6 16 0x17228c364b117a25c4e8a71562fc36c538b11022fcc10a712e2946a88f1862fc5c9d617e2f4759ca3342fc394cf1b62c44c8d719a548618b11523546d96a1ca2f45c4cd14e2c4b7)
(br 102
(k 7 27 0x2fa08127c608408e55f46c89717d1449b0408b726c63b2a2243642a49b1742647509b59c0e72dc9b0995fc2e96718eb88c889b594349730b723431c8f0a317c2645d97318e17c468d609a1364a85f0d23b827cb912a2a45584c9a22842dce50b7156578b50d92344999618e34c508cf3542ac738cf1062dc4f8b91423446c85791213e3445d8632f26597a1762bc2645b99e19e4e8ab1ca648e3)
(br 108
(k 6 14 0x1ca1ca4f88f05c96e5e88d12a1a64e825c9f1b634c418910bb2e4589aa1a613a294b717a25c5185e8d32e425cc335c36cad1821ae2c46a8b7132638e7)
(br 104
(k 5 14 0x469825f8cf1d627c5a8d52ca2546b87591e16a35cd30b298632ce5)
(br 100
(k 5 11 0x1b635c3ace515639c6787294e1365d8c305a8e72bc29ccf13a608b7)
(br 96
(k 6 15 0x2945f89d15a31c2fcb11c619e618b50c31a67382c4e70b133c568bb17e578638e3394294db0c310614a538e31ca39cbd08515a2f4728b515630c9b)
(k 8 28 0x10a0a734c7286988b14e638eb1b6568cb16e1a6394bb06995a30c638a314e32c294bf16e5085687f13634c5b93a1864a87387398e2ec5b8db0d329438cc304798e2b45299e35ca90bf10a1a66388d0932b4738a10851426184d8c3254394cf3542341d49b0da20c558a10eb22c5287f11e27c4b8bf1aa2dc5d8e71c630c6b85d9961d629c4688f1562ec5b8e318639c578d72a4448658eb1aa7297a19e294518d512223c7389d07398611e578db07134c5f8d51ae638408d71b624c6589517a354eb2c413e4e8ad0f22a45f8db14a2f4658589ae354518428cf11a2844a8ad1ae6984689f18e11a538679527584c9ca5c8588a712632c29c589a63ac2dce50d329431c4f97214a5d87597a30c2f4578a314e294588b938c35c4789b1761266986b8a127c728bd0bb30c719aa36cb5)))))))))
(br 114
(br 108
(k 6 15 0x4989b152274598990fe25c4589f0b90b9384528d11ba2f47385e9c617e6294616a33cd50e719e56833c6297e2844385f9862b45a85093618a718991ce5b86d8a50b33245f8b711a35ccb)
(br 106
(k 7 15 0x5594226436cc10a138c688bb0890e616e718d132c2fc4c8e32142dc2b4cb0a131c264bb17e33c689063ac224718b715a36cbd0448df3846d8d715a0e258c4d8d732c5d8639a23ac930950c12fc6f8eb1322ec6899214224c5d8bc97e1761426f8ad102344528e322c6d85096e1c624c5d93e2f4b9)
(br 112
(k 7 14 0xc318a518a50d118a36c738c32b47586d9661462143d8bf192558538e710e5f42f87f13e2fc890409762e45f85f9562ccdf0ab33424c618ad1363ac26c2f8ad1ce5d82acbf1862e4b296637cc106f9823346286097a1ce2f4b31422ecb7)
(br 100
(k 6 20 0xab1522642bcd11162342ac6792631425ce70ab0bd2d4538a10e233c8732c4288310208d2bc6289d1022ec528a914e3745f8c337c32c4c8bf0aa61c618ab2cc13c538dd17e37c6798213230ccd0bf1865c8eb)
(br 104
(k 6 12 0x6b86196614a2cc6b99e0c12946f8bb13635c830a332c30c6791a166136658c139c39c284a516a26c6b8df27c294dd)
(k 8 21 0x1ba35c2ec518b315e37c5b8cd18e14a678dd2645584b82d4e72cc284bd10213a25c5b9322242f4a505094a224d70b514a678678a116a3144495665829c6195a1964d8950a137c2b4b708117a6284089d17a294678c71ba4c9b60af156568bf13e36c598c30c32d45b8dd0a119635c5a8c32f426c618ad16a629c63ac36c658ab1ce18e5387398614a678539ba1262f4668bb18e29c618ab1ba4d87197e17e26c718c32dc264718db31458c7186792636c6296a1ba2f45f9120652dc4d8b51d62ec5acc31c631c5f8cb2cc36c38cb70e731438cc317e418df304166558bf0bf13e39c4298614a284579c61be2ac4e85b96611a2ac4e9ce14e2fc378db2246786794a658508cb17e3146697a1662fc719ba316334618a314a1c64d86f8cd14c33c718c521cc11ae3aca90598ad31c6b8a306f0fe6085e8b733431cbf0e337c2cc528719563acdd0af14620c55877314b9))))))
(br 112
(br 104
(k 5 12 0x2a4cb1aa2b4518bb1321922c45c85890a2ec5a84295a6f89b18631437ccd)
(br 102
(k 6 16 0x6195a2ac4a8569422d4718dd1461c66a86e9761566f84799612a2c4548cb1d62f4254c317638ca70a73142145d84294e24c5e8cb1ba314b7)
(br 96
(k 6 15 0x6e8cb1c630c38c4a8cb39c5c87194a18639cd50c91aa234cf08f2b4374738ad2d42dcc50c508f2545d8811722a42c45b88d15a678568a338c314b32fc1ba588bb19e2b45a8c51aa4e8df)
(br 78
(k 6 14 0x364738c50cf1ce36cb316232432cb90d71ce36cb51561aa314568cb19e324eb0b30cb32428cb9126254558db16a35c588d537c5d8d3)
(br 69
(k 6 17 0xd30d322434cd51722ac518b31763746b8cf0d314e2cc6b8d514232c6485d93e166498cf37c34ce30cb1ba2f4478ad1aa2d4649d60ad37cdb18a15219e598ad13e3245d8bd18a35cd9)
(k 8 22 0x2cc758679225bc5a8bd0cb224628e31b628c38cd910a14654829c599be224678bd18a19e18a598bd3ac37c678da1222ccb28db112218d909b13e1b2758a71220b699e338ad17e37cb31ba1665a8db1fc1866c8bd16a42839cd913e2cc538dd0da518658bd19e19e6c8bf1ce35c5a8dd2a5750cf196196758a90db1922c45b8bf07f1222dcb337c38c6f8cb13e61ca30db1b25a8f20d919e214619aa26c1366a8fe29c478991222ac2cccb16e2a45f82accf17e122354b30b93645a86c9626f8a305e9aa2fc618c51ba17e678518dd1be32c6186713623c853ad630c516329c738df1631965f8339ae0e732c7916e374bb04f8e31ba5b8ad19213e374bb1b214e15a24c6496e6785b9b61c63746492a1aa3ac478e31765f84d8ad1aa374588bf2f4d3))))))
(br 110
(k 8 26 0xd10e733471821c4a8669465c4559621965987196a2642c4d10d133c5b8d51ae13a15e58986196649be1962d4284b712a3445f8c11ae698608b31aa2646f98e0d519225424cd137c324cf0b333439c508cd1ae638db0b538c38c5f9a64082cccf19a224458e313636c5f8c71a635ca904c9be3246989b1b62cc5588d1c62a4608c714e628618e71c633c69833cb132c39cbf18a1ce5a9b216634c678d717e32434cab18e18e6186f9a23046c8932e431c6d8739862c4688c919622c598c5172294428af1b2116718d31265e8698d90670a72646c8b32542546a8b214e3c8234bd1b22cca305e9aa2ac910bd1b22cc6397e17a6d85199a08912a2fc4c8d932c6286c9860cd29c6f8bf2cc2cca91b612a2fc628d917a36caf2c4eb)
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 4 10 0x5089f17a2dc688931722b4678db)
(br 96
(k 4 12 0x6496e1c65f88714231c5d8db17230c678df)
(br 111
(k 7 19 0x438791422dc588933344685098625c488718c32fc1e4d719214227c658a912a264568548ad36c2dc5c90611e36c6588312a3c85687924d750b110232c6d94a1c632c38c659661aa6185891a20c5285b9ae32420c618932fc32c6d88309935c648bf18633ac61722dc5885b97e21c508508bf18a36cc319a11225c5299214a2dc5989535c8b0c30bf6444b8a10cb324418618cb1724386494a1865944489f35c9d)
(k 8 19 0x5b85b9ae19c22cc90c72845a86b8bf1a24e9c624c29435ca31662ec658c716a25c6689312230c6d98a16d18621d630d11b64785a97e1fc154d712e0aa6782a98a29418a6a8c31b626c6584d99a27c5f8d70bf17a6785f8d713e33d870d5196428ce14a2b45e8c519235c6686497e4582644a99e354688c31c636c528c51ae4e9d61ae32c638b717e21cb90711c61b631c6795a11a1d64d8e332c2945f8bd1162ec638db1863345c8931425b84f8d116e2fc6d8c719e5d4499320b33ac6b8c716e6285985b9b632c6b8c31a233c9d0db2d479)))))
(br 106
(k 8 23 0xbd0bd254589a628412a538a117a608cb06499a4f87398a2cc688bf0e712225c4e8ad1022945d89f1423344d9b630c39ccf1ae22c638b50689262ec24cc30d1324698b10ab1b62cc648d11ae30c850bb1a6738738db192344a137c3446f8e70ad31c6b87398a13a314738c31a224cb309532c2b4738cb2ec5b44a88119618c6989318e5e86586395a2d4324ab176254618e727c2cc4f88919a30c498910c32ec2749908f34ca73ac2845385390a33c2ac528b70d26989f0b537c658bd15a71822c6989f1921a4558c30ab5cc29ca10852ec688bf37c498bd1961d4568c11b635cb9)
(br 104
(k 8 20 0x6797a32c608759b62ec69828c609d6594658db021cbd14a7595a19e34c6489b0e223c6596a1d6304951525782b46095e628568a50ea15a508b119e2ec608a312a34c5598e1c6668758b518a3046597e15a6b84a85d4af19a0e25a96215e5f81ec5892a2d4448e332c3b86998917e2ecc90c917622d650e310a13a659061622ac8f0e317532c8d1ae1ae314438c711e2fc930bb1562bc6486b9264c84088f13a3acdb0b996a3ac5c8c911a679be1821265f8852ca1dc6b8bd1362cc468124a50cf1c42649311a334418a128c648b104d8a33344e84f9a612a608cf1922fc588b332ce7)
(br 117
(k 8 23 0x1ce32c4989f15a37c22ca515638c38cc318e36c38c5686b99629c638db1465c86f8ad1965482546597e59c468a51262ac568c30a939c6d8df166608538d712a2cc658e333439c618c71be36cbb0871720a9274cf13619e468bb09d1be608a512617e618679a636c38cad0ad1962ec5989535c27c478a510229c5789313630c5086f9b635c678ad39c1422cce71ae1ae568d315e24c458bf19e638448931461966b89f1be31c618db2d427c678e718638c6d99a5884b8a30a931c4d8a710a3345986f9862ac698e33140952fc4f96b2fa21c578ab1262c4539463346084995a2cc5c87398e18e2d4609c617e2ea25c4d8a927c2c44f94e19e25c5f8bb21c33cb909f12e5699609734c638e7314bd0d71ce3344e84c8c136c718a90af1b65e8718892fc5d86b8cb17e6f8578d71a62ac59895314c9)
(br 111
(k 8 19 0x13a658bb1a633c618db0539722fc4f8cb1762cc638db2c44c8638cb16e2ec6d9421d42e4ad09f11613e5085697110615c4e8a719e152659b613e32c678bb2e433c224db20430c5d8539b627c4991e1765f9920bf38c698a315624c538c717632c6d92a132172588a914a2ec2fcb71960b30c232ce736c6982b4a512e59c5b85f0bb11e4588116a18632cb90409162ec89324c509f15a18a528c335c154154cb186172678468509666d8c906296630c638cf0c317233c59956264648f2162166658b919236c670cf1b6314d31ae38ccd)
(k 8 20 0x5a8db2b436cb713232c6485485494e1c43d8af1562dc2fcc90c717a618bb0b117e2ecc53042ec2944a85d96e5f44789b1ae09b31cad2f4498db10a1525382b4bd33c27c6d8a518215e679926982ac409621022f4c10bb28c2b4a904a98231c568274a72a46298611e102448a715233cd306295213a5d84c9822c4cb0b71262bc4f8bd15230cc9334e71720578e70831725e8a12b43145c96e1ce5198e254588c904398e10e25c5786b39c598a30912dc39cb108d36c142638b52b431c5894e1ce29ccb09714230ccf0cf1ce2d4b587116e5f8738a51722fcc50ad0ad29c5b8a50e72d45f88b17a649821460fe608bf050982468508cb2e46b8608e725425c518bf31435c738b512a3148515e13225439cb51ae2248f34ce3))))))))))),
(br 117
(br 99
(k 8 25 0x528529223b455926324448b91522c44c88d15a2fc2c4568b71d234c6786a9a21ae5c8a91c2508a70e91622fc5c8c918636c6e86a94e07a678648bf3443a46a89f12a2b45b8c3099374438bf19236c6784a9a2ba8b30e918635c5b8c51ba3245c8db0a533d870991d2344618c91b6374679223847695e0f61326a8589a624c548b91da3246d97a0832b44a8a917e1be2a4bd1a23245b9ce1be12a29cb10e92644d8d71ba3b4708d50d51da2645895a1aa2e4b71ce2a4cb09f0688ba1944c8a12b457c708c517a438b889120c32c5e97629c6b85697e324e3)
(br 101
(k 8 19 0xdf19a3b86c9ba33c2f45f8af15a37c748588d93741dccf0771722b467b0a3a8578d913a1b25f8cf09d15e328509be17e2446f8dd2f45990e0f233c6992e1b22cc4f83d99a11a274c309d2fc28cbd1d2538438890bd2ec6c8991d214e37c4c9621be5accf0df24c37ca91924a8588c917237c669ae0749b24e86c95a2a46b86697638c1944e89511a224708a91925985f8971322e4cf04e93e334dd2dc27c2bcbb17a29c698c90c922427c668c917a5985e94209d2dc5689f122549aa14e13e3546495235c4789910e0a7254274a919a2b4b10b133c5d46a976738ed)
(br 115
(k 6 17 0x1ae34c35cd517a11e6d8548bd2ec678698bf10627c558890a333c549a230c29c6888f186668ad0a71aa35cc50c519e35c688811b64986a84198a33c5c8cd15a2fc6893615a36c678d7182588c9)
(br 87
(k 7 21 0xe11c63646d89b14e2cc254bf09519e2c4304e92be1f4528d935c688688d31b2568748951261b6518bc89334434cad1821a65988317238c6c97a1622d65e8a71b230c5b9ba3b4384468630be20c28c7713637433c951d229c698bd11e3643045b8b135c384699663b4c50b307491a2043b98a3644c8c1099344244d30d324c34cb71da6a8c9)
(br 94
(k 6 16 0x1626984b9663a45c86c94e1ba6885399a324254748c1126334db06d8d129c628c919a374bb0d50d13a4608a915a364344dd1a62e46493e1b128c568d31b6324bf0971762fc538ab1d22e45d4339aa324df0991be718ed)
(k 8 22 0x952045696714a14a688b90a913e708b10dd16e2e4588e11a66284a8b91d2678c90b719e37ce30b714627c598b11d2324d70cd1ba3a45b8df0c92b46892e1ae1a25983c97634c649aa3b49317e0618da3544f8dd19e2e45f8cd1da3248b0568cd19e2346e8aa1166a85b8bf0bb19a568d71923145c8a51ba33c791da6359908b2c43b46b99915a2ec6d92a1d214a5b8870d725c35c8d0ad27c6786792a18a6a8519ba1465f8ed5d435c748598e33142ccbf1621d2558c91a21926a8e11ba2342b4558b127c5c8db0bf1a22c45c99e30c7693a6c8678770e12942fc8f1be2d637cd70bf14a37c6b90e1be4b86f8d727c1d44a8a513e2cc6b91a1c2568d50cf1aa2cc6d8d11ae668ed0ab16212e708d71da354c504693a33c364a51be1ae748e10c49ae384c50e12b42745986b8a6184274c1354b7284374254314dd0fa7489f1c636c314d71a62fc768364b713a27c5199a3845887697237c548d1182354a7))))))
(br 115
(br 111
(k 7 18 0xc31362a85f9c22ec748588cd16a2a4cb05536c3a46d8e124c2ec32c891061124d8e11323a426cc30cb1d231c61ac61aa3844c8e924c5f8589b63386d8e11322e4588a114a2f44f8cf39430c1dcb913e24c448bb0a936c678e928c2ac708d518a33c26cc312636c1962f56711233c5094631c748f21862ac5188914232c6d8e922c30c23cbd1ca36c4f85e97632cd3)
(br 105
(k 7 20 0x1421da5285093e1e4b18890a131c2ec950c13a4578810ed2643b4678e333433c2dc953546d8c90c10bb284284b70c70ab2de4495a35c2b49b0ad3545182dca112a6d97a1323543345197a1366788719232c498a71c6294b905197a29c6b8cd15e21c638cb192688e5)
(br 99
(k 7 19 0x2ac2ac7684b9c6608bf05a9c61c67687b2e62a43992211e12a609621c620ca10b7344648e11b61924d8304e31a22c46d8a92ea2dc6492615a0e65884496a30426c830ab2a4718e132c1065789713e274508ab0b12a47184e9823144084a95a3846487097e74832c748bd22c708dd18a2a4bb)
(k 8 28 0x629561562045494612a27c5389d17209f374b132c2c4a109b08133c688c511e3545e9d23247184c89511229c588ed1c6324c33342e46a8a518a3742bccf2de244368ed2ca38c5a8a917a1dc5f8a10625d4b18670f25d88b0dd17e2c43545488329c2f4519ae1562eced0dd2d42dc4187909659c29c5593e1d42d4578ab24c2bc2d4bf2442de419ae1262243989f254429a21ae2fcc38b50ee2c4bc9d21762fc568b511e2743d89331425c2ac8912614a6287493e1ae4088f12a274e106297e244478850912dc4b89917a284438bb14e7183c8bb16238c28ced0ed1164385f94e1da5582588727c27c519a214e6b86896a6582144396738c588bb0bb3846b986324c105f9822dc304559462e46485f8a3156344649c21722a44c8a517a314649861863849b0c115230c33cad14e2dc224ab10e324cb39414630c5c8ab1622dc658c5394152518790c258c4e9165bc428af1222ecdb))))
(br 113
(br 107
(k 6 19 0x1a2274b71a637c518c717e394708c31d23542dcb90df2ec2ec2fc4794626c698c7314244264df0df394638489761ca31ca12f4648cf)
(br 100
(k 1 0 0x0)
(br 105
(k 6 13 0xaf1322fc6a8c11be182678ed0b31966e8528a31be6886086794221428cb315627c5d98a1763746a8a517e5c8e5)
(br 108
(k 6 15 0x5396a1a255812cb7244399692be1f45d8628bb18e5086391a1562f4638a1176438658c5374354e10438ab16e5689d1423142ac9316a36cbf)
(br 93
(k 5 14 0x659162d4508568bd14226c5a8c319cb18970f21be3b45e8d516e608e10d51da578dd)
(br 87
(k 7 20 0xc70b72b4658db0b51aa2f4e919e16e1c2748a11a25c420c6b17212243848ace1d4384ad0a52fc658db0db33cc10a50a12d45b8b30ad31c498508ab2e42a4db17a0d66e86597e728678b71c22945e8e51ba354769461562e4618d519633c688e11ba4f8568e91b628c9d)
(k 8 23 0x2fc2fc508db0d63a4688c519c2849b1862945a8e131c3c89708715a0b51562dc9114a2b46e85590e3c85597e23c7482d45e92221c6885a9ba2e42f4ad0ad20c2b4438861565f8488ad1361a233cb51861966e85e8b52fc2fd6919c74aea6f82f45b8ab1960912f47688730c5acbf1d26f8db12e31d630c70852b4748db2d24e86f8bf18e3144186386397e3144f8dd2f45a8e914e0b931ccb1b62a48b0dd1d23545e88718a2144e8e128c26c568a30fa57c528c31c214a234618e12143a4618a315a5e8cb0ed1aa37c264c714e12620c748ad1365294215a16eb89721426d86786d84698a33c56926126528a719637cbf3042ac6085e98e25c538b30db1161be5086f9562ccb90ab1e436c508bd2d431c608df2942d48d02dc712f4dd0bd14a5f85e8bf0b5132498cb1561824289d30ce5)))))))
(br 111
(br 105
(k 7 20 0x6b8ed1b63a4708d10ad33c204c324c344ab0ad2e65b8a7162224598b90bf15a264618b11ca15a2c4c50a719e2547297214a3946d9c23a4354708dd1ca3a4811ae3242c4d121417e5888f1022ec688ab112354314b31ae162768c92f42ac7289b14e2b4588db1c21a25b84f8ab16e5983298a23c648e91725086887d1ca17a768b9192374cb)
(br 69
(k 7 21 0x2f4658d515633c6c85e9a214a2f48d1b60bd1723c84f9b21bcb68ab0793b4c30cb18e33c6893612a2644f8a714a2dc768e51a2354d719a16e17a2c472956354688d71361a2638bb1961724785c8ab30c2ec489661566d97e16221c30cb91ca3446b89319a31c5b8ab166354dd1921ba2946a8c519a2b430c558bb1965e8d1192418688b10d12842c4ab1923342e45095a708e9)
(br 114
(k 6 17 0x1924996b1d216e688499362c4538810b318635c6a8599723142fcb1132344748c921430c748408b95c4bd0e11464485c86a9a2324748ab2842a4678bd1a2324cb0c51c22c4db)
(br 60
(k 8 19 0x638b71b62ac2346e8d52cc52926224648b1172384538568b11863246a8c512a2e44488d1b638466c408b11a22ac618db1c2ba85c8b30963845884a98616640852926344224618bf1a24d8db0b119a36c678c315a55ac66c8588344ab2d45386e9461222d4b30d118635c709522546385a8cd18e384b9192658498409623b4528d916636c6b8b718a1b2314b90b31266a8c728432c668639861865f84198a35c2e46192235432c930b117210c538a514659899029cbf1da354618d713225446ac66c8c909314623c6a9a25e8e9)
(br 177
(k 8 22 0x4d8e117a2842cca91722c43846b8c5136374638f6324384d10d90c714a5e9563a426cc30ab16621c7499e1566d84d8a90b5344558c91d21566d9261a236c2ac9b1c235c6485898616a6e86c90e2246784f97213e7685c92a31ccb09b09b36449862942264418619461422c4b919216e28c4d9a23a42e42c4a317e2dc598e9384284688e919230c6393e0e2384688c916a6785e8cd08530c21cd114a2d4384b70d11c2678c71d255830cbd17231c1d4ab1ba2d416a4d8b92c42e4688ed1c2468c932c2cc5f85b9a2314678d5186324639b621835c558bf364364390b3164348679323742ac678d50a6624d10b33843447083d9622cc890b117a5186a8e112a28c629720511c22fc51b223442e4708c71663b57d0d93744d9063243645089b156498588910b13644d8c7132618518ab12627cbb87717559c2f4d718e17a31c6192a29c649963a42844d8cb17e31c618c936c55)
(br 33
(k 7 15 0x1c22c44489915212632c418d51c26885489317a31cab1921962c46b96613232c649b61362cc498cb0cb2ac344bf16e73ccf84a9b66c8e90b91a2324748db0b919265b0e0a92d22b46717a1523249312a618364708b319c4786d996324748a314a26ccf)
(br 204
(k 7 17 0x4796636c438891922644d89316c618ed893192344678bd19630d6913e70c2e4598b11a23846e8cf0310cd2ac708c5364648669b61b2618508e11693346e8c30a11ba234618e11566c8b5192498498e117a1c2344389b20be6d8c920c344558db19e3b45e8dd18635c5a8c932c18a13e5c8991b6166588dd1da0c84d9a23244485d8cb1262cc618db192384310b913227c4d8ab14a254648678c917e568498ab28429cdb1c26c8aaba8e9)
(k 8 19 0xe115636c688632f22f417a5c8631565e4cb1792646e86698617e2ac658d71ba30c6d8e136464812a6cafa3146e8b5186324659060e11766b8cb17a3b46a8dd1b6324931d21721425988312635c4d8599c226420cd11923a432cc309336c5d85989b06f0cd2cd6d0cd2943345d97218e3346c8c50b9354a10b90ed2ec628659a2172618a52d424c658619b22a4dd0cb1262dc5e8d50d52e45986598655827c9314e2cc6c9c23241665a8b918a26c334c30b72ec6e8658e11a26b85e95a16e32c95192418e90e1156354649b6ba8488bd0cb18e2e46a8bd1661862ac688db16e6c8e95d45d82b44a899136245751aa13255b56294bf19c32c24c6e8c91c2364364b91a21922a4cb0cb25c24cad5d4518a51d226ccf))))))))
(br 109
(br 118
(k 6 18 0x5083386f1ae22c4b9630f2518e11522bc558438b90b92ac4b883304538668b126c5f8c30c113e2c4558951461ec498af0c12f44c86091e334d3)
(br 93
(k 2 3 0x192748dd)
(br 95
(k 5 19 0xe915231c5b8a715e35c4d8749a62f45c8c91a21d26a8d9116254618e1)
(br 104
(k 1 1 0xcd)
(br 97
(k 5 12 0xc119629c6c8b1192384394d70b73143944697a1c2478dd)
(br 68
(k 4 13 0xe51822e44d89118e34c6c8cd0ee3845b8c9)
(br 77
(k 5 11 0x748628bd3946c82bca314e33c658d51c25c8c90d531c2f4648a30a9384cd)
(k 8 23 0x334a918a34c2dcd71920ab1944988b12a2144b89914e1d25b8508bd12e254575943246b84c8228cd28415c678b725426441595730d30b70e11d2364af12625c264ab0dd29c254508e115632c5705716eb08c9594770770a135c4289d102384658a914e3241d23947089719a324771ba20442aca1d23858507717a29d770e909d3846b8a7192328d21d234c314579ca364314e10ab17a3145b8dd3346491a1c21822dcd70cb3746c8cd1924f8698e519a2a438474ac25986985e9ca31c708c50d31c23e85b99a32c649620bd2dc5188b2ca1dc6285893227c65872982364b08a70b1384468c92e4314548bd1920b7334628dd1ae152608bd192b086e8e926419a4e8b31924f86e8e92543a47086b8e13144aae61921c2728cd2c43a46589514e2dc8d09d17a334b91ec394558930e535c34ce9192304598dd35431c6e8b31c235c668b917a33c91))))))))
(br 107
(k 8 29 0xe513e2546789b1a21ca708a115e2cc64982182458ed1261922c46e8811a22945e8a110a25c4d85a85993a2545e85e90631c588c30bd15c27c419a26089313214e2d4528911422c46889316631cd917e1a23b44589534ce90e10b916214a618cf14e7285c9a61d25a8579821663a4a11925185c8678a3304478991da6284c99a0579a22e4609ca374274e9192334d50e51a63646e8e10cf1c2608c90e91b2304304c3142324b50ed2e431cd519a6581b2be93a23c364a52c230c498cb0f633c4689517a2e4628c9091344b48af1a63846086790a3546e8cd2dc304768cd0ed16e628408ed2945989518e18a438bd1aa374bb)
(br 105
(k 8 22 0x608ad13e2144a8af0d9116254b288d35423c4089f10626ccd1621421ac2c49b16e2fc4799e08d3046a8af12a2fcc505f0c120c5f86314e23c2dca108f2544398e748b31961422145f8d91a222c33c578bb11627c588851b2344ad14e25433c5b8a711e2ec6899a1262cc6c9aa708599ba046942142b185e8cf24413c9313e30c2445d17e2144a95a14a30c5f8af156314e90cb142374629121761d25099a19a518658a50752845e8ab083234368873041863a462b520bd156bb8c75f44a8748c12942aca10a522c669621962b4478558f61d22b4c70ad224518629ba304993b4648e5)
(br 103
(k 8 21 0x628ab1aa11e56856962374284518c33442fc6e9b23242ac618970c32d4478548c12fc64996136136428d115e30c658619b2324b33942dc4d89513a354658448c91722cca10cd24c334970f222c4689f11e12632c1643c97e2ec568c93042344f8bb0872c2598c91862ac589b2708508bb0a9384608708c117265872824c873645489f1061cc608bb14a5a86084f972558dd055982384658b926c21ca30ad1c2618c93b40af26c478732c62cc3c8dd14a1525f89f3943945f93a14a618c90cb25c5d8458b11362bc618ed19260850883192638378a91922945f8549325ac2ecb7334e9)
(br 101
(k 8 23 0x1aa1da1da5f84b8d12ac2e49f18e6c8c114e33408b364ad0d5274538a11a224c548c117e2ec13a548a7176344cd384344990ed172304669622f4364609860a73345d96e0a91aa668bf0cd2f45a85089317a4389904b90e1ec378bf3b41265089915e3b4689361122b4769560cd2cc4c8950e2132b08570bd2242648109d3442fcd90bd30411a5992e19a5598672861c97156152728a10e5234588951da1ca5a88b0cd1ca478234cd1a22d4769661623641065796a3947098e1662dc458a116215e638ed0912d44d8bd09b21c2bc6397e3849d3a42ac5b8ad15e2c4498d109f33459889146384608bd18e6e8c9)
(br 99
(k 7 22 0x3b4ab126b888712a1a25f86894a2842b4d91722c46287697a30c5b89f0bf1421ac6c8ab12e1aa23c4e85f94248887186748c90608b72ac5082fc6a95e2b4418870d5284558c13a4284499a22e46484d8ab192619ca1aa6646c8ed1ba5d8e1)
(br 118
(k 7 18 0x1d2364364a512a14a508c51923346e826cbb1aa17a608e118a3946484286112223c448c91521426a8a3176669661aa2a4598b917a314488bb1563742ac748e114a20c3149f0d521c5d9821aa728c91b2176334708c9344af04499a10a729861aa344648e11861dc30c688e1156314598d528c5d8528669662744c8d11aa2ac618b13a41666c8c92b4bf)
(br 116
(k 7 16 0x3645e89f14214a334479a217a6e8518831ba14c4f88b0d6204c50c52c4334e119213a35426c2942898a17a5b99a29c608629c22c42f4319a25f8498a11223845f8c50b736427c468ab13616a6c8364c5274688e50d11265b99a0e5102668c12bc6486c89d19a6a9661aa2942bc2ac9916a2dc4b8a5334608dd1925d8688a51ba0ab23c294314dd29c5b86892e2d44d8b11666c8c11c2324c3)
(k 8 22 0x2c46082acd52fc2d4d10b73341425b88912a23c5688d1322c4528a71a2314559b22cc2cc5b8a309716e5f8890d917e2dcb90d11724c842982619ca3245d8182628972ec14e5b99a3646a8c91a21722b4548bb09304b96628c4d98a2ac2ccd50932541ecb516e6084087292e3545599a3246897e17616e7285d99a3646491e2741825b8d527c3145a8d11622445d8629b23343648f0e513e2d49d0b33042245b8c119a569860910bf2d4bf8cd354468a515a2744f8b11561ca628c915e3446c8b3284e10394930e5334b28bd14a1dcb71923643945988f1062d4648cd1b2518608931b2558a712a244578d5136384dd))))))))))))),
(br 118
(br 100
(k 7 22 0x599525bc4596910a274368cd1b23944b89117611e2b4538e313e39cc10ad30c57824c24c9d2843287d0e230c568891726f82f4c10a2104d098b0c115e3943888f57c6289317e264ab0af0952ec15e4298221c538ab19e35c618b13a437c26c5a986364748ad1c66a8d1)
(br 114
(k 6 14 0x688bf19e2343d86f9822ec33ca11521762fce10bf3640e6528af16a3644c8a31ae2fccb0cb19e3445c8bf1c2618628891c222c618b90cb284ab)
(br 108
(k 6 21 0xcb2e49f1362746e8a112629c24cb51a6172588a919a2f428cdf0cd1a62946e8a31c2638e70cf1423a46689f1ce5983049f19e5843d8cd1ba5d8518d510e097166af8b527c6e8e706713a4485fcd5284bf)
(br 102
(k 7 20 0x1a636c34c4a8e717a2e49b18e274578e31a22fc708448b11a22a45f85492639c698e30a92cc36c950af384a309d2ec2e4468b314a34c2bcc70952ec5e8913a43442bcb91ce314718bb1522c45a8bf27c3a46287190a2f4688e70e715e518df30424c7083597e2ec5085788514a35c7b1ce38c31c578e714235cd12640d6578c118e36cd5)
(k 8 23 0x1ce2ac468a517a2d4588468bf16a718d717217e38c990c3374478689aa1267498e1d23546d8cb1a22bc9714217a32c508638509962ac6d8c30cb2ec5e9621962fc990b125432c28cab19e29c618bf0b22546d8a12d46e85a4991461245a9631d22a4428598bb16a508528c722c538508a918e4d8598a519e488599961425895a698508b90b512218e5c9621564e85594a16230c7b0c316a2e4638d721c7485c8c32b432cdb05dac23a48d15e1a6224930db1ae4c828cb91a61a64985c89130c748ad2f436c30cb51ae5485c8e91762ccc50a518e2c49b0951b66a9be19e0ab25c678e90a52b45388734c628c717238c6886395e19628c458e318e09921cd304398e314ad39c6a8698870bd2b4748b137434c6e8af1964686788716227c6e8738af2ac38cad2d46f9820dd1d22e46786795a1d2558629666089318628c5a8a7142254e1)))))
(br 116
(br 102
(k 8 22 0x5998e1ca658bf1c6468678e717627c6c85e89d1b2658bf1c612e21cb30af12a3942cccf0e519e3785e9ce21c718bf5ec9b0cb0cb39c2e4bf1aa33c7185e8d92942f4678e31f4a90b315224424ceb1061b2528bf0891b25e8468e52e62545989317a658448ab1d61364e99217a196579765b8558bf8b71d611a559661262ac6384997e3749f1ce2a4364a509f15e2745589b1ce658e33142dc6584b9763144e8951c67082b43f86b2e227ccf176294418ab18a1365b85e97e0f66383d8b7136648678c712e2946e8bf2a42fc324bb0bf2145c8a9354708e326412a5d8a511a2143f8cf1ca6982ccd91422ac3a86597a3046285b8c51827386590a16e4a85995a394d1)
(br 108
(k 6 17 0x1722944a96f0c725c4687f08d23c538698d1182294304a71662e44c9ae0da27c4796e09b2dc9d0b91967285286191a2e4c50a71962c46b8b91526e85d8a714a37426ceb1061864789d1462dc6d86d9725e8e7)
(br 96
(k 7 24 0x24c5398a3744a84998e394254cf1ae2944e817cd717e394628c71562ec6e8c30e50a73446eace6a4198698539ae3a8728dd1ae4d86e8c32cc718c90bf38485112156314718e11a630c448698c31a2538970d135c3146b96213e2944e8d128c1f4c939c38c38c950c72345f8e10e1314af15d15e39c20c4d992384728b11ba35cbd)
(k 8 24 0x618bf0bf2942a4bb12a1ce578254a71122c4d50b936c5c46a8528b12e45b4c30b929c5d99e6989d1923142346b8e11922e4354548ab16211a324429ce2e5751320ce384648852541622ad753142a4588c51c23244a8db2bc1c64895a0952c4284ad1722a424cd71ce6986d8b118a3544b857992192438ab1ae34c7093a6385285f90a32c578d7126254638c90bb13e254648d11626a834cc718635c4d8c91a2568638d1314eb04a8db16329c5f9d61364b8b7196284558b914a39c6b8759920a73acd106a9d66287589d2c4448c31c25e82742cccb1aa30c5e9d66e85c86a8cf136374648b957c2c4648b91842bc6585898e5b8234af0af2c42ac851723245e84699627cc50cb18a2bc4d8ad17a618648bb1861762f4cb18e18e3acc50af21c5b89f0c32b46e94e16e30c2945b97e33c758a11ba1965e8cb95e19e568d50bf2e4a90bd1963245089f0509925789b1d618e5c85e9ba4c8508cb344e5))))
(br 114
(br 108
(k 7 20 0x688609ae384718a111639c6d8648d71c62fc4f8e71a2518508951c66a8418bf13a1b6508c113229c2fcbd11e38c628d110e2d42fcc31ce5b836c3e93a1bc4788313616e5f8a51ae6580a2658bd182618b114239c6e91a0db2d4648e716e30ccf)
(br 100
(k 6 19 0xbb11e2644f8e719e31c5f8c31523844a8ab0af1be2ec708e71521765f8970ab1ec39cbd0bb2c43847394e0c33449d0d133ca307338c186738cf1562f46e9821426a8eb)
(br 97
(k 7 18 0x5c87395a2a4384c51221c23b89b0e729c468bf1a238c314708ab1722fc718eb2145a8628991c62545f95e11619e4c8af0e22dc5f89b14e28c4a84e8ab1b63047595a1ce5c4448ab19e5486788915238c5798a18a2ac8d0cf344cb0569962746384e9c615a5c84c8eb3442acbf13e1ce6794a18a182658db1c22b432cbf0c1196448c70db294bd)
(br 81
(k 6 15 0x182224cb1522fc6a8b10bf38c234529a215e1c6588bd1aa2a45f8ab1ce508588a914e3045b8639c63446a90e132354588c10bb37cd70e71ae3446f8d52e436c608d51a2708eb)
(br 92
(k 6 16 0x37c5b8719061426388b0d536c5d86a9362b44882ace117e1566e8559ae1766a86b8dd38c850853444485b8e115636c36cbb17e5784c8e139c3845789717e26cbd)
(br 113
(k 5 14 0x5285595e2c46b89f08d31c6a85896e16e628dd1d615e5a8c10d718a374bf)
(br 65
(k 8 19 0x13a508910df2945a8c71ba0c2284678bb0d12c4344b50c11a2628d218a116688bb1c22946f86a8c532c32c678d12442ec588d127439cc10a12d45908f1be31c5f8c51ae3542d4cf1ba39c36cb10cb3041be5789f0b21824d8dd34573066942384608b51221b619a65891176344690e11560b7354a11761b63445b8a51be658f237463ac61ae19a688e11ce1ae39c9b1ba19631c5b9b64c86a8609c22c44d8dd1ae5486b85599639c29cd11c217630665982334384db1ba448eb)
(k 8 20 0x6b8cb1821166d89118a17626c6d8df18a3c83749b11635cd10bd332708eb0bf1a217e608e11623541c2509b631429c2fcb71ba37c688e10bf2ac1be509b63142be658d517e1aa4885d98a162294db0a713a36c5d9c218e688dd0cb1aa29c5b8d11ba31c628e6bc8f23ad630d11c21425d8cf162196608658c12ac2ec5f8a71aa32c6084596214e304659563985e8bb1626d8558c11b63445d8dd19a1422f4e114c7591219e35c738dd16319618e6e9a214a3745a91617a2984589b14e37429c578df1aab49421cec48e10bd1c23546b9760a526c6b8e11ce374db1d64c84e8891ce1dc5f8a514e37c6284e8a52f46085593619622cd51ba15629c458db14a708284ab33c2acb11ae3aca9))))))))
(br 112
(br 108
(k 6 14 0x6589f3145a8628770de5b4c109f3544385a94e16a3548f09d1aa304cf04e9522ccdf0c11aa34c6d97a176668e7)
(br 102
(k 6 17 0xbd0bd23c3f9671121d44a89d19e21c156678a916e254ad0cf37434c559a217a344bf0cf2ec7185a86315a26424cbb15e38cc5)
(br 109
(k 4 14 0x1966f8b319227c6e8549a635c5b8bf1862e45e8c5)
(br 104
(k 5 13 0x6f8ad17a2ac37cb51ae27c598bf18629413e568a31be35c648bf186698c5)
(k 8 23 0x738af1262ac324eb0659be34c6486993a35c5286b8ad3045c9520a53ac6f8871a62fcb30449d62bc2ccd3182354428548c11663246993ab285a85f9d6142698890eb1be35c6a8b51863249d0e71be2dcc11724a85a8d317e39c6f8d70a70eb2dc5c9aa0a73ac6f8d71a64e91612a2bc428d31522743046993e12a31a698c12b42e4d70df1a6648578a90a934c34c850d325c8733c34c6b8d50e712a05a9ce2bc268b7166234bf0e24987395a2746a8cf3042ccc30b514a2b4eb0bf2e42bc8738c35c2bc5b88715630cad17257c35c851922ca2948d0a9172324658ab1ae6f8608b913e24cbf0df2d46e9761121a65f85f94e1d6224c90bf182338254df14e418af0649be3c8578df1a63acad0c30ce2249d0df16e32c498b31ba5d85d8dd244274658c321cbd0851762bc5a89d2c232c6a84595a27c5f8990b30b31724b85f932166488a510627432c5b92a33c6345d93e0bb32cd70cf17e27cad304c5)))))
(br 110
(k 8 23 0xd119630c30c659c61a25947187929c6786189331435cb30599622e42b48516a2186795222414e718930b116a5986b952b18358b116e314618589662b46b93a1866485c8c313224c2c4e31aa33c5988319235c8b37c24c678d713e2fc688db196126738e333430c344b30d10b739cc90e724c37c7391224430cb915236cc70719963445688919e3546189f1b631c549a61c60cb2c4df1862a4738870df2e437cc71921965f8b536415622c618559622e4548c71927398218e244bc8831723246d8a915618e5a8cb16624cb48a510a34c6c97a12618a31c9111217a3144f06194e25c44ac616e166508a916a2ac5693e0c31523449f15a2945e8d609d30c598c715631425cbd05f244830d50bd34c5589914a2cc9509936c2f46d8c71125f859ccb17a37c5086f8972cc3549f0df274529621626c82ccb71962c43e8db334eb)
(br 108
(br 115
(k 1 0 0x0)
(br 117
(k 7 20 0x2dc3346487d11a628b50b70aa6a8db0d711e28c6a94a0792dc6a85f98616e31435c628a75d45f8ce36c1f0cb0bf0f25b8659aa29c2a89b0c416e6288f0cd32c5a8d51b62186584f9aa2946285088917e2a45a96e36dab04798a3546d8b118629c2dca517eb18628d516236c5f8cd22c36c5a99e19627c14a628cb19e3247189b2dc2dcd50a136c9d0cf0715dc448a12be3543e8950f636c990cf2f428cd1)
(k 8 18 0x3243243249d2dc35cc70d713e36c5097e1824a85f8d714a628af88f17e324b538c668b917a0b318e5088310e2f44a88d14e2e4618c90d70b728435ca506b96e2546d9361664185e91a14e5c89118614e648a361c2cc29c830d52842f4d71863244b8a90cb1ae29c668b3162254284548a72e46716d295750d71621b6528598c7284468a70b31425c86d8b130c29cc909916229c528db1863246758c2dc518b90b916e344b10d526c6d85c8db29416e6b89120c6686d992458648b31ae2da3c8619421b616e3249b11c488618d723430c6f0a720c36ca5274df)))
(br 106
(k 8 18 0x698bb15e27c678b11522f4508d719a25c638678579a230c30c5d8b5112294e30cf1ae4d8db04a9862ec648db0fa294c50bb12a2c4668e3112324689726f85c8870af14e6187192a1c6688c51a62f4678b113e2245f8c71ae608498ae8a719e22c6d9a627c508579be1a6669ce18e15e32c9f09f15a1965492623cb689b17a13e2a45e9ce12631cd70e717a224a7132162196538d31822d424cc71ae3348b0b719208d13a5cd790a63c8a70d72a4c50e095e31c448419926884f8c717632c538c530ceb)
(br 104
(k 8 21 0x5198e234648ab0c134ce31962f45f8cf0459c66b8cd09519231c31cb70c735cc2863aee24434c4d88738c15e1f4c91a64e8579b61c631c8f0ad264334b08a3091274bd05b94623c4c88b0d226c4699e0fa2b4254cd19615a4d85393a18e33cb98e32d416a49922106578579325585e8ab08b3243348908b33c2545b96231cb937c1922ccb70f65845c8790a528c4e8cb09f09313e57c5597e20c528a317a35cc111a18232c5985593e5bc304bd11a2bcd30a31964c832cb39560be5e85591a35c5886589917a5c99a738c305397a33c738c514a2cc61837c95304304bf0738a72f45a8e30b33245586794a30c478358a72fc2d4df0a51c63246d92a5185199a18236c558af18633c718a127c638b28c519231c618ab11e1b65286493e2d4468cd2b4eb)
(br 117
(k 8 22 0x2dc6b8bf0cf32c32ca70e731c6d84183b95a25c428b32c629c14625c5989539c539322fc4e8c70cf37c6597a0bd142658e31a635c568db24c31c6985a99638c678d72a430c33c6b94618639c5e8b331c30c4788d05399e738b31ae38c2249f15e2fc33cbd15a0fe5744692a65829cb31122545e8db15a26cdf2c416229c5289939c5588f15e2f4718b70c196227ccf0b12fc598df0b108533c4187111a2944c83c96e2b4599ae6086b8a31be29c5b85399627c548ab2ec1322fc6b96e2f47385b8db33c304658739365886d95a38ccd03b9c61124995f11a1f44d83b95a34c668334932cc6d86d9be10a36cbf0b32bc2fcbd0ad12a2cc448b112615a2ccb71821b64c8bf39cc90c908d14a7386497a23c39caf0b7192718ab18629c38c5888333c2f46489112e29c5597615a24c608df0771425b8c935c35c5b8379662c4528e3334c5)
(br 115
(k 8 25 0x2cc2ac5983f9b633cbd0db2d44f816a5196510e29c3699e38c4f8db324324710b95ac38c6490a1462b436cbd0fa27c649320fe659a62742f4678db13a2dc5a92e2c46282ccb71421fc558c31b616e7185a97e27415e24cc9156588a50db31436ca90db0d3324618a92f4b084d8bd11a30c548a513a2ac698db28c2447b31c2c430c5c8b31221862a4b112a5e8a509d19e36c589961524189b0b31322f4588a51721b632c83314539be0b109f314548a30d6254cb0cb11624c558c318a28c5794e162638658932fc21c5f85692628c4c89509334c24ca716e2c41fcc318310e579c618e5e8df0cb16234cd707d10e12e2f85195e27c5f8990a32f4c930412a678c713a314498a916235c418a11821be304ab0bd19e698e309117213235c0b4c50de244a90c12c428d830b15e42a44b89f5bc4a8e332ccd)
(k 8 22 0x31cc91425685c96e10e35ca30bf2bc5889538c658cf0cf16a698cd17a1761767186498e33c598952ce1d46d8cb0c91862c44a8db1964689d15217230c4d8d31662c4ad0c91b65a8d714a1322c41ec5c8479621962c4b330c678678679962c45b8db2d436c5289319e32c36c9525c6b85784593a33c5c992628548679722c4508c90588569422ecc31926285994e2ac2e4314c316a0c530c871121222545194a0ea6985c91a65824ccb0ad34c4c8c935cbd0a1192142598bd17235c36ccb08514232c5e89715221cb10b1196628e3334df05f84998e32c294af18a37c31c5c8df15e5b8648d315e6785a8c71be33cc338c6688917a35cc1))))))))))),
(br 117
(br 115
(k 7 21 0x132254608d71662bc4989b11e34412e5e94617e36c850c118e264ad0b315234c608a71a26a86b98a0ad36c628a33242a4569961322a4638c31923146d8cf2c42ec678ad12a30c6899a12a33c548c513e24c588678a932c688af1925c8668bb12a146678b31b63445c4c918e11e5885595a3148d)
(br 109
(k 7 14 0x2f4768b297e0bd33c5f8df2141bab288f1be3b46706790a37c214bf07f18637c671dab385189f19e3b46f92a2ca2fc6f8ed294264698df1863b4870cf17e2ec688c31a63b4970a31d23745f89d1da37c6194e0992f46f8dd31c324458ed14e26cd7)
(br 103
(k 7 19 0x1365e8e10952c4264b384e97e5a8d732c3b45a89919a3888518a2ac538d11a62345285286294e2c44f8629c62546b8d919a1c62944397a2ec2546897e16a658ed28c32c5e8e31a21725389b132294708c537c1462e49b1a614a538d115d334618af18e254e9)
(br 107
(k 5 13 0x558e91b21b237cc50c927c354a119a18a608558a52d431c6488d1c65c8508bb1724c82d4e91c6538ed)
(br 97
(k 6 16 0x14231c628771c63b45f8a70d10d51d25387498a18a6f8bf1c238c2ccb10b131c851761fc34421c9d1c61ba5882394e14a628689762342b4e11da578568df1da0a11664f8bb1c26a92612e13a4f8b11da38ccb)
(br 92
(k 5 9 0x6884f996384648c50bd192314af17f15e28cdd0bd196374688e314e2acdf09319213e748e31c2374c7)
(k 8 24 0x6f8d51c213231c6a8af32c7686386497e1be718930933547695a0af32c648569c6384498d51da3e8a711602b4bd34c638bb25c5988d0df2bc12a518b3384538c11b22c4478e31da6283f8c715e29c548bf1663646289d1da1662fc498ad1aa314b119a6e86f86495e2cc628a516a2fc718cd1ba3b4d10d117a36422cd519a18a6482bcd517e478538cd24c2c44b8af17e658628d534c2c44a8c916a314c73a4162304b58b31c6658599921c6708548e13542fcd10b315234c638df1a21a637c6892628cdd0cb3643746a8bd29c22c4e96d14e34c688b53a47693e15e16a4d8d918e2f4648599c21a22ec638d929c2f42f4df2fc37cdd0df38c08529cbd17e31c6e9d20c72f45d88512638c688992b4344354bd1923a4708d92543242544d9ba31cc51da5586885a8c11162a49f0fe10e5588f06597a334970dd34c5d86898a16218a6e8d51b2578629c61aa5b45a8a91a617a6e8bb18a38c7098e3b4a1)))))))
(br 115
(br 111
(k 6 18 0x2943546684b146204a90569025986e93622c2b4599120b33946e8c532c12a5d88913a56c668cf18a17a618511022b65982f97d19a224cb2e42cc528d51ba2b45e95609532c254b91aa2dc5e9c217e166628a712a6d8e9)
(br 105
(k 7 28 0xe2468735ec4287713e254458c7324718a515215a4d88913212633cd51960a73244a8b31c6508568c316628c658af14a768568a91862dccd04a9aa224bb0a914e56c5b84993e284638e31761c6324950d71da4487190a35429c24c9f294c10c936c2845b8ed0bb15a6085084c976b18609021da2ed7118e12e6485699e1823255b1521422b46a8c114a2a48904c96e28cdb2f456c5b8d71962bc64854966688e5)
(br 114
(k 7 16 0x538c91a223c708c313236c5988d11626c29c5f8cf17637427cc10e131c6d94612623c4589b0c3294518c70a9274274bf12e1825d84796665830cc108129c478a5172264588709661866386282199631c8d0c333cad0d116231c6685c9862ec558e10c72842c4c117e29cb7)
(br 109
(k 4 10 0x31c891922c44c879146234508b9)
(br 89
(k 5 18 0x1862c4558bb0f632c748ed18a384c71ae0e131c5498b2f6214288611a2579630f227c538b9)
(br 102
(k 7 18 0x18e3b4304bd2d256c3b89f1023442f4568b728c2dcb90c324c6785b8d515e31ce91c61722b45b8a309f2c42c4c70b916e3a4d11c66582f4c1162374678c71962e4578e32ec3045887515216e5e8a71762b46385d8c724c2c46199e38cab)
(k 8 24 0x618a909312e7182b4e329c14e719d21c6518658ed2ec3b49f0309c6574498b911227c548bb1da28caf0e32fc2ec768bf14630c508bd26430c5196e0b127c578bb31427c478e31721624a8bd15232c32cad0bd15a4b8a338421c548c51862bcab08b2c61e45889517e324709aa1862944a95b1d229c4f8c511e204708cb1466b822ca708935c6585188b15e5f84f92a2de2a49307309f35ce9344c119e0b71465085f9d21d21b4458c3324708b105699237462845986384384bd17e30830a6498638c6288d136374658bf1c242823c648a12542b4e318a32c7085597e0b130c5597a1c2518519da6085087695a2c46186097a3749d0ad1d23b4588618e30de2fc518af1da60828ce31d22fd6102f98a658e12a432c5b8e12ecc7)))))))
(br 113
(br 97
(k 6 20 0x1aa4e8a91ba17a374b50cb17a21cb91d26f8a709f0fa2a426cdf17e2ec5a85a95e1d24489d192728d10b507d3946a8bd11e2746f9820b72d4b10af28437ccf0e919221c4f8d71be3b4728cf17a638748cb3142d4e1)
(br 112
(k 5 17 0x2dc528db1622ec6b88d1aa2b45c8d917a3142d45e8ad18a354c10d327c558cf)
(br 105
(k 6 15 0xb1314ed2b658417e6294a3444786099218237c6588f24c24cd51ba10e62c3e89509523c5f8df1ba35c638e52dc1422bccb1ba35c4786e96e18a5f8c71be3949f0629422dc6f8d51362bccf)
(br 107
(k 6 17 0x15e14a5f8bb18e28c6d88f1423942ecd51d233c364c91a21d25c86c8c91a22344a8bb1aa2e4b70b718e23cc5)
(br 95
(k 7 15 0x5c8c91ba36c4f84f89313a2bc528911ac3b432c9f1ba324364b71f41b66087698e3646f90e0e537c6d8dd087364ab0db1ca37c6e8c923c0e26f8529563245788b16a2c46e8cb0cb31cbd0e53a41f46c8811622d4648c7182126528bb1ba628cf)
(k 8 21 0x1823146a8639ca3b49b0e5244588639b22ec32c2ec2b4e5354768e917a37c5884699e3446c95e1d2344528bb17a2c42f4d918a33c6d96a18e1425685b96d1165e86397615a518519ca314528d50e527c7684f9b614221c31c9314a364a70b71f421ccf3242dc658a11922c46c8e51521225e86c98a6e84f8db152294438c115e3545b8b11ba18e36c588a51522dce50cb2f40b26a8bd18e5b4749be5c86a8d11961b25b8b117631c26c910a52843b4c90d91aa31c9f09f1ca5c86d8a50c72e45d93a1722ce2d4769823446c95e0cb1a25791e1a22946a9be1b237cdd0df33c9703c88b3644e8b518a1964f8a71da2bc5c8d517615e294568db11606e5c8c913a374588b51b22da27c4e8ad11e374c50af1725d85d94e728d119e1a22dc438e5152374658a5172364244bd0873545d8e937cab))))))
(br 111
(br 109
(k 6 13 0xab17e2dc568bb1661a6294648ad1a2394344cd0c9384850ab15a14a5d8c719a3841e4b30bb324930b315a244c30c519a658e9)
(br 116
(k 1 0 0x0)
(br 105
(k 7 17 0x1ba14e4d85e8c51aa5d84d8f218a259630dd1ac2cc4c8c5176388578c510a2f44f9921763d86b8ed1ba3242cd5b0d626d610ad0bb2bc598bd12a7084c8d519a2942ccc51922048b0c51922dc4b8650b72cc6188f1aa374679221853146e9961ba23cd1)
(br 101
(k 6 15 0xc51ca35c7683e9561863b46392a186668498c51ae448628bf14a2ac518bb19a5c85493e1da6c86c99e17225467854926334e10cf37419a59c3f956234678931ca2d4d1)
(br 97
(k 6 15 0x24ca90935ac2a5650931ba488638e52144585ac990cf5c4b087b2f45785e95618a5d8b70ad13615a598dd11a2dd5b045aba2fcba8c713a374728bb1aa27cb90bb0a92fc274c515a3742b4c70c52e4c9)
(k 8 24 0x334628dd1ae27c15a26c3e9261125d84084d98a6784d8891c433d610a93743148b0a917633c638dd2dc3146788b1764884d8a50d65842898b27cc90e518a374668ed1aa2442fc4b97a264599461ba558584c90c92ec2ec5b8cf18a2d46690a17e15e6b8a914e264ab0d70893242ecd514e17e4789f1ba498b495b11a5943b8b71562646a9466882fcb709d28c35cb314e19a4f86392a16e4d8cf0cf3446e82fc5997a33c6e9566c8448ab13e3345786896a25c3246b96e1763346895a19233c8f0d92545e85e8d52cce104595e33c22c678e112a2d4569750ce2a47284595e294628dd2ec2fcd90912f45b86484b97a3745d8e11aa518678dd0bb2346a9661aa6683648b16e3842bc6c9a21b2668578d933c598e5099374ab0a31562bc648d127cb9))))))
(br 109
(k 8 21 0x3a47698207098e2a8975d4132748559da4e8658a128c1462c431c9d32c4989719c304768cf17e24c6e8a713a3c860ac61ae2fc538a314a344468b71363747090a0893844b8cf1ae2cc6889f0b7166182508933b46385d4e12b46e8b93341ae748ab2c62344d8a51922045f8c31a2374294ed19a3848b0a71aa3044284a8e11da334689622ca518b7166166384bd0b71da3a4a11926987487494a34c508b9192234708cf19a3445f9b205b9823145e8d9146214a117e35c448c917221c638dd2ec3345888b1c22b43846586599a5b8d714a11a2645b9821c2264b30c71122cca70e1156374c505094a5d84d8669aa35c598a513a264628e115a23cb90c10ad32c5c8a530ce5)
(br 107
(k 8 24 0x18205c982429867288f18a1822ec5a8b918628453887384668dd1da2f4678c91662ac2946e8c50528c1314728bb384678c919a3b4a31261b23046285a8c53b4186608bb384364b91a637434cbd0ab334cb0c11a63b4b705c8bb182274e51ba6a8618d92fc17a6c8951722144889d1862d43243b8c31b22e46a98e1b2448d10d913a4d84f88b13a5846187b2942d46394617a2ba4e88510226c574c310e17a2742894a14a30cd112a608bf0d111225cad8990a717e609a62ace9)
(br 105
(k 8 24 0xad3545f8608b13143145f93e14e32cb50c72dc668318b10f21c4438a119a67864cad16a2546691e11e364588a72be194408ad18217f27cb519e1ec548cd09f162314678a92fc5185f8c3354a53a4598dd0a71822b429415cb31265b86c8bd19a4784f8ad14a4b85989515a3a4619aa0ad12a244bd16628c4d8b53742345285296a25c5e8b70b33743448f1b25785b8cd14223c2b48506d2f229c4f8b32942b4c933ce102785094a234618c90826044f83d8c92f45385d8278992844d96b24c4a8bf06294a5895a21c3b8528619422d2448c709f142224b10bf25c6789b3a42f4234529421f4b688913e14a748c53042bc3146e8cf2f4a30539d227c378a31b24586384c98a15a378b110e14a25ce90971663049f02b94a31c5a92614247996768e5)
(br 103
(k 7 20 0x9b09b1763745a8af3446686e95624c6c84d97e728b90a1166254b58c51722b44d8dd324394c314e19a0b7334991461ec19a5786693a28c4c93619a4585889b0c92bc598bf15a224e50e516e688a70e530ce90bf16a3245289b0c9394618c71d27684c8b50e514a508af18a3542745a9b22f4588dd0973a45c996079142668972c60a1334af11a23c0b12ccd514e6c8578d916623c2cc95176338598b11762dc628cd22ce1)
(br 101
(k 8 18 0x2c42745f8a51aa25c5a8b93645d8769822f4618c519a1823144f89517a14a6c84b8d11b26686c9aa1b24386696e19a3645d8d123ce11ba0bd13e16a5985b9a2668af12221c448574ab11e3b42949f1721724b9b219a4584885493a5f87688f13e15e6686693a25c2d4b905512e438e10ed2fc27ca131ce905b9261aa16e55952274284b50b31565685f8ab1aa6c8c10b71666885094a142142688b71262fc5a8ad3b415e1bced12244876932112628598a50b72d44384b9362be21c4d9562bce909916316a5984c93a21c6284e8c515a5586692e18a7485c4911525944d8e915a528599a211a2b4c130ce5)
(br 99
(k 7 17 0x1122845f9ca2b45a8dd1723345b8c317a25c2bc19cd91822ec7286c9ba1aa619da09f26c558a717e2a4598d917a2c4c505c90a24c5786a9423642647699a099334b70bf29c3649716a1423b4c30618da3544c8b712a27456992748e1)
(br 118
(k 8 23 0xe13a45e8d11923646e8c50c51d2344538c91b21a26a9821821aa5084f9923945684385099a6c86c9c21aa5286c9560a3364bd18a374b30d51b228c5a8cd1523a45697e15e17a2cc468ab1aa344344af1422c4c10af3a4628dd1922fc3343349724c568688cd17e2ac579ca06d126508339922a4324970ab344324a711e1322a4bf09b2c6668a33643645f86c9923a4628559ca384668dd22cb70668d9304688b48d11423947096e2545685b9260f63446c8bf2ac384a31ba5d81cc284468950f6224d59aa668bb0aa1aa3098706a9522957b0d52743f95d1162445a8770af394c3)
(k 8 19 0xad1ba30c4a8a91b215e30c548a31562f42ecb716a2546688f304304b30ad27ce10669c26a8bf0c90bf28c2fcd513e0c92fcab0648d92fca705c9aa578a115a1926e85c8d115a3646689f156374b30bb15e2c46498a15e2144b8b30a53043049b172182648c517e6181e415e7097223c5598a334568dd06e93619a608b911e6885c8cd2cc2a4bf0ab364194384c10e6204314b915e61826cdd1422bc558bf18a1666191a11e1c2508af1b23345dc5597e21c538ad11a2ec689aa5b9ca1ba27c394d51321526686697a2c4354a707d3046885286c99a2d4538af18a374708224cd1c22d4548dd2f42f4728d12fc6496e1a24a85287294e3245786c98a18a708dd1aa0d127c528d53345f86c9321a2126668e118a374508c92dcb30244c51a2728bd1c23546e88f30ce9)))))))))))),
(br 108
(br 114
(k 7 21 0x5b97213e33c26c5096e29c628cb2fc4385994a2542fc2fc750d2294294658ba1f43297717a17e4f86f2da618658a514238c6791a18629c30cc117a32cd70bf19e6e8e706a97e39c6599214a314598c916e39c678e319655830c6494635c6088f15639ce10bf0cf284528c917a384ed)
(br 94
(k 7 24 0x558b11225f8d719e1f44c89518a3444f8b50c90d135c4a88f16627c5a8e138c4d84a8891ae30c678c529c19a6f83897e0ce589750e158437cad1aa2444d97236c6e85989f0c52ac6d8cf14e7584589d28c14a5389f13a234518b51763146a8609ba136558b919a14e758db3a426c4a8e90d32ac638559ba33c3245596e13a518d13b438c758e11d20de6d8ed19e2dc3a4c317e0e1274df1ae2d41542fc8b324a9)
(br 118
(k 7 20 0x5989b1822ec6384d96e1a42849713a2a419e1365b89f2b62c55f11a0fa4988115634cbf0bf15a304dd1ce156284738dd1a22246594a14626c659c217e234488b713639ca70a117e1365b8b11c239c5d99a0c10a11644e8a92dc5d8d30b72ac6e8e70d5254c909f09526c5289717637434ccf1c22ac518e715232cb5)
(br 116
(k 6 17 0x6b94a264588cb1762cc2cc4e9aa16a3746d8b1166274698ab1964f82ecd515f2e4688b525c354cd15a13e3546598a39c3046b8e71326384f95d12a32c528618b535c638638c51724686395a39ca7)
(br 112
(k 6 14 0x1c64787194e3546586698625c3344797628c2ec6696a13a2344796d18233c659ae15a2c4648d712623c659be39c176518cb1aa39cc5)
(k 8 23 0x194e3176234d71a231c35cc90e32cc658db1862e45f8cf0791ae30c61cc90cb1b6324a51871965c86192a17232c468c90c92fc6b858986b185f85b9922e4658658b930c26c950b92942946195614a2e4a70a11866b93a15a2ac5385b9b62e4598e3196344679166f830c4d8b31962e4b712e16e6b85f8b91965395f0b929438c6595a234eb1ce0d338c758e72d42dc568cb2ba16e33c568678db1662ac588c337c65b0e39c718ba8df32416e758cf1ce38c990d71a2264678db0cf2b4468cb0db1922fc598cb1ae30cdf1c639d6303246b8b91b65b8ad1963457531a38c7393a6685f8b31d62ac478c11a227c4c8db18e32c28c2b4c938c698b90eb29c7398a1922e45085c8a515221cdf1362fc27cb116a39c2544b89f16a26c738cb3acd50b91ce3ac7189918a2d45f8cb0df0bf31c688b51a632cad0eb1ce35c6789d09d1926f952304dd))))))
(br 118
(br 114
(k 6 13 0x18634435ca515e3345f8679421a230c668c517e2dce1196142334c10c32cc23c6a8c132424cc48cb1862cc354c9146314ab)
(br 102
(k 8 19 0x6f8d11d214a584588951be2b8a70fa1923447095b15b3a46f8448df5843a46f9023986f84a9d2244b30810e928c5a8699662c4488ca1b62bc748b31762c4738c91a24b857c6d96e1a65a89518a1a6528649872c48f1c61ce102579aa2c217e408e31aa4c8264bb1c224c5b8718e136c2ece70db2c428c5d8e93449d0c30578a730cd52da1bc4c820cd516a294e918a39c689420c51d2578d30c51b61b45b9662647185b9a212e2ccbd0d339c294648991a65086989b29cc1)
(k 8 28 0xa933c3f8b32d22d4478dd14a29c4b85a871224224b1095244ad13216214a5a8c519e748cb34c4e8bb06196236c658d709d2fc2c4991d215e2fc6d8cb2d434c32cbd25c2b42b4d713e2dc4d84d8f62245a8910e91024b99209125c4798a17e274578bd18a3246b8912a4df057893156648e31d236c5886f9221be4b8cb354688528bd1d21d236ca1166142538b70a71365a8ab18a38c7385d9a23546e83749716e39cc915f15639c649620db284738d51c61c65b8739a23746792211a2944f86e9923545b8811ce16e718a718a344af19660820c4889934c598bf1d22c46e8548b11d238cbd1b60cf1661fcd312e2fc5a98a35c5b89d05a9a63a46d8e71ba2dc5f8d72bc658d51a22eca30b71462ec468a91aa33c598519ba1ba4c8e30d125c2c45d96a2ac374bf1ae32c2bc2fcb115a33c5a8cb3a41a233c6e899244374ad1d26098e0bd15e3a42dca90af224678cb3045a8a712a28ce1)))
(br 116
(br 110
(k 6 17 0xcd13217e628678b618ab486692225c7089b1862d4458a903788b13a36c5a9662a45e8c31ae6086794618a36c5e8931522e4eb0cf0a918a5f8c90b31165285f9462f4e5)
(br 114
(k 7 18 0x4f8c719e21c3f8910b314a32d590cb1bc32c9b0cd15226caf0832e4758204af0c71c4618d13243ac578bd15a62c239630a51d63c94e13e294304a715217a628c31662c4bf07f1aa22c4d85f99a17e548a71923446594219215a598d11aa38c2bc4999e142528eb0b3334658668c71965f91a15e2a46289b1922e4528564e314a2e44a8d519226d650a924c2948d0628c938c8b09b2cc3aca717632cab)
(br 102
(k 7 17 0x1325f8951ce34c17a4d8bf1326785e95632c598e31a215632c5998a1aa38cb50b31322344184d89524c224bd07d132678558e7314718cb2bc39c3440de2f98a0ea5a966176148598ee264284bf17a3543544d0b31a2418e30b50d33445d94a32c9f)
(br 93
(k 5 12 0x14a15e708951ce38c304c31923545a86a8b319e1fc5f8a9099274648e131c688cb)
(br 90
(k 7 17 0x3ac6a96317a22c2f4c10a734c35c7f0a721c36c648c30fe21cad2ba1a6738698eb31415a24c3e8a722c2c449abe126608304931ce284568a70da3f8608e7234c70d717a34c304b31ce1946a8304d71aa24cc71b64f830ce316235c5389b1c225c5e835cb11c63846289b10e29c599821226a8db1a6578cb)
(br 117
(k 7 18 0x1421a636cbf13e2ac5385385391a274b90c12bc5986798e32c64829caf1a66a8678b912a15e58ca70953544f84d92e2ac608cb1925e84d8d715234cad0bd1822ccd10ad14e344c30af15621c598b10ea2b42bcc918e2f4c5)
(br 81
(k 4 9 0x2bc588c517230c598c908d1623146a8e1152638bd)
(br 75
(k 5 17 0x528438718e729c39cd716622c4d9822bc15a6996212234cd51963245e8638d51ae324699861a6708d1)
(k 8 20 0xa10bf27c498c516630c2fce71562f429c5f84e8b135c294cf0a70c32f4678bf1663146d8e11563f8c957429c1fc4d9ae2fc35cdb0d717e67861829ce717a6b8cf12619e5f8469b62ac708c91cc62ad20d727c4d86b9862ac708b322c33c1bc539ae30c648ab1c2314af0af15a13235456af20c6ca8318fa186ae96b08e24c2b6354408cb166ae8558c32c44c8c91fc30c569160e722c710bf13236c6a8cf19635ca90389aa2a45694e08b13a244e712a2e4c508b0d51aeb682cccf1ce35c314715fc27c598ab186408378b3186ad86b97219e35c568ab29c3546292615e30c498993246591a384c70ad1ae39c6a8c50d516213e35cc117e15e628cb5ec35c6a8cf2241fc739561ce2fc6b8739a733cb914a13e14e498568d5172368891161ae5885c92a36c62ad22d6294628e719e32c910e7344d3)))))))))
(br 114
(br 104
(k 7 20 0x990b728c609ce294264b919a3ac5d8c31ae384588d519215a3846e8eb19e35c3145c9be18637c991aa0f23aca759418e648c319e23c568649be2dc384bb12a166668d51590bb2e4d71363acaf159132384578c91be354354c70c91c25886a8c735c106599ba3ac930d5162564448a70a32dc6f8d71921363746b9761463c89109b2a428ce11d6508cb)
(br 112
(k 7 20 0xdf1b63ac738c30af15b152458a31220b9224518b124c324a111a5f822c668e72ac758b71b628c8f0a32942942bcb9142244618c135c2e43b8bb0bf19a30c608b9176268618b717268c1c8bb18c294294ab11e2e57b0bd1822e4610b959c2e48b0b936c354751d64d8558a51aa2247594e0c328c648d52742bc3ac491522e45088b19a2dc5e8db2b422c5d84c8f62245389d1463acc5)
(br 98
(k 6 16 0x15e5d8dd17211e2e4588cd1ba6d82c4791725586d95216e718c91960cb3245f97a18238c648cb2242045c85c9361445d85f8f6224718ab196244c30ab19238c618cb1b611e2e49b19e518eb)
(k 8 18 0x18236c578bd126182598a3196324374568d518238c758cb2341ba2e4c10fa2cc518db1d632c9b0db0bf1562cc508648db2e4a30b92b43246a8ad2c4374649c632c8b0b91822bc304e31ce3ac488ad0a31366d8d51ae32ca90758b93743ac608e72cc2fcb10dd2f43ace30831423ac739b632cb705095636c738dd0bd35c678cb0dd196648508cb26cdf0cf0b1172234458529466b8dd152172142578bd1522443546089f35c3045e9ba39cdb0b91ce648638b115232460966172374e31d632c990c11763ac598b715a2fc334e719617a39c759b611236c588ab14638cd729c20c6b8a716617a35c5588d3044d89513a146528e719a1665f87395a32c2cc518df19664820c931221e4568df0d72f4738c917e2ac4d9723acc3))))
(br 112
(br 109
(k 5 14 0x19e3445f8c91966f8a302bca528c4d8951be1125b893196146628c933434cbd0df14a34ca9)
(br 104
(k 5 15 0xdf0af2ec5a8931c639c6b89b12a15a698cb18628c628518e319637ccd)
(br 94
(k 6 16 0x2745586f92a2e430cb117617634cad1961722dc7588f13a20c5d85599a30c528cb29c2dce30e337416e6986a8b726c334a717e1266f84e8af1865c8e3196448c5)
(br 84
(k 6 12 0x1d63742fcdf1920b72bcbb1ce35c6a86e8b71ce2ec5f8df1ae5a85c8bf12a294498b719237433cd51ae608cb)
(k 8 20 0x698931aa35c508ad1961aa2acc31ce19a34c6084a8d35946b8af0df39c2546b9265886b8a11262bd6f0d515aad8a50df19634c6493a1a63ac668d515e37c6d0659be3ac810bf1ae2d4738c314e1726f8cd19616a334c91ba5d82b44c9761825b89113a29c5185b99a2542ecb51860771025b856986324eb1ce32cc50b719a3145c8c10cb10634cad0ad2ec284578ad11e368d70578c118a668812b20ee314359061365d8d70cd2fc112419730e656aca15634c5d9621ba3141b4b90bb20c278368cd18c2bc7714211216418cd30891dcad0c558c1825d8f20d32dc5d9621826b8508b717239cbf5bc2e66683b9d63042e493093224334b49322c49506097635c4384910634c2e4df19a4599e1622e4618c513a354758ad09d0b72c4578cf1722b4c10d315a4586285b9a6438374509a6518608ad2ece3)))))
(br 110
(k 8 21 0x568d11862cc4c89d1b6738b912e314718658b715a698568d115638c658cf0830c926c6b96e13e5285c98a1c6284569666f839cc917232c4a89319e34c2dce31aa5186985b8c338c5f86498a172678cb0d336c33c910a31226395e16e2cc498ad1be344648db19e2fc738d718e548638c51ce34c6784a8ad38c5f8719aa32c1c66794636cb50e7112314689822f42fc4389f0da2a4244d512a294294619a213a2dc529662f43346084d97e31cdb0d51862cc468cd31430c304d50419a61bcdf8a90a6314bd0bd5f42f85e9663345b8cb24ceb)
(br 106
(k 8 21 0x1a62cc34cb5192274548cf186106244598c91362ac538d319e6089f1622fc658608c32c62346487d1362ac5a8a517e32c67976334638d70388810bf11a5d95e1522e4ab0ab34c2bc2bcab2c46d86b9a20af2ecc909926c3f8911121c63445c8c91ae172264c30c91b65886793616236c4e89f17662aca1562c4698b319e314204c30c52ec6897a14a30c5a89b1762cc548a70fa34c6d8c917e10e35c489a24985c85c98636c36c638c32cc27ce31a2509be1622a44a8a50b115229c254b90b93142a47b1225d88109d36c688c919615e2744b8bf176254648872cc2ac36ca715233c659a619e37c5d8c519232c9b39c2c46486287f1261245e96616241869922192314608bd1522d4324b308330cd1043b262c40cc670be20ca719635c2cc6199a16634c578df1a23146b8cb254304468a913637c5a8a11ae31c618cb27ceb)
(br 104
(k 8 22 0x16e5a8c110e2b4638c90873145e9c62ec31ccf1861c634cd705a9c63048d13233416e4089d1120c72dc1b4ad16a2ec54891324538cf09915e33cb911e0d72dc679c619219a34ca1176588648d71161165c8cd1a624cbd37c37c304af0c136c61828cc914e37cc50a13341466d89b14e3041acd31c613e5985998a21c4c8cd1be5e85e8991b614e518b914a2a42f47533ceb0d714e2446496116626cb186498e264758cd10e1e43e82648d0b326c26ca506b324478a728c29ca906993e35c29cb70d7294c10c72c416629c5288d28c6093a738cb)
(br 117
(br 102
(k 7 17 0x18224c5888d0b7314304db1c62f4338678b718624cbd8c516636c2cc6d89518ab48e317a32d870b717a2c4618db1c616638cc50e32357504f96e0db2cc5c8bf1ae39c9b18a1626184d99e2f44c8e3196b18678bf1ae28c478c31960ee6286296638ca709b13e36c468c516230c718619661c64c84d97a32c9d)
(k 8 20 0x17e6f8c718634c6d8e70df2846b89b16e32c2f4618db1965682c4df18635c6d8cb2d418e37cbd19635c5095215e132538bf09f1626985f8539a65b8ab1362cc498bd18638c6583985b8a91a627cbf15626c538931c632ccf3043046f86998631c6584a8b514a164638a719e6b85385299e2bc588e718e2b45e9b65c82b46387511e30cdf0c71865889b11a29c558d31c61c65b8588e30b226c4788d0ea5644199e62829cbd14a2cc2945e99e17a718b717235c5a8e717e30c659461a61ac548e71962f437c638af17e35c5c9b628c598548cb14634c5a96218e35ce30e31be35c598cb24c28c718df314264698c52acc9))
(br 115
(k 8 20 0x2b4d30d32dc2ccdf1ae32c4f8699b61be5d86d98e0db37c638d32942cc4b8ab15e27c548e31ae36c678c72c42dc6d8cb22c2dc618b315216e578db2c232c4c85a8a934c31c56962648152488db1366994e09538c578719922dc448a709534c5f8d70e31ae5885293e1c63245891612a5d8cb0b11965598215a36c2cc5885898622c4d8a10b12e44f84c9766f8639c632c38c6598215a468a71926282245798e32c34ce314e2e429cdb13a2eca30cf1761364a8c31962b632cb119238ccd)
(k 8 24 0x15a11a1765b97a152518a12c22646598e25433c6b9a612e33c568c317232c478b717631cc50b91a60c930c508b91b65a8a715a1922b45c8db18629cc70b715e2f4950a115a2f49d0d331436c5699e609c63342bc63861830cb91322d4449622a42ac5889138c30c930b734c2b44895b1562242ac3f9a629cd70bf1a65986b9765e86999e26c658db022cbd34c588b70b136c658418b316a25c5f8d30b92c4478cb30cc50d30ab1222c4699c633c6594a13636c4889f15a2d4598a711a31c558a51ae32ca104e8c31621863689f16a628ad0bb224b087b0b11b62ecbb88f2fc284c70bb126528618c735c65862857ab634c448bd18e32cb93240790de25cb396627c26cb711a6d8ab18632c7185f8c31ae32c6286d99e38cd3334df))))))))))),
(br 117
(br 115
(k 8 20 0x6f8d711e36c638bf19633c6885f8c506715e638d119e13e658d30bd324314c306498a2a45f85d99e13634c548b517e4f8d15f427cd709f28c3545e8a319627c5f966198338d119635cb38d516209b28cbd192304324ad0c1162224a91242fc608ad17a354658d719218e5884d8b51a234c9f0bd33c3545e9761ae33c5f8cb264598be0a337c608d719617a6a85499219235c5e98a344750d31862cc31c6289d19e35c830831822f56d08318e3156b0cf1c4528db28429c24cc51a233c6199a09b2b4538db19e3046b8df1733542a456893274618568b132c598549a63348b)
(br 107
(k 7 19 0x4f84f96229c66aae16e678bb18a0b7304db1da10a638b311613a1f4428a51d22b45885298e1c6668ed0cd2cc2dc589761626a8db19e4984a8c918223c2c4ad1be3b4cb08b18e2c44c8df16e2742dcdb1c63b4a109d19a33c3e8e919257c448a319627c598bb0bb254d9)
(br 109
(k 6 19 0x1572fc5285299e26c598574bf19e594ac89b12a264598a715e748c70c117e344639ba17e6c8608b7334768598ab0a71ba284a31362fc6397a1be3a4c9)
(br 101
(k 7 21 0x5b8e913e30cd90d92fc274bb16224c2c4b31c629c324df04f9b22c4cf18e1623542c4538b327c638d937476825d6333218e4584faea1626e8489aa1326784f94e0bf33c9d2f42746f8ad1da608678c308b2fc6a8dd0ee594538b3112364648e916e116638ad1da5a86f867916564b98690b329c4484e88b384718708a115a4c86e84999e5a86a99218e2ec598c91c65b86e8d53642d4639d23b495)
(br 100
(k 6 14 0x3542ccb70c53844b8ed18e15e3b49f0ad0fa2a45b96111e27c5f8d51da6f8638b717e3b4e304596a354628b713a2ece90c515e3b4d3)
(br 103
(k 6 18 0x17314a20cbf14659c5d85489b13229cab8529a2748749621822c4951c63843a4df0bf14e2844985b9c238ccd0b736437c608a72f42fc1ecb718e5a8ed)
(k 8 22 0x5389f1322c457c6285a9263445088b11e6a85e8608c52c44f8d114a6e86886a97a6c8354bd3842b4608c519a15a7084e8b31a22d4608c511e6a95618a718ed04a8a72f420cd51d225c3149b13e6f86f8d10dd3a42b4d916238c708ed2fc1426c84f9be3447184f85d1c66684b98a1aa37c93027cd51d2428e10cd24c6c8bf1c6538ed30c2cc1667098a30474837ca70bd3144e85897e2ca5989f37429c3a45998a30c4c9aa15a166618e31122ac5289f12a1be5f9a23647695e0931865689d12a29c598b19b218a718df1da374608274d91be10a708dd1da5f86e9d21ba3a46286e8e924c4b84992a3b4cd2dc3141fc3c8d118a14e4e9aa2940ee6a95a09d29ccd0cd1aa24cb71ba2fc3145b86a9a23746c8b31c65786a8af1ba15e628bf37cbb0df05e95a718b716a132374d10dd16e578ed1621da618e11d26383146886292a5783f8da0c5354598d125c6385296e1a25f88f0b31a231cdd13e3b4d3)))))))
(br 115
(br 99
(k 7 18 0x16a498a90c622c648c31a66088d17626c59871850952234448ed0ed3742f4648bb26c6887194a192598e128c2c45a8891ca16a274d114634c5984e9ba38c5f45a8911ba608588a31c6468e132c1865888d1c233427c204af13a2a45889331415e4699204b2c4648932d4e90a90e9234768bd0c11562ccb107691a7196b0a1156528388a32d62a46786b3242c45a8b332c3b4dd0e326cad0b11d2384df)
(br 111
(k 6 15 0x2e46685c98632c4e8b517e172172408e93143a4a708b2ec33c619ca36c2342745597e28c6d8d519a548658cf16a3345c8a11b63a46993e0ab1422c4c3176384bd)
(k 8 25 0xa9172518d50993a47184e8bd2ec29c4f8b11da3447195e6688b03c89329c4b8b915a2bc2a4bb099374146539923a42acc50c930c2f42f4539863a4d70c314e2e44788b1222b4518c538c2944f8ad12629c6489d1ae1161da3f8912c42b4b51761ae22c5d98a30ccb30433413e17ca72b611e548b515628c4b98213e264cb09f2244985197f13232c295711ae2344f9c6196688718659a25c8cf0a7172344368ed1963546b9661d23b4718b30f6344af09b116334718cf166234bb0cf1da334c334c0a32e4648c334c6a8c517a274528bb36c12656822cad156708db0c312e5989f17626c2845c85099230c3e84e9c233c2ccd128c14e558bb1862d4529821222cc6d8628b514a6495b09120429c528b518a4486095a15a4e89b1a2659ca18a2ecb7860916116ae85d9221b65789d1522d45e89b16630cbf)))
(br 113
(br 105
(k 7 23 0x156528b7176364638e11621965c8588990ea28cd70244b92b235c479672144689b1262646e9be3942dcd50d51ca2bca90b7172648234b71be6084285887d32c25c7f2ba24c468dd1ca2fcc50519ba2fc294c71922a47294216e3146b88511e2bc354df0b33744f8e52540f2658b3122324608dd3b411a608dd1be354cf)
(br 111
(k 7 19 0x35c2acbd0b72ec4f8af1aa57c588cb0d51ae5085b92e12a28c32ca711a55c418d9126264568d516e6e85588d1ba25c508bb2e4374cf0a131c254af967132284768e918312a2e45097a13e2844b8ab2be6a9860ad2445889917629caf8558588ab22c658af2e4264d91d25f830ca11b232c9b)
(k 8 20 0x5f95a5c84d8b91765e8c31ae19e7484588d17a35cc9064916528529a21422fc26d753147098e1e432c5792e29c2846d8cf0af3546285d90615eac8930cb18e15e508bb14e5c8578cb122142638b917615e6a8b11d233c970c712e28c748bb26c1f45e88f12a33c6398614e3b45e8a32ae14e5686798e2946a99218e29424c3b98a29c5b97e608ab0c906b95a3745591a1ae25c558b31ba2e4648c11f414a2ac2f4af1ba3247d10219245abe09f284558b91ba4d8648b92a42e45584b9922b4478b11ba628468b918a1e44d8b11ba5b8508af1363746b94e10a10a24c64aba2f4418ab13e2bcc3394152558559ca354394c914214a6384f8a518e5e8e104c97a16e5289513e284519ae17a264648d72fc29c2fcbd1a2204508c9374d9)))
(br 111
(br 103
(k 6 17 0x569c215f29c8d19a16e4d8c711e1b24c8569921ba384bb16a15a3744a8d10a320c204708db29caf09b14e34c6d8dd1d2498749861ba384d50d11922e4cb0ad0bb1a2578b519a324bd)
(br 110
(k 5 12 0x2dc538ab0ab364468539721b21647299219234c6c9323a40fa324519962645c8ab1d2334b10b724c34cd5)
(br 106
(k 6 15 0x498bf11230c264db0a727c27c4a8db156768458449562ec4c8a911a29cd10649da5743f8891ca27c5a8a71a236c6c9421762bc5f8970892ac6996211657c5f85f9362c4698af1a236cc5)
(br 99
(k 7 19 0x8b17e3b46b8d908b1362344f89716a1b4c9045942ba88311e1a2364618db17e2ec364ab15435c5f8b91762ac458b118a18a3a4559423384d8ab16a4986d8b1116658648bb18a3646597a1723244d8db18a3a46893a0ea314568bd38667cb781f19a0f43685c89b2742f474992518e1)
(br 92
(k 7 14 0x1da1da558b108b1563b4bf0a13242bcbb1a60d12f46496e3a4574254b115239455c509921925d8d930c2f4618b72b615e588329921924f8bb1a63a4c50bd0bd254628d913e3442d4ab0b53245d8b132c364518d11ca3242fcb708d1925d85b96232ce10e117a1dc384d91a617a254cb1ca23c2dcc516a32489)
(br 85
(k 7 23 0x1962ea688cd1b61b2768429c212632c6d96a3a432ce50cd2dc2445f8ed1622a42fcdb0bf162668659ae30d6f0a11b61ae2fcad8bd1961cc3a967106689b31620e628c28cb11b63856305e9a2348c30cb1da384d90bf14235ca91d2be8748d134c142658ed1b23841e46c9a22ec344a31a617e548e95843846b8e91b632c698d125c16e35cd11422b42dcd91621365a8db1ca3a489)
(k 8 22 0xd116e1b25e8409ae0e63144d9921960e6689c21526d8e92244f83b4db0bd15e2dc768b113627c518d31b6628d715a1b65f8d10bd1a23245f99615a2dc548d13842f4618cb1a636c394769922c4628d15a47492e11a59c708ed1ca1622ecd10c33346c85097a1622ec548be1c25a85498a11a314508d319a1925f8649ae1425e8c35bc32c688db1923846c8d72247491e0a11963b4c30b71462b4d70bf2c435c768c305f1866283695a15a2dc6297e6484d9a206d324db0ad1962f4e10d90bf36c688bd0af3844f9121b624c578d918635c2c46c97a18a2f4cb1c2344971d234c9d)))))))
(br 109
(k 8 25 0x629d23442e4cf1923746a9a62a45289d0508b90a318a5585092e11e699da2cc648bd1ae354448bf12a24c6e8528ed18a374448951ae324599d21da5b8c33043a4d907096e3142a4608b911e34c598c30b726c284d504695e4f8933b4558cf1ba6684e8c11ae314af8bd19a2944d8c31ba384c705f93a33c6895f1ae2f4668c5186234418dd2ec22c2f4c51c22dc54832c651aebb83b8cb1c21ec691731c22c26b8cb1661c23bb120812dc5e8e114616e5c8b30bd2a4529360c12a48907f1362dcd50d7156374598a51765386a8a91824f85e8cb1523146c86e8d714a2dcc10bd2245d8e123411a2f4a31662446684695227c578a730ce5)
(br 107
(k 8 24 0x3b4688b70fe32c4b89d1aa3244c8668b319622c5289f19e30c4c8d5192284a3112374ab8bb1b214614a5d9c23042ac598e10e10c31c25c9461264885689313620cd10a53645e862cc314625c468570de26c419820a3304a10569863848b0bb1c2304d50c11562b46c9967286288913e23c688c91b255c6e876996162708b912a3045b8e534c5f8284c10c119c31c4689b14e428429461e44b89d16e0932547688d34c4c8688c918e2b44c8b313a294518cb16e368678a71263446991608d30c598a517224c4c8b7364e9)
(br 105
(k 8 21 0x628ab1ba0c51ba33d653045085884d9565842946293e658953b45d8768d9324618d116e3543342fc619aa2d423c6596e27c3545b92a19e6e86a91a7085784185a95e3843f98e29cad8469722046686588d23c5f82d48f132284408c10a1234559da11e24c5d88b112364d50c117e4b82d48f0c71b24497d17e25c5c8ab2dc23c5a88d1da27c4c87b0a92fc2ed611460d1284cd0cd2ac364d50cb17e6294a15e2c46a8c11722ac354bb1363842eca70ed2946885a84795e1fc668b92dc2bc9725429c5f8ed1aa2c429c4994a16e29c408850cd2947694214e5799e748e5)
(br 103
(k 8 18 0xcb1a21a2528a111e1425882dcd126c6686599216e324dd39426c688dd3545f8a702a4851065c84297e1326685c8a90c12fc2e4791ba28c9309b3241367284c99a2e4334c71822fc214a5284284a706917e2144d92e1526185085d96622c608b996225c5ec8314e578728a532ce907b0b50c116e458c91ba6c8e50a11d212e649360d922c7296630c5646e8b531c374a33b4077334af2ea5ec2bca90ce15e5d8790c3274b188b1922344789f0c91662ecb18790bb22c2a49d0cb2e42ec99364e1)
(br 101
(k 8 24 0xed2b21325a9722b427ca117e2ac5289b31c518bb12230c5e8a71923546e8e104e9d213e12a2d4a51322442acb316e7687695a0ce638d50b915a7085b94e30c2ac5c89f1aa2244888f1865f8dd1926c85589318a27c588bd186324c105a8ad2dc598c51da142578891b20fa6086a9a20c52ace90e916614e448d50d52b4608a31a21aa5794a15a1665a8c512e12a558d90972742d4e91a26185a89b1865e84e88f0693143a4558c529c618578c511e2545095f234284bd324e5)
(br 99
(k 7 18 0xb10d12dc5e8c30b9324e51b22fc30c2cc8d16e2e46c85b99a1122346191e1925882e4b313a3348b1521425f85798a2d21925796a748a506c96e28c608ad12e2e428c5c89337424cd10d92ac2e4e50ab2c45f86686b16222c559d219a344c316a768e1)
(br 118
(k 8 19 0x1723a4608e504099a2546e89f18a244728931826a850992364354728bd1c23446c9561ba1924b8e50e112e2f45c8649563a44f9b23546286086a8a53a4255b10be244284d91523144999a5982bc548b51d2324408d13542e4e530c24c5085093a2a4458af1322c4618c51c23246e8ad0a1192344d50b68a12b4d91565f82cc26ce908f3845899a3246886a9862ac568708c30ab3144e8a11aa344e50b30a73044789d0d125c58ca532a1dc136b19561a226ccd093132274218a91a229c3b97e156728a3364b7)
(k 8 22 0x558bb122294344cd0589a230455972364314c90d92f42e4b305997216e628c90a7304568bd30ce50499ca2e4314bd156364156538c5334688688d90e5314af0d12cc2dcc90568cd2242b4ab0cd1cac597d0be0d915623c9d28c5c856966166334b708d18a2bc4e8bd25c2546c9aa264c30d51ca4f9c20cd224688c51622ec5989313e5f814e2c46296717a608d11161ca6696e1ca5a8c9122274518af12a27c6c8e13742dc2bcc50b139413a668b5364648428409b24d8629821b25385792e0c5192728d917e6184e8b114a374578d51c228c6893e09b1a23545599a2dc2d4608d119a2dce50af25c4c8b78a50a1334ad9671aa25c4c84a95a6c9660af2d45f8970cd2dc6e85f8af304648d514e166334d9162344548598cd15e354649ca19a374a324c3845f8c11b21b230c669aa3942d4c91ba1923346196e16e13a708c91ba364af2ece9)))))))))))),
(br 118
(br 102
(k 8 23 0x11e2e4344738c111a2dc548b110a518518e6182418284c15645285384896e6c8638a916239c5b92612a284738df17e35c6c89d3245c42a49b1422fc6a85b94a1422a4c287512a3246088f5842bcc73a43044f84a8af3a43a4529421d22957d0c13142bcb90a12a42bcc70b924cb306093e24c628a516a2bc314b31626984789b0b72f4498951ae182508b484b93635c509662e4db03d88f284c597b1a613a3244aac21aab18a91b631c4d88516e2445185b96261823ce912a2fc508d118a24c538db186708e3)
(br 114
(k 7 22 0x1822cc6c8b51962ac68828cd71062a4598e118233c6c86b9961c21c23997e1b22e4b5091196618d10e119235c5a8cb15615a32cc30cb1a257866c9865891172196618b31823857d0931963845992e1a21a25c8c119238432cc317c324658d91c21966886a8cb24c1565c946196528cf186b38608cb0cf24c4f85f9462a42e4d91c214e6886594a30c7505590624c5f8c119e2c4548d11b2384a1)
(br 108
(k 8 22 0x1ba234698a51561265c8b50569a6156608529961a232c498ab2fc0ccb50ad1962acb964c7389b192092708910b50d11965f86597219e648ab1c218e528e70cb0b51ac6f8c70ad34c37cbd0c73a46486099e1be3a4b58bf2ac3246e93218e32c8f1c225473b7e16a1a25f8a51561962acb919238473b262f82445c95628c6085f95a384698e70c116a2ac990951d22b4a506faea548c91d43a42444a8bf2ac5e8dd0ab2946f8d30ae9965683d8ab33c34c5f9321aa2b4931c232473ace15634c738df284244142488c909e192c69362b4748a31692fc5489f14a39cb7)
(k 8 25 0xab344a315a20c498569ce2c4598a918637432cb90ad17e28c689c617215e5a4d11ba4c8619d2384c70f2314648a1029c4f8af18e5588d344438639aa2c4628ad0e715a2bcdd19e12e354c907310633ce106e8e126c628a71462ac688c73a410a748c50c9354b309136c156738b11722d4568911b62f4688a115e26ccb3041365a8af1222cc548629d216a6587494216a638b098613227cbd1ba1b63a45189f0e926c244e71ba23417473942608658e916327c4a94a097174c88d714632cb18619222945849904f0a92cc33c9728428c234e70a32d453b021427484884b94223cc08c71e4204952b404528c57ccb1d2558558cb17c3145a8a730417cc714218e528489c6589a618a32c568a11c62a46a8db1d215a36c7496a1b63a49b0d50a13145e8b718e1965f9621221965f89915e2b44f8d517a314599721ae27c5b8e9324df))))
(br 116
(br 100
(k 7 23 0x39c568d512a2343385093a15a578db0ab29cc70c72ec4d87d09518e22c2bcb30a72d44e8db176374c114a15e2ec4e8db3ac2d45797a1362ec39c5e96e1c4528a309b2cc6388d16a38c5699a3441665798a18623430c7d0cb63430a638ab2b21ec348b12bc2bccf1ba274244c508d334234628ab23c32c478af2d438cbd394304e1)
(br 112
(k 5 16 0x3749d13e2ac549591b62c44a88314219a6984e8e313e2c4488d32bc5986284f9ce2544b8dd3042bca7)
(br 110
(k 6 15 0x608bd0bd35c518af16a17a3045787712a2c42c48b13e6185799e1d61866c99617e668668e516a3ac6598a1b635c6793a152334b7)
(br 109
(k 5 10 0x1b22ec35cc118e1622344d87716e29c6c9d61521ae458cf244354d3)
(br 91
(k 6 20 0x23c5389b13257c3e8bb18632c698a508d34423cd90571b234c9d07388d132638a91a2364b50d91a26284d8639320d13645d9710d623ca516666826ccd1a22ac628e7196284bd0bb38c3acbf)
(br 82
(k 6 15 0xcd1ca2ac5d8c318a16a284b299619a394bd1ce0aa2c4728b30f23344e8bb12a2f4cf1c616a3acd70a913a264758cd18a3326886697628cbf05d9ca354598e70cb38c2d4d11ae3ac6786a8eb2fca7)
(br 83
(k 6 13 0x9539c6884a99e142468bf0ab31c3447388d132284579ae1ae39cd90e71b238c6b89119e2fcad0bf0d330c508e73545ac658cf1aa23c738d12f42ec658d315a554b5)
(br 101
(k 6 16 0x728a912e11a638991a20d20af2648d2d41a66296218e2cc588d127c2d45495b18626c4c8811222ac6887d0a934ce70b335c5f8bd)
(br 74
(k 6 11 0x2ac3446797a17a3585686199e2f4b10af0cf2f4aa8a32343342d4bb1a6364688c526c2d4608c519a598738cf1a630cd50d538c364698d519e344d7)
(br 65
(k 8 18 0x2b42cc9d0eb3146987395215230c6994219a4c8d906128c3446687f2be1325f8d51521626288b0bf30c5a86c9aec78314e518e7181d4c11aa1ce588e519a1a613a668e51aa4087295a0c738c598913142cc618c51ce35c9916abe8578b31ce3042c4b50b531c2c4c519a19a344bf1c6b58588d50c3394738d71521ca5986a8af13639c344d30d335c390b318639c31cd33142acd90af18e718698739361862c4d51a21866285797e19a598699ae09d2b44b8d91564c9021ce30c3149b0ad38c08a7297e1b26b8cf04095a2cc990cd2d46f0569863046b8b317e2ac21ce50c12bc2b46b8d525c2b45999a3645d56427c608cd0cd33c628e71862fcbd)
(br 56
(br 173
(k 7 12 0x2c4e717a17a2ec578bf1ae2cc558758d70c317a2ecbf0c139c55896b587389d1aa2645e8c515619a5fab21362ec628ab17e35c718d10d12cc6f06793a354718bf1ae2cc34cb10bd17e2ccd10d11b2354729321823345f8eb31481)
(br 182
(k 7 14 0x1762bc738bd0c117e13e628d51a21ce354558e519e4e8cd0af26435ca90c517e35cbd5ac39c6b83917a17a5a8bf5643045a8b30e32bc548ab8af2fc364728c117e5e8344d71c6334334728c12f42a4678bd1ca3445f9aa15e17a4f8bf2342bc5e8ab12e35c728d12656b0c51aa2f4668c116a17e5487192e1566b8669a219a34c758bb1a24cb1e378668bd0af31426cd509f3442bc4d8971d6354558d32742bc6386a9d634c6b8ab26481)
(k 8 17 0x478d71a233c39cbb1c62cc5f8668d11c635c678579a6365590bb1592f42bcb30d72ac5482ac4e97a21c6388d0c11b2394af1aa2fc35c6a8e32a459ad61a615e548971ca588ba16a31c4f8451662fc5784c97633c35ca90e718a35cbd1c63784d8bd18227c628548c51a64e86c8d117a2ac990af1ce3546c8cd234810578a91bc5585498616a2fcd506f06f2acbd16219a3646a8b10b317e6886b952156629021ce5545f8c31322445585e8d935c2f4729621662acd50b31aa2ac2f4688d91a63349d0bd26427491152378364689ae314668e31aa1ae2bc870d91aa4786695539433457ce51d62ec6897e1aa48896b584e86b952354689551862c4698910cd26430cb556591)))
(br 47
(k 8 19 0x758589a23544b8af13a10a628cd0d5162638e50cd2f45d85a86c93a22c63825962162678d10af2f42f4bb5ac2bc638bb38c344478bf1ae142678bb0cd2f4718de1421425f85e8e51b25785e8e51c65685e95612e1aa698d12c4810bf0e52c4568d31421a66b8569321b2558b50cd2f5590478b11ae2fc718bd05e9422b4c31742f4589a20ba3449b0af13e6285885f9a215628c7f0fa15ed8872af25ac3445f8af15638c4b17a1a24d85e8d1184354d30ab3155905d8e726c6a8bf1ae38c6f08f19a26c628739c61866a8688c31765f8678e72f43645e92e17a6b9020e712e5e8c71c635c5585d97e4cab60bb1562645f8970ee408568ab17e6a8408cf35c63ce30559b2394578cd2f45189105d97a3946a8698e52b42bc5e98a2e25a8a30c72842fcc10bb3442f4ab09f2457d0cd1ae344638c517e18e2acd50cd2f471ad61ae2fc738c309d354678669321b25e8b55656d)
(k 8 16 0x11e2fc688679ae1522b4688bf13e6a8678d12cc16a639c60fe2ec718cf1a24c8678d71c623c508d919a354264bd0bd1aa549022442d46a8bf0b3344344d71c62f57d0d51ae344344b30d12fc31ce319a1ae2f4738cd1c6354810bd1aa264558b317e35c7184f9a237871922b58668c117a2a4598d10d12fc5a866932ac82c56b09935c7182e8c32fc598b58ab3442ac394d10fa17e258729861b24cab21aa2fc6b8ab1a22cc2fc6b93238c6f0ab11a1aa478479a63447589917a13a394334af17a5f8688d335c1fc46966408334bf09b3544786697a26430c6785f9d619a738bb18e2ad6b16b19e334b30e538c1362cce715e38c26c688e72845f8698e5152618d909b10e31c7286993e23c2bcbf1563645d56426c2bcbd1762ac59c678e72cc1a6359322fc31ce31bc30c518d91d639c30cd30e52ac2846993e162578668d31864787297615e39cb30d538c810ed5b)))))))))))))
(br 114
(br 106
(k 6 15 0x24c4f8a916a304538c70c7324688d90d933c324e30b907f3846b8db1be172548b50b915a7185399233cab0b50b52944b8c90539565f85a9ae658eb)
(br 104
(k 6 15 0x2cc468a11723742cc9f0af19e0a65d89312a2e26385797d1762cc9f3246b85194e1261f44389932c2e44c8bb38439c638cb294668eb)
(br 111
(k 6 16 0x284284ab1ce264568719663844f8b10b336c6e8cf04e942374c90dd2e4176648b11726285882ace119228cb918a234bf)
(br 78
(k 7 17 0x598e30b330c2ac4b8b51d6658dd0cb1b627ce719e1b625c6b8b919a10636c659ce3ac990a719635c7197e13217e658dd13e38c758cd29430c314cb2c219629c3e86f0e4478659323ac29c4796a146239920c51ae618991ba33c738ab1662a46d8e31d63348d0c31d6324558b3176708508c311e27c738b91c6264bd)
(br 76
(k 7 22 0x36c4782eca11b6214519ae18636cb30db30428cb10c32bc6c8619921b6638cd0a517a3246d8cd2e42cc6d8cb1822ece70c11922e4578e716a24cdd05d95a36c6e8c133c30c5e8cb11e31c668dd162628eb0bb19a2e46085393e36c759c218e2e46e8cb1863ace3)
(k 8 19 0xeb1ce38c5e8bb08d1ce638539ba2d46c86c8a933c2cc548b918e35c678eb30c3846c8c31c66295a1722fc638cf0cf1b63645c8c95742542c4b919e294710af17e33cc50e71b63ac8d0b918a548678509ae38c638a718a3e8648b90c9314538ad1b635c75986518378bd1922cc588ab1d60c917aaf8fe1c4374678d72a42a42ac5991a35c5f8c224435c738db1d65a8598b90b33245e9861622ac568a91d639c2b4d709711e5c9c21ba35c738cd1862cc7594e162384758a3314c108d14e24c488c11522d435c5f97a31429c29cab16a24cc90c92546d85483495a5b435c598c5234234a717a14e52821cbd15a4885e97e12a2b4ab30c244458951922d41748f14a3140dc569520ea17c8d39ccb))))))
(br 112
(br 102
(k 6 15 0x6f8d30a9142678bb0d516e618af0d30812ec5b8b111e3646d8c32b433c5b9ba38c2b4354b71522bc5888f1d62ec6c8bd1c6538ad8990bb126538a115e2a45e8e32fc1265b89b09b58c618d91c6628d1)
(k 8 24 0x2a4dd1621961b65b97a29c6189519e0a113e2a45987133c4589517a374ad0bb17a468589ae26c19e498c315a2ccb29571962345e899354d313a32433c5d8a911e26c2accb1ae2fc33cc91aa15a5e8950cf1962f46488115e6885f8c91966d85d8b715e12a4597215636c578ad1665086d86b9763445f8d50bb2b42b4950a91661e4b9192ae8578d513e2cc6d8a512234c344bb08b15e34c5997a0ae5b9621a62e46484897a196578d7274df0598bb1926f8d30a51be678679861966e8558b716230cd53ac3ac2bc33c912ae38cb713a1d630cd517e0ad3acbb196264c50950d51ce3746f8d72c44b8810df17e2bcb30d71be374bb08509524c5c8d715e2b4cf05b976374658df1ce5e8214d717a37c6e8cb09f39c9d03496e2c4204af13e13e2bc4a8b124c24c5d97e2b413e5d8eb2ccc53042ec4f8568cb3142e4d70b937c618a10cf15a558e705699e35ca70cf1725484f8d317236c6f8e32f4d9))
(br 110
(k 8 18 0x6c9721be698a115226c5e8c30b939c34c5b8b915a3645e8c51861465f9c61423647386f8d31162fc5b8c318a718bd32c2f4699b609139c7184e89b1b26f86f8e3334c90b909f1e431c8719a294488db12a29c658bd1672b22445389b12a36cb50b71be648bf34438c2c6458d11322545c8519c66f86f9522f4b10e71861ce588a31a623c6b8bf1aa36c5e8c911a26c628df30427cbc8cb1362fc4686c89f30c27c639552dc2b4db0a72942ce528db19a3e813a6593e2a46a86c97e344294db1ac17e638d91b64c822cc713232ca10b719a62826c4c9962346f852986196408db0b5284628a92c4eb)
(br 108
(k 8 22 0x9119213a25c5e9362343245eaaa23c50826cb529c628c70a335c0b72da5688b14e25d552be0ce6384b93a31428cd716a5f9c627c5c8528790e32b431cab0ab2fc548488832f43245f8a91ae32c35c6598a1c65e84d956ba8638b714a32c6288f13e1c6354a11ae0a52acbd58c3545f8cb1465c8678b719235c66807ccb17226c5b8cd29450852956458688ab1921925b8c51ae17e2dc4697a33c33cb9274df0d719e2fc429570d732438c5698919a1165f8c30bf36c334a719e27c2d4a11362e4b704e96e2b46b9961c62b43d95f12a294668aa99235c688db19e4c85b84595a30c4a8931362844c9aa75857c6a8b538c2456f11e35c468bd19e27c568db34c608e7)
(br 106
(k 8 23 0x18a2e432ca917a2b4d31862fc5a95b132274508b119235c668d118e1a624c31cdb19238c548498db18a2fc6b96617e3147189526c334aa89533c24c22cb11a638c5484a97233cab0b916636c9f37c6085586d8b319e2f4234a915a698658c122c26c598c113e4285c8d31b624cdf0a7334e704f96613e588598a95bc6f8548b72be294488952ba1f44c8d71563246195a2343f8508cb1622446489b166638488d718e2ac648c31662a44a98a10e2ccd104f966196568c51ae196648b514a2444c8d12742dccd0cd1621822c46692a2ea5589929ceb)
(br 104
(k 8 24 0x15e5b8870fe574b50b731c3e89d1962f44f8bf18a2645d8cd15233c6b8628bf17617a678b513e36c33cb70b731c19a4d85791e3246996216a28c588872aa26c698a113235ce30cf2a4324588e319e17a5b88f0cd31c5a97212a1622f41887e1cc2fcd72ce1d438cb38af2d4254589671ae2dc5aad212a35c22cbf5dc2d458abe0cb20c9d0d3136ae85b8b51fc11c6b93213a6385a8c71222647d2acdf18211e2d43c8910fa2a42d4cb1460ea27c5889116e3245198e07932c4a8a31ae1f4c119e04a8db34cb72f434c5191a16e668578254b734c3c8a9196196609721ae28c66932152334698c117a4e9ce06495e27c6d8e31562fcdf04595e3146f8a717e254668338932d4a315214e33c5f8b31b66085f8cf294eb)
(br 117
(k 8 20 0xfe6592a09532c5f8c737c4686f95a0992ec4d9ae1ae698c30b30cb26c498a713230c31cad1ae7385299e1861c622ccf1ae39c5684598e36c2c4639965a8618cb19e4e839c4f8c71be2dccb1b62b46b89d2a435c4a82c4d727c598ad11a2d45f84f9b62ac5b85a98616235c578a110229c4999e37cc10cf0db294588359961a62c45795a19e5a8579c61966f85889914e5943b89d19e38c6d9ae08e2c4c70a719e35c638db1f4b90db0db3045b8ad1860db2cc6793e17633ce70db0cf27cb90e714e4a8e333429438c498690ea214578a12dc38cab0e330c698718a314a6785584089b22c718cf18239cd70af126126608950de2e46f96262839c8b13e2fc5c8d70e716e5989915611a3046f8bf36c1965b93a16a2fc6b9c619638c6d97615e0a324c579be234738b3314c9)
(br 115
(k 8 22 0x2cca308f2dc528c30bb2a46584a8cb37c638638a119e14e698df2b437c831ae1962ec2e85d9a60492d4df1ae36c679221b629c548cb1c633c5d8ea1c633c638a11b64589f0af17636c5c8ad1c633c6b9621962a4ae87f1661622a4ad1762bc4c8588a5136264509be30c5c98a08b2dc488b52c65ac3887918e1422c4718db156568a90ab1062cc588b91526f8a72f42ec5089b0b928c2f4c318e15a588e333438c568b706688f2dc468af0c311a5685696a36cc719616a28c9932412a658254648b159ca71ae2ac478a10d70a71ae698c90519925b93e2d46f87d08f0ea2ac32c409a62846f8d72a435c27cd316e29c558df1925e8588c31922dc5a8931be28c558cd22c152588ab14623c3e8a11222bc6489331c2ec558df11e2bc638d7314c1)
(k 8 27 0x274c90b73146785b9320bf2f4cb05088b31c2fcbd18a2445a86293a172548cf2b431c5695e17e33c578b115a518950c71622344a8af16a2dc679a6718d719a0234e312a28c639625c8bf0e332c2c4a513e24c34cb70b92d4324ad16633c2ac7186586593a2ac4b8af2e45b86395a0a538c579262642bc5a9662ec678d30cb324bd0ad093294659b617e5480f65e99615c348ad1c627c5b8db1622bc548b52841422cc4c8970ab34c658c92f45a89f35c32c9b03c86794a2345b9752cc2b4c914634c4a89917a2e45f8d71c6668498cf17216a6586794626c5b8bb0cb35c13e6589713a2e44d857902136678bd1766498a6f8c1))))))))))),
(br 113
(br 115
(k 6 17 0x478a513a27c7098e16a2b44e9d229c5d89719628c5484e89512625c6386395a2fc2942fc8729c2fcae96a083384af0ad17e1ec578bd18647854854996126709466085a85e94632c708a715e2ec74936196698ab)
(br 109
(k 5 10 0x568d71aa3742a4638b9186728569821825186c8c12fc678ed)
(br 107
(k 5 12 0x568d517633c758e91c23645f82aceb1a6364c50e509315a112558c3132344df1d25e8748a31d634cc9)
(br 103
(k 6 13 0x22429c5a8b319c3c84aaaa0bd2bc5a8ea2ac2ac3785b10621c5a8dd15934ca304a8a718a758dd0c13844b8ab1a65885a84998234cbf0cb1a631c4c8d51be4f8e9)
(br 116
(k 6 14 0x2d49113e28c528d51763145e89b02e986244578bd1722d44d85a8c9166468b139423c5a8d514e3845c8971765484987095e2f4629820e131c9d)
(br 97
(k 6 19 0x17a2cc55cb112a2bc4f8acabe3744d9be3ac394a90972745a86594a1be638418a511e3ac4b84a8b12d46489d1be608c50b913a294558a916a304d5)
(br 85
(k 6 12 0x15a5f8a91d6394578758dd1b2384688ed28c3b4d312e0ae29c698dd1773445d4971ca6f834cdf1b23745f9321ca2ecd5)
(k 8 22 0xbf1a63642949719238431c29c2f4c7122254bf15e3545a86a9c2192264478a914e37c4d8a51da3946a8468d91aa5786f8bf1da758e1554ad0a51be564538539623945a86597e17e578579da1be2c45686399626c5997a196648e10e1354b90d91962f47286397232432c970972947085f96212e34cd509b1d64785d95710a7698a15e29c5182f45494629cd91aa34c4b85e96617a2645197e196648e13742f4528ac9d62346e8d31c218e4c8c93442fc2fcdf1aa2e43b4648b53442e42b4eb32c32c5c9a61a27085a8df15e2cc6c8d50d51be698648bf1967292a1a23245a8e517a6385f95512e32c5e8c73142fc578b917a6e9261b214a588bb0a9314688578e50bb31c758c51ba354b90af1d6384bd09913629c638d911a37c478e51ba2ecd305698e3ac7299215a1b2628a71ba25c5c8e52fc9f))))))))
(br 117
(br 103
(k 8 19 0x2aa6f8224b914a172418a70690f66585e9ce3b4950bd16a17a29c9509639c768d121c3647387397a11a2f4c504697a39c751da5185185293623c5084b14e34c638b91c239c4b96212a3445e8a10a5304769b62c21525e4cb09d2dc32cb11a21965e8a31da2ea2645b8a332e30428cd113a5a85b91e2c67397e14e2f4af9670e114e658af12e28c32ce711a31c32cdf1da4f84d8bd1825dc2f56713214a618cb162196344588c325c23c4d93a21c6385296e17a579d216a2247685198a274ac828cc11e4748628b52944985f9b26b8cd)
(br 101
(k 7 17 0x29c5c86e8cd1922e44c96e2d4508738b519a13e6f88f1a612634c4794e5886a85897e29c5a86a89d16a4982fc750752c4e71ae5486a9460571aa5895e1ba152738d50e720c2d4e91921266b86a8dd2dc669661be55421cbf16a33424c6e8e929c2744387494e4f8748ad172254972f410e2d47389f1aa2b4b11d2374254b71c206334cbd0e116e3a4b931c3544f89d1ba2c45989514e3346b86a89915a334b71726c8ed)
(br 118
(k 1 0 0x0)
(br 99
(k 7 22 0x2cc15a23ce717e2cc55992112748448e72d46e8a98dd1fc2b4648bf34459c6e92a1923a4b90991d22fc6b8e71ba6d837ce71ba5e8478e71be3746d8b91923546b8649d2ae84a8d71723a4c50d515627c5e94e09518a6f8b3132102314ad172354748c90d52bc538bf2c42546a8b116a32435c6a8b5162324538da2e437c6a8d727c324628b92bc2ccdd17a498e1)
(br 89
(k 6 18 0x608499aa12a39c790df1aa2586f8d56442546b0bd21c354591a212ac186286e8b239c6a94630c37c5e8dd18639cb10e71c237c588951a6374bf0e708d2dc6099214230c6c8b71a2374e905b9aa364528c91266b8cd)
(br 79
(k 6 21 0x24cd51ba5cc738498b535c6f8449922fc508d31462bc37c648bf2c437c748dd16e6d8b908d30c2fc568b916239cd90930a7146738dd1be2bc649a214e384608c914226c738d317e5e8cd)
(k 8 22 0xdd16a304618bf1a635c3a46b8b90d72dcac89b1061863a4a50d72341aa5685b9aead8ad8e7324354d30b70d33546492a10625c519c2334c50d50ad12621c4a8ab112578e719226c6f86f8a32fc354b519a6885f868899136568568bf1a26f8649ce15e6b85296e2e4669b60519ba618e71ae334648d50e72b4628668ad97e39c25cc50bf1324783f95a15a4996e16e15a5f8e71ba3146b9521ce2b42fcc919a3144695616e5c8e1364614344df13a24c628688c91be3a46e88318a3647095e1be738738ad34c28c5793615e39c6e86f9563646892e0b19463243aaba2b41acdf1b61324e97e334bd0c118a354548e91ae1ce6c8548d92e42e4db0e71563a4d10932d436c748d115639c4e8c10e937c708c50e9364bd0dd18237c708d32fc6694e18a17e6f88f1923a46a8538d534c324e70c530c518739b2334b1)))))))
(br 115
(br 109
(k 6 15 0xbb1222742f4ad1a625c578a104897a32c5d8a1394768729ba1be24424cc71ca30cc50ad18a374768af17e2ec699523442b4c9)
(br 105
(k 7 21 0xb08ab04895a26c6faa61124097a354668e50e5324324ed19e16e3942b4d519a538728ed19a498679d20f616a5295b16614a14aba95624c324c73442b4668e930c1be27c46aa63942d4911aa334bb09b02f9be564bd0448ba5ac8f0e2234598950bb29c648568c93b4a107291e204538658bd1225843dab617a23c971aa1da224688e52cc2f44f8b32aca9)
(br 111
(k 6 12 0x509631ba30c6a8cd15a56c558628ab11207317a34976163314638d517a5984e8c71662ac6e8cd30cb10d5196708e9)
(br 93
(k 6 14 0x2dc2c4708cd32c6a8c30cb0cb3b46e8e117e0f26286292625435cc330435c5e88d0e226c589421c2304668af19e748658c51c23a46a96618a2fc658dd1ae30ca9)
(k 8 25 0xaf0c91461365e88f2dc28cad2c232c628628d124c32c568c91062c8769711a25885286596a2f4690a31da2f5590c9284344ab0bd0c92542f4a10ed2746e98638432c618ab15a2043b8c916e1d4b38628cb234709d2638a90489a22b4498558af0d623c9f18e3746b8548c52fc3145f8d713a7085f89f32435c344a718e15e708c93a429c224d11565b84e8254b10b12b4c714a15e64893152618ad87698e1ba5e86909f3245485694a30c6b8e11aa518638628a927c21ced0b51da528c908318a18c398c92d22a4b10c714a2c4951866598233424c478529525645095710a17e2bc6594626c568b716215a558689c2196619ca05a9962c4708ad1867296318a2844e8688ad1ba5843d85696e23c5a8488b53a4658e10cb1c2628628d118624c7096263830ce50cb15a648d11422046e8ed13a35c62952354b3)))))
(br 111
(br 97
(k 7 21 0x1fcb92f44e8c717626c678d705c8cf10225c4a8bb264c505998a394cb0b93b42e4dd0bb1722bc4989d354244db19a17e3746a85f8d52e4468cd12a2ac35c4b8b31565e9b20f631c6e8478cb0fa2e49d0e525c2e4bf0dd2bc2e4ad3242e45986b97a354ad89510213e658bb0b93b466831cb91ae32cc91b61562ccad28417a254bf15a2ae768569423342b45f99212a6e84b8dd2cc254cb0b31726287698e588e9)
(br 116
(k 1 0 0x0)
(br 109
(k 6 15 0xbb1a22dc4e8578a51323845d95a14e558ed08f176274558d31c2364768d5284668518c91a6334c50c51c2638cb0e10b72a64e8d509d3442b4c50e131cbf)
(br 101
(k 7 20 0x6b9662bcb28a5064912112698d9172c28770c937424ced0a13843246b8af093294768e11badd8cf05297232435cc55cc3242944a8449ae2e421c9109d324bd1b2172768509c237467ac20bb2e4528c91b24686b8cf1723b46c8e11ba2bc9f0c51ba33c9b0a11a61ba6c8ed0a1314648648bb2ce3149f2c41b2254769725f8cd)
(br 88
(k 7 19 0x648385610af2e44785093a19cd11da1a6628519ba18a6a8cd0d116e3844a9b216534c6c97e192638b08d11465e86289b14214e708b71ba598728385690e12bcbf0891a25e8728f228c5985f9b22446986c9da17e638dd19a558384b91a21aa3444690a1dc4d8a50952845b8ad0af2f4324ed166374bb)
(br 93
(k 8 21 0x15314a354558e10a12e4224558b91aa26c52b0211e142768d70689ae264769562fc2b4e10a12e424cd567c2e4cf16618a2f4688d51723846481ae5e95a294508c918a1425c85c9aa1da3146a8e127d690b933c18e508d515624ca98509ae29424ce119e2f5810b31c22ac7289514a1a6768cf0d73146a8b917e13264850936ba8b764c34c1426b8699a25e85e94a394628b91aa0a12e4529921323245c9c21424d8bf5ec3245084088d3846b8ab19e2942b4bf18a1a25e85c8bf354768b355c28415abe9a22fc284ed1663545c8e119e488dd)
(k 8 20 0x2f42dc628359362e4478498c556c2046289f62c2f476ac215e24c5e8c528cc905298a2e44d9220ad24c1024495e2e46a88f19e17e23cbd1ba334d109b1a231c6e8ed1aa3345c86897a5085e8b917e17a2e45b8bf244374410b917a2dc510b92043745cac2344122628ed1ba17253862ae21225f8d15643445f936172509b218a24c4a8a71ca15a688689530973146b8bf2f43345b93e112679a616e29c5c95d0fe0c92fc6a9ca0a32e46a8ad3442e4d90b733c2f49d0b727ce10af1c217a29c910751226c89914a28429cd71ba33c7285f89d3547686b8b734c4f83949507f3645e8a72b627c2fcb70d917a354539a21a2698dd19e5c87089331c6695617217e5e85199e3946685f9aa15a5085e8cd1aa54c448ad35c2dc6a8bf19e708638cd374b3)))))))
(br 109
(br 118
(k 5 19 0x2ae0c52845b89f2942ec578ab1d22249713a35c7085597216e548a314e2fc498c313618a698cd)
(br 95
(k 1 1 0xe1)
(br 97
(k 4 11 0x2a6728c7182354528b91ae284478dd)
(br 104
(k 1 1 0xd3)
(br 86
(k 5 9 0x748d51c215e2e45d8a5394384c90c53046685b8e918a26cc7)
(br 77
(k 5 12 0xa517a3145c8678c517a509ca1b2748dd0e91aa18e539a61ca3a46e9521d2648cd)
(br 106
(k 4 12 0x698c518e2546b8a10ab18e728cb19a3045b8dd)
(k 8 22 0x5e8d71ba2a435c5e9ca2946482bcb913a374559c215e374a70c118a3245387494a2e4294dd19a34c3a45c89519629c66ae61ae3a462ca717a34c29c6e86c9727086b8c517234c678cd23c244578e519a658748e119a34c5306c9c214e4b8d319ab9b363d831c60b2e34c6c89518a374668811ca1a63346c8e53842f4558a719a25452b0a17a3a4528e519ab98648e11ba25c4a8cd5842f4638d91823343a4bb1a62e45b8f606e9d23b8c28b7384384c91961c2374a70e91ba394a50d31763644a8b91c2334890c50a3394658d71823242f4679c2335730bd0d93844b8a512a335611a43746b8cb2b6204528e50c9142314e115d651610d738428c659ca3346e8748e11ca538970e90cb394304cf0a917a6e8b714a334650e91ba35c3f8e119a3b86e8e10bd2dc6785492a1d2528d70cb39466912a98518cb15e29428ccf1923345d8b91822dc3146c8a51ba35c649d2468284e51c235c608dd1923349f))))))))
(br 107
(k 8 24 0x13a2b22ecaf146264568c90c12d44a88712629c698628bb364689c22cc528c30e12ac5084c8ad0990bd2b4529963746789f157196618688d5166488d90a128c3545d9c21c2354ab3940d1394ad16a1ca2d4991c20cb264d318a1a6648658ad284669da1b23244c8cf1a22f41966c8972943649d0a114e1aca98ed1122745e8d12d42344f8a50a50a5574b497a2cc0a520c9f14e6885e93a14a678428bd15e4b85e86913a33c6e9366086c89d2dc2144c8ad12e698498af2ace9)
(br 105
(k 8 19 0x2ecbf1123446e8bd0bd2b425c6e93e33421c4f94e1662f46a8a99ba24c5896e19a2dccf384638c31563942b43646591e2345195710a0cb1266396114a14224c9f1721ecb512e3941866c8c7354294658a70a73544889b16d2e4c519a08d2e4728a516e30c5d8cd33ce90bb1123a41765694a2c2ad85293233c6e8628dd2aa21c679662c225c5f85298a1ca598b532c2942d49f1ba33c618599924782b4cb31c57c5088f2ac584ab92a0b319e24ca916224465946334ed)
(br 103
(k 7 28 0x1aa4a87b2ccd911e2644f8bf18a25c4e82ccd932c5b85f88d13a254c1384364af0dd0ca2ae32c852ce1d45b89514a354bb16a31c688a305095e24c4b8bb0d13742ccab07d2fc6c8c318a1aa294548bf1b2659ca1963046894e14a1ca2ec54942374708358a5304374608e126c2844489f17e1cc548bb156374b50cb17e3542d4c12e4284c33b45e8142588bb12e374598b70a930ce50d531c53846972136294284ed16229c57982748cd)
(br 101
(k 8 21 0xb514a16a5988d0892fcc316e17a4b88f0bf14a314a10a531c2942a4b51362bcd50508e62942fc9518a23cc939412e6c9c227c668dd0d912e2745d89316a13a628cd04794a21c618478d918a5785291a24c6683f94226ce50449ca3345c88f2a41724c89f15e3846698e0b52bc6c96274817cc517e3646389f16221c538b514a30c668bd3041b22ec7294a1c4408892b6244578990992fc294b10e918e2c4518af132354b90991763a449942097364568bb18a24c509c213e21cc10e530ced)
(br 99
(k 7 28 0x648a12aa1f45589d16221c5c85a95a16aaf9d2304354b316e3444a8a506a9d2618c513637415e2b4558b118623ce9136192688c50c31d2132648d12e41a25b9ba728cd0dd2fc264568b117e2ec7285f8dd0bf28c6188f2e66883749315e344b919a768314649725e8e1)
(br 118
(k 7 21 0x518729aa07f2ac57c50992314688a51aa608cd1b21571d225c419b2274578dd0aa90e25c5583494e264c10b9354518c51ca334b30559a225c548b113a3a4518a51c23746a87086495e3546c86494e156689823144a8cd0e119a7296e0b91422b45b8d10b72acd90a926c6e8af1c20ab1366c8c93943749916a334bf060992157304e913a2a4588ad142182688a512a24c2ac648e136472870857982284c516a2fc6e8cd2ec334c3)
(k 8 26 0x2ec176578630af16a2c45189f0bf2cc933144a89d17a374374b738424c578c535417a7099229c508a53042b4608b31463545b9b230c688cd05b9b23845e8a719a3246e86e9563542dc688cd1ba324708d914e578770dd19a3846496628412e5b8b11721b26e8cd1c2324508648648811362dc599b2156628a11c2518578a99422c4284d9354bf0d91c20e2364b915a28c5a8b31a21a2618dd17a324669261a22b4508418b93746c8e119a3549905c9aa2d44486893227c528ab16e314508bd0c530c5f8c91ba5d9ca1ca29c4e8a50c1344568e118a3646a8cd05c8d12944d8af11a2d4364e50b93146e8e119a324b709b1ba1ba488b11a23241f43b8bd13614a689ca284548588d13045a8ad0e53142a4d530c27c578a70d13245b8ad17a2744887f1c21a2608cd1ba1722945b8cd1ba6c86c8dd2a42bc6a89d19a374b32ece9)))))))))))),
(br 118
(br 102
(k 8 22 0x16216a2bc25cdf1553a45d9022641425f8a90548951ce5dc7291236c618d718aa98648df25c5d8e615e214389852b62046f81ccbf16a2a45b9d25285b8c90c91a62a4810932843a44089726c5d8912cc3444d85994228c284598e918a2242cca92bc3a4628bb1dc26c598d156cc10c116e142304e916235c304db0a11ce688d90b729c3a4e127426429cd918638429cb11ce63865cb19426844c8284613a4388811822446c8db3543244d8e91ce3642cc931a25c8e3)
(br 114
(k 6 16 0x19633c244c31a235c628629621625f8679b2166304e113219624c618bb1c2264b50c31c2364af06c9962ec598e1182344970688c50832ec588ad564398c10cb17e2ec6909b24c4c8a91b2384a109d182354c9)
(br 108
(br 80
(k 3 7 0x14a5d8df1ce2ac5f8d5)
(k 8 22 0xf616a3885a9962c45d85c9c214a384739560bb57c7495508734c5586596a12a2b46e94a176648e70dd10e15a1a4d316a1766486e94a17e32c5d95624c330cb3845844a9691d22acb964c4d8658bf3444885a85693e33c7385a9a631c6086f94a17e384a90bf1c25183d9610b91ac2d4cb1a230470b2616a34c738cf1721325f9562f85c8971a637432cbf0a52ac26c568b91965645f85f8d319620cb512a0e2304ab0e12a41d01d17e374609320ce1e4698e124c0e25699216a2fc5c8cb0b52642ecad0ad24c3d8a3152384490ab17e34c9d0bf196688658d518e304518ad16a33c2b4bf0ad1964c85a92a2a42e45f93a39c3845c8e924c32cd11922fafa12e31c5a8d51d218e51856982344384cb0cf2e46f8bf0bf26426c5f8c7176558e759c28c678a51be374648679a617227c4e8dd19e5f85d8bf2ac7391614615a3885f93632c708568992ec32cd11221766086e8b912239c4d95637c75))
(br 112
(k 5 12 0x15e176628629961564d85d92e33c25cb3304304a30c12d450895)
(k 8 25 0x10a2245085095710a678a517e146628af15637411236ca30ab33cb786d1c6294b50a12c42bc5f8cf3a45845f8c904a95a598e3264d3033cd317e2a4368b1284578e71b630c648992ae374428a31965d89d172162172658af2b2294224618db2d42d4a91ae17634c6b8a916e5086992e0c6498e90bf1b635c618b92b42bc54c53ab625c34c7493a2e4c90a116a2e46d8b312e6a9be14a32c6f8559a62a425c628b30ad166698ab196428658972e46486496e0b9354628e91b62246f95e16e6e8658cf16313632426ce31ba33c6f90e1c637c6e9760d22e4698a91c6224db0b33a426c5295a5098214624c7187495226c488990cb2543a465956152528c31ce33c3a4b70619ce35c658458b538c748d32b434cdd0e92bc24c658c30bf38c6f89b1ba33c579722ae38c578cb1be608749aa6384d8bb116176b787f2ae274518a914e35cae89110a21cd1)))))
(br 116
(br 104
(k 6 16 0x17e29c54c6b96e2c4558c534c28d5710a22c4e86285297e14a508bd0bd2d44a98216a324678b71867285e8d516a75858c9f0ab17a5b8eb1a61122a4e70bd1965f8b51c66686b8bd13628c558c519a39cd9)
(br 112
(k 5 15 0x2ce1dcbf1ba254528d51ce27c17e4983b8c52bc4e8bd19a2a46e89514a6086690e15eaa838ccd23c36cd3)
(br 102
(k 7 23 0x9f1a62bcbf146204c515215d0eb5c4b798527c3a8591261b45bca916a658ad8bf1120cb3145f9024d86592a19624c57953142264aa8893946a84f9b22da2ac2745c99628c508af1ce3ac6097a32432c4c86295654c5095b11223c24cbf0fa3245a98e0530ee498579362d45f8890518af314238870c2574bd8b527c64849891196274a996e354b30bf13e59ca99a52da18258c9316a34c548e51b2528e3)
(br 108
(k 7 24 0x2c43b88f12a2a4c310e274568c11ca1961965289f146628a11722d411e29c658873745a9d614a6d8930c316a2e4d50e51baaa8628e534c1824f85a94e264588872aa16a518a10c32945c89335c23c6a8539ae16261891156638e7)
(br 105
(k 6 16 0x11e548a129c3544984794e35cc714a18e5b8bf0bf27c608db0d515a294608bf33c2ac214579aa294c50b194e2fc608cf26c15e638bf0950c72bcd70952d45289b19e588e5)
(k 8 25 0x2d427c538b51ae2bccb1860a72f4d503897a274568b71ba294db0c32a215e538b51462cc478b7314544598bd1b6254658b732422c538a916e1fcae8b118614e57895146679d60478af186214549ce244b114e5b4568549563ac5f85685392a648718c92642a43388b2e42c4d70cb0ce2bc558eb31430c548a7126126558569ae2642bcc935414e32ca895e57c569532aa1ae5888f0d527c38c64932151126458cb1d62c41f0af2545496a1962fc548a10af3241a464972192678549561222acd51ae4e98e1922c46a96317a3144d8579962dc6785e9ba192598eb0c719633c5897e19233c5494a17a31431cc91d66187584e8891361f4cb1c62946a96a1522fc4a89d1222c45285f89337431cad1aa559ca19e17e528b11162f4758ab0bf31426c2a4bf3743945f9662bc314e319213615e2fccf14a6b8ae89515235c6298e15d14a6b93e1ae27c718db14a394b50cf07f35c5e8dd30cc1))))))
(br 114
(br 104
(k 7 22 0xd71922cc7385a8d532c28c608b5192678c50ad1733244d8c11ba254bb17d0499673744a95b5cc4d8990e75a4aa9632da21c488678b11ba5085496a334658d52dc2a224c4c8a7194ad8a30e62942948102f9962949d19e618eb)
(br 108
(k 6 13 0x5f9822ac4a8991c63541bc324c532c1aa6595a17a32cdb1ce1822d46d8ab1162c4cf0548ab274529570a51922a46285f9562f4a318233cc3)
(br 100
(k 6 17 0x18232c1dc5d92a31c6f92633c264538e116623c3e8950bf32c5a9ce1962846790e1267185f84c98e33c6f8e3374089274cb1c62046e8cf3142fc194cb16637c609863ac29cd5)
(br 112
(k 5 10 0x17a6d8d708f1be5f873946182598608b50eb2b45189d30c1566089b16637cbb097182628628619ce36c99)
(br 97
(k 6 21 0x2747b0af19a2d4b30af1772b45e96d2b64885a92e1224085e91216652853956658739be13225cc518e2b226ccf0cb15a294d715b12e294db0ad0771be6b8bd1262ec4d8cf0ea2ccc10a999635c678c50e25f8eb)
(k 8 22 0x1ba0af15639c668a517a658df18a4886e8592ec2ac890678dd0d2489360ad19a738d51ae374990a528c2f4374ad15e18a54cab0af35c3146792214e52832cb714a2bc488b1334db0dd0b139c5e8d719a224b30d716a3746a8658d51ae31d630cb3142244e89b2f42f435cab1b6374910d726436c6b8a518a589c616e24c5e85f8b118e37ca988912a598e319635c24c658cf1b65a85f97616e2fca30db2941ba5b8cf1b6354659561ae2ac6e95a608eb0678bd2ec6a84d95616e2ec2946e8e654c518d21be29c890d71563345f8cf1ba4980e4a318a24c658891be6084d8d71964c86e8ad1be5885389b0cb2ac568cf0852dc7386e9760aa1466e9622bc224a5059112669b60a732c6f8c112a2ec5f8dd09b3143749938c7594218216e37c24cb12cc668e714229c5e8738cd15a204ad86693a54c608891422fc244bd14a2bccb1ae14e304668af16e35cdb0d715e2b4d503d9963046b9c63aca9))))))
(br 112
(br 98
(k 6 16 0x529b22ec5895d16a176568cd09316638c3197919e27c4184996515e2fc2fc9f2ec2bccb1ba09127c4d8bf35cc10d935413a6c89710e33430caf17e2cc6a94615e30c608d519e374eb)
(k 8 25 0x13e4d99e3246d8891663445087b294518cb12a0e3304698a916630c2a433cc119630c518e31b6364af0af1b634c6c91e1b2438698eb1b23249f0d9254365550db2d4ad0c119627c9d0678b115a2e4c112616234ca31966b8688af1360db192678eb2b4478a11620d32bc5084f996598d70d12d42b45992e16a4a8688679123644e8b11665c9be1be274558a313e544458951521be598a11622d46b8d1186324e70bb14632c2b45889f19e35c559821a22a4588b337c7397e2ea32c6086190a1961966092e12a12e56aca1b234c5d91e1b2aa8bf0bf09d344498951422ccdf0df2d47397a18636c32ca11b215e5486592a38c1d44497e34428d5510e2a616a5289737ccd0519a63342c46b897304dd04b893364528dd1d639c478a113635c558cd1a62745a8e30d92e42d4c30b911e2ac6199e344364668e31d634c738df2f41be3ac9f0ba5fc37c758d320caa8ad2ccd5))
(br 110
(k 8 21 0x2c45c8a5156738a31222a4718ab8a3172354569a619216e688a714a28c6984f9c62a43446192632c27c668d71962b44d8d31c65986192a1963445386589138c26465966166518659922a4b137c0c32c46b8cf18e27c508a511e29c418a937c26c5388f10e554648a314a2ac5f8c332c39c5897218e2ac688e31962fc738d32b42b4bd364628c10c3157214304db18a14a5086a98e0c5182668a32cc1664e99618e2cc5c8c529c31c4f8d114e0fe518519b6314bd0ad1966c85e8458a712a2cccb18a2946c8a12c4eb)
(br 108
(k 7 23 0xbd28cdb0eb32c6a8c717e1b6568759a224c2b46586d99e30c508d117227c284d51ae1512e4619611ae344bd0bd19e36c990c71863549b0db29432c688bf14a2b4b137c2b4538d519a2644f8bf18e32c6d98a1d65a8c11a615a32cab0a1132314648d31d62c45e8d70bd0973145389d1ae37cbf0bf2ac25cb50d31922d45e9aa718e7)
(br 106
(k 8 25 0x38cb91563445e838cd32dc5a8c90af1721b4558c916a594ab885126294bb13e274678c31420af0bb21c20cb70b9142488db38c4489f19230c6798232c6b85984496a324618db1ae19e6886192e1761222ed511122cc2849f2e4df06d8bb0912bc5685c926204678548bb12e5e9a62742445c8db37c2bcc91427381be449591065984f9ae0f25e8ad0ad15613220ce716626cbb0c317637cd10b297630c558691120a64a85e9a62cc6b98a12a13a2bcbb2b220c5a94e1762ca6289f17a17a345591a62645492275864832c6b1420a92b44793e3245d8b314e35ceb0d3314c70cb0b314e2f47385392a16650853976758599a61765c8d70c337c5d4c71b638ccd)
(br 104
(k 7 17 0x8f38c5a96e698ad132274658a3176334608122162649022a423cbd584334698db17e35c2d4c913e073224b754c0d65f8b506b244408d327427c5b8d316229c5d97214217a6b89b16a1f4659c6172679be0a516a3245e8478bd28c29cb910e57cd31522746583d89d16e2245c99a264e70ab13627c5988f19a19e608a70b91922f44d9be1be5d8528c516639ca10ab176569d61d6334c3)
(br 117
(k 8 24 0x618538a139c6989b0b51be264698b735c39cb30b12a40a539cc71be2ac4f8a916e34c6d95a1a67183122ccd19ce584b79622ec4c8c715e2b4508599ae38c4f84796e65826ccf16a2ac5b89d1a630c568b31c632c6f98214e14e1f44a96654c448b11b635c7199a19e30433cdf19a1ce6586798e15a31c608bb38c274584578e30ee5b89f19e13e5a8a718e6b82b46b99630c668e71b633cb12e41be6786797228c568c11663345d42b45c98e25c6f84bada29c4e8a116a658d30a30c99465384d95a274608cd36cbd0698df59c588db13e15a5489b0df2f42dcb317615e2a4598bb32c16a4f8db2742545b9c66486b8a89622ac39c5895a324668569c62cc4e82e4af1c66081dccd1ae38cb700c8451666997a30cc5)
(br 115
(k 8 17 0xbf2dc38c6995a18e274cb0e333c6b8df1b619e29c5d8c317e38c37ccb1b65c8638af0c71666f96218628c598b91322ec5b8d71b616e16e4a8db1021e42cca31ae15633cad34c53834ca11622a434c589726f97a15a32c5182a4a32cc6d8bd1c62d4a98890a90a1152204ad0b31025b88908b2d4184c331c28c930c715a588993242ac538b11ae2845c86997a17a5d8548b131c718478c713229c648e3254cd0639962c431c9713a2e413a658e3186668991922bcc5)
(k 8 22 0x1325c8539921925b84596a6382fcc72bc6d8cf1ae1925282dcc71764e89505b9ae23cd30db16e34c2dcc917a05094a325551265845a8990912dc5c98e16a2bc9509d16a36c588d315e2b4cf304196638b71b6254678d715a25c5489d1a61425793e718cd0aa97e334498b515e35c5684e95217a698bb13204a972658a12c44f8b70ad11217e5c8cb122204ad8698af2c212a5f96315a5886594a0c72f4699321265086393e2a45a89b38c1722fc0ca5c8fe2cc2c4972ce5e89f0ad31c3a84e9ae19628493176618698b333c6d84f84e8a50ad33cad88936c638618af0e22c4699721b624c6189f19e4785c97a05f36cb08a31122b429c930b95c45e8a928433c498bf1764d84f8a909736c6184f9721265e996172584618931362a46d902649be0b917e2ec5585d8bf28424cb538c678528cf1321bc4f8a315a2f4d3186324578cd1ae244c5)))))))))))⟩

theorem closed41 : ClosedState 42 238 (Nat.shiftLeft 1 41, Nat.shiftLeft 1 196) := closedAll.1
theorem closed42 : ClosedState 43 238 (Nat.shiftLeft 1 42, Nat.shiftLeft 1 195) := closedAll.2.1
theorem closed43 : ClosedState 44 238 (Nat.shiftLeft 1 43, Nat.shiftLeft 1 194) := closedAll.2.2.1
theorem closed44 : ClosedState 45 238 (Nat.shiftLeft 1 44, Nat.shiftLeft 1 193) := closedAll.2.2.2.1
theorem closed45 : ClosedState 46 238 (Nat.shiftLeft 1 45, Nat.shiftLeft 1 192) := closedAll.2.2.2.2.1
theorem closed46 : ClosedState 47 238 (Nat.shiftLeft 1 46, Nat.shiftLeft 1 191) := closedAll.2.2.2.2.2.1
theorem closed47 : ClosedState 48 238 (Nat.shiftLeft 1 47, Nat.shiftLeft 1 190) := closedAll.2.2.2.2.2.2.1
theorem closed48 : ClosedState 49 238 (Nat.shiftLeft 1 48, Nat.shiftLeft 1 189) := closedAll.2.2.2.2.2.2.2.1
theorem closed49 : ClosedState 50 238 (Nat.shiftLeft 1 49, Nat.shiftLeft 1 188) := closedAll.2.2.2.2.2.2.2.2.1
theorem closed50 : ClosedState 51 238 (Nat.shiftLeft 1 50, Nat.shiftLeft 1 187) := closedAll.2.2.2.2.2.2.2.2.2.1
theorem closed51 : ClosedState 52 238 (Nat.shiftLeft 1 51, Nat.shiftLeft 1 186) := closedAll.2.2.2.2.2.2.2.2.2.2.1
theorem closed52 : ClosedState 53 238 (Nat.shiftLeft 1 52, Nat.shiftLeft 1 185) := closedAll.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed53 : ClosedState 54 238 (Nat.shiftLeft 1 53, Nat.shiftLeft 1 184) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed54 : ClosedState 55 238 (Nat.shiftLeft 1 54, Nat.shiftLeft 1 183) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed55 : ClosedState 56 238 (Nat.shiftLeft 1 55, Nat.shiftLeft 1 182) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed56 : ClosedState 57 238 (Nat.shiftLeft 1 56, Nat.shiftLeft 1 181) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed57 : ClosedState 58 238 (Nat.shiftLeft 1 57, Nat.shiftLeft 1 180) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed58 : ClosedState 59 238 (Nat.shiftLeft 1 58, Nat.shiftLeft 1 179) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed59 : ClosedState 60 238 (Nat.shiftLeft 1 59, Nat.shiftLeft 1 178) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed60 : ClosedState 61 238 (Nat.shiftLeft 1 60, Nat.shiftLeft 1 177) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed61 : ClosedState 62 238 (Nat.shiftLeft 1 61, Nat.shiftLeft 1 176) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed62 : ClosedState 63 238 (Nat.shiftLeft 1 62, Nat.shiftLeft 1 175) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed63 : ClosedState 64 238 (Nat.shiftLeft 1 63, Nat.shiftLeft 1 174) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed64 : ClosedState 65 238 (Nat.shiftLeft 1 64, Nat.shiftLeft 1 173) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed65 : ClosedState 66 238 (Nat.shiftLeft 1 65, Nat.shiftLeft 1 172) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed66 : ClosedState 67 238 (Nat.shiftLeft 1 66, Nat.shiftLeft 1 171) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed67 : ClosedState 68 238 (Nat.shiftLeft 1 67, Nat.shiftLeft 1 170) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed68 : ClosedState 69 238 (Nat.shiftLeft 1 68, Nat.shiftLeft 1 169) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed69 : ClosedState 70 238 (Nat.shiftLeft 1 69, Nat.shiftLeft 1 168) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem closed70 : ClosedState 71 238 (Nat.shiftLeft 1 70, Nat.shiftLeft 1 167) := closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1.H1 := by
  intro c p hlo hhi hr hb hs h3 h16
  have h1 : 42 ≤ p := hlo
  have h2 : p ≤ 71 := hhi
  have hc : p = 41 + 1 ∨ p = 42 + 1 ∨ p = 43 + 1 ∨ p = 44 + 1 ∨ p = 45 + 1 ∨ p = 46 + 1 ∨ p = 47 + 1 ∨ p = 48 + 1 ∨ p = 49 + 1 ∨ p = 50 + 1 ∨ p = 51 + 1 ∨ p = 52 + 1 ∨ p = 53 + 1 ∨ p = 54 + 1 ∨ p = 55 + 1 ∨ p = 56 + 1 ∨ p = 57 + 1 ∨ p = 58 + 1 ∨ p = 59 + 1 ∨ p = 60 + 1 ∨ p = 61 + 1 ∨ p = 62 + 1 ∨ p = 63 + 1 ∨ p = 64 + 1 ∨ p = 65 + 1 ∨ p = 66 + 1 ∨ p = 67 + 1 ∨ p = 68 + 1 ∨ p = 69 + 1 ∨ p = 70 + 1 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closed41 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed42 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed43 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed44 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed45 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed46 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed47 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed48 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed49 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed50 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed51 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed52 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed53 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed54 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed55 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed56 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed57 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed58 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed59 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed60 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed61 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed62 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed63 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed64 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed65 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed66 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed67 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed68 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed69 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed70 (redAt hr) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1_H1.result
