import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H1`: the first unequal reflection pair
has its left end x in [92, 92]. The x - 1 outer pairs are folded and all cells between are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H1

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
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
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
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
theorem closed91 : ClosedState 91 238 (Nat.shiftLeft 1 91, Nat.shiftLeft 1 146) :=
(br 65
(br 87
(br 129
(k 9 26 0x4d8ba438da3dc2a8750c61aa8982aa160da739722d452839519136224828a51aa34c224d721a2d46503a9ae2f45a8e20e22244d1131623b44d8fa22623e44ca319a2ac1e48e8b5122394799261225285189f14a5885892e1ce44c8f8bb2227b98a11f35c6f8f31da26c950d70d744c7d9420ed1ae1e4738fd2e4268508e22943cc9541c19424d0718e3dc6f8768891423d863a260a11bcd708399e35c2a4fb1ee488898ed34c3dc308890e68485d8d71f64d8729626886b8d10fa2542c424879314798ff23e4783b4a112617c4a85893612a628899122263b84a8fd0e22a4588890c944d1f11f1623448f0489da2c47b8a141c22c449ae04a4648f91521a07e7e85588f21a1544b8ff43cbb3a412c7b8cf1ce41c1e4b508637c4747da3e42c42cff07514a2d44a87d424558609763941344a8f71fe47c3e9361191f2378e72c4e309122e47c5584894a23e7f83287d23e4d83a90e10267847ced1c63a4950e32120ba8c8711523a48f0cf23e4b8588bb43c2949f32c19412c8f8c2224918df22a152738c919a46c05913043152398284548e6858448a13dc244548fd0fc2a4448a512a2441850b3041ee328ea19a194bb09115228460a42152498548549132ec528a1126879de1ee2546087d14a2c42245106d1c4224b905892a18d2304d16242c7b8e311223e628a5204f5)
(br 118
(k 8 26 0x6923e464498559463d41141dc5ea263f49b0ab2261984d8b61426a8488f34744f838c912343f4a511d1ac41ce70ab1ec1a2508e71fe1ac718f51ba698374849c626c8385b0d63dcf91be1e6284718dd2260ec358f530c244548f522c2944a84d942065364529223d444c5491a1427b8489165d87791909145c688fd0d138c7f88398e14a7c83cd17484748799a63d43cc3bc909172451f13e65824c529122d447883887232488771460f6508628b91424688f93622c184788a927c7a8e705d0f22244888d44cfb11718a152448445192548982c88947c2a44a9720ba26ca10e52d40cc4394a0d24587993e12a90a1611e14a688910d12243142ca2e1de508e30a93cc344950953e42844493611222c4a89122e1fc3398e1a2284488249120fa2947a9f21228b9960b20d4168951969087c84897a2a44587c92a27c3846fa2e0fa254d12e43d41a84d0d12945a88d44d1b)
(br 114
(k 8 24 0x6b45cd31172ec414ef18a11a7b88b8c522a33c8b0cb2ac498b51360cb3dcc31be3fc31c838ef0332146e89b38c1526c88b1fe26c498cf1a68787b9ce3d4204204a909f284428e71ea7986488f13635c2d8ad17605d244328a115a838509ba1421ba838ad4846f81850721c3447e8e710e1425d8df434204f548c45c41ca128c45c5682c8f90922b5230ad2342343a952294242828a528413471893244fb0811361e6444838ad2845484385d182488868e31ae23c8890a1f65a84350510e28ca542c4347d8e90fb14a5087da0e2e4204d11f20ea6e8469ea1f63047a90a2a4b1)
(br 119
(k 8 16 0xab1ee3a4d918a48ccb0d926c3fc4898612a7988d88d92229454a3e09198a7b91f2321acfb0790c524454a2a1b239c2a460a2a3dc628889fa2366f8d10cb294890f30fb2243eca924c1a28d8911522844a83d9960ea8c81d8f10ca3ec8694a3d435c6f91a5d812c911074547b87f9361522444a8a547c2448f8f30d628c7aa367184548d17a22417a628c217a3c8d50ff1d22f48a9520e3234910c13d513095192304244d519a12a5486294218a7a8668952950b)
(br 144
(k 8 21 0xb123a45c6f8d71120dd33cfb0f539c39d112163fc1027aa3209533446c154fb2241488110a1a4488a1434474184f52221026f846cdf364549ee0b10c27a8df1f61f6478739fe245090f715a3d42b50f03f91b3ed170fb39c8c833d0d1b2375110c742408a8f8ab10e1d4ff3843ec688ad1023d43d49517a3fc1747738c3245490d12a1ba35c7a8953343751d0332f4f30f50f517447c6e92a1ea4686f88b1b26a87a87f1f447c438dd2f410a1aa321625288f95a7c81f4d112a4347a8f90472e41e42184531447c5290d1526ca0a10a1823a8e110208b2045504a8da2147b867116304698732243c8449527e81dc4a8c23e43e4fb0d10ea638d90c51b21ea2b48c8d938446a2e22e4646f05537c42c408d130cf1)
(br 94
(k 8 18 0x226879d248c6e8919f23c4638e71362263744088f1ae15637c893cc23c5d8f33fc48c899461f21ae8c8f31a2374d30e72263a47c84a9e60f91848b976375070318c21dc1dcdf1363fc3e82998e27ce30510650a28c90713616c568d10689fa44c7f98a18a2c84147993e31c3b9c68d821c6111210e3a84491118e414650892940f23f45921237c4698a1ba315153ec38c44c2c8ff23635c7d8765a82c88b9221f4448258ea0ea8d84391b1221e8438ca1c6204748ff1a50d)
(br 99
(k 8 17 0x374c30ad1ea3a4498dd41c374ab0ff39c384739361ba1fc6785d16a414868448cf3e4468b10ea7d88a822a3e8a8dd3e446cfd1e21051f28f9f623e1d4d921204e17c7e88a9f23748e8891467b81d84d2d42b50738c2a4368911e22145a9170a33fc1d46e8b53ecd305a89538c868ab1161c67d87d9120f738ca10fb23c839e622a162428853448489b0ea6a9171e61ce3d5050d523424442a1a1f67e839846922154738852126281983b2b4134b506a90a2d44683b0b241c2387546d1304b0ff114114e324621a19828a360b28b8259a61ee8784587f21a45c58a0e1d23e4829f61f22a44f90d136254530a90fe2d4838b13cc0bc7c8b111c284478568e24344308d912112588813d4cb)
(k 9 22 0x8b08b3d42a4e90a91ea445190e71d242c7b9191e63749f0a93843dc5c8f513e35c719070b53ec7fa2a11e15271873424788df0893f4255050952444682f142254c30c94243f49f0531862345b09513e3f47d0b12d427cfb0b122c3841f4810631b48284088922cf50e720a528918f31fe162368590fa3ec3190e11638c6a8d916a35d0b0490ee18c4f86c8e12243246914a414df081122102368630d92c43e8368ea2841dc528f71b2162318920c62c4458b221637c9f4450d0d91ba14626c859be1ba658c31a61be828839ae20a43c589111aa748458c510f27c448d91627387a8fd38413e26cfd0dd434839c615241441cf51021b222d0d1232c4748829c213e88888a327b8448719623d43190d10d27c7e87711e8482c87721a102458429124442d49f0df13e5283747f2c4fb0cf13e1a41743b1161dc8c8810814348e8a53c4d10b11150d72d45685894a7087d9821c262826cff424384c905899e314d10619023fc5591b37c1fe6f9b223a858708fd4148382946c8b11ac37d1310e3746b86e92a7a82b4810da27c136409be32c6e8a908108a2d4829a2196479ee0f7374518d7111254588659a608144c519b27985c8911421a6568829a2294518dd10a2464a8254d7234f10dd18a2d48a8348cb1623ecb918216a39805cc512a4083e9561021a45891123ce945c1222a8c10914146e9190ad1221342b4488d3174d501f9c620a6089192643c858488f134c22449a2a1e62448a99e4a8718dd2c4224174b105b1022c49511b354569ea0c637418cf50ee0d2868d108b27c24cfb0f52c41261a45f13e2c47ba32428718891b21ea124b123e2b4a50b11b21123d4611aa19a1744a8b122c34c9f11713e354458cf4548d0fb0fa37c7991523e2244a90d1d22b44d8dd2d4f9))))))))
(br 114
(br 118
(k 8 20 0x5908d1c25a8628b32645e83a8b50da8c8b54445e8690ee3044450d2063546c9221322d47909112e17c3d8f922a41c4c96221a2444c8f91b25285f95214a1fe3a8528592a42e8650da1e4264b110707e16c3b91919619632917244b90e11722342cc9910d23248845d0730429521099314132658b317229c264c546c7d09909946c5982c9521ec588970690fe1b46990f132528658e30c214a838a718a48848899206679a2122132708c30792946f8ff07d1327388c9721622343e9260e63847f8a510e24cbd2b43bc8290714a3ec8b88b92e20e86834c3394a25d211212b421c4ba1206d294548b51a68c87f88d0f6354718d312e40ccf0670cb1243ec9915a43436a2a107132859e620e5894208a1e46a8b117a334264651211d41d44c96a236284588bf0f25684c90f0d25285a8690ea7e8608531324683c88d28d01)
(br 119
(k 8 17 0x7d0b21743c83c8c20fa608650df1163049087912e31c7518a1b4e118e3348688d8e61ba788329ea0e68489187ba2a29cc305d0ca6b82e9fe4c82e8dd09a1b47491d15258820e659760f26c8209c62fc1b4870d633c1e4b1294334648519151764c839a461ba548618cd15631c4d9822c48d078a361760fa4b9ee43c818610bd1e47483c86d12e3983688d10e1f4749822a4a10fd0fd31430c7d10d234132868ca24240cd106ca1a50886a2a19e435190c514e2c46799a232284bd24438c638f70df236294bb0911424b8790c71628a87d89914a4844899a12638c7095221639c7a91922cad)
(br 128
(k 8 19 0xf11b21a48520e1f46a88121e0a71663748790a688e908d1ea60828c810a311a27d232061824297a14627c8b87909b13e2143ea4610d2150b2e412c468511031be3a88d8fa0b243c4d9021362148d8d20fa3347929433c4f90f14a22e246238df20a1e47d12322e6e830c7d4844344791b0ee3d48d26448c2352111521e8390d1071072351708d21a4289193e14a8584299613e26c4284ca168d8538fb3543fc46c8d21626423646a2e888628bd46448ce92840d22ccd11722046389907f8d24b86191612e23c790b914a334618813ec25ca12b41769083c88d214234c10ad12626c6999a1f2264970a510a334469460992b4c72c424c4d86e932304234a70811824f8408591325284d91913e508528748ea4b84d88d2c4b5)
(br 113
(k 8 27 0x508fe4348892123624418c7e87f18412e2946333c25cbf07f09c434679b60ba3b8308f721a41c8d82211b185030df19e268308df09426c5a8a109a4741388d206094ff08514a184508a311a8b83084d0fe33d0b08d10211a5087d10a19e4885092e28cc50a711a2a48f10d15231448c9b1fe20a4343787f2365086291a1fe1fc9311e1424b8ea22e41c12e84a461fe888838a514640c48a3a1fe9091b1172fc46c508a53d428c508bf43418c6f0a9156479b217a444ad09091b2844686f9261424884695610a2346e8e929c2343f88b97e548548db2b42a48f45437425cbf08112e474469fe1bc818908911764344b91e2365696210a284309230cb1422467895210a638788d11fc2849711728c23c688a52049f)
(br 88
(k 7 15 0x3143f88f14e1b4568b30628fe3fc298ad3ec3045691a2120ba8e91109a23a3687d91a2b43342e8a511a2b5213443448896a15a22a7d9072843442e86d11a4547c8ad2fc444428488ca10a2588893636426d030911366486c96a1361a45290722a2e4709421ea28487434052408329223245a8750914740e4a11322a4e912109716c248158cd1b2338538971cc305150fe14e25c8b0a128c4347d9762a4dd)
(br 116
(k 8 19 0x1a428c5489f1be2b42a456a2a314810a91d41462f89b1ae40c879171822a47d0690da35c638fb0fa434b50751023ec7c87f14e33c2063a8d90ee3d50b04b21e35c5a8d2528878348a54248a8d509b1928688c915172354638a34144551110d10e294648cf0ae3ec31cd548ca105d95a2a41dca10811d4434b53fc19c4b90f206294548bb16a1a218e498f111d2f4409be4c87d9033dc508c23e48290922e46428457119314174931151f416a499172067e8308934743fc6b8b5232284a703681a3f43e8a10ca6c85089343491)
(br 122
(k 7 19 0x12318242c7d8810c11f414e28cc146c364918a714646820460a462224697a0d25682b45386b18a4091708146c429720922041a8690a723241c869c222a5e86b9822b4315112852110a1f45e8bb1a640c45cdf23617a8786b12337436c8d11533446c819462462ccff0a31174851d15a4c81c82082912134c468ab1426c8df04d1025384584d33ca5)
(br 125
(k 8 20 0x8b1d4879170664841d51507f1745183f49f20631c7907f18439c40c7d10d1a2428bd07f32c4548f0a313623c4b9ba5d83f9030ee2f4738a136c1d423c7f9762f43f8a11ac1323095a2cc13e1b84b0be0f610d0311a26c2344c86f93609b48c8699a2a45690a2d42b44d89f30c22e709150ab26ca10cb142489ee176454308912064388a9070fe1ba4d8770270f68c8268de23c2848c93e119214ad29c2cc18c4784889b37cf704c8c91526fa0a02e3f83a8d60d64f84f86b3fc2cc4f9031a62f50f11509a1d4cd10721c930458b548c4d84294629c3f83f94216a1f49f09f204122538a10fe27cff0ff13e4b83e88d102214f90f9132568568e72ccc5)
(br 131
(k 7 21 0x22a1f47f87f11e5c85f99e1343dc5907d17e328e72160b91f42948f3645d85c87f13e176454908ab464d707513229446a1a1b22a4558858bb0ee5187f92e6889189115242c4c8908ab34493069a322165c85b12640ca710f0f71f4678a51a23fc1f4d71150ee4686a91b2325394221e15226c518a148c35c5091945408e9191744445c3c89947443d2137423c384a10ff2ac6d8a712621a6990b1fa21cad)
(k 9 32 0xab21628c698f31e22ec348f72423f4849a216c2c8650ee2cc364c522a2f42f45a88d176166548db2166e842cd70dd3446290a18a1fc26c6e9761a2679151ee42c32a2224646c3744d0b2194628d324c22e43c6990b35c6e8ff2123cca106c90b19e2ec7b8c510e68a061ba1ba5995a0ea10335c6e9b23e421e6e94e13e37d0b0dd3dc3746f98a26c3749315a5c8344ab16622c4d8599ae30c698db0d746c28c8b98a1ae3150315a24c4b97e22e14239c699ba1ba8586ea1e46c285090dd3441ee6e9e21ae818878cf3cc3748717665826d1b09b48c364910cb2b42445696610242c3f8b9176244a50810d2294488c910924c6c91a17612e1fe679a229424d0b11b14a47856a2a11e6e837cc31fe424b32641a4788930ad2044c90511b1326c8ff0ab212345032d412e2ec649363845c85b09a2165288a90e50a1a1050fe27c24cdf42c6787ca222168685389717637c698bf39c32c858e736c22e6d9fa1a21f2628a712642439d1509f0ee39c568c516685a360ae3f43591b14e39c59859926434848a143c36c42cdf0d70bb37c6290b14e8b82cccf0b31261ad0b0cf29d0f0bb21627c878a71267386790b0a73348a86b0ab2462e91a2365a9e208743c4546b0cf2fc2b8c708537c1fce718a1be3a8628850fe8b88e8dd13e37c3f8b329c1746f9260ba5a9e613605d2648516a1364689192223622c489560ea5484d93e10a444ad09f24c0a4238ab0f62447096616645c738911b6204a73dc2045588487f27c528a70a70a70dc3992215246c9305f10f2944f89716633c9903a9ee29c5d9361ae2fc6296a0de33c8794212629c8740d19))))))))))
(br 123
(br 118
(k 9 24 0xef0f2908972121fc7887c9223f42850f1214346984488d0cf10e5689311e4144d862956638568591621121d8229f28b88b8f514239d0b0911622842847d1322d4638c6162798128f107d19c1e47f07f11b3044b87a1362a8a303991a1f4d90b1184304449fa142488cd344344384b11421120ca588910912ac2aca10a1434ef172156638b511e368588cb15a06a33c349323d43e8e722c4745a8a10b5484888452324143e8838ea548498d906615c348e70872b43585f2363cc398399163fc11a8d9561ce474448a944c2a44b88f9221ac4598615a2447b0911322b44b996598448a70ab2444c84c96205f1b4679071aa1f4a10912cc1d42a9521422245496a16a2c48f40c344588890a72441d4439aa2e4124a10911624b82c92122a22c9909720e3e46e8f511f3846795a0ad30c4396611a244234b522e284ab0a715a1d47b0ad23cdb07d88ca3643c8b9122364646691f264384ad15212e1b4b50ad3c49f)
(br 89
(k 7 12 0xd91543287510a40c17236485162224f50b147c499122442446510a1127a86c9526688a8851ea30cad07d0f2194548dd07d2b48707d0752a47a8994143447ea2a24c788cb10a6e8568dd3d422ccd11d34c24ccf0933bc1528e8ad37c8d)
(br 69
(k 8 19 0x23e0ba8186d15218a268628fa41447cfd03f2343146195a13215a548ff21a26c7e9961a6132444e90cf384b531c7c90d10d0fc2245489a07e778d110107e6d8568a932c1350b0d332416c269be08e324488bb13616c3687f40ccd0c523a434908a91033543e8448913f44348d16a3487f84089909a0e644a3e2e49185a8b626c8591337412c6f90511308c6d8370cf26c19a709fe1be6a8558550d66e86591930c850850b9234748ad0ad1462e4891213444144051b11a6685389b2c4f5099085194264750ba1b43e83746319a314891071564684d07489a2e4b1055912234fd0451c2488658a71723a4a90489fe2a48f11b12131c488a9162689b215220429c6287322630c658b122456833505234e7)
(br 79
(k 8 18 0x226398cd29c7a889a3a1ea24cbf0a71ec34c868f90961ac89a3e0dd44d230f341c778a30d121237c29cb50e63bcdb02905386e3bc838c23e42e8858f218c1ad1312337c25cfd30c36c8584091d2d43347b0a1414474f507b1f412c8590a1be6aa06142214548df0db1ea3d84b38c2648f8919422d49b0609a61e444ca90fa1c229c3e96a2265187a98e0fa6f89b3ec334708ff10540c8c8c90ad3ec264c30fb26c4146aa1e1aa8988288f16a8e87098a142204449e61be1d45688538c344a306d0e12b43a88545d1b)
(br 109
(k 8 18 0x19a29c588b916a0fa374a10a72b47e841453a32434910b521c4845688394e3f42c4cd0994448d0b9087434a30cd1ba2d4868fd15a4b88688d20e264609150913f43c4b50cf2140fa4346f8c621c7e9aa19e284429ba20a8793611a2444148688710247c7993616a2c4970912b51d0b112107f404a11fa10a4d91d0fb28c28d150fd18e5685889925cf50f50ad25c1149b0d928c26c850ad29c2b46e9421f233453a06708488cd14e3d42c49721240c204319324782348111221a5086695a06d3548292214e2451509115a7e8708752d4ab)
(k 9 27 0x891de1de468508891966e8e70cd11a308244f92022e483a1a1d43ec469621467e88f028c851422645919639c1646591218a076509071323bc44a1614232c7503a90d09c7a8ef04a0e43089087646429c4d8ad40422523027134798e90c41844b86a8f21ba5a8852c41621d87509b2d423c1d1de45c629b219a3542691920a2426e89b0f520a919170428762246c9233f43e46708c9227488a6881d8cd0cd4348387d2028183546e9122d43c88f09125c348869361fa428538fa1de3345a87d9ba4c83e8b518a45c32503284206488850f2284ab0891622ac2c48511e25d1d18c1f66a8519fa40c8f88188d3d44850509b12629d1d0851228a85687d91246c4886e9421423cc8a91b2c4284d90cf40c18ce743429c8191e1a226c344b115a8385088e8dd29c474ab22a11a668971461aa5888f3bc6d2d46e8e91ea3c46a8e10a3404889051fa4548e8f90c21ea9086883b1f40fc488c116a3440f8bf11e538990568bf0ecc30d10d10ec869f607d4846e8f921a244668888d91322847096a3184489112e6f88690504623a2d8d90d9374348fd16a1be5685690d28446c309ea1b225c488e932d170a11362645383ea2e13226c8c8ea2466684b8991425a8518cd37d0320447418cdd11a4448c87d0731093548899a45c7e86a8ea11a2e4509190fa374850d52b419c8e847a123f46c8f12d40ea3087c90718c6e9191de82952061a464c88d12121e4142150d26c2648f0991ba4146a8f322e3a48388aa4611a8f91108d46c3694213631448a3a112334235051621d4a91fa13621a848ff1c24147e8b911521447c7e9ea2362047aa3a1361de7d9ba5184688f22238c23d1d2422243d4cf10e2a4484a105b264ad10d0894746e87d8de142878549fe1123f8ef04299641c8d91a3f41b4ad2acc7))))))
(br 105
(br 111
(k 8 23 0x16a52a364248f9131051ea9098209f4147b07b4342944f87b4442d44f8a509f3c47183521a17a3da3a14a4b86d86d982434c309f14e25c568ed46429c528da16a8b845ca517c25cff09508912a5e8db1133a4224b90e922c0ec4594e40c3b99e19e2246090321c2543ec890261dc5488b0fb27c4351704f9261dc4590d14e4450b3742427d8738f528c28cb507f1125283d4a52fc2345a90314a539f209327c5391f11f28c568569ce13228cf522212639c8f92e12a81a2a14a4744b84593e42c27c35c8b0ee538e611a2645389713e15c2351d09f29447c448a91ea46c4b9033543d45e95a15a2245390339cb3)
(br 116
(k 9 21 0x1fa184488f52267e8ad1aa1dc6e8cf1263d51d0489fa25d1f0fd0932446d11d1666688b8a50a920a8f90d11f22e4051d11d44c569e21521228f8fd2262b47a8a14642b445ca51da3346e8f944447c5293e47c7305145c829071e210d47d130a520a2f83d09515a3d4a1089a3e6e84886d0a51223746a8e641c2f9130f514256a320db1525d8f34440a41e9050fa2546ea3a1322a44a90d35c2946788f21d090839092266a85d0fa4147e8f50a93742c44c99e1ea47cd708f0be27c8f94a0da1f43a85514a38d173642c4548990ea142569051fa1b232c498a12326e87c99a09718c39c6d0ee36c45a3e14225cf506d2cc3048f8e727c39c8f9461861f4258870e11964648f23e4a88f83e8a945c7c90d35d1508c8f911e528c707f23e838529ce1f41f48fa2e10e10e529171ae5f86f0b317c224508f519a47c4c93e8183e87a87d28c284a51054742948e8b322e4a8548a523c28493105152294588fd21c204730a52641cc458a91fa5683d4528e64fa1e21a2245686d10d31c5289f09f17c3d82a4389da3446490d1f232c888d923c18e2e89515222c7c91345423c8189f3341b2608f9414b5)
(br 122
(k 7 24 0x3e9421423487120641c368810a32345985090e2144848f8cd22446c8a92a0b323e5088125c4848b11f24225d190439424548f0b311a114709321462344ca3a07d9128d91f0db474718f90fe4f8458429123648e88191f27ca50429423ec5288d912234a70c113e49876863a1211245845a420be44c458a11fc17ccd0b325cad)
(br 113
(k 8 20 0x659da2f4378ad1aa0ad29c51a2a2062947f1fa4141f48a88d1da17c56a3619e284468910fe24c56a1a15224c52a2215a7f819c8d06b2fc234ff1173741427f86e142638b51fa142568438d71c21cc48a1a14229c828911fd210a10a34345c89320625446cad0933f4828a547c22e3448694629c5888714a15a318488871fe35c9320a8e8318a118e40c4a9011524787f91f0cf25417ca91fa2945384891e1fd1902992a14a8b8ff0b23b43e8768fd12a0f4c70329ba54850a1a11e6892e15228c3082f8aa31c35c3e90a1fc1fc5491d37423e8a8fd1cc2a45892e1463f45e91d2949f)
(br 115
(k 8 17 0xd72022cc43cb910f29c43ca104aa3a414d112a47cc121e454838f90fd2947f0b307f28c5282f14e868838d123236c658688d61328091e0fe14a1788d9fa22a7887691e5684786b9b22ec808f623e23c568d70fe4988087d21a2244789505510a1cc7087d3446586a94a1b25993e14e27c6887e95a15a29c8191e2c44149914611f2245892a14627d0108f4346f0930fa23c4f84f9ae0ed354569422cc214339012344346887f2945f0a10650a91428a89920a6b87c9721326584495a0c628d0710b2ccff)
(br 121
(k 8 18 0x12e2548387f858a0e254cd22e1a24284488b9f641c43cd919e5e91f0891f233cb50210838ea6890510a47d0d464852c48f8cb1ae33c508b514e0cb2c51d17220e6c94a1171e243414c50a423fcd108516a2545b10f10a2d4828e26e84750f20e22e0dcdd0213342a43e88e86e7f844a3e1f25a8954544542d4a721a2c4669050a1374414950a547447c6792e1427f88f8a727c630ff12e29c4f8c33f40465386f1fa21e5c85a9f63446588d8c32fc6b88e9fe4383f4530ca2e4034869011fa374638ff3440d63988b12224c3fa3232c2a4bf0a941c8f)
(br 118
(k 9 23 0x2c452a0611e808a71662064a8ad23235c4246b8cd23a0732350123222a4a84391d2950b085a3614a6b8f9206304d105f08f16a3487320a474439ba02d0dd10d2844936c435150f142c294f90fd22246c858e61423c5030e109135c5a8a50fa40c3b0b331d170826e8868961546691922a2cc7c85099e0d62c4a50cf1328e88688d90d2951704108d1ac588be1f23545290d1f430cc70ad162254868599174749106f11e12a4f9ae28c23c6790e7d8398808dd1426a82f4ad142868869ae4143ec7c8c146c2fc568fb0fa35c8f04a8991526e98e0a51cc608dd21a688508db2363ecb343c0e64444916a1aa3c8398b50dc19c1f1521842cc910bf16a4582845f94a1d4971030ad33c5a87722225c5511f15a2d44ba2a2222066791924246c2546e8ad1428f80fa2e3f8568d114e7e88190d10d344478a715a103354868a5284152529668784f84f966166528f90f613e479ae8985e8434b522a5088d12224c7c89703ea2a3e4a908f98e44c2fc6323a27cad10515a21cb30b33f442c374d928cff)
(k 9 23 0x4345c8cf22a3f46388590135c3984285894224c5e88e90914267a1e1861866a90110b3345e88799e35d1f23211e24c4c8a11ae8888e886972202438731ae425170fb14e2a451a0e1fa1dc8888090a28483a2609f1fc4c87512633c8090d14e8284285c84294e2b4608359011626886a94209916c2e48517a28431c7706b44c2547d10e6e85688514a29cfd3ec8d9b632444cd908521e444838204638fa454478710b5162868d524214a8586b90d1942d5010d721a448a736423a518b50d929c364538b12a4214db37419e2c4852324544f91112632cfb10f0be4543f9191aa25424cbf17229c7da367c8528a114e27d030568a93748c905236484598d70dd28c3ec6b8cd2321cc9f0dd15a7e8bb2067f828d130b33fc2e4890e22545088495a3441d4358fd1a223e4487f1262c45d8a721e414dd0a112e24c828d513e8c85691b17e1ac5888720a14a87a1a07b434228c313e2b4db0a716a0ae508450f625c4c87f8b527c2d46696221e1d44a946808618890752b43747e901114828808fe1ec2b45099e152112599aa16620250a1a10a1fcb11192061dc828b11863f4838ad29c23c8b9111fe33c4a90524c40447c791622a45193e7d8374b10fe2064484299e1fa214a71b217e3fc9f0ff24cf938428445c8f8b321641c6121a4547c86e882a2e36c374652022e4868a11aa294d905f2223fc4790510b27c2a45090b14a8f8ea14622a3848592a2e44b89113223e114a51fc47c2a50b0c21d445c5c9b2454255011ac3ec284dd0a12cc284a50dd1424a8458992e4cf0ff23610e7d91724233c5f90719a4988892122e4342b8c923a216358610bb45416c508cb1fc4284f926568258db2160d64148d90a1ae6886907309621c668ee1f66188b9b21aa3349329cf1))))))))
(br 141
(br 118
(k 9 29 0x8b8df23e538ef1a23145a8e31013242e4f50bb0fe5098205516a314c10c140c5e8f50a27d8d7026d0f0bb1522a8b514238cc10a219c3047f0d412247c28c8d0ea2a47a8b5304568861722226292121235c688f521a3686089915217c3047d15a254e71fe1562a45689b12a144fd0f51822425086511a3248086296a4341c4858df1ea45c73956099484fb224234488629122844a8f51ec224368cd21238c5485116a1ed190c91f62ac7f84f90d0be7382aa1e222289190a90c23d91e18e0e6448f11ce112668bb32c07747c3a8b511a6084c8ca1467a90d23226c71895196828124368913bc8189516a2a424437cb50d68684a8d11523f8255033f41e41ac3c8e61fc4f87b0ce5e86c85f23e37c3a8c50911fa2b86b0d919c2445e8571fc87a420e324210cdb12a1ad170670fe5894a0398da43cc104f9823f84a9160da668234c117607a3349921e5182d8a12441a28c9521a24741b50d3643c46c99606d364254a31221fd030bd09a0f43e8551963543a98e13e26c548ab14e7ea0e0fe1b43c4db12221c4a83386d1166682f9462321ec7f9521422a4489b21f643c8c89520a6396612a2b445c4a91a1aa4885696a16a0fe3183ca2e21ca50cd0c621c9b08729c2242949116a234ab11723e0e2328b512a5184a8b11522d43891e7c8868ab0b946431c6da0e28436cad0ad0ee31c548a338c0ee8c9de1b215a5d8c719a658378ff1de1fc549ae15a2ac6b89537c19a8c9ea1fa2246086d2d40e241d1f0f52548b8ff1960de6b832d193bc32c6a8fe7d8284630f62c4e70539fe2a46d86f16645c1947f1be828568a91963844c83f9622d45091e8a85e85b0b1134324690713d4818cb0d131c8b8819fe0ca1f4e70753541e4a10ff2d44045086b16a19a648f31ea28ce109f0f22d4db11f11f39cdf11f142194b311114a2845e8f50fa8782a4c30e73444f89b1ea2d50504d0ea2947a8a141c97)
(br 115
(k 9 28 0x3c4df1e437c78a420f43c4730df4541f43f9070e62944aa063f44543686322642829c8511207a5088f93237c3e8398df10a5283b89f1f240c2d8e31124a87a8fd23a5583ca1e0fa254931152c4c10851362844a86d12618a3f8ce10a1a24f88107f2948791521210a7e8529e221e6f84493621e5689516232c8b05e8fe4547186a94e19c8789306d0ce848339051166c88289f37c1f4448ad186254fd16254810cc52420ce2685712623e1fa3389f22a0388a8260ac1b44986e13e358339120f326c7f88e9520863c9be10a2245688f12a484548449362ac8b1030f226c858ab186414a71152c427c4789323e136538891628799a18c951c23645e83b0ee22c648d715a0e28e90f12115241c7c8e3099254508ad1041b4170661162224a8d91c63583b83f0de4742550f1fe6683f8ff40c4544588e8f21acef06ca1a58852895142264889b612a26c3650d1ea1dc50a0a1ec40c77915162499761111f64783e9823f48e88f93e4342388f91248c2a41f4a124248c7f8fd17c47c568863e43ec47c9f1ec47cab11f12a4d88f8951dc47c608a911623a3c9de19a2c4548bb43cc711f0d90f2528c721e41c7f85097a22a3e94615a32c4d89090d47c17c9309b1963e454a2a126254fb0cd41c42cef0ad21a354b107d10a0fa549c62465d82a87d28c97)
(br 113
(k 8 18 0x10c5a8a91361361367e8a91426081b87f10a2884fa0a1427a83e91716a1445694e15a434434b50934744848f11d2c47a9051192a42b44294e7c81f51f22e35c4f8ef28c37c3c8638fd2d42fc5a90a3bc2fc8f8f513e3bca30e12a415428cf50a90b67e8853043bc6f91f11e242469763d86c89103e87a1fca31522d407c488a916a7e82d82f89f4648509107a2d4df294284fd0f24349b0fb2443b8810ad23c464a920624c18e2a44327c2a44f9de36c1943e8a115a5383e8a11de51a2a0371e4488a907d0aa518488e617a4143a98e234528538a314a4044f8fe8385187f11e27c6f8fb0df0fa8e8779fa0fd30c308fb1be8f82947d2d4152528911362025a8f513497)
(br 111
(k 8 20 0x123254528ef05a9c212a2d4529e61225682b9f622a3bc6d1152351f03920a2443b91523a7c82950d11a11a828b33c4354ff10105f15a868bb1a414a26c4ca3e5388e8cd0fa254468a516a4347b1aa424649053ec224ff0a7344315210bb384304918a51e24588f882a2a6d88a9560ff16c3ec752cc13e224fb14e8188a8a73cc3448a9f25e88f8d50f10a93bc6d2021de4544d09b3143a86287545c3444d94a14a27c4c96a1360d67891a14a3e84d8a711544cff364404458808d927c7f8891f2454234b51222cc294ab0ff25c2345d8cd0862943088a98a4da2209f2948c82048729c55817c7f11a334990bb0fe4a84a89f31c48c6292e7a8598f523e27c6388f92a3e44349b0951665f85a8f52b417cd107d15a344264f512a8b87d91f16a538264790bd31c4b8a93bc93)
(br 112
(k 8 21 0x11f20a608f924225c5187d17a628a906d17a3bc6897612e8084050504f911414c52d45686287d8ea1f282887a4213627d031051842028289f24c314499e613e1767c8d62421d4890a541ccd0bd13e3fc268ef07a1b428c7d15a6a86288299a2426b8bd1012d4898ef036a0e6a9b218a5883987f2063bc1b4fb12e20e26c2f8919de6685d9220e2214f31211e648cc7091212364638973e43643f89318a22c4c9e286828cff0ff44c404db0f32543cc9b20e28420a6d8bf2263fc518559b22a4609720b94046a8cd1761e662a061fe5988084c9fe45ccb07d11e45c2a51f21a2f4f90891322a4464558fa7788f83f93e1b47f891a1a3bcd74543c48a8850b10aa4542fc85304184264850ce6c85d84f9b23684089f22c264688fb28c3049715a7a8648a912e27c4a89106b8de528288ff2b4484568bd14a4d84989f2d4fd)
(br 109
(k 7 18 0x608e61e408660a061fa4883045b0f27788b8fe19c1e48b0a51e60ce7788d1162accd0cd21240c444f925c4647c8a11b248c888ab2ec3042fa0a13e1ae779460be2b45f8d717a32cb50ad16a6382f8cd1b22144586ba2a156638bf1462b4f50792022c43f91f1762b4638a31e687847cad0f221417c3c9821fc2f46a8ad4544549116a1de47c598d71ea5184c8ab1721e48789f14a13e8a9b20f23bc8f89929cf1)
(k 9 22 0x6685aa027f91722628c3cd0f05b10a7d8414cb2ec1f642986196838839420bb31425c9314a284294bd3bc3141d462a161fc44886a022c45d8fb40c42c588f309717c618fb12628cf504c8ad404c70a519a10a659030a53045085689f20e2ac5098e1233fc9714621e32c54854986284254c112228c244bf14a1f6245130b342c2ed033c422c8991d21e16c2f44899a21624d030ce1266388592e1a21bc458b12a447c7a946779aa0ce10a1b4538b61ea458791150be5d8378ff13e7d87a88522a3985d8528be4547d8609fa40c3c8ff1fc4548495224445c3986b12a1fcb505f1f63fca311f43c22a43c5d8f214e294488993344551309121c2946b14622a549de13e29cf30f228c438ab12a1469098a2a4598819a216a3a88f9de1ac2044a8a9091434778d12ec324484f31863fc8285a8a313e294d11668082a4ef45411a8891d07730d170909863544f942789ae17e116668c11460a532c538a12ec29c858a915626c22c3398628c3fc819767c841c2ed0f15618a7f9ea1fe658fd31c214158a122a234d70ab14231c2f90f14a1f48b8828a327c2947a91e12631c5590b40414e1589b0be8f8809172d4589e609948c878750991f41f4b10d12a443c6292215227c5189b1ae4683e8d12941b4468991220da8a8fd2ac1f46a90d284ef0d10208de3987a8b62224c8398c20be5a8428bd21e1cc468990dc214798ce0b627c7f9071e644cc307922c17ca31110ee234519760913fc658689322a45a97e0f20be4689914e24c549de13e19c548a50c645c41c52a060f2458a32e43544c8b30da294a13c4d9)))))))
(br 111
(br 89
(k 7 19 0xef44c918c315a4582b48791648c6b0a51ea3846688609122c618a50aa798ab1b617c3d9011050fb23443d192063c439849a021b645c808be60831452a261cc568489e20da8c8ce1162344c8a93fc1a2528751fe2244c8ad1ba2347da120ee4743e87d93e3541784648f9fa43c8497e0fe4487f95a3c86185b2061863d84694a474358ab13e354d7)
(br 61
(k 7 18 0x182308a938c4b871936226518899762123ec551fe1c612c12d1321e8b8ab1092426d85a89b1523fcc310915626c304431fe8184a8ab22a28c628a712625c7fa461822a455a161232545385a936454558970bb0723b46294a12e26c529ce3381884a84a90a39c6288e8d218a499fa0b44044d1151b418c18d131c639c7c9172065e8559b215245cdd0631034046c91508631ccd1e41e41e50314638c1ad1312310c40cdb22e4249f)
(br 145
(k 8 21 0xa72ec2509455a160bc2184845387722ccf06782231812a060b922c7f02545c33c5d8a512a2b45590b0861c88f9de15a10a538391ac0ce1c89538c22c23521081132234a70992d4264ab086932438868ab2442351115228cd90d90f52544c8e314e22c61086916678e71ba3fc8488b0d136c8187f9b2908548a34447783390938c3043c95613215255a3e152859120ef2648186308b2942d43694e3741e65385e44411a528fa1162d4951461327f98a11d3d44a8bd11212a458e30891dc2347a8772b43fc22c991ae428b511f28c818234a739c47d114543a4628d11120e6458739f638c22cad0671827a822cf120a21c71a1a0be7f86291d19e8c92e1b23ec358bb0763143ec7a8ab224858408f11840aa7d8ee12e1dc53a2a1527782ad1f1c63bcc7095152819260a71f6458c30f222422cd908b20639cdb0e742c7a87d92638c9f)
(br 79
(k 6 15 0xb0a207c868ff116454454890c11b47186080b3743ec6092e11640c718a312e2a84d8fb1123c84d90311624c718f3089a1e6d87f9ce2183c88b1362d4a5)
(br 75
(k 6 14 0x14a33c21c670e60ce6184487330430c4d85516c3044d89618219c6b044d2119e339b610d22637461a42458339091f21cc668b918630445a160ce26c719131167f845a2a24238519)
(br 103
(k 8 18 0x1d8770c61368f8ff21e12c1e4a311f22c26d1711340c1164d8a70ee40c56a160f342c6b09b15a28c4a97620622c4a9561a228c3c4a710d2d429cf518e1365585a91214a4645388795640cb90819a23d49511914a26c4698a2322263c95a6d8568899362ac932544585908547c8988111f0c4ad1a24647a91310e3fc630ff0ec2951118e13429c568811dc29c5b11d1132b48a9111f23fcbd06724c819f611f28c8c89316a2065384890b22a47cab14a0f2156338b52041ac950a71dce3)
(br 47
(k 7 19 0x7945c7f9563e4498c314a0f21ae858e71fe5d83c91544c454528621527192111f242295030791e24449089b1566e8f31ea3ec0da1d25a8753b44291912a12a5e8898b53746285c8ab18a668549aa1567a84d8ab454c10558c30bc454908953741b65a8b61123b48c952152528ce15a28c3ec8191729509)
(br 33
(k 8 18 0x10b04926c458bb1b610226cab07510a314828a223a3c46a9f612a8684689538c3b46290d1b41d48f89516a3544685590342c3d4ad0b515649a2a09b3243ecab16a136878ed10f1f64545585e16a5491206e44c4d90d044936235150a71cc819ce0ef3ec4d9170fb1366088b1031f62d47695609616c459e60b64743a82f36ca51131e4609111ce7d85397242c348538a32426685184b1ac42c731562262ac8b09915641419d1726c112458ef09b45c5484d8ee6b84c88e936849ba09b16a8f88a9f62a4568e92a48491521643c8b8b519a374891de08547cf51da0a61542da0220638c21c810ee2a44a86b09515a6d8922161a50d06b17a4347d8e90810ba255150bcf906716a31c818851052a429c518f2152448568f91ba8484689922cff)
(k 9 20 0x10b1f626c5584a8a92163fc8a97636c3fc619f21220c2908d91520c844d15112288548ab0d4374448da1b630c898ef0e652866a063385287d8e323e7c919089454858512061b428cdd4243bc3747185a47c6d8f10a20925587f8d906a314810db2e4136558f11fe3e5150353543ec8587d9ba36842cab22e47c890f11da3148094a112295031e440c294ab2261126a8899763c47f88991123e4242352122e4646a91d1e26d89098621e40c8986a2267983c89b043c899b65687f1e628a2a42c2ac5391d1e66e91616a4447a8d520a628b91c63447a86aa3245c8984d8ab14e6e90b08d405210a723238c3e90b2024448b91340c2448b82d12144ced0ab2062a4538bd1d28e87a8d514a3748b91316a1f44688297a47476a1e1322950910522e30c469130a94448083c8c74743a45388d17a8c9093c426c0b42496a29d153040fa2123986f0da154bb07f0ac31c8a90916c26c4b0bb1ac558608b5146154db1211b61768e8931fe1e66e9150a914e7189b05d0e6558ce10f36c464f313621e0a25698622e7f9160953bc2a851a2e36c179192123fc19c7742c42c6d8ab0e61542589b0a51191448b40c0b)))))))))
(br 129
(br 69
(k 9 22 0x528ef03730428cc521e608a317a2a4244d53ec12cc91720b13bcd1012c373bccd08386e3bcbb1070d21f45c8f523e43cbf22e0fe12c829b619234418ce11762fc1e28f9b68984787f12e3c420a258cd0dc708db1a2798868ef0ef194788810f52e46a86c93e20e47cbf0e91c27387c91f3cc9b0370fe0ce4d8972421368784d9221767e84a8993c45491732c1f6304768fd1e49185120a3c47a91933c27c33d1f0cd39c7790f22e3c47e8688cd17e3d48f85f9963a45890519216243c558c919e414f302b1fa33c7aa0e16273867a2e6c83f4cb1ce33c9722611347c2185719e6d8338e11d23b47a9071de2447e86d226608e6132162778e11e63f4548748a93242c4d112e0861b43545fa462243bc589ce1627c8c93645d8538a3132344558971766784c89b32c19a4c8a91363d4f13fc484428a723a1ea314529b214a4890d07f28c35486a2a3c45487c8f31d2444838bf1ce4347d9152423c42944f8fe6685987f13e28c779fa11329c4c8a51523387d88923e43c7086a88e3f43b8cf2ecd7)
(br 51
(k 8 21 0xbf0ca1341951f06a1143b45d09b2544286a83c9da5285e82e83a1543289509a13623e5e9da465150a50ba8284a893112294428d509b1327a8398511367684da0a6685d87a9b2304888a922a136284ed0a53340850517a3681989509a1bc0cd171461ea778768ba2f428c4c97e6483eca10611946d8828664645f8c91f424c4a85287792a4d9fa09b1462a43697a1da2f43692a246668768432941f63d8611f4870951b21742044a9171fe7e85089b1f41f47305d12a134f10b32141767695228c63a2614a314424951fe0f6328850f51fa3a4768fa17a3245d25c0824c8ff1ae2c4084a10f111f3642a946246498348730fa4b82a8cd0da43a1a112264588d519a10e4a9131b62263fc3e9461321ce4a8e32ac2244a85f23e12a43d231fe3445886d26c03a5e8fd29d1d)
(br 60
(k 9 22 0x3c48a84b84a29425cbd11f1f425c430e616c3687f05e8d522a1b63e8e318a1361f51d2ed210a517a47c2ec9706e1b44a88542417c2947f23a454788973b424d0f1fa0fd1a219485071a3a3f4c50fd134344319da1422947e8da142424598c53543147f8d52463e45888b94a3f47d04795625c6889913e5e9b212e294628bd22a3548786a8509da27c688bd3647e9de1aa294628e11051da4745b088856218688e6454222778db1f238c972443443f8990fa29c10d1521214e7e87f8e71f22fc678d71e229c5b04321e1fcfb0a517629cdb04323e0c512c2f9051fc2ed153b410c2d86d2322447e8d53bc47c5e8ed1de27c598d11023999a09a4542f43712a3147885e8b629410c2690a0e60e64285b21e8e8428ba23a3e8588a718a3646d05c8da1cc789210867688e8ed0be0da478f12ec1a226453a1e3ec5d87d8a71a21587333401c4d8a722a0ac3e85386e7e98210133c7d8d10733841cc409b62026b87e9c65a83bc8f9aa1e26289509919e5e85e9c617a708b50951a226c5c91716a156628e320e7683ec9f1567e817267a3a17c8787d11e8084290f0fa23c368fd39c1265888f95627ccd0c11aa3f48e88f1c66d828447a222647e8b51aa3f88b8e72ccc7)
(k 9 24 0xe91b47c81f18a0ac828f505b0dc17cd90cd14e488708a32ec1b20ac7d8b11ea24c808b644d0f10a0ab11e3547185d0fa17a7a8a32ec2a891484414b50d7085484518b54741422950f0b123e518369520d51b4912262d4ed1051da3541b49b23a3d4898a912223a2a88990a2d4c70e109621c488a903d1ea5183705f1c22d84ca3a07a9f663a260c216c4293633428c1f45b35d1505b0d214e154a91321845a88e8ed1f6518853c413621c3d112154879150c212229c7985f10e48c8a89b16c0f8c70a70b61b8259012d427d133f445c0f41b45516a768449fa1943a87d0ed13e33c2f88098e1d4bd10a12141c428fd3543f42a86d3d41f47689b05f2d51d05390a204738539523f43aa0a1a239c678ef1b63b45589b20218a17d213347303104918c6d8b31a218a498cf2163c420a17c33ca11b610a719b23f83f8b335422e2486e0ac1a22e8450aa41c4a82e94a48c44c528e71a236cbd0951a23e84da3a5183e4678925a83e86d9422944c8a30b52548a86116c28c1b98208f24c3087516222414e2d82248c7f8e31f24542b82b9465482f8538b114a284434890f921a5a8d13646a8f116641c05647c6d2163542b85f1c60b517c55304678971cc314658d51da39c4a84a8f618248c7c96a16a2644a9360fe3a4738873ec2545a871113284db073095484388872244845886d3d43b42846d2ccc709712a294788c107b1f2434b50aa0aa5185187d4541fe2a9521840f417c6114a1f47f2ec14a2164c8610e22247306e2d41fe2d8a51de33cbb22a01a0fb1fe0f90a3f81595266a1213e4847791310e1524a8db08533c2166c8bb1745a827ca90cf214488c706e3f48a8b50851de2d52130416c3999a10a27c23a1748519a31c3085b22a608a912e2d47ea3e06d90a6089908519a488a916a5f87684d2421547e91511e2d50f04f85d20e3fc749b231c6691f1fc43))))
(br 135
(br 81
(k 7 16 0x768ff19e404405171621621dcfb0451da3ec808ce1ae33c8918245d23156086798fb2262ec548fd4543048496622e3bc3b4b319e1fe44891a022a8738379823848485536c1fc5893e13635c7d9232264245a8ff0ff3c4548b122c44c458c10db116448908ae112358509622ec3d459895424c7)
(br 96
(k 8 20 0xce7692e2c4448931b248c930ce35c16ca71122c46c9860973ec45c778b11d23645b1268588987098625c5c9360b60ce778e90d742c3ec432cc16c7d8d908644c59a0e1265f8618670688ce424b308642ce71561f21363a43592e1da2d8e712611719c499c229c184d90a711225c6c9a2798858970588b67d9231262ac18d1333c3441569086d3bc449150b12042c4a912a10e2047d8b112a8b86b8484d7204788ef156318528d713621c738ee5d89184b99e19c7390b0738a125ced1b213e30830c9722425c3396214a5d9b6176354598e91721567084d91d17a3b4cf1ba19e1e2214d10f1384559e62fc27c558a536c2a4528b314e6b8349ce0f135c428e71e608e174dd1a23d42545c9c26183c83e8566c9161f245c6d91924233c9187693624c184ab03099e898768fb19e2e45089b0dd24c1c2448ed3d477a2a1ce37439c932cc2ccb10610bd4546e8d51ea6c85889f08925c5a8ab404c7)
(br 132
(k 8 19 0xe618427c3b8db1e648c598309f6043092338618db1cc7f8dd2424486d86d9863bc569626699a15c6a86111e10c4287316636c414f31fc0f4448b11fe4580347f0ce0641584310d14a154bb0bb1843d42a86d08a1fc3c8e60ff1661b48e8e64285d82290a458d536424c5d8b11e615c459520ff4145286d1522544284687920a6a8548a715a2cc339fa4885d8fd1124045992e12e1263bc3b46b14e3c86108619e29c2b4611cc1ccbb0fe0fe21a338bb2440564b95222cf102d0ae22e708dd07635c2488f1b227c6d8339e25a84b89f1620945a8990b52a424c7a8b116a368ad0a915405a448f30d624c9502b9526a83d8b12ccc7)
(br 93
(k 7 18 0x373a42449510526c358a51ea10a3982d4a91326b8748ef1ce4150b0e93fc1327d8ba0ff31c6b8ef44c3fc778dd1ce174c30d910a1b4398612c48b10e1132b46b8a11ba3bc2a88f10e6d83b40d0828fe748621fc6a8434546e8ef08b3f47882506d9161e8cd1b21245485b0e61541f)
(br 60
(k 8 19 0x5982cccd1c20ce2acf111625ccf07c89f3345a9861c24b88520a6e8cf1aa454908911162d4cb0ed0cd3c4d70f11a21f4374689f245c2c4fb0f91fc5a85a9da16a459b611f1964043489320e669212262ac459de1f63bc398ff1ae2d41da5a9161da3ec7f2a41961ec498589b642c36cab3349088b39c2a4738db08637410b36c672023b44f8b30433bccd10a0fe3fcb51167e83284522e254194cf0249aa384b10d519a254890571aa7e8768890c212a7e873152484550619da2cc659174143f4b505508f1947e8b524cc703b4654541a9050aa354508338da1222c44c8fa15635c7f88b1f242877889202528558db2f424c4f90b0d5244529fa2d4d9)
(k 9 29 0xed1260924486d9b2404cd07a112158488c61da2d8668428e6588668ed2cc1da488dd0913445e8951f212a6d8fe0ee18c428589b62cc7d87f4540872e4558569aa2cc768f50ed2c4cd18417a2c4cd0db16c4a8d10fb2143b4b30e90f43f8da16618c5892e0733343d50d0ae0f48a8612223544b9133bc21517085484670d514a0ca128550da234808f50e1156428dd22c1f636c7991f1de1da5983090148c7f8599b245c908ce14a458860dd22c3cce119a484768708e935c1163288f1563f87488b9ba3446b8e119c124558970aa2c4409b6364b509722d0d1f23bc8b83d06e29c0981f04a0ac2486d24224c308cd12209a2168b8931de1ac598769161325391519c4283342688b19c2182507a184488e6122334334249660943686113e15a8b8fe0ad22c5503f84c9162e4508810e6338b51226c9e20d116c788e11f6204398890671841cc3c48b14a6c87f96a11222c7f10a0932ac568a70ab36422ca50370a65a92216645c6191311648c973f414e458891262c41585b0fe454398cd02345e8dd0948b3647e95208b1561167991333c708dd1de12a4984c88b39c19cdb08a8dd1b61cc6709a15c788fd1aa10c2648b1de1b4358a91541221b4679162f4338e70f32cc8f89313610ced08b1e633c778b11da47c9187b1260e221cdb0911fa19cfb08b2cc8905089919c8288b04a1e6284f508b1ba5e8588a919419cd53641aa2b48fa2a0aa908459b20b61e8398fb3341562b4448994546112e23e5a8b1404c7))))))
(br 69
(k 9 24 0x1ba4147c8ed0ef3547f836c768c51c22e4688e93047f87987723e3bc1b91510b23e1a43b8ce669220838bf1f68a88d1ce3748299a6588a8549c222e6d8e91de152738ed25c4147c87d1123bc888fd1da152688b90dd25c2e4e10a93a46290d2026c8888e711120a3a4809072163b47e8db36412455a2e4748685ea2a304a30970da234768d11ba11e0dc3388d2a4234ad1fa28c8c9010d94348a83547f946454569191d266a120ff3a43a4f322a38411e669f610932c7d8771567687d91521a3a4d70731022acdb0f31f61dc8f8e917a6096a15228c5e87c8a33cc3ec798d519e3b87c9ce22e4b8d10451466c85e8f322639c6c9b64343fccb1de788799152263f4f50dd23e908910d7454484f511f22e708e91aa7d8374cd1d23d50b18622a6586691536c23e8a8d744c3d5070db10b17a6a88f0cf4347aa121564243349722a7786e8f918a344869011ea3a419d093640fc136378d5484434ef0ef2ac8a9ce16222a4d86c8e71ea538a91567f8778269f630c39cdb06942c1b42490d22a474770c515a37486a221526584b86744c7a83c8a5152264d93c435c7d86f11e2223f86ba3e1b6399071ce15a778cb1fe30cfd2ec2cc4784b89b08522a4c8a3156242599fe1fe2ec6c8cf22e3d4869e20ad11e8b89b1ba3d4db03a4789aa918dd1561228287a8dd455070454519fe918788e122e6586e9861c23e47a99e20e6da3e13623c5991f3f415a838708f51d27f87f83590a4445d9ba0de2b44789f1213d4799b68982e4db1fe3d4208cf0aa0ab132918b90aa6e8f309512c4f8d50f314627c7d0658fa224e912105225c9b07d1621dc2589b1ea76832c5e90d1aa8a9227d84a8b11321f62684c8b121a4645b22623e348388991dc3ccf51b22420ee44515244ef0b314613e658669f615a3ec6f24215a6d8f31560d51fa4a8ad3bc27c5891e11e2547f39cc7)
(br 60
(br 99
(k 8 17 0x45c2d5131ce1fa27c678e31b639c7c9f61ba7f81fcfb334838ef1b21c617a6e87e88939c588d922e20e708465071ce7682d4cf15a37447a021073ec5d9231fa384519fe16a2b4549f208a3143a91323241c7e8ad0aa254ef0e72cd090fb0e68290919645c898e11aa3651f07ea3e44c47c5e8fe7387091e23a196768fd1b22b4ff08b99e23c739b615a3746a8f941c0f428c970e63f44a8a93bd210cd11741446441d1f13236c619233742544d9fa1ba3f4ad10719e47c47cfb3b42b48391e0f93748289515a4448c90119a3f4ef0b32022ec678359c636c26c7791f48d1d11911924c6c8f927cf1)
(k 9 22 0x768e31213ec7c8ff1de0dc36c7f8e310b1fe32c718e63ecb50718e68481f28a98236c739072023bc908cd10c7887f83ba122d40ee3f86d1f62d4270b52a439cdb0c51051ba7d8f920260839cdb05f15a33c7712a3fd1510920e3ec424e733422a424db1a2254549da1b61f6368c50ad1dc2a8ff19a42409d153c43848487f9e21e26c83fc7f39c254ed1b63181f82f0f10da8f88e9fe1fe3f87891e1e284a2e15a41c888950aa294548c120a334849de5d86d9011ba41c404e30cf3fc374e10ff1e2738629153e43ec7f8e74243c4808ff21638c738718e736c7c9760e70ac7187d9825482950715a354475113bc2ec8887d9e242c8991d23e364304a90bb454ed0f11f64545d99a4b87187f03f9c612a6a9151021c24788a8a73fcbb1de14a2848c8a71da254f10789112422b42b10a2d43f9521da23a6c9221e21b23f91533411e1fc669762468a8373045b1b270a423e42486d16a414bb0b5374454cb0e33b41da2b52119e7885a8cb1fc294d502c9151b65d8914443fca90db0fe2d42ec570572a43b43f9c63c5090ed0e741433cfb07f3e4778cd1e26081f4249761b43c51d15a21232c709ba1c65485999a4b83bc7f83b8db1246791f2ec3b4b519a1fe6c8971cc670d50810fe5a91713e2cc3ecdb0a513e36c730771662146d8cd10c778f11b27e8778cf0ed20e4140c82550709f3ed150c53e4c10dd4047f801c3f8972ec2ba121fe23a718bb2d413e8884f8fa2f46d83e9661dc7f9fa1da4446a8270ee2cc778598db1de6e81b8ff3f448c9f3c4a3))
(br 51
(br 108
(k 8 23 0x2268a8768c2769aa638ef1e63e48295222a868c11b618e4287799a0428be3b4c70ab1a217c76952334588971cc28c7787e18e1ba5189b1da1fe658519e642c6d88292e2cd1f11f0c723e8a84551f39c6d8d711f07c3fc3f054a2a779761113fc2645f0c23cc6088512e07a9ba434bb1e64051f11f11a3fc869469084c8ab0e642c3b44c97628ccf0a513628454854946378468438e92a4fd0a320a434809151fa5f8429171de42c8f863932294668ed1fa28cf106393608912e4d8bf48c598a70c728452a1210a03e5d87c91a2fc5282f87d4542ecfd1ba3c47f)
(k 9 20 0x678fd3ec658608de1822f8849b60c27188499e3bd212ec0ef25cc124425cbf0849de23e3187716645c5885d86f0be23e848f317e3bd212a412e7d8ef216668908799fa0892267e8ed2023cc4847e98223e5d8c938c43484a161b63b48f99a0be15638d1f3ecb5030ce71b67e89122624644c6d9052165a9170cd2161565d8cf1b66088b92115236c599f619e79838cb522e51851a123f87187187ea165a8db1e639c4047c90a2fc5485d9de1c6434910ef28c4b8cd1cc28c28d171b618c1c8cf12e14618c4ba020ba1c44689512e768b31ce3bc3f8bb3c4344408630812123b86d1de25c28ccd0b52143b43b8b12a422e7e8f11fc2a418d091e25d9fe0708ee5d8631022cc368608d50c31ba5d8cb11f1fc6b9521766d81bc7f8852ec730a92442a45989b2021ccfd19a3c51505e9e2242769010951aa39c1284517a31489a122422a47888537447c7d8cd23a4648b86d073214898ff1133c4f5073123242788b12122cc36a1a21224c5084695220290a0a11347c9b1522b4619c61f67687d9aa11938c769111866e84d99623e708cd06da3e1362b4e31aa38474a461f63786d8e91322cc3f8cb19e0fe234429c68b83f8c319e79823a469011923cc5f055a2648cad0951fc0bc9b12628ce709b11f3ec8988f976166358b10b614626cf50b31628884d8b332c47c933bc1ba209012261c2438330ba1ac518ad0551963d4ed0ad1422a4d5099334ff4542044a9211563cc498b33f4c7))
(br 132
(k 9 27 0x1fe38c15c868aa23cb50c2124738308068cf14a3e49109123c284491ce16a7187a16a2b4538a53f42451502ecbd0a534438cdb13e42cb505913e2ec3708696a8a8e71aa184731fa444478d522a1281f09104c1883d16639c249210c26c845c6d8318f923e2543b8db2ec4f96a2d86d8bd0ee27c850679e642c6d0e310b1b41e88511e454488571f61846a8e70b66080be3e4b522a07c1b8c11cc0983111d06e3086d3c408f2442485b0e64541f0aa2d44305b0e642c7999a0fb2c49191311e0d22545d8f52841cc5506d27c2ec5a95a16a4c88a8779422c439cad1f6254610588591324046d8fd2d448c5a8e69081ac730951b4b331c35439c368c131c5990b1ae0ac3545b0bb23c0ef244bb1ba7f81183d3ec0c21548a9761c45a89110a7182a9e60d23845a8862945f9520e319e3bc6e9821cc098fd0da0e6162778cf22641c7183d1f63f4098431e2304c70f11aa31c718cb182548608c736c3b4499ce0262f4218731ce27c598c736430463a421de31c4c8fb19e3d4739761768092e1b642c23cfb0fb1b64346a87325c2ece71e60508e6068c119230c4983b1ba2cc034cb0d604c36c431f61e639c838b60b1034bb1f21b67e98e0e931c589fe1071f630c7f98e668538c738c2344c9e235c7f0e10a90ee434509c6142748ed0839c66d81b86e92e1c67d87f47c15c5d9ce06e1fc4b9aa12e45c4f8cf24647c838bb0fe7880bd1f0be33c4f98e0be1fc6b91320221c8586b90718e679e61e22ec638871ae7786485489f1c427d0b10e2cc639fe2021428f9153d4a3)
(k 9 23 0x7990b20a0db0be2ec7304a1b4f10e71de1cc718f31ba216232718d72d42b10b16a4289105f06d1da38c7787d83e1da3bc370c53e40da2f8e61268097620a17cb548411f123414779071f2909010f9364bb16a218789190d742c3ec798bb44c7485f8b544436cf92021e223c5c8b34140ca799052026c8fe05f0fe1f61fd1f2ec73835ca91ce4846c856154214cf0ab2d430c3e8c21c236430a0e0fe218ef1720dd150fb2161ae4742947f1c25d8d916c354428ef0c21fc7c8f112a7a83846d8f520e1b6738ef484788f30b666819e5d8fe1763985d9de3cc6d83f9f61ae1cce70bb24c45c5289113648c398b513e2cd1107d8321245a81f06e1842a85b4543742a4e30b317a7d8f31de0be3485d9260da7385d9b6908909ea14a2acd93f43ec8284884896a2a44284d8e61f689a423e44147c9113c4355070e147c4791319e4147c99218a4f8599e62e437471a3a0ed1aa7d8e11ce3e47d0db21c2149b0749f63b4838e31aa3e4910bd15277a2a0c310e8a8b50e6808508852421b4f50718872d45589b0b5484fd0488718e71fc838b12428a9b26380e65aa4241c7c8f50368be3ecbb0374540c28a9110c53e41e9071ba1e66c8f50da638638d71ea45452a022223d43f99a22a828839170c70bc888cd1761fcf128c3f48e8b32463ec8f8db1ea1f647c3cd170cf1fc2f88f13e2fc5984f8bf36c26d073c42fc67a161e231cef1232ec3f4cd0159e63d4639010e118e518719761da859071b63bd210909c62cc5e9171c23a48384d9aa1c27788391f33410c2d8a337444c2d880a226d8214e33d4484408952ed15090a2642c918ef0c747c518bb20e3347e9ce11336c4544f91120a33c70a2e3d490871a3e3bc3bcfd1ce41c2050b36497)))))))))))))
(br 89
(br 81
(br 110
(k 8 19 0x364ff4448d90f2463bc8e8438ee12a1fe43c854047488788791b4047797a21e2c50d0950d1234fb0993d43fc2d858a463ac7989721e16229cfb2844247a8d70fa1ea7c8cd0871ae588b90572941ee7f8d719a43d1d47c1e6468991163ac4d8e139c3544d90f10146c738a11c236c7a8309624e83289b1ea3c42843ca3a1441d4990c92a412a4da022021c42597e0851ac4b87f3443b84c89535d1303904a23e1dc6c8e20de34476899124294fb05548c9f)
(br 134
(k 8 17 0xd30ac3fcc902b2347a86f02b39c1242684491a102244291fe1a638a2a1a6424a10a91b21f4608cd41414a144828952fc3791f08d10a6988f9422f84d8a91220a4212249421ce4c8738a11a4c70d317e414288a12741fc43899112204528854041342f89b1121c4234a512a0be4282f8628521bc550d1112288448951321bcbf0f31ce50a2608511a698bf1ce728468710da28419c7d1ca29438c95111314539f611a2241541284911a0887105f3249f)
(k 9 23 0x7d8e709b47c7d9c2424468cd1ae11a8e9a219a26c1b4d148c3f4028d10713b4e313a08b0f62643f972235070de5c90521e2344b8cd17e41c7f8eb08d35c7d07ea3e38c858f711f344758ff07941c5f8ca2223444291219a2243b4851322943b47e9052741bc2d9052f50107517e4748290f0da35c7d9150e723e29cd510a2342e48093a14e6894220e26c1bc4b9051f65c87d1c623417c65112778688718fa1c61343e84a0f232819411216204ef01112409471025224344758890e42c4fb0851d68084c9fe4f82e4ef11123e718fb2062841424448a9726b82e4e120a33c7c8f119a8383c85e9e22843b50514a43c668a7404950369aa3847f8751b212a3551d2423f43f4a511d39440c858ff14e22c8797a17a254ed0e513a354468a5454274808fd1012f4528a71ae918859031be1dc8a8f11b28b88599a7482686a8cd2e42fc9511217a7487094219a528d10cd0d50943293e1aa4285c8a11123a5150429723347c8d91d23441e4a50971ee5ea3a17a1aa5088919a27c28495235130971e21e21bc8a82a2163ac8a97e07525c37a2622614844d1720e1e68f9922460de878c921244c870e30973e4808fd0eb41c790cf10923a454f31da41c748838e93ac8d07907916c468990ee48c43c8391b18c444838fa2c50511d1361e43687d11f1a475889a061aa4687714e7d98a08d46c7f8a10e31e61587e85f856818778b94542048488d0de12e4ca160fd13a4142b22a918409f61de3647d14e2062f4668550ca10a1548d1f625d130b913a1f6508a7226708158e127cf5)))
(br 75
(br 133
(k 8 20 0x1fa3742c44093a11f30c85061194274753fc718d320e3bc0d8e70c2468db17c779151aa30c8788998e41c6f09110a2044687507790f4246f31442426c6f1d25683386f1d2668bd09d1262f45693209d30c848531a63346e89b3dc2b46189d0732641848d09d1fce50dd1050e28c8bf20e194448758ff2262f4e90731ee234f502b18e30ccd1132b48b0779923ac364f32022fc3ad0f10f32c0d4259b61122b4809a61924d8e304d13e12c6189b3743cc43c5909627c48842855324b945c1b42746117a0e28b8690c342430c308fd2341c43493206a1a4308ea194134388fd1920d48b474474488a90b9116728ad18a4041b4c71e607f1263686543cfb)
(br 110
(k 8 20 0x3cd1f24245c20a79880962424909150d545c4b3fd192c48b88b9f23ec708952422842c42c51f4141624084d404848bd1642c46088505d1828089944c1e62644b16246c899211428e82588b09a2c42e4588bd1a2284591021428ea1e0932c44c9d21263644c8a91d243c1cc42a0221e688169131ea588cd1365683889311a21440839a1e3dc1ccdb1fa0e2214749133ac9f11b2421fe7583d4f71e63086d1132141ac3f84c9ee8483796211b4147491323e638498c51628788d8813f424c5899a1ce3bc718bf2a446c589ca18a2b4428bd364c9)
(br 100
(k 8 23 0x45c414ef17e48c8f8e92b44a90523e474788748913b4848eb3dc548c118e1da47c1d4f711543c15cb10eb31427c468f124c2852339c31c878b918632c1ea4a87f12675861952424609aa0fa3b43ac0383b1e22fd1708b31c918e90ef0dc1fc6f09530ccd0fd0c33dc75877a2e27c3dcad38427c4691d186242308469ee45c5887598a1fcff03690a264888669122542e8b10fd39cf308e875a12444ef20a23e7983c4f53dcd90f51da1d4264ad0f21bc5482e9fa2147881997a1261c51d03525458a0611a0a91d4749da3fc3644698a112234850f72064047d0818fa4a83ea0a0ba2551d38c39c3448d15a4147f83693e0ea7a9031031c647cd523a0de589a609b2444c85f1de246468818e20e27f81a83891a1fe2aa360be5888c91f254e5)
(br 114
(k 7 22 0x7783c9f67489d0f2264468f91fa4244a8fb1a69187d9ea095444e308d1222744a8994640327d86709a0c2458489861aa4da3e0f20d2488610e22651d0931ea47cb10b11328088087b86b32c3f8bd1111ea424ef16218634456926126182778d338c24c889be1e624c69a3e8d82f47d1622b41f49d1321c4758618c513e34c9507d21c094790f71be71a0615a2744687d1321c45e8ef1827f83c88f91a43cf1)
(br 121
(k 6 12 0xf5102669023848293a3b4204750cd2443345c89d23244830505264334739150cd4148c9621222c43a8669ea4142a9a219a2c44e8711de368789050f133495)
(br 128
(k 7 16 0x509aa2e47a8991521aa1349519c4484d1d626c408a93343fc3c93a19a464b10b113239c4a8ed0fa274c509513a264769d20f21fc2c86690219a3e8954141743087d2321a4428748ea20a4ca3a1522320ec9d3841025889d085284608a93f40aa5489510547cad)
(k 9 22 0x7b93e2543c42c4f91a26686693a16213a1f49f4142c4669051963c4888b213a314669b219a708469da12a8a85887a98a334184d90f5384234fb0a93b4778ea1c227c334eb1de3b4384d11b236c6f86c87539c255052f439c314369c21b6669051a23bc1c4ed444818f919634c899151b631c629171ce3bcd90f537c910bd1620ce4a83fc9f19a4549d1da1da254779227482684f88f8ce4a8df09513e8184f99613e3888486723e21cb90688a13d4708e91be1c4284ed1d42843387317212c4d8eb24677854887096454fb3543e48a8758b11f24648d89f41c2548d9ee1ee3ec4a8ef3a48f8f10fb1ee3bc6a8d908d3b43bcf145c1c47387d9960d277895424194244710bd2845c8e90fa1164a8ef4143ec618631a61c4ff049a3225441cb91961ee24cef0c512a2f4fb23e8181a8611021e45e85e8fa0ea3890505d0c23bc6991a0fa4aa268e881889a121ce214488f534c484cb1b60ef37c9d0ef1be8d83f8d345447c848930fe6c8489f620e1a2898fb2a41fe8899a1b6196738cd15634c4a9ee5685c8750891028e817cf51d23ec5911d0ce7783a99623a0ec5e8ef0aa48858952152474ad3f43143a4d104309a24c4e9ce11f226214d13b446c838d11963fc46477851242204749d66684489508519a32c7e8fb3145483c8fe12a7b83c93a6d84a86b0a112a2589d0fe0d64648f91511f23a21cc50fe1783f9966a8629090d6056448158ce3ec3f833926454459be09a5882689519656a1e0d511a11a7a8c527c21c4d873186464708ea0ea7e9151da08d2e43a8850e23bc4a9220f23448d8c11fe3e87787793e18a488951728e87684287927c8e89519ce3)))))))
(br 79
(br 102
(k 8 22 0x1fe41c379d64243ac13c778db2544044a8b61fc474268e93540f22d8db294374859ca87a1230c7790b1da194378a722e3444748d46c0b619428a1e1d23c8ce1d60562b50f0f2234730dd1261e4df0650f242cf710f1ca29c43cef0791ca3e90b1fe35c379920ce30c7a87321235c778ff20e45c8f87a8ad12a41c3387546c6a87b8eb44c8597e07e1548d87a88d1623fc3c8dd0ac2551d1d223a4083695a1ea47c789b669819c2d8731b687846a362366f98a1a61cc3e9170b61de498748671ac6f88791b29c30c8b8d147c32c868a510241c7f0ff0f27b86b9b2918394eb10a3f49190b0b636c1e44da361b639823889095164648530ca1f49106ca463ac6d09112a2243c86534d190ad0fa0511b25f86c8f24844e8930fe61844c5145c1dc2c9e21d2464a707937c848489da15a164d30552e503)
(k 9 20 0x3c8508b105514a3f89911211e3c4954242643c47f39407f155090921847586d0a13c4df08d9a6124878879e219c36c730f518642c899093dc3f86e8e53ac588848ad37c851090791ee324788d32141e51b07f9a61f50f1720a11e436901092314788851ca3f9fa0ca1fc3fc550ea0aa388354791641e46d8920fe1b449867132184df1ee21421430879395210295091e43f48493634c7883c881136314e103e8a51ba3c9171ee2646291b30c1e41a8551ca3144d8da14a4744646e9171ee618529a64287791720e37cf505287d17a8191b1be3d4789ae1ba2142146d1ca2f4eb36411a758529a62548e8ed06f9a61e52110546c254529052f448484a1e1c23b4748a540c344759ee17a2325c8bf0ca1da6490b1a2728234d112a2847e9e220619c729090e63f4c502894a1f48d85290a3ac16c3c9ca3b4474c5364910eb1be4348391d15a2c434cf50e12f4264e91aa31418a488730e9184588853f4374738bf1a6132808e91c2414e50851be41435c4f36430c7e8a707f1bc44907202184748df3c42225f8e91c248c7f90121e1ce238f523a20a2d8848de22e264d310121278a0614a074354698d90de1686291d1b21c8531be39430c950fa2643dd171112027ea324e88285520a278689225e90d0250ea158fd1da20a1fcdd1051be4684090511a7888d8839113ac879210bd244950750bd254898c31723f47688d184414264489050f25e91320e3b41d48d1cc2e424c5523226c399aa0a24645c90d1d21aa5086d1fa12a1ec4087741476a060eb1548e8779361aa8986e8d14242f4910d236c850b91132444288e91b1cc8198a12a1ae8f8bd10a2367586ba460f24c90b394c1))
(br 129
(br 77
(k 8 21 0x2182f12614a3944e87686d30c3bc7d0ab3d4569b23c51916239c568a513a15a6c8a11563c4e108b182394558f73442167584a9de39cbd0a11a22444c89d162394528308e51f65e97e0e60ac498770e51e4d709113a43c344851ca1725889547c2750105110219448861081122394bf17220244c528f223e3cc7595620a5899a1d621624c4a9de22e5f8ff23e07d24c4086f43c43cb132413a2b82744f24c6f84323e3ec759aa0ce3dc8f8610e60ad1e49112a718668f70a11d4488e9029254238791be1de254ad0df10a1f5010390c2878498b945cc7)
(br 80
(k 7 20 0x2321ec8e8911322540e67687d11d2b4870a941412a769051c6404ab0ad1da498808730610c46f9051fc1b43ea461261fc9d0811222143987f3f423a3f8730f6708488850fe21c1fc7ea222e50d08d8e61b437838c8519c4e9ea13213a498850fe58821cd52121be3fc798e113a2551507b2142acf52462c4cf0570872263d8f520e4645894e0fa2445587b079204fb)
(br 120
(k 7 15 0x7f14a1e40f2529163f44088f12611e44c8f87f1263dc4a9222323d45f8d114a428688e70e2254ab0951a21948c8fd2a4404558548ab2551d04392a3a4558f5216344474c7264254798d720e0ce8c91d0c33d424c1a87f404244e5274254528bf12612a30491a0e20a548d107918629c7e8ed1a2488338792750f)
(br 115
(k 7 18 0x24c24c950fa1e443476922122848768a912a5588108b2142148c87923c771dc910fa17c338950ad1ec2548108b1bc428730951222148f30c3b48488f0e64c8848c30f634c5e8810ee4e8568a91160ad44c9310a2ac4c87337c1d6458df18e23c3c844c8b126489f612a0f24787d0ce1cc4c89d0952142144a9167b82550d1fa2f43dc9d09d3b4a7)
(k 9 20 0x1620df1de75a0a47899152274488a509313a8e84289111e21d0910504b21c3382a1320e6488a513a23c290369262a4528910fe174399ae11e274458a905f2647a9d65f8294bf1ea25470a4612a0a20d51f4389261642444c8ea126244b10512a444ca52fd1909110e1fc5289d02b15a4582f8a5464314438f529c4144e88b48c056488ad10e8788589d2264982b48b25429c7b095126126488c10ee21cfb1944643ec8f0fb11522ca51190ca4a8438549168287d94e15a2545490a21e4e8de1d23ec3cca50fb39422cad0fb40424c74a461d64a8c709313a6a84388f1260a65389d0c31be5689543c2c44e9131261f44388b12a0de5689941424c36849a462c45f87d1172947e8334951fa2945392222e4c83d83ea224045884b2751902593a0e25687192a3cc3d84ea1e11e7d893474790790791165282b4d90e23cc6090a15a4e8428ad0f21ed0f0cd15a2f46886d2223ac3d90b24442c2e88590e548868f31da4c8950a510e255010610871941c50506d4651d0a50c7254569f65584a8c31230fa4984aa3a18a2548108b12a4284289515643849a16116254ad03885723a4984a8712224585f07142c3987724442c22d1d10e4c87289519a3b43781c89322a568fd2a424c2552315a43c658fb10e0e25581c4931564881cc8b1ae858f60572444c8a912a5388487f1521f4538fd21a2b4154950de5881f49322e12a5691f0de43c2547f354c90c12262145285f0ce10a1ec7908529c398770a706d21e4a83f90723e37ca504b2741cc5295a4584749d12a408538730fe1ec138459ee4449109519e2445f91d0f92945390e13a1e4569320730a43a4388f23fc878ad23cd3)))))
(br 111
(br 73
(k 7 20 0x1864044d85f1050fd1f4d70890fa7586ba262427082a8e13cc264264c3136384549ca4e8fd2223ac7d90d1821947986b9ca3848b8c510d30c235130c52149107d07d35c4da2a10f2344d91b0b6464224eb15a136204758ad37422c409191aa4144d91b2fc2b45f9566686b8569223ec898f30e51e62448b0ab31c809ea06144c39cf31c63ac558fb08b97a488d708d2251d)
(k 9 23 0x13a1e448c8f95617c29c4e90214e1e4990a111a1bc8e90a2362a47386714e264630428ad2842149d1564142150114e1026b8f706c8fa454868f51ce214990a50573f48a8f721a274890ab3942251d0750ad4742584c8a12368a8d121a3ac8d1cc284912750d23416c911321c446c4e836344808890dd236508468488b67888da323a414c3e49115a2a46b84893a21416d190ad2644b11314212d0507d0e92744c90109d11a2047494e3588c8489324044290d23e44c3c45094a142399b61ae23446d0112243c538469e67585488114e304fb1dc4842c45291a2148785290f2a45584e9ca14a2351d0b114a164558a72042743b482a1e5084448c8fb21e7e855a3a41447c67a264343ec711ee3bc911ec2344084694a112338750a52148e882885142548f30c51d21fa5883d9422b4910911528c8488891d25581e48d1221cc7094e4043ece50a93dc7f02b9222743e8e521e0851f43396217a47c738f52ac39c7b90f23e5683e8b10f72b519053a2611c3788d0f262846891474122568730d9274bf09d14e35cd511d0ab465170a508d1ea538bf232474559d60ee414758d921a20a8e9320e73a48e9191ea2ac7b8bf13a7891610a7f8d61fa4084ea0238c3d4f71f61fa2c8f91da3443fce50f71228284e87990a8684887b90a3647d9e21ee21a48a261053dc4e863a022b47690d47c0867d8ff03a8b13d51705944c1ca5f8b10d633455a3e3dc8283c8913e4244e342422c8285690a224788fb11d234184628751124887685339d2107714245c7b8ed23a8d88e8ab1f639c6c8771ca46c2043095a132508d7454214828ed10d144314a5186234448b143c9b))
(br 117
(br 63
(k 7 16 0x1fe43ccb05b17c17ce906f3cc2a50705f1a46a84e89121e38c3b8bf1561586586f0ee2fc558c938427445c5f06f2a44a8910690be6b84e9fe454394ab02b15687a220b61a47c90b0ee474198e30de6386584a91a2a4558690ee294fb06519247446c331aa35c0ba298b613a8386695638c9302ca0e35c255011d214a7d849a1e1d25894211e14235ca50888ce1645c8e527445c609223dcd9)
(k 9 23 0x18222e264850f218e5286199a1de43c669221422fca909d3bc7290130c7b90922e1964890721a44c284870ef13a2fc890e516228448854a1a43c8d1132423942e8858ce3f4a506b8be2c4991cc21e8883793a0e51e4388890e6204439963cc264d91112442443e8951c6224778ce05e21e378ef0be38c3dc8d10f21c2c473214214354f120a394858fb11a5e82746f11a204e729c264378892322fc878888992323487f91721e42cbd04a91a7384a84f19a3a4349191ea5883494a20a4e8659111723b44e90d1ca5483c9b217e2745485fa0e7091610e29c458690ae10e2f86310f0be338508851bc22c4e8872165f84288b17e7a88a90d2341ea4586f1b22fcf90429e24544384f02b1cc778632242a4539c65583744b0b20f2134328711727284e8a910a8682ca321627a88b87d96239c7a9130f542c879221ee44c41d0f1221b23887da328e8488b113a294f30ef1522acc90f923a134134e71963d5010f721a32c718612223d4e923c22442c7293a1ce324a90e52943fca709d1e6508539131ce4881649d0c32447da2e13a17c378e309e6b829c9d19c0ce5289110727429489142878264f118e335011dc3342f8d91f619a3c8324bd09e19c788613043643c9161ce3647e9221ee1ac8587990b3650f06c8f22f44587745444cc702b13a31c3785f1de7a8404ef0ef3dc112178769ee8783ea2e3fc2650b0cd0f71e48590d36c8526c0ba46c888912261122548391130474a1e3f441c609f60339221e42a84f1ca41c7692143c7e9150ac3b47d8448d722c638e709545cf110f08e29c6115221e26c6191914e4282747d1222145f1c60c5304658f3142204394fd13a1824583ea220be428e93fc20445c85112274548fb3bc162464851021e2324669520793dc9d23c93))
(br 63
(k 9 22 0xa114e24c6b8608b12142149504a9ae3ec39a4212a7888d9011f23b47d86b9ca126394568853fc42c7d8ab24641c6186b9727e8a52a441420a8d90736c30d0b11b1627f8768e54547993a3a444c274db09d35c344fb1172a47192220e36c8f90b1f2394798f11d244ccd0a911b3843cc7e8ed37432ce90ed274848474a919a3a48a8fd3c43ece522c22c45c838a13c47e9b207b3b4588a53fc344cf19636c2e4549f2202769ca19a3443c9e6484234498a110a7e824d171da7485890b1524848989d22c36c748ed24433c7e8cb1b620a3b4e920e1222b4529f21022845289d3ccd90dd079394798ed4240ac2451922641c8091f1b221630c933c41a2488499ca7da1e20e3644783390f1b2559110e521e3649d1f613a5885e89d1dc41c3394e2543b4444f121a35443c6b9fa29ca10671e21fe2b9960c21cc7f8fd1ba1f63690705f0ce3046a9e28f82f86d15a4285090f156274539b604aa12508d115629c42a026983ecb90e908c70870a264748c8394fb1c63cca50f304632c8f91933444c7d80f24438c7d0728953ec298ed08512a678e317c1bc3489142c3746a91512636442a2e11b47c4251722642c708cb1a62163eccf09514a7990e0f63e48e9132163ec788d30b61d2558b11522b4649fe1e647c8b8394791e6324ff0de44c858fb30c34c7331c2743a86922629c8f8b10a922c2a487115224274134ab0d247c8b91a1ca444ad04d08d43c918d32543fc8988d10f474698db2143ec8584684e1d409c851e219a8b8669ba1c68a88e86518c234f90b12161947190722633d230f91a2829260fa2244282b92a34c34c2b91a20e5697a126344478a711645c3e9b21ca4144e909095126618828f32166685589338424c54885212374692fcf7)
(br 99
(br 57
(k 7 13 0x6e8ff11c878f108f34c19c699071fa424a10b12263dc8283684d11ce71ac2e825816096238509ce34c152739620ea394cd2464685289b11e2645b0259921d47e90115a3948e86787d15a474672ac38c7c8fd20e1fa738f70a90aa8285487d22e3951d1123c84587b15632c8b855a0e2c42b4d309914240458a1609e6785090938c6f)
(br 120
(k 7 12 0x414479152244689932424c4c8a539441474879304414668fd212126264c91b442430c7fa42808648e11ba548668ef1fa3386788d0f523c910890a523c3788b091152438ff0691364086e94222e3dc7691a2324aa1e0de1dc1aca51ea1de508950d12ac1744487911a4d82991923d1d)
(k 9 24 0x498cb1ce11c558a1244244559b21bc7f84321243c284d30b63f44d926618ce3941b44a8b142460873872a161ce7993a12326cf709b1264446584b22c3245588d2462848703690e1ca4e9a609315424a260891548e8d306d2e422ca505c9264e87d0c31422da1e15a2745890709d1d44a81f4673dc274c12268d85591308e1e63eca10508fa186499170da4448d2443044c8498da1c4509fe8a814a388810931c23d4508d91b5150278921dc91091164244692360380d67b8a506d26c4a8b11d21162588d8be8a81251508646cc309344c1d43b87d0e21bd2111313624c0be468d11c23ec7391322e30c6486d4549106186d1fe46d151ee4845b0643b45584f1fe3dc7e90924208911c2b5130f51b42051d1ba2440d61b48b21245c6a87d1123048d08b0da19cab45417c6189b1ba4e82c440a2a3fc338b6158468648b625432c808f32461fe8e85b21626ce70291368786890f09b3248088e0f3234ab07a9367d84685f34c234568a51861164a86b1d21d24e9ba11a13219c49a2a1922351d21c1d4568d514a23448a26226234658de1220da1ac438950de26c55a2a508c209e3541f68d88e8c27289d1b24848291318a3f47907d0ff22c6a8f91fa3d4889010f545c3751307d1bc234508f50da6887f9da1ea44c374470952ac3c98a0f91ba8a8e51da4c821ca11ee3fc375130f20da379860ab1723e444a2a156488a10f32c48c8374f72261ce8a98240422a7b9fa08b0b62ea428e90a1da0f2738d11c210e69846a3215a6e8498770d611c4387948411c8490b324474898c310e3780a9b21b2374ab0870ee24ca109d126244529090de2ad052a41ca21c469ee26c2344d9de1ee2347486f1ba6182d87b84f1e43790948c19c238cf0ee1bc3ca2619226d0b08d1de658468ad1523250708f12a11a378910951e44e9e61d21ea798a91c211a7b89120e5586e89d22642c58879152324438ad3fccd)))
(br 69
(k 9 27 0x671268a8691964448f91d115246294588510d2878309ea21e0dc2b3944689b1fe29440a1e0c4248670aa1b45b0d51e41ee3cd1d10f216484659fe44c7a90a22a708d70dd21e32c7a90b10b1247d87922635c7092113c3b49086d22a8d839c8588d1562fce519e35c6191310546c659170f2214730d70c23dc6787308d1563048990f4543947b9c204f24ccb0d746c910730a21a43a8d50320ac3685f8c213c42a1220a2ac3bc768ab1e641c82a3606d0dc829091d2435230dd44c8589187f8da32c888374546b88a8e91c246c778d724446c27a426683dcf30f720e918cb09142c2443ca2e122878fb0910ce1cc4d98214e2ac568b121e8d9fa196374304d519e1826b88288d21e3752112312242ccd0b1242334879e619a8493a23648c3b4688c32126687b99645c45cd706509e3845586f0f27983ca0e1ea32c618d720e46c7307315a35c8e9071e6738158d715a8581942b1d241c0c84f43c48c798658f722e8d8e711d43c19437a16428798cd24212629d1b0bd2222e44c9ee899b20ef1fe7285d1c220a6c84d0e51f44149d1090e7414ad0158fb3947088c9053651d0e511d3dc7d8d5162414dd0e71ee2344ea421ee3751b1072223548d8ad13a878908339ca43cc105f9231567b8499de41c6b8499fe6682887295a3446e9190e74143251d0d13fced2a412a4e8a90673347d91309612a2c8e909d3cc7283744691d2a46c8993dc2743ecbf1ee22439482952254254a50a944d0f3c42227b86c8f520a25856a0e48c3ed1f22e1ba85834847922214e70c91ea474488ad1cc3dc7d90e2162a442c4f1ce1a28f9ae1ae1d47e9fe10542c7e8ad2463ec0ac708fb3fce50a919a3ec7286748421c7d8fd0ff3dc6b8370ce8a8748f70ce7882a42b0921ce428d91e215a33921121455130b914e474898ff1ae1cc588ab13a0da528ad43cd3)
(br 105
(k 8 20 0x438891e210a508370892a50910522a474950871bc46c878214cf3346e8fd0be47ca70950951bc810d712a2043d93a10a2943d8fd10f2244e8ff09514c1ba2e2121ea3746d0770de3f4d51e20ee1bc439520a22a4370d51fa41c8994e1e238c74a2e4680f6469521e23a4a515a1e23a4439426886d87b11219c3584e8de21c2749507190e234449522262244295610a21c4694e768548a70a11ec369f60f21568e839a0a3b47a8e523620e44c5f8ff10e8a83795a4c88283d9ea274468cd1da45c17c39a1a19e1dcfd10b2ac22e3b94e21a3f4bf0771521cc7da3a1c63ec8d92322e35c872442544388d13210e224398991ac19c439051fa4884889d11a5583c87310e539ee0952023a817a1e10e3343c9220d93dc8784f10a2a43986a99a6488584c85e244bf0750e647c7a85f36c1e44889d3a4214879011b61d48688144c2547a8852163946a8fb2b48f)
(br 123
(k 9 23 0x850e13947f91323c1b4f507290a8683d48f1ec1ed0508f0f644cab09312211e394cd0931ca428f11528e85587b1ac1f44e8c119a2a43bc9107d0f62f8e92265383450f0792440f2489e2364548359564847d90e2144a8ed21c2d8631521ec44861922264344668910d13d47686d0d12148f0331b20fa8785b18218c7785f1d253812c7f88d23c9d03894e35824c951222644e8a71561ad0d0768fb24c358f115223c84a3a0a912243a0a2781fa24c4f2440fa2d861212669210d104989105e134c10e53648484992a2786e8c23d47e8da10513c6693a0c116c689010862644e8d924242416c951fa3d48503ea360f22792113a2142b0808ef2144c89d3c49b06692a1c211b3fc3c899122478769561f4319ca1523584883691e16c3e85f0c6186428898ff1c22a47b29c0a7186428b1394488489b20fa2245888d12a6084288d2a48708f0e21ca3c85f06a1944486b0f115243a3a0da10e4287b2120f64e9ea19a13a5c8429a2132334d91621ca474868fd304264588f21224a9361e23341ec911528286e12612223c3a9821222f83fc9313a318498d61363fc3c8f609311a4845689d16210a4c8b610c128278921721f50f07493a368234558f514e2788f244e50791224388786d1624447a8499113f46589d0c3244cd4541522b49107b274388890a91923c48513225426c7a8d61ea49836c8591b1f64d9561ea1d439c3d8ab21454a261e23244a9091562a4870ab0ca44ca719c19a4692322621c2b4328b12443a8f50cd1222b4ab07520a1c43e87911a4d87a9121122443394e1821e47a8ad26433c668e70cd162434569961ea6e86e8b118236d1f10b1b65e93a0ab3d4268dd15a1e42d855996444788bd45473)
(br 57
(k 8 17 0x6e91d1ca1ca5890d10e23a32d0508e8ce284d902b44c5684e86087aa0a3f4d7152152338338fd21419c888f51fa47c6090720a6c83e4809823f4249628d8234378a12421de45c672a43a8ad1ae3f5150990f1275090d90c13fc7e8e713a1b2728f21ca0ef39432cdb1a223a678339c68d81b51b364739221b23946099a2121bc559b635447c889ae14a7f84d9fa66907053856778539ce1227684284651d244538a50a51ca4384d902136479b20ce0852945388c9b22348d8e50acf102b0f22b4478892a41ca3c8ed2750f)
(br 96
(k 8 19 0x36c4e8828828ea10c414e505f4247e8da19c4891722603c9267988d9ae24447cdb1de0f3126878499fe3bce510f424cd08d12623c4d83c89104f25413c3392629d0f21220a2449d0ac12a29c4f43c5091f0563691313245c888e10322452109520a0ce2541e6338fb24c254a705d2450f10f1223fc9093a8a87f82545b1bc538b10860b6828508e74248a8e524244ca905f9090d113d0f0bf3fc3bcc30e509319c8a82d9ba424368371b2404909e61b62182d87939c47ce32143142044d85091223c468a913a29d0f12a08d12a87a0a0b613a338873a4f1)
(k 9 22 0xed0932b43e8bd0d922e4284999a1b21b854a423f42146c9e21ea3bc769212161da548e510b214828fb1b41e2778d71fa45c9106f17e2ac4d8a127432c3c8769222147d8e547c40479895162428790ab3fce51f641c6b84e9b6162159050ed1f64643e85510a5487f8f12122783ec7f95236819c6d9051ae72a2a13a2044c88f136184d906712623cfd09b1de41c6b8ab08f2a4338db15a29c36c83919254cd0fd1ea3cc828ed0ef29c3f4279f6488b612308546ccd1623ec3bc811d228423c23c3e9191861bccd0e729c368f21ca2c4508fd0da8a8668ef1ce3f4a90cf12a42c344858b13941243c94e05890a29c8499a2a88e89514e3086d0e714232ca90548ef1d2668ed24c39c498bd10a4447283c8623445086d45424d2113c2147e893242152568f30b14249d08f14e1ae3b9221de1de2ac24cd73946d8379d239c7d8429da0fa284498813f41867c8e91e43343c8f31de3ec8991d1428a9210e522e3b4539212746703b4910b63a41e46d09b1226488f9a20ce4084893a668861ca2444a8809560ce45c6a90120a538728911d24d8a10910a7186668a11da498498fb0f23685288a8a52361542b06e5488c911274f109308508b90a3a4848f21ec408870ad1da308ce0a114e2748e91b2147886d13c30c769091a210a5387d0a721c44c35c6723e48c4e8b126ccd1520f316c658c323c1b44286e0f2204430a70e91e4728ef1da434913650f))))))))))))))
(br 83
(br 81
(br 106
(k 8 24 0xa25082d1ce22c6d8df4341fe8690918c2851913a0db464f51e21ea8088d90b1421f448ce90933d44e97a0911ea508e911a8988d9131ae2c45098a0be2744088592630446c4ea2a8f85e88c87b36c3b8488c611477a421213745087b91334c5a90f0dd21e3ac5a97a3c48707a912204488d90910fa334590812025081ac4912a364d30591128c88f8913a4154a911b424cf063095102508871d6244fb0fd05a2549081b1da4247885132416a3791f17e23e6085b1920de8a88d08aa3a3146d9420de9184587b11a67a2e08933c5488b12a36c4e8f53e4214548951024847a84989b48c4e8408951ce8983e92222e1dc7a89d284e1)
(br 141
(k 8 21 0x13a8a89d1627184e8e516a698719e21ea8f847cc93b47587d8b13143c4ef1fe0e72f48f8951122745a84a94216a5888e9526e84e82fa3e13a228778aa31447cf722e2d4d91190fe30c778f505f47cdb09d0f53744887f2261d68684ca3a1ea8f8fb35c1948f8953441147c8224994748c91f1626787787d19e3fc39c9d0f53b45aa1213a3b47f8651de47c7a82649d39447cc516a8586487112642c4389d09d1127a84997a12a8f8388890b22f46491d03a2fd2111708a6c8b103b2d4cd0899171144a8890a127439c9317a2c50f)
(br 113
(k 7 23 0x3ac788f920a42c7e9031a23747d88c92120a4448a87d37c13a6f8eb40426c274e11d67b88e8e11f61ec39885a12374758fd2fc3dcf509d44c11c3e9de05a26c3d8f52160e22851d1a28683e8ef2c43ec819171b644c4e9ae13a3bc3e9131423ed070c117e3645d8d72163ecff11509d2048891d2262244d8ff1267387790307e214498a108e34c2163089b2221d45890216c2f4848f5414cf)
(k 9 27 0x23a3b4549030430cd3047d8d71de2122886d11f0790513ecef2162848ba2a22e0cd3ecef3ac1b41943aa3e6f88a99222e1a642a0a2243b4384fd1ea414dd08911f3443e90111620a428c52061265ea1e12621444c8939c47c498329161ec3f89b112839721ba7b83bcdd0dd2fc7e8509ce2ec1725e88b1222247a9213342f44c8891426c83b98606e8f27791733c18c3ec8b37c3bcd70cd0da1945e87d132092468b52a42c43eca113226c7a82d91a142739ca16a819fe1f63d44a8c518244c378bf0e12d4878e71a215c848d3192414f91f22643b1523643fccd1a20fa448c903b00c3048a8ae1c43344587d124334608e622a2348b8f92223ec2d06b1f62a86e9152061ba608d71be344b90678ea21c358df0fa848489ce0f621c424890ea21437c7d0731c4234430b134c344f746426c5c8ff1ce1a63ea3e0122647da3a1361acf507117a2d48b88a91a25426c738f50f6224751f289a1a17a254828e10f51f47d8890e720a3ec838d3246454a10bd23a8c87a91d344242728548752f4828fd0fd1f4b90bd33c5a8154cf1de37c1f51f11f3d424c7da3a2d50d2042066287097247c2fced1f20ed2e4708c14042e4809ce2026b8838ef142404e50b90d7404ff0bd18a324668318bd1026c83dc8584a8484c8711028282fd0319e34c859ca21676a320fa1b2158469fe7a86c8df0ff1ee37d031ae39c69a1a0462462986b1ea4644d9ba4e83ad171f64743bcd11ae37412417a1a22e17624a0e1ae08a7d9074847a834883a2e8083a91d19a1b41d43c97a918264409120d2808751b22066284a9f60ea2544288d45d1909b0493348c8871ae40c7b85a9fe3d51f0991f619e42881394f1))))
(br 125
(br 77
(k 6 14 0x19c8d83c8ff1723f5211d60f22d83c9e214a7283391b37ce50ce868b937c6a9232361da758f70952243f5010e51b63dc818ed3c45d90a22a24c44881a0e18c36ccf2443f46f86e8df1d63351b1d23547f8f11ee3948b)
(br 93
(k 8 15 0x224384729321323284ca02709232021129091b1c6548548653c4224548ee3d48385e8b52261212ac7d19a1e24a8c31ea24443c47c7f1de244739126483b88f0fe22c1dc8392a1ce4882acd519a448ad0893d5091f4408a50fe2b4294fd08b2d421ca90ab25419c9909f1164884487708b47c818ef13e7884a8ab1c63bc448ad1e2479d20ca2b421c348cd22c4789f19231444c7a87899a4749508f2d443c428df264f906710a2543c89088643c3f8eb1092a411c558c91aa44818c8924519)
(k 9 23 0x1032261e4508950892062124788187f2543dc9910f11e7e84c9be11223d15126668558df1963f4498e346c37c7ba421be24c6691b1861be186728db24638c5b0791122646d9093dc3e4878559be3f85588a8f63344983fa120867892140c850ed21444899089464791d20b68a8010620372144902b154214610853f41563c9be0c316d090cd1fc909d60fd16c618e512619e454370931ca30c4f0f11fc36cdf0431193942e45b0f2759221420e2204508913dc404790792c43491b0489ee78864a4210a1e4f90610f2254488933a4294244f7424b503ac951e4889211ca13240c5a90a2844f85088524c40c254cd1fc16c498728c64884c8b51227b83c9211722444c9be33823a1dd0916c6691506311e4047c8eb1963f8719110c6338b51112444247e9150c21025a92612238c478b50f29083184b12616c33827d112023e4d50f241cc306710a24432d211267883384b22616c3c8910c635449a320f22945a8d610a4448c8812420c219c448cd18c27c769221ad1b0408631da4890f0d61264285c8b64550d34c1ec19d1b0ca0922d82d8872260922587b4343186b11321a6988689307f1ec810870f6216499030d65c8449b60871ec318810dd2244649513227ce30871021fc2c44f8f6236359aa1d61262247b11319cff2a42243082490a1fc8a869a4210a87818c873f412c439ee0f2218438d724c254f10f13cc215230cd242244878f92468988d86b956354868931a63cc204f12d42e44087b8ca46c3e5091111d24246b9e244ca90cd0ea1e45a88121e1da2d47a9222c4ff06308548c7f8f309143446c7f92634c48cd50813c42147f87910c1ed1337c48c48cbd16a2541622491209246c8395213e7482488f34ceb06115a2a440878a0610a588913948b)))
(br 113
(br 73
(k 6 11 0xea3946f8699b28d8399fa0f239c898f715648c60a2a08f3042acd91be394850850853b4728d91aa254354df246235092ac7b895162474508f11d234c33ce10732fcb5)
(br 77
(k 6 11 0x11b0d914a3b4294eb1fa3c86b8839d22ac3e96a448f92323242ad071ce3646b8b92741ce374bb0d7274468468ce22e3c8b520a908324bb0fa2d43a47920a39c73)
(br 105
(k 8 17 0x469190d719c14c7f07f0ec2043f8861d610c871150a68882843f87510e258d74848d0ce26419c850b21031642790e0be5487706710e4a8b609e20a369130b2434408748ee35c234672acf10fa21c918370d22942945f0a539c19cf705f14a4648491710e8197611112c2945327c1fc4085490e10e528ab04f9d250832ce9222448c60fe1fa2064c90215a4e8364b10f22b48507921c730cb1022544c88d10e0fe2a5110870fe234bb41c0e67b8548514147582f90e2541cc758cb0c62ac889d20d2354848a948418c5d8ab44c8f0950fa1fc254a502b28442c3190226413c4a87d23c17c17c632324847687321d1b)
(br 93
(k 8 24 0x665087306e3ac7f8dd16a0e63285f0dd11c46a4608e4382383e16a07c198650f22346e90107f0f2888fa40c0cc239e218611c3e8dd1d60cc788794641f4758851ba2544788486921c1f4a11fe232264e121a3d45b0b52121a4364ef07d17c7885e9d61ba48c828d91e2708f51bc3841fc4f8ff1f4425051ea48c2747307d1c22f8748632121bc398d2738828a11e21fe1cc3f9ce11a464738fa2d4d70890f23647486f9e22321fa888da41c1cc3793211a2843c8b5424a503692348446c9d1fe4544545b0db39445c3c9153641fc4e8871326f8789d61d6484449ee0a1274738f11844650308d0fe21c448994242844248d3f4254434252d51d11310e2123a43c84f1243a4908330541244e9b60a240c4784910e4447a8e704421c269ee414ab)
(k 9 18 0x14a3744248713e2365088a91a0ab40c3c8f104f0f11ed1b11b1840f43683c9321f42c4811cc21c3c8a11172124c88f16c2644489519c0f623cf71be8a982236294484991420f740c1b84f073242454848da6c867394264df39437c791b645c37c618d70e62e5210ce15a2942322948b9b255a0615641c918f74241b27b9e214a424339d606d1cd1b091a362646c8e71421d2478439be3f4c11fc0b6728708eb1ec30cc1077a324842588c9823651b0d92ac19e55a061de42c1d85b13e12c8487f0ee6f85887513e2b433856856a063c8e64281ecf71b60961ec670e10f636ce70b60be1cc790bf0eb1be3c9231233dc411193941e43c47320641c690370e63047e85b1be1e47d07d10d35c2e5131868d84290312a2347286a9ee84952212117404f11922846e82847f39c4050b0734342fc2785d1b63dc84a461f24046d8a147441436d2317e8983989522618c408a10f11ed1b0729d612a1e47b0c942c2e452a0621a23c738791426585f8330c66f85f89546d190730732fc1586b88613c2467591d20e2d8348de09630cf707339d210671c217c5287289635c909564e83749d0d7404294890a518c4a88094214a2123e8eb32c4848f08f1cc0e6658a141c4044a9d213a2123e87311e2551305b0de36c8483e8c620655873434b5)))))
(br 133
(br 73
(k 7 13 0x698e60bd1ccf707918416c671be17a35c7f8e543c4922a3986937c7b90308d3941b8588ad16c8b0688b9186698d705b3948508792a48c5c8e50b91ae4287298a758438879722461dd091d6434174d722637ca906f8e54748390d1fa1ae4282f91a354569220bd1da224f109143415c2585146cb5)
(br 77
(k 7 14 0x1e415cbb1092141e40cc853ac2143c85316c30c6d8eb2744443d4532443cc3cc531f25a846c791ae3d4838ad22c1a43b8e70663fcdf394b5374768e705f3ac3acf50f522239c409d210a6f8839de09e3dc749054346b8e62422b51f2fce932c7f8df1823343a4f504535c214568e93bc1bc398f717e16d0d08515a8f8b108710a1e4c340c1227b8738bd3ac4e84e9be47c2e47fa422d513)
(br 105
(k 8 24 0x513d4838b10761244086b073284328508ae1d28f8448a514221c1ac810e6889210894044447a9011f24e84a88d1121126589d0951ac2248105322cab1070c12fc7a8cf10a1ea888255071ac6f8224e90792e4398a547cf108709d244768950730964485c89d1e22ec3590a2b519041ce9394458f51f236c288659562543a43f4a145c13a2fa3e23e568458871acd50a51222344e85c89111a2a44b12a2ac45c8b44c2746485a91a4544548b0852a4508559121522048c9222b50d09115215a47c8506b2040ec559121f24aa360890ec36c47c5120268868a1a40c7c83586922c15c8390213a7888d8d5254234a923c144409011162247c9210b6102274530f22a48c8299921ae14c529960e65881dd0d44c9f)
(br 85
(k 7 16 0x1cc1543c8678dd274eb0eb1ae32c6789e1da3c47596a2222f467024408c90ee3746a8cf1ea1a48b1172428d83ac5a8460ee398cb23e9183992311687843c8d9a22446b86b91322c659e60dd2046688b2467b87984aa2239c50848a466f8678df19a32d03)
(k 9 25 0x5146cc109f2d4878e520e3dc43ca91be2147b20e3048c83f0964042146b0f33d43d4532420a61cc798b51a40d21acf11323e484842a024641ed210850ec29a4606b1ba33c669e2204909010961ec1cc531dc4643ccb90734243c8910a6224549ce11e3c43d92117e0ed030738f51cc3d83d97e43c2647987b3740f654a320a916a398a62322fd0344423c2149f14a234438911322d9d605b14c14c6b0330991ac3485a8a90fe5e8488ee3d42991f48c2445491f0e22643da066d83d83f91507913a3d8913ac434a90ce3dc798548e62d47fa261e21a43c47b0734442585b2020f68188190d2a44247885b2643cc414992064043b107132244808349d22a4848330693cd210889212243d49520a45c478909224244247890d2645307320a3d43287911a3fc324829428982d8990f61e22648f8e632489a4623e23e2346e8c916a3487710121448cf53e43cc3d85b06f1323981bceb1fe1e45307344c828348a51ca5084e8d53242143f8951ee414e7464bb07f8f22142243f881236398338f721e11f1cd1b0ad132295090732363c9761324643dc891023249d09d0890f2234cd1e639447c4e90e13a7a879873214f10690f20a521c4a9d20ee448849925a82d82787f334798732262fca932c2e419864a262268f8119f223e2027ca061720cc8f0f511e44d090568ca3c447c790f14145a8dd1922983744485622e3c9151cc23e9185320e1d63c4848e63547a9131ac11240c2b15a6b8158159122a50d11f1ea44c06a468d63e41ce898bf1128883b2061a4e90298563c4478b90f244c869e64584288199a14a4887790723e44c918652ec40cff0ff2a42fc2d8f523e284648cb2064e8468c917e13a438a13540e62ec758f90fe254a510e3fd0f0c11d610e214468be3fcf70438911cc244672020b654a1a05b4443c4759210ee4c90905b1923ccf908110a1d8bb46cc3)))))
(br 119
(k 9 22 0x10d1ac4891330c13cab0f6122798488ab10c3943c9362261122ac428429364542ac899b23c44e8e612326c5b0f610a136669268d83c89d36c0de16c489b626c21c3d91b136918618a11cc4983989144c48c4549109b3c46d8852acf70e10da1e46783cc730f611b2149b15a0f2499b207b214398ab394076398ad1fa14c1649b1864884a8c31262d84d8c31267b84d83d90a30c499e210a24c3c8428e6244cd0430b64ea06186142488db0f224c1363c9b210f30c7990a11f46c334931e63988d83b0f60f64da0614240c40c851b64047f93a338428899361423989d11b16c36c7b0c140c2143c9260930913cd1b20648cab37c27448c274c921e2048290d1ce23c2c4739fe24655a0615648c73a3610740c1e51319e48c204c91aa4d8728ad0b92ac589260f21f44148519279837c7920a3347b9b61b63ccdd04090912a818db3c48b08093a1cc7a9150f50f626c8a8da0cd40c3145b13a3c8468891320f61ac9d22e1ccd90530e60e621d030871366c92207d48c5891608a1e4474c511a3547e83d9ba0e67a8d20961ec4d87307945c7b84321441c4e88d1be3f48b84689948c8c88b84d43c770f709d48c4c88546c1544889d0e64143c9230794648b84e8911aa3784891a0c5364ab44c2ac274530e63048d91707922a9183ca265e85e92311220a589267588f9e2818349ce2846e82a91f41415c368674642588f90f1cc23c7d0492ac30cdb0369861cd0710f24440c349010ce1f4618ab1221cc359fe0f91e47b84302e35c878250d71223d46689e36c358738ab40d1b0c30fa3fc8d88da1e8b8318891f23748b87326c11a4548c91743c328791ba2ac7e85ea0e21e2ad031fe7582446da3645c8288d8878a25583489b40c375071051567f83986d23cf307d22e19c6c85110f1162448b87d3247f833873284224790791224683c891242274ab44cbb)
(br 117
(br 73
(k 7 22 0x22e144868f51ae41d1b08e3dc6b8f520e6e8464ff16c3847987539c41c650450e221c7aa0a1fe3c48b8c51ae4143f0d71ce1526e8be1ce278828e71ba45c8f08f2d433445c8f2ac46cdf0330df11e7386fa322f4828ab44c0ce7f8f70bd37c47a461124147a9190ca2d4cf09f0b615227c8f19e6986b86b8d211e415070b50ee255131562f50f)
(br 122
(k 7 20 0xd626c658798d2156409011221728383cd173a43cc8b8663e419a2442b0be698b10c31e6448699ee1172443688b1be2987b85f91633c4f8e60ca27c6f91902f9023790710d2fc55a060f31142550321246c39891162206158f71a62250f1031ce4844e87304522c468399222ec11a2286c8564650f06d8be69a260c10ee228f70cf13e46c4e90117d23)
(br 129
(k 7 15 0x20e48c5885b0b14550d07f90d2fcc51050771e42c882a1a1bc23a321be4447e90120e3cc1ed0539c0f327ce719e37c8b873a3248cd70d70cd464809071191ce41cbf0873fc41c9f079484f108ca1a1042c867a024788c90d2020a21e4a508e35c8984f8de37c1bd0712a7488990719645c23895095122214c50792641bcd70710b247a1e1c24441b8e513616c16c9d2d42e44c88f19e3a47f8df0911325f836a3248cab)
(br 115
(k 7 17 0x10d1e24041c4e121244422c399e605a1dd1910d05a3f4309050d44043882306a2249b04fa463d83d86f13622c828f311c48c878b1232414899ae18a374829091fa1c4899011131e66b8388491fa868ea24644c8d89f13610a4e87f116082408951ac1ec5487f21215227c7307f16c1246b0f326c26c4fa323e88086e8a936c369190a927c2c48b0910e28691e13611e898df1fe43cab)
(br 59
(k 7 13 0xd4359ba23a6284ca0e1b22fd0910744c4646e8951130d5110c53e44248c8990ca0d44a9131126583c8a50fe23a428b517644c484ab4041acfd0511c2226424a9113224808c111920436c4d8c30e64c8358d31b6334489012e4274ab4343f43fca508a44c6081e48d3648385497a2ec3fc8712337ce9)
(k 9 20 0x528950e10d2898810e60b62fc2fc7b2a42fc3489f1521952312314a1f423443c7922c4089b11b1fa4e9721362ac878868e614c3fd230e944c8491210521e5d89b0b61cc990f91e21e28c8b116a08b434909192a411a54a021022d445845952748348909d22a49109f1d2202458679523c844cd711320213c7f89f1167487d22405a2489d26417a788a920a116274bf424cb06d21a12245ca90b120443c950e11121e48b13e6983586f9e60d619a0e35c6e9052ec1b6218b60dd3cc8b11726c2328b88c912298548f32d41160784311e2244f89134c10c298f61a6224799172ac434838829521c2459191623983c8a90a9464205070b54042ac890891b64c9ee1623dc459010bd2244f89543c4142364349d34c3784e8cd2fc334ab0651565e85592a16227c6f9aa2424648d08b17a36c5496a8984a84c8814348088b91a1024786687f91712a549d261a221ae3141ee728ed10227c1eca922e8c895099232194728f911e17a314729111ee4ea0209f32c548db22e254c3082a022c42c5191011e48b8bf19a5c843c991a62c427c6b9f22329182585f8b648c3d9521a61cc890950aa1ad0108d0b62c4559728690a0761ae4049091921a2788a88489e434464ed0763a47b9b61b61b62950111e35c659f21da36c6e88c97e11e7c844a1a32c488e51ae2c4590db21a24636c530db3cc908869f21863d8bd1b41c4868891721fe8c9211d24084681ac811da35d1908d36c122468b53a42744088f4345ea2e23a3cc44d0f0bd4046982289e1cc728cd08935c8b0431861ec8a83724223621c5b0530861ac8b8b51326987304522c5d95221a404748b50e92fc658234591d21b5190f71d23887491211a35c30c8f1123dcdd27cd9))))))
(br 105
(br 120
(k 8 17 0x4043a51709f4148488b90a3e448cfd02946b1c2919ce22e498708dd2124746fa220e112242490a46659be39c36d1f22e4844a8768d223e5287310e0fd47c4789f38445cc33cc0fd212384e748cf50d123e48c3ccdd2022227a8cb10e7b8728ab1763cc4687094a4042acb90bb3d40ac498cb244424c341c2ec4843c87f16c32c48899102254530e624c3dc3689d22c214398872ad0310923a1ea5f873082414094d711d1324388e8f51ac454a50cf09630c4399a04b1ae158932551b)
(br 106
(k 8 15 0x45c809231ea1d28fa02479d22024a8e10914344f881152898848c923e2e46e8e53f44044f89521a12a36d1f1ca2a4df09f23632c5d8e53e40ac6e8cb1ca4842547289f11648d0112322646cf91211130ac459233d456a1e2021fa24ce10e13e4255131524442444a8932267488989136c3e4458810c3121234953d50703f06518c288e10e912c3a4730328fe2a43990144c1cc469fa2423f4a10a11221b4449da0da22cab39c1426d88b15248c2a5131132fc4f8158e107622c3590210227c549012468f8809620a932c358f924cf7)
(br 134
(k 8 22 0xaa1d9d22042ecc315a1022450508b2fc8c81d8b608b0eccd1050762582782897e12266a362ac3d43a4e71222464f8dd0a93cc3a51d09f2847c9961b246c870630fa2ac8a8550b622c258dd0e61122448e99a11a618873dc214489b622a2742ac8d0812462e48b03123c530658d70ec8d87511a1d23cc8d8a223e648f904614ced0a913e46c35c8e92223c13e279020ce1dca108d97e4388d44c24c408871a223c2048d0a230445845a263587c8e12023dc6b8c91b212221ced08b39cb1)
(k 9 28 0x39445c2b5031f23dce91173447e88d22a40c908cb3a47c8d111f3f48890f23c3e44788a9026e88fa0a11e0e6528ad10934482a321e640c6f8819024147e8f72fc48c1ac6583687d1961d851126478df08d3dc409213d4244408cb1762c48ba0e13e0c63cc814743cc4542545a91e81839a4611e22d0f07347c6f91735c32c7c81f05a1245d86b20e22c6da261ce206242399ea454408399f241c828479033a42d47e9e62b820447a0e3d4818478f93f43e4730f53dc728ca404374688e11ca3a47c90104b4649087a825a224748b9132321151fc548a60fe90845c8718cdb1151cc3948b9030363e48a9261012c4394d919e1a28a8f51f245c364429b60b6908761ba4143cc898cd1ce908f51fa43c6b0f52121fa2b5031ae2422b50f1be45c45d1323a459720e13dc46417c89172364569ea1ee41cdd0e71ea8286e8f52322e4f90810db2068889121e284909ca1b63747a8d720e1721cd211f27e88a90516a374838df1fa3945d8cb4049d11f06337c838e71171e637c8e90522c404459ee20241c7a8e70ee3dc45a1e1e6205151071ea1942651514212a8091940c294428ad16a448658fd1f235c8093a1d23647390113a3f47ba265583448f2021ac40c9d1162ec6d88f9564746b8559e637c8b90f2262c4ed09f15a2067391d1f20ad39c81a2620a6e824cf914a8783688e94a1ae5a89510a1f4f302f9b20a22042b2222142262f9190d28f86c9261b2569ea0a21a44089941c20416909042344648750d20d22044f89547c899fa0750ac7c9150851328c9210d12b4ed06f8fa4648b9030f912640c351ae39c7e96206936c8886c8a539c679170e73cc39d051da13a2a44c89315c3f4b11ad1b))))
(br 73
(k 9 21 0x11f19a458668e619d1309b2440e6738489ee3644d9820f6454a90bf2d446c3388b33c27ce510d3c444d170ff05b46c548e741c22c284a935c0bf1cd0f07b12223a8d9131527b839a0e1e22a40768d9ee2d88a917236338399ae6188788511b3dc898788f724419a3588d2a42448b16a91833c3d88b13e13e6083b89f46d131f2374df11711b0a13dcc107937c1e44690a0e513e8d92211a5488d96a11a4343c8f11ba32444d1b16a459e612219a278878f209e4284890d1023e45e9171fa2145a8e60d2244848cd1ae384a90f71522d44310f13e47c7f8ce1ee3c48391d1fe454488748f32d47a8fd06797e35c3146ba1e3ccd91ca459960e51b46f90f1b2116918798d72144349111732c43c659071da384b50d723e48c4599a08b2d448a265586785f8739d22ac6799a2d433c2acbf23e41ce50cf2a40da6787f9ce1d245cf72260da2a86512317e39cad10121426cb50f53ccd90c50fd1944a88516a7084090d1ea16c5f8ab20221a8f9be1b23248f84d9fa0f2768cd3c41e26691f0ba1164a88535d03)
(br 121
(k 9 23 0x762361522d50321e0ce1d8c609e36c5a8d61b60c68d8fe0a930c358b512c1e4488b514c24419c1ac851227887f033a061fc244b53fc2d48f21a08f12c359526582144f0ce20619c790572361fe3396a4d86c90f07f21443c910d9206304488ce18a102609ee5587b84f90a2fc90842848c9b1420764488746c2144b0d660827cc11b23f842a1e0572f4829520da2145288185611e1d88d8964882b8f906b27c4d96a10a3047b9563988d1427f8e11a236c738a50d11c2414378c91ce6084a89089b48cf111223e4643fd011b63a41d91b4542447f8e541c0ec468871366e8848e12267c88d8dd20e1fc8b8f11fe122548e711b1fe44c84a1e246338e61c211a7f8f118646c11a8c8531366287ba0e1223747ca3a236898488f71c2394d120443c3c4469fe2b87e8288fe1bc2f9130913fc8f9560f227c8b8c30e111232c549fe1b6838f921e2027b8e523c3c47e9151111823f4911520c92442548f11a848228ce8697620a1563c85288539c3043c9ba1ba1e4124288ff2acbb0628f24886e9520f2224549e22123f478878952152869152342ac5483897a7b87884922e5a88f87d1222a45c88d32422a288c908e1ce8188d156729160e63e42988d0691f2212468870e60fe1cc6e887474bb08711a358359ce12a21c6b8912ac47c9187910a2443247d22c3b4468cf1fe1fe8990f1ba46c5a93612322c738730f22d46e89b27cdf)
(br 109
(k 9 18 0x1171ea2b51b17626c8388d8f11c241c8b03320e7b87a8f71fc2ac869be0d93dc83a3e91816c3587f13622d2339c0968d83d9ee2ec1b43b0f70bb0ec3d8994843745d8660f21f24289d0e11fc488a917639c5b1231ee35846c4c88d2ed0709126cc302d81d9862451b16a1865d82da0e22c1c4908871ea16cf711f37c7389b1ac288f51d2264708f909d47c4d8671be0ab47cf70508d673a462185483f9ce41c3647b93a1529185d83a8713dc911231565a8cf08ba4621c6b90722c244918ce14a3d4848b912226c7b9be29a0237c0cc7f1f2246738f51fa43437d0912322c35c6706f109414558a11da3d51b12323e32cf712323622d0711b23e2743381d8de1fc478bf30c3dc8f96a31837c478f21f28d81ecdf1563e45a93a1f25483c844a222d4658ce2362a43e47696a39c6f8fe0a537c2249d1561d25a8a910516a5d9168981ec650349ae7885f846116288788de2323c81b81da0a738118692ac23c264790911323f83c8f60f6548be03e0b66b86f1d211c9188f97e1e4529071564382745d88914c1d8ab18641ca108723e2fc5296a17e10e4e8619e235c16ccd09941421c8e8670be5585696a06f1167888f2a4cb09d0fd2fc3f8b507f4143d86f9ce0bf1e48b1528987091708e1d23c85107948c8c83da0a1ee738488de112558b526d03)
(br 85
(k 8 16 0x1ae1e23d4df03997e7f9071ee1ae1cc3f86ba3622c364909ee0c23dc8f9be9182490f20247c8b8919ee1ae2688d90f092089070a25d83e44e89135c7487085a9f27b90710f33d130510f73843845a9f223e6f88087ca26768679ea06a4d8f10bd3a4304678df3fc41ce51768184e91b19a1e23a50310319a7e87f8f52b44c8c908519c488e940c6887f8fe35cd90cf1ae3648b8dd2d41b444cf9102374f710322e244e532c0d28d828a063fc7b91f0761ac40c9b07332c32c5321e09e0e6878669ee1223047f44ce7)
(br 77
(k 8 16 0x1ae45c7f86b1023dc0c67f9231233dc838399050cd2f4e746c18c828fd1fe48c8399e1160e68d891a1e13c3fc8d9761768b86709193a2d4d710f41c828f732c2147f87f8b60ea414e709e24621a4c8e92023d4f706d41c3fc46cf720e659860730d92651b37c41c3987f916334748bb16a17e4443c88d0d92d47a88d9967b84f8d517e264df07311637c839ce8997e06c41cc921e17e788ff0d72d45d80d9ee1b235c32ce90d92fd2301b17e6f835d2339c32c6490f05f8ca6f8ff1ee2d417e869ce3184588504121d0506f0d732443c7916a37c738f619218c378790f121e4384397e39c2950530d03)
(br 101
(k 9 19 0x152848789161c24e8bb20a83830d090e647c8d8d93f4385170cd44c2a42a48b10a3645d9f211b0f12444249d41c708d93d49920e1fc5d89f11646c3185322e3d4619ca1fa30c399231234141cc6ca262328d85aa121167c82788b3c443cf535c07c8983308e1bc5f8c323e33ced08f88b2d4e90790790ce668e90d91cc224f11162261e48d8a11125d87888708b3343987914208e5d93a11a2fc8788789f3c41cca12443a47685321a5a9fe0f221a4246b1121e4198e92ed230a630c398e52261c21cc7287d18613e1ec479fa424839132a410c2a52321421a5d8e515244c911190f227444c8b1ba21e22d2311f3c421e3c8a91222251b08b2341fd050330a61ccbb334e708908f44c168551131f40d6898431e22ec8d1021fe154839092844c86190a0e63fc3e9161162d51b07d1ba2d4829191e216c8708b0c31b4464890f141c9107317a152898f91ca8e8345133d4f70991da414878f717e3245a8a90b509913a45c8d8a54645687c9ea1e2809ca1e20aa4e8789222a4cf0c920a1ca6286495a1ca3c9010bf48c32482a3221a3248c87943c5a8274c917e20a7c8b53dc4645a854a0a47c4048c99e264f136420243c8c8a927423e8c88912a7887891e45c2546f048895324254f1434464ff06493a3e4838811fe2ec788ca102264548954141e4808449921948b8438de9183c94a708898a91322548b8a50a917e25505091324224b53a503)
(k 9 19 0x6b88291f1947488f99241c1ea404cf18a1d2728cd2fc385130cf1e43c52305f8ca4047f87937c2fc4743c99e2266ba1e17a35c70891091414808e515a1d2649ce1131444385b18a17e44c838ca7b8749031ba3a48da3e3fc1ccc5202434819ce34440c39c733d43dc8da1e14a3fc39a0e0ba3fc3c8e91421d2548458812122346b07a8da41c8087d3dc4ca4620648d1704589f1f23448f9921029188d06b1c28790344c1fe285130c648c3548a8811e23e4319a221a44c7314a21a47c52a36219fe9187321a47c48ce71ca236788ed20214c3198a14a3e48f83b102434648f13a4234285133d406622c31a461cc299ba6f848c431ce246284ff22222c8d84a899112204630a945c374448651ce3d47306622e43c5307a9422d4828508b520a1ec530550d239c6540c3c4738911122466e88d04f285191051421fa328328b5384768f944cd72ec1ec0ec398770a65d8478fe1763587887f13c48c54a0e2462d81da3641441416cf117e0fe4687a9ba1761fc670ee0b62443f8bb4441ec7a91b1768783987f20a23ce73fc2745490721214287a260e639c2a50f11b2140ac910ff06f43c8d9131fc48c8d8a916c152878919ce44c8b8dd0951025084a887234bb35c0761ec609b22b4809070789027a87a97617646c7a9ca23e4642d83b2027088d9da1763b48d8d90891423da260f52ec3b4a111a0ec788d93a41424088510e2343784087644c6b03f9122744690539cf70648f62847883d9da3341cc3d8561421b25f8cd0ec1623d8549427083d83b16c1421d91b0b67384888710a0e621c3b1528288d8671528985087917e748788c922e48c21c8ba1e102508e720a0d24782046f0ecbb40cc3))))))))))))))
(br 77
(br 129
(br 85
(k 8 17 0xae1726c8ad08f1323085c8ad24c32c9d07512a3dce904c9b224cf51cc5a91308e48c7090d1963ccd10d90f715c8b8931fa1ee4e839a02184bf093095126809f6126364478f509537c378af2240863dcd91e6324808e912a1d210c4a912192499de1fa1b45e90d15a1ea394910792741ca488a53042f44ea3a7187784495e254898ff1132147488091e0f744cbf07537c2bd1b1e67689938c4a83a9de3ac879011e610e6c85a9ce3dc3f4689d21de6f8cd0751322247485a8f23dc4a89d32c1e63a8870f25fa160ce0ce428f715e274214910cd16a244648de1d283880a360825683086d45c2268e90f3051f)
(br 137
(k 9 24 0x10117a2189521a3fc9091d04303623d1522e03623a2d4431fe4e88085e05e10c6106a8864044787d1d64545f8ff23a7683387889921a64864a02244454378972b44f83789747445ca31052d43644586193a1850f47c1128f89d22a5781f8750c6384b10579ce08e3e90f0e94642bcfb1011da364971e21da4346517e23c39c990751bc3ec64832a2a2942246c97e1da4b89d47c454588e71e247c5fa0a2b8de464648f522e25c1bcd516a28c8387498e1f62941b01b3c447cd907912e3245a8af3b47f8838790ca25cef09707d1f66487ca0a14a2246f16a618219011d204c8a8a30a622e0d9d60ca224588991028783388f284bb0908af15a6491910f2d47f8df0af1222d4e707d344828344e71be3c8344c318e50875842a1e454329de15e244309f60ca2444e8b547c1be4287d16a274bf24c4844744ea3e1f4274b50df2842d4fd0811212844b9fe12e2d48f0f10de2d4ad0bb04a3a48f8a30f25787f8ad39c0d45087d0eb2b44783e92e7783984a9221425184e92e8685087927ce302050d10e6085f88639c5a83a92e1cc17c6889517a13c7b1163e446c264a145425c6f07c97e4f84b95e0f22fc8a91d12e778428650de2444c89d16a8f8748ff23c1e42d46f18e11c354bf07d25c464e141cf7)
(br 128
(k 8 21 0x1ca5f85f92e3c4458e311d1ca4a8bb15e1232fc509b212e1e4c70571262bc4b8c70d52ec858e313c0de19c399232fc63a3e132214528793ac10c338fd1d617e9188b17631c8708591923a47cd91090ad1e48e91f31c2f45089515c14a859d624622ce511d23e7688e92e15a284af0af12e7185e878a3e204568e511f294284e1274db07b1021bc3c81ec650de32ce10c62464386b8c93cc2948f0c91f411c288428ad19437a3e6683e88712a2643987917e5a85e8890b52740f4af21e3b4778408892fca303092a284246498f212a408918b52742745aa2e16a254890b52640dc0fa308d91da3189d11e8f9d210a2644a89d14213a1cd0716a4341bc4387917c1e45a8fb1ec3e43d94613a2d45192e7b8498799022b4144a114a16a3e83d92a264b1)
(br 101
(k 8 18 0x1ea1f44786487542c3b4430ae086838d71154348788593a0ae164164ef0f51f45684ca1623c178d73642d44e8859da7487a864a1a0fa0a42c90d21c3c88695a246434d112121a2044c8ef3a4bb07921615e6486896a1b43783c8b52fcb111d2421e46489715e20e5a9c620a48c4b8c917e1768a90f1210a51325da1638c1dcb50c316a4e885832a468e83f4792c5191210af18e4a84aa1e10221a20a0a12e2bc878ca2427888c88c8b622a8299a0de0de879b613a43c1d49720a7486196a16a1b4b108a8da2144b87493a13a788ff16a5fa3e0ca13a5f92109513a4b83e8f217e25cb51211bcf7)
(br 92
(k 8 19 0x9110e2045b0520b63d48b90f144434bf1230d407310c8b8912fd1d03517e3bc7a8ca0ea39c8c8931121ea464d913a0752fd0b10510e7188e08e3c85f90708e3548b8e32324b8788f50ed39c3d4510ef1ea328918d10e541c7912321246cbf12e2c87590f0b148c4e8e121241420497075132788408a312e3344e9ce1263c9d21151d4878569da184414579620ea42857912182214933ec16c5f8ff2fc8292306d424788ad13a1a4471c206d0ce5f87b0e617c34a3a1e62882d91d1fe46482878a46328408851622743d8458ca3b45692e10a2043d86d01d1850f12321e1a42888c97e25c369860ea17a448f7126236668ed15a2c4fb47c2740f2274e54749090510f13a3bcbd11510e8684e91d3d41e4ed2843b48287c95a4643d49d06a22a7d8288971b22fc6897a17a5083b443434a5)
(br 119
(k 8 21 0x39c5091229450a3614283856a2a142858889091d6334bf11122a8288d99215a3a4f11ea14228c828bf1123a50d11b0950ee5286f86d2c449a3210746c588748ae3c46f92e1b211e2946887d2c50f0a120a2548783c8972c4668c947446423283a3a1624b9153dc334488b120e17e2844b9aa1d41626088f1f424c8395a1ce4a84aa2a03612c6184b8ff18c5094a9083646115a28486857116146344750de30c364890ad24c7d8708a111e28cb148c2843a87d17a42c878952bc3247d832a3a4243c4510c116c16c911231bc1f45692e19219a8c90923a58864857a464484b8652951f)
(k 9 22 0x224224a122e0d44c88f0ee22a3e83447746443a12509c635c448430fb15c3ecf70b12fc294d10810451f68e8f92127a835c7917e1c6158f51f68c838c791ea2b50b1342ec1150b11d3b48a8a10c91be7d83a97e08a7b8931c62b50d1d23cc1345f85085f8de7a87904d3c4284748f509a6b837856942134e306b94a3cc878e923a454e704d22a38c7499221638c378c91763dc2687aa4247474a321261342b8498ca12628c271ee1ecfb0f51f62c5230a42423e9b21944747507d22446cb113a1b47e8bd1da1488e843134134508f324630c578c71c236c7d8f53dc1ce4995a1ce3647c8c91ae2bc2697610d1bc1f89f11e2bce341c176868498e92c414a869122163a4a110d1d2768869ee1d28383e8d114a3ac788f90813a4d710d454114498268450b524c264f90933f4d909348c1bcbb0593dc639153d441c268d121a56878884a36474908b50b53fc41caf1ce25ce302d92614c2b8630ce1263b8c708143c378df0d2135190ec11c41c7a8812840e88688221a2fc41ca11e6328408a5344464858ed1c6284578909ea1922850d0f527c5905d9c62848f087126214489f61c636c618c91a23347a95a1022d45683d0ca1e44c89d3a45f0bf0de1ea1d89709717c0ecd70159ea1142f8891343d46b8e30e11344b84c8be8c8268c90de25c638e30be8685885f132274449d223a1f4528f51c225c5a84d3441923795a1ea134648bd1623a42f88515a7da3e0b13ec2ec768b13a42f85891d2423b4df1211be1be528b538c1b68393e0b53a44b92322a41caf0149f60f47984721a4143288392e21a378528c912e718429a21a25aa3e11539c7d8c71b63b47195a0b61c6378379fa424909050589f6324650588962ec638e325c47cb53d428c39c9f24248c1bd1f06f2bc48cb535c95)))))))
(br 85
(k 9 22 0x12619c2d8e720e16a6d86595e25c11f24ce710e4147f8e906736cc70933bc12622424cf131c6c849a1e1de2788aa3604e41cb512e85831c9313a1d4779150e9224394cf1b63b414d1f37c39c39c35a362fc8b8409b62368389709337c24c8d9de1267f91f18c0f233474a160ee17ce70e93bc5f8814046b8f11de3d4868891da6d8828db17e838498db47c4145f9fe1ae264428ef11224c7f9be0fd2fc86a363984146d95e19c24c429be0a6638448612363183192e7da1641c5e8db1f2394678fb0c73fc77849a1e1266c81e4931123188090b18a1ae8a8ef21e474730cd0f22fd1b08945c46ced3ac21e6284e90f15e858610eb09d43c7904a98a4288b92e21e6c84b9f615e22e3ca023b404c25c788b68f837d1723e1be359fe21e12675a0e1da22a5f90b10e47c40a367988683991921e1e6658631260c68d879a0e2d4e50f325446c3c9071227c847c839961963998e12677843c8112a3bc2ca161ca3bcfb10d1171cc8f8d51f641cdb3dc1e46d88a91f274608869071221e4f70db1ee5a81ad071f60d68f87921a42c7495e1ca2448a9112163ec7991f21a4b87b91f1227783dcb512e8b9c60f70728b8628ae1dc3e4d90e52363743fccf1ee3ec8f84c8f745c6109543436433c6c8c20c21ccc50af2363b91f1ac31d0b11d1ca1dc4a8bd1a24348b92615e2d4799c61b63dc6c8e93bc1e2309172163f46887b8e32165a8ea11d1e45791b2241943dc730b52542285a8ba80a4618e27421431c8a9e2124eb0eb0d112497042c719e2304eb12e13c2495e1d636c6889522e33824d0f2123dc1b8af1d6182474c71fa1262bc4f1172143446d8ef18e3ecf11e42bc2049719a3dc3042aa1a0ee4e868a2e1922b4868dd31c730970ef3ac578f71f21de878c72441e425cf91de14a768bd10a06a2849104517a24cc70dd264d908909a36c41c9d0ea3dc1f2718db1648b8d12d513)
(br 137
(br 117
(k 9 24 0x6b126318db0633b436c3b0db12639c768ee2421ac478ad1d21dc6da160b114a2d47688d1e618a0218a18e1ad2117e36c3e8af4541e4708f718e2b48b0c511a2b47a8b50c61dc6a86a87d2423f45f9de13a39c568f716a3848b1213b412e56a0a2c82b4709160b20b28598e1ea7182c8cb0f731c6307924c1643199e1e22345a8dd1dc10cdb45c891d2242789150f137c224d92320fa484d51ce4040f22bd2136c3d45f93a0566e88b9c61211847489911a5c8778f346c3c47a8dd20a4048b18e0fa569021622423e85d11a2d45686b27c1327b8b912243c4488b8f722c8a9011da0fa4f88b9267d88284f0de3ec2f8ed0e913a25ccf12137436c264e9202578638970de17cf50c722e5688d845a422744897e0770ac8a8db15a8788a9170d60ac708bf1f612e2c8578ea12e454ad08b43c489720d611c7687d1f621e5a90524c176454fb27c21446caf24628c488918de7797a1822361386b0d21ea1a47490148c48c8897227c444ed02aa1e2745287d4841f4888811221a44fa2e24248c5aa3214a2745a8ee1c63dc679960993dc3e8b539c2ec398b50871e44e8e92b448c23cb51f6499f20cd1cc5d90f23613c2a8851f64542752309d10a5783188128c1f4378fb0d2488858f71c231c8b0669122e4408b125c11a2252123a7685d84b9e62442c91d16227d1709d24d0d)
(br 123
(k 9 27 0xc67991719e2fc878e10914647797a074738451161de2c85e9aa1ba2d4608cf22a464d110b22e464810fb22239c38cb521e3b46a92a19e3744b91522e274608a3122868689fe16a2324e88b1de3346c8ed0e6204478f11aa45c7f8b9196434878913e41e4468dd31c3ec5c88d0661e43788f1c62742644e9e218e38c7c8ed4643c4b51aa25c3cc428931423ecbf0971c23e50f06f11e33c5f89521e65825c6110a5781f4478853742851539c25c738bf0c61da2350f0ea3cc5888b3fd2111509e0ec228d90bd2540c25ea420873ec3a98e08f2f43ecc712a8b86186101f21e5d8d905e244810690672e48b90122c45c638cd1028ca3a1622645087d0952f41a8fb0bd114244651e21428a83c521214454cd0a11211e4408870fa628458632d41ac234c51421f4438fb35410a908a113233a361f225c6a8cd0a63041383e4690d630c31a2e04e18c8b9021f218cd108d142274428f11f26386689722c25c509de1de484ed0a113a2047b0f31a22ec8096a8f85f85098223c4845f0a1374205171de0f23d8284429828f8304a10e622d0d0ef41c194f927c1ba8a89708522a3d4408be1e622d1d0bf334178888e91422786f0429fa2746689943c2048f09911e4f83a84f8ba2d47f95e0ea0f65f8af21e21e4089f0811c44597a09f2fc459f622e174328508ea21425c6c8c3274204f947c2844989d12a2bccf0650f23345889112a7783283297a1745a8dd21d23)
(br 87
(k 8 22 0x779fe3bc479ea1f4808779422b43bcdd045116748508ef1d23747705933c48cc504b9be32c7f8ef1d2375170b90cf3143bcf504718c204a11ba1dc2842c87d36d210e70fa48c1b8491fa4148a89116a4f839c859162844c8dd1c61ce3bc8b88a4245a98e06b1322848515a1d21f51705f05e628b534418a798ef1c636c768629ce0c5164971ba1763787498220e8d8b52f43bc1f4e71da0ff2ece91b60e911c3b99e20e6288f0f31d250a1e02610a25c7309710a8d85e93a4247884f88620242c8b22a28c3c4910910b26389189112e5d8124570c61550f4341be248691da1e442c679122ec39c6f8bb264688458592e415ce908f24cfb10f10f0f51de798d91aa3fc658199be6488688d4041d2468ef11631c40a3a11a0cd050c921e3442389920a3ec5d1230df11c7d8d61f633c4588113e3783e88536c434469462d51f)
(br 81
(k 8 19 0x1324e8ce0ec808bf0852845e84e88e3a433c6e8e31f637cc516a45c15c628fb1e26a86e8bd1f23ec8ba0a20a2543ccbd2422d46a91523417e7d8df0fb3bc6786a9d21163644298a668285171023fc9083997e18a6a83c9e21c6358879f67e87887a97a3e41589d13212e628ff47c3441ac40a423fc678ef08138c4a868a3e1a2458688a145c2646a8d122e3bcbd47447478834a362847384c8f1404858fd22a1f222c4e8c11de3fd1f09d1aa2fc73a421fa37c788f945d0d)
(br 111
(k 8 18 0x23e6386f1ce3ec6d8a512e2fc3f4528db11a3b4678ad16433c7706b22c45cdd09313e36d1503989246c45c8b0ad27422c970c93f448a1a23e05e2b4db23218e8d89909745c868f12041122fc7912225c6086086b17e4348b06b14a338428911fa2d4d50b512e8b88e8670f23a47d92668860878a364748f9153bc25c21c1948910262825c678ed224751ba13221c3a91a0733046e90a122214d50672d419c5f91712e304a506714a3642a88110a184668b509922c6789745521)
(br 93
(k 8 18 0xde0f2365070973a43a431cfd08b06b1126189f3c445cf93fc2942344f9fe7685082388f0fa344868f91d26591b3743a41ccc743c344459c208493a1843c9d23541dc7f9da45c43c3b9c22166e99e04946c7f8f50c93742148f03390122a334679123291708531c1225e88f917384769e217a48ce90f10ca49842891354fb3c44087720e45c25d230be0b54848b91e464484688dd22e8e89f10f12e4542252143443c49a3612e2748790733c2044589d3fc1124586712a1dc4f91709910a284e11172751f3cc0667f8970ff3ec25d1521a12e31d0f1e21622851d0670fa4351b12108219c5091d1268f9de12246c8b89089127412a848d922a5a87f8751a21f4378ef25c1f43387546432c8087d1de0de3bcd91e40cc798339421643e8e91cce3)
(br 75
(k 7 17 0x1ba428db3348f8ef1da39c2751503f0c62f44e8cf43c274e91c642447c2b86b21638cf10739f63cc7f9071de38c8a90946c0fa1b90907d1248b83e51b0fa12825a2a2367e8688ce16238c911e20db2145e86d942879821923e4488629fa3a4798458d119c808ad1e26c85e8718e72167c8d121e0be8f96a04a4648f92124603c8e8458730f28b8808750ec2f4ef10146cc7)
(k 9 21 0x308e613c8689d1cc224f114a4649099a21e1cd1b0a54846889f1cc2790b19a4548796a21e0ce4991108792642cb52421264e8f22462946e90b0732d41cd2122a0a543c6a93a428908850450ef214678812420a63ca1e2f413cb50bd274d904e91b3348591f1b219c7186d96a0d1214338bd16a47d1507348446c27c733c4c10671e20e65a89d1822366c84f19e45c91047cb51cc19d1510f0e6484f106716a1cc8599a0e643c8506890d23a3992207989e8793a09833824c7923e126214672361861f49d43c1cc18c879f224c4f89517a5a86689d24443c30839a36236489820f88781f23c8ef21a46d0f22a484cd17a45c13c910399f22f44a96a2740b23387312a2f4c10ac1cc47c6089521a214788550c146d0f0f20e619c4a89f17a36c7196a0e6488338731b64e86e0f21ce1b63bc79334848ff0734845e90d08f1021ccfd0329053345e8a53c43349103eccd1e41ccc146c19c850732745a91710c2160ee33891334278c120e45c7e8468a11ba48c7d8224438ce1dc408c239c2846491d09d1428f9228a8158913c43bc468fb1ce3746c8fd05613a669090ce3c5210f10ef43c8488489e14a908849fa19a7d82047c99a308f21124748c8648ae36c47cb91323141acd908f13e47c630ef24c850931c61a43a90708f1268596a0ef1e41e49f1fe0f28789192119c27d1f0473041e49110d07548c8795a1828e8e66383c42341d4674543c5012366387c9222c43fc4891b2423cc748db22432d070ff1e246c768b13741ac488359e22250f10108918a4547798e7e84544298a3d4358bd1da1e2858b130422a308791e2335090f119a0b21bc469b631c858789fe19a7493a1e636c8f96a14a4743d4731ce3146e8ed0dd2144247e8a51da669053648b))))))))
(br 121
(br 145
(k 8 18 0x2d82d99a19a43c790951ee0da2d8c21821e4671021c47790d1263fd0f18246c7308d0f2758758f72321cc8d88b9f61d68690a1b24548086b23e1b27b8e30e346c43c952744546c90112a3dc23c4a9c65a98a2c4808cf13a4347d90710d43c43d1f0993dc1dc710fb46c779161b233c4a90d22e21a4e84f8dd19a4983c98a2c4314f709f1ca434588f72125095e1b21e44a86593a3bc17cb11c64b81e4f110a2843c49d2360b509ce30611324082a87e99a3848e8f53442044c88b10a23443a1a1322d44288d4641c45a92e11a26445c57902274c10af13a46c869092542145089d11a7f97617e33c5789d21e1723dc5789d47c1e50711b3bc1dcff11f3c4a3)
(br 143
(k 8 20 0x22a41472976334458ed12a35c434f503998222cdf0bb3fd210993c437c448c1116428648f10c323a738a10672fc6c8908bf1bc9d0690d6414588950bb10a3e87d99a13a22c3891139c0ce4e86d0e65fa3622a3c4484fb12a1f68287b8fb1bc7a9072bc454498db1f213a4a9010de12a2f96a10216c4790d0cd0613046d0e6102428909161321da448951b6578909e21265a8338452750f10f17219e378b51e241c7f9010512fc7788a9ce3ec41c5f0951027c94613a40476858a1a19237cb90b9454384e50449022f91b08938c204449211627782545f344254408690ea2250b0b91127d8274810ea43c4285d32c97)
(br 141
(k 7 15 0x18a0b6468b505b1020ccdd0de13e5089089f20216cd73245891911a242518468f2284379de1be0b6628f912a11cd11261848a9822f43385093a1e44346b8a128c4643dd21214bf10d15e484519191de27ce30772321bc8e88c91e1724f8bb0be0fa7185888c90a7785c8b524ce710d1213bc8e8a118a878878c1105484428f915e11a519f607d4444787d8bd4843bc850b12bc97)
(k 9 25 0x5a9ba198e70e641439c4ea163848b80f9021ce788888ff02c5c833cff0921d27890b1023e47a87f93a1fe3c47391741c414b916c4448b88e22e146838ed19e1cc478cb20a2e4858de0b63c4658b920211c73a2a1ea41c658d122a8787a9071be2bc5191720a39c8a9c61fe28c8b90f18642c28c8b91a4147884a9ce21e83840a2a8687e8cf1fe36c5e85ca2e4147c815907434688e321e4448a8cb25c11a8b90f20e33c4b9de21a25cbf067a1e3e48a8e31723c48386d12e45c519f60a31942f9070921fe3bc3c8df38c678eb0e50da2143c8c12e47c88790212e1e48f021c7a9463046d09e22c428974351907493a45c7a81f07b93a07c810e91021d87a8ae10239832a323441ac7487497e4546891920a13a83823105164b909700607c2b8af1763b4249f613a2d48f0d10dd1f68b8b51da7884785e9723747d89d284274409ae0cd2e40b67a9152745787492e1428784b88b15c204731da23c828f110f11e5a996162254ef04a9be2d44e84991e2bc4f8ef38c176368af1d61762bc9d0e622c2bc7592e10a7d8a31be8685089d0da2fc328f120e25c8b8608b913a428449da10a2750f05f2d4ff48423c264508479627282850736c3d49d0ff12e2f8718ff27c3fc838db13e2648109f1168086b9070af0a46297a1fe688718ff3c4274274e50e327c2d4d109d39c1e48b0df25d0b08f1e222c4b8a31be7d8464508e23d41d8d118a0e27f84c9963c425cfb43c43c3c89d1163fc788e312e28cb9047a1e22c4b8a31fe37c589de14616c3988b13a2144b8f11d637d0d0af2421bc3c91917e3c4518b508943c4845a93a13a3d4518af17c23cfb08515e1e49745d1d))))
(br 113
(br 81
(k 7 17 0x8e8de33c31d111a23ec6f8678df16a858af0e53fc1422bd072023fd0d0eb19e3d47d8df1fe9084246f15e738578c71b67b83784f18e344808d70a133c578f746c4044e88e9424342f89545c3fc8d8911727786c89710e2643e81ecc92543c4ef05f2d51f)
(br 141
(k 8 22 0x2e4488a51c23ed1518a394439092324741e42b4fb23239c488468ad1aa7782793a90843a3e0eb13c8b91f10e4b85d89092e184788d906c8fa1dc8f8e712e4e8908e618e1dc8f9228283b8349ca244648d70f210e8c91d0fb13c808509de338b508e8c24846384c97613431d150b53643bc86919244809ee0d631c2745686512211a628331ae9089092e182438b50ef3dd2306d12e1764e8319222426090108f8ce5a8498bb13c2d4499be2467b92a15a1ac6291f1ae4343ec7912a18c908868ee22a7795e0a13dc8286b061254484778f21ec758df0610f61e4c70792949f)
(br 117
(k 7 17 0x2d482879182384748fb10545c4551112e2228483ca321827b87b8e910227d1d21a16a2b4528990f72444489748c3dc32cad21c3c48b8448810a445c731230dc3644493222e1ee41c99454308df1da0d92642747309e4547685ea2e0de91a161f61843290511a3b4ff07925d21)
(k 9 24 0x8391f2323c49d09d45448c78834a3e4883986122a3644fa422422446c8f212118247c8e9221846c8f711f1b23fc8e9172744151509d1cc4648e8f26f8409ee23a4e87515a3b464a2a3646081b89e20e48c368f11ee2a89182b14211c3bc611be3c4670d915a39419c47a3a1f63dc789ea4888a91d06d48c278f13f41b6368f713a12a30a120ce2747b8df1fa13c308b623a20e848f2246474828e90f211e7b88e86b47c7e8e60e61e4338399ee4242b5170563f46088e8d11da3d47d8c31c28a86086737c4ea4263841c7d9ca2468e91f0e93048a8828910d92123a8e92020e67e98e21a1ca8f8fb232454489013dc31cf109510e3a48a8c91224048691d37c19c738254673a465846a2241c1e4d50c124463a424b86487912a45c748f51b23fc8083a9ee39431c529fa18e3dc8a89e12e2d87e8f71e23382da162023987486b9b62547f8809ee8488b91f22a6f88b8db0d62542546c97a2647fa3a23e1ee6c86b0cb30c5689705f1be4a8dd1ae9096a2120911bc9185096a8385a9ea2246f8468ad1127d88689f3fc41cef06f08f2346f8b51f63fc37c4b47c17a3ec7fa3a2b46d90d13e7386790507e1445e839a3e2d44ba161b616a4a8df1f647c389ae1ea1cc2b51512a25c5aa025787a88e86d0fb4845a84792e8b8af0be39c1d2909191f627c2f9ee11d45d0d05f2324840791707e0e24048f0732424f8af03f0be27c579f68381b45f0ee4147b9170ea32c4687d1ae3042444f8771f6268870e20ce274728b51f64a8ad1052bc32c7347c1171bc890d61d44548f11527c484810d9212384af0811cc1027491740423c409ee11e8c83988911a2551f0b51221ac6c8811dc1b43090e9184a890a2e20a24452a3e2b445c528ad0fa3c9de0fa3943a917119414358870811b4404388cb3441748c9050d67782bc9127c25c5088d16a424f73fcbb))))
(br 97
(br 145
(k 8 19 0x42c8f91b2d4518f523e838971160ea65863a1e0a243c42c871160d61f8639f607e519b60b51d4639fe07e1d44586b102254e70cd0811d4484d51ce46c7c9ee1822444291f21220e9083889343c3fcf70932d43fc7b83386d454749160f5474a32643e46b83684993e7d883a3e1ca2646a9ee1ae8784989939c08e3a9fe5d84e84a89f09e3c4fb0f51263dc729fe09e28c339ae18a16c518f516222ce919611e2747a8f736c1ee3a8690f71b51f0d71ee8783691b41d1709f06735c6d8e711e0ce7f83c91611a23c2f98e1228f88f9463b83748d21e39c338db0908ce22c991ea56828d0104f2022c4950bb0da8a8c70c70cb1152e46d47c214254809ce36c8b3840ea458458f21b42844a9ee1ae284910e128cef)
(br 141
(k 8 21 0x1210e718a7c88398e27c72883a2e20e8590f1be2845686e9a21ce1da1326e98e1da4f8d11c21fa728908933e51910714220a4c9ee1f24848b89090a224484930a32c4fb0930f7444364499be3ec3643f11742c24d070fb1be28c771428082d8a313a25c4581446f10e1ed1107e1dc042909260ee5083e8930ee22c4387b31d0d39c5885197e2d462863a1a2b439d0f1a235438458a0a20a434508ad18a424df2020de28cf721641c42c519fe1021bc8086d36416c488f920e2545a82d8da404519da8f84590f13a13a838e50fd25c18425ced11224c5886739c22cb5083a427b9960a32544347706f22c2542f0e515c3391708b0a51467288a9a21be4a97612a4f886a1610e45c4c9020951e437877484d7)
(k 9 23 0x10218e242409be2742848e9ee2c43d87092e8b8ed0728e123a7b8908d51c2434828f71f26f8508f531c3e45a8971763dce91da8f84f8951f231c7b8d11e213272a1e0c743c31cb51ee18e4e86d0f70dd31c8b12e838808b117617c7b8930f71468f81fa42242568973fd0d47d091a216c788fd22218e7f86711621a4b86f89d1fa2151906d41c20a478f90be37c788fd1fe41c6ea421a21b463895116878294c71028e8408dd2028a88692119a3f48891d2323fc879ee7382c4c10f6162528891463dc838589ba3c47c9153bc39c7f8ef04309e8785b11f2423bc2187b1f27b87b90125c2d50732c05631d1f21a3d4275172021f239c5a9051da4585f8809ce2188089e22e274459fa3c43388f8b13bc31c5aa0e0de11a8f8f109939c768ef20a51826450a3e08e8b9070de7b8278f722e3a48a85f084a2e6f88f17e4b886815a3e2c44e88f085142358f106b31c174469ee2b50f36c24441c3e48a8c119a244f71ae2d90112116a1983c89110e238668b52fc3742d90d1d23bc288508c51722746ca2a08e16cc12023e4df0ef0dd23c7a85908e3dc6f8e91ae3fc8691613a0b62d4c747c1ac5087710a3641b4c51112547a94621a142778f709914a2447c9e21de2b88393a35c7f88f2ec1e46088b0ef21410c7111f1b41b4a543c1e42745f14a304288a30ce0fc6f04388117c3a8710d220e639150e922e3c82f8ce0d2234868954047f92e8581b42490f03e41cbb11519a3c83c8492124542d86130418a9087921e4281e50f0c71211f25d8da214430790da1265d88513c23a8b880a1e3342ec6386d216528f919c2ec3e4430f619c910c10869822843a8c54843d9ee10f31c8b91f1ca3e421e2b94a41c3c8f71093fc6088a8574342ec1f06d21a3b46e97214a2846e9aa51847cd112a4643dd0d1f23941b40b87123e3752125cfb)))
(br 81
(k 9 24 0x2ece721e3a446ced0e70e533d011fa21a7a8738dd3e43745c8c51ea4048b98e0c50cf2fc1ecbd23e2bd1b0679ca508e91ea1ce5ca0e1ca35c638cf21a7f88d850a0223e688f11ce18a8c88e868942868f51d22fc46c738bf374f70a120a4348a91d1ea47c738d937c1ee3e91f23a2f47f9071d21ca8690f20a778578788f50c512e3d4e50713a4cf05f0971bc788af21e7b83c9152fc434748a10c7264e70bd3b41126290512a2d44b85a8e93e439d1537c2548691710e3a45e91f3bc114458ed16a37cff42c37c8d8a521e3fc435011da42c8f88f90b1ee3b4c11de132294f922e3f43dc374c51763247087e97e39c6ba0e099142908d12322547c9010cd45c8691b15e47c31cef1fa8a9f62321bc41c9d1da4045891506f3ec578df0590260de8383d0963e4338e73dc778448f719e384588fb43c4342f87921e25c25c3798a0ae7d88716a858f641c6c8c107e3ec3185f14a454288f90fb21c768b52160c24c84c9623bc2348789522a3bccf47c33c26863a0e0e6588610a12751736c21a458868e736c428d907fa1a5788390d1643b8f90f91b6204338794843fc1b2378ff41c578f91d27282f9152f443c909de1b21dc1f4ef1163e48687c90d2bc5ea361320f2628f51d221c5e85f42c3a4294b906f4348ca2e7586d8d918a202454cd0710db3d44a95e21e278578c517c47c878de1ee3ac7d9aa05f0de46c7597a3342e9ca12e1e4648a133c3d434452a2a5f88f8750d61944a8e91ae778838ef2163ec8f82b8753dc5d8890cd2c417c4a8af19a628da3fc4647a8a11d212a404d717e4e83586299e364589010cf2ec264f70af3ec314bd1d210e509ba18a404878ff15e25417cd105088941cdd0953bc0742097e17e3c4fb3f41b21b20e8951247786c84aa321948385e8cf1a28f8c50943ec888e1142208748f51de35c5547523)
(br 73
(k 9 23 0xaf0af184788df10f07e414910af22e354918ce1222bccd12321e3bc851ce4645b21a3748b9010dd41c5f86e89e3c41b448c5b3bc2fc8091f20e1b2778e609110a2d8e73ec3bc738fb2bc12a708e51fe45c6e89086e95e7d8918733bccf070a0a3f4184689de45c264ff20215e7d8ce0950d2808c723247c8688f93e1ba7d82bcfb0fa4148f9c21f62c5170b53c448c349de7b85087898a3446e9011212fc264e70ad1222fd1f0af3ecdf46c31c8d89920e3a45a8bf22e3ec1a46089f21e39c464910853748491d09910e918c73dc21448cc715e7788f85107e22e31c3b9323ec2d48f97e1f616c8737c19c398af21a6ba1618a2022368f9ce41c404a115a2461ce839ea20e6e82d9a22168b8838e721a3f46a8df08f42cd70b521e39c7890d11f3a47a874a0e374f70839ba3446b8879d23d4cf11b1233548b88291b10a478449173c4fb0d70ba3d4838651f639c2b4e91ee21c224b120a7f82f4509ca1d4828f522a47c879de5d83688b86d46c8a8728ef1da3f4848bf0e64283086d10a2e46c9ee1093647e8f21761e4338e51ee488708e71ca46c6c8fd2741f4708919fe47c39d151fa0d21b5091ea12a3dc8489d4747698e1a218e308ed246788838e70773445e87b92a45cb5048c4087311c3c9ce3b47e8b517e45c778468e746ccd32c3141b88c9ce06e2c40d9f61f6918588fb3bc16cfd03742c45c918a60b639c728c721a4547b91b22e3fc3bc7d8ca43c3944f8f219a6e8fa06548c8a858a123f482832a3a07a20a28a36246454808f20ca7f86484e91b1e47d8e743c610ad0530d2464cb2d42c4ed07109a17c7d8ef37ceb)
(br 57
(k 9 24 0x3bc344df14a3046b9051ba4543bd171f24346785f86f89e43c7687916241435cfd1fe0922d4878ff4044346e8b120a1e4e707919e2ec8f84f0ae224359de8d8344808ef46c5f8e91ba3d4869ee1ae11f394908dd0ee27d1b22e1ca6790d1f23fc284ef41c3f48a91d1ea374c708ea1e39c7b862a0e1a27f8cf09731c17439ccd0d62c4508df1d24151f08d12e4148e8e943413e5c85d162414f507935c474264b113e46c0ecbb0ce4146b9ba1ae1623c8e94044847b8a119e294828e93bd0b05e9ee236404ef0ef202678809ae1ce8f88288b18e46c8f9011de3e4ff0b104133c2189717e3dc224ef45c35c5d8430ae1ec67a1e1023947ca0e17643c5fa1a0ba3dc7490720a35c3c8b142ccb08910f3145d8d920a454678e91de176205070878471fa90a1a21e7688da020ba414748cd23617d0b0bd24233c40a3a24246c638ef20245c8e9ee2363b9d633ca11ac2190922215c7391d4043150b1d635c2028b90f3bc44485909117404dd0ef117404729d22160d68b9ea18e1e26f8a115e2d487a3e11643c4b8b541c33c859f209122485a2a0d62248390f18a45d0d1014143148f86294227c8a9ee6d87b8359b24343647b8751928587799a0f7104808cd0f22b42b4d933c27cd510f0793dc5a8773a419ce108f8d6404748e11b2354638778993343c8879623dce70e516a3647b97e202304668bf21e2161d87123e6b82227b9d231427c2f9ea2b427d0d0cd1ee8088690121e678569ae758778708ef19e2847c8b943c748f511122a4349709f31c23a458f51a22bc63a3e0c242ceb0c741c47c4089d1427b87b86721e16448a122023c4778af35c5a87b84285913a2445299e1ac58a2e0d647c6795a6d8868409d241c8b8a10e110d0f48b91b0d219a62a020f26b8748e211a2d4ad101112214f50711ee2846381705217cd12ed23)
(br 49
(k 9 21 0x20e404768c71de1327b8f921a3f47883f4f70b10893bc474f741c41cd70d71ce23e7ba0a20a45c7b8dd444192739f21de868268ef12a4350f0f71de35d0108921e41c7b99e8d835c2683f0b61a47391f15e1dd1b1de6f87c88720a394778fd21a33c1f5213fc5f8448790ef1764588da2a2426f878842a3645c7f98e202454fd0b119e4549112125c264448952028788e9213dc22c3c89711b2e5070f70da6e845c568a5484f90431168f9f622a2942f8891ba2422fc878f721a27cff0de1123f48290121e1ec8a91d1ba738458af21e46cf910f33c1e43788b41c22a9091d236778738ce0dd3dd1732c3950f22e375012323d47690523e3e47e88791723e7b84ba0e2427d8488e51ba4047da2a21e6b87d8210ce0bd1d21a6d81d90741c8c8d93742686e8be20e868729ea09a8782685f2c443c7f99e15e3884086d09931c22cf51ca27c5e8879f21766e90d32c374449f615a2f4204b13bc3bc588309023947f90d4042649088c9623e4f70ad0513d4658c90b23e5170bb1124048689d1620f52246b08915c8b83899e3dce911110715c178e91ea3e47f91b0d6414335011213dc3ec808c11ea6790d2e4eb0f108925c6083c8c138439c2bc879ee3bc41c779b221e4489d46c2367099e12e7a821c358fb46c678f73fc2bc3390f35c22cbf0e70e122c8b83c9de1ce384c70879162bc4e9fe1e28382b91f1e21646732c274868a517213a7a8568fd21a39c8795e21e6b87b96a0f52bc7b8ce1c22746791f31c47c8b08504a8ce8090f1ae8e84a8d913a2c4778cf25cdb04651b33c33c35a2a222448428bf2746b8308cf1326c9010479327b84b86d2c4eb0eb23e46c434cb20e31c678d709f23e33c4a9f61163744a87711f21c409f21a213c7486e9f645c738224dd1acf108d9960e2788f51fa2550f1071ba23a4082f92a7b822c43996204ff11d1fa0d21544091d3dc528f521a2c5012ed23)
(br 41
(k 9 21 0x204e719e3948a8c722e41c5f0b63f44584851d31c39ccd09e244484d716a1123387692e8583397e1fa42c7a9011e23b48a90d37c42cf71153bc22a1e50f0bd15e3088e9152444b8df08b0b23c44aa3e3dc224388dd484fb05e97617a3685e8af0664448a8c733c404ef117222474199023943fcf70361ea2324352142c42c7b3ac31c578fd1ee1b41b457a4237c1846c88923a3446f9222743dc469161ee41c4396a2423143148aa3e879b610b2542c9070da27c8b81f86722e1bd2108b36c41c8f97a116689961ee39c21c2c86c9152648887387e8582450b0f125c8a8f747c16cf514222e10e434809160fc6790b10d13a2c8f532c6b82c86d09f0d6838e712a3dcaf04fa3e0ce2bd011ea41c868ef43c184468459122044881ac8d1123d48e87b1b422c3091e1bc1b4670b521cdb04f0db0d21ba739111b422236a1a404394778c709e858279170cb31c42c369de36c1d0c51d239c568dd20221a368879ee4586c86299e42c3b3ad23)
(br 145
(br 33
(k 8 18 0x6c9de1166791f0ef45c3bc1848b9091f28d8b60ba21c5f9fe20e2644f9ee23627c32c7917e3dce70cf1fe5787b8ef19c8721a3d4358bf23e33c808f71821ee7789543c16c338b515e6b84246715e15e2f8790991142bc4f0451a231d1b0d11ea424f712e0d10ae8a91d0f23748b16a858578c70e143c464fd1ea1022bce720e1fa7783d88716a7b8859151024b8358851aa3f43b9160d61ee628d71424447936c20e7e8f921e3843446e9ee0813dd010dd1967a8678cb2027f8328791422d47f9ae0cb0d235c869322d4458770f2739760c23641851721222e138b50c1264364cb06109e3bc788b51a41e48a90b2122d44c9ae758908b90b90fc46c4599a11221cef0cd1e43bc970d736c21c8da022363ac8097e10a264f70f717e2148f8ef254fb)
(k 9 20 0x1224581b0d66282bc879128f8648bf1163ed0b0f107122d010db242348359ee0a22d4708ae18a1b6449010e53dc8b9321ea3ec7591b022c892e5150993dc61117132384b103b91a08b21483852a36304579723dc1bc9106f1823543691223a454789326786887122e184408692ec33c809151aa3942bce11fa3c847c6d12e0972244c88d22c1dc308b624222c2d8aa1027b8793a41842343c98a1ee4b83ca2a1760bc3089e15e17c890891ec2d8770ae1ee25c3c8611ac46d013e40ee1292108b1ac33c8f9121ea314390459121dd0b0851162bd0109914a484638c515c4046791f15a3081c489182254528910f25d84b9ee12e58a121761ee358489210f26286292e10a1b43b87945422c42a021171dc2d85f0d63dc3499e1221e4279621b635c7b9011fe354b54642144487b10e16c32cbf0f225c0ca1e4470ee458309420ee1ecb509f23e3fc68866a1623e568f50e72fc43c909ae1c222c4389936c1c44c8893ac112249967c87c8408ff18e46c613bc34417e7f9160ac19c68a2a0b6668458791ee3348a9d615e274458de1964b85788b18e16443c9722a8b823c7ba0223a8f8f5184b90eb1763443789910b20232cb53a439c7b87ba3e35c47ccb19e0cb47d0f0e53fc19c47c8b1763dc7892115e8585d90b04e0ec3b9d62023ac738ff1f243c90a360ee1744487541c2144a8bb0e212e378754350912111b1d64583292e1ee3ac7290a1164e86f0cb1ee5aa3211612a2251b0af1fe4246790a23e2c47f8c212e5d85c85d1e42b48d8c71fe4c86385b1d61e4859f208925ce93ec23))
(k 7 13 0x19e314395011ce1ce405070db1be7c86890d1ba1c4809ee3fc3dc87887a1a41ceb0911d62bc6091d1fe15a878b53d409662880942434788809ea2b4404d12ec3e46e8df07941443437469182788869d61d62bcf51213dc1e287a020ee1a4869ce8583dc3d12a21a348d70eb1dc214f5202658388359724146e895111242568569054041a4f706946cfb)))))))))))))
(br 71
(br 121
(br 85
(k 7 17 0x11b0f223e4584b8793444f1b247c4b8371ae32c7195212e4884586b19644d0f10f12e294fb0970d9394828f514a1b24888b42422c848ed19a2044444092a2447d95e1ea1ca548c5122294818fe1124244248d0ea314378ed3dc3643ac6c8f20c2364448cd2bc2944a952152255210f925c3d4529168b8068d90920ea6684b92a2a4c9)
(br 117
(k 8 22 0x1ba1e2898a119218a588628dd364294509c21fe889210a90693150d0b514a232508a91623247a8588a11528092122283829a123e431c6d8d31b233c2bc6990d2224685889d3242947719a11a464dd0dd27c5284516a43c2b81a464858690af2344f806a3a1529086190b242808528a9425070b113a42452a267488992313e2c4384a50f12bc284a912e6582a4e71111a4588549112342351512322e4f90b1f230c41c728cb2269097223a20e234a91622945a88291d16a3148693a126578548a522cd70a91622946e88893a2224b8c51262bc35c3594216261a360d630c369190e6196464889223dc8987b8a5142274818de1223dc2447491b275090b12321cc4f91319a7684e8a10532a47f0b125cbf)
(br 109
(k 8 24 0x809522e47c8811222c4628809c20ef14cd91091233ec81891a0e112879130fb20644cf93a41151111108d16c258fa11a0e64f8c22462a4508971f2378589da0de2468491310f3ec769e20de42476a1a23a48c3c8f73443b44e8a90e527c284b1484474548af21a45834ca122a484578b114a1224a85892e8c8889190971223e4549a21146986124218c898898fa08a27c588633b4226508a90761ad0906b06e1140d84f9da1da118330fa1a22a48c87d12cbb07e8d645a360d92325284e8b12bc9085895225d170cd22a3ec4585b0f92bc3e4459ca13a3f852915242444719520be6c8768a91bd1f)
(br 69
(k 7 18 0x769da2bcb513a434669013a45c82a9de32c224489ea1a631c898cb1ae5285a8971de32c25cb9202196488b115e8a8588b515232470915071244658fb39444c2249f0d632c589010b53e46787894a628668c912e2bc548a54140f23584f9c23241d85321632c1f4fb3740fa2d49f1223bc838a51622a4d1)
(br 97
(k 8 17 0xf21a4248b911b1026c8889621f2364610e2232508728f919635c869220da2442847912e68816a48a321ac4391117e44c1f4cd3841e4578a5039a32508399620f2688578b11f2729113a42bc4a8a50a525d010a51a23248d844cb53842950106b44444caf4242943989f16a20245cc70e52bc45c4f97625cf103a89510c1d49f0bb2d45884a95e40c2844a8b12022bc5312e46c2bc4b08713e39a420e13a42bc52a32232788409f24242d5211a24047f)
(br 93
(k 8 18 0x8088988d4242844a8974444248f88a1a4254668ed1fa1d47287c96a908838d10dd485052bc548911d2284789110454842bc628f13e483a2a1f228434a320661a2424f90d208a509170a13d41ca909de1ee3345791a15e7da3608d28454a1a2024347a90311a464849111f63e4274578fb20e3b91315c4547e88d1e2444809090651ca2d488a424147c8ed27c21c2847a895424898970d21b2578688d92450b0e31de32c6e8d10913345a84891320a2bca10b525c3bc7191716a32c9d0a13d42d4838f91ba2bcc54742d44a8a121227427c5a9d2324548498a112a2bc5491a25d23)
(k 9 21 0x18e2bc3d44a8ef16c3f88083f8613ec7b81ea43d090343f8fd42c41c808a51521b44844f9ba152274f916c0b67d92110c3ec408a544444416d1b05b47c8c8f920e12e2d4fb1ee319a60a60b60ecd10c21428482d8e223e344549726889708a1a20d87f21214c67a022326e8849de0768986786d0fe3c4549212d42c42d8d708633c1bcf70ef38c16d0902c27ced0f920207644c404a50de25c5121e15223e288a616a58a16398768294509da1c6688e62d416c7d04b91918e40c8a81a43c76921216298fb12c1cc6989d22a424368790de3ec1a63447c8e6254b50e31091446992e0e62425c8cd14a38c8491d2a42a42a4d31ea23e4b8c50a513e39c7d99a5f8d60d61fc2a45b12e1113c446c7197a47c8982d91f1b2208f50908d60ec6d00d41c2f46ca3a3989095e0a68184b9f68b8318578790693242bc5b1723e435c86952888e1080a2e8485887c95e3983989715213a3183e8fe8f8368c51e23e4848a91ac11a2c51113e1e484a461123646890112e2447c8a92128e82847309e1fc4b8914641e47b89d15e1547289513e909961920d62d47d87095e1c2508cb1b432c8da461525c84f8a91427885789f3742bc639c614227cff06d0e12bc508399622a46e8398a91ba5c8a212a2d42d49f1ba2c45f00d00d2d4034790fe1b454871222838648b11a21625a89f3e41fc5a8e519a3e47b8a933c93)))))))
(br 132
(br 112
(k 7 18 0x952d44886613c3588719a4144a8db0dd3dc254911ca40425c47c791222d4e9274134389050fa3745a8952642743e8388b5454434e5112484808298930c24349527c2743685ea2a1224a84896a214a110f1ca27c7d901294394828850d32942ecaf1162d41da829860d622c950853ac2d486a263542945a8d51f4ad)
(br 136
(k 8 18 0x3ed2322e0a43444109a13e689721347d86947c264ef09f29427c358a544c1ce8f8ed1763ec32ceb1ae0c61cc499de3e8158159721ac7d84102b17c269131de8387382d4d73b4688fb0878f2294ef0413e4890c90ed3ac8285e9b6344a10c1192394e30b51c61c6688f719a15624c3f88b15e25ce71071ae38c778b5394950fb11f2743349f10b264678af15619e334a511f23642c4c8ab36435c3a89f3b42544c8890e627ce303d89a2948d079132284f13742848f90b1263b47b89519a1164f84a8992d46788289117e5589192e1121d46794a7a8e9)
(br 124
(k 8 19 0x41c658f71f6878bf1221562d47aa2605e1044a8d10ba21c5fa1a36c44cd70fb1ea44c868bf4547282d4f71ba3242d5130689928281792a1522bcd71ca2fc1fc9145c16a6688712a38c7790d1b616a8984a9224151b09103d122878951f612a3d448a262140f5050a90bc2ed15089956274579923951f0711ba3c47d9071222242d50d0a91043088f9a28e8388c123e104288911a23c49f06d0ba38c7d8ef11a254228468aa226324548bd3742345c8ab2142746ca0a10a448b54841043d89315621a3646a922344ad)
(br 100
(k 8 17 0x919722641f49f0c13743d5010bd2841888b8b510a3bca91011ee39c4585e9a63b47d92a23a184488f51e2728354b920a3ec7288511b1764a8349050ea508b54842846186a93a3ec71863a460cb2f44589525c4c84e9212d42d49f4641d63d83092134c398809862545a8d52b434c618e323225445c9f12e1f65683a8bf284d10b51012644e86093e2a427c829421d65684146b1164a839c6a98e30c4fa260a22843889f122265194540c66187b848a2648c4e87a9c61fc658f612218cfb0690ae9087d8a613e284548b61ac2d44e8ad1cc30c4891d1aa2343a85f2ed0d06b19e22c2b82b9de1fcab)
(br 52
(k 8 16 0x5d85493a1f4bb354354950bb0ab35c7aa1612a7283a49d1d43d44a9420be1ea8987512a32c910970e5206304ab39c39c8d8850ea30cad09111f1b2568678ea42c4e90f29434c7f8bd176244334ad0910e26c8e526438c5587317617616c55a161213945d8f71ea4981d84f15231c448a12b48d0a10e21d4568909121dc11616c3d15a41c7a8c21441d4879820ea7885692135c2b4e53b40e2484dd06b4343c91912a2426883a9422420f4688a12fc434438a13c42743a8af1aa25c529d20ea2bcf70a510a354ad0732451d)
(br 76
(k 7 19 0xf50ea45cb909a1ba3e98248427ced1b219a1da909120bd3d4415210cb364410493941044a8dd1b2224568e50954848a8ff184388608f51963649094220a3d4910859723fc6d91703a38c3743509a1762b43a9421c4f104917a3943951f0e5484548b90893b4528249ea0ea1263591914a1dcc105514a3fc438d71862ec4991346d0104f20235c7f8911172b4ab)
(br 40
(k 7 15 0x1b61423a8508a94142bc2bc7510535c9514a0ea2326b9da20a0ea4a86b9b62942f0e915229482852a2a36ce50398af2ec918e73dc22a1e88a8a94148c8f72fc0e747c9517235c6585c9171423c507105464529223ec8fa0a42c8389511f234739190731d47f83a88d46c394a527c2743a8910af2d45585d9422a45287890527d130e511a13a91830897254454ff0752842548b9193b428461a3613a6a8758ab29501)
(k 9 24 0xf21ea1c86b8ad0ba3588c996072232358ea15a024fb06b2360ad1ad0b07628414c910751bc3940489f3ec1d4cb47c244548a138c126358879a24846d8d647c758f706b33c839a614c14c35a2e1ca1ac8585a956738699f60721d6299191262ac7da0a0771521c9fe1d61a224c729a645c638758b615a3981c8931ec0e4359b615a558359763ed2309d1052a47a8e51423442a4b51ba7191a06b072548469564044985495e0a632c9d029a1648c1c92a3ec569aa11f0e20d66e8950764343ac6e90d1ae1c85aa3232c5d0388d60f2244508a61ce4141c9ae1421d81c86b053174618932fc47c6a996228758618390f22e903142778568530d68391b0790d60e46e8f116a25c508299de32c7511b0722d4488a138c20a568a11ca27c4991b3ec38c2982286b0726d81c8f609e8581c9760d64984f8e51267d91a8e85484f8e21b43a8374a91841ac298f20723e83592a1e2658608712d41ac1e89f2240ea8f8ab07632c1c97228414cad3b41ac40c7891d21e1b414c2ace73445484a98e1ac2a4e534c778859860724580e4c70d540c548ef1ca758488e51de43c4f8893ec6594a0391128d846c358722ed2306b176548358d11e42ec6591607346c090a607b9a63fc318a6488358bb24c0e5030d70d632c5f8911de5583592312e2444a80913a1cc579b60722bc6b8ad1522941e49112a2341ac499170ae32c750730823bc8506b1b50b0209121125c835c39344488793ec294a12f40e40f639c39112284ed1820f4178a50a5404072768a5176168548f127c0e49105d1da5683786d8c13b42389716a284908ea072274558a915a6a8254429723044885a8850ba4487d00f1e45097a2022022e8a91821bc2f8298bb3c4388a10db13e4846123513))))))))
(br 140
(br 125
(k 8 19 0x4313c5783d92216a618224790f66382c4793ac1ea5786d92a2ac7f0c109e3185792618218c578911b424c4a8a10f718c558ad21418c0fe7ba2622a4490b1aa33c5891f22c4544892e12a0be668eb19e3547a84c8af21a2c48a8c335c254d10b11c42c45685690a7786893e16a6585a8af24cbb08913e2545a8931ae4543f8a10f72446784287d1222d44a9628183c8af13e1fc458970af21427c4592217641c758892b4679a61224547b8b50b52bc4a8388951264285a8fe25ce308b15e12a2b45090a15e3f8974041fe2548b0ad156428558fe16222d210a113e8a84f96a25d23)
(br 129
(k 8 21 0x732945892a294e90e94342950104e8a52fc9f0c541c27c4e87935cc305108e1b65f87945c45c5786e14a3ac6784123a2448d84a9c239ca107d38c1e473852942778488851d21cc4a9170f63dc6d8e312e34c6f07913a3dc578290af3c44b8d332c3bc3c8f70793ac0ac3ca2e13e294e707925c7884f9a6458588810fa4447c888a2e13e254cd14a0a638c629c225cb50f923e4148685a9c23c45893223e16a334b10b51625d85088612e3785d90a164528444a51322bcd70870963dc5885931c264348f92442fc4b8a5246809a214a2c446ca11ee2023c4990530de45cb50b51f42bc8b3d4224488951423046690514a43c888b51c2264ab)
(br 139
(k 8 18 0x678e610c8787b0a66d90712e43c808f91ea3bcc30fd1de36c35cb548c0d66192318a788658c713a2bc930af11625c6d8b518e8983183586f44c3d8f10e614c9189313e7b836c530de0de898c3033226359232ec2ec7b8ef08b1b635c5da2633c6c8cb2ac274305211b605f3fc439ee7188084ba1e274398850ea27c14c9105f92636c559ee0da0de2897685827c730f215e788b510a1bc334ab0b513e258559232ec2acad0ff09e2140f8ab1211bcc90f520a324658a116a488334791221c411c648a11a4368630de2ad0f04b1761d4918e325ceb)
(br 118
(k 8 16 0xbb1e414a698c71d64e85d9b216227410d1f1761242c44ea426693a124908fd0ab0ac6c83c89e15a1e8559763f85d828a2a1764e88999a284af079092364528ad13a14a6689f1cc0b946cd70ea47c498558a619235ccb21e27c6d06f06e34c34c34c9d15e42c6c85798e2167598621644c589161d642c899260de16288976226444ab21448430c6b18e226458389d6132888a10bb32c35cb12d410a5781d4af1b45889096a1c21f43493a718898a52021c29089315610a20e6b95e0ea5d8c70a52b41d48a93215a43cb50ad27cf1)
(br 90
(k 7 18 0x1051b234c888909ee162444e90ff33c44cf10eb3e41d4dd0b112a2ece308b35c3e42ecc71ae2f4e10ff354176748c51ea38c6e8d712a9185e8d31863ac374f91760a618d0d4743e4918e3126162638ab3443ac3a4c71a63dc7f8d127c1562986b20e44cad)
(k 9 21 0xbb0db3dc6386d92e0da3041968d8e61821bc3691d1565d87b8e325c24c7f0c11762b48e8a11561764b8f211d156718779265784289f0f22843a88394a126569a62421c45f92268832cbd43c1cceb0bb12e334f511329438cb10dd3a46698e15e244334a536c36c3190d17634c3ba0a3fc36c638b113a9181648698e5682c82293a434ef0868cd25c5d8ef11b2bc8789d0ef214405151224a85f8d310b1fe488578b11e43bc850dd1e23ac7f92e4083848099a0a24884289d18a244f122a4f84f83f51f1e24e91b09d12a2244895e7c82783c95e236384668fe20a3e47f90a10a2bc8e87f3f436c6392e244d10d30468d25787093e1421d4228e61fc27c5792215e36c971152742bcad484c31012420c61626d85646c204608b12ec30ce12222362226d8eb24644c7311b11b18c7f9a21860fd20a3fd212ec3187615a3044851b12e1d64e89609713a2bcc31d63d84e86e8972bce30e72263d45d8dd246226778779d64984289719a344ab1f448c27c578bd21a31c699ce186484ef0c31de878778511fa6d87e8e71de13a2c4c33e4314f70731862366e8399de48c1a5211a61fe7b9a212e226578a515a7a8578ad1224144e8a52222c4e9123102294334ad162758528692221e42945690278818c3247f1761bc3592130c398188811ee3a4778f9242898cf0568a29186196208e124258d73441ac58a168a91610d1cc2448b03dd23156608fe1ba3d44a95e10219a6d88b18e3ac9708d15a1d666a420c33844586689736c75a2a2421967b8e11d64e86b8e71f20d339d1f1d6182638e11b4202738eb1c23c85692113a2942c91b11b2e47084e99a30414a3f8cd31cf10f712e15e25c490638923f84447890139c708f204a1d46d0c52421d49134499))))))
(br 136
(br 129
(k 8 23 0x2c47289919a45c3e85492a2d4509ae3b44346b90124236c33cb13441f4209d63c47b83984c95624c758588a513a254c33bc35c809f21a24344b89520248c2550f0d12d40e51d4d121a404ab1e26585e8ef13a2d45285a8a52844a8f941c264768b1142224264bd1051f42848514a7d82c89307d14a2141d9a244c24c8913e43c268399420e621c618cd14a275012fc1445f8290f93c4828a10bb1b25a8789260a22845a9326288289f12a1827b85d9523948d8509621a23ec5495e718e9)
(br 113
(k 7 17 0x31c4f86d0fa47c42a361824889312a25c25c305151151fc2548a8c920a908fd0892144894212211a7b9560c522a919212023e46c91f126254e50e50ff404768d710544c4a9521f22a4204d11f65782a4428b623e4886b95e588e9)
(br 116
(k 0 0 0x0)
(br 124
(k 7 16 0x18c9d30c2ec951f634c4484487ba0249824c953d42c4908af17c3d44a83f9ae2d51318e0d745435c851ee13a6d86b8553b430ce70d72547a97219a1943dc9521a2f422c578d31e24847b9da152728668b13d4cb09f099474264b50b52c44b87b9132acc508b11f274254b5030a36558af3742ac34caf16a68845d211561865782d96225cef)
(br 108
(k 7 14 0x1868f9ae87a3e658199b61ee30c73a0210f47c7388641c14a398c31ce41cdd02fa1a41c8087b10717e36cc30b52ed0b0431ee5586583989f3748a8231721726b87d202758ef09f1ae3ac528b515e2ac6d8c66ba025f9211ee1868f86b8fa1ba5a82f8dd4342088587d1fe21a5a99611630cb911f16a2f47b86d0ea294d109d14a2d50734c2e4318cb0e63bcb1)
(br 100
(k 7 20 0xde3bc7309910c48c330809a269875a261a63183788d9a23d8b539c758e51e20dc7b86122607618c4489f264434b50b53d42a46f0eb2c425cef32c1c27b9131ce06e41c7b9a616a758ef24c47c3ac788e51a64c8bb18a3bc5a9160ae43c3d8f716a474ab1131262541b49914234c559f61ae2c47589f1ca3c5170898eb2ec8a8e70ef2c41fe348953140ac4aa0e13e254fb0b934c2344489540443c458d335cc3)
(k 9 24 0x13e2ec768db3bc992ec738ed2246889615cd12ec658fb1e4265050bb20422412c27c99474e109f1764142ec8e9325084f84f9322ec1328e8c32841305d9323ac6d85e1b6176778ed1ea13e264dd0f41ba4c88b22e2d47683986d9326884993e34c7504c873304668509fa2d4264bb0792bc8a9ae1323d4868c513e788304990431d448c5089d24c3c91f1643443d446cd1115254328829ba0ea628db2642364c9027287a87918a1644a8a111248835c291963944a8eb1e20fd47c759ba1128384a8dd0f236cfb07916423a4c88b13e394f508913222c2c8499f6126264ed3bd0f0790769ae448fb1de36c758e50628d711236c688eb46c9921a33cb10a51622847b8ef12e1622844e8cf24c34c184fb1223c44e8e51ee1bc45a3a1a6294588a118c1268d8971d63c4254311ee34c45a26162284790930ef1ee4e89f14a25d230668f732c5d8d307f9262ec699823ac7893222e394ab1a41845d8730792147e83907f224284970e518a265150793342ecab4041f46990b1fe454638fd1ea3dc3d44b91515e1a6708fd1ee6883fa261a6458499de3c475839c778e11ba34448a361a2858689b644c558d31264c83f8cf2160f235d1d07f1648789116224cfb1010931d46b8589d625c48d0f08b27c3c49145c09d3ac630861e42d8c721e23e4986d12e7686283f8794543ac7e92121445827d0b1da3146b9e217e474970c1244c32e44046b8c721a33c859130bb1a647c638cf1a276887872996828158e71a68387290106b2fcff0e51967b86b8cb073344db0d119a126769721ae1f440466972758868d71267886d8ed284a9)))))))
(br 138
(br 120
(k 8 21 0xc30e72163585b04332c7c87b0379b64581b44092113232cc31524347c9d614a4844f9f618632c458e60f632c5788b0c315e384739b6116758f90e633c7b8c61fe35c7c8cb202434378db1ee1ea1444f8810de3e50b0a53ecd30470de32c8585b1ee18645d0f1ce25c484fb0c67787c8711f628440829873244124990912a4709c62422bc930f50392945c8511de0742e4bd0f21964c8f9102152488274911aa3b5210b93844849309f17a3bc548f915a3844589905d2fc7184c9ea8ea2613e0d73a4a51222045785c93a0d6204278e12840d4869520ba4c87a9260861bc790638925683187312642a463f8ad1321841fc278db3043989f1ee2d44e85b1161e41ea3844314a7385f85b0f2324618f90a539c4990a14a7d80b87908513c6da461ae226508a513a1024f8f91bc12c3d9220c616c388652bc194568c519210c4881c899192918e12ed1b)
(br 128
(k 8 19 0xe1186186508f90a141407a878fa1c62845b0a612e2a4508ca186186748f70a93ac4143e9c6468828829523e44149f0a12742848b8e31c24b8de12633c1d8b91c214c2844b8f718c99026454a4625d0514a434d10cf1a23541bce909d38c43c4c9c21d64b99207b23a3e4a918612e6888e92320a40c5093e33c0a23e45b1264c9a60731ee1fc4ba2e14c2a4d106f1a26990f05324c25cc307f1523dceb2fc30438c8508531c3f852855162324a90d10fa2a49703e8a2579ce10a0f25785d87115e5889f14a13e308973ec1f62bcbd1323ac748550fb2243c84e8ad1bc0f24498615e1443c8fb2142b44e8a51328283c86f35c8b064a3639c8f90312611a548a112e1d65288d8a51ca1543ca2e17e324758bb21e568548c712e1e49911f09f284548d31bcd9)
(br 124
(k 8 18 0x8585f0e23bc36cf50fb0b53d4cd11b1ea588588d119446c658879de16a7d8768cf1262c4f52543d4588d713a2a42a44590f2544ba260f50f4689121320ca4149f23616a4a81789f1ae5898a08d27c2fcb109f3247d8af15225c699721761c4708d11ae3dc4f84596236d0d11f16a2741c4a90712262344987d2c42a41e9121263d50b09f15e409d22262a4718650e211a628e911210a4e8970890e24c8fb0e92d52108e4582b0963ec298d91ee33c7188987111643c5c8fb18c8581e8510ca25cdb1d60b922d2102b0e66582587312e5d9221d62543190b17217e39cdb1c63bcad)
(k 9 22 0x4484f8790792bc8689714a688eb2d4489221c4a50e12743850312a14a288930932043844095e7486887d95e22627c6192314a748972e4092748d52b4304688b90ea2b4449da1c21d26a8ed1f6204628b91822f4869421ee36c718eb1da4c804c258d71222b4e92a42a4144498811962bc1c4528813ace91da2345e837932132709ca1721da224248e50af2e4708db344868c1073246314758db19e12a0c440a2617e22c4089130c3946a91d24c36ccb3a4434990498eb19e32ce92a4b10e11021d2458ed0ee2840da22ce91f6638ad1072545e8a91171f639c768e118a41c7f9ca20e3947e8fb1223dc708ff344246748811623047091b434c90c91d20da508658c9254284d11131425c8509260de708708e9204184708eb142244388b903f1422148127c24c6b8e109339c434509d6224768db0891da3e9621ee3bc718e11d632c868a11da4c81547919a27431c8f9a62e44895210a3bc748e320e47c5e8a12b5210e31c2142344b121a47c6d8589da10b3ac76872a0a15a1e5071c690885835a422c4e706b0d14141d8e320e40c2988390514a408510af2c4659d20a534c8d8791627e83787915e25cef3642242245288d2bc4885a9c211240c898e127c192748e12544b8990c90933a4738cf2063b4b10890a5162748af1b225c4889942c294488af1c21d258889132918a10c92b4f5))))
(br 134
(br 120
(k 8 21 0x3a96a1a4468e93ac699130d2508348828721ae898bd2a4164810749422d44b91b30c2a4a50a513a70843c4318e2ec2e8db2023649905a8a9132398548ab35c48c4c89730c234f53243a4398d717a1322a46488611a1c45e8f61525283d9861a5170e913a2d45285f8812a4364991ee36cdd02491a3844e86d14a264408c72b42946c8a91ea152378f70a934446cb51f6428908c717e3dc6e86e8e5202698879b607234c808c51ca85821a0a17a2c86488b3a41ae468c91211c4368de1a23ec850a5152768558970e60ea7588b1868b83ec852b4b911d16a1d434ca50a94141a4c91c2186908329320ca214ad21c38c7d90b1b23842ac99152204348409d24888285590a194568c518615a2448e96a21cf9)
(k 9 23 0xab1022d4d91053445686c9221ee414768d12a44a86090e0d92ac6897e1523446194223634c858cb1161a6398fb1a230cb90c1091152558b926434c7d8e71ee344488970a9394414b513a3f4c9021c3917e234d91221b2409230c11a44c9d6142344db07310a22c54a262c430c5d88b1fa0fe818324bb1b23686c8971d6194649221322b4730b91264282087288b4144a8871321425893a7084e87307a1549185692e18648c6d08b39430c589fa1022c4a90a10e25a85488b1ee2d4d10cb1163ac588b524440c488fd1ee17c5a8a915a24d1307d1863444ba3a0913ac32c190fe24c6185a91636d173a41a4648911720e6164488769924e85c95613a2144f9121fe324688eb25c344488890d12acb506f1123fc6a8b51223447684b8911fe6494216a344508b91b6224ad0390da30422c4b8ca2d4818349222f4990850da2ac16c559761fc4589913a25c2e4ad0993bcd90a112a22c6c8488ea40c7289f00d3544b8208550e21f4658912d42b4813a417471822cd510a3485312a126898cb0d91a24c8710e92442d48d9031ee22c812a41fc364bb1522d44285c92222cb14843f43f82c47f089274bb1161131c67e88925c1c239863162092898931c61644090a0de45c688c311638c398973941fc9902b0be2f40e48515a24c3245c9425484e8769761fc4584e87a15a4b8498ad2a4e90d10d745c378970689a65c8379d60723e8e10811c24584b93230cd90d317e25c558fb1ce1d2214a1162265034042742e4970731a230c408839225a824d1b1ee6385891713a7e81e85d93a1ba428649220be24cb547c2b422c9f1322c44b84a96a8e839c9f13225ceb05b06322c3f8430bf154ab05b113414758970ad43c5a88b05f2aca904ea3a1165486d9563f42ec9734cf9))
(br 142
(br 128
(k 8 22 0x3848d82706a0e6778d30891aa22c699ee1b27a848ce11fa3bc7b86f41c3bc7089513e2b47b06395e2a4839ce0ea254629051aa7484e861887484285030fb3f4579c623e1ec4e8af182264549fe1522642289508934418c8125c1ec25cc70de12e429e212a3c42a4a112346c3ec3a8e12bc31c3ecaf0f239cad05b264254908811524b8458a91023ec708873dcdd1210d92843a4971a63f47b88b33c3447d8c32943bc6d87e92a2041f5210fd38c748a91ee5884587f15e40c5491f0f21bcab038a421f44c82c4af1ee4087d8f21924586e9b220a549d6095214414448ff2a42347d8bf2c41fe4289511a204af08d1123ec970f520a558314c70d32145886f23e4e84e8fb1ce25c628ab40cf9)
(br 124
(k 8 21 0x8d861102244208650e20e2908a91b22d4304184b53d412a8d8b513a35c5f8244f51ca2d47e9c625cb10b52243dc8f8cb19e186588738991a6498fb2e4274f106f09d2fc2d86511a2644b88b89943c5a8e73142246c8a91fa3345c8611ca1162648188d31422d1320a55840cb10af45c4151f06d2544885d96a6888f8af1123144b84495644c244388e11764e87b8932c4e90af23615e5590521e3a44846686b11224c679f62362d47b9a620e6d85d8db0c2224389520bb2a4398970c2899ba11222c5789d1b21fe2a8db08b13a484c51222067a8908a92546887d8952d4ad)
(br 120
(k 7 17 0x33c33c4d0f715c3dc919031846187911a394428a52e43481c99e1fc40a1608a1e4898ea13e7185483284d2266497619e086358bb19238c909320f73747a84f8ab14a158e10f51c41bc488819a6508778f26c88987919238c4c8b90d91ee638852b41e4409130121022687b8ea102308858791c64843909f17625c679921ba344693a42fc388cb1c63bc50845c6f3a49d)
(k 9 23 0x44cc908b16a1f4569b22643246c8f52e41b238a0a1123d42f4c91323bc264e5172208648e506f364811051ea488828d92841ea648911fa1e4448993ec2361ac348993d46487aa3e3ec2bcd50b517224446879132294e506d1fa1fc5a9ae23625c7e8af3bc3f4db105122364779c66886c8729a2414a90d1105364364e515212a7e8db2c42bc3446c8c22363c8731171f64289708b8813250f0d11c45a8448d92a4364a1374d11422144a8ad07244c3e89d0de2d4458c31221de0fe618cf13a1cc3345f8f720a498839c613a8999236c2ac4f8db142274588f215e1243989718e30c3e89d0f2244308324fb1864591207213c878dd18e0ca778f50cd17e8386396244c489320da22c3888117a1f45a9b21421b42ac3ec8b21422c730fd2743dc972e4e10618228de1f48b8093043083b06107d15260a2632c3043087222e30c878221521c4758f71ca1840b8430731bc6188222e334388971a62ec6909715e2ec728c30f22a46c9021c62a46986f1865088b8a90d2488378fd3843f43f4af1523347a87e9fe152858d934443c488bb0c225cfb0971222746c873152589d20af1ce838f707d15a43c328e50cf3445a9f60793bd170ef1f6898234d10fb2e4588f742c1ce838f73640e21f4e11f62b45090b3ac1f45a8c307d126224fb0fb1922846c9de1f6216839a21263647b8731c68b8558af142898569d62a4dd04095e2ac7189306498a4e8650e30a93ac369421c6384890791822a4953f42c43bc7916a28456895152818728b91262bc4b8d915a2a4ff0588720ae0f44a8f238c488498e20f2408648a113a2c4490b91ba6c8779520cb10c488b1265050d10d141c7587d0d115225cff1ee15e374508669562a5170930fa2ec698cb43c156728973ec1568b86f04b1263e8fb44c3fcad3a521))))
(br 144
(br 108
(k 8 18 0x1072e461a161da6b91f1b620e818568bf1073146b8cb1ba758859ce1da2e4f708592634ce503b0933bc2ad1f1721de659fe05a8af41c6b8ab0a66e81585f47c41cad1823bcf90dd0d221c7f8e71ae1a2579c61aa192458c31171f41d4558cf22e1ce3e91a344334558a915e5e87195a09e4ca021722746687d12e1425a8af132828388891da1f41c507172132828ad38440447c391031561a4bd0bd1ac2d4729ae1267782f9c632c1848107513e2b42b4551ca2d46591a7487c8b915a284b1)
(br 116
(k 7 19 0x13e4e9ca194658e712240c45c204c52bc4045508d24c3a8629da20642c9504088d48c818890af254489561ba3b4a108112248c2347693e2742445789d284d50af09248c688fb1723ac5f9071864b87f8551da354489520628c217a728924044587d1a23b47195a0be44c16c9d15a24c44ca909325447ca10c932cb5)
(br 118
(k 7 17 0x3749d1261e42bcc11a23142f48d93e13e448b508916a4b84487d1c210a7c95619246c8192a0e612a619031ae3ac6d8af28425c3e8eb18a1a47c8db0b5224b10d312a47c4e8c71ca20a254e10eb3345791316a4c875866a3e284354d70dd2d4a905f1a23ec8f8ff0f625c678e112a3ac6e86187d404ad)
(k 9 20 0x618b5324688648699727f8499f619241c8d10711f45c3ece72642d47d96206e8ef2b4fb0fb41c898b50c90b148c6e8b539c2267d9d613e1165789d0fa2d4ff3841ae3ac990b11325c8910ff2050b056912265031070d32e48f861a1e0b51a29185ca1643c698c31d63fc569ca40c549aa0d223434456992246378299520a908c8988d2061c5170b93ec3dc4e96a15a2d4e10a10e2314549020924c9e21720de5e8091a21ce23445c9f0c52844e85592a142224bd32425c2245c9561c85e95219a354b106b16238c6a95a19a1bc458390fa164248890cd2e4549020b92c4409ca1e2172728ad2650107f9a23ec224b50e111a3fcc30872a4254cf0629fe28422630cff2e42a5032026a8549b61722a44f8690ea15e4085c9622450b09d1421724689f12222454a2e22e394738ff1421fe6b8870e52f41a46687d1d43288b87f3146784096a13e709921aa1f65c8a92acfd0618d120e22e8f99208a34c3e8d11865c86588d0531568f8812a42bc509f62020a622e758e71c21c8811f649824cb919e0667d8498f21bc394730a61d654962122122548649021c42c9c60f110a6496a1422c4568bf196162548fb1c2205030490b140c6089315e0932c4809ce18a2c45a9424ca0a2e4d504115415436a0a274428808b2172728235172543bc428ca13a2a46a8990ca27c4a8e21ae274738e10ae47c7d080a0a3345c9621c22544c90f1ce3c47d8af0552ac3e97a085334890d313a1a61f4309521f6708e31072bc449ba22e46c6089513e22c4e87d0e612e1846693240cc509d15e22e4284e9fe254c30e317e34c7d85f0e521e6e96a1ba2d42d8e50d22f46a8af2b4f9))))
(br 130
(k 9 23 0x11a2945a8911c23045695a688f61f4078b509115c7d8709860d12ac5689d3543845a89127cc90249c21e4a108f9f61ee688669da0de3987d1865c86086b9a20f23444e8c32e448a2e206182709620861646091b23e1bc25cdd0c52445c8b126424c1949922640c2e40907238c18868922144388810b228458a1601104a0e4769a21544e8b118238ca910f0e146c32c7122e38c2e51f0e1314508d11ba42cd90d321e1861f637a3e1f61cc8197636c2d4eb0a932c498e306f13a9188f8ed116858458758e624c71a2e162678878811523ac7ea2615e48c8b90f2ac2a41e8588e6469d230cef11741c3b88d1ce2fc658548f544c2ed0f113164328468ab3144f86b8750d744c8789f1ea508429171ea42c779072b418a898c321645c5a8cf1027488b85a95632cd10a91862048b8d938c2842847518a0822449f08d1427a88519a0525687493a29523103152264458ad1ca45c688cf46cf10db0b1394284a912a0e62a49f09f26436c4f8a922c1640ece512a22c5486f47c42c334528c146c4b9a21ee14a878971c6778398f110a3342548b17e2a452a4612e3fc6b8cd1e244c268a545c226459021b63c4cf0951a26283c84587943c45c729525584b8e50a51fe25c6589343c6c8378c33c48b839a4674a0222e2064b8e70af42c878ab0de15e6888f916156498d307d15225c22c6f44c2c48f8cd1a645c9904ca0647cfb08595e3248986f13a3148f8ad1e28d8628952265a84f8b509d2c4c3073244f9)
(br 128
(k 8 22 0xba2348d344c90c10e42885d0ea22d232060dd43c7585791a41c81081a4642ca502c8c71249907aa165888586d9031628798610b22c619aa07b14a3c44b88943ced03d8ff0de1f4458d512a31c5f9231862c50f3841fe25d0f1567c82742d1fa334548f109d3743346b8f51bc3f88516231c4ba2e15e126429030f225c4e83ecbd076224378fd3343bc768e51b65487f90b364738bf12318e2ac5f8a543d1f11f33c3b44b85594a2b4408408a9214204c50f7254274d50458b225c4a91710a7a8549f230c304cf44c1326d8ed19a12e2a4f90f944c2acf70cf1c23e4768c51ea568778f93fc1d4409ca254104a50250821e44aa162c43ec3797e1ca3d4918750ed254708a52164f83e8ed1523644c8c938c1ec334dd0731bc4b88516231d170610c622c728688e625c5c8f930d1b)
(k 9 23 0xa92ec3447f99244c6b8a103fd1b344778779f636c548c707508124c648e305d16a1cc618e31b66ba2e1f64889f1170c92f4408910a52b422c7d98e27c6d8a944c2e4548c91322941e4d509910b1e44f8ad16a2950748cf106a9e22845487897247c588dd1b28787b8898ef1b631cf113e21e8f9071a2708708508b515a2a4528993c49191f16235503011a7ba2e156839031da78832cf143c8f90b1b2728234568d10c26c9230618e248c308e11f6648558e113e36c56912192384910911b2348688249b21ba7091f264508688d92c41fe8d88a1ec6b89f1862551714a33c45cd50c939c58844a3e22e9188d9c242cc104ca4621e40cd921624cf10c944c1647091f116344368952e4f511f11b122838d71d61ae588ef0ef36c2c4499f61fe23e7a89740c0b67a8b511a25d1705a9ea1a44ba160f745c3d50f1de3448f90b0e119a344bb0b223e6d8448a932445cd70e510e2d47b92217241c4591b23e43cad2ac1fc8d86d12247cbf07f15225c4589144cf908b045a1e152899f23d444c7a8c21bc3e4c31132d447c899f63443c4274f90ea354528b140c18647c7381a838618f915633c3dc6787b9e27d8648811622345289f3ac40cdb1c632d1705a8f944c6c8a90ab41c43d1f3b445c7ca1615222c4ba46748374d10769a22451b1b21223544fa3e33c2366c90b39c144db0d92168782351b23e344ff0bd48c3fc7687287693e2551b1221ee8785da467087f8ed1aa33c7387d9c241cc90e1107344b10c91423fc468c313e31c5882d4ed3849190b44c30c8f85093e2443a8811d621e3acc91b633c3d51309f2942950b0c316a9188791323439cb13a41cc3a48b1d62ec3a46892633d170a91ae1d23a8659130d23bc9f19213e3252310b2468788192211a8b9e20db1ca43c5a956152245070b524c2a45aa261028b84890f27c4b88f89127416a234e92c42d4953e4fd)))))))))))
(br 73
(br 119
(br 85
(k 7 18 0x3d4d943c6e9111f60f22750510e10a2749197e1c63646e8c71a22e4a307d2363442e8f320e20a4c8892bc2f424871192214f10450a63ec459d6246234509ca142132909be0fa234648891427b83c85191a17e408993a41f44291b20a18a4087c93a284fd10f1092644686d1ca738918429121244e8788b2284d5)
(br 145
(k 8 23 0x6c89914235c8aa266f8a909911f37c21c8b075314a30df0ff264130991162d8859132bc3741acdf1f43946f9e615e274e308b32c37c2c8f31961f45189946c22c6f86fa3616c3d8a10fa2c5030791ee1323983e87928c25c51a3615a2c48b06a91a548838652bcd10df1461e28d8a919638d1706f9462063c47293a09d28c909ee08647ca90c52bcc305491130c28c549be13a458868fa1e64c88b8a913222ccb06e97a8da1e0b60b24b857a420b64585883f28cfb06193a1723c85697a45c1e4890ad0165483594215a2845499605a1944b87d0b28987189713a588059130c67d9d60439ba4e8588fa3cc2750d0d11be1122a8a14744651f03d0a61a47509d0ea47411c6505e224cd0d10f616c8d03b88937c3e9192f44742bccd40c2a44589932cc7)
(br 115
(k 7 18 0x31c7da121ed050a32245789720e1f68686a8e11628d87f8650e9414f910513287844c4b8fa9081b51f12e484264a31e28884485da0e1ec485050ad25d030628a94144e8630ea0c6448f94541cc3b505073424458fb1321a47f8549ae0a2888af42c2c42c5111322a47c9e61320fa4e84e8ca3a45687b11321e3ec8d09d4551d)
(br 125
(k 7 20 0x4ba3e2851d1ae1aa588c319210f384429091fe1d47b11d19219a4b8ff2241d4224c512e8b8428971468888d8b123e728509da2122c43da0a23a4390b0a93cc21e668429462bcf90b911a27c4c8688d52c45e8a945405e3ac8789a0da688a31fa1122843e9be152858508b60fa285210a118c34487374284cf)
(br 135
(k 8 16 0x1c2449123743589d1323cd1d0e21dc1c4448b10b1444438649320e27998a0e211a2c48f8771f478a0a20e194449111e65f821c41d134146c83c89d19437ce51e6508448a11d6112284d906b1d621ce50a1192748398f51d61e2618af10e62a161d618a6c8359c237c74835881222484dd08d1dc3747991b1623e8549e212e50a2e1ea1ca8e8b10974442c4e105e9d68287991733425ce911b3e414c4c8c30d68a9960792248689d0a93c42ec8591a284d7)
(k 9 26 0x11515237c718fd1e6444dd14440d130334640cd090c902c0cc650648668e88d07306693a4585889e13e7b8df04ea3644ca32fc40c7f875833176434909ba41c3fc0aa3a17e1483d11a44d050bf1724448391b1e60fa2a8691f24241f43886b1d23144691907d22482a3a0a63e4331e420a0f85fa3a50827c508a32fc829153c43ac648828c91526386508da422a4dd11115a788a10eb18e2a433a3213a5f88c8459192fc789460732fc5d8f311517e6e890a323e4648a11e26c88e08e146274368d92fc2f446a121e243a160df22c368670f20e65d804c472a44542fd051e2518588dd15a28c4f8a13ac1023e95e8b8518af065464648a147c37c6e87105e9be568849421be2841b0a1184424b91e605e424308ff1c23cc8d97e2162ec308a632c42c2c51d15a31450850a1a1422c5130cb142315212227682c86b21a33c708f31f23fc888328ad4748b07311921c7f8b915e4241948b47c46c7988e9161e6768f1334226364df1133b4225091e647c508fa22240c6590722a0fa5f9191ba3c42f5051113cc314ff0889123cc51a3e284d11071ba2348d8eb11637c3e8f90ad08127c3d88d1623e45919e1fe2f43d90b1cc0b2568b13d41cc4487d4551707d07d2b4549d24b81623ea0a38c4148691b23e4647895a20a358818cf236628e107d12e38d171ba242434588eb0c54248b8e10e13c40fc46897414a10ed20a45c8a8a313e22e5883d8971ba4550b2fc3548b9fe0cf20a568c50812f42747913220a45c4b96215a8c8589ba1ca45ca14742fc3e85f9624148586b8e212e5c8839427988686505697e8e86b3e45b))))))
(br 113
(br 85
(k 7 18 0x23a7e90347c829010df1fe8a86f8f344411a8f8c21e62450701d9a213c818770a685848a261422344e8853b427442a1a0fe374698852028b881836881484889152641144e9031a22340ce6b8da39509091202122568771da45c7096a09922e368850ca2345a9f61f62643fcdf23e2b4848f716a23523)
(br 59
(k 7 14 0x27cd113a4f8a114614923162216224509da06c28c5309f30c30428d031a646c638c32641ba4e8a109d27c7a9be1be1be368670fe7d88e9192421cc898691d623a6188e92213a8a84ea125a83ed1d08f8fe2f5050d343428c2a9da2366e86e93a1625a85a86e93a7a84e8a345517)
(br 145
(k 7 18 0x2845685316218c9d12e2245090d45c274612f47b91b22a1f246c4e8c643418c588753949908093a2c48b84ea1a848394bf15a3144496a0d613c808370e20ec8a88730c25c2f49d44c1fc3ec4c8c6738568b9112578338738672d46091b0632bc5890220a4742d84293a1be578408892265a92a12234c2d8610e61aa608b512e0e6579a223a2542647511f2bc6f89d0cf13a2388d31c12437c61075244688730bf34c1d47d89542c44468a3239c9f)
(br 139
(k 7 14 0x3747aa361ba8e8648dd43437509056a1a7885f91d11d25c7aa320aa1d44289515a698648f10bf374628971fe0d23d476a320ea254569a69086489704b0d22f5191a65a837c9d12115a6982398e14242c5887f9a65183d4711426c8508b110a234658d125d050a313a34c1ec9704b9ee6584b8b640c16c2e4d342d1f12101b982518851e21a25a9f607125c358470859422d4469a61322985e97e22515)
(br 136
(k 6 14 0x314869fe1fc678df20e464a10cf46c186488fb1ce0ea2244288d25c708368791122351d47c4749511b0a13dc638509be3fc1e50711d4642346989110a8f93e1e621c828dd2c43fc3fca318e1fc8f8cf264244ad)
(k 9 21 0x21a484f50aa2e4ed0ed4044048111a1da4c8908ed324484f30ed1e67e84c8ed09f3ccbd0f31a62445ea3211a30c4c8b14243b4849191ea48427d0d09f3cce10c3192264798fd0c316a709091f63b4e7043a063ec2444f8fd47c758f31d212a8388f95a2328087685aa12465130971d63ec488cb13e464698c7434254849190e243463a367c890868850a42769131022c42051911926421a464ed24214c47cfb1866a86aa1223247cf911f384ff0569a61424884712e14213a58a1208a14c3097e15a27cc30d12128c8e709712286841d212364248c9322424648f9da10a20e5189115e33cfb41421c508898d710e8287f8d614227cc309f1f2354b911f14c678e71e620a388768ca8a8698828b61ea7d8af06d25c25c3f0f51d41ae3ec618e20fe1cc7aa0a2b49111f12a2b45890e0b51d4690d712e1a44893214646c7e9151d64643b4af09e27c618972e42445c89709e3d46b9e61ca3443583a9121421d84392a06b1b4439aa1e62785093e848488b91423748486f88925c2d81b8ed34cc71050dd2645a90906d13e7687539d0b04e8c620a2846d0df13c1ec951020c6224bd0df18428c508971a6464828dd2364c84893e0ed25c4649931c37c748899ee35c31d071fe18e3944a89f47c3d9861da4646196214237cf306e9322b4264ed1e6738208e71e63d44a8c50c517c284628d62b44496a2363742850b0471ba578f30af47c2445794609e2bc3197a3fc1e44693e2c425c890af1466b9a21621422c4711720c64e8411052543584a86b2641acb509d17c0cc4b901132254890710fe1ec2f91a848609210810f65a8408710ea488df07b1025184495e21c09a508fe0812bc3f89707528cb93ed1d))))))
(br 107
(br 85
(k 7 19 0xbd11634488889880a4622c4aa12222858889522b4508813f44885b073344518951112a51f10710a20a3f49513a3b46e87e95a9083c5233942bc18c3ba467a87c8450af3d43490b2021a63a47311a8b81c4f9216444358a10ee2350f0bd116254908309d2394689171e68e84691d0ee32c5c9131e20ee284d545445c4e88b946344488a91172ec18cdf1167f8488df0af0ce43ca910a4750d)
(br 106
(k 7 20 0x8c8cb48c858a323427cfb242054708f12063ac0cd1d01b9ba13a2bd1d1ce19c39cff0fb2164688e0673241a223a0a21c3f8df0af0cc3a8e119e2f5130e121640c64882a2619642cdd0471ce7581c4c94742b44ea1219642c7d8a32343d0cd1a230c0cc8b1da0d6334588fa152858918b113a848f223a2124a8eb2161343e83e9f614c0ec788530f23ec7109f1ac5b1032261467d90b1625f85483fa061864e82d9be242454910033aca1)
(br 120
(k 7 15 0x4090915a4289509128c3149f0c3274f91172464045487492a2046904f8af146628fd08921434c9538445c285231d413a918ad3d427d15089152284568951be454688758fb1d5211170c52244289d0412b4ed1231462745486695a2540e4698e90f64544aa1a13e2bcf5324710f21ac90881222254658919131225685d8af15a8f85189d40c254f307b0cb1b4a103592a1b43c89d4243445689f21505)
(k 9 24 0x918448912bc8e84fa4212a2448994619e568a908b1d612a2342a8c51ca57847caf34c21212a57a465183e4d312340c324eb1fc40c7d8ed1d611a738ce1ca2062bd231123047590a0e12223a5232a4b90918f32543ece511205f39c3f9d6464570b90fe22c334eb1462142b8a917637cdd0038aa1b428c5481d93e3f84a95e838518af1227a82388e886a2613e758fd05520e199924242b45b23e4641868f89f1f24447907d10723e1fcb923a73857857a123f47291a1926f88e8b11fa1fc434af13e6983d85c96227c7e88b2fc7304511621a2b42d08b3e432c6d02a8e63b83b8710ec434e508588a18c368921162b8a943c3648792110f1ce2a47c9ba20a6f8eb0a11467e87e8eb21e8e8f30fd0b13147987510a3347a8eb40c28c28c8fa3a2b4548dd43419c3c8668fb1f26988b1823f4414589461f622ceb0852a4b920412a12a5891d0ee484b921a21a3584a8b927c1dca907f285150e120e08e1442d88d1627a870a261b28084248f8898be4548e9fa4342b4f91ea6f88090d1ea43cdd0f92e41868291d21a0a134d1f2464844750f39407b1f4459092428286499e474588849f2284eb0511621d4414e110540c8e870a461764c9ce1ca1b48f8772262f4868a91f21a6455173b49d22c6888ca063e41a9072124444290d20242c1e48ca2620a2845f90f1a63ed1708522e41c5e9011fa3d47c8aa1d419c3c91913a628858fb1427285890311128c7e90f4743044e8d309f224548ad0b61ca304a14841429091d33c33c8089d1322845487a93e13e394b109914640c5883b93a1464f90919e8286589d1322844f97a1522c44389942d230770a12464e89f0b92a51500f9ca0d63384510a132618810a92b4132698a14141fa3c87d40c48c22c772163f8c547cff))))
(br 101
(br 85
(k 7 17 0x3f4b51a67887f9c23a48b880a263942343491d3cc1fc7889716a628839133b42fc8f8dd1a6234898ff21a8a8274ff33c3245a8f320a3b41f45a9051da6a8f90ed1f24145088d45c46c3e891474f709716a2a4fb02fa3e13c244ff11d1fc5f9ce0871d4798690ff44c848ad19212e31c5a9ea2e50b0f511a3e4858ad11f4245a8991f61f65f87486345d0f)
(br 145
(k 8 17 0xd1394f9202435071327a815d0716a7882f8373843d51710d1023c4e90788f91ea83a3620e3c47c91f19a455130a90bb2d42a47f2267d83d46309118e3a82789721e3246e9321326682f913384e710f10f19c868668f121a458789761fc3c48109f25c11a16a8390512e8798e2262f4468dd32425cf53cc42417a9093e0f258890a2a1f67883c94208522c8b899274ff0a90688a917d090a93ec3ec5316a2650b11715a0ee27c8b2121e414c358e92a445cb10ff3ec454a105f25c0bc224f513a3ecb53ac19c1ce3c9d62745a8850e520a39c839161162a44ea1a1d643c4e90b474454f507513227c7f09f22e2743e92e6185a85aa2a3348f9091ca3ac3ac9d1091323a4ff0ff20e22d1b0eb3ec1864e8851228b88f87731c87)
(br 142
(k 8 22 0x2841fc4f8ff21e7584a9ca17627c879c21a6284ed0a1113384728eb0e143c230398d67a8699ca254f72163cc758c721e46c2849f05f3fc3d88e1a60be7582710725c25d1307e97e448ff0c91ec7d1211a227c3e9ce09e1fc4f85f0eb45c878890eb4547984e9fe6287b8fd1d63fc45d011ea0ba215210728ca1747ba32414cf06b1ce34c6389512e26444c9f3e42644b87993e15c8484ca362e4678f91fe7d84b8d90971844588d9ca15a6684f90a6e83287d8862f4428349d62447f85f0738923247b0b513a8383d9070d625cd30853e4798dd4341ee488b10e625ce907997a1ee4e83343997a3447c8fd11421e388971861d8e71f60762f4c90ed13a4388489d42c27cff08b13a898768f72251f)
(br 143
(k 8 21 0x172738d30823747c8f11190e60751ccf74242f47890917682861a260e625c34c5497245c7c91317c678458c30e637484a1e3ec15a699fe0a13ec4b8cf10912e8384a9ce10a898ff38412e848849ca1124287f8f23f45a8fa1ca3447b8449ce3847488a9fe45c224f924422625ce109719e3e4429720ec7f9e61122d47889513e1125689708908945521095274cd0f911b3946e8ff0973b4708cf2263cc7d90e1620f61cc429723fc618b50732ec3ec338bb21d0b)
(k 9 30 0x2168490f0589ce0c73acb50eb404354a918a16a6687aa16202878808639ea7282d4548c741cf116a274e50c622c5f8951e22e4878224f52f4548c73dc25ce91fa21e424dd4440b5284548dd44464861a16264848bd08b18e7690f4343747590d1fa1523647ea0e425051c222225cf30ed3ec0d52d4bd08d31c688a90eb12e15a54a1a21a11656a0a18e0a25493e0a916a1e4eb212224cd0c7142254fd44c2c48689f3e414287858887212858e710f254768358a112a5f84a9091111625087118a3f83fa0a0f66785e90527c7ca2a1ee19275869a1219e2044ea1e21a6e86990d3e42e44e9fa0812a50503a4b5434444cd1623847c843ca94143cced1fa3985c90d45413c4689f31c7da2e1d6162628e717e244679051e6152358628b213a162488971a62e48705890e1ac2d50d3342d42d49120a3b42a4b92841145a8ad05f2742c4854242149911719e7d8e14641ea435111b23c480842a1210e2847da321e28285fa2e44c7e8cf22a7f87f88aa0e22a648828f721e3fc85a0222e2f46e8411d61dc83a1a22a7a8b11f20593ac638f910d39c8b8d110f122164729ea3743ac699628888283a95a284888991623e5091090992c4638b51a220e234428e720a45a32142274589c23ec17c41c411121dc238fb0d64fa3615a1645a8810d915a4047990b12a4390511a0b51f43c8591ba234b103f8b26481f4b52f43d44493222611c4c9da0ee2543acb115a2644b8b531411c244bf12e12e789051920be5a8dd4343fc3e8c305f1ee45c8c869212394eb12206a5c86aa26508284eb15225ce90eb07720a878d51c221e8388d1fe3cccf0a120e3ac708ed152264828cf3ec1dc4685d1da354828b11320892fca145521)))))
(br 95
(br 85
(k 7 16 0x8fa3643c6f8fd3cc37c48a161167a879a1a11622e799233dc3cc728d934447c3b43b20a81839a0e0c68986a92303b40c68848a2622a8399e1f2122818df2161226890d1ca3cce711321240c3e49908545c488d13fc182368a30fe45c3846a8e52142467288f9922362c90122cfb)
(br 145
(k 8 17 0x1ba8d8319a684942688371be2d43b03b1a6058818f20f23d8e703b0e71ec6f91728c3947f9031be3dc7381185090d0ed1b30c0ac40c3b1e6384870519fe3fc818ca13c309170b2698819be46c3fc8790309e45c8386930c194388630e67b8709ce458878df0cd1be454868921624289d1171e64b8878d920e39c7ba361be17cb50bd0c327c7c8c51e63a437cdd10722a424799a22368b946358254a309746c2424596a1466f8518b518416a318ff0e221c6f90a0e728c508fe7d8709151863547d86a9ee37c364709ea12a264468ad22a7386f9e68984b8a30ad1153a45e9a63045a83aa061a21ea6c91312a7b8749f61ee1fcdd10510e244df09939d0b)
(br 141
(k 8 22 0x1ee8c90f2224248f9071ba3841c46f8871ee808fd0c53e40768190f20e1a6678f703b37c3e8b539440c119e20ea264e70950fa1c41f46896237c7e9e62123848784ea060e67384c9ee2123848e8d52e439ccd1fe5186f86c8df3e437d0121e076818ff03a87647ce51fa3c47b87b8770f63e48a86108cc30df12113e698ff0ff28c7384f9ee3ccf50471421e639cc51be1e641c870ad12a2243d85f434244798c347c6ea1620e1327f88892137c7e88f9f21421f44c9ee20a28c4c9ce16a1f46f8b11fe7082c85a9c26785889f3cd130509fe13e798868fa2645a8454d32168b8728b541c2d41ea689467b83946a946678518b539c0964e8d91166f87990e3588688e9051e24345e8fd16a708c90f11aa7a9150e11a227c4b8f13cc3846999a0ff28c5a9ce0c92c4518973944382348393e2c52119e37cfb)
(br 125
(k 7 24 0xd52328c9151d23347e8f320e788df1ce1e287905119444465130f145c35457115116328ff1050e125c6191510222e6687d04f9a67fa3e1da47c468cd17a3f4b90e70c64448b8fd43441c22cd50851ec7f8f90b9334334810d52d42d50d1121aa186728cd1a63a47990b25c0bc394710b642c848cd1d21425c85a9ea3fc7e98237d1d03a8f61fe2e42e4a13043047105f0e24b8728d308622c7e8ca162214890b116a83a420b61fc3699e08b25c87)
(k 9 22 0x911ea0ec16c3e49120a6787890e19e4744b07322c22ccd1171da3a48889919e3946a8d13fc2e4258a308716c28c4b8cd0a316cff0a343427cf13cc23a8187f9161e62591f05b28ce708791728c7b8d622e1220fa8e90940c359be1c2258968f8f72020bcdf0cd3fc1fced0f71be6a87f8589163f45682f36412c434df19a8787b85f1f20d8828ed1ee3d422cf10909162c47c9153650308b0568387099e0a312e4148f91712cf30709167384382748b37c6a8ed1ea41c6786f9e623e4343f9193dc7387689828cff091284668cf21e364838e70914347b04b1ce22e474458768a2444158b11f207625845a0a0ed2743c84b1ca29a0609722c8383284b0c245c2fa06898848e520e3d86f8d615a44c588993fc12c4647b13e0da8e92120613e2d48b0d67b9860b647440d170f11168087b8e546422c3dced1ca3c51f1ba1167a878816cb11ea33cb93cc1ee45a1a23e4447e8f50d13cc3b0d61ec0ae1dc3187311d16d1f1ee0a147c4b0d63ccdf06b0f627486a1e0f60bc7a85b10d4744c88b0d621cff0d11ba3548a8359ca2045e90310512245c8b1e63f4868950b61ed0734c1ee17276a321722327ba1e10f1ee5c9e217289843cbd0ea264ff1190be26478a121a643c8c9ea18a1ee16836a1a3a41f875132488344b90ad11a1d43b98644d051171a61ee3a8511092647884c8dd4846908f8da1fe37c6a92e3d42b4e90d341c448f909d3748707e8972e46f8f52127988485120a47c4c89139d0b)))))
(br 125
(br 59
(k 6 13 0x6895228c4c8b10993a43c428cdd0a33547492a41c738b53446a8eb11243c6795621e1fe548519be1563f88496a3ac8e9420d32850d0a30b123e33c4392a8d83f91b116236518cd1d61465d839c7b2d4c5)
(br 35
(k 7 17 0x23a72a2a39c858ed23e23e2bce10ff354264c91865c851858a1e39c7f98a11230c798ed21e3ac6993e1021d44381b9121124287b18a6e8484751221c43d8488dd2248b8c533c1ca254a31762146e8fa23e254224af1322ac7f8b111b1224f9a20ca0ea2444c8a92e41c4591ba152204388d11ac43c7b8fa254e9)
(k 9 22 0x2251348c8b8f31ba3447f848cb91642e422c7d17a3148123a1a2224408e21723848e8d52540066a9211fe1aa7e8812842d42a8fd1520ea338af0d10c27f84b99a3285c88911d17a4087b15c48c328448e21aa4a9f2172142388509120ea2f4953c41f43fc7b0c621c3a8714142540f854912112668508fa41c5c8f31fe07a6ea1a11210219c6e91645c7984588713cab07f8329fa6982843289a178508d13dc11664a2633c15c7f90b3cc1f422c890572543f9760ca2543e88939c2545087d0fe2d86e8868fa3448e853053225210689ca204328d515e3884a8890da1ec1fc690d51fe3e8578e2314f50449a21f44a8a120a4347f9be0b61a43683a98a1f42b82c47d1122ca360911c43a8811721a42847f19e19a7f83f9ea41c630850692543687d0e2284ab0b50ca1743a86f8dd1f47488391f2541220f51f16a6290e1d87b8d1109224788e51e61124385788913e2c4f50891f413c4f91f2542e4449861fe254eb0b91d643c578a913e21e4a9ba0a93042a46712e2165a9420f72e44f8e909f25447c8939c22c4f8a137c1d6918af33c2d43ac6788d43c6f8af3146b0a90890ca2c4828751ca688548b148c224589ea16a2bc4f8224af39c858859be13e1f444a3e2641946a8f11d6678ff3141c43547d1e2264484ff3a43ac918b517a11d3547886537419d1303d1e26887e87f20a464f51d24a8448952ac23e6a8dd1fe474918868761ee0f9210d5124354fd0fd15c1544b8c31944089091109f47c918c33c447c4891d1021a67fa2e14630448a2620a558b12841225487b946122324eb09125c244af063394798578a91f2224d30d10f7464578f520e15c55a06146214b12e45f)))
(br 131
(k 9 20 0xad1422545c8f30961ec3a50b3dc25cff0b923e3a43e88595a698394848d915e264548b53dc2bc8b9a69184a8ad14244d0304e90134cab03b05b13c448ed0c645c199131566783e8559121565685592a2842845b3ac3c4568569da0ad1026a9d636412256899102234e90ed0ca32479876956192758fa0e61f48a8873743a9b22f4489150dd4244e90b2325084b8dd18e13c2a86c93e33c3dca107892e2a4ad2243ac3c4dd1a209e748f32542e44a83d11a2448a87d0d12243c4ad08d2741f4398f1374f506e9123d44e8650c31ba3a49504e9723881e9a27084e8e909d2848f8551ec1052647d2121a44383e95a15a4683e91625413c5085d11b2547506395e3888f8f67288e1aa1162648b9723fc0f25c8e51767985089f0da6187a8a10ca648c70d51d62ec798c70b93247a8fa156284cf0198e90f25c8b10619723846c8cf124710f50b93ac6c8cf2022548907d246246448a319e1d65d86189d284dd0891723dc17c7d18e13c2844a8fe182388789860ab31c8a9fe688a60fa08b3546192a13e388434950fa394828578e208d8fa254b94746191507d3a4470710f52547f8d3095414748b12262f8328710b11522f83b344156869232b427c2f9127387f87f1ba3ac748bb0eb21245c6192a0e63fca10eb16a1326c8c917a5683f9a21e22e4879e60a12e43c8f50ca2345a90f0d122428cdd31c21c918879623fc2e49d16a6985d8d315a67831c8789222a2a89d16a33cab1dc40468845ca131c7f8771121d24a85a8749466783b87894243c449861d22d4849171ca254eb04f0be2bc6790f1fa434d308912a284679561122c44c8a90750aa43ca10a925425c28c4b9d23e851a126e85a89509526417c279121fe5889f21e19e3fc4f90f3a4f509706d1163f4729a620a3f430c9f2a417cb519e0ea22c4f95e5686890f20a27c748689122c42bcad39c6b)
(br 137
(k 9 20 0x2e41791f48c4b81f49708f94625c67a466885c91a12a80848c8f8c73dc7591212e0d119e4b8eb37c6a95a0f2234638ad3a40ad48c4b9d6234234731460ea25c7931433c344f71193fc7a86c8fa1ea758678579ee3ac890cf1d64a83c8a912e7488e1923cc7884ea463f48d9421be1463648f8c515a1e8468c2154e70cf1122b46691f2ac8f8953cc3e8e909f2ec25cff20630c254f70769ee448768688fd1b27b87e9e65083e8953ac254468b50953a44b9ea2062ac4b85599e56825cbd24240c3dc569a21a2318569d212e509be1111f43888913e0fe4a84b8af2b4e717c2e4798eb1fe1f4678669d2454808708ed2843c4848c319e3fc178eb3146fa1e22e3343acd913e1d68790b23e1d6768434c509f2e4f308b0a1364ff0ab08b2423d45a8b93cce107f8ab2ecd11aa09f224508509a23a4284578fa1d625cad37c0f311c469721d63e474a1a37c2550123e1e225c4a8b5344508ab3dc47c1944709a20a688b50ea254c70c90973ac3d851a0a2848c9210d12d41145a9051ea2b50f06b48c1e4879566781c4e90ea2542447d0d11d2358689561222a44aa3e07a8682bcb90fe12c6f91f11a4444f98a15e22c5595a738a608d0f939c5597243c2e50b176404364669e61727585c8fa284324509172362343c8ab2026785e9be14213e43c809ce3fc758df2240f66f87f19e2ac47c3b4669ce414558ce48c2acb50ab2462d47e8df22cd101715639c9187388643c8f8b12b477)
(k 9 20 0x5d87f986172254304c5112738519ba172374d30c71fe798758d30eb424829231464543ad1b0ff1ba3d48d8d32028b88d91939c1a66e8e71ea17211ceb1428787486e9a628456a161fe3143749f12a284f31ac1ce578c71fe09e799a20773fc5d8d11e60d63a46891939c858f717c3e4224568f93fc10a46cf33746285d9120ed2319a25c2d91b1e66f84486f876618648d31ec1865c83e9a24348089187d3741a25d8dd224224ad3dc0ec18cdf33c3e4798c345c1c46291b0fa2b44a87891b3cc3f48939c15a224df1ce3cc8d9561626990f19e3546184e9ce3dc4651b2e43843dcb918650850a02087374890df1e64a84495617a3c4738af18e37c448799461fe618508713dc559a20f734c7395a358788a30a612e2acc50fa1e25683b40c384518d30e1284568708cd2361722250924647417c3f81f0866186894673869a2e1a66785184f8a123a698cf0d324233822a4621cff0a31a21727890d112404324788ed1c2628ad16a8183a4d310540cab0e715607c484e110e1f48e8cd1be14237cf13cc21c096818f3156628890730cf1f448942878ee067244274b90911170b93441b8df15a3b4449a62122acaf17c34c739fe1a613a828d50e21dc34c8912a2846f88715e2b46b11d1fe298828568b91ac7c8772060d62384c9fe12e2446090f14cc304b97214cf342d1f)))))))))
(br 79
(br 133
(br 121
(k 7 17 0x176101464a10dd1ae3988910d28c4585088913a22c530411863342f8d71ac27414c910f223a408a31320be4b88906b22cb90c70891ba688bb244528af1d62e4638731ca608394f930c3b86e8731d62bc619be34c710bb0a625c2844308d17c4483c8d6658464468be2323b8cb11210f1cc6b08d1125183b8891464298a0e6274578a30a10d6638508d14846584e8a625ce30711421dc298468a32323589912e1964485185b244bf)
(k 9 22 0x434234c50c9214474951212040fc40a220e94547a9621d60b4ad1092d41cc409ca036424a508e8860431aca91a61a6748659da23271841ca116a2988c86b14a46c8f85ca4222cc308b1da4450911d2c417c628e63a86fa063e422261840495112688f910a08130ce50752c40fe3585d0ee44cdf0b1192848b50b13ec3fc3a8a30e634c8d1091923e4f50970fe234e92062945113a898fb17208c2243f89714c245193ec3b85320e48c5c8ef16c358e908911a1fc2d86989d44c2263f88914c3452310a6585f8d10951ac728e90af3141dc48972518658850f63b451a061a21a60fb254d13c43bce7142394748529ba14644c3b98a212212748dd224244df2ec1de6f8d720e2fc748ed20628c28d090a334ceb07f0f61e4428fb122234e30a118a2e4488df0d72141dd0912e3b4730dd0e21042691f1f61ea3ec891ae0d65685322c1c43b8951ba424398a12d4bd0df14636c39c6d8df1ac28cef1763ec3fc532061dc1fe518a117e37436d191f624445a2635c1ac2d8dd04617689889a46658388c51ba35c508e60a21d24b92322a12a6089191d0e66e9860771cc2585320632c25c6b38c9904b2321ae698359c60a68483588121a2d8719d60c2404338750fe1dc16ca530c0a28488907f3e4749011ec2bc898e31d62345a94619214a5c88d16a16a3d4bf22c16a1dc610ea2742843b8d70de5c8b10d71ac730eb14205a4a83b0b2274324891191dc3997607b2e4358491a61dc1dc7310231c294fb1d68781cc69a0213232439a1228c2fc699c68da2e23e32c3451d08211c268530b21022464689113214cb909110a2045a89d05c8e6468ee1320de1e4359161dc5887b1021164295a146344259031a61924047c8f62ec4c83aa1232c950e30b630c8094212a1cc6586b1021023d98a17217614c458ea1cc3583987f1dc2044c8f20ee2549146505))
(br 113
(br 61
(k 7 18 0x204b941439a121a4378829231f434c918dd20a8b8788e72461a5211112262848094a0a112e8b8e707f4241cc7d384142398f10732e4919a214a1cc3e9be09718e5c8d314a1543c8758f9242848409c22c83e89522628425c3d1da1841ac7f102142429ea1021fc298df1de3f417c3b90a7f8848ed1be1f4398974742122891d17e25c4148e8971ccdb10912a45445c9d0e62041ac7f1091e4d70a50ee314588ad0fa2f4fb)
(br 132
(k 7 19 0x1f21dc47511242404315070f91c42024e8c92fc1447c92a19611d2448289646c235012e42443ec5d8fa8a814507284364888910711429084e8ed384970f512123a648ed07540474850901394364e13ac1f445c8513225c50846c631d64a962192384388a11ca5487c91512a3f47288d3441fc5085f0a116240431a3a4444a94a1421f64a82f8731e43f83f8ee6e83a8730ee1e43f89d1111a64288ea32234f1)
(br 128
(k 6 12 0x6b2744c83e8cb25c38865a3a46c5797215e3e91a14614c3987d2042344095a0811cc3ac838fe2a44b94214634c1bc9d2fc25c468812541547e8e50952bc7703e8e6414888a312e1dc85)
(k 9 26 0x3843846ca3a244434d11fe0e28b88b9621f630c44cdf11d2341ac318fb3243bc7e8e14344748990d1c240c7d97a1072544888512e769e22261be4347e90323e3ecf13d44743b4688f118637d051ee3fc7d90322e434659d211a1d48b8710fe11a308388fa2144c8811220fa45c508ff3843ec869131ba414508f11fe68a2a0ff115474638f10711844a87711a358d32060c644c818610fa3a47b8ff3ac1ac4c8610a630c818631a62a4fb0ff0ad4547e83c996214d107d1a2215170770fe214469760f7344789b61fe4744c90507348c910d12041fc1d64e8fa244474810a3254204ff0af102569c20951f41cc9110231422e698971ce314852c4f90950a125c3f8eb13a2146c8508991be3cc3e4d1244264ff09d122384384971a28e84c8fb142818708a11a22647987146c3445095212a1f44e88545c1cc5191d1420ec548432042a44886d13a9182444a87748c408e109d12a25c81a3a78a32096518af12e3dc8d8fb11b30c2f1d645c294d31191d25d83283b92a45c3e8618be09a2548b85f0bc41c7f00c9187c8bb12e294919be1462448c8760be1fc244248ee1223e8c612a25c4682f1023645312315e25c344a90e10fa3f8991ac254254f110a0fa6c8972466482643f94614a429ba11d08546cf13d40963f8670d70d6318c30a12e4518530810fa2f839c529f22a4650a10d61f4bf4541467a9b609e2a43f8f110a18cad4440c60fc3a9be3b4838888f505f48c990b13cc254e10770f220432c8d0d72851d09512212a6f8ed11a2984c9111be3b46f04ca221d4254e11e617e8e8ff0399421ac89a466188892312a1dcd10f30730d64647511f384319ba11a18a284710be7d81a48d2061cc142399022141fc42a320850f47745c2a44548d05f1cc3c835a3a1dc4a84a9da11a8b83c89126445c852f521))))
(br 101
(br 143
(k 8 19 0x8e87f9c21b28a8688ad1c28286c96220a5c8e22a44c8a10d51e470891464364618a91ce48c82852a327e8464fd20e3bcc9079a0a4746b91718e1173bcfd11939c48cff3a446ced0970fe31c8388d8c21e66689d0739723345d8e10fa294fd0cd0fa1e452a1e20e3b4749221fa54a2206e0821c48b19a2bc4885c8af122324d11c20f341ced3c411241ce11fe30c3e8a5074a22464913ec3c48284a889464588ed40c4542f8a115a1122289d0991c43e88e90a2223a8568a11321f4e507d0fc2b50521e0fa2247694a848388ed2222b417c0312a1721fc328bf12a1783f8d62c448c549133241c4c50910d6254669767c814c35a2a3e4388d50f31f41e4488d317e3244b92a1225084487f11a6e84690f1323cc8508b0f61e43e9ca09646ca54844442f84483fa128c8af0af1ac4e83886b14a2243e91611a285210d71c21d4738f623a212898af19cdb)
(br 93
(k 8 20 0x8789187d41cd50ca34c798728e91c24e84e8f311a0dc258a145c8d1ea0dc7084b0be45c3e47920644c334dd31c1e6294231a60f28185f2042845285095e1da41c650be8687a91320e3951b07991731c819131aa0d68786513a14218c899211f474850a1a7585e91b22e34c48ca512212234c810be152838808ca10f3ac57891454749f619a3ac838879e60aa29466a461f67087d8992462a51d0e11093d452a367383788b1a240c7d8ed1052364449092341c48c6688390f4848498e11b39c1ec5091b10287a3a384f111d0f3194888319e245c0d68ea3620610c3d853204ef0848e21221c4fb0ca3b41ac448d311a8e8529420e22848188d45cff)
(k 9 24 0x3e8d722a4347d9521e44c8868072e4364308f11626483647d0c6264618d11f6134f90531d4848878071ce41c869031ea116788ff1e64e87c98a0a94447c88b8f61a644c299623c42c5212121d4318bd0a14547986c9033141b0d714207716cd91f60ee12cc505b0ec234408a618a3d48a8548a625c2f87722411662861121224588c618a3d85e0dd222548c91f20fa6c9090b1484454448a618e2bc178f635c50a020ee0f5274b915a1326c83b89d4344a8809420ee1944c83b8dd1928b85f3146883ba1211a22c4aa2a218568c509d1942686292a1223b87114208b3148a91213a80a3205b01c2bc7585e05e40ca519a3643e44312e374839da11210c2748092106c454328710fa1dc038891ae40458a4605e086528b11326c86e9da0a68e9d21f60ed3bd1b1a60e1295030fb31c424769d644c7984088b08b3b4d7077a2a10a528eb18e44c610a918a838409153fc2a431825a123c44591224646c7988518e116234ff20e6c8889090632644596207d1021dcc50c6454458459b28784688510222d0115c107364549091d24642547b41414c16c7aa0a4641b04b0a61f888854923414589b607b48cf91071443d4788fb1924148a8dd2463e48c8c61ae46c6390f26446c3e8e92124848c9231327387d8f93fc206829da2421d650834a0227435ced0fa3a4bd0eb0790b67f8c720e1fe1ec838f918c2543e90d0a2454508ff1f28989085b1161ec8c8531f2739c20a22647f8751da384749861211f41dd230e2284f31fc0c222cc511b31c548971151d42a48c8e93ac2a43cc898ce22c3347923644830855082992484a91e6808288e10ea2048e88e9d21d2468619fe2364c8668ff29424645cfd1e26484597a4e8318c309e0a13fcf30bf14a25ce90f908b13a79a461051fc7a89937414c318f30fe378414d122e3d9b212e1ce3f8c73b46b)))
(br 95
(k 9 22 0x4c8951221ba1dc808e90954642749904e9221f4408a625c204808531bc204f105b12e1ea3b86f07612d110eb0ee218758b11f64444e89518c18c6d9233e4d303c4851221e5092464041222d8630de215110509221dc3190f0a11b2338808a113a4446c92e12a204b50a12220ec850ed086548214891221e4384751023e44e9e28c9860ee6d85b13a2c47d90d1e23fc448430b118cd320e46c3eceb1920ae0e22d84885e0964e8798de1dc4483b08620e3182d8631f67584c89187e234218ea08117c3e87745cc34841ca06629131f24349084d0f32741b04b0b610a758d315c2342848110a808798d30570b27583b1d43ac698572c406c3cc570ea4144e8f536c18a429da0d9142408650749134748d9192464887d3dc2441dc79a3636c828790d12024b88623620e488851ba1da8988d9e60fa8186e8c325d1f1cc3648d840c5b3148a91324622a1d886a020f23644b1120714046c9d6121404fb0eb2363ec629ee1f67681f89718646d1f28c1121323a84c8e23dc87a3a13240c7091f2b41ee4ca4609a1c47c83b08911c44c53055194bd0709122b5170e11ea1549185323a8288184d1092f4424d90d2164444b10f721436c7c9111923ec82a3e3e91621e19c608768790f51f4868ff3ac1cc619ee1028d87584322443c9907925c30c609f62360e63c48d96a2241f49707da3e284a936c48c6d8ef055444738bd1ea04308c348b13ac2c51b1233ec3e9161da4447b8430c51ee7a87b9b21e63dcbd0919b23ec758b21d66e8388fb2368f9463583a4549a61a6364530861cc242398d736c1f63c8613ac34c7d96a18a8483ec711ea22c7ea2e0ea224588fb18a318308429123147d8308b51d4a30731b6414518449a67683aced11228c588fb44c7b)
(br 107
(k 9 21 0x7d8950fa6188d83b11b0b66182d9f63b84a8c30fe2582d83b8a67982984283b0da2a47d84b30c5f05b07613c2b82d88640c3ec619031dcdb0770be758698244770be2b44a8b611b30c4b04888946c2247f36c1dceb1bc16c1d8fb0770fb2246e8ad0fa254d30853e46311b1e61f208422a888f21e63b8f51ce3f4eb07d2bc3cc530790fe31857a261d61fc548af3ec7f87d9863584a88d91248c3485f1222343ac7909520417c5b0db0b61b6408f11fe1723bc73a3644c759171dc12c7587f1f41623b9f61fe3ac1f4579621d6768fb22a0fe62846a3e3583289511217d0128c3ec264db1ce14c798ff22e0f32263598a1ea3748088514a13a6a9121722b45908891d314528d51ca4548284e95a23a768ca10211a5c89d0fd15e3650d20621a428429aa3e91609a34c770ac8b8c506e0ee709130b24542145f05f1942344095a0fe214630d33f448c8286b1163b47907f11a22ce71230db1dcd102b07612c14c8b0e736c7a8738d647c7d1cc1121d42251f13a3648e9a62d4778458328fe2d4db0d30762e47786b2266f8899da162364358358fa404254b509d424244448d33b4eb03587d21222d051fe4747688e9c20d68b9460fe1ac409153ec7b)
(br 59
(k 9 20 0x44c3d91b0fe0a11ba898e71d208644d230ef41cbb0430db14c37450a260ccdf04c85536c5b0448dd2ec464298f93142ecd11727988385b10d44ceb0eb1d22b4628d11720dd142344bb3cc6f8359de44c6305a9b610f264689e645c3445d8ef44c24679a0e1de7587987f0a10f2344749763acdf09911a1f4234bb1d6738e61d23145c8d11be12a898749d60de77839839972738254758d61643ac2c9123a4dd28c2bc7589522612a3c4ef0c51443c87396a0e61ec3c97220a56a061d61d646ca31a237c37d132061ecff1131de2262251f0ea1be3f8359013cc2846e8d10e91e646d1f12a5d86d8f32362d47898a1f26c86da0e0de2d43ca0623616c359fe1760b6839d66187f90d1421b460889a3e23e448689d23ac1bc448f113a2046c9ba699a22b43e92312a07a05860a3644c1385887f226288809020c3212608a920e2bc890950ce2245f09524628c6d0e91520fe4494a10247c7b07f0df344f90528fe1ec3289511a1b45a8a90a9204dd0d30f21ec5188d3fc3b4568a13acfb)
(br 53
(k 9 19 0x6d88d8e65ca3e23e5d88f8dd1721eca10b91e6518284dd3ac22c4498611b4347c85c87994236c2e51d1128f848cd14647111f1b63ac6185c9e63e83991b1d62e450a02078a3e5c8eb07f28448ca30a12ec47c891a27486d88f9ce3ac9512323622c3c4db2b40ce6d98a5d8a312e1e4284918cd1fc3d87a91605d3448903d0891e4508a913a6e87d0a515e3347a88913a19a5c9b61122f44e88d22a7583d4eb1464a87685d9ee1761f44b9be1027f8e70a112e6d98a1e237c7595a0c21ee2bc6f88d21e3cc5087a1a254986899170ea2644488991a1823898a226518409864042ec6d8711026e848cf72542547d0891ce254eb12322230c5795a46c21a618db0d915e4c83f8812d43e85da2e50a0e14625c6d8bb0e609714a5c91626425c448fa1161f41e63e92e21e32478912688518f617628c618329ee4085d8db17a28c7391a1122e4628db1863dce908d0ea1f4eb08114a2a439c579120f24c9ba10d3ac898a31b64a9de102102508bd11623428c95115242202454e90c13c48d8af224384889012423a45a9321425483e9f21763a4518b111a1d4408408ff2647c87d0b536c3d83e8af22cc50d107a2d4578eb1422a5190d50c536c2f4eb1862c45a95a09608c2085f23612a19c3d8893ac3485087b394224791211f41f48b324fb)
(br 47
(k 9 19 0x36ca11cced1425d8d31461ec2245d8810e61ed0d1d66187b1ce3143185b1461125d9f614225c3c88d3741f45d85291218c3d9d222218a3dc8920a40434c7b8fa1623dc899011d2508ca0a13ec5d8749123442b8e20fb314709211d628c508759ba0b66d92a1d634cad0c507314216c8c9212043145692a0e628c4e8e72341ccdd0ad1e40f2619120bd2244a8f68384a89d0953dc2183e9761422344089d0e22c5130bb1f62043d98a0bb48429863224f507d03c8b6618db09618c36ca30f65c8388790f62143448d1031421cc518d31f61ec7d0a13744843848892e46c768690dd1f68c8698f644830cfb2061ec950c30f65c83e85191a1cc30c892062541f44a8f66d83d8549b656a3e17a1729185ea223844c846c57912444819e6222328629f21d631458a0a1e62a4649051321ee5c90347434428c549121ec710a311230d170a31024345c85d9d636c2ec731f42ec3c8670da2bc7d8911b628c950db2b4ef)
(k 9 18 0xc51ec7d8eb1e61121f4a307e15c30c518bb0e22d82c88b8752b4165050650e22bc7898a0ae3e8389ba4583c8c91e63ec73856a364342b82d8f62ec164829e23182d88b15e0de3d83798610cdb07111a2443288c909254951ee41c3a91f0951f45d88b8af1fe2843e98a7083a8e907d3145083e8f6888608971d6374ed07f1d21d23d8c307f07b24463232448458951ba3445083e8f68282548f88d34443cc53e422c3dcaf12e56815c3887d0de628331d60fa4b8758a30c6464890b623437c7888d12e3242d8519ce1627585197a15cb90628e20e2918893741ccad3bc3b18d232542546506315c6d86f14609628c318e20ca254808b618a458688f617a3d42a8952222bcdd05c91620412c898f625408c7384d15e364448de8388384b0ae1bc18d130c51ec41c951f422c2b8d9086152698788f61f68f95a1ba3c418c28c8b2e44645191219428c9507112a48c1c4b916c22c254448c62b84a87d11228c6f0dd18a112328951ec30c4583897628c4487b34425c618a917a21425c548f6569de0f65088e079916388650fa2842846d98620a3d839c711d23d46e9012ec2243e8c528c28c6192a2461941148912a10f22e6290d0db254c70f320a8a8114d11b62bc738f51f45087a871206224738950a9284e10509a630cad06d88a2b47b09104b9a23e8488db2244a8a10891164146e9c22b43446d8f604a7aa3e8984685b08d1943747b0711122b43e88b25c3150308d12e28c618de0fa2e41f5230f62250f0ff0ca3543988b1722b49199209540c8784a856739de1121123a88d12e16c254468bb1bc458338d51163e85086492a222448ad1fc1423386312e224459030c91a431c448a31fc570891de15c2d88d0751de3387d116868508890c51943e8ad1ec1f4388991ba25c3d8911162b4244869127b83f83f9ea40c5086f0491ec810810fe48c5688911628cff3ec53)))))))))
(br 69
(br 95
(br 138
(k 8 22 0x1032749d23e1ac3f95a3dc44c8d0db2443244c9052543e481962103414ab19e1961dc398c30971347b8659120ba4a84b8d68b88b9c211a2546489d0c61cc618e11621ace70f52061f28f8e72325188186b1b61124e8951d612a8d8b50c31d640cad06f93a28c62a261f61e48192e1de2148f8f12641f642962099254678771123947b8fb0d665a3a1322264a8ab0cf1ee8187309d30c2650509945c474a33b440c4346522637444c8907739c12e5e8d725444cf50d620a61a1610225418c9d1222d42981789115a3a49912e242818408d52c425c734441f43b91312e224359fe11a1724a82f5132063a4658892744b84e895216444b10ad1861d49934c06e4e81916217a0dca312e0b51d45886893225c410232b42b41846707e10c318888a2075274531c24385e81b8ea3e81f83686732c3e8bd051444274611111948199a0ea398608730c23dc5a88c9461d2298868ca4887f8b139523)
(br 136
(k 7 20 0x19e7d86a8d61f6629070fb19448c7f8770d644d0d10d1f46e8208b92168f8b10fb0c64487b91f12e20a548db1628c84c9d21467a8474a33bc23444ca94043ec549ce11a2042c84e8ca1f428c952422d44344a8591ca588ff1131ce548438810b24b85615213a2a42b1323ec589da1d635c8989d1133b42e48ca0e1e225c918812362245c9f63a4778f506b3141543789d20622501075132858818732c4ad)
(br 144
(k 8 25 0x548e11622344888e92e2642188e8f521e4e83ec6d8c6274bd0cb1b21dc7a99e13a6a84e8619528284089d21a354828a613a152568911ea3988291d1aa2c447432a1a69858a2619a2d4488fb15a2644b8f716232cf90b1152274e709715a21a4284b9f61ee3ac9904e8ea738549a615a3ec5a89d1ba0465486c8dd1be6997a13a2b44a88905333c5884f32d230a90ad265030d52462747a91306b1b640854a0615a7d87b8ad1cc10a309031ea13d1b45c2d4434a91ea3f4ff08518a224348e717a1dc19e3dc62a3a45c728ad3642b49d20220a8f8f51aa5583c9030562061dcad12a2d47d8264df1d236c7f87516a8f85591d1fa434690ab162274e742c2b4558a90b10ea1bc5593a264ed)
(br 140
(k 8 20 0x6889d4146a828c5133c414090ad0846d82e4a91463582886b1122d4489fe2268b8488a913a2ac4aa1620a2a45589d1223fc8108125c1563fc66a0a4c83ecf13946a8f113238854a02152264d10629ca3bc810fd1462b4d9071132558548ab36c1bc41cd915a7583588139c204359ea1522642b4810471c4cb1228e85482107219e4c86d04c92a3547f8a21f4ed12320235c4889509d2d47283b871112558728e71ea5689710132cf90d51ba23e6289516a1ee42874a1a10a768e72c41dc4a83b8568b2438358b10dc114568e20d619e394590642b44b12209518a3551d1fa4485489d15647c5e8fb1f4c9)
(k 9 26 0x1f217a2b501162729130e71d23948f90b20e6e87883f8890ba1d4ab13a3244b88d1621566a9fa1467a828c9522646c8f873186364818530cb10a40c6c8530b2918e70451f63b8229171c42a46b11f1ba3e83a9011fa56a0a1aa1aa324ab1de1ea8b8b513a25c56862a2613a48c8d04a87d324308228e23a4548d94142b43251f1ac1fe2ad052642ac3f88793a2544b88f93213a5686b0ab15a6c8cb3e42b4899c20d658a1222628c828828f925c2a4899c217a114859321522651f0ab236244d51628681ed171ea3e47e9130b14347382263b8ff1ee1f51721a5588590543ced1121a43b86511a274298f52e41d9010ab2441141141d8d50da3b42995642c6989d0f23884148523e3d46992a236274b50d70fa10b47c950761723b8f521a224389460a66e85583f9463140564393a3fc2548944c28c6d88d16a2163aca90a33ec868d61ba4342aced13a42c214fb06fa1a629070df10b3c470a3e4c88391b11f2f4728d91be3547e88525c1f6224a91da0ac4e9961f636441c6b12e40c7c8368970c92251f06a8ab3647f07a90120e6c93a1aa1aa3591f2366284c8953b4ad0ab0e214644c9512e0e65484a95a1f42a4ff0c5172359de06540c7c84a8fe2741b23a9a20ea1fc4e8fa1722a44c8d60c31fe8f8fb0f22d4890e51a23884e95a1563ec6c8951d636c7298a11a112254a906f2ac18c2995a8083786502e1ecef06b1320d6328670a66e82a4871ce18c4e8229562450d09908928c8689d12e0a656a2615a0924387793a1c47f9969186c86c9a63ec3dc8523610a898dd0d942c758868d140c2744a9961b2384ad2c51d)))))
(br 101
(br 138
(k 8 21 0x3987b86f30c3188f95a8d90115e394db0973cc12e798569ee698d70b1132778034ad06b19e5286f15e7587e8a51a61de4b90d1192750309d20a1fc378ef1c22c47989739c1e4818b110d2544ca1e12e7d83ac6d8ed1ae5690d1f22742ec6891f294708f71e62bd1308920a2bc4c9fe1122644684695e12a5888793a3951d0898b12945a87592e3cc22e5291216a35c46913274214991f6908588e121244c44c8488719a1fc991fe19a21ceb09930c334b50792bc13a358471de47cad0570aa11c970738ea3945d8b1295230b51ce324879091c22bc8183791f45c798cf0953f4294569ca1194846390d16a43c7e97615e2b4f70953ec91)
(br 142
(k 8 19 0x484c91022d40aca90713e4788159221fe7d84a8f91525784a9621f63fc9909718a3d48908913a2a46989923242425c852b42b44890d1622a44c8ff3442444e89715a15a788569120567f9b216a324588af12105634c971fe264dd0ad122274348569020d25487509715a4c84e8ad1327882b4911523786b8269b23446d91a5c84689d20e2c4578329221ba2447d0dd1324488387511a21c4c92a05b48c449132b41124286525d1b09d09d2e4488b115e2464a83b8952424c85a897224c7)
(br 144
(k 8 21 0x33c528d518614a318e910e15e798569b61f2738990f312e2543c9c2434264e50d51f27e84088d16219e6a8528ad13a5e8548a5162738588529f27989910705e7083ec8715e77a4612e2644a89d1fa2b46a9920b20ad4246b0ee0d66186c89d1f42f4950951fc424318e717a48c2f48d206628648c314a448569ee0ee678868e90c615cb50973ec2d4a90ad1124ca221d63dc234c91a64241e8470de14a264e521e14a7a84c9f611a364708991123248c90125c154b545c2944b8a90612542a4470a915a2983584695a2c8548ee15225c710ad2650503c8eb16a529050b5254254af22612e13c6793a15a4c85a86f12e8b9da0a52346987916a3b48290d15e3ecff)
(k 9 25 0x1923744ca0a434488ff11215a3dc8f905226264529f227412e7898a2a4324b108f8b13e4b910f12343447d051fe41c899c20ad11a2a4f945c44c25d0515a434d90d90ad1727c8e119215a789ca17a0fa829171ce1527c9d20954148b8f91ce768358548fa12e568990ee224738ff13a8087490f20a35c7d86309721e8188b9051ce1fc7b8951c23e51317a43425d011e63fc699ea0e22b4448411da15a788449c2112808f51ee848254b91122f44690113a39c7f891212294fd0af0bd2a44384aa2e2646e8970bb0a25283f91f15e4487693a0bd2b45490d39c132568950ad2950502b12a3eccf0f911233c6d86491713233c349da4887c8790992b473962152414488971327982746b0ee7f8548a523e1fc4a8c92023bc7f89d11f19e4c88295a2444242796291a3202b16a2a48291906d152588db15e21e4c9011dc2ec8788c93a13c0ac530fe2bc67a461721764e8970c2204274a9192264578d60560561dc9d1fe2bc274c70358a91022e48985631ca50f72641102b1922a47889917248c39cc71ba4a8549191722ec4a88c9da2c425d011e42464e89938448c1ac3b95e254fb06c8ed0345d8c91ee44c7285c89114a8c88793a0d61dd0100d20a3b4d71ea42448c48d190f944c368a51ae3d51b0f52c46995a13a192274ad0812d42b48d12214a5788392a2025483c8ad1ba254549623ec868fa15a12a3f8568de3f47f8178a52bc890829172947888b92e48c3cc9d1f615a4c90906f0f2589de08d274194a520e2a42a47d09713a298b10069ee3c48d95a14a3748947d11))))
(br 53
(br 107
(k 7 17 0x4e8771134744448922a43444486a320ee5a85292a34427434ca523444caf20e3ec2e4868dd0714643bccf1da31418d1f1d222e434778ed1ca7588a9f65187c8491da3ac838778e61ba4088e93a222788d512123a7f95205e0e634c8e91a2bc2ec951be274ad08d11b2b4868af19e3fd0b)
(k 9 22 0x1522d4588f920a3fc8e89711a2641e443d1d22213a2a44b8a5052a3288a3e232324578653b51d19e3b48088e9de29442cf91b63ac770970d321e25c850ea2951308fa3a132889fe729528e88995e1527785499a3f4468b108d90a1d49d0e52942350d1130aa294728ef0ca4ba460d92145288f9ca3541dcef05325d172e41c44ba0e0ef232324b9111232294549ba1a225c51a3a22629451a0a12e868918a51fa2343bc971468f87789d14a8085889714a45c6489d3a4295071f4232549171620ea688b512e2342f4728af2643e8e73ec33419a4b8d321a43cb916a39c7488694a3543a48fa0e12e4445e8af13a8a8588af21615e4b89d13222210a8694a12e2a51d37425c579153ec8908e8f110a45c7d972294408b50b51ba1c23749d19a41c7d8d12241b65291723a3bc829071f62d5210a5234344b10a52bc1c4973d423e6e8829a637c414d10f51ba8983b8899ea394eb1233dc47c899191fa354db0549ba1a23a9191d61ba34c738eb1b6878389ca8387a86386f8ae8f87a89241c4e90d1aa8086e91117a3d4fb0d32262267590f19e3dc6d82386923e2f4fb2e44045787720e3545c8329091ce9091121a1aa19a7890d15e29467a3222642c789ea7792a1ee09e3d4db17a3f48e86d81e1ee37883a161fc4748383b97a3d4eb042a263d4379a607f2941fd1339c0b2758bb1ce3845c8899b65787b8d31ce44c858af0f115e6da3e0a23548f8858db1d24b8e50861727c8758ee6f87c89724641c154eb0fa21c25caf3ecad0f313a25c3ccef15e31c5e8618529e639cbb0f328c44c798c31466f84a87793225cf719e3541dc21a6ca261a445d070b11aa578569ce20e708579da22a7983b8e715e8284b89d4743a4568af48c1dc839de1123ccbd3ac2425290f12e2d44e84644f1be569b612e264518af3ecc5))
(br 59
(br 110
(k 7 18 0x1f4448a528c869da3e4798db1aa5782123a2d41441d5132ac1da52a22156468519c21123842990b1a2084888389f24a8868f92741e4a903e88528c748a9112234fb0a30592e47a8d50e621e1e4a521a2344549d0ed2a48e96215e2e45589d0ed2a4c9)
(br 92
(k 8 17 0xd30fd444768889ea4043547e8588f23947aa3209d325210790a2226919110a313a2645699223248c3c8b68a87791323e0f41a5190f28e8758f31f21aa748ef1193f4768f51943fc4ea1a0d342c778649e646c758699ae48c6f07912314432a0e21221a3346a9d622630c589fa1522c4529e61627f86a91534c2268c9ea4682b90b1f23843082b98a4044047f23e0ae42c8f8610fe8a8278db33c16ced2ac7292a2b44e88f94a10e868529ea15a76874a0e14a298519fa08a2745699a132186569a212a232528af0a528c8d8d311527421cab44c184448f211a2acc50492a4f1)
(k 9 21 0x858cf2464c8b50b51464888d1523547f8879071fe3b46791f1de5583491922a21e4c8ff07f3e4a5134a5404648ef0e21461d8cd1192c4908808ab21e46464a3a132828778791e2234531ce16a404589f6628454a520a1173bc9191f242464c50af1328090d1011f4354710a31562a452a2614a7f9d20873cc818a315e30c7da221aa2942142aca51e61d46a9a22d44550709d0f1294fd0b54741c48e98a3ec890b108b912528c516a274f50ed1131fc164839762c46284d0d11c47a9010809d636c570c91b639c618739568f836ca51013ac4444c92141c6fa16226264fb05b1921bc8b8e71f6778759232a4ad056a0243c12c439f642c73861a2634c758424eb19e36c739011a63ec89a0e1f23c42d489192464619ea1321947c8548413c4248769a61562b8e118623e3d47091331c3ece70db1ce3ecd53443ac40c8713a3d4898918a331c2646d9212ac2acaf1ce30cef09918a3ec299091ea30c899014349509515e1ea488ad0e526440c688ca1e24488e8e63e43c4a911d27445c224bd0531d41d4d11de0827c88d8b62a4729562022548d83a93a2b454a421132ac788ef12228c4c90146434c1e4ab2062445182091f275150a91567f84688f93a254888899528685789515a4848590d1fe2ac549f613a2ac444a92420ec2ac7133cd7)))
(br 41
(k 9 21 0x8190f1aa4347f8ed17245410d114714742242ac8a8791123d47124218a8ea2e112858434a5202888759111ce3d48591f0e2568739be2e9a21326e8bd1b61567091221a2ac808f545c7691d0891a24747a86897a1a2748b11da3888e8bd1ea45c9182c95e42cb904b97a2c4528628dd21a36c7695e3e88a8d921623a8f8f51151b23b470a122bcad03ea3a42c32489115156569ae14a2bc468b90b925c628a914612e56a220fe12240d1f22213c444e70d21b63b47387e4aa261ba2646784c8950e147cd10af1ea4441d43e46511c8697212a2bc6c8f523e8b8869110d11ba3d4e10753548908a9121c4e906510b156394b935c48c244951e62467c8b11174444544b9121627686e8e715625c3da3a6282d8e91ae2e46e9131111a47d41c11a1f4838f516242cb91a21021d42187b12e5685492307b102568548fa15a268ca0fa6e8578a906925c6e8579324481e50309a0fc2791315a1fc2d8328ab47c6e88687f0d27383a9ea23e5e92a7d839c8a95a22a8e88ea160f27c8578ad1ea4346504395a748919aa2424741c5230f12b4d10918e27f8389ba09d15a39d1d162354768c90518ad3641f8691ce2bd233142b448c594442b44b8568b24342d8ab1ae8b85587592e3ec6e8af1f416c3d48a8ca44c6483285b21c21c48caf2ac0ae8a8f2434953bc0ae134234750c2274ad09941c8890d1111f47d8688768ab1ea4447d95a274809031b26b8234ab1222741b4ad3142645289d37505)
(br 35
(k 9 20 0x10e12a328ed15e3ac3b42b8891a6334ad2260ca748448a937419c47c7506989a568ed12111f15a3a8891943b4592e42b4b1123162628558ad2062c42c4a31f4152449170ea2c4ff1010d311a8e8449f61123b4d11231aa474769ba4448b9050b91ba444818fa0af474559ea0fa1111f5131f62c4c504d0c11146385b15e38847c6f00d4447a8d921e3f44748783e2067388c89e0ea578758c321234ca92b40bc3851f20a3740bc37a2223a7382689e1721f8f50b11325792a8383147113a2268b86e9b218a3b46c95a18a2b5110808c223e46cbb1f645c8988998a40c13c9d2541a22b4818d9414769211642945d8629462a43249d15e3e8408519fa2644a8a51aa2262743249513228d1d11d3748935c0cc6186e962354464d93cc5713a329070f65c8618b11f62684ea0a1a26b8618b91ae2c8345231f62c4c50d542c2e5171ce1f62146c8791e2152394971ce5685c86482b2ac888289aa2c40445693a1f644cf10328ad414e1254254818f318a2b4f50ab10a2b41e49509d2c43fca90952651d09d23a28c908f518e2b42b48e9ce1ea2b4851c4ef)
(k 9 22 0x4748b89714a5c8208209ba1e4648ab1aa0d4689070ed21a10c2b8cf194950ab22e164194a31e63ec6e8e11343b48c865085474474b11031b26a88e98a1f6828fa09a3843e82312a16430c3287d47c4295a2062e44a8559ba0c25686887e3e448c69105214710f50fa4743348e83ea0a1326283f9f2328194790d4414888f51ce2088887d1641e4890e223a414ad0fb0e28a81f4651ce42c47c3e95a21a3888944c1ea8b8778398e244c5c8ed2b43144390515a8e856a2223a3b43288983613a188e12221d65690d0693d4951212323fc8591715a2c87f85299a4440dc950d523a19ca304f36c8908c8d0ca30c799171fe1468e8d10b23ec2047d1c214a0f25a9120614446c91f11256857899156628329170e2255150710c3254578a31c217a5687d3541c4448e10892b42947d03116415c95071455130648469324a8d918a3ec3e8811c2146888558e11b21f451a3a164444768bd2b5050ff22a0fa3c90d1723ec7084c98a16418cad3e42f35c2465c91111124644c8195a0ca6e8818b913444c6a91d45c28c2c4b916a34489842956206568fa15621e2b46e92e3d44891204610c8885c90740c1fc8787d44c2ad1f0bd2063d4d310728c951171ce3143eca323a1f63e90b2361d63ec858f922e46cad0991cc3e4738d523a2ec858e20851ce568950fa6183ec7d3cc4743787d0a281839c650871c445cad44cd704b8ab1f648c7d0a54142681d4b944435430c7d3148490b0ab18a8b8e71170fa1146a9051a23884c88aa0a3841bd2109745c1f464a12464ad0a313a2b51d3bc3b)))))))
(br 61
(br 118
(br 137
(k 7 16 0x22511112222508af2f412e50a1a5584512e2fc868ad3bc28456885112192469a215e234488ee1112b45095211a7c8db0af1562c47c8970e92b5150438af2f4284a91b63e442a3215a0e22849714a12e7c82b43b9524383a8a1344708609122ac2ac508a92451d07f1a619c4e8739522146692a0a12445588d15e14a548298fe11a358970ca11a3883d4328d72848093a22a13a528911562bc890ab14a47c1fc5513a2448792a2c521)
(k 9 22 0x871211ba3183286591217e2f80b0db0ec730658d71cd0b0568e6118398cb0be1dc359761965584688714a2ac508971227d82fc6b2164840d4448473ec1d8758e62ac474cb0fb0c63b8d712a2ec430a90ab1222a47f91218a2ac8d11521c2b49709d254318a63d4828849050a120e47c43a2235c22456a2a142142549114642744b9ca3fc25c508a914a2251d0ad12e0da50a1a10e7c82691d254284469111f23fc8e8ad1521fc1ac9d12e05a4485092a0b61de304a11ba25c6307d8ea80a42618828828ee20a5e84a95617a678e11fe1564483aa3a1562344b8bf45c3a4628b912a1dc224bf20e47c6b8c309511a758d609a1c44686b3eca31010e237425c1d8892fc17e3492a0be2980eca111217e4a8530e26b89095a14210a2844687713a19a4aa162024484888719a47cf70f721a7588b8a51427f9960a92fc294890eb35c38845d0b1fe254cb1ac35c4a8a106911a3b8ad46c234518f91521525283dca11964883b8bf21c454529127d9a620a27425c518c7152849422745e90512a3847f8fb3d447c848db12a7c87aa0223e2a50d084a2e28c4a9ca1528884a88f9427e84a8a146c146438974542244e88712a8c8528a11122544b8a347425c508851965887583985520a468618ad2743aca30ff18a3ac891ae142474468f52552138c2a421ca10e3274658c51620d1244a30509562445190a242568328590ad1f6388a120e0e67192e1a6414508f10a632c2ac870cb20a1dceb12138c9511f1a63bc5590711d38c7d8a122503))
(br 125
(k 8 20 0x102409ee0fe629421ee5a8429561d65691b0c5294284a922a146808428fa23e42c42c7f0d62b47b8a9156438428c533c33c5083890b3141c5150c51f4568578a13dc2bc508a923223a568fe4882bccf035a2a3f83fa02115484444af1464042a4ad1d4284528a33148d02d4cb1ac194ad0e90d61c82b4528d54048587f2e42983a8e221633ca10711722fd150808ad40c528488490f2404748634747f88b986212888f92166282c8ad48c9710f14214a0fe1945295215e62a3a0fe4751507f103485010af35c28466a322ac474c90a917a19e578a10fe3e4558c92342144245495e334ad0e911f3848e8c92441568e8d3206284d52241dc468af0a3284298630a915e4484048514228c42caf2945685f8ad0fa48848a065882848523a2d48091522e48c8d8a91622024481e4871465289091d2344845495a11a224528a32ac222628e50ea4548092325ce3)
(br 101
(br 144
(k 8 19 0xab1bc3188720a2847284b87f942244529a210a284308eb13a568298b910e2947592a12a294f50a14341a2338f51f241c8087f95e3944e8839ee2468287aa063e83385509631c8184490a0aa31c8a8793f40f47719a5a83ac6f21a42c838f71fe1c65a8ef0c640cc50d50fa404858ff1de1bcd70c9087354558488ab15a5e89186d0b231c8e92e41444482885226474a11f22462246294a8484e846905284414971122546484e8ad0eb254870ef0c67384b90540c21cf90950af21c771fe618a91a2338d32122bc2ed1f0bb42c2545d99e15e568e50a912e234e302c92e254f70a512a6b87c88911a6c87a8ad1ae36c0b93a12a2a44b89116a3dc4ea2a11a275010e912a35c5089d43d17)
(k 9 25 0x4044685085095612e8088712a828a516221607d25c4aa0a38c414db20239c7f9aa1e26e8878c31e2708294b523e728578ad1562744a8a51fe41c859ea1c23a51706f0a112a25cd108a1846b8828fa246618b51051a28b9013f4274324708552263d44287525c2ac809aa3fc3fc6a8e12442bc5590e12e2447094a15e25d050e1225090899c203e918ff2161228b8284c91ae2b48097a2142d456a0a1026a84e96215a2848712a868648a91ae2345690121a2c44a9f212e1f49744c778ad0974342462b47b90f25cd120e1a241c5290e20e3bc858e313a4686892a14a1f48910320e628628f71b241cc309122648c738fd1fe284758e921e41cb50a915a808849ae1122444388d15a4045f90506b15a4b8950672f4434469fa8b83390515a3c47283e8a91422946b9fa2126290d1862d46da3e0e612e918911867a8638fd1b65884a88d375110ab0fe244568a50c313a1a23c8ad21c244549b21723843c8a92141ac4292e2462d4389051521e4950ab0ab2444ba1213a2bc1d4ab0bd156528ad1aa448439f220a45cb14541c21c212e648bf21c549861a414c8103892e6a8a52163fc3844b8a114a848618a923421cf906f2f412e41d0933c25d050370a625c4a81711a1ac5d86f1123142584545c444244ab19e3fc2b5171423248296a24625d010c316a58a3218625c5483121610c708619ca12e8c8508a911425c5483618614861824a2e298568a915419c818bb0672a4809a2142378548859b631c788eb0913948985691720e404529a21228195e0ce2a4578249a2918548e50eb1ca2148095e112488fa10a1425d89712212e7b8308fe404d305699215a8c9172022a4b508c8be31c8a84494a2d4568a920235d0904a8ce284578a92c51d))
(br 142
(br 88
(k 6 13 0x23e30c2448508710a758af1212b43ac579111d2528758af25c2550b3744b86f16a41c888f919e484db1131865081e49715a1de294870eb2841f45a8e51864a8c60eb2544889740c444508b515a294e3)
(br 113
(k 6 18 0xb61dc888df1ca2047e88d2949089506925c5a85aa0617a1a43f8810ee224a307f12a7a85195607a1e42047f0751b4728b50790d2134970d10fa5184b88d184434d32842ac1de4b942254e7)
(k 9 20 0x1041c44a85e11f35c890a31341c4508eb09536c2847b9a6156568758db224224509865f818cbf11217e8085fa0e4543447782e1845a8ca1761462ac698eb2fc678fa0c61466291520231c3a8809761a237cef0688df1a48911c2ac838ef21645c818db089146254488d222e234509860c3254424a13242ac549c22f82181283910d3148f97613428d0b0c210e28c318ab224224e10e91d421ccf0954047711518a4044845707218a28c8089a0ce28c89216082224389070e117c618fe0583b850a1611225d010651121ca3b92a08a1bc308822023e88589a0d74051502fd0d2323d49509a4543a88e14a2842fc9511a2f8f706914248c5683492a25c439de1b60fe6197247c1fc43a0e118918ab1ae1a65086794617228d070e211148c8910b1a628c770cf0a536c7b8a3216146838e61462850303b8a134c399231468f8319031a641c468a50e614a518be2463ac518df3bc21c47ca311a4042549722a6187623e41c268838bf1d441d010bf12e7b84b88f92a2b4508fe1d2404610ab17e2b4468db3142845f8559222d4578809522b42ac828db0d321ca517c2545485791a25cef07f35c53048c872946b852a3e1525a8449021122b4af0d72ac7788f8bf1ae204a320e21a17e80891a0e2025d85da3e4b87b8ab1ce33c858758f720e5184498650821ca90d3294618cf0e72b439c779561ae858a110b1422246291f28c8d1ac0bcbb21e354819011b62bc25ca91226886b8579b6298688892ac14c1dc80976454358cf34c284558e11aa35c404d315e3446f0ad3ac12e17e7e9b635c818ab14612a184eb0bb0fe344808ad34c2444689511237a2e22e2244a8613dc2245c88508f9464888712e6f835c6f8e91aa5d8e109733c284f709715e6888b9563e8488438d72ec39c750953dc5687b90728421451a3e1c245c0f86f1fc14c9730d13)))
(br 144
(br 88
(k 7 16 0x5d8ef20635c728e32463e4519fa50a223fc7b91307f8d25d84ba161d6818a337c4446f0b90de828888838a62fc628a30aa5a8759072021d6919050a13747c87c9b23e8808428a10e43947e86a12e7f850a2214212a8888e13a12e319f26186787d2226d8ad)
(k 9 24 0x8587386f97e48c8986f0fa2d4678d71ac42d0701207742c810b90ca3f50915a37c7b8fd1d448c854347e80502e46c8f9013145a8898ef33448c7890916a3148391f25417a1d5233743444281b1561941a28698a18a284fd0a92023aa1619a28c468ad1562d41223b98a7f8254771de7282846b06b48c3944e8ee21a3949539cc91031b2404448488ff1562143289510e648b50a112a0b4558751fe7384e9ea1fe618859023484a8391c61a4809150ee10a25cff13a1222264e8a311a25c4349509713a5ea4616a3fc6b1232042547184889514c3884a8a11a41a4770a11521848483b91a35851902859aa1462b41ac971120d71ac9d09712247c631de13a1a48736c2a45089112e1422d4810770d24e83f4808e91ba3d4691020963b8254d50d27184b89113a1097a1020d63f46e8810a66a91a8b83583b8952ec212619231466285d8a60c61dd130d51a43fc8b8fe1fe3a85791227448c254e710245cbd294164718770a60a62f84388d13a32817c3917e084838e31c43247d15a11708c9506f05f0ee5a8450c218a5c8c907737c17c7d2042544b84694612e3e8af10e146528309092742ac5196a10d0ee9198635a0a0d31d25c86192a3743fc5fa1a1421a6918b92360ea349ea2463dc6791f1b246cef0d323e8590309d15e2a44b8dd1ae6d835d0d3ac176508d10ee2245f8859ae13a4a8b50bb12a3248f88730c274db44c838448950952b44386291a25c7390738d110d314617a28c4291210e6285190221244c3f4a90dd2d47a92a16a2064a92e23e25c5291a18a294468892ac1c44487d1ae1122f8628d71dc20a2f8bd16a3f49527436c5d8cd13a2a44a8b52b4f9))
(br 140
(k 9 21 0x4a9462244889715e0a64e840d05284274e115a2a4226709052942541c50b11248cd50548be1c44145e94231456848cd520a4a86e848708813844e8a948c31c9712310e4a87391a1c2728db0632940ea918519c26a84e8ad19a25c4a8a520e375111fe14a2744b8a10ee2b5050953e4c30bd20a828d26a8858be30c7392a3146b87388d0e65084a9b6142588e11f212e285110713fc3144e8591762446b8dd0d928c36cbf09d2348a86a88d2c5230a31423b9be12a216444a10b92ac284e10a11c42344a8ee0ee6e8890ef2fc234d71092b47c84aa0a37848c55911324678db0a31c63243dd2319e2068897a3fc28cd710913a6a88494a1427084e84e9468284b9f20da3dc4e8e51ce3fc888f941c28cb10588711ba868319021642747b8e72542c4a91011aa294879ca20a708529f2618918b11ce3e482871a0643c888869fe1227084e90344c1ca519ae31cdf1f41b6409031fe434548951ca2c4384bd0771421ac4a8ad41431c5f87915a2026b8dd20e888358e33e4b504d23e1763a8508a312e6c8468971466787e8e11ba4485586c91f28c5485d92e6a81d4448d72eca50390ea25c4088911a2950b05f0e144c2acbf0d67b83f8951420fe52889096718568888d61ea6b8e32741fc2e4e11ba2544687090209640c5d86d172374164951026a86d84b444c508d13a244274970c12ac8f83794a28456a0a13a2941f44a92e7c85c88d1122a47a8dd13a2164b8a515a8083c87e9462bc858f91ee3bc719012c517)
(br 138
(k 8 22 0x3c414410a2e2f8ad0ee1c4248b922e2a4234428971ae28a161fa4485189d22e808578ab152274449aa22e25cc312312e2b44a9ce11a2144b9fe2022466a8ab1fe45c8109d0ef2ac4b8568ab2fc54819cab38c254d720e8882744687d1a228c45c6887d254b90468d12ac568af3a414c2e44a8be38c388470e91ac7908d3641e4b505693a17e4b84695628c0e2358512550941420a0e4b90794045a8629122441241c8e720a68880871912888448b93c44443e8ff216254a9029a0a2f42385f19a44c2a4448d6848335112263ac548db1ce3d42ac773a4a50ff13a4448b8a90a913a2ac3a9122022945d8a90ea215230899124883e860a2e0be9186b28c45c9192e7082951b0872a42949510a1524685d92e2464e8529ae14639d1f0d12b42ecb53e412e2d45f90a13a7087720240c7481d95e12225cd90c3444b1)
(br 136
(k 7 21 0xa914a2244e8364d72366290b1ee33c7f8e71ac3d4d32ac2546b9761ae7585491f11a274808be2460e6559090c67786b8bf23e156778ee2022ad030e9202434c30bf152274db2463bc9708e15a3e8a11562942b49d08d17c3d45c9221a22ac7591211236c770d32fc3bc950ad30c6ba260be44cb120e15648c3e8bd102224808ad097294468a916218a4a9071b67185084394a234dd)
(br 134
(k 8 21 0x4888b94625c4e8849420ea548488d5364354890e722e364448a923445c45cd53a41a425c25cf1364448a91d28586aa0214625cdb05fa120cc5a9012063a4254d548c2bc548a10972ac7484a9462464389d10b224275010ab244c90ef3250b10b3a42987d16a30c324e71521d2918db1b217a809170a3354810809462ac3549112e204469173fc1c43b86492a1ba3e8590af3a4234d115a06d3647491f2850503f93a1422b43592e1f4284890ad21c17c913842742041c49d2025184a91a48c254a90b52461343b8bd23e448ad3e41b642c8294648c48c9712a2743a44a98e0be7c8549c217e254709222b4b1)
(br 132
(k 8 18 0x255131ca1d23b95a3145a8e512a8f82d43aa266e84e9ae0be2fc3b8d73d42542f8bf0ee35c6909d40428c4889712a225070ab06b246518e708d3fc5483892e1fe44836c71a3e2fc898dd2460443c92a2261dc1ac4aa3e1c4448bf1ae859aa0a228c359030f51a48d9de0f5284214ad10b3f428cc510315a7f8b50ab3543d47392a0f528c238c30e62d481a361032e4638dd20244c5ea46216729922160a945c728c71ce6a8ef29444c388438be12e3587711b1f42fcad1127084e81dc8512a274a311f2343143089d29440c8915a7c83949111a0fa234a30fe0772ac8712e18a3d48f92a14a3a83b8729421f444c3f92a0ae5c8ad2743444b89d36505)
(k 9 27 0x1721727a8bf1c6172838e911f1ea2fc4d0d51ea2f88b92a1e23844e8750ba254274e509d3a4368cd15a7783d4d516a1dc6d8a912a1d43e8cd1c28987086b0ee35c5f8e320e4086491a1e2384a51620d61723b8c512a284568bf1c622e7a8298f540c42c7a9d22267b87a8f738442c839ca5e86a8f520e394878d91d22c4649ba14a2141ac1f5170a51dc5f87128c4087491a172548ad0e52744a8819127c87783b85f40c918891ea5c8950c51be35cc942c2986f9ce2363787d16a30c224cf1b61427f8748c91d437ca510b2341e25ea2e2460d22a4f1112364728629071ea2a46e8d145c3c4c110b2e445cdb0950ab43c819ce1ce3648110318e314408c11a2394ff11f2262fc838ef246649aa11342c28d1720e3dc224508d13fc818749763ac3fce31b646c6696220e35c268470971ac2983a9a21642e5170ca1aa448508ee2fc21c488fa7085185190e2344e8893e4fd1230d507f2f4448394f92143e48116210a7087c93a5185189d3d44b8548d12163fc8b8f91aa46a020771ee38c8f8ad30c508950af15a0811843a8f718a3849120218a4a870962234529a21a21dc7386f0e22545691f11a7c817e4b9a22844388d14c40448ce90e9344588c91233e42fce11f4142244d142c48c6c8cf21644c8f90106c9423886b0e11f46286292a1463b8468a53e48d9be0f22547a8bf11f12a7c8e90b215e358588e92840d4629b210a47c1a8c510b2bc4a84a93a3d4b907495e3e8258ee374214ad0b120e3c46c8dd1f240c7aa3615a2944ea028b836d070770b22843e9ae1ee298628d60ee898ad0e51f25f8568b10ee3e4952d505)))))))))))
(br 59
(br 144
(br 101
(k 7 16 0x2324890121a57876956424588b50d316a0e6468f321c10b2ad0911a3b45a8e72742143a48d13a1e6529521522945585591a688649190893a42bc44c3514a7986d0c92147c84308533c3b45a9624a8628ab0d3234fb0910de2d48b887156254e30eb15e2a41f90522e2345287189521cc3)
(k 9 23 0x24644c2b4911420d60fe2544489118c1ac231527584391304c18e3f895152274488d114c21c6d8913cc4aa1a448b544c8b86ba321d250850863404255071f6184f11ca3f4769011f60c6254808a608cad1090a144c7d9173cc3cc548fb20244c468a1344304338e511a274f50918c641c098711f647c46c43314234899de5d8294578529522d4778852ec2c45b0632450307994a182508b511a142578ad13a21a2e4648a12262b4689521233acc506294245c6b8a90c53bc2847d0a53d43c4768fd1de3a48095a142688e72ec22448a06398568af1e62745485789d1e6398798a611f2ed031f636d0b0890d7274294ad08928415a528c11124647c90a0e22145692a17a474708f91da21c548fb0871125287f1fe7485089535404c548d905a8e21f4758d1052398b92163bc8d2ac1848a8fb1a21ca3787993a0de184224d11f68e8689aa1f67a8829190e11ae8e8608fb4541d4e51ea3447d0890d72744084f18e1fcfd0691fe17c8e8fb0de7688b8670fe3645f8ed3ac2243c86713a254b51be5187d9130a12ac2245c88d274274870b913a488559a22fc5a8508b913a5884888910e28421c448a145c7d8b5113344a30868a11d62f81e8392e47d82ca262340fcbf2a411b285011090fa114b90d544c688f50f1071354639d21e246c3447107a8392a6982d44484499a214214ed23a0e236946112172489621222247a90d2942245291a1f6314af05f8c62d46488d20a11a3ac871c25683e8529022244691b28421d070809924648988e8e51e4508759072342946a9da11a2bd0d16a21a738f5254c30eb11215e4a8448fe2d42d43bc8110a254214ed28c224508812ac45c18c891ce46c4a93a1d2464588589be1620ec4a8713142c4f522a0d22c4ed0af434838519a215e548b5244e3))
(br 142
(br 132
(k 7 15 0x639520e23c45c8951ba3bca117a4c89509538c8788d0e631c548ff2bc21c669234342244c8e321a46c7f8911525884a86b11238cb50951d20b63a88f9ba414429460e62ec2ecef12a1c65c90d0b11522d4cb0b91963584451f28c9d)
(br 125
(k 7 15 0x2bc5491115a1f41ac890fe2148c8429112023e49506b0a60a61ad112340f22249508a9124048d0a90c9454339325582bc6b11511241cab1923a4a10dd0853146887894220a3e87f1021327a88995618a8d8ff0a51e21a4e928c236468d311221c5685295e15e46c42932658568a90a92ac224a51422650d)
(k 9 22 0x1ba28c4e8910dd2246489919a0f2324304508df216518d1122728689fa1ca374a90a91a22344a89d1222e5051131a2226648489327683d49915221c468468873443d4910829ea408488b92743d4ad36412a284a30a32043f84c90a2a4438518f510221c6689515a3149d09d47c2fc893842a4528e50fa1fc224a30ed25428c529a20823448d07f112508910718ce4c9d21923a44c8a91721527084e899364688914342944683a4a511414cab09d1842a4528de0de4a84a9a21d22a4378810f2184619421a22248b9461d21148d8fd19232c148d11a42048b9221463ac318334491ea55874996156138d311716c548c32642bc568e314a2443ac9d085932519be11a284728a510a2645188992a244569da1ea5a9e2152184b10850a515632c548fe1563a46d8b11fa448d103d152438328ab0ab1e4828b5162454990410e2224748f11ba1d26888528c2ec2d90d19646c9507d23e489f214a10e19e4c95e45c254b509940c264b107191b1fc7790d2844483f8af2341f45088511a5683c84c88d46c7590308912a3b4668c2558162409427ea0215e15e6188d14a10e718bb0af16a0b132c7f1c643c9509914a4284c8af0e62948902eced3a46f86698a1ca7a8b92746d84c84aa461da264ad3ac21c274af34c1f44489d1321bc454952ac2e46891b1762ac85847cc310b265131b65182e4f51d21049109d156234588a513224468a1a1d2344124ab1923c434c5c8e9434568b52a5110911621322542d4e31fe2246e8c921e578428911de3fc879e21e291848cd91322d4ad1ce3f42bc1e25795a42c79835932468204368e52bc878b521a5085889910e48c73a0612a1d4448d911a5588b8bd1a2174428750ca1b245c6f0fa0f25a8f51be1d2244ed28c344779130734345c8639960f27883a956548788a90290850d4af0a910c3646e8cb21e36c3d1171b63442f84c98e5186d87319628cfd02906a0f4b529519)))
(br 140
(k 9 23 0x2d4234ad15a728952163fcab0e522a424910b52843fcdd0a13d42a4fd0db26441c36d2322a1224550b1ea1723bc6d0e53046e94615e254488991428690e28c4c89111a2d432cc508d3744a8519ea12a146858ff40c2bcef063a4612a5590b39425410c871228699210228c5490d0fe2544c9ce22e1e42043ac6790e5084a8fa18644839c95112284ab0ab2341b45795a0fb28cb535422a2144a8dd28c264449561325685189539c6c8449fe708244ef1d61ca798688dd1327883e87f1b2225031154043448b9c21ca748838ff1ca3bc8095a1ba344c50a31867a8708a12d40b6618d116a1e4d505b0e68685a9173f4a50448952bc3f85091a2fc1b62486d07f44c5f9562b42bc3394a12a2b49107d10e254489460ef44c5190a1a23c4678a51ba3ac28c992a4ed0ad0bf2944a8db0af12a438868e517e44c648951fa3d47691f24648836c8995e2447a93237c244568b52a43547a8e51ba254768329b61be898fd0c51fa489460fd28c3d4368b9264d30a91e2244244468d5226578993a51109505a8eb1ae579131324885495648c529f210e2bc6c8cf122454548991152540343c94a1463146aa4616a3f48d0d90a618d0d1ea14625491881374768e715a588588589221fc28c8508712254839a3e1462a49508704b254ab05f07f182454bf1be2c48f9321221e4ad0a11325a8394910f219c7587f1b22a45a90923505)
(br 138
(k 9 28 0x5c87d0721243c8b519a3ec2e451899414868fd08d146264738c315a768519aa0ab2544e90d0fe21c568611021f6354308fd1da30ca111a2d4c90ed2241c6649051051da5c8fd2a43d4768fd1ca2b4a50810ab1ae3bc7a8e51ce4a87f10a0d633c8690e0ea448d504399a2bc718d51ae2847a8b51fa30d171fe688428870a52241144c91a1326888136428c7f82b92a0cc6f82ba0a12a6184a9ce2d48b8d53842e421cdd2c4224528528ed2542550b1aa146828ad0951124e8528a31123e8294872842947f0a90e63046f8411d644c648a11864684e9620f521a339327484e88910210a1e4a10a51422246490e1123a49509520a4687988723643c8f8af0ea394548f514a30c993c4254408db21a3bc13a749623645e84c895112274c11c61462c47106b1d23fc829a232c78a4606d83b3041e4579a2518b11e2434659221461624884289108928c870a3274434449321d23449516a7c84384a95e0fa5683094a0c9254790951fc254439023642843c90a142294890530ad2ac8688d1624c84a88d39c214f91fa0d1224344851be21c4c946808508af13a0fa254ab0a11fc2c4558d522418c9103e9ba2f4488751aa2542451b11239c41c9d0893d421c4499a1628094611b274548912d43e4578f51460fe224ab1428582f50121a3d47d84a9562a4718e10673a438855996156448559424c81ccb1122284788eb18242c5d81c851132558428d63546491a848234ab03c9ca4e8451f213a1d21e4a515a438558b9204294b10530c64886e86b0fa3e47d8810812fc204d728c2b4224e92a410e3a46694a6882483598e14a5189d0a32043a4848c91da3742d46b87e1de468cf2ac42451a363d43acf12542e48f8fb1ea1043cc7d055a0a688518ef19e2c47892a224192518432fc748ad26511)
(br 136
(k 8 23 0x2fcab19a4a8ab162364648b9102162439ba1122041b4a519a2d42945c90a254a31521aa3c46e91a0b9354910d126422628c589ba3bc5f8cd1524e85588991a244548b113247c9187514a7487484395628c668368490b62d4488c31464a86e8e92744c98a15e0fa4a8ab0da2744386f8ab13a468469ba132688749228284284c92a1561bc3488728c1fcb110105116a5591210a528558e9132468629222a4ed0518af254404990992d43fc8d0873a4254b10559a2548678bf18a42c918eb12a4e84a9227284e8911ba2242e4a5202344468a93f42241f4228df1da4e8558731b63fc8d08d21c12c558732642a4468ab2543fc9123e8687286190b3a47f8859e2236738eb0893ec6d8ef1622647691f2b421c21c448c71b61d43e49d1ca1323f946132274529021c6314899221d2468ad162254f5)
(br 134
(k 7 20 0x14a3b48514c6f87d1c23b49d0b91f24a8870ed152468214669d63e46f90f1524483ac8d95630c6f8e521e4c84c8e147c588548f921e6887c9d20fe2ac2bca510e2544483f8852650108d844952274ab1d2156808b13642544e8399321568088740c234508a93f4214558439131624e8559321921ac3192a10a54a120c942491)
(br 132
(k 8 20 0x45c8f92a3fc858fb10b0953b42f49d1523247c834c8d1e62a430a0a16a899565d8950e21e45a88510e3e4588a90b1274738c348c25444c6a8f52ac8905f91a41c1d482a262c47491f17a5084686913a2851b07f22641c3487d0c11f246c8992a284354890951d43e48711f2263d44399210e38c7da0a142274439620ea2a4688c10fa46c8089d1425e9460fe1d4448d917a314728228bd1f67a85ea022c428ced1d24c85e85c98a164778b51da11a748710c51f4448bf031a3e4a8769423f4728f50c9344659222260fa4c8d10fe2248f88712a2a4e1)
(k 9 21 0x22e20674846a0e46c708a10a143c8587d87d9da1f65e92314a3546484a86ca2e28c73a0e1561e633d071763b448c76a061767d8649c6728528449fe2d42acc5103334728e70d51ba28d0747c2847686488528c4a89111a26452a1617a879e21461a6468991171fc28c810fb22446c518813fc2b44ca060ce4a9ea142768bd12a28c4889911a29442cc90ef384738559fe1da79876a0643cf11ea898438ab0dd224588438891f428c559022e42e43e88927421ca90e92444c833ccd1d644c5a92a08728cc503e9461623149511727485891132728438ab14a2644883892a7683f8990a321c8b8b1112254f53e410e1d6508430a117c48c7d0da2946e85093a1622451710b1ae13a489fe5186e8a913a2e4f90fe788d31b632c288611023d45091b1f647c608b11a23848910a234fd06d85790e508578e91aa3b4648ad2345885688518e3042bce90f23e45a8c92542144384388b9c2728690cd20445cd50a13d414a409fa3b4214204951f23f8b128c2945a8e11922c43e91f17a3745088d15a2548905787f216394429da48c1d25795a0a33ac6b8b52f428cc507f3d4994043c42543c8748a92342c8e31022e46495646c0c257a020e918c648a9186508648a9172438d909186722e40c428e32ac990951567c84388110a05f2144397222e4e8508f51f42a4509d21622843f90110a6e88789d0fa6283e8812fc18c6e87d254a30e91ea3c47c91f12a2b4508d124505))))))))
(br 81
(br 95
(k 9 21 0xf513cd10d13b4404888c60c66e87a8d148c7f8688da0c63d44046a8089ea5e8dd484112234d145c484688558fb18c2363f85f0de8b92a2423448d9190d53ec3c8889c21ea9186a92a4086892122e18ca90971122444a8811ea7c84b88112a2743d48d0ed1a43d4cd0f51130d64b89511a5e88790a1ea739de09e12a19e778ea2a42a44a9da0cf42c778ed34420e4a8a145c2043b4678eb2144c862942318688cd0eb3b46e8e90d2448778bd1d23b44a90f21245c9d0951023b4449f206245c408a909d19e318ff0633b4558fb0760f245c7547c1de278e31022f47b91f1170d3344408c60f717ca909910a284e13651d08d06d2144a8425171fc1aa42899236234bd0fb204364409f28281d417c6f1f42647f0c60ea4b81593a0ea0be3e92205f4747306884d14a2f9120f73ac558fb13a47c854343ac275070633ec3acef0ef3fc0561e47d8ff18c71a3e07d3bc17c9d46c2741d8ef12e18d2306b2367c83c8a110a30c7c82c91a0d64ba2e7280ac8121a1c44c8ed0ce0d2204970911d42ac398972144482f8858ab2741d8e51d60be3391b21e3f83f8758f7214489f68184a8910fa2248183f89111a224819d611a3588593a2462446c8f521e40c3987f073224ab3f41ce5486d1ea2843bc379222741b4344510f24b8688a90da4285090d2341f42788e9de1a26689d02b234294a92043441121f9de1a250a46076112409f221a25c2d8851de4a83bc630951024e83fcef234399ca1420d66890d12a3e454a3e09a15618c7d2460ec898b908d254808858ab17c1aa3186b0765097a0fa25c3983e9322164484e89724417c8489d0e642a060ea1f42847911a254294718de2f41e48390d1ee3947345d15)
(br 92
(k 9 22 0x870fe2444a83f9121de1027186b889142165111da20a38c30c811922881f4d71da224b107d1423b4e10bc2541bc4b8630bc39a0e1421c43e81fcd712a0b86b88512e1044aa3a7d82187308716c449130c610e719071f606a9f62d84f0c64b8718ae1323ec708bd1de3b4448ce20e254408894743d48387d8e105e41ce30ed47c7f0ec13c3183189d3b41344e8ce09a43889881364274e30990d23448388e9023087189715e2b83c8f10f71cc6484b9be2bc2b8872243bc8b90d1b23ec3ec4d0e32743ec570650fa18c8ca3e3788e868ed0ed464408bd1ea3fc3bd0514a09a2242b87f0ea8887696210e1f4e10ed0fa1da4a8810fe0e644a0e2323443f8b10951622b8e70953b4349f612a2c43fc890a11627d9921fe15e889050d51128b9150d11de9189544c35c3483f9624e8588fb0b140c1bd012121ea708ed20e39c37c578ff44c8a888a0a1628b9c60911bc899051fe21c7d90f06f10e77a1612a3ec5090b06f2041bc910e61c64e8dd0df0fe1f49747453061a3e23277832855a3e14c448d20d21d4fb0531233ecd10ff1563bc798f71d62288c8ae1ee22236d1f0fe112808ed2c41b68f86d9ae3ec6888947421447cfb1b2528224db08a21447469089354214348af3ec398888b63ac444b138c0a6438850f21cc224439628581b43990119a4b85893213225c4e8eb1fc3148941c5f09718a1e44651d1621cc3a88e93a1f6254ed0e523a3b44a9322322a44a8d11623f86187f1327a8188d10da1da4a8a9224216364f5232394448b120445c4e8973f425c47c85162182858950af1a6448449fe868629191622044ea0a12e1e442c951de204e90ff10a474828fd0791fc2549d35c6b)
(br 98
(k 9 19 0x1623f8870fa0971c44684d20e1f45083392a10e4483e9053bc2303787308c2ec7d44430c2ac6e84b9c63e8718e20e28b87192a1c65087c8452243b0730e30ec3f83f8890fa6ba3a0e247c808a10bd1128988990141c38c6f0379c63e88392a10f234254f115648c3e4890e32c4ef11c0ca318839b642c394e30a11b441c284e531c2647192a11718c4aa2622641c224e31424450d0710af1944697a206444194870f2214449f22360ca0eca11e238c3e8808e224489a3e1222541e44487f0ce8986a91a2946688991f22202c224e30e4808719c212e2acf934423e6e9231a21943c48d099414264388892acef17c3748890b0a11ba3bc3e90317c1863e87f474284910651de1f52312320e0f948cef1623248907d0ed17c7789a1c617a8592311f4741fd050e535c47cf90b117a68825cef3d43bc4489722a42d0d1c4122388991624344b8374f722a4488d44c2344487912e1d47188987521a2ac468de2263f92a11a2543f92322a2c44e8438ca808a61aa4a90b132244438d10a12347c8be076388389ae0b60ec7d10d0fa778468f50e2214470469420ae4a846a1a1c45309111a1e44286315e0be438489426383887d15e17c3387510a1fc439c67d8114f708d08891a228f94541a4384c31aa414748f9254254838cf1641ee388dd0e331c38c951b41f24a88511a728215151ee25448c578e2688758f31de38c4244c8d10e27b97a09d15e3f8df22a1f4468779151ee41c759126c84483c8f7214578bd3b40d5284950a11ea3bc7691a7d84686f21e11a5588788925c3c48c92321e428fb42c6b)
(br 80
(k 9 20 0x325071c240482844c84a0234444c869921627086ea0a3545f0838be8e88986f2462c4e90870991623845f0fe1783f51320a354868589d22385e90d0ec226298e13d44544545f1aa4041d4532160fe589f60be354858e705f4743948e9131ba2548c90d0d91f6688a62263a4650533d42122f88717a4742f0688be3a44705f12a0e66e8b10b13ed0747c304c344c6c8e50d21f4578eb1fe11a22a7d8ff3a444d1106a98e344368e50991c4f505f226255071070f2224dd03a863216354f509e31c44cd11d2274bd0e91ba3ac409621ba2744b86a92a3ece11ac13220417a3a17a2385708a08e3485ea160f508e8991d3541c46a9092c43ec8c9172261a46a8b10dd0bce10b10c22248a8dd44434c7d86f12e15c858612540de8887f10e8083387f08e2bd050439ba2544b87f41c1f44889510e8f9c60ce1ba2f8e50d213a7a888a2a11a224c91fa1a22a4870630fa2051d05f0fa3d47f0dd0dd1f48c96212a404318dd384d7)
(k 9 18 0x10b10b324708529151ba3ccb110b3b42346c88f9221fd1d0730fe2144089722e7c85284ba3a7188e9ae0be3bc6b8bd23a1ad2308e8f90ab45cef0611da162778be1623ec4d04689916277a2223a3bc408e20cd3bc588d61ea10a2c50d10d2044c8910653fc22a868d50af21448a321da2049d35c1623e42ad1134445d0d1fe47482a0e0fe21c2c47b911344e314a888a91822327f8559323cc618579621051ac970c11da2c447d112341ac4451b1762ac9d04389d3e46aa461f621a4149910a8e9ba1621ac35c3593a3447d8e312225ce91f40e63a48c8f90e91ac3c4633bc18c1946b44c1d2215134341a23583391d3bcf504722a2264b87c90e4443fa0e1de8082d4af10a1a46d90117c18c368ed1f22a421225c7a8d61ccef11b1ea838369d60b26d9ba14a1ba8a89716a22e08c3e8fe16a1fcf51210be4e82a4873f44043885f0591923f86b1093750d07f3b436c688c71028e85789d19c1d61f46b3bce30a507d21a2acd513a1625a8cd2461de6e8ed0f921a738af0d52142d452a3a08a18c359ea6b9121d214c2acef2361f61f63786b216414414ed09d07519d0d12e102809c61c66b81fcd70e91ba2f88f91513a4447b8761f235d0108e3b42985290138c1bcef19435c35c38d03434294dd1d20fe5791204d07e7d88a9ae3bc188898632f444c850ab0d65783191517625c18c4b8fe8f86b88515e4482391f12e18d0111f12e1bce33444441bc2a50310a778db15e46c791de1a4409111ba4544c8c91223051f11506b3b4d10ed0b6444429f61de1fd0107d1222263585f14a2bce346411c2989705347c828888d612e2f8d70e91fc1da3591520a5783c87f0ea1bc4e9011de38cbd41c95)))))
(br 75
(br 101
(br 140
(k 7 17 0x36c4d474285230263e436d152423242e43891d18a2550308a8e22425092309c394315030ec2067090923a2423dc531232645a93a13a12a628d91426381bc689b2274ef02b0961ba14cf3212222488730b5474890670e231c284730b613a2244382590a2f8448de8b85088e8a117c908894041c49191d09a16a2648993a3648082f8993148283c895284bb)
(br 144
(k 8 21 0x1642643c8a1274779030c9102808809b607213c858db206348c705b0d627461861a062ac27437a2e5c88b8993e4a11a23846e8691922745a8649760ce728579e20fe3c88d9d60e345c3e9111ea2545f9f2308274854543243e86191a1a43c9da06b0d112c559921567c8c307d9763245689114c14d152241e43781c90e0de5e87f10a1ca488d10c923a265010710663440f43b20e2ac799128482844487d2043944508b9c63d45088915a2c8229a220e2746a8a515a2784298e454d90899ea48c1f45f8911022988aa3a47c1da739a235414c5591f224224c304a8ce818264bf42c47c5589910e719d20e21bc4383589d3b4339030ae1fc124338813640ec4a912454d3)
(br 132
(k 8 23 0x9906f47c42c7510e10e1bcab0ba1011d421d0b1324144506b29442c3fa1e2bd1f1ca40c6d88fa162648390f14a2b835a1a2263b4224ab1a43bc1cc750d61344e9ce07510a244ad1b63cc8090b1522951507907939c858dd10e0e63b4a11114151b0a105d0d65687117e222349c2216244718331d617a42c8910a8b8448ab0533648b89d48c36c5585590e43c759030ab48c2186988912c3983895e6a82e462a221f43c4711a210c3b47b956224399f20ba264338438d21c43a8228e62a43444395e24442a3a14a2841ac892461123a84393a23e46c918531e44888d8fe5d81d51d112284c3)
(k 9 27 0x688c90c92461e4f11051c440891071102344f5038a2e7682b4c94343c4690ed0f14546a9122843c41cd0518e36c729321e2324688d513a5488a89920e3ec8190f23645ce10449e23842d4f50f33b43c50d2467487d8f111f2248d92315245cfd0799e21d4348b511a2a47292322e264394c910222a6a87694a3a43c505364112214469e21f4408b50d245c1cca913232462a3a10f4144a8bf1b622e7b9070fe42c7491b2262ec4490d24622e3847898a176434ed0f74743248ea2a7c8278610f21a41d88910d2643b44c88a3241ac5c8991121cc699a220a2c88291d20419a474fd15a15a4c952152264f908911f1028e90f3a5010d11c223a7885088923a80913246618f72b4678590c747c778e30ca2fc2342243e9522b50107d2541248d9321525083e86f43431c2d83789e0fa818ef0f3274b90951121045f8993a41f4919ea09e2243e87493a1d2308e51de40c7a8a6132224358530a93a45088192a8a8245150f22643082b5012a43a85c8532242fc7a92314a749f61c634c3cca91fa43c0ed1f1153342348ea0220240ccf0651d2578579ee15a414528bf3641e440a4608a21c6492315e449a21b215a688569721b2308469f22443e51d11d0fa3485e89d15a448a110b23e294e93b41a2324448c713c42c369d247c5489509d4543948e90f226254254c92f43a429873244b50748ed21c648768e31f4364750862042250316a16a918718ed1f23983ed1b264c50e10890c244c7990d1c6648911421242244387d2e438c918891aa6c84495212a2243e8f53e41ac448f312221c7b9320a62248145c4347491d11f0e6438990732848284048945c7a81fc4489d14d2330c38c648990b534432495105284568718ad16a3b4c508143433c528b515a6c90706b3e41f4f52ed11))))
(br 113
(k 9 24 0x2421343284711b0ec2bcfb0a112a8588e864864a127583a4eb3940ec7587f0ac30c5903b2447984387f42c34c449213ec778a622e11a14a7d8a63ac8d8331b688846c6d8fa232384a12424442e450a461011f45c8be11a2464447d10a4a8b610d21423e4292a1bc215170951d4284ed1fe12a8286d8a14740da0ce4e91921a428ef0de9187584887622448cfb1c4254848b11d60ce788db1aa12a8d88d8990ca8c84ca420868090e06523a2f8891423f8c61f23a41c42ca0a1232e47088d4243282bcf91d22d4950fa23a448a10c9089474798e5374285150af0fa1525085091220a2c85792a21272a02101424588e11d23c42c5053d4254638d9246394648e91fa39c8a83aa3a629ea1bc6a90123e234448e10c245c768fb1e641c1b48e8e5264748b54842e44487b8951b6225010fd2fc21c468db192264c51233a4484f54440f348d1115e23a6c8e911d15e7c8848b93c42347b889404474b534422434877a460f348c7d0a13ec8284495e3142bce14346b07c8c9224178671c20b2798e51ce3443241e47d10a2947a8e54446e88b8e20fa7f90508942c3643088948c2467298a5581fcb50dd11f354748fd1321225a8ef2244746d9171423bc638c246c1fa4491a39413c404c70b240c6d8fa1923846a8779f21428e8214a116a6e83ea0222e389a21ca1850503898a1b24491f21a1f4728171a20d622e448a144d230f92322246891d20a404fb05591248c8d8a524228422a6287d0da35a2215e15e848f123223a8f83487e11930c7d8f117c8892a5d83288f86b2fc40c868e241488829a2e0e26e8389a207a91a9183590e45c3f88e8f23acb90791ca1d44891d0da1fca10eb1b62021bc4106f132828d51f473)
(br 53
(k 9 20 0x2987b8c63ccbb0bf1b21f68886897a2bc2b4bb1ee39cd31150d33ecf50e91a23d47b85f17e1a63dcb90e91e637c878f72364aa461723343ec8721a3fc578730d33d462a160c68d8f734c34ce721e37c4845d9e61421e6699e20f22a4798699127d8384890fa1fce90f30f3344730f31a637c4aa221d23ec798bf1a22e439a460f123a4247f8af34d0b47c3ccef07483a47b97a448278fa2b42c81b87d254bb0f118e4542bcf70f31f68785d9fe162779a237c7383888b8963dc319230fa2ec3dc9534c1526985e8a912a3bc7d9723150b44c1126890d07d15e778e51174043bcdd0dd1a23dc8692a10b44c6a98a22642c698e72b43144a9ea15e3946e8951ce45c7a8738bd2b4fb2ac18c5581e4632ec2ec3b1152022fc7689e2c48788987d9123943c98e16218e3e87911279848c8d0fe7381d8319567b8799de15634c2283b1cc2ec388bf1422551b0ad06f1f62bcd31de28445cbf18a85a0e17e17e808879122b4628a11ce17a21473905107284568c61ce4a8798bf37441cf507d2162b4449111ce0fa22443a0e3dc4a9a60b61a47a8951422bc739f608b8b234462a0239c6e836a0e3dc858e61e62c439888912284318c51ce778448bf1422b47b8f51f639c1ea398ab17c4a88589541c3ccf1107425230d1176374508951d2222264ad21e2427983d4f919c2b4a50d141422456a3a0ad1bcb144cdb0fb112099374ad10725431c568950822a51306e9e2364708f50d941c728c218a246364b91124746e8a915a58883831a42508254b11e23848e87d1127c87883f4b94347d8f52fc12a31c838fd15a8985f8f53cc2b4730d92a47284a87d34d0105e8793c42a4d91c2404589d20591f68088392a0e65082a4ad12a89a221421422c5230e60f218c890b1242445133bceb)
(br 41
(k 9 19 0x10d0ec4245ca163840ed1120e06c44c8892111141ceb194488591424343686f09521c4687d12c444759f21422044683f92a2b43ea3e0c6224571fe43440a2641422431d1117c6a8e10c53e41c4255211021f41f5110c53e50707495a41c7a8d11427888b8670c61a22f82f93212a1f446a120fa83a3e5d82b87f09518a224bb3ec2241d2448a11720fa1d84b44c3644e97e2267586e8bf17248c448c509642d070bf1423183e9de3ed190710fe1f47c88d2222d8225210be1924a9130b91923a48109531c7284491120e688909c211a42c88865074a4241c891428f83c8b9123224fb10f345131d612a2050310322e3ccbf10342c40c8b8b21422fc818d148425440a1a1126382c495112164508bf10234446a3e17e728254e123a4548287f3ed1908c97e2e44a8839122464387d3e42541fcbf0e2284488fb424c30d3162364768cf0d33dc0ec75a063cc3ad070b61423ad0b0a12168f83b4d105b2047298622642c42cd30b63ac3cd0717c3a43e91f18a16c859de39844844a26134348798951d25785d88918a22e44c2d8af242778be1de738568950ad224fb09198a42c27495112838628ed3d4ab)
(br 47
(k 9 23 0x1863e88708640c468438448d11421b6568ef2ec0565c92317612c21c4087d41c728890af0da3fcfb30c424408b104b324748f904634c6da260b648c798d315a75a4211f1d20892ed130fa34d210ef3ac1f46290936c3308d2061723046d86e8ad2ec2ecfb4842b4648b912c2b4d30ec4042d88385b2ec16cbf11f3bc224568bf1f210d134443bcbf03608c7582b0660ec8985920e0b68e81a8ea0b6204898953242e44ea422162546d84a97e3ac4b0bf2167298608616cfb0d112a16cf310123e0d43444b0b6212344509ca112888fb2ed1909904a9ce2248b8bf1013dc6f98636c46c6d83d15a48c5d8e52263c5070449767780f9211a246c8c83f8bb12c778f106fa32728b940c0af30d071be48c779133ac46446d1d24230cfb04a8bf1f6618db121224f303887f10a618db15a23e2145e871224224568b91d62fc89a461b679a121a228419441cbf236908508dd4643ec838e22424647d8e922447cad11d142809a608734c4a87790a226448db3e4630ad1ca2f433840c5705744c0d8728fe3dc7a9b61b6244728ad48c36c2086746c11c2c88c9421bc838ed0671f4d310716c34d0b0a12221f44048915a8f80ecdb22677847c8923636c898ef17e3d42c5231a27983cd1d0ea2841e87d0b23144743e9ca32419a408ff11a1f4848d5404c31cc2244a8b90950fa3143148923644d1f081a0e45c6d95a1fe40c6d8f91ce3cc888528f341cd11131d20e648c7d0e2192404c53bc246628ad3d42544687f1ea6e85c8953ecab)
(k 9 20 0x7982b85b2262585d9d60b6218444891f21643e9560ae23a2588e8ce11f4747f03e8654741f4ed20a2d83387f34c01a90a4a84a9862e51d04d2b42021a4db1623fc758c3194768890653e43e4591051c46304b0809b62da2222214a898b11e63843142b4df1121946d8b511f1143ea3a065474ed04d0fa414889860ca1f4389f23997e22630c4c8a10632244644c8919122b4bb099232758568a109530d091720ca48c404ad0af224ab05c95a284d323a8c8ed192818d31c23b4731f20e68487587348c4646c8f923e2188e8f944c36d1124216c7d90b0a1123414768229124247c86f9c2444444651fa6197e15644c224730892462182d9f60e6858384892ec18c2584f1d615c4385b0e6819de0c62ac3885b0f918a5d89191f2161f4568e61122687d8ab255070ec10c318870961ee3fc730af3cc2b45d8eb15e444fb0b915a44c258c90ad21c628dd09e364399561123146d8ce20636c254f32461e63987f9562d87d8338bb1921ccab1e68f8588d51c21ee398f91da40485839a3e4848884e9561f65d91334c1f4508890a110c10c2d8c53ec10d1309620e2846330c44c6d82585113232470a320ec2188c8b60d34741cd050691626d90b0a146470a0217a7c8284730e217242a120811cd110eb1f636c2da420b648cf32fc1b6246889072360ec898e616c8f90b0893cc1123185b2ec1b42d83b10e18d211f62161f63cd2322e1c4ab3bc47))))))
(br 67
(br 144
(k 9 22 0x224244ad0ad2946d80d68b94a6a8f33cc8145c384c31171f4384b51b633c424ff0ea22e6a8a51172f49d1171171c64348a9c22f4990558c9354196799c21e66188b8d52044549919e2945e92a06b3547f91a0bd08d19e4293a3647d8f50c906915a7093240c30c9106b11a5a84a95e11a30ca908d2ac40c7094a9184e8364ab354254b515e2241aca90a92444ca162162a46186195a38c7d8cb0ad2342e46a89111a558a50f515a1946988d265050a51de4c9ea364294cb10f14a4483591a40c314b508922a234ad06511238c4695e1020ec369563dc2250b1171862643e90707d2b43285785f1ae2fc6591220e5a83e8894249d08a94a1e6424991c43446b9130f305f214364712125f86395a548688711c62b47d8c50ca32c8a9220c6132324468b50d244cbb05b0c617e809a613a1846288922637cab0dd15e17c429864aa3a23a2a42b4951963d4214234f518e2462468e9131ea2fcbd0891b26684298a3c418a364670f2569323fc17c4a8a9244202468912bc314808912ac4046c8c507f2b42bc4c912529f21222120b28b94a10a5f85297211c2f86f8ca122112364a52bc18c698fa1225a85a8a520e194568e32542d43189187306144d091073cc1cc848b90c63546da2e34c1644a8d306b22418cbf30c9d02591216c718f50f511c2d4868d91f22f8698ca1cc3d47989517234c648d62b419e7a8b23a4990af0bf21a4c84494a68a220c634c718ad1aa0d30fa3ac5a92a1c4bb09516a3585a9ea2bc2ec319220b5254319121f24245d94a112294730239761ac2bce323438c688af23e224a910d172254698cb11d16c398b5264b1)
(br 142
(br 132
(k 7 13 0x5485f0a91ac9d15e21a2a4a1115162374d10a1152488990630d33ac718788e30e331c5b0630e21bc8d8e330c374bb2542c4718c30a91ac398911b411418cd10bf1b48f8a912a12a5d868996528788990b92a4304a5112344489f21322244886894227417e38c6325511)
(k 9 27 0x2f4488c10ab3a45087489d2043a4608fb31c3184e8893844c86b8d91c23ec569521c2234508993bc08470a060911525c8918a93a49509d15a868b106b0f50d25085f9521942a4ad0e938c2a4b50ab152448fb0b91da3ec5494a1f61141386d1524887790d1124c84492a7881b4f110d2265489530c264788a515e1e41e4a911a1624883b4911525585898a22a3847d0ab1322244a9020fa1725489112a609f2156274318811422344c855952254c92845e8df18648c7d81d08a1f4868ef0d929437c890399422948d07931c5a80e95e08a558648ab0d22249511b12a7c84e87d1f630c4a9020e62948685f1ae3ec1cc710b52243e8448a52e4454229562546395212a20a31c898c62a499077873284558f91523ec6587d12a38c4c88940d010648f9112558648f918638c6092a1226c8e11e621e4c90111a20243c7894a0f32ac868d519e5485289915e284549d22c4d10ed13a1f24c8a111a2441ac508990a12ac0ca4c8df18c0f2318fa13a244558992243ec4c95a5e8448409422b47c89140c13a4485f069112509b61922b45887191a1e44885a94215a4c98e1de3a44e88d14a36838c648c6284258319761a43e45e9120b518c990c92ac950a515e15e304950952ac2d4a10891e4304990ab12a819a20af31c23e788d91fc3688518236c124c30df0992bc528d614a30c7904a8925583eccb186489728881d86193a1868589109140c3e4919f618a2b444c991a2244bb0a915e48cf30b536c7182f848912194ab0890d61b62f90719e38c44c6b9071c63444ca06508298730d617c1d8358731c436d010c72ec8991a1a60b62990305b1f61c47c8890c641cc31132ec334ab1c64a86d9010712025491304d1b4eb03515e122448670be15e6784ca060b5186448ed11717c8393a1427599613a17c4a8a90863e4368cf1f6222284588d10d62ac8d3bd19))
(br 138
(k 9 19 0x2851120a1924a81992215e2282b511294414a91112647684c8c9122284788c14648084ca12152222529191561743a9c2226222275231112d4578ad02e8d6114a91113b42a44e903222828829092222ec319220ba206768d1132204829426192a114508c916a3042ac33152264264548c10fa115191193841f485073404114dd19a5e82a47d17e132569090ad1a61e41ad1b21252856a3214a2b51106b2bc196708eb2264245f92a2462b425873244f90848a620a3982d8733e43d48f87330c1cc7d85312c1ccbb0a511915e4a89d1d22846b1230a60a6528c315a1cc48899142889620ad0e314225a2244c2c4449011523584a9130d62a4869d20d62186b8e342432c8984346438c768bd0890d688913152414284f31cc2c4748c11321c4509a61420e6888790c2364668779822443944aa026183bd110fa2a45a8ed2ac8d0ad10a2841ac40ca1132194568711227683990215a2542042fa321ac6c8892f42844891a09934523074956528298cb1761cc868af2c40a64a86b1b22b41b4b90f21221a65c879206328990bf0d60e6338f31222ec894441c44489912a294db04292a224578a90732941cc913e50b)
(br 140
(k 9 20 0xad10247c7190b394d5384c92164086a9ea1d4394fd274102508ff0da384af08915a1aa2245a942548274e510248870832d173548586a9120ba7e8cf0609ca9192a1ea4c84a86a8a9284788e105d274488994342842ac9d16a12a578ad0c1112548449c2182488858c9264bd06b0db1821cc5d9aa3247d8358c948c7f8808911426581ccd52ac8d06915e1c24c8ab11218a384808fd254859e612a1ea6186916a35448c5a87328442c37c9d2ac2543545e93a36c7d91215642c808a115e1b44a91a0ad3947e8950cf2842349d1562d43a8bd244254254398b924450a1a1ea4341e4bd18a3a49944418647c808332748582a4c32842a4569aa065354950a10c32b48d07093a25441c8d20655839863265050a10c73ac0d4a91a22bc0d48393216a5582844e90d1522ad072341c44683533c41c508b92440fe2d45486a16c4892a12a10c3ac2d9520ec30c758c611a558358268ca33c731441cc4a8630e32ac6d3b41124a8569220e46284c8953b436c568cb0f31125791a1da1da488c52acf909d1424244c88492a07344c779520be3c8399220fe0d24884a95e1f65a8a60d11cc298368731124899615a264488952ecb1)
(k 9 25 0x7e861112314f90fb21e678224f936c3e4f30a50f92ac4e8911422a44ca2e0951127c9aa1fe3e4c107e9f23cc3950322641cd90469f23947e9920d21567c87c9fe2c4879173843443e5171b22c47087c9ea3f4ed0ab0ab41c6b8cb1c61122747e8ed45c3d5131627488b8558893e4274e113218a5287a99211a6e833962918468818d91be2d4354490f22a4ab0c7264354a50ed1aa228d10890d2708469fe156294f94043245c8f910f23444cd508d2a5050950d915e468891921da4e8649421da5285288d46c4c8358e31d25887691b08d14a255171fe6a83e51f20632c50a0a11270a12122244bd22e2d4848c5095354ab13a1de4685ea023d4508990d515a2e47a9092942845e8b5374184e511714240ced06b2c44248b8f51da152919d21224243c8b91522850542c152588891093848584c9a22045089108d12a285014341c61de394530c940c8099644c354718531da20246844923184214f31be40cab0611563ac2acd51e637c3488d1d2358838ad1c63183488d1c62b48984720e3bc678bf1cc0d2294ab132284d30a112a2446f90f05b2345aa3e12a3ac6985f8ad2442bc3694a36c628993e41ac1ac890632543544689532c254fb08e1b23e86a8be1222347d8d212a7c97611a202608891f62450d0509c61962d4950892ec898fb2c41cc1acd314206d2245085792a3d4838c515a558658730a65a82f8892ec6d8e542c47c769010f7235050951b22146d9ae8882384a9f23840c2848d611a212838e11da20e77a22089435130a1212384469c611b2844aa021227d98609122423e6a92a2d4244ad0d5284394348bd16a3cca90bd26412a8894a1222a44a9113842643490f2220ca254d515a7688490b1128683850d30c2445583792a7c850895414f1)))))
(br 63
(br 142
(br 113
(k 7 19 0x788732848d14a13a7c8868e2344274509021f23c4af0bd09d3c4910f9224434388910d12850908d0d13ec8390d16a9084688115e1f4448d14040d61c49d46411a224359428884488d1721fa528f30f91024884687d48cab05f0f92b4448a111b1ac8485e86b1ca314508d11c4888359721e61c52106b20a809320fa1a2488c31012748492116a19e8c847c9113a5784689d20655824932658434358710fa4e84895a232578319122ace1)
(k 9 22 0xe22841a65082d92a2248c9ae1ae16c4b06d9122544698609530c758db44c3ed0707d112398449561221523e8398ad234214469561b62a4710758e60f23881f4d3194194ab0b936c9d0e90a916a3b4730734242ac408c60e28b831992508558630b6284990630634843c4758f72ac7c8508eb4043550b08516a888509f609112c2190130c8907892118c8c91102190a3d48889930c952fc0172844483b35c234ad0460c61d21d92a12a8997623e34c0fa5f93a2644686992a1b634c808c521a5084c9ae11f2546309d1172545288d0fa6184a8629425d8488a115e23218ca51031a64ca2618e2546d84696a2a4509f62985d8950711122845682d92a0992ec798a118d1f1011a26984a8d33ac34cb90449421764c89d057a424a85c8e66b84a91f0a62c4469b60df0f23a51f2ac7b986384678630d348c688759be12a6b869a2e41c12a759ce186818398b114279886a1611a254549b61420e6488f31aa5597e1a62ec559191192143448d08d30c4a9f61a22044c88d0ab31c2ec39820956508579b60c64aa262f8568bb0a51d64484495642c688428a50d10f22bc86889204204691723a4a10c522a22a2947d1622a4464698a52142b4b50a51427290523418c4484495a61837c689ea294428b91a62ac2a51716a394990c50e919a36c8d8d72022240f47298a2023297e112898638fa1d614ca10d30c136c8891b2e42fcad2746b08992308d41ca1086464284cf06791a224a90a10fa2347a8f32ac284eb0ed1ca424568d51ea09e618c50c91f4364b51092c49d0a906a2342f84e889464424432142a4f90c510d2123a4d519e364768b51ea2422ad152440c517c3e91f15a318e921246412cab05f0e22fc5b0ad19a42c898e91ac3943599e4c82644321a1721a8219d238448c548993c4484890918c619519254cb))
(br 144
(k 9 19 0x1aa6d91a102568f91ce1f27f8f30ab3b4234a507c8c217a284ed0a14543a8c9075079455230a519e6292212212250a0a1422ac5688d2468582b48d12236c768a92c424419ca9109284204f507c8c634444c1d8530d65e94a2c4284c90a11623e4568c917a5a9121aa2a4448dd0ea2bc8285a9ea2261ea448b90b9234a14442bc568a91860f5244892321ea558348a10761ac7994a1567184886c94a2a5130ad0ad284448dd0a11645f87d0ad14c8d45c224829170b12023546d9422b4294bd19214a558448ab3e42b442ca10cd15e3fc652343ec658db1aa4140ece305b35c5f92203b0b648889942375112144542fa46226509ea2343d46595a22a5c87c8ed4044441cd15434186245153242b47a8ea156204808b91863248d90d3143e41ac188731e67690d29415a3390318e4543c8f72d4234578c91a62945a99a0be32c5c91b2c4284298868b91f43882f8e6829321da2c4548b90891a63cc3984490a1aca50a52ace10630171c265829a220a66186588947c294888e10c934d071110e118c618d335c35c35cbb0eb16c83a0a03b0c6224588c91da0ed18c4c9ae5d8eb10716c5f0f117614a6b8e9073962869190e714a8f9071aa1aa1a646a2e3cc8586a85790261844c5d11a63839c8932c6b1090b618c22e298318b6619052fc95)
(br 140
(k 7 16 0x2342d51122e112568f511a39511192558428f51527c8ab32c718658be1f2898531ae4e8299221964a84e8ab0532643948a91a2444a8f52f42b42746b1122443897e1112644887548c1ac2ac358c31768b8ff0a635c858e3246254a50ab15a244e107f8d658905)
(k 9 23 0x1da1ea788789121da508951521b2568224f1384588628951622946a97213a2644a88d374264709ca132132568a517e2462b43e8c12342b48908915a4884ca267c8f11ee8d878a3e0953c4f50913e43c44aa063cc7f87c8f144c8784a9ba394588e1344274768559ea2c45490b14a0ce4c8a112a3c4e909d1923b43248d1123542bc5c94211a5884e9c21562546a9ea156274918893e5010588991863ec71a023e45288d1220c6508e1414264768918ed2342948920a1562b4858ed244294b108518a294828d52743b46d8b11d21a28294205d1123dc6b20a4a8528ed39470a120f71f24c88520a1564887c9052a43e48293a13a7087a8e120a5087088f9f2528548a503b244d506b22e174ed1010d6384859621aa4a8808a121274a1a09d41c11a284e508d3542744696a414cb04e95a2051310a11a718838e316a414990b51aa33486905244354244b522441c749012543748390d0d62b471913112298214ab0531d44a9f616244c4c8891b242c354a919a0e616c8d212384d709d132234488892fc2451f10916a1da489ea8885a8f51aa1d4728f30913e4284850853842442b489294748449da7e87388911a2b44c88b9d21d22246c9031fe2444e9aa15e3ac488ff1ae2950b0893841564889d09d2b44c8950ed284224e1424234134448448d61f46e95623e4e8f50bf1d24c8954441328887112238462a0a15a1a24a8991421564488891a13a6a90f3c415c3548d13a39d0108d1b62b43c86b1123dcf90f70f22047485490a7e81ac890ca3a43e90112a6184489937c1cc8282251114c4444b1c21acb10299722b44a8a11ba2261783e46332c888fb06592a284318d612a18cd748d15))))
(br 85
(k 9 22 0x1151ba3cc508bd18e47c7d21a1421b45788794a21e4e91518e3f43084e9522d4810cb113284548a521245c348e716a23238c7a90d26435cd52140ca3c8751052b43ec6d0d21c47a8e70e92323e8d50651ce4285a8674348392a11531c4e9091a613c7a8b511516a7683a850a3a908f705543410a9091b0a93dc6995e44810a2791f47443c728a91ea338698b63b486813cd31c68a8889011ca3b4868f52125d832c73a3a4248a90d1ea1a4f70cb06d3d4668ef0fa6391a0810b64c8858a910245c918e51fa474790d247c204af17a0810ea2751d0a51a48c8450ae42ca109d091a3a4247e8cd0df1a4858f213a3683c9521173dc7e8d11be3cc7511f2d4951b222a19e3090d11515c858f708e8b62bc46ca11d42bc5093a11f1f45e871942768508713649111d24645c898c921214a6a848d1d08c1d65f86518c2083195a2327984e86534c850651b218e52888a123045d84c9e21e22150d03f0d13b43a4992021228da2a17a5a8529f21fa46c2549d1522d436901101454869aa0434745aa4212a2744c98a448de12210a222324914746682b94a23a348428ad384076448cb42c274f940c132428889152345490b10b3242e442d1521a2846b8c91da5e8468f510a4047e8ad17a4344843c8db1d28a8a92242248a8a916a394e13b48b8671fe2b4918bd0ea43c508990e1214728568792160da46a221122b4468fa5285088891a1427e889a1a1c2428509922164c9020d21da294890ea0892bc990a5222428e50ed2349d0f70d644c2b45710242c738469528281422b51145416a88a1a0a6284ed0d71a28292213a11521e2990d2444548d0a113a548749126a8568329520de448628c21423e82149d1727682ec8910a528898810be14c9106d0ad45c108810d248c394768610ea314530ef18e3e90723414cdf47473)
(k 9 18 0x658e31525890d4249113a15a468893e4404c90f93442a44c8658d7404488849820c66ca3e09535c718cb1f27884a87c8fa202264850853c42f47c91b22447c811ac204489c212210914c8d132254408893a41ac808689322242989111a8982648d1422a45288122e244fb0a10951d416c8110d23418c850b122438c5f1d215a808808e921a4c8468a144c17c32ca10ca7d850895113224718d68883a8810750e2489010532344ca0e196075254e31521964285a85690a2a51f0cd1625282391f244284489ae102275070753ec324838d517612a6591a17a16a408a911a89a320ad14a468529ea0ea284529ca0e2364568a5314294468fa20a41c489521221f49d0bb15230c1d88c8cb186444632140ec5081d91238c2444688932c810728d62b4798688ad2122247a97610a658e92652105e8812742324e8d144c4648990317a4484084ea32778589ea1021722049d1a231c8d8ef404224d71012b41d42e9054344348c88113a394a90b141c3143787d1028f83e8778d72246e86b1071de5084486b2b4454b90790fa2124290532c1d4428b520499077912284808809a2186628e30a136c1de4493a1125683c842a421745888993a222718db1f42022f86b1f23bc8129435c568c32263bc838bb18a18a7983e81d4db176569c611317c2983b0da424354e924250816d110e20b6748f50d34048c83287d43ccb23473))))))))))))))))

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

private theorem one_case {q : ℕ} (hq : q < 119)
    (hcl : ClosedState q 238 (Nat.shiftLeft 1 q, Nat.shiftLeft 1 (237 - q)))
    {c : ℕ → Fin 2} (hr : c (q + 1) = 0) (hb : c (239 - (q + 1)) = 1)
    (hs : ∀ z : ℕ, 1 ≤ z → z < q + 1 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal q 238 (cells c) := by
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
      refine ⟨rfl, by omega, fun x hx => ?_⟩
      have h := hs (x + 1) (by omega) (by omega)
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega, h]
  refine hcl _ hn (single_fact (decide_eq_true hr)) (single_fact (decide_eq_false ?_))
  rw [show 237 - q + 1 = 239 - (q + 1) by omega, hb]
  exact h01

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs h3 h16
  have h1 : 92 ≤ x := hlo
  have h2 : x ≤ 92 := hhi
  have hc : x = 91 + 1 := by omega
  rcases hc with rfl
  · exact one_case (by decide) closed91 hr hb hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H1.result
