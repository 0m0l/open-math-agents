import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H3`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 12 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 112)), (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 147)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 84)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 156)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 66)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 66))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 57)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 75))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 48)) (Nat.shiftLeft 1 69)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 48)) (Nat.shiftLeft 1 87)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 69))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 48)) (Nat.shiftLeft 1 99)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 69)) (Nat.shiftLeft 1 87))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 48)) (Nat.shiftLeft 1 96)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 69)) (Nat.shiftLeft 1 87)) (Nat.shiftLeft 1 99))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 48)) (Nat.shiftLeft 1 90)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 69)) (Nat.shiftLeft 1 87)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 96))) :=
⟨(br 115
(k 1 0 0x0)
(br 109
(br 130
(k 5 21 0x2e4ae88527a5343e8711121dcbb88b91e594368970f62cca988d13e47c4fca7)
(br 97
(k 5 22 0x274224a724a2349e92d2761b4a189710228c990b348ca984e9522f42b9190432e44d90f)
(br 98
(k 7 19 0x734bc928979461362644592d1469c84bca793f47ca0aa619420c9995310a9b84f87f13a4fc6d0b351c214ab13f4ec4b8bb859a724b43b87126e1ec4e8992764bcac94d2ae9189292325e8b845d3f50c1a42b96f26e5f4b295314227c2687d11a5149689d2044b4215250fe26420c972ae2e50f)
(k 8 37 0x14d12d2b42de5682da322a4d284328a4dc31a5e17c21ca712f50c43c9713525e25ca326255c23c21cad8a0a625c839a5e4d4b789511a8b84648f1c4146538f610f13f26e9297a5144196926228c9b0bd12e13e879434ec5b4aa95d1364dc9d92b0ca49498a7205e957152439410fe25c464af494529430e2234a992f25a5343da4613e26c288770fe1f44887514a4dc538790ba18c2988311a1c44087b06554c47a3e12d2fa928a32840792e52f2ce47c4485eb02296b284794a2c29a93127a57ca39592fa54cb195128a4cc4a95d2460b6569370e2534419572722843d8a92cc23e4bcb91365742b50f0b950c4b85c9661c43d8ab27a4e899))))
(br 107
(br 130
(br 96
(k 7 21 0x5051b2560a315e9ea462e49513917214aa09075e449cb514d5644f519053a9a42848c952242047502fa3248c9c91a27a4bc6509c91a1943a991236634b893b1c42249e85b05a1143897d13e4dcaa94d58429a93844a36368aa9452ce5f4a19712d2564a89612764dca68b927ab68958892fa4ec9b94b24e5649c94d12b254a8a1629a55521)
(br 87
(k 5 15 0xa689d41c2b8911422ac5a88393e234368508f64f452899)
(k 8 29 0x28e57c9d95d25a1724983f85c97e4b49b91b14526c28cab27e295230b925a448236a49423d8a702e49f46c2e4ab1262848f0b9156544b09272d417e8395310e28c968ab5042ac515234bc25c47a162929a88dada15313e204378872fa4fc939370a348c4e53b25a1028d84081bd6d22d2f2e44d85344ba92194bc89d2ac3d86d48408325c8b126134c2897aee2249f89c97e1269392b24610e48cbb99928227c408b50e6514c69211224aca307d46c4bc4bc9f126b689197d1ec4d85c95615653861ca12349a89c8da8c84988b2724d4a29372ca5042e54727625ca98b10de1724f88313629c2e4ab21649c3d88d05597250cbe9591265aca39272162c4a893511a47aaa24616a408650ba24446c9391e2ad3d13208946c9e828d3d17e12aa688913946d231232aa10a44a5e146498588de14e9a8558a317296825ca30a705f2e52f2ce5f44894b4641729c92f4ec29c4aa4e42cc3)))
(br 140
(br 96
(k 8 19 0x13f08112246c2bc4b8bf2347b08126c37961046afa4f456925292a284096115a5b4a70578490e62949791348c8d97a09748c5285f2da59cb29530ca1cc56a8e153252488bd1122525a8b09362342b848a366182b85eaa615e4a42b54517a2529f8568b628a37a46594618a707d5045292614e1431ed2f2fa26c418a987d5048f1531452b4278a990215c24c4489714a2442b9a304f2a6408568bd26caf2f617b0712345a8a5102314af25e48c3b056a52b383e8b518c0ba48c9794f2a65a4a097a328c342c1c4266499474a43788510723430d2f085104628a515d20459c9093114a20c9c93328654d1b1295f4a093d1124f8ae94109e2149485728e2fc5788f0810fa4989f216146b684f89a1b4b9)
(br 98
(k 7 22 0x28697897a7e4e4249a111305e9564b94b12250c96a6a1562b89a8ad1b42e5690ca1cc0f6519131062e49d0b922620c890975146051b08d9432fcc993f0ab44c2ac970bf0852ac41a721f428cb916b2bc93856a5e9184488d2ca4b45a8ad10251c5c8568ab44d530a28ab48c5051b614284514ad42c49450c7b08710a48cb927a2465f84093619c5683da3654d07)
(br 97
(k 7 23 0x1f41575745aa464c4a789f28c9e88d89d1ec27c8d91226ab6816b4fcab2ca2748528e53c4f8712864f4a2953252224b497a2468583b825c852e4a98b52361464493d4bc46d2d04e9462ac3b9270ca4e43788317a52c4f8a71122148d0a30ab49491)
(br 95
(k 7 25 0x27c8384b4a31530a60a28e625c7127e44c5c84b8a641c5145b50c4c45cac256851b0a55c9312320424c4c50723c24628d432de58454d2907617ca4925092504ab8811ec4d841c92a8a1b4b787d25a0e244c9694154cb68b92846141ed2311a4c51b0bd01857748c2ee9190a484a096f13e49d2511a4c4ab0a28ad0de554929131562e49a93d0da0da172569352152325a5b44f96509f142235414e449c1423da4646cb5)
(br 92
(k 8 24 0xa384bc97236266284a51334b42951312f224ab08150c51c1bca52d61c44488124e4fc3c87f12e42c9293e11225c2f87f282204478e6063214c2a46116578478ad25a224b29530ad42c9309d20c4bc2f6ae98d214949412fa246214632ce0ba49843ada10a4e84988722c25eae93927c4bd2d28c2d418ccd96f04fa82ae89714724ca313942c52d450ca12638823c931bc4084b8932f442caf0b2a5e514bb86f2be33824d411744e46d0ae9161cc4995a1022664f8a320cb58978a995e9183a97d15a55cb5923102514ae8af0af2f420c6d49507)
(k 7 24 0x4085d12e49c9f84b17d4941454947b2929193312551c25ca48de25e2b883ada12525c8709d21425c630302504a2a463396f494cd98525a0ecb99532d222422c4d2ac51c55a362941ec5f04956b25d1308927e58c3887b09d50c8994e20e11e45897a365bc948a515a49c4b8ab0e64f8949130e61d43e89f1561e44085590a26a4788391210aab9490be29454ca709b27493))))))
(br 146
(br 131
(k 8 27 0xb93265acc186913b2c41cd4d05e92625cbfa8e57c4c85789f2042665c89912e458afac612e43857d4548c5080dc60c9f24c5787f0d228a918408d622c514732c65f8b089f3061025e8f60b1216514af93f31a3045787313e58ca69722649ea820af2964987b23c22c9196a14d27652cbf8872ae0dc879772be48cb92aa1349e9060c6978a289f2aa2a4a08b510e28218caaafa1722b849a9a2bc268be93d1611f4bf1622765689791e16a5047b28c1029790b08151427e5c88527c56840932172a08bd3140b92c4504c517a5ec5a88b42d6f0a31232c62d45894d17a1bd4701bc4f2fc568b52565dc4f93652c8796f26620d1b)
(br 133
(k 8 31 0x4c8b08559132724dc9195a30c40856961272484a48792825aca384b0a62642e88113650c3e90a628a91262bc2acb109326e514918812f425d290630ad50c8991e11e20c909670ee1bc488a90fe12e578b512a25e30c3d941272564488952ce20d5b0ad26c508919323284790f0de1f44a8a11524bc3f8b51325bd2b13711e2bc508be24625c48cc328630a318a689759c5348313e15a30a4298f0ea1f4548a114c25c9303695a288968b51c448d2b123116579720f22563f92309f214578750952046289909b25c50c8f0bd1f409b2bcb78734ac2048f12359c3183993e28a298378bd584898f616a2b2588991024182882895a1f4930932e4c1)
(br 135
(k 7 28 0x262266569570a615a499892ac3154116a17c3d8bf23644c4187113250c608be96118258c5489b0e61ec948810da56489860a6e28255d1b1375b4989430c10c153454b0627eaf825cbd4d41752f1555749689f8971821b440935264c316323c2ad5b)
(k 8 31 0x2b617d5853f2462c29696d04b97217e91a7254428c9dab21dc1ec1943789116a5596d0fe9a84aa7a0329611ecab26428c919354c419cb38770932f4458918de2d428cb906d1fc2ac9192e5684c85c8ca2c4568bf0ad48cc102e5232fc731671561dc1223baa25dc9988b14b4c463c6f0c12f52904b85151c2f8c10f64783f8a0a9a48c518a48ad94d286c099336e52c1ec51a720f6b084287750493837ade18159ca5a520be8a1214a2a46a3809e429622a4358a30ee5684b5231472b44d8a368c2ac10a3b94626d7b0a307b30c3b15730428d2b2fc1bc28d4717c3057711629a64c998a9156694c286096a50430d3507b3145c8a10fa4b49f04f8da4a48706d2464b5310a0a9a50c8f46c0ad2e44c44b97e1fc8d8c30ee60d131822bc9b94511e27ca685ca829092f))))
(br 131
(k 7 22 0xbd3145c88f15a1722aaac9232929782e4a357c4cc6f1451532f4930a697257d7d052a5e2b4aa97d59454c8314d4c42bc518950a21ec568652aa5885152330448cb509792eb789197d26c20422cbd10e17a2e45a93e16a4c85e91e2c45649b12a20c2e44fa9205d2e41e8650b92b4aa92615a2243288118a20cc142c5144e89198a23d3d04a8e63046296d0f21942b4bd0fa2d44789f14610a48cb91165bcbf09e93654d1b)
(k 8 22 0x2f49e8bb9462ac4e93b1835642fd2d13d5bc2f8992da14627256a6a132b2850d552c64cc9b887156295291392ae4786f07918527a14a37a824c41e5a12724d44086508164430d7d0793029183396a31e53c9b03d9463045a8b113615c988988de23c30d4129e5bc4f97e12f254525234a51b0851821cd5f14329e4dc9883ea820409266089d13230c628ab4ec4d43d8ab28630c6088114a97854d2f0e646c9aa528784d53949c2e424c449823225545549312a12abe8a68aa92f294ad897a461b4609722d4564918c1112629132b42826094516a2f549062a5e1b4569322922e4c30652aa4cc295392ca2865a8810ba1e4a09491321b5790ad9434bcc28a191e59cab91325630c23d494b50b)))))
(br 95
(br 130
(br 131
(k 8 27 0x47c8128657c93849d3d2a652427e3ea325b56113d534a083dab25bc4f54505ca762e8a98b911f204631620955145c8a31bc24d6b07b28a54d2b13327250ca98b12562cc498ae24e504588ca15e07d112a993e10a5ca42102153554932de4685649f98f32660cb49792da52458d610ba9d8432e64cca992b1a524c5c88b3543242bc8c926478aa8ae9634e54713924e1eca18a0aa64ac9983d8934f4e196b03f0dccba3612656c254c90da1368d856d3d5f4bc836b22236bf9210214733254908c9925558d095534378b105a9026345491a1490fa508932fe3044a96929a554589aa2a629a498d52e523)
(br 106
(k 8 31 0xa10190590f46086148c3051f4f4348710aa1d4588b512209a6852d10a2a24b8adab22724b4c697d2e45255d04a851ac61d442a4629c4b88f1221941ed1f0e22d4968ba5842b65256f14e4b4524b934a1d4b08c312627c998850c225cae9120f648ca388f2fe574a193915646c5c92d49c4f414d4e49389f0b651c4d254a4aaa27625463cb199d32a6b4428912ea6ecbe9a511224c4e55148c5c9552c23e824e9ead651cae8b9504156b59471864ec4bada2a650c618af94627ea3838a460fad08412ea8b8a682722255d0aa1242887348d4905e29cac9412361c4ce88514225c3289ca5a24447d8d0fa23eb692722e3048d1392464b46d)
(br 96
(k 7 25 0x51454d1b24613d48c571624a9590ea2144691f2425b4574a28518ba2bac689cafa29c12a9c92728a57cc49772d65041988909247c9194316a9ea322de232ae93910a2c4b6aae1172546503896d54cac945117544be89e95156caa91e15147cbf94710a5644787127248446a9a13e464b6ac204d0ca9e9212a24ecab09b24625c3a89509f28c46c8c926194b9)
(k 8 30 0x4680ad1b1426444486d256564ab9512829e89a896855946234b294113e8d97510a575492ee04d9862ac4f94746c4996623616650ac22429f89e8ca25c2362686313d48c4b93f2ee40829258cb094522e47cab9334f44e58510a3d89eb1a5a45652d06e53d5313d2722bcbfa9a112156a68932825dc3d91711a2844b93f24247c8f0574a12c24f49094d1172364a9461942848f1522b2a98af50c28c2698111e4fc4b88caba534b501ec91a9a58d492c43244094e054a7a8d9192ae5dc4989992b5349d91712e4fd6d0c955448c23224661aba13e9096d31a4b448d4d15d58455891a365184b51b23cb9))))
(br 140
(br 139
(k 8 30 0x959312722343d83993e28acc82b93902a2269889f9992c2144b692b28a2f44f91e11628cb90931bc23c54d39234ad1790932e4ad9532c610a468b548c4e454c8f2b652c31aae0be6486483e9a12e4c306057712ec49712fa2149a844ac26849690214b744b19274a42b49f8af24e4acc998528e56c968c32ae4e4b694111224427c5197a2c250c5849323c2b49518a10a28ca109312e272d08af0da5c852d5b0de4ac25d4128ecc8a58a3ab64589496315715d2309f08f25c948e61211265195b13e37625d292965e44785191614640824447aee55c2b93f15d2fa4084f481284254c318a3d85ca82a2a4a0478812549285924c4955b02ea7a539611531f43123d9452425a89e8de066066124a58712ce5149321e14e37890a4a114ad09096a314d08c63241cc9e9390fa4a41e88f2822724694628628a4a492926104448448c624a22440ac258c6284d1461d462c8d27c28c24cad2e4c1)
(br 145
(br 141
(k 7 17 0x3885249b0938f6d186f14158c525354f42f45f41ccbd604609794942ce9eb5a1811744d8b91422d57515b2866ec6099b28e27aa09272ae58d8d0508f6254d68b93162244589318226c6d11a17a4f42f5272f25d4b49632aea282c65e941494850a9a7a9886cd532ae6b49e96324a2e4ad)
(br 148
(k 6 19 0x348e28bd04b2b48f98f0692e41ecc14fc63c5993d2c6a493109350458da52aa234a996901c49317258c5e8ab102928490be1d41c4408ab0c22d4249bf12e30c2f8751eca09530ad22c46a8a28a64927)
(k 8 32 0x5bcae9350da664b89692925040bd58ca498109a24c488c1142928ad2264295307a1cc3e89fa7a282518972424c49398b1db0950ad22c369561d4408a994225c4d8b1a8215a3e83e9929c815a558d21562b9530692f4b90ab07324e568b52ba5c45e98d28225cc291a1021745c8572ae484598ab26a1162aa156ae84b1265ecab8b91774fd2526a56855aa63242b44a8c91021d42e8451366084aa822b62fa6088b0be46856a4ea289e89c86913f13f4e4c599f2664c49a84b2b44fc8d2ac368afaa61532de56aae2d41a49c9411825c85c8fa2ba64aea0a115aa991f0ce15a24c54ca127a122649251ec1cc850de15a5c82354526c6dd8d0812825e83d96a0930bd504b90ae51848966838468234a141c292a998211a5a88515d2e4b89351454945140f62455316a4993f2b4204518ad114514408ae9725e84093920e64860a82a185c89f89297255c4293908517a5588d28c278b32a662cc3)))
(br 148
(k 7 22 0x5691b2cc3995d0de204648a318649c4288d17217ca18929432eeaf89f93324e6149687910230ca99a511a28c5c8c92ac15a8d9a134a2acc788db1a51d3114b14b2de0f51b27a2f4d295d5a413e5ecb39413061ecc788f28a58ca1a4a4b88994324e514b591b11a0765844287511aa98a39432c2494a98b927c05751c649265d43d953574494429532acc1)
(k 8 26 0x6095346c4780422bc398da4a8a314e2849092613e259552ba0a1a8e09c7d0820ec578a71465e841c931ec039a8eb5a364fc9397731441c3987b1822684d85092646827c8d2ae2bc598a724a2854509c89328c3389b0da304b9046c599335b49f1252f4ae9572aa2baa994527aaf824d071464f42485989f304b083d89a28e2f8af08b29ca29921726345e8690f621416ca324a2345d0b30b918a6093f14657428c8d8ba21e4689297a14e989562ae49cbf96729e51c8791f2865dc9f8b90a725c469311466180da47c958af14e21451d5b2b43a8c94e42f849912664408c30348bb86d4fcab1862c2409492822662ba69436941292b08f64e444c730896649e8b596650ca592b49457ca38c3102226adb16286a28c589b1461cca385195356c16b524d696559c0e656abe55c4e54713928cab0a330c2246190a8d88794511e28e9292e15f46ca2947039a362acad86f13e51cad4c535))))
(br 144
(br 131
(k 7 27 0x48c5253d14d4c4ac96b2da1621622b4988790ca554554c532a55d2317a2d45384993e12648c9c88918c5981e49f324ac8629025ed530932465c9272ca4940952de4695b28217c3c8c516a0c522c3c8b31363045a94927a388810ad8ca5244097a17a5c898a9a2f6938988ea9189f51427c8f)
(br 141
(k 8 23 0x4584f9822c43a92d17a13e3e8a691a0ab0f61d43f935504c50e22045a83e9720f61cc8913917226c3887d102224a3044c96916c995a0ad1129a89304957d4d4524c95345c87d11a4289e8a7a9a4cc6f05590a3144f871112112518b5172618b19531812be62cbf8b55244f4c52b24d4968c0a8a2f25c8b78de918a995f22664c3044f43e8e63c88f2729886086f11e62c27c56957102b18428a0a72498bd17230c4e4a30c51462552313d2242f462b022d5170950458a3534608b528aa49b53463023e9392fe564898b90c90ca1444687b1824293522e68529)
(k 8 27 0xbe8be9531431b724e5ea8a2c5170bea7a30d6f159214564ab0ab52425c8d0af8c532ab7977554564494c108545ca2aae0bd4949ea822825142049724e4c4b788d256524aa8ab23c2aaa995f2ce28cb194f2a230ca09591275244f9af27e4eca288bb029481ed1747c0ca5681f5532522ac5894923e57cac93b17217292afa15748c6291a514648898ea5053905157d45c1724992e2acad8b7ab22cc1e4c114550422e9eaa6324aaada29e23c14655a264a4bb8b359448c949712da524a79572ca2cc4d95910230c5589494612e8b94123e9683d88905dd8124e4e49fa262a68f8b513e568b325a4c4648c5139514aba6a5343044ec4d4b695a2e54d1134944951705362c52456a5230d0f)))
(br 139
(br 97
(k 7 19 0xa08539226a8710b092e24c4a96a0d29c85aa625642451b05192a50523151224ba84490a1466285195228a5783d8bd2c41c448cbd2ea5045059109a2bc3686507f5842f51b0a34f498a521430bd28c97126224ac8aea460320f238abe4c42251b16a16a3e8588a70bc1e44288a4b4b9)
(br 61
(k 8 25 0x5190225a5485715e2443688515b19456c56d1b2ea2bc989422b65849491e15e6b4530c486d204988891fc1125e88125a0e25a9bb5142044f92a2366289197711e2f41cd6313528c2855b09a0ca9f8948ae13e29894a261fc56d1b2b423c548950fe3154118712346c9d89513123c9f8afab6588408399a509f46c9c93b3221e95128a13424d950fa13e4f4a88a21e427d41162114c115f03ea4657c5a929139684b69612b6c489f9451125848dad63125459f1a110425c57d2322656c44da11442c4544511b45f41b52350448d310918e25e41c4570b61045f163065144898b1a7e17c448712c233298a6a0be3585a86d12c0e6af89712a624c18adb4250d270b18c11cc9e9830792fa5054325a18c9f17d4ecd5)
(k 8 19 0x8505ca460e2499462829883e93f07128c6293e10a2bc3f8da06d4c49196211b11e4a5312fa62414523093694b18bd2b40bd58ca307310c368a705f4fc4c49f1311c422c8935422c4f8d52c6ad82d47118a2bc3684f9292b4cd88b05e0c6b184088a13ea08228932465e89496227e2c62b8712964eca196b09649cd51131464792e02f97a51851926314508b109f97a6a8ae89a246368b3a3612698827c3d0931b4ad0812622c4139230ba12d5b5e41c44f89e816848afa4ec328732a2bb94114b44c5b33613eb183e8ea1126a82f08a2c4c1)))
(br 131
(br 71
(k 3 6 0x60c5e8a12b6096b9963)
(br 89
(k 5 13 0x9313e0ea3ca3649c57849d1b2f41b9552ee18cae93f)
(br 145
(k 7 23 0x27a1c4a484b29a1a4488c10852c42e4bd06f1fc1a4a91b32be8d8408ae2d4568a094525c578244534ae8ad0da3983d3542c47f14520426d1b0c2102244af0b12a44285892e3d8ac9410ae518568632ba9885c91b06318214ca09450fe2b5790d229a29aa2885332958a6951266b3818d491c49303da7a2b539)
(k 8 24 0x4cc28e6a92617a2b4a493e29227cb186d15a5c8999733125258f1554c46252b13322c2ae5c9461622c24f8691162b43db4209f2e44d88b0d25543d8de1261a4731a14fc142be85a8c1584568b0a7a0a6398498a2126329992ae4c5d1050ac29c85c8398933547f0b089b5645a93f05b27e4e4178695f495852c9f85724cb199b25622cc99316b42e4b10b905d2c26a8ad27a4e5890731262bc5a8a62c63789605b58324c4ad630ba6a8bd07f28d410b91a113d1fc5e9551795f43555913e27e58c4b2824e53b15aa296f05ea8e8d80ce5c85cafa5544fcae97d23e63cd52ae12aa28b096a2c64d83f9462aa99a765dcb791b17357d4d))))
(br 135
(k 8 24 0xfe2c29a9290fa61836ae64b45045388b1561721569f90a4b49595706d23c4a53518a2bd4d0aca9a448162428da574968d791e988b195a27e26aa3a2626a564a38530c319327c989771164d4d507f20451c7313547c8992d11e2b4971311314d43d93f50c998a492916a4b4b99312ce4ac535932661312822e4478ad11625495a9aa58a946c322a684f292292dd9a523628e9898716b47cc792b061a7e2864b9570fe2da9887b2362864795911b5d457a822258514109f29a2d45898112e2b499a8e6095b)
(br 86
(k 8 26 0x919632722d4968a112322c44848c7328e9a89495b584478919260dc64d271394c448ce59a31625b49c8972526144989da7e27e5bc2786f2c20f608a9f89aab226a9886927223c4a86d252558989260f6b589f9820ab4e494a46c789d9292ea28cb693917246c5e8e20ab694609850ae1a43b18f3466244b85b15748c9f9851dc2ae918afa7e25cbbac609cafa5594b25a49cab93f0aea465645093f11225c93ade28c4a48f0b146cb309316622d7b44c3049893e1814a4b396f09f51c5f4d5123694ab8afa624b54d09491b1ec598972ae2e4a288f29a27d1f)
(br 141
(k 8 29 0x95a8215f6054906d0f22041e92d0a25845e8a318a0254c35254128a4b4988f62fa448b516b2e54d0c69992925d4b088b2ae24c6d1464b49e8a92b61ec3287d1422f5851354e42b6af93330624ce19433022245ad4d564224c0a8e0a6a66d2975302282a49432f26342665d5674f45656f17d2b22153914d1c451c39a5a272a28a68a6ade98a461121263da261464c48f1351352ac588bd03da6aaf9a10c55349680ba3da6a22c4a82731e0dc3e99b5f427c710a124c53428c9b28268ca298d48c47823d3551c5b5312cc2c6af92307d28c628810e2224504b9055a823284a9620a1b0aa396f23eb685c8ab0f45a9820c30bd1f41e53d2862d5232961664996113d304615411592c459cb913d63412a3e99f2864cc5c93e4c42be9192b286644999450a25f48f96716a52c29247cc18ab58c5194526624c2f93127c354388b916a2ccb398609e1755953529)
(k 8 29 0x1266a8318608a31260965dc609572fa9f8fa0964583da624d456c3549512e314488a91753b0c10ae9722e90a2cc27a152bba96296a395127258c59a5218f4c46f04f0d50bd88b354a18fa58c3984da724d55d2522f2a884e4d54f459a461820893144a865174284d52622ccab01eca10d548d3d152244618c12aa0f65a8b30c34a4628851345749f8b0a6ab684a9620a59129a9272ae4fc4989b0b125c518d38a912e918a4ade2c22e55114b246948b32f41365583f0ba1ec2f86f0ce1dc3887f16a3543e8559221e45f4951391565444487d24c4b855902172c69910974a45f53d1292cc5f4a11b42e4c7855d492725b4b093335448c931235f43545b1669681f4ae94914655cad96b2cc9886f0f64fc8f)))))))))
(br 130
(br 154
(k 5 17 0x538c98750c252c9391225c548b1121264968830da48c0ec968972ba2a4339212cc9c96d)
(br 92
(k 7 23 0x11f2361aa4b4548fe55417d3913f464a18448ab90e97828d492322882f8e212d1fc6513e23e2786aa8213627c1a81d30a45c938712424e48c83d0ca1d4be88312629a4a98207f3048cada12128a8f91712128c5251929c29cb31211463545b44657d22e15c4196724e3e92d12d0968f84da4627497)
(k 8 27 0x1232820994e46a8a713f504ae90b524ac86aa5a08d966a496d4bc46d610ce49c8b84b8832ae04aa3e25c449aa4b4a715619c4f891a362d4938a795313e2549c9512464fcaf87f2cc48d3b02cca747ca29c52aa504b897b2ae4fcae93916a2ac93891a3645d2f1230d529d4315e9e823e3542beb58f64dca72fa1125786f0c927c4986d2b20e6918919360b32545714146c29cab16a9e88d304099166a492a90822e5392a4282729e8330ae6b4ce94131a22429d430b346c29d6d0921d454d5d30442893ac21829781fcad9531ec9d0fa8c83549e96d4fcbf96f29e2929d8490c60ecb0891a322bc978a91191cc25e8ca2e26e968ab23627ca3)))
(br 140
(br 87
(k 6 16 0x6089a0dcb5897a824d48783989f314558a2a4a20c1d4b304bc8116643cd084926a3244393113a2343d94e9492d)
(br 96
(k 8 24 0x652fa1f4498d097a62ca287528e48c1229783a8fa2e448c932cc2244987d1dc5a85394611f1cc1f4b924a43c978b50ee4a81dc7d21e47c9787510a2ac378bd28e0fa4198b24625c5a9020fa246559360de54c6490f17a26cb094522624cbeada1265144292324a1745a8b90de8d85183f9664fc4884d28a2ac5e84b9368585aca48833425385392621429c6511f26c2f4b50bd1d449c7f13f12729d7d09b1342c29392f2e416a5ea8a09b2f50f07307d1fd1b11b17a5184d9569485191a07a2d41122b97a42c8b84910216a468a31562e49f)
(k 8 34 0x3e826c3ea1e14e9388325e1fc45d5b25c27e5586a0f626c4b8731061bca38be46d2500672ac970f6928a72f437ada1291725392614417a539120ab495390b90fa2252312214e4a84d2a63249890a4b426cb50918f64682fa7a0c521c634b30e21bc5c93a0449564a5250be2749c93112a29c9f09f1294fc8794f25e2349693d2d24c4918c916a2754309784e8be2553f2fa2aca28b908b9722ad2505c8ab28a6dc489694fc890b92724a44686b1221eca093d1564d42c88912525497a461564bc7703ea4628a2465ca724d89ca9e2c29882149d2725ac4994721648c408b90854bca7a8612345c3793106f18c48c771cc2141392e45f4fc9f0b907b31444a3628a2040f22f8cf8d22044d8890e22d44a822e5e9434fc9c87f1023e97227e4b49788116a4f4488751122149a88d27c1dcab25ca3)))
(br 146
(br 133
(k 8 27 0x3c83e82e4811122f45a8852824f982182488b10ee2a42249925a1742648704d8fe6a84ca5e060a9a5b4b90ee5dc2e8de1525184d9390a92cc2796f48c07e5989b2da5dc878c10de32852c9bade1564dc9930a27c2c50f1121665acc110f26c4184ca860a60fc339430ab1828788307645c3b9aa2722244d9464b8598b11522ac0fa3f97228aab8298de0fc14c8725e16a388d516728c56c608ca1575347714d2241465c8ba4a84c8c28ca5782b6564908eecb825ca3096b0837a5a1b42ad730a326c5a84f8449564c851473156598214ab17a2445aa1e2bcc5)
(br 135
(k 8 25 0x4fc534b92fa50ca39352825645a89110613f13f2f4a08930a25382e9622fe298830890fa6289113e2a48509496d28e534b90ca9886289a0972f47b062a9a4c82656d2629681944496b4bc9a8911261aad98bd2521ec588af156bb825e564b927ca093525220c1f4651622444982c8892ae24441844afe558af0f636821c674970a72ac2e47f0c627c4c8a90f61e44487d214214712624d8534628b528e4b44c8890fa4d8a946c2525c92f02589b2f4248830f22644f89322e0ca4087125e6342693103ea6e244418990f227c49ada2ac45cb929c1f46d09b16a2e44185915e2654d11260815c558b916d27e4c4ab97351c388a92ba4d8d50ba2242251709919495)
(br 137
(k 8 28 0x17a2cc4c9172b655c4a4b9544628a72da4f41fc2da3fa8e9c9210c11aaa5891a5a14e4d52712950c25d3b1392f265c9e825cab85b0f2538b11522d428cab1790a763c5a8ab2e4b68448de6cc55d472feb08770bea722e52305ca72264c50a72465dca490e22ea889da620672ac6a8c53164c4538a30e29a85ca4232659a7e15f4d460a362b64b45a8b112e2e41ed2311755c21495262136bf8c516627e2969488331a1fcab8b932a608195355b44a4530b946d1f)
(br 170
(k 1 0 0x0)
(br 141
(k 7 21 0x948a08b347c4a48fa6a166a388909b48c968ab0c11622a46f077166264670632e41f517026d4129a6158f2f622461491966292b39470890ca9a8a68f22fe3183692d29a5c828d7d4a41125ca2e3f85985494b10a2cc9b2f45bc5494b1124d4bd9172ee56c47c9a9669e89886f0d22041b4b913219c3b8850e228c5485e96a1449693518a1f45f4890c145c9f)
(k 8 31 0x574972821d42696d0f61024284bc4494e1c42c253a7e1ec2b2329820caa097a24c488214652a44e40f25eb42514a30651462b8304655d44a4af04120c102329321aa5a8bb95912227ca289901e4388a35844199932a6444b9892ce574ac95129c9c90224ca38264a8939282538836142693115e9685a8105612144c98a25a1945e8c11b44a82044a8c10810f42886517d484604a299330a50d592820ca9a89fa52539474f40ca5c85c8fe918978684a312f314c29450e62042782f2ce4b86b112254488449521b42d8588ca20c2e46a89326a16c9f0f63048f89927a2bc53161057da10e65e4b197d29c9e939204a18a315b2a29a921091504205290a720c2249f056d610fa53ab21aa4a8b084d2bc58896926252989472462d477))))))
(k 8 26 0x1351430c153c3989d42caf8518ce2923785c8fe136ab85cca32da1b44ea720ae2726293218a4385b4b90e619c9a8872cc50ca6912166578a193929c254448f62163049a851a8a3b8518c145c1828995328213e3996b26a3142fa8ba722ac5994d4f42266093547c16648c4498a1f428cb90c14a44093514f554a993714e47c3da5e27245c5c93d25a53531053953286262aa84d8a689e27cb93044e8613021cc62a1e1661411dc448559454bc9a88116a628712ee166bc85a8fa0fe4bcb793548c3028f96f4f43783b93d0e66089784da46988428429361cc6097206d26c9883e9662e44492f27d1b)))))))),
(br 97
(br 130
(br 134
(br 109
(k 1 0 0x0)
(br 101
(br 103
(k 6 15 0x111286329611332d45f89b0830ba558d112e2422ac8d0953042c2275112bc2342bd4356426e5654d28a4e50b)
(br 96
(k 6 22 0x995f52f5ac8889530a544338318329325386d10613221caf07f2ac2224a96a0772bc8d13629620c1d8850ba57ca989711a8f826c7f24c2bc8f8e203329c5a8b3a3e4f4c08670ee25c5791d0d22acc9055883214b9)
(k 8 24 0x14e2965a82fc5b8610e2324b52961cccc8852721920fe5f94e10aaca9a1215352f07b10c484ab1720e21dca90ac8fe0654ec8bab631abb8992322a29497112f12f56d0b15b52c9701dc7b11a24cbb8412d454831936464b983f87d6144bd5318d0aa5648c94e46c2d53312f2ac4cc5497e888444a929a2643b97d111254534c92b21f4af047c7f0714bc9d152564428288970fea896f05dc65264af09e8ca464690888ca2d897a1604f1c55f0710b71d57103493a908889561612224849994b2545586714e0cca68971932643b93d1612dc2899207b4641ec532da1dc4a52f1614849e96a29a4e4ac9725980a61dc7d2b60fa3f932106a68358da2c2438a713624c1fc5109921425c8d1294bc5f84bc972e4d1)))
(br 107
(k 8 25 0x24837aa21d4b397d1394dc4e89f17220c559550a70d106f2c44498f2e62451134e2224d8bf0b12acaf8538911744f89d0952e419c9f8b51564c8afab61622d4608ab0de274298b91a21324f94d27a97a7625ea5827d3f2be274a786f17e33c688b92962cd590c15fc1122cc991720cc5a8cf13a1320e49105ca763788fb0a0b316ac98e227633c5389d0de5644892f15652c9e8f60b15345a98114d3445345f94f445670494642444c877296222598b912a26c468b528a608a683f9323aa3613214e608772a61ec4ed6729e5fc5c89d19e2cc93)
(br 104
(k 8 26 0x8709129a2762e8870911d4888599521441596e1669b84b97229a1592da684949220ac4396e1bc25cb913e1442b8a92be4282142fcb72cd330b742c193194b329a1bd2f0b915215c2e53b0b34bc859532be9f82a25ba9a4844b85d0a24dc9791113e2a48d04b88d96222888a3e27c46846ac64ccaf92f0b946425ca92a2ad82bd1133c2b65343e86511a57c369b134a8d92d28a4bc909512240d2194498ba0de2285113e1268d8498b942c4d8978930a24684292e608538730b31bb13f2a627cb32425383289f20d430654cc21c4905b2669b8448a753428a598c146c4a45ba1626c1364188912e2b85393b4bc99)
(br 103
(k 6 23 0x1c519252144af9590b60665a8832422d6a89390ea54c2e29986d23a5749497725a4f4a293f2be564b08b5085106a19732c654cbf0ab354858c1)
(br 95
(k 7 21 0x9a0ea09a468f627c2cc162a68c915e8892a2742c5370910832e2889120de46c9d96a1066844f92e2a25648888ba8646cd50d52e44ec8e97329e34614c8326e5fc5993d4fc3241d89b1562d49b91b0ce144998b113a2cc6d0b09aa29a888a913a1758501064ba762d44e96b16c4ed9307f0ac2193314d27ebd8a687653cb98a6afe0b2358b3059a225b51b1432e4b7)
(br 74
(k 6 20 0x16a2c43885aaa215e3296b0713240da1f4648b515e888fe2ac2650b2ccb386f07125c3b84c94e07f07b50cb789116a1063289990e599670832bc5bc970ee29c469170de6093b09735432475)
(br 153
(k 7 26 0xb10c39734bc4994d2dc5a86705b9064382d87b0ea3b84193e1069088888e23e9b89797357c544ada9e2225785b93614e2657b0a729e9c85354f42c2644f9565981ec4f94e24c2dc992725ec1952f2164ec2e4ab0b326c5884f96a234c11371bc224d5)
(br 141
(k 7 27 0x5584192d28a4e4b896116a1ec588a78b72741fc9b13224c5f4771393041fd432cc16c1322d8b913a5349e89322e26c0f96e29eb7832b2e2b2bf87b09922453d4311a1625593b29c1263face09121458911132305370c10fc1f45dd192764b49ea3e0992cccc98308946426e649221122643688d3044d93e0d53046f)
(k 8 26 0x28614325eb68222c3a864741c53956c264471395fca986b05b1ec4444fa6e15b4449b96a126af83d95309e2bc8312f0b58e2654a29a93325648c92912920d431834dd4b12f09950c50ca59064f48e95f26e16e9c9532142644989d16e5bc2dd3f2f61fc578978b10ac1d9af0b71ec2bc8302d27c9b94e08350cb91565981368592e4bc3591f2726a93b03282dd2f27e4dcc9a16286bd89c9922b6b187b0b2a86534c091d27a4bca291926e26e29c3887710e27c6b0f624d4b17d54c20cb9065124b311129a5948e8990f657c4f8471262e49b13d4ec0ce599561562dcd511f1bc2bc4c8b10de2dc9d96a234c1))))))))))
(br 106
(k 6 28 0x50c970ba6143e9111b618ccb47c1d8531564bc3789f09b1724cc9e86f2362364f97e1dc3594f2e64dc5449087d2c25648e92d2724bc9eab60db2b22f45baaa29a9e86f1562bc7b27e30467923)
(br 140
(br 109
(k 1 0 0x0)
(br 101
(k 8 21 0x51452cc28445a95dc3a941274608a9aa22829c8a18a531a604b594164c58cbe95531e574a78a1a8a5ac5595126e9e89ea5e23e5855f050d45274a88a9a6e4f49c94f35e29cb592f56c294a2b4225e0cac28cf47447c5749ea6e5fca289313d50c9c8afa9e2e42e4bf0872a697897a525541c428a8895317e53caa8a533c449392424e88f8514b313c8b96e998a08ad9374f447d532aa674889615b46a423e5e55354450c33097a66558d4b3a06964c9d1435142bc8fb1a2968e8539ae23e3a8b72342e2c68871362fc558a716e2d45c84d1922822e8d12da224274a527a3051b)
(br 142
(k 2 2 0x4bc2e4c1)
(br 61
(k 6 20 0xada362ac50c1c444a2216a3e921272214648a512454c9195b5442f4c111b1d4444489331564a84b8d729c46cb70bf2be9e8af8ca2fa4e92f)
(k 8 27 0x5b860a8a214be9790e25448f81c4529720d150cb595f19260899a5e2bca091f0b2a96949514f41acd706087a4a49b0a58978d64841d86f23e5c8fa5b46346b8a72345e81ac5d2b60ba4893a17252d5305acb91ac9e951302244b68d12962f5370a1a465b4bf09d2a213446842a525045e96d15d2a62445e96d1c42fc2da5f8e2a285f8a093a16526d292969b852c712bc1746509b15c2244e94e2ba6085e96d11a136948a70e654cd744413f5acc195b2dca985ba7226c6497b1ae2f420cada224bd610bd0bd2822724a52309d20c850ea2be5c4b728a09d2be5bb0a16e50d770bd2beb684448522427435c832942d4570528ae608528c123434653cb917e9e82fd2314f5b4a992f2be6882b8c128254c4693d28667a3617e4fc4a95d2a61ae418b911a5149e94b25e2d633c97a662bcab)))))
(br 151
(k 1 0 0x0)
(br 143
(k 8 23 0x445670630a927a1f49093359c53c8894a276ad825d6b14a5c94332c4f8770b74fc30456c141614952c22fccb26aaa8752a2a98528ad858a221726093513e14d3b27a242444969351b48e9832be6b82749e961143514255292b62d65c99614c57cb717e1ae4d9660b718254cb3911504c282cc9e8b732ca19854a49f8892b6276a8a9616b59ca697d16e50c644a195116e274be871122c293527e4c88887d14a0a9a22aa93d1555ac389ae196304992be282444bf112684ad93546c5442dc9687d4a42d6a19664dc535350af3022445c9b728a57cc794d276a98a092916e3684d8b71bc29a2e54128a2542cd2d0fa19446a3608aad86094d4fc4f48909711b4a4658a894e4b4a514329a6144693733a56c9aa6612e1b4254548992822e8492c25541cc8d0aa654555450fa182948ae9451951111111a4ccc283926a29a3785d2521f45ba42688db)
(k 8 33 0x27614a1f43292d11a2ac3989117a2d44ea3607f17e27d4d25a4d46d21609f46c9927e54c4f5230b188d1325051114a584859230ea4a95f23a276908b0afa1a2949511414e4a58379720a686f3451b0a50e6214599721643886501b244b58a70532d63588d12e13e4d81fabe04e33953053a361d84f8b51626783984fa362e4bf87f02e0fc9517f15533cb989950c4f45c95314e544a589753c27a4d8d14fcc102550b28652c529662344c8ab04494a2e55514e659ae2bd37))))))
(br 134
(br 140
(br 136
(k 8 24 0x9790e54c5789fa2e2fc9b91f06b0a2608b888b92f56c5f8a8a7e16abd8b32aa1042cca98b74a43148f8ae05120c7105ba5256caf04fc832cc338418b31ec630b2a525ecc108311a5c4388970572dc2ca614bd86915298945272629a225225e9891f0394fcad8489660bf4c5710c55f452ca912a28a6085aaa265a860cb18a21d4b5ac2345b89496a2144e86f11f20c14e3d97e17e2685997d2622bcb383f0a244897a2e16a5485ad710b5134438b731432cd70b3185314548c13453304888725c5398323a1ec62898a6607b4ccb308d3049b09d16a574a789b13e17eb38332a23042886f13725cbe8a933c32619859aa22fc33d6708553c9f8d72ac1041ed2d14f15c6293728a0b320c6294516e9c98317f25e2dca7a620bf1a25dd3159c15c4189f25e608274ab33d1b)
(k 8 28 0xa7059a9627e2e650c979a1292d195537a14429c8512f4cc5c9960f6358ab1550925741957d13e2cc3e87b15d254a98b72ce196a88a89a235c35982286c48a18d29482cc68d3116a659bd13e2fc2889d1021291c5170cb174c286590a1ac55ae216ead89b11214b2da5144a55117e624b887f25e6589794b292514a8ab6196d88894742043245c8b3304a39212c25546897726250d3902392f2e210cd098f34626c2e93732cb597d2c265ca78bf2ce1d49c95b1a26791b))
(br 109
(k 1 0 0x0)
(br 150
(br 136
(br 104
(k 7 23 0xe2514658691662a64ec4982b12f16621c38a9635c658411064c810216b2a2b2228c50d72343483b2263292e11a54826e9d8572262cc4f83b1364b85b0a221c26483077204369830de2347d046932314890cb28698844c991626785d)
(br 70
(k 6 17 0xfe0c5614378714fc2dd2f0ee136558a909b27c27c3f86f4c4588c286f13e54c898710e646c548512626b889a9e0f635c8913112e27e9d97e0bb996c294f0de2fcaf)
(br 73
(k 6 24 0x1c8fa5b4aa9130f633c3484c8951527145984a8fa1a4b529e2f25f8548e21524893111227c1c45994e17e1ecb10de26253c9d9672261629f88917e5dcc90b70e2578418bf26c54c4fd3b35c324d5)
(br 95
(k 6 21 0xf69d82d87b27e5e5772e22ac898351771926942985d0ce6145589f0ac2188911333c2acd51432bc6c5311a14dc2542bc811222a4cb08b922224658b119e2291b05d122254b3)
(br 152
(k 5 16 0x1960cb244d494f10e52cc919e2ac6a8950c90ac314b50972c46b8a9)
(br 83
(k 6 26 0x369592da514599852ee6585d13e1f454ac22bc388b10a22dc2c42c4951ec1c48329e05995b1946483298ab08328fa2545e54f11356431483065154990a92244fc6f13615b25cd7)
(k 8 25 0x2968989b0de2245496b13f1dc4f84da6e4bc5784f81c49f25c5fcb71291fc448a1b0a1ac4d82796a2162d58304fa864185b90e54c19ca1a260832d47b07f46c44c3d93712a544ab09f0996bccf113216579663544fc5782983f93226e5496d17d1663b8af30a07d2642696d0ae2192e28645c9d96f15e5a85aaee16a5589789f89fa5e4c9851062ac1845a87330a1325584b98a27812e9f9321325a96f5f42447f0ba3544bc3f85718a2bca9194071264418a90822fe5784c9662fe55ac23d84ed2f27e27e24a9793b2a2b0816ade2bc9509902d2c25a8a923650c5cd371af21c254b31612accf05a89e5bc5b87d1022a49b32c10b56d2f10625e5a85ab0a086449530b11fc20d1b13616a4f8658b516227c598890ee26cbf96b0cb1ed3f0de6b83882cd132648d9170de33c358d71563554f)))))))
(br 152
(k 4 9 0x2346484fd592e233c5b96528e56ccb)
(br 91
(k 6 18 0x949aa1ac4189da2e53c1eca713609125cb913f31425250c97544c28a196628658856cb392e614358830de27c4696b2fe4e42353f16a3150b04bab66891b)
(br 88
(k 5 14 0x4a83f9ae0c644c971174ec5c58913f26cbe9652861a22cd2914e3245c8bf)
(br 104
(k 4 14 0xa74a4cb25cb589f28626c8d90b0de2cc5f8b9)
(br 146
(k 5 14 0xa58a5ac2ac9962cc8d9432764bc9f9490ad9322e43799530a2249f9221025f871)
(k 8 28 0x15b0b9a5ea4a16614a293d2962b26b9652a651cbe96710253c9b91723e26c5388ba7603b8950a659992194c882acc94fc5c8b50c9234c289b042d9310b1a152d3f17e26c578ab07d2d5612ca23464d913120bf1f5392ba292ca851172615291730c935e5cc978932de5dc5a89fa52b09390ad94b5847717123425d852ce5fc276b097e8b9962522fc628b9166a88584cb50c0991611f50b2f251c4988732cb894f26e50c4f8831660ac9320d4cb2864dca786f082234b509a2244a53912a1025f99e048a164c91746c15932c6112a26c288b9292276132ac89d97261cca94f00e224346b386728e65432d3b17e53c5dd7f6bc1b43310b684d48579a92c21bca789f1562fc752448d832d594e42a6658b95441fc6582e4559224ecb692f4fc8f86f13e2bcca94f17e1922fc9b94ec98584c945c27e9495927246c2888928e3d84fc9e94f112ac95117e324810bf10e2bc3789f29226c2689533cd5)))))))
(br 155
(br 136
(br 104
(k 6 16 0x9723615c5789f2b61c46089909f92e56c2b86f23629a92983092b588daaa63c438cf21614e12ea68cf2523053b)
(br 95
(k 6 14 0x2ccb591d0de5348516b2ac53454d312ce998cb1430cb54c970b6ad6678244b319e53ccd9432f632c419671674c4a2a360c52246794515e5ed3b)
(k 8 32 0x2a45989b18a27e2cc5a90b2363f97f2de09fb0a5487e122468b10773242441222169f8ca3f94d12a4eccc9564c418c5591227ed78858b597b28a68c929672e650d3f2c654c9995b2964ec4a91b04496a2cd1f2dec18244cb2b64c447cb51621781f47705495928a59d6b23610a2642d91b42c2cc952444d93b1066444693116a4f85ccc9156534999632aa4c4ad95305993e448a910650c27d1b2262549d8c79361326582d64b9662651f09735447cb111f2343156f5b41fc63c1fd972363b88313613e9d89faa610e63c8929c05aad6899631065ccdd8c92b62a2858491fcd192505e54c9994b53c12e2c8a7112276628ad8ee53cc195e2765ac3b89b1bc25c4c8d790268c5888513e21c2ac8316a10ac18890de6785a8991822764f85a8a707e2ad6b2622d65995b04c99e8d8588ce0fe1bd130b515665855b3e08946d7f0970975ad1f16b236a793f13b54c2d42ac9f4ccd7)))
(k 8 21 0x4fccc93b14314333ca88469a24e4cb0d50da54c4294f136344a893919ea6864a621aa4c583065992608988c11a23785989f1ae2e46595325227222465a6635432c8d97e2da5a85351b5245ad3f0ab33c2d6564a48a24b86591b2fa9d84ed6b4851d1452b252c2fc914945445ac558b9204564a88ba0a6589490b9196a68174972640e42e4c12d416b634a694b25ca493911a2c44189b13e2144b0830ab16a6a8de166564244812d68d86591b3242bcb898a2721fc5a858a4a53414c9f0c122429255a362f6a79ae3450b))
(br 165
(br 100
(br 133
(k 4 13 0xbb9931121bc9f95b0c15248e91b106254b38d5)
(k 8 32 0x9d89312221c5989d12e5643a93d04f85497e3144b93b2aa2d5b92da56ca392f2b253cb588108308a4a44d27a2228e96e23e2225f94328e4bcad97329e4f4ac8ba524534aa92a27a12c2a44f0a93144485ba9e38846cbf2ac4fc4089735414420cb317e524ac91d2be51c3a8ab1dc20c9f8631914a4a789516a2acac93d29246c4451d2762046a9320494c4a29671313146a95f0ea4f4ac94944c4fc6a87d2ee4f44489528a4bc3b9131321c51708989527e534d197f4a4a494528e286888b72361ecc1159054a7e53432a5e44cbc96d2ce64c5399b04f54cad827aee1dc9994731e12f535551472665789f8575294bc8d94d4c42c2b3a76182535170979175854506a8c14bd49032aba5accc9592525145791b29a8e8b591d2ca514bc91b2b6534aa97131e51c9d9314f42fe4a5610a26055f06056b4f4a993b1822c2a6a3e0af4442bd2919d25c989492fccb))
(br 95
(k 8 24 0x106889530c51544f86f2be51c6b93b1432525349d9472e654c8995f5dc9e85343142d0c64a5110cb10c2ad8d07d274444512be0e49e86d4fc245630a18972e6355112be53c4e93b56424585088a862229f84453f2869293d28a07b16e4946589d1622d45c83d8da35457a864ccaf93b535170a193f09d5c5110da2224b94527a448bf91113f59c4e8b911229a6a8652fa4f46b97330a29a4b95929e8e88880d218c850f61f5111522264e95f14458841a52254b08474630f62225894527a5845595f19444c5baaa12a5a8752cc4ec8b94516e10c5c8511661b42e8752be6148e8cb28e4f4475251aa8d88ea9205b9362343d8cb1aa53c558d396a8896113f54c4454704911a8982891346c534750af6142e5512be2c531)
(br 90
(k 8 34 0x12f0a192f0e25982786530441859ac28895f1332d68f859ada4ec2b69993f12e20c3d93b47420d1727a23e8d8b707e35413c00c9796d34e64c988932e22ad7307e1ec9d9471812aa51cb894d28a524a899b2eead8b9a2602f65c4ec9728a51d172ce15c5b88e88887528a4c52f28e46c2b84fc9497b2ce18cb594d07ee18572dd7f0d52868f8d191757c4a58511f4f4514bb8c10d554412e3ba22234b694923a4f43553116130a254b32bccb15935e4c455a9e10e32c3b91f11f2dc9d91b26c10e279d72762dc57b06226378599431aa4c48893e11f534a39592e212c4949f29e23a979490de46cb093135c1c411325c449296bc8116d1562cca293d13e524c189b1126091b0974c4b9)
(k 8 28 0x12f2e627c5387b08132c8993b11253d591255442656104fd7313ca294d2c213e4d8a72aa2549d96722610aa785914727e4ec4185723621c4fc2b28a3288944427d310b309932c4a913172948c104fa362fa929512aa4c43d8c8996c2821ccb13e42d9b013c5d2e43d865132234449aa2b64fc444a930a27c9e889085ab25ac949ae53c4cc4b2261f86a93b2164bc4751b0a71ec534d71bc314274cb2be534d391b13e4bc44a2e1222c28884bab22048b931132226628c129e224af))))
(br 170
(br 104
(k 5 15 0x22215e6597f0ce54cb196b23629ccc8b912222436933)
(br 92
(k 4 8 0x4a49789d81fcd542c9c9131622dc97)
(br 95
(k 7 30 0x19e41a22524c28911623540652f650c1d92e9d8af29232c5b2425e459cc90960b9aee949790e6524be947097614b6843326a98419492be3544ed5353413a88956252b58a68a999eb186a8c91b4444770328f64489f0b7222224b5b6e0d38a616d3b19e764dba7e27e27e67892af68989fa9e29a99850d113421b4af9492c64ccb30bc8b320d1b)
(br 88
(k 5 13 0x42cb307b16621c4e88d2b25b457a221665588593625253885)
(k 8 29 0x929492421c4a685912a304cb23e03d92e27e4a8d789e5344389d32c558c2ab605a8595316146c37a22185444299611aa898278820f64493d09712f2fe5b8872662ac1f45dd292924e4908811211b4a6850c9713413c590f62529e99616e4f89e9731661dc3789f2541964a4bfac21dc9ea3e13f32c4fd1f0de56d1309f8f64e84a4911293559909e8af0ca1a440893156658b713e46c6a98212244992216244bd9452c654c2cd4327e304a693323627e9d9515b430457c9993d25e4ec25c4a9812da514a486d27e609962228d88893a224a70b7252a781c4c90c968cbb8ab23647cc291a0cb2be24cb591b04f1b4a79251823486f13e2dc2288d1120d532c7b26c12f07b4fcb3a7612ca78b32362a4a989f444b69132be524999ae032c2d12a9d9490e2222349332164bca191b1613544eb5e2cc208b3a9a222378b5a9e4f459c890b2234cf)))))
(k 8 27 0x4fd67266524a99650ee949590da4c45996329a56c4f4a294927e8989fa5e266bf91f32c2b6658b14744a54f11d31453d1b0b32242762b20934ec9c9aab393d166948acada5fc9882aa9a29a8b89fa9226659d251852665b45994d54c534a294919e4ec5994746c252bf95116a3243795931a524a389b3464ecbb8cf2a64fd631ae24a45d4f09996e8f854498a522cc468b12368997e0ea3044bc305390ab4fca29960ab32c9513f4ec2ad670c153c1dc60a2627e44c890b346d0b)))))))
(br 136
(br 140
(br 109
(k 1 0 0x0)
(br 142
(k 7 26 0x15b0e2b597e1bf34e5f9661664394f23e5142b6b58f62fe41856d2326c574a092f29e4dc4d0b59665385489317e51c978a9a96658a89372fa4bc8f92510e29c62b021712f4c98f228a4dccf092a9633c6315328a4dc970cb2dc33ce912319e16648d370cb5143d8c535c6943a5532b659c3e9231932466b94a0392466b9822ba32c5ad392a251c9694529e4945b95b0cb21d3f)
(br 98
(k 7 19 0x4e88911a25cb393f34a48c27444c3f8b513e53cb082b27ea293915b54c4fd9d05ba8a4fc3b86527291a2e2b626c4f89d1a529c695251a558456d3715b46c5997a16e24644d174c42f45f49d5c406763453aca07f2746b8bf1ec4b834aa2614246aa97a67448ca9a7e17e2f49b985106254a28b515232cb311317a4cd252ac54cb291710225c9b96b1535c4b0825d1329e2dc54961272be865a7e4bc4dd4307b1222cc448ab2f52d)
(br 153
(k 8 21 0x1822da688bf16e2da748cb26213a1bf0ec689662c2929850a28ab252df9392fa5e8949926c4a885e96a234344c10e420464c32ccf0e21968b83916e60c948949a22f49d6942f4688b691a1124e8e921c2fc33d7d17a9184e4b09292757105face2241255143928e598c134e4bc66cb71961a22ac6590e182a88a794a24a175a516d5c459d2316b196a982dcbb9af10e5c4b996632c918a9182be8a8853afa4a4928a92e21232f4712626b8a59af3a55d)
(br 87
(k 8 24 0x58c9491735229623452d5d1924dca2a8625a67820d430fe1ec9c8aab1a514ae89727445d250b293a4dc2545d2a65044696a2b64c4ab0c921ccb0fa59c1375eccf29e5ac929670fa2345ad8514e56c56c4b9662b6a986788d5f4498a9a8e8984689d0fa5b84e85b9a25f52317a2a62a6aa9652da4b42f54509489298838a6e0511c49489727432cab0a18e25ec5594f26eb38d2a4a15b246bbafa15b2749297d26e1ccb32fc5149b8ab17d32c8f94316e1bc928bd30410e4689492d5745a87d0b52f4e9)
(br 65
(k 8 33 0x2accb02fc67aca11451089234408970535144386f0cb1ec21c651362542cc7113e4e860cbf22e25c4689513633c438599923e85488d046a262449d29c5955108d196504598652d45945a9ae11a608e903a5312a4274b314e0a43b89732a26cce881182254349a21d22fca18cf27e544b08d48d1182a289a24607cb884e91a5282fc9d04932c4689f14e3046b8e908d3442d55114a2e85ed4324629ca884d9d20faa595b14327428ab395305593abe97e2a62faa199628668aba2ba3a46593f2c211a2d4bf2dc2525f8a2a7e17ea991b29e2e2c78cf22e3a454cd70453446fc5dccb2941f46b8951a22345287b1962268b84899e2ad6513f17750d7d4b42748996114132d25)
(k 7 31 0x2541ed133325049b89c9960e221432cab17a8d845d652dc2f5510d71742945ea5a12a274428b71ae328bea4a0a546ce909fac2615290b597b11752ca0947236658d70f612eb38bd10a19e6098505a99eae865aee2dc1fc5dccb5fc44c42aa658c32c59a861826dd3f09719226c428b716a3e84b9d21bc304529bd26252cbb93f13a2544d8b512e4f88d89d1d28f86ba462b82ca4e895182d084509a6749292d0852942e95d1026888d)))))))
(br 145
(k 8 27 0x688969ae2489889897e1f42549b16f5e425a249a20b5152d48af049274c51228982acb88d164d370514d70d764cb79374c448a9a29a44c3287d1623249b9661170f65bc948d1132968cf1aa3325549d2662de9f8aa8914dc2969897e1532b62629b9ae2044e8cf252264ce8af27e554b7a9a04da9a554d75056711308998a9696b1665e4338d525e5355116f0bf44c6aaba1415353b0b797f166534948871361bc3f8d525e1c44ea625b84197115e2ac9d8992fe254629c61131624bc8daaa27444c2fd4515115646cb995b2864bd550ab35c9d98a5041393155528a9b86153f2b64bcb58a91621e43991b2521752d06d534338599823545b8e35f44fc4ed4112265c38a3a0429564b4a289913e4bc8d98a05f8f61cc548b307627c2e885314c087d5f428a6292e28ab987707f35c9d94129a09f156274438771662bcc515944c2e8d518219d370854747187916a574bd)
(br 150
(br 151
(k 5 19 0x5bc4fcad84093f26a5c4c398a344a197f32c494731aa35c94953236294468c9)
(br 100
(k 5 11 0xb0855a7e278af0fa50c315370c51bc44c469552524ec8e87d2fc3f89f)
(br 104
(k 7 27 0x4c8226329352e221ca689b11a4ba8a4a43587d16627c5b8aa88d24a7486597e54c2351b12517e62825d4308e1250acc50fa6c47488d4dc2cc4b9ae226528748b712a294a284b95e26c248574c41d2a189508d4c42cccb073294264d709292e8990b039962264598a546c830b30650732349285d0ae3145288a3a4a9)
(br 103
(k 7 23 0x5f45f81c96aa593b0e61bc32c8316b42c6a855a6216a1225843995624c5e8a51521e4a397b2e653cd717950c1322bc54a4a2cc7d0658994943388311242c5f8d52864b824454a4a254b08930f22f45287d12525ca18d55b49485accb1322d41589f0f21566ba6e46c11324ab394327e5eccb0fa4c44f86595212a588528b52cc44c6a8cb2fc5eaaa2f66bce9)
(br 79
(k 6 18 0x12e6293f2625cc449530f24a452c15cb33265dc3998514e1ac4d9313a450cbf2360e64c44b9430ba07c25c3b2fa4949f8572526b862956294498d5)
(br 95
(k 6 19 0x89841892a2e3d86734a5345353113f2ac326628712869d81bcc51cc2b68d94d156218899662c25b8a68731566584ba520af1ecd50d518a1251c53111346c354cb4dc0c6d68988f27191d)
(k 8 23 0xb09454fca794b0892bcd890b1264c43c8d507f29635456caf2862de9b8b3048a7e534ab2fe1665354f0db4c4cb0389313146f25254c8d8a511a14e2fabf95d2ce1aa0d6558b384932c418a51fc13c971735445acaca4a0ab2cc9f9612aa2f49491b31e30623632cc51fc528d553c4fcad9310fe3b81ec658ca30a9b8ada9e2ac948991aa5784fc2b24a5acad97b1625dc5289311246d6f057897314558930f22d49284692a27ea596107f5dc3b85794a2c43f14b0f65ac6f44c1944ec15d434fc2d51b2521cc4ecab29e1bc5c4a795b34e26cbf92531e989ae15925cb694b226286b0852c9727e21d290991022a48914e0974956f0a1902a68a7aa64ec4a44b91a12e398898de13f32c4887718d2a4b695117a29c5996f2769b8aea622628d9d20792764b8af0fa294e3)))))))
(br 155
(br 109
(k 1 0 0x0)
(br 116
(k 6 20 0xee59c998732da5bc0ae548b319e658b10f229c4f86f26214d25c688b0ada4743b86f14ea58be8d607325c5397a2e632c8d0b353c9d91b)
(br 104
(k 7 30 0x1c41432744386f144588a534a20ca086d09d1943c87d16c5944289627656c9909d97e5b46b89964c4957f07913a264b693624a26c670570ca9889a94117425c2645fa76468b88145315343e8b6ad633d1b0a693e54c67a6614b25c6a44944c25c25caf15b29c528cf10644c3c8b31534c4cb1132766090b)
(br 98
(k 8 26 0x37226b588723e0c197ea18ab29e2261f8870de63c9989f03f13e63c988872668f8224c09395f44c9652661ac474ab31e072928570de21c59d135ac47ce30bf0ce56cb18a74ec850e30e32ac9d9922e227654c2fc5992e1945b26638c4c91314b12c50c6b0248e35c59116b3244ec871c44cc9f9532961dc5346f1c614e50c9891316638c970ab20c0fc9113a07e578c91b426c1953b1564cc60d1d11a44ca096a08523ea693110e38ca7843966156898599322825aa3605590a9293f1324ec4d86f2360ab12e4f8670ca5cca79ae3250b0870b347c9f844aa623425d852e653c25cd71252ac15c1fa161922a69f9731362d5130494c4cb)
(k 8 25 0x1921ae42894a3e1065f84ea760ca5a84e87d25c2d4c10d72942fca087d3541f4b896354416733d3b18253c24460852cab10e2645783b33c3b8aaa7e27ea186788e8ca5bd910bf1e4cb06ba8653c578772f621c32c6d27e52d5b13b0bf27e6589f29c2ac33ccb4cc1ae56cc787725ca8865a962c29f8c12668f88f85710e266d38cb26a296c79660ce2fe2997326656c329cf37651447da72867182deb392e38c196329561dca791f2fe17e35c53a8627c50cb327ea082ac3b94f03b59c26a5593331a5996f32c19e2aca68912f620cd70ee298790971bc25c9f0ce5fd0b0408b332c2cd1f1521e44f84b9322869f86707d0ca6080faa09351325357d1b40ca65832ab28e8710bf09926cbd15929a60c609125aa4a15e15e8f8bf2342ca515131134cc928ad8c915352c3e99b3765045289b38c2de6ba86156678cdafe09d11ac19131c6354d89a31825043e86d16653c4f8cb46d31)))))
(br 160
(br 116
(k 2 2 0x328bd)
(br 100
(k 6 18 0x14d26238c3196b28613b585550ee2aa32ca397e087314b58bf27ec18b30955eca785acc52c659438c7d23a8d8a793245c858ab)
(br 106
(k 5 14 0xfa0fa13a2d4684791b6658cf0b2928a914a3041f4e30ab2f432c8d)
(k 8 31 0x692741969d8630ee26c9713e2a45886293229a288a51828f8ab2d42acd717a474b68a714f04114f2de4bca38c130a5cc9f98d23a5acab0595142753b09d2e621c8eaf2658a598d0ee6142e8bd1821ec7d2fe0b327627cab053c972ad4d2fe2543e8bd35c988a28552fe5ccde9592da196c68a69ae29ac29992ee4c4254cf0cb1f5610bb9968f8db17d2e6a1a4a14d26a52d1f46c0d25a8cb11b27e25cd714a468d104e98a09525c0f9a713e3665b8d147ca784b814c9d2864752532c1ec52ccb51413b4fc5793a314c292129e22ea187218a1ec514d2a4a28850c9d4c41ecab0d10fa8d89888611b4c4d70bd2362ac46c55aa62bc8e9661a516e32c5357d2768f9452fe9985f4ab1622f43d9332c235c8d94533cbf09d14a26412a5f98a7182425a93a2f48e96d14e21629630462832b1a2d4cb18d1f4a89a72fe47c6d9434942646091d664304e316f4c42c25cc5591d2d5530b512a8d85a91a3446d))))
(br 165
(br 100
(k 6 18 0x5144c4224c51aa60d1f0ee0c51349897e1969a847c7d2cc44d4f15550c16110e1dcc547d6b11f6645f4b3aba18a44d5114d04a8b68f9c613a8e92f)
(br 113
(k 5 17 0x14d25346c18c8ab61bcbb9672a663c5f54f05344c4c43f23e50c6d93b)
(br 90
(k 8 29 0xeda262ba156898b0828aaeac23283c9aa9289287225e3b91b13132e2ac679531eccb09d05793a3d8952240db274cb24a2644f9360274cb495a723e5f8286928b327659cbc91f0e254c4a93132cb88ab25244c9a91b2cae284fccb15633d1d13523a694b09310a2a4a4c4898ab634a898a226226aa89f25e33c2c25cc2a48932c4d8d397e0f64a8c998a9294f05147d7d03eafa224b291f092b1a9891d252254475511b42acd388faa646ca791d23423e3d847c4f27e1251ecaf32c5f892b4e4a4a991b53446c2f64fd25314948d5156625830bf1564a42cd4523634e6a97a14f4a4e9)
(k 8 22 0x45d4f15e1521122f425cb313227c3789b31445c951822aa6a829a629a52a2574cc891182354598a2538578b397b322544ada2e196ac865a8a3545451d2fe4bc378bd1952504f23458c9988d32e9885394f04f26c9790b11a1bc4f8f21362dc0a7344628b75344b8c193f2c21e4b99552da988b347c678a3ab629a514be95526233cb391b22ea1898a9e2ac554a28a9a62344c99352ba89844c9d13f2d64ed6116e0d291233c3dafa6584e9a213a27629a8a0ab0812757d2a22dc5844c453514c503493a5643d9550a2204389310e525055855913695252e21f4a295325246cbd11315e4fcb38b72a24ec2bccb1a123e4b933055a266789991a6a86795b29a46ca9a3a5f8e9))))
(br 109
(k 1 0 0x0)
(br 94
(k 5 21 0x2262de6283ea3e5149f8a3ae22861f8a18ce2faad92911354c2bcd519e5f85725e3a4438928da1568d90b)
(k 8 24 0x5341f4a2a4a2a44489f0950d20da4d844d251ec3884e8ca2fa15e3d91212a5843908a13a2881ec7d354a991b32c208a50928ca1ecb31132340ca3691b3a46bc634a69ae9881a4d78f60894ec8589b4941ec8d12553c2742adaf2865dd13092b5e988e93140895f43d96f29e6282751f584314ae9352d6a984e8c60af274cb08923e5847d13b3545341ecc546c04e85aa6a3e598ae956342948b0a8e29a18a469291566b820d3b33c2ac5c4c52a25743d8830c5234948ad95e89854ca291b2745997125233c469a215b19e898a78d12daa995d4c4bf0b315e12a8f862a7e10eb1889b1a226ad89aa9a18a20d3b0a78950e26345984f9535348987d2528fa8629e1068f8b32c2328314ab2b64ed730ee29a4ec6a9291561564e8af1965f8b993931e30eb393f15658ca392f29e9884a49742c4a4274cb574c9)))))))))
(br 133
(br 104
(k 1 0 0x0)
(br 145
(k 3 6 0xa491318a4bc5b92d)
(br 100
(k 2 3 0x584aa8d5)
(br 150
(k 6 22 0xc515944c990d74bc3e84c9124fc529551720912a24e46b8710fa44ca49322545c9650b3aa2264b687915652459c912264e4d52e2132a093527e294cb0972dc46929)
(k 8 32 0x2245c9ae26e9a95b29e52c3157f1375ac0fe9b9964bc5b96112a5546a84b8a698a33c4bc0fec28af25e33c209965340ee6590213a2649b50432c892a229a908a68992e6674bc939292544b69772b65745986d2962a4950b51c4194c10912a25848d8678c10c6215411f458813c9b8329664b86f1372825a8559060e22c43f89f0de20c5a89129a6785a9822541025a8fa2b24d43e91d137544908cb182369ae1820fe45cbf89311d3041263f966a086ba5e1565887113e5c812a6b8c525c3697716a1625c8bb8ce1f459871112575551410b335c3e8c10b518a9b89b8e22245c97a0b92d5130144913321512d4558ca1e4bb9966a8aa94d2965fcb74943148991a226948bb92908932c474cb9512ba1dc2253f077234528c12924d425d294dc4dd4f129282c28ae94d2aab083549b484e9)))))
(br 109
(k 1 0 0x0)
(br 142
(k 6 26 0xb395e1fc3a54f19e4fca68998a89190f227d4b314bc87d23624a59ca6867a365f812e304498bf2329296732c999532d458ca5a7625e648929c68b92d24626c598d72924dc8f8b1)
(br 137
(br 116
(k 6 13 0x2a68c91b29645c969312b21362862ba98a322643a92d096a6a598b395d5152924a16a5c82cd2928e4dc5c9712c4484d5)
(k 8 26 0x4e46a97334e26a9196d1234f4465892ba2a2bf89891b5dc3554709aa36a583d91954c4688c98217aa192d1960b293a4fc9e9964b45c87f0f62f4688c51625649a89945c2f55503599646ccf2d60608bd2cc1c46089d2c21666499618232c64aa626242865aba1dcb385854345c25c6095d345191432e44f5231323549ca5217a25226c9b8d13047188d18a57c5a8b90b93542aa324b98d513d304469af172949960ab5aca18a72c22aa33c998a712e2cc68a524d4bf06b1964e51706599248d19064996b6a420a62aa2aa3d94b1ae314688b314b3053505a97e3151719e0ab0f63145c8a934e2cc3a8b119e5f8ce032a6a1e49093d354998c11661f4cb25a29616752c3b8c10e2254718d10fa8b9322b2a1852cd546c26216a718b93546796725a3789a8b517e4188b8bf28633c5c85597a2c432d2d1365549714b25a1a232cc195f28a2e46a94717eac89b17a5557315b0e2b58bd8ab46525))
(br 139
(br 113
(k 7 25 0x1c42fcb114a68d1b0b51ecb7a621926288d90a3044c85f92a17e4b86b0c12ac2fc969312725dc428c11929f9732a64f49985fa462ce5bd3b02ca462c4bb8929295fd4304ca3656cce98724250c948a0a625cc314448951824e4a193b32561)
(br 145
(k 2 3 0x14b2fd19)
(br 116
(k 6 19 0x94a7a28629e59ca195929a4fccb2be4e55d26a5b44fd2d2425bc2525a9aa2525c82d4d52da574a88b116e4d4ac9632629291b)
(k 8 29 0x3e89d2d4a29965e48da964e45e850d1b0b532c988590e61f4264d516733c608bc8ca4fd4108d9026881965f8c5504b90af8b746cb1494649532664a446856cbf90653c3d8c1272131594a7989098aba624c92525fc9e86094f27a2dc665310e2484a88b292f2eea995b0a53243254527e1312749f8c12ee1829ea521925144498aa18998bf27e68ca895f2fe53cb08b94e44c56d32c57d25053a4a5ea3214a067a4aa089127e27c5f97116254459433d4129a59c588bd13eb08504a7a4a9e92f52c53d35272304b78d52c60f6254588c119e4e51b15b17e98865aa62362fc9997214a90865a5255858c3c8e1943534b69851a22dd4128e4d4ac82d4810d1264be8bd1624d4a396333cae867a7217e9f88918256d3b0cb0992b6535792722e49791b2fe53c08132ca795b2a29283ca36344468c926a62892b3a354988a52a64a52d))))
(k 1 0 0x0)))))))))
(br 109
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 113
(br 131
(k 8 25 0xaf8b517a23c449250b552c988ad2f60b627a9d92512e50c9894b4b48d8968af26c3253713114925a494b187b24c3387737657c5387f26e6ac4b97b236598969ae15e6289e93925a4c46285797a26664a4607e18c9685110e1c4488af8b553c4c85697a2464183e81f53d2622d99216d2b6af92d2c2524a68f626248c5a93d4cc262534a295d0e668c4684f31e5b49f93d57cb08a52c654c569331362d4a7161043a926a8c113217c46ca71212c29e8b6a9a18a5e88d8f6a08a592d494b7)
(br 136
(br 143
(k 4 10 0x10e2fc122388ad2e69892514a26457937)
(br 146
(k 7 20 0xc6821c6f52c5894113210e2b4c11ae5591d0e644c5787112a1f418c0e4489661dc51c7b22e4d445d130d635c45d3b13b504a197e2961569693616612ea588f15a35c5f8bd2861f44d855a7644cbb9470b19568b8993142ad37)
(k 8 31 0x1561ec15e478790b21945985f25a24c5f8a5122192449a30ad9562bcd514f1c44d855a2635d311620afada4d49d97e35c4394329626c578a5166568339411129b8a095f2ee1f4a38d727648c528af25e50c588d54cc2b41bd4f09d44c3c92d2f425e2aca18731629892311a35c378d52fe20c4d8af17e26a4e49989744ca0aba12e4c823cab0e62a43e8bf2662bc45d1b15a24c5997d1ae4dc5e89727625aa189b2825385585e44c9564ecc528e24ca192f19245cc103892325a1ac62848862abe4bc9a88507b1bcc912e15a55896a9629a9984195f5744cc9b4c40fa314588bf29a988ad5848e89695e29657cc09791822f43589b156296629852820fa5f96d53c29cbc8c1106504b094a264b70c52964b49187d14a51444c8b94332495)))
(k 8 37 0x5a8bf0272968dd54ca08bf0fa9897f0c90f21cc3e86b3169989c92d10a959430dd14a4b4a19892fe4ad5b0a08d50b757d312442ac9e94515a4cc4987b2861f496a5e13925e989432c40fa3253129a5a8a09432f416ea08dd1522fc5a97d17a1f4a198a2564c8959821562866e92d4a41829ca7617e4c4c88d52ba5f4b19392c23143145fa822144c8489821329d94316a92800c7b44c50c4a97f1391069e8c513216ead9131aa91a2e2466b8af09917e5949a94f25254d4b0a7a4a48c509612b64c4898dd4844d8b982dd511ae5e4b8abe304928b525648ca993b2968e89a94b2ba4ec898958c65ccbd87d0de2944394f2be354b086ea724946b89b47c4b404997e5b8c924668c589221f445d592e65e4c198f2725042be6490e29414d2dd175bc534c512d14e4788baee1929783e96a4d53127611731a312969a327251c5e99d0d65846297e4d4c79772762648ea4a50c8f94929626d1b11d2469b8b3)))
(br 101
(br 106
(br 130
(br 134
(k 7 23 0x4da9a20e2bd330ee16a16c97ac619c3f81424395e45c530af25e444a695b3242bc2da4ac5796a998670fe5b88394d10c11a578a714d2647303d93650ca98f23025acb795f2aa1dc3cae61424983d9560b7284ce9710d21dca388f22e2ac4997e1422dc8514d07d1328391714e1e49511f0508f65795216a0a62645395e2dca189b1264b84f50722e2565a96d2e42d426caf12e24ca188d0af25454c730af2ac21c851112a42344ba2e46ccf)
(k 8 35 0x9705f99e23e142859212bc33c630cf1c52b0b094250d5b1212165c895a6e0cf554adaa6136b9850912112498958da27a5049092f2728e856545256614c89610d2114979712821b46787f0a60fa4e87712e5344a83e8a097b256644b88772c29e86d0d2164a68950a11c42848d2164d8a08c24b4142b1a3a2644f4a902c9365a85655554c5443e91215e2d56d13d0b092d284b72e22d4a992f21662c8f972216514b995f25e534349611324752109b4450702823e82047d54ca118f4cc4691d16a4f496a0e1612d4a586324c2556d06356ca68a99122da47c25d3d25a26c24cb511e5542885f28e5c820ea995e2d49693d4dc1ec8e92d2525b49e93715d564a08935ec5547715645c87))
(br 134
(br 150
(k 8 22 0x27e8594933c8894b2a22dc44d2528e2ee4b92f16d50c59c9593f24425ca1ab627e53851c9e93910eb986791316eb6888a7e8b8a3889a2e2d4aca6212e27e16a479675844dcad12f2a42d47f19e2dc9588b8ad122286ca95e15e5f88b92b4c48f8352c3a220af584ada2e4bc50c972565389f92f16d33c4c47b15a2dcaf85797e2c25391f5755308b8e64c4a197222242d071251422345f84fd733261643d88119e5a8c9097574a1842d3f44c21ca717224a988a485cb264bc678bf2624ac53a0e0b2234408950912b45f8b91924c5a515d1c493)
(br 155
(k 6 17 0x5249294d2728592917e44442c898da4c44c44cc5a99e4945091d2ac2ac9493929a4449705fa0e33ca6a761565349993124458c9f9652264e52b06326641c9894e2524ed43)
(br 165
(k 8 26 0x11e1b421c26c8f17219423c7110203c5496a07c23c8509b2345347313f08f1ec7912f286ad84da0e14d0ad21c3892b28e5a98724a07c8b84313658c3994325c12ea9a3e11f25c5389b2861789789f956126479130e61f48f93211d21c10e5b8ab2d44448d13f41c25c9f8914ec44d170991722343b8630fa254569992fe2448b9434bc1a4a90e61f82d4408912aaa68970e60ad68c53a620a6839132bc2d441d2f28e45c4bd5b08ea7eac93128411e4fcb592908a1ec4cc932dc3b854c872d41f55d0f22544b854932126898989492224ac9e9292bc4fc244a716a2bc959560a28b992126284ac9490c2252489132865842d531156256565251294cc25c56a222924a44b931102648245532861cc6491345cbf097b025351b)
(k 8 24 0xa72a62425a98510719227692a222ca585171634a4254cf25e42ca685f99d09b33c89a6622e4cd5b0bf2224951b024daf1132763e8a944432539071544a994d29222227e4bc9c885584c89495649984cc4cccf2d52912f664b688389715a1ec9f9472a249427e5fa22488a99424ac4bd1b01a4932a620e4d8592565a89fa2629ab5833cb54cc399991228589f92f2524acdb9333322445b972aa8324871072bc2fc9b17217e524a8a4a1512c29db0a1725585f99e292ad94d16119e9984fd112528989fa6223a4e45f9512b254c559612264c4a113f50c17e98a2e4ad5d1131221f499))))
(br 136
(br 160
(k 5 13 0x2864b8398b39562fccf15257c58d0723e2969885f92534257c2c29daba2d49898d322aa883a660fa8e91b)
(br 139
(k 6 19 0x15e2269297f27259c16f4c513514a894f30a15e52ca894f0d62dcb397e5ac05b52cab16e1e4cf1453248d93b2b624a2bd4312d25c2b553)
(k 8 25 0x1265391f14b05aa2651c5b91b276226678795548f95b0b553c2196d0e629e0cf5f5132fc03a89a6e19e9984fd672ac27e67a865685f992057c892ac2d4af99e4a499a264e48f867a6e2dc266ae85751f54c559932aa4b49aa9656c54d1b14b50c4dd4f15351c97a62226049abe4c4cf13f51c52d7314e5a849922254548439310d651c4791d15e226b39561472fc548792c6398989734bcbd8a58b51514fcbb98520eb585a8a709d2fcc79212c62bcac85f94b59cb791f4ec1b711e4c4a8ace0bc3c94752c21d074cc15a4389da7e2445f8c68b61ccb384992a2a52d15519e614cc96d1222744a97b42c27e4ccb50bf1cd5b0b3a6656c9f92d2762fd370cf2961e4ca9630b64dc96a8614b20e63c910a6574908952c66844e8b503296a58c7d21607325ab996316a4d848a3a2865793725d25)))
(br 116
(k 5 13 0x1170b550425caf13623452c9ba5212b27a5a9374848f892a2626e4f48e94a22467931)
(br 148
(k 3 6 0x2fc5a91717232513)
(br 161
(k 5 27 0x29a24aa096d2ca51ca993b28a5c49c8892b64fcb094926246c4d95914a24c4691f1925549b92d)
(br 73
(k 8 28 0x2e4bd9a31224fc9092b5545342e443a0e2aca793f2824ed2d16352c678c917e4f452c4f4a08a728a1fc5289919eb394725e24a5ac59ca14ec52d5924227e53ca4a5654c1535450717e29c528a597216ab88a5ae64ac90b3a2ac59c958a529a4eca9a5a14b2daa892d292c5a3a24a47833d2117e4f5330b524a8988ea7219e52c5387128224a9f91d4d414e4b51d2e25049e92b29a62c9c92f2aa8d816a9aa4a4f4b289aa965ecb899529e1f44b88d29a64cb98c92a64ac9992d2821c531)
(br 151
(k 5 17 0x2552117224aa087729e2924cd4b15a4e49a883a5a2ac9e88f26246c3250b)
(br 152
(k 5 26 0x45c22e4fd472f618c9091b0ea25cca9672a256cb9a4a2dca793925647c9994d26e50496907)
(k 8 35 0x14d19e4dcb527e41c655493325b42842ad2129e5dcb6a8a57555132244a89711595844685849f82fc3686b11e2a44399e2d4a39211212bc85a4a23513137294ad94d4d42ee26c48921494ad995132594b888d28e58452ae60c68d93912e26aa993b02bc9b9425c4c596758ca691b0bf54c5a92116d25c55939474173474a997e2a29d97132225c479552c22645287911a21ca6947272484858e613b018cc3a3a46cad96758ca79532565c4a12ca5b45aa0e4cc9b8ab28a51c9a91331623c9c8952c2554a699213d29e4d54b45c09594233c1cc2e9565ed2516a4fd0b29646cb894f14e53424aa893b2ca584a293d3161ec9f95314a534b8a2e4d52d057cbf474b597116a25c9f92b2365549b9612724b49088eaa68f8a383245792b284b597317227603e8ca31b5e544a7850a3e2569e8a52364b4b716a0cf1cd174749095526a4cd41))))))))))
(br 103
(br 130
(br 134
(k 8 26 0x20cb72163044aca916715d0a13452b08342c2982d4835e4af0b535c16a254af11a2a4bb8d110a23d5303f9432bc3d8591ae2145b8bf12e23cb3b0e0d12bc4e8c11cc57c6b8a15ac4acab14310665c5589718d106a9a2e2862dc930b52a645ca1ab614245c5aa3a14713a5acaa87916e68c1b9b726c478b38fa25e5aca19111942ac852ee11930429a5632426c9c94328e5dcce83e8f24bc4791d28424d5322e1425aca692f2a61a4398a93442bcb54cc2845a9631ae8d89988516a46c4e89b0b22dc8708590e4cc3d94313915e4e9110ba324274a90d2142324950e623c584932d613a6b84ea6e2acb3)
(br 140
(k 8 24 0xa0ae66bc4198b12f11e4dd330b526e838a5aaa0e2598ae86144421d390c12ba474a999d2224e4598b210e25c5084d17e2a45b8af0692cc52c6d19d4f45b5113444a4a988d1456bcbe8610f6a181b4930a1312578ab152c689b95d58445ca185a966ad820cb535c21c4b9431145b46b86d31a4dc505612724752b12b12a1e4b895d11e2943997d30a0dc6b83da524f4329550a15049c91d2742bc999531264f4ad87310e4745313d1a312616a598bf2c2444548b75b4ce97d46c1264686894a236d199d2fa266ae88da7a182a183096e0b6942468952fc5489593a4749b)
(k 8 29 0x10b10b2aab082282bab085311e2349b9428591b31a5b46894d0af0af20c688b34f40d29e98227a2ac578a59065a814a85ab252c2f87b2aa14a2b88595e1c5350ac93d284d716f11b304a693d1522dc184285552ac255392d622ea193728a10b20d530832cc216579432d42aa579aea086893714b1a2a2a66959711615445ac9b8136b5ada634a2aaa2dab093925e08f34499a862da5a85d13a1cc8b97d48494858ca125e4e51d22221c21c27aa08528504b7574328390ea1742c8715842bc8d11d604584aa9922ba5488e9415442749ea662c2b69111f42a45b8c22666082bd33242204888c1126448a88529212da22446c7d584b508712a35c284a518216657849a3616d1948916d54c5aa9e10e24c0e6a296e0a516a408a12bc5b4c111a25a8d888952688bf0aa96109d504625451525089511a31e9b85ba36266909111611c416eb3a9e1264484e94a10b4ccc126d07)))
(br 136
(br 90
(br 160
(k 5 18 0xfa2c24c4d12765bca788f286286928a1afa2acaa82555d464194b3a3a1a28591b02d35c49535)
(k 8 24 0x2962bd2523a23a86825c934644651b09750c204d714b66c8989689685a8588c92a25a144349a20b644c16656a9632423c2ccaf0d720cc99334644ec8989941c2b5631262260b6868578691ae155190ad5e414d310b341c4983492a10e64b8a2962a4579122324951d1ec1ec96a6a15a274478952fc216af93b28652cac9712c263d372aa0b352c8981733623a3e8a58762ac9d967059aee4dd0b15511d2bd3513511e2548c9ae0c6b08438374bc2cca588f1264b412656a26152448898c62c24a892a3a2766b8555254d42c2869920c6988bf09715e4cccd92f12650c6ba323d89492f25a4748392521656cbe96f21a2962b6599671a32a2998a5a26a29930974dc42ca5a9a24a156aaa6a26a6b852d8b2ee59cb79312e656c4dc631aeb0857a7613a2ee57a8627846420c632bc969731268bb5e1661a2498af23a25c6b844a322aca5))
(br 100
(k 6 21 0x173167584b5abe4dc21c5311d2fc608ab1332bc53507145244528bba6215e435171190b25344c9124d4232ae89952c2ba2968ea324b49b9652364fc3e9132ce42c4c93553c464488af13347541057a1a4c555)
(br 95
(k 6 16 0x27e3e8ab1332f64fcad22e0611369992527e8c88c8a60912ac4d8821361584e9061524cd4113313726d0702285047326c8d94323218c1b93a18420d170f60e25496e09115292a3a12e2dcd1)
(k 8 28 0x2b4858b393f44c4d87511247421c8595e4c44a9170b393f42ca911e262528e902dc599061843f92f0ae21cad0832942cc529a21292b42dd3f25c4cc5313f4348e85b95235c20c27543166578568a92665dc184b30ca66c47a268c856a360a52ccb385689757c9d91d0ad42d370299192264cd3703e92e5688f236264c10a08a94949683d840a1625a42c9112d26c5954b0d74bc35d1d0b35044dc3f92d25e0c45489110653c8591d2820b32824885712e4344987f106928811cc27ea084e1ae4484dc7915a4a9320ce44c8da3226698844c731132644188f2822a49094d45c45c8990d15a6084e8c118944d5511913744c9694b2bc464a784f136554a5056a320642cc9983da26929310a5164145632422969b8329372324d89789b9252b50b02646d1529293150442ca0a9a13213232a3a085afa0b4b09414945786d55444c498730f609b26439a5a18c5995522e1650d184ab))))
(br 134
(br 142
(k 5 14 0x4ec998ab2524e49789b23616a5f9510614642fc608b34948b92b)
(k 8 40 0x5841592bca28ad2ba132a49512ca4c49e93f0fe1e44a88f13614559ca98952624fcb588d11e55a26192418930992cd2d2c641c8d933099ac21c55510b1a4a18a9a321612bcb51131662b44190e0992bc998ab16a4948d96b28624c4da761332b21648d8af22e648838fa65442c6491b23250d2d12d232b884b95f5942cd5510a2ad2f04395b25a9792b2864ec4d85f226a3826c398a9236ac9492f2604569511823449297d2669b84ccc909b4dc8b857932a685e49bab2494b18c1266554598b5126464d717e2164fca896729221626c898cc91a3e8b316b3329b94d0b51392355514d11a558468aa0ca29aaa9391a416a8988d2fc2d4b0b0216b554b38b3ac2534a9b2a4c43446952d16b4dd4307d08d2bca68b09592642a9310826645f99215344d1704695e2d4cca320c957c6888315a10e8c8579560fa2c88c9ae232cc88ca620fa9b88518f1564d85ad6722e54cbf4cd29))
(br 133
(k 8 28 0x9582ad372d62822acb508358c1f46309913a26a58c20cb7474ae94222420d2d0bea6e2e82854111e40a4a2342cc608b716a83892a6626e46d5312d53424a224a6891274348610fa4dc96aaa040956132204a109a615410ba2240e64ca5a26eaf850aaa5c4b295d137534505070f2b08908e21372a6554a116a46c4b4811221a43e8733442c69285d26e4b4a48a91662649509685d1026746887916a574a793f2a62749912a1a4b896511a8982aca12c244c9694a0b341c89842aaa584c913732a6243494d2e25f4b295514a56889a521662bce9)
(br 154
(k 5 24 0xb7a4a62c5996b29a5149c94911a324af97d2aa4dc9892d14a484585291ae54c978e9)
(br 116
(k 2 2 0x948c1)
(br 157
(k 6 26 0x1cca9a0e58cb388135a5acb09591061e49f88d14a3446b92b024c9ea0e8e92f1062943c93f117344325372d65344a8d7504192a0a72048a4a205170f24fc6897111a2946495126e9692126650caa929)
(br 148
(k 6 28 0xa19530a52d65f43293f28e16550d4f0b5a869e96f45c22e8991e2ccaf8b59c52d4244594af4bc3054111758458416d174b519029b32aa8b5859a666b8479135744dd3908d46c4dc9929a2968e87d)
(k 8 38 0x142282274632321c446cc147489a0e25ea788ca5a4e4409212d616ab0853c5051b16e2fd072ba4b44096b14c4a852d534cc14252cbb89b1065849c95f28225c968a91561e44793f12aa4932236236a5895272464b996f26e23c559612d620496a7a14b32555121534568999a20ac97d2426146b9792be544a796d2ce1344a96f2c2a093723256c398831932fc689552264cd0725a5ac9f94d12e2ad2526250ca382864ea32156054af25591b1a10a9474bf25e675733162b424c489424e44b5131412d45ac8995e2568c84ca869288eae214323a8c961594142a09591a22448d2622a22a2bb87d1322b4b393f28e56ca793d28a68c9798d10a2d64754b1394c4674a7a862325a8a896f2fa5056108916a4e8a991d2de4f48989928a5052d236564a50e20a11452445849ea864bc5c55d0b52bc5f4591434c44f450caf50454c9ca3a8c91b0fa648a091d53450c8994115a2fc4289924a564a691d48517)))))))))
(br 100
(br 137
(k 8 30 0x2c254c3b8bf11a2329c87d23e53c5781eca99512b251529304908bb8d2156b288bb5e2ce57c9b8af98212ebb94f42c4e44b44e51945d3f02b91e4b45288d2b22ee5989711725a9c87b2be3265785f0c553c585211935944fc6923e438a799314552d4312d27a1a43d96526622e8ca6226e9a853a361324ccbb8b511a25c2b8d48be8d7a2e544489374fc2986107b1f44c8790b525c51cb32665ac2cc3dabe17c8705f2a44fd0b1171cc15659425a7e42d4f23e0e65f81a44ea7e13f1a4999312d44fc8b9332445f8538e60ca4fca915553c9309aa2e0fa3d93314e4dc4c94f2a25ac8595e0f624ca393316a6344c8a38fa11945c8d216528254592625dc9493926e42ca8846a3247c9a9828882786292142d07)
(br 87
(br 134
(k 8 23 0x4744e5532b6234b88c3a4229aa489109ca0e16a58c7b12e88a7615c988ab0ab4ac2a49d9554cc29a0334ec7b18c5593326452cb30730731f42b24396610c9984cc870fa4783f1332ac4cc990a72662644b1332c22ba5e2b64bca694726620a598812b24c5430c0a0e07b444b529a0f69993110550cb70ae8ae93258c4dcc118c2d8ab0631ec0ec9703195511eae8e62be2d4831372aa41d3313b16a4cc5942c21c4c8a70fa684a38a913a2ee0ca234b7982635192b20a6968a18b2286888bc9112da4b4ac9611b44b53113357c4154d08c982a583689c9829da2e1951775744dd3930452cb3137444ac899b26276a194d1591822344e94d5545bd1713b2445352116f4c529)
(k 8 28 0x409552b24845aa0e4b4b096f161414a294311e15ca382dd61096912474b994f282a996f28a2ba25ea590e8c8414a118c14282a561613150b09d92b4e497933296504134c508588729e4cd3929651cc994523e56ca089da223055512f4b420543145474478fa13320a83a6e20a22217e99a3220a2294d2ac18282896a0e2cca19472ba4bc999412645344ed071192acb0883a5e2ccaf9472b65049a92d2429e826e2745394515647ca11124bca688f27a8e9195241668c92f1054ccb792129a4dca493b28642d2915d0b550ca68a9a3e5cc445332a24dca38ab27a4b495935242988318828e620cb7854d1d16f4f4c10a1a564488ea764d44ad2d17744462895a622325b8a290e2c28592911911a4bc4c87d13a5b4948511194745293518a4ed3309795322218aaf862a7a99853a864b4465312b24d4b790b276ad89ea9a48517))
(br 82
(k 8 25 0x47a22554505431432d4598c794f41422245c8f2fe9996f02f8a152c5a92913a5544aabe41d1926a12d11a27519047a668b8a1a7a2645a88b94b13a264598aea862d5050b6a0a5949494526a634a6a4297815d19156448888a14dc44483a360ab19329d1127a534a092912e22e4a4a68b24cc45c8f2a259c509352429887d09d4ec11e828a9942554414a711b4d4a893f2ca234a08770a91ec98907276958478414a7a325088cb124fc4e9592425049489926e4e4599670fa0b28894d11746c9d90747413323ca142c20d1f)
(br 72
(br 143
(k 6 17 0x53d3123a5b888a324dc4ad6b25a27a4752930e2222644089d1822fc548632922549e92d252a093508891e998a1)
(br 154
(k 1 1 0x11b)
(br 66
(k 5 15 0x1f447883a368e91727a0fac597d2864c4b796113d4a49b955)
(br 148
(k 7 23 0x554a6a6654464d8d14b4fcb294513a4b44cca18c11f41f4951672865653b14d5244353113342c8d825ab088328e4cc469534341f497262514a6a2e14d434a4a3a11d25e464b792d2aa2550d2c64ec9891b29a9e8a5a9e14e4cc9d94f4dc30541)
(k 8 29 0x222a5a82222a88bb88e9412f25c54b2fe6242ad2f2ca41cb79612aa27e4ea325643154d0b74ec4cd3d14146c13a8ba860b312a538990fa534ac94127650c9ea5a14125a8b9614ac29655a6e20e25c3f89d11e3045597742c14345d3d18a674aa98d2c25643e89d2364dc8594212b27a4649794f27e5145588f26e5351d52451430e8393f322604bc9372b6144608a9aaa25eb2a9626e2cd4d17911a1a4b296f2be4dcaaae658c5345fa662225351d11d4f40995b48ba962969b95527a5c450ab22324dcaa92d2665852b0a6ab2634b29551334649e93725a5bc3da862f213f4b4bba2e19495853a0e14d4456b0f620e609331424f48ea761590b75e48b91d32228aaf89d156304992aa4cd0b00b53f0fe858bf30e4bc57ca723250caa94b29aa4a1a0bf52c9b93f292554ca9512ca1f49e829c5ba22a194704b4cc54d5929a25e4cd070f622ea084648ba224f54f1194ad31)))))
(br 161
(k 1 0 0x0)
(br 67
(br 131
(k 7 21 0x4442d50514e1269f9330ee21441411113c3e9052d4aca1a284a08730a73148f94f52c2846302650d52c3994113d23e5ed6b15356c54d6329e2829996e126292262889332424646296e19cac87312a2243b88299b29c4193a5bc47c29e8e96e8d825e54c4193113c1792d12d2b246d0552c4154f0fe59937)
(br 141
(k 5 12 0x2766644bca72924f444519252262a088294153c5351d12f22419517)
(br 136
(k 7 21 0x2f616114e1dcb52da04ba1a2cca287b2d5191171454b29a16699897897266274a993b2dead83e88ca66988a58ab1665f4b686712e4485b88326665cd88b32328f8ad93312664c9f87d2a6264a6a9e29a266988e611e13152d2f2ee4fc8f855a761ec4686511253ca08f22669b88693f1fc21a8c87f29e5b4a687923e2e64c91d11a5bc3e8a591f2249b8449564d4c1)
(k 8 38 0x1774642cc5843051932e9f83f11962cac9af282a582792e20aaa8b0ab62c2af9492de4d42745dc1cc5580f259866234408950da0fc2b87b13ad19330b55554b0b2869411192a28b88e9121664cc5315b4f422ead82f27e5cca4aa611eb189995313f5cc9e89d16e14c3710d27e2d8b09172324ba5e10515d4352f11d56c2993d1062f8d8894a2ea78b090564c3f88ea3e21a9b813f5855d30e4f4c49794348b9412d6126998adb262d69b8894ec11f2326085a27e4e89d96e17ca087b1124dc598011172149aa722521c4ad9932a65b49a9792e24ec9c92113345ca894925a4dca094f112a681ec9795b0fe5b450a1a4e531))))
(k 7 23 0x604a5861d5f0c15750710b5aca793d08f4dc57d3307b27a4357909910a53c8b933484628a4aa2292958a8a5a10b16e4eca3a9264440860a7a23ca29175042fc4349c93318a2ccb747c4f45987f3224dc9090b33a514a894129e4cc8d94925e948838b513925e4f44994b29e2144c99d2a66c4b697932246c95937284949212a282813a9da1a6a4ce85ab2218c2995125a5049b97923623c3046d29e22511)))))))
(br 91
(br 130
(br 131
(k 8 32 0x2ceb188301fc7d25a4ec4d9392e4868a529a5545acc693d2bce78bfa8a4852b0ac9612a29d97b2ce5dd9317356cdf99f2de47ca7859daf2f64acbfa9605cac63188e92656c34452aceaf852d632f69784384ad412da5746897158caf94f1264bd8f1412ce0d3a5653d4158cbd93b0af68c58d8f05b29e56cb389313c2bd930734bd0b03d97e13c434af27627aa09a734642ca792f16721a5fcb695510a53c4393b1260af29e5544f5cc2191f63c4ac53d595ed330a7ace284c786323e2fc538b50a734495a36099a5e53c3fae626caf8932c65bcad88d12e2fcd383b10646d190b58991335749096731e5dc868a7a162796f2c60f62e48e98f2ee8f81f49790b1e4a52361324188585c9a23f80bd2f23e23e998a90fe5380973447f2e45294b4acb3)
(br 134
(k 7 22 0x2bc452d614cb68b50af15c3e92e21cad92f2164745b5330ca68c5397309912f2848d90b2864ac2b6979434844bd110a114e2ac4995f1fc5448f05c8974bc3f85723e6885c9520ea1148893a598438ada662044694d16a59c4bd1728625c498bf1ec47caf83e91f50c4798f3465cc4acbf1322e49b)
(k 8 23 0x1a228416d632865dc4f4294d166c445330b32b65c83d97e166474bb93b25c2ee14116c3eac652842d872cc2cc285454cc14aa08530fe42c999a22c65f83685a8992665143d93915e52a9a07d1cc9a8b5073484a68d107350c9691f0fe45c5594527a2c65151d25d2b11d2165041b8958a623ea185293216a3d88f90b1f429642c7d1a25989ca9e236af852d2b4cc50d1720c17f2864b96f2364cca29724983e8d286d11a4742cd1b0ab26c8f05850b5dcaf17eb992f04e899a821344187b2561a22e94a0ab0f25287b352604548b54f453c8d0a55141669c92f4744ac25e5991b2945a88d56c0f25dc548bf0ca26cd115610e3097214a1845a9650ae14a8e87b0a52e4630610c6234af0b9634634a18b325c14e2d4a50ec33a528870853829992b2de2fca785095e0ec4998d45d19)))
(br 136
(br 140
(k 8 28 0x2824c4488c514e4d8ad08356c56c49a2e15a59822e989512c21846d2525142b8412823145f83196aa184e8fe03a98a1a49125c29c5681d53145c928e621a29c63c9b16a4083a55f14b45ca9053aa65144347541c52ca984da1a2a51d09b13128a43573102234245a720e4749295d2a62d53308d34454cc592502792620c1785f30a41d7314b58c3184b8ad0c66883691d14e234398512ca5dc8395323e19cb793a1774c42f9534cc54ca5ab616a26c4b88d07647c3193f32658c7b04b8ab2b4b30fe438a58479532f258cd18ad1222744ccab136988479a229e54c971774944cca9b1e41caf0ad9450be18c4d94e3451b09895b164548a189b06a1ac209331e40f62c91a2864b8229061171562594b27ea0854ca746c29c3d88f152274a188308a598a99d212e3a4538750c62cc9991b08d2a4d11532d4a5)
(br 143
(k 6 20 0x504a58a5a661315048d8e2a9629c74aa62aaa183895213154c568d12fc4cc430a71cc25ca594f20e58caa99b11e46c4d891086294af87326250c3b06896a504478872be10c3f87315e2a44c89120e318b3)
(br 116
(k 4 12 0x50c21c4685115e24a3694b2d46884e94a58459931)
(br 82
(k 4 11 0x25a0a096a6891b1521e43d89d4c4488b3)
(br 134
(k 8 27 0x26c47454cc984f049936b38a72d41d56d0c98d29885111a07b2d47952c2d483a662a43f84d8e614e20e9992922e4890b16546c0cea964891b2fc3f92553424a23cb38bf2660d61453152c3f95611e4bc9fab62c22b48395e04e87b4fca689724c399532da2b6538a90ab2443f8af236aa8b28af34646c27e5aaaa4bd4313f20e5fc3d86314e23c39842c9312f52c45d530c6488399362a44ec54d4b1365a91b1a550c4c4ad9072165785697e968a5892a5e20caf87f1a2274a991b2864cc538264ab23cb3)
(k 7 23 0x9789692f13f24c972622cc5145590eb99a30f6262998a5b161568589fade296b18b195e50d250a92660349455cd3f0c623c9896729a53cad94314115c50c7b1a32bc85832a669296a14e46849852c9316154cb38a598a1269896a25e9985a91a2a42744095e102488b30c615c25c73173266282a98810c6344bf41c2d51b05dc315072c6a594d14d62d2530a5e452d5f11a1c48d8b325a54d1d))))))
(br 170
(k 6 24 0x9b24aa08b31d2858ab05994d1221f4aea82958632e24ec2b50d1334a49a83a54d25ea493d28646caf93123e52c5f919)
(br 154
(k 3 6 0x9f8e926246ca491f)
(br 141
(k 4 13 0x474529772e2524535411412cc9793123e4a48c907)
(br 143
(k 1 0 0x0)
(br 70
(k 7 21 0xa592f2725044994f2424fc41c345211774345692f1264cd0b2922ce948859d221aa189f849a5e8c82192110e2829c92f2962d49693b2b20b29494d1334743e83320e3a4a50e912f4355f0a09392de435171194a49795f0fa2d4ac94d25a26ca59074c44649484354b25a5054d2424e4bf)
(br 140
(k 7 28 0x2622bd652b624c4b95f16150cb794f17e14a948999294bc5159b31214353d530a50f6144b78b7aa62fcc4a5625e474a98693124a54b1656340e94749794a584948bf31a0c432902143574be93d17e634a592f3125144091d272a092512923a5ac50d4f18a5bcaf848aa6294bf82a6a5ac25bcbe97f2724195b4fd171365dc59907)
(k 8 32 0x294b922ea689b3464ec5397f2ee5ac23ab1a0e0fe3e89296a10b6648394f64c54c838839669693314d24a5f892a962de1421fd070ab53cb18b089b29ead95326652c584a8a7e097474bf2e2216b28a55cc568284993442eeb995326652d2f0959022d4285072664bc598a51a22fd2112520e5dc9f94d0b35acb397d31624ab1895a7656ca98ad10b344504bf26652497a7214b282b994d3269e892a8624a02845784b8fa3269f8c50b40b8ad1a216621a161564189f93652d2d0992d45fab253456d3324250d0d11d24a4b4e910d2ce1eca395328a2e4ca8a722e2fca694923a50c2d61229f886a5a2ce55a2ea592113d504a78a54a40c5a52a6a2e6bcd192f2fe58cb993b29e524909771665045295b20eaf931)))))))))
(br 152
(k 4 14 0x24d1915e2e49e92d25e534ac9412ce48492935)
(br 85
(br 130
(br 134
(k 7 23 0xc22d48b92f0ce1d43c8850608c24789305796a4a83048f164548609320f64bcd709328418c45d2f56c232479721720615aca685d252444909514cc3a89514d46c5489d14d14cbf097aa6634218852fe64cbb89b1324b84b88f132284b306096a56c4b8870af2e47f0a6a5e2fc4b89932635ca7)
(k 8 26 0x14105980291e51c5747f08f284b90a51b4474d70a10fd2b1611ae21c3287b07e5448916d2649d82852b2bc21ca712b11b29ca395d554274a6a66051d214ac9698f2aa5c96115529c4c84785945c4856f2525445cd3b296b585789311e20c23d172c629a99899a964ecb79292a253d3d2224bc1829992f1335dc20c57863126594a89410e654c23c4998b2a697a2e14c4bcce8af242544b51ae1264b83043097d23c6ba222221269796622e266a9854d334bc45c731365382845391e45cad8d71669585295d13a56cbeac216b52cae93d2724444693328e296978a09522bd4f05791a294b69475bc26c7f036ada4f42d5471061d4be85093a8da320c20c118453a320af11e95a2e4dcbf))
(k 8 28 0x12d2cc2cc911824fc26d631ae2bca98594449c92b2924848b94f266047a9a11ec992f0fe166c2849972928598b95549f8a1097a4a96892a925754110d29ab28c685aa1a468c98494a6ac6584bb93f14224555266524a992d4d427ec992508a184399632ca234959532c24e44fc992e2524a79172665cc578c144c49408f2650d29a2b4448a12446b88717229a5788993f26c494898b331aaa826d0d256468bb94d574a7933111504444c1092a82908850aaa4a9aab214f5b4a511729253c6094d242948166929790b314236823d2526aa487b12e4a4c9a822e65799f112282bf8a52a64ccad8d72ee4fd1d02447f3664ec3995b0a69024443fa9e29ab7a4a24a9681851d2e41f95308f31e6b92915f31e868869251295ccaf0812222989295922226c609332d44cca7a2612221ca0a7e2de23ca985aa264ac949494d44e4888ad29537))
(br 95
(k 1 0 0x0)
(br 63
(k 5 17 0x5a90b13a26c5088d1522246085b0e6204628a715e4dc2d53f)
(br 64
(k 8 35 0x256b091129e56c2bc9929a21427a4789792a6095509d1f44cd0701f423ac250c9489d23a4d49e88d2bc33a762566b93709e8a090e57a3e8281ec23a4389d54c3b88c91a215052364ac4151718212a3c857a6e073414b99072c64b94e20a45ca90a10f22d43188320e4ecb908c9824d888a265289300fa83895256504688a9a5a5949a868a9a2743451708a184468b52b65792922247425cb90af57c414a91053042bd2f1365289324a44c86a1614a9f8c5)
(br 76
(k 8 35 0x5149795f27a4848596626c13d3700a123c9b8da1e49ca561dc439452fa41cce94d1065742bc599374f42e92f25247c44a0a0b4a5085a0a10b4149693f2fa47cac92f10b41c4dcd7126594a106ba0a9486512244ca49251f42949d0870f626c3692f0b315cc091f1121a4b684391f136a095f0874f44e92114a42c2749685727a9b89e92f4148d9070a135c3b96a0634143c91324a2cc2486529c2d45792d26e5489f92d29245c5095b29a46c838c116a09ca0a46ca1166194388a925e9ea3a15e2548d02f8b34fcaf94b10a1f44887323a1dc548a73145690d)
(br 159
(k 3 3 0x16a44c55511)
(br 143
(k 5 20 0x8c92909b26e444a59391054a48e92b28212c4ba7620a54860a0e46c4648f1722b45992d)
(br 70
(k 7 35 0xb51210a9911282c7850a8a67cbf9a137e57c4145f13a13ac9888943142594a09455bc4151d11756c414415b74bc2b66099353c3051b2fa8c87d08c860a2e27450a0a1829093523a9588296f42c464d70579191a224c7341c4a460a2610b2bd37068919414a925a52894a92434628ad)
(br 80
(k 7 26 0xe6858a789309323c609074ac2cd4714550c18d3b15357c1ed2f0859332e41f4b321c2bc4e5074f44ac2565ca9e8e84b847a566b86b90b46c23c41c4393d23a57a6e82823a5c87b06e2bcb7a0a0c22b8a99a2584625450b927a484aa9452d40e54116646c8396526e4b51915a0da8994a4942290d)
(k 8 27 0x12f2cc4bc97097a0a25e8894729a4749b90b0fa20a5342ce8887d26a144a093a03315b42c8f0be114af8693445f4ae94d4a44644e8ae11e4651b2761d29790723a5a8a98b34b441423c9496a54823a8b93720e484b512244d3d03ca0a4a94a25204d8978b245d1907b2549d95f14e35d0515f41c8883c868a0a3983ca2605d414268b529e0e48e91120e44c9711342c3e94a4dc5986521a608c509704384387910714f25c7d07d35c930d72cc5046326e82825d4f2be50c8ca2e043a3259c9092945c2d93710542c9692f2a21848f09323a23a8c88c9824a4aa88cabe4ec4652f25a4849b85f52f41ca8851541276674aa95125a3049792942c164d72d48994a5c8ad068a3229c4f4a696a4b49d87d0c142c9a891082a3290882a3a35c42d0722607b414968b54442d52910b0b24e843a6e2b4af)))))))))))))))
(br 89
(br 103
(br 137
(br 136
(br 133
(k 5 16 0x928b52e29688328a4e4b59371613242d4648ce04aa965a84795619d550c92be838e914b34457523)
(k 8 25 0x584871ec41cc926a0d22249a90d554228d70930f6578a517a5a886a662622b84183247d4a43248f0fe2a41ec2f48f2d42b63e9331940f606e3496a15c03eb29a928e5c5332724e81ec3296a3585857b46d1908d965464868b553c52d3707b2642744344e8a913223cb50e69283e93611e2663d92d0e653c0e4570ce5544cc4724a132548568fe46c4e8b52ac15a558c49361146b94312d19c2f87f2aa294439620df9a55acbd8f627426c2b20e19c9b85a91e1625595b2360fa4cc55a9e2ee1985883e8f650cbb88f13a2d4a29072b69282d89d2960c2398a29222ac8691b26ec585eae20a5abac595f13646cd297d1924341a53725a554a7834ae2b28488a913610a19c9d16215a868b52362297e09950c2ad892f25f42ca4e9632725e4c4a0e4dc74a4609e15c498528d25848684e97e22452ca913216a8d84196226cd1))
(k 7 22 0x5ad290fa1d44289921a2fc559390b59712aa2d521056a325542655916252852d434a4cc92d12291894b26296b085f9191421d4af9072963d8296a1a524345891e25241cc91190b548c5892d2f42b5470d116274874a6a25a1749a8bd0b624c8c8bf28e9282d45e8b116553d2926e4351b))
(br 116
(k 4 7 0x14a2644dc5294212a4d8910a149420caf)
(br 131
(br 133
(k 7 31 0x15d444b3a4a29a689652565c44d8911622dc5296f058a4a2442193317aa09530a54848e94915d564398908bd932244b395102b504688731114cd2309d0e64cd3914924a574689392a25052d0a2a964748f050a825dcb896517a5344492d15a1749c8d12d6254aa95946c4956d1415841429b9554341c44343ea3a2544751114a6485287d2821e42dc52942254515230d1174648648a52d43246888a0fa0fa509914e505)
(br 145
(k 7 20 0x141097aba5051d17a674a695515a17a999310594e4588a594126668d11042a822229993112a46c9b13d26e4e42851b2d62b44a932222264a69392624dcd111d4b40752747d0a659c2e84eafa5bca98ae8d62dcc886514b3443391b4140ae2749b28254d21)
(k 8 43 0x48a82644588b520a324ae95347423624a57d813062bea5a3a20c515672ba54c4c8b529e1e4cb937192294a12ca5c4525391255b44144dd2b2969e8951392daaa8ad0a12da68c388b55841f495a8623aa6846c47a825742e9a208720a508d12862650d0a2a825549ca6607d414b0b162564144a8ad2aa50cb094d2663457b0931a25645b8c908a2d4504a121a1c56b18b2aa344515252bea883444ad33414a187310e20a4d8bf24a57d2126212a0ca135411622826894d2aa544988ad2924944ca5a26620cc08912c26c4255410c23126895f33a20a9b88da722b4a49254641ec8283e9834646bd4111926e26e68ad6232be85aa4a232868a289f32260cb2892afa35c5a86520a434589730835049b97e13752cc90acad6c7a2215317a0f6478a5464be8a9a0a534344aaa8a20a9e9390aea9692839a424352f)))
(br 134
(k 8 28 0x9d2fc2c5051426895310521c9784396a52455849855a224c85dc32b326484c8a10c92d51d0254d7444af91d16265c4d8f60d126d2b46c41858a4a574948a682ac8512a56c3886711e889250a22b44c89b96b4a431e9b96b20a5dcb09531942ac8309b2844a55510e1ec414b51054bc21cc905b1110e24d8af92f1ec218c915a21d191394ad3303da224a49792d20a5784c896826d250992d5372725ac9f94f1a215699a2211e46c9587147421caa89626e3e8889062e653c5d09d2bc5088da0a10e106828ab2dc53c4bc4195e64a160bf26e46426cb9af62d4aa95b1924ad331322dc508330d646c9295325e20d43)
(k 8 33 0x1372220914141225b84e84e8e2254648999521749683887d2b448c8309d3451111b4aca997e8c888a9a08d8d28885713e114569291629c93525e1054645090e2325283895e15a2224792b12a2ac3d96a11126c4dc918fa8e852911214a4882a4209f12251c5a98f10e8c92f1622149a84395e9281a52542c2c49b92f282524968d10fe2243e8710965ac3a8bd14a4a4918791061294644649195f29a4948e94f4dc35891a6226e8d83eaaa1626888da5a246a084b52542c2f4b506720c12a5a8f6888215372962d43892f0ce4b4419232844dc56a5610a3448c86889312a8895d272828a0a7a6b85583d95b2c65f45a8750e29287d112524474a112651ca98a52564fc9989290b1261ec95ad6484445291a223c5b92f28648c2d8c927a20c99)))))
(br 107
(br 134
(k 6 21 0x609072561d497068a5e12683939222244be87512a2242e95913a2e5050fa4cc1845687b2a64a4b198b1a24748392b0fa52cbf0ab46c8c8b5)
(k 8 32 0x2ac2b455a164bc5489528603297a17c578a925e24d114cc5254b23e12e9584cc3d92b27a5ea3a2742985e98221683885a364a42fd2310b23a2a4989292924f44f923182a084d9230ad2fc7d025e55a4a46d0b0ce1f44f9291825c85594e02fa6e14c9593f20e44ca19231494745492e4a44d87b23e46c3889527a4c84b8933440bf46c3886720e24c5587b182888a713a4f44491d0fa49424cb90ae418568d129449412e264650fe20c8d8a093a27d0b27a4a49889514a3445c8ad2d42e4919412842ba5c85891b2464d49f8af2ba4bc9493d3442f95b06886893e2e51b4dc5389516a20e5f9471233043d8bea3e23e1373452344455a0a05c90a305052661ec8992515a2661852f4558ad27e4f8930ca25c4184998250c46d1311b20a2d5231523451114323647c9f94f17e4cc899251a22b54b1054ad19))
(br 95
(br 149
(k 5 18 0x15b09b0e23e91d2dc4195326e2550516a2ac928b115e4d430913)
(k 8 24 0x474888b7057cbd20a4f88891d2dca39492624d49489550423a64a1a10d0ba82883344589250b882b47b1365f48f96e24a8c8254b11221d493444aa88684d8be27c8c8c92a616e3e84d92a20d0515324a9a93710d2fe3449b93929a26eb5a5216ead84d8d620a4742a613456a22474c58d12c224a8c96e262948494752e216e828b10c216e948b543426c398d6bb8194c9026d1111156c730065ac1f4828552d6324ac9612321684910d20a328a5a52184bd96eaf88281ec428e60b41d84920e2245689311e2745a9474449497a998414bd2bc2224889d20a5ec2589b0c914541ca4a66292329371291222b4bd03e9924dc4e84b2bc4a4b512909b2d51b08c8b74449a8b51363083096213d464d148c0a5a8e4644195b06e5049b84d93e8882545329a414428891426484dabe5dc22a662f46293509b48cab08c83288918a4b45695646ca983e9531565c48d8c52f4464b544424c64a4634513))
(br 91
(br 116
(k 4 12 0x608a90f2308a513a2443f9250a534453929)
(br 133
(k 8 28 0x4944b8a092d09b3044b91123c4e98a10e4182f0be27c9f87f2522848280dc7d087076134ac8832365344bc4fd4b34505087284889390d126cbe826d5915951c9f9112a625ca89452929684452d1366281e4d1252aa864d4b29a9992b10511146d1d0d110646c9c8a10d2474b914b1323149c95b27e1fc649552364441d92d1065582b64792f2ee614a496113ea596b2561743e94d1625546885593292a1a1562745c94b236444cf97f13e2849487f27e415670832949189682447126413252d7325a4fca69512aa3249195d41453caa95d0fe888648a2a0a998908c21324b4508ad18a514a999113a2725c9212aa1849192e0530ea48ca494d23a14f1848708a4cc289724446489950460c6545e94d4b5251050b907924c5087152c919512aa4843489927229488949087494d10a501c87f086828b124a5c8ad2ba0b941452a9a304a985ca3a1842949917721c4155522213e918c920d07)
(br 146
(k 3 3 0x18a344444bd)
(br 130
(br 104
(k 8 36 0x12b4b44f8751821c45495510a23627caa92258c4b48da9a0ec259330d656c9a9472a226c9091123212e50ca691128eae899a5e2824cc548489425bc4c9452b25453d25228e63c9594f27e08ab2827d774cc534969512525886508dae64fca294d2225852f43424c2288da5e2c41c49f16b1ac4a44b10d26c9594712e4fd4b051d1946ca509f162434328731225bc2b93f06660c23c3384d4ac8303cae617ca89450ca25c3e8712b627c5cd1126a4a452a3e28214a968b9a1a444b192926a2b65ad3310d12c26a8da3e2b6a68a6aba4f44babe0a3a325c84fa364a49f92d1629182c4aca961e4918b693658487)
(br 82
(k 6 22 0x1061d42b8310839724381f4b927c2e41428d8fea2846cb90b68f81e446d072565c8a1144a883c96227a9488f1361724e87b08f2ac545232222a448899)
(br 145
(k 3 4 0xb905f4cc648c1)
(br 94
(k 6 18 0x959332324a42f8871e424d212a2444ad8145412424749c8a1ac213a0b916ca58f21640ac4e83b2b25b451182445070499721994e0964884cc7d32441c9713626419cab)
(br 76
(k 5 13 0x9982b8712522e68891d1421d42724a4653050d13a1ac5589b)
(k 8 37 0x46c4449783327e12c4f8a692b41c948ab10650ca70ada1a535332444b846d4f17c53c852f25742142e88392b4e4c0829ae22962b9290ce96d25a4f4ae942b081743aa324b446d1d25215c53c8ca5614ea692213a19429d1b07d1d41d85712e3885389c8fa25ca58538ba534510910b64f82d8a72c4b906d0b90da57c5886b08f24c4f9430be0cc3d94e20c5ac7512e60818529cbf86b1825dcae9a72aa59c9c94d37e67cc3ad625653ca6b1e5bc59c830be4fc4755f0b5a56b194310727c16c5310725c55895a6613d4cca1a5e266a397206529c36962a0886919041cb91568d90d29c4bd5f0e22961343e8961ac3d8a792f25a5bc589470fa57d5b27e0a757c7f0be2821983990625c8705ac52c1147d2da2a41da0ea083ea5a0ba6092129a4349497256c3d8439922824cc9f0a12c4298b5a3a20e4ba3e0ab2e4bf91f27e27cbb8972be46c9b))))))
(k 8 33 0x1a4569222a44e95d4440c5445192ac20d432b2534a089927a222838b125214f43453c99a224f42e25393327e2851904cc7d25a24d1120e284a4888afe4fc54419a9e4f54b133097a66a5a8612f244ab0b9a1aa38465112a6298ad9395ac50ca583eae694829c508c521d5d16b05391e53c94a224e4ac93f20e2b25588ea9229e2f8a125a4c83f93d18a4cd410854842360fa86854a322a6a5a224c49e9071425ac94a3e648971110a588ea3620d07324948ab2b617c9fa460535413250725a17ca39492329588890d26c26c4b9a2046c851222743d89b1568ca225283f9192e453d35)))))
(k 8 32 0x4c8a701ad4529613252c3d96742c514a70ea17ca99612923266245385f24209c3a97744c8d93d0892261a4b692f28224d190f25e96a1324385aa522326084c9062221d44ca6e16a26c3294726e16a4388994b2da174ae93d13a4c92f14d42c305352626289492225244cb90889a212129a20c9a9295544389f09f4dc3450b25617a8c85491e5a83449b96a27c418b6244988991724bc9e94a0899368894109f21c9a92907b22652888b12304978b948c1a22f497137494b10991625081734945487f1123150b246264ae94f4dc608af14a4f45392d2328e85e81ec8ca8a4848595f10648c9f92b25e27c2946914b264a4890a7a222969511115049b8870a534442c4d8ae5a80a49b25c25d5916212e8e85898226e508030a6e8e92ea0875246294988b52e507)))))
(br 85
(br 107
(br 133
(k 8 31 0x2d47b04f13e6789996326e26c478c52fe53c3b9492aac284e94219e41496a721062d51b00ee4193e13c7b19ead8868428e6b9832895136284630679634952b07316a1dc970b526ea988884b8b54dca590522454c494c52bc2c4a993325257c6293704d4b533ca9a221dc4294b2fe8981b43c9625fc3d92d0a899e22258a264849491b099a6e4841187b25aa688da9656893056913494bd14a2a21628691d1421849092d0892d44990528211e4b91314a5c8a595121a4e41cc97112484a7929292444b992d0b924cc78a520a978a091318526523)
(k 8 34 0x8689796217a12e11e2f4b50652445484897e2145283d9122549b96513726446a262c64189329a5041ec8ca462322944789917e25433d3114756c9789f2f6534a0aba19ea789f89f29c17e8d88ca262d44caa62b64c48689197e54ca794d26e2544c95e23614e8998a18a21a67a6616a2b49189b2e629ca98c51932fc9994d29e4bca0a422469da2222248d1d1720cf1425fc418b914a29a9b9232b68d95d0a529c4bd3b126265050678868c62fc528bd2b629c6289946c295470994d49f9512924c48c9211264cc9d91315a4952b))
(br 133
(k 7 29 0x4954f282324969553265dc5694d2c60b52822344c98a25ac187f326244649052e69589592628258c970c54fc53d5319e5b8a51122544cc4cd0d374cb85688e48c64d1309984f1024d49b282324bd90523a244528af0c627c918832a69b877)
(br 155
(k 7 25 0x18246c998d5142314438a52ba2e4a692b23a09b0c922664ca72fcae8b90c94cc438a69ba3150d13f2a627cae88714a2e495a3217e9484648e9352b25344e4ac89ca9a8691b0a69588714a52d050dd4ec1ba829512a659c5e8832623145fca9a2269c6aa4624654c5081cc4195312225c5293f3826bc9e8b117a82a565546292929a4ec6aa822563742fd132bc5a88992b1424d48e92326446d25)
(br 137
(k 8 27 0x450928909175ac7327e26c1f86711e244b986aa1a22e5854b25a0891bb1ec4692d35445ccf09123c4182d8c599ebc8329822be2248ba4221a4c5330c12bc214478c10f66488b98a8882b5112fa22e67a52135554998af4e44b4b9062a2252cae89ca7a9184c5112f23243385ca7e222c492314e214bb8810ee114468649828c854c54cd521a53a3622e5243391b0ea62cbc9511022c4b98c511a5949f93128e4644b50d4ac4aca9888a7e12558d1708a27427a8b92b2a6bc88c89b15e51d391530fc45cc517948c4451b1924a4bd2fc5a899)
(br 95
(k 8 27 0x2f2b3854d0519220a54d4f2be9c841559584a5886afe29eb98cf2b627230408d304534914148e9512661515346a8c927a53c9fa9686833d3928a51ca994b46c21a82ae69586a94f256a4858d2b22e4754109986f21a2a4dd2c24e4c5064a3652d3113d13d475350911ba4152d099a5656810d3046aa6653c47886ac61843f9792c28293b1922b4a0a424a419e2e411a41a5645c998951522750511756c414c908152c5e8a0a7e4c45692923a8c8106a982b27651cb585b282b6997141104d98a9a3a644bf84893129a5ac479612f61dd8312a1063d88bae633c54d5b18a888b68319ba2e4415191330de1f8d50c15fca495e0c94445b8419114145089515a31426688ab608893a299550c258c2286f2b24a49e92125a4d4588b94c4a69731aa5248da461aa0a3abe86a364fc9895b1494ec3552d0c62bc999212aa2f4a093523244525)
(k 8 29 0x165465390c123a245171aa33c2e54d2dc2e53b02150d1061d45e94114a82a425244a8990868c14e4a293d0b747452d5104e5332825bad60cf474305051124c8434b7584aa89ca5a21ab99972926e867a6a0a094d2b2524df94731e6bc6796e60cb3a5611ccb97f29e16ea98531264a44351946c434628dd1362c4a0935252485310a089598a4b46aa2e26c5e8991624d4c998325e4cd2509b4444448c9331822645886a8cf4b45e92126a222628a5252374ad10522291877))))))
(br 77
(br 59
(k 5 10 0x9184b8a2a4a1192d49f2f4498a11063443050d10723247c9992b12657ca5)
(br 107
(k 8 33 0x11f05aa361b49689d0e24e4ae9110fa2c45f8af29e828a71321230bf33c4f8c106c50512e19c3e95d3044e92d25229ca515e47d3734419e50d63306534af96f28a2745485095e2fc9692341c48cad2920cf48ca494f14e2daa3a32282908c50b52162369195d13220a42d0707d4ec9a88d912132629491192925749c89714a5349d8994a45391f0b5484bd1214cc0b52c4c1a229888d8a10c14cc98831a0e5ec968bf23250d250448a124a16241a161ec33c13a9185894253cb6a1623d071235ec5293d067a6e8292923e4651d04697a4981062d4c142c988a907d12e678ad057a16969190cf28e5f8609265ec998c54349f82822c282ac61a24988e9374cd0b0934b4a194b17e4652b)
(br 83
(k 8 42 0x3045ca1a524a08d526a16a9887b17a16729e5acb08a91728289d0e229a4a87d1122f49b93d0b95649695b14d504a493526213e4349b9352626897e17a628e924249416e0d127d0546c4486513a4dc5c90d2f64c5190464bf46c828889aa2f45c92126e43529105027cbf2e63a51b3051d0b505f95f1261e49293e264b584fac68d91141c4384e8a7a32c780da4f8bd16a4a49887b1aa2fcb726a2368891d2fe5bcc793711a3185b8e93745dca195918a41cb992d2c65249891924a1ba8e9374ac13d332264fc4b8af)
(br 98
(k 7 25 0x3456328443a1611e53c9d94913ea5895ab6216aa95f1255cc9e93127e1114b4e9099a228f84fd2d2668681d51b4645048392e26642ca89313742224197e5b83751b1124849f8972165e817c8d8bf2968892521a2649f93325625c9b92150c1a24c47496e1d2bf9210de2e44a9491ba25c3f93715e91913)
(br 92
(k 8 36 0x21a0768393f10a2b4a493d276494b717a1b4448a512e4b4ae8959a24c442cdd2be21ca5868ab64dc27e53c348870de2f4aa9730dd3a4a293317e5b92927a20a68937262355410e948c2823750b26648c9e9311524dc9f28647c3f91916a04acb71bd4f017e49a0e4dd052aa47c3694910e5ec98a8214c2dc9294114a4c48f929354494bd08e97350463053d0515a4ac9896e4185dcb897b292464a3a82a19231d2216294d106096e4c4dd0d51265aa3621a41420a434b725a8395b1124c49b8531ba24c5e94323e3445a91924657913)
(br 130
(k 8 37 0x8104352b2dc588b526ea68284d10b6a3228217928e6082562f926679432764a4d123417e60a3e5b97f26e254438a78a10c14ac5b96242c2dc8faee0b150cbf89523e20c630b68cf2d64b4b094d60c2846312a19e5890b56c4e84e9522b21630dcc114221c8596a15247c5a8f617e448498bfa82838398379264a4d509f10a59ca796b2be6148f8671621065a92d0fe5fc4a8931524ec859372951b0b52f40a64e52b3741a2284548bd2ce3548f849a0e224bb8a516a16a3188346c6e8fa0b75355d10d1ba2f44993f2c647c8393205ba32254bf98f2fa4749696526a5344e8870fe4e4889591522c45e93720e8d8515192d46a8cf2ba918958cf2bc4ad33)
(br 103
(k 8 27 0x17e09f2fcd11821d2568af12d20c25d5d08341d1129223448d2112326448d3f1114cc41d3b0bf15286888a4a2425093505690d4443289117a21425cc10a19622445e84f26a5949c860a7e24caf97e11e5549c8c114a524c78ad15e57d470b11ec2b48d10d46c1221b4b129e1e49498f0fa2bcb39aa2642642bc7110a1a2464c10ca2f46aa4617e2ce18d2341c2f4494949612925c4aa94f2bc548a52b22c49f8d11aa2649a868a467487493517e1f49994b25a26a92919285130e94ac256508bf2461c44496d0c259ca79732324948695b12e4cd1d11b3741250de5688e9d22825b8a098250820d370f62dca084f0c658ca592e2aa9188397a3750b)
(k 8 28 0x2d4e914252c94896a1a3543d87f13e56c4b88914a12ea193d0e941c0fa44492830a1650c9e8ad2b61cca58d52525b97a1d28e820c85a0e4a46887f12a56d232622222851f26e29a0b148c17e6893725a8687b1122545689931e0832dc39a3e888a6a4a2849582844a89d2e25ec5b824ca0a3a3a89290d2d4bf1324aca788d2864c5070d142c2d4a510e12648c9b8732563045294726a4a48588d1125e8631d28d84694921612b2dd250f627c5891d25247c86885982224ad8d52624dc9195e2222ba16232a574a49aa5aa462144790721a46c95a2628225a688bd14a21c53ce91521a25692515e2da4748896510e63c5695b296495071114ccbd83da264fc958a14643045f9551a24dca1931266434dd))))))))
(br 173
(k 1 0 0x0)
(br 141
(k 7 43 0xbe9110933a44c92544c4390d33c648832824ec9789f22e5349190716e29e8582fa0a47414141c4f98d0ba2548b8d10a12748692d1aa2c43297729a2b4aa8bd24614c930ee18c3592927a1b4448a516a4c48c94325644cb926e1822dca723e374628d7)
(br 73
(br 83
(k 6 27 0xb70a296b1925245c9352be8986f11ea5931266504438d715e27c9793b23a2261945798f0ee0ec8688f10e2e4a092f27627d0709fa2225c9794123a4ecd529a4ac52905)
(br 157
(k 7 33 0x20e0af20c6b88916a17201e51d29a5c8b9a5a5154112d434a98372aa1acb7112254414c10a1574414bd0d12343451115a1a2494b541c274a512b35474a1633c2bd1710b20a54c9a9292424748691727a57d3311d48c648bf)
(br 116
(k 6 22 0x6b02752929a4d49789f52c5b8418b720e888898d548ca091d08323ccf035a3212cd198f09ea79170cf4ac5c85c85b8d62946a9250f644ca12161825a877)
(br 92
(k 7 30 0x5b84285b92e2c45086893a17f1a23f94b2de57c9788f13e2f52d12a16313e2f4b99230e2484998d12a68295f1f437834458a0a5786094a838ad11d354aa9170acae616e9093f0ee2bcaa95f2962b4a894911224268a1a4a429a4b88722e3052509744d0b2862fc5a919)
(k 8 36 0x48435d2d2b49490d10e4fc4494f14a5044189519230444445c54c494cf0be3d83daf61dc608889ae11e9f8889062d4c795a0cf2a68895e1490fa35c7b27a33d2300e267a325646a85fa2220c998b531e5689621c45c6a91926633c98a4224a44446492867a2e234918b62bc9093927414b354bf1ae2750d05f8e621c5792a21a54833c929ae4cc5a89d1ac35c5e93210652827e8888f26253c9c933182354bf2462645a96202d56b17e888bd2b26787727e242444a5aa68389991719e4e49190732445ca11254ac35cb583552529e26423d172d6a586b14a2d69186aa563253503ea4685a2647428505045c2bd2b12521a204349672d43988d1072842d4868693264b4b39492569f96e48c4e92911244d0b14a50c2749192911a4349a99e069445190464348d64845088124a2748699e4acaf87f10742c1ae57a0a1dd6b0b12822445289d2524949f0af2fcd1)))))
(k 8 29 0x838c5052ca12b25350733c9d93525a2820e628495a0e07d1328396d33c99a3a10616267a16246464d107b1414654308c9069b8a296a1424dd251374a42760e64ed072165b87b062a0e57889083254928344974dc5a8bd4442c407b4a4589111aaae8951124d4858992bc52cd117a5ac358b3a468984648897a5fcb99372aa42c4ac832824cc1cc5ea0e2844386b1112164dcd10b127c6a8c51072bc5c8b51ba478958dd12b304919112524948593145c23c1e51710e4dc8990b53c4a45e82e49095f2c227498a0e465412228f87714b11920e4194f2ce5eca7)))))))))))),
(br 107
(br 136
(br 97
(br 101
(k 8 22 0xb683b8890de18346d372e6584b1897534a884a5551f44dd0d0c521a2949aa162766449897d49427e9ba262365051d0c52624343ba7209fa1aaaaba21a4fc8f835a9e2349793b0ee315330972b250cb683789d9323e8c88a2554268890954c48e9351360fa5289b90d2340a298a9a0ae2282892f1564fcc509316d12224c4da1a554228831c52d020c954b44685d23a4bc2ac4b98a4fc474652ba1f44dc9912f62c5343ea4a0891f49f8a511a4084bd254a433c2f8b332e2f65293f1024a44b54323e252ae8448fa15646a66878999532c64d49294129e25c5a99519e554ae84695d0be5dcaa9330de8982954f2625aca396314722658d5d18b5544cd532ac2ad610cf12e868469310d22cc2e831a1a2946794146c2242e8559021a4c512d14a314ca85724a2d4aea8627e54c4b95514a50c4347123e46ca79134a519)
(br 81
(k 8 21 0x4dc2ac4c4774bc7649fa4625e9283bade11a4f84389510c27c3286910219ccf07310e1f44090d19e4b83591b1fc1126787d11a8983591b2321dc5f11b27626e4ba3e0ee21c9291f22633c8b12d1c44649b11912e22d4306955723a2051b0fe4a44dc239164ec4484a8ae116464ad9290ee2558324a153224ab1554344741f92924a48c6783f92a264588810fa328329412864cc8d96f29e2249b098a460ca26d3b25c1f4392d426245898a1a63ca683485f46c21a988d624618c731234a456d3f12926c4ec969412b64649187323627c19c7d11b4748999e19e0516c45708e0d64489f0ce22c14477092a46cb95610d1943e91d1352248113724656c8989529a056aa898a1a5dc05628b1e4fc224ab23426c26d0d25cbf)
(br 56
(br 95
(k 7 23 0x3f8892a638c948630ee12c4085890629a21e2f846d314b4928a69c60be08826aaa464194732c254c4b52905d2048b08b045a522244296d0ad5d11b1163e81942f9164b83487d26c46c22c5f0ae314408d69125e84c48b11226c2991d10a56ca985710219c6b1221160fe96833c7d1664b49b10a20c2894d11947448d530bd224112458833141cc4092e18a2365e857244654d112d38c45099a324942049b11946c4753122638d97)
(k 8 24 0x10f22c6512627c438990d21326889105a1ac1354d09906f48cc504c4654dc5d21a13233c869191f43141169d90b0fe2046794d10e2162992314e2453725218a2aa544b294d42d0d08b102464aa8fa18a71848a7e4b82689927e0ca878c505a4343e85d12c20c09e4191d25c4285529a2649b04ba5a2ea8692a23a15532e8d96507a13653d1d4c41952511d204175612ba0ca5550d02ea3227850d3112d26e86a522ae4a42786521a09e4f8831162a81748e9023e96a13b2d447c9b14e244448c50e638cbd))
(br 76
(k 7 19 0x5852d12d4dc5e91325208d1944b8771330aa4e4a693f6448d98532e10a4d820c915850d0955042c212c9721e3e8858b08c66449f8ab26646c4d98a30a46c4949b48c5281944ba5a0b412d4dc4b9063e89f91a47c25d0d34425ce3)
(k 8 29 0x22411b5d51920c2242e8b694a56c33d13282102435252c621c224910890f420c9f06926cab05d5840d25592a0a221623a9b95643c9a8911021a4c50ab12a50cb692526e5841e8811c66a42250d5342b2494ab0b121a58471a9a44c448a56441022688692a465550719561568c94323e17c898a72f4534d108c906434718fa1221b14c44485f2765449f8914349a8a6aba13417468a1e24a3141dc458832ee53cb293524a5f49f85532a564168cf1665b4d150450c4351b5542cd190194be9254dc879131444085988b24a17d191625351d05d2762246b0d11144ec1a4cf1f433c9d87d26c2b21f4aa845276495372da47c8988b2b610c1689b99e5e97e04d2760725fa6242c1fc5f13121c48c87a9a0bf344b11261ac464a71020d62ad3f04d0d62c43f82d29a5544082f2948d)))))
(br 113
(k 6 23 0x13b09148c4b96111224a4596307d5444a93129e29c328990bd2ac2f49a95d15a9992f1311124682acbf136968a50bf2c4498b3)
(br 65
(k 7 28 0xc513247c898a311e25c838a527e21c5f8712621a241c51899112464658c54b416654d1d11e2642296312e5048393f23e50cac96126248c3888713e3455d2da0d120e918a32ee24caf88912331465a9a12628c9489515e19c4c907102224658c54ec17e58a1a17e4687d)
(br 103
(br 95
(k 7 23 0x1748b46c1d8970ee0b31469b90d2be1949985f1d44cd250b5a4631828d0d19c2663a8951cc94846d192045ec59a262663784d9620bea36458a31362449d99710248c8984f9124643095614683828c5585d2724b4408634dc8c821a8da6e1744094f23256cbb92d4ccb38712a24949f90732e478b697a14615cad)
(br 90
(k 8 28 0x25a58c9a94d2824743e8772161bcaf89921e08f1a2858a32be1dc87941232535330650de19c3f8770d656ca190b44c62d3f08b4ec1c83b89e038a36224a321c2264dc2e92d21e4bca19411944792e2de838266ab9460e4279070ee2649f07d48c4346884b0ca4943b812d3722ca184744c9352b24587d42c89895112116529072462acb313716641c3b88f2be42c2788913243c4b8650de48cad023c8143423c408ba21a9287f0fa2cc9f8ab14a2a25d49f92e0ca448328894b45844b872071434c89325040de34899254194ad32c43cbd)
(k 8 27 0x15e04f27e4484dc65214184932c61969d84952d2544952310b2ca27c8e86716248c5988b53426ad49320caaa9560ab1bc4c9131662c491a5234432c7d20e23a3889990b2b4a184d8ab03aa8644ca394f0734bc50c4f0928ca9d93f1164c42ac9332c2ad231624b846496a261cc499631161f4a18ad23c1562c45d29a4085781494f133164cb92f2c24c4448af2c655465c42a26558998714ec44c7d1372b449855a328682764a9551165591d12d46432c892261fc4385891e48c388ad2861f46889f46c4942c49192e2b4a309b09942cbd)))
(k 8 35 0x4644497d12a4dcaa94f07a14aa699612d1265845891926653d0b4344f9230992149f9564c425cd12da09721ca305aa162945191a1230eab49772765344dd0d2b627c3f92f23e26448d2510e4fc2f90714f2944689314e28cb68712628e8449160a89572b22c45a95542cad8932da534315252ac4593b2a62144685f2461c4a18d127e47c8393143c21e3149723218c4589b0be2949988d26241ca187113e48c688932bc2acbf0fa2b416925e3151b16942c92885aee2163991e29c9d842c8912ead852a9a12e2f89304589f2324b95a26e3149491b21e1844684d0be56c898a52861f44b8559362d52312509b42c990b4845a168c8ad0fa5345392512516a4d8bf584126448e208ca462d41689714a558614fc48c42c8f41c8f97a04c8ca24c8d95514a2545a88910f4644593f2ac8f9432264c4919071461c43e8ad10e344b3)))))
(br 142
(br 103
(k 8 29 0x9982b292a1a4a49f95f2f69b886a724ac23d4b24608d88d2664ec86b4a9893f2a624ca494d43c4957d087a4a8589882fd0d28cb898125243cb50a34f49688588f50423461123047a1644c868711365894f3625c4d48a32da4b4a6892a924e49e88d26443c4cca593223ca092b27648ca997d11a22496aa2216434878fa25615628d311125443e93717a43446d1321624cdd12511e8c84351b27a5449289e9324ad2f09d11e4bc42c8993913e1844786f1162d51b2842ae4e44cc9c97b2b25353143497886a4a11a8d898a7a56c4655329e0b54652b11b2240594c4869562144c50f1256045a8990ca1c513038a6e5444786192e2645a86529e2629e9292a65f57109aa324350b08da624e44c90b4b442c4949c94b4649e93b256534a49315044f47d0b98ea2aca98a328e24c495130824f447942658929131411325ed1b11a11a6592d29e16d1628d9812d42d48f0b342c13148d1b16a23c3789328507)
(br 80
(k 5 15 0xcb12548c578370c24bc4488f11619c9f93117e28cab)
(br 131
(k 4 9 0x4d89308d1bc5a8831462cc658bf)
(br 133
(k 8 30 0x2962325997f36292892892a72156ab85f27644c9593325a6583ba4615f2ac878af29e54c899a92324acab8853144489191317505f12e40a32b8850442902a68598a098a8d80972ac510fa264cb2b653551065a4a5446283e932a486591943429a4949c9962bc9985f25a52c1597f2ae28e348b30921122e89d11621c918612365c84943e90a25c948af1724f825232a4a5e84cccb2261cc418930fa524a09250be27c2ac9923c061b0aa09291024ec4c9962a2449672b644c958b50fa5345e91b29422492844a6e186a584ca5a12e9c89f2461868d8852563883890d12321e4c83297a4ac4d85911e588dd)
(br 134
(k 7 27 0x25c9f93932e9891f26610a2f828b0224cbe80e4752d45a52f03a96b32c9ea1e084194410c2092a764bcbc88d0ba2969c89ba262fc97204494a89661311261fc4087116a2344b89b194b115913d29a1dc5194711a26ca79395449917d1974c45aa3626e46ca590f2244c44e5511461751930c4792b)
(br 79
(k 1 1 0xa3)
(br 160
(k 6 26 0x183494b594d27a5bc4c9864fd4b26e51c26d232e654c5cc4c92530629ca989d9962cd1b11b4cc19653c9486b30c9d8771365cc439230ce54c46a3e11b144bf05127a478a31252c49c8a5a322365e92b)
(br 140
(k 6 17 0xab93725226211a2893516625c52a264cc2624dc94a969799617e9c88989faa21acb594f2a66048f89b2964bc8116b48c4a4558b910a4dd2530c9588f)
(k 8 32 0x1263289911b102087a3611a4ea621125584ea7a5acc489913908932c8144c2365accb146a4822496a6e59c9f9692d624caf9232de54caca9a4a421e55aa226e4a45e51313a2cc2c87123628c988bf4941128d9390b248c3284ca924a461025ccb2049189d17e4e48d949052234968fa0b5264a796224a05650f4c4a893d17a32859042684b89390e2205a50866e44c48914632c9f94d14a5244687d214c309723c2c4988c510a294498a3102544dd1311324948f94f26623c5192b0dd27a53c998a32568d8879629785c40b513a87a620a2248a313124c4b91b0fa1944948132c91821081214c31314e44e46111e4ac272518988c53122fc4487d14e4a4a48bd46cdd021e65a265c4929865342f92325e4ac6e93911e388988712465f45a8972ccb9)))))))))
(br 82
(k 6 22 0x9d584a093916108d9165e88d13a5050b0fa41cb6a32344464a323e1469181f54117a544b884d33a2e4688810d1234b68b119e4294d08916630c418d115e2e465a7a12911e5b4969392826790729a2c45ca622646e895)
(br 70
(k 8 29 0x11e037a16274478810bea9e2a28683290252ca1897a1e9487d12a6798910a262a688932c8f86793e2fc2526788517e2b4309652e24d5390c31291224ecad95929a20c539962fc6ea3641c19e659321a142ca110b5042b28d8992a244c838590ca47c949432725049a9311ba154b105899e28c9a8a7106284a688912e2d4838ad17e6889b85f2c64a4ad9592da43c9d93529a46c5391f1ba2642b5131865e8619132b22168392921e3745894d1324b523)
(br 134
(k 8 36 0xa394b2ba27cb1955276204b294f0914dc999390e22ce37859a32276419810b312925e4ecaa9652ae4cccb2ac6ea1621468812d564c287f16a619325881750b12252c999532ca34458afa0b093b29626c3f89f1725cc4587d16a5452d1ba3448792b27aacab60c5264aa8d117e43c8fa9a1628d85c8c51a22fc8d85f13e24c8f1464fc988ad1122162be0b4ca92b0e255499840a32948266bea52a889ba9a26e9884aaca34413723c265592ac23c8513a27c5787f10e1cc214a30e210a5993b136594b112f2aa10b4b44985d1022c49913f12d42c49a4a0b14b5650ab1a224c409311869c885a324b819925cb1a761bc98845a56226559254a4ab8630b55343995b11354c584b316229a9984ca362150f0ab37424a5591b1865f82c4408895643e9810d21545f93123228c7533c33d07)
(br 88
(k 7 35 0x5f98621e25c8d89193517e4dca398912246ca69512da27c968972526785310221cab14e1642cc710878990fe14c9f93a4193b23e24c25ce313623c46d0709185999e4e85911e26c6549506f0831044d89332a1a4d10850cf2ac4d02915426467a5a1068384a9072d412ec08ab2f41949142c0ba89946928dd)
(br 140
(k 7 26 0x974b44e8658d2122448870fa48c478ad097126574c28652261cc569251362143885f1865e9072828593f12f043cad16a658b31862fc55856a361134f4810b523d29050a164e885b5215a3e84cd0b15a5e89693d26a46ca313515a91849a0e32a28c3489d0fa3a8a7894996a099e27c09f4945a97a634ce885aba59448c712526142f90f12e32c46c32c32c974d44f9415dc5187d0932b4838b327e4f563067443d2932ccf4c44d56d)
(br 135
(k 8 30 0x4d82149d2ba17c489510fa56c439231a2858a08a58a5a7a44cb595119d122858ab1362d4254688ba07aa698656c5784b8ab32c9909913d4a44da7e0fa3885584d94f42cbd15a28413a65822c439864cc7d16126aae822c4c8ca5a81f5332b6134a18aca823383eada1365e8bba261225989487d13a918948658fa5b51b05595d1364c8bd0ea524bf90a2fc26a659420fa2845917d254264d107d17a38825c715344a42ee4fca685d1a4a194932c978d12362cc5f8a113a5699e9286591b15a0cb11650455a4a94a6213283848c5c8cb494b09a11a21868d953059ab21bc9989329a25456943159544aa8d13161c4be8b942c899072ca5c45093126a4a52d12f0d24793b)
(br 143
(k 5 21 0x1c692a261acbe94117a5352315a56c978a11ba22c4d86f25632c8d8bf)
(br 150
(k 6 21 0x678ab106928b917e2165651b1462b26589d8bd44c2648992f2924f45c88927e1bc5f86130c46c71342344b29711424c49a929)
(k 8 32 0x7f30c27a9484ac48a6e2e44288f166272244ab2a216a56a164fc42c93061861a169497d10a4fc7189d15e0ba12a489563145ca461362ac9f10b46c1231f4be86f29a32c9904d2ac4789f2364180992ad4b42c308835841292365f45186f30d2316a4f4478ad345250cf41c08120ebe85592e20c9c95127e9293309920e4a49b97727e28d232ca1a29a93d2da575410aa9392a25c46888520e8996126655c4e97d2da50c9b94d15a27c8d97e0ab26e38c9993b12629c3096115a5b49f89149414125c55a4a918c510b16a3e855a7a2a2a685697226e388852361bc2e50717e224bd0750c319646c9ea529886790b19608999e928af16a6a4ca87111e2468396505a574498b9204569421222042ac650b315632c971372f42747108121417295a4617a568d108f41c1562650b1bc33ca11c64fc9c931236978dd)))))))))))
(br 97
(br 137
(br 116
(k 8 23 0x16d4445c9612a2554a38a528627e9893936265c2e611a4484b53f31e5ac6f29614c5393b3768e8cba3625ab784b9a2585370a1a5a25a544b8959272524a193b28e57caaa6a08912a1dc8b9472ad3116657852c9a91d21626c598872ac52cd50fe46ca193b28e1f5251252964dcb514b2be45ca39512864741bca8a6e2ba1f45e9314e420c37a364944dd2d07f15f4745e91110e2d44546407f574b30fa224a589a95e5dca193b1371a24682ac488b92961ac4c8772cc6505589e1fd2507f11252d3f14e0ab4442ad25165464538de2baa4a9e09ba325bc4d92d29215ca987b25c8d8d524a6789f95114a4ec989611723551f)
(br 136
(br 113
(k 5 9 0x1f45ed315745e95114b2a24d56d0aaa629b8b692a2ca274c9)
(br 104
(k 8 25 0x13a0a317c4184f10a54c4b47b065224948a523e46821d5d19e61496a460fe4fc5709ca1a0651a43e95902d4ec4dc8d07b114988a54b45ec9b8a532e5d48f95d24654d3f10d274c4896a6a08d144529bd18a1f51925c48d2509d2525bc4587715e19c328710f64344907126e2cc4384d2622c44a89d23e494c4ac207f4b44ca36129169196989714dc2f87b2364649193b03db1e32d2d1291622a64691727e214ba88a2629a896a4a276ae8214a592306a2542148924a5a53127e12c9d91719e2323f82d15e26c4b8b10fa4e89689aa522c4b306907d4a44e8451c4bf)
(br 101
(k 8 22 0x951924d4c691d04e91d2aa296ae9352fc4982496a5cc6aa6229612a9895611a17e4eb2223a4c42ac2b1b12fccb9532a25745dd4b08d8d54c45f126b686495d0c95b48b8811321945595158427e8f852cc94c426224d4b4a44a55105cc9752d1713146c47c9fa66236678cb93326247ca58b30565449fa6e8683484ea62154488450451f4a889da3a0cf52cd52169284b864a625dc4d8389aa46c5284c92a2cc6794f0988be5f86a9122162348113b4949b85a8bf19e4fcb994f0ca3544088a13217c8b8630f63244496f1371149891b314224409569689b8c28cf26212a5984f1832a69f89125a1ecab0449564dc2ad4b04946c2352d0de1ec54497122288d491b25a52cd295d18c51ca9a2e26e228a88aa866b089b93127213c5395525a26e6796123611a4e89111d1141d15124c3622fca7ae245c3f91611a4fcc18be23a4b4bb8bf12e92845c9ba621ecca84e94a2cc679254a519)
(br 98
(br 203
(k 6 14 0x24624a2d2d58a594e8e9170ab4344dd3b1695444dc8d8fa0a73564944b825475191510ca5e88c8812ee50c9d9510bf2753509d07b4344388ea762ca8c85fa364d44754f2a26488691911d564b5)
(k 8 25 0x44865144408690850ba29c4b8690f65544751b26a10a4ec558870f61fc8b8635552d252c38b2a4d49d24a0e2968428ab236408d894614e21c4086f12e2763d8b51534b42787f4342b09189f9561587b12e5e828842856146438aa8f62625384592eb788c898a3a2f42f51b1192748f9251141a421438812cab2cc2b15511425d1713f2f42155b53c17e868c917a4ccab92313a2da6148693112e2f53704514c4c4ab232578c291b15619421d6d06543448cc8b624c88684386f22c3f87b11210e288830c92144b4648ae1514349910d25c2d49290213b4354b0c90bf4b48f92526abb84b8b330a4fcbbaaa17e53cb993f1f426c52c9ba7622459897274296324cd93b4dd7112d21a8583d91d1468c82751d2aa4b52311d26e5e8968bf45c5f))
(br 89
(k 8 27 0x968d8a4a584ab05fa5a52d0d07b0678952ac2151d174b681d2c22941e88312617c538af4641ec8d99221a9b86785fa1a3e84648690a20c8704c50d1946488ca5a4d4228a50b21352902fc8505a47c358a514405a2ac2b23e1346906952c2ac5d0fa26e2fc6311b10d24a4fcab2861f4a589333c11220cbf26e5a48f86b4cc48c5715e29c9d055a1a26c6792d264254b082906a114b29590ce4641e87d14a2249a8528994744752509a07f2545d26e5a83b92e19517e4d49d0a593926659c9d32e6148f94f574a984ea365844889485710625c7d09317418c3291b14e1fc4992a12e4384383ea526489496a0c646d1d09d0c644894a4a07d25c328b543426646c9d23a24c8699e16a1f44e89726471)
(br 56
(k 7 20 0x9888e822c6326e1bc578a719e4e8349362f48b8be0ca22825ab0a324088c8f613a14496855d3109e29c4d8be5846784588a4944883197a22e2f4968f6948228cf096a62224a39a326a33c5f23a2f43ba360af22c8eaa61294c4275252c28f89a88ca3a46ca79532a224a4744910247c52d5d09d50c4ed170912f597)
(k 8 28 0x2324942624744692923e2628691b08a156298274890b248cbb8770d25945dc8d0ae45c831442255b0ab2b61dc3f9552329283391b33c5383493610d4c44315d1624a87b2144b88d85589d464b990d09d48c262159194b44d4868454dc4359d14b47c1149884493a54c9b89bada2f4b0840a32aab1e23203b1442185714e1fc9a87712a2c446a622048683299e56c8b84d8834fc3d84dd312b633c3ba362f88e89491a0d44a52d08d4345389110d1944b84d32414b2aa33c7b434ab88b23246ca98c90812f49b9230be17a9483f93a25c7d095067a6e2a698a1a0beb086489b8be969351374744dcb524611422e9697523a8c822aba2865e8869292663e84b58f494a3)))))))
(br 106
(k 8 32 0xa4865832cab0752d48f90d224418911591941125a8b96849a85c8722144ea628e9172aa25485847486a6294898a460b52244c4474b532c1448313216a4d93512a38855a7226a4dc4183d95712220c9b8bd25a275295841314a44d95b4344488324619685b22172474810b50912ace31172342ae2e696a624f43b93913652423a2e4bba625acc494922e51c9a90b2524e41a99111a558812865544a9615c411d32c9490d10e1aca993b43c4c4b92b645ca7098a1a654c48872725b44689d25a184ac9492164d42151d1025c4ad8a524620cc9)
(br 101
(br 142
(k 8 22 0xab8c582cd574fd510972044fd8513f4e4c384bae616a46432492aa25ac545292aea5825cb32729b8c5a5a2721ac0e2ae90f2cc94ae22722729e8932ea1512057933a2f2314c099d46421ea89391925982cc711124e5492da1721722e9570650ea4488d27e4889f8a59722fd250ab0815e44d8bf2fe47cb693d2921f4204711ec166b59394341c4869252ae2349c8c94a56907114727e4089d2ae4b44484ba322f89f8c921e2d44dc891564a45c8b8ad63082ac598b517ec587d21a4b4d09530e22344e9370715c4cf08d2a21644a4429725289290d11a204448c51928d82d5750711f45288d09321a2e8970572364282fc388975d49d1190ba5582145655f2f617d5725a5248911911922486867a6e46c8fa7211916642939112a88a5a6a1564e43891b31446c57d4b2a24e49f93b28e4d5250448ea16a4989d11626c8f8a50b34b44283aa720e4494972e531)
(k 8 31 0xab0575172a21643a9552929293908cabab092d1664dcd0a6a25a6495305d1227189eada13d38d3112526e2245995312219298848aca2625a8718ca1bc8794919e4b4858fa46c5c86488c8ab45c3294927445c584b288b13f4c4a395327643ca596b23e46c3d99226ea8a1a13145c8d12502d4f45c8cf25a25a8689d2921924dd0b12d5948cb2217e688b08325312b233d9d10d1fc348ab1611613249509719426264a9221aaa8869654f41924c487955434911c509d594aa995292574b0a321191c5350972e42452504a992464b310d42c5842f838a326552d0b299e42ca49551723249285ca324d4caaa225a4dc5987523242cd11312723242644899e46a521511224b49ea3234421468a52232b08988fa204448b92944644e89f90233c44955292244b691f0814b44653d10b2544d4a51a22e48d86492d13a204a49950aa344464a510b2e42148d272948992b24ed71))
(br 141
(k 7 32 0x19e085162329690851c4ad97e21c4993d0bf3244883125f8f63e94f1c510a2f44693926e624890bf112b883d88d29c2fd2d1311622442fd6929e4e4a592d09624c3793727a29c9b07b1312fcc509a8912fc4493934259c9b88d0bf43456c5f2e229c9694f13624c589462943145390f16a4b4488a52e24a481474162929322545549889893a718988c921a33d6109d0968f6598bd4642fcc494b21e2ccbd972232688e7)
(br 146
(k 8 31 0x13a0328b32744884d4d4851311d4b684ca1a1f422c26a5582285f93a0749c9290ab135a50fe0f4b30b21f430a8783d97e86859a328e848b1210a1a23a82de8e8932166e44c9432144b93d055932344a19690589564e9612cc2ad0d1942147d56416f2fc3b821126114418714748912a07d2fc688b126c264a71021815a44e9192626284d4bf1221444489535a5b4538c521aaa82051d2e4204558b91222324485fac20f65890b07f33c4b97a11d0651c49e98f2f250cbf10e144474ab169174b682897a3024e51912a2b25385598a312aa88b99e2629a85f91f5841728ea162521c43e98d2da574448a72d24cc9f931216c8817a1a264688b128c2e423e9191918a43ca593f09e20d1d2da2acac8cf3224d4b089497a42c868951620e25996a09d1320ba40a467185f85596645d2d)
(k 8 30 0x2e417e26cbd464b783915611d2e42f8cf1944e53105fada17c6792323242c529126bc26d9928c464950739361aca70811ceb089d0b49232ba4cc52946214679314a42fc6497719e56c4188912a42c3889c9728681c44dc8112626c57a3a17c4188711a50cb08a513a3244a8a71ce42c28648ca32c210c418a74a5570868e259873895184204739232de05e97e1f49e9671164ecc9933296a191d21a21c52a520812fcab0ab224418389661464a8868c221a9889d1ec04c8ca8e92d0a72da4b4579233244499117e5548c89da629c84ca2e2145e8e726a628a18ab0b24d4aa93117e5885f85fa5226c6790b244314e30e71174e48597121e48c9a957097464d1)))))))
(br 116
(br 157
(k 4 8 0x11d2244d93127e33c858a5)
(br 136
(k 8 27 0x99866c4091b54cb1a3e27c9694b2a251c54d170772aa51ca097322ea797d1368c94d13350c6790b1665bc9f88c96a4942f432d1d25a5445451908b11a29c9f08e93e33c8108ea3231645a3e0cf52d0b058d192351b0a52d42a68e92d5642323b8b353d371330a7a3a4b4a09251352165453f0438a23781f86f2a252898ace27ea9a6e28e27825abf966234b3a362364d87b13f25c26d6f08ca6657898892a9a8b810a2f48911a1cd372362648b89127cab)
(k 8 36 0x8c80894dd1d1192ccab1a25443e87112a23aa088ea4a2fa8ba16122a488eade35409ba7e18c9a88b194c292525e8e8a51221f4a38d112a5449714f5542342fa8e9912aa5449993f06f494c58711aa3b87d1622546894129215653c38966156b7a9608911a2c49c94118a5744a8d12fa1121e88e94a2cd370af45caa9490fa4185744a88713e2f49f94910655aee29a4656d10b2824ccb68bd0fa4fca493723ab188eaa62ce5388ca5a232504565530ca9889ba861412ac2ad3158425c9b020519474b192547c2c4969350c2354b50a08bd1aa4b92f266554a194f14a47c5a9312e40c09128e8b316a4ccb0956504979550f633cb687d14e47c9892d09b4651b)))
(br 136
(br 113
(k 8 24 0xaa89283daaa968a510a3149a896a9a23e1f48d9753222549c8832ca5748b93314a5049193a58c64423ea687d2465040a555314c90c50bf494a08ba26e4ec6495532a4d4a895d22e4cc52ac213a0569695305245c168a52ba48cab15d1363220ca64a6e50447d2309b94b2756d0bf1f408a3eaaa17e968a59230372fc9b95525a36d6f06293e558918bf2bc1944d4c953c16e9194a0b719c3d89b99650c8b89b94a4ba6215653cb195d2a250ca594107d2fcb7855b1617e9185545116e1745f93e07f48c5f8ab0a4275751555842fd1b04fb1e9984dccb2bd590584bf494bd)
(br 104
(br 134
(k 8 30 0x19615cba95d31e58ca689d2725a4d295518a2cc9709b89b84d29a314388ee4ba9608d4dc8b13b1ec3589b12d20c1c51723e4cc22eb18a5a524b42e852ccb35a174ca92f4c4378cf46411a8ca3618b2769b85f24a1eca591f22e3165b94f37e13723461d555344ccb313a09ca36ac9772ba2349f8a5a7647c1ed172324cc0f64ec8d4c48514d1374c49482969888d62c5b8890aa2323d92525a9999514b45c8fb4a13b1ecaa87209fa6e3288d2361ec9991f0aa4644d92d1371f4cb2fc5cca784ba6e4389b8a7a364fcd29a12ba2da4292f1374a4c8833d376048f8b6a660fa5b56311f1594a4ae8555544ed8912914f52d194142326589b26e2cd0b)
(br 140
(k 7 23 0x3295518a134c297521650cc69370b311b1832753111b1744c58d0e22dc46c7b12e318aea0a49454c5509d2364dd4f1052dabe88d9051f44c48d99e0d24dc46d8f1661666587121696896b2a1662744b90e2a64c517020cb314a4147d0a22344b8cf2462863d85293a0f617e3e9374c4134988ca196538d28cf1546b4ba8cb63529)
(br 130
(k 3 7 0xe6ae86535246ca6935)
(br 143
(k 6 12 0x62c1750f0975849989aaa6494ba862a9a262154929292fc2aa9d94b2724cd3713126e8d8948c0aba322a692513a4d57d)
(k 8 32 0xad8970852fc448690642756118a5b5590aa04e9965cc5b92343c8d846c9d53c628274cb5b425265b1a196228b38ca21cad84e9292cca68918b089f252534678af1964ea8629a16d234672965744a96119e1745989d8aa8ce56c17c33a82236918b308533c2154b0de2c49d13614346cb6b0a5f84e88d25c2fc8d85fab632ece98d276282b688d92f50c2693519625ca5aa6988988cb08d29c378552b25b43e88716626212aa693b2ee31eb69532fa5f89892e07334a98898a1e2361685514a1f4c792f10e5b54f0bf3144c87126a42d2d14d2da25a3496303993b2fc9f89f0fe1dc438cf16651ca988da663141954304597e234e4a82276268a30504c512a224852e243c67887174b48aa89d1f417e1da5a1462cc4b12d26c18c398af0ae1bc9987d16621e5286932c9786792f24a2bcb184b2d246c99a4607329a4b42b9964ba620d23884e85d26537)))))
(br 82
(k 7 27 0x2cd51254418972ac54c891532344c50f11d2664153712d4a44091b0731562348b91b1374b4a096129eb689b92923a8f859a1611a175430af0af2243d86716e25c9d4642ba2743984f1224e4c19050be19c9f88d08e9564149c94333ca09292368c82d4cf13420cb7119584c694d074274449360cf25a1ec54d6d2828c95927612aa691b16e1dc9baaa15e6a87d)
(br 101
(br 134
(br 152
(k 7 18 0x192b08574b68bf46455a964b417ebb94b2c211a5789305fb169f96d4cc4dc18d1958c62c8c93356c464465171565355314b4ec584d5137046a5e25e559592da5bc4bd3b15e24ca68bf52c530531772343bb0a25a52c8ca3612e46c9b)
(br 142
(k 5 14 0x5f26612f52c319924942d53711926e8584bc7b2ac4fcbf12f2a61349b92e266678a5a3626e9d959)
(k 8 37 0x4e452c8d933272684c991f2eedf94d2b62b29f832966544e69bb01f55927e47cbbb7ecb82315909bab25f8772b6534a88b31a41595cc2f8c91a4d500a0e4d282d07d76412e4fc828cf0968fe25a978ab0a41bd1b08d0e41a4d5564c085f8b2d48828e224a1f40524dd4b19e6349dab246c3b8a70e22985cc971921669697715e47c8d93317e4889d87d0d21947b0b38bf13f3245a98115656cac8489aa9d87715953467969166b083529689ca3e5349ba762cc92867a361dd850970fa42c4884ba6e26e8d93614d13215c999691ec2544d845ac21643897720a24c9999e2445343295e106b98a690b1dc5508d16125c4149b0ee5cc17d2d30a17e998cf26e5a426ea5b2220a8d834966b691908c92f52c30651c489672eea59372a6948a5a0a2ac4e53b11956c4a49b93b5441923d8b31292bc9da66296ac85a9370f65744d95114b2bc2d51f266928aa9055343069fa162524dc4fd2533c2723b91946d63)))
(br 140
(k 8 24 0x8d1334c4ab14e5045757d09d1942ad250558d6408b293514e9b855a5a14f4b4a09220695f4678a190b2fa4953718c156349311b64b499a2e2825750504e8cf5745a8c50ca614a082eb1a5449b96524a5f44084c45d10296ac22a62a84b58b2fa42cb186518a50d9505754b2a6988db2d64148b85529e47cbe9615b408d19e205371660c51cc3f1535f428c71028a6e1bae218a2b94737a68c858b5153136164b294726e4d4a09252623149d07f01b9664e89f8d60846486787f0b43b8b50aa23426899899a6e988a5aa655847c4c53721e289470be2cc9299519e0cf262a5956614de8b8ab627ed189fafa3189f8449310892cc5a8a318a558930751d06326203a3144d46c2cc46c6902281da364ea621544898d2fa36ca18558a793a85897a5a10b53ccf18b65446d052c2aa82349d1162ac3484f09d1ec408be9752a247c358ca0f648838b7a2d49685505565529)
(br 150
(k 6 25 0x14b2cc5653729a0ba8583eaaa2dc4dd6d4941aa9d8cf30a5749a97122e4fca68c50e2324598ab07d0e21582e92a29a2f89a0b44695313146c9491d)
(k 8 27 0x1bc50c2c93f25208ab084e90f25e26413a8792f1a57d03ea52c68b08bf5045556d2761591323e93b2a2064d696d4dc2c63e9371bc1a4ab02c93a9a83e96a13a2542ea9a0ba26e408ab244156224949375f4b684d15424413f2744183292e154891441e88101e97d26a244893142242905130aa08bf16a1f44dc994744745b489089274d54944fc2882eaba5b42ac505372e262c5fa9a0ba5a80d517eb48b552c514748b89fa664a43882e8fa54c9ca623248d81c49d10213a348650aa1924945d1534742753713713f4ec6498b1292cc4a9172623e84a931133494628f618a1164a93612e12e9285d4971bc5342ea622dc8e96a2763242885d23a2369897e0e63548d95d13a2bc3d82897e2d24086a8aa1f48b9128f81129b8b509a4cc5b97b286988810ca2da4b8551324a40c86923a5644882f8fa4fc5587705fa62204558771ec8d09704b89d352aaa3e53505))))
(br 98
(br 134
(k 8 21 0x14d13123653c97a9629e9d810e5991f27653c5f829324448b389b645390c91312c69993b25e20492ac223e4ec8b90b25c4c56508117eac8929312362145195613b2d4ac93910a2ad5104495928656c4d97329e1252fc8d88110e4bc9c899214565910b517e5356107b29c2649714d3254b0ce28d7d0bf15628c5a8988c917c328559320d69f857a165444b838a7629a4d89f8b22da25c5a821156204489120e5370950b0afa624a8b5a132b284481d262ac84d4b44fca191f09f21cc0899aee2a24297514353c978a1a2e09a5d51b0615841ed2d0a342d19)
(br 140
(k 7 25 0x2744283d95613e2b6274459832fc4b84ea4a53c4389194b47c538ba16685a3a5546a4a78d22fa8b89109d23a3e84eac223a1f59d15b4b42151b11d11d2142e97a0be26e0a29894f22e2549297e2d4348a991b17e6490b0bd26ca3)
(br 141
(k 5 17 0x19205547c1dca789b17e52d31216a68890fa5945e92d2b247455923)
(br 150
(k 5 10 0xe61942f42c262525246d68e22b24fca993217a5582b692ac23d91d)
(k 8 27 0x2142fc2251d1221a57d1235bca188e8e228c4c85f8712040f47d09d2f42fc084ab26c0f6918711bc2fca70811911c49703d0fa2040aac216607148ca197e1f43b8a71cc134b54940bf4ecad88b13653c6d90b14352c4389894343c20d6312e1364c88e8812d40b22cc5faae2f6c885d0ce1cc878972ac48cb694629aa8898898af626231a6615648d3f4942243ba5e9b83982748927e9d94108922c4fc530ee106a785fac213a6484592e0a225c811711164c8db0bf26c0a25f94626e28c8e96a2822747b47c28226e9990f0a655cbf1064fc1449d1612041e8a696a17e8b92f0bf5cc9c86da6a3242828e86b2725dcbaa465942969f9b130e58cb58671464e4b0aaa2aa45d432b228636d4f156a982825ad3b1662d6a587b27e48cce9911b62049ca3e42ca19592c25d44e4a09230ce4c42687132a5c49aaaa10f27e1f44d89747c3d89917a5649d22e2ac65)))))
(br 95
(br 134
(k 8 31 0x535332522cc51c1564ed3328e4652925a174a698106e2253112e16e4dd3f098a768b89fab213319e414a591608b2dcc09661162e92d2aa4fc3f82053326c258971122665189ba76a1828c67a665a44b898a322cc4dc893025544ec9ba7e2628bb421372765fd332aa5444ed4f2b224a8baea16d0d6a1851a764b49284b07e5fc5b85f4a3106494ac89d16652cab22e2b84dc42a7610aa583e0a34dc530ab05b5312c25758309a5dc449550ab4648516e1163589719e5644dd3b19c19e99ad613132e9996d14e52ca8898a7611296844a2e25cbaaa60511361664294b2de4ed312a2564aa81f0a65347b13b2bc55414d3f27222cc58a6a964cc9b91913a2dcb48b347c0a362c5987b27e18c1c8cf2762dd334741bca583d8b22768f9a32fe2742553716d272678e690a29a0842908920c2244d0b4ada8e89cb223224e4b314b584535330cf1669691916e4c51b)
(k 8 32 0x14b07b14d251664e432e31a6214f24a9d9554d45048113155c1415553146c4a4a988d1555b48d96e11d6252313b54451c30a559066745e82c89a4b45185e8e20e21ec7d14e0ac2248124a08d2d24e4ab19e26c5a94b13a4b43884d0fa2825e90526a494a8a6e11649435a9e13f59cc593117c56ca5aee05d4c45596b1461ec48ac20b223a4282e81d0dc5e83e90223e3186913a654929812c2554bbafa15719548c4893514e98a522aa1c49518509d09a255ad386306274274ab22e5dc5184d65cb0844a9eb68ad94b23a5b84693107133c4287b17a48d1b46434629e4d57f464c8822d312d6b28a9ab631a9b85e89a2d69694d30a554328be9372c25349513136e56c9996f4941cc7b1552fa45c9195b26e53441a362aab6892a76a1959))
(k 8 32 0x8c89712d4c4a680e29990b2b61342e81c4c94e4a689d2a226c928a596127e19e8596a21647497093224474ab014a6e1f482ab2129194c89050a650c8501f8ab4cc85a5a868ac92526a50464ada26e604ad95d2a655ca09472da4d49f92d2b2aa8868f60c926e17429867434428ab19e5b44e8972aa5049aa620238389632aa2bd4b4a4ac95b26e6a4448c4a724942649710a0d255899ada86892a3a21a98a5e2a68785ad0d0c1a9e4a4a6a961928e89d12e5048793147c08b2163289990b0ba6484190a47420c6312e192438cf1332d44ccab0b1a862669793f2da3da1a115190988948fa25c8f8a59322144e51d08521caca1a534a089d099a1a8290f2dcb314d14f1564e418d1d09c94728686ada1349a941192192b08558b54c4194648891561349510d47c2acb687d2625049a92d16a20c8fa3243cb30ac8ab2cca696f23e2dc4690f0de27c678771361092946c26523)))))))
(br 101
(br 142
(br 141
(k 6 20 0x4885999e4349c843d690ee2dcad89b90f16a8688d17e9884a4c09632722dcb395f0be9288942c4a4a0b2e2623083b8e2262d088125a41452971)
(br 134
(k 8 31 0x13327659c2325353d3165749d89da922ac3f9a12e659d6b133494c295b28e0bf5448ca7e2d64ec2c6c0a7e1fd292b20bf4fcb995f13f52cc585fafe1944a56909749458d4707b4cc5989fb0a24aac8a5a7a29625d1943c2962d4829790c92b2c0a9a4ed1705a48125d3700f6a693f2b64954b2fa2cc4cd0515f46445d53544acaea23227e4dd8142c12e102ce933544296a6b0e27e3f8d0ab6266558a4a6e1226495915142cd513b0a26788f89e91f5345995b15142c654c91196f452d8511f32ab488cb62232183465512d2415a10998a26784cd195b49ba7229a354ae9752b64e4ac90b19e2d62cc949652ba52467a323084a4af9512baa69871294cc9f9390ab16a9287f13b56c4e55313345c8ca6221e534c497520a54cad93911907b2d422c7713a2ac0f69891a11a22c651322621565988d2440ee0a23888d22e4e45ec812d62dc4cae60815d5190161029d92ea589894d2b6d893d19e4cd2f)
(br 140
(k 8 20 0xc589a94145c948a98ab33a988c51311728789c9660a26789fa4a12f62c23e59a52316c289791220a674c5aa615162d3909313629c4b859122504598b1ad69f89499e0772cc8b9563162153110f31422e4a58b2824cd2552c33ab589faae3149c90519e2cc92afa20a33cb493f1224949885c56b27231459a969b88b8bcae24e49294b18a4c4c093756c2442744dc9993f0c2328a512e0e24487325a59855d375e4408a089a3142829ba4a27e2d629259a5245ca395b25a205510cf0ab2cc3895112e07462a7211228e4fcb30be09fb1ab592e29e92837a1e2ea1689b2e50b)
(k 8 29 0x4bcc38bf25a5649494f272324c28c508915113f27a878a616758c22939081274b995633a9988ba5e61d4b18529ed88a385054f2e645d0f1124cd0b17d033d0f544ac93917e275251291f443cc51925e4a0b022823085b93530a324628e205991f28e13a9f92f4943087143ca6a9202ac2285f112a595725e4d4ba94d362574bc8a5aa29298b45c998c92725255b0a59574940feb5a1e62c97892b02324504a894d216614a4a724a496a7610f2e494b421722969eaa60a227aa0864ada8284cd4d26a2ccad9752ae4bcaf90525a614a48878b916e2445288130aa58a69751062949a8d525e2349d2724a571010685a1e2fc8f93f4949d86125e33c42d2914a4f4d09712a65b4505330e220aa4a6e0b53021f44e971282a588797207f43cd09712ea5653f03ea969484494a26e4689b9254cc9c8a699233aa992d11f56d31))))
(br 152
(k 8 29 0x4a46a94d1c6232a191b0d559433c8ca6a1c68f81c5194f43e88d1a256ca993b25a27a4a4b089d27e56c232648325194a4c6aba5642868c98a2245047d25e1c69285a8c95344f5690a1a324950f18d4b429a4ba3e0e25c871871a528d82ace31929d82247110a234d502c8c512e43cae8890e68ca6a24a5343e9332ca4f49d92d0d254cd145c12f52c0e561354a982e64ec97a1e948a3a2e19cd695312f2ca1568ba7e2e6c299222e3b8a688ba525f8a1a7256c4a445d4d1aa9989b1591434a4ad95311a678324192998e225ea596927a5441a90f1331a4428a89532ba595174a4ad85d2728c85348d34450c6aa6e04aa96174ad95f5cc9d9330916144d8d117e1aa67a4a0c945c5fa361594ec9996528e54cc69251a20ad2d4344946aaaa19e13a2864693d1191dc9a88912a23264a2e2328d93b0fa6346a94d25a52897846a362e4db)
(br 177
(br 109
(k 4 9 0x26a2e471a1e4cc8d93b27206f46d05)
(k 8 27 0x4bc85862d0b23442d292ce26a504a49665bcb0897aa62e48d93b0cf10241433c408825841a45f8e25646893a13a6282a28c9490c22e88d8892a646a3e13a0d28c855122294688b92a646c9b91f13425e50485a1e224b28a511a086688fa24a244264cf1a22349ca9a09d104349492365644887d26e534c911909ab68a994d14a184878399a22769493913a2ac55cb915746c1c95915b5b4538715052da5f4a997918a25d4119e5844888127e28692a7a0714f43b93f1561349a94126e19e23e302a193b4f49b8a52da5549f85913a8788d3544fc27ea189fa76949392a263cb381929f9514a51f08133c2869b8ee1922bea59662d64bd531292766895b0979929985ad2925e0975ac4995926ea895b272302678948c282832ab0887922234be8490d23445c8854a4a895b4640514a54b2924e44a53f23e2fcad8b32669289c82c2648914fd2926620a678d12b6494a6a1625e4151b4344f4e3))
(br 157
(k 8 31 0x5ec25aa084c9562542c8b945cc59331b65548d9512e259444885a6a43c25ca514135436d4310f234a489c8d547c9b867a523244dc14a8f87b5046a89d07f2e49a97512f1728b825cb913a1944c9751aab488fab62acac8a0a5255c22d1b27229a5448925a42d0509b93511a5ac9793317243c8d9291225844e93927e8f92d2166886486a8c581ec21e3f882648b523e625294fd610a62b28b894a7a2725554d13318543d510c90fe5f9370aca5a5549b95156c4d83889492e8282dd1f2524dc9292f2c24fc9c9591054b4d10c905652d62ca19492a261cad8aca2e5749c99724a5345a9373324b93342c8d81c5290994b44dd811591026a8be9a246c205251292342354d12f5249c83497e67a1a11725c5f91b1124cc3f8af26a4a4af94b26e5546289691f414e3)
(br 130
(k 7 20 0x4cc8f91719e2953d087a7a6888d052a5e5bc558db19e54d4104493a54d3511b2d69c89e88c9732752908d544504a89291f447c978529a22cc4495122e2ac679394b45048d9c61a22e42ad5d42cac8c091b1a24bca190b25229e4694d2da1f49690f4dc26ea888da5a534c093922e5250d)
(br 154
(k 7 26 0xb5833d3d56429e208812746889f90646c3789f97e10b0d62cc2c8c51a236c14a4a2694d2aa141194d506b09a082ac87b0ea534ca8892d41b635448a4ab682d0408825344487505a1546887a29443d1f0b54a43888d1920ba50408919e4bc4b882c08a50a51a4811223441ac6891a5b4344408914cc33c94aaa54c6da3222e968e3)
(br 100
(k 7 29 0x4f4a79372ae47c8d9332922cc7181f48118a4f4bb9572365a4ae8e31295344653711947ca494158452813225c268350531d49ea1a948850ba35446862a9a55c8d93323e294910b22324a88c8e207d23627e85ac218ac493727a5dc6a94d32a2948f8950e25052d15d11a5343eaa229a5049e9371c647d6d07152f2ce53cad9852ca574aa93725a5c4a695711aac89fa324cc216869661eca08a512a1c48d96d29247d39)
(br 146
(k 8 27 0x10aa693d0baa096d0ab14d38c4191b2526a4b49324cca49392aa2823a8a0ac215450442d4d23636c978cf1124a481085a1e488a68b535445d511613025455d09910f166948fa22e9688589727256c9695123638ca588b27e9b83e89d11256c7198f2925acaa9512664dcbf0bea8250c4b4ab2ba554718859aa0ba5c88589946c174890910fa5985550b19e054289511aa94887ada0baa685250b31e5e4a398529a50c9c95d21e144604cf1660ba5355117e12e42d170f646d0d02083e902a09291123549d5642b29493726646c2649f8b343c8585d3442049f89e88145d19)
(k 8 30 0x3544dd81091524bb8712e25446887d0435170fa59cb996b2929f8435432a259c2c8950e22cc3e9492d64b93715d21e859572a646c2a2868711a243c4899e1ed29042a525289495550410aa18ab2b65ac8d9492a24dce29892ea584a68879323553d097856cc984cb7a9fac21442453717e4f5591173448d8b0b121c43550f2a6534a088b94a50d2d08690f25a978715b44a451cab92942c9b91b2e25941ecd50e2294a0a72094a3285a6625e6d8b492d2b654c6da3e18a2fce3)))))))))
(br 106
(k 7 22 0x390ab42c9489b0e213725a5c54327a08c2393123a4b88692a23a8f9350408ee2452f28248c5848f88f96a2465596321652c8e94345c5385c91d06f29c8f94143c4f4c911a08fa7a7193b2d24bc949232b25249c9510b247505)
(br 91
(br 113
(k 5 13 0x1c45389714a2146488b8fa1acaa8b329647c58c8d9172b253505)
(br 95
(k 7 23 0x948d108b163464918918d6344a69611294c452d5313d4ccbda2e2a6b688bab22f65988ba3622e9685988b91b54d1d09d23a9d8e712d0910ca9e89d09d1f4b689707f4ec2cd4d14d474aca0a04e93f14653c73a3212c4683b2725bd5b2362cca697b27610546c929a225c5f0a6a1e2628d8b314b4a42c525098a368e861c9884e4fd3301ed3b45c530c90c91721ed312362cc691332368c80444ed7d0568b83b25c25c8e8538974ec8da3e39d0d)
(k 8 34 0x8b13136c0fe21ca6972232418811ac3451b0948b90ca4c497835a460bc96a324944954d0831c46d8e716a325430918d64e88f8a60be39c4ed0529c1a248cae96146496a1614e1a24145f23a47c7388b12242d0d08686b0a68714148c94e21a419253444089d16a3247391d1ec34425242d430b94145a87509a1ec3455321a418db13a4b8a1967028a5e4e44e8b12a221cb288592e2669e961282a793f0d2216614ad9892d24e4ae84d27a4fcc9105264a994729a43cac8a50d104bd0553c415390d22868c820c348712ca21ca4a169f8688d651ca9a1a55ca090f29a1ec8d96327a94846c6488d9a2ac95128643c8c83ea7a54c5c94d2822952d26a48c43d3114d1724352509920a6d8504869292a28289916212e689612ae5345288da1e4e49687b2622526493524a36d1f0435330d61eca48ca1fc52d1b23e4c4434832ae5344b92511943c25e999575c43094114a4b491a3a39cb3)))
(br 81
(k 8 24 0x918e2204629592765c90d23a4c44154d0b921a928cf0890b92d44d89507611c2f88588e939314a98470762c44a93125c528db06f41420a2ac28a324342f8d633d3709f891936829a239c474c911a45c5ac4895114a2049693b12310d46c4b92d27e50c2462e93526e294948ee21a4d9a2232b68b8a3a4e49285c8a1a328b868a62136628db19239d1f09f9591943582b2869a23d88ba3211240882a521054646d94d10e2048697227e37846a6249462882a3a22e648e729c08946c50d2912e53496868a1a545051410e29c80d6b190d50c8d92d45c28694a6210546d590449434149c94726a5c4ab9612ee204ad92d19e4a498a7625221a2328d9a21c4b891f0cf4d4408972c251ca088da764c53716b11b1055350d47433cb595b26a5042287125a2f48f93710d46c8ca4a39c4e41725583b2de4f4a99373160e2b594d1362624f51b09ab1892ab226246892a764b447d1d48cbf)
(br 76
(k 8 36 0xb10c22aca78832865a4b2ab221c678a52a65b4a687123a23a9985450d2d49e89511d58c8f93528248c4dc42d0d0ca4e43f93d23e10d2d51713a36c5648ea4621a4d86daa614142c4a9230c25598a2160d64e9a22164689d8db29c12929e53462ac247c4fd1723a86895302544a08a5246648e70a7a1a5ac9b84190d18a4b4b589b50c25d0b2a62944945592948c48d1f0b336c9da1e042c654343d93329221c9796d27a2442450f0b147c5a87d2cca08a524608f8ca949233442cc9d12f534434950d155c4349b0ae2ad0508ba464d4a593717a414e30868d1302324a08ab2cc9a91727647491887a4a1fc7191f02c50d5ac2f8d11062343fa9e18a38c9f13d4a45285999e39d1b)
(br 113
(k 5 26 0x5fa9a2f4cea4a594b696f0e25a4968a710e27ca78c926a52caa91f46c2150515625c9b93d)
(br 141
(k 8 32 0x494879752ca2e4a09791022cc628bd2aa5c4a4a464e4a79372161bc10292956324468a520a10527a2fcb31122f420a68ab643c378811ce614648be8d116650c9288128291868a722166288d4642522c525232988a685f966294468b12c24a4a088118a4e49293147c1629294d33c15648cd09bd3324e4c50821f4678891721bc3292914a5c4388811622346490547433c2c43ea0a01bd0566559344a3882a760b129e29c418932cc26a3a19ec8882a2e166b08711594c43451911d2b24144754925e29c8591f2b64644891a20473a1a02e88d414a09a2584ad93925a5642751725e21c2f4c526224a538829b63247389299e14e8e82ce8e9054e4b296927a1a2ac8999224b48f86049ca0a51c8f9252964b4af8712ee4753b0d14c44096110523a9782fcc931473a1a0fe434558872be51c978b31221444e87d25a29c48c8d2ca4a45e8c919350440961116494628db21e33c39d314647b)
(k 7 18 0x2fa1ec9194121e558be906644329430891661ec9f88346420ca69a20b950c5888121621d1711929c136204ac845a2e9194f112252664b687b2b61f53108ca465c8b7a3a2fa5581457d1a29d847d415845ec45d3b4349b8d8951322564b095b27646468a665f8be81568ea665f89ba863442fd2322e2f4cf)))))))))))
(br 137
(br 115
(k 1 0 0x0)
(br 113
(k 7 24 0xc90874cc8b95d11209d444c51324a49294b2460fe488a508f1f428d071362ae1f4b50bd2c428cdd15a1392b4bc94f14e4cc589552624d4928971423548886e9565789284ecbd0d28893f16a2841f4910ab0f6518919173242b48d2fc21c5f83f92652d1b13d0a50e617445c7d3244c49297e1564c85aa6e2b4cb)
(br 103
(br 116
(k 5 14 0x4649b8a98d543c4a94f0d5284464ad2361963548d931234494b10d548c494d111d2cc53cdd)
(br 134
(br 110
(k 4 7 0x27214664965126474578b5)
(br 106
(k 5 18 0xe221e444509631261c4c0869262658b526e4744488f146222438b1)
(k 8 29 0x24a50ccaa5226e568930bf43c858689950b19372ca14d29216524558610ab21e4fc9c89d17e63cc2963584148366674d14a45591aac83f8991443896d15d604cb0692a29882fd3115143d1d10e24a344a1893216264b32360bf1665d4309a11d44394f0e24dc4cd3912623c8b85128423423c4699650c438ab22e5a8b0aaa10225a2044c95526e58c5088b898a529998113307d2851d16a2c287885a7e1a4cb23621cc90bf16625a3e8af9122144c89d3621c44781f5312b64e49689ca9e6489c91b58c4981a5a526c156658a6117324af07110a17e42c4fd1d4cc9d8b6ad625c42cb515e9b84a4bf2364e45792d16a6882fc9b2c65745789307d2cc5aaaa0f628c4a8af1922242c8851364384c842c9924a6942a86931e2252d29e45c8d93311e28c598b513721c4995a8882cc4ca224749d88707314c378d12163248b88d1462d4b1)))
(br 106
(k 6 26 0x988dea5850a9243c1424d891322584858524ab17450d2d49415e8e8a62544752909688ead2929910a6889550532740de99a6e24a4c8710ac9290d250c8589d27e4ec88a4a26cad0a12624451713d2d4cb2462c45e88d)
(br 136
(k 8 29 0xca12d2324e5291024c44dcd124a45cc496327e23c26e9695662cbb8aa9313248d84dcad1a22249991b24a4644532c4c4b288c9a25dc4c84995a1944c52511e5543793a0ab2e22bc43a5a2744c8968fa3445696606501d4ab62d1932c228851322742992d10e2bc4d87129e1f44b96f2368e8b28559669185991d41c122475252aa41c519622f425a8c83e83e8c645c3b9594a4b683786588a4e84b5432aa13a68aca0f626c26c9d4c426c8b8948fa4c47f09893a5585e837ade648389171a2214b10df83f8950fa92a52324ad87515641cb30a307b2cc4c4ab1020d2aa8bd62c2ad1d1290f64b4aa96d09b2f4b089123c50c998a5a3a20426cb127e2440acab2d664ca893b29e2caaa8bd15a9b84294f17a4ec5695531247468a365f823c7b23641c1c9830ca12a658751122644b8948952366889308929421c4510211257cbf1621968e8859562f4b5)
(br 140
(k 8 30 0x11b27221c294ab13a1d424a5191b2da2cc2449e8d24dc4e95332a252b28751562a22ac4ea3a6849c88ea6223a6497e11e46c81143236b888e94213728d0b0a196a11a8d89d3445788e9262660d2272468bf12d14f234c92a28b89690b54c16545d2d1844cc325174744cc2951d27a9b83793d16611a1b9310c29489e93514aa1899a3623a5e459991102585250a52da554a18a126a6045c51d322584928b3037a7298aba192194224ab21e494508b3055a4a8e83993a2284893106e2843a840a161849b13d11a15e529a223a344b532c49449895a729181429a91a06f17e24c7126e42c24c8591a2f43e85f84699624cb391b28c5a8874a4495230cb274478439665686494f14a5ac408b513a46cb08ad26634507)
(br 131
(k 6 26 0xa5a620b3ade989514951d3120b323d2b11d4b4a188ea76204284aea6e24aa7933132142649551312a24945295526e6444e8a11024b53d12542c5e89515a344b8961)
(br 133
(k 4 12 0x1ed4b2ac4086f25a2b44b8bd2c2928d1)
(br 150
(k 5 23 0x2fc6591b4e43298913937499a3a2f4488b11025c4c89231322b4b59291a250c0bd61)
(br 176
(k 4 14 0x43ca895f15a654ac87517a328293122d45096d)
(k 8 33 0x3742629e8dd28e8d89e8b553cc084d9622a6a88488b127a4c43d95152421ca789e95f16254494a6659865a2e5741ba9c93215e0910b31a52926a2c414c752862044e97e48c254474bf1464b8122c59790912d2599c13622c44ea3a0a69882c51d6e42453b08548c4084e8b30c2204bf0a88ca4a8af2ac32a22b22129275551550a248cbd0970d121cb50518bf4743e9c1362644a88b50a221c578d127a5089189123a4c43e8bd1621625fa2e9282a626d4b10e2945e87f16229659971474308531252d444865a6e2344a8a11ba1624949913702b374aa9460fa2d56b026c408ca929912722946488d1422a26e9550a62d4ab14b50c374d8a2e0cb46c474b335650c5f23c0c58a10d25e49c931112929961ec5188f0e226264923474a991713a2045288d2aa1a50912cd2532228c8d88114a4e44795511a48c64a522d44a8af1ba2f4a18d124c10f1cc5789b10e1265989d1a44791b10f4d45e8a109148cad))))))))))
(br 82
(k 7 31 0x4cc3d92b2ae2444cd610771d5191534c41cc8d2ac9d90f14f25c2c29696d31e444a5a2e2742288b08b919254468850ea2aa18851111274578910c21145a99211123e4681bd71474b093113a114e91512642d53d0c90c2204858fa23a254b894b23e43cae88b2aa1f44e93d2622622d4b09aa5c99621c2ccd10fe374588bd)
(br 101
(br 106
(k 8 24 0x8788884d83d8ee0735a42f032115252aa29e9693b1112bc23a57a6627426a578a611285898a2e22211299a6e264ab10f2b422e8691a04aabe45cab4a40fe1c4a9a621743287721622c4782108227e308a10ea45c4c88d1021122896a022c7126a1a51d13a29c468b54c429c4c422caf2a629c9485315665ca5a2e86838b0a11ebb8651112544349309542ca79921472162d51d0ee1fcdc9ad1026244c959342644b89612aa4dc4752d09d96a255110af23507)
(br 146
(k 5 16 0x4ed0b29e5dc9a9562a28e8598d24a44448e96a23a9891f27e43c838bf)
(br 92
(k 4 13 0x614968b531a5d4b295521a8596127a55931)
(br 77
(k 5 17 0x2924352d23a2164b91b2524f4ab13a2b4498bf08617c98907)
(br 100
(k 8 25 0x86825a8688d2be4f422935037a7214d1d2e25444ea2e4b8b08c661452c9c9352862d4a79512e2554a493b4a40ba3964752d1221c45bd5f2862141bd1126a2a2949611268b838ae2252998954c42bc0934ac3a98328e9c92e1444c4bf11d5acb893514b44425d6129e4ccc28ae09d0e6988959321d45c52916a27a9993f0ca1dc478f62aa27e564298b50d28695129e4d427e509853025451d2668584e806f4eca7aa6c390b4749991b41c5bc42d0716a22c9484781bc7518a2347316a4b8a795e039a5a5444a51d26a8b8b54c429c578f68c825d0b16a16a8e87b11629cb3048a622cc4648b92e13a264a795e2d4ab)
(k 7 39 0x1661222161d22223a465474b294b133654c0885aba1ec4689d2c215e20888ada55445d5912d2649d842caf0965b43387f11e628950994349e84ca52b483789118408a7493b2be314a49372aa4f4550d211e5995602995e559422664446295521a1569688d15a9f88c91d4c43e90f16a2fc2f907))))))
(br 106
(k 1 0 0x0)
(br 73
(k 1 1 0x111)
(br 81
(k 7 33 0x8d88b92b1165249e83da324943193f1360f6948b9092a3a4444d9351554a4b8a462762b85f11d41c478838888de9b91b08d2ac5e4949ba5e8a12622cc2223d9290c60be8b8379ba25c599230dd50c25ca70a741cc904c491444a18dd292284a888115a1ba9c89711249459a1a5f8d121621c4c8b1)
(k 8 36 0xc504d85847b2f44ea222cc13a2f455a222cd230b5594a9813a2f52307b2ac3ea22156a9916362478bba3224616308a4cc9b92d2f49f8671725591b16a1f4b48831293748f81c5114c4508b34742226247b2ca54c8e84514214517026c59a225542882d362044b123a5e49b94323609b4453b07b22e3a85f29258d0d03d8b11062042893d1192444e8999422628688e88a5e4a78a791e1849f95648c578431ba45c4b85f0e21f4a199205ea6e494969330e65845c93654c8d88f1928388e8a121a4697e04598a2d43b8b12ac870c542c5685a8d12644ec9486f11e274869371424646289912245c5c88d19221ca7)))))))))
(br 142
(br 115
(k 1 0 0x0)
(br 101
(br 82
(k 8 29 0x11e6a92d13d47c3b8af13a41c9b88392f2664dc55a1e0a696d23c3597255c878af1665c48f93725e4a4c09a92725442ca0a23423c8286aa0e4484ad412a241cc904992d4c44d88f1072cc649051564cc3251712e678b69220cf1f464a2209a4ad0b0c9037a1652cb592f1922149c95645c4e83257516a16e559072725f56d2e21851742969b89716a8888893a2eaa982c8ab4e42a22e8821225057d1314ac4d99e2166152910219e23c214c90421bc2ac890921844088b16e1562242ac8f2d6216a089d16e88811ae2268a0851102828828614f4504b693d15745c8392f0498c2b885125616d5049f9515d45993116a5ca3212e42c102ce8973326d49794d27e2325796d21e8b899a3e22e4e8879aa2625c8112378975a45988d4dc104990fa5f4e9)
(br 92
(br 68
(k 5 14 0x87a4a464598c526222e8f88b17e1665a89587a41c4e87d)
(k 8 28 0x2163a42cd1f21a4ac0ca4b8459660ea3788146410b17c4ccb34649e8850fa4ec928e925643c8688688ba3247c7488f6848d94212e3a486a9a020916828a094253c4895109a2829f9250d28388b8cca5641cb691f29a9684ac9295325c58d072fcb716a0b71022cd411360e646c9f94d0c626c418af10245c9111e0ba204e91052841d50d03992e628852ac05d45c2f96e41c8d94b25a4dc5f8ab16a2cd3110f27641430658d4b09a4ac168a32a62c6378504813a482895a1a4b88fa5a25e9b89890a04f4ec8280deb1a962bc458730ae26c8f92e25a084b712f16e2622dc4589b10a47c57a764dc0b2b6276958a989a0b74ec8288b17c52c3723606f2dc6341c5c48792525a5450b048a4a26c268e9256559aa06f3542688f02e8b51161149c82d2049b9592da524869292623149692e18c598692322161949793b27a4cc8d94b21e122194479aa5c48c8831420d2598752ac2045f08141c5f886a0a27451))
(br 87
(br 106
(k 7 20 0x3250713b19e2dc8b94222e13d54c989429584aca14cc5581344e8810f633c308408ca0742e9a90b25254b0a14ac4c467a6692859d254442c620d2520e85829cc913221e8b87512520c45cab13117c52d2b13129699899a1612e9b89999e13b1ec9793919e4acb193311e25c948290c282a1a102194958432664ec4d94f13924a3d8cf29242ce9)
(br 103
(k 7 21 0xa10c2144869970c62dc3d8558ba24a4cc910a122c2849d0634444c84e8a12664644589932429631a0a2a6434970630ba3a48d105192264a090f2222acbc90d08caa68588390d0734dcbea762a68bb0222e4dc22c869424143a541266958ab84b9254c4468510ca18426632922262a08a89665c529)
(k 8 26 0x153106276319562743ea1652c1532dd0b25c27225ca5afa524978bfa6647c9d9d22161d24b9324f41d2559572964f52b09596e98885a522622dc4ca9a1424b45f098897464508990fa43c859832c68685092b41c5f83896b23e53cbe89722e184b89411564cc8c88941412e8587725659ca59314dc0730be1aca688b18c9596e10f23e2a69789128e4ad0d16e0fa29c1994d2224e8f60be2683795b42c504a694f1162748310b0332756b06325e2dc4889910c998ad81fa6247837a6e06f41c3147b144216afa3221a4c4ab095a1a8b84bc7d4a41ec37823c7313a20c5084b54c4a50b23210220cc505cc7313a20447a2e4b48296321e4448584310641c4348d2325b84e9564b99210b25251c1994d0c611cb988326e08f42c69324448970ea274b3)))
(br 77
(k 7 25 0x29a2149290d12210a98832a22558710770fe244418710cf2244d48514624d0b0be19e414970973a45388f23e41c1c83a83d9070aa1cc4789728448832a221063884d10a10b2ac8923e29c7488b35424a20e1428689ba5646c75133464cf10629c5a97e15617e0e4a0911494498a7274274229890e24ac488732a23e8748cf21a4f46a93723e5348387110a4143e89126410a3f8bf12e22c5389923e1f42f9071aa4082329f92b2364dc988972acc5)
(br 62
(br 116
(k 1 1 0x97)
(br 68
(k 5 14 0x24a5b48b97b2164f44798906f2d43d89891a414a889d)
(br 103
(k 7 25 0x2843a92d0de43c488a993253c4c52511a2d441c989252fc1fc9582d50722d3701b9421c4a7a0a45c4951115325c4949ba7e20a4789287342c4953310b54411e2cca49922644288b09bada5f899abe25c85839a7612e0ba92a1e3424dc6110f544142b193311e82a1a2764ac9e85b933166929054a44ac859070c64a43988b9072724684113724447898a5a11e8293d10a264a3)
(k 8 26 0x23e2fcb994f07b4ac9b94707312e42c5f9312e651c9b85741c598958ee2824448f09fa7253cb591f2a68b8868b31fc2fd1b06f09109d92b1bc971cc3b8b31160f64782ba3e26243c2f89656c8d93f4bc23e9d91b26e27e85a6604e97e43c20cb320a1bcc58970be4bca7898a7e5ac4ec8292d1326c4b49632da2cca89415f454d2b41c47818c9d47c2cd2911f12e8b88fa6642c0f694885a369285f892ada8884e48d9892d62a6a591114b14cc91694ac1f8a58ea2229989908f15125cafa2e07325ca8a1e11157c4c8a12a22143a966106274284b311e60440a0a2d21fd0b434b7))))
(br 98
(k 5 19 0x7327e3788b1064cc23cb33125343486312e1348b82f9021ec4c48b90a6491b)
(br 116
(k 6 14 0x137106234408d514222225c61458d4f09e2648ca1e2321bc99a9632e9792b04291e42d1707f1cc2565996e5593b)
(br 106
(k 7 22 0xa72828385f14125c8594925623e25c3294d2820ba14e32a0e0e61fc8588322e17c5188b11e25ca12660ba3d85190a6485b9314b4284590974dc4344f51712e5583249b94221a3294f10d5244c52d0a156446d410554456d043c8b9112ac6505d504538830aa17c3d92b0ee1428384549406f175250c228496896a2e14c89)
(br 76
(k 5 17 0x17910f42c8695617c419070ab4dc388ca5c41691f1924444692d)
(br 68
(k 6 18 0x10f12504543c5986133cab25a54c4941750b25654c3882e88a5e42688546443d3d1194c45088312523223c3797e1ec8391f)
(k 8 37 0xe685959266545250c60a45186f092a164bc8d90f16645c8f0cf1463a8532ac1bd3d092892845236524a094f33cd08972e25593b5e44950d194458a70ee20443c1d42691b21a24c46c9581f2be4bc148fe23c9693d116598a73124ec4096e1162048b90622e1bc148530ee29c4088321425c8d1252364dc958832a658c4087511a434bf12916644425d0b2362f808a9299e1668689711e4f4a115347c4349e91110d42c7b05908f21467a620b319450887a1a83809299e328730a655881174319a128220c8f9070928ca11e858972dc3d93125a2cc108a110443c42c595342fc2dc750c624c25c2dd0f26e46c6925a1ec598a71c41c4428a8a3215133d170a75ac465410949668f87b12e29e26e4351941c2be33c55a9634285b3a20e8d94d08c90f2148394136a29c2e8411169898905d4654d4a6941444c9)))))))))))
(br 98
(k 6 28 0xa08dd28c5093113a20c648b30bd4642fca71024bc5c88721609b087224328bf1724bc5a9332cc4e9712761cc4b93d2a2284408692563245e8dd2ac3250d0b32bc8b899)
(br 106
(k 4 7 0x107096972858839362246491f)
(br 116
(k 7 26 0x1c4039a6e4b89310e4cc8f24643c4448925611a5b84e95e6788123621e5c8479462364fc9b8630f624c4d85897a2049788915e2e4dd05c92e4ac9da3e08b41c9f0959725582165ca0e47c449190a246c9b8ab11e26c3b94221e0ca9593112241814a879725ac21e509371224c45593f11e2bd2520e13a4b92d2322c4888992cc374a7)
(br 133
(k 8 37 0x488868a78b88ea16613f504751254ac4fd3306522c4a4974644b50f1412a24789fa7612e8b892a9a22e869725b85e4b70b7434af1071ec0a09712e43087321e4a4418852cc4088f0f645c4596e27457877112144870cf0a10a133c8693b41c4988325243d1b04e9351d49b13f13f4646f0a7922504418af2b624c949333242dcdd11a2644344993e2824aca699d0ee604488c90b341c4c8931122bc4d94a059861432a322443a9795042c8a12e44ac813020cab88990835348d86ea1a5b8890ee26c578c92ac33d110869661424347514a5c45789f11a25c3788b1562653712519258808f4448733c95883886a222847d0cf2944b8811322344f8b1156324498831365a8122a089ca3246c465250e2604b71624443b93711226cbd)
(br 143
(k 6 23 0x20e4bc9b9390be5046493124a24a8888905c89597e20a8685ca9a21a9496e2d492966166438828b727c5ac979ba1ba4c854cb724621c9289e9322d54b0b94ec2fcb10bd26223ca512326c8b8af)
(br 87
(k 5 22 0x3d87541c879391264a4439332cc4c89f22e294588dd14e4ec5e8b706e96e5c911)
(br 103
(k 8 35 0x1f42f85251b246292a089941cae851a661414c4c596729656ca38b525606b1f426a0e11e998838c6262cb855a522365097e16620e9e883a6212b2fca88a11664d4cba9e5749b0ab4fc17e8d91220e2925993f2522650f0bda462fcad88f2a64aca582fd075b44c90f2662ac9aa6e2721668390f4641422825251b0c21cc48c910a2236988be8ba2645e8b111b1bcb68285814ac1748f0a165c2fd1908f2d50712e5445593f2524cd250b19ba2843892545c978232a094f2da52c465254dc4791b4445441365fa221443889711a3241f51909b43c8b92f0b341cc095307d0b51928d98d10a1444f8b10de0765589711a988325312a29585987b16e3241b91716a22c378ab11e508dd43426c16a868571354dc8c94b0b548c1f41c5073249487310a5990e13123c324b31624448c89b2940e24d93304fa36434a34ec2ac508a510d26c5e9191464ec93)
(br 157
(k 5 23 0x2ac3245e96732e2d4b592325e1363d8931622ac8b97129e2242f525222172988a52528d933)
(k 8 30 0x504509512624443d9190a641c378b532401b2cc6ea364fc8b9112324cca71071a411e8d8530f64649988312e1a48b09948c4c40ae509312528d87b1325744691916a0169990f1025442be59a8223688883a7e2364c44384711a2d48b14f25c4bd2322e3747d00ca264a0919244b326648cc9156498a5057d1b2ae4e4ad88da964a45c49c92b1065d5331028289f27e1bca685994a25c9882ac4089f906959ba43c2050d17148c4ad510ab2f445c5e8dd23cb90bd4941cc1f41f42451929a5249290709d48cb716a599371371bc4949f111192414ab0bd26c14128d2321a284b90ab21a2666488f2ae5ac5c88111a27c5ea1e24a26cb11410ab2dc5a9ba16e8b886847885246252988298f6558b513a1d44348d13117c22d5b0912245090f166156435050b51c4889370b325248c9a87116e5889890d4ac4c47d0b126c2249f0414a12725349896d5050713d146246a49072f42f52546cbf)))))))))))
(br 140
(br 115
(k 1 0 0x0)
(br 133
(k 8 25 0x43425cb30972f4508b50de1742cca506f27422c83ae212e4954112521a558ad05999e294468971d211a15a4b86520e19e828829a22cc5089d32c2944b90619e8684455d11a33c4888b142434ab1330c22844890d0fa22cc917a19662825c8f0be414658b32e4af0bd08115a2f4a088f0ee2bcb90aa444438a11565745286f16a4d4468c924c2cc4b883a1a57c9b8ab15a5185785791108a14c509710aa2d4498ad1226591214645c4192b266294378b521e2ac9ba7e20a1d44089314a32c9b)
(br 152
(br 92
(k 5 18 0x19d29456a524e4b087508a6b4cd89f2b624cb69411424b4174ab)
(br 77
(k 5 18 0x12e15643432c2cc8d9551a4bf07525d1106f20e569350ab27c328a133c4386594a29c5a8c5)
(br 87
(k 8 33 0x4cc4e93711e4ac45d41165104269952e25549e9961c43287d1122cc4449514221e9a88b97328e5549e94f2a64dcab9394bc10733cb189d32c9988f0faa58a712626a266294a191f12e52c67a2224c5b88b15a4b43787d0e221c538b320e748324ab3144448b865a6686822d4328252c8782dcad4cc4cc3091e21c8f8a5a6e2944a8b30cb4bc4cd630869611562c8710ca16e569951174bc4a9352aa4f4a194f282a987d11729c49a5214a33c2e9371791bc4786514221c499a20ea1225597e27c2ad23)
(k 8 32 0x6790725225c4989d2cd1116a4d49591725e12b2b4b196d11a2225549aaa64dcb0885099a228d8a50ea0ad11a489794b410467aba12e4e8b30cf22e22c9320e2ba2541651109d134aa92d27a1144687b12264811aae88b92a46cb894a2cca78baa7a2fcc6a822525a9960cb4bca106497e19e56a461924385f8cb0732b49b88729c25a5f93e16e0a5234968930f615c97937282659d208f088ac6658912465e49e88b03221c46cb32dc4f5290b724c4d4ad14e4dc5f8468439292d42d53712a504838911372b4508bf26a11a3a99e274d109e8cb236214508ad0c92fcb72f22f227a648ad45c438d113e8686598a0c927a4883484b4cf2c64a88ba7a122444a591b26a4bc9b9630c21cc8d0b72744449a94b2a25549596326e14c3092d282222879d219e44897a1a658948b72cc2548691625a434a109148c4a4b510e314ab))))
(br 95
(k 3 3 0x2360972dccb)
(br 141
(k 5 16 0x4ad2f2dc6d89c97a4a4b282ccb72ca59ca9b3a2250517556c2850d2c24945692d)
(k 8 39 0x50c50c5ca7a4dcb59632b62ac8789e9b65b496814239a2e4e8458db2524685284e99e1bd3510514c414930db54ccb1414fc56ca315d0af19e2824e50532c504db27e958a19631b6888a704444696e4b93f12628cad0db2d4222529d2434628194db1d231436c9719e5e84446785796d4149f89332c294db14e9985c8a51f44fc5189721c2868288793736c2293f26c36c67857953266234889630b936c2293732c518e918a22e9f90521a48820a46882a2258c3889d1726581f90626c5689314621c3e8a717a20a15a5c8b4aa633c528831366d93f08a2d46290d2241721f4a594113a4bd0511a5546892525a4444449b88714626d3315a2d46284dd052225e88286b1266790d41c4cc839170be20c234a509d17a234970e21964787d21a24c629920959331062acb714a0f44385d122544194d116a1f432ccf2228283499226cb3))))))
(br 152
(br 109
(k 7 28 0x32c5b94a558491121c42e90723e0c2919550cb33c4a87d12f0e21f45194327241c5992325c928a70ca1bc38d351422b429c5345d1c650491849272468558b70cb4b42e86515e23c4cc9d12a11a5395310e48c59a2211a2e53709b2ba5544785d26645ca08249061944e8ab172628e7)
(br 115
(k 1 0 0x0)
(br 113
(k 8 31 0x25a48a2e1374b5110e1a2e52d3907d4bc3251b0ea2346a85b8dd06e4d49b91110a1eca70969aa25c3a88d2461f4871631aa65ca10ab91b1463543287d45d810c95542f65ba0e16e9288905fa2e46c8392f2464cc3e93b10e4dc2688b14622e4f95a16e48caf0579aa4988888515f45c498bf24a1112448b95a0a72dc4794712e45c5692517e0fc3488d27615c7d1124dccb01ed3d24492892a824bc3595526e52c9589ea0e9f86e8651124dc579252ac374b10b729a4f4ae89d1122b449925162598578ad14632c9587b2362ac8b98a26c2dc8b8ab1aa5a84447d0c9104558dd20e2cc918af162528a68a092345caa8b326e24c4389b14a35529)
(br 149
(k 8 39 0x289aa20c4996313a2350d25a3244a88916a55817c1929498f15625cb19531425b42f6948d556569342594a68512a24ec32445c50cc9106578a71174cc4cc931332ad0f4345a83248f4b43551b0b521e53c2189722e4eca98a11125945f91b25a5c9960ac9224a4a692f434a30ab314434d10c917e5449f92d21e46cdd0c92522ac6a97926653c9699727e3445a88f17e52c5191b1226786aa0e21a4d88696215632ca392f0d23146889b17e33c8d8a116a2e4969072ccaa91f2465049a8a5)
(br 116
(k 6 17 0x9122e2945689f1623146790725e26e91888a3e16e11a558870d15dc5692f13e504678b10cf26c32cc543c32c4d9aa46c5c8dd)
(br 110
(k 1 0 0x0)
(br 85
(k 7 25 0x13343c4ccc90ee2849792d11146ccb26e2241dccf05152c5a8888932b25345c8a126c2fd4f0bf22c16952d0d322554a694714d45c9d8b52822369684193a19633c8b91e21a508bb91b26c3545795525a2845f99b13e99a4a2c44445f88527243c5892f2364942295d27a2745a94119e26c969661425353518a21c52923)
(br 87
(k 7 28 0x22208d1928b8b0ad22cca994b10716f21a56ca99392be50d5d22e8889d97e22e9686a88b9924dc67943166644b4a52192bc843d292aa99862a9e6588705ba7652ca189b19ea084dc4e99652805d144cb444969a219e9a807b354b3863166a589a9421bc838a1a2216e2853332c6286aa1a2824d93b0d54b41aa37a6e21c5fa4a0b74cc688b918a52ca88a126a45c5f88725a26d1f12648c4f8b1)
(br 92
(k 6 28 0x53c52cb523656c4195320e18c4953b0b745c4f5330ca1250c66594247cd517e554b2894a824dc2dd2d13e21c4a52314e26c598a5)
(br 134
(k 7 25 0x2920c917d1718a2242b8648f6192a588ba5e1924b86508b9920b4288c50ae1a43a9972a65252d244324978ad1a2498649420c50ea2345688f24a53c8389b244a69290f6344324bf0fa519370b727c32c3a99e0648978ad3544cd291294944d996252b393729e0692dcbf11241c911a23144f8cf43c1ecb509b2c423616e9992921e5e4929222c4628d111b2fc9b88899e2845a96610f2cc87)
(k 8 30 0x22e26c691662d52915d0f626c5f94104cccb26c9d0528b532c4e8970e6164298650e22fcb70ae99654c568fa0cb266554b68ad13a54c329a22fc41966106918a744422245ca08b714653c3288d11e6795314e4985990e1665886793e28464853467996234ae94314e1925b92511e0cf24a2c491192574bf0222599363244392f33c9d2368393d043c5a96112a174538970cb23425d3704a8d25f85285996e3e88d93e246438589262b5110ca688a392314e32d074b411b2b49a95d13a25ca593716a4bc68824a5687d1a25b92f26e659170bf0fa518b11368882fca327c4448725a8f80839229695b23650c9b96510654c8f89d2ba8894111a0e25a8a532c4ec8d93d28254d3506795a2749e9412ba18c4794316a97892a2e27c19e41c9792905a174bc85f10f45c2093d2443886b10f29ca08c916a23cb71422c4439233544b4c5)))))))))))
(br 89
(k 7 28 0x9495e4f4418a126a43c5592b24a3448da9e3a48f8e309721a5b8db1330650ae23e43c452664e49796510726621ca592f2368584b4d14a4558689591422144ea1a099a5e15cac8eab696e2b2348af2a2444648991c636d050b2a0a918679360498b7266a08db2a28293925e4a44a8ab23e264488611c64d4918cf1d24446494a39c5f8b1)
(br 109
(k 8 31 0x11116320a08f50499a2e4dc25cbd0f65788320e20e62812b1cccb2e625e9995e254b78ad0f641c9b8e317a0c6628832a68784149ba768f87193325e20a12f5550f2ce9d94314641c54d1f17a26c9b8952941466288f22e2ac508b71c654c828cf21c2ce5590f11647c9b87f13e2551b09da8227228241cc598d2fa4f4aa94b2ba55cad8650be236349330aea7a0a1552829da1e2369b85593e21e294478a71462b52d14f5942e28294213343ca99372569f8276829172ae4cc10241a7e0fa5093950443c9f2a255441d2d26e2b444a3e10727e40a4a14229e5285e91247d2f2e473822e1a49692511f21e4fc4e85d26ea08ab07d294739720ae44882841a864dcb294b1364fa7607d4ec950f62b44691126a2644b8838e71721725587b3140b9414468971562944ca76578cf2a638d23)
(br 115
(k 1 0 0x0)
(br 157
(br 113
(k 5 17 0x27c13e284c52bc5a88d1622225e8bf07d3745288fa7a17e32d052561ba648aaa522c237517)
(br 101
(br 116
(k 2 2 0x294af)
(br 82
(k 6 24 0x8f83993727217c4183da5212a858a322e164498b710746c4e89b00d4972729591b11747cb90b910255a0a0d69a88293d22447d611553246a8cf)
(br 68
(k 6 30 0x156a58216b38a30c64aca792f2ad2d18a46c9f93922e2b45c8b517e24d2527a524d09712a224a68888a0e43c4691f)
(br 159
(k 5 17 0x5fa2205a936544d519e43ca58bf4349a91f14e45c468929412dca98c9)
(br 92
(k 7 20 0x5088123e4b4d0a0a49406341c6a96e554268d15042044b9251741066aa9a0a14146f05b89d414505252a2344511051028b93712520e434b510f08143529117216414ab0ab20a35445c94aa2684b88d11a40fe354a11a2134338b50664dc3789b1463a820c1cca586925c998630ea534a99252dcbf)
(br 130
(k 6 25 0x11f041d5111a2751f256504a19592720e28885750d19230e23e5b8fa27a99895b0a154ac87f5544453712f42c9a832e86a0e96897a5212eb49172bc15e8f91b22e4bcd49492b2a68ab0971564a84c89734429d5b)
(k 8 28 0x25a889371aa42ccf0998454b44ccbf06f4dc9e8b51065586311117c0cf42caba4aa085f88141c498858a5a1aa683da6a21a41d1b094911296868711a253c2f94315a1f44193208b26686a1e26654c04c9a24b8812a260448a5242c194ab14225a25d1709729c2648788317c54d0713914e45d1110f4cc41c6148b96ea58aaa9a8694126a0cf5844a87b12220c349b1302106264ab0834d4689290974443195710b58c4453309c90b15a6a86f11720c4890d29251c5593526650a4a1560b25e4c29aa5b4255392924a46787d1492849a9412345f95e0aca5a25631a1a4f4879491334a4b494d12927a41c5592e25e4b494a6e25a6296b29e5c4a88b0a8219e4ad1726a6485783247b16e3445aa2246c8b83ea4a28d1f)))))))
(k 8 30 0x10d4e49a9625046049f0ea5649493611b4344388926e47cb925e1052e52b1292bc5692513220e6a91727e32491817e8da0a29c8f8872522545692522e1ec4493726a2344c8c9047cb73025c4a89291365c89526a2345689926e3252313d26e5c4dd162354a302fd1b2164d92f21e45c948dd33c2364acdd0cf4dc46d3512f4b4298991364946a9560dd0d141c678ab2dc4489510524a4b4588a11322d49e88d246418d510d2b42e5330dd46c5389b192498c50cf24a2ac429632b62743e9370ce1c4438a71262646a90b17a41c5685b8d117e578c54440829a2518c925e2746aa0e4d494883a7a5843451f15e24c9b8891ba2545589b2942dce9)))
(br 141
(k 8 35 0x17e09533ca30a31ecb387f14220c4388d07d2dc22cc90c20c659c5357910a5d4ce9391425582dd391024d43e97a1465885b92605b942958bf45c2dd1f13217e5343188f13224c6494e1432fc3e86310659c508670ee1fc4993514e23cd13749b95909f17e83925041972858355592722fc5089d26e2ac8f92f15a4a48599601f50b41c4d93d0d25b4b2953107504539392aa50c9b92b22e2f45592f2e48f85050520ea79a12c22c4648cf252968c514f1962fc55a1a3a4888e3)
(br 103
(k 6 26 0x858ab1dc52d1714250c32d2b4944448b0734f4495070cb4140912ac9ea9e9495321e1a2868658a61ecaf0c648c4984889b28c2ac8f0ab2fc53ce9)
(br 145
(k 6 27 0x17a45c4193529a5b899051ae25f95b1172ac2dd2f16a0a32fcb90b924c2dcaf21e6e90b0b7344aa8ad1aa31442c6aa4a26c74911)
(br 167
(br 116
(k 2 2 0x65925)
(br 81
(k 6 24 0x196959331260ab32c6a9390e22e882a7a1f48680754148b92f23e4b4b94345f96e29c568859a241c4d88711a4d46289917a2c464911)
(br 134
(k 5 26 0x5843885f2e624cdd2669488714243c9e94925a4946a891097083374b920e4448f8ad17e2245389b)
(k 8 36 0x23e4acb713f344888bf15645c648a703e88893543c8f92929a14c2f93d2bc21888a5a2865f8b501c5292e4a4951272444ac96f05b9722743e8952942dc331631bcad94707314a858b18a61a22549941407343d252442948d26e24a47ca692d0aa14c3b82868ba4a1c4488b511a534a48ad125444b726e09d15a2448888d16a2949742c25c5092d27a4dca39171bcd511f3242d6b1a0e117097117504948bf16a4b4b74944688b86f26452d2f1254dc688c9222b9827a4b9724d44692d222284419561354ac2e52d23ea988791f2924dc259532224ac9a9291569984bc1748b9732a63445687d20e858532865788d1253548901fd052dc929c609d222859051c62b43e91f14a4d83445d1aa41c8588b9330ee23cb08d11064e82d15a49845cd54fccb02bd0b494a98d120e4fc438991c662823e29a9693518a21497a567194926e43c4d90b0932b4dd))))
(br 136
(k 1 0 0x0)
(br 116
(k 1 1 0xd5)
(br 77
(k 5 18 0x15643483855a661f4538ad1a23143d8871322c44f8bd26aac8e3)
(br 87
(k 6 25 0x4944086a96741ccb156374448ad5644389f12638c3d88d1322949a8b123e16e2b4ad94d252584aa87b2924d46a94114e50c8b92520e42cbd0cb1021d4568871263444f96311229c468991624cd0d18a32432cbf)
(br 130
(k 6 30 0x1960d514a5c9812ae41c4494d1a2264648bd09e9964b458d6f3163545196e1ba9c88392295885a524d55905b8dd27e1f4949732a628cb185c97e958b526e3244c89f0e25b4489490cb4b4998b12a28688714e4bc8f8e3)
(k 8 33 0x4aca19952a2154a393f26652c9b95b14d6a422d0b020a82348b90d124c434858732ac4ad2f0712b49e86a85a84b85d10a1d44ea4a1f46888932c204dd18a29c5f825c5a9724943da2e2163554112927c2ae2acb72344c8b117a17e6484e52b192718648bf4cd590a59c62ac9b90726649487012e5584990d204b927eac8752a650c99887125284568a713e3446286911a264588bd19247c2fce324422e718959591462baa089f2aa51c22e71a5a4dc979732b69c89c90e24c17e959564cca48d112241c928d55b41174e4dd17a56c2dd4b0a34dc588a1282554a493d0e32ac978a71a23548392509294115a6a99607d2dcc910d17e38c910e321d63052c5b90b17e2ac9b953282374629492e46892e22417c750f641cb691f06aa164cc8f94d20e54ca196d4b45389f11a264588bd19221c71a1e2f69a8a5)))))))))))))))))))),
(br 133
(br 115
(k 1 0 0x0)
(br 107
(br 130
(k 8 24 0x5f425a95ac222c36841a3648c26495966234484cf04c837996559515244f8710992c42aea49861322947b01b459942658b929a5449092318e24ca48c313e22c58aaa0cb912a497a2560992945594212e2aa559722244f85c97a1066791e18625619eae99646d4314106f0a553c9785d0e627c388b106524c4bd2b17932cb90b9224678a78ce942aa858a9219e32c298650e626cc38b329e20caf89f18eae9230659662749941c584c10b92925748d97f26e5445245c93723c4f88311b28446cab0b9156378559961722ac9786d2fa27c3291b2461f4610710f632c5288f33c4dc2754310a31cab8bd11652c91865a5e27cc30c30ae94aa08b90da1945e8b330519025cc32c44f8b328e1452cc4d86f2b22e56b12625e55858a561624786195115624c4ba9e28a3043046f13e4b44d959196d784e89311a1564c9161362ac6595e0da13e608cb55c5ac498972b254c418cb1ec1847d07d0558de5888b33d0d)
(br 85
(br 140
(k 7 25 0x889121bc3088d1422145c830a5e478730ce0de6389d02956930a114398b912b1853318a2348689d32c24c5098517a5989986f0e6274b889f2225688894f25c11a658c52c657c4f94f25ea08a08b31ec2042ccbd28227cb48a14942142852523612656a4613a6144b9230d2474888a50a51bc5988b21a1745688f33c31c6291d23632c5ca5a14130a6591125a27cc3)
(br 144
(k 5 21 0x166928412c21644191112a32c4c8892be5f45086d1412fa4e91d15a434a4913)
(k 8 27 0xa788f1770628f630c8e92b56c9b92307b2de5095f29e1862e49587b2cc10a27cb125623c168af33c17a8e93511eaea4a234528a08615254748999608d2646591225425c33cb32b648c48d5d0d24acad0658cf2645c9852a6594b894d26a2544488d2f246c9b8a5186256a0a5a4bc023d3322cc5166294678c30c3555370c5504a893b0c35745452325e4d51104951d302574a111d314b694513a06d30a1644784d28a1552526630c4d962594aa88d0ba5845e92b12a53456a9204f8cf2b4478569962aa9aa4a234a68a525a11688a5229e3145c8cb15a1bc578a591e1592b44c99e22233d5f0852c231c478cb55415a8891315e23cae9330ad6c46795f1724acaa82645ca6e4091225e2cc6715b1ec70ccb95522623c378cf18a4acbb9252c218631cb12fa2e494a5a26e0ad14446916266aa845a5e5443d92b1ad57d4d11112e2cc930832a644c49867a522048d93325653c8e94d4ed0d)))
(br 80
(k 7 25 0x11d059afa16633c4787b0de8e84532a588cb0b14d49da4a294b89651072669088e8c717227c608c512a32cae8a525aa08928fa19e4dd1312523a4580b10fa4e913494cf18e2e48106598222c9089d0e21ec569714641024b46091333cac8d118e3148d15f23a25c3d96d26a4acb888393244cae92f11a2b493)
(br 75
(br 103
(k 6 20 0x464c12224bc9088b0e24a4968991434944489b96224a868ad08b4acb18a99930ee50cad9630c62f458883296898528af2a62b49792b48c2b53b)
(br 98
(k 5 21 0x408f64583095a50420859246085494569361bc1f8870c327c2b4990af2e49d90d0e2304418cb)
(k 8 32 0x111514a096116f0ee54c318b30ce2151926e274bd1725344382f44e88c8c2204b0941494a98498fa2828887b1251824dabe14c26c6f0b9294418464b30854945289d09e44c9698626e2e52f0494c1102b588c972254469531192b49586f1192bc8384d0ad294494b129aa783e86f23c4953b08108f2e4308c31261049d8478ad22221c510ad0bd2949da965342b45c8a54b42f48d0af14a2e51d0611ec3789502897a2e4208ad274389160919372bcbd1621bca792f14a4444948f1112b4990b90b12b4448c112a2344dd1114a4bc9a85e8b94644093b27c2b253d3726a2e4b89531234ac4792d14a24a89860ac24bd290bd1666b43787b0b92bc4999d14a1c4449712ca24a53cc11252b4b6891a5627c5b5352b2444a693b23a4a489895162265210990530214634bcb30fe26c3798653c445550c327c2cdaf2321865c8ad2562bc8388f0f686859889932294cb)))
(k 8 36 0x33c2144695f1962bc3987b09f17d33c9b09ab06d18619161829595307e21cb8a3211aa488f1712b444cc71262224c85680e2498cf2bc2bc7b2e25044385f0af27c1f4450ce1b43f88504a8c89d11130c2e2d68ad22c308a893215a95844a6a5e84648391a0fa2b43f8e223c5292b196584a08d10de11e67a5a11a4a88d8af4844b48c84648d0da53caca6e4ec898cb2563049086f3140672946586310e1c43d9490d2474cf1822644a8a9a5a46cb30d111a9488c88c9825c824c56813a839512f48b09320430c8926e15e6085693220c8d25632cb09291a22549086f1722cc6511111108111a839373445691d12d2e4a496129e52c959620b115e46a1a0512c4a08618ca1f4a488c9822546588b1492e49084ca6a5b48692d11e31525)))))
(br 116
(br 144
(k 5 13 0x14cbd1865b43048995626a41830d352345c93b1aa4a4a691d)
(br 157
(k 2 2 0x9292b)
(br 140
(k 8 26 0x7d06d1412343e8c23725283117a2244791b061584a286913a15630a529610ba1566292f2de23c368a299e23a4f85e94624c30c7d17d25444cbe93a408598a51412740e4c11042942bc52a3a288468af26a084349b11c45943e9252da5844499d1d12babeaa20518af4744f895204599510bd1c57109b0be5bc8388f25e44c57ac61866888e9070a21b44e8a894a33c9285299613632c8e92e2cc688c32dc14f2bcb1aa61844796123615e4e8309564942266089714c2747d1162cc4cc8b8a524a204598ea344a1)
(k 8 39 0xc325e2943054f2cc3052912a4acaa95f2ba2343989d19615f2926185335e63cb696f11e67c30c4fae628cd487328a5444388b20e58430c4788e92e18244844916594565450c15b4c789517a2745295655414a6591a0aea7e5bcc344c182658fa17a30c8999e162928d10c14cc4a52b25e2e28d9474dc4949b0a523a578a094f4d44acb7022cb919e9294907319e9b8d51372944751311d4d4688a0a2e5949792b0474b14dc5989328651c999611364bc8b92b1a22dc9aaba554a1))))
(br 101
(br 140
(br 142
(br 97
(k 7 18 0x6725a2e44991721a166444510c218a4282f88506f2248687f0a224c519025441d44698241462c2ccc51114dca290d1723589f90d37e4dc2ac6f0922dca89923065048b9372942942cc8933c07a2c8c195f352434ab84f3149285f16e1c459857a8a33d79)
(br 100
(k 6 21 0x578a50fe28c1690d102146468b70a519d14a578711462044b87f0f61944dc4516e234a1166182445351333142bc9b87f0862ccb185f28a2343286918aa089d0a516642853)
(k 8 26 0xa51820ee53cc78e6a7e1564fd7d1bc4cc888ca1824686098b31c6156b1332dc4e811e2ae5cb165f4af81598521cb68a311a1943b9562744fcc70be1535a45b53f2dc2945c8c11c554c6389d2bc2ee5a54f515170a1302444156c28c256c23cc115d71c9f96b3364b44ea6e14f204a48770d263cbc95149454c27ea78770a60a22bc3d86945cab0e21822bd370c149439850af227e8885596e274cf0559532f28b8a30af33c4b89b13a8684cca11824445293f20a5989f86095b22e5588d20a33c2dd330a99569b83798326645c838bc99e4142ad5316421c2dcb9182414b311715b68c828aea6e1565988b96e2742ac8298e39245d5311711460c59b8252a822a620c3984088d0f61143789b13a28c53c5792e22445c69166284ab0599565a5331714b4c5)))
(br 160
(k 7 20 0x10434a4e8d12945086d18a13453c29446a8a4946888b94f4d46395e057942a29432fa15e8393f16628a608c90ca1a230c410413145f0368b19862c8411823242346515d314598a294228ac084089a4140502f8184a12bc299255141dcc305791a478410d11b45155d0c350c234c527e1682955b1374fc47917286314c98cf1a42b630c8ba8a1a43d85798241c8289999e2cc8706294530c528528c62b63d8c120a41c514cf26c414b9)
(br 146
(k 4 13 0x5592114246c63961166344ad8c132a2b43056d)
(br 92
(k 3 6 0x13327505105514898d1)
(br 130
(k 5 11 0xde4cc308b320e5f4a786484493a618618d22a25286d)
(br 167
(k 7 24 0xa9b060cf30cca95330619e30d170cf26c2b4c12b613a9f86d4d44fc5dc9d0cf1ac9596d2a223c28c4e94219eaa8851666482225993a204b08b72a21b4649170b33146089aae2284294450c95bc30c9b08d1843244d1261bc569562a65c4554b68c12d64acb096330e4cc2bc6289718637846aa62cd351353441425595a55d13)
(k 8 29 0xc9046aca2042bccf146575130ea1142690d15a4d42f92f2be2742869a9532ea31cae8bb9512865a56518a2ba6086092130a684b08753122b54545c1549aae206f33c514a88c921a5a5171a451ca295f2a688845c26a1bd1715e899565ac8706f06f33c9b043a2e2989b9a219e4dcb994926651c295172e2304ab8c513f32426a46b2a11a484438a3a2255cb0a8a6181dcbf91b2b64cc5b52f2ae11ab29350a524c15e328a550cc32561342ac37a261b42ac8694214a56ac61134d4b28d10a6226438612f2554868b313658c434af91b09e4dc8b8cf3062be5944e88719ea289a95628a5995130c2ac4d0c3306654af8ab14a6bc3d87544456b0228a2d28b88b87508a30c6794a344b7)))))))
(br 130
(k 8 38 0x57850812a3eac21610a5324998971665246795e28c4d8d511e5ac9a89303e8a52d6b094932633c498330a64cc5996e508ab0d25655d2420a28af2841c8531aa15434aaa264ac921234368aaa9a6052b25a5f42951b2522ba8e8c103e85553c4ac8e96e5f44bd3325220e968a79565546a9720aea9e578aea8a2e460a862c25742845794d294ac8cf1828b8c313b30629a5ac5b8b32a24dcac92d1374a4c31431ec50890a66166d78a1aae29a30ca895d2764cc60a3a15d4750704f2e458461a2e1813423044695929a0af45cab2b624d3b2fe2cc478cf0a10a133c4c8c72f22dc598b087224c558535144ecd526628ab59214ac57c2666794d2bcb585598216e618b926d0d)
(br 100
(k 8 32 0x9d44432e6b49f93b574b58ab0ee53c2aca78c126e2044ea2628e44c3b9632765acbea2215e2263e98a2f2168d1907302274558a357c1dd332a28e889889a1a9692f13746c0ee224a794344d1711d4a420e37a4229ea08889a313344d550264c1194ab89d0ee224a094f30c4342a24b9864dc509072540af18225d172d68692926e5945655d16e4ec4e8aaa5a544a494116653d2b0c30c54748504b4c522e56ca095565c4754f4d41aa5c4ac8b730a4b4564b497d12a28c81057a2e354ad93f166614b896b2be5084aaba1864e861ac627644d551172da55581434a78afa8a2248394126eb085549594246c4c9172f25749b92d22228c4e929186304a5)
(br 150
(k 8 30 0x4c89b95318e55c9f8ad222898899262764a8872fa1252ac578aca76444a89aa0ab44c4489530a5e4be9950e2204aa91a132628b30af2dc2dc2cd131f44eca893724a5842262c29fa1a494a391b0994dc6a955564ab94930c0cf10d155130e22246293f16e4c8898c530ca4ae22dab2825d252e42645b9a205ba764ca0e117134b588f1a24fca98b311a12e5ca822da9a94d0618b30ad16628caba263450d15d554654951062e4a0a52186344a509f9112e62bca8a262e43e8a516e504264cf2be56d1d)
(br 131
(k 5 17 0x46d1d05ba3a6790d0d22824684dabe4cc4992f2ca554528bea4244ca6911)
(k 8 31 0x19e508870ee54c639552c224a6189518a2b41aa4b9722aa998c1a9e4bc8d821a25d5933d2b0868ad33c598c10a9a3a2cc97096544435292aa4cd130af9aa44c5095351cb2886a9a21a8884091d1660e4ae89527e5c4888475592c246cad93f1026295511d57ca48a7aa6266b292f2522b4a6888929226474ab8a111d4fc284c111354c5985798e2b50d10d1722266aa565581565989b27645c958378cf10e274b59320a115e8e87d20c4745792e1825c8b59861563485c8c12052512b2542e5290ab2566295513550cae94d5040872ccab24c142266558ad29e594a69414dc2652b12a2666a895aaa2569486f4af2ee68c4286f2be5bca185f0fa2b4aa98a2229791b22e4d49d91a08d29a494ab48424a9b9a208d96b284b194313631c56cc50994ad251252e4aa85ca524fcae8d113b234a68c32225b8142b6a56344618892d2574a199d2225f49a95f2c22b4a5))))))
(br 103
(br 75
(k 3 5 0x44d2b2ba4649b)
(br 157
(k 5 24 0x25a25a8d9361cc8987d1592b4d11825946a94b1565345e9291864849a8a5222474a48c9)
(br 85
(k 5 24 0x1cc2640952645687514a6bc730f626c8c9110fe046a788f44c29419c9d30c2952b2ccab86f11645ca08af)
(br 97
(k 4 6 0x55c469a208da9e68a322f42cd0d)
(br 130
(k 5 11 0x5091d25a4345e8c911d0af0a1474b5b4223ac8850b02584475412562f47d)
(k 8 27 0x4d8a1292494a68bd1071451113244e8beac21c45e844d1d2da214a11f49a889a4220e2469093226e0831f5192b432430ad64a444c4a523494494948b11924852b1130a54649b0c914c2225b45e94d2948b1210589130e64d4b591b2aa4a52349488ab25984c91a1320c2898b729a22631d1d10e274428b115a26c2ba6495910a164408c10c92a22046094f1f42b48d94d2525e4609369b89b91a142b58508b60a12bc6f24a869170ae86089b2b22c4285254d428c4287d2043062b4b694ab29732962ba4c96144c565372e20af26e8ca22142aa828d132e2868888f624a4d48b12b4a4a69a203a87b10a264589662045b91112a58cb685b41c09ba32445072cc9288511d23c41c9b25658c2385b2523e88c8de534468c117a32541057a321a2468b117a4742646890d4443451724a037a1a4d5130b12b48c8a5a4a1a28b85691e46c6a8899922dca11165052d))))))
(br 99
(br 100
(k 7 25 0x11d1112424bc5b8579421fc264c104711e57c608b725e1fc518e62ac349730710fa484c307d14d0d0c2a3a4441f411c9b94b2bc30d3f25e1fc388498d22ad0d1455cc890a314223d190c32142928e95d41c30d551132322ac83a5618658823d132944848c889a1a4a941)
(k 8 28 0x32e2bc1f5132b21134752d14a2c46884c912254226888951121f53b11324c16207331426a3a5249988eaba1f4aa8ad41c438ac91d44c28c899492aa4bc4f95d2564b44c93f2be9b8485073044493505ca0e5285b92310e27c4789b26e1f4d128441c485132cc9480b92cc5692b2c4689172c64ec4c859a2627c448c11261f4a10a126d0d011241caf2f45091a50cb692b0c544c2986113f45c8686f14a254928931a22cc504839728c81f45ba5a29490852a32504c30a135427628caf21a17f27c9b84fa6611c3287f4744585193f44c379170bfab644c530c51dc0fe4e88b12a21a4c92f30c22e8993f2be27cad07f294ab0b10a116e0a2a6e83a824b441cbd2565c85cad615eae9170b95641f4951192b25cc4646f30c56cb093f316554a49171869d8a295623505))
(br 91
(br 131
(k 8 29 0x1349294f04592314258ca689927ead8a30be1bd1d1532c2bf88e8e25b42de9294f125464b30c54349d85091d4b425c9308c97a4b49d93f1622ccad14a20c14248caf344828b084148b1212a63e94b53c2f425c56d055051d14123a8d88c94a23a9d8a09621b4ac84b9491621c49d1412f23783e95905bd192b21f51d0da4bca1961504a1058c8f5052513f25e4ec8db0623a1bcac9810bd4952309d92e958514bd594414a29252e24ac9da662ca568205412b24fc91a9a2e22f56d0144b338a22cb692b24a27a1a2821628ea5a2466897207d0c5264ad8b113a1bc51a3a4ecc9)
(br 82
(k 6 25 0x34e53caa90528a1740ab4746d0fa1723789723c25cbd26a45c504a2a5606d53c2e97926a2f4c1020c7d2e436a862745795d051482afa5b47d1661649a95d23a61a32234969292222b4ac93b)
(br 134
(k 8 29 0x83305172acaa85f11a2c44e8730fa2e64d89914622c5cc9726654d4f16d30c4149f86930256ca28b12225646189911a194b6a8615909488b1aa24da336620aa19332a65648b94d53c929512e4b684ba8a1b45888d132958a595a16b4ac9f92910e60cbf91718a264619434b415a958f603294523a11cc3414bf92504ba0a1d4ac94d1862c44658324a5c84c88b2ac568a795931419450a5a2fe9587b2cc1820a12221c4ac8670aa174909572651d18a1ec3a9190d210c3f81f9162c4518ab256599922561ecd1)
(k 8 29 0x53c6187b27e53488807323d4f1861bc2f92f14227c3284f27e08125c56d1d13e4d84da460508ea14282a3a2823e8bd04ba3a30c928d229e1a54314b144494ab2cc2a626d4f30a2825984da4a594215050a260c3294330425cad14113f4146086f10628459a564b429e9f8b893f17a5ac9789d2cc3789713f2e262cb48d24b4aa9650971446191b256584a2ada5c9350af444468c946420c11a4fd191722f42089f923106408872924cc9b0de28c8b8992b230423a264752844cc419232ac12e5c86d2f24cc5052517a20ca49612aa1c4568992865982ac9195e2b48b8992da9584d4b89414652107d22e2f45999213a2363a8c90da5b420cb9132618c8a5a2466894d31415618a9694b10e2e43f8c34953b))))
(br 106
(k 3 6 0x156868bd2c22ae908a3)
(br 104
(k 5 12 0x12d23246c46ca5119304979250b3264274b9021d2d232899465342350d)
(br 98
(k 8 26 0x4648686497124a2229692116521a254af8691928c9661562644089d21c4349286509f1dca694346c2ac6b11a12e27c4688b28624a5e92d26c156585370ca554468470a61aca48c924a484a30888430c65186d1022cc4585190d0870994dc3a8bd2cc4094513f2ac970ab5fc92a260c90b310a8888111a46451a1a5349093f2465552f09ba7e2ac4d87d0e6274a688124a1b44497325e3785849913f15927cb49772de1f49d94d2aa2344da2250c969230da21c3889704ca868986f0714944090623a28c8d92f13e4b4a6851a825c8969372462f40be89946534b094124a2acaf)
(k 8 32 0x14729e24cc14649995f2462545b49d04649d2a257c5ea3a3896516521aaa838a9a56422535055a32434499232be5943994d524b092104aa229482324289544c91a4a1829780ca889450fe5642e92511613cc18751268684294d2424a83fa46588274ab46c968c1a0a294a084fc3b89b14a55cbf86b1fc28c5f09e2cc2ca2cd19282608608a32b25045995609b28c6f12324a5884b8e226e9494d11d24a968474a31211dc59a0a1822f44094525a1dc51a362524645acc11264b44b8b11468688688c8c12cd2f0830de26c9f2e45b42526092e27c434652ae5045291b3242bca589089513a5a43281dd1d52c22c830af76c5ada925246c9789093e0ba2da459562b282822c50caf0821f4bb8950a6649a91362ad8311d29e27c2ad8354415eac89b0aa4bc4f87d0ea4152d16b29e4bcc190e8684355923a5249093512a9289697a55c525232824c88d)))))))))))
(br 140
(br 109
(k 8 28 0x30ca79ad12e4d414a68441541514514bea9e468349170aa5542b9410e21d4468c314a594928b326a5e89a90560430428a9992b13e579650d2133234b98831265f4b193f20e57434885504b08c318e46c598b95b40d2b2863834846b42a29b92ca2cd3511718e3d85393e2dec48b297226ca993f2b411226c278a510625c5789513e5943d8a71c514aa28cb0bd304624a1414b6a7a0a730cc590726e6bc8f99d18a1742f4b916614a9ea5e2c22f45c905143504498832a6368e70a288919e31c379052bc2344509a174208690da1d4558831662544084698a215110e714e60cb98832a631439cc31664944a8a11725952d0739862e523)
(br 115
(k 1 0 0x0)
(br 130
(br 107
(k 8 23 0x5c98220430a46136518af05f29448c9f14b1bc05d48c52c9b30ca392f10e2d6c086f3569b8a114e53c4588899e166958958b91861b45993d17a1bc418a72965585191e41c242444c30e241c6788f09d2fc2fcc11470c32744088f19420c9e97217e194a304396627ca10bd18629c8d14516f29c9b8b92ac33c408c143413a484c328e23c4696b1021865286113e4f483850cc330450ac65051b037aa65042ccc30a0ade9795f28e50c4ac9320e0812745748d0d21bc2a86d2fa434cf32c065926a58bf0fa194c32e251c4e94f116204508ab14e5051d)
(br 142
(k 8 25 0x6594f0a519e27c4794f28a19630a59859ace54c9e8bd30423c8b032996a885e4a50cb2ac614cc16e598fa04f9821ad332f248c3e86330c274658a760432c5a5534bc5f4a995d1654f42855113a25ca78b9b022e6518bf1515e4b487d2ce58d171230b72cc4b88926e27c678c29230b90b7076558cf1466545f89f2469987735e5084f4a529625d170cb25e45c284c7544146388cb13a294c35c409d4cc23cbc9512d2574a517e24c1b4c90ca25ccb08b92f1264f4cb31c1ac9f052d7312658c979965b85c8cb16e4bd5b09317e5ac26852a2ea785b97a2ba31d671811f48102c8114b32844489f0b71865c99109f54446823ca111a6785785c9863084e8d21f45f82ccc114432c4e9920ab304814cc24d8106d15e1ecbc97f14e2243e9632ce53c5c89745d0d0678c316b2a658cbb847ab65ccaf94517e194499969987d0b32dc8b94f0b359c2bda72dea08544c34fc5c465852a9e50507)
(br 167
(k 8 22 0xab0a1256598c12669796e4dca186927e0b92dcad95741c648cf22e23656ca386d27e304648cf16e2ccbf09d14a26c998529721143086f27a6580652dc528a126e54488897192599074bca189b0a525e6594e1820a894aae85c4af2a2684ad94b302154a132c3e8bd23646846cb950429c1825c8cf26e45ca8a7a2224e8b08fa2aa5f865cbf2f42365ead617a4f55b08ba7a5ad4b0c91062bc4589b26e5cc2246f11a28c5f81f4a7194ad95119e25e9989722e8688da824fcc3)
(k 8 24 0x598a315f32c2665f8c72ce17e8da6e56c55caf9732eec789995e2662e4ad95143463d4b11b2eea186091b27c17c50d515fc18291a7e2a6b09171370609266593f2b61f52f0bf27a5f4ae8c111a1723e96e27e21a6589d4444dc45cbbabaa0832ccf08883da665f83899618456d21282604aa93d30c32c53a562664d83249e90d32ca111e0cf26a4f42f87532c9b89f14e30cbe98215e1024e96e0b31928697f0de59c4693d13e2fca0a3619230c9e91b48c24650a0e13d20e46ccb0cb2745556b2820893062cd5d282274509a14cc5757d0b31f49185d2942460fa15c578519550c629c7330c1c49d2c2266a0907256204bf0bf134478ab0bf31c9e86516e304bd0b718e18e52853a0e574295410ab22424622ca32bc4b8539332ba484348574b7504b3055a468b88b865069274cb01089d484a0986123174b099d29626c8d8cb1426b47153d2fa684c12e545))))
(br 136
(br 97
(br 101
(br 96
(k 5 20 0x14f2ac552a64c48e84523650c0e89314e08d194a31662941a8411a233c43495)
(k 8 33 0x628a5855aaa58cad92f26647ca193714551c234c516633c10e2492a28c9d25a11a30829c2495112a4691215c0b6226288349562348f93a6149689698a1283514506a228ce8cf2e20d42cc28ada3449698505a8d85186897e1bc4486795e29c5983a0ab15e56ca88a7116448350860841c83892e1843d84688a2546882d25a144274410ab2ccca8ca0411564e8be92a4b4c28350a20d2228468ca6548111312a3148d8890ca204678289661e85516d18a2744a97d27e654224ab0a213a3289faba2ccc904e88b29e47c2f86f13633d8b16e16ea28c59a229c3181a49511247c9aae20632244ab4a0b226c8f8cf26a554a2a8614e0e8b68a730a8d83d96d25a46c2799519e1e9412944cc9b8599565c4a095119247cb184ea960ae93a8996b2c647c51a7e266ad855a5e15616e324650aa294195850e22e260cc554d1d0af27e4bc28c8726e2629989732a10e598cf22e3450d))
(br 107
(k 7 25 0x2ac4f9161560ca899432c66ac4994f2ee1f4538710be4c46391b0a55b4868b32142947f0ab051294830528c668829c833042244387b0fa1dc408d12da30444c630be08d294438a226c6787114e518558a71361c44190d11f50c97)
(br 104
(k 7 17 0x998a32ce14e8989f31612e274bf09b09d26e5b49690d2fccf0cf2865c4af0518cf0ba5f8af32a4582bc9d0f6434999231824b54b086ae28d82ceb889705d33c9d1364b4b30872dc29cb692d45c2542356d0de2cc4191b2aa4b4a7831a8a106ca87d09d33c57523294136be90d0c646c60d5b26209f4c57125a2ccc5)
(br 82
(k 2 2 0x27485)
(br 91
(k 5 12 0x8688b97d2a646c9691d3142fd6d0c50c64184e8e20c6288c1)
(br 98
(k 8 27 0x60c604ab32a23ea2855a465c42b6a285f13e274bd0bf53c07b2acb885f17abe89f25e339310a89530c68995b25e25c8f84f856cbf28e58cab27e53c2249b15325c5388993f13a5985f23e4bc851135142f47d474166a285e93a26cb894f262a18538af27e4c4a798b13e26c51cab25e86828a3d97e5949a8a28fa5549791752c2542740f65f9561f51330647c978bea2e0b25388f9174345c4ad98b17a2f9462262ac539651362f4348971310899565ac5e85f2c62caa391f27e1f497a3a53cba90a52d371772fa594b38b309f4345f51325e166a7855a6217d1b0ab11f27e4344e86f1561dc649462045785197a156bf89508529c4742f91b1854344e89717a3d91729620c8709f94620c52caf13e0a3a3a514448f620cb996326e19c9795653c5444589f21a4dc448672864b844966ce8c189f837aa650c868f651c44d77296296b5855a2e4bd2d)
(br 145
(k 6 18 0x1563240e24e8408d895647c5994513a5e91b2ee5d45457d08b2a259cbe88fad617ace889aee28aca81d5742f4ae95123e59c8d8bbab6aa84e84ea3a988be9130f64a97e15660963)
(k 8 24 0x1828d87b10650c4d89f90a54420c3e83245d1165592d0be33c57a260c632445044a7e0e26786905585f3524ea1a21c3049313e16533c7d25a288a597d28a14c4392d0fa4bc9b92e10a5e81749d22625c33ca988f8a29664fc2b8a30be5e8ae92a3882cc716542f57d09f14629c468952628d85199223628a998b327e47c988951ec33d0d1132364c4324510c64fc8f82f51d19233cbe94f4dc1ed0d5c41125e855c89274988898de26ca595613a44c6488993f26e10c2c89b0f625c408bd28c558ce1312ce5c56d1532f42755528624c2f91f23620424d7d0bd61428e2ea1a156468274ab23e53c1688125412a558f60ae4dc9718117a4c48e96723e5aca590d4fc2f4b8aee428b689f97a3249690d0ab4c450d4f1695f444ca345cbf))))))))
(br 103
(k 8 25 0x1462ac2aca525a4d4b693f22e4189f90e1a2bb90d29e5ac4c426e52906166a193f13f1ec53d2f10e658224ad30453c9997e28a4c4918bf25c0d12744194f146578c126e23c838c71660d22b49b8b32ac15a4e89f94b2cc408c10ad2ac9b97e18e32c4544c4c431d1329e50468a3608b2ac4794105d3042acbf21a46cd709d1ae41c9192f28222c528af1665e8419372e24fc9a94b19621c3784d0ba2ac32c5594a1772cc558cb2fa14d1303e966578612de196608c70630fa8684f92e08b2acd70590a34cca59410de226838c110e2bc6b8c714a5ea3a10e45ca089f16e22c578b311d17a2743f94a1f444d1b11331c2550d11348cc9)
(br 101
(k 7 19 0x8f8a513a438751331332744690723e45c154a52bc2bd432360a71a25285cc28b6211ec28bf4cc1d45587f10e3143d89720c504ae92d29e5788d8c614a598294ad13a52c5f8c918a25d1708ba6256c6484c43b28a578b350c0c652a7e5b85288d96e4986092a18226a578c523a25421cb30f615e5288e9532ca4b44a956898d7)
(k 8 27 0x2bcbf1ae1921562625784ccab20e5e95d27e0fa5aca70ab1841f4b30ab27e4d89993f2625a46f2fc22c3795731641c599372664fcd70ab0c92cc8706b86f0fe53cab33652cad8c120e1145189b2ee1f46494a8991f03256b262304bf45c35c9f0c957c9781f48997e1d4439072c66744a81f5132fa26c1f45748b514a089f11d2ac6b84d88e95658c56a6e1452fc5585f13a194979412fa4dcb30899466397a1135151707d2826b44a99d594474439134c4324a548c14e528898d72ccbb899ab6304af9231134c486a36344474a98a098a17a1069989b2cc1bcab2fe5b48d91714e2b4688378a72364b45689d17a4744b94a17746d0d0d12bcb7))))
(br 139
(br 97
(br 101
(k 8 32 0x9881694118268ca58bf1d2235532a20ea3881d4743289508995d1469f9413148f8691313162acb914162457ca0ada5dc17d16e629025045295d2421c49891f1313165c8cf1a2254bb9475c42e45f95f29692860481282a28214a593a08d44ca595f25e0594c4b693d28e52cb88c12a25151d294a08b918ab28a591f4b45056113310252ca284e94a1cc4c51f0e2194609921824fc3b98b2c251c5796919e2dc988a517226244cbf8b72fa304628b90e22fd6524aa18304c0a3a5b4c48951a25c46797726250d0d09093a4cc3a86523a5b46895f2ae15d5f462a865043894b0d10ca5b46296116e57490941514082b09133242ad2d15d30535)
(k 7 23 0x14f1672942d86513a31c4b8b928a5fc3d8bf27e0ab2949f87b1164d42fd6118e5145c8c526233c474989828985f8a348c3a4608a513e4c4304b928a58c5b94f266c585f94b28a2265293150c8685c889a7a274d10bf296266b6853a3aa089194b14b4751f14314e44c6087125e294c9))
(br 92
(k 6 29 0x47c169474be94530654c3289715a2749f9962bc4985117e624b18bd28259c18a5b56513a1c52b2dc514a70cb50c4f4a08a315e24c4096517e604b38a728658d710cb27ea784b92314a8989f)
(br 137
(k 8 29 0x4852310a224b094b23a25cbd27e4c4b8855c8e97e648a707d19e62cb794b13a23c418a72d24fc989711ec4a82fc9893f12e518a710662c3594b2ca1eca108e8369566497d24a2543a88d2ba4d4958bd3044382553112e50c2bcc50be2345dd2d0e62a65f84ba6a1af474be8a32561943a89510250cc111d2d63045f8af2da4d42289529c5b56128a0735b44e94311e284a998333c2847b0af594cb13102bc8931628d1d31c32cc10f625c2f9652462f43487d3a42a21a45593f10e304bd2b41530a726223ca594547423c6132c3a46912a1ec2e9231265788e90a27a3a4c10e92741d25088a20c20ca31612ca4587d0452b43f8bd18e528658594af18a2fc538874d4d1)
(br 145
(k 4 7 0x15617e49474a5652c62887)
(br 95
(k 4 14 0x3244349891d13a658970f64945696927e27c678b7)
(k 8 30 0xc296e2b4498a32ee3041d4ab2423242dd3d09d1452342c96d32608d3044e8a192e1425286d25a6482354534264c4e8c50a1324b71435ccaf32c7493f02c8349d25fc638a13426b4b692d0a99965b52b1122ca5396f0b751433ca38931462acad2ce47ca794a304438c505749e97362c958ad18e528a728a59c8f89f182315334c4604a193143425657ac61f43044cc2143a4a096e28464951294324c130625e156a794730a24cb98b72fea988b0be3145e44cc55ae620ca89472bc4b8274a519254ca09b518a2e66098531ea591f1331332dca7a8a15e2fa609692a22150d0505535ccb682f96e4944b91f29e9f85b8449561ac5790d33ccb05cc579963145ba6625c3d94658c14a4fca78a730616e39996434518c92fe47cc70b71f4b3a3a054d3d25a5b4519771825144c4c729440aca5f4b588729659c8f94f04095e9a96313e1f4d106096e314bd))))))
(br 131
(k 8 25 0x13114717a624409713022b66897733c539632da4bc658659ae4945554f0d11664cc608c524a53c538d70d115a4f4c497d12653d5311632d1308315d48d410a32fc16e5e88d2e244c5392e2464ccc917218224c4e88b22621c116504bf10e678678b72bc52815b2ba3e93f28cb88892fc3a48f2f428c5e98a14148cb91ae0cf22ca09661164bcc195f282a585291331e1cc6089b17e2845c9512fa21c31c9f16e538a599210d32497810289992a79960204a589d48c479376045997e35c2845999e27cae93f2a217a608a718a2e525474324a09772c62e51b)
(br 160
(k 1 0 0x0)
(br 142
(br 192
(k 8 29 0x27e1822acc30ca20c3788f18a0559ae2fc5387d28a5e8af0ab23c1a4598d71125182ac4797a6297d49426e304a32342fc6293a166308618ab3a414730a654749026197732c2d26588f2b65dc5bce9166b882fc65a8e5e43496f1269885588728a204b78c717e28c268318fa59c5e84f481314c90274bd11a52cc198621c398651063240b35c4c332c2bce90a723c2f52509d17a6b8e224a30632cc928428ca88ab16659c2fc1d4c1494749791926790d0934bc18653a3e2be5b8a5)
(br 153
(k 7 25 0x16632c2ccc92e20d635c5982cd571ae5d4b493d2ba52cc795b14e9896b2ce5c51306399617cb38d71161d4349251d26c4b88c21ae1826794a05d2fcb908708d32c5c9712dc44c6186496e48cb598a18232c315130da5dc918c920430cbd08686091a5c428cb919e618618b931c4786794a2f444cbf19248d510898c11d44785999631c4593d13e13a31c2a8af09a224678c117e1b44687d226544c911331444c811ae2e432ca51d248ca1)
(k 8 30 0x63ae210e60a9e29eae86913617cbf82ac59aa6478558cb2bc304c50a72f43e8b906586f2acbf0931923885ea461260cb29cab2e259c628408c7196458a5172a885188b0a318532cc951c17ea88a119692854491a4a6b8608af2e213a658b30c131c284609560de6487494a35ccf0bf2ba33c918b928e9881822acb91d20faa59370bea785595e194468294e95c44e8d7151314304c589b12e60c2f857a6e988c194f060a8e53cab1662e425c4f0be194c799615653cc90cb0a53a4988de08128c4e865ae2314599252fc29e63ccb0f631c3e8b31d2679864340bd1565f8618cf12e598a7ae217a4689d0c34c430ca50c3314055a4ac58cf14aa88c12e25e4ae9ae04098a156989351822e4c308f2fc3052531e5dccb0cb0c32fc5e8650de314c907d24a294598b906f2aca106094b0be31c54dab30c5c96f2b66ec68da711e5dcb18619462a65e967142494a744cb5a7e1723052f0c930a8f8b7)))
(k 8 29 0x33c2b5453521a4b692d2c229c26a2a2344e90c24cc568b333c5f5a111e26ab08c72942b4b6846ccf1652b44794a25496b2a3145c853c6b88f33c458c5062a46618a514e2e4568619665e8748749b92ee6046b8ad13a51462a6a5084e8234d094a15434a6a514cb0c298629c54460a9e17a5c8ad13532c478d719e2da969332ac2b44d48d1655f4348c31164946293d0c12ac5cb121d20e930d352a65ac5b43a4a55745086126626a538529a21566b84e93532c48d7d13546c3a44a8852fe46cb793f11e2846b8cb0b49e8ad0ea2e496ae205793518a254b295327e1ec559463446794b30cbf052a7a64a2606795d1823145c8d715630d232da23c9f8bf25a89a6227caf8b7)))))))))
(br 98
(br 115
(k 1 0 0x0)
(br 109
(k 6 17 0x48496847c8d13291a764bc4b8235552b25acc311e60470c3888520e2b46084d2d623c48cab27e9b888a8a25a2348694225a48caa8ab2b210e3488f24a574508b927e98891a2e27648d35)
(br 136
(br 100
(br 113
(k 6 19 0x3687d1662dc4c48514629a5f49a9072fe47caf92325e4cc4793b13e28c8717a13e30c4c4ab0e64848393522630a428a34748b941)
(br 97
(br 185
(k 7 25 0xcb4345f94522621a4c85ba461bc1a8430e64dc428890bf09d3460ec4296727e45c5f0bf60c2fd6b04e54c194ab88621a3b92d2820be9b8868d629c6587328c2fc399532462265394125c21a4c96611325c44ccb0862ccab)
(k 8 24 0x5a49a8a786f26a2151d1665dc23aa78892a29fa261669094d25e16d4ec978b32d632c9a9632a2534a5a3e32e8b84f94f0ca30a558cb8f630a3186729645d3311f25e51ca798110a2cc3e91725a25c9f8ee082a088685591227d1b13f23e918908c888930a4dc2756d28a0fa38a3e48c968775544dc14f4351f264a39532362144354b26a504aa8b690d4ecbc91724629e96a860de26e52c37a3e1461cc9707f0de5592f06d226534318ab0f62ccaf13e0e2264a687b29c28c8b8ab14b50c770a2a3e91b7613b6149191b156254429651375345355514f52c3e84499621a3b9172864b53111b26e4c45391728a0a32249f87b2b625a98816ada5144683d92a1f4538b344c2ac670c21c42265189514e27c5982d2a22ac39b2e28e5dc8f86513e2745383dad24dca7a1a21a4b88b9311664fc9189725a4343989f26e2f82f91b2dcbf))
(k 7 27 0x4388b8af116614599562344288ba6256c51c7b1321f421d7744c5b91f13e4bc27e44ca990d12a65a0e15e17e4c45997326e2f44c88d2b65dc45c8744ca095f10a1f4a991f25e28e8389f0af1665ba660f62fa5584c83e917274e08b7a3e1c4274890a325456d4532c226a595f29e8689f4ec23445d1350c5145796b2264dc55a4605597e898899664bc8b94d2462dd1b)))
(br 97
(br 95
(k 8 26 0x14526256d3b05144e89f10262cada768fa9a6744c51d185174a3898a7e1a21a46ba66262515710d154c25c3d8b30d114e998988be8688f9410e228c8da2e2622628ba5a13a4742b64e91b535230968f64fca792113a2ccad923282554ab0868c647c50d4b2aa2ac8d82cd0d5ac9f88f92e23e9183182195656ca187d0be6b85348ea4623e3187d0b4214814dc2742b21f4b6912428af0ce28c22cb31021eca09b112e23ead8a70be5e49697a15623a4fc2144c4a72862bd0d52c2acb30ce2625e4a31310fcc18a984591d614b691b2f42f5171235945b48ea6a04ed6d234a195b2a6254be8f61563491b0fa20438a5a0c61562cc4b94b27e4c440a3a50ca88538ab4342cd450714b42ad1b0519565443f4dc2249d9452b62fa9195324210c2acb326226a5b5951836743888f84087b48c969212da1c4a89352f44fc909352362faaa898c29350ce204c893129a5045595516e2f4e3)
(k 8 25 0x15b296544a696319745c349671022bc988349665646b96523a4fcb58388a31432745f4d126215eb29c50bd2cd1304d97a23ecd95b0ee4c450caf2a220c59828c9b14352ca885991619c9783195e1162cccb051a46a692e9b81a22744ba8a5549fa3e5b8b68cb13b09715ebb886996554c289bad227c5b94d27e46840845d8926227c5b92f23468aa64d4204a58af28e2cc5b97750c25cbd14b1cc44d234b421a29cc18852821ec8d25e44c4e8b317a47d1b0b58cb25ce313714b2da594c4947136166a7a265444dd4d13e096b12555134fc46d5b25e2d2534aa92f4ec52d6308e83da6289b2e1514dc979ae2628b89b851a261ec979174cc27c27eb39372d6514458be95e116bfa264bc23a89a620bd214969461dd2303097a224a696913245c4a89d1962bcb69c61834fc3f8af2b665ca29471c645d350e3504ab))
(k 8 32 0x38d1313628c2c8712f41c62ac34aaa734c889d23ea2889a9e4d4b288f93b242a684581572f56b694cba468e82aa559c6ce871a2e2aa5384dce329e51cad9892a25943d91727650c48d1f4cc1ae5582acd727c8ba3617e44d0711f1c658cb291b28644caa899a9e1144586918e4bc538872cc534cb0af133474718cb2dc28e5dcb497e45ca08b325e21c46cb70ab35c52c4b94f16e504e307195645ca08a726623a4f8de26e659075b417e8988e8474bf5aca196548c438459ae1144f91723632c34af226e26e55935136534a094323e5e4838bd2641f44cce31534dc2cc56a4645cbc90622e0712fc2c86b10e17c4498723e45c83a462f2c087d09da464d48ea662b6b68b4a3611630a44d1b35c1468992e2465b8cb23448cd102fd1d26d0d00c228c5696d2ac234c726e8992f16e5e889a862268d89f16620c6590d2823442dd074b42dc46c7190d4ccc093f2aa29c968469a235c449172264dd31)))
(br 139
(k 8 27 0x2dc9890d1321f44b8c923e25a1b49a87d29e50c9088e88926a17c9892123664834a4a304494e932c25a5794d2829589597a15e9180ab4fc3252d4743499620c474a313f4d43d96515a2e49092324a3041b4bd44c0c944d212562dc9291d236304bf086a2617ea082748687f17a4d4a0902296b08bf055902928a310d1c45cd6309e92d4355310d57c435434fc9985450d08fa96c092d534474afa6226a4b4d1068a9a4951b13f2627486594148454c4b951156594b894d2363445f5350ca3244693148cc31410bf2dca68bd1923042f51d15f28c17e3295a226508504b693b0ee50cc932c47891ad64ace3)
(br 134
(k 7 26 0x2420cb1c45187717e0c41044093a1844ed211214ccc908126c3a846c812141868d9331969b890a0e0c328c4d97d0c241c9286f296204478c72245c8649661853246593217e22665ae218619625c428a3604215370c92cca793324a23c4c840ae22e2d8810cc9484638214c314e23c468592fc5b9562ba11332c9b93f2ba25c3b94f29c998bf1125086188113f4843890712e23c5093e17ea88c1)
(br 150
(k 6 24 0x11b13117a32513028cc332e41c65a263297d29a51c749410c923c5c8c70509234c4ab0a12823a4a18c32045c5350c3156324508d715a5544793d23e27c6394d28e50c9b94116e3a5512c23449792b)
(br 116
(k 5 19 0x1712ac658c3082184c087d34a50cb695d2ca2cc388d12a24c513)
(br 142
(k 8 29 0x38c8d843817e6194634a4c93548c30c830992ac15d5c4ac96d195b910711ac0817eab8a727a61ad228e4784ca9646c208264ab2464845788f31240a261c348cb7053ae2be82424c94924626e5987317a23c57a262425f87194626abc8b723e1c4af9924940874dca327a104718c716626c5583249198651c379121a446d3314e1564799711341ca792508d9861a49994f52c3255f0a32e430a620a330c5592517e4bc4f8b72be20e5749794f11e4cc8f8e3325510649660d25196d50441c41c3d30427c2bc3995629c638b713650441c4ca462e49294219214714e27e4697d0ca4d4c31215ac2e45992120e4c49aaa62e23d8838e35446084c4a99565082ccc363c2ad770a89920ed3b44c29cb7089a6e0ab2764dc21a2647c6057d28a30cc491b26a38cc91315c42acc15a4276b391f26ea086493d4bc4c4448a11325b49e94f26e38c3388d18226c5cabe20ccb)
(k 7 22 0xc909b27654cbc8d114e4f92511a2fc28a918ac95a2f45545e8aa2aaae899856a466053d0c90bd48c608fa17a5554b13d1a430d6d0ad24652c539711a29a8908992da52c689792fa9d8264c12a20ea3445eab251c408a14944eca38c924a9886191a8985796e246494ae88d17e4ac90a825345c92f)))))))))
(br 91
(br 130
(br 113
(k 5 19 0x1949687d23a45c5c4a893f20e51c4fd4f2ba50c475172ae4b4619614f42c555155286908538c35249492b)
(br 109
(k 6 21 0x9581ed2b0c222ca096919e5791717d27a26c9994a14a5384cd2130c5e93f0a71422ad1b11b4b446d0709b44425cb324617a246c48a716641c2f56513a2942b8c4a822369688da8a0ae9086aa1a30cb9)
(br 154
(k 5 14 0x11b2c24cc305171961ba3288d9622c29488da9223cbc86ea9e2cc26cbf)
(br 110
(k 7 25 0x1c51b142264ae94f22e2344f8c11625049f93b25e0a72ac2ad3312e20c288bf1d91848b86244b86534a304ab050a2e1cc298d624c979292aab1852a8635e3e8d78e20452ac4e8c117e26d2305c9822e88b11b2c4b0a560ae478c49232c62c4a0a3a246af951)
(br 134
(k 8 31 0x5089b15f2e610e3da6632e1ecbc850a663e89714f41cb32ce13329cbf0bf51c29c13650a66658a5aae4fc19641c9b2ae56c978a312e4fd3b0bf45c17e3044c8539668e93f11645cab306196958a7a860b32ee51cae93b19623c4189b12b15ca10ba204a689592e50c6a89f17e2ac41c6f0b30b329c4e85d1965346a8812769991727e02132e5585112e1c4599430ae27c299451466084b84acb34ccb113355cb9052c5855f2e653c652cc4f9592421324193b29a45c3789492e12e4685927e22e1968d97e17e5c82a84f90a25c469826182c4b3196604a39832ae266509112865649694f22e4fd510468c91072643288314520e4b447981296508971332e4cb1862c4a78c112628caf)
(k 7 29 0x9791b2426592d0f660ca389f2462fc5988f524ae93f2864ac998a52828391711b11d0a4a3a6149989d11e51c524b325a0deb38a4a7625aa198317a8d95d0cba669189da5656430aa794527615c4f92f2fa5756141c8b97224646c5caaa14314361ca49332964fc9592d25e14a67a0e48c2955d12357ca896b25245d3d11727a554a494d05c93d28e52ccb26653d0725257ca89111265788d859972558c3))))))
(br 115
(k 1 0 0x0)
(br 110
(k 7 27 0x5f853895a665e48b8651164b4b8861282559632c254c1068f9d223aa48ad0998a72ac74829086584a093623c2853d13322e5842fd7128a5944acc92f2574aa92d2a298826ce94d427a584b18a72be23c568bf28a264a79331369493550c17a23d1f1620fa5095f10e2564195d0a15045ac7b0c929c5595b029d2b2742a8bd1465f89b38c6a486a7615624c519232a6262ad9352828d8d1)
(br 131
(k 8 33 0xafa8253c458b3312544b687114a4c51d132584a295527a2b433d1b09da5a6d9330a14949088e93118333c958a31160cf15a5088326433ca511a4ec474e914136d2314e2ba4942764bca15049992b12d36c909961d268827e4ed1d10a22c3e8d12c2594a294d2da294998cb2364bd411330de919252e429c908b91b65e90d054d5b48c4790d0419962cc9b1c629c6da220b3514a493d2c223c9691b21a07d0ca29d3114116650a3a11d494bd242246608b11a22b4574b92565f841817e9d86f1662d24c8fa5442849f95321a2644985991e4ed4f1312762f52d0be90d32c968c111e2ccd6aba13d17a3e8d209894932d5327a4bc4b96d25a63cb394b29e27c638bd11ec38a595e1324b45e9512da61c5f95d27e518bca468e9412664acc9)
(br 139
(br 97
(k 8 27 0xb91115b49752cab8a7146214a69310b14b4a997e12d4a40b94754b2b24ec52ca8a4a5c53f0b953447d3132c2d29894b4cc06493a1f5311324b50d46c5cc1622749d94d0bca962c82925a868712fc4c91a27e47c5389d94b27a2369891f0961ac4f8cb0fa28cbf2426889f84fd251a2514949432424449aa3e58ca99332ba5344c88d2364b54104b4b49625bc579410b2b397f09fa7617caf9312668f86b0fa4f4658f61a2528c113109d2ba9293d2425fd230318a52c22651b38c748db)
(k 8 29 0x9d864a3a50c9888e95f24a192a594326a484a113b2b474996294bf874850a5a58c9d9452224845690d53c192534a18a532c3d8ad47c15611d5a453ccf284529931d2658c129a58ca993311a32541131276434328ad24a4fc6094329c4744b5312c250c929c61925189a92d2965051b12528a62c9d8bd1621c44691f27a4344ccc918224c3253123628c538ad1c658d2b0af0a72fe1a43988711e53c518532ac9295d0f61942e8bd27e25cdb12d21a6880f66a95a3445fd5913a54c8d92d1161c49494510e1f4908e319224c74a4621a57c428bd18228c9e92d10d3248f97e26205093125a8693315660cbf15a4a4b094f0ca1aa959430ab23a17e98a4a09728a2748ea4aa0996236608a317a2c42ace914a1962828fa4228617e8fa4616d2ac988ad25e2743a8a136c2c4868a5344b9))
(br 116
(k 1 0 0x0)
(br 160
(k 5 21 0x16d03a4cc5e94a26c47d2325a246888e311125c20cc311b58447d250fa2b66892117e4a46491d)
(br 113
(k 5 15 0x558589924848d92d256222528a717e989612924f4928a1)
(br 142
(k 7 26 0x30c0cf2744b8b998230c53c5d1462cc5584e852236508afa8e55c28a4e8c1061abe468a107d33c3555715f2ad3327e5f8871324bc30c6384ccc12644588111a274534678b309d21c3787f32c4b846ccb0ca9d89da7e2960712643e8cf16225cb3276978599462acc914b07b4ccaf11f186534284c11665ca1a48c5e92d)
(k 8 32 0x1231724ccdb10d12e4cd2f19e0b936cab17e3440b31c430cd125a3053109d1861363292d27e25c478608fa13a5549f8c114e47cb32fe1c4ada1a2f44c8ad94a21c97830c514b307354c3291b2864b4be9a291847c9b2a65ccc288725e53c688c71aa1bc418a532c17a4d95a2462b4af046a4623ca28af36c21a2649b15a22c599652ba54c9f92f14a48cab44423e6da6a04c89d14a32cc32365645592f444679334a42ba6d89aa5a5084ccdb1722845587d27a5b44796714e53c6591f09f8c115a88a1a90814b2cd4f28a28ca994729a56c9793f2d646cac8d5276274468cf4344781951113b23e4452f1614b4195210712fc8d88529e658ab09a5244cca127a4d49199225e4ec578a525a4d491a5611f4ec9a88f14e2c4948bf2422f4a58d11962ad25))))))))))
(br 154
(br 137
(br 115
(k 1 0 0x0)
(br 110
(k 6 24 0x18e19ca122e25c8f8e911e0da5891b0b128c2ac8b05e4a12645196d23e23d330e20e25e8bf1170bf53cc10891474cc8f9ae8e9552c2574688e3)
(br 144
(k 5 18 0x2aa53c6795a1a4999252f25b4a289922e294618e9192474674d1)
(br 100
(k 5 23 0x5446a83287186d0be2cc9596711e47ca729e2649193328457a925545e92d11a45c94911)
(br 145
(k 7 20 0x23e38c9592917a2b44ac8f9772ba26c6396f1121552fa5e88918e0e26797e181264e31291121c6ae9820c3564d10ab1662de509671546043057d2b5250a14b42ba1564eca58cf474368ad0d220c618bd1323052528a294d50d13a427423e5f5252f49597f14259c2a8cf0bf2b4a28a525a8b88d)
(k 8 26 0x18606538c598d72ac9599d11d2f42fccf0ab2ce8b8d4a527042f492aa25e46b4618bd1c42f5710cf4b46891114a0cb5248d0968589562643a8c714a30c1626891a38c2b44693a888569824741c658a4a24a5e8968b11864fc8e8e318247cbc9aa5c4305495b43542bc30a3a574a988b10229c24a8e81d2ba2b4458971461c45393213663892a2e2b638c2d2a59561fc3886d0ea25c730be23427e54cce88b10245c469792ac8712519e588b30ab35c528d1284b08498889561b49499d0ad1a4a8860aba18c4084e87195a30cb125a21c0de4ac9995d25a4a4bf33c5289992b14e09b2b4b699d2a29292d2a6a58409612a2304948a52f42fc5e8e22b25983491aaa8284969492fa5a44d9562f4b69712aa4acb08d119e494e9))))))
(k 8 31 0x59c24232c569251666da664fcb096d25a4ac5051f1ce20a6788fa5e0e736d451922fc49414e5793310550c9f8c70353044384ad771945052513b584db13b2b4588bd23e1965f8c90a548c50c6394d24a48c649864b5170cb4a445d1b08b8af2b64bc5e99d2aa47c569b658c8d8a52da3244bc8b9562fd110af20a5249192b23e494e312508d8a52de31ca29292c25e490a2e4b4a69552b6524739862ccd1133236584a994b25e2ac5094924633c2852b35c0c145cc34744ac2acc111b584ad88d936236a1860541554b697916152429d2929e344478ad25a39c719ba23a30ce9))
(br 161
(br 115
(k 1 0 0x0)
(br 77
(br 110
(k 5 15 0x55c4ad1b0b94cc9f9372c23444f94718e4c49691309918e868e3)
(br 130
(k 6 18 0x28a53d0d2c62cc5293b11135c5dca39490cf2b241c4c8a12b623ca3a1a17e5c8679968d84fd0d0c34cd290b91ae9e8868bba369589b9071162e435c9948c162619c61861665c8cf2ca5049d861a464b4529072224fcdb)
(br 95
(k 7 24 0x33c9689b9770836dc1ed1f37e1d4578b326626244c4593f1ae5749d95525a1624199e305110b4a22a3888abe1864f84cd0d1a260cb289d92930c6b89ba8e8d8344b113b30c1eca30cf35ca48a11724f44a52d113116484d513e46d2313f30a484a48b125a33c869672be27c59a4a09d9868fa8226244c9d91f23617c444a70da2243d8931824945c8a1282658aa86a8ca2349693f2225e92b1132924f4508b930e47c9591b14b4cd07)
(k 8 26 0x574a08ae9b62c436ca7a3e28a6a93308d30c6886186191f35c30c30cd715a4b5230ea2bc838b317a354718db2668888fa5206ba6e889961570c331cb688f14e46d1128e584a493d2aa186306564a495526651cae93f33c53a6e19e8389193b18e53c4988f20e2bca38ad16c614638c12ea56433d4519651cb093d4a4328bd1112cc508b90a1355130a0a427484b45d4c312631c4c8918e920caa9491233549f8cb44caf89f2664ac9b92128246d250cf07b20e4aca38b30a74dc9713736c508948ea0c34446d9322524f846ab22e425c969aa24d0d))))
(br 63
(br 110
(k 3 7 0x46c5791f18e35c74913)
(br 137
(k 7 21 0x12503998e276949614b41ae33d2d3465249faaa2e45993712926e658469d256c1464ba420b948d470cb354354354c317a33c4e92128a47c276aa9452c25c45ca52252ac888a6e252a392508b0c32628892527e33d232fc0bf4b47b06897e22c9316606532c9d84b94e5dc458af1112cc4198619ea395b172868928e92843a40e2929314ec468a12222b49f85b19e1ad1705f8b31328893728e4951b)
(k 8 32 0x11715e27c28cc136c22cb32224a41b650a4a2828f85791a20a4c89694e1cc41c7d26e20e5685996214e234bd05ca4653c8693b2524444698e3447484350525a4c44999622e29ce304f9c60a738cb327a45c958bd1625249090523e4a4868cb3243545c841caf22e355231c62c46797e0a138c658db25c4a40c14a465a3e2e24a5372da23ea285891b5642b29b94f54d0d0ea26425ca38833441834353733ca088f90d18e55cb389713e51c909734ecaf94927a494528bd08f97e4949493119e3045293f45c47c4c89ba36718bb85dd114352d131196504b904aa22918918b936c0a74352110d13b65c588b910666c5f85f99e30e9b94f28229471a3648c5e95d1612469e89ba5a0cb43529414749860a2a6e2fc9694f1615051b2da3445693d1c61ec38d3b3165ac9892923e26e26e969072ba2b44c48fa4617e718bd20a8882b51132c4c4b592619e2f491a56494d7)))
(br 49
(br 110
(k 4 12 0x5f88f0fa29ca09332624b48f94638c43513)
(br 137
(k 8 28 0x86ad632c52ccf04fd4b2fd1711614b45cc399b24c4fc832b646c2fd3b137294b28bd26218616b2cc1dccb324234d71a26bc0af22d3b2b612c5987b1824fcbb8cb20e5744c4d12665f85f8af2ba4ccd50b333c2fc579a317133d4b05fa963449f96514a4ecc295d45c17eb58cb29620c2fc8d26254d3717a8888b9290b6a1ab593d1ae2e4ae8bd2b64ec90a8e0c32fc6aa4a0c932c688b914a4c4a11253a41a22cd4b1d256c9093b11628c11124cd52ba51c495171062cc1ccd119e5f8459921664c83d93b35d23)
(k 8 31 0x15d06582c94b1b64a5174ac8f95b28e11e2753124a276969372665786d98e0c132c930c125c918609c627c4b49d8af41c4ec6396212e688bd1d220a444324e31a23a4869251b625ca09661aa182828d127629c8384157713a5b48689336c504c70cb4b45885797a18e4f8972e42e40c94c44493f1268b99658c598d12662c4678e32fc16111225c3d89f3244451f4344592519e1174a44fc8ba222963d91f11f1964dc58ac62f4bf0869929085dd0d54c3254712156c47c86a6623e444d49332be544b6959095354a388b24a5245c96517a5749e95328ab582fd554ec33c2fd115045548b9c62226142c9772f2584a493d14b58c8b8a52768284dd0536c14627d0510538c9296d17a2e4688cf46c36c9d9491324a49290d4b4749862462d69b96d17a38c9688899e1869893d1110a0a0a8da0e23638c41d054ec5ad330d14a44ec930992369588d996494d7)))
(br 146
(k 5 20 0xa584e8991a2544588d72629193711746c569bd2765b4ae95525a434508db)
(br 70
(br 116
(k 1 1 0x165)
(br 110
(k 4 8 0xd717e518c722e34456931)
(br 131
(k 5 17 0x52c9888f24c50a262949b94f1924cca091b13e4146d90d)
(br 107
(k 6 20 0x3b8f64149b896a3657c5f986274578ad11b22647c94937266588529051324589197a52c30ccb14233ca492b)
(k 8 28 0x4a4688578cb27e2c4688992664dc4fca795d17e4b4b689484493f24689aaa27ca393330c5e82469097e32cb197929e2649994726e56a222462428fa2e1a230a17e94aaa52c44d3713e5dca08bd2be51c9191746c48ccf0d52842bc0cb324af27e274afa2e2223241644a42553f28e1aca8b225f88916d304459862aa9d86489328432cc70993442fcad0bf186284b10bb91f2a657c9d986284a38b14b41928897725a2851b11f22646c99ab617e28c9f0c92be554a79452da4dc8d95733d0d2920b12fc6385896d08943419230c58a269697313e29430c4f90d28a23cb189d34430d4b06898648c65a6e57d110d526e5688ba4222e67a6218658c2fccb2b251c58a0a064a2e2d68299631ca08b117a46c68a5610d2ba44545186554a795b2ca5f4b691f1175049693115a4fc33d2317a214db)))))
(br 110
(k 5 15 0xbf236458611324cc9688f23e4c46891718e252898e3)
(k 8 32 0x12d2625145696d2425749f9712c4518c126e1d43e8cb44c41c45c9187d2ee54d131d24f4cf21a1464b45392910a5544a84c96625649859a0e48c1f4ae97e5244a53d13e38cc9145096a5246cb09492625b49993d2ba51c8b93f44c9daca0458889261a4ad19e27c6492b2fca48e92ca38cbd0cf1d2508889b62e42ba6793b27e27c5f83246da56484b189f27e8b8bd0af41c9b8b124646c71a0a2ee4dca281321f457a2257c4f885654448a33244e8cf0cf12a91855d231922e9490b121a988204cb30419288a3612e3a83251125227c2e965162275170c94f46d89f9c609185d2748b8aab3a38c64a221c696896a521d4369612924f4bf17233a43521064aaa4a4918649c65ac6793f17e2e5051051c65e8e930c33c718c323647c4dc4cd3119646c29d2d2aa2f482a2211b33ca112d4a44b4ae931172144aa92926e2745e94b142898889370e31869694b5b4d7))))))))
(br 168
(br 63
(br 115
(k 1 0 0x0)
(br 57
(br 177
(k 6 24 0x19e4448b94f14e16544d552be4bca0867a0e4ec6a8c319636c36ca11a220e74857d3b2b68688e9c614a38c6da0a1b69587191132431c718b59564acdd)
(br 201
(k 6 20 0x3549b8e32b632c598ab1134946887198654c38d2b0ab3a448cdb03ea82474a1137434246718db4144746a95316617a3453b24a32c9b92f1863a471886a561aa50871a0a2766da5a23a19e869051c6344dd1111c64acc9)
(k 8 26 0x38c44d2313232c9789f26241c54c9499e246618830e345ca08d1091a52928839373a42fc748b32ac2da9693723e41d0d1251d29588b8cb1666d89192d21a1c48e8d11ae2cc9b913284254a78ab2a643465891a7636d050e322e294c588f2fa5849b8c315654c9491132438c4d90521a2ac9589598e504688cf37441c7183e97e2e4588cb1aa2226495f0e34dc55471a822765388fa2e284554ab0cf1234a52515337445cc31a22260f65b4618bf24a67889aaa41c988dd1722844f94d23a57c6aa1a29e434c595b2e65fc6592f19254c83a5624a45ce90e31ba4dc868cb41445c5092525a53c468ab21a414db6dc38c30497089a3a5f92f26e2ac53871a8224a8b88991a2e4226679961966a85c9863442ac919d21131462ccada5a494a38cb26e2e49894d20e57c8e8d523e8689b8e94ac508a793723e54c48ce325e3a46b9ba2562629d9612aa4a4619922b64dc6e8ab21a32d0510d071a769190536d87)))
(br 66
(br 109
(k 2 3 0x43450905)
(br 81
(k 6 23 0xfa33c2e4c311335c988aaa1a26468851162234a0891a0e2842e53711332c534a09374ac2224dd1f35441ce919238c30c9da0a1362e4dd)
(br 177
(k 5 17 0x15533c4750d13e2c46b91f25e45c2cd111aa22e618c90d7414414dd1373a44448b905226374e3)
(k 8 17 0x8986b93622648cab16656c958e920a2467185590532c30cc90d737444c2fc8695632c958b31173a4648dd20a2b64bc6e8cb38da509ba2626e226869562ccad8cb256374749050cb0d6254e30f4226888e9113474a984dcab38c38cc90bf45c32d0503d20e4a4829111c6918539231ae2ac598cb2563a4828608cb38c9760449441d1d1134dc888919c645c508ab12b43432c9da0a1c6294c90d7374430ad13744c474dd1d245c6892512b4344dcbf1111d24945c90d1ba9f8868948d52fc8b8e323a504504dd196cf86791d17e26e71a0e166444c909b90748d050cb0a144c958e91a2374264538cb25630c8b8dd38c4dd251110cb41c898e922e3444ad0d0d7375b709ba265f84951325e4ac7486e91738c44cb319617e4150710526e88a7e23e44c2ad2325e324838cb2563a432d051ba226414918dd38d8776c5b))))
(br 75
(br 54
(k 5 15 0x2ac5e8c91662c4919071423a438cad1373441f46197e10d30cb90d737563)
(br 96
(k 6 28 0x1662229ba2659429cbf2da564a68a52a62e49885ca3a2265095f0d14ec5652b25e45ca0889a0e354474c91d227a5242e85595a7186ba0a1c66d8dd)
(k 8 24 0x1c6246355551174749e9052523a45c8aa93743432474a5623a38cdd1a223a246899074942fc9b90721a41430ce31073242563da2e20a434ab0d737444c71889a2245c41ce915637430c9ba1a4142ac4fccb4ec44c958e335d93071a462da8892520e20e74889a1a1c6828499ba2d88e8cf1a25545552521a21a588d52be4dc958949d2504838dd1924142fce30c913e59946cf845cc336c38c6791122e17a5c8d10d130c41ce913b4346d8979231b68287185ca266eac608f444838ab1d24346e9050a515a374599c60b932c479072a64bcad92b1ba19e7486e8c34348285589f9969db2626e48c4dd1120e3a457d0d0e341438cdd16c26cdb08f986494aa8bd1aa57ca093720a41c6492b1ba1567485f9c619227cb30c336ca312523a38c6188d2be4bc9d95528241c649111374346d8918db41438cdd58c31)))
(br 39
(br 69
(k 7 15 0x1291aa434828289c6324555111721726d88688ea2641c749050a517a718c90a52da8885c9b6ed86582887138c9d8b925634474889a1a1726d8c90e321a32c8e8db44455117226434958d11d217e2ad251921c644d111721726d88b9131aa494688e913b434958c90a54442e4db76c18632c2c9c64ec748b921a1726d92b19216238c6d9234445561c3a4dd)
(br 27
(k 1 0 0x0)
(br 21
(k 8 28 0x5fb264dc8e88990d22e324aa956326af88e94236c2fc64d11142264979071d21426d8b348c41c6d8b32524dd051931c66e86d3aa6c41ae1828991d1262ccaf8d125e17e8b85f98622ea09530c141c33d2b11d32432d050bd15a304e30c1226508648ab1962cc74905117282718da2466db2619e6eb4a6044442d9291c65f49791d22e1d2af8a11250b63a42551148c56c9da0a1d238cdd12336c36a7e1563248b90d20a36c898718db2522ac6b96b1623a44ca461ae6eb6eed92d)
(br 110
(k 3 3 0x1ae19e558e3)
(br 201
(k 8 20 0x22648c6b8bf1423246a8559c641444c9b88998648c8395b2a64ac598e920a22e12a6194138c55172142234609b60ad444929171a23a457d0d0e341430c29d1317a2cc958559d23248286194138c55172142234db0f435c38cbf17244c9b86b0e32ac5090d0c34142fc598a1192414558444ad1aa41c989c61e8898a120a324cb0bf1c632c474c91865045c89b942234948ab1554344ed056044142852336c9689185f9862c44f8931a25044792f2a621a558b322e3a4828528ad156718b9091a76234db15443)
(k 8 20 0x17e91865942324598ab1d220e828919b6d88839111563a48690512336c4dcb906597e284828db0e91b6958839923688e9071564448690512336d5769424a48c898e90b936c2fc658ab1664ac7490512336db769430c65867a5648c558e920a1866db622a89d9231563a42fd0d0c34146db0223e4446588f15a4dc95907226504e308392921a3248286489515a71bb621a888db5d447ca995f2462646192d2822345c8a11db45c6888ea4a14a4a52b1293a44b444d552568688e93b41476c4ed2336c5b))))))
(br 30
(br 81
(k 6 23 0x4a8b128245c4490714e2b4528d116620c5092b096a1a2468b90725e4442b4ab1255dccf04b4bf494bd05f14a4f4678ab24a4dca994135464891a0a21a2acdd1293a41f44c9411ba35ce30d525a2acb08e321a414db)
(br 177
(k 5 12 0x11d44c919071d230c648aaa222224ed0d0a136c4ec6da0a15638cdd)
(br 201
(k 8 23 0x2b5115548e93d24a4ac948d11d217e57d0d0e341448c7191720e29c598d11d243422e888e921a38c418bd166898aa1aa5c8678991ae6e82a923172284db12b1b630c6b8b11c62e45e8e920e34432c558e31a241cbf1661c636c59a0a256648559ba5788895521a54c988d525e56c8b8538ab4eca092b11d2cc748559ba324828618bf0d62ac659c626e38c2b5111d241c6889b9422be868749ba1ba444c90e34158112311a6d86189199e2b45e8b91ae3a42ace31663442cc6186aa764ac718a11a241cbf0e31b62cd0512b3242acdd2bc2b04b51332c4453709b48c958ab1ba252748c920a22e44c41907196374e311716648c718c336c43)
(br 9
(k 7 22 0x4d8931422cc558cb1d2434435050ad2f4494b91ba29a2aa8891d1564a47490d0e341438cdd60414e618e926e4ac718a513e2cca09072462f4444c91234144742fd171923a494911155434435056045c86b9ba2d89692336c9f837)
(br 45
(k 8 22 0x1962f45c95f1aa45c918e91b64dc2cc831c61862f5051a223a38cbf0c3324444658899d22b47190524627c9585697a41c5c85c9b62264148696618664b0e4fc18629494a5a22e718d726e3a4928a112d47430d230d52e4a0871a0e2226487193b4142e4989b6cf8618aaa224946a9171a23a44dd0d0e34145c85c9b6c08898e937438c899231ba3a438d050ad44444c719172be3a488895a1a1c6828aa9111c65045c8d52be45c688e913743438d0560420e92856a2245c7493721a1c682aba1c63a4dd6dc284829b60e313744caf8e92224344350516b3745045551124a5acaf9171a23a486871a0a2e43a4dd6044c4829b6dbb861c632c2ac64a224946a9171a224a958e91374342acdb10727636c65a0a1c63a4dd67c38c9b856a2245c689252563a44dd0d1b624636c65a0a1323a4dd61ddb)
(k 7 20 0x3548e9172be2ac749110a136c45d0d0db276828618899962ac598e90ad38c3a4a51173442fd2b17a1425c8509b617e2e4830c33245513720e324888ab1d24344350510536c444468ab1c63a486886a0a15a5e8b90a136c2fc5c91113e2b44c906292648aaabb4a2764442fccb1922cc5592b1d24142948891720e4c4e30b31864c4db67c5542b4e324a20c95929282344508ab1d225686871a0a1c66db021ae44cdd))))))
(br 96
(k 7 23 0x58ccf14219e5f8b317a35458cc31923a47180207c1562fccf1662466185fa562f46a8cb0a34ec44c86942002648559d2099004e36dce79811130ad4446586797e2ac5c8839422aaa0891a6245c6882852320e32d2511724a958e91374345b0928ad48c5c8d52b629c8b8578b915a56c3d8a71621266597e2ac5992b00138c688009423a44dd0d64c58c2fd131961965588d1421c69b8aaa223a44dd0d27e369050ab36c28cdd)
(br 192
(k 1 0 0x0)
(br 6
(k 8 21 0x246264af917282234688a11d24346d8718db4142acdd11320e554688a1192234749110a136c8686d90d20e828719bad885f8b32264dca98919422ac7490510536c444c90bf20a718679ba2a615a7193b1563447490d0ab37438d2b10536c2fca08c920a65ac61130c348c5592b1d2172504db0bf20a71ac61ae6eb6e1c644c869230e341435cdd11d20e4348285693138c33cdd6dc48c44d0d4442cc5f8c31d24146592b08ba621f46e9c6b185c9b62d862091a3a38c659412aa25274874a6e0b645d0d0e33241622da2223416d0513136c33c719ba18aea4b4458558c322623c568d11d22264eccb1ae324958e30ab37437)
(br 27
(k 7 22 0x23a45ca08a520e3244350507d374888db1232223546890521a32c979372563a44c4db1c637444cad83690748ccd8cb276354568b6a2243474874a5634435c6192b494234db22c00aae24630c658a11923a48286b9c62466d88e90d2ac2acdd002e7822648c8392b1d24348286b85938c35cdd22c1b4db55ddb2ba1371172fc82858a1a2e42fd2b1a22822fca11071864a4c910536c6d0e337563)
(br 54
(k 7 19 0x33d2324a354508e911d414468749054a444c9da1a22638c44d0d25e558c990532443456a2214e35cdd12336da50bf20a48c44d251a23a45551121a1c6958a08bf284414db0bf14a64891907192234749110a136c8686d8e329e35d056c444c718ab18632c8888d1423a44dd0d13b414414db69435cdd58c9693f)
(br 201
(k 8 27 0x58c494b11722fc6393725e2466a8d105fa464ed8b10d24c374ab15a23c8389b99656ca9886a562cc5546490525a5046e9c62467483e889a1a888469b60088b891a5a4bcaa91118634448ca111d2526589292d2ac47c919aa32448d0512320a6e8b31293a444c828969ba718968ab36caf18b11349430d0d136324838ab11f374a995b1961ba958b30c915a374e31293a41f44750d4442acdb12b22e494838c91d244457d0d1b61c636d050e337441c718c91a24a47491121a36c38c6d94f41417c6b9bab1844492a462ac958e91b632436d050bd15a718719ba57b4a4b431)
(br 69
(k 7 25 0x22248c6d8b9156354568dd31e2cc748919c63249b92b12349448c898e3192374959251d22da8885c9b6db8d105f90520e33c9d8d121a4ac45cc90d737423a898dd2b63445995526e23c44d2921a4bc6490520e4ac568d50c938d7511715e74886a22db8db8b936c01)
(br 219
(k 7 19 0x8e8dd1a2554418bf0bf1ba8993710721a53ca091741423cab1132aa928918c32cc3752b0dd3a444c918d522e2b4e30a52da44d110ab20a6d871864a222ac8b8d11d22842acdb21a1c636c8b8cb41433cdd15522e444508ab19243432d05061a466d830da50d54448b8d12563a48689ba0a156414db0d115544c8890d1d2414414db004af0c917e7185592b1c66e946246494958e31563a430cdb21a1c636d050d72566eac61892d)
(br 81
(k 7 22 0xfa4ac6f24620e928a71323a42b50d10d35433cd71554448b8b913136c38c5387d2fc2ac5f8d713e324c31a220e35c899111a23a456d0d11f32c9583e8ad1ba4c4e310536c3112320a3a46d95f1421663a46d92322e968889562469b8c90e94ac07ce31551b638d411131b692844cbf1ae15a8890719641486891a563a4504e31051426d86191120a41c508cb21a4ac748a09c61426db4a1889194f374234d155c9f975)
(k 8 16 0x3549493b1c64dc749110bf43453cdb10d22e1ae918db4141c64c9ba28247441cbf2aa4dc4dd0d1924446d89e8e31b6828719ba248aa9071c6324749110c34346d89d8db4142ac719bad284752322e504649051ba1ba204e313721a414414e3125504264dd1d221a474919050ad0fa7184c9ba3a5a50c448c56a2223a4ac918e91310e27187193728241441507107325cf0e937457c8695520e324828989c61c66e84dd0d20e4142b4e31ba3a5cf0c44346e92f20e4147484085138db109192f196aaa221d22fc8b9411924146e89b9c620e44c828dd1d21ba414a09c6188918ad4456376c4c4508b923e434968a536c5b))))))))))))))))
(br 77
(br 115
(k 1 0 0x0)
(br 110
(k 6 33 0x132008a55933474a131c4a86f256574388b126e554b2a264c42c4a314a27c458bd05acab17a2c49886b10a3051348c44ce310d23ca090511d35c5385197e2e4688e9)
(k 8 28 0xd748c658e347c23e889234dc8e9611725249e9310558aa98628c539c61861e92d0e32bc638448c12fc5989699e14a468679374341f44584dc5f92a6189693209732cad28e17e9183298e1568e88f9c62f51144c296868c70b31625f89b91135c3051f246524718bd2aa998ac9373445349da5618274822cbf32a4fc9e85ca3a3a44c8c715a3446b8cb26657c4f92b3124dc6792d49431c469372c24ac538b321a2465f8cb12e2e5070c5a3a2fc32d0d2563a4b08b92aa47c9b9420c32fc4ad29292494568b1246644968a12623a4719aa2ba186b694d17a564a78ab25a4a48e8a11a24947492b50413330c9d94d2aa53ccb11225c5991130a5e4ad8bd3026549694914a4fc32d07061a6e9182651d302564528ab27650494955162719614142762bc354b91564f4b193148c86859a0a494db)))
(br 70
(k 8 35 0x11f22657c415231112fcca8aeada2f46784fca792f444ab028e64a2618e678ab05b4d717e899864bd1d5244b52914b28227ca392f2b2294b691123e23c18e51a464dd0726645c304678d50d74dc5391f29e12d1112bcaf8cf2648e89ba0a23e44860a661326a94f1112fcc313e16d23a619621aa44ca120e86821a679962c432d0712a1826b889a464bc539551aa4dd310d53425652b099020c99252558b112a25c2f88711e1126b9814345e52317a27c2a8a52621bc3e85648ea26554af8bd246518c90a32fc35d1f25e5045390537431c4b88b29a304a58af22e1c4508b12224bc528bd246568e712d0429965589514e4dc26e5798254c4b4c31ce4142b5230c32f4839b60b144c4f8678cb45cb292f282294839233446a4a695525a374e9)
(k 8 35 0x838cb474ae94d15e648751021f49e895a2e2644a841cc913e2c4958d726244cc10e32f448cad09889f26635d2318641cbf19e26219e38d0717a4ac20e5f871a4633c9591725a614ae9651628989515aa9813f48cc344c418c113e41cb914b584948d10650618951825fa524ccb08c72be34483a4a13144d3705fa5a88829c56cc344c608d116627caf93325660419e56a461929788888a4c49e8b917aaa84b5293a40b3324ca94f28e4ec988d752caf92f25647c0cb52c918cf29e6492f41cb69892aa4b45696118e4dcb89420c326e4ba1a2aa6d8918538b147426e658c712a44496a1a36c48d1713d17a2c49b93b1ae614b094938d050bf08f1461165fa3a5549693b0a34ac38d2914235c6783aa1a3a4639051a26e8e7))))
(br 175
(br 115
(k 1 0 0x0)
(br 63
(br 109
(k 6 14 0x2ac4b4b924624a988e313b3044b8b314f1c66188dac624626c9090d0e330d5922e16b14a8d88d9c6172485071664fc888af22e828719532762bc4d93d2b64449892523e4bd45)
(br 113
(k 7 25 0x4bc14e6494541c9f8991114dc6a88e89b1325246a9824a42cd1f10635c41d2317a5ac1f4bf15e20e32caa8d52522549f91b17e2f46b93b2c28283253117e5588f91b50431c514c117a2b45fa2e2c2564409311824ec8f88ba466182f52349426cdd)
(br 107
(k 5 14 0x7d474828c321a1864355b24247c3d94122254c458cb)
(br 110
(k 3 3 0x9b12333c53ce9)
(k 8 40 0x5c8a996625c968a120e868b113255c3d89f28e445050214a790e6589b13e16632c4b97330d1d15a0c5971604d09693061dc4b96128e13765d212ee23a59836aaa4b4c31822b4839110c656cbf15e29423663c599672c256cbf09d986988af14a54c4c8ad2ae574cf17a0988c946c419862344c85f942584588870cb33c4b92d0cf44446c9f18e2b4579aa10e9f830c8e861a366588da9e4c49b882962444c18bd15a29432caf19733cb2a5e14a58488a8209714a2f456a7641d1f0c091f4eca797f3225049b8bf4a441caa93b172414ad91b1865ad2305acbf10631c648b31961ec2686494e18caa92d46c5684da225749f853a52264579564f42ce18f65ca39ad0ee66cc19b718e58c5c8632d668cad97e25c17e869662f4ae93f0cf48d1d2aa47ca08af2529281972fd4f28e5cd1b0c354c5e87b10e4f4cd8a515e31cb5a2e14745ca092f16632c5091f20e4dc2cd1134422e968ab26e48ce9)))))
(br 77
(br 110
(k 5 17 0x5c9054dcae8932c229ca593b25a4c4a78e91c65046890d)
(br 109
(k 6 17 0x2461964b8a114a5ac48c88a3e4cc48d2128a30c86832caeab25847194b29229ca790728a4fc5753b25a445051210674dcab)
(br 130
(k 7 20 0x41c604e31862c441cc117952c948bf2822e446ccb0b917e32c9f96b1869082fd1b13eb091105f8cb12e618b316227c6387b0c333c8391115e35cab92927e868838e32e64a49092315e30d3b05f9862cc658a78c1a3a6785f93e1663d86595e2b69d9571c6236888a52b248d33)
(k 8 37 0x1566b9070559828d82e25f87d1324fcae96729e2bc569211ae2cc2fcab444a493d20e294a592d18920e658971422349281ae9187b296508ae97e4b4a7834a7a2344b93311b0bf2844695d13253c284b3434494a592d2465593f0d72951d1255040bf4cd0d28a584a793d2965048da52678e90bf2362b48387d10e264638cb25a4dd1f0ab11f30441d2338c5c81828e8951421424595b2fc319652aa2229694529a2945c929086a624f4ac94529e2744c8a124a1421429996b2522048f92d474a68b91122949f9965044b9231c63a4d502c52527e5acbf2da504aa89299e53c4696127a2b4528af10735c748d52524cc718ab2f44dc9985ac589694745c97d27e344bf25a554c3))))
(k 8 33 0x2bc17e296554af15b4ec4cd31434529925049b853a0e46c23a838bf33c444869072b429486a0a6589994d19e5543e93f14a25c2fd05117304c08b12824b41968f9331625054b05187b25a2c43297713256c64a1a3045287d2824bc94a360b11961c49688e8ca8693f1aa56c3e8c112a53c9795514a9898608d9292fca591f27e25c4c8c114a5acc312953c3e88b2aa21c9d92f2b65245094120e4449b9a2082a764cd0d35c2224dcd70ee27c4487d15e254474c91aa2f4508cf29220e82883a4252c41d1b22e918274a32365549492f132304508618509aa1944499648c888ad17a294ab13308da3a5190d37425a5045894f41ce90a50aa982508c315a54c4989f0f625c9f86191225a9885290625429e8288915a2aca72460de25c61a6e15e6789197a41cdb))))
(br 115
(k 1 0 0x0)
(br 70
(br 109
(k 5 16 0x2668b8a795e4c4aa90d22222cab17a47c9690711126c61921)
(br 149
(k 5 23 0x96a2e52d31302484cb29a8685646ea625f86e9822c4688ad0dd35c214609362945e91f23641ca0965)
(br 116
(k 5 14 0x1ba4b44b5310c741c8f8cb14a534b895528235456c8389f98631caa92f29a47c8d8d525a9b947)
(br 136
(br 94
(k 2 3 0x1ae89907)
(br 131
(k 3 3 0x19621a4b53b)
(br 86
(k 4 11 0x7b2968992f1a2304a68991ae1ae5589f)
(k 8 26 0x4ecbf182324b39652968992f1694dc2f247d831712fc52d77236534aa92d2ba0aaa2621cb1971236564a393314a6a8c12de52c354c93469d86193e0932fc5589f186638898cb45c97a6223ea781622264b98618252a6216255861a9e32c459410fa264d70d712d2ce2ce9d9a30a326eb888da9e5745353330c4b4872422968b830d3131c4785289727c4dd2f182504d102fc4b96b2ee56d130e26486598215e4c9370224bf324b59590cb534b189db0a56cd48992e62d2a78c130c5cd2f09d9aa4d84b88929a304ab1692960b26584d2ba1ec4c8711364e84b8bc8850ea4dd310592aca696213a4f82969894d09a474d889d0a228c149852d2224304d52fc2ac870fa27c4ca36061113304bf0a21b44c92f13e1ec4394d18646cc70c711b2622768991f29a2fcc318222c999ae1ae13725a9895d29e20cb19212aa56c25d2f30c4dc4ba9a1629986198e2244f8c13450d))))
(k 8 34 0x989ba35d131364850d05094b45ccb12f4dc4dd1b17a5948385ac648306989571169b94b2ee5ac6386194f51ccb17d4ec484990989862643296b2ac33ca3a3645d130a12c433c44c9d94d27e1dc4e9712f24844c9812b25ac324c312e6583295619e478c711b35c2626183295b3249d94627c33c46cbf2c430c5191327623c4f91b1565a4a7032cc92843089f1325c45587118653c58a2e868a591341c304bd02bc6096b0a6508d731e614498710fa2f44593344c5293714f23658844ccf45c6486497e47c539492626ea3a23e41d551175041968b9aa05f94626418e988d132cb288691e53c8fa2e2ac45d6b10d46c9b858a5e192a489b12f35c33d5511751c5655b11d22ea588994a0e2838ad17a5052d)))))
(br 110
(k 6 25 0x1590ac93713a4c43888511e678bf44c15e1bc4188b10a53c991463044f8b117a4dca4844cc12fc9f8a71ae2e51d14b38c564d115a29e74941)
(br 95
(k 8 26 0x4fc55888986898b913e1474cc5c94f14e5f48d84e986254b58610652c50d2b634425d1f13149430c4c5110b11821d50d0b39561d4658b916221a888608da25c44c7b23e22c4f8cf1866aa9612a47c3e863262aa8588cf0cf5549f91f2762852104a98651c9f822d134ecac86d1111d4254cb2c25246893d0fa4948f8a14b42ba52c8697112a5549993b33cb28b914e8384ec2c51b0ea304ad9332e26145791d444444d70b141c9094927a2e4988d553427a89911113494bd09524aa092b)
(k 8 38 0x4c486856a5a5545086f14e38d131aa20c4f94d17212d1321aa8e8a5a1a19e50a2631c4744e94a4f47196311663cad88329a658d124215633c19e8e8a311e264b78af2b219e23c51966132b28d50b34b42646f0cf31c2cc8744c2acb117a156538a68b5956718588971c6568b90c3162688718cf20c2ce5ac718b344c5c8d12842cc9f4dc4b453c8698f2b627c6894d4dd3f10d09f4446a9311370a114a52c60961292484ab28a4c4a68bd1aa1bcaa88b33c538ad1c62e4418d146c4cc4cc330924b4a588b1c6344a493d27e284d71311c6264a48c12c22b4c78c710627c2ad0d1ae222998b917a48468a7619625ce90a12360b3262194c196b18627c538d71622e51d10d18229c568b13545ea964b4aa9611a2485250a58d725c598e334e2649991b2ee27c9da3e196838db0db1d2344909332364dc4fca150420d2b))))))))))))),
(br 168
(br 109
(k 5 21 0x11924a41c608d518a5349189190f5644f8970e22342944da765249a90d16b44438c88a0a136678b3)
(br 113
(k 6 24 0x4bd5d29e9896527a2646096118632c6a94329a23a88888a6e2f49a88e9112ac2b49513d23a828b0a524ac2dcdd)
(br 97
(br 115
(k 1 0 0x0)
(br 116
(k 5 16 0x4dca7855a4a17497888a6611345d351aa24aac88c9295042ac8c9064c44647d10b1b49e93b)
(br 106
(k 5 20 0x15511f3044a89b10d4c4859370bf5042888d19221a888990c94149792317a27c52935)
(br 136
(k 7 26 0x8684dc8f9824cd1913f48c6789f21e1612a6999430fa4a49b9352aa5f8b708e8ab2ccb129a156be9411334145348d0bf23a648829131564c8898c921e1c4558cf10d5b45f89f136264a692a11d435592c629a9d92f047ca3b265991727e534b18a6a762aa9a92f15343c44cc91195dc1668992523e918aca6e628a5)
(br 146
(k 7 28 0x43c17a94a2632c44cc112a264418d11ae1744750d0b333c653122864a45e89b5042f56108796e1c4c70711bc194598329ae434ab0ab1025042dea0a2e62ca496131443c6ba5e25e9b85994112947486a161ae2fc2f48b97223a9e88eb16156418c51a22543442f5991742f5610d24dd191292464fc9991f0879171451d25e1ae8593753412644c6582c51d5646522e2fc5b8711a24dc9494d18f3153510d1131721443e92f23247c6296d2f555)
(k 8 28 0x58a86a788584350553cb09a22f453d3d0d15b4a989e92f4ec3454d2b20e621e859ae28642ca48b117a5649e93b29a5c8cf082a664eca093d2928e88695632423a8697e05fa2e5b91931442c9e94348c5349791f18a3245f8cf4dc9a8a1a6228689843c9fad647c4a4c91054f424d531722ac475132ee5bc5f95930a56ca184752945c23294a8e21a5843151d4ec22e5589b28e5f4498b32b24a4448d116e2fc648a52862e54d16b21ea085c91d2a65bca693f28643cac8d72929789790d27a9b93504bd0f4753111333ccb))))))
(br 115
(k 1 0 0x0)
(br 101
(k 8 27 0x182829194a4a7886a0e564958b30c72a610728464a7a2044788d2660c74142fcc14644148912f2ac43d290539aa2cc9993f434a680c65b94d07a144999aa31c559194c42dd2b07d3151d050a561ccb793f10223cb59552c250c9b9291a221e9799e14e50c388cf1470de5649d90710214c399332564c4a135c23a5ba4a2b441535023d192a647c2450d0b71066287d153354928cf4745694345c17720e25ca6a3a5b8a6a4a24a949311254bc5685510726c629372aa4645997219220e4a44d8c535e62c9f9311354951d15a29c638b926e4351302448d2ac509251aa5045993d2762e4e9)
(br 133
(k 8 32 0x8ba3a524a197d17a48c569590de2c4a688ea0e5c89926a2528688d0b144c0de2b4aa9611326149fa9e48c9a95929a44cab26e27c0ab31c8796126e5345e9414945699e23a6488e8ab29a4bc9a94a21a9d90505e94d494509232fa584a99131254743045ea320bd494b912523a64cc295b29a254b088914a33c8988d20a5582c437a4a14c4b8c130a1f4499132765245c9432ca584839232a65c4be94d11a56892a1a6b8d510d0c72ac3794111a4ec33d071aa2f5110cf1724ece905b94f29251c9f88910e1dcae9870a61f44889515656c6b8a12764dcb0a1a44cdd)
(br 130
(k 4 12 0x12f1ae4ccb795514a56c4a95915637523)
(br 116
(k 6 26 0x29c9991733a2ca6887d1313042357d0e2948990a74446288897a5b4252898932de5f4628bd4d43155928228429c5592f13e5048c9371669293d1aa2b24a4b909198e27c9892f2825b49ea76222838dd)
(br 106
(k 1 1 0xb7)
(br 157
(k 4 11 0xb113f2ac9189f19e888d72c2534978b7)
(br 137
(k 8 33 0x2fe33cb5a3a19e949890cf4d44d49911d2844d4ad0a162c194b910e3452514e23a4643e93112a5c44c9351a229c599551065fc9497d142374478ad0d26386794310e14e3889918a285170538b9116624aa8dd2f44789926e5f4609712b26b8a511a32433ca1ac2594a98a7925266344628ad2be29c459611724dcb891941c2ac5994312515a554912fa3244647d0c92543250711921c4685e9362642cc24639897182264ab0de628ad9072522cc8b94e4dc52a220652c50d)
(k 7 32 0x10d13257cc497713e54c508ad1a22c46b93525e5ac9e9072822945e91f19248c8c91111915309ea0e4c44597f29a0fa978872e656ca791f3249283897a2b25583ea1a21abe887ade4a458966142538a51ba0629591066ea9a51c4593f12f294a095d1621bc3e88f23e48c23d072324952b0b3256434609071626b84185f30e494a79331ba1bc6092922267a3a50c12b3746b8c1474b911d048cb711e5ac9788927e21cb92222c4bb8c749517))))))))))))
(br 192
(br 133
(br 115
(k 1 0 0x0)
(br 107
(k 8 34 0x8e94f1a22e4a19072465042aca117a162574a490704d0fa274a13521c448858972172628b193527650c5896d2ba1c4329b90812da5757d2f4614ada6e0b333c9d88732a5243a8990ba43c5c9a223a2925e9822ba5b57912f26e868978bd28e4ecaa93726a574868d15352510f25e53ca1923282b8843d4d5846e8a50838ab186928c109f51c4186f2365dca9989246234a18a511d57497846cc34d448840aaa17a628d1142584868b916d26a5548696159441d71055a4a47a3226a2cea095b2c25246795921e5349d89923a0bd4bd0712f48d051351ba4649b90d44c1562ba4d55929a1a45654330a51cb093b0ab4dc4d88b494495190fa294ad)
(br 110
(k 1 1 0x143)
(br 97
(k 8 31 0x10d49411d29e889492362050d4dc388598be1592acb927645c9a8588ab4a4495430d60b313c4ba2618a3c8948ae9667484b8be8c527ca78a50be2dc83029ea191d18a4b8732cc8d88e9292dc638448972e44f8e914a22e55a32051232598e928631c9485f52929a5c8a55043a45285597237886913234678464b92229185652317d44cb092f08d31c74937276434d111d232354b29612aa48c9a8c2a9e4fc9793b2b24a50f119141314c914f0b74bc8e94d1aa26505)
(k 8 29 0x23216208f2cc5c8acb0a5ec398a7b06534b74942cd3527e18a4c90522e48ca18ad25214f286949371aa8688394a2b2688af883a9e9d88e9d21191563244592531d130b70b941c4193b11924c8e8c91d225c6f01f4ac9072cc3b85cd1920e478ad1192f48b92515b5b4c99b30b758c6a94329a43c919371564ecb914f3a49a9114bc20c838b321a4a4a18ab15a3a49f11d11d13641ca196313e1bd2529e244a68c116e2f44588d12e4ec8793710f14241cad1d22946492f22e414cf)))))
(br 98
(br 115
(k 1 0 0x0)
(br 109
(k 1 1 0xb9)
(br 92
(k 5 18 0x50c8d9530e620c6389b1ae4ed412b241c599492c24c4868e9)
(br 142
(k 8 24 0x991ba464989352564bc3e855a822cc4441ccdd2dc1f44d91625c17e2dc9b27441c39aba1565089591b32417a8391321c10e5589723e245170c915907645cb722626ccb0bf1923748f90d2ba18c4184696e4f8073374879592ad1b2323048392f13e32c419ae1ae2224dc8713e3246e9c621a4944bd110ae1cc7191b13e2dc46c868a711f44471a1e24a40887a823a424a65a3245c435590889652e2b7889ab227e7193d16f3a4a4887a822828c8aca5e12f1dc53a2e5584c51314d46cb18792fa1f4ae8811134944fd5921e47c9e892a322b2a48aca2e24aa08b72fcc3)
(k 8 29 0x54c6e8c30fa324538b31d22fc5851713141c18692a32119236619492ca5749a88f1965643e91f2a64c4608a118e2cc958c920e26d4114124417e989072fa464a08a692226e54c2883da621374d4a09530ae4f88796e5644951713b32454c8fa3616e7184f8bf2ac2fcbd1d21434d51912513a46c328c912e464a08fa6196517d26a24a56cbc9432da4dca997a45c4c84d10626a6485f91a1744947d15a2aa718c7147464635710b35644656544d110b896545c2864ba8231c9b8c11665246e92b20e26cb09314f40bf08da629b98621ca793f197226ac90714d45c2cd1f17d58463a221e4ae8cb21e284b292b27a5246e9194341254dc5b8cb21e5248d88b91b21a8c98641c638e91424ac71a5e1c64c4d7)))))
(br 140
(br 109
(k 1 1 0x125)
(br 97
(k 8 26 0x8289305c8930a22ac2452928e5988913d252609351374c46588299256c1449495328e6749e8bd2c65fa3611a9f9250ae8832ee2baa7a22a183e9d223e1f4d70bf10d24cc399528247c52849a0a494ad8bd2221f51d12f25256c5f83ea62494a193d48c2c246d296145dc172a1b16234539750a720cd095b18e252b08b0ac6172dc9850fa25e7486093f2ce2fc92a3a1d25e89a9a22228688e8e921a4d45cada48d1709d2623043e93707e48c8e894a225fca988d05911257c8b8a712a1ecce8570ea244408cb2fc0b362d112c24dc6097a29e32c6f14324a878929ae1666385b51130a5246b92517a56c9ea363a41d44687d344304495232e513)
(k 8 31 0x6744d4a52621944898320e16e538528ab2ccb199623e45c325075044ac9b2de1925f8638cea2e749250fa27d1d2362b4688b905c5052ca59c94a3620a9585590243c839170a093d2524dc419725b44d8ad32c5f88d1924d54f28617e5049889510e4a48d92515a3445ca4616e48c86859aba16e8e9051d2888979372a618e74859a562b4a197a0bf2ccb293725221c4a961196284a7865a2e192a193111a46c29cae8ab1064dcba96523a4c44a96d44429c659821423044b95f1967488892927a4d44d887196568d117289846c5091d0a72ac569663044d85593e57c4191312b49444d2311b3445f90f21a50cd7)))
(br 91
(br 113
(k 4 7 0xab20e2ba2ac50a624a4958dd)
(br 101
(k 7 27 0x474bf21a8b8a091725e2e4ac925284504a52361429883296622e558929a24ac18741ca992b25e5c498a3a204b08930e625c94841d1d1aa8795511a1425f8711a250ccf1174d413f4a51753c46c5251f23a51c958811072bebc8a4ab21c4aa8a4a1a292b0859a522b2679354141f49891b25630c41c988b323e1a54115645c94979286584aa94f26a648ad)
(k 8 31 0x5052320a41ca396121e9e93132a56403ea0e59a3a415972f2554ae92f1315ec6889ea1a20aa793f1490b30652ad1d2ba236949612f253cab86ea1a166bd85c8b30c654c648cf27a4c50f1ce20a91a5620e354344948dd086584288d510648d0547c504b692f25262cbf8ad172594b095b2f23445395d20a434ac894a9e4fd5f0d14d423633cb6a0e4c4c19732c253c8f92921a4ac9a8e74944354308390d091ace10c318c920a5cd1d2521566e9352a68da7613d374a0a2e020cb30e22b5230de2442fca74c44a52513125c6490515621cac94f0ab29a5043e87126a4948391d4ed1105f50d45ca495b23a48c2586b088a3e4d88e94e23e9888e91f2342e2a193b0d21643893d0fa2344d922264528c126a4bc1368891d2b64d49792928248d1b0b39590d654d2312347c564bf111434a49a22b2474d512f23a29aa09292b2828e7111324c3)))
(br 77
(br 189
(k 7 23 0x33c8296126230c4a855a7a196948d10718cb2ad250cf44c47cd5061a0a5388995a20a5c838cab2f46e8888838bd44cbf0c321e41c478ad0b32ac95a1a1662265e91115a2ac4792b19e4146e82e4c32268690723e23e6a8558c338c971ce246172928bd1966d86891d1074147183d95a2f4494ab25223c48cdd1112fc1ed1f105434434cb08697e6a8ac9b639cc7)
(k 8 28 0x898cb29230c584ae93f091ababe8328c3524a68898f24c4a0a4a2e44c4d10ad2626b81ed2314a8f8889aa234504a49712b235ca788d15a47c408b92c234452942246494889c65941114744e8928b327e22c6388f2fd1311127c504689ae102658a516f2222928e88d2825e844c5e94d13e29d254a45688e847a265944f94f11a2b4b5941284186559c61112825e87617e6aa6a1aa2521aa988d1166284929592fd0d11337417a5745393126e8e8d74ac27e4a55f20e48cc48cf17a2acaa93d26e246958dd1c6828e70b91ce4ac9b9b626a43c18282a7647c619372e22fc899310b318635c524bd11a2626e861996294504d514941446ca492513e50a3a1aa20a49a1a5840c344c554d513b2f4308911825f89914a17e688ad21e4151110536c73ada06325246d2510615c17e8987533c8f88d10229c5c85989497e5e90d11117a6a891a0e2946b8a119638c958dd1b639d43))
(br 70
(k 7 34 0x1a20a70bf2ea5885fa6a1dc8e86b0b2244c314a43c294c71562646088f444524d714332c6492b1422b44c48999e21a6a8e717a0a49862ac94a6e4ac8e90d4141868e94325648c8b9d21d2474a09ba22631ce308b89898627c5e91f1965f8d7132294878d515a33c6488694248c434d11ce15a7188988ea366e861a0a196a088e9d2af8db)
(br 109
(k 2 2 0x5c93b)
(br 130
(k 1 1 0xa1)
(br 131
(k 2 2 0x44d11)
(br 110
(k 1 1 0xe9)
(br 101
(k 6 27 0x25623a33c6aa9235ca79792ba1429889894e294aa89d29a1428b8d115a9a87108b8a4a7a53ca69792aa9a992089a629a8d55b4b084d4cf192948a1a8247c7490d)
(k 8 31 0x1d244461877059a264bc8b89911e11c6a8a715a24a4f4e925ca092b2360b1444958a729a4f46a9171253a50f0d52228688b94104c45b20c458cf13e62c5ea221ec47d0f27a0b1262889494340f68bac6154478c115a13a6a8912364acbf0e92842fcaa92f142a7889992172528e31ce22e39c8888729e4ec508ad14323624c478910aa1c45093d29e988c917a354a492923a1ce3545e8872764a48ea461112cc1869e8d10f25b44791149430ca710f2f448cad2aa45c2aa888a491216223c3d96d18e2f42047149430c589a2098a4a618d11a4274919295f4494688aa19e568559822be62c609752e2174689592924a491832a3a4897e24a508ac94932408a8e9aa39d1305594915a899c602cd2515a488e344c5e8e74ac52a6a08791d4940aa8e9865742e89d17a534719594d4d7))))))))))))
(br 186
(br 133
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 3 5 0x619192cc6791d)
(br 107
(k 7 32 0x47447448cb59075045995d09a928acaaa5341977055935252535105304388c511a5c4688584a49852ad0d0c1292182929611a29b8928a0a465849312550c48d1305c8b349448995141704998b1a865dc9d8eca6a674d49792da24ab08891a2594ae8a4a5e2b46142ad1d1120565c94320a574bd953292ac88294a1c46294d2aa234b8a1e12f414aa9432262744d5771566149988ea4a28291861ae2156478c515a41d19)
(k 8 29 0x13653c889772aa524ae93525e8c89488e9828695b2464ec2468e93b31c20d4311d2f4434d50b93143553713b27c4fd130ad23a2225599e2264648d13b2262c4d105ba4a50ca69352224748288d19e8784750d2b241c5291117a4fc2e52318a4d441d3b26e44c970b1172344a087d0de1cc4f9632767488e91b25e2f45293510525e23a5b4aa89d2c28c9722262e45e9551029288692a2e25849f91d1714a44a9432c40974647d2ae5fc8d87318e21a5594d17f66c4bc9316e8885ca462fa4f89295529221a8c94d2c26285994f25e5649194d5042accf11b24a378599192221bc9a92513a44c589a221a53c89832a0a2c48e91a172554628d128213f4748995f0be33ca7966464469d20b323a9294f1193149d90543cc3)))))
(br 109
(k 4 14 0x928e72ba43c8c95529a4f48691722252438935)
(br 98
(k 8 32 0x4c4928d12c245c655411d259464892a0e16330c2fc4392538229cb59912ca54c8b8d1142305131ae8c8838e924448c7d061a823a4990e95b4a68a6a1a2c25c4408e92f4068a624ccaca1a54cbb91723e53c8793f0fa4bcb096511f50446d3513b13b4c5250b30652fd231d21354c51930c43417e9893f2aa4ed4d1321f4b293513b4946092f0de21c4b892a462364351912341c5596e1864944952326a2cc749072f42ccc716d32448c929c60c92fc65c2f90d05f5bc5e886ab22b2a78acafa2aa8f98617e4796318e17a7196544d1109197a5c8e7)
(br 91
(br 113
(k 4 8 0xa78638998e28894914a2b4828dd)
(br 101
(k 7 23 0x45d1917221a2324f5172da534649a10fa1929895914f3548d88b9194ac5641f4c941c41c988509aa45d410aca0e5048c9728e84dac22b44fc6188ba829286182fd0d564d104c525284b0949132234648511021c4aa8ad1a250ccf13308ca0e978ab1194744652922e2328688cab64d4ac82e55929e50cce96326a554949192f2584a4a5633d05)
(br 97
(k 7 25 0x29e1434144b91b30a5bca693d2924c4879725644bd3b1053542e52526a2c69191111a39c649171332e245ca688da3225c9f94324a27e4c4468912864f4b696b106348989592a64f48e971236919491ce23250cbf99222ead88f9aa21a5c97e2864342e51f1194a49985394930a9d94d08756445c86a4a4f42fe46a6239cd1)
(k 8 31 0x4c40c94ad31474378cf17a4a46a94910d414b8891a825ac4348290f3425c44394129eab96126a20a8c92516145c888a09892be56cac98324659ca994713143c2851732e4bcbc95528658468891883494a486aa1a47c4746ea0a4a43451126a09b4c51946c123474c92524343a91f0d22749a860a4a2c44584e9072c231c868611222ac9b10e4ac4650513224a5e8ad14a14a6894304cd1921a5bca69612c6564a4a5e25c9f88c90d1a243c349292a695895a3e232a193d11d48c929312e4574475250be56c559612924a49a9050d1444cf1ce5984141a4bf1112ac4357122e4d46ea3617ea992f1824cd3b))))
(br 140
(br 86
(k 2 2 0x94913)
(br 92
(k 5 19 0x34464c4e92630ca19772de46c30c7d0a556c9fa0a4c432d0f13144c25cbf24a25e83923)
(k 8 28 0x50a264cc44d6d0cb50cb1889a9e4ac8392f0c1064889294988bf2524dc2948995f17e4fc879312accb22217e3e897a0e8e82ac889924e92514129c32c5596b0fa234d711112f4151b064a0e44d23052a461bc4591b24a29c8b88d27c294304528a14743a96d12964444d310be684294b31311a43e89f222504319d21312949e9a21564d850a1a0a508794e4351d1854c4cb0a53444486312926c35c9f0fa22e928a7899a62888ad93122661486a3648c45c89853a9e748274cb26646c3d88928648cbf081254304319922524749898327e4949a99510e1d4af8e919622423e4e92e4bca18448cb4144c52316118e286329820ba4a827c7d23a31cc90c713a5296618521a5b44493d292134bf0ee254928611026541312fd1111a8e85f9961665388892211a528889820c659c91a2e414978469d217e6b89b2acc3)))
(br 77
(br 115
(k 1 0 0x0)
(br 189
(k 7 20 0x5f8d526e4ac4f94f19e222688b9111474828e315620a6b8444898a729e6aa1a10e4dc82a3e222a08959ba18217e888b914f2228292317a2626b8dd1051ba718ad0e320a43507141131444cf0644144694114247c478dd0ab35c718474c332c38cd511333c4948290d41c33cad10d2fc2ac4c8e344491)
(k 8 29 0x46c20ab6821ea088d6151b2e24cd1d11f4a447c99a1a20a9b89f86599e26647cd50d511d30c8f8d1142cb85c94a989490989a22acaf97127e4a46092517a12e5990519e41d1105f8d147c5c8d72b25246a8a120ac4849498a3a4352b13113141d2310738c1aa8689d23a264be8ad2522042628691a2946880ea928b92d62051d2844752317a04a9aa9892311d284434cb2fa2f471898a522e4688c88e3332435251594dd5d0bf17d4a452937584b28af8a111e2cc5e8cf20e46c60925382584689792ca9e9892928982825088933c2c97d14a2f4d48a0af219e9593711a5c435c328694c43894d131354a48d12520654c4bea2218271895a0a24a56a6a11349420a86931535551232da584828e313146cdd060a1a5dc4991b14a504a793d26a4ac878ad17a48c5f92526241c718dd098a4a354244bd44d43)))
(k 8 38 0xa11869a88891d30a64a264bc958a72669889aa52344be9912c25244a8ad061a6a749410e945c3e95523e0d21f4438898889a246cc323e17e8b93b1111c44a4388a097ac8831931474194ab11732c2824c4a789f1a24f4bc8a715a5245fa6a2645894238c44d554945c845cc343419e9a8cb2c243433ca135c838e71ba086a5233c8b92329a57cac93b23a504719868288e94123e30c6784451d2ee4d4478c116d1426b8a525e53ca089b90d3448f8529964ac648899ba41d311aa2f42628e9413a41c4a08d75c4568e70e945cb284cd0d04b8d15b44997b18e2646088f17a8890714a3246e92b2822b4739715344d488b122b239d55061a2245d2911d48c48d49060a823443895526a47c5650d2222f49192941410d28282986324838dd24639c5e8ad2263a54310538c564564d129e644bc8a12820ab474a790725e684ac94114a47c648a14c4568e70ab3743251110748c9a8639c6122374e957c8d)))))))
(br 174
(br 57
(br 133
(k 6 28 0x524b705122253491848c65344448bd28245cc312618a4d8d512350c2ad6312a136478a79424ec4ed0710733c568919192228985650f246554468bd23a464b89052a6232b0907149504d7107226528679d22526e8e7)
(br 98
(k 6 19 0x11d1c62b4539431d226c6b8b92261025e887a4a21e4944a8991d2564a098616e508aca1a1c6b084c92336c688e7)
(br 91
(k 8 26 0x27cbf0d6618a71722f46a8e71434144652f1424ac4c4688e7434478829362b4679070918ad8c11348c9862b49786894a2acb58a115926209aa79724ac4bc4351124a2aca6959474c28958993242e4bd11d33c7396614a56486a2e29e2fca48710ca2c46887d0a227c5690f0be50c1868890d23a39c6aa621ec478cf20e4980d26197e39c64886a0a33c508ad20e26d3b14923e4a495935094a0a2b4c89771a28c82929da0e6b49788f2522949a8b5a321c4c491729a8e86aa6213141cc924a23a679963744143251119741ce3)
(k 8 32 0x1134c4a1848d1302f455a26534bf2829a91f444344990713049784995a2868b85990e294494cb17217e86865942172748c911341c7189a9ae3747386b8c31c6828618ab1962946a92b0c33a45e8cf0bd35c64883a0a0d7414a113138c21aa19ba468db0d120e0a629c6897e35c718b9256374508719114142ac4ad0523e658678bf1564f855a1a1374ecdb055a2624c8287710753ca188f19e27c718db3547393608b4145c87d2c227c434494b930c388829a22b45e8bf0bd35c4485e8c32cc91810e8ea6648c748ad44424a5f8cb0bd24c6b8d10e92951310541c17e1c51115a284839134c413e5f8ab12a294688b925624c478bd11d414475490cb57c30d3d0bd21c2cd130b32842fd2320e3188b88e986414838bd3242465e8b929e4c45690719617e5593636d19))))
(br 177
(br 99
(br 27
(k 8 26 0x19653c8890d22e33d050cf44c5595f27630c858c91ba20e30c6e90b16b44d231d218620e9191329e35c4d86b9352822dc8ea164ac65a32226414e31ce20a44c378bf19239c5688997a27c418b11252265584d90e286528d727628250c6a96125e444948dd42c414749722220a2919172163a46a9861074748691f252494a18c523244ccb0c938da51231052cc7389f1621365589290e246af84d91a16626c8b96e2946b93b09325e41c4d49b1a24a49d8dd42c39c749252e44148c88ea1a44ccb12311f4148b90b1d2354c308f94271b3224a4744090b2323a441d410348fa39d3109b1663888e962136475110b320c42ca512515a6b88c92b2e44bd3b0d12224ec868b91ae42c748d530c4342cd052622e4cb1c6c683d868936226838dd1ae50c828a527620a6589189b2e444d31058a0a5983e9d223a88859d191d21bc6490b1ae6188990538c73b0e05f2e4db)
(br 45
(k 7 26 0x2e50f0b325e4c52b1aa19e4390b0bd35c35537192374738898d12fc2326b93e0be35c898af9355ac859111aa14c26c9f11321d231351bc20a3e8d70de374438bf24a3d85f90b45c42d3b11329c2948990b1362fc9d9111aa3a46b95616e2949288c97244c5f8d732c23a5985b97226c830e721e2f45595b1ae1823450b1661265652310f29c8b8d51d26186190538c48cdb)
(br 15
(br 109
(k 2 3 0x20a5c94f)
(br 48
(k 8 24 0x1131d239c6a86916e27c568b11564442ac5994a226439051ae4ec2ac48c9b2764a46e87b20e8587497216e35456d231d22f4858d730c2dc828499722b45f889166658918ab25e47c9287b1062cc88885a763a442c74a521665c86b9134ac26d6112325698868868a463a4858d730c2948391332db70c31193a43a4ab1ae3748685f9371ce3748ca26136828475072266582f8689864ec8e9131ba41d0b66426a5992b13e35c9d8c312f18a4ac6b95611a39c528dd17e3d8929361362cc648d72763886196e1ae8288c9072266586795f1ae374b092925e85b0e226414e3)
(br 113
(k 2 3 0x28488913)
(br 60
(k 6 13 0x3142ac839254aca18739251d24442fcb0a3289891abe1a22e4b71ae4ec24c48c9b23a4a46ea16282464868d532c4449290521624a8c8d71aa3a4c3)
(br 36
(k 7 19 0x24a558ad25e30c868dd2622cc8285991341c2fcd5105232434cb0ab3a4494ac9a12822dc475071074144954d0b34a444d3114d24c6a8ac985262658559d2db89290b1ce2dc8e8991ba43448cb30d741424c8f12341c2f483a2617e6a88294132c30ce963424c8586b9562cc7388698623a16683a0a17e6a88c898a3a658559d2c3841d232163a511)
(k 8 27 0x688931561a2618411022329185e98a22630c839431442cc3447493b30c7b1131d21ecb10c32865b84d9432263743d9071868584c8510412ac40a561ae39c8593b1d2434a112f1d2444928e21ae3a43e8d11ce3748291924a1362cc8314e2ce41c92a5624619e4d8c922e4ec738be0e72ccb712b1bc41435d23156324739861ce2cc8590722e29441942db8828c322229c9a8c515a4f4989250c52ac418d528653c74882a56232898a1a6e2fc648e71ba1922b2868e7285990ab107156899432762cc74889a221d242c4d9862168c8539251862f87388ca165086196e20e354a192516e95b0e1562dcc294317e4945090d2264c44c47490d354cb))))))
(br 109
(k 2 2 0x9194f)
(br 48
(k 8 20 0x50919166324468e91ce3742f4d720a2169d8858d72262fc6490519e3746a8e92ac26c828d720c2cc7497212f35c5c8d11d26188284694a354a191924a2fccb0c938c48c444c32262cc9b88b98a2da659312862fc648859ba11141d411d224642c6b90525632c898c917e8c88990538c73b6e22e186748d71ba4342fc558e71ba465131191368288c90d226658509c628603f35c932524ec6e91718685b3225639c91892a2e444478d50c33a48390d11121a26c7391944c39c4d91350c2ac4da0a21e2565291f1aa50c5f996142324e311d24649450c9320e4ec6e8c342d93)
(br 36
(k 7 21 0x4945ad1326e30ca190d1ce4149482dcc31669788591e13656892892a264c4a18e74ac2fcd511921a658e91c53125c4ac94d24a232b0943050a0e5854914320ea0889a6217e6a84786f32c74b6e15630c929312c22868994111d41c6a8b310511941ccb107196474868e724644c92a563a5931192464a48e90d20a5644949908323c5654910b41c2f483a2628647485a8217e6a82cc68a0a6585c9d2c68274b311930c8691d22e35443905192888e3)
(br 30
(br 201
(k 7 23 0x4d81f9565046b9311ce54c9787b12626a31455a5620c2ad2312b2dc48c8d2be50c9d88e9251a2226889192c226adf92922e858558de28649443d1f22e56c8894f26e29c598d51d26185f9290d54348f91318a464a192532c324e3)
(k 8 24 0x2cd231233149b94f32e5b4a18990e722e958a70fa13650c628dd0bd46473a2657c35c8d12311e5b93b04da464ec5596125e4a46e91742c42c6f0418f650c738c915642c6a8e930c474948389aa4d4898c52864649299620a7186b91323a284418a724a104494ab22219e3548593b1ae4c49b0ada162ac870d71362f843a2e1bc1424d88d15624c948a71aa45c6e94a1665c88291920e44ccb09ba3235c8686f14e2aca78e9192618829c639db70992223a48291909947442d4129e14c50cd711e13653839cd14ac2845fa4a1322cc8b90e2264185b859a562f49d89b2e444ca19191f42ac6f11d131434899962164149b91d14e53c7490d10b2ac678e71921bcc310538d99))
(k 1 0 0x0))))))))
(br 75
(k 7 22 0x23a48c494d706ba0a598c91ba3446788ea264c4538d511323a5f885a1a2169d81aa5b897a0a8e9431a24d45852910f35c50c68a32286868cf24a44ccb0a71562cce90cf444584a18ada5e3149895917e2da6492519e45c49523131252a682050d1311025c9aa24625ea1a2221a8588e9432465348893d2fa355411173a4c312520e414889c639c32cdb)
(br 109
(k 4 8 0x1724649293b2462cc6788d)
(br 45
(k 8 32 0x2e50709797248c3787713e4f44694d414439352164dc568dd10520e216929ae21e98862a2e1ae4945c93150c4744950b11a3148b9192868986e94e35423a899711aa584a094318a4648b97e2262ad0d10711d11d2dd310b6a4a898b928621e2da8ea0a3144151914335c869962169d84f8ab0b92cce911d21e47ca993b10e2348c8c10d12dc828c91aa43453a220cb2ac8294126a232614588d133a624a989f2c24950f0cb33c35d0b11924c42c92a8621e25282a3e1664a482a4613a24a869292a64ec2b91d44432cc911d1123444a8bd18a5f8658559726a892a2e1667498615618a649051ba718e7)
(br 27
(br 115
(k 1 0 0x0)
(br 195
(k 6 13 0x2cc9288b99e47441c475252fc9d8e910743441c6a8e91434148f90d32c284838e92323246ba621923a51109ba5e3545f8cb19e3a45590b1ae6182dd0720a374e3)
(br 198
(k 7 17 0x8c8d511d4149288e90b2dc474a50d71665c95910743442d3b16123e4a4a492521a464cb064a3a44cce8ad1ae2e4b094321a16e589194c432c599d20bd48c33ce944414432d2f19e4444350b17a21a43cc51921ae47d2309294d474598bd16250c689232fc2ad17097a865c8d5117216749860e2374e3)
(k 8 23 0x8299657c9794f2b24d4858e919e4948b90d095a3a5f85892926e2acb08dd44c4d4838c92be35d310e944442d3b14123222e929291aa445231290d748c5c8b318a2fc2ad170bf354648e912927a59c9a9310be4945f996618558629924146e9c617212b2fd131ae50c4aca18dd1ae8285b95616e3752f08e99e9888595a2266a898a1a2169d8929051051494750718a35c415190ab44c538d121a65855868966748898e94441ec8c92f28642c4bd832da4142fcd506520a33ccb0ab1662625f94e246888a9a82216749861ae47c6192538da5105216584a690d12520c6a885a0e50c9d88e90d2266585c8bd0b148c9a913192598899074c433ce90b720a3a51112920a2a6918cb23e354748c29663248b89197e19e9b9862262ac828dd38d99))))
(k 7 32 0xb689299e42c598c925e374aa94317a256a6881149414588aca1a2946b93d26a22649482a5221e41c5990d34421692af229ab896107d1a2216928a722645d19058a2624a838c921a3148ca622ce2a69590b24645c679311baa086e8c51662ace90d11664145590d4444bc679052b25349289f1054dc32c5fa1a21a6a8770ab42c1dcb30a745c4bd4115914e8885587705f234e930c26e83905222718e7))))))
(br 27
(br 195
(k 7 28 0x1265b8dd0bd46467865a0a232a9883abe22e9a88b90e2324d8a7a8621a598d70b347c415230d723224a8e8dd1d285874a22262494948811725c46896121a3145e90b1d244424c6b8bf2468c8dd44c50ca48d526a3144c8b728e4f49788892f48c32d1714a17e9d85992326a4bd591115042fd3721621a475050cb1aa444ab11333c25e8e9d2262648d730c50c5b8839062c4888ab252286828dd38c2769190d2224d49591922e6d8e7)
(br 198
(br 133
(k 5 13 0x2c4868628d717a8c9232c2324738409ba2528292505ba324146e8e734444c838cf1d25649d90f25e32511)
(k 8 25 0x29c5fa628893d29238c6d88f9963a4234afa5e1b69b89d94326e6b4688bd2c24ac8697d20aaa8b6a4a1ce374bb8ab1b64ec71a9a2da142a4861a622c4748e71922f4598e34745c5290b31a233c2fe5ad134445e8d529a4bc529172b224a658e719238c8282ce92a626b94109b36c74a6a1ae4c489865a3a39c948dd2e4444748898bd2fc4385ea0e32c869053522265c8d70d75842f54f11d27c444919610ea41d3104f91a594ca8750d21f46594f1ae5248390534430c950bd2b4414a10bf32441cdb464474ac9532524942ad0d1ce2468b9611aa246978dd12b41c2ac9490d23223a50867a6254ca19350cf4942e51732c30650cafa465645b53b17a4bc56a22156374829c65b814443cc307b20464a3a48c4c4e315a17d505071311d2389610dca3a41c8b89929a5f48c8813229284ca1a2844ecdb1a239cc5))
(br 204
(k 8 43 0x494689552924a49e87b11239cc313248c444d511e53c9b92f0ab4345e8cb1921968b873abe2844350515a11c5b49a91321c9588294a156748829ae0c63e8739722266e886a0e222718db088a4617255861a4a2f48293712310629c46a0e4ac6b8ad142156718b699623a1c688a6a2466d8e726c17e44c5586526e224af92f1d261824a8e8692fc4496126e2949791f20e3a4bd19622286891a2e18ea786190e14a5689513124a5c8a09ae196828a11073246da320414749d88e9564944150d11720428871162344435310528cf20a324a39662628394326a45c9793b4442cc8e868a4639c648445314644c55b30c6e89891d1ba7196e16e38c92871ac2284658b0a2e23aa085b95a24a748d11b639cc50d729e20e8e9132c24941668ca22222584a51132b433d3b0c33a4648dd1ce3550b)
(br 210
(br 133
(k 5 14 0x839190a53a4b092f29a2c2928d521a1d2948b095a21e48c529131ce6888c9070c3344748d5192888dd)
(k 8 41 0x2fe5ad1328623ca09612922f49e9371423542fd6d08e53c9d92f15a26a6b92b22e32c528c923e2e4749070fa22e868dd1ce4144144f88f94a2845588896217e678c92be17e6a90715a2f444ce9135262948dd2342ac6e90538c6d81aa898cf256204bf21a5043d88896621a4c82344090d2fd070c32622229490d344474d710741444cad10522623a9290d23e41c569961567185c9b639c9b0bf24a284568619d22228988710f32c2f46588e17a4d88ea1a192a7874a2e1965c88ea0a2626b84c4bf12541d231b68c8989171aa17220e8c9252622c51d1054ec32d531053444148c94f22e86865a8639c2625988e97239c6a91727691817e8e9668888e868a2223a869591ce23a8295b22e1025c53b0cb4bcc31ba23a20e988dd38cb708e8899c66d53129e674c487110f494568992fa4f4495611422c28b8e9059a3a3a54111743453cdb1a239cc5))
(k 8 32 0x17a17a89a221868f8b715a41c5c92b11320e2e49da4621a44d1714a32c508d718a20e1ae86850a263148b8cb2528e92f26a1aa27d37092a6a2dc5ac86a2245c5c95f131314918d714a5589188ea0e1a28fa822462cc5e8cf0fa50c4451318a24a689372c2294a090742c22e8e8cb32442c8891325650c6785f27641c3e937172748869ba21a41c47d411623446190b2c24ec9a8b09ae276888dd4142a65990730a2549b92922e50c9790d18a23c30ce90c332c568a08fa2e482885a9e14ab089185f96741cd705388398e88a4a20a252619a20d115a2ac52a22988828ab284474529921963168e87d14250468943246614a98512c25ba3222257c838b718a374e30919726d8e7)))))
(br 12
(br 99
(br 45
(k 7 24 0x24641426ce316229c498a51a253c7490d1b623a598afa8614a38c6f11d16638c8309316626c718ab1aa32c74a2614229e828db2625c88892320a29c5291d23244c8b90b17a38c6a8e91566184d97e216246414c32562f4478e31131c6838ab0bd2b45f8cb35c186719922266e8e7)
(br 21
(k 7 24 0x11923e8990f19615a7490d1191622dc8f91721a42c8e8bd30c6d8609c623a43cb304da2647459ada0ca1aa33d1329e4ec3051d1b69b830c7d2da42c6595923a8285992f26218c418a719e44c44ca507e27c618e92ac13a5b89b17a16e379130e236ca18c52e442c42cb322626c264e3125614a18838a53542c4b91d236ca107d09b354bf10b15941420cb322617a839431c62165082f5252ac38c8f10d2b4294cb17e6b8719922266e8e7)
(br 48
(br 69
(k 7 21 0x14e18a8e85b90626cac8ad0bd35c2353111f44c478cf0a522630c858db1d238c294d71668785288d14e224918c512a4c41949b1062cc470c51f423c379720874744d8d71723146d94218635c528b719e5586a97e324738dd)
(br 15
(br 195
(k 6 22 0x41c235231c636c8592b08d5b421c46a6e186a788fa260de1f84688e2329786d91e1b66789a92521a2dc8f91723236c829420a14748c8b71b630c918a21ae30c288b314a44c678e92ac648888cb2fc6e8e7)
(k 8 25 0xb6888a261a2528869ae1d250cc30d510526c6d8e217a2947d0db2e435c528b91c68e88897e11a648648a50c918c4d87115a4946da320b3126494559ae4ec898c942c738829ba20a47473865a322ac8b856a22262718dd2dc18c5b9ad2aa38c2691317a3446d8e7314216618b71363145e84f90e13632887a261ae8c86b95a11909a2b4a091a52826d131c635c4716620a294589720ee196358830a64d44d8e31b6508508b714e1a2528ad14426c618929ae33c5295613e16e42c59919284348ad18a2f4948fa2225f8718bf3246e8e76dc32c44cc316e314439370872844649b09b48c29441893414858508cf2cc2846a9050ca4945e8fa19619430c8d10626cd709b18635c528cf2ac444bf1073246e841cc12b644ce31b639d7b))
(k 8 24 0x1132ac868e71922948c8dd12535c44c21cab1ae39d1d0d720c2ccb90d14141025c82fa3a3548999609f20c1f90f2d64bca190b071234558b71ce3246a98620a4449292911e44ce31b61867486090b0cb0d130ca50932c4628bd15a48c748db10538c5986b93b1864bcaa8690c64a4378a519e558a18679364648588f44c414418b12865c8608ad1724745e8a526236c7d11312532c414d71aa5045c9311d238c6d9421aa5f88c8c33246e8e76dc4748893528626c9285ca323a430d0d2460c130cd70931868584189b44c30c6b96638c22e38c8724617c6b89b24a4344f8b119e42ca11b622626c4690d26a3145b89f26230c378e919e5586a97e1c630cc91ba39d930a50e930c2550524642c6d8829c62325984d8c3166144378a519e558418ad1f40fa30d0f19621c858c517a2951303a90636cb91131961625c8d70fa4c44d8899c636ca10d52fc38cc91ba39d7b)))
(br 30
(br 15
(br 195
(k 6 22 0x2466b89b131464435052da1d28e84d85f0d22dc978762869b8598a23548b8618e311a45c1949918a4384ed051565288288c96e3e8414c32e442c748a3a1a464719422225f85f9923746d8e7)
(k 8 32 0x1111860b730c898d718a2c4948e9262ac898b22222aa94113d414504889055b44c482b2a1868c8499590891951d0b120a36cb91aa1728b8598a21722cc568cb0452ac6290e0de234a505120a1c4608b31f42e4658e927a2c4528d721a464718db28426c8897e17e648869ba39c5b46b9850598b730c868ab28241494ab21ae8c861b2a1ae3a458a3a0b130d311aa45c1962550526244c8c92522e114378c515a38c1bcab21c186468a21a2144608fa18644c8891d1325843e8891071bc7193d1665285989b14a464748e31b65082dd0518a2245e86f1b6294b909b2225f85f9921266e8e76dc32c6e92b22244c629252320bd4645891327a564869252626b8e910b1921bc3489f14e2346285b9962ac324a52223a51d10517a374b90991a227c538a51aa1825c85391a0be5b8511563a464986196284e31b639d7b))
(br 189
(k 7 23 0x15629cc314a38c748652da3141b6a79172e4282619312323e8748b316e4ac8391f11e21c868e31965b4568c51445082f88718a2c4284b918638c74a3a1365f83550f13655c8397f11e47ca18cf18a42d131411074145e9431862fcd70bf3246e8e7)
(k 8 21 0xb718a246718cb1b63a444cad05390623cb306f15a2248294a24a44c618e914a55836c6f0db23c8b94318a5c8678cb2622e4748e31b65086a97e18a3048c92510b284988ad03b434658bf35c38cc910d374738a79591964c4748db1c644c20c4bcc335c5984d8d719430c6d88316250cb90d72fc12c42d1310e0fc4f86f1863a4529562322fc608c5226246419251c636ca18fa10e44c4949b1ae2948c85f1723a4718db2842fcc91ba39db708e9562fc2acd726254c35c9329e20a6e86785295644c5f8c926229cb311913b2dc5f85f32c19e44c9b18a4644f8b120c20a6597210644c528a708d35c5e8829722ac6a8c930c7488283599232ce31b639d93)))
(br 69
(k 7 25 0x554468ac95b43c2992f12a16e1484dada5f4a0861a322768291d0d12943e85988e9623146d94216e2f44a8c51663485b8a51a24145e88f05229c44ca123a10e3e8db1d22885e8b10c3294b90a52ac44c5c97e21641c568cb11e2fc5e9ae3246e8e7)
(br 15
(br 195
(k 6 18 0x2846b8ab2164342847d0d245c528c30a744430c6d8b74645c88897e2162cc679591b627c6b8e31422ad050e33246e8e7)
(br 198
(k 6 23 0x30c4c85988d26c348bd10231456861962186558aaa4a45c35c2f8b70c62346f0d114426c92942082264618499a236c8e8e321c20c2cca12323145e8949a23e86b97e17a30c588c52862845f9723245048891d294738dd)
(k 8 23 0x16e6184d91a46432cab20a35c35d6d0d747420c41d052e42f4bf0710b3132688bd1f4264328b90fa3446a86f19e4385588d29442c5b9051663145f8ab15a1c4510830d62ac6b89b1b65085388897a2c46d8ad16e2cc5588e88d2322aca51191d22ac5090523aca829cd11c6234a08e930c494748a10d24348e9070a11f45f9194c430c5e90516e32c678d522238c870831621d4528bf0de5cb921c6648dd1ce0d130c718539ae2243446b88e1aab688c90f44c568379052e4354bf19e20a20c5c82d15a598888db22e44c659412322b4928d521c584345412622fc7d08d2941d23d8cf14a5583e8b317e314569131560ca2cc5590e2884755b20e2cc679251d20de988db28438cc91ba39db7)))
(k 8 24 0x6d8e924614e5e86196242c4a9051c631420cad0bd15a6b8829132cc2c432972232344888e31660de8294a17a5f8898449364744f86f10e144678a52ac414599170b342c8985f19e3a46d94223a648dd1ce14e2f4588e91c631429c471052cc5686894a16230c9d8cf2ac1044189b0e23e8528258d130c568c514432c419722222ac8c90b0a28988897e2b244c6a86aa622e48b8e91b65088e99237473b6e262444868ab14a14a828418fa32a8c96d0832e41721049b05e23c651772846290b06594a30c719111d242d1d17e21e0de9a8bf0d526c508cf18a42d1309295620ca088f11a50c234ad1962fcd70c33246e8e75ec254598650512ac378ad0d7344928a10ab5b444c6b8c31c63448705998635c8e8558c611c6285593647c2c48f0ab2f45322e23235c6d94e106284538bd1b62cc7d1111c65285897e1c6648e710516617c4d8d11ce36c529723758d)))))))
(br 75
(br 109
(k 1 1 0x123)
(br 115
(k 1 0 0x0)
(br 48
(k 7 22 0x8585e98a33c4d91329a47c868d11ba23a5985ca0e4c46a88294e1665f889a2210d3042e49b29218c4c87117a234464b723a534628918832923145b9a2354c30a098a1325b8c914220c3e83e94a1c46a94307118a6b8409361869886496644c568a199e19e9299614e2ac658b31424945c9d213160c6e892a2244ce3)
(br 45
(k 7 21 0x2acbd12b2dc529051ba3a42dc679a21ba8b85b99235446448c3796e5c8598b92fc2fca71050871665b871136314648d532c494408a512532cb0898a3a15c628d71192e445d2f0b9414a184750517e27c35cb117215d0d0c50c529ca1a6e21a29cd508142c7483b8b310f314748951aa2e4ab30c41c19505226444e3)
(br 33
(k 7 22 0x23a6292521a2e48f9311924ac67867a2645c3e8dd1133446a85e8d53a42ac5994e19e27c648b71aa5f85b89314a564538cf12526c6b899156234898bf1662b43e8c51926584685ba1a2e44446788126c44c391562cc2fc598c61366b8319aa26e748c18c112a3a4710e921a282294d742c50498871314c30dd20a444e3)
(k 8 34 0x16e3146893122637433ce9099282284988b10de344d71aa16e5c842c3e9662165589b14c2dd170bd29c26c5987d2fc1a25c84994a2ac4d8d50a63146486496644c7499616e41444cc10c1584a68a1a5e43420c59a2216e0c65c8ae0968e8259322ac3448d1173146a88c9d21c41262f86515620c2cc531361ec7485732c474c18bd1d22546a92942cc31232262868890538c0bf444c316e5044691d0c14644c8c514a54c16289ac223c9b892a9a284568618a098348cb68a5129464479371726884d99e246232899ae23248c88a5e13730cc90c31724650510511126c588ad16e3148c89f2da868869aa3743444751341c21a35c6288f13e2b5c516232444c6b97a23a5b9073061eca085094a186678dd42c3248c831a0a9582dd0d232186b08d125616e3e85ba0e1869289899250c6b8cf14a1864682983a9064d867a26658588c315641c568b31727484950707d4446190538c2b))))))
(br 69
(br 115
(k 1 0 0x0)
(br 45
(k 7 22 0x1190712cc6283e96e14a5585ba6a14a3488d13627c4384d99e1569d9230b742c4a48689b22224c5f8950cb4bc5593722613220c378b10a29289793e25e5e8659aa33c2ace930c6d8648bd1867185c8ab1c629c5c4bd1192b4868bf35c3a4dd)
(br 48
(k 7 27 0xb92a68288f24a4c46a8cf13e23a648b115a3145e8bf0a52ac889230b144c3150b0ab3a42628c849a0a4444095915644c5e8990ab3a46a98622232c5990713e42d0d0b918a6d8314ab192414e30cb17230c4d88d14e2b45e8bf35c3a4dd)
(br 36
(k 7 28 0x16e16e529172b608c958c909626c2f88913e2c45e91129a33c21cab0b742ca19231052cc1625f91110d32d130868b31a232c2b93a3243b8c517a2544f8ca9321a25289293118aac8ab0b90b32fc6589917a295130bf3542c4e930c2e4db083192414e30619a22ac5c87113e3145382097a4345f8ad35c3a4dd)
(k 8 25 0x2942328288f1a26b8d516227c4ec5c96e1566785b8c610b2ac870b722635c7111323432cc90b91962acbf0b719633c6b936226918868888ca264929370b32ac194558f61562b88899212a6a8e930c2469d9b62ae35c899c61d26e8598c512521a27c4993b0712f4d71ba29c958999722b42cd310b32fc2f51310b35423c9d91f13b43c378bf0be33c989131ae2b4cb0ac9667485e8c922688835d050cf32c4f93622647c869052325245e89518a54c2fc41a4a1929785f9ae1669b8599962265284085fa225582f8b72e43146b8ae22232cd51d2618618dd1ae41c829c61234ec6786f36c2b)))))
(br 33
(br 198
(k 7 21 0x1362ad111aa32c869051924745888588ea0a494d70d5246374b70d723a528528cb3a43242f4d7464136898b315629c6a8c921c7383e8dd38c26c919531c62cca191936c414594db2762fc6b93123a3745b8829a239cb913721a29a559250fa18a5f88e99214e16e59a323542f45995944445ce91c62621a28c93518233c918b344c24cac86b8de3244691342c4f47494a39cc3)
(br 189
(k 8 24 0x13720a29c434d70cf2ac6e8c91191ae5f8589721ae62824cd719e4ac9d8d526a314358e21564388e91a1ae3d8598cf2324949d936099949126a7a3a1945693d1a247ca189b2623245f93b1ba5b88287716653c4992f26a33c898868a54746b8e915a31414a6ba322fc928c932c2ac5b90b19e3748f9071aa4152303e97e24a6288e9961026884c4a71944a5050a723226c8793117e8684c45fa1a5b8828ab2e421a659aa3a46498618655c6e8ab20a44ce309f2d66d8e7)
(br 201
(k 7 25 0x2ad2510b464495131d227c3a5110bf4343050514e2865b86788297244c33c8f222434988c90c92fcb30b313b2e45f90d0b344c3e88c936136988ad10519e2f867a4a1566b8c932c564658b326a494979531562fc9b8cf0a5354354b90ab48c43cd71d221a628538b344c2aca096127656489a2e0ab35c194b31aa504748772268586299261883937156374829c609f15618c43a766d8e7)
(k 8 24 0x678ab1192a64dc94a1645c648d52222165b8dd0d52222dc8294e16274826cb7434474328559ae2e42e50513143435cbf1925982dcb90634ec2f8ad0d21f433c4ed0526c2acd71926585f86590b4346a88c972194598c50bf1961968b93b1aa5646b95610f3445f8b920a5b865992156749861ae4dc494ab20a374e304d13b5543195936c738859251a22c4838cf22617e888a52623246a8589d220e4446a94e17e868a1a0a17e374b70ab1052e49888ca26262868898d72fc649661aa4142e5190461a43b90d0be15a8987d11926c2acd71926588889794d4a4a09792aa4dcbb88ea9217e9295910d3444346084da4a44464a622c217a5f8ab11a4bd4f06f1566b8599251aa2e452a26306314688b7282858689d2618328c914a374444ab20a718494b92b250c8c9b639db7))))
(k 8 28 0xd71ba434889070928772225f8b111a2851308c9723782acd71d22dc6e94a14a8b8679321366884d8be0ab35c7b0bf1f448c6790e2464f82fd131ba1c4a990727608ca711350c33c4d90d20a3244f8d720c2942951311126c6b9050a7a0a26c9897223a64895a1a59814a558ad2345b85b8c614c598830be2fc14a5b8b91f4388c510526c54c5299219e6b9961362fc8c84c99650cb095519e22e6a88c85e97e8889aa5e0c54348b91123425e86a6e504194c89591364d419525292344aa9192822b288a1e18a32cc910d23a1968c93512650c6792329a2763d94117a35caca0a226444e930c7388e9310c523c9f929226374e31192766d8558c513f4dc67907126584889531aa4a454d410cf1ec23ce91ba39d0b)))))
(br 33
(br 189
(k 8 26 0x898bf21a354a68c91ba41c8295905291a11a8999622e678558b31ba1865f88b93e1a25888eaee226a18a120e19e30c7d18c29c7488317a47c3e83908e2b467a7619e43841d0535c21a57c4750519233c4a85730c5084690e2326b8888d750c710ab12630cb91110d744c568cf2863748f90748c4d4e31ce23a196a78c327633c918e310d4c46e898a0e5b8a49311ae2fc8f9190bd44c6e8b320e48c44ce31ce628494d71534746797122211e7488396e2c2a086e9075648b8e71aa858739b621a2628896b28e35c4452323a37448d2b23e41c30c91a2625644c4dd1d33c2f452959262718a79b639c9b)
(br 198
(k 7 23 0x8395f20a17e888e924a36c474739722225589a91d20a9488888d1d28b88992f38c30c5989b95627c6d8ad16239d0d0c30bf44cb08871ae5249b90d14220c829071921ae918db46447c9291123226c5293124654c6788f29e4bc26c8309b2ac6e8829c610e83882966172a196e25632c92898a1a38c5086093144c688db1ce628314c30c33a4af8a528e50c5b92f1ba26e6b85b8c31569d883a8239d0b)
(br 204
(k 8 20 0x3444c488a6a2227485088d32c2fd4320e1663e85997239c6b8db16d2be48c48d131ba4f451d3725622248d251114d4444b58dd1a2948e31b639c9b12f17e4445fc97a6217a838c910e53c474d726e2c2868a10cb4146da3219232c8b92311d414b092f09617e5842e51d2ce54c9a93d23e598869562b243865a8611d4454f1ba172838648dd20a7188388294e2ad3b2dc2e28b9311d22fc928a11a2584a09071412c25e88c9922326d8e731430c3a4cf26e56c8389b0c32dca18a19ae2925356111950424c748c35dc41c30d0d226375591131ae9d9171ce3550b)
(br 210
(k 8 26 0x9a85e97e20c74886956324508b6a2e1968294315a19e6e8828fa41c438b90889862e4b30c338c738d71b61aa4a44096129a344a19352224148f88713e2262b5230c34342fcab1ba24a434d71c636c7393628645cc2861a261969896729248c6b882a1a29e41859a0e29e4c4898bf28441cc91b68c8b985e8b920a33cad9850a23246aa664bca9865a8620a5285f9252862ac2f94f45c26d2311d2b22b4871ba17a374e309198547c83a765b88e9250c344c8c8d11d22f441d4111d4346d8e73144dc6e8ad9d24348c96112623a5b85ba8e1d2a094312320e494d70919ae978474d72269d9171aa39d0b)
(k 8 25 0x17e37488923096654649410e91134342fd112b638ca08c9246618caa3e41c14e2acc31c62dd3b0c32da1f48589b41445c8690b5dc2be9493524aa78ca84dada8c88c90d26a2045894d24a282349ae2221f44d88f21a35c508e31ba3253108d125524af8810b332c9a89198a1568c94d32a54c748a6ae21366a86ab121d2a088595f10b4949798926a5c474afa18621a8c9232163a51110d0fa26c6294d246325310c324a5349590b1d21a44147d4a44d4e347416630c45c81464828475192dc414cf28226250894a462526488c94f2ac32c859ae15c6a8dd0bd38ca510527645c5b8ab29e23c1865351d29e4ec898c532c47d412563742fc61a462326b82fccb50c50c6591f2cc286828d541c314e90a12da48ca19194c41dca79b65c8e7)))))
(br 75
(k 8 32 0x2b485855aa620ca18cf1612e25649890d22e898869ba3a423c4d88326e44c748c913e47c9aa523448888884d99e5f85594e20e2828289ba16564948e90c54346885ba22113444bf09b4c46496616e5044690712b10e41d1d2263a42dd191ae2564dc538531564a50508e86926a2646ba0a5985299221a6299612525e54d0f2522768f88fa0a43426e86a162628c88f8ae2ac42cc514324a4ec6499628632c9d9722762e4d511f45c564e912f2764c44d9852b2264a08659aa262a692516218a8592317e4444ed5308ca2e748858cb0fa6ba3a2fa594b896128e4f49d88d0be42c9a85f83e32c678a518223a8c829a5219e5596b0de24a8f89f9322fea98a1a6e1567488692943d1330c53c27cc30c52ac648dd11d414304d738c738db)
(br 69
(br 36
(k 8 25 0x1111a21ac5998621c415351ae3a46e8a10b332c718344c31922f4508b329432ca70a19c6568989251f4374929721d23745c95636c4946a91119e0d26890d11f4144789f29e29c6b92b1c62b46d8dd1ce4d8828b30c34747388691f4448b89899e166838dd1565b88b8e90e318627c8b97d1928e90d14236c7398a17a27c5f9611111d2618cb1921929589aab64343248711d45c4ac9b1132e42cc9485fa26918474b9414414d71b68c88392924a3a4465411294344ed1107d20aa483e9110a28e8868e918a39c828c91baac889a2e3550b)
(br 48
(k 7 21 0x8d15a23a264b31423746490d1ce27c444a50c32c432d050cb1d23246e8e718c30c599c636c26c828db0c61bc6e8a12e435c5f8b11663245c87498655832d1d0d541c8b9610c34446e8ab2dc1965c9072c23445093122244c4a90d15a35c6da320b320e8e85c9b61f4448c926238c30d0d1ae39cc50d70d718a8e9131ce30c748598c3286978838ad1d2324628e716e3753b10d22639c618e9282ac889a2e3550b)
(br 45
(k 8 26 0x10b18a8e91f2aa4f49493b06920a4f4959a22ac30ce90a51432e54f14d5c46e8a08cb35c56cb8a2624abc85888d2e222ea093d28644d911411ba4f5611070c3494898e92c231448d431929886a8511122928291721656c838dd4342cc8391d129504c89770b73442e48111320e56ca086baee47424d712942848912f48c32453ce94c5190328b34c49d90723a53c479131aa3245588f92934227c8b8ad29e2acbb8cf2fc30ce914e888649071ba414619c62326d8e7)
(k 8 32 0x16e1066b93d14e45c8f92515a29441d311ba4a4688d51d21aa8693b1623240c65b9720bd2cd130ab13617a898d51625f8474b70e244c6b8c5136324569961132fc678e920a325111190c62f4af90521a3245888d216534234d10bf3144c85710e1265b86f1434bc414cb0b32e41dca511d2463149f10b33c6a8e913117e6b9861862269a9c618a6d8e71412522ac1d28390b4746193507d11d43d250e945cbc88fae237430d130b111a5c4a094364432c859ae2824ec94ac223a44c8f92f135494838c516e50c64a621aa1c4859051022842f9172b641c6ea1a157474b59852466445694324a20a6b90722612944d6105ca26688868619d298a32028a624749485fa2615cc317a23c2fd5b29a5dc5693b20e0d14c4cf11d3246a889a1a414538e910b2265589d91321c4ec74a9e8888291111a2269a8c538c48c9d9b639c2b))))
(br 99
(br 77
(k 7 25 0x888cf18644c24cd121a3145c8ad1e42e4830c32f41d84450d1ae3144f95618a44c85849a0e46867905284444509c628e2dccb1310e3444b691350c166898888d130c44ca52824ac8288297229c5e8c519638d5914136c32c414a13542268693d282294dd048cab354688b324a5f8e7)
(k 8 33 0x10f07497a44443a3227caf88c8a52268590519239c6e8830bd2e4568a116e3142dc528e921a19e898b10b72e42dd350b91c42e48310b2326b8529923145f8e72cc2942950b23429c5291317e48c508ad26e2e48f8c516e9d8998c10c1374a09171134444c8d51d22fc418d70d71ce444678bf22e5844c93149435ca712b14a5b8528c65584650505b9665642393b21e4dc3b8832e420cd718a50c929311aa44c5f99615926a4fc6092323a1c46b90b2cc15c931122324a8449722f4126a18992dc3b88c8b747c4648888c9068986b8de1ae5285e93e3247384c852a16558495190ab444a70829a21dc418c10d22f4558b723a46886a2e354234e930c3145b8c920a718414b90b953cdb))
(br 39
(br 115
(k 1 0 0x0)
(br 109
(k 2 2 0x4d919)
(br 113
(k 4 8 0x5b9231564148f92913544c4c4dd)
(br 97
(k 8 30 0x4340a726c60a4a43452a264ec2886f0cb20c5b838a2e2c26289291148c17e9891a2e42c28890d34445c49523196554b0935292a18898c51a2858928d128642d2f0bf4f44c48890d25e8f85b8a1a224344c51d2462868f93d1314ec4744a5252c22351321626262a1e23a2dc8895941442c3e9ae17e18a8f9055042e28e9611614fc5853121a23a978929ae23a828c5a4654c2cc6094324620aca8c52a6584b7125222bba3210b2acbe9293a4294445312b24ecc9)
(k 8 21 0x7485f90b26c6e90d1aa17e5c86a8ad28426ca70d73145884996e3242a6958890c548c288cf2164ec528859ba3a42fcd710e5585e88399e2c49a91f16b44c4188c9d219e6b90d058a3a3049a93d26e524b088322247c6ba0a10650c5887710e4146b8ab48c2ac5885c96e5085b98a11e12344c1f4d729e3145b93a4a4558931d24350b1073241f46b88f29e1a426c3096e29e298d121a1d44752b162324bf2cc1665b9191063a48f92522e16e38886a62156414cf26a262a1855823a321366a87120e8985b94321a4d48c97e3142dc629921332e53b0ab35ccb)))))
(k 8 26 0x2c21ae9194119245c949112b24ec678dd1d213623c5b8c51aa3250708f4c435cb923e0c12e46e92323e1dca18531a241c3e85f10635d2b0ab1363748691918a2e513089a4a41c4a56122220ca98d128245c3e9832864ecbf05b8bb936958d725e57ca987b2225ac8393b04620cc194329c12526c8e99e4bc444838a11a2584474a52dca18b10d13a4474d720a20a264509534344641621f4b70ee18c68a0a26cb907d3141f4c92cc4744c88e94a256828a7a5e47c5384097e2266a90d2322328b80cd051aa4388399235ccb11d15658443d1917e324688cf0b72ee48cac9194144644750d1194148d12f2c250c89a2e0cb474c511942c474918a1a0a6b8918629a20b743d1d2163043451922e22eb085eaaa9285acd117e33c4651d26a4fc4c54315344ca3889a2e17e9d85f8d123250d1f11d26297889a16888418b32261bc9d8cf3a4c31070bd4744c51120a4ec898cb13f30ce31ce18a464db))))))))))
(br 198
(br 133
(br 115
(k 1 0 0x0)
(br 97
(k 8 26 0x50c2dc5f12923a9f95513f4ec9a89f1613145294d10d26a49489a22137434558c54bc6788994925444d2311d0b14950f053cb3474408bd29a33c5293f1624a4978c12224ed411131bc468639371725849290d13a29e8794d276688464b33240b0a7e4bd0d2ee5549ba524ec8b99511a474bc96d2b61a2a08cf14a48c9a94d414132344b313a2944a4b9182234878c92465349a94118aac8494c295b0b9304a1a825945e88ea6a234919632ee4ec1e5372aa23aa689aa0a232b88a4a1a236ac8a515944cd70b30ab1dc628950bd4643e88d1a233ce9)
(k 8 26 0x2924bc6a8a5226594aa95941ca121e2269184d4a796e44c5098a19e64864926282688598c94a45650d11d162264b69792aa5849d90726a8284585ba3a5549a9232f223a9289493e254474a111a14c378949a216e648ad26e44d19026c2998a9291927e5c42cc22cb953cbc84da7629eac86f15a44c5295616e344dd05c925474889192c6244898d113e1cce909ba9e6245695529a50c979231a2584a0979050a3a344389611022444b8b90da43458d4d18a2b42c4c12aa5e49ba4a26a8289b9611ba528bd22624a2829190515a41c608d1464d70a788b23c898cf14a3a517)))
(br 98
(br 109
(k 3 5 0x9d9492324942f4b9)
(br 115
(k 1 0 0x0)
(br 136
(k 8 20 0x156534bd18e17e2cc2c8ab22c3489110e4bc988599922648684c5412dc26c89a4a2d6494e3043cb746c9d9a245c262a18be8652b25f85fa4656c2ce54c91a628d8bd13158423a4949897e898e913146471892a1a17a09f4c44fcbd2fc9295b16b4644c8ac93125d37131276276464b732447c9188ca6e9789a828a623a44dd2515314c47c91a3613a44c20c7d1a45c51913158449447d134342d6a1a5e2366484b9c6598d496d24a0de7493b25e45cac8aca1a0511a4ac89b12e0de3a44d92f0ee0848685d22453a6243c1bce32acc3)
(k 8 37 0x10f48c31246ccc96f262a0a3a4ed2511750ca986511a24a9b84c52522e8f9864ac718b6a2624aaa9651312da554b293516ea48718b95c438d590714a6a628e95510238846d131964888b9820fa5ac7197113e48c8f9172aa244a191337450426e38d1d24a4c94223e4bc8b941156374c90990cb5046088b15a35c5c89b2aa29cbc92324a8384945995630ce907491f1c68e8711862e46e937256524ce88ea2650c5688b959624409552f25e8558e330a2fca18912ca5b4a495917ab0823a618ad45c4f8751712f430d230826448387d11d324122b88b93224dd6529223a508c124a554b0a321d214d30d1734433a3049e861a924948ca3a45d0d))))
(br 91
(br 113
(k 3 7 0x494ac9311864a495905)
(br 101
(k 7 25 0x2924344749492b1195b4435652f221ea49724d4aa8504b956409d414b921ab0882a765344150711a2642447d15a14923e4ad1d286584aa90d26a464a106aa0e464a69552b24a4c914f1864d49d90d3440c345cb9a8229e688ad2ee50cb18b314241d2514917d2765ecb38712a683959252594a69712f250c409552c22b46890533c2e4928a110733d31)
(k 8 36 0x41c29241c4f9852b2262b6a3a22cc186ea4620ca98a496620ea695f46c9f92f11d47cb29612aa5e4a19351a21aa86841c86a3623694a0a12f46c86a3217e3788ea4a23a8b85c82cec497b374ab2862fc8791715a4d4bc8829a226214e2e5294342acb688f0de5543e8ad2f24f4cb94326a4c468ac62e6a4925092a3a15682a3221aa991f20e24a2b22328e89927a33d051ce59883a46958a08918d12e24fc9786891b43c9a871192465310de2645390d22e8885cc58d0729e2848f8430c66246490f3064a4928e720a4d441d2322e20a6ea3621aa992f4ec2768896d2924f4979412624644650526a21a8d8c10b6911414ac94117e5349a9662344ec5991726a4f4c29592825fcab94d24a56c8fa3a20a4c8a50bf3544d48d99239c2fc98859a1e918414be96147c5f9112ca614aa93529a22e2e5250fa5b412294a1a21e4f4868a51726153110d564a48e7344c3)))
(br 140
(k 8 27 0x748304e92462fc8394944c324b30c168441d410c921c869551655842cc83a0a20e1568e8cb35c4349e9370fa524948c717e2b48394322646cb916b22e4f8829360558c72ca3053544c4389f23e4bc9187d2c24a445cc9282888899114c417126a235312d6504ca841ac6889170414bcaf8899175b4a790512f10550cb909f2362b9490b323691848d1b35c2d64fd134743049e9792aa524b693512a2fc25cc911d2e22e49d1055842268ea6213a29c8d08126ccb16d27a4dc889d2618618c12f2554b08d71422b5250489052629e9252aa5944150d2da0ba888888fa3164686d20e524508ad344504db)
(br 77
(br 189
(k 8 24 0xb30cf344659051054ac558559ba186868869412fc568898c3354444119c60d743cb690d22620c6594715629c5689f11e53c958a120e9288289f47c73888861a621294450d10d32c5094908f38c6e865a8220a2ad2b0c3222928e70642cc898c31ae17e658d124a39c284479c64883450d23e504838a115621a6b8559c622c23cb926223a6782aca1234888ad0b92f46e86197e123156618b9142928e70c11ba4348391110538c478bf28632c2fcd5123156928e731c5504c9822e4db)
(k 8 25 0x8991d0ab4444686199622256846d6f35c1f4e312341cac86790725647c898d110232c529422265c8dd21a0c15646e8aca5641d0515f15644c658e324a2be4f87621e21e30ca692b23e29c4fa3a1f430d1112a2e46e88d20e434bf0b91ba5e4aa9610dd4148897a252524b094107d2528d91f1c648caa92b2226a8e705ca4a6d89e89114a51cb597915a5548f8a1149172a08a4a1a584888658d730641c4a8b915a284b090d0d2988468cb1ae264b094927a504899a221a3452b11314e2b45c90721e46c6592b27a624b08a112b505251311a25acac96115a43446cab37423e9d9b639d6d059a222e4565050ee2042cc7b12343c4688f10d27c4154f18e1252cccf105284444ad20e26a4c8619312944d4d70d72f429cdb1ba39d43))
(br 154
(k 8 30 0xbf344608ab15a888b117a3246a88711e33ca49172564748d142030d312c46088f19e344711aa3a42c4910712f42cc4895a1d25082c5113243448e90e1d2528ab44c73826e748748e2899965645ac889c60cf23a5c4b59892b229cb115a11c11a61a924f44c8d117a6b895a8236c294234d741419e929412222640b45286911e284a48cb122689591aa38c44d2b0d145c738db0c33a4166898db2f411123a2d93b1164e94d11a1625589318248c738c92b25045b51711e27c5e8d51962849597e414631792e2534a49590e32b489867a622aa7497d0db5b43a51110f2f4624b892313e2cca792b14235cac9412923549e97e39c64845c889d238c294db20a2646b91a0e914250549262444738c911138c5e91747455)
(k 8 29 0x1134955514a53c5c96730aa19652e24148e9472764ac8696127a2ca12544c3a56527a53445d6329e3246e8e720a182354102618e72fc9b8dd43419225c6312a6548b89329e29c7492519e39c9950c2cd2b276475291ae2b21a2468dd1aea0850d4108d19e949251d24ec8e99627a3749295521a28274ada16d564ab0a71d2374559231862cc4a88915a1f45c9791a25549e90d1294954908d1d22e45687d1662229297924622233c7487d15a2ccbc9251723251b08d32c534d123e29a8396129e1868693d2aa39d3114938c2e4db)))))))
(br 210
(br 110
(k 6 31 0x9881312ac94ae65858720a5544c53d13257c4c4aa96d64c4a5630c68d8a4ad64349d89489342c4ad432a626242d3323e23691818e86a166891712b2c242d591312528984ccb738c568e9)
(br 142
(br 115
(k 1 0 0x0)
(br 184
(k 8 29 0xc1524b31aa26e838a116e2fc234cb31257cd595b23e48c524c50bea926146b8a4a1623433ca10ca3153b0d725e30c889910c532c42d1308a5ecaf8b7246ac89b92f5943226297714a33cac92320a2846b8cb4cc8b8268858a49365ca5229a7184bcab96656c8890714a48d1916723e314adb2a0ca232cea6a1962cc528b933a30426d1325e53c13b1451111a44cca94f2be464659350ea4a4ac99d14a0ca6a8c130c434b110d35c314e309b9864d4508869aa48c71a3609b44ccf0cf41d310ada364cc5590518635c4691926a4a44d46511945c85a82126182ac8c9a6a6849d97730a30e98885a520c329c5f0911a4464a524629e678678c34cc2cca4972266594093674a54a4ac93532c465170c3504e9)
(br 136
(k 7 23 0x8c8c55b49b8971823546491f27621a192644d99413145b92f13146421eb6af6304c30c542c528ac9d233c918a695941c05959cc531e33ca99731122fc7493721a4bd7d16d19e47caf8bf21a4944c94f2d663cbe8e92a6898628439376444c8a512224cca89b192234329c629e1c6beb1226eb2935)
(br 152
(k 7 23 0xb317e8392f2462c426cd72665345c94f14e16e8f88392f32a534c38ab266648a0a56464464e90c93147186291916e292979590f22346a8e930c5b424a2e99d1622946088d1d26184699e24a508d51924649ea260523044e8b918a4943c853942464a793d4343a535)
(br 160
(k 8 31 0x19622e5b81cc9198f2f6534c51822c41bcb9063b2e5ac314c316618d0f10f12e3e88792333c35c8f0c529c314bf0c532c216bea6a4a453c8799127a5dc918cb2dc35d3b0ad8cb30d170cb2468fa4a1966482dc678c7102928cb14a324a99332842dd050b6a3649462935292958ab82e55b17e304b69912464a4bb92b49519065a3e6a85654914f2be2fcb30bd49432c4ac9d96e5bc2aace47c298659ae48c324c50c523427c9195317a314528c929a5b49d8cf42c49491a328388c8b91232cc2cc8c98632ce9)
(br 166
(k 4 11 0x304ac8e331226c6290727a1c464905)
(k 8 30 0x594ac8b93b2354ca98920a13b25e47cb71c65086aafa4cc8b85ad0742c0b3284cf1c630c9e832a262b25e8710f242c42cb110b5f525041c5899d2f645c62b22928b92ae46c2568b8a51aa26c9b9132848590512535ca48899256643893b27a47d6d14914f41c528a49c65f48d1a113b5f50d0b114240805b92287a4a46c8bb224349e8a51025f4719654a4162858c53a4322b29b93526245e94925648c8290b2fe204ad891a0e29248d2f2ae3a51912b0cb2569295f0e22349192f18a18a719891d26548f90d2762da9e83145eb42614d182932a1f45f8d516e16e464468c5084685252264f41f49913d324134b10b718a464928c96444f5890bea1641d5913d1c6918a99074ad490c2a4a53c3899d2be5ecb391f2466249e8ac96532a33c4c95f1d2c888d21a4edd119145c2fa5c85109a4ac388c932a2fcb290511a25e8c8539d247c719893a2949823126742257d09a464b293d35238d35)))))))
(br 137
(k 8 28 0xca4a1a48d95508cb225e891ae258441cc91ce3542f4e905ca52d6885b2a2aa888928d690b0d246c659561f4d48b91ce1c46294314a5c4b288897a3a4a495a23413642ca490f16633cbc88893548c73a4a14a46965085a4ab089aab624a83afa0b10859624eab21c44a4bd32239c528d51922aa8c97118a23474b0a1192ca3a4ca97a2346a89d222e686b44d95a584a485d2864a4368a10fa2346a8c92f24653105ed2513159c8da22294c2937192584b8860a16464a18d52a64aca49651ceb686293113148c2629490724a28468a3233c8b9612da39d3d15514318a24cb59932be5f44da225844c89ba1645c4dd652b64f4a48a121e39d0d)
(br 107
(k 8 38 0x1591411e45986d2329288ca661342f53b2aca98bea921f4bb9430679491662f52533a53cbb96d276878589a2554529650652329a97116d17a608564bea4a9b833cb126a508564c28a12aa9285ea9253443cd12ca5c4ad12f41d0b0aca9a2e4588b19192f4a98859415f4282aca92322aa8a52ca4ecb8a461729e8cb1c619e9591f11a09b0cf4ad4117224c9789e949464745352e21c49184e94916d58468b3a2e24adad16d5f42824da9a29aac8b691a82848d352329886084954942d0d)
(br 97
(br 134
(k 7 30 0x27a20a2868593710b554a393317e4f43da524ec4a5251256845556d16353429e9493b2c24f44c8891665b5851055245255b0539a2674a496124a53c9e9852be3048792f16213659919172988828b31294ec9899611b22e2dcd08cb286b695f23e5ac4456325e5e4ce9251025f4a790b2c256cc290f1725949e919292628e7)
(k 8 35 0xc150d1914e2fc6593d031465b6e1ac3e85f26a63c28662ac65bc9794f0e229a879194945288798242d1711927a305490a78a542c8ba6612f22e6899e2522b285a6e196167316a68cf5853b0a0a1e554ac9290c550cd09712769185252529e4eca99712365551f0c926a5353111a39c6a89e841a322cce9026ebe93a2ac678c1246928b6a3e354528599592f4a99710688cf1123249d14a2685f5591745f5291312344ec6dd2522e48c259291322f69b8caa362c6598174bf1950e62dc2694121e26cb08950d2628c90ae2ac28e9b9412c22c45b8c125231d2519e98a9a2ce858928c111a29467977262a79352323a44dd65444464689292fa2244648b9432ee9e8a097a4d48894d276234aca0a1110c547c3797f534528bd2464a4a495f0fa4f4e3))
(k 8 30 0xc136c5e95312646c638b116e2ac415292624d4688bf28633c95852a5e15636d2319239c29465a2e2464a48d8c51322f46d90514a5988390d42c16e9d92914e51c21a9493d2cc2c537105252534d50b72ac958a6a2e282ac8869071969288297a12523e4d9b60ab5045098a11f20e5649d89b2a6314cb10742c5c4bd162141414559aa4dc5392e0c7504c8955292354b297131e5fc8f93d252918869492fc739312e447c4c50716e7188b90b26a41c9d9d215a16e4347188d4c4c495f2865c41224349795310e4ec6a88d4c45591b2aab69411b60bf494bd0ab11f2462d68d9363442ace314aa688dafa26e858928d6a6236c878bd2fa45cb8a9e136948a6a6a037a9a9899259482a22094a1643c8f9371414949596b31254ca39552e4658bf30a48c5551126a2929e84599236d19))))))
(br 57
(br 133
(k 7 33 0xc10790ac922559410e223cb31061bc3042f8810e250c8288f2c626c638bd27c524ac9621869482acc54446a84351d0c10de8c96e234464ad06ba326886b88ea4a23cbc9670c55048b92928623468a9a15b49435d191ec564464d748c48c8299e24a4dc8691915a53c88a0e24a2646890721a3545b94213641d3b11d232554948a115a4eca50c7092966678d544c44c30cc532433ce91432926e8e7)
(br 140
(k 7 22 0x6088289e982619611136149295b17a3a462889a4625e674b311723456844a1a41c3a53107494f5b46887d28647c979072c21d2928c920a48ca09294444449b044d354447485ea521828b8b6b1261432d4924641483874a7a16641c88a4a5051d12301ca0a304c330a44c9890735c5b4db)
(br 98
(k 7 36 0x13108691d2766245e971144ca9790ca47c29c558b74c44dd6518e888b91ae38c658e913144c9584453124a918748f258430d4914d4f42b2559311d2584719ba55462430d4329e35cac9712926149e92b2362e4b28cb2bea082ad1311a684a691b246524a09314d42fd070b722230c44535324262719421726d8e7)
(k 8 28 0xc326a45c9192b276474262889290b297ec88e917235ca490d1c4aa86f14232c838499ba38c2aa92956252a088e99239c30c7191d27682865822255a1a988a11ce33c4350528222239cd111148c8385895a2f45b4e90b6956434dd15538c444a09311c69a91a1ce6d85590511e29c9594115a2e48f88d22219e838bd0444bd44cbf1c611b474dd0a51562fca121a0ab11329c838a125632ca197e33c918e33544dc959b639c9b04353324a2b4aa8b92564f4bf0ac9968b8acab652430d411423247386589d90d345051052946786251d21a45cdd02ad6d44450925196554678e723e3753111f20a186888dd17a9188d8c92b23445693124a1a2918a129e8388e9c62b22e4919492c621a988cf20e2b46592f14a284828e312b374648e750c30c6089914a21a5c8ad10d34465891a2e1963794125e2c25c4b195911d4a488a0a136508e311d324738144cb222558bd11b3755f1114d4b7))))
(br 72
(br 45
(k 8 29 0x57d0526e4f48f929112314415230f62cc9893505f9234ed111314645288399e3a4464db13132c7191719222e4345b868a32232648a7a6e224434c114a42c9188697235457c4ec9f1aa44491a0a22229a465051922ac6a9592169784651732c444e919e21a988e330c29a82886a3233c9194109341c9588f92319e598710c3314988e31966b855855a6a46c6a9071061c48f95f28631445cbf2ca216869371d218a4d49ba223245b4618cb1174f4918ad21635d1944c3048c9772e216e52855a626843254d17a19626d070cb2e4588559aa1567484f91f11e4bc8387d2222f5370ab42c32ca090b106234838e91926782dcc311146c868c125633c6a8cb1721945888c89d96e314c92fc41c859131d233d2311338c29c9493711a224558c30c143471a0a8e8e70e721a38cdd)
(br 39
(k 8 29 0x2220f6869070618a512e27c438bd234508cf20a2cc6595636c718688e316691888a261862fc6a8ab13d2f4509351112b4658e30ab36c9b0db2e44349a9ae39c41444992262504dd050a6a39c8394122e645251250d54345085e8c617a9b8b920a20a38cd729e3742849a8dd196584888e236c73a861961aa26c8e9051052cd0d0e23247392311d166284a188ea4a4c486a0e0d10e28bb1215a21a5fa22262719352dc41c29a4d96e24a9191714e2b42dcc926e31c508cb17235c6e8e91b639cc516d14a614aa90733a3245e8609111175b4838c92825245ea3a2841962fd1d1922f430c711a22226288b942898898c30414449b1312b42f44749888130c9797220e828468a535c6da32162414528c91aa45c918a497a2d6a685ea4a1828e8cf12523a415350d55e42b286ae217a46541061966494aa92319e2945e94d2764752912921a4dcaf90725e23c638cf0de4ec46a2239c2ace911d3750b)
(br 33
(k 8 24 0x8284da1620a45cab2a61dc9589f0b92cc58937088a625f8599d21412e4db13146442c8899e29426ce319218a2fc5c8d104b8b74352f13345c9e8559d20de65865a3e2526a88591948c2e497a0a23e12e628cb14a42c74a7633c3547493d2aa465311922be719861055042853515a4f4718cb06f2328385e8e24c4628bf21a6b8888648c3464748a78b919e9288f8b148c15a8c94221686a261720ab4643889b2b26188c96e42c2e43a4515f4a688d0b741c2928c8bd16e6288ca8233c18a5b91319e6488f8cf48c2cc2cd1118248c6794d0c514430d311620c34348d20e22241c46919504bf10d20e48c9488d0fa4dc9589f14947c67a0a24a71a3a39c44c559051c6434dd)
(br 27
(k 8 23 0x1aa16e3152320c4385c9561024d8710d115632c918cf1ae468a19912229b8898e919635c9593d2b2524988b14d42fc8b8ab5044944948318a434468a0a22838928e32844a49a90d55427c378a692335c628e91a2858264c5113444c915524a4d445d3d20e504648a113129445c8d21a24a41c9188ba824c4888529d28e8d74645c48e9592321668389317a3243789f25e294558cf10d2924f4a091f246464d710d4a46a859a2238d0511d216414869ba1726d8e7)
(br 75
(br 109
(k 1 1 0x6d)
(br 48
(k 8 23 0xc31d2474868d526a3142acc90d14142cd110c529c678dd0c52fc3146b8bf06f30c8d1ce38c0fa5e86798639c8393617e1d46a8c91c40fa8e8829862cc478631192ac445311c65b85f8ab16210d314c31d24146a84d99e1c427c6b8bf234314618e90762b4a690d20e354cb0b31d2318e704b2161865c8d52562cc478631565b88992520a444e303430c5050b1193a4868dd142414414d12223549a8c908d2fc678858cf1864d8618b3196628658b915a2cc710b913e142598ab18c7384d8b310e4ac558cb0de5b88889924a7180e18a2e4688dd15624a2f4d71d24342ad050dd45c5385997e16e2fc628991aa3a46b98639c5349895b0d54346790732c44c8291138c1f)
(k 7 32 0x32214aa0886aaa0e4c486b8a22163185e98a4d444d3110d4443888d142324738dd0d11ae29c468dd414162318713a42dc598d11564c4539051ae8c80ed4f24a7184dc648bd14a28483a8646495837a162b4a78e919e3742ccc50b327c3b88f0d616e5f85b87629c44c679560721ac239ae39c2e46a8c30d54346299622e388314cb1d22ac5886597e468688bd15614c1dcc314e3543e8e71964d8a792538c1f)))
(k 8 24 0x226434ab10b0fca189b19e27ca791f1a217c4788c9421c44648899231423e5e97e1d24747191a11935c2cd1d26a36c71a0a1c62645e8ad1b62c4528899421429d92f10e13233c53956106464d70b31562f46a9171b633c71a0a13621a469352865044494f19e4c4929131d238c29cab30c4c4468ab27c44c4191e18638cc90a12e43546497e0f8628a110b464618ad21a4dc6d8b117a1ae09a858c311318c4f89b19e2dcab11923c2ac86a761aa5f8838bf1c6648588bf2e42e4688d70a138d050c513229c5690d1424dc6b8b117a14e2dc508bd19e36d050b144c36ca0a9e1261bc5988314e26c318b713e3a4898cf2ac166918a12e4464828db166478838e33242f46a97e0f8c218244c4348583e47c9e94315a6e8e7))))))
(br 177
(br 99
(br 27
(k 6 18 0x23a55862a1a45caf9410a141c5b86189b26e888958afab230c718a09ae45c9aa0a1424d4888e226aa184949b2fc30c5f99216e6e8919051294346e9172863250b08b98644cb091114250444c6ba9e1869885ca1a8c8e7)
(br 45
(k 7 29 0x13122253c899052565849b8a3b465ac11a3256d524535292f2654be8b6911594435592aa2be9e888b1219239c6e8c3222a183e94d2da30d170a11b6a086da4a1362fc659170e321c528e711a35c828e94d441c8e9231074448b9431924d4284e315a2ac738dd2dc44c748cb166136888e321a36c7398a2464bc2ad2525245c898dd42c2344d51d0c135c8b8a52465c4b09292822b447c6d8d74f42e55b12328453d130c34c442c55a1a2fd19)
(br 15
(k 7 18 0x2be8e84da2239c30d1724632c7484d8c341450d411434947187191120a3a5350b913d344618a119238c558e71ba5b88e8ab22635c6e90d1ce628739b60b918c6e86b95644c8b8c342c30c918b8a3a2b4b396d0db53c648a7ab6284325130c34c4262d4a1a2fd19)
(k 8 27 0x14e21c4746190d2ac2ac9b0fa14e2f8a10cf0de898898c31ae344830d753c36c8291e2825c8828c323a3a4718a127c41cc90c91aa5f8e70a737442c6191d22e2e42f859a222468f82f92b20e47c6b89b2161bc30cb7166284658db46442c88a760de48d130831962cc9782f1b60de5b89328226c6b91f53c29c6d87d1aa3448f030cd12dc4690d11d42c9a8689414648ba0a2262ac828e933c474bf08e96630cc90ab09342cdd1ce1e8ac9052e22c28b9191075e4585251963a4474858d723245c6ea8229e4953109b16621d111b638c35c4150d1d233c718c91ce6185091920a1f49e90d1ba2fc739a22487388d0d126c6586f0e71f46186884d986828749132da8b8a1a82246928e30538a51c621d131ae3a535105186196a08c91ce2ac8b8dd2dc6d85b8ab17e3747398a246494898ad22e4a4a18c91ce3750b16d105344a787d21a29c8b88ea525044153d2263246d8bf46461))))
(br 75
(k 7 28 0x5645b52519229e8e8cf2524f48f8d50fa444989371ba1ae959131d20d72ccd110b43448c374cf45c5385e8c91665f93b0a0a3a232898e921a658aa94924a5644bd0b12f48c9d8a710d474464c51194d464842cd75044353d14324a4d48e9851ae9b81dd0d1192cccb19e22248c97a6221a2dc5897e17e21a659aa2227498639c30c828558ee27c958dd38c32cdb)
(br 45
(k 8 24 0x11d23e2fc9b8dd0bf41c54d2b14345c9188ba26136414cf16162447471094a1a888949d2286928e712538c234db0bf1962848b8e91b630c718e720a35d350b917e284738ab1594140ece311d4ac4152914137441d2526a45cb701bcc3494688c91962224d9131d2226718a3a6e2e45085fa1a35c2828e9ba36c7398a1d24ac9190721a32c22e5fa262e43445dd430fa2f45594114223c9591720e828bb92320e2fcc294326244c929ae36d190b924a1ae504a19864344bd3b14133c50d2909b4746e8e922639d0b)
(br 27
(k 8 27 0xbf4349192b23a2f456830d0d2224148d0bf2ac30c870a1294c48469d2286474cb15f35c26ce30bf2da898dd1ce20a6488993120a44471a6a17a6d88691725e1c4988dd24a2f46b8ab24636c8e8e72e44146e8c496d2628e891a220fa7185fa4a24a619350d145cb7091a222fe5589197e524898cb1d238c5085fa1a1726d8d711d3747398a17248c614bb9172464d4a78a523a4a4888b719e23cab192374898e91ce858b089aae24f45094129e43498861a2213167461883aca524c2a3a36d19)
(k 8 28 0x2464d8a1192294689611964bc949051ba23a4151915645c374b69052329586e8b942c20e8ea6223232ce909f14e8689188296e2ad1110b20a324558e921a45d3b1052323249d92925e4dc918d122647c868dd21c26e828678bf4948c95323e4ac898b319629c989ae1ae4348595f29e29e978499961262f8cf1d23542f4598951362e51f11f4dc1569b8a561420a5048e8c11d2314928a74647d11945c45cc908da1a5f98639c2ac6e905226718659251192e4db)))))
(br 27
(br 133
(k 6 21 0x41d1d2263a4a48b10b330c474a529a2529188d058a926b8a79a21ae48c6151925e4a4a18951a2a0886892a2270474889292584689415644953b088a4a6789a93b2464a48c92f22e355050c53246e8e7)
(br 140
(k 6 18 0x11d099a3a48c3e9292c2504b2a2232c5c9172aa2525844c4918c715a888b89612f4438cb1420bf48c9b0c323a4c4b944c30c98a1a11d30cd711d41445cdb)
(br 98
(k 7 34 0x17e1a2494ac9612aa5049e84f8bf12a26c3a87930a4f4aaa6257cc30f61864388f071a224c82ccc329c2fcaca2e17e3e8ad11331c2accb08fa6213a928e314e24a558cb2aa4f49596e13683848d1f20e46c8d05fa62204b09411a26b891972262509491110fa748ab8e326e2544e87113e5b4748a12c250cdd04c43497e4946891f30a56c4489928e618711724f48b9610f2524508dd4346d8e7)
(k 8 35 0xc31052348e8ad08d4c44354313511a91855a2653c648234a524a434a109d15a29c7108d226434d7022d131114d4aa94927a43450d1730c1d86b25646c53846956224444952be2f4478d51921112351d19611c508ad20e5f88890d17e0ea4e84c91d4146a867a0e1a2528829422b45c4bd0ab38c4148f99623a2828d9114d447cdb26c2845648e93b414378d515a2865f8db0bf2f4648fa23a5049785649b414748db2e47385590d1c62fc899ba22220a8d88e90d262658829564a4528475054ac47d430a5344508c91ce1054744c51148c44486a4a23ac4832cb945c2e48b834925444978990d1414658a51ce324c310521a57ca09333749a8988dd38cb7))))
(br 33
(br 98
(k 7 23 0x24a41cb71594448693b2ce4dc8f91919b10d564859864ac29d1706f44c2cc3b119222a188f8ab0509728b99614e32c7d0c3216374509ae2624ec10e88a3a2b45088ea0e35c899c636c738888b8986222a08bd26a1c430d372c232426d4309b41c2ad1725639cbf)
(k 8 30 0xa12948291110653ca18ad1ba41c868a70b68cb30c6486917a33c828ab26a4aca78e314222e528ad2863748391a2ee3e8db17239c2ac554c30fa3247390521a41c5c94f23e598d71132524145588d342222504b8889b0a8e861a462c2ad897aee2b44750d05fa3a435310bf53c6da3211d1825f8559aa264528a111d32c4750510e17e4f88da462b46789891323e68844ccf53c27cdd17721a53c56882a3a494d709f1aa35c568a7196838508b319630c9a9c636c739360869362e4324c320a5646ea660c3475170c31369185990e1968388891750c23a88a9e1922225590514f374659852a645c33d2520e186444738ab48c9a898a328d8988dd38c444a788294e14a55a765b892835d1d4cc9a92f2521ae13325e4d5192523449353cad86ba6e29ea18a199e45c6a85b83b986ac8c911a2b25086b95a20e1266ba76282528678af986898478cf156748689ba39d0b))
(br 75
(k 8 32 0x161494d73165346e90d1235649b93d0fa0c1a4a8593525e5cc9e8dd21a8e89ba7647c4652b10b44c688859d216e98889a523546485990b444374829111a26784994345c35ca70cf20e5048b87b1623244445c93524c4689f16e4344652b1aa4ecbf1591aa4ac929170be50c9a89914a324388c2a26232988cf11d23445cc514326c33cd732c13b45d2514d4c43795f13133c534c111115c3228fa3a594a489da7a26e9784a52f17e8688b97223e6595511d324314ab13b2b28288ba6a286614b092522e8c882891a326b832d05354474989d21ae24a5c89b19e50435c86a3a4ec74a1626248c2cd2513223e6095b1722ac5ac6f2be584858559d215686a26618e716b27618a8992914a4d4829431232dc47c8eb124ac478dd38c4ecdb)
(br 69
(k 8 33 0x9a84ea26618e320a254478a11d232c6e8718cb2b45384c5131d229c569051ba38cab10557c234d70bf13e28455a1a0e91966186594a35c828dd0fa5051d1b60bf246618d71425986b8c32462cc6e8e719243883861888a0a23cb3123294958d51c620a508cb14e374568db1ce4d88e93109b434b08e91074946d8b11565c8918cb12330c8b84b10e23a4ed0509da0a978c91ce2ac48cdd2dc13144c638b713229c478ad29e47ca6a221867192b2925844c47d22e11130d0d10d26c44cb910d494aa830c91a224f46592b172a082ccbf344474d70bf41c508db1ce628474a18cf20e8d93528223a9291725244c4948ea4618624a91a2223a528c91ba3a473a16262474444b7216554475851422b46489aab616e5c8869962269e88995b45c50cce93148c4f50714112344c889612f45dc8e94114141c989ae20e30c8ea0a36d19)
(br 99
(k 8 26 0x1c4c31ae2e4444bf0e9554a08a119239c50cdd20e0d7234234ab414226498a522221c3d8b315623a648c311d35c41c8ea0a20a86888a621ae65a3220a44ce30b936c23a83843a6e1ae8c92522623c648a115a39c6e873905276374cf12f28257c678dd1aa45cab0119ae14a4988f27d0b1190a510532d1d0e72e441d0b2464ec20a5c9061661a28f89f2161bcc308337430ce32dc21c6b9192624348887d28641c8f88f0be2e4598b719638c6d8e73144644942dc9f16f30c6a86194e8e8d12ee2b4559590d10b748d3110b20a41c6da6e1ae1ae8294a2fe47c558d50bc4c4a104f15636d4f0bd29e5c88890518653c5f22612544c8e99e12b47489853a1a6e88c9050fa44c4c4d119e2f4928531aa36c8f0c10890e26a9072461f4658a11663449297e39c9b)
(br 39
(br 133
(k 7 27 0xa523a6b87716e5dca79171aa5642dc8e93621aaf82991e1868989290533c20cc527619e2cc35c5121a44c3151125245c6a95618535c6f0b711930c8d092a3230c869050be48ca489f1122543788311a4ec898a524c2326ba6e186748a089aa32434a11922866e8e7)
(k 8 38 0x1430c32268e9172fc7484da1a1a20b326c4095311e51caa8991aa1bd1321a4bc8b8e918ca793b10d2c4568619721d25288709b4dc47c9da0a2866b88699620a434a10c338c13230cb596129a4d92512932caa92f14248c9590528245c718d72ac2fcdd0b936c738c904d891afa53d1322e36c7188893130caa9411922347390510535c48ce94d41112525f936434474cb25e1bc1984b14a21c444ab142324738a7a2e27a82824ccb4ec14e26c409413448e88da6239c649862862e6559ba4d44c46e9c65b844491a3a17e48d1325623a83888982226688e92925841565b8898d12866149e8e32c25548f9832be534c30ea988919ae1d25c8718bf3744d4a10bf08f986888dd26e868db1ce6285b51730a1a29494125e48cd090720a5dc29c619ae27a32d310c34344c4b7088ada23c6499d1964148b93d1d227a8396b30a2ce9494916d494a0a3a36d19))
(k 8 31 0x35c1ae12c3449b27c27ccf10e126a984f8de1ba4c94f0ad1dd0b0c6246988b907647c2b25590d19e958d50b745c3e855a261ba64814c9293617a5c8d72765f86a9130f620c8890724a50c9d8bd066538a98a68bd22650c8f95f26c26d2b25e1369186794a2c44d4831422828288297220e464d708997e6485b905434b311d22e142748d511d2dc5c82fa1a21a4648b8a71562cd051ae658bf88889b91d4c49e91f2fc47cd528245c2dd231110b6a269299e1373148d08d4bc35d0b0d55544f4c90773a4614b6898a1a42c48cd718544cad977464474a68919ae56467a0a618e710714d4449490522621c6b8990ee1bc2ccc30ab4949a9c6172464db)))))))))))))))),
(br 115
(k 1 0 0x0)
(br 109
(k 8 26 0x5284ad37304829170c1464a08990cb0d550c868ad2aa15a9b92d0468bba322199e29eb9893049a22988a791112a5f46089b26e5850f17325e9d95e54c355230af11a4e8ae93e09315a2824d99622ca989912a23c919560ab26c5098a19e2644e8ab2762946313b38c4bc2bc5595332c24ca529c4c44d85d0da274a087d18a5984bc8f2761eca992318a5e828a43d2f18225e388598a74c4a393b4dc2cccb0b34b429d4110f1ec82887a2e28a32d19088a6e43cd50cb20c4149694a26c54d2311138cc3)
(br 113
(br 131
(k 7 21 0xc616e918c11234443a88b14a1824749688912a4dc5690e1232dc3b9371029289293216e5ec928990ee18c45abe18a23e65a760d29f848cc52764945b94327e57c4893e2c427cb311d3241369d96b18a13c4593f53c27e5b93111d2341bd232864989892344c494d7)
(k 8 34 0x1869299648cb3953065936b586198a898495132644c43f11d26aa889f04aa4a3188d2825346a832d1d0cb1862ad311315045fd23060a3a32c9d9235ac30c9504dc713144c95d18c0a62acc51551f4a091f15a564498314c32fc588d518257c48a4a05ecad1aa27438a4a2353716f47453d7f2be2c42f94112548c8f8631664da2211128a4e898992544488811622645a8a51aa2b4c38c1156584b58a12924d49e96e055ada2624d8c903f57d1112518c9a8b723e5249ea5a23e504ac94f24624c9e8ad1964c4bb8d750c1965851309b2b44c88d23a50c4f8b329a3545ba521564a4928d525a50c6b94723c1252fe47c50a2648d6f1222b4ae8b10a23245289f0e2474c987d126564a09512524b44696b29a3545b9434fc2ac6b8b328253c528c911a354a18b723e32d2b06595e2c45992b16e12a918ab11235d05))
(br 101
(br 140
(br 103
(k 8 22 0x9b8c32de57cbb88ba5229e4dcaf25a51c23d1d094a3a50d2f15521c50cd70af23a2fc6b8c363c4d88b84ea869589b9294fc15e948ad3165bc5bd6d26e8782aa1449d43c5b93716f2bc5083995a1ae30d3f1294f424d1d11d6149692b11e515311311862628e89b09335ca292b0934144795625e4755303a94a1564e8651121c44a48891d0d635c474a511e5a88baa62221566193d292a88388c31bc2944e8733441bc6893616a50865d2922229e8e9a324a4ac4d94722e578204b51365f827438a5222e5ec9f9514445095a22e2ac2bcb53245ac949552da4c49f92b2a6126a88529d25e4438c923513)
(br 100
(k 7 20 0x18a53c4190710722e2fc5398316a62488849abe18a558511828e896ac250c3148e85f22e1a43881d4a124c46a2613a828978a38288a74c55312d2aca78430ab44c5f88995345c5ac8b895a5ea182dd5320c434b32bc47c415632264c444d5513d21a275291291314344493d43c0e451088a5a174c50c14dc25a1c9172ac28ac4a3a6182c8608e622e4a8ab1055844789d0c3444a5)
(br 131
(k 5 22 0x24c14aa99892925c4c18512d65744896527a4945c94f2dcc28444b747420d2d0b92cc5f913)
(br 97
(k 8 35 0x8e8474a88d1122b4977143294145312b62044a43150d2a6888ab25a9794527a2c2928a9b0a02ba22948b927a0a4b0a24d6b2a64451d44c4448f9432fc4b44351d11d47d3f1131656142bd1151c5dcc293f23a2fd410bb8bf27e8991d28a2dc82a6a10d144614b90a524c988aea2262c1268e9664f49a8ab2865850f12504e8c48e2b495b0f2544a08911a2254609052ba1225b88891a2949f96150c0bec498a2520e8528a254c11cb913d2528f91d02e51f3425dc4449295d4a54f18a54c9fa5e0ad98a92a8e2229689282c94ab6892a1e2525dcb09d20b94750d45c43c5f84089d24a2445c8a505611c6292f1d22884145122651452a864d537)
(k 8 37 0x5bc9b9ad0d256cc795f28645c878a2aca24436882a7a5dc2444ea5647c9294125e2a625e828829562528791f1224945a9374742ac8721a26e2ac8b88721e47c978c121a4751109312f58c41a9e13a2948f8c135c244b315a2d64bc8e9612e4388c513614145cb28d995f20a594c1a9e51c45d2f14f4ac20d8512f30a8e897aa62564d897a1a0a1a0a95aee12f474c2a1e05f1a22b4959350e62448788d2ee54d69222498a9ac613a444b32dc0d22d68ea2e2cd3f14312610614aa194715654c9f985126474b725630e89937172988ad8ad31229e9f9712f24d4a18b309344c929310a795e8893713635d2d04197254cbb9630be4c4bf)))))
(br 98
(br 164
(k 4 10 0x186c28a12622dc3e8c4a1e494958c1)
(br 100
(k 8 24 0x13121a29a889612de25e41c89a6e5ac44d550ab16e51ca692f11341c408a12c2574aca5a12d44d4f089a625645087b16e4ecb085311d4bd4515929a514b58792ee61489a2e07b23a4e8990de4dcb594d2862c25b98511141c4789fa2e204ae92d47c57447d1143c23a9d9472c645c2f94327e4dc2252f2b22840e8558a62049887721ea8841d514f413a8890725e2cca18ab11d1cd410b326e23a869134ac0af11d53d112aa514b49310f656495a264f535)
(br 131
(k 2 3 0x4b4398b5)
(br 149
(k 1 1 0x83)
(br 85
(k 7 23 0x8910d4bc4bc2754f11225eac86545c4fd1316b1254bd2d12523a584a392f1114349da6e10d474b914d32e222978c208144d3512f15143cd71252c222832e8eaa29e892aaa21e3c98611130d31043d112da9f87715e6141dac60891722543c89930c9b96605e2bc379552263988f)
(k 8 29 0x47411e418654444e88d13222ea98578b921e868b30e62c26142824e888a1e1d445d591222e48e94509a1ccae88eaa222296a4a23445c4fd2d2d626c45d1d17243d0d10f554494235452aa2229f891057544b2892a824b45ca8611749486a7a23e43c5850d4c43c98613130d351772d21d4a890d30a1ec9e888a3a26c4897117729c2d5310ae2225990f1728988689928414f29c4ed2f0212bd1122629a9a8750f20a29f8a79255545984bd1143c5ca6e18626432813f43413a5b902b79a703e54c2b8b595e0a2268a9aaa6189b4445c830d2521a8e8889af22e494cc96d2e22445787b30a898a2a6a032a225a88321a26c5c93f4dc47c5b8e63042226182fa2647cc29612825988b96d2824dd3d1372264fc5b87526a5043ca6211f444ad0832848710f28221e5a91325e4b4d7))))))
(br 91
(br 134
(k 8 34 0x9d8d529a9786b11e6146893d15a244508931562fc2223544786b10413c5327a284c90761862b64fd2545cb388b93b514274a291112f3242c287a62192bba8625208205aac26193b444b583ea4a1868b82f4bc6893d15a2848710f0c34a46490617f2aa5352f0a6b8a45d29292544bb8a130a3449e96717ea983664bd59111514c32ce4c4a9a5a22e0ac92d35456ae650d2f0c35344e9452e450c989552925dca99512da44496b261294c4c287911e5ac9e9251562b44e8a1172514b309f9aa3444c8b341c28a5dd2f41449498829931102264598c94a4a2a5620a4449b056a5e4b48393d17253420e88a764ac9493f47c4bc5cc978732ce54d3b27a2528b89b12547c9589f85a8d524a9d87311671cd986aad64ac488af20a26d07094902244b90d52762bc4d87309a2449589913f45c829421724784589921e21e6188f2cd1d)
(br 130
(k 7 17 0x2e4c31412cc418a147c4f51d12f24c5a47d1931162c2598d12aa83841c93186a48b193b69c23e4ac468991cc6f1075641060d130d1f11e4d5412d65448ea2e186295110a097153ca895b29a4f4345632da5248897734e56543)
(br 136
(k 7 25 0x20c4fd252ce0654942d487a765344689114a5dc6898624a279470c1a4ab9817cc34bc1d861992047ca696a244a395914caf10630c5291d54c1061cc7d14a43c20cb50734bc278651022644fd251a283822d0723a9682524fc7d1a22d2b392d0b22443588f19e53456a4a8b8132ce9672aa535251071a29886b0e22b49312d13a324b30069865145f843122294495310d124c5987311f26c6496125aa185689b2ac474e9)
(br 104
(k 5 24 0x30c6d2d2544269ad29a58c9a8652ba409452529287515a1f44d88d14a4c4a9907)
(br 201
(k 6 29 0x43c1c45c49e86933a59cad94f30e0d64ed6b1071d42948b35441c991664a4a691714d4ac5582f9d28e89b186262524af917156584bc94d23e2cc648c327a968cf26a554a18ad)
(k 8 33 0x45c1aaac84bd4f13a56c4f450d7d23e614d68872f2a082049d27aa28b0aba2b4504a105ca829f8e915d0b92b5510c31aa5142cada1411aa4f45596b5a53b13b2b24a54d45c355631661aa4bcb194327e2cc4a4c34c443d074942d4879531262ac5f8ad10e6788d14a26c64807d4c450aa6205071361cc4886517220e57d412b252454d6b13b53c21d250b9534618525071421ac2694511e234488a51d44c89f97127a6cd290b90d65045a93b29a23c8f9b313d54d17050ae253cbf98730a674c48712ea2649295b1535144795925e4a450487a6224ac782758c45ccf1172ac2d6a993f2924bcb99590d529e504ba8cf116988c329a5145588f25245cc914d24a2e52b0c92cc282458b32a6514b192b27e17ce947430c9d90f2622cc389531922fca28a51364753508b8579322a26a96719e9294925647c599432a65dc45d4511a3249a89b14a4c44ac599314752d))))))
(br 56
(br 116
(k 5 20 0x7a9685328a4c86f2d243d132564f49793118215e8b89317233c6a8a1)
(br 106
(k 7 25 0x26d3f11657c9ba764bc292445072d651cb096529a2b4aa9451724f496aa6142498a9a5227e618cf01ed1f222a98cf18629c498b9252829171054ac4c54305c93727627e83aa2222b68c925a26e989770b1986a388f8e623c41d5f058d5130d0f25617330d2f0ad24c2526192d22247d4322e86935)
(k 8 22 0x43444a0a26ca398619223d6d1a24ac488d71724c48391304351305d2764f50f26e5b46493125a618c28bf10e4f489a8e0c35445c88128e8292b15141c2d4618a9aa22e52f47428e3248996b256a8a2e1920c35b50d23a26c4e85f89b4c48b8869a211a83846abe2b5110c910d29a53c4492b25e41c88aa22fc988ad17227450926086a0a16b514a79131135dc2ba224f4c304452f4344451f30657ca793d1424148104a50d23e23c1d8a129e649222924f50f06491121e534c32d62845693f29e8b88888f13a284c293d15a5dc5f94f25a60c87a620ae4d88297235c95a8619216a5f92b27a284a69431a24b48b8ad20a9a84a51322e30c468991223045094927a474474d71262625683e89b2fccf)))
(br 131
(k 6 19 0x44aa63046b8a50ca44c444951a20f6568434d5544355891361164186493215e44ca282327a4ac2192d2be29441af608d2bc688469822e44c8c9414928b3)
(br 70
(k 8 32 0x254868888bf21e144a687b122564a091d09b2ac1dc9896a0d24e8591120be1dca730c4c4d710d23a4b44495f26250d131114d44446a8c123a1651708924c12286a921472225e4a191713a504879351495cc6a98653c8f8b51164c8a484e91f12223c399434c41aa9493123a2742d4948570f617eaf91710e88830c772541dc99434c90af11d4c4bc93529e26caa8d711252489a5623e4c44449d34413a6891316a1746089b11e15c5588722e0e66a8d7256528978ac91143495929282474a48619a282845d0533c30c6149895e26e4d444895304294d12862525a84ea562629788e92945ce9091131444ad)
(k 8 31 0x450948ab122618cf2da30457a4a2b430d3518320c44c75292284444d10d129433d3d1111aa1a252a5a186a08b5a3e2e40b54449a87530c528ad1065249e94131e534c196308899e24a354538c15bc5f8af0c347cb183b1569b898a1e186355514ec2b4888949565045c8a123e60c6aabe35c20487887a7a20ca686a8b525a8888f1ae17e24a8899e1aaa48a14742265587b26e294c18d723e3982b51108899e9b90f1ae47c5ca8612d35444ca88d11821643c92d12229c4089d94528e2b4969732c6b588f2da2bd110d52ac399430875dc4fd5f21e1aa3aa1a0c34dc0de4b4c347cb18810b922250ca50761dc5587328e33c9aa0a10644d2b)))))))
(br 97
(br 116
(k 7 26 0x1190890ee1945753f08e17cb197f2c25441c485a864646788c9a29b88c86aa165a85991d19e5dcc28d13125eca894726a504a28ab232948aa91a45c1ec17d4329c4dcaca5a4f42c53108ea7e26a9689ba86524b095109a95e8c931028a32af8688bd49446415ccf4a41449b86f2be26ab796a1660a65a8bd1293043d88314eaa89f97289842d5926e4d4b18d125a4648e9310e2978b7)
(br 106
(k 7 21 0x27688829a9d97e5642fd6326e1c44dd0b15627e172948650f623e8893628653a1a29aa284ed1121e12d230b6a3e21e919a71125fca7937126524ad8a70ee50d310b705ba1e6149490d1125aca79370c65244ed312fcad827a165fd1d11122e22c45c7b28a262aa8b711256ca49232821c48d053a6e9789e92d30282935)
(br 96
(br 107
(k 7 20 0x1294644a45ca3a54ca694125e1192e5051434dc48c8293624a9d88991a0a746450d1f1cc474a68b90e6194259191295850d16115b1269288313629e2984193e1064089b88150c2050f0954145288c90d2e414d3b08d2929a886ae212f49523053cb34951d04f44d0b)
(k 8 29 0x3e8bd5ac4085344c9e85c91105e95d464572e25042f53512a26c298810e645c97a1625e8284bd45049a228c92527a5248b88991112658c4644a8b550d2926212a64842d110de57cb29190ba3249890f23e2443888108e45c7d4340ea59956031a1aa19252c20fc9794126a33c8cafe04d9192cd13156564194bd2fa5048791720a14c8592f48c50c5c88ba5e5244d9452c6294a0894a7a56498935119494918b50ea5b8828b5858d432e519262324a71190b909a9293123e0fa3886325e2f43a8ab1254d45b8a71362951d10d16e9d828659aa24a4888a716e5149da9a2343d8444a1a32089414a29314349283aa9a2229b83e94d2e421aa8a760a5464928cf20a4d9351132fa1a44c93529a43482a7a28628686913234d1))
(br 91
(k 8 32 0x10d4bc414a09111924348594913623e2e52916a2fe96862ada25a4454550c47d4d21e18a1029688896a524948a0a322c5251194d458c2cca1a32918504629352a22be8697750cb196b292584b694d4f443c464a29111625988111f43447c97a9e25eb687b11f21a8b80692320a2e4b69366882b64bcb59a3286414cb98529e174a6a162e492a1a1ecbf94126a2d49191721eac8c2887a1624c8292d22e4f49788890f22e4bca99294651d097a224b4a28b90b321e4649ea469884948b96d1728f94925e61c85a762764a4a08ae94106925257c5f49488d0da62caf9715a53b27a8f99330a276688a79665dcb184451f5442d292ab24d45c48692943c4a4a291f2c68c97f12523ead8a189493b27a2751f2b66492d0a1a1e9894900fd1f5343e93f26a22294894a324f4af87512545c2f859d2558c28a92a765252304a54345c319752c24ec2e85b2e44ec5b511474bf)
(br 92
(k 1 0 0x0)
(br 76
(br 136
(k 8 27 0x6296a1a43b92d2161e43d86d0ca4a4314ab4941593151365ca8953085a4a9b8a2862a4ab085792f18a01f2cc9b8b115e2adaf1025e44f80a25994d27e859932ce1132cc8b2a2388928ab65c565c50650da4fc3491d22620c7704f966b0842c7118a2ac910b32243da1a0ab26e4bcc52c62268e92d0d2294a992928a9a83891a04b0b5a1a858ab05131487827d3727444d352ccb78b11252f41ec8d0f22956d0289251922f4b687914f44c6794121e8585b15e11c3d8a511a5bc7d10d10f15626ea792f3149a8890f6584a7085a4a918628b306d1b90663882bd372264e8348712465144705b1f42243298a14e2748d137116408cf03e9664f8aca1ea18a5096a269a9a20c54bc8993521620d3b)
(k 8 25 0x770712cc48c6a468cb132e19e3bab225ac29411022825849b8812f453d1d27616243c42d610f62462ccb525a2047106ba1627cb090f0572f42091f1021ec7d12910b2445593f5cd2522e216828829231ae4483d94e21a46824694a4a12cd10122978a722e43c4f94d16aac8814344488d00e52523e29d0d22ea28c923a4ec898c60388ab42d2520a29e18d130cf344468a722e5e4a692d4d40e29a9514f449444d511a258422653a2e5043b8a08a750c29cbd11d2cc9b8c90a78ab0ee20438a4a2e29b89296a4fc4191342cc5))
(br 61
(k 8 22 0x6292544c378a8a3e17e33c3e90659c9f815c4098f19e44d4527e5bd1709486544c8b89527e2328f96d54c1928985fa2e1bd0d08127450c8c93124a2868f89d58465d2f21e18a05fa3eaa9672d49193517a2c4205252624a49789d4ec11f2c44a5232fc5e85aa321bc6790f0ee4d89d889902474988194bf4341e5430b14a4379051924bc8789d10d464a70cf15e414878bf12a2743e93518a4649791f0468408da12a6289d5bc8c94e12d2c45f8c525e1f41f34450c5389d2762444ec8d18a3982bd6728622c8f87329444cab)
(k 8 27 0x28624a44caf13f1514344f89698a17c9897f306286a69050b521c05663d0b12292966059a7e8698f2fe5bc3793115e44c5322e33a8785ad4347c2cc44a4613a2bc8785f2464b4828650d22341dc953444b44e86d20a4d44a8d122e43c8f96f23a48c989620ee47c8c8494439bf2cc68a1a9788790b2464645783613720aa786f0c65346791721e47c9888724610d2544ea264744488d0b3314274830c52044f88688ba261dcb522c14c41a7621a43c3791d19e47c15c7d1224d821aa192928a21e4e8589666243e8b62043153b2a65bca704956f28e314b691925a584a2a262262993f17153ce195329a2264a53723e2445dc599451cc50ca9a6219e8e90f11318a24c218772a247c3995532646444d6b23a54c29a4622616c18a2da3e48c5ac9b26220d3b11915cbf))))))))
(br 133
(br 139
(k 5 27 0xa198353c328632a6478ad122294bb96310e44c8287b27e4d49693b11217c5085c9262543b8e9)
(br 107
(k 8 26 0xbd22c04e5689693717748c4e9192f427891af60bd2b49f22612f2f41580ee1588f0d614cad1eca789b1265585592a15a23ca096a24650a4a24a2b471059c910f223c0ac558e613c45a4a53c2f4a516a284389411025c88312f0a095650c4da4a284388832466289189f02e438962574a791914292926264468a518a20d072a620e2ac499232a64dc67a3a17a13250ca28b528e5342b53525a5248c8a11615044d959494b312520e15656a1a25e2244bcb919e8281669287b1265e8690e654c83857a262e4478810932344953709a8ca4c88321a13707327c8788f1231ec49a4a589051231bc26ca507b33cc1)
(k 8 35 0x1050434b317a1bd4f2ba5e464a322d4a095b14226c9689490d514a994d2b2354919352220c0aee56cbe96d23a5c8ad21e48c5a8b11423046a89f0ea264a69594942d42de1d525464475590de11d5050f2a64fc54d2326a4bc8685844448f22c2f51931e17c4185110e27ca995e62856cb911d4fd631254ec08e9052cc2687353cb92aa2b44188e88ea5a4785f32650c3796312f48c2853b01f4932461aa358c52824596b3462044e8a791e58c3147323a11e25aa182f30658c9186f2e42f8919361ec2e483142579530af16b2e49f054d412e53f41c2e453c830969724d93527654c3d8d50d5444a514f16a54c978c12b66e88e88f0bd16e5c8a50e61dc2cd672b658c839d217a2e5130e905b89129a4b43690d20a2c4b316a5c86f132166399631122b4528af12a4ec3b8dd2265589299e11923a4bc5088333c4886f3465e46a8c916a41c5c90525a4346285f10e4949d94f1362bd37)))
(br 157
(k 6 33 0x5fa2221a4948786b23a59d6b1421168396117a3745c8a506889d1ec3794f26e21c4887d21a3045e8a115a3745c860a0e29c2796714a22c9b1562651329a4bc494d718a4146a8b7)
(br 134
(k 6 25 0x1aa2d41428289915a584a68632a23145791316a5989b2f234492855a2e9591114e1362b43a91d24a1445c94d20e3545b96221c6b89f)
(br 130
(k 6 30 0x11f11d41cac88ca9e29ea189f0ea5b85b95923a53c238752a22244e895174438ab26a2d4578c92cc4c8630f63742322ccb70e2344c111a1724d8a729a4446a8cf)
(br 137
(k 8 34 0x12910e1a23a4af25615e9291d0748e65292d0ad4dc4a87494215c1a235c9327411a6b93713a4d4bd07d1bc1c49911e2accf11953c0c1344569610ba2545089911e474cf0e25a8748c624a50c888a126a474a796223a6e88ca0e2e4458a7094a86444568c129e2643987d111344464ab10e59833c5387b2b43988325622c1ec470cf474c9823a0e0e6608252888bd22c5394f16a15c929710ea33cb104591917214c839262f46311e5f81a21ecb11821625784e95a678dd11a24a8e8531162225a88717241c4786790714a2744586f10e2e45697a2cc538ab26c12315a33d19142498530c62c433cc106d17e2bc298a7162688dd0bd2e4c991d10e2944c88f1568b843c598a14648e97f0a61ac838870ba1ec378b51162549b89d1ba23c4c8ab3242fcc5)
(k 8 39 0xbd17e43cb326e47c538dd1a21432ccb91234d4408579323141ccc90bf4ac3d89b10e234528d522e2ac45c0e68b9722944995915a1c43e8a129221c6e85f26220ca190711d1ba65ca895f2924fcbb94724643cb696318210f2fe5c98b16657c2593f41caa8575074c441d452f25ac48c9915950c5a84ac8e9452e457a4a4d49688ba327491f08e8c52ccb789d2e6294409292c223d110888b3172839173444acbf03e883a3a554b5a8a244558b51422b4408a52522bc5c92b1ba344b09432e620c9b027a958832fa839664c4378b511624cb09430be51457992354b709b88790623d3123a10650cdd08348c5088722e2fc4d99e1aa2cd4f12318250cd7))))))))))),
(br 115
(k 1 0 0x0)
(br 109
(k 8 28 0x29a46c6092525e1824dd3b28a26a4ed2d0a118ca089a8cb4144d51913a18e1351dc6794a27c3053b0c121c5051912a55826c60a6223c4e8991c4304e309b14a5988c92d24a43c26cab2c253437847a224149d88c86354f21a97888a76256c1897ae62228288c9114b44652510d2764444ac9dac64d89294545ccb10f25e6789a867a329b8294a29250c653c9886f26e998889822668ca3e24c4c497a46232598e32bc2e248ca995f2b2999350f641cae9752362cc9287d28e4bca093b10e1d42e88113262826c47923122294ad1665e88c90708f2328f90d0cb45c18c5d2b24948d9512622b4414d517a1aa918b1a5e1026297209925a468711222cca89230c146446c8312a0ee6289f18e1bc5e85297238cc3)
(br 140
(br 137
(br 103
(k 7 21 0x32c928bf18e42c1b86f0a515632ca387112643c5f855a4a0f63e88d2a624a9195a0694944087911a2942b4bf0de4e8528ab18e2bc609232366481143d89323a54c469961ac6387111e1262acad0fa20cb390b45c2b4274b30f25e8494ad0ea204ae84699654c4952323a41c2b4c135c4942354f18254c2bcc7246748a889b18e45ca98b309b32c2b49d24a43c1ec751020c124c5989b2943784e95e2fcd1)
(k 8 31 0xcb23a4d42288d04a94e8891b0fa574c10ab274418559161966389898a2629182752350c50cad07b494b4811c568a12625dc8e8c12fd5b04698e2543a8910f61f43c88307e1b44593105398e4985f0659122746f11748c2f48f21e748d11720bf24c88a0e0a70c92bc558c732c2b82f8f614e31d0f0f216929e24c478c70f25dc459963793320e20c3e92315a3445c8bd294304888bd2a646c4e8a520e2b4479661820b30f664a661c44794710654c458a712646c838452ba4945c8d115a43c9190e17e23c538b914a2b4608b326c31c64a160ab42cd7))
(br 107
(k 7 22 0x27430ca708d27d051722bc5f8a11561669285e92617a9985e83ea46568608ad43446d2b08d17a8e81c45c8c1414cb11b43c989070bd0de3443449d15e32c42c5e98224c21e5989330c32d250cb1072cc8317e11d43c1c92311a13a8595667822ccf17229c4392b17e20c6586f0cb24c8f)
(br 142
(br 116
(k 6 19 0x45cc595320e2822dcc70c74acb79230e215664cb38a12a66094518f4dc4dd110af33c2848f04696e284448af2744dc1e4a715630cc50af0812941bcc318a48c9597a10733d0b)
(br 149
(k 5 16 0x1050ab1928b8648fa24cc885c8912da4d4a5065a5ea8865afe504988bd17e3144d923)
(br 101
(k 8 21 0xb712f47c8685989110d2044d956122449310c114a4685b8e226a2dc498ca3144dd110c718226c5389113a1c4988b321e194888760ab43d2511120c2622e4ab4b42dcc2a0e1312748397e26e4b4839532824a49792511a1943884199b2224e88f17e45ccf10508bab6978609264d4a093114741c9687117e494a11850a2294988491494340da50575284126389122222a8578a5133284c10a52223045d10217e2dc284af11e45c1b91a2226284c5112666148b9412d62444088918a2849d0c528ac484bd5341cc9)
(k 8 30 0x598bf186629352ba4a4c59372466144986098e24609f13a5f8770a61f4ca883306618c711e18a558870b326c31d0b0bf16d54c4188111a5c43693118e21c578c115630cb70a79372acb890f23e5ad6f0c324d1103045586f126224750e2174408bd15e4dc36a1631c918bf2e42cca10c91562bc299852ea1c44d89311e2fca714a0b331461a5e2ba82897a2e0c5192598830de22424c9b0ee2fc2cd1109d2042163246392d0de22cb726e23c9f1052bc4388d10b0f62bca514e8385151105ba1623c3d8c941c638af0c24bc3791712628a6188d1822accf0628c916e23c4d9050b342cc28a11262e53320e45d0d))))
(br 152
(br 92
(k 1 0 0x0)
(br 136
(k 8 23 0x2b412d0ad4d4cb166575770b31f4609411712ba46c5289f274b708392d2ce4d4a1966282574349964dc60868a36678b792d2be17e679560a79962acb72462daa0896aba25420c7494a3044f8289a246846cb726e4a4608ab2be2cc5f85285fa6648c9b99e1335c491167504a3850468a362bc9b95d28e9ab361660af4cccb182344538ab09b66d0d0b71410a529c3790d26e65a5e2be5ccc79553465e4a096f12641c8d862a3e59c32cbf18227c3e93724626659aa60c52744690d20e21c9685592627c29c4f85389a20c378c11262acae88d2dc50cc70fa26e33c3e97e13a9199212d2fca292f21e50c9a85299e1944b45d14105d6e44a8d10ca48d5d2ce1a23d829c559964b44d0932864b49191f1662fc3296e2523e8a19822ba7485794f31405d32d3511b2fcb69610a259c918dcaaa2ee43c97aba2ba46c7d1d230496b1a25e0c6a191b1a21269489b97e21c4a54f434c3)
(k 6 18 0x13519231a2c2c293725653c3246790d18230d5d0e95542953d13d46c3a4d10869962348d97e0cb17e4ac86a1e569450c34d5290c941c4d923)))
(br 162
(br 97
(k 8 28 0x29c299230539825b88297222e2e92d13a2f4304af1436e455899ac214e9289291115e3d88907b17f2a62543a8b728247caf8ab48c9684084d4d49e8bfa522e4bf1432beb58889612be49460863d115aca3966166234b591b27a868948c161417a1a260a229b8888bf25248cc904f94f2cc88a1603d95e8898a045d4324651cb69552ce5ac9b91b0722bc328871c5111372945590b33c286528a196d56c1a2468c593a51d332d646c5984a8ab1722245396d3426044996b41427561282112438a99174b42cd0d11714c45cc10baa529e835a6e252c2845ccf494cb10b0bd4dce9)
(k 8 33 0x33ca087b2be998af0de19e4786795a14c5093d26e2342dc9f1334d48f92512645c6489e9821352d68b83922257c9685327a51c559532e658c4b4c910e16916ea195b10e33ca09632e6584af1362cc4acad97f2866142865799220a4989118934625a5999e0cf4454f2aa22e5ca662be16e16eb0a2e4b51f11749415e828a194a9b8b7a0e6585688f8678765243798d2dc4698526a4ac499171929185590731a504b685ba0a57423ccf2221ec468c126a3250b021c3195e5b8a099662810b494b72e45286f1121ec468c9182246888cf2f419e1e49ba2248c20e1ca164ace90c110541c4f98314e4dc499171564ac4481565ca0a444b343448c50c3e8bd2a62ac9189319e8290b1d217a62867a0e27a64894a4a16e86a362822f46792321a444bf))
(br 145
(k 2 2 0x414b3)
(br 167
(br 141
(k 6 29 0x1491424f4b92ea15c4aad61bc13a5ca16234969370ee14a8888919224c444ab18a2b47485991e2525049b25633c50c8f92f1822b49292d256444cb1112fc2dd07)
(br 92
(k 6 23 0x32c508274a51665b8538fa24c578999364dc9592d0b32ac878b5a1a2f450c478c126e858858859823684f50522442cad065a0a30c4489b15a638948b315a928a48b313650ca891f15a4dc9293d25a838bf)
(k 8 26 0x648409960e24e8d109d33c468658cf2d65048f89325e5b432ca716643c108890ba5288898e1112cc97a6e27a5748292f0794b44684721a558678ab42c4ccbd0cb31429c9b85ea2e748678ab1922cc1f42526596f2c226c9b90b2ca3049a95533d9910b08c434890bf2f432ce91332168382d66590b1565845eb5e21a608b74141f45e89329c2f49aa8220a9580e2414cf20e4e87497a1d256861b5a1962a90d2561025745e98216650831a6099656cae90b21a2fc6288b23419e608e920e4dc958fa16606b33ccb20e4153d60466c33cc916e3a45594112d584498bbade2fcb38638e945c42d0d17a4ad6d0479062c222e9498f13a4dccb09d41c33d670a131c9586196622e4ac5b4553242dc45cc31424dc9992d08e20c45893216558bd294af)))
(k 6 20 0x16b0cb4bc60cb5a6e524a38a1a82064966658a51a22dc5c88f91b4f4ae886a1e94865a4a25e25e9ba6a196498ae91145c5750b17a0f632cc50af3a44a4bf))))))))
(br 130
(br 113
(k 6 18 0x1492c25b89d162324a11864a426c950b725a8d8a291220e6b830c710714f51d0b70921744c91b0ca274588911ae1f4a68bd0bd224a18a523428535)
(br 110
(k 5 23 0x1360e26087d2f25ac9786094e2751b24645c6388d9ae29e9d88f2665646790d26e47caf951)
(br 154
(k 4 12 0x4aca11a23045b94f2a24a48b8aa94d2948893b)
(br 131
(k 8 31 0x8e9231061c44a94f14e344a18d50a50bb96647cb18958fa4bcc18830de51c68859abe22c5654314123a8584d95921691830896a1648c9310d23e43c9e94d2829982994521e47c979234ecb7091a364bcb092b1266a9721662948584994e2c4aa90d24660891aa20a113a254608b12a2868a528618e9190f23e29c9595e10f2364ac998a52ccc914523a6788d047cd505d1c49595e3444e8a282844998e5cd1d0a12e624d2f0a51e4ac91b0af14a45859ca114a4e8a091f4acb711d33c23a284b72cc2366798209b116344388932921f45088f98e4bc8e8689663125789d2dca99720b74748689d19e46c49895182294af9926589d92f08d354a089129a564a189f19e24c14a658b1122969234444bc6794321e554ac91f0599a2918a12562e49e8cb116304d7)
(br 134
(k 8 30 0x11109919250ca28d51a226eac8b125ea692b14d42c948889451964bc3b8811063244689313e46c4789b12942c958d5162608a10949624acd711b0a12a265956286a48274b70c119285823625e5b8ca20ce19ad21e4c9812aa13450c4bd0b0d20da4c88b2c43a89496b23a17c8f9372aa604a88771161947d0910fa564a885d0aa1d49f09491b42c9505ad452b2a189f12a104858c62869e84749918265850cb72b24dc4f90b1ae4e84c95661825a5b911264a686328a43c9e8750fa54c3d94710e32c4789f0f2284d111112d0fa38841143344b598515632ca693d21e27c8e97914352450a661824d8618c128a47c8895510627c6b91d29a51c4d89513a578b6a565983a8ab1425243887d1aa5c81c51122e57c4e88711a524ac91b1021bc4991d276186858c91723545092b11e26c89)
(k 8 32 0x5c96e344cb13e5240792dc5095328e5b4d12b24bc274478a51a2244a389f2e44a96624c32c8d02e44e94a1eccb2922f49b0659728b822e14a8f9965249786d2dcc714523e4a4ac87111a524878b914d30caf15f2da4a45e8712929d8689432c623c638912da2f4a69415442cc2dcb94745245c91205b95d4a51f0658c31265dc5996329e5b4d125e50d4116d564448bd23a6086181725993b2dc4d8c113b534ad97728a0b71425fcb6a3e8e8932a651c2dcc932c0b73451f1922f48ea369e82866594d47c4d91b4dc2945c8af2ac186a1a4633c85830d1f0c142c5649494111a8d91d0c148c47ca117a162958b927a1122cc948b924642cab11b23cd711f1126a84d8639a25b44f8d50cb2dc9992317a24511))))))
(br 134
(br 110
(k 6 32 0x4c8b11021a4d491d4a4b72b23244489112a2744387718a5145595b0a7063264aca561629695f21e45c8f9370c12bc9d8a1a2635c42d2f)
(br 133
(k 7 31 0xb331c40917266544b289b14246c35d4d0e253c5b899a3a444a188f27644c35c62a0e0e25c84bcb31252b48896722650c47a520b915a27c4d98e9b8598d73443445b9261666085b90604493253c438af08935cab172344b586f2861c45b98612918e1dcc988d96e2de3698512659c29e59a865b48b92d2b6132ac98658c16699a3a1864489518544c474a10f64ec8399218644cd5)
(br 136
(k 8 27 0xc3166474578c111e50c4991723e41c16e558559362a24a8990b7474234c32863044791f32c15e65a6e3442acb108304f9361ec4e8b98be50ca383da5a8d9512524944784893108330c8d8952aa26296861a5211e3196616e186598fa0f64744da3e1569b8ad03196e658af0608c34c4d50c345c1366a91215e2764c49996b25a3444a8af32c9ba0e5f85b4ab0a61f48b93710e23ca8860814f4ed5f18e14c2d97e47cd52c61c49b95111e4d8469962745989928656c688c544c29e29e2fc65a620a65896e5e4ae96b22e4dc4c89500bd2f10e5993b15613e278b11062744bc5f05896eb684897e5342fc6f30c22ea18b117e57817e2ccb74c4b59172763043b8631622644a8af57c50c551120af32c4491a09995d4c46089526e6591d1325bcb58c72c653ca1a0e08d32d1306196e1315842dcb31161eca794e1d42449512d20e4c8890b32fc2fcab0632bc2fd13314c9)
(br 106
(k 8 27 0x17e32d311622544c89f10e53c5795658c8f8792760988b746cbf23e0f66587711e21c2fcaf0c21823e85b91614232ca713243d1d06597e63814e509966483c8c91c429cad91f12a2bc4c8ab18261832d31182a192d0958da23a5ac9295d1862565c88112a264458af0f26592d1822252f0aca7612a558990a22241f8a123e23c4186f09b32c8792d19221ca995b44c4c45f89f15658cb693b2b2544bc96b29e264ad8811422768391b11225e618c12342e42665c9431926183d96932ca788923644d17)
(k 8 27 0x544cb4754d0f616e25e534408b31621c51d132224ad8244588b3474a8956276b088e8988a79665b8992b62acb092f46c16e5fa8615e6095530c1565c8c14ac31455a6e2b2968a1226186196af8c711e4a4166988cb14d4a4b70999861543d9812d62644588f50c16350d73131236cba5e0cb2fc930b71264bcab25a1962528ea5601babe2669496e4b49b92b15e2244988d17ea783153151c14d4c4cb2de1f432d5f2d253c4c8ab5b457d45059894a626594f14d2529592d11246d5913114d5b4b595f29e5e4b88892925644c8659829d834699a86286658872c64acac8ab5840979750f620438aa61dc5989315e5388d18265a0e23650d130b725244c44a2e6489b)))))
(br 136
(br 135
(k 8 31 0x47c5789918a262262a191d13e31cb597725e23a918872526185b91e09197e1ecc32f46486199e2626a898ab20de528679372b2474928c541c26cad11d18a4d4b987b26e4bd3b17109d0d531cb788f4c4534c528250c4c44e9a223e949650c34943551d12951c0ad2dd254d42e24a53126a6787715f0ad1e441ccf2cc4c4568a511a3546291f59c29c5988f1362545696511a26452a6e2ba3543b88912a30c5993715a33ca19354bc314c932c494618a515e72c4789f24631c9a96724c196618cf16e2cc9195623a26e564ae98685828632c6795f1661b49187d34462a625348ea3614d2de4dc499773163453b54c4c46a51d2ba4a4919890c51a28392519e544858aea8654ce90a79868b8e3)
(br 100
(k 7 26 0x36a25e6299631c23a5396e48c4f95d15d282718c117a16e41c608c717a4689996216e4bc990e30e33148b09f0b732c930c513e6189a94a053aa68395d6741f4244c558432c8992a1c630c538af266254948cf2c246c6591350c4ec918e31862dc234a192f13a2bc628c30a741ccb131575550890c231cb994f2c25545292318233c4c95618a85917)
(br 95
(br 137
(k 7 30 0x3896250c4884a91a5c4ad8c10fa45c448cf1452f408d41c0884d2e229c2f8891c4589612b63043798f26a4c46791f11e2749b95a20c0e2678c129e54c458a99625989d9c611a2622b4469123046792322e2cc4a95603e95e304588cf13a20e37a4a26a9888d8b31825585329e31c4c57106331e538319164d8559531666281ec2e9622cc3e8c518232cd1)
(k 8 32 0x23c5e8952a655457a3e2344985b8af344679171aa23e9d83d8cf32c2d69191b26e2dce30589a245c5e8c523e2cc9b8e32aaa181431163893a16e62a3e23e3288115e10ca889892a4d424a1069885d2743e95512a7183885134450ccf1552624d46894d19e50d3704593ea086891a15e4485b95111a224679261a265847c65a6224c5894e08b344ac91d0fa224628a716e1e47b09891d2c22549a93a38c679aa18a0af1c51f14e1ecbd30c2bc678c32ac234658ab24a4747198218a2340fa8f85f27c3788327617a7185e8ba2622c8598c326e1749d88d1944947b098a3e4d8929821c66a88908929c588314c32549a8cf12616e6583da2e16e5592226e45c7195a19e056a6247496996262919712dca888d12350c4c4c515e34507))
(br 101
(k 7 29 0x44c264266678530c11224744e9374944c8a726c26cc712d3a4a985398a26e6184ca361374946312515a8b86a9174bc3a48d2ac389431a238c2bc4c96712631d0716614f41cb795f11e33c5389d26a4a49292f1661d241d1d14a1f4619171a250c8d8e32dc20e3446194f2348b91b25e584718b3a4aa091f)
(k 8 39 0xd142cc78c30559d238d332a629c928b30b34d4678598494cf0f2294588870d64c95308a22c3896f0be1bc4185328641c498838989567488f0fa29c608bd1aa34471a2605699e494459691264c45396f0fa23ca19771aa2f4608d144d290c7262314b494d10e3545e95f13e494538c31c63046790b4ec10738c8d16630c98a5e24a8b83453122633c59a3624a2cc3e95f2ba54c4791b1a245c978a2a0e50c678e35048f84c431d5f2862b6aa89938c4c49525e5fc9285b98616e13127c8f8ad2b2a189331e60c8395f34409b2dd3146c47456a160d144ccf0a2a0e44ce9042c6f1366295613120c57848a8630c3195108331441d5331e4bc8f82b43893133c8f8bd44c7189b2cd230e90c52ac608898c11a22cd4f0ad33c4789da4a4bc8f9070c738d37)))))
(br 116
(k 8 33 0x14f1569885f2b66249d96d142224608a894a16e6781bc50a1e27c5c93318c2353725e4aca28898c10f622517049a269185692319e4ec9894d17a9a848ca692b2b64dc4faa229c5e8a12da2dd2d20e0b6863a7a22431a1e2646a8c141c9792d22e0992dc3b88925e304969961429584194e0bc172838650be2f46092b11432cab13144c2b65b45e956494609410c14f4a49bb2629a865b1e15e23c8b9670be4ac5585b9964e85590f4dc2e49887b1aa44c4493717a3047110f33c2e4878cf48d1d0a110f48c8992d28a41c46a86063a3a899230fa2e44f84fa0e3045689109da0e304b731441c92a1646c2dc538c118a244579ba27a4dcc3)
(br 113
(k 7 37 0x5691aa895f2fa5949e94515d5d4b596d0ad2d68f8c50ba638d511e53c5e8cb12332422ca792f2664c51d1072644f4899822269b96108d53425e5789798a6e89891f50c16e6ea564d432d1b041caf28a46c4c96e544a793b1662546b8bd1824ac9aa8225e50cb0a5220e928898459254d4958bd2c25445994d26e5046295f23e0d518289893166474a894148c4f8b72865f8c3)
(br 146
(br 135
(k 8 27 0x8e8de44c3b89f18e2cc9b17e67832cb328e1a44f8bf1621ec56a6a19e3184fada2e415a6795f1724ac618992465e88f0ad13144cd50c31aa3c88989a9aaa1895a5e1a22b2318b915a8b8988932841326583d9364ac1422f53548c4a8ad08e899354459611022c4a09852565244a86a95e2a895a5e53c122568569321240b85d07e14c638bf0f6624b692f1426b86598645c5c95617332cad84ca3a504a192f18e27c475172fe13aa78689864ac4f52312323a22cad83d9968f833cd12cc5e96e0b12fc6a9510cb59cae9372664ac28495a5e8381665b90711e27c6582990626c578ab474638569ae0ec1868d9072fc898a12c24aca198a0b10650b12b4c288131c4e8af0ad2f4a187d1232842c4d10791c433c83172162479ae224b989f16e0d7504c507111d2dd4f12324c0d710e4e9a25f43e94d0de4745e88917223a629863550b)
(br 155
(k 5 16 0x99846ccf17a2bc5c96658c419431a21ae508c323e4ac988cb)
(br 94
(k 6 25 0x46c5689b049a462ac2b9472525b48d91719e53423cb32d2584a88ad18635cbf033c5697e35d131bc4c8b7282282628c1)
(br 98
(k 6 23 0x792dc568d10344b729e44c9b28461a16142a187711e29c30c5b966186979611412460f6508b914e53c5785f0e223c609ae47c839312a24ac658bf)
(br 133
(k 7 24 0x1721365b82ccd72864bca79450fa10e13a5897229e9d8910b72bc448438993048b93528416e8385f31e2245995f25e4eca79610ba1ec478c722c304cf09d2ce9482beac9a25dc298b90de2bc4486898261848cb72b42642ccb110e304a79512c22043d86f0f223c5c8c711624d1300fc6515a57ca39320ad0ad4bc4d84f0de44cc729e2748d84e8b10c7194b307b2bc31d1d08312a6189335c408599421625c8891822dcab0c711d2dcd5)
(br 80
(k 7 28 0x58c5f95911222c38a3a304a39233062644f85f861d3b13e2c46087718eaf92b11d60cb689926c4389e83188b13a5f9612ac44d2d1231968f80aa5f90744ca788f13e21cb091f2b4979173540bf41d9710e27c8d9313124cc918b113a5b4389132e420e8e96d25a2b4a793113627c388b123e4cc919135441c48b931306544979411322c44fa863446b8b3)
(k 8 27 0xc316e0ada82564534cb2362bd172aa2249888f12a3041d4658510c214511e1ec4fa3a1a4910e2584a88950a745c578b11826a8ad06a9869a813a6196e9482bc5c9962c4a78c150c41c46c9b182224998ad33c6b8588aa94313a2445384d143204a491d11e1d4b686f28e20c0f663d2316218ea388b26cb08cf354959172a28997e0838afa8a6794313646c5c8c148c2fd291131ec438838c620e9689f25632c8f8792cc246044a6a4744597e184d50ba09b33cad1675844095111d26429c6b056936598328239aa58835a2e898b70cb2e46b89f1865592f)))))))
(br 110
(k 6 36 0x59c59cbf46c5e98332a53c418790a61562fd312ea256918558f654c3b8a527a21c4f85b98e0c25784d99e43c9784d9ae14f4ac8b05b46b535330a0ace8b8710ab5ac4793723e29e8990b)
(br 131
(k 8 34 0x27c53818ca999d35429d3128e5ac4089926e13b3253d0a12824bd1f29e1424182625bb46878274ad97e21c54d1f25e20c9686aa1e60ca7abe2624689e94a09e9aa3e94f25a21cbe91b26e26d6d0ee0e26086a9126585b89b22c918524bf10e2951304989b22660cb692d1066588b29a4dc4c8a72564bc4f92331c26250460864a9e6588f24627c4f49933c2749592f14f2449b9313144b4d70c51825740419929192b0965b9372264c85091b0d25c46b94526e388679122fc3a88b13a26c529660a126cb10a4a4635c9d8c929e4dc6796d14a35449a160a60875045f84d0ee51c4192f32c858a527a116898c71ae1aaa7865ada2cc628a726e43cb9)
(k 7 29 0x1aa2ba32c9994f04f4cb524b39235ac3e91701312fc550c623cbbb0e234a38a54d4a7a362a64a55144ca68b70d52e44c4b117a1aa678c302fd3d0a61e4468650be4b432d312dc4c92b18248c588bd2928f82623369d97e4a4479471066a832d132e4679412a22dca69362261368d98a19651c48d1f26233c9596618a4d4a4867a3644c304bd256284d716d2629786b8c51866548b95d26a324919332761ec949412a23550b)))))))))))),
(br 109
(k 6 22 0xc709aa6257985276414a695310624c839231c62864d4a71232f42f4c308393623cb91352ac1024d8bd0812e45598a17220e1ed4518661491a32196678e7)
(br 115
(k 1 0 0x0)
(br 140
(br 162
(k 8 30 0x45ca512a20c2ccc51124d49b92b13e42c294b915617292865a3611a3256d0c52fc3253d1ae3a456c8e8a52ca4d430d111d2898529112b4324a111115f294d10ad99626c5594327a42c6ba0a1722cc4f4d117e46c568899d29188b8c32865544688f18e2cc918ab0fa2fc6b90b1d2678658ada222b50d11120a4f49295f28248ca189f16642c748578cb2e4234c515a19633c599422fc414d722683830c558cb0ba2fc3e85988d156568c54448693d17228531)
(k 8 34 0x5b49692b126254478888ae8c712646852a0a23c3c868a5a20c8b8890ca6592521648c3885296608d294c908d0a54c49191b41c4f89197e262538ab1313a441cb89411366749190b19262832d0521648c74925284344839174f44142dd0b2e44c44787b43405914260c108509726594a48c2950712942c142388830f259847956071324a71071743245597121a88862461ab62cc31d313141265b907246928194478b732c2cd2933c18e468cf3a51d065a221114c4c70c74d4b292304626c5f9172b40b332c4745c98651c9a94a27c5588f0b342c2e50717e314569ae03b2cc4188912a26cbb95b1021668d8d10cb2fc234ab16f45c5392318e35c478e911b284928618e942c5c85595a41d13))
(br 136
(br 137
(k 7 18 0x30c6286195e246748b32be38c254a18be98a262254b114e41c24cd121a0b591a498b126a45cad8c509a5685e8ad21a31c838510d22ac589660892acb085d0f21445388d21a3448390226a2b4a1a6e0de4d97e15a41c4088913629462899166658628b10e250c4d90b23c2b65dc6296632c469231c6294c9)
(k 8 36 0x8589884da0e468748d131c5590d0cb38c4791f0c74dc41c638e311e474448bd16647ca50e933c4bc4a9250b3314588bd26a45c9b89f2a650c6792305315a748a1a3615a294408652fa2c4d110e42c558e343c24c4d91711b48c678ab1c65f88d8932b21943887d246264488bd11233c4aa0a2a638c9d88123a4a43296111e2649289b1124d46289f28645c498bd0b742c3152316224a678a71072fc314ab0cb28641c9a91725a748879a216e50d1f1434144c50d0bf2ccaf04c8b0a1a658cf26a42cc90b31022fcbd92918e1e4499050952c42c50d0f621a5349199218e528bd15638c43459932246344559592764b49491d6242650b0994d46a8418b33a4c3))
(br 116
(k 7 22 0x21629e2dc48859a161665593b1071f489a1e2563185b99e23a42d370831c42649491a1625085093115a2f49595d25e53c3c88d216a1891a6a19e9689485c96e314969962461ec89a2e16e29c5688911a46caf9372262f4a19ba14d42cc3)
(br 86
(k 5 14 0x44c9d91715648c3553518a52448c89a1616e4d8b30bd35c6e8a5)
(br 130
(k 7 25 0x12b08335c8388e8a0a864f435d1f2a65549b8830e2264a488e99e14a618a199265861a461369a89691d28226c368bd2c22344a88908f284aa85d19e35c6187b132858aca1a2162c4538a13544dcab0ab2826e835cc30b737447c6153d172658ab21635486a52171224638cb0fa254e3)
(k 8 29 0xa133c5b82843699e4b4a687d0991a2838509969293d0cb3544946aa260b90de8789b2265e83897e24a8b841c1e4b30da1f42ad2d1174ac9a85d12a265412e244c508d110735c5f8cb3145045c92330c10b2f5070c544c9b86d162294948cf23444c32cc53244f454d1b2266e82f46b89f14a5055711a534588d11424bc8b8dd17e46c83a3e14a2345b9291252e44a8d108f2266e82b98a988918bd1864a49b891932374648bf1562be6a92511e23a4c48da6a18aa09c625a26c5b95d0ba19e5594d12d4dc9591f22618a8b9290cf1f49e8bd14a4c432cd517e30c648dd58444c8b90b1a25c4b0867a8253444d310cf35c9e885a5a11721633ca08d72624dd254a4528c311a3246e90750c1862cc264ab5645648da163445c88591e494588d517e0b319285859a86345290d54c442d071363750d)))))))),
(br 150
(br 109
(k 4 11 0x4148f90d1c624c8c8b317230c5e8e7)
(br 113
(k 4 14 0x4c43e94929e2928e91124a2c46b8bf1862cc9a8dd)
(br 97
(k 7 29 0x628ab11332c44d3b27a584af889a862c253cafab22f4589492821969484651133c46486a2e1664c8e7062a22918409311962cc9b9292825249e90d1ce5f832d1711d44d1f1111133153529a2622fcd511719e4c49d94d13e4cc979d223e464b710d132858418bf34453505)
(k 8 30 0x88875125264a98b10b34dc2b48d13727c464a50932043889497e3746281ec5f8894949485d1114dc9e9531ba2044c97a2e48f9170628f62549e8a529e4a49793729a2e46e95616642c4c9920b14446891f29a4d44c8a52522cc8c91e4ac41c4791147409f4948e91914a0cc9488f42cc79532ce4f48b9311ba47ca7892a565b827641c92a224d4bf354444444cf1ba2846a9d224a50c979171aa42c95a1a21643467a0a064a2e4bc54c55a224746ba32314a08559d218aa6847a6260c388464cf41c2b49911747c9286791d2661334450711154c948475332949896e19233c94864a265982351126c5c88b889a223a45291d3541ec898989d2524a092f17235c9591f50c2cc9da1a2663065cca1a564a45251d222434a9a0a658e7))))
(br 162
(br 109
(k 6 18 0x13522e504a69192224bc066535330a65bc47d3b2624bca1996142434ad1262cc71882972232445250d5132618e7)
(br 113
(k 6 16 0x314444ab17a2646a88891d2922acb71491c49e82d51d2c2508b5907504444bf0994d416eaa9494144c462a560fa948dd)
(br 97
(k 7 22 0xcb2ba434538d146473886a0a4ecb692f18a23aa684ca821a29a88e8cb2dc4353117e17e10e6283e89132c1bc63065a325b486862a622c45291a35219891852ada9d84349894d2ce474379964ecc11192da9a85547b5f4435590b3264314b709514a414629a20f65ea220921d4aa8c50be4eca692f16e8584690523a6a88988e851464e9)
(br 101
(k 7 27 0x5ad8519e8c9431195dc6895b2e2584a09591aa0d54a4a0889a3a9294d2762b2839371254bc4d8c18c92e2524608b3226629310294b71125055d26e16ebe94d0de1926289b2da192468b794322e22492a3229a55867a3a888888c92fc2ace9083a3e182464958c95b4464cf2b22328b85c8c12e28e88ca7a27aaf8838d55cc4dd4329a8285ccc11112ac4c94325e614a492520e4c50d)
(k 8 34 0x4951d15a5b4b088f12a28626c4448d44c9a9410d746444cc51072dc24ca720a0b724c448bf2522b4609724bc44494a6218f464439a215a5293d089a322668393b25e494ac9412fa4745889929e29c9e8bd29a7491f06890533d3711d16e464a11431d2284828b711a42cd509b23223274a56232445171054343a4dd10d32444c869312560c14ac9496d2264f4988a54644ad4d25e246928950b723a5c8998c742c44c9926e24a6b8d519e3a4ab1ce2860a52b44c8bd18e2842645a8bd14a4ccbf9350ba534979290655251d11315ccf1372fc628575192524f4959921134649298213231ce910b23c5c860a1a39cb3)))))
(br 174
(br 133
(k 6 23 0x33c4185998e24d2511d2c4688a52a650435d0509b11d41c52a322268885891e29e5b86ba1a2826484d98a39c4a4ac95516e4ecb191d226314c311318e29e5b9563542cc8c88f1aa2ace9)
(br 98
(k 6 18 0x2563244489f0cb11e748dd11d48c16e8ba4a41c32c509c60f630c478dd1721f4a190721a898619662f43a4ad11d08d30ca708d25449483865a3a4d8e7)
(br 91
(k 7 26 0x10f1ec4a4cf14a5349e9530a522ea78b932c33ce910527a4c49292f1022950717a1d22849908723e4948b9351024a44c8ab4ec4f82d4508b932c9b0cb2b4414d10991d21065689f1362ac828c90cb464688bd4444447489f23e41c4d8b950c1565c92648c2acdd07d30c1f4828dd123284e3)
(br 77
(k 7 21 0x14219e48d050b538c5e8a71723446e889a1a1ae5882f4cf1c6554868a149411a67a3218238c7d0cb50c33c8890721a5681c50727c2ac9a8a1098a669d9231c62f42f4b936c4a471966058a2251c3294f36e68c9a96528631c958cb44c839191665f8e7)
(k 8 27 0x16632c2f49a89f162388b91ba3242cd4f27626a959491ae0e2828e714909f4c468986196a08888d525241c409d22223a51d0508e750c879b61b6558a494129a1b698882a5644c678d70c91568e935117222748988648934446b95b0a2504a488917a50cbf0652b61968694d1d24a49a89a97e33cc316d1865048b8ad29424c6da4610d1aa2b46b88f126b69131420f65f94d246838949ba4688388b8cf0cf0eca19610a554ca086518e6589f03296a15cb30cb2844781c4cb12945ca196118e1f4499920fa4a44f8a128645d0d0c948c07114a678419829493524a4f43288f14248c869a208230c1966194a82823a65a2e4c49e98519d18c2844388926a23c6193d44c30d0d072324918932ac44448cc92fc4ac6587114e27c5990d11e6b84c4cf26a234ad8c10e248c448a12c22948394322e32c5f88f0cf31c8695a15a6d8559728c8ba96129a4bca092908d44482898a3a4f49290717a374e3)))))
(br 186
(br 133
(k 7 22 0x6b8ca41c4488f18e929111291ae8c8b90992ac264950d7314a68d50b929e50cb7046a5256856856a32534d108290735c648d54347385e8d118a534a183051323a3150d1564146a8b730c30c8e859a262dc464cf29a41ce9)
(br 98
(k 7 37 0x17e5342897d0ca5ac8b88f2ca53caa861a6a21a8f8d14443e9612865045b9072924644653d1ba3045688c88ca6a7492b10748c32c284ab4945c82acc31d22b4a497a24a4348c89f2464d8d705591110221c46a265f4838bd1ba718e7)
(br 91
(k 7 26 0x15a2624f456c92a2e5f4a488bab234456898898866a788b8a660c4c5430a554c7494d32c2847385f10e4644f8912e432c9e91f17a4cca18ad1a249482a0e25641c9312523a20a5593616a43c8f94915a3449a8c92524144f89b1262ad3b0e909b4948c8d12a62f449935444264529862625248791f0d66e895a46142374e3)
(br 140
(k 7 23 0xc332467831ccf41ca092b11a45c8289b15623a55450461a7a434a795b141444978c2ade41c53ccf0cf4c4a19960de414679a222e4c45597e0cf32cd70c11425046789b1564448ba460cb4452506095623c4889316a1a44a8b32227484a4cf098a52469ad2c623ca794924a5b49e90d26a568b907d09a2b4db)
(k 8 29 0x2223a41c4c31ae474719050e33748f9070dd1ce86830d0d1724c4a78891ae5ac9993723e294a08cf24a414cb03050d30c828e31ae41c4b1131c64146591f20e43473a5617e374ab08899612f22253d6d19e618899d2196a09172e22626b9890cb4a4b2897a8621a5089495a39c44cdd11141421ab68e95544348991f52450d231311ba71874898a2238c6e94320a2b5352343244951d17e2e46b8e319647c7490d1ce41cb310f24a32ca791117229e8b8e721a47cdb033d2520e5344f93d4748f92316a16a8887197a2924d50512a1963e8a717220a688678b52cc474dd1112fca18828cb43433cad0cb2224145c9b62221ba7196239c9b)))))
(br 192
(br 109
(k 4 12 0x5e89911a53c5c8a722e2cc234c32861728c8e7)
(br 113
(k 5 12 0x12514d4748988911a254948bf11f444225230b718a5e8dd)
(br 101
(k 8 25 0xbf4445a9862526488f10e2845589919e4144d882a56524a0882a7a2524f5171293a44c444ccf0ab26c6493d1d22cc6aa3a1aa5b4a391f15a4dc4391d21a43c5f8ab0de92860cd51022ac6490527645c4f54f0cf1944c898a8614a618b92a63a4b709e8ad0873545c9252dc898a51664dc86a0e11d534276a6a22524a08c10b74c4504989d223a92892a9e284c501db3a29c30d292aa3a4b0861a1a4442892f28234492888a862e4494d716145c27a63cc120e4c4929432c24454f1170cf35c898b35bc2a68895a2fd19)
(k 8 31 0x125089a4a5053529a18c4099e464688b918a374469171131ba5589f14a1ae5882cd1932441c8f09ea325f82d4b314e11a5f84d52522e4bca694126e5e91f192315111312865c4949592ca2543e96126e4bc8b94d27a5046791f23a2845c9aa0ad46424c678569064ac5e85311e3548d16a314534ab1ba748e70284479821ecc18990fa5849a8bd2da8b93129e1066e94314a17c8892312b26c6893b23e41cb71431ba17e558d71922b44f8c523239d0d0dd4143444194323254c899370bd33c2266796623424a59a3a18e5582d5134a41946391d1252f44dcb317223c5284a4992acd70b908f4a423cb7156748638d143473a1609ea1a564449312824d4304c714a39cb311a20448cbf05aa1a4749a8a711a54c918814bc9d88890d27a524d11352766288993216a7489894d2465580872ccc128e8989f0ae4142650b06f2166888d167314344810d114c42d3b09912c558bf4dc314b70bf354c3))))
(br 210
(br 171
(k 8 29 0x609362f4d724629c5c9170c6136638711aa18e748dd1922da20e4d94927a54c8b8c9232674bf05e93635c530c7092a528993d21a4148f91919e344528a119229c6e8f613662824d4f1d25b84d94f1ae33c9890d1923745f8d62da2dc8285ba329585b8bf0c9464868d526a41453d0b14a2646e8419d217e9b8929ae2166795621641c8891f28e34462913126216444c717e48c1d8a50bf23c4f8509d223a868b92cc1ac2d4e90e21ec5f889a3e1d2638749322dc31cd11aa414c31831774cc98898a864bca993727635c4684c4d5434525131661566188e8c33142345b9d21254f4305652aa0bab89412c20ea98855a1a2b5190c920a355071190b719e8e93665862852a62222839131ba718e709d94220aa088d21e38c6186524639cdb)
(br 96
(k 8 35 0x62a16928879d227c9d88d0b741c9893712544c9a91114e2c44c8a517a354648a699e2b48f8408b924a6884d4d51925f8878a12562fc9e9312466b8949ba2324445686b97a59850c8894d2fc598a71a24944c9491ae27d0d1ce1562f48891725e4d4498d129a4f48f8a72563750509316a2f4328751112544c8a508129cac91d0833a47390516e4ec6a88d1566188291114947412a8ca524ec3888926211aac894aaa071324868691725846b9492764c4618891052553d06391a4a47d0559863a464a9a2264c4748a757c194234a12642ad251052324f48687d252264469362b4629962263144a8a1222718918c3105284718b31052e4db)
(br 201
(k 8 29 0x50c25223cb31ae2e4b50de2164d89b9424c45286b96216a19e749261d22b51908998e9187492b2462568c96e18e8b88ca0a26a6a86aa1a23230a8688d26a4f4a693b2463545b8c53246e8888b32fc48c4c8d516e22e748dd20a4349b8a52161326b88999e5585f48ea0a324679112aa27a264ac9492aa94882ac22b4ad88b9d223e2dc95a9a18a4a488a4a0f6868a09aa25251cb311314f45d4308396e5c86791d35c4742b4638869aa889432322cd3132c738b084088ea1a8890508128657cac93153424ca18bf15c1ed3513e19656c244c52dc2058912921a4dc4b0b731c4449b8a74bc44444ccb264858e906591a48c829292c24d48c8899d21d24a89f14a42c4c92f2ac4a44351126a4bcad92317a2dc8590523a6a98609941c1f92911a1352ad1316e35c8289a98626a6a898a9a2c26e9c614a18e988b0a762e4918e31664646785298639cdb)
(br 21
(k 8 24 0x4d84791115a638b918a37441c9894d256494bf125264252679ae4bc4949e8b929a3749795620e50cd505e94318a2ccac98e3545c9351192845a8ab1ba748839191ba5b8598d515635c8ca1a39c828689250c92cc5084c9562e4568831d23547389793b14a5ba1614d27a3448296e1c4568899922044a8479122644748c94a21a23a6aab60ad23452abe20a4d8a9a2e22ea186496611a4a420d1928626c688951022b4cf32c2d4588c517a2324092318e196558a513e1664c865abe2329a89890d354444d1216156748b730c2d4628c316e1c4829351132846e9c61264d4a191f16638c6192323239cdb)
(k 8 34 0x8e9072221364092f0d720e48c4a94d27a4c43e8830a61745687b13e2941d8d12a63145f9662e444c494992ac4448f20a0b941c319172ce4a49e93125609f42cc51ba47cb70ab3542565b92928653c898892621066a87b1292cc8c8dd1567485f911166868e710d09923a8896b143106465371a22225648106514c748628e92ac4444090d1ac82874a160b5434d516e618889132924745dc9b2522347491f08d0ab445310cf4142953d09b11a29498ab62225683553143420c3551d27a262a988d08d4dc8691341c4c474907314294678949925987491124a4acc28288e94746190521a50c5f889a2e2b51932c246624b50bf1962ac6aa4a30c828991774f49a88f92550417e6289d92a88889a52718a19311c62865c8c30e34d4598cf23239cdb)))))
(br 133
(k 7 28 0x1660ea31c2e85718215a5099e1ec4788d29a5049d8b116e204558d50a12e44648e94f31450d05067a4a2c4828b69562cc569ae0d74742f4ad29a24c52a5215a49433d2929a6885988f11933ce90d7252182648d543473847474a260e23048c87527655455a1a294434d117a2348284096e354c3)
(br 98
(k 7 24 0x9e90d0c123e35c9b90d2e224661874a62374598a699214e83a3a29a56c839132462cd2511d26c504bd137053a1a196638c60c64f88f2b22f4234ab226262a785e95a2fc27c61ad610623c4f9663042cd2310d2c253c8c8bf25431c5f8b523244c9b444325550ab226304284b70b72f4618dd38c688e7)
(br 91
(k 6 20 0x5c8a12862ac4a4748535314442951d0d1194194ab0ad1d28b86793210f1b48397219e509962aa6485c8b514245c4d8d11262ac9aa7639c4ec32d1d41420c749ba2f43752311f1d23544c9860fa374e3)
(br 140
(k 7 26 0x9899b2de0ea25e479661224994126a48c3051713e02cada6594a10d444950cb222a1832ccf41c324a111121a6882ad1d246828839112da5f882865a5e50cd71555844d48ea4a23a748b68d126c14a6788391a19e8889f0ca5249288f27a434ad13d2da6d8b9)
(k 8 32 0x9a8254cb2d48b89914a2c4254bf17a48c3784a45f89319e4dc9a92b50c919922e49d8a19110b54c46b85eaaa192b6961172524711612227482d471474354a11ce1d26e8889c62ac50d0509a9421c45c8e70de6d898a0e097a1a31ca989520e15688996294588bd19e2846b92b1ce156828889262b44c4949d21566e86e94d45c2245f8a52f62b44089122e2c4a6971222c49411c62da6d86da4627630c738869b61965589320a48c6b8e31ba11274abe1823a4c49231c6aa86d8dd1c61c69185f97a2b46ba6a46838cab08e996414cf1722f4888d11ba19638d0717b1423747d0d112538c888b920e4988895a22286882a861c64f85a9661565f887887a2224a8f90536c4345596239c9b))))))))))),
(br 96
(br 162
(k 8 31 0x22688aba494838db23a32c85862a8238c7488c9ae232264b30d516e2328ba7a0c32356d0db19e9b86191129c234b10512162244786f22e35c598db1425688c8a516e2b4464d726e2e861a9a4345e8a78db24642c9d83f25e45c36c9f0de29c658a51863a4ab05b8a5464508db26e26c3488115a194a690d2e44648d9372b25348390b0c3434958509b60a12349d97d32c474ab17a8286a97e142474438bd16e27c9d8a514e38cc91ce23a46c8591312a2b4dd)
(br 192
(k 8 30 0x1051ba4d84699636c7484d9c64445984d8e3172414558e930c414888de2626886194120a4a4888d51c636d3510517232c9891d1422c46a8c91ba3a45994e1b626c710bd1b62e48e8e749436c89a2e162354648b31868685dd1314a30c8694f28214a648bf0db2e46b8dd1cea186186189522e53c8e8919422ad050ca1663e90d0c343c235110b329e504619922626786895a4946da3223245c88856c9b07620c7392f2c2564a48750e24944792b0ca2cc3e9171726890717a2646e8ab0c33a47196e23a2ac438db2262e4868bf1ae3747398a1ae30c4648d09b20e8e93b1133243787b29a39c8283e972166628599132ac6e85c850a4a3450d09945d0b)
(br 174
(br 177
(k 8 20 0x38855a2626c26cc30ab4ec658e91c61726d8868db1563747398a20e44ca191742c186859232562cc35ccb0c3444435312263246d8bf46444c27c9b1ae50c5c91917e2f5250c32461568995f20e0a6418b30c326c44d4311e23e166918631363d8558679362cd2b06b93117e8c91123e43489871286658619b6136718898589ae2ac6e8c323a8589190b1c639c749172562ac6e96e1c626c6d8b917e35c6e8e7314070e72222cc4450d11730c4453b1aa2468388b9d218635c8ca0a20e658889c636c50c899070b730c738dd1568585f90b13615a558e319636c5e8b94945b)
(k 8 24 0x23a718a190b44c8b8cb08d3a426d310ad444348d71623546d8504a50e92dc599860ba2523a972232868bd0cb0cb24c4d86ba164446a95925648c6d8bd41436c4f92f07e1bc618a519e3a4ab0d52fc474718c3324738859ba061a268c90d1aa11f30d1117a324738ab11337444cd70e214e2ace90bf2328388e8d717239d250d11ae828534a5136658619b62262c4529c616e16e8c8a111e2fc474c91ce5988b88e97226c6b8dd1ce628898930c91ce598ad18a2ac3789f25e4ec6e892852a32414d742ddb))
(br 186
(br 237
(k 7 20 0x3e88d222166438c30e23446b8b90b92fc738dd052996828a09051b64d48391116623a6586da8638c5f9362c61666490517e2266b8829721869886899e19e568db46433c6d8b917a39d2507d1863a48f86e91a21c2f87111e32c6d93b45c4ac30d050d13a4598991c65b86d8d71723743e8e7314294568618de534888c524a324558b31ba39d0b)
(k 8 23 0x2864647388d2463a450d250b9414345111132322cd2b13b1ae4c48f92513243489871286444cb1c61866d8a08d71a245c928ad1862ad0b0c324642c5e8dd20e2ac748991c645cb70b709b4c45c9131ba1f47398a2864bcb59372da252a49351ba1868c88ca7a0ad4d57911948c374979324ac464535114c438c5c8e926237453a3a22229cc50db27a38c8292b1d2584aa94953c53c53cc31ae2ac658dd17a3a471a821d22ac8993b1ba42c6da2e21a4745e8c50fa2fc56a4a09830c8d26a23e898cb1c636c4bd2b11f4a4344619411cea185989b48c30ca18c917e2b46da321b648c468e31bc26c8991929c53c828b31c636c658e2232234418a50e236d171071a217a618ab1ba2650b0830e7276688b3142374558e913238cb70bd10e38c6b8cb17236c5fa4a136216898b91ae1f4738db3145b))
(br 210
(br 177
(br 45
(k 7 29 0x20c07e5294238c6d8d51d21ec328b319239c26cbf0bf2ac26c6593217e5888f8bf1c632c2e83f25e3a43d94357c6e88c95a2f420a688c328232c748e32342f44c87b2be24c468e31bc4449894127a47c958cb23a464a70b30b330c538b91c4464468dd29a474af9a30e236c9da2e20e226688c31563744ca1610523a5c8b114a234a69171322f46e8ab1d238cb70b91a22ac5b8bf16638c658db4942e442c9b1961f4718d71ce36cc5)
(k 8 25 0x10723242c7484da224348286f07949448c830834ec3a45f8dd0c944c739051aa234348bd162264538a50b317a4149b0231bc931132168b82dc9b17e4346e8a52ac2f4829ae13d4144d95918a50c8f93124a44c8890d32c494e311736c1e48789509f294264b711a2c45e8b31d233c378ab19238c7398615f414888b31963a4718db14344c32c889131d22e4828ab1ba9488990d4ac535890d5192444a70db22630d172461a24146b8db17e38c748dd4d435c6191121a4c4284b90de1948b8bf1962ac6d8ad46426c839232262ac6194d22e8588e87d14a1a24d89891a38c748d51562f46e96e1aa33c588e31b62f45c8d749444c5989b19638c6d8e731413))
(br 42
(k 7 36 0x5990e42c838e31964642ea3a3a438869112264328bf1aa2c44f8950992945548d1a21aa8684d0b31962fcaa88f27a434738d51b61ec948811a23e8a08995341f4ad11d08d33c828e31b62fc9b0a51433246a8ad162314a70ad2f442c5e8e335c3a46586594a36d170a508e9925994d11a2f45b8e71622ac718e930c5348c9251d24343e8db17e39c569721ce2acdd)
(k 8 22 0x5242653d0e7314a1923276534535110e929248cbc93b56418c44d1d2323753515920a444868e92aa2948d0a7172388539431664447193b2b23a437935232948539352323553107d276444918e320e5b8bc89342c2e4828838d742c9593b156534658bd1d238d4110b0bd26c5b8d719633c6d8419c64645c8e749421c23ca18e924c6593b16e48c858db45c23442ca51ae44c6e90d1ce6884650b24636c6a91722229a6888ea0a2169d9591c63a429c589432d64445289b28e45c858792468988f8e3324678e709b2acc31491312349493510e2e4a08628ba5f4719130b11ce568948fa1c65e85e9ae0fa7481f4a515a8c8598a71324c46b86f17e2b4588ab1ce2f4a6a4a14e2b4628cb10526c6d8d71728682dc630b71c635c8d156414858a51ce20e38cc905d11a9a83e8a54646a86b97a2c45b46194e8e85589b37419)))
(br 177
(br 45
(k 8 27 0x9aa5e50c2cc559430ab504508b115a16626c9943c4642ac9b27c4643f0872be4d4358b3106264a1a9e1368f84d99e13630c528c91ce3743a8bd17c0fc5089b19e17c7d1192fc20a6b8e91ba32c7191a17244c6d8d71ce32c8f08c8c6344468e31bc3748f92f1964aca098926a4748c94e142166618a7172388a18e92c236c8c91d45c41c8988e9862ac4ca161861c45c84d94a2cc588a117a264558dd1d238cb70bf23a2cc858cb17235c718db4942224d8a112a4c4898b915a29c6b87d1ce36cc5)
(k 8 23 0x20a19e958529561664c8d727620e858558de2168b85990623e888839171ba2fc8fa4614a6585c9b623a718a492921a444b093123242d1313d2323a4898e721a688448c29ae42cac91d2221bc918b319239c5e8ab1d236c719860cb474859132462e4a18bf2324c46ba4a11d46c8988ea3239c2fd3b2463a4235050829865649892b26a44ca691d17a33c5f94326c2b4688a51868886aa4a21a474ac94f26244c3894332c284e30b936c344899071324942f4c315645d0b13111930c598b109b29442d3b22e194958e917a264558e31ba5b8558b30b726c658d71c61f46d8e731407))
(k 8 21 0x8d294688b11d22ac5f8559ba2f45689a8e72cc414659ae2e44ac598d71ba38c1ba8ea262be8f852a6220a4786ea9e33c4c4db17e4d85f91d1ba284838c912950c658d51d25383e8c315627c528b911a4749da2e21a4445089ba0a2da6491729e33c568db464344748e7142186828bd1322ac26cdd1c65b88e8d721a4a4475191ba2ac41c26c8f44c8ba160b942c5b8db2aa38ca191917e4c46b8e749426c559131313747491927a45c5690d19635c3e8e31b639cc5)))))))
(br 72
(br 186
(k 8 30 0x1430994d49496528a14a568369861f436d0d16253430d7d17a196142a1aaa0fa2f4a2a8214229a98ab22322ac65a3a1a29d8d70714142b45897215a414839431aa23d0b061883a2650cb315627c5894d17a2945093b1aa4d4719922325f8e710d3743547484c9562845288695a21c3a4cb17a41414a8c9314442b50b0c327c7191a2362b446cdd1b6444718b320e254688b914223c5f8cb1ce4d85990715a2846a91728a4ec41d410b32944d88fa4630c20cb921611930d050a138c41cc91ce22e3a4889562f4b7053a224944f51921a2846b8bf1ba39cc5)
(br 162
(br 110
(k 2 2 0x50c99)
(br 115
(k 1 0 0x0)
(br 141
(br 219
(k 8 21 0xab08d2b49b8cf0fa5349193d2822f43a51d23e19e38c6a87b41415a5091e1aa444bf1131c66484f8a120e4bca78cf2262762f88c8ca20e919171a22324191f0d10f6264888d54142848291e22e5f85b8e3325631111072845f93522642c2850d16d554a18b693522242d370e33244ac718bd23a23486a0a17e28486a3220e53c8f8c916648c98a7ac382b54f24a4344c84c91a1343547d22e3446192308d534535410e32f43a432a3a22638cc90ab1424bc4393b18a4742acb71922fc2fcb91ae0bf4449b1794d44dca190742c2e461a2ed585088d15626c8e93518a42c5c8c914f2fc6b88c94f17e50c8fa26c388c90721a42c6d8e34144f)
(br 192
(k 6 21 0xa71134748688d1864f4a68bd1251f441d230be26a6888389ba9e48c830512642848f22e47c45c6a97e1721725b88f1c63548889941446441d1d2fa2f54108ca2638cc9)
(k 8 22 0x6d8b729a2c46192319e2f4172344b71324448b8d514e828679664bc4dc658b713644c678b32ac3145091e19e47cc90d519245cbf1130a147442cab0de2345f9351d20c52348ea2211a2fd0d135222435190d522e4a53d0ab18a5e8718bf32430c558db23a38c5e8b94144f0d713620e4690d14f50c6285f06f0a117c8325e4d4235130c542c8f83a93b16e5346789197234471a0a22615a5091e1aa5f8618b929e8b85f8e3324370ab1192b4538869421346892522e1f4a094d2464f45e8898e94748f820d6110d2646a91141438c2b4a123c3547197e0c6226388b71c664b3210b47482846ada2225685d1054348f85b8a121a8c8a7a7a246584989195044d446a9a2f427c858b726a44c679231d255838ca11b6478719922224d48c9172fd87)))
(br 171
(br 204
(k 6 19 0x1054645c93522242c8e8b313231438c59a462c4284ad0c51d2a68bd21a21a35c7495f13e4146795616e6488889b18a464bf)
(k 8 21 0x4948c8ab21a33c4449912f282a78d10ab1b638d0511f44c4648f1111c65f88c94d2b633c6190b45c2fc7199225e2949189f23e38c5985f1061d236c858ab33c27d5514f5fc48c868db20a30c9d90b57c48d1311923c38c6a97e17e38cc907c2842851922636c8593d26e2ac4645588d23a67883a9a2f42ad0d1172169788c91e18642c6d8e3414434c91111363148c97e1b620e9191d222434434658e92ac2ad1708ca4aa0886a9a2f441c718db172828588e32fc38cc913dab1111564345f8958b74644a50b131232a08618db0be8f8b58ad1aa474a094212342c658e34941566594317e1125c85f45c20c478c51364646190b29e898618e33258704694e30ca192316e16e8b90b1052649a8d10cb166166508b717a38c5fa4a16e354c90a123a4c5410a72265e4858c30fa4946894127a4148e8c921a8c8508bf31581))
(br 15
(k 8 24 0x2ac97883a4620c678659192845550d2261868f86d8cf4dc4648f0e316e354888d1414354bf0ad2824f46287d17a1563148d09a2e432d130ca282508469a221a4655511d23c2cd370e31722845587b19e345050e31aa5fb3215644489871a4630c958d111d4a42854f08d20c8b8b691d29aa08898ca1422f888a3e16eaa90d05b91a2846191f1b64f486a320814648f0c31c6264868ab19e1ec68a0a1c6354bf61c23a67892a3227cb685b8be5fc35d2f12347c2ac6d942282a68bd21a1b633d370b71324348c91f19e3443d9114144648f0e31aa5faf617e38cc9)
(br 9
(k 8 23 0xe920a2dc858c52862168396d0ad1343e888a3220a4653d12311a1d255a3a1b641455941216315171051aa47446942186868719921172842dd1913624c5389a8d55b436d3d0cf4dc20c5d0d72ac464474a127c2850d06f53423485a5e166478bd04ca0e36c6a911414648718c91aa5fb5609a16633cad1424344f85d28215a3e82f8a147c3154d17a1c642c8d055a169785991e14235c6a88d1c633c68a0a16e648718c91aa5fb32156284678d11d232c48d0713717c36d7f0ab53c8691f16d1b61066786f21a2851910b4bc2cc8e91e17a234508ab1324346787b1a28285b9922863148c89b2fd87)
(k 8 26 0x11d284434ab10548c8f97910d216928679062822f88fa260652ac9910b20a478618ab29c20c469a222629ca1a2e16e26c858bd11a4149e89e88d464a08468ab47436cc50ad1aa42ca08658b327a92942222465431132322b49288d22241c989415b41a2829255344650d107226314539352165ac2e5052f24dc8c837a9e1f453c6a94227a6888e8b922656d1711d50407238925132232568db1d2b68749055342850d7256f0bd1c65f85588c8c626c6794f23e1f4a183e8ad26a2aca68950be418558b342c5f8710bf3144748590720a38c8d1250b32b438942cc8688cb1d241c284e30b92226d883a161b68f88c91e13632cbf11709b48c858c323233d1310d14242c5588f17e59af617e38cc9)))))))
(br 192
(br 110
(k 2 2 0x5691d)
(br 141
(k 7 20 0x5b436d4d0e72943e8c3252254534c91322625585296614e898345051b63a44c8c54f430cd70952c411a559191d236c858d71ce568a693d15a5c85f9111b63247197a2224c4598db18a39c829074342cc718c30b3264538cb1aa45c9491119e3a51d)
(k 8 22 0x8c8d114a0ba9e87d1922cc5f8e713b2ac4c4a113d35c2cc92a2612a588558a516e24a988e91b635c7395a1124645693d2e435c718c511a2b46d97a1ce24a858db1a230c838cb4341d4718cb1323a4284c50fa3545ea3a0a5464a0897a6248c7190d1b635c618b117a10e1ac658930a71bc4193516e27c4d8cf2ac4ac6590722e35c4d9192fc29c5f8c31c66485f97216e5346a91d132445051ce098ac8a69862623e93b27a3a44c4738ab29a92861a321aa4f47492544c4f4d70cb1d2344528b31b62e46b8e72b444c618db1c65e86a92b1ce36c619071968688691318a32c918a11c64ec6a8e94744f10d20a36c71882a562628f89da0e4d462861a16216414619ae20a33c618b946430cc913113b15950c6292b4949496527a898599131963a4468bd26a31482a3a39d57)))
(br 210
(br 110
(k 1 0 0x0)
(br 201
(k 8 26 0x13112636c354ab1322c423cb314a4648b8589722f46790b20a38c2dc4c87d1aa234748ab30c354a10ab20a30cd70bd1c65f82dcc33242ac749492ca38c618cb0ab4644d93d0ba2f4444c92521863e8a1a1a1a28591f18a8985984d9721666291914d3245e8a520a38c2dca10fa3551d0db232174888b111a1b6918ad0a14dca690d13e2f453c748cf1665585693723c2346b8db1c64ed2f0b911e2646a91141416e838e332450caf8d726a3144d9192fc1310d0e91c64ac868db0bf4d53123e2e42ad1719241448c5b93520e9d8988a54642f45f98a42c2f4718c335c44445d6d17a23448d4321a1326290b44c2cc6487d17a26c528cb17248c6288d1c641450a3a278e7)
(k 7 28 0x534ce93d1b662cb294f2fa4349b8bd2da4d49492b0cb2ac858859ae30c8b87497210b1bc6d8a11aa2ad0511115630c5ca321aa38cbf13b3241aa648b291a26c48d0b18a8984d91120e464284c521a2f48585991132445cb920a8e8e7)))
(br 141
(k 8 29 0x11a262919352524748b90b1862228c867a261868f8b90bd35c2dc35d6113229c888d526a828528a123c4948b8d52fc2cc618e33247388e9ba32e534388a108d524b08e71ba29ea186aa0a48c5b52b0c34bcc48a18dd504688738a1494415551054f443d2908eada8b86e861a621c4749412229a89284da0a39c559171864449a96e13e2dc508bf1ba44c7398a0b7174888e915a34486925464564598ab1863746a91742c1f08d1424343893718644c3a471887166284a18c52262269aa1e1565f85097208d43c434ab1422fc9b0b73246b8dd1ce1362dc71935222828988c3172344a08d721a495190931661ae558c31ba45c6aa162785889b16e48c4f8a526a42c495190b120a5c85b98a1725e8468b117a45c8588920e33c528d717244c3795a22635c4d8c50e32dc5c94216230cb30b723235c48d0b2264d4af8cf1d25588b8d52fc29e30cb31c6648e70ab37437)
(br 110
(k 1 0 0x0)
(br 171
(k 6 17 0x11a1aa868bd22e2945c8509b630c30d050c317e8f886a32186858c910b1d22e4628cb20a8e8928bd20a30cd70ab1193244789b09b42c9191f18a898e7)
(br 6
(k 8 33 0x3145b8b11312b42695512a15a8c8469a22f4224a51ae21a35c748cb16e26c679561ae5f8688d74144948690528426c2fd190c6196378a11aa42c62a26111186598e332425e8e9412aa414b91ce16e21c538930ea2646a93b1ae30c588a52fa4bc8e8378ad19e55826a4619ea685d1195042b47d0b11428f82e93e15a5e8888e31d233caa8d7216468898d723c2c4b904c8db41c6a9114142ac898a732438c648d52fc738261a23145c8b71364148c8cf0f6136568464b732c3a49f17a11a528e30ad2626d8568b7172508509230c64646289b2cc15c378930a6264748890c60d62388716e27c4d8cf2ac38c6a97e0c62dca0959276234464bf1c62845299239c1f)
(k 8 23 0x1253a45f8e317236c5289d8e921a558878b7276a79190b91d2216598e330c34441cb941421a6a942216464828c335c434c91112322fc464ab10e1bc4444d1193242e8948e91629a8a197a28686833ca142c2f4c544c32c8691908d3a4628bd09b2e4528e320a8e8e706b8b927a2851908d48c2cd1d26e27ca690d17a22635c598a11aa3a4318b7196558598d523c2dca68d526a445050b322638cc912518a26c8c97e39c1307190d25636d0f24645c20c559862869b8bf1724942853508d31448d1920a42c2f4718c335c30cc912927644432c6f0ad2ac9b92317e2f4464c921a1568584c98a8985b8b10fa2f44d8a51962e4918c511a38c82a3a39c4f)))))))))
(br 54
(br 186
(br 177
(br 45
(k 7 21 0x39c5f8b92162c45e84d95a48c2cc5695620c4685c9b62866588e9aa38c38cc31d211e2645684791a42c6b8f616627c568d707b10458861a621f45c8e211a284828e31ce3242e4b113e2ac4c9171d2374b70ab1312dc5c8ad1b639cc5)
(br 27
(k 7 23 0x284618d724657c828658770f63542389f2ac418749621f426d430cb1bc6e8e708d32432cbf0e72b430c0ecb115a36c598870fa0fa5e8dd1c4284af97219236c56a3224a1ae558b91868584d8e717242c558c3132414284e322e2f4748dd2dc44442cd71c62cc898b91b639cc5)
(k 8 23 0x166414568bd2862c44950b1721ae538bf1ba39c6489289b20a42c4c8dd2323886f11945c33c738b1344324a190b30c30c558cb1d235464853cc314a5886e97a1327191a11a14a508c924639c6e86f0fa42c2f5250d52ac30c529321d2588528b91ce6886e8a11d28b8529311728c8c620a1428e8b922e30c284e319239c558e91ba5b84c49b1ae38c598a097236c8b9131ce6286a91d26a2f45f8b115a1365389288744c3e8528739362654309b35c1f44c8d71ba414588e21c63785288d1626885f8e72e424c558db45c3246d8ad464264318d51563a4c30b91132ac61a161a22e47388d1922c45e8ad13245c748dd0c338cb70d70d21f4478d122e464988a097244c6d8e73141f)))
(k 8 28 0x6489518636c7388710638c5f8b31622ac2c5351d212a6b87493211a2c49a8e21ae3a45f93e37432c74841099294a10711aa3a46e8b12f41f48c95a1ba5c8558b31ce2b4524c31723746aa161c62c4294a115627c4c8e915a2f45c8dd2dc2ac5c9131ce2b4c508c96e166678db15a29c504bd21a42c42cd71722366183d8cb2b253d0511b3742848291e2fc739361922c45086491e21a4c84d8e2354c48bd15a3747486da7a1ce1ce868dd19235d43141222b28a19315843a49893d554415491232862acc488f1c63a45ea5211d26c5e84c9422fc6b8511ce2c5251131ae32436c711c62fc468dd1d29a84d8bd1423e8738a12e435c3e89515a294988b946432c474e314a30c4c4d11ce2ac5688ea322f48b8e910719639c8c972374b705596e13e7191915a2cc4a90d1b639cc506ba1a30c8c88f0fa3245051d0b344c434ad17239c2acdd42c37))
(br 234
(br 210
(k 8 24 0x1421c44a89911929430c658d51d238c8d0d711a21c6e8a52f4234838e92c436cad1191865c83d8871563a4618dd1c65b8889413142dc928a51422ac8893715a5048b8c31aa8585b8cf18641ca18b90fa2848688ea0a1866d8dd17e39c9b0ab11a2c426ca115a1c49886911d294648558991d2294508c61923e8389721c65f8e71ba414294899311728c832d1120a13e748c91ce48c558c31ba38cb70bd2222348698a24a20e2dc932222e4618d542c370ac4446a9952d648c5f8dd29e3a423a8399638c42d131075e41cea0a5628629d1f0c92828c89d88317e4748991f45c2ac444588a144c9d8d74942cc658db18639cb910f24a2348c8a120a3745f8e734563)
(br 177
(k 8 23 0x13e559130c51bc8e851099284284b911d1f442cd711d4142ac5b9860c5254194991124645685694a1f426c5294218620cb916c2ac4d91d106284284b90b93444c88c9ae1569d87d11d4142ac858b730c2dc378ab1ae9183e1c4354bf1ce22648c618bd27638c448bf1aa42cc912f37442c8c88f2861c45b88318a1125687d1130b135c67942166648b91432325f8e71ba248444838a71ce2fc444d126c4745ca321bc42d1710b35c4647d1191b638c888cb2262e5430b91ce2646e86f0a53442f4870fa2c46306f1aa3a4859862164147192319245c344c31d239c558991ba5b8b693512a5045c8a12329286b8479724444a9131ce62b262864444350b20e32c6a8e923238c8d)
(br 201
(k 1 0 0x0)
(br 27
(k 7 22 0x11a2b4418469ae15a8c9410952944645f21a1ae5084d8ca1423e8c30b33245c88b8d52fc738dd11910d5648ea0a0ca2343a446a6a5549894128628430cd719229a2aa988e22fc2847d17239c6e89aa0a11e24c4c86511a57c9a8e30c3414508c91ce2ac6e96e1ae2e4898e71ba434c50870cb4745c90d20a35d191110ab2b42f8b91862dc838d542c2b)
(k 8 25 0x6e84397a14a4c87115a24a8c88e93e15a5888c942216464d70cb186354748e323414a508bd1663e88597217239c6e88d222628234a515a20c738dd0b901e5086e9562764f96e15a44c858cf23a2f4388b70ab30c2848f11d2345c8dd1ce2fc9b0c91d21ec9d9350d22642585f10e254254390c31562fc648e3142468d70c31ae374710d711a21c6e8a52f42ac9a96214a36cad0a52e430c659051c6324738a11ba2acb70a712a2848c88d21a444c511d24a23c5b85ea0e2e4568d542c16e558c30e220c508cf0a12b46d8b91ba2fc73936158618ab166464234d70fa142388829a21322345297a2325688e90d2c45c846859a0e32c5c87111e2b46e8bf1ce4d85c8a1156324739051c6374b708ba6a39c8898a1362dc838ab24a5846884f92f24c8893b0b730c8b8d542c49)))))
(br 210
(br 141
(br 177
(k 7 23 0xbf23444c6893612a6586e90e1b6479890e311e9a84c49b41c26c52ac217e6a8e90e72b41365e8ad494434d7082ada35c6e8c915a4d4c48871c439cb9071129584a08fa1ae2e51909914a4ec5c8c31ce2ac8c8dd2dc2f488941314494748db45c11ea089916e3548b8931864450b)
(br 27
(k 7 28 0xc31a2584529432222d69497916d1c42c46e8c30e2555310cb1bc2f44c8ad162928b6a7a24a2f4718c31d22554109b0f620830c8d1ce374378b11562f46314323ac485e8a51a4494a19ae17a43861856a4a264888d52823a5350e72e42f4568b914e3e8648b92628c8688e7232196839051c6374b709b16624c5c93b1863750b0e911e2fc65a2e22244c5c8d11ce35cc5)
(br 12
(k 7 23 0xa094f2b229a989550e2222b69891ba25289898a7a14a30d1d0dd21c234b688745c39d2514335c4c48892522e354a08e94d426c5e8a515a3e86e9722da2e498a32222414688e318639c559191ba5b85e9111195046890d1ae39cc510d135252929192824449d8c322e3550b)
(br 3
(k 7 24 0x9e8a72da27c8294d09b3468e9892761c69a84da8211e4389a8de0f626c234991d2618a19ae2221ae988bf1a23888e97220a374a19111c65b82f47115a3547d10d1865050b1791ae4c51909b22639c6b8b931438c91855a262e46b8bf23239d251431b62fc29cc310e32d17)
(k 8 25 0xe750c39c2acad14223c6598926a4d8b10bd18c3788712526426d410e926a38c238632c21f458a761ce5c88893146426a829ae26a234738ab1d2618618631964ec5ca2e15a1564c8dd22e3550b06320e4ac65883166584558c32224647196e22245c92888a823446b8e7314196408c5113444509251622e474888a321aa44473a620cb2e49d91f17ea08598a516e32cd10868cb4745c8dd17e39c9b0b117a42cd71b624a718858d71c62aa4ec7b16e2e46a8e91ce6185608d2944386e9051c632c868bf26c1a46f14114214458a4a0e236ca709f14a3e852a322325c89a87111a3a4c30dd23a54c3d8509662ac618e32dc26c5c9131ce6288c8ad132584929ae15926c9a89920e5048893b18645c6a93742c4f)))))
(br 171
(br 12
(k 8 27 0x13630c314830a717c8f94f1234c44c55511d4dc56856a3215a288468ca1f44dca50d71c63a4869311b65086d9192e426d130b926e4786b8b922642c414c31b637859859a0e6485c89b2fc738569ba1622ac32cd72622b4329190d747420c4386b2322887d0cb2942dc5289b23e434988db28430cb912344c42c8c91e18642c5b8ad1421065c9351b6378839922262e44d97e39c2b4dd0ac4149d92527a27ab68619064dc988a788f44c4c5190bd14a8e8568e918a2884c8ad12a1c4a088d1a223c8c8ca1f42c48399214a2dc658e30e24c4568db284464b90c91aa5f8e70b73744f0a71862ac6b9430e231438c558c527c29c5f0cf26c35c6523e15a41d3111d4648988f08d53c3e8b90d71c63a45b85297236c9894216e41cc90b91365f8e70ad37407)
(k 8 26 0x15a899112463a48c838942136555250e72162f8528d515a3e88ca5623a4189f0e92169d85f89b1928390508ea0a6588c91d2524c4d711338c6d86b8b31c63a47398623a44ca692327653c6790b1ba8b8418bf1422945e8dd2e444c5988f1d211c5f8ad10b1ec35c6e9562e4354cb0d51d26189a9c636c414508b90ad20c558dd17e39c9b0bd1b627c5c8b31ce6288c841a22324558cb256414678dd1c64ecb707c474344d723244ca78cf11330c478a793b23a8287d07d0ad2944d8db28436c6197220e648648d52fc44cdd1ce1586289b19e324828632762346188f1aa38c7484d9961d24146e8e32dc3246b9131728c88e8b922638c65a0e20a39cdb0a196e44423cb32be4bc618d542c4f))
(br 21
(k 8 29 0x6d8b10632cc324c31561ba4c88ca4a0c69a8e90c310e2fcd50e91ae21c478bf27c35c1447d14a5085388d0ee21c6e8b12f436cad1191865c8598871563a4618dd1c65b85e88d2226286b89926e21c559111074ec898ad28245c618d542c2dc38cc31ae19e8e8bd0d641c5c8a121a1ae828619b63745f8e726c2cc568e90e723c4088d17e1122390711329c2b44113e4ec388498d614c418598ab35c35c5f0b72e4294828d717e6585385594a21c7b0e736c494e30d72861725b8d51d26186592321a1ae8292519e20c444ad14236c5c8dd17e39c9b03524a2f46a8ad14a3a47d06444c284990e72b48294d0ab36c9785e8d730c2fce30db1c6478e90c926a2fcd514320a44c6b9961ce284b909b1ae294988b94641968890524613e748c31c6324738dd1565b8658e31b61365c9131ae2547398a0d7264568b711e2e4618d542c37)
(k 8 23 0xa72da32ca193517e3148583ea260965985f0cb23c27ce30630b72e4628d720c24c618ee1566d8648b71d22b45ca3213232c6d84b156354870d71862e4739191ba3886186191a1dc6b88719e2b46288f13e3d85090522630c558530be1422347105f32c478b91ba39c5f936136136898b323a39c378d71621922347394a27c35c888a51262dc658d52ac2ac658d520a3746490e1ae42c8e8e91ba9184d8cb23a2cc438b11ae418748dd17e39c5e9721ce6d88992538c50c858b71ce3a4c313c4446a92b1b638c414cb2c213241c478e717e4d8738db1aa4bc659172b4748619431362cc658e32262e4c49351c4324828db1728c86593b17230c8b9232163a4738dd1565b85f8659562e48c93521635d2509b06f2e4718d7166344898e731563))))
(br 177
(br 201
(k 7 26 0x11310635c5c86f0a245c918c916d644858e71352846e86ba0a4f4555310831964454110b1328e8688d72622e51908b8e24d433c9b17e3747386f53c26430cb11421745586923a1aa32c9194a1ba5e8e323411a528c91ce374508b90c342c3e91908ca7a375410c31d25888f95b2268b86a8992ac6308c9724d4948d52223242849316238c378bd0a12b44f8ab13245c748dd2dc26ca191913242c264ab14235d251111b61ba5c8d722639cc5)
(br 141
(k 7 22 0x888ac8a723a4d9410e750c4354f08d4c41ce4d9a211a4386f0e71a2354718ab1d2618888c3262388829ae20a6746a9611f44d5250e72e432c8e8b918639c558dd2dc494868d11b639cc50d71728c8928e91b68b86b8b915930c498dd2224750b)
(br 36
(k 8 24 0x32d0f09b44c468e917e284738dd20a14a20a65a3219626c7388316e1d80fc379863d8898c348c47461a8223244d2b0cb1ae2fc568dd2ac2f4888d131417e4d9191ae3445ca4a17e7185c90536c26c928d122e30d0b11d0d532c74883a0a2228692b0d72ac1ce4da260fa45c928d716e344710bf38c50cdb06da4a45c6890d08d444c50d72262e46da322824949d92f22e226498c31aa8583e10621a888e917e324508e71ba13692865a0a196374ab16d22626c5c8d71ba3885f9c617250cdb040a6a2844690d08d444c50c91ae44c5c8db4642342dcab1ce3246e90742c37)
(k 8 25 0x22238c8290b2462cc74885a1a2164746ba4a29c42d170b31ae35498a561ae8c848d071aa32c749612564c442c8e8d510e4652544c6d8868b71aa12a688e930c2fc618a11ba39cb90cb0c630c538bf17a3a42fcd511132429c5993117a3886d95a20e3a4b11432e4444718c31d239c6e8ab2dc2ac6d8e71ae374868b931435c898b91b68c84d9232764bc8b88992630c6aa160f82ac9915a2c48b8a71a21a42f87d113294378d71861422c45690618620cb90d52fc284710b73247384c9ba14232c4c90b0fa23c6aa0a1861423e87b13e204748bf2163746885f8e92f4629250de1d430c8316218626c8718c344618cb1c62646a8e92345b))))
(br 27
(k 8 25 0xd72ac658db18a2cc7384c986324444bd0bd1c45f89896211d2c4538db17e315070cb2e430c5f9aa186748468b114a2cc648a11ce196558991ba5b86b89b1322e4528dd2b41d235cc31362ac568a510532c39cdb1c622230cb30bd10e3545995f1923e84c8a513e3a46e8bf1961f444ca113512c438c61ce504b908319641c468a120a4d4718c91ce2ac6e96e13636c5c9131ba434598951ce6286584da262e4869051ae8c86b88f15a17c5c8c316e41c6aa16158448a51a22c44a86895f2349a8e91ce11e508618be2da29c710ab166348bf091a0a6b8dd0dd1365e87395a1662b4538fa15a106658e314239c559171ba5b84d8e71ae6287386d906284588c51ba5c8b68b92628c84d88e96624c5c93b1863746a91742d1b)
(br 141
(k 7 24 0x9b1a209b234c315f65c38830c8d5b4b589929e62426c52a3a1869d84696d45c50d130dd21c39d2512935c2c4a089295a4446a8e94d42b4508c909b2947d0831ba474a98b31861427188b9565b85b8e721a1368e97224a36c8b8d11ae4347398a1132946b8b946414292941232474a985995648c4990711d4dc9d8c31aa45d0b)
(br 36
(k 8 21 0x528869864745c8e91ae414738dd0b32fc3a48d12b1062386a91916e18cab10511d2dccb0bd2222e4c512518a7185c9b61860f6418ab0a114c2f8509962165688f11d4146e8e717e4d8528ab16615a6b85288e104388b910532c0ec658be14a7185e8fa36c3547498612630c2f8871ba38c5596e13e23c5089529a4445c98a1ae194418a126218a5b8469862e442cad1ba39c5f9360f88e90d16639c829111963a46a84d8ab1d248c6e89f1265b8658b31c4444c50b114a7185c9b613612a418e7156324c31191c63a45091a10e30c528cb1b6324598991ec29a5991127645c5592509b1563d8711863550b13c1c44d89911a1ec2647198620e2e8d50bd36c7488e8a51ae21c5986332c3744195a14a5c839c9b1322344786f11c33c8e9311728c8988ab26a3a46192920a38c6e96e23236c5c8e721a444c50a11562b42e47396630c5b8d542c2b)
(br 21
(k 7 20 0x5386496639c6d8c31561564c83d8dd4d4928e90871922c45f8713543a46b88711e2fc9f0d70511f4529421ae234438a52823745897a14a36cad1191865c84c8a512627c618619c63745596e1c627c558ad166444c50ad2222e4618b70b341c6aa161864146b8d11c644c9288314233c284ad17220a6d8dd17e39c9b)
(br 3
(k 7 21 0x2dc61846a8642c748d71ba39c5f92515a1ae475190a716e5e85684723232cb58b72ac2cc5f8d71ba2b4748b14d429c21cb11322b45e8e214e2ac6d98a1ae1f45294220e38c5391915a3a46d8bf27c39c8591918a2f46d97209947450855a624346d8c311d4145c8dd1ce2fc9b)
(k 8 23 0x8711e166859191ae15623852a86166208888e24ac21c5f17220a658529c61726d8538d51d22acc308727630c748dd20e27c718ab2dc4a4599131861668c8e31f427c5394d1662545c8ad2226285585b8c32264745ca1e11ca785f2462648391f0ca1325088f11d4146e8e717e4d871911136234628cb08d41432c718dd2dc20a4d8dd2aa3145cac217e6a8e90a526235c378bf1922e50709b1b630c5c8b118a8685c8d517a22450a4a226474988b919236d1905ca0e4945591122e4ec898711863550b0c515a2f4438c91aa1c4748fa2784c90b08723c6d8cb0ba4d43d8e91aa1621946e9191322842e8e20812e4528a11563745e8509c61c65893b2dc2f44a8a1172444c50e916e23a4c8a51a23146e8988a528421cb118c2ac618cb1c62646a8e92345b))))))))))
(br 141
(br 162
(br 110
(k 2 2 0x8e905)
(br 192
(k 6 20 0x1562cc9896d22616e3e88d27a434568690ad53c5e9170e317a2b4a091723a5288290723a4d48994e22639cd109b21645c749311b62245e8bf1ce5c8859ae1325342dc8d17a4746b8e31aa3a4c3)
(br 195
(k 6 16 0x23a44c44ce321a344678db26a3a4888d70e930c1264d90716e38ca990b26a8287199239c196468a521a4f519)
(br 204
(k 6 15 0x4347191317e2e49e9171863a46b8645111622e51d0afa0e33c5e9231c635c85935414434c91ce04230ca78d124a50519)
(br 213
(k 8 20 0x1364142e4b72864d435c748e31ce2dcc30ad464474a798a20a444d1216132354a68bd23a3a5410ab1b639d0d0bf14239c8ca4a2a648c61a2e21626c314992821c65b8bd15627c3791707d17a4f48f89f0de45c8e8c92942944d94e1ce6888292323236c5f8e717a5c85e9ae23e2ac7491919242c73986098388b729a354a18e7192234174468c55f474882a3217e8888896d2329a8528b924635c7395a12630c59a161c64447497a1323146a8e92228e8a186b95639c6da1a2788285c93639c558e917e31489871a6a35c4746293529ca18738d71d238cc30d742c2b49ea3222239c9e9a218a464859431a2868918a11b626c73919494294618cb45c5b)
(k 7 26 0x1668e9130d25349488d2224345e83e97e2ac378a71a232473832c9b4148c9171191b62f4719352163249191d22e5288e8a79414148b9231122f45f8e71665c88292335c2dc4448d1321f45e8cf1aa474749861312dcb58532461bc3187132a5e4748c517e4348994323223a26d250a54d426c739a220e858648db29c6b83e91d11a2f4748d72166188e8a545c5b))))))
(br 192
(k 7 29 0x4948b94311a5848f8ad14e15a9d93120a36c234cb0c54d4a792917e4444ec989c62f47483189b28633c73a2613b44c4da1a13639cd1141222414868874642dc4d883a1636c4493117a3a45f9131ce5c82ad252322f4469132626b85b8a707b2c4388599722ac5e8951323a46a9860a7414dd)
(br 210
(br 42
(k 6 15 0x1110ad4d43e8bd1723a43552525220a24a988c35346b9190b920e44c988e74f435c4d8b9166868929412e243462889262444748d5474414dd)
(k 8 26 0x5b90721645ca793b1ce27682898a6a11a5347493d30c43519047a166b88887d17a4347394344c2642654129a494888e91aa8e85c85593623a8288718647c57d4329e1c4628839052844150b21a20a1f45893529a2b45e88d1869b8858c335c33d1309b1725f8c91ce15a4351912928245c738d12464c53d07c5f43e94d2163249e9251ce29e828739052e430cd707d4644646d8e71ae568898b91ae8684d88f18a2dc719312223a46aa3a278528869562525c8bf19239c2dd0517a11a2f4718e930c4a51909da166b85e96d27a43473a2612542cb893121a38c899111d22568b8d5474370e924a1ae508bf1ce3242e50516d5242e5290db20a50c9a8c3192a691916d23234489a7a22635c738d5434264629251052dc718e910d44426d0b1aa8eac61364c4dd))
(br 177
(k 7 21 0x2b426c7d27a374869890cb1863a47191a1314d47487d4742944c8b119e27c6a8bd1d23741f4a11a23188e89ea86a084da4a35c414b90c321a2b51915f2868b84d8ab186858658b913d4c43292b0e34745687b17a374b710b23a4646890d1ce36cc5)
(k 8 23 0xb68b2a22434a098909b47450d3714744c4753d0e74945c48889f1aa3a4a0a6a0cb5b455a7613620ab697224a264528a111a2f4648ad1ba2acb714335c2e4568d124a435190ab0b92cc838cf14a4ec618dd1aa45d0b08d2162828e9191a2434738db31444426d1d3121ba94898aaa21a9e89ea82494475130c313245c558d51d2505351ae2be5c8508ad1a249486a3212f2b2598bd27624c6a9171863750b08cada4f45692b0b34745587b17a374b708d2164748c90d1b639c6898a0f8a18a717e39c559351922845885094d1c41f4528bf1ce3444688e286868dd0bf1ba5e85989b2b4474b91111c64746e96e35c4747390d1b6628618ad1a249486a322862cc6b8ab27654c6a9171868589e17a4a48883e8e710e30d311725044454d1074146b8948a5464464739054f444c648e71b63550d1410ba2d692892a62132589292223a46aa3a37437)))))
(br 201
(br 192
(k 8 23 0x1ce4446a9231d243439d4312515a1ec48cd12222943e84ca823742cd070a14642e4b70de3548ba1614a354cb11920e1965592b29e474678dd1aa8288c9111d23546b986142494629c61422b46a8c51326d8262839963a43a4c32262568685b9c61d239c8698a1c6928839b61862ad230cb18638c738db50c39c618a516e414718d51b6375350ad20a33c618e924a35c6d90d4642cc498ad222464528979561bc29a4ca8217a3e8c313b2dc8b8d542c130c90cf26c7386a90e27c2e4db11d2945e88d07d21a4c48e8bd11a4988e8f61969d86da461b644c918e917e558598b71d2354c30c335c6e88892538c1c48389b16e4ec89917156444618d542c4f)
(br 210
(k 8 18 0x2844690d13639c30d051ba1d22352314341c2f4469c61726d8528ab17e36c868ad4642e4558c342c4745889915a186528bd11a4ec918c91563a46e96e16638c7491921a36c7398a0db26c828c319226ea18bf0c335c2fcb91ce37435c5fa461d223c6d8bf21a2b5190d509f2ac61a1608f32c748e31563249190b1ba5b88e88b9563745f8bd1b639cc504c2b45b5112821aa3e8e90ad26a445251251b62cc6490b5345345ea522228c89491924a4c474a7a15636c6aa1a1421ce928b71c6444748d54742f42fd112821aa3e8e90ad26a445250bd4a4444928e95345b498a32232414c89351a24c53d0ab1b63550d062a0e2dc719111d23551d04c50c4686da9a2dc7488997d4448c88c8db17e1f4738d72b42cca6a161c63a4bd0d717239d0d0b314223c5b8e91aa8e89e37455)
(k 8 21 0x4a44d9352563a4928989111cea1888a462da26d1d0bd11a718619b62862f4b913b13138c688e922e374b70e91c64346d8e731448c9588719635c6d91346444c494ab2763545b91d1863750b08f0e72b4658899aa3a426d2515f45c8e867a0e13630c748c6226918db0712e44ac4bce31a23a48b8dd2dc3a47190d1b639cc512325621c658d71b644d190b109b2ac5b87b1863550b04c2227190d1963a438c61a0a1369284789b47432c6a8e918c2352313536c50c5e97212b32c748c30a138c6e96e26238c868db1ce628828c31d2494414d715a5b46d8bf21a44d1908e9264946a84ca862ac899171863750b0cb1d2196959131251d29a85c9b623a415071ba17e234e30bf48c3a48e9051c62ac6492322e374b71311c64346d8e731432c9192b20a35c6d8bf21a44d190991562b45b87b18645c6aa1609b32b184f)))
(br 109
(k 3 3 0x14a172918e7)
(br 162
(br 204
(k 5 13 0x8c8cb20e4c4888839d21d29a8c521a2323144d8e744c4bc9b8cf24a30c6a917226858dd13511a314e3)
(br 192
(k 6 17 0x35c8885099e2f4618b717e354658509c62162b4b91193a448c48d07186444558d519e38d0510b434738444b31c6648dd)
(k 8 27 0x12522630c9588f16e41c6585f9aa4c4678e90bf4342fcc91ba22632ce31ce216494868ab0b344c4d92b1aa41ca78e90cf4642e4688de1925386ba821568b82cd0b1ec8286b98526241ccb1191d235c899862767183e1ae474464c30c3234a68871363149d89596e5b49a8899c610732c71a0a3246e865a1a39c57c5592f1263745b8c31aa8589189f09b4948f97f29e4f49b861a5e23c958829963544accf26a1869888886ba4633ca6a522225f8e9105434648dd105226718e704dab11120e2fc4d88895a4349586b956166478cb0cb354464e911138c48c44cab17e26c8c8e74942ac4c86296e35c4150711e32c444d51133a43146b8e947450c4d8cb1664c473a4a374314659c60f8618d515a20a658cf10b2da57c9a8c319e558839d24c432d0d0a544442c8894d17e3249e90d1ce598859ba22630ce313d87)))
(br 192
(k 8 21 0x4d8bd162324738d516e35c6e85591a1ba2cd0d1231ec9a89792516e4646a9112762ac0d9130de45d0b1074142946b9131664c4cb1192223a46a8d730c2345e9c620a41c4d85fa464ac5585c9d220e6b8c50d54342ac30d1918a26c73a26132494888ad22e14c898c316e3550b1ba0992345e9c6098438b317226c738ab14a35c6e8958f62322cc978ab16e41c889131aa45d0b20a16656c8393132c2dc748991ae354c30b71967183e23232c748e71194149a8749561866b8c521a17a30c8c8d519239d130648d71ce598bd2262ac888c31aa858dd0b738c4f)
(br 204
(k 1 0 0x0)
(br 237
(br 183
(k 1 0 0x0)
(br 210
(k 7 20 0x10b35c5289b29e44c648e709b2fc6e91f09b0d21f4528b917e39c6b96620e828528d72264c4cb11f20a42c898d730c41c899c62462245289b16e33c4788309b17c8387b23e3742b44d8a517235c7396641447c8290b1ae44cc30b32b641c9899620a44ce307c2cc528b9226354748bf1ce37433c5295617a6b9050b71d23546b98620a4ec6b93132c2dc388bd38c4f)
(k 8 22 0x11a32c748e310523a5b88896611a86846a2617a38c868e7314414618b718a4951913724a5fc389772b64ecc786f25e37489a162262ac6584b0be2dc3d90b1364c4678dd0ab48c44c868e72cc295110b738c45c858e31ae44cc30e91ce2dc8c8e33144f11d21a4449889b19e374838e71aa50474867a3210e3d9050e923235c899861664c46794d1ba2dc7495f4a42ccad907262658659c616635c5c93113633c6e8e710b45c838d51d219e8c8988931ec828598a520e4c4cb10521635c8995f30c32ce301d7b0d71861365c8dd25638c46465a262164ec898b941c30cd51d213635c5ca4a20e3146b87d1723a46aa3a39dab)))
(k 6 18 0x216156928b717a47c888d511d3a42cd0d17e32473883a0a2b22dc6a99624a7184c8e91562cca68d521635cc31252864a48c855a164346489b1ce898dd))))))))))),
(br 45
(br 162
(br 91
(k 6 18 0x27648c4988e9ba1ba8293d0dd45c3d88304d972618444c312b414d10c30c54451f0a723a8388897e20e748b31231867184d8749ba294bd)
(k 8 39 0x28609333d191923545e8991622e424cc305e98645c8893e196558234509962e430cd11ba438295a9119284414d71322c45e8d51ba41ca703887530cb30b31ae9a8177574b69864f468a32234568a12563748384f9d2df86789a9869d8649112fc196474c32b20ec9588286533c588a19ae2b4414b90cb284918bd1ba28619e65a0e1ba5f85e9662224346e9054ec9b0c317a5249e8d71d24746eafa0e20fa4d8bd21a2e525041c9b24a6b85a96230c649052225ec8990d10d2e427c928cf4bc3d85c956186748dd2a645d0b0659424dc988b12aa3544a85d17a12cdf8690fa5f4a192f0a241c5387513e232474c31724d4498b30b92fc748dd0cb0a241c9591311e24c588bf20a2e43e8ab29286867a4a19e85897a763188598a12326c478bf26a234629c639c2345591918a30cdb))
(br 192
(k 8 33 0x24c9199e44c464ad2222644189f0ad1068586b98615a32852852986194449251324090d0c321633ca691722215a4696223a5e84799235410ec28a5222494568658764bc8b867942354ac93112648c4f93b26a42cab0a112a718618d713e2846a9071a238d430a10ee748dd10d1193244189f1264ec588bd26a2326b8ad1aa41c6e94e28622227c679365f87491314217c4c87b20e32c3e8a711e2fc7185e9ae598648c310d1664f8a70c332c2f44690d1ba41c6590526c6a88c97e3884f452986534868ab25641c478a7996564a49311d24946a8a71662fcb91ce14a4648b92536c2fc738e31ae36cc510513d21e8c8dd156232989170ab31420c4797d24a354948bd14a8888897e23a2e5070c317239cb307d09f2e4e911d38cb7)
(br 177
(br 174
(k 6 16 0x26226a898b323e1a24d91111130c35488a1a161464ac90719e375051051262ccd71ce12b464ac87d22241c679130e22fc648c532c41c889c636c41c4a4869ae2dc6a8dd1d239d0b)
(br 186
(k 7 27 0x11d282282889492b24a44984da7619e89861a864d4568dd10d35c5f8e91ce21a26cb311d38c33c4a4cb1c650d250dd1ce235170c31ae918614cb28645c95864a2623c6b8bf24a2b51910523223a958e91c65b8619b624a464568cb1ae434738db3144646896d23a1728391329a374868c31d239d0b)
(k 8 30 0x8392909b4749a8ab1ba1964745c91b22e5e4b092b2628688e92962447447465a92b68869312da624bc94126a8888b9d219e2ac598cb494444e30bf11126c8e8e71c635d130c336c38c5c87d0b726c658d721a39c6d98a16d4444351d25648c82843d1d2e43251316d35c8b8bf1b62b5190589ae5642dcb918618c27cc514a1728e87b15645c6e8e90cf44ca98e742c0c6658932a645c4f8989a241c9593b2261366784d9562b430c5c91d2cc33d351ba126434659ae222918619d2222718658d71c64346a94322e2e5250c336c738a19172da1c49a9251c65f8649051861924987d10535c4bd4322e2da6d8bf15a4951904a49f282464d721a44c6e8e92a62ac73a161c6264738cb1b66284d84da0e1ce688b30d130c5f8b6a321a239d3d25618a5588ea2e27a41d050ab2346e8e90e91ba5e8e32dda5)))
(br 237
(br 174
(k 7 25 0x2948885f9362e4538d711a47482826d13087234838d71724345384bd33414a18c90e22fccb18a27c4ac6e96e222324b30934ec33c2ccab48c738649351a208d47489a1a41424cd728639c41488a4621a4648e8a24ec2e4b70cb45c6a8e930c2cc928b72227188c9b61a209327c918a114313c9b9ae45c6a9531563145b8dd1d239d0b)
(br 186
(k 8 36 0x4446888ea0a6195319e284a49412764ac918d72c24bc928b115a2f44154310d354748899c622638d07192374344478989ae33ca492315a374748e32347384d8dd2fc38c6190d16223c418ab17e3247396620a4943889f1564ec9a8cf23a8b84d8a714a24c4789f20e344599670fa2e432d050c335c66c8b8949ae67855a4a0a533cad17e8c8445070ab374619051c65b88c9b6172374568cb1ae434738db31435c8691923a44c6a88c96e23a67867a0e2f435c7b1193a43a4ab0ab2b4628c91ba39d0b)
(br 210
(k 8 25 0x4d450d051d2284568dd20e4449292b1071d2678678ab07d2866187b0de4bc8b8c932c44ce30cb1c633c6e8ad10654c8b89f23c11e4146199648c6a8ab1ba0be748e323444c26ccb2621966b94e39c24a50d1313e2b49e8d71ce41ca992b1c65f86190d2222ac5f8c920e39cb30b936c45c44cc920a35c9191117e1ae6792515a36d190d711730c718bf1b641cb0a761ba46474855a9e4ec5f8a7a0e444928839c65b8918bf1c621c658d71ce36cc50b929a1ae8e8ad0b733c628dd09f3a433d1312519435ca182743424c7b1aa1365584f90e16d27c8f0cf45c2e43789315623c632a639d0b)
(k 8 35 0xa68d1142354b090723e4bc9d9231261c423cb915a374748d724a38c30c65a8628633c2704149b30ca70e91c69a838cc354c32c6793545c4d44c46b86898638c9b09b2e450ca71dc434918ac9723a49f0e921a53c508cb1ae38c6490711e2e4b31ce192136888d51ce38cbf13536c33c9a887a92494aa9432824f44f4c912541c8b9610d743448cb91614145f8db46420439cb917e23cb08d51561d26e868a0a20e7196e1111c648cab14229c8b89515a27c868cb1ae39c6d98a17a09c5b94d0d74748c911276286618c51ba186748a4a1a1ae3d85b9563548b86196744c50c632a639d0b))))
(br 174
(k 7 28 0x22226c4694d26e50c9791f23a45c5b8c517a41c6e8b319222e41c33d1124a35c598c5286658d5172172748658b11aa86826ccb1ae20c4992316e828e713125239c8294117a35c2351d11120a44ca08d746424c7116e35432d171d26185b911142314e315936c2d46191920a284688cf1563145b8e91ba39d0b)
(k 8 22 0xa691a2269a9412523a48299d23249436c718e92f44dcd712917a174349314f44c56111335439c829721aa4a48898921620452894a32594388c50cb2347d089a322f4748db1ce5688993d2924ec988db1ae8688c85ba8230c4696529a5645350b26a0fa748d51c68e8748439566e853d0522226230c8d25238c235131291f438c8997a0fa7489e9ae1c14a48b90b32a4bc828ad2224d498a322862dc5c8a125e36c7390b23235c889352622c4a685e95a9286a889222494a6931292264588a115a2346296d13132c5983e9ae36d0d0cb1192946287496e4d4858b30b335c718e70a51322248682d09a2343e8a722e38cc30b314e5e8d54744c47489b375a5))))))
(br 33
(br 162
(br 192
(k 8 28 0x868a6a22414af92323a29c9d9352163a46289f0932dc59846cb321c4648890d0d227c588ab16e2ccbf1ce14a7185ba3e14a264db14311933c5588889da0a659131622f45984794f38c8f85597e4342643e9b64d888892a3a3a46d93121a42d2f0ad1432945e89196a20c5f90d16638c629ae27a27a1f4b50b5474be82bada5342e49b10b1449d853a0a1c46a8e30ca20a4650d10b2ac464630a514e38c588ab1bc464c90b923a5b874a5e0ba9a87497a1a2468e730c434828bf1ce2acdd)
(br 204
(k 8 34 0x11d26a4a4a68d113e4bc9d85ca1648c9b92b20e47c989131621f4648d514d33c7485c95a1111f48c97e39c44ce30a52f44144186b2b22645f8b31c6314589ae1ae86832c5f1c6468469b609f2d4448992da1949e83a90b14a2645d21a14a134318711aa4a8238fa2f4468e730c314a68a7a1623267853a0e4f4494ad0a535c5989497a17a8990d0a10be718498bd0f26191f131276494619b618636c678d710229c5e85aa463e85b88d2fc9b04d9ae3a4828bf1ce2acdd)
(br 189
(br 225
(k 6 19 0x1192fc5b4d11ae3145c8b30b942c24cb71ba19e74905067a32474558e923e0c6648b317235c838c524a6585f8cb4344c45b4afa322ac3449f29a4343792f11a2dc7498639c2dc889c61862e4db)
(k 8 37 0x11314a45c8291d0a26791f14e54c978829ae41c438b117a27c558b31aa374444bf0d549432d3b18a1ae8588596e0d719242c43a2633c27cab23e918e908d1928686b90d13e1f4978ab0de25e8b95916e3a46a98621645c948b71963a4929312264348f8d517e5c8e70c320e718558d51c64348388324a1bc314b936c19e8e8558a54445994f26a21c6e8d717a4946a8648a715682865a7631435d0b10b2dc24c3251348c748888c943406a658d120a18c559bf25e5f49d82f936234858b71d2618618cb1d24949891321a47c6a8bf2e47389191138c2ac8c8cf36dcf04d9070fa678d715a2c45e8b910e29ca989f1562cc6a8dd09b2fc355250cf1569d888a6a31435d0b10b2dc23e5f8d720e9185c9d215623264a1a0de1966789f25e2343d9351ae2dc7498617e444e31ce1111324f8c336db7))
(br 186
(k 8 21 0x2fc9aa221c49494329239c4f51d1051565b8e909b2222dd2510d26a2dd170b7222718559b621a36c889131ce6288e9290cb414ce94322e23a888d4a1a1869e8659922fc48cb7113494568db4642829283e8ad26a8c92f2221bca690521a234648dd22e39d0b05f93544438929286524738e910d474474e30e918638cb709b226434738ab16e928559b60e22345b8dd45c2dc6e8b922639cc50618ab20a45c50a3a11446861a1a1869e86599223a928bf1232dca48ad1b68c8a79ad0d74742e46b8c333a8c92f2225348290d11a3246e9171ce85b9e1954bc8297929a3a44c5191ba43459c8694725e29c82a560c348d3b11921a5f53727a2fa53529094a328e84a4c1ae2684ac9372f2434a489493528e4dd135ac3748890b1c65f45ea8212b464718e928223283888a624f48f8db53c44c5289f0b730c8691d17a375170b717a38c418ab17e4f48b87d1b62e47390d495b7)
(k 8 27 0x59a0e3a42dd0522243426ccb1c60ee315131372924c4a091d59c30cdb0e31862dc828c51c436c718e74ac3145ba2e21a2e4898e91b65247192b1ae37473a8629238c5691328235c5e8dd1d24753510519245c658b717e494568db4642dc4d8ab19e45c318c31ce8585b831a2217e869530b741c46c7716638c26d1310748c1ecdb1111c636c3e9131ce628598e31b626d2b15f45c1b65296b05e2fc4791722635c6e8e750c1a2828e71b62fc7191d4d45fc44d5f0b753c8f98525650c8b87d1ae36c5f8ad46441c4d84d9ae30c73a16db86d85aa264d42f28fa0a4bc6b8dd2822ac3192329239c26cb30e2222718e90cf15636c508d525e39c5ca4a1ba948748e320e61486a3a1ba38c8896e26a374928cb16e8b84389b1ae3743e9131ce62861861a222ac8696117245c5f8d7192414324949960fa928db46450c979070c52dc6190d1d237473a16ae957)))))
(br 192
(k 8 25 0x6a8ab14a0a11f4528bd23a2348299e434344c30cf21c44cdd0a13a4494e309d8fa21c379171866d8499071d24942acbf29c50c828db2e473821cc310629c8f89f2a657c5f92f19236c738b92cc32ca18879862cc978e32266b8898959a2494948c917e39c6a8e30c336c36d170db2ac2fcdd4d432c474a71362344188f1422261368e99e1869a91110525e20a8d891a2245ca51110cb47461956111294ad06b9868686793550c32cc90d7222324b309b2fc475251b68c86a88291909b4f51b1312ac598bd23a41c6e8418c33a47196e10e1362fc65a222e46e89515a4346b89f1b61f4898e73140ca294494bd162284d708893620c688930de568b709b3146a84d95618aa688ea0a29a5c8619d237435c568a11562344fa1a39d0b)
(br 174
(br 177
(k 6 25 0x13113620a6798f23e19e8988c97e11aa986f0b929c9a88711935c9d855a1617e8b8c50a519e4f8649112cc26c6e96e1252fc1bcd716e47d231ce2761f4ac9171d21ae858d530c41c889c60de33cdb)
(br 237
(br 189
(k 7 31 0x95917294568bd16235433ce924a1bc5390509b2ac2584d8770de3489592523a9a85f9724ec504d710e3144f90b13d2dc26c5c8d72cc4ac598cb19242d0d10b22233c8c97723a1bc9789f23e41d231ce19634474897a6e15c648e71561bc82897897a32868b709f2e46a986186444e309f11930cdb)
(br 186
(k 7 22 0x1a2678e90c32cc6ba262dc918c91ba2224944f8b116e3245c97e50c5586ea2e3142ac474b31ae31446a1a1265646ba0a39c2266790507d43433c8d20e08a8b94d0c32cc51c7117e23a6493b18a6582fd1338c30cdb0c30c320a6b8b71aa314558e91ba39d0b)
(br 204
(k 7 22 0x2e4c31561426794317e3746b8e91ce136598e31b612957d3d0cf1c636d250d522236c748dd4d423418d4345c4a49b8ab2b6594b693511e4c4a0894a2241cb08b921a414648db4644ec8286196648c7196e24a38c868db0fa44c7398a10d474b68c32b24dc8984991e1d26786ba861ae529171ce3550b)
(k 8 21 0x32c3a4cf0b530c378a713e1ba5588711d29432d4309b36c30c6d9721366b8e70db23a5984a4cf20a59ca191716644432cc90ab49435cbf1132e46da3223a494a19c6276414599231c65b89290d1b638c3e9131ce6289b8d72a62aca18dd1d21ae868d522e39d0b061a3a2342f9051ce3a48888eafa23a5f48293725618c4fa5213630d231c61866d88e8558e32864dc8f90d1424d89f17236c73a4a24a1ba3a44fa6a8b8658c31ae44c868b917e3246da32113234318e71ae27c538c34ec1ba918e32dc32c6d8bf1ae38c3e9131ce628948d1125564558dd28241c7491116d58427d0d0499ae2dd5308719e3188c94a3548b8e742da5))))
(br 210
(k 7 21 0x19626e618cf0cf4745985fa6a374738d71d236c13444c750751f43a56716641c8885f1362b4868bf19236d190d5232444558871721366d8e74945048e98a16a26c588cf17e1aa508ad1662e26d8e21362346294338c48c7196e16618633c8290d35c648b718a354558dd1d239d0b)
(br 201
(k 7 34 0x44ca693123e54c9792310e16a618a713e324588ab17a45c32d430c322e1f4b90c32dc5693517e3146e8e708998659833ccb41c464e908e9962c45e8d74946d8468b735441c30d13222718648c32325248e8712da35c628db43426c828499862cc868d51922ac628b71d237433c6ba0e39d0b)
(br 219
(k 7 31 0x898c917a3544185f23e494988a720e2fc4647d1ba4145c88711335c26c6ea1617e33d5313e196598c51312765b84d8d517227c558bf48c2e4e90b7222718588d71aa8685c93135a6d8e71af20a38c6a94d26e2ac649352161c43d86896e1945e88d1d239cc3)
(k 8 31 0x8c94a2844c89f2fa4ecac8a70cb444285051922c4598b718a262558d517237419e8997e5242e4e91ce38c2b45b8bd16238c738b94942fc659134346d86585a9361bcac91726a42c688d526e29c57d41156324918e317a35c8984f91a3a473986186414888bc9961ba55865ada4ac4648688a2329b85fa6a3a42351d10d50c50d4d19217a598829191623888c8bf1663a4828a50e42ac5ea4a24a2cc44ccb1864ec631ce2224ec9196e21a39cc511d38c30cdb05e936186598ad0b320c3448d1922dc628ab1d237473a16e785cd1324a4445e8d713e414558649660c69d8c52162625b83e8b93a44448c90b23e41d2311138c35464a1a39c2e4db1190d725e504b51c644c678c911932c388b710d234748e730c4748286e9ae2cc5b83e9d21568886790e1569190d1191562cc6497e39c29c598539963a49d92322635cc30c3222718db0bd19e414618e313136cac85e8db4949b73d7b))))))
(br 186
(br 177
(k 7 25 0x20c4954320a4349d8659ae1965589497e1bc438a72a627c598559c639c26cc30c336c9185f8e31ae36c748dd4d433c738c31b6295170828c332c599131922fc6d92515a8c88f92315638c4796e13635c5c9170fa44c7398a11a2863d88306f30c648ab19e374749130c639d0b)
(k 8 24 0x6d855a2248cb09410fa4944093d11e2e46a85ca523a44f5191194145e8e30bf16d4642f4c3119324748d50c338c73a2619e464898e320a6b830cb30ab32c988c50b936c6ba1a16635c2e4a993721a41c92865a7a45cb2a32534ac8bd0d74d42f4e90a52346a8e3474414559ba1112346786b98650c749251ce2cc50ce308d41c6d8678c32262fc5e8dd1ae2cc71861a3e1866d9361ba2fc44d431ce36d170b30c34c48994f09f1d45088711e35c196b68d11d267855a4a11a568bf1b68c8839170dd2ac598e32dc26c6b8b90fa45c898e7314276839131d233c5685a8bd2c254c378b312620c569ae5346e835d2943430c598c61868b8e742ddb))
(br 210
(br 177
(k 8 24 0x27c33c658c621c618658ab21a2fc6191326c4bc3b09b35c7387389b2cc718439b6196222a191318659c869491c636c771291ba4ed8906d9369188e91316635c7392314e26d2b0bf186a98618619ae39c6a8e31562766d8e91ba9a85f8e71b68b85c89789f30c4387d10535ca191716d36c898bf15a8c827c9183b26c5291923a2e4434c31ba2ac73a161c61366d89f21639cc508c8c547468892a9a4f44695327647c918bf10b41c598559d22f42acdd11138cb7)
(br 42
(k 8 25 0x24a5f8899ae142232529431323245685294e2fccb0bf0cb33c6e95631435c5e91d1a23146e8b942c26c498d525e4d4299290c650c6e8bf14a1a29296e15635d530b117a5989e855a3a534648bd1ba4ac3b91f1aa2fc345110b74ec2e46aa2615a3e86f0ab2643751748c1ba5c8498fa748e71112267186a8d74344eca78b936c0a524d3d2225049a94d23a2041d4512b22f42544d8fa21a5389a99223433c538ca1a25b8e31ce1d2558539aa0e916e538cb45cc3)
(br 12
(k 7 20 0x276a0935186829110d11864685c90e2629487d1c63a4354718ab15a928838e32f4286354629352169291115a39c74a2605a97a4f52535c35c5c8db2da4449a83e95a4c51909b1962cc418b12864c426cbf10536c628d74342b261861a2610e2e4b711a1726582e4b726247c8692b16244c8f0d21965287499e1d29a8e710b126294508c535c444e31aa8e8828e70d62acdd)
(k 8 28 0x11d082a3a678af97a27c38d230bd50c5346f15f2469e8a191e222978a18db47c26c618db10220c8e8630de3247393b1562844d10517457cbf129262504b291d1f44743ea0e17a2acad0d718636c6492f276868558e737453c9291d20e54c7491316614a6b8d51c636c5f8c92764bd6d065a8636d1708b99e36c618e91ba0fa5f88e9c64685850519e2ac5b51116643445cc916d494444ad17e36d1909f1660be144979863243288307d11a5343195315a3a4cf04d99e3d8d50cf2ac30c6f04f23c8b8e742c2fc7189f1b61f4898e73145344a49aa3a4f4828dd1863a48f85f8c31ba47d230c2a9e3748fa2e20e47d3b15938cb7))))
(k 8 26 0x8688ea0a44c444bf1424d92f0e24ec8b86ba6a1926e8899d239c2ace30a51866d8889051c636c9d8b91928385f8cf27630c6e8e91c6468b689aa225049e8b921a23a8288e99219e8b8bf1b68c848c9f0c9232598cf2b23a430d112824946a9171ce858658e313e36c8987d1ce6288e88fa22262998c31ce4f4828bd1ba3a44c48ea5229e3748fa2e21630c55a7619e1ba5f92f1ce2949d8c323e9188e9c65b8414cb1c636c38c83887166af84d8c323421cab0cf23c7389a93e1c65f85f8a51bc414d10d11ce5386ea8213639c6da862762da8ea4a1364a47190d35c36ca1a2e1b65b4b9111186414748dd15638cb71171363a426cdb1c635c3e8e731426c43424ccb30c46cb72464aca191716d36c5f8d72c22b51912913550c8b90d14e24a5f8b317221c6b9191c631473a2617250c8693b1252da6b8ad18a24a678ab14f45ca98dd1d244c318e742d63))))))
(br 162
(k 8 31 0x4d8c926a234568d109b119192528a11565349293720e4bc8291d33c41c9f0bf2c45c85f9aa2cc5e88893b23a4948b9072dc2ac345131aa3248f8b320a475230b33141192e51d14a48c319431064ec9b91342c474dd0cb1727482accb11b2c50d0cf2163749d8831252c4375050d62fc478a721a54c5292b22632c629ae39c2269e91103e91d4644f5052229494d0ba222988a18d5236564bc96129a4450b11b434b694110b4bc47cb6a764d45e8869192345b49eafa22e26c9896e3a4c30930b52549a8a118a504619c617222e5287d23230cdb)
(br 192
(k 8 32 0x948204cf29e21c4f8b7464978b117a47429ca511e45c8f8d520a2ac2ac6891930c2326182e90e4149d8690ab26c328a1a9a1363e83e95a6583251923a2cca1a5629e414b915720a6e88898a1134643751d3a41365f87114e2ac5b8bd26a17a598d118a3545ca4a39c50ca991318613633ca392f15a4ac9191317e23d19166314d708e85aa26928a138c30c3e8d126e35c2c5051ba2e4568a10cb2ac5f92b0cb3246a8c54344dc55830d354c4718c517250c8c9b625216611a588409862845291335c5b8d511e3142ccab1d2232434b91ba39d0b)
(br 42
(k 7 23 0x4c446830d2929e4c49e8c54346b8868c92da8c826a0a262ac83a82d21a35c58a4a11e2ac899592625547191133a4a4be90b2944146d8c3216314718e95342353510b16638c61862a324c428459a1a1a41f4d70c9224468b119e3a4738738ab11a268a51aa8e8564c32763a4928db1aa42c598bf0a535c7397223a3a4bd1111b620c5f8ab22e39c3e8b92b44a4558bf1ce344dd)
(br 237
(br 174
(k 7 22 0x4d99e2f46a91d44c8b830d193a44751f1ba23a62830d134343542fc598b944d250899866b88ca0a39c4a4464c31434448688c90e2328f90726e23a8286794235c4794f0e22fc6493b18a658a18a118a718618b936c2ac6284d99e156748d521a13733cd71ba39d0b)
(br 186
(k 7 22 0x8b8d720e3745f8e70ab3a444c8e8e94a45b491a22186444e313b4141aa50d1343445c464a09594741b51117241c5f82251d41426d4d0c3136868319921366b8648e20ea2644a8ba22e3e8ad276658619b60db4c4898b91ae38c7398a20a2924bcc316e3445248d18a23a749230d72f435ca4a1a136a68c91ba39d0b)
(br 210
(k 8 25 0x9b21a44446917159414508ab1aa3246e92b09b2fc50c9499615a474cf0c326233c508bf2762346e8c625274826c5599e32c5ca4a39c4d4a19c609f30c5c9b614245c6488e98659c4f93121a0fa6b91111333c928bf15a36d1906e9363a45586ea0a1d28b898a2209b3448b8f62465293b1191d2618e32dc1d2558cb1c64942d4b309b29c448ad12a16e4c90d1ae27c6d8e73144749d84d9ae2326185b91a314464e906ba4a5e88ea9a374186a4a1a39d0b)
(k 7 27 0x44492a3647c475131064ec5886898623c5c8a11923546e8e71131865585091138c44d1715f26a748838d127a4dc8f93b1ae30d050c31ae2cc648ab43419e4a49293629c38cab15a4ac8b8b31422fc6499608d30c50cb90e26d87491117938c508ad12a264658d721a27c6d8e73145b4475652aa4f45b9350933a4628b691d26c5f8619722aa4690d11d19e6b88ea0a36c294ad4642e45986b99e2326189297a314a68899d237430c94a1a39d0b))))
(br 174
(k 7 36 0x33c8e9592825343789913e2b49793b24a2f483894a222525f9372562846488f1621726a89596e172558949d23146e8619ae18646495a1a17248d051ce16a0c62e8a523a2b43a8710fa284478bf192314cb09e8fa284629c60bd26c829190d230cdb0b30b34a4689610d1414648a120e2ac6a88f16e31430ce91ba39d0b)
(k 8 21 0x23a39c888e91aa2ac444e30c506b97a9293d1ce3a44d4749110fa2945c8a72528ea261366e861a0a16630d0d13b1864f4a79311922b4388b91ae474cb0b92626d8618528a716630d1d12a26c46898a1a14a4789f17e27a5b9430a548c2348b95a36d1911d1d21366b8749862f4b08678d118a584588954941f4b691d24a8694d1ba39d0b06295a2dc4c492a9a4d4468e91c617a61871905174494cea921d2262a6a522e429c5b8a11723a4988db1862b4528c91ce234b28fa20a38c5c8a489b53c6b91326a2b4988c54f430c8b8ab1b66549791126a414294ad2628c84a94d222224a48991422c4b685c96632c988ad11a3144c4db1ae86842cc30b30b341cb70c622e6288d0c338c30c710d74344483e9d233c7386188114a1c4af9591321f4cb4743a44c4ab375a5)))))))),
(br 45
(br 141
(br 162
(br 195
(k 6 23 0x3196e156498899430a52dccb17e35c42c658a6136418558f623a8b8c89ba14a324b31d2192868e703b8bf10e27cac86f1965f51122e5045e91d20a2dc858d71723547498620a718db)
(br 186
(k 6 23 0x27a8c8e924a2b4898b321a2229891d0e948c57d4d20e23a718db1ce19630cd70892f432c919311c636c59a5e14a1868285893639c6da3e29a4348b8e720e464bf0a10b74649291d1b6678dd)
(br 177
(k 8 21 0x6888c96e2fc868e719e2cc8e8e910d346888e312314a1ec678bf17a38c7498625248d311050fa4445e91d1baa08bc8bf2fe4c5671071aa42c6792b21a47c6ba4a16666cc294307642c558932cea788f8d120e35c618e91314345f8e706514e5b4cb1c611130cb313d24641c9898546432cbb8dd1c62cc9b8e750c4148693114a2e48c8e313639d2b6dc286868dd29244474895a821268c9311111ce35c67a260a52dc6189f30a39c5f9361ae9188985e9368385f9c613e23c6b8bf19e50c8692f2cd991b61b630d17)
(k 8 26 0x6a8d719611e828b723a41c738a38dd19667860cc7a8ed184da3e23232d3710b4bc20a6790d2162fc4d8e709b2dc97ad625e7184c51f04635c3d96b2b25dc5e8e919e4bc8598623e4c4c48e32da5dc7492923242d5f05ca0a4647490b17a3748ea8223a42caf91921a47d250dd1c630cd194116633c9790b0b319630c7710b16e928ad53c1dc4c9132a629c1d8a11312dc6a8ad172344748bf1ce2822eea990d0a620c4499617e39c7490d24c4a49a90529a39d2b04d94316e658c524624c858e91ce318a08e93742264da0e20a7182f4a513617e3a4719862e4538d723e43497966cc8db14d19e16e5291d1ba48d17))))
(br 177
(k 8 23 0x19631432cb713e50c499311aa23e9d88e8d52e45f86599e39c47c2dc650f623ea989f17a3a4678bf30c2fce307713e23c6b8bf19e50c869661192dc44d251d2434828858628a28e8659061564986597218a35cac8e91261d45b9861962dc294c31362b4748fa19e2dc9a90b20e6a8e70e72525f85f9c618a38c6b8a711e2fc6794321a59b4a21a2be828ad2b24bc6791137e6b4be94d1a315a948bd1ba4f4434ca8e34744bc889592924dc83ad62c24c4859191ae27c8691f49411d5fd071c63a4889471baa089587d2624448696717e6154f5d46d8748db17e30d17)
(k 8 34 0x11923e1dc958991923548b9071d24149290d2a62225f8b319e32c2dc59a3a15633c3883b17e18c5989a8ee20c4d94344c44c234d714a3d8838bf1d221c6e9261962ccb91ce27644ce31b6166262659130f62c4718b91ae16e1eca507b1564684997e0ca4a83d8e223a4f85c8650f66a89e97a3a4c31131a233c4c93527647cd29751311a2a68ad27a5b4a08bd25641c19e8989f47432d2f11948c6a90b22e37413e6191d25e42d0d1d21963450511328626c85a4a17e32c1c5051aa29cb91ce2562cc9188316730c4f8ad35c2cc899c636c37)))
(br 186
(k 8 31 0x99434c3246474558cf14a2848b8d11622f46e8b925619e24d070cf494a18d514e11e6b8ad0832524946890712626cb708c986749051ce21a47423a3da322cc6a8cf0fa0fa528ad12921a9e8529614aca4846ab229a4348ea6214a1194c51134474888a4a19e6b88286aa3e5c867911099234748d52862224d92544c4649894f0ae0ec3787726e4948695f1662e4448470e26146b91315a2fc468c51362550732c23444c8f20a374599c636c31430cb71a224c678dd1d239d0b)
(br 36
(br 162
(k 7 30 0x538b31923149193d1422ac4c8ad1362f49584da4a18a8e8d525e21c688e90d52e46e86188d20e29c9d92b4342b4d720a39c44418d1726e20c8f86798641c59cd71aa222aa88e9722cc33d130a161411a88a622b47486aa4a136869962464148e9c636c3145b8e919e39d0b)
(br 150
(br 237
(br 189
(k 6 26 0x26c4c98629c5f87111e2c45e8d525650c918ab21637444cd729a17a26d0715a3a445c6a94d216928e31ce36c32c618e91c642cb7)
(k 8 30 0x13645c5b8dd1ce48c85885a0e2cc8985c9053542cc65a4a14326a42c5ea264ec8ea2236c494e30dd3a435c948d52b44ec45d131aa23a948a12922dc5694d20e42c688b90bf50432c6a90b19e4d4828ad16e5343dab22c29589d8c34c46e88996616622661a462267485ca4a39c50c41d0526a2f4988b124a6b8829c636dab38622e1422b51926a31432cb713e60c4195312617a5f9432763a4868528d72cc5c88ea0a39c27c6a9110e224c528cf1364d45b9051ae222c494d1d2618829c636c11e6b8cf1ce85b3218613e468ab26a31444ce916117235c61a324c420a30ccb16e27c918be2329586ba161964947391926c3749290d2263145c87d1a2584988b30951c44c4891d2464508220c513e618659362dc858ab1d22284c8d52b44648e92f0b941c868bf1cea484d8a523a2e4858c31ce498829c636d87))
(k 7 28 0xc90a744c5c8dd0d64344190525627c9a8659562cc4d8c5276136374b724642c7382cccb35c354e31b60ea5244989925e5f42e90b26e4ec5b8e30a52e44454d0b93541f46517a61886867a163148c9111aa9287390b08912a618b31b6388619d211a354ad))
(br 204
(k 7 24 0xcb1134646292308e9965b8d720a20c2acb92a64ec74867a4a14a4989f09b2fc3250d0a51362e48696639c444658cf0e22fc6a8b91112dc828829ae3a4c313120a374e31b615650c978c31d22e46e87b12639d0b0cb0cb4c4444c317242c838e91ba23259826c772162c44f88f43447d170b329c5f8658cf21621d131ce20e32cd70c321a1365590b22e29d3b0ab22e44ca188317e24c4d8b31ce9585b9c636d63)
(br 177
(k 8 28 0x888b32622649287126a3144f8b117a45c648cf0cb2dc9d90b1d24345f8658cf1663145f8831368985b8bf21a498e712f16e26e658d71723545e8e930c6d85b9c623e44c44d431723546e88fa0e252d485694220e9e88ca6e2169d85b9d20c530c648a71422cc5688f12639c8990b43430c748ab45c4446590b19e928598d716e39d2313516e2cc739174ac2fce31b6d584bc47d1132c7492514726e868889234ec2fd170cb2863147388323226d130cf1ce30c7492628635c738cf25e858658b71ce9585f9c636d87)
(br 237
(k 8 32 0xd71963546488b8832a68287491a48c2ac5994d2462646a9110c61c43d95933c9a8b70ab4ec136888b313e98859a1a09b2fc5b90524c7389793108d4449a8c516e1726a84f9d26188391338c6d8618839ae33c6e8e742c266889612864d4a989918a2e49b91708f4bc2acb70cf2b4a68e71aa3742cc89a0e18a2dd3b1193a435c658cf1ce3152506591e26c59a5611944c7488720a30c739260d5132618dd16639d0d0b320e47ca189348c41c828b738c6d86b9070c333c73a16d583a48998635c438a71564945c888a3a2565f8619364147388e91124a2dc44c8ea3235c4d90532c4146186316e234558e924c35c5b8bf18a186b89172821c53b105286718db0d70d730c678dd1ce85b0e23a4444dc8d13e284539231a226c588bd156414414b909f3549d935216314504c49ae3743154d1231368384d95a3a435c6590b494718e71b623e262658c31a227c7490b2dd7b)
(k 7 28 0x226658b117a2e44f9431065345b89b1ba11e839230b72b4234d51261365f8e71352cc39c65a1a14a374e31b61962648e8d511a42c3550d0b7534898bd1626184d89d8c62344c8b724636c85a2206314a2646b8c532c2f4b313e4ec1943908d24c858db1ec2dce904d8b34c41c91d1b62e471))))))
(br 231
(br 162
(k 7 33 0xa54449790711e17d3324a45c678711ae26231867a2620a4d8c532c4f855a1613641867a4624c534dd1352fc42cb90cb216a1811c6b99e5985c9d220a32d0d1ce2321962326797d16e27c54d1f2462f5110cf4142ce889051564dc9da9a42c4352f10535c5c8d51d261826d2523a50c5f8b3186718db)
(br 192
(k 7 28 0x44430d311425949293d0cb4dc4956d28222282846a6a24a958e710538c46488a5e5344453b11148c39cad1d220a434b69aa1963a44651d1ba39d170cf19635c828a717e2f4868d51c6838658c31a23a48b8dd1c609354d070ab4ecb71192624ec4c96129a38c838ad1d24941c6618fa35c5c8e731427c528cb0a114127c770cb26c4992b0cb29c838e324635c478e750c6d86885c98624c748cf1ba39d0b)
(br 27
(br 109
(k 1 0 0x0)
(br 107
(k 4 8 0x14319e44c8585595a41c59923)
(br 204
(k 6 21 0x8e865a623445694f16624c6e8e920e1d2918678c344c3a53b1131d221c53abe2e4738839c62263a43a4dd10e9a81ecc31d232c839250fa26c41ce317239cc508f19e27c73a161312266190519638c4790b14e39d43)
(k 8 29 0x5b41f51927a4ecb08a521647c9594d20e354538d11ba2b427ce90cf16e2b4688d220e32c9b12b41461d250c30c33150d0d52e430c6589f0d22b45c8d52fc73823d0738c2fc3b8e713ea1845c8296e1dc8893b0d223c9889594a57c4f92310e33c598529134648586a51916e57c6a96d2163a4719861261664f8a724a23c4d8e320aa18355051662fc9197239c4bc6786796e374529231662322dc6290b1d233cc307d1864bc858e914eaf86191313648c8288f50c3a46a9052e43145995338c2fc718b310e42d4f1cec388988c98637474a6aae86588714e0c64989513627c4acab07d11f26ce30cf2cc136658839c6374a50b70fa2cc528ad13e348658e921a4148ea9e136858e709909b47c978b70b735427ce91c6618658e918a474739052e5a5))))
(br 12
(br 150
(k 8 22 0x5b91923a4c46e923113119474989964ec858558871ba2cccf11323ab68598cb1865288e8a51ba9a88c97239c6d8929c61c62ac474529961968989f24633c738719661ce5c8af90d18a6188e8e92569a832cc315a3a4928ab1362e5191b61ce41d0b6ac24c9794f14e27cbb92311e42c738db50c38c38cab09b32c3151313e25e918cf1ce1362dc749111c66188896619e12a6592b1d2284569251368c8829192e426c5c8c323a39c710c31ce8585f8cb26239d43061a223a4a49054d46db0e23a17e618dd20e48c568e909914a21c4a8ad14e899050e91569d90b0c31ba47474905216499250bf2e4738db1251aa718434c323232ca090524647c718e726d7b107107474828b124a2f4d7)
(br 210
(k 6 18 0x1110b333c23cd71ba2e4538bf0c32624145291919e2849299617ea686589f15633c8393511a6a86795a39c2cc478ab38c6d8e911722218a558e91ba42c7188ea0e1d24f96e19630c6a8bf1d21728c91722236c71)
(k 8 23 0x1111962228284789f1323543899e2269a8c50d742c35d231112a65b93b0b93a42ac74a821aa2cc4aa6239c2dc6a8cb11208c3d8169324dc328951d22f4c309b10e2dc748dd18639c931b624a2943e8c338c4946590526a354678db0c52c26188e9354447489d8c34bc4447492b12532c5596e18626c3e8e218a5c82dcc322623c568e924a2e46da3216e39d0b0829964945e9ae12645c4790b25e2324f8a712535c73a86d58898711361aa92889a3227c958e921a41421c529194744ec958b753c26cb30ab1665c849a1639c6d8174991c62ac3287d12a24c25471136232468bd2163a4c30cb20e2c45e9aec38678ab19646474891a0a2cc8686a8b720e4ac9185f22633c9d8931c65344f8ab4743547497242c738db10d1364dc9491d232234858e318a2dc7498620a17a838ad35d7b)))
(br 150
(k 8 37 0xe90c32cc30c1dd132626588e94e4ec57c5b99e136314839411aa5f8568d516e5047490523a34861a1625244c6190b276374a511917e5c88291123a9a8e71b624a71886853989234558dd15a3a4839250b71864ac9b0532b6354b0929156898db12538c444748d516e2b4b89494d41a432cc52e439c83a1619e25e6593125653c6d8e924a8cb5625e27c38cc324642c738db50c23e8e9071ba38c7490521a2fc5c8e71b62622328890b2862e4c494d1aa38c7498611756c6e8cb20e48c6793521639d130c31d239c558db1c69db3223a4ec898bf0b733c4743553132c2dd0b11918a2dc8589b29a3a4c30d517e5c8e712538c30c9190b25e39d431111d252482a6a36d870cb25e5049489b14e23c4991713e2fc508d112f33c8f8b117a2e48293b15a354a192316e4ac2dd0b29a3744c46791327642d070c33a426d251ce36c4946a9c6bd8618cf11e2b49a8b124a2f4d7)
(k 8 24 0x5588e99638c8384d8cf2cc32ca713e15a354839352fc33c6e8a6a222b49e8d54c444d0d0e34142953b11d42c3a4b91ce36c1669783b9961326784f98a21a5f888a762a65b85b9aa25e5c8e31d26188396125e50c928b117a48cd709b0cf46445cc32fa11e7485257d4341ae61a0a13e33c8c8bf1ae414a7ace16633c5b51949430c32c8d2464d46e8e918c1d28c89b2841d261a7639c4d4e31b61d22b4678e742c32c30d111112cc30cd719238c5f8e71b662832d1d2163749192b20e38c475050bf4ecb769430c8892325233c2e51920a53c9d91d09f4d4444a510e23441c9b21613641cd70d529c224828a1ace17c8c8a10e24c4928a19aa23a6484948f33c474b311731451d0732c738db0d51962fc9192f38c4746190b20e374958e91c64142fd3b2dd5d))))))
(br 109
(k 1 0 0x0)
(br 107
(k 4 8 0x3899e6590b2461ec568bd)
(br 115
(k 1 0 0x0)
(br 192
(k 7 22 0xa51a237456850a262cc5c83b98a4d49193b0b338c1c85993611a0f66298623226cbf0bf1d24f8468b31aa5388389b14d38c558dd1d21c6928318c321c3a53b2dc21a6187d14e33c354b91c42cc30cbf19645c6e90714e29471a861ba30d0b)
(br 204
(k 8 25 0x1961963151d14a18a21c4f9861d2918b90cb26c26c628bf38c32c618e31ba2b4688e90ab494b70a711930c30cc50c32cc5f8898e94d4314a124a2e430c414cb26c3144788d38c2fc718cf4ec4c4558c31d24ac838dd1c64143a53b2dddb13720e414688b315a4d49d8e917223c678dd0cb49427c6aa1a1868b8bf1054ac4d47491944c41c3b9c6b189283e96e3745987b1254646a93511a2b42cc6287b19e48c2cc329a22629a93b4442cc44cc35ac32d0d1d217e26c26ccb1aa2e4468c541d450cb09f30c678b91c41865f84f96632c5288f0ee41441ce30b317e5c8314c323453a8615633d0b)
(br 210
(k 8 25 0xfa21c8b9963a44ece317e11e2fc588cf222136438a71a28988e9074143750b11317e464408e31d26184f8354bf30c858874342fc5588f9c62dc33c8b99613659852a3211126c498d523a2245f8cf1ba4f44a89f1661f5311d21aa38d050dd42c2944c8ab29a3544f8811c63a4c305f11732c9d96d23228485925434190ab14223c5292310644c2dce31263446e8e915a11e598628ee186388598558c32dc3b9362764f84fa861ba30d0b11329c30c4a87d1362b48397e1b8889132462cc528cf1864d48b90b0b73449d8dd0d52fc7486189d90e8688e8a119e828414b738d6305f9863a4b9)
(br 150
(k 8 23 0x30d1d0c344c5b9070b118698861a7648c6e85b8d1232374cf08999e3449d9310cb2dc618dd29430d0b0d538c17c294cb1c61f45689528614a598719361364f89894e1365f8678b71c63490b0d519621c5b8e91c6618659131ba1ec7487128614a598ad12a1c64d84d93e2625383e97e2263a4718d242c464899311c63a4c30644c4718719364ec4390d0cf44c4f8678b31d238cc30c342c44ca71130fa26c7197e1b88389594a38c9191313e3a438cbf1131d23489a89b2cc2926793129a48c748e330c48c5987711e29c658e350c30d0b0a5345456ac2cc2cccb05730c4c8ad0cb2dc6a853a0a42c558dd11349474861a1a20e71af60bf30cb9)
(br 234
(k 1 0 0x0)
(br 174
(br 189
(k 7 25 0x88a2632c4651724a2b4629070bd4dc4d90527642c2ccab1ba3a432461a1a1662fc559c62222266191f1aa29c4d8bd18a1968e92324a24a5b85995637430d0d03194332c61a0a186858e911320a71a8a1024745688f2fa15c6a92b1424ec8f8d118a48c928318c32dc30d0521626227cab1ba3a447c5f9c616618a61a1aed8658a69863a4b9)
(k 8 38 0x6593115644c598dd135314314bf1d216e1c64da4a0be26c5ba3222244cb592f29a3147498617e464b90b912344c4d8dd14a38d43065a622243d8dd4341c68988399641461882a2e3a44c47498926a888658c319e3884d8c54342fcb90839962ee61886a626145ca3216e30c3d8a71622f4468a12e25846894d25e4f4a08c926e3548292b2465b49d9171253145c8dd0cf16683889a6a3a44bc5fa1a2da4d4619c6a285b90513648c314c31d21aa868bf11919626a67a2616671ac604d23c538a51332dc568dd17e20c4f87b1562cc32c9b0ab414354b927648c57c469552924dc9191318a6186e8a69869a8e90b31863146ea1a08f41c828c338c190b398623c3b8a12461d47190514ea1b6e23a30d0b))
(k 7 23 0x2dc8290719e196619352864ec858b91ba2fc7488e9c610e2e461858a621965290719e4d441cb709b16e1f459a564ec41c67a4616e33c8392620e8585b8cf344534dd1d220e23c598bf18671b5611e3542994310614a5b93113e1ec918b317e2e49d89311923a6190b1252ac6e8e911320e71af613e2fd0d))))))))))))))
(br 39
(br 109
(k 1 0 0x0)
(br 162
(k 7 31 0x15613241cbb8839ae1aea186911d26c8f9312cc628a70b32fc5688f14a2165b8b1192354959171ba2e42fd0d1d241407b2fc9b0a242c558b310d27c444cf066474528434c5264be8752762e447d2f1d22dc828d730c738679172764442cd251ae19e89857d134c454c62a0e282b68e90b31368681a48e90e26c828d717222261826ada3246a50d4642dcad32c41c9290523a2cce3)
(br 192
(k 7 28 0x1ae2ac949612622b4478dd22e34453911032a265f86893e2e441c5f94f1368c8a50dd2c441cc90dd2dc24cd51d217e8690511907b4345592f1aa2e4748a520a35cc31ce16e2244a89909a354aa94d1d2494222254870be2849293114e2dcc511950c3a4b914335c4642ea0a2224149b10722217950d250a73144d8e920a3e830c931133246aa1a1aa569960c92dc32d1320a30ce3)
(br 42
(br 210
(k 8 30 0x4745e88591e2b46a8c92222165b8e920a21a2645b8e930c738ac91122641c988d511d33c5691714a658c496124a7183145386499635d1d0cb4345689f17e2c45e88e8cf354374a50cf14a2345e8ad1a22fc8690b2468885b8bd26c748e712f1963548894d1d2294c30d7129292659592224ac68a0a1292cc449311ba2b47397220a4946e9c61586593511a4344d8b10cb3242650b17a3545284da221ba5b8e90a5099474a68d522256468a0a1962527497216e2c5311ce196434888bd246354a693527a2dc749862c2534929c6c986188e8b716224c4a9311862e96d1362945c9611ce0ba828618b711e2844d8b91f420e4a492a3a4c88e9aa13430c8ea9a171474a09311aa2e4c88d12c24142d0c91ce35d0d0931864689891d21a888a69c61366e89e97a3a426c469112b557)
(br 201
(k 6 19 0x22e49432c6ba1a2b2a690b14a33c53d191ba14259885a0e252918928b3186a08b0850a32898e30e31ce988619d218a27e6189929a33c8e8a525e48c5689f24a41c858b71d2888828b11ce3a4d1)
(br 171
(k 7 17 0x11932c9a9232162dc618e91131ae928e710738c2dc35ccb156464588c311944c958e30e31ce33c5b8cb4c420c599a23a42fc5ba22e78a090524a56435d3b1724c45f9110cb44c748e711f1962dc6a8e930c324738d543441ce36ac4a42dd412322ac589611861968b92b12944c41ce310d18a2dca19194c432cd11d22262946890d44587)
(k 8 22 0x6b89d99620c4d8c31d2434294b90e9374465311ce19e284528b92623447388f156504b310511733c858c329a222988b71ba20e415231d217235d251ce2c23a48e93124a284a0966e488c91d20a35c4da5620a718888bf2b22e48e90720a494858b71134ec6890d1d219641c5692535c3553110d3747385693119639c749412cc4ec829c6d588c8cb1921ba5589b1622f441cb32464145b94111116e858e90d7172928e707b073a1a2f9231662945c8d516e3a4c310513141ce31592322cca690b16e2c495885a824c47485f8cf0d5295110ab19e2cd231ce14a1668c8889323546b8b71d26188289da0e71b0e19e4142e4bf15635c4f89b0dd42c42cb31194c43751d1072dc3545ba463a43250d1ce21650c32d111aa2945b8e930c41ce35bdcf))))
(br 27
(br 186
(k 6 20 0x494d720e2b45c88314e27c42c8f16e26c2ccbf1aa3a42ad0d20a21a1ec27ce925e2e46a90523a2946b98639c444564c30c33145c8d70c326c5b85ba7614a232619171924442e8710fa8e8829aa6586a8b713e2cce3)
(br 150
(br 195
(k 7 18 0xbf1ae2cc5c8a513e1aa8588e8a52dc2dc870d716691885936132136658a50ea24ca685f25e2dc7498639c414e312520e186888d515a29c478e90d52fc2fd2b0b921a2ac6a95918a4bc8b9412764144d99622e4ac9794324626c8290b20e5b8e70b738c490a50b92fc678d711d18a2dccb06ba164d844d1f1ae3a4c31c639d57)
(br 183
(k 8 22 0xcf17e32c6b8a511d21a314c313726c41c8ea4609f30c5f2561867485b9421ae2e46aa4a2fa2842f96620e7182e5051a242cb09110cb2b2585131662b432c61a1a3a435c4d8e316e9288993114226c5ca32d585e83199e2cc9891d1aa27c5b892a4643432cbf1d21962951112538c44c7193619e48c5287b18a2cc748b71c661b3239c24c318a70cb2ac6b89f21626c5986ea3a1ba5b86e8b748c74865a1a2222fc5c8d71663a45b98639c41ce373c32c8c9430cb4bc6b88f21637432d0729a4ac2fc619aa2b442c6196e18a375231662327488589b172465251ce20a7189219e30c898b311332c5f89b89b172465251133a432d0d1c639d57)
(br 204
(k 7 20 0x498b31ae20c4d8bf0ab0723145b89b32c4a45b8e920e355231ce1ae32c62911167464a68b71d2618829c619e25e6b8b70d6434478d50a721c2f8b910626c5f8558c918a2dc4d99620a7188f929132354868b71d238cc31ce158559250cf4445f8b915a1866a89791e3a42543a8c90fa2244c86198a4144d8d532c7386a8ab1863747496e20a718922762b26b92b2262fc5988ca3a216415412621ae415231d21d233d111052223a4c31ce38d57)
(k 8 23 0xab1664a433c43a2648c828b927642c0da869191661ec9d8b730c464e912925e50cd70c51364645ba4a20a71883871a0a344b08ad222234859251d21ba8686587d1923544d88744c474898d719e8c86597223a434889190f64ec5b8e91c6618560d51968891f22e374a692b20e4ec3150b11e0cb584d70c521650c6ea5e22233d2315a18632cb71193a435c5c9194942dce31247388390525e3542651111e1665f8ad0c917e3550d1d22163148ca4a1ba474b71c639d57))))
(br 174
(br 195
(k 7 25 0x4c8711362b44792b1d232c30c6788111e2e45290513653c64a321a235c74a16192474928ab314738658ab1d23746a96e13e2cce309f11a2264988725e4348e8c91063145c88393630c6a8e911e29c354bf0bf4ac3a4618bf2dc73886849a3a50c319131173149d8d7136658b689f16657c6a94338dcf0b912935c5f88f1ba2b49588596e20e7490d11d2b24ec7492520e4c48990d1aa658e70b738d57)
(k 8 24 0x4d41663e865a0a8c88d13657c6285596e4ec2cc6b86b936354498dd42c32c830b33a42ac648d543473821c4d8a512a33ccb25248c8593b0bf3545b8e930c32c474b70ee30cb3953166718678ab17e35c4d85994325e3a46b98619e3a4630c923a494c50e91862fc8396e39c30c6787d20a20e4d8c51923544446a88f2dc444ad32c44c5995338c32c35cab1361ae8592b0f623c5688396e1ae918810cb3546e88c97216674898a1a136464658b72fc3143e8dd38c21c678bf0b9354978d716e3a47198639c2b06a996314688479663749586aa624ec37459a461ae8684997222e418bf0bd44c74852a22196174888b71aa2f47498616e718e755da51250a54445691714e23c648c51aa2dc6e8b90b32fc4190d1d24144745c8c516e26c9d8d732c7386791f2464bcb693b29a5646b86313e26c444992be3549a90b18a09a5b8e917a6185995338d99))
(br 210
(k 8 24 0xb31f44bc899ae26c749052222944384c90d1aa3a49d8d730c374748c317e41cb71ce23e1368e90721a3246a8c51d22628886a8cf49416e988b319e3188895a658a68d524a2cce30d5246162858a522e27a828b91862fc9a8dd13544c568d109b58430d0d07b17e32c5b90719e2945e8ad4447485849299648c5b93111d444748ad46444c8694f1ae4c4af9350d7234678bd10b4742fcdd0c31d43a485a761d221c6490b2dd291ce1aa0d4928b338c2b0a192611e5991308ca3a1265b94317235c9d89b226658658d517e4183749916e9185b9d21362951111311d4646b8e917a618e70b738d57)
(k 8 26 0xd713619e2acb311e3a46a8bf06aa861ec6b8b925e3a4c30e91862fc8396e39c1566188b98a35c5c87d20a26c6a8498c32dc2dcad32c3542cd0720a7184c8469ae3746a88f14e31442cb71d2414868b910626c5f8628b70fa22e898b920a4ec6b89b32c4a44a4cb27a2949187b2764bc6b8b71d2618e709b1ba414e30ac1928c90513e4ecaf87126a23444cd716e26ca1849a161aa4190d17e21659844c9916e355230b93a42cc464cb2163a486a2239c2648895f2163149a90505d4645b8e917a6186e90524a2cc4f9c624855835d0b2cc898c1898aa650c5990d18a324898d532c32c6a8bf20c2645b8d548c7488e8bf19e8888c888a2635c828e917a6185b9c639d57)))))
(br 237
(br 186
(k 7 23 0x35d0b49448d070d144412667a324ac264ad1921ba5b8d51d2156869051051134746491109a5f49e94d15a1f4ac9310872dc6289893643421cd507135c9d99639c0ba4989f2ce26c45c464c54445257d11a1329193b1114d421a4ca1620aa188f8ae161445530cb21a5f89a9aa1aa5c89896e3a4c30d520e414e3)
(br 150
(br 171
(k 7 21 0x4eccb16644c5f8e90cb43498867a2216e3a4c492b20e565231ce2224148598620e718898cb1ba41c30ce91292cc5f859a1a1ae44d251ce20e7184988996630d0b70c41c829432464bc9d85093235444d1111e2dc6e88895a226748889132fc7185c8d716e928658ab43473b5620e374598bf1923542dc8714a2e4678648d516e414cb1ce2322325b9111aa3a4c30b738d87)
(br 36
(k 8 24 0x2dc9b9791924eccb24619e858b12621565994117e26226c8ea223a432d0d1ce222276b092326217438953172624a68ab1aa3a4c312538c131474829964ec6b8ad1ba3a432c67a0e2fc738889662c219e21c4da2223c749251a239d130ab126504b895322230c738d542c2dc829c618632c30c9b1ae374838b32162e473a1ad59c311918a47432cd729a41c5686591e54c474b72623546e8929720b7444bf12516e41c6aa463a432d0d1ce21a464415612a62ac5c92f1ae47ca68d51d26189290538d990cb20a27c4795326248c5b91d0b35345685c9aa2fc32d0d1d216e26c919352163a5111ce10532c42d110e23545b8e926a618829c6b784a5190d742c958a196e4ecac93117e0b733c8ea2221645c598dd2a6c18558cf166918e90b34347386791725e48ca68b71aa3a4c30b738d87)
(br 231
(k 8 22 0x4944d8a523a4643550b1d223a464d70cf1663a46b8d2216a084da621aa5c8e7119143276658a18be4bca99a91115f4a68b71d2618929c6222464464cb1aa4144d88396e17c9d85b97e3a435d250d716642d0d0bf15a2dc748d51a432cb91ce21a50c6a90b3124449a91916e3a4c304da0e71b560d72cc498810d72ac5b8dd20e2fc6a93b1d24345c85291d0c60e4324c516e26ccb12516e3a4838d548c7388b9112da624978d52164d432d1929a2dc7498613141ce366418a658d724a234a189f23215a234cf0cf4ec35d0b11d14a5b88f84d96e26259a4639c32c6a93507b4648589b1ae2dc7498613b41ce361c32c33d1914e196558d713642c2acb32623a435d1d0dd14a5b865a1a1562dc7491720a35483a4639c50c50cd5222624858b71d24d4c310538d6f)
(k 8 21 0xa52263747490d1362fc276978cb24a6b8328d51669886a972119444978b729a3a4c31ce24a718494d71864446e8a717e46430cb70c32264c49d96732c44ce910b186868678b71ae32c4da5624a718e70bf10532c5694d2224ec4450b1532dc2cc5fa463a47386591d1d2414869863127184d8b923235d257256f111226232978ad1aa41c5b94f20a4ec5c8dd0bd1a24c45896135c44cbf0cb1aa16661a1a2267485c8d716e92826d0738c73b562222b46a92516e3a4868b91362fc444355131d24948689b20a4ec5c8d732c7388b88ca224148693b216614a68b71d26184c50738d99))))
(br 174
(br 171
(k 7 21 0x23a4dcd08a6a3e494c892b1a22cc899611ba23a9886590b41c748af8cf16e2b42b94314e3a48391d1133545588f4442dc3185f38c42c598c927644c73a1a0e22b4538c51023549d8b71172ac5c8bf1ba44c7490d1311414642945f27644c6b89b32c7389792920a4445b8d51d26188992538da509a97e2526b92f15a23c9585596e1867490d1ce20a4649b92521a2cc9891320e658628b738d87)
(br 36
(k 8 23 0x68a322c450883a621ae4948f0d12b442cd512917230d491195c4b08618cb0b7474aca0a2327484d8c31962dc478ab29a2f47491d44441c6e9c6136186a193b1112cc858b122639d0d0d724a1ae8291d1aa196ac8b128216132c928d52e432d3117e19e324b30ab14a42c4393b23a8885c9d2196868e713523231485886936232558b71d26186e90523a71b6e18613689935156374748e705d32c374e311d1863a47196e22626c4f8e743441cac961142524738e91a26282b4cf1864746b93720e45cb086511e4345c96d20a53c64a3216635c528a11ba39c748d542d990930f62ac3192f1923145c8c31aa3a42cd0d10726c478a70c312626cbf0d74ac4c46196e19e35c88a3a39c2e4528b718a23e618d727626c9e8ad32c2dc828dd38d87)
(br 231
(br 195
(k 6 14 0x23226c6b8b30d742c7490d23a2324146289b32c4745296e23e2dc59a4639c2cc888cb13641426d1921635c5b8e930c24a5b93b11a50ce3)
(k 8 24 0x354a1852a32222468c51d210e33d050629965b889a7626e2dc529131d23546ea1615642c598c927644d0d08f9662dd231ce29a2344d96d26a2c26290b0d74645b8e930c25e8390538c2cc3548ca264d4468c52760ab2cd0b1192dc7494109b17e2dc74ab214a19e6b90523a9585b89b4c43545b8bf26215659a462323545f8b32e47386a89b26a31485865a322dc749862c2494599c6db86b9132324446489896e4ec5c868a0a3547482051915a1f46a95f20a3145b9110c64ec4d9961ae2dc5f85f966918558b3216868e71311aa44cb091126a1968c94d16e3a4c30b720a41ce36942262849920e24c408a719223c6a8c516e45c6e8e921a2e45f8678812b2504888991aa324628b720a18c9d89b32c41c5b8d51ae918e710d11a4d46290b20a1968c8b71d26188390538d99))
(k 8 22 0x1110d742c6588596e50c828b92762267485b97e0cb414678b7136325190cb156868558b323e918e71111aa26c9a8c52164645b8e930c32c5589b1862cce30dd08599e598d511e29c388c516e26c5c8bf2563a4828678a518a23a5b8d727626ccb088a3250c6a96b1194bc3d8b71d2618e716124a2cce36dc2b441cd7232444648b71aa2e4828e921a14a1332dd1d17257c9d8d7136658e711d0cb33c444992163548f86aa461966b94d16e3a4c310720a71b4a19e4448388f18a2e46a8a70b92fc4d8b71d24142ac40911132354649050c63145b89b32c7388c9350c6234858710ae54c6a8b918a2866b8b71d2618838dd38d99))))
(br 210
(k 8 21 0x1231561ba4c8ad22214e24cb71aa3a42650d20a23247c264c50b34bc5b93d1d24146b98639c4648691311d2dc62861a2e16e528839362aa8888895a6584788ea0e414e30b70b32641f4930d2294988ad1aa4345c90510523a45c4ccb718a6585f8b348c4748293616e748678cb2262949da2239c2628693d17a1aa8e92310d25eb588fa9a2323547b16e3a4c316113141c829c61584c898a0e14e5b8dd1aa2fc898e90ab4348288388ba322866b9592264c49d89b32c73832d191192dc4c8d51d2618898dd38d57)
(k 8 23 0x12520e444558ad22e29c478d518a2dc6e8b90b32fc7490d20a23e1668691927a14c5c92f16e3a4828d730c7388e86aa6253c6b93b22661444d170b7226474cf0b72b4cb0d514d41c829c6132474888d514e23c6288897e26c5b8e921a41445c1f51d18a26c5c9050cf35c9d99639c57c2ccc50f64bc6a93521623a8c8b71d26186a88ea0e414e30ac21a6188d12526c6b888a6a3745690720a3a47383189b20a658659c623a30c748e32dc434719071962e46b8ad27a524738e924a62848cd70c5474b09251d22b49891121a8c86b86b956132618dd16e354748e742c49)))))
(br 150
(br 195
(k 8 20 0x6a92515619e8592b16e28633c5b8711aa2cccb2623a42fc678a54442ac6b8b348c7386a8cb13662426c7126a42c8c8b717a3a4c311d1ba718659131363a46e8838cb35c32cbf09b14a59888a621965c88691127a48c9d91329a354988b717a3a4c31ce20a71b260c92264ec4399626c6e8b31724c45f85989f1a22951112519e2cd231d2166868e709f0c5264588a50ca2544d94115635c5b8e917a6184690538c4912510b35c599131d24345c88e8c516e26ccb1190a5444828d71d2618e710738d57)
(br 201
(k 6 20 0x6492923a2f4978839321968886795a23a498d51192dc44c92a762223553111f23a828e90c917e3550d0c51965c8e704a9134644f94324647c82888a16222978d70b9226c488ca6a5345b8e930c414e3)
(br 183
(k 8 22 0x32c598a520a47423a4c8cb35c366659721964d8e70bf19621a8893b26a2dc7498620e7182ad1d1964648889b1860a74448e949252345131133a430c59a1a24a4148e8d7136958929c639db709ea0a3448589b2c2444315130cf16e8c861a1a2c25988695a2267489d8d713638c8c8b749473b561921aa859051722fc42c26ccb444445310dd474374b70b7166918e90b34347386b9111966248593516e3a4c310538dcf06594326a315130cf35c8589b16e3745c9231112fc192839663a42cd0d0d74747386a8cb2224d45b8e930c414e3124464898cb24a41c474b31363a43a489a2225e33c5b8c342c32d0d10738c41444d111aa41c598899961864d8bf0b91ae928899d2166868e710738dc30ab2263745b8e72562cc658e91c62163145b8e71c692865a1a17e35ca789b16e2e5196ad57)
(br 213
(k 8 24 0x105226658d715a26e8385b97e35444d251d21963550d0bf15a3543a8b71d23486597239c286659891aa42c9a91916e50474986262374e309d99e1966b8b71ba41c478ad1aa1aa5c84f8d71323545b9862762228997e15619265859986868899d221626c8c8b74947389d90538c2b0cf16e35c5892b2165046893b2622e46e86a97e48c4646b9352462e43889917a5986795a2163148ca4a39c32c8f931226354a09860fa30ce912520a7184c48c9862c46b90b15a39d0d1244644a499222354445130bd1aa5f88f16e37435cad10b18a4645ba4a226748648d71ba868839c639d57)
(k 7 21 0xc90a144c6788d08d2049d888a1619e688b116e1a29588891d166918e90e950444d310cb2e47386591131244c9d9352322dc5e8e930c32c8e8c527609533d0b30a2dca68bf13637444492a462269888297223e4c46a8992262dc3d8bd2823a4c31ce1585b8b8a3a374a69232162ac355251624c44a4b32822fc26c8e88c94a88859a1a39c3146a49d9961c46a93517a42c558b730c30ce9124494e3)))))
(br 174
(k 7 24 0x4a44099e2ac5691714e26c4788997e37462907192262374b70933542fd0d1723a48288e87d26217e6a8b712a3a4c31ce222252318b708994253d1d1192e42c28b98a1292dc5f0c5232868618a54ec6b8104991aa388948ab26e41ca693619e5699620a44c468c318a374e3)
(br 186
(k 7 23 0x24a41c409111622ac6e8c517223c6a8a71252325f8b71d24344449b20a39c44486889a32166978d71723545e8e930c27a438a505090e18c348950721342fa3244c1f5431722326188ca1a53430cc50cf35c2dc6a8e22564dc30d0d26c45cad32c284528dd38c166618d70b341c478931aa3a4314b71ba39d0b)
(k 8 24 0x1363744bcd71662b48888997e354868e920a21a264748d716e618e708ea82354a185f1865847488eab244c6890d0b74c445d3b1ae0ba1865b8e223230d110a526c444ad32c2944d94326a30c6e9c61ae2b43d88111e29c4bcab10b2dc5f8d521a41446421c7d18a44ca193127635c389960d533c59a4616e7488293616e26c528bf0e2344748ad21a888e70951262343d89f16e3544c91317a3a4c313127630c6e9c61582acd711e19e6588e926162348ad1aa2165b88c96129435c9b11d14a8886590b1ae3753b058a22988e907d27635c679111aa345050829963a4b91ce222434af93b24627c4692f1aa2f4628992264d4858b71d26186e88e96e1866a9c6c9835d0b1362dc2dd2b22608746450cd7172314648d12263549899615644c688dd48c2dce90a54447388891d16e2646a8bd1d2618a68dd38d57))))))))))
(br 27
(br 109
(k 1 0 0x0)
(br 113
(k 5 14 0x2c450a262943e94d286354838629251861f4b720a2fc4f8b3)
(br 115
(k 1 0 0x0)
(br 97
(k 7 19 0x11131447c4449f959434990714bc2546f14a19e4984a8991260ea4384391a0ee4d8629ae23a2de4d8e215c24d0f08c99ea083248703a90e62a3e6584c8d708724624c989192cc9f09f1622f43a82d10245c6797e0594644c8932164145296e1126a88c9611ae57c4090b13e3143897213e234e9)
(k 8 37 0x8d90704951b12a5549e8a10ae47d232c2464989ae4dc4794315a4d8dd21a050d1b15b4c45392526c8685126e4f8270ee254448651026884497e4fc9586922e54c4c45f8e924c0de1324f8692e64eca78a511e4fc9495326e2244a8ad42c8b8dd222414868931d25585fa2617e6a8c91250899ae8591720a4448c88d0ae1c4a189f14241c688bf0be1f43199e15629c4fc9b21c42cb910b05f49428513232444498c913e19e5286315a47c1a4d109f26c628b91d24345f96611e067a32529261944a8531062cc558a685d12a23c3ea622b44c8e924a4342247486521a2b44a899444474c90e24ec2da2848744c11a8991d3545f86a86a94a29c4785f1062b4558692dc2fc5597212f1326498a25612b43c9312b20c494ab18a20aa191326c2ac5294335ccb)))))
(br 109
(k 1 0 0x0)
(br 192
(k 7 29 0x2166b8d10be12a899665349e8b115a1665e88d22e29c4d8dd0ab2dc494c51922e44941f5112fc24cd50bf434749050c1a3a2e42f88291d1364791308896e988528de41c3b83e992136328839321a4324b310d2fc2948c99e19e6b99639c2cc5886593626424d2f16e1965289f0b748c858d50d52e45588c9ae3a4c303ea0e414e3)
(br 162
(br 189
(k 6 26 0xad222043a2629511276234cf0d72ac6488596e2e46a8e920a26211a529191432e4628b713635ccb0628cb4442f8752765f45e96d2be5249e8b91322d68e90529a1968689f1ae4bc748b730c7388e913166504e3)
(br 186
(k 7 23 0x4dada48cbe85d22621a989291ce2f46e93d15a17239d2526a14a6a8949414747489290d4442ac838dd10e54c8b93306332c619351d238cb70a684d4445592b2861f4978e90c311a868dd1ae4945c8ad1ce4f4c511d12b41486865a224d494865a2e3449892330a50c5f898a7a20e2e89495a8c89789f10733c5c8931aa2dc748ad1ba39d0b)
(br 204
(k 7 23 0x1f4598a527627c558c31d217c468e71c64148386ea3a1ba4384997235c38c30ccb23e444434bf24a2b4739361a24148888104e294294cb15621ca99171863a4b70869862828e94311e2225b8dd1c610e838ad24a3a47398a2362ba4c4598cb2268890512d35c33d0727a2b430ce9111494414b9131434444658893428ea3226e172928b11424445b8dd1d239d0b)
(br 171
(k 1 0 0x0)
(br 174
(k 7 17 0xd111f444898dd1c61369291d0cb43474895a0e1c6324738d750c57cb311d24a2b4738e9314312888a111d494838b726a5049192b2862b444ce946441c618b729e3a46e8e742c35c5f89b1563245b8b90b316e6185c9aa50c3552b11723214a5b8c919e30ccb09f3a45b45e94138c73856286136928bf192434828869860cf2cc6191d1568885c9aa39c4ac41cb728645c64871083a22468b318a6585290523a7182c4953a449)
(k 8 23 0x1372524946e865a62216c7883a3a20e2fd232ce0c333c528dd2460ed3b123216a98a69432468f8e30cf1ce38c6b8cb44c32c7189b20e39d2b09b0d52fc678d709354c7383b9672a6618679532ac26c528c319e2ac868bf1d24f8899c616e38c888e721618c558cf5ac444af9792c25949b92f076474a0a9e1863a48c90721a598658e313639d2b46c44c2fcc345c57c629852825c4b396d09f434718718ee31238cb31051c69588e9114d435c24ccb1866145fa321ae24c61a1625642c718cb50c26c6591d0cb30c678ad1ba3a45c91317e2ce9285ba1615630cd71ce38c42c558c317a3545f8e31d24f85f8cb1c626d2b1112da65c8c8bd25250c5f8cf2cd1b05b95630d170bf10523a4d8d710d2cc26d4310520e6588890518c2cd2b19e23237492956262375351071ae17a4da161868b8678d716645d131ce226414e3125b7))))))
(br 177
(br 186
(k 7 20 0xd532ca18a1a0a33c6b9351434944d5110c33a44442fccb286324748ad464718e70e722254c6a8c32462fc8b8e91ba41c4ed051c61964186190e5b89894927a5049a9231d217e8c9072565b49286193638c898d717239cc50559ae474a18b909b30c6e91319e39d0b)
(br 174
(br 201
(k 6 29 0x30c4790d20a4dc5395313e4d4678d115a2cc5c8c525e21c8b8dd1ae39c5f8678cb4ac4446ba4638c2e46b88725648d070d720e8587190b50c2da928a71722948f92322e39c8e93123238d13)
(k 8 23 0x2461a2528b91ce30c828d71d237430d0d0a71969d8918b323a4946aa3e2624ad4311d136838618d7286374748e742c3a461a2e2be26c858d71963148ca2611f2dc4f9c62322e46b91d0cb4145593518a4ac9191715a0be748dd17e39c444b304d8b932d071071ae26d0b0cb1ae42c738cf12a4651310522671b6e15611a6589f24626c5b867a1645c3e8439aa2e42dce90c943435c658e921633cc30c323233c4697e39c2fc4f9c60cf44c748b91ce35c3a4cb11326c718658ee226958b30b30a54ac91913464464868e311e2846892b22639cc50930cf2ac61a161ce38c9590b196a1b6e21633c1dc318d732c6a87d0d52e429d170659269585897e11d33c6496639c21a658d52223a48598617e27ce36642b))
(br 210
(k 8 25 0x4d8619ae41c30ccb11e33c30c2dccb0ee33c9190b18c8b8a710607732c9190b24c738bf0499961f4b310738c38d430bf1c632c4d8e722e958678679964c49190b13639c8b8e344c1ec33d1d1ae2ac4f92321626c32cb712513e47c839174ec32c6ba621d233d530dd204294d50d52fc2166ba1a13e35c599722224348c9531663a46790b30c7384d87713e718560cf44c9d87b1563747490d20e3142dc8791f26c33c9d9a32ce2b45095321a1ac8c89b1f44188709b42c29c48c9b35c32cb90cf2fc2645c8cb16e33c5f8e930c7385f9c623a2ac2e4c312629c5e8bf1c63a49f07d10e32c718bf19e50c5c8d72cc434a192b45d1b)
(k 7 25 0x948fa5b4989411724145289b50c438829861862351d0c32ac44c74a6a39c20a919ae38c0e726c4f8bf24a8d8cf14a4bc91935102354a988715638c6e9171863a4b70cb11130c958bf1d238ca191317235c7398a20a2828e917252444929131d22b5190ab2324348e8cf18639d0b))))
(br 42
(k 8 27 0x20e2651d11b4448b8c91aa4f45e86ba0a2942c45b9a22e46e8e90bf4344145c88e99e2be6a8bf18a1aa5b8679ae2cc6499639c4c4839052824ece314d129474468710fa4f44f8bd1625045b8d51d261847442c659ae2c28c9112b22229892517e37426c6b8b344c7486ba1a14a32c4d8811263545f97239c4142ad1921635c6a9352da1c45994d25e2dc588bd2823a4c310538d9305399630c30c8716e41c8f86b91e2fc2fc1f4cb16e30c4f90b24c32c770b91ae2952b0cb1864649b1ce1923a4738bd1564c4a096620a7181ba4997e26c6b8ab16e0a550c8c8b71362e46b9963a43250d1ce0de2645f8d7111714b68b11aa27c5e94d2822dc7498620a71b9e23244c6b89f23e4c4a98b325e2dc6e89ba0e1965c85b8cb23c35cad17e252444a190715a868898c310e41cd529a186748598d7494738829c6c985c8cf18635c6e90520e3a4868e70c916633c838bf29a4c4cb10738d575ed2d)
(br 237
(br 186
(k 7 26 0x10d50c8886f0ee104b692520a4744f9350960c65c85f98638c7389a8e72cc5589a90e1866b8718c317e4942f661a222b4739361662da474a517e29c5590510e35c30c7108897e2cc9b0c32e464a321ae132618e915a2345287b14326c6a91712639d0b1310c344c3b8e319629c6b8bf17239cc508ea6242c9297d2c2354828ab1d23744750710538cb7)
(br 204
(k 8 29 0x33c8c88d10245c8884f9262949d86b9562c46485596e35474885a0a43444c868889663a46b9861d22fcb91ce2260d28c91f25e414a791d09b35c35d0d27611e2ac8c92b17217e86a621362e50732c4bc8390538c33c388d115a0ec9d86b0f6204558dd0fa2e4538d518a2dc7490d1361aa5f90508894a18c9d8988fa3145b89b1ae658e70c51962fc388ab1aa2e44bcd71d26188390538c2b08f162284538bd1312fc6b92f1ba2e46a90715a2dc30ce909b0c32cd0d20a39c2328991d17745c74925136414ad8389ae0f68684da0e17e35cb932c374829c620a494838b91a2444444c31d23548b8931432dc73a1624838c9b2be39c6198f1472be39c978ee09c38d2b16619e889530d720a37492a6a21a50d17031a2241c8295322e5b88982dd31444a78d71725048392346426c47cc323a32c6495527641c44513172494718d71423447398a0d72cc434c32a63747486ba32132528d51262dc8b8e742d1b)
(br 210
(k 8 19 0x558b3125264568a52221565b8d51d24342fc5b8b31d235cc30d14143a46b8ad14a5c8e70c5172464618a52761862944193b2344d85296e65826d0720a2cce30d70871ae5990722235442cb71d24344d84d92b2fc8285291d2862fc5c8c516e26c6b99639c264658b729a3545c8d71d2618839051667185625635c35cab1ba3547490d0d72e48f91311115a3545c97e23a26c6b8b326241c898c932c738598b722244c558d51d2618898c338d570d72861868e8e719e564749251c62cc26d110d717e444748dd4d444cb690d4642466b89b1863a46a9591ce858558c321a584888e945c4348991f11e29c30ccb14135c928bf1c6284688e73140ec4f9831064149d8ab10e63ca98c30c6374719172dd1b)
(br 189
(k 8 29 0x23d1324a45c2b87b1624145e881276374868c9156354628b914e1665f8d71362dc2228991d1723145b89b1ae6585f89b1ae4bc8394316e42d231ce226156678889322e4af8d713e3545b8e930c32c5b8ab38c26c1eccf1562dc7486aa1a2e444c4d9312762dc5c8d732c7386589b25e39c6b8bf13e354a68b71d2618829c61a2226464bf1ae2ac5b8e90d54345c8529192864c45b8b91ae658e70cf19626c4f8d529a2dc7498620a718560c932c5989b0e24c4588bd18a4146b8ad29a2dc6e9071aa2e42f4bf0cb4947486ba1a39c2cc234991624c4c485d0e22f4a08811722ac4f8d529a2dc7498620a7189222644433d0b1562dc749050d54345c85c8a520a35c5b89b32c7389891116e3547490530c41ce355d2d)
(k 8 25 0x26c4784d8ee20c3792f13e29c9d8871ae2ac678e71662267189da2e18638c6ba6a2864c5070ab19630c7496e0d74347190724a2b4738e93141868988115653c528b708f4c430d0d0712e464a323224445c4650f6564a78bd286156a49411ce35474a1622620a658bf13e2c46493b18a10e35d0b0cb2dc4a455a4607132cd50cb2e444ce90b31963250d04997e4bc2f91f13627c5b8e930c7388990538c2b0d70c4a3a6592510b2cc568569aa2fc2cc658ab4442cc5f8cb26c1aa65972172748598cb434738b084d9962dc388ab1721726a8bd1d26188291338c49)))))
(br 150
(br 189
(k 8 33 0x5f14e23c9d91f22627c688ab99e2c45e8d725e50c9194d1ba4ac5f862a1617a9286590d41c33cad0c335441cb70c33a42ac498c34142fc6197239c1aa2cd1313635c558b71d24345c85291d0be2e46b99639c0d44c8d092621c714ab17206ca98888d22a6c190528227c6a8bd29a2dc74986e788885991333c558b71d24345c85291d0be2e46b99639c1ec5e8953061c44d89f1aa5345b9411d261b6e1562cc748559ae2fc44444cc51aa3a45b9861865c8598c316e4d8e711d0c32945c94326218c5b84793635ccb70c414e3)
(k 8 23 0x5652522241c648c52764aca694310b2dc6a88c8b713650ccb1d239c0ca8c935216534a08e917a6186e8a723a15a6b8bf1362dc32416e5394a26ccb0cf1569186597239c6249a91916e3545c8cb17a3a4c30ac2cc464cb18a3245691131654c5b9311aa3745c90d0b31962b4a68c51722dc6a97e39c2c48894118a5249896129a2f4c30c33a44912538c47426cd70ad4648884da6216e6e8bf0cb49426c6b847966898e90bf1aa868858bf2e4738c186523647c4389f29a4bc4c8b710d2322dd5f1aa226858b109b2322fc588f61aea08629134c41c53517a3a4c310538d93))
(k 8 25 0x46a2638c5991114a4d4738c313521c558b91ae20a43447830cbf4449194320e4945e93d1ba2b47393611a38c65a3a1a232c5687498626c5c90521a2da5f8869928c8869191c62fc6591317235c6e8ad1423447398a19e44c4d8ac9862e4498d515a3446e8e91ce8588890524a474474cb27a354558e91c60a55344789a262b688315a23a6e86e8d121c2fcbd2dc1aa31844d192943a4c30c31ec38864906196474a72762ac44c618e915a4685990e15a32cd71191665c82acd7232374868d51262e4618e942c738469c61862628c8e315a44c8691117e284688e73142ac7485299638c8396e29a23e468828fa2f49288f0bd38c2dcad17e37435c5f8cb4341d4b91054ac73936d2855913132284568b122e3745389b17a2322ccbf18a324374b71134345c8d51d215682852834a262e44ec9b143434628c91ae658e70b307b26c4f89918a2dc6a86aa6a42c6b8bd1d2618898dd38d5d)))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 112) (hq (113, 0) (by decide)))) (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 147) (hq (148, 0) (by decide)))) (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 84) (hq (85, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 156) (hq (157, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (redAt (p := 66) (hq (67, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (redAt (p := 75) (hq (76, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (redAt (p := 57) (hq (58, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2.2.2.1 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (redAt (p := 48) (hq (49, 0) (by decide)))) (redAt (p := 69) (hq (70, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2.2.2.2.1 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (redAt (p := 48) (hq (49, 0) (by decide)))) (redAt (p := 87) (hq (88, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 69) (hq (70, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2.2.2.2.2.1 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (redAt (p := 48) (hq (49, 0) (by decide)))) (redAt (p := 99) (hq (100, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 69) (hq (70, 1) (by decide)))) (blueAt (p := 87) (hq (88, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2.2.2.2.2.2.1 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (redAt (p := 48) (hq (49, 0) (by decide)))) (redAt (p := 96) (hq (97, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 69) (hq (70, 1) (by decide)))) (blueAt (p := 87) (hq (88, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2.2.2.2.2.2.2 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (redAt (p := 48) (hq (49, 0) (by decide)))) (redAt (p := 90) (hq (91, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 69) (hq (70, 1) (by decide)))) (blueAt (p := 87) (hq (88, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 96) (hq (97, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3.result
